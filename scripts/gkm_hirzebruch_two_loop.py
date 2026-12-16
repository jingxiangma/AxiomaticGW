"""Derive the 2E moving frame and normalized loop on the exceptional ray of F1.

Write q = q^E, delta = q d/dq and P = I + q M + q^2 N in the classical
fixed-point basis. Diagonalize anticanonical multiplication by P C = U P,
with P 1 = 1. For H = (delta P) P^-1, the normalized quantum differential
equation in these coordinates reads

    [U, R_{k+1}] = delta R_k - H R_k + R_k diag(H),    R_0 = I.

At order q^2, the off-diagonal entries follow by division by the classical
eigenvalue gaps. The diagonal follows from the next equation at the same
curve order. The right diagonal term accounts for normalization of the
moving projectors. This derives a candidate conditional on that equation.
The native cubic and genus-one primary comparisons below are independent
checks of the predicted correlators.
"""
from itertools import combinations_with_replacement, product

import check_gkm_inputs as codec
import gkm_semisimple_action as jet
from gkm_blowup_primitive_calibration import matmul, matrix
from gkm_plane_primitive_calibration import ONE, ZERO, encoded, native_scalar, reduced


POINTS = range(4)


def _entries(f):
    return matrix(POINTS, lambda i, j: reduced(f(i, j)))


def _moving(chi, moving, second):
    """Solve the q^2 eigenvector equation, with the unit fixing the diagonal."""
    # The coefficient A of q in C follows from the known E eigenvectors.
    # Its diagonal is the coefficient of q in U = diag(P chi).
    shifts = [reduced(sum(moving[i][k] * chi[k] for k in POINTS)) for i in POINTS]
    first = _entries(lambda i, j: shifts[i] if i == j else (chi[i] + (-1)*chi[j]) * moving[i][j])
    mixed = matmul(moving, first)
    rhs = _entries(lambda i, j: second[i][j] + mixed[i][j] + (-1)*shifts[i]*moving[i][j])
    result = _entries(lambda i, j: ZERO if i == j else rhs[i][j] / (chi[i] + (-1)*chi[j]))
    for i in POINTS:
        result[i][i] = reduced((-1)*sum(result[i]))
        codec.require(sum(result[i][k] * chi[k] for k in POINTS) == rhs[i][i],
                      "Inconsistent anticanonical eigenvalue at 2E")
    return shifts, result


def _loop(chi, shifts, moving, connection, classical, first):
    """Return [q^2]R_1 and [q^2]R_2, keeping the q times q terms."""
    def solve(i, j):
        if i == j:
            # The diagonal of [U, R_2] vanishes coefficientwise.
            return sum(moving[i][k] * first[1][k][i] for k in POINTS if k != i) / 2
        return ((-1)*connection[i][j] + (shifts[j] + (-1)*shifts[i])*first[1][i][j]) / (
            chi[i] + (-1)*chi[j])

    linear = _entries(solve)
    mixed = matmul(moving, first[1])
    square = matmul(first[1], first[1])

    def quadratic(i, j):
        if i == j:
            # Diagonal of [U, R_3] at 2E. The constant R_2 is diagonal.
            value = sum(moving[i][k] * first[2][k][i] for k in POINTS if k != i) / 2
            codec.require(2*value == square[i][i] + 2*classical[i][i]*linear[i][i],
                          "Quadratic diagonal disagrees with the symplectic equation at 2E")
            return value
        return (2*linear[i][j] + (-1)*connection[i][j]*classical[j][j] + (-1)*mixed[i][j]
                + first[1][i][j]*moving[j][j] + (shifts[j] + (-1)*shifts[i])*first[2][i][j]) / (
                    chi[i] + (-1)*chi[j])

    result = _entries(quadratic)
    # T_3 = (R_2 - R_1^2) 1, including both mixed classical factors.
    correction = _entries(lambda i, j: result[i][j] + (-1)*square[i][j]
                          + (-1)*linear[i][j]*(classical[i][i] + classical[j][j]))
    return linear, result, [sum(line) for line in correction]


def _native(rows, labels, arity, genus):
    """Bind the full symmetric toric frame to primary correlators at 2E."""
    values = {}
    for row in rows:
        key = tuple(labels.index(label) for label in row["labels"])
        codec.require(row["target"] == "X1" and row["class"] == [2, 0] and row["genus"] == genus
                      and row["powers"] == [0]*arity and key not in values,
                      "Changed or repeated primary request at 2E")
        values[key] = native_scalar(row["equivariant"])
    codec.require(set(values) == set(combinations_with_replacement(POINTS, arity)),
                  "Incomplete primary basis at 2E")
    return values


def _compare(forward, gram, loops, cubics, primaries):
    """Check the full cubic tensor and the one-marked elliptic graph trace."""
    degrees = [a for a in product(range(3), repeat=4) if sum(a) == 2]
    for (i, j, k), native in cubics.items():
        value = sum(gram[a][p]*forward[b][p][i]*forward[c][p][j]*forward[d][p][k]
                    for a, b, c, d in degrees for p in POINTS)
        codec.require(value == native, f"Moving cubic disagrees at 2E, indices {(i, j, k)}")
    for (j,), native in primaries.items():
        # Translation and leg have volume 1/24. The ordered loop has mass 1/2.
        terms = [(loops[a], forward[2-a]) for a in range(3)]
        difference = sum(loop[i][k] * (v[i][j] + (-1)*v[k][j]) for loop, v in terms
                         for i, k in product(POINTS, repeat=2) if i != k)
        handle = sum(loop[i][i] * v[i][j] for loop, v in terms for i in POINTS)
        codec.require(difference / 24 + handle / 2 == native,
                      f"Elliptic primary disagrees at 2E, index {j}")


def double_exceptional(frame, exceptional, two, cubics, primaries):
    """Return the 2E row from the E jet and the paired toric two-point matrix."""
    labels = frame["basis"]
    codec.require(frame["target"] == "X1" and labels == ["unit", "H", "E1", "pt"]
                  and frame["energy_weights"] == [1, 2] and exceptional["class"] == [1, 0],
                  "Expected the F1 frame and exceptional jet")
    codec.require(len(two) == 4 and all(len(row) == 4 and all(isinstance(v, jet.RF) for v in row)
                                       for row in two), "Expected a paired 4 by 4 matrix at 2E")
    b = codec.matrix(frame["basis_to_fixedpoint"], 4)
    inverse = codec.matrix(frame["fixedpoint_to_basis"], 4)
    first = codec.matrix(exceptional["surface_to_projector"], 4)
    moving = matmul(first, inverse)
    euler = [jet.RF.from_json(v) for v in frame["euler"]]
    tangent = frame["tangent_characters"]
    chi = [sum(map(codec.character, pair)) for pair in tangent]
    # The divisor equation contributes degree two. Raise the node after
    # pulling the paired matrix to the original fixed-point coordinates.
    paired = matmul(list(zip(*inverse)), matmul(two, inverse))
    second = _entries(lambda i, j: 2*euler[i]*paired[i][j])
    shifts, change = _moving(chi, moving, second)
    square = matmul(moving, moving)
    backward = _entries(lambda i, j: square[i][j] + (-1)*change[i][j])
    connection = _entries(lambda i, j: 2*change[i][j] + (-1)*square[i][j])
    # The Gram matrix of P^-1 and the inverse Gram matrix of P.
    g0 = [ONE/v for v in euler]
    g1 = [jet.RF.from_json(v) for v in exceptional["metric"]]
    g2 = [reduced(2*g0[i]*backward[i][i] + sum(g0[k]*moving[k][i]*moving[k][i] for k in POINTS))
          for i in POINTS]
    h2 = [reduced(2*euler[i]*change[i][i] + sum(euler[k]*moving[i][k]*moving[i][k] for k in POINTS))
          for i in POINTS]
    classical = codec.matrix(jet.classical_jet(tangent, 2)["r_matrix"][1], 4)
    loop, _ = jet.read_jet(exceptional, 4, 2)
    linear, quadratic, cubic = _loop(chi, shifts, moving, connection, classical, loop)
    forward = matmul(change, b)
    _compare([b, first, forward], [g0, g1, g2], [classical, loop[1], linear],
             _native(cubics, labels, 3, 0), _native(primaries, labels, 1, 1))
    return {"class": [2, 0], "metric": encoded(g2), "inverse_metric": encoded(h2),
            "surface_to_projector": encoded(forward),
            "projector_to_surface": encoded(matmul(inverse, backward)),
            "r_matrix": encoded([matrix(POINTS, lambda i, j: ZERO), linear, quadratic]),
            "translation": encoded([[ZERO]*4, [ZERO]*4, [sum(row) for row in linear], cubic])}
