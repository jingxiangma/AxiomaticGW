/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoShiftedPointSources.Frame

/-! # Transporting a lower-graph zero between its original L24 source positions

A position can reuse a lower-genus calculation when its decorated graph and four
transported labels agree after one outer relabelling. Each relation coefficient
stays outside this identification.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources
open GluingExpression SurfaceGenusTwo
open BlowupTwoLineH (labels)
open BlowupTwoDoubleLineBP.Shifted (X)

set_option Elab.async false

/-- A decorated graph and all external states on its actual marking type. -/
structure RootData (g : ℕ) where
  frame : Type
  finite : Fintype frame
  term : @CotangentTerm g frame finite
  states : frame → SurfaceBasisLabel X

/-- Retain the graph, its cotangent decoration and the actual labels on its marking set. -/
def pack {g : ℕ} {S : Type} [f : Fintype S] (x : GluingExpression g S) (d : x.CotangentDecoration)
    (l : x.DecidableLabels) (a : S → SurfaceBasisLabel X) : RootData g :=
  ⟨S, f, ⟨x, d, l⟩, a⟩

/-- Strip one external relabelling and transport the four insertions along its equivalence. -/
def root : {g : ℕ} → {S : Type} → [Fintype S] → (x : GluingExpression g S) →
    x.CotangentDecoration →
    x.DecidableLabels → (S → SurfaceBasisLabel X) → RootData g
  | _, _, _, @GluingExpression.relabel _ _ _ _ _ e y, d, l, a => pack y d l (a ∘ e)
  | _, _, _, y, d, l, a => pack y d l a

/-- Source positions whose group uses the entire graph before any external permutation. -/
def keepRoot (i : Fin 815) : Bool :=
  let blocks : Array (List ℕ) := #[[], [], [],
    [], [], [],
    [], [233, 234, 235, 236, 237, 238, 239], [260, 261, 262, 263, 264, 265, 266, 267, 268, 269,
    270, 271, 272, 273, 274, 275],
    [295, 308, 309, 310, 315, 316, 317, 318, 319], [320, 321, 322], [381, 382],
    [412, 413, 414], [416, 422, 440], [448, 473, 477, 479],
    [481, 486, 488, 496, 498], [529, 530, 531, 538, 539, 540, 541, 542, 543], [544, 545, 546, 547,
    569],
    [582, 583, 584, 585, 590, 591, 592, 593, 594, 595, 596, 597, 598, 599, 600, 601], [630, 631,
    632, 633], [646, 647, 648, 649, 654, 655, 656, 657, 658, 659, 660, 661, 664],
    [679], [715, 725], [],
    [772, 773, 774, 777, 778, 779, 780, 781, 782, 786, 788, 797, 798, 799], [800, 801, 802, 804,
    812, 814]]
  ((blocks[i.val / 32]?).getD []).contains i.val

/-- Full graph, decorations, marking decisions and transported divisor assignment at this slot. -/
def stripped (j : Fin 815) : RootData 2 :=
  let z := L24Gluing.term j
  if keepRoot j then pack z.expression z.decoration z.labels labels
  else root z.expression z.decoration z.labels labels

/-- Two presentations of one marked core agree when the transported assignments agree. -/
theorem sameStates {S : Type} {f : Fintype S} {z : @CotangentTerm 2 S f}
    {a b : S → SurfaceBasisLabel X} (h : a = b) :
    (⟨S, f, z, a⟩ : RootData 2) = ⟨S, f, z, b⟩ := by rw [h]

/-- Contract the marked graph in its displayed root presentation. -/
def eval {g : ℕ} (v : ℕ → SurfaceCotangentVertexValues X ℚ) (beta : X.Curve) (n : ℕ)
    (t : RootData g) : ℚ :=
  letI := t.finite
  @scalarPointContraction X v g _ t.finite t.term.expression t.term.decoration
    t.term.labels beta n t.states

/-- Removing one outer relabelling preserves the scalar contraction for every curve class. -/
theorem raw_eq {g : ℕ} {S : Type} [Fintype S] (x : GluingExpression g S)
    (d : x.CotangentDecoration)
    (l : x.DecidableLabels) (a : S → SurfaceBasisLabel X)
    (v : ℕ → SurfaceCotangentVertexValues X ℚ) (beta : X.Curve) (n : ℕ) :
    x.scalarPointContraction X v d l beta n a = eval v beta n (root x d l a) := by
  cases x <;> rfl

set_option maxRecDepth 8192 in
/-- Index of the representative, or 280 for a zero-weight or genus-two source. -/
def position (i : Fin 815) : ℕ :=
  (#[280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
  280, 280,
    280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
    280,
    280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
    280,
    280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
    280,
    280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
    280,
    280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280, 280,
    280,
    280, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    0, 1, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 0, 1, 3, 5, 6,
    7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
    29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
    49, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
    50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 31, 32, 34, 36, 37, 38, 39,
    40, 41, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62,
    50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 67, 68, 69,
    70, 71, 72, 67, 73, 69, 70, 71, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82,
    79, 80, 81, 82, 83, 84, 85, 86, 79, 81, 82, 83, 84, 85, 86, 83, 84, 85, 86, 87,
    88, 89, 90, 91, 92, 93, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104,
    101, 102, 103, 104, 91, 92, 93, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103,
    104, 105, 106, 107, 108, 91, 91, 94, 95, 96, 97, 105, 106, 107, 105, 106, 107, 109, 110, 111,
    112, 113, 114, 115, 109, 110, 111, 112, 113, 114, 115, 109, 110, 111, 112, 113, 114, 115, 116,
    117,
    118, 117, 118, 119, 117, 118, 117, 118, 119, 120, 117, 118, 117, 118, 119, 120, 120, 121, 122,
    123,
    124, 125, 126, 127, 128, 129, 130, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 121, 122,
    123,
    124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 135, 136, 137, 138, 139, 139,
    140,
    134, 135, 136, 135, 136, 137, 138, 139, 139, 140, 141, 142, 143, 134, 135, 136, 135, 136, 137,
    138,
    139, 139, 140, 141, 142, 143, 141, 142, 143, 144, 144, 144, 145, 146, 146, 147, 146, 147, 147,
    148,
    149, 150, 151, 148, 149, 150, 148, 149, 150, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161,
    158,
    159, 160, 161, 162, 163, 164, 165, 166, 167, 158, 159, 160, 162, 163, 164, 165, 166, 167, 162,
    163,
    164, 165, 166, 167, 168, 169, 170, 171, 172, 172, 173, 174, 175, 176, 177, 172, 178, 173, 174,
    175,
    176, 173, 174, 175, 176, 179, 180, 181, 182, 183, 184, 185, 186, 187, 184, 185, 186, 187, 188,
    189,
    190, 191, 184, 185, 186, 187, 188, 189, 190, 191, 188, 189, 190, 191, 192, 193, 194, 195, 196,
    197,
    198, 199, 200, 201, 202, 203, 200, 201, 202, 203, 204, 205, 206, 207, 200, 201, 202, 203, 204,
    205,
    206, 207, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 216,
    217,
    218, 219, 220, 221, 222, 223, 216, 217, 218, 219, 220, 221, 222, 223, 220, 221, 222, 223, 224,
    225,
    226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244,
    245,
    246, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245,
    246,
    228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246,
    247,
    248, 249, 250, 251, 252, 253, 254, 255, 255, 256, 257, 258, 259, 258, 259, 260, 261, 262, 263,
    264,
    265, 264, 265, 266, 267, 255, 255, 256, 257, 258, 259, 258, 259, 260, 261, 262, 263, 264, 265,
    264,
    265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 255, 255, 256, 257, 258, 259, 258, 259,
    260,
    261, 262, 263, 264, 265, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 268, 269,
    270,
    271, 272, 273, 274, 275, 276, 276, 276, 277, 278, 278, 279, 278, 279, 279] : Array
    ℕ)[i.val]'i.isLt

/-- An inactive position is fixed. Each lower-graph position uses its chosen representative. -/
def assigned (i : Fin 815) : Fin 815 :=
  if h : position i < 280 then representative ⟨position i, h⟩ else i

set_option maxRecDepth 65536 in
/-- The lookup covers exactly the nonzero-weight lower-genus graphs. -/
theorem active (i : Fin 815) :
    position i < 280 ↔ L24CorrectionsReplay.fullClaim i ≠ 0 ∧
      (L24Gluing.term i).expression.maxComponentGenus < 2 := by
  revert i
  decide +kernel

set_option maxRecDepth 65536 in
/-- All 280 representatives have nonzero relation coefficient and lower component genera. -/
theorem representative_active (k : Fin 280) :
    L24CorrectionsReplay.fullClaim (representative k) ≠ 0 ∧
      (L24Gluing.term (representative k)).expression.maxComponentGenus < 2 := by
  revert k
  decide +kernel

/-- Structural equality before any numerical component is evaluated. -/
abbrev agreesAt (n : ℕ) : Prop :=
  let i := Fin.ofNat 815 n
  stripped i = stripped (assigned i)

end AxiomaticGW.BlowupTwoShiftedPointSources
