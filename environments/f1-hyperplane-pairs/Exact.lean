import hyper.Pairs
open AxiomaticGW.GKM.F1Interior
open AxiomaticGW
open SurfaceGenusTwoBlowupDescendants

theorem exact188 : CheckedDescendant 0
    (⟨2, ![3, 0], [⟨.hyperplane, 1⟩, ⟨.hyperplane, 3⟩]⟩ : SurfaceQuery .hirzebruchOne) 0 := by
  have h := HyperplanePairs.accepted 0
  rw [show requests (HyperplanePairs.row 0) =
    (⟨2, ![3, 0], [⟨.hyperplane, 1⟩, ⟨.hyperplane, 3⟩]⟩ : SurfaceQuery .hirzebruchOne)
    by decide +kernel] at h
  exact h

#print axioms exact188

theorem exact189 : CheckedDescendant 0
    (⟨2, ![3, 0], [⟨.hyperplane, 2⟩, ⟨.hyperplane, 2⟩]⟩ : SurfaceQuery .hirzebruchOne) 0 := by
  have h := HyperplanePairs.accepted 1
  rw [show requests (HyperplanePairs.row 1) =
    (⟨2, ![3, 0], [⟨.hyperplane, 2⟩, ⟨.hyperplane, 2⟩]⟩ : SurfaceQuery .hirzebruchOne)
    by decide +kernel] at h
  exact h

#print axioms exact189

theorem exact190 : CheckedDescendant 0
    (⟨2, ![3, 0], [⟨.hyperplane, 3⟩, ⟨.hyperplane, 1⟩]⟩ : SurfaceQuery .hirzebruchOne) 0 := by
  have h := HyperplanePairs.accepted 2
  rw [show requests (HyperplanePairs.row 2) =
    (⟨2, ![3, 0], [⟨.hyperplane, 3⟩, ⟨.hyperplane, 1⟩]⟩ : SurfaceQuery .hirzebruchOne)
    by decide +kernel] at h
  exact h

#print axioms exact190

theorem exact219 : CheckedDescendant 0
    (⟨2, ![4, 0], [⟨.hyperplane, 1⟩, ⟨.hyperplane, 4⟩]⟩ : SurfaceQuery .hirzebruchOne) 0 := by
  have h := HyperplanePairs.accepted 3
  rw [show requests (HyperplanePairs.row 3) =
    (⟨2, ![4, 0], [⟨.hyperplane, 1⟩, ⟨.hyperplane, 4⟩]⟩ : SurfaceQuery .hirzebruchOne)
    by decide +kernel] at h
  exact h

#print axioms exact219

theorem exact220 : CheckedDescendant 0
    (⟨2, ![4, 0], [⟨.hyperplane, 2⟩, ⟨.hyperplane, 3⟩]⟩ : SurfaceQuery .hirzebruchOne) 0 := by
  have h := HyperplanePairs.accepted 4
  rw [show requests (HyperplanePairs.row 4) =
    (⟨2, ![4, 0], [⟨.hyperplane, 2⟩, ⟨.hyperplane, 3⟩]⟩ : SurfaceQuery .hirzebruchOne)
    by decide +kernel] at h
  exact h

#print axioms exact220

theorem exact221 : CheckedDescendant 0
    (⟨2, ![4, 0], [⟨.hyperplane, 3⟩, ⟨.hyperplane, 2⟩]⟩ : SurfaceQuery .hirzebruchOne) 0 := by
  have h := HyperplanePairs.accepted 5
  rw [show requests (HyperplanePairs.row 5) =
    (⟨2, ![4, 0], [⟨.hyperplane, 3⟩, ⟨.hyperplane, 2⟩]⟩ : SurfaceQuery .hirzebruchOne)
    by decide +kernel] at h
  exact h

#print axioms exact221

theorem exact222 : CheckedDescendant 0
    (⟨2, ![4, 0], [⟨.hyperplane, 4⟩, ⟨.hyperplane, 1⟩]⟩ : SurfaceQuery .hirzebruchOne) 0 := by
  have h := HyperplanePairs.accepted 6
  rw [show requests (HyperplanePairs.row 6) =
    (⟨2, ![4, 0], [⟨.hyperplane, 4⟩, ⟨.hyperplane, 1⟩]⟩ : SurfaceQuery .hirzebruchOne)
    by decide +kernel] at h
  exact h

#print axioms exact222
