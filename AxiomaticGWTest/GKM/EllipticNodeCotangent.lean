/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.GKM.GiventalEllipticNodeExcess

/-! # Ordered node and old cotangent tests of the elliptic excess formula -/

namespace AxiomaticGWTest.GKM.EllipticNodeCotangent
open AxiomaticGW AxiomaticGW.GKM GiventalEllipticSelfPullback GiventalEllipticNodeExcess
open GiventalGraphNode

example : pairing 2 (Equiv.refl (Old 2)) (nodeInputs (fun _ ↦ 0) 0 0) = 0 := by decide +kernel

example : pairing 3 (Equiv.refl (Old 3)) (nodeInputs (fun _ ↦ 0) 1 0) = 4 := by decide +kernel
example : pairing 3 (Equiv.refl (Old 3)) (nodeInputs (fun _ ↦ 0) 0 1) = 4 := by decide +kernel
example : pairing 3 (Equiv.refl (Old 3))
    (nodeInputs (fun j ↦ if j = ExtraMarkings.oldLabel 3 (0 : Fin 1) then 1 else 0) 0 0) = 0 := by
  decide +kernel

example : pairing 4 (Equiv.refl (Old 4)) (nodeInputs (fun _ ↦ 0) 2 0) = 10 := by decide +kernel
example : pairing 4 (Equiv.refl (Old 4)) (nodeInputs (fun _ ↦ 0) 0 2) = 10 := by decide +kernel
example : pairing 4 (Equiv.refl (Old 4))
    (nodeInputs (fun j ↦ if j = ExtraMarkings.oldLabel 4 (0 : Fin 1) then 2 else 0) 0 0) = 0 := by
  decide +kernel

end AxiomaticGWTest.GKM.EllipticNodeCotangent
