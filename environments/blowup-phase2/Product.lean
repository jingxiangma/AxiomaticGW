import AxiomaticGW.Surfaces.Fixtures.F1LinePointProduct
open AxiomaticGW
#print axioms F1LinePointProduct.accepted

example : SurfaceGenusTwoBlowupDescendants.CheckedDescendant 0
    (⟨2, ![1, 1], [⟨.point, 1⟩, ⟨.point, 1⟩]⟩ : SurfaceQuery .hirzebruchOne)
    (1 / 144) := F1LinePointProduct.accepted
