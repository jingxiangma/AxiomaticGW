import marked.Curve1
import marked.Curve10
import marked.Curve4

namespace AxiomaticGW.BlowupTwoHigherNumbers
open SurfaceGenusTwo SurfaceGenusTwoBlowupDescendants SurfaceDescendant
open GenusTwoPsiSquare SurfaceGenusTwoPositiveSquare
open BlowupTwoDoubleLine (terminals terminals_eq)

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem recurrence (n : Fin 5) : ∀ b ∈ window, step n b := by
  intro b hb
  simp only [window, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl
  · exact coefficients1 n
  · exact coefficients4 n
  · exact coefficients10 n

#print axioms recurrence

end AxiomaticGW.BlowupTwoHigherNumbers
