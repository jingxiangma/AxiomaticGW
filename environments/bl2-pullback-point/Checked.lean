import marked.Curve1
import marked.Curve15
import marked.Curve2
import marked.Curve3
import marked.Curve5
import marked.Curve7
import marked.Curve8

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
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact coefficients1 n
  · exact coefficients2 n
  · exact coefficients3 n
  · exact coefficients5 n
  · exact coefficients7 n
  · exact coefficients8 n
  · exact coefficients15 n

#print axioms recurrence

end AxiomaticGW.BlowupTwoHigherNumbers
