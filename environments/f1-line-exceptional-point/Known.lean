import AxiomaticGW.Surfaces.Fixtures.BlowupF1DoubleExceptionalInteriorPairs
import AxiomaticGW.Surfaces.Fixtures.BlowupF1FiberInteriorPairs
import assembly.Base

namespace AxiomaticGW.GKM.F1Interior.Assembly
open SurfaceGenusTwo SurfaceGenusTwoPositiveSquare SurfaceGenusTwoPositiveDivisorPairs
open SurfaceGenusTwoBlowupDescendants
open F1PlaneLine (X)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem tail0 : ordinary (key 0) = 0 := by
  rw [← small_eq (key 0) rfl (by decide +kernel)]
  rw [show key 0 = BlowupF1FiberInteriorPairs.lowKey 6 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 6).trans (by decide +kernel)

theorem tail1 : ordinary (key 1) = 0 := by
  rw [← small_eq (key 1) rfl (by decide +kernel)]
  rw [show key 1 = BlowupF1FiberInteriorPairs.lowKey 5 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 5).trans (by decide +kernel)

theorem tail2 : ordinary (key 2) = 0 := by
  rw [← small_eq (key 2) rfl (by decide +kernel)]
  rw [show key 2 = BlowupF1FiberInteriorPairs.lowKey 4 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 4).trans (by decide +kernel)

theorem tail3 : ordinary (key 3) = -1/2880 := by
  rw [← small_eq (key 3) rfl (by decide +kernel)]
  rw [show key 3 = BlowupF1FiberInteriorPairs.squareKey 4 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 4).trans (by decide +kernel)

theorem tail4 : ordinary (key 4) = 0 := by
  rw [← small_eq (key 4) rfl (by decide +kernel)]
  rw [show key 4 = BlowupF1FiberInteriorPairs.lowKey 3 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 3).trans (by decide +kernel)

theorem tail5 : ordinary (key 5) = -1/960 := by
  rw [← small_eq (key 5) rfl (by decide +kernel)]
  rw [show key 5 = BlowupF1FiberInteriorPairs.productKey 1 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.product_values 1).trans (by decide +kernel)

theorem tail6 : ordinary (key 6) = -1/2880 := by
  rw [← small_eq (key 6) rfl (by decide +kernel)]
  rw [show key 6 = BlowupF1FiberInteriorPairs.squareKey 1 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 1).trans (by decide +kernel)

theorem tail7 : ordinary (key 7) = 0 := by
  rw [← small_eq (key 7) rfl (by decide +kernel)]
  rw [show key 7 = BlowupF1FiberInteriorPairs.lowKey 2 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 2).trans (by decide +kernel)

theorem tail8 : ordinary (key 8) = 0 := by
  rw [← small_eq (key 8) rfl (by decide +kernel)]
  rw [show key 8 = BlowupF1FiberInteriorPairs.lowKey 1 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 1).trans (by decide +kernel)

theorem tail9 : ordinary (key 9) = -1/960 := by
  rw [← small_eq (key 9) rfl (by decide +kernel)]
  rw [show key 9 = BlowupF1FiberInteriorPairs.squareKey 3 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 3).trans (by decide +kernel)

theorem tail10 : ordinary (key 10) = -1/320 := by
  rw [← small_eq (key 10) rfl (by decide +kernel)]
  rw [show key 10 = BlowupF1FiberInteriorPairs.productKey 0 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.product_values 0).trans (by decide +kernel)

theorem tail11 : ordinary (key 11) = -1/960 := by
  rw [← small_eq (key 11) rfl (by decide +kernel)]
  rw [show key 11 = BlowupF1FiberInteriorPairs.squareKey 0 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 0).trans (by decide +kernel)

theorem tail12 : ordinary (key 12) = 0 := by
  rw [← small_eq (key 12) rfl (by decide +kernel)]
  rw [show key 12 = BlowupF1FiberInteriorPairs.lowKey 7 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 7).trans (by decide +kernel)

theorem tail13 : ordinary (key 13) = 0 := by
  rw [← small_eq (key 13) rfl (by decide +kernel)]
  rw [show key 13 = BlowupF1FiberInteriorPairs.lowKey 0 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 0).trans (by decide +kernel)

theorem tail14 : ordinary (key 14) = 7/720 := by
  rw [← small_eq (key 14) rfl (by decide +kernel)]
  rw [show key 14 = BlowupF1FiberInteriorPairs.squareKey 2 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 2).trans (by decide +kernel)

theorem tail15 : ordinary (key 15) = 7/240 := by
  rw [← small_eq (key 15) rfl (by decide +kernel)]
  rw [show key 15 = BlowupF1FiberInteriorPairs.squareKey 5 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 5).trans (by decide +kernel)

theorem tail20 : ordinary (key 20) = -3/160 := by
  rw [← small_eq (key 20) rfl (by decide +kernel)]
  rw [show key 20 = BlowupF1FiberInteriorPairs.squareKey 13 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 13).trans (by decide +kernel)

theorem tail21 : ordinary (key 21) = -1/240 := by
  rw [← small_eq (key 21) rfl (by decide +kernel)]
  rw [show key 21 = BlowupF1FiberInteriorPairs.squareKey 12 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 12).trans (by decide +kernel)

theorem tail22 : ordinary (key 22) = 1/144 := by
  rw [← small_eq (key 22) rfl (by decide +kernel)]
  rw [show key 22 = BlowupF1FiberInteriorPairs.productKey 3 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.product_values 3).trans (by decide +kernel)

theorem tail23 : ordinary (key 23) = -1/20 := by
  rw [← small_eq (key 23) rfl (by decide +kernel)]
  rw [show key 23 = BlowupF1FiberInteriorPairs.squareKey 14 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 14).trans (by decide +kernel)

theorem tail24 : ordinary (key 24) = -1/240 := by
  rw [← small_eq (key 24) rfl (by decide +kernel)]
  rw [show key 24 = BlowupF1FiberInteriorPairs.squareKey 10 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 10).trans (by decide +kernel)

theorem tail25 : ordinary (key 25) = 1/240 := by
  rw [← small_eq (key 25) rfl (by decide +kernel)]
  rw [show key 25 = BlowupF1FiberInteriorPairs.squareKey 7 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 7).trans (by decide +kernel)

theorem tail26 : ordinary (key 26) = -5/72 := by
  rw [← small_eq (key 26) rfl (by decide +kernel)]
  rw [show key 26 = BlowupF1FiberInteriorPairs.squareKey 17 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 17).trans (by decide +kernel)

theorem tail33 : ordinary (key 33) = 1/96 := by
  rw [← small_eq (key 33) rfl (by decide +kernel)]
  rw [show key 33 = BlowupF1FiberInteriorPairs.squareKey 9 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 9).trans (by decide +kernel)

theorem tail34 : ordinary (key 34) = 1/144 := by
  rw [← small_eq (key 34) rfl (by decide +kernel)]
  rw [show key 34 = BlowupF1FiberInteriorPairs.productKey 2 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.product_values 2).trans (by decide +kernel)

theorem tail35 : ordinary (key 35) = -1/20 := by
  rw [← small_eq (key 35) rfl (by decide +kernel)]
  rw [show key 35 = BlowupF1FiberInteriorPairs.squareKey 11 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 11).trans (by decide +kernel)

theorem tail36 : ordinary (key 36) = 1/240 := by
  rw [← small_eq (key 36) rfl (by decide +kernel)]
  rw [show key 36 = BlowupF1FiberInteriorPairs.squareKey 6 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 6).trans (by decide +kernel)

theorem tail37 : ordinary (key 37) = -5/72 := by
  rw [← small_eq (key 37) rfl (by decide +kernel)]
  rw [show key 37 = BlowupF1FiberInteriorPairs.squareKey 16 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 16).trans (by decide +kernel)

theorem tail40 : ordinary (key 40) = 0 := by
  rw [← small_eq (key 40) rfl (by decide +kernel)]
  rw [show key 40 = BlowupF1FiberInteriorPairs.lowKey 8 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.low_values 8).trans (by decide +kernel)

theorem tail41 : ordinary (key 41) = 7/1440 := by
  rw [← small_eq (key 41) rfl (by decide +kernel)]
  rw [show key 41 = BlowupF1FiberInteriorPairs.squareKey 8 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 8).trans (by decide +kernel)

theorem tail42 : ordinary (key 42) = 7/480 := by
  rw [← small_eq (key 42) rfl (by decide +kernel)]
  rw [show key 42 = BlowupF1FiberInteriorPairs.squareKey 15 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 15).trans (by decide +kernel)

theorem tail47 : ordinary (key 47) = 0 := by
  rw [← small_eq (key 47) rfl (by decide +kernel)]
  rw [show key 47 = BlowupF1FiberInteriorPairs.squareKey 18 by decide +kernel]
  exact (BlowupF1FiberInteriorPairs.square_values 18).trans (by decide +kernel)

theorem tail48 : ordinary (key 48) = 1/240 := by
  rw [← small_eq (key 48) rfl (by decide +kernel)]
  rw [show key 48 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 2 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 2).trans (by decide +kernel)

theorem tail49 : ordinary (key 49) = 0 := by
  rw [← small_eq (key 49) rfl (by decide +kernel)]
  rw [show key 49 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 1 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 1).trans (by decide +kernel)

theorem tail50 : ordinary (key 50) = 0 := by
  rw [← small_eq (key 50) rfl (by decide +kernel)]
  rw [ancestorValue_low terminal _ rfl (by decide +kernel)]
  decide +kernel

theorem tail51 : ordinary (key 51) = -5/576 := by
  rw [← small_eq (key 51) rfl (by decide +kernel)]
  rw [show key 51 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 3 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 3).trans (by decide +kernel)

theorem tail52 : ordinary (key 52) = 1/144 := by
  rw [← small_eq (key 52) rfl (by decide +kernel)]
  rw [show key 52 = BlowupF1DoubleExceptionalInteriorPairs.productKey 1 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.product_values 1).trans (by decide +kernel)

theorem tail53 : ordinary (key 53) = 0 := by
  rw [← small_eq (key 53) rfl (by decide +kernel)]
  rw [show key 53 = BlowupF1DoubleExceptionalInteriorPairs.productKey 0 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.product_values 0).trans (by decide +kernel)

theorem tail54 : ordinary (key 54) = 0 := by
  rw [← small_eq (key 54) rfl (by decide +kernel)]
  rw [show key 54 = BlowupF1DoubleExceptionalInteriorPairs.lowKey 4 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.low_values 4).trans (by decide +kernel)

theorem tail55 : ordinary (key 55) = -17/960 := by
  rw [← small_eq (key 55) rfl (by decide +kernel)]
  rw [show key 55 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 5 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 5).trans (by decide +kernel)

theorem tail60 : ordinary (key 60) = 0 := by
  rw [← small_eq (key 60) rfl (by decide +kernel)]
  rw [ancestorValue_low terminal _ rfl (by decide +kernel)]
  decide +kernel

theorem tail63 : ordinary (key 63) = 0 := by
  rw [← small_eq (key 63) rfl (by decide +kernel)]
  rw [show key 63 = BlowupF1DoubleExceptionalInteriorPairs.lowKey 3 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.low_values 3).trans (by decide +kernel)

theorem tail67 : ordinary (key 67) = 0 := by
  rw [← small_eq (key 67) rfl (by decide +kernel)]
  rw [ancestorValue_low terminal _ rfl (by decide +kernel)]
  decide +kernel

theorem tail68 : ordinary (key 68) = 0 := by
  rw [← small_eq (key 68) rfl (by decide +kernel)]
  rw [show key 68 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 4 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 4).trans (by decide +kernel)

theorem tail101 : ordinary (key 101) = -47/1440 := by
  rw [← small_eq (key 101) rfl (by decide +kernel)]
  rw [show key 101 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 10 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 10).trans (by decide +kernel)

theorem tail102 : ordinary (key 102) = 0 := by
  rw [← small_eq (key 102) rfl (by decide +kernel)]
  rw [show key 102 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 9 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 9).trans (by decide +kernel)

theorem tail104 : ordinary (key 104) = 101/5760 := by
  rw [← small_eq (key 104) rfl (by decide +kernel)]
  rw [show key 104 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 11 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 11).trans (by decide +kernel)

theorem tail105 : ordinary (key 105) = 0 := by
  rw [← small_eq (key 105) rfl (by decide +kernel)]
  rw [show key 105 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 7 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 7).trans (by decide +kernel)

theorem tail107 : ordinary (key 107) = 139/5760 := by
  rw [← small_eq (key 107) rfl (by decide +kernel)]
  rw [show key 107 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 13 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 13).trans (by decide +kernel)

theorem tail114 : ordinary (key 114) = 0 := by
  rw [← small_eq (key 114) rfl (by decide +kernel)]
  rw [show key 114 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 6 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 6).trans (by decide +kernel)

theorem tail116 : ordinary (key 116) = 0 := by
  rw [← small_eq (key 116) rfl (by decide +kernel)]
  rw [show key 116 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 8 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 8).trans (by decide +kernel)

theorem tail118 : ordinary (key 118) = 0 := by
  rw [← small_eq (key 118) rfl (by decide +kernel)]
  rw [show key 118 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 12 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 12).trans (by decide +kernel)

theorem tail121 : ordinary (key 121) = 0 := by
  rw [← small_eq (key 121) rfl (by decide +kernel)]
  rw [ancestorValue_low terminal _ rfl (by decide +kernel)]
  decide +kernel

theorem tail128 : ordinary (key 128) = -29/5760 := by
  rw [← small_eq (key 128) rfl (by decide +kernel)]
  rw [show key 128 = BlowupF1DoubleExceptionalInteriorPairs.squareKey 14 by decide +kernel]
  exact (BlowupF1DoubleExceptionalInteriorPairs.square_values 14).trans (by decide +kernel)

end AxiomaticGW.GKM.F1Interior.Assembly
