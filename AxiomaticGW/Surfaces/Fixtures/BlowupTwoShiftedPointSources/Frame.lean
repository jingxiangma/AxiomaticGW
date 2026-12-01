/-
Copyright (c) 2026 JMA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JMA
-/
module

public import AxiomaticGW.Surfaces.Fixtures.BlowupTwoDoubleLineBPLowerDimension

/-! # Lower-genus L24 graph representatives for the two adjacent shifted classes

For E₁+2L and 2E₁+L the shifted hyperplane pivot has the same four original insertions,
H,E₁,E₁,E₁, and one extra point. Removing one outer relabelling yields 280 decorated
representatives among the 694 active lower-genus source positions.
-/

@[expose] public section
namespace AxiomaticGW.BlowupTwoShiftedPointSources

set_option maxRecDepth 8192 in
/-- Original positions representing decorated graphs with the same external divisor assignment. -/
def representative (i : Fin 280) : Fin 815 :=
  (#[121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136,
    137, 138, 139, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182,
    183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198,
    199, 200, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 272,
    273, 274, 275, 276, 278, 279, 280, 281, 282, 284, 291, 292, 293, 294, 295, 296,
    297, 298, 299, 304, 305, 306, 307, 319, 320, 321, 322, 323, 324, 325, 329, 330,
    331, 332, 333, 334, 335, 336, 337, 338, 339, 361, 362, 363, 364, 377, 378, 379,
    380, 381, 382, 383, 398, 399, 400, 403, 409, 417, 418, 419, 420, 421, 422, 423,
    424, 425, 426, 447, 448, 449, 450, 451, 452, 455, 456, 457, 459, 470, 471, 472,
    489, 492, 493, 495, 499, 500, 501, 502, 509, 510, 511, 512, 513, 514, 515, 516,
    517, 518, 523, 524, 525, 526, 527, 528, 544, 545, 546, 547, 548, 550, 551, 552,
    553, 554, 556, 565, 566, 567, 568, 569, 570, 571, 572, 573, 578, 579, 580, 581,
    594, 595, 596, 597, 598, 599, 600, 601, 602, 603, 604, 605, 610, 611, 612, 613,
    626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636, 637, 642, 643, 644, 645,
    658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673,
    674, 675, 676, 677, 678, 679, 680, 719, 720, 721, 722, 723, 724, 725, 726, 727,
    729, 730, 731, 732, 735, 736, 737, 738, 739, 740, 743, 744, 763, 764, 765, 766,
    767, 768, 769, 770, 805, 808, 809, 811] :
    Array (Fin 815))[i.val]'i.isLt

/-- Signed original graph contributions in the shifts E₁+2L and 2E₁+L, in this order. -/
def terms (i : Fin 815) : ℚ × ℚ :=
  (BlowupTwoDoubleLineBP.ShiftedLower.dimensionWeighted i,
   BlowupTwoRuling.H.dimensionWeighted (BlowupTwoRuling.H.orthogonalComponents 0) 0 i)

/-- The two complete lower-genus contractions at a given representative position vanish. -/
abbrev vanishesAt (n : ℕ) : Prop := terms (representative (Fin.ofNat 280 n)) = (0, 0)

end AxiomaticGW.BlowupTwoShiftedPointSources
