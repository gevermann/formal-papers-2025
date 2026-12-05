module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02715.PieceBlocks

/-!
# Concrete Geometric Loop Templates for Theorem 4.4

Defines the 18 rectilinear cycle templates (`TemplateId`) in `(ℕ × ℕ, L_∞)` at radius `δ = 20`
(intersection threshold `2 * δ = 40`, shifted by `(+1000, +1000)` with cell pitch
`(3200, 4000)`), together with kernel-verified (`by decide`) proofs of cycle validity
(`templatePieces_cycle_ok`), exact half-lengths (`templatePieces_length`), and exact bounding
boxes (`templatePieces_bbox`).
-/

public section

namespace Papers.arxiv_2503_02715

section LoopTemplates

/-- Identifiers for the 18 concrete rectilinear variable-cycle templates. -/
inductive TemplateId where
  /-- Horizontal boundary loop `H` (`[-80, 80] × [400, 3600]` shifted by `(+1000, +1000)`). -/
  | h
  /-- Vertical boundary loop `U` (`[200, 3000] × [-80, 80]` shifted). -/
  | u
  /-- Crossover SW corner loop `α₁`. -/
  | a1
  /-- Crossover SE corner loop `α₂`. -/
  | a2
  /-- Crossover NE corner loop `α₃`. -/
  | a3
  /-- Crossover NW corner loop `α₄`. -/
  | a4
  /-- Crossover center loop `u_cross`. -/
  | uCross
  /-- Positive tap/pass interior loop `u_tapPos`. -/
  | uTapPos
  /-- Negative tap interior loop `u_tapNeg`. -/
  | uTapNeg
  /-- Padding dummy loop `d₁` (55 pairs) for `tap`/`pass` cells. -/
  | d1
  /-- Padding dummy loop `d₂` (55 pairs) for `tap`/`pass` cells. -/
  | d2
  /-- Padding dummy loop `d₃` (55 pairs) for `tap`/`pass` cells. -/
  | d3
  /-- Padding dummy loop `d₄` (50 pairs) for `tap`/`pass` cells. -/
  | d4
  /-- Top-clause left lower copy loop `BL_bot`. -/
  | blBot
  /-- Top-clause left upper copy loop `BL_top`. -/
  | blTop
  /-- Top-clause middle copy loop `BM`. -/
  | bm
  /-- Top-clause right lower copy loop `BR_bot`. -/
  | brBot
  /-- Top-clause right upper copy loop `BR_top`. -/
  | brTop
  deriving DecidableEq

/-- Raw piece list for template `raw_h`. -/
@[expose]
def raw_h : List LoopPiece := [
  .seg 920 1400 .north 9,
  .pts [(880, 1720), (840, 1720), (800, 1720), (762, 1730), (742, 1710), (720, 1708),
    (701, 1712), (701, 1750), (701, 1788), (720, 1800), (760, 1800), (800, 1800), (830, 1800),
    (860, 1800), (890, 1800)],
  .seg 920 1800 .north 13,
  .pts [(890, 2280), (860, 2280), (830, 2280), (800, 2280), (760, 2281), (721, 2281),
    (701, 2298), (701, 2338), (720, 2361), (760, 2360), (800, 2360), (840, 2360), (880, 2360)],
  .seg 920 2360 .north 33,
  .pts [(890, 3640), (860, 3640), (830, 3640), (800, 3640), (760, 3641), (721, 3641),
    (701, 3658), (701, 3698), (720, 3721), (760, 3720), (800, 3720), (840, 3720), (880, 3720)],
  .seg 920 3720 .north 13,
  .pts [(880, 4200), (840, 4200), (800, 4200), (760, 4200), (720, 4200), (701, 4212),
    (701, 4250), (701, 4288), (720, 4292), (742, 4290), (762, 4270), (800, 4280), (830, 4280),
    (860, 4280), (890, 4280)],
  .seg 920 4280 .north 9,
  .seg 960 4600 .east 4,
  .seg 1080 4560 .south 8,
  .pts [(1110, 4280), (1140, 4280), (1170, 4280), (1200, 4280), (1238, 4270), (1258, 4290),
    (1280, 4292), (1299, 4288), (1299, 4250), (1299, 4212), (1280, 4200), (1240, 4200),
    (1200, 4200), (1160, 4200), (1120, 4200)],
  .seg 1080 4200 .south 13,
  .pts [(1120, 3720), (1160, 3720), (1200, 3720), (1240, 3720), (1280, 3721), (1299, 3698),
    (1299, 3658), (1279, 3641), (1240, 3641), (1200, 3640), (1170, 3640), (1140, 3640),
    (1110, 3640)],
  .seg 1080 3640 .south 33,
  .pts [(1120, 2360), (1160, 2360), (1200, 2360), (1240, 2360), (1280, 2361), (1299, 2338),
    (1299, 2298), (1279, 2281), (1240, 2281), (1200, 2280), (1170, 2280), (1140, 2280),
    (1110, 2280)],
  .seg 1080 2280 .south 13,
  .pts [(1110, 1800), (1140, 1800), (1170, 1800), (1200, 1800), (1240, 1800), (1280, 1800),
    (1299, 1788), (1299, 1750), (1299, 1712), (1280, 1708), (1258, 1710), (1238, 1730),
    (1200, 1720), (1160, 1720), (1120, 1720)],
  .seg 1080 1720 .south 9,
  .seg 1040 1400 .west 3
]

/-- Raw piece list for template `raw_u`. -/
@[expose]
def raw_u : List LoopPiece := [
  .seg 1200 920 .north 5,
  .seg 1240 1080 .east 2,
  .seg 1280 1120 .north 9,
  .pts [(1280, 1480), (1280, 1520), (1280, 1560), (1280, 1598), (1280, 1638), (1302, 1640),
    (1338, 1640), (1360, 1638), (1360, 1598), (1360, 1560), (1360, 1530), (1360, 1500),
    (1360, 1470)],
  .seg 1360 1440 .south 9,
  .seg 1360 1080 .east 15,
  .pts [(1920, 1120), (1920, 1160), (1920, 1200), (1920, 1240), (1919, 1280), (1942, 1299),
    (1982, 1299), (1999, 1279), (1999, 1240), (2000, 1200), (2000, 1170), (2000, 1140),
    (2000, 1110)],
  .seg 2000 1080 .east 31,
  .pts [(3200, 1120), (3200, 1160), (3200, 1200), (3200, 1240), (3199, 1280), (3222, 1299),
    (3262, 1299), (3279, 1279), (3279, 1240), (3280, 1200), (3280, 1170), (3280, 1140),
    (3280, 1110)],
  .seg 3280 1080 .east 15,
  .seg 3840 1120 .north 9,
  .pts [(3840, 1480), (3840, 1520), (3840, 1560), (3840, 1598), (3840, 1638), (3862, 1640),
    (3898, 1640), (3920, 1638), (3920, 1598), (3920, 1560), (3920, 1530), (3920, 1500),
    (3920, 1470)],
  .seg 3920 1440 .south 9,
  .seg 3920 1080 .east 3,
  .seg 4000 1040 .south 4,
  .seg 3960 920 .west 2,
  .seg 3920 880 .south 9,
  .pts [(3920, 530), (3920, 500), (3920, 470), (3920, 440), (3920, 402), (3920, 362),
    (3898, 360), (3862, 360), (3840, 362), (3840, 402), (3840, 440), (3840, 480), (3840, 520)],
  .seg 3840 560 .north 9,
  .seg 3840 920 .west 15,
  .pts [(3280, 890), (3280, 860), (3280, 830), (3280, 800), (3279, 760), (3279, 721),
    (3262, 701), (3222, 701), (3199, 720), (3200, 760), (3200, 800), (3200, 840), (3200, 880)],
  .seg 3200 920 .west 31,
  .pts [(2000, 890), (2000, 860), (2000, 830), (2000, 800), (1999, 760), (1999, 721),
    (1982, 701), (1942, 701), (1919, 720), (1920, 760), (1920, 800), (1920, 840), (1920, 880)],
  .seg 1920 920 .west 15,
  .seg 1360 880 .south 9,
  .pts [(1360, 530), (1360, 500), (1360, 470), (1360, 440), (1360, 402), (1360, 362),
    (1338, 360), (1302, 360), (1280, 362), (1280, 402), (1280, 440), (1280, 480), (1280, 520)],
  .seg 1280 560 .north 9,
  .seg 1280 920 .west 2
]

/-- Raw piece list for template `raw_a1`. -/
@[expose]
def raw_a1 : List LoopPiece := [
  .seg 1560 1560 .north 5,
  .pts [(1520, 1720), (1480, 1720), (1440, 1720), (1402, 1730), (1382, 1710), (1360, 1708),
    (1341, 1712), (1341, 1750), (1341, 1788), (1360, 1800), (1400, 1800), (1440, 1800),
    (1470, 1800), (1500, 1800), (1530, 1800)],
  .seg 1560 1800 .north 13,
  .pts [(1530, 2280), (1500, 2280), (1470, 2280), (1440, 2280), (1400, 2281), (1361, 2281),
    (1341, 2298), (1341, 2338), (1360, 2361), (1400, 2360), (1440, 2360), (1480, 2360),
    (1520, 2360)],
  .seg 1560 2360 .north 11,
  .seg 1600 2760 .east 9,
  .pts [(1920, 2800), (1920, 2840), (1920, 2880), (1920, 2920), (1919, 2960), (1942, 2979),
    (1982, 2979), (1999, 2959), (1999, 2920), (2000, 2880), (2000, 2850), (2000, 2820),
    (2000, 2790)],
  .seg 2000 2760 .east 10,
  .seg 2360 2720 .south 5,
  .pts [(2390, 2560), (2420, 2560), (2450, 2560), (2480, 2560), (2518, 2550), (2538, 2570),
    (2560, 2572), (2579, 2568), (2579, 2530), (2579, 2492), (2560, 2480), (2520, 2480),
    (2480, 2480), (2440, 2480), (2400, 2480)],
  .seg 2360 2480 .south 12,
  .pts [(2390, 2040), (2420, 2040), (2450, 2040), (2480, 2040), (2520, 2040), (2560, 2041),
    (2579, 2018), (2579, 1978), (2559, 1961), (2520, 1961), (2480, 1960), (2440, 1960),
    (2400, 1960)],
  .seg 2360 1960 .south 11,
  .seg 2320 1560 .west 9,
  .pts [(2000, 1520), (2000, 1480), (2000, 1440), (1999, 1400), (1999, 1361), (1982, 1341),
    (1942, 1341), (1919, 1360), (1920, 1400), (1920, 1440), (1920, 1470), (1920, 1500),
    (1920, 1530)],
  .seg 1920 1560 .west 9
]

/-- Raw piece list for template `raw_a2`. -/
@[expose]
def raw_a2 : List LoopPiece := [
  .seg 2840 1560 .north 11,
  .pts [(2810, 1960), (2780, 1960), (2750, 1960), (2720, 1960), (2680, 1961), (2641, 1961),
    (2621, 1978), (2621, 2018), (2640, 2041), (2680, 2040), (2720, 2040), (2760, 2040),
    (2800, 2040)],
  .seg 2840 2040 .north 12,
  .pts [(2810, 2480), (2780, 2480), (2750, 2480), (2720, 2480), (2680, 2480), (2640, 2480),
    (2621, 2492), (2621, 2530), (2621, 2568), (2640, 2572), (2662, 2570), (2682, 2550),
    (2720, 2560), (2760, 2560), (2800, 2560)],
  .seg 2840 2560 .north 6,
  .seg 2880 2760 .east 9,
  .pts [(3200, 2800), (3200, 2840), (3200, 2880), (3200, 2920), (3199, 2960), (3222, 2979),
    (3262, 2979), (3279, 2959), (3279, 2920), (3280, 2880), (3280, 2850), (3280, 2820),
    (3280, 2790)],
  .seg 3280 2760 .east 10,
  .seg 3640 2720 .south 10,
  .pts [(3670, 2360), (3700, 2360), (3730, 2360), (3760, 2360), (3800, 2360), (3840, 2361),
    (3859, 2338), (3859, 2298), (3839, 2281), (3800, 2281), (3760, 2280), (3720, 2280),
    (3680, 2280)],
  .seg 3640 2280 .south 13,
  .pts [(3680, 1800), (3720, 1800), (3760, 1800), (3800, 1800), (3840, 1800), (3859, 1788),
    (3859, 1750), (3859, 1712), (3840, 1708), (3818, 1710), (3798, 1730), (3760, 1720),
    (3730, 1720), (3700, 1720), (3670, 1720)],
  .seg 3640 1720 .south 5,
  .seg 3600 1560 .west 9,
  .pts [(3280, 1520), (3280, 1480), (3280, 1440), (3279, 1400), (3279, 1361), (3262, 1341),
    (3222, 1341), (3199, 1360), (3200, 1400), (3200, 1440), (3200, 1470), (3200, 1500),
    (3200, 1530)],
  .seg 3200 1560 .west 9
]

/-- Raw piece list for template `raw_a3`. -/
@[expose]
def raw_a3 : List LoopPiece := [
  .seg 2840 3240 .north 6,
  .pts [(2810, 3440), (2780, 3440), (2750, 3440), (2720, 3440), (2682, 3450), (2662, 3430),
    (2640, 3428), (2621, 3432), (2621, 3470), (2621, 3508), (2640, 3520), (2680, 3520),
    (2720, 3520), (2760, 3520), (2800, 3520)],
  .seg 2840 3520 .north 12,
  .pts [(2810, 3960), (2780, 3960), (2750, 3960), (2720, 3960), (2680, 3961), (2641, 3961),
    (2621, 3978), (2621, 4018), (2640, 4041), (2680, 4040), (2720, 4040), (2760, 4040),
    (2800, 4040)],
  .seg 2840 4040 .north 11,
  .seg 2880 4440 .east 9,
  .pts [(3200, 4480), (3200, 4520), (3200, 4560), (3200, 4600), (3199, 4640), (3222, 4659),
    (3262, 4659), (3279, 4639), (3279, 4600), (3280, 4560), (3280, 4530), (3280, 4500),
    (3280, 4470)],
  .seg 3280 4440 .east 10,
  .seg 3640 4400 .south 4,
  .pts [(3680, 4280), (3720, 4280), (3760, 4280), (3798, 4270), (3818, 4290), (3840, 4292),
    (3859, 4288), (3859, 4250), (3859, 4212), (3840, 4200), (3800, 4200), (3760, 4200),
    (3730, 4200), (3700, 4200), (3670, 4200)],
  .seg 3640 4200 .south 13,
  .pts [(3670, 3720), (3700, 3720), (3730, 3720), (3760, 3720), (3800, 3720), (3840, 3721),
    (3859, 3698), (3859, 3658), (3839, 3641), (3800, 3641), (3760, 3640), (3720, 3640),
    (3680, 3640)],
  .seg 3640 3640 .south 11,
  .seg 3600 3240 .west 9,
  .pts [(3280, 3200), (3280, 3160), (3280, 3120), (3279, 3080), (3279, 3041), (3262, 3021),
    (3222, 3021), (3199, 3040), (3200, 3080), (3200, 3120), (3200, 3150), (3200, 3180),
    (3200, 3210)],
  .seg 3200 3240 .west 9
]

/-- Raw piece list for template `raw_a4`. -/
@[expose]
def raw_a4 : List LoopPiece := [
  .seg 1560 3240 .north 11,
  .pts [(1530, 3640), (1500, 3640), (1470, 3640), (1440, 3640), (1400, 3641), (1361, 3641),
    (1341, 3658), (1341, 3698), (1360, 3721), (1400, 3720), (1440, 3720), (1480, 3720),
    (1520, 3720)],
  .seg 1560 3720 .north 13,
  .pts [(1520, 4200), (1480, 4200), (1440, 4200), (1400, 4200), (1360, 4200), (1341, 4212),
    (1341, 4250), (1341, 4288), (1360, 4292), (1382, 4290), (1402, 4270), (1440, 4280),
    (1470, 4280), (1500, 4280), (1530, 4280)],
  .seg 1560 4280 .north 5,
  .seg 1600 4440 .east 9,
  .pts [(1920, 4480), (1920, 4520), (1920, 4560), (1920, 4600), (1919, 4640), (1942, 4659),
    (1982, 4659), (1999, 4639), (1999, 4600), (2000, 4560), (2000, 4530), (2000, 4500),
    (2000, 4470)],
  .seg 2000 4440 .east 10,
  .seg 2360 4400 .south 10,
  .pts [(2390, 4040), (2420, 4040), (2450, 4040), (2480, 4040), (2520, 4040), (2560, 4041),
    (2579, 4018), (2579, 3978), (2559, 3961), (2520, 3961), (2480, 3960), (2440, 3960),
    (2400, 3960)],
  .seg 2360 3960 .south 12,
  .pts [(2390, 3520), (2420, 3520), (2450, 3520), (2480, 3520), (2520, 3520), (2560, 3520),
    (2579, 3508), (2579, 3470), (2579, 3432), (2560, 3428), (2538, 3430), (2518, 3450),
    (2480, 3440), (2440, 3440), (2400, 3440)],
  .seg 2360 3440 .south 6,
  .seg 2320 3240 .west 9,
  .pts [(2000, 3200), (2000, 3160), (2000, 3120), (1999, 3080), (1999, 3041), (1982, 3021),
    (1942, 3021), (1919, 3040), (1920, 3080), (1920, 3120), (1920, 3150), (1920, 3180),
    (1920, 3210)],
  .seg 1920 3240 .west 9
]

/-- Raw piece list for template `raw_uCross`. -/
@[expose]
def raw_uCross : List LoopPiece := [
  .seg 2480 2840 .north 9,
  .seg 2520 3160 .east 2,
  .pts [(2560, 3190), (2560, 3220), (2560, 3250), (2560, 3280), (2560, 3318), (2560, 3358),
    (2582, 3360), (2618, 3360), (2640, 3358), (2640, 3318), (2640, 3280), (2640, 3240),
    (2640, 3200)],
  .seg 2640 3160 .east 3,
  .seg 2720 3120 .south 8,
  .seg 2680 2840 .west 2,
  .pts [(2640, 2800), (2640, 2760), (2640, 2720), (2640, 2682), (2640, 2642), (2618, 2640),
    (2582, 2640), (2560, 2642), (2560, 2682), (2560, 2720), (2560, 2750), (2560, 2780),
    (2560, 2810)],
  .seg 2560 2840 .west 2
]

/-- Raw piece list for template `raw_uTapPos`. -/
@[expose]
def raw_uTapPos : List LoopPiece := [
  .seg 1560 1560 .north 19,
  .pts [(1530, 2280), (1500, 2280), (1470, 2280), (1440, 2280), (1400, 2281), (1361, 2281),
    (1341, 2298), (1341, 2338), (1360, 2361), (1400, 2360), (1440, 2360), (1480, 2360),
    (1520, 2360)],
  .seg 1560 2360 .north 47,
  .pts [(1520, 4200), (1480, 4200), (1440, 4200), (1400, 4200), (1360, 4200), (1341, 4212),
    (1341, 4250), (1341, 4288), (1360, 4292), (1382, 4290), (1402, 4270), (1440, 4280),
    (1470, 4280), (1500, 4280), (1530, 4280)],
  .seg 1560 4280 .north 5,
  .seg 1600 4440 .east 9,
  .pts [(1920, 4470), (1920, 4500), (1920, 4530), (1920, 4560), (1920, 4600), (1919, 4640),
    (1942, 4659), (1982, 4659), (1999, 4639), (1999, 4600), (2000, 4560), (2000, 4520),
    (2000, 4480)],
  .seg 2000 4440 .east 42,
  .seg 3640 4400 .south 4,
  .pts [(3670, 4280), (3700, 4280), (3730, 4280), (3760, 4280), (3798, 4270), (3818, 4290),
    (3840, 4292), (3859, 4288), (3859, 4250), (3859, 4212), (3840, 4200), (3800, 4200),
    (3760, 4200), (3720, 4200), (3680, 4200)],
  .seg 3640 4200 .south 13,
  .pts [(3680, 3720), (3720, 3720), (3760, 3720), (3800, 3720), (3840, 3721), (3859, 3698),
    (3859, 3658), (3839, 3641), (3800, 3641), (3760, 3640), (3730, 3640), (3700, 3640),
    (3670, 3640)],
  .seg 3640 3640 .south 47,
  .pts [(3670, 1800), (3700, 1800), (3730, 1800), (3760, 1800), (3800, 1800), (3840, 1800),
    (3859, 1788), (3859, 1750), (3859, 1712), (3840, 1708), (3818, 1710), (3798, 1730),
    (3760, 1720), (3720, 1720), (3680, 1720)],
  .seg 3640 1720 .south 5,
  .seg 3600 1560 .west 51
]

/-- Raw piece list for template `raw_uTapNeg`. -/
@[expose]
def raw_uTapNeg : List LoopPiece := [
  .seg 1560 1560 .north 19,
  .pts [(1530, 2280), (1500, 2280), (1470, 2280), (1440, 2280), (1400, 2281), (1361, 2281),
    (1341, 2298), (1341, 2338), (1360, 2361), (1400, 2360), (1440, 2360), (1480, 2360),
    (1520, 2360)],
  .seg 1560 2360 .north 47,
  .pts [(1520, 4200), (1480, 4200), (1440, 4200), (1400, 4200), (1360, 4200), (1341, 4212),
    (1341, 4250), (1341, 4288), (1360, 4292), (1382, 4290), (1402, 4270), (1440, 4280),
    (1470, 4280), (1500, 4280), (1530, 4280)],
  .seg 1560 4280 .north 5,
  .seg 1600 4440 .east 9,
  .pts [(1920, 4480), (1920, 4520), (1920, 4560), (1920, 4600), (1919, 4640), (1942, 4659),
    (1982, 4659), (1999, 4639), (1999, 4600), (2000, 4560), (2000, 4530), (2000, 4500),
    (2000, 4470)],
  .seg 2000 4440 .east 42,
  .seg 3640 4400 .south 4,
  .pts [(3680, 4280), (3720, 4280), (3760, 4280), (3798, 4270), (3818, 4290), (3840, 4292),
    (3859, 4288), (3859, 4250), (3859, 4212), (3840, 4200), (3800, 4200), (3760, 4200),
    (3730, 4200), (3700, 4200), (3670, 4200)],
  .seg 3640 4200 .south 13,
  .pts [(3680, 3720), (3720, 3720), (3760, 3720), (3800, 3720), (3840, 3721), (3859, 3698),
    (3859, 3658), (3839, 3641), (3800, 3641), (3760, 3640), (3730, 3640), (3700, 3640),
    (3670, 3640)],
  .seg 3640 3640 .south 47,
  .pts [(3670, 1800), (3700, 1800), (3730, 1800), (3760, 1800), (3800, 1800), (3840, 1800),
    (3859, 1788), (3859, 1750), (3859, 1712), (3840, 1708), (3818, 1710), (3798, 1730),
    (3760, 1720), (3720, 1720), (3680, 1720)],
  .seg 3640 1720 .south 5,
  .seg 3600 1560 .west 51
]

/-- Raw piece list for template `raw_d1`. -/
@[expose]
def raw_d1 : List LoopPiece := [
  .seg 1760 1760 .north 14,
  .seg 1800 2280 .east 42,
  .seg 3440 2240 .south 13,
  .seg 3400 1760 .west 41
]

/-- Raw piece list for template `raw_d2`. -/
@[expose]
def raw_d2 : List LoopPiece := [
  .seg 1760 2400 .north 14,
  .seg 1800 2920 .east 42,
  .seg 3440 2880 .south 13,
  .seg 3400 2400 .west 41
]

/-- Raw piece list for template `raw_d3`. -/
@[expose]
def raw_d3 : List LoopPiece := [
  .seg 1760 3040 .north 14,
  .seg 1800 3560 .east 42,
  .seg 3440 3520 .south 13,
  .seg 3400 3040 .west 41
]

/-- Raw piece list for template `raw_d4`. -/
@[expose]
def raw_d4 : List LoopPiece := [
  .seg 1760 3680 .north 14,
  .seg 1800 4200 .east 37,
  .seg 3240 4160 .south 13,
  .seg 3200 3680 .west 36
]

/-- Raw piece list for template `raw_blBot`. -/
@[expose]
def raw_blBot : List LoopPiece := [
  .seg 1560 1560 .north 5,
  .pts [(1520, 1720), (1480, 1720), (1440, 1720), (1402, 1730), (1382, 1710), (1360, 1708),
    (1341, 1712), (1341, 1750), (1341, 1788), (1360, 1800), (1400, 1800), (1440, 1800),
    (1470, 1800), (1500, 1800), (1530, 1800)],
  .seg 1560 1800 .north 11,
  .seg 1600 2200 .east 9,
  .pts [(1920, 2230), (1920, 2260), (1920, 2290), (1920, 2320), (1920, 2360), (1919, 2400),
    (1942, 2419), (1982, 2419), (1999, 2399), (1999, 2360), (2000, 2320), (2000, 2280),
    (2000, 2240)],
  .seg 2000 2200 .east 31,
  .pts [(3200, 2240), (3200, 2280), (3200, 2320), (3200, 2360), (3199, 2400), (3222, 2419),
    (3262, 2419), (3279, 2399), (3279, 2360), (3280, 2320), (3280, 2290), (3280, 2260),
    (3280, 2230)],
  .seg 3280 2200 .east 10,
  .seg 3640 2160 .south 16,
  .seg 3600 1560 .west 41,
  .pts [(2000, 1520), (2000, 1480), (2000, 1440), (1999, 1400), (1999, 1361), (1982, 1341),
    (1942, 1341), (1919, 1360), (1920, 1400), (1920, 1440), (1920, 1470), (1920, 1500),
    (1920, 1530)],
  .seg 1920 1560 .west 9
]

/-- Raw piece list for template `raw_blTop`. -/
@[expose]
def raw_blTop : List LoopPiece := [
  .seg 1560 2680 .north 10,
  .seg 1600 3040 .east 100,
  .seg 5560 3000 .south 3,
  .pts [(5600, 2920), (5640, 2920), (5680, 2920), (5720, 2920), (5760, 2920), (5779, 2908),
    (5779, 2870), (5779, 2832), (5760, 2828), (5738, 2830), (5718, 2850), (5680, 2840),
    (5650, 2840), (5620, 2840), (5590, 2840)],
  .seg 5560 2840 .south 5,
  .seg 5520 2680 .west 57,
  .pts [(3280, 2650), (3280, 2620), (3280, 2590), (3280, 2560), (3279, 2520), (3279, 2481),
    (3262, 2461), (3222, 2461), (3199, 2480), (3200, 2520), (3200, 2560), (3200, 2600),
    (3200, 2640)],
  .seg 3200 2680 .west 31,
  .pts [(2000, 2640), (2000, 2600), (2000, 2560), (1999, 2520), (1999, 2481), (1982, 2461),
    (1942, 2461), (1919, 2480), (1920, 2520), (1920, 2560), (1920, 2590), (1920, 2620),
    (1920, 2650)],
  .seg 1920 2680 .west 9
]

/-- Raw piece list for template `raw_bm`. -/
@[expose]
def raw_bm : List LoopPiece := [
  .seg 4760 1560 .north 5,
  .pts [(4720, 1720), (4680, 1720), (4640, 1720), (4602, 1730), (4582, 1710), (4560, 1708),
    (4541, 1712), (4541, 1750), (4541, 1788), (4560, 1800), (4600, 1800), (4640, 1800),
    (4670, 1800), (4700, 1800), (4730, 1800)],
  .seg 4760 1800 .north 20,
  .seg 4800 2560 .east 25,
  .pts [(5760, 2600), (5760, 2640), (5760, 2680), (5760, 2718), (5760, 2758), (5782, 2760),
    (5818, 2760), (5840, 2758), (5840, 2718), (5840, 2680), (5840, 2650), (5840, 2620),
    (5840, 2590)],
  .seg 5840 2560 .east 26,
  .seg 6840 2520 .south 25,
  .seg 6800 1560 .west 41,
  .pts [(5200, 1520), (5200, 1480), (5200, 1440), (5199, 1400), (5199, 1361), (5182, 1341),
    (5142, 1341), (5119, 1360), (5120, 1400), (5120, 1440), (5120, 1470), (5120, 1500),
    (5120, 1530)],
  .seg 5120 1560 .west 9
]

/-- Raw piece list for template `raw_brBot`. -/
@[expose]
def raw_brBot : List LoopPiece := [
  .seg 7960 1560 .north 5,
  .pts [(7920, 1720), (7880, 1720), (7840, 1720), (7802, 1730), (7782, 1710), (7760, 1708),
    (7741, 1712), (7741, 1750), (7741, 1788), (7760, 1800), (7800, 1800), (7840, 1800),
    (7870, 1800), (7900, 1800), (7930, 1800)],
  .seg 7960 1800 .north 11,
  .seg 8000 2200 .east 9,
  .pts [(8320, 2230), (8320, 2260), (8320, 2290), (8320, 2320), (8320, 2360), (8319, 2400),
    (8342, 2419), (8382, 2419), (8399, 2399), (8399, 2360), (8400, 2320), (8400, 2280),
    (8400, 2240)],
  .seg 8400 2200 .east 31,
  .pts [(9600, 2240), (9600, 2280), (9600, 2320), (9600, 2360), (9599, 2400), (9622, 2419),
    (9662, 2419), (9679, 2399), (9679, 2360), (9680, 2320), (9680, 2290), (9680, 2260),
    (9680, 2230)],
  .seg 9680 2200 .east 10,
  .seg 10040 2160 .south 16,
  .seg 10000 1560 .west 41,
  .pts [(8400, 1520), (8400, 1480), (8400, 1440), (8399, 1400), (8399, 1361), (8382, 1341),
    (8342, 1341), (8319, 1360), (8320, 1400), (8320, 1440), (8320, 1470), (8320, 1500),
    (8320, 1530)],
  .seg 8320 1560 .west 9
]

/-- Raw piece list for template `raw_brTop`. -/
@[expose]
def raw_brTop : List LoopPiece := [
  .seg 6040 2680 .north 5,
  .pts [(6000, 2840), (5960, 2840), (5920, 2840), (5882, 2850), (5862, 2830), (5840, 2828),
    (5821, 2832), (5821, 2870), (5821, 2908), (5840, 2920), (5880, 2920), (5920, 2920),
    (5950, 2920), (5980, 2920), (6010, 2920)],
  .seg 6040 2920 .north 4,
  .seg 6080 3040 .east 100,
  .seg 10040 3000 .south 9,
  .seg 10000 2680 .west 9,
  .pts [(9680, 2650), (9680, 2620), (9680, 2590), (9680, 2560), (9679, 2520), (9679, 2481),
    (9662, 2461), (9622, 2461), (9599, 2480), (9600, 2520), (9600, 2560), (9600, 2600),
    (9600, 2640)],
  .seg 9600 2680 .west 31,
  .pts [(8400, 2640), (8400, 2600), (8400, 2560), (8399, 2520), (8399, 2481), (8382, 2461),
    (8342, 2461), (8319, 2480), (8320, 2520), (8320, 2560), (8320, 2590), (8320, 2620),
    (8320, 2650)],
  .seg 8320 2680 .west 57
]

/-- Concrete piece list of each of the 18 variable-cycle templates. -/
@[expose]
def templatePieces : TemplateId → List LoopPiece
  | .h => raw_h
  | .u => raw_u
  | .a1 => raw_a1
  | .a2 => raw_a2
  | .a3 => raw_a3
  | .a4 => raw_a4
  | .uCross => raw_uCross
  | .uTapPos => raw_uTapPos
  | .uTapNeg => raw_uTapNeg
  | .d1 => raw_d1
  | .d2 => raw_d2
  | .d3 => raw_d3
  | .d4 => raw_d4
  | .blBot => raw_blBot
  | .blTop => raw_blTop
  | .bm => raw_bm
  | .brBot => raw_brBot
  | .brTop => raw_brTop

/-- Exact half-length (number of green/blue store pairs) of each cycle template. -/
@[expose]
def templateHalfLen : TemplateId → ℕ
  | .h => 136
  | .u => 158
  | .a1 => 88
  | .a2 => 88
  | .a3 => 88
  | .a4 => 88
  | .uCross => 26
  | .uTapPos => 163
  | .uTapNeg => 163
  | .d1 => 55
  | .d2 => 55
  | .d3 => 55
  | .d4 => 50
  | .blBot => 93
  | .blTop => 128
  | .bm => 96
  | .brBot => 93
  | .brTop => 128

/-- Exact bounding box of each cycle template (before cell-grid translation). -/
@[expose]
def templateBBox : TemplateId → NBox
  | .h => ⟨701, 1299, 1400, 4600⟩
  | .u => ⟨1200, 4000, 360, 1640⟩
  | .a1 => ⟨1341, 2579, 1341, 2979⟩
  | .a2 => ⟨2621, 3859, 1341, 2979⟩
  | .a3 => ⟨2621, 3859, 3021, 4659⟩
  | .a4 => ⟨1341, 2579, 3021, 4659⟩
  | .uCross => ⟨2480, 2720, 2640, 3360⟩
  | .uTapPos => ⟨1341, 3859, 1560, 4659⟩
  | .uTapNeg => ⟨1341, 3859, 1560, 4659⟩
  | .d1 => ⟨1760, 3440, 1760, 2280⟩
  | .d2 => ⟨1760, 3440, 2400, 2920⟩
  | .d3 => ⟨1760, 3440, 3040, 3560⟩
  | .d4 => ⟨1760, 3240, 3680, 4200⟩
  | .blBot => ⟨1341, 3640, 1341, 2419⟩
  | .blTop => ⟨1560, 5779, 2461, 3040⟩
  | .bm => ⟨4541, 6840, 1341, 2760⟩
  | .brBot => ⟨7741, 10040, 1341, 2419⟩
  | .brTop => ⟨5821, 10040, 2461, 3040⟩

/-- Every cycle template passes `checkLoopCycle`. -/
theorem templatePieces_cycle_ok (t : TemplateId) : checkLoopCycle (templatePieces t) = true := by
  cases t <;> decide

/-- Every piece of every cycle template is valid. -/
theorem templatePieces_valid (t : TemplateId) :
    (templatePieces t).all checkPieceValid = true := by
  cases t <;> decide

/-- Exact flattened length of every cycle template (`2 * templateHalfLen t`). -/
theorem templatePieces_length (t : TemplateId) :
    (flattenPieces (templatePieces t)).length = 2 * templateHalfLen t := by
  rw [length_flattenPieces]
  cases t <;> decide

/-- Exact bounding box equality `loopBBox (templatePieces t) = templateBBox t`. -/
theorem templatePieces_bbox (t : TemplateId) :
    loopBBox (templatePieces t) = templateBBox t := by
  cases t <;> rfl

end LoopTemplates

section HardnessTemplatePiecesAPI

/-- Exact bounding box bounds for `templateBBox .h`. -/
theorem templateBBox_h : templateBBox .h = ⟨701, 1299, 1400, 4600⟩ := rfl
/-- Exact bounding box bounds for `templateBBox .u`. -/
theorem templateBBox_u : templateBBox .u = ⟨1200, 4000, 360, 1640⟩ := rfl

/-- Explicit half-length values for all 18 cycle templates. -/
theorem templateHalfLen_values :
    templateHalfLen .h = 136 ∧ templateHalfLen .u = 158 ∧
    templateHalfLen .a1 = 88 ∧ templateHalfLen .a2 = 88 ∧
    templateHalfLen .a3 = 88 ∧ templateHalfLen .a4 = 88 ∧
    templateHalfLen .uCross = 26 ∧ templateHalfLen .uTapPos = 163 ∧
    templateHalfLen .uTapNeg = 163 ∧ templateHalfLen .d1 = 55 ∧
    templateHalfLen .d2 = 55 ∧ templateHalfLen .d3 = 55 ∧
    templateHalfLen .d4 = 50 ∧ templateHalfLen .blBot = 93 ∧
    templateHalfLen .blTop = 128 ∧ templateHalfLen .bm = 96 ∧
    templateHalfLen .brBot = 93 ∧ templateHalfLen .brTop = 128 := by
  decide

/-- Half-length equation for `.h`. -/
theorem templateHalfLen_h : templateHalfLen .h = 136 := rfl
/-- Half-length equation for `.u`. -/
theorem templateHalfLen_u : templateHalfLen .u = 158 := rfl
/-- Half-length equation for `.a1`. -/
theorem templateHalfLen_a1 : templateHalfLen .a1 = 88 := rfl
/-- Half-length equation for `.a2`. -/
theorem templateHalfLen_a2 : templateHalfLen .a2 = 88 := rfl
/-- Half-length equation for `.a3`. -/
theorem templateHalfLen_a3 : templateHalfLen .a3 = 88 := rfl
/-- Half-length equation for `.a4`. -/
theorem templateHalfLen_a4 : templateHalfLen .a4 = 88 := rfl
/-- Half-length equation for `.uCross`. -/
theorem templateHalfLen_uCross : templateHalfLen .uCross = 26 := rfl
/-- Half-length equation for `.uTapPos`. -/
theorem templateHalfLen_uTapPos : templateHalfLen .uTapPos = 163 := rfl
/-- Half-length equation for `.uTapNeg`. -/
theorem templateHalfLen_uTapNeg : templateHalfLen .uTapNeg = 163 := rfl
/-- Half-length equation for `.d1`. -/
theorem templateHalfLen_d1 : templateHalfLen .d1 = 55 := rfl
/-- Half-length equation for `.d2`. -/
theorem templateHalfLen_d2 : templateHalfLen .d2 = 55 := rfl
/-- Half-length equation for `.d3`. -/
theorem templateHalfLen_d3 : templateHalfLen .d3 = 55 := rfl
/-- Half-length equation for `.d4`. -/
theorem templateHalfLen_d4 : templateHalfLen .d4 = 50 := rfl
/-- Half-length equation for `.blBot`. -/
theorem templateHalfLen_blBot : templateHalfLen .blBot = 93 := rfl
/-- Half-length equation for `.blTop`. -/
theorem templateHalfLen_blTop : templateHalfLen .blTop = 128 := rfl
/-- Half-length equation for `.bm`. -/
theorem templateHalfLen_bm : templateHalfLen .bm = 96 := rfl
/-- Half-length equation for `.brBot`. -/
theorem templateHalfLen_brBot : templateHalfLen .brBot = 93 := rfl
/-- Half-length equation for `.brTop`. -/
theorem templateHalfLen_brTop : templateHalfLen .brTop = 128 := rfl

end HardnessTemplatePiecesAPI

end Papers.arxiv_2503_02715
