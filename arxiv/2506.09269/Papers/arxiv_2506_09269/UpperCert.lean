module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Duc Bui, "Straight-line Orthogonal
   Drawing of Complete Ternary Tree Requires $O(n^{1.032})$ Area", arXiv:2506.09269,
   https://arxiv.org/abs/2506.09269. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09269.Defs
public import Papers.arxiv_2506_09269.UpperBound
public import Papers.arxiv_2506_09269.LowerBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2506_09269.Sym12
import Papers.arxiv_2506_09269.ParetoDP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certified $O(n^{1.032})$ Upper Bound and Main Area Bounds

This module instantiates the log-space convex half-space polygon verifier from
`Papers.arxiv_2506_09269.UpperBound` with a 94-knot, 93-segment fixed-point certificate
`upperCert` achieving `δ = 56684 / 100000`. Checking `checkLogPolyCert upperCert = true` by pure
kernel `decide` (no `native_decide`) proves `N^∞(T) ≤ Δ(T, 56684 / 100000)` unconditionally under
standard Lean axioms, yielding the paper's headline `$O(n^{1.032})$` upper bound (and the
Section 3 `$O(n^{1.051})$` bound) for both `minSubtreeSepArea` and `minArea`.

## Main definitions

- `Papers.arxiv_2506_09269.upperCert`: 94-knot log-convex polygon certificate for
  `δ = 56684 / 100000`.

## Main results

- `Papers.arxiv_2506_09269.upperCert_valid`: kernel-checked `checkLogPolyCert upperCert = true`.
- `Papers.arxiv_2506_09269.upper_bound_area_1032`: headline `$O(n^{1.032})$` area upper bound
  for `minSubtreeSepArea` and `minArea` (`main.tex:1-6, 46-54, 593-671`).
- `Papers.arxiv_2506_09269.upper_bound_area_1051`: `$O(n^{1.051})$` area upper bound
  (`main.tex:346-351`).
- `Papers.arxiv_2506_09269.main_area_bounds`: combined `$O(n^{1.032})$` upper bound and
  `$\Omega(n^{1.031})$` subtree-separated lower bound (`main.tex:46-54`).
-/

namespace Papers.arxiv_2506_09269

public section

/-- The 94 knots `(X_k, Y_k)` (scaled by `10^5`) of the log-space convex polygon certificate
approximating the shifted limiting curve `Δ(P^∞(S), d) ∩ C({(w, h)})`. -/
@[expose] def upperCertPts : Array (ℤ × ℤ) := #[
  (48200, 2021458), (258200, 1597347), (294200, 1524676), (330200, 1452039),
  (351800, 1408486), (374000, 1363759), (405800, 1299786), (431000, 1249220),
  (451400, 1208413), (468800, 1173735), (483800, 1143968), (497000, 1117899),
  (509000, 1094326), (519800, 1073236), (530000, 1053448), (539600, 1034959),
  (548600, 1017763), (557000, 1001852), (564800, 987211), (572000, 973826),
  (579200, 960577), (585800, 948564), (592400, 936690), (598400, 926024),
  (604400, 915492), (609800, 906135), (615200, 896900), (620600, 887795),
  (626000, 878828), (630800, 870977), (635600, 863246), (640400, 855638),
  (645200, 848159), (650000, 840813), (654800, 833603), (659600, 826534),
  (663800, 820467), (668000, 814512), (672200, 808672), (676400, 802947),
  (680600, 797339), (684800, 791848), (689000, 786475), (693200, 781221),
  (697400, 776084), (701600, 771065), (705800, 766161), (710000, 761373),
  (714200, 756697), (718400, 752132), (723200, 747048), (728000, 742102),
  (732800, 737289), (737600, 732605), (742400, 728045), (747800, 723056),
  (753200, 718209), (758600, 713495), (764000, 708908), (770000, 703948),
  (776000, 699123), (782000, 694424), (788600, 689389), (795200, 684483),
  (802400, 679266), (810200, 673759), (818000, 668388), (826400, 662743),
  (835400, 656838), (845000, 650684), (855200, 644293), (866000, 637673),
  (877400, 630828), (889400, 623763), (902600, 616136), (916400, 608303),
  (931400, 599929), (947600, 591027), (965600, 581280), (985400, 570705),
  (1007000, 559315), (1031600, 546491), (1059200, 532255), (1091000, 516004),
  (1128200, 497149), (1172600, 474800), (1227800, 447175), (1301000, 410707),
  (1409000, 357080), (1512200, 305926), (1563800, 280364), (1589600, 267585),
  (1615400, 254807), (2089400, 20113)
]

/-- The 93 per-segment Construction 1/2 witnesses for `upperCert`. -/
@[expose] def upperCertSegs : Array SegCert := #[
  ⟨true, ⟨⟨92, 9342⟩, ⟨0, 2699⟩⟩, ⟨⟨92, 394⟩, ⟨2, 5745⟩⟩⟩,
  ⟨true, ⟨⟨92, 394⟩, ⟨2, 5745⟩⟩, ⟨⟨89, 9529⟩, ⟨3, 9575⟩⟩⟩,
  ⟨true, ⟨⟨89, 9529⟩, ⟨3, 9575⟩⟩, ⟨⟨88, 7724⟩, ⟨5, 4051⟩⟩⟩,
  ⟨true, ⟨⟨88, 7724⟩, ⟨5, 4051⟩⟩, ⟨⟨88, 3502⟩, ⟨6, 1065⟩⟩⟩,
  ⟨true, ⟨⟨88, 3502⟩, ⟨6, 1065⟩⟩, ⟨⟨87, 9201⟩, ⟨6, 9874⟩⟩⟩,
  ⟨true, ⟨⟨87, 9201⟩, ⟨6, 9874⟩⟩, ⟨⟨87, 3271⟩, ⟨8, 6370⟩⟩⟩,
  ⟨true, ⟨⟨87, 3271⟩, ⟨8, 6370⟩⟩, ⟨⟨86, 7899⟩, ⟨10, 2942⟩⟩⟩,
  ⟨true, ⟨⟨86, 7899⟩, ⟨10, 2942⟩⟩, ⟨⟨86, 2305⟩, ⟨11, 9236⟩⟩⟩,
  ⟨true, ⟨⟨86, 2305⟩, ⟨11, 9236⟩⟩, ⟨⟨85, 6745⟩, ⟨13, 5572⟩⟩⟩,
  ⟨true, ⟨⟨85, 6745⟩, ⟨13, 5572⟩⟩, ⟨⟨85, 1315⟩, ⟨15, 982⟩⟩⟩,
  ⟨true, ⟨⟨85, 1315⟩, ⟨15, 982⟩⟩, ⟨⟨84, 5719⟩, ⟨16, 6052⟩⟩⟩,
  ⟨true, ⟨⟨84, 5719⟩, ⟨16, 6052⟩⟩, ⟨⟨84, 349⟩, ⟨18, 1227⟩⟩⟩,
  ⟨true, ⟨⟨84, 349⟩, ⟨18, 1227⟩⟩, ⟨⟨83, 4686⟩, ⟨19, 6227⟩⟩⟩,
  ⟨true, ⟨⟨83, 4686⟩, ⟨19, 6227⟩⟩, ⟨⟨82, 9160⟩, ⟨21, 1339⟩⟩⟩,
  ⟨true, ⟨⟨82, 9160⟩, ⟨21, 1339⟩⟩, ⟨⟨82, 3253⟩, ⟨22, 6473⟩⟩⟩,
  ⟨true, ⟨⟨82, 3253⟩, ⟨22, 6473⟩⟩, ⟨⟨81, 7392⟩, ⟨24, 1637⟩⟩⟩,
  ⟨true, ⟨⟨81, 7392⟩, ⟨24, 1637⟩⟩, ⟨⟨81, 1491⟩, ⟨25, 7192⟩⟩⟩,
  ⟨true, ⟨⟨81, 1491⟩, ⟨25, 7192⟩⟩, ⟨⟨80, 5573⟩, ⟨27, 1637⟩⟩⟩,
  ⟨true, ⟨⟨80, 5573⟩, ⟨27, 1637⟩⟩, ⟨⟨79, 9953⟩, ⟨28, 5591⟩⟩⟩,
  ⟨true, ⟨⟨79, 9953⟩, ⟨28, 5591⟩⟩, ⟨⟨79, 3632⟩, ⟨30, 591⟩⟩⟩,
  ⟨true, ⟨⟨79, 3632⟩, ⟨30, 591⟩⟩, ⟨⟨78, 7671⟩, ⟨31, 4341⟩⟩⟩,
  ⟨true, ⟨⟨78, 7671⟩, ⟨31, 4341⟩⟩, ⟨⟨78, 1430⟩, ⟨32, 8091⟩⟩⟩,
  ⟨true, ⟨⟨78, 1430⟩, ⟨32, 8091⟩⟩, ⟨⟨77, 5395⟩, ⟨34, 591⟩⟩⟩,
  ⟨true, ⟨⟨77, 5395⟩, ⟨34, 591⟩⟩, ⟨⟨76, 9167⟩, ⟨35, 3533⟩⟩⟩,
  ⟨true, ⟨⟨76, 9167⟩, ⟨35, 3533⟩⟩, ⟨⟨76, 3101⟩, ⟨36, 6390⟩⟩⟩,
  ⟨true, ⟨⟨76, 3101⟩, ⟨36, 6390⟩⟩, ⟨⟨75, 6848⟩, ⟨37, 9247⟩⟩⟩,
  ⟨true, ⟨⟨75, 6848⟩, ⟨37, 9247⟩⟩, ⟨⟨75, 400⟩, ⟨39, 2104⟩⟩⟩,
  ⟨true, ⟨⟨75, 400⟩, ⟨39, 2104⟩⟩, ⟨⟨74, 3533⟩, ⟨40, 4961⟩⟩⟩,
  ⟨true, ⟨⟨74, 3533⟩, ⟨40, 4961⟩⟩, ⟨⟨73, 7335⟩, ⟨41, 6390⟩⟩⟩,
  ⟨true, ⟨⟨73, 7335⟩, ⟨41, 6390⟩⟩, ⟨⟨73, 1042⟩, ⟨42, 7819⟩⟩⟩,
  ⟨true, ⟨⟨73, 1042⟩, ⟨42, 7819⟩⟩, ⟨⟨72, 4331⟩, ⟨43, 9247⟩⟩⟩,
  ⟨true, ⟨⟨72, 4331⟩, ⟨43, 9247⟩⟩, ⟨⟨71, 7458⟩, ⟨45, 676⟩⟩⟩,
  ⟨true, ⟨⟨71, 7458⟩, ⟨45, 676⟩⟩, ⟨⟨71, 445⟩, ⟨46, 2104⟩⟩⟩,
  ⟨true, ⟨⟨71, 445⟩, ⟨46, 2104⟩⟩, ⟨⟨70, 3210⟩, ⟨47, 3533⟩⟩⟩,
  ⟨true, ⟨⟨70, 3210⟩, ⟨47, 3533⟩⟩, ⟨⟨69, 5814⟩, ⟨48, 4961⟩⟩⟩,
  ⟨true, ⟨⟨69, 5814⟩, ⟨48, 4961⟩⟩, ⟨⟨68, 9213⟩, ⟨49, 4341⟩⟩⟩,
  ⟨true, ⟨⟨68, 9213⟩, ⟨49, 4341⟩⟩, ⟨⟨68, 2388⟩, ⟨50, 3091⟩⟩⟩,
  ⟨true, ⟨⟨68, 2388⟩, ⟨50, 3091⟩⟩, ⟨⟨67, 5376⟩, ⟨51, 1841⟩⟩⟩,
  ⟨true, ⟨⟨67, 5376⟩, ⟨51, 1841⟩⟩, ⟨⟨66, 8184⟩, ⟨52, 591⟩⟩⟩,
  ⟨true, ⟨⟨66, 8184⟩, ⟨52, 591⟩⟩, ⟨⟨66, 744⟩, ⟨52, 9341⟩⟩⟩,
  ⟨true, ⟨⟨66, 744⟩, ⟨52, 9341⟩⟩, ⟨⟨65, 2962⟩, ⟨53, 8091⟩⟩⟩,
  ⟨true, ⟨⟨65, 2962⟩, ⟨53, 8091⟩⟩, ⟨⟨64, 5262⟩, ⟨54, 6081⟩⟩⟩,
  ⟨true, ⟨⟨64, 5262⟩, ⟨54, 6081⟩⟩, ⟨⟨63, 7504⟩, ⟨55, 3859⟩⟩⟩,
  ⟨true, ⟨⟨63, 7504⟩, ⟨55, 3859⟩⟩, ⟨⟨62, 9419⟩, ⟨56, 1637⟩⟩⟩,
  ⟨true, ⟨⟨62, 9419⟩, ⟨56, 1637⟩⟩, ⟨⟨62, 858⟩, ⟨56, 9414⟩⟩⟩,
  ⟨true, ⟨⟨62, 858⟩, ⟨56, 9414⟩⟩, ⟨⟨61, 2494⟩, ⟨57, 7192⟩⟩⟩,
  ⟨true, ⟨⟨61, 2494⟩, ⟨57, 7192⟩⟩, ⟨⟨60, 3734⟩, ⟨58, 4473⟩⟩⟩,
  ⟨true, ⟨⟨60, 3734⟩, ⟨58, 4473⟩⟩, ⟨⟨59, 4932⟩, ⟨59, 1473⟩⟩⟩,
  ⟨true, ⟨⟨59, 4932⟩, ⟨59, 1473⟩⟩, ⟨⟨58, 6330⟩, ⟨59, 8473⟩⟩⟩,
  ⟨true, ⟨⟨58, 6330⟩, ⟨59, 8473⟩⟩, ⟨⟨57, 6380⟩, ⟨60, 6473⟩⟩⟩,
  ⟨true, ⟨⟨57, 6380⟩, ⟨60, 6473⟩⟩, ⟨⟨56, 6026⟩, ⟨61, 4066⟩⟩⟩,
  ⟨true, ⟨⟨56, 6026⟩, ⟨61, 4066⟩⟩, ⟨⟨55, 5958⟩, ⟨62, 1339⟩⟩⟩,
  ⟨true, ⟨⟨55, 5958⟩, ⟨62, 1339⟩⟩, ⟨⟨54, 6167⟩, ⟨62, 8612⟩⟩⟩,
  ⟨true, ⟨⟨54, 6167⟩, ⟨62, 8612⟩⟩, ⟨⟨53, 6221⟩, ⟨63, 5394⟩⟩⟩,
  ⟨true, ⟨⟨53, 6221⟩, ⟨63, 5394⟩⟩, ⟨⟨52, 4528⟩, ⟨64, 2671⟩⟩⟩,
  ⟨true, ⟨⟨52, 4528⟩, ⟨64, 2671⟩⟩, ⟨⟨51, 3187⟩, ⟨64, 9594⟩⟩⟩,
  ⟨true, ⟨⟨51, 3187⟩, ⟨64, 9594⟩⟩, ⟨⟨50, 2183⟩, ⟨65, 6517⟩⟩⟩,
  ⟨true, ⟨⟨50, 2183⟩, ⟨65, 6517⟩⟩, ⟨⟨49, 1502⟩, ⟨66, 3195⟩⟩⟩,
  ⟨true, ⟨⟨49, 1502⟩, ⟨66, 3195⟩⟩, ⟨⟨47, 8564⟩, ⟨67, 315⟩⟩⟩,
  ⟨true, ⟨⟨47, 8564⟩, ⟨67, 315⟩⟩, ⟨⟨46, 5833⟩, ⟨67, 6982⟩⟩⟩,
  ⟨true, ⟨⟨46, 5833⟩, ⟨67, 6982⟩⟩, ⟨⟨45, 3460⟩, ⟨68, 3420⟩⟩⟩,
  ⟨true, ⟨⟨45, 3460⟩, ⟨68, 3420⟩⟩, ⟨⟨44, 231⟩, ⟨69, 278⟩⟩⟩,
  ⟨true, ⟨⟨44, 231⟩, ⟨69, 278⟩⟩, ⟨⟨42, 7436⟩, ⟨69, 6749⟩⟩⟩,
  ⟨true, ⟨⟨42, 7436⟩, ⟨69, 6749⟩⟩, ⟨⟨41, 3871⟩, ⟨70, 3596⟩⟩⟩,
  ⟨true, ⟨⟨41, 3871⟩, ⟨70, 3596⟩⟩, ⟨⟨39, 9591⟩, ⟨71, 775⟩⟩⟩,
  ⟨true, ⟨⟨39, 9591⟩, ⟨71, 775⟩⟩, ⟨⟨38, 5771⟩, ⟨71, 7617⟩⟩⟩,
  ⟨true, ⟨⟨38, 5771⟩, ⟨71, 7617⟩⟩, ⟨⟨37, 1273⟩, ⟨72, 4736⟩⟩⟩,
  ⟨true, ⟨⟨37, 1273⟩, ⟨72, 4736⟩⟩, ⟨⟨35, 6207⟩, ⟨73, 2033⟩⟩⟩,
  ⟨true, ⟨⟨35, 6207⟩, ⟨73, 2033⟩⟩, ⟨⟨34, 1747⟩, ⟨73, 9306⟩⟩⟩,
  ⟨true, ⟨⟨34, 1747⟩, ⟨73, 9306⟩⟩, ⟨⟨32, 7611⟩, ⟨74, 6727⟩⟩⟩,
  ⟨true, ⟨⟨32, 7611⟩, ⟨74, 6727⟩⟩, ⟨⟨31, 3035⟩, ⟨75, 4189⟩⟩⟩,
  ⟨true, ⟨⟨31, 3035⟩, ⟨75, 4189⟩⟩, ⟨⟨29, 8031⟩, ⟨76, 1656⟩⟩⟩,
  ⟨true, ⟨⟨29, 8031⟩, ⟨76, 1656⟩⟩, ⟨⟨28, 2624⟩, ⟨76, 9064⟩⟩⟩,
  ⟨true, ⟨⟨28, 2624⟩, ⟨76, 9064⟩⟩, ⟨⟨26, 7613⟩, ⟨77, 6491⟩⟩⟩,
  ⟨true, ⟨⟨26, 7613⟩, ⟨77, 6491⟩⟩, ⟨⟨25, 2563⟩, ⟨78, 3779⟩⟩⟩,
  ⟨true, ⟨⟨25, 2563⟩, ⟨78, 3779⟩⟩, ⟨⟨23, 6889⟩, ⟨79, 1242⟩⟩⟩,
  ⟨true, ⟨⟨23, 6889⟩, ⟨79, 1242⟩⟩, ⟨⟨22, 1614⟩, ⟨79, 8742⟩⟩⟩,
  ⟨true, ⟨⟨22, 1614⟩, ⟨79, 8742⟩⟩, ⟨⟨20, 6334⟩, ⟨80, 6213⟩⟩⟩,
  ⟨true, ⟨⟨20, 6334⟩, ⟨80, 6213⟩⟩, ⟨⟨19, 798⟩, ⟨81, 3798⟩⟩⟩,
  ⟨true, ⟨⟨19, 798⟩, ⟨81, 3798⟩⟩, ⟨⟨17, 5111⟩, ⟨82, 1410⟩⟩⟩,
  ⟨true, ⟨⟨17, 5111⟩, ⟨82, 1410⟩⟩, ⟨⟨15, 9299⟩, ⟨82, 9145⟩⟩⟩,
  ⟨true, ⟨⟨15, 9299⟩, ⟨82, 9145⟩⟩, ⟨⟨14, 3721⟩, ⟨83, 6689⟩⟩⟩,
  ⟨true, ⟨⟨14, 3721⟩, ⟨83, 6689⟩⟩, ⟨⟨12, 7567⟩, ⟨84, 4388⟩⟩⟩,
  ⟨true, ⟨⟨12, 7567⟩, ⟨84, 4388⟩⟩, ⟨⟨11, 989⟩, ⟨85, 2225⟩⟩⟩,
  ⟨true, ⟨⟨11, 989⟩, ⟨85, 2225⟩⟩, ⟨⟨9, 4625⟩, ⟨86, 202⟩⟩⟩,
  ⟨true, ⟨⟨9, 4625⟩, ⟨86, 202⟩⟩, ⟨⟨7, 8345⟩, ⟨86, 7743⟩⟩⟩,
  ⟨true, ⟨⟨7, 8345⟩, ⟨86, 7743⟩⟩, ⟨⟨6, 2258⟩, ⟨87, 5248⟩⟩⟩,
  ⟨true, ⟨⟨6, 2258⟩, ⟨87, 5248⟩⟩, ⟨⟨4, 2710⟩, ⟨88, 5492⟩⟩⟩,
  ⟨true, ⟨⟨4, 2710⟩, ⟨88, 5492⟩⟩, ⟨⟨2, 3457⟩, ⟨90, 1970⟩⟩⟩,
  ⟨true, ⟨⟨2, 3457⟩, ⟨90, 1970⟩⟩, ⟨⟨1, 6355⟩, ⟨92, 107⟩⟩⟩,
  ⟨true, ⟨⟨1, 6355⟩, ⟨92, 107⟩⟩, ⟨⟨1, 2805⟩, ⟨92, 651⟩⟩⟩,
  ⟨false, ⟨⟨2, 4385⟩, ⟨91, 108⟩⟩, ⟨⟨2, 852⟩, ⟨92, 8⟩⟩⟩,
  ⟨false, ⟨⟨2, 852⟩, ⟨92, 8⟩⟩, ⟨⟨0, 673⟩, ⟨92, 10000⟩⟩⟩
]

/-- The complete 94-knot fixed-point log-convex polygon certificate for
`δ = 56684 / 100000`. -/
@[expose] def upperCert : LogPolyCert where
  coordScale := 100000
  interpScale := 10000
  expScale := 1000000000
  deltaNum := 56684
  pts := upperCertPts
  segs := upperCertSegs

/-- Kernel-verified validity of `upperCert`: `checkLogPolyCert upperCert = true`. -/
theorem upperCert_valid : checkLogPolyCert upperCert = true := by decide

/-- Exponent bound `2 * (56684 / 100000 + 4 / 100000) / log 3 < 1.032`. -/
theorem upperCert_exponent_lt :
    2 * (upperCert.delta + (4 / 100000 : ℝ)) / Real.log 3 < 1032 / 1000 := by
  have hlog3 : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog3_pos : 0 < Real.log 3 := by linarith
  have hdelta : upperCert.delta = 56684 / 100000 := by
    rw [LogPolyCert.delta_eq_div]; dsimp [upperCert]
  rw [hdelta, div_lt_iff₀ hlog3_pos]
  linarith

/-- Headline Upper Bound Theorem (`main.tex:1-6, 46-54, 593-671`):
every complete ternary tree `T_l` with `n = (3^l - 1) / 2` nodes admits a straight-line orthogonal
drawing (in fact a symmetric 1-2 subtree-separated drawing) in a grid of area `O(n^1.032)`. -/
theorem upper_bound_area_1032 :
    (fun l => (minSubtreeSepArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1032 / 1000 : ℝ)) ∧
    (fun l => (minArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1032 / 1000 : ℝ)) := by
  obtain ⟨hne, hge1, hinf⟩ := checkLogPolyCert_sound upperCert_valid
  have hδ : 0 ≤ upperCert.delta := upperCert.delta_nonneg
  obtain ⟨hsub, harea⟩ := upper_bound_area_of_advanceInf hne hge1 hδ
    (ε := (4 / 100000 : ℝ)) (by norm_num) hinf
  have hrpow_O :
      (fun l => (numNodes l : ℝ) ^ (2 * (upperCert.delta + 4 / 100000) / Real.log 3))
        =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1032 / 1000 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.2 ⟨1, fun l hl => ?_⟩⟩
    have hn1 : (1 : ℝ) ≤ (numNodes l : ℝ) := by
      have h2 := two_mul_numNodes_add_one l
      have h3 : 3 ≤ 3 ^ l := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      have : 1 ≤ numNodes l := by omega
      exact_mod_cast this
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 upperCert_exponent_lt.le
  exact ⟨hsub.trans hrpow_O, harea.trans hrpow_O⟩

/-- Preliminary `$O(n^1.051)$` upper bound (`main.tex:346-351`), obtained as a direct
corollary of `upper_bound_area_1032` since `1.032 ≤ 1.051`. -/
theorem upper_bound_area_1051 :
    (fun l => (minSubtreeSepArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1051 / 1000 : ℝ)) ∧
    (fun l => (minArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1051 / 1000 : ℝ)) := by
  obtain ⟨hsub, harea⟩ := upper_bound_area_1032
  have hrpow_O :
      (fun l => (numNodes l : ℝ) ^ (1032 / 1000 : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1051 / 1000 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.2 ⟨1, fun l hl => ?_⟩⟩
    have hn1 : (1 : ℝ) ≤ (numNodes l : ℝ) := by
      have h2 := two_mul_numNodes_add_one l
      have h3 : 3 ≤ 3 ^ l := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      have : 1 ≤ numNodes l := by omega
      exact_mod_cast this
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  exact ⟨hsub.trans hrpow_O, harea.trans hrpow_O⟩

/-- Combined headline area bounds (`main.tex:1-6, 46-54`):
1. Every complete ternary tree `T_l` admits a straight-line orthogonal drawing (and a
   subtree-separated drawing) of area `O(n^1.032)`.
2. Every straight-line orthogonal drawing of `T_l` satisfying the subtree separation property
   (with or without middle-line / empty-top-ray restrictions) requires area `Ω(n^1.031)`. -/
theorem main_area_bounds :
    (fun l => (minSubtreeSepArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1032 / 1000 : ℝ)) ∧
    (fun l => (minArea l : ℝ)) =O[Filter.atTop]
      (fun l => (numNodes l : ℝ) ^ (1032 / 1000 : ℝ)) ∧
    (fun l => (numNodes l : ℝ) ^ (1031 / 1000 : ℝ)) =O[Filter.atTop]
      (fun l => (minSubtreeSepArea l : ℝ)) ∧
    (fun l => (numNodes l : ℝ) ^ (1031 / 1000 : ℝ)) =O[Filter.atTop]
      (fun l => (minGeneralSubtreeSepArea l : ℝ)) :=
  ⟨upper_bound_area_1032.1, upper_bound_area_1032.2,
    lower_bound_area_isBigO.2, lower_bound_general_subtreeSep_isBigO.2⟩

/-! ## Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate joint witness on `T_3` (13 nodes): there exist distinct Pareto-optimal
straight-line orthogonal drawings `(5, 5)` and `(7, 4)` of `T_3` satisfying subtree separation,
root-on-middle-line, empty top ray, and vertical symmetry, with `minSubtreeSepArea 3 ≤ 25`. -/
theorem witness_ternary_level3 :
    IsParetoOptimal 3 5 5 ∧ IsParetoOptimal 3 7 4 ∧
      minSubtreeSepArea 3 ≤ 25 ∧ minArea 3 ≤ 25 := by
  have h55 : IsParetoOptimal 3 5 5 :=
    (isParetoOptimal_three_iff 5 5).2 (Or.inl rfl)
  have h74 : IsParetoOptimal 3 7 4 :=
    (isParetoOptimal_three_iff 7 4).2 (Or.inr rfl)
  have hfit : TreeFits 3 5 5 := (isParetoOptimal_iff 3 5 5).1 h55 |>.1
  have hsub : minSubtreeSepArea 3 ≤ 25 := minSubtreeSepArea_le hfit
  have hgen : minGeneralSubtreeSepArea 3 ≤ minSubtreeSepArea 3 :=
    minGeneralSubtreeSepArea_le_minSubtreeSepArea ⟨5, 5, hfit⟩
  rcases (treeFits_iff 3 5 5).1 hfit with ⟨l', hl', hw, hh, D, hsep, _, _⟩
  cases hl'
  have harea : minArea 3 ≤ minGeneralSubtreeSepArea 3 :=
    minArea_le_minGeneralSubtreeSepArea ⟨5, 5, hw, hh, D, hsep⟩
  exact ⟨h55, h74, hsub, le_trans harea (le_trans hgen hsub)⟩

end

end Papers.arxiv_2506_09269
