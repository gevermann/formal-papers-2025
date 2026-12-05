module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.FeedbackEdgeDynamics

import Mathlib.Tactic.Positivity

/-!
# Generation-1 Vicsek Quadrant Adjacency Matrix and Certified Spectral Separation

This module defines the 20-site lower-left quadrant of the generation-1 Vicsek fractal lattice,
its reflection-sector adjacency matrix `quadAdjMat`, and exact integer Ritz-vector certificates
that certify eigenvalue enclosures, residual bounds, and pairwise spectral separation across all
80 signed eigenvalues of the symmetry-reduced blocks under standard Lean axioms.

## Main definitions

* `quadCoords`, `quadCoord`, `isQuadXAdj`, `isQuadYAdj`, `isQuadXCenter`, `isQuadYCenter`:
  combinatorial coordinates, cardinal adjacencies, and reflection-boundary flags for the 20-site
  quadrant of `vicsekFractal 1`.
* `quadAdjMat`: the $20 \times 20$ real symmetric quadrant adjacency matrix with reflection signs
  $s_x, s_y$.
* `listSumSq`, `checkQuadRes`, `checkPairDisjoint`: exact integer norm-squared, residual, and
  interval-separation checkers.
* `certs58pp`, `certs58pm`, `certs67pp`, `certs67pm`: 20-element integer Ritz-vector tables for
  the $(a, b) = (5, 8)$ and $(a, b) = (6, 7)$ reflection sectors.

## Main results

* `quadAdjMat_apply`, `quadAdjMat_isHermitian`: entry formula and Hermitian symmetry of
  `quadAdjMat`.
* `certs58pp_ok`, `certs58pm_ok`, `certs67pp_ok`, `certs67pm_ok`, `disjoint58_ok`,
  `disjoint67_ok`: decidably verified residual and spectral-separation certificates.
* `listSumSq_eq`, `quadAdjMat_eigs_of_certs`: bridge from the integer certificates and bounded
  vertical-coupling perturbations to certified simple eigenvalues and residual bounds.

## Source correspondence

* `arxiv_v3.tex` (`arXiv:2507.17295v3`):
  * Fig. 5 & Supp. Mat. Section S11 (fractal-lattice feedback-enforced edge localization on the
    Vicsek fractal).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped Matrix

section VicsekQuadrantCerts

/-- Integer coordinates $(x, y) \in \{0, \dots, 5\}^2$ of the 20 sites in the lower-left quadrant
of the generation-1 Vicsek fractal. -/
@[expose] def quadCoords : List (ℤ × ℤ) :=
  [(4,0), (5,0), (4,1), (5,1), (4,2), (5,2), (4,3), (5,3), (0,4), (0,5),
   (1,4), (1,5), (2,4), (2,5), (3,4), (3,5), (4,4), (4,5), (5,4), (5,5)]

/-- Coordinate lookup for the $k$-th site of the generation-1 Vicsek lower-left quadrant. -/
@[expose] def quadCoord (k : Fin 20) : ℤ × ℤ := quadCoords.getD k.val (0, 0)

/-- Boolean horizontal nearest-neighbor adjacency predicate on the 20-site quadrant. -/
@[expose] def isQuadXAdj (i j : Fin 20) : Bool :=
  let (x, y) := quadCoord i; let (x', y') := quadCoord j
  y == y' && (x + 1 == x' || x' + 1 == x)

/-- Boolean vertical nearest-neighbor adjacency predicate on the 20-site quadrant. -/
@[expose] def isQuadYAdj (i j : Fin 20) : Bool :=
  let (x, y) := quadCoord i; let (x', y') := quadCoord j
  x == x' && (y + 1 == y' || y' + 1 == y)

/-- Boolean flag indicating whether quadrant site `i` lies on the horizontal reflection boundary
$x = 5$. -/
@[expose] def isQuadXCenter (i : Fin 20) : Bool := (quadCoord i).1 == 5

/-- Boolean flag indicating whether quadrant site `i` lies on the vertical reflection boundary
$y = 5$. -/
@[expose] def isQuadYCenter (i : Fin 20) : Bool := (quadCoord i).2 == 5

/-- The $20 \times 20$ real symmetric quadrant adjacency matrix with horizontal hopping `a`,
vertical hopping `b`, and reflection-boundary signs `sx`, `sy`. -/
noncomputable def quadAdjMat (a b sx sy : ℝ) : Matrix (Fin 20) (Fin 20) ℝ :=
  Matrix.of fun i j ↦
    (if isQuadXAdj i j then a else 0) + (if i = j ∧ isQuadXCenter i then a * sx else 0) +
    (if isQuadYAdj i j then b else 0) + (if i = j ∧ isQuadYCenter i then b * sy else 0)

/-- Entrywise formula for `quadAdjMat`. -/
@[simp] theorem quadAdjMat_apply (a b sx sy : ℝ) (i j : Fin 20) :
    quadAdjMat a b sx sy i j =
      (if isQuadXAdj i j then a else 0) + (if i = j ∧ isQuadXCenter i then a * sx else 0) +
      (if isQuadYAdj i j then b else 0) + (if i = j ∧ isQuadYCenter i then b * sy else 0) := by
  rfl

private lemma isQuadXAdj_symm (i j : Fin 20) : isQuadXAdj i j = isQuadXAdj j i := by
  revert i j; decide

private lemma isQuadYAdj_symm (i j : Fin 20) : isQuadYAdj i j = isQuadYAdj j i := by
  revert i j; decide

/-- The quadrant adjacency matrix `quadAdjMat a b sx sy` is real symmetric (Hermitian). -/
theorem quadAdjMat_isHermitian (a b sx sy : ℝ) : (quadAdjMat a b sx sy).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j
  simp only [Matrix.transpose_apply, quadAdjMat_apply]
  rw [isQuadXAdj_symm j i, isQuadYAdj_symm j i]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private def quadXNbrTbl : List (List Nat) :=
  [[1],[0],[3],[2],[5],[4],[7],[6],[10],[11],[8,12],[9,13],[10,14],[11,15],[12,16],[13,17],
   [14,18],[15,19],[16],[17]]

private def quadYNbrTbl : List (List Nat) :=
  [[2],[3],[0,4],[1,5],[2,6],[3,7],[4,16],[5,18],[9],[8],[11],[10],[13],[12],[15],[14],
   [6,17],[16],[7,19],[18]]

private def quadXNbrs (i : Fin 20) : List (Fin 20) :=
  (quadXNbrTbl.getD i.val []).map fun n ↦ ⟨n % 20, Nat.mod_lt _ (by omega)⟩

private def quadYNbrs (i : Fin 20) : List (Fin 20) :=
  (quadYNbrTbl.getD i.val []).map fun n ↦ ⟨n % 20, Nat.mod_lt _ (by omega)⟩

private lemma quadXNbrs_nodup : ∀ i : Fin 20, (quadXNbrs i).Nodup := by decide
private lemma quadYNbrs_nodup : ∀ i : Fin 20, (quadYNbrs i).Nodup := by decide
private lemma mem_quadXNbrs : ∀ i j : Fin 20, j ∈ quadXNbrs i ↔ isQuadXAdj i j = true := by decide
private lemma mem_quadYNbrs : ∀ i j : Fin 20, j ∈ quadYNbrs i ↔ isQuadYAdj i j = true := by decide

private def quadRowInt (a b sx sy : ℤ) (v : List ℤ) (i : Fin 20) : ℤ :=
  let vi := v.getD i.val 0
  let xs := ((quadXNbrs i).map fun j ↦ v.getD j.val 0).sum
  let ys := ((quadYNbrs i).map fun j ↦ v.getD j.val 0).sum
  a * (xs + if isQuadXCenter i then sx * vi else 0) +
  b * (ys + if isQuadYCenter i then sy * vi else 0)

private lemma list_sum_map_eq_sum_ite (l : List (Fin 20)) (hl : l.Nodup) (p : Fin 20 → Bool)
    (hp : ∀ j, j ∈ l ↔ p j = true) (f : Fin 20 → ℝ) :
    (l.map f).sum = ∑ j : Fin 20, (if p j then f j else 0) := by
  rw [← List.sum_toFinset _ hl, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp [hp j]

private lemma quadRowInt_eq (a b sx sy : ℤ) (v : List ℤ) (i : Fin 20) :
    (quadRowInt a b sx sy v i : ℝ) = (quadAdjMat a b sx sy *ᵥ fun q ↦ (v.getD q.val 0 : ℝ)) i := by
  let f : Fin 20 → ℝ := fun q ↦ (v.getD q.val 0 : ℝ)
  have hsum_c : ∀ (p : Bool) (c : ℝ), ∑ j : Fin 20, (if i = j ∧ p then c else 0) * f j =
      (if p then c * f i else 0) := fun p c ↦ by
    rw [Finset.sum_eq_single i]
    · by_cases hc : p = true <;> simp [hc]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_adj : ∀ (p : Fin 20 → Bool) (c : ℝ),
      ∑ j : Fin 20, (if p j then c else 0) * f j = c * ∑ j : Fin 20, (if p j then f j else 0) :=
    fun p c ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hx : (((quadXNbrs i).map fun j ↦ v.getD j.val 0).sum : ℝ) =
      ∑ j : Fin 20, (if isQuadXAdj i j then f j else 0) := by
    rw [Int.cast_list_sum, List.map_map]
    exact list_sum_map_eq_sum_ite _ (quadXNbrs_nodup i) (isQuadXAdj i) (mem_quadXNbrs i) f
  have hy : (((quadYNbrs i).map fun j ↦ v.getD j.val 0).sum : ℝ) =
      ∑ j : Fin 20, (if isQuadYAdj i j then f j else 0) := by
    rw [Int.cast_list_sum, List.map_map]
    exact list_sum_map_eq_sum_ite _ (quadYNbrs_nodup i) (isQuadYAdj i) (mem_quadYNbrs i) f
  rw [Matrix.mulVec, dotProduct]; simp only [quadAdjMat_apply, add_mul, Finset.sum_add_distrib]
  rw [hsum_adj, hsum_adj, hsum_c, hsum_c, ← hx, ← hy]; dsimp [quadRowInt, f]
  by_cases hx0 : isQuadXCenter i = true <;> by_cases hy0 : isQuadYCenter i = true <;>
    simp [hx0, hy0] <;> ring

/-- Exact integer sum of squares of the entries of a list of integers. -/
@[expose] def listSumSq : List ℤ → ℤ
  | [] => 0 | x :: xs => x * x + listSumSq xs

private def quadResSq (a b sy s mu : ℤ) (v : List ℤ) : List (Fin 20) → ℤ
  | [] => 0
  | i :: rest => let d := s * quadRowInt a b 1 sy v i - mu * v.getD i.val 0
                 d * d + quadResSq a b sy s mu v rest

/-- Decidable certificate checker verifying that `xs` consists of 20 approximate eigenpairs
`(s, mu, rad, v)` of `quadAdjMat a b 1 sy` whose squared residual is strictly bounded by
`(rad / 10000)^2 * ‖v‖_2^2`. -/
def checkQuadRes (a b sy : ℤ) (xs : List (ℤ × ℤ × ℤ × List ℤ)) : Bool :=
  xs.length == 20 && xs.all fun (s, mu, rad, v) ↦ 0 < s && 0 < rad && v.length == 20 &&
    quadResSq a b sy s mu v (List.finRange 20) * 100000000 < (s * rad) * (s * rad) * listSumSq v

private def pairOk (pert : ℤ) (x y : ℤ × ℤ × ℤ) : Bool :=
  0 < x.1 && 0 < x.2.2 && 0 < y.1 && 0 < y.2.2 &&
  (x.2.2 + y.2.2 + 2 * pert) * x.1 * y.1 <
    (Int.natAbs (y.2.1 * x.1 - x.2.1 * y.1) : ℤ) * 10000

private def checkPairwise (pert : ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => true | x :: xs => xs.all (pairOk pert x) && checkPairwise pert xs

/-- Decidable pairwise disjointness checker verifying that the 80 signed eigenvalue enclosure
intervals derived from `(pp, pm)` remain pairwise disjoint under perturbation margin
`pert / 10000`. -/
def checkPairDisjoint (pert : ℤ) (pp pm : List (ℤ × ℤ × ℤ × List ℤ)) : Bool :=
  checkPairwise pert ((pp.map fun (s, m, r, _) ↦ (s, m, r)) ++
    (pp.map fun (s, m, r, _) ↦ (s, -m, r)) ++ (pm.map fun (s, m, r, _) ↦ (s, m, r)) ++
    (pm.map fun (s, m, r, _) ↦ (s, -m, r)))

/-- Twenty integer Ritz-vector certificates `(s, mu, rad, v)` for `quadAdjMat 5 8 1 1`. -/
@[expose] def certs58pp : List (ℤ × ℤ × ℤ × List ℤ) := [
  (1200,-21111,237,[-227,140,411,-253,-519,317,533,-317,-18,11,46,-28,-99,58,208,-112,-455,182,
    246,-94]),
  (400,-5599,831,[99,-62,-134,86,83,-57,25,-2,-65,40,117,-73,-148,91,150,-92,-126,73,45,-27]),
  (150,-1814,1726,[-40,25,45,-28,-11,6,-33,21,-46,28,66,-41,-48,30,2,-3,47,-22,-30,14]),
  (4000,-33616,47,[1100,-553,-809,240,-400,657,818,-1091,-1642,1014,1138,-699,848,-541,-1699,
    1116,222,-402,660,-153]),
  (150,-903,1087,[-9,-39,31,60,-52,-63,47,59,-18,11,4,-2,17,-11,-6,7,-20,2,-48,20]),
  (400,-1999,444,[-154,93,38,-20,142,-91,-70,45,-139,86,1,-1,140,-84,-6,-4,-127,104,78,-64]),
  (400,-793,424,[130,54,-66,-128,-33,99,12,63,-137,85,-82,50,89,-55,134,-83,-9,7,-161,84]),
  (150,-37,1005,[-6,-60,38,43,-22,8,-42,-34,-43,27,-41,24,7,-1,42,-34,45,-11,41,-20]),
  (150,331,929,[-52,33,-35,21,29,-18,54,-33,-35,15,-40,39,-44,4,14,28,6,-59,-4,30]),
  (150,534,927,[30,10,7,-21,-14,-11,-6,32,-29,29,-67,20,-51,61,-66,8,-8,38,9,-28]),
  (150,679,851,[-34,10,-26,21,7,5,27,-26,26,34,-31,-66,52,61,-20,-59,24,12,-20,12]),
  (150,974,613,[-38,-68,12,11,41,63,-18,-25,-9,-6,-2,16,-19,4,-29,13,-40,39,-56,39]),
  (150,1126,1156,[-28,28,-44,26,-30,7,11,-5,-32,-52,36,56,-4,-10,-25,-48,44,56,-16,-27]),
  (1200,12090,141,[-319,128,-482,281,-463,351,-321,232,215,353,-131,-198,-162,-226,166,364,-86,
    112,-4,-180]),
  (150,1903,1202,[11,-7,22,-14,33,-20,42,-26,38,61,-2,-3,-36,-61,8,4,50,52,-31,-36]),
  (400,5517,305,[-103,-173,-69,-126,63,77,129,172,-21,-35,-2,-7,27,30,28,-1,52,-76,31,-170]),
  (150,2527,1452,[13,17,16,18,10,-1,5,-25,-39,-63,-30,-49,15,25,42,68,17,29,-39,-44]),
  (150,3008,1794,[25,40,37,60,30,49,9,14,21,33,29,47,21,34,1,1,-17,-35,-28,-57]),
  (150,3205,1721,[15,24,24,40,25,43,15,33,-21,-34,-36,-58,-39,-63,-29,-49,-6,-22,14,1]),
  (50000,1211205,8,[2517,4025,5105,8098,7881,12245,11105,16401,1070,1725,2425,3885,4460,7002,
    7982,11698,15495,18185,20225,22517]) ]

/-- Twenty integer Ritz-vector certificates `(s, mu, rad, v)` for `quadAdjMat 5 8 1 (-1)`. -/
@[expose] def certs58pm : List (ℤ × ℤ × ℤ × List ℤ) := [
  (400,-8827,639,[6,-4,-15,9,30,-17,-57,29,45,-73,-83,134,106,-170,-113,176,109,-145,-46,57]),
  (150,-2914,2020,[-8,5,17,-10,-26,16,36,-21,32,-51,-41,67,21,-35,15,-20,-49,56,27,-30]),
  (150,-2462,1630,[-35,22,58,-36,-62,39,44,-30,-26,43,19,-30,13,-23,-24,47,-9,-18,14,-2]),
  (400,-5688,600,[-87,53,122,-74,-83,48,-4,11,100,-162,-26,41,-94,152,49,-80,83,-130,-71,109]),
  (1200,-12209,143,[311,-172,-288,132,-28,101,260,-307,292,-478,172,-259,-227,316,-215,485,-111,
    -183,318,-227]),
  (150,-1298,804,[48,-36,-30,31,-35,2,67,-12,-17,25,-10,24,-3,-12,35,-17,-30,-42,-23,70]),
  (150,-1042,1048,[21,11,-25,-30,19,49,-22,-56,-24,40,-30,48,-10,18,14,-28,35,-47,48,-38]),
  (400,-1915,380,[67,57,-75,-111,48,126,-32,-73,64,-97,94,-164,109,-159,56,-113,17,-3,-17,83]),
  (400,-1512,352,[-83,64,-1,-19,95,-43,-17,7,-83,-60,159,83,-169,-124,168,83,-91,-74,46,-1]),
  (150,-484,573,[16,44,-34,-55,32,34,0,0,-9,13,-15,26,-23,36,-28,46,-32,52,-34,55]),
  (15000,-23660,14,[5320,-3339,1038,-579,-5163,3167,-2000,1202,-4445,-2652,5646,3706,-3265,-1621,
    -2022,-564,4805,4132,-2906,-1817]),
  (15000,23559,10,[-5493,-561,-728,3674,3054,-559,1677,-5343,-5476,-3372,3676,2307,2940,1907,
    -5803,-3361,614,945,1801,4187]),
  (150,408,937,[-20,-69,37,32,12,37,-56,-50,35,22,-16,-8,-30,-14,23,26,0,34,12,47]),
  (150,844,1040,[-44,34,-52,30,-11,1,43,-23,54,33,8,4,-53,-34,-13,-11,56,24,-30,-14]),
  (4000,33541,44,[-1304,-284,-1189,695,-377,1321,-32,100,-1431,-884,-985,-609,753,465,1503,929,
    281,174,-1259,-809]),
  (400,4128,569,[-59,-190,42,-89,170,104,112,53,64,39,69,42,11,5,-55,-41,-59,-66,-139,-108]),
  (150,1702,1091,[-32,4,-48,23,-50,45,-51,44,37,23,47,29,23,15,-18,-9,-50,-22,22,5]),
  (400,5398,853,[-47,-49,-49,-22,-21,55,-22,95,-96,-59,-164,-101,-184,-114,-151,-94,-75,-46,59,
    14]),
  (1200,20973,266,[275,450,319,529,92,177,-229,-312,-17,-11,-44,-27,-92,-56,-190,-109,-397,-195,
    -520,-251]), (400,8932,917,[53,85,94,151,115,184,111,176,1,0,2,1,8,4,26,13,86,32,128,47]) ]

/-- Twenty integer Ritz-vector certificates `(s, mu, rad, v)` for `quadAdjMat 6 7 1 1`. -/
@[expose] def certs67pp : List (ℤ × ℤ × ℤ × List ℤ) := [
  (150,-2528,1927,[21,-13,-40,25,54,-33,-62,36,9,-5,-18,11,29,-17,-43,24,65,-28,-32,13]),
  (4000,-58073,60,[-866,537,1335,-833,-1188,761,478,-379,848,-525,-1441,892,1597,-993,-1265,807,
    522,-425,-60,108]),
  (150,-1828,1404,[44,-27,-53,33,20,-13,29,-16,44,-27,-58,36,32,-20,17,-9,-56,28,31,-15]),
  (400,-3348,399,[131,-79,-89,50,-67,53,124,-101,-151,93,102,-62,80,-54,-151,107,6,-43,49,-4]),
  (400,-2018,457,[-147,94,26,-22,147,-82,-62,24,-140,87,16,-12,140,-82,-38,13,-123,101,97,-71]),
  (400,-1124,284,[29,92,-91,-141,128,163,-100,-174,63,-38,14,-12,-56,41,-36,10,61,-15,142,-57]),
  (400,-297,442,[-150,17,1,112,54,-127,101,-37,133,-100,100,-26,-115,17,-106,138,-33,-71,75,-7]),
  (400,170,390,[15,-90,78,59,-61,-24,-61,12,100,24,-21,-143,65,157,-158,-105,46,142,66,-105]),
  (400,724,310,[59,-150,144,39,-56,3,-161,7,-47,-81,80,124,-74,-120,38,66,8,19,131,-92]),
  (150,376,915,[-50,-27,5,56,4,-6,1,-56,-35,37,-58,13,-4,21,32,-23,45,-41,33,1]),
  (1200,5879,136,[-247,178,-325,184,-138,72,167,-77,-313,-392,202,503,-108,-19,-268,-369,321,461,
    -203,-166]),
  (400,2257,334,[-82,-51,-23,73,1,66,-33,-77,102,-70,177,-103,185,-113,129,-87,38,-17,-34,46]),
  (1200,9397,137,[-193,352,-518,258,-607,159,-298,304,164,266,-97,-154,-110,-175,157,258,13,27,
    176,-270]),
  (400,3433,462,[-125,-153,-22,51,54,190,-74,-27,9,50,-45,2,-76,3,-68,88,-123,99,-136,82]),
  (60,635,3152,[-4,2,-7,4,-11,7,-15,10,-16,-25,1,3,14,26,-7,-4,-20,-20,12,16]),
  (4000,58190,58,[-944,-1560,-624,-1096,586,756,1194,1517,-435,-727,-208,-406,406,458,657,509,
    594,-585,73,-1937]),
  (150,2409,1583,[20,32,20,28,1,-8,-11,-40,-37,-60,-29,-47,13,23,37,67,9,34,-41,-26]),
  (60,1204,4315,[-9,-15,-14,-22,-11,-18,-3,-4,-9,-14,-13,-21,-10,-16,-2,-2,7,13,12,23]),
  (150,3208,1894,[17,28,29,47,30,51,20,38,-20,-32,-33,-53,-35,-58,-25,-44,-2,-19,17,0]),
  (60,1450,4008,[-2,-4,-5,-8,-8,-13,-12,-18,-2,-3,-4,-6,-7,-11,-11,-16,-19,-23,-24,-27]) ]

/-- Twenty integer Ritz-vector certificates `(s, mu, rad, v)` for `quadAdjMat 6 7 1 (-1)`. -/
@[expose] def certs67pm : List (ℤ × ℤ × ℤ × List ℤ) := [
  (1200,-26549,229,[-9,6,25,-15,-57,32,128,-64,-148,239,267,-431,-333,535,337,-529,-292,406,117,
    -154]), (150,-2811,1974,[-6,4,12,-8,-21,13,33,-19,33,-53,-40,66,17,-29,22,-30,-50,61,26,-31]),
  (150,-2313,1589,[37,-23,-62,39,67,-42,-49,32,22,-34,-15,23,-9,20,16,-40,14,17,-14,0]),
  (150,-1946,1158,[-32,20,42,-26,-24,14,-9,8,39,-63,-11,17,-35,58,19,-34,34,-46,-29,40]),
  (150,-1409,927,[57,-35,-47,29,-19,12,62,-39,17,-36,15,-6,-33,21,13,36,-30,-51,21,19]),
  (150,-1068,593,[-11,9,3,-8,15,3,-21,-10,43,-54,12,-49,0,41,-60,48,15,28,34,-66]),
  (400,-2344,513,[99,-60,-31,16,-86,59,54,-42,74,89,-177,-70,180,104,-120,-120,78,13,-34,32]),
  (60,-214,2414,[-7,-5,8,13,-8,-20,13,20,14,-11,5,-22,9,-7,-2,7,-16,14,-19,20]),
  (400,-1163,365,[138,-94,23,1,-148,72,-24,34,-100,-100,165,49,-37,-59,-78,-47,129,118,-95,-23]),
  (150,-238,748,[-17,-32,32,50,-33,-49,18,31,-24,32,-31,57,-34,56,-25,33,2,3,0,-33]),
  (400,40,477,[13,117,-100,-110,80,62,49,-10,-70,13,-16,96,-43,120,-124,95,-71,138,-95,151]),
  (400,250,290,[151,-33,42,-104,-58,77,-113,94,138,101,-103,-33,-110,-22,118,133,-33,54,-52,-26]),
  (150,642,1474,[49,-26,52,-35,13,-10,-35,26,-54,-33,0,1,53,34,-3,3,-58,-26,34,15]),
  (1200,5783,126,[239,551,-308,-298,-196,-237,376,505,-108,-76,2,-24,137,27,77,-83,22,-281,-171,
    -495]),
  (400,3085,352,[123,-11,145,-108,129,-140,118,-37,125,77,71,43,-83,-55,-114,-81,32,-11,30,17]),
  (400,3877,354,[4,98,-79,48,-154,-5,-130,81,111,69,99,62,-23,-12,-123,-68,-96,-34,160,86]),
  (150,1760,1373,[39,61,14,16,-30,-59,-14,-39,-35,-21,-43,-26,-18,-11,20,14,40,31,39,36]),
  (1200,17307,218,[-142,-214,-108,-137,37,142,61,277,-306,-189,-515,-319,-560,-348,-426,-270,
    -148,-119,138,16]),
  (150,2714,2092,[-34,-55,-40,-66,-14,-24,26,35,4,2,8,5,16,10,28,16,50,25,63,31]),
  (1200,26662,292,[-154,-250,-276,-446,-340,-546,-335,-529,-5,-3,-14,-8,-37,-21,-99,-49,-271,
    -105,-391,-145]) ]

/-- Verified residual certificates for `quadAdjMat 5 8 1 1`. -/
theorem certs58pp_ok : checkQuadRes 5 8 1 certs58pp = true := by decide

/-- Verified residual certificates for `quadAdjMat 5 8 1 (-1)`. -/
theorem certs58pm_ok : checkQuadRes 5 8 (-1) certs58pm = true := by decide

/-- Verified residual certificates for `quadAdjMat 6 7 1 1`. -/
theorem certs67pp_ok : checkQuadRes 6 7 1 certs67pp = true := by decide

/-- Verified residual certificates for `quadAdjMat 6 7 1 (-1)`. -/
theorem certs67pm_ok : checkQuadRes 6 7 (-1) certs67pm = true := by decide

/-- Verified pairwise disjointness of all 80 signed eigenvalue enclosures for `(5, 8)` with
perturbation margin `12 / 10000`. -/
theorem disjoint58_ok : checkPairDisjoint 12 certs58pp certs58pm = true := by decide

/-- Verified pairwise disjointness of all 80 signed eigenvalue enclosures for `(6, 7)` with
perturbation margin `32 / 10000`. -/
theorem disjoint67_ok : checkPairDisjoint 32 certs67pp certs67pm = true := by decide

/-- Real-valued sum-of-squares expansion of `listSumSq`. -/
theorem listSumSq_eq (l : List ℤ) :
    (listSumSq l : ℝ) = ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℝ)) ^ 2 := by
  induction l with
  | nil => simp [listSumSq]
  | cons x xs ih =>
    simp only [listSumSq, List.length_cons, Finset.sum_range_succ', Int.cast_add, Int.cast_mul,
      List.getD_cons_zero, List.getD_cons_succ, ih]; ring

private lemma quadResSq_eq (a b sy s mu : ℤ) (v : List ℤ) (l : List (Fin 20)) (hl : l.Nodup) :
    (quadResSq a b sy s mu v l : ℝ) = ∑ i ∈ l.toFinset,
      ((s : ℝ) * (quadAdjMat a b 1 sy *ᵥ fun q ↦ (v.getD q.val 0 : ℝ)) i -
        (mu : ℝ) * (v.getD i.val 0 : ℝ)) ^ 2 := by
  induction l with
  | nil => simp [quadResSq]
  | cons i rest ih =>
    rw [List.nodup_cons] at hl
    have hi : i ∉ rest.toFinset := by simp [List.mem_toFinset, hl.1]
    simp only [quadResSq, List.toFinset_cons, Finset.sum_insert hi]
    have hrow := quadRowInt_eq a b 1 sy v i
    simp only [Int.cast_one] at hrow
    simp only [Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [ih hl.2, hrow]; ring

private lemma checkQuadRes_spec {a b sy : ℤ} {xs : List (ℤ × ℤ × ℤ × List ℤ)}
    (h : checkQuadRes a b sy xs = true) {s mu rad : ℤ} {v : List ℤ}
    (hc : (s, mu, rad, v) ∈ xs) :
    0 < s ∧ 0 < rad ∧ v.length = 20 ∧
      ∑ i : Fin 20, ((quadAdjMat a b 1 sy *ᵥ fun q ↦ (v.getD q.val 0 : ℝ)) i -
        ((mu : ℝ) / s) * (v.getD i.val 0 : ℝ)) ^ 2 <
        ((rad : ℝ) / 10000) ^ 2 * ∑ i : Fin 20, ((v.getD i.val 0 : ℝ)) ^ 2 := by
  simp only [checkQuadRes, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have h1 := h.2 (s, mu, rad, v) hc; simp only [decide_eq_true_eq] at h1
  rcases h1 with ⟨⟨⟨hs, hrad⟩, hv⟩, hlt⟩; refine ⟨hs, hrad, hv, ?_⟩
  have hres := quadResSq_eq a b sy s mu v (List.finRange 20) (List.nodup_finRange 20)
  rw [show (List.finRange 20).toFinset = Finset.univ from by ext i; simp] at hres
  have hvsq := listSumSq_eq v; rw [hv, ← Fin.sum_univ_eq_sum_range] at hvsq
  have hs_pos : (0 : ℝ) < s := Int.cast_pos.mpr hs
  have hlt_r : (quadResSq a b sy s mu v (List.finRange 20) : ℝ) * 100000000 <
      ((s : ℝ) * rad) * ((s : ℝ) * rad) * (listSumSq v : ℝ) := by exact_mod_cast hlt
  rw [hres, hvsq] at hlt_r
  have hfac : ∑ i : Fin 20, ((s : ℝ) * (quadAdjMat a b 1 sy *ᵥ fun q ↦ (v.getD q.val 0 : ℝ)) i -
      (mu : ℝ) * (v.getD i.val 0 : ℝ)) ^ 2 = (s : ℝ) ^ 2 * ∑ i : Fin 20,
      ((quadAdjMat a b 1 sy *ᵥ fun q ↦ (v.getD q.val 0 : ℝ)) i -
        ((mu : ℝ) / s) * (v.getD i.val 0 : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (s : ℝ) * (quadAdjMat a b 1 sy *ᵥ fun q ↦ (v.getD q.val 0 : ℝ)) i -
        (mu : ℝ) * (v.getD i.val 0 : ℝ) = (s : ℝ) * ((quadAdjMat a b 1 sy *ᵥ fun q ↦
          (v.getD q.val 0 : ℝ)) i - ((mu : ℝ) / s) * (v.getD i.val 0 : ℝ)) by
      field_simp [ne_of_gt hs_pos], mul_pow]
  rw [hfac] at hlt_r
  rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by norm_num : (0 : ℝ) < 10000 ^ 2)]; nlinarith

private def sepRel (pert : ℤ) (x y : ℤ × ℤ × ℤ) : Prop :=
  0 < x.1 ∧ 0 < x.2.2 ∧ 0 < y.1 ∧ 0 < y.2.2 ∧
    ((x.2.2 + y.2.2 + 2 * pert : ℝ) / 10000 < |(y.2.1 : ℝ) / y.1 - (x.2.1 : ℝ) / x.1|)

private lemma sepRel_symm {pert : ℤ} {x y : ℤ × ℤ × ℤ} (h : sepRel pert x y) :
    sepRel pert y x :=
  ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, by
    rw [add_comm (y.2.2 : ℝ) (x.2.2 : ℝ), abs_sub_comm]; exact h.2.2.2.2⟩

private lemma checkPairwise_spec {pert : ℤ} (L : List (ℤ × ℤ × ℤ))
    (h : checkPairwise pert L = true) : L.Pairwise (sepRel pert) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [checkPairwise, Bool.and_eq_true, List.all_eq_true] at h
    refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, ih h.2⟩
    have hp := h.1 y hy; simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨⟨⟨⟨hx1, hx2⟩, hy1⟩, hy2⟩, hgap⟩; refine ⟨hx1, hx2, hy1, hy2, ?_⟩
    have hx1r : (0 : ℝ) < x.1 := Int.cast_pos.mpr hx1
    have hy1r : (0 : ℝ) < y.1 := Int.cast_pos.mpr hy1
    have hgapr : (x.2.2 + y.2.2 + 2 * pert : ℝ) * x.1 * y.1 <
        |(y.2.1 : ℝ) * x.1 - x.2.1 * y.1| * 10000 := by
      have hg : (x.2.2 + y.2.2 + 2 * pert : ℝ) * x.1 * y.1 <
          ((Int.natAbs (y.2.1 * x.1 - x.2.1 * y.1) : ℤ) : ℝ) * 10000 := by exact_mod_cast hgap
      rwa [show ((Int.natAbs (y.2.1 * x.1 - x.2.1 * y.1) : ℤ) : ℝ) =
          |(y.2.1 : ℝ) * x.1 - x.2.1 * y.1| by
        rw [← Int.abs_eq_natAbs, Int.cast_abs]; push_cast; rfl] at hg
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 10000)]
    have heq : |(y.2.1 : ℝ) / y.1 - (x.2.1 : ℝ) / x.1| * 10000 * (x.1 * y.1) =
        |(y.2.1 : ℝ) * x.1 - x.2.1 * y.1| * 10000 := by
      rw [mul_right_comm, ← abs_of_pos (mul_pos hx1r hy1r), ← abs_mul]
      congr 2; field_simp [ne_of_gt hx1r, ne_of_gt hy1r]
    nlinarith [mul_pos hx1r hy1r]

private def yList (i : Fin 20) : List (Option (Fin 20)) :=
  (quadYNbrs i).map some ++ (if isQuadYCenter i then [none] else [])

private lemma yList_len_le : ∀ i : Fin 20, (yList i).length ≤ 2 := by decide

private lemma list_sum_sq_le_two_mul {α : Type*} (l : List α) (hl : l.length ≤ 2) (f : α → ℝ) :
    (l.map f).sum ^ 2 ≤ 2 * (l.map fun x ↦ (f x) ^ 2).sum := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp
  · simp; nlinarith [sq_nonneg (f x)]
  · simp; nlinarith [sq_nonneg (f x - f y)]
  · simp at hl

private lemma quadAdjMat_yPert_bound (a b b' sy : ℝ) (hsy : sy ^ 2 ≤ 1) (v : Fin 20 → ℝ) :
    ∑ i : Fin 20, (((quadAdjMat a b' 1 sy - quadAdjMat a b 1 sy) *ᵥ v) i) ^ 2 ≤
      (2 * |b' - b|) ^ 2 * ∑ j : Fin 20, (v j) ^ 2 := by
  have hrow_le : ∀ i : Fin 20, (((quadAdjMat a b' 1 sy - quadAdjMat a b 1 sy) *ᵥ v) i) ^ 2 ≤
      2 * (b' - b) ^ 2 * ((∑ j : Fin 20, if isQuadYAdj i j = true then (v j) ^ 2 else 0) +
        if isQuadYCenter i = true then (v i) ^ 2 else 0) := fun i ↦ by
    let gi : Option (Fin 20) → ℝ := fun o ↦ match o with | some j => v j | none => sy * v i
    have hsum : ((yList i).map gi).sum =
        (∑ j : Fin 20, if isQuadYAdj i j = true then v j else 0) +
          if isQuadYCenter i = true then sy * v i else 0 := by
      simp only [yList, List.map_append, List.sum_append, List.map_map]; congr 1
      · exact list_sum_map_eq_sum_ite _ (quadYNbrs_nodup i) (isQuadYAdj i) (mem_quadYNbrs i) v
      · split_ifs <;> simp [gi]
    have hsum2 : ((yList i).map fun x ↦ (gi x) ^ 2).sum ≤
        (∑ j : Fin 20, if isQuadYAdj i j = true then (v j) ^ 2 else 0) +
          if isQuadYCenter i = true then (v i) ^ 2 else 0 := by
      simp only [yList, List.map_append, List.sum_append, List.map_map]
      refine add_le_add (le_of_eq (list_sum_map_eq_sum_ite _ (quadYNbrs_nodup i)
        (isQuadYAdj i) (mem_quadYNbrs i) (fun j ↦ (v j) ^ 2))) ?_
      split_ifs
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, gi,
          mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hsy
      · simp only [List.map_nil, List.sum_nil, le_refl]
    have hrow : ((quadAdjMat a b' 1 sy - quadAdjMat a b 1 sy) *ᵥ v) i =
        (b' - b) * ((yList i).map gi).sum := by
      rw [hsum, Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
      have h1 : (b' - b) * (if isQuadYCenter i = true then sy * v i else 0) =
          ∑ j : Fin 20, (if i = j ∧ isQuadYCenter i = true then (b' - b) * sy else 0) * v j := by
        rw [Finset.sum_eq_single i]
        · by_cases h : isQuadYCenter i = true <;> simp [h, mul_assoc]
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.sub_apply, quadAdjMat_apply]
      by_cases hj : i = j <;> simp [hj] <;> split_ifs <;> ring
    rw [hrow, mul_pow]
    have hcs := list_sum_sq_le_two_mul (yList i) (yList_len_le i) gi
    nlinarith [sq_nonneg (b' - b)]
  calc ∑ i : Fin 20, (((quadAdjMat a b' 1 sy - quadAdjMat a b 1 sy) *ᵥ v) i) ^ 2
      ≤ ∑ i : Fin 20, 2 * (b' - b) ^ 2 *
          ((∑ j : Fin 20, if isQuadYAdj i j = true then (v j) ^ 2 else 0) +
            if isQuadYCenter i = true then (v i) ^ 2 else 0) :=
          Finset.sum_le_sum fun i _ ↦ hrow_le i
    _ ≤ 2 * (b' - b) ^ 2 * ∑ j : Fin 20, 2 * (v j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hswap : ∑ i : Fin 20, ∑ j : Fin 20, (if isQuadYAdj i j = true then (v j) ^ 2 else 0) =
            ∑ j : Fin 20, (quadYNbrs j).length * (v j) ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hl := (list_sum_map_eq_sum_ite (quadYNbrs j) (quadYNbrs_nodup j)
            (isQuadYAdj j) (mem_quadYNbrs j) (fun _ ↦ (v j) ^ 2)).symm
          simp only [List.map_const', List.sum_replicate, nsmul_eq_mul] at hl
          rw [← hl]; refine Finset.sum_congr rfl fun i _ ↦ by rw [isQuadYAdj_symm i j]
        rw [hswap, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hd : ((quadYNbrs j).length + (if isQuadYCenter j = true then 1 else 0) : ℝ) ≤ 2 := by
          have hlen := yList_len_le j
          simp only [yList, List.length_append, List.length_map] at hlen
          have hnat : (quadYNbrs j).length + (if isQuadYCenter j = true then 1 else 0) ≤ 2 := by
            split_ifs at hlen ⊢ <;> simpa using hlen
          exact_mod_cast hnat
        split_ifs at hd ⊢ <;> nlinarith [sq_nonneg (v j)]
    _ = (2 * |b' - b|) ^ 2 * ∑ j : Fin 20, (v j) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow, sq_abs]; ring

private lemma quadCerts_pairwise_sep {pert : ℤ} {pp pm : List (ℤ × ℤ × ℤ × List ℤ)}
    (hlen_pp : pp.length = 20) (hlen_pm : pm.length = 20)
    (hdisj : checkPairDisjoint pert pp pm = true) :
    let cAt : Fin 4 × Fin 20 → ℤ × ℤ × ℤ := fun (b0, i) ↦
      let c := (if b0.val < 2 then pp else pm).getD i.val (1,0,1,[])
      (c.1, (if b0 = 1 ∨ b0 = 3 then -1 else 1) * c.2.1, c.2.2.1)
    ∀ p q : Fin 4 × Fin 20, p ≠ q → sepRel pert (cAt p) (cAt q) := by
  intro cAt
  let s1 := pp.map fun (s, m, r, _) ↦ (s, m, r)
  let s2 := pp.map fun (s, m, r, _) ↦ (s, -m, r)
  let s3 := pm.map fun (s, m, r, _) ↦ (s, m, r)
  let s4 := pm.map fun (s, m, r, _) ↦ (s, -m, r)
  let L := s1 ++ (s2 ++ (s3 ++ s4))
  have hL_eq : L = (s1 ++ s2 ++ s3 ++ s4) := by simp [L, List.append_assoc]
  have hL_len : L.length = 80 := by simp [L, s1, s2, s3, s4, hlen_pp, hlen_pm]
  simp only [checkPairDisjoint] at hdisj
  rw [← hL_eq] at hdisj
  have hpair := checkPairwise_spec L hdisj
  have hL_cAt : ∀ (b0 : Fin 4) (i : Fin 20),
      L[20 * b0.val + i.val]'(by rw [hL_len]; omega) = cAt (b0, i) := fun b0 i ↦ by
    have h1 : ∀ (xs : List (ℤ × ℤ × ℤ × List ℤ)) (hl : xs.length = 20)
        (f : ℤ × ℤ × ℤ × List ℤ → ℤ × ℤ × ℤ),
        (xs.map f)[i.val]'(by simp [hl, i.isLt]) = f (xs.getD i.val (1,0,1,[])) :=
          fun xs hl f ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < xs.length)]
    have hl1 : s1.length = 20 := by simp [s1, hlen_pp]
    have hl2 : s2.length = 20 := by simp [s2, hlen_pp]
    have hl3 : s3.length = 20 := by simp [s3, hlen_pm]
    fin_cases b0
    · simpa [L, cAt, s1, List.getElem_append_left, hl1] using
        h1 pp hlen_pp (fun (s, m, r, _) ↦ (s, m, r))
    · simpa [L, cAt, s2, List.getElem_append_right, List.getElem_append_left, hl1, hl2] using
        h1 pp hlen_pp (fun (s, m, r, _) ↦ (s, -m, r))
    · dsimp only [L]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_append_left (by omega)]
      have hidx : 40 + i.val - s1.length - s2.length = i.val := by omega
      have heq := h1 pm hlen_pm (fun (s, m, r, _) ↦ (s, m, r))
      simpa [cAt, s3, hidx] using heq
    · dsimp only [L]
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        List.getElem_append_right (by omega)]
      have hidx : 60 + i.val - s1.length - s2.length - s3.length = i.val := by omega
      have heq := h1 pm hlen_pm (fun (s, m, r, _) ↦ (s, -m, r))
      simpa [cAt, s4, hidx] using heq
  intro p q hpq
  have hne : (⟨20 * p.1.val + p.2.val, by omega⟩ : Fin 80) ≠
      ⟨20 * q.1.val + q.2.val, by omega⟩ := fun h ↦
    hpq (by ext <;> simp [Fin.ext_iff] at h <;> omega)
  rw [← hL_cAt p.1 p.2, ← hL_cAt q.1 q.2]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · exact List.pairwise_iff_get.mp hpair ⟨20 * p.1.val + p.2.val, by rw [hL_len]; omega⟩
      ⟨20 * q.1.val + q.2.val, by rw [hL_len]; omega⟩ h
  · exact sepRel_symm (List.pairwise_iff_get.mp hpair
      ⟨20 * q.1.val + q.2.val, by rw [hL_len]; omega⟩
      ⟨20 * p.1.val + p.2.val, by rw [hL_len]; omega⟩ h)

private lemma quadCerts_res_pert {a b pert sy : ℤ} (hpert : 0 ≤ pert) {b' : ℝ}
    (hb' : 2 * |b' - b| ≤ (pert : ℝ) / 10000) {xs : List (ℤ × ℤ × ℤ × List ℤ)}
    (hxs : checkQuadRes a b sy xs = true) (hsy : (sy : ℝ) ^ 2 ≤ 1)
    (hlen : xs.length = 20) (i : Fin 20) :
    let c := xs.getD i.val (1,0,1,[])
    let μ : ℝ := (c.2.1 : ℝ) / c.1; let r : ℝ := ((c.2.2.1 + pert : ℝ) / 10000)
    let v : Fin 20 → ℝ := fun q ↦ (c.2.2.2.getD q.val 0 : ℝ)
    0 < r ∧ ∑ p, ((quadAdjMat a b' 1 sy *ᵥ v - μ • v) p) ^ 2 < r ^ 2 * ∑ p, (v p) ^ 2 := by
  rcases hget : xs.getD i.val (1,0,1,[]) with ⟨s, mu, rad, vl⟩
  have hmem : (s, mu, rad, vl) ∈ xs := by
    rw [← hget, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i.val < xs.length)]
    exact List.getElem_mem _
  obtain ⟨_, hrad, _, hres0⟩ := checkQuadRes_spec hxs hmem
  have hrp : 0 < rad + pert := by omega
  refine ⟨by simpa [hget] using div_pos (Int.cast_pos.mpr hrp) (by norm_num : (0 : ℝ) < 10000),
    ?_⟩
  let v : Fin 20 → ℝ := fun q ↦ (vl.getD q.val 0 : ℝ); let μ : ℝ := (mu : ℝ) / s
  let u : EuclideanSpace ℝ (Fin 20) := WithLp.toLp 2 (quadAdjMat a b 1 sy *ᵥ v - μ • v)
  let w : EuclideanSpace ℝ (Fin 20) :=
    WithLp.toLp 2 ((quadAdjMat a b' 1 sy - quadAdjMat a b 1 sy) *ᵥ v)
  have huw : WithLp.toLp 2 (quadAdjMat a b' 1 sy *ᵥ v - μ • v) = u + w := by
    ext p; simp [u, w, Matrix.sub_mulVec]
  have hnu : ‖u‖ < ((rad : ℝ) / 10000) * Real.sqrt (∑ p, (v p) ^ 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_; rw [EuclideanSpace.norm_sq_eq]
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa only [u, Real.norm_eq_abs, sq_abs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v, μ]
      using hres0
  have hnw : ‖w‖ ≤ ((pert : ℝ) / 10000) * Real.sqrt (∑ p, (v p) ^ 2) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    rw [EuclideanSpace.norm_sq_eq]
    simpa [w, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] using
      (quadAdjMat_yPert_bound a b b' sy hsy v).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hb' 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have htot : ‖u + w‖ < (((rad + pert : ℤ) : ℝ) / 10000) * Real.sqrt (∑ p, (v p) ^ 2) := by
    have : (((rad + pert : ℤ) : ℝ) / 10000) = (rad : ℝ) / 10000 + (pert : ℝ) / 10000 := by
      push_cast; ring
    rw [this, add_mul]; exact (norm_add_le u w).trans_lt (add_lt_add_of_lt_of_le hnu hnw)
  have hsq := pow_lt_pow_left₀ htot (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)
  rw [← huw, EuclideanSpace.norm_sq_eq, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  simpa only [hget, Real.norm_eq_abs, sq_abs, v, μ, Int.cast_add] using hsq

/-- Certified eigenvalue enclosures, pairwise spectral separation across all 80 signed eigenvalues,
and perturbed Ritz-vector residual bounds for `quadAdjMat a b' 1 (±1)` from verified integer
certificates `(pp, pm)` and a vertical-coupling perturbation bound `2 * |b' - b| ≤ pert / 10000`.
-/
theorem quadAdjMat_eigs_of_certs {a b pert : ℤ} (hpert : 0 ≤ pert)
    {pp pm : List (ℤ × ℤ × ℤ × List ℤ)}
    (hpp_ok : checkQuadRes a b 1 pp = true) (hpm_ok : checkQuadRes a b (-1) pm = true)
    (hdisj : checkPairDisjoint pert pp pm = true) {b' : ℝ}
    (hb' : 2 * |b' - b| ≤ (pert : ℝ) / 10000) :
    let eigs (u1 u2 : Fin 20 → ℝ) : Fin 4 × Fin 20 → ℝ := fun p ↦
      match p.1 with | 0 => u1 p.2 | 1 => -u1 p.2 | 2 => u2 p.2 | 3 => -u2 p.2
    ∃ (epp epm : Fin 20 ≃ Fin 20),
      (∀ p q : Fin 4 × Fin 20, p ≠ q →
        eigs (fun i ↦ (quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp i))
          (fun i ↦ (quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm i)) p ≠
        eigs (fun i ↦ (quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp i))
          (fun i ↦ (quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm i)) q) ∧
      (∀ i : Fin 20, |(quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp i) -
          ((pp.getD i.val (1,0,1,[])).2.1 : ℝ) / (pp.getD i.val (1,0,1,[])).1| <
        ((pp.getD i.val (1,0,1,[])).2.2.1 + pert : ℝ) / 10000) ∧
      (∀ i : Fin 20, |(quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm i) -
          ((pm.getD i.val (1,0,1,[])).2.1 : ℝ) / (pm.getD i.val (1,0,1,[])).1| <
        ((pm.getD i.val (1,0,1,[])).2.2.1 + pert : ℝ) / 10000) ∧
      (∀ i : Fin 20,
        let c := pp.getD i.val (1,0,1,[])
        let v : Fin 20 → ℝ := fun q ↦ (c.2.2.2.getD q.val 0 : ℝ)
        ∑ p, ((quadAdjMat a b' 1 1 *ᵥ v - ((c.2.1 : ℝ) / c.1) • v) p) ^ 2 <
          (((c.2.2.1 + pert : ℝ) / 10000)) ^ 2 * ∑ p, (v p) ^ 2) := by
  have hlen_pp : pp.length = 20 := by
    simp only [checkQuadRes, Bool.and_eq_true, beq_iff_eq] at hpp_ok; exact hpp_ok.1
  have hlen_pm : pm.length = 20 := by
    simp only [checkQuadRes, Bool.and_eq_true, beq_iff_eq] at hpm_ok; exact hpm_ok.1
  let cAt : Fin 4 × Fin 20 → ℤ × ℤ × ℤ := fun (b0, i) ↦
    let c := (if b0.val < 2 then pp else pm).getD i.val (1,0,1,[])
    (c.1, (if b0 = 1 ∨ b0 = 3 then -1 else 1) * c.2.1, c.2.2.1)
  have hc_sep : ∀ p q : Fin 4 × Fin 20, p ≠ q → sepRel pert (cAt p) (cAt q) :=
    quadCerts_pairwise_sep hlen_pp hlen_pm hdisj
  have hpp_res : ∀ i : Fin 20,
      let c := pp.getD i.val (1,0,1,[])
      let μ : ℝ := (c.2.1 : ℝ) / c.1; let r : ℝ := ((c.2.2.1 + pert : ℝ) / 10000)
      let v : Fin 20 → ℝ := fun q ↦ (c.2.2.2.getD q.val 0 : ℝ)
      0 < r ∧ ∑ p, ((quadAdjMat a b' 1 1 *ᵥ v - μ • v) p) ^ 2 < r ^ 2 * ∑ p, (v p) ^ 2 :=
    fun i ↦ by
      simpa only [Int.cast_one] using
        quadCerts_res_pert (sy := 1) hpert hb' hpp_ok (by norm_num) hlen_pp i
  have hpm_res : ∀ i : Fin 20,
      let c := pm.getD i.val (1,0,1,[])
      let μ : ℝ := (c.2.1 : ℝ) / c.1; let r : ℝ := ((c.2.2.1 + pert : ℝ) / 10000)
      let v : Fin 20 → ℝ := fun q ↦ (c.2.2.2.getD q.val 0 : ℝ)
      0 < r ∧ ∑ p, ((quadAdjMat a b' 1 (-1) *ᵥ v - μ • v) p) ^ 2 < r ^ 2 * ∑ p, (v p) ^ 2 :=
    fun i ↦ by
      simpa only [Int.cast_neg, Int.cast_one] using
        quadCerts_res_pert (sy := -1) hpert hb' hpm_ok (by norm_num) hlen_pm i
  have hsep_blk : ∀ (b0 : Fin 4) (i j : Fin 20), i ≠ j →
      ((cAt (b0, i)).2.2 + pert : ℝ) / 10000 + ((cAt (b0, j)).2.2 + pert : ℝ) / 10000 ≤
        |((cAt (b0, i)).2.1 : ℝ) / (cAt (b0, i)).1 - (cAt (b0, j)).2.1 / (cAt (b0, j)).1| :=
    fun b0 i j hij ↦ by
      have hs := (hc_sep (b0, i) (b0, j) (by simp [hij])).2.2.2.2
      rw [abs_sub_comm]; linarith [show ((cAt (b0, i)).2.2 + pert : ℝ) / 10000 +
        ((cAt (b0, j)).2.2 + pert : ℝ) / 10000 =
          ((cAt (b0, i)).2.2 + (cAt (b0, j)).2.2 + 2 * pert : ℝ) / 10000 by ring]
  obtain ⟨epp, hepp⟩ := hermitian_eigs_in_disjoint_intervals (Fintype.card_fin 20)
    (quadAdjMat_isHermitian a b' 1 1)
    (fun i q ↦ ((pp.getD i.val (1,0,1,[])).2.2.2.getD q.val 0 : ℝ))
    (fun i ↦ ((pp.getD i.val (1,0,1,[])).2.1 : ℝ) / (pp.getD i.val (1,0,1,[])).1)
    (fun i ↦ ((pp.getD i.val (1,0,1,[])).2.2.1 + pert : ℝ) / 10000)
    (fun i ↦ (hpp_res i).1) (by simpa [cAt] using hsep_blk 0) (fun i ↦ (hpp_res i).2)
  obtain ⟨epm, hepm⟩ := hermitian_eigs_in_disjoint_intervals (Fintype.card_fin 20)
    (quadAdjMat_isHermitian a b' 1 (-1))
    (fun i q ↦ ((pm.getD i.val (1,0,1,[])).2.2.2.getD q.val 0 : ℝ))
    (fun i ↦ ((pm.getD i.val (1,0,1,[])).2.1 : ℝ) / (pm.getD i.val (1,0,1,[])).1)
    (fun i ↦ ((pm.getD i.val (1,0,1,[])).2.2.1 + pert : ℝ) / 10000)
    (fun i ↦ (hpm_res i).1) (by simpa [cAt] using hsep_blk 2) (fun i ↦ (hpm_res i).2)
  refine ⟨epp, epm, fun p q hpq heq ↦ ?_, hepp, hepm, fun i ↦ (hpp_res i).2⟩
  let lam : Fin 4 × Fin 20 → ℝ := fun r ↦ match r.1 with
    | 0 => (quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp r.2)
    | 1 => -(quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp r.2)
    | 2 => (quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm r.2)
    | 3 => -(quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm r.2)
  have hball : ∀ r : Fin 4 × Fin 20,
      |lam r - ((cAt r).2.1 : ℝ) / (cAt r).1| < ((cAt r).2.2 + pert : ℝ) / 10000 := fun r ↦ by
    rcases r with ⟨b0, i⟩; fin_cases b0
    · simpa [lam, cAt] using hepp i
    · change |lam (1, i) - ((cAt (1, i)).2.1 : ℝ) / (cAt (1, i)).1| <
        ((cAt (1, i)).2.2 + pert : ℝ) / 10000
      have h := hepp i
      rw [← abs_neg] at h
      rw [show lam (1, i) - ((cAt (1, i)).2.1 : ℝ) / (cAt (1, i)).1 =
          -((quadAdjMat_isHermitian a b' 1 1).eigenvalues (epp i) -
            ((pp.getD i.val (1, 0, 1, [])).2.1 : ℝ) / (pp.getD i.val (1, 0, 1, [])).1) by
        simp [lam, cAt]; ring]
      simpa [cAt] using h
    · simpa [lam, cAt] using hepm i
    · change |lam (3, i) - ((cAt (3, i)).2.1 : ℝ) / (cAt (3, i)).1| <
        ((cAt (3, i)).2.2 + pert : ℝ) / 10000
      have h := hepm i
      rw [← abs_neg] at h
      rw [show lam (3, i) - ((cAt (3, i)).2.1 : ℝ) / (cAt (3, i)).1 =
          -((quadAdjMat_isHermitian a b' 1 (-1)).eigenvalues (epm i) -
            ((pm.getD i.val (1, 0, 1, [])).2.1 : ℝ) / (pm.getD i.val (1, 0, 1, [])).1) by
        simp [lam, cAt]; ring]
      simpa [cAt] using h
  have hp := hball p; have hq := hball q; have hs := (hc_sep p q hpq).2.2.2.2
  have heqlam : lam p = lam q := heq
  rw [heqlam] at hp
  have htri : |((cAt q).2.1 : ℝ) / (cAt q).1 - (cAt p).2.1 / (cAt p).1| ≤
      |lam q - (cAt p).2.1 / (cAt p).1| + |lam q - (cAt q).2.1 / (cAt q).1| := by
    rw [show ((cAt q).2.1 : ℝ) / (cAt q).1 - (cAt p).2.1 / (cAt p).1 =
        (lam q - (cAt p).2.1 / (cAt p).1) - (lam q - (cAt q).2.1 / (cAt q).1) by ring]
    exact abs_sub _ _
  linarith [show ((cAt p).2.2 + (cAt q).2.2 + 2 * pert : ℝ) / 10000 =
      ((cAt p).2.2 + pert : ℝ) / 10000 + ((cAt q).2.2 + pert : ℝ) / 10000 by ring]

end VicsekQuadrantCerts

end Papers.arxiv_2507_17295
