module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Bathie, Guillaume Lagarde, "A
   $(1+ε)$-Approximation for Ultrametric Embedding in Subquadratic Time", arXiv:2503.13409,
   https://arxiv.org/abs/2503.13409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13409.Defs
public import CslibFrontier.DataStructure.AVLTree.Erase
public import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Prod.Lex.Basic

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Slepian
import Mathlib.MeasureTheory.Measure.Real

/-!
# Section 5.1 (Part 1): Definition 13, Gaussian Tails, and Top-`M` AVL Query Primitives

This module provides the foundational definitions, unconditional Gaussian tail inequalities, and
balanced binary search tree (`Cslib.DataStructure.AVLTree`) top-`M` merge and `L`-way query
primitives underlying Section 5.1 of `arXiv:2503.13409` (`main.tex` lines 778–841):

1. **Definition 13 (`def:afn`, `main.tex` lines 783–788)**: `IsApproxFarthestNeighbor α S q r`.
2. **Gaussian tail inequalities**: unconditional upper tail `P(Z ≥ t) ≤ exp (-t² / 2)` for `t ≥ 0`
   (via exponential Markov and translation invariance of Lebesgue measure), lower tail
   `t / (t² + 1) * φ(t) ≤ P(Z ≥ t)` via `ProbabilityTheory.div_sq_add_one_mul_gaussianPDFReal_le`,
   and isotropic projections of `stdGaussian (EuclideanSpace ℝ (Fin d))`.
3. **Top-`M` AVL primitives**: `avlMaximum`, `avlToList`, `IsTopM`, `avlInsertTrunc`, and
   `avlMergeTrunc`, proving exact top-`M` truncation invariance under disjoint cluster merges and
   `O(min(|S₁|, M) * log M)` AVL node-visit bounds.
4. **`L`-way AVL query (`afnQueryCopy`)**: extracts the exact global top-`M` projected candidates
   across `L` truncated AVL trees in `≤ (L + M) * (6 log₂(L + 1) + 4 log₂(M + 1))` AVL visits.

The Pagh et al. (2017) probabilistic failure analysis and dynamic partition data structure
(`DynamicAFNState`, Theorem 14 / `thm:afn`) live in `Papers.arxiv_2503_13409.DynamicAFN`.

## Main definitions

* `Papers.arxiv_2503_13409.IsApproxFarthestNeighbor`: Definition 13 (`def:afn`).
* `Papers.arxiv_2503_13409.IsTopM`, `avlMergeTrunc`: top-`M` AVL invariant and merge.
* `Papers.arxiv_2503_13409.ScoredPoint`, `QueryHead`, `afnQueryCopy`: `L`-way AVL query.

## Main results

* `Papers.arxiv_2503_13409.gaussianReal_tail_le`, `gaussianReal_tail_ge`,
  `stdGaussian_inner_tail_eq`, `stdGaussian_inner_tail_le`: Gaussian tail bounds.
* `Papers.arxiv_2503_13409.avlMergeTrunc_spec`: exact top-`M` preservation and visit bound.
* `Papers.arxiv_2503_13409.afnQueryCopy_spec`: exact top-`M` dominance and query visit bound.
-/

public section

namespace Papers.arxiv_2503_13409

open Cslib.DataStructure Cslib.DataStructure.AVLTree Cslib.DataStructure.OrderedSet
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Definition 13 (`def:afn`, `main.tex` lines 783–788) -/

/-- **Definition 13 (`def:afn`, `main.tex` lines 783–788)**: `r` is an `α`-approximate farthest
neighbor of `q` in `S` if `r ∈ S` and `dist q p ≤ α * dist q r` for every `p ∈ S`. -/
def IsApproxFarthestNeighbor {X : Type*} [PseudoMetricSpace X]
    (α : ℝ) (S : Finset X) (q r : X) : Prop :=
  r ∈ S ∧ ∀ p ∈ S, Dist.dist q p ≤ α * Dist.dist q r

/-- Characterization of `IsApproxFarthestNeighbor`. -/
theorem isApproxFarthestNeighbor_iff {X : Type*} [PseudoMetricSpace X]
    {α : ℝ} {S : Finset X} {q r : X} :
    IsApproxFarthestNeighbor α S q r ↔ r ∈ S ∧ ∀ p ∈ S, Dist.dist q p ≤ α * Dist.dist q r := by
  rfl

/-- Equivalent `Finset.sup'` formulation of Definition 13 for nonempty `S` and `α > 0`. -/
theorem isApproxFarthestNeighbor_iff_sup' {X : Type*} [PseudoMetricSpace X]
    {α : ℝ} (hα : 0 < α) {S : Finset X} (hS : S.Nonempty) {q r : X} :
    IsApproxFarthestNeighbor α S q r ↔
      r ∈ S ∧ (S.sup' hS fun p ↦ Dist.dist q p) / α ≤ Dist.dist q r := by
  rw [isApproxFarthestNeighbor_iff, div_le_iff₀ hα, mul_comm (Dist.dist q r) α,
    Finset.sup'_le_iff]

/-! ### Unconditional Standard Gaussian Tail Inequalities -/

section GaussianTails

/-- Standard normal upper tail: for every `t ≥ 0`, `P(Z ≥ t) ≤ exp (-t² / 2)`. -/
theorem gaussianReal_tail_le {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {z : ℝ | t ≤ z} ≤ Real.exp (-(t ^ 2) / 2) := by
  have hmgf : ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
    rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
      lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF 0 1)
        (by fun_prop : Measurable fun z : ℝ ↦ ENNReal.ofReal (Real.exp (t * z)))]
    have hpt : ∀ z : ℝ, (gaussianPDF 0 1 * fun z ↦ ENNReal.ofReal (Real.exp (t * z))) z =
        ENNReal.ofReal (Real.exp (t ^ 2 / 2)) * gaussianPDF 0 1 (z - t) := fun z ↦ by
      simp only [Pi.mul_apply, gaussianPDF]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp (t ^ 2 / 2)), mul_assoc, ← Real.exp_add]
      congr 2; ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      MeasureTheory.lintegral_sub_right_eq_self (gaussianPDF 0 1) t]
    have hone : ∫⁻ z, gaussianPDF 0 1 z ∂volume = 1 := by
      have h1 := measure_univ (μ := gaussianReal 0 1)
      rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
      exact h1
    rw [hone, mul_one]
  have hsub : {z : ℝ | t ≤ z} ⊆
      {z : ℝ | ENNReal.ofReal (Real.exp (t ^ 2)) ≤ ENNReal.ofReal (Real.exp (t * z))} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
  have hmarkov : ENNReal.ofReal (Real.exp (t ^ 2)) * (gaussianReal 0 1) {z : ℝ | t ≤ z} ≤
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := by
    calc ENNReal.ofReal (Real.exp (t ^ 2)) * (gaussianReal 0 1) {z : ℝ | t ≤ z}
        ≤ ENNReal.ofReal (Real.exp (t ^ 2)) *
            (gaussianReal 0 1) {z : ℝ | ENNReal.ofReal (Real.exp (t ^ 2)) ≤
              ENNReal.ofReal (Real.exp (t * z))} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)
      _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (t * z)) ∂(gaussianReal 0 1) :=
          mul_meas_ge_le_lintegral₀
            (by fun_prop : Measurable fun z : ℝ ↦ ENNReal.ofReal (Real.exp (t * z))).aemeasurable _
      _ = ENNReal.ofReal (Real.exp (t ^ 2 / 2)) := hmgf
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
    ENNReal.toReal_ofReal (Real.exp_nonneg _)] at htoReal
  rw [Measure.real_def]
  have hdiv := (le_div_iff₀' (Real.exp_pos (t ^ 2))).mpr htoReal
  refine hdiv.trans_eq ?_
  rw [← Real.exp_sub]; congr 1; ring

/-- Standard normal lower tail via Mills' ratio
(`ProbabilityTheory.div_sq_add_one_mul_gaussianPDFReal_le`):
for every `t ∈ ℝ`, `t / (t² + 1) * φ(t) ≤ P(Z ≥ t)`. -/
theorem gaussianReal_tail_ge (t : ℝ) :
    t / (t ^ 2 + 1) * gaussianPDFReal 0 1 t ≤ (gaussianReal 0 1).real {z : ℝ | t ≤ z} := by
  have hmills := ProbabilityTheory.div_sq_add_one_mul_gaussianPDFReal_le t
  have hcdf : 1 - cdf (gaussianReal 0 1) t = (gaussianReal 0 1).real (Set.Iic t)ᶜ := by
    rw [cdf_eq_real, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hcdf] at hmills
  refine hmills.trans (measureReal_mono ?_)
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hz
  exact hz.le

/-- Exact inner-product tail identity for `stdGaussian`: for any `v ≠ 0` and `u : ℝ`,
`P_{a ~ N(0, I_d)}(⟪a, v⟫ ≥ u * ‖v‖) = P_{Z ~ N(0, 1)}(Z ≥ u)`. -/
theorem stdGaussian_inner_tail_eq {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) (u : ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {a | u * ‖v‖ ≤ ⟪a, v⟫} =
      (gaussianReal 0 1).real {z : ℝ | u ≤ z} := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    simp [w, norm_smul, inv_mul_cancel₀ hvpos.ne']
  have hmap := ProbabilityTheory.stdGaussian_map_inner w
  have hnn : ‖w‖₊ ^ 2 = (1 : ℝ≥0) := by
    ext; simp [hw_norm]
  rw [hnn] at hmap
  have hset : {a : EuclideanSpace ℝ (Fin d) | u * ‖v‖ ≤ ⟪a, v⟫} =
      (fun a ↦ ⟪w, a⟫) ⁻¹' {z : ℝ | u ≤ z} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, w, real_inner_smul_left, real_inner_comm v a]
    constructor
    · intro h
      have := mul_le_mul_of_nonneg_left h (inv_pos.mpr hvpos).le
      rwa [← mul_assoc, mul_comm ‖v‖⁻¹ u, mul_assoc, inv_mul_cancel₀ hvpos.ne', mul_one] at this
    · intro h
      have := mul_le_mul_of_nonneg_left h hvpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul, mul_comm ‖v‖ u] at this
  have hmeas_z : MeasurableSet {z : ℝ | u ≤ z} :=
    measurableSet_le measurable_const measurable_id
  rw [hset, Measure.real_def, Measure.real_def, ← hmap,
    Measure.map_apply
      (by fun_prop : Continuous fun a : EuclideanSpace ℝ (Fin d) ↦ ⟪w, a⟫).measurable hmeas_z]

/-- Upper tail bound on `⟪a, v⟫` for any `v` with `‖v‖ ≤ r` (`r > 0`) and `c > 0`:
`P(⟪a, v⟫ ≥ c) ≤ exp (-(c / r)² / 2)`. -/
theorem stdGaussian_inner_tail_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hvr : ‖v‖ ≤ r) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real {a | c ≤ ⟪a, v⟫} ≤
      Real.exp (-((c / r) ^ 2) / 2) := by
  by_cases hv : v = 0
  · subst hv
    have hempty :
        {a : EuclideanSpace ℝ (Fin d) | c ≤ ⟪a, (0 : EuclideanSpace ℝ (Fin d))⟫} = ∅ := by
      ext a; simp only [inner_zero_right, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      linarith
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have heq : {a : EuclideanSpace ℝ (Fin d) | c ≤ ⟪a, v⟫} =
        {a | (c / ‖v‖) * ‖v‖ ≤ ⟪a, v⟫} := by
      ext a; simp [div_mul_cancel₀ _ hvpos.ne']
    rw [heq, stdGaussian_inner_tail_eq hv (c / ‖v‖)]
    refine (gaussianReal_tail_le (div_nonneg hc.le hvpos.le)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have hdiv : c / r ≤ c / ‖v‖ := div_le_div_of_nonneg_left hc.le hvpos hvr
    have hsq : (c / r) ^ 2 ≤ (c / ‖v‖) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (div_pos hc hr), abs_of_pos (div_pos hc hvpos)]; exact hdiv)
    linarith

end GaussianTails

/-! ### AVL-Tree Top-`M` Primitives (`Cslib.DataStructure.AVLTree`) -/

section AvlTopM

variable {α : Type*}

/-- Right-spine maximum of an `AVLTree`. -/
def avlMaximum : AVLTree α → Option α
  | .nil => none
  | .node a _ _ .nil => some a
  | .node _ _ _ r => avlMaximum r

/-- Number of internal nodes visited along the right spine by `avlMaximum`. -/
def avlMaximumVisits : AVLTree α → ℕ
  | .nil => 0
  | .node _ _ _ .nil => 1
  | .node _ _ _ r => 1 + avlMaximumVisits r

/-- In-order element list of an `AVLTree`. -/
def avlToList : AVLTree α → List α
  | .nil => []
  | .node a _ l r => avlToList l ++ a :: avlToList r

private theorem length_avlToList (t : AVLTree α) : (avlToList t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    simp only [avlToList, numNodes_node, List.length_append, List.length_cons]
    omega

private theorem mem_avlToList_iff [LinearOrder α] (t : AVLTree α) (x : α) :
    x ∈ avlToList t ↔ x ∈ t.elements := by
  induction t with
  | nil => simp [avlToList, elements_nil]
  | node a h l r ihl ihr =>
    simp only [avlToList, List.mem_append, List.mem_cons, mem_elements_node, ihl, ihr]
    tauto

private theorem avlMaximumVisits_le_cachedHeight {t : AVLTree α} (hc : t.HeightConsistent) :
    avlMaximumVisits t ≤ t.cachedHeight := by
  induction t with
  | nil => simp [avlMaximumVisits, cachedHeight_nil]
  | node a h l r ihl ihr =>
    obtain ⟨hh, _, hcr⟩ := hc
    cases r with
    | nil =>
      simp only [avlMaximumVisits, cachedHeight_node]
      omega
    | node ar hr lr rr =>
      simp only [avlMaximumVisits, cachedHeight_node]
      have h1 := ihr hcr
      simp only [cachedHeight_node] at h1 hh
      omega

private theorem avlMaximum_eq_none_iff [LinearOrder α] {t : AVLTree α} :
    avlMaximum t = none ↔ t.elements = ∅ := by
  induction t with
  | nil => simp [avlMaximum, elements_nil]
  | node a h l r _ ihr =>
    cases r with
    | nil =>
      simp [avlMaximum, elements_node]
    | node ar hr lr rr =>
      simp only [avlMaximum, elements_node, Finset.insert_ne_empty, iff_false]
      intro hnone
      have hemp := ihr.mp hnone
      simp [elements_node] at hemp

private theorem avlMaximum_spec [LinearOrder α] {t : AVLTree α} (ho : t.Ordered) {m : α}
    (hm : avlMaximum t = some m) :
    m ∈ t.elements ∧ ∀ x ∈ t.elements, x ≤ m := by
  induction t with
  | nil => simp [avlMaximum] at hm
  | node a h l r _ ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ho
    cases r with
    | nil =>
      simp only [avlMaximum, Option.some.injEq] at hm
      subst hm
      refine ⟨by simp, fun x hx ↦ ?_⟩
      rw [mem_elements_node] at hx
      rcases hx with rfl | hxl | hxr
      · exact le_rfl
      · exact (hl_a x hxl).le
      · simp [elements_nil] at hxr
    | node ar hr lr rr =>
      simp only [avlMaximum] at hm
      obtain ⟨hm_r, hmax_r⟩ := ihr hor hm
      have ha_lt_m : a < m := ha_r m hm_r
      refine ⟨mem_elements_node.mpr (Or.inr (Or.inr hm_r)), fun x hx ↦ ?_⟩
      rw [mem_elements_node] at hx
      rcases hx with rfl | hxl | hxr
      · exact ha_lt_m.le
      · exact ((hl_a x hxl).trans ha_lt_m).le
      · exact hmax_r x hxr

/-- **Top-`M` invariant for `AVLTree`**: `t` is a valid AVL tree whose elements are the `min |S| M`
largest elements of `S`. -/
def IsTopM [LinearOrder α] (M : ℕ) (S : Finset α) (t : AVLTree α) : Prop :=
  t.Valid ∧ t.elements ⊆ S ∧ t.elements.card = min S.card M ∧
  ∀ x ∈ t.elements, ∀ y ∈ S, y ∉ t.elements → y < x

/-- Characterization of `IsTopM`. -/
theorem isTopM_iff [LinearOrder α] {M : ℕ} {S : Finset α} {t : AVLTree α} :
    IsTopM M S t ↔
      t.Valid ∧ t.elements ⊆ S ∧ t.elements.card = min S.card M ∧
      ∀ x ∈ t.elements, ∀ y ∈ S, y ∉ t.elements → y < x := by
  rfl

/-- Insert `x` into `t` and, if the resulting node count exceeds `M`, erase its minimum element.
Returns `(t', visits)` tracking all internal AVL-node visits (`insert` + `minimum` + `erase`). -/
def avlInsertTrunc [LinearOrder α] (M : ℕ) (x : α) (t : AVLTree α) : AVLTree α × ℕ :=
  let t1 := AVLTree.insert x t
  let v1 := searchVisits x t
  if t1.numNodes > M then
    match AVLTree.minimum t1 with
    | none => (t1, v1)
    | some m => (AVLTree.erase m t1, v1 + minimumVisits t1 + eraseVisits m t1)
  else
    (t1, v1)

/-- Merge `small` into `large` by inserting every element of `small` via `avlInsertTrunc M`,
returning `(mergedTree, totalVisits)`. -/
def avlMergeTrunc [LinearOrder α] (M : ℕ) (small large : AVLTree α) : AVLTree α × ℕ :=
  (avlToList small).foldl
    (fun acc x ↦
      let r := avlInsertTrunc M x acc.1
      (r.1, acc.2 + r.2))
    (large, 0)

/-- Single-element insertion preserves `IsTopM` and visits at most `6 * Nat.log 2 (M + 2)` nodes. -/
private theorem avlInsertTrunc_spec [LinearOrder α] {M : ℕ} (hM : 1 ≤ M)
    {S : Finset α} {t : AVLTree α} (ht : IsTopM M S t) (x : α) :
    let r := avlInsertTrunc M x t
    IsTopM M (Insert.insert x S) r.1 ∧ r.2 ≤ 6 * Nat.log 2 (M + 2) := by
  obtain ⟨hval, hsub, hcard, hdom⟩ := ht
  set t1 := AVLTree.insert x t
  have hval1 : t1.Valid := valid_insert hval x
  have hel1 : t1.elements = Insert.insert x t.elements := elements_insert x t
  have hnum1 : t1.numNodes = t1.elements.card := (card_elements hval1.ordered).symm
  have hcard_le : t.elements.card ≤ M := by omega
  have hcard1_le : t1.elements.card ≤ M + 1 := by
    rw [hel1]
    exact (Finset.card_insert_le x t.elements).trans (by omega)
  have hh0 : t.cachedHeight ≤ 2 * Nat.log 2 (M + 2) :=
    hval.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hh1 : t1.cachedHeight ≤ 2 * Nat.log 2 (M + 2) :=
    hval1.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hv1 : searchVisits x t ≤ 2 * Nat.log 2 (M + 2) :=
    (searchVisits_le_cachedHeight hval.heightConsistent x).trans hh0
  unfold avlInsertTrunc
  change let r :=
      if t1.numNodes > M then
        match AVLTree.minimum t1 with
        | none => (t1, searchVisits x t)
        | some m => (AVLTree.erase m t1, searchVisits x t + minimumVisits t1 + eraseVisits m t1)
      else (t1, searchVisits x t)
    IsTopM M (Insert.insert x S) r.1 ∧ r.2 ≤ 6 * Nat.log 2 (M + 2)
  dsimp only
  split_ifs with hgt
  · have hcard1_eq : t1.elements.card = M + 1 := by omega
    have hx_not : x ∉ t.elements := by
      intro hmem
      have : t1.elements.card = t.elements.card := by rw [hel1, Finset.insert_eq_of_mem hmem]
      omega
    have hcard_eqM : t.elements.card = M := by
      rw [hel1, Finset.card_insert_of_notMem hx_not] at hcard1_eq
      omega
    have hS_geM : M ≤ S.card := by omega
    have hmin_spec := minimum_spec hval1.ordered
    cases hmin : AVLTree.minimum t1 with
    | none =>
      rw [hmin] at hmin_spec
      have hemp : t1.elements = ∅ := by simpa [LeastResult] using hmin_spec
      rw [hemp, Finset.card_empty] at hcard1_eq
      omega
    | some m =>
      rw [hmin] at hmin_spec
      obtain ⟨hm_mem, hm_le⟩ := hmin_spec
      set t2 := AVLTree.erase m t1
      have hval2 : t2.Valid := valid_erase hval1 m
      have hel2 : t2.elements = t1.elements.erase m := elements_erase hval1.ordered m
      have hsub2 : t2.elements ⊆ Insert.insert x S := by
        intro z hz
        rw [hel2] at hz
        have hz1 : z ∈ Insert.insert x t.elements := hel1 ▸ Finset.mem_of_mem_erase hz
        rcases Finset.mem_insert.mp hz1 with rfl | hzt
        · exact Finset.mem_insert_self z S
        · exact Finset.mem_insert_of_mem (hsub hzt)
      have hcard2 : t2.elements.card = min (Insert.insert x S).card M := by
        have hS_le : M ≤ (Insert.insert x S).card :=
          hS_geM.trans (Finset.card_le_card (Finset.subset_insert x S))
        rw [hel2, Finset.card_erase_of_mem hm_mem, hcard1_eq, min_eq_right hS_le]
        omega
      have hdom2 : ∀ a ∈ t2.elements, ∀ b ∈ Insert.insert x S, b ∉ t2.elements → b < a := by
        intro a ha b hb hbn
        rw [hel2, Finset.mem_erase] at ha
        obtain ⟨ha_ne, ha1⟩ := ha
        by_cases hbm : b = m
        · subst hbm
          exact lt_of_le_of_ne (hm_le a ha1) ha_ne.symm
        · have hb1_not : b ∉ t1.elements := fun h ↦ hbn (hel2 ▸ Finset.mem_erase.mpr ⟨hbm, h⟩)
          have hbx : b ≠ x := fun h ↦ hb1_not (hel1 ▸ h ▸ Finset.mem_insert_self x t.elements)
          have hbS : b ∈ S := (Finset.mem_insert.mp hb).resolve_left hbx
          have hbt_not : b ∉ t.elements := fun h ↦ hb1_not (hel1 ▸ Finset.mem_insert_of_mem h)
          by_cases hax : a = x
          · have hm_ne_x : m ≠ x := fun heq ↦ ha_ne (hax.trans heq.symm)
            have hm_t : m ∈ t.elements :=
              (Finset.mem_insert.mp (hel1 ▸ hm_mem)).resolve_left hm_ne_x
            exact (hdom m hm_t b hbS hbt_not).trans (lt_of_le_of_ne (hm_le a ha1) ha_ne.symm)
          · have hat : a ∈ t.elements := (Finset.mem_insert.mp (hel1 ▸ ha1)).resolve_left hax
            exact hdom a hat b hbS hbt_not
      have hv_min : minimumVisits t1 ≤ 2 * Nat.log 2 (M + 2) :=
        (minimumVisits_le_cachedHeight hval1.heightConsistent).trans hh1
      have hv_er : eraseVisits m t1 ≤ 2 * Nat.log 2 (M + 2) :=
        (eraseVisits_le_cachedHeight hval1.heightConsistent m).trans hh1
      dsimp only
      exact ⟨⟨hval2, hsub2, hcard2, hdom2⟩, by omega⟩
  · have hcard1_leM : t1.elements.card ≤ M := by omega
    have hsub1 : t1.elements ⊆ Insert.insert x S := by
      intro z hz
      rcases Finset.mem_insert.mp (hel1 ▸ hz) with rfl | hzt
      · exact Finset.mem_insert_self z S
      · exact Finset.mem_insert_of_mem (hsub hzt)
    by_cases hx_t : x ∈ t.elements
    · have hxS : x ∈ S := hsub hx_t
      have hcard1_eq : t1.elements.card = min (Insert.insert x S).card M := by
        rw [hel1, Finset.insert_eq_of_mem hx_t, Finset.insert_eq_of_mem hxS, hcard]
      refine ⟨⟨hval1, hsub1, hcard1_eq, fun a ha b hb hbn ↦ ?_⟩, by omega⟩
      rw [hel1, Finset.insert_eq_of_mem hx_t] at ha hbn
      rw [Finset.insert_eq_of_mem hxS] at hb
      exact hdom a ha b hb hbn
    · have hcard_ltM : t.elements.card < M := by
        rw [hel1, Finset.card_insert_of_notMem hx_t] at hcard1_leM; omega
      have hS_eq : t.elements = S := Finset.eq_of_subset_of_card_le hsub (by omega)
      have ht1_eq : t1.elements = Insert.insert x S := by rw [hel1, hS_eq]
      have hcard1_eq : t1.elements.card = min (Insert.insert x S).card M := by
        rw [ht1_eq, min_eq_left (ht1_eq ▸ hcard1_leM)]
      refine ⟨⟨hval1, hsub1, hcard1_eq, fun _ _ b hb hbn ↦ absurd (ht1_eq.symm ▸ hb) hbn⟩, by omega⟩

/-- **Merge theorem for `avlMergeTrunc`**: merging two disjoint top-`M` AVL trees preserves
`IsTopM M (S₁ ∪ S₂)` and visits at most `min S₁.card M * (6 * Nat.log 2 (M + 2))` AVL nodes. -/
theorem avlMergeTrunc_spec [LinearOrder α] {M : ℕ} (hM : 1 ≤ M)
    {S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂)
    {t₁ t₂ : AVLTree α} (ht₁ : IsTopM M S₁ t₁) (ht₂ : IsTopM M S₂ t₂) :
    let r := avlMergeTrunc M t₁ t₂
    IsTopM M (S₁ ∪ S₂) r.1 ∧ r.2 ≤ min S₁.card M * (6 * Nat.log 2 (M + 2)) := by
  have hfold : ∀ (xs : List α) (B : Finset α) (t : AVLTree α) (v : ℕ),
      IsTopM M B t →
      let r := xs.foldl
        (fun acc x ↦ let s := avlInsertTrunc M x acc.1; (s.1, acc.2 + s.2)) (t, v)
      IsTopM M (xs.toFinset ∪ B) r.1 ∧ r.2 ≤ v + xs.length * (6 * Nat.log 2 (M + 2)) := by
    intro xs
    induction xs with
    | nil =>
      intro B t v ht
      simp only [List.foldl_nil, List.toFinset_nil, Finset.empty_union, List.length_nil, zero_mul,
        add_zero]
      exact ⟨ht, le_rfl⟩
    | cons x rest ih =>
      intro B t v ht
      simp only [List.foldl_cons, List.toFinset_cons, List.length_cons]
      have hstep := avlInsertTrunc_spec hM ht x
      have hrest := ih (Insert.insert x B) (avlInsertTrunc M x t).1 (v + (avlInsertTrunc M x t).2)
        hstep.1
      have hunion : rest.toFinset ∪ Insert.insert x B = Insert.insert x rest.toFinset ∪ B := by
        ext z; simp
      rw [hunion] at hrest
      refine ⟨hrest.1, ?_⟩
      have h1 := hstep.2
      have h2 := hrest.2
      dsimp only at h2 ⊢
      have hmul : (rest.length + 1) * (6 * Nat.log 2 (M + 2)) =
          rest.length * (6 * Nat.log 2 (M + 2)) + 6 * Nat.log 2 (M + 2) := by ring
      omega
  have hf := hfold (avlToList t₁) S₂ t₂ 0 ht₂
  have hlen : (avlToList t₁).length = min S₁.card M := by
    rw [length_avlToList, ← card_elements ht₁.1.ordered, ht₁.2.2.1]
  have htofin : (avlToList t₁).toFinset = t₁.elements := by
    ext x; simp [mem_avlToList_iff]
  rw [htofin] at hf
  dsimp only [avlMergeTrunc]
  set r := (avlToList t₁).foldl
    (fun acc x ↦ let s := avlInsertTrunc M x acc.1; (s.1, acc.2 + s.2)) (t₂, 0)
  obtain ⟨⟨hval, hsub_t1S2, hcard_t1S2, hdom_t1S2⟩, hvis⟩ := hf
  have hsub_full : r.1.elements ⊆ S₁ ∪ S₂ :=
    hsub_t1S2.trans (Finset.union_subset_union_left ht₁.2.1)
  have hcard_full : r.1.elements.card = min (S₁ ∪ S₂).card M := by
    rw [hcard_t1S2, Finset.card_union_of_disjoint hdisj,
      Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left ht₁.2.1 hdisj), ht₁.2.2.1]
    omega
  have hdom_full : ∀ a ∈ r.1.elements, ∀ b ∈ S₁ ∪ S₂, b ∉ r.1.elements → b < a := by
    intro a ha b hb hbn
    by_cases hb1 : b ∈ t₁.elements ∪ S₂
    · exact hdom_t1S2 a ha b hb1 hbn
    · have hbS1 : b ∈ S₁ := by
        rcases Finset.mem_union.mp hb with h | h
        · exact h
        · exact absurd (Finset.mem_union_right _ h) hb1
      have hbt1 : b ∉ t₁.elements := fun h ↦ hb1 (Finset.mem_union_left _ h)
      have ht1_lt : ∀ z ∈ t₁.elements, b < z := fun z hz ↦ ht₁.2.2.2 z hz b hbS1 hbt1
      by_cases ha_t1 : a ∈ t₁.elements
      · exact ht1_lt a ha_t1
      · have ht1_cardM : t₁.elements.card = M := by
          have hlt : t₁.elements.card < S₁.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨ht₁.2.1, fun heq ↦ hbt1 (heq ▸ hbS1)⟩)
          have := ht₁.2.2.1
          omega
        have hr_cardM : r.1.elements.card = M := by
          have hge : M ≤ (t₁.elements ∪ S₂).card :=
            ht1_cardM ▸ Finset.card_le_card Finset.subset_union_left
          rw [hcard_t1S2, min_eq_right hge]
        have hex : ∃ z ∈ t₁.elements, z ∉ r.1.elements := by
          by_contra hall
          push Not at hall
          have hsub' : t₁.elements ⊆ r.1.elements := hall
          have heq := Finset.eq_of_subset_of_card_le hsub' (by omega)
          exact ha_t1 (heq ▸ ha)
        obtain ⟨z, hzt1, hzn⟩ := hex
        exact (ht1_lt z hzt1).trans (hdom_t1S2 a ha z (Finset.mem_union_left _ hzt1) hzn)
  refine ⟨⟨hval, hsub_full, hcard_full, hdom_full⟩, ?_⟩
  rw [hlen, zero_add] at hvis
  exact hvis

end AvlTopM

/-! ### `L`-Way AVL Query (`afnQueryCopy`) -/

section AvlQuery

/-- Lexicographic key `(⟪a, p⟫, j)` for storing projected points of `Fin n` in an `AVLTree`. -/
abbrev ScoredPoint (n : ℕ) := ℝ ×ₗ Fin n

/-- Lexicographic key `(⟪a_i, p_j - q⟫, (i, j))` for the `L`-way query head `AVLTree`. -/
abbrev QueryHead (L n : ℕ) := ℝ ×ₗ (Fin L ×ₗ Fin n)

/-- Build the initial `L`-element head `AVLTree` from the maxima of `trees : Fin L → AVLTree`. -/
noncomputable def buildQueryHeads {d n L : ℕ}
    (a : Fin L → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d))
    (trees : Fin L → AVLTree (ScoredPoint n)) : AVLTree (QueryHead L n) × ℕ :=
  (List.finRange L).foldl
    (fun acc i ↦
      let v1 := avlMaximumVisits (trees i)
      match avlMaximum (trees i) with
      | none => (acc.1, acc.2 + v1)
      | some m =>
        let hd : QueryHead L n := toLex ((ofLex m).1 - ⟪a i, q⟫, toLex (i, (ofLex m).2))
        (AVLTree.insert hd acc.1, acc.2 + v1 + searchVisits hd acc.1))
    (.nil, 0)

/-- Execute `steps` iterations of the `L`-way max extraction loop over `heads` and `rem`, returning
`(visitedPairs, totalVisits)`. -/
noncomputable def queryLoop {d n L : ℕ}
    (a : Fin L → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d)) :
    ℕ → AVLTree (QueryHead L n) → (Fin L → AVLTree (ScoredPoint n)) →
      List (Fin L × Fin n) → ℕ → List (Fin L × Fin n) × ℕ
  | 0, _, _, vis, visits => (vis, visits)
  | steps + 1, heads, rem, vis, visits =>
    let v_hmax := avlMaximumVisits heads
    match avlMaximum heads with
    | none => (vis, visits + v_hmax)
    | some hd =>
      let i : Fin L := (ofLex (ofLex hd).2).1
      let j : Fin n := (ofLex (ofLex hd).2).2
      let score : ℝ := (ofLex hd).1 + ⟪a i, q⟫
      let orig : ScoredPoint n := toLex (score, j)
      let heads1 := AVLTree.erase hd heads
      let v_her := eraseVisits hd heads
      let rem_i1 := AVLTree.erase orig (rem i)
      let v_rer := eraseVisits orig (rem i)
      let rem1 := Function.update rem i rem_i1
      let v_rmax := avlMaximumVisits rem_i1
      match avlMaximum rem_i1 with
      | none =>
        queryLoop a q steps heads1 rem1 ((i, j) :: vis)
          (visits + v_hmax + v_her + v_rer + v_rmax)
      | some nxt =>
        let hd_nxt : QueryHead L n := toLex ((ofLex nxt).1 - ⟪a i, q⟫, toLex (i, (ofLex nxt).2))
        let heads2 := AVLTree.insert hd_nxt heads1
        let v_hins := searchVisits hd_nxt heads1
        queryLoop a q steps heads2 rem1 ((i, j) :: vis)
          (visits + v_hmax + v_her + v_rer + v_rmax + v_hins)

/-- Single-copy Pagh et al. (2017) query: extracts up to `M` global top projected pairs from the
`L` truncated AVL trees and returns `(bestPoint, visitedPairs, totalVisits)`. -/
noncomputable def afnQueryCopy {d n L : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin L → EuclideanSpace ℝ (Fin d))
    (M : ℕ) (trees : Fin L → AVLTree (ScoredPoint n)) (q : EuclideanSpace ℝ (Fin d))
    (defaultPt : Fin n) : Fin n × List (Fin L × Fin n) × ℕ :=
  let (heads0, v0) := buildQueryHeads a q trees
  let (vis, v1) := queryLoop a q M heads0 trees [] v0
  let best := vis.foldl
    (fun cur pair ↦
      if Dist.dist q (pts cur) < Dist.dist q (pts pair.2) then pair.2 else cur)
    defaultPt
  (best, vis, v1)

private theorem argmax_foldl_spec {d n L : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (vis : List (Fin L × Fin n)) (init : Fin n)
    (hinit : init ∈ S) (hvis : ∀ p ∈ vis, p.2 ∈ S) :
    let best := vis.foldl
      (fun cur pair ↦ if Dist.dist q (pts cur) < Dist.dist q (pts pair.2) then pair.2 else cur)
      init
    best ∈ S ∧ Dist.dist q (pts init) ≤ Dist.dist q (pts best) ∧
      ∀ p ∈ vis, Dist.dist q (pts p.2) ≤ Dist.dist q (pts best) := by
  induction vis generalizing init with
  | nil => simp [hinit]
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hpS : p.2 ∈ S := hvis p List.mem_cons_self
    have hpsS : ∀ x ∈ ps, x.2 ∈ S := fun x hx ↦ hvis x (List.mem_cons_of_mem p hx)
    split_ifs with hlt
    · obtain ⟨hmem, hge, hall⟩ := ih p.2 hpS hpsS
      exact ⟨hmem, hlt.le.trans hge, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hge) (hall x)⟩
    · obtain ⟨hmem, hge, hall⟩ := ih init hinit hpsS
      exact ⟨hmem, hge, fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ (not_lt.mp hlt).trans hge) (hall x)⟩

private theorem queryHead_lt_iff_scoredPoint_lt {L n : ℕ} (i : Fin L) (c : ℝ)
    (x y : ScoredPoint n) :
    (toLex ((ofLex x).1 - c, toLex (i, (ofLex x).2)) : QueryHead L n) <
      toLex ((ofLex y).1 - c, toLex (i, (ofLex y).2)) ↔ x < y := by
  rcases x with ⟨sx, jx⟩
  rcases y with ⟨sy, jy⟩
  simp only [Prod.Lex.lt_iff, ofLex_toLex, sub_lt_sub_iff_right, sub_left_inj, lt_self_iff_false,
    false_or, true_and]
  exact Prod.Lex.lt_iff.symm

/-- Loop invariant for `buildQueryHeads` and `queryLoop`. -/
private def QueryInv {d n L : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (M : ℕ)
    (trees : Fin L → AVLTree (ScoredPoint n))
    (heads : AVLTree (QueryHead L n)) (rem : Fin L → AVLTree (ScoredPoint n))
    (vis : List (Fin L × Fin n)) : Prop :=
  heads.Valid ∧
  (∀ i : Fin L, (rem i).Valid) ∧
  (∀ i : Fin L, (rem i).elements ⊆ (trees i).elements) ∧
  (∀ i : Fin L, ∀ x : ScoredPoint n,
    (toLex ((ofLex x).1 - ⟪a i, q⟫, toLex (i, (ofLex x).2)) : QueryHead L n) ∈ heads.elements ↔
      avlMaximum (rem i) = some x) ∧
  (∀ hd ∈ heads.elements,
    avlMaximum (rem (ofLex (ofLex hd).2).1) =
      some (toLex ((ofLex hd).1 + ⟪a (ofLex (ofLex hd).2).1, q⟫, (ofLex (ofLex hd).2).2))) ∧
  (∀ p ∈ vis, p.2 ∈ S) ∧
  vis.Nodup ∧
  (∀ i : Fin L, ∀ x ∈ (trees i).elements,
    x ∉ (rem i).elements ↔ (i, (ofLex x).2) ∈ vis) ∧
  (∀ p ∈ vis, ∀ i : Fin L, ∀ x ∈ (rem i).elements,
    (toLex ((ofLex x).1 - ⟪a i, q⟫, toLex (i, (ofLex x).2)) : QueryHead L n) <
      toLex (⟪a p.1, pts p.2 - q⟫, toLex (p.1, p.2))) ∧
  (∀ i : Fin L, (rem i).elements.card ≤ M) ∧
  heads.elements.card ≤ L

private theorem buildQueryHeads_inv {d n L : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (M : ℕ)
    (trees : Fin L → AVLTree (ScoredPoint n))
    (htrees : ∀ i : Fin L, IsTopM M (S.image fun j ↦ toLex (⟪a i, pts j⟫, j)) (trees i)) :
    let r := buildQueryHeads a q trees
    QueryInv pts a q S M trees r.1 trees [] ∧
    r.2 ≤ L * (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) := by
  have hfold : ∀ (is : List (Fin L)), is.Nodup →
      let r := is.foldl
        (fun (acc : AVLTree (QueryHead L n) × ℕ) i ↦
          let v1 := avlMaximumVisits (trees i)
          match avlMaximum (trees i) with
          | none => (acc.1, acc.2 + v1)
          | some m =>
            let hd : QueryHead L n := toLex ((ofLex m).1 - ⟪a i, q⟫, toLex (i, (ofLex m).2))
            (AVLTree.insert hd acc.1, acc.2 + v1 + searchVisits hd acc.1))
        (.nil, 0)
      r.1.Valid ∧
      (∀ i : Fin L, ∀ x : ScoredPoint n,
        (toLex ((ofLex x).1 - ⟪a i, q⟫, toLex (i, (ofLex x).2)) : QueryHead L n) ∈ r.1.elements ↔
          i ∈ is ∧ avlMaximum (trees i) = some x) ∧
      (∀ hd ∈ r.1.elements,
        (ofLex (ofLex hd).2).1 ∈ is ∧
        avlMaximum (trees (ofLex (ofLex hd).2).1) =
          some (toLex ((ofLex hd).1 + ⟪a (ofLex (ofLex hd).2).1, q⟫, (ofLex (ofLex hd).2).2))) ∧
      r.1.elements.card ≤ is.length ∧
      r.2 ≤ is.length * (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) := by
    intro is
    induction is using List.reverseRecOn with
    | nil =>
      intro _
      simp [valid_nil, elements_nil]
    | append_singleton is i ih =>
      intro hnd
      have hnd_is : is.Nodup := (List.nodup_append.mp hnd).1
      obtain ⟨hval, hmem, hback, hcard, hvis⟩ := ih hnd_is
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      set acc := is.foldl
        (fun (acc : AVLTree (QueryHead L n) × ℕ) i ↦
          let v1 := avlMaximumVisits (trees i)
          match avlMaximum (trees i) with
          | none => (acc.1, acc.2 + v1)
          | some m =>
            let hd : QueryHead L n := toLex ((ofLex m).1 - ⟪a i, q⟫, toLex (i, (ofLex m).2))
            (AVLTree.insert hd acc.1, acc.2 + v1 + searchVisits hd acc.1))
        (.nil, 0)
      have hv1 : avlMaximumVisits (trees i) ≤ 2 * Nat.log 2 (M + 1) := by
        have h1 := avlMaximumVisits_le_cachedHeight (htrees i).1.heightConsistent
        have h2 := (htrees i).1.cachedHeight_le_two_mul_log
        have h3 : (trees i).elements.card ≤ M := by rw [(htrees i).2.2.1]; exact min_le_right _ _
        exact h1.trans (h2.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))))
      have his_le : is.length ≤ L := by
        calc is.length = is.toFinset.card := (List.toFinset_card_of_nodup hnd_is).symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = L := by simp
      have hh_acc : acc.1.cachedHeight ≤ 2 * Nat.log 2 (L + 1) :=
        hval.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
      cases hmax : avlMaximum (trees i) with
      | none =>
        dsimp only
        refine ⟨hval, fun i' x ↦ ?_, fun hd hhd ↦ ?_, by omega, ?_⟩
        · rw [hmem i' x]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨hi', hx⟩; exact ⟨Or.inl hi', hx⟩
          · rintro ⟨hi' | rfl, hx⟩
            · exact ⟨hi', hx⟩
            · rw [hmax] at hx; cases hx
        · obtain ⟨h1, h2⟩ := hback hd hhd
          exact ⟨List.mem_append_left _ h1, h2⟩
        · have hmul : (is.length + 1) * (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) =
              is.length * (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) +
                (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) := by ring
          omega
      | some m =>
        dsimp only
        set hd : QueryHead L n := toLex ((ofLex m).1 - ⟪a i, q⟫, toLex (i, (ofLex m).2))
        have hv2 : searchVisits hd acc.1 ≤ 2 * Nat.log 2 (L + 1) :=
          (searchVisits_le_cachedHeight hval.heightConsistent hd).trans hh_acc
        refine ⟨valid_insert hval hd, fun i' x ↦ ?_, fun hd' hhd' ↦ ?_, ?_, ?_⟩
        · rw [elements_insert, Finset.mem_insert, hmem i' x]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro (heq | ⟨hi', hx⟩)
            · have hdir : i' = i := by
                have := congrArg (fun z : QueryHead L n ↦ (ofLex (ofLex z).2).1) heq
                simpa [hd] using this
              subst hdir
              have hx_eq : x = m := by
                have h1 := congrArg (fun z : QueryHead L n ↦ (ofLex z).1) heq
                have h2 := congrArg (fun z : QueryHead L n ↦ (ofLex (ofLex z).2).2) heq
                simp only [hd, ofLex_toLex, sub_left_inj] at h1 h2
                exact (ofLex.injective (Prod.ext h1 h2))
              exact ⟨Or.inr rfl, hx_eq ▸ hmax⟩
            · exact ⟨Or.inl hi', hx⟩
          · rintro ⟨hi' | rfl, hx⟩
            · exact Or.inr ⟨hi', hx⟩
            · rw [hmax, Option.some.injEq] at hx
              exact Or.inl (by subst hx; rfl)
        · rw [elements_insert, Finset.mem_insert] at hhd'
          rcases hhd' with rfl | hmem_acc
          · refine ⟨List.mem_append_right _ List.mem_cons_self, ?_⟩
            simpa [hd, sub_add_cancel] using hmax
          · obtain ⟨h1, h2⟩ := hback hd' hmem_acc
            exact ⟨List.mem_append_left _ h1, h2⟩
        · rw [elements_insert]
          exact (Finset.card_insert_le hd acc.1.elements).trans (by omega)
        · have hmul : (is.length + 1) * (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) =
              is.length * (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) +
                (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) := by ring
          omega
  obtain ⟨hval, hmem, hback, hcard, hvis⟩ := hfold (List.finRange L) (List.nodup_finRange L)
  dsimp only [buildQueryHeads]
  refine ⟨⟨hval, fun i ↦ (htrees i).1, fun _ ↦ Subset.rfl, fun i x ↦ ?_, fun hd hhd ↦ ?_,
    by simp, List.nodup_nil, fun i x hx ↦ by simp [hx], by simp,
    fun i ↦ by rw [(htrees i).2.2.1]; exact min_le_right _ _, by simpa using hcard⟩, ?_⟩
  · simpa [List.mem_finRange] using hmem i x
  · exact (hback hd hhd).2
  · simpa using hvis

/-- Inductive preservation of `QueryInv` + visit count bound + exact top-`M` dominance for
`queryLoop`. -/
private theorem queryLoop_spec {d n L : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin L → EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d)) (S : Finset (Fin n)) (M : ℕ)
    (trees : Fin L → AVLTree (ScoredPoint n))
    (htrees : ∀ i : Fin L, IsTopM M (S.image fun j ↦ toLex (⟪a i, pts j⟫, j)) (trees i)) :
    ∀ (steps : ℕ) (heads : AVLTree (QueryHead L n)) (rem : Fin L → AVLTree (ScoredPoint n))
      (vis : List (Fin L × Fin n)) (visits : ℕ),
      QueryInv pts a q S M trees heads rem vis →
      let r := queryLoop a q steps heads rem vis visits
      (∀ p ∈ r.1, p.2 ∈ S) ∧
      r.1.Nodup ∧
      (r.1.length = vis.length + steps ∨
        ∀ i : Fin L, ∀ x ∈ (trees i).elements, (i, (ofLex x).2) ∈ r.1) ∧
      (∀ p ∈ r.1, ∀ i : Fin L, ∀ x ∈ (trees i).elements, (i, (ofLex x).2) ∉ r.1 →
        ⟪a i, pts (ofLex x).2 - q⟫ ≤ ⟪a p.1, pts p.2 - q⟫) ∧
      r.2 ≤ visits + steps * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) := by
  intro steps
  induction steps with
  | zero =>
    intro heads rem vis visits hinv
    obtain ⟨_, _, _, _, _, hvisS, hnd, hmiss, hdom, _, _⟩ := hinv
    simp only [queryLoop]
    refine ⟨hvisS, hnd, Or.inl (by simp), fun p hp i x hx hx_not ↦ ?_, by simp⟩
    have hx_rem : x ∈ (rem i).elements := by
      by_contra hnr
      exact hx_not ((hmiss i x hx).mp hnr)
    have hlt := hdom p hp i x hx_rem
    have hscore : (ofLex x).1 = ⟪a i, pts (ofLex x).2⟫ := by
      have hmem_img := (htrees i).2.1 hx
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_img
      rw [← hj]; rfl
    have hle_fst : (ofLex x).1 - ⟪a i, q⟫ ≤ ⟪a p.1, pts p.2 - q⟫ := by
      rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
      · exact h1.le
      · exact h1.le
    rwa [hscore, ← inner_sub_right] at hle_fst
  | succ steps ih =>
    intro heads rem vis visits hinv
    obtain ⟨hvalH, hvalR, hsubR, hmemH, hbackH, hvisS, hnd, hmiss, hdom, hcardR, hcardH⟩ := hinv
    have hhH : heads.cachedHeight ≤ 2 * Nat.log 2 (L + 1) :=
      hvalH.cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
    have hv_hmax : avlMaximumVisits heads ≤ 2 * Nat.log 2 (L + 1) :=
      (avlMaximumVisits_le_cachedHeight hvalH.heightConsistent).trans hhH
    simp only [queryLoop]
    cases hmaxH : avlMaximum heads with
    | none =>
      dsimp only
      have hempH : heads.elements = ∅ := avlMaximum_eq_none_iff.mp hmaxH
      have hall_rem_empty : ∀ i : Fin L, (rem i).elements = ∅ := fun i ↦ by
        rw [← avlMaximum_eq_none_iff]
        cases hm : avlMaximum (rem i) with
        | none => rfl
        | some x =>
          have hmem_hd := (hmemH i x).mpr hm
          rw [hempH] at hmem_hd
          exact absurd hmem_hd (Finset.notMem_empty _)
      have hall_vis : ∀ i : Fin L, ∀ x ∈ (trees i).elements, (i, (ofLex x).2) ∈ vis :=
        fun i x hx ↦ (hmiss i x hx).mp (by rw [hall_rem_empty i]; exact Finset.notMem_empty _)
      refine ⟨hvisS, hnd, Or.inr hall_vis, fun _ _ i x hx hnot ↦ absurd (hall_vis i x hx) hnot, ?_⟩
      have hmul : (steps + 1) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) =
          steps * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) +
            (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) := by ring
      omega
    | some hd =>
      dsimp only
      obtain ⟨hhd_mem, hhd_max⟩ := avlMaximum_spec hvalH.ordered hmaxH
      set i : Fin L := (ofLex (ofLex hd).2).1
      set j : Fin n := (ofLex (ofLex hd).2).2
      set score : ℝ := (ofLex hd).1 + ⟪a i, q⟫
      set orig : ScoredPoint n := toLex (score, j)
      have horig_max : avlMaximum (rem i) = some orig := hbackH hd hhd_mem
      obtain ⟨horig_rem, horig_le⟩ := avlMaximum_spec (hvalR i).ordered horig_max
      have horig_tree : orig ∈ (trees i).elements := hsubR i horig_rem
      have horig_img := (htrees i).2.1 horig_tree
      have hjS : j ∈ S ∧ score = ⟪a i, pts j⟫ := by
        obtain ⟨j', hj'S, hj'eq⟩ := Finset.mem_image.mp horig_img
        have h1 := congrArg (fun z : ScoredPoint n ↦ (ofLex z).1) hj'eq
        have h2 := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) hj'eq
        simp only [orig, ofLex_toLex] at h1 h2
        exact ⟨h2 ▸ hj'S, h1.symm.trans (by rw [h2])⟩
      have hhd_eq_pair : hd = toLex (⟪a i, pts j - q⟫, toLex (i, j)) := by
        have h1 : (ofLex hd).1 = ⟪a i, pts j - q⟫ := by
          rw [inner_sub_right, ← hjS.2]; dsimp only [score]; ring
        apply ofLex.injective
        refine Prod.ext h1 ?_
        apply ofLex.injective
        exact Prod.ext rfl rfl
      have hnot_vis : (i, j) ∉ vis := fun hmem ↦
        ((hmiss i orig horig_tree).mpr hmem) horig_rem
      set heads1 := AVLTree.erase hd heads
      set rem_i1 := AVLTree.erase orig (rem i)
      set rem1 := Function.update rem i rem_i1
      have hvalH1 : heads1.Valid := valid_erase hvalH hd
      have hvalR_i1 : rem_i1.Valid := valid_erase (hvalR i) orig
      have helH1 : heads1.elements = heads.elements.erase hd := elements_erase hvalH.ordered hd
      have helR_i1 : rem_i1.elements = (rem i).elements.erase orig :=
        elements_erase (hvalR i).ordered orig
      have hvalR1 : ∀ i', (rem1 i').Valid := fun i' ↦ by
        by_cases h : i' = i
        · subst h; simpa [rem1] using hvalR_i1
        · simpa [rem1, h] using hvalR i'
      have hsubR1 : ∀ i', (rem1 i').elements ⊆ (trees i').elements := fun i' ↦ by
        by_cases h : i' = i
        · subst h; simp only [rem1, Function.update_self, helR_i1]
          exact (Finset.erase_subset _ _).trans (hsubR i)
        · simp only [rem1, Function.update_of_ne h]; exact hsubR i'
      have hcardR1 : ∀ i', (rem1 i').elements.card ≤ M := fun i' ↦ by
        by_cases h : i' = i
        · subst h; simp only [rem1, Function.update_self, helR_i1]
          exact (Finset.card_erase_le).trans (hcardR i)
        · simp only [rem1, Function.update_of_ne h]; exact hcardR i'
      have hmiss1 : ∀ i' : Fin L, ∀ x ∈ (trees i').elements,
          x ∉ (rem1 i').elements ↔ (i', (ofLex x).2) ∈ (i, j) :: vis := fun i' x hx ↦ by
        by_cases h : i' = i
        · subst h
          simp only [rem1, Function.update_self, helR_i1, Finset.mem_erase, not_and,
            List.mem_cons, Prod.mk.injEq, true_and]
          have hx_unique : x = orig ↔ (ofLex x).2 = j := by
            constructor
            · intro heq; subst heq; rfl
            · intro hidx
              obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp ((htrees i).2.1 hx)
              have h1 := congrArg (fun z : ScoredPoint n ↦ (ofLex z).1) hj₁
              have h2 := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) hj₁
              simp only [ofLex_toLex] at h1 h2
              have hsc : (ofLex x).1 = score := by rw [← h1, h2, hidx, hjS.2]
              exact ofLex.injective (Prod.ext hsc hidx)
          constructor
          · intro hnr
            by_cases heq : x = orig
            · exact Or.inl (hx_unique.mp heq)
            · exact Or.inr ((hmiss i x hx).mp (fun hmem ↦ hnr heq hmem))
          · rintro (hidx | hmem) hne hxrem
            · exact hne (hx_unique.mpr hidx)
            · exact ((hmiss i x hx).mpr hmem) hxrem
        · simp only [rem1, Function.update_of_ne h, List.mem_cons, Prod.mk.injEq, h, false_and,
            false_or]
          exact hmiss i' x hx
      have hdom1 : ∀ p ∈ (i, j) :: vis, ∀ i' : Fin L, ∀ x ∈ (rem1 i').elements,
          (toLex ((ofLex x).1 - ⟪a i', q⟫, toLex (i', (ofLex x).2)) : QueryHead L n) <
            toLex (⟪a p.1, pts p.2 - q⟫, toLex (p.1, p.2)) := by
        intro p hp i' x hx
        rcases List.mem_cons.mp hp with rfl | hp_vis
        · rw [← hhd_eq_pair]
          by_cases h : i' = i
          · subst h
            simp only [rem1, Function.update_self, helR_i1, Finset.mem_erase] at hx
            have hlt_orig : x < orig := lt_of_le_of_ne (horig_le x hx.2) hx.1
            have hlt_hd := (queryHead_lt_iff_scoredPoint_lt i ⟪a i, q⟫ x orig).mpr hlt_orig
            have horig_hd : (toLex ((ofLex orig).1 - ⟪a i, q⟫, toLex (i, (ofLex orig).2)) :
                QueryHead L n) = hd := by
              rw [hhd_eq_pair]
              simp only [orig, ofLex_toLex, hjS.2, inner_sub_right]
            rwa [horig_hd] at hlt_hd
          · simp only [rem1, Function.update_of_ne h] at hx
            have hne_rem : (rem i').elements.Nonempty := ⟨x, hx⟩
            cases hm : avlMaximum (rem i') with
            | none => exact absurd (avlMaximum_eq_none_iff.mp hm) hne_rem.ne_empty
            | some m' =>
              obtain ⟨_, hm'_max⟩ := avlMaximum_spec (hvalR i').ordered hm
              have hle1 : (toLex ((ofLex x).1 - ⟪a i', q⟫, toLex (i', (ofLex x).2)) :
                  QueryHead L n) ≤
                  toLex ((ofLex m').1 - ⟪a i', q⟫, toLex (i', (ofLex m').2)) := by
                rcases eq_or_lt_of_le (hm'_max x hx) with rfl | hlt
                · exact le_rfl
                · exact ((queryHead_lt_iff_scoredPoint_lt i' ⟪a i', q⟫ x m').mpr hlt).le
              have hm'_mem : (toLex ((ofLex m').1 - ⟪a i', q⟫, toLex (i', (ofLex m').2)) :
                  QueryHead L n) ∈ heads.elements := (hmemH i' m').mpr hm
              have hle2 := hhd_max _ hm'_mem
              have hne_hd : (toLex ((ofLex m').1 - ⟪a i', q⟫, toLex (i', (ofLex m').2)) :
                  QueryHead L n) ≠ hd := fun heq ↦ by
                have hdir := congrArg (fun z : QueryHead L n ↦ (ofLex (ofLex z).2).1) heq
                simp only [ofLex_toLex] at hdir
                exact h hdir
              exact lt_of_le_of_lt hle1 (lt_of_le_of_ne hle2 hne_hd)
        · exact hdom p hp_vis i' x (by
            by_cases h : i' = i
            · subst h; simp only [rem1, Function.update_self, helR_i1] at hx
              exact Finset.mem_of_mem_erase hx
            · simpa [rem1, h] using hx)
      have hhRi : (rem i).cachedHeight ≤ 2 * Nat.log 2 (M + 1) :=
        (hvalR i).cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by have := hcardR i; omega)))
      have hhRi1 : rem_i1.cachedHeight ≤ 2 * Nat.log 2 (M + 1) :=
        hvalR_i1.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2
            (Nat.log_mono_right (by have := hcardR1 i; simp [rem1] at this; omega)))
      have hv_her : eraseVisits hd heads ≤ 2 * Nat.log 2 (L + 1) :=
        (eraseVisits_le_cachedHeight hvalH.heightConsistent hd).trans hhH
      have hv_rer : eraseVisits orig (rem i) ≤ 2 * Nat.log 2 (M + 1) :=
        (eraseVisits_le_cachedHeight (hvalR i).heightConsistent orig).trans hhRi
      have hv_rmax : avlMaximumVisits rem_i1 ≤ 2 * Nat.log 2 (M + 1) :=
        (avlMaximumVisits_le_cachedHeight hvalR_i1.heightConsistent).trans hhRi1
      have hcardH1 : heads1.elements.card + 1 ≤ L := by
        rw [helH1, Finset.card_erase_of_mem hhd_mem]
        have hpos : 0 < heads.elements.card := Finset.card_pos.mpr ⟨hd, hhd_mem⟩
        omega
      have hhH1 : heads1.cachedHeight ≤ 2 * Nat.log 2 (L + 1) :=
        hvalH1.cachedHeight_le_two_mul_log.trans
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
      cases hmaxR : avlMaximum rem_i1 with
      | none =>
        dsimp only
        have hinv1 : QueryInv pts a q S M trees heads1 rem1 ((i, j) :: vis) := by
          refine ⟨hvalH1, hvalR1, hsubR1, fun i' x ↦ ?_, fun hd' hhd' ↦ ?_,
            fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hjS.1) (hvisS p),
            List.nodup_cons.mpr ⟨hnot_vis, hnd⟩, hmiss1, hdom1, hcardR1, by omega⟩
          · rw [helH1, Finset.mem_erase, hmemH i' x]
            by_cases h : i' = i
            · subst h
              simp only [rem1, Function.update_self, hmaxR, reduceCtorEq, iff_false, not_and]
              intro hne hmax_i
              rw [horig_max, Option.some.injEq] at hmax_i
              subst hmax_i
              apply hne
              rw [hhd_eq_pair]
              simp [orig, hjS.2, inner_sub_right]
            · simp only [rem1, Function.update_of_ne h]
              refine ⟨fun h1 ↦ h1.2, fun h2 ↦ ⟨fun heq ↦ ?_, h2⟩⟩
              have hdir := congrArg (fun z : QueryHead L n ↦ (ofLex (ofLex z).2).1) heq
              simp only [ofLex_toLex] at hdir
              exact h hdir
          · rw [helH1, Finset.mem_erase] at hhd'
            have hne_dir : (ofLex (ofLex hd').2).1 ≠ i := by
              intro hdir
              have h1 := hbackH hd' hhd'.2
              rw [hdir, horig_max, Option.some.injEq] at h1
              apply hhd'.1
              have hsc := congrArg (fun z : ScoredPoint n ↦ (ofLex z).1) h1
              have hidx := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) h1
              simp only [orig, ofLex_toLex] at hsc hidx
              apply ofLex.injective
              refine Prod.ext (by linarith) ?_
              apply ofLex.injective
              exact Prod.ext hdir hidx.symm
            simpa [rem1, hne_dir] using hbackH hd' hhd'.2
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih heads1 rem1 ((i, j) :: vis)
          (visits + avlMaximumVisits heads + eraseVisits hd heads + eraseVisits orig (rem i) +
            avlMaximumVisits rem_i1) hinv1
        refine ⟨h1, h2, ?_, h4, ?_⟩
        · rcases h3 with hlen | hall
          · exact Or.inl (by simp only [List.length_cons] at hlen; omega)
          · exact Or.inr hall
        · have hmul : (steps + 1) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) =
              steps * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) +
                (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) := by ring
          omega
      | some nxt =>
        dsimp only
        set hd_nxt : QueryHead L n :=
          toLex ((ofLex nxt).1 - ⟪a i, q⟫, toLex (i, (ofLex nxt).2))
        set heads2 := AVLTree.insert hd_nxt heads1
        have hv_hins : searchVisits hd_nxt heads1 ≤ 2 * Nat.log 2 (L + 1) :=
          (searchVisits_le_cachedHeight hvalH1.heightConsistent hd_nxt).trans hhH1
        have hinv2 : QueryInv pts a q S M trees heads2 rem1 ((i, j) :: vis) := by
          refine ⟨valid_insert hvalH1 hd_nxt, hvalR1, hsubR1, fun i' x ↦ ?_, fun hd' hhd' ↦ ?_,
            fun p hp ↦ (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hjS.1) (hvisS p),
            List.nodup_cons.mpr ⟨hnot_vis, hnd⟩, hmiss1, hdom1, hcardR1, ?_⟩
          · rw [elements_insert, Finset.mem_insert, helH1, Finset.mem_erase, hmemH i' x]
            by_cases h : i' = i
            · subst h
              simp only [rem1, Function.update_self, hmaxR, Option.some.injEq]
              constructor
              · rintro (heq | ⟨hne, hmax_i⟩)
                · have h1 := congrArg (fun z : QueryHead L n ↦ (ofLex z).1) heq
                  have h2 := congrArg (fun z : QueryHead L n ↦ (ofLex (ofLex z).2).2) heq
                  simp only [hd_nxt, ofLex_toLex, sub_left_inj] at h1 h2
                  exact (ofLex.injective (Prod.ext h1 h2)).symm
                · rw [horig_max, Option.some.injEq] at hmax_i
                  subst hmax_i
                  exfalso; apply hne; rw [hhd_eq_pair]
                  simp [orig, hjS.2, inner_sub_right]
              · intro heq; subst heq; exact Or.inl rfl
            · simp only [rem1, Function.update_of_ne h]
              constructor
              · rintro (heq | ⟨_, h2⟩)
                · have hdir := congrArg (fun z : QueryHead L n ↦ (ofLex (ofLex z).2).1) heq
                  simp only [hd_nxt, ofLex_toLex] at hdir
                  exact absurd hdir h
                · exact h2
              · intro h2
                refine Or.inr ⟨fun heq ↦ ?_, h2⟩
                have hdir := congrArg (fun z : QueryHead L n ↦ (ofLex (ofLex z).2).1) heq
                simp only [ofLex_toLex] at hdir
                exact h hdir
          · rw [elements_insert, Finset.mem_insert, helH1, Finset.mem_erase] at hhd'
            rcases hhd' with rfl | ⟨hne, hmem_orig⟩
            · simpa [hd_nxt, rem1, sub_add_cancel] using hmaxR
            · have hne_dir : (ofLex (ofLex hd').2).1 ≠ i := by
                intro hdir
                have h1 := hbackH hd' hmem_orig
                rw [hdir, horig_max, Option.some.injEq] at h1
                apply hne
                have hsc := congrArg (fun z : ScoredPoint n ↦ (ofLex z).1) h1
                have hidx := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) h1
                simp only [orig, ofLex_toLex] at hsc hidx
                apply ofLex.injective
                refine Prod.ext (by linarith) ?_
                apply ofLex.injective
                exact Prod.ext hdir hidx.symm
              simpa [rem1, hne_dir] using hbackH hd' hmem_orig
          · rw [elements_insert]
            exact (Finset.card_insert_le hd_nxt heads1.elements).trans hcardH1
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih heads2 rem1 ((i, j) :: vis)
          (visits + avlMaximumVisits heads + eraseVisits hd heads + eraseVisits orig (rem i) +
            avlMaximumVisits rem_i1 + searchVisits hd_nxt heads1) hinv2
        refine ⟨h1, h2, ?_, h4, ?_⟩
        · rcases h3 with hlen | hall
          · exact Or.inl (by simp only [List.length_cons] at hlen; omega)
          · exact Or.inr hall
        · have hmul : (steps + 1) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) =
              steps * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) +
                (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) := by ring
          omega

/-- **Exact deterministic top-`M` specification of `afnQueryCopy`**: for any nonempty cluster `S`
whose `L` AVL trees satisfy `IsTopM M`, `afnQueryCopy` returns `best ∈ S`, inspects at most `M`
pairs in `≤ (L + M) * (6 * log₂(L + 1) + 4 * log₂(M + 1))` AVL visits, and satisfies the exact
Pagh et al. dominance property over ALL pairs `(i, p) ∈ Fin L × S` (including truncated ones!). -/
theorem afnQueryCopy_spec {d n L M : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) (a : Fin L → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin n)) (defaultPt : Fin n) (hdef : defaultPt ∈ S)
    (trees : Fin L → AVLTree (ScoredPoint n))
    (htrees : ∀ i : Fin L, IsTopM M (S.image fun j ↦ toLex (⟪a i, pts j⟫, j)) (trees i))
    (q : EuclideanSpace ℝ (Fin d)) :
    let r := afnQueryCopy pts a M trees q defaultPt
    r.1 ∈ S ∧
    r.2.1.Nodup ∧
    r.2.1.length ≤ M ∧
    (∀ p ∈ r.2.1, p.2 ∈ S ∧ Dist.dist q (pts p.2) ≤ Dist.dist q (pts r.1)) ∧
    (∀ i : Fin L, ∀ j ∈ S, (i, j) ∉ r.2.1 →
      r.2.1.length = M ∧ ∀ p ∈ r.2.1, ⟪a i, pts j - q⟫ ≤ ⟪a p.1, pts p.2 - q⟫) ∧
    r.2.2 ≤ (L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) := by
  obtain ⟨hinv0, hv0⟩ := buildQueryHeads_inv pts a q S M trees htrees
  obtain ⟨hvisS, hnd, hlen_or, hdom, hv1⟩ :=
    queryLoop_spec pts a q S M trees htrees M (buildQueryHeads a q trees).1 trees []
      (buildQueryHeads a q trees).2 hinv0
  have hlen_le : ∀ (steps : ℕ) (hd : AVLTree (QueryHead L n))
      (rem : Fin L → AVLTree (ScoredPoint n)) (vis : List (Fin L × Fin n)) (v : ℕ),
      (queryLoop a q steps hd rem vis v).1.length ≤ vis.length + steps := by
    intro steps
    induction steps with
    | zero => intro _ _ _ _; simp [queryLoop]
    | succ s ih =>
      intro hd rem vis v
      simp only [queryLoop]
      cases avlMaximum hd with
      | none => dsimp only; omega
      | some _ =>
        dsimp only
        cases avlMaximum _ with
        | none => dsimp only; exact (ih _ _ _ _).trans (by simp only [List.length_cons]; omega)
        | some _ => dsimp only; exact (ih _ _ _ _).trans (by simp only [List.length_cons]; omega)
  have hlen_M : (queryLoop a q M (buildQueryHeads a q trees).1 trees []
      (buildQueryHeads a q trees).2).1.length ≤ M := by
    simpa using hlen_le M (buildQueryHeads a q trees).1 trees [] (buildQueryHeads a q trees).2
  set vis := (queryLoop a q M (buildQueryHeads a q trees).1 trees []
    (buildQueryHeads a q trees).2).1
  have harg := argmax_foldl_spec pts q S vis defaultPt hdef hvisS
  refine ⟨harg.1, hnd, hlen_M, fun p hp ↦ ⟨hvisS p hp, harg.2.2 p hp⟩, ?_, ?_⟩
  · intro i j hjS hnot
    let x : ScoredPoint n := toLex (⟪a i, pts j⟫, j)
    have hx_img : x ∈ S.image fun j' ↦ toLex (⟪a i, pts j'⟫, j') :=
      Finset.mem_image.mpr ⟨j, hjS, rfl⟩
    by_cases hx_tree : x ∈ (trees i).elements
    · have hlen_eq : vis.length = M := by
        rcases hlen_or with hlen | hall
        · simpa using hlen
        · exact absurd (hall i x hx_tree) hnot
      exact ⟨hlen_eq, fun p hp ↦ hdom p hp i x hx_tree hnot⟩
    · have htree_cardM : (trees i).elements.card = M := by
        have hlt : (trees i).elements.card < (S.image fun j' ↦ toLex (⟪a i, pts j'⟫, j')).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨(htrees i).2.1, fun heq ↦ hx_tree (heq ▸ hx_img)⟩)
        have h1 := (htrees i).2.2.1
        omega
      have hx_lt_all : ∀ z ∈ (trees i).elements,
          ⟪a i, pts j - q⟫ ≤ ⟪a i, pts (ofLex z).2 - q⟫ := by
        intro z hz
        have hlt := (htrees i).2.2.2 z hz x hx_img hx_tree
        have hsc : (ofLex z).1 = ⟪a i, pts (ofLex z).2⟫ := by
          obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp ((htrees i).2.1 hz)
          rw [← hj']; rfl
        have hle1 : (ofLex x).1 ≤ (ofLex z).1 := by
          rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩ <;> linarith
        simp only [x, ofLex_toLex, hsc] at hle1
        rw [inner_sub_right, inner_sub_right]; linarith
      by_cases hex_unvis : ∃ z ∈ (trees i).elements, (i, (ofLex z).2) ∉ vis
      · obtain ⟨z, hz_tree, hz_not⟩ := hex_unvis
        have hlen_eq : vis.length = M := by
          rcases hlen_or with hlen | hall
          · simpa using hlen
          · exact absurd (hall i z hz_tree) hz_not
        exact ⟨hlen_eq, fun p hp ↦ (hx_lt_all z hz_tree).trans (hdom p hp i z hz_tree hz_not)⟩
      · push Not at hex_unvis
        let imgT : Finset (Fin L × Fin n) := (trees i).elements.image fun z ↦ (i, (ofLex z).2)
        have hinj : Set.InjOn (fun z : ScoredPoint n ↦ (i, (ofLex z).2)) (trees i).elements := by
          intro z₁ hz₁ z₂ hz₂ heq
          dsimp only at heq
          have h2 : (ofLex z₁).2 = (ofLex z₂).2 := (Prod.mk.inj heq).2
          obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp ((htrees i).2.1 hz₁)
          obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp ((htrees i).2.1 hz₂)
          have h1a := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) hj₁
          have h2a := congrArg (fun z : ScoredPoint n ↦ (ofLex z).2) hj₂
          simp only [ofLex_toLex] at h1a h2a
          rw [← hj₁, ← hj₂, h1a, h2a, h2]
        have hcard_img : imgT.card = M := by
          rw [Finset.card_image_of_injOn hinj, htree_cardM]
        have hsub_vis : imgT ⊆ vis.toFinset := by
          intro p hp
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
          exact List.mem_toFinset.mpr (hex_unvis z hz)
        have hvis_card : vis.toFinset.card = vis.length := List.toFinset_card_of_nodup hnd
        have hlen_eq : vis.length = M := by
          have := Finset.card_le_card hsub_vis
          omega
        have heq_set : imgT = vis.toFinset := Finset.eq_of_subset_of_card_le hsub_vis (by omega)
        refine ⟨hlen_eq, fun p hp ↦ ?_⟩
        have hp_img : p ∈ imgT := heq_set.symm ▸ List.mem_toFinset.mpr hp
        obtain ⟨z, hz_tree, rfl⟩ := Finset.mem_image.mp hp_img
        exact hx_lt_all z hz_tree
  · dsimp only [afnQueryCopy]
    have hmul1 : (L + M) * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) =
        L * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) +
          M * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) := by ring
    have hmul2 : L * (2 * Nat.log 2 (M + 1) + 2 * Nat.log 2 (L + 1)) ≤
        L * (6 * Nat.log 2 (L + 1) + 4 * Nat.log 2 (M + 1)) :=
      Nat.mul_le_mul_left L (by omega)
    omega

end AvlQuery

end Papers.arxiv_2503_13409
