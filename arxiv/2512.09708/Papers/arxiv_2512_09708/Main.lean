module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "A simple geometric proof
   for the characterisation of e-merging functions", arXiv:2512.09708,
   https://arxiv.org/abs/2512.09708. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09708.Defs
public import Papers.arxiv_2512_09708.ConcaveEnvelope

/-!
# Geometric Characterization of E-Merging and Generalised E-Merging Functions

This module completes the geometric proof of the affine-domination characterization for
generalised e-merging and monotone e-merging functions:

- **Nonnegative orthant extension and concave envelope bridge**:
  `Papers.«arxiv-2512.09708».nonnegOrthant`, `Papers.«arxiv-2512.09708».extendNonneg`, and
  `Papers.«arxiv-2512.09708».eMergingConcaveEnvelope` extend a generalised e-merging function
  `F : (Fin K → ℝ≥0) → ℝ≥0` to `Fin K → ℝ` and show that its concave envelope on `nonnegOrthant K`
  is dominated by `u ↦ 2 + ∑ k, u k` (`Convex.IsConcaveMajorantOn`), concave and nonnegative on
  `nonnegOrthant K`, and satisfies `eMergingConcaveEnvelope F 1 ≤ 1` at the interior point
  `1 ∈ interior (nonnegOrthant K)`.
- **Affine domination and characterization**: supporting hyperplane separation at `1` yields
  coefficients `w : Fin K → ℝ` with `w k ∈ Set.Icc 0 1`, `∑ k, w k ≤ 1`, and
  `(F u : ℝ) ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1)`
  (`Papers.«arxiv-2512.09708».generalisedEMerging_dominated_by_affine`), yielding the iff
  characterization of Borel generalised e-merging functions
  (`Papers.«arxiv-2512.09708».isGeneralisedEMerging_iff_affine`), domination of every generalised
  e-merging function by a monotone e-merging function
  (`Papers.«arxiv-2512.09708».exists_eMergingFunction_dominating`), Wang's (2025) characterization
  for measurable monotone functions and for `K = 1` without an external measurability hypothesis
  (`Papers.«arxiv-2512.09708».isEMergingFunction_iff_of_measurable`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_iff_one`), and universe invariance of both
  `IsGeneralisedEMerging` and `IsEMergingFunction`
  (`Papers.«arxiv-2512.09708».isGeneralisedEMerging_iff_type_zero`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_iff_type_zero`).
- **Concrete `K = 2` intended-domain witnesses**: `Papers.«arxiv-2512.09708».meanEMergingTwo`
  exhibits an unbounded monotone e-merging function (and instantiates Lemma 1 in
  `Papers.«arxiv-2512.09708».witness_eMerging_convexComb_le_one`), while
  `Papers.«arxiv-2512.09708».nonMonotoneGeneralisedTwo` exhibits a non-monotone Borel generalised
  e-merging function dominated by a monotone e-merging function, strictly separating
  `IsGeneralisedEMerging` from `IsEMergingFunction`.

## Main declarations

- `Papers.«arxiv-2512.09708».nonnegOrthant`,
  `Papers.«arxiv-2512.09708».convex_nonnegOrthant`,
  `Papers.«arxiv-2512.09708».interior_nonnegOrthant`,
  `Papers.«arxiv-2512.09708».ones_mem_interior_nonnegOrthant`.
- `Papers.«arxiv-2512.09708».extendNonneg`, `Papers.«arxiv-2512.09708».extendNonneg_coe`,
  `Papers.«arxiv-2512.09708».extendNonneg_nonneg`.
- `Papers.«arxiv-2512.09708».eMergingConcaveEnvelope`,
  `Papers.«arxiv-2512.09708».isConcaveMajorantOn_two_add_sum`,
  `Papers.«arxiv-2512.09708».le_eMergingConcaveEnvelope`,
  `Papers.«arxiv-2512.09708».concaveOn_eMergingConcaveEnvelope`,
  `Papers.«arxiv-2512.09708».eMergingConcaveEnvelope_nonneg`,
  `Papers.«arxiv-2512.09708».eMergingConcaveEnvelope_one_le_one`.
- `Papers.«arxiv-2512.09708».generalisedEMerging_dominated_by_affine`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_iff_affine`,
  `Papers.«arxiv-2512.09708».exists_eMergingFunction_dominating`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_iff_of_measurable`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_iff_one`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_iff_type_zero`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_iff_type_zero`.
- `Papers.«arxiv-2512.09708».meanEMergingTwo`,
  `Papers.«arxiv-2512.09708».isEMergingFunction_meanEMergingTwo`,
  `Papers.«arxiv-2512.09708».not_le_one_meanEMergingTwo`,
  `Papers.«arxiv-2512.09708».witness_eMerging_convexComb_le_one`.
- `Papers.«arxiv-2512.09708».nonMonotoneGeneralisedTwo`,
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_nonMonotoneGeneralisedTwo`,
  `Papers.«arxiv-2512.09708».not_monotone_nonMonotoneGeneralisedTwo`,
  `Papers.«arxiv-2512.09708».not_isEMergingFunction_nonMonotoneGeneralisedTwo`,
  `Papers.«arxiv-2512.09708».exists_dominating_eMergingFunction_nonMonotoneGeneralisedTwo`.

## Source correspondence

From `main.tex` (`arXiv:2512.09708v3`):

- Wang (2025) characterization (`main.tex`, lines 56–57):
  `Papers.«arxiv-2512.09708».isEMergingFunction_iff_of_measurable` (making Borel measurability
  explicit for `K ≥ 2`), `Papers.«arxiv-2512.09708».isEMergingFunction_iff_one` (where
  measurability follows automatically from monotonicity for `K = 1`).
- Theorem 1 (`main.tex`, lines 62–65):
  `Papers.«arxiv-2512.09708».generalisedEMerging_dominated_by_affine`.
- Corollary 1 (`main.tex`, lines 69–73):
  `Papers.«arxiv-2512.09708».isGeneralisedEMerging_iff_affine`,
  `Papers.«arxiv-2512.09708».exists_eMergingFunction_dominating`.
- Section *Geometric proof of the characterisation* (`main.tex`, lines 92–113):
  `Papers.«arxiv-2512.09708».nonnegOrthant`, `Papers.«arxiv-2512.09708».extendNonneg`,
  `Papers.«arxiv-2512.09708».eMergingConcaveEnvelope`,
  `Papers.«arxiv-2512.09708».isConcaveMajorantOn_two_add_sum`,
  `Papers.«arxiv-2512.09708».eMergingConcaveEnvelope_one_le_one`,
  and the supporting-hyperplane proof of
  `Papers.«arxiv-2512.09708».generalisedEMerging_dominated_by_affine`.
-/

public section

namespace Papers.arxiv_2512_09708

open Filter Function MeasureTheory Set ProbabilityTheory Convex
open scoped ENNReal NNReal ProbabilityTheory

universe u

/-! ### Orthant extension and concave envelope bridge -/

section OrthantExtension

/-- The nonnegative orthant `{u : Fin K → ℝ | ∀ k : Fin K, 0 ≤ u k}` in `Fin K → ℝ`. -/
def nonnegOrthant (K : ℕ) : Set (Fin K → ℝ) :=
  {u : Fin K → ℝ | ∀ k : Fin K, 0 ≤ u k}

/-- Definitional expansion of `nonnegOrthant`. -/
lemma nonnegOrthant_def (K : ℕ) :
    nonnegOrthant K = {u : Fin K → ℝ | ∀ k : Fin K, 0 ≤ u k} := by
  rw [nonnegOrthant]

@[simp]
lemma mem_nonnegOrthant {K : ℕ} {u : Fin K → ℝ} :
    u ∈ nonnegOrthant K ↔ ∀ k, 0 ≤ u k := by
  rw [nonnegOrthant_def]
  rfl

/-- The nonnegative orthant `nonnegOrthant K` is convex in `Fin K → ℝ`. -/
lemma convex_nonnegOrthant (K : ℕ) : Convex ℝ (nonnegOrthant K) := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ k ↦ ?_
  exact add_nonneg (mul_nonneg ha.le (mem_nonnegOrthant.mp hx k))
    (mul_nonneg hb.le (mem_nonnegOrthant.mp hy k))

/-- The topological interior of `nonnegOrthant K` consists of vectors with strictly positive
coordinates. -/
lemma interior_nonnegOrthant (K : ℕ) :
    interior (nonnegOrthant K) = {u : Fin K → ℝ | ∀ k, 0 < u k} := by
  have hpi : nonnegOrthant K = Set.pi Set.univ (fun _ : Fin K ↦ Set.Ici (0 : ℝ)) := by
    ext u
    simp only [mem_nonnegOrthant, Set.mem_univ_pi, Set.mem_Ici]
  rw [hpi, interior_pi_set Set.finite_univ]
  ext u
  simp

/-- The all-ones vector `1 : Fin K → ℝ` lies in the interior of `nonnegOrthant K`. -/
lemma ones_mem_interior_nonnegOrthant (K : ℕ) :
    (1 : Fin K → ℝ) ∈ interior (nonnegOrthant K) := by
  rw [interior_nonnegOrthant]
  intro k
  simp

/-- Extension of `F : (Fin K → ℝ≥0) → ℝ≥0` to `Fin K → ℝ`, agreeing with `F` on `nonnegOrthant K`
and vanishing outside it. -/
noncomputable def extendNonneg {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) (u : Fin K → ℝ) : ℝ :=
  @dite ℝ (∀ k, 0 ≤ u k) (Classical.propDecidable _)
    (fun h ↦ (F (fun k ↦ ⟨u k, h k⟩) : ℝ)) (fun _ ↦ 0)

/-- Definitional expansion of `extendNonneg`. -/
lemma extendNonneg_def {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) (u : Fin K → ℝ) :
    extendNonneg F u =
      @dite ℝ (∀ k, 0 ≤ u k) (Classical.propDecidable _)
        (fun h ↦ (F (fun k ↦ ⟨u k, h k⟩) : ℝ)) (fun _ ↦ 0) := by
  rw [extendNonneg]

/-- On `nonnegOrthant K`, `extendNonneg F` agrees with `F`. -/
lemma extendNonneg_of_mem {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) {u : Fin K → ℝ}
    (hu : u ∈ nonnegOrthant K) :
    extendNonneg F u = (F (fun k ↦ ⟨u k, mem_nonnegOrthant.mp hu k⟩) : ℝ) := by
  rw [extendNonneg_def]
  exact dite_eq_left (mem_nonnegOrthant.mp hu)

/-- Outside `nonnegOrthant K`, `extendNonneg F` vanishes. -/
lemma extendNonneg_of_notMem {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) {u : Fin K → ℝ}
    (hu : u ∉ nonnegOrthant K) :
    extendNonneg F u = 0 := by
  rw [extendNonneg_def]
  exact dite_eq_right (fun h ↦ hu (mem_nonnegOrthant.mpr h))

@[simp]
lemma extendNonneg_coe {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) (u : Fin K → ℝ≥0) :
    extendNonneg F (fun k ↦ (u k : ℝ)) = (F u : ℝ) := by
  have hu : (fun k ↦ (u k : ℝ)) ∈ nonnegOrthant K :=
    mem_nonnegOrthant.mpr fun k ↦ (u k).coe_nonneg
  rw [extendNonneg_of_mem F hu]
  rfl

/-- `extendNonneg F` is everywhere nonnegative on `Fin K → ℝ`. -/
lemma extendNonneg_nonneg {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) (u : Fin K → ℝ) :
    0 ≤ extendNonneg F u := by
  by_cases hu : u ∈ nonnegOrthant K
  · rw [extendNonneg_of_mem F hu]
    exact (F _).coe_nonneg
  · rw [extendNonneg_of_notMem F hu]

/-- The concave envelope of `extendNonneg F` on the nonnegative orthant `nonnegOrthant K`. -/
noncomputable def eMergingConcaveEnvelope {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) :
    (Fin K → ℝ) → ℝ :=
  concaveEnvelopeOn (nonnegOrthant K) (extendNonneg F)

/-- Definitional expansion of `eMergingConcaveEnvelope`. -/
lemma eMergingConcaveEnvelope_def {K : ℕ} (F : (Fin K → ℝ≥0) → ℝ≥0) :
    eMergingConcaveEnvelope F = concaveEnvelopeOn (nonnegOrthant K) (extendNonneg F) := by
  rw [eMergingConcaveEnvelope]

/-- For any generalised e-merging function `F`, `u ↦ 2 + ∑ k, u k` is a concave majorant of
`extendNonneg F` on `nonnegOrthant K`. -/
theorem isConcaveMajorantOn_two_add_sum {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) :
    Convex.IsConcaveMajorantOn (nonnegOrthant K) (extendNonneg F) (fun u ↦ 2 + ∑ k, u k) := by
  refine (Convex.isConcaveMajorantOn_def _ _ _).mpr ⟨?_, fun u hu ↦ ?_⟩
  · refine concaveOn_iff_forall_pos.mpr ⟨convex_nonnegOrthant K, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have heq : a * (2 + ∑ k, x k) + b * (2 + ∑ k, y k) =
        2 + ∑ k, (a • x + b • y) k := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith
    rw [smul_eq_mul, smul_eq_mul, heq]
  · rw [extendNonneg_of_mem F hu]
    exact eMerging_le_two_add_sum hF (fun k ↦ ⟨u k, mem_nonnegOrthant.mp hu k⟩)

/-- On `nonnegOrthant K`, `extendNonneg F` is bounded above by `eMergingConcaveEnvelope F`
whenever `F` is generalised e-merging. -/
theorem extendNonneg_le_eMergingConcaveEnvelope {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) {u : Fin K → ℝ} (hu : u ∈ nonnegOrthant K) :
    extendNonneg F u ≤ eMergingConcaveEnvelope F u := by
  rw [eMergingConcaveEnvelope_def]
  exact le_concaveEnvelopeOn_of_mem ⟨_, isConcaveMajorantOn_two_add_sum hF⟩ hu

/-- Any generalised e-merging function `F` is dominated on `Fin K → ℝ≥0` by
`eMergingConcaveEnvelope F`. -/
theorem le_eMergingConcaveEnvelope {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) (u : Fin K → ℝ≥0) :
    (F u : ℝ) ≤ eMergingConcaveEnvelope F (fun k ↦ (u k : ℝ)) := by
  rw [← extendNonneg_coe F u]
  exact extendNonneg_le_eMergingConcaveEnvelope hF (mem_nonnegOrthant.mpr fun k ↦ (u k).coe_nonneg)

/-- `eMergingConcaveEnvelope F` is concave on `nonnegOrthant K` for any generalised e-merging
function `F`. -/
theorem concaveOn_eMergingConcaveEnvelope {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) :
    ConcaveOn ℝ (nonnegOrthant K) (eMergingConcaveEnvelope F) := by
  rw [eMergingConcaveEnvelope_def]
  exact concaveOn_concaveEnvelopeOn ⟨_, isConcaveMajorantOn_two_add_sum hF⟩

/-- `eMergingConcaveEnvelope F` is nonnegative on `nonnegOrthant K` for any generalised e-merging
function `F`. -/
theorem eMergingConcaveEnvelope_nonneg {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) {u : Fin K → ℝ} (hu : u ∈ nonnegOrthant K) :
    0 ≤ eMergingConcaveEnvelope F u :=
  (extendNonneg_nonneg F u).trans (extendNonneg_le_eMergingConcaveEnvelope hF hu)

/-- At the all-ones vector `1`, the concave envelope of any generalised e-merging function `F`
satisfies `eMergingConcaveEnvelope F 1 ≤ 1`. -/
theorem eMergingConcaveEnvelope_one_le_one {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) :
    eMergingConcaveEnvelope F 1 ≤ 1 := by
  rw [eMergingConcaveEnvelope_def]
  refine concaveEnvelopeOn_le_of_convexComb ⟨_, isConcaveMajorantOn_two_add_sum hF⟩
    (interior_subset (ones_mem_interior_nonnegOrthant K)) fun n q u hq hsum hu hcomb ↦ ?_
  let unn : Fin n → Fin K → ℝ≥0 := fun j k ↦ ⟨u j k, mem_nonnegOrthant.mp (hu j) k⟩
  have hext : ∀ j, extendNonneg F (u j) = (F (unn j) : ℝ) := fun j ↦
    extendNonneg_of_mem F (hu j)
  have hmean : ∀ k, ∑ j, q j * (unn j k : ℝ) = 1 := fun k ↦ by
    have hk := congr_fun hcomb k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply] at hk
    exact hk
  simpa only [hext] using eMerging_convexComb_le_one hF hq hsum hmean

end OrthantExtension

/-! ### Affine domination and characterizations -/

section MainTheorems

/-- Every generalised e-merging function `F : (Fin K → ℝ≥0) → ℝ≥0` is dominated by an affine map
`u ↦ 1 + ∑ k, w k * (u k - 1)` with weights `w k ∈ Set.Icc 0 1` satisfying `∑ k, w k ≤ 1`. -/
theorem generalisedEMerging_dominated_by_affine {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) :
    ∃ w : Fin K → ℝ, (∀ k, w k ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ k, w k ≤ 1 ∧
      ∀ u : Fin K → ℝ≥0, (F u : ℝ) ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1) := by
  obtain ⟨w, hw⟩ := exists_supporting_affine_majorant_pi_of_nonneg
    (ones_mem_interior_nonnegOrthant K)
    (concaveOn_eMergingConcaveEnvelope hF)
    (fun x hx ↦ eMergingConcaveEnvelope_nonneg hF hx)
  have h1_le : eMergingConcaveEnvelope F 1 ≤ 1 := eMergingConcaveEnvelope_one_le_one hF
  have hw_nonneg_on : ∀ x ∈ nonnegOrthant K, 0 ≤ 1 + ∑ k, w k * (x k - 1) := fun x hx ↦ by
    have h0 := eMergingConcaveEnvelope_nonneg hF hx
    have h1 := hw x hx
    simp only [Pi.one_apply] at h1
    linarith
  have hw0 : ∀ k, 0 ≤ w k := by
    intro k
    by_contra hlt
    push Not at hlt
    let t : ℝ := 1 - 2 / w k
    have ht_nonneg : 0 ≤ t := by
      have hdiv_neg : 2 / w k < 0 := div_neg_of_pos_of_neg zero_lt_two hlt
      linarith
    let x : Fin K → ℝ := Function.update 1 k t
    have hx : x ∈ nonnegOrthant K := mem_nonnegOrthant.mpr fun j ↦ by
      by_cases hj : j = k
      · subst hj
        simpa [x] using ht_nonneg
      · simp [x, hj]
    have hsum_x : ∑ j, w j * (x j - 1) = w k * (t - 1) := by
      rw [Finset.sum_eq_single k]
      · simp [x]
      · intro j _ hj
        simp [x, hj]
      · intro hk_mem
        exact False.elim (hk_mem (Finset.mem_univ k))
    have hge := hw_nonneg_on x hx
    rw [hsum_x] at hge
    have hsub : t - 1 = -(2 / w k) := by
      dsimp [t]
      ring
    have hneg : w k * (t - 1) = -2 := by
      rw [hsub, mul_neg, mul_div_cancel₀ _ hlt.ne]
    linarith
  have hw1 : ∑ k, w k ≤ 1 := by
    have hzero : (0 : Fin K → ℝ) ∈ nonnegOrthant K := mem_nonnegOrthant.mpr fun _ ↦ le_rfl
    have hge := hw_nonneg_on 0 hzero
    simp only [Pi.zero_apply, zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib] at hge
    linarith
  refine ⟨w, fun k ↦ ⟨hw0 k, ?_⟩, hw1, fun u ↦ ?_⟩
  · exact (Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ k)).trans hw1
  · have hu : (fun k ↦ (u k : ℝ)) ∈ nonnegOrthant K :=
      mem_nonnegOrthant.mpr fun k ↦ (u k).coe_nonneg
    have h0 := le_eMergingConcaveEnvelope hF u
    have h1 := hw _ hu
    simp only [Pi.one_apply] at h1
    linarith

/-- Characterization of Borel measurable generalised e-merging functions: a Borel measurable map
`F : (Fin K → ℝ≥0) → ℝ≥0` is generalised e-merging iff it is dominated by an affine map
`u ↦ 1 + ∑ k, w k * (u k - 1)` with `w k ∈ Set.Icc 0 1` and `∑ k, w k ≤ 1`. -/
theorem isGeneralisedEMerging_iff_affine {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : Measurable F) :
    IsGeneralisedEMerging.{u} F ↔
      ∃ w : Fin K → ℝ, (∀ k, w k ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ k, w k ≤ 1 ∧
        ∀ u : Fin K → ℝ≥0, (F u : ℝ) ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1) := by
  refine ⟨generalisedEMerging_dominated_by_affine, ?_⟩
  rintro ⟨w, hw, hw1, hle⟩
  exact isGeneralisedEMerging_of_le_affine hF (fun k ↦ (hw k).1) hw1 hle

/-- Every generalised e-merging function `F` is pointwise dominated by a monotone e-merging
function `G`. -/
theorem exists_eMergingFunction_dominating {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : IsGeneralisedEMerging.{u} F) :
    ∃ G : (Fin K → ℝ≥0) → ℝ≥0, IsEMergingFunction.{u} G ∧ ∀ u, F u ≤ G u := by
  obtain ⟨w, hw, hw1, hle⟩ := generalisedEMerging_dominated_by_affine hF
  refine ⟨affineEMerging w, isEMergingFunction_affineEMerging (fun k ↦ (hw k).1) hw1, fun u ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_affineEMerging_of_weights (fun k ↦ (hw k).1) hw1 u]
  exact hle u

/-- Characterization of Borel measurable e-merging functions: a Borel measurable map
`F : (Fin K → ℝ≥0) → ℝ≥0` is an e-merging function iff it is coordinatewise monotone and
dominated by `u ↦ 1 + ∑ k, w k * (u k - 1)` for weights `w k ∈ Set.Icc 0 1` summing to at most
`1`. -/
theorem isEMergingFunction_iff_of_measurable {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0}
    (hF : Measurable F) :
    IsEMergingFunction.{u} F ↔
      Monotone F ∧
        ∃ w : Fin K → ℝ, (∀ k, w k ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ k, w k ≤ 1 ∧
          ∀ u : Fin K → ℝ≥0, (F u : ℝ) ≤ 1 + ∑ k, w k * ((u k : ℝ) - 1) := by
  constructor
  · intro h
    exact ⟨h.monotone, generalisedEMerging_dominated_by_affine h.isGeneralisedEMerging⟩
  · rintro ⟨hmono, w, hw, hw1, hle⟩
    have hgen : IsGeneralisedEMerging.{u} F :=
      isGeneralisedEMerging_of_le_affine hF (fun k ↦ (hw k).1) hw1 hle
    exact isEMergingFunction_iff.mpr ⟨hmono, (isGeneralisedEMerging_iff.mp hgen).2⟩

private lemma monotone_fin_one_measurable {F : (Fin 1 → ℝ≥0) → ℝ≥0} (hF : Monotone F) :
    Measurable F := by
  have hf_mono : Monotone (fun x : ℝ≥0 ↦ F ((OrderIso.funUnique (Fin 1) ℝ≥0).symm x)) :=
    hF.comp (OrderIso.funUnique (Fin 1) ℝ≥0).symm.monotone
  have hf_meas :
      Measurable (fun x : ℝ≥0 ↦ F ((MeasurableEquiv.funUnique (Fin 1) ℝ≥0).symm x)) :=
    hf_mono.measurable
  have hcomp : (fun u : Fin 1 → ℝ≥0 ↦
      F ((MeasurableEquiv.funUnique (Fin 1) ℝ≥0).symm
        (MeasurableEquiv.funUnique (Fin 1) ℝ≥0 u))) = F := by
    ext u
    rw [MeasurableEquiv.symm_apply_apply]
  rw [← hcomp]
  exact hf_meas.comp (MeasurableEquiv.funUnique (Fin 1) ℝ≥0).measurable

/-- One-dimensional characterization of e-merging functions without an external measurability
hypothesis: `F : (Fin 1 → ℝ≥0) → ℝ≥0` is an e-merging function iff it is monotone and there exists
`w ∈ Set.Icc 0 1` such that `(F u : ℝ) ≤ 1 + w * ((u 0 : ℝ) - 1)` for all `u`. -/
theorem isEMergingFunction_iff_one {F : (Fin 1 → ℝ≥0) → ℝ≥0} :
    IsEMergingFunction.{u} F ↔
      Monotone F ∧
        ∃ w : ℝ, w ∈ Set.Icc (0 : ℝ) 1 ∧
          ∀ u : Fin 1 → ℝ≥0, (F u : ℝ) ≤ 1 + w * ((u 0 : ℝ) - 1) := by
  constructor
  · intro h
    obtain ⟨hmono, w, hw, _, hle⟩ := (isEMergingFunction_iff_of_measurable h.measurable).mp h
    refine ⟨hmono, w 0, hw 0, fun u ↦ ?_⟩
    simpa using hle u
  · rintro ⟨hmono, w, hw, hle⟩
    refine (isEMergingFunction_iff_of_measurable (monotone_fin_one_measurable hmono)).mpr ?_
    refine ⟨hmono, fun _ ↦ w, fun _ ↦ hw, by simpa using hw.2, fun u ↦ ?_⟩
    simpa using hle u

/-- Universe invariance of `IsGeneralisedEMerging`: testing against measurable spaces in universe
`u` is equivalent to testing against measurable spaces in `Type 0`. -/
theorem isGeneralisedEMerging_iff_type_zero {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0} :
    IsGeneralisedEMerging.{u} F ↔ IsGeneralisedEMerging.{0} F := by
  constructor <;> intro hF
  · obtain ⟨w, hw, hw1, hle⟩ := generalisedEMerging_dominated_by_affine.{u} hF
    exact isGeneralisedEMerging_of_le_affine.{0} hF.measurable (fun k ↦ (hw k).1) hw1 hle
  · obtain ⟨w, hw, hw1, hle⟩ := generalisedEMerging_dominated_by_affine.{0} hF
    exact isGeneralisedEMerging_of_le_affine.{u} hF.measurable (fun k ↦ (hw k).1) hw1 hle

/-- Universe invariance of `IsEMergingFunction`: testing against measurable spaces in universe
`u` is equivalent to testing against measurable spaces in `Type 0`. -/
theorem isEMergingFunction_iff_type_zero {K : ℕ} {F : (Fin K → ℝ≥0) → ℝ≥0} :
    IsEMergingFunction.{u} F ↔ IsEMergingFunction.{0} F := by
  constructor <;> intro hF
  · exact (isEMergingFunction_iff_of_measurable.{0} hF.measurable).mpr
      ((isEMergingFunction_iff_of_measurable.{u} hF.measurable).mp hF)
  · exact (isEMergingFunction_iff_of_measurable.{u} hF.measurable).mpr
      ((isEMergingFunction_iff_of_measurable.{0} hF.measurable).mp hF)

end MainTheorems

/-! ### Concrete K = 2 intended-domain witnesses -/

section Witnesses

/-- Arithmetic mean of two e-values `(u 0 + u 1) / 2`, a nontrivial unbounded e-merging
function of arity `2`. -/
noncomputable def meanEMergingTwo (u : Fin 2 → ℝ≥0) : ℝ≥0 :=
  (u 0 + u 1) / 2

/-- Definitional expansion of `meanEMergingTwo`. -/
lemma meanEMergingTwo_def (u : Fin 2 → ℝ≥0) :
    meanEMergingTwo u = (u 0 + u 1) / 2 := by
  rw [meanEMergingTwo]

/-- `meanEMergingTwo` is an e-merging function. -/
theorem isEMergingFunction_meanEMergingTwo : IsEMergingFunction.{u} meanEMergingTwo := by
  let w : Fin 2 → ℝ := fun _ ↦ 2⁻¹
  have hw0 : ∀ k, 0 ≤ w k := fun _ ↦ by norm_num [w]
  have hw1 : ∑ k, w k ≤ 1 := by simp [w]
  have heq : meanEMergingTwo = affineEMerging w := by
    ext u
    rw [coe_affineEMerging_of_weights hw0 hw1 u, meanEMergingTwo_def]
    push_cast
    simp only [Fin.sum_univ_two, w]
    ring
  rw [heq]
  exact isEMergingFunction_affineEMerging hw0 hw1

/-- `meanEMergingTwo` is not bounded above by `1`. -/
theorem not_le_one_meanEMergingTwo : ¬ ∀ u, meanEMergingTwo u ≤ 1 := by
  intro h
  have h2 := h (fun _ ↦ 2)
  rw [meanEMergingTwo_def] at h2
  norm_num at h2

/-- Non-degenerate intended-domain witness instantiating `eMerging_convexComb_le_one` on
`meanEMergingTwo` with distinct points `![0, 2] ≠ ![2, 0]` and uniform weights `1 / 2`. -/
theorem witness_eMerging_convexComb_le_one :
    ∃ (u : Fin 2 → Fin 2 → ℝ≥0) (q : Fin 2 → ℝ),
      u 0 ≠ u 1 ∧
      IsGeneralisedEMerging.{u} meanEMergingTwo ∧
      (∀ j, q j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ j, q j = 1 ∧
      (∀ k, ∑ j, q j * (u j k : ℝ) = 1) ∧
      ∑ j, q j * (meanEMergingTwo (u j) : ℝ) ≤ 1 := by
  let u : Fin 2 → Fin 2 → ℝ≥0 := ![![0, 2], ![2, 0]]
  let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hne : u 0 ≠ u 1 := by
    intro h
    have h0 := congr_fun h 0
    simp [u] at h0
  have hF : IsGeneralisedEMerging.{u} meanEMergingTwo :=
    isEMergingFunction_meanEMergingTwo.{u}.isGeneralisedEMerging
  have hq0 : ∀ j : Fin 2, q j ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num [q], by norm_num [q]⟩
  have hq1 : ∑ j : Fin 2, q j = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [q]
  have hmean : ∀ k : Fin 2, ∑ j : Fin 2, q j * (u j k : ℝ) = 1 := by
    intro k
    fin_cases k <;>
      · rw [Fin.sum_univ_two]
        norm_num [q, u]
  exact ⟨u, q, hne, hF, hq0, hq1, hmean, eMerging_convexComb_le_one hF hq0 hq1 hmean⟩

/-- A non-monotone Borel measurable function `(Fin 2 → ℝ≥0) → ℝ≥0` sending `(u 0, u 1)` to
`1 - u 0` on the unit square `[0, 1]^2` and `0` elsewhere. -/
noncomputable def nonMonotoneGeneralisedTwo (u : Fin 2 → ℝ≥0) : ℝ≥0 :=
  @ite ℝ≥0 (u 0 ≤ 1 ∧ u 1 ≤ 1) (Classical.propDecidable _) (1 - u 0) 0

/-- Definitional expansion of `nonMonotoneGeneralisedTwo`. -/
lemma nonMonotoneGeneralisedTwo_def (u : Fin 2 → ℝ≥0) :
    nonMonotoneGeneralisedTwo u =
      @ite ℝ≥0 (u 0 ≤ 1 ∧ u 1 ≤ 1) (Classical.propDecidable _) (1 - u 0) 0 := by
  rw [nonMonotoneGeneralisedTwo]

/-- Evaluation of `nonMonotoneGeneralisedTwo` on the unit square `[0, 1]^2`. -/
lemma nonMonotoneGeneralisedTwo_of_le {u : Fin 2 → ℝ≥0} (h0 : u 0 ≤ 1) (h1 : u 1 ≤ 1) :
    nonMonotoneGeneralisedTwo u = 1 - u 0 := by
  rw [nonMonotoneGeneralisedTwo_def]
  exact ite_eq_left ⟨h0, h1⟩

/-- Evaluation of `nonMonotoneGeneralisedTwo` outside `[0, 1]^2`. -/
lemma nonMonotoneGeneralisedTwo_of_not {u : Fin 2 → ℝ≥0} (h : ¬ (u 0 ≤ 1 ∧ u 1 ≤ 1)) :
    nonMonotoneGeneralisedTwo u = 0 := by
  rw [nonMonotoneGeneralisedTwo_def]
  exact ite_eq_right h

/-- `nonMonotoneGeneralisedTwo` is everywhere bounded above by `1`. -/
theorem nonMonotoneGeneralisedTwo_le_one (u : Fin 2 → ℝ≥0) :
    nonMonotoneGeneralisedTwo u ≤ 1 := by
  by_cases hu : u 0 ≤ 1 ∧ u 1 ≤ 1
  · rw [nonMonotoneGeneralisedTwo_of_le hu.1 hu.2]
    exact tsub_le_self
  · rw [nonMonotoneGeneralisedTwo_of_not hu]
    exact zero_le_one

/-- `nonMonotoneGeneralisedTwo` is a generalised e-merging function. -/
theorem isGeneralisedEMerging_nonMonotoneGeneralisedTwo :
    IsGeneralisedEMerging.{u} nonMonotoneGeneralisedTwo := by
  have hs : MeasurableSet {u : Fin 2 → ℝ≥0 | u 0 ≤ 1 ∧ u 1 ≤ 1} := by
    have h0 : MeasurableSet {u : Fin 2 → ℝ≥0 | u 0 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 0) measurable_const
    have h1 : MeasurableSet {u : Fin 2 → ℝ≥0 | u 1 ≤ 1} :=
      measurableSet_le (measurable_pi_apply 1) measurable_const
    exact h0.inter h1
  have hmeas : Measurable nonMonotoneGeneralisedTwo := by
    have heq : nonMonotoneGeneralisedTwo =
        fun u ↦ @ite ℝ≥0 (u ∈ {u : Fin 2 → ℝ≥0 | u 0 ≤ 1 ∧ u 1 ≤ 1})
          (Classical.propDecidable _) (1 - u 0) 0 := by
      ext u
      rw [nonMonotoneGeneralisedTwo_def]
      rfl
    rw [heq]
    exact Measurable.ite hs
      (continuous_const.sub (continuous_apply 0)).measurable measurable_const
  refine isGeneralisedEMerging_of_le_affine hmeas (w := 0) (fun _ ↦ le_rfl) (by simp) fun u ↦ ?_
  simpa using NNReal.coe_le_coe.mpr (nonMonotoneGeneralisedTwo_le_one u)

/-- `nonMonotoneGeneralisedTwo` is not coordinatewise monotone. -/
theorem not_monotone_nonMonotoneGeneralisedTwo : ¬ Monotone nonMonotoneGeneralisedTwo := by
  intro hmono
  have hle : nonMonotoneGeneralisedTwo 0 ≤ nonMonotoneGeneralisedTwo 1 :=
    hmono fun _ ↦ zero_le_one
  rw [nonMonotoneGeneralisedTwo_of_le zero_le_one zero_le_one,
    nonMonotoneGeneralisedTwo_of_le le_rfl le_rfl] at hle
  norm_num at hle

/-- `nonMonotoneGeneralisedTwo` is not a (monotone) e-merging function. -/
theorem not_isEMergingFunction_nonMonotoneGeneralisedTwo :
    ¬ IsEMergingFunction.{u} nonMonotoneGeneralisedTwo :=
  fun h ↦ not_monotone_nonMonotoneGeneralisedTwo h.monotone

/-- Separation witness instantiating `exists_eMergingFunction_dominating`:
`nonMonotoneGeneralisedTwo` is a non-monotone generalised e-merging function dominated by a
monotone e-merging function. -/
theorem exists_dominating_eMergingFunction_nonMonotoneGeneralisedTwo :
    IsGeneralisedEMerging.{u} nonMonotoneGeneralisedTwo ∧
      ¬ IsEMergingFunction.{u} nonMonotoneGeneralisedTwo ∧
      ∃ G : (Fin 2 → ℝ≥0) → ℝ≥0,
        IsEMergingFunction.{u} G ∧ ∀ u, nonMonotoneGeneralisedTwo u ≤ G u :=
  ⟨isGeneralisedEMerging_nonMonotoneGeneralisedTwo,
    not_isEMergingFunction_nonMonotoneGeneralisedTwo,
    exists_eMergingFunction_dominating isGeneralisedEMerging_nonMonotoneGeneralisedTwo⟩

end Witnesses

end Papers.arxiv_2512_09708
