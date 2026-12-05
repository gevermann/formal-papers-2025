module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17329.Defs
public import Papers.arxiv_2510_17329.Factorization
public import Papers.arxiv_2510_17329.Enhancement
public import Papers.arxiv_2510_17329.Survival
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Distribution and Sum Rules of the First Positive Position

Formalizes Section 2.5 (equations `(2.42)`--`(2.48)` and `(2.50)`--`(2.56)`) and Appendix
`\ref{app3}` of `paper.tex` (`arXiv:2510.17329v1`).

## Main declarations

* `Papers.«arxiv-2510.17329».firstPosJointProb_nonneg`, `firstPosJointProb_le_one`,
  `firstPosJointProb_eq_prob_firstPos`, `firstPosJointProb_eq_prob`,
  `firstPosJointProb_eq_zero_of_range_lt`, `firstPosJointProb_succ`,
  `summable_firstPosJointProb`: joint distribution `f_{n, k}` bounds, path-space hitting
  identification, support, last-step recursion, and summability.
* `Papers.«arxiv-2510.17329».firstPosProb_nonneg`, `firstPosProb_le_one`,
  `firstPosProb_eq_tsum_survivalGreen`, `firstPosProb_eq_zero_of_range_lt`,
  `firstPosGenFun_eq_sum_Icc`: marginal probabilities `f_k` (`\ref{finhomo}`) and polynomial
  reduction of `f̂(z)`.
* `Papers.«arxiv-2510.17329».charLaurent_mul_survivalGenFun_eq`, `firstPosGenFun_eq_prod`,
  `firstPosGenFun_eq_survivalGenFun`, `firstPosGenFun_one`, `sum_firstPosProb_eq_one`,
  `tsum_firstPosProb_eq_one`, `walkLaw_hitsPos_eq_one`, `firstPosProb_eq_prob_firstPosVal`:
  Wiener--Hopf identities (`\ref{fgrel}`, `\ref{fprod}`), normalization, and almost-sure hitting.
* `Papers.«arxiv-2510.17329».prod_one_add_mul_root_eq_sum_elemSymmZero`,
  `firstPosProb_eq_elemSymmZero_sub`, `firstPosProb_one_eq`, `firstPosProb_range_eq_prod`,
  `firstPosProb_range_eq`, `firstPosGenFun_wh`, `sum_firstPosProb_sq`,
  `sum_firstPosProb_mul_shift`: symmetric polynomial formulas (`\ref{skdef}`, `\ref{fkres}`,
  `\ref{fkbdy}`), factorization (`\ref{fwh}`), and quadratic sum rules.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`), Section `\ref{key}`,
  Subsection 2.5 (`\ref{hfull}`, `\ref{finhomo}`--`\ref{fprod}`, `\ref{skdef}`--`\ref{fwh}`),
  and Appendix `\ref{app3}`.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### Private Measure, Symmetry, and Complex Polynomial Helpers -/

private noncomputable def canonicalWalkMeasure {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : Measure (ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ (stepPMF hρ).toMeasure)

private instance instIsProbCanonicalWalk {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : IsProbabilityMeasure (canonicalWalkMeasure hρ) := by
  dsimp [canonicalWalkMeasure]; infer_instance

private def canonicalWalkSum (u : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, u i

private lemma hasLaw_canonicalWalkSum {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    HasLaw canonicalWalkSum (walkLaw hρ) (canonicalWalkMeasure hρ) := by
  have hind : iIndepFun (fun i (u : ℕ → ℤ) ↦ u i) (canonicalWalkMeasure hρ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hlaw : ∀ i : ℕ, HasLaw (fun u : ℕ → ℤ ↦ u i) (stepPMF hρ).toMeasure
      (canonicalWalkMeasure hρ) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have h := TauCeti.Probability.hasLaw_markovChainLaw_partialSums
    (fun i ↦ measurable_pi_apply i) hind hlaw (0 : ℤ)
  rw [← walkLaw_def] at h
  convert h using 1; ext u n; simp [canonicalWalkSum]

private lemma stepPMF_map_neg {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (stepPMF hρ).toMeasure.map Neg.neg = (stepPMF hρ).toMeasure := by
  classical
  ext s _
  rw [Measure.map_apply measurable_neg MeasurableSet.of_discrete,
    PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum]
  refine (tsum_congr fun b : ℤ ↦ ?_).trans
    ((Equiv.neg ℤ).tsum_eq fun b : ℤ ↦ s.indicator (stepPMF hρ) b)
  simp [Set.indicator_apply, stepPMF_apply, hρ.symm b]

private lemma walkLaw_map_neg {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (walkLaw hρ).map (fun ω i ↦ -ω i) = walkLaw hρ := by
  let negPath : (ℕ → ℤ) → (ℕ → ℤ) := fun ω i ↦ -ω i
  have hneg_meas : Measurable negPath := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  have hsum_meas : Measurable canonicalWalkSum :=
    measurable_pi_iff.mpr fun n ↦ Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hl := (hasLaw_canonicalWalkSum hρ).map_eq
  have hcomp : negPath ∘ canonicalWalkSum = canonicalWalkSum ∘ negPath := by
    ext u i; simp [negPath, canonicalWalkSum, Finset.sum_neg_distrib]
  have hcanon : (canonicalWalkMeasure hρ).map negPath = canonicalWalkMeasure hρ := by
    dsimp [canonicalWalkMeasure, negPath]
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_neg), stepPMF_map_neg hρ]
  rw [← hl, Measure.map_map hneg_meas hsum_meas, hcomp, ← Measure.map_map hsum_meas hneg_meas,
    hcanon]

private lemma walkLaw_step_gt_range_eq_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) :
    (walkLaw hρ) {ω : ℕ → ℤ | (K : ℤ) < |ω (m + 1) - ω m|} = 0 := by
  have hl := (hasLaw_canonicalWalkSum hρ).map_eq
  have hmeas : MeasurableSet {ω : ℕ → ℤ | (K : ℤ) < |ω (m + 1) - ω m|} :=
    (MeasurableSet.of_discrete (s := {b : ℤ | (K : ℤ) < |b|})).preimage
      ((measurable_pi_apply (m + 1)).sub (measurable_pi_apply m))
  have hpre : canonicalWalkSum ⁻¹' {ω : ℕ → ℤ | (K : ℤ) < |ω (m + 1) - ω m|} =
      (fun u : ℕ → ℤ ↦ u m) ⁻¹' {b : ℤ | (K : ℤ) < |b|} := by
    ext u; simp [canonicalWalkSum, Finset.sum_range_succ]
  have hsum_meas : Measurable canonicalWalkSum :=
    measurable_pi_iff.mpr fun n ↦ Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [← hl, Measure.map_apply hsum_meas hmeas, hpre,
    ← Measure.map_apply (measurable_pi_apply m) MeasurableSet.of_discrete,
    show (canonicalWalkMeasure hρ).map (fun u : ℕ → ℤ ↦ u m) = (stepPMF hρ).toMeasure from
      Measure.infinitePi_map_eval _ m,
    PMF.toMeasure_apply_eq_tsum, tsum_eq_zero_iff]
  intro b
  by_cases hb : (K : ℤ) < |b|
  · simp [hb, stepPMF_apply, hρ.support_subset b hb]
  · simp [hb]

private lemma walkLaw_ae_init_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∀ᵐ ω ∂(walkLaw hρ), ω 0 = 0 := by
  rw [walkLaw_def]
  exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
    (κ := (stepPMF hρ).toMeasure.additiveWalk) (0 : ℤ)

private lemma enhancementFactor_sq_complex {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    ((enhancementFactor hρ ^ 2 : ℝ) : ℂ) =
      (∏ a : Fin (K - 1), rf.roots a) / (ρ K : ℂ) := by
  have h1 := enhancementFactor_eq_rootEnhancement hρ rf
  rw [rootEnhancement_def] at h1
  have hpos_arg : 0 < (1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re :=
    mul_pos (one_div_pos.mpr hρ.pos_range) (prod_roots_re_pos hρ rf)
  have hsq : enhancementFactor hρ ^ 2 = (1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re := by
    rw [h1, Real.sq_sqrt hpos_arg.le]
  have him := (rootFactorization_im_eq_zero hρ rf).1
  have hprod_eq : (((∏ a : Fin (K - 1), rf.roots a).re : ℝ) : ℂ) =
      ∏ a : Fin (K - 1), rf.roots a := Complex.ext rfl him.symm
  rw [hsq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, hprod_eq]; ring

private lemma poly_coeff_sum {R : Type*} [Semiring R] (d : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (s : Finset ℕ) (c : ℕ → R)
    (i : ℕ) :
    (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k).coeff i = if i ∈ s then c i else 0 := by
  classical
  rw [poly_coeff_sum]; simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hk)
      fun h ↦ absurd hi h]
    simp [hi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact Finset.sum_eq_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h.symm ▸ hk) hi

private lemma eval_sum_C_mul_X_pow (s : Finset ℕ) (c : ℕ → ℂ) (w : ℂ) :
    (∑ k ∈ s, Polynomial.C (c k) * Polynomial.X ^ k).eval w = ∑ k ∈ s, c k * w ^ k := by
  rw [← Polynomial.coe_evalRingHom w, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [Polynomial.coe_evalRingHom]

private noncomputable def firstPosPoly {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : Polynomial ℂ :=
  ∑ k ∈ Finset.Icc 1 K, Polynomial.C (firstPosProb hρ k : ℂ) * Polynomial.X ^ k

private lemma firstPosPoly_coeff {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (i : ℕ) :
    (firstPosPoly hρ).coeff i = if i ∈ Finset.Icc 1 K then (firstPosProb hρ i : ℂ) else 0 :=
  coeff_sum_C_mul_X_pow (Finset.Icc 1 K) (fun k ↦ (firstPosProb hρ k : ℂ)) i

private lemma tsum_halfLine_finite {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (g : ℕ → ℝ) (k : ℕ) :
    (∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * g j) =
      ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        if m ≤ (k : ℤ) then ρ m * g ((k : ℤ) - m).toNat else 0 := by
  let sj := (Finset.range (k + K + 1)).filter fun j : ℕ ↦ (k : ℤ) - (j : ℤ) ≤ (K : ℤ)
  have hfin : (∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * g j) =
      ∑ j ∈ sj, ρ ((k : ℤ) - (j : ℤ)) * g j := by
    refine tsum_eq_sum fun j hj ↦ ?_
    simp only [sj, Finset.mem_filter, Finset.mem_range, not_and_or, not_lt, not_le] at hj
    have habs : (K : ℤ) < |(k : ℤ) - (j : ℤ)| := by
      rcases hj with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · exact lt_abs.mpr (Or.inl h2)
    simp [hρ.support_subset _ habs]
  rw [hfin, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun j : ℕ ↦ (k : ℤ) - (j : ℤ))
    (fun m : ℤ ↦ ((k : ℤ) - m).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [sj, Finset.mem_filter, Finset.mem_range] at hj
    simp only [Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨?_, hj.2⟩, ?_⟩ <;> omega
  · intro m hm; simp only [sj, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    have htoNat : (((k : ℤ) - m).toNat : ℤ) = (k : ℤ) - m := Int.toNat_of_nonneg (by omega)
    constructor <;> omega
  · intro j _; omega
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have htoNat : (((k : ℤ) - m).toNat : ℤ) = (k : ℤ) - m := Int.toNat_of_nonneg (by omega)
    omega
  · intro j _; rw [show (k : ℤ) - ((k : ℤ) - (j : ℤ)) = (j : ℤ) by omega, Int.toNat_natCast]

private lemma tsum_rho_add_mul {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (f : ℕ → ℝ) {k : ℕ} (N : ℕ) (hk : 1 ≤ k)
    (hN : K + 1 ≤ k + N) :
    (∑' j : ℕ, ρ ((k : ℤ) + (j : ℤ)) * f j) =
      ∑ j ∈ Finset.range N, ρ ((k : ℤ) + (j : ℤ)) * f j := by
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  have habs : (K : ℤ) < |(k : ℤ) + (j : ℤ)| := by rw [abs_of_pos (by omega)]; omega
  rw [hρ.support_subset _ habs, zero_mul]

private def firstPosHitEvent (n k : ℕ) : Set (ℕ → ℤ) :=
  {ω : ℕ → ℤ | (∀ i ∈ Finset.Icc 1 n, ω i ≤ 0) ∧ ω (n + 1) = (k : ℤ)}

private lemma measurableSet_firstPosHitEvent (n k : ℕ) :
    MeasurableSet (firstPosHitEvent n k) := by
  have heq : firstPosHitEvent n k =
      (⋂ i ∈ Finset.Icc 1 n, {ω : ℕ → ℤ | ω i ≤ 0}) ∩
        {ω : ℕ → ℤ | ω (n + 1) = (k : ℤ)} := by
    ext ω; simp [firstPosHitEvent]
  rw [heq]
  exact (Finset.measurableSet_biInter _ fun i _ ↦
    measurableSet_le (measurable_pi_apply i) measurable_const).inter
    ((measurableSet_singleton (k : ℤ)).preimage (measurable_pi_apply (n + 1)))

private lemma firstPosTime_mem_of_hitsPos {ω : ℕ → ℤ} (hhit : hitsPos ω) :
    1 ≤ firstPosTime ω ∧ 0 < ω (firstPosTime ω) := by
  let ⟨m, hm1, hm2⟩ := (hitsPos_def ω).mp hhit
  have hmem := Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ 0 < ω m}) ⟨m, hm1, hm2⟩
  rwa [← firstPosTime_def] at hmem

private lemma firstPosHitEvent_eq_hitsPos (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    firstPosHitEvent n k =
      {ω : ℕ → ℤ | hitsPos ω ∧ firstPosTime ω = n + 1 ∧ firstPosVal ω = (k : ℤ)} := by
  ext ω
  simp only [firstPosHitEvent, Set.mem_ofPred_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have hhit : hitsPos ω := (hitsPos_def ω).mpr ⟨n + 1, by omega, by rw [h2]; omega⟩
    have hmem : n + 1 ∈ {m : ℕ | 1 ≤ m ∧ 0 < ω m} := ⟨by omega, by rw [h2]; omega⟩
    have hle : ∀ m ∈ {m : ℕ | 1 ≤ m ∧ 0 < ω m}, n + 1 ≤ m := fun m hm ↦ by
      by_contra hlt
      linarith [h1 m ⟨hm.1, by omega⟩, hm.2]
    have htime : firstPosTime ω = n + 1 := by
      rw [firstPosTime_def]; exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨n + 1, hmem⟩ hle)
    exact ⟨hhit, htime, by rw [firstPosVal_def, htime, h2]⟩
  · rintro ⟨_, htime, hval⟩
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hle := Nat.sInf_le (s := {m : ℕ | 1 ≤ m ∧ 0 < ω m}) ⟨hi.1, hgt⟩
      rw [← firstPosTime_def, htime] at hle
      omega
    · simpa [firstPosVal_def, htime] using hval

private lemma firstPosHitEvent_pairwiseDisjoint {k : ℕ} (hk : 1 ≤ k) :
    Pairwise fun m n : ℕ ↦ Disjoint (firstPosHitEvent m k) (firstPosHitEvent n k) := by
  intro m n hne
  rw [Set.disjoint_left, firstPosHitEvent_eq_hitsPos m hk, firstPosHitEvent_eq_hitsPos n hk]
  exact fun _ h1 h2 ↦ hne (by have := h1.2.1.symm.trans h2.2.1; omega)

/-! ### Section 2.5: Joint and Marginal First Positive Position Distributions -/

/-- Nonnegativity of the joint first positive position probabilities. -/
theorem firstPosJointProb_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    0 ≤ firstPosJointProb hρ n k := by
  rw [firstPosJointProb_def]; split_ifs <;> [exact le_rfl; exact measureReal_nonneg]

/-- Upper bound `f_{n, k} ≤ 1` on the joint first positive position probabilities. -/
theorem firstPosJointProb_le_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    firstPosJointProb hρ n k ≤ 1 := by
  rw [firstPosJointProb_def]; split_ifs <;> [exact zero_le_one; exact measureReal_le_one]

/-- Path-space hitting identification of `f_{n, k}` with `{hitsPos ω ∧ N(ω) = n ∧ H(ω) = k}` for
`n ≥ 1` and `k ≥ 1`. -/
theorem firstPosJointProb_eq_prob_firstPos {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    firstPosJointProb hρ n k = (walkLaw hρ).real
      {ω : ℕ → ℤ | hitsPos ω ∧ firstPosTime ω = n ∧ firstPosVal ω = (k : ℤ)} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [firstPosJointProb_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    ← firstPosHitEvent_eq_hitsPos m hk, Measure.real_def, Measure.real_def]
  congr 1; refine measure_congr ?_
  filter_upwards [walkLaw_ae_init_zero hρ] with ω hω0
  simp only [firstPosHitEvent, Set.mem_ofPred_eq, Finset.mem_Icc]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 i (by omega), h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ ?_, h2⟩⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · omega
  · exact h1 i ⟨hi_pos, by omega⟩

private lemma prob_iUnion_firstPosHitEvent {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {k : ℕ} (hk : 1 ≤ k) :
    (walkLaw hρ).real (⋃ n : ℕ, firstPosHitEvent n k) = firstPosProb hρ k := by
  rw [Measure.real_def, measure_iUnion (firstPosHitEvent_pairwiseDisjoint hk)
    fun n ↦ measurableSet_firstPosHitEvent n k,
    ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top _ _, firstPosProb_def]
  refine tsum_congr fun n ↦ ?_
  rw [← Measure.real_def, firstPosHitEvent_eq_hitsPos n hk,
    ← firstPosJointProb_eq_prob_firstPos hρ (by omega) hk]

/-- Path-space hitting identification of `f_{n, k}` with `{N(ω) = n ∧ H(ω) = k}` for
`n ≥ 1` and `k ≥ 1`. -/
theorem firstPosJointProb_eq_prob {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    firstPosJointProb hρ n k = (walkLaw hρ).real
      {ω : ℕ → ℤ | firstPosTime ω = n ∧ firstPosVal ω = (k : ℤ)} := by
  rw [firstPosJointProb_eq_prob_firstPos hρ hn hk]
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro h
  have hne : {m : ℕ | 1 ≤ m ∧ 0 < ω m}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have ht := h.1
    rw [firstPosTime_def, hempty, Nat.sInf_empty] at ht
    omega
  exact (hitsPos_def ω).mpr hne

/-- Support cutoff `f_{n, k} = 0` whenever `K < k`. -/
theorem firstPosJointProb_eq_zero_of_range_lt {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) {k : ℕ} (hk : K < k) :
    firstPosJointProb hρ n k = 0 := by
  rw [firstPosJointProb_def]
  split_ifs with h0
  · rfl
  · push Not at h0
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hsub : {ω : ℕ → ℤ | (∀ i < m + 1, ω i ≤ 0) ∧ ω (m + 1) = (k : ℤ)} ⊆
        {ω : ℕ → ℤ | (K : ℤ) < |ω (m + 1) - ω m|} := fun ω hω ↦ by
      have hm := hω.1 m (Nat.lt_succ_self m)
      have hdiff : (K : ℤ) < ω (m + 1) - ω m := by have h2 : ω (m + 1) = (k : ℤ) := hω.2; omega
      exact lt_abs.mpr (Or.inl hdiff)
    rw [Measure.real_def, measure_mono_null hsub (walkLaw_step_gt_range_eq_zero hρ m),
      ENNReal.toReal_zero]

/-- Last-step conditioning identity `f_{n + 1, k} = ∑'_{j ≥ 0} ρ_{k + j} g_{n, j}` for
`k ≥ 1`. -/
theorem firstPosJointProb_succ {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    firstPosJointProb hρ (n + 1) k =
      ∑' j : ℕ, ρ ((k : ℤ) + (j : ℤ)) * survivalProbStep hρ n j := by
  rw [firstPosJointProb_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  let negPath : (ℕ → ℤ) → (ℕ → ℤ) := fun ω i ↦ -ω i
  have hneg_meas : Measurable negPath := measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  let ν : Measure ℤ := Measure.dirac (0 : ℤ)
  let κ : Kernel ℤ ℤ := (stepPMF hρ).toMeasure.additiveWalk
  let pref : (ℕ → ℤ) → (Fin (n + 1) → ℤ) := fun ω i ↦ ω i.1
  let pair : (ℕ → ℤ) → (Fin (n + 1) → ℤ) × ℤ := fun ω ↦ (pref ω, ω (n + 1))
  let A : Set (Fin (n + 1) → ℤ) := {w | ∀ i : Fin (n + 1), 0 ≤ w i}
  have hA_meas : MeasurableSet A := MeasurableSet.of_discrete
  have hpre_neg : {ω : ℕ → ℤ | (∀ i < n + 1, ω i ≤ 0) ∧ ω (n + 1) = (k : ℤ)} =
      negPath ⁻¹' (pair ⁻¹' (A ×ˢ {-(k : ℤ)})) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      negPath, pair, pref, A]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by linarith [h1 i.1 i.2], by simp [h2]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ by have h1i := h1 ⟨i, hi⟩; dsimp only at h1i; omega, by omega⟩⟩
  have hsym_meas : (walkLaw hρ) {ω : ℕ → ℤ | (∀ i < n + 1, ω i ≤ 0) ∧ ω (n + 1) = (k : ℤ)} =
      (walkLaw hρ) (pair ⁻¹' (A ×ˢ {-(k : ℤ)})) := by
    rw [hpre_neg, ← Measure.map_apply hneg_meas
      ((hA_meas.prod (measurableSet_singleton _)).preimage (by fun_prop)), walkLaw_map_neg hρ]
  have hκ_apply : ∀ z : ℤ, κ z {-(k : ℤ)} = ENNReal.ofReal (ρ (-(k : ℤ) - z)) := fun z ↦ by
    dsimp [κ]; rw [Measure.additiveWalk_apply' _ z (measurableSet_singleton _)]
    have hpre : (fun b : ℤ ↦ z + b) ⁻¹' {-(k : ℤ)} = {-(k : ℤ) - z} := by
      ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
    rw [hpre, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, stepPMF_apply]
  have hpref_j : ∀ j : ℕ, ((walkLaw hρ).map pref) (A ∩ {w | w (Fin.last n) = (j : ℤ)}) =
      (walkLaw hρ) {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (j : ℤ)} := fun j ↦ by
    rw [Measure.map_apply (by fun_prop) (hA_meas.inter MeasurableSet.of_discrete)]
    congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, pref,
      Fin.val_last, A]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, Nat.lt_succ_of_le hi⟩, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 (Nat.lt_succ_iff.mp i.2), h2⟩⟩
  have hmeas_eq : (walkLaw hρ) (pair ⁻¹' (A ×ˢ {-(k : ℤ)})) =
      ∑ j ∈ Finset.range (K + 1), ENNReal.ofReal (ρ ((k : ℤ) + (j : ℤ))) *
        (walkLaw hρ) {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (j : ℤ)} := by
    rw [← Measure.map_apply (by fun_prop) (hA_meas.prod (measurableSet_singleton _)), walkLaw_def,
      show (TauCeti.Probability.markovChainLaw ν κ).map pair =
        ((TauCeti.Probability.markovChainLaw ν κ).map pref) ⊗ₘ
          κ.comap (fun w : Fin (n + 1) → ℤ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) from
        TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν κ n,
      Measure.compProd_apply_prod hA_meas (measurableSet_singleton _)]
    have hintegrand : Set.EqOn
        (fun w : Fin (n + 1) → ℤ ↦
          κ.comap (fun w : Fin (n + 1) → ℤ ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n)) w {-(k : ℤ)})
        (fun w : Fin (n + 1) → ℤ ↦ ∑ j ∈ Finset.range (K + 1),
          ({w' : Fin (n + 1) → ℤ | w' (Fin.last n) = (j : ℤ)}).indicator
            (fun _ ↦ ENNReal.ofReal (ρ ((k : ℤ) + (j : ℤ)))) w) A := fun w hw ↦ by
      simp only [Kernel.comap_apply, hκ_apply]
      have hw_nn : 0 ≤ w (Fin.last n) := hw (Fin.last n)
      by_cases hlt : w (Fin.last n) < (K + 1 : ℤ)
      · rw [Finset.sum_eq_single (w (Fin.last n)).toNat]
        · rw [Set.indicator_of_mem (by simp [Int.toNat_of_nonneg hw_nn]),
            Int.toNat_of_nonneg hw_nn, show -(k : ℤ) - w (Fin.last n) =
              -((k : ℤ) + w (Fin.last n)) by ring, hρ.symm]
        · intro j _ hj; rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega)]
        · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
      · rw [hρ.support_subset _ (by rw [abs_of_neg (by omega)]; omega), ENNReal.ofReal_zero]; symm
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega)]
    rw [setLIntegral_congr_fun hA_meas hintegrand, lintegral_finsetSum _ (fun j _ ↦
      Measurable.indicator measurable_const MeasurableSet.of_discrete)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [setLIntegral_indicator MeasurableSet.of_discrete, setLIntegral_const, Set.inter_comm _ A]
    dsimp [ν, κ]; rw [← walkLaw_def, ← hpref_j j]
  rw [Measure.real_def, hsym_meas, hmeas_eq, ENNReal.toReal_sum
    (fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hρ.nonneg _), ← Measure.real_def,
    ← survivalProbStep_def]
  exact (tsum_rho_add_mul hρ (survivalProbStep hρ n) (K + 1) hk (by omega)).symm

/-- Summability of `∑_{n ≥ 0} f_{n + 1, k}` for every `k : ℕ`. -/
theorem summable_firstPosJointProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    Summable (fun n : ℕ ↦ firstPosJointProb hρ (n + 1) k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [summable_zero]
  · have heq : (fun n : ℕ ↦ firstPosJointProb hρ (n + 1) k) = fun n : ℕ ↦
        ∑ j ∈ Finset.range (K + 1), ρ ((k : ℤ) + (j : ℤ)) * survivalProbStep hρ n j := by
      ext n
      rw [firstPosJointProb_succ hρ n hk,
        tsum_rho_add_mul hρ (survivalProbStep hρ n) (K + 1) hk (by omega)]
    rw [heq]
    exact summable_sum fun j _ ↦ (summable_survivalProbStep hρ j).mul_left _

/-- Nonnegativity `0 ≤ f_k` of the marginal first positive position probabilities. -/
theorem firstPosProb_nonneg {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    0 ≤ firstPosProb hρ k := by
  rw [firstPosProb_def]; exact tsum_nonneg fun n ↦ firstPosJointProb_nonneg hρ (n + 1) k

/-- Upper bound `f_k ≤ 1` on the marginal first positive position probabilities. -/
theorem firstPosProb_le_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    firstPosProb hρ k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [firstPosProb_def]
    refine (summable_firstPosJointProb hρ k).tsum_le_of_sum_range_le fun N ↦ ?_
    have hsub : ∀ n : ℕ, firstPosJointProb hρ (n + 1) k =
        (walkLaw hρ).real (firstPosHitEvent n k) := fun n ↦ by
      rw [firstPosJointProb_eq_prob_firstPos hρ (by omega) hk, firstPosHitEvent_eq_hitsPos n hk]
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun n ↦ firstPosHitEvent n k) := fun m _ n _ hne ↦
      firstPosHitEvent_pairwiseDisjoint hk hne
    simp_rw [hsub]
    rw [← measureReal_biUnion_finset hdisj fun n _ ↦ measurableSet_firstPosHitEvent n k]
    exact measureReal_le_one

/-- Green-sum identity `f_k = ∑'_{j ≥ 0} ρ_{k + j} g_j` for `k ≥ 1`. -/
theorem firstPosProb_eq_tsum_survivalGreen {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {k : ℕ} (hk : 1 ≤ k) :
    firstPosProb hρ k = ∑' j : ℕ, ρ ((k : ℤ) + (j : ℤ)) * survivalGreen hρ j := by
  rw [firstPosProb_def]
  have hterm : ∀ n : ℕ, firstPosJointProb hρ (n + 1) k =
      ∑ j ∈ Finset.range (K + 1), ρ ((k : ℤ) + (j : ℤ)) * survivalProbStep hρ n j := fun n ↦ by
    rw [firstPosJointProb_succ hρ n hk,
      tsum_rho_add_mul hρ (survivalProbStep hρ n) (K + 1) hk (by omega)]
  simp_rw [hterm, Summable.tsum_finsetSum fun j _ ↦ (summable_survivalProbStep hρ j).mul_left _]
  have hpull : (∑ j ∈ Finset.range (K + 1),
      ∑' n : ℕ, ρ ((k : ℤ) + (j : ℤ)) * survivalProbStep hρ n j) =
      ∑ j ∈ Finset.range (K + 1), ρ ((k : ℤ) + (j : ℤ)) * survivalGreen hρ j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_left, survivalGreen_def]
  rw [hpull, ← tsum_rho_add_mul hρ (survivalGreen hρ) (K + 1) hk (by omega)]

/-- Support cutoff `f_k = 0` whenever `K < k`. -/
theorem firstPosProb_eq_zero_of_range_lt {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {k : ℕ} (hk : K < k) :
    firstPosProb hρ k = 0 := by
  simp [firstPosProb_def, firstPosJointProb_eq_zero_of_range_lt hρ _ hk]

/-- Polynomial reduction `f̂(z) = ∑_{k=1}^K f_k z^k` for all `z : ℂ`. -/
theorem firstPosGenFun_eq_sum_Icc {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (z : ℂ) :
    firstPosGenFun hρ z = ∑ k ∈ Finset.Icc 1 K, (firstPosProb hρ k : ℂ) * z ^ k := by
  rw [firstPosGenFun_def, tsum_eq_sum (s := Finset.range K)]
  · refine Finset.sum_nbij' (fun j ↦ j + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro j _; omega
    · intro k hk; rw [Finset.mem_Icc] at hk; omega
    · intro j _; rfl
  · intro j hj; rw [Finset.mem_range, not_lt] at hj
    simp [firstPosProb_eq_zero_of_range_lt hρ (by omega : K < j + 1)]

private lemma firstPosPoly_eval {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (w : ℂ) :
    (firstPosPoly hρ).eval w = firstPosGenFun hρ w := by
  rw [firstPosPoly, eval_sum_C_mul_X_pow, firstPosGenFun_eq_sum_Icc hρ w]

/-! ### Section 2.5 & Appendix A.3: Wiener--Hopf Generating Functions and Almost-Sure Hitting -/

private lemma summable_survivalGreen_mul_pow {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ ↦ (survivalGreen hρ k : ℂ) * z ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (enhancementFactor hρ ^ 2))
    fun k ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (survivalGreen_nonneg hρ k)]
  exact mul_le_mul_of_nonneg_right (survivalGreen_le hρ k) (by positivity)

/-- Key Wiener--Hopf identity `ϕ(z) ĝ(z) = 1 - f̂(1 / z)` on the punctured open unit disk
`0 < ‖z‖ < 1`. -/
theorem charLaurent_mul_survivalGenFun_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    charLaurent K ρ z * survivalGenFun hρ z = 1 - firstPosGenFun hρ z⁻¹ := by
  let g := survivalGreen hρ
  let gz := survivalGenFun hρ z
  have hg : Summable (fun k : ℕ ↦ (g k : ℂ) * z ^ k) := summable_survivalGreen_mul_pow hρ hz1
  have hgz_def : gz = ∑' k : ℕ, (g k : ℂ) * z ^ k := survivalGenFun_def hρ z
  have hterm_sum : ∀ m ∈ Finset.Icc (-(K : ℤ)) K,
      HasSum (fun k : ℕ ↦
        ((if m ≤ (k : ℤ) then ρ m * g ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ k)
        ((ρ m : ℂ) * z ^ m * gz -
          if m < 0 then ∑ j ∈ Finset.range (-m).toNat,
            (ρ (-m) : ℂ) * (g j : ℂ) * (z⁻¹) ^ ((-m).toNat - j) else 0) := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    by_cases hm0 : m < 0
    · set r : ℕ := (-m).toNat
      have hr_eq : m = -(r : ℤ) := by omega
      rw [ite_eq_left_of_eq_true (c := m < 0) (h := eq_true hm0)]
      have htail : HasSum (fun k : ℕ ↦ (g (k + r) : ℂ) * z ^ (k + r))
          (gz - ∑ j ∈ Finset.range r, (g j : ℂ) * z ^ j) := by
        refine (hasSum_nat_add_iff r (f := fun j : ℕ ↦ (g j : ℂ) * z ^ j)).mpr ?_
        rw [sub_add_cancel, hgz_def]; exact hg.hasSum
      convert htail.mul_left ((ρ m : ℂ) * z ^ m) using 1
      · ext k
        have hzpow : z ^ m * z ^ (k + r) = z ^ k := by
          rw [← zpow_natCast, ← zpow_add₀ hz0, hr_eq]; simp
        rw [ite_eq_left_of_eq_true (c := m ≤ (k : ℤ)) (h := eq_true (by omega)),
          show ((k : ℤ) - m).toNat = k + r by omega, Complex.ofReal_mul, ← hzpow]; ring
      · rw [mul_sub, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hzinv : z ^ m * z ^ j = (z⁻¹) ^ (r - j) := by
          rw [← zpow_natCast, ← zpow_add₀ hz0, hr_eq,
            show -(r : ℤ) + (j : ℤ) = -((r - j : ℕ) : ℤ) by omega,
            zpow_neg, zpow_natCast, inv_pow]
        rw [show (ρ m : ℂ) * z ^ m * ((g j : ℂ) * z ^ j) =
            (ρ m : ℂ) * (g j : ℂ) * (z ^ m * z ^ j) by ring, hzinv, hρ.symm m]
    · set r : ℕ := m.toNat
      have hr_eq : m = (r : ℤ) := by omega
      rw [ite_eq_right_of_eq_false (c := m < 0) (h := eq_false hm0), sub_zero]
      have htot := (hasSum_nat_add_iff r (g := (ρ m : ℂ) * z ^ m * gz)
        (f := fun k : ℕ ↦ ((if m ≤ (k : ℤ) then ρ m * g ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) *
          z ^ k)).mp ?_
      · have hinit : ∑ i ∈ Finset.range r,
            ((if m ≤ (i : ℤ) then ρ m * g ((i : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have := Finset.mem_range.mp hi; simp [show ¬ m ≤ (i : ℤ) by omega]
        rwa [hinit, add_zero] at htot
      · rw [hgz_def]; convert (hg.hasSum.mul_left ((ρ m : ℂ) * z ^ m)) using 1; ext k
        have hzpow : z ^ m * z ^ k = z ^ (k + r) := by
          rw [hr_eq, zpow_natCast, ← pow_add, add_comm]
        rw [ite_eq_left_of_eq_true (c := m ≤ ((k + r : ℕ) : ℤ)) (h := eq_true (by omega)),
          show (((k + r : ℕ) : ℤ) - m).toNat = k by omega, Complex.ofReal_mul, ← hzpow]; ring
  have hconv_sum := hasSum_sum hterm_sum
  have hconv_eq : (fun k : ℕ ↦ ((g k - (if k = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) * z ^ k) =
      fun k : ℕ ↦ ∑ m ∈ Finset.Icc (-(K : ℤ)) K,
        ((if m ≤ (k : ℤ) then ρ m * g ((k : ℤ) - m).toNat else 0 : ℝ) : ℂ) * z ^ k := by
    ext k
    have hsub : g k - (if k = 0 then (1 : ℝ) else 0) = ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * g j := by
      have := survivalGreen_eq hρ k; dsimp [g]; linarith
    rw [hsub, tsum_halfLine_finite hρ g k, Complex.ofReal_sum, Finset.sum_mul]
  have hlhs_sum : HasSum
      (fun k : ℕ ↦ ((g k - (if k = 0 then (1 : ℝ) else 0) : ℝ) : ℂ) * z ^ k) (gz - 1) := by
    convert hg.hasSum.sub (hasSum_ite_eq 0 (1 : ℂ)) using 1
    · ext k; by_cases hk : k = 0 <;> simp [hk]
    · rw [hgz_def]
  rw [← hconv_eq] at hconv_sum
  have htsum_eq := hlhs_sum.unique hconv_sum
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← stepGenFun_def] at htsum_eq
  have hneg_part : (∑ m ∈ Finset.Icc (-(K : ℤ)) K,
      if m < 0 then ∑ j ∈ Finset.range (-m).toNat,
        (ρ (-m) : ℂ) * (g j : ℂ) * (z⁻¹) ^ ((-m).toNat - j) else 0) =
      firstPosGenFun hρ z⁻¹ := by
    rw [← Finset.sum_filter]
    have hreindex : (∑ m ∈ (Finset.Icc (-(K : ℤ)) K).filter (fun m : ℤ ↦ m < 0),
        ∑ j ∈ Finset.range (-m).toNat,
          (ρ (-m) : ℂ) * (g j : ℂ) * (z⁻¹) ^ ((-m).toNat - j)) =
        ∑ r ∈ Finset.Icc 1 K, ∑ j ∈ Finset.range r,
          (ρ (r : ℤ) : ℂ) * (g j : ℂ) * (z⁻¹) ^ (r - j) := by
      refine Finset.sum_nbij' (fun m : ℤ ↦ (-m).toNat) (fun r : ℕ ↦ -(r : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_filter, Finset.mem_Icc] at hm; rw [Finset.mem_Icc]; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; rw [Finset.mem_filter, Finset.mem_Icc]; omega
      · intro m hm; rw [Finset.mem_filter] at hm; omega
      · intro r hr; rw [Finset.mem_Icc] at hr; omega
      · intro m hm; rw [Finset.mem_filter] at hm
        rw [show (-m : ℤ) = (((-m).toNat : ℤ)) by omega, Int.toNat_natCast]
    rw [hreindex, Finset.sum_sigma']
    have hswap : (∑ p ∈ (Finset.Icc 1 K).sigma (fun r ↦ Finset.range r),
        (ρ (p.1 : ℤ) : ℂ) * (g p.2 : ℂ) * (z⁻¹) ^ (p.1 - p.2)) =
        ∑ q ∈ (Finset.Icc 1 K).sigma (fun l ↦ Finset.range (K + 1 - l)),
          (ρ ((q.1 : ℤ) + (q.2 : ℤ)) : ℂ) * (g q.2 : ℂ) * (z⁻¹) ^ q.1 := by
      refine Finset.sum_nbij' (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
        (fun q : Σ _ : ℕ, ℕ ↦ (⟨q.1 + q.2, q.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega
      · intro q hq; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hq ⊢; omega
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro q _; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
        rw [show ((p.1 - p.2 : ℕ) : ℤ) + (p.2 : ℤ) = (p.1 : ℤ) by omega]
    rw [hswap, ← Finset.sum_sigma' (Finset.Icc 1 K) (fun l ↦ Finset.range (K + 1 - l))
      (fun l j ↦ (ρ ((l : ℤ) + (j : ℤ)) : ℂ) * (g j : ℂ) * (z⁻¹) ^ l),
      firstPosGenFun_eq_sum_Icc hρ z⁻¹]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    rw [← Finset.sum_mul, firstPosProb_eq_tsum_survivalGreen hρ hl.1,
      tsum_rho_add_mul hρ g (K + 1 - l) hl.1 (by omega), Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul]
  rw [hneg_part] at htsum_eq
  rw [charLaurent_def, sub_mul, one_mul]; linear_combination htsum_eq

/-- Product formula `f̂(z) = 1 - (1 - z) ∏_a (1 + z z_a)` for all `z : ℂ`. -/
theorem firstPosGenFun_eq_prod {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (z : ℂ) :
    firstPosGenFun hρ z = 1 - (1 - z) * ∏ a : Fin (K - 1), (1 + z * rf.roots a) := by
  let P₂ : Polynomial ℂ := 1 - (1 - Polynomial.X) *
    ∏ a : Fin (K - 1), (1 + Polynomial.C (rf.roots a) * Polynomial.X)
  have heval2 : ∀ w : ℂ, P₂.eval w = 1 - (1 - w) * ∏ a : Fin (K - 1), (1 + w * rf.roots a) :=
    fun w ↦ by
      simp only [P₂, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C]
      congr 2; exact Finset.prod_congr rfl fun a _ ↦ by ring
  have hpoly_eq : firstPosPoly hρ = P₂ := by
    refine Polynomial.eq_of_infinite_eval_eq (firstPosPoly hρ) P₂ ?_
    have hinj : Function.Injective (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ)) := fun a b h ↦ by
      have := Nat.cast_injective (R := ℂ) h; omega
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
    rintro z₀ ⟨n, rfl⟩
    let w : ℂ := ((n + 2 : ℕ) : ℂ)⁻¹
    have hnorm_z₀ : 1 < ‖((n + 2 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast (by omega : 1 < n + 2)
    have hw0 : w ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have hw_inv : w⁻¹ = ((n + 2 : ℕ) : ℂ) := inv_inv _
    have hw1 : ‖w‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hnorm_z₀
    have hkey := charLaurent_mul_survivalGenFun_eq hρ hw0 hw1
    rw [inv_inv] at hkey
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hw1; simp at hw1
    have hρK : (ρ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.pos_range)
    have hp_roots : (∏ a : Fin (K - 1), rf.roots a) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
    have hp_w : (∏ a : Fin (K - 1), (1 + w * rf.roots a)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
        have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
        rw [norm_mul, norm_neg, norm_one] at hn
        have := mul_lt_mul'' hw1 (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _); linarith
    have hprod_id : (∏ a : Fin (K - 1), ((rf.roots a + w) * (rf.roots a + w⁻¹) / rf.roots a)) =
        (∏ a : Fin (K - 1), (1 + ((n + 2 : ℕ) : ℂ) * rf.roots a)) *
          (∏ a : Fin (K - 1), (1 + w * rf.roots a)) / ∏ a : Fin (K - 1), rf.roots a := by
      rw [← hw_inv, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hza := rf.ne_zero a; field_simp [hw0, hza]; ring
    have hE : ((enhancementFactor hρ : ℂ) ^ 2) = ((enhancementFactor hρ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [charLaurent_eq_prod₂ hρ rf hw0, survivalGenFun_eq hρ rf hw1, hE,
      enhancementFactor_sq_complex hρ rf, hprod_id] at hkey
    have h1sub : 1 - firstPosGenFun hρ ((n + 2 : ℕ) : ℂ) =
        (1 - ((n + 2 : ℕ) : ℂ)) * ∏ a : Fin (K - 1), (1 + ((n + 2 : ℕ) : ℂ) * rf.roots a) := by
      rw [← hkey, hw_inv]; field_simp [h1w, hρK, hp_roots, hp_w]
    change (firstPosPoly hρ).eval ((n + 2 : ℕ) : ℂ) = P₂.eval ((n + 2 : ℕ) : ℂ)
    rw [firstPosPoly_eval, heval2]; linear_combination -h1sub
  rw [← firstPosPoly_eval hρ z, hpoly_eq, heval2 z]

/-- Generating series relation `f̂(z) = 1 - ℰ^2 / ĝ(z)` on the open unit disk `‖z‖ < 1`. -/
theorem firstPosGenFun_eq_survivalGenFun {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : ‖z‖ < 1) :
    firstPosGenFun hρ z = 1 - (enhancementFactor hρ ^ 2 : ℂ) / survivalGenFun hρ z := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  rw [firstPosGenFun_eq_prod hρ rf z, survivalGenFun_eq hρ rf hz]
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h] at hz; simp at hz
  have hp : (∏ a : Fin (K - 1), (1 + z * rf.roots a)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ h0 ↦ by
      have hn := congrArg norm (eq_neg_of_add_eq_zero_right h0)
      rw [norm_mul, norm_neg, norm_one] at hn
      have := mul_lt_mul'' hz (rf.norm_lt_one a) (norm_nonneg _) (norm_nonneg _); linarith
  have hE : (enhancementFactor hρ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [one_le_enhancementFactor hρ])
  field_simp [h1z, hp, hE]

/-- Normalization `f̂(1) = 1`. -/
theorem firstPosGenFun_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    firstPosGenFun hρ 1 = 1 := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  simp [firstPosGenFun_eq_prod hρ rf 1]

/-- Finite normalization `∑_{k=1}^K f_k = 1` of the first positive position distribution. -/
theorem sum_firstPosProb_eq_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∑ k ∈ Finset.Icc 1 K, firstPosProb hρ k = 1 := by
  have h := (firstPosGenFun_eq_sum_Icc hρ 1).symm.trans (firstPosGenFun_one hρ)
  simp only [one_pow, mul_one, ← Complex.ofReal_sum] at h
  exact Complex.ofReal_inj.mp (h.trans Complex.ofReal_one.symm)

/-- Series normalization `∑'_{k ≥ 0} f_k = 1` of the first positive position distribution. -/
theorem tsum_firstPosProb_eq_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∑' k : ℕ, firstPosProb hρ k = 1 := by
  rw [tsum_eq_sum (s := Finset.Icc 1 K), sum_firstPosProb_eq_one hρ]
  intro k hk
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk0 | hkK
  · rw [show k = 0 by omega, firstPosProb_zero]
  · exact firstPosProb_eq_zero_of_range_lt hρ hkK

/-- Almost-sure hitting `ℙ(hitsPos) = 1` of the positive half-line `(0, ∞)`. -/
theorem walkLaw_hitsPos_eq_one {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    (walkLaw hρ).real {ω : ℕ → ℤ | hitsPos ω} = 1 := by
  let U : Set (ℕ → ℤ) := ⋃ k ∈ Finset.Icc 1 K, ⋃ n : ℕ, firstPosHitEvent n k
  have hU_sub : U ⊆ {ω : ℕ → ℤ | hitsPos ω} := fun ω hω ↦ by
    simp only [U, Set.mem_iUnion, exists_prop] at hω
    rcases hω with ⟨k, hk, n, hmem⟩
    rw [firstPosHitEvent_eq_hitsPos n (Finset.mem_Icc.mp hk).1] at hmem; exact hmem.1
  have hdisjK : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ)
      (fun k ↦ ⋃ n : ℕ, firstPosHitEvent n k) := fun k₁ hk₁ k₂ hk₂ hne ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; simp only [Set.mem_iUnion] at h1 h2
    rcases h1, h2 with ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩
    rw [firstPosHitEvent_eq_hitsPos n₁ hk₁.1] at hn₁
    rw [firstPosHitEvent_eq_hitsPos n₂ hk₂.1] at hn₂
    exact hne (Int.ofNat.inj (hn₁.2.2.symm.trans hn₂.2.2))
  have hU_meas : (walkLaw hρ).real U = 1 := by
    dsimp [U]
    rw [measureReal_biUnion_finset hdisjK (fun k _ ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_firstPosHitEvent n k),
      Finset.sum_congr rfl fun k hk ↦ prob_iUnion_firstPosHitEvent hρ (Finset.mem_Icc.mp hk).1,
      sum_firstPosProb_eq_one hρ]
  exact le_antisymm measureReal_le_one (hU_meas ▸ measureReal_mono hU_sub)

/-- Marginal distribution identity `f_k = ℙ(H = k)` for all `k : ℕ`. -/
theorem firstPosProb_eq_prob_firstPosVal {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    firstPosProb hρ k = (walkLaw hρ).real {ω : ℕ → ℤ | firstPosVal ω = (k : ℤ)} := by
  have hhit_ae : ∀ᵐ ω ∂(walkLaw hρ), hitsPos ω := by
    have hhit_meas : MeasurableSet {ω : ℕ → ℤ | hitsPos ω} := by
      rw [show {ω : ℕ → ℤ | hitsPos ω} = ⋃ n : ℕ, {ω : ℕ → ℤ | 0 < ω (n + 1)} by
        ext ω; simp only [Set.mem_ofPred_eq, hitsPos_def, Set.mem_iUnion]
        exact ⟨fun ⟨n, hn, hpos⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩,
          fun ⟨n, hpos⟩ ↦ ⟨n + 1, by omega, hpos⟩⟩]
      exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const (measurable_pi_apply _)
    have h1 : (walkLaw hρ) {ω : ℕ → ℤ | hitsPos ω} = 1 :=
      (ENNReal.toReal_eq_one_iff _).mp (by rw [← Measure.real_def, walkLaw_hitsPos_eq_one hρ])
    rw [ae_iff, show {ω : ℕ → ℤ | ¬hitsPos ω} = {ω : ℕ → ℤ | hitsPos ω}ᶜ from rfl,
      measure_compl hhit_meas (measure_ne_top _ _), h1, measure_univ, tsub_self]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [firstPosProb_zero, Measure.real_def]
    have hnull : (walkLaw hρ) {ω : ℕ → ℤ | firstPosVal ω = ((0 : ℕ) : ℤ)} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hhit_ae)
      intro hhit
      have hpos : 0 < firstPosVal ω := by
        rw [firstPosVal_def]; exact (firstPosTime_mem_of_hitsPos hhit).2
      simp only [Set.mem_ofPred_eq, Nat.cast_zero] at hω; omega
    rw [hnull, ENNReal.toReal_zero]
  · have heq_union : (⋃ n : ℕ, firstPosHitEvent n k) =
        {ω : ℕ → ℤ | hitsPos ω ∧ firstPosVal ω = (k : ℤ)} := by
      ext ω
      simp only [Set.mem_iUnion, firstPosHitEvent_eq_hitsPos _ hk, Set.mem_ofPred_eq]
      refine ⟨fun ⟨n, h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨hhit, hval⟩ ↦ ?_⟩
      exact ⟨firstPosTime ω - 1, hhit,
        by have := (firstPosTime_mem_of_hitsPos hhit).1; omega, hval⟩
    have hcongr : (walkLaw hρ).real {ω : ℕ → ℤ | hitsPos ω ∧ firstPosVal ω = (k : ℤ)} =
        (walkLaw hρ).real {ω : ℕ → ℤ | firstPosVal ω = (k : ℤ)} := by
      rw [Measure.real_def, Measure.real_def]; congr 1
      exact measure_congr (by filter_upwards [hhit_ae] with ω hhit; simp [hhit])
    rw [← hcongr, ← heq_union, prob_iUnion_firstPosHitEvent hρ hk]

/-! ### Section 2.5: Elementary Symmetric Polynomials and Quadratic Sum Rules -/

/-- Expansion `∏_a (1 + z z_a) = ∑_{k=0}^{K-1} S_k z^k` in elementary symmetric polynomials. -/
theorem prod_one_add_mul_root_eq_sum_elemSymmZero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (z : ℂ) :
    ∏ a : Fin (K - 1), (1 + z * rf.roots a) =
      ∑ k ∈ Finset.range K, (elemSymmZero rf k : ℂ) * z ^ k := by
  have hK := hρ.one_le_range
  let Q : Polynomial ℂ := ∏ a : Fin (K - 1), (1 + Polynomial.C (rf.roots a) * Polynomial.X)
  have hQ_star : Q.map (starRingEnd ℂ) = Q := by
    dsimp [Q]; rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Finset.prod_eq_multiset_prod]
    have hm1 : (Finset.univ.val.map fun a ↦
        1 + Polynomial.C ((starRingEnd ℂ) (rf.roots a)) * Polynomial.X) =
        ((Finset.univ.val.map rf.roots).map star).map
          (fun r : ℂ ↦ 1 + Polynomial.C r * Polynomial.X) := by
      rw [Multiset.map_map, Multiset.map_map]; rfl
    have hm2 : (Finset.univ.val.map fun a ↦ 1 + Polynomial.C (rf.roots a) * Polynomial.X) =
        (Finset.univ.val.map rf.roots).map (fun r : ℂ ↦ 1 + Polynomial.C r * Polynomial.X) := by
      rw [Multiset.map_map]; rfl
    rw [hm1, hm2, rootFactorization_conj_symm hρ rf]
  have hQ_exp : Q = ∑ k ∈ Finset.range K, Polynomial.C
      ((Finset.univ.powersetCard k).sum fun s : Finset (Fin (K - 1)) ↦ ∏ a ∈ s, rf.roots a) *
      Polynomial.X ^ k := by
    dsimp [Q]; rw [Finset.prod_one_add]
    have hterm : ∀ s : Finset (Fin (K - 1)),
        (∏ a ∈ s, Polynomial.C (rf.roots a) * Polynomial.X) =
          Polynomial.C (∏ a ∈ s, rf.roots a) * Polynomial.X ^ s.card := fun s ↦ by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range K)
      fun s _ ↦ Finset.mem_range.mpr (by
        have hc := Finset.card_le_univ s
        simp only [Fintype.card_fin] at hc; omega)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : ((Finset.univ : Finset (Fin (K - 1))).powerset.filter fun s ↦ s.card = k) =
        Finset.univ.powersetCard k := by ext s; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_powersetCard.mp hs).2],
      ← Finset.sum_mul, ← map_sum]
  have hcoeff_im : ∀ k ∈ Finset.range K,
      ((Finset.univ.powersetCard k).sum fun s : Finset (Fin (K - 1)) ↦
        ∏ a ∈ s, rf.roots a).im = 0 := fun k hk ↦ by
    have hcoeff : Q.coeff k =
        (Finset.univ.powersetCard k).sum fun s : Finset (Fin (K - 1)) ↦
          ∏ a ∈ s, rf.roots a := by
      rw [hQ_exp, coeff_sum_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hQ_star
    rw [Polynomial.coeff_map, starRingEnd_apply] at hc
    rw [← hcoeff]; exact Complex.conj_eq_iff_im.mp hc
  have hQ_eval : Q.eval z = ∏ a : Fin (K - 1), (1 + z * rf.roots a) := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun a _ ↦ by ring
  rw [← hQ_eval, hQ_exp, eval_sum_C_mul_X_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hre : (Finset.univ.powersetCard k).sum (fun s : Finset (Fin (K - 1)) ↦
      ∏ a ∈ s, rf.roots a) = (elemSymmZero rf k : ℂ) := by
    rw [elemSymmZero_def]; exact Complex.ext rfl (hcoeff_im k hk)
  rw [hre]

/-- Elementary symmetric formula `f_k = S_{k - 1} - S_k` for `1 ≤ k`. -/
theorem firstPosProb_eq_elemSymmZero_sub {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ)
    {k : ℕ} (hk : 1 ≤ k) :
    firstPosProb hρ k = elemSymmZero rf (k - 1) - elemSymmZero rf k := by
  have hK := hρ.one_le_range
  by_cases hkK : k ≤ K
  · let S : Polynomial ℂ := ∑ m ∈ Finset.range K,
      Polynomial.C (elemSymmZero rf m : ℂ) * Polynomial.X ^ m
    let P₂ : Polynomial ℂ := 1 - (1 - Polynomial.X) * S
    have heval : ∀ z : ℂ, (firstPosPoly hρ).eval z = P₂.eval z := fun z ↦ by
      rw [firstPosPoly_eval, firstPosGenFun_eq_prod hρ rf z,
        prod_one_add_mul_root_eq_sum_elemSymmZero hρ rf z]
      dsimp [P₂, S]
      rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, eval_sum_C_mul_X_pow]
    have hpoly := Polynomial.eq_of_infinite_eval_eq (firstPosPoly hρ) P₂
      (Set.infinite_univ.mono fun _ _ ↦ heval _)
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hpoly
    have hc1 : (firstPosPoly hρ).coeff k = (firstPosProb hρ k : ℂ) := by
      rw [firstPosPoly_coeff, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hk, hkK⟩) h]
    have hc2 : P₂.coeff k = ((elemSymmZero rf (k - 1) - elemSymmZero rf k : ℝ) : ℂ) := by
      have hP2_rw : P₂ = 1 - (S - S * Polynomial.X) := by dsimp [P₂]; ring
      have hSk : S.coeff k = if k < K then (elemSymmZero rf k : ℂ) else 0 := by
        simp only [S, coeff_sum_C_mul_X_pow, Finset.mem_range]
      have hSk1 : S.coeff (k - 1) = (elemSymmZero rf (k - 1) : ℂ) := by
        dsimp [S]
        rw [coeff_sum_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr
          (by omega)) h]
      have hSX : (S * Polynomial.X).coeff k = S.coeff (k - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        simp [Polynomial.coeff_mul_X]
      rw [hP2_rw, Polynomial.coeff_sub, Polynomial.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
        zero_sub, Polynomial.coeff_sub, hSX, hSk, hSk1]
      by_cases hlt : k < K
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; push_cast; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_sub, neg_neg, show k = K by omega,
          elemSymmZero_of_range_le rf hK le_rfl, sub_zero]
    rw [hc1, hc2] at hc
    exact Complex.ofReal_inj.mp hc
  · push Not at hkK
    rw [firstPosProb_eq_zero_of_range_lt hρ hkK, elemSymmZero_of_range_le rf hK (by omega),
      elemSymmZero_of_range_le rf hK (by omega), sub_self]

/-- First boundary identity `f_1 = 1 - Re(∑_a z_a)`. -/
theorem firstPosProb_one_eq {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    firstPosProb hρ 1 = 1 - (∑ a : Fin (K - 1), rf.roots a).re := by
  rw [firstPosProb_eq_elemSymmZero_sub hρ rf le_rfl, Nat.sub_self, elemSymmZero_zero,
    elemSymmZero_def, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton]

/-- Root-product boundary identity `f_K = Re(∏_a z_a)`. -/
theorem firstPosProb_range_eq_prod {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    firstPosProb hρ K = (∏ a : Fin (K - 1), rf.roots a).re := by
  have hK := hρ.one_le_range
  rw [firstPosProb_eq_elemSymmZero_sub hρ rf hK, elemSymmZero_of_range_le rf hK le_rfl,
    sub_zero, elemSymmZero_def]
  have hset : (Finset.univ : Finset (Fin (K - 1))).powersetCard (K - 1) = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin (K - 1)))
  rw [hset, Finset.sum_singleton]

/-- Boundary identity `f_K = ℰ^2 ρ_K`. -/
theorem firstPosProb_range_eq {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    firstPosProb hρ K = enhancementFactor hρ ^ 2 * ρ K := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  have hmul : ((enhancementFactor hρ ^ 2 : ℝ) : ℂ) * (ρ K : ℂ) = ∏ a : Fin (K - 1), rf.roots a :=
    (eq_div_iff (Complex.ofReal_ne_zero.mpr hρ.pos_range.ne')).mp
      (enhancementFactor_sq_complex hρ rf)
  rw [← Complex.ofReal_mul] at hmul
  exact (firstPosProb_range_eq_prod hρ rf).trans (congrArg Complex.re hmul).symm

/-- Wiener--Hopf factorization `(1 - f̂(z))(1 - f̂(1 / z)) = ℰ^2 (1 - ẑρ(z))` for `z ≠ 0`. -/
theorem firstPosGenFun_wh {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {z : ℂ} (hz : z ≠ 0) :
    (1 - firstPosGenFun hρ z) * (1 - firstPosGenFun hρ z⁻¹) =
      (enhancementFactor hρ ^ 2 : ℂ) * (1 - stepGenFun K ρ z) := by
  rcases exists_rootFactorization hρ with ⟨rf⟩
  rw [firstPosGenFun_eq_prod hρ rf z, firstPosGenFun_eq_prod hρ rf z⁻¹, ← charLaurent_def,
    charLaurent_eq_prod₂ hρ rf hz]
  have hprod_id : (∏ a : Fin (K - 1), ((rf.roots a + z) * (rf.roots a + z⁻¹) / rf.roots a)) =
      (∏ a : Fin (K - 1), ((1 + z * rf.roots a) * (1 + z⁻¹ * rf.roots a))) /
        ∏ a : Fin (K - 1), rf.roots a := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hza := rf.ne_zero a; field_simp [hz, hza]; ring
  have hE : ((enhancementFactor hρ : ℂ) ^ 2) = ((enhancementFactor hρ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  have hρK : (ρ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ.pos_range)
  have hp : (∏ a : Fin (K - 1), rf.roots a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ rf.ne_zero a
  rw [hprod_id, hE, enhancementFactor_sq_complex hρ rf, sub_sub_cancel, sub_sub_cancel,
    Finset.prod_mul_distrib]
  field_simp [hρK, hp]

private lemma coeff_firstPos_wh_poly {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {m : ℕ} (hm : m ≤ K) :
    (if m = 0 then (1 : ℝ) else -firstPosProb hρ m) +
      ∑ k ∈ Finset.Icc 1 (K - m), firstPosProb hρ k * firstPosProb hρ (k + m) =
      enhancementFactor hρ ^ 2 * ((if m = 0 then (1 : ℝ) else 0) - ρ (m : ℤ)) := by
  let f : ℕ → ℂ := fun k ↦ (firstPosProb hρ k : ℂ)
  let A : Polynomial ℂ := 1 - firstPosPoly hρ
  let B : Polynomial ℂ := Polynomial.X ^ K -
    ∑ l ∈ Finset.Icc 1 K, Polynomial.C (f l) * Polynomial.X ^ (K - l)
  let R : Polynomial ℂ := Polynomial.C (enhancementFactor hρ ^ 2 : ℂ) *
    (charPoly K ρ).map (algebraMap ℝ ℂ)
  have hpoly : A * B = R := by
    refine Polynomial.eq_of_infinite_eval_eq (A * B) R ?_
    have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) := fun a b h ↦ by
      have := Nat.cast_injective (R := ℂ) h; omega
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
    rintro z ⟨n, rfl⟩
    have hz : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hA : A.eval ((n + 1 : ℕ) : ℂ) = 1 - firstPosGenFun hρ ((n + 1 : ℕ) : ℂ) := by
      dsimp [A]; rw [Polynomial.eval_sub, Polynomial.eval_one, firstPosPoly_eval]
    have hB : B.eval ((n + 1 : ℕ) : ℂ) =
        ((n + 1 : ℕ) : ℂ) ^ K * (1 - firstPosGenFun hρ ((n + 1 : ℕ) : ℂ)⁻¹) := by
      dsimp [B]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        ← Polynomial.coe_evalRingHom _, map_sum, firstPosGenFun_eq_sum_Icc hρ,
        mul_sub, mul_one, Finset.mul_sum]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun l hl ↦ ?_)
      simp only [Polynomial.coe_evalRingHom, map_mul, Polynomial.eval_C, map_pow,
        Polynomial.eval_X, f]
      rw [inv_pow, pow_sub₀ _ hz (Finset.mem_Icc.mp hl).2]; ring
    have hR : R.eval ((n + 1 : ℕ) : ℂ) = (enhancementFactor hρ ^ 2 : ℂ) *
        (((n + 1 : ℕ) : ℂ) ^ K * (1 - stepGenFun K ρ ((n + 1 : ℕ) : ℂ))) := by
      dsimp [R]; rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
        ← Polynomial.aeval_def, charPoly_aeval K ρ hz, charLaurent_def]
    change (A * B).eval ((n + 1 : ℕ) : ℂ) = R.eval ((n + 1 : ℕ) : ℂ)
    rw [Polynomial.eval_mul, hA, hB, hR]
    linear_combination (((n + 1 : ℕ) : ℂ) ^ K) * (firstPosGenFun_wh hρ hz)
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (K + m)) hpoly
  have hA_coeff : ∀ i : ℕ, A.coeff i =
      if i = 0 then 1 else if i ∈ Finset.Icc 1 K then -f i else 0 := fun i ↦ by
    rw [show A.coeff i = (1 : Polynomial ℂ).coeff i - (firstPosPoly hρ).coeff i from rfl,
      Polynomial.coeff_one, firstPosPoly_coeff]
    split_ifs with h0 hi <;> simp_all [f]
  have hB_coeff : ∀ j : ℕ, B.coeff j =
      if j = K then 1 else if j < K then -f (K - j) else 0 := fun j ↦ by
    rw [show B.coeff j = (Polynomial.X ^ K).coeff j -
      (∑ l ∈ Finset.Icc 1 K, Polynomial.C (f l) * Polynomial.X ^ (K - l)).coeff j from rfl,
      Polynomial.coeff_X_pow, poly_coeff_sum]
    have hsum : (∑ l ∈ Finset.Icc 1 K, (Polynomial.C (f l) * Polynomial.X ^ (K - l)).coeff j) =
        if j < K then f (K - j) else 0 := by
      split_ifs with hj
      · rw [Finset.sum_eq_single (K - j)]
        · simp [show K - (K - j) = j by omega]
        · intro l hl _; rw [Finset.mem_Icc] at hl; simp [show j ≠ K - l by omega]
        · intro hmem; exact False.elim (hmem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      · exact Finset.sum_eq_zero fun l hl ↦ by
          rw [Finset.mem_Icc] at hl; simp [show j ≠ K - l by omega]
    rw [hsum]; split_ifs with hjk hjlt <;> simp_all
  have hR_coeff : R.coeff (K + m) =
      (enhancementFactor hρ ^ 2 : ℂ) *
        ((if m = 0 then (1 : ℂ) else 0) - (ρ (m : ℤ) : ℂ)) := by
    have hmap : (∑ j ∈ Finset.range (2 * K + 1),
        Polynomial.C (ρ ((j : ℤ) - K)) * Polynomial.X ^ j).map (algebraMap ℝ ℂ) =
        ∑ j ∈ Finset.range (2 * K + 1),
          Polynomial.C (ρ ((j : ℤ) - K) : ℂ) * Polynomial.X ^ j := by
      rw [Polynomial.map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    dsimp [R]
    rw [Polynomial.coeff_C_mul, charPoly_def, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, hmap, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      coeff_sum_C_mul_X_pow,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
      show ((K + m : ℕ) : ℤ) - K = (m : ℤ) by omega]
    have hX : (if K + m = K then (1 : ℂ) else 0) = if m = 0 then 1 else 0 := by simp
    rw [hX]
  have hAB_coeff : (A * B).coeff (K + m) =
      (if m = 0 then (1 : ℂ) else -f m) +
        ∑ k ∈ Finset.Icc 1 (K - m), f k * f (k + m) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ A.coeff i * B.coeff j)]
    have hIcc : (∑ i ∈ Finset.range (K + m + 1), A.coeff i * B.coeff (K + m - i)) =
        ∑ i ∈ Finset.Icc m K, A.coeff i * B.coeff (K + m - i) := by
      symm
      refine Finset.sum_subset
        (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
        fun i hi1 hi2 ↦ ?_
      rw [Finset.mem_range] at hi1; rw [Finset.mem_Icc, not_and_or, not_le] at hi2
      rcases hi2 with him | hiK
      · rw [hB_coeff (K + m - i), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), mul_zero]
      · rw [hA_coeff i, ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_Icc.mp h).2 (by omega)), zero_mul]
    rw [hIcc, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)]
    have hhead : A.coeff m * B.coeff (K + m - m) = if m = 0 then (1 : ℂ) else -f m := by
      rw [show K + m - m = K by omega, hA_coeff m, hB_coeff K, ite_eq_left rfl, mul_one]
      split_ifs with hm0 hmIcc
      · rfl
      · rfl
      · exfalso; exact hmIcc (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
    have htail : (∑ i ∈ (Finset.Icc m K).erase m, A.coeff i * B.coeff (K + m - i)) =
        ∑ k ∈ Finset.Icc 1 (K - m), f k * f (k + m) := by
      refine Finset.sum_nbij' (fun i ↦ i - m) (fun k ↦ k + m) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_erase, Finset.mem_Icc] at hi; rw [Finset.mem_Icc]; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_erase, Finset.mem_Icc]; omega
      · intro i hi; rw [Finset.mem_erase, Finset.mem_Icc] at hi; omega
      · intro k _; omega
      · intro i hi
        rw [Finset.mem_erase, Finset.mem_Icc] at hi
        rw [hA_coeff i, hB_coeff (K + m - i)]
        have hi0 : i ≠ 0 := by omega
        have hiIcc : i ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, hi.2.2⟩
        have hjne : K + m - i ≠ K := by omega
        have hjlt : K + m - i < K := by omega
        simp only [hi0, ↓reduceIte, hiIcc, hjne, hjlt, show K - (K + m - i) = i - m by omega,
          show (i - m) + m = i by omega, neg_mul_neg, mul_comm]
    rw [hhead, htail]
  rw [hAB_coeff, hR_coeff] at hcoeff
  refine Complex.ofReal_inj.mp ?_
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte] at hcoeff ⊢; push_cast; exact hcoeff
  · simp only [hm0, ↓reduceIte] at hcoeff ⊢; push_cast; exact hcoeff

/-- Quadratic sum rule `∑_{k=1}^K f_k^2 = ℰ^2 (1 - ρ_0) - 1`. -/
theorem sum_firstPosProb_sq {K : ℕ} {ρ : ℤ → ℝ} (hρ : IsSymmFiniteRangeStepDist K ρ) :
    ∑ k ∈ Finset.Icc 1 K, firstPosProb hρ k ^ 2 = enhancementFactor hρ ^ 2 * (1 - ρ 0) - 1 := by
  have h := coeff_firstPos_wh_poly hρ (Nat.zero_le K)
  simp only [↓reduceIte, Nat.sub_zero, add_zero, Nat.cast_zero] at h
  have hsq : ∑ k ∈ Finset.Icc 1 K, firstPosProb hρ k * firstPosProb hρ k =
      ∑ k ∈ Finset.Icc 1 K, firstPosProb hρ k ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ (sq (firstPosProb hρ k)).symm
  linarith

/-- Shifted quadratic sum rule `∑_{k=1}^{K-m} f_k f_{k+m} = f_m - ℰ^2 ρ_m` for `1 ≤ m`. -/
theorem sum_firstPosProb_mul_shift {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 (K - m), firstPosProb hρ k * firstPosProb hρ (k + m) =
      firstPosProb hρ m - enhancementFactor hρ ^ 2 * ρ m := by
  by_cases hmK : m ≤ K
  · have h := coeff_firstPos_wh_poly hρ hmK
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)), zero_sub, mul_neg] at h
    linarith
  · push Not at hmK
    rw [show K - m = 0 by omega, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
      firstPosProb_eq_zero_of_range_lt hρ hmK, hρ.support_subset (m : ℤ) (by
        rw [abs_of_pos (by omega)]; exact_mod_cast hmK)]
    ring

end

end Papers.arxiv_2510_17329
