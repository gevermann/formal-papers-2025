module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, Xiao-Ming Zhang, Xiao Yuan, Qi
   Zhao, "Efficient Preparation of Quantum States via Randomized Truncation", arXiv:2510.12247,
   https://arxiv.org/abs/2510.12247. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12247.MixingLemma
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Truncation Error Bound (Theorem 1) and Observable Accuracy

This module formalizes the main theorem of Wang, Zhang, Yuan, and Zhao (`arXiv:2510.12247`,
`main.tex`):
* Theorem 1 (`thm: error_bound`, `eq:Sbound`, L286–309) and Appendix B Theorem (`eq:l1small`,
  `eq:gamma_bound`, L496–581): quadratic trace-norm error suppression
  `‖ρ_approx - ρ‖₁ ≤ a² + 2b ≤ 2 c² ε²`, with sharp non-asymptotic bounds
  `a ≤ √(c² + 1) ε ≤ (c + 1) ε ≤ (c + 2) ε` and `b ≤ (c² / 2) ε²`.
* Observable expectation error bound (L311–313):
  `‖Tr[(|ψ⟩⟨ψ| - ρ_approx) O]‖ ≤ 2 c² ‖O‖ ∑ j ∈ B, ‖α_j‖²`.

## Main results

* `norm_unnormSampleState`, `norm_normSampleState`, `isDensityMatrix_randomizedMixture`:
  exact sample normalization `Γ = √(1 - ε² + S²)` and density-matrix validity.
* `sum_smul_unnormSampleState`: unbiased reconstruction `∑_{m ∈ B} p_m |ψ_m⟩ = |ψ⟩`.
* `norm_normSampleState_sub_le`, `mean_bias_le`: sharp per-sample deviation and mean bias bounds.
* `randomized_truncation_error_bound_complex`, `randomized_truncation_error_bound`,
  `randomized_truncation_error_bound_qubits`: Theorem 1 in general complex, real-amplitude, and
  `n`-qubit (`Fin (2 ^ n)`) forms.
* `randomized_truncation_observable_error_le`, `randomized_truncation_observable_error_ofReal_le`:
  observable measurement accuracy bounds.
-/

public section

namespace Papers.arxiv_2510_12247

open Finset Matrix Cslib.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Normalization, unbiasedness, and density-matrix validity -/

omit [Fintype ι] in
/-- Coordinates of the unnormalized ensemble state `|ψ_m⟩` when `A` and `B` are disjoint and
`m ∈ B`. -/
theorem unnormSampleState_apply (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    {m : ι} (hm : m ∈ B) (i : ι) :
    (unnormSampleState α A B m).ofLp i =
      if i ∈ A then α i else if i = m then α m / (sampleProb α B m : ℂ) else 0 := by
  rw [unnormSampleState_eq_add, WithLp.ofLp_add, Pi.add_apply, largeComponent_apply,
    WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  have hmA : m ∉ A := Finset.disjoint_right.mp hdisj hm
  by_cases hiA : i ∈ A
  · have him : i ≠ m := fun h ↦ hmA (h ▸ hiA)
    simp [hiA, him]
  · simp [hiA]

omit [Fintype ι] [DecidableEq ι] in
/-- The amplified amplitude `α_m / p_m` has norm equal to `S = ∑ j ∈ B, ‖α_j‖`. -/
theorem norm_amp_div_sampleProb (α : ι → ℂ) {B : Finset ι} {m : ι} (hm : m ∈ B)
    (hαm : α m ≠ 0) :
    ‖α m / (sampleProb α B m : ℂ)‖ = tailL1 α B := by
  have hS : 0 < tailL1 α B := by
    rw [tailL1_eq_sum]
    exact Finset.sum_pos' (fun j _ ↦ norm_nonneg _) ⟨m, hm, norm_pos_iff.mpr hαm⟩
  have hα_pos : 0 < ‖α m‖ := norm_pos_iff.mpr hαm
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sampleProb_nonneg α B m), sampleProb_eq_div]
  field_simp [hS.ne', hα_pos.ne']

/-- Exact squared norm of every unnormalized ensemble state: `‖ψ_m‖² = ‖ψ_A‖² + S²`
(independent of `m ∈ B`). -/
theorem norm_sq_unnormSampleState (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    {m : ι} (hm : m ∈ B) (hαm : α m ≠ 0) :
    ‖unnormSampleState α A B m‖ ^ 2 = ‖largeComponent α A‖ ^ 2 + tailL1 α B ^ 2 := by
  have hmA : m ∉ A := Finset.disjoint_right.mp hdisj hm
  rw [EuclideanSpace.norm_sq_eq, norm_sq_largeComponent]
  have hterm (i : ι) :
      ‖(unnormSampleState α A B m).ofLp i‖ ^ 2 =
        (if i ∈ A then ‖α i‖ ^ 2 else 0) + (if i = m then tailL1 α B ^ 2 else 0) := by
    rw [unnormSampleState_apply α hdisj hm i]
    by_cases hiA : i ∈ A
    · have him : i ≠ m := fun h ↦ hmA (h ▸ hiA)
      simp [hiA, him]
    · by_cases him : i = m
      · subst him
        simp only [hmA, ↓reduceIte, zero_add]
        rw [norm_amp_div_sampleProb α hm hαm]
      · simp [hiA, him]
  calc
    ∑ i, ‖(unnormSampleState α A B m).ofLp i‖ ^ 2
        = ∑ i, ((if i ∈ A then ‖α i‖ ^ 2 else 0) + (if i = m then tailL1 α B ^ 2 else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i, if i ∈ A then ‖α i‖ ^ 2 else 0) + (∑ i, if i = m then tailL1 α B ^ 2 else 0) :=
          Finset.sum_add_distrib
    _ = (∑ i ∈ A, ‖α i‖ ^ 2) + tailL1 α B ^ 2 := by
          simp [Finset.sum_ite_mem]

/-- Exact norm of every unnormalized ensemble state: `‖ψ_m‖ = Γ = √(1 - ε² + S²)`
(Theorem 1 & Appendix B, Eq. `eq:gamma_bound`). -/
theorem norm_unnormSampleState (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    {m : ι} (hm : m ∈ B) (hαm : α m ≠ 0) :
    ‖unnormSampleState α A B m‖ = normFactor α A B := by
  rw [normFactor_eq_sqrt, ← norm_sq_unnormSampleState α hdisj hm hαm, Real.sqrt_sq (norm_nonneg _)]

/-- Every normalized sample state `|ψ̃_m⟩` is a unit pure state. -/
theorem norm_normSampleState (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) {m : ι} (hm : m ∈ B)
    (hαm : α m ≠ 0) :
    ‖normSampleState α A B m‖ = 1 := by
  have hΓ_ge : 1 ≤ normFactor α A B := one_le_normFactor α hdisj hunion hψ
  have hΓ_pos : 0 < normFactor α A B := lt_of_lt_of_le zero_lt_one hΓ_ge
  rw [normSampleState_eq_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hΓ_pos.le), norm_unnormSampleState α hdisj hm hαm,
    inv_mul_cancel₀ hΓ_pos.ne']

/-- The output `ρ_approx` of Algorithm 1 is a valid density matrix. -/
theorem isDensityMatrix_randomizedMixture (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) (hB : B.Nonempty)
    (hα : ∀ j ∈ B, α j ≠ 0) :
    IsDensityMatrix (randomizedMixture α A B) := by
  rw [randomizedMixture_eq_mixedDensityMatrix]
  exact isDensityMatrix_mixedDensityMatrix B (sampleProb α B) (normSampleState α A B)
    (fun m _ ↦ sampleProb_nonneg α B m)
    (sum_sampleProb_eq_one α (tailL1_pos α hB hα))
    (fun m hm ↦ norm_normSampleState α hdisj hunion hψ hm (hα m hm))

/-- Unbiased reconstruction: the weighted average of unnormalized ensemble states equals the target
state `|ψ⟩`, `∑_{m ∈ B} p_m |ψ_m⟩ = |ψ⟩` (L244 & Appendix B, L568). -/
theorem sum_smul_unnormSampleState (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hB : B.Nonempty) (hα : ∀ j ∈ B, α j ≠ 0) :
    ∑ m ∈ B, sampleProb α B m • unnormSampleState α A B m = stateOfAmps α := by
  have hS : 0 < tailL1 α B := tailL1_pos α hB hα
  have hpsum : ∑ m ∈ B, sampleProb α B m = 1 := sum_sampleProb_eq_one α hS
  have hterm (m : ι) (hm : m ∈ B) :
      sampleProb α B m • unnormSampleState α A B m =
        sampleProb α B m • largeComponent α A + α m • ket m := by
    rw [unnormSampleState_eq_add, smul_add]
    congr 1
    have hp_pos : 0 < sampleProb α B m := sampleProb_pos α hm (hα m hm)
    have hp_ne : (sampleProb α B m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
    rw [← Complex.coe_smul, smul_smul, mul_div_cancel₀ _ hp_ne]
  calc
    ∑ m ∈ B, sampleProb α B m • unnormSampleState α A B m
        = ∑ m ∈ B, (sampleProb α B m • largeComponent α A + α m • ket m) :=
          Finset.sum_congr rfl fun m hm ↦ hterm m hm
    _ = (∑ m ∈ B, sampleProb α B m • largeComponent α A) + ∑ m ∈ B, α m • ket m :=
          Finset.sum_add_distrib
    _ = (∑ m ∈ B, sampleProb α B m) • largeComponent α A + largeComponent α B := by
          rw [← Finset.sum_smul, ← largeComponent_eq_sum]
    _ = largeComponent α A + largeComponent α B := by rw [hpsum, one_smul]
    _ = stateOfAmps α := (stateOfAmps_eq_largeComponent_add α hdisj hunion).symm

/-- The weighted average of normalized sample states is `Γ⁻¹ |ψ⟩` (Appendix B, L569–572). -/
theorem sum_smul_normSampleState (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hB : B.Nonempty) (hα : ∀ j ∈ B, α j ≠ 0) :
    ∑ m ∈ B, sampleProb α B m • normSampleState α A B m =
      (normFactor α A B)⁻¹ • stateOfAmps α := by
  calc
    ∑ m ∈ B, sampleProb α B m • normSampleState α A B m
        = ∑ m ∈ B, (normFactor α A B)⁻¹ • (sampleProb α B m • unnormSampleState α A B m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [normSampleState_eq_smul, smul_comm]
    _ = (normFactor α A B)⁻¹ • ∑ m ∈ B, sampleProb α B m • unnormSampleState α A B m := by
          rw [← Finset.smul_sum]
    _ = (normFactor α A B)⁻¹ • stateOfAmps α := by
          rw [sum_smul_unnormSampleState α hdisj hunion hB hα]

/-! ### Exact mean bias and per-sample deviation bounds -/

/-- Exact value of the mean bias: `b = ‖∑_{m ∈ B} p_m |ψ̃_m⟩ - |ψ⟩‖ = 1 - Γ⁻¹`. -/
theorem mean_bias_eq (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) (hB : B.Nonempty)
    (hα : ∀ j ∈ B, α j ≠ 0) :
    ‖(∑ m ∈ B, sampleProb α B m • normSampleState α A B m) - stateOfAmps α‖ =
      1 - (normFactor α A B)⁻¹ := by
  have hΓ_ge : 1 ≤ normFactor α A B := one_le_normFactor α hdisj hunion hψ
  have hinv_le : (normFactor α A B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΓ_ge
  rw [sum_smul_normSampleState α hdisj hunion hB hα]
  have hsub : (normFactor α A B)⁻¹ • stateOfAmps α - stateOfAmps α =
      ((normFactor α A B)⁻¹ - 1) • stateOfAmps α := by
    rw [sub_smul, one_smul]
  rw [hsub, norm_smul, hψ, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

/-- Non-asymptotic upper bound on `1 - Γ⁻¹`: `1 - Γ⁻¹ ≤ (S² - ε²) / 2` for every unit state. -/
theorem one_sub_inv_normFactor_le (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) :
    1 - (normFactor α A B)⁻¹ ≤ (tailL1 α B ^ 2 - tailL2Sq α B) / 2 := by
  set Γ := normFactor α A B
  have hΓ_ge : 1 ≤ Γ := one_le_normFactor α hdisj hunion hψ
  have hΓ_pos : 0 < Γ := lt_of_lt_of_le zero_lt_one hΓ_ge
  have hΓ_sq : Γ ^ 2 = 1 - tailL2Sq α B + tailL1 α B ^ 2 := by
    rw [show Γ = Real.sqrt (1 - tailL2Sq α B + tailL1 α B ^ 2) from
      normFactor_eq_sqrt_one_sub_add α hdisj hunion hψ]
    exact Real.sq_sqrt (by linarith [tailL2Sq_le_tailL1_sq α B])
  have hnum_nonneg : 0 ≤ tailL1 α B ^ 2 - tailL2Sq α B := by
    linarith [tailL2Sq_le_tailL1_sq α B]
  have hident : 1 - Γ⁻¹ = (tailL1 α B ^ 2 - tailL2Sq α B) / (Γ * (Γ + 1)) := by
    have hΓ1_ne : Γ + 1 ≠ 0 := by linarith
    field_simp [hΓ_pos.ne', hΓ1_ne]
    nlinarith [hΓ_sq]
  rw [hident]
  have hden : 2 ≤ Γ * (Γ + 1) := by nlinarith
  exact div_le_div_of_nonneg_left hnum_nonneg (by norm_num) hden

/-- Sharp non-asymptotic mean-bias bound: under `S ≤ c ε`, `b ≤ (c² / 2) ε²` (Appendix B,
Eq. (23), without any `O(ε⁴)` remainder). -/
theorem mean_bias_le (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) (hB : B.Nonempty)
    (hα : ∀ j ∈ B, α j ≠ 0) {c : ℝ} (hc : tailL1 α B ≤ c * tailL2 α B) :
    ‖(∑ m ∈ B, sampleProb α B m • normSampleState α A B m) - stateOfAmps α‖ ≤
      c ^ 2 / 2 * tailL2Sq α B := by
  have hS_sq : tailL1 α B ^ 2 ≤ c ^ 2 * tailL2Sq α B := by
    have hsq := sq_le_sq' (by linarith [tailL1_nonneg α B]) hc
    rw [mul_pow, tailL2_sq] at hsq
    exact hsq
  calc
    ‖(∑ m ∈ B, sampleProb α B m • normSampleState α A B m) - stateOfAmps α‖
        = 1 - (normFactor α A B)⁻¹ := mean_bias_eq α hdisj hunion hψ hB hα
    _ ≤ (tailL1 α B ^ 2 - tailL2Sq α B) / 2 := one_sub_inv_normFactor_le α hdisj hunion hψ
    _ ≤ tailL1 α B ^ 2 / 2 := by linarith [tailL2Sq_nonneg α B]
    _ ≤ c ^ 2 / 2 * tailL2Sq α B := by linarith

/-- Exact inner product between a normalized sample state and the target state:
`⟨ψ̃_m | ψ⟩ = Γ⁻¹ (1 - ε² + S ‖α_m‖)`. -/
theorem inner_normSampleState_stateOfAmps (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) {m : ι} (hm : m ∈ B)
    (hαm : α m ≠ 0) :
    inner ℂ (normSampleState α A B m) (stateOfAmps α) =
      (((normFactor α A B)⁻¹ * (1 - tailL2Sq α B + tailL1 α B * ‖α m‖) : ℝ) : ℂ) := by
  have hmA : m ∉ A := Finset.disjoint_right.mp hdisj hm
  have hS_pos : 0 < tailL1 α B := by
    rw [tailL1_eq_sum]
    exact Finset.sum_pos' (fun j _ ↦ norm_nonneg _) ⟨m, hm, norm_pos_iff.mpr hαm⟩
  have hα_pos : 0 < ‖α m‖ := norm_pos_iff.mpr hαm
  have hinner_unnorm :
      inner ℂ (unnormSampleState α A B m) (stateOfAmps α) =
        ((1 - tailL2Sq α B + tailL1 α B * ‖α m‖ : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hterm (i : ι) :
        (stateOfAmps α).ofLp i * star ((unnormSampleState α A B m).ofLp i) =
          (if i ∈ A then ((‖α i‖ ^ 2 : ℝ) : ℂ) else 0) +
            (if i = m then ((tailL1 α B * ‖α m‖ : ℝ) : ℂ) else 0) := by
      rw [stateOfAmps_apply, unnormSampleState_apply α hdisj hm i]
      by_cases hiA : i ∈ A
      · have him : i ≠ m := fun h ↦ hmA (h ▸ hiA)
        simp only [hiA, ↓reduceIte, him, add_zero]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · by_cases him : i = m
        · subst him
          simp only [hiA, ↓reduceIte, zero_add]
          rw [star_div₀, Complex.star_def, Complex.conj_ofReal, mul_div_assoc',
            Complex.mul_conj, Complex.normSq_eq_norm_sq, sampleProb_eq_div]
          push_cast
          field_simp [hS_pos.ne', hα_pos.ne']
        · simp [hiA, him]
    calc
      ∑ i, (stateOfAmps α).ofLp i * star ((unnormSampleState α A B m).ofLp i)
          = ∑ i, ((if i ∈ A then ((‖α i‖ ^ 2 : ℝ) : ℂ) else 0) +
              (if i = m then ((tailL1 α B * ‖α m‖ : ℝ) : ℂ) else 0)) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (∑ i, if i ∈ A then ((‖α i‖ ^ 2 : ℝ) : ℂ) else 0) +
            (∑ i, if i = m then ((tailL1 α B * ‖α m‖ : ℝ) : ℂ) else 0) :=
            Finset.sum_add_distrib
      _ = ((∑ i ∈ A, ‖α i‖ ^ 2 : ℝ) : ℂ) + ((tailL1 α B * ‖α m‖ : ℝ) : ℂ) := by
            simp [Finset.sum_ite_mem, Complex.ofReal_sum]
      _ = ((1 - tailL2Sq α B + tailL1 α B * ‖α m‖ : ℝ) : ℂ) := by
            rw [← norm_sq_largeComponent, norm_sq_largeComponent_eq_one_sub α hdisj hunion hψ]
            push_cast
            rfl
  rw [normSampleState_eq_smul, ← Complex.coe_smul, inner_smul_left, hinner_unnorm]
  simp only [Complex.conj_ofReal, Complex.ofReal_mul]

/-- Sharp squared per-sample deviation bound: `‖|ψ̃_m⟩ - |ψ⟩‖² ≤ S² + ε²` unconditionally. -/
theorem norm_sq_normSampleState_sub_le (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) {m : ι} (hm : m ∈ B)
    (hαm : α m ≠ 0) :
    ‖normSampleState α A B m - stateOfAmps α‖ ^ 2 ≤ tailL1 α B ^ 2 + tailL2Sq α B := by
  set ψm := normSampleState α A B m
  set ψ := stateOfAmps α
  have hψm_norm : ‖ψm‖ = 1 := norm_normSampleState α hdisj hunion hψ hm hαm
  have hre : (inner ℂ ψm ψ).re =
      (normFactor α A B)⁻¹ * (1 - tailL2Sq α B + tailL1 α B * ‖α m‖) := by
    rw [inner_normSampleState_stateOfAmps α hdisj hunion hψ hm hαm, Complex.ofReal_re]
  have hnorm_sub_sq : ‖ψm - ψ‖ ^ 2 = 2 - 2 * (inner ℂ ψm ψ).re := by
    have h := norm_sub_sq (𝕜 := ℂ) ψm ψ
    rw [hψm_norm, hψ, one_pow] at h
    change ‖ψm - ψ‖ ^ 2 = 1 - 2 * (inner ℂ ψm ψ).re + 1 at h
    linarith
  have hΓ_ge : 1 ≤ normFactor α A B := one_le_normFactor α hdisj hunion hψ
  have hΓ_pos : 0 < normFactor α A B := lt_of_lt_of_le zero_lt_one hΓ_ge
  have hinv_le : (normFactor α A B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΓ_ge
  have hinv_nonneg : 0 ≤ (normFactor α A B)⁻¹ := inv_nonneg.mpr hΓ_pos.le
  have hbias := one_sub_inv_normFactor_le α hdisj hunion hψ
  have hS_term : 0 ≤ (normFactor α A B)⁻¹ * (tailL1 α B * ‖α m‖) := by
    have h1 := tailL1_nonneg α B
    have h2 := norm_nonneg (α m)
    positivity
  have hε_term : (normFactor α A B)⁻¹ * tailL2Sq α B ≤ tailL2Sq α B := by
    nlinarith [tailL2Sq_nonneg α B]
  rw [hnorm_sub_sq, hre]
  have halg : 2 - 2 * ((normFactor α A B)⁻¹ * (1 - tailL2Sq α B + tailL1 α B * ‖α m‖)) =
      2 * (1 - (normFactor α A B)⁻¹) + 2 * ((normFactor α A B)⁻¹ * tailL2Sq α B) -
        2 * ((normFactor α A B)⁻¹ * (tailL1 α B * ‖α m‖)) := by ring
  linarith

/-- Sharp per-sample deviation bound under `S ≤ c ε`:
`‖|ψ̃_m⟩ - |ψ⟩‖ ≤ √(c² + 1) ε` (which strengthens both `(c + 1) ε + O(ε²)` in Theorem 1 and
`(c + 2) ε + O(ε²)` in Appendix B). -/
theorem norm_normSampleState_sub_le (α : ι → ℂ) {A B : Finset ι} (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1) {m : ι} (hm : m ∈ B)
    (hαm : α m ≠ 0) {c : ℝ} (hc : tailL1 α B ≤ c * tailL2 α B) :
    ‖normSampleState α A B m - stateOfAmps α‖ ≤ Real.sqrt (c ^ 2 + 1) * tailL2 α B := by
  have hS_sq : tailL1 α B ^ 2 ≤ c ^ 2 * tailL2Sq α B := by
    have hsq := sq_le_sq' (by linarith [tailL1_nonneg α B]) hc
    rw [mul_pow, tailL2_sq] at hsq
    exact hsq
  have hsq : ‖normSampleState α A B m - stateOfAmps α‖ ^ 2 ≤ (c ^ 2 + 1) * tailL2Sq α B := by
    have h := norm_sq_normSampleState_sub_le α hdisj hunion hψ hm hαm
    linarith
  calc
    ‖normSampleState α A B m - stateOfAmps α‖
        = Real.sqrt (‖normSampleState α A B m - stateOfAmps α‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((c ^ 2 + 1) * tailL2Sq α B) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (c ^ 2 + 1) * tailL2 α B := by
          rw [Real.sqrt_mul (by positivity), tailL2_eq_sqrt]

/-- Helper inequality `√(c² + 1) ≤ c + 1` for `0 ≤ c`. -/
private theorem sqrt_sq_add_one_le_add_one {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c ^ 2 + 1) ≤ c + 1 := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ c + 1)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-! ### Theorem 1: Random Mixing Error Bound (L286–309 & Appendix B, L496–581) -/

/-- **Theorem 1 (Complex-amplitude generalization)**: for any unit state `|ψ⟩ = ∑_i α_i |i⟩` with
bipartition `A ⊔ B = univ`, nonempty `B` of nonzero amplitudes, and `ℓ¹`-smallness `S ≤ c ε`:
1. `a := max_{m ∈ B} ‖|ψ̃_m⟩ - |ψ⟩‖ ≤ √(c² + 1) ε ≤ (c + 1) ε ≤ (c + 2) ε`,
2. `b := ‖∑_{m ∈ B} p_m |ψ̃_m⟩ - |ψ⟩‖ ≤ (c² / 2) ε²`,
3. `‖ρ_approx - ρ‖₁ ≤ a² + 2b ≤ 2 c² ε²`. -/
theorem randomized_truncation_error_bound_complex (α : ι → ℂ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1)
    (hB : B.Nonempty) (hα : ∀ j ∈ B, α j ≠ 0) {c : ℝ} (hc : tailL1 α B ≤ c * tailL2 α B) :
    let a : ℝ := B.sup' hB fun m ↦ ‖normSampleState α A B m - stateOfAmps α‖
    let b : ℝ := ‖(∑ m ∈ B, sampleProb α B m • normSampleState α A B m) - stateOfAmps α‖
    a ≤ Real.sqrt (c ^ 2 + 1) * tailL2 α B ∧
      a ≤ (c + 1) * tailL2 α B ∧
      a ≤ (c + 2) * tailL2 α B ∧
      b ≤ c ^ 2 / 2 * tailL2Sq α B ∧
      (randomizedMixture α A B - pureState (stateOfAmps α)).traceNorm ≤ a ^ 2 + 2 * b ∧
      (randomizedMixture α A B - pureState (stateOfAmps α)).traceNorm ≤
        2 * c ^ 2 * tailL2Sq α B := by
  intro a b
  have hS_pos : 0 < tailL1 α B := tailL1_pos α hB hα
  have hε_nonneg : 0 ≤ tailL2 α B := tailL2_nonneg α B
  have hc_nonneg : 0 ≤ c := by
    by_contra hlt
    push Not at hlt
    have hmul : c * tailL2 α B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlt.le hε_nonneg
    linarith
  have ha_sqrt : a ≤ Real.sqrt (c ^ 2 + 1) * tailL2 α B :=
    Finset.sup'_le hB _ fun m hm ↦
      norm_normSampleState_sub_le α hdisj hunion hψ hm (hα m hm) hc
  have ha_c1 : a ≤ (c + 1) * tailL2 α B :=
    ha_sqrt.trans (mul_le_mul_of_nonneg_right (sqrt_sq_add_one_le_add_one hc_nonneg) hε_nonneg)
  have ha_c2 : a ≤ (c + 2) * tailL2 α B :=
    ha_c1.trans (mul_le_mul_of_nonneg_right (by linarith) hε_nonneg)
  have hb_le : b ≤ c ^ 2 / 2 * tailL2Sq α B :=
    mean_bias_le α hdisj hunion hψ hB hα hc
  have hmix : (randomizedMixture α A B - pureState (stateOfAmps α)).traceNorm ≤ a ^ 2 + 2 * b := by
    rw [randomizedMixture_eq_mixedDensityMatrix]
    exact state_mixing_traceNorm_le B (sampleProb α B) (stateOfAmps α) (normSampleState α A B) hψ
      (fun m _ ↦ sampleProb_nonneg α B m)
      (sum_sampleProb_eq_one α hS_pos)
      (fun m hm ↦ Finset.le_sup' (f := fun m ↦ ‖normSampleState α A B m - stateOfAmps α‖) hm)
      le_rfl
  have ha_sq : a ^ 2 ≤ tailL1 α B ^ 2 + tailL2Sq α B := by
    have ha_le_S : a ≤ Real.sqrt (tailL1 α B ^ 2 + tailL2Sq α B) := by
      refine Finset.sup'_le hB _ fun m hm ↦ ?_
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (norm_sq_normSampleState_sub_le α hdisj hunion hψ hm (hα m hm))
    have ha_nonneg : 0 ≤ a := by
      obtain ⟨m, hm⟩ := hB
      exact (norm_nonneg _).trans
        (Finset.le_sup' (f := fun m ↦ ‖normSampleState α A B m - stateOfAmps α‖) hm)
    calc
      a ^ 2 ≤ Real.sqrt (tailL1 α B ^ 2 + tailL2Sq α B) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg (tailL1 α B ^ 2 + tailL2Sq α B)]) ha_le_S
      _ = tailL1 α B ^ 2 + tailL2Sq α B :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (tailL2Sq_nonneg α B))
  have hb_exact : b ≤ (tailL1 α B ^ 2 - tailL2Sq α B) / 2 := by
    rw [show b = 1 - (normFactor α A B)⁻¹ from mean_bias_eq α hdisj hunion hψ hB hα]
    exact one_sub_inv_normFactor_le α hdisj hunion hψ
  have hS_sq : tailL1 α B ^ 2 ≤ c ^ 2 * tailL2Sq α B := by
    have hsq := sq_le_sq' (by linarith [tailL1_nonneg α B]) hc
    rw [mul_pow, tailL2_sq] at hsq
    exact hsq
  have hquad : (randomizedMixture α A B - pureState (stateOfAmps α)).traceNorm ≤
      2 * c ^ 2 * tailL2Sq α B := by
    linarith
  exact ⟨ha_sqrt, ha_c1, ha_c2, hb_le, hmix, hquad⟩

/-- **Theorem 1 (Real-amplitude statement)** (`thm: error_bound`, L286–309; Appendix B Theorem,
L496–532): for a unit quantum state `|ψ⟩ = ∑_i α_i |i⟩` with real amplitudes `α : ι → ℝ`,
bipartition `A ⊔ B = univ`, nonempty `B` of nonzero amplitudes, `ε = √(∑_{j ∈ B} α_j²)`, and
`S = ∑_{j ∈ B} |α_j| ≤ c ε`:
`a ≤ (c + 1) ε ≤ (c + 2) ε`, `b ≤ (c² / 2) ε²`, and
`‖ρ_approx - ρ‖₁ ≤ a² + 2b ≤ 2 c² ∑_{j ∈ B} α_j²`. -/
theorem randomized_truncation_error_bound (α : ι → ℝ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hψ : ‖stateOfAmps (fun i ↦ (α i : ℂ))‖ = 1) (hB : B.Nonempty)
    (hα : ∀ j ∈ B, α j ≠ 0) {c : ℝ}
    (hc : ∑ j ∈ B, |α j| ≤ c * Real.sqrt (∑ j ∈ B, α j ^ 2)) :
    let αC : ι → ℂ := fun i ↦ (α i : ℂ)
    let a : ℝ := B.sup' hB fun m ↦ ‖normSampleState αC A B m - stateOfAmps αC‖
    let b : ℝ := ‖(∑ m ∈ B, sampleProb αC B m • normSampleState αC A B m) - stateOfAmps αC‖
    a ≤ (c + 1) * Real.sqrt (∑ j ∈ B, α j ^ 2) ∧
      a ≤ (c + 2) * Real.sqrt (∑ j ∈ B, α j ^ 2) ∧
      b ≤ c ^ 2 / 2 * ∑ j ∈ B, α j ^ 2 ∧
      (randomizedMixture αC A B - pureState (stateOfAmps αC)).traceNorm ≤ a ^ 2 + 2 * b ∧
      (randomizedMixture αC A B - pureState (stateOfAmps αC)).traceNorm ≤
        2 * c ^ 2 * ∑ j ∈ B, α j ^ 2 := by
  intro αC a b
  have hαC : ∀ j ∈ B, αC j ≠ 0 := fun j hj ↦ Complex.ofReal_ne_zero.mpr (hα j hj)
  have hc' : tailL1 αC B ≤ c * tailL2 αC B := by
    rw [tailL1_ofReal, tailL2_eq_sqrt, tailL2Sq_ofReal]
    exact hc
  obtain ⟨_, ha1, ha2, hb, hmix, hquad⟩ :=
    randomized_truncation_error_bound_complex αC hdisj hunion hψ hB hαC hc'
  rw [tailL2_eq_sqrt, tailL2Sq_ofReal] at ha1 ha2
  rw [tailL2Sq_ofReal] at hb hquad
  exact ⟨ha1, ha2, hb, hmix, hquad⟩

/-- `n`-qubit specialization of Theorem 1 on `Fin (2 ^ n)`
(`main.tex`, Eq. (1) & Appendix B Definition, L483–493). -/
theorem randomized_truncation_error_bound_qubits (n : ℕ) (α : Fin (2 ^ n) → ℝ)
    {A B : Finset (Fin (2 ^ n))} (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hψ : ‖stateOfAmps (fun i ↦ (α i : ℂ))‖ = 1) (hB : B.Nonempty)
    (hα : ∀ j ∈ B, α j ≠ 0) {c : ℝ}
    (hc : ∑ j ∈ B, |α j| ≤ c * Real.sqrt (∑ j ∈ B, α j ^ 2)) :
    (randomizedMixture (fun i ↦ (α i : ℂ)) A B -
      pureState (stateOfAmps (fun i ↦ (α i : ℂ)))).traceNorm ≤
        2 * c ^ 2 * ∑ j ∈ B, α j ^ 2 :=
  (randomized_truncation_error_bound α hdisj hunion hψ hB hα hc).2.2.2.2

/-- Trace-distance formulation of Theorem 1 (using `Cslib.Quantum.traceDistance`, with factor
`1 / 2`). -/
theorem randomized_truncation_traceDistance_le (α : ι → ℂ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1)
    (hB : B.Nonempty) (hα : ∀ j ∈ B, α j ≠ 0) {c : ℝ} (hc : tailL1 α B ≤ c * tailL2 α B) :
    traceDistance (randomizedMixture α A B) (pureState (stateOfAmps α)) ≤
      c ^ 2 * tailL2Sq α B := by
  have h := (randomized_truncation_error_bound_complex α hdisj hunion hψ hB hα hc).2.2.2.2.2
  rw [traceDistance]
  linarith

/-! ### Observable measurement accuracy bound (L311–313) -/

/-- **Observable expectation error bound** (L311–313): for any observable `O`,
`‖Tr[(|ψ⟩⟨ψ| - ρ_approx) O]‖ ≤ 2 c² ‖O‖ ∑_{j ∈ B} ‖α_j‖²`. -/
theorem randomized_truncation_observable_error_le (α : ι → ℂ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ) (hψ : ‖stateOfAmps α‖ = 1)
    (hB : B.Nonempty) (hα : ∀ j ∈ B, α j ≠ 0) {c : ℝ} (hc : tailL1 α B ≤ c * tailL2 α B)
    (O : Matrix ι ι ℂ) :
    ‖((pureState (stateOfAmps α) - randomizedMixture α A B) * O).trace‖ ≤
      2 * c ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ * tailL2Sq α B := by
  have htr : (pureState (stateOfAmps α) - randomizedMixture α A B).traceNorm ≤
      2 * c ^ 2 * tailL2Sq α B := by
    have h := (randomized_truncation_error_bound_complex α hdisj hunion hψ hB hα hc).2.2.2.2.2
    rw [← neg_sub (randomizedMixture α A B) (pureState (stateOfAmps α)), Matrix.traceNorm_neg]
    exact h
  calc
    ‖((pureState (stateOfAmps α) - randomizedMixture α A B) * O).trace‖
        ≤ (pureState (stateOfAmps α) - randomizedMixture α A B).traceNorm *
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ :=
          norm_trace_mul_le_traceNorm_mul_opNorm _ O
    _ ≤ (2 * c ^ 2 * tailL2Sq α B) * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ :=
          mul_le_mul_of_nonneg_right htr (norm_nonneg _)
    _ = 2 * c ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ * tailL2Sq α B := by ring

/-- Real-amplitude version of the observable measurement accuracy bound (L312–313). -/
theorem randomized_truncation_observable_error_ofReal_le (α : ι → ℝ) {A B : Finset ι}
    (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hψ : ‖stateOfAmps (fun i ↦ (α i : ℂ))‖ = 1) (hB : B.Nonempty)
    (hα : ∀ j ∈ B, α j ≠ 0) {c : ℝ}
    (hc : ∑ j ∈ B, |α j| ≤ c * Real.sqrt (∑ j ∈ B, α j ^ 2)) (O : Matrix ι ι ℂ) :
    ‖((pureState (stateOfAmps (fun i ↦ (α i : ℂ))) -
        randomizedMixture (fun i ↦ (α i : ℂ)) A B) * O).trace‖ ≤
      2 * c ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) O‖ * ∑ j ∈ B, α j ^ 2 := by
  have hαC : ∀ j ∈ B, (α j : ℂ) ≠ 0 := fun j hj ↦ Complex.ofReal_ne_zero.mpr (hα j hj)
  have hc' : tailL1 (fun i ↦ (α i : ℂ)) B ≤ c * tailL2 (fun i ↦ (α i : ℂ)) B := by
    rw [tailL1_ofReal, tailL2_eq_sqrt, tailL2Sq_ofReal]
    exact hc
  have h := randomized_truncation_observable_error_le (fun i ↦ (α i : ℂ)) hdisj hunion hψ hB
    hαC hc' O
  rwa [tailL2Sq_ofReal] at h

end Papers.arxiv_2510_12247
