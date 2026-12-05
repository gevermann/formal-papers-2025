module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Kivva, Sina Akbari, Saber
   Salehkaleybar, Negar Kiyavash, "Causal Effect Identification in Heterogeneous Environments
   from Higher-Order Moments", arXiv:2506.11756 (v1), https://arxiv.org/abs/2506.11756. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11756.MomentIdentifiability

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Single-Noise Shift Identification (`εt` and `εu` Cases)

This module formalizes Sections 3.1 and 3.2 (and their Appendix A proofs) of Kivva, Akbari,
Salehkaleybar, and Kiyavash, *Causal Effect Identification in Heterogeneous Environments from
Higher-Order Moments* (`arXiv:2506.11756v1`), covering the cases where a single exogenous noise
distribution changes across two environments.

## Main declarations

- `Papers.arxiv_2506_11756.algCase1`: purely observational estimator for the case
  `nonInvariantFactors M₁ M₂ = {.epsT}` (Algorithm 1).
- `Papers.arxiv_2506_11756.exists_minimal_moment_diff_epsT`,
  `Papers.arxiv_2506_11756.moment_diff_T_epsT`,
  `Papers.arxiv_2506_11756.moment_diff_YT_epsT`,
  `Papers.arxiv_2506_11756.algCase1_eq_beta`, and
  `Papers.arxiv_2506_11756.thm_case1_identifiable`: moment-difference identities and
  identifiability of `β` when only `εt` shifts across environments (`th:case 1`).
- `Papers.arxiv_2506_11756.algCase2`: purely observational estimator for the case
  `nonInvariantFactors M₁ M₂ = {.epsU}` combining the moment ratio with `crossRatio` (`GetRatio`)
  and ordinary least squares when `α = 0` (Algorithm 2).
- `Papers.arxiv_2506_11756.exists_minimal_moment_diff_epsU`,
  `Papers.arxiv_2506_11756.moment_diff_T_epsU`,
  `Papers.arxiv_2506_11756.moment_diff_YT_epsU`,
  `Papers.arxiv_2506_11756.algCase2_r1_eq`,
  `Papers.arxiv_2506_11756.algCase2_r2_eq`,
  `Papers.arxiv_2506_11756.algCase2_eq_beta`, and
  `Papers.arxiv_2506_11756.thm_case2_identifiable`: moment-difference identities,
  cross-moment ratio extraction, and identifiability of `β` when only `εu` shifts (`th:case 2`).

## Source correspondence

- `uai2025.tex`: Section 3.1 (`th:case 1`, `alg:case 1`, Remark 1),
  Section 3.2 (`th:case 2`, `alg:case 2`), and Appendix A (`eq:Tk`, `eq:ytk-1`, `eq:Uk`,
  `eq:ytk-1_u`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_11756

open MeasureTheory ProbabilityTheory

universe u v

/-! ### Shared moment and binomial-expansion helpers -/

section Helpers

private lemma integral_pow_eq_of_identDistrib {Ω₁ : Type u} {Ω₂ : Type v}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hID : IdentDistrib X₁ X₂ P₁ P₂) (m : ℕ) :
    ∫ ω, X₁ ω ^ m ∂P₁ = ∫ ω, X₂ ω ^ m ∂P₂ := by
  rw [← integral_map hX₁.aemeasurable (continuous_pow m).aestronglyMeasurable, hID.map_eq,
    integral_map hX₂.aemeasurable (continuous_pow m).aestronglyMeasurable]

private lemma integral_const_mul_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (c : ℝ) (m : ℕ) :
    ∫ ω, (c * X ω) ^ m ∂P = c ^ m * ∫ ω, X ω ^ m ∂P := by
  simp_rw [mul_pow, integral_const_mul]

private lemma hasFiniteMoments_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hfin : HasFiniteMoments X P) (c : ℝ) :
    HasFiniteMoments (fun ω ↦ c * X ω) P := by
  rw [hasFiniteMoments_iff] at hfin ⊢
  intro n
  simp_rw [mul_pow]
  exact (hfin n).const_mul (c ^ n)

private lemma integrable_T_pow (M : ConfLinearSCM.{u}) (m : ℕ) :
    Integrable (fun ω ↦ M.T ω ^ m) M.P := by
  have hT : (fun ω ↦ M.T ω ^ m) =
      fun ω ↦ (M.α * M.εu ω + 1 * M.εt ω + 0 * M.εy ω) ^ m := by
    ext ω; simp [ConfLinearSCM.T_apply]
  rw [hT]
  exact M.integrable_pow_linear3 M.α 1 0 m

private lemma memLp_T_pow (M : ConfLinearSCM.{u}) (m : ℕ) :
    MemLp (fun ω ↦ M.T ω ^ m) 2 M.P := by
  refine (memLp_two_iff_integrable_sq (M.measurable_T.pow_const m).aestronglyMeasurable).mpr ?_
  have hsq : (fun ω ↦ (M.T ω ^ m) ^ 2) = fun ω ↦ M.T ω ^ (m * 2) := by
    ext ω; rw [← pow_mul]
  rw [hsq]
  exact integrable_T_pow M (m * 2)

private lemma integral_mul_const_mul_add_pow_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B : Ω → ℝ} (hAm : Measurable A) (hBm : Measurable B)
    (hind : A ⟂ᵢ[P] B) (hAfin : HasFiniteMoments A P) (hBfin : HasFiniteMoments B P)
    (c : ℝ) (m : ℕ) :
    ∫ ω, A ω * (c * A ω + B ω) ^ m ∂P =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * c ^ j * (∫ ω, A ω ^ (j + 1) ∂P) * (∫ ω, B ω ^ (m - j) ∂P) := by
  rw [hasFiniteMoments_iff] at hAfin hBfin
  have heq : (fun ω ↦ A ω * (c * A ω + B ω) ^ m) =
      fun ω ↦ ∑ j ∈ Finset.range (m + 1),
        ((m.choose j : ℝ) * c ^ j) * (A ω ^ (j + 1) * B ω ^ (m - j)) := by
    ext ω
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, pow_succ]
    ring
  have hint : ∀ j ∈ Finset.range (m + 1),
      Integrable (fun ω ↦ ((m.choose j : ℝ) * c ^ j) *
        (A ω ^ (j + 1) * B ω ^ (m - j))) P := fun j _ ↦ by
    have hAmj : MemLp (fun ω ↦ A ω ^ (j + 1)) 2 P :=
      (memLp_two_iff_integrable_sq (hAm.pow_const (j + 1)).aestronglyMeasurable).mpr
        (by simpa [pow_mul] using hAfin ((j + 1) * 2))
    have hBmj : MemLp (fun ω ↦ B ω ^ (m - j)) 2 P :=
      (memLp_two_iff_integrable_sq (hBm.pow_const (m - j)).aestronglyMeasurable).mpr
        (by simpa [pow_mul] using hBfin ((m - j) * 2))
    exact (hAmj.integrable_mul hBmj).const_mul _
  rw [heq, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul]
  have hind_p : (fun ω ↦ A ω ^ (j + 1)) ⟂ᵢ[P] (fun ω ↦ B ω ^ (m - j)) :=
    hind.comp (measurable_id.pow_const (j + 1)) (measurable_id.pow_const (m - j))
  rw [hind_p.integral_fun_mul_eq_mul_integral (hAm.pow_const (j + 1)).aestronglyMeasurable
    (hBm.pow_const (m - j)).aestronglyMeasurable]
  ring

private lemma integral_T_pow_eq_sum (M : ConfLinearSCM.{u}) (m : ℕ) :
    ∫ ω, M.T ω ^ m ∂M.P =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * M.α ^ j * (∫ ω, M.εu ω ^ j ∂M.P) *
          (∫ ω, M.εt ω ^ (m - j) ∂M.P) := by
  have hT : (fun ω ↦ M.T ω ^ m) = fun ω ↦ (M.α * M.εu ω + M.εt ω) ^ m := by
    ext ω; simp [ConfLinearSCM.T_apply]
  have hmA : Measurable (fun ω ↦ M.α * M.εu ω) := measurable_const.mul M.meas_εu
  have hind : (fun ω ↦ M.α * M.εu ω) ⟂ᵢ[M.P] M.εt :=
    M.indep_εu_εt.comp (measurable_const.mul measurable_id) measurable_id
  rw [hT, integral_add_pow_of_indepFun hmA M.meas_εt hind
    (hasFiniteMoments_const_mul M.finiteMoments_εu M.α) M.finiteMoments_εt m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul_pow]
  ring

private lemma integral_Y_mul_T_pow (M : ConfLinearSCM.{u}) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, M.Y ω * M.T ω ^ (k - 1) ∂M.P =
      M.β * (∫ ω, M.T ω ^ k ∂M.P) + M.γ * (∫ ω, M.εu ω * M.T ω ^ (k - 1) ∂M.P) := by
  have hsplit : (fun ω ↦ M.Y ω * M.T ω ^ (k - 1)) =
      fun ω ↦ (M.β * M.T ω ^ k + M.γ * (M.εu ω * M.T ω ^ (k - 1))) +
        M.εy ω * M.T ω ^ (k - 1) := by
    ext ω
    rw [ConfLinearSCM.Y_apply]
    have hpow : M.T ω * M.T ω ^ (k - 1) = M.T ω ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc (M.β * M.T ω + M.γ * M.εu ω + M.εy ω) * M.T ω ^ (k - 1)
        = M.β * (M.T ω * M.T ω ^ (k - 1)) + M.γ * (M.εu ω * M.T ω ^ (k - 1)) +
            M.εy ω * M.T ω ^ (k - 1) := by ring
      _ = M.β * M.T ω ^ k + M.γ * (M.εu ω * M.T ω ^ (k - 1)) +
            M.εy ω * M.T ω ^ (k - 1) := by rw [hpow]
  have hTkm1 := memLp_T_pow M (k - 1)
  have hint1 : Integrable (fun ω ↦ M.β * M.T ω ^ k) M.P :=
    (integrable_T_pow M k).const_mul M.β
  have hint2 : Integrable (fun ω ↦ M.γ * (M.εu ω * M.T ω ^ (k - 1))) M.P :=
    (M.memLp_εu.integrable_mul hTkm1).const_mul M.γ
  have hint3 : Integrable (fun ω ↦ M.εy ω * M.T ω ^ (k - 1)) M.P :=
    M.memLp_εy.integrable_mul hTkm1
  have hind_y : M.εy ⟂ᵢ[M.P] M.T := by
    have h := M.indep_εy_linear_εu_εt M.α 1
    convert h using 1
    ext ω; simp [ConfLinearSCM.T_apply]
  have hy_zero : ∫ ω, M.εy ω * M.T ω ^ (k - 1) ∂M.P = 0 := by
    have hind_p : M.εy ⟂ᵢ[M.P] (fun ω ↦ M.T ω ^ (k - 1)) :=
      hind_y.comp measurable_id (measurable_id.pow_const (k - 1))
    rw [hind_p.integral_fun_mul_eq_mul_integral M.meas_εy.aestronglyMeasurable
        (M.measurable_T.pow_const (k - 1)).aestronglyMeasurable,
      M.mean_εy, zero_mul]
  rw [hsplit,
    integral_add (f := fun ω ↦ M.β * M.T ω ^ k + M.γ * (M.εu ω * M.T ω ^ (k - 1)))
      (g := fun ω ↦ M.εy ω * M.T ω ^ (k - 1)) (hint1.add hint2) hint3,
    integral_add (f := fun ω ↦ M.β * M.T ω ^ k)
      (g := fun ω ↦ M.γ * (M.εu ω * M.T ω ^ (k - 1))) hint1 hint2,
    integral_const_mul, integral_const_mul, hy_zero, add_zero]

private lemma integral_Y_mul_T_pow_eq_obsDist (M : ConfLinearSCM.{u}) (m : ℕ) :
    ∫ p : ℝ × ℝ, p.2 * p.1 ^ m ∂M.obsDist = ∫ ω, M.Y ω * M.T ω ^ m ∂M.P :=
  M.integral_obsDist_eq
    ((measurable_snd.mul (measurable_fst.pow_const m)).aestronglyMeasurable)

end Helpers

/-! ### Case 1: Only `εt` changes across environments (`Section 3.1`) -/

section CaseEpsT

/-- Purely observational estimator for two environments whose only non-invariant factor is the
treatment noise `εt` (`Algorithm 1`, Section 3.1): finds the smallest order `k` where the moments
of `p.1` differ and returns `(E₁[p.2 * p.1^(k-1)] - E₂[p.2 * p.1^(k-1)]) / (E₁[p.1^k] - E₂[p.1^k])`,
or `0` if all moments agree. -/
noncomputable def algCase1 (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁ ≠ ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂ then
    let k := Nat.find h
    ((∫ p : ℝ × ℝ, p.2 * p.1 ^ (k - 1) ∂μ₁) - (∫ p : ℝ × ℝ, p.2 * p.1 ^ (k - 1) ∂μ₂)) /
      ((∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁) - (∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂))
  else 0

/-- Evaluates `algCase1` at any minimal moment-difference order `k`. -/
theorem algCase1_eq_of_minimal {μ₁ μ₂ : Measure (ℝ × ℝ)} {k : ℕ}
    (hk_ne : ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁ ≠ ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂)
    (hk_min : ∀ j : ℕ, j < k → ∫ p : ℝ × ℝ, p.1 ^ j ∂μ₁ = ∫ p : ℝ × ℝ, p.1 ^ j ∂μ₂) :
    algCase1 μ₁ μ₂ =
      ((∫ p : ℝ × ℝ, p.2 * p.1 ^ (k - 1) ∂μ₁) - (∫ p : ℝ × ℝ, p.2 * p.1 ^ (k - 1) ∂μ₂)) /
        ((∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁) - (∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂)) := by
  classical
  rw [algCase1]
  split_ifs with hex
  · have hfind : Nat.find hex = k :=
      le_antisymm (le_of_not_gt fun hlt ↦ Nat.find_min hex hlt hk_ne)
        (le_of_not_gt fun hlt ↦ Nat.find_spec hex (hk_min _ hlt))
    rw [hfind]
  · exact absurd ⟨k, hk_ne⟩ hex

/-- Evaluates `algCase1` when all first-coordinate moments agree. -/
theorem algCase1_eq_zero_of_forall_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (h : ∀ k : ℕ, ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁ = ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂) :
    algCase1 μ₁ μ₂ = 0 := by
  rw [algCase1]
  split_ifs with hex
  · obtain ⟨k, hk⟩ := hex
    exact absurd (h k) hk
  · rfl

/-- When `nonInvariantFactors M₁ M₂ = {.epsT}`, there exists a minimal order `k ≥ 2` at which the
moments of `εt` differ between environments (Section 3.1, Remark 1). -/
theorem exists_minimal_moment_diff_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∀ j : ℕ, j < k → ∫ ω, M₁.εt ω ^ j ∂M₁.P = ∫ ω, M₂.εt ω ^ j ∂M₂.P) ∧
      ∫ ω, M₁.εt ω ^ k ∂M₁.P ≠ ∫ ω, M₂.εt ω ^ k ∂M₂.P := by
  have h := (nonInvariantFactors_eq_singleton_epsT_iff M₁ M₂).mp hF
  exact exists_two_le_moment_ne_of_not_identDistrib M₁.meas_εt M₂.meas_εt
    M₁.zero_mem_interior_integrableExpSet_εt M₂.zero_mem_interior_integrableExpSet_εt
    M₁.mean_εt M₂.mean_εt h.2.2.2.1

private lemma moment_diff_T_epsT_aux (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hα : M₁.α = M₂.α) (hU : IdentDistrib M₁.εu M₂.εu M₁.P M₂.P) (m : ℕ)
    (hm : ∀ j : ℕ, j < m → ∫ ω, M₁.εt ω ^ j ∂M₁.P = ∫ ω, M₂.εt ω ^ j ∂M₂.P) :
    (∫ ω, M₁.T ω ^ m ∂M₁.P) - (∫ ω, M₂.T ω ^ m ∂M₂.P) =
      (∫ ω, M₁.εt ω ^ m ∂M₁.P) - (∫ ω, M₂.εt ω ^ m ∂M₂.P) := by
  rw [integral_T_pow_eq_sum M₁ m, integral_T_pow_eq_sum M₂ m, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    rw [Finset.mem_range] at hj
    have hjm : m - j < m := by omega
    have hU_j : ∫ ω, M₁.εu ω ^ j ∂M₁.P = ∫ ω, M₂.εu ω ^ j ∂M₂.P :=
      integral_pow_eq_of_identDistrib M₁.meas_εu M₂.meas_εu hU j
    rw [hα, hU_j, hm (m - j) hjm, sub_self]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0

/-- When `nonInvariantFactors M₁ M₂ = {.epsT}` and all moments of `εt` below order `k` match, the
difference `E[T₁^k] - E[T₂^k]` equals `E[εt₁^k] - E[εt₂^k]` and all moments of `T` below `k`
coincide across environments (`eq:Tk`), without assuming `α ≠ 0`. -/
theorem moment_diff_T_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) (k : ℕ)
    (hk_min : ∀ j : ℕ, j < k → ∫ ω, M₁.εt ω ^ j ∂M₁.P = ∫ ω, M₂.εt ω ^ j ∂M₂.P) :
    ((∫ ω, M₁.T ω ^ k ∂M₁.P) - (∫ ω, M₂.T ω ^ k ∂M₂.P) =
        (∫ ω, M₁.εt ω ^ k ∂M₁.P) - (∫ ω, M₂.εt ω ^ k ∂M₂.P)) ∧
      (∀ j : ℕ, j < k → ∫ ω, M₁.T ω ^ j ∂M₁.P = ∫ ω, M₂.T ω ^ j ∂M₂.P) := by
  have h := (nonInvariantFactors_eq_singleton_epsT_iff M₁ M₂).mp hF
  refine ⟨moment_diff_T_epsT_aux M₁ M₂ h.1 h.2.2.1 k hk_min, fun j hj ↦ ?_⟩
  have hsub := moment_diff_T_epsT_aux M₁ M₂ h.1 h.2.2.1 j (fun i hi ↦ hk_min i (hi.trans hj))
  rw [hk_min j hj, sub_self] at hsub
  exact sub_eq_zero.mp hsub

/-- When `nonInvariantFactors M₁ M₂ = {.epsT}`, `M₁.β = M₂.β`, `1 ≤ k`, and moments of `εt` below
order `k` match, `E[Y₁ * T₁^(k-1)] - E[Y₂ * T₂^(k-1)] = β * (E[εt₁^k] - E[εt₂^k])` (`eq:ytk-1`),
valid for all `α` including `α = 0`. -/
theorem moment_diff_YT_epsT (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) (hβ : M₁.β = M₂.β) {k : ℕ} (hk : 1 ≤ k)
    (hk_min : ∀ j : ℕ, j < k → ∫ ω, M₁.εt ω ^ j ∂M₁.P = ∫ ω, M₂.εt ω ^ j ∂M₂.P) :
    (∫ ω, M₁.Y ω * M₁.T ω ^ (k - 1) ∂M₁.P) - (∫ ω, M₂.Y ω * M₂.T ω ^ (k - 1) ∂M₂.P) =
      M₁.β * ((∫ ω, M₁.εt ω ^ k ∂M₁.P) - (∫ ω, M₂.εt ω ^ k ∂M₂.P)) := by
  have h := (nonInvariantFactors_eq_singleton_epsT_iff M₁ M₂).mp hF
  have hα : M₁.α = M₂.α := h.1
  have hγ : M₁.γ = M₂.γ := h.2.1
  have hU : IdentDistrib M₁.εu M₂.εu M₁.P M₂.P := h.2.2.1
  have hu1 : ∫ ω, M₁.εu ω * M₁.T ω ^ (k - 1) ∂M₁.P =
      ∫ ω, M₂.εu ω * M₂.T ω ^ (k - 1) ∂M₂.P := by
    have hT₁ : M₁.T = fun ω ↦ M₁.α * M₁.εu ω + M₁.εt ω := ConfLinearSCM.T_def M₁
    have hT₂ : M₂.T = fun ω ↦ M₂.α * M₂.εu ω + M₂.εt ω := ConfLinearSCM.T_def M₂
    rw [hT₁, hT₂,
      integral_mul_const_mul_add_pow_of_indepFun M₁.meas_εu M₁.meas_εt M₁.indep_εu_εt
        M₁.finiteMoments_εu M₁.finiteMoments_εt M₁.α (k - 1),
      integral_mul_const_mul_add_pow_of_indepFun M₂.meas_εu M₂.meas_εt M₂.indep_εu_εt
        M₂.finiteMoments_εu M₂.finiteMoments_εt M₂.α (k - 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub : k - 1 - j < k := by omega
    have hU_j : ∫ ω, M₁.εu ω ^ (j + 1) ∂M₁.P = ∫ ω, M₂.εu ω ^ (j + 1) ∂M₂.P :=
      integral_pow_eq_of_identDistrib M₁.meas_εu M₂.meas_εu hU (j + 1)
    rw [hα, hU_j, hk_min (k - 1 - j) hsub]
  rw [integral_Y_mul_T_pow M₁ hk, integral_Y_mul_T_pow M₂ hk, ← hβ, ← hγ, ← hu1]
  have hTdiff := (moment_diff_T_epsT M₁ M₂ hF k hk_min).1
  linear_combination M₁.β * hTdiff

/-- Correctness of `algCase1`: when `nonInvariantFactors M₁ M₂ = {.epsT}` and `M₁.β = M₂.β`,
`algCase1 M₁.obsDist M₂.obsDist = M₁.β` unconditionally (no `α ≠ 0` or `γ ≠ 0` needed). -/
theorem algCase1_eq_beta (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) (hβ : M₁.β = M₂.β) :
    algCase1 M₁.obsDist M₂.obsDist = M₁.β := by
  obtain ⟨k, hk2, hk_min, hk_ne⟩ := exists_minimal_moment_diff_epsT M₁ M₂ hF
  have hT := moment_diff_T_epsT M₁ M₂ hF k hk_min
  have hk_obs_ne :
      ∫ p : ℝ × ℝ, p.1 ^ k ∂M₁.obsDist ≠ ∫ p : ℝ × ℝ, p.1 ^ k ∂M₂.obsDist := by
    rw [M₁.moment_T_eq_obsDist k, M₂.moment_T_eq_obsDist k]
    exact sub_ne_zero.mp (hT.1.symm ▸ sub_ne_zero.mpr hk_ne)
  have hk_obs_min : ∀ j : ℕ, j < k →
      ∫ p : ℝ × ℝ, p.1 ^ j ∂M₁.obsDist = ∫ p : ℝ × ℝ, p.1 ^ j ∂M₂.obsDist := fun j hj ↦ by
    rw [M₁.moment_T_eq_obsDist j, M₂.moment_T_eq_obsDist j]
    exact hT.2 j hj
  rw [algCase1_eq_of_minimal hk_obs_ne hk_obs_min,
    integral_Y_mul_T_pow_eq_obsDist M₁ (k - 1), integral_Y_mul_T_pow_eq_obsDist M₂ (k - 1),
    M₁.moment_T_eq_obsDist k, M₂.moment_T_eq_obsDist k,
    moment_diff_YT_epsT M₁ M₂ hF hβ (by omega) hk_min, hT.1]
  exact mul_div_cancel_right₀ M₁.β (sub_ne_zero.mpr hk_ne)

section Case1Identifiability

universe w₁ w₂

/-- Under `nonInvariantFactors M₁ M₂ = {.epsT}` and invariant `β`, the treatment effect `β` is
uniquely identifiable from `(M₁.obsDist, M₂.obsDist)` (`th:case 1`, Section 3.1). -/
theorem thm_case1_identifiable (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsT}) (hβ : M₁.β = M₂.β) :
    IdentifiableInClass (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
      nonInvariantFactors A B = {.epsT}) M₁ M₂ := by
  rw [identifiableInClass_iff]
  intro M₁' M₂' hF' hβ' hobs₁ hobs₂
  calc
    M₁'.β = algCase1 M₁'.obsDist M₂'.obsDist := (algCase1_eq_beta M₁' M₂' hF' hβ').symm
    _ = algCase1 M₁.obsDist M₂.obsDist := by rw [hobs₁, hobs₂]
    _ = M₁.β := algCase1_eq_beta M₁ M₂ hF hβ

end Case1Identifiability

end CaseEpsT

/-! ### Case 2: Only `εu` changes across environments (`Section 3.2`) -/

section CaseEpsU

/-- Purely observational estimator for two environments whose only non-invariant factor is the
confounder noise `εu` (`Algorithm 2`, Section 3.2): when the treatment distributions differ in some
moment, sets `r₁ := algCase1 μ₁ μ₂`, extracts `r₂ := crossRatio (μ₁.map fun p ↦ (r₁ * p.1 - p.2,
p.1))`, and returns `r₁ - r₂`; otherwise (`α = 0`) returns the OLS ratio
`E₁[p.1 * p.2] / E₁[p.1^2]`. -/
noncomputable def algCase2 (μ₁ μ₂ : Measure (ℝ × ℝ)) : ℝ := by
  classical
  exact if ∃ k : ℕ, ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁ ≠ ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂ then
    let r₁ := algCase1 μ₁ μ₂
    let r₂ := crossRatio (μ₁.map fun p : ℝ × ℝ ↦ (r₁ * p.1 - p.2, p.1))
    r₁ - r₂
  else
    (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ₁) / (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ₁)

/-- Evaluates `algCase2` when some moment of `p.1` differs between `μ₁` and `μ₂`. -/
theorem algCase2_eq_of_exists {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (h : ∃ k : ℕ, ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁ ≠ ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂) :
    algCase2 μ₁ μ₂ =
      algCase1 μ₁ μ₂ -
        crossRatio (μ₁.map fun p : ℝ × ℝ ↦ (algCase1 μ₁ μ₂ * p.1 - p.2, p.1)) := by
  rw [algCase2]
  split_ifs
  rfl

/-- Evaluates `algCase2` in the OLS branch when all moments of `p.1` agree. -/
theorem algCase2_eq_of_forall_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    (h : ∀ k : ℕ, ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₁ = ∫ p : ℝ × ℝ, p.1 ^ k ∂μ₂) :
    algCase2 μ₁ μ₂ = (∫ p : ℝ × ℝ, p.1 * p.2 ∂μ₁) / (∫ p : ℝ × ℝ, p.1 ^ 2 ∂μ₁) := by
  rw [algCase2]
  split_ifs with hex
  · obtain ⟨k, hk⟩ := hex
    exact absurd (h k) hk
  · rfl

/-- When `nonInvariantFactors M₁ M₂ = {.epsU}`, there exists a minimal order `k ≥ 2` at which the
moments of `εu` differ between environments (Section 3.2). -/
theorem exists_minimal_moment_diff_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∀ j : ℕ, j < k → ∫ ω, M₁.εu ω ^ j ∂M₁.P = ∫ ω, M₂.εu ω ^ j ∂M₂.P) ∧
      ∫ ω, M₁.εu ω ^ k ∂M₁.P ≠ ∫ ω, M₂.εu ω ^ k ∂M₂.P := by
  have h := (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mp hF
  exact exists_two_le_moment_ne_of_not_identDistrib M₁.meas_εu M₂.meas_εu
    M₁.zero_mem_interior_integrableExpSet_εu M₂.zero_mem_interior_integrableExpSet_εu
    M₁.mean_εu M₂.mean_εu h.2.2.1

private lemma moment_diff_T_epsU_aux (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hα : M₁.α = M₂.α) (hT : IdentDistrib M₁.εt M₂.εt M₁.P M₂.P) (m : ℕ)
    (hm : ∀ j : ℕ, j < m → ∫ ω, M₁.εu ω ^ j ∂M₁.P = ∫ ω, M₂.εu ω ^ j ∂M₂.P) :
    (∫ ω, M₁.T ω ^ m ∂M₁.P) - (∫ ω, M₂.T ω ^ m ∂M₂.P) =
      M₁.α ^ m * ((∫ ω, M₁.εu ω ^ m ∂M₁.P) - (∫ ω, M₂.εu ω ^ m ∂M₂.P)) := by
  rw [integral_T_pow_eq_sum M₁ m, integral_T_pow_eq_sum M₂ m, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single m]
  · simp [hα]
    ring
  · intro j hj hjm
    rw [Finset.mem_range] at hj
    have hlt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
    have hT_j : ∫ ω, M₁.εt ω ^ (m - j) ∂M₁.P = ∫ ω, M₂.εt ω ^ (m - j) ∂M₂.P :=
      integral_pow_eq_of_identDistrib M₁.meas_εt M₂.meas_εt hT (m - j)
    rw [hα, hm j hlt, hT_j, sub_self]
  · intro hm_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_mem

/-- When `nonInvariantFactors M₁ M₂ = {.epsU}` and moments of `εu` below order `k` agree,
`E[T₁^k] - E[T₂^k] = α^k * (E[εu₁^k] - E[εu₂^k])` and all moments of `T` below order `k` coincide
across environments (`eq:Uk`). -/
theorem moment_diff_T_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (k : ℕ)
    (hk_min : ∀ j : ℕ, j < k → ∫ ω, M₁.εu ω ^ j ∂M₁.P = ∫ ω, M₂.εu ω ^ j ∂M₂.P) :
    ((∫ ω, M₁.T ω ^ k ∂M₁.P) - (∫ ω, M₂.T ω ^ k ∂M₂.P) =
        M₁.α ^ k * ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P))) ∧
      (∀ j : ℕ, j < k → ∫ ω, M₁.T ω ^ j ∂M₁.P = ∫ ω, M₂.T ω ^ j ∂M₂.P) := by
  have h := (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mp hF
  refine ⟨moment_diff_T_epsU_aux M₁ M₂ h.1 h.2.2.2.1 k hk_min, fun j hj ↦ ?_⟩
  have hsub := moment_diff_T_epsU_aux M₁ M₂ h.1 h.2.2.2.1 j (fun i hi ↦ hk_min i (hi.trans hj))
  rw [hk_min j hj, sub_self, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- When `nonInvariantFactors M₁ M₂ = {.epsU}`, `M₁.β = M₂.β`, `1 ≤ k`, and moments of `εu` below
order `k` match, `E[Y₁ * T₁^(k-1)] - E[Y₂ * T₂^(k-1)] = (α * β + γ) * α^(k-1) *
(E[εu₁^k] - E[εu₂^k])` (`eq:ytk-1_u`), valid for all `α` including `α = 0`. -/
theorem moment_diff_YT_epsU (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β) {k : ℕ} (hk : 1 ≤ k)
    (hk_min : ∀ j : ℕ, j < k → ∫ ω, M₁.εu ω ^ j ∂M₁.P = ∫ ω, M₂.εu ω ^ j ∂M₂.P) :
    (∫ ω, M₁.Y ω * M₁.T ω ^ (k - 1) ∂M₁.P) - (∫ ω, M₂.Y ω * M₂.T ω ^ (k - 1) ∂M₂.P) =
      (M₁.α * M₁.β + M₁.γ) * M₁.α ^ (k - 1) *
        ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P)) := by
  have h := (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mp hF
  have hα : M₁.α = M₂.α := h.1
  have hγ : M₁.γ = M₂.γ := h.2.1
  have hT : IdentDistrib M₁.εt M₂.εt M₁.P M₂.P := h.2.2.2.1
  have hu_diff : (∫ ω, M₁.εu ω * M₁.T ω ^ (k - 1) ∂M₁.P) -
      (∫ ω, M₂.εu ω * M₂.T ω ^ (k - 1) ∂M₂.P) =
      M₁.α ^ (k - 1) * ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P)) := by
    have hT₁ : M₁.T = fun ω ↦ M₁.α * M₁.εu ω + M₁.εt ω := ConfLinearSCM.T_def M₁
    have hT₂ : M₂.T = fun ω ↦ M₂.α * M₂.εu ω + M₂.εt ω := ConfLinearSCM.T_def M₂
    rw [hT₁, hT₂,
      integral_mul_const_mul_add_pow_of_indepFun M₁.meas_εu M₁.meas_εt M₁.indep_εu_εt
        M₁.finiteMoments_εu M₁.finiteMoments_εt M₁.α (k - 1),
      integral_mul_const_mul_add_pow_of_indepFun M₂.meas_εu M₂.meas_εt M₂.indep_εu_εt
        M₂.finiteMoments_εu M₂.finiteMoments_εt M₂.α (k - 1),
      Nat.sub_add_cancel hk, ← Finset.sum_sub_distrib, Finset.sum_eq_single (k - 1)]
    · have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
      simp [hα, hk1]
      ring
    · intro j hj hjk
      rw [Finset.mem_range] at hj
      have hj1 : j + 1 < k := by omega
      have hT_j : ∫ ω, M₁.εt ω ^ (k - 1 - j) ∂M₁.P = ∫ ω, M₂.εt ω ^ (k - 1 - j) ∂M₂.P :=
        integral_pow_eq_of_identDistrib M₁.meas_εt M₂.meas_εt hT (k - 1 - j)
      rw [hα, hk_min (j + 1) hj1, hT_j, sub_self]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega : k - 1 < k)) hmem
  have hTdiff := (moment_diff_T_epsU M₁ M₂ hF k hk_min).1
  have hpow : M₁.α ^ k = M₁.α * M₁.α ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [integral_Y_mul_T_pow M₁ hk, integral_Y_mul_T_pow M₂ hk, ← hβ, ← hγ]
  calc M₁.β * (∫ ω, M₁.T ω ^ k ∂M₁.P) + M₁.γ * (∫ ω, M₁.εu ω * M₁.T ω ^ (k - 1) ∂M₁.P) -
        (M₁.β * (∫ ω, M₂.T ω ^ k ∂M₂.P) + M₁.γ * (∫ ω, M₂.εu ω * M₂.T ω ^ (k - 1) ∂M₂.P))
      = M₁.β * ((∫ ω, M₁.T ω ^ k ∂M₁.P) - (∫ ω, M₂.T ω ^ k ∂M₂.P)) +
          M₁.γ * ((∫ ω, M₁.εu ω * M₁.T ω ^ (k - 1) ∂M₁.P) -
            (∫ ω, M₂.εu ω * M₂.T ω ^ (k - 1) ∂M₂.P)) := by ring
    _ = M₁.β * (M₁.α ^ k * ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P))) +
          M₁.γ * (M₁.α ^ (k - 1) *
            ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P))) := by rw [hTdiff, hu_diff]
    _ = (M₁.α * M₁.β + M₁.γ) * M₁.α ^ (k - 1) *
          ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P)) := by rw [hpow]; ring

/-- When `nonInvariantFactors M₁ M₂ = {.epsU}`, `M₁.β = M₂.β`, and `M₁.α ≠ 0`, the first-step
moment ratio `algCase1 M₁.obsDist M₂.obsDist` recovers `β + γ / α` (Section 3.2). -/
theorem algCase2_r1_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β) (hα : M₁.α ≠ 0) :
    algCase1 M₁.obsDist M₂.obsDist = M₁.β + M₁.γ / M₁.α := by
  obtain ⟨k, hk2, hk_min, hk_ne⟩ := exists_minimal_moment_diff_epsU M₁ M₂ hF
  have hT := moment_diff_T_epsU M₁ M₂ hF k hk_min
  have hden : M₁.α ^ k * ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero k hα) (sub_ne_zero.mpr hk_ne)
  have hk_obs_ne :
      ∫ p : ℝ × ℝ, p.1 ^ k ∂M₁.obsDist ≠ ∫ p : ℝ × ℝ, p.1 ^ k ∂M₂.obsDist := by
    rw [M₁.moment_T_eq_obsDist k, M₂.moment_T_eq_obsDist k]
    exact sub_ne_zero.mp (hT.1.symm ▸ hden)
  have hk_obs_min : ∀ j : ℕ, j < k →
      ∫ p : ℝ × ℝ, p.1 ^ j ∂M₁.obsDist = ∫ p : ℝ × ℝ, p.1 ^ j ∂M₂.obsDist := fun j hj ↦ by
    rw [M₁.moment_T_eq_obsDist j, M₂.moment_T_eq_obsDist j]
    exact hT.2 j hj
  rw [algCase1_eq_of_minimal hk_obs_ne hk_obs_min,
    integral_Y_mul_T_pow_eq_obsDist M₁ (k - 1), integral_Y_mul_T_pow_eq_obsDist M₂ (k - 1),
    M₁.moment_T_eq_obsDist k, M₂.moment_T_eq_obsDist k,
    moment_diff_YT_epsU M₁ M₂ hF hβ (by omega) hk_min, hT.1]
  have hpow : M₁.α ^ k = M₁.α * M₁.α ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hαkm1 : M₁.α ^ (k - 1) ≠ 0 := pow_ne_zero _ hα
  have hd : (∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P) ≠ 0 := sub_ne_zero.mpr hk_ne
  rw [hpow]
  field_simp [hα, hαkm1, hd]

/-- When `nonInvariantFactors M₁ M₂ = {.epsU}`, `M₁.β = M₂.β`, `HasNonGaussianMoment M₁.εt M₁.P`,
and `M₁.α ≠ 0`, applying `crossRatio` (`GetRatio`) to `(r₁ * T₁ - Y₁, T₁)` recovers `γ / α`
(Section 3.2). -/
theorem algCase2_r2_eq (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) (hα : M₁.α ≠ 0) :
    crossRatio (M₁.obsDist.map fun p : ℝ × ℝ ↦
      (algCase1 M₁.obsDist M₂.obsDist * p.1 - p.2, p.1)) = M₁.γ / M₁.α := by
  rw [algCase2_r1_eq M₁ M₂ hF hβ hα]
  let r₁ : ℝ := M₁.β + M₁.γ / M₁.α
  have hfun : (fun p : ℝ × ℝ ↦ (r₁ * p.1 - p.2, p.1)) =
      fun p : ℝ × ℝ ↦ (r₁ * p.1 + (-1) * p.2, 1 * p.1 + 0 * p.2) := by
    ext p <;> simp [sub_eq_add_neg]
  change crossRatio (M₁.obsDist.map fun p : ℝ × ℝ ↦ (r₁ * p.1 - p.2, p.1)) = M₁.γ / M₁.α
  rw [hfun]
  have hind_perm : iIndepFun ![M₁.εt, M₁.εy, M₁.εu] M₁.P := by
    have h := M₁.indep.precomp (g := ![1, 2, 0]) (by decide)
    convert h using 1
    ext i ω; fin_cases i <;> rfl
  have hind : iIndepFun ![M₁.εt, fun ω ↦ (-1 : ℝ) * M₁.εy ω, fun ω ↦ M₁.α * M₁.εu ω] M₁.P := by
    have h := hind_perm.comp (fun (i : Fin 3) x ↦ ![1, -1, M₁.α] i * x)
      (fun i ↦ measurable_const.mul measurable_id)
    convert h using 1
    ext i ω
    fin_cases i <;> simp
  have h1 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ (-1 : ℝ) * M₁.εy ω) M₁.P) :=
    zero_mem_interior_integrableExpSet_const_mul M₁.zero_mem_interior_integrableExpSet_εy (-1)
  have h2 : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ M₁.α * M₁.εu ω) M₁.P) :=
    zero_mem_interior_integrableExpSet_const_mul M₁.zero_mem_interior_integrableExpSet_εu M₁.α
  have hX₁ : ∀ ω, r₁ * M₁.T ω + (-1) * M₁.Y ω =
      (M₁.γ / M₁.α) * M₁.εt ω + (-1 : ℝ) * M₁.εy ω := fun ω ↦ by
    rw [ConfLinearSCM.Y_apply, ConfLinearSCM.T_apply]
    have hdiv : M₁.γ / M₁.α * M₁.α = M₁.γ := div_mul_cancel₀ M₁.γ hα
    dsimp only [r₁]
    linear_combination hdiv * M₁.εu ω
  have hX₂ : ∀ ω, 1 * M₁.T ω + 0 * M₁.Y ω = 1 * M₁.εt ω + M₁.α * M₁.εu ω := fun ω ↦ by
    rw [ConfLinearSCM.T_apply]
    ring
  have hres := crossRatio_obsDist_map_eq_div M₁ r₁ (-1) 1 0 M₁.meas_εt
    (measurable_const.mul M₁.meas_εy) (measurable_const.mul M₁.meas_εu) hind
    M₁.zero_mem_interior_integrableExpSet_εt h1 h2 M₁.mean_εt hng one_ne_zero hX₁ hX₂
  simpa using hres

/-- Correctness of `algCase2`: under `nonInvariantFactors M₁ M₂ = {.epsU}`,
`HasNonGaussianMoment M₁.εt M₁.P`, and `M₁.β = M₂.β`, `algCase2 M₁.obsDist M₂.obsDist = M₁.β`
(covering both `M₁.α ≠ 0` via `r₁ - r₂` and `M₁.α = 0` via OLS). -/
theorem algCase2_eq_beta (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    algCase2 M₁.obsDist M₂.obsDist = M₁.β := by
  by_cases hα : M₁.α = 0
  · have h := (nonInvariantFactors_eq_singleton_epsU_iff M₁ M₂).mp hF
    have hα₂ : M₂.α = 0 := h.1.symm.trans hα
    have hT : IdentDistrib M₁.εt M₂.εt M₁.P M₂.P := h.2.2.2.1
    have hmom : ∀ k : ℕ,
        ∫ p : ℝ × ℝ, p.1 ^ k ∂M₁.obsDist = ∫ p : ℝ × ℝ, p.1 ^ k ∂M₂.obsDist := fun k ↦ by
      rw [M₁.moment_T_eq_obsDist k, M₂.moment_T_eq_obsDist k,
        ConfLinearSCM.T_def M₁, ConfLinearSCM.T_def M₂]
      simp_rw [hα, hα₂, zero_mul, zero_add]
      exact integral_pow_eq_of_identDistrib M₁.meas_εt M₂.meas_εt hT k
    rw [algCase2_eq_of_forall_eq hmom]
    have hnum : ∫ p : ℝ × ℝ, p.1 * p.2 ∂M₁.obsDist = M₁.β * (∫ ω, M₁.εt ω ^ 2 ∂M₁.P) := by
      have h11 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂M₁.obsDist =
          ∫ p : ℝ × ℝ, p.1 ^ 1 * p.2 ^ 1 ∂M₁.obsDist := by
        simp
      rw [h11, M₁.integral_mul_pow_eq_obsDist 1 1]
      simpa [hα] using M₁.moment_mul_T_Y
    have hden : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂M₁.obsDist = ∫ ω, M₁.εt ω ^ 2 ∂M₁.P := by
      rw [M₁.moment_T_eq_obsDist 2, M₁.moment_sq_T]
      simp [hα]
    rw [hnum, hden]
    exact mul_div_cancel_right₀ M₁.β M₁.var_pos_εt.ne'
  · obtain ⟨k, _, hk_min, hk_ne⟩ := exists_minimal_moment_diff_epsU M₁ M₂ hF
    have hT := moment_diff_T_epsU M₁ M₂ hF k hk_min
    have hden : M₁.α ^ k * ((∫ ω, M₁.εu ω ^ k ∂M₁.P) - (∫ ω, M₂.εu ω ^ k ∂M₂.P)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero k hα) (sub_ne_zero.mpr hk_ne)
    have hex : ∃ m : ℕ,
        ∫ p : ℝ × ℝ, p.1 ^ m ∂M₁.obsDist ≠ ∫ p : ℝ × ℝ, p.1 ^ m ∂M₂.obsDist := by
      refine ⟨k, ?_⟩
      rw [M₁.moment_T_eq_obsDist k, M₂.moment_T_eq_obsDist k]
      exact sub_ne_zero.mp (hT.1.symm ▸ hden)
    rw [algCase2_eq_of_exists hex, algCase2_r2_eq M₁ M₂ hF hβ hng hα,
      algCase2_r1_eq M₁ M₂ hF hβ hα]
    ring

section Case2Identifiability

universe w₁ w₂

/-- Under `nonInvariantFactors M₁ M₂ = {.epsU}`, invariant `β`, and non-Gaussianity of `εt`, the
treatment effect `β` is uniquely identifiable from `(M₁.obsDist, M₂.obsDist)`
(`th:case 2`, Section 3.2). -/
theorem thm_case2_identifiable (M₁ : ConfLinearSCM.{u}) (M₂ : ConfLinearSCM.{v})
    (hF : nonInvariantFactors M₁ M₂ = {.epsU}) (hβ : M₁.β = M₂.β)
    (hng : HasNonGaussianMoment M₁.εt M₁.P) :
    IdentifiableInClass (fun (A : ConfLinearSCM.{w₁}) (B : ConfLinearSCM.{w₂}) ↦
      nonInvariantFactors A B = {.epsU} ∧ HasNonGaussianMoment A.εt A.P) M₁ M₂ := by
  rw [identifiableInClass_iff]
  intro M₁' M₂' ⟨hF', hng'⟩ hβ' hobs₁ hobs₂
  calc
    M₁'.β = algCase2 M₁'.obsDist M₂'.obsDist := (algCase2_eq_beta M₁' M₂' hF' hβ' hng').symm
    _ = algCase2 M₁.obsDist M₂.obsDist := by rw [hobs₁, hobs₂]
    _ = M₁.β := algCase2_eq_beta M₁ M₂ hF hβ hng

end Case2Identifiability

end CaseEpsU

end Papers.arxiv_2506_11756
