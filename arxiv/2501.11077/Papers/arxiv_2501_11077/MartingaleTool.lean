module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11077.MartingaleWeights

/-!
# Martingale Concentration and Almost-Sure Lower-Bound Tools

This module proves the quantitative Doob-decomposition concentration inequalities and the
almost-sure asymptotic lower-bound tool for adapted nonnegative processes satisfying one-step
linearized conditional-expectation recursions with power-bounded second-moment increments, as used
in the analysis of duplication-divergence random graph models (`arXiv:2501.11077v1`, under
standard Lean axioms).

## Main declarations

- Quantitative finite-time concentration bounds:
  `Papers.«arxiv-2501.11077».weakBM_lower_bound`,
  `Papers.«arxiv-2501.11077».weakBM_upper_bound`,
  `Papers.«arxiv-2501.11077».weakBM_two_sided_bound`.
- Almost-sure asymptotic lower bound via `L²`-bounded martingale convergence and Kronecker's lemma:
  `Papers.«arxiv-2501.11077».ae_eventually_gt_div_of_condExp_ge`.

## Source correspondence

- Section `\label{sec:backhausz}`, Lemma `\label{lemma:weakBM}`, Equations `\label{eq:genconexp}`,
  `\label{eq:v}`, `\label{eq:sdc}`, `\label{eq:lb}`, `\label{eq:V}`, `\label{eq:vmb}`
  (`arxiv_main.tex`, lines 564–728): `weakBM_lower_bound`, `weakBM_upper_bound`, and
  `weakBM_two_sided_bound`.
- Theorem `\label{thm: pq1case}` and `[Backhausz & Móri 2014, Lemma 1]` (`arxiv_main.tex`, lines
  603–610, 854–893): `ae_eventually_gt_div_of_condExp_ge`.

-/

public section

namespace Papers.arxiv_2501_11077

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

/-! ### Quantitative concentration bounds and almost-sure asymptotic lower bound -/

private lemma one_sub_le_measureReal_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {E F : Set Ω} {P : Ω → Prop}
    (hP : ∀ᵐ ω ∂μ, P ω) (hsub : ∀ ω, P ω → ω ∉ F → ω ∈ E) :
    1 - μ.real F ≤ μ.real E := by
  let G : Set Ω := {ω | P ω}
  have hG_null : μ Gᶜ = 0 := ae_iff.mp hP
  have hG_compl_zero : μ.real Gᶜ = 0 := by simp [measureReal_def, hG_null]
  have hE_compl_sub : Eᶜ ⊆ Gᶜ ∪ F := fun ω hω ↦ by
    by_cases hωG : ω ∈ G
    · exact Or.inr (by_contra fun hωF ↦ hω (hsub ω hωG hωF))
    · exact Or.inl hωG
  have huniv : μ.real Set.univ = 1 := by simp [measureReal_def]
  have h1 : 1 ≤ μ.real E + μ.real Eᶜ := by
    calc
      1 = μ.real Set.univ := huniv.symm
      _ = μ.real (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real E + μ.real Eᶜ := measureReal_union_le E Eᶜ
  have h2 : μ.real Eᶜ ≤ μ.real F := by
    calc
      μ.real Eᶜ ≤ μ.real (Gᶜ ∪ F) := measureReal_mono hE_compl_sub
      _ ≤ μ.real Gᶜ + μ.real F := measureReal_union_le Gᶜ F
      _ = μ.real F := by rw [hG_compl_zero, zero_add]
  linarith

/-- Quantitative martingale concentration lower bound for an adapted nonnegative integrable process
`ξ` satisfying the one-step conditional expectation lower bound
`(1 - u / (m - 1)) * ξ (m - 1) + v_proc m ≤ᵐ[μ] μ[ξ m | ℱ (m - 1)]` with `0 ≤ u ≤ m₀`,
`0 ≤ v ≤ᵐ[μ] v_proc m`, and increment second-moment bound
`∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * m ^ (1 - δ)`. -/
theorem weakBM_lower_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ v_proc : ℕ → Ω → ℝ} {m₀ : ℕ}
    {u v C_tilde δ : ℝ}
    (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hξ_nonneg : ∀ m ≥ m₀, 0 ≤ᵐ[μ] ξ m)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ (m₀ : ℝ))
    (hv₀ : 0 ≤ v)
    (hv_lb : ∀ m ≥ m₀ + 1, (fun _ ↦ v) ≤ᵐ[μ] v_proc m)
    (hcond : ∀ m ≥ m₀ + 1,
      (fun ω ↦ (1 - u / ((m : ℝ) - 1)) * ξ (m - 1) ω + v_proc m ω) ≤ᵐ[μ]
        μ[ξ m | ℱ (m - 1)])
    (hC_tilde : 0 < C_tilde) (hδ : 0 < δ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (hsq : ∀ m ≥ m₀ + 1, ∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * (m : ℝ) ^ (1 - δ)) :
    ∃ C > 0, ∀ m ≥ max m₀ 2,
      1 - C * weakBMBeta m δ ≤
        μ.real {ω | v / (u + 1) - C * (m : ℝ) ^ (-weakBMAlpha δ) ≤ ξ m ω / (m : ℝ)} := by
  let m₁ : ℕ := max (m₀ + 1) 2
  have hm₁_ge1 : 1 ≤ m₁ := by omega
  have hm₀_lt_m₁ : m₀ < m₁ := by omega
  have hu_lt_m₁ : u < (m₁ : ℝ) := by
    have hm₀_lt : (m₀ : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hm₁_ge : ((m₀ + 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    exact lt_of_le_of_lt hu₁ (lt_of_lt_of_le hm₀_lt hm₁_ge)
  have hα_pos : 0 < weakBMAlpha δ := weakBMAlpha_pos hδ
  have hu1_pos : 0 < u + 1 := by linarith
  let c := weakBMWeight m₁ u
  obtain ⟨C₁, _, hC₁_bound⟩ := exists_sum_Icc_rpow_one_sub_div_le_weakBMBeta δ m₁
  let m_init : ℕ := max m₀ 2
  have hβ_init_pos : 0 < weakBMBeta m_init δ := weakBMBeta_pos (le_max_right m₀ 2) δ
  let C_prob : ℝ := max (C_tilde * C₁ / (weakBMAlpha δ) ^ 2) (weakBMBeta m_init δ)⁻¹
  let C_dev : ℝ := v * (m₁ : ℝ) / (u + 1) + weakBMAlpha δ
  let C : ℝ := max C_prob C_dev
  have hC_dev_pos : 0 < C_dev := by
    have hnn : 0 ≤ v * (m₁ : ℝ) / (u + 1) := by positivity
    linarith
  refine ⟨C, lt_of_lt_of_le hC_dev_pos (le_max_right C_prob C_dev), fun m hm ↦ ?_⟩
  rcases lt_or_ge m m₁ with hm_lt | hm_ge
  · have hm_eq : m = m_init := by omega
    rw [hm_eq]
    have hle1 : (weakBMBeta m_init δ)⁻¹ ≤ C :=
      (le_max_right _ _).trans (le_max_left C_prob C_dev)
    have hprod : 1 ≤ C * weakBMBeta m_init δ := by
      calc
        1 = (weakBMBeta m_init δ)⁻¹ * weakBMBeta m_init δ :=
            (inv_mul_cancel₀ hβ_init_pos.ne').symm
        _ ≤ C * weakBMBeta m_init δ := mul_le_mul_of_nonneg_right hle1 hβ_init_pos.le
    linarith [measureReal_nonneg (μ := μ)
      (s := {ω | v / (u + 1) - C * (m_init : ℝ) ^ (-weakBMAlpha δ) ≤ ξ m_init ω / (m_init : ℝ)})]
  · have hm2 : 2 ≤ m := (le_max_right m₀ 2).trans hm
    have hm_pos : (0 : ℝ) < m := by positivity
    have hc_pos : 0 < c m := weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ m
    have hc_ge1 : 1 ≤ c m := one_le_weakBMWeight hm₁_ge1 hu₀ hu_lt_m₁ m
    let d_m : ℝ := weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * c m
    let M := weakBMWeightedSum μ ℱ ξ m₁ c m
    have hfail_le : μ.real {ω | d_m ≤ |M ω|} ≤ C * weakBMBeta m δ := by
      have htail := measureReal_ge_abs_weakBMWeightedSum_le hm₁_ge1 hm₀_lt_m₁ hm2
        hξ_adapt hξ_int hu₀ hu_lt_m₁ hC_tilde hδ hsq_int hsq (hC₁_bound m hm2)
      have hC_prob_le : C_tilde * C₁ / (weakBMAlpha δ) ^ 2 ≤ C :=
        (le_max_left _ _).trans (le_max_left C_prob C_dev)
      exact htail.trans (mul_le_mul_of_nonneg_right hC_prob_le (weakBMBeta_pos hm2 δ).le)
    have hdrift_ae : ∀ᵐ ω ∂μ,
        v * ∑ i ∈ Finset.Icc (m₁ + 1) m, c i ≤ weakBMDrift μ ℱ ξ m₁ c m ω := by
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc (m₁ + 1) m,
          c i * v ≤ c i * μ[ξ i | ℱ (i - 1)] ω - c (i - 1) * ξ (i - 1) ω := by
        rw [eventually_all_finset]
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hci_pos : 0 < c i := weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ i
        have hrec : c i * (1 - u / ((i : ℝ) - 1)) = c (i - 1) :=
          weakBMWeight_mul_one_sub_div hm₁_ge1 hu_lt_m₁ hi.1
        filter_upwards [hv_lb i (by omega), hcond i (by omega)] with ω hvω hcω
        have h1 : c i * v ≤ c i * v_proc i ω := mul_le_mul_of_nonneg_left hvω hci_pos.le
        have h2 : c i * ((1 - u / ((i : ℝ) - 1)) * ξ (i - 1) ω + v_proc i ω) ≤
            c i * μ[ξ i | ℱ (i - 1)] ω := mul_le_mul_of_nonneg_left hcω hci_pos.le
        have h3 : c i * ((1 - u / ((i : ℝ) - 1)) * ξ (i - 1) ω + v_proc i ω) =
            c (i - 1) * ξ (i - 1) ω + c i * v_proc i ω := by
          calc
            c i * ((1 - u / ((i : ℝ) - 1)) * ξ (i - 1) ω + v_proc i ω)
                = (c i * (1 - u / ((i : ℝ) - 1))) * ξ (i - 1) ω + c i * v_proc i ω := by ring
            _ = c (i - 1) * ξ (i - 1) ω + c i * v_proc i ω := by rw [hrec]
        linarith
      filter_upwards [hall] with ω hω
      rw [Finset.mul_sum, weakBMDrift_apply]
      exact Finset.sum_le_sum fun i hi ↦ by simpa only [mul_comm v (c i)] using hω i hi
    have hG_ae : ∀ᵐ ω ∂μ,
        0 ≤ ξ m₁ ω ∧ v * ∑ i ∈ Finset.Icc (m₁ + 1) m, c i ≤ weakBMDrift μ ℱ ξ m₁ c m ω :=
      (hξ_nonneg m₁ hm₀_lt_m₁.le).and hdrift_ae
    have hprob := one_sub_le_measureReal_of_ae hG_ae
      (F := {ω | d_m ≤ |M ω|})
      (E := {ω | v / (u + 1) - C * (m : ℝ) ^ (-weakBMAlpha δ) ≤ ξ m ω / (m : ℝ)}) ?_
    · linarith
    · rintro ω ⟨hξ_m₁, hA_lb⟩ hnotF
      have hM_gt : -d_m < M ω := (abs_lt.mp (lt_of_not_ge hnotF)).1
      have hdoob := mul_eq_add_weakBMWeightedSum_add_weakBMDrift μ ℱ ξ hm_ge
        (weakBMWeight_of_le (u := u) le_rfl) ω
      have hcξ_lb : v * (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) - d_m ≤ c m * ξ m ω := by linarith
      have hmc_pos : 0 < (m : ℝ) * c m := mul_pos hm_pos hc_pos
      have hdiv_lb : (v * (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) - d_m) / ((m : ℝ) * c m) ≤
          ξ m ω / (m : ℝ) := by
        have h1 := div_le_div_of_nonneg_right hcξ_lb hmc_pos.le
        have hrhs : (c m * ξ m ω) / ((m : ℝ) * c m) = ξ m ω / (m : ℝ) := by
          have hc_ne : c m ≠ 0 := hc_pos.ne'
          field_simp
        rwa [hrhs] at h1
      have hsum_id := sum_weakBMWeight_div_eq hm₁_ge1 hm_ge hu₀ hu_lt_m₁
      have hdm_div : d_m / ((m : ℝ) * c m) = weakBMAlpha δ * (m : ℝ) ^ (-weakBMAlpha δ) := by
        dsimp only [d_m]
        have hrp : (m : ℝ) ^ (1 - weakBMAlpha δ) / (m : ℝ) = (m : ℝ) ^ (-weakBMAlpha δ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring
        calc
          (weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * c m) / ((m : ℝ) * c m)
              = weakBMAlpha δ * ((m : ℝ) ^ (1 - weakBMAlpha δ) / (m : ℝ)) := by
                  have hc_ne : c m ≠ 0 := hc_pos.ne'
                  field_simp
          _ = weakBMAlpha δ * (m : ℝ) ^ (-weakBMAlpha δ) := by rw [hrp]
      have herr_le : v * ((m₁ : ℝ) / ((u + 1) * (m : ℝ) * c m)) ≤
          (v * (m₁ : ℝ) / (u + 1)) * (m : ℝ) ^ (-weakBMAlpha δ) := by
        have hden : (u + 1) * (m : ℝ) ≤ (u + 1) * (m : ℝ) * c m :=
          le_mul_of_one_le_right (by positivity) hc_ge1
        have h1 : (m₁ : ℝ) / ((u + 1) * (m : ℝ) * c m) ≤ (m₁ : ℝ) / ((u + 1) * (m : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m₁) (by positivity) hden
        have h2 : (m₁ : ℝ) / ((u + 1) * (m : ℝ)) = ((m₁ : ℝ) / (u + 1)) * (m : ℝ)⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
        have h3 := inv_le_rpow_neg_weakBMAlpha (by omega : 1 ≤ m) δ
        calc
          v * ((m₁ : ℝ) / ((u + 1) * (m : ℝ) * c m))
              ≤ v * (((m₁ : ℝ) / (u + 1)) * (m : ℝ)⁻¹) := by
                rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hv₀
          _ = (v * (m₁ : ℝ) / (u + 1)) * (m : ℝ)⁻¹ := by ring
          _ ≤ (v * (m₁ : ℝ) / (u + 1)) * (m : ℝ) ^ (-weakBMAlpha δ) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
      have hdev_le : C_dev * (m : ℝ) ^ (-weakBMAlpha δ) ≤ C * (m : ℝ) ^ (-weakBMAlpha δ) :=
        mul_le_mul_of_nonneg_right (le_max_right C_prob C_dev) (Real.rpow_nonneg hm_pos.le _)
      have hlhs_eq : (v * (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) - d_m) / ((m : ℝ) * c m) =
          v / (u + 1) - v * ((m₁ : ℝ) / ((u + 1) * (m : ℝ) * c m)) -
            weakBMAlpha δ * (m : ℝ) ^ (-weakBMAlpha δ) := by
        rw [sub_div, mul_div_assoc, hsum_id, hdm_div]; ring
      change v / (u + 1) - C * (m : ℝ) ^ (-weakBMAlpha δ) ≤ ξ m ω / (m : ℝ)
      dsimp only [C_dev] at hdev_le
      linarith

/-- Quantitative martingale concentration upper bound for an adapted integrable process `ξ` with
trivial initial σ-algebra `ℱ m₀ = ⊥` satisfying the exact one-step conditional expectation
recursion `μ[ξ m | ℱ (m - 1)] =ᵐ[μ] (1 - u / (m - 1)) * ξ (m - 1) + v_proc m` with `0 ≤ u ≤ m₀`,
`0 ≤ V`, `v_proc m ≤ᵐ[μ] V`, and increment second-moment bound
`∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * m ^ (1 - δ)`. -/
theorem weakBM_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ v_proc : ℕ → Ω → ℝ} {m₀ : ℕ}
    {u V C_tilde δ : ℝ}
    (hℱ₀ : ℱ m₀ = ⊥)
    (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ (m₀ : ℝ))
    (hV₀ : 0 ≤ V)
    (hv_ub : ∀ m ≥ m₀ + 1, v_proc m ≤ᵐ[μ] fun _ ↦ V)
    (hcond : ∀ m ≥ m₀ + 1,
      μ[ξ m | ℱ (m - 1)] =ᵐ[μ]
        fun ω ↦ (1 - u / ((m : ℝ) - 1)) * ξ (m - 1) ω + v_proc m ω)
    (hC_tilde : 0 < C_tilde) (hδ : 0 < δ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (hsq : ∀ m ≥ m₀ + 1, ∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * (m : ℝ) ^ (1 - δ)) :
    ∃ C > 0, ∀ m ≥ max m₀ 2,
      1 - C * weakBMBeta m δ ≤
        μ.real {ω | ξ m ω / (m : ℝ) ≤ V / (u + 1) + C * (m : ℝ) ^ (-weakBMAlpha δ)} := by
  let m₁ : ℕ := max (m₀ + 1) 2
  have hm₁_ge1 : 1 ≤ m₁ := by omega
  have hm₀_lt_m₁ : m₀ < m₁ := by omega
  have hu_lt_m₁ : u < (m₁ : ℝ) := by
    have hm₀_lt : (m₀ : ℝ) < ((m₀ + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hm₁_ge : ((m₀ + 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    exact lt_of_le_of_lt hu₁ (lt_of_lt_of_le hm₀_lt hm₁_ge)
  have hα_pos : 0 < weakBMAlpha δ := weakBMAlpha_pos hδ
  let c := weakBMWeight m₁ u
  have hξ_m₁_L2 : MemLp (ξ m₁) 2 μ :=
    memLp_two_of_bot_of_integrable_sq_sub hℱ₀ hξ_adapt hsq_int m₁ hm₀_lt_m₁.le
  let E_init : ℝ := ∫ ω, (ξ m₁ ω) ^ 2 ∂μ
  have hE_init_nn : 0 ≤ E_init := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨C₁, _, hC₁_bound⟩ := exists_sum_Icc_rpow_one_sub_div_le_weakBMBeta δ m₁
  let m_init : ℕ := max m₀ 2
  have hβ_init_pos : 0 < weakBMBeta m_init δ := weakBMBeta_pos (le_max_right m₀ 2) δ
  let C_prob : ℝ :=
    max ((C_tilde * C₁ + E_init * (Real.log 2)⁻¹) / (weakBMAlpha δ) ^ 2)
      (weakBMBeta m_init δ)⁻¹
  let C_dev : ℝ := 2 * weakBMAlpha δ
  let C : ℝ := max C_prob C_dev
  refine ⟨C, lt_of_lt_of_le (by positivity : 0 < C_dev) (le_max_right C_prob C_dev), fun m hm ↦ ?_⟩
  rcases lt_or_ge m m₁ with hm_lt | hm_ge
  · have hm_eq : m = m_init := by omega
    rw [hm_eq]
    have hle1 : (weakBMBeta m_init δ)⁻¹ ≤ C :=
      (le_max_right _ _).trans (le_max_left C_prob C_dev)
    have hprod : 1 ≤ C * weakBMBeta m_init δ := by
      calc
        1 = (weakBMBeta m_init δ)⁻¹ * weakBMBeta m_init δ :=
            (inv_mul_cancel₀ hβ_init_pos.ne').symm
        _ ≤ C * weakBMBeta m_init δ := mul_le_mul_of_nonneg_right hle1 hβ_init_pos.le
    linarith [measureReal_nonneg (μ := μ)
      (s := {ω | ξ m_init ω / (m_init : ℝ) ≤ V / (u + 1) + C * (m_init : ℝ) ^ (-weakBMAlpha δ)})]
  · have hm2 : 2 ≤ m := (le_max_right m₀ 2).trans hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hc_pos : 0 < c m := weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ m
    have hc_ge1 : 1 ≤ c m := one_le_weakBMWeight hm₁_ge1 hu₀ hu_lt_m₁ m
    let d_m : ℝ := weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * c m
    have hd_pos : 0 < d_m := mul_pos (mul_pos hα_pos (Real.rpow_pos_of_pos hm_pos _)) hc_pos
    let M := weakBMWeightedSum μ ℱ ξ m₁ c m
    have hfail1 : μ.real {ω | d_m ≤ |M ω|} ≤
        (C_tilde * C₁ / (weakBMAlpha δ) ^ 2) * weakBMBeta m δ :=
      measureReal_ge_abs_weakBMWeightedSum_le hm₁_ge1 hm₀_lt_m₁ hm2
        hξ_adapt hξ_int hu₀ hu_lt_m₁ hC_tilde hδ hsq_int hsq (hC₁_bound m hm2)
    have hfail2 : μ.real {ω | d_m ≤ ξ m₁ ω} ≤
        (E_init * (Real.log 2)⁻¹ / (weakBMAlpha δ) ^ 2) * weakBMBeta m δ := by
      have hmarkov := measureReal_ge_le_integral_sq_div hξ_m₁_L2 hd_pos
      have hd_sq : d_m ^ 2 =
          (weakBMAlpha δ) ^ 2 * (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) * (c m) ^ 2 := by
        dsimp only [d_m]
        have hrp : ((m : ℝ) ^ (1 - weakBMAlpha δ)) ^ 2 = (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) := by
          rw [← Real.rpow_natCast ((m : ℝ) ^ (1 - weakBMAlpha δ)) 2, ← Real.rpow_mul hm_pos.le]
          congr 1; ring
        calc
          (weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * c m) ^ 2
              = (weakBMAlpha δ) ^ 2 * ((m : ℝ) ^ (1 - weakBMAlpha δ)) ^ 2 * (c m) ^ 2 := by ring
          _ = (weakBMAlpha δ) ^ 2 * (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) * (c m) ^ 2 := by rw [hrp]
      have hd_sq_lb : (weakBMAlpha δ) ^ 2 * (m : ℝ) ≤ d_m ^ 2 := by
        rw [hd_sq]
        have hexp : 1 ≤ 2 - 2 * weakBMAlpha δ := by linarith [weakBMAlpha_le_half δ]
        have hrp : (m : ℝ) ≤ (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm1 hexp
        calc
          (weakBMAlpha δ) ^ 2 * (m : ℝ)
              ≤ (weakBMAlpha δ) ^ 2 * (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) :=
                mul_le_mul_of_nonneg_left hrp (sq_nonneg _)
          _ ≤ (weakBMAlpha δ) ^ 2 * (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) * (c m) ^ 2 :=
                le_mul_of_one_le_right (by positivity) (by nlinarith)
      have hdiv_le : E_init / d_m ^ 2 ≤ (E_init / (weakBMAlpha δ) ^ 2) * (m : ℝ)⁻¹ :=
        (div_le_div_of_nonneg_left hE_init_nn (by positivity) hd_sq_lb).trans_eq (by ring)
      calc
        μ.real {ω | d_m ≤ ξ m₁ ω} ≤ E_init / d_m ^ 2 := hmarkov
        _ ≤ (E_init / (weakBMAlpha δ) ^ 2) * ((Real.log 2)⁻¹ * weakBMBeta m δ) :=
            hdiv_le.trans (mul_le_mul_of_nonneg_left (inv_le_inv_log_two_mul_weakBMBeta hm2 δ)
              (div_nonneg hE_init_nn (sq_nonneg _)))
        _ = (E_init * (Real.log 2)⁻¹ / (weakBMAlpha δ) ^ 2) * weakBMBeta m δ := by ring
    let F : Set Ω := {ω | d_m ≤ |M ω|} ∪ {ω | d_m ≤ ξ m₁ ω}
    have hF_le : μ.real F ≤ C * weakBMBeta m δ := by
      have hC_prob_le :
          (C_tilde * C₁ + E_init * (Real.log 2)⁻¹) / (weakBMAlpha δ) ^ 2 ≤ C :=
        (le_max_left _ _).trans (le_max_left C_prob C_dev)
      calc
        μ.real F ≤ μ.real {ω | d_m ≤ |M ω|} + μ.real {ω | d_m ≤ ξ m₁ ω} :=
            measureReal_union_le _ _
        _ ≤ ((C_tilde * C₁ + E_init * (Real.log 2)⁻¹) / (weakBMAlpha δ) ^ 2) *
              weakBMBeta m δ := by
            linarith [show (C_tilde * C₁ / (weakBMAlpha δ) ^ 2) * weakBMBeta m δ +
                (E_init * (Real.log 2)⁻¹ / (weakBMAlpha δ) ^ 2) * weakBMBeta m δ =
              ((C_tilde * C₁ + E_init * (Real.log 2)⁻¹) / (weakBMAlpha δ) ^ 2) *
                weakBMBeta m δ by ring]
        _ ≤ C * weakBMBeta m δ :=
            mul_le_mul_of_nonneg_right hC_prob_le (weakBMBeta_pos hm2 δ).le
    have hdrift_ae : ∀ᵐ ω ∂μ,
        weakBMDrift μ ℱ ξ m₁ c m ω ≤ V * ∑ i ∈ Finset.Icc (m₁ + 1) m, c i := by
      have hall : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.Icc (m₁ + 1) m,
          c i * μ[ξ i | ℱ (i - 1)] ω - c (i - 1) * ξ (i - 1) ω ≤ c i * V := by
        rw [eventually_all_finset]
        intro i hi
        rw [Finset.mem_Icc] at hi
        have hci_pos : 0 < c i := weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ i
        have hrec : c i * (1 - u / ((i : ℝ) - 1)) = c (i - 1) :=
          weakBMWeight_mul_one_sub_div hm₁_ge1 hu_lt_m₁ hi.1
        filter_upwards [hv_ub i (by omega), hcond i (by omega)] with ω hvω hcω
        have h1 : c i * v_proc i ω ≤ c i * V := mul_le_mul_of_nonneg_left hvω hci_pos.le
        have h2 : c i * μ[ξ i | ℱ (i - 1)] ω =
            c (i - 1) * ξ (i - 1) ω + c i * v_proc i ω := by
          rw [hcω]
          calc
            c i * ((1 - u / ((i : ℝ) - 1)) * ξ (i - 1) ω + v_proc i ω)
                = (c i * (1 - u / ((i : ℝ) - 1))) * ξ (i - 1) ω + c i * v_proc i ω := by ring
            _ = c (i - 1) * ξ (i - 1) ω + c i * v_proc i ω := by rw [hrec]
        linarith
      filter_upwards [hall] with ω hω
      rw [Finset.mul_sum, weakBMDrift_apply]
      exact Finset.sum_le_sum fun i hi ↦ by simpa only [mul_comm V (c i)] using hω i hi
    have hprob := one_sub_le_measureReal_of_ae hdrift_ae (F := F)
      (E := {ω | ξ m ω / (m : ℝ) ≤ V / (u + 1) + C * (m : ℝ) ^ (-weakBMAlpha δ)}) ?_
    · linarith
    · intro ω hA_ub hnotF
      have hM_lt : M ω < d_m := (abs_lt.mp (lt_of_not_ge fun h ↦ hnotF (Or.inl h))).2
      have hξ₁_lt : ξ m₁ ω < d_m := lt_of_not_ge fun h ↦ hnotF (Or.inr h)
      have hdoob := mul_eq_add_weakBMWeightedSum_add_weakBMDrift μ ℱ ξ hm_ge
        (weakBMWeight_of_le (u := u) le_rfl) ω
      have hcξ_ub : c m * ξ m ω ≤ V * (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) + 2 * d_m := by linarith
      have hmc_pos : 0 < (m : ℝ) * c m := mul_pos hm_pos hc_pos
      have hdiv_ub : ξ m ω / (m : ℝ) ≤
          (V * (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) + 2 * d_m) / ((m : ℝ) * c m) := by
        have h1 := div_le_div_of_nonneg_right hcξ_ub hmc_pos.le
        have hlhs : (c m * ξ m ω) / ((m : ℝ) * c m) = ξ m ω / (m : ℝ) := by
          have hc_ne : c m ≠ 0 := hc_pos.ne'
          field_simp
        rwa [hlhs] at h1
      have hsum_le : (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) / ((m : ℝ) * c m) ≤ 1 / (u + 1) := by
        rw [sum_weakBMWeight_div_eq hm₁_ge1 hm_ge hu₀ hu_lt_m₁]
        have hnn : 0 ≤ (m₁ : ℝ) / ((u + 1) * (m : ℝ) * c m) := by positivity
        linarith
      have hVsum_le : V * ((∑ i ∈ Finset.Icc (m₁ + 1) m, c i) / ((m : ℝ) * c m)) ≤
          V / (u + 1) := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hsum_le hV₀
      have hdm_div : (2 * d_m) / ((m : ℝ) * c m) =
          (2 * weakBMAlpha δ) * (m : ℝ) ^ (-weakBMAlpha δ) := by
        dsimp only [d_m]
        have hrp : (m : ℝ) ^ (1 - weakBMAlpha δ) / (m : ℝ) = (m : ℝ) ^ (-weakBMAlpha δ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hm_pos]; congr 1; ring
        calc
          (2 * (weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * c m)) / ((m : ℝ) * c m)
              = (2 * weakBMAlpha δ) * ((m : ℝ) ^ (1 - weakBMAlpha δ) / (m : ℝ)) := by
                  have hc_ne : c m ≠ 0 := hc_pos.ne'
                  field_simp
          _ = (2 * weakBMAlpha δ) * (m : ℝ) ^ (-weakBMAlpha δ) := by rw [hrp]
      have hdev_le : C_dev * (m : ℝ) ^ (-weakBMAlpha δ) ≤ C * (m : ℝ) ^ (-weakBMAlpha δ) :=
        mul_le_mul_of_nonneg_right (le_max_right C_prob C_dev) (Real.rpow_nonneg hm_pos.le _)
      have hrhs_eq : (V * (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) + 2 * d_m) / ((m : ℝ) * c m) =
          V * ((∑ i ∈ Finset.Icc (m₁ + 1) m, c i) / ((m : ℝ) * c m)) +
            (2 * weakBMAlpha δ) * (m : ℝ) ^ (-weakBMAlpha δ) := by
        rw [add_div, mul_div_assoc, hdm_div]
      change ξ m ω / (m : ℝ) ≤ V / (u + 1) + C * (m : ℝ) ^ (-weakBMAlpha δ)
      dsimp only [C_dev] at hdev_le
      linarith

/-- Combined two-sided martingale concentration bound for an adapted nonnegative integrable process
`ξ` with trivial initial σ-algebra `ℱ m₀ = ⊥` satisfying the exact one-step conditional expectation
recursion `μ[ξ m | ℱ (m - 1)] =ᵐ[μ] (1 - u / (m - 1)) * ξ (m - 1) + v_proc m` with `0 ≤ u ≤ m₀`,
`0 ≤ v ≤ᵐ[μ] v_proc m ≤ᵐ[μ] V`, and increment second-moment bound
`∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * m ^ (1 - δ)`. -/
theorem weakBM_two_sided_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ v_proc : ℕ → Ω → ℝ} {m₀ : ℕ}
    {u v V C_tilde δ : ℝ}
    (hℱ₀ : ℱ m₀ = ⊥)
    (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hξ_nonneg : ∀ m ≥ m₀, 0 ≤ᵐ[μ] ξ m)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ (m₀ : ℝ))
    (hv₀ : 0 ≤ v)
    (hv_lb : ∀ m ≥ m₀ + 1, (fun _ ↦ v) ≤ᵐ[μ] v_proc m)
    (hv_ub : ∀ m ≥ m₀ + 1, v_proc m ≤ᵐ[μ] fun _ ↦ V)
    (hcond : ∀ m ≥ m₀ + 1,
      μ[ξ m | ℱ (m - 1)] =ᵐ[μ]
        fun ω ↦ (1 - u / ((m : ℝ) - 1)) * ξ (m - 1) ω + v_proc m ω)
    (hC_tilde : 0 < C_tilde) (hδ : 0 < δ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (hsq : ∀ m ≥ m₀ + 1, ∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * (m : ℝ) ^ (1 - δ)) :
    ∃ C > 0, ∀ m ≥ max m₀ 2,
      1 - C * weakBMBeta m δ ≤
        μ.real {ω | v / (u + 1) - C * (m : ℝ) ^ (-weakBMAlpha δ) ≤ ξ m ω / (m : ℝ) ∧
          ξ m ω / (m : ℝ) ≤ V / (u + 1) + C * (m : ℝ) ^ (-weakBMAlpha δ)} := by
  have hcond_ge : ∀ m ≥ m₀ + 1,
      (fun ω ↦ (1 - u / ((m : ℝ) - 1)) * ξ (m - 1) ω + v_proc m ω) ≤ᵐ[μ]
        μ[ξ m | ℱ (m - 1)] := fun m hm ↦ (hcond m hm).symm.le
  have hV₀ : 0 ≤ V := by
    obtain ⟨ω, hω1, hω2⟩ := ((hv_lb (m₀ + 1) le_rfl).and (hv_ub (m₀ + 1) le_rfl)).exists
    exact hv₀.trans (hω1.trans hω2)
  obtain ⟨C₁, hC₁, hlb⟩ := weakBM_lower_bound hξ_adapt hξ_int hξ_nonneg hu₀ hu₁ hv₀ hv_lb
    hcond_ge hC_tilde hδ hsq_int hsq
  obtain ⟨C₂, hC₂, hub⟩ := weakBM_upper_bound hℱ₀ hξ_adapt hξ_int hu₀ hu₁ hV₀ hv_ub
    hcond hC_tilde hδ hsq_int hsq
  let C : ℝ := C₁ + C₂
  refine ⟨C, add_pos hC₁ hC₂, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := by
    have hm2 : 2 ≤ m := (le_max_right m₀ 2).trans hm
    positivity
  have hξ_meas : Measurable (fun ω ↦ ξ m ω / (m : ℝ)) :=
    ((hξ_adapt m).mono (ℱ.le m)).measurable.div_const (m : ℝ)
  let A₁ : Set Ω := {ω | v / (u + 1) - C₁ * (m : ℝ) ^ (-weakBMAlpha δ) ≤ ξ m ω / (m : ℝ)}
  let A₂ : Set Ω := {ω | ξ m ω / (m : ℝ) ≤ V / (u + 1) + C₂ * (m : ℝ) ^ (-weakBMAlpha δ)}
  have huniv : μ.real Set.univ = 1 := by simp [measureReal_def]
  have hA₁_compl : μ.real A₁ᶜ ≤ C₁ * weakBMBeta m δ := by
    linarith [measureReal_add_measureReal_compl (μ := μ)
      (measurableSet_le measurable_const hξ_meas : MeasurableSet A₁), hlb m hm]
  have hA₂_compl : μ.real A₂ᶜ ≤ C₂ * weakBMBeta m δ := by
    linarith [measureReal_add_measureReal_compl (μ := μ)
      (measurableSet_le hξ_meas measurable_const : MeasurableSet A₂), hub m hm]
  let E : Set Ω := {ω | v / (u + 1) - C * (m : ℝ) ^ (-weakBMAlpha δ) ≤ ξ m ω / (m : ℝ) ∧
    ξ m ω / (m : ℝ) ≤ V / (u + 1) + C * (m : ℝ) ^ (-weakBMAlpha δ)}
  have hsub : A₁ ∩ A₂ ⊆ E := by
    rintro ω ⟨h1, h2⟩
    have hrp_nn : 0 ≤ (m : ℝ) ^ (-weakBMAlpha δ) := Real.rpow_nonneg hm_pos.le _
    have hC₁_le : C₁ * (m : ℝ) ^ (-weakBMAlpha δ) ≤ C * (m : ℝ) ^ (-weakBMAlpha δ) :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hrp_nn
    have hC₂_le : C₂ * (m : ℝ) ^ (-weakBMAlpha δ) ≤ C * (m : ℝ) ^ (-weakBMAlpha δ) :=
      mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hrp_nn
    exact ⟨by dsimp [A₁] at h1; linarith, by dsimp [A₂] at h2; linarith⟩
  have hcompl_sub : Eᶜ ⊆ A₁ᶜ ∪ A₂ᶜ := by
    rw [← Set.compl_inter]; exact Set.compl_subset_compl.mpr hsub
  have h1 : 1 ≤ μ.real E + μ.real Eᶜ := by
    calc
      1 = μ.real Set.univ := huniv.symm
      _ = μ.real (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ.real E + μ.real Eᶜ := measureReal_union_le E Eᶜ
  have h2 : μ.real Eᶜ ≤ C * weakBMBeta m δ := by
    calc
      μ.real Eᶜ ≤ μ.real (A₁ᶜ ∪ A₂ᶜ) := measureReal_mono hcompl_sub
      _ ≤ μ.real A₁ᶜ + μ.real A₂ᶜ := measureReal_union_le A₁ᶜ A₂ᶜ
      _ ≤ C₁ * weakBMBeta m δ + C₂ * weakBMBeta m δ := add_le_add hA₁_compl hA₂_compl
      _ = C * weakBMBeta m δ := by dsimp [C]; ring
  linarith

/-- Almost-sure asymptotic lower bound for an adapted nonnegative integrable process `ξ` satisfying
`(1 - u / (m - 1)) * ξ (m - 1) + v_proc m ≤ᵐ[μ] μ[ξ m | ℱ (m - 1)]` with `0 ≤ u`, nonnegative drift
`0 ≤ᵐ[μ] v_proc m` eventually exceeding `v₀ - ε` almost surely for every `ε > 0`, and increment
second-moment bound `∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * m ^ (1 - δ)` with `δ > 0`. -/
theorem ae_eventually_gt_div_of_condExp_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {ξ v_proc : ℕ → Ω → ℝ} {m₀ : ℕ} {u v₀ C_tilde δ : ℝ}
    (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hξ_nonneg : ∀ m ≥ m₀, 0 ≤ᵐ[μ] ξ m)
    (hu₀ : 0 ≤ u)
    (hv_nonneg : ∀ m ≥ m₀ + 1, 0 ≤ᵐ[μ] v_proc m)
    (hv_lim : ∀ ε > 0, ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, v₀ - ε < v_proc m ω)
    (hcond : ∀ m ≥ m₀ + 1,
      (fun ω ↦ (1 - u / ((m : ℝ) - 1)) * ξ (m - 1) ω + v_proc m ω) ≤ᵐ[μ]
        μ[ξ m | ℱ (m - 1)])
    (hC_tilde : 0 < C_tilde) (hδ : 0 < δ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (hsq : ∀ m ≥ m₀ + 1, ∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * (m : ℝ) ^ (1 - δ)) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ m in atTop, v₀ / (u + 1) - ε < ξ m ω / (m : ℝ) := by
  let m₁ : ℕ := max (m₀ + 1) (⌊u⌋₊ + 2)
  have hm₁_ge1 : 1 ≤ m₁ := by omega
  have hm₀_lt_m₁ : m₀ < m₁ := by omega
  have hu_lt_m₁ : u < (m₁ : ℝ) := by
    have hfl : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hm₁_ge : ((⌊u⌋₊ + 2 : ℕ) : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at hm₁_ge; linarith
  let c := weakBMWeight m₁ u
  have hS_conv := ae_exists_tendsto_inv_weakBMWeightedSum hm₀_lt_m₁
    hξ_adapt hξ_int hC_tilde hδ hsq_int hsq
  have hv_nn_all : ∀ᵐ ω ∂μ, ∀ i ≥ m₁ + 1, 0 ≤ v_proc i ω := by
    rw [ae_all_iff]; intro i
    by_cases hi : m₁ + 1 ≤ i
    · filter_upwards [hv_nonneg i (by omega)] with ω hω _ using hω
    · exact ae_of_all _ fun _ h ↦ (hi h).elim
  have hdrift_all : ∀ᵐ ω ∂μ, ∀ i ≥ m₁ + 1,
      c i * v_proc i ω ≤ c i * μ[ξ i | ℱ (i - 1)] ω - c (i - 1) * ξ (i - 1) ω := by
    rw [ae_all_iff]; intro i
    by_cases hi : m₁ + 1 ≤ i
    · have hci_pos : 0 < c i := weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ i
      have hrec : c i * (1 - u / ((i : ℝ) - 1)) = c (i - 1) :=
        weakBMWeight_mul_one_sub_div hm₁_ge1 hu_lt_m₁ hi
      filter_upwards [hcond i (by omega)] with ω hcω _
      have h2 : c i * ((1 - u / ((i : ℝ) - 1)) * ξ (i - 1) ω + v_proc i ω) ≤
          c i * μ[ξ i | ℱ (i - 1)] ω := mul_le_mul_of_nonneg_left hcω hci_pos.le
      have h3 : c i * ((1 - u / ((i : ℝ) - 1)) * ξ (i - 1) ω + v_proc i ω) =
          c (i - 1) * ξ (i - 1) ω + c i * v_proc i ω := by
        calc
          c i * ((1 - u / ((i : ℝ) - 1)) * ξ (i - 1) ω + v_proc i ω)
              = (c i * (1 - u / ((i : ℝ) - 1))) * ξ (i - 1) ω + c i * v_proc i ω := by ring
          _ = c (i - 1) * ξ (i - 1) ω + c i * v_proc i ω := by rw [hrec]
      linarith
    · exact ae_of_all _ fun _ h ↦ (hi h).elim
  have hv_rat_lim : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      ∀ᶠ i in atTop, v₀ - 1 / ((n : ℝ) + 1) < v_proc i ω :=
    ae_all_iff.mpr fun n ↦ hv_lim (1 / ((n : ℝ) + 1)) (by positivity)
  let d_seq : ℕ → ℝ := fun m ↦ (m : ℝ) * c m
  have hd_pos : ∀ m ≥ m₁ + 1, 0 < d_seq m := fun m hm ↦
    mul_pos (Nat.cast_pos.mpr (by omega)) (weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ m)
  have hd_mono : MonotoneOn d_seq (Set.Ici (m₁ + 1)) := fun m _ n _ hmn ↦
    mul_le_mul (Nat.cast_le.mpr hmn) (weakBMWeight_mono hm₁_ge1 hu₀ hu_lt_m₁ hmn)
      (weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ m).le n.cast_nonneg
  have hd_top : Tendsto d_seq atTop atTop :=
    tendsto_mul_weakBMWeight_atTop hm₁_ge1 hu₀ hu_lt_m₁
  have hcd_lim : Tendsto (fun m ↦ (∑ i ∈ Finset.Icc (m₁ + 1) m, c i) / d_seq m)
      atTop (𝓝 (1 / (u + 1))) :=
    tendsto_sum_weakBMWeight_div hm₁_ge1 hu₀ hu_lt_m₁
  filter_upwards [hξ_nonneg m₁ hm₀_lt_m₁.le, hS_conv, hv_nn_all, hdrift_all, hv_rat_lim] with
    ω hξ₁_nn hSω hv_nnω hdriftω hv_limω
  change 0 ≤ ξ m₁ ω at hξ₁_nn
  have hM_zero : Tendsto
      (fun m ↦ weakBMWeightedSum μ ℱ ξ m₁ c m ω / d_seq m) atTop (𝓝 0) := by
    simp_rw [weakBMWeightedSum_apply]
    refine tendsto_sum_div_of_tendsto_sum_div (n₀ := m₁ + 1)
      (x := fun i ↦ c i * weakBMDiff μ ℱ ξ i ω) hd_pos hd_mono hd_top ?_
    obtain ⟨L, hL⟩ := hSω
    refine ⟨L, hL.congr fun N ↦ ?_⟩
    simp only [weakBMWeightedSum_apply, d_seq]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hci_ne : c i ≠ 0 := (weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ i).ne'
    field_simp
  have hv_evω : ∀ ε > 0, ∀ᶠ i in atTop, v₀ - ε < v_proc i ω := fun ε hε ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    filter_upwards [hv_limω n] with i hi using by linarith
  have hstolz := eventually_gt_sum_mul_div_of_eventually_gt (n₀ := m₁ + 1)
    (c := c) (d := d_seq) (v := fun i ↦ v_proc i ω)
    (fun i _ ↦ (weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ i).le)
    hv_nnω hd_pos hd_top hcd_lim (by positivity) hv_evω
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hM_ev : ∀ᶠ m in atTop, -(ε / 2) < weakBMWeightedSum μ ℱ ξ m₁ c m ω / d_seq m :=
    hM_zero (Ioi_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (m₁ + 1), hM_ev, hstolz (ε / 2) hε2] with m hm hMm hAm
  have hdoob := mul_eq_add_weakBMWeightedSum_add_weakBMDrift μ ℱ ξ (by omega : m₁ ≤ m)
    (weakBMWeight_of_le (u := u) le_rfl) ω
  have hA_lb : ∑ i ∈ Finset.Icc (m₁ + 1) m, c i * v_proc i ω ≤
      weakBMDrift μ ℱ ξ m₁ c m ω := by
    rw [weakBMDrift_apply]
    exact Finset.sum_le_sum fun i hi ↦ hdriftω i (Finset.mem_Icc.mp hi).1
  have hcξ_lb : weakBMWeightedSum μ ℱ ξ m₁ c m ω +
      ∑ i ∈ Finset.Icc (m₁ + 1) m, c i * v_proc i ω ≤ c m * ξ m ω := by linarith
  have hdm_pos : 0 < d_seq m := hd_pos m hm
  have hdiv_lb : weakBMWeightedSum μ ℱ ξ m₁ c m ω / d_seq m +
      (∑ i ∈ Finset.Icc (m₁ + 1) m, c i * v_proc i ω) / d_seq m ≤ ξ m ω / (m : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hcξ_lb hdm_pos.le
    rw [add_div] at h1
    have hrhs : (c m * ξ m ω) / d_seq m = ξ m ω / (m : ℝ) := by
      dsimp only [d_seq]
      have hc_ne : c m ≠ 0 := (weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ m).ne'
      field_simp
    rwa [hrhs] at h1
  linarith [show 1 / (u + 1) * v₀ = v₀ / (u + 1) by ring]

end Papers.arxiv_2501_11077

end
