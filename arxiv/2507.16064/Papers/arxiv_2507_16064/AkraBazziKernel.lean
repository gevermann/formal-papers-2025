module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carl D. Offner, "A Best Possible General
   Form of the Master Theorem for Divide-and-Conquer Recurrences", arXiv:2507.16064,
   https://arxiv.org/abs/2507.16064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.ORegular.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Asymptotics.Theta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5: The Core of the Akra–Bazzi Argument

This module formalizes Section 5 of Offner (`arXiv:2507.16064`,
`divide_and_conquer.tex`, `sec:Akra_Bazzi_kernel`), proving:
- Existence and uniqueness of the Akra–Bazzi exponent $p \ge 0$ satisfying
  $\int_{[m, M]} t^{-p}\,d\mu(t) = 1$ (`abPhi`, `abExponent`).
- The homogeneous power-law solution $T(x) = c x^p$ for $g \equiv 0$
  (`homogeneous_rpow_solves_recurrence`).
- O-regular variation of solutions $T$ on $[x_0, \infty)$, strict positivity on $[1, \infty)$,
  and common window constants for $T$ (across full $[x/M, x]$ steps) and $g$
  (`T_pos_of_ge_one`, `T_isORegularOn`, `T_isORegular`,
  `exists_common_constants_with_ratio_m`).
- The Akra–Bazzi kernel theorem (`akra_bazzi_kernel_bounds`, `akra_bazzi_kernel`,
  `akra_bazzi_kernel_of_isORegular`, `akra_bazzi_kernel_zero`), proved via Fubini's theorem,
  multiplicative change of variables $u = t / s$, and interval splitting for both $p = 0$
  ($\|\mu\| = 1$) and $p > 0$ ($\|\mu\| > 1$).

All proofs rely solely on standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2507_16064

/-! ### 1. The Akra–Bazzi Characteristic Integral and Exponent -/

/-- The characteristic integral $\phi(p) = \int_{[m, M]} t^{-p}\,d\mu(t)$ over the closed
interval $[m, M]$ (so Dirac atoms at $m$ and $M$ are included). -/
noncomputable def abPhi (μ : Measure ℝ) (m M p : ℝ) : ℝ :=
  ∫ t in Set.Icc m M, t ^ (-p) ∂μ

/-- Definitional unfolding of `abPhi`. -/
theorem abPhi_def (μ : Measure ℝ) (m M p : ℝ) :
    abPhi μ m M p = ∫ t in Set.Icc m M, t ^ (-p) ∂μ := by rfl

private lemma abPhi_integrableOn {μ : Measure ℝ} {m M : ℝ} (p : ℝ) [IsFiniteMeasure μ]
    (hm : 0 < m) : IntegrableOn (fun t : ℝ ↦ t ^ (-p)) (Set.Icc m M) μ :=
  (ContinuousOn.rpow_const (s := Set.Icc m M) continuousOn_id fun _ ht ↦
    Or.inl (hm.trans_le ht.1).ne').integrableOn_compact isCompact_Icc

private lemma measure_Icc_toReal_eq_univ {μ : Measure ℝ} {m M : ℝ}
    (hμ_supp : μ (Set.Icc m M)ᶜ = 0) :
    (μ (Set.Icc m M)).toReal = (μ Set.univ).toReal := by
  have h := measure_add_measure_compl (s := Set.Icc m M) measurableSet_Icc (μ := μ)
  rw [hμ_supp, add_zero] at h; rw [h]

/-- Nonnegativity of `abPhi μ m M p` when `0 ≤ m`. -/
theorem abPhi_nonneg {μ : Measure ℝ} {m M p : ℝ} (hm : 0 ≤ m) : 0 ≤ abPhi μ m M p := by
  rw [abPhi_def]
  exact setIntegral_nonneg measurableSet_Icc fun _ ht ↦ Real.rpow_nonneg (hm.trans ht.1) (-p)

/-- At $p = 0$, `abPhi μ m M 0` equals the $\mu$-measure of $[m, M]$. -/
@[simp]
theorem abPhi_zero (μ : Measure ℝ) (m M : ℝ) :
    abPhi μ m M 0 = (μ (Set.Icc m M)).toReal := by
  rw [abPhi_def]; simp [Measure.real_def]

/-- Continuity of $p \mapsto \phi(p)$ on $\mathbb{R}$. -/
theorem abPhi_continuous {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m) :
    Continuous (abPhi μ m M) := by
  rw [continuous_iff_continuousAt]; intro p₀
  have hcont_on : ContinuousOn (abPhi μ m M) (Set.Icc (p₀ - 1) (p₀ + 1)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let B : ℝ := max (m ^ (1 - p₀)) (M ^ (1 - p₀))
    have hcont : Continuous (fun p : Set.Icc (p₀ - 1) (p₀ + 1) ↦
        ∫ t in Set.Icc m M, t ^ (-(p : ℝ)) ∂μ) := by
      refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ B) (fun p ↦ ?_) (fun p ↦ ?_)
        (integrable_const B) ?_
      · exact (ContinuousOn.rpow_const (s := Set.Icc m M) continuousOn_id fun _ ht ↦
          Or.inl ((zero_lt_one.trans hm).trans_le ht.1).ne').aestronglyMeasurable
          measurableSet_Icc
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have ht0 : 0 < t := (zero_lt_one.trans hm).trans_le ht.1
        have hpow_le : t ^ (-(p : ℝ)) ≤ t ^ (1 - p₀) :=
          Real.rpow_le_rpow_of_exponent_le (hm.trans_le ht.1).le (by linarith [p.2.1])
        have hle_B : t ^ (1 - p₀) ≤ B := by
          rcases le_or_gt 0 (1 - p₀) with hq | hq
          · exact (Real.rpow_le_rpow ht0.le ht.2 hq).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hm) ht.1 hq.le).trans
              (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0.le _)]
        exact hpow_le.trans hle_B
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact Continuous.rpow continuous_const (continuous_neg.comp continuous_subtype_val)
          fun _ ↦ Or.inl ((zero_lt_one.trans hm).trans_le ht.1).ne'
    rwa [show (Set.Icc (p₀ - 1) (p₀ + 1)).domRestrict (abPhi μ m M) =
        fun p : Set.Icc (p₀ - 1) (p₀ + 1) ↦ ∫ t in Set.Icc m M, t ^ (-(p : ℝ)) ∂μ from
      funext fun p ↦ abPhi_def μ m M p]
  exact hcont_on.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- Strict antitonicity of $p \mapsto \phi(p)$ on $\mathbb{R}$ when $1 < m$ and
$\mu([m, M]) > 0$. -/
theorem abPhi_strictAnti {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 0 < (μ (Set.Icc m M)).toReal) : StrictAnti (abPhi μ m M) := by
  intro p₁ p₂ hp; have hm0 : 0 < m := zero_lt_one.trans hm
  have hM0 : 0 < M := lt_of_not_ge fun hle ↦ by
    simp [Set.Icc_eq_empty (hle.trans_lt hm0).not_ge] at hμ
  let δ : ℝ := min (m ^ (-p₂)) (M ^ (-p₂)) * (m ^ (p₂ - p₁) - 1)
  have hδ_pos : 0 < δ := mul_pos (lt_min (Real.rpow_pos_of_pos hm0 _)
    (Real.rpow_pos_of_pos hM0 _)) (sub_pos.mpr (Real.one_lt_rpow hm (sub_pos.mpr hp)))
  have hpt : ∀ t ∈ Set.Icc m M, δ ≤ t ^ (-p₁) - t ^ (-p₂) := fun t ht ↦ by
    have ht0 : 0 < t := hm0.trans_le ht.1
    have hfac : t ^ (-p₁) - t ^ (-p₂) = t ^ (-p₂) * (t ^ (p₂ - p₁) - 1) := by
      rw [mul_sub, mul_one, ← Real.rpow_add ht0, show -p₂ + (p₂ - p₁) = -p₁ by ring]
    have ht_pow1 : min (m ^ (-p₂)) (M ^ (-p₂)) ≤ t ^ (-p₂) := by
      rcases le_or_gt 0 (-p₂) with hq | hq
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow hm0.le ht.1 hq)
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos ht0 ht.2 hq.le)
    rw [hfac]
    exact mul_le_mul ht_pow1 (sub_le_sub_right (Real.rpow_le_rpow hm0.le ht.1
      (sub_pos.mpr hp).le) 1) (sub_nonneg.mpr (Real.one_lt_rpow hm (sub_pos.mpr hp)).le)
      (Real.rpow_nonneg ht0.le _)
  have hconst_le : ∫ _ in Set.Icc m M, δ ∂μ ≤
      ∫ t in Set.Icc m M, (t ^ (-p₁) - t ^ (-p₂)) ∂μ :=
    setIntegral_mono_on integrableOn_const
      ((abPhi_integrableOn p₁ hm0).sub (abPhi_integrableOn p₂ hm0)) measurableSet_Icc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm _ δ,
    integral_sub (abPhi_integrableOn p₁ hm0) (abPhi_integrableOn p₂ hm0),
    ← abPhi_def, ← abPhi_def] at hconst_le
  linarith [mul_pos hδ_pos hμ]

/-- Limit $\lim_{p \to \infty} \phi(p) = 0$ when $1 < m$. -/
theorem abPhi_tendsto_zero {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m) :
    Tendsto (abPhi μ m M) atTop (𝓝 0) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have h_upper : Tendsto (fun p : ℝ ↦ m ^ (-p) * (μ (Set.Icc m M)).toReal) atTop (𝓝 0) := by
    have hrw : (fun p : ℝ ↦ m ^ (-p) * (μ (Set.Icc m M)).toReal) =
        fun p : ℝ ↦ Real.exp (-p * Real.log m) * (μ (Set.Icc m M)).toReal :=
      funext fun p ↦ by rw [Real.rpow_def_of_pos hm0, mul_comm (Real.log m) (-p)]
    rw [hrw]; simpa using (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const
      (Real.log_pos hm) tendsto_neg_atTop_atBot)).mul_const (μ (Set.Icc m M)).toReal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ abPhi_nonneg hm0.le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
  rw [abPhi_def]
  have hmono : ∫ t in Set.Icc m M, t ^ (-p) ∂μ ≤ ∫ _ in Set.Icc m M, m ^ (-p) ∂μ :=
    setIntegral_mono_on (abPhi_integrableOn p hm0) integrableOn_const measurableSet_Icc
      fun _ ht ↦ Real.rpow_le_rpow_of_nonpos hm0 ht.1 (neg_nonpos.mpr hp)
  simpa [Measure.real_def, mul_comm] using hmono

/-- Existence of $p \ge 0$ satisfying $\phi(p) = 1$. -/
theorem exists_abPhi_eq_one {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 1 ≤ (μ (Set.Icc m M)).toReal) : ∃ p : ℝ, 0 ≤ p ∧ abPhi μ m M p = 1 := by
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp
    ((abPhi_tendsto_zero (μ := μ) (M := M) hm).eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨p, hp_mem, hp_eq⟩ := intermediate_value_Icc' (zero_le_one.trans (le_max_left 1 P₀))
    (abPhi_continuous (μ := μ) (M := M) hm).continuousOn
    ⟨(hP₀ (max 1 P₀) (le_max_right 1 P₀)).le, by simpa using hμ⟩
  exact ⟨p, hp_mem.1, hp_eq⟩

/-- The Akra–Bazzi exponent $p \ge 0$ solving $\int_{[m, M]} t^{-p}\,d\mu(t) = 1$. -/
noncomputable def abExponent (μ : Measure ℝ) (m M : ℝ) : ℝ :=
  sInf {p : ℝ | 0 ≤ p ∧ abPhi μ m M p = 1}

/-- Definitional unfolding of `abExponent`. -/
theorem abExponent_def (μ : Measure ℝ) (m M : ℝ) :
    abExponent μ m M = sInf {p : ℝ | 0 ≤ p ∧ abPhi μ m M p = 1} := by rfl

/-- Specification of `abExponent`: $p \ge 0$ and $\phi(p) = 1$. -/
theorem abExponent_spec {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 1 ≤ (μ (Set.Icc m M)).toReal) :
    0 ≤ abExponent μ m M ∧ abPhi μ m M (abExponent μ m M) = 1 := by
  obtain ⟨p₀, hp₀_nn, hp₀_eq⟩ := exists_abPhi_eq_one hm hμ
  have hstrict := abPhi_strictAnti (μ := μ) (M := M) hm (lt_of_lt_of_le zero_lt_one hμ)
  have hset : {p : ℝ | 0 ≤ p ∧ abPhi μ m M p = 1} = {p₀} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hp ↦ hstrict.injective (hp.2.trans hp₀_eq.symm), fun h ↦ h ▸ ⟨hp₀_nn, hp₀_eq⟩⟩
  rw [abExponent_def, hset, csInf_singleton]; exact ⟨hp₀_nn, hp₀_eq⟩

/-- Nonnegativity of `abExponent`. -/
theorem abExponent_nonneg {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 1 ≤ (μ (Set.Icc m M)).toReal) : 0 ≤ abExponent μ m M :=
  (abExponent_spec hm hμ).1

/-- Characteristic equation $\phi(\mathrm{abExponent}) = 1$. -/
theorem abPhi_abExponent {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 1 ≤ (μ (Set.Icc m M)).toReal) : abPhi μ m M (abExponent μ m M) = 1 :=
  (abExponent_spec hm hμ).2

/-- Uniqueness of the solution $p \in \mathbb{R}$ to $\phi(p) = 1$. -/
theorem abExponent_unique {μ : Measure ℝ} {m M p : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 1 ≤ (μ (Set.Icc m M)).toReal) (hp : abPhi μ m M p = 1) :
    p = abExponent μ m M :=
  (abPhi_strictAnti hm (lt_of_lt_of_le zero_lt_one hμ)).injective
    (hp.trans (abPhi_abExponent hm hμ).symm)

/-- Strict positivity equivalence: $p > 0$ if and only if $\mu([m, M]) > 1$. -/
theorem abExponent_pos_iff {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 1 ≤ (μ (Set.Icc m M)).toReal) :
    0 < abExponent μ m M ↔ 1 < (μ (Set.Icc m M)).toReal := by
  have hstrict := abPhi_strictAnti (μ := μ) (M := M) hm (lt_of_lt_of_le zero_lt_one hμ)
  have h0_nn := abExponent_nonneg hm hμ; have hphi := abPhi_abExponent hm hμ
  refine ⟨fun hp ↦ by simpa [abPhi_zero, hphi] using hstrict hp, fun hgt ↦ ?_⟩
  exact lt_of_le_of_ne h0_nn fun hz ↦ by
    have h1 : abPhi μ m M 0 = 1 := hz ▸ hphi
    simp only [abPhi_zero] at h1; linarith

/-- Boundary characterization: $p = 0$ if and only if $\mu([m, M]) = 1$. -/
theorem abExponent_eq_zero_iff {μ : Measure ℝ} {m M : ℝ} [IsFiniteMeasure μ] (hm : 1 < m)
    (hμ : 1 ≤ (μ (Set.Icc m M)).toReal) :
    abExponent μ m M = 0 ↔ (μ (Set.Icc m M)).toReal = 1 := by
  have h0 := abExponent_nonneg hm hμ; have hp := abExponent_pos_iff hm hμ
  exact ⟨fun hz ↦ le_antisymm (not_lt.mp (mt hp.mpr (by rw [hz]; exact lt_irrefl 0))) hμ,
    fun he ↦ le_antisymm (not_lt.mp (mt hp.mp (by rw [he]; exact lt_irrefl 1))) h0⟩

/-! ### 2. Homogeneous Power-Law Solution ($g \equiv 0$) -/

/-- When $g \equiv 0$ and $\phi(p) = 1$, every function $T(x) = c x^p$ solves the homogeneous
recurrence $T(x) = \int_{[m, M]} T(x / t)\,d\mu(t)$ for all $x > 0$. -/
theorem homogeneous_rpow_solves_recurrence {μ : Measure ℝ} {m M p c x : ℝ}
    (hm : 0 < m) (hp : abPhi μ m M p = 1) (hx : 0 < x) :
    c * x ^ p = ∫ t in Set.Icc m M, c * (x / t) ^ p ∂μ := by
  have hcongr : EqOn (fun t : ℝ ↦ c * (x / t) ^ p) (fun t : ℝ ↦ (c * x ^ p) * t ^ (-p))
      (Set.Icc m M) := fun t ht ↦ by
    have ht0 : 0 < t := hm.trans_le ht.1
    dsimp only; rw [Real.div_rpow hx.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul, ← abPhi_def, hp,
    mul_one]

/-! ### 3. O-Regular Variation of $T$ and Common Window Constants -/

private lemma integrableOn_T_div {μ : Measure ℝ} {m M X : ℝ} {T : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 0 < m) (hmM : m ≤ M) (hT_meas : Measurable T)
    (hT_bd : ∃ B : ℝ, ∀ u ∈ Set.Icc 1 X, |T u| ≤ B)
    {x : ℝ} (hx_low : 1 ≤ x / M) (hx_up : x / m ≤ X) :
    IntegrableOn (fun t ↦ T (x / t)) (Set.Icc m M) μ := by
  obtain ⟨B, hB⟩ := hT_bd
  have hx_pos : 0 < x := by have := (le_div_iff₀ (hm.trans_le hmM)).mp hx_low; linarith
  refine Integrable.of_bound
    (hT_meas.comp (measurable_const.div measurable_id)).aestronglyMeasurable B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : 0 < t := hm.trans_le ht.1; rw [Real.norm_eq_abs]
  exact hB (x / t) ⟨hx_low.trans (div_le_div_of_nonneg_left hx_pos.le ht0 ht.2),
    (div_le_div_of_nonneg_left hx_pos.le hm ht.1).trans hx_up⟩

private lemma T_bdd_on_dyadic_step {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_nonneg : ∀ x ≥ x₀, 0 ≤ g x)
    (hg_bdd : ∀ b ≥ x₀, BddAbove (g '' Set.Icc x₀ b)) (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    ∀ k : ℕ, ∃ γ₀ B : ℝ, 0 < γ₀ ∧ γ₀ ≤ B ∧
      ∀ x ∈ Set.Icc 1 (x₀ * m ^ (k + 1)), γ₀ ≤ T x ∧ T x ≤ B := by
  obtain ⟨γ₀, γ₁, hγ₀, hγ₀₁, hγ_bd⟩ := hT_bd
  have hm0 : 0 < m := zero_lt_one.trans hm; have hM0 : 0 < M := hm0.trans_le hmM
  have hx₀_pos : 0 < x₀ := hM0.trans hx₀
  have hμ_Icc : 1 ≤ (μ (Set.Icc m M)).toReal := by rwa [measure_Icc_toReal_eq_univ hμ_supp]
  intro k; induction k with
  | zero => exact ⟨γ₀, γ₁, hγ₀, hγ₀₁, fun x hx ↦ hγ_bd x (by simpa [pow_one, mul_comm] using hx)⟩
  | succ k ih =>
    obtain ⟨γ₀', B_k, hγ₀', hγB_k, hIH⟩ := ih
    obtain ⟨G_k, hG_k⟩ := hg_bdd (x₀ * m ^ (k + 2))
      (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm.le))
    refine ⟨γ₀', max B_k (B_k * (μ (Set.Icc m M)).toReal + max 0 G_k), hγ₀',
      hγB_k.trans (le_max_left _ _), fun x hx ↦ ?_⟩
    by_cases hle : x ≤ x₀ * m ^ (k + 1)
    · exact ⟨(hIH x ⟨hx.1, hle⟩).1, (hIH x ⟨hx.1, hle⟩).2.trans (le_max_left _ _)⟩
    · have hx_x₀ : x₀ ≤ x :=
        (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm.le)).trans (lt_of_not_ge hle).le
      have hx_div_low : 1 ≤ x / M := (le_div_iff₀ hM0).mpr (by linarith)
      have hx_div_up : x / m ≤ x₀ * m ^ (k + 1) :=
        (div_le_iff₀ hm0).mpr (hx.2.trans_eq (by rw [pow_succ, mul_assoc]))
      have hint : IntegrableOn (fun t ↦ T (x / t)) (Set.Icc m M) μ :=
        integrableOn_T_div hm0 hmM hT_meas
          ⟨B_k, fun u hu ↦ (abs_of_nonneg (hγ₀'.le.trans (hIH u hu).1)).symm ▸ (hIH u hu).2⟩
          hx_div_low hx_div_up
      have hmem : ∀ t ∈ Set.Icc m M, x / t ∈ Set.Icc 1 (x₀ * m ^ (k + 1)) := fun t ht ↦
        ⟨hx_div_low.trans (div_le_div_of_nonneg_left (hx₀_pos.le.trans hx_x₀)
          (hm0.trans_le ht.1) ht.2),
          (div_le_div_of_nonneg_left (hx₀_pos.le.trans hx_x₀) hm0 ht.1).trans hx_div_up⟩
      have hlow_int := setIntegral_mono_on integrableOn_const hint measurableSet_Icc
        fun t ht ↦ (hIH (x / t) (hmem t ht)).1
      have hup_int := setIntegral_mono_on hint integrableOn_const measurableSet_Icc
        fun t ht ↦ (hIH (x / t) (hmem t ht)).2
      simp only [setIntegral_const, smul_eq_mul, Measure.real_def] at hlow_int hup_int
      have hgx_le : g x ≤ max 0 G_k :=
        (hG_k (mem_image_of_mem g ⟨hx_x₀, hx.2⟩)).trans (le_max_right 0 G_k)
      rw [hrec x hx_x₀]
      exact ⟨by linarith [le_mul_of_one_le_right hγ₀'.le hμ_Icc, hg_nonneg x hx_x₀],
        by linarith [le_max_right B_k (B_k * (μ (Set.Icc m M)).toReal + max 0 G_k)]⟩

private lemma T_bdd_on_Icc_of_nonneg {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_nonneg : ∀ x ≥ x₀, 0 ≤ g x)
    (hg_bdd : ∀ b ≥ x₀, BddAbove (g '' Set.Icc x₀ b)) (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x)
    (X : ℝ) : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x ∈ Set.Icc 1 X, a ≤ T x ∧ T x ≤ b := by
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max 1 X / x₀) hm
  have hX_le : X ≤ x₀ * m ^ (k + 1) := by
    have hk1 := hk.trans_le (pow_le_pow_right₀ hm.le (Nat.le_succ k))
    rw [div_lt_iff₀ hx₀_pos, mul_comm] at hk1; exact (le_max_right 1 X).trans hk1.le
  obtain ⟨a, b, ha, hab, hbd⟩ :=
    T_bdd_on_dyadic_step hm hmM hμ_supp hμ_ge hx₀ hg_nonneg hg_bdd hT_meas hT_bd hrec k
  exact ⟨a, b, ha, hab, fun x hx ↦ hbd x ⟨hx.1, hx.2.trans hX_le⟩⟩

/-- Strict positivity $T(x) > 0$ for all $x \ge 1$. -/
theorem T_pos_of_ge_one {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_or : Asymptotics.IsORegularOn g x₀)
    (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    ∀ x ≥ 1, 0 < T x := by
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀)
  intro x hx
  obtain ⟨a, _, ha, _, hbd⟩ := T_bdd_on_Icc_of_nonneg hm hmM hμ_supp hμ_ge hx₀
    (fun y hy ↦ hg_or.nonneg hy) (fun _ _ ↦ hg_or.bddAbove_Icc le_rfl hx₀_pos)
    hT_meas hT_bd hrec x
  exact ha.trans_le (hbd x ⟨hx, le_rfl⟩).1

private lemma Icc_ratio_bounds {T : ℝ → ℝ} {S : Set ℝ} {γ₀ γ₁ : ℝ}
    (hγ₀ : 0 < γ₀) (hγ₀₁ : γ₀ ≤ γ₁) (hbd : ∀ x ∈ S, γ₀ ≤ T x ∧ T x ≤ γ₁) :
    ∀ u ∈ S, ∀ v ∈ S, (γ₀ / γ₁) * T u ≤ T v ∧ T v ≤ (γ₁ / γ₀) * T u := by
  intro u hu v hv
  have hγ₁ : 0 < γ₁ := hγ₀.trans_le hγ₀₁
  have h1 := mul_le_mul_of_nonneg_left (hbd u hu).2 (div_pos hγ₀ hγ₁).le
  have h2 := mul_le_mul_of_nonneg_left (hbd u hu).1 (div_pos hγ₁ hγ₀).le
  rw [div_mul_cancel₀ γ₀ hγ₁.ne'] at h1; rw [div_mul_cancel₀ γ₁ hγ₀.ne'] at h2
  exact ⟨h1.trans (hbd v hv).1, (hbd v hv).2.trans h2⟩

private lemma T_window_step_lemma {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_or : Asymptotics.IsORegularOn g x₀)
    (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ C₀ ≤ 1 ∧ 1 ≤ C₁ ∧
      (∀ x > x₀, ∀ y ≥ x₀, x / m ≤ y → y ≤ x → C₀ * T x ≤ T y ∧ T y ≤ C₁ * T x) := by
  obtain ⟨γ₀, γ₁, hγ₀, hγ₀₁, hγ_bd⟩ := hT_bd
  obtain ⟨A_g, B_g, hA_g, _, _, hg_bd⟩ := hg_or.exists_bounds_for_c hm
  have hm0 : 0 < m := zero_lt_one.trans hm; have hM0 : 0 < M := hm0.trans_le hmM
  have hx₀_pos : 0 < x₀ := hM0.trans hx₀
  let C₀ : ℝ := min (γ₀ / γ₁) A_g; let C₁ : ℝ := max (γ₁ / γ₀) B_g
  have hT_pos := T_pos_of_ge_one hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas
    ⟨γ₀, γ₁, hγ₀, hγ₀₁, hγ_bd⟩ hrec
  have hT_loc := T_bdd_on_Icc_of_nonneg hm hmM hμ_supp hμ_ge hx₀ (fun y hy ↦ hg_or.nonneg hy)
    (fun _ _ ↦ hg_or.bddAbove_Icc le_rfl hx₀_pos) hT_meas ⟨γ₀, γ₁, hγ₀, hγ₀₁, hγ_bd⟩ hrec
  have h_base : ∀ u ∈ Set.Icc 1 (m * x₀), ∀ v ∈ Set.Icc 1 (m * x₀),
      C₀ * T u ≤ T v ∧ T v ≤ C₁ * T u := fun u hu v hv ↦ by
    have h := Icc_ratio_bounds hγ₀ hγ₀₁ hγ_bd u hu v hv
    have hTu : 0 ≤ T u := hγ₀.le.trans (hγ_bd u hu).1
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hTu).trans h.1,
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hTu)⟩
  have h_ind : ∀ j : ℕ, ∀ u ∈ Set.Icc 1 (x₀ * m ^ (j + 1)),
      ∀ v ∈ Set.Icc 1 (x₀ * m ^ (j + 1)), u / m ≤ v → v ≤ u →
      C₀ * T u ≤ T v ∧ T v ≤ C₁ * T u := by
    intro j; induction j with
    | zero =>
      exact fun u hu v hv _ _ ↦ h_base u (by simpa [pow_one, mul_comm] using hu)
        v (by simpa [pow_one, mul_comm] using hv)
    | succ j ih =>
      intro u hu v hv huv hvu
      by_cases hu_le : u ≤ x₀ * m ^ (j + 1)
      · exact ih u ⟨hu.1, hu_le⟩ v ⟨hv.1, hvu.trans hu_le⟩ huv hvu
      · have hu_gt : x₀ * m ^ (j + 1) < u := lt_of_not_ge hu_le
        have hu_x₀ : x₀ < u :=
          (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm.le)).trans_lt hu_gt
        have hv_x₀ : x₀ < v := by
          have hs : x₀ * m ^ j < u / m := (lt_div_iff₀ hm0).mpr
            ((by rw [pow_succ, mul_assoc] : x₀ * m ^ j * m = x₀ * m ^ (j + 1)).symm ▸ hu_gt)
          exact (le_mul_of_one_le_right hx₀_pos.le (one_le_pow₀ hm.le)).trans_lt (hs.trans_le huv)
        obtain ⟨_, b_j, _, _, hb_j⟩ := hT_loc (x₀ * m ^ (j + 1))
        have hT_abs : ∃ B : ℝ, ∀ w ∈ Set.Icc 1 (x₀ * m ^ (j + 1)), |T w| ≤ B :=
          ⟨b_j, fun w hw ↦ (abs_of_nonneg (hT_pos w hw.1).le).symm ▸ (hb_j w hw).2⟩
        have hu_low : 1 ≤ u / M := (le_div_iff₀ hM0).mpr (by linarith)
        have hv_low : 1 ≤ v / M := (le_div_iff₀ hM0).mpr (by linarith)
        have hu_up : u / m ≤ x₀ * m ^ (j + 1) :=
          (div_le_iff₀ hm0).mpr (hu.2.trans_eq (by rw [pow_succ, mul_assoc]))
        have hv_up : v / m ≤ x₀ * m ^ (j + 1) :=
          (div_le_div_of_nonneg_right hvu hm0.le).trans hu_up
        have hdiv : ∀ {z : ℝ}, 0 ≤ z → 1 ≤ z / M → z / m ≤ x₀ * m ^ (j + 1) →
            ∀ t ∈ Set.Icc m M, z / t ∈ Set.Icc 1 (x₀ * m ^ (j + 1)) := fun hz hzl hzu t ht ↦
          ⟨hzl.trans (div_le_div_of_nonneg_left hz (hm0.trans_le ht.1) ht.2),
            (div_le_div_of_nonneg_left hz hm0 ht.1).trans hzu⟩
        have hpt_T : ∀ t ∈ Set.Icc m M,
            C₀ * T (u / t) ≤ T (v / t) ∧ T (v / t) ≤ C₁ * T (u / t) := fun t ht ↦
          ih (u / t) (hdiv (hx₀_pos.le.trans hu_x₀.le) hu_low hu_up t ht)
            (v / t) (hdiv (hx₀_pos.le.trans hv_x₀.le) hv_low hv_up t ht)
            (by rw [div_div, mul_comm t m, ← div_div]
                exact div_le_div_of_nonneg_right huv (hm0.trans_le ht.1).le)
            (div_le_div_of_nonneg_right hvu (hm0.trans_le ht.1).le)
        have hint_u := integrableOn_T_div (μ := μ) hm0 hmM hT_meas hT_abs hu_low hu_up
        have hint_v := integrableOn_T_div (μ := μ) hm0 hmM hT_meas hT_abs hv_low hv_up
        have hlow := setIntegral_mono_on (hint_u.const_mul C₀) hint_v measurableSet_Icc
          fun t ht ↦ (hpt_T t ht).1
        have hup := setIntegral_mono_on hint_v (hint_u.const_mul C₁) measurableSet_Icc
          fun t ht ↦ (hpt_T t ht).2
        rw [integral_const_mul] at hlow hup
        have hg_uv := hg_bd u hu_x₀ v hv_x₀.le huv hvu; have hgu := hg_or.nonneg hu_x₀.le
        rw [hrec u hu_x₀.le, hrec v hv_x₀.le]
        exact ⟨by linarith [(mul_le_mul_of_nonneg_right (min_le_right (γ₀ / γ₁) A_g)
            hgu).trans hg_uv.1],
          by linarith [hg_uv.2.trans (mul_le_mul_of_nonneg_right
            (le_max_right (γ₁ / γ₀) B_g) hgu)]⟩
  refine ⟨C₀, C₁, lt_min (div_pos hγ₀ (hγ₀.trans_le hγ₀₁)) hA_g,
    (min_le_left _ _).trans ((div_le_one (hγ₀.trans_le hγ₀₁)).mpr hγ₀₁),
    ((one_le_div hγ₀).mpr hγ₀₁).trans (le_max_left _ _), fun x hx y hy hlow hup ↦ ?_⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (x / x₀) hm
  have hx_le : x ≤ x₀ * m ^ (j + 1) := by
    have hj1 := hj.trans_le (pow_le_pow_right₀ hm.le (Nat.le_succ j))
    rw [div_lt_iff₀ hx₀_pos, mul_comm] at hj1; exact hj1.le
  have hx₀_ge1 : 1 ≤ x₀ := hm.le.trans (hmM.trans_lt hx₀).le
  exact h_ind j x ⟨hx₀_ge1.trans hx.le, hx_le⟩ y ⟨hx₀_ge1.trans hy, hup.trans hx_le⟩ hlow hup

/-- `T_in_OR_lemma`: Any solution $T$ satisfying the recurrence and boundedness hypotheses
is O-regularly varying on $[x_0, \infty)$. -/
theorem T_isORegularOn {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_or : Asymptotics.IsORegularOn g x₀)
    (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    Asymptotics.IsORegularOn T x₀ := by
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀)
  have hx₀_ge1 : 1 ≤ x₀ := hm.le.trans (hmM.trans_lt hx₀).le
  have hT_pos := T_pos_of_ge_one hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas hT_bd hrec
  obtain ⟨C₀, C₁, hC₀, hC₀1, h1C₁, hT_win⟩ :=
    T_window_step_lemma hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas hT_bd hrec
  exact ⟨hx₀_pos.le, fun x hx ↦ (hT_pos x (hx₀_ge1.trans hx)).le,
    C₀, C₁, m, hC₀, hC₀1, h1C₁, hm, hT_win⟩

/-- Any solution $T$ satisfying the hypotheses of `T_isORegularOn` belongs to the
global class `Asymptotics.IsORegular T`. -/
theorem T_isORegular {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_or : Asymptotics.IsORegularOn g x₀)
    (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    Asymptotics.IsORegular T :=
  ⟨eventually_atTop.mpr ⟨1, fun x hx ↦ T_pos_of_ge_one hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas
      hT_bd hrec x hx⟩,
    x₀, (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀),
    T_isORegularOn hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas hT_bd hrec⟩

/-- Common-constants corollary with full $[x / M, x]$ step coverage: there exist
$0 < C_0 \le 1 \le C_1$ valid simultaneously for $T$ (on $[x / m, x]$ and $[x / M, x]$ for all
$x \ge x_0$, including when $x / M \le y < x_0$ by stepping through $x_0$) and for $g$ on
$[x_0, \infty)$ with ratio $m$. -/
theorem exists_common_constants_with_ratio_m {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_or : Asymptotics.IsORegularOn g x₀)
    (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ C₀ ≤ 1 ∧ 1 ≤ C₁ ∧
      (∀ x ≥ x₀, ∀ y ∈ Set.Icc (x / m) x, C₀ * T x ≤ T y ∧ T y ≤ C₁ * T x) ∧
      (∀ x ≥ x₀, ∀ y ∈ Set.Icc (x / M) x, C₀ * T x ≤ T y ∧ T y ≤ C₁ * T x) ∧
      (∀ x > x₀, ∀ y ≥ x₀, x / m ≤ y → y ≤ x → C₀ * g x ≤ g y ∧ g y ≤ C₁ * g x) := by
  have hm0 : 0 < m := zero_lt_one.trans hm; have hM0 : 0 < M := hm0.trans_le hmM
  have hM1 : 1 < M := hm.trans_le hmM; have hx₀_pos : 0 < x₀ := hM0.trans hx₀
  have hx₀_ge1 : 1 ≤ x₀ := hM1.le.trans hx₀.le
  have hT_or := T_isORegularOn hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas hT_bd hrec
  obtain ⟨A_M, B_M, hA_M, _, _, hT_M⟩ := hT_or.exists_bounds_for_c hM1
  obtain ⟨A_g, B_g, hA_g, hA_g1, h1B_g, hg_m⟩ := hg_or.exists_bounds_for_c hm
  obtain ⟨γ₀, γ₁, hγ₀, hγ₀₁, hγ_bd⟩ := hT_bd
  let Γ₀ := γ₀ / γ₁; let Γ₁ := γ₁ / γ₀
  have hΓ₀ : 0 < Γ₀ := div_pos hγ₀ (hγ₀.trans_le hγ₀₁)
  have hΓ₁ : 1 ≤ Γ₁ := (one_le_div hγ₀).mpr hγ₀₁
  let C₀ := min A_g (min Γ₀ (min A_M (Γ₀ * A_M)))
  let C₁ := max B_g (max Γ₁ (max B_M (Γ₁ * B_M)))
  have h_base := Icc_ratio_bounds hγ₀ hγ₀₁ hγ_bd
  have hT_full : ∀ x ≥ x₀, ∀ y ∈ Set.Icc (x / M) x, C₀ * T x ≤ T y ∧ T y ≤ C₁ * T x := by
    intro x hx y hy; have hTx := hT_or.nonneg hx
    have hy1 : 1 ≤ y :=
      ((one_le_div hM0).mpr hx₀.le).trans ((div_le_div_of_nonneg_right hx hM0.le).trans hy.1)
    by_cases hx_le : x ≤ m * x₀
    · have hxy := h_base x ⟨hx₀_ge1.trans hx, hx_le⟩ y ⟨hy1, hy.2.trans hx_le⟩
      exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          hTx).trans hxy.1,
        hxy.2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hTx)⟩
    · have hx_gt : x₀ < x := (lt_mul_of_one_lt_left hx₀_pos hm).trans (lt_of_not_ge hx_le)
      by_cases hy_x₀ : x₀ ≤ y
      · have hxy := hT_M x hx_gt y hy_x₀ hy.1 hy.2
        exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))) hTx).trans hxy.1,
          hxy.2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
            ((le_max_right _ _).trans (le_max_right _ _))) hTx)⟩
      · have hy_lt : y < x₀ := lt_of_not_ge hy_x₀
        have hs1 := hT_M x hx_gt x₀ le_rfl (hy.1.trans hy_lt.le) hx_gt.le
        have hs2 := h_base x₀ ⟨hx₀_ge1, le_mul_of_one_le_left hx₀_pos.le hm.le⟩
          y ⟨hy1, hy_lt.le.trans (le_mul_of_one_le_left hx₀_pos.le hm.le)⟩
        exact ⟨(mul_le_mul_of_nonneg_right ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_right _ _))) hTx).trans
            (by nlinarith [hs1.1, hs2.1, hΓ₀]),
          (by nlinarith [hs1.2, hs2.2, hΓ₁] : T y ≤ (Γ₁ * B_M) * T x).trans
            (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
              ((le_max_right _ _).trans (le_max_right _ _))) hTx)⟩
  refine ⟨C₀, C₁, lt_min hA_g (lt_min hΓ₀ (lt_min hA_M (mul_pos hΓ₀ hA_M))),
    (min_le_left _ _).trans hA_g1, h1B_g.trans (le_max_left _ _),
    fun x hx y hy ↦ hT_full x hx y
      ⟨(div_le_div_of_nonneg_left (hx₀_pos.le.trans hx) hm0 hmM).trans hy.1, hy.2⟩,
    hT_full, fun x hx y hy hlow hup ↦ ?_⟩
  have hgx := hg_m x hx y hy hlow hup
  exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (hg_or.nonneg hx.le)).trans hgx.1,
    hgx.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg_or.nonneg hx.le))⟩

/-! ### 4. The Akra–Bazzi Kernel Theorem -/

/-- Equivalence between the $t^{-p - 1} g(t)$ and $t^{-p} g(t) / t$ forms of the kernel
integral on intervals $[a, b] \subseteq (0, \infty)$. -/
theorem intervalIntegral_rpow_sub_one_mul_eq_div (g : ℝ → ℝ) {a b p : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t ^ (-p - 1) * g t = ∫ t in a..b, t ^ (-p) * g t / t := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht; have ht0 : 0 < t := ha.trans_le ht.1
  rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_neg_one]; ring

private lemma continuousOn_s_rpow_mul_div {φ : ℝ → ℝ} {a x p m M : ℝ}
    (hφ : IntegrableOn φ (Set.Icc 1 x) volume) (hx1 : 1 ≤ x) (ha1 : 1 ≤ a) (hax : a ≤ x)
    (hm : 1 < m) (haM : 1 ≤ a / M) :
    ContinuousOn (fun s : ℝ ↦ s ^ (-p) * ∫ u in (a / s)..a, φ u) (Set.Icc m M) := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hprim : ContinuousOn (fun b : ℝ ↦ ∫ u in a..b, φ u) (Set.Icc 1 x) :=
    Set.uIcc_of_le hx1 ▸ intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx1).mpr (hφ.mono_set Ioc_subset_Icc_self))
      (Set.uIcc_of_le hx1 ▸ ⟨ha1, hax⟩)
  have hdiv_cont : ContinuousOn (fun s : ℝ ↦ a / s) (Set.Icc m M) :=
    continuousOn_const.div continuousOn_id fun s hs ↦ (hm0.trans_le hs.1).ne'
  have hmaps : MapsTo (fun s : ℝ ↦ a / s) (Set.Icc m M) (Set.Icc 1 x) := fun s hs ↦
    ⟨haM.trans (div_le_div_of_nonneg_left (zero_le_one.trans ha1) (hm0.trans_le hs.1) hs.2),
      (div_le_self (zero_le_one.trans ha1) (hm.le.trans hs.1)).trans hax⟩
  exact (ContinuousOn.rpow_const (s := Set.Icc m M) continuousOn_id fun _ hs ↦
    Or.inl (hm0.trans_le hs.1).ne').mul
    ((hprim.comp hdiv_cont hmaps).neg.congr fun s _ ↦ by rw [intervalIntegral.integral_symm]; rfl)

private lemma integrableOn_rpow_mul_T_Icc {T : ℝ → ℝ} {x p : ℝ} (hT_meas : Measurable T)
    (hT_bd : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ u ∈ Set.Icc 1 x, a ≤ T u ∧ T u ≤ b) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1) * T u) (Set.Icc 1 x) volume := by
  obtain ⟨a, b, ha, _, hbd⟩ := hT_bd
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    ((measurable_id.pow_const (-p - 1)).mul hT_meas).aestronglyMeasurable
    (max 1 (x ^ (-p - 1)) * b) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu0 : 0 < u := zero_lt_one.trans_le hu.1; have hTu : 0 ≤ T u := ha.le.trans (hbd u hu).1
  have hpow : u ^ (-p - 1) ≤ max 1 (x ^ (-p - 1)) := by
    rcases le_or_gt 0 (-p - 1) with hq | hq
    · exact (Real.rpow_le_rpow hu0.le hu.2 hq).trans (le_max_right _ _)
    · exact ((Real.rpow_le_rpow_of_nonpos zero_lt_one hu.1 hq.le).trans (by simp)).trans
        (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) hTu)]
  exact mul_le_mul hpow (hbd u hu).2 hTu (le_trans zero_le_one (le_max_left _ _))

private lemma intervalIntegrable_rpow_mul_T_sub {T : ℝ → ℝ} {x p a b : ℝ}
    (hφ : IntegrableOn (fun u : ℝ ↦ u ^ (-p - 1) * T u) (Set.Icc 1 x) volume)
    (ha : a ∈ Set.Icc 1 x) (hb : b ∈ Set.Icc 1 x) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ (-p - 1) * T u) volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hφ.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)))
  · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hba).mpr
      (hφ.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hb.1 ha.2)))).symm

private lemma rpow_intervalIntegral_bounds {p m M s x : ℝ} (hp : 0 ≤ p) (hm : 1 < m)
    (hmM : m ≤ M) (hs : s ∈ Set.Icc m M) (hx : 0 < x) :
    let K₀ : ℝ := if p = 0 then Real.log m else (m ^ p - 1) / p
    let K₁ : ℝ := if p = 0 then Real.log M else (M ^ p - 1) / p
    0 < K₀ ∧ K₀ ≤ K₁ ∧
      x ^ (-p) * K₀ ≤ ∫ u in (x / s)..x, u ^ (-p - 1) ∧
      ∫ u in (x / s)..x, u ^ (-p - 1) ≤ x ^ (-p) * K₁ := by
  have hm0 : 0 < m := zero_lt_one.trans hm; have hs0 : 0 < s := hm0.trans_le hs.1
  have hxs0 : 0 < x / s := div_pos hx hs0
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp only [↓reduceIte, neg_zero, Real.rpow_zero, one_mul, zero_sub]
    have hint : ∫ u in (x / s)..x, u ^ (-1 : ℝ) = Real.log s := by
      have hcongr : (fun u : ℝ ↦ u ^ (-1 : ℝ)) = fun u : ℝ ↦ u⁻¹ := by
        ext u; simp [Real.rpow_neg_one]
      rw [hcongr, integral_inv_of_pos hxs0 hx, div_div_eq_mul_div, mul_div_cancel_left₀ s hx.ne']
    rw [hint]
    exact ⟨Real.log_pos hm, Real.log_le_log hm0 hmM, Real.log_le_log hm0 hs.1,
      Real.log_le_log hs0 hs.2⟩
  · have hp_ne : p ≠ 0 := hp_pos.ne'; simp only [hp_ne, ↓reduceIte]
    have hint : ∫ u in (x / s)..x, u ^ (-p - 1) = x ^ (-p) * ((s ^ p - 1) / p) := by
      have hzero : (0 : ℝ) ∉ Set.uIcc (x / s) x := by
        rw [Set.uIcc_of_le (div_le_self hx.le (hm.le.trans hs.1))]
        exact fun h0 ↦ absurd h0.1 hxs0.not_ge
      rw [integral_rpow (Or.inr ⟨by linarith, hzero⟩), show (-p - 1 + 1 : ℝ) = -p by ring,
        show (x / s) ^ (-p) = x ^ (-p) * s ^ p by
          rw [Real.div_rpow hx.le hs0.le, Real.rpow_neg hs0.le, div_inv_eq_mul]]
      field_simp [hp_ne]; ring
    rw [hint]
    have hx_nn : 0 ≤ x ^ (-p) := Real.rpow_nonneg hx.le _
    have hpow_le : ∀ {a b : ℝ}, 0 < a → a ≤ b → (a ^ p - 1) / p ≤ (b ^ p - 1) / p := fun ha hab ↦
      div_le_div_of_nonneg_right (sub_le_sub_right (Real.rpow_le_rpow ha.le hab hp_pos.le) 1)
        hp_pos.le
    exact ⟨div_pos (sub_pos.mpr (Real.one_lt_rpow hm hp_pos)) hp_pos, hpow_le hm0 hmM,
      mul_le_mul_of_nonneg_left (hpow_le hm0 hs.1) hx_nn,
      mul_le_mul_of_nonneg_left (hpow_le hs0 hs.2) hx_nn⟩

private lemma abKernel_integral_identity {μ : Measure ℝ} {m M x₀ p : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hx₀ : M < x₀) (hp_nn : 0 ≤ p)
    (hp_eq : abPhi μ m M p = 1) (hg_or : Asymptotics.IsORegularOn g x₀) (hg_meas : Measurable g)
    (hT_meas : Measurable T)
    (hT_loc : ∀ x ≥ x₀, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ u ∈ Set.Icc 1 x, a ≤ T u ∧ T u ≤ b)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    let φ : ℝ → ℝ := fun u ↦ u ^ (-p - 1) * T u
    let I : ℝ → ℝ := fun x ↦ ∫ s in Set.Icc m M, s ^ (-p) * (∫ u in (x / s)..x, φ u) ∂μ
    ∀ x ≥ x₀, I x = I x₀ + ∫ t in x₀..x, t ^ (-p - 1) * g t := by
  intro φ I x hx
  have hm0 : 0 < m := zero_lt_one.trans hm; have hM0 : 0 < M := hm0.trans_le hmM
  have hx₀_pos : 0 < x₀ := hM0.trans hx₀
  have hx₀_ge1 : 1 ≤ x₀ := hm.le.trans (hmM.trans_lt hx₀).le
  have hx1 : 1 ≤ x := hx₀_ge1.trans hx
  obtain ⟨a_x, b_x, ha_x, hab_x, hbd_x⟩ := hT_loc x hx
  have hφ_int : IntegrableOn φ (Set.Icc 1 x) volume :=
    integrableOn_rpow_mul_T_Icc hT_meas ⟨a_x, b_x, ha_x, hab_x, hbd_x⟩
  have hφ_ii : ∀ {a b : ℝ}, a ∈ Set.Icc 1 x → b ∈ Set.Icc 1 x → IntervalIntegrable φ volume a b :=
    fun ha hb ↦ intervalIntegrable_rpow_mul_T_sub hφ_int ha hb
  have hg_ii : IntervalIntegrable (fun t ↦ t ^ (-p - 1) * g t) volume x₀ x :=
    hg_or.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable le_rfl hx₀_pos hx (-p - 1)
  have hrec_int_ii : IntervalIntegrable
      (fun t ↦ t ^ (-p - 1) * ∫ s in Set.Icc m M, T (t / s) ∂μ) volume x₀ x := by
    refine ((hφ_ii ⟨hx₀_ge1, hx⟩ ⟨hx1, le_rfl⟩).sub hg_ii).congr fun t ht ↦ ?_
    rw [uIoc_of_le hx] at ht; dsimp only [φ]; rw [hrec t ht.1.le, mul_add]; ring
  have h_split_rec : ∫ t in x₀..x, φ t =
      (∫ t in x₀..x, t ^ (-p - 1) * ∫ s in Set.Icc m M, T (t / s) ∂μ) +
        ∫ t in x₀..x, t ^ (-p - 1) * g t := by
    have hcongr : EqOn φ (fun t ↦ t ^ (-p - 1) * (∫ s in Set.Icc m M, T (t / s) ∂μ) +
        t ^ (-p - 1) * g t) (Set.uIcc x₀ x) := fun t ht ↦ by
      rw [uIcc_of_le hx] at ht; dsimp only [φ]; rw [hrec t ht.1, mul_add]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hrec_int_ii hg_ii]
  have h_pull : ∫ t in x₀..x, t ^ (-p - 1) * ∫ s in Set.Icc m M, T (t / s) ∂μ =
      ∫ t in x₀..x, ∫ s in Set.Icc m M, t ^ (-p - 1) * T (t / s) ∂μ :=
    intervalIntegral.integral_congr fun _ _ ↦ (integral_const_mul _ _).symm
  have h_prod_int : Integrable (Function.uncurry fun t s : ℝ ↦ t ^ (-p - 1) * T (t / s))
      ((volume.restrict (Set.uIoc x₀ x)).prod (μ.restrict (Set.Icc m M))) := by
    have : IsFiniteMeasure
        ((volume.restrict (Set.uIoc x₀ x)).prod (μ.restrict (Set.Icc m M))) := by
      refine ⟨?_⟩; rw [← Set.univ_prod_univ, Measure.prod_prod]
      simp only [Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc)
        isCompact_uIcc.measure_lt_top) (measure_lt_top μ (Set.Icc m M))
    refine Integrable.of_bound (((measurable_fst.pow_const (-p - 1)).mul
      (hT_meas.comp (measurable_fst.div measurable_snd)))).aestronglyMeasurable
      (x₀ ^ (-p - 1) * b_x) ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_Icc)] with q hq
    rcases hq with ⟨hq1, hq2⟩; rw [uIoc_of_le hx] at hq1
    have ht0 : 0 < q.1 := hx₀_pos.trans hq1.1; have hs0 : 0 < q.2 := hm0.trans_le hq2.1
    have hT_q := hbd_x (q.1 / q.2) ⟨((one_le_div hM0).mpr hx₀.le).trans
      ((div_le_div_of_nonneg_left hx₀_pos.le hs0 hq2.2).trans
        (div_le_div_of_nonneg_right hq1.1.le hs0.le)),
      (div_le_self ht0.le (hm.le.trans hq2.1)).trans hq1.2⟩
    have hpow_q : q.1 ^ (-p - 1) ≤ x₀ ^ (-p - 1) :=
      Real.rpow_le_rpow_of_nonpos hx₀_pos hq1.1.le (by linarith)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _) (ha_x.le.trans hT_q.1))]
    exact mul_le_mul hpow_q hT_q.2 (ha_x.le.trans hT_q.1) (Real.rpow_nonneg hx₀_pos.le _)
  have h_cov : ∀ s ∈ Set.Icc m M,
      ∫ t in x₀..x, t ^ (-p - 1) * T (t / s) = s ^ (-p) * ∫ u in (x₀ / s)..(x / s), φ u := by
    intro s hs; have hs0 : 0 < s := hm0.trans_le hs.1
    have hcongr : EqOn (fun t : ℝ ↦ t ^ (-p - 1) * T (t / s))
        (fun t : ℝ ↦ (s ^ (-p) * s⁻¹) * φ (t / s)) (Set.uIcc x₀ x) := fun t ht ↦ by
      rw [uIcc_of_le hx] at ht; have ht0 : 0 < t := hx₀_pos.trans_le ht.1; dsimp only [φ]
      rw [show t ^ (-p - 1) = (s * (t / s)) ^ (-p - 1) by rw [mul_div_cancel₀ t hs0.ne'],
        Real.mul_rpow hs0.le (div_nonneg ht0.le hs0.le),
        show s ^ (-p - 1) = s ^ (-p) * s⁻¹ by
          rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_neg_one]]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      mul_assoc, intervalIntegral.inv_mul_integral_comp_div]
  have h_split_s : ∀ s ∈ Set.Icc m M,
      s ^ (-p) * ∫ u in (x₀ / s)..(x / s), φ u =
        s ^ (-p) * (∫ u in x₀..x, φ u) - s ^ (-p) * (∫ u in (x / s)..x, φ u) +
          s ^ (-p) * (∫ u in (x₀ / s)..x₀, φ u) := by
    intro s hs; have hs0 : 0 < s := hm0.trans_le hs.1
    have hx₀s_mem : x₀ / s ∈ Set.Icc 1 x :=
      ⟨((one_le_div hM0).mpr hx₀.le).trans (div_le_div_of_nonneg_left hx₀_pos.le hs0 hs.2),
        (div_le_self hx₀_pos.le (hm.le.trans hs.1)).trans hx⟩
    have hxs_mem : x / s ∈ Set.Icc 1 x :=
      ⟨hx₀s_mem.1.trans (div_le_div_of_nonneg_right hx hs0.le),
        div_le_self (hx₀_pos.le.trans hx) (hm.le.trans hs.1)⟩
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hφ_ii hx₀s_mem ⟨hx₀_ge1, hx⟩) (hφ_ii ⟨hx₀_ge1, hx⟩ ⟨hx1, le_rfl⟩)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hφ_ii hx₀s_mem hxs_mem) (hφ_ii hxs_mem ⟨hx1, le_rfl⟩)).symm
    rw [show ∫ u in (x₀ / s)..(x / s), φ u = (∫ u in x₀..x, φ u) -
      (∫ u in (x / s)..x, φ u) + ∫ u in (x₀ / s)..x₀, φ u by linarith]; ring
  have hint1 : IntegrableOn (fun s : ℝ ↦ s ^ (-p) * ∫ u in x₀..x, φ u) (Set.Icc m M) μ :=
    (abPhi_integrableOn p hm0).mul_const _
  have hint2 : IntegrableOn (fun s : ℝ ↦ s ^ (-p) * ∫ u in (x / s)..x, φ u) (Set.Icc m M) μ :=
    (continuousOn_s_rpow_mul_div hφ_int hx1 hx1 le_rfl hm
      ((one_le_div hM0).mpr (hx₀.le.trans hx))).integrableOn_compact isCompact_Icc
  have hint3 : IntegrableOn (fun s : ℝ ↦ s ^ (-p) * ∫ u in (x₀ / s)..x₀, φ u) (Set.Icc m M) μ :=
    (continuousOn_s_rpow_mul_div hφ_int hx1 hx₀_ge1 hx hm
      ((one_le_div hM0).mpr hx₀.le)).integrableOn_compact isCompact_Icc
  have h_outer_congr : EqOn (fun s : ℝ ↦ ∫ t in x₀..x, t ^ (-p - 1) * T (t / s))
      (fun s : ℝ ↦ s ^ (-p) * (∫ u in x₀..x, φ u) - s ^ (-p) * (∫ u in (x / s)..x, φ u) +
        s ^ (-p) * (∫ u in (x₀ / s)..x₀, φ u)) (Set.Icc m M) := fun s hs ↦ by
    dsimp only; rw [h_cov s hs, h_split_s s hs]
  have hadd123 :
      ∫ s in Set.Icc m M, (s ^ (-p) * (∫ u in x₀..x, φ u) -
        s ^ (-p) * (∫ u in (x / s)..x, φ u) + s ^ (-p) * (∫ u in (x₀ / s)..x₀, φ u)) ∂μ =
      (∫ s in Set.Icc m M, (s ^ (-p) * (∫ u in x₀..x, φ u) -
        s ^ (-p) * (∫ u in (x / s)..x, φ u)) ∂μ) +
        ∫ s in Set.Icc m M, s ^ (-p) * (∫ u in (x₀ / s)..x₀, φ u) ∂μ :=
    integral_add (hint1.sub hint2) hint3
  have hsub12 :
      ∫ s in Set.Icc m M, (s ^ (-p) * (∫ u in x₀..x, φ u) -
        s ^ (-p) * (∫ u in (x / s)..x, φ u)) ∂μ =
      (∫ s in Set.Icc m M, s ^ (-p) * (∫ u in x₀..x, φ u) ∂μ) -
        ∫ s in Set.Icc m M, s ^ (-p) * (∫ u in (x / s)..x, φ u) ∂μ :=
    integral_sub hint1 hint2
  have hterm1 : ∫ s in Set.Icc m M, s ^ (-p) * (∫ u in x₀..x, φ u) ∂μ = ∫ u in x₀..x, φ u := by
    rw [integral_mul_const, ← abPhi_def, hp_eq, one_mul]
  have h_outer_eq : ∫ s in Set.Icc m M, (∫ t in x₀..x, t ^ (-p - 1) * T (t / s)) ∂μ =
      (∫ t in x₀..x, φ t) - I x + I x₀ := by
    rw [setIntegral_congr_fun measurableSet_Icc h_outer_congr, hadd123, hsub12, hterm1]
  have htotal : ∫ t in x₀..x, φ t =
      (∫ t in x₀..x, φ t) - I x + I x₀ + ∫ t in x₀..x, t ^ (-p - 1) * g t := by
    calc ∫ t in x₀..x, φ t
        = (∫ t in x₀..x, t ^ (-p - 1) * ∫ s in Set.Icc m M, T (t / s) ∂μ) +
            ∫ t in x₀..x, t ^ (-p - 1) * g t := h_split_rec
      _ = (∫ t in x₀..x, ∫ s in Set.Icc m M, t ^ (-p - 1) * T (t / s) ∂μ) +
            ∫ t in x₀..x, t ^ (-p - 1) * g t := by rw [h_pull]
      _ = (∫ s in Set.Icc m M, (∫ t in x₀..x, t ^ (-p - 1) * T (t / s)) ∂μ) +
            ∫ t in x₀..x, t ^ (-p - 1) * g t := by
          rw [MeasureTheory.intervalIntegral_integral_swap h_prod_int]
      _ = (∫ t in x₀..x, φ t) - I x + I x₀ +
            ∫ t in x₀..x, t ^ (-p - 1) * g t := by rw [h_outer_eq]
  linarith

private lemma abKernel_integral_bounds {μ : Measure ℝ} {m M x₀ p C₀ C₁ : ℝ} {T : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hx₀ : M < x₀) (hp_nn : 0 ≤ p)
    (hp_eq : abPhi μ m M p = 1) (hC₀ : 0 < C₀) (h1C₁ : 1 ≤ C₁) (hT_meas : Measurable T)
    (hT_loc : ∀ x ≥ x₀, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ u ∈ Set.Icc 1 x, a ≤ T u ∧ T u ≤ b)
    (hT_step : ∀ x ≥ x₀, ∀ y ∈ Set.Icc (x / M) x, C₀ * T x ≤ T y ∧ T y ≤ C₁ * T x) :
    let K₀ : ℝ := if p = 0 then Real.log m else (m ^ p - 1) / p
    let K₁ : ℝ := if p = 0 then Real.log M else (M ^ p - 1) / p
    let I : ℝ → ℝ := fun x ↦ ∫ s in Set.Icc m M, s ^ (-p) * (∫ u in (x / s)..x,
      u ^ (-p - 1) * T u) ∂μ
    ∀ x ≥ x₀, C₀ * K₀ * x ^ (-p) * T x ≤ I x ∧ I x ≤ C₁ * K₁ * x ^ (-p) * T x := by
  intro K₀ K₁ I x hx
  have hm0 : 0 < m := zero_lt_one.trans hm; have hM0 : 0 < M := hm0.trans_le hmM
  have hx₀_pos : 0 < x₀ := hM0.trans hx₀; have hx_pos : 0 < x := hx₀_pos.trans_le hx
  have hx1 : 1 ≤ x := (hm.le.trans (hmM.trans_lt hx₀).le).trans hx
  obtain ⟨a_x, b_x, ha_x, hab_x, hbd_x⟩ := hT_loc x hx
  let φ : ℝ → ℝ := fun u ↦ u ^ (-p - 1) * T u
  have hφ_int : IntegrableOn φ (Set.Icc 1 x) volume :=
    integrableOn_rpow_mul_T_Icc hT_meas ⟨a_x, b_x, ha_x, hab_x, hbd_x⟩
  have hint_I : IntegrableOn (fun s : ℝ ↦ s ^ (-p) * ∫ u in (x / s)..x, φ u) (Set.Icc m M) μ :=
    (continuousOn_s_rpow_mul_div hφ_int hx1 hx1 le_rfl hm
      ((one_le_div hM0).mpr (hx₀.le.trans hx))).integrableOn_compact isCompact_Icc
  have hTx_nn : 0 ≤ T x := ha_x.le.trans (hbd_x x ⟨hx1, le_rfl⟩).1
  have hpt_I : ∀ s ∈ Set.Icc m M,
      (C₀ * K₀ * x ^ (-p) * T x) * s ^ (-p) ≤ s ^ (-p) * ∫ u in (x / s)..x, φ u ∧
      s ^ (-p) * ∫ u in (x / s)..x, φ u ≤ (C₁ * K₁ * x ^ (-p) * T x) * s ^ (-p) := by
    intro s hs; have hs0 : 0 < s := hm0.trans_le hs.1
    have hxs_le : x / s ≤ x := div_le_self hx_pos.le (hm.le.trans hs.1)
    have hxs_ge1 : 1 ≤ x / s := ((one_le_div hM0).mpr hx₀.le).trans
      ((div_le_div_of_nonneg_left hx₀_pos.le hs0 hs.2).trans
        (div_le_div_of_nonneg_right hx hs0.le))
    have hφ_xs : IntervalIntegrable φ volume (x / s) x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxs_le).mpr
        (hφ_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hxs_ge1 le_rfl)))
    have hrpow_xs : IntervalIntegrable (fun u : ℝ ↦ u ^ (-p - 1)) volume (x / s) x :=
      ContinuousOn.intervalIntegrable_of_Icc hxs_le
        (ContinuousOn.rpow_const continuousOn_id fun _ hu ↦
          Or.inl (zero_lt_one.trans_le (hxs_ge1.trans hu.1)).ne')
    have hstep : ∀ u ∈ Set.Icc (x / s) x, C₀ * T x ≤ T u ∧ T u ≤ C₁ * T x := fun u hu ↦
      hT_step x hx u ⟨(div_le_div_of_nonneg_left hx_pos.le hs0 hs.2).trans hu.1, hu.2⟩
    have h_low : C₀ * T x * ∫ u in (x / s)..x, u ^ (-p - 1) ≤ ∫ u in (x / s)..x, φ u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxs_le (hrpow_xs.const_mul _) hφ_xs fun u hu ↦ ?_
      dsimp only [φ]; rw [mul_comm (C₀ * T x)]
      exact mul_le_mul_of_nonneg_left (hstep u hu).1
        (Real.rpow_nonneg (zero_lt_one.trans_le (hxs_ge1.trans hu.1)).le _)
    have h_up : ∫ u in (x / s)..x, φ u ≤ C₁ * T x * ∫ u in (x / s)..x, u ^ (-p - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hxs_le hφ_xs (hrpow_xs.const_mul _) fun u hu ↦ ?_
      dsimp only [φ]; rw [mul_comm (C₁ * T x)]
      exact mul_le_mul_of_nonneg_left (hstep u hu).2
        (Real.rpow_nonneg (zero_lt_one.trans_le (hxs_ge1.trans hu.1)).le _)
    have hK_s := rpow_intervalIntegral_bounds hp_nn hm hmM hs hx_pos
    have h1 : C₀ * K₀ * x ^ (-p) * T x ≤ ∫ u in (x / s)..x, φ u :=
      ((mul_le_mul_of_nonneg_left hK_s.2.2.1 (mul_nonneg hC₀.le hTx_nn)).trans_eq'
        (by ring)).trans h_low
    have h2 : ∫ u in (x / s)..x, φ u ≤ C₁ * K₁ * x ^ (-p) * T x :=
      h_up.trans ((mul_le_mul_of_nonneg_left hK_s.2.2.2
        (mul_nonneg (zero_le_one.trans h1C₁) hTx_nn)).trans_eq (by ring))
    exact ⟨by linarith [mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hs0.le (-p))],
      by linarith [mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs0.le (-p))]⟩
  have h_int_low := setIntegral_mono_on ((abPhi_integrableOn p hm0).const_mul _) hint_I
    measurableSet_Icc fun s hs ↦ (hpt_I s hs).1
  have h_int_up := setIntegral_mono_on hint_I ((abPhi_integrableOn p hm0).const_mul _)
    measurableSet_Icc fun s hs ↦ (hpt_I s hs).2
  rw [integral_const_mul, ← abPhi_def, hp_eq, mul_one] at h_int_low h_int_up
  exact ⟨h_int_low, h_int_up⟩

/-- Explicit two-sided Akra–Bazzi kernel bounds (`thm:Akra-Bazzi` in quantitative form),
covering both $p = 0$ ($\|\mu\| = 1$) and $p > 0$ ($\|\mu\| > 1$). -/
theorem akra_bazzi_kernel_bounds {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_or : Asymptotics.IsORegularOn g x₀)
    (hg_meas : Measurable g) (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    let p := abExponent μ m M
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ x ≥ x₀,
      c₁ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) ≤ T x ∧
      T x ≤ c₂ * (x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) := by
  intro p
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀)
  have hx₀_ge1 : 1 ≤ x₀ := hm.le.trans (hmM.trans_lt hx₀).le
  obtain ⟨hp_nn, hp_eq⟩ := abExponent_spec hm (by rwa [measure_Icc_toReal_eq_univ hμ_supp])
  have hT_pos := T_pos_of_ge_one hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas hT_bd hrec
  have hT_loc : ∀ x ≥ x₀, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ u ∈ Set.Icc 1 x, a ≤ T u ∧ T u ≤ b :=
    fun x _ ↦ T_bdd_on_Icc_of_nonneg hm hmM hμ_supp hμ_ge hx₀ (fun y hy ↦ hg_or.nonneg hy)
      (fun _ _ ↦ hg_or.bddAbove_Icc le_rfl hx₀_pos) hT_meas hT_bd hrec x
  obtain ⟨C₀, C₁, hC₀, hC₀1, h1C₁, _, hT_step, _⟩ :=
    exists_common_constants_with_ratio_m hm hmM hμ_supp hμ_ge hx₀ hg_or hT_meas hT_bd hrec
  let I : ℝ → ℝ := fun x ↦ ∫ s in Set.Icc m M, s ^ (-p) * (∫ u in (x / s)..x,
    u ^ (-p - 1) * T u) ∂μ
  let C : ℝ := I x₀
  have hI_identity := abKernel_integral_identity hm hmM hx₀ hp_nn hp_eq hg_or hg_meas hT_meas
    hT_loc hrec
  have hI_bounds :=
    abKernel_integral_bounds hm hmM hx₀ hp_nn hp_eq hC₀ h1C₁ hT_meas hT_loc hT_step
  let K₀ : ℝ := if p = 0 then Real.log m else (m ^ p - 1) / p
  let K₁ : ℝ := if p = 0 then Real.log M else (M ^ p - 1) / p
  have hK_basic := rpow_intervalIntegral_bounds hp_nn hm hmM ⟨le_rfl, hmM⟩ hx₀_pos
  have hC_pos : 0 < C := (mul_pos (mul_pos (mul_pos hC₀ hK_basic.1)
    (Real.rpow_pos_of_pos hx₀_pos _)) (hT_pos x₀ hx₀_ge1)).trans_le (hI_bounds x₀ le_rfl).1
  let c₁ : ℝ := min C 1 / (C₁ * K₁); let c₂ : ℝ := max C 1 / (C₀ * K₀)
  have hC₁K₁_pos : 0 < C₁ * K₁ :=
    mul_pos (zero_lt_one.trans_le h1C₁) (hK_basic.1.trans_le hK_basic.2.1)
  have hC₀K₀_pos : 0 < C₀ * K₀ := mul_pos hC₀ hK_basic.1
  refine ⟨c₁, c₂, div_pos (lt_min hC_pos zero_lt_one) hC₁K₁_pos,
    div_le_div₀ (zero_le_one.trans (le_max_right C 1))
      ((min_le_right C 1).trans (le_max_right C 1)) hC₀K₀_pos
      (mul_le_mul (hC₀1.trans h1C₁) hK_basic.2.1 hK_basic.1.le (zero_le_one.trans h1C₁)),
    fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hx₀_pos.trans_le hx
  have hG_nn : 0 ≤ ∫ t in x₀..x, t ^ (-p - 1) * g t :=
    intervalIntegral.integral_nonneg hx fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (hx₀_pos.le.trans ht.1) _) (hg_or.nonneg ht.1)
  have hI_bd := hI_bounds x hx; have hI_eq := hI_identity x hx
  have h_xp_inv : x ^ p * x ^ (-p) = 1 := by
    rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero]
  have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos hx_pos p
  have h_low2 : c₁ * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t) ≤ x ^ (-p) * T x := by
    rw [show c₁ = min C 1 / (C₁ * K₁) by rfl, div_mul_eq_mul_div, div_le_iff₀ hC₁K₁_pos]
    have := mul_le_mul_of_nonneg_right (min_le_right C 1) hG_nn
    linarith [min_le_left C 1, hI_eq ▸ hI_bd.2]
  have h_up2 : x ^ (-p) * T x ≤ c₂ * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t) := by
    rw [show c₂ = max C 1 / (C₀ * K₀) by rfl, div_mul_eq_mul_div, le_div_iff₀ hC₀K₀_pos]
    have := mul_le_mul_of_nonneg_right (le_max_right C 1) hG_nn
    linarith [le_max_left C 1, hI_eq ▸ hI_bd.1]
  exact ⟨((mul_le_mul_of_nonneg_left h_low2 hxp_pos.le).trans_eq' (by ring)).trans_eq
      (by rw [← mul_assoc, h_xp_inv, one_mul]),
    ((mul_le_mul_of_nonneg_left h_up2 hxp_pos.le).trans_eq'
      (by rw [← mul_assoc, h_xp_inv, one_mul])).trans_eq (by ring)⟩

/-- The Akra–Bazzi Kernel Theorem (`thm:Akra-Bazzi`):
$$T(x) = \Theta\Bigl(x^p\Bigl(1 + \int_{x_0}^x t^{-p - 1} g(t)\,dt\Bigr)\Bigr)$$
where $p = \mathrm{abExponent}\,\mu\,m\,M \ge 0$ is the unique solution to
$\int_{[m, M]} t^{-p}\,d\mu(t) = 1$. -/
theorem akra_bazzi_kernel {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg_or : Asymptotics.IsORegularOn g x₀)
    (hg_meas : Measurable g) (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    let p := abExponent μ m M
    T =Θ[atTop] (fun x : ℝ ↦ x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) := by
  intro p
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ :=
    akra_bazzi_kernel_bounds hm hmM hμ_supp hμ_ge hx₀ hg_or hg_meas hT_meas hT_bd hrec
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀)
  have hF_pos : ∀ x ≥ x₀, 0 < x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t) := fun x hx ↦ by
    have hG_nn : 0 ≤ ∫ t in x₀..x, t ^ (-p - 1) * g t :=
      intervalIntegral.integral_nonneg hx fun t ht ↦
        mul_nonneg (Real.rpow_nonneg (hx₀_pos.le.trans ht.1) _) (hg_or.nonneg ht.1)
    exact mul_pos (Real.rpow_pos_of_pos (hx₀_pos.trans_le hx) p) (by linarith)
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨c₂, eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨c₁⁻¹, eventually_atTop.mpr ⟨x₀, fun x hx ↦ ?_⟩⟩⟩
  · have hFx := hF_pos x hx
    rw [Real.norm_eq_abs, abs_of_pos ((mul_pos hc₁ hFx).trans_le (hbd x hx).1),
      Real.norm_eq_abs, abs_of_pos hFx]; exact (hbd x hx).2
  · have hFx := hF_pos x hx
    rw [Real.norm_eq_abs, abs_of_pos hFx, Real.norm_eq_abs,
      abs_of_pos ((mul_pos hc₁ hFx).trans_le (hbd x hx).1)]
    exact (le_inv_mul_iff₀ hc₁).mpr (hbd x hx).1

/-- Variant of `akra_bazzi_kernel` under global O-regular variation `Asymptotics.IsORegular g`
(together with nonnegativity and local upper boundedness on $[x_0, \infty)$, ensuring
well-definedness and integrability on any finite initial segment $[x_0, x_1]$ if the onset of
O-regular variation for $g$ occurs past $x_0$). -/
theorem akra_bazzi_kernel_of_isORegular {μ : Measure ℝ} {m M x₀ : ℝ} {T g : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hg : Asymptotics.IsORegular g)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x ≥ x₀, 0 ≤ g x)
    (hg_bdd : ∀ b ≥ x₀, BddAbove (g '' Set.Icc x₀ b)) (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = (∫ t in Set.Icc m M, T (x / t) ∂μ) + g x) :
    let p := abExponent μ m M
    T =Θ[atTop] (fun x : ℝ ↦ x ^ p * (1 + ∫ t in x₀..x, t ^ (-p - 1) * g t)) := by
  intro p
  have hp_nn : 0 ≤ p := abExponent_nonneg hm (by rwa [measure_Icc_toReal_eq_univ hμ_supp])
  obtain ⟨x₁, _, hg_on₁⟩ := hg.exists_isORegularOn
  let x₀' : ℝ := max x₀ x₁; have hx₀_le : x₀ ≤ x₀' := le_max_left x₀ x₁
  have hg_or' : Asymptotics.IsORegularOn g x₀' := hg_on₁.mono_domain (le_max_right x₀ x₁)
  have hT_bd' := T_bdd_on_Icc_of_nonneg hm hmM hμ_supp hμ_ge hx₀ hg_nonneg hg_bdd
    hT_meas hT_bd hrec (m * x₀')
  have htheta' := akra_bazzi_kernel hm hmM hμ_supp hμ_ge (hx₀.trans_le hx₀_le) hg_or' hg_meas
    hT_meas hT_bd' (fun x hx ↦ hrec x (hx₀_le.trans hx))
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀)
  let φg : ℝ → ℝ := fun t ↦ t ^ (-p - 1) * g t
  have hφg_int_init : IntervalIntegrable φg volume x₀ x₀' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx₀_le]
    obtain ⟨G, hG⟩ := hg_bdd x₀' hx₀_le
    refine IntegrableOn.of_bound
      (lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top)
      ((measurable_id.pow_const (-p - 1)).mul hg_meas).aestronglyMeasurable
      (x₀ ^ (-p - 1) * max 0 G) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hgt_nn : 0 ≤ g t := hg_nonneg t ht.1.le
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hx₀_pos.trans ht.1).le _) hgt_nn)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hx₀_pos ht.1.le (by linarith))
      ((hG (mem_image_of_mem g (Ioc_subset_Icc_self ht))).trans (le_max_right 0 G)) hgt_nn
      (Real.rpow_nonneg hx₀_pos.le _)
  have hinit_nn : 0 ≤ ∫ t in x₀..x₀', φg t :=
    intervalIntegral.integral_nonneg hx₀_le fun t ht ↦
      mul_nonneg (Real.rpow_nonneg (hx₀_pos.le.trans ht.1) _) (hg_nonneg t ht.1)
  let A₀ : ℝ := 1 + ∫ t in x₀..x₀', φg t; have hA₀_ge1 : 1 ≤ A₀ := by linarith
  have h_split : ∀ x ≥ x₀', 1 + ∫ t in x₀..x, φg t = A₀ + ∫ t in x₀'..x, φg t := fun x hx ↦ by
    have htail := hg_or'.intervalIntegrable_rpow_mul hg_meas.aestronglyMeasurable le_rfl
      (hx₀_pos.trans_le hx₀_le) hx (-p - 1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hφg_int_init htail]; ring
  have htail_nn : ∀ x ≥ x₀', 0 ≤ ∫ t in x₀'..x, φg t := fun x hx ↦
    intervalIntegral.integral_nonneg hx fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ((hx₀_pos.trans_le hx₀_le).le.trans ht.1) _)
        (hg_or'.nonneg ht.1)
  have h_est : ∀ x ≥ x₀', 0 < x ^ p ∧ 0 < 1 + ∫ t in x₀'..x, φg t ∧
      0 < 1 + ∫ t in x₀..x, φg t ∧
      x ^ p * (1 + ∫ t in x₀'..x, φg t) ≤ x ^ p * (1 + ∫ t in x₀..x, φg t) ∧
      x ^ p * (1 + ∫ t in x₀..x, φg t) ≤ A₀ * (x ^ p * (1 + ∫ t in x₀'..x, φg t)) := by
    intro x hx
    have hxp_pos : 0 < x ^ p := Real.rpow_pos_of_pos ((hx₀_pos.trans_le hx₀_le).trans_le hx) p
    have ht_nn := htail_nn x hx; have hs := h_split x hx
    refine ⟨hxp_pos, by linarith, by linarith, mul_le_mul_of_nonneg_left (by linarith) hxp_pos.le,
      (mul_le_mul_of_nonneg_left (by nlinarith [hA₀_ge1, ht_nn] :
        1 + ∫ t in x₀..x, φg t ≤ A₀ * (1 + ∫ t in x₀'..x, φg t)) hxp_pos.le).trans_eq (by ring)⟩
  refine htheta'.trans ⟨Asymptotics.isBigO_iff.mpr ⟨1, eventually_atTop.mpr ⟨x₀', fun x hx ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨A₀, eventually_atTop.mpr ⟨x₀', fun x hx ↦ ?_⟩⟩⟩
  · obtain ⟨hxp, h1, h2, hle, _⟩ := h_est x hx
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hxp h1), Real.norm_eq_abs,
      abs_of_pos (mul_pos hxp h2), one_mul]; exact hle
  · obtain ⟨hxp, h1, h2, _, hle⟩ := h_est x hx
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hxp h2), Real.norm_eq_abs,
      abs_of_pos (mul_pos hxp h1)]; exact hle

/-- Specialization of `akra_bazzi_kernel` to the homogeneous case $g \equiv 0$, yielding
$T(x) = \Theta(x^p)$. -/
theorem akra_bazzi_kernel_zero {μ : Measure ℝ} {m M x₀ : ℝ} {T : ℝ → ℝ}
    [IsFiniteMeasure μ] (hm : 1 < m) (hmM : m ≤ M) (hμ_supp : μ (Set.Icc m M)ᶜ = 0)
    (hμ_ge : 1 ≤ (μ Set.univ).toReal) (hx₀ : M < x₀) (hT_meas : Measurable T)
    (hT_bd : ∃ γ₀ γ₁ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γ₁ ∧ ∀ x ∈ Set.Icc 1 (m * x₀), γ₀ ≤ T x ∧ T x ≤ γ₁)
    (hrec : ∀ x ≥ x₀, T x = ∫ t in Set.Icc m M, T (x / t) ∂μ) :
    T =Θ[atTop] (fun x : ℝ ↦ x ^ (abExponent μ m M)) := by
  have hx₀_pos : 0 < x₀ := (zero_lt_one.trans hm).trans (hmM.trans_lt hx₀)
  have hg_or : Asymptotics.IsORegularOn (fun _ : ℝ ↦ (0 : ℝ)) x₀ :=
    (Asymptotics.isORegularWindow_const le_rfl one_lt_two).isORegularOn.mono_domain hx₀_pos.le
  simpa using akra_bazzi_kernel hm hmM hμ_supp hμ_ge hx₀ hg_or measurable_const hT_meas hT_bd
    fun x hx ↦ by rw [add_zero]; exact hrec x hx

end Papers.arxiv_2507_16064
