module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Papers.arxiv_2508_20059.DualCalculus
public import Papers.arxiv_2508_20059.DonskerVaradhan
public import Papers.arxiv_2508_20059.Duality

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Extrema
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Topology.Order.Compact

/-!
# Strong Duality and Dual Multiplier Uniqueness for MCOT-C

Formalization of Proposition 1(iii) (`\label{t:MCOT-C}`, Eq. `\eqref{e:NoGap1S-RMCOT}`) in
Section 3.3 of `main.tex` (`arXiv:2508.20059`).

## Main declarations

* `Papers.arxiv_2508_20059.primalValue`: primal MCOT-C value.
* `Papers.arxiv_2508_20059.weak_duality`: weak duality over `\mathcal{U}(\mu_1)` and
  `\mathcal{P}_f`.
* `Papers.arxiv_2508_20059.rescaledDual_coercive_of_slater` and
  `Papers.arxiv_2508_20059.exists_dualMinimizer_nonneg`: coercivity and existence on
  `\mathbb{R}_{\ge 0}^A` under `SlaterFeasible`.
* `Papers.arxiv_2508_20059.kkt_of_dualMinimizer`,
  `Papers.arxiv_2508_20059.prop1_strong_duality`,
  and `Papers.arxiv_2508_20059.prop1_primal_dual_optimality`: KKT feasibility, complementary
  slackness, zero duality gap, and uniqueness of `(\lambda^*, \pi^{\lambda^*})`.

## Formalization Notes

* `main.tex:348` prints `K(\mu_1)` for `\mathcal{U}(\mu_1)`.
* Uniqueness of `\lambda^*` requires `CovNonDegenerate` rather than marginal covariance `(A3)`.
-/

public section

open MeasureTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

section Proposition1Part3StrongDuality

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

/-- Primal MCOT-C optimal value `\inf_{\pi \in \mathcal{U}(\mu_1), \pi_2 \in \mathcal{P}_f}
(\langle \pi, c \rangle + \varepsilon D_{\mathrm{KL}}(\pi \| \mu_1 \otimes \mu_2))`
(`main.tex`, Eq. `\eqref{e:MCOTC}`). -/
@[expose] noncomputable def primalValue (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳)
    (c : 𝒳 × 𝒳 → ℝ) (f : 𝒳 → Fin A → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (γ : Measure (𝒳 × 𝒳)) (_ : γ ∈ initPreservingPlans initState μ₁) (_ : γ.snd ∈ momentSet f),
    primalObj μ₁ μ₂ c ε γ

omit [MeasurableSpace 𝒳₀] in
/-- Unfolding equation for `primalValue`. -/
theorem primalValue_def (initState : 𝒳 → 𝒳₀) (μ₁ μ₂ : Measure 𝒳) (c : 𝒳 × 𝒳 → ℝ)
    (f : 𝒳 → Fin A → ℝ) (ε : ℝ) :
    primalValue initState μ₁ μ₂ c f ε = ⨅ (γ : Measure (𝒳 × 𝒳))
      (_ : γ ∈ initPreservingPlans initState μ₁) (_ : γ.snd ∈ momentSet f),
      primalObj μ₁ μ₂ c ε γ := rfl

private lemma integral_dualTilt_eq_neg_sum_sub {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ}
    (hc_meas : Measurable c) (hf_meas : Measurable f)
    {M_c M_f : ℝ} (hc_bdd : ∀ z, c z ≤ M_c) (hc0 : ∀ z, 0 ≤ c z) (hf_bdd : ∀ x a, |f x a| ≤ M_f)
    (lam : Fin A → ℝ) (γ : Measure (𝒳 × 𝒳)) [IsProbabilityMeasure γ] :
    ∫ z, dualTilt c f lam z.1 z.2 ∂γ =
      -(∑ a : Fin A, lam a * ∫ y, f y a ∂γ.snd) - ∫ z, c z ∂γ := by
  have hc_int : Integrable c γ :=
    Integrable.of_bound hc_meas.aestronglyMeasurable M_c (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc0 z)]; exact hc_bdd z)
  have hf_int : ∀ a : Fin A, Integrable (fun z : 𝒳 × 𝒳 ↦ lam a * f z.2 a) γ := fun a ↦
    (Integrable.of_bound
      ((measurable_pi_apply a).comp (hf_meas.comp measurable_snd)).aestronglyMeasurable
      M_f (Filter.Eventually.of_forall fun z ↦ Real.norm_eq_abs _ ▸ hf_bdd z.2 a)).const_mul _
  have hsum_int : Integrable (fun z : 𝒳 × 𝒳 ↦ ∑ a : Fin A, lam a * f z.2 a) γ :=
    integrable_finsetSum Finset.univ fun a _ ↦ hf_int a
  have hneg_int : Integrable (fun z : 𝒳 × 𝒳 ↦ -(∑ a : Fin A, lam a * f z.2 a)) γ :=
    hsum_int.neg
  have hrew : (fun z : 𝒳 × 𝒳 ↦ dualTilt c f lam z.1 z.2) =
      fun z : 𝒳 × 𝒳 ↦ -(∑ a : Fin A, lam a * f z.2 a) - c z :=
    funext fun z ↦ rfl
  rw [hrew, integral_sub hneg_int hc_int, integral_neg,
    integral_finsetSum Finset.univ fun a _ ↦ hf_int a]
  congr 2
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_const_mul]
  have hmap : ∫ z, f z.2 a ∂γ = ∫ y, f y a ∂Measure.map Prod.snd γ :=
    (integral_map (μ := γ) measurable_snd.aemeasurable
      ((measurable_pi_apply a).comp hf_meas).aestronglyMeasurable).symm
  change lam a * ∫ z, f z.2 a ∂γ = lam a * ∫ y, f y a ∂Measure.map Prod.snd γ
  rw [hmap]

/-- Weak duality: for every `\lambda \in \mathbb{R}_{\ge 0}^A` and every
primal-feasible plan `\gamma \in \mathcal{U}(\mu_1)` with `\gamma_2 \in \mathcal{P}_f`,
`\varphi^*(\lambda) \le \langle \gamma, c \rangle + \varepsilon D_{\mathrm{KL}}(\gamma \| \mu_1
\otimes \mu_2)`. -/
theorem weak_duality {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    {lam : Fin A → ℝ} (hlam : ∀ a, 0 ≤ lam a) {γ : Measure (𝒳 × 𝒳)}
    (hγ : γ ∈ initPreservingPlans initState μ₁) (hγ_snd : γ.snd ∈ momentSet f) :
    ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lam) ≤ primalObj μ₁ μ₂ c ε γ := by
  classical
  by_cases hkl : klDiv γ (μ₁.prod μ₂) = ∞
  · rw [primalObj_eq_top (fun h ↦ h.2 hkl)]
    exact le_top
  · have : IsProbabilityMeasure γ := hγ.1
    obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
    obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
    have hc_int : Integrable c γ :=
      Integrable.of_bound hreg.meas_cost.aestronglyMeasurable M_c (Filter.Eventually.of_forall
        fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hreg.cost_nonneg z)]; exact hMc z)
    have hdual_le : dualValue initState μ₁ μ₂ c f ε lam ≤ dualObj μ₁ μ₂ c f ε lam γ :=
      ((prop1_gibbsCoupling_isDualMinimizer hreg hlog lam).2.2.2 γ hγ hkl).1
    have hobj_eq : dualObj μ₁ μ₂ c f ε lam γ =
        ∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal +
          ∑ a : Fin A, lam a * ∫ y, f y a ∂γ.snd := by
      rw [dualObj_def,
        integral_dualTilt_eq_neg_sum_sub hreg.meas_cost hreg.meas_feat hMc hreg.cost_nonneg hMf]
      ring
    have hsum_nonpos : ∑ a : Fin A, lam a * ∫ y, f y a ∂γ.snd ≤ 0 := by
      refine Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam a) ?_
      simpa using (hγ_snd.2 a).2
    have hle_real : dualValue initState μ₁ μ₂ c f ε lam ≤
        ∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal := by linarith
    rw [primalObj_eq_of hc_int hkl]
    exact ENNReal.ofReal_le_ofReal hle_real

/-- Coercivity of `rescaledDual` on `\mathbb{R}_{\ge 0}^A` under `SlaterFeasible`. -/
theorem rescaledDual_coercive_of_slater {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hslater : SlaterFeasible initState μ₁ μ₂ c f) :
    ∃ r₀ > 0, ∃ C₀ : ℝ, ∀ zeta : Fin A → ℝ, (∀ a, 0 ≤ zeta a) →
      r₀ * (∑ a : Fin A, zeta a) - C₀ ≤ rescaledDual initState μ₁ μ₂ c f ε zeta := by
  have hsl := hslater
  rcases hsl with ⟨r₀, γ₀, hr₀, hγ₀_mem, hkl₀, _, hγ₀_snd⟩
  have : IsProbabilityMeasure γ₀ := hγ₀_mem.1
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  have hlog := integrable_log_fiber_of_klDiv_ne_top
    hreg.meas_fiber hreg.meas_eq_init hγ₀_mem hkl₀
  obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
  refine ⟨r₀, hr₀, (klDiv γ₀ (μ₁.prod μ₂)).toReal + ε⁻¹ * ∫ z, c z ∂γ₀, fun zeta hzeta ↦ ?_⟩
  let lam : Fin A → ℝ := fun a ↦ ε * zeta a
  have hdual_le : dualValue initState μ₁ μ₂ c f ε lam ≤ dualObj μ₁ μ₂ c f ε lam γ₀ :=
    ((prop1_gibbsCoupling_isDualMinimizer hreg hlog lam).2.2.2 γ₀ hγ₀_mem hkl₀).1
  have hobj_eq : dualObj μ₁ μ₂ c f ε lam γ₀ =
      ε * (klDiv γ₀ (μ₁.prod μ₂)).toReal + ∫ z, c z ∂γ₀ +
        ∑ a : Fin A, (ε * zeta a) * ∫ y, f y a ∂γ₀.snd := by
    rw [dualObj_def,
      integral_dualTilt_eq_neg_sum_sub hreg.meas_cost hreg.meas_feat hMc hreg.cost_nonneg hMf]
    ring
  have hsum_le : ∑ a : Fin A, (ε * zeta a) * ∫ y, f y a ∂γ₀.snd ≤
      ε * (-r₀ * ∑ a : Fin A, zeta a) := by
    calc ∑ a : Fin A, (ε * zeta a) * ∫ y, f y a ∂γ₀.snd
        ≤ ∑ a : Fin A, (ε * zeta a) * (-r₀) := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hγ₀_snd.2 a).2 (mul_nonneg hreg.eps_pos.le (hzeta a))
      _ = ε * (-r₀ * ∑ a : Fin A, zeta a) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hbound : dualValue initState μ₁ μ₂ c f ε lam ≤
      ε * ((klDiv γ₀ (μ₁.prod μ₂)).toReal + ε⁻¹ * ∫ z, c z ∂γ₀ - r₀ * ∑ a : Fin A, zeta a) := by
    have h1 := hdual_le.trans_eq hobj_eq
    have h2 : ε * (klDiv γ₀ (μ₁.prod μ₂)).toReal + ∫ z, c z ∂γ₀ +
          ε * (-r₀ * ∑ a : Fin A, zeta a) =
        ε * ((klDiv γ₀ (μ₁.prod μ₂)).toReal + ε⁻¹ * ∫ z, c z ∂γ₀ - r₀ * ∑ a : Fin A, zeta a) := by
      field_simp [hreg.eps_pos.ne']
      ring
    linarith
  rw [rescaledDual_def]
  change -ε⁻¹ * dualValue initState μ₁ μ₂ c f ε lam ≥ _
  have hmul := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hreg.eps_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hreg.eps_pos.ne', one_mul] at hmul
  linarith

private lemma integrable_log_fiber_of_slater {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hslater : SlaterFeasible initState μ₁ μ₂ c f) :
    Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁ := by
  rcases hslater with ⟨_, γ₀, _, hγ₀_mem, hkl₀, _, _⟩
  have : IsProbabilityMeasure μ₁ := hreg.prob_fst
  have : IsProbabilityMeasure μ₂ := hreg.prob_snd
  exact integrable_log_fiber_of_klDiv_ne_top hreg.meas_fiber hreg.meas_eq_init hγ₀_mem hkl₀

/-- Existence of a minimizer `\zeta^* \in \mathbb{R}_{\ge 0}^A` of `rescaledDual` under
`MCOTRegularity` and `SlaterFeasible`. -/
theorem exists_dualMinimizer_nonneg {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hslater : SlaterFeasible initState μ₁ μ₂ c f) :
    ∃ zetaStar : Fin A → ℝ, (∀ a, 0 ≤ zetaStar a) ∧
      IsMinOn (rescaledDual initState μ₁ μ₂ c f ε) {zeta : Fin A → ℝ | ∀ a, 0 ≤ zeta a}
        zetaStar := by
  have hlog := integrable_log_fiber_of_slater hreg hslater
  obtain ⟨r₀, hr₀, C₀, hcoerc⟩ := rescaledDual_coercive_of_slater hreg hslater
  let J := rescaledDual initState μ₁ μ₂ c f ε
  let Rbox : ℝ := max 0 ((J 0 + C₀ + 1) / r₀)
  have hRbox0 : 0 ≤ Rbox := le_max_left _ _
  let K : Set (Fin A → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 Rbox
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, hRbox0⟩⟩
  have hJ_cont : Continuous J :=
    continuous_iff_continuousAt.mpr fun z ↦ (hasFDerivAt_rescaledDual hreg hlog z).continuousAt
  obtain ⟨zetaStar, hzetaK, hminK⟩ := hK_compact.exists_isMinOn hK_ne hJ_cont.continuousOn
  refine ⟨zetaStar, fun a ↦ (hzetaK a (Set.mem_univ a)).1, fun zeta hzeta ↦ ?_⟩
  by_cases hmem : zeta ∈ K
  · exact hminK hmem
  · simp only [K, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, not_forall, not_and,
      not_le] at hmem
    obtain ⟨a₀, ha₀⟩ := hmem
    have ha₀_gt : Rbox < zeta a₀ := ha₀ (hzeta a₀)
    have hsum_gt : (J 0 + C₀ + 1) / r₀ < ∑ a : Fin A, zeta a := by
      have hle_sum : zeta a₀ ≤ ∑ a : Fin A, zeta a :=
        Finset.single_le_sum (fun a _ ↦ hzeta a) (Finset.mem_univ a₀)
      exact lt_of_le_of_lt (le_max_right 0 _) (lt_of_lt_of_le ha₀_gt hle_sum)
    have hJ_gt : J 0 + 1 < J zeta := by
      have hmul : J 0 + C₀ + 1 < r₀ * ∑ a : Fin A, zeta a := by
        rwa [div_lt_iff₀ hr₀, mul_comm] at hsum_gt
      linarith [hcoerc zeta hzeta]
    have h0K : (0 : Fin A → ℝ) ∈ K := fun _ _ ↦ ⟨le_rfl, hRbox0⟩
    exact le_trans (hminK h0K) (by linarith)

/-- KKT optimality conditions for any nonnegative minimizer `\zeta^*` of `rescaledDual`:
primal feasibility `\pi^{\lambda^*}_2 \in \mathcal{P}_f`, complementary slackness, and exact
matching of dual and primal objective values. -/
theorem kkt_of_dualMinimizer {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    {zetaStar : Fin A → ℝ} (hzeta_nonneg : ∀ a, 0 ≤ zetaStar a)
    (hmin : IsMinOn (rescaledDual initState μ₁ μ₂ c f ε) {zeta : Fin A → ℝ | ∀ a, 0 ≤ zeta a}
      zetaStar) :
    let lamStar : Fin A → ℝ := fun a ↦ ε * zetaStar a
    (∀ a, 0 ≤ lamStar a) ∧
    (gibbsCoupling initState μ₁ μ₂ c f ε lamStar).snd ∈ momentSet f ∧
    (∀ a : Fin A, lamStar a *
      ∫ y, f y a ∂(gibbsMarginal initState μ₁ μ₂ c f ε lamStar) = 0) ∧
    ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lamStar) =
      primalObj μ₁ μ₂ c ε (gibbsCoupling initState μ₁ μ₂ c f ε lamStar) := by
  classical
  dsimp only
  set lamStar : Fin A → ℝ := fun a ↦ ε * zetaStar a
  have hlam_nonneg : ∀ a, 0 ≤ lamStar a := fun a ↦ mul_nonneg hreg.eps_pos.le (hzeta_nonneg a)
  let πStar := gibbsCoupling initState μ₁ μ₂ c f ε lamStar
  let μStar := gibbsMarginal initState μ₁ μ₂ c f ε lamStar
  have hπStar_mem := gibbsCoupling_mem_initPreservingPlans hreg lamStar
  have hπStar_kl := gibbsCoupling_klDiv_ne_top hreg hlog lamStar
  have hπStar_snd : πStar.snd = μStar := gibbsCoupling_snd_eq_gibbsMarginal hreg lamStar
  have : IsProbabilityMeasure πStar := hπStar_mem.1
  have : IsProbabilityMeasure μStar := gibbsMarginal_isProbabilityMeasure hreg lamStar
  obtain ⟨M_c, _, hMc⟩ := hreg.cost_bdd
  obtain ⟨M_f, _, hMf⟩ := hreg.feat_bdd
  have hf_int : ∀ a : Fin A, Integrable (fun y ↦ f y a) μStar := fun a ↦
    Integrable.of_bound ((measurable_pi_apply a).comp hreg.meas_feat).aestronglyMeasurable M_f
      (Filter.Eventually.of_forall fun y ↦ Real.norm_eq_abs _ ▸ hMf y a)
  have hprimal_le : ∀ a : Fin A, ∫ y, f y a ∂μStar ≤ 0 := by
    intro a
    let e : Fin A → ℝ := Pi.single a 1
    let g : ℝ → ℝ := fun t ↦ rescaledDual initState μ₁ μ₂ c f ε (zetaStar + t • e)
    have hderiv : HasDerivAt g ((rescaledDualGrad initState μ₁ μ₂ c f ε zetaStar) e) 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ zetaStar + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add zetaStar
      have hz0 : zetaStar = zetaStar + (0 : ℝ) • e := by simp
      have hf0 : HasFDerivAt (rescaledDual initState μ₁ μ₂ c f ε)
          (rescaledDualGrad initState μ₁ μ₂ c f ε zetaStar) (zetaStar + (0 : ℝ) • e) :=
        hz0 ▸ hasFDerivAt_rescaledDual hreg hlog zetaStar
      exact hf0.comp_hasDerivAt 0 hpath
    have htend_oi : Tendsto (slope g 0) (𝓝[>] (0 : ℝ))
        (nhds ((rescaledDualGrad initState μ₁ μ₂ c f ε zetaStar) e)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono _ fun t ht ↦ ne_of_gt ht)
    have hlim : 0 ≤ (rescaledDualGrad initState μ₁ μ₂ c f ε zetaStar) e := by
      refine ge_of_tendsto htend_oi ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hmem : zetaStar + t • e ∈ {z : Fin A → ℝ | ∀ b, 0 ≤ z b} := fun b ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
        by_cases hba : b = a
        · subst hba; simp [Pi.single_eq_same]; linarith [hzeta_nonneg b]
        · simp [Pi.single_eq_of_ne hba, hzeta_nonneg b]
      rw [slope_def_field, sub_zero]
      have hg0 : g 0 = rescaledDual initState μ₁ μ₂ c f ε zetaStar := by simp [g]
      exact div_nonneg (sub_nonneg.mpr (hg0 ▸ hmin hmem)) ht.le
    rw [rescaledDualGrad_apply hreg] at hlim
    have hsum : ∀ y : 𝒳, (∑ b : Fin A, e b * f y b) = f y a := fun y ↦ by
      rw [Finset.sum_eq_single a] <;> simp +contextual [e]
    simp_rw [hsum] at hlim
    linarith
  have hcomp_slack : ∀ a : Fin A, lamStar a * ∫ y, f y a ∂μStar = 0 := by
    intro a
    rcases eq_or_lt_of_le (hzeta_nonneg a) with h0 | hpos
    · simp [lamStar, ← h0]
    · let e : Fin A → ℝ := Pi.single a (-1)
      let g : ℝ → ℝ := fun t ↦ rescaledDual initState μ₁ μ₂ c f ε (zetaStar + t • e)
      have hderiv : HasDerivAt g ((rescaledDualGrad initState μ₁ μ₂ c f ε zetaStar) e) 0 := by
        have hpath : HasDerivAt (fun t : ℝ ↦ zetaStar + t • e) e 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add zetaStar
        have hz0 : zetaStar = zetaStar + (0 : ℝ) • e := by simp
        have hf0 : HasFDerivAt (rescaledDual initState μ₁ μ₂ c f ε)
            (rescaledDualGrad initState μ₁ μ₂ c f ε zetaStar) (zetaStar + (0 : ℝ) • e) :=
          hz0 ▸ hasFDerivAt_rescaledDual hreg hlog zetaStar
        exact hf0.comp_hasDerivAt 0 hpath
      have htend_oi : Tendsto (slope g 0) (𝓝[>] (0 : ℝ))
          (nhds ((rescaledDualGrad initState μ₁ μ₂ c f ε zetaStar) e)) :=
        (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono _ fun t ht ↦ ne_of_gt ht)
      have hmem_nhds : Set.Ioo (0 : ℝ) (zetaStar a) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT hpos
      have hnonneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 t := by
        filter_upwards [hmem_nhds] with t ht
        have hmem : zetaStar + t • e ∈ {z : Fin A → ℝ | ∀ b, 0 ≤ z b} := fun b ↦ by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]
          by_cases hba : b = a
          · subst hba; simp [Pi.single_eq_same]; linarith [ht.2]
          · simp [Pi.single_eq_of_ne hba, hzeta_nonneg b]
        rw [slope_def_field, sub_zero]
        have hg0 : g 0 = rescaledDual initState μ₁ μ₂ c f ε zetaStar := by simp [g]
        exact div_nonneg (sub_nonneg.mpr (hg0 ▸ hmin hmem)) ht.1.le
      have hlim := ge_of_tendsto htend_oi hnonneg_ev
      rw [rescaledDualGrad_apply hreg] at hlim
      have hsum : ∀ y : 𝒳, (∑ b : Fin A, e b * f y b) = -f y a := fun y ↦ by
        rw [Finset.sum_eq_single a] <;> simp +contextual [e]
      simp_rw [hsum, integral_neg, neg_neg] at hlim
      have heq0 : ∫ y, f y a ∂μStar = 0 := le_antisymm (hprimal_le a) hlim
      simp [heq0]
  have hc_int : Integrable c πStar :=
    Integrable.of_bound hreg.meas_cost.aestronglyMeasurable M_c (Filter.Eventually.of_forall fun z ↦
      by rw [Real.norm_eq_abs, abs_of_nonneg (hreg.cost_nonneg z)]; exact hMc z)
  have hdual_eq_primal :
      dualValue initState μ₁ μ₂ c f ε lamStar =
        ∫ z, c z ∂πStar + ε * (klDiv πStar (μ₁.prod μ₂)).toReal := by
    rw [← (prop1_gibbsCoupling_isDualMinimizer hreg hlog lamStar).2.2.1, dualObj_def,
      integral_dualTilt_eq_neg_sum_sub hreg.meas_cost hreg.meas_feat hMc hreg.cost_nonneg hMf,
      hπStar_snd]
    simp_rw [hcomp_slack, Finset.sum_const_zero]
    ring
  refine ⟨hlam_nonneg, ?_, hcomp_slack, ?_⟩
  · rw [hπStar_snd]
    exact ⟨inferInstance, fun a ↦ ⟨hf_int a, hprimal_le a⟩⟩
  · rw [primalObj_eq_of hc_int hπStar_kl, hdual_eq_primal]

private lemma strong_duality_gap_of_minimizer {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    {c : 𝒳 × 𝒳 → ℝ} {f : 𝒳 → Fin A → ℝ} {ε : ℝ}
    (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hlog : Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁)
    {zetaStar : Fin A → ℝ} (hzeta_nonneg : ∀ a, 0 ≤ zetaStar a)
    (hmin : IsMinOn (rescaledDual initState μ₁ μ₂ c f ε) {zeta : Fin A → ℝ | ∀ a, 0 ≤ zeta a}
      zetaStar) :
    let lamStar : Fin A → ℝ := fun a ↦ ε * zetaStar a
    primalValue initState μ₁ μ₂ c f ε ≠ ∞ ∧
    0 ≤ dualValue initState μ₁ μ₂ c f ε lamStar ∧
    ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lamStar) =
      primalValue initState μ₁ μ₂ c f ε ∧
    dualValue initState μ₁ μ₂ c f ε lamStar = (primalValue initState μ₁ μ₂ c f ε).toReal := by
  let lamStar : Fin A → ℝ := fun a ↦ ε * zetaStar a
  have hkkt := kkt_of_dualMinimizer hreg hlog hzeta_nonneg hmin
  have hprimal_le_dual : primalValue initState μ₁ μ₂ c f ε ≤
      ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lamStar) := by
    rw [hkkt.2.2.2]
    exact biInf_le _ (gibbsCoupling_mem_initPreservingPlans hreg lamStar) |>.trans
      (iInf_le _ hkkt.2.1)
  have hdual_le_primal : ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lamStar) ≤
      primalValue initState μ₁ μ₂ c f ε :=
    le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hγ_snd ↦
      weak_duality hreg hlog hkkt.1 hγ hγ_snd
  have heq_enn : ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lamStar) =
      primalValue initState μ₁ μ₂ c f ε := le_antisymm hdual_le_primal hprimal_le_dual
  have hne_top : primalValue initState μ₁ μ₂ c f ε ≠ ∞ := by
    rw [← heq_enn]; exact ENNReal.ofReal_ne_top
  have hdual_nonneg : 0 ≤ dualValue initState μ₁ μ₂ c f ε lamStar := by
    have : IsProbabilityMeasure (gibbsCoupling initState μ₁ μ₂ c f ε lamStar) :=
      gibbsCoupling_isProbabilityMeasure hreg lamStar
    rw [← (prop1_gibbsCoupling_isDualMinimizer hreg hlog lamStar).2.2.1, dualObj_def,
      integral_dualTilt_eq_neg_sum_sub hreg.meas_cost hreg.meas_feat hreg.cost_bdd.choose_spec.2
        hreg.cost_nonneg hreg.feat_bdd.choose_spec.2,
      gibbsCoupling_snd_eq_gibbsMarginal hreg lamStar]
    have hcs := hkkt.2.2.1
    dsimp only [lamStar] at hcs ⊢
    simp_rw [hcs, Finset.sum_const_zero]
    have hcost_nn : 0 ≤ ∫ z, c z ∂gibbsCoupling initState μ₁ μ₂ c f ε lamStar :=
      integral_nonneg fun z ↦ hreg.cost_nonneg z
    linarith [hcost_nn,
      mul_nonneg hreg.eps_pos.le (ENNReal.toReal_nonneg
        (a := klDiv (gibbsCoupling initState μ₁ μ₂ c f ε lamStar) (μ₁.prod μ₂)))]
  have heq_real : dualValue initState μ₁ μ₂ c f ε lamStar =
      (primalValue initState μ₁ μ₂ c f ε).toReal := by
    rw [← heq_enn, ENNReal.toReal_ofReal hdual_nonneg]
  exact ⟨hne_top, hdual_nonneg, heq_enn, heq_real⟩

/-- Proposition 1(iii) (`main.tex`, Eq. `\eqref{e:NoGap1S-RMCOT}`):
existence and uniqueness of the dual multiplier `\lambda^* \in \mathbb{R}_{\ge 0}^A` achieving
zero duality gap with `primalValue`. -/
theorem prop1_strong_duality {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hslater : SlaterFeasible initState μ₁ μ₂ c f)
    (hcov : CovNonDegenerate initState μ₁ μ₂ c f ε) :
    ∃! lamStar : Fin A → ℝ, (∀ a, 0 ≤ lamStar a) ∧
      dualValue initState μ₁ μ₂ c f ε lamStar = (primalValue initState μ₁ μ₂ c f ε).toReal := by
  have hlog := integrable_log_fiber_of_slater hreg hslater
  obtain ⟨zetaStar, hzeta_nonneg, hmin⟩ := exists_dualMinimizer_nonneg hreg hslater
  let lamStar : Fin A → ℝ := fun a ↦ ε * zetaStar a
  have hkkt := kkt_of_dualMinimizer hreg hlog hzeta_nonneg hmin
  obtain ⟨_, _, _, heq_real⟩ := strong_duality_gap_of_minimizer hreg hlog hzeta_nonneg hmin
  refine ⟨lamStar, ⟨hkkt.1, heq_real⟩, ?_⟩
  rintro lam ⟨hlam, hlam_eq⟩
  let zeta : Fin A → ℝ := fun a ↦ ε⁻¹ * lam a
  have hzeta_ge : ∀ a, 0 ≤ zeta a := fun a ↦ mul_nonneg (inv_nonneg.mpr hreg.eps_pos.le) (hlam a)
  have hlam_rew : (fun a ↦ ε * zeta a) = lam := funext fun a ↦ by
    simp [zeta, mul_inv_cancel_left₀ hreg.eps_pos.ne']
  have hJ_eq : rescaledDual initState μ₁ μ₂ c f ε zeta =
      rescaledDual initState μ₁ μ₂ c f ε zetaStar := by
    rw [rescaledDual_def, rescaledDual_def, hlam_rew, hlam_eq, heq_real]
  have hmin_zeta : IsMinOn (rescaledDual initState μ₁ μ₂ c f ε) {z : Fin A → ℝ | ∀ a, 0 ≤ z a}
      zeta := fun z hz ↦ by
    rw [hJ_eq]
    exact hmin hz
  have hstrict := rescaledDual_strictConvexOn_nonneg hreg hlog hcov
  have hzeta_eq := hstrict.eq_of_isMinOn hmin_zeta hmin hzeta_ge hzeta_nonneg
  rw [← hlam_rew, hzeta_eq]

/-- Complete primal-dual optimality and uniqueness of `(\lambda^*, \pi^{\lambda^*})`
(`main.tex`, Proposition 1(iii), Eq. `\eqref{e:NoGap1S-RMCOT}`). -/
theorem prop1_primal_dual_optimality {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳} {c : 𝒳 × 𝒳 → ℝ}
    {f : 𝒳 → Fin A → ℝ} {ε : ℝ} (hreg : MCOTRegularity initState μ₁ μ₂ c f ε)
    (hslater : SlaterFeasible initState μ₁ μ₂ c f)
    (hcov : CovNonDegenerate initState μ₁ μ₂ c f ε) :
    ∃ lamStar : Fin A → ℝ, (∀ a, 0 ≤ lamStar a) ∧
      primalValue initState μ₁ μ₂ c f ε ≠ ∞ ∧
      dualValue initState μ₁ μ₂ c f ε lamStar = (primalValue initState μ₁ μ₂ c f ε).toReal ∧
      ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lamStar) =
        primalValue initState μ₁ μ₂ c f ε ∧
      gibbsCoupling initState μ₁ μ₂ c f ε lamStar ∈ initPreservingPlans initState μ₁ ∧
      (gibbsCoupling initState μ₁ μ₂ c f ε lamStar).snd ∈ momentSet f ∧
      (∀ a, lamStar a * ∫ y, f y a ∂(gibbsMarginal initState μ₁ μ₂ c f ε lamStar) = 0) ∧
      primalObj μ₁ μ₂ c ε (gibbsCoupling initState μ₁ μ₂ c f ε lamStar) =
        primalValue initState μ₁ μ₂ c f ε ∧
      (∀ γ ∈ initPreservingPlans initState μ₁, γ.snd ∈ momentSet f →
        primalObj μ₁ μ₂ c ε γ = primalValue initState μ₁ μ₂ c f ε →
        γ = gibbsCoupling initState μ₁ μ₂ c f ε lamStar) ∧
      (∀ lam : Fin A → ℝ, (∀ a, 0 ≤ lam a) →
        dualValue initState μ₁ μ₂ c f ε lam = (primalValue initState μ₁ μ₂ c f ε).toReal →
        lam = lamStar) := by
  classical
  have hlog := integrable_log_fiber_of_slater hreg hslater
  obtain ⟨zetaStar, hzeta_nonneg, hmin⟩ := exists_dualMinimizer_nonneg hreg hslater
  let lamStar : Fin A → ℝ := fun a ↦ ε * zetaStar a
  have hkkt := kkt_of_dualMinimizer hreg hlog hzeta_nonneg hmin
  obtain ⟨hne_top, hdual_nonneg, heq_enn, heq_real⟩ :=
    strong_duality_gap_of_minimizer hreg hlog hzeta_nonneg hmin
  obtain ⟨lamU, _, huniq⟩ := prop1_strong_duality hreg hslater hcov
  have heqU : lamStar = lamU := huniq lamStar ⟨hkkt.1, heq_real⟩
  refine ⟨lamStar, hkkt.1, hne_top, heq_real, heq_enn,
    gibbsCoupling_mem_initPreservingPlans hreg lamStar, hkkt.2.1, hkkt.2.2.1,
    hkkt.2.2.2.symm.trans heq_enn, ?_,
    fun lam hlam hlam_eq ↦ (huniq lam ⟨hlam, hlam_eq⟩).trans heqU.symm⟩
  intro γ hγ hγ_snd hγ_opt
  have hγ_ne_top : primalObj μ₁ μ₂ c ε γ ≠ ∞ := hγ_opt ▸ hne_top
  have hif : Integrable c γ ∧ klDiv γ (μ₁.prod μ₂) ≠ ∞ := by
    by_contra hnot
    exact hγ_ne_top (primalObj_eq_top hnot)
  have hγ_real : ∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal =
      dualValue initState μ₁ μ₂ c f ε lamStar := by
    have heq2 : ENNReal.ofReal (∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal) =
        ENNReal.ofReal (dualValue initState μ₁ μ₂ c f ε lamStar) := by
      rw [heq_enn, ← hγ_opt, primalObj_eq_of hif.1 hif.2]
    have : IsProbabilityMeasure γ := hγ.1
    have hnn : 0 ≤ ∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal :=
      add_nonneg (integral_nonneg fun z ↦ hreg.cost_nonneg z)
        (mul_nonneg hreg.eps_pos.le ENNReal.toReal_nonneg)
    have h2 := congrArg ENNReal.toReal heq2
    rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_ofReal hdual_nonneg] at h2
    exact h2
  have : IsProbabilityMeasure γ := hγ.1
  have hobj_eq : dualObj μ₁ μ₂ c f ε lamStar γ =
      ∫ z, c z ∂γ + ε * (klDiv γ (μ₁.prod μ₂)).toReal +
        ∑ a : Fin A, lamStar a * ∫ y, f y a ∂γ.snd := by
    rw [dualObj_def,
      integral_dualTilt_eq_neg_sum_sub hreg.meas_cost hreg.meas_feat hreg.cost_bdd.choose_spec.2
        hreg.cost_nonneg hreg.feat_bdd.choose_spec.2]
    ring
  have hsum_nonpos : ∑ a : Fin A, lamStar a * ∫ y, f y a ∂γ.snd ≤ 0 :=
    Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonneg_of_nonpos (hkkt.1 a) (hγ_snd.2 a).2
  have hmin_γ := (prop1_gibbsCoupling_isDualMinimizer hreg hlog lamStar).2.2.2 γ hγ hif.2
  have heq_dual : dualObj μ₁ μ₂ c f ε lamStar γ = dualValue initState μ₁ μ₂ c f ε lamStar :=
    le_antisymm (by linarith) hmin_γ.1
  exact hmin_γ.2.mp heq_dual

end Proposition1Part3StrongDuality

end Papers.arxiv_2508_20059
