module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_07134.StandardArrow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Standard Free-Right-Endpoint Investment Examples and Errata

Formalization of `BeispielLinInv`, `BeispielKonInv`, and `Beispiel2Sektoren` (`1-1-PMP.tex`,
`1-4-Arrow.tex`) from Nico Tauchnitz's *Optimal control problems with free right end point*
(`arXiv:2503.07134v1`) under standard Lean axioms, together with source discrepancies
(`1-1-PMP.tex:282`,
`1-4-Arrow.tex:120-122, 130, 140-143`).
-/

public section
namespace Papers.arxiv_2503_07134
open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Shared Piecewise-`C¹`, Positivity, and Open-Domain Arrow Helpers -/
section Helpers
private lemma isPc_ite_const {a b c v₁ v₂ : ℝ} (hac : a < c) (hcb : c < b) :
    IsPiecewiseContinuousOn (fun t ↦ if t < c then v₁ else v₂) a b :=
  (isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) ⟨hac, hcb⟩

private lemma isPc1_pwDeriv_if_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p p₁ p₂ dp₁ dp₂ : ℝ → E} {a c b : ℝ}
    (hp_eq : ∀ t, p t = if t < c then p₁ t else p₂ t) (hac : a < c) (hcb : c < b)
    (hp₁ : ContDiffOn ℝ 1 p₁ (Icc a c)) (hp₂ : ContDiffOn ℝ 1 p₂ (Icc c b)) (hjoin : p₁ c = p₂ c)
    (hd₁ : ∀ t ∈ Icc a c, HasDerivAt p₁ (dp₁ t) t)
    (hd₂ : ∀ t ∈ Icc c b, HasDerivAt p₂ (dp₂ t) t) :
    TauCeti.IsPiecewiseC1On p a b ∧
      ∀ t ∈ Icc a b, pwDeriv p b t = if t < c then dp₁ t else dp₂ t := by
  refine ⟨(funext hp_eq) ▸ ((TauCeti.IsPiecewiseC1On.of_contDiffOn (uIcc_of_le hac.le ▸ hp₁)).if_le
    (TauCeti.IsPiecewiseC1On.of_contDiffOn (uIcc_of_le hcb.le ▸ hp₂)) hac.le hcb.le hjoin).congr
    fun t _ ↦ by rcases lt_trichotomy t c with h | rfl | h <;>
      [simp [h, h.le]; simp [hjoin]; simp [h.asymm, h.not_ge]], fun t ht ↦ ?_⟩
  have hdw : ∀ {s : Set ℝ} {q : ℝ → E} {dq : E}, p =ᶠ[𝓝[s] t] q → p t = q t →
      HasDerivAt q dq t → UniqueDiffWithinAt ℝ s t → derivWithin p s t = dq :=
    fun hf hq hd hu ↦ (Filter.EventuallyEq.derivWithin_eq hf hq).trans
      (hd.hasDerivWithinAt.derivWithin hu)
  by_cases htc : t < c
  · rw [ite_eq_left htc, pwDeriv_of_lt (htc.trans hcb)]
    exact hdw (eventually_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds htc)) fun _ hs ↦ by
      rw [hp_eq, ite_eq_left (mem_Iio.mp hs)]) (hp_eq t ▸ ite_eq_left htc)
      (hd₁ t ⟨ht.1, htc.le⟩) (uniqueDiffWithinAt_Ici t)
  · have hct : c ≤ t := not_lt.mp htc; rw [ite_eq_right htc]
    rcases ht.2.eq_or_lt with rfl | htb
    · rw [pwDeriv_of_ge le_rfl]; exact hdw (eventually_of_mem (nhdsWithin_le_nhds
        (Ioi_mem_nhds hcb)) fun _ hs ↦ by rw [hp_eq, ite_eq_right (not_lt.mpr (mem_Ioi.mp hs).le)])
        (hp_eq t ▸ ite_eq_right hcb.not_gt) (hd₂ t ⟨hcb.le, le_rfl⟩) (uniqueDiffWithinAt_Iic t)
    · rw [pwDeriv_of_lt htb]; exact hdw (eventually_of_mem self_mem_nhdsWithin fun _ hs ↦ by
        rw [hp_eq, ite_eq_right (not_lt.mpr (le_trans hct (mem_Ici.mp hs)))])
        (hp_eq t ▸ ite_eq_right htc) (hd₂ t ⟨hct, ht.2⟩) (uniqueDiffWithinAt_Ici t)

private lemma nonneg_rhs_ge {K u φr : ℝ → ℝ} {a b K₀ : ℝ} (hK₀ : 0 < K₀)
    (hKc : ContinuousOn K (Icc a b)) (hu : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hφ : ∀ x, K₀ / 2 ≤ x → 0 ≤ φr x)
    (hK_int : ∀ t ∈ Icc a b, K t = K₀ + ∫ s in a..t, u s * φr (K s)) :
    ∀ t ∈ Icc a b, K₀ ≤ K t := by
  have hint : ∀ r ∈ Icc a b, (∀ s ∈ Ioo a r, K₀ / 2 ≤ K s) → 0 ≤ ∫ s in a..r, u s * φr (K s) :=
    fun r hr hbd ↦ by
      rw [intervalIntegral.integral_of_le hr.1]
      exact integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton r)) fun s hne hs ↦
          mul_nonneg (hu s ⟨hs.1.le, hs.2.trans hr.2⟩)
            (hφ (K s) (hbd s ⟨hs.1, hs.2.lt_of_ne hne⟩))))
  have hhalf : ∀ t ∈ Icc a b, K₀ / 2 < K t := by
    by_contra hcon; push Not at hcon
    obtain ⟨τ, hτ_m, hτ_le⟩ := (isCompact_Icc.of_isClosed_subset (hKc.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) fun _ h ↦ h.1).exists_isLeast hcon
    linarith [hK_int τ hτ_m.1, show K τ ≤ K₀ / 2 from hτ_m.2, hint τ hτ_m.1 fun s hs ↦ by
      by_contra hlt
      exact hs.2.not_ge (hτ_le ⟨⟨hs.1.le, hs.2.le.trans hτ_m.1.2⟩, le_of_not_ge hlt⟩)]
  exact fun t ht ↦
    by linarith [hK_int t ht, hint t ht fun s hs ↦ (hhalf s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le]

private lemma aff_unit_sup {F : ℝ → ℝ} {a b : ℝ} (hF : ∀ u, F u = a * u + b) :
    BddAbove (F '' Icc 0 1) ∧ sSup (F '' Icc 0 1) = max b (a + b) := by
  have hle : ∀ y ∈ (fun u : ℝ ↦ a * u + b) '' Icc 0 1, y ≤ max b (a + b) := by
    rintro _ ⟨u, hu, rfl⟩; nlinarith [hu.1, hu.2, le_max_left b (a + b), le_max_right b (a + b)]
  rw [show F '' Icc 0 1 = (fun u ↦ a * u + b) '' Icc 0 1 by simp only [funext hF]]
  exact ⟨⟨_, hle⟩, csSup_eq_of_forall_le_of_forall_lt_exists_gt
    ⟨b, 0, left_mem_Icc.mpr zero_le_one, by ring⟩ hle fun _ hw ↦ (lt_max_iff.mp hw).elim
    (fun h ↦ ⟨b, ⟨0, left_mem_Icc.mpr zero_le_one, by ring⟩, h⟩)
    fun h ↦ ⟨a + b, ⟨1, right_mem_Icc.mpr zero_le_one, by ring⟩, h⟩⟩

private lemma not_concaveOn_univ_of_mid {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (x : E) (h : 2 * f 0 < f x + f (-x)) : ¬ ConcaveOn ℝ Set.univ f := fun hc ↦ by
  have hm := hc.2 (mem_univ x) (mem_univ (-x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 by simp, smul_eq_mul, smul_eq_mul] at hm
  linarith

private lemma arrow_local_global_pmp {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] [TopologicalSpace X] {P : StandardControlProblem E X} {x_star p : ℝ → E}
    {u_star : ℝ → X} {V : Set E} {γ : ℝ} (hS : P.S = fun _ ↦ 0) (hV : IsOpen V)
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsLipRegularWith x_star γ)
    (hball : ∀ t ∈ Icc P.t₀ P.t₁, Metric.ball (x_star t) γ ⊆ V)
    (hadm_V : ∀ x u, P.IsAdmissible x u → ∀ t ∈ Icc P.t₀ P.t₁, x t ∈ V)
    (hf_pc : ∀ x u, P.IsAdmissible x u →
      IsPiecewiseContinuousOn (fun t ↦ P.f t (x t) (u t)) P.t₀ P.t₁)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁) (hp_T : p P.t₁ = 0)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x ∈ V,
      BddAbove ((fun u ↦ standardPontryagin P.φ P.f t x u (p t)) '' P.U))
    (hpw : ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
      -gradient (fun z ↦ standardPontryagin P.φ P.f t z (u_star t) (p t)) (x_star t))
    (hmax : ∀ t ∈ Icc P.t₀ P.t₁, ∀ v ∈ P.U, standardPontryagin P.φ P.f t (x_star t) v (p t) ≤
      standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t))
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ V (fun x ↦ standardHamiltonian P t x (p t))) :
    P.IsStrongLocalMin x_star u_star ∧ P.IsGlobalMin x_star u_star ∧
    (∃ p₀ : ℝ → E, TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ ∧ p₀ P.t₁ = 0 ∧
      EqOn p₀ p (Icc P.t₀ P.t₁)) ∧
    ∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ → q P.t₁ = 0 →
      (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), HasDerivAt q
        (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (q t)) (x_star t)) t) →
      EqOn q p (Icc P.t₀ P.t₁) := by
  have hadm' := (P.isAdmissible_iff _ _).mp hadm; have ht := hadm'.1
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have hg0 : gradient P.S (x_star P.t₁) = 0 :=
    hS ▸ (hasGradientAt_const (c := (0 : ℝ)) (x := x_star P.t₁)).gradient
  have hq_end : ∀ {q : ℝ → E}, q P.t₁ = 0 → q P.t₁ = -gradient P.S (x_star P.t₁) :=
    fun hq ↦ by rw [hq, hg0, neg_zero]
  have hloc := (arrow_sufficient_condition hadm hreg hp (fun t hm x hx ↦ hbdd t hm x
    (hball t hm hx)) (eventually_of_mem (ae_restrict_mem measurableSet_Icc) fun _ h ↦ hpw _ h)
    (hq_end hp_T) (eventually_of_mem (ae_restrict_mem measurableSet_Icc) fun _ h ↦ hmax _ h)
    (fun t hm ↦ (hconc t hm).subset (hball t hm) (convex_ball _ _))
    (hS ▸ convexOn_const (0 : ℝ) (convex_ball _ _))).2
  have hglob : P.IsGlobalMin x_star u_star := (P.isGlobalMin_iff _ _).mpr ⟨hadm, fun x u hx ↦ by
    have hx' := (P.isAdmissible_iff _ _).mp hx; have hdx := hx'.2.1.sub hadm'.2.1
    have hcs : ∀ {g : ℝ → E}, TauCeti.IsPiecewiseC1On g P.t₀ P.t₁ →
        IsPiecewiseContinuousOn g P.t₀ P.t₁ :=
      fun hg ↦ isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le ht.le ▸ hg.continuousOn)
    have hlhs : IsPiecewiseContinuousOn (fun t ↦ ⟪pwDeriv p P.t₁ t, x t - x_star t⟫_ℝ +
        ⟪p t, pwDeriv (fun s ↦ x s - x_star s) P.t₁ t⟫_ℝ) P.t₀ P.t₁ :=
      (((isPiecewiseContinuousOn_pwDeriv hp ht.le).prodMk (hcs hdx)).comp_continuous
        (continuous_inner (𝕜 := ℝ))).add (((hcs hp).prodMk
        (isPiecewiseContinuousOn_pwDeriv hdx ht.le)).comp_continuous (continuous_inner (𝕜 := ℝ)))
    have hint := intervalIntegral.integral_mono_ae_restrict ht.le (hlhs.intervalIntegrable ht.le)
      (((hf_pc x u hx).sub (hf_pc x_star u_star hadm)).intervalIntegrable ht.le) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t hm
      have hus := hadm'.2.2.2.1 hm
      have hH : standardPontryagin P.φ P.f t (x_star t) (u_star t) (p t) =
          standardHamiltonian P t (x_star t) (p t) := (standardHamiltonian_apply P t _ (p t)) ▸
        le_antisymm (le_csSup (hbdd t hm _ (hball t hm (mem_ball_self hreg'.1)))
          (mem_image_of_mem _ hus)) (csSup_le ⟨_, mem_image_of_mem _ hus⟩
          fun _ ⟨v, hv, e⟩ ↦ e ▸ hmax t hm v hv)
      have hd := hreg'.2.2.2.1 t hm (x_star t) (by simpa using hreg'.1) (u_star t)
      have hg := hasGradientAt_standardPontryagin (p t) hd.2.hasFDerivAt hd.1.hasFDerivAt
      have harrow := arrow_subgradient_of_concaveOn hV (hball t hm (mem_ball_self hreg'.1))
        (hconc t hm) (hg.gradient ▸ hg) (fun z hz ↦ (standardHamiltonian_apply P t z (p t)) ▸
          le_csSup (hbdd t hm z hz) (mem_image_of_mem _ hus)) hH (x t) (hadm_V x u hx t hm)
      have hle_xt : standardPontryagin P.φ P.f t (x t) (u t) (p t) ≤
          standardHamiltonian P t (x t) (p t) := (standardHamiltonian_apply P t _ (p t)) ▸
        le_csSup (hbdd t hm (x t) (hadm_V x u hx t hm)) (mem_image_of_mem _ (hx'.2.2.2.1 hm))
      rw [pwDeriv_sub_of_isPiecewiseC1On ht hx'.2.1 hadm'.2.1 hm, hx'.2.2.2.2.2 t hm,
        hadm'.2.2.2.2.2 t hm, inner_sub_right (p t), hpw t hm, inner_neg_left]
      linarith [hH, hle_xt, harrow, standardPontryagin_apply P.φ P.f t (x t) (u t) (p t),
        standardPontryagin_apply P.φ P.f t (x_star t) (u_star t) (p t)])
    rw [intervalIntegral_inner_pwDeriv_eq_sub hp hdx ht.le, intervalIntegral.integral_sub
      ((hf_pc x u hx).intervalIntegrable ht.le)
      ((hf_pc x_star u_star hadm).intervalIntegrable ht.le), hx'.2.2.2.2.1, hadm'.2.2.2.2.1,
      sub_self, inner_zero_right, hp_T, inner_zero_left] at hint
    simp only [StandardControlProblem.objective_apply, hS, add_zero]; linarith⟩
  obtain ⟨p₀, hp₀_pc1, hp₀_end, _, ⟨F₀, _, hF₀_d, _⟩, _, hp_uniq⟩ :=
    pontryagin_maximum_principle hloc ((P.isLipRegular_iff _).mpr ⟨γ, hreg⟩)
  obtain ⟨Fp, _, hFp⟩ := exists_finset_pwDeriv_eq_deriv hp ht.le
  have huniq : ∀ q : ℝ → E, TauCeti.IsPiecewiseC1On q P.t₀ P.t₁ → q P.t₁ = 0 →
      (∃ F : Finset ℝ, ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), HasDerivAt q (-gradient
        (fun y ↦ standardPontryagin P.φ P.f t y (u_star t) (q t)) (x_star t)) t) →
      EqOn q p (Icc P.t₀ P.t₁) := fun q hq_pc1 hq_T hq_d t ht' ↦
    (hp_uniq q hq_pc1 (hq_end hq_T) hq_d ht').trans (hp_uniq p hp (hq_end hp_T) ⟨Fp, fun s hs ↦ by
      have h := hFp s hs; rw [hpw s (Ioo_subset_Icc_self hs.1)] at h
      exact h.2 ▸ h.1.hasDerivAt⟩ ht').symm
  exact ⟨hloc, hglob, ⟨p₀, hp₀_pc1, by simpa [hg0] using hp₀_end,
    huniq p₀ hp₀_pc1 (by simpa [hg0] using hp₀_end) ⟨F₀, hF₀_d⟩⟩, huniq⟩

private lemma scalar_inv_admissible {P : StandardControlProblem ℝ ℝ} {ψ K₁ uStar KStar : ℝ → ℝ}
    {K₀ K₂ τ T : ℝ} (hP : P = ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * ψ K),
      (fun _ K u ↦ u * ψ K), fun _ ↦ 0⟩) (hu : ∀ s, uStar s = if s < τ then 1 else 0)
    (hK : ∀ s, KStar s = if s < τ then K₁ s else K₂) (hτ0 : 0 < τ) (hτT : τ < T)
    (hK₁ : ContDiffOn ℝ 1 K₁ (Icc 0 τ)) (hjoin : K₁ τ = K₂)
    (hd₁ : ∀ t ∈ Icc 0 τ, HasDerivAt K₁ (ψ (K₁ t)) t) (hK0 : K₁ 0 = K₀) :
    P.IsAdmissible KStar uStar := by
  subst hP
  obtain ⟨hK_pc1, hK_pw⟩ := isPc1_pwDeriv_if_lt hK hτ0 hτT hK₁ contDiffOn_const hjoin hd₁
    fun t _ ↦ hasDerivAt_const t K₂
  rw [StandardControlProblem.isAdmissible_iff]
  exact ⟨hτ0.trans hτT, hK_pc1, funext hu ▸ isPc_ite_const hτ0 hτT, fun _ _ ↦ by
    rw [hu]; split_ifs <;> norm_num, by rw [hK, ite_eq_left hτ0, hK0],
    fun t ht ↦ by rw [hK_pw t ht, hu]; by_cases hlt : t < τ <;> simp [hlt, hK]⟩

private lemma scalar_inv_adm_ge {P : StandardControlProblem ℝ ℝ} {ψ : ℝ → ℝ} {K₀ T : ℝ}
    (hP : P = ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * ψ K), (fun _ K u ↦ u * ψ K),
      fun _ ↦ 0⟩) (hK₀ : 0 < K₀) (hψ_nn : ∀ x, K₀ / 2 ≤ x → 0 ≤ ψ x) (hψ_all : Continuous ψ)
    {K u : ℝ → ℝ} (hadm : P.IsAdmissible K u) : ∀ t ∈ Icc 0 T, K₀ ≤ K t := by
  subst hP; have h := (StandardControlProblem.isAdmissible_iff _ _ _).mp hadm
  have hKc := uIcc_of_le h.1.le ▸ h.2.1.continuousOn
  exact nonneg_rhs_ge (u := u) hK₀ hKc (fun t ht ↦ (h.2.2.2.1 ht).1) hψ_nn
    ((StandardControlProblem.pwDeriv_eq_iff_integral_eq _ h.1 h.2.1 h.2.2.2.2.1
      ((h.2.2.1.prodMk ((isPiecewiseContinuousOn_of_continuousOn hKc).comp_continuous
        hψ_all)).comp_continuous continuous_mul)).mp h.2.2.2.2.2)

private lemma scalar_inv_lipReg {P : StandardControlProblem ℝ ℝ} {ψ ψ' KStar : ℝ → ℝ}
    {S : Set ℝ} {K₀ T γ : ℝ} (hP : P = ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * ψ K),
      (fun _ K u ↦ u * ψ K), fun _ ↦ 0⟩) (hγ : 0 < γ)
    (hstrip : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ‖x - KStar t‖ < γ → x ∈ S)
    (hψ_c : ContinuousOn ψ S) (hψ'_c : ContinuousOn ψ' S) (hψ_d : ∀ x ∈ S, HasDerivAt ψ (ψ' x) x) :
    P.IsLipRegularWith KStar γ ∧ P.IsLipRegular KStar := by
  subst hP
  have hc : ∀ {g : ℝ → ℝ}, ContinuousOn g S → ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.2.1)
      {q | q.1 ∈ Icc 0 T ∧ ‖q.2.1 - KStar q.1‖ < γ} :=
    fun hg ↦ hg.comp continuous_snd.fst.continuousOn fun q hq ↦ hstrip q.1 hq.1 q.2.1 hq.2
  have hd : ∀ t ∈ Icc 0 T, ∀ x : ℝ, ‖x - KStar t‖ < γ → ∀ u : ℝ,
      HasDerivAt (fun y ↦ -(1 - u) * ψ y) (-(1 - u) * ψ' x) x ∧
      HasDerivAt (fun y ↦ u * ψ y) (u * ψ' x) x := fun t ht x hx u ↦
    ⟨(hψ_d x (hstrip t ht x hx)).const_mul _, (hψ_d x (hstrip t ht x hx)).const_mul _⟩
  let P₀ : StandardControlProblem ℝ ℝ :=
    ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * ψ K), (fun _ K u ↦ u * ψ K), fun _ ↦ 0⟩
  have hreg : P₀.IsLipRegularWith KStar γ :=
    (P₀.isLipRegularWith_iff _ _).mpr ⟨hγ,
      ((continuousOn_const (c := (1 : ℝ))).sub continuous_snd.snd.continuousOn).neg.mul
        (hc hψ_c), continuous_snd.snd.continuousOn.mul (hc hψ_c),
      fun t ht x hx u ↦ ⟨(hd t ht x hx u).1.differentiableAt, (hd t ht x hx u).2.differentiableAt⟩,
      ((((continuousOn_const (c := (1 : ℝ))).sub continuous_snd.snd.continuousOn).neg.mul
        (hc hψ'_c)).smul (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))).congr
        fun q hq ↦ by
          dsimp only [P₀]; rw [(hd q.1 hq.1 q.2.1 hq.2 q.2.2).1.hasFDerivAt.fderiv]; ext; simp,
      ((continuous_snd.snd.continuousOn.mul (hc hψ'_c)).smul
        (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ))).congr fun q hq ↦ by
          dsimp only [P₀]; rw [(hd q.1 hq.1 q.2.1 hq.2 q.2.2).2.hasFDerivAt.fderiv]; ext; simp,
      contDiffAt_const⟩
  exact ⟨hreg, (P₀.isLipRegular_iff _).mpr ⟨γ, hreg⟩⟩

private lemma scalar_inv_objective {P : StandardControlProblem ℝ ℝ} {ψ KStar uStar : ℝ → ℝ}
    {K₀ τ T val : ℝ} (hP : P = ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * ψ K),
      (fun _ K u ↦ u * ψ K), fun _ ↦ 0⟩) (hu : ∀ s, uStar s = if s < τ then 1 else 0)
    (hτ0 : 0 < τ) (hτT : τ < T) (hconst : ∀ t, ¬ t < τ → ψ (KStar t) = val) :
    P.objective KStar uStar = -((T - τ) * val) ∧
      ∫ t in (0 : ℝ)..T, (1 - uStar t) * ψ (KStar t) = (T - τ) * val := by
  subst hP
  have hi_pc := (isPc_ite_const (v₁ := 0) (v₂ := val) hτ0 hτT).intervalIntegrable (hτ0.trans hτT).le
  have hm : τ ∈ uIcc 0 T := mem_uIcc.mpr (.inl ⟨hτ0.le, hτT.le⟩)
  have hi : ∫ t in (0 : ℝ)..T, (1 - uStar t) * ψ (KStar t) = (T - τ) * val := by
    rw [intervalIntegral.integral_congr fun t _ ↦ show (1 - uStar t) * ψ (KStar t) =
        if t < τ then (0 : ℝ) else val by rw [hu]; split_ifs with h <;> [simp; rw [sub_zero,
      one_mul, hconst t h]], ← intervalIntegral.integral_add_adjacent_intervals
      (hi_pc.mono_set (uIcc_subset_uIcc left_mem_uIcc hm))
      (hi_pc.mono_set (uIcc_subset_uIcc hm right_mem_uIcc)),
      (intervalIntegral.integral_congr_ae (Eventually.mono (compl_mem_ae_iff.mpr
        (measure_singleton τ)) fun _ hne hs ↦ ite_eq_left ((uIcc_of_le hτ0.le ▸
        uIoc_subset_uIcc hs).2.lt_of_ne hne))).trans intervalIntegral.integral_zero,
      intervalIntegral.integral_congr fun _ hs ↦ ite_eq_right (not_lt.mpr
        (uIcc_of_le hτT.le ▸ hs).1), intervalIntegral.integral_const, smul_eq_mul, zero_add]
  exact ⟨by
    simp only [StandardControlProblem.objective_apply, neg_mul, intervalIntegral.integral_neg,
      hi, add_zero], hi⟩

private lemma scalar_inv_pmp_arrow {P : StandardControlProblem ℝ ℝ} {ψ KStar uStar p : ℝ → ℝ}
    {τ K₀ T : ℝ} (hP : P = ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * ψ K),
      (fun _ K u ↦ u * ψ K), fun _ ↦ 0⟩) (hu : ∀ s, uStar s = if s < τ then 1 else 0)
    (hK₀ : 0 < K₀) (hψ_pos : ∀ K, 0 < K → 0 < ψ K) (hψ_conc : ConcaveOn ℝ (Ioi (0 : ℝ)) ψ)
    (hψ_cont : ContinuousOn ψ (Ioi (0 : ℝ))) (hadm : P.IsAdmissible KStar uStar)
    (hreg : P.IsLipRegularWith KStar K₀)
    (hadm_ge : ∀ K u, P.IsAdmissible K u → ∀ t ∈ Icc 0 T, K₀ ≤ K t)
    (hp_pc1 : TauCeti.IsPiecewiseC1On p 0 T) (hp_T : p T = 0)
    (hp_pw : ∀ t ∈ Icc 0 T, pwDeriv p T t =
      -gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (KStar t))
    (hp_gt : ∀ t ∈ Ico 0 τ, 1 < p t) (hp_le : ∀ t ∈ Icc τ T, p t ≤ 1) :
    (∀ t ∈ Icc 0 T, ∀ v ∈ P.U, standardPontryagin P.φ P.f t (KStar t) v (p t) ≤
      standardPontryagin P.φ P.f t (KStar t) (uStar t) (p t)) ∧
    (∀ t ∈ Icc 0 T, ∀ K ∈ Ioi (0 : ℝ), standardHamiltonian P t K (p t) =
      if t < τ then p t * ψ K else ψ K) ∧
    P.IsStrongLocalMin KStar uStar ∧ P.IsGlobalMin KStar uStar ∧
    (∃ p₀ : ℝ → ℝ, TauCeti.IsPiecewiseC1On p₀ 0 T ∧ p₀ T = 0 ∧ EqOn p₀ p (Icc 0 T)) ∧
    ∀ q : ℝ → ℝ, TauCeti.IsPiecewiseC1On q 0 T → q T = 0 →
      (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt q
        (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (q t)) (KStar t)) t) →
      EqOn q p (Icc 0 T) := by
  subst hP; have hadm' := (StandardControlProblem.isAdmissible_iff _ _ _).mp hadm
  have hK_ge := hadm_ge KStar uStar hadm
  have hpt : ∀ t K u, standardPontryagin (fun _ K u ↦ u * ψ K) (fun _ K u ↦ -(1 - u) * ψ K)
      t K u (p t) = ((p t - 1) * ψ K) * u + ψ K :=
    fun t K u ↦ by simp only [standardPontryagin_apply, RCLike.inner_apply, conj_trivial]; ring
  have hHam : ∀ t ∈ Icc 0 T, ∀ K ∈ Ioi (0 : ℝ),
      standardHamiltonian ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * ψ K),
        (fun _ K u ↦ u * ψ K), fun _ ↦ 0⟩ t K (p t) =
        if t < τ then p t * ψ K else ψ K := fun t ht K hK ↦ by
    have hψK := hψ_pos K hK
    rw [standardHamiltonian_apply, (aff_unit_sup (hpt t K)).2, show (p t - 1) * ψ K + ψ K =
      p t * ψ K by ring]
    by_cases hlt : t < τ
    · rw [ite_eq_left hlt, max_eq_right (le_mul_of_one_le_left hψK.le (hp_gt t ⟨ht.1, hlt⟩).le)]
    · rw [ite_eq_right hlt, max_eq_left (mul_le_of_le_one_left hψK.le (hp_le t ⟨not_lt.mp hlt,
      ht.2⟩))]
  have hmax : ∀ t ∈ Icc 0 T, ∀ v ∈ Icc (0 : ℝ) 1,
      standardPontryagin (fun _ K u ↦ u * ψ K) (fun _ K u ↦ -(1 - u) * ψ K) t (KStar t) v (p t) ≤
        standardPontryagin (fun _ K u ↦ u * ψ K) (fun _ K u ↦ -(1 - u) * ψ K)
          t (KStar t) (uStar t) (p t) := fun t ht v hv ↦ by
    have hψK := (hψ_pos _ (hK₀.trans_le (hK_ge t ht))).le; simp only [hpt, hu]
    by_cases hlt : t < τ
    · rw [ite_eq_left hlt]
      nlinarith [hv.2, mul_nonneg (show 0 ≤ p t - 1 by linarith [hp_gt t ⟨ht.1, hlt⟩]) hψK]
    · rw [ite_eq_right hlt]; nlinarith [hv.1, mul_nonpos_of_nonpos_of_nonneg
        (show p t - 1 ≤ 0 by linarith [hp_le t ⟨not_lt.mp hlt, ht.2⟩]) hψK]
  obtain ⟨hloc, hglob, hex, huniq⟩ := arrow_local_global_pmp rfl isOpen_Ioi hadm hreg
    (fun t ht K hK ↦ show 0 < K by
      rw [mem_ball, Real.dist_eq] at hK; linarith [(abs_lt.mp hK).1, hK_ge t ht])
    (fun x u hadm_K t ht ↦ hK₀.trans_le (hadm_ge x u hadm_K t ht))
    (fun x u hadm_x ↦ by
      have hx' := (StandardControlProblem.isAdmissible_iff _ _ _).mp hadm_x
      exact ((((isPiecewiseContinuousOn_of_continuousOn
        continuousOn_const).sub hx'.2.2.1).neg).prodMk (isPiecewiseContinuousOn_of_continuousOn
        (hψ_cont.comp (uIcc_of_le hadm'.1.le ▸ hx'.2.1.continuousOn) fun t ht ↦
          hK₀.trans_le (hadm_ge x u hadm_x t ht)))).comp_continuous continuous_mul)
    hp_pc1 hp_T (fun t _ K _ ↦ (aff_unit_sup (hpt t K)).1) hp_pw hmax
    fun t ht ↦ (hψ_conc.smul (c := if t < τ then p t else 1) (by
      split_ifs with hlt <;> [linarith [hp_gt t ⟨ht.1, hlt⟩]; exact zero_le_one])).congr
      fun K hK ↦ by
        rw [hHam t ht K hK]; dsimp only [smul_eq_mul]; by_cases hlt : t < τ <;> simp [hlt]
  exact ⟨hmax, hHam, hloc, hglob, hex, huniq⟩
end Helpers

/-! ### Example 1: Linear Investment (`BeispielLinInv`) -/
section LinearInvestment
/-- Linear investment problem (`BeispielLinInv`, minimization sign convention). -/
def linInvProblem (K₀ T : ℝ) : StandardControlProblem ℝ ℝ :=
  ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * K), (fun _ K u ↦ u * K), fun _ ↦ 0⟩
lemma linInvProblem_def (K₀ T : ℝ) : linInvProblem K₀ T = ⟨0, T, K₀, Icc 0 1,
    (fun _ K u ↦ -(1 - u) * K), (fun _ K u ↦ u * K), fun _ ↦ 0⟩ := by rfl
@[simp] lemma linInvProblem_t₀ (K₀ T : ℝ) : (linInvProblem K₀ T).t₀ = 0 := by rfl
@[simp] lemma linInvProblem_t₁ (K₀ T : ℝ) : (linInvProblem K₀ T).t₁ = T := by rfl
@[simp] lemma linInvProblem_x₀ (K₀ T : ℝ) : (linInvProblem K₀ T).x₀ = K₀ := by rfl
@[simp] lemma linInvProblem_U (K₀ T : ℝ) : (linInvProblem K₀ T).U = Icc 0 1 := by rfl
@[simp] lemma linInvProblem_f (K₀ T t K u : ℝ) :
    (linInvProblem K₀ T).f t K u = -(1 - u) * K := by rfl
@[simp] lemma linInvProblem_φ (K₀ T t K u : ℝ) : (linInvProblem K₀ T).φ t K u = u * K := by rfl
@[simp] lemma linInvProblem_S (K₀ T x : ℝ) : (linInvProblem K₀ T).S x = 0 := by rfl

/-- Optimal investment control `u_*(t) = 1` on `[0, T - 1)` and `0` on `[T - 1, T]`. -/
noncomputable def linInvUStar (T t : ℝ) : ℝ := if t < T - 1 then 1 else 0
lemma linInvUStar_def (T : ℝ) : linInvUStar T = fun t ↦ if t < T - 1 then 1 else 0 := by rfl
@[simp, grind =] lemma linInvUStar_apply (T t : ℝ) :
    linInvUStar T t = if t < T - 1 then 1 else 0 := by rfl

/-- Optimal capital stock `K_*(t) = K₀ e^t` on `[0, T - 1)` and `K₀ e^{T - 1}` on `[T - 1, T]`. -/
noncomputable def linInvKStar (K₀ T t : ℝ) : ℝ :=
  if t < T - 1 then K₀ * Real.exp t else K₀ * Real.exp (T - 1)
lemma linInvKStar_def (K₀ T : ℝ) : linInvKStar K₀ T =
    fun t ↦ if t < T - 1 then K₀ * Real.exp t else K₀ * Real.exp (T - 1) := by rfl
@[simp, grind =] lemma linInvKStar_apply (K₀ T t : ℝ) : linInvKStar K₀ T t =
    if t < T - 1 then K₀ * Real.exp t else K₀ * Real.exp (T - 1) := by rfl

/-- Explicit adjoint `p(t) = e^{T - (1 + t)}` on `[0, T - 1)` and `T - t` on `[T - 1, T]`. -/
noncomputable def linInvP (T t : ℝ) : ℝ := if t < T - 1 then Real.exp (T - (1 + t)) else T - t
lemma linInvP_def (T : ℝ) :
    linInvP T = fun t ↦ if t < T - 1 then Real.exp (T - (1 + t)) else T - t := by rfl
@[simp, grind =] lemma linInvP_apply (T t : ℝ) :
    linInvP T t = if t < T - 1 then Real.exp (T - (1 + t)) else T - t := by rfl

/-- Admissibility of `(linInvKStar K₀ T, linInvUStar T)` for `T > 1`. -/
theorem linInv_admissible {K₀ T : ℝ} (hT : 1 < T) :
    (linInvProblem K₀ T).IsAdmissible (linInvKStar K₀ T) (linInvUStar T) :=
  scalar_inv_admissible (ψ := id) (linInvProblem_def K₀ T) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (sub_pos.mpr hT) (sub_lt_self T zero_lt_one) (contDiff_const.mul Real.contDiff_exp).contDiffOn
    rfl (fun t _ ↦ (Real.hasDerivAt_exp t).const_mul K₀) (by simp)

/-- Every admissible trajectory of `linInvProblem K₀ T` (`K₀ > 0`, `T > 0`) stays `≥ K₀`. -/
theorem linInv_admissible_ge {K₀ T : ℝ} (hK₀ : 0 < K₀) (_hT : 0 < T) {K u : ℝ → ℝ}
    (hadm : (linInvProblem K₀ T).IsAdmissible K u) : ∀ t ∈ Icc 0 T, K₀ ≤ K t :=
  scalar_inv_adm_ge (ψ := id) (linInvProblem_def K₀ T) hK₀
    (fun _ hx ↦ show (0 : ℝ) ≤ id _ by dsimp [id]; linarith) continuous_id hadm

/-- Strip regularity `IsLipRegularWith` and `IsLipRegular` for `linInvProblem`. -/
theorem linInv_isLipRegular {K₀ T γ : ℝ} (hγ : 0 < γ) :
    (linInvProblem K₀ T).IsLipRegularWith (linInvKStar K₀ T) γ ∧
      (linInvProblem K₀ T).IsLipRegular (linInvKStar K₀ T) :=
  scalar_inv_lipReg (ψ := id) (ψ' := fun _ ↦ 1) (S := Set.univ) (linInvProblem_def K₀ T) hγ
    (fun _ _ _ _ ↦ trivial) continuousOn_id continuousOn_const fun x _ ↦ hasDerivAt_id x

/-- Explicit objective value for `linInvProblem`. -/
theorem linInv_objective {K₀ T : ℝ} (hT : 1 < T) :
    (linInvProblem K₀ T).objective (linInvKStar K₀ T) (linInvUStar T) = -(K₀ * Real.exp (T - 1)) ∧
      ∫ t in (0 : ℝ)..T, (1 - linInvUStar T t) * linInvKStar K₀ T t = K₀ * Real.exp (T - 1) := by
  have h := scalar_inv_objective (ψ := id) (KStar := linInvKStar K₀ T) (uStar := linInvUStar T)
    (val := K₀ * Real.exp (T - 1)) (linInvProblem_def K₀ T) (fun _ ↦ rfl)
    (sub_pos.mpr hT) (sub_lt_self T zero_lt_one) fun t ht ↦ by
      rw [linInvKStar_apply, ite_eq_right ht]; rfl
  rwa [show T - (T - 1) = 1 by ring, one_mul] at h

/-- PMP verification, adjoint uniqueness, Arrow maximized Hamiltonian, and strong local + global
optimality for `linInvProblem`. -/
theorem linInv_pmp_and_arrow_optimality {K₀ T : ℝ} (hK₀ : 0 < K₀) (hT : 1 < T) :
    let P := linInvProblem K₀ T; let KStar := linInvKStar K₀ T
    let uStar := linInvUStar T; let p := linInvP T
    TauCeti.IsPiecewiseC1On p 0 T ∧ p T = 0 ∧
      (∀ t ∈ Icc 0 T, pwDeriv p T t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (KStar t)) ∧
      (∀ t ∈ Ico 0 (T - 1), 1 < p t) ∧ (∀ t ∈ Icc (T - 1) T, p t ≤ 1) ∧
      (∀ t ∈ Icc 0 T, ∀ v ∈ P.U, standardPontryagin P.φ P.f t (KStar t) v (p t) ≤
        standardPontryagin P.φ P.f t (KStar t) (uStar t) (p t)) ∧
      (∀ t ∈ Icc 0 T, ∀ K ∈ Ioi (0 : ℝ), standardHamiltonian P t K (p t) =
        if t < T - 1 then Real.exp (T - (1 + t)) * K else K) ∧
      P.IsStrongLocalMin KStar uStar ∧ P.IsGlobalMin KStar uStar ∧
      (∃ p₀ : ℝ → ℝ, TauCeti.IsPiecewiseC1On p₀ 0 T ∧ p₀ T = 0 ∧ EqOn p₀ p (Icc 0 T)) ∧
      ∀ q : ℝ → ℝ, TauCeti.IsPiecewiseC1On q 0 T → q T = 0 →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt q
          (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (q t)) (KStar t)) t) →
        EqOn q p (Icc 0 T) := by
  intro P KStar uStar p
  obtain ⟨hp_pc1, hpw_p⟩ := isPc1_pwDeriv_if_lt (p := p)
    (dp₁ := fun t ↦ -Real.exp (T - (1 + t))) (dp₂ := fun _ ↦ -1) (fun _ ↦ rfl)
    (sub_pos.mpr hT) (sub_lt_self T zero_lt_one)
    (contDiff_const.sub (contDiff_const.add contDiff_id)).exp.contDiffOn
    (contDiff_const.sub contDiff_id).contDiffOn
    (by rw [show T - (1 + (T - 1)) = 0 by ring, Real.exp_zero]; ring)
    (fun t _ ↦ ((((hasDerivAt_id' t).const_add 1).const_sub T).exp).congr_deriv (by ring))
    fun t _ ↦ ((hasDerivAt_id' t).const_sub T).congr_deriv (by ring)
  have hp_T : p T = 0 := by simp [p, ite_eq_right (by linarith : ¬ (T < T - 1))]
  have hp_gt : ∀ t ∈ Ico 0 (T - 1), 1 < p t := fun t ht ↦ by
    simp only [p, linInvP_apply, ite_eq_left ht.2]
    exact Real.one_lt_exp_iff.mpr (by linarith [ht.2])
  have hp_le : ∀ t ∈ Icc (T - 1) T, p t ≤ 1 := fun t ht ↦ by
    simp only [p, linInvP_apply, ite_eq_right (not_lt.mpr ht.1)]; linarith [ht.1]
  have hpw_ode : ∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (KStar t) := fun t ht ↦ by
    have hg : gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (KStar t) =
        (p t - 1) * uStar t + 1 := by
      rw [show (fun y : ℝ ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) =
          fun y ↦ ((p t - 1) * uStar t + 1) * y by ext y; simp [P]; ring]
      simpa using ((hasDerivAt_id (KStar t)).const_mul _).hasGradientAt.gradient
    rw [hg, hpw_p t ht]; by_cases hlt : t < T - 1 <;> simp [uStar, p, hlt]
  obtain ⟨hmax, hHam, hloc, hglob, hex, huniq⟩ := scalar_inv_pmp_arrow (ψ := id)
    (linInvProblem_def K₀ T) (fun _ ↦ rfl) hK₀ (fun _ h ↦ h) (concaveOn_id (convex_Ioi 0))
    continuousOn_id (linInv_admissible hT) (linInv_isLipRegular hK₀).1
    (fun _ _ hadm t ht ↦ linInv_admissible_ge hK₀ (by linarith) hadm t ht)
    hp_pc1 hp_T hpw_ode hp_gt hp_le
  refine ⟨hp_pc1, hp_T, hpw_ode, hp_gt, hp_le, hmax, fun t ht K hK ↦ ?_, hloc, hglob, hex, huniq⟩
  rw [hHam t ht K hK]; by_cases hlt : t < T - 1 <;> simp [p, hlt]
end LinearInvestment

/-! ### Example 2: Concave Cobb-Douglas Investment (`BeispielKonInv`) -/
section ConcaveInvestment
/-- Concave Cobb-Douglas investment problem (`BeispielKonInv`, minimization sign convention). -/
noncomputable def konInvProblem (α K₀ T : ℝ) : StandardControlProblem ℝ ℝ :=
  ⟨0, T, K₀, Icc 0 1, (fun _ K u ↦ -(1 - u) * K ^ α), (fun _ K u ↦ u * K ^ α), fun _ ↦ 0⟩
lemma konInvProblem_def (α K₀ T : ℝ) : konInvProblem α K₀ T = ⟨0, T, K₀, Icc 0 1,
    (fun _ K u ↦ -(1 - u) * K ^ α), (fun _ K u ↦ u * K ^ α), fun _ ↦ 0⟩ := by rfl
@[simp] lemma konInvProblem_t₀ (α K₀ T : ℝ) : (konInvProblem α K₀ T).t₀ = 0 := by rfl
@[simp] lemma konInvProblem_t₁ (α K₀ T : ℝ) : (konInvProblem α K₀ T).t₁ = T := by rfl
@[simp] lemma konInvProblem_x₀ (α K₀ T : ℝ) : (konInvProblem α K₀ T).x₀ = K₀ := by rfl
@[simp] lemma konInvProblem_U (α K₀ T : ℝ) : (konInvProblem α K₀ T).U = Icc 0 1 := by rfl
@[simp] lemma konInvProblem_f (α K₀ T t K u : ℝ) :
    (konInvProblem α K₀ T).f t K u = -(1 - u) * K ^ α := by rfl
@[simp] lemma konInvProblem_φ (α K₀ T t K u : ℝ) :
    (konInvProblem α K₀ T).φ t K u = u * K ^ α := by rfl
@[simp] lemma konInvProblem_S (α K₀ T x : ℝ) : (konInvProblem α K₀ T).S x = 0 := by rfl

/-- Switching time `τ₂ = α T - K₀^{1 - α}`. -/
noncomputable def konInvTau (α K₀ T : ℝ) : ℝ := α * T - K₀ ^ (1 - α)
lemma konInvTau_def (α K₀ T : ℝ) : konInvTau α K₀ T = α * T - K₀ ^ (1 - α) := by rfl

/-- Optimal control `u_*(t) = 1` on `[0, τ₂)` and `0` on `[τ₂, T]`. -/
noncomputable def konInvUStar (α K₀ T t : ℝ) : ℝ := if t < konInvTau α K₀ T then 1 else 0
lemma konInvUStar_def (α K₀ T : ℝ) :
    konInvUStar α K₀ T = fun t ↦ if t < konInvTau α K₀ T then 1 else 0 := by rfl
@[simp, grind =] lemma konInvUStar_apply (α K₀ T t : ℝ) :
    konInvUStar α K₀ T t = if t < konInvTau α K₀ T then 1 else 0 := by rfl

/-- Optimal capital stock `K_*` for `BeispielKonInv`. -/
noncomputable def konInvKStar (α K₀ T t : ℝ) : ℝ :=
  if t < konInvTau α K₀ T then ((1 - α) * t + K₀ ^ (1 - α)) ^ (1 / (1 - α))
  else (α * ((1 - α) * T + K₀ ^ (1 - α))) ^ (1 / (1 - α))
lemma konInvKStar_def (α K₀ T : ℝ) : konInvKStar α K₀ T = fun t ↦
    if t < konInvTau α K₀ T then ((1 - α) * t + K₀ ^ (1 - α)) ^ (1 / (1 - α))
    else (α * ((1 - α) * T + K₀ ^ (1 - α))) ^ (1 / (1 - α)) := by rfl
@[simp, grind =] lemma konInvKStar_apply (α K₀ T t : ℝ) : konInvKStar α K₀ T t =
    if t < konInvTau α K₀ T then ((1 - α) * t + K₀ ^ (1 - α)) ^ (1 / (1 - α))
    else (α * ((1 - α) * T + K₀ ^ (1 - α))) ^ (1 / (1 - α)) := by rfl

/-- Explicit adjoint `p` for `BeispielKonInv`. -/
noncomputable def konInvP (α K₀ T t : ℝ) : ℝ :=
  if t < konInvTau α K₀ T then
    ((α * ((1 - α) * T + K₀ ^ (1 - α))) / ((1 - α) * t + K₀ ^ (1 - α))) ^ (α / (1 - α))
  else (T - t) / ((1 - α) * T + K₀ ^ (1 - α))
lemma konInvP_def (α K₀ T : ℝ) : konInvP α K₀ T = fun t ↦
    if t < konInvTau α K₀ T then
      ((α * ((1 - α) * T + K₀ ^ (1 - α))) / ((1 - α) * t + K₀ ^ (1 - α))) ^ (α / (1 - α))
    else (T - t) / ((1 - α) * T + K₀ ^ (1 - α)) := by rfl
@[simp, grind =] lemma konInvP_apply (α K₀ T t : ℝ) : konInvP α K₀ T t =
    if t < konInvTau α K₀ T then
      ((α * ((1 - α) * T + K₀ ^ (1 - α))) / ((1 - α) * t + K₀ ^ (1 - α))) ^ (α / (1 - α))
    else (T - t) / ((1 - α) * T + K₀ ^ (1 - α)) := by rfl

private lemma konInv_param_bounds {α K₀ T : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K₀)
    (hτ : 0 < konInvTau α K₀ T) : 0 < T ∧ konInvTau α K₀ T < T ∧
    0 < (1 - α) * T + K₀ ^ (1 - α) ∧
    (1 - α) * konInvTau α K₀ T + K₀ ^ (1 - α) = α * ((1 - α) * T + K₀ ^ (1 - α)) := by
  have hk := Real.rpow_pos_of_pos hK₀ (1 - α)
  have hτ_eq : konInvTau α K₀ T = α * T - K₀ ^ (1 - α) := rfl
  exact ⟨pos_of_mul_pos_right (by linarith) hα₀.le, by nlinarith, by nlinarith, by rw [hτ_eq]; ring⟩

/-- Admissibility of `(konInvKStar α K₀ T, konInvUStar α K₀ T)`. -/
theorem konInv_admissible {α K₀ T : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K₀)
    (hτ : 0 < konInvTau α K₀ T) :
    (konInvProblem α K₀ T).IsAdmissible (konInvKStar α K₀ T) (konInvUStar α K₀ T) := by
  obtain ⟨_, hτ_lt, _, hτ_eq⟩ := konInv_param_bounds hα₀ hα₁ hK₀ hτ
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁; have hk := Real.rpow_pos_of_pos hK₀ (1 - α)
  let D : ℝ → ℝ := fun t ↦ (1 - α) * t + K₀ ^ (1 - α)
  have hD_pos : ∀ t, 0 ≤ t → 0 < D t := fun t ht ↦ by dsimp [D]; nlinarith
  refine scalar_inv_admissible (ψ := fun x ↦ x ^ α) (konInvProblem_def α K₀ T) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hτ hτ_lt (fun t ht ↦ ((Real.contDiffAt_rpow_const_of_ne
      (hD_pos t ht.1).ne').comp t ((contDiff_const.mul contDiff_id).add
      contDiff_const).contDiffAt).contDiffWithinAt)
    (by rw [hτ_eq])
    (fun t ht ↦ ?_) (by simp [← Real.rpow_mul hK₀.le, mul_inv_cancel₀ h1α.ne'])
  have hdD : HasDerivAt D (1 - α) t := by
    simpa [D] using ((hasDerivAt_id' t).const_mul (1 - α)).add_const (K₀ ^ (1 - α))
  refine ((Real.hasDerivAt_rpow_const (p := 1 / (1 - α))
    (Or.inl (hD_pos t ht.1).ne')).comp t hdD).congr_deriv ?_
  rw [← Real.rpow_mul (hD_pos t ht.1).le,
    show 1 / (1 - α) * α = 1 / (1 - α) - 1 by field_simp [h1α.ne']; ring]
  change 1 / (1 - α) * D t ^ (1 / (1 - α) - 1) * (1 - α) = D t ^ (1 / (1 - α) - 1)
  field_simp [h1α.ne']

/-- Every admissible trajectory of `konInvProblem α K₀ T` (`K₀ > 0`, `T > 0`, `α > 0`) stays
`≥ K₀`. -/
theorem konInv_admissible_ge {α K₀ T : ℝ} (hK₀ : 0 < K₀) (_hT : 0 < T) (hα₀ : 0 < α)
    {K u : ℝ → ℝ} (hadm : (konInvProblem α K₀ T).IsAdmissible K u) : ∀ t ∈ Icc 0 T, K₀ ≤ K t :=
  scalar_inv_adm_ge (ψ := fun x ↦ x ^ α) (konInvProblem_def α K₀ T) hK₀
    (fun _ hx ↦ Real.rpow_nonneg (by linarith) α) (continuous_id.rpow_const fun _ ↦ Or.inr hα₀.le)
    hadm

/-- Strip regularity `IsLipRegularWith (konInvKStar α K₀ T) K₀` and `IsLipRegular` for
`konInvProblem`. -/
theorem konInv_isLipRegular {α K₀ T : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K₀)
    (hτ : 0 < konInvTau α K₀ T) :
    (konInvProblem α K₀ T).IsLipRegularWith (konInvKStar α K₀ T) K₀ ∧
      (konInvProblem α K₀ T).IsLipRegular (konInvKStar α K₀ T) :=
  scalar_inv_lipReg (ψ := fun x ↦ x ^ α) (ψ' := fun x ↦ α * x ^ (α - 1)) (S := Ioi 0)
    (konInvProblem_def α K₀ T) hK₀ (fun t ht x hx ↦ show 0 < x by
      linarith [(abs_lt.mp (Real.norm_eq_abs _ ▸ hx)).1, konInv_admissible_ge hK₀
        (konInv_param_bounds hα₀ hα₁ hK₀ hτ).1 hα₀ (konInv_admissible hα₀ hα₁ hK₀ hτ) t ht])
    (fun _ (hx : 0 < _) ↦ (continuousAt_id.rpow_const (Or.inl hx.ne')).continuousWithinAt)
    (continuousOn_const.mul fun _ (hx : 0 < _) ↦
      (continuousAt_id.rpow_const (Or.inl hx.ne')).continuousWithinAt)
    fun _ (hx : 0 < _) ↦ Real.hasDerivAt_rpow_const (Or.inl hx.ne')

/-- Explicit objective value for `konInvProblem`. -/
theorem konInv_objective {α K₀ T : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K₀)
    (hτ : 0 < konInvTau α K₀ T) :
    let c := (1 - α) * T + K₀ ^ (1 - α)
    (konInvProblem α K₀ T).objective (konInvKStar α K₀ T) (konInvUStar α K₀ T) =
        -(α ^ (α / (1 - α)) * c ^ (1 / (1 - α))) ∧
      ∫ t in (0 : ℝ)..T, (1 - konInvUStar α K₀ T t) * (konInvKStar α K₀ T t) ^ α =
        α ^ (α / (1 - α)) * c ^ (1 / (1 - α)) := by
  intro c; obtain ⟨_, hτ_lt, hc_pos, _⟩ := konInv_param_bounds hα₀ hα₁ hK₀ hτ
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have h := scalar_inv_objective (ψ := fun x ↦ x ^ α) (KStar := konInvKStar α K₀ T)
    (uStar := konInvUStar α K₀ T) (val := (α * c) ^ (α / (1 - α)))
    (konInvProblem_def α K₀ T) (fun _ ↦ rfl) hτ hτ_lt fun t ht ↦ by
      rw [konInvKStar_apply, ite_eq_right ht, ← Real.rpow_mul (mul_pos hα₀ hc_pos).le]
      congr 1; ring
  rwa [show T - konInvTau α K₀ T = c by dsimp [c, konInvTau]; ring, Real.mul_rpow hα₀.le hc_pos.le,
    mul_left_comm, ← Real.rpow_one_add' hc_pos.le (by positivity : 0 < 1 + α / (1 - α)).ne',
    show 1 + α / (1 - α) = 1 / (1 - α) by field_simp [h1α.ne']; ring] at h

/-- PMP verification, adjoint uniqueness, Arrow maximized Hamiltonian, and strong local + global
optimality for `konInvProblem`. -/
theorem konInv_pmp_and_arrow_optimality {α K₀ T : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K₀) (hτ : 0 < konInvTau α K₀ T) :
    let P := konInvProblem α K₀ T; let KStar := konInvKStar α K₀ T
    let uStar := konInvUStar α K₀ T; let p := konInvP α K₀ T; let τ₂ := konInvTau α K₀ T
    TauCeti.IsPiecewiseC1On p 0 T ∧ p T = 0 ∧
      (∀ t ∈ Icc 0 T, pwDeriv p T t =
        -gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (KStar t)) ∧
      (∀ t ∈ Ico 0 τ₂, 1 < p t) ∧ (∀ t ∈ Icc τ₂ T, p t ≤ 1) ∧
      (∀ t ∈ Icc 0 T, ∀ v ∈ P.U, standardPontryagin P.φ P.f t (KStar t) v (p t) ≤
        standardPontryagin P.φ P.f t (KStar t) (uStar t) (p t)) ∧
      (∀ t ∈ Icc 0 T, ∀ K ∈ Ioi (0 : ℝ), standardHamiltonian P t K (p t) =
        if t < τ₂ then p t * K ^ α else K ^ α) ∧
      P.IsStrongLocalMin KStar uStar ∧ P.IsGlobalMin KStar uStar ∧
      (∃ p₀ : ℝ → ℝ, TauCeti.IsPiecewiseC1On p₀ 0 T ∧ p₀ T = 0 ∧ EqOn p₀ p (Icc 0 T)) ∧
      ∀ q : ℝ → ℝ, TauCeti.IsPiecewiseC1On q 0 T → q T = 0 →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt q
          (-gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (q t)) (KStar t)) t) →
        EqOn q p (Icc 0 T) := by
  intro P KStar uStar p _
  obtain ⟨hT, hτ_lt, hc_pos, hτ_eq⟩ := konInv_param_bounds hα₀ hα₁ hK₀ hτ
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁; have hc0 : (1 - α) * T + K₀ ^ (1 - α) ≠ 0 := hc_pos.ne'
  let c := (1 - α) * T + K₀ ^ (1 - α); let D : ℝ → ℝ := fun t ↦ (1 - α) * t + K₀ ^ (1 - α)
  have hc_ne : c ≠ 0 := hc_pos.ne'; have hk := Real.rpow_pos_of_pos hK₀ (1 - α)
  have hD_pos : ∀ t, 0 ≤ t → 0 < D t := fun t ht ↦ by dsimp [D]; nlinarith
  have hD_d : ∀ t, HasDerivAt D (1 - α) t := fun t ↦ by
    simpa [D] using ((hasDerivAt_id' t).const_mul (1 - α)).add_const (K₀ ^ (1 - α))
  let p₁ : ℝ → ℝ := fun t ↦ ((α * c) / D t) ^ (α / (1 - α))
  obtain ⟨hp_pc1, hpw_p⟩ := isPc1_pwDeriv_if_lt (p := p) (dp₁ := fun t ↦ -(p₁ t * α / D t))
    (dp₂ := fun _ ↦ -1 / c) (fun _ ↦ rfl) hτ hτ_lt
    (fun t ht ↦ ((Real.contDiffAt_rpow_const_of_ne (div_pos (mul_pos hα₀ hc_pos)
      (hD_pos t ht.1)).ne').comp t (contDiffAt_const.div ((contDiff_const.mul
      contDiff_id).add contDiff_const).contDiffAt (hD_pos t ht.1).ne')).contDiffWithinAt)
    ((contDiff_const.sub contDiff_id).div_const c).contDiffOn
    (by change ((α * c) / D (konInvTau α K₀ T)) ^ (α / (1 - α)) = _; dsimp [D]
        rw [hτ_eq, div_self (mul_pos hα₀ hc_pos).ne', Real.one_rpow,
          show T - konInvTau α K₀ T = c by dsimp [c, konInvTau]; ring, div_self hc0])
    (fun t ht ↦ by
      have hDt := hD_pos t ht.1
      refine ((Real.hasDerivAt_rpow_const (p := α / (1 - α)) (Or.inl (div_pos (mul_pos hα₀
        hc_pos) hDt).ne')).comp t ((hasDerivAt_const t (α * c)).div (hD_d t) hDt.ne')).congr_deriv
        ?_
      rw [Real.rpow_sub_one (div_pos (mul_pos hα₀ hc_pos) hDt).ne']
      change α / (1 - α) * (p₁ t / (α * c / D t)) * ((0 * D t - α * c * (1 - α)) / D t ^ 2) =
        -(p₁ t * α / D t)
      field_simp [h1α.ne', hα₀.ne', hc_ne, hDt.ne']; ring)
    fun t _ ↦ (((hasDerivAt_id' t).const_sub T).div_const c).congr_deriv (by ring)
  have hp_T : p T = 0 := by simp [p, ite_eq_right hτ_lt.not_gt]
  have hp_gt : ∀ t ∈ Ico 0 (konInvTau α K₀ T), 1 < p t := fun t ht ↦ by
    dsimp only [p]; rw [konInvP_apply, ite_eq_left ht.2]
    refine Real.one_lt_rpow ?_ (div_pos hα₀ h1α)
    rw [one_lt_div (hD_pos t ht.1)]; dsimp only [D]; rw [← hτ_eq]; nlinarith [ht.2]
  have hp_le : ∀ t ∈ Icc (konInvTau α K₀ T) T, p t ≤ 1 := fun t ht ↦ by
    dsimp only [p]; rw [konInvP_apply, ite_eq_right (not_lt.mpr ht.1), div_le_one hc_pos]
    dsimp only [konInvTau] at ht ⊢; linarith [ht.1]
  have hK_ge := konInv_admissible_ge hK₀ hT hα₀ (konInv_admissible hα₀ hα₁ hK₀ hτ)
  have hexp : 1 / (1 - α) * (α - 1) = -1 := by field_simp [h1α.ne']; ring
  have hpw_ode : ∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (KStar t) := fun t ht ↦ by
    have hgrad : gradient (fun y ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) (KStar t) =
        ((p t - 1) * uStar t + 1) * (α * KStar t ^ (α - 1)) := by
      rw [show (fun y : ℝ ↦ standardPontryagin P.φ P.f t y (uStar t) (p t)) =
          fun y ↦ ((p t - 1) * uStar t + 1) * y ^ α by ext y; simp [P]; ring]
      exact ((Real.hasDerivAt_rpow_const (p := α)
        (Or.inl (hK₀.trans_le (hK_ge t ht)).ne')).const_mul _).hasGradientAt.gradient
    rw [hgrad, hpw_p t ht]; by_cases hlt : t < konInvTau α K₀ T
    · rw [ite_eq_left hlt]
      simp only [p, KStar, uStar, konInvP_apply, konInvKStar_apply, konInvUStar_apply,
        ite_eq_left hlt]
      rw [← Real.rpow_mul (hD_pos t ht.1).le, hexp, Real.rpow_neg_one]
      change -(p₁ t * α / D t) = -(((p₁ t - 1) * 1 + 1) * (α * (D t)⁻¹)); ring
    · rw [ite_eq_right hlt]; simp only [KStar, uStar, konInvKStar_apply, konInvUStar_apply,
        ite_eq_right hlt]
      rw [← Real.rpow_mul (mul_pos hα₀ hc_pos).le, hexp, Real.rpow_neg_one]
      field_simp [hα₀.ne', hc0]; ring
  exact ⟨hp_pc1, hp_T, hpw_ode, hp_gt, hp_le, scalar_inv_pmp_arrow (ψ := fun x ↦ x ^ α)
    (konInvProblem_def α K₀ T) (fun _ ↦ rfl) hK₀ (fun _ hK ↦ Real.rpow_pos_of_pos hK α)
    ((Real.concaveOn_rpow hα₀.le hα₁.le).subset Ioi_subset_Ici_self (convex_Ioi 0))
    (fun _ hK ↦ (continuousAt_id.rpow_const (Or.inl (ne_of_gt hK))).continuousWithinAt)
    (konInv_admissible hα₀ hα₁ hK₀ hτ) (konInv_isLipRegular hα₀ hα₁ hK₀ hτ).1
    (fun _ _ hadm_K t ht ↦ konInv_admissible_ge hK₀ hT hα₀ hadm_K t ht)
    hp_pc1 hp_T hpw_ode hp_gt hp_le⟩
end ConcaveInvestment

/-! ### Example 3: Two-Sector Model (`Beispiel2Sektoren`) -/
section TwoSectorInvestment
private lemma vec2_eq (x y : ℝ) : !₂[x, y] = x • !₂[(1 : ℝ), 0] + y • !₂[0, (1 : ℝ)] := by
  ext i; fin_cases i <;> simp

private lemma vec2_pc1_if_lt {p : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a₁ a₂ b₁ b₂ da₁ da₂ db₁ db₂ : ℝ → ℝ} {c T : ℝ}
    (hp : ∀ t, p t = if t < c then !₂[a₁ t, b₁ t] else !₂[a₂ t, b₂ t]) (hc0 : 0 < c) (hcT : c < T)
    (ha₁ : ContDiffOn ℝ 1 a₁ (Icc 0 c)) (hb₁ : ContDiffOn ℝ 1 b₁ (Icc 0 c))
    (ha₂ : ContDiffOn ℝ 1 a₂ (Icc c T)) (hb₂ : ContDiffOn ℝ 1 b₂ (Icc c T))
    (hja : a₁ c = a₂ c) (hjb : b₁ c = b₂ c) (hda₁ : ∀ t ∈ Icc 0 c, HasDerivAt a₁ (da₁ t) t)
    (hdb₁ : ∀ t ∈ Icc 0 c, HasDerivAt b₁ (db₁ t) t) (hda₂ : ∀ t ∈ Icc c T, HasDerivAt a₂ (da₂ t) t)
    (hdb₂ : ∀ t ∈ Icc c T, HasDerivAt b₂ (db₂ t) t) :
    TauCeti.IsPiecewiseC1On p 0 T ∧ ∀ t ∈ Icc 0 T,
      pwDeriv p T t = if t < c then !₂[da₁ t, db₁ t] else !₂[da₂ t, db₂ t] :=
  isPc1_pwDeriv_if_lt hp hc0 hcT
    ((funext fun _ ↦ vec2_eq _ _) ▸ (ha₁.smul contDiffOn_const).add (hb₁.smul contDiffOn_const))
    ((funext fun _ ↦ vec2_eq _ _) ▸ (ha₂.smul contDiffOn_const).add (hb₂.smul contDiffOn_const))
    (by ext i; fin_cases i <;> simp [hja, hjb])
    (fun t ht ↦ ((((hda₁ t ht).smul_const !₂[(1 : ℝ), 0]).add
      ((hdb₁ t ht).smul_const !₂[0, (1 : ℝ)])).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ vec2_eq (a₁ x) (b₁ x))).congr_deriv (vec2_eq _ _).symm)
    fun t ht ↦ ((((hda₂ t ht).smul_const !₂[(1 : ℝ), 0]).add
      ((hdb₂ t ht).smul_const !₂[0, (1 : ℝ)])).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ vec2_eq (a₂ x) (b₂ x))).congr_deriv (vec2_eq _ _).symm

/-- Two-sector investment/consumption model (`Beispiel2Sektoren`, minimization convention). -/
noncomputable def twoSectorProblem (x₀ y₀ T : ℝ) :
    StandardControlProblem (EuclideanSpace ℝ (Fin 2)) ℝ :=
  ⟨0, T, !₂[x₀, y₀], Icc 0 1, (fun _ z _ ↦ -z 1), (fun _ z u ↦ !₂[u * z 0, (1 - u) * z 0]),
    fun _ ↦ 0⟩
lemma twoSectorProblem_def (x₀ y₀ T : ℝ) : twoSectorProblem x₀ y₀ T = ⟨0, T, !₂[x₀, y₀],
    Icc 0 1, (fun _ z _ ↦ -z 1), (fun _ z u ↦ !₂[u * z 0, (1 - u) * z 0]), fun _ ↦ 0⟩ := by rfl
@[simp] lemma twoSectorProblem_t₀ (x₀ y₀ T : ℝ) : (twoSectorProblem x₀ y₀ T).t₀ = 0 := by rfl
@[simp] lemma twoSectorProblem_t₁ (x₀ y₀ T : ℝ) : (twoSectorProblem x₀ y₀ T).t₁ = T := by rfl
@[simp] lemma twoSectorProblem_x₀ (x₀ y₀ T : ℝ) :
    (twoSectorProblem x₀ y₀ T).x₀ = !₂[x₀, y₀] := by rfl
@[simp] lemma twoSectorProblem_U (x₀ y₀ T : ℝ) : (twoSectorProblem x₀ y₀ T).U = Icc 0 1 := by rfl
@[simp] lemma twoSectorProblem_f (x₀ y₀ T t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (twoSectorProblem x₀ y₀ T).f t z u = -z 1 := by rfl
@[simp] lemma twoSectorProblem_φ (x₀ y₀ T t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    (twoSectorProblem x₀ y₀ T).φ t z u = !₂[u * z 0, (1 - u) * z 0] := by rfl
@[simp] lemma twoSectorProblem_S (x₀ y₀ T : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    (twoSectorProblem x₀ y₀ T).S z = 0 := by rfl

/-- Optimal control `u_*(t) = 1` on `[0, T - 2)` and `0` on `[T - 2, T]`. -/
noncomputable def twoSectorUStar (T t : ℝ) : ℝ := if t < T - 2 then 1 else 0
lemma twoSectorUStar_def (T : ℝ) :
    twoSectorUStar T = fun t ↦ if t < T - 2 then 1 else 0 := by rfl
@[simp, grind =] lemma twoSectorUStar_apply (T t : ℝ) :
    twoSectorUStar T t = if t < T - 2 then 1 else 0 := by rfl

/-- Optimal investment-sector rate `x_*(t)`. -/
noncomputable def twoSectorXStar (x₀ T t : ℝ) : ℝ :=
  if t < T - 2 then x₀ * Real.exp t else x₀ * Real.exp (T - 2)
lemma twoSectorXStar_def (x₀ T : ℝ) : twoSectorXStar x₀ T =
    fun t ↦ if t < T - 2 then x₀ * Real.exp t else x₀ * Real.exp (T - 2) := by rfl
@[simp, grind =] lemma twoSectorXStar_apply (x₀ T t : ℝ) : twoSectorXStar x₀ T t =
    if t < T - 2 then x₀ * Real.exp t else x₀ * Real.exp (T - 2) := by rfl

/-- Optimal consumption-sector rate `y_*(t)`. -/
noncomputable def twoSectorYStar (x₀ y₀ T t : ℝ) : ℝ :=
  if t < T - 2 then y₀ else y₀ + (t - T + 2) * x₀ * Real.exp (T - 2)
lemma twoSectorYStar_def (x₀ y₀ T : ℝ) : twoSectorYStar x₀ y₀ T =
    fun t ↦ if t < T - 2 then y₀ else y₀ + (t - T + 2) * x₀ * Real.exp (T - 2) := by rfl
@[simp, grind =] lemma twoSectorYStar_apply (x₀ y₀ T t : ℝ) : twoSectorYStar x₀ y₀ T t =
    if t < T - 2 then y₀ else y₀ + (t - T + 2) * x₀ * Real.exp (T - 2) := by rfl

/-- Combined state vector `z_*(t) = !₂[x_*(t), y_*(t)]`. -/
noncomputable def twoSectorZStar (x₀ y₀ T t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[twoSectorXStar x₀ T t, twoSectorYStar x₀ y₀ T t]
lemma twoSectorZStar_def (x₀ y₀ T : ℝ) : twoSectorZStar x₀ y₀ T =
    fun t ↦ !₂[twoSectorXStar x₀ T t, twoSectorYStar x₀ y₀ T t] := by rfl
@[simp, grind =] lemma twoSectorZStar_apply (x₀ y₀ T t : ℝ) :
    twoSectorZStar x₀ y₀ T t = !₂[twoSectorXStar x₀ T t, twoSectorYStar x₀ y₀ T t] := by rfl

/-- First adjoint component `p(t)` for `Beispiel2Sektoren`. -/
noncomputable def twoSectorP (T t : ℝ) : ℝ :=
  if t < T - 2 then 2 * Real.exp (T - (t + 2)) else (1 / 2) * (T - t) ^ 2
lemma twoSectorP_def (T : ℝ) : twoSectorP T =
    fun t ↦ if t < T - 2 then 2 * Real.exp (T - (t + 2)) else (1 / 2) * (T - t) ^ 2 := by rfl
@[simp, grind =] lemma twoSectorP_apply (T t : ℝ) : twoSectorP T t =
    if t < T - 2 then 2 * Real.exp (T - (t + 2)) else (1 / 2) * (T - t) ^ 2 := by rfl

/-- Second adjoint component `q(t) = T - t` for `Beispiel2Sektoren`. -/
def twoSectorQ (T t : ℝ) : ℝ := T - t
lemma twoSectorQ_def (T : ℝ) : twoSectorQ T = fun t ↦ T - t := by rfl
@[simp, grind =] lemma twoSectorQ_apply (T t : ℝ) : twoSectorQ T t = T - t := by rfl

/-- Combined adjoint vector `(p(t), q(t))`. -/
noncomputable def twoSectorAdj (T t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[twoSectorP T t, twoSectorQ T t]
lemma twoSectorAdj_def (T : ℝ) :
    twoSectorAdj T = fun t ↦ !₂[twoSectorP T t, twoSectorQ T t] := by rfl
@[simp, grind =] lemma twoSectorAdj_apply (T t : ℝ) :
    twoSectorAdj T t = !₂[twoSectorP T t, twoSectorQ T t] := by rfl

private lemma twoSector_pt (x₀ y₀ T t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (u : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    standardPontryagin (twoSectorProblem x₀ y₀ T).φ (twoSectorProblem x₀ y₀ T).f t z u r =
      (u * (r 0 - r 1) + r 1) * z 0 + z 1 := by
  simp [twoSectorProblem, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Admissibility of `(twoSectorZStar x₀ y₀ T, twoSectorUStar T)` for `T > 2`. -/
theorem twoSector_admissible {x₀ y₀ T : ℝ} (hT : 2 < T) :
    (twoSectorProblem x₀ y₀ T).IsAdmissible (twoSectorZStar x₀ y₀ T) (twoSectorUStar T) := by
  obtain ⟨hz_pc1, hz_pw⟩ := vec2_pc1_if_lt (p := twoSectorZStar x₀ y₀ T) (fun t ↦ by
      ext i; simp only [twoSectorZStar_apply, twoSectorXStar_apply, twoSectorYStar_apply]
      split_ifs <;> rfl) (by linarith : (0 : ℝ) < T - 2) (by linarith)
    (contDiff_const.mul Real.contDiff_exp).contDiffOn contDiffOn_const contDiffOn_const
    (by fun_prop) rfl (by ring) (fun t _ ↦ (Real.hasDerivAt_exp t).const_mul x₀)
    (fun t _ ↦ hasDerivAt_const t _) (fun t _ ↦ hasDerivAt_const t _) fun t _ ↦ by
      simpa [mul_assoc] using ((((hasDerivAt_id' t).sub_const T).add_const 2).mul_const
        (x₀ * Real.exp (T - 2))).const_add y₀
  simp only [StandardControlProblem.isAdmissible_iff, twoSectorProblem_t₀, twoSectorProblem_t₁,
    twoSectorProblem_x₀, twoSectorProblem_U, twoSectorProblem_φ]
  refine ⟨by linarith, hz_pc1, isPc_ite_const (by linarith) (by linarith), fun t _ ↦ by
    rw [twoSectorUStar_apply]; split_ifs <;> norm_num, ?_, fun t ht ↦ by
    rw [hz_pw t ht]; by_cases hlt : t < T - 2 <;> simp [hlt]⟩
  simp [twoSectorZStar_apply, twoSectorXStar_apply, twoSectorYStar_apply,
    show (0 : ℝ) < T - 2 by linarith]

/-- Every admissible trajectory of `twoSectorProblem x₀ y₀ T` (`x₀ > 0`, `T > 0`) satisfies
`x₀ ≤ z t 0` for all `t ∈ [0, T]`. -/
theorem twoSector_admissible_ge {x₀ y₀ T : ℝ} (hx₀ : 0 < x₀) (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hadm : (twoSectorProblem x₀ y₀ T).IsAdmissible z u) : ∀ t ∈ Icc 0 T, x₀ ≤ z t 0 := by
  have h := ((twoSectorProblem x₀ y₀ T).isAdmissible_iff z u).mp hadm
  have hzc : ContinuousOn z (Icc 0 T) := uIcc_of_le hT.le ▸ h.2.1.continuousOn
  have hφ_pc : IsPiecewiseContinuousOn (fun t ↦ (twoSectorProblem x₀ y₀ T).φ t (z t) (u t)) 0 T :=
    (show (fun t ↦ (twoSectorProblem x₀ y₀ T).φ t (z t) (u t)) =
        (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          (q.1 * EuclideanSpace.proj (0 : Fin 2) q.2) • !₂[(1 : ℝ), 0] +
          ((1 - q.1) * EuclideanSpace.proj (0 : Fin 2) q.2) • !₂[0, (1 : ℝ)]) ∘
        fun t ↦ (u t, z t) from funext fun t ↦
      (twoSectorProblem_φ x₀ y₀ T t (z t) (u t)).trans (vec2_eq _ _)) ▸
    (h.2.2.1.prodMk (isPiecewiseContinuousOn_of_continuousOn hzc)).comp_continuous (by fun_prop)
  have hint := ((twoSectorProblem x₀ y₀ T).pwDeriv_eq_iff_integral_eq hT h.2.1
    h.2.2.2.2.1 hφ_pc).mp h.2.2.2.2.2
  refine nonneg_rhs_ge hx₀ ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hzc)
    (fun t ht ↦ (h.2.2.2.1 ht).1) (fun _ hx ↦ by linarith) fun t ht ↦ ?_
  have hc := congrArg (EuclideanSpace.proj (0 : Fin 2)) (hint t ht)
  rw [twoSectorProblem_t₀, twoSectorProblem_x₀, map_add,
    ← (EuclideanSpace.proj (0 : Fin 2)).intervalIntegral_comp_comm ((hφ_pc.intervalIntegrable
      hT.le).mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht)))] at hc
  simpa [EuclideanSpace.coe_proj] using hc

/-- Strip regularity `IsLipRegularWith` and `IsLipRegular` for `twoSectorProblem`. -/
theorem twoSector_isLipRegular {x₀ y₀ T γ : ℝ} (hγ : 0 < γ) :
    (twoSectorProblem x₀ y₀ T).IsLipRegularWith (twoSectorZStar x₀ y₀ T) γ ∧
      (twoSectorProblem x₀ y₀ T).IsLipRegular (twoSectorZStar x₀ y₀ T) := by
  let P := twoSectorProblem x₀ y₀ T
  let f_op : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := -(EuclideanSpace.proj (1 : Fin 2))
  let φ_op : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun u ↦
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (u • !₂[(1 : ℝ), 0] + (1 - u) • !₂[0, (1 : ℝ)])
  have hφ_eq : ∀ t u, (fun y ↦ P.φ t y u) = ⇑(φ_op u) := fun _ u ↦ funext fun z ↦ by
    simp only [P, twoSectorProblem_φ, φ_op, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, ← vec2_eq]; ext i; fin_cases i <;> simp [mul_comm]
  have hφ_c : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ φ_op q.2.2) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (0 : Fin 2))).continuous.comp (by fun_prop)
  have hreg : P.IsLipRegularWith (twoSectorZStar x₀ y₀ T) γ := (P.isLipRegularWith_iff _ _).mpr
    ⟨hγ, (f_op.continuous.comp continuous_snd.fst).continuousOn, ((hφ_c.clm_apply
      continuous_snd.fst).congr fun q ↦ (congrFun (hφ_eq q.1 q.2.2) q.2.1).symm).continuousOn,
      fun t _ _ _ u ↦ ⟨f_op.differentiableAt, (hφ_eq t u) ▸ (φ_op u).differentiableAt⟩,
      (show (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2)
        q.2.1) = fun _ ↦ f_op from funext fun _ ↦ f_op.fderiv) ▸ continuousOn_const,
      (show (fun q : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2)
        q.2.1) = fun q ↦ φ_op q.2.2 from funext fun q ↦ (hφ_eq q.1 q.2.2) ▸
        (φ_op q.2.2).fderiv) ▸ hφ_c.continuousOn, contDiffAt_const⟩
  exact ⟨hreg, (P.isLipRegular_iff _).mpr ⟨γ, hreg⟩⟩

/-- Sharp repaired objective value for `twoSectorProblem`. -/
theorem twoSector_objective {x₀ y₀ T : ℝ} (hT : 2 < T) :
    (twoSectorProblem x₀ y₀ T).objective (twoSectorZStar x₀ y₀ T) (twoSectorUStar T) =
        -(y₀ * T + 2 * x₀ * Real.exp (T - 2)) ∧
      ∫ t in (0 : ℝ)..T, twoSectorYStar x₀ y₀ T t = y₀ * T + 2 * x₀ * Real.exp (T - 2) := by
  have hi : IntervalIntegrable (twoSectorYStar x₀ y₀ T) volume 0 T :=
    (twoSectorYStar_def x₀ y₀ T) ▸ ((isPiecewiseContinuousOn_of_continuousOn
      continuousOn_const).piecewise_lt (isPiecewiseContinuousOn_of_continuousOn (by fun_prop))
      ⟨by linarith, by linarith⟩).intervalIntegrable (by linarith)
  have hm : T - 2 ∈ uIcc (0 : ℝ) T := mem_uIcc.mpr (.inl ⟨by linarith, by linarith⟩)
  let F : ℝ → ℝ := fun t ↦ y₀ * t + ((1 / 2) * (t - T + 2) ^ 2) * (x₀ * Real.exp (T - 2))
  have hval : ∫ t in (0 : ℝ)..T, twoSectorYStar x₀ y₀ T t = y₀ * T + 2 * x₀ * Real.exp (T - 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hm))
      (hi.mono_set (uIcc_subset_uIcc hm right_mem_uIcc)),
      intervalIntegral.integral_congr_ae (Eventually.mono (compl_mem_ae_iff.mpr
        (measure_singleton (T - 2))) fun _ hne ht ↦ by
          rw [twoSectorYStar_apply, ite_eq_left ((uIcc_of_le (by linarith : (0 : ℝ) ≤ T - 2) ▸
            uIoc_subset_uIcc ht).2.lt_of_ne hne)]),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_congr
        fun _ ht ↦ by rw [twoSectorYStar_apply, ite_eq_right
          (not_lt.mpr (uIcc_of_le (show T - 2 ≤ T by linarith) ▸ ht).1)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦ (((hasDerivAt_id'
        t).const_mul y₀).add ((((((hasDerivAt_id' t).sub_const T).add_const 2).pow 2).const_mul
        (1 / 2 : ℝ)).mul_const (x₀ * Real.exp (T - 2)))).congr_deriv (by ring))
        (by fun_prop : ContinuousOn (fun t ↦ y₀ + (t - T + 2) * x₀ *
          Real.exp (T - 2)) (uIcc (T - 2) T)).intervalIntegrable]
    dsimp only [F]; ring
  exact ⟨by simp only [StandardControlProblem.objective_apply, twoSectorProblem_t₀,
    twoSectorProblem_t₁, twoSectorProblem_f, twoSectorProblem_S, add_zero, twoSectorZStar_apply,
    Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, intervalIntegral.integral_neg, hval],
    hval⟩

/-- PMP verification, adjoint uniqueness, corrected Arrow Hamiltonian on `{z | 0 < z 0}`, and
strong local + global optimality for `twoSectorProblem`. -/
theorem twoSector_pmp_and_arrow_optimality {x₀ y₀ T : ℝ} (hx₀ : 0 < x₀) (hT : 2 < T) :
    let P := twoSectorProblem x₀ y₀ T; let zStar := twoSectorZStar x₀ y₀ T
    let uStar := twoSectorUStar T; let adj := twoSectorAdj T
    TauCeti.IsPiecewiseC1On adj 0 T ∧ adj T = 0 ∧
      (∀ t ∈ Icc 0 T, pwDeriv adj T t =
        -gradient (fun z ↦ standardPontryagin P.φ P.f t z (uStar t) (adj t)) (zStar t)) ∧
      (∀ t ∈ Ico 0 (T - 2), twoSectorQ T t < twoSectorP T t) ∧
      (∀ t ∈ Icc (T - 2) T, twoSectorP T t ≤ twoSectorQ T t) ∧
      (∀ t ∈ Icc 0 T, ∀ v ∈ P.U, standardPontryagin P.φ P.f t (zStar t) v (adj t) ≤
        standardPontryagin P.φ P.f t (zStar t) (uStar t) (adj t)) ∧
      (∀ t ∈ Icc 0 T, ∀ z : EuclideanSpace ℝ (Fin 2), 0 < z 0 →
        standardHamiltonian P t z (adj t) =
          if t < T - 2 then twoSectorP T t * z 0 + z 1 else twoSectorQ T t * z 0 + z 1) ∧
      P.IsStrongLocalMin zStar uStar ∧ P.IsGlobalMin zStar uStar ∧
      (∃ r₀ : ℝ → EuclideanSpace ℝ (Fin 2),
        TauCeti.IsPiecewiseC1On r₀ 0 T ∧ r₀ T = 0 ∧ EqOn r₀ adj (Icc 0 T)) ∧
      ∀ r : ℝ → EuclideanSpace ℝ (Fin 2), TauCeti.IsPiecewiseC1On r 0 T → r T = 0 →
        (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt r
          (-gradient (fun z ↦ standardPontryagin P.φ P.f t z (uStar t) (r t)) (zStar t)) t) →
        EqOn r adj (Icc 0 T) := by
  intro P zStar uStar adj
  obtain ⟨hadj_pc1, hadj_pw⟩ := vec2_pc1_if_lt (p := adj)
    (da₁ := fun t ↦ -(2 * Real.exp (T - (t + 2)))) (da₂ := fun t ↦ t - T)
    (fun t ↦ by ext i; simp only [adj, twoSectorAdj_apply, twoSectorP_apply, twoSectorQ_apply]
                split_ifs <;> rfl)
    (by linarith : (0 : ℝ) < T - 2) (by linarith)
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.add contDiff_const)).exp).contDiffOn
    (contDiff_const.sub contDiff_id).contDiffOn
    (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)).contDiffOn
    (contDiff_const.sub contDiff_id).contDiffOn
    (by dsimp only [id]; rw [show T - (T - 2 + 2) = 0 by ring, Real.exp_zero]; norm_num) rfl
    (fun t _ ↦ (((((hasDerivAt_id' t).add_const 2).const_sub T).exp).const_mul 2).congr_deriv
      (by ring)) (fun t _ ↦ by simpa using (hasDerivAt_id' t).const_sub T)
    (fun t _ ↦ ((((hasDerivAt_id' t).const_sub T).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)) fun t _ ↦ by simpa using (hasDerivAt_id' t).const_sub T
  have hadj_T : adj T = 0 := by
    ext i
    simp only [adj, twoSectorAdj_apply, twoSectorP_apply, twoSectorQ_apply,
      ite_eq_right (show ¬ T < T - 2 by linarith), sub_self]
    fin_cases i <;> simp
  have hp_gt_q : ∀ t ∈ Ico 0 (T - 2), twoSectorQ T t < twoSectorP T t := fun t ht ↦ by
    simp only [twoSectorP_apply, twoSectorQ_apply, ite_eq_left ht.2]
    have := Real.add_one_lt_exp (by linarith [ht.2] : T - 2 - t ≠ 0)
    rw [show T - (t + 2) = T - 2 - t by ring]; linarith [ht.2]
  have hp_le_q : ∀ t ∈ Icc (T - 2) T, twoSectorP T t ≤ twoSectorQ T t := fun t ht ↦ by
    simp only [twoSectorP_apply, twoSectorQ_apply, ite_eq_right (not_lt.mpr ht.1)]
    nlinarith [show 0 ≤ T - t by linarith [ht.2], show T - t ≤ 2 by linarith [ht.1]]
  have hpw_ode : ∀ t ∈ Icc 0 T, pwDeriv adj T t = -gradient
      (fun z ↦ standardPontryagin P.φ P.f t z (uStar t) (adj t)) (zStar t) := fun t ht ↦ by
    let g : EuclideanSpace ℝ (Fin 2) := !₂[uStar t * adj t 0 + (1 - uStar t) * adj t 1, 1]
    have hg : gradient (fun w ↦ standardPontryagin P.φ P.f t w (uStar t) (adj t)) (zStar t) =
        g := by
      rw [show (fun w ↦ standardPontryagin P.φ P.f t w (uStar t) (adj t)) =
        ⇑(InnerProductSpace.toDual ℝ _ g) from funext fun w ↦ by
          rw [twoSector_pt, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
            Fin.sum_univ_two]
          simp [g]; ring]
      simpa using (InnerProductSpace.toDual ℝ _ g).hasFDerivAt.hasGradientAt.gradient
    rw [hg, hadj_pw t ht]; ext i; by_cases hlt : t < T - 2 <;> fin_cases i <;>
      simp [uStar, adj, g, twoSectorAdj_apply, twoSectorP_apply, twoSectorQ_apply, hlt]
  have hpt : ∀ t (z : EuclideanSpace ℝ (Fin 2)) u, standardPontryagin P.φ P.f t z u (adj t) =
      ((twoSectorP T t - twoSectorQ T t) * z 0) * u + (twoSectorQ T t * z 0 + z 1) :=
    fun t z u ↦ by dsimp only [P, adj]; rw [twoSector_pt, twoSectorAdj_apply]; simp; ring
  have hHam_pos : ∀ t ∈ Icc 0 T, ∀ z : EuclideanSpace ℝ (Fin 2), 0 < z 0 →
      standardHamiltonian P t z (adj t) =
        if t < T - 2 then twoSectorP T t * z 0 + z 1 else twoSectorQ T t * z 0 + z 1 :=
    fun t ht z hz ↦ by
      rw [standardHamiltonian_apply, show P.U = Icc 0 1 from rfl, (aff_unit_sup (hpt t z)).2,
        show (twoSectorP T t - twoSectorQ T t) * z 0 + (twoSectorQ T t * z 0 + z 1) =
          twoSectorP T t * z 0 + z 1 by ring]
      by_cases hlt : t < T - 2
      · rw [ite_eq_left hlt, max_eq_right (by nlinarith [hp_gt_q t ⟨ht.1, hlt⟩])]
      · rw [ite_eq_right hlt, max_eq_left (by nlinarith [hp_le_q t ⟨not_lt.mp hlt, ht.2⟩])]
  have hadm := twoSector_admissible (x₀ := x₀) (y₀ := y₀) hT
  have hz_ge := twoSector_admissible_ge hx₀ (by linarith) hadm
  have hmax : ∀ t ∈ Icc 0 T, ∀ v ∈ P.U, standardPontryagin P.φ P.f t (zStar t) v (adj t) ≤
      standardPontryagin P.φ P.f t (zStar t) (uStar t) (adj t) := fun t ht v hv ↦ by
    have hz_pos : 0 < zStar t 0 := hx₀.trans_le (hz_ge t ht)
    simp only [P, twoSectorProblem_U] at hv; simp only [hpt, uStar, twoSectorUStar_apply]
    by_cases hlt : t < T - 2
    · rw [ite_eq_left hlt]; nlinarith [hv.2, mul_nonneg
        (show 0 ≤ twoSectorP T t - twoSectorQ T t by linarith [hp_gt_q t ⟨ht.1, hlt⟩]) hz_pos.le]
    · rw [ite_eq_right hlt]; nlinarith [hv.1, mul_nonpos_of_nonpos_of_nonneg
        (show twoSectorP T t - twoSectorQ T t ≤ 0 by linarith [hp_le_q t ⟨not_lt.mp hlt, ht.2⟩])
        hz_pos.le]
  obtain ⟨hloc, hglob, hex, huniq⟩ := arrow_local_global_pmp rfl
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous) hadm
    (twoSector_isLipRegular (x₀ := x₀) (y₀ := y₀) (T := T) hx₀).1
    (fun t ht z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz
      have h0 : |z 0 - zStar t 0| ≤ ‖z - zStar t‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - zStar t) 0
      change 0 < z 0; linarith [(abs_lt.mp (h0.trans_lt hz)).1, hz_ge t ht])
    (fun _ _ hadm_z t ht ↦ hx₀.trans_le (twoSector_admissible_ge hx₀ (by linarith) hadm_z t ht))
    (fun z _ hadm_z ↦ isPiecewiseContinuousOn_of_continuousOn
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.neg.comp_continuousOn (uIcc_of_le
        (by linarith : (0 : ℝ) ≤ T) ▸ ((P.isAdmissible_iff _ _).mp hadm_z).2.1.continuousOn)))
    hadj_pc1 hadj_T (fun t _ z _ ↦ by
      rw [show P.U = Icc 0 1 from rfl]; exact (aff_unit_sup (hpt t z)).1)
    hpw_ode hmax fun t ht ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      !₂[if t < T - 2 then twoSectorP T t else twoSectorQ T t, 1]).toLinearMap.concaveOn
      ((convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
      |>.congr fun z hz ↦ by
        rw [hHam_pos t ht z hz, ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
          PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
        split_ifs <;> ring
  exact ⟨hadj_pc1, hadj_T, hpw_ode, hp_gt_q, hp_le_q, hmax, hHam_pos, hloc, hglob, hex, huniq⟩
end TwoSectorInvestment

/-! ### Source Discrepancies (`1-1-PMP.tex:282`, `1-4-Arrow.tex:120-122, 130, 140-143`) -/
section Errata
/-- **Erratum (`Beispiel2Sektoren` objective)**: the claimed formula
`y₀ * T + (1 / 2) * (T - t - 2) ^ 2 * x₀ * exp (T - 2)` contains an unbound `t` and disagrees with
`y₀ * T + 2 * x₀ * exp (T - 2)` whenever `(T - t - 2) ^ 2 ≠ 4`. -/
theorem twoSector_l282_objective_erratum :
    (∀ x₀ y₀ T t : ℝ, 0 < x₀ → 2 < T →
      (∫ s in (0 : ℝ)..T, twoSectorYStar x₀ y₀ T s =
          y₀ * T + (1 / 2) * (T - t - 2) ^ 2 * x₀ * Real.exp (T - 2) ↔
        (T - t - 2) ^ 2 = 4)) ∧
    ¬ (∀ x₀ y₀ T t : ℝ, 0 < x₀ → 0 < y₀ → 2 < T → t ∈ Icc 0 T →
      ∫ s in (0 : ℝ)..T, twoSectorYStar x₀ y₀ T s =
        y₀ * T + (1 / 2) * (T - t - 2) ^ 2 * x₀ * Real.exp (T - 2)) := by
  refine ⟨fun x₀ _ T t hx₀ hT ↦ ?_, fun h ↦ ?_⟩
  · rw [(twoSector_objective hT).2]; constructor <;> intro heq
    · linarith [mul_right_cancel₀ (mul_ne_zero hx₀.ne' (Real.exp_ne_zero (T - 2)))
        (show 2 * (x₀ * Real.exp (T - 2)) =
          ((1 / 2) * (T - t - 2) ^ 2) * (x₀ * Real.exp (T - 2)) by linarith)]
    · rw [show (1 / 2) * (T - t - 2) ^ 2 * x₀ * Real.exp (T - 2) =
        ((1 / 2) * (T - t - 2) ^ 2) * (x₀ * Real.exp (T - 2)) by ring, heq]; norm_num; ring
  · have hb := h 1 1 3 1 zero_lt_one zero_lt_one (by norm_num) ⟨zero_le_one, by norm_num⟩
    rw [(twoSector_objective (x₀ := 1) (y₀ := 1) (by norm_num)).2] at hb; norm_num at hb

/-- **Erratum (`BeispielLinInv` Arrow Hamiltonian)**: the maximized Hamiltonian on `Set.univ`
equals `K` (not `exp (T - (1 + t)) * K`) for `K < 0`, `t ∈ [0, T - 1)`, so it fails global concavity
on `ℝ` (it is concave only on `{K | 0 < K}`). -/
theorem linInv_arrow_l120_l122_hamiltonian_erratum :
    ∀ K₀ T t : ℝ, 1 < T → t ∈ Ico 0 (T - 1) →
      standardHamiltonian (linInvProblem K₀ T) t (-1) (linInvP T t) ≠
        Real.exp (T - (1 + t)) * (-1) ∧
      ¬ ConcaveOn ℝ (Set.univ : Set ℝ)
        (fun K ↦ standardHamiltonian (linInvProblem K₀ T) t K (linInvP T t)) := by
  intro K₀ T t hT ht
  have hp1 : 1 < linInvP T t := by
    simp only [linInvP_apply, ite_eq_left ht.2]; exact Real.one_lt_exp_iff.mpr (by linarith [ht.2])
  have hneg : standardHamiltonian (linInvProblem K₀ T) t (-1) (linInvP T t) = -1 := by
    rw [standardHamiltonian_apply, linInvProblem_U, (aff_unit_sup (a := -(linInvP T t - 1))
      (b := -1) fun u ↦ by simp only [linInvProblem_φ, linInvProblem_f, standardPontryagin_apply,
        RCLike.inner_apply, conj_trivial]; ring).2, max_eq_left (by linarith)]
  have h0 : standardHamiltonian (linInvProblem K₀ T) t 0 (linInvP T t) = 0 := by
    rw [standardHamiltonian_apply]; simp [linInvProblem_U, linInvProblem_φ, linInvProblem_f]
  have hpos : standardHamiltonian (linInvProblem K₀ T) t 1 (linInvP T t) = linInvP T t := by
    simpa [ite_eq_left ht.2, linInvP_apply] using (linInv_pmp_and_arrow_optimality (K₀ := 1)
      zero_lt_one hT).2.2.2.2.2.2.1 t ⟨ht.1, by linarith [ht.2]⟩ 1 zero_lt_one
  exact ⟨by rw [hneg]; simp only [linInvP_apply, ite_eq_left ht.2] at hp1; linarith,
    not_concaveOn_univ_of_mid (1 : ℝ) (by rw [h0, hpos, hneg]; linarith)⟩

/-- **Erratum (`Beispiel2Sektoren` Arrow Hamiltonian)**: (1) the claimed Pontryagin formula omits
`q`; (2) the claimed maximized Hamiltonian disagrees with `standardHamiltonian` for `x > 0`; and
(3) on `Set.univ`, `z ↦ standardHamiltonian ...` is not concave for `t ∈ [0, T - 2)`. -/
theorem twoSector_arrow_l130_l140_hamiltonian_erratum :
    (¬ ∀ x₀ y₀ T t u p q : ℝ, ∀ z : EuclideanSpace ℝ (Fin 2), 0 < x₀ → 0 < y₀ → 2 < T →
      standardPontryagin (twoSectorProblem x₀ y₀ T).φ (twoSectorProblem x₀ y₀ T).f t z u !₂[p, q] =
        (u * (p - q) + 1) * z 0 + z 1) ∧
    (¬ ∀ x₀ y₀ T t : ℝ, ∀ z : EuclideanSpace ℝ (Fin 2), 0 < x₀ → 0 < y₀ → 2 < T → t ∈ Icc 0 T →
      0 < z 0 → standardHamiltonian (twoSectorProblem x₀ y₀ T) t z (twoSectorAdj T t) =
        if t < T - 2 then (twoSectorP T t - twoSectorQ T t + 1) * z 0 + z 1 else z 0 + z 1) ∧
    ∀ x₀ y₀ T t : ℝ, 2 < T → t ∈ Ico 0 (T - 2) →
      ¬ ConcaveOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ standardHamiltonian (twoSectorProblem x₀ y₀ T) t z (twoSectorAdj T t)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun x₀ y₀ T t hT ht ↦ ?_⟩
  · simpa [PiLp.inner_apply, Fin.sum_univ_two] using
      h 1 1 3 0 0 1 0 !₂[1, 0] zero_lt_one zero_lt_one (by norm_num)
  · have hT := h 1 1 3 3 !₂[1, 0] zero_lt_one zero_lt_one (by norm_num)
      ⟨by norm_num, le_rfl⟩ (by simp)
    have hv := (twoSector_pmp_and_arrow_optimality (x₀ := 1) (y₀ := 1) (T := 3) zero_lt_one
      (by norm_num)).2.2.2.2.2.2.1 3 ⟨by norm_num, le_rfl⟩ !₂[1, 0] (by simp)
    rw [hv, ite_eq_right (by norm_num : ¬ ((3 : ℝ) < 3 - 2))] at hT
    simp only [twoSectorQ_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hT; norm_num at hT
  · let zPos : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    have h0 : standardHamiltonian (twoSectorProblem x₀ y₀ T) t 0 (twoSectorAdj T t) = 0 := by
      rw [standardHamiltonian_apply]; simp [PiLp.inner_apply, Fin.sum_univ_two]
    have hopt := twoSector_pmp_and_arrow_optimality (x₀ := 1) (y₀ := y₀) (T := T) zero_lt_one hT
    have hpos : standardHamiltonian (twoSectorProblem x₀ y₀ T) t zPos (twoSectorAdj T t) =
        twoSectorP T t := by
      simpa [zPos, ite_eq_left ht.2] using
        hopt.2.2.2.2.2.2.1 t ⟨ht.1, by linarith [ht.2]⟩ zPos (by simp [zPos])
    have hpq := hopt.2.2.2.1 t ht
    have hneg : standardHamiltonian (twoSectorProblem x₀ y₀ T) t (-zPos) (twoSectorAdj T t) =
        -twoSectorQ T t := by
      rw [show -zPos = !₂[-1, 0] by ext i; fin_cases i <;> simp [zPos], standardHamiltonian_apply,
        twoSectorProblem_U, (aff_unit_sup (a := -(twoSectorP T t - twoSectorQ T t))
          (b := -twoSectorQ T t) fun u ↦ by
            rw [twoSector_pt, twoSectorAdj_apply]; simp; ring).2, max_eq_left (by linarith)]
    exact not_concaveOn_univ_of_mid zPos (by rw [h0, hpos, hneg]; linarith)
end Errata
end Papers.arxiv_2503_07134
