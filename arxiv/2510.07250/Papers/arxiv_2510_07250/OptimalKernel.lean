module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengqi Lou, Guy Bresler, Ashwin Pananjady,
   "Efficient reductions from a Gaussian source with applications to statistical-computational
   tradeoffs", arXiv:2510.07250, https://arxiv.org/abs/2510.07250. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07250.Defs
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Mixture.Basic
import Papers.arxiv_2510_07250.FaaDiBruno
import TauCeti.Probability.Density
/-! # Optimal Signed Kernel, Deficiency Decomposition, and Rejection Sampling (`arXiv:2510.07250`)
Main declarations: `landau_kolmogorov_exp_bound`, `prop_optimal_signed_kernel`,
`lemma_tv_deficiency_decompose`, `markov_deficiency_le`, `probTvDist_bind_rejKernel_le_exp`.
Source correspondence: `\label{prop:optimal-signed-kernel}`, `\label{error-rk-sampling}`. -/
@[expose] public section
noncomputable section
open Filter PaperLib Function MeasureTheory Polynomial ProbabilityTheory Set
open Real (exp sqrt exp_pos exp_nonneg exp_add exp_sub exp_zero exp_le_exp exp_le_one_iff
  exp_nat_mul sqrt_pos sqrt_mul sqrt_sq sqrt_sq_eq_abs sqrt_le_sqrt norm_eq_abs norm_of_nonneg
  sSup_le sSup_nonneg add_one_le_exp tendsto_exp_atBot pi_pos)
open TauCeti.Probability (uniformMeasure uniformMeasure_apply integral_withDensity_ofReal)
open ENNReal (ofReal toReal_ofReal ofReal_mul ofReal_inv_of_pos ofReal_zero ofReal_one ofReal_ne_top
  ofReal_sub ofReal_add ofReal_le_ofReal ofReal_lt_top ofReal_tsum_of_nonneg toReal_mul toReal_mono)
open scoped ENNReal NNReal Topology Nat
namespace Papers.arxiv_2510_07250
private lemma sDefAt_eq (σ S v θ) : signedDeficiencyAt σ S v θ = (1 / 2 : ℝ) * ∫ y, |(∫ x, S y x *
    gaussianSourceDensity σ θ x) - v y θ| := rfl
private lemma sDef_eq (Θ σ S v) : signedDeficiency Θ σ S v = sSup ((fun θ ↦ signedDeficiencyAt σ S v
    θ) '' Θ) := rfl
private lemma sDefENN_eq (σ S v θ) : signedDeficiencyENN σ S v θ = (1 / 2 : ℝ≥0∞) * ∫⁻ y, ofReal |(∫
    x, S y x * gaussianSourceDensity σ θ x) - v y θ| := rfl
private lemma jPos_eq (S x) : jordanPosMass S x = ∫ y, max (S y x) 0 := rfl
private lemma jNeg_eq (S x) : jordanNegMass S x = ∫ y, max (-S y x) 0 := rfl
private lemma tDens_eq (S y x) : truncMarkovDensity S y x = if 0 < jordanPosMass S x then max (S y
    x) 0 / jordanPosMass S x else gaussianPDFReal 0 1 y := rfl
private lemma cd_iter {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) : ∀ k : ℕ, ContDiff ℝ ⊤ (iteratedDeriv k g)
  | 0 => by simpa using hg
  | k + 1 => by rw [iteratedDeriv_succ']; exact cd_iter (contDiff_succ_iff_deriv.mp hg).2.2 k
section LandauKolmogorov
variable {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (hvan : ∀ k : ℕ, Tendsto (fun x : ℝ ↦ iteratedDeriv k g x
  * exp (-x ^ 2)) atTop (𝓝 0) ∧ Tendsto (fun x : ℝ ↦ iteratedDeriv k g x * exp (-x ^ 2)) atBot (𝓝
  0)) (hL2 : Integrable (fun x : ℝ ↦ g x ^ 2 * exp (-x ^ 2)))
include hg hvan hL2
/-- Sub-Gaussian exponential bound on all derivatives via Landau–Kolmogorov bootstrap. -/
theorem landau_kolmogorov_exp_bound : ∀ k : ℕ, ∃ C η : ℝ, 0 < η ∧ ∀ x : ℝ, |iteratedDeriv k g x| ≤ C
    * exp ((1 - η) * x ^ 2) := by
  have hvb : ∀ m : ℕ, ∃ B ≥ 0, ∀ x, |iteratedDeriv m g x| ≤ B * exp (x ^ 2) := fun m ↦ (by
    obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (hvan m).1 1 zero_lt_one);
      obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp (hvan m).2 1 zero_lt_one); let
      R := max |R₁| |R₂|; have hR0 : 0 ≤ R := (abs_nonneg R₁).trans (le_max_left _ _); obtain ⟨x₀,
      _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, neg_nonpos.mpr hR0, hR0⟩ (f := fun x ↦
      |iteratedDeriv m g x * exp (-x ^ 2)|) ((hg.continuous_iteratedDeriv m (by simp)).mul (by
        fun_prop)).abs.continuousOn; refine ⟨max 1 |iteratedDeriv m g x₀ * exp (-x₀ ^ 2)|, (by
        positivity), fun x ↦ ?_⟩
    have hx : |iteratedDeriv m g x * exp (-x ^ 2)| ≤ max 1 |iteratedDeriv m g x₀ * exp (-x₀ ^ 2)| :=
      (le_total |x| R).elim (fun h ↦ (hx₀ (abs_le.mp h)).trans (le_max_right _ _)) fun h ↦
        (le_abs.mp h).elim
          (fun h1 ↦ by simpa [Real.dist_eq] using (hR₁ x ((le_abs_self R₁).trans ((le_max_left _
          _).trans h1))).le.trans (le_max_left _ _))
          (fun h2 ↦ by simpa [Real.dist_eq] using (hR₂ x (by
            linarith [neg_abs_le R₂, le_max_right |R₁| |R₂|])).le.trans (le_max_left _ _)); rw
          [abs_mul, abs_of_pos (exp_pos _)] at hx; exact (by
            rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] : |iteratedDeriv m g x| =
              (|iteratedDeriv m g x| * exp (-x ^ 2)) * exp (x ^ 2)) ▸ mul_le_mul_of_nonneg_right hx
          (exp_nonneg _)); let sd : ℝ → ℝ → ℝ := fun x δ ↦ if 0 ≤ x then x - δ else x + δ
  have hsd : ∀ x {δ}, 0 ≤ δ → δ ≤ 1 → |sd x δ - x| = δ ∧
      ∀ t ∈ uIcc x (sd x δ), t ^ 2 ≤ x ^ 2 + 1 ∧ |x - t| ≤ δ := fun x {δ} h0 h1 ↦
    ⟨by by_cases hx : 0 ≤ x <;> simp [sd, hx, abs_of_nonneg h0], fun t ht ↦
      if hx : 0 ≤ x then by
        rw [show sd x δ = x - δ from ite_eq_left hx, uIcc_of_ge (sub_le_self x h0), mem_Icc] at ht
        exact ⟨by rcases le_total x 1 with h | h <;> nlinarith [ht.1, ht.2, sq_nonneg x],
          by rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]; linarith [ht.1]⟩
      else by
        rw [show sd x δ = x + δ from ite_eq_right hx, uIcc_of_le (le_add_of_nonneg_right h0),
          mem_Icc] at ht
        exact ⟨by rcases le_total (-1) x with h | h <;> nlinarith [ht.1, ht.2, sq_nonneg x],
          by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]⟩⟩
  suffices hs : ∀ k : ℕ, ∃ C η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ x, |iteratedDeriv k g x| ≤ C * exp ((1 - η) * x ^ 2) from
    fun k ↦ let ⟨C, η, hη0, _, _, hbd⟩ := hs k; ⟨C, η, hη0, hbd⟩
  intro k; induction k with
  | zero =>
    obtain ⟨B₁, hB₁0, hB₁⟩ := hvb 1; simp only [iteratedDeriv_one, iteratedDeriv_zero] at hB₁ ⊢; let
      M₀ := max 0 (∫ t, g t ^ 2 * exp (-t ^ 2)); refine ⟨sqrt (M₀ * exp 1) + B₁ * exp 1, 1 / 4, (by
        norm_num), (by norm_num), (by positivity), fun x ↦ ?_⟩; let δ := exp (-((1 / 4 : ℝ) * x ^
      2)); let v := sd x δ; have hd0 : 0 < δ := exp_pos _; obtain ⟨hv_sub, hsp⟩ := hsd x hd0.le
      (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])); obtain ⟨t₀, ht₀, hmin⟩ :=
      isCompact_Icc.exists_isMinOn ⟨x, left_mem_uIcc⟩ (f := fun t ↦ g t ^ 2 * exp (-t ^ 2))
      ((hg.continuous.pow 2).mul (by fun_prop)).continuousOn; have hm := setIntegral_mono_on
      (integrableOn_const (s := uIoc x v) (hs := measure_Ioc_lt_top.ne)) hL2.integrableOn
      measurableSet_Ioc fun t (ht : t ∈ uIoc x v) ↦ hmin (Ioc_subset_Icc_self ht); rw
      [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_uIoc, toReal_ofReal (abs_nonneg
      _), show |v - x| = δ from hv_sub] at hm; have hmul := mul_le_mul_of_nonneg_right ((hm.trans
      (setIntegral_le_integral hL2 (ae_of_all _ fun _ ↦ (by positivity)))).trans (le_max_right 0 _))
      (div_nonneg (exp_nonneg (t₀ ^ 2)) hd0.le); rw [show δ * (g t₀ ^ 2 * exp (-t₀ ^ 2)) * (exp (t₀
      ^ 2) / δ) = g t₀ ^ 2 * (exp (-t₀ ^ 2) * exp (t₀ ^ 2)) * (δ / δ) from (by ring), ← exp_add,
      neg_add_cancel, exp_zero, div_self hd0.ne', mul_one, mul_one] at hmul; have hexp : exp (t₀ ^
      2) / δ ≤ exp 1 * exp ((3 / 4 : ℝ) * x ^ 2) ^ 2 := (by
        dsimp only [δ]; rw [← exp_sub, ← exp_nat_mul, ← exp_add]; push_cast; exact exp_le_exp.mpr
          (by nlinarith [(hsp t₀ ht₀).1])); have hgt₀ : |g t₀| ≤ sqrt (M₀ * exp 1) * exp ((3 / 4 :
      ℝ) * x ^ 2) := (by simpa [sqrt_sq_eq_abs, sqrt_mul (by positivity : 0 ≤ M₀ * exp 1), sqrt_sq
                           (exp_nonneg _)] using sqrt_le_sqrt (hmul.trans
                           ((mul_le_mul_of_nonneg_left hexp (le_max_left 0 _)).trans_eq (mul_assoc
                           M₀ (exp 1) _).symm))); have hmv := (convex_Icc _
      _).norm_image_sub_le_of_norm_deriv_le (fun s _ ↦ (hg.differentiable (by simp)) s) (fun s hs ↦
      (by simpa [norm_eq_abs] using (hB₁ s).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hsp s
            hs).1) hB₁0))) ht₀ left_mem_uIcc; rw [norm_eq_abs] at hmv; have hsub : |g x - g t₀| ≤ B₁
      * exp 1 * exp ((3 / 4 : ℝ) * x ^ 2) := (hmv.trans (mul_le_mul_of_nonneg_left (hsp t₀ ht₀).2
      (by positivity))).trans_eq (by dsimp only [δ]; rw [mul_assoc B₁, ← exp_add, mul_assoc B₁, ←
                                       exp_add]; congr 2; ring); have htri := (abs_add_le (g x - g
      t₀) (g t₀)).trans (add_le_add hsub hgt₀); rw [sub_add_cancel] at htri; exact htri.trans_eq (by
        rw [show (1 - (1 / 4 : ℝ)) * x ^ 2 = (3 / 4 : ℝ) * x ^ 2 from (by ring)]; ring)
  | succ k ih =>
    obtain ⟨Ck, ηk, hηk0, hηk1, hCk0, hbd⟩ := ih; obtain ⟨B, hB0, hB⟩ := hvb (k + 2); refine ⟨2 * Ck
      * exp (1 - ηk) + B * exp 1, ηk / 2, half_pos hηk0, (by linarith), (by positivity), fun x ↦
      ?_⟩; let h := iteratedDeriv k g; have hh : ContDiff ℝ 2 h := (cd_iter hg k).of_le le_top; let
      δ := exp (-((ηk / 2) * x ^ 2)); let v := sd x δ; have hd0 : 0 < δ := exp_pos _; obtain
      ⟨hv_sub, hsp⟩ := hsd x hd0.le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])); have hab :
      min x v < max x v := min_lt_max.mpr fun hxv ↦ hd0.ne' (by
        rw [← hv_sub, show sd x δ = v from rfl, ← hxv, sub_self, abs_zero]); obtain ⟨c, hcI, hce⟩ :=
      exists_deriv_eq_slope h hab hh.continuous.continuousOn ((hh.of_le (by
        norm_num)).differentiable one_ne_zero).differentiableOn; have hc := Ioo_subset_Icc_self hcI;
      have hlen : max x v - min x v = δ := (by
        rw [show δ = |v - x| from hv_sub.symm]; rcases le_total x v with hl | hl <;> simp [hl,
          abs_of_nonneg, abs_sub_comm]); let M₀ := Ck * exp (1 - ηk) * exp ((1 - ηk) * x ^ 2); let
      M₂ := B * exp 1 * exp (x ^ 2); have hM₀ : ∀ t ∈ uIcc x v, |h t| ≤ M₀ := fun t ht ↦ (hbd
      t).trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsp t ht).1
      (by linarith))) hCk0).trans_eq (by rw [mul_add, mul_one, exp_add]; ring)); have hM₂ : ∀ t ∈
      uIcc x v, |deriv (deriv h) t| ≤ M₂ := fun t ht ↦ (by
        rw [show deriv (deriv h) = iteratedDeriv (k + 2) g from (by
            simp only [h, ← iteratedDeriv_succ, Nat.add_succ, Nat.add_zero])]; exact (hB t).trans
          ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hsp t ht).1) hB0).trans_eq (by
            rw [exp_add]; ring))); have h1 : |deriv h c| ≤ 2 * M₀ / δ := (by
        rw [hce, abs_div, abs_of_pos (sub_pos.mpr hab), hlen]; exact div_le_div_of_nonneg_right
          ((abs_sub _ _).trans (by linarith [hM₀ _ ⟨hab.le, le_rfl⟩, hM₀ _ ⟨le_rfl, hab.le⟩]))
          hd0.le); have hmv : |deriv h x - deriv h c| ≤ M₂ * |x - c| := (by
        simpa [norm_eq_abs] using (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le (fun t _ ↦
          ((hh.deriv' (n := 1)).differentiable one_ne_zero) t) (fun t ht ↦ (by
            simpa [norm_eq_abs] using hM₂ t ht)) hc left_mem_uIcc); have h2 : |deriv h x - deriv h
      c| ≤ M₂ * δ := hmv.trans (mul_le_mul_of_nonneg_left (by
        rw [← hlen, abs_le]; constructor <;> linarith [hc.1, hc.2, min_le_left x v, min_le_right x
          v, le_max_left x v, le_max_right x v]) (by positivity)); have htri := (abs_add_le (deriv h
      x - deriv h c) (deriv h c)).trans (add_le_add h2 h1); rw [sub_add_cancel, ←
      iteratedDeriv_succ] at htri; refine htri.trans_eq ?_; dsimp [M₀, M₂, δ]; rw [mul_assoc (B *
      _), ← exp_add, ← mul_assoc (2 : ℝ), mul_div_assoc, ← exp_sub, show (1 - ηk) * x ^ 2 - -((ηk /
      2) * x ^ 2) = (1 - ηk / 2) * x ^ 2 from (by ring), show x ^ 2 + -((ηk / 2) * x ^ 2) = (1 - ηk
      / 2) * x ^ 2 from (by ring)]; ring
private lemma poly_exp_bd (j : ℕ) (P : Polynomial ℝ) : ∃ K η : ℝ, 0 < η ∧ ∀ x, |iteratedDeriv j g x
    * P.eval x * exp (-x ^ 2)| ≤ K * exp (-η * x ^ 2) := by
  obtain ⟨C, η₀, hη₀, hbd⟩ := landau_kolmogorov_exp_bound hg hvan hL2 j; let a := η₀ / 2; have ha :
    0 < a := half_pos hη₀; have hC0 : 0 ≤ C := (by simpa using (abs_nonneg _).trans (hbd 0)); refine
    ⟨C * ∑ m ∈ P.support, |P.coeff m| * ((m ! : ℝ) / (a / 2) ^ m * exp a), a, ha, fun x ↦ ?_⟩; have
    h1 := (mul_le_mul_of_nonneg_right (hbd x) (exp_nonneg _)).trans_eq (by
      rw [mul_assoc, ← exp_add, show (1 - η₀) * x ^ 2 + (η₀ - 1) * x ^ 2 = 0 from (by ring),
        exp_zero, mul_one]); have hP : |P.eval x| * exp (-a * x ^ 2) ≤ ∑ m ∈ P.support, |P.coeff m|
    * ((m ! : ℝ) / (a / 2) ^ m * exp a) := (by
      rw [eval_eq_sum, sum_def]; refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
        (exp_nonneg _)).trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun m _ ↦ ?_; rw
        [abs_mul, abs_pow, mul_assoc, ← sq_abs]; exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left
        zero_le_one) m) (exp_nonneg _)).trans (TauCeti.one_add_pow_mul_exp_neg_mul_sq_le ha m))
        (abs_nonneg _)); rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), show exp (-x
    ^ 2) = exp ((η₀ - 1) * x ^ 2) * exp (-a * x ^ 2) * exp (-a * x ^ 2) from (by
      dsimp [a]; rw [← exp_add, ← exp_add]; congr 1; ring), show |iteratedDeriv j g x| * |P.eval x|
    * (exp ((η₀ - 1) * x ^ 2) * exp (-a * x ^ 2) * exp (-a * x ^ 2)) = (|iteratedDeriv j g x| * exp
    ((η₀ - 1) * x ^ 2)) * (|P.eval x| * exp (-a * x ^ 2)) * exp (-a * x ^ 2) from (by ring)]; exact
    mul_le_mul_of_nonneg_right (mul_le_mul h1 hP (by positivity) hC0) (exp_nonneg _)
theorem integrable_iteratedDeriv_mul_poly_mul_exp (j : ℕ) (P : Polynomial ℝ) : Integrable (fun x : ℝ
    ↦ iteratedDeriv j g x * P.eval x * exp (-x ^ 2)) := by
  obtain ⟨K, η, hη, hbd⟩ := poly_exp_bd hg hvan hL2 j P; exact ((integrable_exp_neg_mul_sq
    hη).const_mul K).mono' (((hg.continuous_iteratedDeriv j (by simp)).mul P.continuous).mul (by
      fun_prop)).aestronglyMeasurable (ae_of_all _ fun x ↦ (by
      simpa only [norm_eq_abs] using hbd x))
theorem tendsto_iteratedDeriv_mul_poly_mul_exp_atTop (j : ℕ) (P : Polynomial ℝ) : Tendsto (fun x : ℝ
    ↦ iteratedDeriv j g x * P.eval x * exp (-x ^ 2)) atTop (𝓝 0) := by
  obtain ⟨K, η, hη, hbd⟩ := poly_exp_bd hg hvan hL2 j P; exact squeeze_zero_norm (fun x ↦ (by
      simpa [norm_eq_abs] using hbd x)) (by
      simpa using tendsto_const_nhds.mul (tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_neg_iff_pos.mpr hη) (tendsto_pow_atTop (α := ℝ) two_ne_zero))))
theorem tendsto_iteratedDeriv_mul_poly_mul_exp_atBot (j : ℕ) (P : Polynomial ℝ) : Tendsto (fun x : ℝ
    ↦ iteratedDeriv j g x * P.eval x * exp (-x ^ 2)) atBot (𝓝 0) := by
  obtain ⟨K, η, hη, hbd⟩ := poly_exp_bd hg hvan hL2 j P; exact squeeze_zero_norm (fun x ↦ (by
      simpa [norm_eq_abs] using hbd x)) (by
      simpa using tendsto_const_nhds.mul (tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_neg_iff_pos.mpr hη) (by simpa only [Function.comp_def, neg_sq] using (tendsto_pow_atTop
                                       (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop))))
/-- Gaussian integration-by-parts identity against physicists' Hermite polynomials. -/
theorem integral_iteratedDeriv_mul_exp_eq_physHermite (m : ℕ) : ∫ x : ℝ, iteratedDeriv m g x * exp
    (-x ^ 2) = ∫ x : ℝ, g x * physHermite m x * exp (-x ^ 2) := by
  let hp : ℕ → Polynomial ℝ := fun k ↦ C ((sqrt 2) ^ k) * ((hermite k).map (algebraMap ℤ ℝ)).comp (C
    (sqrt 2) * X); have hev : ∀ k x, (hp k).eval x = physHermite k x := fun k x ↦ (by
      change _ = (sqrt 2) ^ k * Polynomial.aeval _ _; rw [← eval_map_algebraMap]; simp [hp, mul_comm
        x (sqrt 2)]); have hrod : ∀ k t, physHermite k t * exp (-t ^ 2) = (-1 : ℝ) ^ k *
    iteratedDeriv k (fun y ↦ exp (-y ^ 2)) t := fun k t ↦ (by
      rw [physHermite_eq_rodrigues]; linear_combination (-1 : ℝ) ^ k * iteratedDeriv k (fun y ↦ exp
        (-y ^ 2)) t * (by rw [← exp_add, add_neg_cancel, exp_zero] : exp (t ^ 2) * exp (-t ^ 2) = 1)
    ); have hdh : ∀ k x, HasDerivAt (fun t ↦ physHermite k t * exp (-t ^ 2)) (-(physHermite (k + 1)
    x * exp (-x ^ 2))) x := fun k x ↦ (by
      simp_rw [hrod k]; refine ((iteratedDeriv_succ (n := k) (f := fun y ↦ exp (-y ^ 2)) ▸
        (((Real.contDiff_exp.comp (contDiff_id.pow 2).neg : ContDiff ℝ ⊤
        _).differentiable_iteratedDeriv k (by simp) x).hasDerivAt)).const_mul _).congr_deriv (by
          rw [hrod (k + 1), pow_succ]; ring))
  suffices h : ∀ k j : ℕ, k + j = m → ∫ x, iteratedDeriv j g x * physHermite k x * exp (-x ^ 2) = ∫
    x, g x * physHermite m x * exp (-x ^ 2) by
    simpa [show ∀ x, physHermite 0 x = 1 from fun x ↦ (by rw [← hev 0 x]; simp [hp])] using h 0 m
      (Nat.zero_add m)
  intro k j hkj; induction j generalizing k with
  | zero => subst hkj; rfl
  | succ j ih =>
    rw [← ih (k + 1) (by omega)]; have hi1 := integrable_iteratedDeriv_mul_poly_mul_exp hg hvan hL2
      (j + 1) (hp k); have hi2 := integrable_iteratedDeriv_mul_poly_mul_exp hg hvan hL2 j (hp (k +
      1)); have htT := tendsto_iteratedDeriv_mul_poly_mul_exp_atTop hg hvan hL2 j (hp k); have htB
      := tendsto_iteratedDeriv_mul_poly_mul_exp_atBot hg hvan hL2 j (hp k); simp_rw [hev]
      at hi1 hi2 htT htB; have hda : ∀ x, HasDerivAt (fun t ↦ iteratedDeriv j g t * (physHermite k t
      * exp (-t ^ 2))) (iteratedDeriv (j + 1) g x * physHermite k x * exp (-x ^ 2) - iteratedDeriv j
      g x * physHermite (k + 1) x * exp (-x ^ 2)) x := fun x ↦ ((iteratedDeriv_succ (n := j) (f :=
      g) ▸ (hg.differentiable_iteratedDeriv j (by simp) x).hasDerivAt).mul (hdh k x)).congr_deriv
      (by ring); have hftc := integral_of_hasDerivAt_of_tendsto hda (hi1.sub hi2) (by
        simpa [mul_assoc] using htB) (by simpa [mul_assoc] using htT); rw [sub_self, integral_sub
      hi1 hi2] at hftc; linarith
end LandauKolmogorov
theorem integral_normHermite_mul_exp_eq_hermiteFunction {v : ℝ → ℝ → ℝ} (σ θ y : ℝ) (n : ℕ) : (∫ x :
    ℝ, v y (θ + sqrt 2 * σ * x) * normHermite n x * exp (-x ^ 2)) * normHermite n 0 = (∫ x : ℝ, v y
    (θ + sqrt 2 * σ * x) * exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
    TauCeti.hermiteFunction n 0 := by
  rw [show normHermite n 0 = TauCeti.hermiteFunction n 0 from (by
      simpa using normHermite_mul_exp_eq_hermiteFunction n 0)]; congr 2; ext x; rw [←
    normHermite_mul_exp_eq_hermiteFunction n x, ← show exp (-(x ^ 2 / 2)) * exp (-(x ^ 2 / 2)) = exp
    (-x ^ 2) from (by rw [← exp_add]; congr 1; ring)]; ring
private lemma iterDeriv_add_mul {θ c : ℝ} (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t ↦ f (θ + c * t)) x = c ^ k * iteratedDeriv k f (θ + c * x) := by
  simpa [add_comm θ] using iteratedDeriv_comp_affine hf k c θ x
private lemma du_shift {σ : ℝ} (hσ : 0 < σ) {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (θ : ℝ) (k : ℕ) (x :
    ℝ) : iteratedDeriv k f (θ + sqrt 2 * σ * x) * gaussianSourceDensity σ θ (θ + sqrt 2 * σ * x) =
    ((sqrt 2 * σ) ^ k * sqrt Real.pi * (sqrt 2 * σ))⁻¹ * (iteratedDeriv k (fun t ↦ f (θ + sqrt 2 * σ
    * t)) x * exp (-x ^ 2)) := by
  have hc := (mul_pos (sqrt_pos.mpr zero_lt_two) hσ).ne'; rw [iterDeriv_add_mul f hf k x,
    gaussianSourceDensity_eq hσ, add_sub_cancel_left, show sqrt (2 * Real.pi) * σ = sqrt Real.pi *
    (sqrt 2 * σ) from (by rw [sqrt_mul zero_lt_two.le]; ring), show (sqrt 2 * σ * x) ^ 2 / (2 * σ ^
    2) = x ^ 2 from (by rw [mul_pow, mul_pow, Real.sq_sqrt zero_lt_two.le]; field_simp [hσ.ne'])];
    field_simp [(sqrt_pos.mpr pi_pos).ne', hc, pow_ne_zero k hc]
section TargetDeconvolution
variable {Θ : Set ℝ} {σ : ℝ} {v : ℝ → ℝ → ℝ} (hσ : 0 < σ) (hreg : TargetRegularityAssumptions Θ σ v)
include hσ hreg
private lemma target_hyps {θ : ℝ} (hθ : θ ∈ Θ) (y : ℝ) :
    let g := fun x ↦ v y (θ + sqrt 2 * σ * x)
    ContDiff ℝ ⊤ g ∧ (∀ k, Tendsto (fun x ↦ iteratedDeriv k g x * exp (-x ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ iteratedDeriv k g x * exp (-x ^ 2)) atBot (𝓝 0)) ∧
      Integrable (fun x ↦ g x ^ 2 * exp (-x ^ 2)) := by
  let c := sqrt 2 * σ; have hc : 0 < c := mul_pos (sqrt_pos.mpr zero_lt_two) hσ; refine
    ⟨(hreg.smooth y).comp (contDiff_const.add (contDiff_const.mul contDiff_id)), fun k ↦ ?_, (by
      simpa only [c, add_comm θ] using hreg.hermiteL2 y θ hθ)⟩; rw [show (fun x ↦ iteratedDeriv k
    (fun x ↦ v y (θ + c * x)) x * exp (-x ^ 2)) = fun x ↦ c ^ k * (iteratedDeriv k (fun t ↦ v y t)
    (θ + c * x) * exp (-((θ + c * x - θ) ^ 2 / (2 * σ ^ 2)))) from funext fun x ↦ (by
      rw [iterDeriv_add_mul (v y) (hreg.smooth y) k x, add_sub_cancel_left, show (c * x) ^ 2 / (2 *
        σ ^ 2) = x ^ 2 from (by dsimp [c]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_lt_two.le];
                                  field_simp [hσ.ne'])]; ring)]; exact ⟨(by
      simpa using ((hreg.vanish k y θ hθ).1.comp ((tendsto_const_nhds (x := θ)).add_atTop
        (Tendsto.const_mul_atTop hc tendsto_id))).const_mul _), (by
      simpa using ((hreg.vanish k y θ hθ).2.comp ((tendsto_const_nhds (x := θ)).add_atBot
        (Tendsto.const_mul_atBot hc tendsto_id))).const_mul _)⟩
theorem integrable_iteratedDeriv_mul_gaussianSourceDensity {θ : ℝ} (hθ : θ ∈ Θ) (y : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ iteratedDeriv k (fun t ↦ v y t) x * gaussianSourceDensity σ θ x) := by
  obtain ⟨hg, hvan, hL2⟩ := target_hyps hσ hreg hθ y; let c := sqrt 2 * σ; have hc : 0 < c :=
    mul_pos (sqrt_pos.mpr zero_lt_two) hσ; exact (((integrable_comp_mul_left_iff (fun u ↦
    iteratedDeriv k (fun t ↦ v y t) (θ + u) * gaussianSourceDensity σ θ (θ + u)) hc.ne').mp
    (((integrable_iteratedDeriv_mul_poly_mul_exp hg hvan hL2 k 1).const_mul (c ^ k * sqrt Real.pi *
    c)⁻¹).congr (ae_of_all _ fun x ↦ (by dsimp only; rw [du_shift hσ (hreg.smooth y) θ k x,
                                           eval_one, mul_one])))).comp_add_left (-θ)).congr
    (ae_of_all _ fun _ ↦ (by simp))
/-- Even-order Gaussian derivative integral equals normalized Hermite projection at zero. -/
theorem integral_coeff_iteratedDeriv_mul_gaussianSourceDensity {θ : ℝ} (hθ : θ ∈ Θ) (y : ℝ) (k : ℕ)
    : ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) * ∫ x : ℝ, iteratedDeriv (2 * k) (fun t ↦
    v y t) x * gaussianSourceDensity σ θ x = (∫ x : ℝ, v y (θ + sqrt 2 * σ * x) * normHermite (2 *
    k) x * exp (-x ^ 2)) * normHermite (2 * k) 0 := by
  obtain ⟨hg, hvan, hL2⟩ := target_hyps hσ hreg hθ y; let c := sqrt 2 * σ; have hc : 0 < c :=
    mul_pos (sqrt_pos.mpr zero_lt_two) hσ; have hsc := Measure.integral_comp_mul_left (fun u ↦
    iteratedDeriv (2 * k) (fun w ↦ v y w) (θ + u) * gaussianSourceDensity σ θ (θ + u)) c; rw
    [abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at hsc; have hchg : (∫ t, iteratedDeriv (2 * k) (fun
    u ↦ v y u) t * gaussianSourceDensity σ θ t) = c * ((c ^ (2 * k) * sqrt Real.pi * c)⁻¹ * ∫ x, v y
    (θ + c * x) * physHermite (2 * k) x * exp (-x ^ 2)) := (by
      rw [← integral_add_left_eq_self _ θ, ← mul_inv_cancel_left₀ hc.ne' (∫ u, _), ← hsc,
        integral_congr_ae (ae_of_all _ fun x ↦ du_shift hσ (hreg.smooth y) θ (2 * k) x),
        integral_const_mul, integral_iteratedDeriv_mul_exp_eq_physHermite hg hvan hL2 (2 * k)]);
    have hdn : sqrt (sqrt Real.pi * (2 : ℝ) ^ (2 * k) * ((2 * k)! : ℝ)) = (2 : ℝ) ^ k * sqrt (((2 *
    k)! : ℝ) * sqrt Real.pi) := (by
      rw [show sqrt Real.pi * (2 : ℝ) ^ (2 * k) * ((2 * k)! : ℝ) = ((2 : ℝ) ^ k) ^ 2 * (((2 * k)! :
        ℝ) * sqrt Real.pi) from (by rw [← pow_mul, mul_comm k 2]; ring), sqrt_mul (by positivity),
        sqrt_sq (by positivity)]); rw [hchg, normHermite_even_zero k]; simp_rw [show ∀ x,
    normHermite (2 * k) x = physHermite (2 * k) x / sqrt (sqrt Real.pi * (2 : ℝ) ^ (2 * k) * ((2 *
    k)! : ℝ)) from fun _ ↦ rfl, hdn, div_eq_mul_inv, ← integral_mul_const, show c ^ (2 * k) = (2 :
    ℝ) ^ k * σ ^ (2 * k) from (by dsimp [c]; rw [mul_pow, pow_mul, Real.sq_sqrt zero_lt_two.le]),
    doubleFactorial_two_mul_eq k, mul_assoc, ← integral_const_mul]; refine integral_congr_ae
    (ae_of_all _ fun x ↦ ?_); dsimp [c]; field_simp [hσ.ne', Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero k), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)),
    TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero (2 * k), (sqrt_pos.mpr pi_pos).ne']; rw [Real.sq_sqrt
    (by positivity)]; ring
theorem integral_truncSignedKernel_mul_gaussian {θ : ℝ} (hθ : θ ∈ Θ) (y : ℝ) (N : ℕ) : ∫ x : ℝ,
    truncSignedKernel N σ v y x * gaussianSourceDensity σ θ x = ∑ k ∈ Finset.range (N + 1), (∫ x :
    ℝ, v y (θ + sqrt 2 * σ * x) * normHermite (2 * k) x * exp (-x ^ 2)) * normHermite (2 * k) 0 :=
    by change ∫ x, (∑ k ∈ Finset.range (N + 1), _) * _ = _; simp_rw [Finset.sum_mul]; rw
         [integral_finsetSum _ fun k _ ↦ (by
           simp_rw [mul_assoc]; exact (integrable_iteratedDeriv_mul_gaussianSourceDensity hσ hreg hθ
             y (2 * k)).const_mul _)]; refine Finset.sum_congr rfl fun k _ ↦ (by
           simp_rw [mul_assoc, integral_const_mul, ← mul_assoc]; exact
             integral_coeff_iteratedDeriv_mul_gaussianSourceDensity hσ hreg hθ y k)
private lemma target_tsum {θ : ℝ} (hθ : θ ∈ Θ) (y : ℝ) (hs : Summable fun m : ℕ ↦ (∫ x, v y (θ +
    sqrt 2 * σ * x) * normHermite (2 * m) x * exp (-x ^ 2)) * normHermite (2 * m) 0) : v y θ = ∑' m
    : ℕ, (∫ x, v y (θ + sqrt 2 * σ * x) * normHermite (2 * m) x * exp (-x ^ 2)) * normHermite (2 *
    m) 0 := by
  let H : ℕ → ℝ := fun n ↦ (∫ x, v y (θ + sqrt 2 * σ * x) * exp (-(x ^ 2 / 2)) *
    TauCeti.hermiteFunction n x) * TauCeti.hermiteFunction n 0; have hHe : ∀ m, H (2 * m) = _ := fun
    m ↦ (integral_normHermite_mul_exp_eq_hermiteFunction σ θ y (2 * m)).symm; have hHo : ∀ m, H (2 *
    m + 1) = 0 := fun m ↦ (by dsimp [H]; rw [Real.hermiteFunction_odd_zero, mul_zero]); have hev :
    Summable fun m ↦ H (2 * m) := (by simpa only [hHe] using hs); have hod : Summable fun m ↦ H (2 *
    m + 1) := (by simp_rw [hHo]; exact summable_zero); obtain ⟨hcd, _, hL2⟩ := target_hyps hσ hreg
    hθ y; have hab := Real.tsum_hermiteFunction_zero_eq_of_summable
    hcd.continuous.aestronglyMeasurable hL2 hcd.continuous.continuousAt (hev.even_add_odd hod); rw
    [← tsum_even_add_odd hev hod] at hab; simp_rw [hHo, tsum_zero, add_zero, hHe] at hab; simpa
    using hab.symm
section OptimalFubini
variable (hFubini : ∀ θ ∈ Θ, ∀ y : ℝ, Summable fun k : ℕ ↦ ∫ x : ℝ, (σ ^ (2 * k) / (((2 * k)‼ : ℕ) :
  ℝ)) * |iteratedDeriv (2 * k) (fun t ↦ v y t) x| * gaussianSourceDensity σ θ x)
include hFubini
theorem integral_optimalSignedKernel_mul_gaussian {θ : ℝ} (hθ : θ ∈ Θ) (y : ℝ) : ∫ x : ℝ,
    optimalSignedKernel σ v y x * gaussianSourceDensity σ θ x = v y θ := by
  let f : ℕ → ℝ → ℝ := fun k x ↦ ((-1 : ℝ) ^ k * σ ^ (2 * k) / (((2 * k)‼ : ℕ) : ℝ)) * iteratedDeriv
    (2 * k) (fun t ↦ v y t) x * gaussianSourceDensity σ θ x; have hfn : Summable fun k ↦ ∫ x, ‖f k
    x‖ := (hFubini θ hθ y).congr fun k ↦ (integral_congr_ae (ae_of_all _ fun x ↦ (by
      dsimp only [f]; rw [norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, abs_of_nonneg (pow_nonneg hσ.le _), abs_of_nonneg
        (Nat.cast_nonneg _), abs_of_nonneg (gaussianSourceDensity_nonneg σ θ x)]))).symm; have heqf
    : ∀ k, (∫ x, f k x) = (∫ x, v y (θ + sqrt 2 * σ * x) * normHermite (2 * k) x * exp (-x ^ 2)) *
    normHermite (2 * k) 0 := fun k ↦ (by
      dsimp only [f]; simp_rw [mul_assoc, integral_const_mul, ← mul_assoc]; exact
        integral_coeff_iteratedDeriv_mul_gaussianSourceDensity hσ hreg hθ y k); change ∫ x, (∑' k,
    _) * _ = _; simp_rw [← tsum_mul_right]; rw [← integral_tsum_of_summable_integral_norm (fun k ↦
    (by simp only [f, mul_assoc]; exact (integrable_iteratedDeriv_mul_gaussianSourceDensity hσ hreg
          hθ y (2 * k)).const_mul _)) hfn, tsum_congr heqf, ← target_tsum hσ hreg hθ y
    (Summable.of_norm_bounded hfn fun k ↦ heqf k ▸ norm_integral_le_integral_norm (f k))]
theorem signedDeficiencyAt_optimalSignedKernel {θ : ℝ} (hθ : θ ∈ Θ) : signedDeficiencyAt σ
    (optimalSignedKernel σ v) v θ = 0 := by
  rw [sDefAt_eq]; simp_rw [integral_optimalSignedKernel_mul_gaussian hσ hreg hFubini hθ, sub_self,
    abs_zero, integral_zero, mul_zero]
/-- Zero signed deficiency of `optimalSignedKernel`. -/
theorem prop_optimal_signed_kernel : signedDeficiency Θ σ (optimalSignedKernel σ v) v = 0 := by
  change sSup _ = 0; refine le_antisymm (sSup_le ?_ le_rfl) (sSup_nonneg ?_) <;> rintro _ ⟨θ, hθ,
    rfl⟩ <;> dsimp only <;> rw [signedDeficiencyAt_optimalSignedKernel hσ hreg hFubini hθ]
end OptimalFubini
/-- Extended-real Hermite tail bound. -/
theorem signedDeficiencyENN_trunc_le {θ : ℝ} (hθ : θ ∈ Θ) (N : ℕ) : signedDeficiencyENN σ
    (truncSignedKernel N σ v) v θ ≤ (1 / 2 : ℝ≥0∞) * ∫⁻ y : ℝ, ∑' k : ℕ, ofReal |∫ x : ℝ, v y (θ +
    sqrt 2 * σ * x) * normHermite (2 * (N + 1 + k)) x * exp (-x ^ 2)| := by
  rw [sDefENN_eq]; gcongr with y; let a : ℕ → ℝ := fun m ↦ ∫ x, v y (θ + sqrt 2 * σ * x) *
    normHermite (2 * m) x * exp (-x ^ 2); let c : ℕ → ℝ := fun m ↦ a m * normHermite (2 * m) 0;
    by_cases htop : (∑' k : ℕ, ofReal |a (N + 1 + k)|) = ⊤
  · exact le_top.trans_eq htop.symm
  · have hts : Summable fun k ↦ |a (N + 1 + k)| := (by
        simpa only [toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal htop); have hcb : ∀
      m, ‖c m‖ ≤ |a m| := fun m ↦ (by
        rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by
            simpa using abs_normHermite_mul_exp_le_one (2 * m) 0)); have hcs : Summable c :=
      Summable.of_norm_bounded ((summable_nat_add_iff (f := fun m ↦ |a m|) (N + 1)).mp (by
        simpa only [add_comm _ (N + 1)] using hts)) hcb; have htcs := Summable.of_norm_bounded hts
      fun _ ↦ hcb _; have hsp := hcs.sum_add_tsum_nat_add (N + 1); simp only [add_comm _ (N + 1)]
      at hsp; rw [← ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hts]; refine ofReal_le_ofReal ?_;
      rw [integral_truncSignedKernel_mul_gaussian hσ hreg hθ y N, target_tsum hσ hreg hθ y hcs, ←
      hsp]; change |∑ i ∈ _, c i - _| ≤ _; rw [sub_add_cancel_left, abs_neg]; exact
      (norm_tsum_le_tsum_norm htcs.norm).trans (htcs.norm.tsum_le_tsum (fun _ ↦ hcb _) hts)
end TargetDeconvolution
theorem signedDeficiencyAt_eq_of_signedDeficiencyENN {σ : ℝ} {S v : ℝ → ℝ → ℝ} {θ : ℝ} (hint :
    Integrable (fun y : ℝ ↦ |(∫ x : ℝ, S y x * gaussianSourceDensity σ θ x) - v y θ|)) :
    signedDeficiencyAt σ S v θ = (signedDeficiencyENN σ S v θ).toReal := by
  rw [sDefAt_eq, sDefENN_eq, toReal_mul, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun
    _ ↦ abs_nonneg _), toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), show (1 / 2 :
    ℝ≥0∞).toReal = 1 / 2 from (by norm_num)]
theorem signedDeficiencyAt_le_of_signedDeficiencyENN_le {σ : ℝ} {S v : ℝ → ℝ → ℝ} {θ B : ℝ} (hmeas :
    AEStronglyMeasurable (fun y : ℝ ↦ (∫ x : ℝ, S y x * gaussianSourceDensity σ θ x) - v y θ)) (hB :
    0 ≤ B) (hle : signedDeficiencyENN σ S v θ ≤ ofReal B) : signedDeficiencyAt σ S v θ ≤ B := by
  have hm := (sDefENN_eq σ S v θ ▸ hle).trans_lt ofReal_lt_top; rw [ENNReal.mul_lt_top_iff] at hm;
    rw [signedDeficiencyAt_eq_of_signedDeficiencyENN ⟨hmeas.norm, (by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, abs_abs] using (hm.elim And.right fun
        h0 ↦ h0.elim (by simp) fun h ↦ h ▸ ENNReal.zero_lt_top))⟩]; exact (toReal_mono ofReal_ne_top
    hle).trans_eq (toReal_ofReal hB)
section TargetTruncReal
variable {Θ : Set ℝ} {σ : ℝ} {v : ℝ → ℝ → ℝ} (hσ : 0 < σ) (hreg : TargetRegularityAssumptions Θ σ v)
  (hv : Measurable (uncurry v))
include hσ hreg hv
theorem signedDeficiencyAt_trunc_le {θ : ℝ} (hθ : θ ∈ Θ) (N : ℕ) (hsum : ∀ᵐ y, Summable fun k : ℕ ↦
    |∫ x : ℝ, v y (θ + sqrt 2 * σ * x) * normHermite (2 * (N + 1 + k)) x * exp (-x ^ 2)|) (hint :
    Integrable (fun y : ℝ ↦ ∑' k : ℕ, |∫ x : ℝ, v y (θ + sqrt 2 * σ * x) * normHermite (2 * (N + 1 +
    k)) x * exp (-x ^ 2)|)) : signedDeficiencyAt σ (truncSignedKernel N σ v) v θ ≤ (1 / 2 : ℝ) * ∫ y
    : ℝ, ∑' k : ℕ, |∫ x : ℝ, v y (θ + sqrt 2 * σ * x) * normHermite (2 * (N + 1 + k)) x * exp (-x ^
    2)| := by
  refine signedDeficiencyAt_le_of_signedDeficiencyENN_le ((((measurable_uncurry_truncSignedKernel N
    σ hv hreg.smooth).mul ((measurable_gaussianPDFReal _ _).comp
    measurable_snd)).stronglyMeasurable.integral_prod_right).sub (hv.comp (measurable_id.prodMk
    measurable_const)).stronglyMeasurable).aestronglyMeasurable (mul_nonneg (by norm_num)
    (integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)) ((signedDeficiencyENN_trunc_le hσ
    hreg hθ N).trans_eq ?_); rw [lintegral_congr_ae (hsum.mono fun _ hy ↦ (ofReal_tsum_of_nonneg
    (fun _ ↦ abs_nonneg _) hy).symm), ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _
    ↦ tsum_nonneg fun _ ↦ abs_nonneg _), show (1 / 2 : ℝ≥0∞) = ofReal (1 / 2 : ℝ) from (by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ofReal_one, ENNReal.ofReal_ofNat]), ← ofReal_mul
    (by norm_num)]
/-- Uniform real Hermite tail bound. -/
theorem lemma_tv_deficiency_decompose (N : ℕ) (hsum : ∀ θ ∈ Θ, ∀ᵐ y, Summable fun k : ℕ ↦ |∫ x : ℝ,
    v y (θ + sqrt 2 * σ * x) * normHermite (2 * (N + 1 + k)) x * exp (-x ^ 2)|) (hint : ∀ θ ∈ Θ,
    Integrable (fun y : ℝ ↦ ∑' k : ℕ, |∫ x : ℝ, v y (θ + sqrt 2 * σ * x) * normHermite (2 * (N + 1 +
    k)) x * exp (-x ^ 2)|)) (hbdd : BddAbove ((fun θ ↦ ∫ y : ℝ, ∑' k : ℕ, |∫ x : ℝ, v y (θ + sqrt 2
    * σ * x) * normHermite (2 * (N + 1 + k)) x * exp (-x ^ 2)|) '' Θ)) : signedDeficiency Θ σ
    (truncSignedKernel N σ v) v ≤ (1 / 2 : ℝ) * sSup ((fun θ ↦ ∫ y : ℝ, ∑' k : ℕ, |∫ x : ℝ, v y (θ +
    sqrt 2 * σ * x) * normHermite (2 * (N + 1 + k)) x * exp (-x ^ 2)|) '' Θ) := by
  change sSup _ ≤ _; refine sSup_le (fun _ ⟨θ, hθ, hr⟩ ↦ hr ▸ (signedDeficiencyAt_trunc_le hσ hreg
    hv hθ N (hsum θ hθ) (hint θ hθ)).trans (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨θ, hθ, rfl⟩)
    (by norm_num))) (mul_nonneg (by norm_num) (sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ integral_nonneg
    fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _))
end TargetTruncReal
private lemma meas_jPos {S : ℝ → ℝ → ℝ} (hS : Measurable (uncurry S)) : Measurable (jordanPosMass S)
    := ((hS.comp measurable_swap).max
    measurable_const).stronglyMeasurable.integral_prod_right.measurable
private lemma meas_td {S : ℝ → ℝ → ℝ} (hS : Measurable (uncurry S)) : Measurable (uncurry fun x y :
    ℝ ↦ truncMarkovDensity S y x) := by
  change Measurable (fun p : ℝ × ℝ ↦ truncMarkovDensity S p.2 p.1); simp_rw [tDens_eq]; exact
    Measurable.ite (measurableSet_lt measurable_const ((meas_jPos hS).comp measurable_fst))
    (((hS.comp measurable_swap).max measurable_const).div ((meas_jPos hS).comp measurable_fst))
    ((measurable_gaussianPDFReal 0 1).comp measurable_snd)
theorem markovDeficiencyAt_safeNormalizedPosKernel_le {σ : ℝ} {S v : ℝ → ℝ → ℝ} {Q : ℝ → Measure ℝ}
    (hσ : 0 < σ) (hS : Measurable (uncurry S)) (hS_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ S y x)) {θ
    : ℝ} (hv_meas : Measurable (fun y : ℝ ↦ v y θ)) (hv_nn : ∀ y : ℝ, 0 ≤ v y θ) (hv_int :
    Integrable (fun y : ℝ ↦ v y θ)) (hv_one : (∫ y : ℝ, v y θ) = 1) (hQ : Q θ = volume.withDensity
    fun y : ℝ ↦ ofReal (v y θ)) (hmass_int : Integrable (fun x : ℝ ↦ (|jordanPosMass S x - 1| +
    jordanNegMass S x) * gaussianSourceDensity σ θ x)) : markovDeficiencyAt σ
    (safeNormalizedPosKernel S) Q θ ≤ signedDeficiencyAt σ S v θ + (1 / 2 : ℝ) * ∫ x : ℝ,
    (|jordanPosMass S x - 1| + jordanNegMass S x) * gaussianSourceDensity σ θ x := by
  let u := gaussianSourceDensity σ θ; let ρ := gaussianSourceMeasure σ θ; let td :=
    truncMarkovDensity S; let sn := safeNormalizedPosKernel S
  have hpr : ∀ x, sn x = volume.withDensity (fun y ↦ ofReal (td y x)) ∧ (∀ y, 0 ≤ td y x) ∧
    Integrable (fun y ↦ td y x) ∧ (∫ y, td y x) = 1 ∧ (∫ y, |td y x - S y x|) ≤ |jordanPosMass S x -
    1| + jordanNegMass S x := fun x ↦ by
    let pos := fun y ↦ max (S y x) 0; let neg := fun y ↦ max (-S y x) 0; let p := jordanPosMass S x;
      have hip : Integrable pos := (hS_int x).sup (integrable_zero _ _ _); have hin : Integrable neg
      := (hS_int x).neg.sup (integrable_zero _ _ _); have hp0 : 0 ≤ p := integral_nonneg fun _ ↦
      le_max_right _ 0; have hsp : ∀ y, S y x = pos y - neg y := fun y ↦ (by
        rcases le_total (S y x) 0 with hy | hy <;> simp [pos, neg, hy]); rcases lt_or_eq_of_le hp0
      with hpp | hpz
    · have hte : (fun y ↦ td y x) = fun y ↦ pos y / p := funext fun y ↦ (by
          dsimp [td]; rw [tDens_eq, ite_eq_left hpp]); refine ⟨safeNormalizedPosKernel_apply_of_pos
        hS hpp hip, fun y ↦ congrFun hte y ▸ div_nonneg (le_max_right _ 0) hpp.le, hte ▸
        hip.div_const _, (by rw [hte, integral_div, ← jPos_eq, show jordanPosMass S x = p from rfl,
                               div_self hpp.ne']), (integral_mono ((hte ▸ hip.div_const _).sub
        (hS_int x)).abs ((hip.const_mul |p⁻¹ - 1|).add hin) fun y ↦ ?_).trans_eq ?_⟩
      · dsimp only [Pi.sub_apply, Pi.add_apply]; rw [congrFun hte y, show pos y / p - S y x = (p⁻¹ -
          1) * pos y + neg y from (by rw [hsp y]; ring)]; exact (abs_add_le _ _).trans_eq (by
            rw [abs_mul, abs_of_nonneg (le_max_right (S y x) 0), abs_of_nonneg (le_max_right (-S y
              x) 0)])
      · dsimp only [Pi.add_apply]; rw [integral_add (hip.const_mul _) hin, integral_const_mul, ←
          jPos_eq, ← jNeg_eq, show jordanPosMass S x = p from rfl]; congr 1; nth_rw 2 [← abs_of_pos
          hpp]; rw [← abs_mul, sub_mul, inv_mul_cancel₀ hpp.ne', one_mul, abs_sub_comm]
    · have hp0' : jordanPosMass S x = 0 := hpz.symm; have hte : (fun y ↦ td y x) = gaussianPDFReal 0
        1 := funext fun y ↦ (by dsimp [td]; rw [tDens_eq, ite_eq_right (by simp [hp0'])]); have hZ0
        : (∫⁻ y, ofReal (S y x)) = 0 := (by
          rw [lintegral_congr fun y ↦ show ofReal (S y x) = ofReal (pos y) from (by
              rcases le_total (S y x) 0 with hy | hy <;> simp [pos, hy]), ←
            ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun _ ↦ le_max_right _ _), ←
            jPos_eq, hp0', ofReal_zero]); have hit := hte ▸ integrable_gaussianPDFReal 0 1; have h1
        : (∫ y, td y x) = 1 := hte ▸ integral_gaussianPDFReal_eq_one 0 one_ne_zero; refine ⟨(by
          rw [show sn = normalizedPosKernel S hS from dite_eq_left hS, show normalizedPosKernel S hS
            x = gaussianReal 0 1 from ite_eq_left (Or.inl hZ0), gaussianReal_of_var_ne_zero 0
            one_ne_zero, gaussianPDF_def]; congr 1; ext y; exact congrArg (fun f : ℝ → ℝ ↦ ofReal (f
            y)) hte.symm), fun y ↦ congrFun hte y ▸ gaussianPDFReal_nonneg 0 1 y, hit, h1,
        (integral_mono_ae (hit.sub (hS_int x)).abs (hit.add hin) (((integral_eq_zero_iff_of_nonneg
        (fun _ ↦ le_max_right _ 0) hip).mp hp0').mono fun y hy ↦ (by
          dsimp only [Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at hy ⊢; rw [hsp y, show pos y = 0
            from hy, zero_sub, sub_neg_eq_add, abs_of_nonneg (add_nonneg (congrFun hte y ▸
            gaussianPDFReal_nonneg 0 1 y) (le_max_right _ 0))]))).trans_eq ?_⟩; dsimp only
        [Pi.add_apply]; rw [integral_add hit hin, h1, ← jNeg_eq, hp0']; norm_num
  have hum : Measurable u := measurable_gaussianPDFReal _ _; have hun : ∀ x, 0 ≤ u x :=
    gaussianSourceDensity_nonneg σ θ; have hprod : ∀ {g : ℝ → ℝ → ℝ} {w : ℝ → ℝ}, Measurable
    (uncurry g) → (∀ x, Integrable (fun y ↦ g y x)) → Integrable (fun x ↦ w x * u x) → (∀ x, (∫ y,
    |g y x|) ≤ w x) → Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2 * u p.2) (volume.prod volume) := fun {g
    w} hm hgi hwi hbd ↦ (by
      have hmu : Measurable (fun p : ℝ × ℝ ↦ g p.1 p.2 * u p.2) := hm.mul (hum.comp measurable_snd);
        exact (integrable_prod_iff' hmu.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ (hgi
        x).mul_const (u x), hwi.mono'
        hmu.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (ae_of_all _ fun x ↦ (by
          rw [norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; simp_rw [norm_eq_abs,
            abs_mul, abs_of_nonneg (hun x), integral_mul_const]; exact mul_le_mul_of_nonneg_right
            (hbd x) (hun x)))⟩); have htdu : Measurable (uncurry td) := (meas_td hS).comp
    measurable_swap; have htpi := hprod (w := fun _ ↦ 1) htdu (fun x ↦ (hpr x).2.2.1)
    ((integrable_gaussianPDFReal _ _ : Integrable u volume).congr (ae_of_all _ fun _ ↦ (one_mul
    _).symm)) fun x ↦ (by simp_rw [abs_of_nonneg ((hpr x).2.1 _), (hpr x).2.2.2.1]; exact le_rfl);
    have hdpi := hprod (g := fun y x ↦ td y x - S y x) (htdu.sub hS) (fun x ↦ (hpr x).2.2.1.sub
    (hS_int x)) hmass_int fun x ↦ (hpr x).2.2.2.2; let m : ℝ → ℝ := fun y ↦ ∫ x, td y x * u x; have
    hmi := htpi.integral_prod_left; have hm1 : ∫ y, m y = 1 := (by
      rw [integral_integral_swap htpi]; simp_rw [integral_mul_const, fun x ↦ (hpr x).2.2.2.1,
        one_mul]; exact integral_gaussianPDFReal_eq_one θ (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne'
    ); have hbind : ρ.bind sn = volume.withDensity (fun y ↦ ofReal (m y)) := (by
      rw [show (⇑sn : ℝ → Measure ℝ) = fun x ↦ volume.withDensity (fun y ↦ ofReal (td y x)) from
        funext fun x ↦ (hpr x).1, Measure.bind_withDensity ρ volume (meas_td hS).ennreal_ofReal];
        refine withDensity_congr_ae (htpi.prod_right_ae.mono fun y hiy ↦ ?_); have hmy : Measurable
        fun x ↦ td y x := (meas_td hS).comp (measurable_id.prodMk measurable_const); dsimp only [ρ,
        m]; rw [gaussianSourceMeasure_eq_withDensity hσ θ, lintegral_withDensity_eq_lintegral_mul
        volume hum.ennreal_ofReal hmy.ennreal_ofReal, ofReal_integral_eq_lintegral_ofReal (hiy :
        Integrable (fun x ↦ td y x * u x) volume) (ae_of_all _ fun x ↦ mul_nonneg ((hpr x).2.1 y)
        (hun x))]; exact lintegral_congr fun x ↦ (by
          dsimp only [Pi.mul_apply]; rw [← ofReal_mul (hun x), mul_comm (u x)])); have hdl1 :=
    (integral_mono hdpi.integral_prod_left.abs (by
      simpa only [norm_eq_abs] using hdpi.integral_norm_prod_left) fun y ↦ (by
      simpa only [norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ (td y x - S y x) * u x)
    )).trans (integral_integral_swap (f := fun y x ↦ |(td y x - S y x) * u x|) hdpi.abs ▸
    integral_mono hdpi.abs.integral_prod_right hmass_int fun x ↦ (by
      change (∫ y, |(td y x - S y x) * u x|) ≤ _; simp_rw [abs_mul, abs_of_nonneg (hun x),
        integral_mul_const]; exact mul_le_mul_of_nonneg_right (hpr x).2.2.2.2 (hun x))); have haes :
    ∀ᵐ y, m y - v y θ = (∫ x, (td y x - S y x) * u x) + ((∫ x, S y x * u x) - v y θ) := (by
      filter_upwards [htpi.prod_right_ae, hdpi.prod_right_ae] with y hty hdy; have hs : (∫ x, (td y
        x - S y x) * u x) = m y - ∫ x, S y x * u x := (by
          simp_rw [sub_mul]; exact integral_sub hty ((hty.sub hdy).congr (ae_of_all _ fun x ↦ (by
              dsimp only [Pi.sub_apply]; ring)))); linarith); have hSiy : Integrable (fun y ↦ |(∫ x,
    S y x * u x) - v y θ|) := (((hmi.sub hv_int).sub hdpi.integral_prod_left).congr (haes.mono fun _
    hy ↦ (by dsimp only [Pi.sub_apply]; linarith))).abs; have htri : (∫ y, |m y - v y θ|) ≤ (∫ y, |∫
    x, (td y x - S y x) * u x|) + ∫ y, |(∫ x, S y x * u x) - v y θ| := (integral_mono_ae (hmi.sub
    hv_int).abs (hdpi.integral_prod_left.abs.add hSiy) (haes.mono fun y hy ↦ (by
      dsimp only [Pi.sub_apply, Pi.add_apply]; rw [hy]; exact abs_add_le _ _))).trans_eq
    (integral_add hdpi.integral_prod_left.abs hSiy); change probTvDist (ρ.bind sn) (Q θ) ≤ _; rw
    [hbind, hQ, probTvDist_withDensity_eq_half_integral_abs_sub volume (htdu.mul (hum.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right.measurable hv_meas (fun y ↦
    integral_nonneg fun x ↦ mul_nonneg ((hpr x).2.1 y) (hun x)) hv_nn hmi hv_int hm1 hv_one,
    sDefAt_eq]; linarith [hdl1]
/-- Jordan-normalization Markov TV deficiency decomposition. -/
theorem markov_deficiency_le {Θ : Set ℝ} {σ : ℝ} {v : ℝ → ℝ → ℝ} {Q : ℝ → Measure ℝ} (hσ : 0 < σ)
    (hv : Measurable (uncurry v)) (hsmooth : ∀ y : ℝ, ContDiff ℝ ⊤ (fun x ↦ v y x)) (N : ℕ) (hQ : ∀
    θ ∈ Θ, Q θ = volume.withDensity fun y : ℝ ↦ ofReal (v y θ)) (hv_nn : ∀ θ ∈ Θ, ∀ y : ℝ, 0 ≤ v y
    θ) (hv_int : ∀ θ ∈ Θ, Integrable (fun y : ℝ ↦ v y θ)) (hv_one : ∀ θ ∈ Θ, (∫ y : ℝ, v y θ) = 1)
    (hS_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ truncSignedKernel N σ v y x)) (hmass_int : ∀ θ ∈ Θ,
    Integrable (fun x : ℝ ↦ (|jordanPosMass (truncSignedKernel N σ v) x - 1| + jordanNegMass
    (truncSignedKernel N σ v) x) * gaussianSourceDensity σ θ x)) (hbdd_S : BddAbove ((fun θ ↦
    signedDeficiencyAt σ (truncSignedKernel N σ v) v θ) '' Θ)) (hbdd_mass : BddAbove ((fun θ ↦ ∫ x :
    ℝ, (|jordanPosMass (truncSignedKernel N σ v) x - 1| + jordanNegMass (truncSignedKernel N σ v) x)
    * gaussianSourceDensity σ θ x) '' Θ)) : markovDeficiency Θ σ (truncMarkovKernel N σ v) Q ≤
    signedDeficiency Θ σ (truncSignedKernel N σ v) v + (1 / 2 : ℝ) * sSup ((fun θ ↦ ∫ x : ℝ,
    (|jordanPosMass (truncSignedKernel N σ v) x - 1| + jordanNegMass (truncSignedKernel N σ v) x) *
    gaussianSourceDensity σ θ x) '' Θ) := by
  let S := truncSignedKernel N σ v; change sSup _ ≤ sSup _ + _; refine sSup_le (fun _ ⟨θ, hθ, hr⟩ ↦
    hr ▸ ?_) (add_nonneg (sSup_nonneg fun _ ⟨θ, _, hr⟩ ↦ hr ▸ (by
      dsimp only; rw [sDefAt_eq]; exact mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg
        _))) (mul_nonneg (by norm_num) (sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ integral_nonneg fun x ↦
    mul_nonneg (add_nonneg (abs_nonneg _) (integral_nonneg fun _ ↦ le_max_right _ _))
    (gaussianSourceDensity_nonneg σ _ x)))); have hpt : markovDeficiencyAt σ (truncMarkovKernel N σ
    v) Q θ ≤ signedDeficiencyAt σ S v θ + (1 / 2 : ℝ) * ∫ x, (|jordanPosMass S x - 1| +
    jordanNegMass S x) * gaussianSourceDensity σ θ x :=
    markovDeficiencyAt_safeNormalizedPosKernel_le hσ (measurable_uncurry_truncSignedKernel N σ hv
    hsmooth) hS_int (hv.comp (measurable_id.prodMk measurable_const)) (hv_nn θ hθ) (hv_int θ hθ)
    (hv_one θ hθ) (hQ θ hθ) (hmass_int θ hθ); linarith [hpt, le_csSup hbdd_S ⟨θ, hθ, rfl⟩, le_csSup
    hbdd_mass ⟨θ, hθ, rfl⟩]
theorem jordanPosMass_le_of_envelope {d S : ℝ → ℝ → ℝ} (hS_meas : Measurable (uncurry S)) (hd_int :
    ∀ x : ℝ, Integrable (fun y : ℝ ↦ d y x)) (hd_one : ∀ x : ℝ, (∫ y : ℝ, d y x) = 1) {M : ℝ} (henv
    : ∀ x y : ℝ, max (S y x) 0 ≤ M * d y x) (x : ℝ) : Integrable (fun y : ℝ ↦ max (S y x) 0) ∧ 0 ≤
    jordanPosMass S x ∧ jordanPosMass S x ≤ M := by
  have hint := ((hd_int x).const_mul M).mono' ((hS_meas.comp (measurable_id.prodMk
    measurable_const)).max measurable_const).aestronglyMeasurable (ae_of_all _ fun y ↦ (by
      rw [norm_of_nonneg (le_max_right _ _)]; exact henv x y)); exact ⟨hint, integral_nonneg fun _ ↦
    le_max_right _ 0, (jPos_eq S x ▸ integral_mono hint ((hd_int x).const_mul M) (henv x)).trans_eq
    (by rw [integral_const_mul, hd_one x, mul_one])⟩
section RejectionSampling
variable (D : Kernel ℝ ℝ) [IsMarkovKernel D] {d S : ℝ → ℝ → ℝ} (hd_meas : Measurable (uncurry d))
  (hS_meas : Measurable (uncurry S)) (hd_eq : ∀ x : ℝ, D x = volume.withDensity fun y : ℝ ↦ ofReal
  (d y x)) (hd_nn : ∀ x y : ℝ, 0 ≤ d y x) (hd_int : ∀ x : ℝ, Integrable (fun y : ℝ ↦ d y x)) (hd_one
  : ∀ x : ℝ, (∫ y : ℝ, d y x) = 1)
include hd_meas hS_meas hd_eq hd_nn hd_int hd_one
/-- Exact convex mixture law of the `T`-step rejection-sampling Markov kernel. -/
theorem rejKernel_apply_eq_mixture {M : ℝ} (hM : 0 < M) (henv : ∀ x y : ℝ, max (S y x) 0 ≤ M * d y
    x) (y₀ : ℝ) (T : ℕ) (x : ℝ) : rejKernel D d S M y₀ T x = ofReal (1 - (1 - jordanPosMass S x / M)
    ^ T) • safeNormalizedPosKernel S x + ofReal ((1 - jordanPosMass S x / M) ^ T) • Measure.dirac y₀
    := by
  classical
  have ha_iff : ∀ y u, (x, (y, u)) ∈ rejAcceptSet d S M ↔ 0 ≤ u ∧ u ≤ 1 ∧ 0 < d y x ∧ M * d y x * u
    ≤ max (S y x) 0 := fun _ _ ↦ Iff.rfl; let U := uniformMeasure 0 1; let trial := D ×ₖ
    Kernel.const ℝ U; have : ∀ x', IsProbabilityMeasure (trial x') := fun x' ↦
    IsMarkovKernel.isProbabilityMeasure x'; let μ := trial x; have hμ : μ = (D x).prod U := (by
      simp [μ, trial, Kernel.prod_apply]); let E := rejAcceptSet d S M; have hE :=
    measurableSet_rejAcceptSet hd_meas hS_meas M; let E0 := {p : ℝ × ℝ | (x, p) ∈ E}; have hE0 :
    MeasurableSet E0 := hE.preimage (measurable_const.prodMk measurable_id); have hmS : Measurable
    fun y ↦ max (S y x) 0 := (hS_meas.comp (measurable_id.prodMk measurable_const)).max
    measurable_const; have hmd : Measurable fun y ↦ d y x := hd_meas.comp (measurable_id.prodMk
    measurable_const); obtain ⟨hip, hp0, hpM⟩ := jordanPosMass_le_of_envelope hS_meas hd_int hd_one
    henv x; let q := 1 - jordanPosMass S x / M; have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one
    hM).mpr hpM); have hq1 : q ≤ 1 := sub_le_self 1 (div_nonneg hp0 hM.le)
  have htr : ∀ s : Set ℝ, MeasurableSet s → μ (E0 ∩ Prod.fst ⁻¹' s) = (ofReal M)⁻¹ * ∫⁻ y in s,
    ofReal (max (S y x) 0) := fun s hs ↦ by
    have hu : ∀ y, U {u | (x, (y, u)) ∈ E} = ofReal (max (S y x) 0 / (M * d y x)) := fun y ↦
      (eq_or_lt_of_le (hd_nn x y)).elim
        (fun hd0 ↦ by simp [show {u | (x, (y, u)) ∈ E} = ∅ by ext u; simp [E, ha_iff, ← hd0], ←
          hd0])
        fun hdy ↦ by
          have ha1 : max (S y x) 0 / (M * d y x) ≤ 1 := (div_le_one (mul_pos hM hdy)).mpr (henv x
            y); rw [uniformMeasure_apply, sub_zero, ofReal_one, inv_one, one_mul, show {u | (x, (y,
            u)) ∈ E} ∩ Ioc 0 1 = Ioc 0 (max (S y x) 0 / (M * d y x)) from Set.ext fun u ↦ (by
              simp only [E, mem_inter_iff, mem_ofPred_eq, ha_iff, hdy, true_and, mem_Ioc, ←
                le_div_iff₀ (mul_pos hM hdy), mul_comm (M * d y x) u]; exact ⟨fun ⟨⟨_, _, hle⟩, h0,
                _⟩ ↦ ⟨h0, hle⟩, fun ⟨h0, ha⟩ ↦ ⟨⟨h0.le, ha.trans ha1, ha⟩, h0, ha.trans ha1⟩⟩),
            Real.volume_Ioc, sub_zero]
    have hsec : ∀ y, U (Prod.mk y ⁻¹' (E0 ∩ Prod.fst ⁻¹' s)) = s.indicator (fun y ↦ U {u | (x, (y,
      u)) ∈ E}) y := fun y ↦ (by
      by_cases hy : y ∈ s <;> simp [show Prod.mk y ⁻¹' (E0 ∩ Prod.fst ⁻¹' s) =
        if y ∈ s then {u | (x, (y, u)) ∈ E} else ∅ by ext u; simp [E0, hy], hy]); rw [hμ,
        Measure.prod_apply (hE0.inter (hs.preimage measurable_fst)), lintegral_congr hsec,
        lintegral_indicator hs, hd_eq x, setLIntegral_withDensity_eq_setLIntegral_mul volume
        hmd.ennreal_ofReal (by simp_rw [hu]; exact (hmS.div (hmd.const_mul M)).ennreal_ofReal) hs];
        refine (setLIntegral_congr_fun hs fun y _ ↦ ?_).trans (lintegral_const_mul _
        hmS.ennreal_ofReal); dsimp only [Pi.mul_apply]; rw [hu y, ← ofReal_mul (hd_nn x y), ←
        ofReal_inv_of_pos hM, ← ofReal_mul (inv_nonneg.mpr hM.le)]; congr 1; rcases eq_or_lt_of_le
        (hd_nn x y) with hd0 | hdy
    · simp [← hd0, le_antisymm ((henv x y).trans (by rw [← hd0, mul_zero])) (le_max_right _ _)]
    · field_simp [hM.ne', hdy.ne']
  have huniv : ∫⁻ y, ofReal (max (S y x) 0) = ofReal (jordanPosMass S x) := (by
      rw [← ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ fun _ ↦ le_max_right _ _), ←
        jPos_eq]); have hrej : μ E0ᶜ = ofReal q := (by
      have hu' := htr univ MeasurableSet.univ; rw [preimage_univ, inter_univ] at hu'; rw
        [prob_compl_eq_one_sub hE0, hu', Measure.restrict_univ, huniv, ← ofReal_inv_of_pos hM, ←
        ofReal_mul (inv_nonneg.mpr hM.le), ← div_eq_inv_mul, ofReal_sub _ (div_nonneg hp0 hM.le),
        ofReal_one]); ext B hB
  have hacc : μ (E0 ∩ Prod.fst ⁻¹' B) = ofReal (1 - q) * safeNormalizedPosKernel S x B := by
    rw [htr B hB, show 1 - q = jordanPosMass S x / M from (by dsimp [q]; ring)]; rcases
      lt_or_eq_of_le hp0 with hp_pos | hp_zero
    · rw [safeNormalizedPosKernel_apply_of_pos hS_meas hp_pos hip, withDensity_apply _ hB,
        setLIntegral_congr_fun hB fun y _ ↦ show ofReal (truncMarkovDensity S y x) = (ofReal
        (jordanPosMass S x))⁻¹ * ofReal (max (S y x) 0) from (by
          rw [tDens_eq, ite_eq_left hp_pos, div_eq_inv_mul, ofReal_mul (inv_nonneg.mpr hp_pos.le),
            ofReal_inv_of_pos hp_pos]), lintegral_const_mul _ hmS.ennreal_ofReal, div_eq_mul_inv,
        ofReal_mul hp0, ofReal_inv_of_pos hM, mul_comm (ofReal _), mul_assoc, ← mul_assoc _ _⁻¹,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp_pos).ne' ofReal_ne_top, one_mul]
    · have hle0 := ((setLIntegral_le_lintegral B _).trans_eq huniv).trans_eq (by
          rw [← hp_zero, ofReal_zero]); rw [← hp_zero, zero_div, ofReal_zero, zero_mul,
        le_zero_iff.mp hle0, mul_zero]
  have hmR := measurable_rejOutcome hE y₀; rw [show rejKernel D d S M y₀ T x = ((Kernel.id ×ₖ
    iidKernel trial T).map (rejOutcome E y₀ T)) x from congrFun (congrArg DFunLike.coe (dite_eq_left
    ⟨hd_meas, hS_meas⟩)) x, Kernel.map_apply _ (hmR T) x, Measure.map_apply (hmR T) hB,
    Kernel.prod_apply, Kernel.id_apply, iidKernel_apply trial x T, Measure.dirac_prod,
    Measure.map_apply measurable_prodMk_left (hmR T hB)]; simp only [_root_.add_apply,
    _root_.smul_apply, smul_eq_mul]; change (Measure.pi fun _ : Fin T ↦ μ) {ω | rejOutcome E y₀ T
    (x, ω) ∈ B} = _; induction T with
  | zero => by_cases hy : y₀ ∈ B <;> simp [Measure.dirac_apply' _ hB, hy]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ × ℝ) 0; let A : Set ((ℝ × ℝ) ×
      (Fin k → ℝ × ℝ)) := {z | rejOutcome E y₀ (k + 1) (x, e.symm z) ∈ B}; have hA : MeasurableSet A
      := ((hmR (k + 1)).comp (measurable_const.prodMk e.symm.measurable)) hB; have hind : ∀ p₀,
      (Measure.pi fun _ : Fin k ↦ μ) (Prod.mk p₀ ⁻¹' A) = (E0 ∩ Prod.fst ⁻¹' B).indicator (fun _ ↦
      (1 : ℝ≥0∞)) p₀ + E0ᶜ.indicator (fun _ ↦ (Measure.pi fun _ : Fin k ↦ μ) {ω' | rejOutcome E y₀ k
      (x, ω') ∈ B}) p₀ := fun p₀ ↦ (by
        rw [show Prod.mk p₀ ⁻¹' A = if (x, p₀) ∈ E then (if p₀.1 ∈ B then univ else ∅) else {ω' |
          rejOutcome E y₀ k (x, ω') ∈ B} from Set.ext fun ω' ↦ (by
            change @ite _ ((x, (e.symm _) 0) ∈ E) (Classical.propDecidable _) ((e.symm _) 0).1
              (rejOutcome E y₀ k (x, fun t ↦ (e.symm _) t.succ)) ∈ B ↔ _; by_cases hp : (x, p₀) ∈ E
              <;> by_cases h1 : p₀.1 ∈ B <;> simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, hp,
              h1])]; by_cases hp : (x, p₀) ∈ E <;> by_cases h1 : p₀.1 ∈ B <;> simp [E0, hp, h1]); rw
      [show {ω : Fin (k + 1) → ℝ × ℝ | rejOutcome E y₀ (k + 1) (x, ω) ∈ B} = e ⁻¹' A from (by
        ext; simp [A]), (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ)
      0).measure_preimage hA.nullMeasurableSet, Measure.prod_apply hA, lintegral_congr hind,
      lintegral_add_left (measurable_const.indicator (hE0.inter (hB.preimage measurable_fst))),
      lintegral_indicator (hE0.inter (hB.preimage measurable_fst)), lintegral_indicator hE0.compl,
      setLIntegral_one, setLIntegral_const, hacc, hrej, ih]; have h1 : ofReal (1 - q) + ofReal (1 -
      q ^ k) * ofReal q = ofReal (1 - q ^ (k + 1)) := (by
        rw [← ofReal_mul (sub_nonneg.mpr (pow_le_one₀ hq0 hq1)), ← ofReal_add (sub_nonneg.mpr hq1)
          (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0 hq1)) hq0)]; congr 1; ring); dsimp only [q]
      at h1 ⊢; rw [← h1, pow_succ, ofReal_mul (pow_nonneg hq0 k)]; ring
theorem probTvDist_bind_rejKernel_le {M : ℝ} (hM : 0 < M) (henv : ∀ x y : ℝ, max (S y x) 0 ≤ M * d y
    x) {σ : ℝ} (hσ : 0 < σ) (θ y₀ : ℝ) (T : ℕ) : probTvDist ((gaussianSourceMeasure σ θ).bind
    (rejKernel D d S M y₀ T)) ((gaussianSourceMeasure σ θ).bind (safeNormalizedPosKernel S)) ≤ ∫ x :
    ℝ, (1 - jordanPosMass S x / M) ^ T * gaussianSourceDensity σ θ x := by
  let ρ := gaussianSourceMeasure σ θ; let rj := rejKernel D d S M y₀ T; let nk :=
    safeNormalizedPosKernel S; let q := fun x ↦ 1 - jordanPosMass S x / M; have hqb : ∀ x, 0 ≤ q x ∧
    q x ≤ 1 := fun x ↦ ⟨sub_nonneg.mpr ((div_le_one hM).mpr (jordanPosMass_le_of_envelope hS_meas
    hd_int hd_one henv x).2.2), sub_le_self 1 (div_nonneg (jordanPosMass_le_of_envelope hS_meas
    hd_int hd_one henv x).2.1 hM.le)⟩; have hpb : ∀ (κ : Kernel ℝ ℝ) [IsMarkovKernel κ],
    IsProbabilityMeasure (ρ.bind κ) := fun κ _ ↦ isProbabilityMeasure_bind κ.measurable.aemeasurable
    (ae_of_all _ fun _ ↦ IsMarkovKernel.isProbabilityMeasure _); have := hpb rj; have := hpb nk; rw
    [probTvDist_eq_iSup_abs_measureReal_sub]; refine ciSup_le fun B ↦ ?_; by_cases hB :
    MeasurableSet B
  · rw [ciSup_pos hB, Measure.bind_apply_real rj.measurable.aemeasurable hB (ae_of_all _ fun _ ↦
      measure_ne_top _ _), Measure.bind_apply_real nk.measurable.aemeasurable hB (ae_of_all _ fun _
      ↦ measure_ne_top _ _)]; have hmi : ∀ (κ : Kernel ℝ ℝ) [IsMarkovKernel κ], Integrable (fun x ↦
      (κ x).real B) ρ := fun κ _ ↦ Integrable.of_bound ((Measure.measurable_coe hB).comp
      κ.measurable).ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ (by
        rw [norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)); rw [← integral_sub (hmi
      rj) (hmi nk)]; have hqi : Integrable (fun x ↦ q x ^ T) ρ := Integrable.of_bound
      ((measurable_const.sub ((meas_jPos hS_meas).div_const M)).pow_const T).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ (by rw [norm_of_nonneg (pow_nonneg (hqb x).1 T)]; exact pow_le_one₀ (hqb
                                 x).1 (hqb x).2)); refine ((norm_eq_abs (∫ x, (rj x).real B - (nk
      x).real B ∂ρ) ▸ norm_integral_le_integral_norm (μ := ρ) (fun x ↦ (rj x).real B - (nk x).real
      B)).trans (integral_mono (by simpa only [norm_eq_abs, Pi.sub_apply] using ((hmi rj).sub (hmi
                                     nk)).norm) hqi fun x ↦ ?_)).trans_eq ?_
    · obtain ⟨hq0, hq1⟩ := hqb x; have hmix := congrArg (fun m : Measure ℝ ↦ m.real B)
        (rejKernel_apply_eq_mixture D hd_meas hS_meas hd_eq hd_nn hd_int hd_one hM henv y₀ T x); rw
        [measureReal_add_apply (ENNReal.mul_ne_top ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ofReal_ne_top (measure_ne_top _ _))] at hmix; simp only
        [measureReal_def, _root_.smul_apply, smul_eq_mul, toReal_mul] at hmix; rw [toReal_ofReal
        (sub_nonneg.mpr (pow_le_one₀ hq0 hq1)), toReal_ofReal (pow_nonneg hq0 T)] at hmix; rw
        [norm_eq_abs, show (rj x).real B - (nk x).real B = q x ^ T * ((Measure.dirac y₀).real B -
        (nk x).real B) from (by simp only [measureReal_def, rj, nk, q] at hmix ⊢; rw [hmix]; ring),
        abs_mul, abs_of_nonneg (pow_nonneg hq0 T)]; exact mul_le_of_le_one_right (pow_nonneg hq0 T)
        (abs_le.mpr ⟨(by linarith [measureReal_nonneg (μ := Measure.dirac y₀) (s := B),
                           measureReal_le_one (μ := nk x) (s := B)]), (by
          linarith [measureReal_le_one (μ := Measure.dirac y₀) (s := B), measureReal_nonneg (μ := nk
            x) (s := B)])⟩)
    · rw [show ρ = volume.withDensity (fun x ↦ ofReal (gaussianSourceDensity σ θ x)) from
        gaussianSourceMeasure_eq_withDensity hσ θ, integral_withDensity_ofReal (show Measurable
        (gaussianSourceDensity σ θ) from measurable_gaussianPDFReal _ _).aemeasurable (ae_of_all _
        (gaussianSourceDensity_nonneg σ θ))]; exact integral_congr_ae (ae_of_all _ fun _ ↦ (by
          dsimp only; rw [smul_eq_mul, mul_comm]))
  · have : IsEmpty (MeasurableSet B) := ⟨hB⟩; rw [Real.iSup_of_isEmpty]; exact integral_nonneg fun x
      ↦ mul_nonneg (pow_nonneg (hqb x).1 T) (gaussianSourceDensity_nonneg σ θ x)
/-- Exponential TV error bound for rejection sampling. -/
theorem probTvDist_bind_rejKernel_le_exp {M c : ℝ} (hM : 0 < M) (hc : 0 ≤ c) (henv : ∀ x y : ℝ, max
    (S y x) 0 ≤ M * d y x) (hpos_lb : ∀ x : ℝ, c ≤ jordanPosMass S x) {σ : ℝ} (hσ : 0 < σ) (θ y₀ :
    ℝ) (T : ℕ) : probTvDist ((gaussianSourceMeasure σ θ).bind (rejKernel D d S M y₀ T))
    ((gaussianSourceMeasure σ θ).bind (safeNormalizedPosKernel S)) ≤ exp (- (T : ℝ) * c / M) := by
  refine (probTvDist_bind_rejKernel_le D hd_meas hS_meas hd_eq hd_nn hd_int hd_one hM henv hσ θ y₀
    T).trans ?_; let u := gaussianSourceDensity σ θ; have hu_int : Integrable u :=
    integrable_gaussianPDFReal _ _; have hpe : (1 - c / M) ^ T ≤ exp (- (T : ℝ) * c / M) :=
    (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hM).mpr ((hpos_lb 0).trans
    (jordanPosMass_le_of_envelope hS_meas hd_int hd_one henv 0).2.2))) (b := exp (-(c / M))) (by
      linarith [add_one_le_exp (-(c / M))]) T).trans_eq (by rw [← exp_nat_mul]; congr 1; ring); have
    hq0 : ∀ x, 0 ≤ 1 - jordanPosMass S x / M := fun x ↦ sub_nonneg.mpr ((div_le_one hM).mpr
    (jordanPosMass_le_of_envelope hS_meas hd_int hd_one henv x).2.2); have hle1 : ∀ x, 1 -
    jordanPosMass S x / M ≤ 1 - c / M := fun x ↦ sub_le_sub_left (div_le_div_of_nonneg_right
    (hpos_lb x) hM.le) 1; have hlhs : Integrable (fun x ↦ (1 - jordanPosMass S x / M) ^ T * u x) :=
    hu_int.mono' (((measurable_const.sub ((meas_jPos hS_meas).div_const M)).pow_const T).mul
    (measurable_gaussianPDFReal _ _)).aestronglyMeasurable (ae_of_all _ fun x ↦ (by
      rw [norm_of_nonneg (mul_nonneg (pow_nonneg (hq0 x) T) (gaussianSourceDensity_nonneg σ θ x))];
        exact mul_le_of_le_one_left (gaussianSourceDensity_nonneg σ θ x) (pow_le_one₀ (hq0 x) ((hle1
        x).trans (sub_le_self 1 (div_nonneg hc hM.le)))))); refine (integral_mono hlhs
    (hu_int.const_mul _) fun x ↦ mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (hq0 x) (hle1 x)
    T).trans hpe) (gaussianSourceDensity_nonneg σ θ x)).trans_eq ?_; rw [integral_const_mul, show (∫
    x, u x) = 1 from integral_gaussianPDFReal_eq_one θ (Real.toNNReal_pos.mpr (pow_pos hσ 2)).ne',
    mul_one]
end RejectionSampling
end Papers.arxiv_2510_07250
