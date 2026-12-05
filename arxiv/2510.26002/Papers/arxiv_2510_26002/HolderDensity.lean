module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.PosPartMoment

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hölder-Type Inequalities for Nonnegative Densities

Variational functional $Q(f) = \int f g\,d\mu - \alpha^{-1} \int f^\alpha\,d\mu$, boundedness
above and $\mu$-a.e. unique maximizer $f^* = (g - c)_+^{\beta - 1}$, admissibility predicate
`IsHolderDensityConst`, qualitative $L^\beta$-characterization, and sharp two-sided optimal
constant bounds for nonnegative measurable functions on probability spaces.

## Main declarations

* `Papers.arxiv_2510_26002.holderDensityFunctional`: the variational functional
  $Q(f) = \int f g\,d\mu - \alpha^{-1} \int f^\alpha\,d\mu$.
* `Papers.arxiv_2510_26002.bddAbove_holderDensityFunctional`,
  `Papers.arxiv_2510_26002.isGreatest_and_unique_holderDensityFunctional`: boundedness above and
  existence and $\mu$-almost-everywhere uniqueness of the maximizer $f^* = (g - c)_+^{\beta - 1}$.
* `Papers.arxiv_2510_26002.IsHolderDensityConst`: admissibility of $K \in \mathbb{R}$ in
  $\int f g\,d\mu \le K \int f^\alpha\,d\mu$ across probability densities $f$.
* `Papers.arxiv_2510_26002.exists_isHolderDensityConst_iff_memLp_of_ae_nonneg`,
  `Papers.arxiv_2510_26002.exists_lintegral_le_iff_memLp_of_ae_nonneg`,
  `Papers.arxiv_2510_26002.sInf_isHolderDensityConst_bounds_of_ae_nonneg`: qualitative
  $L^\beta$-characterization and two-sided optimal-constant bounds
  $(e \alpha)^{-1} \|g\|_\beta \le \inf K \le \|g\|_\beta$ for nonnegative $g$.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Section 6 (Proposition 6.1, Lemma 6.3, and equations `(6.1)`–`(6.2)` and `(6.4)`–`(6.7)`).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

/-! ### Variational functional $Q$ and its maximizer -/

section HolderDensityFunctional

variable {E : Type*} [MeasurableSpace E]

/-- Variational functional $Q(f) = \int f g\,d\mu - \alpha^{-1} \int f^\alpha\,d\mu$. -/
noncomputable def holderDensityFunctional (α : ℝ) (μ : Measure E) (g f : E → ℝ) : ℝ :=
  (∫ x, f x * g x ∂μ) - α⁻¹ * ∫ x, f x ^ α ∂μ

/-- Definitional unfolding of `holderDensityFunctional`. -/
theorem holderDensityFunctional_def (α : ℝ) (μ : Measure E) (g f : E → ℝ) :
    holderDensityFunctional α μ g f = (∫ x, f x * g x ∂μ) - α⁻¹ * ∫ x, f x ^ α ∂μ := by rfl

private lemma young_shifted_le {α : ℝ} (hα : 1 < α) {a y c : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    a * (y + c) - α⁻¹ * a ^ α ≤ c * a + (renyiConj α)⁻¹ * y ^ renyiConj α := by
  have hyoung := Real.young_inequality_of_nonneg ha hy (holderConjugate_renyiConj hα)
  simp only [div_eq_inv_mul] at hyoung; linarith

private lemma young_shifted_eq_iff {α : ℝ} (hα : 1 < α) {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) :
    a * y = α⁻¹ * a ^ α + (renyiConj α)⁻¹ * y ^ renyiConj α ↔ a = y ^ (renyiConj α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have heq := Real.young_inequality_eq_iff_of_nonneg ha hy (holderConjugate_renyiConj hα)
  simp only [div_eq_inv_mul] at heq; rw [heq]
  refine ⟨fun hpow ↦ ?_, fun h ↦ ?_⟩
  · rw [show a = (a ^ α) ^ α⁻¹ by
        rw [← Real.rpow_mul ha, mul_inv_cancel₀ hα0.ne', Real.rpow_one],
      hpow, ← Real.rpow_mul hy, ← div_eq_mul_inv]
    congr 1
    exact (div_eq_iff hα0.ne').mpr (by rw [mul_comm]; exact (mul_renyiConj_sub_one hα).symm)
  · rw [h, ← Real.rpow_mul hy, mul_comm, mul_renyiConj_sub_one hα]

private lemma holderDensityFunctional_posPart_sub_eq {μ : Measure E} [IsFiniteMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg : MemLp g (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ} (hc : posPartMoment α μ g c = 1) :
    holderDensityFunctional α μ g (fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1)) =
      c + (renyiConj α)⁻¹ * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  have hg_pos := memLp_posPart_of_ae_nonneg hg_nonneg hg
  let f_star : E → ℝ := fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1)
  have hf_int := integrable_posPart_sub_rpow_sub_one hα hg.aemeasurable hg_pos c
  have hint_yb := integrable_posPart_sub_rpow hα hg.aemeasurable hg_pos c
  have h_fa_eq : (fun x ↦ f_star x ^ α) = fun x ↦ max (g x - c) 0 ^ renyiConj α := by
    ext x; dsimp only [f_star]
    rw [← Real.rpow_mul (le_max_right _ _), mul_comm, mul_renyiConj_sub_one hα]
  have h_fg_eq : ∀ x : E, f_star x * g x = c * f_star x + max (g x - c) 0 ^ renyiConj α := by
    intro x; dsimp only [f_star]
    rcases le_or_gt (g x) c with hgc | hgc
    · rw [max_eq_right (sub_nonpos.mpr hgc), Real.zero_rpow hβ1.ne', Real.zero_rpow hβ.ne',
        zero_mul, mul_zero, add_zero]
    · have hpos_sub : 0 < g x - c := sub_pos.mpr hgc
      rw [max_eq_left hpos_sub.le]
      have hrw : (g x - c) ^ renyiConj α = (g x - c) ^ (renyiConj α - 1) * (g x - c) := by
        conv_lhs => rw [show renyiConj α = (renyiConj α - 1) + 1 by ring]
        rw [Real.rpow_add hpos_sub, Real.rpow_one]
      rw [hrw]; ring
  have h_int_fg : ∫ x, f_star x * g x ∂μ = c + ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall h_fg_eq),
      integral_add (hf_int.const_mul c) hint_yb, integral_const_mul, ← posPartMoment_def, hc,
      mul_one]
  rw [holderDensityFunctional_def, h_int_fg, h_fa_eq]
  have h1sub : 1 - α⁻¹ = (renyiConj α)⁻¹ := by linarith [inv_add_inv_renyiConj hα]
  linarith [show c + (∫ x, max (g x - c) 0 ^ renyiConj α ∂μ) -
      α⁻¹ * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ =
    c + (1 - α⁻¹) * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ by ring,
    congrArg (fun t ↦ c + t * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ) h1sub]

/-- **Boundedness above of $Q$ on $\mathcal{P}(\mu) \cap L^\alpha(\mu)$** for nonnegative
$g \in L^\beta(\mu)$ on any measure space. -/
theorem bddAbove_holderDensityFunctional {μ : Measure E} {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg : MemLp g (ENNReal.ofReal (renyiConj α)) μ) :
    BddAbove (holderDensityFunctional α μ g ''
      {f | IsProbDensity μ f ∧ MemLp f (ENNReal.ofReal α) μ}) := by
  have hg_rpow := integrable_rpow_of_ae_nonneg_memLp (renyiConj_pos hα) hg_nonneg hg
  refine ⟨(renyiConj α)⁻¹ * ∫ x, g x ^ renyiConj α ∂μ, ?_⟩
  rintro _ ⟨f, ⟨hf, hf_lp⟩, rfl⟩
  have hint_fg : Integrable (fun x ↦ f x * g x) μ :=
    (integrable_mul_posPart_of_memLp hα
      (memLp_posPart_of_ae_nonneg hg_nonneg hg) hf_lp).congr
      (hg_nonneg.mono fun x hgx ↦ by dsimp only; rw [max_eq_left hgx])
  have hint_fa := integrable_rpow_of_ae_nonneg_memLp (zero_lt_one.trans hα) hf.ae_nonneg hf_lp
  rw [holderDensityFunctional_def, ← integral_const_mul,
    ← integral_sub hint_fg (hint_fa.const_mul _), ← integral_const_mul]
  refine integral_mono_ae (hint_fg.sub (hint_fa.const_mul _)) (hg_rpow.const_mul _) ?_
  filter_upwards [hf.ae_nonneg, hg_nonneg] with x hfx hgx
  have hy := Real.young_inequality_of_nonneg hfx hgx (holderConjugate_renyiConj hα)
  simp only [div_eq_inv_mul] at hy ⊢; linarith

/-- **Existence, explicit form, and $\mu$-a.e. uniqueness of the maximizer of $Q$**:
for $c \in \mathbb{R}$ solving $\int (g - c)_+^{\beta - 1}\,d\mu = 1$,
$f^*(x) = (g(x) - c)_+^{\beta - 1}$ is the unique maximizer of $Q$ over
$\mathcal{P}(\mu) \cap L^\alpha(\mu)$ up to $\mu$-a.e. equality. -/
theorem isGreatest_and_unique_holderDensityFunctional {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg : MemLp g (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ} (hc : posPartMoment α μ g c = 1) :
    let f_star : E → ℝ := fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1)
    (IsProbDensity μ f_star ∧ MemLp f_star (ENNReal.ofReal α) μ) ∧
      ∀ f : E → ℝ, IsProbDensity μ f → MemLp f (ENNReal.ofReal α) μ →
        holderDensityFunctional α μ g f ≤ holderDensityFunctional α μ g f_star ∧
          (holderDensityFunctional α μ g f = holderDensityFunctional α μ g f_star ↔
            f =ᵐ[μ] f_star) := by
  intro f_star
  have hg_pos := memLp_posPart_of_ae_nonneg hg_nonneg hg
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  have hf_star_lp := memLp_posPart_sub_rpow_sub_one hα hg.aemeasurable hg_pos c
  have hf_star_prob : IsProbDensity μ f_star := isProbDensity_iff.mpr
    ⟨hf_star_lp.aemeasurable,
      Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _,
      integrable_posPart_sub_rpow_sub_one hα hg.aemeasurable hg_pos c,
      by simpa [posPartMoment_def] using hc⟩
  refine ⟨⟨hf_star_prob, hf_star_lp⟩, fun f hf hf_lp ↦ ?_⟩
  have hint_fg : Integrable (fun x ↦ f x * g x) μ :=
    (integrable_mul_posPart_of_memLp hα hg_pos hf_lp).congr
      (hg_nonneg.mono fun x hgx ↦ by dsimp only; rw [max_eq_left hgx])
  have hint_fa := integrable_rpow_of_ae_nonneg_memLp (zero_lt_one.trans hα) hf.ae_nonneg hf_lp
  have hint_yb := integrable_posPart_sub_rpow hα hg.aemeasurable hg_pos c
  let lhs : E → ℝ := fun x ↦ f x * g x - α⁻¹ * f x ^ α
  let rhs : E → ℝ := fun x ↦ c * f x + (renyiConj α)⁻¹ * max (g x - c) 0 ^ renyiConj α
  have hint_lhs : Integrable lhs μ := hint_fg.sub (hint_fa.const_mul _)
  have hint_rhs : Integrable rhs μ := (hf.integrable.const_mul c).add (hint_yb.const_mul _)
  have h_pt_le : lhs ≤ᵐ[μ] rhs := hf.ae_nonneg.mono fun x hfx ↦ by
    dsimp only [lhs, rhs]
    linarith [mul_le_mul_of_nonneg_left (by linarith [le_max_left (g x - c) 0] :
        g x ≤ max (g x - c) 0 + c) hfx,
      young_shifted_le hα hfx (le_max_right (g x - c) 0) (c := c)]
  have h_int_lhs : ∫ x, lhs x ∂μ = holderDensityFunctional α μ g f := by
    rw [holderDensityFunctional_def, ← integral_const_mul,
      ← integral_sub hint_fg (hint_fa.const_mul _)]
  have h_int_rhs : ∫ x, rhs x ∂μ = holderDensityFunctional α μ g f_star := by
    dsimp only [rhs]
    rw [integral_add (hf.integrable.const_mul c) (hint_yb.const_mul _), integral_const_mul,
      integral_const_mul, hf.integral_eq_one, mul_one,
      holderDensityFunctional_posPart_sub_eq hα hg_nonneg hg hc]
  refine ⟨by rw [← h_int_lhs, ← h_int_rhs]; exact integral_mono_ae hint_lhs hint_rhs h_pt_le, ?_⟩
  rw [← h_int_lhs, ← h_int_rhs, integral_eq_iff_of_ae_le hint_lhs hint_rhs h_pt_le]
  refine ⟨fun hae_eq ↦ ?_, fun hae_f ↦ hae_f.mono fun x hfx ↦ ?_⟩
  · filter_upwards [hae_eq, hf.ae_nonneg] with x hx hfx
    dsimp only [lhs, rhs, f_star] at hx ⊢
    exact (young_shifted_eq_iff hα hfx (le_max_right _ _)).mp (by
      linarith [mul_le_mul_of_nonneg_left (by linarith [le_max_left (g x - c) 0] :
        g x ≤ max (g x - c) 0 + c) hfx,
        young_shifted_le hα hfx (le_max_right (g x - c) 0) (c := c)])
  · dsimp only [lhs, rhs, f_star] at hfx ⊢; rw [hfx]
    rcases le_or_gt (g x) c with hgc | hgc
    · rw [max_eq_right (sub_nonpos.mpr hgc), Real.zero_rpow hβ1.ne',
        Real.zero_rpow (zero_lt_one.trans hα).ne', Real.zero_rpow (renyiConj_pos hα).ne']; ring
    · have hpos_sub : 0 < g x - c := sub_pos.mpr hgc
      rw [max_eq_left hpos_sub.le, ← Real.rpow_mul hpos_sub.le,
        show (renyiConj α - 1) * α = renyiConj α by
          rw [mul_comm]; exact mul_renyiConj_sub_one hα]
      have hrw : (g x - c) ^ renyiConj α = (g x - c) ^ (renyiConj α - 1) * (g x - c) := by
        conv_lhs => rw [show renyiConj α = (renyiConj α - 1) + 1 by ring]
        rw [Real.rpow_add hpos_sub, Real.rpow_one]
      have h1sub : 1 - α⁻¹ = (renyiConj α)⁻¹ := by linarith [inv_add_inv_renyiConj hα]
      calc
        (g x - c) ^ (renyiConj α - 1) * g x - α⁻¹ * (g x - c) ^ renyiConj α
          = c * (g x - c) ^ (renyiConj α - 1) +
              (1 - α⁻¹) * ((g x - c) ^ (renyiConj α - 1) * (g x - c)) := by rw [hrw]; ring
        _ = c * (g x - c) ^ (renyiConj α - 1) + (renyiConj α)⁻¹ * (g x - c) ^ renyiConj α := by
            rw [h1sub, ← hrw]

end HolderDensityFunctional

/-! ### Hölder-type inequalities for nonnegative measurable functions -/

section HolderDensityInequality

variable {E : Type*} [MeasurableSpace E]

/-- Admissibility of $K \in \mathbb{R}$ in $\int f g\,d\mu \le K \int f^\alpha\,d\mu$ across all
$\mu$-probability densities $f$ with semi-bounded extended-real integral $\int f g\,d\mu$. -/
def IsHolderDensityConst (α : ℝ) (μ : Measure E) (g : E → ℝ) (K : ℝ) : Prop :=
  ∀ f : E → ℝ, IsProbDensity μ f → HasERealIntegral (fun x ↦ f x * g x) μ →
    erealIntegral (fun x ↦ f x * g x) μ ≤
      (K : EReal) * ((∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `IsHolderDensityConst`. -/
theorem isHolderDensityConst_def (α : ℝ) (μ : Measure E) (g : E → ℝ) (K : ℝ) :
    IsHolderDensityConst α μ g K ↔
      ∀ f : E → ℝ, IsProbDensity μ f → HasERealIntegral (fun x ↦ f x * g x) μ →
        erealIntegral (fun x ↦ f x * g x) μ ≤
          (K : EReal) * ((∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ : ℝ≥0∞) : EReal) := by rfl

/-- Simplification characterization of `IsHolderDensityConst`. -/
@[simp, grind =]
theorem isHolderDensityConst_iff {α : ℝ} {μ : Measure E} {g : E → ℝ} {K : ℝ} :
    IsHolderDensityConst α μ g K ↔
      ∀ f : E → ℝ, IsProbDensity μ f → HasERealIntegral (fun x ↦ f x * g x) μ →
        erealIntegral (fun x ↦ f x * g x) μ ≤
          (K : EReal) * ((∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ : ℝ≥0∞) : EReal) := by rfl

/-- Monotonicity of `IsHolderDensityConst` in the constant $K$. -/
theorem IsHolderDensityConst.mono {μ : Measure E} {α : ℝ}
    {g : E → ℝ} {K₁ K₂ : ℝ} (h : IsHolderDensityConst α μ g K₁) (hK : K₁ ≤ K₂) :
    IsHolderDensityConst α μ g K₂ := fun f hf hfg ↦
  (h f hf hfg).trans <|
    mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mpr hK) (EReal.coe_ennreal_nonneg _)

/-- For a.e. nonnegative $g$ on a probability space, any admissible constant satisfies $0 \le K$. -/
theorem IsHolderDensityConst.nonneg_of_ae_nonneg {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} {g : E → ℝ} (hg_meas : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    {K : ℝ} (hK : IsHolderDensityConst α μ g K) : 0 ≤ K := by
  have hineq := hK (fun _ ↦ 1) (isProbDensity_iff.mpr
    ⟨aemeasurable_const, Filter.Eventually.of_forall fun _ ↦ zero_le_one,
      integrable_const 1, by simp⟩)
    (by simpa [one_mul] using hasERealIntegral_of_ae_nonneg hg_meas hg_nonneg)
  rw [show (∫⁻ _ : E, ENNReal.ofReal ((1 : ℝ) ^ α) ∂μ) = 1 by simp [Real.one_rpow],
    EReal.coe_ennreal_one, mul_one,
    erealIntegral_of_ae_nonneg (hg_nonneg.mono fun _ hx ↦ by simpa using hx)] at hineq
  exact EReal.coe_nonneg.mp ((EReal.coe_ennreal_nonneg _).trans hineq)

/-- **Upper Hölder-density bound**: if $1 < \alpha$ and $g_+ \in L^\beta(\mu)$ on a probability
space, then $K = \|g_+\|_\beta$ is an admissible Hölder-density constant for $g$. -/
theorem isHolderDensityConst_toReal_eLpNorm_posPart {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ}
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    IsHolderDensityConst α μ g
      (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ).toReal := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  set K := (eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ).toReal
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  intro f hf _
  by_cases htop : (∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) = ∞
  · rw [htop, EReal.coe_ennreal_top]
    rcases eq_or_lt_of_le hK_nn with hK0 | hKpos
    · have hg_zero : eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).mp hK0.symm).resolve_right hg.eLpNorm_ne_top
      have hpos_ae := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hβ).ne').mp hg_zero
      rw [← hK0, EReal.coe_zero, zero_mul, erealIntegral_of_ae_nonpos (hf.ae_nonneg.mp
        (hpos_ae.mono fun x hgx hfx ↦ mul_nonpos_of_nonneg_of_nonpos hfx
          ((le_max_left (g x) 0).trans (le_of_eq hgx))))]
      exact EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)
    · rw [EReal.coe_mul_top_of_pos hKpos]; exact le_top
  · have hf_lp := (memLp_iff_lintegral_rpow_ne_top_of_probDensity hα hf).mpr htop
    have hint_pos := integrable_mul_posPart_of_memLp hα hg hf_lp
    have hlhs_le : erealIntegral (fun x ↦ f x * g x) μ ≤
        ((∫ x, f x * max (g x) 0 ∂μ : ℝ) : EReal) := by
      rw [← erealIntegral_of_integrable hint_pos, erealIntegral_def, erealIntegral_def]
      refine EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (lintegral_mono_ae (hf.ae_nonneg.mono fun _ hfx ↦
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hfx))))
        (EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_)
      rw [(lintegral_congr_ae (hf.ae_nonneg.mono fun _ hfx ↦ ENNReal.ofReal_of_nonpos
        (neg_nonpos.mpr (mul_nonneg hfx (le_max_right _ _))))).trans lintegral_zero]
      exact zero_le
    refine hlhs_le.trans ?_
    have hint_fa := integrable_rpow_of_ae_nonneg_memLp hα0 hf.ae_nonneg hf_lp
    have hae_fa : 0 ≤ᵐ[μ] fun x ↦ f x ^ α :=
      hf.ae_nonneg.mono fun _ hfx ↦ Real.rpow_nonneg hfx _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_fa hae_fa, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg_of_ae hae_fa), ← EReal.coe_mul, EReal.coe_le_coe_iff]
    have htriple : ENNReal.HolderConjugate (ENNReal.ofReal α) (ENNReal.ofReal (renyiConj α)) :=
      ⟨by rw [inv_one]; exact (holderConjugate_renyiConj hα).inv_add_inv_ennreal⟩
    have hholder_enn : eLpNorm (fun x ↦ f x * max (g x) 0) 1 μ ≤
        eLpNorm f (ENNReal.ofReal α) μ *
          eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (· * ·) 1 continuous_mul
        hf.aemeasurable.aestronglyMeasurable hg.aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ ↦ by simp)
    have hnn : ∀ᵐ x ∂μ, 0 ≤ f x * max (g x) 0 :=
      hf.ae_nonneg.mono fun _ hfx ↦ mul_nonneg hfx (le_max_right _ _)
    have hint_eq : ∫ x, f x * max (g x) 0 ∂μ =
        (eLpNorm (fun x ↦ f x * max (g x) 0) 1 μ).toReal := by
      have heq : (fun x ↦ ‖f x * max (g x) 0‖ₑ) =ᵐ[μ]
          fun x ↦ ENNReal.ofReal (f x * max (g x) 0) :=
        hnn.mono fun _ hx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
      rw [eLpNorm_one_eq_lintegral_eNorm hint_pos.aestronglyMeasurable, lintegral_congr_ae heq,
        ← ofReal_integral_eq_lintegral_ofReal hint_pos hnn,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
    have hfa_eq : (eLpNorm f (ENNReal.ofReal α) μ).toReal ^ α = ∫ x, f x ^ α ∂μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα0).ne'
        ENNReal.ofReal_ne_top hf.aemeasurable.aestronglyMeasurable, ENNReal.toReal_ofReal hα0.le,
        one_div, lintegral_enorm_rpow_eq_ofReal_rpow hα0 hf.ae_nonneg,
        ← ofReal_integral_eq_lintegral_ofReal hint_fa hae_fa, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hae_fa),
        ← Real.rpow_mul (integral_nonneg_of_ae hae_fa), inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    have h1le_f : 1 ≤ (eLpNorm f (ENNReal.ofReal α) μ).toReal := by
      simpa using ENNReal.toReal_mono hf_lp.eLpNorm_ne_top (one_le_eLpNorm_of_probDensity hα hf)
    have h_f_le_fpow : (eLpNorm f (ENNReal.ofReal α) μ).toReal ≤
        (eLpNorm f (ENNReal.ofReal α) μ).toReal ^ α := by
      conv_lhs => rw [← Real.rpow_one (eLpNorm f (ENNReal.ofReal α) μ).toReal]
      exact Real.rpow_le_rpow_of_exponent_le h1le_f hα.le
    calc
      ∫ x, f x * max (g x) 0 ∂μ
        ≤ (eLpNorm f (ENNReal.ofReal α) μ *
            eLpNorm (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ).toReal :=
          hint_eq.trans_le (ENNReal.toReal_mono
            (ENNReal.mul_ne_top hf_lp.eLpNorm_ne_top hg.eLpNorm_ne_top) hholder_enn)
      _ = K * (eLpNorm f (ENNReal.ofReal α) μ).toReal := by rw [ENNReal.toReal_mul, mul_comm]
      _ ≤ K * ∫ x, f x ^ α ∂μ := hfa_eq ▸ mul_le_mul_of_nonneg_left h_f_le_fpow hK_nn

private lemma integral_rpow_le_renyiConj_rpow_of_holderDensityFunctional_nonpos
    {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α) {g : E → ℝ}
    (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x) (hg : MemLp g (ENNReal.ofReal (renyiConj α)) μ)
    (hQ : ∀ f : E → ℝ, IsProbDensity μ f → MemLp f (ENNReal.ofReal α) μ →
      holderDensityFunctional α μ g f ≤ 0) :
    ∫ x, g x ^ renyiConj α ∂μ ≤ (renyiConj α) ^ α := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  have hg_pos := memLp_posPart_of_ae_nonneg hg_nonneg hg
  let c := holderMaximizerThreshold hα hg.aemeasurable hg_pos
  have hc : posPartMoment α μ g c = 1 := holderMaximizerThreshold_spec hα hg.aemeasurable hg_pos
  obtain ⟨⟨hf_star_prob, hf_star_lp⟩, _⟩ :=
    isGreatest_and_unique_holderDensityFunctional hα hg_nonneg hg hc
  have hQ_star := hQ _ hf_star_prob hf_star_lp
  rw [holderDensityFunctional_posPart_sub_eq hα hg_nonneg hg hc] at hQ_star
  let d : ℝ := -c
  have hint_yb := integrable_posPart_sub_rpow hα hg.aemeasurable hg_pos c
  have h_int_le_bd : ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤ renyiConj α * d := by
    have h2 := mul_le_mul_of_nonneg_left (by dsimp only [d]; linarith :
      (renyiConj α)⁻¹ * ∫ x, max (g x - c) 0 ^ renyiConj α ∂μ ≤ d) hβ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul] at h2
  have hd_nn : 0 ≤ d := nonneg_of_mul_nonneg_right
    ((integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _).trans h_int_le_bd) hβ
  have hae_gd : (fun x ↦ max (g x - c) 0) =ᵐ[μ] fun x ↦ g x + d :=
    hg_nonneg.mono fun x hgx ↦ by
      dsimp only
      rw [show g x - c = g x + d by dsimp only [d]; ring, max_eq_left (add_nonneg hgx hd_nn)]
  have hd_pow_le : d ^ renyiConj α ≤ renyiConj α * d := by
    have h_const_le : ∀ᵐ x ∂μ, d ^ renyiConj α ≤ max (g x - c) 0 ^ renyiConj α := by
      filter_upwards [hg_nonneg, hae_gd] with x hgx hx
      rw [hx]; exact Real.rpow_le_rpow hd_nn (by linarith) hβ.le
    exact (by simp : d ^ renyiConj α = ∫ _ : E, d ^ renyiConj α ∂μ).trans_le
      ((integral_mono_ae (integrable_const _) hint_yb h_const_le).trans h_int_le_bd)
  have hd_le : d ≤ (renyiConj α) ^ ((renyiConj α - 1)⁻¹) := by
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · rw [← hd0]; positivity
    · have hpow_sub : d ^ (renyiConj α - 1) ≤ renyiConj α := by
        have hrw : d ^ renyiConj α = d ^ (renyiConj α - 1) * d := by
          conv_lhs => rw [show renyiConj α = (renyiConj α - 1) + 1 by ring]
          rw [Real.rpow_add hd_pos, Real.rpow_one]
        rw [hrw] at hd_pow_le; exact le_of_mul_le_mul_right hd_pow_le hd_pos
      rw [show d = (d ^ (renyiConj α - 1)) ^ (renyiConj α - 1)⁻¹ by
        rw [← Real.rpow_mul hd_pos.le, mul_inv_cancel₀ hβ1.ne', Real.rpow_one]]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) hpow_sub (inv_nonneg.mpr hβ1.le)
  have hg_le_gd : ∀ᵐ x ∂μ, g x ^ renyiConj α ≤ max (g x - c) 0 ^ renyiConj α := by
    filter_upwards [hg_nonneg, hae_gd] with x hgx hx
    rw [hx]; exact Real.rpow_le_rpow hgx (le_add_of_nonneg_right hd_nn) hβ.le
  refine (integral_mono_ae (integrable_rpow_of_ae_nonneg_memLp hβ hg_nonneg hg)
    hint_yb hg_le_gd).trans (h_int_le_bd.trans
      ((mul_le_mul_of_nonneg_left hd_le hβ.le).trans_eq ?_))
  set b := renyiConj α
  rw [show α = 1 + (b - 1)⁻¹ by dsimp only [b]; rw [renyiConj_sub_one hα, inv_inv]; ring,
    Real.rpow_add hβ, Real.rpow_one]

private lemma rpow_inv_sub_one_lt_exp_one {β : ℝ} (hβ : 1 < β) :
    β ^ (β - 1)⁻¹ < Real.exp 1 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  rw [Real.rpow_def_of_pos hβ0]; refine Real.exp_lt_exp.mpr ?_
  exact (mul_lt_mul_of_pos_right ((Real.log_lt_log hβ0
    (by linarith [Real.add_one_lt_exp hβ1.ne'])).trans_eq (Real.log_exp _))
    (inv_pos.mpr hβ1)).trans_eq (mul_inv_cancel₀ hβ1.ne')

/-- **Lower Hölder-density bound and $L^\beta$-necessity for nonnegative $g$**:
if $1 < \alpha$, $g$ is $\mu$-measurable and $\mu$-a.e. nonnegative on a probability space, and $K$
is admissible for $g$, then $g \in L^\beta(\mu)$ and $(e \alpha)^{-1} \|g\|_\beta \le K$. -/
theorem memLp_and_le_of_isHolderDensityConst_of_ae_nonneg {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    {K : ℝ} (hK : IsHolderDensityConst α μ g K) :
    MemLp g (ENNReal.ofReal (renyiConj α)) μ ∧
      (Real.exp 1 * α)⁻¹ * (eLpNorm g (ENNReal.ofReal (renyiConj α)) μ).toReal ≤ K := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hK_nn : 0 ≤ K := hK.nonneg_of_ae_nonneg hg_meas hg_nonneg
  have h_trunc_bound : ∀ K' : ℝ, K < K' → ∀ n : ℕ,
      ∫⁻ x, ENNReal.ofReal (min (g x) (n : ℝ) ^ renyiConj α) ∂μ ≤
        ENNReal.ofReal ((renyiConj α) ^ α * (α * K') ^ renyiConj α) := by
    intro K' hKK' n
    have hK'_pos : 0 < K' := hK_nn.trans_lt hKK'
    let s : ℝ := (α * K')⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (mul_pos hα0 hK'_pos)
    let gn : E → ℝ := fun x ↦ s * min (g x) (n : ℝ)
    have hgn_nn : ∀ᵐ x ∂μ, 0 ≤ gn x :=
      hg_nonneg.mono fun _ hgx ↦ mul_nonneg hs_pos.le (le_min hgx (Nat.cast_nonneg n))
    have hgn_lp : MemLp gn (ENNReal.ofReal (renyiConj α)) μ :=
      MemLp.of_bound ((hg_meas.min aemeasurable_const).const_mul s).aestronglyMeasurable
        (s * (n : ℝ)) (hgn_nn.mono fun _ hnn ↦ by
          rw [Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hs_pos.le)
    have hQ_gn : ∀ f : E → ℝ, IsProbDensity μ f → MemLp f (ENNReal.ofReal α) μ →
        holderDensityFunctional α μ gn f ≤ 0 := by
      intro f hf hf_lp
      have hfg_int : Integrable (fun x ↦ f x * gn x) μ :=
        (integrable_mul_posPart_of_memLp hα
          (memLp_posPart_of_ae_nonneg hgn_nn hgn_lp) hf_lp).congr
          (hgn_nn.mono fun _ hx ↦ by dsimp only; rw [max_eq_left hx])
      have hfa_int := integrable_rpow_of_ae_nonneg_memLp hα0 hf.ae_nonneg hf_lp
      have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x :=
        hf.ae_nonneg.mp (hg_nonneg.mono fun _ hgx hfx ↦ mul_nonneg hfx hgx)
      have hineq := (hK.mono hKK'.le) f hf
        (hasERealIntegral_of_ae_nonneg (hf.aemeasurable.mul hg_meas) hfg_nn)
      have hlhs_le : ((∫ x, f x * gn x ∂μ : ℝ) : EReal) ≤
          (s : EReal) * erealIntegral (fun x ↦ f x * g x) μ := by
        rw [← erealIntegral_of_integrable hfg_int,
          erealIntegral_of_ae_nonneg
            (hf.ae_nonneg.mp (hgn_nn.mono fun _ hgnx hfx ↦ mul_nonneg hfx hgnx)),
          erealIntegral_of_ae_nonneg hfg_nn, show (s : EReal) = (ENNReal.ofReal s : EReal) by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hs_pos.le],
          ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
          ← lintegral_const_mul'' _ (f := fun x ↦ ENNReal.ofReal (f x * g x))
            (hf.aemeasurable.mul hg_meas).ennreal_ofReal]
        refine lintegral_mono_ae (hf.ae_nonneg.mono fun x hfx ↦ ?_)
        dsimp only [gn]; rw [← ENNReal.ofReal_mul hs_pos.le]
        exact ENNReal.ofReal_le_ofReal ((by ring :
          f x * (s * min (g x) (n : ℝ)) = s * (f x * min (g x) (n : ℝ))).trans_le
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (min_le_left _ _) hfx) hs_pos.le))
      have hae_fa : 0 ≤ᵐ[μ] fun x ↦ f x ^ α :=
        hf.ae_nonneg.mono fun _ hfx ↦ Real.rpow_nonneg hfx _
      have h_comb : ((∫ x, f x * gn x ∂μ : ℝ) : EReal) ≤
          ((α⁻¹ * ∫ x, f x ^ α ∂μ : ℝ) : EReal) := by
        refine hlhs_le.trans ((mul_le_mul_of_nonneg_left hineq
          (EReal.coe_nonneg.mpr hs_pos.le)).trans_eq ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal hfa_int hae_fa, EReal.coe_ennreal_ofReal,
          max_eq_left (integral_nonneg_of_ae hae_fa)]
        norm_cast; dsimp only [s]; field_simp [hα0.ne', hK'_pos.ne']
      rw [holderDensityFunctional_def]; linarith [EReal.coe_le_coe_iff.mp h_comb]
    have h_int_gn :=
      integral_rpow_le_renyiConj_rpow_of_holderDensityFunctional_nonpos hα hgn_nn hgn_lp hQ_gn
    have hmin_rpow_int : Integrable (fun x ↦ min (g x) (n : ℝ) ^ renyiConj α) μ :=
      ((integrable_rpow_of_ae_nonneg_memLp hβ hgn_nn hgn_lp).const_mul (s ^ renyiConj α)⁻¹).congr
        (hg_nonneg.mono fun x hgx ↦ by
          dsimp only [gn]
          rw [Real.mul_rpow hs_pos.le (le_min hgx (Nat.cast_nonneg n)),
            inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hs_pos _).ne'])
    rw [show ∫ x, gn x ^ renyiConj α ∂μ =
        s ^ renyiConj α * ∫ x, min (g x) (n : ℝ) ^ renyiConj α ∂μ by
      rw [← integral_const_mul]
      exact integral_congr_ae (hg_nonneg.mono fun x hgx ↦
        Real.mul_rpow hs_pos.le (le_min hgx (Nat.cast_nonneg n)))] at h_int_gn
    have hmul := mul_le_mul_of_nonneg_right h_int_gn
      (inv_nonneg.mpr (Real.rpow_nonneg hs_pos.le (renyiConj α)))
    rw [mul_comm (s ^ renyiConj α), mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hs_pos _).ne',
      show (s ^ renyiConj α)⁻¹ = (α * K') ^ renyiConj α by
        dsimp only [s]; rw [Real.inv_rpow (mul_pos hα0 hK'_pos).le, inv_inv]] at hmul
    rw [← ofReal_integral_eq_lintegral_ofReal hmin_rpow_int
      (hg_nonneg.mono fun _ hgx ↦ Real.rpow_nonneg (le_min hgx (Nat.cast_nonneg n)) _)]
    exact ENNReal.ofReal_le_ofReal hmul
  have h_lintegral_bound : ∀ K' : ℝ, K < K' →
      ∫⁻ x, ENNReal.ofReal (g x ^ renyiConj α) ∂μ ≤
        ENNReal.ofReal ((renyiConj α) ^ α * (α * K') ^ renyiConj α) := fun K' hKK' ↦ by
    have hae_sup : (fun x ↦ ENNReal.ofReal (g x ^ renyiConj α)) =ᵐ[μ]
        fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (min (g x) (n : ℝ) ^ renyiConj α) :=
      hg_nonneg.mono fun x hgx ↦ le_antisymm
        (let ⟨N, hN⟩ := exists_nat_ge (g x)
         (by rw [min_eq_left hN] : ENNReal.ofReal (g x ^ renyiConj α) ≤
           ENNReal.ofReal (min (g x) (N : ℝ) ^ renyiConj α)).trans
           (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (min (g x) (n : ℝ) ^ renyiConj α)) N))
        (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (le_min hgx (Nat.cast_nonneg n)) (min_le_left _ _) hβ.le))
    rw [lintegral_congr_ae hae_sup, lintegral_iSup'
      (fun n : ℕ ↦ ((hg_meas.min aemeasurable_const).pow_const (renyiConj α)).ennreal_ofReal)
      (hg_nonneg.mono fun x hgx m n hmn ↦ ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow (le_min hgx (Nat.cast_nonneg m))
          (min_le_min_left (g x) (Nat.cast_le.mpr hmn)) hβ.le))]
    exact iSup_le (h_trunc_bound K' hKK')
  have hg_lp : MemLp g (ENNReal.ofReal (renyiConj α)) μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hβ).ne' ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal hβ.le, lintegral_enorm_rpow_eq_ofReal_rpow hβ hg_nonneg]
    exact (h_lintegral_bound (K + 1) (by linarith)).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hg_lp, ?_⟩
  have hnorm_le_for_gt : ∀ K' : ℝ, K < K' →
      (eLpNorm g (ENNReal.ofReal (renyiConj α)) μ).toReal ≤
        (renyiConj α) ^ (renyiConj α - 1)⁻¹ * α * K' := fun K' hKK' ↦ by
    have hK'_pos : 0 < K' := hK_nn.trans_lt hKK'
    have hl_le := h_lintegral_bound K' hKK'
    rw [← lintegral_enorm_rpow_eq_ofReal_rpow hβ hg_nonneg] at hl_le
    have hnorm_enn : eLpNorm g (ENNReal.ofReal (renyiConj α)) μ ≤
        ENNReal.ofReal ((renyiConj α) ^ α * (α * K') ^ renyiConj α) ^ (1 / renyiConj α) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hβ).ne'
        ENNReal.ofReal_ne_top hg_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hβ.le]
      exact ENNReal.rpow_le_rpow hl_le (by positivity)
    refine (ENNReal.toReal_mono (by finiteness) hnorm_enn).trans_eq ?_
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hβ.le,
      ← Real.rpow_mul (mul_pos hα0 hK'_pos).le, one_div, mul_inv_cancel₀ hβ.ne', Real.rpow_one,
      show α * (renyiConj α)⁻¹ = (renyiConj α - 1)⁻¹ by
        rw [renyiConj_sub_one hα, inv_inv, renyiConj_def, inv_div]; field_simp [hα0.ne']]
    ring
  have h_exact : (eLpNorm g (ENNReal.ofReal (renyiConj α)) μ).toReal ≤
      (renyiConj α) ^ (renyiConj α - 1)⁻¹ * α * K :=
    le_of_forall_pos_lt_add fun ε hε ↦ by
      let c_fac := (renyiConj α) ^ (renyiConj α - 1)⁻¹ * α
      have hc_pos : 0 < c_fac := by positivity
      have hstep := hnorm_le_for_gt (K + ε / (2 * c_fac))
        (lt_add_of_pos_right K (div_pos hε (mul_pos zero_lt_two hc_pos)))
      linarith [show (renyiConj α) ^ (renyiConj α - 1)⁻¹ * α * (K + ε / (2 * c_fac)) =
        c_fac * K + ε / 2 by dsimp only [c_fac]; field_simp [hc_pos.ne']]
  have hnorm_le := h_exact.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (rpow_inv_sub_one_lt_exp_one (one_lt_renyiConj hα)).le hα0.le) hK_nn
  have hexp_pos : 0 < Real.exp 1 * α := mul_pos (Real.exp_pos 1) hα0
  have hmul := mul_le_mul_of_nonneg_left hnorm_le (inv_nonneg.mpr hexp_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul] at hmul

/-- **Qualitative characterization for nonnegative $g$**: for $1 < \alpha$ and $\mu$-measurable
$\mu$-a.e. nonnegative $g$ on a probability space, an admissible constant $K$ exists iff
$g \in L^\beta(\mu)$. -/
theorem exists_isHolderDensityConst_iff_memLp_of_ae_nonneg {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (∃ K : ℝ, IsHolderDensityConst α μ g K) ↔ MemLp g (ENNReal.ofReal (renyiConj α)) μ :=
  ⟨fun ⟨_, hK⟩ ↦ (memLp_and_le_of_isHolderDensityConst_of_ae_nonneg hα hg_meas hg_nonneg hK).1,
   fun hg ↦ ⟨_, isHolderDensityConst_toReal_eLpNorm_posPart hα
     (memLp_posPart_of_ae_nonneg hg_nonneg hg)⟩⟩

/-- Direct `ℝ≥0∞` form of the qualitative characterization for $\mu$-a.e. nonnegative $g$. -/
theorem exists_lintegral_le_iff_memLp_of_ae_nonneg {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ f : E → ℝ, IsProbDensity μ f →
      ∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ ≤
        ENNReal.ofReal K * ∫⁻ x, ENNReal.ofReal (f x ^ α) ∂μ) ↔
      MemLp g (ENNReal.ofReal (renyiConj α)) μ := by
  rw [← exists_isHolderDensityConst_iff_memLp_of_ae_nonneg hα hg_meas hg_nonneg]
  refine ⟨fun ⟨K, hK0, hK⟩ ↦ ⟨K, fun f hf _ ↦ ?_⟩, fun ⟨K, hK⟩ ↦ ?_⟩
  · have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x :=
      hf.ae_nonneg.mp (hg_nonneg.mono fun _ hgx hfx ↦ mul_nonneg hfx hgx)
    rw [erealIntegral_of_ae_nonneg hfg_nn, show (K : EReal) = (ENNReal.ofReal K : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hK0], ← EReal.coe_ennreal_mul,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hK f hf
  · have hK0 : 0 ≤ K := hK.nonneg_of_ae_nonneg hg_meas hg_nonneg
    refine ⟨K, hK0, fun f hf ↦ ?_⟩
    have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x :=
      hf.ae_nonneg.mp (hg_nonneg.mono fun _ hgx hfx ↦ mul_nonneg hfx hgx)
    have hineq := hK f hf (hasERealIntegral_of_ae_nonneg (hf.aemeasurable.mul hg_meas) hfg_nn)
    rwa [erealIntegral_of_ae_nonneg hfg_nn, show (K : EReal) = (ENNReal.ofReal K : EReal) by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hK0], ← EReal.coe_ennreal_mul,
      EReal.coe_ennreal_le_coe_ennreal_iff] at hineq

/-- Upper bound for nonnegative $g \in L^\beta(\mu)$: $\|g\|_\beta$ is admissible. -/
theorem isHolderDensityConst_toReal_eLpNorm_of_ae_nonneg {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg : MemLp g (ENNReal.ofReal (renyiConj α)) μ) :
    IsHolderDensityConst α μ g (eLpNorm g (ENNReal.ofReal (renyiConj α)) μ).toReal := by
  rw [← eLpNorm_congr_ae (hg_nonneg.mono fun _ hx ↦ max_eq_left hx)]
  exact isHolderDensityConst_toReal_eLpNorm_posPart hα (memLp_posPart_of_ae_nonneg hg_nonneg hg)

/-- **Two-sided optimal-constant bounds for nonnegative $g \in L^\beta(\mu)$**:
$(e \alpha)^{-1} \|g\|_\beta \le \inf K \le \|g\|_\beta$. -/
theorem sInf_isHolderDensityConst_bounds_of_ae_nonneg {μ : Measure E} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 1 < α) {g : E → ℝ} (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg : MemLp g (ENNReal.ofReal (renyiConj α)) μ) :
    {K : ℝ | IsHolderDensityConst α μ g K}.Nonempty ∧
      BddBelow {K : ℝ | IsHolderDensityConst α μ g K} ∧
      (Real.exp 1 * α)⁻¹ * (eLpNorm g (ENNReal.ofReal (renyiConj α)) μ).toReal ≤
        sInf {K : ℝ | IsHolderDensityConst α μ g K} ∧
      sInf {K : ℝ | IsHolderDensityConst α μ g K} ≤
        (eLpNorm g (ENNReal.ofReal (renyiConj α)) μ).toReal := by
  have hmem_upper := isHolderDensityConst_toReal_eLpNorm_of_ae_nonneg hα hg_nonneg hg
  have hlow : ∀ K ∈ {K : ℝ | IsHolderDensityConst α μ g K},
      (Real.exp 1 * α)⁻¹ * (eLpNorm g (ENNReal.ofReal (renyiConj α)) μ).toReal ≤ K :=
    fun _ hK ↦
      (memLp_and_le_of_isHolderDensityConst_of_ae_nonneg hα hg.aemeasurable hg_nonneg hK).2
  exact ⟨⟨_, hmem_upper⟩, ⟨_, hlow⟩, le_csInf ⟨_, hmem_upper⟩ hlow, csInf_le ⟨_, hlow⟩ hmem_upper⟩

end HolderDensityInequality

end Papers.arxiv_2510_26002
