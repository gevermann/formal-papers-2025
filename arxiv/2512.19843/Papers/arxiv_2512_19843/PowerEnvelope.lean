module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Ketz, Adam McCloskey, Jan Scherer,
   "Numerical Analysis of Test Optimality", arXiv:2512.19843 (v1),
   https://arxiv.org/abs/2512.19843v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.Probability.Decision.WeakStarCompact
public import Papers.arxiv_2512_19843.MinimaxSetup

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Minimax Power-Bound Equivalence, Inner-Loop Duality, and Power Envelope (`arXiv:2512.19843v1`)

Formalizes Section 3.3 (`thm:WAP-max power bound equivalence`, `thm:N-P test power envelope`) and
Appendix A.2 (`existence_minimax_test`, `minimax_theorem`, `pot_power_fun_inner_loop_new`) of
Ketz, McCloskey, and Scherer (2025), *"Numerical Analysis of Test Optimality"*.

## Formalization Notes

None.
-/

public noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology
namespace Papers.arxiv_2512_19843
open ProbabilityTheory

/-! ### Private Bridges to `WeakStarCompact`, `Lp ℝ 1 ν`, and Tonelli/Fubini -/

section BridgePrivate
variable {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
private def densityToLp {g : Y → ℝ} (hg : Integrable g ν) : Lp ℝ 1 ν :=
  (memLp_one_iff_integrable.mpr hg).toLp g
private lemma coeFn_densityToLp {g : Y → ℝ} (hg : Integrable g ν) :
    (densityToLp hg : Y → ℝ) =ᵐ[ν] g := (memLp_one_iff_integrable.mpr hg).coeFn_toLp
private lemma integral_mul_densityToLp {φ g : Y → ℝ} (hg : Integrable g ν) :
    ∫ y, φ y * (densityToLp hg) y ∂ν = ∫ y, φ y * g y ∂ν :=
  integral_congr_ae <| (coeFn_densityToLp hg).mono fun y hy ↦ by dsimp; rw [hy]
private def nullDensitySet (ν : Measure Y) (f : Θ → Y → ℝ) (Θ₀ : Set Θ) : Set (Lp ℝ 1 ν) :=
  {h | ∃ θ ∈ Θ₀, ∃ hθ : Integrable (f θ) ν, h = densityToLp hθ}
private lemma toWeakTest_densityToLp [SigmaFinite ν] {φ g : Y → ℝ} (hφ : IsRandomizedTest φ)
    (hg : Integrable g ν) : toWeakTest ν hφ (densityToLp hg) = ∫ y, φ y * g y ∂ν :=
  toWeakTest_toLp _ hg
private lemma toWeakTest_mem_weakLevelTestSet [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ}
    {α : ℝ} {φ : Y → ℝ} (hφ : φ ∈ levelTestSet ν f Θ₀ α) : toWeakTest ν
      (isRandomizedTest_of_mem_testSet (mem_levelTestSet_iff.mp hφ).1) ∈ weakLevelTestSet ν
      (nullDensitySet ν f Θ₀) α := (mem_weakLevelTestSet_iff).mpr ⟨toWeakTest_mem_weakTestSet ν _,
  fun _ ⟨θ, hθ, hI, h⟩ ↦ by rw [h, toWeakTest_densityToLp _ hI, ← rejectionProb_def]; exact
    (mem_levelTestSet_iff.mp hφ).2 θ hθ⟩
private lemma exists_levelTest_of_mem_weakLevelTestSet [SigmaFinite ν] {f : Θ → Y → ℝ}
    {Θ₀ : Set Θ} {α : ℝ} {T : WeakDual ℝ (Lp ℝ 1 ν)} (hT : T ∈ weakLevelTestSet ν
      (nullDensitySet ν f Θ₀) α) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) : ∃ φ ∈ levelTestSet ν f Θ₀
      α, ∀ {g : Y → ℝ} (hg : Integrable g ν), T (densityToLp hg) = ∫ y, φ y * g y ∂ν := by
  have hT' := mem_weakLevelTestSet_iff.mp hT
  obtain ⟨φ, hφ_r, hT_eq⟩ := exists_isRandomizedTest_of_mem_weakTestSet hT'.1
  have hTd {g : Y → ℝ} (hg : Integrable g ν) := (hT_eq _).trans (integral_mul_densityToLp hg)
  exact ⟨φ, (mem_levelTestSet_iff).mpr ⟨mem_testSet_iff.mpr (isRandomizedTest_iff.mp hφ_r),
    fun θ hθ ↦ by rw [rejectionProb_def, ← hTd (hf₀ θ hθ)]; exact hT'.2 _ ⟨θ, hθ, _, rfl⟩⟩, hTd⟩
private lemma image_weakLevelTestSet_eq [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ}
    (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) {F : WeakDual ℝ (Lp ℝ 1 ν) → ℝ} {G : (Y → ℝ) → ℝ}
    (hFG : ∀ {T : WeakDual ℝ (Lp ℝ 1 ν)} {φ : Y → ℝ}, φ ∈ testSet Y → (∀ {g : Y → ℝ}
      (hg : Integrable g ν), T (densityToLp hg) = ∫ y, φ y * g y ∂ν) → F T = G φ) :
    F '' weakLevelTestSet ν (nullDensitySet ν f Θ₀) α = G '' levelTestSet ν f Θ₀ α := by
  ext _; constructor <;> rintro ⟨_, h, rfl⟩
  · obtain ⟨φ, hφ, h'⟩ := exists_levelTest_of_mem_weakLevelTestSet h hf₀
    exact ⟨φ, hφ, (hFG (mem_levelTestSet_iff.mp hφ).1 h').symm⟩
  · exact ⟨_, toWeakTest_mem_weakLevelTestSet h, hFG (mem_levelTestSet_iff.mp h).1 fun hg ↦
      toWeakTest_densityToLp _ hg⟩
private lemma integral_sub_mul {φ₁ φ₂ g : Y → ℝ} (h₁ : φ₁ ∈ testSet Y) (h₂ : φ₂ ∈ testSet Y)
    (hg : Integrable g ν) : ∫ y, (φ₁ y - φ₂ y) * g y ∂ν = (∫ y, φ₁ y * g y ∂ν) - ∫ y, φ₂ y * g y
      ∂ν := (funext fun y ↦ (sub_mul (φ₁ y) (φ₂ y) (g y)).symm) ▸
  integral_sub (integrable_mul_of_mem_testSet h₁ hg) (integrable_mul_of_mem_testSet h₂ hg)
private lemma integral_mul_sub {φ g₁ g₂ : Y → ℝ} (hφ : φ ∈ testSet Y) (h₁ : Integrable g₁ ν)
    (h₂ : Integrable g₂ ν) : ∫ y, φ y * (g₁ y - g₂ y) ∂ν = (∫ y, φ y * g₁ y ∂ν) - ∫ y, φ y * g₂ y
      ∂ν := (funext fun y ↦ (mul_sub (φ y) (g₁ y) (g₂ y)).symm) ▸
  integral_sub (integrable_mul_of_mem_testSet hφ h₁) (integrable_mul_of_mem_testSet hφ h₂)
private lemma norm_sub_le_two_of_mem_testSet {φ₁ φ₂ : Y → ℝ} (h₁ : φ₁ ∈ testSet Y)
    (h₂ : φ₂ ∈ testSet Y) (y : Y) : ‖φ₁ y - φ₂ y‖ ≤ 2 := (norm_sub_le _ _).trans <| by
  linarith [norm_le_one_of_mem_testSet h₁ y, norm_le_one_of_mem_testSet h₂ y]
private lemma abs_integral_mul_le {φ g : Y → ℝ} (hφ : φ ∈ testSet Y) (hg : Integrable g ν) :
    |∫ y, φ y * g y ∂ν| ≤ ∫ y, |g y| ∂ν := (Real.norm_eq_abs _).symm ▸
  (norm_integral_le_integral_norm _).trans (integral_mono (integrable_mul_of_mem_testSet hφ
    hg).norm hg.norm fun y ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_of_le_one_left (abs_nonneg (g y))
        (by simpa [Real.norm_eq_abs] using norm_le_one_of_mem_testSet hφ y))
private lemma bddAbove_powerDiff_levelTestSet (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ)
    {φ_ah g : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y) (hg : Integrable g ν) : BddAbove ((fun φ ↦
      ∫ y, (φ y - φ_ah y) * g y ∂ν) '' levelTestSet ν f Θ₀ α) := ⟨∫ y, |g y| ∂ν + |∫ y, φ_ah y *
    g y ∂ν|, fun _ ⟨φ, hφ, h⟩ ↦ h ▸ by
  have h1 := (mem_levelTestSet_iff.mp hφ).1; dsimp only; rw [integral_sub_mul h1 hφ_ah hg]
  linarith [(abs_le.mp (abs_integral_mul_le h1 hg)).2, neg_le_abs (∫ y, φ_ah y * g y ∂ν)]⟩
private lemma bddAbove_discreteWapDiff {M₁ : ℕ} (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ)
    (θ₁ : Fin M₁ → Θ) {φ_ah : Y → ℝ} (ω : Fin M₁ → ℝ) (hφ_ah : φ_ah ∈ testSet Y)
    (hf₁ : ∀ j, Integrable (f (θ₁ j)) ν) :
    BddAbove (discreteWapDiff ν f θ₁ φ_ah ω '' levelTestSet ν f Θ₀ α) :=
  ⟨∑ j, |ω j| * (∫ y, |f (θ₁ j) y| ∂ν + |rejectionProb ν f φ_ah (θ₁ j)|), fun _ ⟨φ, hφ, h⟩ ↦ by
    rw [← h, discreteWapDiff_def]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 := (mem_levelTestSet_iff.mp hφ).1; have ha := abs_integral_mul_le h1 (hf₁ j)
    rw [← rejectionProb_def] at ha; rw [powerDiff_eq_rejectionProb_sub hφ_ah h1 (hf₁ j)]
    exact (le_abs_self _).trans <| (abs_mul _ _).le.trans <| mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add ha le_rfl)) (abs_nonneg _)⟩
end BridgePrivate
private lemma integrable_of_integral_eq_one {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g : Y → ℝ} (h : ∫ y, g y ∂ν = 1) : Integrable g ν :=
  by_contra fun hn ↦ by linarith [integral_undef hn]
private lemma coe_csSup_le_of_forall_coe_le {S : Set ℝ} {u : EReal} (hS : S.Nonempty)
    (h : ∀ x ∈ S, (x : EReal) ≤ u) : ((sSup S : ℝ) : EReal) ≤ u := by
  induction u using EReal.rec with
  | bot => exact absurd (h _ hS.some_mem) (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe _ => exact EReal.coe_le_coe_iff.mpr (csSup_le hS fun x hx ↦ EReal.coe_le_coe_iff.mp
      (h x hx))
/-- Tonelli/Fubini integrability for jointly measurable probability densities
$(f_\theta)_{\theta}$ against any finite measure $\Lambda$ on $\Theta$. -/
theorem integrable_uncurry_of_probDensity {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} [SigmaFinite ν] (Λ : Measure Θ) [IsFiniteMeasure Λ] {f : Θ → Y → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nonneg : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1) : Integrable (Function.uncurry f) (Λ.prod ν) := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hf_meas.aestronglyMeasurable.eNorm]
  have hi (θ : Θ) : ∫⁻ y, ENNReal.ofReal (f θ y) ∂ν = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one (hf_one θ))
      (Eventually.of_forall (hf_nonneg θ)), hf_one θ, ENNReal.ofReal_one]
  simp_rw [Function.uncurry_apply_pair, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg _ _),
    hi, lintegral_const, one_mul]; exact measure_lt_top Λ _
/-- Measurability of the mixture density `mixDensity f Λ` under joint measurability of `f`. -/
theorem measurable_mixDensity_of_probDensity {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (Λ : Measure Θ) [SFinite Λ] {f : Θ → Y → ℝ} (hf_meas : Measurable (Function.uncurry f)) :
    Measurable (mixDensity f Λ) := (funext (mixDensity_def f Λ) : mixDensity f Λ = fun y ↦
      ∫ θ, f θ y ∂Λ) ▸ hf_meas.stronglyMeasurable.integral_prod_left.measurable
/-- Integrability of the mixture density `mixDensity f Λ` under joint measurability and unit
integral normalization of `f`. -/
theorem integrable_mixDensity_of_probDensity {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} [SigmaFinite ν] (Λ : Measure Θ) [IsFiniteMeasure Λ] {f : Θ → Y → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nonneg : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1) : Integrable (mixDensity f Λ) ν :=
  (funext (mixDensity_def f Λ) : mixDensity f Λ = fun y ↦ ∫ θ, Function.uncurry f (θ, y) ∂Λ) ▸
    Integrable.integral_prod_right (integrable_uncurry_of_probDensity Λ hf_meas hf_nonneg hf_one)
section ProbMixPrivate
variable {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] {ν : Measure Y} [SigmaFinite ν]
  (Λ : Measure Θ) [IsFiniteMeasure Λ] {f : Θ → Y → ℝ} (hf_m : Measurable (Function.uncurry f))
  (hf_nn : ∀ θ y, 0 ≤ f θ y) (hf_1 : ∀ θ, ∫ y, f θ y ∂ν = 1)
include hf_m hf_nn hf_1
private lemma integrable_prod_mul_test {ψ : Y → ℝ} (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ y, ‖ψ y‖ ≤ C) : Integrable (fun p : Θ × Y ↦ ψ p.2 * Function.uncurry f p)
      (Λ.prod ν) := (integrable_uncurry_of_probDensity Λ hf_m hf_nn hf_1).bdd_mul
  (hψ.comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun p ↦ hC p.2)
private lemma integral_mul_mixDensity {ψ : Y → ℝ} (hψ : Measurable ψ) {C : ℝ}
    (hC : ∀ y, ‖ψ y‖ ≤ C) : (∫ θ, (∫ y, ψ y * f θ y ∂ν) ∂Λ) = ∫ y, ψ y * mixDensity f Λ y ∂ν := by
  rw [integral_integral_swap (integrable_prod_mul_test Λ hf_m hf_nn hf_1 hψ hC)]
  simp_rw [mixDensity_def, ← integral_const_mul]
private lemma integrable_rejectionProb_of_finiteMeasure {φ : Y → ℝ} (hφ : φ ∈ testSet Y) :
    Integrable (fun θ ↦ rejectionProb ν f φ θ) Λ := by simpa only [rejectionProb_def,
  Function.uncurry_apply_pair] using (integrable_prod_mul_test Λ hf_m hf_nn hf_1
    (measurable_of_mem_testSet hφ) (norm_le_one_of_mem_testSet hφ)).integral_prod_left
private lemma integral_rejectionProb_eq_integral_mixDensity {φ : Y → ℝ} (hφ : φ ∈ testSet Y) :
    (∫ θ, rejectionProb ν f φ θ ∂Λ) = ∫ y, φ y * mixDensity f Λ y ∂ν := by
  simpa only [rejectionProb_def] using integral_mul_mixDensity Λ hf_m hf_nn hf_1
    (measurable_of_mem_testSet hφ) (norm_le_one_of_mem_testSet hφ)
end ProbMixPrivate

/-! ### Appendix A.2, Lemma 1: Existence of Maximin Optimal Tests -/

private lemma exists_max_sInf_levelTestSet {Y Θ ι : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah : Y → ℝ} (hα : 0 ≤ α)
    (hφ_ah : φ_ah ∈ testSet Y) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) [Nonempty ι] (θ₁ : ι → Θ)
    (hf₁ : ∀ i, Integrable (f (θ₁ i)) ν) (hbdd : ∀ φ ∈ levelTestSet ν f Θ₀ α, BddBelow ((fun i ↦
      powerDiff ν f φ_ah φ (θ₁ i)) '' Set.univ)) : ∃ φS ∈ levelTestSet ν f Θ₀ α, sInf ((fun i ↦
      powerDiff ν f φ_ah φS (θ₁ i)) '' Set.univ) = sSup ((fun φ ↦ sInf ((fun i ↦ powerDiff ν f
      φ_ah φ (θ₁ i)) '' Set.univ)) '' levelTestSet ν f Θ₀ α) := by
  let h₁ i := densityToLp (hf₁ i); let i₀ := Classical.arbitrary ι; let c i := rejectionProb ν f
    φ_ah (θ₁ i)
  have h_rw {φ} (hφ : φ ∈ testSet Y) : (fun i ↦ ∫ y, φ y * f (θ₁ i) y ∂ν - c i) = fun i ↦
      powerDiff ν f φ_ah φ (θ₁ i) := funext fun i ↦ by
    rw [← rejectionProb_def, ← powerDiff_eq_rejectionProb_sub hφ_ah hφ (hf₁ i)]
  obtain ⟨φS, hφS_r, hφS_le, hφS_max⟩ := exists_isRandomizedTest_max_sInf_weakLevelTestSet
    ⟨0, zero_mem_weakLevelTestSet ν (nullDensitySet ν f Θ₀) hα⟩ Set.univ_nonempty h₁ c fun T hT ↦
      let ⟨φ, hφ_m, hφ_eq⟩ := exists_levelTest_of_mem_weakLevelTestSet hT hf₀
      (funext fun i ↦ by rw [hφ_eq (hf₁ i)] : (fun i ↦ T (h₁ i) - c i) = _) ▸
        (h_rw (mem_levelTestSet_iff.mp hφ_m).1 ▸ hbdd φ hφ_m)
  have hφS_t : φS ∈ testSet Y := mem_testSet_iff.mpr (isRandomizedTest_iff.mp hφS_r)
  have hφS_l : φS ∈ levelTestSet ν f Θ₀ α := (mem_levelTestSet_iff).mpr ⟨hφS_t, fun θ hθ ↦ by
    rw [rejectionProb_def, ← integral_mul_densityToLp (hf₀ θ hθ)]
    exact hφS_le _ ⟨θ, hθ, hf₀ θ hθ, rfl⟩⟩
  refine ⟨φS, hφS_l, le_antisymm (le_csSup ⟨∫ y, |f (θ₁ i₀) y| ∂ν + |c i₀|, ?_⟩ ⟨φS, hφS_l, rfl⟩)
    (csSup_le ((nonempty_levelTestSet ν f Θ₀ hα).image _) ?_)⟩
  · rintro _ ⟨φ, hφ, rfl⟩; have h1 := (mem_levelTestSet_iff.mp hφ).1; dsimp only; rw [← h_rw h1]
    have := h_rw h1 ▸ csInf_le (hbdd φ hφ) ⟨i₀, Set.mem_univ _, rfl⟩; dsimp only at this
    linarith [(abs_le.mp (abs_integral_mul_le h1 (hf₁ i₀))).2, neg_le_abs (c i₀)]
  · rintro _ ⟨φ, hφ, rfl⟩; dsimp only; rw [← h_rw hφS_t, ← h_rw (mem_levelTestSet_iff.mp hφ).1]
    have hφ' := mem_levelTestSet_iff.mp hφ
    simpa only [h₁, integral_mul_densityToLp] using hφS_max φ (isRandomizedTest_of_mem_testSet
      hφ'.1) fun _ ⟨θ, hθ, hI, h1⟩ ↦ by
        rw [h1, integral_mul_densityToLp hI, ← rejectionProb_def]; exact hφ'.2 θ hθ
/-- **Appendix A.2, Lemma 1** (`existence_minimax_test`, `TestOpt.tex:1181-1187`): for any
$\sigma$-finite $\nu$, nonempty $\Theta_1$, $\alpha \in [0, 1]$, $\varphi_{ah} \in \Phi$,
integrable null densities, and alternative probability densities, $\Phi_\alpha$ attains its
maximin power difference. -/
theorem existence_minimax_test {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    {f : Θ → Y → ℝ} {Θ₀ Θ₁ : Set Θ} {α : ℝ} {φ_ah : Y → ℝ} (hΘ₁ : Θ₁.Nonempty) (hα : α ∈ Set.Icc
      0 1) (hφ_ah : φ_ah ∈ testSet Y) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf₁ : ∀ θ ∈ Θ₁,
      Integrable (f θ) ν ∧ (∀ᵐ y ∂ν, 0 ≤ f θ y) ∧ ∫ y, f θ y ∂ν = 1) : ∃ φStar ∈ levelTestSet ν f
      Θ₀ α, sInf ((fun θ ↦ powerDiff ν f φ_ah φStar θ) '' Θ₁) = sSup ((fun φ ↦ sInf ((fun θ ↦
      powerDiff ν f φ_ah φ θ) '' Θ₁)) '' levelTestSet ν f Θ₀ α) := by
  have : Nonempty Θ₁ := ⟨⟨hΘ₁.some, hΘ₁.some_mem⟩⟩
  have h_eq (φ : Y → ℝ) : (fun θ : Θ₁ ↦ powerDiff ν f φ_ah φ θ.1) '' Set.univ = (fun θ ↦ powerDiff
      ν f φ_ah φ θ) '' Θ₁ := Set.ext fun _ ↦ by simp
  obtain ⟨φS, hφS_l, hmax⟩ := exists_max_sInf_levelTestSet hα.1 hφ_ah hf₀ Subtype.val
    (fun θ : Θ₁ ↦ (hf₁ θ.1 θ.2).1) fun φ hφ ↦ (h_eq φ).symm ▸ ⟨-1, fun _ ⟨θ, hθ, h⟩ ↦ h ▸
      (abs_le.mp (abs_powerDiff_le_one hφ_ah (mem_levelTestSet_iff.mp hφ).1 (hf₁ θ hθ).2.1
        (hf₁ θ hθ).1 (hf₁ θ hθ).2.2)).1⟩
  simp_rw [h_eq] at hmax; exact ⟨φS, hφS_l, hmax⟩
/-- **Finite-discretized corollary of Lemma 1**: for $M_1 > 0$, $\alpha \ge 0$, $\varphi_{ah} \in
\Phi$, and integrable densities on $\Theta_0$ and $\{\theta_{1,j}\}$, $\Phi^*$ is nonempty. -/
theorem nonempty_maximinTestSet {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah : Y → ℝ} (hα : 0 ≤ α) (hφ_ah : φ_ah ∈ testSet Y) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν)
    (hf₁ : ∀ j, Integrable (f (θ₁ j)) ν) : (maximinTestSet ν f Θ₀ α θ₁ φ_ah).Nonempty := by
  obtain ⟨φS, hφS_l, hmax⟩ := exists_max_sInf_levelTestSet hα hφ_ah hf₀ θ₁ hf₁ fun _ _ ↦
    (Set.finite_univ.image _).bddBelow
  have h_min (φ : Y → ℝ) : sInf ((fun j ↦ powerDiff ν f φ_ah φ (θ₁ j)) '' Set.univ) =
      minPowerDiff ν f θ₁ φ_ah φ := by
    rw [minPowerDiff_def]; obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ powerDiff ν f φ_ah φ (θ₁ j))
    exact le_antisymm (hj₀ ▸ csInf_le (Set.finite_univ.image _).bddBelow ⟨j₀, Set.mem_univ _, rfl⟩)
      (le_csInf (Set.univ_nonempty.image _) fun _ ⟨j, _, h⟩ ↦ h ▸ Finset.inf'_le _ (Finset.mem_univ
        j))
  simp_rw [h_min] at hmax; exact ⟨φS, (mem_maximinTestSet_iff).mpr ⟨hφS_l, hmax⟩⟩

/-! ### Appendix A.2, Lemma 2: Discrete and Measure-Valued Minimax Theorems -/

section Lemma2
open GameTheory
/-- **Appendix A.2, Lemma 2 (discrete simplex $\Delta_{M_1}$)** (`minimax_theorem`,
`TestOpt.tex:1219-1226`): for $M_1 > 0$, $\sigma$-finite $\nu$, $\alpha \ge 0$,
$\varphi_{ah} \in \Phi$, and integrable densities, maximin over $\Phi_\alpha$ equals minimax over
$\Delta_{M_1}$. -/
theorem discrete_minimax_powerDiff {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah : Y → ℝ} (hα : 0 ≤ α) (hφ_ah : φ_ah ∈ testSet Y) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν)
    (hf₁ : ∀ j, Integrable (f (θ₁ j)) ν) : sSup ((fun φ ↦ sInf ((fun ω ↦ discreteWapDiff ν f θ₁
      φ_ah ω φ) '' unitSimplex M₁)) '' levelTestSet ν f Θ₀ α) = sInf (outerObj ν f Θ₀ α θ₁ φ_ah ''
      unitSimplex M₁) := by
  let H₀ := nullDensitySet ν f Θ₀; let X := Optimization.stdSimplex (Fin M₁)
  let W := weakLevelTestSet ν H₀ α; let f₁Lp j := densityToLp (hf₁ j)
  let c j := rejectionProb ν f φ_ah (θ₁ j); let L (x : EuclideanSpace ℝ (Fin M₁))
    (T : WeakDual ℝ (Lp ℝ 1 ν)) : ℝ := ∑ j, x j * (T (f₁Lp j) - c j)
  have hcx : ∀ T ∈ W, ContinuousOn (fun x ↦ L x T) X := fun _ _ ↦ (continuous_finsetSum Finset.univ
    fun j _ ↦ (PiLp.continuous_apply 2 (fun _ : Fin M₁ ↦ ℝ) j).mul continuous_const).continuousOn
  have hmm := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn (L := L)
    Optimization.stdSimplex_nonempty ⟨0, zero_mem_weakLevelTestSet ν H₀ hα⟩
    (isCompact_weakLevelTestSet ν H₀ α) (fun T hT ↦ (Optimization.isCompact_stdSimplex
      |>.image_of_continuousOn (hcx T hT)).bddBelow) hcx (fun _ _ ↦ ⟨Optimization.convex_stdSimplex,
      fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by simp only [L, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]⟩) (fun _ _ ↦
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ((WeakDual.eval_continuous
        (f₁Lp j)).sub continuous_const)).continuousOn) (fun x _ ↦ ⟨convex_weakLevelTestSet ν H₀ α,
      fun T₁ _ T₂ _ a b _ _ hab ↦ le_of_eq <| by
        change a * (∑ j, x.ofLp j * (T₁ (f₁Lp j) - c j)) + b * (∑ j, x.ofLp j * (T₂ (f₁Lp j) -
          c j)) = ∑ j, x.ofLp j * (a * T₁ (f₁Lp j) + b * T₂ (f₁Lp j) - c j)
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by linear_combination (-(x.ofLp j * c j)) * hab⟩)
  have h_eval {T : WeakDual ℝ (Lp ℝ 1 ν)} {φ : Y → ℝ} (hT : ∀ {g : Y → ℝ} (hg : Integrable g ν),
      T (densityToLp hg) = ∫ y, φ y * g y ∂ν) (hφ : φ ∈ testSet Y) (x) : L x T =
      discreteWapDiff ν f θ₁ φ_ah (WithLp.ofLp x) φ := by
    rw [discreteWapDiff_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hT (hf₁ j), ← rejectionProb_def, ← powerDiff_eq_rejectionProb_sub hφ_ah hφ (hf₁ j)]
  have h_img {F : EuclideanSpace ℝ (Fin M₁) → ℝ} {G : (Fin M₁ → ℝ) → ℝ}
      (hFG : ∀ x, F x = G (WithLp.ofLp x)) : F '' X = G '' unitSimplex M₁ := Set.ext fun _ ↦
    ⟨fun ⟨x, hx, h⟩ ↦ ⟨_, ofLp_mem_unitSimplex_iff.mpr hx, h ▸ (hFG x).symm⟩, fun ⟨ω, hω, h⟩ ↦
      ⟨toEuclideanSimplex M₁ ω, mem_optimizationStdSimplex_iff.mpr hω, h ▸ by
        rw [hFG, ofLp_toEuclideanSimplex]⟩⟩
  rw [show sSup ((fun φ ↦ sInf ((fun ω ↦ discreteWapDiff ν f θ₁ φ_ah ω φ) '' unitSimplex M₁)) ''
      levelTestSet ν f Θ₀ α) = maximinValue X W L from (maximinValue_def X W L).symm ▸ (congrArg
      sSup (image_weakLevelTestSet_eq hf₀ fun hφ hT ↦ congrArg sInf (h_img (h_eval hT hφ)))).symm,
    show sInf (outerObj ν f Θ₀ α θ₁ φ_ah '' unitSimplex M₁) = minimaxValue X W L from
      (minimaxValue_def X W L).symm ▸ (congrArg sInf (h_img fun x ↦ by
        rw [outerObj_def, image_weakLevelTestSet_eq hf₀ fun hφ hT ↦ h_eval hT hφ x])).symm, hmm]
/-- **Appendix A.2, Lemma 2 (general probability measures $\Delta(\Theta_1)$)**
(`minimax_theorem`, `TestOpt.tex:1219-1226`): for jointly measurable densities $f_\theta$ relative
to $\sigma$-finite $\nu$, $\alpha \ge 0$, $\varphi_{ah} \in \Phi$, and measurable nonempty
$\Theta_1$, maximin over $\Phi_\alpha$ equals minimax over probability measures on $\Theta_1$. -/
theorem measure_minimax_powerDiff {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ Θ₁ : Set Θ} {α : ℝ} {φ_ah : Y → ℝ}
    (hα : 0 ≤ α) (hΘ₁_ne : Θ₁.Nonempty) (hΘ₁_meas : MeasurableSet Θ₁) (hφ_ah : φ_ah ∈ testSet Y)
    (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf_meas : Measurable (Function.uncurry fun θ y ↦ f θ y))
    (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1) :
    let Δ₁ : Set (Measure Θ) := {Ω | IsProbabilityMeasure Ω ∧ Ω Θ₁ᶜ = 0}
    sSup ((fun φ ↦ sInf ((fun Ω ↦ ∫ θ, powerDiff ν f φ_ah φ θ ∂Ω) '' Δ₁)) '' levelTestSet ν f
      Θ₀ α) = sInf ((fun Ω ↦ sSup ((fun φ ↦ ∫ θ, powerDiff ν f φ_ah φ θ ∂Ω) ''
      levelTestSet ν f Θ₀ α)) '' Δ₁) := by
  intro Δ₁; let H₀ := nullDensitySet ν f Θ₀; let W := weakLevelTestSet ν H₀ α
  let X : Set (Lp ℝ 1 ν) := {h | ∃ Ω ∈ Δ₁, ∃ hi : Integrable (mixDensity f Ω) ν,
    h = densityToLp hi}
  have hmixInt (Ω) (hΩ : Ω ∈ Δ₁) := have := hΩ.1; integrable_mixDensity_of_probDensity Ω hf_meas
    hf_nonneg hf_one
  have hdirac : Measure.dirac hΘ₁_ne.some ∈ Δ₁ := ⟨inferInstance, by
    rw [Measure.dirac_apply' _ hΘ₁_meas.compl]; simp [hΘ₁_ne.some_mem]⟩
  have hX_conv : Convex ℝ X := fun _ ⟨Ω₁, hΩ₁, h₁, hE₁⟩ _ ⟨Ω₂, hΩ₂, h₂, hE₂⟩ a b ha hb hab ↦ by
    have := hΩ₁.1; have := hΩ₂.1; let Ω := ENNReal.ofReal a • Ω₁ + ENNReal.ofReal b • Ω₂
    have hΩ : Ω ∈ Δ₁ := ⟨⟨by simp only [Ω, add_apply, smul_apply, smul_eq_mul, measure_univ,
      mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩, by simp [Ω, hΩ₁.2, hΩ₂.2]⟩
    refine ⟨Ω, hΩ, hmixInt Ω hΩ, ?_⟩
    rw [hE₁, hE₂, densityToLp, densityToLp, densityToLp, ← MemLp.toLp_const_smul,
      ← MemLp.toLp_const_smul, ← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(integrable_uncurry_of_probDensity Ω₁ hf_meas hf_nonneg hf_one).prod_left_ae,
      (integrable_uncurry_of_probDensity Ω₂ hf_meas hf_nonneg hf_one).prod_left_ae] with y i₁ i₂
    simp only [Function.uncurry_apply_pair] at i₁ i₂; simp only [Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mixDensity_def, Ω, integral_add_measure (i₁.smul_measure ENNReal.ofReal_ne_top)
      (i₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb]
  let T_ah := toWeakTest ν (isRandomizedTest_of_mem_testSet hφ_ah)
  let L (h : Lp ℝ 1 ν) (T : WeakDual ℝ (Lp ℝ 1 ν)) : ℝ := T h - T_ah h
  have h_eval_L {T : WeakDual ℝ (Lp ℝ 1 ν)} {φ : Y → ℝ} (hT : ∀ {g : Y → ℝ} (hg : Integrable g ν),
      T (densityToLp hg) = ∫ y, φ y * g y ∂ν) (hφ : φ ∈ testSet Y) {Ω : Measure Θ} (hΩ : Ω ∈ Δ₁)
      (hi : Integrable (mixDensity f Ω) ν) : L (densityToLp hi) T = ∫ θ, powerDiff ν f φ_ah φ θ
      ∂Ω := by
    have := hΩ.1; dsimp only [L]; rw [hT hi, toWeakTest_densityToLp _ hi, ← integral_sub_mul hφ
      hφ_ah hi]
    symm; simpa only [powerDiff_def] using integral_mul_mixDensity Ω hf_meas hf_nonneg hf_one
      (ψ := fun y ↦ φ y - φ_ah y) ((measurable_of_mem_testSet hφ).sub
        (measurable_of_mem_testSet hφ_ah)) (norm_sub_le_two_of_mem_testSet hφ hφ_ah)
  have hbdd_below : ∀ T ∈ W, BddBelow ((fun h ↦ L h T) '' X) := by
    rintro T hT; obtain ⟨φ, hφ_m, hφ_eq⟩ := exists_levelTest_of_mem_weakLevelTestSet hT hf₀
    refine ⟨-1, ?_⟩; rintro _ ⟨_, ⟨Ω, hΩ, hi, rfl⟩, rfl⟩
    have := hΩ.1; have h1 := (mem_levelTestSet_iff.mp hφ_m).1; dsimp only
    rw [h_eval_L hφ_eq h1 hΩ hi]
    exact le_trans (by simp) (integral_mono (integrable_const _) (by simpa only [powerDiff_def,
      Function.uncurry_apply_pair] using (integrable_prod_mul_test Ω hf_meas hf_nonneg hf_one
        (ψ := fun y ↦ φ y - φ_ah y) ((measurable_of_mem_testSet h1).sub
          (measurable_of_mem_testSet hφ_ah)) (norm_sub_le_two_of_mem_testSet h1
        hφ_ah)).integral_prod_left : Integrable (fun θ ↦ powerDiff ν f φ_ah φ θ) Ω) fun θ ↦
      (abs_le.mp (abs_powerDiff_le_one hφ_ah h1 (Eventually.of_forall (hf_nonneg θ))
        (integrable_of_integral_eq_one (hf_one θ)) (hf_one θ))).1)
  have hmm := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn (L := L)
    (⟨_, _, hdirac, hmixInt _ hdirac, rfl⟩ : X.Nonempty) ⟨0, zero_mem_weakLevelTestSet ν H₀ hα⟩
    (isCompact_weakLevelTestSet ν H₀ α) hbdd_below (fun T _ ↦ (T.continuous.sub
      T_ah.continuous).continuousOn) (fun T _ ↦ ⟨hX_conv, fun _ _ _ _ _ _ _ _ _ ↦ le_of_eq <| by
        dsimp only [L]; simp only [map_add, map_smul, smul_eq_mul]; ring⟩) (fun h _ ↦
      ((WeakDual.eval_continuous h).sub continuous_const).continuousOn) (fun h _ ↦
      ⟨convex_weakLevelTestSet ν H₀ α, fun T₁ _ T₂ _ a b _ _ hab ↦ le_of_eq <| by
        change a * (T₁ h - T_ah h) + b * (T₂ h - T_ah h) = a * T₁ h + b * T₂ h - T_ah h
        linear_combination -(T_ah h) * hab⟩)
  have h_imgX {F : Lp ℝ 1 ν → ℝ} {G : Measure Θ → ℝ} (hFG : ∀ {Ω} (hΩ : Ω ∈ Δ₁)
      (hi : Integrable (mixDensity f Ω) ν), F (densityToLp hi) = G Ω) : F '' X = G '' Δ₁ :=
    Set.ext fun _ ↦ ⟨fun ⟨_, ⟨Ω, hΩ, hi, rfl⟩, h⟩ ↦ ⟨Ω, hΩ, h ▸ (hFG hΩ hi).symm⟩,
      fun ⟨Ω, hΩ, h⟩ ↦ ⟨_, ⟨Ω, hΩ, hmixInt Ω hΩ, rfl⟩, h ▸ hFG hΩ _⟩⟩
  rw [show sSup ((fun φ ↦ sInf ((fun Ω ↦ ∫ θ, powerDiff ν f φ_ah φ θ ∂Ω) '' Δ₁)) ''
      levelTestSet ν f Θ₀ α) = maximinValue X W L from (maximinValue_def X W L).symm ▸ (congrArg
      sSup (image_weakLevelTestSet_eq hf₀ fun hφ hT ↦ congrArg sInf (h_imgX fun hΩ hi ↦
        h_eval_L hT hφ hΩ hi))).symm,
    show sInf ((fun Ω ↦ sSup ((fun φ ↦ ∫ θ, powerDiff ν f φ_ah φ θ ∂Ω) ''
      levelTestSet ν f Θ₀ α)) '' Δ₁) = minimaxValue X W L from (minimaxValue_def X W L).symm ▸
      (congrArg sInf (h_imgX fun hΩ hi ↦ by
        rw [image_weakLevelTestSet_eq hf₀ fun hφ hT ↦ h_eval_L hT hφ hΩ hi])).symm, hmm]
end Lemma2

/-! ### Appendix A.2, Lemma 3: Inner-Loop Duality and LFD Correspondence -/

/-- The set $\mathcal{M}_0$ of finite measures on $\Theta$ supported on $\Theta_0$. -/
def finiteNullMeasures (Θ : Type*) [MeasurableSpace Θ] (Θ₀ : Set Θ) : Set (Measure Θ) :=
  {Λ | IsFiniteMeasure Λ ∧ Λ Θ₀ᶜ = 0}
theorem finiteNullMeasures_def (Θ : Type*) [MeasurableSpace Θ] (Θ₀ : Set Θ) :
    finiteNullMeasures Θ Θ₀ = {Λ | IsFiniteMeasure Λ ∧ Λ Θ₀ᶜ = 0} := by rfl
@[simp, grind =] theorem mem_finiteNullMeasures_iff {Θ : Type*} [MeasurableSpace Θ] {Θ₀ : Set Θ}
    {Λ : Measure Θ} : Λ ∈ finiteNullMeasures Θ Θ₀ ↔ IsFiniteMeasure Λ ∧ Λ Θ₀ᶜ = 0 := by rfl
/-- The inner-loop Lagrangian $\int (\varphi - \varphi_{ah}) g \, d\nu -
\int (\int \varphi f_\theta \, d\nu - \alpha) \, d\Lambda(\theta)$ from Lemma 3. -/
def innerLagrangianFun {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (α : ℝ) (φ_ah g : Y → ℝ) (Λ : Measure Θ) (φ : Y → ℝ) : ℝ :=
  (∫ y, (φ y - φ_ah y) * g y ∂ν) - ∫ θ, (rejectionProb ν f φ θ - α) ∂Λ
theorem innerLagrangianFun_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (ν : Measure Y) (f : Θ → Y → ℝ) (α : ℝ) (φ_ah g : Y → ℝ) (Λ : Measure Θ) (φ : Y → ℝ) :
    innerLagrangianFun ν f α φ_ah g Λ φ =
      (∫ y, (φ y - φ_ah y) * g y ∂ν) - ∫ θ, (rejectionProb ν f φ θ - α) ∂Λ := by rfl
/-- The set $\Phi_{\Omega, \Lambda}^*$ of tests maximizing `innerLagrangianFun` over $\Phi$. -/
def innerDualTestSet {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (α : ℝ) (φ_ah g : Y → ℝ) (Λ : Measure Θ) : Set (Y → ℝ) := {φ ∈ testSet Y |
  innerLagrangianFun ν f α φ_ah g Λ φ = sSup (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y)}
theorem innerDualTestSet_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (α : ℝ) (φ_ah g : Y → ℝ) (Λ : Measure Θ) : innerDualTestSet ν f α φ_ah g Λ =
      {φ ∈ testSet Y | innerLagrangianFun ν f α φ_ah g Λ φ =
        sSup (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y)} := by rfl
@[simp, grind =] theorem mem_innerDualTestSet_iff {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {ν : Measure Y} {f : Θ → Y → ℝ} {α : ℝ} {φ_ah g : Y → ℝ} {Λ : Measure Θ}
    {φ : Y → ℝ} : φ ∈ innerDualTestSet ν f α φ_ah g Λ ↔ φ ∈ testSet Y ∧ innerLagrangianFun ν f
      α φ_ah g Λ φ = sSup (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y) := by rfl
/-- Primal inner-loop WAP difference value $\sup_{\varphi \in \Phi_\alpha}
\int (\varphi - \varphi_{ah}) g \, d\nu$. -/
def primalWapVal {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Θ → Y → ℝ) (Θ₀ : Set Θ)
    (α : ℝ) (φ_ah g : Y → ℝ) : ℝ :=
  sSup ((fun φ ↦ ∫ y, (φ y - φ_ah y) * g y ∂ν) '' levelTestSet ν f Θ₀ α)
theorem primalWapVal_def {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Θ → Y → ℝ)
    (Θ₀ : Set Θ) (α : ℝ) (φ_ah g : Y → ℝ) : primalWapVal ν f Θ₀ α φ_ah g =
      sSup ((fun φ ↦ ∫ y, (φ y - φ_ah y) * g y ∂ν) '' levelTestSet ν f Θ₀ α) := by rfl
/-- Dual inner-loop objective value $\inf_{\Lambda \in \mathcal{M}_0} \sup_{\varphi \in \Phi}
\mathcal{L}(\varphi, \Lambda)$. -/
def dualWapVal {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (φ_ah g : Y → ℝ) : ℝ := sInf ((fun Λ ↦ sSup
      (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y)) '' finiteNullMeasures Θ Θ₀)
theorem dualWapVal_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (φ_ah g : Y → ℝ) : dualWapVal ν f Θ₀ α φ_ah g = sInf
      ((fun Λ ↦ sSup (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y)) ''
        finiteNullMeasures Θ Θ₀) := by rfl
/-- Primal inner-loop optimal test set $\Phi_\Omega^*$. -/
def primalWapOptSet {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Θ → Y → ℝ)
    (Θ₀ : Set Θ) (α : ℝ) (φ_ah g : Y → ℝ) : Set (Y → ℝ) :=
  {φ ∈ levelTestSet ν f Θ₀ α | (∫ y, (φ y - φ_ah y) * g y ∂ν) = primalWapVal ν f Θ₀ α φ_ah g}
theorem primalWapOptSet_def {Y Θ : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Θ → Y → ℝ)
    (Θ₀ : Set Θ) (α : ℝ) (φ_ah g : Y → ℝ) : primalWapOptSet ν f Θ₀ α φ_ah g = {φ ∈ levelTestSet
      ν f Θ₀ α | (∫ y, (φ y - φ_ah y) * g y ∂ν) = primalWapVal ν f Θ₀ α φ_ah g} := by rfl
@[simp, grind =] theorem mem_primalWapOptSet_iff {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah g φ : Y → ℝ} : φ ∈ primalWapOptSet ν f Θ₀ α
      φ_ah g ↔ φ ∈ levelTestSet ν f Θ₀ α ∧
        (∫ y, (φ y - φ_ah y) * g y ∂ν) = primalWapVal ν f Θ₀ α φ_ah g := by rfl
/-- Dual inner-loop optimal measure set $\mathcal{M}_0^*$. -/
def dualMeasureOptSet {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] (ν : Measure Y)
    (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (φ_ah g : Y → ℝ) : Set (Measure Θ) := {Λ ∈
      finiteNullMeasures Θ Θ₀ |
        sSup (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y) = dualWapVal ν f Θ₀ α φ_ah g}
theorem dualMeasureOptSet_def {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    (ν : Measure Y) (f : Θ → Y → ℝ) (Θ₀ : Set Θ) (α : ℝ) (φ_ah g : Y → ℝ) : dualMeasureOptSet ν f
      Θ₀ α φ_ah g = {Λ ∈ finiteNullMeasures Θ Θ₀ | sSup (innerLagrangianFun ν f α φ_ah g Λ ''
        testSet Y) = dualWapVal ν f Θ₀ α φ_ah g} := by rfl
@[simp, grind =] theorem mem_dualMeasureOptSet_iff {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah g : Y → ℝ}
    {Λ : Measure Θ} : Λ ∈ dualMeasureOptSet ν f Θ₀ α φ_ah g ↔ Λ ∈ finiteNullMeasures Θ Θ₀ ∧ sSup
      (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y) = dualWapVal ν f Θ₀ α φ_ah g := by rfl
/-- **Appendix A.2, Lemma 3(1)**: when $\alpha \ge 0$, $\varphi_{ah} \in \Phi$, $g \in L^1(\nu)$,
and null densities are $\nu$-integrable, $\Phi_\Omega^*$ is nonempty. -/
theorem nonempty_primalWapOptSet {Y Θ : Type*} [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah g : Y → ℝ} (hα : 0 ≤ α)
    (hφ_ah : φ_ah ∈ testSet Y) (hg_int : Integrable g ν) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) :
    (primalWapOptSet ν f Θ₀ α φ_ah g).Nonempty := by
  obtain ⟨TS, hTS_m, hTS_max⟩ := exists_isMaxOn_weakLevelTestSet_eval
    ⟨0, zero_mem_weakLevelTestSet ν (nullDensitySet ν f Θ₀) hα⟩ (densityToLp hg_int)
  obtain ⟨φS, hφS_m, hφS_eq⟩ := exists_levelTest_of_mem_weakLevelTestSet hTS_m hf₀
  refine ⟨φS, (mem_primalWapOptSet_iff).mpr ⟨hφS_m, le_antisymm (le_csSup
    (bddAbove_powerDiff_levelTestSet f Θ₀ α hφ_ah hg_int) ⟨φS, hφS_m, rfl⟩)
    (csSup_le ((nonempty_levelTestSet ν f Θ₀ hα).image _) ?_)⟩⟩
  rintro _ ⟨φ, hφ, rfl⟩; have h1 := (mem_levelTestSet_iff.mp hφ).1; dsimp only
  have hle : toWeakTest ν (isRandomizedTest_of_mem_testSet h1) (densityToLp hg_int) ≤
      TS (densityToLp hg_int) := hTS_max (toWeakTest_mem_weakLevelTestSet hφ)
  rw [toWeakTest_densityToLp _ hg_int, hφS_eq hg_int] at hle
  rw [integral_sub_mul h1 hφ_ah hg_int, integral_sub_mul (mem_levelTestSet_iff.mp hφS_m).1 hφ_ah
    hg_int]; linarith
section Lemma3Lag
variable {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] {ν : Measure Y} [SigmaFinite ν]
  {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah g : Y → ℝ} (hφ_ah : φ_ah ∈ testSet Y)
  (hg_int : Integrable g ν) (hf_meas : Measurable (Function.uncurry f))
  (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1)
include hφ_ah hg_int hf_meas hf_nonneg hf_one
private lemma innerLagrangianFun_eq (Λ : Measure Θ) [IsFiniteMeasure Λ] {φ : Y → ℝ}
    (hφ : φ ∈ testSet Y) : innerLagrangianFun ν f α φ_ah g Λ φ =
      (∫ y, φ y * (g y - mixDensity f Λ y) ∂ν) + α * Λ.real Set.univ - ∫ y, φ_ah y * g y ∂ν := by
  rw [innerLagrangianFun_def, integral_sub_mul hφ hφ_ah hg_int, integral_mul_sub hφ hg_int
      (integrable_mixDensity_of_probDensity Λ hf_meas hf_nonneg hf_one), integral_sub
      (integrable_rejectionProb_of_finiteMeasure Λ hf_meas hf_nonneg hf_one hφ) (integrable_const
      α), integral_rejectionProb_eq_integral_mixDensity Λ hf_meas hf_nonneg hf_one hφ,
    integral_const, smul_eq_mul, mul_comm α]; ring
private lemma bddAbove_innerLagrangianFun (Λ : Measure Θ) [IsFiniteMeasure Λ] :
    BddAbove (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y) :=
  ⟨(∫ y, |g y - mixDensity f Λ y| ∂ν) + α * Λ.real Set.univ - ∫ y, φ_ah y * g y ∂ν, by
    rintro _ ⟨φ, hφ, rfl⟩; rw [innerLagrangianFun_eq hφ_ah hg_int hf_meas hf_nonneg hf_one Λ hφ]
    have hbd : ∫ y, φ y * (g y - mixDensity f Λ y) ∂ν ≤ ∫ y, |g y - mixDensity f Λ y| ∂ν :=
      (le_abs_self _).trans (abs_integral_mul_le hφ
        (hg_int.sub (integrable_mixDensity_of_probDensity Λ hf_meas hf_nonneg hf_one)))
    linarith⟩
private lemma weak_duality_primal_le_innerDual (hα : 0 ≤ α) {φ : Y → ℝ}
    (hφ : φ ∈ levelTestSet ν f Θ₀ α) {Λ : Measure Θ} (hΛ : Λ ∈ finiteNullMeasures Θ Θ₀) :
    (∫ y, (φ y - φ_ah y) * g y ∂ν) ≤ innerLagrangianFun ν f α φ_ah g Λ φ ∧
      primalWapVal ν f Θ₀ α φ_ah g ≤ sSup (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y) := by
  have := hΛ.1; have hle {ψ} (hψ : ψ ∈ levelTestSet ν f Θ₀ α) : (∫ y, (ψ y - φ_ah y) * g y ∂ν) ≤
      innerLagrangianFun ν f α φ_ah g Λ ψ := by
    rw [innerLagrangianFun_def]; linarith [integral_nonpos_of_ae ((ae_iff.mpr hΛ.2).mono fun θ hθ ↦
      sub_nonpos.mpr ((mem_levelTestSet_iff.mp hψ).2 θ hθ))]
  exact ⟨hle hφ, csSup_le ((nonempty_levelTestSet ν f Θ₀ hα).image _) fun _ ⟨ψ, hψ, h⟩ ↦ h ▸
    (hle hψ).trans (le_csSup (bddAbove_innerLagrangianFun (α := α) hφ_ah hg_int hf_meas hf_nonneg
      hf_one Λ) ⟨ψ, (mem_levelTestSet_iff.mp hψ).1, rfl⟩)⟩
end Lemma3Lag
private lemma ae_zero_mul_diff_np {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {g h κ φ : Y → ℝ} {cv : ℝ} (hnp : npDensityTestFn g h cv κ ∈ testSet Y)
    (hφ : φ ∈ testSet Y) (hg_int : Integrable g ν) (hh_int : Integrable h ν)
    (hle : (∫ y, npDensityTestFn g h cv κ y * g y ∂ν) - ∫ y, φ y * g y ∂ν ≤
      cv * ((∫ y, npDensityTestFn g h cv κ y * h y ∂ν) - ∫ y, φ y * h y ∂ν)) :
    (fun y ↦ (npDensityTestFn g h cv κ y - φ y) * (g y - cv * h y)) =ᵐ[ν] 0 := by
  let φNP := npDensityTestFn g h cv κ; let m {ψ k} := @integrable_mul_of_mem_testSet Y _ ν ψ k
  have h1 := m hnp hg_int; have h2 := m hφ hg_int; have h3 := m hnp hh_int; have h4 := m hφ hh_int
  have h12 : Integrable (fun y ↦ φNP y * g y - φ y * g y) ν := h1.sub h2
  have h34 : Integrable (fun y ↦ cv * (φNP y * h y - φ y * h y)) ν := (h3.sub h4).const_mul cv
  have hd : (fun y ↦ (φNP y - φ y) * (g y - cv * h y)) = fun y ↦ (φNP y * g y - φ y * g y) -
      cv * (φNP y * h y - φ y * h y) := funext fun _ ↦ by ring
  have hnn : 0 ≤ fun y ↦ (φNP y - φ y) * (g y - cv * h y) := fun y ↦
    npDensityTestFn_pointwise_nonneg y (mem_Icc_of_mem_testSet hφ y)
  refine (integral_eq_zero_iff_of_nonneg hnn (hd ▸ h12.sub h34)).mp (le_antisymm ?_
    (integral_nonneg hnn))
  rw [hd, integral_sub h12 h34, integral_sub h1 h2, integral_const_mul, integral_sub h3 h4]
  linarith
/-- **Appendix A.2, Lemma 3(2a)**: for $\Lambda \in \mathcal{M}_0$ and $\varkappa \in \Phi$,
`npDensityTestFn g (mixDensity f Λ) 1 κ` belongs to $\Phi_{\Omega,\Lambda}^*$. -/
theorem npDensityTestFn_mem_innerDualTestSet {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ}
    {φ_ah g κ : Y → ℝ} {Λ : Measure Θ} (hΛ : Λ ∈ finiteNullMeasures Θ Θ₀) (hφ_ah : φ_ah ∈
      testSet Y) (hg_meas : Measurable g) (hg_int : Integrable g ν) (hκ : κ ∈ testSet Y) (hf_meas :
      Measurable (Function.uncurry f)) (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ,
      ∫ y, f θ y ∂ν = 1) : npDensityTestFn g (mixDensity f Λ) 1 κ ∈
      innerDualTestSet ν f α φ_ah g Λ := by
  have := hΛ.1; have hh_m := measurable_mixDensity_of_probDensity Λ hf_meas
  have hh_i := integrable_mixDensity_of_probDensity Λ hf_meas hf_nonneg hf_one
  have hNP : npDensityTestFn g (mixDensity f Λ) 1 κ ∈ testSet Y :=
    npDensityTestFn_mem_testSet hg_meas hh_m hκ
  refine ⟨hNP, le_antisymm (le_csSup (bddAbove_innerLagrangianFun hφ_ah hg_int hf_meas hf_nonneg
    hf_one Λ) ⟨_, hNP, rfl⟩) (csSup_le ((nonempty_testSet Y).image _) ?_)⟩
  rintro _ ⟨φ, hφ, rfl⟩; rw [innerLagrangianFun_eq hφ_ah hg_int hf_meas hf_nonneg hf_one Λ hφ,
    innerLagrangianFun_eq hφ_ah hg_int hf_meas hf_nonneg hf_one Λ hNP, integral_mul_sub hφ hg_int
    hh_i, integral_mul_sub hNP hg_int hh_i]
  linarith [npDensityTestFn_excess_power_le (1 : ℝ) hg_meas hh_m hg_int hh_i hκ hφ]
/-- **Appendix A.2, Lemma 3(2b)**: every maximizer $\varphi \in \Phi_{\Omega,\Lambda}^*$ agrees
$\nu$-a.e.\ with $1$ on $\{h_\Lambda < g\}$, $0$ on $\{g < h_\Lambda\}$, and
`npDensityTestFn g (mixDensity f Λ) 1 φ`. -/
theorem ae_eq_of_mem_innerDualTestSet {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah g φ : Y → ℝ}
    {Λ : Measure Θ} (hΛ : Λ ∈ finiteNullMeasures Θ Θ₀) (hφ_ah : φ_ah ∈ testSet Y)
    (hg_meas : Measurable g) (hg_int : Integrable g ν) (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1) (hφ : φ ∈ innerDualTestSet ν f
      α φ_ah g Λ) : (∀ᵐ y ∂ν, (mixDensity f Λ y < g y → φ y = 1) ∧ (g y < mixDensity f Λ y →
      φ y = 0)) ∧ φ =ᵐ[ν] npDensityTestFn g (mixDensity f Λ) 1 φ := by
  have := hΛ.1; have hh_i := integrable_mixDensity_of_probDensity Λ hf_meas hf_nonneg hf_one
  have hNP_m := npDensityTestFn_mem_innerDualTestSet (α := α) hΛ hφ_ah hg_meas hg_int hφ.1 hf_meas
    hf_nonneg hf_one
  have hEq := hNP_m.2.trans hφ.2.symm
  rw [innerLagrangianFun_eq hφ_ah hg_int hf_meas hf_nonneg hf_one Λ hNP_m.1, innerLagrangianFun_eq
    hφ_ah hg_int hf_meas hf_nonneg hf_one Λ hφ.1, integral_mul_sub hNP_m.1 hg_int hh_i,
    integral_mul_sub hφ.1 hg_int hh_i] at hEq
  have hae : φ =ᵐ[ν] npDensityTestFn g (mixDensity f Λ) 1 φ := (ae_zero_mul_diff_np hNP_m.1 hφ.1
    hg_int hh_i (by linarith)).mono fun y hy ↦ (mul_eq_zero.mp hy).elim (fun h1 ↦
      (sub_eq_zero.mp h1).symm) fun h2 ↦ by simp [npDensityTestFn_apply, show g y = mixDensity f Λ y
        by linarith]
  exact ⟨hae.mono fun y hy ↦ ⟨fun hlt ↦ by rw [hy]; simp [npDensityTestFn_apply, hlt], fun hgt ↦ by
    rw [hy]; simp [npDensityTestFn_apply, not_lt.mpr hgt.le, hgt.ne]⟩, hae⟩
/-- **Appendix A.2, Lemma 3(3)**: strong duality between the primal WAP-maximization problem over
$\Phi_\alpha$ and the dual minimization over $\mathcal{M}_0$, proved in `EReal` via Sion's
minimax theorem on the convex cone of finite Dirac pairs in $L^1(\nu) \times \mathbb{R}$. -/
theorem primalWapVal_eq_dualWapVal {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah g : Y → ℝ}
    (hα : 0 ≤ α) (hΘ₀_meas : MeasurableSet Θ₀) (hφ_ah : φ_ah ∈ testSet Y)
    (hg_int : Integrable g ν) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf_meas : Measurable
      (Function.uncurry f)) (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1) :
    primalWapVal ν f Θ₀ α φ_ah g = dualWapVal ν f Θ₀ α φ_ah g := by
  have hlower : ∀ x ∈ (fun Λ ↦ sSup (innerLagrangianFun ν f α φ_ah g Λ '' testSet Y)) ''
      finiteNullMeasures Θ Θ₀, primalWapVal ν f Θ₀ α φ_ah g ≤ x := fun _ ⟨_, hΛ, h⟩ ↦ h ▸
    (weak_duality_primal_le_innerDual hφ_ah hg_int hf_meas hf_nonneg hf_one hα
      (zero_mem_levelTestSet ν f Θ₀ hα) hΛ).2
  let H₀ := nullDensitySet ν f Θ₀; let gLp := densityToLp hg_int; let W := weakTestSet ν
  let c₀ := ∫ y, φ_ah y * g y ∂ν; let X : Set (Lp ℝ 1 ν × ℝ) := {p | ∃ (n : ℕ) (θ : Fin n → Θ₀)
    (w : Fin n → ℝ), (∀ j, 0 ≤ w j) ∧ p.1 = ∑ j, w j • densityToLp (hf₀ (θ j).1 (θ j).2) ∧
    p.2 = ∑ j, w j}
  let L : Lp ℝ 1 ν × ℝ → WeakDual ℝ (Lp ℝ 1 ν) → ℝ := fun p T ↦ T gLp - c₀ - (T p.1 - α * p.2)
  have hX_conv : Convex ℝ X := fun p₁ ⟨n₁, θ₁, w₁, hw₁, hp₁1, hp₁2⟩ p₂ ⟨n₂, θ₂, w₂, hw₂, hp₂1,
      hp₂2⟩ a b ha hb _ ↦ ⟨n₁ + n₂, Fin.addCases θ₁ θ₂, Fin.addCases (fun j ↦ a * w₁ j) (fun j ↦
    b * w₂ j), fun i ↦ by induction i using Fin.addCases <;> simp [mul_nonneg, ha, hb, hw₁, hw₂],
    by change a • p₁.1 + b • p₂.1 = _; rw [hp₁1, hp₂1, Fin.sum_univ_add, Finset.smul_sum,
      Finset.smul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_smul],
    by change a * p₁.2 + b * p₂.2 = _; rw [hp₁2, hp₂2, Fin.sum_univ_add, Finset.mul_sum,
      Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by simp⟩
  have hmm := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn (X := X) (Y := W) (L := L)
    (nonempty_weakTestSet ν) (convex_weakTestSet ν) (isCompact_weakTestSet ν) (fun T _ ↦
      (continuous_const.sub ((T.continuous.comp continuous_fst).sub
        (continuous_const.mul continuous_snd))).continuousOn) (fun T _ ↦ ⟨hX_conv,
      fun _ _ _ _ _ _ _ _ hab ↦ le_of_eq <| by
        simp only [L, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
          smul_eq_mul]; linear_combination (-(T gLp - c₀)) * hab⟩) (fun p _ ↦
      (((WeakDual.eval_continuous gLp).sub continuous_const).sub ((WeakDual.eval_continuous p.1).sub
        continuous_const)).continuousOn) (fun p _ ↦ ⟨convex_weakTestSet ν,
      fun T₁ _ T₂ _ a b _ _ hab ↦ le_of_eq <| by
        change a * (T₁ gLp - c₀ - (T₁ p.1 - α * p.2)) + b * (T₂ gLp - c₀ - (T₂ p.1 - α * p.2)) =
          a * T₁ gLp + b * T₂ gLp - c₀ - (a * T₁ p.1 + b * T₂ p.1 - α * p.2)
        linear_combination (α * p.2 - c₀) * hab⟩)
  have h0X : (0 : Lp ℝ 1 ν × ℝ) ∈ X :=
    ⟨0, Fin.elim0, Fin.elim0, fun j ↦ Fin.elim0 j, by simp, by simp⟩
  have h_lhs : (⨆ T ∈ W, ⨅ p ∈ X, (L p T : EReal)) ≤ (primalWapVal ν f Θ₀ α φ_ah g : EReal) := by
    refine iSup₂_le fun T hT ↦ ?_; by_cases hlevel : T ∈ weakLevelTestSet ν H₀ α
    · obtain ⟨φ, hφ_m, hφ_eq⟩ := exists_levelTest_of_mem_weakLevelTestSet hlevel hf₀
      refine (iInf₂_le 0 h0X).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [show L 0 T = T gLp - c₀ by simp [L], hφ_eq hg_int, ← integral_sub_mul
        (mem_levelTestSet_iff.mp hφ_m).1 hφ_ah hg_int]
      exact le_csSup (bddAbove_powerDiff_levelTestSet f Θ₀ α hφ_ah hg_int) ⟨φ, hφ_m, rfl⟩
    · obtain ⟨_, ⟨θ₀, hθ₀, hInt₀, rfl⟩, hlt⟩ : ∃ h ∈ H₀, α < T h := by_contra fun h ↦
        hlevel ((mem_weakLevelTestSet_iff).mpr ⟨hT, fun x hx ↦ not_lt.mp fun l ↦ h ⟨x, hx, l⟩⟩)
      suffices (⨅ p ∈ X, (L p T : EReal)) = ⊥ from this ▸ bot_le
      rw [eq_bot_iff, le_bot_iff, iInf_eq_bot]; intro b hb; induction b using EReal.rec with
      | bot => exact absurd hb (lt_irrefl _)
      | top => exact ⟨0, by rw [iInf_pos h0X]; exact EReal.coe_lt_top _⟩
      | coe r =>
        let den := T (densityToLp hInt₀) - α; let num := T gLp - c₀ - (r - 1)
        let t := max 0 (num / den); have hp_m : (t • densityToLp (hf₀ θ₀ hθ₀), t) ∈ X :=
          ⟨1, fun _ ↦ ⟨θ₀, hθ₀⟩, fun _ ↦ t, fun _ ↦ le_max_left _ _, by simp, by simp⟩
        have ht := (div_le_iff₀ (sub_pos.mpr hlt : 0 < den)).mp (le_max_right 0 (num / den))
        exact ⟨_, by rw [iInf_pos hp_m]; exact EReal.coe_lt_coe_iff.mpr (by
          dsimp only [L]; rw [map_smul, smul_eq_mul]; linarith)⟩
  have h_rhs : (dualWapVal ν f Θ₀ α φ_ah g : EReal) ≤ ⨅ p ∈ X, ⨆ T ∈ W, (L p T : EReal) := by
    classical
    refine le_iInf₂ fun p ⟨n, θ, w, hw, hp1, hp2⟩ ↦ ?_
    let μ (j : Fin n) : Measure Θ := ENNReal.ofReal (w j) • Measure.dirac (θ j).1
    let Λ := Measure.sum μ
    have : IsFiniteMeasure Λ := ⟨by
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]; simp [μ, ENNReal.sum_lt_top]⟩
    refine (EReal.coe_le_coe_iff.mpr (csInf_le ⟨_, hlower⟩ ⟨Λ, ⟨‹_›, by
      rw [Measure.sum_apply _ hΘ₀_meas.compl]
      simp [μ, Measure.dirac_apply' _ hΘ₀_meas.compl, fun j ↦ (θ j).2]⟩, rfl⟩)).trans
      (coe_csSup_le_of_forall_coe_le ((nonempty_testSet Y).image _) ?_)
    rintro _ ⟨φ, hφ, rfl⟩; let T := toWeakTest ν (isRandomizedTest_of_mem_testSet hφ)
    let F x := rejectionProb ν f φ x - α
    have hF_sm : StronglyMeasurable F := by simpa only [F, rejectionProb_def,
      Function.uncurry_apply_pair, sub_eq_add_neg] using ((((measurable_of_mem_testSet hφ).comp
        measurable_snd).mul hf_meas).stronglyMeasurable.integral_prod_right.add_const (-α))
    have hF_int : Integrable F Λ := integrable_sum_measure (fun j ↦ (integrable_dirac' hF_sm
      (a := (θ j).1) eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top) Summable.of_finite
    have hL_eq : L p T = innerLagrangianFun ν f α φ_ah g Λ φ := by
      dsimp only [L, T, gLp]; rw [hp1, hp2, map_sum, innerLagrangianFun_def]
      simp_rw [map_smul, smul_eq_mul, toWeakTest_densityToLp, integral_sub_mul hφ hφ_ah hg_int]
      rw [show (∫ θ, rejectionProb ν f φ θ - α ∂Λ) = ∫ θ, F θ ∂Measure.sum μ from rfl,
        integral_sum_measure hF_int, tsum_fintype, Finset.mul_sum]
      dsimp only [μ]; simp_rw [integral_smul_measure]; simp_rw [integral_dirac' F _ hF_sm,
        ENNReal.toReal_ofReal (hw _), smul_eq_mul]; dsimp only [F, c₀]
      simp_rw [rejectionProb_def, mul_sub, Finset.sum_sub_distrib, mul_comm α]
    exact hL_eq ▸ le_iSup₂_of_le T (toWeakTest_mem_weakTestSet ν _) le_rfl
  exact le_antisymm (le_csInf ⟨_, ⟨(0 : Measure Θ), ⟨⟨by simp⟩, by simp⟩, rfl⟩⟩ hlower)
    (EReal.coe_le_coe_iff.mp (h_rhs.trans (hmm.symm.le.trans h_lhs)))
private lemma primalOpt_mem_innerDual_of_opt {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah g φ : Y → ℝ}
    {Λ : Measure Θ} (hα : 0 ≤ α) (hΘ₀_meas : MeasurableSet Θ₀) (hφ_ah : φ_ah ∈ testSet Y)
    (hg_int : Integrable g ν) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf_meas : Measurable
      (Function.uncurry f)) (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1)
    (hφ : φ ∈ primalWapOptSet ν f Θ₀ α φ_ah g) (hΛ : Λ ∈ dualMeasureOptSet ν f Θ₀ α φ_ah g) :
    φ ∈ innerDualTestSet ν f α φ_ah g Λ ∧ ∫ θ, (rejectionProb ν f φ θ - α) ∂Λ = 0 := by
  have := hΛ.1.1; have hpeq := primalWapVal_eq_dualWapVal (φ_ah := φ_ah) (g := g) hα hΘ₀_meas
    hφ_ah hg_int hf₀ hf_meas hf_nonneg hf_one
  have heq : innerLagrangianFun ν f α φ_ah g Λ φ = sSup (innerLagrangianFun ν f α φ_ah g Λ ''
      testSet Y) := by linarith [hφ.2, hΛ.2, hpeq, (weak_duality_primal_le_innerDual (α := α)
    hφ_ah hg_int hf_meas hf_nonneg hf_one hα hφ.1 hΛ.1).1, le_csSup (bddAbove_innerLagrangianFun
    (α := α) hφ_ah hg_int hf_meas hf_nonneg hf_one Λ) ⟨φ, (mem_levelTestSet_iff.mp hφ.1).1, rfl⟩]
  exact ⟨⟨(mem_levelTestSet_iff.mp hφ.1).1, heq⟩,
    by rw [innerLagrangianFun_def] at heq; linarith [hφ.2, hΛ.2, hpeq]⟩
/-- **Appendix A.2, Lemma 3(4)**: if $\mathcal{M}_0^* \neq \emptyset$ and the tie set
$\{y : g(y) = h_{\Lambda^*}(y)\}$ is $\nu$-null for $\Lambda^* \in \mathcal{M}_0^*$, then all
optimal Neyman–Pearson tests and all primal maximizers in $\Phi_\Omega^*$ agree $\nu$-a.e. -/
theorem ae_eq_of_mem_dualMeasureOptSet_of_mem_primalWapOptSet {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ}
    {φ_ah g φ₁ φ₂ : Y → ℝ} {Λ₁ Λ₂ : Measure Θ} (hα : 0 ≤ α) (hΘ₀_meas : MeasurableSet Θ₀)
    (hφ_ah : φ_ah ∈ testSet Y) (hg_meas : Measurable g) (hg_int : Integrable g ν)
    (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1) (hΛ₁ : Λ₁ ∈
      dualMeasureOptSet ν f Θ₀ α φ_ah g) (hΛ₂ : Λ₂ ∈ dualMeasureOptSet ν f Θ₀ α φ_ah g)
    (hφ₁ : φ₁ ∈ primalWapOptSet ν f Θ₀ α φ_ah g) (hφ₂ : φ₂ ∈ primalWapOptSet ν f Θ₀ α φ_ah g)
    (htie₁ : ν {y | g y = mixDensity f Λ₁ y} = 0) (htie₂ : ν {y | g y = mixDensity f Λ₂ y} = 0) :
    npDensityTest g (mixDensity f Λ₁) 1 0 =ᵐ[ν] npDensityTest g (mixDensity f Λ₂) 1 0 ∧
      npDensityTest g (mixDensity f Λ₁) 1 0 =ᵐ[ν] φ₁ ∧ φ₁ =ᵐ[ν] φ₂ := by
  have h_np {Λ : Measure Θ} {φ : Y → ℝ} (hΛ : Λ ∈ dualMeasureOptSet ν f Θ₀ α φ_ah g)
      (hφ : φ ∈ primalWapOptSet ν f Θ₀ α φ_ah g) (htie : ν {y | g y = mixDensity f Λ y} = 0) :
      npDensityTest g (mixDensity f Λ) 1 0 =ᵐ[ν] φ := by
    filter_upwards [(ae_eq_of_mem_innerDualTestSet hΛ.1 hφ_ah hg_meas hg_int hf_meas hf_nonneg
      hf_one (primalOpt_mem_innerDual_of_opt hα hΘ₀_meas hφ_ah hg_int hf₀ hf_meas hf_nonneg
        hf_one hφ hΛ).1).2, ae_iff.mpr (by simpa using htie :
      ν {y | ¬g y ≠ mixDensity f Λ y} = 0)] with y hy hne_y
    rw [hy, npDensityTest_apply, npDensityTestFn_apply, one_mul]
    by_cases hlt : mixDensity f Λ y < g y <;> simp [hlt, hne_y]
  have h11 := h_np hΛ₁ hφ₁ htie₁
  exact ⟨h11.trans (h_np hΛ₂ hφ₁ htie₂).symm, h11, h11.symm.trans (h_np hΛ₁ hφ₂ htie₁)⟩
/-- **Appendix A.2, Lemma 3(5)**: if $\Lambda^* \in \mathcal{M}_0^*$ has $\Lambda^*(\Theta_0)
> 0$, then $\Lambda^* / \Lambda^*(\Theta_0)$ is a least-favorable distribution with critical value
$\Lambda^*(\Theta)$ and tie-breaking function $\varphi^* \in \Phi_\Omega^*$. -/
theorem isLeastFavorableDist_of_mem_dualMeasureOptSet {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ}
    {φ_ah g φStar : Y → ℝ} {Λ : Measure Θ} (hα : 0 ≤ α) (hΘ₀_meas : MeasurableSet Θ₀)
    (hφ_ah : φ_ah ∈ testSet Y) (hg_meas : Measurable g) (hg_int : Integrable g ν)
    (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1)
    (hΛ : Λ ∈ dualMeasureOptSet ν f Θ₀ α φ_ah g) (hpos : 0 < Λ.real Θ₀)
    (hφStar : φStar ∈ primalWapOptSet ν f Θ₀ α φ_ah g) : IsLeastFavorableDist ν f Θ₀ α g
      ((ENNReal.ofReal (Λ.real Set.univ)⁻¹) • Λ) (Λ.real Set.univ) φStar := by
  have := hΛ.1.1; have hcompl := hΛ.1.2; set c := Λ.real Set.univ
  have hc_pos : 0 < c := lt_of_lt_of_le hpos (measureReal_mono (Set.subset_univ _))
  set Λtilde := (ENNReal.ofReal c⁻¹) • Λ; set φNP := npDensityTestFn g (mixDensity f Λtilde) c φStar
  have hprob : IsProbabilityMeasure Λtilde := ⟨by
    simp only [Λtilde, smul_apply, smul_eq_mul]; rw [← ENNReal.ofReal_toReal (measure_ne_top Λ _),
      show (Λ Set.univ).toReal = c from rfl, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one]⟩
  have hcmix (y) : c * mixDensity f Λtilde y = mixDensity f Λ y := by
    simp only [Λtilde, mixDensity_def, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr
      hc_pos.le), smul_eq_mul]; rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hscale : ∀ ψ ∈ testSet Y, c * ∫ y, ψ y * mixDensity f Λtilde y ∂ν =
      ∫ θ, rejectionProb ν f ψ θ ∂Λ := fun ψ hψ ↦ by
    rw [← integral_const_mul, integral_rejectionProb_eq_integral_mixDensity Λ hf_meas hf_nonneg
      hf_one hψ]; exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp; rw [mul_left_comm,
        hcmix y])
  have hdual := primalOpt_mem_innerDual_of_opt hα hΘ₀_meas hφ_ah hg_int hf₀ hf_meas hf_nonneg
    hf_one hφStar hΛ
  have hnp_ae : φNP =ᵐ[ν] φStar := (show φNP = npDensityTestFn g (mixDensity f Λ) 1 φStar from
    funext fun y ↦ by simp only [φNP, npDensityTestFn_apply, hcmix y, one_mul]) ▸
    (ae_eq_of_mem_innerDualTestSet hΛ.1 hφ_ah hg_meas hg_int hf_meas hf_nonneg hf_one
      hdual.1).2.symm
  have hφS_t := (mem_levelTestSet_iff.mp hφStar.1).1; have hnp_t : φNP ∈ testSet Y :=
    npDensityTestFn_mem_testSet hg_meas (measurable_mixDensity_of_probDensity Λtilde hf_meas) hφS_t
  have hrej (θ) : rejectionProb ν f φNP θ = rejectionProb ν f φStar θ := by
    rw [rejectionProb_def, rejectionProb_def]; exact integral_congr_ae (hnp_ae.mono fun y hy ↦ by
      dsimp; rw [hy])
  have hnp_l : φNP ∈ levelTestSet ν f Θ₀ α := (mem_levelTestSet_iff).mpr ⟨hnp_t, fun θ hθ ↦
    hrej θ ▸ (mem_levelTestSet_iff.mp hφStar.1).2 θ hθ⟩
  have hnp_size : ∫ y, φNP y * mixDensity f Λtilde y ∂ν = α := by
    have hd := hdual.2; rw [integral_sub (integrable_rejectionProb_of_finiteMeasure Λ hf_meas
      hf_nonneg hf_one hφS_t) (integrable_const α), integral_const, smul_eq_mul, mul_comm] at hd
    exact mul_left_cancel₀ hc_pos.ne' (by rw [hscale _ hnp_t, funext hrej]; linarith)
  refine (isLeastFavorableDist_iff).mpr ⟨hprob, by simp [Λtilde, hcompl],
    (isLeastFavorableMix_iff).mpr ⟨measurable_mixDensity_of_probDensity Λtilde hf_meas,
      integrable_mixDensity_of_probDensity Λtilde hf_meas hf_nonneg hf_one, hc_pos.le, hφS_t,
      hnp_l, hnp_size, fun φ hφ ↦ ?_⟩⟩
  have hφ1 := (mem_levelTestSet_iff.mp hφ).1; have hle_int := integral_mono_ae
    (integrable_rejectionProb_of_finiteMeasure Λ hf_meas hf_nonneg hf_one hφ1) (integrable_const α)
    ((ae_iff.mpr hcompl).mono fun θ hθ ↦ (mem_levelTestSet_iff.mp hφ).2 θ hθ)
  simp only [integral_const, smul_eq_mul, mul_comm _ α] at hle_int; nlinarith [hscale φ hφ1]
/-- **Appendix A.2, Lemma 3(6)**: if $\Lambda_\Omega^*$ is a least-favorable distribution with
critical value $\mathrm{cv} \ge 0$ and tie-breaking function $\varkappa$, then
$\mathrm{cv} \cdot \Lambda_\Omega^* \in \mathcal{M}_0^*$. -/
theorem smul_mem_dualMeasureOptSet_of_isLeastFavorableDist {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α cv : ℝ}
    {φ_ah g κ : Y → ℝ} {Λ_Ω : Measure Θ} (hα : 0 ≤ α) (hΘ₀_meas : MeasurableSet Θ₀)
    (hφ_ah : φ_ah ∈ testSet Y) (hg_meas : Measurable g) (hg_int : Integrable g ν) (hf₀ : ∀ θ ∈ Θ₀,
      Integrable (f θ) ν) (hf_meas : Measurable (Function.uncurry f)) (hf_nonneg : ∀ θ y, 0 ≤ f θ y)
    (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1) (hlf : IsLeastFavorableDist ν f Θ₀ α g Λ_Ω cv κ) :
    (ENNReal.ofReal cv) • Λ_Ω ∈ dualMeasureOptSet ν f Θ₀ α φ_ah g := by
  rcases (isLeastFavorableDist_iff).mp hlf with ⟨_, hcompl, hmix⟩
  rcases (isLeastFavorableMix_iff).mp hmix with ⟨hh_m, hh_i, hcv, hκ, hnp_l, hsize_eq, _⟩
  set Λ := (ENNReal.ofReal cv) • Λ_Ω; set φNP := npDensityTestFn g (mixDensity f Λ_Ω) cv κ
  have hΛ_m : Λ ∈ finiteNullMeasures Θ Θ₀ := ⟨⟨by simp [Λ]⟩, by simp [Λ, hcompl]⟩
  refine ⟨hΛ_m, le_antisymm ((csSup_le ((nonempty_testSet Y).image _) ?_).trans
    (primalWapVal_eq_dualWapVal (φ_ah := φ_ah) (g := g) hα hΘ₀_meas hφ_ah hg_int hf₀ hf_meas
      hf_nonneg hf_one).le) (csInf_le ⟨primalWapVal ν f Θ₀ α φ_ah g, fun _ ⟨M, hM, h⟩ ↦ h ▸
      (weak_duality_primal_le_innerDual hφ_ah hg_int hf_meas hf_nonneg hf_one hα
        (zero_mem_levelTestSet ν f Θ₀ hα) hM).2⟩ ⟨Λ, hΛ_m, rfl⟩)⟩
  rintro _ ⟨φ, hφ, rfl⟩; have h_lag : innerLagrangianFun ν f α φ_ah g Λ φ = (∫ y, (φ y -
      φ_ah y) * g y ∂ν) - cv * (∫ y, φ y * mixDensity f Λ_Ω y ∂ν - α) := by
    rw [innerLagrangianFun_def, integral_smul_measure, ENNReal.toReal_ofReal hcv, smul_eq_mul,
      integral_sub (integrable_rejectionProb_of_finiteMeasure Λ_Ω hf_meas hf_nonneg hf_one hφ)
        (integrable_const α), integral_rejectionProb_eq_integral_mixDensity Λ_Ω hf_meas hf_nonneg
        hf_one hφ, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
  have hpr : ∫ y, (φNP y - φ_ah y) * g y ∂ν ≤ primalWapVal ν f Θ₀ α φ_ah g :=
    le_csSup (bddAbove_powerDiff_levelTestSet f Θ₀ α hφ_ah hg_int) ⟨φNP, hnp_l, rfl⟩
  rw [integral_sub_mul (mem_levelTestSet_iff.mp hnp_l).1 hφ_ah hg_int] at hpr
  have hex := npDensityTestFn_excess_power_le cv hg_meas hh_m hg_int hh_i hκ hφ
  rw [hsize_eq] at hex; rw [h_lag, integral_sub_mul hφ hφ_ah hg_int]; linarith
/-- **Specialization of Lemma 3 to mixture alternative densities $g = \int f_\theta \, d\Omega$**
(`pot_power_fun_inner_loop_new`, `TestOpt.tex:1238-1288`) for any probability measure $\Omega$. -/
theorem pot_power_fun_inner_loop_prob {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {φ_ah : Y → ℝ}
    {Ω : Measure Θ} (hα : α ∈ Set.Ioo 0 1) (hΘ₀_meas : MeasurableSet Θ₀)
    (hφ_ah : φ_ah ∈ testSet Y) (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf_meas : Measurable
      (Function.uncurry f)) (hf_nonneg : ∀ θ y, 0 ≤ f θ y) (hf_one : ∀ θ, ∫ y, f θ y ∂ν = 1)
    (hΩ : IsProbabilityMeasure Ω) : (primalWapOptSet ν f Θ₀ α φ_ah (mixDensity f Ω)).Nonempty ∧
      primalWapVal ν f Θ₀ α φ_ah (mixDensity f Ω) = dualWapVal ν f Θ₀ α φ_ah (mixDensity f Ω) := by
  have hg_int := integrable_mixDensity_of_probDensity Ω hf_meas hf_nonneg hf_one
  exact ⟨nonempty_primalWapOptSet hα.1.le hφ_ah hg_int hf₀,
    primalWapVal_eq_dualWapVal hα.1.le hΘ₀_meas hφ_ah hg_int hf₀ hf_meas hf_nonneg hf_one⟩
/-! ### Section 3.3, Theorem 1: Minimax Power-Bound Equivalence -/

/-- **Section 3.3, Theorem 1** (`thm:WAP-max power bound equivalence`, `TestOpt.tex:395-403`):
for $\alpha \in (0, 1)$, $\varphi_{ah} \in \Phi$, and integrable densities, (1) maximin equals
minimax, (2) $\Phi^*$ and $\Delta_{M_1}^*$ are nonempty, and (3) every $\varphi^* \in \Phi^*$
maximizes WAP difference at every $\bar\Omega^* \in \Delta_{M_1}^*$. -/
theorem thm_wapMax_powerBound_equiv {Y Θ : Type*} [MeasurableSpace Y] {M₁ : ℕ} [NeZero M₁]
    {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah : Y → ℝ} (hα : α ∈ Set.Ioo 0 1) (hφ_ah : φ_ah ∈ testSet Y)
    (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf₁ : ∀ j, Integrable (f (θ₁ j)) ν) :
    sSup (minPowerDiff ν f θ₁ φ_ah '' levelTestSet ν f Θ₀ α) = sInf (outerObj ν f Θ₀ α θ₁ φ_ah ''
        unitSimplex M₁) ∧ (maximinTestSet ν f Θ₀ α θ₁ φ_ah).Nonempty ∧
      (minimaxWeightSet ν f Θ₀ α θ₁ φ_ah).Nonempty ∧ ∀ φStar ∈ maximinTestSet ν f Θ₀ α θ₁ φ_ah,
      ∀ ωStar ∈ minimaxWeightSet ν f Θ₀ α θ₁ φ_ah,
        discreteWapDiff ν f θ₁ φ_ah ωStar φStar = outerObj ν f Θ₀ α θ₁ φ_ah ωStar := by
  have h1 := discrete_minimax_powerDiff hα.1.le hφ_ah hf₀ hf₁
  simp_rw [← minPowerDiff_eq_sInf_discreteWapDiff] at h1
  have hlsc : LowerSemicontinuous (outerObj ν f Θ₀ α θ₁ φ_ah) := fun ω y hy ↦ by
    dsimp only at hy; rw [outerObj_def] at hy; obtain ⟨_, ⟨φ₀, hφ₀, rfl⟩, hy_lt⟩ := (lt_csSup_iff
      (bddAbove_discreteWapDiff f Θ₀ α θ₁ ω hφ_ah hf₁) ((nonempty_levelTestSet ν f Θ₀
        hα.1.le).image _)).mp hy
    have hc : Continuous (fun ω' ↦ discreteWapDiff ν f θ₁ φ_ah ω' φ₀) := by
      simp_rw [discreteWapDiff_def]
      exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds hy_lt] with ω' hω'
    rw [outerObj_def]; exact hω'.trans_le (le_csSup (bddAbove_discreteWapDiff f Θ₀ α θ₁ ω' hφ_ah
      hf₁) ⟨φ₀, hφ₀, rfl⟩)
  obtain ⟨ωS, hωS, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn
    (nonempty_unitSimplex M₁) (isCompact_unitSimplex M₁)
  refine ⟨h1, nonempty_maximinTestSet hα.1.le hφ_ah hf₀ hf₁, ⟨ωS, (mem_minimaxWeightSet_iff).mpr
    ⟨hωS, le_antisymm (le_csInf ((nonempty_unitSimplex M₁).image _) fun _ ⟨_, hω, h⟩ ↦ h ▸ hmin
      hω) (csInf_le ⟨_, fun _ ⟨_, hω, h⟩ ↦ le_of_le_of_eq (hmin hω) h⟩ ⟨ωS, hωS, rfl⟩)⟩⟩,
    fun φS hφS ωS' hωS' ↦ ?_⟩
  have hφ_m := mem_maximinTestSet_iff.mp hφS; have hω_m := mem_minimaxWeightSet_iff.mp hωS'
  refine le_antisymm (outerObj_def ν f Θ₀ α θ₁ φ_ah ωS' ▸ le_csSup (bddAbove_discreteWapDiff f Θ₀ α
    θ₁ ωS' hφ_ah hf₁) ⟨φS, hφ_m.1, rfl⟩) ?_
  rw [hω_m.2, ← h1, ← hφ_m.2, minPowerDiff_eq_sInf_discreteWapDiff]
  refine csInf_le ⟨minPowerDiff ν f θ₁ φ_ah φS, fun _ ⟨ω, hω, h⟩ ↦ ?_⟩ ⟨ωS', hω_m.1, rfl⟩
  have hω' := mem_unitSimplex_iff.mp hω; rw [← h]; dsimp only; rw [discreteWapDiff_def]
  exact (by rw [← Finset.sum_mul, hω'.2, one_mul] : minPowerDiff ν f θ₁ φ_ah φS = ∑ j : Fin M₁,
    ω j * minPowerDiff ν f θ₁ φ_ah φS).trans_le (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (minPowerDiff_le ν f θ₁ φ_ah φS j) (hω'.1 j))

/-! ### Section 3.3, Theorem 2: Neyman–Pearson Power Envelope Uniqueness -/

private lemma npTest_maximizes_and_ae_unique {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {M₁ : ℕ} {ν : Measure Y} {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α cv : ℝ} {θ₁ : Fin M₁ → Θ}
    {φ_ah κ : Y → ℝ} {ωStar : Fin M₁ → ℝ} {Λ : Measure Θ} (hφ_ah : φ_ah ∈ testSet Y)
    (hf₁_meas : ∀ j, Measurable (f (θ₁ j))) (hf₁_int : ∀ j, Integrable (f (θ₁ j)) ν)
    (hlf : IsLeastFavorableDist ν f Θ₀ α (discreteMixDensity f θ₁ ωStar) Λ cv κ)
    (htie : ν {y | discreteMixDensity f θ₁ ωStar y = cv * mixDensity f Λ y} = 0) :
    let φNP := npDensityTestFn (discreteMixDensity f θ₁ ωStar) (mixDensity f Λ) cv κ
    φNP ∈ levelTestSet ν f Θ₀ α ∧ (∀ φ ∈ levelTestSet ν f Θ₀ α, discreteWapDiff ν f θ₁ φ_ah ωStar
      φ ≤ discreteWapDiff ν f θ₁ φ_ah ωStar φNP) ∧ (∀ φ ∈ levelTestSet ν f Θ₀ α,
      (∀ ψ ∈ levelTestSet ν f Θ₀ α, discreteWapDiff ν f θ₁ φ_ah ωStar ψ ≤
        discreteWapDiff ν f θ₁ φ_ah ωStar φ) → φ =ᵐ[ν] φNP) := by
  intro φNP; rcases (isLeastFavorableDist_iff).mp hlf with ⟨_, _, hmix⟩
  rcases (isLeastFavorableMix_iff).mp hmix with ⟨_, hh_i, hcv, _, hnp_l, hsize_eq, hsize_le⟩
  have hnp1 := (mem_levelTestSet_iff.mp hnp_l).1; refine ⟨hnp_l, fun φ hφ ↦ ?_, fun φ hφ hmax ↦ ?_⟩
  · rw [discreteWapDiff_eq_integral_discreteMixDensity ωStar hφ_ah (mem_levelTestSet_iff.mp hφ).1
      hf₁_int, discreteWapDiff_eq_integral_discreteMixDensity ωStar hφ_ah hnp1 hf₁_int]
    exact hmix.maximizes_wap_diff (measurable_discreteMixDensity ωStar hf₁_meas)
      (integrable_discreteMixDensity ωStar hf₁_int) hφ_ah hφ
  · have hφ1 := (mem_levelTestSet_iff.mp hφ).1; have hwap_le := hmax φNP hnp_l
    have hg_i := integrable_discreteMixDensity ωStar hf₁_int
    rw [discreteWapDiff_eq_integral_discreteMixDensity ωStar hφ_ah hnp1 hf₁_int,
      discreteWapDiff_eq_integral_discreteMixDensity ωStar hφ_ah hφ1 hf₁_int, integral_sub_mul
      hnp1 hφ_ah hg_i, integral_sub_mul hφ1 hφ_ah hg_i] at hwap_le
    have h2_nn := mul_nonneg hcv (sub_nonneg.mpr ((hsize_eq : _ = α) ▸ hsize_le φ hφ))
    filter_upwards [ae_zero_mul_diff_np hnp1 hφ1 hg_i hh_i (by linarith), ae_iff.mpr (by simpa
      using htie : ν {y | ¬discreteMixDensity f θ₁ ωStar y ≠ cv * mixDensity f Λ y} = 0)] with y
      hy hne_y
    exact (mul_eq_zero.mp hy).elim (fun h ↦ (sub_eq_zero.mp h).symm) fun h ↦ absurd
      (sub_eq_zero.mp h) hne_y
/-- **Section 3.3, Theorem 2** (`thm:N-P test power envelope`, `TestOpt.tex:425-437`):
for $\alpha \in (0, 1)$, if every minimax weight $\bar\Omega^* \in \Delta_{M_1}^*$ admits a
least-favorable distribution with $\nu$-null tie event, then (1) the Neyman–Pearson test is the
$\nu$-a.e.\ unique WAP maximizer at $\bar\Omega^*$, and (2) all maximin tests and LFD tests agree
$\nu$-almost everywhere. -/
theorem thm_npTest_powerEnvelope {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ] {M₁ : ℕ}
    [NeZero M₁] {ν : Measure Y} [SigmaFinite ν] {f : Θ → Y → ℝ} {Θ₀ : Set Θ} {α : ℝ}
    {θ₁ : Fin M₁ → Θ} {φ_ah : Y → ℝ} (hα : α ∈ Set.Ioo 0 1) (hφ_ah : φ_ah ∈ testSet Y)
    (hf₀ : ∀ θ ∈ Θ₀, Integrable (f θ) ν) (hf₁_meas : ∀ j, Measurable (f (θ₁ j)))
    (hf₁_int : ∀ j, Integrable (f (θ₁ j)) ν) (hlfd : ∀ ωStar ∈ minimaxWeightSet ν f Θ₀ α θ₁ φ_ah,
      ∃ (Λ : Measure Θ) (cv : ℝ) (κ : Y → ℝ), IsLeastFavorableDist ν f Θ₀ α (discreteMixDensity f
        θ₁ ωStar) Λ cv κ ∧ ν {y | discreteMixDensity f θ₁ ωStar y = cv * mixDensity f Λ y} = 0) :
    (∀ ωStar ∈ minimaxWeightSet ν f Θ₀ α θ₁ φ_ah, ∀ (Λ : Measure Θ) (cv : ℝ) (κ : Y → ℝ),
      IsLeastFavorableDist ν f Θ₀ α (discreteMixDensity f θ₁ ωStar) Λ cv κ → ν {y |
        discreteMixDensity f θ₁ ωStar y = cv * mixDensity f Λ y} = 0 →
      let φNP := npDensityTestFn (discreteMixDensity f θ₁ ωStar) (mixDensity f Λ) cv κ
      φNP ∈ levelTestSet ν f Θ₀ α ∧ (∀ φ ∈ levelTestSet ν f Θ₀ α,
        discreteWapDiff ν f θ₁ φ_ah ωStar φ ≤ discreteWapDiff ν f θ₁ φ_ah ωStar φNP) ∧
        (∀ φ ∈ levelTestSet ν f Θ₀ α, (∀ ψ ∈ levelTestSet ν f Θ₀ α, discreteWapDiff ν f θ₁ φ_ah
          ωStar ψ ≤ discreteWapDiff ν f θ₁ φ_ah ωStar φ) → φ =ᵐ[ν] φNP)) ∧
    (∀ φ₁ ∈ maximinTestSet ν f Θ₀ α θ₁ φ_ah, ∀ φ₂ ∈ maximinTestSet ν f Θ₀ α θ₁ φ_ah,
      φ₁ =ᵐ[ν] φ₂) ∧ (∀ φStar ∈ maximinTestSet ν f Θ₀ α θ₁ φ_ah,
      ∀ ω₁ ∈ minimaxWeightSet ν f Θ₀ α θ₁ φ_ah, ∀ (Λ₁ : Measure Θ) (cv₁ : ℝ) (κ₁ : Y → ℝ),
      IsLeastFavorableDist ν f Θ₀ α (discreteMixDensity f θ₁ ω₁) Λ₁ cv₁ κ₁ → ν {y |
        discreteMixDensity f θ₁ ω₁ y = cv₁ * mixDensity f Λ₁ y} = 0 → ∀ ω₂ ∈ minimaxWeightSet ν f
        Θ₀ α θ₁ φ_ah, ∀ (Λ₂ : Measure Θ) (cv₂ : ℝ) (κ₂ : Y → ℝ), IsLeastFavorableDist ν f Θ₀ α
        (discreteMixDensity f θ₁ ω₂) Λ₂ cv₂ κ₂ → ν {y | discreteMixDensity f θ₁ ω₂ y =
        cv₂ * mixDensity f Λ₂ y} = 0 →
      let φNP₁ := npDensityTestFn (discreteMixDensity f θ₁ ω₁) (mixDensity f Λ₁) cv₁ κ₁
      let φNP₂ := npDensityTestFn (discreteMixDensity f θ₁ ω₂) (mixDensity f Λ₂) cv₂ κ₂
      φStar =ᵐ[ν] φNP₁ ∧ φNP₁ =ᵐ[ν] φNP₂) := by
  have heq := thm_wapMax_powerBound_equiv hα hφ_ah hf₀ hf₁_int
  have hae (φS) (hφS : φS ∈ maximinTestSet ν f Θ₀ α θ₁ φ_ah) (ωS) (hωS : ωS ∈ minimaxWeightSet
      ν f Θ₀ α θ₁ φ_ah) {Λ : Measure Θ} {cv : ℝ} {κ : Y → ℝ} (hlf : IsLeastFavorableDist ν f Θ₀ α
      (discreteMixDensity f θ₁ ωS) Λ cv κ) (htie : ν {y | discreteMixDensity f θ₁ ωS y =
      cv * mixDensity f Λ y} = 0) : φS =ᵐ[ν] npDensityTestFn (discreteMixDensity f θ₁ ωS)
      (mixDensity f Λ) cv κ := (npTest_maximizes_and_ae_unique hφ_ah hf₁_meas hf₁_int hlf htie).2.2
    φS (mem_maximinTestSet_iff.mp hφS).1 fun ψ hψ ↦ (heq.2.2.2 φS hφS ωS hωS).symm ▸
      (outerObj_def ν f Θ₀ α θ₁ φ_ah ωS ▸ le_csSup (bddAbove_discreteWapDiff f Θ₀ α θ₁ ωS hφ_ah
        hf₁_int) ⟨ψ, hψ, rfl⟩)
  refine ⟨fun _ _ _ _ _ hlf htie ↦ npTest_maximizes_and_ae_unique hφ_ah hf₁_meas hf₁_int hlf htie,
    fun φ₁ hφ₁ φ₂ hφ₂ ↦ ?_, fun φS hφS ω₁ hω₁ Λ₁ cv₁ κ₁ hlf₁ htie₁ ω₂ hω₂ Λ₂ cv₂ κ₂ hlf₂ htie₂ ↦
      ⟨hae φS hφS ω₁ hω₁ hlf₁ htie₁, (hae φS hφS ω₁ hω₁ hlf₁ htie₁).symm.trans
        (hae φS hφS ω₂ hω₂ hlf₂ htie₂)⟩⟩
  obtain ⟨ωS, hωS⟩ := heq.2.2.1; obtain ⟨Λ, cv, κ, hlf, htie⟩ := hlfd ωS hωS
  exact (hae φ₁ hφ₁ ωS hωS hlf htie).trans (hae φ₂ hφ₂ ωS hωS hlf htie).symm
end Papers.arxiv_2512_19843
