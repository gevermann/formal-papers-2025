module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Te Li, Le Zhang, "Enhanced dissipation and
   Taylor dispersion by a parallel shear flow in an infinite cylinder with unbounded cross
   section", arXiv:2510.13097 (v1), https://arxiv.org/abs/2510.13097. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.PseudospectralDecay
public import Papers.arxiv_2510_13097.SobolevMultiplier

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Neumann Shear Operator, Lumer–Phillips Semigroup, and Cutoff Multiplier Bounds
Formalizes `H_{ν,k} = -ν Δ_y + i k v(y)` on `L²(Ω)`, `\eqref{numrange}`, `\eqref{H is accretive}`,
`m`-dissipativity, `shearSemigroup`, Lemma 1.3, `fullModeShearSemigroup`, and
cutoff bounds `\eqref{imaginary part}` & `\eqref{outside}` (`arXiv:2510.13097v1`). -/

public section
noncomputable section
namespace Papers.arxiv_2510_13097

open Filter MagneticSchrodinger MagneticSchrodinger.ComplexW12 MeasureTheory Metric Set TauCeti
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology
private abbrev μΩ {E : Type*} [TopologicalSpace E] [MeasureSpace E] (Ω : Opens E) : Measure E :=
  volume.restrict (Ω : Set E)
private abbrev L2Ω {E : Type*} [TopologicalSpace E] [MeasureSpace E] (Ω : Opens E) : Type _ :=
  Lp ℂ 2 (μΩ Ω)
/-! ### Section 1: Sesquilinear weak-gradient inner product -/
section ComplexGradInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
/-- Sesquilinear weak-gradient inner product `⟪∇ φ, ∇ g⟫_{L²(Ω)}` on `ComplexW12 μ Ω`. -/
def complexGradInner (φ g : ComplexW12 μ Ω) : ℂ := ⟪φ, g⟫_ℂ - ⟪toLp φ, toLp g⟫_ℂ
theorem complexGradInner_def (φ g : ComplexW12 μ Ω) :
    complexGradInner φ g = ⟪φ, g⟫_ℂ - ⟪ComplexW12.toLp φ, ComplexW12.toLp g⟫_ℂ := by rfl
private lemma w1p_value_add (u w : W1p μ Ω 2) : W1p.value (u + w) = W1p.value u + W1p.value w := by
  simp [← W1p.valueL_apply]
private lemma w1p_inner_eq_value_add_gradient (u w : W1p μ Ω 2) :
    ⟪u, w⟫_ℝ = ⟪W1p.value u, W1p.value w⟫_ℝ + ⟪W1p.gradient u, W1p.gradient w⟫_ℝ := by
  have n_uw := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u + w)
  rw [w1p_value_add, W1p.gradient_add] at n_uw; linarith [norm_add_sq_real u w,
    norm_add_sq_real (W1p.value u) (W1p.value w),
    norm_add_sq_real (W1p.gradient u) (W1p.gradient w),
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w]
private lemma re_inner_toLp_eq (φ g : ComplexW12 μ Ω) : (⟪toLp φ, toLp g⟫_ℂ).re =
    ⟪W1p.value φ.re, W1p.value g.re⟫_ℝ + ⟪W1p.value φ.im, W1p.value g.im⟫_ℝ := by
  have h1 := norm_add_sq (𝕜 := ℂ) (toLp φ) (toLp g); rw [RCLike.re_to_complex, ← map_add,
    norm_toLp_sq, norm_toLp_sq, norm_toLp_sq, re_add, im_add, w1p_value_add, w1p_value_add] at h1
  linarith [norm_add_sq_real (W1p.value φ.re) (W1p.value g.re),
    norm_add_sq_real (W1p.value φ.im) (W1p.value g.im)]
private lemma im_inner_toLp_eq (φ g : ComplexW12 μ Ω) : (⟪toLp φ, toLp g⟫_ℂ).im =
    ⟪W1p.value φ.re, W1p.value g.im⟫_ℝ - ⟪W1p.value φ.im, W1p.value g.re⟫_ℝ := by
  have him : (⟪toLp φ, toLp g⟫_ℂ).im = (⟪toLp (Complex.I • φ), toLp g⟫_ℂ).re := by
    rw [map_smul, inner_smul_left, Complex.conj_I]; simp [Complex.mul_re]
  rw [him, re_inner_toLp_eq]; simp only [re_smul, im_smul, Complex.I_re, Complex.I_im, zero_smul,
    one_smul, zero_sub, add_zero, ← W1p.valueL_apply, map_neg, inner_neg_left]; ring
theorem re_complexGradInner (φ g : ComplexW12 μ Ω) :
    (complexGradInner φ g).re = ⟪reGrad φ, reGrad g⟫_ℝ + ⟪imGrad φ, imGrad g⟫_ℝ := by
  simp only [complexGradInner_def, Complex.sub_re, re_inner, w1p_inner_eq_value_add_gradient,
    re_inner_toLp_eq, reGrad_apply, imGrad_apply]; ring
theorem im_complexGradInner (φ g : ComplexW12 μ Ω) :
    (complexGradInner φ g).im = ⟪reGrad φ, imGrad g⟫_ℝ - ⟪imGrad φ, reGrad g⟫_ℝ := by
  simp only [complexGradInner_def, Complex.sub_im, im_inner, w1p_inner_eq_value_add_gradient,
    im_inner_toLp_eq, reGrad_apply, imGrad_apply]; ring
@[simp] theorem complexGradInner_self (g : ComplexW12 μ Ω) :
    complexGradInner g g = ((complexGradNorm g ^ 2 : ℝ) : ℂ) := by
  refine Complex.ext ?_ (by rw [im_complexGradInner, real_inner_comm (imGrad g), sub_self]; rfl)
  rw [re_complexGradInner, complexGradNorm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, Complex.ofReal_re]
theorem complexGradInner_add_right (φ g₁ g₂ : ComplexW12 μ Ω) :
    complexGradInner φ (g₁ + g₂) = complexGradInner φ g₁ + complexGradInner φ g₂ := by
  simp only [complexGradInner_def, map_add, inner_add_right]; ring
theorem complexGradInner_smul_right (c : ℂ) (φ g : ComplexW12 μ Ω) :
    complexGradInner φ (c • g) = c * complexGradInner φ g := by
  simp only [complexGradInner_def, map_smul, inner_smul_right]; ring
theorem complexGradInner_add_left (φ₁ φ₂ g : ComplexW12 μ Ω) :
    complexGradInner (φ₁ + φ₂) g = complexGradInner φ₁ g + complexGradInner φ₂ g := by
  simp only [complexGradInner_def, map_add, inner_add_left]; ring
theorem complexGradInner_smul_left (c : ℂ) (φ g : ComplexW12 μ Ω) :
    complexGradInner (c • φ) g = starRingEnd ℂ c * complexGradInner φ g := by
  simp only [complexGradInner_def, map_smul, inner_smul_left]; ring
@[simp] theorem complexGradInner_zero_right (φ : ComplexW12 μ Ω) : complexGradInner φ 0 = 0 := by
  simpa using complexGradInner_smul_right 0 φ 0
theorem norm_complexGradInner_le (φ g : ComplexW12 μ Ω) :
    ‖complexGradInner φ g‖ ≤ complexGradNorm φ * complexGradNorm g := by
  set z := complexGradInner φ g; set u := z • φ
  have hrot : (complexGradInner u g).re = ‖z‖ ^ 2 := by
    rw [complexGradInner_smul_left, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]; rfl
  have hre : (complexGradInner u g).re ≤ complexGradNorm u * complexGradNorm g := by
    rw [re_complexGradInner]; refine (add_le_add (real_inner_le_norm _ _)
      (real_inner_le_norm _ _)).trans ?_
    rw [← sq_le_sq₀ (by positivity) (mul_nonneg (complexGradNorm_nonneg u)
      (complexGradNorm_nonneg g)), mul_pow, complexGradNorm_sq, complexGradNorm_sq]
    nlinarith [sq_nonneg (‖reGrad u‖ * ‖imGrad g‖ - ‖imGrad u‖ * ‖reGrad g‖)]
  rw [hrot, complexGradNorm_smul] at hre; exact (norm_nonneg z).eq_or_lt.elim
    (fun hz0 ↦ hz0 ▸ mul_nonneg (complexGradNorm_nonneg φ) (complexGradNorm_nonneg g))
    fun _ ↦ by nlinarith
end ComplexGradInner
/-! ### Section 2: Variational Neumann shear operator and numerical range -/
section ShearNeumannOperator
private lemma conj_mul_self_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
  rw [mul_comm, Complex.mul_conj']
private lemma norm_le_nat_add_one {E : Type*} [NormedAddCommGroup E] {y : E} {n : ℕ}
    (hn : Nat.floor ‖y‖ ≤ n) : ‖y‖ ≤ (n : ℝ) + 1 := by
  linarith [show (Nat.floor ‖y‖ : ℝ) ≤ (n : ℝ) by exact_mod_cast hn, Nat.lt_floor_add_one ‖y‖]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma exists_abs_le_on_closedBall_inter_closure {Ω : Opens E} {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closedBall (0 : E) R ∩ closure (Ω : Set E), |v y| ≤ M := by
  have hK := (isCompact_closedBall (0 : E) R).inter_right (isClosed_closure (s := (Ω : Set E)))
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (continuous_abs.comp_continuousOn
    (hv.mono inter_subset_right))).isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 0, le_max_right _ _, fun y hy ↦ ?_⟩
  simpa using (mem_closedBall_zero_iff.mp (hC ⟨y, hy, rfl⟩)).trans (le_max_left C 0)
variable [MeasurableSpace E] [BorelSpace E]
private lemma memLp_drift_of_isBoundedSupportW12 {Ω : Opens E} {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) {φ : ComplexW12 volume Ω}
    (hφ : IsBoundedSupportW12 Ω φ) : MemLp (fun y ↦ (v y : ℂ) * toLp φ y) 2 (μΩ Ω) := by
  rw [isBoundedSupportW12_iff] at hφ; obtain ⟨R, _, hae⟩ := hφ
  obtain ⟨M, hM_nn, hM⟩ := exists_abs_le_on_closedBall_inter_closure hv R
  have hvm := (Complex.continuous_ofReal.comp_continuousOn
    (hv.mono subset_closure)).aestronglyMeasurable Ω.isOpen.measurableSet (μ := volume)
  refine ((Lp.memLp (toLp φ)).const_smul M).of_le (hvm.mul (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [hae, ae_restrict_mem Ω.isOpen.measurableSet] with y hy0 hyΩ
  rcases lt_or_ge ‖y‖ R with hlt | hge
  · rw [Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg hM_nn]; exact mul_le_mul_of_nonneg_right
      (hM y ⟨mem_closedBall_zero_iff.mpr hlt.le, subset_closure hyΩ⟩) (norm_nonneg _)
  · rw [hy0 hge, mul_zero, norm_zero]; positivity
private lemma integrable_drift_of_isBoundedSupportW12 {Ω : Opens E} {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) {φ : ComplexW12 volume Ω}
    (hφ : IsBoundedSupportW12 Ω φ) (u : L2Ω Ω) :
    Integrable (fun y ↦ (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * u y)) (μΩ Ω) := by
  let ψ := (memLp_drift_of_isBoundedSupportW12 hv hφ).toLp _; refine (L2.integrable_inner ψ u).congr
    ((memLp_drift_of_isBoundedSupportW12 hv hφ).coeFn_toLp.mono fun y hy ↦ ?_)
  change ⟪ψ y, u y⟫_ℂ = _; rw [hy, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
private lemma toLp_ofTestFunction_ae {Ω : Opens E} (ψ : 𝓓(Ω, ℝ)) :
    ∀ᵐ x ∂μΩ Ω, toLp (ofTestFunction volume Ω ψ) x = (ψ x : ℂ) := by
  have h0 : W1p.value (0 : W1p volume Ω 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  filter_upwards [toLp_apply_ae (ofTestFunction volume Ω ψ), W1p.value_ofTestFunctionₗ_ae
    (mu := volume) (Omega := Ω) (p := 2) ψ, Lp.coeFn_zero ℝ 2 (μΩ Ω)] with x hx hψ hz
  rw [hx, rePart_apply, imPart_apply, re_ofTestFunction, im_ofTestFunction, hψ, h0, hz]; simp
private lemma isBoundedSupportW12_ofTestFunction {Ω : Opens E} (ψ : 𝓓(Ω, ℝ)) :
    IsBoundedSupportW12 Ω (ofTestFunction volume Ω ψ) := by
  obtain ⟨R₀, hR₀⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  refine (isBoundedSupportW12_iff Ω _).mpr ⟨max R₀ 0 + 1, by positivity,
    (toLp_ofTestFunction_ae ψ).mono fun x hx hRx ↦ ?_⟩
  have hx_not : x ∉ tsupport (ψ : E → ℝ) := fun hm ↦ by
    linarith [mem_closedBall_zero_iff.mp (hR₀ hm), le_max_left R₀ 0]
  rw [hx, image_eq_zero_of_notMem_tsupport hx_not, Complex.ofReal_zero]
private lemma eq_zero_of_forall_isBoundedSupportW12_inner_eq_zero {Ω : Opens E} {h : L2Ω Ω}
    (hh : ∀ φ : ComplexW12 volume Ω, IsBoundedSupportW12 Ω φ → ⟪toLp φ, h⟫_ℂ = 0) : h = 0 := by
  have hae_L (L : ℂ →L[ℝ] ℝ) : ∀ᵐ x ∂volume, x ∈ (Ω : Set E) → L (h x) = 0 :=
    Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (L.locallyIntegrableOn_comp (Lp.locallyIntegrableOn h (by simp))) fun g hg hgc hgs ↦ by
        let ψ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩; change (∫ x, g x • (L ∘ h) x) = 0
        have hind : ∫ x, g x • (L ∘ h) x = ∫ x in (Ω : Set E), g x • (L ∘ h) x := by
          rw [← integral_indicator Ω.isOpen.measurableSet]; congr 1; symm
          exact indicator_eq_self.mpr ((Function.support_smul_subset_left g (L ∘ h)).trans
            ((subset_tsupport g).trans hgs))
        rw [hind]; refine (integral_congr_ae (g := fun x ↦
          L ⟪toLp (ofTestFunction volume Ω ψ) x, h x⟫_ℂ)
            ((toLp_ofTestFunction_ae ψ).mono fun x hx ↦ ?_)).trans ?_
        · dsimp only; rw [hx, RCLike.inner_apply, Complex.conj_ofReal]
          change g x • L (h x) = L (h x * (g x : ℂ)); rw [mul_comm, ← Complex.real_smul, map_smul]
        · rw [L.integral_comp_comm (L2.integrable_inner _ h), ← L2.inner_def,
            hh _ (isBoundedSupportW12_ofTestFunction ψ), map_zero]
  apply Lp.ext; filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mpr (hae_L Complex.reCLM),
    (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (hae_L Complex.imCLM),
    Lp.coeFn_zero ℂ 2 (μΩ Ω)] with x hrx hix hz; rw [hz, Pi.zero_apply]; exact Complex.ext hrx hix
/-- Variational relation `f = H_{ν,k} u` on `L²(Ω)` (`\eqref{eq:Hdef}`). -/
def IsShearNeumannPair (Ω : Opens E) (ν k : ℝ) (v : E → ℝ)
    (u f : Lp ℂ 2 (volume.restrict (Ω : Set E))) : Prop :=
  ∃ g : ComplexW12 volume Ω, ComplexW12.toLp g = u ∧ ∀ φ : ComplexW12 volume Ω,
    IsBoundedSupportW12 Ω φ → ⟪ComplexW12.toLp φ, f⟫_ℂ = (ν : ℂ) * complexGradInner φ g +
      Complex.I * (k : ℂ) * ∫ y in (Ω : Set E),
        (v y : ℂ) * (starRingEnd ℂ (ComplexW12.toLp φ y) * u y)
theorem isShearNeumannPair_def (Ω : Opens E) (ν k : ℝ) (v : E → ℝ)
    (u f : Lp ℂ 2 (volume.restrict (Ω : Set E))) : IsShearNeumannPair Ω ν k v u f =
      ∃ g : ComplexW12 volume Ω, ComplexW12.toLp g = u ∧ ∀ φ : ComplexW12 volume Ω,
        IsBoundedSupportW12 Ω φ → ⟪ComplexW12.toLp φ, f⟫_ℂ = (ν : ℂ) * complexGradInner φ g +
          Complex.I * (k : ℂ) * ∫ y in (Ω : Set E),
            (v y : ℂ) * (starRingEnd ℂ (ComplexW12.toLp φ y) * u y) := by rfl
theorem IsShearNeumannPair.unique {Ω : Opens E} {ν k : ℝ} {v : E → ℝ}
    {u f₁ f₂ : Lp ℂ 2 (volume.restrict (Ω : Set E))} (h₁ : IsShearNeumannPair Ω ν k v u f₁)
    (h₂ : IsShearNeumannPair Ω ν k v u f₂) : f₁ = f₂ := by
  obtain ⟨g₁, hg₁, hφ₁⟩ := h₁; obtain ⟨g₂, hg₂, hφ₂⟩ := h₂
  obtain rfl := toLp_injective (hg₁.trans hg₂.symm)
  refine sub_eq_zero.mp (eq_zero_of_forall_isBoundedSupportW12_inner_eq_zero fun φ hφ ↦ ?_)
  rw [inner_sub_right, hφ₁ φ hφ, hφ₂ φ hφ, sub_self]
private lemma isShearNeumannPair_zero (Ω : Opens E) (ν k : ℝ) (v : E → ℝ) :
    IsShearNeumannPair Ω ν k v 0 0 := ⟨0, map_zero _, fun φ _ ↦ by
  have hz : ∫ y in (Ω : Set E), (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * (0 : L2Ω Ω) y) = 0 :=
    (integral_congr_ae ((Lp.coeFn_zero ℂ 2 (μΩ Ω)).mono fun y hy ↦ by
      dsimp only [L2Ω, μΩ] at hy; rw [hy, Pi.zero_apply, mul_zero, mul_zero])).trans
      (integral_zero E ℂ)
  rw [inner_zero_right, complexGradInner_zero_right, hz]; simp⟩
private lemma isShearNeumannPair_add {Ω : Opens E} {ν k : ℝ} {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) {u₁ f₁ u₂ f₂ : L2Ω Ω}
    (h₁ : IsShearNeumannPair Ω ν k v u₁ f₁) (h₂ : IsShearNeumannPair Ω ν k v u₂ f₂) :
    IsShearNeumannPair Ω ν k v (u₁ + u₂) (f₁ + f₂) := by
  obtain ⟨g₁, hg₁, hφ₁⟩ := h₁; obtain ⟨g₂, hg₂, hφ₂⟩ := h₂
  refine ⟨g₁ + g₂, by rw [map_add, hg₁, hg₂], fun φ hφ ↦ ?_⟩
  have ha := (integral_congr_ae ((Lp.coeFn_add u₁ u₂).mono fun y hy ↦ show
    (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * (u₁ + u₂) y) =
      (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * u₁ y) +
        (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * u₂ y) by
    rw [hy, Pi.add_apply]; ring)).trans (integral_add
      (integrable_drift_of_isBoundedSupportW12 hv hφ u₁)
      (integrable_drift_of_isBoundedSupportW12 hv hφ u₂))
  rw [inner_add_right, hφ₁ φ hφ, hφ₂ φ hφ, complexGradInner_add_right, ha]; ring
private lemma isShearNeumannPair_smul {Ω : Opens E} {ν k : ℝ} {v : E → ℝ} (c : ℂ) {u f : L2Ω Ω}
    (h : IsShearNeumannPair Ω ν k v u f) : IsShearNeumannPair Ω ν k v (c • u) (c • f) := by
  obtain ⟨g, hg, hφ⟩ := h; refine ⟨c • g, by rw [map_smul, hg], fun φ hφs ↦ ?_⟩
  have hs := (integral_congr_ae ((Lp.coeFn_smul c u).mono fun y hy ↦ show
    (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * (c • u) y) =
      c * ((v y : ℂ) * (starRingEnd ℂ (toLp φ y) * u y)) by
    rw [hy, Pi.smul_apply, smul_eq_mul]; ring)).trans (integral_const_mul c _)
  rw [inner_smul_right, hφ φ hφs, complexGradInner_smul_right, hs]; ring
/-- Variational Neumann shear operator `H_{ν,k} = -ν Δ_y + i k v(y)` (`\eqref{eq:Hdef}`). -/
def shearNeumannOperator (Ω : Opens E) (ν k : ℝ) {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) :
    Lp ℂ 2 (volume.restrict (Ω : Set E)) →ₗ.[ℂ] Lp ℂ 2 (volume.restrict (Ω : Set E)) where
  domain := ⟨⟨⟨{ u | ∃ f, IsShearNeumannPair Ω ν k v u f },
    fun ⟨_, hf₁⟩ ⟨_, hf₂⟩ ↦ ⟨_, isShearNeumannPair_add hv hf₁ hf₂⟩⟩,
    ⟨0, isShearNeumannPair_zero Ω ν k v⟩⟩, fun c _ ⟨_, hf⟩ ↦ ⟨_, isShearNeumannPair_smul c hf⟩⟩
  toFun := ⟨⟨fun u ↦ u.2.choose, fun u₁ u₂ ↦ ((u₁ + u₂).2.choose_spec).unique
    (isShearNeumannPair_add hv u₁.2.choose_spec u₂.2.choose_spec)⟩, fun c u ↦
    ((c • u).2.choose_spec).unique (isShearNeumannPair_smul c u.2.choose_spec)⟩
variable {Ω : Opens E} {ν k : ℝ} {v : E → ℝ}
private lemma toLp_radialCutoffSMul_ae {R : ℝ} (hR : 0 < R) (g : ComplexW12 volume Ω) :
    ∀ᵐ y ∂μΩ Ω, toLp (radialCutoffSMul hR g) y = (radialCutoff R y : ℂ) * toLp g y := by
  simpa only [radialCutoffSMul_def] using toLp_complexW12LipschitzSMul_ae zero_le_one
    (fun x _ ↦ abs_radialCutoff_le_one R x) (lipschitzWith_radialCutoff hR).lipschitzOnWith g
private lemma tendsto_complexGradInner_radialCutoffSMul (h g : ComplexW12 volume Ω) :
    Tendsto (fun n : ℕ ↦ complexGradInner (radialCutoffSMul (Nat.cast_add_one_pos n) h) g)
      atTop (𝓝 (complexGradInner h g)) := by
  have ht := tendsto_radialCutoffSMul_nat h; exact (ht.inner tendsto_const_nhds).sub
    (((toLp.continuous.tendsto h).comp ht).inner tendsto_const_nhds)
theorem exists_complexW12_of_mem_shearNeumannOperator_domain
    {hv : ContinuousOn v (closure (Ω : Set E))} {u : Lp ℂ 2 (volume.restrict (Ω : Set E))}
    (hu : u ∈ (shearNeumannOperator Ω ν k hv).domain) :
    ∃ g : ComplexW12 volume Ω, ComplexW12.toLp g = u := by obtain ⟨_, g, hg, _⟩ := hu; exact ⟨g, hg⟩
variable (hv : ContinuousOn v (closure (Ω : Set E)))
theorem mem_shearNeumannOperator_domain_iff {u : Lp ℂ 2 (volume.restrict (Ω : Set E))} :
    u ∈ (shearNeumannOperator Ω ν k hv).domain ↔ ∃ f, IsShearNeumannPair Ω ν k v u f := by rfl
theorem shearNeumannOperator_apply_iff (u : (shearNeumannOperator Ω ν k hv).domain)
    (f : Lp ℂ 2 (volume.restrict (Ω : Set E))) :
    shearNeumannOperator Ω ν k hv u = f ↔ IsShearNeumannPair Ω ν k v (u : Lp ℂ 2 _) f := by
  exact ⟨fun h ↦ h ▸ u.2.choose_spec, fun hf ↦ u.2.choose_spec.unique hf⟩
theorem isShearNeumannPair_shearNeumannOperator (u : (shearNeumannOperator Ω ν k hv).domain) :
    IsShearNeumannPair Ω ν k v (u : Lp ℂ 2 _) (shearNeumannOperator Ω ν k hv u) :=
  (shearNeumannOperator_apply_iff hv u _).mp rfl
private lemma tendsto_drift_shearNeumannOperator (u : (shearNeumannOperator Ω ν k hv).domain)
    {g : ComplexW12 volume Ω} (hg : toLp g = u.1) :
    Tendsto (fun n : ℕ ↦ Complex.I * (k : ℂ) * ((∫ y in (Ω : Set E),
      radialCutoff ((n : ℝ) + 1) y * (v y * ‖u.1 y‖ ^ 2) : ℝ) : ℂ)) atTop
        (𝓝 (⟪u.1, shearNeumannOperator Ω ν k hv u⟫_ℂ -
          (ν : ℂ) * ((complexGradNorm g ^ 2 : ℝ) : ℂ))) := by
  obtain ⟨g', hg', hpair⟩ := isShearNeumannPair_shearNeumannOperator hv u
  obtain rfl := toLp_injective (hg'.trans hg.symm); let u₀ : L2Ω Ω := u.1
  have htoLp_g := (toLp.continuous.tendsto g').comp (tendsto_radialCutoffSMul_nat g')
  have hcg := tendsto_complexGradInner_radialCutoffSMul g' g'
  rw [hg'] at htoLp_g; rw [complexGradInner_self] at hcg
  refine ((htoLp_g.inner tendsto_const_nhds).sub (hcg.const_mul (ν : ℂ))).congr fun n ↦ ?_
  let hRn : 0 < (n : ℝ) + 1 := Nat.cast_add_one_pos n; dsimp only [Function.comp_apply]
  rw [hpair _ (isBoundedSupportW12_radialCutoffSMul hRn g'), add_sub_cancel_left]; congr 1
  refine (integral_congr_ae ((toLp_radialCutoffSMul_ae hRn g').mono
    fun y hy ↦ ?_)).trans integral_ofReal
  change _ = ((radialCutoff ((n : ℝ) + 1) y * (v y * ‖u.1 y‖ ^ 2) : ℝ) : ℂ)
  rw [hy, hg', map_mul, Complex.conj_ofReal, mul_assoc _ (starRingEnd ℂ _),
    conj_mul_self_eq_norm_sq]; push_cast; ring
/-- **Real part of the numerical range (`\eqref{numrange}`, first identity)**. -/
theorem re_inner_shearNeumannOperator (u : (shearNeumannOperator Ω ν k hv).domain)
    {g : ComplexW12 volume Ω} (hg : ComplexW12.toLp g = u.1) :
    (⟪u.1, shearNeumannOperator Ω ν k hv u⟫_ℂ).re = ν * complexGradNorm g ^ 2 := by
  have heq := tendsto_nhds_unique ((Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_drift_shearNeumannOperator hv u hg)).congr fun _ ↦ by simp [Complex.mul_re])
    (tendsto_const_nhds (x := (0 : ℝ)))
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at heq; linarith
/-- **Shifted accretivity gradient bound (`\eqref{H is accretive}`)**. -/
theorem nu_mul_complexGradNorm_sq_le_shifted (ω : ℝ) (u : (shearNeumannOperator Ω ν k hv).domain)
    {g : ComplexW12 volume Ω} (hg : ComplexW12.toLp g = u.1) :
    ν * complexGradNorm g ^ 2 ≤
      ‖shearNeumannOperator Ω ν k hv u - ((ω : ℂ) * Complex.I) • u.1‖ * ‖u.1‖ := by
  let u₀ : L2Ω Ω := u.1; set w := shearNeumannOperator Ω ν k hv u - ((ω : ℂ) * Complex.I) • u₀
  have hre : (⟪u₀, w⟫_ℂ).re = ν * complexGradNorm g ^ 2 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re,
      re_inner_shearNeumannOperator hv u hg]; simp [sq, Complex.mul_re]
  exact hre.symm.trans_le ((Complex.re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans_eq (mul_comm _ _)))
/-- **Imaginary part of the numerical range (`\eqref{numrange}`, second identity)**. -/
theorem im_inner_shearNeumannOperator (u : (shearNeumannOperator Ω ν k hv).domain)
    {g : ComplexW12 volume Ω} (hg : ComplexW12.toLp g = u.1)
    (hint : Integrable (fun y ↦ v y * ‖u.1 y‖ ^ 2) (volume.restrict (Ω : Set E))) :
    (⟪u.1, shearNeumannOperator Ω ν k hv u⟫_ℂ).im =
      k * ∫ y in (Ω : Set E), v y * ‖u.1 y‖ ^ 2 := by
  let u₀ : L2Ω Ω := u.1; have hint_tend := tendsto_integral_of_dominated_convergence
    (F := fun n y ↦ radialCutoff ((n : ℝ) + 1) y * (v y * ‖u₀ y‖ ^ 2))
    (f := fun y ↦ v y * ‖u₀ y‖ ^ 2) (fun y ↦ ‖v y * ‖u₀ y‖ ^ 2‖)
    (fun n ↦ (lipschitzWith_radialCutoff
      (Nat.cast_add_one_pos n)).continuous.aestronglyMeasurable.mul hint.1) hint.norm
    (fun n ↦ ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_radialCutoff_le_one _ y))
    (ae_of_all _ fun y ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop (Nat.floor ‖y‖)).mono
      fun n hn ↦ by dsimp only; rw [radialCutoff_eq_one_of_norm_le (Nat.cast_add_one_pos n)
        (norm_le_nat_add_one hn), one_mul]))
  have heq := tendsto_nhds_unique ((Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_drift_shearNeumannOperator hv u hg)).congr fun _ ↦ by simp [Complex.mul_im, u₀])
    (hint_tend.const_mul k)
  rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, mul_zero, sub_zero] at heq
  exact heq
end ShearNeumannOperator
/-! ### Section 3: `m`-dissipativity, Lumer–Phillips semigroup, Lemma 1.3, and gauge shift -/
section LumerPhillipsAndSemigroup
private lemma inclusionInDoubleDual_surjective_complex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ V) := fun Φ ↦ by
  let ℓ : StrongDual ℂ V := LinearMap.mkContinuous
    ⟨⟨fun w ↦ starRingEnd ℂ (Φ (InnerProductSpace.toDual ℂ V w)), fun _ _ ↦ by simp⟩,
      fun _ _ ↦ by simp [map_smulₛₗ]⟩ ‖Φ‖ fun w ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [RCLike.norm_conj]
      exact (Φ.le_opNorm _).trans (by rw [LinearIsometryEquiv.norm_map])
  let z := (InnerProductSpace.toDual ℂ V).symm ℓ; refine ⟨z, ContinuousLinearMap.ext fun f ↦ ?_⟩
  change f z = Φ f; rw [← (InnerProductSpace.toDual ℂ V).apply_symm_apply f,
    InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    ← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℂ V).apply_symm_apply ℓ]
  change starRingEnd ℂ (starRingEnd ℂ (Φ _)) = _; simp
private def clampPotential {E} (N : ℝ) (v : E → ℝ) (y : E) : ℝ := max (-N) (min N (v y))
private lemma clampPotential_eq_of_abs_le {E} {N : ℝ} {v : E → ℝ} {y : E} (hy : |v y| ≤ N) :
    clampPotential N v y = v y := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy; simp only [clampPotential, min_eq_right h2, max_eq_right h1]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma memLp_bdd_mul_lp {Ω : Opens E} {b : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbm : AEStronglyMeasurable b (μΩ Ω)) (hb : ∀ᵐ y ∂μΩ Ω, |b y| ≤ M) (u : L2Ω Ω) :
    MemLp (fun y ↦ (b y : ℂ) * u y) 2 (μΩ Ω) :=
  ((Lp.memLp u).const_smul M).of_le
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hbm).mul (Lp.aestronglyMeasurable u))
    (hb.mono fun _ hy ↦ by rw [Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_smul, Real.norm_of_nonneg hM]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _))
private def bddMulCLM {Ω : Opens E} {b : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbm : AEStronglyMeasurable b (μΩ Ω)) (hb : ∀ᵐ y ∂μΩ Ω, |b y| ≤ M) : L2Ω Ω →L[ℂ] L2Ω Ω :=
  let mLp := memLp_bdd_mul_lp hM hbm hb
  LinearMap.mkContinuous ⟨⟨fun u ↦ (mLp u).toLp _, fun u₁ u₂ ↦ Lp.ext <| by
    filter_upwards [(mLp (u₁ + u₂)).coeFn_toLp, Lp.coeFn_add ((mLp u₁).toLp _) ((mLp u₂).toLp _),
      (mLp u₁).coeFn_toLp, (mLp u₂).coeFn_toLp, Lp.coeFn_add u₁ u₂] with y h12 ha h1 h2 hu
    rw [h12, ha, Pi.add_apply, h1, h2, hu, Pi.add_apply, mul_add]⟩, fun c u ↦ Lp.ext <| by
    filter_upwards [(mLp (c • u)).coeFn_toLp, Lp.coeFn_smul c ((mLp u).toLp _),
      (mLp u).coeFn_toLp, Lp.coeFn_smul c u] with y hcu hcs hu hsu
    rw [RingHom.id_apply, hcu, hcs, Pi.smul_apply, hu, hsu, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]; ring⟩ M fun u ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; refine (Lp.norm_le_norm_of_ae_le (g := M • u)
      ?_).trans (by rw [norm_smul, Real.norm_of_nonneg hM])
    filter_upwards [(mLp u).coeFn_toLp, Lp.coeFn_smul M u, hb] with y hy hs hby
    rw [hy, hs, Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg hM]; exact mul_le_mul_of_nonneg_right hby (norm_nonneg _)
private lemma inner_bddMulCLM_eq_integral {Ω : Opens E} {b : E → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbm : AEStronglyMeasurable b (μΩ Ω)) (hb : ∀ᵐ y ∂μΩ Ω, |b y| ≤ M) (φ u : L2Ω Ω) :
    ⟪φ, bddMulCLM hM hbm hb u⟫_ℂ = ∫ y in (Ω : Set E), (b y : ℂ) * (starRingEnd ℂ (φ y) * u y) := by
  rw [L2.inner_def]; refine integral_congr_ae <| (memLp_bdd_mul_lp hM hbm hb u).coeFn_toLp.mono
    fun y hy ↦ ?_
  change ⟪φ y, (memLp_bdd_mul_lp hM hbm hb u).toLp _ y⟫_ℂ = _; rw [hy, RCLike.inner_apply]; ring
private lemma exists_truncated_laxMilgram {Ω : Opens E} {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) (F : L2Ω Ω) (n : ℕ) :
    ∃ g : ComplexW12 volume Ω, ‖g‖ ≤ (min 1 ν)⁻¹ * ‖F‖ ∧ ∀ φ : ComplexW12 volume Ω,
      ⟪toLp φ, toLp g⟫_ℂ + (ν : ℂ) * complexGradInner φ g + Complex.I * (k : ℂ) *
        ∫ y in (Ω : Set E), (clampPotential (n : ℝ) v y : ℂ) *
          (starRingEnd ℂ (toLp φ y) * toLp g y) = ⟪toLp φ, F⟫_ℂ := by
  let X := L2Ω Ω; let V := ComplexW12 volume Ω; let _ := InnerProductSpace.rclikeToReal ℂ V
  have hbn_m : AEStronglyMeasurable (clampPotential (n : ℝ) v) (μΩ Ω) :=
    ((continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
      (hv.mono subset_closure)).aestronglyMeasurable Ω.isOpen.measurableSet
  have hbn_le : ∀ᵐ y ∂μΩ Ω, |clampPotential (n : ℝ) v y| ≤ (n : ℝ) := ae_of_all _ fun _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le ((neg_nonpos.mpr n.cast_nonneg).trans n.cast_nonneg)
      (min_le_left _ _)⟩
  let M_op := bddMulCLM (Nat.cast_nonneg n) hbn_m hbn_le; let T_op : V →L[ℂ] X :=
    ((1 - (ν : ℂ)) • ContinuousLinearMap.id ℂ X + (Complex.I * (k : ℂ)) • M_op).comp toLp
  let Cform (φ w : V) : ℂ := ⟪φ, (ν : ℂ) • w⟫_ℂ + ⟪toLp φ, T_op w⟫_ℂ
  have hCform_eq (φ w : V) : Cform φ w = ⟪toLp φ, toLp w⟫_ℂ + (ν : ℂ) * complexGradInner φ w +
      Complex.I * (k : ℂ) * ⟪toLp φ, M_op (toLp w)⟫_ℂ := by
    simp only [Cform, T_op, complexGradInner_def, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right]; ring
  let B_raw : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun w φ ↦ (Cform φ w).re)
    (fun _ _ _ ↦ by simp only [Cform, smul_add, map_add, inner_add_right, Complex.add_re]; ring)
    (fun _ _ _ ↦ by simp only [Cform, ← Complex.coe_smul, map_smul, inner_smul_right,
      Complex.add_re, Complex.re_ofReal_mul]; ring)
    (fun _ _ _ ↦ by simp only [Cform, map_add, inner_add_left, Complex.add_re]; ring)
    (fun _ _ _ ↦ by simp only [Cform, ← Complex.coe_smul, map_smul, inner_smul_left,
      Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]; ring)
  let B : V →L[ℝ] V →L[ℝ] ℝ := LinearMap.mkContinuous₂ B_raw (ν + ‖T_op‖) fun w φ ↦ by
    rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    have h1 := norm_inner_le_norm (𝕜 := ℂ) φ ((ν : ℂ) • w)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hν.le] at h1
    nlinarith [norm_inner_le_norm (𝕜 := ℂ) (toLp φ) (T_op w), norm_toLp_le φ, T_op.le_opNorm w,
      norm_nonneg (T_op w), norm_nonneg φ]
  let c₀ : ℝ := min 1 ν; have hc₀ : 0 < c₀ := lt_min one_pos hν
  have hB_self (w : V) : c₀ * ‖w‖ * ‖w‖ ≤ B w w := by
    change c₀ * ‖w‖ * ‖w‖ ≤ (Cform w w).re; rw [hCform_eq]
    have hm_im : (⟪toLp w, M_op (toLp w)⟫_ℂ).im = 0 := by
      rw [inner_bddMulCLM_eq_integral (Nat.cast_nonneg n) hbn_m hbn_le, show ∫ y in (Ω : Set E),
        (clampPotential (n : ℝ) v y : ℂ) * (starRingEnd ℂ (toLp w y) * toLp w y) =
        ((∫ y in (Ω : Set E), clampPotential (n : ℝ) v y * ‖toLp w y‖ ^ 2 : ℝ) : ℂ) from
        (integral_congr_ae (ae_of_all _ fun y ↦ by
          rw [conj_mul_self_eq_norm_sq]; push_cast; rfl)).trans integral_ofReal, Complex.ofReal_im]
    have hre_toLp : (⟪toLp w, toLp w⟫_ℂ).re = ‖toLp w‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (toLp w)
    rw [complexGradInner_self]
    simp only [Complex.add_re, Complex.mul_re, hre_toLp, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hm_im, mul_zero, zero_mul, sub_zero, add_zero]
    nlinarith [norm_sq_eq_norm_toLp_sq_add_complexGradNorm_sq w, min_le_left 1 ν, min_le_right 1 ν,
      sq_nonneg ‖toLp w‖, sq_nonneg (complexGradNorm w), sq ‖w‖]
  have hcoer : IsCoercive B := ⟨c₀, hc₀, hB_self⟩
  let g : V := hcoer.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm
    (Complex.reCLM.comp (((innerSL ℂ F).comp toLp).restrictScalars ℝ)))
  have hB_sol (φ : V) : (Cform φ g).re = (⟪toLp φ, F⟫_ℂ).re := by
    change B g φ = _; rw [← hcoer.continuousLinearEquivOfBilin_apply,
      hcoer.continuousLinearEquivOfBilin.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
    change (⟪F, toLp φ⟫_ℂ).re = _; rw [← Complex.conj_re, inner_conj_symm]
  have hC_sol (φ : V) : Cform φ g = ⟪toLp φ, F⟫_ℂ := by
    apply Complex.ext (hB_sol φ); have hI := hB_sol (Complex.I • φ)
    rw [show Cform (Complex.I • φ) g = -Complex.I * Cform φ g by
      simp only [Cform, map_smul, inner_smul_left, Complex.conj_I]; ring,
      map_smul, inner_smul_left, Complex.conj_I] at hI; simpa [Complex.mul_re] using hI
  refine ⟨g, ?_, fun φ ↦ ?_⟩
  · have h1 := (hB_self g).trans ((hB_sol g).le.trans ((Complex.re_le_norm _).trans
      ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_toLp_le g) (norm_nonneg F)))))
    exact (norm_nonneg g).eq_or_lt.elim (fun hg0 ↦ hg0 ▸ by positivity) fun _ ↦
      (le_inv_mul_iff₀ hc₀).mpr (by nlinarith)
  · rw [← inner_bddMulCLM_eq_integral (Nat.cast_nonneg n) hbn_m hbn_le, ← hCform_eq, hC_sol]
/-- **Maximal dissipativity of `-H_{ν,k}`** on `L²(Ω)` for `ν > 0` and `v ∈ C(Ω̄)`. -/
theorem isMDissipative_neg_shearNeumannOperator (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ)
    {v : E → ℝ} (hv : ContinuousOn v (closure (Ω : Set E))) :
    Semigroups.IsMDissipative ((-shearNeumannOperator Ω ν k hv).restrictScalars ℝ) := by
  let H := shearNeumannOperator Ω ν k hv; let X := L2Ω Ω; let V := ComplexW12 volume Ω
  have hdiss : Semigroups.IsDissipative ((-H).restrictScalars ℝ) := fun lam hlam x ↦ by
    have hxH : (x : X) ∈ H.domain := (LinearPMap.mem_restrictScalars_domain ℝ (-H)).mp x.2
    obtain ⟨g, hg⟩ := exists_complexW12_of_mem_shearNeumannOperator_domain hxH
    have hadd : lam • (x : X) - ((-H).restrictScalars ℝ) x = (lam : ℂ) • (x : X) + H ⟨x, hxH⟩ := by
      rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, sub_neg_eq_add,
        Complex.coe_smul]; rfl
    rw [hadd]; refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le,
      inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_ofReal_mul,
      re_inner_shearNeumannOperator hv ⟨(x : X), hxH⟩ hg]
    nlinarith [mul_nonneg hlam.le (mul_nonneg hν.le (sq_nonneg (complexGradNorm g))),
      sq_nonneg ‖H ⟨(x : X), hxH⟩‖]
  refine hdiss.isMDissipative one_pos fun F ↦ ?_
  choose g_seq hg_norm hg_eq using exists_truncated_laxMilgram hν k hv F
  obtain ⟨g, σ, hσ, hweak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded inclusionInDoubleDual_surjective_complex
      (isBounded_closedBall (x := (0 : V)) (r := (min 1 ν)⁻¹ * ‖F‖)))
    (u := g_seq) fun n ↦ mem_closedBall_zero_iff.mpr (hg_norm n)
  have hweak_eval (L : StrongDual ℂ V) : Tendsto (fun m ↦ L (g_seq (σ m))) atTop (𝓝 (L g)) :=
    ((WeakBilin.eval_continuous (topDualPairing ℂ V).flip L).tendsto _).comp hweak
  have hpair : IsShearNeumannPair Ω ν k v (toLp g) (F - toLp g) := by
    refine ⟨g, rfl, fun φ hφ ↦ ?_⟩; let ψ_φ : X := (memLp_drift_of_isBoundedSupportW12 hv hφ).toLp _
    obtain ⟨R, _, hae⟩ := (isBoundedSupportW12_iff Ω φ).mp hφ
    obtain ⟨M, _, hM⟩ := exists_abs_le_on_closedBall_inter_closure hv R
    let L_φ : StrongDual ℂ V := (innerSL ℂ (toLp φ)).comp toLp +
      (ν : ℂ) • (innerSL ℂ φ - (innerSL ℂ (toLp φ)).comp toLp) +
      (Complex.I * (k : ℂ)) • ((innerSL ℂ ψ_φ).comp toLp)
    have hL (w : V) : L_φ w = ⟪toLp φ, toLp w⟫_ℂ + (ν : ℂ) * complexGradInner φ w +
        Complex.I * (k : ℂ) * ∫ y in (Ω : Set E),
          (v y : ℂ) * (starRingEnd ℂ (toLp φ y) * toLp w y) := by
      simp only [L_φ, complexGradInner_def, add_apply, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]; congr 2
      rw [L2.inner_def]; refine (integral_congr_ae
        ((memLp_drift_of_isBoundedSupportW12 hv hφ).coeFn_toLp.mono fun y hy ↦ ?_)).symm
      change _ = ⟪ψ_φ y, _⟫_ℂ; rw [hy, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
    have hev : ∀ᶠ m in atTop, ⟪toLp φ, F⟫_ℂ = L_φ (g_seq (σ m)) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil M)] with m hm
      rw [hL, ← hg_eq (σ m) φ]; congr 2; refine integral_congr_ae ?_
      filter_upwards [hae, ae_restrict_mem Ω.isOpen.measurableSet] with y hy0 hyΩ
      rcases lt_or_ge ‖y‖ R with hlt | hge
      · have h2 : (Nat.ceil M : ℝ) ≤ (σ m : ℝ) := by exact_mod_cast hm.trans (hσ.id_le m)
        rw [clampPotential_eq_of_abs_le ((hM y ⟨mem_closedBall_zero_iff.mpr hlt.le,
          subset_closure hyΩ⟩).trans ((Nat.le_ceil M).trans h2))]
      · rw [hy0 hge, map_zero, zero_mul, mul_zero, mul_zero]
    have hlim := tendsto_nhds_unique (hweak_eval L_φ) (tendsto_const_nhds.congr' hev)
    rw [hL] at hlim; rw [inner_sub_right, ← hlim]; ring
  let uH : H.domain := ⟨toLp g, F - toLp g, hpair⟩
  refine ⟨⟨toLp g, (LinearPMap.mem_restrictScalars_domain ℝ (-H)).mpr uH.2⟩, ?_⟩
  dsimp only; rw [LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, one_smul]
  change toLp g - -H uH = F; rw [(shearNeumannOperator_apply_iff hv uH _).mpr hpair]; abel
theorem dense_shearNeumannOperator_domain (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) :
  Dense ((shearNeumannOperator Ω ν k hv).domain : Set (Lp ℂ 2 (volume.restrict (Ω : Set E)))) := by
  let H := shearNeumannOperator Ω ν k hv; let X := L2Ω Ω
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]; intro y hy
  obtain ⟨x, hx⟩ := (isMDissipative_neg_shearNeumannOperator Ω hν k hv).smul_sub_surjective
    one_pos y; dsimp only at hx
  have hxH : (x : X) ∈ H.domain := (LinearPMap.mem_restrictScalars_domain ℝ (-H)).mp x.2
  let xH : H.domain := ⟨(x : X), hxH⟩; obtain ⟨g, hg⟩ :=
    exists_complexW12_of_mem_shearNeumannOperator_domain hxH
  have hx_eq : (x : X) + H xH = y := by
    rwa [one_smul, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply, sub_neg_eq_add] at hx
  have hre : ‖(x : X)‖ ^ 2 + ν * complexGradNorm g ^ 2 = 0 := by
    have h1 := congrArg Complex.re ((Submodule.mem_orthogonal H.domain y).mp hy x hxH)
    rw [← hx_eq, inner_add_right, inner_self_eq_norm_sq_to_K, Complex.add_re,
      re_inner_shearNeumannOperator hv xH hg, Complex.zero_re] at h1; simpa [sq] using h1
  have hx0 : (x : X) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linarith [mul_nonneg hν.le (sq_nonneg (complexGradNorm g))]) (sq_nonneg _)))
  rw [← hx_eq, hx0, show xH = 0 from Subtype.ext hx0, H.map_zero, add_zero]
/-- The Lumer–Phillips contraction semigroup `e^{-t H_{ν,k}}` on `L²(Ω)` (`\eqref{eq:geq}`). -/
def shearSemigroup (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) :
    Semigroups.ContractionSemigroup (Lp ℂ 2 (volume.restrict (Ω : Set E))) :=
  (isMDissipative_neg_shearNeumannOperator Ω hν k hv).yosidaLimitSemigroup <| by
    rw [show (((-shearNeumannOperator Ω ν k hv).restrictScalars ℝ).domain : Set (L2Ω Ω)) =
      (shearNeumannOperator Ω ν k hv).domain from
      Set.ext fun _ ↦ LinearPMap.mem_restrictScalars_domain ℝ (-shearNeumannOperator Ω ν k hv)]
    exact dense_shearNeumannOperator_domain Ω hν k hv
/-- Horizontal-Fourier-mode advection-diffusion semigroup (`\eqref{eq:feq2}`–`\eqref{eq:geq}`). -/
def fullModeShearSemigroup (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E))) :
    Semigroups.StronglyContinuousSemigroup (Lp ℂ 2 (volume.restrict (Ω : Set E))) :=
  (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.expShift (ν * k ^ 2)
section SemigroupProps
variable (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : E → ℝ}
  (hv : ContinuousOn v (closure (Ω : Set E)))
theorem shearSemigroup_generator :
    (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.generator =
      (-shearNeumannOperator Ω ν k hv).restrictScalars ℝ :=
  Semigroups.IsMDissipative.yosidaLimitSemigroup_generator _ _
theorem shearSemigroup_isComplexLinear :
    (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.IsComplexLinear :=
  Semigroups.StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    (shearSemigroup_generator Ω hν k hv)
theorem shearSemigroup_complexGenerator :
    (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.complexGenerator
        (shearSemigroup_isComplexLinear Ω hν k hv) = -shearNeumannOperator Ω ν k hv :=
  Semigroups.StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _
    (shearSemigroup_generator Ω hν k hv)
/-- **Lemma 1.3**: Wei's quantitative decay bound for `shearSemigroup`. -/
theorem norm_shearSemigroup_realOperator_le_exp_pseudospectralAbscissa {t : ℝ} (ht : 0 ≤ t) :
    ‖(shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.realOperator t‖ ≤
      Real.exp (-t * (shearNeumannOperator Ω ν k hv).pseudospectralAbscissa + Real.pi / 2) := by
  have h := (shearSemigroup Ω hν k hv
    ).norm_realOperator_le_exp_neg_mul_pseudospectralAbscissa_add_pi_div_two
    (shearSemigroup_isComplexLinear Ω hν k hv) ht
  rwa [shearSemigroup_complexGenerator, LinearPMap.pseudospectralAbscissa_neg] at h
theorem fullModeShearSemigroup_def : fullModeShearSemigroup Ω hν k hv =
    (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.expShift (ν * k ^ 2) := by rfl
theorem fullModeShearSemigroup_realOperator_eq {t : ℝ} (ht : 0 ≤ t)
    (g₀ : Lp ℂ 2 (volume.restrict (Ω : Set E))) :
    (fullModeShearSemigroup Ω hν k hv).realOperator t g₀ = Real.exp (-ν * k ^ 2 * t) •
      (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.realOperator t g₀ := by
  rw [fullModeShearSemigroup_def,
    Semigroups.StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ _ t ht]
  congr 2; ring
theorem fullModeShearSemigroup_generator : (fullModeShearSemigroup Ω hν k hv).generator =
    LinearPMap.subScalar ((-shearNeumannOperator Ω ν k hv).restrictScalars ℝ) (ν * k ^ 2) := by
  rw [fullModeShearSemigroup_def, Semigroups.StronglyContinuousSemigroup.generator_expShift,
    shearSemigroup_generator]
end SemigroupProps
end LumerPhillipsAndSemigroup
/-! ### Section 4: Coti Zelati–Gallay cutoff multiplier bounds -/
section CutoffMultiplierBounds
private lemma radialCutoff_mono {E : Type*} [NormedAddCommGroup E] {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR : R₁ ≤ R₂) (y : E) : radialCutoff R₁ y ≤ radialCutoff R₂ y := by
  rw [radialCutoff_apply, radialCutoff_apply]; refine max_le_max le_rfl (min_le_min le_rfl ?_)
  linarith [div_le_div_of_nonneg_left (norm_nonneg y) hR₁ hR]
private lemma monotone_nonneg_integral_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → α → ℝ} {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (hF_int : ∀ n, Integrable (F n) μ)
    (hF_nn : ∀ n x, 0 ≤ F n x) (hF_mono : ∀ ⦃m n⦄, m ≤ n → ∀ x, F m x ≤ F n x)
    (hF_ev : ∀ x, ∃ N, ∀ n ≥ N, F n x = f x) (hF_le : ∀ n, ∫ x, F n x ∂μ ≤ B) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ B := by
  have hf_nn (x) : 0 ≤ f x := let ⟨N, hN⟩ := hF_ev x; hN N le_rfl ▸ hF_nn N x
  have hf_tend (x) : Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)) := let ⟨N, hN⟩ := hF_ev x
    tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ (hN n hn).symm)
  have hf_m := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hF_int n).1) (ae_of_all _ hf_tend)
  have hiSup (x) : (⨆ n, ENNReal.ofReal (F n x)) = ENNReal.ofReal (f x) := le_antisymm
    (iSup_le fun n ↦ let ⟨N, hN⟩ := hF_ev x; ENNReal.ofReal_le_ofReal
      (hN (max n N) (le_max_right n N) ▸ hF_mono (le_max_left n N) x))
    (let ⟨N, hN⟩ := hF_ev x; hN N le_rfl ▸ le_iSup (fun n ↦ ENNReal.ofReal (F n x)) N)
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal B := by
    simp_rw [← hiSup]; rw [lintegral_iSup' (fun n ↦ (hF_int n).1.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun x _ _ hmn ↦ ENNReal.ofReal_le_ofReal (hF_mono hmn x))]
    exact iSup_le fun n ↦ ofReal_integral_eq_lintegral_ofReal (hF_int n) (ae_of_all _ (hF_nn n)) ▸
      ENNReal.ofReal_le_ofReal (hF_le n)
  have hf_int : Integrable f μ := ⟨hf_m, (lintegral_congr fun x ↦
    Real.eNorm_eq_ofReal (hf_nn x)).trans_lt (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hf_int, (ENNReal.ofReal_le_ofReal_iff hB).mp
    (ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn) ▸ hlint)⟩
private lemma integrable_and_integral_abs_mul_norm_lp {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} (u : Lp ℝ 2 μ) (w : Lp F 2 μ) :
    Integrable (fun y ↦ |u y| * ‖w y‖) μ ∧ ∫ y, |u y| * ‖w y‖ ∂μ ≤ ‖u‖ * ‖w‖ := by
  let uₙ : Lp ℝ 2 μ := (Lp.memLp u).norm.toLp _; let wₙ : Lp ℝ 2 μ := (Lp.memLp w).norm.toLp _
  have hae : (fun y ↦ ⟪uₙ y, wₙ y⟫_ℝ) =ᵐ[μ] fun y ↦ |u y| * ‖w y‖ :=
    ((Lp.memLp u).norm.coeFn_toLp.and (Lp.memLp w).norm.coeFn_toLp).mono fun y ⟨hy1, hy2⟩ ↦ by
      dsimp only; rw [RCLike.inner_apply, conj_trivial, hy1, hy2]; simp [Real.norm_eq_abs, mul_comm]
  refine ⟨(L2.integrable_inner uₙ wₙ).congr hae, ?_⟩; rw [← integral_congr_ae hae, ← L2.inner_def]
  refine (real_inner_le_norm uₙ wₙ).trans_eq ?_; dsimp only [uₙ, wₙ]
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u),
    eLpNorm_norm _ (Lp.aestronglyMeasurable w), ← Lp.norm_def, ← Lp.norm_def]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma abs_im_complexGradInner_lipschitzSMul_le {Ω : Opens E} {χ : E → ℝ} {K : ℝ≥0}
    (hχ_bdd : ∀ y ∈ Ω, |χ y| ≤ 1) (hχ_lip : LipschitzOnWith K χ (Ω : Set E))
    (g : ComplexW12 volume Ω) :
    |(complexGradInner (complexW12LipschitzSMul zero_le_one hχ_bdd hχ_lip g) g).im| ≤
      (K : ℝ) * complexGradNorm g * ‖toLp g‖ := by
  let h := complexW12LipschitzSMul zero_le_one hχ_bdd hχ_lip g
  let u_re := W1p.value g.re; let u_im := W1p.value g.im; let g_re := reGrad g; let g_im := imGrad g
  obtain ⟨hi1, hb1⟩ := integrable_and_integral_abs_mul_norm_lp u_re g_im
  obtain ⟨hi2, hb2⟩ := integrable_and_integral_abs_mul_norm_lp u_im g_re
  change |(complexGradInner h g).im| ≤ _; rw [im_complexGradInner, L2.inner_def, L2.inner_def,
    ← integral_sub (L2.integrable_inner (reGrad h) g_im) (L2.integrable_inner (imGrad h) g_re),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi1.add hi2).const_mul (K : ℝ)) ?_).trans ?_
  · filter_upwards [reGrad_complexW12LipschitzSMul_ae zero_le_one hχ_bdd hχ_lip g,
      imGrad_complexW12LipschitzSMul_ae zero_le_one hχ_bdd hχ_lip g,
      ae_restrict_mem Ω.isOpen.measurableSet] with y hre him hyΩ
    have hc : ⟪g_im y, g_re y⟫_ℝ = ⟪g_re y, g_im y⟫_ℝ := real_inner_comm _ _
    change |⟪reGrad h y, g_im y⟫_ℝ - ⟪imGrad h y, g_re y⟫_ℝ| ≤
      (K : ℝ) * (|u_re y| * ‖g_im y‖ + |u_im y| * ‖g_re y‖)
    rw [hre, him, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hc,
      show χ y * ⟪g_re y, g_im y⟫_ℝ + u_re y * ⟪∇ χ y, g_im y⟫_ℝ -
        (χ y * ⟪g_re y, g_im y⟫_ℝ + u_im y * ⟪∇ χ y, g_re y⟫_ℝ) =
        u_re y * ⟪∇ χ y, g_im y⟫_ℝ - u_im y * ⟪∇ χ y, g_re y⟫_ℝ by ring]
    have hgK := norm_gradient_le_of_lipschitzOnWith hχ_lip y hyΩ
    have hp (c : ℝ) (w₀ : E) : |c * ⟪∇ χ y, w₀⟫_ℝ| ≤ (K : ℝ) * (|c| * ‖w₀‖) := by
      rw [abs_mul]; exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
        (abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgK
          (norm_nonneg _)) (abs_nonneg _))).trans_eq (by ring)
    linarith [abs_sub (u_re y * ⟪∇ χ y, g_im y⟫_ℝ) (u_im y * ⟪∇ χ y, g_re y⟫_ℝ),
      hp (u_re y) (g_im y), hp (u_im y) (g_re y)]
  · rw [integral_const_mul]; simp_rw [Pi.add_apply]; rw [integral_add hi1 hi2]
    have hcs : ‖u_re‖ * ‖g_im‖ + ‖u_im‖ * ‖g_re‖ ≤ complexGradNorm g * ‖toLp g‖ := by
      rw [← sq_le_sq₀ (by positivity) (mul_nonneg (complexGradNorm_nonneg g) (norm_nonneg _)),
        mul_pow, complexGradNorm_sq, norm_toLp_sq]
      nlinarith [sq_nonneg (‖u_re‖ * ‖g_re‖ - ‖u_im‖ * ‖g_im‖)]
    exact (mul_le_mul_of_nonneg_left ((add_le_add hb1 hb2).trans hcs)
      (NNReal.coe_nonneg K)).trans_eq (by ring)
section CGSection
variable {Ω : Opens E} (hΩ_conv : Convex ℝ (Ω : Set E)) {ν : ℝ} (hν : 0 < ν) {k : ℝ} (hk : k ≠ 0)
  {v : E → ℝ} (hv : ContinuousOn v (closure (Ω : Set E))) (m : ℕ) (lam : ℝ) {δ : ℝ} (hδ : 0 < δ)
  (u : (shearNeumannOperator Ω ν k hv).domain) {g : ComplexW12 volume Ω}
  (hg : ComplexW12.toLp g = u.1)
include hΩ_conv hν hk hδ hg
private lemma cgCutoff_drift_integrable_and_bound :
    Integrable (fun y ↦ cgCutoff (Ω : Set E) v m lam δ y * (v y - lam) * ‖u.1 y‖ ^ 2) (μΩ Ω) ∧
      |k| * ∫ y in (Ω : Set E), cgCutoff (Ω : Set E) v m lam δ y * (v y - lam) * ‖u.1 y‖ ^ 2 ≤
        ‖shearNeumannOperator Ω ν k hv u - (((k * lam : ℝ) : ℂ) * Complex.I) • u.1‖ * ‖u.1‖ +
          (ν / δ) * complexGradNorm g * ‖u.1‖ := by
  let u₀ : L2Ω Ω := u.1; let χ : E → ℝ := cgCutoff (Ω : Set E) v m lam δ
  set H_lam := shearNeumannOperator Ω ν k hv u - (((k * lam : ℝ) : ℂ) * Complex.I) • u₀
  have hχ_bdd : ∀ y ∈ Ω, |χ y| ≤ 1 := fun y _ ↦ abs_cgCutoff_le_one (Ω : Set E) v m lam hδ y
  have hχ_lip := lipschitzOnWith_cgCutoff hΩ_conv (hv.mono subset_closure) m lam hδ
  have hχ_nn := cgCutoff_mul_sub_nonneg (Ω : Set E) v m lam hδ; have hk_pos := abs_pos.mpr hk
  let h : ComplexW12 volume Ω := complexW12LipschitzSMul zero_le_one hχ_bdd hχ_lip g
  have hRn (n : ℕ) := Nat.cast_add_one_pos (α := ℝ) n; let ψ (n) := radialCutoffSMul (hRn n) h
  have htoLp_h_le : ‖toLp h‖ ≤ ‖u₀‖ := Lp.norm_le_norm_of_ae_le <| by
    filter_upwards [toLp_complexW12LipschitzSMul_ae zero_le_one hχ_bdd hχ_lip g,
      ae_restrict_mem Ω.isOpen.measurableSet] with y hy hyΩ
    rw [hy, hg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bdd y hyΩ)
  have hgrad_im_le : |(complexGradInner h g).im| ≤ (1 / δ) * complexGradNorm g * ‖u₀‖ := by
    have h1 := abs_im_complexGradInner_lipschitzSMul_le hχ_bdd hχ_lip g
    rwa [Real.coe_toNNReal (1 / δ) (by positivity), hg] at h1
  let F_n (n : ℕ) (y : E) := radialCutoff ((n : ℝ) + 1) y * (χ y * (v y - lam)) * ‖u₀ y‖ ^ 2
  have hF_nn (n : ℕ) (y : E) : 0 ≤ F_n n y :=
    mul_nonneg (mul_nonneg (radialCutoff_nonneg _ y) (hχ_nn y)) (sq_nonneg _)
  have hF_mono : ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → ∀ y, F_n m₁ y ≤ F_n m₂ y := fun m₁ _ hm y ↦
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (radialCutoff_mono (hRn m₁) (by linarith [(Nat.cast_le (α := ℝ)).mpr hm]) y) (hχ_nn y))
      (sq_nonneg _)
  have hF_ev (y : E) : ∃ N, ∀ n ≥ N, F_n n y = χ y * (v y - lam) * ‖u₀ y‖ ^ 2 :=
    ⟨Nat.floor ‖y‖, fun n hn ↦ by dsimp only [F_n]; rw [radialCutoff_eq_one_of_norm_le (hRn n)
      (norm_le_nat_add_one hn), one_mul]⟩
  obtain ⟨g', hg', hpair⟩ := isShearNeumannPair_shearNeumannOperator hv u
  obtain rfl := toLp_injective (hg'.trans hg.symm)
  have hψ_supp (n : ℕ) := isBoundedSupportW12_radialCutoffSMul (hRn n) h
  let G_n (n : ℕ) (y : E) : ℂ :=
    (v y : ℂ) * (starRingEnd ℂ (toLp (ψ n) y) * u₀ y) - (lam : ℂ) * ⟪toLp (ψ n) y, u₀ y⟫_ℂ
  have hFG_ae (n : ℕ) : G_n n =ᵐ[μΩ Ω] fun y ↦ ((F_n n y : ℝ) : ℂ) := by
    filter_upwards [toLp_radialCutoffSMul_ae (hRn n) h,
      toLp_complexW12LipschitzSMul_ae zero_le_one hχ_bdd hχ_lip g'] with y hy1 hy2
    have hcz := (conj_mul_self_eq_norm_sq (u₀ y)).trans (Complex.ofReal_pow ‖u₀ y‖ 2).symm
    dsimp only [G_n, ψ, F_n]; rw [hy1, hy2, show toLp g' = u₀ from hg', RCLike.inner_apply,
      map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast at hcz ⊢; linear_combination
      ((v y : ℂ) - (lam : ℂ)) * (radialCutoff ((n : ℝ) + 1) y : ℂ) * (χ y : ℂ) * hcz
  have hF_int (n : ℕ) : Integrable (F_n n) (μΩ Ω) := Complex.reCLM.integrable_comp
    (((integrable_drift_of_isBoundedSupportW12 hv (hψ_supp n) u₀).sub
      ((L2.integrable_inner (toLp (ψ n)) u₀).const_mul (lam : ℂ))).congr (hFG_ae n))
  have hid_n (n : ℕ) : |k| * ∫ y in (Ω : Set E), F_n n y =
      |(⟪toLp (ψ n), H_lam⟫_ℂ - (ν : ℂ) * complexGradInner (ψ n) g').im| := by
    have hint_sub : (∫ y in (Ω : Set E), (v y : ℂ) * (starRingEnd ℂ (toLp (ψ n) y) * u₀ y)) -
        (lam : ℂ) * ⟪toLp (ψ n), u₀⟫_ℂ = ((∫ y in (Ω : Set E), F_n n y : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_const_mul]
      exact ((integral_sub (integrable_drift_of_isBoundedSupportW12 hv (hψ_supp n) u₀)
        ((L2.integrable_inner (toLp (ψ n)) u₀).const_mul (lam : ℂ))).symm.trans
        (integral_congr_ae (hFG_ae n))).trans integral_ofReal
    have hsub : ⟪toLp (ψ n), H_lam⟫_ℂ - (ν : ℂ) * complexGradInner (ψ n) g' =
        Complex.I * (k : ℂ) * ((∫ y in (Ω : Set E), F_n n y : ℝ) : ℂ) := by
      rw [show H_lam = _ from rfl, inner_sub_right, inner_smul_right, hpair (ψ n) (hψ_supp n),
        Complex.ofReal_mul k lam]; linear_combination Complex.I * (k : ℂ) * hint_sub
    have him : |(⟪toLp (ψ n), H_lam⟫_ℂ - (ν : ℂ) * complexGradInner (ψ n) g').im| =
        |k * ∫ y in (Ω : Set E), F_n n y| := by rw [hsub]; simp [Complex.mul_im]
    rw [abs_mul, abs_of_nonneg (integral_nonneg (hF_nn n))] at him; exact him.symm
  let R_rhs : ℝ := ‖H_lam‖ * ‖u₀‖ + (ν / δ) * complexGradNorm g' * ‖u₀‖
  have hR_nn : 0 ≤ R_rhs := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by positivity) (complexGradNorm_nonneg g')) (norm_nonneg u₀))
  let L₀ : ℝ := |(⟪toLp h, H_lam⟫_ℂ - (ν : ℂ) * complexGradInner h g').im|
  have hL₀_le : L₀ ≤ R_rhs := by
    dsimp only [L₀]; rw [Complex.sub_im, Complex.im_ofReal_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left htoLp_h_le (norm_nonneg H_lam)))
    · rw [abs_mul, abs_of_pos hν]
      exact (mul_le_mul_of_nonneg_left hgrad_im_le hν.le).trans_eq (by ring)
  have ha_tend : Tendsto (fun n ↦ |k| * ∫ y in (Ω : Set E), F_n n y) atTop (𝓝 L₀) := by
    simp_rw [hid_n]; exact (continuous_abs.comp Complex.continuous_im).continuousAt.tendsto.comp
      ((((toLp.continuous.tendsto h).comp (tendsto_radialCutoffSMul_nat h)).inner
        tendsto_const_nhds).sub
          ((tendsto_complexGradInner_radialCutoffSMul h g').const_mul (ν : ℂ)))
  have hFn_le (n : ℕ) : ∫ y in (Ω : Set E), F_n n y ≤ R_rhs / |k| := (le_div_iff₀' hk_pos).mpr <|
    (ge_of_tendsto ha_tend ((eventually_ge_atTop n).mono fun m hm ↦ mul_le_mul_of_nonneg_left
      (integral_mono (hF_int n) (hF_int m) (hF_mono hm)) hk_pos.le)).trans hL₀_le
  have hlim := monotone_nonneg_integral_limit (div_nonneg hR_nn hk_pos.le) hF_int hF_nn hF_mono
    hF_ev hFn_le; exact ⟨hlim.1, (le_div_iff₀' hk_pos).mp hlim.2⟩
theorem integrable_cgCutoff_mul_sub_norm_sq :
    Integrable (fun y ↦ cgCutoff (Ω : Set E) v m lam δ y * (v y - lam) * ‖u.1 y‖ ^ 2)
      (volume.restrict (Ω : Set E)) :=
  (cgCutoff_drift_integrable_and_bound hΩ_conv hν hk hv m lam hδ u hg).1
/-- **Coti Zelati–Gallay imaginary-part cutoff bound (`\eqref{imaginary part}`)**. -/
theorem abs_mul_integral_cgCutoff_le :
    |k| * ∫ y in (Ω : Set E), cgCutoff (Ω : Set E) v m lam δ y * (v y - lam) * ‖u.1 y‖ ^ 2 ≤
      ‖shearNeumannOperator Ω ν k hv u - (((k * lam : ℝ) : ℂ) * Complex.I) • u.1‖ * ‖u.1‖ +
        (ν / δ) * complexGradNorm g * ‖u.1‖ :=
  (cgCutoff_drift_integrable_and_bound hΩ_conv hν hk hv m lam hδ u hg).2
/-- **Exterior thickened-level-set `L²` bound (`\eqref{outside}`)**. -/
theorem setIntegral_compl_thickenedLevelSet_norm_sq_le :
    ∫ y in (Ω : Set E) \ thickenedLevelSet (Ω : Set E) v m lam δ, ‖u.1 y‖ ^ 2 ≤
      (|k|⁻¹ / δ ^ m) *
          ‖shearNeumannOperator Ω ν k hv u - (((k * lam : ℝ) : ℂ) * Complex.I) • u.1‖ * ‖u.1‖ +
        (Real.sqrt ν / (|k| * δ ^ (m + 1))) *
          Real.sqrt ‖shearNeumannOperator Ω ν k hv u - (((k * lam : ℝ) : ℂ) * Complex.I) • u.1‖ *
          (Real.sqrt ‖u.1‖ * ‖u.1‖) := by
  let u₀ : L2Ω Ω := u.1; let ℰ := thickenedLevelSet (Ω : Set E) v m lam δ; let S := (Ω : Set E) \ ℰ
  set H_lam := shearNeumannOperator Ω ν k hv u - (((k * lam : ℝ) : ℂ) * Complex.I) • u₀
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hℰ_open : IsOpen ℰ := by
    rw [show ℰ = _ from thickenedLevelSet_eq_inter_thickening _ _ _ _ _]
    exact Ω.isOpen.inter isOpen_thickening
  obtain ⟨hF_int, hF_bd⟩ := cgCutoff_drift_integrable_and_bound hΩ_conv hν hk hv m lam hδ u hg
  have hlow : δ ^ m * ∫ y in S, ‖u₀ y‖ ^ 2 ≤
      ∫ y in (Ω : Set E), cgCutoff (Ω : Set E) v m lam δ y * (v y - lam) * ‖u₀ y‖ ^ 2 := by
    rw [← integral_const_mul]
    exact (setIntegral_mono_on (((Lp.memLp u₀).norm.integrable_sq.mono_measure
      (Measure.restrict_mono_set volume sdiff_subset)).const_mul (δ ^ m))
      (hF_int.mono_measure (Measure.restrict_mono_set volume sdiff_subset))
      (Ω.isOpen.measurableSet.diff hℰ_open.measurableSet) fun y hy ↦ by
        obtain ⟨_, hmul, hdm⟩ := cgCutoff_eq_realSign_of_not_mem_thickenedLevelSet hδ hy.1 hy.2
        rw [hmul]; exact mul_le_mul_of_nonneg_right hdm (sq_nonneg _)).trans
      (setIntegral_mono_set hF_int (ae_of_all _ fun y ↦ mul_nonneg
        (cgCutoff_mul_sub_nonneg (Ω : Set E) v m lam hδ y) (sq_nonneg _))
        sdiff_subset.eventuallySubset)
  have hgrad_sqrt : Real.sqrt ν * complexGradNorm g ≤ Real.sqrt ‖H_lam‖ * Real.sqrt ‖u₀‖ := by
    have hs := Real.sqrt_le_sqrt (nu_mul_complexGradNorm_sq_le_shifted hv (k * lam) u hg)
    rwa [Real.sqrt_mul hν.le, Real.sqrt_sq (complexGradNorm_nonneg g),
      Real.sqrt_mul (norm_nonneg H_lam)] at hs
  have hterm2 : (ν / δ) * complexGradNorm g * ‖u₀‖ ≤
      (Real.sqrt ν / δ) * Real.sqrt ‖H_lam‖ * (Real.sqrt ‖u₀‖ * ‖u₀‖) := by
    have hν_eq : (ν / δ) * complexGradNorm g * ‖u₀‖ =
        (Real.sqrt ν / δ) * ‖u₀‖ * (Real.sqrt ν * complexGradNorm g) := by
      symm; calc (Real.sqrt ν / δ) * ‖u₀‖ * (Real.sqrt ν * complexGradNorm g)
        _ = ((Real.sqrt ν * Real.sqrt ν) / δ) * complexGradNorm g * ‖u₀‖ := by ring
        _ = (ν / δ) * complexGradNorm g * ‖u₀‖ := by rw [Real.mul_self_sqrt hν.le]
    rw [hν_eq]; exact (mul_le_mul_of_nonneg_left hgrad_sqrt (by positivity)).trans_eq (by ring)
  rw [show (|k|⁻¹ / δ ^ m) * ‖H_lam‖ * ‖u₀‖ + (Real.sqrt ν / (|k| * δ ^ (m + 1))) *
      Real.sqrt ‖H_lam‖ * (Real.sqrt ‖u₀‖ * ‖u₀‖) =
      (‖H_lam‖ * ‖u₀‖ + (Real.sqrt ν / δ) * Real.sqrt ‖H_lam‖ * (Real.sqrt ‖u₀‖ * ‖u₀‖)) /
        (|k| * δ ^ m) by rw [pow_succ]; field_simp [hk_pos.ne', hδ.ne'],
    le_div_iff₀' (mul_pos hk_pos (pow_pos hδ m)), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hlow hk_pos.le).trans (hF_bd.trans (add_le_add le_rfl hterm2))
end CGSection
end CutoffMultiplierBounds
end Papers.arxiv_2510_13097
end
