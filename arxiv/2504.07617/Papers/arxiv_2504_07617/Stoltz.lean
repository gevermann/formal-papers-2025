module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Hayashi, Shigeru Yamagami,
   "Möbius transformation and the integral representation of endofunctions", arXiv:2504.07617v2,
   https://arxiv.org/abs/2504.07617v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Papers.arxiv_2504_07617.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stoltz Sector Asymptotics and Atomic Masses of Representing Measures

This module formalizes under standard Lean axioms the Stoltz sector geometry, the signed
Herglotz–Nevanlinna integral on $\mathbb{C} \setminus \mathbb{R}$, boundedness and angular limits
inside Stoltz sectors at $\infty$ and at finite boundary points $c \in \mathbb{R}$, and the
resulting recovery formulas for atomic point masses of signed and positive representing measures on
$\overline{\mathbb{R}} = \mathbb{R} \sqcup \{\infty\}$.

## Main declarations

* `Papers.«arxiv-2504.07617».stoltzSector`: open convex cone
  $V_\phi = \{z \in \mathbb{C} \mid |\mathrm{Re}\, z| < (\mathrm{Im}\, z) \tan \phi\}$ in
  $\mathbb{C}_+$ for $0 < \phi < \pi / 2$, together with filter equivalence and non-triviality of
  Stoltz approach filters at $\infty$ and $c \in \mathbb{R}$.
* `Papers.«arxiv-2504.07617».signedIntegral`, `Papers.«arxiv-2504.07617».signedNevanlinna`:
  integration of complex-valued functions against finite signed Borel measures on `OnePoint ℝ` via
  Jordan decomposition and the associated holomorphic function
  $\varphi(z) = \alpha + \int_{\overline{\mathbb{R}}} \phi_s(z)\, \lambda(ds)$ on
  $\mathbb{C} \setminus \mathbb{R}$.
* `Papers.«arxiv-2504.07617».isBounded_signedNevanlinna_div_im_stoltzSector`,
  `Papers.«arxiv-2504.07617».isBounded_im_mul_signedNevanlinna_stoltzSector`,
  `Papers.«arxiv-2504.07617».tendsto_signedNevanlinna_sub_infty_div_im_stoltzSector`,
  `Papers.«arxiv-2504.07617».tendsto_im_mul_signedNevanlinna_add_atom_stoltzSector`,
  `Papers.«arxiv-2504.07617».stoltz_sector_bounded_and_tendsto`: sectorial boundedness and angular
  asymptotics at $\infty$ and at $c \in \mathbb{R}$.
* `Papers.«arxiv-2504.07617».tendsto_signedNevanlinna_mul_I_div_atTop`,
  `Papers.«arxiv-2504.07617».tendsto_mul_signedNevanlinna_add_I_nhdsWithin`,
  `Papers.«arxiv-2504.07617».tendsto_div_atTop_representingMeasure_infty`,
  `Papers.«arxiv-2504.07617».tendsto_mul_nhdsWithin_representingMeasure_coe`,
  `Papers.«arxiv-2504.07617».representingMeasure_singleton_eq_zero_of_isBounded`: vertical ray
  recovery of atomic masses at $\infty$ and $c \in \mathbb{R}$, and vanishing of atoms for bounded
  endofunctions.

## Source correspondence

* Appendix A (lines 1185–1325): Stoltz sectors $V_\phi$, signed Nevanlinna integrals on
  $\mathbb{C} \setminus \mathbb{R}$, sectorial boundedness and limits, and atomic mass formulas.
-/

public section

noncomputable section

open Bornology Complex Filter Function MeasureTheory Metric Real Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate NNReal OnePoint UpperHalfPlane

namespace Papers.arxiv_2504_07617

/-! ### Stoltz sector $V_\phi$ and sectorial approach filters -/

private lemma tan_pos_of_mem_Ioo {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    0 < Real.tan φ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos]))
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ₁⟩)

/-- The Stoltz sector $V_\phi = \{z \in \mathbb{C} \mid |\mathrm{Re}\, z| < (\mathrm{Im}\, z)
\tan \phi\}$ of apex $0$ and half-aperture $\phi$. -/
def stoltzSector (φ : ℝ) : Set ℂ := {z : ℂ | |z.re| < z.im * Real.tan φ}

/-- Unfolding lemma for `stoltzSector`. -/
theorem stoltzSector_def (φ : ℝ) : stoltzSector φ = {z : ℂ | |z.re| < z.im * Real.tan φ} := by
  rw [stoltzSector]

/-- Membership characterization for `stoltzSector`. -/
@[simp, grind =] theorem mem_stoltzSector_iff {φ : ℝ} {z : ℂ} :
    z ∈ stoltzSector φ ↔ |z.re| < z.im * Real.tan φ := Iff.rfl

/-- For $0 < \phi < \pi / 2$, the Stoltz sector $V_\phi$ lies in $\mathbb{C}_+$. -/
theorem stoltzSector_subset_upperHalfPlaneSet {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    stoltzSector φ ⊆ upperHalfPlaneSet := fun z hz ↦ by
  have htan : 0 < Real.tan φ := tan_pos_of_mem_Ioo hφ₀ hφ₁
  have hmul : 0 < z.im * Real.tan φ := (abs_nonneg z.re).trans_lt hz
  change 0 < z.im
  by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle htan.le]

/-- The Stoltz sector $V_\phi$ is an open subset of $\mathbb{C}$. -/
theorem isOpen_stoltzSector (φ : ℝ) : IsOpen (stoltzSector φ) :=
  isOpen_lt (continuous_abs.comp continuous_re) (continuous_im.mul continuous_const)

/-- Positive real scaling preserves the Stoltz sector $V_\phi$. -/
theorem mul_mem_stoltzSector {φ : ℝ} {z : ℂ} (hz : z ∈ stoltzSector φ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * z ∈ stoltzSector φ := by
  rw [mem_stoltzSector_iff] at hz ⊢
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, sub_zero, abs_mul,
    abs_of_pos hr]; nlinarith

/-- The Stoltz sector $V_\phi$ is a convex subset of $\mathbb{C}$ (an open convex cone). -/
theorem convex_stoltzSector (φ : ℝ) : Convex ℝ (stoltzSector φ) := by
  intro z hz w hw a b ha hb hab
  rw [mem_stoltzSector_iff] at hz hw ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have habs : |a * z.re + b * w.re| ≤ a * |z.re| + b * |w.re| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; linarith
  · linarith [mul_le_mul_of_nonneg_left hw.le hb, mul_lt_mul_of_pos_left hz ha_pos]

/-- Inside $V_\phi$ ($0 < \phi < \pi / 2$), $\|z\| \le (\mathrm{Im}\, z)(1 + \tan \phi)$. -/
theorem norm_le_im_mul_one_add_tan_of_mem_stoltzSector {φ : ℝ} {z : ℂ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hz : z ∈ stoltzSector φ) :
    ‖z‖ ≤ z.im * (1 + Real.tan φ) := by
  have hy : 0 < z.im := stoltzSector_subset_upperHalfPlaneSet hφ₀ hφ₁ hz
  have hnorm : ‖z‖ ≤ |z.re| + |z.im| := by
    rw [← re_add_im z]; exact (norm_add_le _ _).trans_eq (by simp)
  rw [abs_of_pos hy] at hnorm; linarith [mem_stoltzSector_iff.mp hz]

/-- On $V_\phi$ ($0 < \phi < \pi / 2$), $\mathrm{Im}\, z \to +\infty$ as $z \to \infty$. -/
theorem tendsto_im_cobounded_stoltzSector {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto Complex.im (Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ)) atTop := by
  have h1t : 0 < 1 + Real.tan φ := by linarith [tan_pos_of_mem_Ioo hφ₀ hφ₁]
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [mem_inf_of_left (eventually_cobounded_le_norm (b * (1 + Real.tan φ))),
    mem_inf_of_right (mem_principal_self (stoltzSector φ))] with z hnorm hz
  exact le_of_mul_le_mul_right
    (hnorm.trans (norm_le_im_mul_one_add_tan_of_mem_stoltzSector hφ₀ hφ₁ hz)) h1t

/-- Inside $V_\phi$ ($0 < \phi < \pi / 2$), the cobounded Stoltz filter coincides with the filter
where $\mathrm{Im}\, z \to +\infty$ within $V_\phi$. -/
theorem cobounded_inf_principal_stoltzSector_eq {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ) =
      Filter.atTop.comap Complex.im ⊓ 𝓟 (stoltzSector φ) := by
  refine le_antisymm
    (le_inf (map_le_iff_le_comap.mp (tendsto_im_cobounded_stoltzSector hφ₀ hφ₁)) inf_le_right)
    (inf_le_inf_right _ ?_)
  rw [← comap_norm_atTop, ← map_le_iff_le_comap]
  exact tendsto_atTop_mono (fun z ↦ (le_abs_self z.im).trans (abs_im_le_norm z)) tendsto_comap

/-- The vertical ray $y \mapsto i y$ ($y \to +\infty$) approaches $\infty$ inside $V_\phi$ for
$0 < \phi < \pi / 2$. -/
theorem tendsto_I_mul_cobounded_stoltzSector {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2) :
    Tendsto (fun y : ℝ ↦ I * (y : ℂ)) atTop (Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ)) := by
  have htan : 0 < Real.tan φ := tan_pos_of_mem_Ioo hφ₀ hφ₁
  refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]; refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy; simp [Real.norm_of_nonneg hy]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [mem_stoltzSector_iff, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, one_mul, zero_add, sub_zero, abs_zero]
    exact mul_pos hy htan

/-- The vertical ray $y \mapsto c + i y$ ($y \to 0^+$) approaches $c \in \mathbb{R}$ inside
$c + V_\phi$ for $0 < \phi < \pi / 2$. -/
theorem tendsto_add_I_mul_nhdsWithin_stoltzSector {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (c : ℝ) :
    Tendsto (fun y : ℝ ↦ (c : ℂ) + I * (y : ℂ)) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | z - (c : ℂ) ∈ stoltzSector φ}] (c : ℂ)) := by
  have htan : 0 < Real.tan φ := tan_pos_of_mem_Ioo hφ₀ hφ₁
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Tendsto (fun y : ℝ ↦ (c : ℂ) + I * (y : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (c : ℂ)) := by
      simpa using (tendsto_const_nhds (x := (c : ℂ))).add
        (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto 0))
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    simp only [add_sub_cancel_left, mem_stoltzSector_iff, mul_re, mul_im, I_re,
      I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add, sub_zero, abs_zero]
    exact mul_pos hy htan

/-- For $0 < \phi < \pi / 2$, the Stoltz filter at $\infty$ parameterized by $\mathrm{Im}\, z$ is
nontrivial (`NeBot`). -/
theorem atTop_comap_im_inf_principal_stoltzSector_neBot {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    (Filter.atTop.comap Complex.im ⊓ 𝓟 (stoltzSector φ)).NeBot := by
  rw [← cobounded_inf_principal_stoltzSector_eq hφ₀ hφ₁]
  exact (tendsto_I_mul_cobounded_stoltzSector hφ₀ hφ₁).neBot

/-- For $0 < \phi < \pi / 2$, the cobounded Stoltz filter at $\infty$ is nontrivial (`NeBot`). -/
theorem cobounded_inf_principal_stoltzSector_neBot {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) :
    (Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ)).NeBot :=
  (tendsto_I_mul_cobounded_stoltzSector hφ₀ hφ₁).neBot

/-- For $0 < \phi < \pi / 2$ and $c \in \mathbb{R}$, the Stoltz approach filter to $c$ inside
$c + V_\phi$ is nontrivial (`NeBot`). -/
theorem nhdsWithin_sub_mem_stoltzSector_neBot {φ : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (c : ℝ) :
    (𝓝[{z : ℂ | z - (c : ℂ) ∈ stoltzSector φ}] (c : ℂ)).NeBot :=
  (tendsto_add_I_mul_nhdsWithin_stoltzSector hφ₀ hφ₁ c).neBot

/-! ### Signed Nevanlinna integral on $\mathbb{C} \setminus \mathbb{R}$ -/

/-- Integral of a complex-valued function on $\overline{\mathbb{R}}$ against a finite signed Borel
measure $\mu$, defined via its Jordan decomposition $\mu = \mu^+ - \mu^-$. -/
def signedIntegral (μ : SignedMeasure (OnePoint ℝ)) (f : OnePoint ℝ → ℂ) : ℂ :=
  ∫ s, f s ∂μ.toJordanDecomposition.posPart - ∫ s, f s ∂μ.toJordanDecomposition.negPart

/-- Unfolding lemma for `signedIntegral`. -/
theorem signedIntegral_def (μ : SignedMeasure (OnePoint ℝ)) (f : OnePoint ℝ → ℂ) :
    signedIntegral μ f =
      ∫ s, f s ∂μ.toJordanDecomposition.posPart - ∫ s, f s ∂μ.toJordanDecomposition.negPart := by
  rw [signedIntegral]

/-- Integrating against the zero signed measure yields $0$. -/
@[simp, grind =] theorem signedIntegral_zero_left (f : OnePoint ℝ → ℂ) :
    signedIntegral 0 f = 0 := by
  simp [signedIntegral_def, SignedMeasure.toJordanDecomposition_zero]

/-- Negating the signed measure negates `signedIntegral`. -/
@[simp, grind =] theorem signedIntegral_neg_left (μ : SignedMeasure (OnePoint ℝ))
    (f : OnePoint ℝ → ℂ) :
    signedIntegral (-μ) f = -signedIntegral μ f := by
  simp [signedIntegral_def, SignedMeasure.toJordanDecomposition_neg, neg_sub]

/-- `signedIntegral` commutes with complex scalar multiplication on the integrand. -/
theorem signedIntegral_const_mul (μ : SignedMeasure (OnePoint ℝ)) (c : ℂ) (f : OnePoint ℝ → ℂ) :
    signedIntegral μ (fun s ↦ c * f s) = c * signedIntegral μ f := by
  rw [signedIntegral_def, signedIntegral_def, integral_const_mul, integral_const_mul, mul_sub]

/-- Integrating a constant against $\mu$ gives $\mu(\overline{\mathbb{R}}) \cdot c$. -/
@[simp] theorem signedIntegral_const (μ : SignedMeasure (OnePoint ℝ)) (c : ℂ) :
    signedIntegral μ (fun _ ↦ c) = (μ Set.univ : ℂ) * c := by
  rw [signedIntegral_def, integral_const, integral_const, Complex.real_smul, Complex.real_smul,
    μ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]; push_cast; ring

/-- Additivity of `signedIntegral` for functions integrable with respect to `μ.totalVariation`. -/
theorem signedIntegral_add (μ : SignedMeasure (OnePoint ℝ)) {f g : OnePoint ℝ → ℂ}
    (hf : Integrable f μ.totalVariation) (hg : Integrable g μ.totalVariation) :
    signedIntegral μ (fun s ↦ f s + g s) = signedIntegral μ f + signedIntegral μ g := by
  rw [SignedMeasure.totalVariation, integrable_add_measure] at hf hg
  rw [signedIntegral_def, signedIntegral_def, signedIntegral_def, integral_add hf.1 hg.1,
    integral_add hf.2 hg.2]; ring

/-- Additivity of `signedIntegral` for continuous functions on compact $\overline{\mathbb{R}}$. -/
theorem signedIntegral_add_of_continuous (μ : SignedMeasure (OnePoint ℝ)) {f g : OnePoint ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    signedIntegral μ (fun s ↦ f s + g s) = signedIntegral μ f + signedIntegral μ g :=
  signedIntegral_add μ
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))

/-- Subtraction linearity of `signedIntegral` for functions integrable under `μ.totalVariation`. -/
theorem signedIntegral_sub (μ : SignedMeasure (OnePoint ℝ)) {f g : OnePoint ℝ → ℂ}
    (hf : Integrable f μ.totalVariation) (hg : Integrable g μ.totalVariation) :
    signedIntegral μ (fun s ↦ f s - g s) = signedIntegral μ f - signedIntegral μ g := by
  rw [SignedMeasure.totalVariation, integrable_add_measure] at hf hg
  rw [signedIntegral_def, signedIntegral_def, signedIntegral_def, integral_sub hf.1 hg.1,
    integral_sub hf.2 hg.2]; ring

/-- Norm bound `‖signedIntegral μ f‖ ≤ ∫ s, ‖f s‖ ∂μ.totalVariation` for `μ.totalVariation`-
integrable functions. -/
theorem norm_signedIntegral_le_of_integrable (μ : SignedMeasure (OnePoint ℝ))
    {f : OnePoint ℝ → ℂ} (hf : Integrable f μ.totalVariation) :
    ‖signedIntegral μ f‖ ≤ ∫ s, ‖f s‖ ∂μ.totalVariation := by
  have hf_norm : Integrable (fun s ↦ ‖f s‖) μ.totalVariation := hf.norm
  rw [SignedMeasure.totalVariation, integrable_add_measure] at hf_norm
  rw [signedIntegral_def, SignedMeasure.totalVariation, integral_add_measure hf_norm.1 hf_norm.2]
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _))

/-- Norm bound `‖signedIntegral μ f‖ ≤ ∫ s, ‖f s‖ ∂μ.totalVariation` for continuous functions on
$\overline{\mathbb{R}}$. -/
theorem norm_signedIntegral_le_integral_totalVariation (μ : SignedMeasure (OnePoint ℝ))
    {f : OnePoint ℝ → ℂ} (hf : Continuous f) :
    ‖signedIntegral μ f‖ ≤ ∫ s, ‖f s‖ ∂μ.totalVariation :=
  norm_signedIntegral_le_of_integrable μ
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))

private lemma toJordanDecomposition_toSignedMeasure (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] :
    ν.toSignedMeasure.toJordanDecomposition = ⟨ν, 0, Measure.MutuallySingular.zero_right⟩ := by
  refine SignedMeasure.toJordanDecomposition_eq ?_
  ext s hs; simp [JordanDecomposition.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hs]

/-- For a finite positive measure $\nu$, `signedIntegral ν.toSignedMeasure` coincides with the
Bochner integral against $\nu$. -/
@[simp, grind =] theorem signedIntegral_toSignedMeasure (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] (f : OnePoint ℝ → ℂ) :
    signedIntegral ν.toSignedMeasure f = ∫ s, f s ∂ν := by
  rw [signedIntegral_def, toJordanDecomposition_toSignedMeasure]; simp

/-- The signed Herglotz–Nevanlinna transform
$\varphi(z) = \alpha + \int_{\overline{\mathbb{R}}} \frac{1 + sz}{s - z}\, \mu(ds)$ for
$\alpha \in \mathbb{R}$ and a finite signed Borel measure $\mu$ on $\overline{\mathbb{R}}$. -/
def signedNevanlinna (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) (z : ℂ) : ℂ :=
  (α : ℂ) + signedIntegral μ (fun s ↦ atomicKernel s z)

/-- Unfolding lemma for `signedNevanlinna`. -/
theorem signedNevanlinna_def (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) (z : ℂ) :
    signedNevanlinna α μ z = (α : ℂ) + signedIntegral μ (fun s ↦ atomicKernel s z) := by
  rw [signedNevanlinna]

/-- Decomposition of `signedNevanlinna` as the difference of two positive-measure Nevanlinna
integrals along the Jordan decomposition of $\mu$. -/
theorem signedNevanlinna_eq_sub_nevanlinnaIntegral (α : ℝ) (μ : SignedMeasure (OnePoint ℝ))
    (z : ℂ) :
    signedNevanlinna α μ z =
      nevanlinnaIntegral α μ.toJordanDecomposition.posPart z -
        nevanlinnaIntegral 0 μ.toJordanDecomposition.negPart z := by
  rw [signedNevanlinna_def, signedIntegral_def, nevanlinnaIntegral_def, nevanlinnaIntegral_def]
  simp only [ofReal_zero, zero_add]; ring

/-- For a finite positive measure $\nu$, `signedNevanlinna α ν.toSignedMeasure` equals
`nevanlinnaIntegral α ν`. -/
@[simp, grind =] theorem signedNevanlinna_toSignedMeasure (α : ℝ) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] (z : ℂ) :
    signedNevanlinna α ν.toSignedMeasure z = nevanlinnaIntegral α ν z := by
  rw [signedNevanlinna_def, signedIntegral_toSignedMeasure, nevanlinnaIntegral_def]

/-- On $\mathbb{C} \setminus \mathbb{R}$, `signedNevanlinna α μ z` splits into the linear atom term
$\mu(\{\infty\}) z$ and the real-line Nevanlinna integrals of $\mu^+$ and $\mu^-$. -/
theorem signedNevanlinna_eq_add_sub_integral_realPartMeasure (α : ℝ)
    (μ : SignedMeasure (OnePoint ℝ)) {z : ℂ} (hz : z.im ≠ 0) :
    signedNevanlinna α μ z =
      (α : ℂ) + (μ {∞} : ℂ) * z +
        (∫ x : ℝ, (1 + (x : ℂ) * z) / ((x : ℂ) - z)
            ∂(realPartMeasure μ.toJordanDecomposition.posPart) -
          ∫ x : ℝ, (1 + (x : ℂ) * z) / ((x : ℂ) - z)
            ∂(realPartMeasure μ.toJordanDecomposition.negPart)) := by
  rw [signedNevanlinna_eq_sub_nevanlinnaIntegral,
    nevanlinnaIntegral_eq_add_integral_realPartMeasure α _ hz,
    nevanlinnaIntegral_eq_add_integral_realPartMeasure 0 _ hz,
    μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton ∞)]
  push_cast; ring

/-- Evaluating `signedNevanlinna α μ` at $i$ gives $\alpha + i\, \mu(\overline{\mathbb{R}})$. -/
@[simp, grind =] theorem signedNevanlinna_I (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    signedNevanlinna α μ I = (α : ℂ) + I * (μ Set.univ : ℂ) := by
  rw [signedNevanlinna_eq_sub_nevanlinnaIntegral, nevanlinnaIntegral_I, nevanlinnaIntegral_I,
    μ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]
  push_cast; ring

/-- Schwarz reflection symmetry of `nevanlinnaIntegral`:
$\varphi(\overline{z}) = \overline{\varphi(z)}$. -/
@[simp, grind =] theorem nevanlinnaIntegral_conj (α : ℝ) (ν : Measure (OnePoint ℝ)) (z : ℂ) :
    nevanlinnaIntegral α ν (conj z) = conj (nevanlinnaIntegral α ν z) := by
  rw [nevanlinnaIntegral_def, nevanlinnaIntegral_def, map_add, conj_ofReal, ← integral_conj]
  simp only [atomicKernel_conj]

/-- Schwarz reflection symmetry of `signedNevanlinna`:
$\varphi(\overline{z}) = \overline{\varphi(z)}$. -/
@[simp, grind =] theorem signedNevanlinna_conj (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) (z : ℂ) :
    signedNevanlinna α μ (conj z) = conj (signedNevanlinna α μ z) := by
  rw [signedNevanlinna_eq_sub_nevanlinnaIntegral, signedNevanlinna_eq_sub_nevanlinnaIntegral,
    nevanlinnaIntegral_conj, nevanlinnaIntegral_conj, map_sub]

private lemma differentiableAt_conj_comp_conj {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f (conj z)) :
    DifferentiableAt ℂ (fun w ↦ conj (f (conj w))) z := by
  have h0_lim : Tendsto (conj : ℂ → ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa using continuous_conj.tendsto (0 : ℂ)
  have hconj_nhds : Tendsto (conj : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0_lim.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t ht h0 ↦ ht (by simpa using congrArg conj h0)⟩
  have hlim : Tendsto (fun t : ℂ ↦ conj ((conj t)⁻¹ • (f (conj z + conj t) - f (conj z))))
      (𝓝[≠] (0 : ℂ)) (𝓝 (conj (deriv f (conj z)))) :=
    (continuous_conj.tendsto _).comp (hf.hasDerivAt.tendsto_slope_zero.comp hconj_nhds)
  exact (hasDerivAt_iff_tendsto_slope_zero.mpr (hlim.congr fun _ ↦ by simp [smul_eq_mul])
    |>.differentiableAt)

/-- For a finite positive measure $\nu$, `nevanlinnaIntegral α ν` is holomorphic on
$\mathbb{C} \setminus \mathbb{R}$. -/
theorem differentiableOn_nevanlinnaIntegral_im_ne_zero (α : ℝ) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] :
    DifferentiableOn ℂ (nevanlinnaIntegral α ν) {z : ℂ | z.im ≠ 0} := by
  intro z hz
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have hcz : conj z ∈ upperHalfPlaneSet := by change 0 < (conj z).im; simp [hz_neg]
    have hdiff := differentiableAt_conj_comp_conj
      ((differentiableOn_nevanlinnaIntegral α ν).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hcz))
    have heq : (fun w ↦ conj (nevanlinnaIntegral α ν (conj w))) = nevanlinnaIntegral α ν := by
      ext w; rw [nevanlinnaIntegral_conj, conj_conj]
    rw [heq] at hdiff; exact hdiff.differentiableWithinAt
  · exact ((differentiableOn_nevanlinnaIntegral α ν).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz_pos)).differentiableWithinAt

/-- For any finite signed Borel measure $\mu$ on $\overline{\mathbb{R}}$, `signedNevanlinna α μ` is
holomorphic on $\mathbb{C} \setminus \mathbb{R} = \{z \in \mathbb{C} \mid \mathrm{Im}\, z \neq 0\}$.
-/
theorem differentiableOn_signedNevanlinna (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    DifferentiableOn ℂ (signedNevanlinna α μ) {z : ℂ | z.im ≠ 0} := by
  rw [funext (signedNevanlinna_eq_sub_nevanlinnaIntegral α μ)]
  exact (differentiableOn_nevanlinnaIntegral_im_ne_zero α _).sub
    (differentiableOn_nevanlinnaIntegral_im_ne_zero 0 _)

/-! ### Sectorial boundedness and angular limits in Stoltz sectors -/

private lemma norm_one_add_mul_le (s : ℝ) (z : ℂ) :
    ‖1 + (s : ℂ) * z‖ ≤ |s - z.re| * ‖z‖ + (1 + |z.re| * ‖z‖) := by
  have hsplit : 1 + (s : ℂ) * z = ((s - z.re : ℝ) : ℂ) * z + (1 + (z.re : ℂ) * z) := by
    push_cast; ring
  have h1 : ‖((s - z.re : ℝ) : ℂ) * z‖ = |s - z.re| * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(1 : ℂ) + (z.re : ℂ) * z‖ ≤ 1 + |z.re| * ‖z‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs])
  rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)

private lemma continuous_nevanlinnaKernel_real {z : ℂ} (hy : 0 < z.im) :
    Continuous (fun s : ℝ ↦ (1 + (s : ℂ) * z) / ((s : ℂ) - z)) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun s h0 ↦ ?_
  have := congrArg Complex.im h0
  simp only [sub_im, ofReal_im, zero_sub, zero_im] at this; linarith

private lemma norm_kernel_div_im_le_of_mem_stoltzSector {φ b : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hb : 0 < b) {z : ℂ} (hz : z ∈ stoltzSector φ) (hzb : b ≤ z.im)
    (s : ℝ) :
    ‖((1 + (s : ℂ) * z) / ((s : ℂ) - z)) / (z.im : ℂ)‖ ≤
      (1 + Real.tan φ) + (1 / b ^ 2 + Real.tan φ * (1 + Real.tan φ)) := by
  have hy : 0 < z.im := hb.trans_le hzb
  have hD_im : z.im ≤ ‖(s : ℂ) - z‖ := by simpa [abs_of_pos hy] using abs_im_le_norm ((s : ℂ) - z)
  have hD_re : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by simpa using abs_re_le_norm ((s : ℂ) - z)
  have hD_pos : 0 < ‖(s : ℂ) - z‖ := hy.trans_le hD_im
  have hz_norm := norm_le_im_mul_one_add_tan_of_mem_stoltzSector hφ₀ hφ₁ hz
  have hnum := norm_one_add_mul_le s z
  rw [div_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
  calc
    ‖1 + (s : ℂ) * z‖ / (‖(s : ℂ) - z‖ * z.im)
      ≤ (|s - z.re| * ‖z‖ + (1 + |z.re| * ‖z‖)) / (‖(s : ℂ) - z‖ * z.im) := by gcongr
    _ = (|s - z.re| * ‖z‖) / (‖(s : ℂ) - z‖ * z.im) +
          (1 + |z.re| * ‖z‖) / (‖(s : ℂ) - z‖ * z.im) := add_div _ _ _
    _ ≤ (‖(s : ℂ) - z‖ * ‖z‖) / (‖(s : ℂ) - z‖ * z.im) +
          (1 + |z.re| * ‖z‖) / (z.im * z.im) := by gcongr
    _ = ‖z‖ / z.im + (1 / z.im ^ 2 + (|z.re| / z.im) * (‖z‖ / z.im)) := by
      rw [mul_div_mul_left _ _ hD_pos.ne']; field_simp [hy.ne']
    _ ≤ (1 + Real.tan φ) + (1 / b ^ 2 + Real.tan φ * (1 + Real.tan φ)) := by
      have htan : 0 ≤ Real.tan φ := (tan_pos_of_mem_Ioo hφ₀ hφ₁).le
      have hz_div : ‖z‖ / z.im ≤ 1 + Real.tan φ := (div_le_iff₀ hy).mpr (by linarith)
      have hx_div : |z.re| / z.im ≤ Real.tan φ :=
        (div_le_iff₀ hy).mpr (by linarith [mem_stoltzSector_iff.mp hz])
      have hb_div : 1 / z.im ^ 2 ≤ 1 / b ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hzb 2)
      gcongr

private lemma norm_le_of_sub_mem_stoltzSector {φ b c : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    {z : ℂ} (hz : z - (c : ℂ) ∈ stoltzSector φ) (hzb : z.im ≤ b) :
    ‖z‖ ≤ |c| + b * (1 + Real.tan φ) := by
  have h1t : 0 < 1 + Real.tan φ := by linarith [tan_pos_of_mem_Ioo hφ₀ hφ₁]
  have hzc : ‖z - (c : ℂ)‖ ≤ b * (1 + Real.tan φ) := by
    have h1 := norm_le_im_mul_one_add_tan_of_mem_stoltzSector hφ₀ hφ₁ hz
    simp only [sub_im, ofReal_im, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hzb h1t.le)
  rw [show z = (c : ℂ) + (z - (c : ℂ)) by ring]
  exact (norm_add_le _ _).trans (by simpa using hzc)

private lemma norm_im_mul_kernel_le_of_sub_mem_stoltzSector {φ b c : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hb : 0 < b) {z : ℂ} (hz : z - (c : ℂ) ∈ stoltzSector φ)
    (hzb : z.im ≤ b) (s : ℝ) :
    ‖(z.im : ℂ) * ((1 + (s : ℂ) * z) / ((s : ℂ) - z))‖ ≤
      b * (|c| + b * (1 + Real.tan φ)) + 1 + (|c| + b * (1 + Real.tan φ)) ^ 2 := by
  have hy : 0 < z.im := by
    simpa using (stoltzSector_subset_upperHalfPlaneSet hφ₀ hφ₁ hz : 0 < (z - (c : ℂ)).im)
  have h1t : 0 < 1 + Real.tan φ := by linarith [tan_pos_of_mem_Ioo hφ₀ hφ₁]
  set M : ℝ := |c| + b * (1 + Real.tan φ)
  have hM_nonneg : 0 ≤ M := by positivity
  have hz_norm : ‖z‖ ≤ M := norm_le_of_sub_mem_stoltzSector hφ₀ hφ₁ hz hzb
  have hD_im : z.im ≤ ‖(s : ℂ) - z‖ := by simpa [abs_of_pos hy] using abs_im_le_norm ((s : ℂ) - z)
  have hD_re : |s - z.re| ≤ ‖(s : ℂ) - z‖ := by simpa using abs_re_le_norm ((s : ℂ) - z)
  rw [← mul_div_assoc, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le,
    div_le_iff₀ (hy.trans_le hD_im)]
  have hx_le : |z.re| ≤ M := (abs_re_le_norm z).trans hz_norm
  have hterm1 : (z.im * ‖z‖) * |s - z.re| ≤ (b * M) * ‖(s : ℂ) - z‖ :=
    mul_le_mul (mul_le_mul hzb hz_norm (norm_nonneg z) hb.le) hD_re (abs_nonneg _)
      (mul_nonneg hb.le hM_nonneg)
  have hterm2 : (1 + |z.re| * ‖z‖) * z.im ≤ (1 + M ^ 2) * ‖(s : ℂ) - z‖ :=
    mul_le_mul (by rw [sq]; exact add_le_add le_rfl (mul_le_mul hx_le hz_norm (norm_nonneg z)
      hM_nonneg)) hD_im hy.le (by positivity)
  calc
    z.im * ‖1 + (s : ℂ) * z‖ ≤ z.im * (|s - z.re| * ‖z‖ + (1 + |z.re| * ‖z‖)) :=
      mul_le_mul_of_nonneg_left (norm_one_add_mul_le s z) hy.le
    _ = (z.im * ‖z‖) * |s - z.re| + (1 + |z.re| * ‖z‖) * z.im := by ring
    _ ≤ (b * M) * ‖(s : ℂ) - z‖ + (1 + M ^ 2) * ‖(s : ℂ) - z‖ := add_le_add hterm1 hterm2
    _ = (b * M + 1 + M ^ 2) * ‖(s : ℂ) - z‖ := by ring

private lemma norm_integral_le_mul_univ {ρ : Measure ℝ} [IsFiniteMeasure ρ] {g : ℝ → ℂ} {C : ℝ}
    (hg : Continuous g) (hbd : ∀ s, ‖g s‖ ≤ C) :
    ‖∫ s : ℝ, g s ∂ρ‖ ≤ C * ρ.real univ := by
  have hint : Integrable (fun s : ℝ ↦ ‖g s‖) ρ :=
    Integrable.of_bound hg.norm.aestronglyMeasurable C (ae_of_all _ fun s ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hbd s)
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono hint (integrable_const C) hbd).trans_eq (by simp [mul_comm]))

private lemma isBounded_nevanlinnaIntegral_div_im_stoltzSector {φ b : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hb : 0 < b) (α : ℝ) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] :
    Bornology.IsBounded
      {w : ℂ | ∃ z ∈ stoltzSector φ, b ≤ z.im ∧ w = nevanlinnaIntegral α ν z / (z.im : ℂ)} := by
  set C : ℝ := (1 + Real.tan φ) + (1 / b ^ 2 + Real.tan φ * (1 + Real.tan φ))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨|α| / b + ν.real {∞} * (1 + Real.tan φ) + C * (realPartMeasure ν).real univ, ?_⟩
  rintro _ ⟨z, hz, hzb, rfl⟩
  have hy : 0 < z.im := hb.trans_le hzb
  rw [nevanlinnaIntegral_eq_add_integral_realPartMeasure α ν hy.ne', add_div, add_div,
    mul_div_assoc, ← integral_div]
  have h1 : ‖(α : ℂ) / (z.im : ℂ)‖ ≤ |α| / b := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hy.le]
    exact div_le_div_of_nonneg_left (abs_nonneg α) hb hzb
  have h2 : ‖(ν.real {∞} : ℂ) * (z / (z.im : ℂ))‖ ≤ ν.real {∞} * (1 + Real.tan φ) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      Complex.norm_real, Real.norm_of_nonneg hy.le]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hy).mpr
      (by linarith [norm_le_im_mul_one_add_tan_of_mem_stoltzSector hφ₀ hφ₁ hz])) measureReal_nonneg
  have h3 := norm_integral_le_mul_univ (ρ := realPartMeasure ν)
    ((continuous_nevanlinnaKernel_real hy).div_const (z.im : ℂ))
    (norm_kernel_div_im_le_of_mem_stoltzSector hφ₀ hφ₁ hb hz hzb)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)

/-- For $0 < \phi < \pi / 2$ and $b > 0$, the set
$\{\varphi(z) / \mathrm{Im}\, z \mid z \in V_\phi,\ \mathrm{Im}\, z \ge b\}$ is bounded for
$\varphi = \mathrm{signedNevanlinna}\, \alpha\, \mu$. -/
theorem isBounded_signedNevanlinna_div_im_stoltzSector {φ b : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hb : 0 < b) (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    Bornology.IsBounded
      {w : ℂ | ∃ z ∈ stoltzSector φ, b ≤ z.im ∧ w = signedNevanlinna α μ z / (z.im : ℂ)} := by
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_nevanlinnaIntegral_div_im_stoltzSector hφ₀ hφ₁ hb α
      μ.toJordanDecomposition.posPart)
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_nevanlinnaIntegral_div_im_stoltzSector hφ₀ hφ₁ hb 0
      μ.toJordanDecomposition.negPart)
  rw [isBounded_iff_forall_norm_le]; refine ⟨C₁ + C₂, fun _ ⟨z, hz, hzb, hw⟩ ↦ ?_⟩
  rw [hw, signedNevanlinna_eq_sub_nevanlinnaIntegral, sub_div]
  exact (norm_sub_le _ _).trans (add_le_add (hC₁ _ ⟨z, hz, hzb, rfl⟩) (hC₂ _ ⟨z, hz, hzb, rfl⟩))

private lemma isBounded_im_mul_nevanlinnaIntegral_stoltzSector {φ b : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hb : 0 < b) (c α : ℝ) (ν : Measure (OnePoint ℝ))
    [IsFiniteMeasure ν] :
    Bornology.IsBounded {w : ℂ | ∃ z : ℂ, z - (c : ℂ) ∈ stoltzSector φ ∧ 0 < z.im ∧ z.im ≤ b ∧
      w = (z.im : ℂ) * nevanlinnaIntegral α ν z} := by
  set M : ℝ := |c| + b * (1 + Real.tan φ)
  set C : ℝ := b * M + 1 + M ^ 2
  rw [isBounded_iff_forall_norm_le]
  refine ⟨b * |α| + ν.real {∞} * (b * M) + C * (realPartMeasure ν).real univ, ?_⟩
  rintro _ ⟨z, hz, hy, hzb, rfl⟩
  have hz_norm : ‖z‖ ≤ M := norm_le_of_sub_mem_stoltzSector hφ₀ hφ₁ hz hzb
  rw [nevanlinnaIntegral_eq_add_integral_realPartMeasure α ν hy.ne', mul_add, mul_add,
    ← integral_const_mul]
  have h1 : ‖(z.im : ℂ) * (α : ℂ)‖ ≤ b * |α| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hy.le,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hzb (abs_nonneg α)
  have h2 : ‖(z.im : ℂ) * ((ν.real {∞} : ℂ) * z)‖ ≤ ν.real {∞} * (b * M) := by
    rw [show (z.im : ℂ) * ((ν.real {∞} : ℂ) * z) = (ν.real {∞} : ℂ) * ((z.im : ℂ) * z) by ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
      Complex.norm_real, Real.norm_of_nonneg hy.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hzb hz_norm (norm_nonneg z) hb.le)
      measureReal_nonneg
  have h3 := norm_integral_le_mul_univ (ρ := realPartMeasure ν)
    ((continuous_nevanlinnaKernel_real hy).const_mul (z.im : ℂ))
    (norm_im_mul_kernel_le_of_sub_mem_stoltzSector hφ₀ hφ₁ hb hz hzb)
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)

/-- For $0 < \phi < \pi / 2$, $b > 0$, and $c \in \mathbb{R}$, the set
$\{(\mathrm{Im}\, z)\, \varphi(z) \mid z \in c + V_\phi,\ 0 < \mathrm{Im}\, z \le b\}$ is bounded
for $\varphi = \mathrm{signedNevanlinna}\, \alpha\, \mu$. -/
theorem isBounded_im_mul_signedNevanlinna_stoltzSector {φ b : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (hb : 0 < b) (c α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    Bornology.IsBounded {w : ℂ | ∃ z : ℂ, z - (c : ℂ) ∈ stoltzSector φ ∧ 0 < z.im ∧ z.im ≤ b ∧
      w = (z.im : ℂ) * signedNevanlinna α μ z} := by
  obtain ⟨C₁, hC₁⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_im_mul_nevanlinnaIntegral_stoltzSector hφ₀ hφ₁ hb c α
      μ.toJordanDecomposition.posPart)
  obtain ⟨C₂, hC₂⟩ := isBounded_iff_forall_norm_le.mp
    (isBounded_im_mul_nevanlinnaIntegral_stoltzSector hφ₀ hφ₁ hb c 0
      μ.toJordanDecomposition.negPart)
  rw [isBounded_iff_forall_norm_le]; refine ⟨C₁ + C₂, fun _ ⟨z, hz, hy, hzb, hw⟩ ↦ ?_⟩
  rw [hw, signedNevanlinna_eq_sub_nevanlinnaIntegral, mul_sub]
  exact (norm_sub_le _ _).trans
    (add_le_add (hC₁ _ ⟨z, hz, hy, hzb, rfl⟩) (hC₂ _ ⟨z, hz, hy, hzb, rfl⟩))

private lemma tendsto_nevanlinnaIntegral_sub_infty_div_im_stoltzSector {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (α : ℝ) (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] :
    Tendsto (fun z : ℂ ↦ (nevanlinnaIntegral α ν z - (ν.real {∞} : ℂ) * z) / (z.im : ℂ))
      (Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ)) (𝓝 0) := by
  set l := Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ)
  have : (Bornology.cobounded ℂ).IsCountablyGenerated := by rw [← comap_norm_atTop]; infer_instance
  have : l.IsCountablyGenerated := inferInstance
  have him_top : Tendsto Complex.im l atTop := tendsto_im_cobounded_stoltzSector hφ₀ hφ₁
  have him_inv : Tendsto (fun z : ℂ ↦ (z.im)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp him_top
  have hmem_sec : ∀ᶠ z : ℂ in l, z ∈ stoltzSector φ :=
    mem_inf_of_right (mem_principal_self (stoltzSector φ))
  have hev_sec : ∀ᶠ z : ℂ in l, z ∈ stoltzSector φ ∧ (1 : ℝ) ≤ z.im :=
    hmem_sec.and (him_top.eventually_ge_atTop 1)
  let K : ℂ → ℝ → ℂ := fun z s ↦ ((1 + (s : ℂ) * z) / ((s : ℂ) - z)) / (z.im : ℂ)
  have hK_int : Tendsto (fun z : ℂ ↦ ∫ s : ℝ, K z s ∂(realPartMeasure ν)) l (𝓝 0) := by
    simpa using tendsto_integral_filter_of_norm_le_const (μ := realPartMeasure ν)
      (f := fun _ ↦ (0 : ℂ))
      (hev_sec.mono fun z ⟨_, hz1⟩ ↦
        ((continuous_nevanlinnaKernel_real (one_pos.trans_le hz1)).div_const _
          |>.aestronglyMeasurable))
      ⟨(1 + Real.tan φ) + (1 / (1 : ℝ) ^ 2 + Real.tan φ * (1 + Real.tan φ)),
        hev_sec.mono fun z ⟨hz, hz1⟩ ↦ ae_of_all _
          (norm_kernel_div_im_le_of_mem_stoltzSector hφ₀ hφ₁ one_pos hz hz1)⟩
      (ae_of_all _ fun s ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hmaj : Tendsto (fun z : ℂ ↦ (z.im)⁻¹ ^ 2 + |s| * (1 + Real.tan φ) * (z.im)⁻¹)
            l (𝓝 0) := by
          simpa using (him_inv.pow 2).add (him_inv.const_mul (|s| * (1 + Real.tan φ)))
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) (hev_sec.mono ?_) hmaj
        rintro z ⟨hz, hz1⟩
        have hy : 0 < z.im := one_pos.trans_le hz1
        have hD_im : z.im ≤ ‖(s : ℂ) - z‖ := by
          simpa [abs_of_pos hy] using abs_im_le_norm ((s : ℂ) - z)
        have hz_norm := norm_le_im_mul_one_add_tan_of_mem_stoltzSector hφ₀ hφ₁ hz
        change ‖((1 + (s : ℂ) * z) / ((s : ℂ) - z)) / (z.im : ℂ)‖ ≤
          (z.im)⁻¹ ^ 2 + |s| * (1 + Real.tan φ) * (z.im)⁻¹
        rw [div_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
        have h1s : ‖1 + (s : ℂ) * z‖ ≤ 1 + |s| * ‖z‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_one, norm_mul, Complex.norm_real,
            Real.norm_eq_abs])
        calc
          ‖1 + (s : ℂ) * z‖ / (‖(s : ℂ) - z‖ * z.im)
            ≤ (1 + |s| * ‖z‖) / (z.im * z.im) := by gcongr
          _ ≤ (1 + |s| * (z.im * (1 + Real.tan φ))) / (z.im * z.im) := by gcongr
          _ = (z.im)⁻¹ ^ 2 + |s| * (1 + Real.tan φ) * (z.im)⁻¹ := by field_simp [hy.ne'])
  have hα_lim : Tendsto (fun z : ℂ ↦ (α : ℂ) / (z.im : ℂ)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun z : ℂ ↦ |α| * (z.im)⁻¹) l (𝓝 0) := by simpa using him_inv.const_mul |α|
    refine h0.congr' (hev_sec.mono fun z ⟨_, hz1⟩ ↦ ?_)
    have hy : 0 < z.im := one_pos.trans_le hz1
    dsimp only; rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg hy.le, div_eq_mul_inv]
  have hsum : Tendsto (fun z : ℂ ↦ (α : ℂ) / (z.im : ℂ) + ∫ s : ℝ, K z s ∂(realPartMeasure ν))
      l (𝓝 0) := by simpa using hα_lim.add hK_int
  refine hsum.congr' (hev_sec.mono fun z ⟨_, hz1⟩ ↦ ?_)
  have hy : 0 < z.im := one_pos.trans_le hz1; dsimp only [K]
  rw [nevanlinnaIntegral_eq_add_integral_realPartMeasure α ν hy.ne',
    show (α : ℂ) + (ν.real {∞} : ℂ) * z +
        (∫ x : ℝ, (1 + (x : ℂ) * z) / ((x : ℂ) - z) ∂(realPartMeasure ν)) -
        (ν.real {∞} : ℂ) * z =
      (α : ℂ) + ∫ x : ℝ, (1 + (x : ℂ) * z) / ((x : ℂ) - z) ∂(realPartMeasure ν) by ring,
    add_div, ← integral_div]

/-- Angular limit at $\infty$ inside a Stoltz sector $V_\phi$ ($0 < \phi < \pi / 2$):
$\lim_{V_\phi \ni z \to \infty} \frac{\varphi(z) - \mu(\{\infty\}) z}{\mathrm{Im}\, z} = 0$. -/
theorem tendsto_signedNevanlinna_sub_infty_div_im_stoltzSector {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    Tendsto (fun z : ℂ ↦ (signedNevanlinna α μ z - (μ {∞} : ℂ) * z) / (z.im : ℂ))
      (Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ)) (𝓝 0) := by
  have hdiff := (tendsto_nevanlinnaIntegral_sub_infty_div_im_stoltzSector hφ₀ hφ₁ α
    μ.toJordanDecomposition.posPart).sub
    (tendsto_nevanlinnaIntegral_sub_infty_div_im_stoltzSector hφ₀ hφ₁ 0
      μ.toJordanDecomposition.negPart)
  rw [sub_zero] at hdiff; refine hdiff.congr fun z ↦ ?_
  rw [signedNevanlinna_eq_sub_nevanlinnaIntegral,
    μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton ∞), ← sub_div]
  congr 1; push_cast; ring

private lemma tendsto_im_mul_nevanlinnaIntegral_add_atom_stoltzSector {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (c α : ℝ) (ν : Measure (OnePoint ℝ)) [IsFiniteMeasure ν] :
    Tendsto (fun z : ℂ ↦ (z.im : ℂ) *
      (nevanlinnaIntegral α ν z + (ν.real {(c : OnePoint ℝ)} : ℂ) * (1 + (c : ℂ) ^ 2) /
        (z - (c : ℂ))))
      (𝓝[{z : ℂ | z - (c : ℂ) ∈ stoltzSector φ}] (c : ℂ)) (𝓝 0) := by
  set l := 𝓝[{z : ℂ | z - (c : ℂ) ∈ stoltzSector φ}] (c : ℂ)
  have hz_lim : Tendsto (fun z : ℂ ↦ z) l (𝓝 (c : ℂ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  have him_zero : Tendsto Complex.im l (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_im.tendsto (c : ℂ)).comp hz_lim
  have himC_zero : Tendsto (fun z : ℂ ↦ (z.im : ℂ)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp him_zero
  have hmem_sec : ∀ᶠ z : ℂ in l, z - (c : ℂ) ∈ stoltzSector φ := self_mem_nhdsWithin
  have hev_sec : ∀ᶠ z : ℂ in l, z - (c : ℂ) ∈ stoltzSector φ ∧ z.im ≤ 1 :=
    hmem_sec.and ((him_zero.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le)
  let ρ : Measure ℝ := realPartMeasure ν
  have hρ_atom : ρ.real {c} = ν.real {(c : OnePoint ℝ)} := by simp [ρ, measureReal_def]
  let K : ℂ → ℝ → ℂ := fun z s ↦ (z.im : ℂ) * ((1 + (s : ℂ) * z) / ((s : ℂ) - z))
  have hK_compl : Tendsto (fun z : ℂ ↦ ∫ s : ℝ, K z s ∂(ρ.restrict ({c}ᶜ))) l (𝓝 0) := by
    simpa using tendsto_integral_filter_of_norm_le_const (μ := ρ.restrict ({c}ᶜ))
      (f := fun _ ↦ (0 : ℂ))
      (hev_sec.mono fun z ⟨hz, _⟩ ↦ by
        have hy : 0 < z.im := by
          simpa using (stoltzSector_subset_upperHalfPlaneSet hφ₀ hφ₁ hz : 0 < (z - (c : ℂ)).im)
        exact ((continuous_nevanlinnaKernel_real hy).const_mul _).aestronglyMeasurable)
      ⟨(1 : ℝ) * (|c| + (1 : ℝ) * (1 + Real.tan φ)) + 1 +
          (|c| + (1 : ℝ) * (1 + Real.tan φ)) ^ 2,
        hev_sec.mono fun z ⟨hz, hz1⟩ ↦ ae_of_all _
          (norm_im_mul_kernel_le_of_sub_mem_stoltzSector hφ₀ hφ₁ one_pos hz hz1)⟩
      ((ae_restrict_mem (measurableSet_singleton c).compl).mono fun s hs ↦ by
        have hsc : (s : ℂ) - (c : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne (by simpa using hs))
        have hlim_num : Tendsto (fun z : ℂ ↦ (z.im : ℂ) * (1 + (s : ℂ) * z)) l (𝓝 0) := by
          simpa using himC_zero.mul
            (tendsto_const_nhds.add ((tendsto_const_nhds (x := (s : ℂ))).mul hz_lim))
        have hdiv := hlim_num.div (tendsto_const_nhds.sub hz_lim) hsc
        rw [zero_div] at hdiv; exact hdiv.congr fun z ↦ mul_div_assoc _ _ _)
  have hhead : Tendsto (fun z : ℂ ↦
      (z.im : ℂ) * (α : ℂ) + (ν.real {∞} : ℂ) * ((z.im : ℂ) * z) +
        (ν.real {(c : OnePoint ℝ)} : ℂ) * ((z.im : ℂ) * -(c : ℂ)) +
        ∫ s : ℝ, K z s ∂(ρ.restrict ({c}ᶜ))) l (𝓝 0) := by
    have h1 : Tendsto (fun z : ℂ ↦ (z.im : ℂ) * (α : ℂ)) l (𝓝 0) := by
      simpa using himC_zero.mul (tendsto_const_nhds (x := (α : ℂ)))
    have h2 : Tendsto (fun z : ℂ ↦ (ν.real {∞} : ℂ) * ((z.im : ℂ) * z)) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (ν.real {∞} : ℂ))).mul (himC_zero.mul hz_lim)
    have h3 : Tendsto (fun z : ℂ ↦ (ν.real {(c : OnePoint ℝ)} : ℂ) * ((z.im : ℂ) * -(c : ℂ)))
        l (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using
        (tendsto_const_nhds (x := (ν.real {(c : OnePoint ℝ)} : ℂ))).mul
          (himC_zero.mul (tendsto_const_nhds (x := -(c : ℂ))))
    simpa using ((h1.add h2).add h3).add hK_compl
  refine hhead.congr' (hev_sec.mono fun z ⟨hz, hz1⟩ ↦ ?_)
  have hy : 0 < z.im := by
    simpa using (stoltzSector_subset_upperHalfPlaneSet hφ₀ hφ₁ hz : 0 < (z - (c : ℂ)).im)
  have hzc : z - (c : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0
    simp only [sub_im, ofReal_im, sub_zero, zero_im] at this; linarith
  have hint_K : Integrable (K z) ρ := Integrable.of_bound
    ((continuous_nevanlinnaKernel_real hy).const_mul _).aestronglyMeasurable
    ((1 : ℝ) * (|c| + (1 : ℝ) * (1 + Real.tan φ)) + 1 + (|c| + (1 : ℝ) * (1 + Real.tan φ)) ^ 2)
    (ae_of_all _ (norm_im_mul_kernel_le_of_sub_mem_stoltzSector hφ₀ hφ₁ one_pos hz hz1))
  have hsplit : ∫ s : ℝ, K z s ∂ρ =
      (ν.real {(c : OnePoint ℝ)} : ℂ) * K z c + ∫ s : ℝ, K z s ∂(ρ.restrict ({c}ᶜ)) := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := ρ) (measurableSet_singleton c)]
    rw [integral_add_measure hint_K.restrict hint_K.restrict, integral_singleton, hρ_atom,
      Complex.real_smul]
  have hcancel : (1 + (c : ℂ) * z) / ((c : ℂ) - z) + (1 + (c : ℂ) ^ 2) / (z - (c : ℂ)) =
      -(c : ℂ) := by
    rw [show (c : ℂ) - z = -(z - (c : ℂ)) by ring]; field_simp [hzc]; ring
  dsimp only
  rw [nevanlinnaIntegral_eq_add_integral_realPartMeasure α ν hy.ne', mul_add, mul_add,
    mul_add, ← integral_const_mul]
  change (z.im : ℂ) * (α : ℂ) + (ν.real {∞} : ℂ) * ((z.im : ℂ) * z) +
      (ν.real {(c : OnePoint ℝ)} : ℂ) * ((z.im : ℂ) * -(c : ℂ)) +
      ∫ s : ℝ, K z s ∂(ρ.restrict ({c}ᶜ)) =
    (z.im : ℂ) * (α : ℂ) + (z.im : ℂ) * ((ν.real {∞} : ℂ) * z) + ∫ s : ℝ, K z s ∂ρ +
      (z.im : ℂ) * ((ν.real {(c : OnePoint ℝ)} : ℂ) * (1 + (c : ℂ) ^ 2) / (z - (c : ℂ)))
  rw [hsplit]; dsimp only [K]
  linear_combination (ν.real {(c : OnePoint ℝ)} : ℂ) * (z.im : ℂ) * hcancel.symm

/-- Angular limit at a finite boundary point $c \in \mathbb{R}$ inside $c + V_\phi$
($0 < \phi < \pi / 2$):
$\lim_{c + V_\phi \ni z \to c} (\mathrm{Im}\, z) \left(\varphi(z) + \mu(\{c\})
\frac{1 + c^2}{z - c}\right) = 0$. -/
theorem tendsto_im_mul_signedNevanlinna_add_atom_stoltzSector {φ : ℝ} (hφ₀ : 0 < φ)
    (hφ₁ : φ < Real.pi / 2) (c α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    Tendsto (fun z : ℂ ↦ (z.im : ℂ) *
      (signedNevanlinna α μ z + (μ {(c : OnePoint ℝ)} : ℂ) * (1 + (c : ℂ) ^ 2) /
        (z - (c : ℂ))))
      (𝓝[{z : ℂ | z - (c : ℂ) ∈ stoltzSector φ}] (c : ℂ)) (𝓝 0) := by
  have hdiff := (tendsto_im_mul_nevanlinnaIntegral_add_atom_stoltzSector hφ₀ hφ₁ c α
    μ.toJordanDecomposition.posPart).sub
    (tendsto_im_mul_nevanlinnaIntegral_add_atom_stoltzSector hφ₀ hφ₁ c 0
      μ.toJordanDecomposition.negPart)
  rw [sub_zero] at hdiff; refine hdiff.congr fun z ↦ ?_
  rw [signedNevanlinna_eq_sub_nevanlinnaIntegral,
    μ.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton (c : OnePoint ℝ))]
  push_cast; ring

/-- Combined sectorial boundedness and angular limits in Stoltz sectors at $\infty$ and at
$c \in \mathbb{R}$ for $\varphi = \mathrm{signedNevanlinna}\, \alpha\, \mu$. -/
theorem stoltz_sector_bounded_and_tendsto {φ b : ℝ} (hφ₀ : 0 < φ) (hφ₁ : φ < Real.pi / 2)
    (hb : 0 < b) (c α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    Bornology.IsBounded
        {w : ℂ | ∃ z ∈ stoltzSector φ, b ≤ z.im ∧ w = signedNevanlinna α μ z / (z.im : ℂ)} ∧
      Bornology.IsBounded
        {w : ℂ | ∃ z : ℂ, z - (c : ℂ) ∈ stoltzSector φ ∧ 0 < z.im ∧ z.im ≤ b ∧
          w = (z.im : ℂ) * signedNevanlinna α μ z} ∧
      Tendsto (fun z : ℂ ↦ (signedNevanlinna α μ z - (μ {∞} : ℂ) * z) / (z.im : ℂ))
        (Bornology.cobounded ℂ ⊓ 𝓟 (stoltzSector φ)) (𝓝 0) ∧
      Tendsto (fun z : ℂ ↦ (z.im : ℂ) *
        (signedNevanlinna α μ z + (μ {(c : OnePoint ℝ)} : ℂ) * (1 + (c : ℂ) ^ 2) /
          (z - (c : ℂ))))
        (𝓝[{z : ℂ | z - (c : ℂ) ∈ stoltzSector φ}] (c : ℂ)) (𝓝 0) :=
  ⟨isBounded_signedNevanlinna_div_im_stoltzSector hφ₀ hφ₁ hb α μ,
    isBounded_im_mul_signedNevanlinna_stoltzSector hφ₀ hφ₁ hb c α μ,
    tendsto_signedNevanlinna_sub_infty_div_im_stoltzSector hφ₀ hφ₁ α μ,
    tendsto_im_mul_signedNevanlinna_add_atom_stoltzSector hφ₀ hφ₁ c α μ⟩

/-! ### Vertical-ray atomic mass formulas and bounded endofunctions -/

/-- Vertical-ray recovery of the atom at $\infty$:
$\lim_{y \to +\infty} \frac{\varphi(iy)}{y} = i\, \mu(\{\infty\})$. -/
theorem tendsto_signedNevanlinna_mul_I_div_atTop (α : ℝ) (μ : SignedMeasure (OnePoint ℝ)) :
    Tendsto (fun y : ℝ ↦ signedNevanlinna α μ (I * (y : ℂ)) / (y : ℂ))
      atTop (𝓝 (I * (μ {∞} : ℂ))) := by
  have hφ₀ : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ₁ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcomp := (tendsto_signedNevanlinna_sub_infty_div_im_stoltzSector hφ₀ hφ₁ α μ).comp
    (tendsto_I_mul_cobounded_stoltzSector hφ₀ hφ₁)
  have hadd : Tendsto (fun y : ℝ ↦
      (signedNevanlinna α μ (I * (y : ℂ)) - (μ {∞} : ℂ) * (I * (y : ℂ))) /
        (((I * (y : ℂ)).im : ℝ) : ℂ) + I * (μ {∞} : ℂ))
      atTop (𝓝 (I * (μ {∞} : ℂ))) := by
    simpa using hcomp.add (tendsto_const_nhds (x := I * (μ {∞} : ℂ)))
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul, zero_add]
  field_simp [hyC]; ring

/-- Vertical-ray recovery of the atom at $c \in \mathbb{R}$:
$\lim_{y \to 0^+} y\, \varphi(c + iy) = i (1 + c^2)\, \mu(\{c\})$. -/
theorem tendsto_mul_signedNevanlinna_add_I_nhdsWithin (c α : ℝ)
    (μ : SignedMeasure (OnePoint ℝ)) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * signedNevanlinna α μ ((c : ℂ) + I * (y : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (I * (1 + (c : ℂ) ^ 2) * (μ {(c : OnePoint ℝ)} : ℂ))) := by
  have hφ₀ : (0 : ℝ) < Real.pi / 4 := by positivity
  have hφ₁ : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcomp := (tendsto_im_mul_signedNevanlinna_add_atom_stoltzSector hφ₀ hφ₁ c α μ).comp
    (tendsto_add_I_mul_nhdsWithin_stoltzSector hφ₀ hφ₁ c)
  have hadd : Tendsto (fun y : ℝ ↦
      ((((c : ℂ) + I * (y : ℂ)).im : ℝ) : ℂ) *
        (signedNevanlinna α μ ((c : ℂ) + I * (y : ℂ)) +
          (μ {(c : OnePoint ℝ)} : ℂ) * (1 + (c : ℂ) ^ 2) /
            (((c : ℂ) + I * (y : ℂ)) - (c : ℂ))) +
        I * (1 + (c : ℂ) ^ 2) * (μ {(c : OnePoint ℝ)} : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (I * (1 + (c : ℂ) ^ 2) * (μ {(c : OnePoint ℝ)} : ℂ))) := by
    simpa using hcomp.add
      (tendsto_const_nhds (x := I * (1 + (c : ℂ) ^ 2) * (μ {(c : OnePoint ℝ)} : ℂ)))
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hyC : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add,
    add_sub_cancel_left]
  field_simp [hyC, I_ne_zero]
  linear_combination (1 + (c : ℂ) ^ 2) * (μ {(c : OnePoint ℝ)} : ℂ) * I_sq

/-- For a holomorphic Pick function $\varphi$ on $\mathbb{C}_+$ with $\mathrm{Im}\, \varphi \ge 0$,
$\lim_{y \to +\infty} \frac{\varphi(iy)}{y} = i\, \nu(\{\infty\})$ where
$\nu = \mathrm{representingMeasure}\, \varphi$. -/
theorem tendsto_div_atTop_representingMeasure_infty {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) :
    Tendsto (fun y : ℝ ↦ φ (I * (y : ℂ)) / (y : ℂ))
      atTop (𝓝 (I * ((representingMeasure φ).real {∞} : ℂ))) := by
  let ν := representingMeasure φ
  have hlim := tendsto_signedNevanlinna_mul_I_div_atTop (φ I).re ν.toSignedMeasure
  rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton ∞)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hz : I * (y : ℂ) ∈ upperHalfPlaneSet := by change 0 < (I * (y : ℂ)).im; simp [hy]
  rw [signedNevanlinna_toSignedMeasure, ← representingMeasure_spec hφ him hz]

/-- Imaginary-part vertical limit at $\infty$ for a Pick function $\varphi$:
$\lim_{y \to +\infty} \frac{\mathrm{Im}\, \varphi(iy)}{y} = \nu(\{\infty\})$. -/
theorem tendsto_im_div_atTop_representingMeasure_infty {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) :
    Tendsto (fun y : ℝ ↦ (φ (I * (y : ℂ))).im / y)
      atTop (𝓝 ((representingMeasure φ).real {∞})) := by
  have hcomp := (continuous_im.tendsto _).comp
    (tendsto_div_atTop_representingMeasure_infty hφ him)
  simp only [Function.comp_def, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_mul, one_mul,
    zero_add] at hcomp
  refine hcomp.congr fun y ↦ ?_
  rw [div_eq_mul_inv, ← ofReal_inv, mul_comm, ← Complex.real_smul, Complex.smul_im,
    smul_eq_mul, div_eq_inv_mul]

/-- For a holomorphic Pick function $\varphi$ on $\mathbb{C}_+$ with $\mathrm{Im}\, \varphi \ge 0$,
$\lim_{y \to 0^+} y\, \varphi(c + iy) = i (1 + c^2)\, \nu(\{c\})$ where
$\nu = \mathrm{representingMeasure}\, \varphi$. -/
theorem tendsto_mul_nhdsWithin_representingMeasure_coe {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) (c : ℝ) :
    Tendsto (fun y : ℝ ↦ (y : ℂ) * φ ((c : ℂ) + I * (y : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (I * (1 + (c : ℂ) ^ 2) * ((representingMeasure φ).real {(c : OnePoint ℝ)} : ℂ))) := by
  let ν := representingMeasure φ
  have hlim := tendsto_mul_signedNevanlinna_add_I_nhdsWithin c (φ I).re ν.toSignedMeasure
  rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton (c : OnePoint ℝ))] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  have hz : (c : ℂ) + I * (y : ℂ) ∈ upperHalfPlaneSet := by
    change 0 < ((c : ℂ) + I * (y : ℂ)).im; simp [hy]
  rw [signedNevanlinna_toSignedMeasure, ← representingMeasure_spec hφ him hz]

/-- Imaginary-part vertical limit at $c \in \mathbb{R}$ for a Pick function $\varphi$:
$\lim_{y \to 0^+} y\, \mathrm{Im}\, \varphi(c + iy) = (1 + c^2)\, \nu(\{c\})$. -/
theorem tendsto_mul_im_nhdsWithin_representingMeasure_coe {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im) (c : ℝ) :
    Tendsto (fun y : ℝ ↦ y * (φ ((c : ℂ) + I * (y : ℂ))).im)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((1 + c ^ 2) * (representingMeasure φ).real {(c : OnePoint ℝ)})) := by
  have hcomp := (continuous_im.tendsto _).comp
    (tendsto_mul_nhdsWithin_representingMeasure_coe hφ him c)
  have him_lim : (I * (1 + (c : ℂ) ^ 2) *
      ((representingMeasure φ).real {(c : OnePoint ℝ)} : ℂ)).im =
      (1 + c ^ 2) * (representingMeasure φ).real {(c : OnePoint ℝ)} := by
    rw [mul_assoc, show (1 + (c : ℂ) ^ 2) * ((representingMeasure φ).real {(c : OnePoint ℝ)} : ℂ) =
      (((1 + c ^ 2) * (representingMeasure φ).real {(c : OnePoint ℝ)} : ℝ) : ℂ) by push_cast; ring]
    rw [mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  rw [him_lim] at hcomp
  refine hcomp.congr fun y ↦ ?_
  dsimp only [Function.comp_def]; simp [mul_im]

/-- If a holomorphic Pick function $\varphi$ with $\mathrm{Im}\, \varphi \ge 0$ is bounded on
$\mathbb{C}_+$, then its representing measure on $\overline{\mathbb{R}}$ has no atomic point
masses. -/
theorem representingMeasure_singleton_eq_zero_of_im_nonneg_of_isBounded {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ upperHalfPlaneSet)
    (him : ∀ z ∈ upperHalfPlaneSet, 0 ≤ (φ z).im)
    (hbd : Bornology.IsBounded (φ '' upperHalfPlaneSet)) (s : OnePoint ℝ) :
    representingMeasure φ {s} = 0 := by
  obtain ⟨R, _, hR⟩ := hbd.exists_pos_norm_le
  have hreal_zero : (representingMeasure φ).real {s} = 0 := by
    induction s using OnePoint.rec with
    | infty =>
      have h0 : Tendsto (fun y : ℝ ↦ (φ (I * (y : ℂ))).im / y) atTop (𝓝 0) := by
        have hmaj : Tendsto (fun y : ℝ ↦ R * y⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_inv_atTop_zero.const_mul R
        refine squeeze_zero_norm' ?_ hmaj
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
        have hz : I * (y : ℂ) ∈ upperHalfPlaneSet := by change 0 < (I * (y : ℂ)).im; simp [hy]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hy, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          ((abs_im_le_norm _).trans (hR _ ⟨_, hz, rfl⟩)) (inv_nonneg.mpr hy.le)
      exact tendsto_nhds_unique (tendsto_im_div_atTop_representingMeasure_infty hφ him) h0
    | coe c =>
      have h0 : Tendsto (fun y : ℝ ↦ y * (φ ((c : ℂ) + I * (y : ℂ))).im)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hmaj : Tendsto (fun y : ℝ ↦ y * R) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have : Tendsto (fun y : ℝ ↦ y * R) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const R
          exact this.mono_left nhdsWithin_le_nhds
        refine squeeze_zero_norm' ?_ hmaj
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        have hz : (c : ℂ) + I * (y : ℂ) ∈ upperHalfPlaneSet := by
          change 0 < ((c : ℂ) + I * (y : ℂ)).im; simp [hy]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy]
        exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (hR _ ⟨_, hz, rfl⟩)) hy.le
      have heq := tendsto_nhds_unique
        (tendsto_mul_im_nhdsWithin_representingMeasure_coe hφ him c) h0
      exact (mul_eq_zero.mp heq).resolve_left (by positivity)
  exact (measureReal_eq_zero_iff (measure_ne_top (representingMeasure φ) {s})).mp hreal_zero

/-- If an endofunction $\varphi \in \mathrm{End}(\mathbb{C}_+)$ has bounded range on
$\mathbb{C}_+$, then its representing measure assigns mass $0$ to every singleton in
$\overline{\mathbb{R}}$. -/
theorem representingMeasure_singleton_eq_zero_of_isBounded {φ : ℂ → ℂ} (hφ : IsEndofunction φ)
    (hbd : Bornology.IsBounded (φ '' upperHalfPlaneSet)) (s : OnePoint ℝ) :
    representingMeasure φ {s} = 0 := by
  obtain ⟨hdiff, him_pos⟩ := isEndofunction_iff.mp hφ
  exact representingMeasure_singleton_eq_zero_of_im_nonneg_of_isBounded hdiff
    (fun z hz ↦ (him_pos z hz).le) hbd s

end Papers.arxiv_2504_07617

end

end
