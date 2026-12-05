module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messoud Efendiev, Vitali Vougalter, "On the
   well-posedness of a certain model with the bi-Laplacian appearing in the Mathematical
   Biology", arXiv:2503.06811, https://arxiv.org/abs/2503.06811. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.06811/README.md.
-/

public import Papers.arxiv_2503_06811.ParabolicTrace

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bi-Laplacian Fourier Symbol, Linear Semigroup, and Fourth-Derivative Convolution

This module formalizes the linear bi-Laplacian drift-growth symbol, the contraction constant,
bounded `L²(ℝ; ℝ)` Fourier multiplier operators, the spatial bi-Laplacian semigroup, and the
fourth-derivative nonlocal convolution operator from Efendiev and Vougalter (`arXiv:2503.06811`,
Sections 1–2):

1. **Bi-Laplacian Fourier symbol and contraction constant**:
   * `biLaplacianSymbol` (`-p⁴ + i b p + a`, `\label{hf}`) and `contractionConst`
     (`g l √(T² e^{2aT}(1 + 2(a + |b| + 1)²) + 2)`, `\label{qlt}`, `\label{contr}`), together
     with positivity and horizon-monotonicity bounds.
2. **Bounded `L²(ℝ; ℝ)` Fourier multipliers and spatial semigroup**:
   * `realMultiplierCLM`: Hermitian-preserving bounded Fourier multiplier operators on `L²(ℝ; ℝ)`.
   * `semigroupMult` and `semigroupCLM`: the linear semigroup `exp(max(τ, 0)(-p⁴ + ibp + a))`
     with Plancherel norm bound `≤ exp(a max(τ, 0))` and strong continuity in `τ`.
3. **Fourth-derivative nonlocal reaction convolution**:
   * `nonlocalReactionDx4Lp`: fourth spatial derivative `G^{(4)} * F(w, ·)` in `L²(ℝ; ℝ)`
     with Fourier law, linear growth bound, and Lipschitz bound (`\label{etsp2gpeat}`,
     `\label{fub1}`).

## Main declarations

* `Papers.«arxiv-2503.06811».biLaplacianSymbol`,
  `Papers.«arxiv-2503.06811».contractionConst`
* `Papers.«arxiv-2503.06811».realMultiplierCLM`
* `Papers.«arxiv-2503.06811».semigroupMult`, `Papers.«arxiv-2503.06811».semigroupCLM`
* `Papers.«arxiv-2503.06811».nonlocalReactionDx4Lp`

## Source correspondence

* `main.tex` (Sections 1–2):
  * `\label{hf}`, `\label{qlt}`, `\label{contr}`: `biLaplacianSymbol`, `contractionConst`,
    `semigroupMult`, `semigroupCLM`
  * `\label{etsp2gpeat}`, `\label{fub1}`: `nonlocalReactionDx4Lp`,
    `realFourierLp_nonlocalReactionDx4Lp_ae`, `norm_nonlocalReactionDx4Lp_sub_le`
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_06811

/-! ### Section 1: Bi-Laplacian Fourier symbol and contraction constant -/

/-- Frequency symbol `-p⁴ + i b p + a` of the linear bi-Laplacian drift-growth operator
`\label{hf}`. -/
def biLaplacianSymbol (a b p : ℝ) : ℂ :=
  -(p : ℂ) ^ 4 + Complex.I * (b : ℂ) * (p : ℂ) + (a : ℂ)

/-- Definitional unfolding of `biLaplacianSymbol`. -/
theorem biLaplacianSymbol_def (a b p : ℝ) :
    biLaplacianSymbol a b p = -(p : ℂ) ^ 4 + Complex.I * (b : ℂ) * (p : ℂ) + (a : ℂ) := by
  unfold biLaplacianSymbol; rfl

/-- Evaluation formula for `biLaplacianSymbol`. -/
@[simp]
theorem biLaplacianSymbol_apply (a b p : ℝ) :
    biLaplacianSymbol a b p = -(p : ℂ) ^ 4 + Complex.I * (b : ℂ) * (p : ℂ) + (a : ℂ) := by
  unfold biLaplacianSymbol; rfl

/-- Real part of `biLaplacianSymbol a b p` equals `-p⁴ + a`. -/
theorem re_biLaplacianSymbol (a b p : ℝ) : (biLaplacianSymbol a b p).re = -p ^ 4 + a := by
  rw [biLaplacianSymbol_def]; simp [← Complex.ofReal_pow]

/-- Hermitian reflection symmetry `biLaplacianSymbol a b (-p) = conj (biLaplacianSymbol a b p)`. -/
theorem biLaplacianSymbol_neg (a b p : ℝ) :
    biLaplacianSymbol a b (-p) = starRingEnd ℂ (biLaplacianSymbol a b p) := by
  rw [biLaplacianSymbol_def, biLaplacianSymbol_def]
  simp [Complex.conj_I, Complex.conj_ofReal]; ring

/-- Continuity of `p ↦ biLaplacianSymbol a b p`. -/
theorem continuous_biLaplacianSymbol (a b : ℝ) : Continuous (biLaplacianSymbol a b) := by
  rw [show biLaplacianSymbol a b =
      fun p : ℝ ↦ -(p : ℂ) ^ 4 + Complex.I * (b : ℂ) * (p : ℂ) + (a : ℂ) from
    funext (biLaplacianSymbol_def a b)]
  fun_prop

/-- Contraction constant `g * l * √(T² e^{2aT} (1 + 2 (a + |b| + 1)²) + 2)` from
`\label{qlt}` and `\label{contr}`. -/
def contractionConst (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) (l T a b : ℝ) : ℝ :=
  kernelConst G * l *
    Real.sqrt (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2)

/-- Definitional unfolding of `contractionConst`. -/
theorem contractionConst_def (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) (l T a b : ℝ) :
    contractionConst G l T a b = kernelConst G * l *
      Real.sqrt (T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2) := by
  unfold contractionConst; rfl

/-- Nonnegativity of `contractionConst G l T a b` when `0 ≤ l`. -/
theorem contractionConst_nonneg (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) {l : ℝ}
    (hl : 0 ≤ l) (T a b : ℝ) : 0 ≤ contractionConst G l T a b := by
  rw [contractionConst_def]
  exact mul_nonneg (mul_nonneg (kernelConst_nonneg G) hl) (Real.sqrt_nonneg _)

/-- Positivity of `contractionConst G l T a b` under `KernelAssumptions G` and `0 < l`. -/
theorem contractionConst_pos {G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4}
    (hG : KernelAssumptions G) {l : ℝ} (hl : 0 < l) (T a b : ℝ) :
    0 < contractionConst G l T a b := by
  rw [contractionConst_def]
  have hrad : 0 < T ^ 2 * Real.exp (2 * a * T) * (1 + 2 * (a + |b| + 1) ^ 2) + 2 := by
    positivity
  exact mul_pos (mul_pos (kernelConst_pos hG) hl) (Real.sqrt_pos.mpr hrad)

/-- Monotonicity of `contractionConst` with respect to the time horizon `T` when `0 ≤ a` and
`0 ≤ l`. -/
theorem contractionConst_le_of_le (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4) {l : ℝ}
    (hl : 0 ≤ l) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    contractionConst G l T₁ a b ≤ contractionConst G l T₂ a b := by
  rw [contractionConst_def, contractionConst_def]
  have hTsq : T₁ ^ 2 ≤ T₂ ^ 2 := pow_le_pow_left₀ hT₁ hT₁₂ 2
  have hexp : Real.exp (2 * a * T₁) ≤ Real.exp (2 * a * T₂) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hrad :
      T₁ ^ 2 * Real.exp (2 * a * T₁) * (1 + 2 * (a + |b| + 1) ^ 2) + 2 ≤
        T₂ ^ 2 * Real.exp (2 * a * T₂) * (1 + 2 * (a + |b| + 1) ^ 2) + 2 := by
    have hcoeff : 0 ≤ 1 + 2 * (a + |b| + 1) ^ 2 := by positivity
    have hprod : T₁ ^ 2 * Real.exp (2 * a * T₁) ≤ T₂ ^ 2 * Real.exp (2 * a * T₂) :=
      mul_le_mul hTsq hexp (Real.exp_pos _).le (sq_nonneg T₂)
    nlinarith
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad)
    (mul_nonneg (kernelConst_nonneg G) hl)

/-! ### Section 2: Bounded `L²(ℝ; ℝ)` Fourier multipliers and spatial semigroup -/

private lemma memLp_mulComplex {m : ℝ → ℂ} (hm : AEStronglyMeasurable m volume) {C : ℝ}
    (hb : ∀ p : ℝ, ‖m p‖ ≤ C) (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun p : ℝ ↦ m p * g p) 2 (volume : Measure ℝ) :=
  ((MeasureTheory.Lp.memLp g).norm.const_mul C).mono'
    (hm.mul (MeasureTheory.Lp.aestronglyMeasurable g))
    (.of_forall fun p ↦ (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)))

/-- Bounded complex-linear Fourier multiplier operator `g ↦ (m · g)` on `L²(ℝ; ℂ)` for an a.e.
measurable symbol bounded by `C`. -/
def complexMultiplierCLM (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ p : ℝ, ‖m p‖ ≤ C) :
    MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      MeasureTheory.Lp ℂ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_mulComplex hm hb g).toLp (fun p ↦ m p * g p)
      map_add' := fun g₁ g₂ ↦ MeasureTheory.Lp.ext <| by
        filter_upwards [(memLp_mulComplex hm hb (g₁ + g₂)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add ((memLp_mulComplex hm hb g₁).toLp _)
            ((memLp_mulComplex hm hb g₂).toLp _),
          (memLp_mulComplex hm hb g₁).coeFn_toLp, (memLp_mulComplex hm hb g₂).coeFn_toLp,
          MeasureTheory.Lp.coeFn_add g₁ g₂] with p h12 hadd h1 h2 hg
        rw [h12, hadd, Pi.add_apply, h1, h2, hg, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ MeasureTheory.Lp.ext <| by
        filter_upwards [(memLp_mulComplex hm hb (c • g)).coeFn_toLp,
          MeasureTheory.Lp.coeFn_smul c ((memLp_mulComplex hm hb g).toLp (fun p ↦ m p * g p)),
          (memLp_mulComplex hm hb g).coeFn_toLp, MeasureTheory.Lp.coeFn_smul c g]
          with p hpc hps hp hcg
        dsimp only [RingHom.id_apply]
        rw [hpc, hps, Pi.smul_apply, smul_eq_mul, hp, hcg, Pi.smul_apply, smul_eq_mul,
          mul_left_comm] }
    C fun g ↦ by
      rw [← show ‖C • g‖ = C * ‖g‖ by rw [norm_smul, Real.norm_of_nonneg hC]]
      refine MeasureTheory.Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [(memLp_mulComplex hm hb g).coeFn_toLp,
        MeasureTheory.Lp.coeFn_smul C g] with p hp hs
      change ‖((memLp_mulComplex hm hb g).toLp (fun q ↦ m q * g q)) p‖ ≤ ‖(C • g) p‖
      rw [hp, hs, Pi.smul_apply, Complex.real_smul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)

/-- Almost-everywhere evaluation formula for `complexMultiplierCLM`. -/
theorem coeFn_complexMultiplierCLM (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ p : ℝ, ‖m p‖ ≤ C)
    (g : MeasureTheory.Lp ℂ 2 (volume : Measure ℝ)) :
    (complexMultiplierCLM m hm C hC hb g : ℝ → ℂ) =ᵐ[volume] fun p ↦ m p * g p :=
  (memLp_mulComplex hm hb g).coeFn_toLp

/-- Operator norm bound `‖complexMultiplierCLM m hm C hC hb‖ ≤ C`. -/
theorem norm_complexMultiplierCLM_le (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ p : ℝ, ‖m p‖ ≤ C) :
    ‖complexMultiplierCLM m hm C hC hb‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Bounded real-linear Fourier multiplier operator `F⁻¹ ∘ (m ·) ∘ F` on `L²(ℝ; ℝ)`. -/
def realMultiplierCLM (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ p : ℝ, ‖m p‖ ≤ C) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  invRealFourierCLM.comp
    (((complexMultiplierCLM m hm C hC hb).restrictScalars ℝ).comp
      realFourierLp.toContinuousLinearMap)

/-- Fourier multiplier action of `realMultiplierCLM` under Hermitian symbol symmetry
`m (-p) = conj (m p)`. -/
theorem realFourierLp_realMultiplierCLM_ae (m : ℝ → ℂ)
    (hm : AEStronglyMeasurable m volume) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ p : ℝ, ‖m p‖ ≤ C)
    (hsym : ∀ p : ℝ, m (-p) = starRingEnd ℂ (m p))
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (realMultiplierCLM m hm C hC hb w) p = m p * realFourierLp w p := by
  let mult := complexMultiplierCLM m hm C hC hb
  have hsym_g : ∀ᵐ p ∂(volume : Measure ℝ),
      (mult (realFourierLp w)) (-p) = starRingEnd ℂ ((mult (realFourierLp w)) p) := by
    have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
    filter_upwards [hqmp.ae_eq_comp (coeFn_complexMultiplierCLM m hm C hC hb (realFourierLp w)),
      coeFn_complexMultiplierCLM m hm C hC hb (realFourierLp w),
      hermitian_realFourierLp w] with p hp1 hp2 hw
    dsimp only [Function.comp_apply] at hp1; rw [hp1, hp2, hw, map_mul, hsym p]
  unfold realMultiplierCLM
  change ∀ᵐ p ∂volume, realFourierLp (invRealFourierCLM (mult (realFourierLp w))) p = _
  rw [realFourierLp_invRealFourierCLM_of_hermitian hsym_g]
  exact coeFn_complexMultiplierCLM m hm C hC hb (realFourierLp w)

/-- Fourier multiplier `exp (max τ 0 * (-p⁴ + i b p + a))` for the spatial bi-Laplacian
semigroup. -/
def semigroupMult (a b τ p : ℝ) : ℂ :=
  Complex.exp (((max τ 0 : ℝ) : ℂ) * biLaplacianSymbol a b p)

/-- Definitional unfolding of `semigroupMult`. -/
theorem semigroupMult_def (a b τ p : ℝ) :
    semigroupMult a b τ p = Complex.exp (((max τ 0 : ℝ) : ℂ) * biLaplacianSymbol a b p) := by
  unfold semigroupMult; rfl

/-- Pointwise bound `‖semigroupMult a b τ p‖ ≤ exp (a * max τ 0)`. -/
theorem norm_semigroupMult_le (a b τ p : ℝ) :
    ‖semigroupMult a b τ p‖ ≤ Real.exp (a * max τ 0) := by
  rw [semigroupMult_def, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_biLaplacianSymbol]
  refine Real.exp_le_exp.mpr ?_
  have hmax : 0 ≤ max τ 0 := le_max_right τ 0
  have hp4 : 0 ≤ p ^ 4 := by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring]; exact sq_nonneg _
  nlinarith

/-- Hermitian symmetry `semigroupMult a b τ (-p) = conj (semigroupMult a b τ p)`. -/
theorem semigroupMult_neg (a b τ p : ℝ) :
    semigroupMult a b τ (-p) = starRingEnd ℂ (semigroupMult a b τ p) := by
  rw [semigroupMult_def, semigroupMult_def, biLaplacianSymbol_neg, ← Complex.exp_conj,
    map_mul, Complex.conj_ofReal]

/-- For `τ ≤ 0`, `semigroupMult a b τ p = 1`. -/
theorem semigroupMult_zero (a b : ℝ) {τ : ℝ} (hτ : τ ≤ 0) (p : ℝ) :
    semigroupMult a b τ p = 1 := by
  rw [semigroupMult_def, max_eq_right hτ]; simp

/-- Continuity of `τ ↦ semigroupMult a b τ p` for fixed frequency `p`. -/
theorem continuous_semigroupMult_time (a b p : ℝ) :
    Continuous (fun τ : ℝ ↦ semigroupMult a b τ p) := by
  rw [show (fun τ : ℝ ↦ semigroupMult a b τ p) =
      fun τ : ℝ ↦ Complex.exp (((max τ 0 : ℝ) : ℂ) * biLaplacianSymbol a b p) from
    funext fun τ ↦ semigroupMult_def a b τ p]
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul continuous_const)

/-- Continuity of `p ↦ semigroupMult a b τ p` for fixed time lag `τ`. -/
theorem continuous_semigroupMult_freq (a b τ : ℝ) : Continuous (semigroupMult a b τ) := by
  rw [show semigroupMult a b τ =
      fun p : ℝ ↦ Complex.exp (((max τ 0 : ℝ) : ℂ) * biLaplacianSymbol a b p) from
    funext (semigroupMult_def a b τ)]
  exact Complex.continuous_exp.comp (continuous_const.mul (continuous_biLaplacianSymbol a b))

/-- Semigroup identity
`semigroupMult a b (τ₁ + τ₂) p = semigroupMult a b τ₁ p * semigroupMult a b τ₂ p` for `0 ≤ τ₁`
and `0 ≤ τ₂`. -/
theorem semigroupMult_add (a b : ℝ) {τ₁ τ₂ : ℝ} (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) (p : ℝ) :
    semigroupMult a b (τ₁ + τ₂) p = semigroupMult a b τ₁ p * semigroupMult a b τ₂ p := by
  rw [semigroupMult_def, semigroupMult_def, semigroupMult_def,
    max_eq_left (add_nonneg h₁ h₂), max_eq_left h₁, max_eq_left h₂,
    Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Linear spatial semigroup `exp (max τ 0 * (-∂_x^4 + b ∂_x + a))` as a bounded real-linear
operator on `L²(ℝ; ℝ)`. -/
def semigroupCLM (a b : ℝ) (_ha : 0 ≤ a) (τ : ℝ) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  realMultiplierCLM (semigroupMult a b τ)
    (continuous_semigroupMult_freq a b τ).aestronglyMeasurable
    (Real.exp (a * max τ 0)) (Real.exp_nonneg _) (norm_semigroupMult_le a b τ)

/-- Fourier multiplier action of `semigroupCLM`:
`realFourierLp (semigroupCLM a b ha τ w) p = semigroupMult a b τ p * realFourierLp w p` a.e. -/
theorem realFourierLp_semigroupCLM_ae (a b : ℝ) (ha : 0 ≤ a) (τ : ℝ)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (semigroupCLM a b ha τ w) p =
        semigroupMult a b τ p * realFourierLp w p := by
  unfold semigroupCLM
  exact realFourierLp_realMultiplierCLM_ae _ _ _ _ _ (semigroupMult_neg a b τ) w

/-- For `τ ≤ 0`, `semigroupCLM a b ha τ w = w`. -/
theorem semigroupCLM_zero (a b : ℝ) (ha : 0 ≤ a) {τ : ℝ} (hτ : τ ≤ 0)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    semigroupCLM a b ha τ w = w := by
  apply realFourierLp.injective; apply MeasureTheory.Lp.ext
  filter_upwards [realFourierLp_semigroupCLM_ae a b ha τ w] with p hp
  rw [hp, semigroupMult_zero a b hτ p, one_mul]

/-- Semigroup composition law `semigroupCLM a b ha (τ₁ + τ₂) w =`
`semigroupCLM a b ha τ₁ (semigroupCLM a b ha τ₂ w)` for `0 ≤ τ₁` and `0 ≤ τ₂`. -/
theorem semigroupCLM_add (a b : ℝ) (ha : 0 ≤ a) {τ₁ τ₂ : ℝ} (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    semigroupCLM a b ha (τ₁ + τ₂) w =
      semigroupCLM a b ha τ₁ (semigroupCLM a b ha τ₂ w) := by
  apply realFourierLp.injective; apply MeasureTheory.Lp.ext
  filter_upwards [realFourierLp_semigroupCLM_ae a b ha (τ₁ + τ₂) w,
    realFourierLp_semigroupCLM_ae a b ha τ₁ (semigroupCLM a b ha τ₂ w),
    realFourierLp_semigroupCLM_ae a b ha τ₂ w] with p h12 h1 h2
  rw [h12, h1, h2, semigroupMult_add a b h₁ h₂ p, mul_assoc]

/-- Exponential growth bound `‖semigroupCLM a b ha τ w‖ ≤ exp (a * max τ 0) * ‖w‖`. -/
theorem norm_semigroupCLM_le (a b : ℝ) (ha : 0 ≤ a) (τ : ℝ)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖semigroupCLM a b ha τ w‖ ≤ Real.exp (a * max τ 0) * ‖w‖ := by
  let c : ℝ := Real.exp (a * max τ 0)
  have hc : 0 ≤ c := Real.exp_nonneg _
  rw [← norm_realFourierLp (semigroupCLM a b ha τ w), ← norm_realFourierLp w]
  have hle : ‖realFourierLp (semigroupCLM a b ha τ w)‖ ≤ ‖c • realFourierLp w‖ := by
    refine MeasureTheory.Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [realFourierLp_semigroupCLM_ae a b ha τ w,
      MeasureTheory.Lp.coeFn_smul c (realFourierLp w)] with p hp hs
    rw [hp, hs, Pi.smul_apply, Complex.real_smul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (norm_semigroupMult_le a b τ p) (norm_nonneg _)
  rwa [norm_smul, Real.norm_of_nonneg hc] at hle

/-- Uniform exponential bound `‖semigroupCLM a b ha τ w‖ ≤ exp (a * T) * ‖w‖` for `τ ≤ T`
when `0 ≤ a` and `0 ≤ T`. -/
theorem norm_semigroupCLM_le_of_le {a b T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {τ : ℝ}
    (hτ : τ ≤ T) (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖semigroupCLM a b ha τ w‖ ≤ Real.exp (a * T) * ‖w‖ :=
  (norm_semigroupCLM_le a b ha τ w).trans (by gcongr; exact max_le hτ hT)

/-- Strong continuity `τ ↦ semigroupCLM a b ha τ w` in `L²(ℝ; ℝ)` for any `w ∈ L²(ℝ; ℝ)`. -/
theorem continuous_semigroupCLM_apply (a b : ℝ) (ha : 0 ≤ a)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    Continuous (fun τ : ℝ ↦ semigroupCLM a b ha τ w) := by
  rw [continuous_iff_continuousAt]; intro τ₀
  let F : ℝ → ℝ → ℝ := fun τ p ↦
    ‖(semigroupMult a b τ p - semigroupMult a b τ₀ p) * realFourierLp w p‖ ^ 2
  let bound : ℝ → ℝ := fun p ↦ (2 * Real.exp (a * max (τ₀ + 1) 0)) ^ 2 * ‖realFourierLp w p‖ ^ 2
  have hnorm_eq : ∀ τ : ℝ,
      ‖semigroupCLM a b ha τ w - semigroupCLM a b ha τ₀ w‖ ^ 2 = ∫ p : ℝ, F τ p := fun τ ↦ by
    rw [← norm_realFourierLp, map_sub, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_sub (realFourierLp (semigroupCLM a b ha τ w))
        (realFourierLp (semigroupCLM a b ha τ₀ w)),
      realFourierLp_semigroupCLM_ae a b ha τ w, realFourierLp_semigroupCLM_ae a b ha τ₀ w]
      with p hsub hp1 hp2
    change ‖(realFourierLp (semigroupCLM a b ha τ w) -
        realFourierLp (semigroupCLM a b ha τ₀ w)) p‖ ^ 2 = F τ p
    rw [hsub, Pi.sub_apply, hp1, hp2, ← sub_mul]
  have hmeas : ∀ᶠ τ in 𝓝 τ₀, AEStronglyMeasurable (F τ) volume := .of_forall fun τ ↦
    ((((continuous_semigroupMult_freq a b τ).sub
      (continuous_semigroupMult_freq a b τ₀)).aestronglyMeasurable.mul
      (MeasureTheory.Lp.aestronglyMeasurable (realFourierLp w))).norm.pow 2)
  have hbound : ∀ᶠ τ in 𝓝 τ₀, ∀ᵐ p ∂(volume : Measure ℝ), ‖F τ p‖ ≤ bound p := by
    filter_upwards [Metric.ball_mem_nhds τ₀ zero_lt_one] with τ hτ
    refine .of_forall fun p ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
    have hdiff_le : ‖semigroupMult a b τ p - semigroupMult a b τ₀ p‖ ≤
        2 * Real.exp (a * max (τ₀ + 1) 0) :=
      (norm_sub_le _ _).trans ((add_le_add (norm_semigroupMult_le a b τ p)
        (norm_semigroupMult_le a b τ₀ p)).trans (by
          have h1 : Real.exp (a * max τ 0) ≤ Real.exp (a * max (τ₀ + 1) 0) := by gcongr; linarith
          have h2 : Real.exp (a * max τ₀ 0) ≤ Real.exp (a * max (τ₀ + 1) 0) := by gcongr; linarith
          linarith))
    dsimp only [F, bound]; rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2) (sq_nonneg _)
  have hlim_pt : ∀ᵐ p ∂(volume : Measure ℝ), Tendsto (fun τ ↦ F τ p) (𝓝 τ₀) (𝓝 0) :=
    .of_forall fun p ↦ by
      have hc : Continuous (fun τ : ℝ ↦ F τ p) :=
        ((((continuous_semigroupMult_time a b p).sub continuous_const).mul
          continuous_const).norm).pow 2
      simpa [F] using hc.tendsto τ₀
  have hsq : Tendsto (fun τ : ℝ ↦ ‖semigroupCLM a b ha τ w - semigroupCLM a b ha τ₀ w‖ ^ 2)
      (𝓝 τ₀) (𝓝 0) := by
    simp_rw [hnorm_eq]
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence bound hmeas
      hbound (((MeasureTheory.Lp.memLp (realFourierLp w)).norm.integrable_sq).const_mul _) hlim_pt
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun τ ↦ Real.sqrt_sq (norm_nonneg _))

/-! ### Section 3: Fourth spatial derivative of the nonlocal reaction convolution -/

/-- Fourth spatial derivative `x ↦ ∫ y, G^{(4)}(x - y) * F(w(y), y)` of the nonlocal
convolution-reaction operator in `L²(ℝ; ℝ)` (`\label{etsp2gpeat}`). -/
def nonlocalReactionDx4Lp (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  (convolution_memLp_two (integrable_kernelFourthDeriv G)
    (MeasureTheory.Lp.memLp (reactionSuperpositionLp hF w))).toLp
    (fun x ↦ ∫ y : ℝ, kernelFourthDeriv G (x - y) * reactionSuperpositionLp hF w y)

/-- Fourier multiplier identity for `nonlocalReactionDx4Lp`:
`realFourierLp (nonlocalReactionDx4Lp G hF w) p =`
`p⁴ * realFourierLp (nonlocalReactionLp G hF w) p` almost everywhere on `ℝ`. -/
theorem realFourierLp_nonlocalReactionDx4Lp_ae
    (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      realFourierLp (nonlocalReactionDx4Lp G hF w) p =
        (p : ℂ) ^ 4 * realFourierLp (nonlocalReactionLp G hF w) p := by
  have hfv := MeasureTheory.Lp.memLp (reactionSuperpositionLp hF w)
  have htoLp : hfv.toLp (reactionSuperpositionLp hF w) = reactionSuperpositionLp hF w :=
    MeasureTheory.Lp.ext hfv.coeFn_toLp
  filter_upwards [paperFourierLp_convolution_ae (integrable_kernelFourthDeriv G) hfv,
    realFourierLp_nonlocalReactionLp_ae G hF w] with p hp1 hp2
  rw [realFourierLp_def]; unfold nonlocalReactionDx4Lp; rw [htoLp] at hp1
  rw [hp1, ← realFourierLp_def, hp2, paperFourierReal_kernelFourthDeriv G p]; ring

/-- Spatial `L²(ℝ)` linear growth bound for `nonlocalReactionDx4Lp`:
`‖nonlocalReactionDx4Lp G hF w‖ ≤ (∫ x, |kernelFourthDeriv G x|) * (k * ‖w‖ + ‖h‖_{L²})`. -/
theorem norm_nonlocalReactionDx4Lp_le (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖nonlocalReactionDx4Lp G hF w‖ ≤
      (∫ x : ℝ, |kernelFourthDeriv G x|) * (k * ‖w‖ + ‖hF.h_memLp.toLp h‖) := by
  have hfv := MeasureTheory.Lp.memLp (reactionSuperpositionLp hF w)
  have htoLp : hfv.toLp (reactionSuperpositionLp hF w) = reactionSuperpositionLp hF w :=
    MeasureTheory.Lp.ext hfv.coeFn_toLp
  calc ‖nonlocalReactionDx4Lp G hF w‖
      ≤ (∫ x : ℝ, ‖kernelFourthDeriv G x‖) * ‖hfv.toLp _‖ :=
        norm_convolution_toLp_le (integrable_kernelFourthDeriv G) hfv
    _ = (∫ x : ℝ, |kernelFourthDeriv G x|) * ‖reactionSuperpositionLp hF w‖ := by rw [htoLp]; rfl
    _ ≤ (∫ x : ℝ, |kernelFourthDeriv G x|) * (k * ‖w‖ + ‖hF.h_memLp.toLp h‖) :=
        mul_le_mul_of_nonneg_left (norm_reactionSuperposition_le hF w)
          (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Spatial `L²(ℝ)` Lipschitz bound for `nonlocalReactionDx4Lp` (`\label{etsp2gpeat}`,
`\label{fub1}`):
`‖nonlocalReactionDx4Lp G hF w₁ - nonlocalReactionDx4Lp G hF w₂‖ ≤
  (∫ x, |kernelFourthDeriv G x|) * l * ‖w₁ - w₂‖`. -/
theorem norm_nonlocalReactionDx4Lp_sub_le (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h)
    (w₁ w₂ : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) :
    ‖nonlocalReactionDx4Lp G hF w₁ - nonlocalReactionDx4Lp G hF w₂‖ ≤
      (∫ x : ℝ, |kernelFourthDeriv G x|) * l * ‖w₁ - w₂‖ := by
  let f₁ := reactionSuperpositionLp hF w₁; let f₂ := reactionSuperpositionLp hF w₂
  let C : ℝ := ∫ x : ℝ, |kernelFourthDeriv G x|
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ abs_nonneg _
  have hfour_sub :
      ‖nonlocalReactionDx4Lp G hF w₁ - nonlocalReactionDx4Lp G hF w₂‖ ^ 2 ≤
        C ^ 2 * ‖f₁ - f₂‖ ^ 2 := by
    rw [← norm_realFourierLp (nonlocalReactionDx4Lp G hF w₁ - nonlocalReactionDx4Lp G hF w₂),
      ← norm_realFourierLp (f₁ - f₂), map_sub, map_sub,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq,
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_mono_ae (MeasureTheory.Lp.memLp _).norm.integrable_sq
      ((MeasureTheory.Lp.memLp _).norm.integrable_sq.const_mul (C ^ 2)) ?_
    filter_upwards [
      MeasureTheory.Lp.coeFn_sub (realFourierLp (nonlocalReactionDx4Lp G hF w₁))
        (realFourierLp (nonlocalReactionDx4Lp G hF w₂)),
      realFourierLp_nonlocalReactionDx4Lp_ae G hF w₁,
      realFourierLp_nonlocalReactionDx4Lp_ae G hF w₂,
      realFourierLp_nonlocalReactionLp_ae G hF w₁, realFourierLp_nonlocalReactionLp_ae G hF w₂,
      MeasureTheory.Lp.coeFn_sub (realFourierLp f₁) (realFourierLp f₂)]
      with p hp1 hp2 hp3 hrl1 hrl2 hp4
    rw [hp1, Pi.sub_apply, hp2, hp3, hrl1, hrl2]
    have hdiff : (p : ℂ) ^ 4 * ((Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal (kernelVal G) p *
          realFourierLp f₁ p) -
        (p : ℂ) ^ 4 * ((Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal (kernelVal G) p *
          realFourierLp f₂ p) =
        ((Real.sqrt (2 * Real.pi) : ℂ) * paperFourierReal (kernelFourthDeriv G) p) *
          ((realFourierLp f₁ - realFourierLp f₂) p) := by
      rw [hp4, Pi.sub_apply, paperFourierReal_kernelFourthDeriv G p]; ring
    rw [hdiff, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow]
    have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hGp : Real.sqrt (2 * Real.pi) * ‖paperFourierReal (kernelFourthDeriv G) p‖ ≤ C := by
      have hle := mul_le_mul_of_nonneg_left (norm_paperFourierReal_le (kernelFourthDeriv G) p) hs.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at hle
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hGp 2) (sq_nonneg _)
  have h1 : ‖nonlocalReactionDx4Lp G hF w₁ - nonlocalReactionDx4Lp G hF w₂‖ ≤ C * ‖f₁ - f₂‖ := by
    nlinarith [norm_nonneg (nonlocalReactionDx4Lp G hF w₁ - nonlocalReactionDx4Lp G hF w₂),
      mul_nonneg hC_nn (norm_nonneg (f₁ - f₂)), mul_pow C ‖f₁ - f₂‖ 2]
  exact h1.trans ((mul_le_mul_of_nonneg_left (norm_reactionSuperposition_sub_le hF w₁ w₂)
    hC_nn).trans_eq (mul_assoc _ _ _).symm)

/-- Continuity of `nonlocalReactionDx4Lp G hF` on `L²(ℝ; ℝ)`. -/
theorem continuous_nonlocalReactionDx4Lp (G : TauCeti.Wkp (volume : Measure ℝ) ⊤ 1 4)
    {F : ℝ → ℝ → ℝ} {k l : ℝ} {h : ℝ → ℝ} (hF : ReactionAssumptions F k l h) :
    Continuous (nonlocalReactionDx4Lp G hF) := by
  let Lc : ℝ≥0 := ⟨(∫ x : ℝ, |kernelFourthDeriv G x|) * l,
    mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hF.l_pos.le⟩
  refine (LipschitzWith.of_dist_le_mul (K := Lc) fun w₁ w₂ ↦ ?_).continuous
  change dist (nonlocalReactionDx4Lp G hF w₁) (nonlocalReactionDx4Lp G hF w₂) ≤ _
  rw [dist_eq_norm, dist_eq_norm]; exact norm_nonlocalReactionDx4Lp_sub_le G hF w₁ w₂

end Papers.arxiv_2503_06811
