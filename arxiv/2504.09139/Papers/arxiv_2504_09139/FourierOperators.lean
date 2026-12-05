module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Exact inequalities and
   optimal recovery by inaccurate information", arXiv:2504.09139,
   https://arxiv.org/abs/2504.09139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Papers.arxiv_2504_09139.Defs
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import Mathlib.Analysis.Distribution.FourierMultiplier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Concrete Multiplier Symbols, Angular Fourier Operators, and Schwartz Differential Bridges

This module formalizes the concrete weight symbols, the angular-frequency $L_2(\mathbb{R}^d)$
Fourier transform and its Plancherel conjugation to `WeightedDomain 2`, the Fourier multiplier
recovery spaces and operators, and the bridges to classical partial derivatives and the negative
Laplacian on Schwartz functions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_09139.weylSymbol` and `Papers.arxiv_2504_09139.anisotropicSymbol`:
  the Weyl coordinate symbol $\varphi_s(\xi) = i \xi_s$ and the anisotropic symbol
  $\psi_\theta(\xi) = (\sum_{r=1}^d |\xi_r|^\theta)^{2/\theta}$, together with continuity, full
  positive modulus range, and almost-everywhere nonvanishing.
* `Papers.arxiv_2504_09139.dilateTwoPiL2`, `Papers.arxiv_2504_09139.unitaryAngularFourier`,
  `Papers.arxiv_2504_09139.angularFourier`, and `Papers.arxiv_2504_09139.angularFourierInv`:
  the unitary $(2\pi)$-dilated $L_2(\mathbb{R}^d)$ Fourier transform and the classical
  angular-frequency Fourier transform $(Fx)(\xi) = \int_{\mathbb{R}^d} x(t) e^{-i\langle t,
  \xi\rangle}\,dt$ (`coeFn_angularFourier_of_integrable`) with Plancherel scaling laws.
* `Papers.arxiv_2504_09139.FourierDomain`, `Papers.arxiv_2504_09139.fourierDomainEquiv`,
  `Papers.arxiv_2504_09139.fourierOp`, `Papers.arxiv_2504_09139.fourierTargetOp`,
  `Papers.arxiv_2504_09139.FourierClass`, and `Papers.arxiv_2504_09139.linearFourierMethod`:
  the Fourier multiplier space $\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d)$, norm-constrained class
  $W_F^{\mathcal{A}}(\mathbb{R}^d)$, Fourier multiplier operators $\Lambda_j =
  F^{-1}(\varphi^{\alpha^j} F\,\cdot)$, linear Fourier recovery methods, and exact Plancherel
  reduction identities to `WeightedDomain 2` and `WeightedClass 2`.
* `Papers.arxiv_2504_09139.WeylDerivDomain`, `Papers.arxiv_2504_09139.weylDerivOp`,
  `Papers.arxiv_2504_09139.AnisotropicDomain`, `Papers.arxiv_2504_09139.anisotropicOp`,
  `Papers.arxiv_2504_09139.FracLaplacianDomain`, and
  `Papers.arxiv_2504_09139.fracNegLaplacianOp`: specializations to Weyl fractional derivatives
  $D^\alpha$, anisotropic operators $\Lambda_\theta^\alpha$, and fractional powers of the negative
  Laplacian $(-\Delta)^\alpha$.
* `Papers.arxiv_2504_09139.schwartz_toLp_mem_weylDerivDomain`,
  `Papers.arxiv_2504_09139.schwartz_toLp_mem_anisotropicDomain`,
  `Papers.arxiv_2504_09139.fracNegLaplacianOp_schwartz_eq_neg_laplacian`, and
  `Papers.arxiv_2504_09139.weylDerivOp_schwartz_eq_lineDeriv`: membership of Schwartz functions
  in the Weyl and anisotropic domains and agreement of $(-\Delta)^1$ and $D^{e_s}$ on Schwartz
  functions with $-\Delta f$ and $\partial_{e_s} f$.

## Source correspondence

* Section 1 (`line 112` of `main.tex`) and Section 3 (`lines 433–451` of `main.tex`):
  `weylSymbol`, `anisotropicSymbol`, and their modulus, continuity, and full-range properties.
* Section 4 (`lines 455–484` of `main.tex`): `angularFourier`, `angularFourierInv`,
  `FourierDomain`, `fourierOp`, `fourierTargetOp`, `FourierClass`, `linearFourierMethod`, and the
  Plancherel reduction of recovery errors, optimal methods, and exact inequalities to $L_2$
  weighted multiplier spaces.
* Section 4 (`lines 501–555` of `main.tex`): `weylDerivOp`, `anisotropicOp`, `fracNegLaplacianOp`,
  and Schwartz-space identifications with directional derivatives and $-\Delta$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Finset Module
open scoped ENNReal NNReal FourierTransform SchwartzMap LineDeriv Laplacian

namespace Papers.arxiv_2504_09139

/-! ### Concrete Weight Symbols: Weyl and Anisotropic Multipliers -/

section ConcreteSymbols

/-- Coordinate Weyl derivative symbol $\varphi_s(\xi) = i \xi_s$ on $\mathbb{R}^d$. -/
def weylSymbol (d : ℕ) : Fin d → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun s ξ ↦ Complex.I * (ξ s : ℂ)

/-- Definitional expansion of `weylSymbol`. -/
theorem weylSymbol_def (d : ℕ) : weylSymbol d = fun s ξ ↦ Complex.I * (ξ s : ℂ) := rfl

/-- Pointwise evaluation of `weylSymbol`. -/
@[simp, grind =]
theorem weylSymbol_apply (d : ℕ) (s : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    weylSymbol d s ξ = Complex.I * (ξ s : ℂ) := rfl

/-- The complex modulus of `weylSymbol d s ξ` equals `|ξ s|`. -/
@[grind =]
theorem norm_weylSymbol (d : ℕ) (s : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖weylSymbol d s ξ‖ = |ξ s| := by simp [weylSymbol]

/-- Multi-weight modulus product $|(i \xi)|^\beta = \prod_{s=1}^d |\xi_s|^{\beta_s}$. -/
theorem weightAbsProd_weylSymbol (d : ℕ) (β : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd (weylSymbol d) β ξ = ∏ s : Fin d, |ξ s| ^ β s := by simp [weightAbsProd_def]

/-- Continuity of each coordinate of `weylSymbol`. -/
theorem continuous_weylSymbol (d : ℕ) (s : Fin d) : Continuous (weylSymbol d s) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ s))

/-- `weylSymbol d` satisfies `HasFullModulusRange` in every dimension $d \ge 0$. -/
theorem hasFullModulusRange_weylSymbol (d : ℕ) : HasFullModulusRange (weylSymbol d) := by
  rw [hasFullModulusRange_iff]
  exact fun a ha ↦ ⟨WithLp.toLp 2 a, fun s ↦ by rw [norm_weylSymbol]; exact abs_of_pos (ha s)⟩

/-- Each coordinate function `weylSymbol d s` is nonzero almost everywhere on $\mathbb{R}^d$. -/
theorem ae_ne_zero_weylSymbol (d : ℕ) (s : Fin d) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), weylSymbol d s ξ ≠ 0 := by
  let proj : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun ξ ↦ ξ s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker proj
  have hK : K ≠ ⊤ := by
    intro htop
    let e_s : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update (0 : Fin d → ℝ) s 1)
    have hmem : e_s ∈ K := htop ▸ Submodule.mem_top
    have hzero : Function.update (0 : Fin d → ℝ) s 1 s = 0 := hmem
    simp at hzero
  have hmeas : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (K : Set (EuclideanSpace ℝ (Fin d))) = 0 := Measure.addHaar_submodule volume K hK
  rw [ae_iff]
  have hset : {ξ : EuclideanSpace ℝ (Fin d) | ¬weylSymbol d s ξ ≠ 0} =
      (K : Set (EuclideanSpace ℝ (Fin d))) := by
    ext ξ; change ¬(Complex.I * (ξ s : ℂ) ≠ 0) ↔ ξ s = 0; simp
  rwa [hset]

/-- Anisotropic single-component symbol
$\psi_\theta(\xi) = (\sum_{r=1}^d |\xi_r|^\theta)^{2/\theta}$ on $\mathbb{R}^d$, indexed by
`Fin 1` to match the $k$-component multi-weight framework with $k = 1$. -/
def anisotropicSymbol (d : ℕ) (θ : ℝ) : Fin 1 → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun _ ξ ↦ (((∑ r : Fin d, |ξ r| ^ θ) ^ (2 / θ) : ℝ) : ℂ)

/-- Definitional expansion of `anisotropicSymbol`. -/
theorem anisotropicSymbol_def (d : ℕ) (θ : ℝ) :
    anisotropicSymbol d θ = fun _ ξ ↦ (((∑ r : Fin d, |ξ r| ^ θ) ^ (2 / θ) : ℝ) : ℂ) := rfl

/-- Pointwise evaluation of `anisotropicSymbol`. -/
@[simp, grind =]
theorem anisotropicSymbol_apply (d : ℕ) (θ : ℝ) (s : Fin 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol d θ s ξ = (((∑ r : Fin d, |ξ r| ^ θ) ^ (2 / θ) : ℝ) : ℂ) := rfl

/-- The complex modulus of `anisotropicSymbol d θ s ξ` equals
$(\sum_{r=1}^d |\xi_r|^\theta)^{2/\theta}$. -/
theorem norm_anisotropicSymbol (d : ℕ) (θ : ℝ) (s : Fin 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖anisotropicSymbol d θ s ξ‖ = (∑ r : Fin d, |ξ r| ^ θ) ^ (2 / θ) := by
  rw [anisotropicSymbol_apply, Complex.norm_real, Real.norm_of_nonneg]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Multi-weight modulus product for `anisotropicSymbol`. -/
theorem weightAbsProd_anisotropicSymbol (d : ℕ) (θ : ℝ) (β : Fin 1 → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    weightAbsProd (anisotropicSymbol d θ) β ξ =
      ((∑ r : Fin d, |ξ r| ^ θ) ^ (2 / θ)) ^ β 0 := by
  rw [weightAbsProd_def, Fin.prod_univ_one, norm_anisotropicSymbol]

/-- At $\theta = 2$, `anisotropicSymbol d 2` equals the squared Euclidean norm $\|\xi\|^2$. -/
theorem anisotropicSymbol_two_apply (d : ℕ) (s : Fin 1) (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol d 2 s ξ = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [anisotropicSymbol_apply]; congr 1
  have hdiv : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hdiv, Real.rpow_one, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.norm_eq_abs, Real.rpow_two]

/-- Continuity of `anisotropicSymbol d θ` for $\theta > 0$. -/
theorem continuous_anisotropicSymbol (d : ℕ) {θ : ℝ} (hθ : 0 < θ) (s : Fin 1) :
    Continuous (anisotropicSymbol d θ s) := by
  refine Complex.continuous_ofReal.comp ?_
  have hterm : ∀ r : Fin d, Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ |ξ r| ^ θ) :=
    fun r ↦ ((PiLp.continuous_apply 2 _ r).abs).rpow_const fun _ ↦ Or.inr hθ.le
  have hsum : ∀ S : Finset (Fin d),
      Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ r ∈ S, |ξ r| ^ θ) := by
    intro S; induction S using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons r S hr ih =>
      have heq : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ∑ t ∈ Finset.cons r S hr, |ξ t| ^ θ) =
          fun ξ ↦ |ξ r| ^ θ + ∑ t ∈ S, |ξ t| ^ θ := funext fun _ ↦ Finset.sum_cons hr
      rw [heq]; exact (hterm r).add ih
  exact (hsum Finset.univ).rpow_const fun _ ↦ Or.inr (div_nonneg zero_le_two hθ.le)

/-- `anisotropicSymbol d θ` satisfies `HasFullModulusRange` whenever $d \ge 1$ and $\theta > 0$. -/
theorem hasFullModulusRange_anisotropicSymbol {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ) :
    HasFullModulusRange (anisotropicSymbol d θ) := by
  rw [hasFullModulusRange_iff]
  intro a ha
  let i₀ : Fin d := ⟨0, hd⟩
  have ha0 : 0 < a 0 := ha 0
  let c₀ : ℝ := a 0 ^ ((1 : ℝ) / 2)
  let ξ₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update (0 : Fin d → ℝ) i₀ c₀)
  refine ⟨ξ₀, fun s ↦ ?_⟩
  rw [Subsingleton.elim s 0, norm_anisotropicSymbol]
  have hsum : (∑ r : Fin d, |ξ₀ r| ^ θ) = a 0 ^ (θ / 2) := by
    rw [Finset.sum_eq_single i₀]
    · have hi₀ : ξ₀ i₀ = c₀ := Function.update_self i₀ c₀ (0 : Fin d → ℝ)
      rw [hi₀, abs_of_pos (Real.rpow_pos_of_pos ha0 _), ← Real.rpow_mul ha0.le, one_div_mul_eq_div]
    · intro r _ hr
      have hne : ξ₀ r = 0 := Function.update_of_ne hr c₀ (0 : Fin d → ℝ)
      rw [hne, abs_zero, Real.zero_rpow hθ.ne']
    · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀
  rw [hsum, ← Real.rpow_mul ha0.le]
  have hexp : θ / 2 * (2 / θ) = 1 := by field_simp [hθ.ne']
  rw [hexp, Real.rpow_one]

/-- For $\theta > 0$, `anisotropicSymbol d θ s ξ = 0` if and only if $\xi = 0$. -/
theorem anisotropicSymbol_eq_zero_iff {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (s : Fin 1)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    anisotropicSymbol d θ s ξ = 0 ↔ ξ = 0 := by
  have hnonneg : 0 ≤ ∑ r : Fin d, |ξ r| ^ θ :=
    Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [anisotropicSymbol_apply, Complex.ofReal_eq_zero,
    Real.rpow_eq_zero hnonneg (div_pos zero_lt_two hθ).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  constructor
  · intro h; ext r
    have hr := h r (Finset.mem_univ r)
    rw [Real.rpow_eq_zero (abs_nonneg _) hθ.ne', abs_eq_zero] at hr
    simpa using hr
  · rintro rfl r _; simp [Real.zero_rpow hθ.ne']

/-- When $d \ge 1$ and $\theta > 0$, `anisotropicSymbol d θ s` is nonzero almost everywhere on
$\mathbb{R}^d$. -/
theorem ae_ne_zero_anisotropicSymbol {d : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ) (s : Fin 1) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), anisotropicSymbol d θ s ξ ≠ 0 := by
  have hbot : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro htop
    let i₀ : Fin d := ⟨0, hd⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Function.update (0 : Fin d → ℝ) i₀ 1)
    have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := htop ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h1 : e₀ i₀ = 0 := by rw [hmem]; rfl
    have h2 : e₀ i₀ = 1 := Function.update_self i₀ 1 (0 : Fin d → ℝ)
    linarith
  have hmeas : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume ⊥ hbot
  rw [ae_iff]
  have hset : {ξ : EuclideanSpace ℝ (Fin d) | ¬anisotropicSymbol d θ s ξ ≠ 0} =
      ((⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Classical.not_not, SetLike.mem_coe, Submodule.mem_bot,
      anisotropicSymbol_eq_zero_iff hθ s ξ]
  rwa [hset]

end ConcreteSymbols

/-! ### Angular-Frequency $L_2(\mathbb{R}^d)$ Fourier Transform -/

section AngularFourier

/-- Unitary $\mathbb{C}$-linear dilation on $L_2(\mathbb{R}^d)$ by $2\pi$, sending $g$ almost
everywhere to $\xi \mapsto (2\pi)^{-d/2} g((2\pi)^{-1} \xi)$. -/
def dilateTwoPiL2 (d : ℕ) : LpRd 2 d ≃ₗᵢ[ℂ] LpRd 2 d :=
  let eℝ := Measure.dilateLp (F := ℂ) (E := EuclideanSpace ℝ (Fin d))
    (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 (2 * Real.pi) Real.two_pi_pos
  { toFun := eℝ
    invFun := eℝ.symm
    left_inv := by exact eℝ.left_inv
    right_inv := by exact eℝ.right_inv
    map_add' := by exact eℝ.map_add
    map_smul' := by
      intro c g; rw [RingHom.id_apply]; apply Lp.ext
      have hqmp := Measure.quasiMeasurePreserving_smul
        (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero Real.two_pi_pos.ne')
      filter_upwards [Measure.coeFn_dilateLp
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := 2) Real.two_pi_pos (c • g),
        hqmp.ae_eq_comp (Lp.coeFn_smul c g), Lp.coeFn_smul c (eℝ g),
        Measure.coeFn_dilateLp
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := 2) Real.two_pi_pos g]
        with ξ h1 h2 h3 h4
      simp only [Function.comp_apply, Pi.smul_apply] at h2 h3
      change eℝ (c • g) ξ = (c • eℝ g) ξ; rw [h1, h2, h3, h4, smul_comm]
    norm_map' := by exact eℝ.norm_map }

/-- Almost-everywhere pointwise formula for `dilateTwoPiL2 d`. -/
theorem coeFn_dilateTwoPiL2 (d : ℕ) (g : LpRd 2 d) :
    (dilateTwoPiL2 d g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) • g ((2 * Real.pi)⁻¹ • ξ) := by
  filter_upwards [Measure.coeFn_dilateLp
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (p := 2) Real.two_pi_pos g] with ξ hξ
  simpa [dilateTwoPiL2, finrank_euclideanSpace_fin] using hξ

/-- Unitary angular-frequency $L_2(\mathbb{R}^d)$ Fourier transform
$x \mapsto (2\pi)^{-d/2} (Fx)$, obtained by composing Mathlib's $L_2$ Fourier transform with
`dilateTwoPiL2 d`. -/
def unitaryAngularFourier (d : ℕ) : LpRd 2 d ≃ₗᵢ[ℂ] LpRd 2 d :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).trans (dilateTwoPiL2 d)

/-- Definitional expansion of `unitaryAngularFourier`. -/
theorem unitaryAngularFourier_def (d : ℕ) :
    unitaryAngularFourier d =
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).trans (dilateTwoPiL2 d) := rfl

/-- Classical angular-frequency $L_2(\mathbb{R}^d)$ Fourier transform
$(Fx)(\xi) = \int_{\mathbb{R}^d} x(t) e^{-i\langle t, \xi\rangle}\,dt$ (extended continuously to
$L_2(\mathbb{R}^d)$), satisfying $Fx = (2\pi)^{d/2} \cdot \mathrm{unitaryAngularFourier}\,x$. -/
def angularFourier (d : ℕ) : LpRd 2 d ≃L[ℂ] LpRd 2 d where
  toFun x := ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • unitaryAngularFourier d x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' c x := by rw [RingHom.id_apply, (unitaryAngularFourier d).map_smul, smul_comm]
  invFun g := ((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) • (unitaryAngularFourier d).symm g
  left_inv x := by
    dsimp only
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ((2 * Real.pi) ^ ((d : ℝ) / 2)),
      (unitaryAngularFourier d).symm.map_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ),
      LinearIsometryEquiv.symm_apply_apply, smul_smul, ← Real.rpow_add Real.two_pi_pos,
      neg_add_cancel, Real.rpow_zero, one_smul]
  right_inv g := by
    dsimp only
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ((2 * Real.pi) ^ (-((d : ℝ) / 2))),
      (unitaryAngularFourier d).map_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ),
      LinearIsometryEquiv.apply_symm_apply, smul_smul, ← Real.rpow_add Real.two_pi_pos,
      add_neg_cancel, Real.rpow_zero, one_smul]
  continuous_toFun := by
    exact (unitaryAngularFourier d).continuous.const_smul ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)
  continuous_invFun := by
    exact (unitaryAngularFourier d).symm.continuous.const_smul
      ((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ)

/-- Inverse angular-frequency $L_2(\mathbb{R}^d)$ Fourier transform $F^{-1}$. -/
def angularFourierInv (d : ℕ) : LpRd 2 d ≃L[ℂ] LpRd 2 d := (angularFourier d).symm

/-- Definitional expansion of `angularFourierInv`. -/
theorem angularFourierInv_def (d : ℕ) : angularFourierInv d = (angularFourier d).symm := rfl

/-- Evaluation of `(angularFourier d).symm` as `angularFourierInv d`. -/
@[simp]
theorem angularFourier_symm_apply (d : ℕ) (g : LpRd 2 d) :
    (angularFourier d).symm g = angularFourierInv d g := rfl

/-- Left inverse identity $F^{-1}(F x) = x$ on $L_2(\mathbb{R}^d)$. -/
@[simp]
theorem angularFourierInv_angularFourier (d : ℕ) (x : LpRd 2 d) :
    angularFourierInv d (angularFourier d x) = x := (angularFourier d).symm_apply_apply x

/-- Right inverse identity $F(F^{-1} g) = g$ on $L_2(\mathbb{R}^d)$. -/
@[simp]
theorem angularFourier_angularFourierInv (d : ℕ) (g : LpRd 2 d) :
    angularFourier d (angularFourierInv d g) = g := (angularFourier d).apply_symm_apply g

/-- `angularFourier d x` equals $(2\pi)^{d/2}$ times `unitaryAngularFourier d x`. -/
theorem angularFourier_eq_smul_unitaryAngularFourier (d : ℕ) (x : LpRd 2 d) :
    angularFourier d x = ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • unitaryAngularFourier d x := rfl

/-- `angularFourierInv d g` equals $(2\pi)^{-d/2}$ times `(unitaryAngularFourier d).symm g`. -/
theorem angularFourierInv_eq_smul_unitaryAngularFourier_symm (d : ℕ) (g : LpRd 2 d) :
    angularFourierInv d g =
      ((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) • (unitaryAngularFourier d).symm g := rfl

/-- Expressing `unitaryAngularFourier d x` as $(2\pi)^{-d/2} \cdot F x$. -/
theorem unitaryAngularFourier_eq_smul_angularFourier (d : ℕ) (x : LpRd 2 d) :
    unitaryAngularFourier d x = ((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) • angularFourier d x := by
  rw [angularFourier_eq_smul_unitaryAngularFourier, smul_smul, ← Real.rpow_add Real.two_pi_pos,
    neg_add_cancel, Real.rpow_zero, one_smul]

/-- Applying `unitaryAngularFourier d` to `angularFourierInv d g` scales $g$ by $(2\pi)^{-d/2}$. -/
theorem unitaryAngularFourier_angularFourierInv (d : ℕ) (g : LpRd 2 d) :
    unitaryAngularFourier d (angularFourierInv d g) =
      ((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) • g := by
  rw [angularFourierInv_eq_smul_unitaryAngularFourier_symm,
    RCLike.real_smul_eq_coe_smul (K := ℂ) ((2 * Real.pi) ^ (-((d : ℝ) / 2))),
    (unitaryAngularFourier d).map_smul, ← RCLike.real_smul_eq_coe_smul (K := ℂ),
    LinearIsometryEquiv.apply_symm_apply]

/-- Almost-everywhere formula relating `angularFourier d x` to Mathlib's $L_2$ Fourier transform
evaluated at $(2\pi)^{-1} \xi$. -/
theorem coeFn_angularFourier (d : ℕ) (x : LpRd 2 d) :
    (angularFourier d x : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ x) ((2 * Real.pi)⁻¹ • ξ) := by
  let fx := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ x
  rw [angularFourier_eq_smul_unitaryAngularFourier, unitaryAngularFourier_def,
    LinearIsometryEquiv.trans_apply]
  filter_upwards [Lp.coeFn_smul (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ)) (dilateTwoPiL2 d fx),
    coeFn_dilateTwoPiL2 d fx] with ξ h1ξ h2ξ
  rw [h1ξ, Pi.smul_apply, h2ξ, smul_smul, ← Real.rpow_add Real.two_pi_pos, add_neg_cancel,
    Real.rpow_zero, one_smul]

/-- Explicit Fourier integral representation on $L_1(\mathbb{R}^d) \cap L_2(\mathbb{R}^d)$:
for any integrable, square-integrable function $f : \mathbb{R}^d \to \mathbb{C}$,
$(F f)(\xi) = \int_{\mathbb{R}^d} e^{-i \langle t, \xi \rangle} f(t)\,dt$ almost everywhere. -/
theorem coeFn_angularFourier_of_integrable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (angularFourier d (hf₂.toLp f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∫ t : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((inner ℝ t ξ : ℝ) * Complex.I)) * f t := by
  have hqmp := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero Real.two_pi_pos.ne')
  have hfourier : (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hf₂.toLp f))
        ((2 * Real.pi)⁻¹ • ξ)) =ᵐ[volume] fun ξ ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ) :=
    hqmp.ae_eq_comp (hf₁.coeFn_fourier_toLp hf₂)
  filter_upwards [coeFn_angularFourier d (hf₂.toLp f), hfourier] with ξ h1 h2
  rw [h1]
  change (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hf₂.toLp f))
      ((2 * Real.pi)⁻¹ • ξ) = _
  rw [h2, Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have hexp := TauCeti.exp_inner_mul_I_eq_fourierChar (-t) ξ
  rw [inner_neg_left, Complex.ofReal_neg, neg_mul, inner_neg_left] at hexp
  rw [Circle.smul_def, ← hexp, smul_eq_mul]

/-- Explicit Fourier integral representation of `angularFourier` on Schwartz functions. -/
theorem coeFn_angularFourier_schwartz (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (angularFourier d (f.toLp 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun ξ ↦ ∫ t : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((inner ℝ t ξ : ℝ) * Complex.I)) * f t :=
  coeFn_angularFourier_of_integrable f.integrable (f.memLp 2 volume)

/-- Plancherel scaling law $\|F x\|_{L_2(\mathbb{R}^d)} = (2\pi)^{d/2} \|x\|_{L_2(\mathbb{R}^d)}$.
-/
theorem norm_angularFourier (d : ℕ) (x : LpRd 2 d) :
    ‖angularFourier d x‖ = (2 * Real.pi) ^ ((d : ℝ) / 2) * ‖x‖ := by
  rw [angularFourier_eq_smul_unitaryAngularFourier, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _), LinearIsometryEquiv.norm_map]

/-- Inverse Plancherel scaling law
$\|F^{-1} g\|_{L_2(\mathbb{R}^d)} = (2\pi)^{-d/2} \|g\|_{L_2(\mathbb{R}^d)}$. -/
theorem norm_angularFourierInv (d : ℕ) (g : LpRd 2 d) :
    ‖angularFourierInv d g‖ = (2 * Real.pi) ^ (-((d : ℝ) / 2)) * ‖g‖ := by
  rw [angularFourierInv_eq_smul_unitaryAngularFourier_symm, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg Real.two_pi_pos.le _), LinearIsometryEquiv.norm_map]

end AngularFourier

/-! ### Fourier Multiplier Domain, Operators, Class, and Plancherel Reduction -/

section FourierMultipliers

/-- The Fourier multiplier space
$\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d) = \{x \in L_2(\mathbb{R}^d) : \varphi^{\alpha^j} F x
\in L_2(\mathbb{R}^d),\ j = 1, \ldots, N\}$. -/
def FourierDomain {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) : Submodule ℂ (LpRd 2 d) where
  carrier := {x : LpRd 2 d |
    ∀ j : Fin N, MemLp (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d x ξ) 2 volume}
  zero_mem' := by
    intro j; refine (MemLp.zero (p := 2) (μ := volume)).ae_eq ?_; rw [map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ
    rw [Pi.zero_apply, hξ, Pi.zero_apply, mul_zero]
  add_mem' := by
    intro x y hx hy j; refine ((hx j).add (hy j)).ae_eq ?_; rw [map_add]
    filter_upwards [Lp.coeFn_add (angularFourier d x) (angularFourier d y)] with ξ hξ
    change weightProd φ (α j) ξ * angularFourier d x ξ +
        weightProd φ (α j) ξ * angularFourier d y ξ =
      weightProd φ (α j) ξ * (angularFourier d x + angularFourier d y : LpRd 2 d) ξ
    rw [hξ, Pi.add_apply, mul_add]
  smul_mem' := by
    intro c x hx j; refine ((hx j).const_smul c).ae_eq ?_; rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (angularFourier d x)] with ξ hξ
    change c * (weightProd φ (α j) ξ * angularFourier d x ξ) =
      weightProd φ (α j) ξ * (c • angularFourier d x : LpRd 2 d) ξ
    rw [hξ, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Membership characterization for `FourierDomain`. -/
@[simp, grind =]
theorem mem_fourierDomain_iff {k d N : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    {α : Fin N → Fin k → ℝ} {x : LpRd 2 d} :
    x ∈ FourierDomain φ α ↔
      ∀ j : Fin N, MemLp (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d x ξ) 2 volume :=
  Iff.rfl

/-- An element $x \in L_2(\mathbb{R}^d)$ belongs to `FourierDomain φ α` if and only if its unitary
angular Fourier transform belongs to `WeightedDomain 2 φ α`. -/
theorem unitaryAngularFourier_mem_weightedDomain_iff {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin N → Fin k → ℝ} {x : LpRd 2 d} :
    x ∈ FourierDomain φ α ↔ unitaryAngularFourier d x ∈ WeightedDomain 2 φ α := by
  rw [mem_fourierDomain_iff, mem_weightedDomain_iff]
  constructor
  · intro hx j
    let c : ℝ := (2 * Real.pi) ^ (-((d : ℝ) / 2))
    refine ((hx j).const_smul c).ae_eq ?_
    rw [unitaryAngularFourier_eq_smul_angularFourier]
    filter_upwards [Lp.coeFn_smul c (angularFourier d x)] with ξ hξ
    change c • (weightProd φ (α j) ξ * angularFourier d x ξ) =
      weightProd φ (α j) ξ * (c • angularFourier d x : LpRd 2 d) ξ
    rw [hξ, Pi.smul_apply, Complex.real_smul, Complex.real_smul, mul_left_comm]
  · intro hz j
    let c : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2)
    refine ((hz j).const_smul c).ae_eq ?_
    rw [angularFourier_eq_smul_unitaryAngularFourier]
    filter_upwards [Lp.coeFn_smul c (unitaryAngularFourier d x)] with ξ hξ
    change c • (weightProd φ (α j) ξ * unitaryAngularFourier d x ξ) =
      weightProd φ (α j) ξ * (c • unitaryAngularFourier d x : LpRd 2 d) ξ
    rw [hξ, Pi.smul_apply, Complex.real_smul, Complex.real_smul, mul_left_comm]

/-- Linear equivalence $\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d) \simeq_{\mathbb{C}}
\mathcal{W}_2^{\mathcal{A}}(\mathbb{R}^d)$ induced by `unitaryAngularFourier d`. -/
def fourierDomainEquiv {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) : FourierDomain φ α ≃ₗ[ℂ] WeightedDomain 2 φ α where
  toFun x := ⟨unitaryAngularFourier d x.1, unitaryAngularFourier_mem_weightedDomain_iff.mp x.2⟩
  map_add' := by intro x y; ext1; exact (unitaryAngularFourier d).map_add x.1 y.1
  map_smul' := by intro c x; ext1; exact (unitaryAngularFourier d).map_smul c x.1
  invFun z := ⟨(unitaryAngularFourier d).symm z.1, by
    rw [unitaryAngularFourier_mem_weightedDomain_iff, LinearIsometryEquiv.apply_symm_apply]
    exact z.2⟩
  left_inv := by intro x; ext1; exact (unitaryAngularFourier d).symm_apply_apply x.1
  right_inv := by intro z; ext1; exact (unitaryAngularFourier d).apply_symm_apply z.1

/-- Underlying $L_2(\mathbb{R}^d)$ element of `fourierDomainEquiv φ α x`. -/
@[simp, grind =]
theorem coe_fourierDomainEquiv_apply {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (x : FourierDomain φ α) :
    (fourierDomainEquiv φ α x : LpRd 2 d) = unitaryAngularFourier d (x : LpRd 2 d) := rfl

/-- Underlying $L_2(\mathbb{R}^d)$ element of `(fourierDomainEquiv φ α).symm z`. -/
@[simp, grind =]
theorem coe_fourierDomainEquiv_symm_apply {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (z : WeightedDomain 2 φ α) :
    ((fourierDomainEquiv φ α).symm z : LpRd 2 d) =
      (unitaryAngularFourier d).symm (z : LpRd 2 d) := rfl

/-- Subtype formula for `fourierDomainEquiv φ α x`. -/
theorem fourierDomainEquiv_apply {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (x : FourierDomain φ α) :
    fourierDomainEquiv φ α x =
      ⟨unitaryAngularFourier d x.1, unitaryAngularFourier_mem_weightedDomain_iff.mp x.2⟩ := rfl

/-- Subtype formula for `(fourierDomainEquiv φ α).symm z`. -/
theorem fourierDomainEquiv_symm_apply {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (z : WeightedDomain 2 φ α) :
    (fourierDomainEquiv φ α).symm z =
      ⟨(unitaryAngularFourier d).symm z.1, by
        rw [unitaryAngularFourier_mem_weightedDomain_iff, LinearIsometryEquiv.apply_symm_apply]
        exact z.2⟩ := rfl

/-- The $j$-th Fourier multiplier operator
$\Lambda_j : \mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d) \to L_2(\mathbb{R}^d)$ defined by
$\Lambda_j x = F^{-1}(\varphi^{\alpha^j} F x)$. -/
def fourierOp {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (j : Fin N) : FourierDomain φ α →ₗ[ℂ] LpRd 2 d where
  toFun x := angularFourierInv d
    ((x.2 j).toLp (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d (x : LpRd 2 d) ξ))
  map_add' := by
    intro x y; rw [← map_add, ← MemLp.toLp_add]; congr 1; refine MemLp.toLp_congr _ _ ?_
    change (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d (x.1 + y.1) ξ) =ᵐ[volume] _
    rw [map_add]
    filter_upwards [Lp.coeFn_add (angularFourier d x.1) (angularFourier d y.1)] with ξ hξ
    simp only [Pi.add_apply] at hξ ⊢; rw [hξ, mul_add]
  map_smul' := by
    intro c x; rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]; congr 1
    refine MemLp.toLp_congr _ _ ?_
    change (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d (c • x.1) ξ) =ᵐ[volume] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (angularFourier d x.1)] with ξ hξ
    simp only [Pi.smul_apply, smul_eq_mul] at hξ ⊢; rw [hξ, mul_left_comm]

/-- Evaluation formula for `fourierOp`. -/
theorem fourierOp_apply {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (j : Fin N) (x : FourierDomain φ α) :
    fourierOp φ α j x = angularFourierInv d
      ((x.2 j).toLp (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d (x : LpRd 2 d) ξ)) := rfl

/-- Square-integrability of $\varphi^{\alpha^0} F x$ for $x \in \mathcal{W}_F^{\mathcal{A}}$ when
$\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$. -/
theorem memLp_fourier_weightProd_of_mem_convexHull {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (x : FourierDomain φ α) :
    MemLp (fun ξ ↦ weightProd φ α₀ ξ * angularFourier d (x : LpRd 2 d) ξ) 2 volume := by
  have hz := memLp_weightProd_of_mem_convexHull hφ hα hα₀ (fourierDomainEquiv φ α x)
  let c : ℝ := (2 * Real.pi) ^ ((d : ℝ) / 2)
  refine (hz.const_smul c).ae_eq ?_
  rw [coe_fourierDomainEquiv_apply, angularFourier_eq_smul_unitaryAngularFourier]
  filter_upwards [Lp.coeFn_smul c (unitaryAngularFourier d (x : LpRd 2 d))] with ξ hξ
  change c • (weightProd φ α₀ ξ * unitaryAngularFourier d (x : LpRd 2 d) ξ) =
    weightProd φ α₀ ξ * (c • unitaryAngularFourier d (x : LpRd 2 d) : LpRd 2 d) ξ
  rw [hξ, Pi.smul_apply, Complex.real_smul, Complex.real_smul, mul_left_comm]

/-- Target Fourier multiplier operator $\Lambda_0 x = F^{-1}(\varphi^{\alpha^0} F x)$ for
$\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$. -/
def fourierTargetOp {k d N : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ s, Continuous (φ s)) {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    FourierDomain φ α →ₗ[ℂ] LpRd 2 d where
  toFun x := angularFourierInv d
    ((memLp_fourier_weightProd_of_mem_convexHull hφ hα hα₀ x).toLp
      (fun ξ ↦ weightProd φ α₀ ξ * angularFourier d (x : LpRd 2 d) ξ))
  map_add' := by
    intro x y; rw [← map_add, ← MemLp.toLp_add]; congr 1; refine MemLp.toLp_congr _ _ ?_
    change (fun ξ ↦ weightProd φ α₀ ξ * angularFourier d (x.1 + y.1) ξ) =ᵐ[volume] _
    rw [map_add]
    filter_upwards [Lp.coeFn_add (angularFourier d x.1) (angularFourier d y.1)] with ξ hξ
    simp only [Pi.add_apply] at hξ ⊢; rw [hξ, mul_add]
  map_smul' := by
    intro c x; rw [RingHom.id_apply, ← map_smul, ← MemLp.toLp_const_smul]; congr 1
    refine MemLp.toLp_congr _ _ ?_
    change (fun ξ ↦ weightProd φ α₀ ξ * angularFourier d (c • x.1) ξ) =ᵐ[volume] _
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul c (angularFourier d x.1)] with ξ hξ
    simp only [Pi.smul_apply, smul_eq_mul] at hξ ⊢; rw [hξ, mul_left_comm]

/-- Evaluation formula for `fourierTargetOp`. -/
theorem fourierTargetOp_apply {k d N : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ s, Continuous (φ s)) {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (x : FourierDomain φ α) :
    fourierTargetOp hφ hα hα₀ x = angularFourierInv d
      ((memLp_fourier_weightProd_of_mem_convexHull hφ hα hα₀ x).toLp
        (fun ξ ↦ weightProd φ α₀ ξ * angularFourier d (x : LpRd 2 d) ξ)) := rfl

/-- Unitary Plancherel conjugation intertwining `fourierOp` with `weightOp 2`. -/
theorem unitaryAngularFourier_fourierOp {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (j : Fin N) (x : FourierDomain φ α) :
    unitaryAngularFourier d (fourierOp φ α j x) =
      weightOp 2 φ α j (fourierDomainEquiv φ α x) := by
  rw [fourierOp_apply, unitaryAngularFourier_angularFourierInv]
  let c : ℝ := (2 * Real.pi) ^ (-((d : ℝ) / 2))
  let u := (x.2 j).toLp (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d (x : LpRd 2 d) ξ)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c u, MemLp.coeFn_toLp (x.2 j),
    coeFn_weightOp 2 φ α j (fourierDomainEquiv φ α x),
    Lp.coeFn_smul c (angularFourier d (x : LpRd 2 d))] with ξ h1 h2 h3 h4
  change (c • u : LpRd 2 d) ξ = (weightOp 2 φ α j (fourierDomainEquiv φ α x) : LpRd 2 d) ξ
  rw [h1, Pi.smul_apply, h2, h3, coe_fourierDomainEquiv_apply,
    unitaryAngularFourier_eq_smul_angularFourier, h4, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul, mul_left_comm]

/-- Unitary Plancherel conjugation intertwining `fourierTargetOp` with `weightTargetOp 2`. -/
theorem unitaryAngularFourier_fourierTargetOp {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (x : FourierDomain φ α) :
    unitaryAngularFourier d (fourierTargetOp hφ hα hα₀ x) =
      weightTargetOp 2 hφ hα hα₀ (fourierDomainEquiv φ α x) := by
  rw [fourierTargetOp_apply, unitaryAngularFourier_angularFourierInv]
  let c : ℝ := (2 * Real.pi) ^ (-((d : ℝ) / 2))
  have hm := memLp_fourier_weightProd_of_mem_convexHull hφ hα hα₀ x
  let u := hm.toLp (fun ξ ↦ weightProd φ α₀ ξ * angularFourier d (x : LpRd 2 d) ξ)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c u, MemLp.coeFn_toLp hm,
    coeFn_weightTargetOp 2 hφ hα hα₀ (fourierDomainEquiv φ α x),
    Lp.coeFn_smul c (angularFourier d (x : LpRd 2 d))] with ξ h1 h2 h3 h4
  change (c • u : LpRd 2 d) ξ =
    (weightTargetOp 2 hφ hα hα₀ (fourierDomainEquiv φ α x) : LpRd 2 d) ξ
  rw [h1, Pi.smul_apply, h2, h3, coe_fourierDomainEquiv_apply,
    unitaryAngularFourier_eq_smul_angularFourier, h4, Pi.smul_apply,
    Complex.real_smul, Complex.real_smul, mul_left_comm]

/-- Isometric preservation of operator norms:
$\|\Lambda_j x\|_{L_2} = \|\varphi^{\alpha^j} (2\pi)^{-d/2} F x\|_{L_2}$. -/
@[simp]
theorem norm_fourierOp_eq {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (j : Fin N) (x : FourierDomain φ α) :
    ‖fourierOp φ α j x‖ = ‖weightOp 2 φ α j (fourierDomainEquiv φ α x)‖ := by
  rw [← (unitaryAngularFourier d).norm_map (fourierOp φ α j x), unitaryAngularFourier_fourierOp]

/-- Isometric preservation of the target operator norm:
$\|\Lambda_0 x\|_{L_2} = \|\varphi^{\alpha^0} (2\pi)^{-d/2} F x\|_{L_2}$. -/
@[simp]
theorem norm_fourierTargetOp_eq {k d N : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ s, Continuous (φ s)) {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (x : FourierDomain φ α) :
    ‖fourierTargetOp hφ hα hα₀ x‖ =
      ‖weightTargetOp 2 hφ hα hα₀ (fourierDomainEquiv φ α x)‖ := by
  rw [← (unitaryAngularFourier d).norm_map (fourierTargetOp hφ hα hα₀ x),
    unitaryAngularFourier_fourierTargetOp]

/-- Equality of operator norm tuples under `fourierDomainEquiv`. -/
@[simp]
theorem opNormTuple_fourierOp {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (x : FourierDomain φ α) :
    opNormTuple (fourierOp φ α) x = opNormTuple (weightOp 2 φ α) (fourierDomainEquiv φ α x) := by
  ext j; simp

/-- The constrained Fourier multiplier class
$W_F^{\mathcal{A}}(\mathbb{R}^d) = \{x \in \mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d) :
\|\Lambda_j x\|_{L_2(\mathbb{R}^d)} \le \delta_j,\ j = m + 1, \ldots, N\}$. -/
def FourierClass {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (m : ℕ) (δ : Fin N → ℝ) : Set (FourierDomain φ α) :=
  constraintSet m (fourierOp φ α) δ

/-- Definitional expansion of `FourierClass`. -/
theorem fourierClass_def {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    FourierClass φ α m δ = constraintSet m (fourierOp φ α) δ := rfl

/-- Membership characterization for `FourierClass`. -/
@[simp, grind =]
theorem mem_fourierClass_iff {k d N : ℕ} {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    {α : Fin N → Fin k → ℝ} {m : ℕ} {δ : Fin N → ℝ} {x : FourierDomain φ α} :
    x ∈ FourierClass φ α m δ ↔ ∀ j : Fin N, m ≤ j.1 → ‖fourierOp φ α j x‖ ≤ δ j := Iff.rfl

/-- When $m = N$, `FourierClass φ α N δ` is the entire space `Set.univ`. -/
@[simp]
theorem fourierClass_self {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    (α : Fin N → Fin k → ℝ) (δ : Fin N → ℝ) :
    FourierClass φ α N δ = Set.univ := constraintSet_self (fourierOp φ α) δ

/-- Equivalence between membership in `FourierClass φ α m δ` and membership of the conjugated
element in `WeightedClass 2 φ α m δ`. -/
theorem mem_fourierClass_iff_weightedClass {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin N → Fin k → ℝ}
    {m : ℕ} {δ : Fin N → ℝ} {x : FourierDomain φ α} :
    x ∈ FourierClass φ α m δ ↔ fourierDomainEquiv φ α x ∈ WeightedClass 2 φ α m δ := by
  simp [mem_fourierClass_iff, mem_weightedClass_iff]

/-- Linear Fourier multiplier recovery method
$\Phi(y) = F^{-1}\bigl(\sum_{i \in M} a_i F y_i\bigr)$ on $(L_2(\mathbb{R}^d))^m \to
L_2(\mathbb{R}^d)$ induced by essentially bounded measurable weights $a_i \in L_\infty$. -/
def linearFourierMethod {d m : ℕ} (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ) (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) :
    (Fin m → LpRd 2 d) → LpRd 2 d :=
  fun y ↦ angularFourierInv d (linearWeightMethod 2 M a ha (fun i ↦ angularFourier d (y i)))

/-- Definitional expansion of `linearFourierMethod`. -/
theorem linearFourierMethod_def {d m : ℕ} (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) (y : Fin m → LpRd 2 d) :
    linearFourierMethod M a ha y =
      angularFourierInv d (linearWeightMethod 2 M a ha (fun i ↦ angularFourier d (y i))) := rfl

/-- When $M = \emptyset$, `linearFourierMethod` reduces to the zero recovery method. -/
@[simp]
theorem linearFourierMethod_empty {d m : ℕ}
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ (∅ : Finset (Fin m)), MemLp (a i) ∞ volume) :
    linearFourierMethod ∅ a ha = 0 := by ext y : 1; simp [linearFourierMethod]

/-- `linearFourierMethod` maps the zero observation tuple `0` to `0`. -/
theorem linearFourierMethod_zero_apply {d m : ℕ} (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ) (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) :
    linearFourierMethod M a ha 0 = 0 := by
  have hzero : (fun i : Fin m ↦ angularFourier d ((0 : Fin m → LpRd 2 d) i)) = 0 := by
    ext i : 1; simp
  rw [linearFourierMethod_def, hzero, linearWeightMethod_zero_apply, map_zero]

/-- Conjugation of `linearFourierMethod` by `unitaryAngularFourier d` yields
`linearWeightMethod 2`. -/
theorem unitaryAngularFourier_linearFourierMethod {d m : ℕ} (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ)
    (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) (y : Fin m → LpRd 2 d) :
    unitaryAngularFourier d (linearFourierMethod M a ha y) =
      linearWeightMethod 2 M a ha (fun i ↦ unitaryAngularFourier d (y i)) := by
  rw [linearFourierMethod_def, unitaryAngularFourier_angularFourierInv]
  let c : ℝ := (2 * Real.pi) ^ (-((d : ℝ) / 2))
  let wF := linearWeightMethod 2 M a ha (fun i ↦ angularFourier d (y i))
  let wU := linearWeightMethod 2 M a ha (fun i ↦ unitaryAngularFourier d (y i))
  apply Lp.ext
  have hsmul : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ i : Fin m, (c • angularFourier d (y i) : LpRd 2 d) ξ = c • angularFourier d (y i) ξ :=
    eventually_all.mpr fun i ↦ Lp.coeFn_smul c (angularFourier d (y i))
  filter_upwards [Lp.coeFn_smul c wF,
    coeFn_linearWeightMethod 2 M a ha (fun i ↦ angularFourier d (y i)),
    coeFn_linearWeightMethod 2 M a ha (fun i ↦ unitaryAngularFourier d (y i)), hsmul]
    with ξ h1 h2 h3 h4
  change (c • wF : LpRd 2 d) ξ = (wU : LpRd 2 d) ξ
  rw [h1, Pi.smul_apply, h2, h3, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitaryAngularFourier_eq_smul_angularFourier d (y i), h4 i, Complex.real_smul,
    mul_left_comm]

/-- Plancherel reduction of the worst-case recovery error `methodError` of any recovery method
$\Phi : (L_2(\mathbb{R}^d))^m \to L_2(\mathbb{R}^d)$ to `WeightedClass 2`. -/
theorem methodError_fourier_eq_weighted {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (δ : Fin N → ℝ) (Φ : (Fin m → LpRd 2 d) → LpRd 2 d) :
    methodError (fourierTargetOp hφ hα hα₀) (FourierClass φ α m δ)
        (obsOp hm (fourierOp φ α)) (obsDelta hm δ) Φ =
      methodError (weightTargetOp 2 hφ hα hα₀) (WeightedClass 2 φ α m δ)
        (obsOp hm (weightOp 2 φ α)) (obsDelta hm δ)
        (fun z ↦ unitaryAngularFourier d (Φ (fun i ↦ (unitaryAngularFourier d).symm (z i)))) := by
  let Ψ : (Fin m → LpRd 2 d) → LpRd 2 d :=
    fun z ↦ unitaryAngularFourier d (Φ (fun i ↦ (unitaryAngularFourier d).symm (z i)))
  apply le_antisymm
  · rw [methodError_le_iff]
    intro x hx y hy
    have hx' : fourierDomainEquiv φ α x ∈ WeightedClass 2 φ α m δ :=
      mem_fourierClass_iff_weightedClass.mp hx
    let z : Fin m → LpRd 2 d := fun i ↦ unitaryAngularFourier d (y i)
    have hz : ∀ i : Fin m,
        ‖obsOp hm (weightOp 2 φ α) i (fourierDomainEquiv φ α x) - z i‖ ≤ obsDelta hm δ i := by
      intro i
      have hyi := hy i
      rw [← (unitaryAngularFourier d).norm_map (obsOp hm (fourierOp φ α) i x - y i),
        map_sub, obsOp_apply, unitaryAngularFourier_fourierOp] at hyi
      simpa [z, obsOp_apply] using hyi
    have hnorm : ‖fourierTargetOp hφ hα hα₀ x - Φ y‖ =
        ‖weightTargetOp 2 hφ hα hα₀ (fourierDomainEquiv φ α x) - Ψ z‖ := by
      have hy_eq : (fun i ↦ (unitaryAngularFourier d).symm (z i)) = y := by
        ext i : 1; exact (unitaryAngularFourier d).symm_apply_apply (y i)
      rw [← (unitaryAngularFourier d).norm_map (fourierTargetOp hφ hα hα₀ x - Φ y),
        map_sub, unitaryAngularFourier_fourierTargetOp]
      simp [Ψ, hy_eq]
    rw [hnorm]; exact le_methodError_of_admissible Ψ hx' hz
  · rw [methodError_le_iff]
    intro x' hx' z hz
    let x : FourierDomain φ α := (fourierDomainEquiv φ α).symm x'
    have hx : x ∈ FourierClass φ α m δ := by
      rw [mem_fourierClass_iff_weightedClass, LinearEquiv.apply_symm_apply]; exact hx'
    let y : Fin m → LpRd 2 d := fun i ↦ (unitaryAngularFourier d).symm (z i)
    have hy : ∀ i : Fin m, ‖obsOp hm (fourierOp φ α) i x - y i‖ ≤ obsDelta hm δ i := by
      intro i
      rw [← (unitaryAngularFourier d).norm_map (obsOp hm (fourierOp φ α) i x - y i), map_sub,
        obsOp_apply, unitaryAngularFourier_fourierOp, LinearEquiv.apply_symm_apply]
      simpa [y, obsOp_apply] using hz i
    have hnorm : ‖weightTargetOp 2 hφ hα hα₀ x' - Ψ z‖ = ‖fourierTargetOp hφ hα hα₀ x - Φ y‖ := by
      rw [← (unitaryAngularFourier d).norm_map (fourierTargetOp hφ hα hα₀ x - Φ y), map_sub,
        unitaryAngularFourier_fourierTargetOp, LinearEquiv.apply_symm_apply]
    rw [hnorm]; exact le_methodError_of_admissible Φ hx hy

/-- Plancherel equality of worst-case errors between `linearFourierMethod` and
`linearWeightMethod 2`. -/
theorem methodError_linearFourierMethod_eq_weighted {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (δ : Fin N → ℝ) (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ) (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) :
    methodError (fourierTargetOp hφ hα hα₀) (FourierClass φ α m δ)
        (obsOp hm (fourierOp φ α)) (obsDelta hm δ) (linearFourierMethod M a ha) =
      methodError (weightTargetOp 2 hφ hα hα₀) (WeightedClass 2 φ α m δ)
        (obsOp hm (weightOp 2 φ α)) (obsDelta hm δ) (linearWeightMethod 2 M a ha) := by
  rw [methodError_fourier_eq_weighted]; congr 1; ext z : 1
  rw [unitaryAngularFourier_linearFourierMethod]; congr 1; ext i : 1
  exact (unitaryAngularFourier d).apply_symm_apply (z i)

/-- Plancherel equality of optimal recovery errors between `FourierClass` and `WeightedClass 2`. -/
theorem optimalError_fourier_eq_weighted {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (δ : Fin N → ℝ) :
    optimalError (fourierTargetOp hφ hα hα₀) (FourierClass φ α m δ)
        (obsOp hm (fourierOp φ α)) (obsDelta hm δ) =
      optimalError (weightTargetOp 2 hφ hα hα₀) (WeightedClass 2 φ α m δ)
        (obsOp hm (weightOp 2 φ α)) (obsDelta hm δ) := by
  apply le_antisymm
  · refine le_iInf fun Ψ ↦ ?_
    let Φ : (Fin m → LpRd 2 d) → LpRd 2 d :=
      fun y ↦ (unitaryAngularFourier d).symm (Ψ (fun i ↦ unitaryAngularFourier d (y i)))
    refine (optimalError_le_methodError _ _ _ _ Φ).trans ?_
    rw [methodError_fourier_eq_weighted]
    have hΨ : (fun z ↦ unitaryAngularFourier d
        (Φ (fun i ↦ (unitaryAngularFourier d).symm (z i)))) = Ψ := by
      ext z : 1; simp only [Φ, LinearIsometryEquiv.apply_symm_apply]
    rw [hΨ]
  · refine le_iInf fun Φ ↦ ?_
    rw [methodError_fourier_eq_weighted]; exact optimalError_le_methodError _ _ _ _ _

/-- Optimality of a recovery method $\Phi$ on `FourierClass` is equivalent to optimality of its
Plancherel conjugate on `WeightedClass 2`. -/
theorem isOptimalMethod_fourier_iff_weighted {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (δ : Fin N → ℝ) (Φ : (Fin m → LpRd 2 d) → LpRd 2 d) :
    IsOptimalMethod (fourierTargetOp hφ hα hα₀) (FourierClass φ α m δ)
        (obsOp hm (fourierOp φ α)) (obsDelta hm δ) Φ ↔
      IsOptimalMethod (weightTargetOp 2 hφ hα hα₀) (WeightedClass 2 φ α m δ)
        (obsOp hm (weightOp 2 φ α)) (obsDelta hm δ)
        (fun z ↦ unitaryAngularFourier d (Φ (fun i ↦ (unitaryAngularFourier d).symm (z i)))) := by
  rw [isOptimalMethod_def, isOptimalMethod_def, methodError_fourier_eq_weighted,
    optimalError_fourier_eq_weighted]

/-- Optimality of `linearFourierMethod M a ha` on `FourierClass` is equivalent to optimality of
`linearWeightMethod 2 M a ha` on `WeightedClass 2`. -/
theorem isOptimalMethod_linearFourierMethod_iff {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (δ : Fin N → ℝ) (M : Finset (Fin m))
    (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ) (ha : ∀ i ∈ M, MemLp (a i) ∞ volume) :
    IsOptimalMethod (fourierTargetOp hφ hα hα₀) (FourierClass φ α m δ)
        (obsOp hm (fourierOp φ α)) (obsDelta hm δ) (linearFourierMethod M a ha) ↔
      IsOptimalMethod (weightTargetOp 2 hφ hα hα₀) (WeightedClass 2 φ α m δ)
        (obsOp hm (weightOp 2 φ α)) (obsDelta hm δ) (linearWeightMethod 2 M a ha) := by
  rw [isOptimalMethod_def, isOptimalMethod_def, methodError_linearFourierMethod_eq_weighted,
    optimalError_fourier_eq_weighted]

/-- Plancherel equality of `supTargetNorm` for any indexed subfamily `idx : Fin l → Fin N` of
Fourier multiplier operators (including any embedding `Fin l ↪ Fin N` via coercion). -/
theorem supTargetNorm_fourier_subfamily_eq_weighted {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (idx : Fin l → Fin N) (δ : Fin l → ℝ) :
    supTargetNorm (fourierTargetOp hφ hα hα₀) (fun s ↦ fourierOp φ α (idx s)) δ =
      supTargetNorm (weightTargetOp 2 hφ hα hα₀) (fun s ↦ weightOp 2 φ α (idx s)) δ := by
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ?_
    rw [norm_fourierTargetOp_eq]; exact le_supTargetNorm_of_le _ _ fun s ↦ by simpa using hx s
  · refine iSup₂_le fun z hz ↦ ?_
    let x := (fourierDomainEquiv φ α).symm z
    have hnorm : ‖weightTargetOp 2 hφ hα hα₀ z‖ = ‖fourierTargetOp hφ hα hα₀ x‖ := by simp [x]
    rw [hnorm]; exact le_supTargetNorm_of_le _ _ fun s ↦ by simpa [x] using hz s

/-- Plancherel equality of `supTargetNorm` for the full $N$-tuple of Fourier multiplier
operators. -/
theorem supTargetNorm_fourier_eq_weighted {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (δ : Fin N → ℝ) :
    supTargetNorm (fourierTargetOp hφ hα hα₀) (fourierOp φ α) δ =
      supTargetNorm (weightTargetOp 2 hφ hα hα₀) (weightOp 2 φ α) δ :=
  supTargetNorm_fourier_subfamily_eq_weighted hφ hα hα₀ id δ

/-- Equivalence of `IsExactInequalityReal` between any indexed subfamily `idx : Fin l → Fin N` of
Fourier multiplier operators and the corresponding subfamily of $L_2$ weighted multiplier
operators. -/
theorem isExactInequalityReal_fourier_subfamily_iff_weighted {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (idx : Fin l → Fin N) (κ : (Fin l → ℝ) → ℝ) :
    IsExactInequalityReal (fourierTargetOp hφ hα hα₀) (fun s ↦ fourierOp φ α (idx s)) κ ↔
      IsExactInequalityReal (weightTargetOp 2 hφ hα hα₀) (fun s ↦ weightOp 2 φ α (idx s)) κ := by
  let eX : FourierDomain φ α ≃ WeightedDomain 2 φ α := (fourierDomainEquiv φ α).toEquiv
  have htuple : ∀ x : FourierDomain φ α,
      opNormTuple (fun s ↦ fourierOp φ α (idx s)) x =
        opNormTuple (fun s ↦ weightOp 2 φ α (idx s)) (eX x) := fun x ↦ by ext s; simp [eX]
  rw [isExactInequalityReal_def, isExactInequalityReal_def]
  refine and_congr ?_ (not_congr ?_)
  · refine eX.forall_congr fun x ↦ ?_; rw [htuple x, norm_fourierTargetOp_eq]; rfl
  · refine eX.exists_congr fun x₀ ↦ ?_
    rw [htuple x₀, supTargetNorm_fourier_subfamily_eq_weighted hφ hα hα₀ idx]

/-- Equivalence of `IsExactInequalityReal` for the full $N$-tuple of Fourier multiplier operators
and the $L_2$ weighted multiplier operators. -/
theorem isExactInequalityReal_fourier_iff_weighted {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) (κ : (Fin N → ℝ) → ℝ) :
    IsExactInequalityReal (fourierTargetOp hφ hα hα₀) (fourierOp φ α) κ ↔
      IsExactInequalityReal (weightTargetOp 2 hφ hα hα₀) (weightOp 2 φ α) κ :=
  isExactInequalityReal_fourier_subfamily_iff_weighted hφ hα hα₀ id κ

end FourierMultipliers

/-! ### Concrete Differential Operators and Schwartz Bridges -/

section DifferentialOperators

/-- Domain $\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d)$ for Weyl fractional derivatives
($\varphi(\xi) = i \xi$). -/
def WeylDerivDomain {d N : ℕ} (α : Fin N → Fin d → ℝ) : Submodule ℂ (LpRd 2 d) :=
  FourierDomain (weylSymbol d) α

/-- Definitional expansion of `WeylDerivDomain`. -/
theorem weylDerivDomain_def {d N : ℕ} (α : Fin N → Fin d → ℝ) :
    WeylDerivDomain α = FourierDomain (weylSymbol d) α := rfl

/-- Membership characterization for `WeylDerivDomain`. -/
@[simp, grind =]
theorem mem_weylDerivDomain_iff {d N : ℕ} {α : Fin N → Fin d → ℝ} {x : LpRd 2 d} :
    x ∈ WeylDerivDomain α ↔
      ∀ j : Fin N,
        MemLp (fun ξ ↦ weightProd (weylSymbol d) (α j) ξ * angularFourier d x ξ) 2 volume :=
  Iff.rfl

/-- The $j$-th Weyl fractional derivative operator $D^{\alpha^j}$ with multiplier
$(i \xi)^{\alpha^j}$. -/
def weylDerivOp {d N : ℕ} (α : Fin N → Fin d → ℝ) (j : Fin N) :
    WeylDerivDomain α →ₗ[ℂ] LpRd 2 d := fourierOp (weylSymbol d) α j

/-- Definitional expansion of `weylDerivOp`. -/
theorem weylDerivOp_def {d N : ℕ} (α : Fin N → Fin d → ℝ) (j : Fin N) :
    weylDerivOp α j = fourierOp (weylSymbol d) α j := rfl

/-- Target Weyl fractional derivative operator $D^{\alpha^0}$ for
$\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$. -/
def weylDerivTargetOp {d N : ℕ} {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin d → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    WeylDerivDomain α →ₗ[ℂ] LpRd 2 d := fourierTargetOp (continuous_weylSymbol d) hα hα₀

/-- Definitional expansion of `weylDerivTargetOp`. -/
theorem weylDerivTargetOp_def {d N : ℕ} {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {α₀ : Fin d → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    weylDerivTargetOp hα hα₀ = fourierTargetOp (continuous_weylSymbol d) hα hα₀ := rfl

/-- Constrained class $W_F^{\mathcal{A}}(\mathbb{R}^d)$ for Weyl fractional derivatives. -/
def WeylDerivClass {d N : ℕ} (α : Fin N → Fin d → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    Set (WeylDerivDomain α) := FourierClass (weylSymbol d) α m δ

/-- Definitional expansion of `WeylDerivClass`. -/
theorem weylDerivClass_def {d N : ℕ} (α : Fin N → Fin d → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    WeylDerivClass α m δ = FourierClass (weylSymbol d) α m δ := rfl

/-- Membership characterization for `WeylDerivClass`. -/
@[simp, grind =]
theorem mem_weylDerivClass_iff {d N : ℕ} {α : Fin N → Fin d → ℝ} {m : ℕ} {δ : Fin N → ℝ}
    {x : WeylDerivDomain α} :
    x ∈ WeylDerivClass α m δ ↔ ∀ j : Fin N, m ≤ j.1 → ‖weylDerivOp α j x‖ ≤ δ j := Iff.rfl

/-- Domain $\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d)$ for the anisotropic operators
$\Lambda_\theta^{\alpha^j}$. -/
def AnisotropicDomain {d N : ℕ} (θ : ℝ) (α : Fin N → Fin 1 → ℝ) : Submodule ℂ (LpRd 2 d) :=
  FourierDomain (anisotropicSymbol d θ) α

/-- Definitional expansion of `AnisotropicDomain`. -/
theorem anisotropicDomain_def {d N : ℕ} (θ : ℝ) (α : Fin N → Fin 1 → ℝ) :
    AnisotropicDomain (d := d) θ α = FourierDomain (anisotropicSymbol d θ) α := rfl

/-- Membership characterization for `AnisotropicDomain`. -/
@[simp, grind =]
theorem mem_anisotropicDomain_iff {d N : ℕ} {θ : ℝ} {α : Fin N → Fin 1 → ℝ} {x : LpRd 2 d} :
    x ∈ AnisotropicDomain θ α ↔
      ∀ j : Fin N,
        MemLp (fun ξ ↦ weightProd (anisotropicSymbol d θ) (α j) ξ * angularFourier d x ξ)
          2 volume := Iff.rfl

/-- The $j$-th anisotropic Fourier multiplier operator $\Lambda_\theta^{\alpha^j}$. -/
def anisotropicOp {d N : ℕ} (θ : ℝ) (α : Fin N → Fin 1 → ℝ) (j : Fin N) :
    AnisotropicDomain (d := d) θ α →ₗ[ℂ] LpRd 2 d := fourierOp (anisotropicSymbol d θ) α j

/-- Definitional expansion of `anisotropicOp`. -/
theorem anisotropicOp_def {d N : ℕ} (θ : ℝ) (α : Fin N → Fin 1 → ℝ) (j : Fin N) :
    anisotropicOp (d := d) θ α j = fourierOp (anisotropicSymbol d θ) α j := rfl

/-- Target anisotropic Fourier multiplier operator $\Lambda_\theta^{\alpha^0}$ for $\theta > 0$
and $\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$. -/
def anisotropicTargetOp {d N : ℕ} {θ : ℝ} (hθ : 0 < θ) {α : Fin N → Fin 1 → ℝ}
    (hα : ∀ j s, 0 ≤ α j s) {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    AnisotropicDomain (d := d) θ α →ₗ[ℂ] LpRd 2 d :=
  fourierTargetOp (continuous_anisotropicSymbol d hθ) hα hα₀

/-- Definitional expansion of `anisotropicTargetOp`. -/
theorem anisotropicTargetOp_def {d N : ℕ} {θ : ℝ} (hθ : 0 < θ) {α : Fin N → Fin 1 → ℝ}
    (hα : ∀ j s, 0 ≤ α j s) {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    anisotropicTargetOp (d := d) hθ hα hα₀ =
      fourierTargetOp (continuous_anisotropicSymbol d hθ) hα hα₀ := rfl

/-- Constrained class $W_F^{\mathcal{A}}(\mathbb{R}^d)$ for the anisotropic operators
$\Lambda_\theta^{\alpha^j}$. -/
def AnisotropicClass {d N : ℕ} (θ : ℝ) (α : Fin N → Fin 1 → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    Set (AnisotropicDomain (d := d) θ α) := FourierClass (anisotropicSymbol d θ) α m δ

/-- Definitional expansion of `AnisotropicClass`. -/
theorem anisotropicClass_def {d N : ℕ} (θ : ℝ) (α : Fin N → Fin 1 → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    AnisotropicClass (d := d) θ α m δ = FourierClass (anisotropicSymbol d θ) α m δ := rfl

/-- Membership characterization for `AnisotropicClass`. -/
@[simp, grind =]
theorem mem_anisotropicClass_iff {d N : ℕ} {θ : ℝ} {α : Fin N → Fin 1 → ℝ} {m : ℕ}
    {δ : Fin N → ℝ} {x : AnisotropicDomain (d := d) θ α} :
    x ∈ AnisotropicClass (d := d) θ α m δ ↔
      ∀ j : Fin N, m ≤ j.1 → ‖anisotropicOp (d := d) θ α j x‖ ≤ δ j := Iff.rfl

/-- Domain $\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d)$ for fractional powers $(-\Delta)^{\alpha^j}$
of the negative Laplacian ($\theta = 2$). -/
def FracLaplacianDomain {d N : ℕ} (α : Fin N → Fin 1 → ℝ) : Submodule ℂ (LpRd 2 d) :=
  AnisotropicDomain (d := d) 2 α

/-- Definitional expansion of `FracLaplacianDomain`. -/
theorem fracLaplacianDomain_def {d N : ℕ} (α : Fin N → Fin 1 → ℝ) :
    FracLaplacianDomain (d := d) α = AnisotropicDomain (d := d) 2 α := rfl

/-- Membership characterization for `FracLaplacianDomain`. -/
@[simp, grind =]
theorem mem_fracLaplacianDomain_iff {d N : ℕ} {α : Fin N → Fin 1 → ℝ} {x : LpRd 2 d} :
    x ∈ FracLaplacianDomain α ↔
      ∀ j : Fin N,
        MemLp (fun ξ ↦ weightProd (anisotropicSymbol d 2) (α j) ξ * angularFourier d x ξ)
          2 volume := Iff.rfl

/-- The $j$-th fractional negative Laplacian operator $(-\Delta)^{\alpha^j} := \Lambda_2^{\alpha^j}$
with Fourier multiplier $\|\xi\|^{2 \alpha^j_0}$. -/
def fracNegLaplacianOp {d N : ℕ} (α : Fin N → Fin 1 → ℝ) (j : Fin N) :
    FracLaplacianDomain (d := d) α →ₗ[ℂ] LpRd 2 d := anisotropicOp (d := d) 2 α j

/-- Definitional expansion of `fracNegLaplacianOp`. -/
theorem fracNegLaplacianOp_def {d N : ℕ} (α : Fin N → Fin 1 → ℝ) (j : Fin N) :
    fracNegLaplacianOp (d := d) α j = anisotropicOp (d := d) 2 α j := rfl

/-- Target fractional negative Laplacian operator $(-\Delta)^{\alpha^0}$ for
$\alpha^0 \in \mathrm{co}\{\alpha^1, \ldots, \alpha^N\}$. -/
def fracNegLaplacianTargetOp {d N : ℕ} {α : Fin N → Fin 1 → ℝ}
    (hα : ∀ j s, 0 ≤ α j s) {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    FracLaplacianDomain (d := d) α →ₗ[ℂ] LpRd 2 d :=
  anisotropicTargetOp (d := d) zero_lt_two hα hα₀

/-- Definitional expansion of `fracNegLaplacianTargetOp`. -/
theorem fracNegLaplacianTargetOp_def {d N : ℕ} {α : Fin N → Fin 1 → ℝ}
    (hα : ∀ j s, 0 ≤ α j s) {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    fracNegLaplacianTargetOp (d := d) hα hα₀ =
      anisotropicTargetOp (d := d) zero_lt_two hα hα₀ := rfl

/-- Constrained class $W_F^{\mathcal{A}}(\mathbb{R}^d)$ for fractional negative Laplacians. -/
def FracLaplacianClass {d N : ℕ} (α : Fin N → Fin 1 → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    Set (FracLaplacianDomain (d := d) α) := AnisotropicClass (d := d) 2 α m δ

/-- Definitional expansion of `FracLaplacianClass`. -/
theorem fracLaplacianClass_def {d N : ℕ} (α : Fin N → Fin 1 → ℝ) (m : ℕ) (δ : Fin N → ℝ) :
    FracLaplacianClass (d := d) α m δ = AnisotropicClass (d := d) 2 α m δ := rfl

/-- Membership characterization for `FracLaplacianClass`. -/
@[simp, grind =]
theorem mem_fracLaplacianClass_iff {d N : ℕ} {α : Fin N → Fin 1 → ℝ} {m : ℕ} {δ : Fin N → ℝ}
    {x : FracLaplacianDomain (d := d) α} :
    x ∈ FracLaplacianClass (d := d) α m δ ↔
      ∀ j : Fin N, m ≤ j.1 → ‖fracNegLaplacianOp (d := d) α j x‖ ≤ δ j := Iff.rfl

/-! ### Schwartz-Space Domain Membership and Classical Operator Identifications -/

private def scaleInvTwoPiCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun ξ := (2 * Real.pi)⁻¹ • ξ
  map_add' x y := smul_add _ x y
  map_smul' c x := by rw [RingHom.id_apply, smul_comm]
  invFun η := (2 * Real.pi) • η
  left_inv ξ := smul_inv_smul₀ Real.two_pi_pos.ne' ξ
  right_inv η := inv_smul_smul₀ Real.two_pi_pos.ne' η
  continuous_toFun := continuous_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)
  continuous_invFun := continuous_id.const_smul (2 * Real.pi : ℝ)

private def schwartzAngularFourier (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleInvTwoPiCLE d) ∘L
    FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)

private theorem schwartzAngularFourier_apply (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    schwartzAngularFourier d f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  simp only [schwartzAngularFourier, ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  rfl

private def schwartzAngularFourierInv (d : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleInvTwoPiCLE d).symm

private theorem schwartzAngularFourier_schwartzAngularFourierInv (d : ℕ)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzAngularFourier d (schwartzAngularFourierInv d h) = h := by
  ext ξ; rw [schwartzAngularFourier_apply]
  simp only [schwartzAngularFourierInv, ContinuousLinearMap.comp_apply,
    FourierTransform.fourierInvCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  congr 1; exact smul_inv_smul₀ Real.two_pi_pos.ne' ξ

private theorem toLp_schwartzAngularFourier (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (schwartzAngularFourier d f).toLp 2 volume = angularFourier d (f.toLp 2 volume) := by
  apply Lp.ext
  have hqmp := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (inv_ne_zero Real.two_pi_pos.ne')
  have hf_eq : Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (f.toLp 2 volume) =
      (𝓕 f).toLp 2 volume := SchwartzMap.toLp_fourier_eq f
  have hcomp : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ((𝓕 f).toLp 2 volume : LpRd 2 d)
        ((2 * Real.pi)⁻¹ • ξ)) =ᵐ[volume] fun ξ ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ) :=
    hqmp.ae_eq_comp ((𝓕 f).coeFn_toLp 2 volume)
  filter_upwards [(schwartzAngularFourier d f).coeFn_toLp 2 volume,
    coeFn_angularFourier d (f.toLp 2 volume), hcomp] with ξ h1 h2 h3
  rw [h1, schwartzAngularFourier_apply, h2, hf_eq]; exact h3.symm

private theorem toLp_schwartzAngularFourierInv (d : ℕ) (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (schwartzAngularFourierInv d h).toLp 2 volume = angularFourierInv d (h.toLp 2 volume) := by
  apply (angularFourier d).injective
  rw [angularFourier_angularFourierInv, ← toLp_schwartzAngularFourier,
    schwartzAngularFourier_schwartzAngularFourierInv]

private theorem toLp_fourierMultiplierCLM_eq_angularFourierInv {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : g.HasTemperateGrowth)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (SchwartzMap.fourierMultiplierCLM ℂ g f).toLp 2 volume =
      angularFourierInv d
        ((SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ g ((2 * Real.pi)⁻¹ • ξ))
          (schwartzAngularFourier d f)).toLp 2 volume) := by
  have hscale : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • ξ).HasTemperateGrowth := by
    fun_prop
  have hg_ang : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g ((2 * Real.pi)⁻¹ • ξ)).HasTemperateGrowth :=
    hg.comp hscale
  let h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ g ((2 * Real.pi)⁻¹ • ξ)) (schwartzAngularFourier d f)
  have hcomp : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleInvTwoPiCLE d).symm h =
      SchwartzMap.smulLeftCLM ℂ g (𝓕 f) := by
    ext η; rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
    change h ((2 * Real.pi) • η) = (SchwartzMap.smulLeftCLM ℂ g (𝓕 f)) η
    rw [SchwartzMap.smulLeftCLM_apply_apply hg_ang, SchwartzMap.smulLeftCLM_apply_apply hg,
      schwartzAngularFourier_apply, inv_smul_smul₀ Real.two_pi_pos.ne']
  have hinv : schwartzAngularFourierInv d h = SchwartzMap.fourierMultiplierCLM ℂ g f := by
    simp only [schwartzAngularFourierInv, ContinuousLinearMap.comp_apply, hcomp,
      SchwartzMap.fourierMultiplierCLM_apply]; rfl
  rw [← hinv, toLp_schwartzAngularFourierInv]

private theorem memLp_one_add_norm_pow_mul_schwartz {d : ℕ} (K : ℕ)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖) ^ K * ‖h ξ‖) 2 volume := by
  obtain ⟨p, hp⟩ := (inferInstance :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).HasTemperateGrowth).exists_eLpNorm_lt_top 2
  have hg₀ : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖) ^ (-(p : ℝ))) 2 volume :=
    memLp_iff.2 hp
  let B : ℝ := 2 ^ (K + p) *
    (Finset.Iic (K + p, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) h
  have hdom : MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦ B * (1 + ‖ξ‖) ^ (-(p : ℝ))) 2 volume :=
    hg₀.const_mul B
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖ξ‖) ^ K * ‖h ξ‖) volume := by fun_prop
  refine hdom.of_le_mul (c := 1) hmeas (Eventually.of_forall fun ξ ↦ ?_)
  have hpos : 0 < 1 + ‖ξ‖ := lt_add_of_pos_of_le zero_lt_one (norm_nonneg ξ)
  have hpos_p : 0 < (1 + ‖ξ‖) ^ p := pow_pos hpos p
  have hsem := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (K + p, 0))
    le_rfl le_rfl h ξ
  rw [norm_iteratedFDeriv_zero] at hsem
  have hB_nonneg : 0 ≤ B := le_trans (mul_nonneg (pow_nonneg hpos.le _) (norm_nonneg _)) hsem
  rw [one_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hpos.le _) (norm_nonneg _)),
    Real.norm_of_nonneg (mul_nonneg hB_nonneg (Real.rpow_nonneg hpos.le _)),
    Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_p]
  calc
    (1 + ‖ξ‖) ^ K * ‖h ξ‖ * (1 + ‖ξ‖) ^ p = (1 + ‖ξ‖) ^ (K + p) * ‖h ξ‖ := by rw [pow_add]; ring
    _ ≤ B := hsem

private theorem exists_poly_bound_weightAbsProd {k d : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ}
    (hpoly : ∀ s, ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ ξ, ‖φ s ξ‖ ≤ C * (1 + ‖ξ‖) ^ M)
    {β : Fin k → ℝ} (hβ : ∀ s, 0 ≤ β s) :
    ∃ C : ℝ, ∃ K : ℕ, 0 ≤ C ∧
      ∀ ξ : EuclideanSpace ℝ (Fin d), weightAbsProd φ β ξ ≤ C * (1 + ‖ξ‖) ^ K := by
  choose C M hC hbound using hpoly
  let m : Fin k → ℕ := fun s ↦ Nat.ceil (β s)
  refine ⟨∏ s : Fin k, C s ^ β s, ∑ s : Fin k, M s * m s,
    Finset.prod_nonneg fun s _ ↦ Real.rpow_nonneg (hC s) _, fun ξ ↦ ?_⟩
  have hone : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)
  rw [weightAbsProd_def, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  gcongr with s
  calc
    ‖φ s ξ‖ ^ β s
        ≤ (C s * (1 + ‖ξ‖) ^ M s) ^ β s := Real.rpow_le_rpow (norm_nonneg _) (hbound s ξ) (hβ s)
    _ = C s ^ β s * ((1 + ‖ξ‖) ^ M s) ^ β s := Real.mul_rpow (hC s) (pow_nonneg (by positivity) _)
    _ ≤ C s ^ β s * ((1 + ‖ξ‖) ^ M s) ^ (m s : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hone) (Nat.le_ceil (β s)))
            (Real.rpow_nonneg (hC s) _)
    _ = C s ^ β s * (1 + ‖ξ‖) ^ (M s * m s) := by rw [Real.rpow_natCast, ← pow_mul]

/-- Every Schwartz function belongs to `FourierDomain φ α` whenever the symbols $\varphi_s$ are
continuous and polynomially bounded and the exponents $\alpha^j_s$ are nonnegative. -/
theorem schwartz_toLp_mem_fourierDomain {k d N : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ : ∀ s, Continuous (φ s))
    (hpoly : ∀ s, ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ ξ, ‖φ s ξ‖ ≤ C * (1 + ‖ξ‖) ^ M)
    {α : Fin N → Fin k → ℝ} (hα : ∀ j s, 0 ≤ α j s) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    f.toLp 2 volume ∈ FourierDomain φ α := by
  rw [mem_fourierDomain_iff]; intro j
  let h := schwartzAngularFourier d f
  obtain ⟨C, K, hC, hbound⟩ := exists_poly_bound_weightAbsProd hpoly (hα j)
  have hdom : MemLp (fun ξ ↦ C * ((1 + ‖ξ‖) ^ K * ‖h ξ‖)) 2 volume :=
    (memLp_one_add_norm_pow_mul_schwartz K h).const_mul C
  have hmeas : AEStronglyMeasurable (fun ξ ↦ weightProd φ (α j) ξ * h ξ) volume :=
    (aestronglyMeasurable_weightProd hφ (α j)).mul h.continuous.aestronglyMeasurable
  have hmem_h : MemLp (fun ξ ↦ weightProd φ (α j) ξ * h ξ) 2 volume := by
    refine hdom.of_le_mul (c := 1) hmeas (Eventually.of_forall fun ξ ↦ ?_)
    have hpos : 0 ≤ (1 + ‖ξ‖) ^ K * ‖h ξ‖ :=
      mul_nonneg (pow_nonneg (by positivity) _) (norm_nonneg _)
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg hC hpos), norm_mul, norm_weightProd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg _)
  refine hmem_h.ae_eq ?_; rw [← toLp_schwartzAngularFourier]
  filter_upwards [h.coeFn_toLp 2 volume] with ξ hξ; rw [hξ]

/-- Every Schwartz function $f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ belongs to
`WeylDerivDomain α` for any nonnegative multi-indices $\alpha^j \in \mathbb{R}_+^d$. -/
theorem schwartz_toLp_mem_weylDerivDomain {d N : ℕ} {α : Fin N → Fin d → ℝ}
    (hα : ∀ j s, 0 ≤ α j s) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    f.toLp 2 volume ∈ WeylDerivDomain α := by
  refine schwartz_toLp_mem_fourierDomain (continuous_weylSymbol d) (fun s ↦ ⟨1, 1, zero_le_one, ?_⟩)
    hα f
  intro ξ; rw [norm_weylSymbol, one_mul, pow_one]
  exact (Real.norm_eq_abs (ξ s)).symm ▸ (PiLp.norm_apply_le ξ s).trans
    (le_add_of_nonneg_left zero_le_one)

/-- Every Schwartz function $f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ belongs to
`AnisotropicDomain θ α` whenever $\theta > 0$ and $\alpha^j \ge 0$. -/
theorem schwartz_toLp_mem_anisotropicDomain {d N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    f.toLp 2 volume ∈ AnisotropicDomain θ α := by
  refine schwartz_toLp_mem_fourierDomain (continuous_anisotropicSymbol d hθ)
    (fun _ ↦ ⟨(d : ℝ) ^ (2 / θ), 2, Real.rpow_nonneg (Nat.cast_nonneg d) _, ?_⟩) hα f
  intro ξ; rw [norm_anisotropicSymbol]
  have hsum : ∑ r : Fin d, |ξ r| ^ θ ≤ (d : ℝ) * ‖ξ‖ ^ θ := by
    calc
      ∑ r : Fin d, |ξ r| ^ θ ≤ ∑ _r : Fin d, ‖ξ‖ ^ θ := by
        refine Finset.sum_le_sum fun r _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hθ.le
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ r
      _ = (d : ℝ) * ‖ξ‖ ^ θ := by simp
  calc
    (∑ r : Fin d, |ξ r| ^ θ) ^ (2 / θ)
        ≤ ((d : ℝ) * ‖ξ‖ ^ θ) ^ (2 / θ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            hsum (div_nonneg zero_le_two hθ.le)
    _ = (d : ℝ) ^ (2 / θ) * (‖ξ‖ ^ θ) ^ (2 / θ) :=
          Real.mul_rpow (Nat.cast_nonneg d) (Real.rpow_nonneg (norm_nonneg _) _)
    _ = (d : ℝ) ^ (2 / θ) * ‖ξ‖ ^ 2 := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hθ.ne', Real.rpow_two]
    _ ≤ (d : ℝ) ^ (2 / θ) * (1 + ‖ξ‖) ^ 2 := by gcongr; exact le_add_of_nonneg_left zero_le_one

/-- Every Schwartz function $f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$ belongs to
`FracLaplacianDomain α` for any nonnegative exponents $\alpha^j \ge 0$. -/
theorem schwartz_toLp_mem_fracLaplacianDomain {d N : ℕ} {α : Fin N → Fin 1 → ℝ}
    (hα : ∀ j s, 0 ≤ α j s) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    f.toLp 2 volume ∈ FracLaplacianDomain α :=
  schwartz_toLp_mem_anisotropicDomain zero_lt_two hα f

/-- On Schwartz functions $f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$, the operator
`fracNegLaplacianOp α j` at exponent $\alpha^j = 1$ coincides with the classical negative
Laplacian $-\Delta f$ in $L_2(\mathbb{R}^d)$. -/
theorem fracNegLaplacianOp_schwartz_eq_neg_laplacian {d N : ℕ} {α : Fin N → Fin 1 → ℝ}
    {j : Fin N} (hj : α j = fun _ ↦ 1) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : f.toLp 2 volume ∈ FracLaplacianDomain α) :
    fracNegLaplacianOp α j ⟨f.toLp 2 volume, hf⟩ = -(Δ f).toLp 2 volume := by
  have hsq_real : (fun η : EuclideanSpace ℝ (Fin d) ↦ ‖η‖ ^ 2).HasTemperateGrowth := by fun_prop
  have hsq_cplx : (fun η : EuclideanSpace ℝ (Fin d) ↦ ((‖η‖ ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by
    fun_prop
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun η ↦ (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)
  have hg_cplx : g.HasTemperateGrowth := by fun_prop
  have hlap : -Δ f = SchwartzMap.fourierMultiplierCLM ℂ g f := by
    rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, neg_smul, neg_neg,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ hsq_real, ← Complex.coe_smul]
    exact (DFunLike.congr_fun
      (SchwartzMap.fourierMultiplierCLM_smul (F := ℂ) hsq_cplx (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
      f).symm
  have hneg_toLp : -(Δ f).toLp 2 volume = (-Δ f).toLp 2 volume :=
    ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_neg (Δ f)).symm
  rw [hneg_toLp, hlap, toLp_fourierMultiplierCLM_eq_angularFourierInv hg_cplx f]
  change angularFourierInv d
      ((hf j).toLp (fun ξ ↦
        weightProd (anisotropicSymbol d 2) (α j) ξ * angularFourier d (f.toLp 2 volume) ξ)) = _
  congr 1; apply Lp.ext
  have hscale : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • ξ).HasTemperateGrowth := by
    fun_prop
  have hg_ang : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g ((2 * Real.pi)⁻¹ • ξ)).HasTemperateGrowth :=
    hg_cplx.comp hscale
  let h := schwartzAngularFourier d f
  have hF_ae :
      (angularFourier d (f.toLp 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] h := by
    rw [← toLp_schwartzAngularFourier]; exact h.coeFn_toLp 2 volume
  filter_upwards [MemLp.coeFn_toLp (hf j), hF_ae,
    (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ g ((2 * Real.pi)⁻¹ • ξ)) h).coeFn_toLp 2 volume]
    with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hg_ang, smul_eq_mul]; congr 1
  rw [hj, weightProd_def, Fin.prod_univ_one, Complex.ofReal_one, Complex.cpow_one,
    anisotropicSymbol_two_apply]
  dsimp only [g]; rw [← Complex.ofReal_mul]; congr 1
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have h2pi : (2 : ℝ) * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp [h2pi]

/-- On Schwartz functions $f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$, the Weyl derivative
operator `weylDerivOp α j` at unit coordinate vector $\alpha^j = e_s$ coincides with the classical
first-order partial derivative $\partial_{e_s} f$ in $L_2(\mathbb{R}^d)$. -/
theorem weylDerivOp_schwartz_eq_lineDeriv {d N : ℕ} {α : Fin N → Fin d → ℝ}
    {j : Fin N} {s : Fin d} (hj : α j = Pi.single s 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf : f.toLp 2 volume ∈ WeylDerivDomain α) :
    weylDerivOp α j ⟨f.toLp 2 volume, hf⟩ =
      (∂_{EuclideanSpace.single s (1 : ℝ)} f).toLp 2 volume := by
  let e_s : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single s (1 : ℝ)
  have hg_inner : (fun η : EuclideanSpace ℝ (Fin d) ↦ inner ℝ η e_s).HasTemperateGrowth := by
    fun_prop
  have hg_inner_c :
      (fun η : EuclideanSpace ℝ (Fin d) ↦ (inner ℝ η e_s : ℂ)).HasTemperateGrowth := by fun_prop
  let g : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun η ↦ (2 * Real.pi * Complex.I) * (inner ℝ η e_s : ℂ)
  have hg_cplx : g.HasTemperateGrowth := by fun_prop
  have hderiv : ∂_{e_s} f = SchwartzMap.fourierMultiplierCLM ℂ g f := by
    rw [SchwartzMap.lineDeriv_eq_fourierMultiplierCLM,
      ← SchwartzMap.fourierMultiplierCLM_ofReal ℂ hg_inner]
    exact (DFunLike.congr_fun
      (SchwartzMap.fourierMultiplierCLM_smul (F := ℂ) hg_inner_c (2 * Real.pi * Complex.I)) f).symm
  rw [hderiv, toLp_fourierMultiplierCLM_eq_angularFourierInv hg_cplx f]
  change angularFourierInv d
      ((hf j).toLp (fun ξ ↦
        weightProd (weylSymbol d) (α j) ξ * angularFourier d (f.toLp 2 volume) ξ)) = _
  congr 1; apply Lp.ext
  have hscale : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ • ξ).HasTemperateGrowth := by
    fun_prop
  have hg_ang : (fun ξ : EuclideanSpace ℝ (Fin d) ↦ g ((2 * Real.pi)⁻¹ • ξ)).HasTemperateGrowth :=
    hg_cplx.comp hscale
  let h := schwartzAngularFourier d f
  have hF_ae :
      (angularFourier d (f.toLp 2 volume) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] h := by
    rw [← toLp_schwartzAngularFourier]; exact h.coeFn_toLp 2 volume
  filter_upwards [MemLp.coeFn_toLp (hf j), hF_ae,
    (SchwartzMap.smulLeftCLM ℂ (fun ξ ↦ g ((2 * Real.pi)⁻¹ • ξ)) h).coeFn_toLp 2 volume]
    with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.smulLeftCLM_apply_apply hg_ang, smul_eq_mul]; congr 1
  have hprod : weightProd (weylSymbol d) (α j) ξ = Complex.I * (ξ s : ℂ) := by
    rw [hj, weightProd_def, Finset.prod_eq_single s]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · exact fun hs ↦ absurd (Finset.mem_univ s) hs
  have hinner : inner ℝ ((2 * Real.pi)⁻¹ • ξ) e_s = (2 * Real.pi)⁻¹ * ξ s := by
    simp [e_s, PiLp.inner_apply, EuclideanSpace.single]
  dsimp only [g]
  rw [hprod, hinner, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [h2pi]

end DifferentialOperators

end Papers.arxiv_2504_09139
