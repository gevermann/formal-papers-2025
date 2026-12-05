module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra Akbulut, Ilmar Gahramanov, Anıl
   Kahraman, Mustafa Mullahasanoglu, Yaren Yıldırım, "Bailey chain approach to 2d
   $\mathcal{N}=(0,2)$ dualities", arXiv:2510.19713 (v1), https://arxiv.org/abs/2510.19713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import TauCeti.Analysis.Contour.Cycle.Basic

/-!
# Definitions for Bailey Chains in 2d $\mathcal{N}=(0,2)$ Dualities

This module sets up the foundational definitions for formalizing `arXiv:2510.19713v1`
(*Bailey chain approach to 2d $\mathcal{N}=(0,2)$ dualities* by Akbulut, Gahramanov, Kahraman,
Mullahasanoglu, and Yıldırım) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2510_19713.pfaffian_fin4`, `pfaffian_fin4_of_antisymm`: explicit $4 \times 4$
  Pfaffian formula $\mathrm{Pf}(\Phi) = \Phi_{12}\Phi_{34} + \Phi_{13}\Phi_{42} +
  \Phi_{14}\Phi_{23}$ on `Matrix.IsAlternating.pfaffian` (Footnote 1).
* `Papers.arxiv_2510_19713.thetaPm`, `thetaShiftPm`, `thetaBipm`: shorthand theta products
  $\theta_q(z^{\pm 1})$, $\theta_q(a z^{\pm 1})$, and $\theta_q(a z^{\pm 1} w^{\pm 1})$.
* `Papers.arxiv_2510_19713.eulerSqHalf`, `normContourInt`, `seedIntegrand`: normalized contour
  integral $\oint \dots \frac{dz}{2\pi i z}$, $SU(2)$ prefactor $(q;q)_\infty^2 / 2$, and seed
  integrand for `\eqref{decorationequation}`.
* `Papers.arxiv_2510_19713.IsPositivePoleCycleOn`, `IsPositivePoleCycle`: separating-contour
  predicates enclosing only the positive poles `a i`.
* `Papers.arxiv_2510_19713.mOp`, `mSeed`, `cauchyDirac`, `IsBaileyPair`, `OpCommutes`: the
  $SU(2)$ Bailey integral operator $M(t)_{z;x}$, seed function $M(t;z;u)$, Cauchy-kernel Dirac
  representative, and abstract Bailey-pair / intertwining predicates.

## Source correspondence

* `main.tex` (`arXiv:2510.19713v1`):
  - Footnote 1 (line 97): `pfaffian_fin4`, `pfaffian_fin4_of_antisymm`.
  - Lines 101–111: `eulerSqHalf`, `normContourInt`, `thetaPm`,
    `thetaShiftPm`, `thetaBipm`, `seedIntegrand`, `IsPositivePoleCycleOn`, `IsPositivePoleCycle`.
  - Lines 160–189: `IsBaileyPair`, `OpCommutes`.
  - Lines 195–199: `mOp`.
  - Lines 234–243, 291–294: `cauchyDirac`, `mSeed`.

## Formalization Notes

None in this definitions module; errata statements and counterexamples are proved downstream.
-/

public section

namespace Papers.arxiv_2510_19713

/-! ### 4 × 4 Pfaffian (Footnote 1, line 97) -/

section Pfaffian

open scoped Matrix

/-- Explicit $4 \times 4$ Pfaffian formula
$\mathrm{Pf}(\Phi) = \Phi_{01}\Phi_{23} + \Phi_{02}\Phi_{31} + \Phi_{03}\Phi_{12}$
for an alternating matrix `Φ` on `Fin 4` (Footnote 1, `main.tex:97`). -/
theorem pfaffian_fin4 {R : Type*} [CommRing R]
    {Φ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R} (hΦ : Φ.IsAlternating) :
    hΦ.pfaffian = Φ 0 1 * Φ 2 3 + Φ 0 2 * Φ 3 1 + Φ 0 3 * Φ 1 2 := by
  rw [hΦ.pfaffian_two, hΦ.apply_symm 1 3]
  ring

/-- Characterization of alternating `4 × 4` matrices from skew-symmetry `Φᵀ = -Φ` when doubling
has trivial kernel (`∀ x : R, x + x = 0 → x = 0`). -/
theorem isAlternating_of_antisymm {R : Type*} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0) {Φ : Matrix (Fin 4) (Fin 4) R} (hΦ : Φᵀ = -Φ) :
    Φ.IsAlternating :=
  (Matrix.isAlternating_iff_transpose_eq_neg h2 Φ).mpr hΦ

/-- Explicit $4 \times 4$ Pfaffian formula for any skew-symmetric matrix `Φᵀ = -Φ` over a ring
in which doubling has trivial kernel (e.g. `ℂ`). -/
theorem pfaffian_fin4_of_antisymm {R : Type*} [CommRing R]
    (h2 : ∀ x : R, x + x = 0 → x = 0) {Φ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R}
    (hΦ : Φᵀ = -Φ) :
    (isAlternating_of_antisymm h2 hΦ).pfaffian =
      Φ 0 1 * Φ 2 3 + Φ 0 2 * Φ 3 1 + Φ 0 3 * Φ 1 2 :=
  pfaffian_fin4 (isAlternating_of_antisymm h2 hΦ)

end Pfaffian

/-! ### Multiplicative theta-product shorthands (line 111) -/

section ThetaShorthands

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Symmetric pair $\theta_q(z^{\pm 1}) := \theta_q(z)\,\theta_q(z^{-1})$ (`main.tex:111`). -/
noncomputable def thetaPm (q z : 𝕜) : 𝕜 :=
  TauCeti.qTheta q z * TauCeti.qTheta q z⁻¹

/-- Defining formula for `thetaPm`. -/
theorem thetaPm_def (q z : 𝕜) :
    thetaPm q z = TauCeti.qTheta q z * TauCeti.qTheta q z⁻¹ := by
  rfl

/-- Symmetry $\theta_q((z^{-1})^{\pm 1}) = \theta_q(z^{\pm 1})$. -/
@[simp]
theorem thetaPm_inv (q z : 𝕜) : thetaPm q z⁻¹ = thetaPm q z := by
  rw [thetaPm_def, thetaPm_def, inv_inv, mul_comm]

/-- Vanishing at $z = 1$: $\theta_q(1^{\pm 1}) = 0$. -/
@[simp]
theorem thetaPm_one (q : 𝕜) : thetaPm q 1 = 0 := by
  simp [thetaPm_def]

/-- Shifted symmetric pair $\theta_q(a z^{\pm 1}) := \theta_q(a z)\,\theta_q(a z^{-1})$
(`main.tex:102, 111`). Note that `(a * z)⁻¹` is distinct from `a * z⁻¹`. -/
noncomputable def thetaShiftPm (q a z : 𝕜) : 𝕜 :=
  TauCeti.qTheta q (a * z) * TauCeti.qTheta q (a * z⁻¹)

/-- Defining formula for `thetaShiftPm`. -/
theorem thetaShiftPm_def (q a z : 𝕜) :
    thetaShiftPm q a z = TauCeti.qTheta q (a * z) * TauCeti.qTheta q (a * z⁻¹) := by
  rfl

/-- Inversion symmetry $\theta_q(a (z^{-1})^{\pm 1}) = \theta_q(a z^{\pm 1})$. -/
@[simp]
theorem thetaShiftPm_inv_right (q a z : 𝕜) :
    thetaShiftPm q a z⁻¹ = thetaShiftPm q a z := by
  rw [thetaShiftPm_def, thetaShiftPm_def, inv_inv, mul_comm]

/-- At $a = 1$, `thetaShiftPm q 1 z = thetaPm q z`. -/
theorem thetaShiftPm_one_left (q z : 𝕜) : thetaShiftPm q 1 z = thetaPm q z := by
  simp [thetaShiftPm_def, thetaPm_def]

/-- Four-term product $\theta_q(a z^{\pm 1} w^{\pm 1})$ (`main.tex:134, 198`):
$\theta_q(a z w)\theta_q(a z w^{-1})\theta_q(a z^{-1} w)\theta_q(a z^{-1} w^{-1})$. -/
noncomputable def thetaBipm (q a z w : 𝕜) : 𝕜 :=
  thetaShiftPm q (a * z) w * thetaShiftPm q (a * z⁻¹) w

/-- Defining formula for `thetaBipm`. -/
theorem thetaBipm_def (q a z w : 𝕜) :
    thetaBipm q a z w = thetaShiftPm q (a * z) w * thetaShiftPm q (a * z⁻¹) w := by
  rfl

/-- Explicit four-factor expansion of `thetaBipm`. -/
theorem thetaBipm_eq_prod (q a z w : 𝕜) :
    thetaBipm q a z w =
      TauCeti.qTheta q (a * z * w) * TauCeti.qTheta q (a * z * w⁻¹) *
        TauCeti.qTheta q (a * z⁻¹ * w) * TauCeti.qTheta q (a * z⁻¹ * w⁻¹) := by
  rw [thetaBipm_def, thetaShiftPm_def, thetaShiftPm_def]
  ring

/-- Symmetry swapping the second and third arguments:
$\theta_q(a z^{\pm 1} w^{\pm 1}) = \theta_q(a w^{\pm 1} z^{\pm 1})$. -/
theorem thetaBipm_comm (q a z w : 𝕜) : thetaBipm q a z w = thetaBipm q a w z := by
  rw [thetaBipm_eq_prod, thetaBipm_eq_prod]
  ring_nf

/-- Alternative `thetaShiftPm` factorization along the second variable `w`:
$\theta_q(a z^{\pm 1} w^{\pm 1}) = \theta_q(a w z^{\pm 1})\theta_q(a w^{-1} z^{\pm 1})$. -/
theorem thetaBipm_eq_shift_right (q a z w : 𝕜) :
    thetaBipm q a z w = thetaShiftPm q (a * w) z * thetaShiftPm q (a * w⁻¹) z := by
  rw [thetaBipm_comm, thetaBipm_def]

/-- Inversion symmetry in `z`: $\theta_q(a (z^{-1})^{\pm 1} w^{\pm 1}) =
\theta_q(a z^{\pm 1} w^{\pm 1})$. -/
@[simp]
theorem thetaBipm_inv_mid (q a z w : 𝕜) : thetaBipm q a z⁻¹ w = thetaBipm q a z w := by
  rw [thetaBipm_def, thetaBipm_def, inv_inv, mul_comm]

/-- Inversion symmetry in `w`: $\theta_q(a z^{\pm 1} (w^{-1})^{\pm 1}) =
\theta_q(a z^{\pm 1} w^{\pm 1})$. -/
@[simp]
theorem thetaBipm_inv_right (q a z w : 𝕜) : thetaBipm q a z w⁻¹ = thetaBipm q a z w := by
  rw [thetaBipm_def, thetaBipm_def, thetaShiftPm_inv_right, thetaShiftPm_inv_right]

end ThetaShorthands

/-! ### Normalized contour integrals, $SU(2)$ integrand, and separating contours -/

section ContourIntegrals

/-- Normalized $SU(2)$ Weyl prefactor $(q; q)_\infty^2 / 2$ (`main.tex:102`). -/
noncomputable def eulerSqHalf (q : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q ^ 2 / 2

/-- Defining formula for `eulerSqHalf`. -/
theorem eulerSqHalf_def (q : ℂ) :
    eulerSqHalf q = TauCeti.qPochhammerInf q q ^ 2 / 2 := by
  rfl

/-- Normalized logarithmic contour integral $\oint_C f(z) \frac{dz}{2\pi i z}$ over a contour
cycle `C` (`main.tex:102, 197`). -/
noncomputable def normContourInt (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    TauCeti.Contour.Cycle.integral (fun z ↦ f z / z) C

/-- Defining formula for `normContourInt`. -/
theorem normContourInt_def (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle) :
    normContourInt f C =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        TauCeti.Contour.Cycle.integral (fun z ↦ f z / z) C := by
  rfl

/-- Normalized contour integral over the zero cycle vanishes. -/
@[simp]
theorem normContourInt_zero_cycle (f : ℂ → ℂ) : normContourInt f 0 = 0 := by
  simp [normContourInt_def]

/-- Additivity of `normContourInt` in the contour cycle. -/
theorem normContourInt_add_cycle (f : ℂ → ℂ) (C D : TauCeti.Contour.Cycle) :
    normContourInt f (C + D) = normContourInt f C + normContourInt f D := by
  simp only [normContourInt_def, map_add, mul_add]

/-- Subtractivity of `normContourInt` in the contour cycle. -/
theorem normContourInt_sub_cycle (f : ℂ → ℂ) (C D : TauCeti.Contour.Cycle) :
    normContourInt f (C - D) = normContourInt f C - normContourInt f D := by
  simp only [normContourInt_def, map_sub, mul_sub]

/-- Negation of the contour cycle negates `normContourInt`. -/
@[simp]
theorem normContourInt_neg_cycle (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle) :
    normContourInt f (-C) = -normContourInt f C := by
  simp [normContourInt_def]

/-- Pulling a constant scalar out on the left of `normContourInt`. -/
theorem normContourInt_const_mul (c : ℂ) (f : ℂ → ℂ) (C : TauCeti.Contour.Cycle) :
    normContourInt (fun z ↦ c * f z) C = c * normContourInt f C := by
  have h : (fun z ↦ c * f z / z) = fun z ↦ c • (f z / z) := by
    funext z
    simp [smul_eq_mul, mul_div_assoc]
  rw [normContourInt_def, normContourInt_def, h, TauCeti.Contour.Cycle.integral_smul, smul_eq_mul]
  ring

/-- Pulling a constant scalar out on the right of `normContourInt`. -/
theorem normContourInt_mul_const (f : ℂ → ℂ) (c : ℂ) (C : TauCeti.Contour.Cycle) :
    normContourInt (fun z ↦ f z * c) C = normContourInt f C * c := by
  have h : (fun z ↦ f z * c) = fun z ↦ c * f z := funext fun z ↦ mul_comm _ _
  rw [h, normContourInt_const_mul, mul_comm]

/-- Congruence of `normContourInt` for integrands agreeing on `C.trace`. -/
theorem normContourInt_congr {f g : ℂ → ℂ} {C : TauCeti.Contour.Cycle}
    (h : Set.EqOn f g C.trace) :
    normContourInt f C = normContourInt g C := by
  refine congrArg _ (TauCeti.Contour.Cycle.integral_congr fun z hz ↦ ?_)
  rw [h hz]

/-- Sum linearity of `normContourInt` over a finite cycle sum. -/
theorem normContourInt_sum_cycle {ι : Type*} (s : Finset ι) (f : ℂ → ℂ)
    (C : ι → TauCeti.Contour.Cycle) :
    normContourInt f (∑ i ∈ s, C i) = ∑ i ∈ s, normContourInt f (C i) := by
  simp only [normContourInt_def, map_sum, Finset.mul_sum]

/-- Integrand $\frac{\theta_q(z^{\pm 2})}{\prod_{i=0}^3 \theta_q(a_i z^{\pm 1})}$ of Eq. (1)
(`\eqref{decorationequation}`, `main.tex:102`). -/
noncomputable def seedIntegrand (q : ℂ) (a : Fin 4 → ℂ) (z : ℂ) : ℂ :=
  thetaPm q (z ^ 2) / ∏ i : Fin 4, thetaShiftPm q (a i) z

/-- Defining formula for `seedIntegrand`. -/
theorem seedIntegrand_def (q : ℂ) (a : Fin 4 → ℂ) (z : ℂ) :
    seedIntegrand q a z = thetaPm q (z ^ 2) / ∏ i : Fin 4, thetaShiftPm q (a i) z := by
  rfl

/-- Domain-explicit separating contour predicate: `C` lies and is null-homologous in an open
set `U ⊆ {0}ᶜ`, avoids each `a i` on its trace, winds once around each `a i`, and has no zeros
of $\prod_i \theta_q(a_i z^{\pm 1})$ in `U` outside `Set.range a`. -/
def IsPositivePoleCycleOn (q : ℂ) {n : ℕ} (a : Fin n → ℂ)
    (C : TauCeti.Contour.Cycle) (U : Set ℂ) : Prop :=
  IsOpen U ∧ (0 : ℂ) ∉ U ∧
    TauCeti.Contour.Cycle.IsIn C U ∧
    TauCeti.Contour.Cycle.IsNullHomologous C U ∧
    (∀ i, a i ∈ U ∧ a i ∉ C.trace ∧ C.windingNumber (a i) = 1) ∧
    (∀ z ∈ U, (∏ i, thetaShiftPm q (a i) z) = 0 → z ∈ Set.range a)

/-- Defining characterization of `IsPositivePoleCycleOn`. -/
theorem isPositivePoleCycleOn_def (q : ℂ) {n : ℕ} (a : Fin n → ℂ)
    (C : TauCeti.Contour.Cycle) (U : Set ℂ) :
    IsPositivePoleCycleOn q a C U =
      (IsOpen U ∧ (0 : ℂ) ∉ U ∧
        TauCeti.Contour.Cycle.IsIn C U ∧
        TauCeti.Contour.Cycle.IsNullHomologous C U ∧
        (∀ i, a i ∈ U ∧ a i ∉ C.trace ∧ C.windingNumber (a i) = 1) ∧
        (∀ z ∈ U, (∏ i, thetaShiftPm q (a i) z) = 0 → z ∈ Set.range a)) := by
  rfl

/-- Existential separating-contour predicate: there exists an open domain `U ⊆ {0}ᶜ` on which
`IsPositivePoleCycleOn q a C U` holds. -/
def IsPositivePoleCycle (q : ℂ) {n : ℕ} (a : Fin n → ℂ)
    (C : TauCeti.Contour.Cycle) : Prop :=
  ∃ U : Set ℂ, IsPositivePoleCycleOn q a C U

/-- Defining characterization of `IsPositivePoleCycle`. -/
theorem isPositivePoleCycle_def (q : ℂ) {n : ℕ} (a : Fin n → ℂ)
    (C : TauCeti.Contour.Cycle) :
    IsPositivePoleCycle q a C = ∃ U : Set ℂ, IsPositivePoleCycleOn q a C U := by
  rfl

end ContourIntegrals

/-! ### Bailey integral operator, seed function, and abstract Bailey pairs -/

section BaileyDefinitions

/-- The $SU(2)$ elliptic Bailey integral operator (`main.tex:195–199`):
$M(t)_{z;x} f(x) = \theta_q(t^{-2}) \frac{(q;q)_\infty^2}{2} \oint_C \frac{dx}{2\pi i x}
\frac{\theta_q(x^{\pm 2})}{\theta_q(t^{-1} z^{\pm 1} x^{\pm 1})} f(x)$. -/
noncomputable def mOp (q t : ℂ) (C : TauCeti.Contour.Cycle) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q *
    normContourInt (fun x ↦ thetaPm q (x ^ 2) / thetaBipm q t⁻¹ z x * f x) C

/-- Defining formula for `mOp`. -/
theorem mOp_def (q t : ℂ) (C : TauCeti.Contour.Cycle) (f : ℂ → ℂ) (z : ℂ) :
    mOp q t C f z = TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q *
      normContourInt (fun x ↦
        thetaPm q (x ^ 2) / thetaBipm q t⁻¹ z x * f x) C := by
  rfl

/-- The seed function $M(t; z; u) := M(t)_{z; x}\delta(x - u)$ (`main.tex:242, 291–294`):
$\theta_q(t^{-2}) \frac{(q;q)_\infty^2}{2} \frac{\theta_q(u^{\pm 2})}
{\theta_q(t^{-1} z^{\pm 1} u^{\pm 1})}$. -/
noncomputable def mSeed (q t z u : ℂ) : ℂ :=
  TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q *
    (thetaPm q (u ^ 2) / thetaBipm q t⁻¹ z u)

/-- Defining formula for `mSeed`. -/
theorem mSeed_def (q t z u : ℂ) :
    mSeed q t z u = TauCeti.qTheta q (t⁻¹ ^ 2) * eulerSqHalf q *
      (thetaPm q (u ^ 2) / thetaBipm q t⁻¹ z u) := by
  rfl

/-- Cauchy-kernel representative $\delta_{\mathrm{Cauchy}}(x - u) = x / (x - u)$ realizing the
Dirac seed evaluation against the logarithmic measure $\frac{dx}{2\pi i x}$ (`main.tex:234`). -/
noncomputable def cauchyDirac (u x : ℂ) : ℂ :=
  x / (x - u)

/-- Defining formula for `cauchyDirac`. -/
theorem cauchyDirac_def (u x : ℂ) : cauchyDirac u x = x / (x - u) := by
  rfl

/-- Evaluation of `cauchyDirac` divided by `x` for `x ≠ 0`. -/
theorem cauchyDirac_div {u x : ℂ} (hx : x ≠ 0) : cauchyDirac u x / x = (x - u)⁻¹ := by
  rw [cauchyDirac_def, div_div, mul_comm, ← div_div, div_self hx, one_div]

/-- Abstract Bailey pair condition `\beta(z; t) = M(t)_{z;x} \alpha(x; t)` (`main.tex:160–162`). -/
def IsBaileyPair (M : ℂ → (ℂ → ℂ) → ℂ → ℂ) (α β : ℂ → ℂ → ℂ) (t : ℂ) : Prop :=
  β t = M t (α t)

/-- Defining formula for `IsBaileyPair`. -/
theorem isBaileyPair_def (M : ℂ → (ℂ → ℂ) → ℂ → ℂ) (α β : ℂ → ℂ → ℂ) (t : ℂ) :
    IsBaileyPair M α β t = (β t = M t (α t)) := by
  rfl

/-- Pointwise form of `IsBaileyPair`. -/
theorem IsBaileyPair.apply {M : ℂ → (ℂ → ℂ) → ℂ → ℂ} {α β : ℂ → ℂ → ℂ} {t : ℂ}
    (h : IsBaileyPair M α β t) (z : ℂ) : β t z = M t (α t) z :=
  congrFun h z

/-- Pointwise commuting / star-triangle intertwining hypotheses for variable-redefinition
operators `I : ℂ → (ℂ → ℂ) → (ℂ → ℂ)` (`main.tex:168–172, 187, 254`). -/
def OpCommutes (M I : ℂ → (ℂ → ℂ) → ℂ → ℂ) : Prop :=
  (∀ (s : ℂ), s ≠ 0 → ∀ f, I s (I s⁻¹ f) = f) ∧
    (∀ f, I 1 f = f) ∧
    (∀ (s t : ℂ), s ≠ 0 → t ≠ 0 → ∀ f, I t (I s f) = I (s * t) f) ∧
    (∀ s t f, M s (M t f) = M (s * t) f) ∧
    (∀ s t f, I s (M t f) = M t (I s f))

/-- Defining formula for `OpCommutes`. -/
theorem opCommutes_def (M I : ℂ → (ℂ → ℂ) → ℂ → ℂ) :
    OpCommutes M I =
      ((∀ (s : ℂ), s ≠ 0 → ∀ f, I s (I s⁻¹ f) = f) ∧
        (∀ f, I 1 f = f) ∧
        (∀ (s t : ℂ), s ≠ 0 → t ≠ 0 → ∀ f, I t (I s f) = I (s * t) f) ∧
        (∀ s t f, M s (M t f) = M (s * t) f) ∧
        (∀ s t f, I s (M t f) = M t (I s f))) := by
  rfl

end BaileyDefinitions

end Papers.arxiv_2510_19713

end
