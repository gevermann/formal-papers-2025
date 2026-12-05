module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Messaoud Guesba, Ismail Lakehal, Sid Ahmed
   Ould Ahmed Mahmoud, "Structural properties of 2-C-normal operators", arXiv:2510.06883,
   https://arxiv.org/abs/2510.06883. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_06883/README.md.
-/

public import PaperLib.Analysis.IntegralOperator.Multiplier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2510_06883.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Star
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Measure-Space Multiplication Operators and $2$-$C$-Normality

This module formalizes the $L^2$-multiplication operator propositions, unitary transport remarks,
and concrete $L^2([0, 2\pi], \mathbb{C})$ example from Section 2 of `arXiv:2510.06883`
(*Structural properties of $2$-$C$-normal operators*):

1. **General $L^2$ multipliers (Proposition 2.24, Remark 2.25)**:
   - Under pointwise complex conjugation `lpStarConj μ`, every bounded multiplication operator
     `Lp.mulOp φ` on `Lp ℂ 2 μ` is $C$-normal and $2$-$C$-normal (`isCNormal_lpStarConj_mulOp`,
     `isTwoCNormalWith_lpStarConj_mulOp`).
   - Under any involutive measure-preserving reflection conjugation `lpReflConj μ σ hσ hmp` (and
     in particular negation reflection `lpNegReflConj μ` on negation-invariant measures), every
     `Lp.mulOp φ` is $2$-$C$-normal (`isTwoCNormalWith_lpReflConj_mulOp`,
     `isTwoCNormalWith_lpNegReflConj_mulOp`).
   - Unitary equivalence transport from `Lp.mulOp φ` with `conjConjugation U C = lpStarConj μ`
     yields $C$-normality and $2$-$C$-normality (`isCNormal_of_unitaryConj_eq_mulOp`).
2. **Concrete interval example (Example 2.5)**:
   - On $L^2([0, 2\pi], \mathbb{C})$ with reflection conjugation $(Ch)(\theta) =
     \overline{h(2\pi - \theta)}$ (`twoPiReflConj`), every bounded multiplier `Lp.mulOp ψ` is
     $2$-`twoPiReflConj`-normal (`isTwoCNormalWith_twoPiReflConj_mulOp`), while multiplication by
     the half-period indicator $\chi_{[0, \pi]}$ separates $2$-$C$-normality from $C$-normality
     (`exists_twoPiReflConj_mulOp_twoCNormalWith_not_isCNormal`).

## Main declarations

- `Papers.arxiv_2510_06883.adjoint_mulOp`,
  `Papers.arxiv_2510_06883.lpStarConj`, `Papers.arxiv_2510_06883.lpReflConj`,
  `Papers.arxiv_2510_06883.lpNegReflConj`, `Papers.arxiv_2510_06883.twoPiMeasure`,
  `Papers.arxiv_2510_06883.twoPiReflConj`, `Papers.arxiv_2510_06883.halfPeriodIndicatorLinfty`.
- `Papers.arxiv_2510_06883.isCNormal_lpStarConj_mulOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_lpStarConj_mulOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_lpReflConj_mulOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_lpNegReflConj_mulOp`,
  `Papers.arxiv_2510_06883.isCNormal_of_unitaryConj_eq_mulOp`,
  `Papers.arxiv_2510_06883.isTwoCNormalWith_of_unitaryConj_eq_mulOp`.
- `Papers.arxiv_2510_06883.isTwoCNormalWith_twoPiReflConj_mulOp`,
  `Papers.arxiv_2510_06883.not_isCNormal_twoPiReflConj_halfPeriodIndicator`,
  `Papers.arxiv_2510_06883.exists_twoPiReflConj_mulOp_twoCNormalWith_not_isCNormal`.

## Source correspondence

- `example.tex` (`arXiv:2510.06883`), Section 2:
  - Example 2.5 (L271–292): `twoPiMeasure`, `twoPiReflConj`,
    `isTwoCNormalWith_twoPiReflConj_mulOp`,
    `not_isCNormal_twoPiReflConj_halfPeriodIndicator`,
    `exists_twoPiReflConj_mulOp_twoCNormalWith_not_isCNormal`.
  - Proposition 2.24 (L1113–1161): `lpStarConj`, `lpReflConj`, `lpNegReflConj`,
    `isCNormal_lpStarConj_mulOp`, `isTwoCNormalWith_lpStarConj_mulOp`,
    `isTwoCNormalWith_lpReflConj_mulOp`, `isTwoCNormalWith_lpNegReflConj_mulOp`.
  - Remark 2.25 (L1163–1174): `isCNormal_of_unitaryConj_eq_mulOp`,
    `isTwoCNormalWith_of_unitaryConj_eq_mulOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_06883

open InnerProductSpace ContinuousLinearMap MeasureTheory
open PaperLib.InnerProductSpace PaperLib.ContinuousLinearMap PaperLib.LinearIsometryEquiv
open scoped ENNReal InnerProductSpace lp

section LpMultipliers

variable {X : Type*} [MeasurableSpace X]

/-- On `Lp ℂ 2 μ`, the adjoint of `Lp.mulOp φ` is `Lp.mulOp (star φ)`. -/
theorem adjoint_mulOp {μ : Measure X} (φ : Lp ℂ ∞ μ) :
    (Lp.mulOp (E := ℂ) (p := 2) φ).adjoint = Lp.mulOp (star φ) := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_mulOp (star φ) f, Lp.coeFn_mulOp φ g, Lp.coeFn_star φ]
    with x hf hg hφ
  simp only [hf, hg, hφ, smul_eq_mul, Pi.star_apply, RCLike.inner_apply, starRingEnd_apply,
    star_mul, star_star]
  ring

/-- Pointwise complex conjugation `f ↦ star f` as a conjugate-linear isometric equivalence on
`Lp ℂ 2 μ`. -/
def lpStarConj (μ : Measure X) : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ where
  toFun := star
  invFun := star
  map_add' := star_add
  map_smul' c f := star_smul c f
  left_inv := star_star
  right_inv := star_star
  norm_map' := norm_star

/-- Evaluation of `lpStarConj μ`. -/
@[simp, grind =]
theorem lpStarConj_apply (μ : Measure X) (f : Lp ℂ 2 μ) : lpStarConj μ f = star f := by rfl

/-- Inverse of `lpStarConj μ`. -/
@[simp]
theorem lpStarConj_symm (μ : Measure X) : (lpStarConj μ).symm = lpStarConj μ := by rfl

/-- `lpStarConj μ` is a conjugation on `Lp ℂ 2 μ`. -/
theorem isConjugation_lpStarConj (μ : Measure X) : IsConjugation (lpStarConj μ) := star_star

/-- Almost-everywhere formula for `lpStarConj μ f`. -/
theorem coeFn_lpStarConj (μ : Measure X) (f : Lp ℂ 2 μ) :
    (lpStarConj μ f : X → ℂ) =ᵐ[μ] fun x ↦ star (f x) := Lp.coeFn_star f

/-- For any `φ : Lp ℂ ∞ μ`, `Lp.mulOp φ` on `Lp ℂ 2 μ` is `lpStarConj μ`-normal. -/
theorem isCNormal_lpStarConj_mulOp {μ : Measure X} (φ : Lp ℂ ∞ μ) :
    IsCNormal (lpStarConj μ) (Lp.mulOp (E := ℂ) (p := 2) φ) := by
  rw [isCNormal_iff]
  intro f
  rw [adjoint_mulOp]
  apply Lp.ext
  filter_upwards [coeFn_lpStarConj μ (Lp.mulOp (star φ) (Lp.mulOp φ (lpStarConj μ f))),
    Lp.coeFn_mulOp (star φ) (Lp.mulOp φ (lpStarConj μ f)),
    Lp.coeFn_mulOp φ (lpStarConj μ f), coeFn_lpStarConj μ f,
    Lp.coeFn_mulOp φ (Lp.mulOp (star φ) f), Lp.coeFn_mulOp (star φ) f,
    Lp.coeFn_star φ] with x h1 h2 h3 h4 h5 h6 h7
  simp only [h1, h2, h3, h4, h5, h6, h7, smul_eq_mul, Pi.star_apply, star_mul, star_star]; ring

/-- For any `φ : Lp ℂ ∞ μ`, `Lp.mulOp φ` on `Lp ℂ 2 μ` is $2$-`lpStarConj μ`-normal. -/
theorem isTwoCNormalWith_lpStarConj_mulOp {μ : Measure X} (φ : Lp ℂ ∞ μ) :
    IsTwoCNormalWith (lpStarConj μ) (Lp.mulOp (E := ℂ) (p := 2) φ) :=
  isTwoCNormalWith_of_isCNormal (isConjugation_lpStarConj μ) (isCNormal_lpStarConj_mulOp φ)

private lemma compMeasurePreserving_star {μ : Measure X} (σ : X → X)
    (hmp : MeasurePreserving σ μ μ) (g : Lp ℂ 2 μ) :
    star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp g) =
      Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp (star g) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp g),
    Lp.coeFn_compMeasurePreserving g hmp, Lp.coeFn_compMeasurePreserving (star g) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star g)] with x h1 h2 h3 h4
  simp only [h1, h2, h3, Function.comp_apply, Pi.star_apply] at h4 ⊢
  rw [h4]

private lemma compMeasurePreserving_invol {μ : Measure X} (σ : X → X)
    (hσ : Function.Involutive σ) (hmp : MeasurePreserving σ μ μ) (g : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp
      (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp g) = g := by
  rw [← Lp.compMeasurePreserving_comp_apply g hmp hmp]
  have hid : σ ∘ σ = id := funext hσ
  calc Lp.compMeasurePreserving (E := ℂ) (p := 2) (σ ∘ σ) (hmp.comp hmp) g
      = Lp.compMeasurePreserving (E := ℂ) (p := 2) id (MeasurePreserving.id μ) g := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_compMeasurePreserving g (hmp.comp hmp),
          Lp.coeFn_compMeasurePreserving g (MeasurePreserving.id μ)] with x h1 h2
        rw [h1, h2, hid]
    _ = g := Lp.compMeasurePreserving_id_apply g

/-- Reflection conjugation `f ↦ star (f ∘ σ)` on `Lp ℂ 2 μ` associated with an involutive
measure-preserving map `σ : X → X`. -/
def lpReflConj (μ : Measure X) (σ : X → X) (hσ : Function.Involutive σ)
    (hmp : MeasurePreserving σ μ μ) : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ where
  toFun f := star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp f)
  invFun f := star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp f)
  map_add' f g := by rw [map_add, star_add]
  map_smul' c f := by
    change star ((Lp.compMeasurePreservingₗ ℂ σ hmp) (c • f)) =
      star c • star ((Lp.compMeasurePreservingₗ ℂ σ hmp) f)
    rw [LinearMap.map_smul, star_smul]
  left_inv f := by
    change star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp
      (star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp f))) = f
    rw [compMeasurePreserving_star, star_star, compMeasurePreserving_invol σ hσ hmp]
  right_inv f := by
    change star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp
      (star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp f))) = f
    rw [compMeasurePreserving_star, star_star, compMeasurePreserving_invol σ hσ hmp]
  norm_map' f := by
    change ‖star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp f)‖ = ‖f‖
    rw [norm_star, Lp.norm_compMeasurePreserving]

/-- Definitional evaluation of `lpReflConj`. -/
theorem lpReflConj_apply (μ : Measure X) (σ : X → X) (hσ : Function.Involutive σ)
    (hmp : MeasurePreserving σ μ μ) (f : Lp ℂ 2 μ) :
    lpReflConj μ σ hσ hmp f = star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp f) := by
  rfl

/-- Inverse of `lpReflConj`. -/
@[simp]
theorem lpReflConj_symm (μ : Measure X) (σ : X → X) (hσ : Function.Involutive σ)
    (hmp : MeasurePreserving σ μ μ) :
    (lpReflConj μ σ hσ hmp).symm = lpReflConj μ σ hσ hmp := by rfl

/-- `lpReflConj μ σ hσ hmp` is a conjugation on `Lp ℂ 2 μ`. -/
theorem isConjugation_lpReflConj (μ : Measure X) (σ : X → X) (hσ : Function.Involutive σ)
    (hmp : MeasurePreserving σ μ μ) : IsConjugation (lpReflConj μ σ hσ hmp) := fun f ↦
  (lpReflConj μ σ hσ hmp).left_inv f

/-- Almost-everywhere evaluation of `lpReflConj μ σ hσ hmp f`. -/
theorem coeFn_lpReflConj (μ : Measure X) (σ : X → X) (hσ : Function.Involutive σ)
    (hmp : MeasurePreserving σ μ μ) (f : Lp ℂ 2 μ) :
    (lpReflConj μ σ hσ hmp f : X → ℂ) =ᵐ[μ] fun x ↦ star (f (σ x)) := by
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving (E := ℂ) (p := 2) σ hmp f),
    Lp.coeFn_compMeasurePreserving f hmp] with x h1 h2
  simp only [lpReflConj_apply, h1, h2, Pi.star_apply, Function.comp_apply]

/-- For any `φ : Lp ℂ ∞ μ` and involutive measure-preserving `σ`, `Lp.mulOp φ` is
$2$-`lpReflConj μ σ hσ hmp`-normal on `Lp ℂ 2 μ`. -/
theorem isTwoCNormalWith_lpReflConj_mulOp {μ : Measure X} (σ : X → X)
    (hσ : Function.Involutive σ) (hmp : MeasurePreserving σ μ μ) (φ : Lp ℂ ∞ μ) :
    IsTwoCNormalWith (lpReflConj μ σ hσ hmp) (Lp.mulOp (E := ℂ) (p := 2) φ) := by
  let C := lpReflConj μ σ hσ hmp
  let M := Lp.mulOp (E := ℂ) (p := 2) φ
  rw [isTwoCNormalWith_iff_adjoint_apply (isConjugation_lpReflConj μ σ hσ hmp)]
  intro f
  rw [adjoint_mulOp]
  apply Lp.ext
  have qmp := hmp.quasiMeasurePreserving
  filter_upwards [coeFn_lpReflConj μ σ hσ hmp (M (Lp.mulOp (star φ) (C (Lp.mulOp (star φ) f)))),
    qmp.ae_eq_comp (Lp.coeFn_mulOp φ (Lp.mulOp (star φ) (C (Lp.mulOp (star φ) f)))),
    qmp.ae_eq_comp (Lp.coeFn_mulOp (star φ) (C (Lp.mulOp (star φ) f))),
    qmp.ae_eq_comp (coeFn_lpReflConj μ σ hσ hmp (Lp.mulOp (star φ) f)),
    qmp.ae_eq_comp (qmp.ae_eq_comp (Lp.coeFn_mulOp (star φ) f)),
    qmp.ae_eq_comp (qmp.ae_eq_comp (Lp.coeFn_star φ)),
    Lp.coeFn_mulOp (star φ) (C (Lp.mulOp (star φ) (M (C f)))),
    coeFn_lpReflConj μ σ hσ hmp (Lp.mulOp (star φ) (M (C f))),
    qmp.ae_eq_comp (Lp.coeFn_mulOp (star φ) (M (C f))),
    qmp.ae_eq_comp (Lp.coeFn_mulOp φ (C f)),
    qmp.ae_eq_comp (coeFn_lpReflConj μ σ hσ hmp f),
    Lp.coeFn_star φ, qmp.ae_eq_comp (Lp.coeFn_star φ)] with
    x h1 h2 h3 h4 h5 h6 hr1 hr2 hr3 hr4 hr5 hr6 hr7
  simp only [Function.comp_apply, Pi.star_apply, smul_eq_mul]
    at h2 h3 h4 h5 h6 hr3 hr4 hr5 hr6 hr7
  change (C (M (Lp.mulOp (star φ) (C (Lp.mulOp (star φ) f))))) x =
    (Lp.mulOp (star φ) (C (Lp.mulOp (star φ) (M (C f))))) x
  rw [h1, h2, h3, h4, h5, h6, hr1, hr2, hr3, hr4, hr5, hr6, hr7]
  simp only [smul_eq_mul, hσ x, star_mul, star_star]; ring

/-- Negation reflection conjugation `(C f)(x) = star (f (-x))` on `Lp ℂ 2 μ` for a
negation-invariant measure `μ` on a measurable involutive-negation space. -/
def lpNegReflConj {G : Type*} [MeasurableSpace G] [InvolutiveNeg G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsNegInvariant] : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ :=
  lpReflConj μ (-·) neg_neg (Measure.measurePreserving_neg μ)

/-- Almost-everywhere evaluation of `lpNegReflConj`. -/
theorem coeFn_lpNegReflConj {G : Type*} [MeasurableSpace G] [InvolutiveNeg G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsNegInvariant] (f : Lp ℂ 2 μ) :
    (lpNegReflConj μ f : G → ℂ) =ᵐ[μ] fun x ↦ star (f (-x)) :=
  coeFn_lpReflConj μ (-·) neg_neg (Measure.measurePreserving_neg μ) f

/-- `lpNegReflConj μ` is a conjugation. -/
theorem isConjugation_lpNegReflConj {G : Type*} [MeasurableSpace G] [InvolutiveNeg G]
    [MeasurableNeg G] (μ : Measure G) [μ.IsNegInvariant] : IsConjugation (lpNegReflConj μ) :=
  isConjugation_lpReflConj μ (-·) neg_neg (Measure.measurePreserving_neg μ)

/-- For any negation-invariant measure `μ` and any `φ : Lp ℂ ∞ μ`, `Lp.mulOp φ` is
$2$-`lpNegReflConj μ`-normal. -/
theorem isTwoCNormalWith_lpNegReflConj_mulOp {G : Type*} [MeasurableSpace G] [InvolutiveNeg G]
    [MeasurableNeg G] (μ : Measure G) [μ.IsNegInvariant] (φ : Lp ℂ ∞ μ) :
    IsTwoCNormalWith (lpNegReflConj μ) (Lp.mulOp (E := ℂ) (p := 2) φ) :=
  isTwoCNormalWith_lpReflConj_mulOp (-·) neg_neg (Measure.measurePreserving_neg μ) φ

/-- If `T : H →L[ℂ] H` is unitarily equivalent (`U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ`) to `Lp.mulOp φ` and the
conjugation `C` transports under `U` to `lpStarConj μ`, then `T` is `C`-normal. -/
theorem isCNormal_of_unitaryConj_eq_mulOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure X} (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ) {C : H ≃ₗᵢ⋆[ℂ] H}
    {T : H →L[ℂ] H} {φ : Lp ℂ ∞ μ}
    (hT : unitaryConj U T = Lp.mulOp (E := ℂ) (p := 2) φ)
    (hC : conjConjugation U C = lpStarConj μ) : IsCNormal C T := by
  have hmul := isCNormal_lpStarConj_mulOp φ
  rw [← hT, ← hC, isCNormal_iff] at hmul
  rw [isCNormal_iff]; intro x
  have hx := hmul (U x)
  rw [adjoint_unitaryConj] at hx
  simp only [conjConjugation_apply, unitaryConj_apply, LinearIsometryEquiv.symm_apply_apply] at hx
  exact U.injective hx

/-- Under the hypotheses of `isCNormal_of_unitaryConj_eq_mulOp`, `T` is $2$-$C$-normal. -/
theorem isTwoCNormalWith_of_unitaryConj_eq_mulOp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure X} (U : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ) {C : H ≃ₗᵢ⋆[ℂ] H} (hC_conj : IsConjugation C)
    {T : H →L[ℂ] H} {φ : Lp ℂ ∞ μ}
    (hT : unitaryConj U T = Lp.mulOp (E := ℂ) (p := 2) φ)
    (hC : conjConjugation U C = lpStarConj μ) : IsTwoCNormalWith C T :=
  isTwoCNormalWith_of_isCNormal hC_conj (isCNormal_of_unitaryConj_eq_mulOp U hT hC)

end LpMultipliers

section IntervalMultiplierExample

/-- Lebesgue measure restricted to `[0, 2π]`. -/
def twoPiMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi))

/-- Definitional expansion of `twoPiMeasure`. -/
theorem twoPiMeasure_def :
    twoPiMeasure = (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi)) := by rfl

/-- Reflection `θ ↦ 2π - θ` on `ℝ`. -/
def twoPiRefl (θ : ℝ) : ℝ := 2 * Real.pi - θ

/-- `twoPiRefl` is involutive. -/
theorem involutive_twoPiRefl : Function.Involutive twoPiRefl := fun θ ↦ by dsimp [twoPiRefl]; ring

/-- `twoPiRefl` preserves `twoPiMeasure`. -/
theorem measurePreserving_twoPiRefl :
    MeasurePreserving twoPiRefl twoPiMeasure twoPiMeasure := by
  have hmeas : Measurable twoPiRefl := measurable_const.sub measurable_id
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, twoPiMeasure, Measure.restrict_apply (hmeas hs),
    Measure.restrict_apply hs]
  have hpre : twoPiRefl ⁻¹' (s ∩ Set.Icc (0 : ℝ) (2 * Real.pi)) =
      twoPiRefl ⁻¹' s ∩ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext θ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc, twoPiRefl]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [← hpre]
  exact (volume.measurePreserving_sub_left (2 * Real.pi)).measure_preimage
    (hs.inter measurableSet_Icc).nullMeasurableSet

/-- Reflection conjugation `(C h)(θ) = star (h (2π - θ))` on `L²([0, 2π], ℂ)`. -/
def twoPiReflConj : Lp ℂ 2 twoPiMeasure ≃ₗᵢ⋆[ℂ] Lp ℂ 2 twoPiMeasure :=
  lpReflConj twoPiMeasure twoPiRefl involutive_twoPiRefl measurePreserving_twoPiRefl

/-- Definitional expansion of `twoPiReflConj`. -/
theorem twoPiReflConj_def :
    twoPiReflConj =
      lpReflConj twoPiMeasure twoPiRefl involutive_twoPiRefl measurePreserving_twoPiRefl := by
  rfl

/-- Almost-everywhere evaluation of `twoPiReflConj`. -/
theorem coeFn_twoPiReflConj (h : Lp ℂ 2 twoPiMeasure) :
    (twoPiReflConj h : ℝ → ℂ) =ᵐ[twoPiMeasure] fun θ ↦ star (h (2 * Real.pi - θ)) :=
  coeFn_lpReflConj twoPiMeasure twoPiRefl involutive_twoPiRefl measurePreserving_twoPiRefl h

/-- `twoPiReflConj` is a conjugation on `L²([0, 2π], ℂ)`. -/
theorem isConjugation_twoPiReflConj : IsConjugation twoPiReflConj :=
  isConjugation_lpReflConj twoPiMeasure twoPiRefl involutive_twoPiRefl measurePreserving_twoPiRefl

/-- Every bounded multiplication operator `Lp.mulOp ψ` on `L²([0, 2π], ℂ)` is
$2$-`twoPiReflConj`-normal. -/
theorem isTwoCNormalWith_twoPiReflConj_mulOp (ψ : Lp ℂ ∞ twoPiMeasure) :
    IsTwoCNormalWith twoPiReflConj (Lp.mulOp (E := ℂ) (p := 2) ψ) :=
  isTwoCNormalWith_lpReflConj_mulOp twoPiRefl involutive_twoPiRefl measurePreserving_twoPiRefl ψ

/-- `twoPiMeasure [0, π]` is finite. -/
theorem twoPiMeasure_Icc_zero_pi_ne_top : twoPiMeasure (Set.Icc (0 : ℝ) Real.pi) ≠ ∞ := by
  rw [twoPiMeasure, Measure.restrict_apply measurableSet_Icc]
  exact ((measure_mono Set.inter_subset_left).trans_lt
    (Real.volume_Icc ▸ ENNReal.ofReal_lt_top)).ne

/-- Indicator symbol of `[0, π]` in `L∞([0, 2π], ℂ)`. -/
def halfPeriodIndicatorLinfty : Lp ℂ ∞ twoPiMeasure :=
  indicatorConstLp ∞ measurableSet_Icc twoPiMeasure_Icc_zero_pi_ne_top (1 : ℂ)

/-- Multiplication by the half-period indicator `[0, π]` fails `twoPiReflConj`-normality. -/
theorem not_isCNormal_twoPiReflConj_halfPeriodIndicator :
    ¬ IsCNormal twoPiReflConj (Lp.mulOp (E := ℂ) (p := 2) halfPeriodIndicatorLinfty) := by
  intro hC; rw [isCNormal_iff] at hC
  let f : Lp ℂ 2 twoPiMeasure :=
    indicatorConstLp 2 measurableSet_Icc twoPiMeasure_Icc_zero_pi_ne_top (1 : ℂ)
  have hf_eq := hC f; rw [adjoint_mulOp] at hf_eq
  have qmp := measurePreserving_twoPiRefl.quasiMeasurePreserving
  have hLHS : twoPiReflConj (Lp.mulOp (star halfPeriodIndicatorLinfty)
      (Lp.mulOp halfPeriodIndicatorLinfty (twoPiReflConj f))) = 0 := by
    apply Lp.ext
    have hne : ∀ᵐ θ ∂twoPiMeasure, θ ≠ Real.pi := by
      rw [ae_iff]; simp only [ne_eq, not_not]
      change twoPiMeasure {Real.pi} = 0
      rw [twoPiMeasure, Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    filter_upwards [coeFn_twoPiReflConj (Lp.mulOp (star halfPeriodIndicatorLinfty)
        (Lp.mulOp halfPeriodIndicatorLinfty (twoPiReflConj f))),
      qmp.ae_eq_comp (Lp.coeFn_mulOp (star halfPeriodIndicatorLinfty)
        (Lp.mulOp halfPeriodIndicatorLinfty (twoPiReflConj f))),
      qmp.ae_eq_comp (Lp.coeFn_mulOp halfPeriodIndicatorLinfty (twoPiReflConj f)),
      qmp.ae_eq_comp (coeFn_twoPiReflConj f),
      qmp.ae_eq_comp (Lp.coeFn_star halfPeriodIndicatorLinfty),
      qmp.ae_eq_comp (indicatorConstLp_coeFn (p := ∞) (μ := twoPiMeasure)
        (hs := measurableSet_Icc) (hμs := twoPiMeasure_Icc_zero_pi_ne_top) (c := (1 : ℂ))),
      indicatorConstLp_coeFn (p := 2) (μ := twoPiMeasure)
        (hs := measurableSet_Icc) (hμs := twoPiMeasure_Icc_zero_pi_ne_top) (c := (1 : ℂ)),
      hne, Lp.coeFn_zero ℂ 2 twoPiMeasure] with
      θ h1' h2' h3' h4' h5' h6' h7' hne' hz
    rw [h1']
    simp only [Function.comp_apply, Pi.star_apply, smul_eq_mul, twoPiRefl,
      halfPeriodIndicatorLinfty, f] at h2' h3' h4' h5' h6' h7' ⊢
    rw [h2', h3', h4', h5', h6', hz, show 2 * Real.pi - (2 * Real.pi - θ) = θ by ring, h7']
    by_cases hθ1 : θ ∈ Set.Icc (0 : ℝ) Real.pi
    · have hθ2 : 2 * Real.pi - θ ∉ Set.Icc (0 : ℝ) Real.pi :=
        fun ⟨_, hle⟩ ↦ hne' (by linarith [hθ1.2])
      simp [Set.indicator_of_notMem hθ2]
    · simp [Set.indicator_of_notMem hθ1]
  have hRHS : Lp.mulOp halfPeriodIndicatorLinfty (Lp.mulOp (star halfPeriodIndicatorLinfty) f) =
      f := by
    apply Lp.ext
    filter_upwards
      [Lp.coeFn_mulOp halfPeriodIndicatorLinfty (Lp.mulOp (star halfPeriodIndicatorLinfty) f),
      Lp.coeFn_mulOp (star halfPeriodIndicatorLinfty) f, Lp.coeFn_star halfPeriodIndicatorLinfty,
      indicatorConstLp_coeFn (p := ∞) (μ := twoPiMeasure)
        (hs := measurableSet_Icc) (hμs := twoPiMeasure_Icc_zero_pi_ne_top) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := twoPiMeasure)
        (hs := measurableSet_Icc) (hμs := twoPiMeasure_Icc_zero_pi_ne_top) (c := (1 : ℂ))] with
      θ h1 h2 h3 h4 h5
    simp only [halfPeriodIndicatorLinfty, f, smul_eq_mul, Pi.star_apply] at h1 h2 h3 h4 h5 ⊢
    rw [h1, h2, h3, h4, h5]
    by_cases hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi <;> simp [hθ]
  rw [hLHS, hRHS] at hf_eq
  have hfn : 0 < ‖f‖ := by
    have hμ_pos : 0 < twoPiMeasure (Set.Icc (0 : ℝ) Real.pi) := by
      rw [twoPiMeasure, Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])),
        Real.volume_Icc, sub_zero, ENNReal.ofReal_pos]
      exact Real.pi_pos
    have hreal : 0 < twoPiMeasure.real (Set.Icc (0 : ℝ) Real.pi) :=
      ENNReal.toReal_pos hμ_pos.ne' twoPiMeasure_Icc_zero_pi_ne_top
    rw [show f = indicatorConstLp 2 measurableSet_Icc twoPiMeasure_Icc_zero_pi_ne_top (1 : ℂ)
      from rfl, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simp only [norm_one, one_mul]; positivity
  rw [← hf_eq, norm_zero] at hfn
  exact lt_irrefl 0 hfn

/-- Separating witness on `L²([0, 2π], ℂ)`: there exists `ψ ∈ L∞([0, 2π], ℂ)` such that
`Lp.mulOp ψ` is $2$-`twoPiReflConj`-normal without being `twoPiReflConj`-normal. -/
theorem exists_twoPiReflConj_mulOp_twoCNormalWith_not_isCNormal :
    ∃ ψ : Lp ℂ ∞ twoPiMeasure,
      IsTwoCNormalWith twoPiReflConj (Lp.mulOp (E := ℂ) (p := 2) ψ) ∧
      ¬ IsCNormal twoPiReflConj (Lp.mulOp (E := ℂ) (p := 2) ψ) :=
  ⟨halfPeriodIndicatorLinfty, isTwoCNormalWith_twoPiReflConj_mulOp halfPeriodIndicatorLinfty,
    not_isCNormal_twoPiReflConj_halfPeriodIndicator⟩

end IntervalMultiplierExample

end Papers.arxiv_2510_06883
