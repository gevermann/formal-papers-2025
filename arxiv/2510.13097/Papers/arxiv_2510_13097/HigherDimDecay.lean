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

public import Papers.arxiv_2510_13097.OneDimDecay
public import Papers.arxiv_2510_13097.SeparableSemigroup
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Higher-Dimensional Separable Enhanced Dissipation, Cauchy Well-Posedness, and Mixed 2D Witness

This module completes the formalization of `arXiv:2510.13097v1` under standard Lean axioms:

1. Global well-posedness (`IsMildSolution`, `IsClassicalSolution`, and uniqueness) for the
   abstract shear advection-diffusion Cauchy problem `\eqref{eq:geq}` governed by
   `shearNeumannOperator`.
2. Identification of the domain and sum-of-coordinates action of `shearNeumannOperator` on rank-1
   tensor products `prodCoordLp Ω u` (`prodCoordLp_mem_shearNeumannOperator_domain`,
   `shearNeumannOperator_prodCoordLp`), and equality of `shearSemigroup` on `boxOpens Ω` with the
   commuting coordinate product semigroup `productContractionSemigroup` (`\eqref{gkt}`).
3. Theorem 1.2: enhanced dissipation and Taylor dispersion for separable
   parallel shear flows on arbitrary finite products `boxOpens Ω` of unbounded and bounded
   one-dimensional factors (`exists_decay_shearSemigroup_boxOpens`,
   `exists_decay_shearSemigroup_higherD`, and `exists_decay_fullModeShearSemigroup_higherD`).
4. A concrete mixed two-dimensional witness on `ℝ × (0, 1)` with separable shear profile
   `v(y₁, y₂) = y₁³ + y₂²` (`m = (3, 2)`), verifying joint satisfiability of all hypotheses of
   Theorem 1.2 on a mixed unbounded–bounded domain.

## Main declarations

* `Papers.arxiv_2510_13097.shearSemigroup_isMildSolution`
* `Papers.arxiv_2510_13097.shearSemigroup_isClassicalSolution`
* `Papers.arxiv_2510_13097.shearSemigroup_eq_of_isMildSolution`
* `Papers.arxiv_2510_13097.prodCoordLp_mem_shearNeumannOperator_domain`
* `Papers.arxiv_2510_13097.shearNeumannOperator_prodCoordLp`
* `Papers.arxiv_2510_13097.shearSemigroup_boxOpens_eq_productContractionSemigroup`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_boxOpens`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_higherD`
* `Papers.arxiv_2510_13097.exists_decay_fullModeShearSemigroup_higherD`
* `Papers.arxiv_2510_13097.exists_decay_shearSemigroup_mixed2D`

## Source correspondence

* `arXiv:2510.13097v1`, Section 1 (`lines 283–288`):
  - Unique global solution of `\eqref{eq:geq}`:
    `shearSemigroup_isMildSolution`, `shearSemigroup_isClassicalSolution`,
    `shearSemigroup_eq_of_isMildSolution`.
* `arXiv:2510.13097v1`, Section 4 (`lines 2161–2227`, `\eqref{gkt}`):
  - Tensor-product generator decomposition and semigroup factorization `\eqref{gkt}`:
    `prodCoordLp_mem_shearNeumannOperator_domain`, `shearNeumannOperator_prodCoordLp`,
    `shearSemigroup_boxOpens_eq_productContractionSemigroup`.
  - Theorem 1.2 (`\label{thm:higher-d}`, `lines 336–375`, `2181–2227`):
    `exists_decay_shearSemigroup_boxOpens`, `exists_decay_shearSemigroup_higherD`,
    `exists_decay_fullModeShearSemigroup_higherD`.

## Formalization Notes

None in this module (uses the corrected variational Neumann operator `shearNeumannOperator`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_13097

open ContinuousLinearMap Filter MagneticSchrodinger MagneticSchrodinger.ComplexW12 MeasureTheory
  Metric Set TauCeti TauCeti.Semigroups TopologicalSpace
open scoped ComplexConjugate ENNReal Gradient InnerProductSpace NNReal Topology

private abbrev BoxE (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev μBox {d : ℕ} (Ω : Fin d → Opens ℝ) : Measure (BoxE d) :=
  volume.restrict (boxOpens Ω : Set (BoxE d))

/-! ### Section 1: Global Cauchy-problem well-posedness for `shearSemigroup` -/

section CauchyWellPosedness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every `g₀ ∈ L²(Ω)`, the orbit `t ↦ shearSemigroup Ω hν k hv t g₀` is a global
continuous mild solution of the advection-diffusion Cauchy problem `\eqref{eq:geq}` governed by
`(-shearNeumannOperator Ω ν k hv).restrictScalars ℝ`. -/
theorem shearSemigroup_isMildSolution (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : E → ℝ}
    (hv : ContinuousOn v (closure (Ω : Set E)))
    (g₀ : Lp ℂ 2 (volume.restrict (Ω : Set E))) :
    IsMildSolution ((-shearNeumannOperator Ω ν k hv).restrictScalars ℝ) g₀
      (fun t ↦ (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.realOperator t g₀) := by
  rw [← shearSemigroup_generator Ω hν k hv]
  exact (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.isMildSolution_realOperator g₀

/-- For every `g₀ ∈ D(shearNeumannOperator Ω ν k hv)`, the orbit `t ↦ shearSemigroup Ω hν k hv t g₀`
is a global classical solution of `\eqref{eq:geq}`. -/
theorem shearSemigroup_isClassicalSolution (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ)
    {v : E → ℝ} (hv : ContinuousOn v (closure (Ω : Set E)))
    {g₀ : Lp ℂ 2 (volume.restrict (Ω : Set E))}
    (hg₀ : g₀ ∈ (shearNeumannOperator Ω ν k hv).domain) :
    IsClassicalSolution ((-shearNeumannOperator Ω ν k hv).restrictScalars ℝ) g₀
      (fun t ↦ (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.realOperator t g₀) := by
  have hdom : g₀ ∈ (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.domain := by
    rw [← StronglyContinuousSemigroup.generator_domain, shearSemigroup_generator Ω hν k hv]
    exact (LinearPMap.mem_restrictScalars_domain ℝ (-shearNeumannOperator Ω ν k hv)).mpr hg₀
  rw [← shearSemigroup_generator Ω hν k hv]
  exact (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
    ⟨g₀, hdom⟩

/-- Uniqueness of global mild solutions to `\eqref{eq:geq}`: every `IsMildSolution` with initial
datum `g₀` coincides with `shearSemigroup Ω hν k hv` for all `t ≥ 0`. -/
theorem shearSemigroup_eq_of_isMildSolution (Ω : Opens E) {ν : ℝ} (hν : 0 < ν) (k : ℝ)
    {v : E → ℝ} (hv : ContinuousOn v (closure (Ω : Set E)))
    {g₀ : Lp ℂ 2 (volume.restrict (Ω : Set E))}
    {u : ℝ → Lp ℂ 2 (volume.restrict (Ω : Set E))}
    (hu : IsMildSolution ((-shearNeumannOperator Ω ν k hv).restrictScalars ℝ) g₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = (shearSemigroup Ω hν k hv).toStronglyContinuousSemigroup.realOperator t g₀ := by
  rw [← shearSemigroup_generator Ω hν k hv] at hu
  exact hu.eq_realOperator ht

end CauchyWellPosedness

/-! ### Section 2: Coordinate tensor domain and semigroup factorization (`\eqref{gkt}`) -/

private lemma ae_ae_snd_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {P : α × β → Prop}
    (h : ∀ᵐ p ∂μ.prod ν, P p) : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) := by
  have hmp : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  exact Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.tendsto_ae.eventually h)

private def insertCoord {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) : BoxE (n + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) j t y')

private def splitMeasEquiv {n : ℕ} (j : Fin (n + 1)) : ℝ × (Fin n → ℝ) ≃ᵐ BoxE (n + 1) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))

private lemma splitMeasEquiv_apply {n : ℕ} (j : Fin (n + 1)) (p : ℝ × (Fin n → ℝ)) :
    splitMeasEquiv j p = insertCoord j p.1 p.2 := rfl

@[simp]
private lemma insertCoord_apply_same {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) :
    insertCoord j t y' j = t :=
  Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) ↦ ℝ) j t y'

@[simp]
private lemma insertCoord_apply_succAbove {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ)
    (i : Fin n) : insertCoord j t y' (j.succAbove i) = y' i :=
  Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) ↦ ℝ) j t y' i

private lemma measurePreserving_splitMeasEquiv_boxOpens {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (j : Fin (n + 1)) :
    MeasurePreserving (splitMeasEquiv j)
      ((volume.restrict (Ω j : Set ℝ)).prod
        (Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ)))
      (μBox Ω) := by
  let W : Set (BoxE (n + 1)) := { y | y j ∈ (Ω j : Set ℝ) ∧
    (fun i : Fin n ↦ y (j.succAbove i)) ∈
      Set.univ.pi fun i : Fin n ↦ (Ω (j.succAbove i) : Set ℝ) }
  have hpre : splitMeasEquiv j ⁻¹' W =
      (Ω j : Set ℝ) ×ˢ Set.univ.pi fun i : Fin n ↦ (Ω (j.succAbove i) : Set ℝ) := by
    ext ⟨t, y'⟩; simp [W, splitMeasEquiv_apply]
  have hbox : W = (boxOpens Ω : Set (BoxE (n + 1))) := by
    ext y; rw [SetLike.mem_coe, mem_boxOpens_iff]
    refine ⟨fun ⟨hj, hi⟩ k ↦ ?_, fun hy ↦ ⟨hy j, fun i _ ↦ hy (j.succAbove i)⟩⟩
    rcases eq_or_ne k j with rfl | hkj
    · exact hj
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj; exact hi i trivial
  have hpi : (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi fun i : Fin n ↦ (Ω (j.succAbove i) : Set ℝ)) =
      Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ) :=
    Measure.restrict_pi_pi (fun _ : Fin n ↦ (volume : Measure ℝ)) _
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let e₂ := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have h1 := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm e₁
  have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin (n + 1))).symm e₂.symm
  have h12 : MeasurePreserving (splitMeasEquiv j)
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (BoxE (n + 1))) := h1.trans h2
  have hmp := h12.restrict_preimage_emb (splitMeasEquiv j).measurableEmbedding W
  rwa [hpre, ← Measure.prod_restrict, hpi, hbox] at hmp

private abbrev projBox {n : ℕ} (j : Fin (n + 1)) : BoxE (n + 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private def gradCoordComplex {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ : ComplexW12 volume (boxOpens Ω)) (j : Fin (n + 1)) : Lp ℂ 2 (μBox Ω) :=
  Complex.ofRealCLM.compLpL 2 (μBox Ω)
      ((projBox j).compLpL 2 (μBox Ω) (reGrad φ)) +
    Complex.I • Complex.ofRealCLM.compLpL 2 (μBox Ω)
      ((projBox j).compLpL 2 (μBox Ω) (imGrad φ))

private lemma coeFn_gradCoordComplex {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ : ComplexW12 volume (boxOpens Ω)) (j : Fin (n + 1)) :
    ∀ᵐ y ∂μBox Ω, gradCoordComplex Ω φ j y =
      (reGrad φ y j : ℂ) + Complex.I * (imGrad φ y j : ℂ) := by
  let rLp := Complex.ofRealCLM.compLpL 2 (μBox Ω)
    ((projBox j).compLpL 2 (μBox Ω) (reGrad φ))
  let iLp := Complex.ofRealCLM.compLpL 2 (μBox Ω)
    ((projBox j).compLpL 2 (μBox Ω) (imGrad φ))
  filter_upwards [Lp.coeFn_add rLp (Complex.I • iLp), Lp.coeFn_smul Complex.I iLp,
    Complex.ofRealCLM.coeFn_compLpL ((projBox j).compLpL 2 (μBox Ω) (reGrad φ)),
    Complex.ofRealCLM.coeFn_compLpL ((projBox j).compLpL 2 (μBox Ω) (imGrad φ)),
    (projBox j).coeFn_compLpL (reGrad φ),
    (projBox j).coeFn_compLpL (imGrad φ)] with y ha hs hcr hci hpr hpi
  change (rLp + Complex.I • iLp) y = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hcr, hci, hpr, hpi]; rfl

private def grad1D (U : Opens ℝ) (w : ComplexW12 volume U) : Lp ℂ 2 (volume.restrict (U : Set ℝ)) :=
  Complex.ofRealCLM.compLpL 2 _ (reGrad w) + Complex.I • Complex.ofRealCLM.compLpL 2 _ (imGrad w)

private lemma coeFn_grad1D (U : Opens ℝ) (w : ComplexW12 volume U) :
    ∀ᵐ t ∂volume.restrict (U : Set ℝ),
      grad1D U w t = (reGrad w t : ℂ) + Complex.I * (imGrad w t : ℂ) := by
  let rLp := Complex.ofRealCLM.compLpL 2 (volume.restrict (U : Set ℝ)) (reGrad w)
  let iLp := Complex.ofRealCLM.compLpL 2 (volume.restrict (U : Set ℝ)) (imGrad w)
  filter_upwards [Lp.coeFn_add rLp (Complex.I • iLp), Lp.coeFn_smul Complex.I iLp,
    Complex.ofRealCLM.coeFn_compLpL (reGrad w),
    Complex.ofRealCLM.coeFn_compLpL (imGrad w)] with t ha hs hr hi
  change (rLp + Complex.I • iLp) t = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hr, hi]; rfl

private lemma inner_grad1D_eq_complexGradInner (U : Opens ℝ) (φ w : ComplexW12 volume U) :
    ⟪grad1D U φ, grad1D U w⟫_ℂ = complexGradInner φ w := by
  have hint : Integrable (fun t ↦ ⟪grad1D U φ t, grad1D U w t⟫_ℂ)
      (volume.restrict (U : Set ℝ)) := L2.integrable_inner _ _
  have hpt : ∀ᵐ t ∂volume.restrict (U : Set ℝ),
      ⟪grad1D U φ t, grad1D U w t⟫_ℂ =
        ((reGrad φ t * reGrad w t + imGrad φ t * imGrad w t : ℝ) : ℂ) +
          Complex.I * ((reGrad φ t * imGrad w t - imGrad φ t * reGrad w t : ℝ) : ℂ) := by
    filter_upwards [coeFn_grad1D U φ, coeFn_grad1D U w] with t hφ hw
    rw [RCLike.inner_apply, hφ, hw, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofReal]
    set a := reGrad φ t; set b := imGrad φ t; set c := reGrad w t; set d := imGrad w t
    push_cast
    linear_combination -(b * d : ℂ) * Complex.I_sq
  have hre : (⟪grad1D U φ, grad1D U w⟫_ℂ).re = (complexGradInner φ w).re := by
    rw [L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    have heq : (∫ t in (U : Set ℝ), Complex.reCLM ⟪grad1D U φ t, grad1D U w t⟫_ℂ) =
        ∫ t in (U : Set ℝ), (reGrad φ t * reGrad w t + imGrad φ t * imGrad w t) := by
      refine integral_congr_ae (hpt.mono fun t ht ↦ ?_)
      change (⟪grad1D U φ t, grad1D U w t⟫_ℂ).re = _
      rw [ht]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hi1 : Integrable (fun t ↦ reGrad φ t * reGrad w t) (volume.restrict (U : Set ℝ)) :=
      (L2.integrable_inner (reGrad φ) (reGrad w)).congr
        (ae_of_all _ fun _ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    have hi2 : Integrable (fun t ↦ imGrad φ t * imGrad w t) (volume.restrict (U : Set ℝ)) :=
      (L2.integrable_inner (imGrad φ) (imGrad w)).congr
        (ae_of_all _ fun _ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [heq, integral_add hi1 hi2, re_complexGradInner, L2.inner_def, L2.inner_def]
    congr 1 <;> refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_) <;>
      (dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  have him : (⟪grad1D U φ, grad1D U w⟫_ℂ).im = (complexGradInner φ w).im := by
    rw [L2.inner_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    have heq : (∫ t in (U : Set ℝ), Complex.imCLM ⟪grad1D U φ t, grad1D U w t⟫_ℂ) =
        ∫ t in (U : Set ℝ), (reGrad φ t * imGrad w t - imGrad φ t * reGrad w t) := by
      refine integral_congr_ae (hpt.mono fun t ht ↦ ?_)
      change (⟪grad1D U φ t, grad1D U w t⟫_ℂ).im = _
      rw [ht]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have hi1 : Integrable (fun t ↦ reGrad φ t * imGrad w t) (volume.restrict (U : Set ℝ)) :=
      (L2.integrable_inner (reGrad φ) (imGrad w)).congr
        (ae_of_all _ fun _ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    have hi2 : Integrable (fun t ↦ imGrad φ t * reGrad w t) (volume.restrict (U : Set ℝ)) :=
      (L2.integrable_inner (imGrad φ) (reGrad w)).congr
        (ae_of_all _ fun _ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [heq, integral_sub hi1 hi2, im_complexGradInner, L2.inner_def, L2.inner_def]
    congr 1 <;> refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_) <;>
      (dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])
  exact Complex.ext hre him

private lemma re_inner_of_eq (a b c d : ℝ) {z w : ℂ}
    (hz : z = (a : ℂ) + Complex.I * (b : ℂ)) (hw : w = (c : ℂ) + Complex.I * (d : ℂ)) :
    (⟪z, w⟫_ℂ).re = a * c + b * d := by
  rw [RCLike.inner_apply, hz, hw, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

private lemma im_inner_of_eq (a b c d : ℝ) {z w : ℂ}
    (hz : z = (a : ℂ) + Complex.I * (b : ℂ)) (hw : w = (c : ℂ) + Complex.I * (d : ℂ)) :
    (⟪z, w⟫_ℂ).im = a * d - b * c := by
  rw [RCLike.inner_apply, hz, hw, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im]
  ring

private lemma coord_mul_integrable {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (p q : Lp (BoxE (n + 1)) 2 (μBox Ω)) (j : Fin (n + 1)) :
    Integrable (fun y ↦ p y j * q y j) (μBox Ω) := by
  refine (L2.integrable_inner ((projBox j).compLpL 2 (μBox Ω) p)
    ((projBox j).compLpL 2 (μBox Ω) q)).congr ?_
  filter_upwards [(projBox j).coeFn_compLpL p, (projBox j).coeFn_compLpL q] with y hp hq
  rw [hp, hq, RCLike.inner_apply, conj_trivial]; exact mul_comm _ _

private lemma sum_coord_integral_mul_eq {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (p q : Lp (BoxE (n + 1)) 2 (μBox Ω)) :
    (∑ j : Fin (n + 1), ∫ y, p y j * q y j ∂μBox Ω) = ⟪p, q⟫_ℝ := by
  rw [← integral_finsetSum Finset.univ fun j _ ↦ coord_mul_integrable Ω p q j, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma re_gradCoordComplex_inner {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ G : ComplexW12 volume (boxOpens Ω)) (Pj : Lp ℂ 2 (μBox Ω)) (j : Fin (n + 1))
    (hP_ae : ∀ᵐ y ∂μBox Ω, Pj y = (reGrad G y j : ℂ) + Complex.I * (imGrad G y j : ℂ)) :
    (⟪gradCoordComplex Ω φ j, Pj⟫_ℂ).re =
      ∫ y, (reGrad φ y j * reGrad G y j + imGrad φ y j * imGrad G y j) ∂μBox Ω := by
  have hint : Integrable (fun y ↦ ⟪gradCoordComplex Ω φ j y, Pj y⟫_ℂ) (μBox Ω) :=
    L2.integrable_inner _ _
  have heq : (∫ y, Complex.reCLM ⟪gradCoordComplex Ω φ j y, Pj y⟫_ℂ ∂μBox Ω) =
      ∫ y, (reGrad φ y j * reGrad G y j + imGrad φ y j * imGrad G y j) ∂μBox Ω := by
    refine integral_congr_ae
      ((coeFn_gradCoordComplex Ω φ j).and hP_ae |>.mono fun y ⟨h1, h2⟩ ↦ ?_)
    change (⟪gradCoordComplex Ω φ j y, Pj y⟫_ℂ).re = _
    exact re_inner_of_eq (reGrad φ y j) (imGrad φ y j) (reGrad G y j) (imGrad G y j) h1 h2
  rw [L2.inner_def, ← Complex.reCLM_apply]
  exact (Complex.reCLM.integral_comp_comm hint).symm.trans heq

private lemma im_gradCoordComplex_inner {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ G : ComplexW12 volume (boxOpens Ω)) (Pj : Lp ℂ 2 (μBox Ω)) (j : Fin (n + 1))
    (hP_ae : ∀ᵐ y ∂μBox Ω, Pj y = (reGrad G y j : ℂ) + Complex.I * (imGrad G y j : ℂ)) :
    (⟪gradCoordComplex Ω φ j, Pj⟫_ℂ).im =
      ∫ y, (reGrad φ y j * imGrad G y j - imGrad φ y j * reGrad G y j) ∂μBox Ω := by
  have hint : Integrable (fun y ↦ ⟪gradCoordComplex Ω φ j y, Pj y⟫_ℂ) (μBox Ω) :=
    L2.integrable_inner _ _
  have heq : (∫ y, Complex.imCLM ⟪gradCoordComplex Ω φ j y, Pj y⟫_ℂ ∂μBox Ω) =
      ∫ y, (reGrad φ y j * imGrad G y j - imGrad φ y j * reGrad G y j) ∂μBox Ω := by
    refine integral_congr_ae
      ((coeFn_gradCoordComplex Ω φ j).and hP_ae |>.mono fun y ⟨h1, h2⟩ ↦ ?_)
    change (⟪gradCoordComplex Ω φ j y, Pj y⟫_ℂ).im = _
    exact im_inner_of_eq (reGrad φ y j) (imGrad φ y j) (reGrad G y j) (imGrad G y j) h1 h2
  rw [L2.inner_def, ← Complex.imCLM_apply]
  exact (Complex.imCLM.integral_comp_comm hint).symm.trans heq

private lemma sum_inner_gradCoordComplex_eq_of_ae {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ G : ComplexW12 volume (boxOpens Ω)) (P : Fin (n + 1) → Lp ℂ 2 (μBox Ω))
    (hP_ae : ∀ j : Fin (n + 1), ∀ᵐ y ∂μBox Ω,
      P j y = (reGrad G y j : ℂ) + Complex.I * (imGrad G y j : ℂ)) :
    (∑ j : Fin (n + 1), ⟪gradCoordComplex Ω φ j, P j⟫_ℂ) = complexGradInner φ G := by
  have hre : (∑ j : Fin (n + 1), ⟪gradCoordComplex Ω φ j, P j⟫_ℂ).re =
      (complexGradInner φ G).re := by
    simp_rw [Complex.re_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ re_gradCoordComplex_inner Ω φ G (P j) j (hP_ae j)]
    have hsplit : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        ∫ y, (reGrad φ y j * reGrad G y j + imGrad φ y j * imGrad G y j) ∂μBox Ω =
          (∫ y, reGrad φ y j * reGrad G y j ∂μBox Ω) +
            ∫ y, imGrad φ y j * imGrad G y j ∂μBox Ω := fun j _ ↦
      integral_add (coord_mul_integrable Ω (reGrad φ) (reGrad G) j)
        (coord_mul_integrable Ω (imGrad φ) (imGrad G) j)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      sum_coord_integral_mul_eq Ω (reGrad φ) (reGrad G),
      sum_coord_integral_mul_eq Ω (imGrad φ) (imGrad G), re_complexGradInner]
  have him : (∑ j : Fin (n + 1), ⟪gradCoordComplex Ω φ j, P j⟫_ℂ).im =
      (complexGradInner φ G).im := by
    simp_rw [Complex.im_sum]
    rw [Finset.sum_congr rfl fun j _ ↦ im_gradCoordComplex_inner Ω φ G (P j) j (hP_ae j)]
    have hsplit : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        ∫ y, (reGrad φ y j * imGrad G y j - imGrad φ y j * reGrad G y j) ∂μBox Ω =
          (∫ y, reGrad φ y j * imGrad G y j ∂μBox Ω) -
            ∫ y, imGrad φ y j * reGrad G y j ∂μBox Ω := fun j _ ↦
      integral_sub (coord_mul_integrable Ω (reGrad φ) (imGrad G) j)
        (coord_mul_integrable Ω (imGrad φ) (reGrad G) j)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib,
      sum_coord_integral_mul_eq Ω (reGrad φ) (imGrad G),
      sum_coord_integral_mul_eq Ω (imGrad φ) (reGrad G), im_complexGradInner]
  exact Complex.ext hre him

private lemma sum_inner_gradCoordComplex_eq {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ : ComplexW12 volume (boxOpens Ω)) (g : ∀ i : Fin (n + 1), ComplexW12 volume (Ω i)) :
    (∑ j : Fin (n + 1), ⟪gradCoordComplex Ω φ j,
        prodCoordLp Ω (Function.update (fun i ↦ ComplexW12.toLp (g i)) j (grad1D (Ω j) (g j)))⟫_ℂ) =
      complexGradInner φ (prodCoordW12 Ω g) := by
  refine sum_inner_gradCoordComplex_eq_of_ae Ω φ (prodCoordW12 Ω g) _ fun j ↦ ?_
  filter_upwards [reGrad_prodCoordW12_ae Ω g j, imGrad_prodCoordW12_ae Ω g j] with y hr hi
  dsimp only [grad1D] at hr hi ⊢
  rw [hr, hi, mul_comm Complex.I]
  exact (Complex.re_add_im _).symm

private lemma integrable_coordDrift {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ) (v : Fin (n + 1) → ℝ → ℝ)
    (hv : ∀ j : Fin (n + 1), ContinuousOn (v j) (closure (Ω j : Set ℝ)))
    {φ : ComplexW12 volume (boxOpens Ω)} (hφ : IsBoundedSupportW12 (boxOpens Ω) φ)
    (w : Lp ℂ 2 (μBox Ω)) (j : Fin (n + 1)) :
    Integrable (fun y : BoxE (n + 1) ↦ (v j (y j) : ℂ) * (starRingEnd ℂ (toLp φ y) * w y))
      (μBox Ω) := by
  obtain ⟨R, _, hae⟩ := (isBoundedSupportW12_iff (boxOpens Ω) φ).mp hφ
  have hK := (isCompact_closedBall (0 : ℝ) R).inter_right (isClosed_closure (s := (Ω j : Set ℝ)))
  have hj_cont : ContinuousOn (v j) (closure (Ω j : Set ℝ)) := hv j
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (continuous_abs.comp_continuousOn
    (hj_cont.mono inter_subset_right))).isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hvm : AEStronglyMeasurable (fun y : BoxE (n + 1) ↦ (v j (y j) : ℂ) * toLp φ y) (μBox Ω) := by
    have hv_box :
        ContinuousOn (fun y : BoxE (n + 1) ↦ v j (y j)) (boxOpens Ω : Set (BoxE (n + 1))) :=
      (hj_cont.mono subset_closure).comp
        (EuclideanSpace.proj j : BoxE (n + 1) →L[ℝ] ℝ).continuous.continuousOn
        fun y hy ↦ (mem_boxOpens_iff.mp hy) j
    exact ((Complex.continuous_ofReal.comp_continuousOn hv_box).aestronglyMeasurable
      (boxOpens Ω).isOpen.measurableSet).mul (Lp.aestronglyMeasurable _)
  have hmem : MemLp (fun y : BoxE (n + 1) ↦ (v j (y j) : ℂ) * toLp φ y) 2 (μBox Ω) := by
    refine ((Lp.memLp (toLp φ)).const_smul M).of_le hvm ?_
    filter_upwards [hae, ae_restrict_mem (boxOpens Ω).isOpen.measurableSet] with y hy0 hyΩ
    rcases lt_or_ge ‖y‖ R with hlt | hge
    · have hyj_R : |y j| ≤ R := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le y j).trans hlt.le
      have hc : |(|v j (y j)|)| ≤ C :=
        mem_closedBall_zero_iff.mp (hC ⟨y j, ⟨mem_closedBall_zero_iff.mpr hyj_R,
          subset_closure ((mem_boxOpens_iff.mp hyΩ) j)⟩, rfl⟩)
      rw [abs_abs] at hc
      rw [Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
        Real.norm_of_nonneg hM]
      exact mul_le_mul_of_nonneg_right (hc.trans (le_max_left C 0)) (norm_nonneg _)
    · rw [hy0 hge, mul_zero, norm_zero]; positivity
  refine (L2.integrable_inner (hmem.toLp _) w).congr (hmem.coeFn_toLp.mono fun y hy ↦ ?_)
  change ⟪hmem.toLp _ y, w y⟫_ℂ = _; rw [hy, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring

private lemma prodCoordLp_update_insertCoord {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (u : ∀ k : Fin (n + 1), Lp ℂ 2 (volume.restrict (Ω k : Set ℝ)))
    (j : Fin (n + 1)) (w : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (t : ℝ) (y' : Fin n → ℝ) :
    (∏ k : Fin (n + 1), Function.update u j w k (insertCoord j t y' k)) =
      w t * ∏ i : Fin n, u (j.succAbove i) (y' i) := by
  rw [Fin.prod_univ_succAbove _ j, Function.update_self, insertCoord_apply_same j t y']
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Function.update_of_ne (Fin.succAbove_ne j i), insertCoord_apply_succAbove j t y' i]

private lemma prodCoordLp_insertCoord {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (u : ∀ k : Fin (n + 1), Lp ℂ 2 (volume.restrict (Ω k : Set ℝ)))
    (j : Fin (n + 1)) (t : ℝ) (y' : Fin n → ℝ) :
    (∏ k : Fin (n + 1), u k (insertCoord j t y' k)) =
      u j t * ∏ i : Fin n, u (j.succAbove i) (y' i) := by
  rw [Fin.prod_univ_succAbove _ j, insertCoord_apply_same j t y']
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [insertCoord_apply_succAbove j t y' i]

private lemma slice_lhs_integral_eq {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ : ComplexW12 volume (boxOpens Ω))
    (u : ∀ j : Fin (n + 1), Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (j : Fin (n + 1)) (w : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (y' : Fin n → ℝ) (φ₁ : ComplexW12 volume (Ω j))
    (hlhs : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      prodCoordLp Ω (Function.update u j w) (insertCoord j t y') =
        ∏ k : Fin (n + 1), Function.update u j w k (insertCoord j t y' k))
    (hφ₁_val : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      toLp φ₁ t = toLp φ (insertCoord j t y')) :
    (∫ t in (Ω j : Set ℝ),
      starRingEnd ℂ (toLp φ (insertCoord j t y')) *
        prodCoordLp Ω (Function.update u j w) (insertCoord j t y')) =
      ⟪toLp φ₁, w⟫_ℂ * ∏ i : Fin n, u (j.succAbove i) (y' i) := by
  rw [L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hlhs, hφ₁_val] with t hL hV
  rw [hL, prodCoordLp_update_insertCoord Ω u j w t y', ← hV, RCLike.inner_apply]
  ring

private lemma slice_gr_integral_eq {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ)
    (φ : ComplexW12 volume (boxOpens Ω))
    (u : ∀ j : Fin (n + 1), Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (g : ∀ j : Fin (n + 1), ComplexW12 volume (Ω j)) (hg : ∀ j, ComplexW12.toLp (g j) = u j)
    (j : Fin (n + 1)) (y' : Fin n → ℝ) (φ₁ : ComplexW12 volume (Ω j))
    (hP_s : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      prodCoordLp Ω (Function.update (fun i ↦ toLp (g i)) j (grad1D (Ω j) (g j)))
        (insertCoord j t y') =
      ∏ k : Fin (n + 1), Function.update (fun i ↦ toLp (g i)) j (grad1D (Ω j) (g j)) k
        (insertCoord j t y' k))
    (hg_s : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      gradCoordComplex Ω φ j (insertCoord j t y') =
        (reGrad φ (insertCoord j t y') j : ℂ) +
          Complex.I * (imGrad φ (insertCoord j t y') j : ℂ))
    (hφ₁_re : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      reGrad φ₁ t = reGrad φ (insertCoord j t y') j)
    (hφ₁_im : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      imGrad φ₁ t = imGrad φ (insertCoord j t y') j) :
    (∫ t in (Ω j : Set ℝ),
      starRingEnd ℂ (gradCoordComplex Ω φ j (insertCoord j t y')) *
        prodCoordLp Ω (Function.update (fun i ↦ toLp (g i)) j (grad1D (Ω j) (g j)))
          (insertCoord j t y')) =
      complexGradInner φ₁ (g j) * ∏ i : Fin n, u (j.succAbove i) (y' i) := by
  rw [← inner_grad1D_eq_complexGradInner (Ω j) φ₁ (g j), L2.inner_def, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hP_s, hg_s, hφ₁_re, hφ₁_im, coeFn_grad1D (Ω j) φ₁]
    with t hPt hgt hre_t him_t hg1_t
  rw [hPt, hgt, prodCoordLp_update_insertCoord Ω (fun i ↦ toLp (g i)) j
    (grad1D (Ω j) (g j)) t y']
  have htail : (∏ i : Fin n, toLp (g (j.succAbove i)) (y' i)) =
      ∏ i : Fin n, u (j.succAbove i) (y' i) :=
    Finset.prod_congr rfl fun i _ ↦ congrFun (congrArg
      (fun f : Lp ℂ 2 (volume.restrict (Ω (j.succAbove i) : Set ℝ)) ↦ (f : ℝ → ℂ))
      (hg (j.succAbove i))) (y' i)
  rw [htail, ← hre_t, ← him_t, ← hg1_t, RCLike.inner_apply]
  ring

private lemma slice_dr_integral_eq {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ) (v : ℝ → ℝ)
    (φ : ComplexW12 volume (boxOpens Ω))
    (u : ∀ j : Fin (n + 1), Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (j : Fin (n + 1)) (y' : Fin n → ℝ) (φ₁ : ComplexW12 volume (Ω j))
    (hu_s : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      prodCoordLp Ω u (insertCoord j t y') = ∏ k : Fin (n + 1), u k (insertCoord j t y' k))
    (hφ₁_val : ∀ᵐ t ∂volume.restrict (Ω j : Set ℝ),
      toLp φ₁ t = toLp φ (insertCoord j t y')) :
    (∫ t in (Ω j : Set ℝ),
      (v (insertCoord j t y' j) : ℂ) *
        (starRingEnd ℂ (toLp φ (insertCoord j t y')) * prodCoordLp Ω u (insertCoord j t y'))) =
      (∫ t in (Ω j : Set ℝ), (v t : ℂ) * (starRingEnd ℂ (toLp φ₁ t) * u j t)) *
        ∏ i : Fin n, u (j.succAbove i) (y' i) := by
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hu_s, hφ₁_val] with t hu_t hV
  rw [hu_t, prodCoordLp_insertCoord Ω u j t y', insertCoord_apply_same j t y', ← hV]
  ring

private lemma isShearNeumannPair_prodCoordLp_coord {n : ℕ} (Ω : Fin (n + 1) → Opens ℝ) (ν k : ℝ)
    {v : Fin (n + 1) → ℝ → ℝ} (hv : ∀ j : Fin (n + 1), ContinuousOn (v j) (closure (Ω j : Set ℝ)))
    (u : ∀ j : Fin (n + 1), Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (g : ∀ j : Fin (n + 1), ComplexW12 volume (Ω j)) (hg : ∀ j, ComplexW12.toLp (g j) = u j)
    {φ : ComplexW12 volume (boxOpens Ω)} (hφ : IsBoundedSupportW12 (boxOpens Ω) φ)
    (j : Fin (n + 1)) (w : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)))
    (hw : ∀ φ₁ : ComplexW12 volume (Ω j), IsBoundedSupportW12 (Ω j) φ₁ →
      ⟪ComplexW12.toLp φ₁, w⟫_ℂ = (ν : ℂ) * complexGradInner φ₁ (g j) +
        Complex.I * (k : ℂ) * ∫ y in (Ω j : Set ℝ),
          (v j y : ℂ) * (starRingEnd ℂ (ComplexW12.toLp φ₁ y) * u j y)) :
    ⟪toLp φ, prodCoordLp Ω (Function.update u j w)⟫_ℂ =
      (ν : ℂ) * ⟪gradCoordComplex Ω φ j,
        prodCoordLp Ω (Function.update (fun i ↦ toLp (g i)) j (grad1D (Ω j) (g j)))⟫_ℂ +
        Complex.I * (k : ℂ) * ∫ y in (boxOpens Ω : Set (BoxE (n + 1))),
          (v j (y j) : ℂ) * (starRingEnd ℂ (toLp φ y) * prodCoordLp Ω u y) := by
  let μ_j := volume.restrict (Ω j : Set ℝ)
  let ν_j := Measure.pi fun i : Fin n ↦ volume.restrict (Ω (j.succAbove i) : Set ℝ)
  have hmp := measurePreserving_splitMeasEquiv_boxOpens Ω j
  let P := prodCoordLp Ω (Function.update (fun i ↦ toLp (g i)) j (grad1D (Ω j) (g j)))
  let F_lhs : BoxE (n + 1) → ℂ := fun y ↦
    starRingEnd ℂ (toLp φ y) * prodCoordLp Ω (Function.update u j w) y
  let F_gr : BoxE (n + 1) → ℂ := fun y ↦ starRingEnd ℂ (gradCoordComplex Ω φ j y) * P y
  let F_dr : BoxE (n + 1) → ℂ := fun y ↦
    (v j (y j) : ℂ) * (starRingEnd ℂ (toLp φ y) * prodCoordLp Ω u y)
  have hint_lhs₀ : Integrable
      (fun y ↦ ⟪toLp φ y, prodCoordLp Ω (Function.update u j w) y⟫_ℂ) (μBox Ω) :=
    L2.integrable_inner _ _
  have hint_lhs_box : Integrable F_lhs (μBox Ω) :=
    hint_lhs₀.congr (ae_of_all _ fun _ ↦ (RCLike.inner_apply _ _).trans (mul_comm _ _))
  have hint_lhs : Integrable (fun x ↦ F_lhs (splitMeasEquiv j x)) (μ_j.prod ν_j) :=
    (hmp.integrable_comp_emb (splitMeasEquiv j).measurableEmbedding).mpr hint_lhs_box
  have hint_gr₀ : Integrable (fun y ↦ ⟪gradCoordComplex Ω φ j y, P y⟫_ℂ) (μBox Ω) :=
    L2.integrable_inner _ _
  have hint_gr_box : Integrable F_gr (μBox Ω) :=
    hint_gr₀.congr (ae_of_all _ fun _ ↦ (RCLike.inner_apply _ _).trans (mul_comm _ _))
  have hint_gr : Integrable (fun x ↦ F_gr (splitMeasEquiv j x)) (μ_j.prod ν_j) :=
    (hmp.integrable_comp_emb (splitMeasEquiv j).measurableEmbedding).mpr hint_gr_box
  have hint_dr : Integrable (fun x ↦ F_dr (splitMeasEquiv j x)) (μ_j.prod ν_j) :=
    (hmp.integrable_comp_emb (splitMeasEquiv j).measurableEmbedding).mpr
      (integrable_coordDrift Ω v hv hφ (prodCoordLp Ω u) j)
  have hs_lhs := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_prodCoordLp Ω (Function.update u j w))
  have hs_u := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_prodCoordLp Ω u)
  have hs_P := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.ae_eq_comp
      (coeFn_prodCoordLp Ω (Function.update (fun i ↦ toLp (g i)) j (grad1D (Ω j) (g j))))
  have hs_g := ae_ae_snd_of_ae_prod <|
    hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_gradCoordComplex Ω φ j)
  have hs_slice := ae_exists_complexW12_slice_of_isBoundedSupportW12 Ω j hφ
  have hfib : ∀ᵐ y' ∂ν_j,
      (∫ t, F_lhs (splitMeasEquiv j (t, y')) ∂μ_j) =
        (ν : ℂ) * (∫ t, F_gr (splitMeasEquiv j (t, y')) ∂μ_j) +
          Complex.I * (k : ℂ) * (∫ t, F_dr (splitMeasEquiv j (t, y')) ∂μ_j) := by
    filter_upwards [hs_lhs, hs_u, hs_P, hs_g, hs_slice]
      with y' hlhs hu_s hP_s hg_s ⟨φ₁, hφ₁_bnd, hφ₁_val, hφ₁_re, hφ₁_im⟩
    have hins_eq : ∀ t : ℝ,
        WithLp.toLp 2 (Fin.insertNth (α := fun _ : Fin (n + 1) ↦ ℝ) j t y') =
          insertCoord j t y' := fun _ ↦ rfl
    simp_rw [hins_eq] at hφ₁_val hφ₁_re hφ₁_im
    have h1 := slice_lhs_integral_eq Ω φ u j w y' φ₁ hlhs hφ₁_val
    have h2 := slice_gr_integral_eq Ω φ u g hg j y' φ₁ hP_s hg_s hφ₁_re hφ₁_im
    have h3 := slice_dr_integral_eq Ω (v j) φ u j y' φ₁ hu_s hφ₁_val
    dsimp only [F_lhs, F_gr, F_dr, P]
    simp_rw [splitMeasEquiv_apply]
    change (∫ t in (Ω j : Set ℝ), _) = (ν : ℂ) * (∫ t in (Ω j : Set ℝ), _) +
      Complex.I * (k : ℂ) * (∫ t in (Ω j : Set ℝ), _)
    rw [h1, h2, h3, hw φ₁ hφ₁_bnd]
    ring
  have hL : ⟪toLp φ, prodCoordLp Ω (Function.update u j w)⟫_ℂ =
      ∫ y', ∫ t, F_lhs (splitMeasEquiv j (t, y')) ∂μ_j ∂ν_j := by
    have h1 : ⟪toLp φ, prodCoordLp Ω (Function.update u j w)⟫_ℂ = ∫ y, F_lhs y ∂μBox Ω := by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ (RCLike.inner_apply _ _).trans (mul_comm _ _))
    rw [h1, ← hmp.integral_comp (splitMeasEquiv j).measurableEmbedding F_lhs,
      integral_prod_symm _ hint_lhs]
  have hG : ⟪gradCoordComplex Ω φ j, P⟫_ℂ =
      ∫ y', ∫ t, F_gr (splitMeasEquiv j (t, y')) ∂μ_j ∂ν_j := by
    have h1 : ⟪gradCoordComplex Ω φ j, P⟫_ℂ = ∫ y, F_gr y ∂μBox Ω := by
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ (RCLike.inner_apply _ _).trans (mul_comm _ _))
    rw [h1, ← hmp.integral_comp (splitMeasEquiv j).measurableEmbedding F_gr,
      integral_prod_symm _ hint_gr]
  have hD : (∫ y in (boxOpens Ω : Set (BoxE (n + 1))), F_dr y) =
      ∫ y', ∫ t, F_dr (splitMeasEquiv j (t, y')) ∂μ_j ∂ν_j := by
    rw [← hmp.integral_comp (splitMeasEquiv j).measurableEmbedding F_dr,
      integral_prod_symm _ hint_dr]
  change _ = (ν : ℂ) * ⟪gradCoordComplex Ω φ j, P⟫_ℂ + _
  rw [hL, hG, hD, ← integral_const_mul (ν : ℂ), ← integral_const_mul (Complex.I * (k : ℂ)),
    ← integral_add (hint_gr.integral_prod_right.const_mul (ν : ℂ))
      (hint_dr.integral_prod_right.const_mul (Complex.I * (k : ℂ)))]
  exact integral_congr_ae hfib

private lemma isShearNeumannPair_prodCoordLp {d : ℕ} (Ω : Fin d → Opens ℝ) (ν k : ℝ)
    {v : Fin d → ℝ → ℝ} (hv : ∀ j : Fin d, ContinuousOn (v j) (closure (Ω j : Set ℝ)))
    {u : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))}
    (hu : ∀ j : Fin d, u j ∈ (shearNeumannOperator (Ω j) ν k (hv j)).domain) :
    IsShearNeumannPair (boxOpens Ω) ν k (separableProfile v) (prodCoordLp Ω u)
      (∑ j : Fin d, prodCoordLp Ω (Function.update u j
        (shearNeumannOperator (Ω j) ν k (hv j) ⟨u j, hu j⟩))) := by
  rcases d with _ | n
  · rw [isShearNeumannPair_def]
    refine ⟨prodCoordW12 Ω fun j ↦ j.elim0, ?_, fun φ _ ↦ ?_⟩
    · rw [toLp_prodCoordW12]; congr 1; funext j; exact j.elim0
    · have hre0 : reGrad (prodCoordW12 Ω fun j ↦ j.elim0) = 0 := Lp.ext <| by
        filter_upwards [Lp.coeFn_zero (BoxE 0) 2 (μBox Ω)] with y hy
        rw [hy, Pi.zero_apply]; ext j; exact j.elim0
      have him0 : imGrad (prodCoordW12 Ω fun j ↦ j.elim0) = 0 := Lp.ext <| by
        filter_upwards [Lp.coeFn_zero (BoxE 0) 2 (μBox Ω)] with y hy
        rw [hy, Pi.zero_apply]; ext j; exact j.elim0
      have hcg0 : complexGradInner φ (prodCoordW12 Ω fun j ↦ j.elim0) = 0 := by
        apply Complex.ext
        · rw [re_complexGradInner, hre0, him0, inner_zero_right, inner_zero_right, add_zero,
            Complex.zero_re]
        · rw [im_complexGradInner, hre0, him0, inner_zero_right, inner_zero_right, sub_zero,
            Complex.zero_im]
      simp [hcg0]
  have h1d : ∀ j : Fin (n + 1),
      ∃ g_j : ComplexW12 volume (Ω j), ComplexW12.toLp g_j = u j ∧
        ∀ φ : ComplexW12 volume (Ω j), IsBoundedSupportW12 (Ω j) φ →
          ⟪ComplexW12.toLp φ, shearNeumannOperator (Ω j) ν k (hv j) ⟨u j, hu j⟩⟫_ℂ =
            (ν : ℂ) * complexGradInner φ g_j + Complex.I * (k : ℂ) *
              ∫ y in (Ω j : Set ℝ),
                (v j y : ℂ) * (starRingEnd ℂ (ComplexW12.toLp φ y) * u j y) :=
    fun j ↦ (isShearNeumannPair_def _ _ _ _ _ _).mp
      (isShearNeumannPair_shearNeumannOperator (hv j) ⟨u j, hu j⟩)
  choose g hg hpair using h1d
  rw [isShearNeumannPair_def]
  refine ⟨prodCoordW12 Ω g, ?_, fun φ hφ ↦ ?_⟩
  · rw [toLp_prodCoordW12]; congr 1; funext j; exact hg j
  have hterm : ∀ j : Fin (n + 1),
      ⟪toLp φ, prodCoordLp Ω (Function.update u j
        (shearNeumannOperator (Ω j) ν k (hv j) ⟨u j, hu j⟩))⟫_ℂ =
        (ν : ℂ) * ⟪gradCoordComplex Ω φ j,
          prodCoordLp Ω (Function.update (fun i ↦ toLp (g i)) j (grad1D (Ω j) (g j)))⟫_ℂ +
          Complex.I * (k : ℂ) * ∫ y in (boxOpens Ω : Set (BoxE (n + 1))),
            (v j (y j) : ℂ) * (starRingEnd ℂ (toLp φ y) * prodCoordLp Ω u y) := fun j ↦
    isShearNeumannPair_prodCoordLp_coord Ω ν k hv u g hg hφ j _ (hpair j)
  rw [inner_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_inner_gradCoordComplex_eq]
  congr 2
  rw [← integral_finsetSum Finset.univ fun j _ ↦
    integrable_coordDrift Ω v hv hφ (prodCoordLp Ω u) j]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul]; simp [separableProfile_apply]

/-- Rank-1 coordinate products `prodCoordLp Ω u` of domain elements `u j ∈ D(H_{ν,k,j})` belong
to the domain of the higher-dimensional Neumann shear operator on `boxOpens Ω`. -/
theorem prodCoordLp_mem_shearNeumannOperator_domain {d : ℕ} (Ω : Fin d → Opens ℝ) (ν k : ℝ)
    {v : Fin d → ℝ → ℝ} (hv : ∀ j : Fin d, ContinuousOn (v j) (closure (Ω j : Set ℝ)))
    {u : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))}
    (hu : ∀ j : Fin d, u j ∈ (shearNeumannOperator (Ω j) ν k (hv j)).domain) :
    prodCoordLp Ω u ∈
      (shearNeumannOperator (boxOpens Ω) ν k (continuousOn_separableProfile hv)).domain :=
  (mem_shearNeumannOperator_domain_iff (continuousOn_separableProfile hv)).mpr
    ⟨_, isShearNeumannPair_prodCoordLp Ω ν k hv hu⟩

/-- Sum-of-coordinates action of `shearNeumannOperator` on rank-1 tensor products
(`lines 2164–2169`): `H_{ν,k} (∏_j u_j) = ∑_j (u₁ ⊗ ⋯ ⊗ H_{ν,k,j} u_j ⊗ ⋯ ⊗ u_d)`. -/
theorem shearNeumannOperator_prodCoordLp {d : ℕ} (Ω : Fin d → Opens ℝ) (ν k : ℝ)
    {v : Fin d → ℝ → ℝ} (hv : ∀ j : Fin d, ContinuousOn (v j) (closure (Ω j : Set ℝ)))
    {u : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))}
    (hu : ∀ j : Fin d, u j ∈ (shearNeumannOperator (Ω j) ν k (hv j)).domain) :
    shearNeumannOperator (boxOpens Ω) ν k (continuousOn_separableProfile hv)
        ⟨prodCoordLp Ω u, prodCoordLp_mem_shearNeumannOperator_domain Ω ν k hv hu⟩ =
      ∑ j : Fin d, prodCoordLp Ω (Function.update u j
        (shearNeumannOperator (Ω j) ν k (hv j) ⟨u j, hu j⟩)) :=
  (shearNeumannOperator_apply_iff (continuousOn_separableProfile hv)
    ⟨prodCoordLp Ω u, prodCoordLp_mem_shearNeumannOperator_domain Ω ν k hv hu⟩ _).mpr
      (isShearNeumannPair_prodCoordLp Ω ν k hv hu)

private lemma linearPMap_apply_of_eq {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [Module 𝕜 X]
    {A B : X →ₗ.[𝕜] X} (h : A = B) (v : X) (hv : v ∈ A.domain) :
    A ⟨v, hv⟩ = B ⟨v, h ▸ hv⟩ := by
  subst h; rfl

/-- Semigroup factorization `\eqref{gkt}` (`lines 2170–2178`): for any separable shear profile
`separableProfile v` on `boxOpens Ω`, the `d`-dimensional Neumann shear semigroup equals the
commuting coordinate product contraction semigroup `productContractionSemigroup`. -/
theorem shearSemigroup_boxOpens_eq_productContractionSemigroup {d : ℕ} (Ω : Fin d → Opens ℝ)
    {ν : ℝ} (hν : 0 < ν) (k : ℝ) {v : Fin d → ℝ → ℝ}
    (hv : ∀ j : Fin d, ContinuousOn (v j) (closure (Ω j : Set ℝ))) :
    shearSemigroup (boxOpens Ω) hν k (continuousOn_separableProfile hv) =
      productContractionSemigroup Ω
        (fun j ↦ shearSemigroup (Ω j) hν k (hv j))
        (fun j t c x ↦ (shearSemigroup_isComplexLinear (Ω j) hν k (hv j)).map_smul t c x) := by
  let S_coord : ∀ j : Fin d, ContractionSemigroup (Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) :=
    fun j ↦ shearSemigroup (Ω j) hν k (hv j)
  let hlin : ∀ (j : Fin d) (t : ℝ≥0) (c : ℂ) (x : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))),
      S_coord j t (c • x) = c • S_coord j t x :=
    fun j t c x ↦ (shearSemigroup_isComplexLinear (Ω j) hν k (hv j)).map_smul t c x
  let S_prod := productContractionSemigroup Ω S_coord hlin
  let S_box := shearSemigroup (boxOpens Ω) hν k (continuousOn_separableProfile hv)
  let H_j (j : Fin d) := shearNeumannOperator (Ω j) ν k (hv j)
  let H_box := shearNeumannOperator (boxOpens Ω) ν k (continuousOn_separableProfile hv)
  have hdom_iff : ∀ (j : Fin d) (x : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))),
      x ∈ (S_coord j).toStronglyContinuousSemigroup.domain ↔ x ∈ (H_j j).domain := by
    intro j x
    rw [← StronglyContinuousSemigroup.generator_domain, shearSemigroup_generator]
    exact LinearPMap.mem_restrictScalars_domain ℝ (-H_j j)
  have hrank1_eq : ∀ (f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))),
      (∀ j : Fin d, f j ∈ (H_j j).domain) → ∀ (t : ℝ), 0 ≤ t →
        S_prod.toStronglyContinuousSemigroup.realOperator t (prodCoordLp Ω f) =
          S_box.toStronglyContinuousSemigroup.realOperator t (prodCoordLp Ω f) := by
    intro f hf t ht
    have hf_S : ∀ j : Fin d, f j ∈ (S_coord j).toStronglyContinuousSemigroup.domain :=
      fun j ↦ (hdom_iff j _).mpr (hf j)
    have hsol_prod := S_prod.toStronglyContinuousSemigroup.isClassicalSolution_realOperator
      ⟨prodCoordLp Ω f, prodCoordLp_mem_productContractionSemigroup_domain Ω S_coord hlin hf_S⟩
    obtain ⟨h0, u', hu'_cont, hderiv⟩ := isClassicalSolution_iff.mp hsol_prod
    have hsol_box : IsClassicalSolution S_box.toStronglyContinuousSemigroup.generator
        (prodCoordLp Ω f)
        (fun s ↦ S_prod.toStronglyContinuousSemigroup.realOperator s (prodCoordLp Ω f)) := by
      refine isClassicalSolution_iff.mpr ⟨h0, u', hu'_cont, fun s hs ↦ ?_⟩
      obtain ⟨hus_prod, hd_s, hu'_s⟩ := hderiv s hs
      let g_s : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)) :=
        fun j ↦ (S_coord j).toStronglyContinuousSemigroup.realOperator s (f j)
      have hgs_dom : ∀ j : Fin d, g_s j ∈ (H_j j).domain := fun j ↦ by
        rw [← hdom_iff j, ← StronglyContinuousSemigroup.generator_domain]
        exact ((S_coord j).toStronglyContinuousSemigroup.isClassicalSolution_realOperator
          ⟨f j, hf_S j⟩).mem_domain hs
      have hus_eq : S_prod.toStronglyContinuousSemigroup.realOperator s (prodCoordLp Ω f) =
          prodCoordLp Ω g_s :=
        productContractionSemigroup_realOperator_prodCoordLp Ω S_coord hlin s f
      have hus_box : S_prod.toStronglyContinuousSemigroup.realOperator s (prodCoordLp Ω f) ∈
          S_box.toStronglyContinuousSemigroup.generator.domain := by
        rw [hus_eq, shearSemigroup_generator]
        exact (LinearPMap.mem_restrictScalars_domain ℝ (-H_box)).mpr
          (prodCoordLp_mem_shearNeumannOperator_domain Ω ν k hv hgs_dom)
      refine ⟨hus_box, hd_s, ?_⟩
      rw [hu'_s]
      have hgen_prod : S_prod.toStronglyContinuousSemigroup.generator
          ⟨S_prod.toStronglyContinuousSemigroup.realOperator s (prodCoordLp Ω f), hus_prod⟩ =
          ∑ j : Fin d, prodCoordLp Ω (Function.update g_s j
            ((S_coord j).toStronglyContinuousSemigroup.generator
              ⟨g_s j, (S_coord j).toStronglyContinuousSemigroup.generator_domain.symm ▸
                ((hdom_iff j _).mpr (hgs_dom j))⟩)) := by
        have htmp := productContractionSemigroup_generator_prodCoordLp Ω S_coord hlin
          (fun j ↦ (hdom_iff j _).mpr (hgs_dom j))
        exact (congrArg S_prod.toStronglyContinuousSemigroup.generator
          (Subtype.ext hus_eq)).trans htmp
      have hcoord_gen (j : Fin d) :
          (S_coord j).toStronglyContinuousSemigroup.generator
            ⟨g_s j, (S_coord j).toStronglyContinuousSemigroup.generator_domain.symm ▸
              ((hdom_iff j _).mpr (hgs_dom j))⟩ = -H_j j ⟨g_s j, hgs_dom j⟩ := by
        have hgj := shearSemigroup_generator (Ω j) hν k (hv j)
        rw [linearPMap_apply_of_eq hgj]
        exact (LinearPMap.restrictScalars_apply ℝ (-H_j j) _).trans (LinearPMap.neg_apply (H_j j) _)
      have hgen_box : S_box.toStronglyContinuousSemigroup.generator
          ⟨S_prod.toStronglyContinuousSemigroup.realOperator s (prodCoordLp Ω f), hus_box⟩ =
          -(∑ j : Fin d, prodCoordLp Ω (Function.update g_s j (H_j j ⟨g_s j, hgs_dom j⟩))) := by
        have hsb := shearSemigroup_generator (boxOpens Ω) hν k (continuousOn_separableProfile hv)
        have hbox_eq : S_box.toStronglyContinuousSemigroup.generator
            ⟨S_prod.toStronglyContinuousSemigroup.realOperator s (prodCoordLp Ω f), hus_box⟩ =
            -H_box ⟨prodCoordLp Ω g_s,
              prodCoordLp_mem_shearNeumannOperator_domain Ω ν k hv hgs_dom⟩ := by
          rw [linearPMap_apply_of_eq hsb, LinearPMap.restrictScalars_apply, LinearPMap.neg_apply]
          congr 1
          exact congrArg H_box (Subtype.ext hus_eq)
        rw [hbox_eq, shearNeumannOperator_prodCoordLp Ω ν k hv hgs_dom]
      rw [hgen_prod, hgen_box, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcoord_gen j]
      have hneg := map_neg (prodCoordUpdateCLM Ω g_s j) (H_j j ⟨g_s j, hgs_dom j⟩)
      simpa only [prodCoordUpdateCLM_apply] using hneg
    exact hsol_box.eq_realOperator ht
  refine ContractionSemigroup.ext fun t ↦ ?_
  have hdense := dense_span_prodCoordLp_of_dense Ω (D := fun j ↦ ((H_j j).domain : Set _))
    (fun j ↦ dense_shearNeumannOperator_domain (Ω j) hν k (hv j))
  let Gen := Submodule.span ℂ
    { u | ∃ f : ∀ j : Fin d, Lp ℂ 2 (volume.restrict (Ω j : Set ℝ)),
      (∀ j : Fin d, f j ∈ ((H_j j).domain : Set _)) ∧ prodCoordLp Ω f = u }
  have heq_Gen : ∀ u ∈ (Gen : Set _), S_box t u = S_prod t u := fun u hu ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun c x _ hx ↦ by
        dsimp only [S_box, S_prod] at hx ⊢
        have h1 : (shearSemigroup (boxOpens Ω) hν k (continuousOn_separableProfile hv)) t (c • x) =
            c • (shearSemigroup (boxOpens Ω) hν k (continuousOn_separableProfile hv)) t x :=
          (shearSemigroup_isComplexLinear (boxOpens Ω) hν k
            (continuousOn_separableProfile hv)).map_smul t c x
        rw [h1, productContractionSemigroup_isComplexLinear Ω S_coord hlin t c x, hx]) hu
    rintro _ ⟨f, hf, rfl⟩
    have hreal := (hrank1_eq f hf (t : ℝ) t.2).symm
    simpa only [StronglyContinuousSemigroup.realOperator_coe,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using hreal
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hu_cl : u ∈ closure (Gen : Set _) := by
    dsimp only [Gen]
    rw [hdense.closure_eq]
    trivial
  exact closure_minimal (fun w hw ↦ heq_Gen w hw)
    (isClosed_eq (S_box t).continuous (S_prod t).continuous) hu_cl

/-! ### Section 3: Theorem 1.2 and mixed 2D witness -/

/-- General `d ≥ 1` enhanced-dissipation and Taylor-dispersion decay estimate for `shearSemigroup`
on separable shear profiles over `boxOpens Ω` of admissible 1D factors
(`IsCrossSectionFactor1D`). -/
theorem exists_decay_shearSemigroup_boxOpens {d : ℕ} (hd : 1 ≤ d)
    {Ω : Fin d → Opens ℝ} (hΩ : ∀ j : Fin d, IsCrossSectionFactor1D (Ω j))
    {m : Fin d → ℕ} {v : Fin d → ℝ → ℝ}
    (hv : ∀ j : Fin d, HasNonvanishingDerivUpTo (m j) (v j) (closure (Ω j : Set ℝ)))
    (hinf : ∀ j : Fin d, IsUnboundedCrossSection1D (Ω j) → IsNondegenerateAtInfinity (v j) (Ω j)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (g₀ : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))))
        ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup (boxOpens Ω) hν k
            (continuousOn_separableProfile fun j ↦ (hv j).continuousOn)
            ).toStronglyContinuousSemigroup.realOperator t g₀‖ ≤
          C * Real.exp (-c * (∑ j : Fin d, dissipationRate (m j) ν k) * t) * ‖g₀‖ := by
  have h1d : ∀ j : Fin d, ∃ C₁ c₂ : ℝ, 0 < C₁ ∧ 0 < c₂ ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (x : Lp ℂ 2 (volume.restrict (Ω j : Set ℝ))) ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup (Ω j) hν k (hv j).continuousOn
            ).toStronglyContinuousSemigroup.realOperator t x‖ ≤
          C₁ * Real.exp (-c₂ * dissipationRate (m j) ν k * t) * ‖x‖ :=
    fun j ↦ exists_decay_shearSemigroup_factor1D (hΩ j) (hv j) (hinf j)
  choose C₁ c₂ hC₁ hc₂ hdecay using h1d
  obtain ⟨C, hC, c, hc, hprod⟩ :=
    norm_productContractionSemigroup_realOperator_apply_le hd Ω hC₁ hc₂
  refine ⟨C, c, hC, hc, fun ν k hν hk g₀ t ht ↦ ?_⟩
  rw [shearSemigroup_boxOpens_eq_productContractionSemigroup Ω hν k (fun j ↦ (hv j).continuousOn)]
  exact hprod (fun j ↦ shearSemigroup (Ω j) hν k (hv j).continuousOn)
    (fun j s z x ↦ (shearSemigroup_isComplexLinear (Ω j) hν k (hv j).continuousOn).map_smul s z x)
    (fun j ↦ (dissipationRate_pos (m j) hν hk).le)
    (fun j s hs x ↦ hdecay j hν hk x hs) ht g₀

/-- **Theorem 1.2 (`\label{thm:higher-d}`, `lines 336–375`, `2161–2227`)**: Higher-dimensional
enhanced dissipation and Taylor dispersion for separable shear flows `v(y) = ∑_{j=1}^d v_j(y_j)`
(`d ≥ 2`) on product cross-sections `Ω = ∏_{j=1}^d Ω_j` of unbounded and bounded 1D factors. -/
theorem exists_decay_shearSemigroup_higherD {d : ℕ} (hd : 2 ≤ d)
    {Ω : Fin d → Opens ℝ} (hΩ : ∀ j : Fin d, IsCrossSectionFactor1D (Ω j))
    {m : Fin d → ℕ} {v : Fin d → ℝ → ℝ}
    (hv : ∀ j : Fin d, HasNonvanishingDerivUpTo (m j) (v j) (closure (Ω j : Set ℝ)))
    (hinf : ∀ j : Fin d, IsUnboundedCrossSection1D (Ω j) → IsNondegenerateAtInfinity (v j) (Ω j)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (g₀ : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))))
        ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup (boxOpens Ω) hν k
            (continuousOn_separableProfile fun j ↦ (hv j).continuousOn)
            ).toStronglyContinuousSemigroup.realOperator t g₀‖ ≤
          C * Real.exp (-c * (∑ j : Fin d, dissipationRate (m j) ν k) * t) * ‖g₀‖ :=
  exists_decay_shearSemigroup_boxOpens (by omega) hΩ hv hinf

/-- Full horizontal Fourier mode decay (`\eqref{eq:feq2}`–`\eqref{eq:geq}`) in higher dimension
`d ≥ 2`, combining the cross-sectional rate `c * ∑_j λ_{ν,k,j}` with horizontal diffusion
`ν k²`. -/
theorem exists_decay_fullModeShearSemigroup_higherD {d : ℕ} (hd : 2 ≤ d)
    {Ω : Fin d → Opens ℝ} (hΩ : ∀ j : Fin d, IsCrossSectionFactor1D (Ω j))
    {m : Fin d → ℕ} {v : Fin d → ℝ → ℝ}
    (hv : ∀ j : Fin d, HasNonvanishingDerivUpTo (m j) (v j) (closure (Ω j : Set ℝ)))
    (hinf : ∀ j : Fin d, IsUnboundedCrossSection1D (Ω j) → IsNondegenerateAtInfinity (v j) (Ω j)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (f₀ : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin d)))))
        ⦃t : ℝ⦄, 0 ≤ t →
        ‖(fullModeShearSemigroup (boxOpens Ω) hν k
            (continuousOn_separableProfile fun j ↦ (hv j).continuousOn)
            ).realOperator t f₀‖ ≤
          C * Real.exp (-(ν * k ^ 2 + c * ∑ j : Fin d, dissipationRate (m j) ν k) * t) * ‖f₀‖ := by
  obtain ⟨C, c, hC, hc, hdec⟩ := exists_decay_shearSemigroup_higherD hd hΩ hv hinf
  refine ⟨C, c, hC, hc, fun ν k hν hk f₀ t ht ↦ ?_⟩
  rw [fullModeShearSemigroup_realOperator_eq (boxOpens Ω) hν k
    (continuousOn_separableProfile fun j ↦ (hv j).continuousOn) ht f₀,
    norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc Real.exp (-ν * k ^ 2 * t) *
        ‖(shearSemigroup (boxOpens Ω) hν k
          (continuousOn_separableProfile fun j ↦ (hv j).continuousOn)
          ).toStronglyContinuousSemigroup.realOperator t f₀‖
      ≤ Real.exp (-ν * k ^ 2 * t) *
          (C * Real.exp (-c * (∑ j : Fin d, dissipationRate (m j) ν k) * t) * ‖f₀‖) :=
        mul_le_mul_of_nonneg_left (hdec hν hk f₀ ht) (Real.exp_nonneg _)
    _ = C * Real.exp (-(ν * k ^ 2 + c * ∑ j : Fin d, dissipationRate (m j) ν k) * t) * ‖f₀‖ := by
        rw [show -(ν * k ^ 2 + c * ∑ j : Fin d, dissipationRate (m j) ν k) * t =
          (-ν * k ^ 2 * t) + (-c * (∑ j : Fin d, dissipationRate (m j) ν k) * t) by ring,
          Real.exp_add]
        ring

private lemma hasNonvanishingDerivUpTo_sq_unitInterval :
    HasNonvanishingDerivUpTo 2 (fun y : ℝ ↦ y ^ 2)
      (closure ((⟨Set.Ioo 0 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := by
  have h01 : (0 : ℝ) < 1 := zero_lt_one
  change HasNonvanishingDerivUpTo 2 (fun y : ℝ ↦ y ^ 2) (closure (Set.Ioo 0 1))
  rw [closure_Ioo h01.ne, hasNonvanishingDerivUpTo_iff]
  refine ⟨by decide, (contDiff_id.pow 2).contDiffOn, fun y hy ↦ ?_⟩
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) y = 2 := by
    have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
      ext t; exact ((hasDerivAt_id' t).pow 2).deriv.trans (by ring)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact ((hasDerivAt_id' y).const_mul 2).deriv.trans (by ring)
  have hid : iteratedDerivWithin 2 (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) y = 2 := by
    rw [show (fun t : ℝ ↦ t ^ 2) = fun x : ℝ ↦ (id x) ^ 2 from rfl,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc h01)
        ((contDiff_id.pow 2).contDiffAt) hy]
    exact hd2
  have hpos : (0 : ℝ) < |iteratedDerivWithin 2 (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) y| := by
    rw [hid]; norm_num
  exact lt_of_lt_of_le hpos (Finset.single_le_sum
    (f := fun j ↦ |iteratedDerivWithin j (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) y|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_Icc.mpr ⟨by decide, le_rfl⟩))

private lemma not_isUnboundedCrossSection1D_unitInterval :
    ¬ IsUnboundedCrossSection1D ⟨Set.Ioo 0 1, isOpen_Ioo⟩ := by
  intro h
  rw [isUnboundedCrossSection1D_iff] at h
  rcases h with htop | ⟨L₁, hL₁⟩ | ⟨L₂, hL₂⟩
  · have hmem : (2 : ℝ) ∈ ((⊤ : Opens ℝ) : Set ℝ) := trivial
    rw [← htop] at hmem; norm_num at hmem
  · have hmem : min (-1) (L₁ - 1) ∈ (⟨Set.Iio L₁, isOpen_Iio⟩ : Opens ℝ) :=
      show min (-1) (L₁ - 1) < L₁ from lt_of_le_of_lt (min_le_right _ _) (sub_one_lt L₁)
    rw [← hL₁] at hmem
    have hlt : 0 < min (-1) (L₁ - 1) := hmem.1
    linarith [min_le_left (-1 : ℝ) (L₁ - 1)]
  · have hmem : max 2 (L₂ + 1) ∈ (⟨Set.Ioi L₂, isOpen_Ioi⟩ : Opens ℝ) :=
      show L₂ < max 2 (L₂ + 1) from lt_of_lt_of_le (lt_add_one L₂) (le_max_right _ _)
    rw [← hL₂] at hmem
    have hlt : max 2 (L₂ + 1) < 1 := hmem.2
    linarith [le_max_left (2 : ℝ) (L₂ + 1)]

/-- Concrete mixed two-dimensional specialization of Theorem 1.2 on `Ω = ℝ × (0, 1)` with
separable shear flow `v(y₁, y₂) = y₁³ + y₂²` (`m = (3, 2)`), verifying joint satisfiability of
mixed unbounded and bounded cross-section factors. -/
theorem exists_decay_shearSemigroup_mixed2D :
    let Ω : Fin 2 → Opens ℝ := ![⊤, ⟨Set.Ioo 0 1, isOpen_Ioo⟩]
    let v : Fin 2 → ℝ → ℝ := ![cubicShearProfile, fun y : ℝ ↦ y ^ 2]
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ⦃ν k : ℝ⦄ (hν : 0 < ν), k ≠ 0 →
      ∀ (g₀ : Lp ℂ 2 (volume.restrict (boxOpens Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        ⦃t : ℝ⦄, 0 ≤ t →
        ‖(shearSemigroup (boxOpens Ω) hν k
            (continuousOn_separableProfile (v := v) fun
              | 0 => hasNonvanishingDerivUpTo_cubicShearProfile.continuousOn
              | 1 => (continuous_pow 2).continuousOn)
            ).toStronglyContinuousSemigroup.realOperator t g₀‖ ≤
          C * Real.exp (-c * (dissipationRate 3 ν k + dissipationRate 2 ν k) * t) * ‖g₀‖ := by
  intro Ω v
  let m : Fin 2 → ℕ := ![3, 2]
  have hΩ : ∀ j : Fin 2, IsCrossSectionFactor1D (Ω j)
    | 0 => IsUnboundedCrossSection1D.top.toFactor
    | 1 => IsCrossSectionFactor1D.ioo zero_lt_one
  have hv : ∀ j : Fin 2, HasNonvanishingDerivUpTo (m j) (v j) (closure (Ω j : Set ℝ))
    | 0 => hasNonvanishingDerivUpTo_cubicShearProfile
    | 1 => hasNonvanishingDerivUpTo_sq_unitInterval
  have hinf : ∀ j : Fin 2, IsUnboundedCrossSection1D (Ω j) →
      IsNondegenerateAtInfinity (v j) (Ω j)
    | 0, _ => isNondegenerateAtInfinity_cubicShearProfile
    | 1, h => absurd h not_isUnboundedCrossSection1D_unitInterval
  obtain ⟨C, c, hC, hc, hdec⟩ := exists_decay_shearSemigroup_higherD (d := 2) le_rfl hΩ hv hinf
  refine ⟨C, c, hC, hc, fun ν k hν hk g₀ t ht ↦ ?_⟩
  have hsum : ∑ j : Fin 2, dissipationRate (m j) ν k =
      dissipationRate 3 ν k + dissipationRate 2 ν k := Fin.sum_univ_two _
  simpa only [hsum] using hdec hν hk g₀ ht

end Papers.arxiv_2510_13097
end
