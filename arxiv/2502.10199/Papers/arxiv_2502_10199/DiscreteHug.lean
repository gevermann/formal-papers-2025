module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Andrieu, J. M. Sanz-Serna, "On
   the unconventional Hug integrator", arXiv:2502.10199v2, https://arxiv.org/abs/2502.10199v2, DOI:
   https://doi.org/10.1093/imanum/drag027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2502_10199.ProjectorDeriv
public import Papers.arxiv_2502_10199.Projectors

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete-Time Hug Integrator and Proposition 1

Formalization of Section 2 (`alg:hug`, `\eqref{eq:alg1}`–`\eqref{eq:alg3}`,
`\eqref{eq:algbis1}`–`\eqref{eq:algbis2}`, Proposition 1 `\label{prop:alg}`, non-symplecticity
remark, localized curvature bound, and isotropic quadratic exactness) and Section 5.1
(`\label{subsec:proof-prop-1}`, `\eqref{eq:fincrement}`) of Andrieu and Sanz-Serna ("On the
unconventional Hug integrator", `arXiv:2502.10199`).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2502_10199

section Definitions

variable {m n : ℕ}

/-- Halfway point `x_{k+1/2} = x_k + (δ/2) v_k` (`\eqref{eq:alg1}`). -/
def hugMidpoint (δ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + (δ / 2) • v

theorem hugMidpoint_def (δ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    hugMidpoint δ x v = x + (δ / 2) • v := rfl

/-- Single discrete Hug step `Ψ_δ(x, v) = (x', v')` (`\eqref{eq:alg1}`–`\eqref{eq:alg3}`, `§2.3`):
`v' = R(x + (δ/2) v) v`, `x' = x + (δ/2) v + (δ/2) v'`. -/
def hugStep (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let xmid := hugMidpoint δ p.1 p.2
  let v' := hugReflect f xmid p.2
  (hugMidpoint δ xmid v', v')

theorem hugStep_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    hugStep f δ (x, v) =
      (hugMidpoint δ (hugMidpoint δ x v) (hugReflect f (hugMidpoint δ x v) v),
       hugReflect f (hugMidpoint δ x v) v) := rfl

/-- Equivalent single-step position update `\eqref{eq:algbis1}`:
`x' = x + δ T(x + (δ/2) v) v`. -/
theorem hugStep_fst_eq_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    (hugStep f δ (x, v)).1 = x + δ • tangentProj f (hugMidpoint δ x v) v := by
  rw [hugStep_def, hugMidpoint_def, hugMidpoint_def, hugReflect_def, sub_apply,
    ContinuousLinearMap.id_apply, smul_apply, tangentProj_def, sub_apply,
    ContinuousLinearMap.id_apply]
  module

/-- Equivalent single-step velocity update `\eqref{eq:algbis2}`:
`v' = (I - 2 N(x + (δ/2) v)) v`. -/
theorem hugStep_snd_eq_normalProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    (hugStep f δ (x, v)).2 =
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
        (2 : ℝ) • normalProj f (hugMidpoint δ x v)) v := rfl

/-- `k`-fold iterate `(x_k, v_k) = Ψ_δ^[k](x₀, v₀)` of the discrete Hug integrator. -/
def hugIter (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (hugStep f δ)^[k] (x₀, v₀)

theorem hugIter_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugIter f δ x₀ v₀ k = (hugStep f δ)^[k] (x₀, v₀) := rfl

/-- Position iterate `x_k` of the discrete Hug integrator. -/
def hugPos (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (hugIter f δ x₀ v₀ k).1

/-- Velocity iterate `v_k` of the discrete Hug integrator. -/
def hugVel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (hugIter f δ x₀ v₀ k).2

/-- Midpoint iterate `x_{k+1/2} = x_k + (δ/2) v_k` (`\eqref{eq:alg1}`). -/
def hugMid (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  hugMidpoint δ (hugPos f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k)

@[simp]
theorem hugPos_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) :
    hugPos f δ x₀ v₀ 0 = x₀ := rfl

@[simp]
theorem hugVel_zero (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) :
    hugVel f δ x₀ v₀ 0 = v₀ := rfl

theorem hugIter_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugIter f δ x₀ v₀ (k + 1) = hugStep f δ (hugPos f δ x₀ v₀ k, hugVel f δ x₀ v₀ k) := by
  rw [hugIter, Function.iterate_succ_apply']
  rfl

theorem hugVel_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugVel f δ x₀ v₀ (k + 1) = hugReflect f (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k) := by
  rw [hugVel, hugIter_succ, hugStep_def, hugMid]

theorem hugPos_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugPos f δ x₀ v₀ (k + 1) =
      hugMidpoint δ (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ (k + 1)) := by
  rw [hugPos, hugIter_succ, hugStep_def, hugVel_succ, hugMid]

theorem hugPos_succ_eq_tangentProj (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugPos f δ x₀ v₀ (k + 1) =
      hugPos f δ x₀ v₀ k + δ • tangentProj f (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k) := by
  rw [hugPos, hugIter_succ, hugStep_fst_eq_tangentProj, hugMid]

/-- Metropolis–Hastings log-acceptance ratio `log r = ℓ(x_K) - ℓ(x_0) + log q(v_K | x_K) -
log q(v_0 | x_0)` in Algorithm 1 (`\label{alg:hug}`, line 184). -/
def hugLogAcceptanceRatio (ℓ : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ v₀ xK vK : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ℓ xK - ℓ x₀ + Real.log (q xK vK) - Real.log (q x₀ v₀)

end Definitions

section Proposition1Basic

variable {m n : ℕ}

/-- Half-step shear map `(x, v) ↦ (x + (δ/2) v, v)` (`§2.3`, line 287). -/
def hugShear (δ : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (p.1 + (δ / 2) • p.2, p.2)

/-- Fiberwise reflection map `(x, v) ↦ (x, R(x) v)` (`§2.3`, line 287). -/
def hugFiberReflect (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (p.1, hugReflect f p.1 p.2)

/-- Factorization `Ψ_δ = shear_{δ/2} ∘ refl_f ∘ shear_{δ/2}` (`§2.3`, lines 285–288). -/
theorem hugStep_eq_comp (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    hugStep f δ = hugShear δ ∘ hugFiberReflect f ∘ hugShear δ := by
  ext p : 1
  rfl

/-- Each half-step shear `(x, v) ↦ (x + (δ/2) v, v)` preserves Lebesgue measure on `ℝⁿ × ℝⁿ`. -/
theorem measurePreserving_hugShear (δ : ℝ) :
    MeasurePreserving
      (hugShear δ :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      volume volume := by
  have hcont : Continuous
      (hugShear δ :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    (Continuous.add
      (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1)
      (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (δ / 2) • p.2)
      continuous_fst
      (Continuous.smul
        (f := fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ δ / 2)
        (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2)
        continuous_const continuous_snd)).prodMk continuous_snd
  have hmeas : Measurable
      (hugShear δ :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    hcont.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply_symm hs,
    Measure.prod_apply_symm (hmeas hs)]
  refine lintegral_congr fun v ↦ ?_
  have hadd := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n)))
    ((δ / 2) • v)
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, v)) ⁻¹' (hugShear δ ⁻¹' s) =
      (fun x ↦ x + (δ / 2) • v) ⁻¹' ((fun x ↦ (x, v)) ⁻¹' s) := rfl
  rw [hpre]
  exact hadd.measure_preimage
    (hs.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet

/-- The fiberwise reflection `(x, v) ↦ (x, R(x) v)` preserves Lebesgue measure on `ℝⁿ × ℝⁿ`
whenever `f` is `C¹` with full row rank everywhere (`§2.3`, line 287). -/
theorem measurePreserving_hugFiberReflect
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1 f) (hrank : ∀ x, HasFullRowRankAt f x) :
    MeasurePreserving (hugFiberReflect f) volume volume := by
  have hcontN : Continuous (normalProj f) := by
    rw [← continuousOn_univ]
    have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ {x | HasFullRowRankAt f x} :=
      fun x _ ↦ hrank x
    exact (contDiffOn_normalProj (k := 0) hf).continuousOn.mono hsub
  have hcontR : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      hugReflect f p.1 p.2) :=
    continuous_snd.sub
      (continuous_const.smul ((hcontN.comp continuous_fst).clm_apply continuous_snd))
  have hmeas : Measurable (hugFiberReflect f) :=
    (continuous_fst.prodMk hcontR).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply hs,
    Measure.prod_apply (hmeas hs)]
  refine lintegral_congr fun x ↦ ?_
  have hrefl := (hugReflectEquiv f x).measurePreserving
  have hpre : Prod.mk x ⁻¹' (hugFiberReflect f ⁻¹' s) =
      (hugReflectEquiv f x) ⁻¹' (Prod.mk x ⁻¹' s) := rfl
  have hslice : NullMeasurableSet (Prod.mk x ⁻¹' s) volume :=
    (hs.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet
  rw [hpre, hrefl.measure_preimage hslice]

/-- **Proposition 1, Item 1 (`\label{prop:alg}`)**: the discrete Hug map `Ψ_δ` preserves Lebesgue
volume on `ℝⁿ × ℝⁿ`. -/
theorem hugStep_measurePreserving {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1 f) (hrank : ∀ x, HasFullRowRankAt f x) (δ : ℝ) :
    MeasurePreserving (hugStep f δ) volume volume := by
  rw [hugStep_eq_comp]
  exact (measurePreserving_hugShear δ).comp
    ((measurePreserving_hugFiberReflect hf hrank).comp (measurePreserving_hugShear δ))

/-- Iterated Hug map `Ψ_δ^[K]` preserves Lebesgue volume on `ℝⁿ × ℝⁿ`. -/
theorem hugIter_measurePreserving {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 1 f) (hrank : ∀ x, HasFullRowRankAt f x) (δ : ℝ) (K : ℕ) :
    MeasurePreserving ((hugStep f δ)^[K]) volume volume :=
  (hugStep_measurePreserving hf hrank δ).iterate K

/-- Canonical symplectic bilinear form `ω((dx₁, dv₁), (dx₂, dv₂)) = ⟪dx₁, dv₂⟫ - ⟪dv₁, dx₂⟫` on
`ℝⁿ × ℝⁿ` (`§2.3`, line 292). -/
def canonicalSymplecticForm
    (u₁ u₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪u₁.1, u₂.2⟫_ℝ - ⟪u₁.2, u₂.1⟫_ℝ

/-- Symplecticity of a differentiable map `Ψ : ℝⁿ × ℝⁿ → ℝⁿ × ℝⁿ` with respect to
`canonicalSymplecticForm` (`§2.3`, line 292, citing Hairer–Lubich–Wanner Definition VI.2.1). -/
def IsSymplecticMap
    (Ψ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ p u₁ u₂, DifferentiableAt ℝ Ψ p ∧
    canonicalSymplecticForm (fderiv ℝ Ψ p u₁) (fderiv ℝ Ψ p u₂) = canonicalSymplecticForm u₁ u₂

/-- **Non-symplecticity (`§2.3`, line 292)**: even though `Ψ_δ` is volume-preserving, it is not
symplectic in general; e.g. for `f(x) = x₀` on `ℝ²` (`n = 2, m = 1`), `Ψ_δ` is volume-preserving
for every `δ` yet `ω(DΨ_δ(0)(e₁, 0), DΨ_δ(0)(0, e₁)) = -1 ≠ 1 = ω((e₁, 0), (0, e₁))`. -/
theorem hugStep_not_symplectic_counterexample (δ : ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x 0
    ContDiff ℝ ⊤ f ∧
      (∀ x, HasFullRowRankAt f x) ∧
      MeasurePreserving (hugStep f δ) volume volume ∧
      ¬ IsSymplecticMap (hugStep f δ) := by
  intro f
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap)
  have hf_eq : f = L := by
    ext x i
    fin_cases i
    simp [f, L]
  have hf_smooth : ContDiff ℝ ⊤ f := by
    rw [hf_eq]
    exact L.contDiff
  have hrank : ∀ x, HasFullRowRankAt f x := by
    intro x y
    refine ⟨EuclideanSpace.single 0 (y 0), ?_⟩
    ext i
    fin_cases i
    have hder : fderiv ℝ f x = L := by
      rw [hf_eq]
      exact L.hasFDerivAt.fderiv
    rw [hder]
    simp [L, EuclideanSpace.single]
  have hmp : MeasurePreserving (hugStep f δ) volume volume :=
    hugStep_measurePreserving (hf_smooth.of_le le_top) hrank δ
  refine ⟨hf_smooth, hrank, hmp, ?_⟩
  intro hsymp
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hR_e₀ : ∀ x : EuclideanSpace ℝ (Fin 2), hugReflect f x e₀ = -e₀ := by
    intro x
    have hgrad : ∀ w, (fderiv ℝ f x w) 0 = ⟪e₀, w⟫_ℝ := by
      intro w
      have hder : fderiv ℝ f x = L := by
        rw [hf_eq]
        exact L.hasFDerivAt.fderiv
      rw [hder]
      simp [L, e₀, PiLp.inner_apply, EuclideanSpace.single]
    rw [hugReflect_eq_householder_of_finOne (hrank x) e₀ hgrad e₀]
    have he₀_norm : ‖e₀‖ = 1 := by
      simp [e₀]
    have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    rw [he₀_norm, he₀_inner]
    norm_num
    module
  have hR_const : ∀ x, hugReflect f x = hugReflect f 0 := by
    intro x
    ext w i
    have hderx : fderiv ℝ f x = L := by rw [hf_eq]; exact L.hasFDerivAt.fderiv
    have hder0 : fderiv ℝ f 0 = L := by rw [hf_eq]; exact L.hasFDerivAt.fderiv
    have hJ : jacobianMatrix f x = jacobianMatrix f 0 := by
      rw [jacobianMatrix_def, jacobianMatrix_def, hderx, hder0]
    simp only [hugReflect_def, normalProj_def, normalProjMatrix_def, jacobianPinv_def, hJ]
  let Ψlin : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) +
      (δ / 2) • (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) +
      (δ / 2) • ((hugReflect f 0).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))).prod
      ((hugReflect f 0).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
  have hΨ_eq : hugStep f δ = Ψlin := by
    ext p : 1
    rcases p with ⟨x, v⟩
    rw [hugStep_def, hugMidpoint_def, hugMidpoint_def, hR_const (x + (δ / 2) • v)]
    rfl
  obtain ⟨_, hω⟩ := hsymp (0, 0) (e₀, 0) (0, e₀)
  have hderΨ : fderiv ℝ (hugStep f δ) (0, 0) = Ψlin := by
    rw [hΨ_eq]
    exact Ψlin.hasFDerivAt.fderiv
  rw [hderΨ] at hω
  have h1 : Ψlin (e₀, 0) = (e₀, 0) := by
    ext i <;> simp [Ψlin]
  have h2 : Ψlin (0, e₀) = (0, -e₀) := by
    ext i
    · simp only [Ψlin, ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, ContinuousLinearMap.comp_apply,
        hR_e₀ 0, PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
    · simp [Ψlin, hR_e₀ 0]
  rw [h1, h2] at hω
  simp only [canonicalSymplecticForm, inner_zero_right, sub_zero,
    inner_neg_right, real_inner_self_eq_norm_sq] at hω
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [he₀_norm] at hω
  linarith

/-- **Proposition 1, Item 2 (`\label{prop:alg}`)**: time-reversibility of a single Hug step:
`Ψ_δ(x, v) = (x', v') ↔ Ψ_δ(x', -v') = (x, -v)`. -/
theorem hugStep_timeReversible (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x v x' v' : EuclideanSpace ℝ (Fin n)) :
    hugStep f δ (x, v) = (x', v') ↔ hugStep f δ (x', -v') = (x, -v) := by
  suffices hfwd : ∀ a b a' b', hugStep f δ (a, b) = (a', b') → hugStep f δ (a', -b') = (a, -b) from
    ⟨hfwd x v x' v', fun h ↦ by
      have h' := hfwd x' (-v') x (-v) h
      simpa only [neg_neg] using h'⟩
  intro a b a' b' h
  rw [hugStep_def, Prod.mk.injEq] at h ⊢
  obtain ⟨hx', hv'⟩ := h
  have hmid : hugMidpoint δ a' (-b') = hugMidpoint δ a b := by
    rw [← hx', ← hv']
    dsimp only [hugMidpoint]
    module
  rw [hmid]
  refine ⟨?_, ?_⟩
  · rw [← hv', map_neg, hugReflect_apply_hugReflect]
    dsimp only [hugMidpoint]
    module
  · rw [← hv', map_neg, hugReflect_apply_hugReflect]

/-- Multi-step time-reversibility of `K` steps of the discrete Hug integrator:
`Ψ_δ^[K](x₀, v₀) = (x_K, v_K) ↔ Ψ_δ^[K](x_K, -v_K) = (x₀, -v₀)`. -/
theorem hugIter_timeReversible (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (K : ℕ) (x₀ v₀ xK vK : EuclideanSpace ℝ (Fin n)) :
    hugIter f δ x₀ v₀ K = (xK, vK) ↔ hugIter f δ xK (-vK) K = (x₀, -v₀) := by
  suffices hfwd : ∀ (N : ℕ) a b aN bN,
      hugIter f δ a b N = (aN, bN) → hugIter f δ aN (-bN) N = (a, -b) from
    ⟨hfwd K x₀ v₀ xK vK, fun h ↦ by
      have h' := hfwd K xK (-vK) x₀ (-v₀) h
      simpa only [neg_neg] using h'⟩
  intro N
  induction N with
  | zero =>
    intro a b aN bN h
    simp only [hugIter, Function.iterate_zero, id_eq, Prod.mk.injEq] at h ⊢
    exact ⟨h.1.symm, congrArg Neg.neg h.2.symm⟩
  | succ k ih =>
    intro a b aN bN h
    rw [hugIter, Function.iterate_succ_apply'] at h
    rcases hp : (hugStep f δ)^[k] (a, b) with ⟨xk, vk⟩
    rw [hp] at h
    have hrev1 := (hugStep_timeReversible f δ xk vk aN bN).mp h
    have hrevk := ih a b xk vk hp
    rw [hugIter, Function.iterate_succ_apply, hrev1]
    exact hrevk

/-- **Proposition 1, Item 3a (`\label{prop:alg}`)**: `T(x_{k+1/2}) v_{k+1} = T(x_{k+1/2}) v_k`. -/
theorem tangentProj_hugVel_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    tangentProj f (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ (k + 1)) =
      tangentProj f (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k) := by
  rw [hugVel_succ, hugReflect_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    map_sub, map_smul, tangentProj_apply_normalProj, smul_zero, sub_zero]

/-- **Proposition 1, Item 3b (`\label{prop:alg}`)**: `N(x_{k+1/2}) v_{k+1} = -N(x_{k+1/2}) v_k`. -/
theorem normalProj_hugVel_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    normalProj f (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ (k + 1)) =
      -normalProj f (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k) := by
  rw [hugVel_succ, hugReflect_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    map_sub, map_smul, normalProj_apply_normalProj]
  module

/-- **Proposition 1, Item 3c (`\label{prop:alg}`)**:
`v_k + v_{k+1} = 2 T(x_{k+1/2}) v_k`. -/
theorem hugVel_add_succ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugVel f δ x₀ v₀ k + hugVel f δ x₀ v₀ (k + 1) =
      (2 : ℝ) • tangentProj f (hugMid f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k) := by
  rw [hugVel_succ, hugReflect_def, sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    tangentProj_def, sub_apply, ContinuousLinearMap.id_apply]
  module

/-- `v_k + v_{k+1}` lies in the tangent subspace `𝒯(x_{k+1/2})` (`§5.1`, line 742). -/
theorem hugVel_add_succ_mem_tangentSubspace
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    hugVel f δ x₀ v₀ k + hugVel f δ x₀ v₀ (k + 1) ∈
      tangentSubspace f (hugMid f δ x₀ v₀ k) := by
  rw [hugVel_add_succ]
  exact Submodule.smul_mem _ _ (tangentProj_apply_mem_tangentSubspace f _ _)

/-- **Proposition 1, Item 4 (`\label{prop:alg}`)**: all velocity iterates share a common
Euclidean length `‖v_k‖ = ‖v₀‖`. -/
theorem norm_hugVel (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖hugVel f δ x₀ v₀ k‖ = ‖v₀‖ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hugVel_succ, norm_hugReflect, ih]

/-- For an isotropic Gaussian velocity proposal `q(x, v) = C exp(-‖v‖² / (2σ²))` (`C > 0, σ ≠ 0`),
the velocity log-ratio in Algorithm 1 (`\label{alg:hug}`, line 190) cancels identically. -/
theorem hugLogAcceptanceRatio_isotropic_gaussian
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) (C σ δ : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    let q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun _ v ↦ C * Real.exp (-‖v‖ ^ 2 / (2 * σ ^ 2))
    hugLogAcceptanceRatio ℓ q x₀ v₀ (hugPos f δ x₀ v₀ K) (hugVel f δ x₀ v₀ K) =
      ℓ (hugPos f δ x₀ v₀ K) - ℓ x₀ := by
  intro q
  dsimp only [hugLogAcceptanceRatio, q]
  rw [norm_hugVel]
  ring

/-- **Proposition 1, Item 5a (`\label{prop:alg}`)**: `‖x_{k+1/2} - x_k‖ = (|δ| / 2) ‖v₀‖`. -/
theorem norm_hugMid_sub_hugPos (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖hugMid f δ x₀ v₀ k - hugPos f δ x₀ v₀ k‖ = (|δ| / 2) * ‖v₀‖ := by
  rw [hugMid, hugMidpoint_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
    Nat.abs_ofNat, norm_hugVel]

/-- **Proposition 1, Item 5b (`\label{prop:alg}`)**: `‖x_{k+1} - x_{k+1/2}‖ = (|δ| / 2) ‖v₀‖`. -/
theorem norm_hugPos_succ_sub_hugMid (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k‖ = (|δ| / 2) * ‖v₀‖ := by
  rw [hugPos_succ, hugMidpoint_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
    Nat.abs_ofNat, norm_hugVel]

/-- **Proposition 1, Item 5c (`\label{prop:alg}`)**: `‖x_{k+3/2} - x_{k+1/2}‖ = |δ| ‖v₀‖`. -/
theorem norm_hugMid_succ_sub_hugMid (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖hugMid f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k‖ = |δ| * ‖v₀‖ := by
  have hdiff : hugMid f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k = δ • hugVel f δ x₀ v₀ (k + 1) := by
    rw [hugMid, hugPos_succ, hugMidpoint_def, hugMidpoint_def]
    module
  rw [hdiff, norm_smul, Real.norm_eq_abs, norm_hugVel]

end Proposition1Basic

section ConstraintErrorBound

variable {m n : ℕ}

/-- Exact second-order integral Taylor remainder around `a` (`§5.1`, lines 733–741):
`f(a + h) - f(a) - Df(a) h = ∫ t in 0..1, (1 - t) • H(a + t • h)[h, h]`. -/
theorem f_sub_fderiv_eq_integral_hessian
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) (a h : EuclideanSpace ℝ (Fin n)) :
    f (a + h) - f a - fderiv ℝ f a h =
      ∫ t in (0 : ℝ)..1, (1 - t) • hessianBilin f (a + t • h) h h := by
  let g : ℝ → EuclideanSpace ℝ (Fin m) :=
    fun t ↦ f (a + t • h) + (1 - t) • fderiv ℝ f (a + t • h) h
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a + s • h) h t := by
    intro t
    have hs := (hasDerivAt_id t).smul_const h
    exact ((hasDerivAt_const t a).add hs).congr_deriv (by simp)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt g ((1 - t) • hessianBilin f (a + t • h) h h) t := by
    intro t _
    have hf1 : HasDerivAt (fun s : ℝ ↦ f (a + s • h)) (fderiv ℝ f (a + t • h) h) t := by
      have hd := ((hf.differentiable (by norm_num)).differentiableAt (x := a + t • h)).hasFDerivAt
      exact (hd.comp_hasDerivAt t (hline t)).congr_deriv (by simp)
    have hdf2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (a + s • h) h)
        (hessianBilin f (a + t • h) h h) t := by
      have hd2 := ((hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
        (a + t • h)).hasFDerivAt
      have hcomp := hd2.comp_hasDerivAt t (hline t)
      have hev :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) h).hasFDerivAt.comp_hasDerivAt t
          hcomp
      exact hev.congr_deriv (by simp [hessianBilin_def])
    have h1t : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    have hprod := h1t.smul hdf2
    refine (hf1.add hprod).congr_deriv ?_
    module
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) • hessianBilin f (a + t • h) h h) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    have hcont_line : Continuous (fun t : ℝ ↦ a + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hcont_H : Continuous (hessianBilin f) :=
      (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
    exact (continuous_const.sub continuous_id).smul
      (((hcont_H.comp hcont_line).clm_apply continuous_const).clm_apply continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [g, one_smul, zero_smul, add_zero, sub_self, sub_zero] at hftc
  rw [hftc]
  abel

/-- Half-step integral Hessian bilinear forms `H_k⁺` and `H_{k+1}⁻` around `x_{k+1/2}`
(`\eqref{eq:fincrement}`, lines 739–740). -/
def hugHalfStepHessianPlus (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  ∫ s in (0 : ℝ)..1,
    (1 - s) •
      hessianBilin f (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k)) u w

theorem hugHalfStepHessianPlus_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u w : EuclideanSpace ℝ (Fin n)) :
    hugHalfStepHessianPlus f δ x₀ v₀ k u w =
      ∫ s in (0 : ℝ)..1,
        (1 - s) •
          hessianBilin f (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k)) u w :=
  rfl

/-- Second half-step integral Hessian remainder
`∫₀¹ (1 - s) f''(x_{k+1/2} + s(x_{k+1} - x_{k+1/2}))[u, w] ds` (`§5.2`, line 814). -/
def hugHalfStepHessianMinus (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  ∫ s in (0 : ℝ)..1,
    (1 - s) •
      hessianBilin f (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k)) u w

theorem hugHalfStepHessianMinus_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (u w : EuclideanSpace ℝ (Fin n)) :
    hugHalfStepHessianMinus f δ x₀ v₀ k u w =
      ∫ s in (0 : ℝ)..1,
        (1 - s) •
          hessianBilin f
            (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k)) u w :=
  rfl

/-- Single-step constraint increment identity `\eqref{eq:fincrement}` (`§5.1`, line 744):
`f(x_{k+1}) - f(x_k) = (δ² / 4) • (H_{k+1}⁻[v_{k+1}, v_{k+1}] - H_k⁺[v_k, v_k])`. -/
theorem hugPos_constraint_step_identity
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (hugPos f δ x₀ v₀ (k + 1)) - f (hugPos f δ x₀ v₀ k) =
      (δ ^ 2 / 4) •
        (hugHalfStepHessianMinus f δ x₀ v₀ k (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1)) -
         hugHalfStepHessianPlus f δ x₀ v₀ k (hugVel f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k)) := by
  let xmid := hugMid f δ x₀ v₀ k
  let xk := hugPos f δ x₀ v₀ k
  let xk1 := hugPos f δ x₀ v₀ (k + 1)
  let vk := hugVel f δ x₀ v₀ k
  let vk1 := hugVel f δ x₀ v₀ (k + 1)
  have h1 : xmid + (xk - xmid) = xk := add_sub_cancel xmid xk
  have h2 : xmid + (xk1 - xmid) = xk1 := add_sub_cancel xmid xk1
  have hrem_k := f_sub_fderiv_eq_integral_hessian hf xmid (xk - xmid)
  have hrem_k1 := f_sub_fderiv_eq_integral_hessian hf xmid (xk1 - xmid)
  rw [h1] at hrem_k
  rw [h2] at hrem_k1
  have hdiff_k : xk - xmid = -(δ / 2) • vk := by
    dsimp only [xk, xmid, vk, hugMid, hugMidpoint_def]
    module
  have hdiff_k1 : xk1 - xmid = (δ / 2) • vk1 := by
    dsimp only [xk1, xmid, vk1]
    rw [hugPos_succ, hugMidpoint_def, add_sub_cancel_left]
  have hJ_sum : fderiv ℝ f xmid (xk1 - xmid) - fderiv ℝ f xmid (xk - xmid) = 0 := by
    rw [hdiff_k1, hdiff_k, map_smul, map_smul, neg_smul, sub_neg_eq_add, ← smul_add,
      ← map_add, add_comm vk1 vk,
      (mem_tangentSubspace_iff f xmid _).mp (hugVel_add_succ_mem_tangentSubspace f δ x₀ v₀ k),
      smul_zero]
  have hbilin_k :
      (∫ s in (0 : ℝ)..1,
        (1 - s) • hessianBilin f (xmid + s • (xk - xmid)) (xk - xmid) (xk - xmid)) =
        (δ ^ 2 / 4) • hugHalfStepHessianPlus f δ x₀ v₀ k vk vk := by
    dsimp only [hugHalfStepHessianPlus, xmid, xk, vk]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hdiff_k]
    simp only [map_neg, map_smul, neg_apply, smul_apply,
      neg_smul, smul_neg, neg_neg, smul_smul]
    congr 1
    ring
  have hbilin_k1 :
      (∫ s in (0 : ℝ)..1,
        (1 - s) • hessianBilin f (xmid + s • (xk1 - xmid)) (xk1 - xmid) (xk1 - xmid)) =
        (δ ^ 2 / 4) • hugHalfStepHessianMinus f δ x₀ v₀ k vk1 vk1 := by
    dsimp only [hugHalfStepHessianMinus, xmid, xk1, vk1]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hdiff_k1]
    simp only [map_smul, smul_apply, smul_smul]
    congr 1
    ring
  calc f xk1 - f xk
      = (f xk1 - f xmid - fderiv ℝ f xmid (xk1 - xmid)) -
          (f xk - f xmid - fderiv ℝ f xmid (xk - xmid)) +
          (fderiv ℝ f xmid (xk1 - xmid) - fderiv ℝ f xmid (xk - xmid)) := by abel
    _ = (δ ^ 2 / 4) • hugHalfStepHessianMinus f δ x₀ v₀ k vk1 vk1 -
          (δ ^ 2 / 4) • hugHalfStepHessianPlus f δ x₀ v₀ k vk vk + 0 := by
        rw [hrem_k1, hrem_k, hbilin_k1, hbilin_k, hJ_sum]
    _ = (δ ^ 2 / 4) •
          (hugHalfStepHessianMinus f δ x₀ v₀ k vk1 vk1 -
           hugHalfStepHessianPlus f δ x₀ v₀ k vk vk) := by
        rw [add_zero, smul_sub]

/-- **Proposition 1, Item 7 (`\label{prop:alg}`, line 281)**: if `H(x)[w, w] = ‖w‖² ν` for a
constant vector `ν ∈ ℝᵐ` (e.g. an isotropic Gaussian log-density), then `f(x_k) = f(x₀)` for all
`k : ℕ`. -/
theorem hugPos_constraint_invariant_of_isotropic_hessian
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) (ν : EuclideanSpace ℝ (Fin m))
    (hiso : ∀ x w, hessianBilin f x w w = ‖w‖ ^ 2 • ν)
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    f (hugPos f δ x₀ v₀ k) = f x₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := hugPos_constraint_step_identity hf δ x₀ v₀ k
    have hplus : hugHalfStepHessianPlus f δ x₀ v₀ k (hugVel f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k) =
        ((1 / 2 : ℝ) * ‖v₀‖ ^ 2) • ν := by
      dsimp only [hugHalfStepHessianPlus]
      simp_rw [hiso, norm_hugVel, smul_smul]
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2) * ‖v₀‖ ^ 2) ((1 - s) * ‖v₀‖ ^ 2) s := by
        intro s _
        refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const _).congr_deriv
          ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)]
      ring
    have hminus : hugHalfStepHessianMinus f δ x₀ v₀ k
        (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1)) =
        ((1 / 2 : ℝ) * ‖v₀‖ ^ 2) • ν := by
      dsimp only [hugHalfStepHessianMinus]
      simp_rw [hiso, norm_hugVel, smul_smul]
      rw [intervalIntegral.integral_smul_const]
      congr 1
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2) * ‖v₀‖ ^ 2) ((1 - s) * ‖v₀‖ ^ 2) s := by
        intro s _
        refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const _).congr_deriv
          ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)]
      ring
    rw [hplus, hminus, sub_self, smul_zero, sub_eq_zero] at hstep
    exact hstep.trans ih

private lemma norm_hugHalfStepHessianPlus_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {D : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ} (_hβ : 0 ≤ β)
    (hbound : ∀ x ∈ D, ‖hessianBilin f x‖ ≤ β)
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k) ∈ D) :
    ‖hugHalfStepHessianPlus f δ x₀ v₀ k (hugVel f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k)‖ ≤
      (β / 2) * ‖v₀‖ ^ 2 := by
  dsimp only [hugHalfStepHessianPlus]
  have hint_norm : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * (β * ‖v₀‖ ^ 2)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hcont_line : Continuous (fun s : ℝ ↦
      hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_H : Continuous (hessianBilin f) :=
    (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hint_g : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) • hessianBilin f
        (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k))
        (hugVel f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k)) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      (((hcont_H.comp hcont_line).clm_apply continuous_const).clm_apply
        continuous_const)).intervalIntegrable 0 1
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_norm).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
    calc ‖hessianBilin f (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k))
            (hugVel f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k)‖
        ≤ ‖hessianBilin f (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k))‖ *
            ‖hugVel f δ x₀ v₀ k‖ * ‖hugVel f δ x₀ v₀ k‖ :=
          norm_hessianBilin_apply_le _ _ _ _
      _ ≤ β * ‖v₀‖ * ‖v₀‖ := by
          rw [norm_hugVel]
          gcongr
          exact hbound _ (hseg s ⟨hs.1.le, hs.2⟩)
      _ = β * ‖v₀‖ ^ 2 := by ring
  · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2) * (β * ‖v₀‖ ^ 2)) ((1 - s) * (β * ‖v₀‖ ^ 2)) s := by
      intro s _
      refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const _).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_norm]
    ring_nf
    exact le_rfl

private lemma norm_hugHalfStepHessianMinus_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {D : Set (EuclideanSpace ℝ (Fin n))} {β : ℝ} (_hβ : 0 ≤ β)
    (hbound : ∀ x ∈ D, ‖hessianBilin f x‖ ≤ β)
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k) ∈ D) :
    ‖hugHalfStepHessianMinus f δ x₀ v₀ k
        (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1))‖ ≤
      (β / 2) * ‖v₀‖ ^ 2 := by
  dsimp only [hugHalfStepHessianMinus]
  have hint_norm : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * (β * ‖v₀‖ ^ 2)) volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hcont_line : Continuous (fun s : ℝ ↦
      hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_H : Continuous (hessianBilin f) :=
    (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hint_g : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) • hessianBilin f
        (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k))
        (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1))) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      (((hcont_H.comp hcont_line).clm_apply continuous_const).clm_apply
        continuous_const)).intervalIntegrable 0 1
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_norm).trans ?_
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hs.2)
    calc ‖hessianBilin f
            (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k))
            (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1))‖
        ≤ ‖hessianBilin f
            (hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k))‖ *
            ‖hugVel f δ x₀ v₀ (k + 1)‖ * ‖hugVel f δ x₀ v₀ (k + 1)‖ :=
          norm_hessianBilin_apply_le _ _ _ _
      _ ≤ β * ‖v₀‖ * ‖v₀‖ := by
          rw [norm_hugVel]
          gcongr
          exact hbound _ (hseg s ⟨hs.1.le, hs.2⟩)
      _ = β * ‖v₀‖ ^ 2 := by ring
  · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2) * (β * ‖v₀‖ ^ 2)) ((1 - s) * (β * ‖v₀‖ ^ 2)) s := by
      intro s _
      refine (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).mul_const _).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_norm]
    ring_nf
    exact le_rfl

/-- Difference bound `(H_k^- - H_{k+1}^+)[v_{k+1}, v_{k+1}] ≤ (γ / 3) |δ| ‖v₀‖³`
(`§5.1`, line 761). -/
theorem norm_hugHalfStepHessian_diff_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {D : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ} (_hγ : 0 ≤ γ)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖hessianBilin f x - hessianBilin f y‖ ≤ γ * ‖x - y‖)
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (hseg_prev : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k) ∈ D)
    (hseg_next : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hugMid f δ x₀ v₀ (k + 1) +
        s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ (k + 1)) ∈ D) :
    ‖hugHalfStepHessianMinus f δ x₀ v₀ k
        (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1)) -
      hugHalfStepHessianPlus f δ x₀ v₀ (k + 1)
        (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1))‖ ≤
      (γ / 3) * |δ| * ‖v₀‖ ^ 3 := by
  let vk1 := hugVel f δ x₀ v₀ (k + 1)
  let p₁ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k)
  let p₂ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦
    hugMid f δ x₀ v₀ (k + 1) + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ (k + 1))
  have hcont_H : Continuous (hessianBilin f) :=
    (hf.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
  have hint1 : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) • hessianBilin f (p₁ s) vk1 vk1) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      (((hcont_H.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).clm_apply continuous_const)).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) • hessianBilin f (p₂ s) vk1 vk1) volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      (((hcont_H.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).clm_apply continuous_const)).intervalIntegrable 0 1
  have hsub_int :
      hugHalfStepHessianMinus f δ x₀ v₀ k vk1 vk1 -
        hugHalfStepHessianPlus f δ x₀ v₀ (k + 1) vk1 vk1 =
      ∫ s in (0 : ℝ)..1,
        (1 - s) • (hessianBilin f (p₁ s) - hessianBilin f (p₂ s)) vk1 vk1 := by
    dsimp only [hugHalfStepHessianMinus, hugHalfStepHessianPlus]
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp [smul_sub]
  rw [hsub_int]
  have hint_bound : IntervalIntegrable
      (fun s : ℝ ↦ (1 - s) ^ 2 * (γ * |δ| * ‖v₀‖ ^ 3)) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow 2).mul continuous_const).intervalIntegrable 0 1
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun s hs ↦ ?_) hint_bound).trans ?_
  · have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hpts : p₁ s - p₂ s = (1 - s) • (hugMid f δ x₀ v₀ k - hugMid f δ x₀ v₀ (k + 1)) := by
      dsimp only [p₁, p₂]
      module
    have hdist : ‖p₁ s - p₂ s‖ = (1 - s) * |δ| * ‖v₀‖ := by
      rw [hpts, norm_smul, Real.norm_of_nonneg h1s, norm_sub_rev,
        norm_hugMid_succ_sub_hugMid, mul_assoc]
    rw [norm_smul, Real.norm_of_nonneg h1s]
    calc (1 - s) * ‖(hessianBilin f (p₁ s) - hessianBilin f (p₂ s)) vk1 vk1‖
        ≤ (1 - s) * (‖hessianBilin f (p₁ s) - hessianBilin f (p₂ s)‖ * ‖vk1‖ * ‖vk1‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (1 - s) * ((γ * ‖p₁ s - p₂ s‖) * ‖v₀‖ * ‖v₀‖) := by
          have hvk1 : ‖vk1‖ = ‖v₀‖ := norm_hugVel f δ x₀ v₀ (k + 1)
          rw [hvk1]
          gcongr
          exact hlip (p₁ s) (hseg_prev s ⟨hs.1.le, hs.2⟩) (p₂ s) (hseg_next s ⟨hs.1.le, hs.2⟩)
      _ = (1 - s) ^ 2 * (γ * |δ| * ‖v₀‖ ^ 3) := by
          rw [hdist]
          ring
  · have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ 3 / 3) * (γ * |δ| * ‖v₀‖ ^ 3))
          ((1 - s) ^ 2 * (γ * |δ| * ‖v₀‖ ^ 3)) s := by
      intro s _
      have h1s : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).congr_deriv (by norm_num)
      refine (((h1s.pow 3).div_const 3).neg.mul_const _).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_bound]
    ring_nf
    exact le_rfl

/-- **Localized Proposition 1, Item 6 (`§2.3`, line 300 & `\label{prop:alg}`)**: if `‖H(x)‖ ≤ β` and
`‖H(x) - H(y)‖ ≤ γ ‖x - y‖` on a domain `D` containing the half-step segments `[x_{k+1/2}, x_k]`
and `[x_{k+1/2}, x_{k+1}]` for `0 ≤ k < K`, then
`‖f(x_K) - f(x₀)‖ ≤ (δ² / 12) ‖v₀‖² (3 β + γ (K - 1) |δ| ‖v₀‖)`. -/
theorem norm_sub_hugPos_le_on
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {D : Set (EuclideanSpace ℝ (Fin n))} {β γ : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hbound : ∀ x ∈ D, ‖hessianBilin f x‖ ≤ β)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, ‖hessianBilin f x - hessianBilin f y‖ ≤ γ * ‖x - y‖)
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ)
    (hseg_plus : ∀ k < K, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ k - hugMid f δ x₀ v₀ k) ∈ D)
    (hseg_minus : ∀ k < K, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      hugMid f δ x₀ v₀ k + s • (hugPos f δ x₀ v₀ (k + 1) - hugMid f δ x₀ v₀ k) ∈ D) :
    ‖f (hugPos f δ x₀ v₀ K) - f x₀‖ ≤
      (δ ^ 2 / 12) * ‖v₀‖ ^ 2 * (3 * β + γ * ((K - 1 : ℕ) : ℝ) * |δ| * ‖v₀‖) := by
  cases K with
  | zero =>
    simp only [hugPos_zero, sub_self, norm_zero]
    positivity
  | succ K' =>
    have htele : f (hugPos f δ x₀ v₀ (K' + 1)) - f x₀ =
        ∑ k ∈ Finset.range (K' + 1),
          (f (hugPos f δ x₀ v₀ (k + 1)) - f (hugPos f δ x₀ v₀ k)) := by
      clear hseg_plus hseg_minus
      induction K' with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ← ih]
        abel
    let Hm : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
      hugHalfStepHessianMinus f δ x₀ v₀ k (hugVel f δ x₀ v₀ (k + 1)) (hugVel f δ x₀ v₀ (k + 1))
    let Hp : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦
      hugHalfStepHessianPlus f δ x₀ v₀ k (hugVel f δ x₀ v₀ k) (hugVel f δ x₀ v₀ k)
    have hsum_parts :
        ∑ k ∈ Finset.range (K' + 1), (Hm k - Hp k) =
          Hm K' - Hp 0 + ∑ k ∈ Finset.range K', (Hm k - Hp (k + 1)) := by
      clear hseg_plus hseg_minus htele
      induction K' with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
        abel
    rw [htele]
    simp_rw [hugPos_constraint_step_identity hf δ x₀ v₀]
    rw [← Finset.smul_sum, hsum_parts, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hHmK : ‖Hm K'‖ ≤ (β / 2) * ‖v₀‖ ^ 2 :=
      norm_hugHalfStepHessianMinus_le hf hβ hbound δ x₀ v₀ K' (hseg_minus K' (Nat.lt_succ_self K'))
    have hHp0 : ‖Hp 0‖ ≤ (β / 2) * ‖v₀‖ ^ 2 :=
      norm_hugHalfStepHessianPlus_le hf hβ hbound δ x₀ v₀ 0 (hseg_plus 0 (Nat.zero_lt_succ K'))
    have hdiff_k : ∀ k ∈ Finset.range K',
        ‖Hm k - Hp (k + 1)‖ ≤ (γ / 3) * |δ| * ‖v₀‖ ^ 3 := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact norm_hugHalfStepHessian_diff_le hf hγ hlip δ x₀ v₀ k
        (hseg_minus k (Nat.lt_succ_of_lt hk)) (hseg_plus (k + 1) (Nat.succ_lt_succ hk))
    have hsum_diff :
        ‖∑ k ∈ Finset.range K', (Hm k - Hp (k + 1))‖ ≤
          (K' : ℝ) * ((γ / 3) * |δ| * ‖v₀‖ ^ 3) := by
      calc ‖∑ k ∈ Finset.range K', (Hm k - Hp (k + 1))‖
          ≤ ∑ k ∈ Finset.range K', ‖Hm k - Hp (k + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range K', ((γ / 3) * |δ| * ‖v₀‖ ^ 3) :=
          Finset.sum_le_sum hdiff_k
        _ = (K' : ℝ) * ((γ / 3) * |δ| * ‖v₀‖ ^ 3) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have htri :
        ‖Hm K' - Hp 0 + ∑ k ∈ Finset.range K', (Hm k - Hp (k + 1))‖ ≤
          (β / 2) * ‖v₀‖ ^ 2 + (β / 2) * ‖v₀‖ ^ 2 + (K' : ℝ) * ((γ / 3) * |δ| * ‖v₀‖ ^ 3) := by
      calc ‖Hm K' - Hp 0 + ∑ k ∈ Finset.range K', (Hm k - Hp (k + 1))‖
          ≤ ‖Hm K' - Hp 0‖ + ‖∑ k ∈ Finset.range K', (Hm k - Hp (k + 1))‖ := norm_add_le _ _
        _ ≤ (‖Hm K'‖ + ‖Hp 0‖) + ‖∑ k ∈ Finset.range K', (Hm k - Hp (k + 1))‖ := by
          gcongr
          exact norm_sub_le _ _
        _ ≤ ((β / 2) * ‖v₀‖ ^ 2 + (β / 2) * ‖v₀‖ ^ 2) +
              (K' : ℝ) * ((γ / 3) * |δ| * ‖v₀‖ ^ 3) := by
          gcongr
    have hfactor :
        (δ ^ 2 / 4) *
            ((β / 2) * ‖v₀‖ ^ 2 + (β / 2) * ‖v₀‖ ^ 2 + (K' : ℝ) * ((γ / 3) * |δ| * ‖v₀‖ ^ 3)) =
          (δ ^ 2 / 12) * ‖v₀‖ ^ 2 * (3 * β + γ * (((K' + 1 - 1 : ℕ) : ℝ)) * |δ| * ‖v₀‖) := by
      simp only [Nat.add_sub_cancel]
      ring
    rw [← hfactor]
    gcongr

/-- **Proposition 1, Item 6 (`\label{prop:alg}`, global form)**: if `‖H(x)‖ ≤ β` and `H` is
`γ`-Lipschitz on all of `ℝⁿ`, then for all `K : ℕ`,
`‖f(x_K) - f(x₀)‖ ≤ (δ² / 12) ‖v₀‖² (3 β + γ (K - 1) |δ| ‖v₀‖)`. -/
theorem norm_sub_hugPos_le
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ContDiff ℝ 2 f) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hbound : ∀ x, ‖hessianBilin f x‖ ≤ β)
    (hlip : ∀ x y, ‖hessianBilin f x - hessianBilin f y‖ ≤ γ * ‖x - y‖)
    (δ : ℝ) (x₀ v₀ : EuclideanSpace ℝ (Fin n)) (K : ℕ) :
    ‖f (hugPos f δ x₀ v₀ K) - f x₀‖ ≤
      (δ ^ 2 / 12) * ‖v₀‖ ^ 2 * (3 * β + γ * ((K - 1 : ℕ) : ℝ) * |δ| * ‖v₀‖) :=
  norm_sub_hugPos_le_on hf hβ hγ (fun x _ ↦ hbound x) (fun x _ y _ ↦ hlip x y) δ x₀ v₀ K
    (fun _ _ _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _)

end ConstraintErrorBound

end Papers.arxiv_2502_10199
