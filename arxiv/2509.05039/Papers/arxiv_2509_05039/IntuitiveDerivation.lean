module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Christian Rohde, "Numerical
   approximations to statistical conservation laws for scalar hyperbolic equations",
   arXiv:2509.05039, https://arxiv.org/abs/2509.05039. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Density

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Intuitive Implicit-Function Derivation of Statistical Conservation Laws

Formalization of Section 2.2 (, lines 267–297) of Qian Huang and Christian
Rohde, *Numerical approximations to statistical conservation laws for scalar hyperbolic equations*
(`arXiv:2509.05039`, `SPP_scalar.tex`).

## Main declarations

* **Local implicit branches (`line 277`)**: `exists_implicitBranch_of_ne_zero`,
  `implicitBranch_derivs`.
* **Branch CDF differentiation & PDE identity (`lines 275–286`, `eq:F_eq_int`)**:
  `singleBranchCDF_derivs`, `multiBranchCDF_derivs`, `cdf_branch_pde_eq_int`.
* **Conditional expectation via branch change of variables (`lines 292–297`)**:
  `branch_sum_eq_condExp_density`.

## Source correspondence

* `SPP_scalar.tex`, Section 2.2 (, lines
  267–297).
-/

public section
noncomputable section
namespace Papers.arxiv_2509_05039

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace

section IntuitiveDerivation

/-- Existence of a local $C^1$ implicit branch $\xi(t, x, v)$ solving $u(t, x, \xi) = v$
(`line 277`). -/
theorem exists_implicitBranch_of_ne_zero {d : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {ξ₀ v₀ : ℝ}
    (hu_cd : ContDiffAt ℝ 1
      (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ u p.1.1 p.1.2 p.2) ((t₀, x₀), ξ₀))
    (hu_eq : u t₀ x₀ ξ₀ = v₀) (hu_ξ : deriv (fun r ↦ u t₀ x₀ r) ξ₀ ≠ 0) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ, ξ t₀ x₀ v₀ = ξ₀ ∧
      (∀ᶠ q in 𝓝 ((t₀, x₀), v₀), u q.1.1 q.1.2 (ξ q.1.1 q.1.2 q.2) = q.2) ∧
      ∃ D : ((ℝ × EuclideanSpace ℝ (Fin d)) × ℝ) →L[ℝ] ℝ,
        HasStrictFDerivAt (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ ξ q.1.1 q.1.2 q.2)
          D ((t₀, x₀), v₀) := by
  let E₁ := (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ
  let f : E₁ → ℝ → ℝ := fun q r ↦ u q.1.1 q.1.2 r - q.2
  let g : E₁ × ℝ → ℝ := fun p ↦ f p.1 p.2
  have hg_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) g (((t₀, x₀), v₀), ξ₀) := by
    have h1 : ContDiffAt ℝ (1 : WithTop ℕ∞)
        (fun p : E₁ × ℝ ↦ ((p.1.1.1, p.1.1.2), p.2)) (((t₀, x₀), v₀), ξ₀) :=
      ((contDiffAt_fst.comp _ (contDiffAt_fst.comp _ contDiffAt_fst)).prodMk
        (contDiffAt_snd.comp _ (contDiffAt_fst.comp _ contDiffAt_fst))).prodMk contDiffAt_snd
    exact (hu_cd.comp (((t₀, x₀), v₀), ξ₀) h1).sub (contDiffAt_snd.comp _ contDiffAt_fst)
  have hg_fd : ∀ᶠ p in 𝓝 (((t₀, x₀), v₀), ξ₀), HasFDerivAt g (fderiv ℝ g p) p :=
    (hg_cd.eventually (by simp)).mono fun p hp ↦ (hp.differentiableAt one_ne_zero).hasFDerivAt
  let f₁ : E₁ → ℝ → E₁ →L[ℝ] ℝ :=
    fun q r ↦ (fderiv ℝ g (q, r)).comp (ContinuousLinearMap.inl ℝ E₁ ℝ)
  let f₂ : E₁ → ℝ → ℝ →L[ℝ] ℝ :=
    fun q r ↦ (fderiv ℝ g (q, r)).comp (ContinuousLinearMap.inr ℝ E₁ ℝ)
  have df₁ : ∀ᶠ p in 𝓝 (((t₀, x₀), v₀), ξ₀), HasFDerivAt (fun x ↦ f x p.2) (f₁ p.1 p.2) p.1 :=
    hg_fd.mono fun p hp ↦ show HasFDerivAt (g ∘ fun x ↦ (x, p.2)) _ p.1 from
      hp.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  have df₂ : ∀ᶠ p in 𝓝 (((t₀, x₀), v₀), ξ₀), HasFDerivAt (fun y ↦ f p.1 y) (f₂ p.1 p.2) p.2 :=
    hg_fd.mono fun p hp ↦ show HasFDerivAt (g ∘ fun y ↦ (p.1, y)) _ p.2 from
      hp.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have cf₁ : ContinuousAt (Function.uncurry f₁) (((t₀, x₀), v₀), ξ₀) :=
    ((ContinuousLinearMap.compL ℝ E₁ (E₁ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ E₁ ℝ)).continuous.continuousAt.comp
      (hg_cd.fderiv_right (m := 0) (by norm_num)).continuousAt
  have cf₂ : ContinuousAt (Function.uncurry f₂) (((t₀, x₀), v₀), ξ₀) :=
    ((ContinuousLinearMap.compL ℝ ℝ (E₁ × ℝ) ℝ).flip
      (ContinuousLinearMap.inr ℝ E₁ ℝ)).continuous.continuousAt.comp
      (hg_cd.fderiv_right (m := 0) (by norm_num)).continuousAt
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun r ↦ r * deriv (fun r ↦ u t₀ x₀ r) ξ₀
      invFun := fun r ↦ r * (deriv (fun r ↦ u t₀ x₀ r) ξ₀)⁻¹
      map_add' := fun a b ↦ add_mul a b _
      map_smul' := fun c a ↦ by simp [mul_assoc]
      left_inv := fun a ↦ by simp [mul_assoc, mul_inv_cancel₀ hu_ξ]
      right_inv := fun a ↦ by simp [mul_assoc, inv_mul_cancel₀ hu_ξ]
      continuous_toFun := continuous_mul_const _
      continuous_invFun := continuous_mul_const _ }
  have if₂ : (f₂ ((t₀, x₀), v₀) ξ₀).IsInvertible := by
    have hdu : DifferentiableAt ℝ (fun r ↦ u t₀ x₀ r) ξ₀ := by
      simpa only [f, sub_add_cancel] using (df₂.self_of_nhds).differentiableAt.add_const v₀
    have huniq := (df₂.self_of_nhds).unique (hdu.hasDerivAt.sub_const v₀).hasFDerivAt
    exact ⟨e, by ext; simp [huniq, e]⟩
  let ψ := implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂
  refine ⟨fun t x v ↦ ψ ((t, x), v), ?_, ?_, _,
    hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂⟩
  · simpa [ψ] using ((eventually_apply_eq_iff_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂
      if₂).self_of_nhds.mp rfl)
  · filter_upwards [eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂] with q hq
    simpa only [f, sub_eq_zero.mpr hu_eq, sub_eq_zero] using hq

private lemma branch_pt_diffs {d : ℕ} {ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : ℝ}
    (hξ_diff : DifferentiableAt ℝ (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ ξ q.1.1 q.1.2 q.2)
      ((t₀, x₀), v₀)) :
    DifferentiableAt ℝ (fun s ↦ ξ s x₀ v₀) t₀ ∧
    DifferentiableAt ℝ (fun z ↦ ξ t₀ z v₀) x₀ ∧
    DifferentiableAt ℝ (fun w ↦ ξ t₀ x₀ w) v₀ := by
  let Ξf : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ → ℝ := fun q ↦ ξ q.1.1 q.1.2 q.2
  have ht : DifferentiableAt ℝ (fun s : ℝ ↦ ((s, x₀), v₀)) t₀ :=
    ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x₀)).prodMk
      (differentiableAt_const v₀)
  have hx : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ ((t₀, z), v₀)) x₀ :=
    ((differentiableAt_const t₀).prodMk (differentiableAt_id (𝕜 := ℝ))).prodMk
      (differentiableAt_const v₀)
  have hv : DifferentiableAt ℝ (fun w : ℝ ↦ ((t₀, x₀), w)) v₀ :=
    (differentiableAt_const (t₀, x₀)).prodMk (differentiableAt_id (𝕜 := ℝ))
  exact ⟨hξ_diff.comp (g := Ξf) t₀ ht, hξ_diff.comp (g := Ξf) x₀ hx, hξ_diff.comp (g := Ξf) v₀ hv⟩

/-- Implicit partial derivatives (`line 277`). -/
theorem implicitBranch_derivs {d : ℕ} {u ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : ℝ}
    (hsol : ∀ᶠ q in 𝓝 ((t₀, x₀), v₀), u q.1.1 q.1.2 (ξ q.1.1 q.1.2 q.2) = q.2)
    (hu_diff : DifferentiableAt ℝ (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ u p.1.1 p.1.2 p.2)
      ((t₀, x₀), ξ t₀ x₀ v₀))
    (hξ_diff : DifferentiableAt ℝ (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ ξ q.1.1 q.1.2 q.2)
      ((t₀, x₀), v₀)) :
    let ξ₀ := ξ t₀ x₀ v₀; let u_ξ := deriv (fun r ↦ u t₀ x₀ r) ξ₀
    u_ξ * deriv (fun s ↦ ξ s x₀ v₀) t₀ = - deriv (fun s ↦ u s x₀ ξ₀) t₀ ∧
    u_ξ • gradient (fun z ↦ ξ t₀ z v₀) x₀ = - gradient (fun z ↦ u t₀ z ξ₀) x₀ ∧
    u_ξ * deriv (fun w ↦ ξ t₀ x₀ w) v₀ = 1 := by
  intro ξ₀ u_ξ
  let Uf : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ → ℝ := fun p ↦ u p.1.1 p.1.2 p.2
  have hu_r : DifferentiableAt ℝ (fun r ↦ u t₀ x₀ r) ξ₀ :=
    hu_diff.comp (g := Uf) ξ₀ ((differentiableAt_const (t₀, x₀)).prodMk differentiableAt_id)
  obtain ⟨hξ_t, hξ_x, hξ_v⟩ := branch_pt_diffs hξ_diff
  have hdr : fderiv ℝ Uf ((t₀, x₀), ξ₀) ((0, 0), 1) = u_ξ :=
    (hu_diff.hasFDerivAt.comp_hasDerivAt ξ₀
      ((hasDerivAt_const ξ₀ (t₀, x₀)).prodMk (hasDerivAt_id ξ₀))).deriv.symm
  have hsol_t : (fun s ↦ u s x₀ (ξ s x₀ v₀)) =ᶠ[𝓝 t₀] fun _ ↦ v₀ :=
    ((continuousAt_id.prodMk continuousAt_const).prodMk continuousAt_const).tendsto.eventually hsol
  have hcomp_t : deriv (fun s ↦ u s x₀ (ξ s x₀ v₀)) t₀ =
      deriv (fun s ↦ u s x₀ ξ₀) t₀ + u_ξ * deriv (fun s ↦ ξ s x₀ v₀) t₀ := by
    have h1 : deriv (fun s ↦ u s x₀ (ξ s x₀ v₀)) t₀ =
        fderiv ℝ Uf ((t₀, x₀), ξ₀) ((1, 0), deriv (fun s ↦ ξ s x₀ v₀) t₀) := by
      simpa only [Function.comp_def, id_eq] using (hu_diff.hasFDerivAt.comp_hasDerivAt t₀
        (((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)).prodMk hξ_t.hasDerivAt)).deriv
    have hvec : (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d))), deriv (fun s ↦ ξ s x₀ v₀) t₀) =
        ((1, 0), 0) + (deriv (fun s ↦ ξ s x₀ v₀) t₀) • ((0, 0), 1) := by ext <;> simp
    have hdt_p : fderiv ℝ Uf ((t₀, x₀), ξ₀) ((1, 0), 0) = deriv (fun s ↦ u s x₀ ξ₀) t₀ := by
      simpa only [Function.comp_def, id_eq] using (hu_diff.hasFDerivAt.comp_hasDerivAt t₀
        (((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)).prodMk
          (hasDerivAt_const t₀ ξ₀))).deriv.symm
    rw [h1, hvec, map_add, map_smul, smul_eq_mul, hdt_p, hdr, mul_comm]
  have hsol_x : (fun z ↦ u t₀ z (ξ t₀ z v₀)) =ᶠ[𝓝 x₀] fun _ ↦ v₀ :=
    ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const).tendsto.eventually hsol
  have hcomp_x : ∀ y, fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ z v₀)) x₀ y =
      fderiv ℝ (fun z ↦ u t₀ z ξ₀) x₀ y + u_ξ * fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y := fun y ↦ by
    have hc : fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ z v₀)) x₀ =
        (fderiv ℝ Uf ((t₀, x₀), ξ₀)).comp
          (((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).prod
            (fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀)) := by
      simpa only [Function.comp_def, id_eq] using (hu_diff.hasFDerivAt.comp x₀
        (((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)).prodMk hξ_x.hasFDerivAt)).fderiv
    have hvec : (((0 : ℝ), y), fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y) =
        ((0, y), 0) + (fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y) • ((0, 0), 1) := by ext <;> simp
    have hdx_p : fderiv ℝ Uf ((t₀, x₀), ξ₀) ((0, y), 0) = fderiv ℝ (fun z ↦ u t₀ z ξ₀) x₀ y := by
      have hc' : HasFDerivAt (fun z ↦ u t₀ z ξ₀)
          ((fderiv ℝ Uf ((t₀, x₀), ξ₀)).comp
            (((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))).prod 0)) x₀ :=
        show HasFDerivAt (Uf ∘ fun z ↦ ((t₀, z), ξ₀)) _ x₀ from
          hu_diff.hasFDerivAt.comp x₀
            (((hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)).prodMk
              (hasFDerivAt_const ξ₀ x₀))
      simpa using congrFun (congrArg DFunLike.coe hc'.fderiv.symm) y
    rw [hc]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, zero_apply]
    rw [hvec, map_add, map_smul, smul_eq_mul, hdx_p, hdr, mul_comm]
  have hsol_v : (fun w ↦ u t₀ x₀ (ξ t₀ x₀ w)) =ᶠ[𝓝 v₀] fun w ↦ w :=
    ((continuousAt_const.prodMk continuousAt_const).prodMk continuousAt_id).tendsto.eventually hsol
  refine ⟨by linarith [hsol_t.deriv_eq, deriv_const t₀ v₀], ?_, ?_⟩
  · apply ext_inner_right ℝ; intro y
    rw [real_inner_smul_left, inner_neg_left, inner_gradient_left, inner_gradient_left]
    have hdx0 : fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ z v₀)) x₀ y = 0 := by
      rw [hsol_x.fderiv_eq]; simp
    linarith [hdx0, hcomp_x y]
  · have hdv1 : deriv (fun w ↦ u t₀ x₀ (ξ t₀ x₀ w)) v₀ = 1 := by
      rw [hsol_v.deriv_eq, deriv_id'']
    have hchain_v : deriv (fun w ↦ u t₀ x₀ (ξ t₀ x₀ w)) v₀ =
        u_ξ * deriv (fun w ↦ ξ t₀ x₀ w) v₀ := (hu_r.hasDerivAt.comp v₀ hξ_v.hasDerivAt).deriv
    linarith

private lemma sgn_mul_inv {r : ℝ} (hr : r ≠ 0) : (if 0 < r then (1 : ℝ) else -1) * r⁻¹ = |r|⁻¹ := by
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · have hneg : r < 0 := lt_of_le_of_ne (le_of_not_gt h) hr
    rw [abs_of_neg hneg, ← neg_inv]; ring

private lemma branch_integral_derivs {d : ℕ} {u ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {I : ℝ → ℝ} {p : ℝ → ℝ} {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : ℝ}
    (hsol : ∀ᶠ q in 𝓝 ((t₀, x₀), v₀), u q.1.1 q.1.2 (ξ q.1.1 q.1.2 q.2) = q.2)
    (hu_diff : DifferentiableAt ℝ (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ u p.1.1 p.1.2 p.2)
      ((t₀, x₀), ξ t₀ x₀ v₀))
    (hξ_diff : DifferentiableAt ℝ (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ ξ q.1.1 q.1.2 q.2)
      ((t₀, x₀), v₀))
    (hu_ξ : deriv (fun r ↦ u t₀ x₀ r) (ξ t₀ x₀ v₀) ≠ 0)
    (hI : HasDerivAt I (p (ξ t₀ x₀ v₀)) (ξ t₀ x₀ v₀)) :
    let u_ξ := deriv (fun r ↦ u t₀ x₀ r) (ξ t₀ x₀ v₀)
    let w := p (ξ t₀ x₀ v₀) * |u_ξ|⁻¹
    let sgn := if 0 < u_ξ then (1 : ℝ) else -1
    HasDerivAt (fun v ↦ sgn * I (ξ t₀ x₀ v)) w v₀ ∧
    HasDerivAt (fun s ↦ sgn * I (ξ s x₀ v₀)) (- deriv (fun s ↦ u s x₀ (ξ t₀ x₀ v₀)) t₀ * w) t₀ ∧
    HasFDerivAt (fun z ↦ sgn * I (ξ t₀ z v₀))
      ((- w) • fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ x₀ v₀)) x₀) x₀ := by
  intro u_ξ w sgn
  have ⟨hdt, hdx_br, hdv⟩ := implicitBranch_derivs hsol hu_diff hξ_diff
  obtain ⟨hξ_t, hξ_x, hξ_v⟩ := branch_pt_diffs hξ_diff
  refine ⟨((hI.comp v₀ hξ_v.hasDerivAt).const_mul sgn).congr_deriv ?_,
    ((hI.comp t₀ hξ_t.hasDerivAt).const_mul sgn).congr_deriv ?_,
    ((hI.comp_hasFDerivAt x₀ hξ_x.hasFDerivAt).const_mul sgn).congr_fderiv ?_⟩
  · have hv' : deriv (fun v ↦ ξ t₀ x₀ v) v₀ = u_ξ⁻¹ :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hdv)
    calc sgn * (p (ξ t₀ x₀ v₀) * deriv (fun v ↦ ξ t₀ x₀ v) v₀)
        = p (ξ t₀ x₀ v₀) * (sgn * u_ξ⁻¹) := by rw [hv']; ring
      _ = w := by rw [sgn_mul_inv hu_ξ]
  · have hdt' : deriv (fun s ↦ ξ s x₀ v₀) t₀ =
        - deriv (fun s ↦ u s x₀ (ξ t₀ x₀ v₀)) t₀ * u_ξ⁻¹ := by
      have hdt0 : u_ξ * deriv (fun s ↦ ξ s x₀ v₀) t₀ = - deriv (fun s ↦ u s x₀ (ξ t₀ x₀ v₀)) t₀ :=
        hdt
      calc deriv (fun s ↦ ξ s x₀ v₀) t₀ = u_ξ⁻¹ * (u_ξ * deriv (fun s ↦ ξ s x₀ v₀) t₀) := by
            rw [← mul_assoc, inv_mul_cancel₀ hu_ξ, one_mul]
        _ = - deriv (fun s ↦ u s x₀ (ξ t₀ x₀ v₀)) t₀ * u_ξ⁻¹ := by rw [hdt0]; ring
    rw [hdt']
    calc sgn * (p (ξ t₀ x₀ v₀) * (-deriv (fun s ↦ u s x₀ (ξ t₀ x₀ v₀)) t₀ * u_ξ⁻¹))
        = -deriv (fun s ↦ u s x₀ (ξ t₀ x₀ v₀)) t₀ * p (ξ t₀ x₀ v₀) * (sgn * u_ξ⁻¹) := by ring
      _ = -deriv (fun s ↦ u s x₀ (ξ t₀ x₀ v₀)) t₀ * w := by rw [sgn_mul_inv hu_ξ]; ring
  · ext y; simp only [smul_apply, smul_eq_mul]
    have hy : u_ξ * fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y =
        - fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ x₀ v₀)) x₀ y := by
      simpa [real_inner_smul_left, inner_neg_left, inner_gradient_left] using
        congrArg (fun v ↦ ⟪v, y⟫_ℝ) hdx_br
    have hfx : fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y =
        - fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ x₀ v₀)) x₀ y * u_ξ⁻¹ := by
      calc fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y
          = u_ξ⁻¹ * (u_ξ * fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y) := by
              rw [← mul_assoc, inv_mul_cancel₀ hu_ξ, one_mul]
        _ = - fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ x₀ v₀)) x₀ y * u_ξ⁻¹ := by rw [hy]; ring
    calc sgn * (p (ξ t₀ x₀ v₀) * fderiv ℝ (fun z ↦ ξ t₀ z v₀) x₀ y)
        = - (p (ξ t₀ x₀ v₀) * (sgn * u_ξ⁻¹)) *
            fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ x₀ v₀)) x₀ y := by rw [hfx]; ring
      _ = -w * fderiv ℝ (fun z ↦ u t₀ z (ξ t₀ x₀ v₀)) x₀ y := by rw [sgn_mul_inv hu_ξ]

/-- Single-branch CDF derivatives (`lines 275, 280–282` for $M = 1$). -/
theorem singleBranchCDF_derivs {d : ℕ} {u ξ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {p F : ℝ → ℝ} {F_cdf : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : ℝ}
    (hsol : ∀ᶠ q in 𝓝 ((t₀, x₀), v₀), u q.1.1 q.1.2 (ξ q.1.1 q.1.2 q.2) = q.2)
    (hu_diff : DifferentiableAt ℝ (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ u p.1.1 p.1.2 p.2)
      ((t₀, x₀), ξ t₀ x₀ v₀))
    (hξ_diff : DifferentiableAt ℝ (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ ξ q.1.1 q.1.2 q.2)
      ((t₀, x₀), v₀))
    (hu_ξ : deriv (fun r ↦ u t₀ x₀ r) (ξ t₀ x₀ v₀) ≠ 0)
    (hF_int : HasDerivAt F (p (ξ t₀ x₀ v₀)) (ξ t₀ x₀ v₀))
    (hF_rep : ∀ t x v, F_cdf t x v =
      if 0 < deriv (fun r ↦ u t₀ x₀ r) (ξ t₀ x₀ v₀) then F (ξ t x v) else 1 - F (ξ t x v)) :
    let ξ₀ := ξ t₀ x₀ v₀; let w := p ξ₀ * |deriv (fun r ↦ u t₀ x₀ r) ξ₀|⁻¹
    deriv (fun v ↦ F_cdf t₀ x₀ v) v₀ = w ∧
    deriv (fun s ↦ F_cdf s x₀ v₀) t₀ = - deriv (fun s ↦ u s x₀ ξ₀) t₀ * w ∧
    gradient (fun z ↦ F_cdf t₀ z v₀) x₀ = (- w) • gradient (fun z ↦ u t₀ z ξ₀) x₀ := by
  intro ξ₀ w
  have ⟨hdv, hdt, hdx⟩ := branch_integral_derivs hsol hu_diff hξ_diff hu_ξ hF_int
  let u_ξ := deriv (fun r ↦ u t₀ x₀ r) ξ₀
  have hrep_eq : ∀ t x v, F_cdf t x v =
      (if 0 < u_ξ then (0 : ℝ) else 1) + (if 0 < u_ξ then 1 else -1) * F (ξ t x v) := fun t x v ↦ by
    by_cases hp : 0 < u_ξ <;> simp [hF_rep t x v, u_ξ, ξ₀, hp]; ring
  simp_rw [hrep_eq]
  refine ⟨(hdv.const_add _).deriv, (hdt.const_add _).deriv, ?_⟩
  apply ext_inner_right ℝ; intro y
  rw [inner_gradient_left, (hdx.const_add _).fderiv, real_inner_smul_left,
    smul_apply, smul_eq_mul, inner_gradient_left]

/-- Multi-branch CDF derivatives (`lines 275, 280–282` for $M$ branches). -/
theorem multiBranchCDF_derivs {d M : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ξ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {p : ℝ → ℝ} {C₀ a₀ : ℝ} {F_cdf : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : ℝ}
    (hsol : ∀ k : Fin M, ∀ᶠ q in 𝓝 ((t₀, x₀), v₀), u q.1.1 q.1.2 (ξ k q.1.1 q.1.2 q.2) = q.2)
    (hu_diff : ∀ k : Fin M, DifferentiableAt ℝ
      (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ u p.1.1 p.1.2 p.2) ((t₀, x₀), ξ k t₀ x₀ v₀))
    (hξ_diff : ∀ k : Fin M, DifferentiableAt ℝ
      (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ ξ k q.1.1 q.1.2 q.2) ((t₀, x₀), v₀))
    (hu_ξ : ∀ k : Fin M, deriv (fun r ↦ u t₀ x₀ r) (ξ k t₀ x₀ v₀) ≠ 0) (hp_cont : Continuous p)
    (hF_rep : ∀ t x v, F_cdf t x v = C₀ + ∑ k : Fin M,
      (if 0 < deriv (fun r ↦ u t₀ x₀ r) (ξ k t₀ x₀ v₀) then (1 : ℝ) else -1) *
        ∫ z in a₀..(ξ k t x v), p z) :
    let u_ξ := fun k : Fin M ↦ deriv (fun r ↦ u t₀ x₀ r) (ξ k t₀ x₀ v₀)
    let w := fun k : Fin M ↦ p (ξ k t₀ x₀ v₀) * |u_ξ k|⁻¹
    deriv (fun v ↦ F_cdf t₀ x₀ v) v₀ = ∑ k : Fin M, w k ∧
    deriv (fun s ↦ F_cdf s x₀ v₀) t₀ =
      - ∑ k : Fin M, deriv (fun s ↦ u s x₀ (ξ k t₀ x₀ v₀)) t₀ * w k ∧
    gradient (fun z ↦ F_cdf t₀ z v₀) x₀ =
      - ∑ k : Fin M, w k • gradient (fun z ↦ u t₀ z (ξ k t₀ x₀ v₀)) x₀ := by
  intro u_ξ w
  have hI : ∀ r, HasDerivAt (fun r ↦ ∫ z in a₀..r, p z) (p r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable a₀ r)
      hp_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hp_cont.continuousAt
  have ht : ∀ k, _ := fun k ↦
    branch_integral_derivs (hsol k) (hu_diff k) (hξ_diff k) (hu_ξ k) (hI (ξ k t₀ x₀ v₀))
  simp_rw [hF_rep]
  refine ⟨((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (ht k).1).const_add C₀).deriv, ?_, ?_⟩
  · rw [((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (ht k).2.1).const_add C₀).deriv,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · have hfd := (HasFDerivAt.fun_sum (u := Finset.univ)
      (A := fun k z ↦ (if 0 < u_ξ k then (1 : ℝ) else -1) * ∫ z in a₀..(ξ k t₀ z v₀), p z)
      fun k _ ↦ (ht k).2.2).const_add C₀
    apply ext_inner_right ℝ; intro y
    rw [inner_gradient_left, hfd.fderiv, sum_apply, inner_neg_left,
      sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [w, u_ξ, smul_apply, smul_eq_mul, real_inner_smul_left, inner_gradient_left]

/-- Intuitive PDE identity (`eq:F_eq_int`, line 286). -/
theorem cdf_branch_pde_eq_int {d M : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {u lap : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {ξ : Fin M → ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {p : ℝ → ℝ} {C₀ a₀ : ℝ} {F_cdf : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ ε : ℝ}
    (hsol : ∀ k : Fin M, ∀ᶠ q in 𝓝 ((t₀, x₀), v₀), u q.1.1 q.1.2 (ξ k q.1.1 q.1.2 q.2) = q.2)
    (hu_diff : ∀ k : Fin M, DifferentiableAt ℝ
      (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ u p.1.1 p.1.2 p.2) ((t₀, x₀), ξ k t₀ x₀ v₀))
    (hξ_diff : ∀ k : Fin M, DifferentiableAt ℝ
      (fun q : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ ↦ ξ k q.1.1 q.1.2 q.2) ((t₀, x₀), v₀))
    (hu_ξ : ∀ k : Fin M, deriv (fun r ↦ u t₀ x₀ r) (ξ k t₀ x₀ v₀) ≠ 0) (hp_cont : Continuous p)
    (hF_rep : ∀ t x v, F_cdf t x v = C₀ + ∑ k : Fin M,
      (if 0 < deriv (fun r ↦ u t₀ x₀ r) (ξ k t₀ x₀ v₀) then (1 : ℝ) else -1) *
        ∫ z in a₀..(ξ k t x v), p z)
    (hpde : ∀ k : Fin M, deriv (fun s ↦ u s x₀ (ξ k t₀ x₀ v₀)) t₀ +
      ⟪deriv g (u t₀ x₀ (ξ k t₀ x₀ v₀)), gradient (fun z ↦ u t₀ z (ξ k t₀ x₀ v₀)) x₀⟫_ℝ =
        ε * lap t₀ x₀ (ξ k t₀ x₀ v₀)) :
    -(deriv (fun s ↦ F_cdf s x₀ v₀) t₀ + ⟪deriv g v₀, gradient (fun z ↦ F_cdf t₀ z v₀) x₀⟫_ℝ) =
      ε * ∑ k : Fin M, lap t₀ x₀ (ξ k t₀ x₀ v₀) * p (ξ k t₀ x₀ v₀) *
        |deriv (fun r ↦ u t₀ x₀ r) (ξ k t₀ x₀ v₀)|⁻¹ := by
  have ⟨_, hdt, hdx⟩ := multiBranchCDF_derivs hsol hu_diff hξ_diff hu_ξ hp_cont hF_rep
  rw [hdt, hdx, inner_neg_right, inner_sum]
  simp_rw [real_inner_smul_right]
  rw [neg_add, neg_neg, neg_neg, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpk := hpde k; rw [(hsol k).self_of_nhds] at hpk
  linear_combination (p (ξ k t₀ x₀ v₀) * |deriv (fun r ↦ u t₀ x₀ r) (ξ k t₀ x₀ v₀)|⁻¹) * hpk

/-- Change-of-variables branch sum equality with conditional expectation (`lines 292–297`). -/
theorem branch_sum_eq_condExp_density {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {P : Measure Ω} {ξ_rv : Ω → ℝ} {p : ℝ → ℝ}
    (hp_meas : AEMeasurable p volume) (hp_nn : 0 ≤ᵐ[volume] p)
    (hξ : HasLaw ξ_rv (volume.withDensity fun z ↦ ENNReal.ofReal (p z)) P)
    {u u' lap : ℝ → ℝ} (hu_meas : Measurable u) (hlap_meas : Measurable lap)
    {I : Fin M → Set ℝ} (hI_meas : ∀ k, MeasurableSet (I k))
    (hI_disj : Pairwise fun k l ↦ Disjoint (I k) (I l))
    (hI_cov : ∀ᵐ z ∂volume, p z ≠ 0 → z ∈ ⋃ k, I k)
    (hu_deriv : ∀ k, ∀ z ∈ I k, HasDerivAt u (u' z) z) (hu_inj : ∀ k, Set.InjOn u (I k))
    (hu' : ∀ k, ∀ z ∈ I k, u' z ≠ 0) (hIm : ∀ k, MeasurableSet (u '' I k))
    {ξ_br : Fin M → ℝ → ℝ} (hbr : ∀ k, ∀ z ∈ I k, ξ_br k (u z) = z)
    (ε : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hint : IntegrableOn (fun z ↦ (ε * lap z) * p z) (u ⁻¹' S)) :
    ∫ ω in (fun ω ↦ u (ξ_rv ω)) ⁻¹' S, ε * lap (ξ_rv ω) ∂P =
      ∫ v in S, ∑ k : Fin M, (u '' I k).indicator
        (fun w ↦ ε * lap (ξ_br k w) * p (ξ_br k w) * |u' (ξ_br k w)|⁻¹) v := by
  have huS : MeasurableSet (u ⁻¹' S) := hS.preimage hu_meas
  rw [show (fun ω ↦ u (ξ_rv ω)) ⁻¹' S = ξ_rv ⁻¹' (u ⁻¹' S) from rfl,
    ← setIntegral_map (f := fun z ↦ ε * lap z) huS
      (measurable_const.mul hlap_meas).aestronglyMeasurable hξ.aemeasurable,
    hξ.map_eq, ← integral_indicator huS,
    TauCeti.Probability.integral_withDensity_ofReal hp_meas hp_nn]
  simp_rw [smul_eq_mul]
  have hcongr : (fun z ↦ p z * (u ⁻¹' S).indicator (fun z ↦ ε * lap z) z) =ᵐ[volume]
      (⋃ k, I k ∩ u ⁻¹' S).indicator (fun z ↦ (ε * lap z) * p z) := by
    filter_upwards [hI_cov] with z hcov
    by_cases h1 : z ∈ u ⁻¹' S
    · by_cases h2 : z ∈ ⋃ k, I k
      · obtain ⟨k, hk⟩ := mem_iUnion.mp h2
        have h2' : z ∈ ⋃ k, I k ∩ u ⁻¹' S := mem_iUnion.mpr ⟨k, hk, h1⟩
        simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2']; ring
      · have hp0 : p z = 0 := by_contra fun hne ↦ h2 (hcov hne)
        have h2' : z ∉ ⋃ k, I k ∩ u ⁻¹' S := fun h ↦
          h2 (mem_iUnion.mpr ⟨(mem_iUnion.mp h).choose, (mem_iUnion.mp h).choose_spec.1⟩)
        simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2', hp0, zero_mul]
    · have h2' : z ∉ ⋃ k, I k ∩ u ⁻¹' S := fun h ↦ h1 (mem_iUnion.mp h).choose_spec.2
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2', mul_zero]
  rw [integral_congr_ae hcongr,
    integral_indicator (MeasurableSet.iUnion fun k ↦ (hI_meas k).inter huS)]
  have hinter : ∫ z in ⋃ k, I k ∩ u ⁻¹' S, (ε * lap z) * p z =
      ∑ k : Fin M, ∫ z in I k ∩ u ⁻¹' S, (ε * lap z) * p z := by
    have hunion : IntegrableOn (fun z ↦ (ε * lap z) * p z) (⋃ k, I k ∩ u ⁻¹' S) := by
      have hfin : ∀ s : Finset (Fin M),
          IntegrableOn (fun z ↦ (ε * lap z) * p z) (⋃ k ∈ s, I k ∩ u ⁻¹' S) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s _ ih =>
          rw [Finset.set_biUnion_insert]; exact (hint.mono_set inter_subset_right).union ih
      simpa using hfin Finset.univ
    rw [integral_iUnion (fun k ↦ (hI_meas k).inter huS)
      (fun k l hkl ↦ (hI_disj hkl).mono inter_subset_left inter_subset_left) hunion, tsum_fintype]
  have hbranch : ∀ k : Fin M, ∫ z in I k ∩ u ⁻¹' S, (ε * lap z) * p z =
      ∫ v in S, (u '' I k).indicator
        (fun w ↦ ε * lap (ξ_br k w) * p (ξ_br k w) * |u' (ξ_br k w)|⁻¹) v := fun k ↦ by
    have himg : u '' (I k ∩ u ⁻¹' S) = S ∩ u '' I k := by rw [Set.image_inter_preimage, inter_comm]
    have hk_eq : ∫ z in I k ∩ u ⁻¹' S, (ε * lap z) * p z =
        ∫ v in u '' (I k ∩ u ⁻¹' S), ε * lap (ξ_br k v) * p (ξ_br k v) * |u' (ξ_br k v)|⁻¹ := by
      rw [integral_image_eq_integral_abs_deriv_smul ((hI_meas k).inter huS)
        (fun z hz ↦ (hu_deriv k z hz.1).hasDerivWithinAt) ((hu_inj k).mono inter_subset_left)]
      refine setIntegral_congr_ae ((hI_meas k).inter huS) (Eventually.of_forall fun z hz ↦ ?_)
      simp only [smul_eq_mul, hbr k z hz.1]; field_simp [abs_ne_zero.mpr (hu' k z hz.1)]
    rw [hk_eq, himg, ← setIntegral_indicator (hIm k)]
  have hint_br : ∀ k : Fin M, IntegrableOn ((u '' I k).indicator
      (fun w ↦ ε * lap (ξ_br k w) * p (ξ_br k w) * |u' (ξ_br k w)|⁻¹)) S := fun k ↦ by
    rw [integrableOn_indicator_iff (hIm k).nullMeasurableSet, ← Set.image_inter_preimage,
      integrableOn_image_iff_integrableOn_abs_deriv_smul ((hI_meas k).inter huS)
        (fun z hz ↦ (hu_deriv k z hz.1).hasDerivWithinAt) ((hu_inj k).mono inter_subset_left)]
    refine (hint.mono_set inter_subset_right).congr_fun (fun z hz ↦ ?_) ((hI_meas k).inter huS)
    simp only [smul_eq_mul, hbr k z hz.1]; field_simp [abs_ne_zero.mpr (hu' k z hz.1)]
  rw [hinter, integral_finsetSum Finset.univ fun k _ ↦ hint_br k]
  exact Finset.sum_congr rfl fun k _ ↦ hbranch k

end IntuitiveDerivation
end Papers.arxiv_2509_05039
end
