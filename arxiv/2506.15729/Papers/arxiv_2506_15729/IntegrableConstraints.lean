module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the transpositional
   relation for nonholonomic systems", arXiv:2506.15729 (v1), https://arxiv.org/abs/2506.15729.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Papers.arxiv_2506_15729.LinearConstraints
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exact and Integrating-Factor Constraints (`arXiv:2506.15729v1`, §§3.1.3–3.1.4)

This module formalizes Subsections 3.1.3–3.1.4 (`transp3arxive.tex:1062-1256`) of Federico
Talamucci, *On the transpositional relation for nonholonomic systems* (`arXiv:2506.15729v1`).

## Main declarations

- `Papers.«arxiv-2506.15729».exactConstraint`, `Papers.«arxiv-2506.15729».velDeriv_exactConstraint`,
  `Papers.«arxiv-2506.15729».deriv_configCoordDeriv_eq_coordDeriv_exactConstraint`,
  `Papers.«arxiv-2506.15729».lagrangianDeriv_exactConstraint_eq_zero`,
  `Papers.«arxiv-2506.15729».transpositional_rule_exactConstraint`,
  `Papers.«arxiv-2506.15729».remark6_configFirstVar_commutation`,
  `Papers.«arxiv-2506.15729».property3_exactConstraint_commutation`: exact (integrable) constraints
  (`\label{rele}`, `\label{derlagre}`, `\label{transprulee}`, Remark 6, Property 3).
- `Papers.«arxiv-2506.15729».HasIntegratingFactor`,
  `Papers.«arxiv-2506.15729».integratingFactor_coeff_relations`,
  `Papers.«arxiv-2506.15729».integratingFactor_closure_conditions`,
  `Papers.«arxiv-2506.15729».property4_lagrangianDeriv_integratingFactor`,
  `Papers.«arxiv-2506.15729».corollary2_on_constraint_surface`,
  `Papers.«arxiv-2506.15729».remark8_const_integratingFactor`,
  `Papers.«arxiv-2506.15729».prop7_sum_lagrangianDeriv_eq_zero_of_conditionA`,
  `Papers.«arxiv-2506.15729».remark9_cetaev_exact_relation`,
  `Papers.«arxiv-2506.15729».example_2d_integrating_factor`: integrable constraints via an
  integrating factor (`\label{gif}`–`\label{derlagrsif}`, Remarks 7–9, Property 4, Corollary 2,
  Proposition 7, and the planar integrating-factor example).

## Source correspondence

- `transp3arxive.tex:1062-1127` (`\label{rele}`–`\label{transprulee}`, Remark 6, Property 3):
  exact constraints, vanishing Lagrangian derivatives, and commutation of `d/dt` and `δ^(v)`.
- `transp3arxive.tex:1129-1256` (`\label{gif}`–`\label{derlagrsif}`, Remarks 7–9, Property 4,
  Corollary 2, Proposition 7): constraints integrable via an integrating factor.
-/

public section

namespace Papers.arxiv_2506_15729

open scoped InnerProductSpace

/-! ### Private Second-Derivative & Chain-Rule Helpers -/

private lemma configTimeDeriv_eq_fderiv_prod {n : ℕ} (f : ConfigFunc n) (t : ℝ)
    (q : ConfigSpace n)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) :
    configTimeDeriv f t q =
      fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q) (1, 0) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, q)) ((1 : ℝ), (0 : ConfigSpace n)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have hcomp : HasDerivAt ((fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) ∘ fun s : ℝ ↦ (s, q))
      (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q) (1, 0)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hpath
  exact hcomp.deriv

private lemma configCoordDeriv_eq_fderiv_prod {n : ℕ} (f : ConfigFunc n) (t : ℝ)
    (q : ConfigSpace n) (i : Fin n)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) :
    configCoordDeriv f t q i =
      fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q) (0, EuclideanSpace.single i 1) :=
  congrArg (fun L : ConfigSpace n →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    (hf.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)).fderiv

private lemma hasDerivAt_configFunc_traj {n : ℕ} {f : ConfigFunc n} {q : ℝ → ConfigSpace n}
    {t : ℝ} (hf : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (fun s : ℝ ↦ f s (q s))
      (configTimeDeriv f t (q t) +
        ∑ i : Fin n, configCoordDeriv f t (q t) i * deriv q t i) t := by
  set Φ : ℝ × ConfigSpace n → ℝ := fun p ↦ f p.1 p.2
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, q s)) ((1 : ℝ), deriv q t) t :=
    (hasDerivAt_id t).prodMk hq.hasDerivAt
  have hcomp : HasDerivAt (Φ ∘ fun s : ℝ ↦ (s, q s)) (fderiv ℝ Φ (t, q t) (1, deriv q t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt t hpath
  have hcoord : fderiv ℝ Φ (t, q t) (0, deriv q t) =
      ∑ i : Fin n, configCoordDeriv f t (q t) i * deriv q t i := by
    have hcomp_q : fderiv ℝ (fun x : ConfigSpace n ↦ f t x) (q t) =
        (fderiv ℝ Φ (t, q t)).comp (ContinuousLinearMap.inr ℝ ℝ (ConfigSpace n)) :=
      (hf.hasFDerivAt.comp (q t) (hasFDerivAt_prodMk_right t (q t))).fderiv
    simpa [hcomp_q, configCoordDeriv_def] using
      clm_apply_eq_sum_single (fderiv ℝ (fun x : ConfigSpace n ↦ f t x) (q t)) (deriv q t)
  have hlin : fderiv ℝ Φ (t, q t) (1, deriv q t) =
      configTimeDeriv f t (q t) +
        ∑ i : Fin n, configCoordDeriv f t (q t) i * deriv q t i := by
    have hsplit : ((1 : ℝ), deriv q t) = ((1 : ℝ), (0 : ConfigSpace n)) + ((0 : ℝ), deriv q t) := by
      ext <;> simp
    rw [hsplit, map_add, configTimeDeriv_eq_fderiv_prod f t (q t) hf, hcoord]
  simpa [Φ, Function.comp_def, hlin] using hcomp

private lemma hasFDerivAt_fderiv_apply_prod_right {n : ℕ} {f : ConfigFunc n} {t : ℝ}
    {q : ConfigSpace n}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q))
    (w : ℝ × ConfigSpace n) :
    HasFDerivAt
      (fun x : ConfigSpace n ↦
        fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, x) w)
      (((ContinuousLinearMap.apply ℝ ℝ w).comp
        (fderiv ℝ (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2)) (t, q))).comp
        (ContinuousLinearMap.inr ℝ ℝ (ConfigSpace n))) q := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2)) (t, q) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt
      ((fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2)) ∘ fun x : ConfigSpace n ↦ (t, x))
      ((fderiv ℝ (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2)) (t, q)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ConfigSpace n))) q :=
    hf'.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q h1

private lemma eventually_differentiableAt_prod_right {n : ℕ} {f : ConfigFunc n} {t : ℝ}
    {q : ConfigSpace n}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) :
    ∀ᶠ x in nhds q, DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, x) := by
  have hcont : ContinuousAt (fun x : ConfigSpace n ↦ (t, x)) q :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hcont.tendsto.eventually
    (hf.eventually (by decide))] with x hx
  exact hx.differentiableAt (by norm_num)

private lemma differentiableAt_configTimeDeriv_of_contDiffAt2 {n : ℕ} {f : ConfigFunc n} {t : ℝ}
    {q : ConfigSpace n}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) :
    DifferentiableAt ℝ (fun x : ConfigSpace n ↦ configTimeDeriv f t x) q := by
  have hev : (fun x : ConfigSpace n ↦ configTimeDeriv f t x) =ᶠ[nhds q]
      fun x : ConfigSpace n ↦
        fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, x) ((1 : ℝ), (0 : ConfigSpace n)) := by
    filter_upwards [eventually_differentiableAt_prod_right hf] with x hx
    exact configTimeDeriv_eq_fderiv_prod f t x hx
  exact (hasFDerivAt_fderiv_apply_prod_right hf
    ((1 : ℝ), (0 : ConfigSpace n))).differentiableAt.congr_of_eventuallyEq hev

private lemma fderiv_configTimeDeriv_single {n : ℕ} {f : ConfigFunc n} {t : ℝ}
    {q : ConfigSpace n}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) (i : Fin n) :
    fderiv ℝ (fun x : ConfigSpace n ↦ configTimeDeriv f t x) q (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2)) (t, q)
        (0, EuclideanSpace.single i 1) (1, 0) := by
  have hev : (fun x : ConfigSpace n ↦ configTimeDeriv f t x) =ᶠ[nhds q]
      fun x : ConfigSpace n ↦
        fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, x) ((1 : ℝ), (0 : ConfigSpace n)) := by
    filter_upwards [eventually_differentiableAt_prod_right hf] with x hx
    exact configTimeDeriv_eq_fderiv_prod f t x hx
  rw [hev.fderiv_eq, (hasFDerivAt_fderiv_apply_prod_right hf ((1 : ℝ), (0 : ConfigSpace n))).fderiv]
  rfl

private lemma differentiableAt_configCoordDeriv_of_contDiffAt2 {n : ℕ} {f : ConfigFunc n} {t : ℝ}
    {q : ConfigSpace n}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) (j : Fin n) :
    DifferentiableAt ℝ (fun x : ConfigSpace n ↦ configCoordDeriv f t x j) q := by
  have hev : (fun x : ConfigSpace n ↦ configCoordDeriv f t x j) =ᶠ[nhds q]
      fun x : ConfigSpace n ↦
        fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, x) (0, EuclideanSpace.single j 1) := by
    filter_upwards [eventually_differentiableAt_prod_right hf] with x hx
    exact configCoordDeriv_eq_fderiv_prod f t x j hx
  exact (hasFDerivAt_fderiv_apply_prod_right hf
    (0, EuclideanSpace.single j 1)).differentiableAt.congr_of_eventuallyEq hev

private lemma fderiv_configCoordDeriv_single {n : ℕ} {f : ConfigFunc n} {t : ℝ}
    {q : ConfigSpace n}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q)) (j i : Fin n) :
    fderiv ℝ (fun x : ConfigSpace n ↦ configCoordDeriv f t x j) q (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2)) (t, q)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) := by
  have hev : (fun x : ConfigSpace n ↦ configCoordDeriv f t x j) =ᶠ[nhds q]
      fun x : ConfigSpace n ↦
        fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, x) (0, EuclideanSpace.single j 1) := by
    filter_upwards [eventually_differentiableAt_prod_right hf] with x hx
    exact configCoordDeriv_eq_fderiv_prod f t x j hx
  rw [hev.fderiv_eq, (hasFDerivAt_fderiv_apply_prod_right hf (0, EuclideanSpace.single j 1)).fderiv]
  rfl

private lemma hasDerivAt_configCoordDeriv_traj {n : ℕ} {f : ConfigFunc n}
    {q : ℝ → ConfigSpace n} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) (i : Fin n) :
    HasDerivAt (fun s : ℝ ↦ configCoordDeriv f s (q s) i)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2)) (t, q t)
        (1, deriv q t) (0, EuclideanSpace.single i 1)) t := by
  set Φ : ℝ × ConfigSpace n → ℝ := fun p ↦ f p.1 p.2
  have hcont : ContinuousAt (fun s : ℝ ↦ (s, q s)) t :=
    continuousAt_id.prodMk hq.continuousAt
  have hev_s : ∀ᶠ s in nhds t, DifferentiableAt ℝ Φ (s, q s) := by
    filter_upwards [hcont.tendsto.eventually
      (hf.eventually (by decide))] with s hs
    exact hs.differentiableAt (by norm_num)
  have hev_eq : (fun s : ℝ ↦ configCoordDeriv f s (q s) i) =ᶠ[nhds t]
      fun s : ℝ ↦ fderiv ℝ Φ (s, q s) (0, EuclideanSpace.single i 1) := by
    filter_upwards [hev_s] with s hs
    exact configCoordDeriv_eq_fderiv_prod f s (q s) i hs
  have hf' : DifferentiableAt ℝ (fderiv ℝ Φ) (t, q t) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by norm_num)
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, q s)) ((1 : ℝ), deriv q t) t :=
    (hasDerivAt_id t).prodMk hq.hasDerivAt
  have h1 : HasDerivAt ((fderiv ℝ Φ) ∘ fun s : ℝ ↦ (s, q s))
      (fderiv ℝ (fderiv ℝ Φ) (t, q t) (1, deriv q t)) t :=
    hf'.hasFDerivAt.comp_hasDerivAt t hpath
  have h2 : HasDerivAt
      ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i 1)) ∘
        ((fderiv ℝ Φ) ∘ fun s : ℝ ↦ (s, q s)))
      (fderiv ℝ (fderiv ℝ Φ) (t, q t) (1, deriv q t) (0, EuclideanSpace.single i 1)) t :=
    (ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single i 1)).hasFDerivAt.comp_hasDerivAt t h1
  exact h2.congr_of_eventuallyEq hev_eq

private lemma fderiv_fun_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u w : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (v : E) :
    fderiv ℝ (fun y ↦ u y * w y) x v = u x * fderiv ℝ w x v + w x * fderiv ℝ u x v := by
  have h : (fun y ↦ u y * w y) = u * w := rfl
  rw [h, fderiv_mul hu hw, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma deriv_fun_mul {u w : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hw : DifferentiableAt ℝ w t) :
    deriv (fun s ↦ u s * w s) t = deriv u t * w t + u t * deriv w t := by
  have h : (fun s ↦ u s * w s) = u * w := rfl
  rw [h, deriv_mul hu hw]

/-! ### 3.1.3 Exact (Integrable) Constraints, Remark 6, and Property 3
(`\label{rele}`–`\label{transprulee}`) -/

/-- Total time derivative `\dot f_ν(t, q, v) = ∂f_ν/∂t + ∑_{j=1}^n (∂f_ν/∂q_j) v_j`
defining an exact (holonomic) constraint (`\label{gint}`, `transp3arxive.tex:201-203`, `1065`). -/
noncomputable def exactConstraint {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ) : StateFunc n :=
  fun t p ↦ configTimeDeriv (f ν) t p.1 + ∑ j : Fin n, configCoordDeriv (f ν) t p.1 j * p.2 j

lemma exactConstraint_def {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ) :
    exactConstraint f ν =
      fun t p ↦
        configTimeDeriv (f ν) t p.1 + ∑ j : Fin n, configCoordDeriv (f ν) t p.1 j * p.2 j := by
  unfold exactConstraint; rfl

@[simp]
lemma exactConstraint_apply {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ) (t : ℝ)
    (p : ConfigSpace n × ConfigSpace n) :
    exactConstraint f ν t p =
      configTimeDeriv (f ν) t p.1 + ∑ j : Fin n, configCoordDeriv (f ν) t p.1 j * p.2 j := by
  unfold exactConstraint; rfl

lemma exactConstraint_eq_linearConstraint {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ) :
    exactConstraint f ν =
      linearConstraint (fun μ s q j ↦ configCoordDeriv (f μ) s q j)
        (fun μ s q ↦ configTimeDeriv (f μ) s q) ν := by
  ext t p; simp [add_comm]

/-- First identity in `\label{rele}` (`transp3arxive.tex:1068`):
`∂\dot f_ν / ∂v_i = ∂f_ν / ∂q_i`. -/
theorem velDeriv_exactConstraint {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ) (t : ℝ)
    (q v : ConfigSpace n) (i : Fin n) :
    velDeriv (exactConstraint f ν) t q v i = configCoordDeriv (f ν) t q i := by
  rw [exactConstraint_eq_linearConstraint]
  exact velDeriv_linearConstraint _ _ ν t q v i

/-- Četaev variation of an exact constraint (`\label{dce}`, `transp3arxive.tex:273-276`):
`δ^(c) \dot f_ν = δ^(v) f_ν = ∑_{i=1}^n (∂f_ν / ∂q_i) δq_i`. -/
theorem cetaevVar_exactConstraint {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ) (t : ℝ)
    (q v δq : ConfigSpace n) :
    cetaevVar (exactConstraint f ν) t q v δq = configFirstVar (f ν) t q δq := by
  simp only [cetaevVar_def, configFirstVar_def, velDeriv_exactConstraint]

/-- Second identity in `\label{rele}` (`transp3arxive.tex:1069`): for `C^2` holonomic functions
`f_ν`, `d/dt (∂f_ν / ∂q_i) = ∂\dot f_ν / ∂q_i`, proved via symmetry of mixed second Fréchet
derivatives (`IsSymmSndFDerivAt`). -/
theorem deriv_configCoordDeriv_eq_coordDeriv_exactConstraint {n κ : ℕ}
    {f : Fin κ → ConfigFunc n} {ν : Fin κ} {q : ℝ → ConfigSpace n} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f ν p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) (i : Fin n) :
    deriv (fun s ↦ configCoordDeriv (f ν) s (q s) i) t =
      coordDeriv (exactConstraint f ν) t (q t) (deriv q t) i := by
  set Φ : ℝ × ConfigSpace n → ℝ := fun p ↦ f ν p.1 p.2
  have hsymm : IsSymmSndFDerivAt ℝ Φ (t, q t) :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  rw [(hasDerivAt_configCoordDeriv_traj hf hq i).deriv]
  have ht_diff : DifferentiableAt ℝ (fun x : ConfigSpace n ↦ configTimeDeriv (f ν) t x) (q t) :=
    differentiableAt_configTimeDeriv_of_contDiffAt2 hf
  have hsum_diff : DifferentiableAt ℝ
      (fun x : ConfigSpace n ↦ ∑ j : Fin n, configCoordDeriv (f ν) t x j * deriv q t j) (q t) :=
    DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_configCoordDeriv_of_contDiffAt2 hf j).mul_const (deriv q t j)
  have hcd_exact : coordDeriv (exactConstraint f ν) t (q t) (deriv q t) i =
      fderiv ℝ (fun x ↦ configTimeDeriv (f ν) t x) (q t) (EuclideanSpace.single i 1) +
        ∑ j : Fin n,
          fderiv ℝ (fun x ↦ configCoordDeriv (f ν) t x j) (q t) (EuclideanSpace.single i 1) *
            deriv q t j := by
    simp only [coordDeriv_def, exactConstraint_def]
    rw [fderiv_fun_add ht_diff hsum_diff, add_apply]
    congr 1
    rw [fderiv_fun_sum fun j _ ↦
      (differentiableAt_configCoordDeriv_of_contDiffAt2 hf j).mul_const (deriv q t j)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (fun x : ConfigSpace n ↦ configCoordDeriv (f ν) t x j * deriv q t j) =
        fun x ↦ deriv q t j * configCoordDeriv (f ν) t x j := by ext x; ring
    rw [hmul,
      fderiv_const_mul (differentiableAt_configCoordDeriv_of_contDiffAt2 hf j) (deriv q t j)]
    simp [mul_comm]
  rw [hcd_exact, fderiv_configTimeDeriv_single hf i]
  have hsum_terms : (∑ j : Fin n,
      fderiv ℝ (fun x ↦ configCoordDeriv (f ν) t x j) (q t) (EuclideanSpace.single i 1) *
        deriv q t j) =
      fderiv ℝ (fderiv ℝ Φ) (t, q t) (0, EuclideanSpace.single i 1) (0, deriv q t) := by
    let L : ConfigSpace n →L[ℝ] ℝ :=
      (fderiv ℝ (fderiv ℝ Φ) (t, q t) (0, EuclideanSpace.single i 1)).comp
        (ContinuousLinearMap.inr ℝ ℝ (ConfigSpace n))
    have hL := clm_apply_eq_sum_single L (deriv q t)
    have hL_term : ∀ j : Fin n,
        fderiv ℝ (fun x ↦ configCoordDeriv (f ν) t x j) (q t) (EuclideanSpace.single i 1) *
          deriv q t j = L (EuclideanSpace.single j 1) * deriv q t j := by
      intro j; rw [fderiv_configCoordDeriv_single hf j i]; rfl
    simp_rw [hL_term]
    exact hL.symm
  rw [hsum_terms]
  have hvec : ((1 : ℝ), (0 : ConfigSpace n)) + ((0 : ℝ), deriv q t) = ((1 : ℝ), deriv q t) := by
    ext <;> simp
  rw [← map_add, hvec, hsymm.eq]

/-- Vanishing of the Lagrangian derivative of an exact constraint (`\label{derlagre}`,
`transp3arxive.tex:1074-1080`): `𝒟_i \dot f_ν = 0`. -/
theorem lagrangianDeriv_exactConstraint_eq_zero {n κ : ℕ} {f : Fin κ → ConfigFunc n}
    {ν : Fin κ} {q : ℝ → ConfigSpace n} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f ν p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) (i : Fin n) :
    lagrangianDeriv (exactConstraint f ν) q t i = 0 := by
  have hvel_eq : (fun s : ℝ ↦ velDeriv (exactConstraint f ν) s (q s) (deriv q s) i) =
      fun s : ℝ ↦ configCoordDeriv (f ν) s (q s) i := by
    ext s; exact velDeriv_exactConstraint f ν s (q s) (deriv q s) i
  rw [lagrangianDeriv_def, hvel_eq, deriv_configCoordDeriv_eq_coordDeriv_exactConstraint hf hq i,
    sub_self]

/-- **Transpositional Rule for Exact Constraints** (`\label{transprulee}`,
`transp3arxive.tex:1084-1087`):
`δ^(v) \dot f_ν - d/dt (δ^(c) \dot f_ν) = ∑_{j=1}^n (∂f_ν / ∂q_j)(δv_j - d/dt δq_j)`. -/
theorem transpositional_rule_exactConstraint {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f ν p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) (hδq : DifferentiableAt ℝ δq t) :
    firstVar (exactConstraint f ν) t (q t) (deriv q t) (δq t) (δv t) -
        deriv (fun s ↦ cetaevVar (exactConstraint f ν) s (q s) (deriv q s) (δq s)) t =
      ∑ j : Fin n, configCoordDeriv (f ν) t (q t) j * (δv t j - deriv (fun s ↦ δq s j) t) := by
  have hMom : ∀ i : Fin n,
      DifferentiableAt ℝ (fun s ↦ velDeriv (exactConstraint f ν) s (q s) (deriv q s) i) t := by
    intro i
    have hvel_eq : (fun s : ℝ ↦ velDeriv (exactConstraint f ν) s (q s) (deriv q s) i) =
        fun s : ℝ ↦ configCoordDeriv (f ν) s (q s) i := by
      ext s; exact velDeriv_exactConstraint f ν s (q s) (deriv q s) i
    rw [hvel_eq]
    exact (hasDerivAt_configCoordDeriv_traj hf hq i).differentiableAt
  rw [transpositional_rule (exactConstraint f ν) q δq δv t hMom hδq]
  have hlagr0 : (∑ i : Fin n, lagrangianDeriv (exactConstraint f ν) q t i * δq t i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [lagrangianDeriv_exactConstraint_eq_zero hf hq i, zero_mul]
  rw [hlagr0, sub_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [velDeriv_exactConstraint]

/-- **Remark 6 (`transp3arxive.tex:1100-1118`)**: `d/dt` and `δ^(v)` commute on `f_ν` iff
`∑_{j=1}^n (∂f_ν / ∂q_j)(δv_j - d/dt δq_j) = 0`. -/
theorem remark6_configFirstVar_commutation {n κ : ℕ} (f : Fin κ → ConfigFunc n) (ν : Fin κ)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f ν p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) (hδq : DifferentiableAt ℝ δq t) :
    deriv (fun s ↦ configFirstVar (f ν) s (q s) (δq s)) t =
        firstVar (exactConstraint f ν) t (q t) (deriv q t) (δq t) (δv t) ↔
      ∑ j : Fin n, configCoordDeriv (f ν) t (q t) j * (δv t j - deriv (fun s ↦ δq s j) t) = 0 := by
  have hcetaev_eq : (fun s : ℝ ↦ cetaevVar (exactConstraint f ν) s (q s) (deriv q s) (δq s)) =
      fun s : ℝ ↦ configFirstVar (f ν) s (q s) (δq s) := by
    ext s; simp [cetaevVar_def, configFirstVar_def, velDeriv_exactConstraint]
  have htr := transpositional_rule_exactConstraint f ν q δq δv t hf hq hδq
  rw [hcetaev_eq] at htr
  constructor <;> intro h <;> linarith

/-- **Property 3 (`transp3arxive.tex:1123-1127`)**:
(1) If `(C_0)` holds at `t`, then `d/dt (δ^(v) f_ν) = δ^(v) \dot f_ν` for every `ν`.
(2) Conversely, if `δ^(v) f_ν = 0` near `t` and `δ^(v) \dot f_ν = 0` at `t`, then
`∑_j (∂f_ν / ∂q_j)(δv_j - d/dt δq_j) = 0`.
(Note: `transp3arxive.tex:1124` inadvertently prints `δ^(c)` for `δ^(v)` while citing Eq. (68);
see `README.md#formalization-notes` Item 8.) -/
theorem property3_exactConstraint_commutation {n κ : ℕ} (f : Fin κ → ConfigFunc n)
    (q δq δv : ℝ → ConfigSpace n) (t : ℝ)
    (hf : ∀ ν : Fin κ, ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f ν p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) (hδq : DifferentiableAt ℝ δq t) :
    (SatisfiesConditionC0 δq δv t → ∀ ν : Fin κ,
      deriv (fun s ↦ configFirstVar (f ν) s (q s) (δq s)) t =
        firstVar (exactConstraint f ν) t (q t) (deriv q t) (δq t) (δv t)) ∧
    (∀ ν : Fin κ,
      (∀ᶠ s in nhds t, configFirstVar (f ν) s (q s) (δq s) = 0) →
      firstVar (exactConstraint f ν) t (q t) (deriv q t) (δq t) (δv t) = 0 →
      ∑ j : Fin n, configCoordDeriv (f ν) t (q t) j *
        (δv t j - deriv (fun s ↦ δq s j) t) = 0) := by
  refine ⟨fun hC0 ν ↦ ?_, fun ν hfv hfvdot ↦ ?_⟩
  · refine (remark6_configFirstVar_commutation f ν q δq δv t (hf ν) hq hδq).mpr ?_
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hC0 j, mul_zero]
  · refine (remark6_configFirstVar_commutation f ν q δq δv t (hf ν) hq hδq).mp ?_
    rw [Filter.EventuallyEq.deriv_eq hfv, deriv_const, hfvdot]

/-! ### 3.1.4 Integrable Constraints via an Integrating Factor
(`\label{gif}`–`\label{derlagrsif}`) -/

/-- A constraint `g(t, q, v)` is integrable via an integrating factor `φ(t, q)` (`\label{gif}`,
`transp3arxive.tex:1135-1137`) if `φ(t, q) g(t, q, v) = \dot f(t, q, v)` identically. -/
def HasIntegratingFactor {n : ℕ} (g : StateFunc n) (phi f : ConfigFunc n) : Prop :=
  ∀ t p, phi t p.1 * g t p = exactConstraint (fun _ : Fin 1 ↦ f) (0 : Fin 1) t p

@[simp]
theorem hasIntegratingFactor_iff {n : ℕ} {g : StateFunc n} {phi f : ConfigFunc n} :
    HasIntegratingFactor g phi f ↔
      ∀ t p, phi t p.1 * g t p = exactConstraint (fun _ : Fin 1 ↦ f) (0 : Fin 1) t p :=
  Iff.rfl

/-- Coefficient relations `\label{relif}` (`transp3arxive.tex:1145-1147`): when a linear
constraint `g = ∑_j a_j v_j + b` has integrating factor `φ` with potential `f`,
`φ a_j = ∂f / ∂q_j` and `φ b = ∂f / ∂t`. -/
theorem integratingFactor_coeff_relations {n : ℕ}
    (a : ℝ → ConfigSpace n → Fin n → ℝ) (b phi f : ConfigFunc n)
    (hIF : HasIntegratingFactor (linearConstraint (fun _ ↦ a) (fun _ ↦ b) (0 : Fin 1)) phi f)
    (t : ℝ) (q : ConfigSpace n) :
    (∀ j : Fin n, phi t q * a t q j = configCoordDeriv f t q j) ∧
      phi t q * b t q = configTimeDeriv f t q := by
  have hb : phi t q * b t q = configTimeDeriv f t q := by
    have h0 := hIF t (q, 0)
    simpa [linearConstraint_apply, exactConstraint_apply] using h0
  refine ⟨fun j ↦ ?_, hb⟩
  have hj := hIF t (q, EuclideanSpace.single j 1)
  simp only [linearConstraint_apply, exactConstraint_apply, PiLp.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
  linarith

/-- Closure conditions `\label{chiusaif}` and **Remark 7 (`transp3arxive.tex:1150-1182`)**:
for a linear constraint `g = ∑_j a_j v_j + b` with integrating factor `φ` and `C^2` potential `f`,
the cross-derivative compatibility identities hold and reduce at `φ(t, q) = 0` to
`a_j (∂φ/∂q_i) = a_i (∂φ/∂q_j)` and `a_j (∂φ/∂t) = b (∂φ/∂q_j)`. -/
theorem integratingFactor_closure_conditions {n : ℕ}
    (a : ℝ → ConfigSpace n → Fin n → ℝ) (b phi f : ConfigFunc n)
    (hIF : HasIntegratingFactor (linearConstraint (fun _ ↦ a) (fun _ ↦ b) (0 : Fin 1)) phi f)
    (t : ℝ) (q : ConfigSpace n)
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q))
    (ha : ∀ j : Fin n, DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ a p.1 p.2 j) (t, q))
    (hb : DifferentiableAt ℝ (fun x ↦ b t x) q)
    (hphi : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ phi p.1 p.2) (t, q)) :
    (∀ i j : Fin n,
      phi t q *
          (configCoordDeriv (fun s x ↦ a s x i) t q j -
            configCoordDeriv (fun s x ↦ a s x j) t q i) =
        a t q j * configCoordDeriv phi t q i - a t q i * configCoordDeriv phi t q j) ∧
    (∀ j : Fin n,
      phi t q * (configCoordDeriv b t q j - configTimeDeriv (fun s x ↦ a s x j) t q) =
        a t q j * configTimeDeriv phi t q - b t q * configCoordDeriv phi t q j) ∧
    (phi t q = 0 →
      (∀ i j : Fin n, a t q j * configCoordDeriv phi t q i = a t q i * configCoordDeriv phi t q j) ∧
      (∀ j : Fin n, a t q j * configTimeDeriv phi t q = b t q * configCoordDeriv phi t q j)) := by
  set Φ : ℝ × ConfigSpace n → ℝ := fun p ↦ f p.1 p.2
  have hsymm : IsSymmSndFDerivAt ℝ Φ (t, q) :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have hphi_q : DifferentiableAt ℝ (fun x ↦ phi t x) q :=
    hphi.comp q (differentiableAt_const t |>.prodMk differentiableAt_id)
  have ha_q : ∀ j : Fin n, DifferentiableAt ℝ (fun x ↦ a t x j) q := fun j ↦
    (ha j).comp q (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hrel := integratingFactor_coeff_relations a b phi f hIF
  have h1 : ∀ i j : Fin n,
      phi t q *
          (configCoordDeriv (fun s x ↦ a s x i) t q j -
            configCoordDeriv (fun s x ↦ a s x j) t q i) =
        a t q j * configCoordDeriv phi t q i - a t q i * configCoordDeriv phi t q j := by
    intro i j
    have heq_i : (fun x : ConfigSpace n ↦ phi t x * a t x i) =
        fun x ↦ configCoordDeriv f t x i := by ext x; exact (hrel t x).1 i
    have heq_j : (fun x : ConfigSpace n ↦ phi t x * a t x j) =
        fun x ↦ configCoordDeriv f t x j := by ext x; exact (hrel t x).1 j
    have hprod_ij : fderiv ℝ (fun x ↦ phi t x * a t x i) q (EuclideanSpace.single j 1) =
        phi t q * configCoordDeriv (fun s x ↦ a s x i) t q j +
          a t q i * configCoordDeriv phi t q j := by
      rw [fderiv_fun_mul_apply hphi_q (ha_q i)]; rfl
    have hprod_ji : fderiv ℝ (fun x ↦ phi t x * a t x j) q (EuclideanSpace.single i 1) =
        phi t q * configCoordDeriv (fun s x ↦ a s x j) t q i +
          a t q j * configCoordDeriv phi t q i := by
      rw [fderiv_fun_mul_apply hphi_q (ha_q j)]; rfl
    have hcross : fderiv ℝ (fun x ↦ phi t x * a t x i) q (EuclideanSpace.single j 1) =
        fderiv ℝ (fun x ↦ phi t x * a t x j) q (EuclideanSpace.single i 1) := by
      rw [heq_i, heq_j, fderiv_configCoordDeriv_single hf i j,
        fderiv_configCoordDeriv_single hf j i, hsymm.eq]
    rw [hprod_ij, hprod_ji] at hcross
    linarith
  have h2 : ∀ j : Fin n,
      phi t q * (configCoordDeriv b t q j - configTimeDeriv (fun s x ↦ a s x j) t q) =
        a t q j * configTimeDeriv phi t q - b t q * configCoordDeriv phi t q j := by
    intro j
    have heq_t : (fun s : ℝ ↦ phi s q * a s q j) =
        fun s ↦ configCoordDeriv f s q j := by ext s; exact (hrel s q).1 j
    have heq_q : (fun x : ConfigSpace n ↦ phi t x * b t x) =
        fun x ↦ configTimeDeriv f t x := by ext x; exact (hrel t x).2
    have hpath : DifferentiableAt ℝ (fun s : ℝ ↦ (s, q)) t :=
      differentiableAt_id.prodMk (differentiableAt_const q)
    have hphi_t : DifferentiableAt ℝ (fun s ↦ phi s q) t :=
      (hphi.comp t hpath :
        DifferentiableAt ℝ ((fun p : ℝ × ConfigSpace n ↦ phi p.1 p.2) ∘ fun s ↦ (s, q)) t)
    have ha_t : DifferentiableAt ℝ (fun s ↦ a s q j) t :=
      ((ha j).comp t hpath :
        DifferentiableAt ℝ ((fun p : ℝ × ConfigSpace n ↦ a p.1 p.2 j) ∘ fun s ↦ (s, q)) t)
    have hprod_tj : deriv (fun s : ℝ ↦ phi s q * a s q j) t =
        configTimeDeriv phi t q * a t q j +
          phi t q * configTimeDeriv (fun s x ↦ a s x j) t q :=
      deriv_fun_mul hphi_t ha_t
    have hprod_qj : fderiv ℝ (fun x ↦ phi t x * b t x) q (EuclideanSpace.single j 1) =
        phi t q * configCoordDeriv b t q j + b t q * configCoordDeriv phi t q j := by
      rw [fderiv_fun_mul_apply hphi_q hb]; rfl
    have hcross : deriv (fun s : ℝ ↦ phi s q * a s q j) t =
        fderiv ℝ (fun x ↦ phi t x * b t x) q (EuclideanSpace.single j 1) := by
      rw [heq_t, heq_q]
      have htraj := hasDerivAt_configCoordDeriv_traj (q := fun _ : ℝ ↦ q) hf
        (differentiableAt_const q) j
      have hderiv0 : deriv (fun _ : ℝ ↦ q) t = 0 := deriv_const t q
      rw [htraj.deriv, hderiv0, fderiv_configTimeDeriv_single hf j, hsymm.eq]
    rw [hprod_tj, hprod_qj] at hcross
    linarith
  refine ⟨h1, h2, fun hphi0 ↦ ⟨fun i j ↦ ?_, fun j ↦ ?_⟩⟩
  · have h := h1 i j; rw [hphi0, zero_mul] at h; linarith
  · have h := h2 j; rw [hphi0, zero_mul] at h; linarith

/-- **Property 4 (`\label{derlagrif}`, `transp3arxive.tex:1184-1204`)**: if `g` admits an
integrating factor `φ` with `C^2` potential `f`, then along any differentiable trajectory `q`,
`φ(t, q(t)) 𝒟_j g = g (∂φ / ∂q_j) - \dot φ (∂g / ∂v_j)`. -/
theorem property4_lagrangianDeriv_integratingFactor {n : ℕ} (g : StateFunc n)
    (phi f : ConfigFunc n) (hIF : HasIntegratingFactor g phi f)
    (q : ℝ → ConfigSpace n) (t : ℝ) (j : Fin n)
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q t))
    (hphi : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ phi p.1 p.2) (t, q t))
    (hgq : DifferentiableAt ℝ (fun x ↦ g t (x, deriv q t)) (q t))
    (hgv : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ g s (q s, u)) (deriv q s))
    (hMom : DifferentiableAt ℝ (fun s ↦ velDeriv g s (q s) (deriv q s) j) t)
    (hq : DifferentiableAt ℝ q t) :
    phi t (q t) * lagrangianDeriv g q t j =
      g t (q t, deriv q t) * configCoordDeriv phi t (q t) j -
        exactConstraint (fun _ : Fin 1 ↦ phi) (0 : Fin 1) t (q t, deriv q t) *
          velDeriv g t (q t) (deriv q t) j := by
  let Φg : StateFunc n := fun s p ↦ phi s p.1 * g s p
  have hΦg_eq : Φg = exactConstraint (fun _ : Fin 1 ↦ f) (0 : Fin 1) := by
    ext s p; exact hIF s p
  have hL0 : lagrangianDeriv Φg q t j = 0 := by
    rw [hΦg_eq]; exact lagrangianDeriv_exactConstraint_eq_zero hf hq j
  have hvel_ev : (fun s : ℝ ↦ velDeriv Φg s (q s) (deriv q s) j) =ᶠ[nhds t]
      fun s : ℝ ↦ phi s (q s) * velDeriv g s (q s) (deriv q s) j := by
    filter_upwards [hgv] with s hs; exact velDeriv_const_mul (phi s (q s)) hs j
  have hphi_traj : HasDerivAt (fun s : ℝ ↦ phi s (q s))
      (exactConstraint (fun _ : Fin 1 ↦ phi) (0 : Fin 1) t (q t, deriv q t)) t :=
    hasDerivAt_configFunc_traj hphi hq
  have hphi_q : DifferentiableAt ℝ (fun x ↦ phi t x) (q t) :=
    hphi.comp (q t) (differentiableAt_const t |>.prodMk differentiableAt_id)
  have hcoord_Φg : coordDeriv Φg t (q t) (deriv q t) j =
      phi t (q t) * coordDeriv g t (q t) (deriv q t) j +
        g t (q t, deriv q t) * configCoordDeriv phi t (q t) j := by
    simp only [coordDeriv_def, Φg, configCoordDeriv_def]
    rw [fderiv_fun_mul_apply hphi_q hgq]
  rw [lagrangianDeriv_def, hvel_ev.deriv_eq, deriv_fun_mul hphi_traj.differentiableAt hMom,
    hphi_traj.deriv, hcoord_Φg] at hL0
  simp only [lagrangianDeriv_def]
  linarith

/-- **Corollary 2 (`\label{derlagrgif}`, `transp3arxive.tex:1206-1213`)**: on the constraint
locus `g(t, q(t), q'(t)) = 0`, `φ(t, q(t)) 𝒟_j g = -\dot φ (∂g / ∂v_j)`. -/
theorem corollary2_on_constraint_surface {n : ℕ} (g : StateFunc n) (phi f : ConfigFunc n)
    (hIF : HasIntegratingFactor g phi f) (q : ℝ → ConfigSpace n) (t : ℝ) (j : Fin n)
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q t))
    (hphi : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ phi p.1 p.2) (t, q t))
    (hgq : DifferentiableAt ℝ (fun x ↦ g t (x, deriv q t)) (q t))
    (hgv : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ g s (q s, u)) (deriv q s))
    (hMom : DifferentiableAt ℝ (fun s ↦ velDeriv g s (q s) (deriv q s) j) t)
    (hq : DifferentiableAt ℝ q t) (hg0 : g t (q t, deriv q t) = 0) :
    phi t (q t) * lagrangianDeriv g q t j =
      -exactConstraint (fun _ : Fin 1 ↦ phi) (0 : Fin 1) t (q t, deriv q t) *
        velDeriv g t (q t) (deriv q t) j := by
  have h4 := property4_lagrangianDeriv_integratingFactor g phi f hIF q t j hf hphi hgq hgv hMom hq
  rw [hg0, zero_mul, zero_sub] at h4
  linarith

/-- **Remark 8 (`transp3arxive.tex:1215-1217`)**: if `φ(t, q) = c ≠ 0` is a nonzero constant
integrating factor, then `g` is exact (with potential `c⁻¹ • f`) and `𝒟_j g = 0`. -/
theorem remark8_const_integratingFactor {n : ℕ} (g : StateFunc n) (c : ℝ) (hc : c ≠ 0)
    (f : ConfigFunc n) (hIF : HasIntegratingFactor g (fun _ _ ↦ c) f)
    (q : ℝ → ConfigSpace n) (t : ℝ)
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q t))
    (hq : DifferentiableAt ℝ q t) :
    g = exactConstraint (fun _ : Fin 1 ↦ fun s x ↦ c⁻¹ * f s x) (0 : Fin 1) ∧
      ∀ j : Fin n, lagrangianDeriv g q t j = 0 := by
  have hg_exact : g = exactConstraint (fun _ : Fin 1 ↦ fun s x ↦ c⁻¹ * f s x) (0 : Fin 1) := by
    ext s p
    have h0 := hIF s p
    have ht : configTimeDeriv (fun r x ↦ c⁻¹ * f r x) s p.1 = c⁻¹ * configTimeDeriv f s p.1 := by
      simp [configTimeDeriv_def, deriv_const_mul_field]
    have hq_cd : ∀ j : Fin n,
        configCoordDeriv (fun r x ↦ c⁻¹ * f r x) s p.1 j = c⁻¹ * configCoordDeriv f s p.1 j := by
      intro j
      by_cases hdiff : DifferentiableAt ℝ (f s) p.1
      · simp only [configCoordDeriv_def]
        rw [fderiv_const_mul hdiff c⁻¹]
        rfl
      · have hndiff : ¬ DifferentiableAt ℝ (fun x ↦ c⁻¹ * f s x) p.1 := by
          intro h1
          have h2 : (fun x ↦ c * (c⁻¹ * f s x)) = f s := by
            ext x; field_simp [hc]
          exact hdiff (h2 ▸ h1.const_mul c)
        simp [configCoordDeriv_def, fderiv_zero_of_not_differentiableAt hdiff,
          fderiv_zero_of_not_differentiableAt hndiff]
    simp only [exactConstraint_apply, ht, hq_cd] at h0 ⊢
    calc
      g s p = c⁻¹ * (c * g s p) := by field_simp [hc]
      _ = c⁻¹ *
            (configTimeDeriv f s p.1 + ∑ j : Fin n, configCoordDeriv f s p.1 j * p.2 j) := by
            rw [h0]
      _ = c⁻¹ * configTimeDeriv f s p.1 +
            ∑ j : Fin n, c⁻¹ * configCoordDeriv f s p.1 j * p.2 j := by
            simp only [mul_add, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨hg_exact, fun j ↦ ?_⟩
  rw [hg_exact]
  exact lagrangianDeriv_exactConstraint_eq_zero (contDiffAt_const.mul hf) hq j

/-- **Proposition 7 (`\label{derlagrsif}`, `transp3arxive.tex:1221-1230`)**: if `g` has
integrating factor `φ` with `C^2` potential `f`, `g = 0` along `q` at `t`, `δq` satisfies
Četaev's condition `(A)` (`δ^(c) g = 0`), and `φ(t, q(t)) ≠ 0`, then
`∑_{j=1}^n (𝒟_j g) δq_j = 0`. -/
theorem prop7_sum_lagrangianDeriv_eq_zero_of_conditionA {n : ℕ} (g : StateFunc n)
    (phi f : ConfigFunc n) (hIF : HasIntegratingFactor g phi f)
    (q : ℝ → ConfigSpace n) (t : ℝ) (δq : ConfigSpace n)
    (hf : ContDiffAt ℝ 2 (fun p : ℝ × ConfigSpace n ↦ f p.1 p.2) (t, q t))
    (hphi : DifferentiableAt ℝ (fun p : ℝ × ConfigSpace n ↦ phi p.1 p.2) (t, q t))
    (hgq : DifferentiableAt ℝ (fun x ↦ g t (x, deriv q t)) (q t))
    (hgv : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u ↦ g s (q s, u)) (deriv q s))
    (hMom : ∀ j : Fin n, DifferentiableAt ℝ (fun s ↦ velDeriv g s (q s) (deriv q s) j) t)
    (hq : DifferentiableAt ℝ q t) (hg0 : g t (q t, deriv q t) = 0)
    (hA : SatisfiesConditionA (fun _ : Fin 1 ↦ g) t (q t) (deriv q t) δq)
    (hphi_ne : phi t (q t) ≠ 0) :
    ∑ j : Fin n, lagrangianDeriv g q t j * δq j = 0 := by
  have hsum : phi t (q t) * ∑ j : Fin n, lagrangianDeriv g q t j * δq j =
      -exactConstraint (fun _ : Fin 1 ↦ phi) (0 : Fin 1) t (q t, deriv q t) *
        cetaevVar g t (q t) (deriv q t) δq := by
    rw [Finset.mul_sum, cetaevVar_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := corollary2_on_constraint_surface g phi f hIF q t j hf hphi hgq hgv (hMom j) hq hg0
    calc
      phi t (q t) * (lagrangianDeriv g q t j * δq j)
        = (phi t (q t) * lagrangianDeriv g q t j) * δq j := by ring
      _ = (-exactConstraint (fun _ : Fin 1 ↦ phi) (0 : Fin 1) t (q t, deriv q t) *
            velDeriv g t (q t) (deriv q t) j) * δq j := by rw [hj]
      _ = -exactConstraint (fun _ : Fin 1 ↦ phi) (0 : Fin 1) t (q t, deriv q t) *
            (velDeriv g t (q t) (deriv q t) j * δq j) := by ring
  rw [hA (0 : Fin 1), mul_zero] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left hphi_ne

/-- **Remark 9 (`transp3arxive.tex:1232-1234`)**: for a constraint `g` with integrating factor
`φ` and potential `f`, `φ(t, q) δ^(c) g = δ^(v) f = ∑_{j=1}^n (∂f / ∂q_j) δq_j`. -/
theorem remark9_cetaev_exact_relation {n : ℕ} (g : StateFunc n) (phi f : ConfigFunc n)
    (hIF : HasIntegratingFactor g phi f) (t : ℝ) (q v δq : ConfigSpace n)
    (hgv : DifferentiableAt ℝ (fun u ↦ g t (q, u)) v) :
    phi t q * cetaevVar g t q v δq = configFirstVar f t q δq := by
  have hvel : ∀ j : Fin n, phi t q * velDeriv g t q v j = configCoordDeriv f t q j := by
    intro j
    have heq : (fun u : ConfigSpace n ↦ phi t q * g t (q, u)) =
        fun u ↦ exactConstraint (fun _ : Fin 1 ↦ f) (0 : Fin 1) t (q, u) := by
      ext u; exact hIF t (q, u)
    have h1 := velDeriv_const_mul (phi t q) hgv j
    change velDeriv (fun s p ↦ phi t q * g s p) t q v j = phi t q * velDeriv g t q v j at h1
    have h2 : velDeriv (fun s p ↦ phi t q * g s p) t q v j =
        velDeriv (exactConstraint (fun _ : Fin 1 ↦ f) (0 : Fin 1)) t q v j := by
      simp only [velDeriv_def, heq]
    rw [← h1, h2, velDeriv_exactConstraint]
  simp only [cetaevVar_def, configFirstVar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    phi t q * (velDeriv g t q v j * δq j) = (phi t q * velDeriv g t q v j) * δq j := by ring
    _ = configCoordDeriv f t q j * δq j := by rw [hvel j]

/-- **Planar Integrating-Factor Example (`transp3arxive.tex:1138-1140`, `1237-1244`)**:
for `n = 2`, `g(q_0, q_1, v_0, v_1) = q_1 v_0 - q_0 v_1`, `φ(q_0, q_1) = 1 / q_1^2`, and
`f(q_0, q_1) = q_0 / q_1`:
1. On `q_1 ≠ 0`, `φ(q) g(q, v) = \dot f(q, v)`;
2. Along any differentiable trajectory `q`, `𝒟_0 g = 2 \dot q_1` and `𝒟_1 g = -2 \dot q_0`;
3. When `q_1(t) ≠ 0`, `g(q(t), \dot q(t)) = 0`, and `δ^(c) g = 0`, the combination
   `𝒟_0 g δq_0 + 𝒟_1 g δq_1` vanishes even though neither `𝒟_0 g` nor `𝒟_1 g` vanishes alone. -/
theorem example_2d_integrating_factor :
    let g : StateFunc 2 := fun _ p ↦ p.1 1 * p.2 0 - p.1 0 * p.2 1
    let phi : ConfigFunc 2 := fun _ q ↦ 1 / (q 1) ^ 2
    let f : ConfigFunc 2 := fun _ q ↦ q 0 / q 1
    (∀ (t : ℝ) (q v : ConfigSpace 2), q 1 ≠ 0 →
      phi t q * g t (q, v) = exactConstraint (fun _ : Fin 1 ↦ f) (0 : Fin 1) t (q, v)) ∧
    (∀ (q : ℝ → ConfigSpace 2) (t : ℝ), DifferentiableAt ℝ q t →
      lagrangianDeriv g q t 0 = 2 * deriv q t 1 ∧
      lagrangianDeriv g q t 1 = -2 * deriv q t 0) ∧
    (∀ (q : ℝ → ConfigSpace 2) (t : ℝ) (δq : ConfigSpace 2),
      DifferentiableAt ℝ q t → q t 1 ≠ 0 →
      g t (q t, deriv q t) = 0 →
      cetaevVar g t (q t) (deriv q t) δq = 0 →
      lagrangianDeriv g q t 0 * δq 0 + lagrangianDeriv g q t 1 * δq 1 = 0) := by
  dsimp only
  let p0 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : ConfigSpace 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hvel : ∀ (s : ℝ) (q v : ConfigSpace 2) (i : Fin 2),
      velDeriv (fun _ p ↦ p.1 1 * p.2 0 - p.1 0 * p.2 1) s q v i =
        if i = 0 then q 1 else -q 0 := by
    intro s q v i
    have hfn : (fun u : ConfigSpace 2 ↦ q 1 * u 0 - q 0 * u 1) =
        fun u ↦ q 1 * p0 u - q 0 * p1 u := rfl
    rw [velDeriv_def, hfn,
      fderiv_fun_sub (p0.differentiableAt.const_mul _) (p1.differentiableAt.const_mul _),
      fderiv_const_mul p0.differentiableAt, fderiv_const_mul p1.differentiableAt,
      p0.fderiv, p1.fderiv]
    fin_cases i <;> simp [p0, p1]
  have hcoord : ∀ (s : ℝ) (q v : ConfigSpace 2) (i : Fin 2),
      coordDeriv (fun _ p ↦ p.1 1 * p.2 0 - p.1 0 * p.2 1) s q v i =
        if i = 0 then -v 1 else v 0 := by
    intro s q v i
    have hfn : (fun x : ConfigSpace 2 ↦ x 1 * v 0 - x 0 * v 1) =
        fun x ↦ v 0 * p1 x - v 1 * p0 x := by ext x; simp [p0, p1, PiLp.proj_apply]; ring
    rw [coordDeriv_def, hfn,
      fderiv_fun_sub (p1.differentiableAt.const_mul _) (p0.differentiableAt.const_mul _),
      fderiv_const_mul p1.differentiableAt, fderiv_const_mul p0.differentiableAt,
      p1.fderiv, p0.fderiv]
    fin_cases i <;> simp [p0, p1]
  have hL : ∀ (q : ℝ → ConfigSpace 2) (t : ℝ), DifferentiableAt ℝ q t →
      lagrangianDeriv (fun _ p ↦ p.1 1 * p.2 0 - p.1 0 * p.2 1) q t 0 = 2 * deriv q t 1 ∧
      lagrangianDeriv (fun _ p ↦ p.1 1 * p.2 0 - p.1 0 * p.2 1) q t 1 = -2 * deriv q t 0 := by
    intro q t hq
    refine ⟨?_, ?_⟩
    · have hv_eq : (fun s : ℝ ↦
          velDeriv (fun _ p ↦ p.1 1 * p.2 0 - p.1 0 * p.2 1) s (q s) (deriv q s) 0) =
          fun s : ℝ ↦ q s 1 := by ext s; simp [hvel]
      rw [lagrangianDeriv_def, hv_eq, deriv_coord_apply hq 1, hcoord]
      simp; ring
    · have hv_eq : (fun s : ℝ ↦
          velDeriv (fun _ p ↦ p.1 1 * p.2 0 - p.1 0 * p.2 1) s (q s) (deriv q s) 1) =
          fun s : ℝ ↦ -q s 0 := by ext s; simp [hvel]
      have hneg : (fun s : ℝ ↦ -q s 0) = -(fun s : ℝ ↦ q s 0) := rfl
      rw [lagrangianDeriv_def, hv_eq, hneg, deriv.neg, deriv_coord_apply hq 0, hcoord]
      simp; ring
  refine ⟨?_, hL, ?_⟩
  · intro t q v hq1
    have hx1 : HasFDerivAt ((fun y : ℝ ↦ y⁻¹) ∘ p1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(q 1 ^ 2)⁻¹)).comp p1) q :=
      (hasFDerivAt_inv hq1).comp q p1.hasFDerivAt
    have hdiv : (fun x : ConfigSpace 2 ↦ x 0 / x 1) = p0 * ((fun y : ℝ ↦ y⁻¹) ∘ p1) := by
      ext x; simp [p0, p1, div_eq_mul_inv]
    have hfd := (p0.hasFDerivAt.mul hx1).fderiv
    have hft : configTimeDeriv (fun _ (x : ConfigSpace 2) ↦ x 0 / x 1) t q = 0 := by
      simp [configTimeDeriv_def]
    have hfq0 : configCoordDeriv (fun _ (x : ConfigSpace 2) ↦ x 0 / x 1) t q 0 = 1 / q 1 := by
      rw [configCoordDeriv_def, hdiv, hfd]
      simp [p0, p1, PiLp.proj_apply, one_div]
    have hfq1 : configCoordDeriv (fun _ (x : ConfigSpace 2) ↦ x 0 / x 1) t q 1 =
        -q 0 / (q 1) ^ 2 := by
      rw [configCoordDeriv_def, hdiv, hfd]
      simp [p0, p1, PiLp.proj_apply]
      ring
    simp only [exactConstraint_apply, Fin.sum_univ_two, hft, hfq0, hfq1, zero_add]
    field_simp [hq1]
    ring
  · intro q t δq hq hq1 hg0 hA
    simp only [cetaevVar_def, Fin.sum_univ_two, hvel, ↓reduceIte, one_ne_zero] at hA
    rw [(hL q t hq).1, (hL q t hq).2]
    have hmul : q t 1 * (2 * deriv q t 1 * δq 0 + -2 * deriv q t 0 * δq 1) = 0 := by
      calc
        q t 1 * (2 * deriv q t 1 * δq 0 + -2 * deriv q t 0 * δq 1)
          = 2 * deriv q t 1 * (q t 1 * δq 0 + -q t 0 * δq 1) -
              2 * δq 1 * (q t 1 * deriv q t 0 - q t 0 * deriv q t 1) := by ring
        _ = 0 := by rw [hA, hg0]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hq1

end Papers.arxiv_2506_15729
