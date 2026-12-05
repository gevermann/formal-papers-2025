module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangjun Cho, Fabio V. G. Amaral, Andrei A.
   Klishin, Cassio M. Oishi, Steven L. Brunton, "From STLS to Projection-based Dictionary
   Selection in Sparse Regression for System Identification", arXiv:2512.14404 (v1),
   https://arxiv.org/abs/2512.14404. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14404.ScoresAndGramSchmidt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weak-SINDy, PDE-FIND, Gronwall Recovery, Z-SINDy, and OMP Applications

Formalizes the weak-formulation, trajectory-perturbation, Bayesian free-energy, and greedy
projection identities from Section 2.5, Section 2.6, Appendix B, Appendix C.1, and Appendix C.3
of `arXiv:2512.14404v1`.

## Main declarations

* `weakSindy_ode_ibp`, `weakSindyPolyTestFn`, `weakSindy_polyTestFn_vanish`,
  `hasDerivAt_weakSindyPolyTestFn`: Weak-SINDy integration by parts and polynomial test functions.
* `ibp_iteratedDeriv`, `weak_pde_find_identity`: 1D iterated integration by parts and PDE-FIND
  weak formulation.
* `ode_trajectory_gronwall_bound`, `ode_trajectory_l2_perturbation_bound`: Gronwall and `L²`
  trajectory-perturbation bounds for ODE models.
* `ssRegSub_eq_gram_inv_quadForm`, `norm_sq_sub_dictProj_eq_sub_ssRegSub`,
  `zSindyFreeEnergy`, `zSindy_freeEnergy_eq_residual_form`, `zSindy_tradeoff_sq_eq`:
  Z-SINDy free-energy equivalence and sparsity-tradeoff identities.
* `omp_inner_residual_eq`, `constrainedPinvCoeffs_insert_eq`, `omp_abs_coeff_eq_score_div`,
  `omp_inner_residual_eq_norm_projDiff`, `omp_inner_residual_eq_score`, `IsOmpRun.residual_eq`:
  Orthogonal Matching Pursuit correlation, block-pseudoinverse, and score identities.

## Source correspondence

* Section 2.5 (`app2-W`, lines 392–410): `weakSindy_ode_ibp`, `weakSindyPolyTestFn`,
  `weakSindy_polyTestFn_vanish`, `hasDerivAt_weakSindyPolyTestFn`.
* Section 2.6 (lines 413–437): `ibp_iteratedDeriv`, `weak_pde_find_identity`.
* Appendix B (`app:R`, lines 1149–1194): `ode_trajectory_gronwall_bound`,
  `ode_trajectory_l2_perturbation_bound`.
* Appendix C.1 (`app2-Z`, lines 1361–1391): `ssRegSub_eq_gram_inv_quadForm`,
  `norm_sq_sub_dictProj_eq_sub_ssRegSub`, `zSindyFreeEnergy`,
  `zSindy_freeEnergy_eq_residual_form`, `zSindy_tradeoff_sq_eq`.
* Appendix C.3 (`app2-OMP`, `\eqref{app:C-1}`–`\eqref{app:C-4}`, lines 1404–1435):
  `omp_inner_residual_eq`, `constrainedPinvCoeffs_insert_eq`, `omp_abs_coeff_eq_score_div`,
  `omp_inner_residual_eq_norm_projDiff`, `omp_inner_residual_eq_score`, `IsOmpRun.residual_eq`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix InnerProductSpace Topology Interval NNReal

namespace Papers.arxiv_2512_14404

section WeakSindy

/-- Weak-SINDy ODE integration-by-parts identity: if `φ` vanishes at `a` and `b`, `x` solves
`x' = f(x)` on `Set.uIcc a b`, and the weak integrand is interval integrable, then
`∫ t in a..b, (φ' t • x t + φ t • f (x t)) = 0`. -/
theorem weakSindy_ode_ibp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {φ φ' : ℝ → ℝ} {x : ℝ → E} {f : E → E}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hint : IntervalIntegrable (fun t ↦ φ' t • x t + φ t • f (x t)) volume a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, (φ' t • x t + φ t • f (x t)) = 0 := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ φ s • x s) (φ' t • x t + φ t • f (x t)) t := fun t ht ↦ by
    simpa [add_comm] using (hφ t ht).fun_smul (hx t ht)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hφa, hφb, zero_smul, zero_smul,
    sub_self]

/-- Weak-SINDy ODE integration-by-parts identity under continuity of `φ'` and `f ∘ x` on
`Set.uIcc a b`. -/
theorem weakSindy_ode_ibp_of_continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {φ φ' : ℝ → ℝ} {x : ℝ → E} {f : E → E}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hφ' : ContinuousOn φ' (Set.uIcc a b))
    (hfx : ContinuousOn (f ∘ x) (Set.uIcc a b))
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, (φ' t • x t + φ t • f (x t)) = 0 := by
  have hcontφ : ContinuousOn φ (Set.uIcc a b) :=
    fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  have hcontx : ContinuousOn x (Set.uIcc a b) :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  exact weakSindy_ode_ibp hφ hx ((hφ'.smul hcontx).add (hcontφ.smul hfx)).intervalIntegrable
    hφa hφb

/-- Scalar real specialization of `weakSindy_ode_ibp`. -/
theorem weakSindy_ode_ibp_real {a b : ℝ} {φ φ' x f : ℝ → ℝ}
    (hφ : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (φ' t) t)
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hint : IntervalIntegrable (fun t ↦ φ' t * x t + φ t * f (x t)) volume a b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    ∫ t in a..b, (φ' t * x t + φ t * f (x t)) = 0 :=
  weakSindy_ode_ibp hφ hx hint hφa hφb

/-- Messenger–Bortz polynomial test function `φ(t) = C * (t - a)^p * (b - t)^q`. -/
def weakSindyPolyTestFn (C a b : ℝ) (p q : ℕ) (t : ℝ) : ℝ :=
  C * (t - a) ^ p * (b - t) ^ q

/-- Definitional equation for `weakSindyPolyTestFn`. -/
theorem weakSindyPolyTestFn_def (C a b : ℝ) (p q : ℕ) :
    weakSindyPolyTestFn C a b p q = fun t ↦ C * (t - a) ^ p * (b - t) ^ q := by rfl

/-- Evaluation of `weakSindyPolyTestFn`. -/
@[simp, grind =]
theorem weakSindyPolyTestFn_apply (C a b : ℝ) (p q : ℕ) (t : ℝ) :
    weakSindyPolyTestFn C a b p q t = C * (t - a) ^ p * (b - t) ^ q := by rfl

/-- Boundary vanishing of `weakSindyPolyTestFn` at `a` and `b` when `1 ≤ p` and `1 ≤ q`. -/
theorem weakSindy_polyTestFn_vanish (C a b : ℝ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    weakSindyPolyTestFn C a b p q a = 0 ∧ weakSindyPolyTestFn C a b p q b = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  simp [zero_pow hp0, zero_pow hq0]

/-- Explicit derivative of `weakSindyPolyTestFn` everywhere on `ℝ`. -/
theorem hasDerivAt_weakSindyPolyTestFn (C a b : ℝ) (p q : ℕ) (t : ℝ) :
    HasDerivAt (weakSindyPolyTestFn C a b p q)
      (C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ p) ((p : ℝ) * (t - a) ^ (p - 1)) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - a) (1 : ℝ) t := (hasDerivAt_id t).sub_const a
    simpa [mul_one] using hsub.fun_pow p
  have h2 : HasDerivAt (fun s : ℝ ↦ (b - s) ^ q) (-((q : ℝ) * (b - t) ^ (q - 1))) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ b - s) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t b).fun_sub (hasDerivAt_id t)
    simpa [mul_neg, mul_one] using hsub.fun_pow q
  have hprod := h1.fun_mul h2
  have hconst := hprod.const_mul C
  convert hconst using 1
  · ext s
    simp [mul_assoc]
  · ring

/-- Weak-SINDy ODE integration-by-parts applied to the Messenger–Bortz polynomial test function. -/
theorem weakSindy_ode_ibp_polyTestFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {C a b : ℝ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {x : ℝ → E} {f : E → E}
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (f (x t)) t)
    (hfx : ContinuousOn (f ∘ x) (Set.uIcc a b)) :
    ∫ t in a..b,
      ((C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))) • x t +
        weakSindyPolyTestFn C a b p q t • f (x t)) = 0 := by
  have hvan := weakSindy_polyTestFn_vanish C a b hp hq
  have hcontDeriv : ContinuousOn (fun t : ℝ ↦
      C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))) (Set.uIcc a b) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      C * ((p : ℝ) * (t - a) ^ (p - 1) * (b - t) ^ q -
        (t - a) ^ p * ((q : ℝ) * (b - t) ^ (q - 1)))).continuousOn
  exact weakSindy_ode_ibp_of_continuousOn
    (fun t _ ↦ hasDerivAt_weakSindyPolyTestFn C a b p q t) hx hcontDeriv hfx hvan.1 hvan.2

end WeakSindy

section PdeFind

/-- One-dimensional iterated integration by parts on `[a, b]`: if `ψ` and `g` are `C^k` and
`iteratedDeriv j ψ` vanishes at `a` and `b` for all `j < k`, then
`∫ x in a..b, ψ x * iteratedDeriv k g x = ∫ x in a..b, ((-1 : ℝ)^k * iteratedDeriv k ψ x) * g x`.
-/
theorem ibp_iteratedDeriv (k : ℕ) {a b : ℝ} {ψ g : ℝ → ℝ}
    (hψ : ContDiff ℝ k ψ) (hg : ContDiff ℝ k g)
    (hbdry : ∀ j < k, iteratedDeriv j ψ a = 0 ∧ iteratedDeriv j ψ b = 0) :
    ∫ x in a..b, ψ x * iteratedDeriv k g x =
      ∫ x in a..b, ((-1 : ℝ) ^ k * iteratedDeriv k ψ x) * g x := by
  induction k generalizing ψ with
  | zero =>
    simp
  | succ k ih =>
    have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by simp)
    have hg_k : Differentiable ℝ (iteratedDeriv k g) := hg.differentiable_iteratedDeriv' k
    have hψ_deriv_cont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    have hg_deriv_cont : Continuous (deriv (iteratedDeriv k g)) := by
      rw [← iteratedDeriv_succ]
      exact hg.continuous_iteratedDeriv' (k + 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b)
      (fun x _ ↦ hψ1 x |>.hasDerivAt)
      (fun x _ ↦ hg_k x |>.hasDerivAt)
      (hψ_deriv_cont.intervalIntegrable a b)
      (hg_deriv_cont.intervalIntegrable a b)
    have h0 : ψ a = 0 ∧ ψ b = 0 := by
      simpa using hbdry 0 (Nat.zero_lt_succ k)
    have hibp' : ∫ x in a..b, ψ x * iteratedDeriv (k + 1) g x =
        -∫ x in a..b, deriv ψ x * iteratedDeriv k g x := by
      rw [iteratedDeriv_succ, hibp, h0.1, h0.2]
      ring
    have hψ' : ContDiff ℝ k (deriv ψ) := hψ.deriv'
    have hg' : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hbdry' : ∀ j < k, iteratedDeriv j (deriv ψ) a = 0 ∧ iteratedDeriv j (deriv ψ) b = 0 := by
      intro j hj
      rw [← iteratedDeriv_succ']
      exact hbdry (j + 1) (Nat.succ_lt_succ hj)
    have hih := ih hψ' hg' hbdry'
    rw [hibp', hih, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← iteratedDeriv_succ', pow_succ]
    ring

/-- Weak formulation of the 1+1D PDE-FIND system: integrating against a test function `ψ(x, t)`
vanishing at `t = 0, T` and with spatial derivatives of order `< α s` vanishing at `x = a, b`
transfers time and spatial derivatives onto `ψ`. -/
theorem weak_pde_find_identity {S m : ℕ} {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {α : Fin S → ℕ} {w : Fin S → Fin m → ℝ} {f : Fin m → ℝ → ℝ} {u ψ : ℝ → ℝ → ℝ}
    (hψ_t : ∀ x ∈ Set.Icc a b, ContDiff ℝ 1 (ψ x))
    (hu_t : ∀ x ∈ Set.Icc a b, ContDiff ℝ 1 (u x))
    (hψ_x : ∀ t ∈ Set.Icc 0 T, ∀ s : Fin S, ContDiff ℝ (α s) (fun ξ ↦ ψ ξ t))
    (hfu_x : ∀ t ∈ Set.Icc 0 T, ∀ s : Fin S, ∀ j : Fin m,
      ContDiff ℝ (α s) (fun ξ ↦ f j (u ξ t)))
    (hcont : ∀ s : Fin S, ∀ j : Fin m,
      ContinuousOn
        (fun p : ℝ × ℝ ↦ ψ p.1 p.2 * iteratedDeriv (α s) (fun ξ ↦ f j (u ξ p.2)) p.1)
        (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hψ_bdry_t : ∀ x ∈ Set.Icc a b, ψ x 0 = 0 ∧ ψ x T = 0)
    (hψ_bdry_x : ∀ t ∈ Set.Icc 0 T, ∀ s : Fin S, ∀ k < α s,
      iteratedDeriv k (fun ξ ↦ ψ ξ t) a = 0 ∧ iteratedDeriv k (fun ξ ↦ ψ ξ t) b = 0)
    (hpde : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T,
      deriv (u x) t = ∑ s : Fin S, ∑ j : Fin m,
        w s j * iteratedDeriv (α s) (fun ξ ↦ f j (u ξ t)) x) :
    -∫ x in a..b, ∫ t in (0 : ℝ)..T, deriv (ψ x) t * u x t =
      ∑ s : Fin S, ∑ j : Fin m, w s j *
        ∫ t in (0 : ℝ)..T, ∫ x in a..b,
          ((-1 : ℝ) ^ α s * iteratedDeriv (α s) (fun ξ ↦ ψ ξ t) x) * f j (u x t) := by
  have huIcc_ab : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have huIcc_0T : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hstep1 : -∫ x in a..b, ∫ t in (0 : ℝ)..T, deriv (ψ x) t * u x t =
      ∫ x in a..b, ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [huIcc_ab] at hx
    have hψ1 := hψ_t x hx
    have hu1 := hu_t x hx
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := T)
      (fun t _ ↦ (hψ1.differentiable (by simp) t).hasDerivAt)
      (fun t _ ↦ (hu1.differentiable (by simp) t).hasDerivAt)
      ((hψ1.continuous_deriv (by simp)).intervalIntegrable 0 T)
      ((hu1.continuous_deriv (by simp)).intervalIntegrable 0 T)
    have hbd := hψ_bdry_t x hx
    rw [hibp, hbd.1, hbd.2]
    ring
  let F : Fin S → Fin m → ℝ → ℝ → ℝ :=
    fun s j x t ↦ ψ x t * iteratedDeriv (α s) (fun ξ ↦ f j (u ξ t)) x
  have hF_int_t : ∀ s : Fin S, ∀ j : Fin m, ∀ x ∈ Set.Icc a b,
      IntervalIntegrable (fun t ↦ F s j x t) volume 0 T := by
    intro s j x hx
    have hct : ContinuousOn (fun t ↦ F s j x t) (Set.Icc 0 T) := by
      have hmap : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
      refine (hcont s j).comp hmap.continuousOn fun t ht ↦ ?_
      exact ⟨hx, ht⟩
    rw [← huIcc_0T] at hct
    exact hct.intervalIntegrable
  have hF_int_prod : ∀ s : Fin S, ∀ j : Fin m,
      IntegrableOn (Function.uncurry (F s j)) (Set.uIoc a b ×ˢ Set.uIoc 0 T) := by
    intro s j
    have hcomp : IntegrableOn (Function.uncurry (F s j)) (Set.Icc a b ×ˢ Set.Icc 0 T) :=
      (hcont s j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hcomp.mono_set ?_
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hT]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hF_int_x : ∀ s : Fin S, ∀ j : Fin m,
      IntervalIntegrable (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t) volume a b := by
    intro s j
    have hp := hF_int_prod s j
    rw [Set.uIoc_of_le hab, Set.uIoc_of_le hT] at hp
    change Integrable (Function.uncurry (F s j))
      (volume.restrict (Set.Ioc a b ×ˢ Set.Ioc 0 T)) at hp
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
    have hleft : Integrable (fun x ↦ ∫ t in Set.Ioc 0 T, F s j x t)
        (volume.restrict (Set.Ioc a b)) := hp.integral_prod_left
    have hleft' : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t) (Set.Ioc a b) := by
      have heq : (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t) =
          (fun x ↦ ∫ t in Set.Ioc 0 T, F s j x t) := by
        ext x
        exact intervalIntegral.integral_of_le hT
      rw [heq]
      exact hleft
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hleft'
  have hstep2 : ∫ x in a..b, ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t =
      ∑ s : Fin S, ∑ j : Fin m, w s j * ∫ x in a..b, ∫ t in (0 : ℝ)..T, F s j x t := by
    have hin : ∫ x in a..b, ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t =
        ∫ x in a..b, ∑ s : Fin S, ∑ j : Fin m, w s j * ∫ t in (0 : ℝ)..T, F s j x t := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [huIcc_ab] at hx
      have hin_t : ∫ t in (0 : ℝ)..T, ψ x t * deriv (u x) t =
          ∫ t in (0 : ℝ)..T, ∑ s : Fin S, ∑ j : Fin m, w s j * F s j x t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [huIcc_0T] at ht
        rw [hpde x hx t ht, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [F]
        ring
      rw [hin_t, intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact intervalIntegral.integral_const_mul (w s j) (fun t ↦ F s j x t)
        · intro j _
          exact (hF_int_t s j x hx).const_mul (w s j)
      · intro s _
        have hsum := IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
          (f := fun j t ↦ w s j * F s j x t) fun j _ ↦ (hF_int_t s j x hx).const_mul (w s j)
        convert hsum using 1
        ext t
        simp
    rw [hin, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact intervalIntegral.integral_const_mul (w s j) (fun x ↦ ∫ t in (0 : ℝ)..T, F s j x t)
      · intro j _
        exact (hF_int_x s j).const_mul (w s j)
    · intro s _
      have hsum := IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
        (f := fun j x ↦ w s j * ∫ t in (0 : ℝ)..T, F s j x t)
        fun j _ ↦ (hF_int_x s j).const_mul (w s j)
      convert hsum using 1
      ext x
      simp
  rw [hstep1, hstep2]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [intervalIntegral_intervalIntegral_swap (hF_int_prod s j)]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [huIcc_0T] at ht
  exact ibp_iteratedDeriv (α s) (hψ_x t ht s) (hfu_x t ht s j) (hψ_bdry_x t ht s)

end PdeFind

section GronwallRecovery

/-- Pointwise Gronwall trajectory-perturbation bound (`app:R`, lines 1154–1194): if `x₁ 0 = x₂ 0`,
`x₁' = F₁(x₁)`, `x₂' = F₂(x₂)`, `F₂` is `K`-Lipschitz along `(x₁, x₂)`, and
`‖F₁(x₁ t) - F₂(x₁ t)‖ ≤ δ` on `[0, T]`, then `‖x₁ t - x₂ t‖ ≤ gronwallBound 0 K δ t`. -/
theorem ode_trajectory_gronwall_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K δ : ℝ} {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hF₂ : ∀ t ∈ Set.Icc 0 T, ‖F₂ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖)
    (hpert : ∀ t ∈ Set.Icc 0 T, ‖F₁ (x₁ t) - F₂ (x₁ t)‖ ≤ δ) :
    ∀ t ∈ Set.Icc 0 T, ‖x₁ t - x₂ t‖ ≤ gronwallBound 0 K δ t := by
  have hcont : ContinuousOn (fun t ↦ x₁ t - x₂ t) (Set.Icc 0 T) :=
    ContinuousOn.sub (fun t ht ↦ (hx₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hx₂ t ht).continuousAt.continuousWithinAt)
  have hderiv : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun s ↦ x₁ s - x₂ s) (F₁ (x₁ t) - F₂ (x₂ t)) (Set.Ici t) t :=
    fun t ht ↦ ((hx₁ t (Set.Ico_subset_Icc_self ht)).sub
      (hx₂ t (Set.Ico_subset_Icc_self ht))).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ico 0 T,
      ‖F₁ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖ + δ := by
    intro t ht
    have ht' := Set.Ico_subset_Icc_self ht
    have htri : ‖F₁ (x₁ t) - F₂ (x₂ t)‖ ≤
        ‖F₁ (x₁ t) - F₂ (x₁ t)‖ + ‖F₂ (x₁ t) - F₂ (x₂ t)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ (F₂ (x₁ t)) _
    linarith [hpert t ht', hF₂ t ht']
  intro t ht
  simpa [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    hcont hderiv (by simp [hx₀]) hbound t ht

/-- Pointwise Gronwall trajectory-perturbation bound assuming global `LipschitzWith K F₂`. -/
theorem ode_trajectory_gronwall_bound_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T δ : ℝ} {K : ℝ≥0} {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hF₂ : LipschitzWith K F₂)
    (hpert : ∀ t ∈ Set.Icc 0 T, ‖F₁ (x₁ t) - F₂ (x₁ t)‖ ≤ δ) :
    ∀ t ∈ Set.Icc 0 T, ‖x₁ t - x₂ t‖ ≤ gronwallBound 0 (K : ℝ) δ t :=
  ode_trajectory_gronwall_bound hx₀ hx₁ hx₂
    (fun t _ ↦ by simpa [dist_eq_norm] using hF₂.dist_le_mul (x₁ t) (x₂ t)) hpert

private theorem intervalIntegral_norm_le_sqrt_mul_sqrt_sq {a b : ℝ} (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc a b)) :
    ∫ s in a..b, |φ s| ≤ Real.sqrt (b - a) * Real.sqrt (∫ s in a..b, φ s ^ 2) := by
  have h1 : IntervalIntegrable (fun s ↦ |φ s|) volume a b :=
    (hφ.abs.mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ φ s ^ 2) volume a b :=
    ((hφ.pow 2).mono (Set.uIcc_of_le hab ▸ Subset.rfl)).intervalIntegrable
  have hcs : (∫ s in a..b, |φ s|) ^ 2 ≤ (b - a) * ∫ s in a..b, φ s ^ 2 := by
    let I0 : ℝ := ∫ s in a..b, |φ s|
    let I2 : ℝ := ∫ s in a..b, φ s ^ 2
    have hpoly : ∀ r : ℝ, 0 ≤ (b - a) * r ^ 2 - 2 * I0 * r + I2 := by
      intro r
      have hsq_int : IntervalIntegrable (fun s ↦ (|φ s| - r) ^ 2) volume a b := by
        have hc : ContinuousOn (fun s ↦ (|φ s| - r) ^ 2) (Set.uIcc a b) := by
          rw [Set.uIcc_of_le hab]
          exact ((hφ.abs.sub continuousOn_const).pow 2)
        exact hc.intervalIntegrable
      have hnonneg : 0 ≤ ∫ s in a..b, (|φ s| - r) ^ 2 :=
        intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
      have hexp : ∫ s in a..b, (|φ s| - r) ^ 2 =
          I2 - 2 * r * I0 + r ^ 2 * (b - a) := by
        have heq : (fun s ↦ (|φ s| - r) ^ 2) =
            (fun s ↦ φ s ^ 2 - 2 * r * |φ s| + r ^ 2) := by
          ext s
          rw [sub_sq, sq_abs]
          ring
        rw [heq, intervalIntegral.integral_add ((h2.sub (h1.const_mul (2 * r))))
          intervalIntegrable_const, intervalIntegral.integral_sub h2 (h1.const_mul (2 * r)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [I0, I2]
        ring
      linarith
    rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hba0 | hbapos
    · have haeqb : a = b := by linarith
      subst haeqb
      simp
    · have hbad := hpoly (I0 / (b - a))
      have hcalc : (b - a) * (I0 / (b - a)) ^ 2 - 2 * I0 * (I0 / (b - a)) + I2 =
          I2 - I0 ^ 2 / (b - a) := by
        field_simp [hbapos.ne']
        ring
      rw [hcalc] at hbad
      have hle : I0 ^ 2 / (b - a) ≤ I2 := by linarith
      have hmul : I0 ^ 2 ≤ I2 * (b - a) := (div_le_iff₀ hbapos).mp hle
      dsimp only [I0, I2] at hmul
      linarith
  have hI0_nn : 0 ≤ ∫ s in a..b, |φ s| :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ abs_nonneg _
  have hI2_nn : 0 ≤ ∫ s in a..b, φ s ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  refine (sq_le_sq₀ hI0_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt hI2_nn]
  exact hcs

private theorem gronwall_linear_bound_mul_exp {K g t : ℝ} :
    g + K * gronwallBound 0 K g t = g * Real.exp (K * t) := by
  by_cases hK0 : K = 0
  · simp [hK0, gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]
    field_simp [hK0]
    ring

/-- Integral / `L²`-perturbation trajectory bound (`app:R`, line 1191): under the same ODE
hypotheses with `0 ≤ K` and continuous vector fields along the trajectories, for every
`t ∈ Set.Icc 0 T`,
`‖x₁ t - x₂ t‖ ≤ √t * √(∫ s in 0..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) * exp (K * t)`. -/
theorem ode_trajectory_l2_perturbation_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T K : ℝ} (hK : 0 ≤ K) {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hcont₁ : ContinuousOn (fun t ↦ F₁ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₁ : ContinuousOn (fun t ↦ F₂ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₂ : ContinuousOn (fun t ↦ F₂ (x₂ t)) (Set.Icc 0 T))
    (hF₂ : ∀ t ∈ Set.Icc 0 T, ‖F₂ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x₁ t - x₂ t‖ ≤
        Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := by
  intro t₀ ht₀
  have ht₀_nn : 0 ≤ t₀ := ht₀.1
  have hsubIcc : Set.Icc 0 t₀ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht₀.2
  have hcont_x : ContinuousOn (fun s ↦ x₁ s - x₂ s) (Set.Icc 0 t₀) :=
    ContinuousOn.sub (fun s hs ↦ (hx₁ s (hsubIcc hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hx₂ s (hsubIcc hs)).continuousAt.continuousWithinAt)
  have hcont_err : ContinuousOn (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖) (Set.Icc 0 t₀) :=
    ((hcont₁.mono hsubIcc).sub (hcont₂₁.mono hsubIcc)).norm
  have hcont_diff : ContinuousOn (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₂ s)‖) (Set.Icc 0 t₀) :=
    ((hcont₁.mono hsubIcc).sub (hcont₂₂.mono hsubIcc)).norm
  have hcont_normx : ContinuousOn (fun s ↦ ‖x₁ s - x₂ s‖) (Set.Icc 0 t₀) :=
    hcont_x.norm
  have hint_diff : ∀ s ∈ Set.Icc 0 t₀,
      IntervalIntegrable (fun u ↦ ‖F₁ (x₁ u) - F₂ (x₂ u)‖) volume 0 s := fun s hs ↦ by
    have hs_sub : Set.uIcc 0 s ⊆ Set.Icc 0 t₀ := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc_right hs.2
    exact (hcont_diff.mono hs_sub).intervalIntegrable
  have hB_cont : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₂ u)‖)
      (Set.Icc 0 t₀) := by
    have hint_t₀ : IntervalIntegrable (fun u ↦ ‖F₁ (x₁ u) - F₂ (x₂ u)‖) volume 0 t₀ :=
      hint_diff t₀ ⟨ht₀_nn, le_rfl⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint_t₀
      (Set.left_mem_uIcc)
    rw [Set.uIcc_of_le ht₀_nn] at hprim
    exact hprim
  have hB_deriv : ∀ s ∈ Set.Ico 0 t₀,
      HasDerivWithinAt (fun r ↦ ∫ u in (0 : ℝ)..r, ‖F₁ (x₁ u) - F₂ (x₂ u)‖)
        ‖F₁ (x₁ s) - F₂ (x₂ s)‖ (Set.Ici s) s := by
    intro s hs
    have : Fact (s ∈ Set.Icc 0 t₀) := ⟨Set.Ico_subset_Icc_self hs⟩
    have hIcc : HasDerivWithinAt (fun r ↦ ∫ u in (0 : ℝ)..r, ‖F₁ (x₁ u) - F₂ (x₂ u)‖)
        ‖F₁ (x₁ s) - F₂ (x₂ s)‖ (Set.Icc 0 t₀) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hint_diff s (Set.Ico_subset_Icc_self hs))
        (hcont_diff.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (hcont_diff.continuousWithinAt (Set.Ico_subset_Icc_self hs))
    exact hIcc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
  have hnorm_le_int : ∀ s ∈ Set.Icc 0 t₀,
      ‖x₁ s - x₂ s‖ ≤ ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₂ u)‖ := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' hcont_x ?_ ?_ hB_cont hB_deriv
      fun _ _ ↦ le_rfl
    · intro s hs
      exact ((hx₁ s (hsubIcc (Set.Ico_subset_Icc_self hs))).sub
        (hx₂ s (hsubIcc (Set.Ico_subset_Icc_self hs)))).hasDerivWithinAt
    · simp [hx₀]
  let g : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₁ u)‖
  let I : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, ‖x₁ u - x₂ u‖
  have hint_err : ∀ s ∈ Set.Icc 0 t₀,
      IntervalIntegrable (fun u ↦ ‖F₁ (x₁ u) - F₂ (x₁ u)‖) volume 0 s := fun s hs ↦ by
    have hs_sub : Set.uIcc 0 s ⊆ Set.Icc 0 t₀ := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc_right hs.2
    exact (hcont_err.mono hs_sub).intervalIntegrable
  have hint_normx : ∀ s ∈ Set.Icc 0 t₀,
      IntervalIntegrable (fun u ↦ ‖x₁ u - x₂ u‖) volume 0 s := fun s hs ↦ by
    have hs_sub : Set.uIcc 0 s ⊆ Set.Icc 0 t₀ := by
      rw [Set.uIcc_of_le hs.1]
      exact Set.Icc_subset_Icc_right hs.2
    exact (hcont_normx.mono hs_sub).intervalIntegrable
  have hstep_le : ∀ s ∈ Set.Icc 0 t₀, ‖x₁ s - x₂ s‖ ≤ g s + K * I s := by
    intro s hs
    have htri_int : ∫ u in (0 : ℝ)..s, ‖F₁ (x₁ u) - F₂ (x₂ u)‖ ≤
        ∫ u in (0 : ℝ)..s, (‖F₁ (x₁ u) - F₂ (x₁ u)‖ + K * ‖x₁ u - x₂ u‖) := by
      refine intervalIntegral.integral_mono_on hs.1 (hint_diff s hs)
        ((hint_err s hs).add ((hint_normx s hs).const_mul K)) fun u hu ↦ ?_
      have htri : ‖F₁ (x₁ u) - F₂ (x₂ u)‖ ≤
          ‖F₁ (x₁ u) - F₂ (x₁ u)‖ + ‖F₂ (x₁ u) - F₂ (x₂ u)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ (F₂ (x₁ u)) _
      have huT : u ∈ Set.Icc 0 T := hsubIcc ⟨hu.1, hu.2.trans hs.2⟩
      linarith [hF₂ u huT]
    have hlin : ∫ u in (0 : ℝ)..s, (‖F₁ (x₁ u) - F₂ (x₁ u)‖ + K * ‖x₁ u - x₂ u‖) =
        g s + K * I s := by
      rw [intervalIntegral.integral_add (hint_err s hs) ((hint_normx s hs).const_mul K),
        intervalIntegral.integral_const_mul]
    exact (hnorm_le_int s hs).trans (htri_int.trans_eq hlin)
  have hg_mono : ∀ s ∈ Set.Icc 0 t₀, g s ≤ g t₀ := by
    intro s hs
    have hdiff : g t₀ - g s = ∫ u in s..t₀, ‖F₁ (x₁ u) - F₂ (x₁ u)‖ := by
      dsimp [g]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_err s hs)
        (by
          have hs_sub : Set.uIcc s t₀ ⊆ Set.Icc 0 t₀ := by
            rw [Set.uIcc_of_le hs.2]
            exact Set.Icc_subset_Icc_left hs.1
          exact (hcont_err.mono hs_sub).intervalIntegrable)
      linarith
    have hnn : 0 ≤ ∫ u in s..t₀, ‖F₁ (x₁ u) - F₂ (x₁ u)‖ :=
      intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _
    linarith
  have hI_cont : ContinuousOn I (Set.Icc 0 t₀) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (hint_normx t₀ ⟨ht₀_nn, le_rfl⟩) Set.left_mem_uIcc
    rw [Set.uIcc_of_le ht₀_nn] at hprim
    exact hprim
  have hI_deriv : ∀ s ∈ Set.Ico 0 t₀,
      HasDerivWithinAt I ‖x₁ s - x₂ s‖ (Set.Ici s) s := by
    intro s hs
    have : Fact (s ∈ Set.Icc 0 t₀) := ⟨Set.Ico_subset_Icc_self hs⟩
    have hIcc : HasDerivWithinAt I ‖x₁ s - x₂ s‖ (Set.Icc 0 t₀) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hint_normx s (Set.Ico_subset_Icc_self hs))
        (hcont_normx.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s)
        (hcont_normx.continuousWithinAt (Set.Ico_subset_Icc_self hs))
    exact hIcc.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE hs.2) fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩)
  have hI_gron : I t₀ ≤ gronwallBound 0 K (g t₀) t₀ := by
    have hgron := le_gronwallBound_of_liminf_deriv_right_le
      (f := I) (f' := fun s ↦ ‖x₁ s - x₂ s‖) (δ := 0) (K := K) (ε := g t₀)
      (a := 0) (b := t₀) hI_cont
      (fun s hs _ hr ↦ (hI_deriv s hs).liminf_right_slope_le hr)
      (by simp [I])
      (fun s hs ↦ by
        have h1 := hstep_le s (Set.Ico_subset_Icc_self hs)
        have h2 := hg_mono s (Set.Ico_subset_Icc_self hs)
        linarith)
      t₀ ⟨ht₀_nn, le_rfl⟩
    simpa [sub_zero] using hgron
  have hmain_g : ‖x₁ t₀ - x₂ t₀‖ ≤ g t₀ * Real.exp (K * t₀) := by
    calc ‖x₁ t₀ - x₂ t₀‖
        ≤ g t₀ + K * I t₀ := hstep_le t₀ ⟨ht₀_nn, le_rfl⟩
      _ ≤ g t₀ + K * gronwallBound 0 K (g t₀) t₀ := by
          gcongr
      _ = g t₀ * Real.exp (K * t₀) := gronwall_linear_bound_mul_exp
  have hcs : g t₀ ≤ Real.sqrt t₀ * Real.sqrt (∫ s in (0 : ℝ)..t₀, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) := by
    have hcs0 := intervalIntegral_norm_le_sqrt_mul_sqrt_sq ht₀_nn
      (φ := fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖) hcont_err
    have habs : (fun s ↦ |‖F₁ (x₁ s) - F₂ (x₁ s)‖|) = (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖) := by
      ext s
      exact abs_of_nonneg (norm_nonneg _)
    have hsq : (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) =
        (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) := rfl
    simpa only [g, sub_zero, habs, hsq] using hcs0
  calc ‖x₁ t₀ - x₂ t₀‖
      ≤ g t₀ * Real.exp (K * t₀) := hmain_g
    _ ≤ (Real.sqrt t₀ * Real.sqrt (∫ s in (0 : ℝ)..t₀, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2)) *
          Real.exp (K * t₀) := by
        gcongr

/-- Uniform `L²[0, T]` perturbation bound (`app:R`, line 1191): for every `t ∈ Set.Icc 0 T`,
`‖x₁ t - x₂ t‖ ≤ √t * √(∫ s in 0..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) * exp (K * t)`. -/
theorem ode_trajectory_l2_perturbation_bound_total {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T K : ℝ} (hK : 0 ≤ K) {x₁ x₂ : ℝ → E} {F₁ F₂ : E → E}
    (hx₀ : x₁ 0 = x₂ 0)
    (hx₁ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₁ (F₁ (x₁ t)) t)
    (hx₂ : ∀ t ∈ Set.Icc 0 T, HasDerivAt x₂ (F₂ (x₂ t)) t)
    (hcont₁ : ContinuousOn (fun t ↦ F₁ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₁ : ContinuousOn (fun t ↦ F₂ (x₁ t)) (Set.Icc 0 T))
    (hcont₂₂ : ContinuousOn (fun t ↦ F₂ (x₂ t)) (Set.Icc 0 T))
    (hF₂ : ∀ t ∈ Set.Icc 0 T, ‖F₂ (x₁ t) - F₂ (x₂ t)‖ ≤ K * ‖x₁ t - x₂ t‖) :
    ∀ t ∈ Set.Icc 0 T,
      ‖x₁ t - x₂ t‖ ≤
        Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := by
  intro t ht
  have hbase := ode_trajectory_l2_perturbation_bound hK hx₀ hx₁ hx₂ hcont₁ hcont₂₁ hcont₂₂ hF₂ t ht
  have hsq_cont : ContinuousOn (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) (Set.Icc 0 T) :=
    ((hcont₁.sub hcont₂₁).norm).pow 2
  have h1 : IntervalIntegrable (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) volume 0 t := by
    refine (hsq_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have h2 : IntervalIntegrable (fun s ↦ ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) volume t T := by
    refine (hsq_cont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le ht.2]
    exact Set.Icc_subset_Icc_left ht.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hnn : 0 ≤ ∫ s in t..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2 :=
    intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
  have hle_int : ∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2 := by linarith
  have hsqrt_le : Real.sqrt (∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) ≤
      Real.sqrt (∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) :=
    Real.sqrt_le_sqrt hle_int
  calc ‖x₁ t - x₂ t‖
      ≤ Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..t, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := hbase
    _ ≤ Real.sqrt t * Real.sqrt (∫ s in (0 : ℝ)..T, ‖F₁ (x₁ s) - F₂ (x₁ s)‖ ^ 2) *
          Real.exp (K * t) := by
        gcongr

end GronwallRecovery

section ZSindy

variable {m n : Type*} [Fintype m]

/-- Inner-product representation `ssRegSub D S y = ⟪y, dictProj D S y⟫_ℝ`. -/
theorem ssRegSub_eq_inner (D : Matrix m n ℝ) (S : Finset n) (y : EuclideanSpace ℝ m) :
    ssRegSub D S y = ⟪y, dictProj D S y⟫_ℝ := by
  simpa [ssRegSub_def, ssRegTotal_def, dictProj_def, fullProj_def] using
    ssRegTotal_eq_inner (subDict D S) y

/-- Residual norm splitting `‖y - dictProj D S y‖² = ‖y‖² - ssRegSub D S y`. -/
theorem norm_sq_sub_dictProj_eq_sub_ssRegSub (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ‖y - dictProj D S y‖ ^ 2 = ‖y‖ ^ 2 - ssRegSub D S y := by
  have horth : ⟪y - dictProj D S y, dictProj D S y⟫_ℝ = 0 := by
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero y _
      (Submodule.starProjection_apply_mem _ _)
  have hdecomp : y = (y - dictProj D S y) + dictProj D S y := (sub_add_cancel y _).symm
  have hpyth : ‖y‖ ^ 2 = ‖y - dictProj D S y‖ ^ 2 + ‖dictProj D S y‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth]
    ring
  rw [ssRegSub_def]
  linarith

/-- Residual norm splitting `‖y - dictProj D S y‖² = ‖y‖² - ⟪y, dictProj D S y⟫_ℝ`. -/
theorem norm_sq_sub_dictProj_eq_sub_inner (D : Matrix m n ℝ) (S : Finset n)
    (y : EuclideanSpace ℝ m) :
    ‖y - dictProj D S y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, dictProj D S y⟫_ℝ := by
  rw [norm_sq_sub_dictProj_eq_sub_ssRegSub, ssRegSub_eq_inner]

section ZSindyGram

variable [DecidableEq n]

/-- Gram-inverse quadratic form representation of `ssRegSub` (`app2-Z`, lines 1368, 1389):
under `FullColumnRank (subDict D S)`,
`ssRegSub D S y` equals `((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ` applied to
`((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp)`. -/
theorem ssRegSub_eq_gram_inv_quadForm {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) (y : EuclideanSpace ℝ m) :
    ssRegSub D S y =
      ((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
        (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp)) := by
  have hpd : (Matrix.colGram (subDict D S)).PosDef :=
    (fullColumnRank_iff_colGram_posDef (subDict D S)).mp hS
  have hpinv : Matrix.pinv (subDict D S) =
      ((subDict D S)ᵀ * subDict D S)⁻¹ * (subDict D S)ᵀ := by
    simpa [Matrix.colGram_def] using Matrix.pinv_eq_inv_colGram_mul_transpose hpd
  have htot : ssRegSub D S y = ssRegTotal (subDict D S) y := by
    rw [ssRegSub_def, ssRegTotal_def, dictProj_def, fullProj_def]
  rw [htot, ssRegTotal_eq_pinv_dotProduct, hpinv, ← Matrix.mulVec_mulVec, dotProduct_comm]

/-- Z-SINDy free energy `F_S` of a sub-dictionary `S` (`app2-Z`, line 1366). -/
def zSindyFreeEnergy (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Z₀ ρ lam T dt : ℝ) (S : Finset n) : ℝ :=
  -Real.log Z₀ - (S.card : ℝ) / 2 * Real.log (2 * Real.pi * ρ ^ 2) +
    (1 / 2) * Real.log (Matrix.det ((subDict D S)ᵀ * subDict D S)) -
    (1 / (2 * ρ ^ 2)) *
      (((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
        (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp))) +
    lam * (T / dt) * (S.card : ℝ)

/-- Definitional equation for `zSindyFreeEnergy`. -/
theorem zSindyFreeEnergy_def (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Z₀ ρ lam T dt : ℝ) (S : Finset n) :
    zSindyFreeEnergy D y Z₀ ρ lam T dt S =
      -Real.log Z₀ - (S.card : ℝ) / 2 * Real.log (2 * Real.pi * ρ ^ 2) +
        (1 / 2) * Real.log (Matrix.det ((subDict D S)ᵀ * subDict D S)) -
        (1 / (2 * ρ ^ 2)) *
          (((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
            (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp))) +
        lam * (T / dt) * (S.card : ℝ) := by rfl

/-- Residual-error form of the Z-SINDy free energy (`app2-Z`, lines 1371–1375): under
`FullColumnRank (subDict D S)` and `ρ ≠ 0`, `zSindyFreeEnergy` equals an affine rescaling of
`‖y - dictProj D S y‖² + c₁ |S| + c₂ log det (D_Sᵀ D_S)`. -/
theorem zSindy_freeEnergy_eq_residual_form {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) (y : EuclideanSpace ℝ m)
    (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) :
    zSindyFreeEnergy D y Z₀ ρ lam T dt S =
      (-Real.log Z₀ - ‖y‖ ^ 2 / (2 * ρ ^ 2)) +
        (1 / (2 * ρ ^ 2)) *
          (‖y - dictProj D S y‖ ^ 2 +
            (2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))) *
              (S.card : ℝ) +
            ρ ^ 2 * Real.log (Matrix.det ((subDict D S)ᵀ * subDict D S))) := by
  have hgram := ssRegSub_eq_gram_inv_quadForm hS y
  have hres := norm_sq_sub_dictProj_eq_sub_ssRegSub D S y
  rw [zSindyFreeEnergy_def, ← hgram, hres]
  field_simp [hρ]
  ring

/-- Pairwise minimization equivalence between `zSindyFreeEnergy` and the residual objective
`‖y - dictProj D S y‖² + c₁ |S| + c₂ log det (D_Sᵀ D_S)` (`app2-Z`, line 1374). -/
theorem zSindy_freeEnergy_le_iff_residual {D : Matrix m n ℝ} {S₁ S₂ : Finset n}
    (hS₁ : FullColumnRank (subDict D S₁)) (hS₂ : FullColumnRank (subDict D S₂))
    (y : EuclideanSpace ℝ m) (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) :
    let c₁ := 2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))
    let c₂ := ρ ^ 2
    zSindyFreeEnergy D y Z₀ ρ lam T dt S₁ ≤ zSindyFreeEnergy D y Z₀ ρ lam T dt S₂ ↔
      ‖y - dictProj D S₁ y‖ ^ 2 + c₁ * (S₁.card : ℝ) +
          c₂ * Real.log (Matrix.det ((subDict D S₁)ᵀ * subDict D S₁)) ≤
        ‖y - dictProj D S₂ y‖ ^ 2 + c₁ * (S₂.card : ℝ) +
          c₂ * Real.log (Matrix.det ((subDict D S₂)ᵀ * subDict D S₂)) := by
  intro c₁ c₂
  rw [zSindy_freeEnergy_eq_residual_form hS₁ y Z₀ hρ lam T dt,
    zSindy_freeEnergy_eq_residual_form hS₂ y Z₀ hρ lam T dt]
  have hpos : 0 < (1 : ℝ) / (2 * ρ ^ 2) := by positivity
  rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hpos]

/-- Pairwise equivalence between minimizing `zSindyFreeEnergy` and maximizing
`⟪y, dictProj D S y⟫_ℝ - c₁ |S| - c₂ log det (D_Sᵀ D_S)` (`app2-Z`, lines 1371–1372). -/
theorem zSindy_freeEnergy_le_iff_projected {D : Matrix m n ℝ} {S₁ S₂ : Finset n}
    (hS₁ : FullColumnRank (subDict D S₁)) (hS₂ : FullColumnRank (subDict D S₂))
    (y : EuclideanSpace ℝ m) (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) :
    let c₁ := 2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))
    let c₂ := ρ ^ 2
    zSindyFreeEnergy D y Z₀ ρ lam T dt S₁ ≤ zSindyFreeEnergy D y Z₀ ρ lam T dt S₂ ↔
      ⟪y, dictProj D S₂ y⟫_ℝ - c₁ * (S₂.card : ℝ) -
          c₂ * Real.log (Matrix.det ((subDict D S₂)ᵀ * subDict D S₂)) ≤
        ⟪y, dictProj D S₁ y⟫_ℝ - c₁ * (S₁.card : ℝ) -
          c₂ * Real.log (Matrix.det ((subDict D S₁)ᵀ * subDict D S₁)) := by
  intro c₁ c₂
  have hres := zSindy_freeEnergy_le_iff_residual hS₁ hS₂ y Z₀ hρ lam T dt
  dsimp only at hres
  rw [hres, norm_sq_sub_dictProj_eq_sub_inner, norm_sq_sub_dictProj_eq_sub_inner]
  dsimp only [c₁, c₂]
  constructor <;> intro h <;> linarith

/-- Global `IsMinOn`/`IsMaxOn` equivalence for Z-SINDy free energy over full-column-rank
sub-dictionaries (`app2-Z`, lines 1371–1375). -/
theorem zSindy_freeEnergy_isMinOn_iff_isMaxOn (D : Matrix m n ℝ) (y : EuclideanSpace ℝ m)
    (Z₀ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (lam T dt : ℝ) (S : Finset n)
    (hS : FullColumnRank (subDict D S)) :
    let ℱ : Set (Finset n) := {T : Finset n | FullColumnRank (subDict D T)}
    let c₁ := 2 * ρ ^ 2 * (lam * (T / dt) - (1 / 2) * Real.log (2 * Real.pi * ρ ^ 2))
    let c₂ := ρ ^ 2
    IsMinOn (zSindyFreeEnergy D y Z₀ ρ lam T dt) ℱ S ↔
      IsMaxOn (fun A : Finset n ↦ ⟪y, dictProj D A y⟫_ℝ - c₁ * (A.card : ℝ) -
        c₂ * Real.log (Matrix.det ((subDict D A)ᵀ * subDict D A))) ℱ S := by
  intro ℱ c₁ c₂
  constructor
  · intro hmin A hA
    exact (zSindy_freeEnergy_le_iff_projected hS hA y Z₀ hρ lam T dt).mp (hmin hA)
  · intro hmax A hA
    exact (zSindy_freeEnergy_le_iff_projected hS hA y Z₀ hρ lam T dt).mpr (hmax hA)

/-- Gram-inverse form of the Z-SINDy projected tradeoff objective (`app2-Z`, lines 1388–1389):
when `FullColumnRank (subDict D S)`,
`⟪y, dictProj D S y⟫_ℝ - lam * |S|` equals
`((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp))`
minus `lam * |S|`. -/
theorem zSindy_tradeoff_gram_inv_eq {D : Matrix m n ℝ} {S : Finset n}
    (hS : FullColumnRank (subDict D S)) (y : EuclideanSpace ℝ m) (lam : ℝ) :
    ⟪y, dictProj D S y⟫_ℝ - lam * (S.card : ℝ) =
      ((subDict D S)ᵀ *ᵥ y.ofLp) ⬝ᵥ
        (((subDict D S)ᵀ * subDict D S)⁻¹ *ᵥ ((subDict D S)ᵀ *ᵥ y.ofLp)) - lam * (S.card : ℝ) := by
  rw [← ssRegSub_eq_inner, ssRegSub_eq_gram_inv_quadForm hS y]

end ZSindyGram

section ZSindyTradeoff

variable [Fintype n]

/-- Sparsity-accuracy tradeoff identity when `y ∈ Matrix.colSubspace D` (`app2-Z`, lines
1382–1384, repairing the sign slip `+ λ |S|` in line 1384):
`‖(fullProj D - dictProj D S) y‖² + lam * |S| = ‖y‖² - (⟪y, dictProj D S y⟫_ℝ - lam * |S|)`. -/
theorem zSindy_tradeoff_sq_eq {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ∈ Matrix.colSubspace D) (S : Finset n) (lam : ℝ) :
    ‖(fullProj D - dictProj D S) y‖ ^ 2 + lam * (S.card : ℝ) =
      ‖y‖ ^ 2 - (⟪y, dictProj D S y⟫_ℝ - lam * (S.card : ℝ)) := by
  have hfull : fullProj D y = y := by
    rw [fullProj_def]
    exact (Matrix.colSubspace D).starProjection_eq_self_iff.mpr hy
  rw [sub_apply, hfull, norm_sq_sub_dictProj_eq_sub_inner]
  ring

/-- Pairwise minimization-maximization equivalence for the Z-SINDy sparsity tradeoff (`app2-Z`,
lines 1382–1389). -/
theorem zSindy_tradeoff_le_iff {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m}
    (hy : y ∈ Matrix.colSubspace D) (S₁ S₂ : Finset n) (lam : ℝ) :
    ‖(fullProj D - dictProj D S₁) y‖ ^ 2 + lam * (S₁.card : ℝ) ≤
        ‖(fullProj D - dictProj D S₂) y‖ ^ 2 + lam * (S₂.card : ℝ) ↔
      ⟪y, dictProj D S₂ y⟫_ℝ - lam * (S₂.card : ℝ) ≤
        ⟪y, dictProj D S₁ y⟫_ℝ - lam * (S₁.card : ℝ) := by
  rw [zSindy_tradeoff_sq_eq hy S₁ lam, zSindy_tradeoff_sq_eq hy S₂ lam]
  constructor <;> intro h <;> linarith

end ZSindyTradeoff

end ZSindy

section OmpIdentities

variable {m n : Type*} [Fintype m]

/-- Signed symmetry of the orthogonal residual projector (`app2-OMP`, `\eqref{app:C-1}`):
`⟪colVec D i, y - dictProj D S y⟫_ℝ = ⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ`. -/
theorem inner_colVec_sub_dictProj_eq (D : Matrix m n ℝ) (S : Finset n) (i : n)
    (y : EuclideanSpace ℝ m) :
    ⟪colVec D i, y - dictProj D S y⟫_ℝ = ⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ := by
  rw [inner_sub_right, inner_sub_left, dictProj_def,
    Submodule.inner_starProjection_left_eq_right]

/-- OMP correlation identity (`app2-OMP`, `\eqref{app:C-1}`, line 1414):
`|⟪colVec D i, y - dictProj D S y⟫_ℝ| = |⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ|`. -/
theorem omp_inner_residual_eq (D : Matrix m n ℝ) (S : Finset n) (i : n)
    (y : EuclideanSpace ℝ m) :
    |⟪colVec D i, y - dictProj D S y⟫_ℝ| = |⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ| := by
  rw [inner_colVec_sub_dictProj_eq]

section OmpDecidable

variable [DecidableEq n]

/-- Bridge between `itemScore (subDict D (insert i S))` and the projection-difference norm
`‖(dictProj D (insert i S) - dictProj D S) y‖` when `i ∉ S`. -/
theorem itemScore_subDict_insert_mul_norm {D : Matrix m n ℝ} {S : Finset n} {i : n}
    (hi : i ∉ S) {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    itemScore (subDict D (insert i S)) ⟨i, Finset.mem_insert_self i S⟩ y * ‖y‖ =
      ‖(dictProj D (insert i S) - dictProj D S) y‖ := by
  let T := insert i S
  let idx : T := ⟨i, Finset.mem_insert_self i S⟩
  have hcol : ∀ (x : n) (hx : x ∈ T), colVec (subDict D T) ⟨x, hx⟩ = colVec D x := by
    intro x hx
    ext r
    simp [T]
  have hfullT : fullProj (subDict D T) = dictProj D T := by
    rw [fullProj_def, dictProj_def]
  have heraseT : dictProj (subDict D T) (Finset.univ \ {idx}) = dictProj D S := by
    rw [dictProj_def, dictProj_def]
    congr 1
    rw [colSubspace_subDict_eq_span, colSubspace_subDict_eq_span]
    congr 1
    ext v
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, Subtype.exists]
    constructor
    · rintro ⟨x, hxT, hne, rfl⟩
      have hxne : x ≠ i := fun h ↦ hne (Subtype.ext h)
      have hxS : x ∈ S := (Finset.mem_insert.mp hxT).resolve_left hxne
      exact ⟨x, hxS, (hcol x hxT).symm⟩
    · rintro ⟨x, hxS, rfl⟩
      have hxT : x ∈ T := Finset.mem_insert_of_mem hxS
      have hne : (⟨x, hxT⟩ : T) ≠ idx := by
        intro h
        have hx' : x = i := congrArg Subtype.val h
        exact hi (hx' ▸ hxS)
      exact ⟨x, hxT, hne, hcol x hxT⟩
  rw [itemScore_def, dictScore_def, hfullT, heraseT]
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  exact div_mul_cancel₀ _ hypos.ne'

/-- OMP residual-correlation identity (`app2-OMP`, `\eqref{app:C-2}` first line): for `i ∉ S` and
`FullColumnRank (subDict D (insert i S))`, `|⟪colVec D i, y - dictProj D S y⟫_ℝ|` equals
`‖(dictProj D (insert i S) - dictProj D S) y‖ * ‖colVec D i - dictProj D S (colVec D i)‖`. -/
theorem omp_inner_residual_eq_norm_projDiff {D : Matrix m n ℝ} {S : Finset n} {i : n}
    (hi : i ∉ S) (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    |⟪colVec D i, y - dictProj D S y⟫_ℝ| =
      ‖(dictProj D (insert i S) - dictProj D S) y‖ *
        ‖colVec D i - dictProj D S (colVec D i)‖ := by
  have herase : (insert i S) \ {i} = S := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hi]
  let u : EuclideanSpace ℝ m := colVec D i - dictProj D S (colVec D i)
  let v : EuclideanSpace ℝ m := (dictProj D (insert i S) - dictProj D S) y
  have hpos : 0 < ‖u‖ := by
    have h := norm_sub_dictProj_erase_pos hFull (Finset.mem_insert_self i S)
    simpa [u, herase] using h
  have hv_mem : v ∈ Matrix.colSubspace (subDict D (insert i S)) := by
    dsimp only [v]
    rw [sub_apply]
    refine (Matrix.colSubspace (subDict D (insert i S))).sub_mem ?_ ?_
    · rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
    · refine colSubspace_subDict_mono (Finset.subset_insert i S) ?_
      rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
  have hspan : Matrix.colSubspace (subDict D (insert i S)) =
      (Submodule.span ℝ {colVec D i}) ⊔ Matrix.colSubspace (subDict D S) := by
    rw [colSubspace_subDict_eq_span, colSubspace_subDict_eq_span, Finset.coe_insert,
      Set.image_insert_eq, Submodule.span_insert]
  rcases Submodule.mem_sup.mp (hspan ▸ hv_mem) with ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩
  rcases Submodule.mem_span_singleton.mp hw₁ with ⟨c, rfl⟩
  let z : EuclideanSpace ℝ m := c • dictProj D S (colVec D i) + w₂
  have hz : z ∈ Matrix.colSubspace (subDict D S) := by
    refine (Matrix.colSubspace (subDict D S)).add_mem ?_ hw₂
    refine (Matrix.colSubspace (subDict D S)).smul_mem c ?_
    rw [dictProj_def]
    exact Submodule.starProjection_apply_mem _ _
  have hv_decomp : v = c • u + z := by
    dsimp only [u, z]
    rw [← hw_eq, smul_sub]
    abel
  have hu_orth : ⟪u, z⟫_ℝ = 0 := by
    dsimp only [u]
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero (colVec D i) z hz
  have hv_orth : ⟪v, z⟫_ℝ = 0 := by
    have hz_ins : z ∈ Matrix.colSubspace (subDict D (insert i S)) :=
      colSubspace_subDict_mono (Finset.subset_insert i S) hz
    have h1 : ⟪y - dictProj D S y, z⟫_ℝ = 0 := by
      rw [dictProj_def]
      exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero y z hz
    have h2 : ⟪y - dictProj D (insert i S) y, z⟫_ℝ = 0 := by
      rw [dictProj_def]
      exact (Matrix.colSubspace (subDict D (insert i S))).starProjection_inner_eq_zero y z hz_ins
    have hv_sub : v = (y - dictProj D S y) - (y - dictProj D (insert i S) y) := by
      dsimp only [v]
      rw [sub_apply]
      abel
    rw [hv_sub, inner_sub_left, h1, h2, sub_self]
  have hz_zero : z = 0 := by
    have hzz : ⟪z, z⟫_ℝ = 0 := by
      have hz_eq : z = v - c • u := by rw [hv_decomp]; abel
      calc ⟪z, z⟫_ℝ = ⟪v - c • u, z⟫_ℝ := by rw [← hz_eq]
        _ = ⟪v, z⟫_ℝ - c * ⟪u, z⟫_ℝ := by rw [inner_sub_left, inner_smul_left]; simp
        _ = 0 := by rw [hv_orth, hu_orth, mul_zero, sub_self]
    exact inner_self_eq_zero.mp hzz
  have hv_eq : v = c • u := by rw [hv_decomp, hz_zero, add_zero]
  have hu_mem : u ∈ Matrix.colSubspace (subDict D (insert i S)) := by
    have hi_mem : colVec D i ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      rw [colSubspace_subDict_eq_span]
      exact Submodule.subset_span ⟨i, Finset.mem_insert_self i S, rfl⟩
    have hP_mem : dictProj D S (colVec D i) ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      refine colSubspace_subDict_mono (Finset.subset_insert i S) ?_
      rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
    exact (Matrix.colSubspace (subDict D (insert i S))).sub_mem hi_mem hP_mem
  have horth_full : ⟪u, y - dictProj D (insert i S) y⟫_ℝ = 0 := by
    rw [real_inner_comm, dictProj_def]
    exact (Matrix.colSubspace (subDict D (insert i S))).starProjection_inner_eq_zero y u hu_mem
  have horth_sub : ⟪u, dictProj D S y⟫_ℝ = 0 := by
    dsimp only [u]
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero (colVec D i) _
      (Submodule.starProjection_apply_mem _ _)
  have huy : ⟪u, y⟫_ℝ = c * ‖u‖ ^ 2 := by
    have hinner_v : ⟪u, v⟫_ℝ = ⟪u, y⟫_ℝ := by
      dsimp only [v]
      rw [sub_apply, inner_sub_right, horth_sub, sub_zero]
      have hy : y = (y - dictProj D (insert i S) y) + dictProj D (insert i S) y :=
        (sub_add_cancel y _).symm
      conv_rhs => rw [hy]
      rw [inner_add_right, horth_full, zero_add]
    rw [← hinner_v, hv_eq, inner_smul_right, real_inner_self_eq_norm_sq]
  have hc : c = ⟪u, y⟫_ℝ / ‖u‖ ^ 2 := (eq_div_iff (sq_pos_of_pos hpos).ne').mpr huy.symm
  rw [omp_inner_residual_eq]
  change |⟪u, y⟫_ℝ| = ‖v‖ * ‖u‖
  rw [hv_eq, hc, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖u‖)]
  field_simp [hpos.ne']

/-- OMP residual-correlation identity via `itemScore` (`app2-OMP`, `\eqref{app:C-2}` second line):
when `y ≠ 0`, `i ∉ S`, and `FullColumnRank (subDict D (insert i S))`,
`|⟪colVec D i, y - dictProj D S y⟫_ℝ|` equals
`itemScore (subDict D (insert i S)) ⟨i, _⟩ y * ‖y‖ * ‖colVec D i - dictProj D S (colVec D i)‖`. -/
theorem omp_inner_residual_eq_score {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    |⟪colVec D i, y - dictProj D S y⟫_ℝ| =
      itemScore (subDict D (insert i S)) ⟨i, Finset.mem_insert_self i S⟩ y * ‖y‖ *
        ‖colVec D i - dictProj D S (colVec D i)‖ := by
  rw [omp_inner_residual_eq_norm_projDiff hi hFull y, itemScore_subDict_insert_mul_norm hi hy]

/-- Signed block-pseudoinverse coefficient formula (`app2-OMP`, `\eqref{app:C-3}` signed and
footnote 3 at line 1228): for `i ∉ S` and `FullColumnRank (subDict D (insert i S))`,
`constrainedPinvCoeffs D (insert i S) y i` equals
`⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ / ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2`. -/
theorem constrainedPinvCoeffs_insert_eq {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    constrainedPinvCoeffs D (insert i S) y i =
      ⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ /
        ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2 := by
  have herase : (insert i S) \ {i} = S := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hi]
  have hdiff := dictProj_sub_erase_eq (D := D) (S := insert i S) (Finset.mem_insert_self i S) y
  rw [herase] at hdiff
  let u : EuclideanSpace ℝ m := colVec D i - dictProj D S (colVec D i)
  have hu_mem : u ∈ Matrix.colSubspace (subDict D (insert i S)) := by
    have hi_mem : colVec D i ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      rw [colSubspace_subDict_eq_span]
      exact Submodule.subset_span ⟨i, Finset.mem_insert_self i S, rfl⟩
    have hP_mem : dictProj D S (colVec D i) ∈ Matrix.colSubspace (subDict D (insert i S)) := by
      refine colSubspace_subDict_mono (Finset.subset_insert i S) ?_
      rw [dictProj_def]
      exact Submodule.starProjection_apply_mem _ _
    exact (Matrix.colSubspace (subDict D (insert i S))).sub_mem hi_mem hP_mem
  have horth_full : ⟪u, y - dictProj D (insert i S) y⟫_ℝ = 0 := by
    rw [real_inner_comm, dictProj_def]
    exact (Matrix.colSubspace (subDict D (insert i S))).starProjection_inner_eq_zero y u hu_mem
  have horth_sub : ⟪u, dictProj D S y⟫_ℝ = 0 := by
    dsimp only [u]
    rw [dictProj_def]
    exact (Matrix.colSubspace (subDict D S)).starProjection_inner_eq_zero (colVec D i) _
      (Submodule.starProjection_apply_mem _ _)
  have hinner_lhs : ⟪u, (dictProj D (insert i S) - dictProj D S) y⟫_ℝ = ⟪u, y⟫_ℝ := by
    rw [sub_apply, inner_sub_right, horth_sub, sub_zero]
    have hy : y = (y - dictProj D (insert i S) y) + dictProj D (insert i S) y :=
      (sub_add_cancel y _).symm
    conv_rhs => rw [hy]
    rw [inner_add_right, horth_full, zero_add]
  have hinner_rhs :
      ⟪u, constrainedPinvCoeffs D (insert i S) y i • u⟫_ℝ =
        constrainedPinvCoeffs D (insert i S) y i * ‖u‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hpos : 0 < ‖u‖ := by
    have h := norm_sub_dictProj_erase_pos hFull (Finset.mem_insert_self i S)
    simpa [u, herase] using h
  have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hpos
  have heq := congrArg (fun v : EuclideanSpace ℝ m ↦ ⟪u, v⟫_ℝ) hdiff
  change ⟪u, (dictProj D (insert i S) - dictProj D S) y⟫_ℝ =
    ⟪u, constrainedPinvCoeffs D (insert i S) y i • u⟫_ℝ at heq
  rw [hinner_lhs, hinner_rhs] at heq
  exact (eq_div_iff hsq_pos.ne').mpr heq.symm

/-- OMP projection-ratio formula (`app2-OMP`, `\eqref{app:C-4}` left equality): for `i ∉ S` and
`FullColumnRank (subDict D (insert i S))`,
`‖(dictProj D (insert i S) - dictProj D S) y‖ / ‖colVec D i - dictProj D S (colVec D i)‖`
equals `|constrainedPinvCoeffs D (insert i S) y i|`. -/
theorem omp_abs_coeff_eq_score_div {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    ‖(dictProj D (insert i S) - dictProj D S) y‖ /
        ‖colVec D i - dictProj D S (colVec D i)‖ =
      |constrainedPinvCoeffs D (insert i S) y i| := by
  have herase : (insert i S) \ {i} = S := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_insert hi]
  have h := abs_constrainedPinvCoeffs_eq hFull (Finset.mem_insert_self i S) y
  rw [herase] at h
  exact h.symm

/-- OMP absolute-coefficient formula (`app2-OMP`, `\eqref{app:C-4}` right equality):
`|constrainedPinvCoeffs D (insert i S) y i|` equals
`|⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ| / ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2`.
-/
theorem omp_abs_coeff_eq_abs_inner_div {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) (y : EuclideanSpace ℝ m) :
    |constrainedPinvCoeffs D (insert i S) y i| =
      |⟪colVec D i - dictProj D S (colVec D i), y⟫_ℝ| /
        ‖colVec D i - dictProj D S (colVec D i)‖ ^ 2 := by
  rw [constrainedPinvCoeffs_insert_eq hi hFull y, abs_div,
    abs_of_nonneg (sq_nonneg ‖colVec D i - dictProj D S (colVec D i)‖)]

/-- OMP score-to-coefficient formula (`app2-OMP`, `\eqref{app:C-4}` with `itemScore` when
`y ≠ 0`):
`itemScore (subDict D (insert i S)) ⟨i, _⟩ y * ‖y‖ / ‖colVec D i - dictProj D S (colVec D i)‖`
equals `|constrainedPinvCoeffs D (insert i S) y i|`. -/
theorem omp_abs_coeff_eq_itemScore_mul {D : Matrix m n ℝ} {S : Finset n} {i : n} (hi : i ∉ S)
    (hFull : FullColumnRank (subDict D (insert i S))) {y : EuclideanSpace ℝ m} (hy : y ≠ 0) :
    itemScore (subDict D (insert i S)) ⟨i, Finset.mem_insert_self i S⟩ y * ‖y‖ /
        ‖colVec D i - dictProj D S (colVec D i)‖ =
      |constrainedPinvCoeffs D (insert i S) y i| := by
  rw [itemScore_subDict_insert_mul_norm hi hy, omp_abs_coeff_eq_score_div hi hFull y]

end OmpDecidable

section OmpFintype

variable [Fintype n] [DecidableEq n]

/-- Residual projection characterization for an OMP run (`app2-OMP`, lines 1409–1415): for every
`r < k`, `R (r + 1) = y - dictProj D (S (r + 1)) y`. -/
theorem IsOmpRun.residual_eq {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {γ : ℕ → n} {S : ℕ → Finset n} {x : ℕ → (n → ℝ)} {R : ℕ → EuclideanSpace ℝ m}
    (hrun : IsOmpRun D y k γ S x R) {r : ℕ} (hr : r < k) :
    R (r + 1) = y - dictProj D (S (r + 1)) y := by
  rw [hrun.step_res r hr]
  have hsol := (isConstrainedLsSol_iff_dictProj D y (S (r + 1)) (x (r + 1))).mp
    (hrun.step_ls r hr)
  rw [hsol.2]

/-- Residual projection characterization for an OMP run for every `r ≤ k`. -/
theorem IsOmpRun.residual_eq_of_le {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {γ : ℕ → n} {S : ℕ → Finset n} {x : ℕ → (n → ℝ)} {R : ℕ → EuclideanSpace ℝ m}
    (hrun : IsOmpRun D y k γ S x R) : ∀ {r : ℕ}, r ≤ k → R r = y - dictProj D (S r) y
  | 0, _ => by
    rw [hrun.init_res, hrun.init_set, dictProj_empty, zero_apply, sub_zero]
  | r + 1, hr => hrun.residual_eq (Nat.lt_of_succ_le hr)

/-- OMP correlation-score identity along any valid `IsOmpRun` (`app2-OMP`, `\eqref{app:C-1}`–
`\eqref{app:C-2}`): at every step `r < k`, for every candidate `i ∉ S r`,
`|⟪colVec D i, R r⟫_ℝ|` equals
`itemScore (subDict D (insert i (S r))) ⟨i, _⟩ y * ‖y‖ *`
`‖colVec D i - dictProj D (S r) (colVec D i)‖`
whenever `FullColumnRank (subDict D (insert i (S r)))` and `y ≠ 0`. -/
theorem IsOmpRun.inner_residual_eq_score {D : Matrix m n ℝ} {y : EuclideanSpace ℝ m} {k : ℕ}
    {γ : ℕ → n} {S : ℕ → Finset n} {x : ℕ → (n → ℝ)} {R : ℕ → EuclideanSpace ℝ m}
    (hrun : IsOmpRun D y k γ S x R) {r : ℕ} (hr : r < k) {i : n} (hi : i ∉ S r)
    (hFull : FullColumnRank (subDict D (insert i (S r)))) (hy : y ≠ 0) :
    |⟪colVec D i, R r⟫_ℝ| =
      itemScore (subDict D (insert i (S r))) ⟨i, Finset.mem_insert_self i (S r)⟩ y * ‖y‖ *
        ‖colVec D i - dictProj D (S r) (colVec D i)‖ := by
  rw [hrun.residual_eq_of_le hr.le]
  exact omp_inner_residual_eq_score hi hFull hy

end OmpFintype

end OmpIdentities

end Papers.arxiv_2512_14404
