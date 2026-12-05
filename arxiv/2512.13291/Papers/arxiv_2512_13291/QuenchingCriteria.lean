module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Comparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# A Priori Bounds, Monotonicity in Time, and Finite-Time Quenching Criteria

Formalization of Corollaries 2.2–2.3 and Lemma 2.4 of `arXiv:2512.13291`:
* `Papers.arxiv_2512_13291.solution_le_const_bound`: uniform upper bound
  $u(x, t) \le \max\{1, \|u_0\|_\infty\}$ and $v(x, t) \le \max\{1, \|v_0\|_\infty\}$
  (Corollary 2.2 / `lema.MNsuper`).
* `Papers.arxiv_2512_13291.timeDeriv_nonpos_of_init_nonpos`: if initial data satisfy the
  supersolution inequalities at $t = 0$, then $u_t(x, t) \le 0$ and $v_t(x, t) \le 0$ for all
  $(x, t) \in \overline{\Omega} \times [0, T)$ (Corollary 2.3 / `lemamenorque0`).
* `Papers.arxiv_2512_13291.finite_time_quenching_of_small_point`: finite-time quenching and
  differential/integral bounds when $(u_0(x_0), v_0(x_0))$ lies below the explicit threshold at
  some $x_0 \in \overline{\Omega}$ (Lemma 2.4 / `condicionquenching`).

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 2, Corollary 2.2 (`lema.MNsuper`), Corollary 2.3 (`lemamenorque0`), and Lemma 2.4
  (`condicionquenching`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Corollary 2.2: Uniform Upper Bound -/

/-- Uniform upper bound on classical solutions (Corollary 2.2, `lema.MNsuper`):
for $M = \max\{1, \|u_0\|_\infty\}$ and $N = \max\{1, \|v_0\|_\infty\}$, every classical solution
$(u, v)$ on $[0, T)$ satisfies $u(x, t) \le M$ and $v(x, t) \le N$ on
$\overline{\Omega} \times [0, T)$. -/
theorem solution_le_const_bound {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      u t x ≤ max 1 ‖u₀‖ ∧ v t x ≤ max 1 ‖v₀‖ := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hinit : ∀ x : closure Ω, u₀ x ≤ max 1 ‖u₀‖ ∧ v₀ x ≤ max 1 ‖v₀‖ := fun x ↦
    ⟨(le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm u₀ x).trans (le_max_right 1 _)),
     (le_abs_self _).trans ((ContinuousMap.norm_coe_le_norm v₀ x).trans (le_max_right 1 _))⟩
  have hbar := isSupersolution_const hΩ.isBounded hΩ.measurableSet hJ hp
    (le_max_left 1 ‖u₀‖) (le_max_left 1 ‖v₀‖) hinit
  have hsub := hsol.isSubsolution_of_zero
  have hcomp := comparison_principle hΩ hJ hp hbar hsub (fun _ ↦ ⟨le_refl _, le_refl _⟩)
  intro _ t ht x
  have ht' : t ∈ shiftedTimeInterval 0 (min ⊤ T) := by
    rwa [min_top_left, ← timeInterval_eq_shiftedTimeInterval]
  exact hcomp t ht' x

/-! ### Corollary 2.3: Non-Positivity of Time Derivatives -/

section Helpers

/-- Joint continuity on `X × I` of `(x, t) ↦ f t x` when `f : ℝ → C(X, ℝ)` is continuous on `I`
and `X` is a compact topological space. -/
private lemma continuousOn_eval_cm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℝ → C(X, ℝ)} {I : Set ℝ} (hf : ContinuousOn f I) :
    ContinuousOn (fun p : X × ℝ ↦ f p.2 p.1) (Set.univ ×ˢ I) := by
  rw [continuousOn_iff]
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩ s hs_open hfs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs_open (f t₀ x₀) hfs
  let U : Set X := f t₀ ⁻¹' Metric.ball (f t₀ x₀) (ε / 2)
  have hU_open : IsOpen U := (f t₀).continuous.isOpen_preimage _ Metric.isOpen_ball
  have hx₀_U : x₀ ∈ U := Metric.mem_ball_self (half_pos hε)
  obtain ⟨V, hV_open, ht₀_V, hft⟩ := continuousOn_iff.mp hf t₀ ht₀
    (Metric.ball (f t₀) (ε / 2)) Metric.isOpen_ball (Metric.mem_ball_self (half_pos hε))
  refine ⟨U ×ˢ V, hU_open.prod hV_open, ⟨hx₀_U, ht₀_V⟩, ?_⟩
  rintro ⟨x, t⟩ ⟨⟨hx_U, ht_V⟩, ⟨-, ht_I⟩⟩
  apply hball
  rw [Metric.mem_ball]
  have h1 : dist (f t x) (f t₀ x) < ε / 2 :=
    (ContinuousMap.dist_apply_le_dist x).trans_lt
      (by simpa [Metric.mem_ball] using hft ⟨ht_V, ht_I⟩)
  have h2 : dist (f t₀ x) (f t₀ x₀) < ε / 2 := by simpa [U, Metric.mem_ball] using hx_U
  calc dist (f t x) (f t₀ x₀)
      ≤ dist (f t x) (f t₀ x) + dist (f t₀ x) (f t₀ x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

end Helpers

/-- Non-positivity of time derivatives when initial data are sub-stationary
(Corollary 2.3, `lemamenorque0`): if $(u, v)$ is a classical solution on $[0, T)$ and
$(u_0, v_0)$ satisfies the supersolution inequalities at $t = 0$, then $u_t(x, t) \le 0$ and
$v_t(x, t) \le 0$ for every $(x, t) \in \overline{\Omega} \times [0, T)$. -/
theorem timeDeriv_nonpos_of_init_nonpos {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v)
    (hinit_u : ∀ x : closure Ω,
      nonlocalDiff Ω J u₀ x - lam * (v₀ x) ^ (-p) * (u₀ x) ^ (-alpha) ≤ 0)
    (hinit_v : ∀ x : closure Ω,
      nonlocalDiff Ω J v₀ x - mu * (u₀ x) ^ (-q) * (v₀ x) ^ (-beta) ≤ 0) :
    ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      derivWithin (fun s ↦ u s x) (timeInterval T) t ≤ 0 ∧
      derivWithin (fun s ↦ v s x) (timeInterval T) t ≤ 0 := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hudiff : UniqueDiffOn ℝ (timeInterval T) := uniqueDiffOn_timeInterval hsol.pos_time
  have hcd_all : ContDiffOn ℝ ∞ (fun t ↦ (u t, v t)) (timeInterval T) :=
    ((isClassicalSolution_iff Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v).mp hsol).2.1
  have hcd_u : ContDiffOn ℝ ∞ u (timeInterval T) := contDiff_fst.comp_contDiffOn hcd_all
  have hcd_v : ContDiffOn ℝ ∞ v (timeInterval T) := contDiff_snd.comp_contDiffOn hcd_all
  let ϕ : ℝ → C(closure Ω, ℝ) := fun t ↦ fderivWithin ℝ u (timeInterval T) t 1
  let ψ : ℝ → C(closure Ω, ℝ) := fun t ↦ fderivWithin ℝ v (timeInterval T) t 1
  have hϕ_cont : ContinuousOn ϕ (timeInterval T) :=
    (hcd_u.fderivWithin hudiff (m := (⊤ : ℕ∞))
      (WithTop.coe_le_coe.mpr le_top)).continuousOn.clm_apply continuousOn_const
  have hψ_cont : ContinuousOn ψ (timeInterval T) :=
    (hcd_v.fderivWithin hudiff (m := (⊤ : ℕ∞))
      (WithTop.coe_le_coe.mpr le_top)).continuousOn.clm_apply continuousOn_const
  have hϕ_hasDeriv : ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      HasDerivWithinAt (fun s ↦ u s x) (ϕ t x) (timeInterval T) t := by
    intro t ht x
    have hf : HasFDerivWithinAt u (fderivWithin ℝ u (timeInterval T) t) (timeInterval T) t :=
      (hcd_u.differentiableOn (by simp) t ht).hasFDerivWithinAt
    exact ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasFDerivWithinAt t hf).hasDerivWithinAt
  have hψ_hasDeriv : ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      HasDerivWithinAt (fun s ↦ v s x) (ψ t x) (timeInterval T) t := by
    intro t ht x
    have hf : HasFDerivWithinAt v (fderivWithin ℝ v (timeInterval T) t) (timeInterval T) t :=
      (hcd_v.differentiableOn (by simp) t ht).hasFDerivWithinAt
    exact ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasFDerivWithinAt t hf).hasDerivWithinAt
  have hϕ_eq_deriv : ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      ϕ t x = derivWithin (fun s ↦ u s x) (timeInterval T) t := fun t ht x ↦
    ((hϕ_hasDeriv t ht x).derivWithin (hudiff t ht)).symm
  have hψ_eq_deriv : ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      ψ t x = derivWithin (fun s ↦ v s x) (timeInterval T) t := fun t ht x ↦
    ((hψ_hasDeriv t ht x).derivWithin (hudiff t ht)).symm
  have hϕ_rhs : ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      ϕ t x = nonlocalDiff Ω J (u t) x - lam * (v t x) ^ (-p) * (u t x) ^ (-alpha) :=
    fun t ht x ↦ (hϕ_eq_deriv t ht x).trans (hsol.derivWithin_u ht x)
  have hψ_rhs : ∀ t ∈ timeInterval T, ∀ x : closure Ω,
      ψ t x = nonlocalDiff Ω J (v t) x - mu * (u t x) ^ (-q) * (v t x) ^ (-beta) :=
    fun t ht x ↦ (hψ_eq_deriv t ht x).trans (hsol.derivWithin_v ht x)
  let a : closure Ω → ℝ → ℝ := fun x t ↦
    lam * alpha * (v t x) ^ (-p) * (u t x) ^ (-alpha - 1)
  let b : closure Ω → ℝ → ℝ := fun x t ↦
    lam * p * (v t x) ^ (-p - 1) * (u t x) ^ (-alpha)
  let c : closure Ω → ℝ → ℝ := fun x t ↦
    mu * q * (u t x) ^ (-q - 1) * (v t x) ^ (-beta)
  let d : closure Ω → ℝ → ℝ := fun x t ↦
    mu * beta * (u t x) ^ (-q) * (v t x) ^ (-beta - 1)
  have hu_ev : ContinuousOn (fun p : closure Ω × ℝ ↦ u p.2 p.1)
      (Set.univ ×ˢ timeInterval T) :=
    continuousOn_eval_cm hsol.continuousOn_u
  have hv_ev : ContinuousOn (fun p : closure Ω × ℝ ↦ v p.2 p.1)
      (Set.univ ×ˢ timeInterval T) :=
    continuousOn_eval_cm hsol.continuousOn_v
  have hu_pow_cont : ∀ r : ℝ, ∀ t₁ : ℝ, (t₁ : WithTop ℝ) < T → 0 < t₁ →
      ContinuousOn (fun p : closure Ω × ℝ ↦ (u p.2 p.1) ^ r) (Set.univ ×ˢ Set.Icc 0 t₁) := by
    intro r t₁ ht₁_T _
    have hsub : (Set.univ : Set (closure Ω)) ×ˢ Set.Icc 0 t₁ ⊆
        (Set.univ : Set (closure Ω)) ×ˢ timeInterval T := fun p hp ↦
      ⟨Set.mem_univ _, mem_timeInterval_iff.mpr
        ⟨hp.2.1, (WithTop.coe_le_coe.mpr hp.2.2).trans_lt ht₁_T⟩⟩
    exact (hu_ev.mono hsub).rpow_const fun p hp ↦
      Or.inl (hsol.u_pos (hsub hp).2 p.1).ne'
  have hv_pow_cont : ∀ r : ℝ, ∀ t₁ : ℝ, (t₁ : WithTop ℝ) < T → 0 < t₁ →
      ContinuousOn (fun p : closure Ω × ℝ ↦ (v p.2 p.1) ^ r) (Set.univ ×ˢ Set.Icc 0 t₁) := by
    intro r t₁ ht₁_T _
    have hsub : (Set.univ : Set (closure Ω)) ×ˢ Set.Icc 0 t₁ ⊆
        (Set.univ : Set (closure Ω)) ×ˢ timeInterval T := fun p hp ↦
      ⟨Set.mem_univ _, mem_timeInterval_iff.mpr
        ⟨hp.2.1, (WithTop.coe_le_coe.mpr hp.2.2).trans_lt ht₁_T⟩⟩
    exact (hv_ev.mono hsub).rpow_const fun p hp ↦
      Or.inl (hsol.v_pos (hsub hp).2 p.1).ne'
  have hcomp_lin := linear_cooperative_comparison hΩ hJ (T := T)
    (ϕ := ϕ) (ψ := ψ) (a := a) (b := b) (c := c) (d := d)
    (r₁ := fun _ _ ↦ 0) (r₂ := fun _ _ ↦ 0)
    hϕ_cont hψ_cont
    (fun t₁ ht₁ ht₁_pos ↦
      ((continuousOn_const.mul (hv_pow_cont (-p) t₁ ht₁ ht₁_pos)).mul
        (hu_pow_cont (-alpha - 1) t₁ ht₁ ht₁_pos)))
    (fun t₁ ht₁ ht₁_pos ↦
      ((continuousOn_const.mul (hv_pow_cont (-p - 1) t₁ ht₁ ht₁_pos)).mul
        (hu_pow_cont (-alpha) t₁ ht₁ ht₁_pos)))
    (fun t₁ ht₁ ht₁_pos ↦
      ((continuousOn_const.mul (hu_pow_cont (-q - 1) t₁ ht₁ ht₁_pos)).mul
        (hv_pow_cont (-beta) t₁ ht₁ ht₁_pos)))
    (fun t₁ ht₁ ht₁_pos ↦
      ((continuousOn_const.mul (hu_pow_cont (-q) t₁ ht₁ ht₁_pos)).mul
        (hv_pow_cont (-beta - 1) t₁ ht₁ ht₁_pos)))
    (fun t ht x ↦ by
      dsimp [b]
      have := hp.lam_pos.le
      have := hp.p_pos.le
      have := Real.rpow_nonneg (hsol.v_pos ht x).le (-p - 1)
      have := Real.rpow_nonneg (hsol.u_pos ht x).le (-alpha)
      positivity)
    (fun t ht x ↦ by
      dsimp [c]
      have := hp.mu_pos.le
      have := hp.q_pos.le
      have := Real.rpow_nonneg (hsol.u_pos ht x).le (-q - 1)
      have := Real.rpow_nonneg (hsol.v_pos ht x).le (-beta)
      positivity)
    (fun _ _ _ ↦ le_refl 0)
    (fun _ _ _ ↦ le_refl 0)
    (fun x ↦ by
      have ht0 := zero_mem_timeInterval hsol.pos_time
      rw [hϕ_rhs 0 ht0 x, hψ_rhs 0 ht0 x, hsol.u_init, hsol.v_init]
      exact ⟨hinit_u x, hinit_v x⟩)
    (fun t ht x ↦ by
      have hLu : HasFDerivWithinAt u (fderivWithin ℝ u (timeInterval T) t) (timeInterval T) t :=
        (hcd_u.differentiableOn (by simp) t ht).hasFDerivWithinAt
      have hLv : HasFDerivWithinAt v (fderivWithin ℝ v (timeInterval T) t) (timeInterval T) t :=
        (hcd_v.differentiableOn (by simp) t ht).hasFDerivWithinAt
      let K_x := (ContinuousMap.evalCLM ℝ x).comp (kernelOp Ω hΩ.isBounded J hJ.continuous)
      have hd_Ku : HasDerivWithinAt (fun s ↦ kernelOp Ω hΩ.isBounded J hJ.continuous (u s) x)
          (kernelOp Ω hΩ.isBounded J hJ.continuous (ϕ t) x) (timeInterval T) t :=
        (K_x.hasFDerivAt.comp_hasFDerivWithinAt t hLu).hasDerivWithinAt
      have hd_Kv : HasDerivWithinAt (fun s ↦ kernelOp Ω hΩ.isBounded J hJ.continuous (v s) x)
          (kernelOp Ω hΩ.isBounded J hJ.continuous (ψ t) x) (timeInterval T) t :=
        (K_x.hasFDerivAt.comp_hasFDerivWithinAt t hLv).hasDerivWithinAt
      have hd_diff_u : HasDerivWithinAt (fun s ↦ nonlocalDiff Ω J (u s) x)
          (kernelOp Ω hΩ.isBounded J hJ.continuous (ϕ t) x - ϕ t x) (timeInterval T) t := by
        have h1 := (hd_Ku.sub (hϕ_hasDeriv t ht x)).add
          (hasDerivWithinAt_const t (timeInterval T) (1 - ∫ y in Ω, J (x.1 - y)))
        rw [add_zero] at h1
        refine h1.congr (fun s _ ↦ ?_) ?_
        · rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
            ContinuousMap.sub_apply, kernelOp_apply_one]
          simp only [Pi.add_apply, Pi.sub_apply,
            ContinuousMap.sub_apply, ContinuousMap.one_apply]
          ring
        · rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
            ContinuousMap.sub_apply, kernelOp_apply_one]
          simp only [Pi.add_apply, Pi.sub_apply,
            ContinuousMap.sub_apply, ContinuousMap.one_apply]
          ring
      have hd_diff_v : HasDerivWithinAt (fun s ↦ nonlocalDiff Ω J (v s) x)
          (kernelOp Ω hΩ.isBounded J hJ.continuous (ψ t) x - ψ t x) (timeInterval T) t := by
        have h1 := (hd_Kv.sub (hψ_hasDeriv t ht x)).add
          (hasDerivWithinAt_const t (timeInterval T) (1 - ∫ y in Ω, J (x.1 - y)))
        rw [add_zero] at h1
        refine h1.congr (fun s _ ↦ ?_) ?_
        · rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
            ContinuousMap.sub_apply, kernelOp_apply_one]
          simp only [Pi.add_apply, Pi.sub_apply,
            ContinuousMap.sub_apply, ContinuousMap.one_apply]
          ring
        · rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
            ContinuousMap.sub_apply, kernelOp_apply_one]
          simp only [Pi.add_apply, Pi.sub_apply,
            ContinuousMap.sub_apply, ContinuousMap.one_apply]
          ring
      have hd_vp := (hψ_hasDeriv t ht x).rpow_const (Or.inl (hsol.v_pos ht x).ne') (p := -p)
      have hd_ua := (hϕ_hasDeriv t ht x).rpow_const (Or.inl (hsol.u_pos ht x).ne') (p := -alpha)
      have hd_uq := (hϕ_hasDeriv t ht x).rpow_const (Or.inl (hsol.u_pos ht x).ne') (p := -q)
      have hd_vb := (hψ_hasDeriv t ht x).rpow_const (Or.inl (hsol.v_pos ht x).ne') (p := -beta)
      refine ⟨?_, ?_⟩
      · refine ((hd_diff_u.sub ((hd_vp.mul hd_ua).const_mul lam)).congr_deriv ?_).congr
          (fun s hs ↦ ?_) ?_
        · dsimp [a, b]
          ring
        · rw [hϕ_rhs s hs x]
          simp only [Pi.sub_apply, Pi.mul_apply]
          ring
        · rw [hϕ_rhs t ht x]
          simp only [Pi.sub_apply, Pi.mul_apply]
          ring
      · refine ((hd_diff_v.sub ((hd_uq.mul hd_vb).const_mul mu)).congr_deriv ?_).congr
          (fun s hs ↦ ?_) ?_
        · dsimp [c, d]
          ring
        · rw [hψ_rhs s hs x]
          simp only [Pi.sub_apply, Pi.mul_apply]
          ring
        · rw [hψ_rhs t ht x]
          simp only [Pi.sub_apply, Pi.mul_apply]
          ring)
  intro t ht x
  rw [← hϕ_eq_deriv t ht x, ← hψ_eq_deriv t ht x]
  exact hcomp_lin t ht x

/-! ### Lemma 2.4: Finite-Time Quenching Criterion -/

/-- Finite-time quenching criterion (Lemma 2.4, `condicionquenching`):
if positive initial data $(u_0, v_0)$ satisfy
$u_0(x_0) \le (\mu / (N^{1+\beta} + \varepsilon))^{1/q}$ and
$v_0(x_0) \le (\lambda / (M^{1+\alpha} + \varepsilon))^{1/p}$ at some $x_0 \in \overline{\Omega}$
for some $\varepsilon > 0$ (where $M = \max\{1, \|u_0\|_\infty\}$ and
$N = \max\{1, \|v_0\|_\infty\}$), then for any classical solution $(u, v)$ on $[0, T)$:
1. $u(x_0, t)^\alpha u_t(x_0, t) < -\varepsilon$ and $v(x_0, t)^\beta v_t(x_0, t) < -\varepsilon$
   for all $t \in [0, T)$;
2. $u(x_0, t)^{1+\alpha} \le u_0(x_0)^{1+\alpha} - \varepsilon(1+\alpha)t$ and
   $v(x_0, t)^{1+\beta} \le v_0(x_0)^{1+\beta} - \varepsilon(1+\beta)t$ on $[0, T)$ (strict for
   $t > 0$);
3. $T \le \min\left\{\frac{u_0(x_0)^{1+\alpha}}{\varepsilon(1+\alpha)},
   \frac{v_0(x_0)^{1+\beta}}{\varepsilon(1+\beta)}\right\} < \infty$. -/
theorem finite_time_quenching_of_small_point {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} (hp : IsPosParams lam mu p q alpha beta)
    {u₀ v₀ : C(closure Ω, ℝ)} {ε : ℝ} (hε : 0 < ε) (x₀ : closure Ω) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    u₀ x₀ ≤ (mu / ((max 1 ‖v₀‖) ^ (1 + beta) + ε)) ^ (1 / q) →
    v₀ x₀ ≤ (lam / ((max 1 ‖u₀‖) ^ (1 + alpha) + ε)) ^ (1 / p) →
    ∀ {T : WithTop ℝ} {u v : ℝ → C(closure Ω, ℝ)},
    IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v →
    (∀ t ∈ timeInterval T,
      (u t x₀) ^ alpha * derivWithin (fun s ↦ u s x₀) (timeInterval T) t < -ε ∧
      (v t x₀) ^ beta * derivWithin (fun s ↦ v s x₀) (timeInterval T) t < -ε) ∧
    (∀ t ∈ timeInterval T,
      (u t x₀) ^ (1 + alpha) ≤ (u₀ x₀) ^ (1 + alpha) - ε * (1 + alpha) * t ∧
      (v t x₀) ^ (1 + beta) ≤ (v₀ x₀) ^ (1 + beta) - ε * (1 + beta) * t) ∧
    T ≤ ((min ((u₀ x₀) ^ (1 + alpha) / (ε * (1 + alpha)))
      ((v₀ x₀) ^ (1 + beta) / (ε * (1 + beta))) : ℝ) : WithTop ℝ) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  intro _ hu₀_small hv₀_small T u v hsol
  let M : ℝ := max 1 ‖u₀‖
  let K : ℝ := max 1 ‖v₀‖
  have hM_ge : 1 ≤ M := le_max_left 1 _
  have hK_ge : 1 ≤ K := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge
  have hu₀_x₀ : 0 < u₀ x₀ := hsol.u₀_pos x₀
  have hv₀_x₀ : 0 < v₀ x₀ := hsol.v₀_pos x₀
  have hMN := solution_le_const_bound hΩ hJ hp hsol
  dsimp only at hMN
  have hdiff_u_lt : ∀ t ∈ timeInterval T, nonlocalDiff Ω J (u t) x₀ < M := by
    intro t ht
    rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
      ContinuousMap.sub_apply]
    have h1 : kernelOp Ω hΩ.isBounded J hJ.continuous (u t) x₀ ≤
        kernelOp Ω hΩ.isBounded J hJ.continuous (M • (1 : C(closure Ω, ℝ))) x₀ :=
      kernelOp_mono hΩ.isBounded hJ.continuous hJ.nonneg
        (fun y ↦ by simpa [M] using (hMN t ht y).1) x₀
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at h1
    have h2 : kernelOp Ω hΩ.isBounded J hJ.continuous 1 x₀ ≤ 1 :=
      kernelOp_le_one hΩ.isBounded hJ (fun _ ↦ le_refl 1) x₀
    have h3 : (u t - 1) x₀ = u t x₀ - 1 := rfl
    have h4 : 0 < u t x₀ := hsol.u_pos ht x₀
    rw [h3]
    nlinarith
  have hdiff_v_lt : ∀ t ∈ timeInterval T, nonlocalDiff Ω J (v t) x₀ < K := by
    intro t ht
    rw [nonlocalDiff_eq_kernelOp_sub hΩ.isBounded hΩ.measurableSet hJ, map_sub,
      ContinuousMap.sub_apply]
    have h1 : kernelOp Ω hΩ.isBounded J hJ.continuous (v t) x₀ ≤
        kernelOp Ω hΩ.isBounded J hJ.continuous (K • (1 : C(closure Ω, ℝ))) x₀ :=
      kernelOp_mono hΩ.isBounded hJ.continuous hJ.nonneg
        (fun y ↦ by simpa [K] using (hMN t ht y).2) x₀
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul] at h1
    have h2 : kernelOp Ω hΩ.isBounded J hJ.continuous 1 x₀ ≤ 1 :=
      kernelOp_le_one hΩ.isBounded hJ (fun _ ↦ le_refl 1) x₀
    have h3 : (v t - 1) x₀ = v t x₀ - 1 := rfl
    have h4 : 0 < v t x₀ := hsol.v_pos ht x₀
    rw [h3]
    nlinarith
  have hv₀_pow_bound : M ^ (1 + alpha) + ε ≤ lam * (v₀ x₀) ^ (-p) := by
    have hbase : 0 < lam / (M ^ (1 + alpha) + ε) :=
      div_pos hp.lam_pos (add_pos (Real.rpow_pos_of_pos hM_pos _) hε)
    have h1 : (v₀ x₀) ^ p ≤ ((lam / (M ^ (1 + alpha) + ε)) ^ (1 / p)) ^ p :=
      Real.rpow_le_rpow hv₀_x₀.le hv₀_small hp.p_pos.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hp.p_pos.ne', Real.rpow_one] at h1
    have h2 : 0 < (v₀ x₀) ^ p := Real.rpow_pos_of_pos hv₀_x₀ p
    have h3 : (M ^ (1 + alpha) + ε) / lam ≤ ((v₀ x₀) ^ p)⁻¹ := by
      have hdiv := inv_anti₀ h2 h1
      rwa [inv_div] at hdiv
    rw [Real.rpow_neg hv₀_x₀.le]
    exact (div_le_iff₀' hp.lam_pos).mp h3
  have hu₀_pow_bound : K ^ (1 + beta) + ε ≤ mu * (u₀ x₀) ^ (-q) := by
    have hbase : 0 < mu / (K ^ (1 + beta) + ε) :=
      div_pos hp.mu_pos (add_pos (Real.rpow_pos_of_pos hK_pos _) hε)
    have h1 : (u₀ x₀) ^ q ≤ ((mu / (K ^ (1 + beta) + ε)) ^ (1 / q)) ^ q :=
      Real.rpow_le_rpow hu₀_x₀.le hu₀_small hp.q_pos.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hp.q_pos.ne', Real.rpow_one] at h1
    have h2 : 0 < (u₀ x₀) ^ q := Real.rpow_pos_of_pos hu₀_x₀ q
    have h3 : (K ^ (1 + beta) + ε) / mu ≤ ((u₀ x₀) ^ q)⁻¹ := by
      have hdiv := inv_anti₀ h2 h1
      rwa [inv_div] at hdiv
    rw [Real.rpow_neg hu₀_x₀.le]
    exact (div_le_iff₀' hp.mu_pos).mp h3
  have hstep_u : ∀ t ∈ timeInterval T, v t x₀ ≤ v₀ x₀ →
      (u t x₀) ^ alpha * derivWithin (fun s ↦ u s x₀) (timeInterval T) t < -ε := by
    intro t ht hv_le
    rw [hsol.derivWithin_u ht x₀]
    have hu_pos := hsol.u_pos ht x₀
    have hv_pos := hsol.v_pos ht x₀
    have ha_pos : 0 < (u t x₀) ^ alpha := Real.rpow_pos_of_pos hu_pos alpha
    have hcancel : (u t x₀) ^ alpha * (lam * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha)) =
        lam * (v t x₀) ^ (-p) := by
      calc (u t x₀) ^ alpha * (lam * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha))
          = lam * (v t x₀) ^ (-p) * ((u t x₀) ^ alpha * (u t x₀) ^ (-alpha)) := by ring
        _ = lam * (v t x₀) ^ (-p) * (u t x₀) ^ (alpha + -alpha) := by
            rw [← Real.rpow_add hu_pos]
        _ = lam * (v t x₀) ^ (-p) := by simp
    have hmul : (u t x₀) ^ alpha *
        (nonlocalDiff Ω J (u t) x₀ - lam * (v t x₀) ^ (-p) * (u t x₀) ^ (-alpha)) =
        (u t x₀) ^ alpha * nonlocalDiff Ω J (u t) x₀ - lam * (v t x₀) ^ (-p) := by
      rw [mul_sub, hcancel]
    rw [hmul]
    have h1 : (u t x₀) ^ alpha * nonlocalDiff Ω J (u t) x₀ < (u t x₀) ^ alpha * M :=
      mul_lt_mul_of_pos_left (hdiff_u_lt t ht) ha_pos
    have h2 : (u t x₀) ^ alpha * M ≤ M ^ (1 + alpha) := by
      calc (u t x₀) ^ alpha * M
          ≤ M ^ alpha * M :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hu_pos.le (hMN t ht x₀).1 hp.alpha_pos.le) hM_pos.le
        _ = M ^ (1 + alpha) := by
            rw [add_comm, Real.rpow_add_one hM_pos.ne']
    have h3 : lam * (v₀ x₀) ^ (-p) ≤ lam * (v t x₀) ^ (-p) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hv_pos hv_le (neg_nonpos.mpr hp.p_pos.le)) hp.lam_pos.le
    linarith
  have hstep_v : ∀ t ∈ timeInterval T, u t x₀ ≤ u₀ x₀ →
      (v t x₀) ^ beta * derivWithin (fun s ↦ v s x₀) (timeInterval T) t < -ε := by
    intro t ht hu_le
    rw [hsol.derivWithin_v ht x₀]
    have hu_pos := hsol.u_pos ht x₀
    have hv_pos := hsol.v_pos ht x₀
    have hb_pos : 0 < (v t x₀) ^ beta := Real.rpow_pos_of_pos hv_pos beta
    have hcancel : (v t x₀) ^ beta * (mu * (u t x₀) ^ (-q) * (v t x₀) ^ (-beta)) =
        mu * (u t x₀) ^ (-q) := by
      calc (v t x₀) ^ beta * (mu * (u t x₀) ^ (-q) * (v t x₀) ^ (-beta))
          = mu * (u t x₀) ^ (-q) * ((v t x₀) ^ beta * (v t x₀) ^ (-beta)) := by ring
        _ = mu * (u t x₀) ^ (-q) * (v t x₀) ^ (beta + -beta) := by
            rw [← Real.rpow_add hv_pos]
        _ = mu * (u t x₀) ^ (-q) := by simp
    have hmul : (v t x₀) ^ beta *
        (nonlocalDiff Ω J (v t) x₀ - mu * (u t x₀) ^ (-q) * (v t x₀) ^ (-beta)) =
        (v t x₀) ^ beta * nonlocalDiff Ω J (v t) x₀ - mu * (u t x₀) ^ (-q) := by
      rw [mul_sub, hcancel]
    rw [hmul]
    have h1 : (v t x₀) ^ beta * nonlocalDiff Ω J (v t) x₀ < (v t x₀) ^ beta * K :=
      mul_lt_mul_of_pos_left (hdiff_v_lt t ht) hb_pos
    have h2 : (v t x₀) ^ beta * K ≤ K ^ (1 + beta) := by
      calc (v t x₀) ^ beta * K
          ≤ K ^ beta * K :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hv_pos.le (hMN t ht x₀).2 hp.beta_pos.le) hK_pos.le
        _ = K ^ (1 + beta) := by
            rw [add_comm, Real.rpow_add_one hK_pos.ne']
    have h3 : mu * (u₀ x₀) ^ (-q) ≤ mu * (u t x₀) ^ (-q) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hu_pos hu_le (neg_nonpos.mpr hp.q_pos.le)) hp.mu_pos.le
    linarith
  have hle_init : ∀ t ∈ timeInterval T, u t x₀ ≤ u₀ x₀ ∧ v t x₀ ≤ v₀ x₀ := by
    intro t ht
    obtain ⟨ht_ge, ht_lt⟩ := mem_timeInterval_iff.mp ht
    by_cases ht0 : t = 0
    · rw [ht0, hsol.u_init, hsol.v_init]
      exact ⟨le_refl _, le_refl _⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_ge (Ne.symm ht0)
      have hIcc : Set.Icc 0 t ⊆ timeInterval T := fun s hs ↦
        mem_timeInterval_iff.mpr ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt ht_lt⟩
      have hcont_u : ContinuousOn (fun s ↦ u s x₀) (Set.Icc 0 t) :=
        ((ContinuousMap.evalCLM ℝ x₀).continuous.comp_continuousOn hsol.continuousOn_u).mono hIcc
      have hcont_v : ContinuousOn (fun s ↦ v s x₀) (Set.Icc 0 t) :=
        ((ContinuousMap.evalCLM ℝ x₀).continuous.comp_continuousOn hsol.continuousOn_v).mono hIcc
      have hdu0 : derivWithin (fun s ↦ u s x₀) (timeInterval T) 0 < 0 := by
        have h := hstep_u 0 (zero_mem_timeInterval hsol.pos_time) (by simp [hsol.v_init])
        rw [hsol.u_init] at h
        have ha_pos : 0 < (u₀ x₀) ^ alpha := Real.rpow_pos_of_pos hu₀_x₀ alpha
        nlinarith
      have hdv0 : derivWithin (fun s ↦ v s x₀) (timeInterval T) 0 < 0 := by
        have h := hstep_v 0 (zero_mem_timeInterval hsol.pos_time) (by simp [hsol.u_init])
        rw [hsol.v_init] at h
        have hb_pos : 0 < (v₀ x₀) ^ beta := Real.rpow_pos_of_pos hv₀_x₀ beta
        nlinarith
      have hsl_u := hasDerivWithinAt_iff_tendsto_slope.mp
        ((hsol.hasDerivWithinAt_u (zero_mem_timeInterval hsol.pos_time) x₀).mono hIcc)
      have hsl_v := hasDerivWithinAt_iff_tendsto_slope.mp
        ((hsol.hasDerivWithinAt_v (zero_mem_timeInterval hsol.pos_time) x₀).mono hIcc)
      rw [hsol.derivWithin_u (zero_mem_timeInterval hsol.pos_time) x₀] at hdu0
      rw [hsol.derivWithin_v (zero_mem_timeInterval hsol.pos_time) x₀] at hdv0
      have hev_u : ∀ᶠ s in nhdsWithin 0 (Set.Icc 0 t \ {0}),
          slope (fun r ↦ u r x₀) 0 s < 0 :=
        hsl_u.eventually (gt_mem_nhds hdu0)
      have hev_v : ∀ᶠ s in nhdsWithin 0 (Set.Icc 0 t \ {0}),
          slope (fun r ↦ v r x₀) 0 s < 0 :=
        hsl_v.eventually (gt_mem_nhds hdv0)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp (hev_u.and hev_v)
      let τ₀ := min (t / 2) (δ / 2)
      have hτ₀_pos : 0 < τ₀ := lt_min (half_pos ht_pos) (half_pos hδ_pos)
      have hτ₀_lt_t : τ₀ < t := (min_le_left _ _).trans_lt (half_lt_self ht_pos)
      have hbefore_τ₀ : ∀ s ∈ Set.Ioc 0 τ₀, u s x₀ < u₀ x₀ ∧ v s x₀ < v₀ x₀ := by
        intro s hs
        have hs_mem : s ∈ Metric.ball 0 δ ∩ (Set.Icc 0 t \ {0}) := by
          refine ⟨?_, ⟨⟨hs.1.le, hs.2.trans hτ₀_lt_t.le⟩, hs.1.ne'⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
        obtain ⟨hsu, hsv⟩ := hδ_sub hs_mem
        rw [slope_def_field, sub_zero, hsol.u_init, div_lt_iff₀ hs.1, zero_mul, sub_lt_zero] at hsu
        rw [slope_def_field, sub_zero, hsol.v_init, div_lt_iff₀ hs.1, zero_mul, sub_lt_zero] at hsv
        exact ⟨hsu, hsv⟩
      by_contra hbad_not
      push Not at hbad_not
      let Z : Set ℝ := {s ∈ Set.Icc τ₀ t | u₀ x₀ ≤ u s x₀ ∨ v₀ x₀ ≤ v s x₀}
      have hZ_eq : Z = (Set.Icc τ₀ t ∩ (fun s ↦ u s x₀) ⁻¹' Set.Ici (u₀ x₀)) ∪
          (Set.Icc τ₀ t ∩ (fun s ↦ v s x₀) ⁻¹' Set.Ici (v₀ x₀)) := by
        ext s
        simp only [Z, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_Ici]
        tauto
      have hZ_comp : IsCompact Z := by
        rw [hZ_eq]
        exact (isCompact_Icc.of_isClosed_subset
          ((hcont_u.mono (Set.Icc_subset_Icc_left hτ₀_pos.le)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_Ici) Set.inter_subset_left).union
          (isCompact_Icc.of_isClosed_subset
            ((hcont_v.mono (Set.Icc_subset_Icc_left hτ₀_pos.le)).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_Ici) Set.inter_subset_left)
      have hZ_ne : Z.Nonempty := by
        refine ⟨t, ⟨hτ₀_lt_t.le, le_refl t⟩, ?_⟩
        by_cases h1 : u₀ x₀ ≤ u t x₀
        · exact Or.inl h1
        · have hlt : u t x₀ < u₀ x₀ := lt_of_not_ge h1
          exact Or.inr (hbad_not hlt.le).le
      let t_star := sInf Z
      have ht_star_mem : t_star ∈ Z := hZ_comp.sInf_mem hZ_ne
      have hτ₀_lt_tstar : τ₀ < t_star := by
        refine lt_of_le_of_ne ht_star_mem.1.1 fun h_eq ↦ ?_
        have hlt := hbefore_τ₀ τ₀ ⟨hτ₀_pos, le_refl τ₀⟩
        rcases ht_star_mem.2 with h1 | h1 <;> linarith [h_eq ▸ h1]
      have hbefore_star : ∀ s ∈ Set.Ioo τ₀ t_star, u s x₀ < u₀ x₀ ∧ v s x₀ < v₀ x₀ := by
        intro s hs
        by_contra hnot
        push Not at hnot
        have hs_Z : s ∈ Z := ⟨⟨hs.1.le, hs.2.le.trans ht_star_mem.1.2⟩,
          if h1 : u₀ x₀ ≤ u s x₀ then Or.inl h1 else Or.inr (hnot (lt_of_not_ge h1))⟩
        exact not_lt_of_ge (csInf_le hZ_comp.bddBelow hs_Z) hs.2
      have hle_star : u t_star x₀ ≤ u₀ x₀ ∧ v t_star x₀ ≤ v₀ x₀ := by
        have hsub_star : Set.Ioo τ₀ t_star ⊆ Set.Icc 0 t := fun s hs ↦
          ⟨hτ₀_pos.le.trans hs.1.le, hs.2.le.trans ht_star_mem.1.2⟩
        have ht_star_icc : t_star ∈ Set.Icc 0 t :=
          ⟨hτ₀_pos.le.trans ht_star_mem.1.1, ht_star_mem.1.2⟩
        have hlim_u : Tendsto (fun s ↦ u s x₀) (nhdsWithin t_star (Set.Ioo τ₀ t_star))
            (nhds (u t_star x₀)) :=
          (hcont_u.continuousWithinAt ht_star_icc).tendsto.mono_left
            (nhdsWithin_mono t_star hsub_star)
        have hlim_v : Tendsto (fun s ↦ v s x₀) (nhdsWithin t_star (Set.Ioo τ₀ t_star))
            (nhds (v t_star x₀)) :=
          (hcont_v.continuousWithinAt ht_star_icc).tendsto.mono_left
            (nhdsWithin_mono t_star hsub_star)
        have : NeBot (nhdsWithin t_star (Set.Ioo τ₀ t_star)) := by
          rw [neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
          rintro ⟨r, hr, hbot⟩
          let s := max ((τ₀ + t_star) / 2) (t_star - r / 2)
          refine hbot ⟨?_, ⟨lt_of_lt_of_le (by linarith)
              (le_max_left ((τ₀ + t_star) / 2) (t_star - r / 2)),
            max_lt (by linarith) (by linarith)⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have := le_max_right ((τ₀ + t_star) / 2) (t_star - r / 2); linarith,
                 by have : s < t_star := max_lt (by linarith) (by linarith); linarith⟩
        refine ⟨le_of_tendsto hlim_u ?_, le_of_tendsto hlim_v ?_⟩
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hbefore_star s hs).1.le
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact (hbefore_star s hs).2.le
      have ht_star_in : t_star ∈ timeInterval T :=
        hIcc ⟨hτ₀_pos.le.trans ht_star_mem.1.1, ht_star_mem.1.2⟩
      have hdu_star : derivWithin (fun s ↦ u s x₀) (timeInterval T) t_star < 0 := by
        have h := hstep_u t_star ht_star_in hle_star.2
        have ha_pos : 0 < (u t_star x₀) ^ alpha := Real.rpow_pos_of_pos (hsol.u_pos ht_star_in x₀) _
        nlinarith
      have hdv_star : derivWithin (fun s ↦ v s x₀) (timeInterval T) t_star < 0 := by
        have h := hstep_v t_star ht_star_in hle_star.1
        have hb_pos : 0 < (v t_star x₀) ^ beta := Real.rpow_pos_of_pos (hsol.v_pos ht_star_in x₀) _
        nlinarith
      have hsub_Ioo_T : Set.Ioo τ₀ t_star ⊆ timeInterval T := fun s hs ↦
        hIcc ⟨hτ₀_pos.le.trans hs.1.le, hs.2.le.trans ht_star_mem.1.2⟩
      rcases ht_star_mem.2 with hu_ge | hv_ge
      · have hu_eq : u t_star x₀ = u₀ x₀ := le_antisymm hle_star.1 hu_ge
        have hd := ((hsol.hasDerivWithinAt_u ht_star_in x₀).mono hsub_Ioo_T)
        rw [← hsol.derivWithin_u ht_star_in x₀] at hd
        have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
        rw [Set.sdiff_singleton_eq_self (by simp)] at hsl
        have hle_sl : ∀ᶠ s in nhdsWithin t_star (Set.Ioo τ₀ t_star),
            0 ≤ slope (fun r ↦ u r x₀) t_star s := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [slope_def_field, hu_eq]
          exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (hbefore_star s hs).1.le) (sub_nonpos.mpr hs.2.le)
        have : NeBot (nhdsWithin t_star (Set.Ioo τ₀ t_star)) := by
          rw [neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
          rintro ⟨r, hr, hbot⟩
          let s := max ((τ₀ + t_star) / 2) (t_star - r / 2)
          refine hbot ⟨?_, ⟨lt_of_lt_of_le (by linarith)
              (le_max_left ((τ₀ + t_star) / 2) (t_star - r / 2)),
            max_lt (by linarith) (by linarith)⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have := le_max_right ((τ₀ + t_star) / 2) (t_star - r / 2); linarith,
                 by have : s < t_star := max_lt (by linarith) (by linarith); linarith⟩
        have := ge_of_tendsto hsl hle_sl
        linarith
      · have hv_eq : v t_star x₀ = v₀ x₀ := le_antisymm hle_star.2 hv_ge
        have hd := ((hsol.hasDerivWithinAt_v ht_star_in x₀).mono hsub_Ioo_T)
        rw [← hsol.derivWithin_v ht_star_in x₀] at hd
        have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
        rw [Set.sdiff_singleton_eq_self (by simp)] at hsl
        have hle_sl : ∀ᶠ s in nhdsWithin t_star (Set.Ioo τ₀ t_star),
            0 ≤ slope (fun r ↦ v r x₀) t_star s := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [slope_def_field, hv_eq]
          exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (hbefore_star s hs).2.le) (sub_nonpos.mpr hs.2.le)
        have : NeBot (nhdsWithin t_star (Set.Ioo τ₀ t_star)) := by
          rw [neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, Metric.mem_nhdsWithin_iff]
          rintro ⟨r, hr, hbot⟩
          let s := max ((τ₀ + t_star) / 2) (t_star - r / 2)
          refine hbot ⟨?_, ⟨lt_of_lt_of_le (by linarith)
              (le_max_left ((τ₀ + t_star) / 2) (t_star - r / 2)),
            max_lt (by linarith) (by linarith)⟩⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by have := le_max_right ((τ₀ + t_star) / 2) (t_star - r / 2); linarith,
                 by have : s < t_star := max_lt (by linarith) (by linarith); linarith⟩
        have := ge_of_tendsto hsl hle_sl
        linarith
  have hdiff_ineq : ∀ t ∈ timeInterval T,
      (u t x₀) ^ alpha * derivWithin (fun s ↦ u s x₀) (timeInterval T) t < -ε ∧
      (v t x₀) ^ beta * derivWithin (fun s ↦ v s x₀) (timeInterval T) t < -ε := fun t ht ↦
    ⟨hstep_u t ht (hle_init t ht).2, hstep_v t ht (hle_init t ht).1⟩
  have hint_ineq : ∀ t ∈ timeInterval T,
      (u t x₀) ^ (1 + alpha) ≤ (u₀ x₀) ^ (1 + alpha) - ε * (1 + alpha) * t ∧
      (v t x₀) ^ (1 + beta) ≤ (v₀ x₀) ^ (1 + beta) - ε * (1 + beta) * t := by
    intro t ht
    obtain ⟨ht_ge, ht_lt⟩ := mem_timeInterval_iff.mp ht
    by_cases ht0 : t = 0
    · rw [ht0, hsol.u_init, hsol.v_init]
      simp
    · have ht_pos : 0 < t := lt_of_le_of_ne ht_ge (Ne.symm ht0)
      have hIcc : Set.Icc 0 t ⊆ timeInterval T := fun s hs ↦
        mem_timeInterval_iff.mpr ⟨hs.1, (WithTop.coe_le_coe.mpr hs.2).trans_lt ht_lt⟩
      let fu : ℝ → ℝ := fun s ↦ (u s x₀) ^ (1 + alpha) + ε * (1 + alpha) * s
      let fv : ℝ → ℝ := fun s ↦ (v s x₀) ^ (1 + beta) + ε * (1 + beta) * s
      have h1a : 0 < 1 + alpha := by linarith [hp.alpha_pos]
      have h1b : 0 < 1 + beta := by linarith [hp.beta_pos]
      have hfu_deriv : ∀ s ∈ Set.Icc 0 t,
          HasDerivWithinAt fu
            ((1 + alpha) * ((u s x₀) ^ alpha * derivWithin (fun r ↦ u r x₀) (timeInterval T) s + ε))
            (Set.Icc 0 t) s := by
        intro s hs
        have hdu := (hsol.hasDerivWithinAt_u (hIcc hs) x₀).mono hIcc
        rw [← hsol.derivWithin_u (hIcc hs) x₀] at hdu
        have hpow := hdu.rpow_const (Or.inl (hsol.u_pos (hIcc hs) x₀).ne') (p := 1 + alpha)
        have hlin : HasDerivWithinAt (fun r ↦ ε * (1 + alpha) * r) (ε * (1 + alpha))
            (Set.Icc 0 t) s := by
          simpa using ((hasDerivAt_id s).const_mul (ε * (1 + alpha))).hasDerivWithinAt
        convert hpow.add hlin using 1
        have hsub1 : 1 + alpha - 1 = alpha := by ring
        rw [hsub1]
        ring
      have hfv_deriv : ∀ s ∈ Set.Icc 0 t,
          HasDerivWithinAt fv
            ((1 + beta) * ((v s x₀) ^ beta * derivWithin (fun r ↦ v r x₀) (timeInterval T) s + ε))
            (Set.Icc 0 t) s := by
        intro s hs
        have hdv := (hsol.hasDerivWithinAt_v (hIcc hs) x₀).mono hIcc
        rw [← hsol.derivWithin_v (hIcc hs) x₀] at hdv
        have hpow := hdv.rpow_const (Or.inl (hsol.v_pos (hIcc hs) x₀).ne') (p := 1 + beta)
        have hlin : HasDerivWithinAt (fun r ↦ ε * (1 + beta) * r) (ε * (1 + beta))
            (Set.Icc 0 t) s := by
          simpa using ((hasDerivAt_id s).const_mul (ε * (1 + beta))).hasDerivWithinAt
        convert hpow.add hlin using 1
        have hsub1 : 1 + beta - 1 = beta := by ring
        rw [hsub1]
        ring
      have hanti_u : AntitoneOn fu (Set.Icc 0 t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (fun s hs ↦ (hfu_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hfu_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos h1a.le
            (by linarith [(hdiff_ineq s (hIcc (interior_subset hs))).1]))
      have hanti_v : AntitoneOn fv (Set.Icc 0 t) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (fun s hs ↦ (hfv_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hfv_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos h1b.le
            (by linarith [(hdiff_ineq s (hIcc (interior_subset hs))).2]))
      have hfu_le := hanti_u (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
        ht_pos.le
      have hfv_le := hanti_v (Set.left_mem_Icc.mpr ht_pos.le) (Set.right_mem_Icc.mpr ht_pos.le)
        ht_pos.le
      dsimp [fu, fv] at hfu_le hfv_le
      rw [hsol.u_init, mul_zero, add_zero] at hfu_le
      rw [hsol.v_init, mul_zero, add_zero] at hfv_le
      exact ⟨by linarith, by linarith⟩
  refine ⟨hdiff_ineq, hint_ineq, ?_⟩
  let T_bd : ℝ := min ((u₀ x₀) ^ (1 + alpha) / (ε * (1 + alpha)))
    ((v₀ x₀) ^ (1 + beta) / (ε * (1 + beta)))
  have h1a : 0 < 1 + alpha := by linarith [hp.alpha_pos]
  have h1b : 0 < 1 + beta := by linarith [hp.beta_pos]
  have hT_bd_pos : 0 < T_bd := lt_min
    (div_pos (Real.rpow_pos_of_pos hu₀_x₀ _) (mul_pos hε h1a))
    (div_pos (Real.rpow_pos_of_pos hv₀_x₀ _) (mul_pos hε h1b))
  by_contra hT_gt
  push Not at hT_gt
  have hmem : T_bd ∈ timeInterval T := mem_timeInterval_iff.mpr ⟨hT_bd_pos.le, hT_gt⟩
  obtain ⟨hu_bd, hv_bd⟩ := hint_ineq T_bd hmem
  have hu_pos := Real.rpow_pos_of_pos (hsol.u_pos hmem x₀) (1 + alpha)
  have hv_pos := Real.rpow_pos_of_pos (hsol.v_pos hmem x₀) (1 + beta)
  rcases le_total ((u₀ x₀) ^ (1 + alpha) / (ε * (1 + alpha)))
      ((v₀ x₀) ^ (1 + beta) / (ε * (1 + beta))) with hmin | hmin
  · have hT_eq : T_bd = (u₀ x₀) ^ (1 + alpha) / (ε * (1 + alpha)) := min_eq_left hmin
    have hm1 : ε * (1 + alpha) * T_bd = (u₀ x₀) ^ (1 + alpha) := by
      rw [hT_eq, mul_div_cancel₀ _ (mul_pos hε h1a).ne']
    linarith
  · have hT_eq : T_bd = (v₀ x₀) ^ (1 + beta) / (ε * (1 + beta)) := min_eq_right hmin
    have hm2 : ε * (1 + beta) * T_bd = (v₀ x₀) ^ (1 + beta) := by
      rw [hT_eq, mul_div_cancel₀ _ (mul_pos hε h1b).ne']
    linarith

end Papers.arxiv_2512_13291
