module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "Exponential convergence of multiagent systems with lack of connection",
   arXiv:2510.11334, https://arxiv.org/abs/2510.11334. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11334.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Cooperative Support Invariance and Global Carathéodory Well-Posedness

This module establishes cooperative half-space and convex support-hull invariance together with
global Carathéodory existence and uniqueness on $[0, +\infty)$ under standard Lean axioms for
the first-order nonlinear, one-dimensional linear, and second-order Cucker–Smale cooperative
multiagent systems introduced in `Papers.arxiv_2510_11334.Defs`.

## Main declarations

* `hasDerivAt_posPartSq`, `ac_posPartSq_comp`, `ac_finset_sum`: shared calculus and absolute
  continuity lemmas for positive-part squares and finite sums on compact intervals.
* `cooperative_halfspace_invariant`, `cooperative_norm_bound`, `cooperative_supportHull_subset`:
  half-space invariance, norm invariance, and convex support-hull contractivity for cooperative
  systems $\dot y_i = \sum_j w_{ij}(t)(y_j - y_i)$ with nonnegative $L^1$ weights.
* `IsFirstOrderSol.supportHull_subset`, `IsFirstOrderSol.mem_initBallBox`: convex support-hull
  contractivity and invariant initial norm-box trapping for first-order nonlinear systems.
* `IsSecondOrderSol.velSupportHull_subset`, `IsSecondOrderSol.velDiam_antitone`,
  `IsSecondOrderSol.aligns_iff_tendsto_velDiam_zero`: velocity convex support-hull contractivity,
  velocity diameter monotonicity, and alignment equivalence for second-order Cucker–Smale systems.
* `existsUnique_firstOrderSol`, `eqOn_of_isFirstOrderSol`, `existsUnique_linear1DSol`,
  `eqOn_of_isLinear1DSol`, `existsUnique_secondOrderSol`, `eqOn_of_isSecondOrderSol`: global
  Carathéodory existence and uniqueness on $[0, +\infty)$.

## Source correspondence

* `PE1st2ndArxiv.tex`:
  * Section 2.1 (`\label{s-contractive}`): global Carathéodory well-posedness and convex support
    contractivity for first-order cooperative systems (`existsUnique_firstOrderSol`,
    `IsFirstOrderSol.supportHull_subset`, `IsFirstOrderSol.mem_initBallBox`).
  * Section 2.2 (`\eqref{e-ODElin}`): global well-posedness for one-dimensional linear systems
    (`existsUnique_linear1DSol`, `eqOn_of_isLinear1DSol`).
  * Section 4.3 (`\label{p-2nd}`): global Carathéodory well-posedness, velocity support
    contractivity, and velocity diameter decay characterization for second-order systems
    (`existsUnique_secondOrderSol`, `IsSecondOrderSol.velSupportHull_subset`,
    `IsSecondOrderSol.velDiam_antitone`, `IsSecondOrderSol.aligns_iff_tendsto_velDiam_zero`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_11334

/-! ### Cooperative invariance -/

section CooperativeInvariance

/-- Derivative of $r \mapsto \max(0, r)^2$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_posPartSq (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ max 0 r ^ 2) (2 * max 0 s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hev : (fun r : ℝ ↦ max 0 r ^ 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr; simp [max_eq_left hr.le]
    simpa [max_eq_left hs.le] using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_zero, Real.norm_eq_abs]
    rcases le_or_gt h 0 with hh0 | hh0
    · rw [max_eq_left hh0, mul_zero, abs_zero]; exact mul_nonneg hc.le (abs_nonneg h)
    · rw [abs_of_pos hh0] at hh ⊢
      rw [max_eq_right hh0.le, abs_of_pos (mul_pos hh0 hh0)]
      exact mul_le_mul_of_nonneg_right hh.le hh0.le
  · have hev : (fun r : ℝ ↦ max 0 r ^ 2) =ᶠ[𝓝 s] fun r ↦ r ^ 2 := by
      filter_upwards [Ioi_mem_nhds hs] with r hr; simp [max_eq_right hr.le]
    simpa [max_eq_right hs.le] using (hasDerivAt_pow 2 s).congr_of_eventuallyEq hev

/-- Preservation of `AbsolutelyContinuousOnInterval` under composition with
$r \mapsto \max(0, r)^2$. -/
theorem ac_posPartSq_comp {u : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ max 0 (u t) ^ 2) a b := by
  obtain ⟨B, hB⟩ := hu.exists_bound
  let M := max B 0
  have hM : 0 ≤ M := le_max_right B 0
  have hLip : LipschitzOnWith (2 * M).toNNReal (fun r : ℝ ↦ max 0 r ^ 2)
      (Metric.closedBall 0 M) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
    have hmx : 0 ≤ max 0 x ∧ max 0 x ≤ M := ⟨le_max_left 0 x, max_le hM ((le_abs_self x).trans hx)⟩
    have hmy : 0 ≤ max 0 y ∧ max 0 y ≤ M := ⟨le_max_left 0 y, max_le hM ((le_abs_self y).trans hy)⟩
    have hmax_lip : |max 0 x - max 0 y| ≤ |x - y| := by
      rcases le_or_gt x 0 with hx0 | hx0 <;> rcases le_or_gt y 0 with hy0 | hy0
      · simp [max_eq_left hx0, max_eq_left hy0]
      · rw [max_eq_left hx0, max_eq_right hy0.le, zero_sub, abs_neg, abs_of_pos hy0,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_right hx0.le, max_eq_left hy0, sub_zero, abs_of_pos hx0,
          abs_of_nonneg (by linarith)]; linarith
      · simp [max_eq_right hx0.le, max_eq_right hy0.le]
    calc |max 0 x ^ 2 - max 0 y ^ 2|
      _ = |(max 0 x + max 0 y) * (max 0 x - max 0 y)| := by ring_nf
      _ = (max 0 x + max 0 y) * |max 0 x - max 0 y| := by rw [abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ (2 * M) * |x - y| := by nlinarith [abs_nonneg (max 0 x - max 0 y)]
  exact hLip.comp_absolutelyContinuousOnInterval
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hB t ht).trans (le_max_left B 0))
    hu

/-- Finite sum of functions satisfying `AbsolutelyContinuousOnInterval` on $[a, b]$. -/
theorem ac_finset_sum {ι F : Type*} [SeminormedAddCommGroup F] (s : Finset ι)
    {g : ι → ℝ → F} {a b : ℝ} (hg : ∀ i ∈ s, AbsolutelyContinuousOnInterval (g i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, g i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : F)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert i₀ s hi₀ ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert i₀ s, g i t) = fun t ↦ g i₀ t + ∑ i ∈ s, g i t := by
      ext t; exact Finset.sum_insert hi₀
    rw [hsum]
    exact (hg i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma wp_two_mul_max_zero_mul_sub_le (x y : ℝ) :
    2 * max 0 x * (y - x) ≤ max 0 y ^ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [max_eq_left hx, mul_zero, zero_mul]; exact sq_nonneg _
  · rcases le_or_gt y 0 with hy | hy
    · rw [max_eq_right hx.le, max_eq_left hy]; nlinarith
    · rw [max_eq_right hx.le, max_eq_right hy.le]; nlinarith [sq_nonneg (y - x), sq_nonneg x]

/-- Half-space invariance for cooperative systems $\dot y_i = \sum_j w_{ij}(t)\,(y_j - y_i)$ with
nonnegative integrable weights $w_{ij} \in L^1([a, b])$. -/
theorem cooperative_halfspace_invariant {N d : ℕ} {y : ℝ → Fin N → Euc d}
    {w : Fin N → Fin N → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy_ac : ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ y t i) a b)
    (hw_int : ∀ i j, IntegrableOn (w i j) (Icc a b))
    (hw_nn : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i j, 0 ≤ w i j t)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i, HasDerivAt (fun s ↦ y s i) (∑ j : Fin N, w i j t • (y t j - y t i)) t)
    (v : Euc d) (c : ℝ) (hinit : ∀ i, inner ℝ (y a i) v ≤ c) :
    ∀ t ∈ Icc a b, ∀ i, inner ℝ (y t i) v ≤ c := by
  let u (i : Fin N) (t : ℝ) : ℝ := inner ℝ (y t i) v - c
  have hu_ac (i : Fin N) : AbsolutelyContinuousOnInterval (u i) a b := by
    have hlin : LipschitzWith ‖v‖₊ (fun z : Euc d ↦ inner ℝ z v) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← inner_sub_left, coe_nnNorm]
        exact (abs_real_inner_le_norm (z₁ - z₂) v).trans (by rw [mul_comm])
    exact (hlin.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _)
      (hy_ac i)).sub ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval)
  let E : ℝ → ℝ := fun t ↦ ∑ i : Fin N, max 0 (u i t) ^ 2
  have hE_ac : AbsolutelyContinuousOnInterval E a b :=
    ac_finset_sum Finset.univ fun i _ ↦ ac_posPartSq_comp (hu_ac i)
  have hE_cont : ContinuousOn E (Icc a b) := by
    have h := hE_ac.continuousOn; rwa [uIcc_of_le hab] at h
  have hEa : E a = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [max_eq_left (sub_nonpos.mpr (hinit i)), sq, mul_zero]
  let k : ℝ → ℝ := fun t ↦ ∑ p : Fin N, ∑ q : Fin N, w p q t
  have hk_int : IntegrableOn k (Icc a b) :=
    integrableOn_sum Finset.univ fun p _ ↦ integrableOn_sum Finset.univ fun q _ ↦ hw_int p q
  have hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t := by
    filter_upwards [hw_nn] with t hwt
    exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hwt p q
  have hkE_int : IntegrableOn (fun s ↦ k s * E s) (Icc a b) :=
    integrableOn_smul_continuousOn hk_int hE_cont
  have hdE_le : ∀ᵐ s ∂volume.restrict (Icc a b), deriv E s ≤ k s * E s := by
    filter_upwards [hderiv, hw_nn] with s hds hws
    have hd_u (i : Fin N) : HasDerivAt (u i) (∑ j : Fin N, w i j s * (u j s - u i s)) s := by
      let L : Euc d →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc d)) v
      have hd_L := L.hasFDerivAt.comp_hasDerivAt s (hds i)
      have hfn : (L ∘ fun τ ↦ y τ i) = fun τ ↦ inner ℝ (y τ i) v := by
        funext τ; exact (InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Euc d)).trans
          (real_inner_comm _ _)
      rw [hfn] at hd_L
      have hval : L (∑ j : Fin N, w i j s • (y s j - y s i)) =
          ∑ j : Fin N, w i j s * (u j s - u i s) := by
        rw [InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := Euc d), inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right, inner_sub_right, real_inner_comm (y s j) v,
          real_inner_comm (y s i) v]
        dsimp only [u]; ring
      exact (hd_L.sub_const c).congr_deriv hval
    have hd_E : HasDerivAt E
        (∑ i : Fin N, 2 * max 0 (u i s) * ∑ j : Fin N, w i j s * (u j s - u i s)) s :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_posPartSq (u i s)).comp s (hd_u i)
    rw [hd_E.deriv]
    calc ∑ i : Fin N, 2 * max 0 (u i s) * ∑ j : Fin N, w i j s * (u j s - u i s)
      _ = ∑ i : Fin N, ∑ j : Fin N, w i j s * (2 * max 0 (u i s) * (u j s - u i s)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, w i j s * max 0 (u j s) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (wp_two_mul_max_zero_mul_sub_le _ _) (hws i j)
      _ = ∑ j : Fin N, (∑ i : Fin N, w i j s) * max 0 (u j s) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j : Fin N, k s * max 0 (u j s) ^ 2 := by
          gcongr with j _
          exact Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (fun q _ ↦ hws i q) (Finset.mem_univ j)
      _ = k s * E s := (Finset.mul_sum _ _ _).symm
  have hE_le : ∀ t ∈ Icc a b, E t ≤ 0 + ∫ s in a..t, k s * E s := by
    intro t ht
    have hE_act : AbsolutelyContinuousOnInterval E a t :=
      hE_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hkE_i : IntervalIntegrable (fun s ↦ k s * E s) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hkE_int.mono_set hsub)
    have hint_le : ∫ s in a..t, deriv E s ≤ ∫ s in a..t, k s * E s :=
      intervalIntegral.integral_mono_ae_restrict ht.1
        (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hE_act) hkE_i
        (ae_restrict_of_ae_restrict_of_subset hsub hdE_le)
    linarith [AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hE_act, hEa]
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hE_cont hk_int hk_nn hE_le
  intro t ht i
  have hui0 : max 0 (u i t) ^ 2 ≤ 0 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (max 0 (u j t))) (Finset.mem_univ i)).trans
      (by simpa using hgr t ht)
  have hmax0 : max 0 (u i t) = 0 := sq_eq_zero_iff.mp (le_antisymm hui0 (sq_nonneg _))
  exact sub_nonpos.mp ((le_max_right 0 (u i t)).trans hmax0.le)

/-- Norm bound invariance for cooperative systems $\dot y_i = \sum_j w_{ij}(t)\,(y_j - y_i)$. -/
theorem cooperative_norm_bound {N d : ℕ} {y : ℝ → Fin N → Euc d}
    {w : Fin N → Fin N → ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hy_ac : ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ y t i) a b)
    (hw_int : ∀ i j, IntegrableOn (w i j) (Icc a b))
    (hw_nn : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i j, 0 ≤ w i j t)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i, HasDerivAt (fun s ↦ y s i) (∑ j : Fin N, w i j t • (y t j - y t i)) t)
    (hinit : ∀ i, ‖y a i‖ ≤ R) :
    ∀ t ∈ Icc a b, ∀ i, ‖y t i‖ ≤ R := by
  intro t ht i
  rcases (norm_nonneg (y t i)).eq_or_lt with h0 | hpos
  · linarith
  · have h_in := cooperative_halfspace_invariant hab hy_ac hw_int hw_nn hderiv
      (y t i) (R * ‖y t i‖) (fun j ↦ (real_inner_le_norm (y a j) (y t i)).trans
        (mul_le_mul_of_nonneg_right (hinit j) (norm_nonneg _))) t ht i
    rw [real_inner_self_eq_norm_sq] at h_in; nlinarith

/-- Convex support hull contractivity `supportHull (y b) ⊆ supportHull (y a)` for cooperative
systems $\dot y_i = \sum_j w_{ij}(t)\,(y_j - y_i)$. -/
theorem cooperative_supportHull_subset {N d : ℕ} {y : ℝ → Fin N → Euc d}
    {w : Fin N → Fin N → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hy_ac : ∀ i, AbsolutelyContinuousOnInterval (fun t ↦ y t i) a b)
    (hw_int : ∀ i j, IntegrableOn (w i j) (Icc a b))
    (hw_nn : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ i j, 0 ≤ w i j t)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ i, HasDerivAt (fun s ↦ y s i) (∑ j : Fin N, w i j t • (y t j - y t i)) t) :
    supportHull (y b) ⊆ supportHull (y a) := by
  refine convexHull_min ?_ (convex_supportHull (y a))
  rintro _ ⟨i, rfl⟩
  by_contra hnot
  obtain ⟨l, c, hlK, hly⟩ := geometric_hahn_banach_closed_point
    (convex_supportHull (y a)) (isClosed_supportHull (y a)) hnot
  let v : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm l
  have hl_eq (z : Euc d) : inner ℝ z v = l z := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  have hle := cooperative_halfspace_invariant hab hy_ac hw_int hw_nn hderiv v c
    (fun j ↦ (hl_eq (y a j)).trans_le (hlK (y a j) (mem_supportHull_self (y a) j)).le)
    b (right_mem_Icc.mpr hab) i
  rw [hl_eq] at hle; linarith

end CooperativeInvariance

/-- Support hull contractivity `supportHull (x s) ⊆ supportHull (x t)` for `IsFirstOrderSol`. -/
theorem IsFirstOrderSol.supportHull_subset {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    supportHull (x s) ⊆ supportHull (x t) := by
  let w (i j : Fin N) (τ : ℝ) : ℝ :=
    (lam (x τ) i / (N : ℝ)) * (M i j τ * phi i j (x τ i) (x τ j))
  have hx_c (k : Fin N) : ContinuousOn (fun τ ↦ x τ k) (Icc t s) := by
    have h := (hx.1 t s ht hts k).continuousOn; rwa [uIcc_of_le hts] at h
  have hw_int (i j : Fin N) : IntegrableOn (w i j) (Icc t s) := by
    have hc : ContinuousOn (fun τ ↦ (lam (x τ) i / (N : ℝ)) * phi i j (x τ i) (x τ j)) (Icc t s) :=
      (((hW.continuous_lam i).comp_continuousOn (continuousOn_pi.mpr hx_c)).div_const _).mul
        ((hW.continuous_phi i j).comp_continuousOn ((hx_c i).prodMk (hx_c j)))
    simpa [w, smul_eq_mul, mul_left_comm, mul_assoc] using
      integrableOn_smul_continuousOn (integrableOn_of_isBoundedWeights hM i j ht) hc
  have hw_nn : ∀ᵐ τ ∂volume.restrict (Icc t s), ∀ i j, 0 ≤ w i j τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ i j
    have h1 := (hW.2.1 i (x τ)).le
    have h2 := hM.nonneg i j (ht.trans hτ.1)
    have h3 := (hW.2.2.2 i j (x τ i) (x τ j)).le
    dsimp only [w]; positivity
  have hderiv : ∀ᵐ τ ∂volume.restrict (Icc t s),
      ∀ i, HasDerivAt (fun r ↦ x r i) (∑ j : Fin N, w i j τ • (x τ j - x τ i)) τ := by
    have hsub : Icc t s ⊆ Ici 0 := fun _ hτ ↦ ht.trans hτ.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hx.2] with τ hτ i
    refine (hτ i).congr_deriv ?_
    simp only [firstOrderRHS_def, Finset.smul_sum, smul_smul, w]
  exact cooperative_supportHull_subset hts (hx.1 t s ht hts) hw_int hw_nn hderiv

/-- Every trajectory of `IsFirstOrderSol` remains inside `initBallBox (x 0)` for all $t \ge 0$. -/
theorem IsFirstOrderSol.mem_initBallBox {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (hx : IsFirstOrderSol lam phi M x) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ initBallBox (x 0) := by
  intro i
  have hsub := hx.supportHull_subset hM hW le_rfl ht
  have hball : supportHull (x 0) ⊆ Metric.closedBall 0 (maxInitNorm (x 0)) := by
    refine convexHull_min ?_ (convex_closedBall 0 _)
    rintro _ ⟨j, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_maxInitNorm (x 0) j
  simpa [Metric.mem_closedBall, dist_zero_right] using hball (hsub (mem_supportHull_self (x t) i))

/-- Velocity support contractivity for `IsSecondOrderSol` under `IsBoundedWeights M` and
`IsCuckerSmaleKernel phi`. -/
theorem IsSecondOrderSol.velSupportHull_subset {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    velSupportHull (v s) ⊆ velSupportHull (v t) := by
  let w (i j : Fin N) (τ : ℝ) : ℝ := (1 / (N : ℝ)) * (M i j τ * phi ‖x τ i - x τ j‖)
  have hx_cont (i : Fin N) : ContinuousOn (fun τ ↦ x τ i) (Icc t s) := by
    have h := (hsol.1 t s ht hts i).1.continuousOn; rwa [uIcc_of_le hts] at h
  have hw_int (i j : Fin N) : IntegrableOn (w i j) (Icc t s) := by
    have hphi_c : ContinuousOn (fun τ ↦ phi ‖x τ i - x τ j‖) (Icc t s) :=
      hphi.continuousOn.comp ((hx_cont i).sub (hx_cont j)).norm fun _ _ ↦ norm_nonneg _
    exact Integrable.smul (1 / (N : ℝ))
      (integrableOn_smul_continuousOn (integrableOn_of_isBoundedWeights hM i j ht) hphi_c)
  have hw_nn : ∀ᵐ τ ∂volume.restrict (Icc t s), ∀ i j, 0 ≤ w i j τ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ i j
    have hM0 := hM.nonneg i j (ht.trans hτ.1)
    have hp0 := (hphi.2.1 ‖x τ i - x τ j‖ (norm_nonneg _)).le
    positivity
  have hderiv : ∀ᵐ τ ∂volume.restrict (Icc t s),
      ∀ i, HasDerivAt (fun r ↦ v r i) (∑ j : Fin N, w i j τ • (v τ j - v τ i)) τ := by
    have hsub : Icc t s ⊆ Ici 0 := fun _ hτ ↦ ht.trans hτ.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hsol.2] with τ hτ i
    refine (hτ i).2.congr_deriv ?_
    simp only [secondOrderVelRHS_def, Finset.smul_sum, smul_smul, w]
  exact cooperative_supportHull_subset hts (fun i ↦ (hsol.1 t s ht hts i).2) hw_int hw_nn hderiv

/-- Antitonicity of `velDiam (v t)` on $[0, +\infty)$ for `IsSecondOrderSol`. -/
theorem IsSecondOrderSol.velDiam_antitone {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    velDiam (v s) ≤ velDiam (v t) :=
  stateDiam_le_of_supportHull_subset (hsol.velSupportHull_subset hM hphi ht hts)

/-- For any second-order Carathéodory solution under `IsBoundedWeights M` and
`IsCuckerSmaleKernel phi`, alignment `Aligns v` is equivalent to `velDiam (v t) → 0`. -/
theorem IsSecondOrderSol.aligns_iff_tendsto_velDiam_zero {N d : ℕ} {phi : ℝ → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} {x v : ℝ → Fin N → Euc d}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    (hsol : IsSecondOrderSol phi M x v) :
    Aligns v ↔ Tendsto (fun t ↦ velDiam (v t)) atTop (𝓝 0) :=
  ⟨Aligns.tendsto_velDiam_zero,
    reachesConsensus_of_supportHull_antitone fun _ _ ht hts ↦
      hsol.velSupportHull_subset hM hphi ht hts⟩

/-! ### Global Carathéodory existence and uniqueness -/

section GlobalWellPosedness

private lemma aestronglyMeasurable_pi_of_forall {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure ℝ} {g : ℝ → Fin N → F}
    (hg : ∀ i, AEStronglyMeasurable (fun t ↦ g t i) μ) : AEStronglyMeasurable g μ := by
  have hsum : g = fun t ↦ ∑ i : Fin N,
      ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ F) i (g t i) := by
    ext t i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ F) i).continuous
      |>.comp_aestronglyMeasurable (hg i)

private lemma radialRetraction_sub_apply {N d : ℕ} (R : ℝ) (z : Fin N → Euc d) (i j : Fin N) :
    TauCeti.radialRetraction R z j - TauCeti.radialRetraction R z i =
      min 1 (R / ‖z‖) • (z j - z i) := by
  simp [TauCeti.radialRetraction_def, smul_sub]

private lemma lipschitzOnWith_smul_of_bounded {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set X} {f : X → ℝ} {g : X → E}
    {Kf Kg : ℝ≥0} {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hbf : ∀ x ∈ s, ‖f x‖ ≤ Bf) (hbg : ∀ x ∈ s, ‖g x‖ ≤ Bg) :
    LipschitzOnWith ((Kf : ℝ) * Bg + Bf * (Kg : ℝ)).toNNReal (fun x ↦ f x • g x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
  have hsplit : f x • g x - f y • g y = (f x - f y) • g x + f y • (g x - g y) := by module
  rw [hsplit]
  have hfx := hf.dist_le_mul x hx y hy; rw [dist_eq_norm] at hfx
  have hgx := hg.dist_le_mul x hx y hy; rw [dist_eq_norm] at hgx
  calc ‖(f x - f y) • g x + f y • (g x - g y)‖
    _ ≤ ‖(f x - f y) • g x‖ + ‖f y • (g x - g y)‖ := norm_add_le _ _
    _ = ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ := by rw [norm_smul, norm_smul]
    _ ≤ ((Kf : ℝ) * dist x y) * Bg + Bf * ((Kg : ℝ) * dist x y) :=
        add_le_add (mul_le_mul hfx (hbg x hx) (norm_nonneg _) (by positivity))
          (mul_le_mul (hbf y hy) hgx (norm_nonneg _) hBf)
    _ = ((Kf : ℝ) * Bg + Bf * (Kg : ℝ)) * dist x y := by ring

private lemma inv_natCast_le_one (N : ℕ) : |1 / (N : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N)

private lemma existsUnique_globalCaratheodorySol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : ℝ → E → E} {k : ℝ → ℝ}
    (hCara : ∀ n : ℕ, ODE.IsCaratheodoryLipschitzOn F 0 ((n : ℝ) + 1) k) (x₀ : E) :
    ∃ z : ℝ → E,
      ContinuousOn z (Ici 0) ∧
      (∀ n : ℕ, AbsolutelyContinuousOnInterval z 0 ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 ((n : ℝ) + 1)), HasDerivAt z (F t (z t)) t) ∧
      (∀ t ≥ 0, z t = x₀ + ∫ s in 0..t, F s (z s)) ∧ z 0 = x₀ ∧
      (∀ y : ℝ → E, ContinuousOn y (Ici 0) →
        (∀ t ≥ 0, y t = x₀ + ∫ s in 0..t, F s (y s)) → EqOn y z (Ici 0)) := by
  let sol (n : ℕ) : ℝ → E := (hCara n).forwardSol x₀
  have hcoh {m n : ℕ} (hmn : m ≤ n) : EqOn (sol n) (sol m) (Icc 0 ((m : ℝ) + 1)) := by
    have hsub : Icc (0 : ℝ) ((m : ℝ) + 1) ⊆ Icc 0 ((n : ℝ) + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact (hCara m).eqOn_forwardSol_of_eq_add_intervalIntegral
      (((hCara n).continuousOn_forwardSol x₀).mono hsub)
      fun t ht ↦ (hCara n).forwardSol_eq_add_intervalIntegral x₀ t (hsub ht)
  let z : ℝ → E := fun t ↦ sol ⌊max t 0⌋₊ t
  have hz_eq (n : ℕ) : EqOn z (sol n) (Icc 0 ((n : ℝ) + 1)) := by
    intro t ht; dsimp only [z]; rw [max_eq_left ht.1]
    have ht_fl : t ∈ Icc (0 : ℝ) ((⌊t⌋₊ : ℝ) + 1) := ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
    rw [← hcoh (le_max_left ⌊t⌋₊ n) ht_fl, ← hcoh (le_max_right ⌊t⌋₊ n) ht]
  have hz0 : z 0 = x₀ := (hz_eq 0 ⟨le_rfl, by positivity⟩).trans ((hCara 0).forwardSol_initial x₀)
  have hz_cont : ContinuousOn z (Ici 0) := by
    intro t ht; rw [mem_Ici] at ht; let n := ⌊t⌋₊
    have hmem : Icc 0 ((n : ℝ) + 1) ∈ 𝓝[Ici 0] t := by
      rw [mem_nhdsWithin]
      exact ⟨Iio ((n : ℝ) + 1), isOpen_Iio, Nat.lt_floor_add_one t, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact ((((hCara n).continuousOn_forwardSol x₀).congr (hz_eq n)).continuousWithinAt
      ⟨ht, (Nat.lt_floor_add_one t).le⟩).mono_of_mem_nhdsWithin hmem
  have hz_int (t : ℝ) (ht : 0 ≤ t) : z t = x₀ + ∫ s in 0..t, F s (z s) := by
    let n := ⌊t⌋₊
    have ht_mem : t ∈ Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
    have hsol := (hCara n).forwardSol_eq_add_intervalIntegral x₀ t ht_mem
    change sol n t = x₀ + ∫ s in 0..t, F s (sol n s) at hsol
    rw [hz_eq n ht_mem, hsol]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs; rw [hz_eq n ⟨hs.1, hs.2.trans ht_mem.2⟩]
  have hz_ac_deriv (n : ℕ) : AbsolutelyContinuousOnInterval z 0 ((n : ℝ) + 1) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 ((n : ℝ) + 1)), HasDerivAt z (F t (z t)) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (by positivity) ((hCara n).integrableOn_comp
        (hz_cont.mono (Icc_subset_Ici_self : Icc 0 ((n : ℝ) + 1) ⊆ Ici 0)))).mpr
      fun t ht ↦ by rw [hz0]; exact hz_int t ht.1
  refine ⟨z, hz_cont, fun n ↦ (hz_ac_deriv n).1, fun n ↦ (hz_ac_deriv n).2, hz_int, hz0,
    fun y hy_c hy_eq t ht ↦ ?_⟩
  let n := ⌊t⌋₊
  have ht_mem : t ∈ Icc (0 : ℝ) ((n : ℝ) + 1) := ⟨ht, (Nat.lt_floor_add_one t).le⟩
  have heq_n := (hCara n).eqOn_forwardSol_of_eq_add_intervalIntegral
    (hy_c.mono (Icc_subset_Ici_self : Icc 0 ((n : ℝ) + 1) ⊆ Ici 0))
    (fun r hr ↦ hy_eq r hr.1) ht_mem
  change y t = sol n t at heq_n
  rw [heq_n, hz_eq n ht_mem]

private lemma wp_firstOrder_cara {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ Lball : ℝ≥0, ∀ n : ℕ, ODE.IsCaratheodoryLipschitzOn
      (fun t x i ↦ firstOrderRHS lam phi M t (TauCeti.radialRetraction R x) i)
      0 ((n : ℝ) + 1) (fun _ ↦ 2 * Lball) := by
  classical
  let E := Fin N → Euc d
  let ρ : E → E := TauCeti.radialRetraction R
  let F : ℝ → E → E := fun t x i ↦ firstOrderRHS lam phi M t x i
  choose Klam hKlam using hW.1
  choose Kphi hKphi using hW.2.2.1
  let B : Set E := Metric.closedBall 0 R
  have hterm_lip (i j : Fin N) : ∃ Kij : ℝ≥0,
      LipschitzOnWith Kij (fun x : E ↦ (lam x i * phi i j (x i) (x j)) • (x j - x i)) B := by
    let Bl := ‖lam 0 i‖ + (Klam i : ℝ) * R
    let Bp := ‖phi i j 0 0‖ + (Kphi i j : ℝ) * R
    have hBl : ∀ z ∈ B, ‖lam z i‖ ≤ Bl := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hd := (hKlam i).dist_le_mul z 0; rw [dist_eq_norm, dist_zero_right] at hd
      have htri : ‖lam z i‖ ≤ ‖lam z i - lam 0 i‖ + ‖lam 0 i‖ := by
        simpa [sub_add_cancel] using norm_add_le (lam z i - lam 0 i) (lam 0 i)
      linarith [hd.trans (mul_le_mul_of_nonneg_left hz (Klam i).coe_nonneg)]
    have hphi_on : LipschitzOnWith (Kphi i j) (fun z : E ↦ phi i j (z i) (z j)) B :=
      LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
        have hd := (hKphi i j).dist_le_mul (x i, x j) (y i, y j)
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left
          (max_le (norm_le_pi_norm (x - y) i) (norm_le_pi_norm (x - y) j)) (Kphi i j).coe_nonneg)
    have hBp : ∀ z ∈ B, ‖phi i j (z i) (z j)‖ ≤ Bp := fun z hz ↦ by
      have hd := hphi_on.dist_le_mul z hz 0 (by simp [B, hR])
      rw [dist_eq_norm, dist_zero_right] at hd
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have htri : ‖phi i j (z i) (z j)‖ ≤ ‖phi i j (z i) (z j) - phi i j 0 0‖ + ‖phi i j 0 0‖ := by
        simpa [sub_add_cancel] using norm_add_le (phi i j (z i) (z j) - phi i j 0 0) (phi i j 0 0)
      have h0i : (0 : E) i = 0 := rfl
      have h0j : (0 : E) j = 0 := rfl
      rw [h0i, h0j] at hd
      linarith [hd.trans (mul_le_mul_of_nonneg_left hz (Kphi i j).coe_nonneg)]
    have hlp := lipschitzOnWith_smul_of_bounded (by positivity) (by positivity)
      (hKlam i).lipschitzOnWith hphi_on hBl hBp
    have hdiff : LipschitzOnWith 2 (fun z : E ↦ z j - z i) B :=
      LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
        calc ‖(x j - x i) - (y j - y i)‖ = ‖(x j - y j) - (x i - y i)‖ := by abel_nf
          _ ≤ ‖x j - y j‖ + ‖x i - y i‖ := norm_sub_le _ _
          _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (norm_le_pi_norm (x - y) j)
              (norm_le_pi_norm (x - y) i)
          _ = 2 * ‖x - y‖ := by ring
    have hBdiff : ∀ z ∈ B, ‖z j - z i‖ ≤ 2 * R := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm z j, norm_le_pi_norm z i])
    refine ⟨_, lipschitzOnWith_smul_of_bounded (Bf := Bl * Bp) (Bg := 2 * R)
      (by positivity) (by positivity) hlp hdiff ?_ hBdiff⟩
    intro z hz; rw [norm_mul]
    exact mul_le_mul (hBl z hz) (hBp z hz) (norm_nonneg _) (by positivity)
  choose Kij hKij using hterm_lip
  let Lball : ℝ≥0 := ∑ i : Fin N, ∑ j : Fin N, Kij i j
  have hLip_ball {t : ℝ} (ht : 0 ≤ t) : LipschitzOnWith Lball (F t) B := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg Lball.coe_nonneg (norm_nonneg _))).mpr fun i ↦ ?_
    have hdiff_i : (F t x - F t y) i = (1 / (N : ℝ)) • ∑ j : Fin N, M i j t •
        ((lam x i * phi i j (x i) (x j)) • (x j - x i) -
          (lam y i * phi i j (y i) (y j)) • (y j - y i)) := by
      change firstOrderRHS lam phi M t x i - firstOrderRHS lam phi M t y i = _
      simp only [firstOrderRHS_def, div_eq_mul_inv, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [smul_smul, smul_sub]; congr 2 <;> congr 1 <;> ring
    rw [hdiff_i, norm_smul, Real.norm_eq_abs]
    calc |1 / (N : ℝ)| * ‖∑ j : Fin N, M i j t • _‖
      _ ≤ 1 * ∑ j : Fin N, ‖M i j t‖ * ‖(lam x i * phi i j (x i) (x j)) • (x j - x i) -
          (lam y i * phi i j (y i) (y j)) • (y j - y i)‖ := by
          gcongr; · exact inv_natCast_le_one N
          · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul])
      _ ≤ ∑ j : Fin N, (Kij i j : ℝ) * ‖x - y‖ := by
          rw [one_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
          have hd := (hKij i j).dist_le_mul x hx y hy; rw [dist_eq_norm, dist_eq_norm] at hd
          exact (mul_le_mul_of_nonneg_right (hM.norm_le_one i j ht) (norm_nonneg _)).trans
            (by simpa using hd)
      _ ≤ (Lball : ℝ) * ‖x - y‖ := by
          rw [← Finset.sum_mul]; gcongr
          dsimp only [Lball]; push_cast
          exact Finset.single_le_sum (f := fun k : Fin N ↦ ∑ j : Fin N, (Kij k j : ℝ))
            (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ (Kij k j).coe_nonneg) (Finset.mem_univ i)
  refine ⟨Lball, fun n ↦ ⟨by positivity, IntegrableOn.of_bound measure_Icc_lt_top
    aestronglyMeasurable_const (2 * Lball) (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]),
    Eventually.of_forall fun _ ↦ by positivity, fun x ↦ ?_, ?_, ?_⟩⟩
  · refine aestronglyMeasurable_pi_of_forall fun i ↦ ?_
    have hg (j : Fin N) : AEStronglyMeasurable
        (fun t ↦ (M i j t * phi i j (ρ x i) (ρ x j)) • (ρ x j - ρ x i))
        (volume.restrict (Icc 0 ((n : ℝ) + 1))) :=
      (((integrableOn_of_isBoundedWeights hM i j le_rfl
        (b := (n : ℝ) + 1)).aestronglyMeasurable.mul_const _).smul_const _)
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hg j).const_smul
      (lam (ρ x) i / (N : ℝ))
  · have hρ0 : ρ 0 = 0 := by simp [ρ]
    have h0 : (fun t i ↦ firstOrderRHS lam phi M t (ρ 0) i) = fun _ ↦ (0 : E) := by
      funext t i
      have hzero : ∀ j : Fin N, (0 : E) j - (0 : E) i = 0 := fun _ ↦ sub_self (0 : Euc d)
      simp only [hρ0, firstOrderRHS_def, hzero, smul_zero, Finset.sum_const_zero]
      rfl
    rw [h0]; exact IntegrableOn.of_bound measure_Icc_lt_top aestronglyMeasurable_const 0
      (Eventually.of_forall fun _ ↦ by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    have hd := ((hLip_ball ht.1).comp_radialRetraction hR).dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat] at hd
    simpa [mul_comm] using hd

private lemma wp_firstOrder_in_ball {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    {x : ℝ → Fin N → Euc d} {x₀ : Fin N → Euc d}
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_ac : ∀ n : ℕ, AbsolutelyContinuousOnInterval x 0 ((n : ℝ) + 1))
    (hx_deriv : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 ((n : ℝ) + 1)),
      HasDerivAt x (fun i ↦ firstOrderRHS lam phi M t
        (TauCeti.radialRetraction (maxInitNorm x₀) (x t)) i) t)
    (hx0 : x 0 = x₀) :
    ∀ t ≥ 0, ‖x t‖ ≤ maxInitNorm x₀ := by
  let R := maxInitNorm x₀
  have hR : 0 ≤ R := maxInitNorm_nonneg x₀
  let ρ : (Fin N → Euc d) → Fin N → Euc d := TauCeti.radialRetraction R
  intro t ht; let n := ⌊t⌋₊; let b := (n : ℝ) + 1
  have hac (i : Fin N) : AbsolutelyContinuousOnInterval (fun s ↦ x s i) 0 b :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i).lipschitzWith
      |>.lipschitzOnWith.comp_absolutelyContinuousOnInterval (mapsTo_univ _ _) (hx_ac n)
  have hxc : ContinuousOn x (Icc 0 b) := hx_cont.mono Icc_subset_Ici_self
  have hρ_cont : ContinuousOn (fun s ↦ ρ (x s)) (Icc 0 b) :=
    (TauCeti.lipschitzWith_radialRetraction hR).continuous.comp_continuousOn hxc
  let α (s : ℝ) : ℝ := min 1 (R / ‖x s‖)
  have hα_meas : AEStronglyMeasurable α (volume.restrict (Icc 0 b)) :=
    ((measurable_const.min (measurable_const.div measurable_id)).comp_aemeasurable
      (hxc.norm.aestronglyMeasurable measurableSet_Icc).aemeasurable).aestronglyMeasurable
  let w (i j : Fin N) (s : ℝ) : ℝ :=
    ((lam (ρ (x s)) i / (N : ℝ)) * phi i j (ρ (x s) i) (ρ (x s) j)) * M i j s * α s
  have hw_int (i j : Fin N) : IntegrableOn (w i j) (Icc 0 b) := by
    have hc : ContinuousOn
        (fun s ↦ (lam (ρ (x s)) i / (N : ℝ)) * phi i j (ρ (x s) i) (ρ (x s) j)) (Icc 0 b) :=
      (((hW.continuous_lam i).comp_continuousOn hρ_cont).div_const _).mul
        ((hW.continuous_phi i j).comp_continuousOn
          (((continuous_apply i).comp_continuousOn hρ_cont).prodMk
            ((continuous_apply j).comp_continuousOn hρ_cont)))
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (((hc.aestronglyMeasurable measurableSet_Icc).mul
        (integrableOn_of_isBoundedWeights hM i j le_rfl).aestronglyMeasurable).mul hα_meas)
      (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hα0 : 0 ≤ α s := le_min zero_le_one (div_nonneg hR (norm_nonneg _))
    dsimp only [w]; rw [norm_mul, norm_mul, Real.norm_of_nonneg hα0]
    calc ‖(lam (ρ (x s)) i / (N : ℝ)) * phi i j (ρ (x s) i) (ρ (x s) j)‖ * ‖M i j s‖ * α s
      _ ≤ max C 0 * 1 * 1 := mul_le_mul (mul_le_mul ((hC s hs).trans (le_max_left C 0))
          (hM.norm_le_one i j hs.1) (norm_nonneg _) (by positivity)) (min_le_left 1 _) hα0
          (by positivity)
      _ = max C 0 := by ring
  have hw_nn : ∀ᵐ s ∂volume.restrict (Icc 0 b), ∀ i j, 0 ≤ w i j s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs i j
    have h1 := (hW.2.1 i (ρ (x s))).le; have h2 := hM.nonneg i j hs.1
    have h3 := (hW.2.2.2 i j (ρ (x s) i) (ρ (x s) j)).le
    have h4 : 0 ≤ α s := le_min zero_le_one (div_nonneg hR (norm_nonneg _))
    dsimp only [w]; positivity
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 b),
      ∀ i, HasDerivAt (fun τ ↦ x τ i) (∑ j : Fin N, w i j s • (x s j - x s i)) s := by
    filter_upwards [hx_deriv n] with s hs i
    refine ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ Euc d) i).hasFDerivAt.comp_hasDerivAt s hs).congr_deriv ?_
    change firstOrderRHS lam phi M s (ρ (x s)) i = _
    simp only [firstOrderRHS_def, Finset.smul_sum, smul_smul, w, α]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ρ (x s) j - ρ (x s) i = min 1 (R / ‖x s‖) • (x s j - x s i) from
      radialRetraction_sub_apply R (x s) i j, smul_smul]
    exact congrArg (· • _) (by ring)
  exact (pi_norm_le_iff_of_nonneg hR).mpr
    (cooperative_norm_bound (by positivity) hR hac hw_int hw_nn hderiv
      (by rw [hx0]; exact norm_le_maxInitNorm x₀) t ⟨ht, (Nat.lt_floor_add_one t).le⟩)

/-- Global Carathéodory existence and uniqueness on $[0, +\infty)$ for the first-order cooperative
system under `IsBoundedWeights M` and `IsNonlinearWeights lam phi`. -/
theorem existsUnique_firstOrderSol {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    (x₀ : Fin N → Euc d) :
    ∃ x : ℝ → Fin N → Euc d,
      IsFirstOrderSol lam phi M x ∧ x 0 = x₀ ∧
        ∀ y : ℝ → Fin N → Euc d, IsFirstOrderSol lam phi M y → y 0 = x₀ → EqOn y x (Ici 0) := by
  let E := Fin N → Euc d
  let R : ℝ := maxInitNorm x₀
  have hR : 0 ≤ R := maxInitNorm_nonneg x₀
  let ρ : E → E := TauCeti.radialRetraction R
  let FR : ℝ → E → E := fun t x i ↦ firstOrderRHS lam phi M t (ρ x) i
  obtain ⟨Lball, hCara⟩ := wp_firstOrder_cara hM hW hR
  obtain ⟨x, hx_cont, hx_ac, hx_deriv, hx_int, hx0, hx_uniq⟩ :=
    existsUnique_globalCaratheodorySol hCara x₀
  have hx_in_ball : ∀ t ≥ 0, ‖x t‖ ≤ R :=
    wp_firstOrder_in_ball hM hW hx_cont hx_ac hx_deriv hx0
  have hx_sol : IsFirstOrderSol lam phi M x := by
    refine (isFirstOrderSol_iff_integral hM hW.continuous_lam hW.continuous_phi x).mpr
      ⟨fun i ↦ (continuous_apply i).comp_continuousOn hx_cont, fun t ht i ↦ ?_⟩
    have h_f_int : IntervalIntegrable (fun s ↦ FR s (x s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (((hCara ⌊t⌋₊).integrableOn_comp
          (hx_cont.mono (Icc_subset_Ici_self : Icc 0 ((⌊t⌋₊ : ℝ) + 1) ⊆ Ici 0))).mono_set
          (Icc_subset_Icc_right (Nat.lt_floor_add_one t).le))
    have hproj := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ Euc d) i).intervalIntegral_comp_comm h_f_int
    have hval := congrFun (hx_int t ht) i
    rw [Pi.add_apply, ← hx0] at hval; rw [hval]; congr 1
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i)
      (∫ s in 0..t, FR s (x s)) = _
    rw [← hproj]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hρs : ρ (x s) = x s := TauCeti.radialRetraction_of_norm_le (hx_in_ball s hs.1)
    change firstOrderRHS lam phi M s (ρ (x s)) i = _; rw [hρs]
  refine ⟨x, hx_sol, hx0, fun y hy hy0 ↦ ?_⟩
  obtain ⟨hy_c_i, hy_int_i⟩ :=
    (isFirstOrderSol_iff_integral hM hW.continuous_lam hW.continuous_phi y).mp hy
  have hy_cont : ContinuousOn y (Ici 0) := continuousOn_pi.mpr hy_c_i
  have hy_in_ball : ∀ s ≥ 0, ‖y s‖ ≤ R := fun s hs ↦ by
    have hbox := hy.mem_initBallBox hM hW hs
    rw [hy0] at hbox; exact (pi_norm_le_iff_of_nonneg hR).mpr hbox
  refine hx_uniq y hy_cont fun t ht ↦ ?_
  funext i
  have h_f_int : IntervalIntegrable (fun s ↦ FR s (y s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (((hCara ⌊t⌋₊).integrableOn_comp
        (hy_cont.mono (Icc_subset_Ici_self : Icc 0 ((⌊t⌋₊ : ℝ) + 1) ⊆ Ici 0))).mono_set
        (Icc_subset_Icc_right (Nat.lt_floor_add_one t).le))
  have hproj := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ Euc d) i).intervalIntegral_comp_comm h_f_int
  change y t i = x₀ i + (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ Euc d) i) (∫ s in 0..t, FR s (y s))
  rw [← hproj, ← hy0, hy_int_i t ht i]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  have hρs : ρ (y s) = y s := TauCeti.radialRetraction_of_norm_le (hy_in_ball s hs.1)
  change firstOrderRHS lam phi M s (y s) i = firstOrderRHS lam phi M s (ρ (y s)) i; rw [hρs]

/-- Uniqueness on $[0, +\infty)$ for `IsFirstOrderSol` with matching initial data. -/
theorem eqOn_of_isFirstOrderSol {N d : ℕ}
    {lam : (Fin N → Euc d) → Fin N → ℝ} {phi : Fin N → Fin N → Euc d → Euc d → ℝ}
    {M : Fin N → Fin N → ℝ → ℝ} (hM : IsBoundedWeights M) (hW : IsNonlinearWeights lam phi)
    {x y : ℝ → Fin N → Euc d} (hx : IsFirstOrderSol lam phi M x)
    (hy : IsFirstOrderSol lam phi M y) (h0 : x 0 = y 0) : EqOn x y (Ici 0) := by
  obtain ⟨_, _, _, huniq⟩ := existsUnique_firstOrderSol hM hW (x 0)
  exact (huniq x hx rfl).trans (huniq y hy h0.symm).symm

/-- Global Carathéodory existence and uniqueness on $[0, +\infty)$ for the $1$-dimensional linear
cooperative system under local integrability of `M` on $[0, b]$ for every $b \ge 0$. -/
theorem existsUnique_linear1DSol {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : ∀ i j b, 0 ≤ b → IntegrableOn (M i j) (Icc 0 b)) (x₀ : Fin N → ℝ) :
    ∃ x : ℝ → Fin N → ℝ, IsLinear1DSol M x ∧ x 0 = x₀ ∧
      ∀ y : ℝ → Fin N → ℝ, IsLinear1DSol M y → y 0 = x₀ → EqOn y x (Ici 0) := by
  let E := Fin N → ℝ
  let F : ℝ → E → E := fun t x i ↦ linear1DRHS M t x i
  let k : ℝ → ℝ := fun t ↦ 2 * ∑ i : Fin N, ∑ j : Fin N, |M i j t|
  have hCara (n : ℕ) : ODE.IsCaratheodoryLipschitzOn F 0 ((n : ℝ) + 1) k := by
    let b := (n : ℝ) + 1
    have hb : 0 ≤ b := by positivity
    refine ⟨hb, Integrable.smul (2 : ℝ) (integrableOn_sum Finset.univ
      fun i _ ↦ integrableOn_sum Finset.univ fun j _ ↦ (hM i j b hb).norm),
      Eventually.of_forall fun _ ↦ by dsimp only [k]; positivity, fun x ↦ ?_, ?_, ?_⟩
    · refine aestronglyMeasurable_pi_of_forall fun i ↦ ?_
      let g : Fin N → ℝ → ℝ := fun j t ↦ M i j t * (x j - x i)
      have hg (j : Fin N) : AEStronglyMeasurable (g j) (volume.restrict (Icc 0 b)) :=
        (hM i j b hb).aestronglyMeasurable.mul_const _
      exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hg j).const_mul
        (1 / (N : ℝ))
    · have h0 : (fun t ↦ F t 0) = fun _ ↦ (0 : E) := by
        funext t i; change linear1DRHS M t 0 i = 0; simp [linear1DRHS_def]
      rw [h0]; exact IntegrableOn.of_bound measure_Icc_lt_top aestronglyMeasurable_const 0
        (Eventually.of_forall fun _ ↦ by simp)
    · refine Eventually.of_forall fun t x y ↦ ?_
      have hk_nn : 0 ≤ k t := by dsimp only [k]; positivity
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hk_nn (norm_nonneg _))).mpr fun i ↦ ?_
      have hdiff : (F t x - F t y) i =
          (1 / (N : ℝ)) * ∑ j : Fin N, M i j t * ((x j - y j) - (x i - y i)) := by
        change linear1DRHS M t x i - linear1DRHS M t y i = _
        simp only [linear1DRHS_def, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Real.norm_eq_abs, hdiff, abs_mul]
      calc |1 / (N : ℝ)| * |∑ j : Fin N, M i j t * ((x j - y j) - (x i - y i))|
        _ ≤ 1 * ∑ j : Fin N, |M i j t * ((x j - y j) - (x i - y i))| :=
            mul_le_mul (inv_natCast_le_one N) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
              zero_le_one
        _ ≤ ∑ j : Fin N, |M i j t| * (2 * ‖x - y‖) := by
            rw [one_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hj : |x j - y j| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) j
            have hi : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x - y) i
            exact (abs_sub _ _).trans (by linarith)
        _ = (2 * ∑ j : Fin N, |M i j t|) * ‖x - y‖ := by rw [← Finset.sum_mul]; ring
        _ ≤ k t * ‖x - y‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            dsimp only [k]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.single_le_sum (f := fun p : Fin N ↦ ∑ q : Fin N, |M p q t|)
              (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ abs_nonneg (M p q t)) (Finset.mem_univ i)
  obtain ⟨x, hx_cont, _, _, hx_int, hx0, hx_uniq⟩ := existsUnique_globalCaratheodorySol hCara x₀
  have hx_sol : IsLinear1DSol M x := by
    refine (isLinear1DSol_iff_integral hM x).mpr
      ⟨fun i ↦ (continuous_apply i).comp_continuousOn hx_cont, fun t ht i ↦ ?_⟩
    have h_f_int : IntervalIntegrable (fun s ↦ F s (x s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (((hCara ⌊t⌋₊).integrableOn_comp
          (hx_cont.mono (Icc_subset_Ici_self : Icc 0 ((⌊t⌋₊ : ℝ) + 1) ⊆ Ici 0))).mono_set
          (Icc_subset_Icc_right (Nat.lt_floor_add_one t).le))
    have hproj := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ ℝ) i).intervalIntegral_comp_comm h_f_int
    have hval := congrFun (hx_int t ht) i
    rw [Pi.add_apply, ← hx0] at hval; rw [hval]; congr 1; exact hproj.symm
  refine ⟨x, hx_sol, hx0, fun y hy hy0 ↦ ?_⟩
  obtain ⟨hy_c_i, hy_int_i⟩ := (isLinear1DSol_iff_integral hM y).mp hy
  have hy_cont : ContinuousOn y (Ici 0) := continuousOn_pi.mpr hy_c_i
  refine hx_uniq y hy_cont fun t ht ↦ ?_
  funext i
  have h_f_int : IntervalIntegrable (fun s ↦ F s (y s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (((hCara ⌊t⌋₊).integrableOn_comp
        (hy_cont.mono (Icc_subset_Ici_self : Icc 0 ((⌊t⌋₊ : ℝ) + 1) ⊆ Ici 0))).mono_set
        (Icc_subset_Icc_right (Nat.lt_floor_add_one t).le))
  have hproj := (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ ℝ) i).intervalIntegral_comp_comm h_f_int
  change y t i = x₀ i + (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin N ↦ ℝ) i) (∫ s in 0..t, F s (y s))
  rw [← hproj, ← hy0, hy_int_i t ht i]; rfl

/-- Uniqueness on $[0, +\infty)$ for `IsLinear1DSol` with matching initial data. -/
theorem eqOn_of_isLinear1DSol {N : ℕ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : ∀ i j b, 0 ≤ b → IntegrableOn (M i j) (Icc 0 b))
    {x y : ℝ → Fin N → ℝ} (hx : IsLinear1DSol M x) (hy : IsLinear1DSol M y) (h0 : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  obtain ⟨_, _, _, huniq⟩ := existsUnique_linear1DSol hM (x 0)
  exact (huniq x hx rfl).trans (huniq y hy h0.symm).symm

private lemma wp_secondOrder_cara {N d : ℕ} {phi : ℝ → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi) {Rv : ℝ} (hRv : 0 ≤ Rv) :
    ∃ Ltot : ℝ, ∀ n : ℕ, ODE.IsCaratheodoryLipschitzOn
      (fun t (z : (Fin N → Euc d) × (Fin N → Euc d)) ↦
        (z.2, fun i ↦ secondOrderVelRHS phi M t z.1 (TauCeti.radialRetraction Rv z.2) i))
      0 ((n : ℝ) + 1) (fun _ ↦ Ltot) := by
  let E := Fin N → Euc d
  let Z := E × E
  let ρv : E → E := TauCeti.radialRetraction Rv
  let GR : ℝ → Z → Z := fun t z ↦ (z.2, fun i ↦ secondOrderVelRHS phi M t z.1 (ρv z.2) i)
  obtain ⟨Kphi, hKphi⟩ := hphi.1
  have hphi0_pos : 0 < phi 0 := hphi.2.1 0 le_rfl
  have hterm_lip (i j : Fin N) : ∃ Kij : ℝ≥0,
      LipschitzOnWith Kij (fun z : Z ↦ phi ‖z.1 i - z.1 j‖ • (ρv z.2 j - ρv z.2 i)) univ := by
    have hp_lip : LipschitzOnWith (2 * Kphi) (fun z : Z ↦ phi ‖z.1 i - z.1 j‖) univ :=
      LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ by
        have hd := hKphi.dist_le_mul ‖z₁.1 i - z₁.1 j‖ (norm_nonneg _)
          ‖z₂.1 i - z₂.1 j‖ (norm_nonneg _)
        rw [Real.dist_eq, Real.dist_eq] at hd; rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat]
        have hsub : (z₁.1 i - z₁.1 j) - (z₂.1 i - z₂.1 j) =
            (z₁.1 i - z₂.1 i) - (z₁.1 j - z₂.1 j) := by abel
        have hz1 : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have hnd : |‖z₁.1 i - z₁.1 j‖ - ‖z₂.1 i - z₂.1 j‖| ≤ 2 * ‖z₁ - z₂‖ := by
          have h1 := abs_norm_sub_norm_le (z₁.1 i - z₁.1 j) (z₂.1 i - z₂.1 j)
          rw [hsub] at h1
          have hi : ‖z₁.1 i - z₂.1 i‖ ≤ ‖z₁ - z₂‖ :=
            (norm_le_pi_norm (z₁.1 - z₂.1) i).trans hz1
          have hj : ‖z₁.1 j - z₂.1 j‖ ≤ ‖z₁ - z₂‖ :=
            (norm_le_pi_norm (z₁.1 - z₂.1) j).trans hz1
          exact h1.trans ((norm_sub_le _ _).trans (by linarith))
        exact hd.trans ((mul_le_mul_of_nonneg_left hnd Kphi.coe_nonneg).trans_eq
          (by rw [dist_eq_norm]; ring))
    have hv_lip : LipschitzOnWith 4 (fun z : Z ↦ ρv z.2 j - ρv z.2 i) univ :=
      LipschitzOnWith.of_dist_le_mul fun z₁ _ z₂ _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]
        have hρ := (TauCeti.lipschitzWith_radialRetraction (E := E) hRv).dist_le_mul z₁.2 z₂.2
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat] at hρ
        have hz2 : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        calc ‖(ρv z₁.2 j - ρv z₁.2 i) - (ρv z₂.2 j - ρv z₂.2 i)‖
          _ = ‖(ρv z₁.2 j - ρv z₂.2 j) - (ρv z₁.2 i - ρv z₂.2 i)‖ := by abel_nf
          _ ≤ ‖ρv z₁.2 j - ρv z₂.2 j‖ + ‖ρv z₁.2 i - ρv z₂.2 i‖ := norm_sub_le _ _
          _ ≤ ‖ρv z₁.2 - ρv z₂.2‖ + ‖ρv z₁.2 - ρv z₂.2‖ :=
              add_le_add (norm_le_pi_norm (ρv z₁.2 - ρv z₂.2) j)
                (norm_le_pi_norm (ρv z₁.2 - ρv z₂.2) i)
          _ ≤ 4 * ‖z₁ - z₂‖ := by linarith
    refine ⟨_, lipschitzOnWith_smul_of_bounded (Bg := 2 * Rv) hphi0_pos.le (by positivity) hp_lip
      hv_lip (fun z _ ↦ by
        rw [Real.norm_of_nonneg (hphi.2.1 _ (norm_nonneg _)).le]
        exact hphi.phi_le_zero_val (norm_nonneg _)) ?_⟩
    intro z _
    have hb : ‖ρv z.2‖ ≤ Rv := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        TauCeti.radialRetraction_mem_closedBall hRv z.2
    exact (norm_sub_le _ _).trans (by
      linarith [norm_le_pi_norm (ρv z.2) j, norm_le_pi_norm (ρv z.2) i])
  choose Kij hKij using hterm_lip
  let Ltot : ℝ := 1 + ∑ i : Fin N, ∑ j : Fin N, (Kij i j : ℝ)
  have hLtot_nn : 0 ≤ Ltot := add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (Kij i j).coe_nonneg)
  refine ⟨Ltot, fun n ↦ ⟨by positivity, IntegrableOn.of_bound measure_Icc_lt_top
    aestronglyMeasurable_const Ltot
    (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg hLtot_nn]),
    Eventually.of_forall fun _ ↦ hLtot_nn, fun z ↦ ?_, ?_, ?_⟩⟩
  · refine aestronglyMeasurable_const.prodMk (aestronglyMeasurable_pi_of_forall fun i ↦ ?_)
    have hg (j : Fin N) : AEStronglyMeasurable
        (fun t ↦ (M i j t * phi ‖z.1 i - z.1 j‖) • (ρv z.2 j - ρv z.2 i))
        (volume.restrict (Icc 0 ((n : ℝ) + 1))) :=
      (((integrableOn_of_isBoundedWeights hM i j le_rfl
        (b := (n : ℝ) + 1)).aestronglyMeasurable.mul_const _).smul_const _)
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hg j).const_smul
      (1 / (N : ℝ))
  · have hρ0 : ρv 0 = 0 := by simp [ρv]
    have h0 : (fun t ↦ GR t 0) = fun _ ↦ (0 : Z) := by
      funext t; refine Prod.ext rfl (funext fun i ↦ ?_)
      change secondOrderVelRHS phi M t (0 : E) (ρv 0) i = 0
      have hzero : ∀ j : Fin N, (0 : E) j - (0 : E) i = 0 := fun _ ↦ sub_self (0 : Euc d)
      simp only [hρ0, secondOrderVelRHS_def, hzero, smul_zero, Finset.sum_const_zero]
    rw [h0]; exact IntegrableOn.of_bound measure_Icc_lt_top aestronglyMeasurable_const 0
      (Eventually.of_forall fun _ ↦ by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z₁ z₂
    rw [Prod.norm_def]; refine max_le ?_ ?_
    · calc ‖z₁.2 - z₂.2‖ ≤ 1 * ‖z₁ - z₂‖ := by rw [one_mul, Prod.norm_def]; exact le_max_right _ _
        _ ≤ Ltot * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
              Finset.sum_nonneg fun j _ ↦ (Kij i j).coe_nonneg)) (norm_nonneg _)
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hLtot_nn (norm_nonneg _))).mpr fun i ↦ ?_
      have hdiff_i : (GR t z₁ - GR t z₂).2 i = (1 / (N : ℝ)) • ∑ j : Fin N, M i j t •
          (phi ‖z₁.1 i - z₁.1 j‖ • (ρv z₁.2 j - ρv z₁.2 i) -
            phi ‖z₂.1 i - z₂.1 j‖ • (ρv z₂.2 j - ρv z₂.2 i)) := by
        change secondOrderVelRHS phi M t z₁.1 (ρv z₁.2) i -
          secondOrderVelRHS phi M t z₂.1 (ρv z₂.2) i = _
        simp only [secondOrderVelRHS_def, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_sub,
          smul_smul]
      rw [hdiff_i, norm_smul, Real.norm_eq_abs]
      calc |1 / (N : ℝ)| * ‖∑ j : Fin N, M i j t • _‖
        _ ≤ 1 * ∑ j : Fin N, ‖M i j t‖ * ‖phi ‖z₁.1 i - z₁.1 j‖ • (ρv z₁.2 j - ρv z₁.2 i) -
            phi ‖z₂.1 i - z₂.1 j‖ • (ρv z₂.2 j - ρv z₂.2 i)‖ := by
            gcongr; · exact inv_natCast_le_one N
            · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul])
        _ ≤ ∑ j : Fin N, (Kij i j : ℝ) * ‖z₁ - z₂‖ := by
            rw [one_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
            have hd := (hKij i j).dist_le_mul z₁ trivial z₂ trivial
            rw [dist_eq_norm, dist_eq_norm] at hd
            exact (mul_le_mul_of_nonneg_right (hM.norm_le_one i j ht.1) (norm_nonneg _)).trans
              (by simpa using hd)
        _ ≤ Ltot * ‖z₁ - z₂‖ := by
            rw [← Finset.sum_mul]; gcongr
            exact (Finset.single_le_sum (f := fun k : Fin N ↦ ∑ j : Fin N, (Kij k j : ℝ))
              (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ (Kij k j).coe_nonneg)
              (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

private lemma wp_secondOrder_vel_in_ball {N d : ℕ} {phi : ℝ → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    {z : ℝ → (Fin N → Euc d) × (Fin N → Euc d)} {v₀ : Fin N → Euc d}
    (hz_cont : ContinuousOn z (Ici 0))
    (hz_ac : ∀ n : ℕ, AbsolutelyContinuousOnInterval z 0 ((n : ℝ) + 1))
    (hz_deriv : ∀ n : ℕ, ∀ᵐ t ∂volume.restrict (Icc 0 ((n : ℝ) + 1)),
      HasDerivAt z ((z t).2, fun i ↦
        secondOrderVelRHS phi M t (z t).1
          (TauCeti.radialRetraction (maxInitNorm v₀) (z t).2) i) t)
    (hv0 : (z 0).2 = v₀) :
    ∀ t ≥ 0, ‖(z t).2‖ ≤ maxInitNorm v₀ := by
  let E := Fin N → Euc d
  let Z := E × E
  let Rv := maxInitNorm v₀
  have hRv : 0 ≤ Rv := maxInitNorm_nonneg v₀
  let ρv : E → E := TauCeti.radialRetraction Rv
  let x : ℝ → E := fun t ↦ (z t).1
  let v : ℝ → E := fun t ↦ (z t).2
  intro t ht; let n := ⌊t⌋₊; let b := (n : ℝ) + 1
  have hac_v (i : Fin N) : AbsolutelyContinuousOnInterval (fun s ↦ v s i) 0 b := by
    let Lproj : Z →L[ℝ] Euc d :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i).comp
        (ContinuousLinearMap.snd ℝ E E)
    exact Lproj.lipschitzWith.lipschitzOnWith.comp_absolutelyContinuousOnInterval
      (mapsTo_univ _ _) (hz_ac n)
  have hzc : ContinuousOn z (Icc 0 b) := hz_cont.mono Icc_subset_Ici_self
  let α (s : ℝ) : ℝ := min 1 (Rv / ‖v s‖)
  have hα_meas : AEStronglyMeasurable α (volume.restrict (Icc 0 b)) :=
    ((measurable_const.min (measurable_const.div measurable_id)).comp_aemeasurable
      (((continuous_snd.comp_continuousOn hzc).norm).aestronglyMeasurable
        measurableSet_Icc).aemeasurable).aestronglyMeasurable
  let w (i j : Fin N) (s : ℝ) : ℝ := ((1 / (N : ℝ)) * phi ‖x s i - x s j‖) * M i j s * α s
  have hw_int (i j : Fin N) : IntegrableOn (w i j) (Icc 0 b) := by
    have hc : ContinuousOn (fun s ↦ (1 / (N : ℝ)) * phi ‖x s i - x s j‖) (Icc 0 b) :=
      continuousOn_const.mul (hphi.continuousOn.comp
        ((((continuous_apply i).comp continuous_fst).comp_continuousOn hzc).sub
          (((continuous_apply j).comp continuous_fst).comp_continuousOn hzc)).norm
        fun _ _ ↦ norm_nonneg _)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (((hc.aestronglyMeasurable measurableSet_Icc).mul
        (integrableOn_of_isBoundedWeights hM i j le_rfl).aestronglyMeasurable).mul hα_meas)
      (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hα0 : 0 ≤ α s := le_min zero_le_one (div_nonneg hRv (norm_nonneg _))
    dsimp only [w]; rw [norm_mul, norm_mul, Real.norm_of_nonneg hα0]
    calc ‖(1 / (N : ℝ)) * phi ‖x s i - x s j‖‖ * ‖M i j s‖ * α s
      _ ≤ max C 0 * 1 * 1 := mul_le_mul (mul_le_mul ((hC s hs).trans (le_max_left C 0))
          (hM.norm_le_one i j hs.1) (norm_nonneg _) (by positivity)) (min_le_left 1 _) hα0
          (by positivity)
      _ = max C 0 := by ring
  have hw_nn : ∀ᵐ s ∂volume.restrict (Icc 0 b), ∀ i j, 0 ≤ w i j s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs i j
    have h1 := hM.nonneg i j hs.1
    have h2 := (hphi.2.1 ‖x s i - x s j‖ (norm_nonneg _)).le
    have h3 : 0 ≤ α s := le_min zero_le_one (div_nonneg hRv (norm_nonneg _))
    dsimp only [w]; positivity
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc 0 b),
      ∀ i, HasDerivAt (fun τ ↦ v τ i) (∑ j : Fin N, w i j s • (v s j - v s i)) s := by
    filter_upwards [hz_deriv n] with s hs i
    let Lproj : Z →L[ℝ] Euc d :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i).comp
        (ContinuousLinearMap.snd ℝ E E)
    refine (Lproj.hasFDerivAt.comp_hasDerivAt s hs).congr_deriv ?_
    change secondOrderVelRHS phi M s (x s) (ρv (v s)) i = _
    simp only [secondOrderVelRHS_def, Finset.smul_sum, smul_smul, w, α]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ρv (v s) j - ρv (v s) i = min 1 (Rv / ‖v s‖) • (v s j - v s i) from
      radialRetraction_sub_apply Rv (v s) i j, smul_smul]
    exact congrArg (· • _) (by ring)
  exact (pi_norm_le_iff_of_nonneg hRv).mpr
    (cooperative_norm_bound (by positivity) hRv hac_v hw_int hw_nn hderiv
      (by rw [show v 0 = v₀ from hv0]; exact norm_le_maxInitNorm v₀)
      t ⟨ht, (Nat.lt_floor_add_one t).le⟩)

/-- Global Carathéodory existence and uniqueness on $[0, +\infty)$ for the second-order
Cucker–Smale system under `IsBoundedWeights M` and `IsCuckerSmaleKernel phi`. -/
theorem existsUnique_secondOrderSol {N d : ℕ} {phi : ℝ → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi) (x₀ v₀ : Fin N → Euc d) :
    ∃ x v : ℝ → Fin N → Euc d,
      IsSecondOrderSol phi M x v ∧ x 0 = x₀ ∧ v 0 = v₀ ∧
        ∀ x' v' : ℝ → Fin N → Euc d, IsSecondOrderSol phi M x' v' → x' 0 = x₀ → v' 0 = v₀ →
          EqOn x' x (Ici 0) ∧ EqOn v' v (Ici 0) := by
  let E := Fin N → Euc d
  let Z := E × E
  let Rv : ℝ := maxInitNorm v₀
  have hRv : 0 ≤ Rv := maxInitNorm_nonneg v₀
  let ρv : E → E := TauCeti.radialRetraction Rv
  let GR : ℝ → Z → Z := fun t z ↦ (z.2, fun i ↦ secondOrderVelRHS phi M t z.1 (ρv z.2) i)
  obtain ⟨Ltot, hCara⟩ := wp_secondOrder_cara hM hphi hRv (d := d)
  obtain ⟨z, hz_cont, hz_ac, hz_deriv, hz_int, hz0, hz_uniq⟩ :=
    existsUnique_globalCaratheodorySol hCara (x₀, v₀)
  let x : ℝ → E := fun t ↦ (z t).1
  let v : ℝ → E := fun t ↦ (z t).2
  have hx0 : x 0 = x₀ := congrArg Prod.fst hz0
  have hv0 : v 0 = v₀ := congrArg Prod.snd hz0
  have hv_in_ball : ∀ t ≥ 0, ‖v t‖ ≤ Rv :=
    wp_secondOrder_vel_in_ball hM hphi hz_cont hz_ac hz_deriv hv0
  have hsol : IsSecondOrderSol phi M x v := by
    refine (isSecondOrderSol_iff_integral hM hphi.continuousOn x v).mpr
      ⟨fun i ↦ ⟨((continuous_apply i).comp continuous_fst).comp_continuousOn hz_cont,
        ((continuous_apply i).comp continuous_snd).comp_continuousOn hz_cont⟩, fun t ht i ↦ ?_⟩
    have h_f_int : IntervalIntegrable (fun s ↦ GR s (z s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (((hCara ⌊t⌋₊).integrableOn_comp
          (hz_cont.mono (Icc_subset_Ici_self : Icc 0 ((⌊t⌋₊ : ℝ) + 1) ⊆ Ici 0))).mono_set
          (Icc_subset_Icc_right (Nat.lt_floor_add_one t).le))
    let Lx : Z →L[ℝ] Euc d :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i).comp
        (ContinuousLinearMap.fst ℝ E E)
    let Lv : Z →L[ℝ] Euc d :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i).comp
        (ContinuousLinearMap.snd ℝ E E)
    have hzx : x t i = x 0 i + ∫ s in 0..t, v s i := by
      have h1 := congrArg Lx (hz_int t ht)
      rw [map_add, ← Lx.intervalIntegral_comp_comm h_f_int] at h1
      change x t i = x₀ i + ∫ s in 0..t, v s i at h1; rwa [hx0]
    refine ⟨hzx, ?_⟩
    have hzv := congrArg Lv (hz_int t ht)
    rw [map_add, ← Lv.intervalIntegral_comp_comm h_f_int] at hzv
    change v t i = v₀ i + ∫ s in 0..t, secondOrderVelRHS phi M s (x s) (ρv (v s)) i at hzv
    rw [hv0, hzv]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    have hρs : ρv (v s) = v s := TauCeti.radialRetraction_of_norm_le (hv_in_ball s hs.1)
    change secondOrderVelRHS phi M s (x s) (ρv (v s)) i = _
    rw [hρs]
  refine ⟨x, v, hsol, hx0, hv0, fun x' v' hsol' hx0' hv0' ↦ ?_⟩
  obtain ⟨hcont', hint'⟩ :=
    (isSecondOrderSol_iff_integral hM hphi.continuousOn x' v').mp hsol'
  let z' : ℝ → Z := fun s ↦ (x' s, v' s)
  have hz'_cont : ContinuousOn z' (Ici 0) :=
    (continuousOn_pi.mpr fun i ↦ (hcont' i).1).prodMk (continuousOn_pi.mpr fun i ↦ (hcont' i).2)
  have hv'_in_ball : ∀ s ≥ 0, ‖v' s‖ ≤ Rv := fun s hs ↦ by
    have hsub := hsol'.velSupportHull_subset hM hphi le_rfl hs
    refine (pi_norm_le_iff_of_nonneg hRv).mpr fun i ↦ ?_
    have hball : supportHull (v' 0) ⊆ Metric.closedBall 0 Rv := by
      refine convexHull_min ?_ (convex_closedBall 0 Rv)
      rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, hv0']
      exact norm_le_maxInitNorm v₀ j
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hball (hsub (mem_supportHull_self (v' s) i))
  have h_eq_z : EqOn z' z (Ici 0) := by
    refine hz_uniq z' hz'_cont fun t ht ↦ ?_
    have h_f_int : IntervalIntegrable (fun s ↦ GR s (z' s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (((hCara ⌊t⌋₊).integrableOn_comp
          (hz'_cont.mono (Icc_subset_Ici_self : Icc 0 ((⌊t⌋₊ : ℝ) + 1) ⊆ Ici 0))).mono_set
          (Icc_subset_Icc_right (Nat.lt_floor_add_one t).le))
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · let Lx : Z →L[ℝ] Euc d :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i).comp
          (ContinuousLinearMap.fst ℝ E E)
      have hpx := Lx.intervalIntegral_comp_comm h_f_int
      change x' t i = x₀ i + Lx (∫ s in 0..t, GR s (z' s))
      rw [← hpx, ← hx0', (hint' t ht i).1]; rfl
    · let Lv : Z →L[ℝ] Euc d :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Euc d) i).comp
          (ContinuousLinearMap.snd ℝ E E)
      have hpv := Lv.intervalIntegral_comp_comm h_f_int
      change v' t i = v₀ i + Lv (∫ s in 0..t, GR s (z' s))
      rw [← hpv, ← hv0', (hint' t ht i).2]; congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      have hρs : ρv (v' s) = v' s := TauCeti.radialRetraction_of_norm_le (hv'_in_ball s hs.1)
      change secondOrderVelRHS phi M s (x' s) (v' s) i =
        secondOrderVelRHS phi M s (x' s) (ρv (v' s)) i
      rw [hρs]
  exact ⟨fun t ht ↦ congrArg Prod.fst (h_eq_z ht), fun t ht ↦ congrArg Prod.snd (h_eq_z ht)⟩

/-- Uniqueness on $[0, +\infty)$ for `IsSecondOrderSol` with matching initial data. -/
theorem eqOn_of_isSecondOrderSol {N d : ℕ} {phi : ℝ → ℝ} {M : Fin N → Fin N → ℝ → ℝ}
    (hM : IsBoundedWeights M) (hphi : IsCuckerSmaleKernel phi)
    {x₁ v₁ x₂ v₂ : ℝ → Fin N → Euc d}
    (h₁ : IsSecondOrderSol phi M x₁ v₁) (h₂ : IsSecondOrderSol phi M x₂ v₂)
    (hx0 : x₁ 0 = x₂ 0) (hv0 : v₁ 0 = v₂ 0) :
    EqOn x₁ x₂ (Ici 0) ∧ EqOn v₁ v₂ (Ici 0) := by
  obtain ⟨_, _, _, _, _, huniq⟩ := existsUnique_secondOrderSol hM hphi (x₁ 0) (v₁ 0)
  obtain ⟨hx₁, hv₁⟩ := huniq x₁ v₁ h₁ rfl rfl
  obtain ⟨hx₂, hv₂⟩ := huniq x₂ v₂ h₂ hx0.symm hv0.symm
  exact ⟨hx₁.trans hx₂.symm, hv₁.trans hv₂.symm⟩

end GlobalWellPosedness

end Papers.arxiv_2510_11334
