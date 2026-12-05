module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Laplace Mermoud, "Attraction of the
   core and the cohesion flow", arXiv:2507.02918, https://arxiv.org/abs/2507.02918v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02918.LyapunovAttractor

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Papers.arxiv_2507_02918.LocallyLipschitzLyapunov
import TauCeti.Analysis.Calculus.Gradient


/-!
# Converse Lyapunov Theorem and Global Attractor Equivalence

This module completes the proof of the converse Lyapunov theorem (necessity direction of the
Lyapunov characterization of global attractors) from Appendix C of `arXiv:2507.02918v1`
("Attraction of the core and the cohesion flow" by Dylan Laplace Mermoud):

- **Smooth partition-of-unity gluing on $M^c$**: covering $M^c$ by countably many open balls
  $B(x_n, R_n)$ with $\overline{B}(x_n, 4R_n) \subseteq M^c$, constructing a telescopic smooth
  partition of unity $\{\psi_n\}_{n \in \mathbb{N}}$, and blending local bump-convolved
  approximations $g_n$ of the locally Lipschitz Lyapunov function $W$ yields a function
  $V_0 \in C^1(M^c, \mathbb{R})$ comparable to $W$ with strictly negative Lie derivative on $M^c$.
- **Flat-at-zero $C^1(H, \mathbb{R})$ rescaling across $\partial M$**: integrating a dyadic
  `Real.smoothTransition` series calibrated to dyadic annulus bounds on $\lVert D V_0 \rVert$
  yields a $C^1(H, \mathbb{R})$ strictly increasing rescaling $h$ with $h'(0) = 0$ and linear
  growth at infinity, making $V = h \circ V_0$ a globally defined $C^1(H, \mathbb{R})$ uniformly
  unbounded strict Lyapunov function (`exists_strictLyapunov_of_isGlobalAttractor`).
- **Full global attractor equivalence**: combines necessity with
  `isGlobalAttractor_of_isStrictLyapunov` to obtain `isGlobalAttractor_iff_exists_strictLyapunov`
  and its specialization `isGlobalAttractor_cohesionFlow_iff_exists_strictLyapunov` to the cohesion
  flow on `Preimputation N`.

## Main declarations

- `exists_strictLyapunov_of_isGlobalAttractor`: Converse Lyapunov theorem for a globally Lipschitz
  vector field at a compact invariant global attractor on a finite-dimensional real inner product
  space.
- `isGlobalAttractor_iff_exists_strictLyapunov`: full characterization of compact invariant global
  attractors via $C^1$ uniformly unbounded strict Lyapunov functions.
- `isGlobalAttractor_cohesionFlow_iff_exists_strictLyapunov`: specialization to the cohesion
  vector field `cohesionField v` and `cohesionFlow v`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2507.02918v1`):
- Appendix C: `\label{th: characterization-global-attractor}`
  (necessity direction $\Rightarrow$ and full equivalence).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Metric MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace Gradient NNReal ContDiff Convolution

namespace Papers.arxiv_2507_02918

section SmoothGlueAndRescale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma smooth_lyapunov_on_compl [FiniteDimensional ℝ H]
    {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    {M : Set H} (hM_attr : IsGlobalAttractor (TauCeti.flowOfLipschitz f hf) M)
    (hMc_ne : (Mᶜ).Nonempty) :
    ∃ (V₀ W : H → ℝ),
      ContDiffOn ℝ 1 V₀ Mᶜ ∧
      Continuous W ∧
      (∀ x₀ : H, ∀ R : ℝ, ∃ L : ℝ, 1 ≤ L ∧
        ∀ y ∈ Metric.closedBall x₀ R, ∀ z ∈ Metric.closedBall x₀ R,
          |W y - W z| ≤ L * dist y z) ∧
      (∀ y ∈ M, W y = 0) ∧
      (∀ x ∉ M, 0 < W x) ∧
      (∀ α > 0, ∃ R > 0, ∀ x : H, R ≤ ‖x‖ → α ≤ W x) ∧
      (∀ y ∈ M, V₀ y = 0) ∧
      (∀ x ∉ M, (1 / 2 : ℝ) * W x ≤ V₀ x ∧ V₀ x ≤ (3 / 2 : ℝ) * W x) ∧
      (∀ x ∉ M, ⟪∇ V₀ x, f x⟫_ℝ < 0) := by
  classical
  borelize H
  set Φ := TauCeti.flowOfLipschitz f hf
  have hM_ne : M.Nonempty := hM_attr.1.1
  have hM_comp : IsCompact M := hM_attr.1.2.1
  obtain ⟨W, c_seq, k_min, s₀, hs₀_pos, hW_cont, hW_lip_any, hW_zero, hW_pos, hW_unb,
    hc_pos, _, hdecay⟩ := exists_locallyLipschitz_lyapunov hf hM_attr
  let R_of : H → ℝ := fun x ↦ (1 / 16 : ℝ) * Metric.infDist x M
  have hR_of_pos : ∀ x ∈ Mᶜ, 0 < R_of x := fun x hx ↦ by
    obtain ⟨y, hyM, hyd⟩ := hM_comp.exists_infDist_eq_dist hM_ne x
    have hne : x ≠ y := fun h ↦ hx (h ▸ hyM)
    have hpos : 0 < Metric.infDist x M := hyd ▸ dist_pos.mpr hne
    positivity
  have hball4_sub : ∀ x ∈ Mᶜ, Metric.closedBall x (4 * R_of x) ⊆ Mᶜ := by
    intro x hx z hz hzM
    have hinf_pos : 0 < Metric.infDist x M := by
      have hR := hR_of_pos x hx
      dsimp [R_of] at hR
      linarith
    have hinf_le : Metric.infDist x M ≤ dist x z := Metric.infDist_le_dist_of_mem hzM
    rw [Metric.mem_closedBall, dist_comm] at hz
    have h4 : 4 * R_of x = (1 / 4 : ℝ) * Metric.infDist x M := by
      dsimp [R_of]
      ring
    linarith
  have hunion_eq : (⋃ x ∈ Mᶜ, Metric.ball x (R_of x)) = Mᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
      have hR := hR_of_pos x hx
      exact hball4_sub x hx (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.ball_subset_closedBall hzx))
    · intro z hz
      exact Set.mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (hR_of_pos z hz)⟩
  obtain ⟨T, hTMc, hTcount, hTunion⟩ := TopologicalSpace.isOpen_biUnion_countable
    Mᶜ (fun x ↦ Metric.ball x (R_of x)) (fun _ _ ↦ Metric.isOpen_ball)
  have hTcov : (⋃ x ∈ T, Metric.ball x (R_of x)) = Mᶜ := hTunion.trans hunion_eq
  have hTne : T.Nonempty := by
    by_contra hTe
    rw [Set.not_nonempty_iff_eq_empty] at hTe
    simp only [hTe, Set.mem_empty_iff_false, Set.iUnion_of_empty, Set.iUnion_empty] at hTcov
    exact hMc_ne.ne_empty hTcov.symm
  obtain ⟨x_seq, hx_seq⟩ := hTcount.exists_eq_range hTne
  have hx_mem : ∀ n : ℕ, x_seq n ∈ Mᶜ := fun n ↦
    hTMc (hx_seq ▸ Set.mem_range_self n)
  let R_seq : ℕ → ℝ := fun n ↦ R_of (x_seq n)
  have hR_pos : ∀ n : ℕ, 0 < R_seq n := fun n ↦ hR_of_pos (x_seq n) (hx_mem n)
  have hcov_nat : (⋃ n : ℕ, Metric.ball (x_seq n) (R_seq n)) = Mᶜ := by
    rw [← hTcov, hx_seq, Set.biUnion_range]
  let χ : (n : ℕ) → ContDiffBump (x_seq n) := fun n ↦
    ⟨R_seq n, 2 * R_seq n, hR_pos n, by linarith [hR_pos n]⟩
  let ψ : ℕ → H → ℝ := fun n x ↦
    (χ n : H → ℝ) x * ∏ j ∈ Finset.range n, (1 - (χ j : H → ℝ) x)
  have hψ_nonneg : ∀ n : ℕ, ∀ x : H, 0 ≤ ψ n x := fun n x ↦
    mul_nonneg (χ n).nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (χ j).le_one)
  have hψ_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (ψ n) := fun n ↦ by
    refine (χ n).contDiff.mul ?_
    induction n with
    | zero => simp [contDiff_const]
    | succ n ih =>
        simp only [Finset.prod_range_succ]
        exact ih.mul (contDiff_const.sub (χ n).contDiff)
  have hψ_sum_eq : ∀ N : ℕ, ∀ x : H,
      ∑ n ∈ Finset.range N, ψ n x = 1 - ∏ j ∈ Finset.range N, (1 - (χ j : H → ℝ) x) := by
    intro N x
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]
        dsimp [ψ]
        ring
  have hψ_zero_of_notMem : ∀ n : ℕ, ∀ x : H,
      x ∉ Metric.ball (x_seq n) (2 * R_seq n) → ψ n x = 0 := by
    intro n x hx
    have hχ0 : (χ n : H → ℝ) x = 0 := by
      by_contra hne
      have hsupp : x ∈ Function.support (χ n : H → ℝ) := Function.mem_support.mpr hne
      rw [(χ n).support_eq] at hsupp
      exact hx hsupp
    simp [ψ, hχ0]
  have hψ_grad_zero : ∀ n : ℕ, ∀ x : H,
      x ∉ Metric.closedBall (x_seq n) (2 * R_seq n) → ∇ (ψ n) x = 0 := by
    intro n x hx
    have hev : ψ n =ᶠ[𝓝 x] (fun _ : H ↦ (0 : ℝ)) := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact hψ_zero_of_notMem n y fun hb ↦ hy (Metric.ball_subset_closedBall hb)
    have hf0 : fderiv ℝ (ψ n) x = 0 := by
      rw [hev.fderiv_eq]
      simp
    rw [gradient, hf0, map_zero]
  have hψ_trunc : ∀ k : ℕ, ∀ y ∈ Metric.ball (x_seq k) (R_seq k),
      (∀ n : ℕ, k < n → ψ n y = 0) ∧ ∑ n ∈ Finset.range (k + 1), ψ n y = 1 := by
    intro k y hy
    have hχ1 : (χ k : H → ℝ) y = 1 :=
      (χ k).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    refine ⟨fun n hkn ↦ ?_, ?_⟩
    · have hprod0 : (∏ j ∈ Finset.range n, (1 - (χ j : H → ℝ) y)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hkn) (by simp [hχ1])
      simp [ψ, hprod0]
    · rw [hψ_sum_eq]
      have hprod0 : (∏ j ∈ Finset.range (k + 1), (1 - (χ j : H → ℝ) y)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_succ_self k)) (by simp [hχ1])
      linarith
  have hM_subcover : ∀ n : ℕ, ∃ M_val : ℕ,
      ∀ z ∈ Metric.closedBall (x_seq n) (2 * R_seq n),
        ∃ j ≤ M_val, z ∈ Metric.ball (x_seq j) (R_seq j) := by
    intro n
    have hsub : Metric.closedBall (x_seq n) (2 * R_seq n) ⊆
        ⋃ j : ℕ, Metric.ball (x_seq j) (R_seq j) := by
      rw [hcov_nat]
      exact (Metric.closedBall_subset_closedBall (by linarith [hR_pos n])).trans
        (hball4_sub (x_seq n) (hx_mem n))
    obtain ⟨s, hs⟩ := (isCompact_closedBall (x_seq n) (2 * R_seq n)).elim_finite_subcover
      (fun j ↦ Metric.ball (x_seq j) (R_seq j)) (fun _ ↦ Metric.isOpen_ball) hsub
    refine ⟨s.sup id, fun z hz ↦ ?_⟩
    obtain ⟨j, hj_mem, hj_ball⟩ := Set.mem_iUnion₂.mp (hs hz)
    exact ⟨j, Finset.le_sup (f := id) hj_mem, hj_ball⟩
  choose M_n hM_n using hM_subcover
  have hL_ex : ∀ n : ℕ, ∃ L : ℝ, 1 ≤ L ∧
      ∀ y ∈ Metric.closedBall (x_seq n) (4 * R_seq n),
      ∀ z ∈ Metric.closedBall (x_seq n) (4 * R_seq n),
        |W y - W z| ≤ L * dist y z := fun n ↦
    hW_lip_any (x_seq n) (4 * R_seq n)
  choose L_n hL_ge hL_lip using hL_ex
  have hD_ex : ∀ n : ℕ, ∃ D : ℝ, 1 ≤ D ∧
      ∀ z ∈ Metric.closedBall (x_seq n) (2 * R_seq n),
        ‖∇ (ψ n) z‖ * ‖f z‖ ≤ D := by
    intro n
    have hgrad_cont : Continuous (fun z : H ↦ ∇ (ψ n) z) :=
      (InnerProductSpace.toDual ℝ H).symm.continuous.comp
        ((contDiff_one_iff_fderiv.mp ((hψ_smooth n).of_le (WithTop.coe_le_coe.mpr le_top))).2)
    have hcont : Continuous (fun z : H ↦ ‖∇ (ψ n) z‖ * ‖f z‖) :=
      hgrad_cont.norm.mul hf.continuous.norm
    obtain ⟨z_max, _, hz_max⟩ :=
      (isCompact_closedBall (x_seq n) (2 * R_seq n)).exists_isMaxOn
        ⟨x_seq n, Metric.mem_closedBall_self (by have := hR_pos n; positivity)⟩ hcont.continuousOn
    refine ⟨max 1 (‖∇ (ψ n) z_max‖ * ‖f z_max‖), le_max_left _ _, fun z hz ↦ ?_⟩
    exact (hz_max hz).trans (le_max_right _ _)
  choose D_n hD_ge hD_le using hD_ex
  have hw_ex : ∀ n : ℕ, ∃ w : ℝ, 0 < w ∧
      ∀ z ∈ Metric.closedBall (x_seq n) (2 * R_seq n), w ≤ W z := by
    intro n
    obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
      (isCompact_closedBall (x_seq n) (2 * R_seq n)).exists_isMinOn
        ⟨x_seq n, Metric.mem_closedBall_self (by have := hR_pos n; positivity)⟩
        hW_cont.continuousOn
    have hz_min_Mc : z_min ∈ Mᶜ :=
      hball4_sub (x_seq n) (hx_mem n)
        (Metric.closedBall_subset_closedBall (by linarith [hR_pos n]) hz_min_mem)
    exact ⟨W z_min, hW_pos z_min hz_min_Mc, fun z hz ↦ hz_min_le hz⟩
  choose w_n hw_pos hw_le using hw_ex
  let c₀_seq : ℕ → ℝ := fun n ↦ c_seq (k_min (x_seq n))
  have hc₀_pos : ∀ n : ℕ, 0 < c₀_seq n := fun n ↦ hc_pos _
  let c_star : ℕ → ℝ := fun n ↦
    Finset.inf' (Finset.range (M_n n + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
      fun k ↦ c₀_seq k / ((M_n k : ℝ) + 1)
  have hc_star_pos : ∀ n : ℕ, 0 < c_star n := fun n ↦
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ div_pos (hc₀_pos k) (by positivity)
  have hc_star_le : ∀ n k : ℕ, k ≤ M_n n →
      c_star n ≤ c₀_seq k / ((M_n k : ℝ) + 1) := fun n k hk ↦
    Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  let r_seq : ℕ → ℝ := fun n ↦
    min (R_seq n) (min (c₀_seq n / (4 * L_n n * ((K : ℝ) + 1)))
      (min (c_star n / (4 * ((M_n n : ℝ) + 1) * L_n n * D_n n))
        (w_n n / (2 * L_n n))))
  have hr_pos : ∀ n : ℕ, 0 < r_seq n := fun n ↦ by
    have h1 : 0 < R_seq n := hR_pos n
    have h2 : 0 < c₀_seq n / (4 * L_n n * ((K : ℝ) + 1)) :=
      div_pos (hc₀_pos n) (by have := hL_ge n; positivity)
    have h3 : 0 < c_star n / (4 * ((M_n n : ℝ) + 1) * L_n n * D_n n) :=
      div_pos (hc_star_pos n) (by have := hL_ge n; have := hD_ge n; positivity)
    have h4 : 0 < w_n n / (2 * L_n n) :=
      div_pos (hw_pos n) (by have := hL_ge n; positivity)
    exact lt_min h1 (lt_min h2 (lt_min h3 h4))
  have hr_le_R : ∀ n : ℕ, r_seq n ≤ R_seq n := fun n ↦ min_le_left _ _
  have hr_le_deriv : ∀ n : ℕ,
      r_seq n ≤ c₀_seq n / (4 * L_n n * ((K : ℝ) + 1)) := fun n ↦
    (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_err : ∀ n : ℕ,
      r_seq n ≤ c_star n / (4 * ((M_n n : ℝ) + 1) * L_n n * D_n n) := fun n ↦
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_val : ∀ n : ℕ, r_seq n ≤ w_n n / (2 * L_n n) := fun n ↦
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let b_seq : (n : ℕ) → ContDiffBump (0 : H) := fun n ↦
    ⟨r_seq n / 2, r_seq n, half_pos (hr_pos n), half_lt_self (hr_pos n)⟩
  let g_seq : ℕ → H → ℝ := fun n ↦
    (b_seq n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W
  have hg_prop : ∀ n : ℕ, ContDiff ℝ ∞ (g_seq n) ∧
      (∀ z ∈ Metric.closedBall (x_seq n) (2 * R_seq n), |g_seq n z - W z| ≤ L_n n * r_seq n) ∧
      (∀ z ∈ Metric.closedBall (x_seq n) (2 * R_seq n),
        ⟪∇ (g_seq n) z, f z⟫_ℝ ≤ L_n n * (K : ℝ) * r_seq n - c₀_seq n) := by
    intro n
    have hdec_n : ∀ w ∈ Metric.closedBall (x_seq n) (4 * R_seq n), ∀ s ∈ Set.Icc (0 : ℝ) s₀,
        W (Φ s w) ≤ W w - c₀_seq n * s := by
      intro w hw s hs
      have h4 : 4 * R_seq n = (1 / 4 : ℝ) * Metric.infDist (x_seq n) M := by
        dsimp [R_seq, R_of]
        ring
      rw [h4] at hw
      exact hdecay (x_seq n) (hx_mem n) w hw s hs
    exact mollify_decay_bound hf hW_cont (hR_pos n) hs₀_pos
      (zero_le_one.trans (hL_ge n)) (hL_lip n) hdec_n (hr_pos n) (hr_le_R n)
  let V₀ : H → ℝ := fun x ↦ if x ∈ Mᶜ then ∑' n : ℕ, ψ n x * g_seq n x else 0
  have hcov_ex : ∀ x ∈ Mᶜ, ∃ k : ℕ, x ∈ Metric.ball (x_seq k) (R_seq k) := fun x hx ↦ by
    rw [← hcov_nat] at hx
    exact Set.mem_iUnion.mp hx
  let N_x : H → ℕ := fun x ↦ if hx : x ∈ Mᶜ then Nat.find (hcov_ex x hx) else 0
  have hN_x_ball : ∀ x ∈ Mᶜ, x ∈ Metric.ball (x_seq (N_x x)) (R_seq (N_x x)) := by
    intro x hx
    simp only [N_x, hx, ↓reduceDIte]
    exact Nat.find_spec (hcov_ex x hx)
  have hN_x_le : ∀ x ∈ Mᶜ, ∀ k : ℕ,
      x ∈ Metric.ball (x_seq k) (R_seq k) → N_x x ≤ k := by
    intro x hx k hk
    simp only [N_x, hx, ↓reduceDIte]
    exact Nat.find_min' (hcov_ex x hx) hk
  have hV₀_local : ∀ x ∈ Mᶜ, ∃ N₀ : ℕ,
      (V₀ =ᶠ[𝓝 x] fun y ↦ ∑ n ∈ Finset.range (N₀ + 1), ψ n y * g_seq n y) ∧
      (∑ n ∈ Finset.range (N₀ + 1), ψ n =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) ∧
      N₀ = N_x x := by
    intro x hx
    let N₀ := N_x x
    refine ⟨N₀, ?_, ?_, rfl⟩
    · filter_upwards [Metric.isOpen_ball.mem_nhds (hN_x_ball x hx)] with y hy
      have hyMc : y ∈ Mᶜ :=
        hball4_sub (x_seq N₀) (hx_mem N₀)
          (Metric.closedBall_subset_closedBall (by linarith [hR_pos N₀])
            (Metric.ball_subset_closedBall hy))
      simp only [V₀, hyMc, ↓reduceIte]
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      simp [(hψ_trunc N₀ y hy).1 n hn]
    · filter_upwards [Metric.isOpen_ball.mem_nhds (hN_x_ball x hx)] with y hy
      rw [Finset.sum_apply]
      exact (hψ_trunc N₀ y hy).2
  have hV₀_diff : ContDiffOn ℝ 1 V₀ Mᶜ := by
    intro x hx
    obtain ⟨N₀, hV₀_ev, _, _⟩ := hV₀_local x hx
    have hsum_smooth : ContDiff ℝ ∞
        (fun y : H ↦ ∑ n ∈ Finset.range (N₀ + 1), ψ n y * g_seq n y) :=
      ContDiff.sum fun n _ ↦ (hψ_smooth n).mul (hg_prop n).1
    exact (((hsum_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt).congr_of_eventuallyEq
      hV₀_ev).contDiffWithinAt
  have hV₀_zero : ∀ y ∈ M, V₀ y = 0 := fun y hy ↦ by
    have hyMc : y ∉ Mᶜ := fun h ↦ h hy
    simp only [V₀, hyMc, ↓reduceIte]
  have hV₀_bounds : ∀ x ∉ M, (1 / 2 : ℝ) * W x ≤ V₀ x ∧ V₀ x ≤ (3 / 2 : ℝ) * W x := by
    intro x hx
    obtain ⟨N₀, hV₀_ev, hsum_ev, _⟩ := hV₀_local x hx
    have hVx_eq : V₀ x = ∑ n ∈ Finset.range (N₀ + 1), ψ n x * g_seq n x := hV₀_ev.eq_of_nhds
    have hsum1 : (∑ n ∈ Finset.range (N₀ + 1), ψ n x) = 1 := by
      simpa using hsum_ev.eq_of_nhds
    have hterm_lo : ∀ n : ℕ, (1 / 2 : ℝ) * W x * ψ n x ≤ ψ n x * g_seq n x := by
      intro n
      by_cases hball : x ∈ Metric.ball (x_seq n) (2 * R_seq n)
      · have hcb : x ∈ Metric.closedBall (x_seq n) (2 * R_seq n) :=
          Metric.ball_subset_closedBall hball
        have happ := (hg_prop n).2.1 x hcb
        have hLw : L_n n * r_seq n ≤ w_n n / 2 := by
          calc
            L_n n * r_seq n ≤ L_n n * (w_n n / (2 * L_n n)) :=
              mul_le_mul_of_nonneg_left (hr_le_val n) (by have := hL_ge n; positivity)
            _ = w_n n / 2 := by
              have hL0 : L_n n ≠ 0 := by have := hL_ge n; positivity
              field_simp
        have hwW : w_n n ≤ W x := hw_le n x hcb
        have hg_lo : (1 / 2 : ℝ) * W x ≤ g_seq n x := by
          linarith [(abs_sub_le_iff.mp happ).2]
        calc
          (1 / 2 : ℝ) * W x * ψ n x = ψ n x * ((1 / 2 : ℝ) * W x) := by ring
          _ ≤ ψ n x * g_seq n x := mul_le_mul_of_nonneg_left hg_lo (hψ_nonneg n x)
      · have h0 : ψ n x = 0 := hψ_zero_of_notMem n x hball
        simp [h0]
    have hterm_hi : ∀ n : ℕ, ψ n x * g_seq n x ≤ (3 / 2 : ℝ) * W x * ψ n x := by
      intro n
      by_cases hball : x ∈ Metric.ball (x_seq n) (2 * R_seq n)
      · have hcb : x ∈ Metric.closedBall (x_seq n) (2 * R_seq n) :=
          Metric.ball_subset_closedBall hball
        have happ := (hg_prop n).2.1 x hcb
        have hLw : L_n n * r_seq n ≤ w_n n / 2 := by
          calc
            L_n n * r_seq n ≤ L_n n * (w_n n / (2 * L_n n)) :=
              mul_le_mul_of_nonneg_left (hr_le_val n) (by have := hL_ge n; positivity)
            _ = w_n n / 2 := by
              have hL0 : L_n n ≠ 0 := by have := hL_ge n; positivity
              field_simp
        have hwW : w_n n ≤ W x := hw_le n x hcb
        have hg_hi : g_seq n x ≤ (3 / 2 : ℝ) * W x := by
          linarith [(abs_sub_le_iff.mp happ).1]
        calc
          ψ n x * g_seq n x ≤ ψ n x * ((3 / 2 : ℝ) * W x) :=
            mul_le_mul_of_nonneg_left hg_hi (hψ_nonneg n x)
          _ = (3 / 2 : ℝ) * W x * ψ n x := by ring
      · have h0 : ψ n x = 0 := hψ_zero_of_notMem n x hball
        simp [h0]
    rw [hVx_eq]
    refine ⟨?_, ?_⟩
    · calc
        (1 / 2 : ℝ) * W x = (1 / 2 : ℝ) * W x * ∑ n ∈ Finset.range (N₀ + 1), ψ n x := by
          rw [hsum1, mul_one]
        _ = ∑ n ∈ Finset.range (N₀ + 1), (1 / 2 : ℝ) * W x * ψ n x := Finset.mul_sum _ _ _
        _ ≤ ∑ n ∈ Finset.range (N₀ + 1), ψ n x * g_seq n x :=
          Finset.sum_le_sum fun n _ ↦ hterm_lo n
    · calc
        ∑ n ∈ Finset.range (N₀ + 1), ψ n x * g_seq n x
            ≤ ∑ n ∈ Finset.range (N₀ + 1), (3 / 2 : ℝ) * W x * ψ n x :=
              Finset.sum_le_sum fun n _ ↦ hterm_hi n
        _ = (3 / 2 : ℝ) * W x * ∑ n ∈ Finset.range (N₀ + 1), ψ n x :=
              (Finset.mul_sum _ _ _).symm
        _ = (3 / 2 : ℝ) * W x := by rw [hsum1, mul_one]
  have hV₀_lie : ∀ x ∉ M, ⟪∇ V₀ x, f x⟫_ℝ < 0 := by
    intro x hx
    obtain ⟨N₀, hV₀_ev, hsum_ev, hN₀_eq⟩ := hV₀_local x hx
    have hfderiv_V₀ : fderiv ℝ V₀ x = ∑ n ∈ Finset.range (N₀ + 1),
        (ψ n x • fderiv ℝ (g_seq n) x + g_seq n x • fderiv ℝ (ψ n) x) := by
      have hsum_fd : HasFDerivAt
          (fun y : H ↦ ∑ n ∈ Finset.range (N₀ + 1), ψ n y * g_seq n y)
          (∑ n ∈ Finset.range (N₀ + 1),
            (ψ n x • fderiv ℝ (g_seq n) x + g_seq n x • fderiv ℝ (ψ n) x)) x :=
        HasFDerivAt.fun_sum fun n _ ↦
          ((hψ_smooth n).differentiable (by simp) x).hasFDerivAt.mul
            ((hg_prop n).1.differentiable (by simp) x).hasFDerivAt
      rw [hV₀_ev.fderiv_eq]
      exact hsum_fd.fderiv
    have hfderiv_sum : (∑ n ∈ Finset.range (N₀ + 1), fderiv ℝ (ψ n) x) = 0 := by
      have hsum_fd : HasFDerivAt
          (fun y : H ↦ ∑ n ∈ Finset.range (N₀ + 1), ψ n y)
          (∑ n ∈ Finset.range (N₀ + 1), fderiv ℝ (ψ n) x) x :=
        HasFDerivAt.fun_sum fun n _ ↦ ((hψ_smooth n).differentiable (by simp) x).hasFDerivAt
      have h0 : fderiv ℝ (fun y : H ↦ ∑ n ∈ Finset.range (N₀ + 1), ψ n y) x = 0 := by
        have hfun : (fun y : H ↦ ∑ n ∈ Finset.range (N₀ + 1), ψ n y) =
            ∑ n ∈ Finset.range (N₀ + 1), ψ n := by
          ext y
          simp [Finset.sum_apply]
        rw [hfun, hsum_ev.fderiv_eq]
        simp
      exact hsum_fd.fderiv.symm.trans h0
    have hinner_eq : ∀ u : H → ℝ, DifferentiableAt ℝ u x →
        ⟪∇ u x, f x⟫_ℝ = (fderiv ℝ u x) (f x) := fun u hu ↦ by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    have hsum_grad0 : (∑ n ∈ Finset.range (N₀ + 1), ⟪∇ (ψ n) x, f x⟫_ℝ) = 0 := by
      have hcoe : (∑ n ∈ Finset.range (N₀ + 1), (fderiv ℝ (ψ n) x) (f x)) = 0 := by
        have h := congrArg (fun L : H →L[ℝ] ℝ ↦ L (f x)) hfderiv_sum
        simpa using h
      refine hcoe ▸ Finset.sum_congr rfl fun n _ ↦ ?_
      exact hinner_eq (ψ n) ((hψ_smooth n).differentiable (by simp) x)
    have hV₀_diff_at : DifferentiableAt ℝ V₀ x :=
      ((hV₀_diff x hx).differentiableWithinAt one_ne_zero).differentiableAt
        (hM_comp.isClosed.isOpen_compl.mem_nhds hx)
    have hlie_split : ⟪∇ V₀ x, f x⟫_ℝ =
        (∑ n ∈ Finset.range (N₀ + 1), ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ) +
        (∑ m ∈ Finset.range (N₀ + 1), (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ) := by
      rw [hinner_eq V₀ hV₀_diff_at, hfderiv_V₀]
      simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul]
      have hg_in : ∀ n ∈ Finset.range (N₀ + 1),
          (fderiv ℝ (g_seq n) x) (f x) = ⟪∇ (g_seq n) x, f x⟫_ℝ := fun n _ ↦
        (hinner_eq (g_seq n) ((hg_prop n).1.differentiable (by simp) x)).symm
      have hψ_in : ∀ n ∈ Finset.range (N₀ + 1),
          (fderiv ℝ (ψ n) x) (f x) = ⟪∇ (ψ n) x, f x⟫_ℝ := fun n _ ↦
        (hinner_eq (ψ n) ((hψ_smooth n).differentiable (by simp) x)).symm
      calc
        ∑ n ∈ Finset.range (N₀ + 1),
            (ψ n x * (fderiv ℝ (g_seq n) x) (f x) + g_seq n x * (fderiv ℝ (ψ n) x) (f x))
            = ∑ n ∈ Finset.range (N₀ + 1),
                (ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ + g_seq n x * ⟪∇ (ψ n) x, f x⟫_ℝ) := by
              refine Finset.sum_congr rfl fun n hn ↦ ?_
              rw [hg_in n hn, hψ_in n hn]
        _ = (∑ n ∈ Finset.range (N₀ + 1), ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ) +
              (∑ m ∈ Finset.range (N₀ + 1), g_seq m x * ⟪∇ (ψ m) x, f x⟫_ℝ) :=
              Finset.sum_add_distrib
        _ = (∑ n ∈ Finset.range (N₀ + 1), ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ) +
              (∑ m ∈ Finset.range (N₀ + 1), (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ) := by
              congr 1
              have hW0 : (∑ m ∈ Finset.range (N₀ + 1), W x * ⟪∇ (ψ m) x, f x⟫_ℝ) = 0 := by
                rw [← Finset.mul_sum, hsum_grad0, mul_zero]
              have hsub :
                  (∑ m ∈ Finset.range (N₀ + 1), (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ) =
                  (∑ m ∈ Finset.range (N₀ + 1), g_seq m x * ⟪∇ (ψ m) x, f x⟫_ℝ) -
                    ∑ m ∈ Finset.range (N₀ + 1), W x * ⟪∇ (ψ m) x, f x⟫_ℝ := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun m _ ↦ by ring
              linarith
    have hsum1 : (∑ n ∈ Finset.range (N₀ + 1), ψ n x) = 1 := by
      simpa using hsum_ev.eq_of_nhds
    obtain ⟨k, hk_mem, hk_ge⟩ :
        ∃ k ∈ Finset.range (N₀ + 1), (1 / ((N₀ : ℝ) + 1)) ≤ ψ k x := by
      by_contra hnot
      push Not at hnot
      have hlt : (∑ n ∈ Finset.range (N₀ + 1), ψ n x) <
          ∑ _n ∈ Finset.range (N₀ + 1), (1 / ((N₀ : ℝ) + 1)) :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ hnot
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        one_div, mul_inv_cancel₀ (by positivity : ((N₀ : ℝ) + 1) ≠ 0)] at hlt
      linarith
    have hk_pos : 0 < ψ k x := lt_of_lt_of_le (by positivity) hk_ge
    have hk_ball : x ∈ Metric.ball (x_seq k) (2 * R_seq k) := by
      by_contra hnot
      exact hk_pos.ne' (hψ_zero_of_notMem k x hnot)
    have hk_cb : x ∈ Metric.closedBall (x_seq k) (2 * R_seq k) :=
      Metric.ball_subset_closedBall hk_ball
    have hN₀_le_Mk : N₀ ≤ M_n k := by
      obtain ⟨j, hj_le, hj_ball⟩ := hM_n k x hk_cb
      rw [hN₀_eq]
      exact (hN_x_le x hx j hj_ball).trans hj_le
    have hg_dec_neg : ∀ n : ℕ, x ∈ Metric.closedBall (x_seq n) (2 * R_seq n) →
        ⟪∇ (g_seq n) x, f x⟫_ℝ ≤ -(3 / 4 : ℝ) * c₀_seq n := by
      intro n hn
      have hd := (hg_prop n).2.2 x hn
      have hLK : L_n n * (K : ℝ) * r_seq n ≤ (1 / 4 : ℝ) * c₀_seq n := by
        have hr := hr_le_deriv n
        have hpos_den : 0 < 4 * L_n n * ((K : ℝ) + 1) := by
          have := hL_ge n
          positivity
        have hmul : L_n n * ((K : ℝ) + 1) * r_seq n ≤ c₀_seq n / 4 := by
          calc
            L_n n * ((K : ℝ) + 1) * r_seq n
                ≤ L_n n * ((K : ℝ) + 1) * (c₀_seq n / (4 * L_n n * ((K : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hr (by have := hL_ge n; positivity)
            _ = c₀_seq n / 4 := by
                  have hL0 : L_n n ≠ 0 := by have := hL_ge n; positivity
                  have hK0 : (K : ℝ) + 1 ≠ 0 := by positivity
                  field_simp
        have hKle : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
        have hLnonneg : 0 ≤ L_n n := by have := hL_ge n; positivity
        have hrnonneg : 0 ≤ r_seq n := (hr_pos n).le
        calc
          L_n n * (K : ℝ) * r_seq n ≤ L_n n * ((K : ℝ) + 1) * r_seq n := by gcongr
          _ ≤ c₀_seq n / 4 := hmul
          _ = (1 / 4 : ℝ) * c₀_seq n := by ring
      linarith
    have hfirst_sum : (∑ n ∈ Finset.range (N₀ + 1), ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ) ≤
        -(3 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) := by
      have hterm_nonpos : ∀ n : ℕ, ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ ≤ 0 := fun n ↦ by
        by_cases hb : x ∈ Metric.ball (x_seq n) (2 * R_seq n)
        · have hd := hg_dec_neg n (Metric.ball_subset_closedBall hb)
          have hhc := (hc₀_pos n).le
          exact mul_nonpos_of_nonneg_of_nonpos (hψ_nonneg n x) (by linarith)
        · simp [hψ_zero_of_notMem n x hb]
      have hk_term : ψ k x * ⟪∇ (g_seq k) x, f x⟫_ℝ ≤
          -(3 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) := by
        have hdk := hg_dec_neg k hk_cb
        have hinv_le : 1 / ((M_n k : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by
          gcongr
        have hψk_ge : 1 / ((M_n k : ℝ) + 1) ≤ ψ k x := hinv_le.trans hk_ge
        have hrate_nonneg : 0 ≤ (3 / 4 : ℝ) * c₀_seq k := mul_nonneg (by norm_num) (hc₀_pos k).le
        calc
          ψ k x * ⟪∇ (g_seq k) x, f x⟫_ℝ
              ≤ ψ k x * (-(3 / 4 : ℝ) * c₀_seq k) :=
                mul_le_mul_of_nonneg_left hdk (hψ_nonneg k x)
          _ = -((3 / 4 : ℝ) * c₀_seq k * ψ k x) := by ring
          _ ≤ -((3 / 4 : ℝ) * c₀_seq k * (1 / ((M_n k : ℝ) + 1))) :=
                neg_le_neg (mul_le_mul_of_nonneg_left hψk_ge hrate_nonneg)
          _ = -(3 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) := by ring
      have hsplit_k := Finset.add_sum_erase (Finset.range (N₀ + 1))
        (fun n ↦ ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ) hk_mem
      have herase_nonpos :
          (∑ n ∈ (Finset.range (N₀ + 1)).erase k, ψ n x * ⟪∇ (g_seq n) x, f x⟫_ℝ) ≤ 0 :=
        Finset.sum_nonpos fun n _ ↦ hterm_nonpos n
      linarith
    have hk_le_N₀ : k ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hsecond_sum :
        (∑ m ∈ Finset.range (N₀ + 1), (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ) ≤
        (1 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) := by
      have hterm_le : ∀ m ∈ Finset.range (N₀ + 1),
          (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ ≤
          (1 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) / ((N₀ : ℝ) + 1) := by
        intro m _
        by_cases hcb : x ∈ Metric.closedBall (x_seq m) (2 * R_seq m)
        · have hN₀_le_Mm : N₀ ≤ M_n m := by
            obtain ⟨j, hj_le, hj_ball⟩ := hM_n m x hcb
            rw [hN₀_eq]
            exact (hN_x_le x hx j hj_ball).trans hj_le
          have hk_le_Mm : k ≤ M_n m := hk_le_N₀.trans hN₀_le_Mm
          have hcstar : c_star m ≤ c₀_seq k / ((M_n k : ℝ) + 1) := hc_star_le m k hk_le_Mm
          have happ : |g_seq m x - W x| ≤ L_n m * r_seq m := (hg_prop m).2.1 x hcb
          have hgrad : ‖∇ (ψ m) x‖ * ‖f x‖ ≤ D_n m := hD_le m x hcb
          have hcs : |⟪∇ (ψ m) x, f x⟫_ℝ| ≤ ‖∇ (ψ m) x‖ * ‖f x‖ :=
            abs_real_inner_le_norm _ _
          have hprod_le :
              (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ ≤ (L_n m * r_seq m) * D_n m := by
            calc
              (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ
                  ≤ |(g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ| := le_abs_self _
              _ = |g_seq m x - W x| * |⟪∇ (ψ m) x, f x⟫_ℝ| := abs_mul _ _
              _ ≤ (L_n m * r_seq m) * D_n m :=
                  mul_le_mul happ (hcs.trans hgrad) (abs_nonneg _)
                    (mul_nonneg (by have := hL_ge m; positivity) (hr_pos m).le)
          have hr_err : (L_n m * r_seq m) * D_n m ≤
              c_star m / (4 * ((M_n m : ℝ) + 1)) := by
            calc
              (L_n m * r_seq m) * D_n m
                  ≤ (L_n m * (c_star m / (4 * ((M_n m : ℝ) + 1) * L_n m * D_n m))) * D_n m := by
                    gcongr
                    · have := hD_ge m; positivity
                    · have := hL_ge m; positivity
                    · exact hr_le_err m
              _ = c_star m / (4 * ((M_n m : ℝ) + 1)) := by
                    have hL0 : L_n m ≠ 0 := by have := hL_ge m; positivity
                    have hD0 : D_n m ≠ 0 := by have := hD_ge m; positivity
                    have hM0 : (M_n m : ℝ) + 1 ≠ 0 := by positivity
                    field_simp
          have hM_ge_N : ((N₀ : ℝ) + 1) ≤ ((M_n m : ℝ) + 1) := by
            exact_mod_cast Nat.succ_le_succ hN₀_le_Mm
          calc
            (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ
                ≤ c_star m / (4 * ((M_n m : ℝ) + 1)) := hprod_le.trans hr_err
            _ ≤ (c₀_seq k / ((M_n k : ℝ) + 1)) / (4 * ((N₀ : ℝ) + 1)) := by
                  have := hc₀_pos k
                  exact div_le_div₀ (div_nonneg (hc₀_pos k).le (by positivity)) hcstar
                    (by positivity) (mul_le_mul_of_nonneg_left hM_ge_N (by norm_num))
            _ = (1 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) / ((N₀ : ℝ) + 1) := by
                  have hN0 : ((N₀ : ℝ) + 1) ≠ 0 := by positivity
                  have hM0 : ((M_n k : ℝ) + 1) ≠ 0 := by positivity
                  field_simp
        · have hzero : ⟪∇ (ψ m) x, f x⟫_ℝ = 0 := by rw [hψ_grad_zero m x hcb, inner_zero_left]
          rw [hzero, mul_zero]
          have := hc₀_pos k
          positivity
      calc
        ∑ m ∈ Finset.range (N₀ + 1), (g_seq m x - W x) * ⟪∇ (ψ m) x, f x⟫_ℝ
            ≤ ∑ _m ∈ Finset.range (N₀ + 1),
                (1 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) / ((N₀ : ℝ) + 1) :=
              Finset.sum_le_sum hterm_le
        _ = (1 / 4 : ℝ) * (c₀_seq k / ((M_n k : ℝ) + 1)) := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
                Nat.cast_one]
              have hN0 : ((N₀ : ℝ) + 1) ≠ 0 := by positivity
              field_simp
    have hpos_rate : 0 < c₀_seq k / ((M_n k : ℝ) + 1) := div_pos (hc₀_pos k) (by positivity)
    linarith
  exact ⟨V₀, W, hV₀_diff, hW_cont, hW_lip_any, hW_zero, hW_pos, hW_unb,
    hV₀_zero, hV₀_bounds, hV₀_lie⟩

private lemma exists_nat_pow_inv_lt_le {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) < t ∧ t ≤ (2 : ℝ)⁻¹ ^ k := by
  classical
  have hex : ∃ m : ℕ, (2 : ℝ)⁻¹ ^ m < t := exists_pow_lt_of_lt_one ht_pos (by norm_num)
  let m : ℕ := Nat.find hex
  have hm_spec : (2 : ℝ)⁻¹ ^ m < t := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    rw [hm0, pow_zero] at hm_spec
    linarith
  obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
  rw [hmk] at hm_spec
  refine ⟨k, hm_spec, ?_⟩
  have hk_lt : k < Nat.find hex := by
    change k < m
    rw [hmk]
    exact Nat.lt_succ_self k
  exact not_lt.mp (Nat.find_min hex hk_lt)

private lemma flat_rescale_C1 [FiniteDimensional ℝ H]
    {f : H → H} {M : Set H} (hM_ne : M.Nonempty) (hM_comp : IsCompact M)
    {V₀ W : H → ℝ}
    (hV₀_diff : ContDiffOn ℝ 1 V₀ Mᶜ)
    (hW_lip_any : ∀ x₀ : H, ∀ R : ℝ, ∃ L : ℝ, 1 ≤ L ∧
      ∀ y ∈ Metric.closedBall x₀ R, ∀ z ∈ Metric.closedBall x₀ R,
        |W y - W z| ≤ L * dist y z)
    (hW_zero : ∀ y ∈ M, W y = 0)
    (hW_pos : ∀ x ∉ M, 0 < W x)
    (hW_unb : ∀ α > 0, ∃ R > 0, ∀ x : H, R ≤ ‖x‖ → α ≤ W x)
    (hV₀_zero : ∀ y ∈ M, V₀ y = 0)
    (hV₀_bounds : ∀ x ∉ M, (1 / 2 : ℝ) * W x ≤ V₀ x ∧ V₀ x ≤ (3 / 2 : ℝ) * W x)
    (hV₀_lie : ∀ x ∉ M, ⟪∇ V₀ x, f x⟫_ℝ < 0) :
    ∃ V : H → ℝ, IsStrictLyapunov f M V ∧
      ∀ α > 0, ∃ K_set : Set H, IsCompact K_set ∧ ∀ x ∉ K_set, α ≤ V x := by
  classical
  have hMc_open : IsOpen Mᶜ := hM_comp.isClosed.isOpen_compl
  obtain ⟨R_M, hM_ball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : H)).mp hM_comp.isBounded
  let R₁ : ℝ := max R_M 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  obtain ⟨L₁, hL₁_ge, hL₁⟩ := hW_lip_any (0 : H) R₁
  have hV₀_dist_le : ∀ x ∈ Metric.closedBall (0 : H) R₁,
      V₀ x ≤ (3 / 2 : ℝ) * L₁ * Metric.infDist x M := by
    intro x hx
    by_cases hxM : x ∈ M
    · rw [hV₀_zero x hxM, Metric.infDist_zero_of_mem hxM, mul_zero]
    · obtain ⟨y, hyM, hyd⟩ := hM_comp.exists_infDist_eq_dist hM_ne x
      have hy_ball : y ∈ Metric.closedBall (0 : H) R₁ := by
        have hmy := hM_ball hyM
        rw [Metric.mem_closedBall, dist_zero_right] at hmy ⊢
        linarith [le_max_left R_M 0]
      have hV_le : V₀ x ≤ (3 / 2 : ℝ) * W x := (hV₀_bounds x hxM).2
      have hW_le : W x ≤ L₁ * Metric.infDist x M := by
        calc
          W x = |W x - W y| := by
            rw [hW_zero y hyM, sub_zero, abs_of_pos (hW_pos x hxM)]
          _ ≤ L₁ * dist x y := hL₁ x hx y hy_ball
          _ = L₁ * Metric.infDist x M := by rw [hyd]
      linarith
  let K_set : ℕ → Set H := fun k ↦
    Metric.closedBall (0 : H) R₁ ∩
      {x : H | (2 / (3 * L₁)) * (2 : ℝ)⁻¹ ^ (k + 1) ≤ Metric.infDist x M}
  have hK_sub_Mc : ∀ k : ℕ, K_set k ⊆ Mᶜ := fun k x hx hxM ↦ by
    have hge := hx.2
    rw [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hxM] at hge
    have hpos : 0 < (2 / (3 * L₁)) * (2 : ℝ)⁻¹ ^ (k + 1) := by positivity
    linarith
  have hK_comp : ∀ k : ℕ, IsCompact (K_set k) := fun k ↦
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_closedBall.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt M)))
      (Metric.isBounded_closedBall.subset Set.inter_subset_left)
  have hfd_cont : ContinuousOn (fun x : H ↦ ‖fderiv ℝ V₀ x‖) Mᶜ := by
    have hwithin : ContinuousOn (fun x : H ↦ ‖fderivWithin ℝ V₀ Mᶜ x‖) Mᶜ :=
      (hV₀_diff.continuousOn_fderivWithin hMc_open.uniqueDiffOn le_rfl).norm
    refine hwithin.congr fun x hx ↦ ?_
    dsimp only
    rw [fderivWithin_of_isOpen hMc_open hx]
  have hB_raw_ex : ∀ k : ℕ, ∃ B_val : ℝ, 1 ≤ B_val ∧
      ∀ x ∈ K_set k, ‖fderiv ℝ V₀ x‖ ≤ B_val := by
    intro k
    by_cases hne : (K_set k).Nonempty
    · obtain ⟨z_max, _, hz_max⟩ :=
        (hK_comp k).exists_isMaxOn hne (hfd_cont.mono (hK_sub_Mc k))
      exact ⟨max 1 ‖fderiv ℝ V₀ z_max‖, le_max_left _ _, fun x hx ↦
        (hz_max hx).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, le_rfl, fun x hx ↦ absurd (hne ▸ hx) (Set.notMem_empty x)⟩
  choose B_raw hB_raw_ge hB_raw_le using hB_raw_ex
  let B : ℕ → ℝ := Nat.rec (B_raw 0) (fun k prev ↦ max prev (B_raw (k + 1)))
  have hB_ge : ∀ k : ℕ, 1 ≤ B k := by
    intro k
    induction k with
    | zero => exact hB_raw_ge 0
    | succ k ih => exact ih.trans (le_max_left _ _)
  have hB_succ : ∀ k : ℕ, B k ≤ B (k + 1) := fun k ↦ le_max_left _ _
  have hB_le : ∀ k : ℕ, ∀ x ∈ K_set k, ‖fderiv ℝ V₀ x‖ ≤ B k := by
    intro k
    induction k with
    | zero => exact hB_raw_le 0
    | succ k _ => exact fun x hx ↦ (hB_raw_le (k + 1) x hx).trans (le_max_right _ _)
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) / B (k + 1)
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦
    div_pos (by positivity) (lt_of_lt_of_le zero_lt_one (hB_ge (k + 1)))
  have ha_lt : ∀ k : ℕ, a (k + 1) < a k := fun k ↦ by
    have hnum : (2 : ℝ)⁻¹ ^ (k + 2) < (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [pow_succ']
      linarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
    have hden1 : 0 < B (k + 1) := lt_of_lt_of_le zero_lt_one (hB_ge (k + 1))
    calc
      a (k + 1) = (2 : ℝ)⁻¹ ^ (k + 2) / B (k + 2) := rfl
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 2) / B (k + 1) :=
            div_le_div_of_nonneg_left (by positivity) hden1 (hB_succ (k + 1))
      _ < (2 : ℝ)⁻¹ ^ (k + 1) / B (k + 1) := div_lt_div_of_pos_right hnum hden1
  have ha_le_pow : ∀ k : ℕ, a k ≤ (2 : ℝ)⁻¹ ^ (k + 1) := fun k ↦
    div_le_self (by positivity) (hB_ge (k + 1))
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
      (fun k ↦ (ha_pos k).le) ha_le_pow
  let s_fun : ℕ → ℝ → ℝ := fun k t ↦ Real.smoothTransition ((2 : ℝ) ^ (k + 1) * t - 1)
  let φ : ℝ → ℝ := fun t ↦ ∑' k : ℕ, (a k - a (k + 1)) * s_fun k t
  have hd_nonneg : ∀ k : ℕ, 0 ≤ a k - a (k + 1) := fun k ↦ sub_nonneg.mpr (ha_lt k).le
  have hd_sum : HasSum (fun k : ℕ ↦ a k - a (k + 1)) (a 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hd_nonneg]
    have hpartial : (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (a k - a (k + 1))) =
        fun N : ℕ ↦ a 0 - a N := by
      ext N
      exact Finset.sum_range_sub' a N
    rw [hpartial]
    simpa using tendsto_const_nhds.sub ha_tend
  have hφ_cont : Continuous φ := by
    refine continuous_tsum (fun k ↦ by fun_prop) hd_sum.summable fun k t ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hd_nonneg k) (Real.smoothTransition.nonneg _))]
    exact mul_le_of_le_one_right (hd_nonneg k) (Real.smoothTransition.le_one _)
  have hφ_summable : ∀ t : ℝ, Summable (fun k : ℕ ↦ (a k - a (k + 1)) * s_fun k t) := fun t ↦
    hd_sum.summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hd_nonneg k) (Real.smoothTransition.nonneg _))
      (fun k ↦ mul_le_of_le_one_right (hd_nonneg k) (Real.smoothTransition.le_one _))
  have hφ_nonneg : ∀ t : ℝ, 0 ≤ φ t := fun t ↦
    tsum_nonneg fun k ↦ mul_nonneg (hd_nonneg k) (Real.smoothTransition.nonneg _)
  have hφ_zero : ∀ t ≤ 0, φ t = 0 := fun t ht ↦ by
    have hterm0 : ∀ k : ℕ, (a k - a (k + 1)) * s_fun k t = 0 := fun k ↦ by
      have hle0 : (2 : ℝ) ^ (k + 1) * t - 1 ≤ 0 := by
        have hmul0 : (2 : ℝ) ^ (k + 1) * t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) ht
        linarith
      simp [s_fun, Real.smoothTransition.zero_of_nonpos hle0]
    simp [φ, hterm0]
  have hφ_pos : ∀ t > 0, 0 < φ t := fun t ht ↦ by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (2 : ℝ)⁻¹ < 1)
    have hk' : (2 : ℝ)⁻¹ ^ (k + 1) < t :=
      (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self k)).trans hk
    have harg_pos : 0 < (2 : ℝ) ^ (k + 1) * t - 1 := by
      have h1 : (1 : ℝ) = (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      have h2 : (2 : ℝ) ^ (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) < (2 : ℝ) ^ (k + 1) * t :=
        mul_lt_mul_of_pos_left hk' (by positivity)
      linarith
    have hterm_pos : 0 < (a k - a (k + 1)) * s_fun k t :=
      mul_pos (sub_pos.mpr (ha_lt k)) (Real.smoothTransition.pos_of_pos harg_pos)
    exact lt_of_lt_of_le hterm_pos ((hφ_summable t).le_tsum k fun j _ ↦
      mul_nonneg (hd_nonneg j) (Real.smoothTransition.nonneg _))
  have hφ_ge_one : ∀ t ≥ 1, φ t = a 0 := fun t ht ↦ by
    have hterm : ∀ k : ℕ, (a k - a (k + 1)) * s_fun k t = a k - a (k + 1) := fun k ↦ by
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        calc
          (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (k + 1) := by
                gcongr
                · norm_num
                · omega
      have harg1 : 1 ≤ (2 : ℝ) ^ (k + 1) * t - 1 := by
        have hmul : 2 ≤ (2 : ℝ) ^ (k + 1) * t := by nlinarith
        linarith
      simp [s_fun, Real.smoothTransition.one_of_one_le harg1]
    simp [φ, hterm, hd_sum.tsum_eq]
  have hφ_le_ak : ∀ k : ℕ, ∀ t ≤ (2 : ℝ)⁻¹ ^ k, φ t ≤ a k := by
    intro k t ht
    have hhead : (∑ j ∈ Finset.range k, (a j - a (j + 1)) * s_fun j t) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hpow_le : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hj_lt
      have ht_le : t ≤ (2 : ℝ)⁻¹ ^ (j + 1) := ht.trans hpow_le
      have harg0 : (2 : ℝ) ^ (j + 1) * t - 1 ≤ 0 := by
        calc
          (2 : ℝ) ^ (j + 1) * t - 1
              ≤ (2 : ℝ) ^ (j + 1) * (2 : ℝ)⁻¹ ^ (j + 1) - 1 := by gcongr
          _ = 0 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, sub_self]
      simp [s_fun, Real.smoothTransition.zero_of_nonpos harg0]
    have hsplit_φ := (hφ_summable t).sum_add_tsum_nat_add k
    have hsplit_d := hd_sum.summable.sum_add_tsum_nat_add k
    have hfin_d : (∑ j ∈ Finset.range k, (a j - a (j + 1))) = a 0 - a k :=
      Finset.sum_range_sub' a k
    have htail_d : (∑' j : ℕ, (a (j + k) - a (j + k + 1))) = a k := by
      rw [hd_sum.tsum_eq] at hsplit_d
      linarith
    have htail_le :
        (∑' j : ℕ, (a (j + k) - a (j + k + 1)) * s_fun (j + k) t) ≤
        ∑' j : ℕ, (a (j + k) - a (j + k + 1)) := by
      refine ((hφ_summable t).comp_injective (add_left_injective k)).tsum_le_tsum
        (fun j ↦ mul_le_of_le_one_right (hd_nonneg _) (Real.smoothTransition.le_one _))
        (hd_sum.summable.comp_injective (add_left_injective k))
    linarith
  have hφ_le_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hφ_zero 0 le_rfl]
    · obtain ⟨k, hk_lt, hk_le⟩ := exists_nat_pow_inv_lt_le ht_pos ht.2
      exact (hφ_le_ak k t hk_le).trans ((ha_le_pow k).trans hk_lt.le)
  let h : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φ s
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (φ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 t (μ := volume))
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφ_cont.continuousAt
  have hh_zero : h 0 = 0 := intervalIntegral.integral_same
  have hh_le_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ t ^ 2 / 2 := by
    intro t ht
    calc
      h t = ∫ s in (0 : ℝ)..t, φ s := rfl
      _ ≤ ∫ s in (0 : ℝ)..t, s :=
            intervalIntegral.integral_mono_on ht.1
              (hφ_cont.intervalIntegrable 0 t (μ := volume))
              (continuous_id.intervalIntegrable 0 t (μ := volume)) fun s hs ↦
                hφ_le_id s ⟨hs.1, hs.2.trans ht.2⟩
      _ = t ^ 2 / 2 := by
            rw [integral_id]
            ring
  have hh_pos : ∀ t > 0, 0 < h t := fun t ht ↦ by
    have hcont_at : ContinuousAt φ t := hφ_cont.continuousAt
    have hmem : {s : ℝ | φ t / 2 < φ s} ∈ 𝓝 t :=
      hcont_at.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self (hφ_pos t ht)))
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hmem
    let u : ℝ := max 0 (t - δ / 2)
    have hu_lt : u < t := max_lt ht (by linarith)
    have hu_nonneg : 0 ≤ u := le_max_left _ _
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..u, φ s :=
      intervalIntegral.integral_nonneg hu_nonneg fun s _ ↦ hφ_nonneg s
    have h2 : (t - u) * (φ t / 2) ≤ ∫ s in u..t, φ s := by
      have hconst : (∫ _s in u..t, φ t / 2) ≤ ∫ s in u..t, φ s := by
        refine intervalIntegral.integral_mono_on hu_lt.le
          (continuous_const.intervalIntegrable u t (μ := volume))
          (hφ_cont.intervalIntegrable u t (μ := volume)) fun s hs ↦ ?_
        have hs_ball : s ∈ Metric.ball t δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have hsub : t - δ / 2 ≤ s := (le_max_right 0 (t - δ / 2)).trans hs.1
          refine ⟨by linarith, by linarith [hs.2]⟩
        exact (hδ_ball hs_ball).le
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hconst
      exact hconst
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable 0 u (μ := volume))
      (hφ_cont.intervalIntegrable u t (μ := volume))
    have hmul_pos : 0 < (t - u) * (φ t / 2) := mul_pos (sub_pos.mpr hu_lt) (half_pos (hφ_pos t ht))
    linarith
  have hh_ge_linear : ∀ t ≥ 1, a 0 * (t - 1) ≤ h t := fun t ht ↦ by
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, φ s :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ hφ_nonneg s
    have h2 : (∫ s in (1 : ℝ)..t, φ s) = a 0 * (t - 1) := by
      rw [intervalIntegral.integral_congr fun s hs ↦
        hφ_ge_one s (le_trans le_rfl (Set.uIcc_of_le ht ▸ hs).1)]
      simp [mul_comm]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable 0 1 (μ := volume))
      (hφ_cont.intervalIntegrable 1 t (μ := volume))
    linarith
  let V : H → ℝ := fun x ↦ h (V₀ x)
  have hV_zero : ∀ y ∈ M, V y = 0 := fun y hy ↦ by simp [V, hV₀_zero y hy, hh_zero]
  have hV_pos : ∀ x ∉ M, 0 < V x := fun x hx ↦
    hh_pos (V₀ x) (by linarith [(hV₀_bounds x hx).1, hW_pos x hx])
  let D : H → (H →L[ℝ] ℝ) := fun x ↦
    if x ∈ M then 0 else φ (V₀ x) • fderiv ℝ V₀ x
  let δ : ℝ := min 1 (2 / (3 * L₁))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hnear : ∀ x ∈ M, ∀ z ∈ Metric.closedBall x δ,
      z ∈ Metric.closedBall (0 : H) R₁ ∧ V₀ z ≤ (3 / 2 : ℝ) * L₁ * ‖z - x‖ ∧
        (3 / 2 : ℝ) * L₁ * ‖z - x‖ ≤ 1 := by
    intro x hx z hz
    have hzx_le : ‖z - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hz_ball : z ∈ Metric.closedBall (0 : H) R₁ := by
      have hmx := hM_ball hx
      rw [Metric.mem_closedBall, dist_zero_right] at hmx ⊢
      calc
        ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ δ + max R_M 0 := add_le_add hzx_le (hmx.trans (le_max_left _ _))
        _ ≤ 1 + max R_M 0 := by gcongr; exact min_le_left _ _
        _ = R₁ := add_comm _ _
    have hV₀_le : V₀ z ≤ (3 / 2 : ℝ) * L₁ * ‖z - x‖ := by
      calc
        V₀ z ≤ (3 / 2 : ℝ) * L₁ * Metric.infDist z M := hV₀_dist_le z hz_ball
        _ ≤ (3 / 2 : ℝ) * L₁ * dist z x :=
              mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hx) (by positivity)
        _ = (3 / 2 : ℝ) * L₁ * ‖z - x‖ := by rw [dist_eq_norm]
    have hle1 : (3 / 2 : ℝ) * L₁ * ‖z - x‖ ≤ 1 := by
      calc
        (3 / 2 : ℝ) * L₁ * ‖z - x‖ ≤ (3 / 2 : ℝ) * L₁ * (2 / (3 * L₁)) :=
          mul_le_mul_of_nonneg_left (hzx_le.trans (min_le_right _ _)) (by positivity)
        _ = 1 := by
          have hL0 : L₁ ≠ 0 := by positivity
          field_simp
    exact ⟨hz_ball, hV₀_le, hle1⟩
  have hV_fderiv : ∀ x : H, HasFDerivAt V (D x) x := by
    intro x
    by_cases hx : x ∈ M
    · simp only [D, hx, ↓reduceIte]
      rw [hasFDerivAt_iff_tendsto]
      have hVx0 : V x = 0 := hV_zero x hx
      have hev_le : ∀ᶠ z in 𝓝 x,
          ‖z - x‖⁻¹ * ‖V z - V x - (0 : H →L[ℝ] ℝ) (z - x)‖ ≤
            ((9 / 8 : ℝ) * L₁ ^ 2) * ‖z - x‖ := by
        filter_upwards [Metric.closedBall_mem_nhds x hδ_pos] with z hz
        simp only [hVx0, zero_apply, sub_zero]
        by_cases hzM : z ∈ M
        · rw [hV_zero z hzM, norm_zero, mul_zero]
          positivity
        · obtain ⟨_, hV₀_le, hle1⟩ := hnear x hx z hz
          have hV₀_pos : 0 < V₀ z := by linarith [(hV₀_bounds z hzM).1, hW_pos z hzM]
          have hVz_nonneg : 0 ≤ V z := (hV_pos z hzM).le
          have hVz_sq : V z ≤ ((9 / 8 : ℝ) * L₁ ^ 2) * ‖z - x‖ ^ 2 := by
            calc
              V z = h (V₀ z) := rfl
              _ ≤ (V₀ z) ^ 2 / 2 := hh_le_sq (V₀ z) ⟨hV₀_pos.le, hV₀_le.trans hle1⟩
              _ ≤ ((3 / 2 : ℝ) * L₁ * ‖z - x‖) ^ 2 / 2 := by gcongr
              _ = ((9 / 8 : ℝ) * L₁ ^ 2) * ‖z - x‖ ^ 2 := by ring
          have hzx_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hzM (h ▸ hx))
          rw [Real.norm_of_nonneg hVz_nonneg]
          calc
            ‖z - x‖⁻¹ * V z ≤ ‖z - x‖⁻¹ * (((9 / 8 : ℝ) * L₁ ^ 2) * ‖z - x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hVz_sq (inv_nonneg.mpr hzx_pos.le)
            _ = ((9 / 8 : ℝ) * L₁ ^ 2) * ‖z - x‖ := by
              field_simp
      have htend_hi : Tendsto (fun z : H ↦ ((9 / 8 : ℝ) * L₁ ^ 2) * ‖z - x‖) (𝓝 x) (𝓝 0) := by
        have hcont : Continuous (fun z : H ↦ ((9 / 8 : ℝ) * L₁ ^ 2) * ‖z - x‖) :=
          continuous_const.mul (continuous_id.sub continuous_const).norm
        simpa using (hcont.continuousAt (x := x)).tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi
        (Eventually.of_forall fun z ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
        hev_le
    · have hV₀_at : HasFDerivAt V₀ (fderiv ℝ V₀ x) x :=
        ((hV₀_diff.contDiffAt (hMc_open.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := (hh_deriv (V₀ x)).comp_hasFDerivAt x hV₀_at
      refine hcomp.congr_fderiv ?_
      ext v
      simp [D, hx, smul_eq_mul, mul_comm]
  have hD_cont : Continuous D := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ M
    · rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      have hDx0 : D x = 0 := by simp [D, hx]
      have hev_D : ∀ᶠ z in 𝓝 x, ‖D z - D x‖ ≤ (3 / 2 : ℝ) * L₁ * ‖z - x‖ := by
        filter_upwards [Metric.closedBall_mem_nhds x hδ_pos] with z hz
        rw [hDx0, sub_zero]
        by_cases hzM : z ∈ M
        · have hDz : D z = 0 := by simp [D, hzM]
          rw [hDz, norm_zero]
          positivity
        · obtain ⟨hz_ball, hV₀_le, hle1⟩ := hnear x hx z hz
          have hV₀_pos : 0 < V₀ z := by linarith [(hV₀_bounds z hzM).1, hW_pos z hzM]
          obtain ⟨k, hk_lt, hk_le⟩ := exists_nat_pow_inv_lt_le hV₀_pos (hV₀_le.trans hle1)
          have hz_K : z ∈ K_set k := by
            refine ⟨hz_ball, ?_⟩
            rw [Set.mem_ofPred_eq]
            calc
              (2 / (3 * L₁)) * (2 : ℝ)⁻¹ ^ (k + 1)
                  ≤ (2 / (3 * L₁)) * V₀ z := mul_le_mul_of_nonneg_left hk_lt.le (by positivity)
              _ ≤ Metric.infDist z M := by
                  calc
                    (2 / (3 * L₁)) * V₀ z
                        ≤ (2 / (3 * L₁)) * ((3 / 2 : ℝ) * L₁ * Metric.infDist z M) :=
                          mul_le_mul_of_nonneg_left (hV₀_dist_le z hz_ball) (by positivity)
                    _ = Metric.infDist z M := by
                          have hL0 : L₁ ≠ 0 := by positivity
                          field_simp
          have hfd_le : ‖fderiv ℝ V₀ z‖ ≤ B (k + 1) := (hB_le k z hz_K).trans (hB_succ k)
          have hφ_le : φ (V₀ z) ≤ a k := hφ_le_ak k (V₀ z) hk_le
          have hB_pos : 0 < B (k + 1) := lt_of_lt_of_le zero_lt_one (hB_ge (k + 1))
          simp only [D, hzM, ↓reduceIte, norm_smul, Real.norm_of_nonneg (hφ_nonneg _)]
          calc
            φ (V₀ z) * ‖fderiv ℝ V₀ z‖
                ≤ a k * B (k + 1) :=
                  mul_le_mul hφ_le hfd_le (norm_nonneg _) (ha_pos k).le
            _ = (2 : ℝ)⁻¹ ^ (k + 1) := by
                  dsimp [a]
                  exact div_mul_cancel₀ _ hB_pos.ne'
            _ ≤ V₀ z := hk_lt.le
            _ ≤ (3 / 2 : ℝ) * L₁ * ‖z - x‖ := hV₀_le
      have htend_D : Tendsto (fun z : H ↦ (3 / 2 : ℝ) * L₁ * ‖z - x‖) (𝓝 x) (𝓝 0) := by
        have hcont : Continuous (fun z : H ↦ (3 / 2 : ℝ) * L₁ * ‖z - x‖) :=
          continuous_const.mul (continuous_id.sub continuous_const).norm
        simpa using (hcont.continuousAt (x := x)).tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_D
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hev_D
    · have hD_ev : D =ᶠ[𝓝 x] fun z ↦ φ (V₀ z) • fderivWithin ℝ V₀ Mᶜ z := by
        filter_upwards [hMc_open.mem_nhds hx] with z hz
        simp [D, show z ∉ M from hz, fderivWithin_of_isOpen hMc_open hz]
      have hcont_on : ContinuousOn (fun z ↦ φ (V₀ z) • fderivWithin ℝ V₀ Mᶜ z) Mᶜ :=
        (hφ_cont.comp_continuousOn hV₀_diff.continuousOn).smul
          (hV₀_diff.continuousOn_fderivWithin hMc_open.uniqueDiffOn le_rfl)
      exact (hcont_on.continuousAt (hMc_open.mem_nhds hx)).congr_of_eventuallyEq hD_ev
  have hV_contDiff : ContDiff ℝ 1 V :=
    contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hV_fderiv x).differentiableAt,
      hD_cont.congr fun x ↦ (hV_fderiv x).fderiv.symm⟩
  have hV_lie : ∀ x ∉ M, lieDeriv f V x < 0 := by
    intro x hx
    have hgrad_V : ∇ V x = φ (V₀ x) • ∇ V₀ x := by
      rw [gradient, (hV_fderiv x).fderiv]
      simp [D, hx, gradient]
    rw [lieDeriv_def, hgrad_V, real_inner_smul_left]
    exact mul_neg_of_pos_of_neg
      (hφ_pos (V₀ x) (by linarith [(hV₀_bounds x hx).1, hW_pos x hx])) (hV₀_lie x hx)
  refine ⟨V, ⟨hV_contDiff, hV_zero, hV_pos, hV_lie⟩, fun α hα ↦ ?_⟩
  let M_val : ℝ := max 1 (α / a 0 + 1)
  have hM_val_ge1 : 1 ≤ M_val := le_max_left _ _
  have ha0_pos : 0 < a 0 := ha_pos 0
  have hM_val_mul : α ≤ a 0 * (M_val - 1) := by
    have hle : α / a 0 ≤ M_val - 1 := by linarith [le_max_right (1 : ℝ) (α / a 0 + 1)]
    calc
      α = a 0 * (α / a 0) := (mul_div_cancel₀ α ha0_pos.ne').symm
      _ ≤ a 0 * (M_val - 1) := mul_le_mul_of_nonneg_left hle ha0_pos.le
  obtain ⟨R_unb, _, hR_unb⟩ := hW_unb (2 * M_val) (by positivity)
  let R_big : ℝ := max R_unb (max R_M 0 + 1)
  refine ⟨Metric.closedBall (0 : H) R_big, isCompact_closedBall 0 R_big, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have hx_Mc : x ∉ M := by
    intro hxM
    have hmx := hM_ball hxM
    rw [Metric.mem_closedBall, dist_zero_right] at hmx
    linarith [le_max_right R_unb (max R_M 0 + 1), le_max_left R_M 0]
  have hx_unb : R_unb ≤ ‖x‖ := (le_max_left R_unb (max R_M 0 + 1)).trans hx.le
  have hV₀_ge : M_val ≤ V₀ x := by linarith [(hV₀_bounds x hx_Mc).1, hR_unb x hx_unb]
  have hV_ge : a 0 * (V₀ x - 1) ≤ V x := hh_ge_linear (V₀ x) (hM_val_ge1.trans hV₀_ge)
  have hmono : a 0 * (M_val - 1) ≤ a 0 * (V₀ x - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0_pos.le
  linarith

end SmoothGlueAndRescale

section ConverseLyapunovTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [FiniteDimensional ℝ H]

/-- **Converse Lyapunov Theorem (necessity)**: for any globally Lipschitz vector field `f` on a
finite-dimensional real Hilbert space `H` and any compact invariant global attractor `M`, there
exists a globally defined `C^1` uniformly unbounded strict Lyapunov function `V : H → ℝ` for `f`
at `M`. -/
theorem exists_strictLyapunov_of_isGlobalAttractor {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    {M : Set H} (hM_attr : IsGlobalAttractor (TauCeti.flowOfLipschitz f hf) M) :
    ∃ V : H → ℝ, IsStrictLyapunov f M V ∧
      ∀ α > 0, ∃ K_set : Set H, IsCompact K_set ∧ ∀ x ∉ K_set, α ≤ V x := by
  by_cases hMc_ne : (Mᶜ).Nonempty
  · obtain ⟨V₀, W, hV₀_diff, _, hW_lip_any, hW_zero, hW_pos, hW_unb,
      hV₀_zero, hV₀_bounds, hV₀_lie⟩ := smooth_lyapunov_on_compl hf hM_attr hMc_ne
    exact flat_rescale_C1 hM_attr.1.1 hM_attr.1.2.1 hV₀_diff hW_lip_any
      hW_zero hW_pos hW_unb hV₀_zero hV₀_bounds hV₀_lie
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hMc_ne
    refine ⟨fun _ ↦ (0 : ℝ), ⟨contDiff_const, fun _ _ ↦ rfl, ?_, ?_⟩, ?_⟩
    · intro x hx
      exact absurd (hMc_ne ▸ Set.mem_univ x) hx
    · intro x hx
      exact absurd (hMc_ne ▸ Set.mem_univ x) hx
    · intro α _
      refine ⟨M, hM_attr.1.2.1, fun x hx ↦ absurd (hMc_ne ▸ Set.mem_univ x) hx⟩

/-- **Lyapunov Characterization of Global Attractors**: for a globally Lipschitz vector field `f`
on a finite-dimensional real Hilbert space `H`, a compact invariant set `M ⊆ H` is a global
attractor of the flow generated by `f` if and only if there exists a globally defined `C^1`
uniformly unbounded strict Lyapunov function `V : H → ℝ` for `f` at `M`. -/
theorem isGlobalAttractor_iff_exists_strictLyapunov {f : H → H} {K : ℝ≥0} (hf : LipschitzWith K f)
    {M : Set H} (hM_comp : IsCompact M)
    (hM_inv : IsInvariant (TauCeti.flowOfLipschitz f hf) M) :
    IsGlobalAttractor (TauCeti.flowOfLipschitz f hf) M ↔
      ∃ V : H → ℝ, IsStrictLyapunov f M V ∧
        ∀ α > 0, ∃ K_set : Set H, IsCompact K_set ∧ ∀ x ∉ K_set, α ≤ V x := by
  refine ⟨fun hM_attr ↦ exists_strictLyapunov_of_isGlobalAttractor hf hM_attr, ?_⟩
  rintro ⟨V, hV_lyap, hV_unb⟩
  exact isGlobalAttractor_of_isStrictLyapunov hf hM_comp hM_inv hV_lyap hV_unb

end ConverseLyapunovTheorems

section CohesionFlowCharacterization

variable {N : Type*} [Fintype N] [Nonempty N]

/-- **Lyapunov Characterization for the Cohesion Flow**: a compact invariant subset `M ⊆ X` of
preimputations is a global attractor of the cohesion flow `Φ` if and only if there exists a
globally defined `C^1` uniformly unbounded strict Lyapunov function `V : X → ℝ` for `φ` at
`M`. -/
theorem isGlobalAttractor_cohesionFlow_iff_exists_strictLyapunov (v : Coalition N → ℝ)
    {M : Set (Preimputation N)} (hM_comp : IsCompact M)
    (hM_inv : IsInvariant (cohesionFlow v) M) :
    IsGlobalAttractor (cohesionFlow v) M ↔
      ∃ V : Preimputation N → ℝ,
        IsStrictLyapunov (cohesionField v) M V ∧ IsUniformlyUnboundedOn V Set.univ := by
  rw [cohesionFlow_def] at hM_inv ⊢
  rw [isGlobalAttractor_iff_exists_strictLyapunov (lipschitzWith_cohesionField v) hM_comp hM_inv]
  constructor
  · rintro ⟨V, hV_lyap, hV_unb⟩
    refine ⟨V, hV_lyap, fun α hα ↦ ?_⟩
    obtain ⟨K_set, hK_comp, hK_unb⟩ := hV_unb α hα
    exact ⟨K_set, Set.subset_univ _, hK_comp, fun x hx ↦ hK_unb x hx.2⟩
  · rintro ⟨V, hV_lyap, hV_unb⟩
    refine ⟨V, hV_lyap, fun α hα ↦ ?_⟩
    obtain ⟨K_set, _, hK_comp, hK_unb⟩ := hV_unb α hα
    exact ⟨K_set, hK_comp, fun x hx ↦ hK_unb x ⟨Set.mem_univ x, hx⟩⟩

end CohesionFlowCharacterization

end Papers.arxiv_2507_02918
