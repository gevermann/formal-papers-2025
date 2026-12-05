module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A
   forward-reflected-anchored-backward splitting algorithm with double inertial effects for
   solving non-monotone inclusion problems", arXiv:2503.08432, https://arxiv.org/abs/2503.08432.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08432.Algorithm
public import PaperLib.Geometry.Euclidean.MedialAxis

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.PSeries
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Papers.arxiv_2503_08432.Lyapunov
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Boundedness and Strong Convergence of Double-Inertial FRAB Splitting

Formalization of Assumption 3.1, Lemma 3.4 (boundedness of iterates), and Theorem 3.1 (strong
convergence to the nearest-point projection onto $\mathrm{zer}(F + G)$) from Section 3 of
`main.tex` (`arXiv:2503.08432`).

## Main declarations

- `isBounded_range_frabIter`: Lemma 3.4, proving boundedness of the FRAB
  sequence under Assumption 3.1 and $\lim_{k\to\infty}\lambda_k = 0$.
- `tendsto_frabIter_nearestPointProj`: Theorem 3.1, proving strong convergence of $\{u_k\}$ to
  $P_{\mathrm{zer}(F+G)}(w^*)$ when additionally $\sum_{k=0}^\infty \lambda_k = \infty$.
- `exists_nontrivial_nonmonotone_frab_witness`: joint satisfiability witness on a genuinely
  non-monotone ($\mu_F = -1 < 0$) inclusion problem.
- `assumption_neg_muF_counterexample`: explicit counterexample disproving the literal $-\mu_F$
  sign misprint in Assumption 3.1(1).

## Source correspondence

Formalizes Section 3 of `main.tex`
(`arXiv:2503.08432`):
- Assumption 3.1: explicit hypotheses on `isBounded_range_frabIter` and
  `tendsto_frabIter_nearestPointProj`.
- Lemma 3.4: `isBounded_range_frabIter`.
- Theorem 3.1 (lines 567–569): `tendsto_frabIter_nearestPointProj`.

## Formalization Notes

1. Assumption 3.1(1) (line 386 of `main.tex`) prints `maximal $-\mu_F$ monotone` as a sign typo
   for `maximal $\mu_F$-monotone` (used at lines 411, 440, 528, 708 together with
   $\mu_F + \mu_G \ge 0$ and $1 + \gamma\mu_F > 0$); see `assumption_neg_muF_counterexample`.
2. In the proof of Theorem 3.1 (lines 625–637), the paper defines time-varying $r_k, q_k$ and
   omits two remainder terms when passing from `\eqref{nam1}` to `\eqref{eq3.26}`. Using
   constant Lyapunov weights (`lyapEnergy` in `Lyapunov.lean`) together with the sharp bound
   $(-\theta_2) < 1 - 2\theta_1 - \gamma L$ closes the two-step descent cleanly.
-/

public section

open Bornology Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2503_08432

private lemma exists_strictMono_liminf_pos_of_limsup_pos {f : ℕ → ℝ} {B : ℝ}
    (hf_bd : ∀ i, |f i| ≤ B) (hpos : 0 < limsup f atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ 0 < liminf (fun n ↦ f (ψ n)) atTop := by
  let L_s : ℝ := limsup f atTop
  have hcobd : IsCoboundedUnder (· ≤ ·) atTop f :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun i ↦ (abs_le.mp (hf_bd i)).1)
  have hfreq : ∀ n : ℕ, ∃ᶠ i in atTop, L_s - 1 / ((n : ℝ) + 1) < f i := fun n ↦
    frequently_lt_of_lt_limsup hcobd
      (by
        have hpos_n : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        dsimp only [L_s]
        linarith)
  let step : ℕ → ℕ → ℕ := fun n prev ↦
    Classical.choose (Filter.frequently_atTop.mp (hfreq (n + 1)) (prev + 1))
  let ψ : ℕ → ℕ := Nat.rec
    (Classical.choose (Filter.frequently_atTop.mp (hfreq 0) 0)) step
  have hψ_lt : ∀ n, ψ n < ψ (n + 1) := fun n ↦ by
    have hs := (Classical.choose_spec (Filter.frequently_atTop.mp (hfreq (n + 1)) (ψ n + 1))).1
    change ψ n < step n (ψ n)
    dsimp only [step]
    omega
  have hψ_val : ∀ n : ℕ, L_s - 1 / ((n : ℝ) + 1) < f (ψ n) := fun n ↦ by
    match n with
    | 0 =>
      exact (Classical.choose_spec (Filter.frequently_atTop.mp (hfreq 0) 0)).2
    | m + 1 =>
      exact (Classical.choose_spec (Filter.frequently_atTop.mp (hfreq (m + 1)) (ψ m + 1))).2
  refine ⟨ψ, strictMono_nat_of_lt_succ hψ_lt, ?_⟩
  have hhalf : 0 < L_s / 2 := by dsimp only [L_s]; linarith
  have hev : ∀ᶠ n in atTop, L_s / 2 ≤ f (ψ n) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / L_s)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 / L_s < (n : ℝ) + 1 := hN.trans (by exact_mod_cast (by omega : N < n + 1))
    have h2 : 1 / ((n : ℝ) + 1) < L_s / 2 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2), div_lt_iff₀ hpos] at *
      linarith
    linarith [hψ_val n]
  have hcobd' : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ f (ψ n)) :=
    isCoboundedUnder_ge_of_eventually_le atTop
      (Eventually.of_forall fun n ↦ (abs_le.mp (hf_bd (ψ n))).2)
  exact lt_of_lt_of_le hhalf (le_liminf_of_le hcobd' hev)

section ConvergenceTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma zeroSet_opAdd_isClosed_convex
    {F : H → Set H} {G : H → H} {μ_F μ_G : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G)
    (hμ_sum : 0 ≤ μ_F + μ_G) :
    IsClosed (zeroSet (opAdd F (ofFun G))) ∧ Convex ℝ (zeroSet (opAdd F (ofFun G))) := by
  have hsum_gen : IsMaximalGenMonotone (μ_F + μ_G) (opAdd F (ofFun G)) :=
    isMaximalGenMonotone_add_ofFun hF hG_mono hG_lip
  rcases eq_or_lt_of_le hμ_sum with hzero | hpos
  · have hsum_max : IsMaximalMonotone (opAdd F (ofFun G)) := by
      have h1 := isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id.mp hsum_gen
      rw [← hzero] at h1
      have hop : opAdd (opAdd F (ofFun G)) (ofFun fun x : H ↦ -((0 : ℝ) • x)) =
          opAdd F (ofFun G) := by
        funext x; ext w
        simp [mem_opAdd_iff, mem_ofFun_iff]
      rwa [hop] at h1
    exact ⟨hsum_max.isClosed_zeroSet, hsum_max.convex_zeroSet⟩
  · by_cases hne : (zeroSet (opAdd F (ofFun G))).Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      have heq_sing : zeroSet (opAdd F (ofFun G)) = {u₀} := by
        apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hu₀)
        intro u hu
        rw [mem_singleton_iff]
        have h1 := (isGenMonotone_iff.mp hsum_gen.isGenMonotone)
          (mem_zeroSet_iff.mp hu) (mem_zeroSet_iff.mp hu₀)
        simp only [sub_self, inner_zero_right] at h1
        have hzero_sq : (μ_F + μ_G) * ‖u - u₀‖ ^ 2 = 0 :=
          le_antisymm h1 (mul_nonneg hpos.le (sq_nonneg _))
        have hnorm_zero : ‖u - u₀‖ = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero_sq).resolve_left hpos.ne')
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
      rw [heq_sing]
      exact ⟨isClosed_singleton, convex_singleton u₀⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact ⟨isClosed_empty, convex_empty⟩

private lemma mem_zeroSet_of_frab_subseq_weak_limit
    {F : H → Set H} {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    {wStar u₀ u₁ u₂ : H}
    (hubdd : Bornology.IsBounded (Set.range (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂)))
    {idx : ℕ → ℕ} {uBar : H}
    (hdiff_32 : Tendsto (fun m ↦ ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 3) -
      frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 2)‖) atTop (𝓝 0))
    (hdiff_21 : Tendsto (fun m ↦ ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 2) -
      frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 1)‖) atTop (𝓝 0))
    (hzu3 : Tendsto (fun m ↦ ‖(lam (idx m + 2) • wStar + (1 - lam (idx m + 2)) •
      (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 2) +
        θ₁ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 2) -
          frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 1)) +
        θ₂ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 1) -
          frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m)))) -
      frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 3)‖) atTop (𝓝 0))
    (hweak : Tendsto (fun m ↦ toWeakSpace ℝ H
      (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (idx m + 2))) atTop (𝓝 (toWeakSpace ℝ H uBar))) :
    uBar ∈ zeroSet (opAdd F (ofFun G)) := by
  let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
  obtain ⟨M_u, hM_u⟩ := isBounded_iff_forall_norm_le.mp hubdd
  have hu_norm : ∀ k, ‖u k‖ ≤ M_u := fun k ↦ hM_u (u k) ⟨k, rfl⟩
  have hM_u_nn : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_norm 0)
  have hsum_gen : IsMaximalGenMonotone (μ_F + μ_G) (opAdd F (ofFun G)) :=
    isMaximalGenMonotone_add_ofFun hF hG_mono hG_lip
  rw [mem_zeroSet_iff]
  refine (isMaximalGenMonotone_iff_maximally_related hsum_gen.isGenMonotone).mp
    hsum_gen uBar 0 ?_
  intro x y hy
  have hyF : y - G x ∈ F x := by
    rw [mem_opAdd_iff] at hy
    obtain ⟨v, hv, w, hw, rfl⟩ := hy
    rw [mem_ofFun_iff] at hw
    subst hw
    simpa only [add_sub_cancel_right] using hv
  have hweak_u3 : Tendsto (fun m ↦ toWeakSpace ℝ H (u (idx m + 3))) atTop
      (𝓝 (toWeakSpace ℝ H uBar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
    intro f
    have hdiff_f : Tendsto (fun m ↦ f (u (idx m + 3) - u (idx m + 2))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m ↦ f.le_opNorm _)
        (by simpa only [mul_zero] using hdiff_32.const_mul ‖f‖)
    have hweak' : Tendsto (fun m ↦ f (u (idx m + 2))) atTop (𝓝 (f uBar)) := hweak f
    simpa only [map_sub, add_sub_cancel, add_zero] using hweak'.add hdiff_f
  have hinner_y : Tendsto (fun m ↦ ⟪y, x - u (idx m + 3)⟫_ℝ) atTop (𝓝 ⟪y, x - uBar⟫_ℝ) := by
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_u3) (innerSL ℝ y)
    simp only [innerSL_apply_apply] at h1
    have h2 : Tendsto (fun m ↦ ⟪y, x⟫_ℝ - ⟪y, u (idx m + 3)⟫_ℝ) atTop
        (𝓝 (⟪y, x⟫_ℝ - ⟪y, uBar⟫_ℝ)) := tendsto_const_nhds.sub h1
    simpa only [← inner_sub_right] using h2
  have hinner_norm : Tendsto (fun m ↦ ⟪x - uBar, uBar - u (idx m + 3)⟫_ℝ) atTop (𝓝 0) := by
    have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_u3)
      (innerSL ℝ (x - uBar))
    simp only [innerSL_apply_apply] at h1
    have h2 : Tendsto (fun m ↦ ⟪x - uBar, uBar⟫_ℝ - ⟪x - uBar, u (idx m + 3)⟫_ℝ) atTop
        (𝓝 (⟪x - uBar, uBar⟫_ℝ - ⟪x - uBar, uBar⟫_ℝ)) := tendsto_const_nhds.sub h1
    simpa only [← inner_sub_right, sub_self] using h2
  let wSeq : ℕ → H := fun m ↦
    u (idx m + 2) + θ₁ • (u (idx m + 2) - u (idx m + 1)) +
      θ₂ • (u (idx m + 1) - u (idx m))
  let zSeq : ℕ → H := fun m ↦ lam (idx m + 2) • wStar + (1 - lam (idx m + 2)) • wSeq m
  let ySeq : ℕ → H := fun m ↦
    zSeq m - γ • G (u (idx m + 2)) -
      (γ * (1 - lam (idx m + 2))) • (G (u (idx m + 2)) - G (u (idx m + 1)))
  have h_ineq_m : ∀ m,
      ⟪G (u (idx m + 3)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ +
        (1 - lam (idx m + 2)) *
          ⟪G (u (idx m + 1)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ +
        γ⁻¹ * ⟪zSeq m - u (idx m + 3), x - u (idx m + 3)⟫_ℝ +
        (μ_F + μ_G) * ‖x - u (idx m + 3)‖ ^ 2 ≤
      ⟪y, x - u (idx m + 3)⟫_ℝ := fun m ↦ by
    have hFu3 : γ⁻¹ • (ySeq m - u (idx m + 3)) ∈ F (u (idx m + 3)) := by
      rw [show u (idx m + 3) = resolvent F γ (ySeq m) from rfl]
      exact hF.sub_resolvent_mem hγ₀ hγμ (ySeq m)
    have hmonoF := (isGenMonotone_iff.mp hF.isGenMonotone) hyF hFu3
    have hmonoG : μ_G * ‖x - u (idx m + 3)‖ ^ 2 ≤
        ⟪x - u (idx m + 3), G x - G (u (idx m + 3))⟫_ℝ :=
      (isGenMonotone_iff.mp hG_mono) rfl rfl
    have hscaled := mul_le_mul_of_nonneg_left hmonoF hγ₀.le
    have halg : γ * ⟪x - u (idx m + 3), (y - G x) - γ⁻¹ • (ySeq m - u (idx m + 3))⟫_ℝ =
        γ * ⟪y, x - u (idx m + 3)⟫_ℝ -
          γ * ⟪G (u (idx m + 3)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ -
          γ * (1 - lam (idx m + 2)) *
            ⟪G (u (idx m + 1)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ -
          ⟪zSeq m - u (idx m + 3), x - u (idx m + 3)⟫_ℝ -
          γ * ⟪x - u (idx m + 3), G x - G (u (idx m + 3))⟫_ℝ := by
      have hyseq : ySeq m - u (idx m + 3) =
          (zSeq m - u (idx m + 3)) + (-(γ • G (u (idx m + 2)))) +
            (γ * (1 - lam (idx m + 2))) • (G (u (idx m + 1)) - G (u (idx m + 2))) := by
        dsimp only [ySeq]
        rw [show G (u (idx m + 2)) - G (u (idx m + 1)) =
          -(G (u (idx m + 1)) - G (u (idx m + 2))) by abel, smul_neg, sub_neg_eq_add]
        abel
      have hsplit : (y - G x) - γ⁻¹ • (ySeq m - u (idx m + 3)) =
          y + (-(G x - G (u (idx m + 3)))) + (-(G (u (idx m + 3)) - G (u (idx m + 2)))) +
            (-(G (u (idx m + 2)))) + (-(γ⁻¹ • (ySeq m - u (idx m + 3)))) := by abel
      rw [hsplit, hyseq]
      simp only [inner_add_right, inner_neg_right, real_inner_smul_right]
      rw [real_inner_comm (x - u (idx m + 3)) y,
        real_inner_comm (x - u (idx m + 3)) (G (u (idx m + 3)) - G (u (idx m + 2))),
        real_inner_comm (x - u (idx m + 3)) (G (u (idx m + 1)) - G (u (idx m + 2))),
        real_inner_comm (x - u (idx m + 3)) (zSeq m - u (idx m + 3))]
      field_simp [hγ₀.ne']
      ring
    have hdiv : γ * ⟪x - u (idx m + 3), (y - G x) - γ⁻¹ • (ySeq m - u (idx m + 3))⟫_ℝ +
        γ * ⟪x - u (idx m + 3), G x - G (u (idx m + 3))⟫_ℝ =
        γ * (⟪y, x - u (idx m + 3)⟫_ℝ -
          ⟪G (u (idx m + 3)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ -
          (1 - lam (idx m + 2)) *
            ⟪G (u (idx m + 1)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ -
          γ⁻¹ * ⟪zSeq m - u (idx m + 3), x - u (idx m + 3)⟫_ℝ) := by
      rw [halg]
      field_simp [hγ₀.ne']
      ring
    have hsum_scaled : γ * ((μ_F + μ_G) * ‖x - u (idx m + 3)‖ ^ 2) ≤
        γ * (⟪y, x - u (idx m + 3)⟫_ℝ -
          ⟪G (u (idx m + 3)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ -
          (1 - lam (idx m + 2)) *
            ⟪G (u (idx m + 1)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ -
          γ⁻¹ * ⟪zSeq m - u (idx m + 3), x - u (idx m + 3)⟫_ℝ) := by
      have hG_scaled := mul_le_mul_of_nonneg_left hmonoG hγ₀.le
      linarith
    have hcancel := (mul_le_mul_iff_of_pos_left hγ₀).mp hsum_scaled
    linarith
  let M_x : ℝ := ‖x‖ + M_u
  have hMx : ∀ m, ‖x - u (idx m + 3)‖ ≤ M_x := fun m ↦
    (norm_sub_le _ _).trans (add_le_add le_rfl (hu_norm _))
  have ht1 : Tendsto (fun m ↦ ⟪G (u (idx m + 3)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_)
      (by simpa only [mul_zero, zero_mul] using (hdiff_32.const_mul (L : ℝ)).mul_const M_x)
    have hlip : ‖G (u (idx m + 3)) - G (u (idx m + 2))‖ ≤
        (L : ℝ) * ‖u (idx m + 3) - u (idx m + 2)‖ := by
      simpa only [dist_eq_norm] using hG_lip.dist_le_mul _ _
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hlip (hMx m) (norm_nonneg _) (by positivity))
  have ht2 : Tendsto (fun m ↦ (1 - lam (idx m + 2)) *
      ⟪G (u (idx m + 1)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_)
      (by simpa only [mul_zero, zero_mul] using (hdiff_21.const_mul (L : ℝ)).mul_const M_x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sub_pos.mpr (hlam₁ _))]
    have h1lk : 1 - lam (idx m + 2) ≤ 1 := by linarith [hlam₀ (idx m + 2)]
    have hlip : ‖G (u (idx m + 1)) - G (u (idx m + 2))‖ ≤
        (L : ℝ) * ‖u (idx m + 2) - u (idx m + 1)‖ := by
      rw [norm_sub_rev (u (idx m + 2))]
      simpa only [dist_eq_norm] using hG_lip.dist_le_mul _ _
    calc (1 - lam (idx m + 2)) *
          |⟪G (u (idx m + 1)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ|
        ≤ 1 * (‖G (u (idx m + 1)) - G (u (idx m + 2))‖ * ‖x - u (idx m + 3)‖) :=
            mul_le_mul h1lk (abs_real_inner_le_norm _ _) (abs_nonneg _) zero_le_one
      _ ≤ (L : ℝ) * ‖u (idx m + 2) - u (idx m + 1)‖ * M_x := by
            rw [one_mul]; exact mul_le_mul hlip (hMx m) (norm_nonneg _) (by positivity)
  have ht3 : Tendsto (fun m ↦ γ⁻¹ * ⟪zSeq m - u (idx m + 3), x - u (idx m + 3)⟫_ℝ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_)
      (by simpa only [mul_zero, zero_mul] using (hzu3.const_mul γ⁻¹).mul_const M_x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hγ₀)]
    calc γ⁻¹ * |⟪zSeq m - u (idx m + 3), x - u (idx m + 3)⟫_ℝ|
        ≤ γ⁻¹ * (‖zSeq m - u (idx m + 3)‖ * M_x) :=
          mul_le_mul_of_nonneg_left
            ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hMx m) (norm_nonneg _)))
            (inv_nonneg.mpr hγ₀.le)
      _ = γ⁻¹ * ‖zSeq m - u (idx m + 3)‖ * M_x := by ring
  have hnorm_sq_lb : ∀ m,
      (μ_F + μ_G) * ‖x - uBar‖ ^ 2 + 2 * (μ_F + μ_G) * ⟪x - uBar, uBar - u (idx m + 3)⟫_ℝ ≤
        (μ_F + μ_G) * ‖x - u (idx m + 3)‖ ^ 2 := fun m ↦ by
    have hsq : ‖x - u (idx m + 3)‖ ^ 2 =
        ‖x - uBar‖ ^ 2 + 2 * ⟪x - uBar, uBar - u (idx m + 3)⟫_ℝ + ‖uBar - u (idx m + 3)‖ ^ 2 := by
      rw [show x - u (idx m + 3) = (x - uBar) + (uBar - u (idx m + 3)) by abel,
        norm_add_sq_real]
    nlinarith [mul_nonneg hμ_sum (sq_nonneg ‖uBar - u (idx m + 3)‖)]
  have h_lhs_tendsto : Tendsto (fun m ↦
      ⟪G (u (idx m + 3)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ +
        (1 - lam (idx m + 2)) *
          ⟪G (u (idx m + 1)) - G (u (idx m + 2)), x - u (idx m + 3)⟫_ℝ +
        γ⁻¹ * ⟪zSeq m - u (idx m + 3), x - u (idx m + 3)⟫_ℝ +
        ((μ_F + μ_G) * ‖x - uBar‖ ^ 2 +
          2 * (μ_F + μ_G) * ⟪x - uBar, uBar - u (idx m + 3)⟫_ℝ))
      atTop (𝓝 ((μ_F + μ_G) * ‖x - uBar‖ ^ 2)) := by
    simpa only [zero_add, add_zero, mul_zero] using
      ((ht1.add ht2).add ht3).add
        (tendsto_const_nhds.add (hinner_norm.const_mul (2 * (μ_F + μ_G))))
  have h_final := le_of_tendsto_of_tendsto' h_lhs_tendsto hinner_y fun m ↦
    (add_le_add_right (hnorm_sq_lb m) _).trans (h_ineq_m m)
  rw [show uBar - x = -(x - uBar) by abel, show (0 : H) - y = -y by abel,
    norm_neg, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm]
  exact h_final

private lemma limsup_aSeq_le_zero_of_subseq
    {F : H → Set H} {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    {wStar u₀ u₁ u₂ uStar : H}
    (huStar_vi : ∀ y ∈ zeroSet (opAdd F (ofFun G)), ⟪wStar - uStar, y - uStar⟫_ℝ ≤ 0)
    (hubdd : Bornology.IsBounded (Set.range (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂)))
    {M_u M_w B_a M_Q : ℝ}
    (hu_norm : ∀ k, ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ k‖ ≤ M_u)
    (hw_bdd : ∀ k,
      ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 2) +
        θ₁ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 2) -
          frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 1)) +
        θ₂ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 1) -
          frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ k)‖ ≤ M_w)
    (k₀ : ℕ)
    (hk₀ : ∀ k ≥ k₀,
      lam (k + 2) * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ)) ≤ lyapA2 L γ θ₁ θ₂ / 8 ∧
      lam (k + 2) * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) ≤
        lyapA2 L γ θ₁ θ₂ / 4)
    (huStar_mem : uStar ∈ zeroSet (opAdd F (ofFun G)))
    (hQ_nn : ∀ j, 0 ≤ lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar
      (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂) (k₀ + j))
    (hQ_le : ∀ j, lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar
      (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂) (k₀ + j) ≤ M_Q)
    (ha_abs : ∀ k,
      |lam (k + 2) * ‖wStar - uStar‖ ^ 2 +
        2 * (1 - lam (k + 2)) *
          ⟪wStar - uStar,
            (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 2) +
              θ₁ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 2) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 1)) +
              θ₂ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 1) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ k)) - uStar⟫_ℝ +
        2 * (1 - lam (k + 2)) * ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 3) - wStar‖ *
          ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 3) -
            (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 2) +
              θ₁ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 2) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 1)) +
              θ₂ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k + 1) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ k))‖| ≤ B_a)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hliminf : 0 ≤ liminf (fun i ↦
      lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar
        (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂) (k₀ + (φ i + 1)) -
      lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar
        (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂) (k₀ + φ i)) atTop) :
    limsup (fun i ↦
      lam (k₀ + φ i + 2) * ‖wStar - uStar‖ ^ 2 +
        2 * (1 - lam (k₀ + φ i + 2)) *
          ⟪wStar - uStar,
            (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 2) +
              θ₁ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 2) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 1)) +
              θ₂ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 1) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i))) - uStar⟫_ℝ +
        2 * (1 - lam (k₀ + φ i + 2)) *
          ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 3) - wStar‖ *
          ‖frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 3) -
            (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 2) +
              θ₁ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 2) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 1)) +
              θ₂ • (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i + 1) -
                frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂ (k₀ + φ i)))‖) atTop ≤ 0 := by
  let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
  let Q : ℕ → ℝ := lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u
  let wSeq : ℕ → H := fun k ↦
    u (k + 2) + θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)
  let aSeq : ℕ → ℝ := fun k ↦
    lam (k + 2) * ‖wStar - uStar‖ ^ 2 +
      2 * (1 - lam (k + 2)) * ⟪wStar - uStar, wSeq k - uStar⟫_ℝ +
      2 * (1 - lam (k + 2)) * ‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖
  let φ' : ℕ → ℕ := fun i ↦ k₀ + φ i
  have hφ' : StrictMono φ' := fun _ _ h ↦ Nat.add_lt_add_left (hφ h) k₀
  obtain ⟨ha2, _, _, _, _⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  have hM_Q_nn : 0 ≤ M_Q := (hQ_nn 0).trans (hQ_le 0)
  have hM_u_nn : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_norm 0)
  have hM_w_nn : 0 ≤ M_w := (norm_nonneg (wSeq 0)).trans (hw_bdd 0)
  have hlam_shift_zero : Tendsto (fun k ↦ lam (k + 2)) atTop (𝓝 0) :=
    hlam_zero.comp (tendsto_add_atTop_nat 2)
  have hlam_φ : Tendsto (fun i ↦ lam (φ' i + 2)) atTop (𝓝 0) :=
    hlam_shift_zero.comp hφ'.tendsto_atTop
  have h1lam_φ : Tendsto (fun i ↦ 1 - lam (φ' i + 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hlam_φ
  have hrem_zero : Tendsto (fun i ↦ lam (φ' i + 2) * (aSeq (φ' i) - Q (φ' i))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_)
      (by simpa only [zero_mul] using hlam_φ.mul_const (B_a + M_Q))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hlam₀ (φ' i + 2))]
    have habs_diff : |aSeq (φ' i) - Q (φ' i)| ≤ B_a + M_Q := by
      have h1 : |Q (φ' i)| ≤ M_Q := by
        rw [abs_of_nonneg (hQ_nn (φ i))]
        exact hQ_le (φ i)
      exact (abs_sub _ _).trans (add_le_add (ha_abs (φ' i)) h1)
    exact mul_le_mul_of_nonneg_left habs_diff (hlam₀ (φ' i + 2)).le
  let D : ℕ → ℝ := fun i ↦
    (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (φ' i + 3) - u (φ' i + 2)‖ ^ 2 +
      (1 - lam (φ' i + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
        (‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2 + ‖u (φ' i + 1) - u (φ' i)‖ ^ 2)
  have hD_nn : ∀ i, 0 ≤ D i := fun i ↦ by
    dsimp only [D]
    have : 0 ≤ 1 - lam (φ' i + 2) := by linarith [hlam₁ (φ' i + 2)]
    positivity
  have hD_le : ∀ i,
      D i ≤ -(Q (φ' i + 1) - Q (φ' i)) +
        lam (φ' i + 2) * (aSeq (φ' i) + (-θ₂) * ‖u (φ' i + 1) - uStar‖ ^ 2 - Q (φ' i)) := by
    intro i
    obtain ⟨hd32, hd21⟩ := hk₀ (φ' i) (Nat.le_add_right k₀ (φ i))
    have hstep := lyap_step_ineq hF hG_mono hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
      hθ₂_lower hθ₂₀ hγμ hlam₀ hlam₁ huStar_mem wStar u₀ u₁ u₂ (φ' i) hd32 hd21
    dsimp only at hstep
    dsimp only [D, Q, aSeq, wSeq]
    linarith
  let B_prev : ℝ := (-θ₂) * (M_u + ‖uStar‖) ^ 2
  have hrem2_zero : Tendsto (fun i ↦ lam (φ' i + 2) *
      (aSeq (φ' i) + (-θ₂) * ‖u (φ' i + 1) - uStar‖ ^ 2 - Q (φ' i))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_)
      (by simpa only [zero_mul] using hlam_φ.mul_const (B_a + B_prev + M_Q))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hlam₀ (φ' i + 2))]
    have hprev_bd : |(-θ₂) * ‖u (φ' i + 1) - uStar‖ ^ 2| ≤ B_prev := by
      rw [abs_of_nonneg (mul_nonneg (neg_nonneg.mpr hθ₂₀) (sq_nonneg _))]
      have h1 : ‖u (φ' i + 1) - uStar‖ ≤ M_u + ‖uStar‖ :=
        (norm_sub_le _ _).trans (add_le_add (hu_norm _) le_rfl)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) h1 2) (neg_nonneg.mpr hθ₂₀)
    have h1 : |Q (φ' i)| ≤ M_Q := by
      rw [abs_of_nonneg (hQ_nn (φ i))]
      exact hQ_le (φ i)
    have habs_diff : |aSeq (φ' i) + (-θ₂) * ‖u (φ' i + 1) - uStar‖ ^ 2 - Q (φ' i)| ≤
        B_a + B_prev + M_Q := by
      have htri1 := abs_sub (aSeq (φ' i) + (-θ₂) * ‖u (φ' i + 1) - uStar‖ ^ 2) (Q (φ' i))
      have htri2 := abs_add_le (aSeq (φ' i)) ((-θ₂) * ‖u (φ' i + 1) - uStar‖ ^ 2)
      linarith [ha_abs (φ' i)]
    exact mul_le_mul_of_nonneg_left habs_diff (hlam₀ (φ' i + 2)).le
  have hD_zero : Tendsto D atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    have hq_bd : IsBoundedUnder (· ≥ ·) atTop (fun i ↦ Q (φ' i + 1) - Q (φ' i)) :=
      isBoundedUnder_of_eventually_ge (a := -M_Q) (Eventually.of_forall fun i ↦ by
        have h1 : 0 ≤ Q (φ' i + 1) := by simpa only [Nat.add_assoc, φ'] using hQ_nn (φ i + 1)
        have h2 : Q (φ' i) ≤ M_Q := hQ_le (φ i)
        linarith)
    have hliminf' : 0 ≤ liminf (fun i ↦ Q (φ' i + 1) - Q (φ' i)) atTop := by
      simpa only [φ', Nat.add_assoc] using hliminf
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (eventually_lt_of_lt_liminf (by linarith : -(ε / 2) < liminf _ atTop) hq_bd)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.mp hrem2_zero).2 (ε / 2) hε2)
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD_nn i)]
    have h1 := hN₁ i (le_of_max_le_left hi)
    have h2 := hN₂ i (le_of_max_le_right hi)
    linarith [hD_le i]
  have hdiff_32 : Tendsto (fun i ↦ ‖u (φ' i + 3) - u (φ' i + 2)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun i ↦ ‖u (φ' i + 3) - u (φ' i + 2)‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
        (by simpa only [zero_div] using hD_zero.div_const (lyapA2 L γ θ₁ θ₂ / 8))
      rw [le_div_iff₀ (by positivity)]
      have h1 : 0 ≤ (1 - lam (φ' i + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
          (‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2 + ‖u (φ' i + 1) - u (φ' i)‖ ^ 2) := by
        have : 0 ≤ 1 - lam (φ' i + 2) := by linarith [hlam₁ (φ' i + 2)]
        positivity
      have : (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (φ' i + 3) - u (φ' i + 2)‖ ^ 2 ≤ D i := by
        dsimp only [D]; linarith
      linarith
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have htail_zero : Tendsto (fun i ↦ (1 - lam (φ' i + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
      (‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2 + ‖u (φ' i + 1) - u (φ' i)‖ ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) hD_zero
    · have : 0 ≤ 1 - lam (φ' i + 2) := by linarith [hlam₁ (φ' i + 2)]
      positivity
    · have hnn : 0 ≤ (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (φ' i + 3) - u (φ' i + 2)‖ ^ 2 := by positivity
      dsimp only [D]; linarith
  have hsum_sq_zero : Tendsto (fun i ↦
      ‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2 + ‖u (φ' i + 1) - u (φ' i)‖ ^ 2) atTop (𝓝 0) := by
    have hprod := h1lam_φ.mul_const (lyapA2 L γ θ₁ θ₂ / 8)
    have hhalf_pos : 0 < (1 / 2 : ℝ) * (lyapA2 L γ θ₁ θ₂ / 8) := by positivity
    have hev_pos : ∀ᶠ i in atTop,
        (1 / 2 : ℝ) * (lyapA2 L γ θ₁ θ₂ / 8) ≤ (1 - lam (φ' i + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) :=
      ((tendsto_order.mp hprod).1 _ (by simp only [one_mul]; linarith)).mono fun _ h ↦ h.le
    rw [Metric.tendsto_atTop] at htail_zero ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev_pos
    obtain ⟨N₂, hN₂⟩ := htail_zero (ε * ((1 / 2 : ℝ) * (lyapA2 L γ θ₁ θ₂ / 8))) (by positivity)
    refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
    have h1 := hN₁ i (le_of_max_le_left hi)
    have h2 := hN₂ i (le_of_max_le_right hi)
    have hnn : 0 ≤ ‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2 + ‖u (φ' i + 1) - u (φ' i)‖ ^ 2 := by
      positivity
    have h1lk_nn : 0 ≤ 1 - lam (φ' i + 2) := by linarith [hlam₁ (φ' i + 2)]
    have htail_nn : 0 ≤ (1 - lam (φ' i + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
        (‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2 + ‖u (φ' i + 1) - u (φ' i)‖ ^ 2) := by
      have : 0 ≤ lyapA2 L γ θ₁ θ₂ / 8 := by positivity
      exact mul_nonneg (mul_nonneg h1lk_nn this) hnn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nn] at h2
    have hmul_le : ((1 / 2 : ℝ) * (lyapA2 L γ θ₁ θ₂ / 8)) *
        (‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2 + ‖u (φ' i + 1) - u (φ' i)‖ ^ 2) <
        ((1 / 2 : ℝ) * (lyapA2 L γ θ₁ θ₂ / 8)) * ε :=
      ((mul_le_mul_of_nonneg_right h1 hnn).trans_lt h2).trans_eq (mul_comm _ _)
    exact (mul_lt_mul_iff_of_pos_left hhalf_pos).mp hmul_le
  have hdiff_21 : Tendsto (fun i ↦ ‖u (φ' i + 2) - u (φ' i + 1)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun i ↦ ‖u (φ' i + 2) - u (φ' i + 1)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun i ↦ le_add_of_nonneg_right (sq_nonneg _)) hsum_sq_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hdiff_10 : Tendsto (fun i ↦ ‖u (φ' i + 1) - u (φ' i)‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun i ↦ ‖u (φ' i + 1) - u (φ' i)‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _)
        (fun i ↦ le_add_of_nonneg_left (sq_nonneg _)) hsum_sq_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hwu_zero : Tendsto (fun i ↦ ‖wSeq (φ' i) - u (φ' i + 2)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa only [mul_zero, add_zero] using
        (hdiff_21.const_mul θ₁).add (hdiff_10.const_mul |θ₂|))
    have hsub : wSeq (φ' i) - u (φ' i + 2) =
        θ₁ • (u (φ' i + 2) - u (φ' i + 1)) + θ₂ • (u (φ' i + 1) - u (φ' i)) := by
      dsimp only [wSeq]; abel
    rw [hsub]
    calc ‖θ₁ • (u (φ' i + 2) - u (φ' i + 1)) + θ₂ • (u (φ' i + 1) - u (φ' i))‖
        ≤ ‖θ₁ • (u (φ' i + 2) - u (φ' i + 1))‖ + ‖θ₂ • (u (φ' i + 1) - u (φ' i))‖ :=
            norm_add_le _ _
      _ = θ₁ * ‖u (φ' i + 2) - u (φ' i + 1)‖ + |θ₂| * ‖u (φ' i + 1) - u (φ' i)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₁₀, Real.norm_eq_abs]
  have hu3w_zero : Tendsto (fun i ↦ ‖u (φ' i + 3) - wSeq (φ' i)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa only [add_zero] using hdiff_32.add hwu_zero)
    rw [show u (φ' i + 3) - wSeq (φ' i) =
      (u (φ' i + 3) - u (φ' i + 2)) + (u (φ' i + 2) - wSeq (φ' i)) by abel]
    exact (norm_add_le _ _).trans_eq (by rw [norm_sub_rev (wSeq (φ' i))])
  have hzu3_zero : Tendsto (fun i ↦ ‖(lam (φ' i + 2) • wStar +
      (1 - lam (φ' i + 2)) • wSeq (φ' i)) - u (φ' i + 3)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa only [zero_mul, add_zero] using
        (hlam_φ.mul_const (‖wStar‖ + M_w)).add hu3w_zero)
    have hdecomp : (lam (φ' i + 2) • wStar + (1 - lam (φ' i + 2)) • wSeq (φ' i)) - u (φ' i + 3) =
        lam (φ' i + 2) • (wStar - wSeq (φ' i)) + (wSeq (φ' i) - u (φ' i + 3)) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hdecomp]
    calc ‖lam (φ' i + 2) • (wStar - wSeq (φ' i)) + (wSeq (φ' i) - u (φ' i + 3))‖
        ≤ ‖lam (φ' i + 2) • (wStar - wSeq (φ' i))‖ + ‖wSeq (φ' i) - u (φ' i + 3)‖ :=
            norm_add_le _ _
      _ = lam (φ' i + 2) * ‖wStar - wSeq (φ' i)‖ + ‖u (φ' i + 3) - wSeq (φ' i)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hlam₀ _).le, norm_sub_rev (wSeq (φ' i))]
      _ ≤ lam (φ' i + 2) * (‖wStar‖ + M_w) + ‖u (φ' i + 3) - wSeq (φ' i)‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_left
                ((norm_sub_le _ _).trans (add_le_add le_rfl (hw_bdd (φ' i)))) (hlam₀ _).le)
              le_rfl
  have hinner_limsup : limsup (fun i ↦ ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ) atTop ≤ 0 := by
    by_contra hnot
    push Not at hnot
    let B_in : ℝ := ‖wStar - uStar‖ * (M_u + ‖uStar‖)
    have hBin_bd : ∀ i, |⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ| ≤ B_in := fun i ↦
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hu_norm _) le_rfl))
          (norm_nonneg _))
    obtain ⟨ψ, hψ_mono, hψ_pos⟩ := exists_strictMono_liminf_pos_of_limsup_pos hBin_bd hnot
    have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range u)) :=
      TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hubdd
    obtain ⟨uBar, τ, hτ_mono, hweak_uBar⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun j ↦ u (φ' (ψ j) + 2)) fun j ↦ ⟨φ' (ψ j) + 2, rfl⟩
    let idx : ℕ → ℕ := fun m ↦ φ' (ψ (τ m))
    have huBar_mem : uBar ∈ zeroSet (opAdd F (ofFun G)) :=
      mem_zeroSet_of_frab_subseq_weak_limit hF hG_mono hG_lip hμ_sum hγ₀ hγμ hlam₀ hlam₁ hubdd
        (hdiff_32.comp (hψ_mono.comp hτ_mono).tendsto_atTop)
        (hdiff_21.comp (hψ_mono.comp hτ_mono).tendsto_atTop)
        (hzu3_zero.comp (hψ_mono.comp hτ_mono).tendsto_atTop)
        hweak_uBar
    have hlim_val : Tendsto (fun m ↦ ⟪wStar - uStar, u (idx m + 2) - uStar⟫_ℝ) atTop
        (𝓝 ⟪wStar - uStar, uBar - uStar⟫_ℝ) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak_uBar
      have h1 := hweak_uBar (innerSL ℝ (wStar - uStar))
      simp only [innerSL_apply_apply] at h1
      simpa only [inner_sub_right] using h1.sub tendsto_const_nhds
    have hliminf_le : liminf (fun n ↦ ⟪wStar - uStar, u (φ' (ψ n) + 2) - uStar⟫_ℝ) atTop ≤
        ⟪wStar - uStar, uBar - uStar⟫_ℝ := by
      by_contra hlt
      push Not at hlt
      let b : ℝ :=
        (⟪wStar - uStar, uBar - uStar⟫_ℝ +
          liminf (fun n ↦ ⟪wStar - uStar, u (φ' (ψ n) + 2) - uStar⟫_ℝ) atTop) / 2
      have hb_lt : b < liminf (fun n ↦ ⟪wStar - uStar, u (φ' (ψ n) + 2) - uStar⟫_ℝ) atTop := by
        dsimp only [b]; linarith
      have hev := eventually_lt_of_lt_liminf hb_lt
        (isBoundedUnder_of_eventually_ge (a := -B_in)
          (Eventually.of_forall fun n ↦ (abs_le.mp (hBin_bd (ψ n))).1))
      have hb_le : b ≤ ⟪wStar - uStar, uBar - uStar⟫_ℝ :=
        ge_of_tendsto hlim_val (hτ_mono.tendsto_atTop.eventually (hev.mono fun _ h ↦ h.le))
      dsimp only [b] at hb_le
      linarith
    have hle_zero := huStar_vi uBar huBar_mem
    linarith
  have ha_t0 : Tendsto (fun i ↦ lam (φ' i + 2) * ‖wStar - uStar‖ ^ 2) atTop (𝓝 0) :=
    by simpa only [zero_mul] using hlam_φ.mul_const (‖wStar - uStar‖ ^ 2)
  have ha_t2 : Tendsto (fun i ↦ 2 * (1 - lam (φ' i + 2)) * ‖u (φ' i + 3) - wStar‖ *
      ‖u (φ' i + 3) - wSeq (φ' i)‖) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun i ↦ mul_nonneg (mul_nonneg (by linarith [hlam₁ (φ' i + 2)]) (norm_nonneg _))
        (norm_nonneg _))
      (fun i ↦ ?_) (by simpa only [mul_zero] using hu3w_zero.const_mul (2 * (M_u + ‖wStar‖)))
    have h1lk : 1 - lam (φ' i + 2) ≤ 1 := by linarith [hlam₀ (φ' i + 2)]
    have h1 : ‖u (φ' i + 3) - wStar‖ ≤ M_u + ‖wStar‖ :=
      (norm_sub_le _ _).trans (add_le_add (hu_norm _) le_rfl)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)) (norm_nonneg _)
  have ha_t1_diff : Tendsto (fun i ↦ 2 * (1 - lam (φ' i + 2)) *
      ⟪wStar - uStar, wSeq (φ' i) - uStar⟫_ℝ -
      2 * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i ↦ ?_)
      (by simpa only [mul_zero, add_zero] using
        ((hwu_zero.const_mul (2 * ‖wStar - uStar‖)).add
          (hlam_φ.const_mul (2 * (‖wStar - uStar‖ * (M_u + ‖uStar‖))))))
    have hdecomp : 2 * (1 - lam (φ' i + 2)) * ⟪wStar - uStar, wSeq (φ' i) - uStar⟫_ℝ -
        2 * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ =
        2 * (1 - lam (φ' i + 2)) * ⟪wStar - uStar, wSeq (φ' i) - u (φ' i + 2)⟫_ℝ -
          2 * lam (φ' i + 2) * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ := by
      have hi : ⟪wStar - uStar, wSeq (φ' i) - uStar⟫_ℝ =
          ⟪wStar - uStar, wSeq (φ' i) - u (φ' i + 2)⟫_ℝ +
            ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ := by
        rw [← inner_add_right]
        congr 1; abel
      rw [hi]; ring
    rw [hdecomp]
    have h1lk : 1 - lam (φ' i + 2) ≤ 1 := by linarith [hlam₀ (φ' i + 2)]
    have h1lk_nn : 0 ≤ 1 - lam (φ' i + 2) := by linarith [hlam₁ (φ' i + 2)]
    have hb1 : |2 * (1 - lam (φ' i + 2)) * ⟪wStar - uStar, wSeq (φ' i) - u (φ' i + 2)⟫_ℝ| ≤
        2 * ‖wStar - uStar‖ * ‖wSeq (φ' i) - u (φ' i + 2)‖ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two h1lk_nn)]
      have hcs := abs_real_inner_le_norm (wStar - uStar) (wSeq (φ' i) - u (φ' i + 2))
      calc 2 * (1 - lam (φ' i + 2)) * |⟪wStar - uStar, wSeq (φ' i) - u (φ' i + 2)⟫_ℝ|
          ≤ 2 * 1 * (‖wStar - uStar‖ * ‖wSeq (φ' i) - u (φ' i + 2)‖) :=
            mul_le_mul (by linarith) hcs (abs_nonneg _) (by positivity)
        _ = 2 * ‖wStar - uStar‖ * ‖wSeq (φ' i) - u (φ' i + 2)‖ := by ring
    have hb2 : |2 * lam (φ' i + 2) * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ| ≤
        2 * (‖wStar - uStar‖ * (M_u + ‖uStar‖)) * lam (φ' i + 2) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two (hlam₀ (φ' i + 2)).le)]
      have hcs : |⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ| ≤
          ‖wStar - uStar‖ * (M_u + ‖uStar‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hu_norm _) le_rfl))
            (norm_nonneg _))
      calc 2 * lam (φ' i + 2) * |⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ|
          ≤ 2 * lam (φ' i + 2) * (‖wStar - uStar‖ * (M_u + ‖uStar‖)) :=
            mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two (hlam₀ (φ' i + 2)).le)
        _ = 2 * (‖wStar - uStar‖ * (M_u + ‖uStar‖)) * lam (φ' i + 2) := by ring
    exact (abs_sub _ _).trans (add_le_add hb1 hb2)
  have hrem_a : Tendsto (fun i ↦ aSeq (φ' i) - 2 * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ)
      atTop (𝓝 0) := by
    have heq : (fun i ↦ aSeq (φ' i) - 2 * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ) =
        fun i ↦ lam (φ' i + 2) * ‖wStar - uStar‖ ^ 2 +
          (2 * (1 - lam (φ' i + 2)) * ⟪wStar - uStar, wSeq (φ' i) - uStar⟫_ℝ -
            2 * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ) +
          2 * (1 - lam (φ' i + 2)) * ‖u (φ' i + 3) - wStar‖ * ‖u (φ' i + 3) - wSeq (φ' i)‖ := by
      funext i; dsimp only [aSeq]; ring
    rw [heq]
    simpa only [add_zero] using (ha_t0.add ha_t1_diff).add ha_t2
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hε3 : 0 < ε / 3 := by linarith
  have hev1 : ∀ᶠ i in atTop,
      aSeq (φ' i) - 2 * ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ < ε / 3 :=
    (tendsto_order.mp hrem_a).2 (ε / 3) hε3
  have hev2 : ∀ᶠ i in atTop, ⟪wStar - uStar, u (φ' i + 2) - uStar⟫_ℝ < ε / 3 :=
    eventually_lt_of_limsup_lt (by linarith)
      (isBoundedUnder_of_eventually_le (a := ‖wStar - uStar‖ * (M_u + ‖uStar‖))
        (Eventually.of_forall fun i ↦ (abs_le.mp
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hu_norm _) le_rfl))
              (norm_nonneg _)))).2))
  have hev_a : ∀ᶠ i in atTop, aSeq (φ' i) ≤ ε :=
    (hev1.and hev2).mono fun i ⟨h1, h2⟩ ↦ by linarith
  have ha_cobd : IsCoboundedUnder (· ≤ ·) atTop (fun i ↦ aSeq (φ' i)) :=
    isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun i ↦ (abs_le.mp (ha_abs (φ' i))).1)
  exact limsup_le_of_le ha_cobd hev_a

private lemma lyapEnergy_bdd_of_subseq_bound {s lam b : ℕ → ℝ} {c : ℝ}
    (hs : ∀ k, 0 ≤ s k) (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (B : ℝ)
    (hb : ∀ j, b j ≤ B)
    (hrec : ∀ j, s (j + 2) ≤ (1 - lam (j + 1)) * s (j + 1) + lam (j + 1) * (b j + c * s j)) :
    ∃ M ≥ 0, ∀ k, s k ≤ M := by
  let M : ℝ := max (s 0) (max (s 1) (B / (1 - c)))
  have hM_nn : 0 ≤ M := (hs 0).trans (le_max_left _ _)
  have hB_le : B ≤ (1 - c) * M := by
    have h1 : B / (1 - c) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    linarith [(div_le_iff₀ (sub_pos.mpr hc₁)).mp h1]
  refine ⟨M, hM_nn, fun k ↦ ?_⟩
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => exact le_max_left _ _
    | 1 => exact (le_max_left _ _).trans (le_max_right _ _)
    | j + 2 =>
      have hs1 : s (j + 1) ≤ M := ih (j + 1) (by omega)
      have hs0 : s j ≤ M := ih j (by omega)
      have h1l : 0 ≤ 1 - lam (j + 1) := by linarith [hlam₁ (j + 1)]
      have hl : 0 ≤ lam (j + 1) := (hlam₀ (j + 1)).le
      calc s (j + 2)
          ≤ (1 - lam (j + 1)) * s (j + 1) + lam (j + 1) * (b j + c * s j) := hrec j
        _ ≤ (1 - lam (j + 1)) * M + lam (j + 1) * (B + c * M) :=
            add_le_add (mul_le_mul_of_nonneg_left hs1 h1l)
              (mul_le_mul_of_nonneg_left (add_le_add (hb j) (mul_le_mul_of_nonneg_left hs0 hc₀)) hl)
        _ ≤ (1 - lam (j + 1)) * M + lam (j + 1) * ((1 - c) * M + c * M) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add_left hB_le _) hl)
        _ = M := by ring

private lemma tendsto_zero_of_twoStep_saejungYotkaew {s lam a : ℕ → ℝ} {c M_s B_a : ℝ}
    (hs_nn : ∀ k, 0 ≤ s k) (hs_le : ∀ k, s k ≤ M_s)
    (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (hlam_zero : Tendsto lam atTop (𝓝 0)) (hlam_sum : ¬ Summable lam)
    (hc₀ : 0 ≤ c) (hc₁ : c < 1) (ha_le : ∀ j, a j ≤ B_a)
    (hrec : ∀ j, s (j + 2) ≤ (1 - lam (j + 1)) * s (j + 1) + lam (j + 1) * (a j + c * s j))
    (hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ →
      0 ≤ liminf (fun i ↦ s (φ i + 2) - s (φ i + 1)) atTop →
      limsup (fun i ↦ a (φ i)) atTop ≤ 0) :
    Tendsto (fun j ↦ s (j + 1)) atTop (𝓝 0) := by
  let s' : ℕ → ℝ := fun j ↦ s (j + 1)
  let lam' : ℕ → ℝ := fun j ↦ lam (j + 1)
  have hs'_nn : ∀ j, 0 ≤ s' j := fun j ↦ hs_nn (j + 1)
  have hs'_le : ∀ j, s' j ≤ M_s := fun j ↦ hs_le (j + 1)
  have hM_s_nn : 0 ≤ M_s := (hs'_nn 0).trans (hs'_le 0)
  have hB_a_nn : 0 ≤ max 0 B_a := le_max_left _ _
  have hs'_cobd : IsCoboundedUnder (· ≤ ·) atTop s' :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hs'_nn)
  have hs'_ub : IsBoundedUnder (· ≤ ·) atTop s' :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall hs'_le)
  let L_q : ℝ := limsup s' atTop
  have hLq_nn : 0 ≤ L_q :=
    le_limsup_of_frequently_le (Eventually.of_forall hs'_nn).frequently hs'_ub
  have hLq_le : L_q ≤ M_s :=
    limsup_le_of_le hs'_cobd (Eventually.of_forall hs'_le)
  have hLq_zero : L_q = 0 := by
    by_contra hne
    have hLq_pos : 0 < L_q := lt_of_le_of_ne hLq_nn (Ne.symm hne)
    let C : ℝ := ((1 + c) / 2) * L_q
    let η : ℝ := (C - c * L_q) / (1 + c)
    have hC_lt : C < L_q := by dsimp only [C]; nlinarith
    have hcL_lt_C : c * L_q < C := by dsimp only [C]; nlinarith
    have hη_pos : 0 < η := div_pos (sub_pos.mpr hcL_lt_C) (by linarith)
    have hc_bound : c * (L_q + η) = C - η := by
      dsimp only [η]; field_simp [(by linarith : (1 + c) ≠ 0)]; ring
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt (by linarith : L_q < L_q + η) hs'_ub)
    have hrec_ev : ∀ j ≥ N₀ + 1,
        s' (j + 1) ≤ (1 - lam' j) * s' j + lam' j * (a j + (C - η)) := by
      intro j hj
      have hsj_le : s j ≤ L_q + η := by
        have h1 := (hN₀ (j - 1) (by omega)).le
        dsimp only [s'] at h1
        rwa [show j - 1 + 1 = j by omega] at h1
      have h1 := hrec j
      dsimp only [s', lam'] at h1 ⊢
      have hl_nn : 0 ≤ lam (j + 1) := (hlam₀ (j + 1)).le
      have hmul : lam (j + 1) * (a j + c * s j) ≤ lam (j + 1) * (a j + (C - η)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsj_le hc₀).trans_eq hc_bound)) hl_nn
      linarith
    by_cases hev_dec : ∃ N ≥ N₀ + 1, ∀ j ≥ N, s' (j + 1) ≤ s' j
    · obtain ⟨N, hN₀', hN⟩ := hev_dec
      have hanti : Antitone (fun m ↦ s' (N + m)) :=
        antitone_nat_of_succ_le fun m ↦ by
          rw [show N + (m + 1) = (N + m) + 1 by ring]
          exact hN (N + m) (Nat.le_add_right N m)
      have hbdd : BddBelow (Set.range (fun m ↦ s' (N + m))) :=
        ⟨0, by rintro _ ⟨m, rfl⟩; exact hs'_nn (N + m)⟩
      have hlim_inf : Tendsto s' atTop (𝓝 (⨅ m, s' (N + m))) := by
        rw [← tendsto_add_atTop_iff_nat N]
        simpa only [Nat.add_comm N] using tendsto_atTop_ciInf hanti hbdd
      have hlim_eq : ⨅ m, s' (N + m) = L_q := hlim_inf.limsup_eq.symm
      rw [hlim_eq] at hlim_inf
      have hdiff_zero : Tendsto (fun j ↦ s' (j + 1) - s' j) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          (hlim_inf.comp (tendsto_add_atTop_nat 1)).sub hlim_inf
      have ha_limsup : limsup a atTop ≤ 0 :=
        hsubseq id strictMono_id hdiff_zero.liminf_eq.symm.le
      have ha_ub : IsBoundedUnder (· ≤ ·) atTop a :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall ha_le)
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
        (eventually_lt_of_limsup_lt (by linarith : limsup a atTop < η / 2) ha_ub)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
        ((tendsto_order.mp hlim_inf).1 (C - η / 4) (by linarith))
      let K : ℕ := max (N₀ + 1) (max N₁ N₂)
      have hstep_gap : ∀ m : ℕ, lam' (K + m) * (η / 4) ≤ s' (K + m) - s' (K + m + 1) := by
        intro m
        have hkm : K + m ≥ K := Nat.le_add_right K m
        have h1 := hrec_ev (K + m) (by omega)
        have h2 : a (K + m) < η / 2 := hN₁ (K + m) (by omega)
        have h3 : C - η / 4 < s' (K + m) := hN₂ (K + m) (by omega)
        have hl_nn : 0 ≤ lam' (K + m) := (hlam₀ (K + m + 1)).le
        nlinarith
      have hsum_bd : ∀ n : ℕ,
          (∑ m ∈ Finset.range n, lam' (K + m)) * (η / 4) ≤ s' K - s' (K + n) := by
        intro n
        rw [Finset.sum_mul]
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, show K + (n + 1) = K + n + 1 by omega]
          have h1 := hstep_gap n
          linarith
      have hlam'_sum : ¬ Summable (fun m ↦ lam' (K + m)) := by
        have heq : (fun m ↦ lam' (K + m)) = fun m ↦ lam (m + (K + 1)) := by
          funext m; dsimp only [lam']; congr 1; omega
        rw [heq, summable_nat_add_iff (K + 1)]
        exact hlam_sum
      have hdiv := not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun m ↦ (hlam₀ (K + m + 1)).le) |>.mp hlam'_sum
      obtain ⟨n, hn⟩ := (tendsto_atTop.mp (hdiv.atTop_mul_const (by positivity : 0 < η / 4))
        (s' K + 1)).exists
      linarith [hsum_bd n, hs'_nn (K + n)]
    · push Not at hev_dec
      classical
      let P : ℕ → Prop := fun j ↦ N₀ + 1 ≤ j ∧ s' j < s' (j + 1)
      have hP_gt : ∀ M : ℕ, ∃ j, M < j ∧ P j := fun M ↦ by
        obtain ⟨j, hjM, hlt⟩ := hev_dec (max (M + 1) (N₀ + 1)) (le_max_right _ _)
        exact ⟨j, by omega, ⟨by omega, hlt⟩⟩
      let nextIdx : ℕ → ℕ := fun M ↦ @Nat.find _ (Classical.decPred _) (hP_gt M)
      have hnext_spec : ∀ M, M < nextIdx M ∧ P (nextIdx M) := fun M ↦
        @Nat.find_spec _ (Classical.decPred _) (hP_gt M)
      have hnext_min : ∀ M k, M < k → k < nextIdx M → ¬ P k := fun M k hgt hlt hPk ↦
        (@Nat.find_min' _ (Classical.decPred _) (hP_gt M) k ⟨hgt, hPk⟩).not_gt hlt
      let φ : ℕ → ℕ := Nat.rec (nextIdx 0) (fun _ prev ↦ nextIdx prev)
      have hφ_succ : ∀ i, φ i < φ (i + 1) := fun i ↦ (hnext_spec (φ i)).1
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
      have hφ_mem : ∀ i, P (φ i) := fun i ↦ by
        cases i with
        | zero => exact (hnext_spec 0).2
        | succ i => exact (hnext_spec (φ i)).2
      have hφ_gap : ∀ i k, φ i < k → k < φ (i + 1) → ¬ P k := fun i k hgt hlt ↦
        hnext_min (φ i) k hgt hlt
      have ha_sub : limsup (fun i ↦ a (φ i)) atTop ≤ 0 := by
        refine hsubseq φ hφ_mono ?_
        have hnn : ∀ i, (0 : ℝ) ≤ s' (φ i + 1) - s' (φ i) :=
          fun i ↦ sub_nonneg.mpr (hφ_mem i).2.le
        have hub : ∀ i, s' (φ i + 1) - s' (φ i) ≤ M_s := fun i ↦ by
          linarith [hs'_le (φ i + 1), hs'_nn (φ i)]
        exact le_liminf_of_le
          (isCoboundedUnder_ge_of_eventually_le atTop (Eventually.of_forall hub))
          (Eventually.of_forall hnn)
      have ha_sub_ub : IsBoundedUnder (· ≤ ·) atTop (fun i ↦ a (φ i)) :=
        isBoundedUnder_of_eventually_le (Eventually.of_forall fun i ↦ ha_le (φ i))
      obtain ⟨I₁, hI₁⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt
        (by linarith : limsup (fun i ↦ a (φ i)) atTop < η / 2) ha_sub_ub)
      have hlam_φ : Tendsto (fun i ↦ lam' (φ i)) atTop (𝓝 0) :=
        (hlam_zero.comp (tendsto_add_atTop_nat 1)).comp hφ_mono.tendsto_atTop
      let B_step : ℝ := max 0 B_a + |C - η|
      have hB_step_nn : 0 ≤ B_step := by positivity
      obtain ⟨I₂, hI₂⟩ := eventually_atTop.mp
        ((tendsto_order.mp hlam_φ).2 ((η / 4) / (B_step + 1)) (by positivity))
      let I : ℕ := max I₁ I₂
      have hφ_succ_lt : ∀ i ≥ I, s' (φ i + 1) < C - η / 4 := by
        intro i hi
        have h1 := hrec_ev (φ i) (hφ_mem i).1
        have h2 := (hφ_mem i).2
        have hl_pos : 0 < lam' (φ i) := hlam₀ (φ i + 1)
        have hl_lt : lam' (φ i) < 1 := hlam₁ (φ i + 1)
        have ha_lt : a (φ i) < η / 2 := hI₁ i (le_of_max_le_left hi)
        have hsφ_lt : s' (φ i) < C - η / 2 := by
          have : lam' (φ i) * s' (φ i) < lam' (φ i) * (a (φ i) + (C - η)) := by linarith
          have h3 := (mul_lt_mul_iff_of_pos_left hl_pos).mp this
          linarith
        have hlam_lt : lam' (φ i) < (η / 4) / (B_step + 1) := hI₂ i (le_of_max_le_right hi)
        have hlam_mul : lam' (φ i) * B_step < η / 4 := by
          have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < B_step + 1)).mp hlam_lt
          nlinarith [hl_pos]
        have haC_le : a (φ i) + (C - η) ≤ B_step := by
          have hle1 : a (φ i) ≤ max 0 B_a := (ha_le (φ i)).trans (le_max_right _ _)
          have hle2 : C - η ≤ |C - η| := le_abs_self _
          dsimp only [B_step]; linarith
        have h5 : (1 - lam' (φ i)) * s' (φ i) ≤ 1 * (C - η / 2) := by
          by_cases hC_nn : 0 ≤ C - η / 2
          · exact mul_le_mul (by linarith) hsφ_lt.le (hs'_nn _) zero_le_one
          · exfalso; linarith [hs'_nn (φ i)]
        have h6 : lam' (φ i) * (a (φ i) + (C - η)) ≤ lam' (φ i) * B_step :=
          mul_le_mul_of_nonneg_left haC_le hl_pos.le
        linarith
      have hev_s' : ∀ᶠ n in atTop, s' n ≤ C - η / 4 := by
        have hidx_exists : ∀ n ≥ φ I, ∃ i₀ ≥ I, φ i₀ ≤ n ∧ n < φ (i₀ + 1) := by
          intro n hn
          have hex : ∃ m, n < φ m := ⟨n + 1, (Nat.lt_succ_self n).trans_le (hφ_mono.id_le (n + 1))⟩
          let m := @Nat.find _ (Classical.decPred _) hex
          have hm_lt : n < φ m := @Nat.find_spec _ (Classical.decPred _) hex
          have hm_pos : 0 < m := by
            by_contra hm0
            have h0_le : φ 0 ≤ φ I := (hφ_mono.le_iff_le).mpr (Nat.zero_le I)
            rw [show m = 0 by omega] at hm_lt; omega
          let i₀ := m - 1
          have hm_succ : i₀ + 1 = m := by omega
          have hφi₀_le : φ i₀ ≤ n := not_lt.mp fun hgt ↦
            (@Nat.find_min' _ (Classical.decPred _) hex i₀ hgt).not_gt (by omega)
          have hI_le_i₀ : I ≤ i₀ := not_lt.mp fun hlt_I ↦ by
            have h1 : φ (i₀ + 1) ≤ φ I := (hφ_mono.le_iff_le).mpr (Nat.succ_le_of_lt hlt_I)
            rw [hm_succ] at h1; omega
          exact ⟨i₀, hI_le_i₀, hφi₀_le, hm_succ ▸ hm_lt⟩
        refine eventually_atTop.mpr ⟨φ I + 1, fun n hn ↦ ?_⟩
        obtain ⟨i₀, hI_le_i₀, hφi₀_le_n, hn_lt_next⟩ := hidx_exists n (by omega)
        have hchain : ∀ d : ℕ, φ i₀ + 1 + d ≤ n → s' (φ i₀ + 1 + d) ≤ s' (φ i₀ + 1) := by
          intro d
          induction d with
          | zero => intro _; exact le_rfl
          | succ d ih =>
            intro hd
            have hstep_not : ¬ P (φ i₀ + 1 + d) :=
              hφ_gap i₀ (φ i₀ + 1 + d) (by omega) (by omega)
            have hstep : s' (φ i₀ + 1 + d + 1) ≤ s' (φ i₀ + 1 + d) := by
              by_contra hlt
              push Not at hlt
              exact hstep_not ⟨by have := (hφ_mem i₀).1; omega, hlt⟩
            rw [show φ i₀ + 1 + (d + 1) = φ i₀ + 1 + d + 1 by ring]
            exact hstep.trans (ih (by omega))
        have hsn_le : s' n ≤ s' (φ i₀ + 1) := by
          rcases eq_or_lt_of_le hφi₀_le_n with hφ_eq | hφ_lt
          · rw [← hφ_eq]; exact (hφ_mem i₀).2.le
          · have hd : φ i₀ + 1 + (n - (φ i₀ + 1)) = n := by omega
            have h1 := hchain (n - (φ i₀ + 1)) (by omega)
            rwa [hd] at h1
        exact hsn_le.trans (hφ_succ_lt i₀ hI_le_i₀).le
      have hLq_le' : L_q ≤ C - η / 4 := limsup_le_of_le hs'_cobd hev_s'
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_lt_of_limsup_lt (by linarith : L_q < ε) hs'_ub)
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs'_nn j)]
  exact hN j hj

/-- **Lemma 3.4**: under Assumption 3.1, if $\lim_{k\to\infty}\lambda_k = 0$,
then the sequence $\{u_k\}$ generated by Algorithm 1 is bounded in $H$. -/
theorem isBounded_range_frabIter
    {F : H → Set H} {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hzer : (zeroSet (opAdd F (ofFun G))).Nonempty)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (wStar u₀ u₁ u₂ : H) :
    Bornology.IsBounded (Set.range (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂)) := by
  obtain ⟨uStar, huStar⟩ := hzer
  let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
  let Q : ℕ → ℝ := lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u
  obtain ⟨ha2, _, hc0, hc1, _⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  obtain ⟨k₀, hk₀⟩ := exists_lyap_threshold hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
    hlam₀ hlam_zero
  let c : ℝ := (-θ₂) / (1 - 2 * θ₁ - γ * (L : ℝ))
  have hc_prop := norm_next_sub_sq_le_lyapEnergy hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
    hθ₂_lower hθ₂₀ uStar u
  let s : ℕ → ℝ := fun n ↦ Q (k₀ + n)
  let lam_s : ℕ → ℝ := fun n ↦ lam (k₀ + n + 2)
  have hs_nn : ∀ n, 0 ≤ s n := fun n ↦
    lyapEnergy_nonneg hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
      uStar u (k₀ + n)
  have hs_rec : ∀ j,
      s (j + 2) ≤ (1 - lam_s (j + 1)) * s (j + 1) +
        lam_s (j + 1) * (‖wStar - uStar‖ ^ 2 + c * s j) := by
    intro j
    obtain ⟨hd32, hd21⟩ := hk₀ (k₀ + 1 + j) (by omega)
    have hstep := lyap_step_ineq_bounded hF hG_mono hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀
      hθ₁_upper hθ₂_lower hθ₂₀ hγμ hlam₀ hlam₁ huStar wStar u₀ u₁ u₂ (k₀ + 1 + j) hd32 hd21
    have h1 : 0 ≤ (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (k₀ + 1 + j + 3) - u (k₀ + 1 + j + 2)‖ ^ 2 := by
      positivity
    have h2 : 0 ≤ (1 - lam (k₀ + 1 + j + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
        (‖u (k₀ + 1 + j + 2) - u (k₀ + 1 + j + 1)‖ ^ 2 +
          ‖u (k₀ + 1 + j + 1) - u (k₀ + 1 + j)‖ ^ 2) := by
      have : 0 ≤ 1 - lam (k₀ + 1 + j + 2) := by linarith [hlam₁ (k₀ + 1 + j + 2)]
      positivity
    have hprev : (-θ₂) * ‖u (k₀ + 1 + j + 1) - uStar‖ ^ 2 ≤ c * Q (k₀ + j) := by
      have hp := (hc_prop (k₀ + j)).2.2
      rwa [show k₀ + j + 2 = k₀ + 1 + j + 1 by omega] at hp
    have hl_nn : 0 ≤ lam (k₀ + 1 + j + 2) := (hlam₀ _).le
    have hmul := mul_le_mul_of_nonneg_left hprev hl_nn
    have hs_eq2 : s (j + 2) = Q (k₀ + 1 + j + 1) := by dsimp only [s]; congr 1; omega
    have hs_eq1 : s (j + 1) = Q (k₀ + 1 + j) := by dsimp only [s]; congr 1; omega
    have hlam_eq1 : lam_s (j + 1) = lam (k₀ + 1 + j + 2) := by
      dsimp only [lam_s]; congr 1; omega
    rw [hs_eq2, hs_eq1, hlam_eq1]
    change Q (k₀ + 1 + j + 1) + _ ≤ (1 - lam (k₀ + 1 + j + 2)) * Q (k₀ + 1 + j) +
      lam (k₀ + 1 + j + 2) * (‖wStar - uStar‖ ^ 2 + (-θ₂) * ‖u (k₀ + 1 + j + 1) - uStar‖ ^ 2) - _
      at hstep
    linarith
  obtain ⟨M_Q, _, hM_Q⟩ := lyapEnergy_bdd_of_subseq_bound hs_nn
    (fun n ↦ hlam₀ (k₀ + n + 2)) (fun n ↦ hlam₁ (k₀ + n + 2))
    (hc_prop 0).1 (hc_prop 0).2.1 (‖wStar - uStar‖ ^ 2) (fun _ ↦ le_rfl) hs_rec
  have hdist_sq : ∀ n,
      ‖u (k₀ + n + 2) - uStar‖ ^ 2 ≤ M_Q / (1 - 2 * θ₁ - γ * (L : ℝ)) := fun n ↦ by
    have hlb := lyapEnergy_lower_bound hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
      hθ₂_lower hθ₂₀ uStar u (k₀ + n)
    have h2 : 0 ≤ (1 - |θ₂| - 3 * θ₁ - 2 * γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) *
        ‖u (k₀ + n + 2) - u (k₀ + n + 1)‖ ^ 2 := by positivity
    rw [le_div_iff₀ hc0]
    have hQn : Q (k₀ + n) ≤ M_Q := hM_Q n
    dsimp only [Q] at hQn
    nlinarith
  let R₀ : ℝ := (Finset.range (k₀ + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun i ↦ ‖u i‖)
  let R : ℝ := max R₀ (Real.sqrt (M_Q / (1 - 2 * θ₁ - γ * (L : ℝ))) + ‖uStar‖)
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < k₀ + 2
  · exact (Finset.le_sup' (fun i ↦ ‖u i‖) (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
  · push Not at hn
    let j : ℕ := n - (k₀ + 2)
    have hj : n = k₀ + j + 2 := by omega
    rw [hj]
    have hsq : ‖u (k₀ + j + 2) - uStar‖ ≤ Real.sqrt (M_Q / (1 - 2 * θ₁ - γ * (L : ℝ))) :=
      Real.le_sqrt_of_sq_le (hdist_sq j)
    calc ‖u (k₀ + j + 2)‖ = ‖(u (k₀ + j + 2) - uStar) + uStar‖ := by abel_nf
      _ ≤ ‖u (k₀ + j + 2) - uStar‖ + ‖uStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt (M_Q / (1 - 2 * θ₁ - γ * (L : ℝ))) + ‖uStar‖ := add_le_add_left hsq _
      _ ≤ R := le_max_right _ _

/-- **Theorem 3.1**: under Assumption 3.1, if $\lim_{k\to\infty}\lambda_k = 0$ and
$\sum_{k=0}^\infty \lambda_k = \infty$, then the sequence $\{u_k\}$ generated by Algorithm 1
converges strongly in $H$ to the unique nearest-point projection
$P_{\mathrm{zer}(F+G)}(w^*)$ of the anchor $w^*$ onto $\mathrm{zer}(F + G)$. -/
theorem tendsto_frabIter_nearestPointProj
    {F : H → Set H} {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hzer : (zeroSet (opAdd F (ofFun G))).Nonempty)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    (hlam_zero : Tendsto lam atTop (𝓝 0))
    (hlam_sum : ¬ Summable lam)
    (wStar u₀ u₁ u₂ : H) :
    Tendsto (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂) atTop
      (𝓝 (Metric.nearestPointProj (zeroSet (opAdd F (ofFun G))) wStar)) := by
  let S := zeroSet (opAdd F (ofFun G))
  obtain ⟨hS_closed, hS_conv⟩ := zeroSet_opAdd_isClosed_convex hF hG_mono hG_lip hμ_sum
  set uStar : H := Metric.nearestPointProj S wStar
  have huStar_normal :=
    VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hzer hS_closed hS_conv wStar
  have huStar_mem : uStar ∈ S := huStar_normal.1
  have huStar_vi : ∀ y ∈ S, ⟪wStar - uStar, y - uStar⟫_ℝ ≤ 0 := huStar_normal.2
  let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
  have hubdd : Bornology.IsBounded (Set.range u) :=
    isBounded_range_frabIter hF hG_mono hG_lip hL hμ_sum hzer hγ₀ hγ_upper
      hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀ hγμ hlam₀ hlam₁ hlam_zero wStar u₀ u₁ u₂
  obtain ⟨M_u, hM_u⟩ := isBounded_iff_forall_norm_le.mp hubdd
  have hu_norm : ∀ k, ‖u k‖ ≤ M_u := fun k ↦ hM_u (u k) ⟨k, rfl⟩
  have hM_u_nn : 0 ≤ M_u := (norm_nonneg (u 0)).trans (hu_norm 0)
  obtain ⟨ha2, _, hc0, hc1, _⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  obtain ⟨k₀, hk₀⟩ := exists_lyap_threshold hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
    hlam₀ hlam_zero
  let c : ℝ := (-θ₂) / (1 - 2 * θ₁ - γ * (L : ℝ))
  have hc_prop := norm_next_sub_sq_le_lyapEnergy hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
    hθ₂_lower hθ₂₀ uStar u
  let Q : ℕ → ℝ := lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u
  let s : ℕ → ℝ := fun n ↦ Q (k₀ + n)
  let lam_s : ℕ → ℝ := fun n ↦ lam (k₀ + n + 2)
  let wSeq : ℕ → H := fun k ↦
    u (k + 2) + θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)
  let aSeq : ℕ → ℝ := fun k ↦
    lam (k + 2) * ‖wStar - uStar‖ ^ 2 +
      2 * (1 - lam (k + 2)) * ⟪wStar - uStar, wSeq k - uStar⟫_ℝ +
      2 * (1 - lam (k + 2)) * ‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖
  let a_s : ℕ → ℝ := fun j ↦ aSeq (k₀ + 1 + j)
  have hs_nn : ∀ n, 0 ≤ s n := fun n ↦
    lyapEnergy_nonneg hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
      uStar u (k₀ + n)
  have hs_rec : ∀ j,
      s (j + 2) ≤ (1 - lam_s (j + 1)) * s (j + 1) + lam_s (j + 1) * (a_s j + c * s j) := by
    intro j
    obtain ⟨hd32, hd21⟩ := hk₀ (k₀ + 1 + j) (by omega)
    have hstep := lyap_step_ineq hF hG_mono hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
      hθ₂_lower hθ₂₀ hγμ hlam₀ hlam₁ huStar_mem wStar u₀ u₁ u₂ (k₀ + 1 + j) hd32 hd21
    have h1 : 0 ≤ (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (k₀ + 1 + j + 3) - u (k₀ + 1 + j + 2)‖ ^ 2 := by
      positivity
    have h2 : 0 ≤ (1 - lam (k₀ + 1 + j + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
        (‖u (k₀ + 1 + j + 2) - u (k₀ + 1 + j + 1)‖ ^ 2 +
          ‖u (k₀ + 1 + j + 1) - u (k₀ + 1 + j)‖ ^ 2) := by
      have : 0 ≤ 1 - lam (k₀ + 1 + j + 2) := by linarith [hlam₁ (k₀ + 1 + j + 2)]
      positivity
    have hprev : (-θ₂) * ‖u (k₀ + 1 + j + 1) - uStar‖ ^ 2 ≤ c * Q (k₀ + j) := by
      have hp := (hc_prop (k₀ + j)).2.2
      rwa [show k₀ + j + 2 = k₀ + 1 + j + 1 by omega] at hp
    have hl_nn : 0 ≤ lam (k₀ + 1 + j + 2) := (hlam₀ _).le
    have hmul := mul_le_mul_of_nonneg_left hprev hl_nn
    have hs_eq2 : s (j + 2) = Q (k₀ + 1 + j + 1) := by dsimp only [s]; congr 1; omega
    have hs_eq1 : s (j + 1) = Q (k₀ + 1 + j) := by dsimp only [s]; congr 1; omega
    have hlam_eq1 : lam_s (j + 1) = lam (k₀ + 1 + j + 2) := by
      dsimp only [lam_s]; congr 1; omega
    have ha_eq : a_s j = aSeq (k₀ + 1 + j) := rfl
    rw [hs_eq2, hs_eq1, hlam_eq1, ha_eq]
    change Q (k₀ + 1 + j + 1) + _ ≤ (1 - lam (k₀ + 1 + j + 2)) * Q (k₀ + 1 + j) +
      lam (k₀ + 1 + j + 2) * (aSeq (k₀ + 1 + j) + (-θ₂) * ‖u (k₀ + 1 + j + 1) - uStar‖ ^ 2) - _
      at hstep
    linarith
  have hw_bdd : ∀ k, ‖wSeq k‖ ≤ (1 + 2 * θ₁ + 2 * |θ₂|) * M_u := fun k ↦ by
    dsimp only [wSeq]
    calc ‖u (k + 2) + θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)‖
        ≤ ‖u (k + 2) + θ₁ • (u (k + 2) - u (k + 1))‖ + ‖θ₂ • (u (k + 1) - u k)‖ :=
            norm_add_le _ _
      _ ≤ ‖u (k + 2)‖ + ‖θ₁ • (u (k + 2) - u (k + 1))‖ + ‖θ₂ • (u (k + 1) - u k)‖ := by
            linarith [norm_add_le (u (k + 2)) (θ₁ • (u (k + 2) - u (k + 1)))]
      _ = ‖u (k + 2)‖ + θ₁ * ‖u (k + 2) - u (k + 1)‖ + |θ₂| * ‖u (k + 1) - u k‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₁₀, Real.norm_eq_abs]
      _ ≤ M_u + θ₁ * (M_u + M_u) + |θ₂| * (M_u + M_u) := by
            have h12 : ‖u (k + 2) - u (k + 1)‖ ≤ M_u + M_u :=
              (norm_sub_le _ _).trans (add_le_add (hu_norm _) (hu_norm _))
            have h10 : ‖u (k + 1) - u k‖ ≤ M_u + M_u :=
              (norm_sub_le _ _).trans (add_le_add (hu_norm _) (hu_norm _))
            have h1 := hu_norm (k + 2)
            nlinarith [abs_nonneg θ₂]
      _ = (1 + 2 * θ₁ + 2 * |θ₂|) * M_u := by ring
  let M_w : ℝ := (1 + 2 * θ₁ + 2 * |θ₂|) * M_u
  have hM_w_nn : 0 ≤ M_w := by positivity
  let B_a : ℝ := ‖wStar - uStar‖ ^ 2 + 2 * ‖wStar - uStar‖ * (M_w + ‖uStar‖) +
    2 * (M_u + ‖wStar‖) * (M_u + M_w)
  have ha_abs : ∀ k, |aSeq k| ≤ B_a := fun k ↦ by
    dsimp only [aSeq, B_a]
    have h1lk_nn : 0 ≤ 1 - lam (k + 2) := by linarith [hlam₁ (k + 2)]
    have h1lk_le : 1 - lam (k + 2) ≤ 1 := by linarith [hlam₀ (k + 2)]
    have ht0 : |lam (k + 2) * ‖wStar - uStar‖ ^ 2| ≤ ‖wStar - uStar‖ ^ 2 := by
      rw [abs_of_nonneg (mul_nonneg (hlam₀ _).le (sq_nonneg _))]
      nlinarith [hlam₁ (k + 2), sq_nonneg ‖wStar - uStar‖]
    have ht1 : |2 * (1 - lam (k + 2)) * ⟪wStar - uStar, wSeq k - uStar⟫_ℝ| ≤
        2 * ‖wStar - uStar‖ * (M_w + ‖uStar‖) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two h1lk_nn)]
      have hcs : |⟪wStar - uStar, wSeq k - uStar⟫_ℝ| ≤ ‖wStar - uStar‖ * (M_w + ‖uStar‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hw_bdd k) le_rfl))
            (norm_nonneg _))
      calc 2 * (1 - lam (k + 2)) * |⟪wStar - uStar, wSeq k - uStar⟫_ℝ|
          ≤ 2 * 1 * (‖wStar - uStar‖ * (M_w + ‖uStar‖)) :=
            mul_le_mul (by linarith) hcs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 1)
        _ = 2 * ‖wStar - uStar‖ * (M_w + ‖uStar‖) := by ring
    have ht2 : |2 * (1 - lam (k + 2)) * ‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖| ≤
        2 * (M_u + ‖wStar‖) * (M_u + M_w) := by
      have hnonneg : 0 ≤ 2 * (1 - lam (k + 2)) * ‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h1lk_nn) (norm_nonneg _)) (norm_nonneg _)
      rw [abs_of_nonneg hnonneg]
      have h1 : ‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖ ≤
          (M_u + ‖wStar‖) * (M_u + M_w) :=
        mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hu_norm _) le_rfl))
          ((norm_sub_le _ _).trans (add_le_add (hu_norm _) (hw_bdd k)))
          (norm_nonneg _) (by positivity)
      calc 2 * (1 - lam (k + 2)) * ‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖
          = (2 * (1 - lam (k + 2))) * (‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖) := by ring
        _ ≤ (2 * 1) * ((M_u + ‖wStar‖) * (M_u + M_w)) :=
            mul_le_mul (by linarith) h1 (by positivity) (by norm_num : (0 : ℝ) ≤ 2 * 1)
        _ = 2 * (M_u + ‖wStar‖) * (M_u + M_w) := by ring
    have htri1 := abs_add_le (lam (k + 2) * ‖wStar - uStar‖ ^ 2 +
      2 * (1 - lam (k + 2)) * ⟪wStar - uStar, wSeq k - uStar⟫_ℝ)
      (2 * (1 - lam (k + 2)) * ‖u (k + 3) - wStar‖ * ‖u (k + 3) - wSeq k‖)
    have htri2 := abs_add_le (lam (k + 2) * ‖wStar - uStar‖ ^ 2)
      (2 * (1 - lam (k + 2)) * ⟪wStar - uStar, wSeq k - uStar⟫_ℝ)
    linarith
  obtain ⟨M_Q, _, hs_le⟩ := lyapEnergy_bdd_of_subseq_bound hs_nn
    (fun n ↦ hlam₀ (k₀ + n + 2)) (fun n ↦ hlam₁ (k₀ + n + 2))
    (hc_prop 0).1 (hc_prop 0).2.1 B_a (fun j ↦ (abs_le.mp (ha_abs (k₀ + 1 + j))).2) hs_rec
  have hlam_s_eq : lam_s = fun n ↦ lam (n + (k₀ + 2)) := by
    funext n; dsimp only [lam_s]; ring_nf
  have hlam_s_zero : Tendsto lam_s atTop (𝓝 0) :=
    hlam_s_eq ▸ hlam_zero.comp (tendsto_add_atTop_nat (k₀ + 2))
  have hlam_s_sum : ¬ Summable lam_s := by
    rwa [hlam_s_eq, summable_nat_add_iff (k₀ + 2)]
  have hQ'_zero : Tendsto (fun j ↦ Q (k₀ + 1 + j)) atTop (𝓝 0) := by
    have h1 := tendsto_zero_of_twoStep_saejungYotkaew hs_nn hs_le
      (fun n ↦ hlam₀ (k₀ + n + 2)) (fun n ↦ hlam₁ (k₀ + n + 2))
      hlam_s_zero hlam_s_sum (hc_prop 0).1 (hc_prop 0).2.1
      (fun j ↦ (abs_le.mp (ha_abs (k₀ + 1 + j))).2) hs_rec
      (fun φ hφ hliminf ↦ by
        let ψ : ℕ → ℕ := fun i ↦ 1 + φ i
        have hψ : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_left (hφ h) 1
        have hliminf' : 0 ≤ liminf (fun i ↦ Q (k₀ + (ψ i + 1)) - Q (k₀ + ψ i)) atTop := by
          have heq : (fun i ↦ Q (k₀ + (ψ i + 1)) - Q (k₀ + ψ i)) =
              fun i ↦ s (φ i + 2) - s (φ i + 1) := by
            funext i; dsimp only [s, ψ]; congr 1 <;> congr 1 <;> omega
          rwa [heq]
        have hres := limsup_aSeq_le_zero_of_subseq hF hG_mono hG_lip hL hμ_sum hγ₀ hγ_upper
          hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀ hγμ hlam₀ hlam₁ hlam_zero huStar_vi hubdd hu_norm
          hw_bdd k₀ hk₀ huStar_mem hs_nn hs_le ha_abs hψ hliminf'
        have heq_a : (fun i ↦ a_s (φ i)) = fun i ↦ aSeq (k₀ + ψ i) := by
          funext i; dsimp only [a_s, ψ]; congr 1; omega
        rw [heq_a]
        exact hres)
    have heq_q : (fun j ↦ Q (k₀ + 1 + j)) = fun j ↦ s (j + 1) := by
      funext j; dsimp only [s]; congr 1; omega
    rw [heq_q]
    exact h1
  have hdist_lim : Tendsto (fun j ↦ ‖u (k₀ + j + 3) - uStar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (by simpa only [zero_div] using hQ'_zero.div_const (1 - 2 * θ₁ - γ * (L : ℝ)))
    rw [le_div_iff₀ hc0]
    have hlb := lyapEnergy_lower_bound hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
      hθ₂_lower hθ₂₀ uStar u (k₀ + 1 + j)
    have h2 : 0 ≤ (1 - |θ₂| - 3 * θ₁ - 2 * γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) *
        ‖u (k₀ + 1 + j + 2) - u (k₀ + 1 + j + 1)‖ ^ 2 := by positivity
    have hidx : k₀ + 1 + j + 2 = k₀ + j + 3 := by omega
    rw [hidx] at hlb
    dsimp only [Q]
    nlinarith
  have hnorm_lim : Tendsto (fun j ↦ ‖u (j + (k₀ + 3)) - uStar‖) atTop (𝓝 0) := by
    have heq : (fun j ↦ ‖u (j + (k₀ + 3)) - uStar‖) =
        fun j ↦ Real.sqrt (‖u (k₀ + j + 3) - uStar‖ ^ 2) := by
      funext j
      rw [Real.sqrt_sq (norm_nonneg _), show j + (k₀ + 3) = k₀ + j + 3 by omega]
    rw [heq]
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hdist_lim
  rw [← tendsto_add_atTop_iff_nat (k₀ + 3)]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Joint non-vacuity witness on a non-monotone inclusion**: on $H = \mathbb{R}$, the operator
$F(x) = \{-x\}$ is genuinely non-monotone (`¬ IsSetMonotone F`) and maximally $(-1)$-monotone,
while $G(x) = 2x$ is $2$-monotone and $2$-Lipschitz, so $\mu_F + \mu_G = 1 \ge 0$ and all
hypotheses of `tendsto_frabIter_nearestPointProj` hold jointly, yielding strong convergence to
$0 \in \mathrm{zer}(F + G)$. -/
theorem exists_nontrivial_nonmonotone_frab_witness :
    ∃ (F : ℝ → Set ℝ) (G : ℝ → ℝ) (μ_F μ_G γ θ₁ θ₂ : ℝ) (L : ℝ≥0) (lam : ℕ → ℝ),
      ¬ IsSetMonotone F ∧
      IsMaximalGenMonotone μ_F F ∧
      IsGenMonotone μ_G (ofFun G) ∧
      LipschitzWith L G ∧ 0 < L ∧
      0 ≤ μ_F + μ_G ∧
      (zeroSet (opAdd F (ofFun G))).Nonempty ∧
      0 < γ ∧ γ < 1 / (2 * (L : ℝ)) ∧
      0 ≤ θ₁ ∧ θ₁ < (1 - 2 * γ * (L : ℝ)) / 3 ∧
      (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂ ∧ θ₂ ≤ 0 ∧
      0 < 1 + γ * μ_F ∧
      (∀ k, 0 < lam k) ∧ (∀ k, lam k < 1) ∧
      Tendsto lam atTop (𝓝 0) ∧ ¬ Summable lam ∧
      ∀ wStar u₀ u₁ u₂ : ℝ,
        Tendsto (frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂) atTop
          (𝓝 (Metric.nearestPointProj (zeroSet (opAdd F (ofFun G))) wStar)) := by
  let F : ℝ → Set ℝ := ofFun (fun x : ℝ ↦ -x)
  let G : ℝ → ℝ := fun x ↦ 2 * x
  let lam : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hF_not_mono : ¬ IsSetMonotone F := by
    rw [isSetMonotone_iff]
    push Not
    refine ⟨1, 0, -1, 0, show (-1 : ℝ) ∈ F 1 from rfl, show (0 : ℝ) ∈ F 0 from by simp [F], ?_⟩
    norm_num
  have hF_max : IsMaximalGenMonotone (-1 : ℝ) F := by
    rw [isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id]
    have heq : opAdd F (ofFun fun x : ℝ ↦ -((-1 : ℝ) • x)) = ofFun (0 : ℝ → ℝ) := by
      funext x; ext w
      simp [F]
    rw [heq]
    exact isMaximalMonotone_zero
  have hG_mono : IsGenMonotone (2 : ℝ) (ofFun G) := by
    rw [isGenMonotone_iff]
    intro x y u v hu hv
    rw [mem_ofFun_iff] at hu hv
    subst hu hv
    dsimp only [G]
    rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x - y)]
  have hG_lip : LipschitzWith (2 : ℝ≥0) G := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp only [G]
    rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rfl
  have hzer : (zeroSet (opAdd F (ofFun G))).Nonempty :=
    ⟨0, by simp [F, G]⟩
  have hlam₀ : ∀ k, 0 < lam k := fun k ↦ by dsimp only [lam]; positivity
  have hlam₁ : ∀ k, lam k < 1 := fun k ↦ by
    dsimp only [lam]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlam_zero : Tendsto lam atTop (𝓝 0) := by
    have h1 : lam = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      funext k; dsimp only [lam]; push_cast; ring
    rw [h1]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hlam_sum : ¬ Summable lam := by
    have hshift : (fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) = lam := by
      funext k; dsimp only [lam]; push_cast; ring
    rw [← hshift, summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 2]
    exact Real.not_summable_one_div_natCast
  refine ⟨F, G, -1, 2, 1 / 8, 1 / 12, -1 / 24, 2, lam,
    hF_not_mono, hF_max, hG_mono, hG_lip, by norm_num, by norm_num, hzer,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hlam₀, hlam₁, hlam_zero, hlam_sum, fun wStar u₀ u₁ u₂ ↦ ?_⟩
  exact tendsto_frabIter_nearestPointProj hF_max hG_mono hG_lip (by norm_num) (by norm_num) hzer
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hlam₀ hlam₁ hlam_zero hlam_sum wStar u₀ u₁ u₂

/-- Explicit counterexample disproving the literal `-μ_F` sign in Assumption 3.1(1)
(`\label{gt1}`, line 386 of `main.tex`): with $H = \mathbb{R}$, $F(x) = \{-2x\}$, $G(x) = -x$,
$\mu_F = 2$, $\mu_G = -1$, $L = 1$, $\gamma = 1/3$, $\theta_1 = \theta_2 = 0$, and
$\lambda_k = 1/(k+3)$, $F$ is maximally $(-\mu_F)$-monotone and every condition of Assumption 3.1
literally holds, yet from $u_0 = u_1 = u_2 = 1$ with anchor $w^* = 0$ the iterates grow as
$u_{k+2} \ge 3^k$, failing both boundedness (Lemma 3.4) and convergence (Theorem 3.1). -/
theorem assumption_neg_muF_counterexample :
    let F : ℝ → Set ℝ := ofFun (fun x : ℝ ↦ -2 * x)
    let G : ℝ → ℝ := fun x ↦ -x
    let μ_F : ℝ := 2
    let μ_G : ℝ := -1
    let γ : ℝ := 1 / 3
    let θ₁ : ℝ := 0
    let θ₂ : ℝ := 0
    let L : ℝ≥0 := 1
    let lam : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 3)
    let u := frabIter F G γ θ₁ θ₂ lam 0 1 1 1
    IsMaximalGenMonotone (-μ_F) F ∧
    IsGenMonotone μ_G (ofFun G) ∧
    LipschitzWith L G ∧ 0 < L ∧
    0 ≤ μ_F + μ_G ∧
    (zeroSet (opAdd F (ofFun G))).Nonempty ∧
    0 < γ ∧ γ < 1 / (2 * (L : ℝ)) ∧
    0 ≤ θ₁ ∧ θ₁ < (1 - 2 * γ * (L : ℝ)) / 3 ∧
    (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂ ∧ θ₂ ≤ 0 ∧
    0 < 1 + γ * μ_F ∧
    (∀ k, 0 < lam k) ∧ (∀ k, lam k < 1) ∧
    Tendsto lam atTop (𝓝 0) ∧ ¬ Summable lam ∧
    ¬ Bornology.IsBounded (Set.range u) ∧
    ¬ Tendsto u atTop (𝓝 (Metric.nearestPointProj (zeroSet (opAdd F (ofFun G))) 0)) := by
  intro F G μ_F μ_G γ θ₁ θ₂ L lam u
  have hF_max : IsMaximalGenMonotone (-μ_F) F := by
    rw [isMaximalGenMonotone_iff_isMaximalMonotone_sub_smul_id]
    have heq : opAdd F (ofFun fun x : ℝ ↦ -((-μ_F) • x)) = ofFun (0 : ℝ → ℝ) := by
      funext x; ext w
      simp only [F, μ_F, mem_opAdd_iff, mem_ofFun_iff, smul_eq_mul, Pi.zero_apply]
      constructor
      · rintro ⟨_, rfl, _, rfl, rfl⟩; ring
      · intro hw; exact ⟨-2 * x, rfl, -((-2 : ℝ) * x), rfl, by rw [hw]; ring⟩
    rw [heq]
    exact isMaximalMonotone_zero
  have hG_mono : IsGenMonotone μ_G (ofFun G) := by
    rw [isGenMonotone_iff]
    intro x y u v hu hv
    rw [mem_ofFun_iff] at hu hv
    subst hu hv
    dsimp only [G, μ_G]
    rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
    have : (x - y) * (-x - -y) = -((x - y) ^ 2) := by ring
    rw [this]
    linarith
  have hG_lip : LipschitzWith L G := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    dsimp only [G, L]
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show -x - -y = -(x - y) by ring, abs_neg]
  have hzer : (zeroSet (opAdd F (ofFun G))).Nonempty := ⟨0, by simp [F, G]⟩
  have hlam₀ : ∀ k, 0 < lam k := fun k ↦ by dsimp only [lam]; positivity
  have hlam₁ : ∀ k, lam k < 1 := fun k ↦ by
    dsimp only [lam]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlam_zero : Tendsto lam atTop (𝓝 0) := by
    have h1 : (fun k : ℕ ↦ 1 / (((k + 2 : ℕ) : ℝ) + 1)) = lam := by
      funext k; dsimp only [lam]; push_cast; ring
    rw [← h1]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have hlam_sum : ¬ Summable lam := by
    have hshift : (fun k : ℕ ↦ (1 : ℝ) / ((k + 3 : ℕ) : ℝ)) = lam := by
      funext k; dsimp only [lam]; push_cast; ring
    rw [← hshift, summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 3]
    exact Real.not_summable_one_div_natCast
  have hres : ∀ y : ℝ, resolvent F γ y = 3 * y := fun y ↦ by
    symm
    rw [hF_max.eq_resolvent_iff_mem (by norm_num : (0 : ℝ) < γ) (by norm_num : 0 < 1 + γ * (-μ_F))]
    rw [mem_ofFun_iff, smul_eq_mul]
    dsimp only [γ]
    ring
  have hstep_rec : ∀ k,
      u (k + 3) = (5 - 4 * lam (k + 2)) * u (k + 2) - (1 - lam (k + 2)) * u (k + 1) := by
    intro k
    dsimp only [u]
    rw [frabIter_add_three, frabStep_apply, hres]
    simp only [G, γ, θ₁, θ₂, smul_eq_mul]
    ring
  have hgrow : ∀ k, u (k + 1) ≤ u (k + 2) ∧ (3 : ℝ) ^ k ≤ u (k + 2) := by
    intro k
    induction k with
    | zero => simp [u]
    | succ k ih =>
      have hlk_le : lam (k + 2) ≤ 1 / 5 := by
        dsimp only [lam]
        rw [div_le_iff₀ (by positivity)]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1lk_nn : 0 ≤ 1 - lam (k + 2) := by linarith [hlam₁ (k + 2)]
      have h3k_ge : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
      have hge1 : 1 ≤ u (k + 2) := h3k_ge.trans ih.2
      have hu3_eq := hstep_rec k
      have h1 : (1 - lam (k + 2)) * u (k + 1) ≤ (1 - lam (k + 2)) * u (k + 2) :=
        mul_le_mul_of_nonneg_left ih.1 h1lk_nn
      have h2 : (3 : ℝ) * u (k + 2) ≤ (4 - 3 * lam (k + 2)) * u (k + 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hu3_ge : 3 * u (k + 2) ≤ u (k + 3) := by linarith
      refine ⟨by linarith, ?_⟩
      rw [pow_succ']
      nlinarith
  have hnot_bdd : ¬ Bornology.IsBounded (Set.range u) := by
    intro hbdd
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)).eventually
      (eventually_gt_atTop R)).exists
    have h1 := hR (u (k + 2)) ⟨k + 2, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg ((one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans
      (hgrow k).2 |>.trans' zero_le_one)] at h1
    linarith [(hgrow k).2]
  have hnot_tend : ¬ Tendsto u atTop
      (𝓝 (Metric.nearestPointProj (zeroSet (opAdd F (ofFun G))) 0)) :=
    fun htend ↦ hnot_bdd htend.cauchySeq.isBounded_range
  refine ⟨hF_max, hG_mono, hG_lip, by norm_num, by norm_num, hzer,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hlam₀, hlam₁, hlam_zero, hlam_sum, hnot_bdd, hnot_tend⟩

end ConvergenceTheorems

end Papers.arxiv_2503_08432
