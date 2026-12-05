module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import Papers.arxiv_2502_02002.BallConvex
public import Papers.arxiv_2502_02002.NonsmoothBPM

import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Higher-Order Proximal Point Methods and Accelerated Ball-Proximal Point Methods

Formalizes Section 4 (`\label{sec:acceleration}`, `main.tex:445–498`) and Appendix G
(`\label{sec:ap_accel}`, `main.tex:1732–1793`) of `arXiv:2502.02002v2` (`arXiv:2502.02002`) on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations and source correspondence

- Ball-convex normalized `BPM` update:
  `bpm_eq_sub_smul_gradient_of_ballConvex`.
- Higher-order `PPM` and adaptive-radius `BPM`: `mem_highOrderProxOp_erealOfReal_iff`,
  `existsUnique_mem_highOrderProxOp_erealOfReal`, `highOrderProxOp_eq_sub_rpow_smul_gradient`,
  `mem_highOrderProxOp_iff_mem_realBrox`, `mem_realBrox_of_mem_highOrderProxOp`,
  `mem_highOrderProxOp_of_mem_realBrox`, `bpm_highOrder_fejer_and_antitone`,
  `bpm_highOrder_suboptimality_le`, `bpm_highOrder_isBigO`.
- Accelerated `BPM`: `quadUpper`,
  `differentiable_quadUpper`, `convexOn_quadUpper`, `gradient_quadUpper`, `abpmRadiusX`,
  `abpmRadiusY`, `IsABPMSeq`, `isABPMSeq_iff_proximalOp`, `isABPMSeq_iff_eq`, `exists_isABPMSeq`,
  `huberLoss`, `not_thm_agm_bprox_mirror_iterate`, `abpmPrimalStep`, `abpm_coupling_eq`,
  `abpm_lyapunov_le`, `abpm_primal_step_suboptimality_le`, `abpm_primal_step_realOptVal_le`,
  `abpm_primal_step_isBigO`, `exists_anisotropicQuad2D_accelerated_bpm_witness`.

## Formalization Notes

- `main.tex` (`arXiv:2502.02002v2`), Theorem 4.2
  (`\label{thm:agm_bprox}`, lines 493–495 and 1782–1792): states for `(A-BPM)`
  (`\label{eq:agm_bprox_update}`, lines 480–491) that `f(x_K) - f_⋆ ≤ 2 L d_0^2 / (K(K + 1))`,
  citing Section 4.2 of Ahn and Sra (2020). In linear-coupling `AGM`, `x_k` is the mirror sequence
  and the `2 L ‖x_0 - x_⋆‖^2 / (K(K + 1))` rate holds for `abpmPrimalStep`
  (`z_K = y_{K - 1} - L⁻¹ ∇f(y_{K - 1})`), whereas on `ℝ^1` the `1`-smooth convex Huber loss
  (`δ = 7 / 20`) from `x_0 = y_0 = 9 / 5` gives `f(x_5) - f_⋆ = 1057 / 4800 > 27 / 125`
  (`not_thm_agm_bprox_mirror_iterate`); `abpm_primal_step_suboptimality_le` proves the sharp bound.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_02002
open Asymptotics Filter Metric Optimization Set TauCeti Topology VariationalAnalysis
open scoped NNReal RealInnerProductSpace

private lemma hasFDerivAt_innerSL_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt f (innerSL ℝ (gradient f z)) z :=
  hf.hasGradientAt.hasFDerivAt.congr_fderiv (by ext v; simp)
private lemma fin1_ext' {x y : EuclideanSpace ℝ (Fin 1)} : x = y ↔ x 0 = y 0 :=
  ⟨fun h ↦ congrArg (· 0) h, fun h ↦ by ext i; rw [Fin.eq_zero i]; exact h⟩
private lemma fin1_single' (s : ℝ) : (EuclideanSpace.single (0 : Fin 1) s) 0 = s := by simp
private lemma fin1_norm' (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

section BallConvexUpdate
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
/-- For differentiable `B_{t_k}`-convex `f : ℝ^d → ℝ` (`t k > 0`), any non-optimal `BPM` iterate
`x (k + 1) ∈ realBrox f (t k) (x k)` has nonzero gradient and satisfies the normalized update. -/
theorem bpm_eq_sub_smul_gradient_of_ballConvex (hf_diff : Differentiable ℝ f) {t : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hf_bc : IsRealBallConvex f (t k)) (ht : 0 < t k)
    (hx_step : x (k + 1) ∈ realBrox f (t k) (x k)) (hx_opt : x (k + 1) ∉ realMinimizers f) :
    gradient f (x (k + 1)) ≠ 0 ∧
      x (k + 1) = x k - (t k / ‖gradient f (x (k + 1))‖) • gradient f (x (k + 1)) := by
  obtain ⟨c, hbc⟩ := hf_bc
  have hempty : closedBall (x k) (t k) ∩ realMinimizers f = ∅ := eq_empty_iff_forall_notMem.2
    fun z hz ↦ hx_opt <| minimizers_erealOfReal f ▸ (brox_subset_minimizers_of_inter_nonempty
      (f := erealOfReal f) ⟨z, hz.1, by simpa using hz.2⟩).2 (by simpa using hx_step)
  have hc_pos : 0 < c (x k) := apply_pos_of_notMem_minimizers
    (isBallConvexWith_erealOfReal_iff.2 hbc) (by simp) (by simpa using hx_step)
    (by simpa using hx_opt)
  have hc_eq := apply_eq_norm_gradient_div_of_inter_empty hf_diff hbc ht hempty hx_step
  have hgn_pos : 0 < ‖gradient f (x (k + 1))‖ := by
    have hmul := mul_pos hc_pos ht; rwa [hc_eq, div_mul_cancel₀ _ ht.ne'] at hmul
  have h1 := congrArg ((c (x k))⁻¹ • ·)
    (smul_sub_eq_gradient_of_isRealBallConvexWith hbc hx_step (hf_diff (x (k + 1))))
  rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul, hc_eq, inv_div] at h1
  exact ⟨norm_pos_iff.1 hgn_pos, eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h1).symm⟩
end BallConvexUpdate

section HighOrderBPM
variable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
private lemma convexOn_rpow_norm_sub_div (x : EuclideanSpace ℝ (Fin d)) {q γ : ℝ}
    (hq : 1 ≤ q) (hγ : 0 < γ) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ q / (q * γ)) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
  have hsub : x - (a • y₁ + b • y₂) = a • (x - y₁) + b • (x - y₂) := by
    calc x - (a • y₁ + b • y₂) = (a + b) • x - (a • y₁ + b • y₂) := by rw [hab, one_smul]
      _ = a • (x - y₁) + b • (x - y₂) := by module
  have hnorm : ‖x - (a • y₁ + b • y₂)‖ ≤ a * ‖x - y₁‖ + b * ‖x - y₂‖ := hsub ▸ (norm_add_le _
    _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hdiv := div_le_div_of_nonneg_right ((Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le).trans
    ((convexOn_rpow hq).2 (mem_Ici.2 (norm_nonneg _)) (mem_Ici.2 (norm_nonneg _)) ha hb hab))
    (mul_pos hq0 hγ).le
  simp only [smul_eq_mul] at hdiv ⊢; linarith [show (a * ‖x - y₁‖ ^ q + b * ‖x - y₂‖ ^ q) /
    (q * γ) = a * (‖x - y₁‖ ^ q / (q * γ)) + b * (‖x - y₂‖ ^ q / (q * γ)) by ring]

/-- First-order Fermat characterization of `(p + 1)`-proximal points (`0 < p`, `0 < γ`). -/
theorem mem_highOrderProxOp_erealOfReal_iff (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x z : EuclideanSpace ℝ (Fin d)} : z ∈ highOrderProxOp (erealOfReal f) (p + 1) γ x ↔
      gradient f z = ((1 / γ) * ‖x - z‖ ^ (p - 1)) • (x - z) := by
  have hp1 : 1 < p + 1 := by linarith
  have hfd_pen : HasFDerivAt (fun y ↦ ‖x - y‖ ^ (p + 1) / ((p + 1) * γ))
      (innerSL ℝ (-(((1 / γ) * ‖x - z‖ ^ (p - 1)) • (x - z)))) z :=
    (hasFDerivAt_rpow_norm_sub_div_right x z hp1 hγ).congr_fderiv
      (by ext v; simp [show p + 1 - 2 = p - 1 by ring])
  refine ⟨fun hz ↦ ?_, fun hgrad ↦ ?_⟩
  · have hfd_sum : HasFDerivAt (fun y ↦ f y + ‖x - y‖ ^ (p + 1) / ((p + 1) * γ))
        (innerSL ℝ (gradient f z - ((1 / γ) * ‖x - z‖ ^ (p - 1)) • (x - z))) z :=
      ((hasFDerivAt_innerSL_gradient (hf_diff z)).add hfd_pen).congr_fderiv
        (by ext v; simp [sub_eq_add_neg])
    have hmin : IsMinOn (fun y ↦ f y + ‖x - y‖ ^ (p + 1) / ((p + 1) * γ)) Set.univ z :=
      isMinOn_univ_iff.2 fun y ↦ by
        simpa only [highOrderProxObj_apply, erealOfReal_apply, ← EReal.coe_add,
          EReal.coe_le_coe_iff] using
          isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz) y
    have hself := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
      L (gradient f z - ((1 / γ) * ‖x - z‖ ^ (p - 1)) • (x - z)))
      ((hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hfd_sum)
    simp only [innerSL_apply_apply, zero_apply, real_inner_self_eq_norm_sq] at hself
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hself))
  · refine mem_highOrderProxOp_of_isMinOn
      (by rw [highOrderProxObj_apply, erealOfReal_apply, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [highOrderProxObj_apply, erealOfReal_apply, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      (isMinOn_univ_iff.2 fun y ↦ ?_)
    rw [highOrderProxObj_apply, highOrderProxObj_apply, erealOfReal_apply, erealOfReal_apply,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := hf_conv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient (hf_diff z)) y
    have h2 := (convexOn_rpow_norm_sub_div x hp1.le hγ).add_inner_le_of_hasFDerivAt
      (g := fun w ↦ -(((1 / γ) * ‖x - w‖ ^ (p - 1)) • (x - w))) hfd_pen y
    rw [hgrad] at h1; rw [inner_neg_left] at h2; linarith

/-- Unique existence of the `(p + 1)`-proximal point on differentiable convex `f : ℝ^d → ℝ`. -/
theorem existsUnique_mem_highOrderProxOp_erealOfReal (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) : ∃! z, z ∈ highOrderProxOp (erealOfReal f) (p + 1) γ x := by
  have hp1 : 1 < p + 1 := by linarith
  have hthresh : ENNReal.ofReal γ < highOrderProxThreshold (erealOfReal f) (p + 1) := by
    let γ' : ℝ := γ + 1; have hγ'_pos : 0 < γ' := by positivity
    let c : ℝ := (p + 1) * γ' * (‖gradient f 0‖ + 1)
    have hc_pos : 0 < c := by dsimp [c]; positivity
    let R : ℝ := c ^ (1 / p); have hR_pos : 0 < R := Real.rpow_pos_of_pos hc_pos _
    have hbot_lt : (⊥ : EReal) < highOrderMoreauEnv (erealOfReal f) (p + 1) γ' 0 :=
      (EReal.bot_lt_coe (f 0 - ‖gradient f 0‖ * R)).trans_le <| le_highOrderMoreauEnv_iff.2 fun y ↦
        by
          rw [highOrderProxObj_apply, erealOfReal_apply, ← EReal.coe_add, EReal.coe_le_coe_iff,
            zero_sub, norm_neg]
          have hs := hf_conv.add_inner_le_of_hasFDerivAt
            (hasFDerivAt_innerSL_gradient (hf_diff 0)) y
          have hcs := real_inner_le_norm (-gradient f 0) y
          rw [inner_neg_left, norm_neg] at hcs; rw [sub_zero] at hs
          rcases le_or_gt ‖y‖ R with hle | hgt
          · nlinarith [mul_le_mul_of_nonneg_left hle (norm_nonneg (gradient f 0)),
              show 0 ≤ ‖y‖ ^ (p + 1) / ((p + 1) * γ') by positivity]
          · have hy_pos : 0 < ‖y‖ := hR_pos.trans hgt; have hr := Real.rpow_lt_rpow hR_pos.le hgt hp
            rw [show R ^ p = c by
              dsimp [R]; rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]]
              at hr
            have hm := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).2
              (by dsimp [c] at hr; linarith : (‖gradient f 0‖ + 1) * ((p + 1) * γ') < ‖y‖ ^ p))
              hy_pos
            rw [div_mul_eq_mul_div, ← Real.rpow_add_one hy_pos.ne'] at hm
            linarith [mul_nonneg (norm_nonneg (gradient f 0)) hR_pos.le]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hγ'_pos).2 (by dsimp [γ']; linarith))
      (by rw [highOrderProxThreshold_def]; exact le_sSup ⟨γ', hγ'_pos, rfl, 0, hbot_lt⟩)
  obtain ⟨z₀, hz₀⟩ := nonempty_highOrderProxOp (isProperPotential_erealOfReal f)
    (lowerSemicontinuous_erealOfReal hf_diff.continuous.lowerSemicontinuous) hp1 hγ hthresh x
  refine ⟨z₀, hz₀, fun z₁ hz₁ ↦ ?_⟩
  have hg₁ := (mem_highOrderProxOp_erealOfReal_iff hf_diff hf_conv hp hγ).1 hz₁
  have hg₀ := (mem_highOrderProxOp_erealOfReal_iff hf_diff hf_conv hp hγ).1 hz₀
  have h1 := hf_conv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient (hf_diff z₁)) z₀
  have h2 := hf_conv.add_inner_le_of_hasFDerivAt (hasFDerivAt_innerSL_gradient (hf_diff z₀)) z₁
  rw [show z₀ - z₁ = -(z₁ - z₀) by abel, inner_neg_right] at h1
  have hmono : 0 ≤ ⟪gradient f z₁ - gradient f z₀, z₁ - z₀⟫ := by rw [inner_sub_left]; linarith
  rw [show z₁ - z₀ = -((x - z₁) - (x - z₀)) by abel, hg₁, hg₀, inner_neg_right] at hmono
  by_cases heq_norm : ‖x - z₁‖ = ‖x - z₀‖
  · by_cases h0 : x - z₁ = 0
    · exact sub_right_inj.1 (h0.trans (norm_eq_zero.1 (heq_norm ▸ norm_eq_zero.2 h0)).symm)
    have hc := mul_pos (one_div_pos.2 hγ) (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) (p - 1))
    rw [← heq_norm, ← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq] at hmono
    exact sub_right_inj.1 (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
      (le_antisymm (nonpos_of_mul_nonpos_right (neg_nonneg.1 hmono) hc) (sq_nonneg _)))))
  · exfalso; generalize x - z₁ = u₁ at hmono heq_norm; generalize x - z₀ = u₀ at hmono heq_norm
    have hself (u v : EuclideanSpace ℝ (Fin d)) :
        ⟪(‖u‖ ^ (p - 1)) • u, u⟫ = ‖u‖ ^ p * ‖u‖ ∧ ⟪(‖u‖ ^ (p - 1)) • u, v⟫ ≤ ‖u‖ ^ p * ‖v‖ := by
      by_cases hu : u = 0; · simp [hu, Real.zero_rpow hp.ne']
      have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hp_eq : ‖u‖ ^ (p - 1) * ‖u‖ = ‖u‖ ^ p := by
        rw [← Real.rpow_add_one hn.ne', sub_add_cancel]
      exact ⟨by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc, hp_eq],
        by rw [real_inner_smul_left, ← hp_eq, mul_assoc]
           exact mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (Real.rpow_nonneg hn.le _)⟩
    rw [← smul_smul, ← smul_smul, ← smul_sub (1 / γ), real_inner_smul_left] at hmono
    have hle0 := nonpos_of_mul_nonpos_right (neg_nonneg.1 hmono) (one_div_pos.2 hγ)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, (hself u₁ u₀).1, (hself u₀ u₁).1] at hle0
    rcases lt_or_gt_of_ne heq_norm with hlt | hgt
    · linarith [(hself u₁ u₀).2, (hself u₀ u₁).2, mul_pos_of_neg_of_neg
        (sub_neg.2 (Real.rpow_lt_rpow (norm_nonneg _) hlt hp)) (sub_neg.2 hlt)]
    · linarith [(hself u₁ u₀).2, (hself u₀ u₁).2,
        mul_pos (sub_pos.2 (Real.rpow_lt_rpow (norm_nonneg _) hgt hp)) (sub_pos.2 hgt)]

private lemma norm_sub_and_eq_of_mem_highOrderProxOp (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ highOrderProxOp (erealOfReal f) (p + 1) γ x) :
    ‖x - z‖ = (γ * ‖gradient f z‖) ^ (1 / p) ∧
      z = x - (γ / ‖gradient f z‖ ^ (p - 1)) ^ (1 / p) • gradient f z := by
  have hf_fermat := (mem_highOrderProxOp_erealOfReal_iff hf_diff hf_conv hp hγ).1 hz
  by_cases hg : gradient f z = 0
  · have hxz : x - z = 0 := by
      by_contra hne; rw [hg] at hf_fermat; exact hne ((smul_eq_zero.1 hf_fermat.symm).resolve_left
        (mul_pos (one_div_pos.2 hγ) (Real.rpow_pos_of_pos (norm_pos_iff.2 hne) (p - 1))).ne')
    exact ⟨by rw [hxz, norm_zero, hg, norm_zero, mul_zero, Real.zero_rpow (one_div_pos.2 hp).ne'],
      by rw [hg, smul_zero, sub_zero, sub_eq_zero.1 hxz]⟩
  have hgn : 0 < ‖gradient f z‖ := norm_pos_iff.2 hg
  have hn : 0 < ‖x - z‖ := norm_pos_iff.2 fun h0 ↦ hg (by rw [hf_fermat, h0, smul_zero])
  have hc_pos := mul_pos (one_div_pos.2 hγ) (Real.rpow_pos_of_pos hn (p - 1))
  have hnorm_eq : ‖x - z‖ ^ p = γ * ‖gradient f z‖ := by
    have h1 := congrArg norm hf_fermat; rw [norm_smul, Real.norm_of_nonneg hc_pos.le, mul_assoc,
      ← Real.rpow_add_one hn.ne', sub_add_cancel] at h1; rw [h1]; field_simp [hγ.ne']
  have hxz_norm : ‖x - z‖ = (γ * ‖gradient f z‖) ^ (1 / p) := by
    rw [← hnorm_eq, ← Real.rpow_mul hn.le, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hinv : ((1 / γ) * ‖x - z‖ ^ (p - 1))⁻¹ = (γ / ‖gradient f z‖ ^ (p - 1)) ^ (1 / p) := by
    have h1 : ((1 / γ) * ‖x - z‖ ^ (p - 1))⁻¹ = (γ * ‖gradient f z‖) ^ (1 / p) / ‖gradient f z‖ :=
      eq_div_of_mul_eq hgn.ne' <| (inv_mul_eq_iff_eq_mul₀ hc_pos.ne').2 <| by
        rw [← hxz_norm, mul_assoc, ← Real.rpow_add_one hn.ne', sub_add_cancel, hnorm_eq]
        field_simp [hγ.ne']
    rw [h1]; refine (Real.rpow_left_inj (by positivity) (by positivity) hp.ne').1 ?_
    rw [Real.div_rpow (by positivity) hgn.le, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one,
      show ‖gradient f z‖ ^ p = ‖gradient f z‖ ^ (p - 1) * ‖gradient f z‖ by
        rw [← Real.rpow_add_one hgn.ne', sub_add_cancel]]; field_simp [hgn.ne']
  have h2 := congrArg (((1 / γ) * ‖x - z‖ ^ (p - 1))⁻¹ • ·) hf_fermat
  rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul, hinv, eq_comm] at h2
  exact ⟨hxz_norm, eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h2).symm⟩

/-- Doubly implicit gradient-step representation of `(p + 1)`-proximal points (`0 < p`, `0 < γ`). -/
theorem highOrderProxOp_eq_sub_rpow_smul_gradient (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ highOrderProxOp (erealOfReal f) (p + 1) γ x) :
    z = x - (γ / ‖gradient f z‖ ^ (p - 1)) ^ (1 / p) • gradient f z :=
  (norm_sub_and_eq_of_mem_highOrderProxOp hf_diff hf_conv hp hγ hz).2

/-- Exact equivalence between `highOrderProxOp (erealOfReal f) (p + 1) γ x` and adaptive-radius
`realBrox f ((γ * ‖gradient f u‖) ^ (1 / p)) x` (`0 < p`, `0 < γ`). -/
theorem mem_highOrderProxOp_iff_mem_realBrox (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x u : EuclideanSpace ℝ (Fin d)} : u ∈ highOrderProxOp (erealOfReal f) (p + 1) γ x ↔
      u ∈ realBrox f ((γ * ‖gradient f u‖) ^ (1 / p)) x := by
  set t : ℝ := (γ * ‖gradient f u‖) ^ (1 / p); refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨hnorm, hu_eq⟩ := norm_sub_and_eq_of_mem_highOrderProxOp hf_diff hf_conv hp hγ hu
    by_cases hg : gradient f u = 0
    · have ht0 : t = 0 := by dsimp [t]; rw [hg, norm_zero, mul_zero, Real.zero_rpow (by positivity)]
      rw [ht0, show u = x by rw [hu_eq, hg, smul_zero, sub_zero], mem_realBrox_iff,
        Metric.closedBall_zero]; exact ⟨mem_singleton x, fun z hz ↦ by rw [mem_singleton_iff.1 hz]⟩
    have hgn : 0 < ‖gradient f u‖ := norm_pos_iff.2 hg
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hγ₀_pos : 0 < (t / ‖gradient f u‖).toNNReal := Real.toNNReal_pos.2 (div_pos ht_pos hgn)
    have hfermat := (mem_highOrderProxOp_erealOfReal_iff hf_diff hf_conv hp hγ).1 hu
    have htp : t ^ p = γ * ‖gradient f u‖ := by
      dsimp [t]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    have hc_eq : (1 / γ) * ‖x - u‖ ^ (p - 1) = ‖gradient f u‖ / t := by
      rw [hnorm]; have hs : t ^ (p - 1) * t = t ^ p := by
        rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
      field_simp [hγ.ne', ht_pos.ne']; linarith
    have hprox : u = proximalOp (erealOfReal f) (t / ‖gradient f u‖).toNNReal x := by
      rw [eq_proximalOp_erealOfReal_iff hf_diff hf_conv hγ₀_pos,
        Real.coe_toNNReal _ (div_pos ht_pos hgn).le, show (t / ‖gradient f u‖) • gradient f u =
          x - u by nth_rw 2 [hfermat]; rw [hc_eq, smul_smul, div_mul_div_cancel₀ hgn.ne',
            div_self ht_pos.ne', one_smul], add_sub_cancel]
    have hmem := proximalOp_mem_realBrox hf_diff hf_conv hγ₀_pos x; dsimp only at hmem
    rwa [← hprox, Real.coe_toNNReal _ (div_pos ht_pos hgn).le, div_mul_cancel₀ t hgn.ne'] at hmem
  · rw [mem_highOrderProxOp_erealOfReal_iff hf_diff hf_conv hp hγ]
    by_cases hg : gradient f u = 0
    · have ht0 : t = 0 := by dsimp [t]; rw [hg, norm_zero, mul_zero, Real.zero_rpow (by positivity)]
      rw [ht0, mem_realBrox_iff, Metric.closedBall_zero] at hu
      obtain rfl := mem_singleton_iff.1 hu.1; rw [hg, sub_self, smul_zero]
    have hgn : 0 < ‖gradient f u‖ := norm_pos_iff.2 hg
    have ht_pos : 0 < t := by dsimp [t]; positivity
    obtain ⟨_, hnorm, hu_eq⟩ := eq_sub_smul_gradient_of_mem_realBrox hf_diff hf_conv ht_pos hu
      (fun hm ↦ hg ((mem_realMinimizers_iff_gradient_eq_zero hf_diff hf_conv).1 hm))
    have htp : t ^ p = γ * ‖gradient f u‖ := by
      dsimp [t]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
    have hscalar : (1 / γ) * t ^ (p - 1) * (t / ‖gradient f u‖) = 1 := by
      have hs : t ^ (p - 1) * t = t ^ p := by rw [← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
      field_simp [hγ.ne', hgn.ne']; linarith
    rw [hnorm, sub_eq_of_eq_add' (eq_sub_iff_add_eq.1 hu_eq).symm, smul_smul, hscalar, one_smul]

/-- Forward inclusion from `(p + 1)`-proximal steps to adaptive-radius `BPM` steps. -/
theorem mem_realBrox_of_mem_highOrderProxOp (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ highOrderProxOp (erealOfReal f) (p + 1) γ x) :
    u ∈ realBrox f ((γ * ‖gradient f u‖) ^ (1 / p)) x :=
  (mem_highOrderProxOp_iff_mem_realBrox hf_diff hf_conv hp hγ).1 hu
/-- Converse inclusion from adaptive-radius `BPM` steps to `(p + 1)`-proximal steps. -/
theorem mem_highOrderProxOp_of_mem_realBrox (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ realBrox f ((γ * ‖gradient f u‖) ^ (1 / p)) x) :
    u ∈ highOrderProxOp (erealOfReal f) (p + 1) γ x :=
  (mem_highOrderProxOp_iff_mem_realBrox hf_diff hf_conv hp hγ).2 hu

/-- Fejér distance monotonicity and objective monotonicity along higher-order `BPM`. -/
theorem bpm_highOrder_fejer_and_antitone (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : ∀ k, x (k + 1) ∈ realBrox f ((γ * ‖gradient f (x (k + 1))‖) ^ (1 / p)) (x k)) :
    (∀ k, ‖x (k + 1) - x_star‖ ≤ ‖x k - x_star‖) ∧ Antitone (fun k ↦ f (x k)) := by
  have hprox := fun k ↦ mem_highOrderProxOp_of_mem_realBrox hf_diff hf_conv hp hγ (hseq k)
  refine ⟨fun k ↦ ?_, antitone_nat_of_succ_le fun k ↦ ?_⟩
  · by_cases hxk : x k = x (k + 1); · rw [hxk]
    have hc_pos := mul_pos (one_div_pos.2 hγ)
      (Real.rpow_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hxk)) (p - 1))
    have hfermat := (mem_highOrderProxOp_erealOfReal_iff hf_diff hf_conv hp hγ).1 (hprox k)
    have hsupp := hf_conv.add_inner_le_of_hasFDerivAt
      (hasFDerivAt_innerSL_gradient (hf_diff (x (k + 1)))) x_star
    rw [show x_star - x (k + 1) = -(x (k + 1) - x_star) by abel, inner_neg_right] at hsupp
    have hip_nn : 0 ≤ ⟪gradient f (x (k + 1)), x (k + 1) - x_star⟫ := by
      linarith [mem_realMinimizers_iff.1 hx_star (x (k + 1))]
    rw [hfermat, real_inner_smul_left] at hip_nn
    have hip_dir := nonneg_of_mul_nonneg_right hip_nn hc_pos
    have hexp := norm_add_sq_real (x k - x (k + 1)) (x (k + 1) - x_star)
    rw [sub_add_sub_cancel] at hexp
    nlinarith [sq_nonneg ‖x k - x (k + 1)‖, norm_nonneg (x (k + 1) - x_star),
      norm_nonneg (x k - x_star)]
  · have hle := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp (hprox k)) (x k)
    simp only [highOrderProxObj_apply, erealOfReal_apply, sub_self, norm_zero,
      Real.zero_rpow (by linarith : p + 1 ≠ 0), zero_div, EReal.coe_zero, add_zero,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith [show 0 ≤ ‖x k - x (k + 1)‖ ^ (p + 1) / ((p + 1) * γ) by positivity]

private lemma one_le_two_mul_four_mul_rpow {p : ℝ} (hp : 0 < p) : 1 ≤ 2 * (4 * p) ^ p := by
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / (4 * p))) hp.le
  rw [one_div, Real.log_inv, mul_neg, mul_sub, mul_one,
    show p * (4 * p)⁻¹ = 1 / 4 by field_simp [hp.ne']] at hlog
  have hexp := (by linarith [Real.add_one_le_exp (-1 / 4)] : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4)).trans
    (Real.exp_le_exp.2 (by linarith : -1 / 4 ≤ Real.log (4 * p) * p))
  rw [Real.rpow_def_of_pos (by positivity : 0 < 4 * p)]; linarith

/-- Non-asymptotic `O(1 / K ^ p)` convergence bound for adaptive-radius higher-order `BPM`. -/
theorem bpm_highOrder_suboptimality_le (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f)
    {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : ∀ k, x (k + 1) ∈ realBrox f ((γ * ‖gradient f (x (k + 1))‖) ^ (1 / p)) (x k))
    {K : ℕ} (hK : 1 ≤ K) : f (x K) - f x_star ≤
      (2 * (4 * p) ^ p / (p + 1)) * ‖x 0 - x_star‖ ^ (p + 1) / (γ * (K : ℝ) ^ p) := by
  have hp1 : 0 < p + 1 := by linarith
  obtain ⟨hfejer_step, hanti⟩ := bpm_highOrder_fejer_and_antitone hf_diff hf_conv hp hγ hx_star hseq
  have hanti_d : Antitone (fun k ↦ ‖x k - x_star‖) := antitone_nat_of_succ_le hfejer_step
  have hfejer : ∀ k, ‖x k - x_star‖ ≤ ‖x 0 - x_star‖ := fun k ↦ hanti_d (Nat.zero_le k)
  set D₀ : ℝ := ‖x 0 - x_star‖; set Δ : ℕ → ℝ := fun k ↦ f (x k) - f x_star
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star (x k))
  rcases eq_or_lt_of_le (norm_nonneg (x 0 - x_star)) with hD₀0 | hD₀_pos
  · rw [sub_eq_zero.1 (norm_le_zero_iff.1 ((hfejer K).trans hD₀0.symm.le)), sub_self]; positivity
  have hD₀p_pos : 0 < D₀ ^ (p + 1) := Real.rpow_pos_of_pos hD₀_pos _
  have hprox := fun k ↦ mem_highOrderProxOp_of_mem_realBrox hf_diff hf_conv hp hγ (hseq k)
  have hstep_α : ∀ (k : ℕ) {α : ℝ}, 0 ≤ α → α ≤ 1 →
      Δ (k + 1) ≤ (1 - α) * Δ k + α ^ (p + 1) * D₀ ^ (p + 1) / ((p + 1) * γ) := by
    intro k α hα0 hα1; let z : EuclideanSpace ℝ (Fin d) := (1 - α) • x k + α • x_star
    have hle := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp (hprox k)) z
    simp only [highOrderProxObj_apply, erealOfReal_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have hfz := hf_conv.2 (mem_univ (x k)) (mem_univ x_star) (sub_nonneg.2 hα1) hα0
      (sub_add_cancel 1 α)
    have hxz : x k - z = α • (x k - x_star) := by
      calc x k - z = ((1 - α) + α) • x k - ((1 - α) • x k + α • x_star) := by simp [z]
        _ = α • (x k - x_star) := by module
    have hpen_z := div_le_div_of_nonneg_right ((by
      rw [hxz, norm_smul, Real.norm_of_nonneg hα0, Real.mul_rpow hα0 (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hfejer k) hp1.le)
        (Real.rpow_nonneg hα0 _)) : ‖x k - z‖ ^ (p + 1) ≤ α ^ (p + 1) * D₀ ^ (p + 1))
      (mul_pos hp1 hγ).le
    simp only [smul_eq_mul] at hfz; dsimp [Δ]
    linarith [show 0 ≤ ‖x k - x (k + 1)‖ ^ (p + 1) / ((p + 1) * γ) by positivity]
  have hΔ1 : Δ 1 ≤ D₀ ^ (p + 1) / ((p + 1) * γ) := by
    simpa [Real.one_rpow] using hstep_α 0 zero_le_one le_rfl
  rcases eq_or_lt_of_le hK with rfl | hK_gt1
  · simp only [Nat.cast_one, Real.one_rpow, mul_one]; have h1le := one_le_two_mul_four_mul_rpow hp
    rw [show D₀ ^ (p + 1) / ((p + 1) * γ) = (1 / (p + 1)) * D₀ ^ (p + 1) / γ by
      field_simp [hp1.ne', hγ.ne']] at hΔ1; exact hΔ1.trans (by gcongr)
  · let c₀ : ℝ := (p + 1) * γ / (2 * D₀ ^ (p + 1))
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    let γ_desc : ℝ := (1 / 2) * c₀ ^ (1 / p)
    have hγ_desc_pos : 0 < γ_desc := by dsimp [γ_desc]; positivity
    have hpow_step : ∀ j ≥ 1, γ_desc * (Δ j) ^ (1 + 1 / p) ≤ Δ j - Δ (j + 1) := fun j hj ↦ by
      rcases eq_or_lt_of_le (hΔ_nn j) with h0 | hΔj_pos
      · rw [← h0, Real.zero_rpow (by positivity), mul_zero]; dsimp [Δ]; linarith [hanti j.le_succ]
      have hΔj_le : Δ j ≤ D₀ ^ (p + 1) / ((p + 1) * γ) :=
        (show Δ j ≤ Δ 1 by dsimp [Δ]; linarith [hanti hj]).trans hΔ1
      have hcΔ_le : c₀ * Δ j ≤ 1 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hΔj_le hc₀_pos.le
        linarith [show c₀ * (D₀ ^ (p + 1) / ((p + 1) * γ)) = 1 / 2 by
          dsimp [c₀]; field_simp [hp1.ne', hγ.ne', hD₀p_pos.ne']]
      let α : ℝ := (c₀ * Δ j) ^ (1 / p)
      have hα1 : α ≤ 1 := (Real.rpow_le_rpow (by positivity) (by linarith)
        (by positivity)).trans_eq (Real.one_rpow _)
      have hrec := hstep_α j (Real.rpow_nonneg (by positivity) _) hα1
      have hαp : α ^ p = c₀ * Δ j := by
        dsimp [α]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      have hα_pos : 0 < α := Real.rpow_pos_of_pos (mul_pos hc₀_pos hΔj_pos) _
      have hpen_eq : α ^ (p + 1) * D₀ ^ (p + 1) / ((p + 1) * γ) = (1 / 2) * α * Δ j := by
        rw [Real.rpow_add_one hα_pos.ne', hαp]; dsimp [c₀]
        field_simp [hp1.ne', hγ.ne', hD₀p_pos.ne']
      have hlhs_eq : γ_desc * (Δ j) ^ (1 + 1 / p) = (1 / 2) * α * Δ j := by
        dsimp [γ_desc, α]
        rw [Real.mul_rpow hc₀_pos.le hΔj_pos.le, Real.rpow_add hΔj_pos, Real.rpow_one]; ring
      linarith
    have huniv := power_descent_le_universal (ζ := 1 / p) (one_div_pos.2 hp) hγ_desc_pos
      (fun j _ ↦ hΔ_nn j) hpow_step hK_gt1; rw [one_div_one_div] at huniv
    have hKm1 : (K : ℝ) / 2 ≤ ((K - 1 : ℕ) : ℝ) := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_gt1
      rw [Nat.cast_sub hK, Nat.cast_one]; linarith
    have hbase_le : (1 / (4 * p)) * c₀ ^ (1 / p) * (K : ℝ) ≤
        (1 / p) * γ_desc * ((K - 1 : ℕ) : ℝ) := by
      dsimp [γ_desc]
      have hmul := mul_le_mul_of_nonneg_left hKm1 (by positivity : 0 ≤ (1 / (2 * p)) * c₀ ^ (1 / p))
      linarith [show (1 / (2 * p)) * c₀ ^ (1 / p) * ((K : ℝ) / 2) =
        (1 / (4 * p)) * c₀ ^ (1 / p) * (K : ℝ) by ring,
        show (1 / (2 * p)) * c₀ ^ (1 / p) * ((K - 1 : ℕ) : ℝ) =
          (1 / p) * ((1 / 2) * c₀ ^ (1 / p)) * ((K - 1 : ℕ) : ℝ) by ring]
    have h4p_pos : 0 < (4 * p) ^ p := Real.rpow_pos_of_pos (by positivity) p
    have hKp_pos : 0 < (K : ℝ) ^ p :=
      Real.rpow_pos_of_pos (by exact_mod_cast (zero_lt_one.trans hK_gt1)) p
    have hden_eq : ((1 / (4 * p)) * c₀ ^ (1 / p) * (K : ℝ)) ^ p =
        ((p + 1) / (2 * (4 * p) ^ p)) * (γ * (K : ℝ) ^ p) / D₀ ^ (p + 1) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc₀_pos.le,
        one_div_mul_cancel hp.ne', Real.rpow_one, Real.div_rpow zero_le_one (by positivity),
        Real.one_rpow]; dsimp [c₀]; ring
    have hden_ge := hden_eq ▸ Real.rpow_le_rpow (by positivity) hbase_le hp.le
    refine huniv.trans ((one_div_le_one_div_of_le (by positivity) hden_ge).trans_eq ?_)
    field_simp [hp1.ne', hγ.ne', hD₀p_pos.ne', h4p_pos.ne']

/-- Asymptotic `O(1 / K ^ p)` convergence rate for adaptive-radius higher-order `BPM`. -/
theorem bpm_highOrder_isBigO (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 < γ) {x_star : EuclideanSpace ℝ (Fin d)}
    (hx_star : x_star ∈ realMinimizers f) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : ∀ k, x (k + 1) ∈ realBrox f ((γ * ‖gradient f (x (k + 1))‖) ^ (1 / p)) (x k)) :
    (fun K : ℕ ↦ f (x K) - f x_star) =O[atTop] (fun K : ℕ ↦ 1 / (K : ℝ) ^ p) := by
  refine IsBigO.of_bound ((2 * (4 * p) ^ p / (p + 1)) * ‖x 0 - x_star‖ ^ (p + 1) / γ) ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) ^ p := Real.rpow_pos_of_pos (by exact_mod_cast hK) p
  rw [Real.norm_of_nonneg (sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star (x K))),
    Real.norm_of_nonneg (one_div_nonneg.2 hK_pos.le),
    show ((2 * (4 * p) ^ p / (p + 1)) * ‖x 0 - x_star‖ ^ (p + 1) / γ) * (1 / (K : ℝ) ^ p) =
      (2 * (4 * p) ^ p / (p + 1)) * ‖x 0 - x_star‖ ^ (p + 1) / (γ * (K : ℝ) ^ p) by ring]
  exact bpm_highOrder_suboptimality_le hf_diff hf_conv hp hγ hx_star hseq hK
end HighOrderBPM

section AcceleratedBPM
variable {d : ℕ}
/-- Quadratic smoothness majorant `u_y(z) = f(y) + ⟪∇f(y), z - y⟫ + (L / 2) ‖z - y‖^2`. -/
def quadUpper (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (y z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f y + ⟪gradient f y, z - y⟫ + (L / 2) * ‖z - y‖ ^ 2
theorem quadUpper_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    quadUpper f L y z = f y + ⟪gradient f y, z - y⟫ + (L / 2) * ‖z - y‖ ^ 2 := rfl
@[simp, grind =] theorem quadUpper_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    quadUpper f L y z = f y + ⟪gradient f y, z - y⟫ + (L / 2) * ‖z - y‖ ^ 2 := rfl
private lemma hasGradientAt_quadUpper (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadUpper f L y) (gradient f y + L • (z - y)) z := by
  have hlin := hasFDerivAt_innerSL_gradient (differentiable_linearApprox f y z)
  rw [gradient_linearApprox] at hlin
  have hquad : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (L / 2) * ‖w - y‖ ^ 2)
      (innerSL ℝ (L • (z - y))) z :=
    (((hasFDerivAt_id z).sub_const y).norm_sq.const_mul (L / 2)).congr_fderiv <| by
      ext v; simp only [smul_apply, ContinuousLinearMap.comp_id, id_eq, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat, innerSL_apply_apply, real_inner_smul_left]; ring
  exact (hlin.add hquad).congr_fderiv (by ext v; simp)
/-- The quadratic model `quadUpper f L y` is differentiable on `ℝ^d`. -/
theorem differentiable_quadUpper (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Differentiable ℝ (quadUpper f L y) :=
  fun z ↦ (hasGradientAt_quadUpper f L y z).differentiableAt
/-- For `0 ≤ L`, `quadUpper f L y` is convex on `Set.univ`. -/
theorem convexOn_quadUpper (f : EuclideanSpace ℝ (Fin d) → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (y : EuclideanSpace ℝ (Fin d)) : ConvexOn ℝ Set.univ (quadUpper f L y) :=
  (convexOn_linearApprox f y).add <|
    ((convexOn_rpow_norm_sub_div y (q := 2) (γ := 1) one_le_two zero_lt_one).smul hL).congr
      fun z _ ↦ by dsimp only; rw [norm_sub_rev y z, Real.rpow_two, smul_eq_mul]; ring
/-- Gradient of `quadUpper f L y` at `z`. -/
@[simp] theorem gradient_quadUpper (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y z : EuclideanSpace ℝ (Fin d)) :
    gradient (quadUpper f L y) z = gradient f y + L • (z - y) :=
  (hasGradientAt_quadUpper f L y z).gradient
/-- Mirror-step ball radius `t^x_{k+1}` of Accelerated `BPM` (`(A-BPM)`). -/
def abpmRadiusX (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (y_k x_k : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ := (((k : ℝ) + 1) / (2 * L)) * ‖gradient (linearApprox f y_k)
  (proximalOp (erealOfReal (linearApprox f y_k)) (((k : ℝ) + 1) / (2 * L)).toNNReal x_k)‖
theorem abpmRadiusX_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y_k x_k : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    abpmRadiusX f L y_k x_k k = (((k : ℝ) + 1) / (2 * L)) * ‖gradient (linearApprox f y_k)
      (proximalOp (erealOfReal (linearApprox f y_k)) (((k : ℝ) + 1) / (2 * L)).toNNReal x_k)‖ := rfl
/-- Auxiliary-step ball radius `t^y_{k+1}` of Accelerated `BPM` (`(A-BPM)`). -/
def abpmRadiusY (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) (y_k x_next : EuclideanSpace ℝ (Fin d))
    (k : ℕ) : ℝ := (((k : ℝ) + 1) / (2 * L)) * ‖gradient (quadUpper f L y_k)
  (proximalOp (erealOfReal (quadUpper f L y_k)) (((k : ℝ) + 1) / (2 * L)).toNNReal x_next)‖
theorem abpmRadiusY_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y_k x_next : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    abpmRadiusY f L y_k x_next k = (((k : ℝ) + 1) / (2 * L)) * ‖gradient (quadUpper f L y_k)
      (proximalOp (erealOfReal (quadUpper f L y_k)) (((k : ℝ) + 1) / (2 * L)).toNNReal x_next)‖ :=
  rfl
/-- Trajectory predicate for Accelerated `BPM` (`(A-BPM)`) initialized with `x 0 = y 0`. -/
def IsABPMSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin d)) : Prop := x 0 = y 0 ∧ ∀ k : ℕ,
  x (k + 1) ∈ realBrox (linearApprox f (y k)) (abpmRadiusX f L (y k) (x k) k) (x k) ∧
  y (k + 1) ∈ realBrox (quadUpper f L (y k)) (abpmRadiusY f L (y k) (x (k + 1)) k) (x (k + 1))
theorem isABPMSeq_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin d)) : IsABPMSeq f L x y = (x 0 = y 0 ∧ ∀ k : ℕ,
  x (k + 1) ∈ realBrox (linearApprox f (y k)) (abpmRadiusX f L (y k) (x k) k) (x k) ∧
  y (k + 1) ∈ realBrox (quadUpper f L (y k))
    (abpmRadiusY f L (y k) (x (k + 1)) k) (x (k + 1))) := rfl
@[simp, grind =] theorem isABPMSeq_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} : IsABPMSeq f L x y ↔ x 0 = y 0 ∧ ∀ k : ℕ,
  x (k + 1) ∈ realBrox (linearApprox f (y k)) (abpmRadiusX f L (y k) (x k) k) (x k) ∧
  y (k + 1) ∈ realBrox (quadUpper f L (y k))
    (abpmRadiusY f L (y k) (x (k + 1)) k) (x (k + 1)) := Iff.rfl

/-- Equivalence of `(A-BPM)` with proximal updates on `linearApprox` and `quadUpper` (`0 < L`). -/
theorem isABPMSeq_iff_proximalOp {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 < L)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} : IsABPMSeq f L x y ↔ x 0 = y 0 ∧ ∀ k : ℕ,
      x (k + 1) = proximalOp (erealOfReal (linearApprox f (y k)))
        (((k : ℝ) + 1) / (2 * L)).toNNReal (x k) ∧
      y (k + 1) = proximalOp (erealOfReal (quadUpper f L (y k)))
        (((k : ℝ) + 1) / (2 * L)).toNNReal (x (k + 1)) := by
  rw [isABPMSeq_iff]; refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hγ_pos : 0 < ((k : ℝ) + 1) / (2 * L) := by positivity
  have hγ_nn : 0 < (((k : ℝ) + 1) / (2 * L)).toNNReal := Real.toNNReal_pos.2 hγ_pos
  have hx_brox := realBrox_eq_singleton_proximalOp (differentiable_linearApprox f (y k))
    (convexOn_linearApprox f (y k)) hγ_nn (x k)
  have hy_brox := realBrox_eq_singleton_proximalOp (differentiable_quadUpper f L (y k))
    (convexOn_quadUpper f hL.le (y k)) hγ_nn (x (k + 1))
  dsimp only at hx_brox hy_brox; rw [Real.coe_toNNReal _ hγ_pos.le] at hx_brox hy_brox
  rw [abpmRadiusX_def, hx_brox, abpmRadiusY_def, hy_brox, mem_singleton_iff, mem_singleton_iff]

/-- Closed-form characterization of `(A-BPM)` iterates as linear-coupling updates (`0 < L`). -/
theorem isABPMSeq_iff_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 < L)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} : IsABPMSeq f L x y ↔ x 0 = y 0 ∧ ∀ k : ℕ,
      x (k + 1) = x k - (((k : ℝ) + 1) / (2 * L)) • gradient f (y k) ∧
      y (k + 1) = (2 / ((k : ℝ) + 3)) • x (k + 1) +
        (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (y k - L⁻¹ • gradient f (y k)) := by
  rw [isABPMSeq_iff_proximalOp hL]; refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  have hγ_pos : 0 < ((k : ℝ) + 1) / (2 * L) := by positivity
  have hγ_nn : 0 < (((k : ℝ) + 1) / (2 * L)).toNNReal := Real.toNNReal_pos.2 hγ_pos
  have hpx : proximalOp (erealOfReal (linearApprox f (y k)))
      (((k : ℝ) + 1) / (2 * L)).toNNReal (x k) =
      x k - (((k : ℝ) + 1) / (2 * L)) • gradient f (y k) := by
    symm; rw [eq_proximalOp_erealOfReal_iff (differentiable_linearApprox f (y k))
      (convexOn_linearApprox f (y k)) hγ_nn, Real.coe_toNNReal _ hγ_pos.le,
      gradient_linearApprox, sub_add_cancel]
  have hpy : proximalOp (erealOfReal (quadUpper f L (y k)))
      (((k : ℝ) + 1) / (2 * L)).toNNReal (x (k + 1)) = (2 / ((k : ℝ) + 3)) • x (k + 1) +
        (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (y k - L⁻¹ • gradient f (y k)) := by
    symm; rw [eq_proximalOp_erealOfReal_iff (differentiable_quadUpper f L (y k))
      (convexOn_quadUpper f hL.le (y k)) hγ_nn, Real.coe_toNNReal _ hγ_pos.le, gradient_quadUpper]
    have hk3_ne : ((k : ℝ) + 3) ≠ 0 := (by positivity : (0 : ℝ) < (k : ℝ) + 3).ne'
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hL.ne', hk3_ne]; ring
  rw [hpx, hpy]

/-- Existence of an `(A-BPM)` iterate pair `(x, y)` from any initial point `x₀ ∈ ℝ^d` (`0 < L`). -/
theorem exists_isABPMSeq (f : EuclideanSpace ℝ (Fin d) → ℝ) {L : ℝ} (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ x y : ℕ → EuclideanSpace ℝ (Fin d), x 0 = x₀ ∧ IsABPMSeq f L x y := by
  let xy : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := Nat.rec (x₀, x₀) fun k p ↦
    let x_next := p.1 - (((k : ℝ) + 1) / (2 * L)) • gradient f p.2
    (x_next, (2 / ((k : ℝ) + 3)) • x_next +
      (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (p.2 - L⁻¹ • gradient f p.2))
  exact ⟨fun k ↦ (xy k).1, fun k ↦ (xy k).2, rfl,
    (isABPMSeq_iff_eq hL).2 ⟨rfl, fun _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- One-dimensional `1`-smooth convex Huber loss on `EuclideanSpace ℝ (Fin 1)` (`δ = 7 / 20`). -/
def huberLoss (z : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if |z 0| ≤ 7 / 20 then (z 0) ^ 2 / 2 else (7 / 20) * |z 0| - (7 / 20) ^ 2 / 2
theorem huberLoss_def (z : EuclideanSpace ℝ (Fin 1)) : huberLoss z =
    if |z 0| ≤ 7 / 20 then (z 0) ^ 2 / 2 else (7 / 20) * |z 0| - (7 / 20) ^ 2 / 2 := rfl
private def huberClamp (s : ℝ) : ℝ :=
  if s < -(7 / 20) then -(7 / 20) else if s ≤ 7 / 20 then s else 7 / 20
private lemma huber_scalar_sandwich (s t : ℝ) :
    let h := fun u : ℝ ↦ if |u| ≤ 7 / 20 then u ^ 2 / 2 else (7 / 20) * |u| - (7 / 20) ^ 2 / 2
    0 ≤ h t - h s - huberClamp s * (t - s) ∧
      h t - h s - huberClamp s * (t - s) ≤ (t - s) ^ 2 / 2 := by
  intro h
  have h3 : ∀ u : ℝ, h u = if u < -(7 / 20) then -(7 / 20) * u - (7 / 20) ^ 2 / 2
      else if u ≤ 7 / 20 then u ^ 2 / 2 else (7 / 20) * u - (7 / 20) ^ 2 / 2 := fun u ↦ by
    dsimp [h]; split_ifs
    all_goals first | rfl | (rw [abs_of_neg (by linarith)]; ring) | rw [abs_of_pos (by linarith)] |
      (exfalso; revert ‹|u| ≤ 7 / 20›; rw [abs_le]; rintro ⟨_, _⟩; linarith) |
      (exfalso; exact ‹¬|u| ≤ 7 / 20› (abs_le.2 ⟨by linarith, by linarith⟩))
  rw [h3 t, h3 s]; dsimp [huberClamp]; split_ifs <;> refine ⟨?_, ?_⟩ <;>
    nlinarith [sq_nonneg (t - s), sq_nonneg (t + s), sq_nonneg (t - 7 / 20), sq_nonneg (t + 7 / 20)]
private lemma hasGradientAt_huberLoss (z : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt huberLoss (EuclideanSpace.single 0 (huberClamp (z 0))) z := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [ball_mem_nhds z (mul_pos two_pos hε)] with w hw
  rw [mem_ball, dist_eq_norm, fin1_norm', PiLp.sub_apply] at hw
  obtain ⟨hlow, hhigh⟩ := huber_scalar_sandwich (z 0) (w 0); dsimp at hlow hhigh
  have hinner : ⟪EuclideanSpace.single (0 : Fin 1) (huberClamp (z 0)), w - z⟫ =
      huberClamp (z 0) * (w 0 - z 0) := by
    rw [EuclideanSpace.inner_single_left, PiLp.sub_apply, conj_trivial, mul_comm]
  rw [huberLoss_def, huberLoss_def, hinner, Real.norm_of_nonneg hlow, fin1_norm', PiLp.sub_apply]
  nlinarith [abs_nonneg (w 0 - z 0), sq_abs (w 0 - z 0)]
/-- `huberLoss` is globally differentiable on `EuclideanSpace ℝ (Fin 1)`. -/
theorem differentiable_huberLoss : Differentiable ℝ huberLoss :=
  fun z ↦ (hasGradientAt_huberLoss z).differentiableAt
/-- `huberLoss` is convex on `Set.univ`. -/
theorem convexOn_huberLoss : ConvexOn ℝ Set.univ huberLoss := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let h : ℝ → ℝ := fun u ↦ if |u| ≤ 7 / 20 then u ^ 2 / 2 else (7 / 20) * |u| - (7 / 20) ^ 2 / 2
  let m : ℝ := a * x 0 + b * y 0; change h m ≤ a * h (x 0) + b * h (y 0)
  have hx_ge : 0 ≤ h (x 0) - h m - huberClamp m * (x 0 - m) := (huber_scalar_sandwich m (x 0)).1
  have hy_ge : 0 ≤ h (y 0) - h m - huberClamp m * (y 0 - m) := (huber_scalar_sandwich m (y 0)).1
  have hnn := add_nonneg (mul_nonneg ha hx_ge) (mul_nonneg hb hy_ge)
  linarith [show a * h (x 0) + b * h (y 0) - h m = a * (h (x 0) - h m - huberClamp m * (x 0 - m)) +
    b * (h (y 0) - h m - huberClamp m * (y 0 - m)) by
      dsimp [m]; linear_combination (-h m + huberClamp m * (a * x 0 + b * y 0)) * hab.symm]
/-- `huberLoss` has `1`-Lipschitz gradient on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasLipschitzGrad_huberLoss : HasLipschitzGrad 1 huberLoss (gradient huberLoss) := by
  refine ⟨zero_le_one, fun z ↦ hasFDerivAt_innerSL_gradient (differentiable_huberLoss z),
    fun z w ↦ ?_⟩
  rw [(hasGradientAt_huberLoss z).gradient, (hasGradientAt_huberLoss w).gradient,
    one_mul, fin1_norm', fin1_norm', PiLp.sub_apply, PiLp.sub_apply, fin1_single', fin1_single']
  dsimp [huberClamp]; split_ifs <;> rw [abs_le] <;> refine ⟨?_, ?_⟩ <;>
    linarith [neg_abs_le (z 0 - w 0), le_abs_self (z 0 - w 0)]
/-- `0` is a global minimizer of `huberLoss` with `huberLoss 0 = 0`. -/
theorem zero_mem_realMinimizers_huberLoss :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ realMinimizers huberLoss ∧ huberLoss 0 = 0 := by
  refine ⟨(mem_realMinimizers_iff_gradient_eq_zero differentiable_huberLoss convexOn_huberLoss).2
    ?_, by rw [huberLoss_def, PiLp.zero_apply]; norm_num⟩
  rw [(hasGradientAt_huberLoss 0).gradient, fin1_ext', fin1_single', PiLp.zero_apply]
  dsimp [huberClamp]; norm_num

/-- Counterexample showing that the mirror sequence `x_K` of `(A-BPM)` on `1`-smooth convex
`huberLoss` violates `f(x_K) - f_⋆ ≤ 2 * L * ‖x_0 - x_⋆‖^2 / (K * (K + 1))` at `K = 5`
(`1057 / 4800 > 27 / 125`). -/
theorem not_thm_agm_bprox_mirror_iterate :
    ∃ x y : ℕ → EuclideanSpace ℝ (Fin 1), Differentiable ℝ huberLoss ∧
      ConvexOn ℝ Set.univ huberLoss ∧ HasLipschitzGrad 1 huberLoss (gradient huberLoss) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ realMinimizers huberLoss ∧ (x 0) 0 = 9 / 5 ∧
      IsABPMSeq huberLoss 1 x y ∧
      2 * 1 * ‖x 0 - (0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 / ((5 : ℝ) * (5 + 1)) <
        huberLoss (x 5) - huberLoss 0 := by
  let step : ℕ → ℝ × ℝ → ℝ × ℝ := fun k p ↦
    let xk1 := p.1 - (((k : ℝ) + 1) / (2 * 1)) * huberClamp p.2
    (xk1, (2 / ((k : ℝ) + 3)) * xk1 +
      (((k : ℝ) + 1) / ((k : ℝ) + 3)) * (p.2 - (1 : ℝ)⁻¹ * huberClamp p.2))
  let xy : ℕ → ℝ × ℝ := Nat.rec (9 / 5, 9 / 5) step
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ EuclideanSpace.single 0 (xy k).1
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ EuclideanSpace.single 0 (xy k).2
  have hseq : IsABPMSeq huberLoss 1 x y := by
    rw [isABPMSeq_iff_eq zero_lt_one]; refine ⟨rfl, fun k ↦ ?_⟩
    have hyg : gradient huberLoss (y k) = EuclideanSpace.single 0 (huberClamp (xy k).2) := by
      simpa [y] using (hasGradientAt_huberLoss (y k)).gradient
    exact ⟨fin1_ext'.2 (by rw [hyg]; simp [x, xy, step]),
      fin1_ext'.2 (by rw [hyg]; simp [x, y, xy, step])⟩
  have h1 : xy 1 = (13 / 8, 47 / 30) := by change step 0 _ = _; norm_num [step, huberClamp]
  have h2 : xy 2 = (51 / 40, 299 / 240) := by
    change step 1 (xy 1) = _; rw [h1]; norm_num [step, huberClamp]
  have h3 : xy 3 = (3 / 4, 67 / 80) := by
    change step 2 (xy 2) = _; rw [h2]; norm_num [step, huberClamp]
  have h4 : xy 4 = (1 / 20, 41 / 120) := by
    change step 3 (xy 3) = _; rw [h3]; norm_num [step, huberClamp]
  have hx5 : (xy 5).1 = -193 / 240 := by
    change (step 4 (xy 4)).1 = _; rw [h4]; norm_num [step, huberClamp]
  obtain ⟨hmin0, hval0⟩ := zero_mem_realMinimizers_huberLoss
  refine ⟨x, y, differentiable_huberLoss, convexOn_huberLoss, hasLipschitzGrad_huberLoss,
    hmin0, by simp [x, xy], hseq, ?_⟩
  have hval5 : huberLoss (x 5) = 1057 / 4800 := by
    change huberLoss (EuclideanSpace.single 0 (xy 5).1) = _
    rw [huberLoss_def, fin1_single', hx5]; norm_num
  have hnorm0 : ‖x 0 - (0 : EuclideanSpace ℝ (Fin 1))‖ = 9 / 5 := by
    rw [sub_zero, fin1_norm']; change |(EuclideanSpace.single 0 (9 / 5 : ℝ)) 0| = _
    rw [fin1_single']; norm_num
  rw [hval5, hval0, hnorm0]; norm_num

/-- Primal gradient-step sequence associated with `(A-BPM)`. -/
def abpmPrimalStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => y 0
  | k + 1 => y k - L⁻¹ • gradient f (y k)
@[simp, grind =] theorem abpmPrimalStep_zero (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) : abpmPrimalStep f L y 0 = y 0 := rfl
@[simp, grind =] theorem abpmPrimalStep_succ (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    abpmPrimalStep f L y (k + 1) = y k - L⁻¹ • gradient f (y k) := rfl

/-- Linear coupling invariant `((k + 2) • y k = k • abpmPrimalStep f L y k + 2 • x k)` (`0 < L`). -/
theorem abpm_coupling_eq {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 < L)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsABPMSeq f L x y) (k : ℕ) :
    ((k : ℝ) + 2) • y k = (k : ℝ) • abpmPrimalStep f L y k + (2 : ℝ) • x k := by
  obtain ⟨hx0, hupd⟩ := (isABPMSeq_iff_eq hL).1 hseq
  cases k with
  | zero => simp [hx0]
  | succ m =>
    have hy := (hupd m).2; have hm3 : ((m : ℝ) + 3) ≠ 0 := (by positivity : (0 : ℝ) < m + 3).ne'
    ext i; have hyi := congrArg (· i) hy
    simp only [abpmPrimalStep_succ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one] at hyi ⊢
    rw [show (m : ℝ) + 1 + 2 = (m : ℝ) + 3 by ring, hyi]; field_simp [hm3]; ring

/-- One-step Lyapunov monotonicity for `(A-BPM)` (`0 < L`, convex `L`-smooth `f`). -/
theorem abpm_lyapunov_le {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {L : ℝ} (hL : 0 < L) (hsmooth : HasLipschitzGrad L f (gradient f))
    (x_star : EuclideanSpace ℝ (Fin d)) {x y : ℕ → EuclideanSpace ℝ (Fin d)}
    (hseq : IsABPMSeq f L x y) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) *
        (f (abpmPrimalStep f L y (k + 1)) - f x_star) + 2 * L * ‖x (k + 1) - x_star‖ ^ 2 ≤
      (k : ℝ) * ((k : ℝ) + 1) * (f (abpmPrimalStep f L y k) - f x_star) +
        2 * L * ‖x k - x_star‖ ^ 2 := by
  obtain ⟨_, hupd⟩ := (isABPMSeq_iff_eq hL).1 hseq
  set w := abpmPrimalStep f L y; set g := gradient f (y k)
  have hgd : f (w (k + 1)) ≤ f (y k) - (1 / (2 * L)) * ‖g‖ ^ 2 := by
    have h1 := hsmooth.apply_le_add_inner_add_div_norm_sq (y k) (w (k + 1))
    rw [show w (k + 1) - y k = -(L⁻¹ • g) by dsimp [w, g]; abel, inner_neg_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hL.le)] at h1
    linarith [show -(L⁻¹ * ‖g‖ ^ 2) + L / 2 * (L⁻¹ * ‖g‖) ^ 2 =
      -(1 / (2 * L)) * ‖g‖ ^ 2 by field_simp [hL.ne']; ring]
  have hconv_w : f (y k) - f (w k) ≤ ⟪g, y k - w k⟫ := by
    have h := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (y k)) (w k)
    rw [show w k - y k = -(y k - w k) by abel, inner_neg_right] at h; linarith
  have hconv_s : f (y k) - f x_star ≤ ⟪g, y k - x_star⟫ := by
    have h := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt (y k)) x_star
    rw [show x_star - y k = -(y k - x_star) by abel, inner_neg_right] at h; linarith
  have hdist : 2 * L * ‖x (k + 1) - x_star‖ ^ 2 - 2 * L * ‖x k - x_star‖ ^ 2 =
      -2 * ((k : ℝ) + 1) * ⟪g, x k - x_star⟫ + (((k : ℝ) + 1) ^ 2 / (2 * L)) * ‖g‖ ^ 2 := by
    rw [show x (k + 1) - x_star = (x k - x_star) + -((((k : ℝ) + 1) / (2 * L)) • g) by
      rw [(hupd k).1]; abel, norm_add_sq_real, inner_neg_right, real_inner_smul_right,
      real_inner_comm (x k - x_star) g, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp [hL.ne']; ring
  have hcoup_vec : (2 : ℝ) • (x k - x_star) =
      (2 : ℝ) • (y k - x_star) + (k : ℝ) • (y k - w k) := by
    ext i; have hci := congrArg (· i) (abpm_coupling_eq hL hseq k)
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hci ⊢
    dsimp [w]; linarith
  have hcoup_ip : 2 * ⟪g, x k - x_star⟫ = 2 * ⟪g, y k - x_star⟫ + (k : ℝ) * ⟪g, y k - w k⟫ := by
    simpa only [inner_add_right, real_inner_smul_right] using congrArg (fun v ↦ ⟪g, v⟫) hcoup_vec
  have hmul_gd := mul_le_mul_of_nonneg_left
    (show f (w (k + 1)) - f x_star ≤ f (y k) - f x_star - (1 / (2 * L)) * ‖g‖ ^ 2 by linarith)
    (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2))
  have hmul_w := mul_le_mul_of_nonneg_left hconv_w
    (by positivity : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1))
  have hmul_s := mul_le_mul_of_nonneg_left hconv_s (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
  have hg_disc : (((k : ℝ) + 1) ^ 2 / (2 * L) -
      ((k : ℝ) + 1) * ((k : ℝ) + 2) * (1 / (2 * L))) * ‖g‖ ^ 2 =
      -(((k : ℝ) + 1) / (2 * L)) * ‖g‖ ^ 2 := by field_simp [hL.ne']; ring
  have hg_nonpos : -(((k : ℝ) + 1) / (2 * L)) * ‖g‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (sq_nonneg _)
  push_cast
  linear_combination hmul_gd + hmul_w + hmul_s + hdist - ((k : ℝ) + 1) * hcoup_ip +
    hg_disc + hg_nonpos

/-- Sharp repaired Accelerated `BPM` rate `2 * L * ‖x 0 - x_star‖ ^ 2 / (K * (K + 1))` on
`abpmPrimalStep` for convex `L`-smooth `f : ℝ^d → ℝ` (`0 < L`, `1 ≤ K`). -/
theorem abpm_primal_step_suboptimality_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f)) (x_star : EuclideanSpace ℝ (Fin d))
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsABPMSeq f L x y) {K : ℕ} (hK : 1 ≤ K) :
    f (abpmPrimalStep f L y K) - f x_star ≤
      2 * L * ‖x 0 - x_star‖ ^ 2 / ((K : ℝ) * ((K : ℝ) + 1)) := by
  let V : ℕ → ℝ := fun k ↦
    (k : ℝ) * ((k : ℝ) + 1) * (f (abpmPrimalStep f L y k) - f x_star) + 2 * L * ‖x k - x_star‖ ^ 2
  have hVK : V K ≤ V 0 :=
    antitone_nat_of_succ_le (abpm_lyapunov_le hf_conv hL hsmooth x_star hseq) (Nat.zero_le K)
  simp only [V, Nat.cast_zero, zero_mul, zero_add] at hVK
  rw [le_div_iff₀ (mul_pos (by exact_mod_cast hK) (by positivity))]
  linarith [show 0 ≤ 2 * L * ‖x K - x_star‖ ^ 2 by positivity]

/-- Specialization of `abpm_primal_step_suboptimality_le` against `realOptVal f`. -/
theorem abpm_primal_step_realOptVal_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f))
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsABPMSeq f L x y) {K : ℕ} (hK : 1 ≤ K) :
    f (abpmPrimalStep f L y K) - realOptVal f ≤
      2 * L * ‖x 0 - x_star‖ ^ 2 / ((K : ℝ) * ((K : ℝ) + 1)) :=
  apply_eq_realOptVal_of_mem_realMinimizers hx_star ▸
    abpm_primal_step_suboptimality_le hf_conv hL hsmooth x_star hseq hK

/-- Asymptotic `O(1 / K ^ 2)` convergence rate of `abpmPrimalStep` for convex `L`-smooth `f`. -/
theorem abpm_primal_step_isBigO {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f (gradient f))
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ realMinimizers f)
    {x y : ℕ → EuclideanSpace ℝ (Fin d)} (hseq : IsABPMSeq f L x y) :
    (fun K : ℕ ↦ f (abpmPrimalStep f L y K) - f x_star) =O[atTop]
      (fun K : ℕ ↦ 1 / (K : ℝ) ^ 2) := by
  refine IsBigO.of_bound (2 * L * ‖x 0 - x_star‖ ^ 2) ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [Real.norm_of_nonneg (sub_nonneg.2 (mem_realMinimizers_iff.1 hx_star _)),
    Real.norm_of_nonneg (by positivity), mul_one_div]
  exact (abpm_primal_step_suboptimality_le hf_conv hL hsmooth x_star hseq hK).trans
    (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hK_pos) (by nlinarith))
end AcceleratedBPM

section NonVacuityWitness
private lemma hasGradientAt_anisotropicQuad2D' (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt anisotropicQuad2D
      (EuclideanSpace.single 0 (x 0 - 1) + EuclideanSpace.single 1 (2 * (x 1 - 2))) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [ball_mem_nhds x hε] with y hy; rw [mem_ball, dist_eq_norm] at hy
  have hnorm2 : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 = ‖y - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hinner : ⟪EuclideanSpace.single 0 (x 0 - 1) + EuclideanSpace.single 1 (2 * (x 1 - 2)),
      y - x⟫ = (x 0 - 1) * (y 0 - x 0) + 2 * (x 1 - 2) * (y 1 - x 1) := by
    rw [inner_add_left, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp
  rw [show anisotropicQuad2D y - anisotropicQuad2D x -
      ⟪EuclideanSpace.single 0 (x 0 - 1) + EuclideanSpace.single 1 (2 * (x 1 - 2)), y - x⟫ =
      (y 0 - x 0) ^ 2 / 2 + (y 1 - x 1) ^ 2 by
        rw [anisotropicQuad2D_def, anisotropicQuad2D_def, hinner]; ring,
    Real.norm_of_nonneg (by positivity)]
  nlinarith [hnorm2, sq_nonneg (y 0 - x 0), norm_nonneg (y - x)]

private lemma hasLipschitzGrad_anisotropicQuad2D :
    HasLipschitzGrad 2 anisotropicQuad2D (gradient anisotropicQuad2D) := by
  refine ⟨by norm_num,
    fun x ↦ hasFDerivAt_innerSL_gradient (hasGradientAt_anisotropicQuad2D' x).differentiableAt,
    fun x y ↦ ?_⟩
  have heval (a b : ℝ) :
      ((EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : EuclideanSpace ℝ (Fin 2)) 0) = a ∧
      ((EuclideanSpace.single 0 a + EuclideanSpace.single 1 b : EuclideanSpace ℝ (Fin 2)) 1) = b :=
    by simp
  have hgsq : ‖gradient anisotropicQuad2D x - gradient anisotropicQuad2D y‖ ^ 2 =
      (x 0 - y 0) ^ 2 + 4 * (x 1 - y 1) ^ 2 := by
    rw [(hasGradientAt_anisotropicQuad2D' x).gradient,
      (hasGradientAt_anisotropicQuad2D' y).gradient, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.sub_apply, (heval _ _).1, (heval _ _).1, (heval _ _).2, (heval _ _).2]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hxysq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
    norm_nonneg (gradient anisotropicQuad2D x - gradient anisotropicQuad2D y), norm_nonneg (x - y)]

/-- Joint non-degenerate `d = 2` witness on `anisotropicQuad2D` (`x₀ = (4, 6)`, `x_star = (1, 2)`)
simultaneously instantiating `bpm_eq_sub_smul_gradient_of_ballConvex`,
`highOrderProxOp_eq_sub_rpow_smul_gradient`, `bpm_highOrder_suboptimality_le`,
`bpm_highOrder_isBigO`, and `abpm_primal_step_suboptimality_le`. -/
theorem exists_anisotropicQuad2D_accelerated_bpm_witness :
    let f := anisotropicQuad2D
    ∃ (x₀ x_star : EuclideanSpace ℝ (Fin 2))
      (x_bc x_ho x_abpm y_abpm : ℕ → EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧ HasLipschitzGrad 2 f (gradient f) ∧
      x₀ ≠ x_star ∧ x_star ∈ realMinimizers f ∧ x_bc 0 = x₀ ∧ IsRealBallConvex f 1 ∧
      IsRealBPMSeq f (fun _ ↦ 1) x_bc ∧ x_bc 1 ∉ realMinimizers f ∧ gradient f (x_bc 1) ≠ 0 ∧
      x_bc 1 = x₀ - (1 / ‖gradient f (x_bc 1)‖) • gradient f (x_bc 1) ∧ x_ho 0 = x₀ ∧
      (∀ k, x_ho (k + 1) ∈ highOrderProxOp (erealOfReal f) ((2 : ℝ) + 1) 1 (x_ho k)) ∧
      (∀ k, x_ho (k + 1) ∈ realBrox f ((1 * ‖gradient f (x_ho (k + 1))‖) ^ (1 / (2 : ℝ)))
        (x_ho k)) ∧
      (∀ k, x_ho (k + 1) = x_ho k -
        (1 / ‖gradient f (x_ho (k + 1))‖ ^ ((2 : ℝ) - 1)) ^ (1 / (2 : ℝ)) •
          gradient f (x_ho (k + 1))) ∧
      (∀ K ≥ 1, f (x_ho K) - f x_star ≤
        (2 * (4 * (2 : ℝ)) ^ (2 : ℝ) / ((2 : ℝ) + 1)) * ‖x₀ - x_star‖ ^ ((2 : ℝ) + 1) /
          (1 * (K : ℝ) ^ (2 : ℝ))) ∧
      ((fun K : ℕ ↦ f (x_ho K) - f x_star) =O[atTop] (fun K : ℕ ↦ 1 / (K : ℝ) ^ (2 : ℝ))) ∧
      x_abpm 0 = x₀ ∧ IsABPMSeq f 2 x_abpm y_abpm ∧
      (∀ K ≥ 1, f (abpmPrimalStep f 2 y_abpm K) - f x_star ≤
        2 * 2 * ‖x₀ - x_star‖ ^ 2 / ((K : ℝ) * ((K : ℝ) + 1))) := by
  intro f; obtain ⟨x₀, x_star, x_bc, _, _, hf_diff, hf_conv, hx₀_ne, hx_star_min, hx_bc0,
    hx_bc_seq, hx_bc1_opt, _⟩ := exists_anisotropicQuad2D_nonsmooth_bpm_witness
  have hsmooth : HasLipschitzGrad 2 f (gradient f) := hasLipschitzGrad_anisotropicQuad2D
  have hf_bc : IsRealBallConvex f 1 := isRealBallConvex_of_convexOn hf_conv zero_lt_one
  obtain ⟨hg_bc1, heq_bc1⟩ := bpm_eq_sub_smul_gradient_of_ballConvex hf_diff (t := fun _ ↦ 1)
    (k := 0) hf_bc zero_lt_one (hx_bc_seq 0) hx_bc1_opt; rw [hx_bc0] at heq_bc1
  let x_ho : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec x₀ fun _ xk ↦
    (existsUnique_mem_highOrderProxOp_erealOfReal hf_diff hf_conv two_pos zero_lt_one xk).choose
  have hx_ho_prox : ∀ k, x_ho (k + 1) ∈ highOrderProxOp (erealOfReal f) ((2 : ℝ) + 1) 1 (x_ho k) :=
    fun k ↦ (existsUnique_mem_highOrderProxOp_erealOfReal hf_diff hf_conv two_pos zero_lt_one
      (x_ho k)).choose_spec.1
  have hx_ho_brox := fun k ↦
    mem_realBrox_of_mem_highOrderProxOp hf_diff hf_conv two_pos zero_lt_one (hx_ho_prox k)
  obtain ⟨x_abpm, y_abpm, hx_abpm0, habpm_seq⟩ := exists_isABPMSeq f two_pos x₀
  exact ⟨x₀, x_star, x_bc, x_ho, x_abpm, y_abpm, hf_diff, hf_conv, hsmooth, hx₀_ne, hx_star_min,
    hx_bc0, hf_bc, hx_bc_seq, hx_bc1_opt, hg_bc1, heq_bc1, rfl, hx_ho_prox, hx_ho_brox,
    fun k ↦ highOrderProxOp_eq_sub_rpow_smul_gradient hf_diff hf_conv two_pos zero_lt_one
      (hx_ho_prox k),
    fun K hK ↦ bpm_highOrder_suboptimality_le hf_diff hf_conv two_pos zero_lt_one hx_star_min
      hx_ho_brox hK,
    bpm_highOrder_isBigO hf_diff hf_conv two_pos zero_lt_one hx_star_min hx_ho_brox, hx_abpm0,
    habpm_seq, fun K hK ↦ hx_abpm0 ▸ abpm_primal_step_suboptimality_le hf_conv two_pos hsmooth
      x_star habpm_seq hK⟩
end NonVacuityWitness

end Papers.arxiv_2502_02002
end
