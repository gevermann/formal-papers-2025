module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Simonov, "Smoothness of solutions to
   the initial-boundary value problem for the telegraph equation on the half-line with a locally
   summable potential", arXiv:2503.09397, https://arxiv.org/abs/2503.09397. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09397.GoursatRegularity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexample to Classical Differentiability of the Full Goursat Kernel

Explicit construction of a locally summable Hermitian matrix potential $q$ whose primitive has
jump discontinuities at every positive rational, showing that the full Goursat kernel $w(x, t)$ can
fail to be classically differentiable on any neighborhood of $(x_0, t_0)$ with $0 < x_0 < t_0$
(`remark_nowhere_classical_wave_eq`).

## Main declarations

* `Papers.arxiv_2503_09397.remark_nowhere_classical_wave_eq`.

## Source correspondence

* `main.tex` (`arXiv:2503.09397`): Section 3 (Remark,
  lines 533--535).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09397

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal Interval Topology

private abbrev Qpos := {r : ℚ // 0 < r}

private def jumpWeight (r : Qpos) : ℝ := (1 / 3 : ℝ) ^ Encodable.encode r.1

private lemma jumpWeight_nonneg (r : Qpos) : 0 ≤ jumpWeight r := by
  dsimp [jumpWeight]; positivity

private lemma summable_jumpWeight : Summable jumpWeight := by
  refine Summable.of_nonneg_of_le jumpWeight_nonneg (fun _ ↦ le_rfl) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
    fun _ _ h ↦ Subtype.ext (Encodable.encode_injective h)

private lemma summable_jump_ite (P : Qpos → Prop) [DecidablePred P] :
    Summable (fun r : Qpos ↦ if P r then jumpWeight r else 0) :=
  Summable.of_nonneg_of_le (fun r ↦ by split_ifs <;> [exact jumpWeight_nonneg r; rfl])
    (fun r ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg r]) summable_jumpWeight

private def jumpPhi (s : ℝ) : ℝ := ∑' r : Qpos, if (r.1 : ℝ) ≤ s then jumpWeight r else 0

private def jumpPhiLeft (s : ℝ) : ℝ := ∑' r : Qpos, if (r.1 : ℝ) < s then jumpWeight r else 0

private lemma monotone_jumpPhi : Monotone jumpPhi := fun _ b hab ↦
  (summable_jump_ite _).tsum_le_tsum (fun r ↦ by
    split_ifs with h1 h2
    · rfl
    · exact absurd (h1.trans hab) h2
    · exact jumpWeight_nonneg r
    · rfl) (summable_jump_ite _)

private lemma jumpPhi_nonneg (s : ℝ) : 0 ≤ jumpPhi s :=
  tsum_nonneg fun r ↦ by split_ifs <;> [exact jumpWeight_nonneg r; rfl]

private lemma jumpPhi_le_sum (s : ℝ) : jumpPhi s ≤ ∑' r : Qpos, jumpWeight r :=
  (summable_jump_ite _).tsum_le_tsum
    (fun r ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg r]) summable_jumpWeight

private lemma tendsto_jumpPhi_right (u : ℝ) : Tendsto jumpPhi (𝓝[>] u) (𝓝 (jumpPhi u)) := by
  refine tendsto_tsum_of_dominated_convergence summable_jumpWeight (fun r ↦ ?_)
    (Filter.Eventually.of_forall fun _ r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> [exact jumpWeight_nonneg r; rfl])]
      split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg r])
  by_cases h : (r.1 : ℝ) ≤ u
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [h, h.trans (le_of_lt hs)]
  · push Not at h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with s hs
    simp [not_le.mpr h, not_le.mpr hs]

private lemma tendsto_jumpPhi_left (u : ℝ) : Tendsto jumpPhi (𝓝[<] u) (𝓝 (jumpPhiLeft u)) := by
  refine tendsto_tsum_of_dominated_convergence summable_jumpWeight (fun r ↦ ?_)
    (Filter.Eventually.of_forall fun _ r ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> [exact jumpWeight_nonneg r; rfl])]
      split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg r])
  by_cases h : (r.1 : ℝ) < u
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with s hs
    simp [h, le_of_lt hs]
  · push Not at h
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [not_lt.mpr h, not_le.mpr (lt_of_lt_of_le hs h)]

private lemma jumpPhi_sub_jumpPhiLeft (u : ℝ) :
    jumpPhi u - jumpPhiLeft u = ∑' r : Qpos, if (r.1 : ℝ) = u then jumpWeight r else 0 := by
  rw [jumpPhi, jumpPhiLeft, ← (summable_jump_ite _).tsum_sub (summable_jump_ite _)]
  refine tsum_congr fun r ↦ ?_
  rcases lt_trichotomy (r.1 : ℝ) u with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [h.ne', not_le.mpr h, not_lt.mpr h.le]

private lemma jumpDiff_eq_weight {u : ℝ} (r₀ : Qpos) (hr₀ : (r₀.1 : ℝ) = u) :
    jumpPhi u - jumpPhiLeft u = jumpWeight r₀ := by
  rw [jumpPhi_sub_jumpPhiLeft, tsum_eq_single r₀]
  · simp [hr₀]
  · intro r hr
    have hne : (r.1 : ℝ) ≠ u := fun h ↦ hr (Subtype.ext (Rat.cast_injective (h.trans hr₀.symm)))
    simp [hne]

private lemma jumpDiff_eq_zero_of_not_rat {u : ℝ} (hu : ∀ r : Qpos, (r.1 : ℝ) ≠ u) :
    jumpPhi u - jumpPhiLeft u = 0 := by
  have hzero : ∀ r : Qpos, (if (r.1 : ℝ) = u then jumpWeight r else 0) = 0 := fun r ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (hu r)
  rw [jumpPhi_sub_jumpPhiLeft, tsum_congr hzero, tsum_zero]

private lemma jumpDiff_ne {u v : ℝ} (huv : v < u) (r₀ : Qpos) (hr₀ : (r₀.1 : ℝ) = u) :
    (jumpPhi u - jumpPhiLeft u) - (jumpPhi v - jumpPhiLeft v) ≠ 0 := by
  rw [jumpDiff_eq_weight r₀ hr₀]
  by_cases hv : ∃ r₁ : Qpos, (r₁.1 : ℝ) = v
  · obtain ⟨r₁, hr₁⟩ := hv
    rw [jumpDiff_eq_weight r₁ hr₁]
    have henc : Encodable.encode r₀.1 ≠ Encodable.encode r₁.1 := fun h ↦
      huv.ne (by rw [← hr₀, ← hr₁, Encodable.encode_injective h])
    intro heq
    have hpow : (1 / 3 : ℝ) ^ Encodable.encode r₀.1 = (1 / 3 : ℝ) ^ Encodable.encode r₁.1 :=
      sub_eq_zero.mp heq
    rcases lt_or_gt_of_ne henc with hlt | hlt
    · exact (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hlt).ne' hpow
    · exact (pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) hlt).ne hpow
  · push Not at hv; rw [jumpDiff_eq_zero_of_not_rat hv, sub_zero]
    exact (pow_pos (by positivity : (0 : ℝ) < 1 / 3) (Encodable.encode r₀.1)).ne'

private lemma jumpPrim_intervalIntegrable (a b : ℝ) : IntervalIntegrable jumpPhi volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := ∑' r : Qpos, jumpWeight r))
    monotone_jumpPhi.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (jumpPhi_nonneg s)]
      exact jumpPhi_le_sum s)

private lemma jumpPrim_hasDerivWithinAt (u : ℝ) :
    HasDerivWithinAt (fun z ↦ ∫ τ in (0 : ℝ)..z, jumpPhi τ) (jumpPhi u) (Ici u) u ∧
    HasDerivWithinAt (fun z ↦ ∫ τ in (0 : ℝ)..z, jumpPhi τ) (jumpPhiLeft u) (Iic u) u := by
  have hmR : StronglyMeasurableAtFilter jumpPhi (𝓝[>] u) volume :=
    monotone_jumpPhi.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  have hright := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
    (jumpPrim_intervalIntegrable 0 u) (s := Ici u) (t := Ioi u) hmR
    ((tendsto_jumpPhi_right u).mono_left inf_le_left)
  have hmL : StronglyMeasurableAtFilter jumpPhi (𝓝[≤] u) volume :=
    monotone_jumpPhi.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
  have hle_lt : 𝓝[≤] u ⊓ ae volume ≤ 𝓝[<] u := by
    refine le_inf (inf_le_left.trans nhdsWithin_le_nhds) (le_principal_iff.mpr ?_)
    have hmem : {y : ℝ | y ≠ u} ∈ ae volume := by
      rw [mem_ae_iff]; simp
    filter_upwards [mem_inf_of_right hmem,
      mem_inf_of_left self_mem_nhdsWithin] with y hy_ne hy_le
    exact lt_of_le_of_ne hy_le hy_ne
  have hleft := intervalIntegral.integral_hasDerivWithinAt_of_tendsto_ae_right
    (jumpPrim_intervalIntegrable 0 u) (s := Iic u) (t := Iic u) hmL
    ((tendsto_jumpPhi_left u).mono_left hle_lt)
  exact ⟨hright, hleft⟩

private lemma eq_of_wZero_differentiableAt {n : ℕ} (h1_ne : (1 : OpMat n) ≠ 0)
    {w : ℝ → OpMat n} {g : ℝ → ℝ} {z R L : ℝ}
    (hw : ∀ s, w s = (-(1 / 2 : ℝ) * g s) • (1 : OpMat n)) (hd : DifferentiableAt ℝ w z)
    (hdR : HasDerivWithinAt g R (Ici z) z) (hdL : HasDerivWithinAt g L (Iic z) z) : R = L := by
  have hR : HasDerivWithinAt w ((-(1 / 2 : ℝ) * R) • (1 : OpMat n)) (Ici z) z := by
    have hfun : w = fun s ↦ (-(1 / 2 : ℝ) * g s) • (1 : OpMat n) := funext hw
    rw [hfun]; exact (hdR.const_mul (-(1 / 2 : ℝ))).smul_const (1 : OpMat n)
  have hL : HasDerivWithinAt w ((-(1 / 2 : ℝ) * L) • (1 : OpMat n)) (Iic z) z := by
    have hfun : w = fun s ↦ (-(1 / 2 : ℝ) * g s) • (1 : OpMat n) := funext hw
    rw [hfun]; exact (hdL.const_mul (-(1 / 2 : ℝ))).smul_const (1 : OpMat n)
  have hdR_w : HasDerivWithinAt w (deriv w z) (Ici z) z := hd.hasDerivAt.hasDerivWithinAt
  have hdL_w : HasDerivWithinAt w (deriv w z) (Iic z) z := hd.hasDerivAt.hasDerivWithinAt
  have heq : (-(1 / 2 : ℝ) * R) • (1 : OpMat n) = (-(1 / 2 : ℝ) * L) • (1 : OpMat n) :=
    ((uniqueDiffWithinAt_Ici z).eq_deriv (Ici z) hR hdR_w).trans
      ((uniqueDiffWithinAt_Iic z).eq_deriv (Iic z) hdL_w hL)
  have hcoeff := smul_left_injective ℝ h1_ne heq
  linarith

/-- Existence of a locally summable Hermitian matrix potential $q$ for which the full Goursat
kernel $w(x, t)$ fails to be classically differentiable on any neighborhood of $(x_0, t_0)$
with $0 < x_0 < t_0$, showing the telegraph equation for $w$ can hold nowhere in classical
partial derivatives. -/
theorem remark_nowhere_classical_wave_eq {n : ℕ} (hn : 1 ≤ n) :
    ∃ q : ℝ → Mat n, IsLocallySummablePotential q ∧ IsHermitianPotential q ∧
      ∀ x₀ t₀ : ℝ, 0 < x₀ → x₀ < t₀ →
        (¬ ∀ᶠ s in 𝓝 t₀, DifferentiableAt ℝ (wOp q x₀) s) ∧
        (¬ ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ (fun z ↦ wOp q z t₀) y) := by
  let q : ℝ → Mat n := fun s ↦ (jumpPhi s : ℂ) • (1 : Mat n)
  have hq_clm : ∀ s : ℝ, qCLM q s = jumpPhi s • (1 : OpMat n) := fun s ↦ by
    ext v i
    have h0 : qCLM q s v = (jumpPhi s : ℂ) • ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (1 : Mat n)) v) := by
      change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
        ((jumpPhi s : ℂ) • (1 : Mat n)) v = _
      rw [map_smul, smul_apply]
    have h1 : ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (1 : Mat n)) v).ofLp i =
        v.ofLp i := by
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.one_mulVec]
    rw [h0, PiLp.smul_apply, Complex.coe_smul, h1, smul_apply, one_apply_eq_self, PiLp.smul_apply]
  have hq_summ : IsLocallySummablePotential q := fun T _ ↦ by
    rw [funext hq_clm]
    refine ((integrableOn_const (C := (∑' r : Qpos, jumpWeight r) • (1 : OpMat n))
      (hs := measure_Icc_lt_top.ne)).norm).mono'
      ((monotone_jumpPhi.measurable.stronglyMeasurable.smul_const
        (1 : OpMat n)).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (jumpPhi_nonneg s),
      Real.norm_of_nonneg (tsum_nonneg jumpWeight_nonneg)]
    exact mul_le_mul_of_nonneg_right (jumpPhi_le_sum s) (norm_nonneg _)
  have hq_herm : IsHermitianPotential q := Filter.Eventually.of_forall fun s ↦
    (Matrix.isHermitian_one (n := Fin n) (α := ℂ)).smul (Complex.conj_ofReal (jumpPhi s))
  let P (u : ℝ) : ℝ := ∫ τ in (0 : ℝ)..u, jumpPhi τ
  have hw0_eq : ∀ x s : ℝ,
      wZeroOp q x s = (-(1 / 2 : ℝ) * (P ((s + x) / 2) - P ((s - x) / 2))) • (1 : OpMat n) :=
    fun x s ↦ by
      rw [wZeroOp_def, vZeroOp_def]
      have hint_eq : ∫ τ in ((s - x) / 2)..((s + x) / 2), qCLM q τ =
          (∫ τ in ((s - x) / 2)..((s + x) / 2), jumpPhi τ) • (1 : OpMat n) := by
        simp_rw [hq_clm]; exact intervalIntegral.integral_smul_const jumpPhi (1 : OpMat n)
      rw [hint_eq, ← intervalIntegral.integral_interval_sub_left
        (jumpPrim_intervalIntegrable 0 ((s + x) / 2))
        (jumpPrim_intervalIntegrable 0 ((s - x) / 2))]
      change (-(1 / 2 : ℂ)) • ((P ((s + x) / 2) - P ((s - x) / 2)) • (1 : OpMat n)) = _
      rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, Complex.coe_smul, smul_smul]
  have h1_ne : (1 : OpMat n) ≠ 0 := fun h ↦ by
    have hv := congrFun
      (congrArg (fun T : OpMat n ↦ (T (EuclideanSpace.single ⟨0, hn⟩ 1)).ofLp) h) ⟨0, hn⟩
    simp at hv
  refine ⟨q, hq_summ, hq_herm, fun x₀ t₀ hx₀ hxt₀ ↦ ⟨?_, ?_⟩⟩
  · intro hdiff
    obtain ⟨δ, hδ, hδ_diff⟩ := Metric.eventually_nhds_iff.mp hdiff
    let δ₀ : ℝ := min δ ((t₀ - x₀) / 2)
    have hδ₀ : 0 < δ₀ := lt_min hδ (by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (show (t₀ + x₀) / 2 - δ₀ / 2 < (t₀ + x₀) / 2 + δ₀ / 2 by linarith)
    have hδ_tx : δ₀ ≤ (t₀ - x₀) / 2 := min_le_right _ _
    have hδ_le : δ₀ ≤ δ := min_le_left _ _
    have hr_real : (0 : ℝ) < (r : ℝ) := by linarith
    let r₀ : Qpos := ⟨r, Rat.cast_pos.mp hr_real⟩
    let s₁ : ℝ := 2 * (r : ℝ) - x₀
    have hs₁_dist : dist s₁ t₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hs₁_gt : x₀ < s₁ := by linarith
    have hd_w0 : DifferentiableAt ℝ (wZeroOp q x₀) s₁ := by
      refine ((hδ_diff hs₁_dist).sub
        (hasDerivAt_wtOp_t hq_summ hx₀.le hs₁_gt).differentiableAt).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs₁_gt] with s hs
      dsimp only [Pi.sub_apply]
      rw [wOp_eq_wZeroOp_add_wtOp hq_summ hx₀.le (le_of_lt hs)]; abel
    have hlin_pR : HasDerivWithinAt (fun s : ℝ ↦ (s + x₀) / 2) (1 / 2 : ℝ) (Ici s₁) s₁ :=
      (((hasDerivWithinAt_id s₁ _).add_const x₀).div_const 2).congr_deriv (by ring)
    have hlin_mR : HasDerivWithinAt (fun s : ℝ ↦ (s - x₀) / 2) (1 / 2 : ℝ) (Ici s₁) s₁ :=
      (((hasDerivWithinAt_id s₁ _).sub_const x₀).div_const 2).congr_deriv (by ring)
    have hlin_pL : HasDerivWithinAt (fun s : ℝ ↦ (s + x₀) / 2) (1 / 2 : ℝ) (Iic s₁) s₁ :=
      (((hasDerivWithinAt_id s₁ _).add_const x₀).div_const 2).congr_deriv (by ring)
    have hlin_mL : HasDerivWithinAt (fun s : ℝ ↦ (s - x₀) / 2) (1 / 2 : ℝ) (Iic s₁) s₁ :=
      (((hasDerivWithinAt_id s₁ _).sub_const x₀).div_const 2).congr_deriv (by ring)
    have hpR := HasDerivWithinAt.comp s₁ (jumpPrim_hasDerivWithinAt ((s₁ + x₀) / 2)).1 hlin_pR
      (fun s (hs : s₁ ≤ s) ↦ show (s₁ + x₀) / 2 ≤ (s + x₀) / 2 by linarith)
    have hmR := HasDerivWithinAt.comp s₁ (jumpPrim_hasDerivWithinAt ((s₁ - x₀) / 2)).1 hlin_mR
      (fun s (hs : s₁ ≤ s) ↦ show (s₁ - x₀) / 2 ≤ (s - x₀) / 2 by linarith)
    have hpL := HasDerivWithinAt.comp s₁ (jumpPrim_hasDerivWithinAt ((s₁ + x₀) / 2)).2 hlin_pL
      (fun s (hs : s ≤ s₁) ↦ show (s + x₀) / 2 ≤ (s₁ + x₀) / 2 by linarith)
    have hmL := HasDerivWithinAt.comp s₁ (jumpPrim_hasDerivWithinAt ((s₁ - x₀) / 2)).2 hlin_mL
      (fun s (hs : s ≤ s₁) ↦ show (s - x₀) / 2 ≤ (s₁ - x₀) / 2 by linarith)
    have hcoeff := eq_of_wZero_differentiableAt h1_ne (hw0_eq x₀) hd_w0 (hpR.sub hmR) (hpL.sub hmL)
    exact jumpDiff_ne (by linarith : (s₁ - x₀) / 2 < (s₁ + x₀) / 2) r₀
      (by dsimp only [r₀, s₁]; ring) (by linarith)
  · intro hdiff
    obtain ⟨δ, hδ, hδ_diff⟩ := Metric.eventually_nhds_iff.mp hdiff
    let δ₀ : ℝ := min δ (min x₀ (t₀ - x₀))
    have hδ₀ : 0 < δ₀ := lt_min hδ (lt_min hx₀ (by linarith))
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (show (t₀ + x₀) / 2 - δ₀ / 2 < (t₀ + x₀) / 2 + δ₀ / 2 by linarith)
    have hδ_le : δ₀ ≤ δ := min_le_left _ _
    have hδ_x : δ₀ ≤ x₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_tx : δ₀ ≤ t₀ - x₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hr_real : (0 : ℝ) < (r : ℝ) := by linarith
    let r₀ : Qpos := ⟨r, Rat.cast_pos.mp hr_real⟩
    let y₁ : ℝ := 2 * (r : ℝ) - t₀
    have hy₁_dist : dist y₁ x₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hy₁_pos : 0 < y₁ := by linarith
    have hy₁_lt : y₁ < t₀ := by linarith
    have hd_w0 : DifferentiableAt ℝ (fun z ↦ wZeroOp q z t₀) y₁ := by
      refine ((hδ_diff hy₁_dist).sub
        (hasDerivAt_wtOp_x hq_summ hy₁_pos hy₁_lt).differentiableAt).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy₁_pos hy₁_lt] with y hy
      dsimp only [Pi.sub_apply]
      rw [wOp_eq_wZeroOp_add_wtOp hq_summ hy.1.le hy.2.le]; abel
    have hlin_pR : HasDerivWithinAt (fun y : ℝ ↦ (t₀ + y) / 2) (1 / 2 : ℝ) (Ici y₁) y₁ :=
      (((hasDerivWithinAt_id y₁ _).const_add t₀).div_const 2).congr_deriv (by ring)
    have hlin_mR : HasDerivWithinAt (fun y : ℝ ↦ (t₀ - y) / 2) (-(1 / 2 : ℝ)) (Ici y₁) y₁ :=
      (((hasDerivWithinAt_const y₁ (Ici y₁) t₀).sub
        (hasDerivWithinAt_id y₁ _)).div_const 2).congr_deriv (by ring)
    have hlin_pL : HasDerivWithinAt (fun y : ℝ ↦ (t₀ + y) / 2) (1 / 2 : ℝ) (Iic y₁) y₁ :=
      (((hasDerivWithinAt_id y₁ _).const_add t₀).div_const 2).congr_deriv (by ring)
    have hlin_mL : HasDerivWithinAt (fun y : ℝ ↦ (t₀ - y) / 2) (-(1 / 2 : ℝ)) (Iic y₁) y₁ :=
      (((hasDerivWithinAt_const y₁ (Iic y₁) t₀).sub
        (hasDerivWithinAt_id y₁ _)).div_const 2).congr_deriv (by ring)
    have hpR := HasDerivWithinAt.comp y₁ (jumpPrim_hasDerivWithinAt ((t₀ + y₁) / 2)).1 hlin_pR
      (fun y (hy : y₁ ≤ y) ↦ show (t₀ + y₁) / 2 ≤ (t₀ + y) / 2 by linarith)
    have hmR := HasDerivWithinAt.comp y₁ (jumpPrim_hasDerivWithinAt ((t₀ - y₁) / 2)).2 hlin_mR
      (fun y (hy : y₁ ≤ y) ↦ show (t₀ - y) / 2 ≤ (t₀ - y₁) / 2 by linarith)
    have hpL := HasDerivWithinAt.comp y₁ (jumpPrim_hasDerivWithinAt ((t₀ + y₁) / 2)).2 hlin_pL
      (fun y (hy : y ≤ y₁) ↦ show (t₀ + y) / 2 ≤ (t₀ + y₁) / 2 by linarith)
    have hmL := HasDerivWithinAt.comp y₁ (jumpPrim_hasDerivWithinAt ((t₀ - y₁) / 2)).1 hlin_mL
      (fun y (hy : y ≤ y₁) ↦ show (t₀ - y₁) / 2 ≤ (t₀ - y) / 2 by linarith)
    have hcoeff := eq_of_wZero_differentiableAt h1_ne (fun y ↦ hw0_eq y t₀)
      hd_w0 (hpR.sub hmR) (hpL.sub hmL)
    exact jumpDiff_ne (by linarith : (t₀ - y₁) / 2 < (t₀ + y₁) / 2) r₀
      (by dsimp only [r₀, y₁]; ring) (by linarith)

end Papers.arxiv_2503_09397
