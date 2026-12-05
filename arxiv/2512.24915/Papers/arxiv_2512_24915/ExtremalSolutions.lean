module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxiang Wang, "Existence, uniqueness, and
   approximability of solutions to the classical Melan equation in suspension bridges",
   arXiv:2512.24915, https://arxiv.org/abs/2512.24915. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24915.SchauderExistence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Extremal Solutions and Uniform Convergence of Monotone Iterations

This module establishes under standard Lean axioms the construction of the minimal and maximal
strong Navier solutions `melanMinSol` and `melanMaxSol` in the order sector `[α, β]`, proves
uniform convergence on `[0, L]` of the lower and upper monotone iterative sequences `{α_n}` and
`{β_n}` together with their second derivatives, and proves order extremality over all solutions
in `[α, β]` for the normalized classical Melan boundary value problem in `arXiv:2512.24915v1`.

## Main declarations

* `Papers.arxiv_2512_24915.melanMinSol`,
  `Papers.arxiv_2512_24915.melanMaxSol`: minimal and maximal solutions in `[α, β]` constructed
  from the monotone limits of `{α_n}` and `{β_n}` via `lessStiffAnalyticSol`.
* `Papers.arxiv_2512_24915.melanMinSol_properties`,
  `Papers.arxiv_2512_24915.melanMaxSol_properties`: strong solution property, order-sector
  membership, global `melanIterOp` fixed-point identity, and `C²` uniform convergence for
  `{α_n}` to `melanMinSol` and `{β_n}` to `melanMaxSol`.
* `Papers.arxiv_2512_24915.melanIterSeq_eqOn_of_isMelanNormalizedSol`,
  `Papers.arxiv_2512_24915.melanLowerUpperSeq_sandwich_of_sol`,
  `Papers.arxiv_2512_24915.melanMinMaxSol_extremal`: stationarity of solutions under iteration,
  finite-step bracketing `α_n ≤ y ≤ β_n`, and order/curvature extremality of `melanMinSol` and
  `melanMaxSol` among all normalized Melan solutions in `[α, β]`.
* `Papers.arxiv_2512_24915.monotone_iteration_extremal_solutions`,
  `Papers.arxiv_2512_24915.theorem_4_1_monotone_iteration`: full monotone iterative existence,
  monotonicity, uniform convergence, and extremal-solution theorems on `[α, β]`.

## Source correspondence

* Jinxiang Wang, *Existence, uniqueness, and approximability of solutions to the classical Melan
  equation in suspension bridges*, `arXiv:2512.24915v1`, Section 4, Theorem 4.1, equations
  `(4.8)` and `(4.16)`–`(4.19)` (lines 807–919).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_24915

/-! ### Section 1: Minimal and Maximal Solution Candidates -/

section ExtremalCandidates

/-- Minimal strong Navier solution in `[α, β]`, constructed by applying `lessStiffAnalyticSol`
to the limiting shifted nonlinear load built from `x ↦ ⨆ n, α_n(x)` and `x ↦ ⨅ n, α_n''(x)`. -/
def melanMinSol (a b c M N L : ℝ) (p α : ℝ → ℝ) (x : ℝ) : ℝ :=
  let uMin : ℝ → ℝ := fun z ↦ ⨆ n, melanLowerSeq a b c M N L p α n z
  let vMin : ℝ → ℝ :=
    fun z ↦ ⨅ n, iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) z
  lessStiffAnalyticSol M N L
    (fun z ↦ p z + (a + b * (∫ t in 0..L, uMin t) - M) * vMin z +
      (N - c) * (∫ t in 0..L, uMin t)) x

/-- Definitional unfolding of `melanMinSol`. -/
theorem melanMinSol_def (a b c M N L : ℝ) (p α : ℝ → ℝ) :
    melanMinSol a b c M N L p α =
      let uMin : ℝ → ℝ := fun z ↦ ⨆ n, melanLowerSeq a b c M N L p α n z
      let vMin : ℝ → ℝ :=
        fun z ↦ ⨅ n, iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) z
      lessStiffAnalyticSol M N L
        (fun z ↦ p z + (a + b * (∫ t in 0..L, uMin t) - M) * vMin z +
          (N - c) * (∫ t in 0..L, uMin t)) := by rfl

/-- Pointwise evaluation of `melanMinSol`. -/
@[simp, grind =]
theorem melanMinSol_apply (a b c M N L : ℝ) (p α : ℝ → ℝ) (x : ℝ) :
    melanMinSol a b c M N L p α x =
      let uMin : ℝ → ℝ := fun z ↦ ⨆ n, melanLowerSeq a b c M N L p α n z
      let vMin : ℝ → ℝ :=
        fun z ↦ ⨅ n, iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) z
      lessStiffAnalyticSol M N L
        (fun z ↦ p z + (a + b * (∫ t in 0..L, uMin t) - M) * vMin z +
          (N - c) * (∫ t in 0..L, uMin t)) x := by rfl

/-- Maximal strong Navier solution in `[α, β]`, constructed by applying `lessStiffAnalyticSol`
to the limiting shifted nonlinear load built from `x ↦ ⨅ n, β_n(x)` and `x ↦ ⨆ n, β_n''(x)`. -/
def melanMaxSol (a b c M N L : ℝ) (p β : ℝ → ℝ) (x : ℝ) : ℝ :=
  let uMax : ℝ → ℝ := fun z ↦ ⨅ n, melanUpperSeq a b c M N L p β n z
  let vMax : ℝ → ℝ :=
    fun z ↦ ⨆ n, iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) z
  lessStiffAnalyticSol M N L
    (fun z ↦ p z + (a + b * (∫ t in 0..L, uMax t) - M) * vMax z +
      (N - c) * (∫ t in 0..L, uMax t)) x

/-- Definitional unfolding of `melanMaxSol`. -/
theorem melanMaxSol_def (a b c M N L : ℝ) (p β : ℝ → ℝ) :
    melanMaxSol a b c M N L p β =
      let uMax : ℝ → ℝ := fun z ↦ ⨅ n, melanUpperSeq a b c M N L p β n z
      let vMax : ℝ → ℝ :=
        fun z ↦ ⨆ n, iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) z
      lessStiffAnalyticSol M N L
        (fun z ↦ p z + (a + b * (∫ t in 0..L, uMax t) - M) * vMax z +
          (N - c) * (∫ t in 0..L, uMax t)) := by rfl

/-- Pointwise evaluation of `melanMaxSol`. -/
@[simp, grind =]
theorem melanMaxSol_apply (a b c M N L : ℝ) (p β : ℝ → ℝ) (x : ℝ) :
    melanMaxSol a b c M N L p β x =
      let uMax : ℝ → ℝ := fun z ↦ ⨅ n, melanUpperSeq a b c M N L p β n z
      let vMax : ℝ → ℝ :=
        fun z ↦ ⨆ n, iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) z
      lessStiffAnalyticSol M N L
        (fun z ↦ p z + (a + b * (∫ t in 0..L, uMax t) - M) * vMax z +
          (N - c) * (∫ t in 0..L, uMax t)) x := by rfl

end ExtremalCandidates

/-! ### Section 2: Dini Uniform Convergence and Iterative Limit Fixed-Point Machinery -/

section IterativeLimitMachinery

private def shiftedLoadPair (a b c M N L : ℝ) (p u v : ℝ → ℝ) (x : ℝ) : ℝ :=
  p x + (a + b * (∫ t in 0..L, u t) - M) * v x + (N - c) * (∫ t in 0..L, u t)

private lemma continuousOn_of_tendsto_lip {L K : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hpt : ∀ x ∈ Icc 0 L, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hlip : ∀ n, ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |F (n + 1) x - F (n + 1) y| ≤ K * |x - y|) :
    ContinuousOn f (Icc 0 L) := by
  have hflip : ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |f x - f y| ≤ K * |x - y| := fun x hx y hy ↦
    le_of_tendsto_of_tendsto'
      ((((tendsto_add_atTop_iff_nat 1).mpr (hpt x hx)).sub
        ((tendsto_add_atTop_iff_nat 1).mpr (hpt y hy))).abs)
      tendsto_const_nhds fun n ↦ hlip n x hx y hy
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set K' : ℝ := max K 0 + 1
  have hK'_pos : 0 < K' := by linarith [le_max_right K 0]
  refine ⟨ε / K', div_pos hε hK'_pos, fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  calc |f y - f x| ≤ K' * |y - x| := (hflip y hy x hx).trans
        (mul_le_mul_of_nonneg_right ((le_max_left K 0).trans (by linarith)) (abs_nonneg _))
    _ < K' * (ε / K') := mul_lt_mul_of_pos_left hdist hK'_pos
    _ = ε := mul_div_cancel₀ ε hK'_pos.ne'

private lemma tendstoUniformlyOn_of_monotone_tendsto {L : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc 0 L)) (hf : ContinuousOn f (Icc 0 L))
    (hmono : ∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L, F m x ≤ F n x)
    (hpt : ∀ x ∈ Icc 0 L, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop (Icc 0 L) := by
  let Fcm : ℕ → C(Icc (0 : ℝ) L, ℝ) := fun n ↦ ⟨(Icc 0 L).domRestrict (F n), (hF n).domRestrict⟩
  let fcm : C(Icc (0 : ℝ) L, ℝ) := ⟨(Icc 0 L).domRestrict f, hf.domRestrict⟩
  have hdini : Tendsto Fcm atTop (𝓝 fcm) := ContinuousMap.tendsto_of_monotone_of_pointwise
    (fun m n hmn z ↦ hmono hmn z.1 z.2) (fun z ↦ hpt z.1 z.2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hdini) ε hε] with n hn x hx
  exact dist_comm (f x) (F n x) ▸
    (ContinuousMap.dist_apply_le_dist (f := Fcm n) (g := fcm) ⟨x, hx⟩).trans_lt hn

private lemma tendstoUniformlyOn_of_antitone_tendsto {L : ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, ContinuousOn (F n) (Icc 0 L)) (hf : ContinuousOn f (Icc 0 L))
    (hanti : ∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L, F n x ≤ F m x)
    (hpt : ∀ x ∈ Icc 0 L, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    TendstoUniformlyOn F f atTop (Icc 0 L) := by
  let Fcm : ℕ → C(Icc (0 : ℝ) L, ℝ) := fun n ↦ ⟨(Icc 0 L).domRestrict (F n), (hF n).domRestrict⟩
  let fcm : C(Icc (0 : ℝ) L, ℝ) := ⟨(Icc 0 L).domRestrict f, hf.domRestrict⟩
  have hdini : Tendsto Fcm atTop (𝓝 fcm) := ContinuousMap.tendsto_of_antitone_of_pointwise
    (fun m n hmn z ↦ hanti hmn z.1 z.2) (fun z ↦ hpt z.1 z.2)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hdini) ε hε] with n hn x hx
  exact dist_comm (f x) (F n x) ▸
    (ContinuousMap.dist_apply_le_dist (f := Fcm n) (g := fcm) ⟨x, hx⟩).trans_lt hn

private lemma exists_integral_abs_melanShiftedF_bound {a b c M N L : ℝ} (hL : 0 < L)
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα_c2 : ContDiffOn ℝ 2 α (Icc 0 L)) (hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L)) :
    ∃ Kf : ℝ, ∀ u, InOrderSector L α β u →
      (∫ t in 0..L, |u t|) ≤ Kf ∧ ∫ s in 0..L, |melanShiftedF a b c M N L p u s| ≤ Kf := by
  have hα_d2 := hα_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  have hβ_d2 := hβ_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  set B₁ : ℝ := max (supNormIcc L α) (supNormIcc L β)
  set B₂ : ℝ := max (supNormIcc L (iteratedDerivWithin 2 α (Icc 0 L)))
    (supNormIcc L (iteratedDerivWithin 2 β (Icc 0 L)))
  have hB₁_nn : 0 ≤ B₁ := le_max_of_le_left (supNormIcc_nonneg hL.le hα_c2.continuousOn)
  have hB₂_nn : 0 ≤ B₂ := le_max_of_le_left (supNormIcc_nonneg hL.le hα_d2)
  set C₀ : ℝ := (|a - M| + |b| * (L * B₁)) * B₂ + |N - c| * (L * B₁)
  refine ⟨L * B₁ + (∫ s in 0..L, |p s|) + L * C₀, fun u hu ↦ ?_⟩
  obtain ⟨hu_c2, hu_ord⟩ := inOrderSector_iff.mp hu
  have hu_bd : ∀ t ∈ Icc 0 L, |u t| ≤ B₁ := fun t ht ↦ by
    have hαt : |α t| ≤ B₁ := (abs_le_supNormIcc hα_c2.continuousOn ht).trans (le_max_left _ _)
    have hβt : |β t| ≤ B₁ := (abs_le_supNormIcc hβ_c2.continuousOn ht).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (α t), (hu_ord t ht).1],
      by linarith [le_abs_self (β t), (hu_ord t ht).2.1]⟩
  have hd2_bd : ∀ t ∈ Icc 0 L, |iteratedDerivWithin 2 u (Icc 0 L) t| ≤ B₂ := fun t ht ↦ by
    have hαt : |iteratedDerivWithin 2 α (Icc 0 L) t| ≤ B₂ :=
      (abs_le_supNormIcc hα_d2 ht).trans (le_max_left _ _)
    have hβt : |iteratedDerivWithin 2 β (Icc 0 L) t| ≤ B₂ :=
      (abs_le_supNormIcc hβ_d2 ht).trans (le_max_right _ _)
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (iteratedDerivWithin 2 β (Icc 0 L) t), (hu_ord t ht).2.2.1],
       by linarith [le_abs_self (iteratedDerivWithin 2 α (Icc 0 L) t), (hu_ord t ht).2.2.2]⟩
  have hu_ii : IntervalIntegrable (fun t ↦ |u t|) volume 0 L :=
    (hu_c2.continuousOn.intervalIntegrable_of_Icc hL.le).abs
  have hIu_abs : ∫ t in 0..L, |u t| ≤ L * B₁ := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hL.le hu_ii intervalIntegrable_const hu_bd
  have hIu : |∫ t in 0..L, u t| ≤ L * B₁ :=
    (intervalIntegral.abs_integral_le_integral_abs hL.le).trans hIu_abs
  have hF_pt : ∀ s ∈ Icc 0 L, |melanShiftedF a b c M N L p u s| ≤ |p s| + C₀ := fun s hs ↦ by
    have hid : melanShiftedF a b c M N L p u s =
        p s + ((a - M) + b * ∫ t in 0..L, u t) * iteratedDerivWithin 2 u (Icc 0 L) s +
          (N - c) * ∫ t in 0..L, u t := by rw [melanShiftedF_apply, melanRhsF_apply]; ring
    rw [hid]
    have hc1 : |(a - M) + b * ∫ t in 0..L, u t| ≤ |a - M| + |b| * (L * B₁) := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hIu (abs_nonneg b))
    have h1 := (abs_add_le (p s)
      (((a - M) + b * ∫ t in 0..L, u t) * iteratedDerivWithin 2 u (Icc 0 L) s))
    have h2 := abs_add_le
      (p s + ((a - M) + b * ∫ t in 0..L, u t) * iteratedDerivWithin 2 u (Icc 0 L) s)
      ((N - c) * ∫ t in 0..L, u t)
    rw [abs_mul] at h1; rw [abs_mul] at h2
    have hm1 := mul_le_mul hc1 (hd2_bd s hs) (abs_nonneg _) (by positivity)
    have hm2 := mul_le_mul_of_nonneg_left hIu (abs_nonneg (N - c))
    dsimp only [C₀]; linarith
  have hf_ii : IntervalIntegrable (fun s ↦ |melanShiftedF a b c M N L p u s|) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
      (integrableOn_melanShiftedF hL hp hu_c2).abs
  have hp_ii : IntervalIntegrable (fun s ↦ |p s|) volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hp.abs
  have hF_le :
      ∫ s in 0..L, |melanShiftedF a b c M N L p u s| ≤ (∫ s in 0..L, |p s|) + L * C₀ := by
    have hm := intervalIntegral.integral_mono_on hL.le hf_ii
      (hp_ii.add intervalIntegrable_const) hF_pt
    rwa [intervalIntegral.integral_add hp_ii intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
  have hp_nn : 0 ≤ ∫ s in 0..L, |p s| :=
    intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _
  have hC₀_nn : 0 ≤ L * C₀ := by dsimp only [C₀]; positivity
  have hLB_nn : 0 ≤ L * B₁ := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma iterSeq_limit_fixedPt {a b c M N L : ℝ} (hL : 0 < L) (hM : 0 < M) (hN0 : 0 ≤ N)
    {p α β uLim vLim : ℝ → ℝ} {uSeq : ℕ → ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα_c2 : ContDiffOn ℝ 2 α (Icc 0 L)) (hβ_c2 : ContDiffOn ℝ 2 β (Icc 0 L))
    (hmem : ∀ n, InOrderSector L α β (uSeq n))
    (hstep : ∀ n, uSeq (n + 1) = melanIterOp a b c M N L p (uSeq n))
    (hu_pt : ∀ x ∈ Icc 0 L, Tendsto (fun n ↦ uSeq n x) atTop (𝓝 (uLim x)))
    (hv_pt : ∀ x ∈ Icc 0 L,
      Tendsto (fun n ↦ iteratedDerivWithin 2 (uSeq n) (Icc 0 L) x) atTop (𝓝 (vLim x)))
    (hu_dini : ContinuousOn uLim (Icc 0 L) → TendstoUniformlyOn uSeq uLim atTop (Icc 0 L))
    (hv_dini : ContinuousOn vLim (Icc 0 L) →
      TendstoUniformlyOn (fun n ↦ iteratedDerivWithin 2 (uSeq n) (Icc 0 L))
        vLim atTop (Icc 0 L)) :
    let w := lessStiffAnalyticSol M N L (shiftedLoadPair a b c M N L p uLim vLim)
    IsMelanNormalizedSol a b c L p w ∧
    InOrderSector L α β w ∧
    melanIterOp a b c M N L p w = w ∧
    TendstoUniformlyOn uSeq w atTop (Icc 0 L) ∧
    TendstoUniformlyOn (fun n ↦ iteratedDerivWithin 2 (uSeq n) (Icc 0 L))
      (iteratedDerivWithin 2 w (Icc 0 L)) atTop (Icc 0 L) := by
  intro w
  have hu_c2 : ∀ n, ContDiffOn ℝ 2 (uSeq n) (Icc 0 L) := fun n ↦ (inOrderSector_iff.mp (hmem n)).1
  have hu_cont : ∀ n, ContinuousOn (uSeq n) (Icc 0 L) := fun n ↦ (hu_c2 n).continuousOn
  have hv_cont : ∀ n, ContinuousOn (iteratedDerivWithin 2 (uSeq n) (Icc 0 L)) (Icc 0 L) :=
    fun n ↦ (hu_c2 n).continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  obtain ⟨Kf, hKf⟩ := exists_integral_abs_melanShiftedF_bound (a := a) (b := b) (c := c)
    (M := M) (N := N) hL hp hα_c2 hβ_c2
  have huLim_cont : ContinuousOn uLim (Icc 0 L) := by
    refine continuousOn_of_tendsto_lip
      (K := (((1 + Real.cosh (√M * L)) / M) * (1 + N * L * (L ^ 2 / (4 * M)))) * Kf)
      hu_pt fun n x hx y hy ↦ ?_
    rw [hstep n, melanIterOp_apply, melanIterOp_apply]
    exact (abs_lessStiffAnalyticSol_lip_step hM hN0 hL
      (integrableOn_melanShiftedF hL hp (hu_c2 n)) hx hy).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hKf _ (hmem n)).2 (by positivity)) (abs_nonneg _))
  have hvLim_cont : ContinuousOn vLim (Icc 0 L) := by
    refine continuousOn_of_tendsto_lip
      (K := (Real.cosh (√M * L) * (1 + N * L * (L ^ 2 / (4 * M)))) * Kf)
      hv_pt fun n x hx y hy ↦ ?_
    rw [hstep n, melanIterOp_def]
    exact (abs_deriv2_lessStiffAnalyticSol_lip_step hM hN0 hL
      (integrableOn_melanShiftedF hL hp (hu_c2 n)) hx hy).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hKf _ (hmem n)).2 (by positivity)) (abs_nonneg _))
  have hu_unif := hu_dini huLim_cont
  have hv_unif := hv_dini hvLim_cont
  set Flim : ℝ → ℝ := shiftedLoadPair a b c M N L p uLim vLim
  have hFlim_int : IntegrableOn Flim (Icc 0 L) := by
    have hlin : ContinuousOn
        (fun x ↦ (a + b * (∫ t in 0..L, uLim t) - M) * vLim x +
          (N - c) * (∫ t in 0..L, uLim t)) (Icc 0 L) :=
      (continuousOn_const.mul hvLim_cont).add continuousOn_const
    refine (hp.add hlin.integrableOn_Icc).congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    simp only [Pi.add_apply, Flim, shiftedLoadPair]; ring
  have hw_c2 : ContDiffOn ℝ 2 w (Icc 0 L) :=
    (inDomainDK_iff.mp (lessStiffAnalyticSol_inDomainDK hM hL hFlim_int)).1.contDiffOn_two
  have hw_d2_cont := hw_c2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hL)
  set du : ℕ → ℝ := fun n ↦ supNormIcc L (fun x ↦ uSeq n x - uLim x)
  set dv : ℕ → ℝ := fun n ↦
    supNormIcc L (fun x ↦ iteratedDerivWithin 2 (uSeq n) (Icc 0 L) x - vLim x)
  have hdu_tend : Tendsto du atTop (𝓝 0) :=
    (tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le hu_cont huLim_cont).mp hu_unif
  have hdv_tend : Tendsto dv atTop (𝓝 0) :=
    (tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le hv_cont hvLim_cont).mp hv_unif
  set Bv : ℝ := supNormIcc L vLim
  have hBv_nn : 0 ≤ Bv := supNormIcc_nonneg hL.le hvLim_cont
  have hKf_nn : 0 ≤ Kf :=
    (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _).trans (hKf _ (hmem 0)).1
  set C₁ : ℝ := |a - M| + |b| * Kf
  set C₂ : ℝ := |b| * Bv + |N - c|
  have hF_L1_le : ∀ n,
      ∫ s in 0..L, |melanShiftedF a b c M N L p (uSeq n) s - Flim s| ≤
        L * (C₁ * dv n + C₂ * (L * du n)) := fun n ↦ by
    have hIu_bd : |∫ t in 0..L, uSeq n t| ≤ Kf :=
      (intervalIntegral.abs_integral_le_integral_abs hL.le).trans (hKf _ (hmem n)).1
    have hIu_diff : |(∫ t in 0..L, uSeq n t) - ∫ t in 0..L, uLim t| ≤ L * du n := by
      have hi1 : IntervalIntegrable (uSeq n) volume 0 L :=
        (hu_cont n).intervalIntegrable_of_Icc hL.le
      have hi2 : IntervalIntegrable uLim volume 0 L := huLim_cont.intervalIntegrable_of_Icc hL.le
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine (intervalIntegral.abs_integral_le_integral_abs hL.le).trans ?_
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
        intervalIntegral.integral_mono_on hL.le (hi1.sub hi2).abs intervalIntegrable_const
          fun t ht ↦ abs_le_supNormIcc (u := fun x ↦ uSeq n x - uLim x)
            ((hu_cont n).sub huLim_cont) ht
    have hpt : ∀ s ∈ Icc 0 L,
        |melanShiftedF a b c M N L p (uSeq n) s - Flim s| ≤ C₁ * dv n + C₂ * (L * du n) := by
      intro s hs
      have hid : melanShiftedF a b c M N L p (uSeq n) s - Flim s =
          ((a - M) + b * ∫ t in 0..L, uSeq n t) *
              (iteratedDerivWithin 2 (uSeq n) (Icc 0 L) s - vLim s) +
            (b * vLim s + (N - c)) *
              ((∫ t in 0..L, uSeq n t) - ∫ t in 0..L, uLim t) := by
        simp only [melanShiftedF_apply, melanRhsF_apply, Flim, shiftedLoadPair]; ring
      rw [hid]
      have hc1 : |(a - M) + b * ∫ t in 0..L, uSeq n t| ≤ C₁ := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hIu_bd (abs_nonneg b))
      have hc2 : |b * vLim s + (N - c)| ≤ C₂ := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (abs_le_supNormIcc hvLim_cont hs) (abs_nonneg b)) le_rfl
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul hc1 (abs_le_supNormIcc ((hv_cont n).sub hvLim_cont) hs)
          (abs_nonneg _) (by dsimp only [C₁]; positivity))
        (mul_le_mul hc2 hIu_diff (abs_nonneg _) (by dsimp only [C₂]; positivity))
    have hf_sub_ii : IntervalIntegrable
        (fun s ↦ |melanShiftedF a b c M N L p (uSeq n) s - Flim s|) volume 0 L :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr
        ((integrableOn_melanShiftedF hL hp (hu_c2 n)).sub hFlim_int).abs
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_on hL.le hf_sub_ii intervalIntegrable_const hpt
  have hF_L1_tend : Tendsto
      (fun n ↦ ∫ s in 0..L, |melanShiftedF a b c M N L p (uSeq n) s - Flim s|) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦ L * (C₁ * dv n + C₂ * (L * du n))) atTop (𝓝 0) := by
      have h0 : L * (C₁ * (0 : ℝ) + C₂ * (L * 0)) = 0 := by ring
      exact h0 ▸ ((hdv_tend.const_mul C₁).add ((hdu_tend.const_mul L).const_mul C₂)).const_mul L
    exact squeeze_zero
      (fun n ↦ intervalIntegral.integral_nonneg hL.le fun _ _ ↦ abs_nonneg _) hF_L1_le hrhs
  have hu_succ_unif : TendstoUniformlyOn (fun n ↦ uSeq (n + 1)) w atTop (Icc 0 L) := by
    rw [tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le
      (fun n ↦ hu_cont (n + 1)) hw_c2.continuousOn]
    refine squeeze_zero
      (fun n ↦ supNormIcc_nonneg hL.le ((hu_cont (n + 1)).sub hw_c2.continuousOn))
      (fun n ↦ (supNormIcc_le_iff hL.le (u := fun x ↦ uSeq (n + 1) x - w x)
        ((hu_cont (n + 1)).sub hw_c2.continuousOn)).mpr fun x hx ↦ ?_)
      (by simpa only [mul_zero] using
        hF_L1_tend.const_mul (L / (4 * M) + N * (L ^ 2 / (4 * M)) ^ 2))
    simp only [hstep n, melanIterOp_apply]
    exact abs_lessStiffAnalyticSol_sub_le hM hN0 hL
      (integrableOn_melanShiftedF hL hp (hu_c2 n)) hFlim_int hx
  have hv_succ_unif : TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (uSeq (n + 1)) (Icc 0 L))
      (iteratedDerivWithin 2 w (Icc 0 L)) atTop (Icc 0 L) := by
    rw [tendstoUniformlyOn_iff_tendsto_supNormIcc_sub hL.le (fun n ↦ hv_cont (n + 1)) hw_d2_cont]
    refine squeeze_zero
      (fun n ↦ supNormIcc_nonneg hL.le ((hv_cont (n + 1)).sub hw_d2_cont))
      (fun n ↦ (supNormIcc_le_iff hL.le
        (u := fun x ↦ iteratedDerivWithin 2 (uSeq (n + 1)) (Icc 0 L) x -
          iteratedDerivWithin 2 w (Icc 0 L) x) ((hv_cont (n + 1)).sub hw_d2_cont)).mpr
        fun x hx ↦ ?_)
      (by simpa only [mul_zero] using
        hF_L1_tend.const_mul (greenM M L (L / 2) (L / 2) * (1 + N * L * (L ^ 2 / (4 * M)))))
    rw [hstep n, melanIterOp_def]
    exact abs_deriv2_lessStiffAnalyticSol_sub_le hM hN0 hL
      (integrableOn_melanShiftedF hL hp (hu_c2 n)) hFlim_int hx
  have heq_u : EqOn w uLim (Icc 0 L) := fun x hx ↦
    tendsto_nhds_unique (hu_succ_unif.tendsto_at hx)
      ((tendsto_add_atTop_iff_nat 1).mpr (hu_unif.tendsto_at hx))
  have heq_v : EqOn (iteratedDerivWithin 2 w (Icc 0 L)) vLim (Icc 0 L) := fun x hx ↦
    tendsto_nhds_unique (hv_succ_unif.tendsto_at hx)
      ((tendsto_add_atTop_iff_nat 1).mpr (hv_unif.tendsto_at hx))
  have hint_eq : ∫ t in 0..L, w t = ∫ t in 0..L, uLim t :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hL.le]; exact heq_u)
  have hw_fix_all : melanIterOp a b c M N L p w = w := by
    funext x; rw [melanIterOp_apply]
    refine lessStiffAnalyticSol_congr_ae hL ?_ x
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsIcc := Ioo_subset_Icc_self hs
    simp only [melanShiftedF_apply, melanRhsF_apply, shiftedLoadPair, hint_eq, heq_v hsIcc]
    ring
  have hu_unif_w := hu_unif.congr_right heq_u.symm
  have hv_unif_w := hv_unif.congr_right heq_v.symm
  refine ⟨(isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mpr
      ⟨hw_c2, fun x _ ↦ congrFun hw_fix_all x⟩,
    inOrderSector_iff.mpr ⟨hw_c2, fun x hx ↦ ?_⟩, hw_fix_all, hu_unif_w, hv_unif_w⟩
  have htu := hu_unif_w.tendsto_at hx
  have htv := hv_unif_w.tendsto_at hx
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds htu
      (fun n ↦ ((inOrderSector_iff.mp (hmem n)).2 x hx).1),
    le_of_tendsto_of_tendsto' htu tendsto_const_nhds
      (fun n ↦ ((inOrderSector_iff.mp (hmem n)).2 x hx).2.1),
    le_of_tendsto_of_tendsto' tendsto_const_nhds htv
      (fun n ↦ ((inOrderSector_iff.mp (hmem n)).2 x hx).2.2.1),
    le_of_tendsto_of_tendsto' htv tendsto_const_nhds
      (fun n ↦ ((inOrderSector_iff.mp (hmem n)).2 x hx).2.2.2)⟩

end IterativeLimitMachinery

/-! ### Section 3: Solution Properties, Extremality, and Monotone Iteration Theorems -/

section ExtremalSolutionsAndMainTheorem

/-- Regularity, sector membership, fixed-point identity, and `C²` uniform convergence of `{α_n}`
to `melanMinSol`. -/
theorem melanMinSol_properties {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    IsMelanNormalizedSol a b c L p (melanMinSol a b c M N L p α) ∧
    InOrderSector L α β (melanMinSol a b c M N L p α) ∧
    melanIterOp a b c M N L p (melanMinSol a b c M N L p α) = melanMinSol a b c M N L p α ∧
    TendstoUniformlyOn (melanLowerSeq a b c M N L p α)
      (melanMinSol a b c M N L p α) atTop (Icc 0 L) ∧
    TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L))
      (iteratedDerivWithin 2 (melanMinSol a b c M N L p α) (Icc 0 L)) atTop (Icc 0 L) := by
  obtain ⟨hα_mem, _, hα_mono, _, _⟩ :=
    melanLowerUpperSeq_monotone hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  let uMin : ℝ → ℝ := fun z ↦ ⨆ n, melanLowerSeq a b c M N L p α n z
  let vMin : ℝ → ℝ :=
    fun z ↦ ⨅ n, iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) z
  have hu_pt : ∀ x ∈ Icc 0 L, Tendsto (fun n ↦ melanLowerSeq a b c M N L p α n x)
      atTop (𝓝 (uMin x)) := fun x hx ↦
    tendsto_atTop_ciSup (fun m n hmn ↦ (hα_mono hmn x hx).1)
      ⟨β x, by rintro _ ⟨n, rfl⟩; exact ((inOrderSector_iff.mp (hα_mem n)).2 x hx).2.1⟩
  have hv_pt : ∀ x ∈ Icc 0 L, Tendsto
      (fun n ↦ iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x)
      atTop (𝓝 (vMin x)) := fun x hx ↦
    tendsto_atTop_ciInf (fun m n hmn ↦ (hα_mono hmn x hx).2)
      ⟨iteratedDerivWithin 2 β (Icc 0 L) x, by
        rintro _ ⟨n, rfl⟩; exact ((inOrderSector_iff.mp (hα_mem n)).2 x hx).2.2.1⟩
  exact iterSeq_limit_fixedPt hL hM hN0.le hp
    (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
    (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
    hα_mem (melanLowerSeq_succ a b c M N L p α) hu_pt hv_pt
    (fun hc ↦ tendstoUniformlyOn_of_monotone_tendsto
      (fun n ↦ (inOrderSector_iff.mp (hα_mem n)).1.continuousOn) hc
      (fun hmn x hx ↦ (hα_mono hmn x hx).1) hu_pt)
    (fun hc ↦ tendstoUniformlyOn_of_antitone_tendsto
      (fun n ↦ (inOrderSector_iff.mp (hα_mem n)).1.continuousOn_iteratedDerivWithin
        le_rfl (uniqueDiffOn_Icc hL)) hc (fun hmn x hx ↦ (hα_mono hmn x hx).2) hv_pt)

/-- Regularity, sector membership, fixed-point identity, and `C²` uniform convergence of `{β_n}`
to `melanMaxSol`. -/
theorem melanMaxSol_properties {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    IsMelanNormalizedSol a b c L p (melanMaxSol a b c M N L p β) ∧
    InOrderSector L α β (melanMaxSol a b c M N L p β) ∧
    melanIterOp a b c M N L p (melanMaxSol a b c M N L p β) = melanMaxSol a b c M N L p β ∧
    TendstoUniformlyOn (melanUpperSeq a b c M N L p β)
      (melanMaxSol a b c M N L p β) atTop (Icc 0 L) ∧
    TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L))
      (iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L)) atTop (Icc 0 L) := by
  obtain ⟨_, hβ_mem, _, hβ_anti, _⟩ :=
    melanLowerUpperSeq_monotone hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  let uMax : ℝ → ℝ := fun z ↦ ⨅ n, melanUpperSeq a b c M N L p β n z
  let vMax : ℝ → ℝ :=
    fun z ↦ ⨆ n, iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) z
  have hu_pt : ∀ x ∈ Icc 0 L, Tendsto (fun n ↦ melanUpperSeq a b c M N L p β n x)
      atTop (𝓝 (uMax x)) := fun x hx ↦
    tendsto_atTop_ciInf (fun m n hmn ↦ (hβ_anti hmn x hx).1)
      ⟨α x, by rintro _ ⟨n, rfl⟩; exact ((inOrderSector_iff.mp (hβ_mem n)).2 x hx).1⟩
  have hv_pt : ∀ x ∈ Icc 0 L, Tendsto
      (fun n ↦ iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x)
      atTop (𝓝 (vMax x)) := fun x hx ↦
    tendsto_atTop_ciSup (fun m n hmn ↦ (hβ_anti hmn x hx).2)
      ⟨iteratedDerivWithin 2 α (Icc 0 L) x, by
        rintro _ ⟨n, rfl⟩; exact ((inOrderSector_iff.mp (hβ_mem n)).2 x hx).2.2.2⟩
  exact iterSeq_limit_fixedPt hL hM hN0.le hp
    (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
    (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
    hβ_mem (melanUpperSeq_succ a b c M N L p β) hu_pt hv_pt
    (fun hc ↦ tendstoUniformlyOn_of_antitone_tendsto
      (fun n ↦ (inOrderSector_iff.mp (hβ_mem n)).1.continuousOn) hc
      (fun hmn x hx ↦ (hβ_anti hmn x hx).1) hu_pt)
    (fun hc ↦ tendstoUniformlyOn_of_monotone_tendsto
      (fun n ↦ (inOrderSector_iff.mp (hβ_mem n)).1.continuousOn_iteratedDerivWithin
        le_rfl (uniqueDiffOn_Icc hL)) hc (fun hmn x hx ↦ (hβ_anti hmn x hx).2) hv_pt)

/-- Every normalized Melan solution `y` is stationary on `[0, L]` under `melanIterSeq`, both in
function value and in second derivative. -/
theorem melanIterSeq_eqOn_of_isMelanNormalizedSol {a b c M N L : ℝ} (hM : 0 < M)
    (hN0 : 0 ≤ N) (hL : 0 < L) {p y : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hy : IsMelanNormalizedSol a b c L p y) (n : ℕ) :
    EqOn (melanIterSeq a b c M N L p y n) y (Icc 0 L) ∧
      EqOn (iteratedDerivWithin 2 (melanIterSeq a b c M N L p y n) (Icc 0 L))
        (iteratedDerivWithin 2 y (Icc 0 L)) (Icc 0 L) := by
  obtain ⟨_, hy_fix⟩ := (isMelanNormalizedSol_iff_fixedPt_melanIterOp hM hN0 hL hp).mp hy
  have heq : EqOn (melanIterSeq a b c M N L p y n) y (Icc 0 L) := by
    induction n with
    | zero => intro x _; rw [melanIterSeq_zero]
    | succ k ih => intro x hx; rw [melanIterSeq_succ, melanIterOp_congr hL ih x]; exact hy_fix hx
  exact ⟨heq, fun x hx ↦ iteratedDerivWithin_congr heq hx⟩

/-- Every normalized Melan solution `y` in `[α, β]` is bracketed on `[0, L]` at every iteration
step `n` between `α_n` and `β_n` in value and between `β_n''` and `α_n''` in curvature. -/
theorem melanLowerUpperSeq_sandwich_of_sol {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β y : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x)
    (hy_sol : IsMelanNormalizedSol a b c L p y) (hy_sec : InOrderSector L α β y)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 L) :
    melanLowerSeq a b c M N L p α n x ≤ y x ∧
      y x ≤ melanUpperSeq a b c M N L p β n x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 y (Icc 0 L) x ∧
      iteratedDerivWithin 2 y (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x := by
  have hα_c2 := (inDomainDK_iff.mp (isLowerSol_iff.mp hα).1).1.contDiffOn_two
  have hβ_c2 := (inDomainDK_iff.mp (isUpperSol_iff.mp hβ).1).1.contDiffOn_two
  have hy_bd := (inOrderSector_iff.mp hy_sec).2
  obtain ⟨hy_eq, hy_d2_eq⟩ :=
    melanIterSeq_eqOn_of_isMelanNormalizedSol (M := M) (N := N) hM hN0.le hL hp hy_sol n
  have hlo := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
    (inOrderSector_left hα_c2 hord) hy_sec
    (fun z hz ↦ ⟨(hy_bd z hz).1, (hy_bd z hz).2.2.2⟩) n x hx
  have hhi := melanIterSeq_step_mono_of_le hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
    hy_sec (inOrderSector_right hβ_c2 hord)
    (fun z hz ↦ ⟨(hy_bd z hz).2.1, (hy_bd z hz).2.2.1⟩) n x hx
  rw [hy_eq hx, hy_d2_eq hx, ← melanLowerSeq_def] at hlo
  rw [hy_eq hx, hy_d2_eq hx, ← melanUpperSeq_def] at hhi
  exact ⟨hlo.1, hhi.1, hhi.2, hlo.2⟩

/-- Extremality of `melanMinSol` and `melanMaxSol`: for every normalized Melan solution `y` in
`[α, β]` and every `x ∈ [0, L]`, `melanMinSol ≤ y ≤ melanMaxSol` and
`(melanMaxSol)'' ≤ y'' ≤ (melanMinSol)''`. -/
theorem melanMinMaxSol_extremal {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β y : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x)
    (hy_sol : IsMelanNormalizedSol a b c L p y) (hy_sec : InOrderSector L α β y)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    melanMinSol a b c M N L p α x ≤ y x ∧
      y x ≤ melanMaxSol a b c M N L p β x ∧
      iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L) x ≤
        iteratedDerivWithin 2 y (Icc 0 L) x ∧
      iteratedDerivWithin 2 y (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanMinSol a b c M N L p α) (Icc 0 L) x := by
  obtain ⟨_, _, _, hmin_u, hmin_v⟩ :=
    melanMinSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  obtain ⟨_, _, _, hmax_u, hmax_v⟩ :=
    melanMaxSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  have hsand := fun n ↦ melanLowerUpperSeq_sandwich_of_sol hb hL hM hN0 hN_sigma hp hα hβ
    hM_bd hN_bd hord hy_sol hy_sec n hx
  exact ⟨le_of_tendsto_of_tendsto' (hmin_u.tendsto_at hx) tendsto_const_nhds
      (fun n ↦ (hsand n).1),
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hmax_u.tendsto_at hx)
      (fun n ↦ (hsand n).2.1),
    le_of_tendsto_of_tendsto' (hmax_v.tendsto_at hx) tendsto_const_nhds
      (fun n ↦ (hsand n).2.2.1),
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hmin_v.tendsto_at hx)
      (fun n ↦ (hsand n).2.2.2)⟩

/-- Monotone iterative existence, nested contracting intervals, uniform `C²` convergence, and
extremal solutions in `[α, β]` for any ordered lower and upper solution pair `(α, β)`. -/
theorem monotone_iteration_extremal_solutions {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x) :
    IsMelanNormalizedSol a b c L p (melanMinSol a b c M N L p α) ∧
    InOrderSector L α β (melanMinSol a b c M N L p α) ∧
    IsMelanNormalizedSol a b c L p (melanMaxSol a b c M N L p β) ∧
    InOrderSector L α β (melanMaxSol a b c M N L p β) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α m x ≤ melanLowerSeq a b c M N L p α n x ∧
      iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α m) (Icc 0 L) x) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanUpperSeq a b c M N L p β n x ≤ melanUpperSeq a b c M N L p β m x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β m) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ∧
    (∀ n, ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α n x ≤ melanUpperSeq a b c M N L p β n x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ∧
    TendstoUniformlyOn (melanLowerSeq a b c M N L p α)
      (melanMinSol a b c M N L p α) atTop (Icc 0 L) ∧
    TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L))
      (iteratedDerivWithin 2 (melanMinSol a b c M N L p α) (Icc 0 L)) atTop (Icc 0 L) ∧
    TendstoUniformlyOn (melanUpperSeq a b c M N L p β)
      (melanMaxSol a b c M N L p β) atTop (Icc 0 L) ∧
    TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L))
      (iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L)) atTop (Icc 0 L) ∧
    (∀ y, IsMelanNormalizedSol a b c L p y → InOrderSector L α β y → ∀ x ∈ Icc 0 L,
      melanMinSol a b c M N L p α x ≤ y x ∧
      y x ≤ melanMaxSol a b c M N L p β x ∧
      iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L) x ≤
        iteratedDerivWithin 2 y (Icc 0 L) x ∧
      iteratedDerivWithin 2 y (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanMinSol a b c M N L p α) (Icc 0 L) x) := by
  obtain ⟨_, _, hα_mono, hβ_anti, hαβ⟩ :=
    melanLowerUpperSeq_monotone hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  obtain ⟨hmin_sol, hmin_sec, _, hmin_u, hmin_v⟩ :=
    melanMinSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  obtain ⟨hmax_sol, hmax_sec, _, hmax_u, hmax_v⟩ :=
    melanMaxSol_properties hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord
  exact ⟨hmin_sol, hmin_sec, hmax_sol, hmax_sec, hα_mono, hβ_anti, hαβ,
    hmin_u, hmin_v, hmax_u, hmax_v, fun y hy_sol hy_sec _x hx ↦
      melanMinMaxSol_extremal hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd hord hy_sol hy_sec hx⟩

/-- Monotone iterative existence, nested contracting intervals, uniform `C²` convergence, and
extremal solutions in `[α, β]` under the sign-ordered lower and upper solution hypothesis
`0 ≤ α ≤ β` and `β'' ≤ α'' ≤ 0` on `[0, L]`. -/
theorem theorem_4_1_monotone_iteration {a b c M N L : ℝ} (hb : 0 ≤ b) (hL : 0 < L)
    (hM : 0 < M) (hN0 : 0 < N) (hN_sigma : N ≤ 4 * M / L ^ 3 * melanSigma (√M * L))
    {p α β : ℝ → ℝ} (hp : IntegrableOn p (Icc 0 L))
    (hα : IsLowerSol a b c L p α) (hβ : IsUpperSol a b c L p β)
    (hM_bd : a + b * (∫ x in 0..L, β x) ≤ M)
    (hN_bd : c - b * sInf (iteratedDerivWithin 2 β (Icc 0 L) '' Icc 0 L) ≤ N)
    (hord : ∀ x ∈ Icc 0 L, 0 ≤ α x ∧ α x ≤ β x ∧
      iteratedDerivWithin 2 β (Icc 0 L) x ≤ iteratedDerivWithin 2 α (Icc 0 L) x ∧
      iteratedDerivWithin 2 α (Icc 0 L) x ≤ 0) :
    IsMelanNormalizedSol a b c L p (melanMinSol a b c M N L p α) ∧
    InOrderSector L α β (melanMinSol a b c M N L p α) ∧
    IsMelanNormalizedSol a b c L p (melanMaxSol a b c M N L p β) ∧
    InOrderSector L α β (melanMaxSol a b c M N L p β) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α m x ≤ melanLowerSeq a b c M N L p α n x ∧
      iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α m) (Icc 0 L) x) ∧
    (∀ {m n}, m ≤ n → ∀ x ∈ Icc 0 L,
      melanUpperSeq a b c M N L p β n x ≤ melanUpperSeq a b c M N L p β m x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β m) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x) ∧
    (∀ n, ∀ x ∈ Icc 0 L,
      melanLowerSeq a b c M N L p α n x ≤ melanUpperSeq a b c M N L p β n x ∧
      iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L) x) ∧
    TendstoUniformlyOn (melanLowerSeq a b c M N L p α)
      (melanMinSol a b c M N L p α) atTop (Icc 0 L) ∧
    TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (melanLowerSeq a b c M N L p α n) (Icc 0 L))
      (iteratedDerivWithin 2 (melanMinSol a b c M N L p α) (Icc 0 L)) atTop (Icc 0 L) ∧
    TendstoUniformlyOn (melanUpperSeq a b c M N L p β)
      (melanMaxSol a b c M N L p β) atTop (Icc 0 L) ∧
    TendstoUniformlyOn
      (fun n ↦ iteratedDerivWithin 2 (melanUpperSeq a b c M N L p β n) (Icc 0 L))
      (iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L)) atTop (Icc 0 L) ∧
    (∀ y, IsMelanNormalizedSol a b c L p y → InOrderSector L α β y → ∀ x ∈ Icc 0 L,
      melanMinSol a b c M N L p α x ≤ y x ∧
      y x ≤ melanMaxSol a b c M N L p β x ∧
      iteratedDerivWithin 2 (melanMaxSol a b c M N L p β) (Icc 0 L) x ≤
        iteratedDerivWithin 2 y (Icc 0 L) x ∧
      iteratedDerivWithin 2 y (Icc 0 L) x ≤
        iteratedDerivWithin 2 (melanMinSol a b c M N L p α) (Icc 0 L) x) :=
  monotone_iteration_extremal_solutions hb hL hM hN0 hN_sigma hp hα hβ hM_bd hN_bd
    fun x hx ↦ ⟨(hord x hx).2.1, (hord x hx).2.2.1⟩

end ExtremalSolutionsAndMainTheorem

end Papers.arxiv_2512_24915

end
