module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.MPFC

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.RCLike.Basic

/-!
# Closed-Loop Asymptotic Stabilization (Theorem 8) and Numerical Example

Formalizes the stitched closed-loop signals (`y^{cl}`, `u^{cl}`, `φ^{cl}`), quadratic coercivity
of positive definite matrices, Theorem 8 (asymptotic convergence `lim_{t → ∞} y^{cl}(t) = 0`),
and the nonlinear 2-dimensional benchmark system from the numerical case study under standard Lean
axioms:

- Stitched closed-loop signals `closedLoopIndex`, `closedLoopOutput`, `closedLoopInput`, and
  `closedLoopFunnel`, their agreement on `[t_i, t_{i+1})`, equivalence to `∑'` indicator
  expansions, and global continuity `ContinuousOn (closedLoopOutput h yPred) (Ici 0)`.
- `IsLocallyBoundedAlpha` and `isLocallyBoundedAlpha_standard` for `α_c(s) = 2c/(1 - s)`.
- Positive-definite quadratic coercivity `exists_pos_quad_lower_of_posDef`.
- Theorem 8 (`mpfc_asymptotic_convergence`): `Tendsto (closedLoopOutput h yPred) atTop (𝓝 0)`.
- Nonlinear 2D example (`exampleSystem`, `exampleInit`, `exampleQ`, `exampleR`): membership in
  class `𝒮`, weight definiteness, `UniqueZeroContinuation`, and joint instantiation of the
  feasibility, containment, cost-summability, parameter-boundedness, and convergence theorems.
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace NNReal Topology

public section

section ClosedLoopSignals

/-- Sampling-interval index `i = ⌊t / h⌋` locating `t ≥ 0` in `[t_i, t_{i+1})` when `h > 0`. -/
noncomputable def closedLoopIndex (h t : ℝ) : ℕ := Nat.floor (t / h)

theorem closedLoopIndex_def (h : ℝ) :
    closedLoopIndex h = fun t ↦ Nat.floor (t / h) := by
  rfl

@[simp]
theorem closedLoopIndex_apply (h t : ℝ) :
    closedLoopIndex h t = Nat.floor (t / h) := by
  rfl

/-- On `[t_i, t_{i+1})` with `h > 0`, `closedLoopIndex h t` equals `i`. -/
theorem closedLoopIndex_eq_of_mem_Ico {h : ℝ} (hh : 0 < h) {i : ℕ} {t : ℝ}
    (ht : t ∈ Ico (samplingTime h i) (samplingTime h (i + 1))) :
    closedLoopIndex h t = i := by
  rw [closedLoopIndex_apply,
    Nat.floor_eq_iff (div_nonneg ((samplingTime_nonneg hh.le i).trans ht.1) hh.le)]
  rw [samplingTime_apply, samplingTime_apply] at ht
  refine ⟨(le_div_iff₀ hh).mpr ht.1, (div_lt_iff₀ hh).mpr ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ht.2

/-- Every `t ≥ 0` lies in the sampling interval `[t_i, t_{i+1})` for `i = closedLoopIndex h t`. -/
theorem mem_Ico_samplingTime_closedLoopIndex {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Ico (samplingTime h (closedLoopIndex h t)) (samplingTime h (closedLoopIndex h t + 1)) := by
  rw [samplingTime_apply, samplingTime_apply, closedLoopIndex_apply]
  have hdiv : 0 ≤ t / h := div_nonneg ht hh.le
  refine ⟨(le_div_iff₀ hh).mp (Nat.floor_le hdiv), (div_lt_iff₀ hh).mp ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / h)

/-- Stitched closed-loop output signal `y^{cl}(t)` on sampling intervals `[t_i, t_{i+1})`. -/
noncomputable def closedLoopOutput {m : ℕ} (h : ℝ) (yPred : ℕ → ℝ → StateVec m)
    (t : ℝ) : StateVec m :=
  yPred (closedLoopIndex h t) (t - samplingTime h (closedLoopIndex h t))

theorem closedLoopOutput_def {m : ℕ} (h : ℝ) (yPred : ℕ → ℝ → StateVec m) :
    closedLoopOutput h yPred =
      fun t ↦ yPred (closedLoopIndex h t) (t - samplingTime h (closedLoopIndex h t)) := by
  rfl

@[simp]
theorem closedLoopOutput_apply {m : ℕ} (h : ℝ) (yPred : ℕ → ℝ → StateVec m) (t : ℝ) :
    closedLoopOutput h yPred t =
      yPred (closedLoopIndex h t) (t - samplingTime h (closedLoopIndex h t)) := by
  rfl

/-- Stitched closed-loop input signal `u^{cl}(t)` across all sampling intervals `[t_i, t_{i+1})`. -/
noncomputable def closedLoopInput {m : ℕ} (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (h : ℝ)
    (cStar TStar : ℕ → ℝ) (yPred : ℕ → ℝ → StateVec m) (t : ℝ) : StateVec m :=
  funnelFeedback N (α (cStar (closedLoopIndex h t))) (cStar (closedLoopIndex h t))
    (TStar (closedLoopIndex h t)) (t - samplingTime h (closedLoopIndex h t))
    (closedLoopOutput h yPred t)

theorem closedLoopInput_def {m : ℕ} (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (h : ℝ)
    (cStar TStar : ℕ → ℝ) (yPred : ℕ → ℝ → StateVec m) :
    closedLoopInput α N h cStar TStar yPred = fun t ↦
      funnelFeedback N (α (cStar (closedLoopIndex h t))) (cStar (closedLoopIndex h t))
        (TStar (closedLoopIndex h t)) (t - samplingTime h (closedLoopIndex h t))
        (closedLoopOutput h yPred t) := by
  rfl

@[simp]
theorem closedLoopInput_apply {m : ℕ} (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) (h : ℝ)
    (cStar TStar : ℕ → ℝ) (yPred : ℕ → ℝ → StateVec m) (t : ℝ) :
    closedLoopInput α N h cStar TStar yPred t =
      funnelFeedback N (α (cStar (closedLoopIndex h t))) (cStar (closedLoopIndex h t))
        (TStar (closedLoopIndex h t)) (t - samplingTime h (closedLoopIndex h t))
        (closedLoopOutput h yPred t) := by
  rfl

/-- Stitched closed-loop funnel boundary `φ^{cl}(t)` across sampling intervals `[t_i, t_{i+1})`. -/
noncomputable def closedLoopFunnel (h : ℝ) (cStar TStar : ℕ → ℝ) (t : ℝ) : ℝ :=
  funnelBoundary (cStar (closedLoopIndex h t)) (TStar (closedLoopIndex h t))
    (t - samplingTime h (closedLoopIndex h t))

theorem closedLoopFunnel_def (h : ℝ) (cStar TStar : ℕ → ℝ) :
    closedLoopFunnel h cStar TStar = fun t ↦
      funnelBoundary (cStar (closedLoopIndex h t)) (TStar (closedLoopIndex h t))
        (t - samplingTime h (closedLoopIndex h t)) := by
  rfl

@[simp]
theorem closedLoopFunnel_apply (h : ℝ) (cStar TStar : ℕ → ℝ) (t : ℝ) :
    closedLoopFunnel h cStar TStar t =
      funnelBoundary (cStar (closedLoopIndex h t)) (TStar (closedLoopIndex h t))
        (t - samplingTime h (closedLoopIndex h t)) := by
  rfl

/-- Agreement of `closedLoopOutput` with `yPred i (t - t_i)` on `[t_i, t_{i+1})`. -/
theorem closedLoopOutput_eq_of_mem_Ico {m : ℕ} {h : ℝ} (hh : 0 < h)
    (yPred : ℕ → ℝ → StateVec m) {i : ℕ} {t : ℝ}
    (ht : t ∈ Ico (samplingTime h i) (samplingTime h (i + 1))) :
    closedLoopOutput h yPred t = yPred i (t - samplingTime h i) := by
  rw [closedLoopOutput_apply, closedLoopIndex_eq_of_mem_Ico hh ht]

/-- Agreement of `closedLoopOutput` with `yPred i (t - t_i)` on the closed interval
`[t_i, t_{i+1}]` under the stitching condition `yPred (i + 1) 0 = yPred i h`. -/
theorem closedLoopOutput_eq_of_mem_Icc {m : ℕ} {h : ℝ} (hh : 0 < h)
    {yPred : ℕ → ℝ → StateVec m} (hmatch : ∀ j : ℕ, yPred (j + 1) 0 = yPred j h)
    {i : ℕ} {t : ℝ} (ht : t ∈ Icc (samplingTime h i) (samplingTime h (i + 1))) :
    closedLoopOutput h yPred t = yPred i (t - samplingTime h i) := by
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact closedLoopOutput_eq_of_mem_Ico hh yPred ⟨ht.1, hlt⟩
  · have hmem : samplingTime h (i + 1) ∈ Ico (samplingTime h (i + 1)) (samplingTime h (i + 2)) :=
      ⟨le_rfl, by rw [samplingTime_succ h (i + 1)]; linarith⟩
    rw [closedLoopOutput_eq_of_mem_Ico hh yPred hmem, sub_self, hmatch i, samplingTime_succ,
      add_sub_cancel_left]

/-- Agreement of `closedLoopInput` with the `i`-th feedback law on `[t_i, t_{i+1})`. -/
theorem closedLoopInput_eq_of_mem_Ico {m : ℕ} (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) {h : ℝ} (hh : 0 < h)
    (cStar TStar : ℕ → ℝ) (yPred : ℕ → ℝ → StateVec m) {i : ℕ} {t : ℝ}
    (ht : t ∈ Ico (samplingTime h i) (samplingTime h (i + 1))) :
    closedLoopInput α N h cStar TStar yPred t =
      funnelFeedback N (α (cStar i)) (cStar i) (TStar i) (t - samplingTime h i)
        (yPred i (t - samplingTime h i)) := by
  rw [closedLoopInput_apply, closedLoopIndex_eq_of_mem_Ico hh ht,
    closedLoopOutput_eq_of_mem_Ico hh yPred ht]

/-- Agreement of `closedLoopFunnel` with `φ(t - t_i; c_i^*, T_i^*)` on `[t_i, t_{i+1})`. -/
theorem closedLoopFunnel_eq_of_mem_Ico {h : ℝ} (hh : 0 < h) (cStar TStar : ℕ → ℝ) {i : ℕ}
    {t : ℝ} (ht : t ∈ Ico (samplingTime h i) (samplingTime h (i + 1))) :
    closedLoopFunnel h cStar TStar t =
      funnelBoundary (cStar i) (TStar i) (t - samplingTime h i) := by
  rw [closedLoopFunnel_apply, closedLoopIndex_eq_of_mem_Ico hh ht]

private lemma tsum_indicator_Ico_samplingTime {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {h : ℝ} (hh : 0 < h) (g : ℕ → ℝ → α) {t : ℝ} (ht : 0 ≤ t) :
    (∑' i : ℕ, Set.indicator (Ico (samplingTime h i) (samplingTime h (i + 1))) (g i) t) =
      g (closedLoopIndex h t) t := by
  have hj := mem_Ico_samplingTime_closedLoopIndex hh ht
  rw [tsum_eq_single (closedLoopIndex h t)]
  · exact Set.indicator_of_mem hj (g (closedLoopIndex h t))
  · intro i hi
    exact Set.indicator_of_notMem (fun him ↦ hi (closedLoopIndex_eq_of_mem_Ico hh him).symm) _

/-- Equivalence of `closedLoopOutput` to the infinite indicator sum over `[t_i, t_{i+1})`
for `t ≥ 0`. -/
theorem closedLoopOutput_tsum_eq {m : ℕ} {h : ℝ} (hh : 0 < h)
    (yPred : ℕ → ℝ → StateVec m) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopOutput h yPred t =
      ∑' i : ℕ, Set.indicator (Ico (samplingTime h i) (samplingTime h (i + 1)))
        (fun s ↦ yPred i (s - samplingTime h i)) t := by
  rw [tsum_indicator_Ico_samplingTime hh _ ht,
    closedLoopOutput_eq_of_mem_Ico hh yPred (mem_Ico_samplingTime_closedLoopIndex hh ht)]

/-- Equivalence of `closedLoopInput` to the infinite indicator sum over `[t_i, t_{i+1})`
for `t ≥ 0`. -/
theorem closedLoopInput_tsum_eq {m : ℕ} (α : ℝ → ℝ → ℝ) (N : ℝ → ℝ) {h : ℝ} (hh : 0 < h)
    (cStar TStar : ℕ → ℝ) (yPred : ℕ → ℝ → StateVec m) {t : ℝ} (ht : 0 ≤ t) :
    closedLoopInput α N h cStar TStar yPred t =
      ∑' i : ℕ, Set.indicator (Ico (samplingTime h i) (samplingTime h (i + 1)))
        (fun s ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
          (s - samplingTime h i) (yPred i (s - samplingTime h i))) t := by
  rw [tsum_indicator_Ico_samplingTime hh _ ht,
    closedLoopInput_eq_of_mem_Ico α N hh cStar TStar yPred
      (mem_Ico_samplingTime_closedLoopIndex hh ht)]

/-- Equivalence of `closedLoopFunnel` to the infinite indicator sum over `[t_i, t_{i+1})`
for `t ≥ 0`. -/
theorem closedLoopFunnel_tsum_eq {h : ℝ} (hh : 0 < h) (cStar TStar : ℕ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    closedLoopFunnel h cStar TStar t =
      ∑' i : ℕ, Set.indicator (Ico (samplingTime h i) (samplingTime h (i + 1)))
        (fun s ↦ funnelBoundary (cStar i) (TStar i) (s - samplingTime h i)) t := by
  rw [tsum_indicator_Ico_samplingTime hh _ ht,
    closedLoopFunnel_eq_of_mem_Ico hh cStar TStar (mem_Ico_samplingTime_closedLoopIndex hh ht)]

/-- Continuity of the stitched closed-loop output `y^{cl}` on `[0, ∞)` for any `IsMPFCClosedLoop`
sequence with `0 < h ≤ H`. -/
theorem continuousOn_closedLoopOutput {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} {ψ : OuterFunnel}
    {Q R : Matrix (Fin m) (Fin m) ℝ} {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ}
    {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred) :
    ContinuousOn (closedLoopOutput h yPred) (Ici 0) := by
  rw [isMPFCClosedLoop_iff] at hcl
  have hmatch := hcl.2.1
  have hseg : ∀ i : ℕ,
      ContinuousOn (closedLoopOutput h yPred)
        (Icc (samplingTime h i) (samplingTime h (i + 1))) := by
    intro i
    have hy_cont : ContinuousOn (yPred i) (Icc 0 H) :=
      (isCaratheodorySolOn_iff.mp (isPredictedFunnelSol_iff.mp (hcl.2.2.2.1 i)).1).1
    have hcomp : ContinuousOn (fun t ↦ yPred i (t - samplingTime h i))
        (Icc (samplingTime h i) (samplingTime h (i + 1))) := by
      refine hy_cont.comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_
      rw [samplingTime_succ] at ht
      exact ⟨sub_nonneg.mpr ht.1, (sub_le_iff_le_add'.mpr ht.2).trans hH⟩
    exact hcomp.congr fun t ht ↦ closedLoopOutput_eq_of_mem_Icc hh hmatch ht
  have hprefix : ∀ K : ℕ,
      ContinuousOn (closedLoopOutput h yPred) (Icc 0 (samplingTime h (K + 1))) := by
    intro K
    induction K with
    | zero => simpa only [zero_add, samplingTime_zero] using hseg 0
    | succ k ih =>
      have h0 : (0 : ℝ) ≤ samplingTime h (k + 1) := samplingTime_nonneg hh.le (k + 1)
      have h1 : samplingTime h (k + 1) ≤ samplingTime h (k + 2) := by
        rw [samplingTime_succ h (k + 1)]; linarith
      rw [← Set.Icc_union_Icc_eq_Icc h0 h1]
      exact ih.union_of_isClosed (hseg (k + 1)) isClosed_Icc isClosed_Icc
  intro t ht
  let k := closedLoopIndex h t
  have hlt : t < samplingTime h (k + 1) := (mem_Ico_samplingTime_closedLoopIndex hh ht).2
  have hmem : Icc 0 (samplingTime h (k + 1)) ∈ 𝓝[Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Iio (samplingTime h (k + 1)), isOpen_Iio, hlt,
      fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact ((hprefix k) t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hmem

end ClosedLoopSignals

section AlphaAndCoercivity

/-- Local upper boundedness of a parameterized gain family `α : ℝ → ℝ → ℝ` with respect to `c`:
for every compact `[a, b] ⊂ (0, ∞)` and `s ∈ [0, 1)`, `{α(c, s) | c ∈ [a, b]}` is bounded above. -/
def IsLocallyBoundedAlpha (α : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∀ s ∈ Ico (0 : ℝ) 1, BddAbove ((fun c ↦ α c s) '' Icc a b)

theorem isLocallyBoundedAlpha_def (α : ℝ → ℝ → ℝ) :
    IsLocallyBoundedAlpha α =
      ∀ a b : ℝ, 0 < a → a ≤ b → ∀ s ∈ Ico (0 : ℝ) 1,
        BddAbove ((fun c ↦ α c s) '' Icc a b) := by
  rfl

@[simp]
theorem isLocallyBoundedAlpha_iff {α : ℝ → ℝ → ℝ} :
    IsLocallyBoundedAlpha α ↔
      ∀ a b : ℝ, 0 < a → a ≤ b → ∀ s ∈ Ico (0 : ℝ) 1,
        BddAbove ((fun c ↦ α c s) '' Icc a b) := by
  exact Iff.rfl

/-- The standard gain family `α_c(s) = 2 * c / (1 - s)` is locally bounded in `c`. -/
theorem isLocallyBoundedAlpha_standard :
    IsLocallyBoundedAlpha (fun c s ↦ 2 * c / (1 - s)) := by
  rw [isLocallyBoundedAlpha_iff]
  intro a b _ _ s hs
  refine ⟨2 * b / (1 - s), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  exact div_le_div_of_nonneg_right (by linarith [hc.2]) (sub_pos.mpr hs.2).le

/-- Coercive quadratic lower bound `q ‖y‖² ≤ ⟨y, Q y⟩` for any positive definite matrix
`Q : Matrix (Fin m) (Fin m) ℝ`. -/
theorem exists_pos_quad_lower_of_posDef {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosDef) :
    ∃ q : ℝ, 0 < q ∧ ∀ y : StateVec m, q * ‖y‖ ^ 2 ≤ inner ℝ y (Q.toEuclideanLin y) := by
  by_cases hm : m = 0
  · subst hm
    refine ⟨1, one_pos, fun y ↦ ?_⟩
    have hy0 : y = 0 := Subsingleton.elim y 0
    simp [hy0]
  · have : NeZero m := ⟨hm⟩
    have hS_ne : (Metric.sphere (0 : StateVec m) 1).Nonempty := by
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩
      refine ⟨EuclideanSpace.single i0 1, ?_⟩
      simp
    have hΦ_cont : Continuous (fun v : StateVec m ↦ inner ℝ v (Q.toEuclideanLin v)) :=
      continuous_id.inner Q.toEuclideanLin.toContinuousLinearMap.continuous
    obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
      (isCompact_sphere (0 : StateVec m) 1).exists_isMinOn hS_ne hΦ_cont.continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_norm
    let q : ℝ := inner ℝ v₀ (Q.toEuclideanLin v₀)
    have hq_pos : 0 < q := by
      let x : Fin m →₀ ℝ := Finsupp.equivFunOnFinite.symm v₀.ofLp
      have hx : x ≠ 0 := fun h0 ↦ hv₀_ne (PiLp.ext fun i ↦ by
        have hcongr := DFunLike.congr_fun h0 i
        simpa [x] using hcongr)
      have h := hQ.2 hx
      simpa [q, x, Finsupp.sum_fintype, Matrix.toEuclideanLin,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm] using h
    refine ⟨q, hq_pos, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      let v : StateVec m := (‖y‖⁻¹) • y
      have hv_mem : v ∈ Metric.sphere (0 : StateVec m) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
      have hmin : q ≤ inner ℝ v (Q.toEuclideanLin v) := hv₀_min hv_mem
      have hscale : inner ℝ v (Q.toEuclideanLin v) =
          (‖y‖ ^ 2)⁻¹ * inner ℝ y (Q.toEuclideanLin y) := by
        simp only [v, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
        ring
      rw [hscale] at hmin
      have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖y‖)
      rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hy_pos.ne')] at hmul
      linarith

end AlphaAndCoercivity

section Theorem8Convergence

private lemma isAdmissibleAlpha_strictMonoOn {c : ℝ} {α : ℝ → ℝ}
    (hα : IsAdmissibleAlpha c α) : StrictMonoOn α (Ico 0 1) := by
  rw [isAdmissibleAlpha_iff] at hα
  have hcont := hα.1
  have hinj := hα.2.injOn
  have hmem0 : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have himg := hα.2.image_eq
  have h0_eq : α 0 = 2 * c := by
    by_contra hne
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ : ∃ s ∈ Ico (0 : ℝ) 1, α s = 2 * c := by
      have : (2 * c : ℝ) ∈ α '' Ico 0 1 := himg.symm ▸ (le_rfl : 2 * c ≤ 2 * c)
      simpa using this
    have hs₀_pos : 0 < s₀ :=
      lt_of_le_of_ne hs₀_mem.1 (by rintro rfl; exact hne hs₀_eq)
    have hα0_ge : 2 * c ≤ α 0 := hα.2.mapsTo hmem0
    obtain ⟨x, hx_mem, hx_gt⟩ : ∃ x ∈ Ico (0 : ℝ) 1, α 0 < α x := by
      have hmem_im : α 0 + 1 ∈ α '' Ico 0 1 := himg.symm ▸ show 2 * c ≤ α 0 + 1 by linarith
      rcases hmem_im with ⟨x, hx, hxeq⟩
      exact ⟨x, hx, by linarith⟩
    have hx_ne : x ≠ 0 := by rintro rfl; linarith
    have hx_pos : 0 < x := lt_of_le_of_ne hx_mem.1 hx_ne.symm
    rcases lt_trichotomy x s₀ with hxs | hxs | hsx
    · have hsub : Icc x s₀ ⊆ Ico 0 1 := fun z hz ↦
        ⟨hx_mem.1.trans hz.1, hz.2.trans_lt hs₀_mem.2⟩
      have hmid : α 0 ∈ Set.Icc (α s₀) (α x) := by
        rw [hs₀_eq]; exact ⟨hα0_ge, hx_gt.le⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' hxs.le (hcont.mono hsub) hmid
      have hy_ne0 : y ≠ 0 := by linarith [hy_mem.1, hx_pos]
      exact hy_ne0 (hinj (hsub hy_mem) hmem0 hy_eq)
    · have : α x = 2 * c := hxs ▸ hs₀_eq
      linarith [lt_of_le_of_ne hα0_ge (Ne.symm hne)]
    · have hsub : Icc s₀ x ⊆ Ico 0 1 := fun z hz ↦
        ⟨hs₀_mem.1.trans hz.1, hz.2.trans_lt hx_mem.2⟩
      have hmid : α 0 ∈ Set.Icc (α s₀) (α x) := by
        rw [hs₀_eq]; exact ⟨hα0_ge, hx_gt.le⟩
      obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hsx.le (hcont.mono hsub) hmid
      have hy_ne0 : y ≠ 0 := by linarith [hy_mem.1, hs₀_pos]
      exact hy_ne0 (hinj (hsub hy_mem) hmem0 hy_eq)
  intro a ha b hb hab
  by_contra hnot
  have hle : α b ≤ α a := not_lt.mp hnot
  have hne : α b ≠ α a := fun heq ↦ hab.ne' (hinj hb ha heq)
  have hlt : α b < α a := lt_of_le_of_ne hle hne
  rcases eq_or_lt_of_le ha.1 with rfl | ha_pos
  · have h2c : 2 * c ≤ α b := hα.2.mapsTo hb
    linarith
  · have hmid : α b ∈ Set.Icc (α 0) (α a) := ⟨by rw [h0_eq]; exact hα.2.mapsTo hb, hlt.le⟩
    have hsub : Icc 0 a ⊆ Ico 0 1 := fun z hz ↦ ⟨hz.1, hz.2.trans_lt ha.2⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc ha_pos.le (hcont.mono hsub) hmid
    have hy_ne : y ≠ b := by linarith [hy_mem.2, hab]
    exact hy_ne (hinj (hsub hy_mem) hb hy_eq)

private lemma clamp_sub_eq_max_zero {a' b' u v : ℝ} (hab : a' ≤ b') (huv : u ≤ v) :
    max a' (min b' v) - max a' (min b' u) = max 0 (min b' v - max a' u) := by
  rcases le_total (min b' v) a' with hva | hav
  · have hua : min b' u ≤ a' := (min_le_min_left b' huv).trans hva
    rw [max_eq_left hva, max_eq_left hua, sub_self]
    have hle : min b' v - max a' u ≤ 0 := by linarith [le_max_left a' u]
    exact (max_eq_left hle).symm
  · rw [max_eq_right hav]
    rcases le_total u a' with hua | hau
    · have hua' : min b' u ≤ a' := (min_le_right b' u).trans hua
      rw [max_eq_left hua', max_eq_left hua]
      exact (max_eq_right (sub_nonneg.mpr hav)).symm
    · rcases le_total u b' with hub | hbu
      · rw [min_eq_right hub, max_eq_right hau]
        have hle : u ≤ min b' v := le_min hub huv
        exact (max_eq_right (sub_nonneg.mpr hle)).symm
      · have hbv : b' ≤ v := hbu.trans huv
        rw [min_eq_left hbu, min_eq_left hbv, max_eq_right hab, max_eq_right hau, sub_self]
        exact (max_eq_left (sub_nonpos.mpr hbu)).symm

private lemma interval_tail_length_lt {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} {Q R : Matrix (Fin m) (Fin m) ℝ} {q : ℝ}
    (hQ_coerc : ∀ y : StateVec m, q * ‖y‖ ^ 2 ≤ inner ℝ y (Q.toEuclideanLin y))
    (hq_pos : 0 < q) (hR_psd : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred)
    {K₀ : ℕ} {ε ε_c : ℝ} (hε : 0 < ε)
    (hsum : Summable (fun i : ℕ ↦
      ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
        stageCost Q R (yPred i (t - samplingTime h i))
          (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
            (t - samplingTime h i) (yPred i (t - samplingTime h i)))))
    (htail : (∑' k : ℕ,
      ∫ t in (samplingTime h (K₀ + k))..(samplingTime h (K₀ + k + 1)),
        stageCost Q R (yPred (K₀ + k) (t - samplingTime h (K₀ + k)))
          (funnelFeedback N (α (cStar (K₀ + k))) (cStar (K₀ + k)) (TStar (K₀ + k))
            (t - samplingTime h (K₀ + k))
            (yPred (K₀ + k) (t - samplingTime h (K₀ + k))))) < ε_c)
    {a' b' : ℝ} (ha_ge : samplingTime h K₀ ≤ a') (hab : a' ≤ b')
    (hnorm : ∀ s ∈ Icc a' b', ε / 3 ≤ ‖closedLoopOutput h yPred s‖) :
    b' - a' < 9 * ε_c / (q * ε ^ 2) := by
  let L : ℕ → ℝ := fun i ↦
    ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
      stageCost Q R (yPred i (t - samplingTime h i))
        (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
          (t - samplingTime h i) (yPred i (t - samplingTime h i)))
  have hcl' := isMPFCClosedLoop_iff.mp hcl
  have hmatch := hcl'.2.1
  have hL_nn : ∀ i : ℕ, 0 ≤ L i := fun i ↦
    intervalIntegral.integral_nonneg (by rw [samplingTime_succ]; linarith)
      fun s _ ↦ (mul_nonneg hq_pos.le (sq_nonneg _)).trans
        (stageCost_ge_mul_norm_sq hQ_coerc hR_psd _ _)
  have hb_nn : 0 ≤ b' := (samplingTime_nonneg hh.le K₀).trans (ha_ge.trans hab)
  let M : ℕ := closedLoopIndex h b' + 1
  have hb_le : b' ≤ samplingTime h (K₀ + M) := by
    have hlt := (mem_Ico_samplingTime_closedLoopIndex hh hb_nn).2
    have hmono : samplingTime h (closedLoopIndex h b' + 1) ≤ samplingTime h (K₀ + M) := by
      rw [samplingTime_apply, samplingTime_apply]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left M K₀) hh.le
    exact hlt.le.trans hmono
  have hterm : ∀ k : ℕ,
      q * (ε / 3) ^ 2 *
          max 0 (min b' (samplingTime h (K₀ + k + 1)) - max a' (samplingTime h (K₀ + k))) ≤
        L (K₀ + k) := by
    intro k
    let i := K₀ + k
    let α_k := max a' (samplingTime h i)
    let β_k := min b' (samplingTime h (i + 1))
    rcases le_or_gt β_k α_k with hle | hlt
    · have hmax0 : max 0 (β_k - α_k) = 0 := max_eq_left (sub_nonpos.mpr hle)
      change q * (ε / 3) ^ 2 * max 0 (β_k - α_k) ≤ L i
      rw [hmax0, mul_zero]
      exact hL_nn i
    · have hmax_pos : max 0 (β_k - α_k) = β_k - α_k := max_eq_right (sub_pos.mpr hlt).le
      change q * (ε / 3) ^ 2 * max 0 (β_k - α_k) ≤ L i
      rw [hmax_pos]
      have ha_le : samplingTime h i ≤ α_k := le_max_right _ _
      have hb_le' : β_k ≤ samplingTime h (i + 1) := min_le_right _ _
      have hα_ge_a : a' ≤ α_k := le_max_left _ _
      have hβ_le_b : β_k ≤ b' := min_le_left _ _
      have hp_i := hcl'.2.2.1 i
      rw [mem_feasibleSet_iff] at hp_i
      have hint_0H := isPredictedFunnelSol_stageCost_integrable hf Q R hp_i.1 hp_i.2.1 hp_i.2.2.1
        (hα (cStar i) hp_i.1) hN (hcl'.2.2.2.1 i)
      have hint_0h : IntervalIntegrable
          (fun τ ↦ stageCost Q R (yPred i τ)
            (funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ)))
          volume 0 h :=
        hint_0H.mono_set (by
          rw [uIcc_of_le hh.le, uIcc_of_le (hh.le.trans hH)]; exact Icc_subset_Icc_right hH)
      have hint_seg : IntervalIntegrable
          (fun s ↦ stageCost Q R (yPred i (s - samplingTime h i))
            (funnelFeedback N (α (cStar i)) (cStar i) (TStar i) (s - samplingTime h i)
              (yPred i (s - samplingTime h i))))
          volume (samplingTime h i) (samplingTime h (i + 1)) := by
        have hcomp := hint_0h.comp_sub_right (samplingTime h i)
        simpa only [zero_add, samplingTime_succ, add_comm h] using hcomp
      have hint_const :
          IntervalIntegrable (fun _ : ℝ ↦ q * (ε / 3) ^ 2) volume α_k β_k :=
        intervalIntegrable_const
      have hint_sub : IntervalIntegrable
          (fun s ↦ stageCost Q R (yPred i (s - samplingTime h i))
            (funnelFeedback N (α (cStar i)) (cStar i) (TStar i) (s - samplingTime h i)
              (yPred i (s - samplingTime h i))))
          volume α_k β_k :=
        hint_seg.mono_set (by
          rw [uIcc_of_le hlt.le, uIcc_of_le (ha_le.trans (hlt.le.trans hb_le'))]
          exact Icc_subset_Icc ha_le hb_le')
      have hconst_eq :
          q * (ε / 3) ^ 2 * (β_k - α_k) = ∫ _ in α_k..β_k, (q * (ε / 3) ^ 2 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      have hle_sub :
          (∫ _ in α_k..β_k, (q * (ε / 3) ^ 2 : ℝ)) ≤
            ∫ s in α_k..β_k, stageCost Q R (yPred i (s - samplingTime h i))
              (funnelFeedback N (α (cStar i)) (cStar i) (TStar i) (s - samplingTime h i)
                (yPred i (s - samplingTime h i))) := by
        refine intervalIntegral.integral_mono_on hlt.le hint_const hint_sub fun s hs ↦ ?_
        have hs_seg : s ∈ Icc (samplingTime h i) (samplingTime h (i + 1)) :=
          ⟨ha_le.trans hs.1, hs.2.trans hb_le'⟩
        have hs_ab : s ∈ Icc a' b' := ⟨hα_ge_a.trans hs.1, hs.2.trans hβ_le_b⟩
        have hnorm_s : ε / 3 ≤ ‖yPred i (s - samplingTime h i)‖ := by
          rw [← closedLoopOutput_eq_of_mem_Icc hh hmatch hs_seg]
          exact hnorm s hs_ab
        have hsq : (ε / 3) ^ 2 ≤ ‖yPred i (s - samplingTime h i)‖ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (yPred i (s - samplingTime h i))]) hnorm_s
        exact (mul_le_mul_of_nonneg_left hsq hq_pos.le).trans
          (stageCost_ge_mul_norm_sq hQ_coerc hR_psd _ _)
      have hle_seg :
          (∫ s in α_k..β_k, stageCost Q R (yPred i (s - samplingTime h i))
              (funnelFeedback N (α (cStar i)) (cStar i) (TStar i) (s - samplingTime h i)
                (yPred i (s - samplingTime h i)))) ≤
            L i :=
        intervalIntegral.integral_mono_interval ha_le hlt.le hb_le'
          (Eventually.of_forall fun _ ↦ (mul_nonneg hq_pos.le (sq_nonneg _)).trans
            (stageCost_ge_mul_norm_sq hQ_coerc hR_psd _ _))
          hint_seg
      linarith
  have hsum_len :
      ∑ k ∈ Finset.range M,
          max 0 (min b' (samplingTime h (K₀ + k + 1)) - max a' (samplingTime h (K₀ + k))) =
        b' - a' := by
    have hrewrite :
        ∑ k ∈ Finset.range M,
            max 0 (min b' (samplingTime h (K₀ + k + 1)) - max a' (samplingTime h (K₀ + k))) =
          ∑ k ∈ Finset.range M,
            (max a' (min b' (samplingTime h (K₀ + (k + 1)))) -
              max a' (min b' (samplingTime h (K₀ + k)))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle : samplingTime h (K₀ + k) ≤ samplingTime h (K₀ + (k + 1)) := by
        rw [← add_assoc, samplingTime_succ]; linarith
      rw [← add_assoc]
      exact (clamp_sub_eq_max_zero hab hle).symm
    rw [hrewrite, Finset.sum_range_sub (fun k ↦ max a' (min b' (samplingTime h (K₀ + k)))) M,
      add_zero, min_eq_left hb_le, max_eq_right hab, min_eq_right (ha_ge.trans hab),
      max_eq_left ha_ge]
  have hsum_tail : Summable (fun k : ℕ ↦ L (K₀ + k)) := by
    simpa only [add_comm] using (summable_nat_add_iff K₀).mpr hsum
  have hbound :
      q * (ε / 3) ^ 2 * (b' - a') ≤ ∑ k ∈ Finset.range M, L (K₀ + k) := by
    calc q * (ε / 3) ^ 2 * (b' - a')
      _ = ∑ k ∈ Finset.range M, q * (ε / 3) ^ 2 *
            max 0 (min b' (samplingTime h (K₀ + k + 1)) - max a' (samplingTime h (K₀ + k))) := by
          rw [← Finset.mul_sum, hsum_len]
      _ ≤ ∑ k ∈ Finset.range M, L (K₀ + k) := Finset.sum_le_sum fun k _ ↦ hterm k
  have htsum_le : ∑ k ∈ Finset.range M, L (K₀ + k) ≤ ∑' k : ℕ, L (K₀ + k) :=
    hsum_tail.sum_le_tsum (Finset.range M) (fun k _ ↦ hL_nn (K₀ + k))
  have hlt_ec : q * (ε / 3) ^ 2 * (b' - a') < ε_c :=
    lt_of_le_of_lt (hbound.trans htsum_le) htail
  have hden : 0 < q * ε ^ 2 := mul_pos hq_pos (sq_pos_of_pos hε)
  rw [lt_div_iff₀ hden]
  linarith

private lemma exists_norm_lt_third {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} {Q R : Matrix (Fin m) (Fin m) ℝ} {q : ℝ}
    (hQ_coerc : ∀ y : StateVec m, q * ‖y‖ ^ 2 ≤ inner ℝ y (Q.toEuclideanLin y))
    (hq_pos : 0 < q) (hR_psd : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h H : ℝ} (hh : 0 < h) (hH : h ≤ H)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h H y₀ V_hat cStar TStar yPred)
    {K₀ : ℕ} {ε ε_c : ℝ} (hε : 0 < ε) (hε_c : 0 < ε_c)
    (hsum : Summable (fun i : ℕ ↦
      ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
        stageCost Q R (yPred i (t - samplingTime h i))
          (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
            (t - samplingTime h i) (yPred i (t - samplingTime h i)))))
    (htail : (∑' k : ℕ,
      ∫ t in (samplingTime h (K₀ + k))..(samplingTime h (K₀ + k + 1)),
        stageCost Q R (yPred (K₀ + k) (t - samplingTime h (K₀ + k)))
          (funnelFeedback N (α (cStar (K₀ + k))) (cStar (K₀ + k)) (TStar (K₀ + k))
            (t - samplingTime h (K₀ + k))
            (yPred (K₀ + k) (t - samplingTime h (K₀ + k))))) < ε_c)
    {t_start : ℝ} (ht_ge : samplingTime h K₀ ≤ t_start) :
    ∃ τ : ℝ, t_start ≤ τ ∧ ‖closedLoopOutput h yPred τ‖ < ε / 3 := by
  by_contra hnot
  push Not at hnot
  let b' := t_start + 9 * ε_c / (q * ε ^ 2) + 1
  have hb_ge : t_start ≤ b' := by
    have h1 : 0 < 9 * ε_c / (q * ε ^ 2) := div_pos (by linarith) (mul_pos hq_pos (sq_pos_of_pos hε))
    dsimp [b']; linarith
  have hlt := interval_tail_length_lt hf hQ_coerc hq_pos hR_psd hh hH hN hα hcl hε hsum htail
    ht_ge hb_ge fun s hs ↦ hnot s hs.1
  dsimp [b'] at hlt
  linarith

private lemma crossing_up_subinterval {h : ℝ → ℝ} {a b lo hi : ℝ}
    (hab : a ≤ b) (hlo_hi : lo < hi) (hcont : ContinuousOn h (Icc a b))
    (ha : h a < lo) (hb : hi < h b) :
    ∃ t₁ t₂ : ℝ, a ≤ t₁ ∧ t₁ < t₂ ∧ t₂ ≤ b ∧ h t₁ = lo ∧ h t₂ = hi ∧
      (∀ t ∈ Ioc t₁ b, lo < h t) ∧ (∀ t ∈ Icc t₁ t₂, lo ≤ h t ∧ h t ≤ hi) := by
  let S₁ : Set ℝ := {t ∈ Icc a b | h t ≤ lo}
  have hS₁_ne : S₁.Nonempty := ⟨a, ⟨le_rfl, hab⟩, ha.le⟩
  have hS₁_bdd : BddAbove S₁ := ⟨b, fun _ ht ↦ ht.1.2⟩
  have hS₁_cl : IsClosed S₁ := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₁ := sSup S₁
  have ht₁_mem : t₁ ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
  have ht₁_lt_b : t₁ < b := lt_of_le_of_ne ht₁_mem.1.2 fun hEq ↦ by
    have : h b ≤ lo := hEq ▸ ht₁_mem.2
    linarith
  have hgt_lo : ∀ t ∈ Ioc t₁ b, lo < h t := fun t ht ↦ by
    by_contra hle
    push Not at hle
    exact absurd (le_csSup hS₁_bdd ⟨⟨ht₁_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩) (not_le.mpr ht.1)
  have ht₁_eq : h t₁ = lo := by
    refine le_antisymm ht₁_mem.2 ?_
    have hle_nhds : 𝓝[>] t₁ ≤ 𝓝[Icc a b] t₁ :=
      le_inf inf_le_left (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT ht₁_lt_b) fun s hs ↦
          ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le⟩))
    have htend : Tendsto h (𝓝[>] t₁) (𝓝 (h t₁)) :=
      (hcont t₁ ht₁_mem.1).tendsto.mono_left hle_nhds
    exact ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT ht₁_lt_b) fun s hs ↦
      (hgt_lo s ⟨hs.1, hs.2.le⟩).le)
  let S₂ : Set ℝ := {t ∈ Icc t₁ b | hi ≤ h t}
  have hS₂_ne : S₂.Nonempty := ⟨b, ⟨ht₁_lt_b.le, le_rfl⟩, hb.le⟩
  have hS₂_bdd : BddBelow S₂ := ⟨t₁, fun _ ht ↦ ht.1.1⟩
  have hS₂_cl : IsClosed S₂ :=
    (hcont.mono (Icc_subset_Icc_left ht₁_mem.1.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₂ := sInf S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
  have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂_mem.1.1 fun hEq ↦ by
    have : hi ≤ h t₁ := hEq.symm ▸ ht₂_mem.2
    linarith
  have hlt_hi : ∀ t ∈ Ico t₁ t₂, h t < hi := fun t ht ↦ by
    by_contra hle
    push Not at hle
    exact absurd (csInf_le hS₂_bdd ⟨⟨ht.1, ht.2.le.trans ht₂_mem.1.2⟩, hle⟩) (not_le.mpr ht.2)
  have ht₂_eq : h t₂ = hi := by
    refine le_antisymm ?_ ht₂_mem.2
    have hle_nhds : 𝓝[<] t₂ ≤ 𝓝[Icc a b] t₂ :=
      le_inf inf_le_left (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT ht₁_lt_t₂) fun s hs ↦
          ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩))
    have htend : Tendsto h (𝓝[<] t₂) (𝓝 (h t₂)) :=
      (hcont t₂ ⟨ht₁_mem.1.1.trans ht₂_mem.1.1, ht₂_mem.1.2⟩).tendsto.mono_left hle_nhds
    exact le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT ht₁_lt_t₂) fun s hs ↦
      (hlt_hi s ⟨hs.1.le, hs.2⟩).le)
  refine ⟨t₁, t₂, ht₁_mem.1.1, ht₁_lt_t₂, ht₂_mem.1.2, ht₁_eq, ht₂_eq, hgt_lo, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact ht₁_eq.symm.le
    · exact (hgt_lo t ⟨hgt, ht.2.trans ht₂_mem.1.2⟩).le
  · rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact (hlt_hi t ⟨ht.1, hlt⟩).le
    · exact ht₂_eq.le

private lemma crossing_down_subinterval {h : ℝ → ℝ} {a b lo hi : ℝ}
    (hab : a ≤ b) (hlo_hi : lo < hi) (hcont : ContinuousOn h (Icc a b))
    (ha : hi < h a) (hb : h b < lo) :
    ∃ t₂ t₁ : ℝ, a ≤ t₂ ∧ t₂ < t₁ ∧ t₁ ≤ b ∧ h t₂ = hi ∧ h t₁ = lo ∧
      (∀ t ∈ Icc a t₁, lo ≤ h t) ∧ (∀ t ∈ Icc t₂ t₁, lo ≤ h t ∧ h t ≤ hi) := by
  let S₁ : Set ℝ := {t ∈ Icc a b | h t ≤ lo}
  have hS₁_ne : S₁.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb.le⟩
  have hS₁_bdd : BddBelow S₁ := ⟨a, fun _ ht ↦ ht.1.1⟩
  have hS₁_cl : IsClosed S₁ := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₁ := sInf S₁
  have ht₁_mem : t₁ ∈ S₁ := hS₁_cl.csInf_mem hS₁_ne hS₁_bdd
  have ha_lt_t₁ : a < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun hEq ↦ by
    have : h a ≤ lo := hEq ▸ ht₁_mem.2
    linarith
  have hgt_lo : ∀ t ∈ Ico a t₁, lo < h t := fun t ht ↦ by
    by_contra hle
    push Not at hle
    exact absurd (csInf_le hS₁_bdd ⟨⟨ht.1, ht.2.le.trans ht₁_mem.1.2⟩, hle⟩) (not_le.mpr ht.2)
  have ht₁_eq : h t₁ = lo := by
    refine le_antisymm ht₁_mem.2 ?_
    have hle_nhds : 𝓝[<] t₁ ≤ 𝓝[Icc a b] t₁ :=
      le_inf inf_le_left (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsLT ha_lt_t₁) fun s hs ↦
          ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩))
    have htend : Tendsto h (𝓝[<] t₁) (𝓝 (h t₁)) :=
      (hcont t₁ ht₁_mem.1).tendsto.mono_left hle_nhds
    exact ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsLT ha_lt_t₁) fun s hs ↦
      (hgt_lo s ⟨hs.1.le, hs.2⟩).le)
  let S₂ : Set ℝ := {t ∈ Icc a t₁ | hi ≤ h t}
  have hS₂_ne : S₂.Nonempty := ⟨a, ⟨le_rfl, ha_lt_t₁.le⟩, ha.le⟩
  have hS₂_bdd : BddAbove S₂ := ⟨t₁, fun _ ht ↦ ht.1.2⟩
  have hS₂_cl : IsClosed S₂ :=
    (hcont.mono (Icc_subset_Icc_right ht₁_mem.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₂ := sSup S₂
  have ht₂_mem : t₂ ∈ S₂ := hS₂_cl.csSup_mem hS₂_ne hS₂_bdd
  have ht₂_lt_t₁ : t₂ < t₁ := lt_of_le_of_ne ht₂_mem.1.2 fun hEq ↦ by
    have : hi ≤ h t₁ := hEq ▸ ht₂_mem.2
    linarith
  have hlt_hi : ∀ t ∈ Ioc t₂ t₁, h t < hi := fun t ht ↦ by
    by_contra hle
    push Not at hle
    exact absurd (le_csSup hS₂_bdd ⟨⟨ht₂_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩) (not_le.mpr ht.1)
  have ht₂_eq : h t₂ = hi := by
    refine le_antisymm ?_ ht₂_mem.2
    have hle_nhds : 𝓝[>] t₂ ≤ 𝓝[Icc a b] t₂ :=
      le_inf inf_le_left (le_principal_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT ht₂_lt_t₁) fun s hs ↦
          ⟨ht₂_mem.1.1.trans hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩))
    have htend : Tendsto h (𝓝[>] t₂) (𝓝 (h t₂)) :=
      (hcont t₂ ⟨ht₂_mem.1.1, ht₂_mem.1.2.trans ht₁_mem.1.2⟩).tendsto.mono_left hle_nhds
    exact le_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT ht₂_lt_t₁) fun s hs ↦
      (hlt_hi s ⟨hs.1, hs.2.le⟩).le)
  have hge_lo_all : ∀ t ∈ Icc a t₁, lo ≤ h t := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact (hgt_lo t ⟨ht.1, hlt⟩).le
    · exact ht₁_eq.symm.le
  refine ⟨t₂, t₁, ht₂_mem.1.1, ht₂_lt_t₁, ht₁_mem.1.2, ht₂_eq, ht₁_eq, hge_lo_all,
    fun t ht ↦ ⟨hge_lo_all t ⟨ht₂_mem.1.1.trans ht.1, ht.2⟩, ?_⟩⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · exact ht₂_eq.le
  · exact (hlt_hi t ⟨hgt, ht.2⟩).le

private lemma mul_div_six_add_one_lt {F ε : ℝ} (hF : 0 ≤ F) (hε : 0 < ε) :
    F * (ε / (6 * (F + 1))) < ε / 6 := by
  have hF1 : 0 < F + 1 := by linarith
  have hdiv : F / (F + 1) < 1 := (div_lt_one hF1).mpr (lt_add_one F)
  calc F * (ε / (6 * (F + 1)))
    _ = (F / (F + 1)) * (ε / 6) := by field_simp [hF1.ne']
    _ < 1 * (ε / 6) := mul_lt_mul_of_pos_right hdiv (by linarith)
    _ = ε / 6 := one_mul _

/-- **Theorem 8 (`thm:TerminalConstraintsConvergence`)**:
Under the assumptions of Theorem 5 together with positive definiteness of `Q` and local
boundedness of `α` with respect to `c`, the stitched closed-loop output `y^{cl}(t)` converges
asymptotically to `0` as `t → ∞`. -/
theorem mpfc_asymptotic_convergence {m : ℕ}
    {f : StateVec m × StateVec m → StateVec m} (hf : InSystemClassS f)
    {ψ : OuterFunnel} (hψ : IsValidOuterFunnel ψ)
    {Q R : Matrix (Fin m) (Fin m) ℝ} (hQ_pd : Q.PosDef) (hR_psd : R.PosSemidef)
    {α : ℝ → ℝ → ℝ} {N : ℝ → ℝ} {h : ℝ} {n : ℕ} (hh : 0 < h) (hn : 2 ≤ n)
    (hN : IsAdmissibleNussbaum N) (hα : ∀ c > 0, IsAdmissibleAlpha c (α c))
    (hα_bdd : IsLocallyBoundedAlpha α)
    {y₀ : StateVec m} {V_hat : ℝ → StateVec m → ℝ}
    {cStar TStar : ℕ → ℝ} {yPred : ℕ → ℝ → StateVec m}
    (hcl : IsMPFCClosedLoop f ψ Q R α N h ((n : ℝ) * h) y₀ V_hat cStar TStar yPred) :
    Tendsto (closedLoopOutput h yPred) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst hm
    have hzero : closedLoopOutput h yPred = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hzero]
    exact tendsto_const_nhds
  let H : ℝ := (n : ℝ) * h
  have hH : h ≤ H := by
    have hn_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [H]
    nlinarith
  have hH_pos : 0 < H := hh.trans_le hH
  have hQ_psd : Q.PosSemidef := hQ_pd.posSemidef
  obtain ⟨q, hq_pos, hQ_coerc⟩ := exists_pos_quad_lower_of_posDef hQ_pd
  obtain ⟨hsum, _⟩ := mpfc_boundedCosts hf hQ_psd hR_psd hh hH hN hα hcl
  obtain ⟨_, _, hc_bdd⟩ := mpfc_parametersBounded hf hQ_psd hR_psd hh hH hN hα hcl
  have hcontain := mpfc_predicted_funnel_containment hψ hh hH hcl
  have hcl_cont : ContinuousOn (closedLoopOutput h yPred) (Ici 0) :=
    continuousOn_closedLoopOutput hh hH hcl
  have hcl' := isMPFCClosedLoop_iff.mp hcl
  have hmatch := hcl'.2.1
  by_contra hnot_tend
  rw [Metric.tendsto_atTop] at hnot_tend
  push Not at hnot_tend
  obtain ⟨ε₀, hε₀_pos, hε₀_ex⟩ := hnot_tend
  let ε : ℝ := ε₀ / 2
  have hε_pos : 0 < ε := half_pos hε₀_pos
  have hε_ex : ∀ t₀ : ℝ, ∃ t : ℝ, t₀ ≤ t ∧ ε < ‖closedLoopOutput h yPred t‖ := by
    intro t₀
    obtain ⟨t, ht_ge, ht_dist⟩ := hε₀_ex t₀
    rw [dist_zero_right] at ht_dist
    exact ⟨t, ht_ge, lt_of_lt_of_le (half_lt_self hε₀_pos) ht_dist⟩
  let a_c : ℝ := 3 * ε / (4 * H)
  have ha_c_pos : 0 < a_c := div_pos (by linarith) (by linarith)
  let b_c : ℝ := max (V_hat 0 y₀) a_c
  have hab_c : a_c ≤ b_c := le_max_right _ _
  have hs₀_mem : (64 / 81 : ℝ) ∈ Ico (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨A_max, hA_max⟩ :=
    (isLocallyBoundedAlpha_iff.mp hα_bdd) a_c b_c ha_c_pos hab_c (64 / 81) hs₀_mem
  let A_cap : ℝ := max A_max 0
  obtain ⟨N_max', hN_max'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((isAdmissibleNussbaum_iff.mp hN).1.mono fun s (hs : s ∈ Icc 0 A_cap) ↦ hs.1)
  let N_max : ℝ := max N_max' 0
  let U_max : ℝ := (8 / 9 : ℝ) * N_max
  have hU_nn : 0 ≤ U_max := mul_nonneg (by norm_num) (le_max_right _ _)
  let K_f : Set (StateVec m × StateVec m) :=
    closedBall (0 : StateVec m) ε ×ˢ closedBall (0 : StateVec m) U_max
  have hK_f_comp : IsCompact K_f := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hf_cont : Continuous f := (highGainProperty_iff.mp (inSystemClassS_iff.mp hf).1).1
  obtain ⟨F_max', hF_max'⟩ := hK_f_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  let F_max : ℝ := max F_max' 0
  have hF_nn : 0 ≤ F_max := le_max_right _ _
  have hf_bound_on : ∀ (i : ℕ) (s : ℝ),
      s ∈ Ico (samplingTime h i) (samplingTime h (i + 1)) →
      (3 / 4 : ℝ) * ε < closedLoopFunnel h cStar TStar s →
      ‖closedLoopOutput h yPred s‖ ≤ (2 / 3 : ℝ) * ε →
      ‖f (closedLoopOutput h yPred s, closedLoopInput α N h cStar TStar yPred s)‖ ≤ F_max := by
    intro i s hs hφ_gt hy_le
    have hc_pos : 0 < cStar i := (hc_bdd i).1
    have hp_i := hcl'.2.2.1 i
    rw [mem_feasibleSet_iff] at hp_i
    have hφ_eq : closedLoopFunnel h cStar TStar s =
        cStar i * (TStar i - (s - samplingTime h i)) := by
      rw [closedLoopFunnel_eq_of_mem_Ico hh cStar TStar hs, funnelBoundary_apply]
    have hτ_lt_T : s - samplingTime h i < TStar i := by
      have hpos : 0 < cStar i * (TStar i - (s - samplingTime h i)) := by
        rw [← hφ_eq]; linarith
      nlinarith
    have hc_ge : a_c ≤ cStar i := by
      have h1 : (3 / 4 : ℝ) * ε < cStar i * H := by
        have hle_T : TStar i - (s - samplingTime h i) ≤ H := by
          linarith [sub_nonneg.mpr hs.1, hp_i.2.2.1]
        have hle_mul : cStar i * (TStar i - (s - samplingTime h i)) ≤ cStar i * H :=
          mul_le_mul_of_nonneg_left hle_T hc_pos.le
        linarith
      dsimp only [a_c]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hc_mem : cStar i ∈ Icc a_c b_c := ⟨hc_ge, (hc_bdd i).2.trans (le_max_left _ _)⟩
    have hφ_pos : 0 < closedLoopFunnel h cStar TStar s := by linarith
    have hratio_le : ‖closedLoopOutput h yPred s‖ / closedLoopFunnel h cStar TStar s ≤ 8 / 9 := by
      rw [div_le_iff₀ hφ_pos]
      nlinarith
    have hratio_sq_mem :
        ‖closedLoopOutput h yPred s‖ ^ 2 / closedLoopFunnel h cStar TStar s ^ 2 ∈
          Icc (0 : ℝ) (64 / 81) := by
      refine ⟨div_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
      have hsq : (‖closedLoopOutput h yPred s‖ / closedLoopFunnel h cStar TStar s) ^ 2 ≤
          (8 / 9 : ℝ) ^ 2 :=
        sq_le_sq' (by
          have : 0 ≤ ‖closedLoopOutput h yPred s‖ / closedLoopFunnel h cStar TStar s :=
            div_nonneg (norm_nonneg _) hφ_pos.le
          linarith) hratio_le
      rw [div_pow] at hsq
      linarith
    have hα_bd : α (cStar i)
        (‖closedLoopOutput h yPred s‖ ^ 2 / closedLoopFunnel h cStar TStar s ^ 2) ∈
        Icc 0 A_cap := by
      have hα_i := hα (cStar i) hc_pos
      have hmono := isAdmissibleAlpha_strictMonoOn hα_i
      have hmem_r : ‖closedLoopOutput h yPred s‖ ^ 2 / closedLoopFunnel h cStar TStar s ^ 2 ∈
          Ico (0 : ℝ) 1 := ⟨hratio_sq_mem.1, hratio_sq_mem.2.trans_lt (by norm_num)⟩
      have h2c : 2 * cStar i ≤ α (cStar i)
          (‖closedLoopOutput h yPred s‖ ^ 2 / closedLoopFunnel h cStar TStar s ^ 2) :=
        (isAdmissibleAlpha_iff.mp hα_i).2.mapsTo hmem_r
      have hle_64 : α (cStar i)
          (‖closedLoopOutput h yPred s‖ ^ 2 / closedLoopFunnel h cStar TStar s ^ 2) ≤
          α (cStar i) (64 / 81) := by
        rcases eq_or_lt_of_le hratio_sq_mem.2 with hEq | hlt
        · rw [hEq]
        · exact (hmono hmem_r hs₀_mem hlt).le
      have hle_A : α (cStar i) (64 / 81) ≤ A_max := hA_max ⟨cStar i, hc_mem, rfl⟩
      exact ⟨by linarith, hle_64.trans (hle_A.trans (le_max_left _ _))⟩
    have hN_le : |N (α (cStar i)
        (‖closedLoopOutput h yPred s‖ ^ 2 / closedLoopFunnel h cStar TStar s ^ 2))| ≤ N_max := by
      have h1 := hN_max' _ hα_bd
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    have hu_le : ‖closedLoopInput α N h cStar TStar yPred s‖ ≤ U_max := by
      rw [closedLoopInput_eq_of_mem_Ico α N hh cStar TStar yPred hs,
        funnelFeedback_apply_of_lt N (α (cStar i)) hτ_lt_T,
        ← closedLoopFunnel_eq_of_mem_Ico hh cStar TStar hs,
        ← closedLoopOutput_eq_of_mem_Ico hh yPred hs,
        norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hφ_pos, div_mul_eq_mul_div,
        mul_div_assoc]
      exact (mul_le_mul hN_le hratio_le (div_nonneg (norm_nonneg _) hφ_pos.le)
        (le_max_right _ _)).trans_eq (mul_comm _ _)
    have hy_mem : closedLoopOutput h yPred s ∈ closedBall (0 : StateVec m) ε := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have hu_mem :
        closedLoopInput α N h cStar TStar yPred s ∈ closedBall (0 : StateVec m) U_max := by
      rw [mem_closedBall, dist_zero_right]; exact hu_le
    exact (hF_max' (closedLoopOutput h yPred s, closedLoopInput α N h cStar TStar yPred s)
      ⟨hy_mem, hu_mem⟩).trans (le_max_left F_max' 0)
  have hdiff_bound : ∀ (i : ℕ) (a' b' : ℝ),
      samplingTime h i ≤ a' → a' ≤ b' → b' ≤ samplingTime h (i + 1) →
      (∀ s ∈ Ico a' b', (3 / 4 : ℝ) * ε < closedLoopFunnel h cStar TStar s ∧
        ‖closedLoopOutput h yPred s‖ ≤ (2 / 3 : ℝ) * ε) →
      ‖closedLoopOutput h yPred b' - closedLoopOutput h yPred a'‖ ≤ F_max * (b' - a') := by
    intro i a' b' ha_ge hab hb_le hcond
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · let u_i : ℝ → StateVec m := fun τ ↦
        funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ)
      have hsol_i := (isCaratheodorySolOn_iff.mp (isPredictedFunnelSol_iff.mp (hcl'.2.2.2.1 i)).1)
      have ha_τ : a' - samplingTime h i ∈ Icc 0 H := by
        rw [samplingTime_succ] at hb_le
        exact ⟨sub_nonneg.mpr ha_ge, (sub_le_iff_le_add'.mpr (hlt.le.trans hb_le)).trans hH⟩
      have hb_τ : b' - samplingTime h i ∈ Icc 0 H := by
        rw [samplingTime_succ] at hb_le
        exact ⟨sub_nonneg.mpr (ha_ge.trans hlt.le), (sub_le_iff_le_add'.mpr hb_le).trans hH⟩
      have hdiff_eq : closedLoopOutput h yPred b' - closedLoopOutput h yPred a' =
          ∫ s in a'..b', f (yPred i (s - samplingTime h i), u_i (s - samplingTime h i)) := by
        dsimp only [u_i]
        rw [closedLoopOutput_eq_of_mem_Icc hh hmatch ⟨ha_ge.trans hlt.le, hb_le⟩,
          closedLoopOutput_eq_of_mem_Icc hh hmatch ⟨ha_ge, hlt.le.trans hb_le⟩,
          hsol_i.2.2 (b' - samplingTime h i) hb_τ, hsol_i.2.2 (a' - samplingTime h i) ha_τ,
          add_sub_add_left_eq_sub,
          intervalIntegral.integral_interval_sub_left (hsol_i.2.1 _ hb_τ) (hsol_i.2.1 _ ha_τ),
          ← intervalIntegral.integral_comp_sub_right
            (fun τ ↦ f (yPred i τ,
              funnelFeedback N (α (cStar i)) (cStar i) (TStar i) τ (yPred i τ)))
            (samplingTime h i)]
      rw [hdiff_eq]
      have hae_ne : ∀ᵐ s : ℝ, s ≠ b' := compl_mem_ae_iff.mpr (measure_singleton b')
      have hnorm_ae : ∀ᵐ s : ℝ, s ∈ uIoc a' b' →
          ‖f (yPred i (s - samplingTime h i), u_i (s - samplingTime h i))‖ ≤ F_max := by
        filter_upwards [hae_ne] with s hs_ne hs_u
        rw [uIoc_of_le hlt.le] at hs_u
        have hs_Ico : s ∈ Ico a' b' := ⟨hs_u.1.le, lt_of_le_of_ne hs_u.2 hs_ne⟩
        have hs_seg : s ∈ Ico (samplingTime h i) (samplingTime h (i + 1)) :=
          ⟨ha_ge.trans hs_Ico.1, hs_Ico.2.trans_le hb_le⟩
        have hy_eq := (closedLoopOutput_eq_of_mem_Ico hh yPred hs_seg).symm
        have hu_eq : u_i (s - samplingTime h i) = closedLoopInput α N h cStar TStar yPred s := by
          dsimp only [u_i]
          exact (closedLoopInput_eq_of_mem_Ico α N hh cStar TStar yPred hs_seg).symm
        rw [hy_eq, hu_eq]
        exact hf_bound_on i s hs_seg (hcond s hs_Ico).1 (hcond s hs_Ico).2
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const_ae hnorm_ae
      rwa [abs_of_pos (sub_pos.mpr hlt)] at hint_le
  let M_len : ℝ := min (h / 4)
    (min (ε / (8 * max (V_hat 0 y₀) 1)) (ε / (6 * (F_max + 1))))
  have hM_len_pos : 0 < M_len := by
    refine lt_min (by linarith) (lt_min ?_ ?_)
    · exact div_pos hε_pos (mul_pos (by norm_num) (lt_max_of_lt_right one_pos))
    · exact div_pos hε_pos (mul_pos (by norm_num) (by linarith))
  let ε_c : ℝ := q * ε ^ 2 * M_len / 9
  have hε_c_pos : 0 < ε_c := by positivity
  have hratio_lt_M : 9 * ε_c / (q * ε ^ 2) ≤ M_len := by
    have hden : (q * ε ^ 2 : ℝ) ≠ 0 := (mul_pos hq_pos (sq_pos_of_pos hε_pos)).ne'
    dsimp only [ε_c]
    have heq : 9 * (q * ε ^ 2 * M_len / 9) / (q * ε ^ 2) = M_len := by
      field_simp [hden]
    rw [heq]
  let L : ℕ → ℝ := fun i ↦
    ∫ t in (samplingTime h i)..(samplingTime h (i + 1)),
      stageCost Q R (yPred i (t - samplingTime h i))
        (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
          (t - samplingTime h i) (yPred i (t - samplingTime h i)))
  have hL_nn : ∀ i : ℕ, 0 ≤ L i := fun i ↦
    intervalIntegral.integral_nonneg (by rw [samplingTime_succ]; linarith)
      fun _ _ ↦ stageCost_nonneg hQ_psd hR_psd _ _
  have htend_partial := (show Summable L from hsum).tendsto_sum_tsum_nat
  rw [Metric.tendsto_atTop] at htend_partial
  obtain ⟨K₀, hK₀⟩ := htend_partial ε_c hε_c_pos
  have htail : (∑' k : ℕ, L (K₀ + k)) < ε_c := by
    have hsplit : (∑ i ∈ Finset.range K₀, L i) + (∑' k : ℕ, L (K₀ + k)) = ∑' i : ℕ, L i := by
      simpa only [add_comm _ K₀] using (show Summable L from hsum).sum_add_tsum_nat_add K₀
    have htail_nn : 0 ≤ ∑' k : ℕ, L (K₀ + k) := tsum_nonneg fun k ↦ hL_nn (K₀ + k)
    have hK₀_dist := hK₀ K₀ le_rfl
    rw [Real.dist_eq, abs_sub_comm,
      show (∑' i : ℕ, L i) - ∑ i ∈ Finset.range K₀, L i = ∑' k : ℕ, L (K₀ + k) by linarith,
      abs_of_nonneg htail_nn] at hK₀_dist
    exact hK₀_dist
  obtain ⟨τ₀, hτ₀_ge, hτ₀_lt⟩ :=
    exists_norm_lt_third hf hQ_coerc hq_pos hR_psd hh hH hN hα hcl hε_pos hε_c_pos hsum htail
      le_rfl
  obtain ⟨t_ε, ht_ε_ge, ht_ε_gt⟩ := hε_ex τ₀
  have hτ₀_nn : 0 ≤ τ₀ := (samplingTime_nonneg hh.le K₀).trans hτ₀_ge
  have hcont_seg1 : ContinuousOn (fun t ↦ ‖closedLoopOutput h yPred t‖) (Icc τ₀ t_ε) :=
    (hcl_cont.mono (fun (_ : ℝ) (ht : _ ∈ Icc τ₀ t_ε) ↦ hτ₀_nn.trans ht.1)).norm
  obtain ⟨t₁, t₂, ht₁_ge, ht₁_lt_t₂, ht₂_le, ht₁_eq, ht₂_eq, hgt_lo1, hbd1⟩ :=
    crossing_up_subinterval ht_ε_ge (by linarith : ε / 3 < (2 / 3 : ℝ) * ε) hcont_seg1
      hτ₀_lt (by linarith)
  have ht₁₂_len : t₂ - t₁ < M_len :=
    (interval_tail_length_lt hf hQ_coerc hq_pos hR_psd hh hH hN hα hcl hε_pos hsum htail
      (hτ₀_ge.trans ht₁_ge) ht₁_lt_t₂.le fun s hs ↦ (hbd1 s hs).1).trans_le hratio_lt_M
  by_cases hcase1 : ∀ s ∈ Icc t₁ t₂, (3 / 4 : ℝ) * ε < closedLoopFunnel h cStar TStar s
  · have ht₁_nn : 0 ≤ t₁ := hτ₀_nn.trans ht₁_ge
    let i₁ := closedLoopIndex h t₁
    have hi₁_mem := mem_Ico_samplingTime_closedLoopIndex hh ht₁_nn
    have ht₂_lt_i₂ : t₂ < samplingTime h (i₁ + 2) := by
      have h1 : M_len ≤ h / 4 := min_le_left _ _
      have h2 : samplingTime h (i₁ + 2) = samplingTime h (i₁ + 1) + h :=
        samplingTime_succ h (i₁ + 1)
      linarith [hi₁_mem.2]
    rcases le_or_gt t₂ (samplingTime h (i₁ + 1)) with hle_seg | hgt_seg
    · have hnorm_diff := hdiff_bound i₁ t₁ t₂ hi₁_mem.1 ht₁_lt_t₂.le hle_seg
        fun s hs ↦ ⟨hcase1 s ⟨hs.1, hs.2.le⟩, (hbd1 s ⟨hs.1, hs.2.le⟩).2⟩
      have htri : (2 / 3 : ℝ) * ε - ε / 3 ≤
          ‖closedLoopOutput h yPred t₂ - closedLoopOutput h yPred t₁‖ := by
        rw [← ht₂_eq, ← ht₁_eq]
        exact norm_sub_norm_le _ _
      have hF_bd : M_len ≤ ε / (6 * (F_max + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmul_F : F_max * (t₂ - t₁) ≤ F_max * (ε / (6 * (F_max + 1))) :=
        mul_le_mul_of_nonneg_left (ht₁₂_len.le.trans hF_bd) hF_nn
      have hF_frac := mul_div_six_add_one_lt hF_nn hε_pos
      linarith
    · let t_mid := samplingTime h (i₁ + 1)
      have hseg_a := hdiff_bound i₁ t₁ t_mid hi₁_mem.1 hi₁_mem.2.le le_rfl fun s hs ↦
        ⟨hcase1 s ⟨hs.1, hs.2.le.trans hgt_seg.le⟩,
          (hbd1 s ⟨hs.1, hs.2.le.trans hgt_seg.le⟩).2⟩
      have hseg_b := hdiff_bound (i₁ + 1) t_mid t₂ le_rfl hgt_seg.le ht₂_lt_i₂.le fun s hs ↦
        ⟨hcase1 s ⟨hi₁_mem.2.le.trans hs.1, hs.2.le⟩,
          (hbd1 s ⟨hi₁_mem.2.le.trans hs.1, hs.2.le⟩).2⟩
      have htri_a : ‖closedLoopOutput h yPred t_mid‖ - ‖closedLoopOutput h yPred t₁‖ ≤
          ‖closedLoopOutput h yPred t_mid - closedLoopOutput h yPred t₁‖ :=
        norm_sub_norm_le _ _
      have htri_b : ‖closedLoopOutput h yPred t₂‖ - ‖closedLoopOutput h yPred t_mid‖ ≤
          ‖closedLoopOutput h yPred t₂ - closedLoopOutput h yPred t_mid‖ :=
        norm_sub_norm_le _ _
      have hsum_norms :
          (‖closedLoopOutput h yPred t_mid‖ - ‖closedLoopOutput h yPred t₁‖) +
            (‖closedLoopOutput h yPred t₂‖ - ‖closedLoopOutput h yPred t_mid‖) = ε / 3 := by
        rw [ht₁_eq, ht₂_eq]; ring
      have hF_bd : M_len ≤ ε / (6 * (F_max + 1)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hF_sum : F_max * (t_mid - t₁) + F_max * (t₂ - t_mid) = F_max * (t₂ - t₁) := by ring
      have hmul_F : F_max * (t₂ - t₁) ≤ F_max * (ε / (6 * (F_max + 1))) :=
        mul_le_mul_of_nonneg_left (ht₁₂_len.le.trans hF_bd) hF_nn
      have hF_lt : F_max * (ε / (6 * (F_max + 1))) < ε / 3 :=
        (mul_div_six_add_one_lt hF_nn hε_pos).trans (by linarith)
      linarith
  · push Not at hcase1
    obtain ⟨b', hb'_mem, hb'_le⟩ := hcase1
    have ht_ε_nn : 0 ≤ t_ε := hτ₀_nn.trans ht_ε_ge
    let iStar := closedLoopIndex h t_ε
    have hiStar_mem := mem_Ico_samplingTime_closedLoopIndex hh ht_ε_nn
    have hφ_t_ε : ε < closedLoopFunnel h cStar TStar t_ε := by
      have hct := (hcontain iStar t_ε (Ico_subset_Icc_self hiStar_mem)).1
      rw [← closedLoopOutput_eq_of_mem_Ico hh yPred hiStar_mem,
        ← closedLoopFunnel_eq_of_mem_Ico hh cStar TStar hiStar_mem] at hct
      have hpos_max : 0 < max 0 (closedLoopFunnel h cStar TStar t_ε) := lt_of_lt_of_le hε_pos
        (ht_ε_gt.le.trans hct)
      have hmax_eq : max 0 (closedLoopFunnel h cStar TStar t_ε) =
          closedLoopFunnel h cStar TStar t_ε :=
        max_eq_right (by
          by_contra hle; push Not at hle; rw [max_eq_left hle.le] at hpos_max; linarith)
      rw [← hmax_eq]
      exact ht_ε_gt.trans_le hct
    have hb'_nn : 0 ≤ b' := hτ₀_nn.trans (ht₁_ge.trans hb'_mem.1)
    let j_b := closedLoopIndex h b'
    have hj_b_mem := mem_Ico_samplingTime_closedLoopIndex hh hb'_nn
    have hj_lt_iStar : j_b < iStar := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with hEq | hgt
      · have hb'_le_t_ε : b' ≤ t_ε := hb'_mem.2.trans ht₂_le
        have hb'_mem_i : b' ∈ Ico (samplingTime h iStar) (samplingTime h (iStar + 1)) := by
          simpa only [hEq] using hj_b_mem
        have hc_pos := (hc_bdd iStar).1
        have hφ_anti : closedLoopFunnel h cStar TStar t_ε ≤ closedLoopFunnel h cStar TStar b' := by
          rw [closedLoopFunnel_eq_of_mem_Ico hh cStar TStar hiStar_mem,
            closedLoopFunnel_eq_of_mem_Ico hh cStar TStar hb'_mem_i,
            funnelBoundary_apply, funnelBoundary_apply]
          exact mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
        linarith
      · have ht_ε_lt_b' : t_ε < b' := by
          have h1 : samplingTime h (iStar + 1) ≤ samplingTime h j_b := by
            rw [samplingTime_apply, samplingTime_apply]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh.le
          exact hiStar_mem.2.trans_le (h1.trans hj_b_mem.1)
        linarith [hb'_mem.2.trans ht₂_le]
    have hb'_lt_iStar : b' < samplingTime h iStar := by
      have h1 : samplingTime h (j_b + 1) ≤ samplingTime h iStar := by
        rw [samplingTime_apply, samplingTime_apply]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj_lt_iStar) hh.le
      exact hj_b_mem.2.trans_le h1
    have ht₁_lt_iStar : t₁ < samplingTime h iStar := hb'_mem.1.trans_lt hb'_lt_iStar
    obtain ⟨τ₁, hτ₁_ge, hτ₁_lt⟩ :=
      exists_norm_lt_third hf hQ_coerc hq_pos hR_psd hh hH hN hα hcl hε_pos hε_c_pos hsum htail
        (hτ₀_ge.trans (ht₁_ge.trans (ht₁_lt_iStar.le.trans hiStar_mem.1)))
    have hcont_seg2 : ContinuousOn (fun t ↦ ‖closedLoopOutput h yPred t‖) (Icc t_ε τ₁) :=
      (hcl_cont.mono (fun (_ : ℝ) (ht : _ ∈ Icc t_ε τ₁) ↦ ht_ε_nn.trans ht.1)).norm
    obtain ⟨tHat2, tHat1, htHat2_ge, htHat2_lt_tHat1, htHat1_le, htHat2_eq, htHat1_eq,
        hge_lo2, hbd2⟩ :=
      crossing_down_subinterval hτ₁_ge (by linarith : ε / 3 < (2 / 3 : ℝ) * ε) hcont_seg2
        (by linarith) hτ₁_lt
    have hiStar_le_tHat1 : samplingTime h iStar ≤ tHat1 :=
      hiStar_mem.1.trans (htHat2_ge.trans htHat2_lt_tHat1.le)
    have hge_lo_all :
        ∀ s ∈ Icc (samplingTime h iStar) tHat1, ε / 3 ≤ ‖closedLoopOutput h yPred s‖ := by
      intro s hs
      rcases le_or_gt s t_ε with hle | hgt
      · exact (hgt_lo1 s ⟨ht₁_lt_iStar.trans_le hs.1, hle⟩).le
      · exact hge_lo2 s ⟨hgt.le, hs.2⟩
    have hiStar_tHat1_len : tHat1 - samplingTime h iStar < M_len :=
      (interval_tail_length_lt hf hQ_coerc hq_pos hR_psd hh hH hN hα hcl hε_pos hsum htail
        (hτ₀_ge.trans (ht₁_ge.trans ht₁_lt_iStar.le)) hiStar_le_tHat1 hge_lo_all).trans_le
        hratio_lt_M
    have htHat1_lt_succ : tHat1 < samplingTime h (iStar + 1) := by
      have h1 : M_len ≤ h / 4 := min_le_left _ _
      rw [samplingTime_succ]
      linarith
    have hφ_hat : ∀ s ∈ Ico tHat2 tHat1, (3 / 4 : ℝ) * ε < closedLoopFunnel h cStar TStar s := by
      intro s hs
      have hs_seg : s ∈ Ico (samplingTime h iStar) (samplingTime h (iStar + 1)) :=
        ⟨hiStar_mem.1.trans (htHat2_ge.trans hs.1), hs.2.trans htHat1_lt_succ⟩
      have hφ_s : closedLoopFunnel h cStar TStar s =
          closedLoopFunnel h cStar TStar t_ε - cStar iStar * (s - t_ε) := by
        rw [closedLoopFunnel_eq_of_mem_Ico hh cStar TStar hs_seg,
          closedLoopFunnel_eq_of_mem_Ico hh cStar TStar hiStar_mem,
          funnelBoundary_apply, funnelBoundary_apply]
        ring
      have hs_sub_lt : s - t_ε ≤ tHat1 - samplingTime h iStar := by
        linarith [hiStar_mem.1, hs.2]
      have hM_V : M_len ≤ ε / (8 * max (V_hat 0 y₀) 1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have hc_bd : cStar iStar * (s - t_ε) ≤ ε / 8 := by
        have hpos_c := (hc_bdd iStar).1
        have hs_nn : 0 ≤ s - t_ε := sub_nonneg.mpr (htHat2_ge.trans hs.1)
        have h1 : cStar iStar * (s - t_ε) ≤
            max (V_hat 0 y₀) 1 * (tHat1 - samplingTime h iStar) :=
          mul_le_mul ((hc_bdd iStar).2.trans (le_max_left _ _)) hs_sub_lt hs_nn
            (le_max_of_le_right one_pos.le)
        have h2 : max (V_hat 0 y₀) 1 * (tHat1 - samplingTime h iStar) ≤
            max (V_hat 0 y₀) 1 * (ε / (8 * max (V_hat 0 y₀) 1)) :=
          mul_le_mul_of_nonneg_left (hiStar_tHat1_len.le.trans hM_V)
            (le_max_of_le_right one_pos.le)
        have hV_ne : max (V_hat 0 y₀) 1 ≠ 0 := (lt_max_of_lt_right one_pos).ne'
        have h3 : max (V_hat 0 y₀) 1 * (ε / (8 * max (V_hat 0 y₀) 1)) = ε / 8 := by
          field_simp [hV_ne]
        linarith
      linarith
    have hnorm_diff := hdiff_bound iStar tHat2 tHat1 (hiStar_mem.1.trans htHat2_ge)
      htHat2_lt_tHat1.le htHat1_lt_succ.le fun s hs ↦ ⟨hφ_hat s hs, (hbd2 s ⟨hs.1, hs.2.le⟩).2⟩
    have htri : (2 / 3 : ℝ) * ε - ε / 3 ≤
        ‖closedLoopOutput h yPred tHat1 - closedLoopOutput h yPred tHat2‖ := by
      rw [← htHat2_eq, ← htHat1_eq, norm_sub_rev]
      exact norm_sub_norm_le _ _
    have hF_bd : M_len ≤ ε / (6 * (F_max + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have htHat_len : tHat1 - tHat2 < M_len := by
      have : tHat1 - tHat2 ≤ tHat1 - samplingTime h iStar := by linarith [hiStar_mem.1, htHat2_ge]
      exact this.trans_lt hiStar_tHat1_len
    have hmul_F : F_max * (tHat1 - tHat2) ≤ F_max * (ε / (6 * (F_max + 1))) :=
      mul_le_mul_of_nonneg_left (htHat_len.le.trans hF_bd) hF_nn
    have hF_frac := mul_div_six_add_one_lt hF_nn hε_pos
    linarith

end Theorem8Convergence

section NumericalExample

/-- Nonlinear 2-dimensional control system from the Section 5 numerical example (`eq:ExampleSys`):
`ẏ₁ = y₁² + y₁ - u₁`, `ẏ₂ = y₂² + y₁ - u₂`. -/
def exampleSystem (zu : StateVec 2 × StateVec 2) : StateVec 2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then zu.1 0 ^ 2 + zu.1 0 - zu.2 0 else zu.1 1 ^ 2 + zu.1 0 - zu.2 1

theorem exampleSystem_def :
    exampleSystem = fun zu : StateVec 2 × StateVec 2 ↦
      WithLp.toLp 2 fun i : Fin 2 ↦
        if i = 0 then zu.1 0 ^ 2 + zu.1 0 - zu.2 0 else zu.1 1 ^ 2 + zu.1 0 - zu.2 1 := by
  rfl

@[simp]
theorem exampleSystem_apply (zu : StateVec 2 × StateVec 2) (i : Fin 2) :
    exampleSystem zu i =
      if i = 0 then zu.1 0 ^ 2 + zu.1 0 - zu.2 0 else zu.1 1 ^ 2 + zu.1 0 - zu.2 1 := by
  rfl

/-- Initial state `y(0) = (3, -3)ᵀ` for the Section 5 numerical example (`eq:ExampleSys`). -/
def exampleInit : StateVec 2 := WithLp.toLp 2 ![3, -3]

theorem exampleInit_def : exampleInit = WithLp.toLp 2 ![3, -3] := by rfl

@[simp]
theorem exampleInit_apply (i : Fin 2) : exampleInit i = ![3, -3] i := by rfl

/-- Positive definite state-weight matrix `Q = I₂` from Section 5. -/
def exampleQ : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem exampleQ_def : exampleQ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Positive semi-definite input-weight matrix `R = 0.2 · I₂` from Section 5. -/
noncomputable def exampleR : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • 1

theorem exampleR_def : exampleR = (1 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- `exampleQ = I₂` is symmetric. -/
theorem exampleQ_isSymm : exampleQ.IsSymm := by
  rw [exampleQ_def]
  exact Matrix.isSymm_one

/-- `exampleQ = I₂` is positive definite. -/
theorem exampleQ_posDef : exampleQ.PosDef := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [exampleQ_def]
  exact Matrix.PosDef.one

/-- `exampleR = 0.2 · I₂` is symmetric. -/
theorem exampleR_isSymm : exampleR.IsSymm := by
  rw [exampleR_def]
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- `exampleR = 0.2 · I₂` is positive semi-definite. -/
theorem exampleR_posSemidef : exampleR.PosSemidef := by
  let _ : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  rw [exampleR_def]
  exact Matrix.PosDef.one.posSemidef.smul (by norm_num)

private lemma continuous_exampleSystem : Continuous exampleSystem := by
  rw [exampleSystem_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  have hc0 : Continuous (fun zu : StateVec 2 × StateVec 2 ↦ zu.1 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_fst
  have hc1 : Continuous (fun zu : StateVec 2 × StateVec 2 ↦ zu.1 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_fst
  have hd0 : Continuous (fun zu : StateVec 2 × StateVec 2 ↦ zu.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
  have hd1 : Continuous (fun zu : StateVec 2 × StateVec 2 ↦ zu.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd
  fin_cases i
  · exact ((hc0.pow 2).add hc0).sub hd0
  · exact ((hc1.pow 2).add hc0).sub hd1

/-- `exampleSystem` belongs to system class `𝒮` (Definition 2). -/
theorem inSystemClassS_exampleSystem : InSystemClassS exampleSystem := by
  rw [inSystemClassS_iff, highGainProperty_iff]
  refine ⟨⟨continuous_exampleSystem, ?_⟩, ?_⟩
  · refine ⟨1 / 2, by norm_num, by norm_num, fun K hK M ↦ ?_⟩
    let g : StateVec 2 → StateVec 2 := fun z ↦ exampleSystem (z, 0)
    have hg_cont : Continuous g :=
      continuous_exampleSystem.comp (continuous_id.prodMk continuous_const)
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, _, hz₀_max⟩ := hK.exists_isMaxOn hKne hg_cont.continuousOn.norm
      let C_g : ℝ := max ‖g z₀‖ 0
      have hCg_bd : ∀ z ∈ K, ‖g z‖ ≤ C_g := fun z hz ↦ (hz₀_max hz).trans (le_max_left _ _)
      let s : ℝ := 4 * max (M + C_g) 0
      refine ⟨s, fun z hz v hv_lo hv_hi ↦ ?_⟩
      have hsplit : exampleSystem (z, -(s • v)) = g z + s • v := by
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> simp [g, exampleSystem_apply]
      rw [hsplit, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hvg : -C_g ≤ inner ℝ v (g z) := by
        have h1 : |inner ℝ v (g z)| ≤ ‖v‖ * ‖g z‖ := abs_real_inner_le_norm v (g z)
        have h2 : ‖v‖ * ‖g z‖ ≤ 1 * C_g :=
          mul_le_mul hv_hi (hCg_bd z hz) (norm_nonneg _) zero_le_one
        linarith [(abs_le.mp (h1.trans h2)).1]
      have hs_nn : 0 ≤ s := by dsimp only [s]; positivity
      have hv_sq : (1 / 4 : ℝ) ≤ ‖v‖ ^ 2 := by nlinarith
      have hsv : M + C_g ≤ s * ‖v‖ ^ 2 := by
        calc M + C_g
          _ ≤ max (M + C_g) 0 := le_max_left _ _
          _ = s * (1 / 4) := by dsimp only [s]; ring
          _ ≤ s * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hv_sq hs_nn
      linarith
    · rw [not_nonempty_iff_eq_empty] at hKne
      exact ⟨0, fun z hz ↦ False.elim (by rw [hKne] at hz; exact hz)⟩
  · refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp

/-- `exampleSystem` has unique zero continuation under zero control `u ≡ 0`. -/
theorem uniqueZeroContinuation_exampleSystem : UniqueZeroContinuation exampleSystem := by
  rw [uniqueZeroContinuation_iff]
  intro a b y hab hsol hya t ht
  rw [isCaratheodorySolOn_iff] at hsol
  let g : StateVec 2 → StateVec 2 := fun z ↦ exampleSystem (z, 0)
  have hg_cont : Continuous g :=
    continuous_exampleSystem.comp (continuous_id.prodMk continuous_const)
  have hIcc_ne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hsol.1.norm
  let R : ℝ := max ‖y t₀‖ 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hy_mem : ∀ s ∈ Icc a b, y s ∈ closedBall (0 : StateVec 2) R := fun s hs ↦ by
    rw [mem_closedBall, dist_zero_right]
    exact (ht₀_max hs).trans (le_max_left _ _)
  let K₀ : ℝ≥0 := ⟨2 * (2 * R + 1), by positivity⟩
  have hlip : LipschitzOnWith K₀ g (closedBall (0 : StateVec 2) R) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx z hz
    rw [mem_closedBall, dist_zero_right] at hx hz
    have hx0 : |x 0| ≤ R := (PiLp.norm_apply_le x 0).trans hx
    have hx1 : |x 1| ≤ R := (PiLp.norm_apply_le x 1).trans hx
    have hz0 : |z 0| ≤ R := (PiLp.norm_apply_le z 0).trans hz
    have hz1 : |z 1| ≤ R := (PiLp.norm_apply_le z 1).trans hz
    have hd0 : |x 0 - z 0| ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) 0
    have hd1 : |x 1 - z 1| ≤ ‖x - z‖ := PiLp.norm_apply_le (x - z) 1
    have hcomp0 : |(g x - g z).ofLp 0| ≤ (2 * R + 1) * ‖x - z‖ := by
      have heq : (g x - g z).ofLp 0 = (x 0 + z 0 + 1) * (x 0 - z 0) := by
        simp [g, exampleSystem_apply]; ring
      rw [heq, abs_mul]
      have hcoef : |x 0 + z 0 + 1| ≤ 2 * R + 1 := by
        calc |x 0 + z 0 + 1|
          _ ≤ |x 0 + z 0| + |1| := abs_add_le _ _
          _ ≤ |x 0| + |z 0| + 1 := by
              rw [abs_one]
              linarith [abs_add_le (x 0) (z 0)]
          _ ≤ R + R + 1 := by linarith
          _ = 2 * R + 1 := by ring
      exact mul_le_mul hcoef hd0 (abs_nonneg _) (by positivity)
    have hcomp1 : |(g x - g z).ofLp 1| ≤ (2 * R + 1) * ‖x - z‖ := by
      have heq : (g x - g z).ofLp 1 = (x 1 + z 1) * (x 1 - z 1) + (x 0 - z 0) := by
        simp [g, exampleSystem_apply]; ring
      rw [heq]
      have hcoef : |x 1 + z 1| ≤ 2 * R := by
        calc |x 1 + z 1|
          _ ≤ |x 1| + |z 1| := abs_add_le _ _
          _ ≤ R + R := add_le_add hx1 hz1
          _ = 2 * R := by ring
      calc |(x 1 + z 1) * (x 1 - z 1) + (x 0 - z 0)|
        _ ≤ |(x 1 + z 1) * (x 1 - z 1)| + |x 0 - z 0| := abs_add_le _ _
        _ = |x 1 + z 1| * |x 1 - z 1| + |x 0 - z 0| := by rw [abs_mul]
        _ ≤ (2 * R) * ‖x - z‖ + ‖x - z‖ :=
            add_le_add (mul_le_mul hcoef hd1 (abs_nonneg _) (by positivity)) hd0
        _ = (2 * R + 1) * ‖x - z‖ := by ring
    have hsq : ‖g x - g z‖ ^ 2 ≤ ((K₀ : ℝ) * ‖x - z‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖(g x - g z).ofLp 0‖ ^ 2 ≤ ((2 * R + 1) * ‖x - z‖) ^ 2 := by
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((g x - g z).ofLp 0)]) hcomp0
      have h1 : ‖(g x - g z).ofLp 1‖ ^ 2 ≤ ((2 * R + 1) * ‖x - z‖) ^ 2 := by
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((g x - g z).ofLp 1)]) hcomp1
      calc ‖(g x - g z).ofLp 0‖ ^ 2 + ‖(g x - g z).ofLp 1‖ ^ 2
        _ ≤ ((2 * R + 1) * ‖x - z‖) ^ 2 + ((2 * R + 1) * ‖x - z‖) ^ 2 := add_le_add h0 h1
        _ ≤ (2 * (2 * R + 1) * ‖x - z‖) ^ 2 := by nlinarith
        _ = ((K₀ : ℝ) * ‖x - z‖) ^ 2 := rfl
    exact le_of_sq_le_sq hsq (by positivity)
  have h1Lip : ODE.IsOneSidedLipschitzOn g (K₀ : ℝ) (closedBall (0 : StateVec 2) R) :=
    hlip.isOneSidedLipschitzOn
  have hy_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt y (g (y s)) (Ici s) s := by
    intro s hs
    have hIoo_mem : Ioo s b ∈ 𝓝[Ioi s] s := Ioo_mem_nhdsGT hs.2
    have hIoo_sub : Ioo s b ⊆ Icc a b := fun u hu ↦ ⟨hs.1.trans hu.1.le, hu.2.le⟩
    have hgy_cont : ContinuousOn (fun u ↦ g (y u)) (Icc a b) :=
      hg_cont.comp_continuousOn hsol.1
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ g (y u)) (𝓝[Ioi s] s) volume :=
      ⟨Ioo s b, hIoo_mem, (hgy_cont.mono hIoo_sub).aestronglyMeasurable measurableSet_Ioo⟩
    have hcont_at : ContinuousWithinAt (fun u ↦ g (y u)) (Ioi s) s :=
      ((hgy_cont s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (mem_of_superset hIoo_mem hIoo_sub))
    have hftc : HasDerivWithinAt (fun u ↦ ∫ τ in a..u, g (y τ)) (g (y s)) (Ici s) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (hsol.2.1 s (Ico_subset_Icc_self hs)) hmeas hcont_at
    have hF_deriv : HasDerivWithinAt (fun u ↦ y a + ∫ τ in a..u, g (y τ)) (g (y s)) (Ici s) s :=
      hftc.const_add (y a)
    have hIco_mem : Ico s b ∈ 𝓝[Ici s] s :=
      mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hs.2, fun u hu ↦ ⟨hu.2, hu.1⟩⟩
    have hIco_sub : Ico s b ⊆ Icc a b := fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.le⟩
    refine hF_deriv.congr_of_eventuallyEq ?_ (hsol.2.2 s (Ico_subset_Icc_self hs))
    filter_upwards [mem_of_superset hIco_mem hIco_sub] with u hu
    exact hsol.2.2 u hu
  have hg0 : g 0 = 0 := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [g, exampleSystem_apply]
  have heq_on := ODE.solution_unique_of_isOneSidedLipschitzOn
    (v := fun _ ↦ g) (s := fun _ ↦ closedBall (0 : StateVec 2) R)
    (fun _ _ ↦ h1Lip) hsol.1 hy_deriv (fun s hs ↦ hy_mem s (Ico_subset_Icc_self hs))
    continuousOn_const (fun s _ ↦ by simpa only [hg0] using hasDerivWithinAt_const s (Ici s) 0)
    (fun _ _ ↦ mem_closedBall_self hR_nn) (by simpa using hya)
  exact heq_on ht

/-- **Section 5 Joint Instantiation (`eq:ExampleSys`)**:
Jointly instantiates Theorem 5 (initial and recursive feasibility, eq. `(11)` funnel containment,
and universal maximal-solution containment via `UniqueZeroContinuation`), Lemma 6 (summable
closed-loop stage costs), Corollary 7 (bounded slope parameters `{c_i^*}`), and Theorem 8
(asymptotic convergence `lim_{t → ∞} y^{cl}(t) = 0`) on the Section 5 system with
`Q = I₂`, `R = 0.2 · I₂`, `ψ ≡ ∞` (`none`), `h = 1/4`, `n = 20` (`H = 5`),
`α_c(s) = 2c/(1 - s)`, `N(s) = s cos s` (admissible per eq. `(4)`), and
`V̂_H(t, y) = V_H(t, y) + 1`. -/
theorem exampleSystem_mpfc_converges :
    let α : ℝ → ℝ → ℝ := fun c s ↦ 2 * c / (1 - s)
    let N : ℝ → ℝ := fun s ↦ s * Real.cos s
    let V_hat : ℝ → StateVec 2 → ℝ := fun t y ↦
      mpfcValueFunction none exampleQ exampleR exampleSystem α N 5 t y + 1
    ∃ cStar TStar : ℕ → ℝ, ∃ yPred : ℕ → ℝ → StateVec 2,
      IsMPFCClosedLoop exampleSystem none exampleQ exampleR α N
        (1 / 4) 5 exampleInit V_hat cStar TStar yPred ∧
      (∀ i : ℕ, ∀ t ∈ Icc (samplingTime (1 / 4) i) (samplingTime (1 / 4) (i + 1)),
        ‖yPred i (t - samplingTime (1 / 4) i)‖ ≤
          max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime (1 / 4) i))) ∧
      (∀ i : ℕ, ∀ y_i : ℝ → StateVec 2,
        IsCaratheodorySolOn exampleSystem
          (fun t ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
            (t - samplingTime (1 / 4) i) (y_i t))
          (samplingTime (1 / 4) i) (samplingTime (1 / 4) (i + 1)) y_i →
        y_i (samplingTime (1 / 4) i) = yPred i 0 →
        ∀ t ∈ Icc (samplingTime (1 / 4) i) (samplingTime (1 / 4) (i + 1)),
          ‖y_i t‖ ≤ max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime (1 / 4) i))) ∧
      Summable (fun i : ℕ ↦
        ∫ t in (samplingTime (1 / 4) i)..(samplingTime (1 / 4) (i + 1)),
          stageCost exampleQ exampleR (yPred i (t - samplingTime (1 / 4) i))
            (funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
              (t - samplingTime (1 / 4) i) (yPred i (t - samplingTime (1 / 4) i)))) ∧
      BddBelow (range cStar) ∧ BddAbove (range cStar) ∧
      (∀ i : ℕ, 0 < cStar i ∧ cStar i ≤ V_hat 0 exampleInit) ∧
      Tendsto (closedLoopOutput (1 / 4) yPred) atTop (𝓝 0) := by
  intro α N V_hat
  have hf := inSystemClassS_exampleSystem
  have hQ_psd : exampleQ.PosSemidef := exampleQ_posDef.posSemidef
  have hR_psd := exampleR_posSemidef
  have hψ : IsValidOuterFunnel none := isValidOuterFunnel_none
  have hh : (0 : ℝ) < 1 / 4 := by norm_num
  have hH : (1 / 4 : ℝ) ≤ 5 := by norm_num
  have hH_eq : (5 : ℝ) = ((20 : ℕ) : ℝ) * (1 / 4 : ℝ) := by norm_num
  have hN := isAdmissibleNussbaum_mul_cos
  have hα : ∀ c > 0, IsAdmissibleAlpha c (α c) := fun _ hc ↦ isAdmissibleAlpha_standard hc
  have hV_hat : ∀ (t : ℝ) (y : StateVec 2), 0 ≤ t → OuterFunnel.Lt none ‖y‖ t →
      mpfcValueFunction none exampleQ exampleR exampleSystem α N 5 t y < V_hat t y :=
    fun t y _ _ ↦ lt_add_one _
  obtain ⟨cStar, TStar, yPred, hcl, hcontain⟩ := mpfc_exists_closedLoop hf hψ hQ_psd hR_psd
    hh hH hN hα (OuterFunnel.lt_none ‖exampleInit‖ 0) hV_hat
  have huniq := uniqueZeroContinuation_exampleSystem
  have hmax : ∀ i : ℕ, ∀ y_i : ℝ → StateVec 2,
      IsCaratheodorySolOn exampleSystem
        (fun t ↦ funnelFeedback N (α (cStar i)) (cStar i) (TStar i)
          (t - samplingTime (1 / 4) i) (y_i t))
        (samplingTime (1 / 4) i) (samplingTime (1 / 4) (i + 1)) y_i →
      y_i (samplingTime (1 / 4) i) = yPred i 0 →
      ∀ t ∈ Icc (samplingTime (1 / 4) i) (samplingTime (1 / 4) (i + 1)),
        ‖y_i t‖ ≤ max 0 (funnelBoundary (cStar i) (TStar i) (t - samplingTime (1 / 4) i)) :=
    fun i y_i hsol hinit t ht ↦
      (mpfc_everyMaximalSol_contained_of_uniqueZero hf huniq hψ hh hN hα hcl i hsol hinit t
        ht).1
  obtain ⟨hsum, _⟩ := mpfc_boundedCosts hf hQ_psd hR_psd hh hH hN hα hcl
  obtain ⟨hbdd_lo, hbdd_hi, hc_bd⟩ := mpfc_parametersBounded hf hQ_psd hR_psd hh hH hN hα hcl
  have hcl' : IsMPFCClosedLoop exampleSystem none exampleQ exampleR α N
      (1 / 4) (((20 : ℕ) : ℝ) * (1 / 4)) exampleInit V_hat cStar TStar yPred := by
    simpa only [← hH_eq] using hcl
  have htend := mpfc_asymptotic_convergence hf hψ exampleQ_posDef
    hR_psd hh (by norm_num : 2 ≤ 20) hN hα isLocallyBoundedAlpha_standard hcl'
  exact ⟨cStar, TStar, yPred, hcl, fun i t ht ↦ (hcontain i t ht).1, hmax, hsum,
    hbdd_lo, hbdd_hi, hc_bd, htend⟩

end NumericalExample

end

end Papers.arxiv_2505_20090
