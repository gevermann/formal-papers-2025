module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.Basic
public import Papers.arxiv_2503_02473.HazardCondition
public import Papers.arxiv_2503_02473.WinnerLaw
public import Papers.arxiv_2503_02473.WinnerProcess
public import Papers.arxiv_2503_02473.WinnerTheorem

import Mathlib.Topology.Order.IntermediateValue

/-!
# Unconditional Theorem 5 and General Monotone-$r$ Reduction

This module completes the main limit theorems of Davydov–Rotar (`arXiv:2503.02473`):

1. **Unconditional Theorem 5 (`\label{th3}`, `main.tex:471-481`)**: discharges the continuity and
   limiting-law hypotheses of `tendsto_argmax_of_conditionH1_conditionH3_of_law` via
   `ae_continuousAt_argmaxFunctional_poissonPointProcessLaw` and Proposition 4
   (`law_argmaxFunctional_eq`), proving weak convergence of both rescaled and unscaled discrete
   argmaxima (`tendsto_argmax_rescaled_of_conditionH1_conditionH3`,
   `tendsto_argmax_of_conditionH1_conditionH3`, `tendsto_argmaxReal_of_conditionH1_conditionH3`).
2. **General monotone-$r$ reduction (`main.tex:416-430`)**: extends Theorem 5 to any hazard shape
   $r$ satisfying `ConditionH3` by reducing to $r(y) = y^{-1}$ via $g(x) = r(x)^{-1}$
   (`tendsto_argmaxReal_of_conditionH1_conditionH3_general`,
   `tendsto_argmax_of_conditionH1_conditionH3_general`), and records the corresponding Corollary 3
   limits for maxima and ladder processes under $\mathbf{H_1}$ and $\mathbf{H_3}$.

## Main declarations

- `Papers.«arxiv-2503.02473».argmaxFinIdxReal`, `Papers.«arxiv-2503.02473».argmaxFinReal`,
  `Papers.«arxiv-2503.02473».argmaxFin_toRPlus_eq_argmaxFinReal`,
  `Papers.«arxiv-2503.02473».argmaxFinReal_comp_strictMonoOn`.
- `Papers.«arxiv-2503.02473».tendsto_argmax_rescaled_of_conditionH1_conditionH3`,
  `Papers.«arxiv-2503.02473».tendsto_argmax_of_conditionH1_conditionH3`,
  `Papers.«arxiv-2503.02473».tendsto_argmaxReal_of_conditionH1_conditionH3`.
- `Papers.«arxiv-2503.02473».tendsto_argmaxReal_of_conditionH1_conditionH3_general`,
  `Papers.«arxiv-2503.02473».tendsto_argmax_of_conditionH1_conditionH3_general`,
  `Papers.«arxiv-2503.02473».tendsto_maxFin_of_conditionH1_conditionH3`,
  `Papers.«arxiv-2503.02473».tendsto_ladder_of_conditionH1_conditionH3`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. Unconditional Theorem 5 (`\label{th3}`) for $r(x) = x^{-\alpha}$ -/

section UnconditionalTheorem4

/-- **First index in `Fin n` attaining the maximum of a real vector `x : Fin n → ℝ`** (`0 < n`). -/
@[expose] def argmaxFinIdxReal {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : Fin n :=
  let m : ℝ := (Finset.univ.image x).max' (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)
  (Finset.univ.filter fun j : Fin n ↦ x j = m).min' (by
    have hmem : m ∈ Finset.univ.image x := Finset.max'_mem _ _
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

/-- **Grid-normalized argmax $\mathrm{argmax}_{j \le n} \{x_j\} \in [0, 1]$** for a real vector
`x : Fin n → ℝ` (`0 < n`). -/
@[expose] def argmaxFinReal {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : I :=
  gridPoint n (argmaxFinIdxReal hn x)

theorem argmaxFinReal_def {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    argmaxFinReal hn x = gridPoint n (argmaxFinIdxReal hn x) := rfl

private lemma toRPlus_le_toRPlus_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    toRPlus a ≤ toRPlus b ↔ a ≤ b := by
  rw [toRPlus_of_pos ha, toRPlus_of_pos hb, RPlus.ofReal_le_ofReal_iff ha hb]

private lemma argmaxFinIdx_toRPlus_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, 0 < x j) :
    argmaxFinIdx hn (fun j ↦ toRPlus (x j)) = argmaxFinIdxReal hn x := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    toRPlus (x j) = maxFin hn (fun j ↦ toRPlus (x j))
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    x j = (Finset.univ.image x).max' (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)
  have hST : S = T := by
    ext j
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmax_iff (k : Fin n) :
        toRPlus (x k) = maxFin hn (fun i ↦ toRPlus (x i)) ↔
          x k = (Finset.univ.image x).max'
            (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _) := by
      constructor
      · intro hk
        apply le_antisymm
        · exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        · rw [Finset.max'_le_iff]
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
          rw [← toRPlus_le_toRPlus_iff (hx i) (hx k), hk]
          exact le_maxFin hn (fun i ↦ toRPlus (x i)) i
      · intro hk
        apply le_antisymm (le_maxFin hn (fun i ↦ toRPlus (x i)) k)
        rw [maxFin_le_iff]
        intro i
        rw [toRPlus_le_toRPlus_iff (hx i) (hx k), hk]
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact hmax_iff j
  change S.min' _ = T.min' _
  congr 1

theorem argmaxFin_toRPlus_eq_argmaxFinReal {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, 0 < x j) :
    argmaxFin hn (fun j ↦ toRPlus (x j)) = argmaxFinReal hn x := by
  rw [argmaxFin_def, argmaxFinReal_def, argmaxFinIdx_toRPlus_eq hn hx]

private lemma argmaxFinIdxReal_comp_strictMonoOn {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.Ioi 0)) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ j : Fin n, 0 < x j) :
    argmaxFinIdxReal hn (fun j ↦ g (x j)) = argmaxFinIdxReal hn x := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    g (x j) = (Finset.univ.image (fun j ↦ g (x j))).max'
      (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)
  let T : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
    x j = (Finset.univ.image x).max' (Finset.Nonempty.image ⟨⟨0, hn⟩, Finset.mem_univ _⟩ _)
  have hST : S = T := by
    ext j
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      apply le_antisymm
      · exact Finset.le_max' (Finset.univ.image x) (x j)
          (Finset.mem_image_of_mem x (Finset.mem_univ j))
      · rw [Finset.max'_le_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        rw [← hg.le_iff_le (hx i) (hx j), hj]
        exact Finset.le_max' (Finset.univ.image (fun k ↦ g (x k))) (g (x i))
          (Finset.mem_image_of_mem (fun k ↦ g (x k)) (Finset.mem_univ i))
    · intro hj
      apply le_antisymm
      · exact Finset.le_max' (Finset.univ.image (fun k ↦ g (x k))) (g (x j))
          (Finset.mem_image_of_mem (fun k ↦ g (x k)) (Finset.mem_univ j))
      · rw [Finset.max'_le_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        rw [hg.le_iff_le (hx i) (hx j), hj]
        exact Finset.le_max' (Finset.univ.image x) (x i)
          (Finset.mem_image_of_mem x (Finset.mem_univ i))
  change S.min' _ = T.min' _
  congr 1

theorem argmaxFinReal_comp_strictMonoOn {g : ℝ → ℝ} (hg : StrictMonoOn g (Set.Ioi 0))
    {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : ∀ j : Fin n, 0 < x j) :
    argmaxFinReal hn (fun j ↦ g (x j)) = argmaxFinReal hn x := by
  rw [argmaxFinReal_def, argmaxFinReal_def, argmaxFinIdxReal_comp_strictMonoOn hg hn hx]

private lemma argmaxFin_rescaled_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (α : ℝ) {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂P, argmaxFin hn (fun j ↦ rescaledRPlusSeq X c α n j ω) =
      argmaxFin hn (fun j ↦ toRPlus (X j.1 ω)) := by
  have hd_pos : 0 < rowSum (arrayWeights c) n := rowSum_pos (arrayWeights_pos hc) hn
  have hs_pos : 0 < (rowSum (arrayWeights c) n) ^ (-(1 / α)) := Real.rpow_pos_of_pos hd_pos _
  have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, 0 < X j.1 ω := by
    rw [ae_all_iff]
    intro j
    exact ae_pos_of_conditionH3 hH3 (hX j.1)
  filter_upwards [hall] with ω hω
  have hg_mono : StrictMonoOn (fun x : ℝ ↦ (rowSum (arrayWeights c) n) ^ (-(1 / α)) * x)
      (Set.Ioi 0) :=
    fun _ _ _ _ hxy ↦ mul_lt_mul_of_pos_left hxy hs_pos
  rw [argmaxFin_toRPlus_eq_argmaxFinReal hn hω]
  have hω_scaled : ∀ j : Fin n, 0 < (rowSum (arrayWeights c) n) ^ (-(1 / α)) * X j.1 ω :=
    fun j ↦ mul_pos hs_pos (hω j)
  have heq_fn : (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω) =
      fun j : Fin n ↦ toRPlus ((rowSum (arrayWeights c) n) ^ (-(1 / α)) * X j.1 ω) := rfl
  rw [heq_fn, argmaxFin_toRPlus_eq_argmaxFinReal hn hω_scaled]
  exact argmaxFinReal_comp_strictMonoOn hg_mono hn hω

/-- **Unconditional Theorem 5 (rescaled form)** (`\label{th3}`,
`main.tex:471-481`): under $\mathbf{H_1}$ and $\mathbf{H_3}$ with
$r(x) = x^{-\alpha}$, the rescaled maximizers $\mathrm{argmax}_{j \le n} \{d_n^{-1/\alpha} X_j\}$
converge in distribution to $\mu$. -/
theorem tendsto_argmax_rescaled_of_conditionH1_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ) :
    Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω))
      else μ)
      atTop (𝓝 μ) :=
  tendsto_argmax_of_conditionH1_conditionH3_of_law hX hind hc hH1 hα hH3
    (ae_continuousAt_argmaxFunctional_poissonPointProcessLaw μ (paretoIntensityMeasure α hα)
      (paretoIntensityMeasure_nullSingletonClass hα) (paretoIntensityMeasure_univ hα))
    (law_argmaxFunctional_eq μ (paretoIntensityMeasure α hα)
      (paretoIntensityMeasure_nullSingletonClass hα) (paretoIntensityMeasure_univ hα))

/-- **Unconditional Theorem 5 ($\mathbb{R}_+$ form)** (`\label{th3}`, `\eqref{t2}`): under
$\mathbf{H_1}$ and $\mathbf{H_3}$ with $r(x) = x^{-\alpha}$,
$\mathrm{argmax}_{j \le n} \{X_j\} = \mathrm{argmax}_{j \le n} \{d_n^{-1/\alpha} X_j\}$ holds
$P$-almost surely for every $n > 0$, and $\mathrm{argmax}_{j \le n} \{X_j\} \Longrightarrow \mu$.
-/
theorem tendsto_argmax_of_conditionH1_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ) :
    (∀ (n : ℕ) (hn : 0 < n), ∀ᵐ ω ∂P,
      argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω)) =
        argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)) ∧
    Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω)))
      else μ)
      atTop (𝓝 μ) := by
  have hae : ∀ (n : ℕ) (hn : 0 < n), ∀ᵐ ω ∂P,
      argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω)) =
        argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω) :=
    fun n hn ↦ (argmaxFin_rescaled_ae_eq hX hc α hH3 hn).mono fun _ h ↦ h.symm
  refine ⟨hae, ?_⟩
  refine (tendsto_argmax_rescaled_of_conditionH1_conditionH3 hX hind hc hH1 hα hH3).congr fun n ↦ ?_
  by_cases hn : 0 < n
  · rw [dite_eq_left hn, dite_eq_left hn]
    let P_obj : ProbabilityMeasure Ω := ⟨P, inferInstance⟩
    apply ProbabilityMeasure.toMeasure_injective
    have h1 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)) : Measure I) =
        P.map (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)) :=
      ProbabilityMeasure.toMeasure_map P_obj
    have h2 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω))) : Measure I) =
        P.map (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω))) :=
      ProbabilityMeasure.toMeasure_map P_obj
    exact h1.trans ((Measure.map_congr (argmaxFin_rescaled_ae_eq hX hc α hH3 hn)).trans h2.symm)
  · simp [hn]

/-- **Unconditional Theorem 5 (real-valued $\mathrm{argmax}$ form)** (`\label{th3}`, `\eqref{t2}`):
under $\mathbf{H_1}$ and $\mathbf{H_3}$ with $r(x) = x^{-\alpha}$, the real-sample discrete
argmaxima `argmaxFinReal hn (fun j ↦ X j.1 ω)` converge in distribution to $\mu$. -/
theorem tendsto_argmaxReal_of_conditionH1_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ) :
    Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω))
      else μ)
      atTop (𝓝 μ) := by
  refine (tendsto_argmax_of_conditionH1_conditionH3 hX hind hc hH1 hα hH3).2.congr fun n ↦ ?_
  by_cases hn : 0 < n
  · rw [dite_eq_left hn, dite_eq_left hn]
    let P_obj : ProbabilityMeasure Ω := ⟨P, inferInstance⟩
    apply ProbabilityMeasure.toMeasure_injective
    have h1 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω))) : Measure I) =
        P.map (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω))) :=
      ProbabilityMeasure.toMeasure_map P_obj
    have h2 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω)) : Measure I) =
        P.map (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω)) :=
      ProbabilityMeasure.toMeasure_map P_obj
    refine h1.trans ((Measure.map_congr ?_).trans h2.symm)
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, 0 < X j.1 ω := by
      rw [ae_all_iff]; intro j; exact ae_pos_of_conditionH3 hH3 (hX j.1)
    filter_upwards [hall] with ω hω
    exact argmaxFin_toRPlus_eq_argmaxFinReal hn hω
  · simp [hn]

end UnconditionalTheorem4

/-! ### 3. General monotone-$r$ reduction (`main.tex:416-430`) and Corollary 3 under H3 -/

section GeneralReduction

/-- **Theorem 5 in full generality** (`\label{th3}`, `main.tex:416-481`): under $\mathbf{H_1}$ and
$\mathbf{H_3}$ with an arbitrary hazard shape $r : \mathbb{R} \to \mathbb{R}$ satisfying
`ConditionH3`, applying $g(x) = r(x)^{-1}$ reduces to $\tilde{r}(y) = y^{-1}$, so
$\mathrm{argmax}_{j \le n} \{X_j\} \Longrightarrow \mu$. -/
theorem tendsto_argmaxReal_of_conditionH1_conditionH3_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) :
    Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω))
      else μ)
      atTop (𝓝 μ) := by
  let Xpos : ℕ → Ω → ℝ := fun j ω ↦ if 0 < X j ω then X j ω else 1
  have hXpos_pos (j : ℕ) (ω : Ω) : 0 < Xpos j ω := by
    dsimp [Xpos]; split_ifs with h
    · exact h
    · exact zero_lt_one
  have hXpos_meas (j : ℕ) : Measurable (Xpos j) :=
    (hX j).ite (measurableSet_lt measurable_const (hX j)) measurable_const
  have hXpos_ae (j : ℕ) : Xpos j =ᵐ[P] X j := by
    filter_upwards [ae_pos_of_conditionH3 hH3 (hX j)] with ω hω
    dsimp [Xpos]; rw [ite_eq_left hω]
  have hXpos_ind : iIndepFun Xpos P := hind.congr fun j ↦ (hXpos_ae j).symm
  have hcdf_eq (j : ℕ) (x : ℝ) : cdfSeq P Xpos j x = cdfSeq P X j x := by
    simp only [cdfSeq_apply]
    refine measureReal_congr ?_
    filter_upwards [hXpos_ae j] with ω hω
    rw [hω]
  have hH3_pos : ConditionH3 P Xpos c r δ := by
    rcases hH3 with ⟨hc', hr_anti, hr_cont, hr_zero, hr_top, hδ_cont, hδ_top, m, M, hm, hM, hbd,
      hform⟩
    refine ⟨hc', hr_anti, hr_cont, hr_zero, hr_top, hδ_cont, hδ_top, m, M, hm, hM, hbd, ?_⟩
    intro j x hx
    have hneg_eq : negLogCdf P Xpos j x = negLogCdf P X j x := by
      simp only [negLogCdf_apply, hcdf_eq]
    rw [hneg_eq]
    exact hform j x hx
  let g : ℝ → ℝ := fun x ↦ if 0 < x then (r x)⁻¹ else 1
  have hr_pos_of : ∀ {x : ℝ}, 0 < x → 0 < r x := fun hx ↦ r_pos_of_conditionH3 hH3 hx
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    intro x₁ (hx₁ : 0 < x₁) x₂ (hx₂ : 0 < x₂) hlt
    dsimp [g]
    rw [ite_eq_left hx₁, ite_eq_left hx₂]
    exact inv_strictAnti₀ (hr_pos_of hx₂) (hH3.2.1 hx₁ hx₂ hlt)
  have hg_img : g '' Set.Ioi 0 = Set.Ioi 0 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx : 0 < x, rfl⟩
      change 0 < g x
      dsimp [g]; rw [ite_eq_left hx]
      exact inv_pos.mpr (hr_pos_of hx)
    · intro y (hy : 0 < y)
      let w : ℝ := y⁻¹
      have hw : 0 < w := inv_pos.mpr hy
      have hr_zero := hH3.2.2.2.1
      have hr_top := hH3.2.2.2.2.1
      have h_near0 : { x : ℝ | w < r x } ∈ 𝓝[>] (0 : ℝ) :=
        hr_zero.eventually (eventually_gt_atTop w)
      rw [Metric.mem_nhdsWithin_iff] at h_near0
      obtain ⟨δ₀, hδ₀, hball0⟩ := h_near0
      let a : ℝ := δ₀ / 2
      have ha_pos : 0 < a := half_pos hδ₀
      have ha_mem : a ∈ Metric.ball (0 : ℝ) δ₀ ∩ Set.Ioi 0 := by
        refine ⟨?_, ha_pos⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
        exact half_lt_self hδ₀
      have hwa : w < r a := hball0 ha_mem
      obtain ⟨B, hB⟩ := eventually_atTop.mp (hr_top.eventually (Iio_mem_nhds hw))
      let b : ℝ := max (a + 1) B
      have hab : a ≤ b := by linarith [le_max_left (a + 1) B]
      have hrb : r b < w := hB b (le_max_right (a + 1) B)
      have hsub_Ioi : Set.Icc a b ⊆ Set.Ioi 0 := fun z hz ↦ lt_of_lt_of_le ha_pos hz.1
      have hivt : w ∈ r '' Set.Icc a b :=
        intermediate_value_Icc' hab (hH3.2.2.1.mono hsub_Ioi) ⟨hrb.le, hwa.le⟩
      obtain ⟨x, hx_Icc, hrx⟩ := hivt
      have hx_pos : 0 < x := hsub_Ioi hx_Icc
      refine ⟨x, hx_pos, ?_⟩
      dsimp [g]; rw [ite_eq_left hx_pos, hrx, inv_inv]
  let gInv : ℝ → ℝ := fun y ↦
    if hy : 0 < y then Classical.choose ((hg_img.symm.subset hy : y ∈ g '' Set.Ioi 0)) else 1
  have hgInv_mem {y : ℝ} (hy : 0 < y) : 0 < gInv y := by
    dsimp [gInv]; rw [dite_eq_left hy]
    exact (Classical.choose_spec (hg_img.symm.subset hy)).1
  have hgInv_right {y : ℝ} (hy : 0 < y) : g (gInv y) = y := by
    dsimp [gInv]; rw [dite_eq_left hy]
    exact (Classical.choose_spec (hg_img.symm.subset hy)).2
  have hgInv_left {x : ℝ} (hx : 0 < x) : gInv (g x) = x := by
    have hgx_pos : 0 < g x := hg_img.subset (mem_image_of_mem g hx)
    exact hg_mono.injOn (hgInv_mem hgx_pos) hx (hgInv_right hgx_pos)
  have hH3_trans := conditionH3_comp_strictMono hg_mono hg_img hgInv_mem hgInv_right hgInv_left
    hXpos_pos hH3_pos
  have hr_tilde (y : ℝ) (hy : 0 < y) : r (gInv y) = y ^ (-1 : ℝ) := by
    have h1 : g (gInv y) = y := hgInv_right hy
    dsimp [g] at h1
    rw [ite_eq_left (hgInv_mem hy)] at h1
    have h2 : r (gInv y) = y⁻¹ := by
      have := congrArg Inv.inv h1
      simpa using this
    rw [h2, Real.rpow_neg_one]
  have hH3_pareto :
      ConditionH3 P (fun j ω ↦ g (Xpos j ω)) c (fun y ↦ y ^ (-1 : ℝ))
        (fun j y ↦ δ j (gInv y)) := by
    rcases hH3_trans with ⟨hc', hr'_anti, hr'_cont, hr'_zero, hr'_top, hδ'_cont, hδ'_top,
      m, M, hm, hM, hbd', hform'⟩
    have hcongr_r : Set.EqOn (fun y : ℝ ↦ y ^ (-1 : ℝ)) (fun y ↦ r (gInv y)) (Set.Ioi 0) :=
      fun y hy ↦ (hr_tilde y hy).symm
    have h_ev : (fun y ↦ r (gInv y)) =ᶠ[𝓝[>] 0] (fun y : ℝ ↦ y ^ (-1 : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy; exact hr_tilde y hy
    have h_ev_top : (fun y ↦ r (gInv y)) =ᶠ[atTop] (fun y : ℝ ↦ y ^ (-1 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; exact hr_tilde y hy
    refine ⟨hc', ?_, ?_, ?_, ?_, hδ'_cont, hδ'_top, m, M, hm, hM, hbd', ?_⟩
    · intro y₁ hy₁ y₂ hy₂ hlt
      change y₂ ^ (-1 : ℝ) < y₁ ^ (-1 : ℝ)
      rw [← hr_tilde y₁ hy₁, ← hr_tilde y₂ hy₂]
      exact hr'_anti hy₁ hy₂ hlt
    · exact hr'_cont.congr hcongr_r
    · exact hr'_zero.congr' h_ev
    · exact hr'_top.congr' h_ev_top
    · intro j y hy
      change negLogCdf P (fun j ω ↦ g (Xpos j ω)) j y = c j * y ^ (-1 : ℝ) * (1 + δ j (gInv y))
      rw [← hr_tilde y hy]
      exact hform' j y hy
  let gSub : Set.Ioi (0 : ℝ) → ℝ := fun x ↦ (r x.1)⁻¹
  have hgSub_cont : Continuous gSub := by
    have hg_cont_on : ContinuousOn (fun x ↦ (r x)⁻¹) (Set.Ioi 0) :=
      hH3.2.2.1.inv₀ fun x hx ↦ (hr_pos_of hx).ne'
    exact continuousOn_iff_continuous_domRestrict.mp hg_cont_on
  have hg_eq_ext : g = Function.extend Subtype.val gSub (fun _ : ℝ ↦ 1) := by
    ext x
    by_cases hx : 0 < x
    · have hval : (⟨x, hx⟩ : Set.Ioi (0 : ℝ)).1 = x := rfl
      rw [← hval, Subtype.val_injective.extend_apply]
      dsimp [g, gSub]; rw [ite_eq_left hx]
    · rw [Function.extend_apply' _ _ _ (fun ⟨y, hy⟩ ↦ hx (hy.symm ▸ y.2))]
      dsimp [g]; rw [ite_eq_right hx]
  have hg_meas : Measurable g := by
    rw [hg_eq_ext]
    exact (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurable_extend
      hgSub_cont.measurable measurable_const
  have hgX_meas (j : ℕ) : Measurable (fun ω ↦ g (Xpos j ω)) := hg_meas.comp (hXpos_meas j)
  have hgX_ind : iIndepFun (fun j ω ↦ g (Xpos j ω)) P :=
    hXpos_ind.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hlim := tendsto_argmaxReal_of_conditionH1_conditionH3 hgX_meas hgX_ind hc hH1
    zero_lt_one hH3_pareto
  refine hlim.congr fun n ↦ ?_
  by_cases hn : 0 < n
  · rw [dite_eq_left hn, dite_eq_left hn]
    let P_obj : ProbabilityMeasure Ω := ⟨P, inferInstance⟩
    apply ProbabilityMeasure.toMeasure_injective
    have h1 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ g (Xpos j.1 ω))) : Measure I) =
        P.map (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ g (Xpos j.1 ω))) :=
      ProbabilityMeasure.toMeasure_map P_obj
    have h2 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω)) : Measure I) =
        P.map (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω)) :=
      ProbabilityMeasure.toMeasure_map P_obj
    refine h1.trans ((Measure.map_congr ?_).trans h2.symm)
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, Xpos j.1 ω = X j.1 ω := by
      rw [ae_all_iff]; intro j; exact hXpos_ae j.1
    filter_upwards [hall] with ω hω
    rw [argmaxFinReal_comp_strictMonoOn hg_mono hn (fun j ↦ hXpos_pos j.1 ω)]
    congr 1; ext j; exact hω j
  · simp [hn]

/-- **Theorem 5 in full generality ($\mathbb{R}_+$ form)** (`\label{th3}`, `main.tex:416-481`):
under $\mathbf{H_1}$ and $\mathbf{H_3}$ with arbitrary $r$,
`argmaxFin hn (fun j ↦ toRPlus (X j.1 ω))` converges in distribution to $\mu$. -/
theorem tendsto_argmax_of_conditionH1_conditionH3_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) :
    Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω)))
      else μ)
      atTop (𝓝 μ) := by
  refine (tendsto_argmaxReal_of_conditionH1_conditionH3_general hX hind hc hH1 hH3).congr
    fun n ↦ ?_
  by_cases hn : 0 < n
  · rw [dite_eq_left hn, dite_eq_left hn]
    let P_obj : ProbabilityMeasure Ω := ⟨P, inferInstance⟩
    apply ProbabilityMeasure.toMeasure_injective
    have h1 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω)) : Measure I) =
        P.map (fun ω ↦ argmaxFinReal hn (fun j : Fin n ↦ X j.1 ω)) :=
      ProbabilityMeasure.toMeasure_map P_obj
    have h2 : (ProbabilityMeasure.map P_obj
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω))) : Measure I) =
        P.map (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ toRPlus (X j.1 ω))) :=
      ProbabilityMeasure.toMeasure_map P_obj
    refine h1.trans ((Measure.map_congr ?_).trans h2.symm)
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, 0 < X j.1 ω := by
      rw [ae_all_iff]; intro j; exact ae_pos_of_conditionH3 hH3 (hX j.1)
    filter_upwards [hall] with ω hω
    exact (argmaxFin_toRPlus_eq_argmaxFinReal hn hω).symm
  · simp [hn]

/-- **Corollary 3(b) under $\mathbf{H_1}$ and $\mathbf{H_3}$**: for $r(x) = x^{-\alpha}$, the
rescaled maxima $\max_{j \le n} \{d_n^{-1/\alpha} X_j\}$ converge in distribution to $M(\zeta)$
(whose law on $(0, \infty]$ has tail $\exp(-x^{-\alpha})$). -/
theorem tendsto_maxFin_of_conditionH1_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ) :
    Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ maxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω))
      else (poissonPointProcessLaw μ (paretoIntensityMeasure α hα)).map maxFunctional)
      atTop
      (𝓝 ((poissonPointProcessLaw μ (paretoIntensityMeasure α hα)).map maxFunctional)) :=
  tendsto_maxFin_of_tendsto_pointProcess (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    (fun n j ↦ measurable_rescaledRPlusSeq hX c α n j)
    (paretoIntensityMeasure_nullSingletonClass hα)
    (paretoIntensityMeasure_univ hα)
    (tendsto_empiricalPointProcess_of_conditionH1_conditionH3 hX hind hc hH1 hα hH3)

/-- **Corollary 3(c) under $\mathbf{H_1}$ and $\mathbf{H_3}$**: when $\mu$ is non-atomic and
$r(x) = x^{-\alpha}$, the empirical ladder processes $L(\zeta_n)$ converge in distribution in
$\mathcal{D}[0, 1]$ to $L(\zeta)$. -/
theorem tendsto_ladder_of_conditionH1_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hμ_atomless : NullSingletonClass (μ : Measure I))
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ) :
    Tendsto
      (fun n : ℕ ↦ ProbabilityMeasure.map ⟨P, inferInstance⟩
        (ladderFunctional ∘ empiricalPointProcess n (rescaledRPlusSeq X c α)))
      atTop
      (𝓝 ((poissonPointProcessLaw μ (paretoIntensityMeasure α hα)).map ladderFunctional)) :=
  tendsto_ladder_of_tendsto_pointProcess (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    (fun n j ↦ measurable_rescaledRPlusSeq hX c α n j)
    hμ_atomless (paretoIntensityMeasure_nullSingletonClass hα)
    (paretoIntensityMeasure_univ hα)
    (tendsto_empiricalPointProcess_of_conditionH1_conditionH3 hX hind hc hH1 hα hH3)

end GeneralReduction

end Papers.arxiv_2503_02473
