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
public import Papers.arxiv_2503_02473.PointProcessLimit
public import Papers.arxiv_2503_02473.WinnerProcess

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tail Asymptotics under $\mathbf{H_3}$, Point Process Limit, and Theorem 5

This module completes Section 4 of Davydov–Rotar (`arXiv:2503.02473`), deriving the uniform tail
expansion `\eqref{h3.1}`–`\eqref{h3.2}` for the rescaled triangular array
$X_{n,j} = d_n^{-1/\alpha} X_j$, the reduction from $\mathbf{H_3}$ to $\mathbf{H_2}$,
unconditional uniform slice-vague convergence and Poisson point process convergence
$\zeta_n \Longrightarrow \zeta$, almost-sure positivity and non-atomicity under $\mathbf{H_3}$,
and the reduction of Theorem 5 (`\label{th3}`) to the continuity and law of the
$\mathrm{argmax}$ functional.

## Main declarations

- `Papers.«arxiv-2503.02473».arrayWeights`, `Papers.«arxiv-2503.02473».rescaledSeq`,
  `Papers.«arxiv-2503.02473».rescaledRPlusSeq`: triangular array weights $c_{n,j} = c_j$, rescaled
  distributions $\mathcal{P}_{n,j} = \mathcal{L}(d_n^{-1/\alpha} X_j)$, and rescaled $\mathbb{R}_+$
  variables.
- `Papers.«arxiv-2503.02473».tendsto_uniformTailError_of_conditionH3`,
  `Papers.«arxiv-2503.02473».tendsto_uniformLipschitzVagueError_of_conditionH3`,
  `Papers.«arxiv-2503.02473».tendsto_sup_integral_sub_of_conditionH3`,
  `Papers.«arxiv-2503.02473».conditionH2_of_conditionH3`: uniform tail asymptotic
  `\eqref{h3.1}`–`\eqref{h3.2}`, uniform vague convergence over bounded Lipschitz classes and fixed
  test functions, and reduction from $\mathbf{H_3}$ to $\mathbf{H_2}$.
- `Papers.«arxiv-2503.02473».tendsto_sliceVague_of_conditionH3`,
  `Papers.«arxiv-2503.02473».tendsto_empiricalPointProcess_of_conditionH1_conditionH3`,
  `tendsto_empiricalPointProcess_of_conditionH1_conditionH3_of_uniformVague`:
  unconditional slice-vague and Poisson point process convergence $\zeta_n \Longrightarrow \zeta$
  under $\mathbf{H_1}$ and $\mathbf{H_3}$ (and via `\eqref{h2.2}`).
- `Papers.«arxiv-2503.02473».ae_pos_of_conditionH3`,
  `Papers.«arxiv-2503.02473».continuousOn_cdfSeq_of_conditionH3`,
  `Papers.«arxiv-2503.02473».nullSingletonClass_rescaledSeq_of_conditionH3`,
  `Papers.«arxiv-2503.02473».ae_injective_rescaledRPlusSeq_of_conditionH3`: almost-sure positivity,
  continuity of $F_j$ on $(0, \infty)$, non-atomicity of $\mathcal{P}_{n,j}$, and pairwise
  distinctness of $(X_{n,j})_{j < n}$ under $\mathbf{H_3}$.
- `Papers.«arxiv-2503.02473».tendsto_argmax_of_conditionH1_conditionH3_of_law`: Section 4 Theorem 5
  (`\label{th3}`) reduction for $\mathrm{argmax}_{j \le n} \{d_n^{-1/\alpha} X_j\}$.

## Source correspondence

- `main.tex` (Section 4, lines 433–498):
  - Rescaled array and tail expansion `\eqref{h3.1}`–`\eqref{h3.2}` (lines 433–450):
    `arrayWeights`, `rescaledSeq`, `rescaledRPlusSeq`, `tendsto_uniformTailError_of_conditionH3`.
  - Theorem `\ref{th3}` (lines 471–497): `tendsto_uniformLipschitzVagueError_of_conditionH3`,
    `tendsto_sup_integral_sub_of_conditionH3`, `conditionH2_of_conditionH3`,
    `tendsto_sliceVague_of_conditionH3`, `tendsto_empiricalPointProcess_of_conditionH1_conditionH3`,
    `tendsto_argmax_of_conditionH1_conditionH3_of_law`.

## Formalization notes

- `main.tex:492` writes $\gamma([t, \infty)) = t^\alpha$ ($t > 0$)
  for the Pareto intensity measure of $d_n^{-1/\alpha} X_j$; the exponent is $-\alpha$, so
  $\gamma([t, \infty]) = t^{-\alpha}$ (`paretoIntensityMeasure_tailSet`).
- `main.tex:248,494` states uniform vague convergence
  $\Delta_n(t) \to 0$ over all test functions supported in $[t, \infty]$ without an
  equicontinuity bound; `ConditionH3` directly yields uniform tail convergence
  (`tendsto_uniformTailError_of_conditionH3`), uniform vague convergence over every
  $L$-Lipschitz bounded class (`tendsto_uniformLipschitzVagueError_of_conditionH3`), and
  unconditional slice-vague and point-process convergence (`tendsto_sliceVague_of_conditionH3`,
  `tendsto_empiricalPointProcess_of_conditionH1_conditionH3`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

/-! ### 1. Rescaled triangular array and tail asymptotic `\eqref{h3.1}`–`\eqref{h3.2}` -/

section RescaledArray

/-- Triangular array weights $c_{n,j} = c_j$ built from a sequence $(c_j)_{j \in \mathbb{N}}$. -/
@[expose] def arrayWeights (c : ℕ → ℝ) : (n : ℕ) → Fin n → ℝ :=
  fun _ j ↦ c j.1

theorem arrayWeights_def (c : ℕ → ℝ) : arrayWeights c = fun _ j ↦ c j.1 := rfl

@[simp]
theorem arrayWeights_apply (c : ℕ → ℝ) (n : ℕ) (j : Fin n) : arrayWeights c n j = c j.1 := rfl

theorem arrayWeights_pos {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (n : ℕ) (j : Fin n) :
    0 < arrayWeights c n j :=
  hc j.1

/-- Rescaled triangular array random variables $X_{n,j} = d_n^{-1/\alpha} X_j$ embedded in
$\mathbb{R}_+$. -/
@[expose] def rescaledRPlusSeq {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (α : ℝ)
    (n : ℕ) (j : Fin n) (ω : Ω) : RPlus :=
  toRPlus ((rowSum (arrayWeights c) n) ^ (-(1 / α)) * X j.1 ω)

theorem rescaledRPlusSeq_def {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (α : ℝ) :
    rescaledRPlusSeq X c α =
      fun n j ω ↦ toRPlus ((rowSum (arrayWeights c) n) ^ (-(1 / α)) * X j.1 ω) := rfl

@[simp]
theorem rescaledRPlusSeq_apply {Ω : Type*} (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (α : ℝ)
    (n : ℕ) (j : Fin n) (ω : Ω) :
    rescaledRPlusSeq X c α n j ω =
      toRPlus ((rowSum (arrayWeights c) n) ^ (-(1 / α)) * X j.1 ω) := rfl

/-- Rescaled triangular array distributions $\mathcal{P}_{n,j} = \mathcal{L}(d_n^{-1/\alpha} X_j)$
on $\mathbb{R}_+$. -/
@[expose] def rescaledSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (c : ℕ → ℝ) (α : ℝ) (n : ℕ) (j : Fin n) : Measure RPlus :=
  P.map (rescaledRPlusSeq X c α n j)

theorem rescaledSeq_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (c : ℕ → ℝ) (α : ℝ) :
    rescaledSeq P X c α = fun n j ↦ P.map (rescaledRPlusSeq X c α n j) := rfl

@[simp]
theorem rescaledSeq_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (c : ℕ → ℝ) (α : ℝ) (n : ℕ) (j : Fin n) :
    rescaledSeq P X c α n j = P.map (rescaledRPlusSeq X c α n j) := rfl

private lemma measurable_rescaledRPlusSeq_single {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {j_idx : ℕ} (hX : Measurable (X j_idx)) (c : ℕ → ℝ) (α : ℝ) (n : ℕ)
    (j : Fin n) (hj : j.1 = j_idx) :
    Measurable (rescaledRPlusSeq X c α n j) := by
  have hXj : Measurable (X j.1) := hj ▸ hX
  exact measurable_toRPlus.comp (measurable_const.mul hXj)

theorem measurable_rescaledRPlusSeq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (c : ℕ → ℝ) (α : ℝ) (n : ℕ) (j : Fin n) :
    Measurable (rescaledRPlusSeq X c α n j) :=
  measurable_rescaledRPlusSeq_single (hX j.1) c α n j rfl

theorem hasLaw_rescaledRPlusSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (c : ℕ → ℝ) (α : ℝ) (n : ℕ) (j : Fin n) :
    HasLaw (rescaledRPlusSeq X c α n j) (rescaledSeq P X c α n j) P :=
  { aemeasurable := (measurable_rescaledRPlusSeq hX c α n j).aemeasurable
    map_eq := rfl }

theorem iIndepFun_rescaledRPlusSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P) (c : ℕ → ℝ) (α : ℝ) (n : ℕ) :
    iIndepFun (fun j ω ↦ rescaledRPlusSeq X c α n j ω) P := by
  have hpre : iIndepFun (fun j : Fin n ↦ X j.1) P := hind.precomp Fin.val_injective
  exact hpre.comp
    (fun (_ : Fin n) (x : ℝ) ↦ toRPlus ((rowSum (arrayWeights c) n) ^ (-(1 / α)) * x))
    (fun _ ↦ measurable_toRPlus.comp (measurable_const.mul measurable_id))

theorem isProbabilityMeasure_rescaledSeq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (c : ℕ → ℝ) (α : ℝ) (n : ℕ) (j : Fin n) :
    IsProbabilityMeasure (rescaledSeq P X c α n j) := by
  rw [rescaledSeq_apply]
  have := (measurable_rescaledRPlusSeq hX c α n j).aemeasurable (μ := P)
  infer_instance

private lemma measure_eq_zero_of_continuousOn_cdfSeq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {j : ℕ}
    (hX : Measurable (X j)) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcont : ContinuousOn (cdfSeq P X j) (Set.Ioi 0)) :
    P { ω | X j ω = x₀ } = 0 := by
  let B : ℕ → Set Ω := fun m ↦ { ω | x₀ - ((m : ℝ) + 1)⁻¹ < X j ω ∧ X j ω ≤ x₀ }
  have hB_anti : Antitone B := fun m₁ m₂ hm _ hω ↦ ⟨lt_of_le_of_lt (by
    have hle : ((m₂ : ℝ) + 1)⁻¹ ≤ ((m₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1) (by exact_mod_cast Nat.succ_le_succ hm)
    linarith) hω.1, hω.2⟩
  have htend_inv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend_sub : Tendsto (fun m : ℕ ↦ x₀ - ((m : ℝ) + 1)⁻¹) atTop (𝓝 x₀) := by
    simpa using tendsto_const_nhds.sub htend_inv
  have hB_inter : (⋂ m : ℕ, B m) = { ω | X j ω = x₀ } := by
    ext ω
    simp only [B, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ le_antisymm (h 0).2 (le_of_tendsto' htend_sub fun m ↦ (h m).1.le),
      fun h m ↦ ?_⟩
    have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
    exact ⟨by linarith, h.le⟩
  have hB_meas (m : ℕ) : MeasurableSet (B m) :=
    (measurableSet_lt measurable_const hX).inter (measurableSet_le hX measurable_const)
  have htend_B : Tendsto (fun m : ℕ ↦ P (B m)) atTop (𝓝 (P { ω | X j ω = x₀ })) := by
    rw [← hB_inter]
    exact tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet)
      hB_anti ⟨0, measure_ne_top P _⟩
  have hlim_cdf : Tendsto (fun m : ℕ ↦ cdfSeq P X j (x₀ - ((m : ℝ) + 1)⁻¹)) atTop
      (𝓝 (cdfSeq P X j x₀)) :=
    (hcont.continuousAt (Ioi_mem_nhds hx₀)).tendsto.comp htend_sub
  have hB_real (m : ℕ) :
      P.real (B m) = cdfSeq P X j x₀ - cdfSeq P X j (x₀ - ((m : ℝ) + 1)⁻¹) := by
    have hdiff : { ω | X j ω ≤ x₀ } \ { ω | X j ω ≤ x₀ - ((m : ℝ) + 1)⁻¹ } = B m := by
      ext ω; simp only [B, Set.mem_sdiff, mem_ofPred_eq, not_le]; exact and_comm
    have hsub : { ω | X j ω ≤ x₀ - ((m : ℝ) + 1)⁻¹ } ⊆ { ω | X j ω ≤ x₀ } := fun _ hω ↦ by
      simp only [mem_ofPred_eq] at hω ⊢
      have hm_pos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
    rw [← hdiff, measureReal_sdiff hsub (measurableSet_le hX measurable_const)]
    rfl
  have htend_B_real : Tendsto (fun m : ℕ ↦ (P (B m)).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦
        cdfSeq P X j x₀ - cdfSeq P X j (x₀ - ((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := cdfSeq P X j x₀)).sub hlim_cdf
    exact h1.congr fun m ↦ (hB_real m).symm
  have htend_B0 : Tendsto (fun m : ℕ ↦ P (B m)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal htend_B_real).congr fun m ↦
      ENNReal.ofReal_toReal (measure_ne_top P _)
  exact tendsto_nhds_unique htend_B htend_B0

/-- Under $\mathbf{H_3}$, each distribution function $F_j(x) = P(X_j \le x)$ is continuous on
$(0, \infty)$. -/
theorem continuousOn_cdfSeq_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) (j : ℕ) :
    ContinuousOn (cdfSeq P X j) (Set.Ioi 0) := by
  have hH3' := hH3
  obtain ⟨_, _, hr_cont, _, _, hδ_cont, _, _, _, _, _, _, hform⟩ := hH3
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-(c j * r x * (1 + δ j x)))) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul hr_cont).mul (continuousOn_const.add (hδ_cont j))).neg
  refine hcont.congr fun x (hx : 0 < x) ↦ ?_
  rw [cdfSeq_eq_exp_neg_negLogCdf P X (cdfSeq_pos_of_conditionH3 hH3' j hx), hform j x hx]

theorem rescaledSeq_real_tailSet_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (α : ℝ)
    {n : ℕ} (j : Fin n) {x : ℝ} (hx : 0 < x)
    (hpos : ∀ᵐ ω ∂P, 0 < X j.1 ω)
    (hcont : ContinuousOn (cdfSeq P X j.1) (Set.Ioi 0)) :
    (rescaledSeq P X c α n j).real (RPlus.tailSet x hx) =
      1 - cdfSeq P X j.1 ((rowSum (arrayWeights c) n) ^ (1 / α) * x) := by
  have hd_pos : 0 < rowSum (arrayWeights c) n := rowSum_pos (fun _ i ↦ hc i.1) j.pos
  have hpow_neg_pos : 0 < (rowSum (arrayWeights c) n) ^ (-(1 / α)) :=
    Real.rpow_pos_of_pos hd_pos _
  let z : ℝ := (rowSum (arrayWeights c) n) ^ (1 / α) * x
  have hz_pos : 0 < z := mul_pos (Real.rpow_pos_of_pos hd_pos _) hx
  let g : Ω → RPlus := rescaledRPlusSeq X c α n j
  have hpre : g ⁻¹' RPlus.tailSet x hx =
      { ω | X j.1 ω ≤ 0 } ∪ { ω | X j.1 ω < z }ᶜ := by
    ext ω
    simp only [g, z, rescaledRPlusSeq_apply, Set.mem_preimage, Set.mem_union,
      Set.mem_compl_iff, mem_ofPred_eq, not_lt]
    by_cases hω : 0 < (rowSum (arrayWeights c) n) ^ (-(1 / α)) * X j.1 ω
    · rw [toRPlus_of_pos hω, RPlus.ofReal_mem_tailSet_iff]
      have hX_pos : 0 < X j.1 ω := pos_of_mul_pos_right hω hpow_neg_pos.le
      have hinv : ((rowSum (arrayWeights c) n) ^ (-(1 / α)))⁻¹ =
          (rowSum (arrayWeights c) n) ^ (1 / α) := by
        rw [Real.rpow_neg hd_pos.le, inv_inv]
      refine ⟨fun hle ↦ Or.inr ?_, fun hor ↦ ?_⟩
      · have h1 : ((rowSum (arrayWeights c) n) ^ (-(1 / α)))⁻¹ * x ≤ X j.1 ω := by
          rw [inv_mul_le_iff₀ hpow_neg_pos]; exact hle
        rwa [hinv] at h1
      · rcases hor with hle0 | hle
        · exact absurd hX_pos (not_lt.mpr hle0)
        · rw [← hinv, inv_mul_le_iff₀ hpow_neg_pos] at hle; exact hle
    · rw [toRPlus_of_nonpos (not_lt.mp hω)]
      have hX_nonpos : X j.1 ω ≤ 0 := by
        by_contra hXp; push Not at hXp; exact hω (mul_pos hpow_neg_pos hXp)
      exact ⟨fun _ ↦ Or.inl hX_nonpos, fun _ ↦ RPlus.top_mem_tailSet hx⟩
  have hP_nonpos : P { ω | X j.1 ω ≤ 0 } = 0 := by
    rw [ae_iff] at hpos; convert hpos using 2; ext ω
    simp only [mem_ofPred_eq]; exact not_lt.symm
  have hP_pre : P (g ⁻¹' RPlus.tailSet x hx) = P ({ ω | X j.1 ω < z }ᶜ) := by
    rw [hpre]
    refine le_antisymm ?_ (measure_mono Set.subset_union_right)
    calc P ({ ω | X j.1 ω ≤ 0 } ∪ { ω | X j.1 ω < z }ᶜ)
        ≤ P { ω | X j.1 ω ≤ 0 } + P ({ ω | X j.1 ω < z }ᶜ) := measure_union_le _ _
      _ = P ({ ω | X j.1 ω < z }ᶜ) := by rw [hP_nonpos, zero_add]
  have hmeas_lt : MeasurableSet { ω | X j.1 ω < z } :=
    measurableSet_lt (hX j.1) measurable_const
  have hP_lt : P { ω | X j.1 ω < z } = P { ω | X j.1 ω ≤ z } := by
    have hsub_lt : { ω | X j.1 ω < z } ⊆ { ω | X j.1 ω ≤ z } := by
      intro ω (hω : X j.1 ω < z)
      exact le_of_lt hω
    have h1 : P { ω | X j.1 ω < z } ≤ P { ω | X j.1 ω ≤ z } := measure_mono hsub_lt
    have hunion : { ω | X j.1 ω ≤ z } = { ω | X j.1 ω < z } ∪ { ω | X j.1 ω = z } := by
      ext ω; exact (le_iff_lt_or_eq : X j.1 ω ≤ z ↔ X j.1 ω < z ∨ X j.1 ω = z)
    have h2 : P { ω | X j.1 ω ≤ z } ≤ P { ω | X j.1 ω < z } := by
      rw [hunion]
      calc P ({ ω | X j.1 ω < z } ∪ { ω | X j.1 ω = z })
          ≤ P { ω | X j.1 ω < z } + P { ω | X j.1 ω = z } := measure_union_le _ _
        _ = P { ω | X j.1 ω < z } := by
            rw [measure_eq_zero_of_continuousOn_cdfSeq (hX j.1) hz_pos hcont, add_zero]
    exact le_antisymm h1 h2
  rw [rescaledSeq_apply, measureReal_def,
    Measure.map_apply (measurable_rescaledRPlusSeq hX c α n j) (RPlus.measurableSet_tailSet hx),
    hP_pre, measure_compl hmeas_lt (measure_ne_top P _), hP_lt, measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

private lemma abs_delta_le_iSup_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) {L : ℝ} (hL : 0 < L) {j : ℕ} {x : ℝ} (hx : L ≤ x) :
    |δ j x| ≤ ⨆ (k : ℕ) (y : ℝ) (_ : L ≤ y), |δ k y| := by
  obtain ⟨_, _, _, _, _, _, _, m, M, _, hM, hbound, _⟩ := hH3
  have hub : ∀ (k : ℕ) (y : ℝ) (_ : L ≤ y), |δ k y| ≤ max m M := by
    intro k y hy
    obtain ⟨hlo, hhi⟩ := hbound k y (lt_of_lt_of_le hL hy)
    rw [abs_le]
    exact ⟨by linarith [le_max_left m M], hhi.trans (le_max_right m M)⟩
  have hy_ub (k : ℕ) (y : ℝ) : (⨆ (_ : L ≤ y), |δ k y|) ≤ max m M := by
    by_cases hy : L ≤ y
    · have : Nonempty (L ≤ y) := ⟨hy⟩
      exact ciSup_le fun h ↦ hub k y h
    · have : IsEmpty (L ≤ y) := ⟨hy⟩
      rw [Real.iSup_of_isEmpty]; exact hM.trans (le_max_right m M)
  have hx_bdd (k : ℕ) : BddAbove (Set.range fun y : ℝ ↦ ⨆ (_ : L ≤ y), |δ k y|) :=
    ⟨max m M, fun _ ⟨y, hy⟩ ↦ hy ▸ hy_ub k y⟩
  have hk_bdd : BddAbove (Set.range fun k : ℕ ↦ ⨆ (y : ℝ) (_ : L ≤ y), |δ k y|) :=
    ⟨max m M, fun _ ⟨k, hk⟩ ↦ hk ▸ ciSup_le (hy_ub k)⟩
  have : Nonempty (L ≤ x) := ⟨hx⟩
  calc |δ j x| = ⨆ (_ : L ≤ x), |δ j x| := ciSup_const.symm
    _ ≤ ⨆ (y : ℝ) (_ : L ≤ y), |δ j y| := le_ciSup (hx_bdd j) x
    _ ≤ ⨆ (k : ℕ) (y : ℝ) (_ : L ≤ y), |δ k y| := le_ciSup hk_bdd j

private lemma exp_neg_sub_one_add_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp (-u) - 1 + u ∧ Real.exp (-u) - 1 + u ≤ u ^ 2 / 2 := by
  constructor
  · linarith [Real.add_one_le_exp (-u)]
  · let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - 1 + t)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp (-t) - 1 + t) t := by
      intro t
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
          (hasDerivAt_id t).mul (hasDerivAt_id t)
        convert hsq.div_const 2 using 1
        · ext s; ring
        · ring
      have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).scomp t (hasDerivAt_neg t)
      convert hd1.sub ((hd2.sub_const 1).add (hasDerivAt_id t)) using 1
      · ext s; dsimp [f]
      · ring
    have hf_mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hf_deriv t).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ by
          rw [(hf_deriv t).deriv]
          linarith [Real.add_one_le_exp (-t)])
    have h0 : f 0 ≤ f u := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
    change 0 ^ 2 / 2 - (Real.exp (-0) - 1 + 0) ≤ u ^ 2 / 2 - (Real.exp (-u) - 1 + u) at h0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero, sub_self, add_zero] at h0
    linarith

/-- Under $\mathbf{H_3}$, each $X_j$ is strictly positive $P$-almost surely ($F_j(0) = 0$). -/
theorem ae_pos_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) {j : ℕ} (hX : Measurable (X j)) :
    ∀ᵐ ω ∂P, 0 < X j ω := by
  have hH3' := hH3
  obtain ⟨hc, _, _, hr_zero, _, _, _, m, M, hm, _, hbound, hform⟩ := hH3
  have h_negLog_top : Tendsto (negLogCdf P X j) (𝓝[>] 0) atTop := by
    have hc_pos : 0 < c j * (1 - m) := mul_pos (hc j) (sub_pos.mpr hm)
    have hmul : Tendsto (fun x : ℝ ↦ (c j * (1 - m)) * r x) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc_pos hr_zero
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hmul
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [hform j x hx]
    have h1 : 1 - m ≤ 1 + δ j x := by linarith [(hbound j x hx).1]
    have hr_nn : 0 ≤ r x := (r_pos_of_conditionH3 hH3' hx).le
    calc (c j * (1 - m)) * r x = c j * r x * (1 - m) := by ring
      _ ≤ c j * r x * (1 + δ j x) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hc j).le hr_nn)
  have h_cdf_zero : Tendsto (cdfSeq P X j) (𝓝[>] 0) (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-negLogCdf P X j x)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_negLog_top)
    refine hexp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (cdfSeq_eq_exp_neg_negLogCdf P X (cdfSeq_pos_of_conditionH3 hH3' j hx)).symm
  let A : ℕ → Set Ω := fun n ↦ { ω | X j ω ≤ ((n : ℝ) + 1)⁻¹ }
  have hA_anti : Antitone A := fun m n hmn _ hω ↦ le_trans hω
    (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by exact_mod_cast Nat.succ_le_succ hmn))
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hA_inter : (⋂ n : ℕ, A n) = { ω | X j ω ≤ 0 } := by
    ext ω
    simp only [A, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h ↦ ge_of_tendsto' htend_inv h, fun h (n : ℕ) ↦ ?_⟩
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    exact h.trans hn_pos.le
  have htend_P : Tendsto (fun n : ℕ ↦ P (A n)) atTop (𝓝 (P { ω | X j ω ≤ 0 })) := by
    rw [← hA_inter]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ (measurableSet_le hX measurable_const).nullMeasurableSet)
      hA_anti ⟨0, measure_ne_top P _⟩
  have htend_seq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_inv
      (Filter.Eventually.of_forall fun _ ↦ inv_pos.mpr (by positivity))
  have htend_real : Tendsto (fun n : ℕ ↦ (P (A n)).toReal) atTop (𝓝 0) :=
    (h_cdf_zero.comp htend_seq).congr fun _ ↦ rfl
  have htend_P0 : Tendsto (fun n : ℕ ↦ P (A n)) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_ofReal htend_real).congr fun n ↦
      ENNReal.ofReal_toReal (measure_ne_top P _)
  have hP0 : P { ω | X j ω ≤ 0 } = 0 := tendsto_nhds_unique htend_P htend_P0
  rw [ae_iff]; convert hP0 using 2; ext ω
  simp only [mem_ofPred_eq]; exact not_lt

/-- **Uniform tail asymptotic** (`\eqref{h3.1}`–`\eqref{h3.2}`): under $\mathbf{H_1}$ and
$\mathbf{H_3}$ with $r(x) = x^{-\alpha}$,
$\sup_{j \le n} \sup_{x \ge a}
\left|\frac{d_n}{c_j} \mathcal{P}_{n,j}([x, \infty]) - x^{-\alpha}\right| \to 0$
as $n \to \infty$ for every $a > 0$. -/
theorem tendsto_uniformTailError_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n ↦ ⨆ (j : Fin n) (x : ℝ) (hx : a ≤ x),
      |(rowSum (arrayWeights c) n / c j.1) *
        (rescaledSeq P X c α n j).real (RPlus.tailSet x (lt_of_lt_of_le ha hx)) - x ^ (-α)|)
      atTop (𝓝 0) := by
  have hH3' := hH3
  obtain ⟨hd_top, hMd_top, _⟩ := hH1
  obtain ⟨_, _, _, _, _, _, hδ_top, m, M₀, hm, hM₀, hbound, hform⟩ := hH3
  let B : ℕ → ℝ := fun n ↦
    a ^ (-α) * (⨆ (k : ℕ) (y : ℝ) (_ : (rowSum (arrayWeights c) n) ^ (1 / α) * a ≤ y), |δ k y|) +
      (rowMax (arrayWeights c) n / rowSum (arrayWeights c) n) *
        ((a ^ (-α) * (1 + M₀)) ^ 2 / 2)
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have h_scale_top : Tendsto (fun n ↦ (rowSum (arrayWeights c) n) ^ (1 / α) * a) atTop atTop :=
      ((tendsto_rpow_atTop (one_div_pos.mpr hα)).comp hd_top).atTop_mul_const ha
    have h1 : Tendsto (fun n ↦ a ^ (-α) *
        (⨆ (k : ℕ) (y : ℝ) (_ : (rowSum (arrayWeights c) n) ^ (1 / α) * a ≤ y), |δ k y|))
        atTop (𝓝 0) := by
      simpa using (hδ_top.comp h_scale_top).const_mul (a ^ (-α))
    have h2 : Tendsto (fun n ↦ (rowMax (arrayWeights c) n / rowSum (arrayWeights c) n) *
        ((a ^ (-α) * (1 + M₀)) ^ 2 / 2)) atTop (𝓝 0) := by
      simpa using hMd_top.mul_const ((a ^ (-α) * (1 + M₀)) ^ 2 / 2)
    simpa [B] using h1.add h2
  refine squeeze_zero_norm' ?_ hB_tendsto
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := Nat.succ_le_iff.mp hn
  have hd_pos : 0 < rowSum (arrayWeights c) n := rowSum_pos (arrayWeights_pos hc) hn_pos
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have h_pointwise (j : Fin n) (x : ℝ) (hx : a ≤ x) :
      |(rowSum (arrayWeights c) n / c j.1) *
        (rescaledSeq P X c α n j).real (RPlus.tailSet x (lt_of_lt_of_le ha hx)) - x ^ (-α)| ≤
        B n := by
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx
    let y := (rowSum (arrayWeights c) n) ^ (1 / α) * x
    have hy_pos : 0 < y := mul_pos (Real.rpow_pos_of_pos hd_pos _) hx_pos
    have hy_ge : (rowSum (arrayWeights c) n) ^ (1 / α) * a ≤ y :=
      mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hd_pos.le _)
    let u := negLogCdf P X j.1 y
    have hu_pos : 0 < u := negLogCdf_pos_of_conditionH3 hH3' j.1 hy_pos
    have hu_eq : u = (c j.1 / rowSum (arrayWeights c) n) * x ^ (-α) * (1 + δ j.1 y) := by
      dsimp only [u, y]
      rw [hform j.1 _ hy_pos]
      dsimp only
      have hpow_exp : (1 / α) * (-α) = -1 := by field_simp [hα.ne']
      rw [Real.mul_rpow (Real.rpow_nonneg hd_pos.le _) hx_pos.le,
        ← Real.rpow_mul hd_pos.le, hpow_exp, Real.rpow_neg_one]
      ring
    have htail_eq :
        (rescaledSeq P X c α n j).real (RPlus.tailSet x hx_pos) = 1 - Real.exp (-u) := by
      rw [rescaledSeq_real_tailSet_eq P hX hc α j hx_pos
        (ae_pos_of_conditionH3 hH3' (hX j.1))
        (continuousOn_cdfSeq_of_conditionH3 hH3' j.1)]
      exact congrArg (1 - ·) (cdfSeq_eq_exp_neg_negLogCdf P X
        (cdfSeq_pos_of_conditionH3 hH3' j.1 hy_pos))
    have hc_ne : c j.1 ≠ 0 := (hc j.1).ne'
    have hd_ne : rowSum (arrayWeights c) n ≠ 0 := hd_pos.ne'
    have hu_prod : (rowSum (arrayWeights c) n / c j.1) * u = x ^ (-α) * (1 + δ j.1 y) := by
      rw [hu_eq]; field_simp [hc_ne, hd_ne]
    have hexp_rem :
        (rowSum (arrayWeights c) n / c j.1) * (1 - Real.exp (-u)) - x ^ (-α) =
          x ^ (-α) * δ j.1 y -
            (rowSum (arrayWeights c) n / c j.1) * (Real.exp (-u) - 1 + u) := by
      calc (rowSum (arrayWeights c) n / c j.1) * (1 - Real.exp (-u)) - x ^ (-α)
          = (rowSum (arrayWeights c) n / c j.1) * u -
              (rowSum (arrayWeights c) n / c j.1) * (Real.exp (-u) - 1 + u) - x ^ (-α) := by ring
        _ = x ^ (-α) * (1 + δ j.1 y) -
              (rowSum (arrayWeights c) n / c j.1) * (Real.exp (-u) - 1 + u) - x ^ (-α) := by
            rw [hu_prod]
        _ = x ^ (-α) * δ j.1 y -
              (rowSum (arrayWeights c) n / c j.1) * (Real.exp (-u) - 1 + u) := by ring
    rw [htail_eq, hexp_rem]
    have hx_rpow_le : x ^ (-α) ≤ a ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos ha hx (by linarith)
    have hterm1 : |x ^ (-α) * δ j.1 y| ≤
        a ^ (-α) * (⨆ (k : ℕ) (z : ℝ) (_ : (rowSum (arrayWeights c) n) ^ (1 / α) * a ≤ z),
          |δ k z|) := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
      exact mul_le_mul hx_rpow_le
        (abs_delta_le_iSup_of_conditionH3 hH3'
          (mul_pos (Real.rpow_pos_of_pos hd_pos _) ha) hy_ge)
        (abs_nonneg _) (Real.rpow_nonneg ha.le _)
    obtain ⟨hrem_nn, hrem_le⟩ := exp_neg_sub_one_add_bounds hu_pos.le
    have hu_le : u ≤ (c j.1 / rowSum (arrayWeights c) n) * a ^ (-α) * (1 + M₀) := by
      rw [hu_eq]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hx_rpow_le (div_nonneg (hc j.1).le hd_pos.le))
        (by linarith [(hbound j.1 y hy_pos).2])
        (by linarith [(hbound j.1 y hy_pos).1])
        (mul_nonneg (div_nonneg (hc j.1).le hd_pos.le) (Real.rpow_nonneg ha.le _))
    have h_rhs_nn : 0 ≤ (c j.1 / rowSum (arrayWeights c) n) * a ^ (-α) * (1 + M₀) :=
      mul_nonneg (mul_nonneg (div_nonneg (hc j.1).le hd_pos.le) (Real.rpow_nonneg ha.le _))
        (by linarith)
    have hterm2 : |(rowSum (arrayWeights c) n / c j.1) * (Real.exp (-u) - 1 + u)| ≤
        (rowMax (arrayWeights c) n / rowSum (arrayWeights c) n) *
          ((a ^ (-α) * (1 + M₀)) ^ 2 / 2) := by
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hd_pos.le (hc j.1).le) hrem_nn)]
      calc (rowSum (arrayWeights c) n / c j.1) * (Real.exp (-u) - 1 + u)
          ≤ (rowSum (arrayWeights c) n / c j.1) * (u ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hrem_le (div_nonneg hd_pos.le (hc j.1).le)
        _ ≤ (rowSum (arrayWeights c) n / c j.1) *
              (((c j.1 / rowSum (arrayWeights c) n) * a ^ (-α) * (1 + M₀)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sq_le_sq.mpr (by
              rw [abs_of_nonneg hu_pos.le, abs_of_nonneg h_rhs_nn]; exact hu_le))
              (by norm_num)) (div_nonneg hd_pos.le (hc j.1).le)
        _ = (c j.1 / rowSum (arrayWeights c) n) * ((a ^ (-α) * (1 + M₀)) ^ 2 / 2) := by
            field_simp [hc_ne, hd_ne]
        _ ≤ (rowMax (arrayWeights c) n / rowSum (arrayWeights c) n) *
              ((a ^ (-α) * (1 + M₀)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (le_rowMax (c := arrayWeights c) j) hd_pos.le)
              (by positivity)
    exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
  have hsup_nonneg : 0 ≤ ⨆ (j : Fin n) (x : ℝ) (hx : a ≤ x),
      |(rowSum (arrayWeights c) n / c j.1) *
        (rescaledSeq P X c α n j).real (RPlus.tailSet x (lt_of_lt_of_le ha hx)) - x ^ (-α)| := by
    refine Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun x ↦ ?_
    by_cases hx : a ≤ x
    · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · have : IsEmpty (a ≤ x) := ⟨hx⟩
      rw [Real.iSup_of_isEmpty]
  have hB_nonneg : 0 ≤ B n := by
    dsimp [B]
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.iSup_nonneg fun k ↦
      Real.iSup_nonneg fun y ↦ by
        by_cases hy : (rowSum (arrayWeights c) n) ^ (1 / α) * a ≤ y
        · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
        · have : IsEmpty ((rowSum (arrayWeights c) n) ^ (1 / α) * a ≤ y) := ⟨hy⟩
          rw [Real.iSup_of_isEmpty]))
      (mul_nonneg (div_nonneg (rowMax_nonneg (arrayWeights_pos hc) n) hd_pos.le) (by positivity))
  rw [Real.norm_of_nonneg hsup_nonneg]
  refine ciSup_le fun j ↦ ciSup_le fun x ↦ ?_
  by_cases hx : a ≤ x
  · have : Nonempty (a ≤ x) := ⟨hx⟩
    exact ciSup_le fun h ↦ h_pointwise j x h
  · have : IsEmpty (a ≤ x) := ⟨hx⟩
    rw [Real.iSup_of_isEmpty]; exact hB_nonneg

/-! ### 2. Uniform vague bounds from tail discrepancy and reduction to $\mathbf{H_2}$ -/

private lemma integral_sub_le_of_osc_tail {ν γ : Measure RPlus}
    [IsFiniteMeasureOnCompacts ν] [IsFiniteMeasureOnCompacts γ]
    {t : ℝ} (ht : 0 < t) {f : C_c(RPlus, ℝ)}
    (hsupp : tsupport f ⊆ RPlus.tailSet t ht) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, |f x| ≤ M)
    {N : ℕ} (hN : 0 < N) {osc : ℝ}
    (hosc : ∀ x y : RPlus, x ∈ RPlus.tailSet t ht → y ∈ RPlus.tailSet t ht →
      dist x y ≤ t⁻¹ / (N : ℝ) → |f x - f y| ≤ osc)
    {η : ℝ} (hη : 0 ≤ η)
    (htail : ∀ s : ℝ, (hs : 0 < s) → t ≤ s →
      |ν.real (RPlus.tailSet s hs) - γ.real (RPlus.tailSet s hs)| ≤ η) :
    |∫ x, f x ∂ν - ∫ x, f x ∂γ| ≤
      (ν.real (RPlus.tailSet t ht) + γ.real (RPlus.tailSet t ht)) * osc + 2 * (N : ℝ) * M * η := by
  let u : ℕ → ℝ := fun k ↦ (1 - (k : ℝ) / (N : ℝ)) * t⁻¹
  let tval : Fin N → ℝ := fun k ↦ (u k.1)⁻¹
  have htval_pos (k : Fin N) : 0 < tval k :=
    inv_pos.mpr (mul_pos (sub_pos.mpr
      ((div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr k.2))) (inv_pos.mpr ht))
  have htval_ge (k : Fin N) : t ≤ tval k := by
    dsimp [tval, u]
    rw [mul_inv, inv_inv]
    have hk_nn : 0 ≤ (k.1 : ℝ) / (N : ℝ) := by positivity
    have h1 : 1 ≤ (1 - (k.1 : ℝ) / (N : ℝ))⁻¹ :=
      (one_le_inv₀ (sub_pos.mpr
        ((div_lt_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_lt.mpr k.2)))).mpr (by linarith)
    nlinarith [ht.le]
  let bin : Fin N → Set RPlus := fun k ↦
    if hk : k.1 + 1 < N then
      RPlus.tailSet (tval k) (htval_pos k) \ RPlus.tailSet (tval ⟨k.1 + 1, hk⟩) (htval_pos _)
    else RPlus.tailSet (tval k) (htval_pos k)
  have hbin_meas (k : Fin N) : MeasurableSet (bin k) := by
    dsimp [bin]; split_ifs
    · exact (RPlus.measurableSet_tailSet _).diff (RPlus.measurableSet_tailSet _)
    · exact RPlus.measurableSet_tailSet _
  have hbin_sub (k : Fin N) : bin k ⊆ RPlus.tailSet t ht := by
    intro x hx
    have hmem_k : x ∈ RPlus.tailSet (tval k) (htval_pos k) := by
      dsimp [bin] at hx; split_ifs at hx
      · exact hx.1
      · exact hx
    rw [RPlus.mem_tailSet] at hmem_k ⊢
    exact (ENNReal.ofReal_le_ofReal (htval_ge k)).trans hmem_k
  have hbin_err (k : Fin N) : |ν.real (bin k) - γ.real (bin k)| ≤ 2 * η := by
    dsimp [bin]
    split_ifs with hk
    · have hsub_set : RPlus.tailSet (tval ⟨k.1 + 1, hk⟩) (htval_pos _) ⊆
          RPlus.tailSet (tval k) (htval_pos k) := by
        intro x hx
        rw [RPlus.mem_tailSet] at hx ⊢
        refine (ENNReal.ofReal_le_ofReal ?_).trans hx
        dsimp [tval, u]
        rw [mul_inv, inv_inv, mul_inv, inv_inv]
        refine mul_le_mul_of_nonneg_right ?_ ht.le
        refine inv_anti₀ (sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hN)).mpr
          (Nat.cast_lt.mpr hk))) ?_
        have hle : (k.1 : ℝ) / (N : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)
        linarith
      have hν_k : ν (RPlus.tailSet (tval k) (htval_pos k)) ≠ ⊤ :=
        (RPlus.isCompact_tailSet _).measure_lt_top.ne
      have hγ_k : γ (RPlus.tailSet (tval k) (htval_pos k)) ≠ ⊤ :=
        (RPlus.isCompact_tailSet _).measure_lt_top.ne
      rw [measureReal_sdiff hsub_set (RPlus.measurableSet_tailSet _) hν_k,
        measureReal_sdiff hsub_set (RPlus.measurableSet_tailSet _) hγ_k]
      have h1 := htail (tval k) (htval_pos k) (htval_ge k)
      have h2 := htail (tval ⟨k.1 + 1, hk⟩) (htval_pos _) (htval_ge _)
      let S₁ := RPlus.tailSet (tval k) (htval_pos k)
      let S₂ := RPlus.tailSet (tval ⟨k.1 + 1, hk⟩) (htval_pos _)
      have hsplit : (ν.real S₁ - ν.real S₂) - (γ.real S₁ - γ.real S₂) =
          (ν.real S₁ - γ.real S₁) - (ν.real S₂ - γ.real S₂) := by ring
      rw [hsplit]
      linarith [abs_sub (ν.real S₁ - γ.real S₁) (ν.real S₂ - γ.real S₂)]
    · linarith [htail (tval k) (htval_pos k) (htval_ge k)]
  let step : RPlus → ℝ := fun x ↦
    ∑ k : Fin N, f (RPlus.ofReal (htval_pos k)) * (bin k).indicator 1 x
  have h_inv_tail (m : ℕ) (hm : m < N) (x : RPlus) :
      x ∈ RPlus.tailSet (tval ⟨m, hm⟩) (htval_pos ⟨m, hm⟩) ↔
        (RPlus.invToReal x : ℝ) ≤ u m := by
    have h1 : x ∈ RPlus.tailSet (tval ⟨m, hm⟩) (htval_pos ⟨m, hm⟩) ↔
        RPlus.invToReal x ∈ RPlus.invToReal ''
          RPlus.tailSet (tval ⟨m, hm⟩) (htval_pos ⟨m, hm⟩) :=
      ⟨fun h ↦ mem_image_of_mem _ h, fun ⟨w, hw, hwz⟩ ↦ RPlus.invToReal_injective hwz ▸ hw⟩
    rw [RPlus.image_invToReal_tailSet] at h1
    have h_inv : (tval ⟨m, hm⟩)⁻¹ = u m := inv_inv _
    rwa [h_inv] at h1
  have hstep_close (x : RPlus) :
      |f x - step x| ≤ (RPlus.tailSet t ht).indicator (fun _ ↦ osc) x := by
    by_cases hx : x ∈ RPlus.tailSet t ht
    · rw [indicator_of_mem hx]
      have hx_inv : (RPlus.invToReal x : ℝ) ≤ t⁻¹ := by
        have hmem : RPlus.invToReal x ∈ RPlus.invToReal '' RPlus.tailSet t ht :=
          mem_image_of_mem _ hx
        rwa [RPlus.image_invToReal_tailSet] at hmem
      let r_inv := (RPlus.invToReal x : ℝ)
      let idx := min (N - 1) (Nat.floor ((t⁻¹ - r_inv) * (N : ℝ) / t⁻¹))
      have hidx_lt : idx < N := Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN zero_lt_one)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
      have hk₀_mem : x ∈ bin ⟨idx, hidx_lt⟩ := by
        have hle_u : r_inv ≤ u idx := by
          dsimp [u]
          have hidx_le : (idx : ℝ) ≤ (t⁻¹ - r_inv) * (N : ℝ) / t⁻¹ :=
            (Nat.cast_le.mpr (min_le_right _ _)).trans
              (Nat.floor_le (div_nonneg (mul_nonneg (sub_nonneg.mpr hx_inv) hN_pos.le)
                htinv_pos.le))
          have h1 : (idx : ℝ) / (N : ℝ) ≤ (t⁻¹ - r_inv) / t⁻¹ := by
            rw [div_le_div_iff₀ hN_pos htinv_pos]
            have h2 := (le_div_iff₀ htinv_pos).mp hidx_le
            nlinarith
          have h2 : (t⁻¹ - r_inv) / t⁻¹ = 1 - r_inv / t⁻¹ := by field_simp [htinv_pos.ne']
          have h5 : r_inv / t⁻¹ ≤ 1 - (idx : ℝ) / (N : ℝ) := by linarith
          calc r_inv = (r_inv / t⁻¹) * t⁻¹ := by field_simp [htinv_pos.ne']
            _ ≤ (1 - (idx : ℝ) / (N : ℝ)) * t⁻¹ := mul_le_mul_of_nonneg_right h5 htinv_pos.le
        dsimp [bin]
        split_ifs with hk_last
        · refine ⟨(h_inv_tail idx hidx_lt x).mpr hle_u, ?_⟩
          rw [h_inv_tail (idx + 1) hk_last x, not_le]
          have heq_min : idx = Nat.floor ((t⁻¹ - r_inv) * (N : ℝ) / t⁻¹) := by
            have hlt_sub : idx < N - 1 := by omega
            dsimp [idx] at hlt_sub ⊢; exact min_eq_right (by omega)
          have hlt_floor : (t⁻¹ - r_inv) * (N : ℝ) / t⁻¹ < ((idx + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add_one, heq_min]; exact Nat.lt_floor_add_one _
          dsimp [u]
          have h1 : (t⁻¹ - r_inv) / t⁻¹ < ((idx + 1 : ℕ) : ℝ) / (N : ℝ) := by
            rw [div_lt_div_iff₀ htinv_pos hN_pos]
            have h2 := (div_lt_iff₀ htinv_pos).mp hlt_floor
            nlinarith
          have h2 : (t⁻¹ - r_inv) / t⁻¹ = 1 - r_inv / t⁻¹ := by field_simp [htinv_pos.ne']
          have h3 : 1 - ((idx + 1 : ℕ) : ℝ) / (N : ℝ) < r_inv / t⁻¹ := by linarith
          calc (1 - ((idx + 1 : ℕ) : ℝ) / (N : ℝ)) * t⁻¹
              < (r_inv / t⁻¹) * t⁻¹ := mul_lt_mul_of_pos_right h3 htinv_pos
            _ = r_inv := by field_simp [htinv_pos.ne']
        · exact (h_inv_tail idx hidx_lt x).mpr hle_u
      have hk₀_uniq (k : Fin N) (hk : x ∈ bin k) : k = ⟨idx, hidx_lt⟩ := by
        ext; by_contra hne
        have h_ord (a b : Fin N) (hab : a.1 < b.1) (ha_in : x ∈ bin a) (hb_in : x ∈ bin b) :
            False := by
          have ha_lt : a.1 + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hab) b.2
          have h1 : u (a.1 + 1) < r_inv := by
            dsimp [bin] at ha_in
            rw [dite_eq_left ha_lt, Set.mem_sdiff, h_inv_tail (a.1 + 1) ha_lt x, not_le] at ha_in
            exact ha_in.2
          have h2 : r_inv ≤ u b.1 := by
            have hb_top : x ∈ RPlus.tailSet (tval b) (htval_pos b) := by
              dsimp [bin] at hb_in; split_ifs at hb_in
              · exact hb_in.1
              · exact hb_in
            exact (h_inv_tail b.1 b.2 x).mp hb_top
          have h3 : u b.1 ≤ u (a.1 + 1) := by
            dsimp [u]
            refine mul_le_mul_of_nonneg_right ?_ htinv_pos.le
            have hle : ((a.1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤ (b.1 : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hab))
                (Nat.cast_nonneg _)
            linarith
          linarith
        rcases lt_trichotomy k.1 idx with hlt | heq | hgt
        · exact h_ord k ⟨idx, hidx_lt⟩ hlt hk hk₀_mem
        · exact hne heq
        · exact h_ord ⟨idx, hidx_lt⟩ k hgt hk₀_mem hk
      have hstep_x : step x = f (RPlus.ofReal (htval_pos ⟨idx, hidx_lt⟩)) := by
        dsimp [step]
        rw [Finset.sum_eq_single ⟨idx, hidx_lt⟩]
        · simp [hk₀_mem]
        · intro k _ hkne
          have hnot : x ∉ bin k := fun hm ↦ hkne (hk₀_uniq k hm)
          simp [hnot]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hstep_x]
      have hdist_le : dist x (RPlus.ofReal (htval_pos ⟨idx, hidx_lt⟩)) ≤ t⁻¹ / (N : ℝ) := by
        rw [RPlus.dist_eq, RPlus.val_ofReal,
          ← ENNReal.ofReal_inv_of_pos (htval_pos ⟨idx, hidx_lt⟩),
          ENNReal.toReal_ofReal (inv_nonneg.mpr (htval_pos ⟨idx, hidx_lt⟩).le)]
        have h_u_eq : (tval ⟨idx, hidx_lt⟩)⁻¹ = u idx := inv_inv _
        rw [h_u_eq]
        have hx_le_u : x.val⁻¹.toReal ≤ u idx := by
          have hmem : x ∈ RPlus.tailSet (tval ⟨idx, hidx_lt⟩) (htval_pos ⟨idx, hidx_lt⟩) := by
            dsimp [bin] at hk₀_mem; split_ifs at hk₀_mem
            · exact hk₀_mem.1
            · exact hk₀_mem
          exact (h_inv_tail idx hidx_lt x).mp hmem
        rw [abs_of_nonpos (sub_nonpos.mpr hx_le_u), neg_sub]
        have hu_le : u idx ≤ t⁻¹ / (N : ℝ) + x.val⁻¹.toReal := by
          by_cases hk_last : idx + 1 < N
          · have hnot_in : x ∉ RPlus.tailSet (tval ⟨idx + 1, hk_last⟩) (htval_pos _) := by
              dsimp [bin] at hk₀_mem
              rw [dite_eq_left hk_last] at hk₀_mem
              exact hk₀_mem.2
            rw [h_inv_tail (idx + 1) hk_last x, not_le] at hnot_in
            have hdiff_u : u idx - u (idx + 1) = t⁻¹ / (N : ℝ) := by
              dsimp [u]; push_cast; field_simp [hN_pos.ne']; ring
            have hxr : (RPlus.invToReal x : ℝ) = x.val⁻¹.toReal := rfl
            linarith
          · have hk_eq : idx + 1 = N := by omega
            have hu_eq' : u idx = t⁻¹ / (N : ℝ) := by
              dsimp [u]
              have hk_cast : (idx : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hk_eq
              have hk_sub : (N : ℝ) - (idx : ℝ) = 1 := by linarith
              calc (1 - (idx : ℝ) / (N : ℝ)) * t⁻¹
                  = (((N : ℝ) - (idx : ℝ)) / (N : ℝ)) * t⁻¹ := by field_simp [hN_pos.ne']
                _ = (1 / (N : ℝ)) * t⁻¹ := by rw [hk_sub]
                _ = t⁻¹ / (N : ℝ) := by ring
            have hx_nn : 0 ≤ x.val⁻¹.toReal := ENNReal.toReal_nonneg
            linarith
        linarith
      have hpt_mem : RPlus.ofReal (htval_pos ⟨idx, hidx_lt⟩) ∈ RPlus.tailSet t ht := by
        rw [RPlus.ofReal_mem_tailSet_iff]; exact htval_ge ⟨idx, hidx_lt⟩
      exact hosc x _ hx hpt_mem hdist_le
    · rw [indicator_of_notMem hx]
      have hfx0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hsupp hmem)
      have hstep0 : step x = 0 := by
        dsimp [step]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hnot : x ∉ bin k := fun hm ↦ hx (hbin_sub k hm)
        simp [hnot]
      rw [hfx0, hstep0, sub_self, abs_zero]
  have h_int_step (μ : Measure RPlus) [IsFiniteMeasureOnCompacts μ] :
      ∫ x, step x ∂μ = ∑ k : Fin N, f (RPlus.ofReal (htval_pos k)) * μ.real (bin k) := by
    have hintk (k : Fin N) :
        Integrable (fun x ↦ f (RPlus.ofReal (htval_pos k)) * (bin k).indicator 1 x) μ :=
      ((integrable_indicator_iff (hbin_meas k)).mpr (integrableOn_const
        (hs := ((RPlus.isCompact_tailSet ht).measure_lt_top.trans_le'
          (measure_mono (hbin_sub k))).ne))).const_mul _
    dsimp [step]
    rw [integral_finsetSum _ fun k _ ↦ hintk k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, integral_indicator_one (hbin_meas k)]
  have h_step_diff : |∫ x, step x ∂ν - ∫ x, step x ∂γ| ≤ 2 * (N : ℝ) * M * η := by
    rw [h_int_step ν, h_int_step γ, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin N, (f (RPlus.ofReal (htval_pos k)) * ν.real (bin k) -
          f (RPlus.ofReal (htval_pos k)) * γ.real (bin k))|
        ≤ ∑ k : Fin N, |f (RPlus.ofReal (htval_pos k)) * ν.real (bin k) -
            f (RPlus.ofReal (htval_pos k)) * γ.real (bin k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (M * (2 * η)) := Finset.sum_le_sum fun k _ ↦ by
          rw [← mul_sub, abs_mul]; exact mul_le_mul (hbound _) (hbin_err k) (abs_nonneg _) hM
      _ = 2 * (N : ℝ) * M * η := by simp; ring
  have h_approx (μ : Measure RPlus) [IsFiniteMeasureOnCompacts μ] :
      |∫ x, f x ∂μ - ∫ x, step x ∂μ| ≤ μ.real (RPlus.tailSet t ht) * osc := by
    have hf_int : Integrable f μ :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hs_int : Integrable step μ := by
      dsimp [step]
      refine integrable_finsetSum _ fun k _ ↦ ((integrable_indicator_iff (hbin_meas k)).mpr
        (integrableOn_const (hs := ((RPlus.isCompact_tailSet ht).measure_lt_top.trans_le'
          (measure_mono (hbin_sub k))).ne))).const_mul _
    have hind_int : Integrable ((RPlus.tailSet t ht).indicator (fun _ ↦ osc)) μ :=
      (integrable_indicator_iff (RPlus.measurableSet_tailSet ht)).mpr
        (integrableOn_const (hs := (RPlus.isCompact_tailSet ht).measure_lt_top.ne))
    rw [← integral_sub hf_int hs_int]
    calc |∫ x, (f x - step x) ∂μ|
        ≤ ∫ x, |f x - step x| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, (RPlus.tailSet t ht).indicator (fun _ ↦ osc) x ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hind_int
            (ae_of_all _ hstep_close)
      _ = μ.real (RPlus.tailSet t ht) * osc := by
          rw [integral_indicator_const _ (RPlus.measurableSet_tailSet ht), smul_eq_mul]
  have h1 := h_approx ν
  have h2 := h_approx γ
  rw [abs_sub_comm (∫ x, f x ∂γ)] at h2
  linarith [abs_sub_le (∫ x, f x ∂ν) (∫ x, step x ∂ν) (∫ x, f x ∂γ),
    abs_sub_le (∫ x, step x ∂ν) (∫ x, step x ∂γ) (∫ x, f x ∂γ)]

private lemma tail_error_le_iSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 < t) {n : ℕ} (j : Fin n) {s : ℝ} (hts : t ≤ s) :
    |(rowSum (arrayWeights c) n / c j.1) *
      (rescaledSeq P X c α n j).real (RPlus.tailSet s (lt_of_lt_of_le ht hts)) - s ^ (-α)| ≤
    ⨆ (i : Fin n) (x : ℝ) (hx : t ≤ x),
      |(rowSum (arrayWeights c) n / c i.1) *
        (rescaledSeq P X c α n i).real (RPlus.tailSet x (lt_of_lt_of_le ht hx)) - x ^ (-α)| := by
  have hd_pos : 0 < rowSum (arrayWeights c) n := rowSum_pos (arrayWeights_pos hc) j.pos
  let err (i : Fin n) (x : ℝ) (hx : t ≤ x) : ℝ :=
    |(rowSum (arrayWeights c) n / c i.1) *
      (rescaledSeq P X c α n i).real (RPlus.tailSet x (lt_of_lt_of_le ht hx)) - x ^ (-α)|
  let M : ℝ := 1 + t ^ (-α) + ∑ i : Fin n, rowSum (arrayWeights c) n / c i.1
  have hM_nn : 0 ≤ M := add_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg ht.le _))
    (Finset.sum_nonneg fun (i : Fin n) _ ↦ div_nonneg hd_pos.le (hc i.1).le)
  have hub (i : Fin n) (x : ℝ) (hx : t ≤ x) : err i x hx ≤ M := by
    have hx_pos : 0 < x := lt_of_lt_of_le ht hx
    have : IsProbabilityMeasure (rescaledSeq P X c α n i) :=
      isProbabilityMeasure_rescaledSeq P hX c α n i
    have h1 : (rowSum (arrayWeights c) n / c i.1) *
        (rescaledSeq P X c α n i).real (RPlus.tailSet x hx_pos) ≤
        rowSum (arrayWeights c) n / c i.1 :=
      mul_le_of_le_one_right (div_nonneg hd_pos.le (hc i.1).le) measureReal_le_one
    have h2 : rowSum (arrayWeights c) n / c i.1 ≤
        ∑ k : Fin n, rowSum (arrayWeights c) n / c k.1 :=
      Finset.single_le_sum (fun (k : Fin n) _ ↦ div_nonneg hd_pos.le (hc k.1).le)
        (Finset.mem_univ i)
    have h3 : x ^ (-α) ≤ t ^ (-α) := Real.rpow_le_rpow_of_nonpos ht hx (by linarith)
    have h4 : 0 ≤ (rowSum (arrayWeights c) n / c i.1) *
        (rescaledSeq P X c α n i).real (RPlus.tailSet x hx_pos) :=
      mul_nonneg (div_nonneg hd_pos.le (hc i.1).le) measureReal_nonneg
    have h5 : 0 ≤ x ^ (-α) := Real.rpow_nonneg hx_pos.le _
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [Finset.sum_nonneg (s := Finset.univ) fun (k : Fin n) _ ↦
        div_nonneg hd_pos.le (hc k.1).le]
    · linarith [Real.rpow_nonneg ht.le (-α)]
  have hx_ub (i : Fin n) (x : ℝ) : (⨆ (hx : t ≤ x), err i x hx) ≤ M := by
    by_cases hx : t ≤ x
    · have : Nonempty (t ≤ x) := ⟨hx⟩; exact ciSup_le fun h ↦ hub i x h
    · have : IsEmpty (t ≤ x) := ⟨hx⟩; rw [Real.iSup_of_isEmpty]; exact hM_nn
  have hx_bdd (i : Fin n) : BddAbove (Set.range fun x : ℝ ↦ ⨆ (hx : t ≤ x), err i x hx) :=
    ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ hx_ub i x⟩
  have hi_bdd :
      BddAbove (Set.range fun i : Fin n ↦ ⨆ (x : ℝ) (hx : t ≤ x), err i x hx) :=
    ⟨M, fun _ ⟨i, hi⟩ ↦ hi ▸ ciSup_le (hx_ub i)⟩
  have : Nonempty (t ≤ s) := ⟨hts⟩
  change err j s hts ≤ ⨆ (i : Fin n) (x : ℝ) (hx : t ≤ x), err i x hx
  calc err j s hts = ⨆ (_ : t ≤ s), err j s hts := ciSup_const.symm
    _ ≤ ⨆ (x : ℝ) (hx : t ≤ x), err j x hx := le_ciSup (hx_bdd j) s
    _ ≤ ⨆ (i : Fin n) (x : ℝ) (hx : t ≤ x), err i x hx := le_ciSup hi_bdd j

private lemma integral_sub_le_of_tail_and_osc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {α : ℝ} (hα : 0 < α)
    {t : ℝ} (ht : 0 < t) {f : C_c(RPlus, ℝ)}
    (hsupp : tsupport f ⊆ RPlus.tailSet t ht) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x, |f x| ≤ M)
    {N : ℕ} (hN : 0 < N) {osc : ℝ} (hosc_nn : 0 ≤ osc)
    (hosc : ∀ x y : RPlus, x ∈ RPlus.tailSet t ht → y ∈ RPlus.tailSet t ht →
      dist x y ≤ t⁻¹ / (N : ℝ) → |f x - f y| ≤ osc)
    {n : ℕ} (j : Fin n)
    (hη_le_one : (⨆ (i : Fin n) (x : ℝ) (hx : t ≤ x),
      |(rowSum (arrayWeights c) n / c i.1) *
        (rescaledSeq P X c α n i).real (RPlus.tailSet x (lt_of_lt_of_le ht hx)) - x ^ (-α)|) ≤ 1) :
    |(rowSum (arrayWeights c) n / c j.1) * ∫ x, f x ∂(rescaledSeq P X c α n j) -
      ∫ x, f x ∂(paretoIntensityMeasure α hα : Measure RPlus)| ≤
      (2 * t ^ (-α) + 1) * osc + 2 * (N : ℝ) * M *
        (⨆ (i : Fin n) (x : ℝ) (hx : t ≤ x),
          |(rowSum (arrayWeights c) n / c i.1) *
            (rescaledSeq P X c α n i).real (RPlus.tailSet x (lt_of_lt_of_le ht hx)) -
              x ^ (-α)|) := by
  let γ := paretoIntensityMeasure α hα
  have : IsLocallyFiniteMeasure (γ : Measure RPlus) := γ.prop
  have : IsProbabilityMeasure (rescaledSeq P X c α n j) :=
    isProbabilityMeasure_rescaledSeq P hX c α n j
  have hd_pos : 0 < rowSum (arrayWeights c) n := rowSum_pos (arrayWeights_pos hc) j.pos
  let r_scale := Real.toNNReal (rowSum (arrayWeights c) n / c j.1)
  have hr_coe : (r_scale : ℝ) = rowSum (arrayWeights c) n / c j.1 :=
    Real.coe_toNNReal _ (div_nonneg hd_pos.le (hc j.1).le)
  let ν : Measure RPlus := r_scale • rescaledSeq P X c α n j
  let η : ℝ := ⨆ (i : Fin n) (x : ℝ) (hx : t ≤ x),
    |(rowSum (arrayWeights c) n / c i.1) *
      (rescaledSeq P X c α n i).real (RPlus.tailSet x (lt_of_lt_of_le ht hx)) - x ^ (-α)|
  have hη_nn : 0 ≤ η := by
    refine Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun x ↦ ?_
    by_cases hx : t ≤ x
    · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · have : IsEmpty (t ≤ x) := ⟨hx⟩; rw [Real.iSup_of_isEmpty]
  have h_tail_s (s : ℝ) (hs : 0 < s) (hts : t ≤ s) :
      |ν.real (RPlus.tailSet s hs) - (γ : Measure RPlus).real (RPlus.tailSet s hs)| ≤ η := by
    have hν_s : ν.real (RPlus.tailSet s hs) =
        (rowSum (arrayWeights c) n / c j.1) *
          (rescaledSeq P X c α n j).real (RPlus.tailSet s hs) := by
      simp [ν, measureReal_def, smul_apply, hr_coe]
    rw [hν_s, paretoIntensityMeasure_real_tailSet hα hs]
    exact tail_error_le_iSup hX hc hα ht j hts
  have hint_ν : ∫ x, f x ∂ν =
      (rowSum (arrayWeights c) n / c j.1) * ∫ x, f x ∂(rescaledSeq P X c α n j) := by
    simp [ν, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hr_coe]
  rw [← hint_ν]
  have h_est := integral_sub_le_of_osc_tail ht hsupp hM hbound hN hosc hη_nn h_tail_s
  have hν_t_le : ν.real (RPlus.tailSet t ht) ≤ t ^ (-α) + 1 := by
    have ht_err := h_tail_s t ht le_rfl
    rw [paretoIntensityMeasure_real_tailSet hα ht] at ht_err
    linarith [(abs_le.mp ht_err).2, hη_le_one]
  have hγ_t : (γ : Measure RPlus).real (RPlus.tailSet t ht) = t ^ (-α) :=
    paretoIntensityMeasure_real_tailSet hα ht
  have h1 : (ν.real (RPlus.tailSet t ht) + (γ : Measure RPlus).real (RPlus.tailSet t ht)) *
      osc ≤ (2 * t ^ (-α) + 1) * osc :=
    mul_le_mul_of_nonneg_right (by linarith) hosc_nn
  exact h_est.trans (add_le_add_left h1 _)

/-- **Uniform vague convergence over bounded $L$-Lipschitz test functions**: under
$\mathbf{H_1}$ and $\mathbf{H_3}$ with $r(x) = x^{-\alpha}$, for every $t > 0$ and $L \ge 0$,
$\frac{d_n}{c_j} \mathcal{P}_{n,j} \to \gamma$ vaguely, uniformly in $j \le n$ and uniformly over
all $L$-Lipschitz functions $f \in C_c(\mathbb{R}_+, \mathbb{R})$ with
$\mathrm{tsupport}(f) \subseteq [t, \infty]$ and $\|f\|_\infty \le 1$. -/
theorem tendsto_uniformLipschitzVagueError_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ)
    {t : ℝ} (ht : 0 < t) {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun n ↦
      ⨆ (f : C_c(RPlus, ℝ))
        (_ : tsupport f ⊆ RPlus.tailSet t ht ∧ (∀ x, |f x| ≤ 1) ∧
          (∀ x y, |f x - f y| ≤ L * dist x y)),
        ⨆ j : Fin n,
          |(rowSum (arrayWeights c) n / c j.1) * ∫ x, f x ∂(rescaledSeq P X c α n j) -
            ∫ x, f x ∂(paretoIntensityMeasure α hα : Measure RPlus)|)
      atTop (𝓝 0) := by
  let γ := paretoIntensityMeasure α hα
  let P_lip : C_c(RPlus, ℝ) → Prop := fun f ↦
    tsupport f ⊆ RPlus.tailSet t ht ∧ (∀ x, |f x| ≤ 1) ∧ (∀ x y, |f x - f y| ≤ L * dist x y)
  have htail := tendsto_uniformTailError_of_conditionH3 hX hc hH1 hα hH3 ht
  rw [Metric.tendsto_nhds] at htail ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * t ^ (-α) + 1) * (L * t⁻¹) / (ε / 2))
  have hN_pos : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have hnn : 0 ≤ (2 * t ^ (-α) + 1) * (L * t⁻¹) / (ε / 2) := by positivity
    linarith
  have hη_pos : 0 < min 1 ((ε / 4) / (2 * (N : ℝ))) := by positivity
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htail _ hη_pos)
  refine eventually_atTop.mpr ⟨max M₀ 1, fun n hn ↦ ?_⟩
  have hn_M₀ : M₀ ≤ n := (le_max_left M₀ 1).trans hn
  have hn_pos : 0 < n := Nat.succ_le_iff.mp ((le_max_right M₀ 1).trans hn)
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let η : ℝ := ⨆ (j : Fin n) (x : ℝ) (hx : t ≤ x),
    |(rowSum (arrayWeights c) n / c j.1) *
      (rescaledSeq P X c α n j).real (RPlus.tailSet x (lt_of_lt_of_le ht hx)) - x ^ (-α)|
  have hη_nn : 0 ≤ η := by
    refine Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun x ↦ ?_
    by_cases hx : t ≤ x
    · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · have : IsEmpty (t ≤ x) := ⟨hx⟩; rw [Real.iSup_of_isEmpty]
  have hη_lt : η < min 1 ((ε / 4) / (2 * (N : ℝ))) := by
    have h1 := hM₀ n hn_M₀; rw [Real.dist_eq, sub_zero, abs_of_nonneg hη_nn] at h1; exact h1
  have h_bound (f : C_c(RPlus, ℝ)) (hf : P_lip f) (j : Fin n) :
      |(rowSum (arrayWeights c) n / c j.1) * ∫ x, f x ∂(rescaledSeq P X c α n j) -
        ∫ x, f x ∂(γ : Measure RPlus)| ≤ 3 * ε / 4 := by
    have h_est := integral_sub_le_of_tail_and_osc hX hc hα ht hf.1 zero_le_one hf.2.1 hN_pos
      (by positivity) (fun x y _ _ hdist ↦ (hf.2.2 x y).trans
        (mul_le_mul_of_nonneg_left hdist hL)) j (lt_of_lt_of_le hη_lt (min_le_left _ _)).le
    have hterm1 : (2 * t ^ (-α) + 1) * (L * (t⁻¹ / (N : ℝ))) ≤ ε / 2 := by
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h1 := (div_lt_iff₀ (half_pos hε)).mp hN
      rw [show (2 * t ^ (-α) + 1) * (L * (t⁻¹ / (N : ℝ))) =
        (2 * t ^ (-α) + 1) * (L * t⁻¹) / (N : ℝ) by ring, div_le_iff₀ hN_posR]
      linarith
    have hterm2 : 2 * (N : ℝ) * 1 * η ≤ ε / 4 := by
      have h1 : η ≤ (ε / 4) / (2 * (N : ℝ)) := (lt_of_lt_of_le hη_lt (min_le_right _ _)).le
      have hN_posR : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 hN_posR.le
      rw [mul_div_cancel₀ _ hN_posR.ne'] at h2
      linarith
    linarith
  have h_sup_le : (⨆ (f : C_c(RPlus, ℝ)) (_ : P_lip f), ⨆ j : Fin n,
      |(rowSum (arrayWeights c) n / c j.1) * ∫ x, f x ∂(rescaledSeq P X c α n j) -
        ∫ x, f x ∂(γ : Measure RPlus)|) ≤ 3 * ε / 4 := by
    refine ciSup_le fun f ↦ ?_
    by_cases hf : P_lip f
    · have : Nonempty (P_lip f) := ⟨hf⟩
      exact ciSup_le fun _ ↦ ciSup_le fun j ↦ h_bound f hf j
    · have : IsEmpty (P_lip f) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]; positivity
  have h_sup_nn : 0 ≤ ⨆ (f : C_c(RPlus, ℝ)) (_ : P_lip f), ⨆ j : Fin n,
      |(rowSum (arrayWeights c) n / c j.1) * ∫ x, f x ∂(rescaledSeq P X c α n j) -
        ∫ x, f x ∂(γ : Measure RPlus)| := by
    refine Real.iSup_nonneg fun f ↦ ?_
    by_cases hf : P_lip f
    · exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · have : IsEmpty (P_lip f) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]
  rw [Real.dist_eq, sub_zero]
  dsimp only [γ, P_lip] at h_sup_le h_sup_nn
  rw [abs_of_nonneg h_sup_nn]
  linarith

/-! ### 3. Unconditional slice-vague convergence and point process limit under $\mathbf{H_3}$ -/

/-- **Unconditional slice-vague convergence under $\mathbf{H_1}$ and $\mathbf{H_3}$**:
for every $h \in C_c([0, 1] \times \mathbb{R}_+, \mathbb{R})$,
$\sup_{j \le n} \left|\frac{d_n}{c_j} \int h(j/n, x)\,\mathcal{P}_{n,j}(dx) -
\int h(j/n, x)\,\gamma(dx)\right| \to 0$
as $n \to \infty$ directly from $\mathbf{H_1}$ and $\mathbf{H_3}$ (via uniform continuity of $h$
on $[0, 1] \times [a, \infty]$), without requiring any extra uniform vague assumption. -/
theorem tendsto_sliceVague_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ)
    (h : C_c(I × RPlus, ℝ)) :
    Tendsto (fun n ↦ ⨆ j : Fin n,
      |(rowSum (arrayWeights c) n / c j.1) * ∫ x, h (gridPoint n j, x) ∂(rescaledSeq P X c α n j) -
        ∫ x, h (gridPoint n j, x) ∂(paretoIntensityMeasure α hα : Measure RPlus)|)
      atTop (𝓝 0) := by
  obtain ⟨a, ha, hsub⟩ :=
    RPlus.exists_pos_subset_univ_prod_tailSet_of_isCompact h.hasCompactSupport
  have hK_compact : IsCompact ((Set.univ : Set I) ×ˢ RPlus.tailSet a ha) :=
    isCompact_univ.prod (RPlus.isCompact_tailSet ha)
  have hcomp_img : IsCompact ((fun p ↦ |h p|) '' ((Set.univ : Set I) ×ˢ RPlus.tailSet a ha)) :=
    hK_compact.image (continuous_abs.comp h.continuous)
  obtain ⟨M₀, hM₀_ub⟩ := hcomp_img.bddAbove
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hh_bound : ∀ p : I × RPlus, |h p| ≤ M := by
    intro p
    by_cases hp : p ∈ (Set.univ : Set I) ×ˢ RPlus.tailSet a ha
    · exact (hM₀_ub (mem_image_of_mem _ hp)).trans (le_max_left M₀ 1)
    · have h0 : h p = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hp (hsub hm)
      rw [h0, abs_zero]; exact hM_pos.le
  have htail := tendsto_uniformTailError_of_conditionH3 hX hc hH1 hα hH3 ha
  rw [Metric.tendsto_nhds] at htail ⊢
  intro ε hε
  have hh_ucont : UniformContinuousOn h ((Set.univ : Set I) ×ˢ RPlus.tailSet a ha) :=
    hK_compact.uniformContinuousOn_of_continuous h.continuous.continuousOn
  let osc := (ε / 2) / (2 * a ^ (-α) + 1)
  have hosc_pos : 0 < osc := by positivity
  obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.mp hh_ucont osc hosc_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (a⁻¹ / δu)
  have hN_pos : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have hnn : 0 ≤ a⁻¹ / δu := by positivity
    linarith
  have hη_pos : 0 < min 1 ((ε / 4) / (2 * (N : ℝ) * M)) := by positivity
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (htail _ hη_pos)
  refine eventually_atTop.mpr ⟨max M₁ 1, fun n hn ↦ ?_⟩
  have hn_M₁ : M₁ ≤ n := (le_max_left M₁ 1).trans hn
  have hn_pos : 0 < n := Nat.succ_le_iff.mp ((le_max_right M₁ 1).trans hn)
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let η : ℝ := ⨆ (j : Fin n) (x : ℝ) (hx : a ≤ x),
    |(rowSum (arrayWeights c) n / c j.1) *
      (rescaledSeq P X c α n j).real (RPlus.tailSet x (lt_of_lt_of_le ha hx)) - x ^ (-α)|
  have hη_nn : 0 ≤ η := by
    refine Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun x ↦ ?_
    by_cases hx : a ≤ x
    · exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
    · have : IsEmpty (a ≤ x) := ⟨hx⟩; rw [Real.iSup_of_isEmpty]
  have hη_lt : η < min 1 ((ε / 4) / (2 * (N : ℝ) * M)) := by
    have h1 := hM₁ n hn_M₁; rw [Real.dist_eq, sub_zero, abs_of_nonneg hη_nn] at h1; exact h1
  have h_j (j : Fin n) :
      |(rowSum (arrayWeights c) n / c j.1) * ∫ x, h (gridPoint n j, x) ∂(rescaledSeq P X c α n j) -
        ∫ x, h (gridPoint n j, x) ∂(paretoIntensityMeasure α hα : Measure RPlus)| ≤ 3 * ε / 4 := by
    have hsupp_sub : Function.support (fun x ↦ h (gridPoint n j, x)) ⊆ RPlus.tailSet a ha := by
      intro x hx; by_contra hnot
      have h0 : h (gridPoint n j, x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hsub hm).2
      exact hx h0
    let fj : C_c(RPlus, ℝ) :=
      { toFun := fun x ↦ h (gridPoint n j, x)
        continuous_toFun := h.continuous.comp (continuous_const.prodMk continuous_id)
        hasCompactSupport' :=
          HasCompactSupport.of_support_subset_isCompact (RPlus.isCompact_tailSet ha) hsupp_sub }
    have hfj_supp : tsupport fj ⊆ RPlus.tailSet a ha :=
      (RPlus.isClosed_tailSet ha).closure_subset_iff.mpr hsupp_sub
    have h_osc_fj (x y : RPlus) (hx : x ∈ RPlus.tailSet a ha) (hy : y ∈ RPlus.tailSet a ha)
        (hdist : dist x y ≤ a⁻¹ / (N : ℝ)) : |fj x - fj y| ≤ osc := by
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have h1 : a⁻¹ / (N : ℝ) < δu := by
        rw [div_lt_iff₀ hN_posR]; linarith [(div_lt_iff₀ hδu_pos).mp hN]
      have hdist_prod : dist (gridPoint n j, x) (gridPoint n j, y) < δu := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact lt_of_le_of_lt hdist h1
      exact (hδu (gridPoint n j, x) ⟨trivial, hx⟩ (gridPoint n j, y) ⟨trivial, hy⟩ hdist_prod).le
    have h_est := integral_sub_le_of_tail_and_osc hX hc hα ha hfj_supp hM_pos.le
      (fun x ↦ hh_bound _) hN_pos hosc_pos.le h_osc_fj j
      (lt_of_lt_of_le hη_lt (min_le_left _ _)).le
    have h1 : (2 * a ^ (-α) + 1) * osc = ε / 2 :=
      mul_div_cancel₀ (ε / 2) (by positivity : 2 * a ^ (-α) + 1 ≠ 0)
    have h2 : 2 * (N : ℝ) * M * η ≤ ε / 4 := by
      have h1' : η ≤ (ε / 4) / (2 * (N : ℝ) * M) := (lt_of_lt_of_le hη_lt (min_le_right _ _)).le
      have hNM_pos : (0 : ℝ) < 2 * (N : ℝ) * M := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1' hNM_pos.le
      rw [mul_div_cancel₀ _ hNM_pos.ne'] at h3; exact h3
    exact h_est.trans (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  exact lt_of_le_of_lt (ciSup_le h_j) (by linarith)

/-- **Uniform-in-$j$ vague convergence for every compactly supported continuous test function**:
under $\mathbf{H_1}$ and $\mathbf{H_3}$ with $r(x) = x^{-\alpha}$, for every
$f \in C_c(\mathbb{R}_+, \mathbb{R})$,
$\sup_{j \le n} \left|\frac{d_n}{c_j} \int f \, d\mathcal{P}_{n,j} - \int f \, d\gamma\right| \to 0$
as $n \to \infty$. -/
theorem tendsto_sup_integral_sub_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ)
    (f : C_c(RPlus, ℝ)) :
    Tendsto (fun n ↦ ⨆ j : Fin n,
      |(rowSum (arrayWeights c) n / c j.1) * ∫ x, f x ∂(rescaledSeq P X c α n j) -
        ∫ x, f x ∂(paretoIntensityMeasure α hα : Measure RPlus)|)
      atTop (𝓝 0) := by
  let h : C_c(I × RPlus, ℝ) :=
    { toFun := fun p ↦ f p.2
      continuous_toFun := f.continuous.comp continuous_snd
      hasCompactSupport' := by
        have hsupp_eq : tsupport (fun p : I × RPlus ↦ f p.2) = Set.univ ×ˢ tsupport f := by
          have h1 :
              Function.support (fun p : I × RPlus ↦ f p.2) = Set.univ ×ˢ Function.support f := by
            ext p; simp
          rw [tsupport, h1, closure_prod_eq, closure_univ]
          rfl
        rw [HasCompactSupport, hsupp_eq]
        exact isCompact_univ.prod f.hasCompactSupport }
  exact tendsto_sliceVague_of_conditionH3 hX hc hH1 hα hH3 h

/-- **Reduction from $\mathbf{H_3}$ to $\mathbf{H_2}$** (`\label{th3}` proof, lines 484–497):
under $\mathbf{H_1}$ and $\mathbf{H_3}$ with $r(x) = x^{-\alpha}$, the Pareto intensity measure
$\gamma = \mathrm{paretoIntensityMeasure}(\alpha)$ is non-atomic with $\gamma(\{+\infty\}) = 0$,
and $(d_n / c_j) \mathcal{P}_{n,j} \to \gamma$ vaguely for every fixed $j$ and uniformly in
$j \le n$ against every fixed test function; together with uniform tail test-function discrepancy
convergence (`uniformVagueError`), $\mathbf{H_2}$ holds. -/
theorem conditionH2_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ)
    (h_unif : ∀ (t : ℝ) (ht : 0 < t),
      Tendsto (uniformVagueError (arrayWeights c) (rescaledSeq P X c α)
        (paretoIntensityMeasure α hα) t ht) atTop (𝓝 0)) :
    @ConditionH2 (arrayWeights c) (rescaledSeq P X c α)
      (fun n j ↦ by
        have : IsProbabilityMeasure (rescaledSeq P X c α n j) :=
          isProbabilityMeasure_rescaledSeq P hX c α n j
        infer_instance)
      (paretoIntensityMeasure α hα) := by
  refine ⟨paretoIntensityMeasure_nullSingletonClass hα,
    paretoIntensityMeasure_singleton_top hα, ?_, h_unif⟩
  intro j
  rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hsup := tendsto_sup_integral_sub_of_conditionH3 hX hc hH1 hα hH3 f
  rw [Metric.tendsto_nhds] at hsup ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hsup ε hε)
  refine eventually_atTop.mpr ⟨max M₀ (j + 1), fun n hn ↦ ?_⟩
  have hn_M₀ : M₀ ≤ n := (le_max_left M₀ (j + 1)).trans hn
  have hj_lt : j < n := Nat.lt_of_succ_le ((le_max_right M₀ (j + 1)).trans hn)
  have hd_pos : 0 < rowSum (arrayWeights c) n :=
    rowSum_pos (arrayWeights_pos hc) (Nat.lt_of_le_of_lt (Nat.zero_le j) hj_lt)
  have : IsProbabilityMeasure (rescaledSeq P X c α n ⟨j, hj_lt⟩) :=
    isProbabilityMeasure_rescaledSeq P hX c α n ⟨j, hj_lt⟩
  have h_meas_eq :
      ((if hj : j < n then
          scaledLocallyFiniteMeasure (rowSum (arrayWeights c) n / arrayWeights c n ⟨j, hj⟩)
            ⟨rescaledSeq P X c α n ⟨j, hj⟩, inferInstance⟩
        else 0 : LocallyFiniteMeasure RPlus) : Measure RPlus) =
        Real.toNNReal (rowSum (arrayWeights c) n / c j) • rescaledSeq P X c α n ⟨j, hj_lt⟩ := by
    rw [dite_eq_left hj_lt]
    rfl
  rw [h_meas_eq]
  have hr_coe : (Real.toNNReal (rowSum (arrayWeights c) n / c j) : ℝ) =
      rowSum (arrayWeights c) n / c j :=
    Real.coe_toNNReal _ (div_nonneg hd_pos.le (hc j).le)
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hr_coe]
  let j₀ : Fin n := ⟨j, hj_lt⟩
  have h1 := hM₀ n hn_M₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)] at h1
  have : Nonempty (Fin n) := ⟨j₀⟩
  have h2 : |(rowSum (arrayWeights c) n / c j₀.1) * ∫ x, f x ∂(rescaledSeq P X c α n j₀) -
      ∫ x, f x ∂(paretoIntensityMeasure α hα : Measure RPlus)| ≤
      ⨆ i : Fin n, |(rowSum (arrayWeights c) n / c i.1) * ∫ x, f x ∂(rescaledSeq P X c α n i) -
        ∫ x, f x ∂(paretoIntensityMeasure α hα : Measure RPlus)| :=
    le_ciSup (Finite.bddAbove_range fun i : Fin n ↦
      |(rowSum (arrayWeights c) n / c i.1) * ∫ x, f x ∂(rescaledSeq P X c α n i) -
        ∫ x, f x ∂(paretoIntensityMeasure α hα : Measure RPlus)|) j₀
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h2 h1

/-- **Point process convergence $\zeta_n \Longrightarrow \zeta$ under $\mathbf{H_1}$ and
$\mathbf{H_3}$** (unconditional): for independent random variables $(X_j)$ satisfying
$\mathbf{H_1}$ and $\mathbf{H_3}$ with $r(x) = x^{-\alpha}$, the empirical point processes
$\zeta_n = \sum_{j=1}^n \delta_{(j/n, d_n^{-1/\alpha} X_j)}$ converge in distribution in the
vague topology on `LocallyFiniteMeasure ([0, 1] × ℝ₊)` to `poissonPointProcessLaw μ γ`. -/
theorem tendsto_empiricalPointProcess_of_conditionH1_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (empiricalPointProcess n (rescaledRPlusSeq X c α)) :
        ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus))))
      atTop
      (𝓝 (poissonPointProcessLaw μ (paretoIntensityMeasure α hα))) := by
  have : ∀ n j, IsProbabilityMeasure (rescaledSeq P X c α n j) :=
    fun n j ↦ isProbabilityMeasure_rescaledSeq P hX c α n j
  exact tendsto_empiricalPointProcess_of_sliceVague
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    (fun n j ↦ measurable_rescaledRPlusSeq hX c α n j)
    (fun n ↦ iIndepFun_rescaledRPlusSeq hind c α n)
    (fun n j ↦ hasLaw_rescaledRPlusSeq P hX c α n j)
    hH1 (tendsto_sliceVague_of_conditionH3 hX hc hH1 hα hH3)

/-- **Point process convergence $\zeta_n \Longrightarrow \zeta$ via $\mathbf{H_2}$**
(`\label{th3}` proof route, lines 484–497): under $\mathbf{H_1}$, $\mathbf{H_3}$, and uniform
vague convergence `h_unif` (`\eqref{h2.2}`), $\zeta_n$ converges in distribution to
`poissonPointProcessLaw μ γ` via `conditionH2_of_conditionH3` and Theorem 1 (`\label{th1}`). -/
theorem tendsto_empiricalPointProcess_of_conditionH1_conditionH3_of_uniformVague
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ)
    (h_unif : ∀ (t : ℝ) (ht : 0 < t),
      Tendsto (uniformVagueError (arrayWeights c) (rescaledSeq P X c α)
        (paretoIntensityMeasure α hα) t ht) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (empiricalPointProcess n (rescaledRPlusSeq X c α)) :
        ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus))))
      atTop
      (𝓝 (poissonPointProcessLaw μ (paretoIntensityMeasure α hα))) := by
  have : ∀ n j, IsProbabilityMeasure (rescaledSeq P X c α n j) :=
    fun n j ↦ isProbabilityMeasure_rescaledSeq P hX c α n j
  exact tendsto_empiricalPointProcess_of_conditionH1_conditionH2
    (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
    (fun n j ↦ measurable_rescaledRPlusSeq hX c α n j)
    (fun n ↦ iIndepFun_rescaledRPlusSeq hind c α n)
    (fun n j ↦ hasLaw_rescaledRPlusSeq P hX c α n j)
    hH1 (conditionH2_of_conditionH3 hX hc hH1 hα hH3 h_unif)

/-! ### 4. Almost-sure positivity, non-atomicity, and Theorem 4 (`\label{th3}`) -/

/-- Whenever $X_j > 0$ $P$-a.s. and $F_j$ is continuous on $(0, \infty)$, the rescaled distribution
$\mathcal{P}_{n,j} = \mathcal{L}(d_n^{-1/\alpha} X_j)$ on $\mathbb{R}_+$ is non-atomic. -/
theorem nullSingletonClass_rescaledSeq_of_continuousOn_cdfSeq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℕ → ℝ}
    (hc : ∀ k, 0 < c k) (α : ℝ) (n : ℕ) (j : Fin n)
    (hX : Measurable (X j.1)) (hpos : ∀ᵐ ω ∂P, 0 < X j.1 ω)
    (hcont : ContinuousOn (cdfSeq P X j.1) (Set.Ioi 0)) :
    NullSingletonClass (rescaledSeq P X c α n j) := by
  have hd_pos : 0 < rowSum (arrayWeights c) n := rowSum_pos (arrayWeights_pos hc) j.pos
  let s : ℝ := (rowSum (arrayWeights c) n) ^ (-(1 / α))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hd_pos _
  have hP0 : P { ω | X j.1 ω ≤ 0 } = 0 := by
    rw [ae_iff] at hpos; convert hpos using 2; ext ω
    simp only [mem_ofPred_eq]; exact not_lt.symm
  constructor
  intro y
  rw [rescaledSeq_apply, Measure.map_apply (measurable_rescaledRPlusSeq_single hX c α n j rfl)
    (measurableSet_singleton y)]
  by_cases hy : y = RPlus.top
  · subst hy
    have hpre : rescaledRPlusSeq X c α n j ⁻¹' {RPlus.top} = { ω | X j.1 ω ≤ 0 } := by
      ext ω
      simp only [rescaledRPlusSeq_apply, Set.mem_preimage, Set.mem_singleton_iff, mem_ofPred_eq]
      by_cases hω : 0 < s * X j.1 ω
      · rw [toRPlus_of_pos hω]
        refine ⟨fun h ↦ False.elim (ENNReal.ofReal_ne_top (congrArg RPlus.val h)),
          fun h0 ↦ False.elim (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hs_pos.le h0) hω)⟩
      · rw [toRPlus_of_nonpos (not_lt.mp hω)]
        refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
        by_contra hXp; push Not at hXp; exact hω (mul_pos hs_pos hXp)
    rw [hpre, hP0]
  · have hy_ne_top : y.val ≠ ⊤ := fun htop ↦ hy (RPlus.ext htop)
    let r₀ := y.val.toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos y.pos.ne' hy_ne_top
    have hy_eq : y = RPlus.ofReal hr₀ := RPlus.ext (ENNReal.ofReal_toReal hy_ne_top).symm
    let x₀ : ℝ := s⁻¹ * r₀
    have hx₀_pos : 0 < x₀ := mul_pos (inv_pos.mpr hs_pos) hr₀
    have hpre : rescaledRPlusSeq X c α n j ⁻¹' {y} = { ω | X j.1 ω = x₀ } := by
      ext ω
      simp only [rescaledRPlusSeq_apply, Set.mem_preimage, Set.mem_singleton_iff, mem_ofPred_eq]
      by_cases hω : 0 < s * X j.1 ω
      · rw [toRPlus_of_pos hω, hy_eq]
        refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
        · have heq : s * X j.1 ω = r₀ :=
            (ENNReal.ofReal_eq_ofReal_iff hω.le hr₀.le).mp (congrArg RPlus.val h)
          dsimp [x₀]; rw [← heq, inv_mul_cancel_left₀ hs_pos.ne']
        · have heq : s * X j.1 ω = r₀ := by
            rw [hx]; dsimp [x₀]; exact mul_inv_cancel_left₀ hs_pos.ne' r₀
          ext; exact congrArg ENNReal.ofReal heq
      · rw [toRPlus_of_nonpos (not_lt.mp hω)]
        refine ⟨fun h ↦ False.elim (hy h.symm), fun hx ↦ False.elim (hω ?_)⟩
        rw [hx]; exact mul_pos hs_pos hx₀_pos
    rw [hpre]
    exact measure_eq_zero_of_continuousOn_cdfSeq hX hx₀_pos hcont

/-- Under $\mathbf{H_3}$, every rescaled distribution $\mathcal{P}_{n,j}$ is non-atomic. -/
theorem nullSingletonClass_rescaledSeq_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℕ → ℝ} {r : ℝ → ℝ}
    {δ : ℕ → ℝ → ℝ} (hH3 : ConditionH3 P X c r δ)
    (hc : ∀ k, 0 < c k) (α : ℝ) (n : ℕ) (j : Fin n) (hX : Measurable (X j.1)) :
    NullSingletonClass (rescaledSeq P X c α n j) :=
  nullSingletonClass_rescaledSeq_of_continuousOn_cdfSeq hc α n j hX
    (ae_pos_of_conditionH3 hH3 hX) (continuousOn_cdfSeq_of_conditionH3 hH3 j.1)

private lemma ae_ne_of_indepFun_nullSingleton {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y₁ Y₂ : Ω → RPlus}
    (hY₁ : Measurable Y₁) (hY₂ : Measurable Y₂)
    (hind : IndepFun Y₁ Y₂ P) (hatom : NullSingletonClass (P.map Y₂)) :
    ∀ᵐ ω ∂P, Y₁ ω ≠ Y₂ ω := by
  have : IsProbabilityMeasure (P.map Y₁) := by
    have := hY₁.aemeasurable (μ := P); infer_instance
  have : IsProbabilityMeasure (P.map Y₂) := by
    have := hY₂.aemeasurable (μ := P); infer_instance
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hY₁.aemeasurable hY₂.aemeasurable).mp hind
  have hdiag_meas : MeasurableSet { p : RPlus × RPlus | p.1 = p.2 } :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpre : (fun ω ↦ (Y₁ ω, Y₂ ω)) ⁻¹' { p : RPlus × RPlus | p.1 = p.2 } =
      { ω | Y₁ ω = Y₂ ω } := rfl
  have hP0 : P { ω | Y₁ ω = Y₂ ω } = 0 := by
    rw [← hpre, ← Measure.map_apply (hY₁.prodMk hY₂) hdiag_meas, hprod,
      Measure.prod_apply hdiag_meas]
    have hslice (x : RPlus) :
        (P.map Y₂) (Prod.mk x ⁻¹' { p : RPlus × RPlus | p.1 = p.2 }) = 0 := by
      have heq : Prod.mk x ⁻¹' { p : RPlus × RPlus | p.1 = p.2 } = {x} := by
        ext y; simp [eq_comm]
      rw [heq, hatom.measure_singleton x]
    simp_rw [hslice]
    simp
  rw [ae_iff]; convert hP0 using 2; ext ω; exact not_ne_iff

/-- Under $\mathbf{H_3}$ and independence of $(X_j)$, for every $n \in \mathbb{N}$ the rescaled
sample values $(X_{n,j}(\omega))_{j < n}$ are pairwise distinct $P$-almost surely. -/
theorem ae_injective_rescaledRPlusSeq_of_conditionH3 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (α : ℝ) {r : ℝ → ℝ} {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c r δ) (n : ℕ) :
    ∀ᵐ ω ∂P, Injective (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω) := by
  have hind_n := iIndepFun_rescaledRPlusSeq hind c α n
  have hpair : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ ω ∂P, rescaledRPlusSeq X c α n i ω ≠ rescaledRPlusSeq X c α n j ω := by
    intro i j hij
    have : NullSingletonClass (rescaledSeq P X c α n j) :=
      nullSingletonClass_rescaledSeq_of_conditionH3 hH3 hc α n j (hX j.1)
    exact ae_ne_of_indepFun_nullSingleton
      (measurable_rescaledRPlusSeq hX c α n i) (measurable_rescaledRPlusSeq hX c α n j)
      (hind_n.indepFun hij) this
  have hall : ∀ᵐ ω ∂P, ∀ i j : Fin n, i ≠ j →
      rescaledRPlusSeq X c α n i ω ≠ rescaledRPlusSeq X c α n j ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · subst hij; exact ae_of_all _ fun _ h ↦ absurd rfl h
    · exact eventually_of_mem (hpair i j hij) fun _ h _ ↦ h
  filter_upwards [hall] with ω hω i j hij
  by_contra hne
  exact hω i j hne hij

/-- **Theorem 4 reduction** (`\label{th3}`, `main.tex:471-497`):
under $\mathbf{H_1}$ and $\mathbf{H_3}$ with $r(x) = x^{-\alpha}$, whenever the Poisson point
process $\zeta$ with intensity $\mu \times \gamma$ has almost-everywhere continuous
`argmaxFunctional` distributed according to $\mu$, the grid-normalized maximizers
$\mathrm{argmax}_{j \le n} \{d_n^{-1/\alpha} X_j\} \in [0, 1]$ converge in distribution to $\mu$.
-/
theorem tendsto_argmax_of_conditionH1_conditionH3_of_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) (hind : iIndepFun X P)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) {μ : ProbabilityMeasure I}
    (hH1 : ConditionH1 (arrayWeights c) (arrayWeights_pos hc) μ)
    {α : ℝ} (hα : 0 < α) {δ : ℕ → ℝ → ℝ}
    (hH3 : ConditionH3 P X c (fun x ↦ x ^ (-α)) δ)
    (hcont_argmax : ∀ᵐ κ ∂(poissonPointProcessLaw μ (paretoIntensityMeasure α hα) :
      Measure (LocallyFiniteMeasure (I × RPlus))), ContinuousAt argmaxFunctional κ)
    (hlaw_argmax : ProbabilityMeasure.map
      (poissonPointProcessLaw μ (paretoIntensityMeasure α hα)) argmaxFunctional = μ) :
    Tendsto
      (fun n : ℕ ↦ if hn : 0 < n then
        ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω))
      else μ)
      atTop (𝓝 μ) := by
  let P_obj : ProbabilityMeasure Ω := ⟨P, inferInstance⟩
  let ζ_n : ℕ → ProbabilityMeasure (LocallyFiniteMeasure (I × RPlus)) :=
    fun n ↦ ProbabilityMeasure.map P_obj (empiricalPointProcess n (rescaledRPlusSeq X c α))
  have hζ_tendsto : Tendsto ζ_n atTop
      (𝓝 (poissonPointProcessLaw μ (paretoIntensityMeasure α hα))) :=
    tendsto_empiricalPointProcess_of_conditionH1_conditionH3 hX hind hc hH1 hα hH3
  have h_ae_meas_n (n : ℕ) : AEMeasurable argmaxFunctional (ζ_n n) :=
    measurable_argmaxFunctional.aemeasurable
  have h_ae_meas_lim : AEMeasurable argmaxFunctional
      (poissonPointProcessLaw μ (paretoIntensityMeasure α hα)) :=
    measurable_argmaxFunctional.aemeasurable
  have hmap_tendsto := ProbabilityMeasure.tendsto_map_of_tendsto_of_ae_continuousAt
    hζ_tendsto h_ae_meas_n h_ae_meas_lim hcont_argmax
  rw [hlaw_argmax] at hmap_tendsto
  refine hmap_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dite_eq_left hn]
  have h_emp_meas : Measurable (empiricalPointProcess n (rescaledRPlusSeq X c α)) :=
    measurable_empiricalPointProcess n (fun j ↦ measurable_rescaledRPlusSeq hX c α n j)
  have h1 : ((ζ_n n).map argmaxFunctional : Measure I) =
      (P_obj : Measure Ω).map
        (argmaxFunctional ∘ empiricalPointProcess n (rescaledRPlusSeq X c α)) := by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_argmaxFunctional h_emp_meas]
  have h2 : (P_obj.map
        (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)) : Measure I) =
      (P_obj : Measure Ω).map
        (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)) :=
    ProbabilityMeasure.toMeasure_map P_obj
  apply Subtype.ext
  change ((ζ_n n).map argmaxFunctional : Measure I) =
    (P_obj.map
      (fun ω ↦ argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)) : Measure I)
  rw [h1, h2]
  refine Measure.map_congr ?_
  filter_upwards [ae_injective_rescaledRPlusSeq_of_conditionH3 hX hind hc α hH3 n] with ω hinj
  have h_sample : empiricalPointProcess n
      (empiricalSample (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)) () =
      empiricalPointProcess n (rescaledRPlusSeq X c α) ω := by
    ext1
    simp only [toMeasure_empiricalPointProcess, empiricalSample_self]
  change argmaxFunctional (empiricalPointProcess n (rescaledRPlusSeq X c α) ω) =
    argmaxFin hn (fun j : Fin n ↦ rescaledRPlusSeq X c α n j ω)
  rw [← h_sample]
  exact argmaxFunctional_empiricalPointProcess hn hinj

end RescaledArray

end Papers.arxiv_2503_02473
