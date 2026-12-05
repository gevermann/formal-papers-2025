module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fabian Michel, "Wasserstein error bounds for aggregations of continuous-time Markov chains",
arXiv:2512.16634 (2025-12-18), https://arxiv.org/abs/2512.16634. Original paper copyright (c)
2025 Fabian Michel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2512_16634.ErrorBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Three-State Toy CTMC Worked Example

This module formalizes Section 3.1.6 (`\label{sssec:toy_example}`, `\label{fig:toy_ctmc}`,
`\label{tab:ricci_example}`, and `\eqref{eq:example_error_bounds}`) of Fabian Michel, *"Wasserstein
error bounds for aggregations of continuous-time Markov chains"* (`arXiv:2512.16634`), establishing:

* Exact state spaces `ToyThreeState` (line positions `(0, 1, 5)`, diameter `5`) and
  `ToyThreeStateDisc` (discrete `0-1` metric, diameter `1`), and generator matrices `toyGen` and
  `toyGenDisc`.
* Every exact Ricci curvature `κ(r, s)` and curvature lower bound `k(r, s)` in Table
  `\label{tab:ricci_example}`, together with `underline{κ}`, `underline{k}`, and `K(Q)` under both
  metrics and initial slope comparison for `(δ₁, δ₃)`.
* Two-aggregate partition `toyAggMap`, disaggregation `toyDisagg`, fused generator `toyTheta`,
  exact residual norms `rowWassersteinNorm = 1` and `wassersteinMatrixNorm = 1`, explicit linear
  and exponential error bounds derived directly from `ErrorBounds`, and closed-form transient
  distributions `π_t` and `p̃_t`.

## Main declarations

* `Papers.«arxiv-2512.16634».ToyThreeState`, `Papers.«arxiv-2512.16634».toyPos`,
  `Papers.«arxiv-2512.16634».toyGen`, `Papers.«arxiv-2512.16634».ToyThreeStateDisc`,
  `Papers.«arxiv-2512.16634».toyGenDisc`, `Papers.«arxiv-2512.16634».stateDiam_toyThreeState`,
  `Papers.«arxiv-2512.16634».stateDiam_toyThreeStateDisc`.
* `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_toyGen_0_1`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_toyGen_0_2`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_toyGen_1_2`,
  `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_toyGen_0_1`,
  `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_toyGen_0_2`,
  `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_toyGen_1_2`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC_toyGen`,
  `Papers.«arxiv-2512.16634».minRicciLowerBound_toyGen`,
  `Papers.«arxiv-2512.16634».linearRicciUpperBound_toyGen`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_toyGenDisc_0_1`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_toyGenDisc_0_2`,
  `Papers.«arxiv-2512.16634».ricciCurvatureCTMC_toyGenDisc_1_2`,
  `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_toyGenDisc_0_1`,
  `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_toyGenDisc_0_2`,
  `Papers.«arxiv-2512.16634».ricciLowerBoundEntry_toyGenDisc_1_2`,
  `Papers.«arxiv-2512.16634».minRicciCurvatureCTMC_toyGenDisc`,
  `Papers.«arxiv-2512.16634».minRicciLowerBound_toyGenDisc`,
  `Papers.«arxiv-2512.16634».linearRicciUpperBound_toyGenDisc`.
* `Papers.«arxiv-2512.16634».toyAggMap`, `Papers.«arxiv-2512.16634».toyLambda`,
  `Papers.«arxiv-2512.16634».toyDisagg`, `Papers.«arxiv-2512.16634».toyTheta`,
  `Papers.«arxiv-2512.16634».wassersteinMatrixNorm_toyResidual`,
  `Papers.«arxiv-2512.16634».toyError_linear_bound`,
  `Papers.«arxiv-2512.16634».toyError_exp_bound`,
  `Papers.«arxiv-2512.16634».toyError_curv_exp_bound`,
  `Papers.«arxiv-2512.16634».toyErrorDisc_linear_bound`,
  `Papers.«arxiv-2512.16634».toyErrorDisc_exp_bound`,
  `Papers.«arxiv-2512.16634».toyInitPi0_vecMul_exp_toyTheta`,
  `Papers.«arxiv-2512.16634».toyApproxTransient_eq`.

## Source correspondence

`main.tex`, `arXiv:2512.16634` (Section 3.1.6):
* Sections `\label{sssec:toy_example}`, `\label{fig:toy_ctmc}`, `\label{tab:ricci_example}`,
  `\eqref{eq:example_error_bounds}`: `ToyThreeState`, `ToyThreeStateDisc`, `toyGen`, `toyGenDisc`,
  `ricciCurvatureCTMC_toyGen_*`, `ricciLowerBoundEntry_toyGen_*`, `minRicciCurvatureCTMC_toyGen`,
  `minRicciLowerBound_toyGen`, `linearRicciUpperBound_toyGen`,
  `ricciCurvatureCTMC_toyGenDisc_*`, `ricciLowerBoundEntry_toyGenDisc_*`,
  `minRicciCurvatureCTMC_toyGenDisc`, `minRicciLowerBound_toyGenDisc`,
  `linearRicciUpperBound_toyGenDisc`, `toyTheta`, `wassersteinMatrixNorm_toyResidual`,
  `toyError_linear_bound`, `toyError_exp_bound`, `toyError_curv_exp_bound`,
  `toyErrorDisc_linear_bound`, `toyErrorDisc_exp_bound`, `toyInitPi0_vecMul_exp_toyTheta`,
  `toyApproxTransient_eq`.

-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16634

/-! ### 1. State spaces and generators -/

section ToyCarriers

/-- Three-state space `{1, 2, 3}` (0-indexed in `Fin 3`) equipped with the line metric from
positions `(0, 1, 5)`. -/
@[ext]
structure ToyThreeState where
  /-- State index in `Fin 3` (`0`, `1`, `2` representing states `1`, `2`, `3`). -/
  val : Fin 3
  deriving DecidableEq

/-- Canonical equivalence between `Fin 3` and `ToyThreeState`. -/
def toyThreeStateEquiv : Fin 3 ≃ ToyThreeState :=
  ⟨ToyThreeState.mk, ToyThreeState.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : Fintype ToyThreeState := Fintype.ofEquiv (Fin 3) toyThreeStateEquiv
instance : Nonempty ToyThreeState := ⟨⟨0⟩⟩
instance : Nontrivial ToyThreeState :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by have hv := congrArg ToyThreeState.val h; norm_num at hv⟩⟩

/-- Line coordinates `(0, 1, 5)` for the three-state toy CTMC. -/
noncomputable def toyPos : ToyThreeState → ℝ
  | ⟨0⟩ => 0 | ⟨1⟩ => 1 | ⟨2⟩ => 5

theorem toyPos_injective : Function.Injective toyPos := by
  rintro ⟨a⟩ ⟨b⟩ hab; fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [toyPos] at hab)

/-- Line metric on `ToyThreeState` induced by `toyPos`. -/
noncomputable instance : MetricSpace ToyThreeState :=
  MetricSpace.induced toyPos toyPos_injective inferInstance

/-- Distance evaluation on `ToyThreeState`. -/
theorem dist_toyThreeState_eq (r s : ToyThreeState) : dist r s = |toyPos r - toyPos s| := rfl

private lemma sum_toyThreeState (f : ToyThreeState → ℝ) :
    ∑ s : ToyThreeState, f s = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [Fintype.sum_equiv toyThreeStateEquiv.symm f (fun i ↦ f ⟨i⟩) (fun _ ↦ rfl),
    Fin.sum_univ_three]

/-- Diameter of `ToyThreeState` equals `5`. -/
theorem stateDiam_toyThreeState : stateDiam ToyThreeState = 5 := by
  refine le_antisymm ?_ ?_
  · rw [stateDiam_def]; refine Finset.sup'_le _ _ fun ⟨⟨a⟩, ⟨b⟩⟩ _ ↦ ?_
    fin_cases a <;> fin_cases b <;> norm_num [dist_toyThreeState_eq, toyPos]
  · exact (show (5 : ℝ) = dist (⟨0⟩ : ToyThreeState) ⟨2⟩ by
      norm_num [dist_toyThreeState_eq, toyPos]).trans_le
      (dist_le_stateDiam (⟨0⟩ : ToyThreeState) ⟨2⟩)

/-- Three-state space `{1, 2, 3}` (0-indexed in `Fin 3`) with the discrete `0-1` metric. -/
@[ext]
structure ToyThreeStateDisc where
  /-- State index in `Fin 3` (`0`, `1`, `2` representing states `1`, `2`, `3`). -/
  val : Fin 3
  deriving DecidableEq

/-- Canonical equivalence between `Fin 3` and `ToyThreeStateDisc`. -/
def toyThreeStateDiscEquiv : Fin 3 ≃ ToyThreeStateDisc :=
  ⟨ToyThreeStateDisc.mk, ToyThreeStateDisc.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : Fintype ToyThreeStateDisc := Fintype.ofEquiv (Fin 3) toyThreeStateDiscEquiv
instance : Nonempty ToyThreeStateDisc := ⟨⟨0⟩⟩
instance : Nontrivial ToyThreeStateDisc :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by have hv := congrArg ToyThreeStateDisc.val h; norm_num at hv⟩⟩

/-- Discrete `0-1` metric on `ToyThreeStateDisc`. -/
instance : MetricSpace ToyThreeStateDisc where
  dist r s := if r = s then 0 else 1
  dist_self r := ite_eq_left rfl
  dist_comm r s := by by_cases h : r = s <;> simp [h, eq_comm]
  dist_triangle r s t := by
    by_cases hrs : r = s <;> by_cases hst : s = t <;> by_cases hrt : r = t <;> simp_all
  eq_of_dist_eq_zero {r s} h := by by_contra hne; rw [ite_eq_right hne] at h; norm_num at h

/-- Distance formula on `ToyThreeStateDisc`. -/
theorem dist_toyThreeStateDisc_eq (r s : ToyThreeStateDisc) :
    dist r s = if r = s then 0 else 1 := rfl

/-- Distinct states of `ToyThreeStateDisc` have distance `1`. -/
theorem dist_toyThreeStateDisc_of_ne {r s : ToyThreeStateDisc} (hrs : r ≠ s) :
    dist r s = 1 := ite_eq_right hrs

private lemma sum_toyThreeStateDisc (f : ToyThreeStateDisc → ℝ) :
    ∑ s : ToyThreeStateDisc, f s = f ⟨0⟩ + f ⟨1⟩ + f ⟨2⟩ := by
  rw [Fintype.sum_equiv toyThreeStateDiscEquiv.symm f (fun i ↦ f ⟨i⟩) (fun _ ↦ rfl),
    Fin.sum_univ_three]

/-- Diameter of `ToyThreeStateDisc` equals `1`. -/
theorem stateDiam_toyThreeStateDisc : stateDiam ToyThreeStateDisc = 1 :=
  stateDiam_eq_one_of_discrete (fun _ _ h ↦ dist_toyThreeStateDisc_of_ne h)

/-- Entry table for the three-state toy CTMC generator `Q`. -/
noncomputable def toyGenEntry : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -1 | 0, 1 => 0  | 0, 2 => 1
  | 1, 0 => 1  | 1, 1 => -4 | 1, 2 => 3
  | 2, 0 => 0  | 2, 1 => 2  | 2, 2 => -2

/-- Generator matrix `Q` of the three-state toy CTMC on `ToyThreeState`. -/
noncomputable def toyGen : Matrix ToyThreeState ToyThreeState ℝ :=
  Matrix.of fun i j ↦ toyGenEntry i.val j.val

@[simp, grind =]
theorem toyGen_apply (i j : ToyThreeState) : toyGen i j = toyGenEntry i.val j.val := rfl

/-- Generator matrix `Q` of the three-state toy CTMC on `ToyThreeStateDisc`. -/
noncomputable def toyGenDisc : Matrix ToyThreeStateDisc ToyThreeStateDisc ℝ :=
  Matrix.of fun i j ↦ toyGenEntry i.val j.val

@[simp, grind =]
theorem toyGenDisc_apply (i j : ToyThreeStateDisc) :
    toyGenDisc i j = toyGenEntry i.val j.val := rfl

/-- `toyGen` is a Markov generator. -/
theorem isMarkovGenerator_toyGen : toyGen.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun ⟨i⟩ ⟨j⟩ hij ↦ ?_, fun ⟨i⟩ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [toyGen_apply, toyGenEntry]
  · rw [sum_toyThreeState]; fin_cases i <;> norm_num [toyGen_apply, toyGenEntry]

/-- `toyGenDisc` is a Markov generator. -/
theorem isMarkovGenerator_toyGenDisc : toyGenDisc.IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun ⟨i⟩ ⟨j⟩ hij ↦ ?_, fun ⟨i⟩ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [toyGenDisc_apply, toyGenEntry]
  · rw [sum_toyThreeStateDisc]; fin_cases i <;> norm_num [toyGenDisc_apply, toyGenEntry]

end ToyCarriers

/-! ### 2. Exact Ricci curvature and lower-bound table (`\label{tab:ricci_example}`) -/

section ToyRicciTable

private lemma ricciCurvatureCTMC_eq_of_lp {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [PseudoMetricSpace S] {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {r s : S} {V : ℝ}
    {f₀ : S → ℝ} (hf₀ : IsWassersteinPrimalLPFeasible f₀) (hdiff₀ : f₀ r - f₀ s = dist r s)
    (hval₀ : (Q r - Q s) ⬝ᵥ f₀ = V)
    (hub : ∀ f : S → ℝ, IsWassersteinPrimalLPFeasible f → f r - f s = dist r s →
      (Q r - Q s) ⬝ᵥ f ≤ V) :
    ricciCurvatureCTMC Q r s = -V / dist r s := by
  rw [ricciCurvatureCTMC_eq_neg_sSup_ricciLPSet_div hQ r s]
  have hsSup : sSup (ricciLPSet Q r s) = V := by
    rw [ricciLPSet_def]
    refine le_antisymm (csSup_le ⟨V, f₀, hf₀, hdiff₀, hval₀⟩ ?_)
      (le_csSup ⟨V, ?_⟩ ⟨f₀, hf₀, hdiff₀, hval₀⟩) <;>
    · rintro _ ⟨f, hf, hdiff, rfl⟩; exact hub f hf hdiff
  rw [hsSup]

private lemma min_offDiag_fin3 {S : Type*} [Fintype S] [Nontrivial S] [DecidableEq S]
    (e : Fin 3 ≃ S) (f : S → S → ℝ) (hcomm : ∀ r s, f r s = f s r)
    {c₀₁ c₀₂ c₁₂ : ℝ} (h01 : f (e 0) (e 1) = c₀₁) (h02 : f (e 0) (e 2) = c₀₂)
    (h12 : f (e 1) (e 2) = c₁₂) :
    (offDiagPairs S).inf' (offDiagPairs_nonempty S) (fun z ↦ f z.1 z.2) =
      min c₀₁ (min c₀₂ c₁₂) := by
  refine le_antisymm ?_ ?_
  · have hm (a b : Fin 3) (hab : a ≠ b) :=
      Finset.inf'_le (fun z : S × S ↦ f z.1 z.2)
        ((mem_offDiagPairs_iff (e a) (e b)).mpr (e.injective.ne hab))
    exact le_min ((hm 0 1 (by decide)).trans_eq h01)
      (le_min ((hm 0 2 (by decide)).trans_eq h02) ((hm 1 2 (by decide)).trans_eq h12))
  · rw [Finset.le_inf'_iff]; rintro ⟨r, s⟩ hrs; rw [mem_offDiagPairs_iff] at hrs
    obtain ⟨a, rfl⟩ := e.surjective r
    obtain ⟨b, rfl⟩ := e.surjective s
    have hrs' : a ≠ b := fun h ↦ hrs (h ▸ rfl)
    fin_cases a <;> fin_cases b <;> dsimp only <;>
      first
      | exact absurd rfl hrs'
      | (erw [h01]; exact min_le_left _ _)
      | (erw [h02]; exact (min_le_right _ _).trans (min_le_left _ _))
      | (erw [h12]; exact (min_le_right _ _).trans (min_le_right _ _))
      | (rw [hcomm]; erw [h01]; exact min_le_left _ _)
      | (rw [hcomm]; erw [h02]; exact (min_le_right _ _).trans (min_le_left _ _))
      | (rw [hcomm]; erw [h12]; exact (min_le_right _ _).trans (min_le_right _ _))

/-- Optimal LP potential `f = (5, 4, 0)` on `ToyThreeState`. -/
noncomputable def toyOptPot : ToyThreeState → ℝ
  | ⟨0⟩ => 5 | ⟨1⟩ => 4 | ⟨2⟩ => 0

private lemma isWassersteinPrimalLPFeasible_toyOptPot :
    IsWassersteinPrimalLPFeasible toyOptPot := by
  rw [isWassersteinPrimalLPFeasible_iff]
  refine ⟨fun ⟨i⟩ ↦ by fin_cases i <;> norm_num [toyOptPot],
    fun ⟨i⟩ ⟨j⟩ ↦ by fin_cases i <;> fin_cases j <;>
      norm_num [toyOptPot, dist_toyThreeState_eq, toyPos]⟩

private lemma toyGen_ricci_step (i j : Fin 3) (V : ℝ)
    (hdiff₀ : toyOptPot ⟨i⟩ - toyOptPot ⟨j⟩ = dist (⟨i⟩ : ToyThreeState) ⟨j⟩)
    (hval₀ : (toyGen ⟨i⟩ - toyGen ⟨j⟩) ⬝ᵥ toyOptPot = V)
    (hub : ∀ f : ToyThreeState → ℝ, IsWassersteinPrimalLPFeasible f →
      f ⟨i⟩ - f ⟨j⟩ = dist (⟨i⟩ : ToyThreeState) ⟨j⟩ → (toyGen ⟨i⟩ - toyGen ⟨j⟩) ⬝ᵥ f ≤ V) :
    ricciCurvatureCTMC toyGen ⟨i⟩ ⟨j⟩ = -V / dist (⟨i⟩ : ToyThreeState) ⟨j⟩ :=
  ricciCurvatureCTMC_eq_of_lp isMarkovGenerator_toyGen
    isWassersteinPrimalLPFeasible_toyOptPot hdiff₀ hval₀ hub

/-- Exact Ricci curvature `κ(1, 2) = -6` under the line metric. -/
theorem ricciCurvatureCTMC_toyGen_0_1 : ricciCurvatureCTMC toyGen ⟨0⟩ ⟨1⟩ = -6 := by
  have h := toyGen_ricci_step 0 1 6 (by norm_num [toyOptPot, dist_toyThreeState_eq, toyPos])
    (by change ∑ k : ToyThreeState, (toyGen ⟨0⟩ k - toyGen ⟨1⟩ k) * toyOptPot k = 6
        rw [sum_toyThreeState]; norm_num [toyGen_apply, toyGenEntry, toyOptPot])
    (fun f hf hdiff ↦ by
      have hs := hf.sub_le ⟨1⟩ ⟨2⟩; norm_num [dist_toyThreeState_eq, toyPos] at hs hdiff
      change ∑ k : ToyThreeState, (toyGen ⟨0⟩ k - toyGen ⟨1⟩ k) * f k ≤ 6
      rw [sum_toyThreeState]; norm_num [toyGen_apply, toyGenEntry]; linarith)
  simpa [dist_toyThreeState_eq, toyPos] using h

/-- Exact Ricci curvature `κ(1, 3) = 13 / 5` (`2.6`) under the line metric. -/
theorem ricciCurvatureCTMC_toyGen_0_2 : ricciCurvatureCTMC toyGen ⟨0⟩ ⟨2⟩ = 13 / 5 := by
  have h := toyGen_ricci_step 0 2 (-13) (by norm_num [toyOptPot, dist_toyThreeState_eq, toyPos])
    (by change ∑ k : ToyThreeState, (toyGen ⟨0⟩ k - toyGen ⟨2⟩ k) * toyOptPot k = -13
        rw [sum_toyThreeState]; norm_num [toyGen_apply, toyGenEntry, toyOptPot])
    (fun f hf hdiff ↦ by
      have hs := hf.sub_le ⟨0⟩ ⟨1⟩; norm_num [dist_toyThreeState_eq, toyPos] at hs hdiff
      change ∑ k : ToyThreeState, (toyGen ⟨0⟩ k - toyGen ⟨2⟩ k) * f k ≤ -13
      rw [sum_toyThreeState]; norm_num [toyGen_apply, toyGenEntry]; linarith)
  norm_num [dist_toyThreeState_eq, toyPos] at h; exact h

/-- Exact Ricci curvature `κ(2, 3) = 19 / 4` (`4.75`) under the line metric. -/
theorem ricciCurvatureCTMC_toyGen_1_2 : ricciCurvatureCTMC toyGen ⟨1⟩ ⟨2⟩ = 19 / 4 := by
  have h := toyGen_ricci_step 1 2 (-19) (by norm_num [toyOptPot, dist_toyThreeState_eq, toyPos])
    (by change ∑ k : ToyThreeState, (toyGen ⟨1⟩ k - toyGen ⟨2⟩ k) * toyOptPot k = -19
        rw [sum_toyThreeState]; norm_num [toyGen_apply, toyGenEntry, toyOptPot])
    (fun f hf hdiff ↦ by
      have hs := hf.sub_le ⟨0⟩ ⟨1⟩; norm_num [dist_toyThreeState_eq, toyPos] at hs hdiff
      change ∑ k : ToyThreeState, (toyGen ⟨1⟩ k - toyGen ⟨2⟩ k) * f k ≤ -19
      rw [sum_toyThreeState]; norm_num [toyGen_apply, toyGenEntry]; linarith)
  norm_num [dist_toyThreeState_eq, toyPos] at h; exact h

/-- Exact lower bound `k(1, 2) = -14` under the line metric. -/
theorem ricciLowerBoundEntry_toyGen_0_1 : ricciLowerBoundEntry toyGen ⟨0⟩ ⟨1⟩ = -14 := by
  rw [ricciLowerBoundEntry_def]; simp only [dotProduct, sum_toyThreeState,
    dist_toyThreeState_eq, toyPos, toyGen_apply, toyGenEntry]; norm_num

/-- Exact lower bound `k(1, 3) = 13 / 5` (`2.6`) under the line metric. -/
theorem ricciLowerBoundEntry_toyGen_0_2 : ricciLowerBoundEntry toyGen ⟨0⟩ ⟨2⟩ = 13 / 5 := by
  rw [ricciLowerBoundEntry_def]; simp only [dotProduct, sum_toyThreeState,
    dist_toyThreeState_eq, toyPos, toyGen_apply, toyGenEntry]; norm_num

/-- Exact lower bound `k(2, 3) = 19 / 4` (`4.75`) under the line metric. -/
theorem ricciLowerBoundEntry_toyGen_1_2 : ricciLowerBoundEntry toyGen ⟨1⟩ ⟨2⟩ = 19 / 4 := by
  rw [ricciLowerBoundEntry_def]; simp only [dotProduct, sum_toyThreeState,
    dist_toyThreeState_eq, toyPos, toyGen_apply, toyGenEntry]; norm_num

/-- Minimum CTMC Ricci curvature `underline{κ}(toyGen) = -6` under the line metric. -/
theorem minRicciCurvatureCTMC_toyGen : minRicciCurvatureCTMC toyGen = -6 := by
  rw [minRicciCurvatureCTMC_def, min_offDiag_fin3 toyThreeStateEquiv (ricciCurvatureCTMC toyGen)
    (ricciCurvatureCTMC_comm toyGen) ricciCurvatureCTMC_toyGen_0_1
    ricciCurvatureCTMC_toyGen_0_2 ricciCurvatureCTMC_toyGen_1_2]
  norm_num

/-- Minimum curvature lower bound `underline{k}(toyGen) = -14` under the line metric. -/
theorem minRicciLowerBound_toyGen : minRicciLowerBound toyGen = -14 := by
  rw [minRicciLowerBound_def, min_offDiag_fin3 toyThreeStateEquiv (ricciLowerBoundEntry toyGen)
    (ricciLowerBoundEntry_comm toyGen) ricciLowerBoundEntry_toyGen_0_1
    ricciLowerBoundEntry_toyGen_0_2 ricciLowerBoundEntry_toyGen_1_2]
  norm_num

/-- Linear growth constant `K(toyGen) = 14` under the line metric. -/
theorem linearRicciUpperBound_toyGen : linearRicciUpperBound toyGen = 14 := by
  have h01 : dist (toyThreeStateEquiv 0) (toyThreeStateEquiv 1) *
      ricciLowerBoundEntry toyGen (toyThreeStateEquiv 0) (toyThreeStateEquiv 1) = -14 := by
    change dist (⟨0⟩ : ToyThreeState) ⟨1⟩ * ricciLowerBoundEntry toyGen ⟨0⟩ ⟨1⟩ = -14
    rw [ricciLowerBoundEntry_toyGen_0_1]; norm_num [dist_toyThreeState_eq, toyPos]
  have h02 : dist (toyThreeStateEquiv 0) (toyThreeStateEquiv 2) *
      ricciLowerBoundEntry toyGen (toyThreeStateEquiv 0) (toyThreeStateEquiv 2) = 13 := by
    change dist (⟨0⟩ : ToyThreeState) ⟨2⟩ * ricciLowerBoundEntry toyGen ⟨0⟩ ⟨2⟩ = 13
    rw [ricciLowerBoundEntry_toyGen_0_2]; norm_num [dist_toyThreeState_eq, toyPos]
  have h12 : dist (toyThreeStateEquiv 1) (toyThreeStateEquiv 2) *
      ricciLowerBoundEntry toyGen (toyThreeStateEquiv 1) (toyThreeStateEquiv 2) = 19 := by
    change dist (⟨1⟩ : ToyThreeState) ⟨2⟩ * ricciLowerBoundEntry toyGen ⟨1⟩ ⟨2⟩ = 19
    rw [ricciLowerBoundEntry_toyGen_1_2]; norm_num [dist_toyThreeState_eq, toyPos]
  rw [linearRicciUpperBound_def, min_offDiag_fin3 toyThreeStateEquiv
    (fun r s ↦ dist r s * ricciLowerBoundEntry toyGen r s)
    (fun r s ↦ by rw [dist_comm, ricciLowerBoundEntry_comm]) h01 h02 h12]
  norm_num

private lemma wassersteinVec_diracVec {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [PseudoMetricSpace S] (r s : S) : wassersteinVec (diracVec r) (diracVec s) = dist r s := by
  refine le_antisymm ?_ ?_
  · rw [wassersteinVec_eq_sSup_isBoundedLipPot (isProbDist_diracVec r).nonneg
      (isProbDist_diracVec s).nonneg
      ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)]
    refine csSup_le ⟨0, 0, isBoundedLipPot_zero, dotProduct_zero _⟩ ?_
    rintro _ ⟨g, hg, rfl⟩
    rw [diracVec_sub_dotProduct]
    exact (le_abs_self _).trans (hg.isLipOne r s)
  · have h := dotProduct_sub_le_wassersteinVec
      (isProbDist_diracVec r).nonneg (isProbDist_diracVec s).nonneg
      ((isProbDist_diracVec r).sum_eq_one.trans (isProbDist_diracVec s).sum_eq_one.symm)
      (isLipOne_dist_left s)
    rw [diracVec_sub_dotProduct, dist_self, sub_zero] at h
    exact h

/-- Initial right derivative `6` of `W₁(δ₁ᵀ exp(t Q), δ₂ᵀ exp(t Q))` at `t = 0⁺`. -/
theorem derivWithin_wassersteinVec_toyGen_0_1 :
    derivWithin (fun t : ℝ ↦
        wassersteinVec (diracVec (⟨0⟩ : ToyThreeState) ᵥ* NormedSpace.exp (t • toyGen))
          (diracVec (⟨1⟩ : ToyThreeState) ᵥ* NormedSpace.exp (t • toyGen)))
      (Set.Ioi 0) 0 = 6 := by
  have hcurv := ricciCurvatureCTMC_toyGen_0_1; rw [ricciCurvatureCTMC_def] at hcurv
  have hd : dist (⟨0⟩ : ToyThreeState) ⟨1⟩ = 1 := by norm_num [dist_toyThreeState_eq, toyPos]
  rw [hd, div_one] at hcurv; linarith

/-- Initial right derivative `-13` of `W₁(δ₁ᵀ exp(t Q), δ₃ᵀ exp(t Q))` at `t = 0⁺`. -/
theorem derivWithin_wassersteinVec_toyGen_0_2 :
    derivWithin (fun t : ℝ ↦
        wassersteinVec (diracVec (⟨0⟩ : ToyThreeState) ᵥ* NormedSpace.exp (t • toyGen))
          (diracVec (⟨2⟩ : ToyThreeState) ᵥ* NormedSpace.exp (t • toyGen)))
      (Set.Ioi 0) 0 = -13 := by
  have hcurv := ricciCurvatureCTMC_toyGen_0_2; rw [ricciCurvatureCTMC_def] at hcurv
  have hd : dist (⟨0⟩ : ToyThreeState) ⟨2⟩ = 5 := by norm_num [dist_toyThreeState_eq, toyPos]
  rw [hd] at hcurv; linarith

/-- Comparison of the exact initial slope `-13` against the global curvature bound `30` for
`(δ₁, δ₃)`. -/
theorem derivWithin_wassersteinVec_toyGen_0_2_lt :
    derivWithin (fun t : ℝ ↦
        wassersteinVec (diracVec (⟨0⟩ : ToyThreeState) ᵥ* NormedSpace.exp (t • toyGen))
          (diracVec (⟨2⟩ : ToyThreeState) ᵥ* NormedSpace.exp (t • toyGen)))
      (Set.Ioi 0) 0 <
      -(minRicciCurvatureCTMC toyGen) *
        wassersteinVec (diracVec (⟨0⟩ : ToyThreeState)) (diracVec ⟨2⟩) := by
  rw [derivWithin_wassersteinVec_toyGen_0_2, minRicciCurvatureCTMC_toyGen,
    wassersteinVec_diracVec]
  norm_num [dist_toyThreeState_eq, toyPos]

private lemma isWassersteinPrimalLPFeasible_unitBox_toyDisc {f : ToyThreeStateDisc → ℝ}
    (hf : ∀ s, 0 ≤ f s ∧ f s ≤ 1) : IsWassersteinPrimalLPFeasible f := by
  rw [isWassersteinPrimalLPFeasible_iff]
  refine ⟨fun s ↦ (hf s).1, fun r s ↦ ?_⟩
  by_cases hrs : r = s
  · subst hrs; simp
  · rw [dist_toyThreeStateDisc_of_ne hrs]; linarith [(hf r).2, (hf s).1]

private lemma toyGenDisc_ricci_step (i j : Fin 3) (V : ℝ) (f₀ : ToyThreeStateDisc → ℝ)
    (hf₀ : ∀ s, 0 ≤ f₀ s ∧ f₀ s ≤ 1)
    (hdiff₀ : f₀ ⟨i⟩ - f₀ ⟨j⟩ = dist (⟨i⟩ : ToyThreeStateDisc) ⟨j⟩)
    (hval₀ : (toyGenDisc ⟨i⟩ - toyGenDisc ⟨j⟩) ⬝ᵥ f₀ = V)
    (hub : ∀ f : ToyThreeStateDisc → ℝ, IsWassersteinPrimalLPFeasible f →
      f ⟨i⟩ - f ⟨j⟩ = dist (⟨i⟩ : ToyThreeStateDisc) ⟨j⟩ →
      (toyGenDisc ⟨i⟩ - toyGenDisc ⟨j⟩) ⬝ᵥ f ≤ V) :
    ricciCurvatureCTMC toyGenDisc ⟨i⟩ ⟨j⟩ = -V / dist (⟨i⟩ : ToyThreeStateDisc) ⟨j⟩ :=
  ricciCurvatureCTMC_eq_of_lp isMarkovGenerator_toyGenDisc
    (isWassersteinPrimalLPFeasible_unitBox_toyDisc hf₀) hdiff₀ hval₀ hub

/-- Exact Ricci curvature `κ(1, 2) = 2` under the discrete metric. -/
theorem ricciCurvatureCTMC_toyGenDisc_0_1 : ricciCurvatureCTMC toyGenDisc ⟨0⟩ ⟨1⟩ = 2 := by
  let f₀ : ToyThreeStateDisc → ℝ := fun s ↦ if s.val = 0 then 1 else 0
  have h := toyGenDisc_ricci_step 0 1 (-2) f₀ (fun ⟨i⟩ ↦ by fin_cases i <;> norm_num [f₀])
    (by norm_num [f₀, dist_toyThreeStateDisc_eq])
    (by change ∑ k : ToyThreeStateDisc, (toyGenDisc ⟨0⟩ k - toyGenDisc ⟨1⟩ k) * f₀ k = -2
        rw [sum_toyThreeStateDisc]; norm_num [toyGenDisc_apply, toyGenEntry, f₀])
    (fun f hf hdiff ↦ by
      have hs := hf.sub_le ⟨0⟩ ⟨2⟩; norm_num [dist_toyThreeStateDisc_eq] at hs hdiff
      change ∑ k : ToyThreeStateDisc, (toyGenDisc ⟨0⟩ k - toyGenDisc ⟨1⟩ k) * f k ≤ -2
      rw [sum_toyThreeStateDisc]; norm_num [toyGenDisc_apply, toyGenEntry]; linarith)
  norm_num [dist_toyThreeStateDisc_eq] at h; exact h

/-- Exact Ricci curvature `κ(1, 3) = 1` under the discrete metric. -/
theorem ricciCurvatureCTMC_toyGenDisc_0_2 : ricciCurvatureCTMC toyGenDisc ⟨0⟩ ⟨2⟩ = 1 := by
  let f₀ : ToyThreeStateDisc → ℝ := fun s ↦ if s.val = 0 then 1 else 0
  have h := toyGenDisc_ricci_step 0 2 (-1) f₀ (fun ⟨i⟩ ↦ by fin_cases i <;> norm_num [f₀])
    (by norm_num [f₀, dist_toyThreeStateDisc_eq])
    (by change ∑ k : ToyThreeStateDisc, (toyGenDisc ⟨0⟩ k - toyGenDisc ⟨2⟩ k) * f₀ k = -1
        rw [sum_toyThreeStateDisc]; norm_num [toyGenDisc_apply, toyGenEntry, f₀])
    (fun f hf hdiff ↦ by
      have hs := hf.sub_le ⟨0⟩ ⟨1⟩; norm_num [dist_toyThreeStateDisc_eq] at hs hdiff
      change ∑ k : ToyThreeStateDisc, (toyGenDisc ⟨0⟩ k - toyGenDisc ⟨2⟩ k) * f k ≤ -1
      rw [sum_toyThreeStateDisc]; norm_num [toyGenDisc_apply, toyGenEntry]; linarith)
  norm_num [dist_toyThreeStateDisc_eq] at h; exact h

/-- Exact Ricci curvature `κ(2, 3) = 5` under the discrete metric. -/
theorem ricciCurvatureCTMC_toyGenDisc_1_2 : ricciCurvatureCTMC toyGenDisc ⟨1⟩ ⟨2⟩ = 5 := by
  let f₀ : ToyThreeStateDisc → ℝ := fun s ↦ if s.val = 2 then 0 else 1
  have h := toyGenDisc_ricci_step 1 2 (-5) f₀ (fun ⟨i⟩ ↦ by fin_cases i <;> norm_num [f₀])
    (by norm_num [f₀, dist_toyThreeStateDisc_eq])
    (by change ∑ k : ToyThreeStateDisc, (toyGenDisc ⟨1⟩ k - toyGenDisc ⟨2⟩ k) * f₀ k = -5
        rw [sum_toyThreeStateDisc]; norm_num [toyGenDisc_apply, toyGenEntry, f₀])
    (fun f hf hdiff ↦ by
      have hs := hf.sub_le ⟨0⟩ ⟨2⟩; norm_num [dist_toyThreeStateDisc_eq] at hs hdiff
      change ∑ k : ToyThreeStateDisc, (toyGenDisc ⟨1⟩ k - toyGenDisc ⟨2⟩ k) * f k ≤ -5
      rw [sum_toyThreeStateDisc]; norm_num [toyGenDisc_apply, toyGenEntry]; linarith)
  norm_num [dist_toyThreeStateDisc_eq] at h; exact h

/-- Exact lower bound `k(1, 2) = 1` under the discrete metric. -/
theorem ricciLowerBoundEntry_toyGenDisc_0_1 : ricciLowerBoundEntry toyGenDisc ⟨0⟩ ⟨1⟩ = 1 := by
  rw [ricciLowerBoundEntry_eq_add_of_discrete (fun _ _ h ↦ dist_toyThreeStateDisc_of_ne h)
    isMarkovGenerator_toyGenDisc (fun h ↦ by
      have hv := congrArg ToyThreeStateDisc.val h; norm_num at hv)]
  norm_num [toyGenDisc_apply, toyGenEntry]

/-- Exact lower bound `k(1, 3) = 1` under the discrete metric. -/
theorem ricciLowerBoundEntry_toyGenDisc_0_2 : ricciLowerBoundEntry toyGenDisc ⟨0⟩ ⟨2⟩ = 1 := by
  rw [ricciLowerBoundEntry_eq_add_of_discrete (fun _ _ h ↦ dist_toyThreeStateDisc_of_ne h)
    isMarkovGenerator_toyGenDisc (fun h ↦ by
      have hv := congrArg ToyThreeStateDisc.val h; norm_num at hv)]
  norm_num [toyGenDisc_apply, toyGenEntry]

/-- Exact lower bound `k(2, 3) = 5` under the discrete metric. -/
theorem ricciLowerBoundEntry_toyGenDisc_1_2 : ricciLowerBoundEntry toyGenDisc ⟨1⟩ ⟨2⟩ = 5 := by
  rw [ricciLowerBoundEntry_eq_add_of_discrete (fun _ _ h ↦ dist_toyThreeStateDisc_of_ne h)
    isMarkovGenerator_toyGenDisc (fun h ↦ by
      have hv := congrArg ToyThreeStateDisc.val h; norm_num at hv)]
  norm_num [toyGenDisc_apply, toyGenEntry]

/-- Minimum CTMC Ricci curvature `underline{κ}(toyGenDisc) = 1` under the discrete metric. -/
theorem minRicciCurvatureCTMC_toyGenDisc : minRicciCurvatureCTMC toyGenDisc = 1 := by
  rw [minRicciCurvatureCTMC_def, min_offDiag_fin3 toyThreeStateDiscEquiv
    (ricciCurvatureCTMC toyGenDisc) (ricciCurvatureCTMC_comm toyGenDisc)
    ricciCurvatureCTMC_toyGenDisc_0_1 ricciCurvatureCTMC_toyGenDisc_0_2
    ricciCurvatureCTMC_toyGenDisc_1_2]
  norm_num

/-- Minimum curvature lower bound `underline{k}(toyGenDisc) = 1` under the discrete metric. -/
theorem minRicciLowerBound_toyGenDisc : minRicciLowerBound toyGenDisc = 1 := by
  rw [minRicciLowerBound_def, min_offDiag_fin3 toyThreeStateDiscEquiv
    (ricciLowerBoundEntry toyGenDisc) (ricciLowerBoundEntry_comm toyGenDisc)
    ricciLowerBoundEntry_toyGenDisc_0_1 ricciLowerBoundEntry_toyGenDisc_0_2
    ricciLowerBoundEntry_toyGenDisc_1_2]
  norm_num

/-- Linear growth constant `K(toyGenDisc) = 0` under the discrete metric. -/
theorem linearRicciUpperBound_toyGenDisc : linearRicciUpperBound toyGenDisc = 0 :=
  linearRicciUpperBound_eq_zero_of_discrete (fun _ _ h ↦ dist_toyThreeStateDisc_of_ne h)
    isMarkovGenerator_toyGenDisc

end ToyRicciTable

/-! ### 3. Two-state aggregation, error bounds, and closed-form transient -/

section ToyAggregation

/-- Two-aggregate partition map sending states `1, 2` (`0, 1`) to `0` and `3` (`2`) to `1`. -/
def toyAggMap (s : ToyThreeState) : Fin 2 := if s.val = 2 then 1 else 0

/-- Two-aggregate partition map on `ToyThreeStateDisc`. -/
def toyAggMapDisc (s : ToyThreeStateDisc) : Fin 2 := if s.val = 2 then 1 else 0

/-- Deterministic aggregation kernel `Λ = detKernel toyAggMap`. -/
noncomputable def toyLambda : Matrix ToyThreeState (Fin 2) ℝ := detKernel (R := ℝ) toyAggMap

/-- Deterministic aggregation kernel `Λ` on `ToyThreeStateDisc`. -/
noncomputable def toyLambdaDisc : Matrix ToyThreeStateDisc (Fin 2) ℝ :=
  detKernel (R := ℝ) toyAggMapDisc

/-- Entry table for the uniform-on-fiber disaggregation matrix `A`. -/
noncomputable def toyDisaggEntry : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 0, 2 => 0
  | 1, 0 => 0     | 1, 1 => 0     | 1, 2 => 1

/-- Uniform-on-fiber disaggregation matrix `A` on `ToyThreeState`. -/
noncomputable def toyDisagg : Matrix (Fin 2) ToyThreeState ℝ :=
  Matrix.of fun i j ↦ toyDisaggEntry i j.val

@[simp, grind =]
theorem toyDisagg_apply (i : Fin 2) (j : ToyThreeState) :
    toyDisagg i j = toyDisaggEntry i j.val := rfl

/-- Uniform-on-fiber disaggregation matrix `A` on `ToyThreeStateDisc`. -/
noncomputable def toyDisaggDisc : Matrix (Fin 2) ToyThreeStateDisc ℝ :=
  Matrix.of fun i j ↦ toyDisaggEntry i j.val

@[simp, grind =]
theorem toyDisaggDisc_apply (i : Fin 2) (j : ToyThreeStateDisc) :
    toyDisaggDisc i j = toyDisaggEntry i j.val := rfl

/-- `toyDisagg` is a Markov section for `toyAggMap`. -/
theorem isMarkovSection_toyDisagg : IsMarkovSection toyAggMap toyDisagg := by
  rw [isMarkovSection_iff, isStochasticMatrix_iff]
  refine ⟨⟨fun i ⟨j⟩ ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [toyDisagg_apply, toyDisaggEntry],
    fun i ↦ by rw [sum_toyThreeState]; fin_cases i <;> norm_num [toyDisagg_apply, toyDisaggEntry]⟩,
    ?_⟩
  ext i k; rw [Matrix.mul_apply, sum_toyThreeState]
  fin_cases i <;> fin_cases k <;>
    norm_num [toyDisagg_apply, toyDisaggEntry, toyLambda, detKernel_apply, toyAggMap,
      Matrix.one_apply]

/-- `toyDisaggDisc` is a Markov section for `toyAggMapDisc`. -/
theorem isMarkovSection_toyDisaggDisc : IsMarkovSection toyAggMapDisc toyDisaggDisc := by
  rw [isMarkovSection_iff, isStochasticMatrix_iff]
  refine ⟨⟨fun i ⟨j⟩ ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [toyDisaggDisc_apply, toyDisaggEntry],
    fun i ↦ by
      rw [sum_toyThreeStateDisc]; fin_cases i <;> norm_num [toyDisaggDisc_apply, toyDisaggEntry]⟩,
    ?_⟩
  ext i k; rw [Matrix.mul_apply, sum_toyThreeStateDisc]
  fin_cases i <;> fin_cases k <;>
    norm_num [toyDisaggDisc_apply, toyDisaggEntry, toyLambdaDisc, detKernel_apply, toyAggMapDisc,
      Matrix.one_apply]

/-- Aggregated two-state generator `Θ = toyDisagg * toyGen * toyLambda`. -/
noncomputable def toyTheta : Matrix (Fin 2) (Fin 2) ℝ := fusedMatrix toyDisagg toyGen toyLambda

/-- Explicit entries of `toyTheta`: `(-2, 2)` on row `0` and `(2, -2)` on row `1`. -/
theorem toyTheta_eq :
    toyTheta = Matrix.of fun i j : Fin 2 ↦ if i = j then (-2 : ℝ) else 2 := by
  rw [toyTheta, fusedMatrix_def]; ext i j
  simp only [Matrix.mul_apply, sum_toyThreeState, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [toyDisagg_apply, toyDisaggEntry, toyGen_apply, toyGenEntry,
      toyLambda, detKernel_apply, toyAggMap]

@[simp, grind =]
theorem toyTheta_apply (i j : Fin 2) :
    toyTheta i j = if i = j then (-2 : ℝ) else 2 := by rw [toyTheta_eq, Matrix.of_apply]

/-- The discrete-metric aggregated generator equals `toyTheta`. -/
theorem fusedMatrix_toyDisaggDisc_eq :
    fusedMatrix toyDisaggDisc toyGenDisc toyLambdaDisc = toyTheta := by
  rw [fusedMatrix_def]; ext i j
  simp only [Matrix.mul_apply, sum_toyThreeStateDisc]
  fin_cases i <;> fin_cases j <;>
    norm_num [toyDisaggDisc_apply, toyDisaggEntry, toyGenDisc_apply, toyGenEntry,
      toyLambdaDisc, detKernel_apply, toyAggMapDisc, toyTheta_apply]

/-- `toyTheta` is a Markov generator. -/
theorem isMarkovGenerator_toyTheta : toyTheta.IsMarkovGenerator :=
  isMarkovGenerator_fusedMatrix_of_isMarkovSection isMarkovSection_toyDisagg
    isMarkovGenerator_toyGen

/-- Exact generator residual `toyTheta * toyDisagg - toyDisagg * toyGen`. -/
theorem toyResidual_eq :
    toyTheta * toyDisagg - toyDisagg * toyGen =
      Matrix.of fun (i : Fin 2) (j : ToyThreeState) ↦
        if i = 0 then (if j.val = 0 then -1 else if j.val = 1 then 1 else 0)
        else (if j.val = 0 then 1 else if j.val = 1 then -1 else 0) := by
  ext i ⟨j⟩; simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, sum_toyThreeState,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [toyTheta_apply, toyDisagg_apply, toyDisaggEntry, toyGen_apply, toyGenEntry]

/-- Exact row-wise Wasserstein norm of `toyTheta * toyDisagg - toyDisagg * toyGen`. -/
theorem rowWassersteinNorm_toyResidual (i : Fin 2) :
    rowWassersteinNorm (toyTheta * toyDisagg - toyDisagg * toyGen) i = 1 := by
  have hrow := sum_row_sub_mul_eq_zero_of_isMarkovGenerator isMarkovGenerator_toyTheta
    isMarkovSection_toyDisagg.isStochasticMatrix isMarkovGenerator_toyGen i
  have hle : ∀ f : ToyThreeState → ℝ, IsLipOne f →
      (toyTheta * toyDisagg - toyDisagg * toyGen) i ⬝ᵥ f ≤ 1 := fun f hf ↦ by
    have h01 := abs_le.mp ((isLipOne_iff f).mp hf ⟨0⟩ ⟨1⟩)
    norm_num [dist_toyThreeState_eq, toyPos] at h01
    rw [dotProduct, sum_toyThreeState, toyResidual_eq]
    fin_cases i <;> norm_num <;> linarith
  let f₀ : ToyThreeState → ℝ := fun s ↦ if i = 0 then (if s.val = 1 then 1 else 0)
    else (if s.val = 0 then 1 else 0)
  have hf₀ : IsLipOne f₀ := fun ⟨a⟩ ⟨b⟩ ↦ by
    fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [f₀, dist_toyThreeState_eq, toyPos]
  have hval : (toyTheta * toyDisagg - toyDisagg * toyGen) i ⬝ᵥ f₀ = 1 := by
    rw [dotProduct, sum_toyThreeState, toyResidual_eq]; fin_cases i <;> norm_num [f₀]
  rw [rowWassersteinNorm_eq_sSup_isLipOne hrow]
  refine le_antisymm (csSup_le ⟨0, 0, isLipOne_zero, dotProduct_zero _⟩ ?_)
    (le_csSup ⟨1, ?_⟩ ⟨f₀, hf₀, hval⟩) <;>
  · rintro _ ⟨f, hf, rfl⟩; exact hle f hf

/-- Wasserstein matrix norm of `toyTheta * toyDisagg - toyDisagg * toyGen` equals `1`. -/
theorem wassersteinMatrixNorm_toyResidual :
    wassersteinMatrixNorm (toyTheta * toyDisagg - toyDisagg * toyGen) = 1 := by
  rw [wassersteinMatrixNorm_of_row_sum (sum_row_sub_mul_eq_zero_of_isMarkovGenerator
    isMarkovGenerator_toyTheta isMarkovSection_toyDisagg.isStochasticMatrix
    isMarkovGenerator_toyGen)]
  simp [rowWassersteinNorm_toyResidual]

/-- Discrete-metric row-wise Wasserstein norm of
`toyTheta * toyDisaggDisc - toyDisaggDisc * toyGenDisc` equals `1`. -/
theorem rowWassersteinNorm_toyResidualDisc (i : Fin 2) :
    rowWassersteinNorm (toyTheta * toyDisaggDisc - toyDisaggDisc * toyGenDisc) i = 1 := by
  have hrow := sum_row_sub_mul_eq_zero_of_isMarkovGenerator isMarkovGenerator_toyTheta
    isMarkovSection_toyDisaggDisc.isStochasticMatrix isMarkovGenerator_toyGenDisc i
  rw [rowWassersteinNorm_eq_half_sum_abs_of_discrete (fun _ _ h ↦ dist_toyThreeStateDisc_of_ne h)
    hrow, sum_toyThreeStateDisc]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, sum_toyThreeStateDisc]
  fin_cases i <;>
    norm_num [toyTheta_apply, toyDisaggDisc_apply, toyDisaggEntry, toyGenDisc_apply, toyGenEntry]

/-- Discrete-metric Wasserstein matrix norm of the residual equals `1`. -/
theorem wassersteinMatrixNorm_toyResidualDisc :
    wassersteinMatrixNorm (toyTheta * toyDisaggDisc - toyDisaggDisc * toyGenDisc) = 1 := by
  rw [wassersteinMatrixNorm_of_row_sum (sum_row_sub_mul_eq_zero_of_isMarkovGenerator
    isMarkovGenerator_toyTheta isMarkovSection_toyDisaggDisc.isStochasticMatrix
    isMarkovGenerator_toyGenDisc)]
  simp [rowWassersteinNorm_toyResidualDisc]

/-- Right-derivative error bounds for the aggregated toy CTMC under `ToyThreeState` (line metric):
for all `t ≥ 0`, the error rate is at most `15`, `1 + 14 * W₁`, and `1 + 6 * W₁`. -/
theorem toyError_deriv_le {π₀ : Fin 2 → ℝ} (hπ₀ : IsProbDist π₀) {p₀ : ToyThreeState → ℝ}
    (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ, HasDerivWithinAt
        (fun u ↦ wassersteinVec ((π₀ ᵥ* NormedSpace.exp (u • toyTheta)) ᵥ* toyDisagg)
          (p₀ ᵥ* NormedSpace.exp (u • toyGen))) d (Set.Ioi t) t ∧
      d ≤ 15 ∧
      d ≤ 1 + 14 * wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisagg)
        (p₀ ᵥ* NormedSpace.exp (t • toyGen)) ∧
      d ≤ 1 + 6 * wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisagg)
        (p₀ ᵥ* NormedSpace.exp (t • toyGen)) := by
  have hd := hasDerivWithinAt_wassersteinVec_ctmc hπ₀ isMarkovGenerator_toyTheta
    isMarkovSection_toyDisagg.isStochasticMatrix hp₀ isMarkovGenerator_toyGen ht
  have hK := derivWithin_wassersteinVec_ctmc_le_matrixNorm_linearRicciUpperBound hπ₀
    isMarkovGenerator_toyTheta isMarkovSection_toyDisagg.isStochasticMatrix hp₀
    isMarkovGenerator_toyGen ht
  have hk := derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciLowerBound hπ₀
    isMarkovGenerator_toyTheta isMarkovSection_toyDisagg.isStochasticMatrix hp₀
    isMarkovGenerator_toyGen ht
  have hκ := derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciCurvatureCTMC hπ₀
    isMarkovGenerator_toyTheta isMarkovSection_toyDisagg.isStochasticMatrix hp₀
    isMarkovGenerator_toyGen ht
  rw [hd.derivWithin (uniqueDiffWithinAt_Ioi t)] at hK hk hκ
  rw [wassersteinMatrixNorm_toyResidual, ENNReal.toReal_one, linearRicciUpperBound_toyGen] at hK
  rw [wassersteinMatrixNorm_toyResidual, ENNReal.toReal_one, minRicciLowerBound_toyGen] at hk
  rw [wassersteinMatrixNorm_toyResidual, ENNReal.toReal_one, minRicciCurvatureCTMC_toyGen] at hκ
  simp only [ctmcApproxTransient_def, ctmcTransient_def] at hd hK hk hκ
  exact ⟨_, hd, by linarith, by linarith, by linarith⟩

/-- Integrated linear error bound `\eqref{eq:example_error_bounds}`:
`W₁(p̃_t, p_t) ≤ W₁(p̃_0, p_0) + 15 t` for all `t ≥ 0`. -/
theorem toyError_linear_bound {π₀ : Fin 2 → ℝ} (hπ₀ : IsProbDist π₀) {p₀ : ToyThreeState → ℝ}
    (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisagg)
        (p₀ ᵥ* NormedSpace.exp (t • toyGen)) ≤
      wassersteinVec (π₀ ᵥ* toyDisagg) p₀ + 15 * t := by
  have h := wassersteinVec_ctmc_le_matrixNorm_add_linearRicciUpperBound hπ₀
    isMarkovGenerator_toyTheta isMarkovSection_toyDisagg.isStochasticMatrix hp₀
    isMarkovGenerator_toyGen ht
  rw [wassersteinMatrixNorm_toyResidual, ENNReal.toReal_one, linearRicciUpperBound_toyGen] at h
  exact h.trans_eq (by ring)

/-- Integrated exponential error bound `\eqref{eq:example_error_bounds}` using
`underline{k}(Q) = -14`: `W₁(p̃_t, p_t) ≤ (W₁(p̃_0, p_0) + 1/14) exp(14 t) - 1/14` for `t ≥ 0`. -/
theorem toyError_exp_bound {π₀ : Fin 2 → ℝ} (hπ₀ : IsProbDist π₀) {p₀ : ToyThreeState → ℝ}
    (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisagg)
        (p₀ ᵥ* NormedSpace.exp (t • toyGen)) ≤
      (wassersteinVec (π₀ ᵥ* toyDisagg) p₀ + 1 / 14) * Real.exp (14 * t) - 1 / 14 := by
  have h := wassersteinVec_ctmc_le_exp_minRicciLowerBound hπ₀ isMarkovGenerator_toyTheta
    isMarkovSection_toyDisagg.isStochasticMatrix hp₀ isMarkovGenerator_toyGen ht
  rw [wassersteinMatrixNorm_toyResidual, ENNReal.toReal_one, minRicciLowerBound_toyGen,
    ite_eq_left (by norm_num)] at h
  refine h.trans_eq ?_
  have hexp : -(-14 : ℝ) * t = 14 * t := by ring
  rw [hexp]; ring

/-- Integrated exponential error bound using `underline{κ}(Q) = -6`:
`W₁(p̃_t, p_t) ≤ (W₁(p̃_0, p_0) + 1/6) exp(6 t) - 1/6` for all `t ≥ 0`. -/
theorem toyError_curv_exp_bound {π₀ : Fin 2 → ℝ} (hπ₀ : IsProbDist π₀) {p₀ : ToyThreeState → ℝ}
    (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisagg)
        (p₀ ᵥ* NormedSpace.exp (t • toyGen)) ≤
      (wassersteinVec (π₀ ᵥ* toyDisagg) p₀ + 1 / 6) * Real.exp (6 * t) - 1 / 6 := by
  have h := wassersteinVec_ctmc_le_exp_minRicciCurvatureCTMC hπ₀ isMarkovGenerator_toyTheta
    isMarkovSection_toyDisagg.isStochasticMatrix hp₀ isMarkovGenerator_toyGen ht
  rw [wassersteinMatrixNorm_toyResidual, ENNReal.toReal_one, minRicciCurvatureCTMC_toyGen,
    ite_eq_left (by norm_num)] at h
  refine h.trans_eq ?_
  have hexp : -(-6 : ℝ) * t = 6 * t := by ring
  rw [hexp]; ring

/-- Right-derivative error bounds for the aggregated toy CTMC under the discrete metric:
for all `t ≥ 0`, the error rate is at most `1` and `1 - W₁`. -/
theorem toyErrorDisc_deriv_le {π₀ : Fin 2 → ℝ} (hπ₀ : IsProbDist π₀)
    {p₀ : ToyThreeStateDisc → ℝ} (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ, HasDerivWithinAt
        (fun u ↦ wassersteinVec ((π₀ ᵥ* NormedSpace.exp (u • toyTheta)) ᵥ* toyDisaggDisc)
          (p₀ ᵥ* NormedSpace.exp (u • toyGenDisc))) d (Set.Ioi t) t ∧
      d ≤ 1 ∧
      d ≤ 1 - wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisaggDisc)
        (p₀ ᵥ* NormedSpace.exp (t • toyGenDisc)) := by
  have hd := hasDerivWithinAt_wassersteinVec_ctmc hπ₀ isMarkovGenerator_toyTheta
    isMarkovSection_toyDisaggDisc.isStochasticMatrix hp₀ isMarkovGenerator_toyGenDisc ht
  have hK := derivWithin_wassersteinVec_ctmc_le_matrixNorm_linearRicciUpperBound hπ₀
    isMarkovGenerator_toyTheta isMarkovSection_toyDisaggDisc.isStochasticMatrix hp₀
    isMarkovGenerator_toyGenDisc ht
  have hk := derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciLowerBound hπ₀
    isMarkovGenerator_toyTheta isMarkovSection_toyDisaggDisc.isStochasticMatrix hp₀
    isMarkovGenerator_toyGenDisc ht
  rw [hd.derivWithin (uniqueDiffWithinAt_Ioi t)] at hK hk
  rw [wassersteinMatrixNorm_toyResidualDisc, ENNReal.toReal_one,
    linearRicciUpperBound_toyGenDisc] at hK
  rw [wassersteinMatrixNorm_toyResidualDisc, ENNReal.toReal_one,
    minRicciLowerBound_toyGenDisc] at hk
  simp only [ctmcApproxTransient_def, ctmcTransient_def] at hd hK hk
  exact ⟨_, hd, by linarith, by linarith⟩

/-- Discrete-metric linear error bound: `W₁(p̃_t, p_t) ≤ W₁(p̃_0, p_0) + t` for all `t ≥ 0`. -/
theorem toyErrorDisc_linear_bound {π₀ : Fin 2 → ℝ} (hπ₀ : IsProbDist π₀)
    {p₀ : ToyThreeStateDisc → ℝ} (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisaggDisc)
        (p₀ ᵥ* NormedSpace.exp (t • toyGenDisc)) ≤
      wassersteinVec (π₀ ᵥ* toyDisaggDisc) p₀ + t := by
  have h := wassersteinVec_ctmc_le_matrixNorm_add_linearRicciUpperBound hπ₀
    isMarkovGenerator_toyTheta isMarkovSection_toyDisaggDisc.isStochasticMatrix hp₀
    isMarkovGenerator_toyGenDisc ht
  rw [wassersteinMatrixNorm_toyResidualDisc, ENNReal.toReal_one,
    linearRicciUpperBound_toyGenDisc] at h
  exact h.trans_eq (by ring)

/-- Discrete-metric exponential error bound:
`W₁(p̃_t, p_t) ≤ (W₁(p̃_0, p_0) - 1) exp(-t) + 1` for all `t ≥ 0`. -/
theorem toyErrorDisc_exp_bound {π₀ : Fin 2 → ℝ} (hπ₀ : IsProbDist π₀)
    {p₀ : ToyThreeStateDisc → ℝ} (hp₀ : IsProbDist p₀) {t : ℝ} (ht : 0 ≤ t) :
    wassersteinVec ((π₀ ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisaggDisc)
        (p₀ ᵥ* NormedSpace.exp (t • toyGenDisc)) ≤
      (wassersteinVec (π₀ ᵥ* toyDisaggDisc) p₀ - 1) * Real.exp (-t) + 1 := by
  have h := wassersteinVec_ctmc_le_exp_minRicciLowerBound hπ₀ isMarkovGenerator_toyTheta
    isMarkovSection_toyDisaggDisc.isStochasticMatrix hp₀ isMarkovGenerator_toyGenDisc ht
  rw [wassersteinMatrixNorm_toyResidualDisc, ENNReal.toReal_one, minRicciLowerBound_toyGenDisc,
    ite_eq_left (by norm_num)] at h
  refine h.trans_eq ?_
  have hexp : -(1 : ℝ) * t = -t := by ring
  rw [hexp]; ring

/-- Example initial distribution `p₀ = (1/2, 1/2, 0)` on `ToyThreeState`. -/
noncomputable def toyInitP0 : ToyThreeState → ℝ
  | ⟨0⟩ => 1 / 2 | ⟨1⟩ => 1 / 2 | ⟨2⟩ => 0

/-- `toyInitP0` is a probability distribution. -/
theorem isProbDist_toyInitP0 : IsProbDist toyInitP0 := by
  rw [isProbDist_iff]
  refine ⟨fun ⟨i⟩ ↦ by fin_cases i <;> norm_num [toyInitP0],
    by rw [sum_toyThreeState]; norm_num [toyInitP0]⟩

/-- Aggregated initial distribution `π₀ = (1, 0)` on `Fin 2`. -/
noncomputable def toyInitPi0 : Fin 2 → ℝ
  | 0 => 1 | 1 => 0

/-- `toyInitPi0` is a probability distribution. -/
theorem isProbDist_toyInitPi0 : IsProbDist toyInitPi0 := by
  rw [isProbDist_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [toyInitPi0],
    by rw [Fin.sum_univ_two]; norm_num [toyInitPi0]⟩

/-- `toyInitPi0 ᵥ* toyDisagg = toyInitP0` (exact disaggregation at `t = 0`). -/
theorem toyInitPi0_vecMul_toyDisagg : toyInitPi0 ᵥ* toyDisagg = toyInitP0 := by
  ext ⟨i⟩; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> norm_num [toyInitPi0, toyDisagg_apply, toyDisaggEntry, toyInitP0]

/-- Zero initial Wasserstein approximation error at `t = 0`. -/
theorem wassersteinVec_toyInitPi0_toyDisagg_toyInitP0 :
    wassersteinVec (toyInitPi0 ᵥ* toyDisagg) toyInitP0 = 0 := by
  rw [toyInitPi0_vecMul_toyDisagg]
  exact wassersteinVec_self isProbDist_toyInitP0.nonneg

/-- Closed-form aggregated transient distribution
`πₜ = ((1 + exp (-4 t)) / 2, (1 - exp (-4 t)) / 2)` for all `t : ℝ`. -/
theorem toyInitPi0_vecMul_exp_toyTheta (t : ℝ) :
    toyInitPi0 ᵥ* NormedSpace.exp (t • toyTheta) = fun i : Fin 2 ↦
      if i = 0 then (1 + Real.exp (-4 * t)) / 2 else (1 - Real.exp (-4 * t)) / 2 := by
  let y : ℝ → Fin 2 → ℝ := fun u i ↦
    if i = 0 then (1 + Real.exp (-4 * u)) / 2 else (1 - Real.exp (-4 * u)) / 2
  let d : ℝ → Fin 2 → ℝ := fun u ↦ (toyInitPi0 ᵥ* NormedSpace.exp (u • toyTheta)) - y u
  have hy_deriv : ∀ u : ℝ, HasDerivAt y (y u ᵥ* toyTheta) u := fun u ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-4 * s)) (-4 * Real.exp (-4 * u)) u := by
      simpa [mul_comm] using (((hasDerivAt_id u).const_mul (-4 : ℝ)).exp)
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · have h := ((hasDerivAt_const u (1 : ℝ)).fun_add hexp).div_const 2
      exact h.congr_deriv
        (by simp [y, Matrix.vecMul, dotProduct, Fin.sum_univ_two, toyTheta_apply]; ring)
    · have h := ((hasDerivAt_const u (1 : ℝ)).fun_sub hexp).div_const 2
      exact h.congr_deriv
        (by simp [y, Matrix.vecMul, dotProduct, Fin.sum_univ_two, toyTheta_apply]; ring)
  have hd_deriv : ∀ u : ℝ, HasDerivAt d (d u ᵥ* toyTheta) u := fun u ↦ by
    rw [hasDerivAt_pi]; intro i
    have h1 := hasDerivAt_pi.mp (hasDerivAt_vecMul_exp_smul toyInitPi0 toyTheta u) i
    have h2 := hasDerivAt_pi.mp (hy_deriv u) i
    simpa [d, Matrix.sub_vecMul] using h1.fun_sub h2
  have hd0 : d 0 = 0 := by
    ext i; simp only [d, Pi.sub_apply, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one, y]
    fin_cases i <;> norm_num [toyInitPi0]
  have hs_zero : ∀ u : ℝ, d u 0 + d u 1 = 0 := fun u ↦ by
    have hs_at : ∀ x : ℝ, HasDerivAt (fun s ↦ d s 0 + d s 1) 0 x := fun x ↦ by
      have h := (hasDerivAt_pi.mp (hd_deriv x) 0).fun_add (hasDerivAt_pi.mp (hd_deriv x) 1)
      exact h.congr_deriv
        (by simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, toyTheta_apply]; ring)
    have hs_diff : Differentiable ℝ (fun x ↦ d x 0 + d x 1) := fun x ↦ (hs_at x).differentiableAt
    have hs_deriv : ∀ x : ℝ, deriv (fun s ↦ d s 0 + d s 1) x = 0 := fun x ↦ (hs_at x).deriv
    simpa [hd0] using is_const_of_deriv_eq_zero hs_diff hs_deriv u 0
  have hd1_neg : ∀ u : ℝ, d u 1 = -d u 0 := fun u ↦ by linarith [hs_zero u]
  let z : ℝ → ℝ := fun u ↦ Real.exp (4 * u) * d u 0
  have hz_zero : ∀ u : ℝ, z u = 0 := fun u ↦ by
    have hz_at : ∀ x : ℝ, HasDerivAt z 0 x := fun x ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (4 * s)) (4 * Real.exp (4 * x)) x := by
        simpa [mul_comm] using (((hasDerivAt_id x).const_mul (4 : ℝ)).exp)
      have hd0_at : HasDerivAt (fun s ↦ d s 0) (-4 * d x 0) x := by
        have h := hasDerivAt_pi.mp (hd_deriv x) 0
        rw [show (d x ᵥ* toyTheta) 0 = -4 * d x 0 by
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, toyTheta_apply, hd1_neg x]; ring] at h
        exact h
      exact (hexp.fun_mul hd0_at).congr_deriv (by ring)
    have hz_diff : Differentiable ℝ z := fun x ↦ (hz_at x).differentiableAt
    have hz_deriv : ∀ x : ℝ, deriv z x = 0 := fun x ↦ (hz_at x).deriv
    simpa [z, hd0] using is_const_of_deriv_eq_zero hz_diff hz_deriv u 0
  have hd0t : d t 0 = 0 := (mul_eq_zero.mp (hz_zero t)).resolve_left (Real.exp_pos _).ne'
  have hdt : d t = 0 := by
    ext i; fin_cases i
    · change d t 0 = 0; exact hd0t
    · change d t 1 = 0; rw [hd1_neg t, hd0t, neg_zero]
  exact sub_eq_zero.mp hdt

/-- Closed-form disaggregated approximate transient distribution `p̃_t = π_t * toyDisagg`. -/
theorem toyApproxTransient_eq (t : ℝ) :
    (toyInitPi0 ᵥ* NormedSpace.exp (t • toyTheta)) ᵥ* toyDisagg = fun s : ToyThreeState ↦
      match s.val with
      | 0 => (1 + Real.exp (-4 * t)) / 4
      | 1 => (1 + Real.exp (-4 * t)) / 4
      | 2 => (1 - Real.exp (-4 * t)) / 2 := by
  rw [toyInitPi0_vecMul_exp_toyTheta]
  ext ⟨i⟩; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> norm_num [toyDisagg_apply, toyDisaggEntry] <;> ring

end ToyAggregation

end Papers.arxiv_2512_16634
