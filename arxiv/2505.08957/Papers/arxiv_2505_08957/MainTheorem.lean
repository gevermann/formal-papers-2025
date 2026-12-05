module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Feng, Piotr Indyk, "Even Faster
   Algorithm for the Chamfer Distance", arXiv:2505.08957, https://arxiv.org/abs/2505.08957.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.MeasureTheory.Measure.Basic
public import Papers.arxiv_2505_08957.Defs
public import Papers.arxiv_2505_08957.QuadTree
public import Papers.arxiv_2505_08957.Tournament
public import Papers.arxiv_2505_08957.RejectionSampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 2) & Theorem 1.1: End-to-End `Chamfer-Estimate`

Formalization of Theorems 5.8, 5.9 (L1040–1056), and Theorem 1.1 (`t:main`, L337–342) of
Ying Feng and Piotr Indyk, *Even Faster Algorithm for the Chamfer Distance* (`arXiv:2505.08957`):
- **Theorem 5.8 (`theorem_chamfer_estimate_correct`)**: Repaired two-batch `Chamfer-Estimate`
  achieves `(1 ± ε)`-approximation with probability `≥ 4 / 5` given a `(1 / (50 D))`-Chamfer
  distribution `P` and Condition 5.3.
- **Theorem 1.1 Correctness (`theorem_main_correct`)**: Full end-to-end coupling of `QuadTree`
  (Theorem 3.5), `Tournament` (Theorem 4.6), and two-batch `RejectionSampling` (Theorem 5.8) via
  clamped `Tournament` estimates, proving `(1 ± ε) * CH(A, B)` with probability `≥ 1 / 2` for all
  `n ≥ 20`.
- **Theorem 5.9 & Theorem 1.1 Runtime (`theorem_chamfer_estimate_time`)**: End-to-end runtime
  `O(n d (log log n + log(1/ε) + 1) / ε²)`.

## Main definitions

* `Papers.arxiv_2505_08957.clampedEst`, `twoBatchAcc`, `twoBatchPMF`, `twoBatchChamferEst`.
* `Papers.arxiv_2505_08957.chamferEstimateTotalCost`.

## Main results

* `Papers.arxiv_2505_08957.theorem_chamfer_estimate_correct` (Theorem 5.8, repaired two-batch).
* `Papers.arxiv_2505_08957.theorem_main_correct` (Theorem 1.1 correctness).
* `Papers.arxiv_2505_08957.theorem_chamfer_estimate_time` (Theorem 5.9 & Theorem 1.1 runtime).
-/

public section

namespace Papers.arxiv_2505_08957

open MeasureTheory ProbabilityTheory Finset Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-! ### Theorem 5.8 (Repaired Two-Batch `Chamfer-Estimate`) & Theorem 1.1 (`t:main`) -/

/-- Clamped `Tournament` distance estimate `D̂'(a) = min(D'(a), 2 * opt_a)`: agrees with `D'(a)`
when `D'(a) ≤ 2 * opt_a` and unconditionally satisfies Condition 5.3 when `opt_a ≤ D'(a)`. -/
def clampedEst {d : ℕ} {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty)
    (D' : {a // a ∈ A} → ℝ) (a : {a // a ∈ A}) : ℝ :=
  min (D' a) (2 * optDist B hB a.1)

/-- If `opt_a ≤ D' a`, then `clampedEst` satisfies `TournamentPointwiseSucceeds`. -/
theorem tournamentPointwiseSucceeds_clampedEst {d : ℕ} {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty)
    (D' : {a // a ∈ A} → ℝ) (hge : ∀ a, optDist B hB a.1 ≤ D' a) :
    TournamentPointwiseSucceeds A B hB (clampedEst hB D') :=
  tournamentPointwiseSucceeds_iff.mpr fun a ↦
    ⟨le_min (hge a) (by linarith [optDist_nonneg B hB a.1]), min_le_right _ _⟩

/-- Acceptance probability used in Batch 2 of the repaired two-batch `Chamfer-Estimate` algorithm,
using Batch 1's total estimate `D'_est` and deterministic threshold `M = 200 * D_bound`, clamped
to `[0, 1]` for totalized safety. -/
noncomputable def twoBatchAcc {d : ℕ} {A : Finset (Fin d → ℝ)}
    (P : PMF {a // a ∈ A}) (D' : {a // a ∈ A} → ℝ) (D_bound D'_est : ℝ)
    (a : {a // a ∈ A}) : ℝ :=
  if (P a).toReal = 0 ∨ D'_est ≤ 0 then 0
  else min 1 (max 0 (D' a / (200 * D_bound * D'_est * (P a).toReal)))

/-- `twoBatchAcc` always lies in `[0, 1]`. -/
theorem twoBatchAcc_mem_Icc {d : ℕ} {A : Finset (Fin d → ℝ)}
    (P : PMF {a // a ∈ A}) (D' : {a // a ∈ A} → ℝ) (D_bound D'_est : ℝ) (a : {a // a ∈ A}) :
    0 ≤ twoBatchAcc P D' D_bound D'_est a ∧ twoBatchAcc P D' D_bound D'_est a ≤ 1 := by
  unfold twoBatchAcc
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩

/-- Two-batch `Chamfer-Estimate` sampling distribution for fixed `(P, D')`:
1. Batch 1 draws `x₁ : Fin q₁ → {a // a ∈ A}` i.i.d. from `P` for `D'_est = importanceEst P D' x₁`.
2. Batch 2 draws `q₂` i.i.d. rejection trials using deterministic threshold `M = 200 * D_bound`
   and Batch 1's `D'_est`. -/
noncomputable def twoBatchPMF {d : ℕ} {A : Finset (Fin d → ℝ)}
    (P : PMF {a // a ∈ A}) (D' : {a // a ∈ A} → ℝ) (D_bound : ℝ) (q₁ q₂ : ℕ) :
    PMF ((Fin q₁ → {a // a ∈ A}) × (Fin q₂ → {a // a ∈ A} × Bool)) :=
  (Cslib.Probability.PMF.iid P q₁).bind fun x₁ ↦
    let D'_est := importanceEst P D' x₁
    (Cslib.Probability.PMF.iid
      (rejTrial P (twoBatchAcc P D' D_bound D'_est)
        (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).1)
        (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).2)) q₂).map fun z₂ ↦ (x₁, z₂)

/-- Point-mass formula for `twoBatchPMF`. -/
private theorem twoBatchPMF_apply_toReal {d q₁ q₂ : ℕ} {A : Finset (Fin d → ℝ)}
    (P : PMF {a // a ∈ A}) (D' : {a // a ∈ A} → ℝ) (D_bound : ℝ)
    (x₁ : Fin q₁ → {a // a ∈ A}) (z₂ : Fin q₂ → {a // a ∈ A} × Bool) :
    (twoBatchPMF P D' D_bound q₁ q₂ (x₁, z₂)).toReal =
      ((Cslib.Probability.PMF.iid P q₁) x₁).toReal *
      ∏ j : Fin q₂, (P (z₂ j).1).toReal *
        (if (z₂ j).2 then twoBatchAcc P D' D_bound (importanceEst P D' x₁) (z₂ j).1
         else 1 - twoBatchAcc P D' D_bound (importanceEst P D' x₁) (z₂ j).1) := by
  classical
  unfold twoBatchPMF
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  have hterm : ∀ x : Fin q₁ → {a // a ∈ A},
      ((Cslib.Probability.PMF.iid P q₁) x *
        ((Cslib.Probability.PMF.iid
          (rejTrial P (twoBatchAcc P D' D_bound (importanceEst P D' x))
            (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).1)
            (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).2)) q₂).map
          fun z ↦ (x, z)) (x₁, z₂)).toReal =
      if x = x₁ then
        ((Cslib.Probability.PMF.iid P q₁) x₁).toReal *
        ∏ j : Fin q₂, (P (z₂ j).1).toReal *
          (if (z₂ j).2 then twoBatchAcc P D' D_bound (importanceEst P D' x₁) (z₂ j).1
           else 1 - twoBatchAcc P D' D_bound (importanceEst P D' x₁) (z₂ j).1)
      else 0 := by
    intro x
    rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
    by_cases hxx : x = x₁
    · subst hxx
      simp only [↓reduceIte, Prod.mk.injEq, true_and]
      have hsum_z : (∑ z : Fin q₂ → {a // a ∈ A} × Bool,
          if z₂ = z then
            (Cslib.Probability.PMF.iid
              (rejTrial P (twoBatchAcc P D' D_bound (importanceEst P D' x))
                (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).1)
                (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).2)) q₂) z
          else 0) =
          (Cslib.Probability.PMF.iid
            (rejTrial P (twoBatchAcc P D' D_bound (importanceEst P D' x))
              (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).1)
              (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).2)) q₂) z₂ :=
        by simp
      rw [hsum_z]
      congr 1
      rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact rejTrial_apply_toReal P
        (twoBatchAcc P D' D_bound (importanceEst P D' x))
        (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).1)
        (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x) a).2)
        (z₂ j).1 (z₂ j).2
    · have hx1x : x₁ ≠ x := Ne.symm hxx
      simp [hxx, hx1x]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  simp

/-- Output of repaired two-batch `Chamfer-Estimate` (returning `none` on failure when fewer than
`s` Batch-2 samples are accepted, or `some ((1 / s) * ∑ opt_{s_j} / (D'(s_j) / D'_est))` matching
Figure 3 Line 5, L958). -/
noncomputable def twoBatchChamferEst {d q₁ q₂ : ℕ} {A B : Finset (Fin d → ℝ)} (hB : B.Nonempty)
    (P : PMF {a // a ∈ A}) (D' : {a // a ∈ A} → ℝ) (s : ℕ)
    (sample : (Fin q₁ → {a // a ∈ A}) × (Fin q₂ → {a // a ∈ A} × Bool)) : Option ℝ :=
  let D'_est := importanceEst P D' sample.1
  (extractFirstS s sample.2).map fun S ↦
    (∑ j : Fin s, optDist B hB (S j).1 / (D' (S j) / D'_est)) / (s : ℝ)

/-- Helper (Batch 1 of Theorem 5.8): with `q₁ ≥ 18000 D / ε²` i.i.d. draws from a
`(1 / (50 D))`-Chamfer distribution `P`, `importanceEst P D' x₁` lies in `(1 ± ε / 3) * Z` with
probability at least `9 / 10`. -/
private theorem batch1_good_prob_ge {d q₁ : ℕ} {A B : Finset (Fin d → ℝ)}
    (hB : B.Nonempty) (hCH : 0 < chamferDist A B hB)
    {D_bound ε : ℝ} (hD_pos : 0 < D_bound) (hε0 : 0 < ε)
    (hq₁_pos : 1 ≤ q₁) (hq₁ : 18000 * D_bound / ε ^ 2 ≤ (q₁ : ℝ))
    (P : PMF {a // a ∈ A}) (hP : IsChamferDist A B hB (1 / (50 * D_bound)) P)
    (D' : {a // a ∈ A} → ℝ) (hD' : TournamentPointwiseSucceeds A B hB D') :
    let Z := ∑ a : {a // a ∈ A}, D' a
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure
        {x₁ | (1 - ε / 3) * Z ≤ importanceEst P D' x₁ ∧
          importanceEst P D' x₁ ≤ (1 + ε / 3) * Z}).toReal := by
  intro Z
  classical
  set CH := chamferDist A B hB
  have hD'_pt := tournamentPointwiseSucceeds_iff.mp hD'
  have hP_mul : ∀ a : {a // a ∈ A},
      (1 / (50 * D_bound)) * optDist B hB a.1 ≤ (P a).toReal * CH := fun a ↦ by
    have h1 := (isChamferDist_iff_div hCH).mp hP a
    rw [mul_div_assoc', div_le_iff₀ hCH] at h1
    exact h1
  have hCH_eq : CH = ∑ a : {a // a ∈ A}, optDist B hB a.1 := by
    dsimp only [CH]; rw [chamferDist_eq_sum]; exact (Finset.sum_attach A _).symm
  have hZ_ge : CH ≤ Z := by
    rw [hCH_eq]; exact Finset.sum_le_sum fun a _ ↦ (hD'_pt a).1
  have hZ_pos : 0 < Z := lt_of_lt_of_le hCH hZ_ge
  have hD'_nn : ∀ a, 0 ≤ D' a := fun a ↦ le_trans (optDist_nonneg B hB a.1) (hD'_pt a).1
  have hsupp : ∀ a : {a // a ∈ A}, 0 < optDist B hB a.1 → 0 < (P a).toReal := by
    intro a hpos
    have h1 := hP_mul a
    have hlhs : 0 < (1 / (50 * D_bound)) * optDist B hB a.1 := by positivity
    by_contra hle; push Not at hle
    have h0 : (P a).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [h0, zero_mul] at h1; linarith
  let φ : {a // a ∈ A} → ℝ := fun a ↦ D' a / (P a).toReal
  have hPφ : ∀ a : {a // a ∈ A}, (P a).toReal * φ a = D' a := by
    intro a
    by_cases hp0 : (P a).toReal = 0
    · have hopt0 : optDist B hB a.1 = 0 := by
        by_contra hne
        linarith [hsupp a (lt_of_le_of_ne (optDist_nonneg B hB a.1) (Ne.symm hne))]
      have hD'0 : D' a = 0 := by
        have ⟨hlo, hhi⟩ := hD'_pt a; rw [hopt0, mul_zero] at hhi; rw [hopt0] at hlo; linarith
      simp [φ, hp0, hD'0]
    · dsimp only [φ]; exact mul_div_cancel₀ _ hp0
  have hμ1 : pmfExpect P φ = Z := by
    rw [pmfExpect_eq]; exact Finset.sum_congr rfl fun a _ ↦ hPφ a
  have hsec1 : pmfExpect P (fun a ↦ φ a ^ 2) ≤ 200 * D_bound * Z ^ 2 := by
    have hpt : ∀ a : {a // a ∈ A}, (P a).toReal * φ a ^ 2 ≤ 100 * D_bound * CH * D' a := by
      intro a
      by_cases hp0 : (P a).toReal = 0
      · have hopt0 : optDist B hB a.1 = 0 := by
          by_contra hne
          linarith [hsupp a (lt_of_le_of_ne (optDist_nonneg B hB a.1) (Ne.symm hne))]
        have hD'0 : D' a = 0 := by
          have ⟨hlo, hhi⟩ := hD'_pt a; rw [hopt0, mul_zero] at hhi; rw [hopt0] at hlo; linarith
        simp [hp0, hD'0]
      · have hp_pos : 0 < (P a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
        have h1 : (P a).toReal * φ a ^ 2 = D' a ^ 2 / (P a).toReal := by dsimp only [φ]; field_simp
        rw [h1, div_le_iff₀ hp_pos]
        have h2 := hP_mul a
        have h3 := (hD'_pt a).2
        have h4 : D' a ≤ 100 * D_bound * ((P a).toReal * CH) := by
          have : optDist B hB a.1 ≤ 50 * D_bound * ((P a).toReal * CH) := by
            have hD_ne : 50 * D_bound ≠ 0 := by positivity
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 50 * D_bound)
            have hsimp : 50 * D_bound * (1 / (50 * D_bound) * optDist B hB a.1) =
                optDist B hB a.1 := by field_simp
            linarith
          linarith
        nlinarith [hD'_nn a]
    calc pmfExpect P (fun a ↦ φ a ^ 2)
        = ∑ a : {a // a ∈ A}, (P a).toReal * φ a ^ 2 := pmfExpect_eq P _
      _ ≤ ∑ a : {a // a ∈ A}, 100 * D_bound * CH * D' a := Finset.sum_le_sum fun a _ ↦ hpt a
      _ = 100 * D_bound * CH * Z := (Finset.mul_sum _ _ _).symm
      _ ≤ 100 * D_bound * Z * Z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ_ge (by positivity)) hZ_pos.le
      _ ≤ 200 * D_bound * Z ^ 2 := by nlinarith [sq_nonneg Z]
  let Good1 : Set (Fin q₁ → {a // a ∈ A}) :=
    {x₁ | (1 - ε / 3) * Z ≤ importanceEst P D' x₁ ∧ importanceEst P D' x₁ ≤ (1 + ε / 3) * Z}
  have hvar : pmfExpect (Cslib.Probability.PMF.iid P q₁)
      (fun x₁ ↦ (importanceEst P D' x₁ - Z) ^ 2) ≤ 200 * D_bound * Z ^ 2 / (q₁ : ℝ) := by
    have heq : importanceEst P D' = fun x₁ ↦ (∑ i : Fin q₁, φ (x₁ i)) / (q₁ : ℝ) :=
      funext fun x₁ ↦ importanceEst_eq P D' x₁
    rw [heq, ← hμ1, pmfVar_iid_avg P hq₁_pos φ, hμ1]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Z]) (Nat.cast_nonneg q₁)
  have hcheb := pmf_chebyshev (Cslib.Probability.PMF.iid P q₁)
    (importanceEst P D') Z (by positivity : 0 < (ε / 3) * Z)
  have hbad_le : ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure
      {x₁ | (ε / 3) * Z ≤ |importanceEst P D' x₁ - Z|}).toReal ≤ 1 / 10 := by
    have hcalc : (200 * D_bound * Z ^ 2 / (q₁ : ℝ)) / ((ε / 3) * Z) ^ 2 =
        1800 * D_bound / ((q₁ : ℝ) * ε ^ 2) := by
      have hZ_ne : Z ≠ 0 := hZ_pos.ne'
      have hq_ne : (q₁ : ℝ) ≠ 0 := by positivity
      have hε_ne : ε ≠ 0 := hε0.ne'
      field_simp; ring
    have hbd : 1800 * D_bound / ((q₁ : ℝ) * ε ^ 2) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_right hq₁ (sq_nonneg ε)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hε0).ne'] at h1
      linarith
    calc ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure
            {x₁ | (ε / 3) * Z ≤ |importanceEst P D' x₁ - Z|}).toReal
        ≤ pmfExpect (Cslib.Probability.PMF.iid P q₁)
            (fun x₁ ↦ (importanceEst P D' x₁ - Z) ^ 2) / ((ε / 3) * Z) ^ 2 := hcheb
      _ ≤ (200 * D_bound * Z ^ 2 / (q₁ : ℝ)) / ((ε / 3) * Z) ^ 2 :=
          div_le_div_of_nonneg_right hvar (by positivity)
      _ = 1800 * D_bound / ((q₁ : ℝ) * ε ^ 2) := hcalc
      _ ≤ 1 / 10 := hbd
  have hsub : Good1ᶜ ⊆ {x₁ | (ε / 3) * Z ≤ |importanceEst P D' x₁ - Z|} := by
    intro x₁ hx₁
    simp only [Set.mem_compl_iff, Good1, Set.mem_ofPred_eq, not_and_or, not_le] at hx₁
    simp only [Set.mem_ofPred_eq, le_abs]
    rcases hx₁ with hlt | hgt
    · right; linarith
    · left; linarith
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid P q₁) Good1
  have hmono : ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure Good1ᶜ).toReal ≤
      ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure
        {x₁ | (ε / 3) * Z ≤ |importanceEst P D' x₁ - Z|}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure.mono hsub)
  linarith

/-- Helper (Batch 2 of Theorem 5.8): conditioned on a good Batch-1 estimate
`D'_est ∈ (1 ± ε / 3) * Z`, `q₂ ≥ 100000 D / ε²` rejection-sampling trials succeed and output
a `(1 ± ε)`-approximation to `CH(A, B)` with probability at least `9 / 10`. -/
private theorem batch2_good_prob_ge {d q₁ q₂ s : ℕ} {A B : Finset (Fin d → ℝ)}
    (hB : B.Nonempty) (hCH : 0 < chamferDist A B hB)
    {D_bound ε : ℝ} (hD_pos : 0 < D_bound) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq₂_pos : 1 ≤ q₂) (hq₂ : 100000 * D_bound / ε ^ 2 ≤ (q₂ : ℝ))
    (hs_pos : 1 ≤ s) (hs_lo : 180 / ε ^ 2 ≤ (s : ℝ)) (hs_hi : (s : ℝ) ≤ 181 / ε ^ 2)
    (P : PMF {a // a ∈ A}) (hP : IsChamferDist A B hB (1 / (50 * D_bound)) P)
    (D' : {a // a ∈ A} → ℝ) (hD' : TournamentPointwiseSucceeds A B hB D')
    (x₁ : Fin q₁ → {a // a ∈ A})
    (hlo1 : (1 - ε / 3) * (∑ a : {a // a ∈ A}, D' a) ≤ importanceEst P D' x₁)
    (hhi1 : importanceEst P D' x₁ ≤ (1 + ε / 3) * (∑ a : {a // a ∈ A}, D' a)) :
    let D'_est := importanceEst P D' x₁
    let T := rejTrial P (twoBatchAcc P D' D_bound D'_est)
      (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).1)
      (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).2)
    (9 / 10 : ℝ) ≤
      ((Cslib.Probability.PMF.iid T q₂).toOuterMeasure
        {z₂ | ∃ est, twoBatchChamferEst hB P D' s (x₁, z₂) = some est ∧
          (1 - ε) * chamferDist A B hB ≤ est ∧ est ≤ (1 + ε) * chamferDist A B hB}).toReal := by
  intro D'_est T
  classical
  set CH := chamferDist A B hB
  set Z := ∑ a : {a // a ∈ A}, D' a
  have hD'_pt := tournamentPointwiseSucceeds_iff.mp hD'
  have hP_mul : ∀ a : {a // a ∈ A},
      (1 / (50 * D_bound)) * optDist B hB a.1 ≤ (P a).toReal * CH := fun a ↦ by
    have h1 := (isChamferDist_iff_div hCH).mp hP a
    rw [mul_div_assoc', div_le_iff₀ hCH] at h1
    exact h1
  have hCH_eq : CH = ∑ a : {a // a ∈ A}, optDist B hB a.1 := by
    dsimp only [CH]; rw [chamferDist_eq_sum]; exact (Finset.sum_attach A _).symm
  have hZ_ge : CH ≤ Z := by
    rw [hCH_eq]; exact Finset.sum_le_sum fun a _ ↦ (hD'_pt a).1
  have hZ_le : Z ≤ 2 * CH := by
    rw [hCH_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun a _ ↦ (hD'_pt a).2
  have hZ_pos : 0 < Z := lt_of_lt_of_le hCH hZ_ge
  have hD'_nn : ∀ a, 0 ≤ D' a := fun a ↦ le_trans (optDist_nonneg B hB a.1) (hD'_pt a).1
  have hsupp : ∀ a : {a // a ∈ A}, 0 < optDist B hB a.1 → 0 < (P a).toReal := by
    intro a hpos
    have h1 := hP_mul a
    have hlhs : 0 < (1 / (50 * D_bound)) * optDist B hB a.1 := by positivity
    by_contra hle; push Not at hle
    have h0 : (P a).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
    rw [h0, zero_mul] at h1; linarith
  let Q := weightsToPMF D' hD'_nn hZ_pos
  have hQ_chamfer : IsChamferDist A B hB (1 / 2) Q := by
    rw [isChamferDist_iff_div hCH]
    intro a
    rw [weightsToPMF_toReal, mul_div_assoc', div_le_iff₀ hCH]
    change (1 / 2 : ℝ) * optDist B hB a.1 ≤ (D' a / Z) * CH
    rw [div_mul_eq_mul_div (D' a), le_div_iff₀ hZ_pos]
    nlinarith [optDist_nonneg B hB a.1, (hD'_pt a).1]
  let E_Q : Set (Fin s → {a // a ∈ A}) :=
    {S | (1 - ε / 3) * CH ≤ importanceEst Q (fun a ↦ optDist B hB a.1) S ∧
         importanceEst Q (fun a ↦ optDist B hB a.1) S ≤ (1 + ε / 3) * CH}
  have hEQ_ge : (19 / 20 : ℝ) ≤ ((Cslib.Probability.PMF.iid Q s).toOuterMeasure E_Q).toReal := by
    have hgen := lemma_general hs_pos hB hCH (f := 1 / 2) (h := 1) (κ := ε / 3)
      (by norm_num) (le_refl 1) (by linarith) Q hQ_chamfer
      (fun a ↦ optDist B hB a.1) (fun a ↦ ⟨le_rfl, by simp⟩)
    have hbd : ((1 : ℝ) ^ 2 / (1 / 2) - 1) / ((s : ℝ) * (ε / 3) ^ 2) ≤ 1 / 20 := by
      have hsimp : ((1 : ℝ) ^ 2 / (1 / 2) - 1) / ((s : ℝ) * (ε / 3) ^ 2) =
          9 / ((s : ℝ) * ε ^ 2) := by
        have hs_ne : (s : ℝ) ≠ 0 := by positivity
        have hε_ne : ε ≠ 0 := hε0.ne'
        field_simp; ring
      rw [hsimp, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 := mul_le_mul_of_nonneg_right hs_lo (sq_nonneg ε)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hε0).ne'] at h1
      linarith
    have hsub : E_Qᶜ ⊆ {S | importanceEst Q (fun a ↦ optDist B hB a.1) S ≤ (1 - ε / 3) * CH} ∪
        {S | (1 + ε / 3) * 1 * CH ≤ importanceEst Q (fun a ↦ optDist B hB a.1) S} := by
      intro S hS
      simp only [Set.mem_compl_iff, E_Q, Set.mem_ofPred_eq, not_and_or, not_le] at hS
      simp only [Set.mem_union, Set.mem_ofPred_eq, mul_one]
      rcases hS with hlt | hgt
      · left; exact le_of_lt hlt
      · right; exact le_of_lt hgt
    have hunion : ((Cslib.Probability.PMF.iid Q s).toOuterMeasure E_Qᶜ).toReal ≤
        ((Cslib.Probability.PMF.iid Q s).toOuterMeasure
          {S | importanceEst Q (fun a ↦ optDist B hB a.1) S ≤ (1 - ε / 3) * CH}).toReal +
        ((Cslib.Probability.PMF.iid Q s).toOuterMeasure
          {S | (1 + ε / 3) * 1 * CH ≤ importanceEst Q (fun a ↦ optDist B hB a.1) S}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      have hnn : 0 ≤ ((Cslib.Probability.PMF.iid Q s) S).toReal := ENNReal.toReal_nonneg
      by_cases hS : S ∈ E_Qᶜ
      · rcases hsub hS with h1 | h2 <;> (simp only [hS, ↓reduceIte]; split_ifs <;> linarith)
      · simp only [hS, ↓reduceIte]; split_ifs <;> linarith
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.iid Q s) E_Q
    linarith
  have hD'_est_ge : (2 / 3) * Z ≤ D'_est := by nlinarith
  have hD'_est_le : D'_est ≤ (4 / 3) * Z := by nlinarith
  have hD'_est_pos : 0 < D'_est := by linarith
  -- On Good1, twoBatchAcc equals the unclamped ratio D' a / (200 * D_bound * D'_est * P a) ≤ 1
  have hacc_simp : ∀ a : {a // a ∈ A},
      twoBatchAcc P D' D_bound D'_est a =
      if (P a).toReal = 0 then 0 else D' a / (200 * D_bound * D'_est * (P a).toReal) := by
    intro a
    unfold twoBatchAcc
    have hnotle : ¬ D'_est ≤ 0 := not_le.mpr hD'_est_pos
    simp only [hnotle, or_false]
    split_ifs with hp0
    · rfl
    · have hp_pos : 0 < (P a).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
      have hnn : 0 ≤ D' a / (200 * D_bound * D'_est * (P a).toReal) :=
        div_nonneg (hD'_nn a) (by positivity)
      have hle1 : D' a / (200 * D_bound * D'_est * (P a).toReal) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h1 := hP_mul a
        have h2 : optDist B hB a.1 ≤ 50 * D_bound * ((P a).toReal * CH) := by
          have hD_ne : 50 * D_bound ≠ 0 := by positivity
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 50 * D_bound)
          have hsimp : 50 * D_bound * (1 / (50 * D_bound) * optDist B hB a.1) =
              optDist B hB a.1 := by field_simp
          linarith
        have h3 : D' a ≤ 100 * D_bound * ((P a).toReal * CH) := by linarith [(hD'_pt a).2]
        have h4 : CH ≤ (3 / 2) * D'_est := by linarith
        have h5 : (P a).toReal * CH ≤ (P a).toReal * ((3 / 2) * D'_est) :=
          mul_le_mul_of_nonneg_left h4 hp_pos.le
        have h6 : 100 * D_bound * ((P a).toReal * CH) ≤
            100 * D_bound * ((P a).toReal * ((3 / 2) * D'_est)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h7 : 0 ≤ 50 * D_bound * D'_est * (P a).toReal := by positivity
        linarith
      rw [max_eq_right hnn, min_eq_right hle1]
  have hp_acc_eq : pmfExpect P (twoBatchAcc P D' D_bound D'_est) =
      Z / (200 * D_bound * D'_est) := by
    rw [pmfExpect_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hacc_simp a]
    split_ifs with hp0
    · have hopt0 : optDist B hB a.1 = 0 := by
        by_contra hne
        linarith [hsupp a (lt_of_le_of_ne (optDist_nonneg B hB a.1) (Ne.symm hne))]
      have hD'0 : D' a = 0 := by
        have ⟨hlo, hhi⟩ := hD'_pt a; rw [hopt0, mul_zero] at hhi; rw [hopt0] at hlo; linarith
      simp [hp0, hD'0]
    · field_simp
  have hp_acc_pos : 0 < pmfExpect P (twoBatchAcc P D' D_bound D'_est) := by
    rw [hp_acc_eq]; positivity
  have hp_acc_ge : 3 / (800 * D_bound) ≤ pmfExpect P (twoBatchAcc P D' D_bound D'_est) := by
    rw [hp_acc_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hQ_eq : weightsToPMF (fun a ↦ (P a).toReal * twoBatchAcc P D' D_bound D'_est a)
      (fun a ↦ mul_nonneg ENNReal.toReal_nonneg
        (twoBatchAcc_mem_Icc P D' D_bound D'_est a).1)
      (pmfExpect_eq P (twoBatchAcc P D' D_bound D'_est) ▸ hp_acc_pos) = Q := by
    ext a
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ a) (PMF.apply_ne_top Q a),
      weightsToPMF_toReal, weightsToPMF_toReal]
    have hsum_eq : ∑ b : {a // a ∈ A}, (P b).toReal * twoBatchAcc P D' D_bound D'_est b =
        Z / (200 * D_bound * D'_est) := (pmfExpect_eq _ _).symm.trans hp_acc_eq
    rw [hsum_eq, hacc_simp a]
    split_ifs with hp0
    · have hopt0 : optDist B hB a.1 = 0 := by
        by_contra hne
        linarith [hsupp a (lt_of_le_of_ne (optDist_nonneg B hB a.1) (Ne.symm hne))]
      have hD'0 : D' a = 0 := by
        have ⟨hlo, hhi⟩ := hD'_pt a; rw [hopt0, mul_zero] at hhi; rw [hopt0] at hlo; linarith
      simp [hp0, hD'0]
    · have hZ_ne : Z ≠ 0 := hZ_pos.ne'
      have hM_ne : 200 * D_bound * D'_est ≠ 0 := by positivity
      change (P a).toReal * (D' a / (200 * D_bound * D'_est * (P a).toReal)) /
          (Z / (200 * D_bound * D'_est)) = D' a / Z
      field_simp
  have hsub_ev : {z₂ : Fin q₂ → {a // a ∈ A} × Bool | ∃ S ∈ E_Q, extractFirstS s z₂ = some S} ⊆
      {z₂ | ∃ est, twoBatchChamferEst hB P D' s (x₁, z₂) = some est ∧
        (1 - ε) * CH ≤ est ∧ est ≤ (1 + ε) * CH} := by
    intro z₂ ⟨S, hS_mem, hS_eq⟩
    simp only [Set.mem_ofPred_eq, twoBatchChamferEst, hS_eq, Option.map_some, Option.some.injEq,
      exists_eq_left']
    have hest_eq : (∑ j : Fin s, optDist B hB (S j).1 / (D' (S j) / D'_est)) / (s : ℝ) =
        (D'_est / Z) * importanceEst Q (fun a ↦ optDist B hB a.1) S := by
      rw [importanceEst_eq]
      have hterm : ∀ j : Fin s,
          optDist B hB (S j).1 / (D' (S j) / D'_est) =
          (D'_est / Z) * (optDist B hB (S j).1 / (Q (S j)).toReal) := by
        intro j
        rw [weightsToPMF_toReal]
        by_cases h0 : D' (S j) = 0
        · have hopt0 : optDist B hB (S j).1 = 0 :=
            le_antisymm (le_trans (hD'_pt (S j)).1 (le_of_eq h0)) (optDist_nonneg B hB (S j).1)
          simp [hopt0]
        · have hZ_ne : Z ≠ 0 := hZ_pos.ne'
          change optDist B hB (S j).1 / (D' (S j) / D'_est) =
            (D'_est / Z) * (optDist B hB (S j).1 / (D' (S j) / Z))
          field_simp
      simp_rw [hterm]
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hest_eq]
    have ⟨hQ_lo, hQ_hi⟩ := hS_mem
    have hratio_lo : 1 - ε / 3 ≤ D'_est / Z := by
      rw [le_div_iff₀ hZ_pos]; linarith
    have hratio_hi : D'_est / Z ≤ 1 + ε / 3 := by
      rw [div_le_iff₀ hZ_pos]; linarith
    have h1me_nn : 0 ≤ 1 - ε / 3 := by linarith
    have hQ_lo_nn : 0 ≤ (1 - ε / 3) * CH := mul_nonneg h1me_nn hCH.le
    constructor
    · have h1 : (1 - ε / 3) * ((1 - ε / 3) * CH) ≤
          (D'_est / Z) * importanceEst Q (fun a ↦ optDist B hB a.1) S :=
        mul_le_mul hratio_lo hQ_lo hQ_lo_nn (by positivity)
      have h2 : (1 - ε) ≤ (1 - ε / 3) * (1 - ε / 3) := by
        have hsq : 0 ≤ ε ^ 2 / 9 := by positivity
        linarith [show (1 - ε / 3) * (1 - ε / 3) = 1 - 2 / 3 * ε + ε ^ 2 / 9 by ring]
      have h3 : (1 - ε) * CH ≤ (1 - ε / 3) * ((1 - ε / 3) * CH) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hCH.le
      linarith
    · have h1 : (D'_est / Z) * importanceEst Q (fun a ↦ optDist B hB a.1) S ≤
          (1 + ε / 3) * ((1 + ε / 3) * CH) :=
        mul_le_mul hratio_hi hQ_hi (le_trans hQ_lo_nn hQ_lo) (by linarith)
      have h2 : (1 + ε / 3) * (1 + ε / 3) ≤ 1 + ε := by
        have hsq : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε0.le hε1
        linarith [show (1 + ε / 3) * (1 + ε / 3) = 1 + 2 / 3 * ε + ε ^ 2 / 9 by ring]
      have h3 : (1 + ε / 3) * ((1 + ε / 3) * CH) ≤ (1 + ε) * CH := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hCH.le
      linarith
  have hmono : ((Cslib.Probability.PMF.iid T q₂).toOuterMeasure
      {z₂ | ∃ S ∈ E_Q, extractFirstS s z₂ = some S}).toReal ≤
      ((Cslib.Probability.PMF.iid T q₂).toOuterMeasure
        {z₂ | ∃ est, twoBatchChamferEst hB P D' s (x₁, z₂) = some est ∧
          (1 - ε) * CH ≤ est ∧ est ≤ (1 + ε) * CH}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.iid T q₂).toOuterMeasure.mono hsub_ev)
  have hexact := extractFirstS_prob_eq P (twoBatchAcc P D' D_bound D'_est)
    (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).1)
    (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).2)
    (q := q₂) (s := s) hp_acc_pos E_Q
  rw [hQ_eq] at hexact
  have hqp_ge : 375 / ε ^ 2 ≤ (q₂ : ℝ) * pmfExpect P (twoBatchAcc P D' D_bound D'_est) := by
    calc 375 / ε ^ 2
        = (100000 * D_bound / ε ^ 2) * (3 / (800 * D_bound)) := by
          have hD_ne : D_bound ≠ 0 := hD_pos.ne'
          have hε_ne : ε ≠ 0 := hε0.ne'
          field_simp; ring
      _ ≤ (q₂ : ℝ) * pmfExpect P (twoBatchAcc P D' D_bound D'_est) :=
          mul_le_mul hq₂ hp_acc_ge (by positivity) (Nat.cast_nonneg q₂)
  have h2s_le : 2 * (s : ℝ) ≤ (q₂ : ℝ) * pmfExpect P (twoBatchAcc P D' D_bound D'_est) := by
    have h1 : 2 * (s : ℝ) ≤ 362 / ε ^ 2 := by
      rw [show (362 : ℝ) / ε ^ 2 = 2 * (181 / ε ^ 2) by ring]; linarith
    have h2 : 362 / ε ^ 2 ≤ 375 / ε ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
    linarith
  have hsize := lemma_size P (twoBatchAcc P D' D_bound D'_est)
    (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).1)
    (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound D'_est a).2)
    hq₂_pos hp_acc_pos h2s_le
  have hlt_le : 4 / ((q₂ : ℝ) * pmfExpect P (twoBatchAcc P D' D_bound D'_est)) ≤ 1 / 20 := by
    have h80 : (80 : ℝ) ≤ (q₂ : ℝ) * pmfExpect P (twoBatchAcc P D' D_bound D'_est) := by
      have h1 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith
      have h2 : (375 : ℝ) ≤ 375 / ε ^ 2 := by
        calc (375 : ℝ) = 375 * 1 := (mul_one _).symm
          _ ≤ 375 * (1 / ε ^ 2) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = 375 / ε ^ 2 := by ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hN_ge : (19 / 20 : ℝ) ≤
      ((Cslib.Probability.PMF.iid T q₂).toOuterMeasure
        {z₂ | s ≤ (Finset.univ.filter fun i : Fin q₂ ↦ (z₂ i).2 = true).card}).toReal := by
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.iid T q₂)
      {z₂ | s ≤ (Finset.univ.filter fun i : Fin q₂ ↦ (z₂ i).2 = true).card}
    have hceq : {z₂ : Fin q₂ → {a // a ∈ A} × Bool |
        s ≤ (Finset.univ.filter fun i : Fin q₂ ↦ (z₂ i).2 = true).card}ᶜ =
        {z₂ | (Finset.univ.filter fun i : Fin q₂ ↦ (z₂ i).2 = true).card < s} := by
      ext z₂; simp [not_le]
    rw [hceq] at hcompl
    linarith
  have hprod : (9 / 10 : ℝ) ≤ (19 / 20 : ℝ) * (19 / 20 : ℝ) := by norm_num
  calc (9 / 10 : ℝ)
      ≤ (19 / 20 : ℝ) * (19 / 20 : ℝ) := hprod
    _ ≤ ((Cslib.Probability.PMF.iid T q₂).toOuterMeasure
          {z₂ | s ≤ (Finset.univ.filter fun i : Fin q₂ ↦ (z₂ i).2 = true).card}).toReal *
        ((Cslib.Probability.PMF.iid Q s).toOuterMeasure E_Q).toReal :=
        mul_le_mul hN_ge hEQ_ge (by norm_num) ENNReal.toReal_nonneg
    _ = ((Cslib.Probability.PMF.iid T q₂).toOuterMeasure
          {z₂ | ∃ S ∈ E_Q, extractFirstS s z₂ = some S}).toReal := hexact.symm
    _ ≤ _ := hmono

/-- **Theorem 5.8 (`theorem_chamfer_estimate_correct`, repaired two-batch, Section 5, L1040–1047)**:
Given a `(1 / (50 D))`-Chamfer distribution `P`, pointwise `2`-approximate distances `D'`
(Condition 5.3), `0 < ε ≤ 1`, `D ≥ 1`, Batch-1 size `q₁ ≥ 18000 * D / ε²`, Batch-2 size
`q₂ ≥ 100000 * D / ε²`, and accepted sample count `s` with `180 / ε² ≤ s ≤ 181 / ε²`, the
repaired two-batch `Chamfer-Estimate` succeeds and outputs `CH̃ ∈ [(1 - ε) CH, (1 + ε) CH]`
with probability at least `4 / 5`. -/
theorem theorem_chamfer_estimate_correct {d q₁ q₂ s : ℕ} {A B : Finset (Fin d → ℝ)}
    (hB : B.Nonempty) (hCH : 0 < chamferDist A B hB)
    {D_bound ε : ℝ} (hD_ge1 : 1 ≤ D_bound) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq₁_pos : 1 ≤ q₁) (hq₁ : 18000 * D_bound / ε ^ 2 ≤ (q₁ : ℝ))
    (hq₂_pos : 1 ≤ q₂) (hq₂ : 100000 * D_bound / ε ^ 2 ≤ (q₂ : ℝ))
    (hs_pos : 1 ≤ s) (hs_lo : 180 / ε ^ 2 ≤ (s : ℝ)) (hs_hi : (s : ℝ) ≤ 181 / ε ^ 2)
    (P : PMF {a // a ∈ A}) (hP : IsChamferDist A B hB (1 / (50 * D_bound)) P)
    (D' : {a // a ∈ A} → ℝ) (hD' : TournamentPointwiseSucceeds A B hB D') :
    (4 / 5 : ℝ) ≤
      ((twoBatchPMF P D' D_bound q₁ q₂).toOuterMeasure
        {sample | ∃ est, twoBatchChamferEst hB P D' s sample = some est ∧
          (1 - ε) * chamferDist A B hB ≤ est ∧ est ≤ (1 + ε) * chamferDist A B hB}).toReal := by
  classical
  set CH := chamferDist A B hB
  set Z := ∑ a : {a // a ∈ A}, D' a
  have hD_pos : 0 < D_bound := by linarith
  let Good1 : Set (Fin q₁ → {a // a ∈ A}) :=
    {x₁ | (1 - ε / 3) * Z ≤ importanceEst P D' x₁ ∧ importanceEst P D' x₁ ≤ (1 + ε / 3) * Z}
  have hGood1_ge :
      (9 / 10 : ℝ) ≤ ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure Good1).toReal :=
    batch1_good_prob_ge hB hCH hD_pos hε0 hq₁_pos hq₁ P hP D' hD'
  -- Combine Batch 1 (≥ 9/10) and Batch 2 (≥ 9/10) via sum_bind_mul → ≥ 81/100 ≥ 4/5!
  unfold twoBatchPMF
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite,
    Cslib.Probability.PMF.sum_bind_mul]
  have hlow : ∀ x₁ : Fin q₁ → {a // a ∈ A},
      (if x₁ ∈ Good1 then (9 / 10 : ℝ) else 0) ≤
      ∑ sample : (Fin q₁ → {a // a ∈ A}) × (Fin q₂ → {a // a ∈ A} × Bool),
        (((Cslib.Probability.PMF.iid
          (rejTrial P (twoBatchAcc P D' D_bound (importanceEst P D' x₁))
            (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x₁) a).1)
            (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x₁) a).2)) q₂).map
          fun z₂ ↦ (x₁, z₂)) sample).toReal *
        (if sample ∈ {sample | ∃ est, twoBatchChamferEst hB P D' s sample = some est ∧
          (1 - ε) * CH ≤ est ∧ est ≤ (1 + ε) * CH} then 1 else 0) := by
    intro x₁
    rw [Cslib.Probability.PMF.sum_map_mul]
    have hsum_eq :
        ∑ a : Fin q₂ → {a // a ∈ A} × Bool,
          ((Cslib.Probability.PMF.iid
            (rejTrial P (twoBatchAcc P D' D_bound (importanceEst P D' x₁))
              (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x₁) a).1)
              (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x₁) a).2)) q₂)
            a).toReal *
          (if (x₁, a) ∈ {sample | ∃ est, twoBatchChamferEst hB P D' s sample = some est ∧
            (1 - ε) * CH ≤ est ∧ est ≤ (1 + ε) * CH} then (1 : ℝ) else 0) =
        ((Cslib.Probability.PMF.iid
          (rejTrial P (twoBatchAcc P D' D_bound (importanceEst P D' x₁))
            (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x₁) a).1)
            (fun a ↦ (twoBatchAcc_mem_Icc P D' D_bound (importanceEst P D' x₁) a).2)) q₂)
          |>.toOuterMeasure
          {z₂ | ∃ est, twoBatchChamferEst hB P D' s (x₁, z₂) = some est ∧
            (1 - ε) * CH ≤ est ∧ est ≤ (1 + ε) * CH}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
    rw [hsum_eq]
    split_ifs with hx₁
    · exact batch2_good_prob_ge hB hCH hD_pos hε0 hε1 hq₂_pos hq₂ hs_pos hs_lo hs_hi
        P hP D' hD' x₁ hx₁.1 hx₁.2
    · exact ENNReal.toReal_nonneg
  calc (4 / 5 : ℝ)
      ≤ (9 / 10 : ℝ) * (9 / 10 : ℝ) := by norm_num
    _ ≤ ((Cslib.Probability.PMF.iid P q₁).toOuterMeasure Good1).toReal * (9 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hGood1_ge (by norm_num)
    _ = ∑ x₁ : Fin q₁ → {a // a ∈ A},
          ((Cslib.Probability.PMF.iid P q₁) x₁).toReal *
            (if x₁ ∈ Good1 then (9 / 10 : ℝ) else 0) := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ ↦ by split_ifs <;> ring
    _ ≤ _ := Finset.sum_le_sum fun x₁ _ ↦ mul_le_mul_of_nonneg_left (hlow x₁) ENNReal.toReal_nonneg

/-- **Theorem 1.1 Correctness (`theorem_main_correct`, end-to-end coupling of `QuadTree` +
`Tournament` + two-batch `RejectionSampling`, Section 1 L337–342 & Section 5)**:
On integer-coordinate sets `A, B ⊂ [0, α]^d` (`n ≥ 20`, `t_qt` levels with
`2^t_qt ≥ 2 α` and `d α ≤ 2^t_qt * 3 log n`), with `Tournament` parameters
`q = q₁ + q₂`, `m * b = n` (`1 ≤ b ≤ log n`), `r ≥ 800 (2 log q + log log n)`,
`w ≥ 90 q log q log n`, and two-batch rejection-sampling parameters
`q₁ ≥ 18000 D / ε²`, `q₂ ≥ 100000 D / ε²`, `180 / ε² ≤ s ≤ 181 / ε²` (`0 < ε ≤ 1`):
coupled over `(ω_QT, ω_T)` drawn from
`((quadShiftMeasure d t_qt).prod (quadShiftMeasure d t_qt)) × tournamentMeasure n r d w`,
the full `Chamfer-Estimate` algorithm — running `QuadTree` to build `P_{ω_QT}` and querying the
real `Tournament` oracle `tournamentEst ... B ω_T` on the `q₁ + q₂` sampled points — outputs
`est ∈ [(1 - ε) CH(A, B), (1 + ε) CH(A, B)]` with probability at least `1 / 2`! -/
theorem theorem_main_correct {n d t_qt m b r w q₁ q₂ s : ℕ} {α ε : ℝ}
    (hn : 20 ≤ n) (hd : 1 ≤ d) (ht_qt : 1 ≤ t_qt)
    (h2t : 2 * α ≤ (2 : ℝ) ^ t_qt)
    (hreg : (d : ℝ) * α ≤ (2 : ℝ) ^ t_qt * (3 * Real.log n))
    (hm : 0 < m) (hb : 1 ≤ b) (hmb : m * b = n) (hb_log : (b : ℝ) ≤ Real.log n)
    (hr_pos : 1 ≤ r)
    (hr : 800 * (2 * Real.log (q₁ + q₂ : ℕ) + Real.log (Real.log n)) ≤ (r : ℝ))
    (hw_pos : 0 < w)
    (hw : 90 * ((q₁ + q₂ : ℕ) : ℝ) * Real.log (q₁ + q₂ : ℕ) * Real.log n ≤ (w : ℝ))
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hq₁_pos : 1 ≤ q₁) (hq₁ : 18000 * distortionBound d n / ε ^ 2 ≤ (q₁ : ℝ))
    (hq₂_pos : 1 ≤ q₂) (hq₂ : 100000 * distortionBound d n / ε ^ 2 ≤ (q₂ : ℝ))
    (hs_pos : 1 ≤ s) (hs_lo : 180 / ε ^ 2 ≤ (s : ℝ)) (hs_hi : (s : ℝ) ≤ 181 / ε ^ 2)
    (A B : Fin n → Fin d → ℝ)
    (hA_int : ∀ i j, ∃ k : ℤ, A i j = k) (hB_int : ∀ i j, ∃ k : ℤ, B i j = k)
    (hA_box : ∀ i j, A i j ∈ Set.Icc 0 α) (hB_box : ∀ i j, B i j ∈ Set.Icc 0 α)
    (hdisj : ∀ i₁ i₂, A i₁ ≠ B i₂) :
    let As := Finset.univ.image A
    let Bs := Finset.univ.image B
    have hBs : Bs.Nonempty := ⟨B ⟨0, by omega⟩, Finset.mem_image_of_mem B (Finset.mem_univ _)⟩
    have hCH : 0 < chamferDist As Bs hBs := by
      have hAs_ne : As.Nonempty := ⟨A ⟨0, by omega⟩, Finset.mem_image_of_mem A (Finset.mem_univ _)⟩
      obtain ⟨a0, ha0⟩ := hAs_ne
      have h1 : 0 < optDist Bs hBs a0 := by
        obtain ⟨b0, hb0_mem, hb0_eq⟩ := exists_nearestNeighbor Bs hBs a0
        rw [← hb0_eq, l1Dist_pos]
        obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp ha0
        obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp hb0_mem
        exact hdisj i1 i2
      exact lt_of_lt_of_le h1 (optDist_le_chamferDist hBs ha0)
    -- For each QuadTree shift pair ω_QT = (z, z'), build P_{ω_QT} from quadTreeWorstDist
    let μQT := (quadShiftMeasure d t_qt).prod (quadShiftMeasure d t_qt)
    let D_qt : ((Fin d → ℝ) × (Fin d → ℝ)) → {a // a ∈ As} → ℝ := fun ω a ↦
      quadTreeWorstDist t_qt Bs hBs a.1 ω.1 ω.2
    have hD_qt_ge : ∀ ω a, optDist Bs hBs a.1 ≤ D_qt ω a := fun ω a ↦
      optDist_le_quadTreeWorstDist t_qt Bs hBs a.1 ω.1 ω.2
    have hD_qt_nn : ∀ ω a, 0 ≤ D_qt ω a := fun ω a ↦
      le_trans (optDist_nonneg Bs hBs a.1) (hD_qt_ge ω a)
    have hD_qt_sum_pos : ∀ ω, 0 < ∑ a : {a // a ∈ As}, D_qt ω a := fun ω ↦ by
      have hCH_eq : chamferDist As Bs hBs = ∑ a : {a // a ∈ As}, optDist Bs hBs a.1 := by
        rw [chamferDist_eq_sum]; exact (Finset.sum_attach As _).symm
      calc 0 < chamferDist As Bs hBs := hCH
        _ = ∑ a : {a // a ∈ As}, optDist Bs hBs a.1 := hCH_eq
        _ ≤ ∑ a : {a // a ∈ As}, D_qt ω a := Finset.sum_le_sum fun a _ ↦ hD_qt_ge ω a
    let P_qt : ((Fin d → ℝ) × (Fin d → ℝ)) → PMF {a // a ∈ As} := fun ω ↦
      weightsToPMF (D_qt ω) (hD_qt_nn ω) (hD_qt_sum_pos ω)
    let D_tourn : ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)) →
        {a // a ∈ As} → ℝ := fun ω a ↦ tournamentEst hm hb hmb hw_pos B ω a.1
    let realSuccProb : ((Fin d → ℝ) × (Fin d → ℝ)) →
        ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)) → ℝ := fun z ω ↦
      ((twoBatchPMF (P_qt z) (D_tourn ω) (distortionBound d n) q₁ q₂).toOuterMeasure
        {sample | ∃ est, twoBatchChamferEst hBs (P_qt z) (D_tourn ω) s sample = some est ∧
          (1 - ε) * chamferDist As Bs hBs ≤ est ∧ est ≤ (1 + ε) * chamferDist As Bs hBs}).toReal
    -- End-to-end guarantee:
    -- (1) Measurable good QuadTree shift-pair set GoodQT with prob ≥ 1 - 2/n - 1/10 (≥ 4/5);
    -- (2) For every z ∈ GoodQT, an integrable lower bound L_z ≤ realSuccProb z with
    --     ∫ ω_T, L_z ω_T ∂tournamentMeasure ≥ 7/10;
    -- (3) Overall unconditional success lower bound μQT(GoodQT) * (7/10) ≥ 1/2.
    ∃ GoodQT : Set ((Fin d → ℝ) × (Fin d → ℝ)), MeasurableSet GoodQT ∧
      (1 - 2 / (n : ℝ) - 1 / 10 ≤ μQT.real GoodQT) ∧
      ((1 / 2 : ℝ) ≤ μQT.real GoodQT * (7 / 10 : ℝ)) ∧
      ∀ z ∈ GoodQT,
        ∃ L : ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)) → ℝ,
          Integrable L (tournamentMeasure n r d w (by omega)) ∧
          (∀ ω, L ω ≤ realSuccProb z ω) ∧
          (7 / 10 : ℝ) ≤ ∫ ω, L ω ∂(tournamentMeasure n r d w (by omega)) := by
  intro As Bs hBs hCH μQT D_qt hD_qt_ge hD_qt_nn hD_qt_sum_pos P_qt D_tourn realSuccProb
  classical
  have : IsProbabilityMeasure (quadShiftMeasure d t_qt) :=
    isProbabilityMeasure_quadShiftMeasure d t_qt
  have : IsProbabilityMeasure μQT := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure (tournamentMeasure n r d w (by omega)) :=
    isProbabilityMeasure_tournamentMeasure n r d w (by omega)
  set μT := tournamentMeasure n r d w (by omega)
  set D_bd := distortionBound d n
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h3
  have hD_ge1 : 1 ≤ D_bd := by
    dsimp only [D_bd]
    rw [distortionBound_eq_min]
    exact le_min (by exact_mod_cast hd) (by linarith)
  have hD_pos : 0 < D_bd := by linarith
  -- Step 1: Apply Theorem 3.5 (theorem_quadtree) and Claim 5.4 (claim_P_on_event)
  have hAs_card : As.card ≤ n := by
    calc As.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hBs_card : Bs.card ≤ n := by
    calc Bs.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hAs_box : ∀ q ∈ As, ∀ j, q j ∈ Set.Icc 0 α := by
    intro q hq j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hA_box i j
  have hBs_box : ∀ p ∈ Bs, ∀ j, p j ∈ Set.Icc 0 α := by
    intro p hp j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hB_box i j
  have hAs_int : ∀ q ∈ As, ∀ j, ∃ k : ℤ, q j = k := by
    intro q hq j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq; exact hA_int i j
  have hBs_int : ∀ p ∈ Bs, ∀ j, ∃ k : ℤ, p j = k := by
    intro p hp j; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hB_int i j
  have hα_le : α ≤ (2 : ℝ) ^ (t_qt - 1) := by
    have hpow : (2 : ℝ) ^ t_qt = 2 * (2 : ℝ) ^ (t_qt - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel ht_qt]
    linarith
  have ⟨hG_prob, hG_exp⟩ := theorem_quadtree hd ht_qt (by omega : 2 ≤ n) As Bs hBs
    hAs_card hBs_card hAs_box hBs_box hAs_int hBs_int hα_le hreg
  let G : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    {ω | quadLogNGood t_qt n As Bs ω.1 ∧ quadLogNGood t_qt n As Bs ω.2 ∧
      (∀ j, ω.1 j ∈ Set.Ico 0 ((2 : ℝ) ^ (t_qt - 1))) ∧
      (∀ j, ω.2 j ∈ Set.Ico 0 ((2 : ℝ) ^ (t_qt - 1)))}
  have hG_meas : MeasurableSet G := by
    let box : Set (Fin d → ℝ) := Set.univ.pi fun _ : Fin d ↦ Set.Ico 0 ((2 : ℝ) ^ (t_qt - 1))
    have hG1 : MeasurableSet ({u | quadLogNGood t_qt n As Bs u} ∩ box) :=
      (measurableSet_quadLogNGood t_qt n As Bs).inter
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    have heq : G = ({u | quadLogNGood t_qt n As Bs u} ∩ box) ×ˢ
        ({u | quadLogNGood t_qt n As Bs u} ∩ box) := by
      ext ⟨u, v⟩
      simp only [G, box, Set.mem_prod, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi]
      tauto
    exact heq ▸ hG1.prod hG1
  let GoodQT : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    {z ∈ G | ∑ a : {a // a ∈ As}, D_qt z a ≤ 50 * D_bd * chamferDist As Bs hBs}
  have hD_qt_meas : ∀ a : {a // a ∈ As}, Measurable (fun z ↦ D_qt z a) := fun a ↦
    measurable_quadTreeWorstDist t_qt Bs hBs a.1
  have hGoodQT_meas : MeasurableSet GoodQT :=
    hG_meas.inter (measurableSet_le
      (Finset.measurable_sum Finset.univ fun a _ ↦ hD_qt_meas a) measurable_const)
  have hQT_int : ∀ a : {a // a ∈ As}, IntegrableOn (fun z ↦ D_qt z a) G μQT := by
    intro a
    refine Integrable.integrableOn ?_
    have hbd : ∀ z : (Fin d → ℝ) × (Fin d → ℝ), ‖D_qt z a‖ ≤ (d : ℝ) * α := by
      intro z
      rw [Real.norm_of_nonneg (hD_qt_nn z a)]
      exact le_trans (quadTreeWorstDist_le_max t_qt Bs hBs a.1 z.1 z.2)
        (Finset.sup'_le hBs _ fun b hb ↦ l1Dist_le_mul_of_mem_Icc (hAs_box a.1 a.2) (hBs_box b hb))
    exact Integrable.of_bound (hD_qt_meas a).aestronglyMeasurable
      ((d : ℝ) * α) (Filter.Eventually.of_forall hbd)
  have hQT_on : QuadTreeSucceedsOn μQT G As Bs hBs D_bd D_qt :=
    quadTreeSucceedsOn_of hG_meas hD_qt_ge hQT_int fun a ↦ hG_exp a.1 a.2
  have hGoodQT_prob : 1 - 2 / (n : ℝ) - 1 / 10 ≤ μQT.real GoodQT := by
    have h1 := claim_P_on_event μQT hBs hCH hD_pos D_qt hQT_on
    linarith
  have hGoodQT_45 : (4 / 5 : ℝ) ≤ μQT.real GoodQT := by
    have h2n : 2 / (n : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (20 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  refine ⟨GoodQT, hGoodQT_meas, hGoodQT_prob, by linarith, fun z hz ↦ ?_⟩
  -- Step 2: For fixed z ∈ GoodQT, P_qt z is (1 / (50 D))-Chamfer
  have hPz_chamfer : IsChamferDist As Bs hBs (1 / (50 * D_bd)) (P_qt z) :=
    weightsToPMF_isChamferDist hD_pos hCH (D_qt z) (hD_qt_ge z) hz.2
  -- For every query pair (x₁, x₂), get measurable bad cover BadT (x₁, x₂) from Theorem 4.6
  have hq40 : 40 ≤ q₁ + q₂ := by
    have h1 : (18000 : ℝ) ≤ (q₁ : ℝ) := by
      have hinv : (1 : ℝ) ≤ 1 / ε ^ 2 := by rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith
      calc (18000 : ℝ) = 18000 * 1 * 1 := by ring
        _ ≤ 18000 * D_bd * (1 / ε ^ 2) := by
            have h1' : 18000 * 1 ≤ 18000 * D_bd := by linarith
            exact mul_le_mul h1' hinv (by norm_num) (by positivity)
        _ = 18000 * D_bd / ε ^ 2 := by ring
        _ ≤ (q₁ : ℝ) := hq₁
    have hq1_nat : 18000 ≤ q₁ := by exact_mod_cast h1
    omega
  let concatQ : (Fin q₁ → {a // a ∈ As}) → (Fin q₂ → {a // a ∈ As}) →
      Fin (q₁ + q₂) → Fin d → ℝ := fun x₁ x₂ k ↦
    if hk : k.val < q₁ then (x₁ ⟨k.val, hk⟩).1 else (x₂ ⟨k.val - q₁, by omega⟩).1
  have hcov_pair : ∀ (x₁ : Fin q₁ → {a // a ∈ As}) (x₂ : Fin q₂ → {a // a ∈ As}),
      ∃ Bad : Set ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)),
        MeasurableSet Bad ∧
        {ω | ¬ ∀ k : Fin (q₁ + q₂),
          optDist Bs hBs (concatQ x₁ x₂ k) ≤
            tournamentEst hm hb hmb hw_pos B ω (concatQ x₁ x₂ k) ∧
          tournamentEst hm hb hmb hw_pos B ω (concatQ x₁ x₂ k) ≤
            2 * optDist Bs hBs (concatQ x₁ x₂ k)} ⊆ Bad ∧
        μT.real Bad ≤ 1 / 10 := fun x₁ x₂ ↦
    theorem_tournament_bad_cover (by omega) hq40 hm hb hmb hb_log hr_pos hr hw_pos hw
      B hBs (concatQ x₁ x₂)
  choose BadT hBadT_meas hBadT_sub hBadT_le using hcov_pair
  -- Define the manifestly measurable, integrable lower bound L(ω)
  let L : ((PermOutcome n × (Fin r → Fin d → ℝ)) × (Fin w → Fin n)) → ℝ := fun ω ↦
    4 / 5 - ∑ x₁ : Fin q₁ → {a // a ∈ As}, ∑ x₂ : Fin q₂ → {a // a ∈ As},
      ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
      ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal *
      (BadT x₁ x₂).indicator (fun _ ↦ (1 : ℝ)) ω
  refine ⟨L, ?_, ?_, ?_⟩
  · -- Integrability of L
    refine (integrable_const (4 / 5 : ℝ)).sub ?_
    refine MeasureTheory.integrable_finsetSum Finset.univ fun x₁ _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun x₂ _ ↦ ?_
    exact ((integrable_const (1 : ℝ)).indicator (hBadT_meas x₁ x₂)).const_mul _
  · -- Pointwise coupling: L ω ≤ realSuccProb z ω for every ω
    intro ω
    let D_cl : {a // a ∈ As} → ℝ := clampedEst hBs (D_tourn ω)
    have hD_cl_ok : TournamentPointwiseSucceeds As Bs hBs D_cl :=
      tournamentPointwiseSucceeds_clampedEst hBs (D_tourn ω)
        (fun a ↦ optDist_le_tournamentEst hm hb hmb hw_pos B hBs ω a.1)
    have hclamp_ge : (4 / 5 : ℝ) ≤
        ((twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂).toOuterMeasure
          {sample | ∃ est, twoBatchChamferEst hBs (P_qt z) D_cl s sample = some est ∧
            (1 - ε) * chamferDist As Bs hBs ≤ est ∧
            est ≤ (1 + ε) * chamferDist As Bs hBs}).toReal :=
      theorem_chamfer_estimate_correct hBs hCH hD_ge1 hε0 hε1 hq₁_pos hq₁ hq₂_pos hq₂
        hs_pos hs_lo hs_hi (P_qt z) hPz_chamfer D_cl hD_cl_ok
    -- On any sample (x₁, z₂) with ω ∉ BadT x₁ (fun j ↦ (z₂ j).1), real & clamped match identically!
    have hmatch : ∀ (x₁ : Fin q₁ → {a // a ∈ As}) (z₂ : Fin q₂ → {a // a ∈ As} × Bool),
        ω ∉ BadT x₁ (fun j ↦ (z₂ j).1) →
        (twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂ (x₁, z₂)).toReal =
          (twoBatchPMF (P_qt z) (D_tourn ω) D_bd q₁ q₂ (x₁, z₂)).toReal ∧
        twoBatchChamferEst hBs (P_qt z) D_cl s (x₁, z₂) =
          twoBatchChamferEst hBs (P_qt z) (D_tourn ω) s (x₁, z₂) := by
      intro x₁ z₂ hgood
      have hall : ∀ k : Fin (q₁ + q₂),
          optDist Bs hBs (concatQ x₁ (fun j ↦ (z₂ j).1) k) ≤
            tournamentEst hm hb hmb hw_pos B ω (concatQ x₁ (fun j ↦ (z₂ j).1) k) ∧
          tournamentEst hm hb hmb hw_pos B ω (concatQ x₁ (fun j ↦ (z₂ j).1) k) ≤
            2 * optDist Bs hBs (concatQ x₁ (fun j ↦ (z₂ j).1) k) := by
        by_contra hfail
        exact hgood (hBadT_sub x₁ (fun j ↦ (z₂ j).1) hfail)
      have h1_eq : ∀ i : Fin q₁, D_cl (x₁ i) = D_tourn ω (x₁ i) := by
        intro i
        have hi := (hall ⟨i.val, by omega⟩).2
        simp only [concatQ, i.isLt, ↓reduceDIte] at hi
        exact min_eq_left hi
      have h2_eq : ∀ j : Fin q₂, D_cl (z₂ j).1 = D_tourn ω (z₂ j).1 := by
        intro j
        have hj := (hall ⟨q₁ + j.val, by omega⟩).2
        have hnotlt : ¬ (q₁ + j.val < q₁) := by omega
        have hsub : q₁ + j.val - q₁ = j.val := by omega
        simp only [concatQ, hnotlt, ↓reduceDIte, hsub] at hj
        exact min_eq_left hj
      have hest1_eq : importanceEst (P_qt z) D_cl x₁ = importanceEst (P_qt z) (D_tourn ω) x₁ := by
        rw [importanceEst_eq, importanceEst_eq]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [h1_eq i]
      constructor
      · -- Point masses of twoBatchPMF at (x₁, z₂) agree
        rw [twoBatchPMF_apply_toReal, twoBatchPMF_apply_toReal]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hacc_eq : twoBatchAcc (P_qt z) D_cl D_bd (importanceEst (P_qt z) D_cl x₁) (z₂ j).1 =
            twoBatchAcc (P_qt z) (D_tourn ω) D_bd
              (importanceEst (P_qt z) (D_tourn ω) x₁) (z₂ j).1 := by
          unfold twoBatchAcc
          rw [hest1_eq, h2_eq j]
        rw [hacc_eq]
      · -- Estimator outputs agree
        unfold twoBatchChamferEst
        rw [hest1_eq, extractFirstS_eq]
        split_ifs with hcard
        · simp only [Option.map_some, Option.some.injEq]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [h2_eq (firstTrueIndices (fun i ↦ (z₂ i).2) hcard j)]
        · rfl
    -- Now bound p_clamp - p_real by the sum over BadT
    let GoodCl : Set ((Fin q₁ → {a // a ∈ As}) × (Fin q₂ → {a // a ∈ As} × Bool)) :=
      {sample | ∃ est, twoBatchChamferEst hBs (P_qt z) D_cl s sample = some est ∧
        (1 - ε) * chamferDist As Bs hBs ≤ est ∧ est ≤ (1 + ε) * chamferDist As Bs hBs}
    let GoodRl : Set ((Fin q₁ → {a // a ∈ As}) × (Fin q₂ → {a // a ∈ As} × Bool)) :=
      {sample | ∃ est, twoBatchChamferEst hBs (P_qt z) (D_tourn ω) s sample = some est ∧
        (1 - ε) * chamferDist As Bs hBs ≤ est ∧ est ≤ (1 + ε) * chamferDist As Bs hBs}
    have hdiff_le : ((twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂).toOuterMeasure GoodCl).toReal -
        realSuccProb z ω ≤
        ∑ x₁ : Fin q₁ → {a // a ∈ As}, ∑ x₂ : Fin q₂ → {a // a ∈ As},
          ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
          ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal *
          (BadT x₁ x₂).indicator (fun _ ↦ (1 : ℝ)) ω := by
      change ((twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂).toOuterMeasure GoodCl).toReal -
          ((twoBatchPMF (P_qt z) (D_tourn ω) D_bd q₁ q₂).toOuterMeasure GoodRl).toReal ≤ _
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal, ← Finset.sum_sub_distrib,
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x₁ _ ↦ ?_
      -- Split z₂ : Fin q₂ → As × Bool into (x₂ : Fin q₂ → As, b₂ : Fin q₂ → Bool)
      let eZ : (Fin q₂ → {a // a ∈ As} × Bool) ≃
          (Fin q₂ → {a // a ∈ As}) × (Fin q₂ → Bool) :=
        { toFun := fun z₂ ↦ (fun j ↦ (z₂ j).1, fun j ↦ (z₂ j).2)
          invFun := fun p j ↦ (p.1 j, p.2 j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.sum_equiv eZ.symm _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x₂ _ ↦ ?_
      refine le_trans (le_of_eq (b := ∑ b₂ : Fin q₂ → Bool,
            ((if (x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodCl then
                (twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal else 0) -
             (if (x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodRl then
                (twoBatchPMF (P_qt z) (D_tourn ω) D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal
                else 0))) ?_) ?_
      · refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        have he : eZ.symm (x₂, b₂) = fun j ↦ (x₂ j, b₂ j) := rfl
        rw [he]
        congr 1 <;> (split_ifs <;> rfl)
      by_cases hbad : ω ∈ BadT x₁ x₂
      · rw [Set.indicator_of_mem hbad, mul_one]
        have hstep1 : ∑ b₂ : Fin q₂ → Bool,
            ((if (x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodCl then
              (twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal else 0) -
             (if (x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodRl then
              (twoBatchPMF (P_qt z) (D_tourn ω) D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal
              else 0)) ≤
            ∑ b₂ : Fin q₂ → Bool,
              (twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal := by
          refine Finset.sum_le_sum fun b₂ _ ↦ ?_
          have hnn1 : 0 ≤ (twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂
              (x₁, fun j ↦ (x₂ j, b₂ j))).toReal :=
            ENNReal.toReal_nonneg
          have hnn2 : 0 ≤ (twoBatchPMF (P_qt z) (D_tourn ω) D_bd q₁ q₂
              (x₁, fun j ↦ (x₂ j, b₂ j))).toReal := ENNReal.toReal_nonneg
          split_ifs <;> linarith
        -- Compute exact marginal ∑ b₂, twoBatchPMF (x₁, (x₂, b₂)) = iid P q₁ x₁ * iid P q₂ x₂!
        have hmarg : ∑ b₂ : Fin q₂ → Bool,
            (twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal =
            ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
            ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal := by
          simp_rw [twoBatchPMF_apply_toReal]
          rw [← Finset.mul_sum, ← Fintype.prod_sum (fun (j : Fin q₂) (b : Bool) ↦
            ((P_qt z) (x₂ j)).toReal *
              (if b then twoBatchAcc (P_qt z) D_cl D_bd (importanceEst (P_qt z) D_cl x₁) (x₂ j)
               else 1 - twoBatchAcc (P_qt z) D_cl D_bd (importanceEst (P_qt z) D_cl x₁) (x₂ j)))]
          congr 1
          rw [Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          ring
        linarith
      · rw [Set.indicator_of_notMem hbad, mul_zero]
        have hzero : ∀ b₂ : Fin q₂ → Bool,
            (if (x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodCl then
              (twoBatchPMF (P_qt z) D_cl D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal else 0) -
            (if (x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodRl then
              (twoBatchPMF (P_qt z) (D_tourn ω) D_bd q₁ q₂ (x₁, fun j ↦ (x₂ j, b₂ j))).toReal
              else 0) = 0 := by
          intro b₂
          obtain ⟨hm_eq, he_eq⟩ := hmatch x₁ (fun j ↦ (x₂ j, b₂ j)) hbad
          have hmem_iff : ((x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodCl) ↔
              ((x₁, fun j ↦ (x₂ j, b₂ j)) ∈ GoodRl) := by
            simp only [GoodCl, GoodRl, Set.mem_ofPred_eq, he_eq]
          simp [hmem_iff, hm_eq]
        simp_rw [hzero]
        simp
    dsimp only [L]
    linarith
  · -- Integral of L over tournamentMeasure is ≥ 7 / 10
    have hint_sum : Integrable (fun ω ↦
        ∑ x₁ : Fin q₁ → {a // a ∈ As}, ∑ x₂ : Fin q₂ → {a // a ∈ As},
          ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
          ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal *
          (BadT x₁ x₂).indicator (fun _ ↦ (1 : ℝ)) ω) μT :=
      MeasureTheory.integrable_finsetSum Finset.univ fun x₁ _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun x₂ _ ↦
          ((integrable_const (1 : ℝ)).indicator (hBadT_meas x₁ x₂)).const_mul _
    have hL_int : ∫ ω, L ω ∂μT =
        4 / 5 - ∑ x₁ : Fin q₁ → {a // a ∈ As}, ∑ x₂ : Fin q₂ → {a // a ∈ As},
          ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
          ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal * μT.real (BadT x₁ x₂) := by
      dsimp only [L]
      rw [integral_sub (integrable_const _) hint_sum, integral_const, probReal_univ, one_smul]
      congr 1
      rw [MeasureTheory.integral_finsetSum Finset.univ fun x₁ _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun x₂ _ ↦
          ((integrable_const (1 : ℝ)).indicator (hBadT_meas x₁ x₂)).const_mul _]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun x₂ _ ↦
        ((integrable_const (1 : ℝ)).indicator (hBadT_meas x₁ x₂)).const_mul _]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (hBadT_meas x₁ x₂),
        smul_eq_mul, mul_one]
    have hbad_sum : ∑ x₁ : Fin q₁ → {a // a ∈ As}, ∑ x₂ : Fin q₂ → {a // a ∈ As},
        ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
        ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal * μT.real (BadT x₁ x₂) ≤ 1 / 10 := by
      calc ∑ x₁, ∑ x₂, ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
              ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal * μT.real (BadT x₁ x₂)
          ≤ ∑ x₁, ∑ x₂, ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal *
              ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal * (1 / 10 : ℝ) := by
            refine Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (hBadT_le x₁ x₂)
              (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        _ = (∑ x₁, ((Cslib.Probability.PMF.iid (P_qt z) q₁) x₁).toReal) *
            (∑ x₂, ((Cslib.Probability.PMF.iid (P_qt z) q₂) x₂).toReal) * (1 / 10 : ℝ) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
        _ = 1 / 10 := by
            rw [pmf_sum_toReal_eq_one, pmf_sum_toReal_eq_one]; ring
    linarith

/-! ### Theorem 5.9 & Theorem 1.1 Runtime Bound -/

/-- End-to-end operation count of `Chamfer-Estimate` (Section 5, Theorem 5.9, L1050–1056):
- `QuadTree` hash-transposition & sorting phase: `qtCost`
- `Tournament` phase on `q = q₁ + q₂` queries: `tournamentTotalCost n d q r m w`
- Exact brute-force `ℓ₁` nearest-neighbor scan on `s` accepted samples: `s * n * d`
- Two-batch sampling & estimator arithmetic: `q * n + s`. -/
def chamferEstimateTotalCost (n d q r m w s qtCost : ℕ) : ℕ :=
  qtCost + tournamentTotalCost n d q r m w + s * n * d

/-- **Theorem 5.9 & Theorem 1.1 Runtime (`theorem_chamfer_estimate_time`, Section 5, L1050–1056
& Section 1, L337–342)**:
When `QuadTree` runs in `qtCost ≤ C_qt * n * d * (log log n + 1)` time (Theorem 3.9),
`Tournament` runs on `q = q₁ + q₂ ≤ C_q * D / ε²` queries in the Chamfer parameter regime
(`theorem_tournament_time_chamfer_regime`), and `s ≤ C_s / ε²` exact nearest-neighbor scans are
performed on Line 5, the total runtime of `Chamfer-Estimate` is
`O(n * d * (log log n + log(1/ε) + 1) / ε²)`. -/
theorem theorem_chamfer_estimate_time {n d q r m b w s qtCost : ℕ}
    {ε C_qt C_q C_r C_w C_ε C_s : ℝ}
    (hn : 3 ≤ n) (hr : 1 ≤ r) (hb : 1 ≤ b) (hmb : m * b = n) (hrw : r ≤ w)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hCqt : 0 < C_qt) (hCq : 0 < C_q) (hCr : 0 < C_r) (hCw : 0 < C_w)
    (hCε : 0 < C_ε) (hCs : 0 < C_s)
    (hqt : (qtCost : ℝ) ≤ C_qt * (n : ℝ) * (d : ℝ) * (Real.log (Real.log n) + 1))
    (hq_le : (q : ℝ) ≤ C_q * distortionBound d n / ε ^ 2)
    (hr_le : (r : ℝ) ≤ C_r * (Real.log (Real.log n) + Real.log (1 / ε) + 1))
    (hb_ge : Real.log n / 2 ≤ (b : ℝ))
    (hw_le : (w : ℝ) ≤
      C_w * (q : ℝ) * (Real.log (Real.log n) + Real.log (1 / ε) + 1) * Real.log n)
    (hε_n : 1 / ε ^ 2 ≤ C_ε * (n : ℝ) / (Real.log n) ^ 4)
    (hs_le : (s : ℝ) ≤ C_s / ε ^ 2) :
    (chamferEstimateTotalCost n d q r m w s qtCost : ℝ) ≤
      (C_qt + 38 * C_r + 38 * C_q * C_r + 6 * C_q + 18 * C_q ^ 2 * C_w * C_ε + C_s) *
        (n : ℝ) * (d : ℝ) * (Real.log (Real.log n) + Real.log (1 / ε) + 1) / ε ^ 2 := by
  unfold chamferEstimateTotalCost
  push_cast
  have htourn := theorem_tournament_time_chamfer_regime hn hr hb hmb hrw hε0 hε1
    hCq hCr hCw hCε hq_le hr_le hb_ge hw_le hε_n
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log n := by
    have h3 : Real.exp 1 ≤ (n : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) h3
  have hloglogn_nn : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlogn_ge1
  have hlogeps_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  set L := Real.log (Real.log n) + Real.log (1 / ε) + 1
  have hL_ge1 : 1 ≤ L := by dsimp only [L]; linarith
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hinv_ge1 : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div hε2_pos]; nlinarith
  have hqt' : (qtCost : ℝ) ≤ C_qt * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by
    have h1 : (qtCost : ℝ) ≤ C_qt * (n : ℝ) * (d : ℝ) * L := by
      calc (qtCost : ℝ)
          ≤ C_qt * (n : ℝ) * (d : ℝ) * (Real.log (Real.log n) + 1) := hqt
        _ ≤ C_qt * (n : ℝ) * (d : ℝ) * L := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp only [L]; linarith
    calc (qtCost : ℝ)
        ≤ C_qt * (n : ℝ) * (d : ℝ) * L := h1
      _ = C_qt * (n : ℝ) * (d : ℝ) * L * 1 := (mul_one _).symm
      _ ≤ C_qt * (n : ℝ) * (d : ℝ) * L * (1 / ε ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_ge1 (by positivity)
      _ = C_qt * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
  have hs' : (s : ℝ) * (n : ℝ) * (d : ℝ) ≤ C_s * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by
    calc (s : ℝ) * (n : ℝ) * (d : ℝ)
        ≤ (C_s / ε ^ 2) * (n : ℝ) * (d : ℝ) := by gcongr
      _ = (C_s * (n : ℝ) * (d : ℝ) / ε ^ 2) * 1 := by ring
      _ ≤ (C_s * (n : ℝ) * (d : ℝ) / ε ^ 2) * L :=
          mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
      _ = C_s * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
  have hsum : (C_qt + 38 * C_r + 38 * C_q * C_r + 6 * C_q + 18 * C_q ^ 2 * C_w * C_ε + C_s) *
      (n : ℝ) * (d : ℝ) * L / ε ^ 2 =
      C_qt * (n : ℝ) * (d : ℝ) * L / ε ^ 2 +
      (38 * C_r + 38 * C_q * C_r + 6 * C_q + 18 * C_q ^ 2 * C_w * C_ε) *
        (n : ℝ) * (d : ℝ) * L / ε ^ 2 +
      C_s * (n : ℝ) * (d : ℝ) * L / ε ^ 2 := by ring
  linarith

end Papers.arxiv_2505_08957
