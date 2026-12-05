module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Brodutch, Gregory Baimetov, Edwin
   Tham, Nicolas Delfosse, "Recursive Clifford noise reduction", arXiv:2511.22624,
   https://arxiv.org/abs/2511.22624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov Transition Model for Parameter Estimation (Appendix B.1)

Formalization of the Markov-chain performance estimation model of Appendix B.1 (`sec:estimates`,
`main.tex:800-828`) of Brodutch, Baimetov, Tham, and Delfosse, *Recursive Clifford noise
reduction* (`arXiv:2511.22624`).

The model propagates a probability vector `v : Fin (r + 2) → ℝ` whose entries represent:
- `v 0`: no error,
- `v 1`: undetected error,
- `v ⟨k + 2, _⟩` (`k : Fin r`): error detected at the `k`-th stabilizer measurement.
(Note: `main.tex:805` lists these exact `r + 2` entries `{0, 1, 2, ..., r + 1}` for
`k ∈ {0, ..., r - 1}` while informally writing "length `r + 3`".)

## Main definitions

- `Papers.arxiv_2511_22624.rspInitVec`: initial RSP vector `(1 - p_p, p_p, 0, ..., 0)`.
- `Papers.arxiv_2511_22624.rsvTransitionMatrix`: column-stochastic RSV matrix `T(k)`.
- `Papers.arxiv_2511_22624.rsiTransitionMatrix`: column-stochastic RSI matrix `W`.
- `Papers.arxiv_2511_22624.propagateRSV` and `Papers.arxiv_2511_22624.propagateCliNR1Markov`:
  full RSP → RSV → RSI Markov propagation.
- `Papers.arxiv_2511_22624.markovRestartProb`, `Papers.arxiv_2511_22624.markovLogicalError`,
  and `Papers.arxiv_2511_22624.markovExpectedRestartsAt`: restart probability `p_res`, post-
  selected logical error rate `p_log' = v 1 / (v 0 + v 1)`, and per-check expected restarts
  `m_{restart(k)}`.

## Main results

- `Papers.arxiv_2511_22624.rsvTransitionMatrix_col_sum` and `rsiTransitionMatrix_col_sum`:
  exact column-stochasticity of `T(k)` and `W`.
- `Papers.arxiv_2511_22624.propagateCliNR1Markov_sum` and `propagateCliNR1Markov_nonneg`:
  exact probability conservation and nonnegativity of the propagated state.
- `Papers.arxiv_2511_22624.markov_accepted_prob_eq`: `v 0 + v 1 = 1 - p_res`.
- `Papers.arxiv_2511_22624.sum_markovExpectedRestartsAt`: total expected restarts equal
  `p_res / (1 - p_res)`.
- `Papers.arxiv_2511_22624.rsvTransitionMatrix_mulVec_zero` and
  `rsvTransitionMatrix_mulVec_one`: exact evolution of the no-error and undetected-error
  probabilities through the `k`-th stabilizer check.
-/

namespace Papers.arxiv_2511_22624

public section

open scoped BigOperators Matrix

/-- Initial RSP probability vector `v` on `Fin (r + 2)` (`main.tex:807`):
`v 0 = 1 - p_p`, `v 1 = p_p`, and `v j = 0` for `j ≥ 2`. -/
@[expose] def rspInitVec (r : ℕ) (pP : ℝ) : Fin (r + 2) → ℝ :=
  fun i ↦
    if i.1 = 0 then 1 - pP
    else if i.1 = 1 then pP
    else 0

/-- RSV transition matrix `T(k)` for the `k`-th stabilizer measurement (`main.tex:809-812`),
using column-stochastic convention `T_{i, j}` (`i` row, `j` column):
- Column `0`: `T_{0,0} = 1 - p_de - p_ue`, `T_{1,0} = p_ue`, `T_{k+2,0} = p_de`.
- Column `1`: `T_{1,1} = 1 / 2`, `T_{k+2,1} = 1 / 2`.
- Column `j ≥ 2`: absorbing state `T_{j,j} = 1`. -/
@[expose] noncomputable def rsvTransitionMatrix (r : ℕ) (k : Fin r) (pDE pUE : ℝ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
  fun i j ↦
    if j.1 = 0 then
      if i.1 = 0 then 1 - pDE - pUE
      else if i.1 = 1 then pUE
      else if i.1 = k.1 + 2 then pDE
      else 0
    else if j.1 = 1 then
      if i.1 = 1 then 1 / 2
      else if i.1 = k.1 + 2 then 1 / 2
      else 0
    else
      if i = j then 1 else 0

/-- RSI transition matrix `W` (`main.tex:814`):
`W_{0,0} = 1 - p_I`, `W_{1,0} = p_I`, and `W_{j,j} = 1` for `j ≥ 1`. -/
@[expose] def rsiTransitionMatrix (r : ℕ) (pI : ℝ) :
    Matrix (Fin (r + 2)) (Fin (r + 2)) ℝ :=
  fun i j ↦
    if j.1 = 0 then
      if i.1 = 0 then 1 - pI
      else if i.1 = 1 then pI
      else 0
    else
      if i = j then 1 else 0

/-- Propagate a probability vector sequentially through all `r` RSV stabilizer checks
`T(0), T(1), ..., T(r - 1)`. -/
noncomputable def propagateRSV (r : ℕ) (pDE pUE : ℝ) (v : Fin (r + 2) → ℝ) : Fin (r + 2) → ℝ :=
  (List.finRange r).foldl (fun w k ↦ rsvTransitionMatrix r k pDE pUE *ᵥ w) v

/-- Full single-level `CliNR_{1, r}` Markov state vector after RSP, `r` RSV checks, and RSI. -/
noncomputable def propagateCliNR1Markov (r : ℕ) (pP pDE pUE pI : ℝ) : Fin (r + 2) → ℝ :=
  rsiTransitionMatrix r pI *ᵥ propagateRSV r pDE pUE (rspInitVec r pP)

/-- Total restart probability `p_res = ∑_{k=0}^{r-1} v_{k+2}` (`main.tex:823`). -/
@[expose] def markovRestartProb {r : ℕ} (v : Fin (r + 2) → ℝ) : ℝ :=
  ∑ k : Fin r, v ⟨k.1 + 2, by omega⟩

/-- Post-selected logical error rate `p_log' = v_1 / (v_0 + v_1)` (`main.tex:817`). -/
@[expose] noncomputable def markovLogicalError {r : ℕ} (v : Fin (r + 2) → ℝ) : ℝ :=
  v 1 / (v 0 + v 1)

/-- Expected number of restarts at the `k`-th stabilizer measurement (`main.tex:823`):
`m_{restart(k)} = (v_{k+2} / p_res) * (1 / (1 - p_res) - 1)`. -/
@[expose] noncomputable def markovExpectedRestartsAt {r : ℕ} (v : Fin (r + 2) → ℝ) (k : Fin r) :
    ℝ :=
  (v ⟨k.1 + 2, by omega⟩ / markovRestartProb v) * (1 / (1 - markovRestartProb v) - 1)

/-- Helper decomposition of a sum over `Fin (r + 2)` into indices `0`, `1`, and `k + 2`. -/
theorem sum_fin_add_two {r : ℕ} (f : Fin (r + 2) → ℝ) :
    (∑ i : Fin (r + 2), f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ k : Fin r, f ⟨k.1 + 2, by omega⟩ := by
  have h1 : (∑ i : Fin (r + 2), f i) =
      f ⟨0, by omega⟩ + ∑ j : Fin (r + 1), f ⟨j.1 + 1, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    rfl
  have h2 : (∑ j : Fin (r + 1), f ⟨j.1 + 1, by omega⟩) =
      f ⟨1, by omega⟩ + ∑ k : Fin r, f ⟨k.1 + 2, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    rfl
  rw [h1, h2]
  ring

theorem rspInitVec_sum (r : ℕ) (pP : ℝ) : ∑ i : Fin (r + 2), rspInitVec r pP i = 1 := by
  rw [sum_fin_add_two]
  have htail : (∑ k : Fin r, rspInitVec r pP ⟨k.1 + 2, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [rspInitVec]
  rw [htail]
  simp [rspInitVec]

theorem rspInitVec_nonneg {r : ℕ} {pP : ℝ} (h0 : 0 ≤ pP) (h1 : pP ≤ 1) :
    ∀ i : Fin (r + 2), 0 ≤ rspInitVec r pP i := by
  intro i
  unfold rspInitVec
  split_ifs <;> linarith

/-- Every column of `rsvTransitionMatrix r k pDE pUE` sums to `1`. -/
theorem rsvTransitionMatrix_col_sum (r : ℕ) (k : Fin r) (pDE pUE : ℝ) (j : Fin (r + 2)) :
    ∑ i : Fin (r + 2), rsvTransitionMatrix r k pDE pUE i j = 1 := by
  by_cases hj0 : j.1 = 0
  · rw [sum_fin_add_two]
    have htail : (∑ m : Fin r, rsvTransitionMatrix r k pDE pUE ⟨m.1 + 2, by omega⟩ j) = pDE := by
      have hite : ∀ m : Fin r, rsvTransitionMatrix r k pDE pUE ⟨m.1 + 2, by omega⟩ j =
          if m = k then pDE else 0 := by
        intro m
        unfold rsvTransitionMatrix
        by_cases hmk : m = k
        · subst hmk; simp [hj0]
        · have hval : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
          simp [hj0, hmk, hval]
      simp_rw [hite]
      simp
    rw [htail]
    unfold rsvTransitionMatrix
    simp [hj0]
  · by_cases hj1 : j.1 = 1
    · rw [sum_fin_add_two]
      have htail :
          (∑ m : Fin r, rsvTransitionMatrix r k pDE pUE ⟨m.1 + 2, by omega⟩ j) = 1 / 2 := by
        have hite : ∀ m : Fin r, rsvTransitionMatrix r k pDE pUE ⟨m.1 + 2, by omega⟩ j =
            if m = k then (1 : ℝ) / 2 else 0 := by
          intro m
          unfold rsvTransitionMatrix
          by_cases hmk : m = k
          · subst hmk; simp [hj1]
          · have hval : m.1 ≠ k.1 := fun h ↦ hmk (Fin.ext h)
            simp [hj1, hmk, hval]
        simp_rw [hite]
        simp
      rw [htail]
      unfold rsvTransitionMatrix
      simp [hj1]
      norm_num
    · have hcol : ∀ i : Fin (r + 2),
          rsvTransitionMatrix r k pDE pUE i j = if i = j then 1 else 0 := by
        intro i
        unfold rsvTransitionMatrix
        simp [hj0, hj1]
      simp_rw [hcol]
      simp

/-- Every entry of `rsvTransitionMatrix` is nonnegative for valid error probabilities. -/
theorem rsvTransitionMatrix_nonneg {r : ℕ} (k : Fin r) {pDE pUE : ℝ}
    (hDE : 0 ≤ pDE) (hUE : 0 ≤ pUE) (hsum : pDE + pUE ≤ 1) :
    ∀ i j : Fin (r + 2), 0 ≤ rsvTransitionMatrix r k pDE pUE i j := by
  intro i j
  unfold rsvTransitionMatrix
  split_ifs <;> linarith

/-- Every column of `rsiTransitionMatrix r pI` sums to `1`. -/
theorem rsiTransitionMatrix_col_sum (r : ℕ) (pI : ℝ) (j : Fin (r + 2)) :
    ∑ i : Fin (r + 2), rsiTransitionMatrix r pI i j = 1 := by
  by_cases hj0 : j.1 = 0
  · rw [sum_fin_add_two]
    have htail : (∑ m : Fin r, rsiTransitionMatrix r pI ⟨m.1 + 2, by omega⟩ j) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      unfold rsiTransitionMatrix
      simp [hj0]
    rw [htail]
    unfold rsiTransitionMatrix
    simp [hj0]
  · have hcol : ∀ i : Fin (r + 2), rsiTransitionMatrix r pI i j = if i = j then 1 else 0 := by
      intro i
      unfold rsiTransitionMatrix
      simp [hj0]
    simp_rw [hcol]
    simp

/-- Every entry of `rsiTransitionMatrix` is nonnegative for `0 ≤ pI ≤ 1`. -/
theorem rsiTransitionMatrix_nonneg {r : ℕ} {pI : ℝ} (h0 : 0 ≤ pI) (h1 : pI ≤ 1) :
    ∀ i j : Fin (r + 2), 0 ≤ rsiTransitionMatrix r pI i j := by
  intro i j
  unfold rsiTransitionMatrix
  split_ifs <;> linarith

/-- Multiplying by a column-stochastic matrix conserves total probability mass. -/
theorem colStochastic_mulVec_sum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hcol : ∀ j, ∑ i, M i j = 1) (v : Fin m → ℝ) :
    ∑ i, (M *ᵥ v) i = ∑ j, v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, hcol j, one_mul]

/-- Multiplying a nonnegative vector by a nonnegative matrix yields a nonnegative vector. -/
theorem nonneg_mulVec_nonneg {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} {v : Fin m → ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hv : ∀ j, 0 ≤ v j) :
    ∀ i, 0 ≤ (M *ᵥ v) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM i j) (hv j)

/-- Exact evolution of entry `0` (no-error probability) under a single RSV check `T(k)`. -/
theorem rsvTransitionMatrix_mulVec_zero (r : ℕ) (k : Fin r) (pDE pUE : ℝ) (v : Fin (r + 2) → ℝ) :
    (rsvTransitionMatrix r k pDE pUE *ᵥ v) 0 = (1 - pDE - pUE) * v 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_add_two]
  have h1 : rsvTransitionMatrix r k pDE pUE 0 ⟨1, by omega⟩ = 0 := by
    unfold rsvTransitionMatrix; simp
  have htail :
      (∑ m : Fin r, rsvTransitionMatrix r k pDE pUE 0 ⟨m.1 + 2, by omega⟩ *
        v ⟨m.1 + 2, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have h0 : rsvTransitionMatrix r k pDE pUE 0 ⟨m.1 + 2, by omega⟩ = 0 := by
      unfold rsvTransitionMatrix
      have hne : (0 : Fin (r + 2)) ≠ ⟨m.1 + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hne]
    rw [h0, zero_mul]
  rw [h1, zero_mul, htail]
  have h0 : rsvTransitionMatrix r k pDE pUE 0 ⟨0, by omega⟩ = 1 - pDE - pUE := by
    unfold rsvTransitionMatrix; simp
  rw [h0]
  change (1 - pDE - pUE) * v 0 + 0 + 0 = (1 - pDE - pUE) * v 0
  ring

/-- Exact evolution of entry `1` (undetected-error probability) under a single RSV check `T(k)`:
previously undetected errors are halved (`1 / 2`, matching Lemma 1), while fresh undetected errors
enter from state `0` with probability `p_ue`. -/
theorem rsvTransitionMatrix_mulVec_one (r : ℕ) (k : Fin r) (pDE pUE : ℝ) (v : Fin (r + 2) → ℝ) :
    (rsvTransitionMatrix r k pDE pUE *ᵥ v) 1 = pUE * v 0 + (1 / 2) * v 1 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_add_two]
  have htail :
      (∑ m : Fin r, rsvTransitionMatrix r k pDE pUE 1 ⟨m.1 + 2, by omega⟩ *
        v ⟨m.1 + 2, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have h0 : rsvTransitionMatrix r k pDE pUE 1 ⟨m.1 + 2, by omega⟩ = 0 := by
      unfold rsvTransitionMatrix
      have hne : (1 : Fin (r + 2)) ≠ ⟨m.1 + 2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [hne]
    rw [h0, zero_mul]
  rw [htail]
  have h0 : rsvTransitionMatrix r k pDE pUE 1 ⟨0, by omega⟩ = pUE := by
    unfold rsvTransitionMatrix; simp
  have h1 : rsvTransitionMatrix r k pDE pUE 1 ⟨1, by omega⟩ = 1 / 2 := by
    unfold rsvTransitionMatrix; simp
  rw [h0, h1]
  have hv0 : v ⟨0, by omega⟩ = v 0 := rfl
  have hv1 : v ⟨1, by omega⟩ = v 1 := rfl
  rw [hv0, hv1]
  ring

/-- `propagateRSV` preserves the total probability sum. -/
theorem propagateRSV_sum (r : ℕ) (pDE pUE : ℝ) (v : Fin (r + 2) → ℝ) :
    ∑ i, propagateRSV r pDE pUE v i = ∑ i, v i := by
  unfold propagateRSV
  have hfold : ∀ (ks : List (Fin r)) (w : Fin (r + 2) → ℝ),
      ∑ i, (ks.foldl (fun u k ↦ rsvTransitionMatrix r k pDE pUE *ᵥ u) w) i = ∑ i, w i := by
    intro ks
    induction ks with
    | nil => intro w; rfl
    | cons k ks ih =>
      intro w
      rw [List.foldl_cons, ih, colStochastic_mulVec_sum _ (rsvTransitionMatrix_col_sum r k pDE pUE)]
  exact hfold (List.finRange r) v

/-- `propagateRSV` preserves entrywise nonnegativity for valid error probabilities. -/
theorem propagateRSV_nonneg {r : ℕ} {pDE pUE : ℝ} {v : Fin (r + 2) → ℝ}
    (hDE : 0 ≤ pDE) (hUE : 0 ≤ pUE) (hsum : pDE + pUE ≤ 1) (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ propagateRSV r pDE pUE v i := by
  unfold propagateRSV
  have hfold : ∀ (ks : List (Fin r)) (w : Fin (r + 2) → ℝ),
      (∀ i, 0 ≤ w i) →
      ∀ i, 0 ≤ (ks.foldl (fun u k ↦ rsvTransitionMatrix r k pDE pUE *ᵥ u) w) i := by
    intro ks
    induction ks with
    | nil => intro w hw; exact hw
    | cons k ks ih =>
      intro w hw
      rw [List.foldl_cons]
      exact ih _ (nonneg_mulVec_nonneg (rsvTransitionMatrix_nonneg k hDE hUE hsum) hw)
  exact hfold (List.finRange r) v hv

/-- The full `CliNR_{1, r}` Markov state vector sums to `1`. -/
theorem propagateCliNR1Markov_sum (r : ℕ) (pP pDE pUE pI : ℝ) :
    ∑ i, propagateCliNR1Markov r pP pDE pUE pI i = 1 := by
  unfold propagateCliNR1Markov
  rw [colStochastic_mulVec_sum _ (rsiTransitionMatrix_col_sum r pI),
    propagateRSV_sum, rspInitVec_sum]

/-- The full `CliNR_{1, r}` Markov state vector is entrywise nonnegative. -/
theorem propagateCliNR1Markov_nonneg {r : ℕ} {pP pDE pUE pI : ℝ}
    (hpP0 : 0 ≤ pP) (hpP1 : pP ≤ 1) (hDE : 0 ≤ pDE) (hUE : 0 ≤ pUE)
    (hsum : pDE + pUE ≤ 1) (hpI0 : 0 ≤ pI) (hpI1 : pI ≤ 1) :
    ∀ i, 0 ≤ propagateCliNR1Markov r pP pDE pUE pI i := by
  unfold propagateCliNR1Markov
  exact nonneg_mulVec_nonneg (rsiTransitionMatrix_nonneg hpI0 hpI1)
    (propagateRSV_nonneg hDE hUE hsum (rspInitVec_nonneg hpP0 hpP1))

/-- Acceptance probability identity: whenever `∑ i, v i = 1`, `v 0 + v 1 = 1 - p_res`. -/
theorem markov_accepted_prob_eq {r : ℕ} {v : Fin (r + 2) → ℝ}
    (hsum : ∑ i : Fin (r + 2), v i = 1) :
    v 0 + v 1 = 1 - markovRestartProb v := by
  have hdecomp := sum_fin_add_two v
  rw [hsum] at hdecomp
  have hv0 : v ⟨0, by omega⟩ = v 0 := rfl
  have hv1 : v ⟨1, by omega⟩ = v 1 := rfl
  rw [hv0, hv1] at hdecomp
  unfold markovRestartProb
  linarith

/-- Post-selected logical error rate lies in `[0, 1]` whenever `v` is a probability vector
with `p_res < 1`. -/
theorem markovLogicalError_mem_Icc {r : ℕ} {v : Fin (r + 2) → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hsum : ∑ i, v i = 1) (hres : markovRestartProb v < 1) :
    0 ≤ markovLogicalError v ∧ markovLogicalError v ≤ 1 := by
  have hacc : 0 < v 0 + v 1 := by linarith [markov_accepted_prob_eq hsum]
  unfold markovLogicalError
  refine ⟨div_nonneg (hv 1) (le_of_lt hacc), ?_⟩
  rw [div_le_one hacc]
  linarith [hv 0]

/-- Exact total expected restarts across all `r` checks (`main.tex:823`):
`∑_{k=0}^{r-1} m_{restart(k)} = p_res / (1 - p_res) = 1 / (1 - p_res) - 1`. -/
theorem sum_markovExpectedRestartsAt {r : ℕ} {v : Fin (r + 2) → ℝ}
    (hres_pos : 0 < markovRestartProb v) (hres_lt : markovRestartProb v < 1) :
    (∑ k : Fin r, markovExpectedRestartsAt v k) =
      markovRestartProb v / (1 - markovRestartProb v) := by
  unfold markovExpectedRestartsAt
  rw [← Finset.sum_mul]
  have hdiv : (∑ k : Fin r, v ⟨k.1 + 2, by omega⟩ / markovRestartProb v) =
      markovRestartProb v / markovRestartProb v := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    rfl
  rw [hdiv]
  have hne : markovRestartProb v ≠ 0 := ne_of_gt hres_pos
  have hne1 : 1 - markovRestartProb v ≠ 0 := by linarith
  field_simp [hne, hne1]
  ring

/-- Non-degenerate 2-check witness for the Appendix B.1 Markov model (`r = 2`, `p_p = 1/10`,
`p_de = p_ue = p_I = 1/100`), verifying probability conservation, strict error reduction
(`p_log' < p_p`), and strictly positive expected restart count. -/
theorem markovModel_witness :
    let v := propagateCliNR1Markov 2 (1 / 10) (1 / 100) (1 / 100) (1 / 100)
    (∑ i, v i = 1) ∧ (∀ i, 0 ≤ v i) ∧ 0 < markovRestartProb v ∧ markovRestartProb v < 1 ∧
      markovLogicalError v < 1 / 10 := by
  have hsum : ∑ i, propagateCliNR1Markov 2 (1 / 10) (1 / 100) (1 / 100) (1 / 100) i = 1 :=
    propagateCliNR1Markov_sum 2 _ _ _ _
  have hnn : ∀ i, 0 ≤ propagateCliNR1Markov 2 (1 / 10) (1 / 100) (1 / 100) (1 / 100) i :=
    propagateCliNR1Markov_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  set w0 := rspInitVec 2 (1 / 10 : ℝ)
  set w1 := rsvTransitionMatrix 2 ⟨0, by omega⟩ (1 / 100) (1 / 100) *ᵥ w0
  set w2 := rsvTransitionMatrix 2 ⟨1, by omega⟩ (1 / 100) (1 / 100) *ᵥ w1
  set v := rsiTransitionMatrix 2 (1 / 100) *ᵥ w2
  have hv_eq : propagateCliNR1Markov 2 (1 / 10) (1 / 100) (1 / 100) (1 / 100) = v := by
    unfold propagateCliNR1Markov propagateRSV
    rfl
  have hw0_0 : w0 0 = 9 / 10 := by simp [w0, rspInitVec]; norm_num
  have hw0_1 : w0 1 = 1 / 10 := by simp [w0, rspInitVec]
  have hw1_0 : w1 0 = 441 / 500 := by
    dsimp only [w1]
    rw [rsvTransitionMatrix_mulVec_zero, hw0_0]; norm_num
  have hw1_1 : w1 1 = 59 / 1000 := by
    dsimp only [w1]
    rw [rsvTransitionMatrix_mulVec_one, hw0_0, hw0_1]; norm_num
  have hw2_0 : w2 0 = 43218 / 50000 := by
    dsimp only [w2]
    rw [rsvTransitionMatrix_mulVec_zero, hw1_0]; norm_num
  have hw2_1 : w2 1 = 3832 / 100000 := by
    dsimp only [w2]
    rw [rsvTransitionMatrix_mulVec_one, hw1_0, hw1_1]; norm_num
  have hv0 : v 0 = (99 / 100) * w2 0 := by
    simp only [v, Matrix.mulVec, dotProduct]
    rw [sum_fin_add_two]
    have htail : (∑ m : Fin 2, rsiTransitionMatrix 2 (1 / 100) 0 ⟨m.1 + 2, by omega⟩ *
        w2 ⟨m.1 + 2, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hz : rsiTransitionMatrix 2 (1 / 100) 0 ⟨m.1 + 2, by omega⟩ = 0 := by
        unfold rsiTransitionMatrix
        have hne : (0 : Fin 4) ≠ ⟨m.1 + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne]
      rw [hz, zero_mul]
    rw [htail]
    have h00 : rsiTransitionMatrix 2 (1 / 100) 0 ⟨0, by omega⟩ = 99 / 100 := by
      unfold rsiTransitionMatrix; simp; norm_num
    have h01 : rsiTransitionMatrix 2 (1 / 100) 0 ⟨1, by omega⟩ = 0 := by
      unfold rsiTransitionMatrix; simp
    rw [h00, h01]; change (99 / 100) * w2 0 + 0 * w2 1 + 0 = _; ring
  have hv1 : v 1 = (1 / 100) * w2 0 + w2 1 := by
    simp only [v, Matrix.mulVec, dotProduct]
    rw [sum_fin_add_two]
    have htail : (∑ m : Fin 2, rsiTransitionMatrix 2 (1 / 100) 1 ⟨m.1 + 2, by omega⟩ *
        w2 ⟨m.1 + 2, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hz : rsiTransitionMatrix 2 (1 / 100) 1 ⟨m.1 + 2, by omega⟩ = 0 := by
        unfold rsiTransitionMatrix
        have hne : (1 : Fin 4) ≠ ⟨m.1 + 2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne]
      rw [hz, zero_mul]
    rw [htail]
    have h10 : rsiTransitionMatrix 2 (1 / 100) 1 ⟨0, by omega⟩ = 1 / 100 := by
      unfold rsiTransitionMatrix; simp
    have h11 : rsiTransitionMatrix 2 (1 / 100) 1 ⟨1, by omega⟩ = 1 := by
      unfold rsiTransitionMatrix; simp
    rw [h10, h11]; change (1 / 100) * w2 0 + 1 * w2 1 + 0 = _; ring
  have hacc : v 0 + v 1 = 1 - markovRestartProb v :=
    markov_accepted_prob_eq (by rwa [← hv_eq])
  rw [hv_eq]
  refine ⟨by rwa [← hv_eq], by rwa [← hv_eq], ?_, ?_, ?_⟩
  · linarith [hv0, hv1, hw2_0, hw2_1, hacc]
  · linarith [hv0, hv1, hw2_0, hw2_1, hacc]
  · unfold markovLogicalError
    rw [hv0, hv1, hw2_0, hw2_1]
    norm_num

end

end Papers.arxiv_2511_22624
