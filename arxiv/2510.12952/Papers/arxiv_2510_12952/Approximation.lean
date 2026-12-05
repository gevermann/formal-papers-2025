module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maneesha Papireddygari, Xintong Wang, Bo
   Waggoner, David M. Pennock, "Efficiency of Constant Log Utility Market Makers",
   arXiv:2510.12952, https://arxiv.org/abs/2510.12952. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2510_12952.CLUM
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Binary-Search Approximation of the CLUM Cost Function (Section 3)

This module formalizes Section 3 (`sec:approx_C`, `main.tex:518-711`) of Papireddygari, Wang,
Waggoner, and Pennock, *"Efficiency of Constant Log Utility Market Makers"* (`arXiv:2510.12952`):

* Exact decomposition `U(c) = U₁(c) + U₂(c)` using `(q_max, s_{qmax})` (`main.tex:540-546`).
* **Algorithm 3 (`alg:U2_approx`, `main.tex:599-611`)**: `approxU2`, estimating `U₂(c)` via `m`
  i.i.d. uniform samples from `{j : q_j < q_max}`.
* **Algorithm 2 (`alg:cost_approx`, `main.tex:574-598`)**: `costApproxLoop` and `costApprox`,
  binary search over `[max C₀ q_max, C₀ + q_max]` with early-break tolerance `ε`.
* **Lemma `lemma:Trounds`** (`main.tex:614-616`): deterministic termination in at most
  `T = ⌈log₂(1/ε)⌉` iterations of the while loop.
* **Lemma `lemma:U2hat-accurate`** (`main.tex:637-639`): with probability at least `1 - δ`,
  every executed iteration satisfies `|Û₂^t - U₂^t| ≤ ε` and `C(q) ∈ [a^t, b^t]`.
* **Theorem `thm:correctC`** (`main.tex:668-673`): with probability at least `1 - δ`, the output
  `Ĉ` of Algorithm 2 satisfies `C(q) / (1 + 2ε) ≤ Ĉ ≤ C(q) * (1 + 2ε)` for all `C₀ > 0`,
  integral share vectors `q : Ω → ℕ`, `ε > 0`, and `δ ∈ (0, 1]`.
-/

public section

namespace Papers.arxiv_2510_12952

open Cslib.Probability.PMF Finset

section Decomposition

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Real-valued share vector induced by an integral share vector `q : Ω → ℕ` (`main.tex:525`). -/
def qReal (q : Ω → ℕ) (j : Ω) : ℝ := (q j : ℝ)

/-- Maximum integral share count `q_max = max_j q_j`. -/
def qMaxNat (q : Ω → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty q

/-- Every coordinate is at most `qMaxNat q`. -/
theorem le_qMaxNat (q : Ω → ℕ) (j : Ω) : q j ≤ qMaxNat q :=
  Finset.le_sup' q (Finset.mem_univ j)

/-- Some outcome attains `qMaxNat q`. -/
theorem exists_eq_qMaxNat (q : Ω → ℕ) : ∃ j : Ω, q j = qMaxNat q := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  exact ⟨j, hj.symm⟩

/-- Casting `qMaxNat q` to `ℝ` agrees with `maxShares (qReal q)`. -/
theorem qMaxNat_cast_eq_maxShares (q : Ω → ℕ) :
    (qMaxNat q : ℝ) = maxShares (qReal q) := by
  apply le_antisymm
  · obtain ⟨j, hj⟩ := exists_eq_qMaxNat q
    rw [← hj]
    exact le_maxShares (qReal q) j
  · exact maxShares_le_iff.mpr fun j ↦ Nat.cast_le.mpr (le_qMaxNat q j)

/-- Number of outcomes attaining `q_max`: `s_{qmax} = |{j : q_j = q_max}|` (`main.tex:542`). -/
def sQmax (q : Ω → ℕ) : ℕ :=
  (Finset.univ.filter fun j : Ω ↦ q j = qMaxNat q).card

/-- Set of outcomes strictly below `q_max`: `{j : q_j < q_max}`. -/
def nonMaxSet (q : Ω → ℕ) : Finset Ω :=
  Finset.univ.filter fun j : Ω ↦ q j < qMaxNat q

/-- `sQmax q` is at most `Fintype.card Ω`. -/
theorem sQmax_le_card (q : Ω → ℕ) : sQmax q ≤ Fintype.card Ω :=
  Finset.card_filter_le _ _

/-- `sQmax q` is at least `1`. -/
theorem sQmax_pos (q : Ω → ℕ) : 0 < sQmax q := by
  obtain ⟨j, hj⟩ := exists_eq_qMaxNat q
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩

/-- Cardinality of `nonMaxSet q` is `N - sQmax q`. -/
theorem card_nonMaxSet (q : Ω → ℕ) : (nonMaxSet q).card = Fintype.card Ω - sQmax q := by
  classical
  have hcompl : nonMaxSet q = (Finset.univ.filter fun j : Ω ↦ q j = qMaxNat q)ᶜ := by
    ext j
    simp only [nonMaxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (le_qMaxNat q j) hne⟩
  rw [hcompl, Finset.card_compl, sQmax]

/-- Exact maximum-share utility component `U₁(c) = (s_{qmax} / N) * log(c - q_max)`
(`main.tex:543`). -/
noncomputable def u1 (q : Ω → ℕ) (c : ℝ) : ℝ :=
  (sQmax q : ℝ) / (Fintype.card Ω : ℝ) * Real.log (c - (qMaxNat q : ℝ))

/-- Non-maximum utility component `U₂(c) = (1 / N) * ∑_{q_j < q_max} log(c - q_j)`
(`main.tex:544`). -/
noncomputable def u2 (q : Ω → ℕ) (c : ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ j ∈ nonMaxSet q, Real.log (c - (q j : ℝ))

/-- Decomposition identity `U₁(c) + U₂(c) = U(c)` (`main.tex:545`). -/
theorem u1_add_u2_eq_clumUtility (q : Ω → ℕ) (c : ℝ) :
    u1 q c + u2 q c = clumUtility (qReal q) c := by
  classical
  unfold u1 u2
  rw [clumUtility_eq]
  set maxSet : Finset Ω := Finset.univ.filter fun j : Ω ↦ q j = qMaxNat q
  have hcompl : nonMaxSet q = maxSetᶜ := by
    ext j
    simp only [nonMaxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, maxSet]
    exact ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (le_qMaxNat q j) hne⟩
  have hsum_max : ∑ j ∈ maxSet, Real.log (c - qReal q j) =
      (sQmax q : ℝ) * Real.log (c - (qMaxNat q : ℝ)) := by
    calc ∑ j ∈ maxSet, Real.log (c - qReal q j)
        = ∑ _j ∈ maxSet, Real.log (c - (qMaxNat q : ℝ)) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hq : q j = qMaxNat q := (Finset.mem_filter.mp hj).2
            simp [qReal, hq]
      _ = (sQmax q : ℝ) * Real.log (c - (qMaxNat q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, sQmax]
  rw [← Finset.sum_add_sum_compl maxSet (fun j ↦ Real.log (c - qReal q j)),
    hsum_max, ← hcompl, mul_add]
  simp only [qReal, div_eq_inv_mul, mul_assoc]

end Decomposition

section AlgorithmDefs

/-- Round count bound `T = ⌈log₂(1 / ε)⌉` (`main.tex:606`, `615`). -/
noncomputable def numRounds (ε : ℝ) : ℕ :=
  Nat.ceil (Real.logb 2 (1 / ε))

/-- Sample range upper bound `L = max {0, log (C₀ + q_max)}` (`main.tex:605`). -/
noncomputable def sampleBound (C₀ : ℝ) (qmax : ℕ) : ℝ :=
  max 0 (Real.log (C₀ + (qmax : ℝ)))

/-- Sample count per round `m = ⌈T * L² * log (2 / δ) / (2 * ε²)⌉` (`main.tex:607`). -/
noncomputable def sampleSize (C₀ : ℝ) (qmax : ℕ) (ε δ : ℝ) : ℕ :=
  Nat.ceil ((numRounds ε : ℝ) * (sampleBound C₀ qmax) ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2))

/-- `1 / ε ≤ 2 ^ numRounds ε` for every `ε > 0`. -/
theorem inv_le_two_pow_numRounds {ε : ℝ} (hε : 0 < ε) :
    1 / ε ≤ (2 : ℝ) ^ numRounds ε := by
  by_cases hge : 1 ≤ ε
  · exact ((div_le_one hε).mpr hge).trans (one_le_pow₀ (by norm_num))
  · push Not at hge
    have hlog_le : Real.logb 2 (1 / ε) ≤ (numRounds ε : ℝ) := Nat.le_ceil _
    have hrpow : (2 : ℝ) ^ Real.logb 2 (1 / ε) ≤ (2 : ℝ) ^ (numRounds ε : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at hrpow
    exact hrpow

/-- `(2 ^ numRounds ε)⁻¹ ≤ ε` for every `ε > 0`. -/
theorem two_pow_inv_numRounds_le {ε : ℝ} (hε : 0 < ε) :
    ((2 : ℝ) ^ numRounds ε)⁻¹ ≤ ε := by
  have h := inv_le_two_pow_numRounds hε
  rw [one_div] at h
  exact (inv_le_comm₀ hε (by positivity)).mp h

/-- If `ε < 2⁻¹ ^ k`, then `k + 1 ≤ numRounds ε`. -/
private theorem le_numRounds_of_lt_inv_pow {ε : ℝ} {k : ℕ} (hε : 0 < ε)
    (hlt : ε < ((2 : ℝ) ^ k)⁻¹) : k + 1 ≤ numRounds ε := by
  have hpow : (2 : ℝ) ^ k < 1 / ε := by
    rw [lt_div_iff₀ hε]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hmul := mul_lt_mul_of_pos_left hlt h2
    rw [mul_inv_cancel₀ (ne_of_gt h2)] at hmul
    exact hmul
  have hlog : (k : ℝ) < Real.logb 2 (1 / ε) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [← h1]
    exact Real.logb_lt_logb (by norm_num) (by positivity) hpow
  exact Nat.lt_ceil.mpr hlog

/-- **Algorithm 3 (`alg:U2_approx`, `main.tex:599-611`)**:
Estimate `U₂(c)` by averaging `m` i.i.d. uniform samples of `log (c - q_j)` drawn from
`{j : q_j < q_max}`, scaled by `(N - s_{qmax}) / N` (and deterministically `0` when all outcomes
attain `q_max`). -/
noncomputable def approxU2 {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (C₀ : ℝ) (q : Ω → ℕ) (ε δ c : ℝ) : PMF ℝ :=
  if h : (nonMaxSet q).Nonempty then
    let m : ℕ := sampleSize C₀ (qMaxNat q) ε δ
    let p : ℝ := ((Fintype.card Ω - sQmax q : ℕ) : ℝ) / (Fintype.card Ω : ℝ)
    let unif : PMF {j : Ω // j ∈ nonMaxSet q} :=
      have : Nonempty {j : Ω // j ∈ nonMaxSet q} := ⟨⟨h.choose, h.choose_spec⟩⟩
      uniformOfFintype {j : Ω // j ∈ nonMaxSet q}
    (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ unif)).map fun samples ↦
      p * ((∑ i : Fin m, Real.log (c - (q (samples i).1 : ℝ))) / (m : ℝ))
  else
    PMF.pure 0

/-- State of the binary search loop in Algorithm 2 (`alg:cost_approx`, `main.tex:574-598`),
recording the current bracket `[a, b]`, early-break status, iteration count, and full execution
trace of `(a_t, b_t, Û₂^t)` triples across all executed iterations. -/
@[ext]
structure CostApproxState where
  /-- Current lower bracket endpoint `a^t`. -/
  a : ℝ
  /-- Current upper bracket endpoint `b^t`. -/
  b : ℝ
  /-- Whether the early-break branch (`Line 17`) has executed. -/
  broken : Bool
  /-- Number of while-loop iterations executed so far. -/
  iters : ℕ
  /-- Executed iteration trace `(a_t, b_t, Û₂^t)` in reverse chronological order. -/
  trace : List (ℝ × ℝ × ℝ)

/-- Current midpoint estimate `(a + b) / 2` returned by Algorithm 2 (`main.tex:583`, `596`). -/
noncomputable def CostApproxState.estimate (st : CostApproxState) : ℝ :=
  (st.a + st.b) / 2

/-- Initial state of Algorithm 2 (`main.tex:580-581`): `a¹ = max {q_max, C₀}`,
`b¹ = C₀ + q_max`. -/
@[expose, simps]
def costApproxInit {Ω : Type*} [Fintype Ω] [Nonempty Ω] (C₀ : ℝ) (q : Ω → ℕ) :
    CostApproxState where
  a := max C₀ (qMaxNat q : ℝ)
  b := C₀ + (qMaxNat q : ℝ)
  broken := false
  iters := 0
  trace := []

/-- Pure transition of Algorithm 2 (`main.tex:586-595`) given sample estimate `u2Hat`. -/
noncomputable def costApproxNext {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (C₀ ε : ℝ) (q : Ω → ℕ) (st : CostApproxState) (u2Hat : ℝ) : CostApproxState := by
  classical
  let cHat : ℝ := (st.a + st.b) / 2
  let uHat : ℝ := u1 q cHat + u2Hat
  let tr' := (st.a, st.b, u2Hat) :: st.trace
  exact if Real.log C₀ + ε < uHat then
    { a := st.a, b := cHat, broken := false, iters := st.iters + 1, trace := tr' }
  else if uHat ≤ Real.log C₀ - ε then
    { a := cHat, b := st.b, broken := false, iters := st.iters + 1, trace := tr' }
  else
    { a := st.a, b := st.b, broken := true, iters := st.iters + 1, trace := tr' }

/-- One iteration of the while loop of Algorithm 2 (`alg:cost_approx`, `main.tex:582-595`). -/
noncomputable def costApproxStep {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (C₀ : ℝ) (q : Ω → ℕ) (ε δ : ℝ) (st : CostApproxState) : PMF CostApproxState := by
  classical
  exact if st.broken ∨ st.b / st.a ≤ Real.exp ε then
    PMF.pure st
  else
    (approxU2 C₀ q ε δ ((st.a + st.b) / 2)).map (costApproxNext C₀ ε q st)

/-- Distribution over Algorithm 2 states after `r` loop steps (`main.tex:582-596`). -/
noncomputable def costApproxLoop {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (C₀ : ℝ) (q : Ω → ℕ) (ε δ : ℝ) : ℕ → PMF CostApproxState
  | 0 => PMF.pure (costApproxInit C₀ q)
  | r + 1 => (costApproxLoop C₀ q ε δ r).bind (costApproxStep C₀ q ε δ)

/-- **Algorithm 2 (`alg:cost_approx`, `main.tex:574-598`)**: distribution of the returned estimate
`Ĉ` after running the while loop to termination (at most `T = ⌈log₂(1 / ε)⌉` iterations). -/
noncomputable def costApprox {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (C₀ : ℝ) (q : Ω → ℕ) (ε δ : ℝ) : PMF ℝ :=
  (costApproxLoop C₀ q ε δ (numRounds ε)).map CostApproxState.estimate

end AlgorithmDefs

section DeterministicInvariants

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private theorem toOuterMeasure_eq_inter_support {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s = p.toOuterMeasure (s ∩ p.support) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · by_cases hs : a ∈ s <;> simp [ha, hs]
  · have hp0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    by_cases hs : a ∈ s <;> simp [ha, hs, hp0]

/-- Geometric invariant maintained on every reachable state after `r` steps of `costApproxLoop`. -/
def StateGeomInv (C₀ : ℝ) (q : Ω → ℕ) (ε : ℝ) (r : ℕ) (st : CostApproxState) : Prop :=
  max C₀ (qMaxNat q : ℝ) ≤ st.a ∧
  st.a ≤ st.b ∧
  st.b ≤ C₀ + (qMaxNat q : ℝ) ∧
  st.b - st.a ≤ min C₀ (qMaxNat q : ℝ) ∧
  st.iters ≤ r ∧
  (st.broken = true ∨ st.b / st.a ≤ Real.exp ε ∨
    st.b - st.a ≤ min C₀ (qMaxNat q : ℝ) / (2 : ℝ) ^ r)

private theorem stateGeomInv_init {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℕ) (ε : ℝ) :
    StateGeomInv C₀ q ε 0 (costApproxInit C₀ q) := by
  have hdiff : C₀ + (qMaxNat q : ℝ) - max C₀ (qMaxNat q : ℝ) = min C₀ (qMaxNat q : ℝ) := by
    rcases le_total C₀ (qMaxNat q : ℝ) with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  have hq0 : (0 : ℝ) ≤ (qMaxNat q : ℝ) := Nat.cast_nonneg _
  refine ⟨le_rfl, ?_, le_rfl, ?_, le_rfl, Or.inr (Or.inr ?_)⟩
  · simp only [costApproxInit_a, costApproxInit_b]
    exact max_le (by linarith) (by linarith)
  · simp [hdiff]
  · simp [hdiff]

private theorem stateGeomInv_step {C₀ ε δ : ℝ} (q : Ω → ℕ) {r : ℕ}
    {st st' : CostApproxState} (hinv : StateGeomInv C₀ q ε r st)
    (hsupp : st' ∈ (costApproxStep C₀ q ε δ st).support) :
    StateGeomInv C₀ q ε (r + 1) st' := by
  classical
  rcases hinv with ⟨ha_lo, hab, hb_hi, hdiff_le, hiters, hlen⟩
  unfold costApproxStep at hsupp
  by_cases hdone : st.broken = true ∨ st.b / st.a ≤ Real.exp ε
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdone h), PMF.support_pure,
      Set.mem_singleton_iff] at hsupp
    subst hsupp
    refine ⟨ha_lo, hab, hb_hi, hdiff_le, by omega, ?_⟩
    rcases hdone with hbr | hrat
    · exact Or.inl hbr
    · exact Or.inr (Or.inl hrat)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdone), PMF.mem_support_map_iff] at hsupp
    obtain ⟨u2Hat, _, rfl⟩ := hsupp
    have hlen' : st.b - st.a ≤ min C₀ (qMaxNat q : ℝ) / (2 : ℝ) ^ r := by
      rcases hlen with hbr | hrat | hl
      · exact absurd hbr (not_or.mp hdone).1
      · exact absurd hrat (not_or.mp hdone).2
      · exact hl
    unfold costApproxNext StateGeomInv
    dsimp only
    split_ifs <;> dsimp only
    · refine ⟨ha_lo, by linarith, by linarith, by linarith, by omega, Or.inr (Or.inr ?_)⟩
      rw [pow_succ, ← div_div]; linarith
    · refine ⟨by linarith, by linarith, hb_hi, by linarith, by omega, Or.inr (Or.inr ?_)⟩
      rw [pow_succ, ← div_div]; linarith
    · exact ⟨ha_lo, hab, hb_hi, hdiff_le, by omega, Or.inl rfl⟩

private theorem stateGeomInv_loop {C₀ ε δ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℕ) :
    ∀ r st, st ∈ (costApproxLoop C₀ q ε δ r).support → StateGeomInv C₀ q ε r st := by
  intro r
  induction r with
  | zero =>
    intro st hst
    simp only [costApproxLoop, PMF.support_pure, Set.mem_singleton_iff] at hst
    subst hst
    exact stateGeomInv_init hC₀ q ε
  | succ r ih =>
    intro st' hst'
    rw [costApproxLoop, PMF.mem_support_bind_iff] at hst'
    obtain ⟨st, hst, hstep⟩ := hst'
    exact stateGeomInv_step q (ih st hst) hstep

/-- **Lemma `lemma:Trounds`** (`main.tex:614-616`):
Algorithm 2 terminates after at most `T = ⌈log₂(1 / ε)⌉` iterations of the while loop: every
reachable state after `T` steps has `iters ≤ T` and satisfies the loop exit condition
`broken = true ∨ b / a ≤ exp ε`. -/
theorem costApprox_terminates_in_T_rounds {C₀ ε δ : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (q : Ω → ℕ) {st : CostApproxState}
    (hst : st ∈ (costApproxLoop C₀ q ε δ (numRounds ε)).support) :
    st.iters ≤ numRounds ε ∧ (st.broken = true ∨ st.b / st.a ≤ Real.exp ε) := by
  rcases stateGeomInv_loop hC₀ q (numRounds ε) st hst with
    ⟨ha_lo, _, _, _, hiters, hcase⟩
  refine ⟨hiters, ?_⟩
  rcases hcase with hbr | hrat | hlen
  · exact Or.inl hbr
  · exact Or.inr hrat
  · right
    have ha_pos : 0 < st.a := lt_of_lt_of_le (lt_of_lt_of_le hC₀ (le_max_left _ _)) ha_lo
    have hmin_nonneg : 0 ≤ min C₀ (qMaxNat q : ℝ) := le_min (le_of_lt hC₀) (Nat.cast_nonneg _)
    have hmin_le_a : min C₀ (qMaxNat q : ℝ) ≤ st.a := min_le_max.trans ha_lo
    have hdiff_le : st.b - st.a ≤ ε * st.a := by
      calc st.b - st.a ≤ min C₀ (qMaxNat q : ℝ) / (2 : ℝ) ^ numRounds ε := hlen
        _ = min C₀ (qMaxNat q : ℝ) * ((2 : ℝ) ^ numRounds ε)⁻¹ := div_eq_mul_inv _ _
        _ ≤ min C₀ (qMaxNat q : ℝ) * ε :=
            mul_le_mul_of_nonneg_left (two_pow_inv_numRounds_le hε) hmin_nonneg
        _ ≤ st.a * ε := mul_le_mul_of_nonneg_right hmin_le_a (le_of_lt hε)
        _ = ε * st.a := mul_comm _ _
    have hratio_le : st.b / st.a ≤ 1 + ε := (div_le_iff₀ ha_pos).mpr (by linarith)
    exact hratio_le.trans (by linarith [Real.add_one_le_exp ε])

/-- Once `T = numRounds ε` steps have executed, further loop iterations leave the distribution
unchanged. -/
theorem costApproxLoop_stationary {C₀ ε δ : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) (q : Ω → ℕ) :
    ∀ k : ℕ, costApproxLoop C₀ q ε δ (numRounds ε + k) =
      costApproxLoop C₀ q ε δ (numRounds ε) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, costApproxLoop, ih]
    have hstep : ∀ st ∈ (costApproxLoop C₀ q ε δ (numRounds ε)).support,
        costApproxStep C₀ q ε δ st = PMF.pure st := by
      intro st hst
      have hterm := (costApprox_terminates_in_T_rounds hC₀ hε q hst).2
      unfold costApproxStep
      exact ite_eq_left_iff.mpr fun h ↦ absurd hterm h
    calc (costApproxLoop C₀ q ε δ (numRounds ε)).bind (costApproxStep C₀ q ε δ)
        = (costApproxLoop C₀ q ε δ (numRounds ε)).bind PMF.pure :=
          bind_congr_on_support _ _ _ hstep
      _ = costApproxLoop C₀ q ε δ (numRounds ε) := PMF.bind_pure _

end DeterministicInvariants

section HoeffdingStep

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private theorem approxU2_sample_range {C₀ c : ℝ} (q : Ω → ℕ)
    (hc_lo : (qMaxNat q : ℝ) ≤ c) (hc_hi : c ≤ C₀ + (qMaxNat q : ℝ))
    {j : Ω} (hj : j ∈ nonMaxSet q) :
    Real.log (c - (q j : ℝ)) ∈ Set.Icc 0 (sampleBound C₀ (qMaxNat q)) := by
  have hjlt : q j < qMaxNat q := (Finset.mem_filter.mp hj).2
  have hj_le : (q j : ℝ) + 1 ≤ (qMaxNat q : ℝ) := by exact_mod_cast hjlt
  have h1_le : 1 ≤ c - (q j : ℝ) := by linarith
  have hle_hi : c - (q j : ℝ) ≤ C₀ + (qMaxNat q : ℝ) := by
    have : (0 : ℝ) ≤ (q j : ℝ) := Nat.cast_nonneg _
    linarith
  exact ⟨Real.log_nonneg h1_le,
    (Real.log_le_log (by linarith) hle_hi).trans (le_max_right _ _)⟩

private theorem approxU2_expectation {q : Ω → ℕ} (h : (nonMaxSet q).Nonempty) (c : ℝ) :
    let p : ℝ := ((Fintype.card Ω - sQmax q : ℕ) : ℝ) / (Fintype.card Ω : ℝ)
    let unif : PMF {j : Ω // j ∈ nonMaxSet q} :=
      have : Nonempty {j : Ω // j ∈ nonMaxSet q} := ⟨⟨h.choose, h.choose_spec⟩⟩
      uniformOfFintype {j : Ω // j ∈ nonMaxSet q}
    ∑ a : {j : Ω // j ∈ nonMaxSet q}, (unif a).toReal * (p * Real.log (c - (q a.1 : ℝ))) =
      u2 q c := by
  intro p unif
  have : Nonempty {j : Ω // j ∈ nonMaxSet q} := ⟨⟨h.choose, h.choose_spec⟩⟩
  have hcard_sub : Fintype.card {j : Ω // j ∈ nonMaxSet q} = Fintype.card Ω - sQmax q := by
    rw [Fintype.card_coe, card_nonMaxSet]
  have hcard_pos : 0 < Fintype.card Ω - sQmax q := by
    rw [← card_nonMaxSet]; exact h.card_pos
  have hcard_ne : ((Fintype.card Ω - sQmax q : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  have hunif : ∀ a : {j : Ω // j ∈ nonMaxSet q},
      (unif a).toReal = ((Fintype.card Ω - sQmax q : ℕ) : ℝ)⁻¹ := by
    intro a
    change (uniformOfFintype {j : Ω // j ∈ nonMaxSet q} a).toReal = _
    rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_sub]
  simp_rw [hunif, ← Finset.mul_sum]
  have hsum_attach :
      ∑ a : {j : Ω // j ∈ nonMaxSet q}, Real.log (c - (q a.1 : ℝ)) =
        ∑ j ∈ nonMaxSet q, Real.log (c - (q j : ℝ)) := by
    simpa using Finset.sum_attach (nonMaxSet q) (fun j ↦ Real.log (c - (q j : ℝ)))
  rw [hsum_attach]
  unfold u2
  simp only [p]
  field_simp [hcard_ne]

/-- Unified one-sided Hoeffding tail bound for Algorithm 3 (`approxU2`):
with `lower = true`, bounds `Pr[u ≤ u2 q c - η]`; with `lower = false`, bounds
`Pr[u2 q c + η ≤ u]`. -/
private theorem approxU2_one_sided_tail {C₀ ε δ c η : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ numRounds ε) (hη : 0 ≤ η)
    (q : Ω → ℕ) (hc_lo : (qMaxNat q : ℝ) ≤ c) (hc_hi : c ≤ C₀ + (qMaxNat q : ℝ))
    (lower : Bool) :
    ((approxU2 C₀ q ε δ c).toOuterMeasure
      (if lower then {u | u ≤ u2 q c - η} else {u | u2 q c + η ≤ u})).toReal ≤
      (δ / 2) ^ ((numRounds ε : ℝ) * (η / ε) ^ 2) := by
  by_cases h : (nonMaxSet q).Nonempty
  · set m : ℕ := sampleSize C₀ (qMaxNat q) ε δ
    set L : ℝ := sampleBound C₀ (qMaxNat q)
    set p : ℝ := ((Fintype.card Ω - sQmax q : ℕ) : ℝ) / (Fintype.card Ω : ℝ)
    obtain ⟨j₀, hj₀⟩ := h
    have hqmax_ge_one : 1 ≤ qMaxNat q := by
      have := (Finset.mem_filter.mp hj₀).2; omega
    have hL_pos : 0 < L := by
      have h1 : (1 : ℝ) < C₀ + (qMaxNat q : ℝ) := by
        have : (1 : ℝ) ≤ (qMaxNat q : ℝ) := Nat.one_le_cast.mpr hqmax_ge_one
        linarith
      exact lt_of_lt_of_le (Real.log_pos h1) (le_max_right _ _)
    have hlog2d_pos : 0 < Real.log (2 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; linarith)
    have hTR_pos : (0 : ℝ) < numRounds ε := Nat.cast_pos.mpr hT
    have hm_ge : (numRounds ε : ℝ) * L ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2) ≤ (m : ℝ) :=
      Nat.le_ceil _
    have hm_pos : 0 < m := by
      have hpos : 0 < (numRounds ε : ℝ) * L ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2) := by positivity
      exact Nat.cast_pos.mp (hpos.trans_le hm_ge)
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hp_nonneg : 0 ≤ p := by positivity
    have hp_le_one : p ≤ 1 := by
      have hle : ((Fintype.card Ω - sQmax q : ℕ) : ℝ) ≤ (Fintype.card Ω : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      exact (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr hle
    have : Nonempty {j : Ω // j ∈ nonMaxSet q} := ⟨⟨j₀, hj₀⟩⟩
    let unif : PMF {j : Ω // j ∈ nonMaxSet q} := uniformOfFintype {j : Ω // j ∈ nonMaxSet q}
    let score : Fin m → {j : Ω // j ∈ nonMaxSet q} → ℝ :=
      fun _ a ↦ p * Real.log (c - (q a.1 : ℝ))
    have hscore : ∀ i a, a ∈ unif.support → score i a ∈ Set.Icc 0 L := by
      intro i a _
      have hr := approxU2_sample_range q hc_lo hc_hi a.2
      exact ⟨mul_nonneg hp_nonneg hr.1,
        (mul_le_mul_of_nonneg_left hr.2 hp_nonneg).trans (by nlinarith)⟩
    have hmean_i : ∀ _i : Fin m,
        ∑ a : {j : Ω // j ∈ nonMaxSet q}, (unif a).toReal * score _i a = u2 q c :=
      fun _ ↦ approxU2_expectation ⟨j₀, hj₀⟩ c
    have hmean_sum : ∑ i : Fin m, ∑ a, (unif a).toReal * score i a = (m : ℝ) * u2 q c := by
      simp_rw [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hhoeff_exp :
        Real.exp (-2 * ((m : ℝ) * η) ^ 2 / ((m : ℝ) * L ^ 2)) ≤
          (δ / 2) ^ ((numRounds ε : ℝ) * (η / ε) ^ 2) := by
      have hexp_le : -2 * ((m : ℝ) * η) ^ 2 / ((m : ℝ) * L ^ 2) ≤
          -((numRounds ε : ℝ) * (η / ε) ^ 2 * Real.log (2 / δ)) := by
        have h1 : -2 * ((m : ℝ) * η) ^ 2 / ((m : ℝ) * L ^ 2) = -2 * (m : ℝ) * η ^ 2 / L ^ 2 := by
          field_simp [ne_of_gt hmR, ne_of_gt hL_pos]
        rw [h1, div_le_iff₀ (pow_pos hL_pos 2)]
        have hmul := mul_le_mul_of_nonneg_right hm_ge (show 0 ≤ 2 * η ^ 2 by positivity)
        have hsimp : (numRounds ε : ℝ) * L ^ 2 * Real.log (2 / δ) / (2 * ε ^ 2) * (2 * η ^ 2) =
            (numRounds ε : ℝ) * (η / ε) ^ 2 * Real.log (2 / δ) * L ^ 2 := by
          field_simp [ne_of_gt hε]
        linarith
      have hlog_eq : -((numRounds ε : ℝ) * (η / ε) ^ 2 * Real.log (2 / δ)) =
          Real.log (δ / 2) * ((numRounds ε : ℝ) * (η / ε) ^ 2) := by
        have hinv : Real.log (δ / 2) = -Real.log (2 / δ) := by rw [← Real.log_inv, inv_div]
        rw [hinv]; ring
      calc Real.exp (-2 * ((m : ℝ) * η) ^ 2 / ((m : ℝ) * L ^ 2))
          ≤ Real.exp (-((numRounds ε : ℝ) * (η / ε) ^ 2 * Real.log (2 / δ))) :=
            Real.exp_le_exp.mpr hexp_le
        _ = Real.exp (Real.log (δ / 2) * ((numRounds ε : ℝ) * (η / ε) ^ 2)) := by rw [hlog_eq]
        _ = (δ / 2) ^ ((numRounds ε : ℝ) * (η / ε) ^ 2) := by
            rw [Real.rpow_def_of_pos (by positivity)]
    have hnonempty : (nonMaxSet q).Nonempty := ⟨j₀, hj₀⟩
    cases lower
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hmap_eq : (approxU2 C₀ q ε δ c).toOuterMeasure {u | u2 q c + η ≤ u} =
          (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ unif)).toOuterMeasure
            {ω | (m : ℝ) * u2 q c + (m : ℝ) * η ≤ ∑ i : Fin m, score i (ω i)} := by
        unfold approxU2
        simp only [hnonempty, ↓reduceDIte, PMF.toOuterMeasure_map_apply]
        congr 1; ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, score, ← Finset.mul_sum]
        change u2 q c + η ≤ p * ((∑ i, Real.log (c - (q (ω i) : ℝ))) / (m : ℝ)) ↔
          (m : ℝ) * u2 q c + (m : ℝ) * η ≤ p * ∑ i, Real.log (c - (q (ω i) : ℝ))
        rw [← mul_div_assoc, le_div_iff₀ hmR]
        constructor <;> intro hle <;> linarith
      rw [hmap_eq, ← hmean_sum]
      have hhoeff := pi_sum_ge_mean_add (fun _ : Fin m ↦ unif) score (le_of_lt hL_pos) hscore
        (ε := (m : ℝ) * η) (by positivity)
      simp only [Fintype.card_fin] at hhoeff
      exact hhoeff.trans hhoeff_exp
    · simp only [↓reduceIte]
      have hmap_eq : (approxU2 C₀ q ε δ c).toOuterMeasure {u | u ≤ u2 q c - η} =
          (Cslib.Probability.PMF.pi (fun _ : Fin m ↦ unif)).toOuterMeasure
            {ω | ∑ i : Fin m, score i (ω i) ≤ (m : ℝ) * u2 q c - (m : ℝ) * η} := by
        unfold approxU2
        simp only [hnonempty, ↓reduceDIte, PMF.toOuterMeasure_map_apply]
        congr 1; ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, score, ← Finset.mul_sum]
        change p * ((∑ i, Real.log (c - (q (ω i) : ℝ))) / (m : ℝ)) ≤ u2 q c - η ↔
          p * ∑ i, Real.log (c - (q (ω i) : ℝ)) ≤ (m : ℝ) * u2 q c - (m : ℝ) * η
        rw [← mul_div_assoc, div_le_iff₀ hmR]
        constructor <;> intro hle <;> linarith
      rw [hmap_eq, ← hmean_sum]
      have hhoeff := pi_sum_le_mean_sub (fun _ : Fin m ↦ unif) score (le_of_lt hL_pos) hscore
        (ε := (m : ℝ) * η) (by positivity)
      simp only [Fintype.card_fin] at hhoeff
      exact hhoeff.trans hhoeff_exp
  · have hu2 : u2 q c = 0 := by
      unfold u2
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, mul_zero]
    rcases eq_or_lt_of_le hη with rfl | hη_pos
    · have hpow0 : (δ / 2) ^ ((numRounds ε : ℝ) * (0 / ε) ^ 2) = 1 := by simp
      rw [hpow0]
      exact (ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one _ _)).trans_eq
        ENNReal.toReal_one
    · unfold approxU2
      rw [dite_eq_right_iff.mpr (fun h' ↦ absurd h' h), PMF.toOuterMeasure_pure_apply]
      cases lower
      · have hnot : ¬ u2 q c + η ≤ (0 : ℝ) := by rw [hu2]; linarith
        simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq, hnot, ENNReal.toReal_zero]
        exact Real.rpow_nonneg (by positivity) _
      · have hnot : ¬ (0 : ℝ) ≤ u2 q c - η := by rw [hu2]; linarith
        simp only [↓reduceIte, Set.mem_ofPred_eq, hnot, ENNReal.toReal_zero]
        exact Real.rpow_nonneg (by positivity) _

/-- Two-sided Hoeffding bound for Algorithm 3 at deviation `ε`:
`Pr[|Û₂ - U₂| > ε] ≤ 2 * (δ / 2) ^ T`. -/
theorem approxU2_abs_gt_le {C₀ ε δ c : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ numRounds ε)
    (q : Ω → ℕ) (hc_lo : (qMaxNat q : ℝ) ≤ c) (hc_hi : c ≤ C₀ + (qMaxNat q : ℝ)) :
    ((approxU2 C₀ q ε δ c).toOuterMeasure {u | ε < |u - u2 q c|}).toReal ≤
      2 * (δ / 2) ^ numRounds ε := by
  have hsub : {u : ℝ | ε < |u - u2 q c|} ⊆ {u : ℝ | ε ≤ |u - u2 q c|} :=
    fun _ hu ↦ le_of_lt (Set.mem_ofPred_eq.mp hu)
  have hmono : ((approxU2 C₀ q ε δ c).toOuterMeasure {u | ε < |u - u2 q c|}).toReal ≤
      ((approxU2 C₀ q ε δ c).toOuterMeasure {u | ε ≤ |u - u2 q c|}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  have htwo := toOuterMeasure_abs_sub_ge_toReal_le (approxU2 C₀ q ε δ c) id (u2 q c) ε
  simp only [id_eq] at htwo
  have hlo := approxU2_one_sided_tail hC₀ hε hδ0 hδ1 hT (le_of_lt hε) q hc_lo hc_hi true
  have hhi := approxU2_one_sided_tail hC₀ hε hδ0 hδ1 hT (le_of_lt hε) q hc_lo hc_hi false
  simp only [↓reduceIte, Bool.false_eq_true] at hlo hhi
  have hpow : (δ / 2) ^ ((numRounds ε : ℝ) * (ε / ε) ^ 2) = (δ / 2) ^ numRounds ε := by
    rw [div_self (ne_of_gt hε), one_pow, mul_one, Real.rpow_natCast]
  rw [hpow] at hlo hhi
  linarith

/-- Elementary inequality `n ≤ 2 ^ (n - 1)` for all `n ≥ 1`. -/
private theorem nat_le_two_pow_pred : ∀ {n : ℕ}, 1 ≤ n → n ≤ 2 ^ (n - 1)
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
    have ih := nat_le_two_pow_pred (n := n + 1) (by omega)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
    have hsub1 : n + 1 - 1 = n := rfl
    have hsub2 : n + 2 - 1 = n + 1 := rfl
    rw [hsub1] at ih
    rw [hsub2, hpow]
    omega

/-- `2 * (δ / 2) ^ T ≤ δ / T` for `T ≥ 1` and `δ ∈ (0, 1]`. -/
private theorem two_mul_half_pow_le_div {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * (δ / 2) ^ T ≤ δ / (T : ℝ) := by
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpow : (δ / 2) ^ T = (δ / 2) * (δ / 2) ^ (T - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hT, pow_succ']
  rw [hpow]
  have hhalf : (δ / 2) ^ (T - 1) ≤ (1 / 2 : ℝ) ^ (T - 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hnat : (T : ℝ) ≤ (2 : ℝ) ^ (T - 1) := by exact_mod_cast nat_le_two_pow_pred hT
  have hinv : (1 / 2 : ℝ) ^ (T - 1) ≤ (T : ℝ)⁻¹ := by
    rw [one_div, inv_pow]
    exact inv_anti₀ hTR hnat
  calc 2 * (δ / 2 * (δ / 2) ^ (T - 1)) = δ * (δ / 2) ^ (T - 1) := by ring
    _ ≤ δ * (1 / 2 : ℝ) ^ (T - 1) := mul_le_mul_of_nonneg_left hhalf (le_of_lt hδ0)
    _ ≤ δ * (T : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hinv (le_of_lt hδ0)
    _ = δ / (T : ℝ) := by rw [div_eq_mul_inv]

end HoeffdingStep

section LemmaU2Accurate

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Event of Lemma `lemma:U2hat-accurate`: `C(q) ∈ [a, b]` and every executed step in the trace
satisfies `|Û₂^t - U₂(Ĉ^t)| ≤ ε` and `C(q) ∈ [a^t, b^t]`. -/
def TraceAccurate (C₀ : ℝ) (q : Ω → ℕ) (ε : ℝ) (st : CostApproxState) : Prop :=
  clumCost C₀ (qReal q) ∈ Set.Icc st.a st.b ∧
  ∀ entry ∈ st.trace,
    |entry.2.2 - u2 q ((entry.1 + entry.2.1) / 2)| ≤ ε ∧
    clumCost C₀ (qReal q) ∈ Set.Icc entry.1 entry.2.1

private theorem init_mem_Icc {C₀ : ℝ} (hC₀ : 0 < C₀) (q : Ω → ℕ) :
    clumCost C₀ (qReal q) ∈ Set.Icc (costApproxInit C₀ q).a (costApproxInit C₀ q).b := by
  have hb := clumCost_bounds hC₀ (q := qReal q) (fun j ↦ Nat.cast_nonneg _)
  rw [← qMaxNat_cast_eq_maxShares] at hb
  simp only [Set.mem_Icc, costApproxInit_a, costApproxInit_b]
  exact ⟨hb.1, by linarith [hb.2]⟩

/-- **Lemma `lemma:U2hat-accurate`** (`main.tex:637-639`):
With probability at least `1 - δ`, every executed iteration `t` of Algorithm 2 satisfies
`|Û₂^t - U₂^t| ≤ ε` and `C(q) ∈ [a^t, b^t]` (and the final bracket still contains `C(q)`). -/
theorem costApprox_accurate_and_contains_cost {C₀ ε δ : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : Ω → ℕ) :
    1 - δ ≤ ((costApproxLoop C₀ q ε δ (numRounds ε)).toOuterMeasure
      {st | TraceAccurate C₀ q ε st}).toReal := by
  set T := numRounds ε
  by_cases hT0 : T = 0
  · rw [hT0, costApproxLoop, PMF.toOuterMeasure_pure_apply]
    have hinit : TraceAccurate C₀ q ε (costApproxInit C₀ q) :=
      ⟨init_mem_Icc hC₀ q, by simp [costApproxInit]⟩
    simp only [Set.mem_ofPred_eq, hinit, ↓reduceIte, ENNReal.toReal_one]
    linarith
  · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
    have hfail : ∀ r : ℕ,
        ((costApproxLoop C₀ q ε δ r).toOuterMeasure {st | TraceAccurate C₀ q ε st}ᶜ).toReal ≤
          (r : ℝ) * (2 * (δ / 2) ^ T) := by
      intro r
      induction r with
      | zero =>
        simp only [costApproxLoop, PMF.toOuterMeasure_pure_apply, Nat.cast_zero, zero_mul]
        have hinit : TraceAccurate C₀ q ε (costApproxInit C₀ q) :=
          ⟨init_mem_Icc hC₀ q, by simp [costApproxInit]⟩
        simp [hinit]
      | succ r ih =>
        rw [costApproxLoop]
        have hstep := toOuterMeasure_bind_failure_toReal_le
          (costApproxLoop C₀ q ε δ r) (costApproxStep C₀ q ε δ)
          {st | TraceAccurate C₀ q ε st} {st | TraceAccurate C₀ q ε st}ᶜ
          (error := 2 * (δ / 2) ^ T) (by positivity) ?_
        · push_cast; linarith
        · intro st hsupp hacc
          rcases stateGeomInv_loop hC₀ q r st hsupp with ⟨ha_lo, hab, hb_hi, _, _, _⟩
          unfold costApproxStep
          by_cases hdone : st.broken = true ∨ st.b / st.a ≤ Real.exp ε
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdone h), PMF.toOuterMeasure_pure_apply]
            have hnot : st ∉ ({s | TraceAccurate C₀ q ε s}ᶜ : Set CostApproxState) := by
              simpa using hacc
            simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
            positivity
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdone), PMF.toOuterMeasure_map_apply]
            set cHat : ℝ := (st.a + st.b) / 2
            have hcHat_def : cHat = (st.a + st.b) / 2 := rfl
            have ha_pos : 0 < st.a := lt_of_lt_of_le (lt_of_lt_of_le hC₀ (le_max_left _ _)) ha_lo
            have hratio_gt : Real.exp ε < st.b / st.a := lt_of_not_ge (not_or.mp hdone).2
            have hab_lt : st.a < st.b := by
              have h1 : (1 : ℝ) < Real.exp ε := Real.one_lt_exp_iff.mpr hε
              have := (lt_div_iff₀ ha_pos).mp (h1.trans hratio_gt)
              linarith
            have hqmax_le_a : (qMaxNat q : ℝ) ≤ st.a := (le_max_right _ _).trans ha_lo
            have hcHat_gt_qmax : maxShares (qReal q) < cHat := by
              rw [← qMaxNat_cast_eq_maxShares]; linarith
            have hcHat_lo : (qMaxNat q : ℝ) ≤ cHat := by linarith
            have hcHat_hi : cHat ≤ C₀ + (qMaxNat q : ℝ) := by linarith
            have hsub : costApproxNext C₀ ε q st ⁻¹' {s | TraceAccurate C₀ q ε s}ᶜ ⊆
                {u2Hat | ε < |u2Hat - u2 q cHat|} := by
              intro u2Hat hu2
              by_contra hle
              have hle' : |u2Hat - u2 q cHat| ≤ ε := le_of_not_gt hle
              have hU_eq := u1_add_u2_eq_clumUtility q cHat
              have htr : ∀ entry ∈ (st.a, st.b, u2Hat) :: st.trace,
                  |entry.2.2 - u2 q ((entry.1 + entry.2.1) / 2)| ≤ ε ∧
                  clumCost C₀ (qReal q) ∈ Set.Icc entry.1 entry.2.1 := by
                intro entry hentry
                rcases List.mem_cons.mp hentry with rfl | hmem
                · exact ⟨hle', hacc.1⟩
                · exact hacc.2 entry hmem
              apply hu2
              unfold costApproxNext
              dsimp only
              split_ifs with h1 h2
              · refine ⟨⟨hacc.1.1, ?_⟩, htr⟩
                have hU_gt : Real.log C₀ < clumUtility (qReal q) cHat := by
                  have := (abs_le.mp hle').2; linarith
                exact le_of_lt ((clumCost_lt_iff hC₀ hcHat_gt_qmax).mpr hU_gt)
              · refine ⟨⟨?_, hacc.1.2⟩, htr⟩
                have hU_le : clumUtility (qReal q) cHat ≤ Real.log C₀ := by
                  have := (abs_le.mp hle').1; linarith
                exact (le_clumCost_iff hC₀ hcHat_gt_qmax).mpr hU_le
              · exact ⟨hacc.1, htr⟩
            exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub)).trans
              (approxU2_abs_gt_le hC₀ hε hδ0 hδ1 hT1 q hcHat_lo hcHat_hi)
    have hfailT := hfail T
    have hle_δ : (T : ℝ) * (2 * (δ / 2) ^ T) ≤ δ := by
      calc (T : ℝ) * (2 * (δ / 2) ^ T) ≤ (T : ℝ) * (δ / (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (two_mul_half_pow_le_div hT1 hδ0 hδ1) (Nat.cast_nonneg _)
        _ = δ := mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr hT0)
    have hcomp := toOuterMeasure_toReal_add_compl
      (costApproxLoop C₀ q ε δ T) {st | TraceAccurate C₀ q ε st}
    linarith

end LemmaU2Accurate

section TheoremCorrectC

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- Padé lower bound `2 * x / (2 + x) ≤ Real.log (1 + x)` for all `x ≥ 0`. -/
private theorem pade_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - 2 * t / (2 + t)
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f ((1 + t)⁻¹ - 4 / (2 + t) ^ 2) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hadd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      have hlog := (Real.hasDerivAt_log (show 1 + t ≠ 0 by linarith)).comp t hadd1
      simpa [Function.comp_def] using hlog
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s / (2 + s)) (4 / (2 + t) ^ 2) t := by
      have hn : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hd : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := (hasDerivAt_id t).const_add 2
      have hq := hn.div hd (show 2 + t ≠ 0 by linarith)
      convert hq using 1
      ring
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc 0 x := interior_subset ht
    rw [(hderiv t ht').deriv]
    have h1 : 0 < 1 + t := by linarith [ht'.1]
    have h2 : 0 < 2 + t := by linarith [ht'.1]
    rw [sub_nonneg, div_le_iff₀ (pow_pos h2 2)]
    rw [inv_mul_eq_div, le_div_iff₀ h1]
    nlinarith [ht'.1]
  have hfx := hmono (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  rw [hf0] at hfx
  linarith

/-- For `cHat, C > maxShares q` with nonnegative `q`, `|log (cHat / C)| ≤ |U(cHat) - U(C)|`
(`main.tex:697-699`). -/
private theorem abs_log_div_le_abs_clumUtility_sub {q : Ω → ℕ} {cHat C : ℝ}
    (hcHat : maxShares (qReal q) < cHat) (hC : maxShares (qReal q) < C) :
    |Real.log (cHat / C)| ≤ |clumUtility (qReal q) cHat - clumUtility (qReal q) C| := by
  have hN : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hcHat_pos : 0 < cHat := (maxShares_nonneg fun j ↦ Nat.cast_nonneg (q j)).trans_lt hcHat
  have hC_pos : 0 < C := (maxShares_nonneg fun j ↦ Nat.cast_nonneg (q j)).trans_lt hC
  have hdiff_eq : clumUtility (qReal q) cHat - clumUtility (qReal q) C =
      (Fintype.card Ω : ℝ)⁻¹ * ∑ j : Ω, Real.log ((cHat - qReal q j) / (C - qReal q j)) := by
    rw [clumUtility_eq, clumUtility_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.log_div (ne_of_gt (sub_pos.mpr ((le_maxShares _ j).trans_lt hcHat)))
      (ne_of_gt (sub_pos.mpr ((le_maxShares _ j).trans_lt hC)))]
  rcases le_total C cHat with hle | hle
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hC_pos).mpr hle))]
    have hterm : ∀ j : Ω,
        Real.log (cHat / C) ≤ Real.log ((cHat - qReal q j) / (C - qReal q j)) := fun j ↦ by
      have hqj0 : 0 ≤ qReal q j := Nat.cast_nonneg _
      have hCj : 0 < C - qReal q j := sub_pos.mpr ((le_maxShares _ j).trans_lt hC)
      apply Real.log_le_log (div_pos hcHat_pos hC_pos)
      rw [div_le_div_iff₀ hC_pos hCj]; nlinarith
    have hU_ge : Real.log (cHat / C) ≤ clumUtility (qReal q) cHat - clumUtility (qReal q) C := by
      rw [hdiff_eq, le_inv_mul_iff₀ hN]
      calc (Fintype.card Ω : ℝ) * Real.log (cHat / C)
          = ∑ _j : Ω, Real.log (cHat / C) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ j : Ω, Real.log ((cHat - qReal q j) / (C - qReal q j)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
    exact hU_ge.trans (le_abs_self _)
  · rw [abs_of_nonpos
      (Real.log_nonpos (le_of_lt (div_pos hcHat_pos hC_pos)) ((div_le_one hC_pos).mpr hle))]
    have hterm : ∀ j : Ω,
        Real.log ((cHat - qReal q j) / (C - qReal q j)) ≤ Real.log (cHat / C) := fun j ↦ by
      have hqj0 : 0 ≤ qReal q j := Nat.cast_nonneg _
      have hCj : 0 < C - qReal q j := sub_pos.mpr ((le_maxShares _ j).trans_lt hC)
      have hcHatj : 0 < cHat - qReal q j := sub_pos.mpr ((le_maxShares _ j).trans_lt hcHat)
      apply Real.log_le_log (div_pos hcHatj hCj)
      rw [div_le_div_iff₀ hCj hC_pos]; nlinarith
    have hU_le : clumUtility (qReal q) cHat - clumUtility (qReal q) C ≤ Real.log (cHat / C) := by
      rw [hdiff_eq, inv_mul_le_iff₀ hN]
      calc ∑ j : Ω, Real.log ((cHat - qReal q j) / (C - qReal q j))
          ≤ ∑ _j : Ω, Real.log (cHat / C) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (Fintype.card Ω : ℝ) * Real.log (cHat / C) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (neg_le_neg hU_le).trans (neg_le_abs _)

/-- Normal-exit bracket guarantee: if `a ≤ C ≤ b`, `b ≤ 2 * a`, and `b / a ≤ exp ε` with `ε > 0`,
then `(a + b) / 2 ∈ [C / (1 + 2ε), C * (1 + 2ε)]`. -/
private theorem midpoint_approx_of_ratio_le_exp {a b C ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (haC : a ≤ C) (hCb : C ≤ b) (hba2 : b ≤ 2 * a) (hrat : b / a ≤ Real.exp ε) :
    C / (1 + 2 * ε) ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ C * (1 + 2 * ε) := by
  have h12 : 0 < 1 + 2 * ε := by linarith
  have hb : 0 < b := lt_of_lt_of_le ha (haC.trans hCb)
  by_cases hge : (1 / 4 : ℝ) ≤ ε
  · constructor
    · rw [div_le_iff₀ h12]; nlinarith
    · nlinarith
  · push Not at hge
    constructor
    · rw [div_le_iff₀ h12]
      have hab_ratio : Real.exp (-ε) ≤ a / b := by
        rw [Real.exp_neg, ← inv_div]
        exact inv_anti₀ (div_pos hb ha) hrat
      have h1_sub : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
      have ha_ge : (1 - ε) * b ≤ a := (le_div_iff₀ hb).mp (h1_sub.trans hab_ratio)
      nlinarith
    · have hexp_le : Real.exp ε ≤ 1 + 4 * ε := by
        have h1 : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
        have h2 : Real.exp ε ≤ (1 - ε)⁻¹ := by
          rw [← inv_inv (Real.exp ε), ← Real.exp_neg]
          exact inv_anti₀ (by linarith) h1
        have h3 : (1 - ε)⁻¹ ≤ 1 + 4 * ε := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
        exact h2.trans h3
      have hb_le : b ≤ (1 + 4 * ε) * a := (div_le_iff₀ ha).mp (hrat.trans hexp_le)
      nlinarith

/-- For `T ≥ 5`, `(8 / 5 : ℝ) ^ T ≥ 2 * T`. -/
private theorem two_mul_le_eight_fifths_pow : ∀ {T : ℕ}, 5 ≤ T → (2 * T : ℝ) ≤ (8 / 5 : ℝ) ^ T
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | T + 1, _ => by
    by_cases h5 : 5 ≤ T
    · have ih := two_mul_le_eight_fifths_pow h5
      have hTR : (5 : ℝ) ≤ T := Nat.cast_le.mpr h5
      rw [pow_succ]; push_cast; nlinarith
    · have hT4 : T = 4 := by omega
      subst hT4; norm_num

/-- For `n ≥ 5`, `2 * n ≤ 2 ^ (n - 1)`. -/
private theorem two_mul_le_two_pow_pred : ∀ {n : ℕ}, 5 ≤ n → 2 * n ≤ 2 ^ (n - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | n + 1, _ => by
    by_cases h5 : 5 ≤ n
    · have ih := two_mul_le_two_pow_pred h5
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
      simp only [Nat.add_sub_cancel]
      omega
    · have hn4 : n = 4 := by omega
      subst hn4; norm_num

/-- Key numeric bound for Theorem `thm:correctC` when `0 < ε < 1 / 4` (hence `T ≥ 3`). -/
private theorem total_failure_bound_small_eps {ε δ : ℝ} (hε : 0 < ε) (hε4 : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let T := numRounds ε
    let η := Real.log (1 + 2 * ε) - ε
    let p := (T : ℝ) * (η / ε) ^ 2
    ((T - 2 : ℕ) : ℝ) * max ((δ / 2) ^ p) (2 * (δ / 2) ^ T) + 2 * (2 * (δ / 2) ^ T) ≤ δ := by
  intro T η p
  have hT3 : 3 ≤ T := le_numRounds_of_lt_inv_pow hε (k := 2) (by norm_num; linarith)
  have hη_lb : (1 - ε) / (1 + ε) ≤ η / ε := by
    have hpade := pade_le_log_one_add (x := 2 * ε) (by linarith)
    have hsimp : 2 * (2 * ε) / (2 + 2 * ε) = 2 * ε / (1 + ε) := by
      field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
    rw [hsimp] at hpade
    rw [div_le_div_iff₀ (by linarith) hε]
    have hpade' : 2 * ε ≤ Real.log (1 + 2 * ε) * (1 + ε) :=
      (div_le_iff₀ (by linarith)).mp hpade
    dsimp only [η]; nlinarith
  have hd2_pos : 0 < δ / 2 := by positivity
  have hd2_le_one : δ / 2 ≤ 1 := by linarith
  by_cases hT_eq3 : T = 3
  · have hratio : (3 / 5 : ℝ) ≤ η / ε :=
      ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)).trans hη_lb
    have hp1 : 1 ≤ p := by
      dsimp only [p]; rw [hT_eq3]
      have hsq : (9 / 25 : ℝ) ≤ (η / ε) ^ 2 := by nlinarith
      norm_num at hsq ⊢; linarith
    have hterm1 : (δ / 2) ^ p ≤ δ / 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hd2_pos hd2_le_one hp1
    have hterm2 : 2 * (δ / 2) ^ 3 ≤ δ / 4 := by
      have hsq : δ ^ 2 ≤ 1 := by nlinarith
      have hcube : δ ^ 3 ≤ δ := by nlinarith
      nlinarith
    have hmax : max ((δ / 2) ^ p) (2 * (δ / 2) ^ 3) ≤ δ / 2 := max_le hterm1 (by linarith)
    rw [hT_eq3]; norm_num; linarith
  · by_cases hT_eq4 : T = 4
    · have hε8 : ε < 1 / 8 := by
        by_contra hge
        push Not at hge
        have hle3 : T ≤ 3 := by
          dsimp only [T, numRounds]
          apply Nat.ceil_le.mpr
          have h1 : 1 / ε ≤ 8 := (div_le_iff₀ hε).mpr (by linarith)
          calc Real.logb 2 (1 / ε) ≤ Real.logb 2 8 :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
            _ = 3 := by
                have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
                rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        omega
      have hratio : (7 / 9 : ℝ) ≤ η / ε :=
        ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)).trans hη_lb
      have hp2 : 2 ≤ p := by
        dsimp only [p]; rw [hT_eq4]
        have hsq : (49 / 81 : ℝ) ≤ (η / ε) ^ 2 := by nlinarith
        norm_num at hsq ⊢; linarith
      have hterm1 : (δ / 2) ^ p ≤ δ / 4 := by
        have h1 := Real.rpow_le_rpow_of_exponent_ge hd2_pos hd2_le_one hp2
        rw [show (δ / 2) ^ (2 : ℝ) = (δ / 2) ^ (2 : ℕ) from Real.rpow_natCast _ 2] at h1
        nlinarith
      have hterm2 : 2 * (δ / 2) ^ 4 ≤ δ / 8 := by
        have hsq : δ ^ 2 ≤ 1 := by nlinarith
        have h4 : δ ^ 4 ≤ δ := by nlinarith [sq_nonneg δ]
        nlinarith
      have hmax : max ((δ / 2) ^ p) (2 * (δ / 2) ^ 4) ≤ δ / 4 := max_le hterm1 (by linarith)
      rw [hT_eq4]; norm_num; linarith
    · have hT5 : 5 ≤ T := by omega
      have hε16 : ε < 1 / 16 := by
        by_contra hge
        push Not at hge
        have hle4 : T ≤ 4 := by
          dsimp only [T, numRounds]
          apply Nat.ceil_le.mpr
          have h1 : 1 / ε ≤ 16 := (div_le_iff₀ hε).mpr (by linarith)
          calc Real.logb 2 (1 / ε) ≤ Real.logb 2 16 :=
                Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
            _ = 4 := by
                have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
                rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
        omega
      have hratio : (15 / 17 : ℝ) ≤ η / ε :=
        ((div_le_div_iff₀ (by norm_num) (by linarith)).mpr (by linarith)).trans hη_lb
      have hp_ge : (3 / 4 : ℝ) * (T : ℝ) ≤ p := by
        dsimp only [p]
        have hsq : (3 / 4 : ℝ) ≤ (η / ε) ^ 2 := by nlinarith
        have hTR : (0 : ℝ) ≤ T := Nat.cast_nonneg _
        nlinarith
      have h2rpow : (8 / 5 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
        have h4 : (8 / 5 : ℝ) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4
      have h2p_ge : (2 * T : ℝ) ≤ (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) := by
        calc (2 * T : ℝ) ≤ (8 / 5 : ℝ) ^ T := two_mul_le_eight_fifths_pow hT5
          _ ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ T := pow_le_pow_left₀ (by positivity) h2rpow T
          _ = (2 : ℝ) ^ ((3 / 4 : ℝ) * (T : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
      have hterm1 : (δ / 2) ^ p ≤ δ / (2 * (T : ℝ)) := by
        have hp1 : 1 ≤ p := by
          have : (5 : ℝ) ≤ T := Nat.cast_le.mpr hT5
          linarith
        rw [Real.div_rpow (le_of_lt hδ0) (by norm_num), div_eq_mul_inv]
        have hδp : δ ^ p ≤ δ := by
          simpa using Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hp1
        have h2inv : ((2 : ℝ) ^ p)⁻¹ ≤ (2 * (T : ℝ))⁻¹ :=
          inv_anti₀ (by positivity)
            (h2p_ge.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_ge))
        calc δ ^ p * ((2 : ℝ) ^ p)⁻¹ ≤ δ * (2 * (T : ℝ))⁻¹ :=
              mul_le_mul hδp h2inv (by positivity) (le_of_lt hδ0)
          _ = δ / (2 * (T : ℝ)) := by rw [div_eq_mul_inv]
      have hterm2 : 2 * (δ / 2) ^ T ≤ δ / (2 * (T : ℝ)) := by
        have hpow : (δ / 2) ^ T = (δ / 2) * (δ / 2) ^ (T - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ T), pow_succ']
        rw [hpow]
        have hhalf : (δ / 2) ^ (T - 1) ≤ (1 / 2 : ℝ) ^ (T - 1) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have hinv : (1 / 2 : ℝ) ^ (T - 1) ≤ (2 * (T : ℝ))⁻¹ := by
          rw [one_div, inv_pow]
          apply inv_anti₀ (by positivity)
          exact_mod_cast two_mul_le_two_pow_pred hT5
        calc 2 * (δ / 2 * (δ / 2) ^ (T - 1)) = δ * (δ / 2) ^ (T - 1) := by ring
          _ ≤ δ * (1 / 2 : ℝ) ^ (T - 1) := mul_le_mul_of_nonneg_left hhalf (le_of_lt hδ0)
          _ ≤ δ * (2 * (T : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hinv (le_of_lt hδ0)
          _ = δ / (2 * (T : ℝ)) := by rw [div_eq_mul_inv]
      have hmax : max ((δ / 2) ^ p) (2 * (δ / 2) ^ T) ≤ δ / (2 * (T : ℝ)) :=
        max_le hterm1 hterm2
      have hTsub : ((T - 2 : ℕ) : ℝ) + 2 = (T : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 2 ≤ T)
      calc ((T - 2 : ℕ) : ℝ) * max ((δ / 2) ^ p) (2 * (δ / 2) ^ T) + 2 * (2 * (δ / 2) ^ T)
          ≤ ((T - 2 : ℕ) : ℝ) * (δ / (2 * (T : ℝ))) + 2 * (δ / (2 * (T : ℝ))) := by gcongr
        _ = (T : ℝ) * (δ / (2 * (T : ℝ))) := by rw [← add_mul, hTsub]
        _ = δ / 2 := by field_simp [ne_of_gt hTR]
        _ ≤ δ := by linarith

/-- State invariant for Theorem `thm:correctC`: `C(q) ∈ [a, b]`, and if the early-break branch
has triggered then the estimate already lies inside `[C(q) / (1 + 2ε), C(q) * (1 + 2ε)]`. -/
private def ApproxGood (C₀ : ℝ) (q : Ω → ℕ) (ε : ℝ) (st : CostApproxState) : Prop :=
  clumCost C₀ (qReal q) ∈ Set.Icc st.a st.b ∧
  (st.broken = true →
    clumCost C₀ (qReal q) / (1 + 2 * ε) ≤ st.estimate ∧
    st.estimate ≤ clumCost C₀ (qReal q) * (1 + 2 * ε))

/-- **Theorem `thm:correctC`** (`main.tex:668-673`):
For any `C₀ > 0`, any integral share vector `q : Ω → ℕ`, any error parameter `ε > 0`, and any
confidence parameter `δ ∈ (0, 1]`, with probability at least `1 - δ`, the output `Ĉ` of
Algorithm 2 (`costApprox`) satisfies `C(q) / (1 + 2ε) ≤ Ĉ ≤ C(q) * (1 + 2ε)`. -/
theorem costApprox_multiplicative_approx {C₀ ε δ : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (q : Ω → ℕ) :
    1 - δ ≤ ((costApprox C₀ q ε δ).toOuterMeasure
      {cHat | clumCost C₀ (qReal q) / (1 + 2 * ε) ≤ cHat ∧
              cHat ≤ clumCost C₀ (qReal q) * (1 + 2 * ε)}).toReal := by
  set C : ℝ := clumCost C₀ (qReal q)
  set T : ℕ := numRounds ε
  set GoodOut : Set ℝ := {cHat | C / (1 + 2 * ε) ≤ cHat ∧ cHat ≤ C * (1 + 2 * ε)}
  have h12 : 0 < 1 + 2 * ε := by linarith
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀
    ((le_max_left _ _).trans (clumCost_bounds hC₀ (q := qReal q) fun j ↦ Nat.cast_nonneg _).1)
  by_cases hε4 : (1 / 4 : ℝ) ≤ ε
  · -- Case 1: `ε ≥ 1 / 4`. `C ∈ [a, b]` and `b ≤ 2 * a` automatically imply `Ĉ ∈ GoodOut`.
    have hacc := costApprox_accurate_and_contains_cost hC₀ hε hδ0 hδ1 q
    unfold costApprox
    rw [PMF.toOuterMeasure_map_apply]
    refine hacc.trans ?_
    have hsub : {st | TraceAccurate C₀ q ε st} ∩ (costApproxLoop C₀ q ε δ T).support ⊆
        CostApproxState.estimate ⁻¹' GoodOut := by
      intro st ⟨hst_acc, hst_supp⟩
      rcases stateGeomInv_loop hC₀ q T st hst_supp with ⟨ha_lo, _, _, hdiff_le, _, _⟩
      have hba2 : st.b ≤ 2 * st.a := by
        have : min C₀ (qMaxNat q : ℝ) ≤ st.a := min_le_max.trans ha_lo
        linarith
      have haC : st.a ≤ C := hst_acc.1.1
      have hCb : C ≤ st.b := hst_acc.1.2
      simp only [Set.mem_preimage, GoodOut, Set.mem_ofPred_eq, CostApproxState.estimate]
      exact ⟨(div_le_iff₀ h12).mpr (by nlinarith), by nlinarith⟩
    rw [toOuterMeasure_eq_inter_support]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  · -- Case 2: `0 < ε < 1 / 4` (so `T ≥ 3`).
    push Not at hε4
    have hT3 : 3 ≤ T := le_numRounds_of_lt_inv_pow hε (k := 2) (by norm_num; linarith)
    have hT1 : 1 ≤ T := by omega
    set η : ℝ := Real.log (1 + 2 * ε) - ε
    have hη_pos : 0 < η := by
      have hpade := pade_le_log_one_add (x := 2 * ε) (by linarith)
      have hsimp : 2 * (2 * ε) / (2 + 2 * ε) = 2 * ε / (1 + ε) := by
        field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]
      rw [hsimp] at hpade
      have hlt : ε < 2 * ε / (1 + ε) := (lt_div_iff₀ (by linarith)).mpr (by nlinarith)
      linarith
    set p : ℝ := (T : ℝ) * (η / ε) ^ 2
    set earlyErr : ℝ := max ((δ / 2) ^ p) (2 * (δ / 2) ^ T)
    set lateErr : ℝ := 2 * (δ / 2) ^ T
    have hstep_err : ∀ r : ℕ,
        ((costApproxLoop C₀ q ε δ r).toOuterMeasure {st | ApproxGood C₀ q ε st}ᶜ).toReal ≤
          ((min r (T - 2) : ℕ) : ℝ) * earlyErr + ((r - min r (T - 2) : ℕ) : ℝ) * lateErr := by
      intro r
      induction r with
      | zero =>
        simp only [costApproxLoop, PMF.toOuterMeasure_pure_apply, Nat.zero_min, Nat.cast_zero,
          zero_mul, Nat.sub_zero, add_zero]
        have hinit : ApproxGood C₀ q ε (costApproxInit C₀ q) :=
          ⟨init_mem_Icc hC₀ q, by simp [costApproxInit]⟩
        simp [hinit]
      | succ r ih =>
        rw [costApproxLoop]
        set err_r : ℝ := if r < T - 2 then earlyErr else lateErr
        have herr_nonneg : 0 ≤ err_r := by
          dsimp only [err_r]
          split_ifs
          · exact le_trans (by positivity) (le_max_right _ _)
          · positivity
        have hbind := toOuterMeasure_bind_failure_toReal_le
          (costApproxLoop C₀ q ε δ r) (costApproxStep C₀ q ε δ)
          {st | ApproxGood C₀ q ε st} {st | ApproxGood C₀ q ε st}ᶜ
          (error := err_r) herr_nonneg ?_
        · have hsum_eq :
              ((min r (T - 2) : ℕ) : ℝ) * earlyErr + ((r - min r (T - 2) : ℕ) : ℝ) * lateErr +
                err_r =
                ((min (r + 1) (T - 2) : ℕ) : ℝ) * earlyErr +
                  ((r + 1 - min (r + 1) (T - 2) : ℕ) : ℝ) * lateErr := by
            dsimp only [err_r]
            by_cases hr : r < T - 2
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h), Nat.min_eq_left (by omega),
                Nat.min_eq_left (by omega), Nat.sub_self, Nat.sub_self, Nat.cast_zero, zero_mul,
                add_zero, add_zero, Nat.cast_add, Nat.cast_one]
              ring
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr), Nat.min_eq_right (by omega),
                Nat.min_eq_right (by omega), show r + 1 - (T - 2) = (r - (T - 2)) + 1 by omega,
                Nat.cast_add, Nat.cast_one]
              ring
          linarith
        · intro st hsupp hgood
          rcases stateGeomInv_loop hC₀ q r st hsupp with
            ⟨ha_lo, hab, hb_hi, _, _, hlen_disj⟩
          unfold costApproxStep
          by_cases hdone : st.broken = true ∨ st.b / st.a ≤ Real.exp ε
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdone h), PMF.toOuterMeasure_pure_apply]
            have hnot : st ∉ ({s | ApproxGood C₀ q ε s}ᶜ : Set CostApproxState) := by
              simpa using hgood
            simp only [hnot, ↓reduceIte, ENNReal.toReal_zero]
            exact herr_nonneg
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdone), PMF.toOuterMeasure_map_apply]
            set cHat : ℝ := (st.a + st.b) / 2
            have hcHat_def : cHat = (st.a + st.b) / 2 := rfl
            have ha_pos : 0 < st.a := lt_of_lt_of_le (lt_of_lt_of_le hC₀ (le_max_left _ _)) ha_lo
            have hlen_r : st.b - st.a ≤ min C₀ (qMaxNat q : ℝ) / (2 : ℝ) ^ r := by
              rcases hlen_disj with hbr | hrat | hl
              · exact absurd hbr (not_or.mp hdone).1
              · exact absurd hrat (not_or.mp hdone).2
              · exact hl
            have hab_lt : st.a < st.b := by
              have h1 : (1 : ℝ) < Real.exp ε := Real.one_lt_exp_iff.mpr hε
              have := (lt_div_iff₀ ha_pos).mp (h1.trans (lt_of_not_ge (not_or.mp hdone).2))
              linarith
            have hqmax_le_a : (qMaxNat q : ℝ) ≤ st.a := (le_max_right _ _).trans ha_lo
            have hcHat_gt_qmax : maxShares (qReal q) < cHat := by
              rw [← qMaxNat_cast_eq_maxShares]; linarith
            have hcHat_lo : (qMaxNat q : ℝ) ≤ cHat := by linarith
            have hcHat_hi : cHat ≤ C₀ + (qMaxNat q : ℝ) := by linarith
            have hcase_in : cHat ∈ GoodOut →
                ((approxU2 C₀ q ε δ cHat).toOuterMeasure
                  (costApproxNext C₀ ε q st ⁻¹' {s | ApproxGood C₀ q ε s}ᶜ)).toReal ≤ lateErr := by
              intro hcHat_good
              have hsub : costApproxNext C₀ ε q st ⁻¹' {s | ApproxGood C₀ q ε s}ᶜ ⊆
                  {u2Hat | ε < |u2Hat - u2 q cHat|} := by
                intro u2Hat hu2
                by_contra hle
                have hle' : |u2Hat - u2 q cHat| ≤ ε := le_of_not_gt hle
                have hU_eq := u1_add_u2_eq_clumUtility q cHat
                apply hu2
                unfold costApproxNext; dsimp only
                split_ifs with h1 h2
                · refine ⟨⟨hgood.1.1, ?_⟩, by simp⟩
                  have hU_gt : Real.log C₀ < clumUtility (qReal q) cHat := by
                    have := (abs_le.mp hle').2; linarith
                  exact le_of_lt ((clumCost_lt_iff hC₀ hcHat_gt_qmax).mpr hU_gt)
                · refine ⟨⟨?_, hgood.1.2⟩, by simp⟩
                  have hU_le : clumUtility (qReal q) cHat ≤ Real.log C₀ := by
                    have := (abs_le.mp hle').1; linarith
                  exact (le_clumCost_iff hC₀ hcHat_gt_qmax).mpr hU_le
                · exact ⟨hgood.1, fun _ ↦ hcHat_good⟩
              exact (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                (MeasureTheory.measure_mono hsub)).trans
                (approxU2_abs_gt_le hC₀ hε hδ0 hδ1 hT1 q hcHat_lo hcHat_hi)
            by_cases hr : r < T - 2
            · rw [show err_r = earlyErr from ite_eq_left_iff.mpr fun h ↦ absurd hr h]
              by_cases hcHat_good : cHat ∈ GoodOut
              · exact (hcase_in hcHat_good).trans (le_max_right _ _)
              · have hU_C : clumUtility (qReal q) C = Real.log C₀ := clumUtility_clumCost hC₀ _
                have hU_eq := u1_add_u2_eq_clumUtility q cHat
                have hC_gt_qmax : maxShares (qReal q) < C := maxShares_lt_clumCost hC₀ _
                rcases not_and_or.mp hcHat_good with hlo_fail | hhi_fail
                · have hlo_lt : cHat < C / (1 + 2 * ε) := lt_of_not_ge hlo_fail
                  have hcHat_pos : 0 < cHat := by linarith
                  have hratio_gt : 1 + 2 * ε < C / cHat :=
                    (lt_div_iff₀ hcHat_pos).mpr (by linarith [(lt_div_iff₀ h12).mp hlo_lt])
                  have hlog_gt : Real.log (1 + 2 * ε) < -Real.log (cHat / C) := by
                    rw [← Real.log_inv, inv_div]
                    exact Real.log_lt_log h12 hratio_gt
                  have hcHat_lt_C : cHat < C := hlo_lt.trans (div_lt_self hC_pos (by linarith))
                  have hU_lt : clumUtility (qReal q) cHat < Real.log C₀ - Real.log (1 + 2 * ε) := by
                    have hU_lt' : clumUtility (qReal q) cHat < clumUtility (qReal q) C :=
                      clumUtility_strictMonoOn (qReal q) hcHat_gt_qmax hC_gt_qmax hcHat_lt_C
                    have habs := abs_log_div_le_abs_clumUtility_sub hcHat_gt_qmax hC_gt_qmax
                    have hlog_neg : Real.log (cHat / C) < 0 :=
                      Real.log_neg (div_pos hcHat_pos hC_pos) ((div_lt_one hC_pos).mpr hcHat_lt_C)
                    rw [abs_of_neg hlog_neg, abs_of_neg (sub_neg.mpr hU_lt'), hU_C] at habs
                    linarith
                  have hsub : costApproxNext C₀ ε q st ⁻¹' {s | ApproxGood C₀ q ε s}ᶜ ⊆
                      {u2Hat | u2 q cHat + η ≤ u2Hat} := by
                    intro u2Hat hu2
                    by_contra hlt
                    have hlt' : u2Hat < u2 q cHat + η := lt_of_not_ge hlt
                    apply hu2
                    have huHat_lt : u1 q cHat + u2Hat < Real.log C₀ - ε := by
                      dsimp only [η] at hlt'; linarith
                    unfold costApproxNext; dsimp only
                    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
                      ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_lt huHat_lt) h)]
                    exact ⟨⟨le_of_lt hcHat_lt_C, hgood.1.2⟩, by simp⟩
                  have htail := approxU2_one_sided_tail hC₀ hε hδ0 hδ1 hT1 (le_of_lt hη_pos) q
                    hcHat_lo hcHat_hi false
                  simp only [Bool.false_eq_true, ↓reduceIte] at htail
                  exact ((ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                    (MeasureTheory.measure_mono hsub)).trans htail).trans (le_max_left _ _)
                · have hhi_lt : C * (1 + 2 * ε) < cHat := lt_of_not_ge hhi_fail
                  have hratio_gt : 1 + 2 * ε < cHat / C := (lt_div_iff₀ hC_pos).mpr (by linarith)
                  have hlog_gt : Real.log (1 + 2 * ε) < Real.log (cHat / C) :=
                    Real.log_lt_log h12 hratio_gt
                  have hC_lt_cHat : C < cHat := by nlinarith
                  have hU_gt : Real.log C₀ + Real.log (1 + 2 * ε) < clumUtility (qReal q) cHat := by
                    have hU_gt' : clumUtility (qReal q) C < clumUtility (qReal q) cHat :=
                      clumUtility_strictMonoOn (qReal q) hC_gt_qmax hcHat_gt_qmax hC_lt_cHat
                    have habs := abs_log_div_le_abs_clumUtility_sub hcHat_gt_qmax hC_gt_qmax
                    have hlog_pos : 0 < Real.log (cHat / C) :=
                      Real.log_pos ((one_lt_div hC_pos).mpr hC_lt_cHat)
                    rw [abs_of_pos hlog_pos, abs_of_pos (sub_pos.mpr hU_gt'), hU_C] at habs
                    linarith
                  have hsub : costApproxNext C₀ ε q st ⁻¹' {s | ApproxGood C₀ q ε s}ᶜ ⊆
                      {u2Hat | u2Hat ≤ u2 q cHat - η} := by
                    intro u2Hat hu2
                    by_contra hgt
                    have hgt' : u2 q cHat - η < u2Hat := lt_of_not_ge hgt
                    apply hu2
                    have huHat_gt : Real.log C₀ + ε < u1 q cHat + u2Hat := by
                      dsimp only [η] at hgt'; linarith
                    unfold costApproxNext; dsimp only
                    rw [ite_eq_left_iff.mpr (fun h ↦ absurd huHat_gt h)]
                    exact ⟨⟨hgood.1.1, le_of_lt hC_lt_cHat⟩, by simp⟩
                  have htail := approxU2_one_sided_tail hC₀ hε hδ0 hδ1 hT1 (le_of_lt hη_pos) q
                    hcHat_lo hcHat_hi true
                  simp only [↓reduceIte] at htail
                  exact ((ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
                    (MeasureTheory.measure_mono hsub)).trans htail).trans (le_max_left _ _)
            · rw [show err_r = lateErr from ite_eq_right_iff.mpr fun h ↦ absurd h hr]
              have hcHat_good : cHat ∈ GoodOut := by
                have hmin_le_a : min C₀ (qMaxNat q : ℝ) ≤ st.a := min_le_max.trans ha_lo
                have hpow_le : ((2 : ℝ) ^ (r + 1))⁻¹ ≤ 2 * ε := by
                  have h2le : (2 : ℝ) ^ (T - 1) ≤ (2 : ℝ) ^ (r + 1) :=
                    pow_le_pow_right₀ (by norm_num) (by omega)
                  have hinv := inv_anti₀ (show (0 : ℝ) < (2 : ℝ) ^ (T - 1) by positivity) h2le
                  have hT_eq : ((2 : ℝ) ^ (T - 1))⁻¹ = 2 * ((2 : ℝ) ^ T)⁻¹ := by
                    have hmul : (2 : ℝ) ^ T = 2 * (2 : ℝ) ^ (T - 1) := by
                      conv_lhs => rw [← Nat.sub_add_cancel hT1, pow_succ']
                    rw [hmul, mul_inv]; ring
                  rw [hT_eq] at hinv
                  linarith [two_pow_inv_numRounds_le hε]
                have hhalf_diff : (st.b - st.a) / 2 ≤ 2 * ε * st.a := by
                  calc (st.b - st.a) / 2
                      ≤ (min C₀ (qMaxNat q : ℝ) / (2 : ℝ) ^ r) / 2 := by linarith
                    _ = min C₀ (qMaxNat q : ℝ) * ((2 : ℝ) ^ (r + 1))⁻¹ := by
                        rw [pow_succ]; field_simp
                    _ ≤ st.a * (2 * ε) :=
                        mul_le_mul hmin_le_a hpow_le (by positivity) (le_of_lt ha_pos)
                    _ = 2 * ε * st.a := mul_comm _ _
                have haC : st.a ≤ C := hgood.1.1
                have hCb : C ≤ st.b := hgood.1.2
                have ha_le_cHat : st.a ≤ cHat := by linarith
                simp only [GoodOut, Set.mem_ofPred_eq]
                exact ⟨(div_le_iff₀ h12).mpr (by nlinarith), by nlinarith⟩
              exact hcase_in hcHat_good
    have hfailT := hstep_err T
    rw [Nat.min_eq_right (by omega : T - 2 ≤ T), show T - (T - 2) = 2 by omega] at hfailT
    have hle_δ : ((T - 2 : ℕ) : ℝ) * earlyErr + ((2 : ℕ) : ℝ) * lateErr ≤ δ := by
      simpa only [Nat.cast_ofNat] using total_failure_bound_small_eps hε hε4 hδ0 hδ1
    have hgood_prob : 1 - δ ≤ ((costApproxLoop C₀ q ε δ T).toOuterMeasure
        {st | ApproxGood C₀ q ε st}).toReal := by
      have hcomp := toOuterMeasure_toReal_add_compl
        (costApproxLoop C₀ q ε δ T) {st | ApproxGood C₀ q ε st}
      linarith
    unfold costApprox
    rw [PMF.toOuterMeasure_map_apply]
    refine hgood_prob.trans ?_
    have hsub : {st | ApproxGood C₀ q ε st} ∩ (costApproxLoop C₀ q ε δ T).support ⊆
        CostApproxState.estimate ⁻¹' GoodOut := by
      intro st ⟨hst_good, hst_supp⟩
      rcases (costApprox_terminates_in_T_rounds hC₀ hε q hst_supp).2 with hbr | hrat
      · exact hst_good.2 hbr
      · rcases stateGeomInv_loop hC₀ q T st hst_supp with ⟨ha_lo, _, _, hdiff_le, _, _⟩
        have ha_pos : 0 < st.a := lt_of_lt_of_le (lt_of_lt_of_le hC₀ (le_max_left _ _)) ha_lo
        have hba2 : st.b ≤ 2 * st.a := by
          have : min C₀ (qMaxNat q : ℝ) ≤ st.a := min_le_max.trans ha_lo
          linarith
        exact midpoint_approx_of_ratio_le_exp ha_pos hε hst_good.1.1 hst_good.1.2 hba2 hrat
    rw [toOuterMeasure_eq_inter_support]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)

end TheoremCorrectC

end Papers.arxiv_2510_12952
