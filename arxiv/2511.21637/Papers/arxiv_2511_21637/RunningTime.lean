module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Arctic Auctions, Linear
   Fisher Markets, and Rational Convex Programs", arXiv:2511.21637,
   https://arxiv.org/abs/2511.21637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21637.PostThreshold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Running Time Analysis of Algorithm 1 (Section 5, Theorem 4)

Completes the running-time proof of **Theorem 4** (`thm.time`) from Section 5 of Vazirani
(arXiv:2511.21637) by combining:

* geometric potential decay across Type I and Type III phases (Lemmas 6 and 8),
* the `≤ n` bound on Type II phases (Lemma 7), and
* exact post-threshold lexicographic termination (`exists_post_threshold_tail`).

Proves:
* `alg_running_time_int`: general integer-input bound `O(n * max n m² * (log n + log m + m log U
  + log M))` phases (and `≤ K * m` iterations, hence `≤ n * m * K` max-flows).
* `alg_running_time_int_of_le`: `m ≤ n` specialization yielding `O(n³ (log n + n log U + log M))`
  phases and `O(n⁵ (log n + n log U + log M))` max-flows, matching `main.tex:1152-1266`.
* `alg_running_time_rat` and `alg_running_time_rat_of_le`: rational-input bounds in terms of
  total binary input bit-size `L = M.inputBitSize` via denominator clearing and scaling
  invariance.

## Main results

* `Papers.«arxiv-2511.21637».alg_running_time_int` (Theorem 4, general `n, m`)
* `Papers.«arxiv-2511.21637».alg_running_time_int_of_le` (Theorem 4, `m ≤ n`)
* `Papers.«arxiv-2511.21637».alg_running_time_rat` (Theorem 4, rational inputs)
* `Papers.«arxiv-2511.21637».alg_running_time_rat_of_le` (Theorem 4, rational inputs, `m ≤ n`)
-/

public section

namespace Papers.arxiv_2511_21637

open Cslib.GameTheory.Market Cslib.WeightedCut Finset

section TheoremTime

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Helper: execute at most `N` phases from `(st, f)`, stopping early if `potential = 0` is hit,
and otherwise executing exactly `N` phases. -/
private theorem exists_prefix_phases [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G} :
    ∀ (N : ℕ) (st : AlgState M) (f : G → B → ℝ),
      IsBalancedFlow st.p st.capB st.edge f →
      ∃ (K : ℕ) (sts : Fin (K + 1) → AlgState M) (fs : Fin (K + 1) → G → B → ℝ)
        (kinds : Fin K → PhaseType),
        K ≤ N ∧ sts 0 = st ∧ fs 0 = f ∧
        (∀ t : Fin K, Nonempty (PhaseStep (sts t.castSucc) (sts t.succ) (fs t.castSucc)
          (fs t.succ) (kinds t))) ∧
        IsBalancedFlow (sts ⟨K, Nat.lt_succ_self K⟩).p (sts ⟨K, Nat.lt_succ_self K⟩).capB
          (sts ⟨K, Nat.lt_succ_self K⟩).edge (fs ⟨K, Nat.lt_succ_self K⟩) ∧
        (potential (sts ⟨K, Nat.lt_succ_self K⟩).capB
          (fs ⟨K, Nat.lt_succ_self K⟩) = 0 ∨ K = N) := by
  intro N
  induction N with
  | zero =>
    intro st f hf
    exact ⟨0, fun _ => st, fun _ => f, Fin.elim0, le_rfl, rfl, rfl, fun t => Fin.elim0 t, hf,
      Or.inr rfl⟩
  | succ N ih =>
    intro st f hf
    by_cases hpot0 : potential st.capB f = 0
    · exact ⟨0, fun _ => st, fun _ => f, Fin.elim0, Nat.zero_le _, rfl, rfl, fun t => Fin.elim0 t,
        hf, Or.inl hpot0⟩
    · have hpos : 0 < potential st.capB f :=
        lt_of_le_of_ne (by rw [potential_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Ne.symm hpot0)
      obtain ⟨st₁, f₁, kind₁, ⟨hstep⟩⟩ := exists_phaseStep st hf hpos
      obtain ⟨K, sts, fs, kinds, hKN, hs0, hf0, hsteps, hendBal, hend⟩ :=
        ih st₁ f₁ hstep.fEnd_bal
      let sts' : Fin (K + 2) → AlgState M := Fin.cons (α := fun _ => AlgState M) st sts
      let fs' : Fin (K + 2) → G → B → ℝ := Fin.cons (α := fun _ => G → B → ℝ) f fs
      let kinds' : Fin (K + 1) → PhaseType := Fin.cons (α := fun _ => PhaseType) kind₁ kinds
      have hlast_s : sts' ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ =
          sts ⟨K, Nat.lt_succ_self K⟩ := by
        change Fin.cons (α := fun _ => AlgState M) st sts (Fin.succ ⟨K, Nat.lt_succ_self K⟩) = _
        exact Fin.cons_succ (α := fun _ => AlgState M) st sts ⟨K, Nat.lt_succ_self K⟩
      have hlast_f : fs' ⟨K + 1, Nat.lt_succ_self (K + 1)⟩ =
          fs ⟨K, Nat.lt_succ_self K⟩ := by
        change Fin.cons (α := fun _ => G → B → ℝ) f fs (Fin.succ ⟨K, Nat.lt_succ_self K⟩) = _
        exact Fin.cons_succ (α := fun _ => G → B → ℝ) f fs ⟨K, Nat.lt_succ_self K⟩
      refine ⟨K + 1, sts', fs', kinds',
        Nat.succ_le_succ hKN, rfl, rfl, fun t => ?_, ?_, ?_⟩
      · refine Fin.cases ?_ (fun t' => ?_) t
        · have hcs : sts' (0 : Fin (K + 1)).castSucc = st := rfl
          have hsc : sts' (0 : Fin (K + 1)).succ = st₁ := by
            simpa only [sts', Fin.cons_succ] using hs0
          have hfcs : fs' (0 : Fin (K + 1)).castSucc = f := rfl
          have hfsc : fs' (0 : Fin (K + 1)).succ = f₁ := by
            simpa only [fs', Fin.cons_succ] using hf0
          rw [hcs, hsc, hfcs, hfsc]
          exact ⟨hstep⟩
        · have hcs : sts' t'.succ.castSucc = sts t'.castSucc := by
            change Fin.cons (α := fun _ => AlgState M) st sts (Fin.succ t'.castSucc) = _
            exact Fin.cons_succ (α := fun _ => AlgState M) st sts t'.castSucc
          have hsc : sts' t'.succ.succ = sts t'.succ :=
            Fin.cons_succ (α := fun _ => AlgState M) st sts t'.succ
          have hfcs : fs' t'.succ.castSucc = fs t'.castSucc := by
            change Fin.cons (α := fun _ => G → B → ℝ) f fs (Fin.succ t'.castSucc) = _
            exact Fin.cons_succ (α := fun _ => G → B → ℝ) f fs t'.castSucc
          have hfsc : fs' t'.succ.succ = fs t'.succ :=
            Fin.cons_succ (α := fun _ => G → B → ℝ) f fs t'.succ
          have hkc : kinds' t'.succ = kinds t' :=
            Fin.cons_succ (α := fun _ => PhaseType) kind₁ kinds t'
          rw [hcs, hsc, hfcs, hfsc, hkc]
          exact hsteps t'
      · rw [hlast_s, hlast_f]; exact hendBal
      · rcases hend with h0 | rfl
        · left; rw [hlast_s, hlast_f]; exact h0
        · right; rfl

/-- Helper: geometric potential decay across any prefix of `K` phases, multiplying `Φ` by
`(1 - 1 / A)` at every Type I or Type III phase (where `A = 4 * n * max n m²`). -/
private theorem prefix_potential_decay [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {K : ℕ} (sts : Fin (K + 1) → AlgState M) (fs : Fin (K + 1) → G → B → ℝ)
    (kinds : Fin K → PhaseType)
    (hsteps : ∀ t : Fin K, PhaseStep (sts t.castSucc) (sts t.succ) (fs t.castSucc) (fs t.succ)
      (kinds t)) :
    let A : ℝ := 4 * (Fintype.card B : ℝ) * max (Fintype.card B : ℝ) ((Fintype.card G : ℝ) ^ 2)
    let cI_III : ℕ := (Finset.univ.filter fun t : Fin K => kinds t ≠ .typeII).card
    potential (sts ⟨K, Nat.lt_succ_self K⟩).capB (fs ⟨K, Nat.lt_succ_self K⟩) ≤
      potential (sts 0).capB (fs 0) * (1 - 1 / A) ^ cI_III := by
  intro A cI_III
  have hstep_drop : ∀ t : Fin K,
      potential (sts t.succ).capB (fs t.succ) ≤
        potential (sts t.castSucc).capB (fs t.castSucc) *
          (if kinds t ≠ .typeII then (1 - 1 / A) else 1) := by
    intro t
    have hst := hsteps t
    cases hk : kinds t with
    | typeI =>
      rw [hk] at hst; simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
      exact typeI_phase_potential_drop hst
    | typeII =>
      simp only [ne_eq, not_true_eq_false, ite_false, mul_one]; exact hst.pot_mono
    | typeIII =>
      rw [hk] at hst; simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
      have h3 := typeIII_phase_potential_drop hst
      have hm_pos : (0 : ℝ) < (Fintype.card G : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hst.iters_pos.trans hst.iters_le_goods))
      have hn_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by
        by_contra hle; push Not at hle
        have h0 : (Fintype.card B : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
        have hB0 : Fintype.card B = 0 := Nat.cast_eq_zero.mp h0
        have hE : IsEmpty B := Fintype.card_eq_zero_iff.mp hB0
        have : potential (sts t.castSucc).capB (fs t.castSucc) = 0 := by
          rw [potential_eq_sum]; simp
        linarith [hst.pot₀_pos]
      have hleA : 4 * (Fintype.card B : ℝ) * (Fintype.card G : ℝ) ^ 2 ≤ A := by
        dsimp only [A]
        have := le_max_right (Fintype.card B : ℝ) ((Fintype.card G : ℝ) ^ 2)
        nlinarith
      have hdiv : 1 / A ≤ 1 / (4 * (Fintype.card B : ℝ) * (Fintype.card G : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hleA
      nlinarith [hst.pot₀_pos]
  have h1sub_nn : ∀ t : Fin K, kinds t ≠ .typeII → 0 ≤ 1 - 1 / A := by
    intro t _
    have hst := hsteps t
    have hm_ge1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) :=
      Nat.one_le_cast.mpr (hst.iters_pos.trans hst.iters_le_goods)
    have hn_ge1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by
      have hBpos : 0 < Fintype.card B := by
        by_contra h0; push Not at h0
        have hE : IsEmpty B := Fintype.card_eq_zero_iff.mp (by omega)
        have : potential (sts t.castSucc).capB (fs t.castSucc) = 0 := by
          rw [potential_eq_sum]; simp
        linarith [hst.pot₀_pos]
      exact Nat.one_le_cast.mpr hBpos
    have hA_ge1 : 1 ≤ A := by
      dsimp only [A]
      have : 1 ≤ max (Fintype.card B : ℝ) ((Fintype.card G : ℝ) ^ 2) :=
        hn_ge1.trans (le_max_left _ _)
      nlinarith
    have : 1 / A ≤ 1 := div_le_one_of_le₀ hA_ge1 (by linarith)
    linarith
  have hind : ∀ r : ℕ, ∀ (hr : r ≤ K),
      potential (sts ⟨r, Nat.lt_succ_of_le hr⟩).capB (fs ⟨r, Nat.lt_succ_of_le hr⟩) ≤
        potential (sts 0).capB (fs 0) *
          (1 - 1 / A) ^ (Finset.univ.filter fun t : Fin K => t.1 < r ∧ kinds t ≠ .typeII).card := by
    intro r
    induction r with
    | zero =>
      intro _
      have hempty : (Finset.univ.filter fun t : Fin K => t.1 < 0 ∧ kinds t ≠ .typeII) = ∅ := by
        ext t; simp
      rw [hempty, Finset.card_empty, pow_zero, mul_one]; exact le_rfl
    | succ r ih =>
      intro hr
      let t₀ : Fin K := ⟨r, hr⟩
      have hih := ih (Nat.le_of_lt hr)
      have hdrop := hstep_drop t₀
      have hfilt : (Finset.univ.filter fun t : Fin K => t.1 < r + 1 ∧ kinds t ≠ .typeII).card =
          (Finset.univ.filter fun t : Fin K => t.1 < r ∧ kinds t ≠ .typeII).card +
            (if kinds t₀ ≠ .typeII then 1 else 0) := by
        split_ifs with hne
        · have heq : (Finset.univ.filter fun t : Fin K => t.1 < r + 1 ∧ kinds t ≠ .typeII) =
              insert t₀ (Finset.univ.filter fun t : Fin K => t.1 < r ∧ kinds t ≠ .typeII) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, t₀]
            constructor
            · rintro ⟨hlt', hk⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
              · exact Or.inr ⟨h, hk⟩
              · exact Or.inl h
            · rintro (rfl | ⟨h, hk⟩)
              · exact ⟨Nat.lt_succ_self _, hne⟩
              · exact ⟨Nat.lt_succ_of_lt h, hk⟩
          rw [heq, Finset.card_insert_of_notMem (by simp [t₀])]
        · rw [add_zero]; congr 1; ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt', hk⟩
            refine ⟨?_, hk⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt' with h | h
            · exact h
            · exfalso; exact hne (by have : t = t₀ := Fin.ext h; rwa [← this])
          · rintro ⟨h, hk⟩; exact ⟨Nat.lt_succ_of_lt h, hk⟩
      rw [hfilt]
      change potential (sts t₀.succ).capB (fs t₀.succ) ≤ _
      have hcast : sts ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ = sts t₀.castSucc := rfl
      have hcastf : fs ⟨r, Nat.lt_succ_of_le (Nat.le_of_lt hr)⟩ = fs t₀.castSucc := rfl
      rw [hcast, hcastf] at hih
      split_ifs at hdrop ⊢ with hne
      · rw [pow_succ]
        calc potential (sts t₀.succ).capB (fs t₀.succ)
            ≤ potential (sts t₀.castSucc).capB (fs t₀.castSucc) * (1 - 1 / A) := hdrop
          _ ≤ (potential (sts 0).capB (fs 0) * (1 - 1 / A) ^ _) * (1 - 1 / A) :=
              mul_le_mul_of_nonneg_right hih (h1sub_nn t₀ hne)
          _ = _ := by ring
      · rw [add_zero]; linarith
  have hfull := hind K le_rfl
  have heq : (Finset.univ.filter fun t : Fin K => t.1 < K ∧ kinds t ≠ .typeII) =
      (Finset.univ.filter fun t : Fin K => kinds t ≠ .typeII) := by ext t; simp
  rwa [heq] at hfull

/-- Helper: concatenate two compatible phase sequences into a single `AlgRun`. -/
private noncomputable def concatRuns [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    {hnd : M.IsNonDegenerate} {hB : Nonempty B} {hG : Nonempty G}
    {K₁ K₂ : ℕ}
    (sts₁ : Fin (K₁ + 1) → AlgState M) (fs₁ : Fin (K₁ + 1) → G → B → ℝ)
    (kinds₁ : Fin K₁ → PhaseType)
    (hs₁0 : sts₁ 0 = initState hnd hB hG)
    (hbal₁0 : IsBalancedFlow (sts₁ 0).p (sts₁ 0).capB (sts₁ 0).edge (fs₁ 0))
    (hsteps₁ : ∀ t : Fin K₁, Nonempty (PhaseStep (sts₁ t.castSucc) (sts₁ t.succ)
      (fs₁ t.castSucc) (fs₁ t.succ) (kinds₁ t)))
    (sts₂ : Fin (K₂ + 1) → AlgState M) (fs₂ : Fin (K₂ + 1) → G → B → ℝ)
    (kinds₂ : Fin K₂ → PhaseType)
    (hjoin_s : sts₂ 0 = sts₁ ⟨K₁, Nat.lt_succ_self K₁⟩)
    (hjoin_f : fs₂ 0 = fs₁ ⟨K₁, Nat.lt_succ_self K₁⟩)
    (hsteps₂ : ∀ t : Fin K₂, Nonempty (PhaseStep (sts₂ t.castSucc) (sts₂ t.succ)
      (fs₂ t.castSucc) (fs₂ t.succ) (kinds₂ t)))
    (hendBal : IsBalancedFlow (sts₂ ⟨K₂, Nat.lt_succ_self K₂⟩).p
      (sts₂ ⟨K₂, Nat.lt_succ_self K₂⟩).capB (sts₂ ⟨K₂, Nat.lt_succ_self K₂⟩).edge
      (fs₂ ⟨K₂, Nat.lt_succ_self K₂⟩))
    (hendPot : potential (sts₂ ⟨K₂, Nat.lt_succ_self K₂⟩).capB
      (fs₂ ⟨K₂, Nat.lt_succ_self K₂⟩) = 0) :
    AlgRun hnd hB hG (K₁ + K₂) :=
  let sts : Fin (K₁ + K₂ + 1) → AlgState M := fun t =>
    if h : t.1 ≤ K₁ then sts₁ ⟨t.1, Nat.lt_succ_of_le h⟩
    else sts₂ ⟨t.1 - K₁, by omega⟩
  let fs : Fin (K₁ + K₂ + 1) → G → B → ℝ := fun t =>
    if h : t.1 ≤ K₁ then fs₁ ⟨t.1, Nat.lt_succ_of_le h⟩
    else fs₂ ⟨t.1 - K₁, by omega⟩
  let kinds : Fin (K₁ + K₂) → PhaseType := fun t =>
    if h : t.1 < K₁ then kinds₁ ⟨t.1, h⟩
    else kinds₂ ⟨t.1 - K₁, by omega⟩
  have hlast_s : sts ⟨K₁ + K₂, Nat.lt_succ_self (K₁ + K₂)⟩ = sts₂ ⟨K₂, Nat.lt_succ_self K₂⟩ := by
    dsimp only [sts]
    by_cases hK2 : K₂ = 0
    · subst hK2
      simp only [add_zero, le_rfl, dite_true]
      exact hjoin_s.symm
    · have hnot : ¬ K₁ + K₂ ≤ K₁ := by omega
      simp only [hnot, dite_false]
      congr 1; apply Fin.ext; dsimp only; omega
  have hlast_f : fs ⟨K₁ + K₂, Nat.lt_succ_self (K₁ + K₂)⟩ = fs₂ ⟨K₂, Nat.lt_succ_self K₂⟩ := by
    dsimp only [fs]
    by_cases hK2 : K₂ = 0
    · subst hK2
      simp only [add_zero, le_rfl, dite_true]
      exact hjoin_f.symm
    · have hnot : ¬ K₁ + K₂ ≤ K₁ := by omega
      simp only [hnot, dite_false]
      congr 1; apply Fin.ext; dsimp only; omega
  { sts := sts
    fs := fs
    kinds := kinds
    start_eq := by dsimp only [sts]; simp [hs₁0]
    start_bal := by dsimp only [sts, fs]; simpa using hbal₁0
    steps := fun t => by
      by_cases h : t.1 < K₁
      · have hle : t.1 ≤ K₁ := Nat.le_of_lt h
        have hsucc : t.1 + 1 ≤ K₁ := h
        have h1 : sts t.castSucc = sts₁ (⟨t.1, h⟩ : Fin K₁).castSucc := by
          dsimp only [sts]; simp only [Fin.val_castSucc, hle, dite_true]; rfl
        have h2 : sts t.succ = sts₁ (⟨t.1, h⟩ : Fin K₁).succ := by
          dsimp only [sts]; simp only [Fin.val_succ, hsucc, dite_true]; rfl
        have hf1 : fs t.castSucc = fs₁ (⟨t.1, h⟩ : Fin K₁).castSucc := by
          dsimp only [fs]; simp only [Fin.val_castSucc, hle, dite_true]; rfl
        have hf2 : fs t.succ = fs₁ (⟨t.1, h⟩ : Fin K₁).succ := by
          dsimp only [fs]; simp only [Fin.val_succ, hsucc, dite_true]; rfl
        have hk : kinds t = kinds₁ ⟨t.1, h⟩ := by
          dsimp only [kinds]; simp only [h, dite_true]
        rw [h1, h2, hf1, hf2, hk]
        exact Classical.choice (hsteps₁ ⟨t.1, h⟩)
      · have hlt2 : t.1 - K₁ < K₂ := by omega
        let t₂ : Fin K₂ := ⟨t.1 - K₁, hlt2⟩
        have h1 : sts t.castSucc = sts₂ t₂.castSucc := by
          dsimp only [sts]
          simp only [Fin.val_castSucc]
          by_cases heq : t.1 = K₁
          · have hle : t.1 ≤ K₁ := le_of_eq heq
            simp only [hle, dite_true]
            have hidx1 : (⟨t.1, Nat.lt_succ_of_le hle⟩ : Fin (K₁ + 1)) =
                ⟨K₁, Nat.lt_succ_self K₁⟩ := Fin.ext heq
            have hidx2 : t₂.castSucc = 0 := Fin.ext (by simp [t₂]; omega)
            rw [hidx1, hidx2, hjoin_s]
          · have hnot : ¬ t.1 ≤ K₁ := by omega
            simp only [hnot, dite_false]; rfl
        have h2 : sts t.succ = sts₂ t₂.succ := by
          dsimp only [sts]
          simp only [Fin.val_succ]
          have hnot : ¬ t.1 + 1 ≤ K₁ := by omega
          simp only [hnot, dite_false]
          congr 1; exact Fin.ext (by simp [t₂]; omega)
        have hf1 : fs t.castSucc = fs₂ t₂.castSucc := by
          dsimp only [fs]
          simp only [Fin.val_castSucc]
          by_cases heq : t.1 = K₁
          · have hle : t.1 ≤ K₁ := le_of_eq heq
            simp only [hle, dite_true]
            have hidx1 : (⟨t.1, Nat.lt_succ_of_le hle⟩ : Fin (K₁ + 1)) =
                ⟨K₁, Nat.lt_succ_self K₁⟩ := Fin.ext heq
            have hidx2 : t₂.castSucc = 0 := Fin.ext (by simp [t₂]; omega)
            rw [hidx1, hidx2, hjoin_f]
          · have hnot : ¬ t.1 ≤ K₁ := by omega
            simp only [hnot, dite_false]; rfl
        have hf2 : fs t.succ = fs₂ t₂.succ := by
          dsimp only [fs]
          simp only [Fin.val_succ]
          have hnot : ¬ t.1 + 1 ≤ K₁ := by omega
          simp only [hnot, dite_false]
          congr 1; exact Fin.ext (by simp [t₂]; omega)
        have hk : kinds t = kinds₂ t₂ := by
          dsimp only [kinds]; simp only [h, dite_false]; rfl
        rw [h1, h2, hf1, hf2, hk]
        exact Classical.choice (hsteps₂ t₂)
    end_bal := by rw [hlast_s, hlast_f]; exact hendBal
    end_pot_zero := by rw [hlast_s, hlast_f]; exact hendPot }

/-- **Theorem 4** (`thm.time`, general integer-input version for arbitrary `n, m ≥ 1`):
for every non-degenerate integer-input Arctic Auction (`m_i = mNat i`, `u_{ij} = uNat i j ≤ U`
with `1 ≤ U`, `M_tot = ∑ mNat i`), Algorithm 1 terminates at an equilibrium (`Φ = 0`) in
`K` phases (and `run.totalIters ≤ K * m` iterations, hence `≤ n * m * K` max-flows) where
`K ≤ n + 4 * n * max n m² * (log n + 4 log m + 4 m log U + 2 log M_tot) + (m + 1) * (n + 1) + 2`. -/
theorem alg_running_time_int [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) (hB : Nonempty B) (hG : Nonempty G)
    {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U) :
    let n : ℝ := (Fintype.card B : ℝ)
    let m : ℝ := (Fintype.card G : ℝ)
    let Mtot : ℝ := (∑ i : B, mNat i : ℕ)
    ∃ (K : ℕ) (run : AlgRun hnd hB hG K),
      (K : ℝ) ≤ n + 4 * n * max n (m ^ 2) *
          (Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) + 2 * Real.log Mtot) +
        (m + 1) * (n + 1) + 2 ∧
      run.totalIters ≤ K * Fintype.card G := by
  classical
  intro n m Mtot
  obtain ⟨xStar, sStar, pStar, heq⟩ := hnd.exists_isEquilibrium
  let st₀ := initState hnd hB hG
  obtain ⟨f₀, hf₀⟩ := exists_isBalancedFlow st₀.edge st₀.price_nonneg st₀.capB_nonneg
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hU_ge1 : (1 : ℝ) ≤ (U : ℝ) := Nat.one_le_cast.mpr hU
  have hMtot_ge1 : (1 : ℝ) ≤ Mtot := by
    obtain ⟨i₀⟩ := hB
    have hm_pos : 0 < mNat i₀ := by
      have := hnd.budget_pos i₀; rw [hm i₀] at this; exact Nat.cast_pos.mp this
    have hsum_pos : 1 ≤ ∑ i : B, mNat i :=
      hm_pos.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
    exact Nat.one_le_cast.mpr hsum_pos
  have hMtot_eq : Mtot = ∑ i : B, M.budget i := by
    dsimp only [Mtot]; rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => (hm i).symm
  set A : ℝ := 4 * n * max n (m ^ 2)
  have hA_pos : 0 < A := by
    have : 0 < max n (m ^ 2) := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    positivity
  set ε : ℝ := closeThreshold (Fintype.card G) U
  have hε_pos : 0 < ε := closeThreshold_pos Fintype.card_pos hU
  set Llog : ℝ := Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) + 2 * Real.log Mtot
  have hLlog_nn : 0 ≤ Llog := by
    have h1 := Real.log_nonneg hn_ge1
    have h2 := Real.log_nonneg hm_ge1
    have h3 := Real.log_nonneg hU_ge1
    have h4 := Real.log_nonneg hMtot_ge1
    dsimp only [Llog]; positivity
  set K₁ : ℕ := Nat.ceil (A * Llog) + 1
  set N : ℕ := Fintype.card B + K₁
  obtain ⟨Kpre, sts₁, fs₁, kinds₁, hKpre_le, hs₁0, hf₁0, hsteps₁, hendBal₁, hend₁⟩ :=
    exists_prefix_phases N st₀ f₀ hf₀
  rcases hend₁ with hpot0_pre | hKpre_eq
  · let run : AlgRun hnd hB hG Kpre :=
      { sts := sts₁
        fs := fs₁
        kinds := kinds₁
        start_eq := hs₁0
        start_bal := by rw [hs₁0, hf₁0]; exact hf₀
        steps := fun t => Classical.choice (hsteps₁ t)
        end_bal := hendBal₁
        end_pot_zero := hpot0_pre }
    refine ⟨Kpre, run, ?_, run.totalIters_le⟩
    have hceil : (K₁ : ℝ) ≤ A * Llog + 2 := by
      have h1 : (Nat.ceil (A * Llog) : ℝ) < A * Llog + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (K₁ : ℝ) = (Nat.ceil (A * Llog) : ℝ) + 1 := by simp [K₁]
      linarith
    have hK_le : (Kpre : ℝ) ≤ n + (K₁ : ℝ) := by
      have hnat : Kpre ≤ Fintype.card B + K₁ := hKpre_le
      dsimp only [n]; exact_mod_cast hnat
    have hmn_nn : (0 : ℝ) ≤ (m + 1) * (n + 1) := by positivity
    linarith
  · let steps₁ : ∀ t : Fin Kpre, PhaseStep (sts₁ t.castSucc) (sts₁ t.succ) (fs₁ t.castSucc)
        (fs₁ t.succ) (kinds₁ t) := fun t => Classical.choice (hsteps₁ t)
    have hII_le : (Finset.univ.filter fun t : Fin Kpre => kinds₁ t = .typeII).card ≤
        Fintype.card B := typeII_phase_count_le sts₁ fs₁ kinds₁ steps₁
    set cI_III : ℕ := (Finset.univ.filter fun t : Fin Kpre => kinds₁ t ≠ .typeII).card
    have hc_ge : K₁ ≤ cI_III := by
      have hdisj : Disjoint (Finset.univ.filter fun t : Fin Kpre => kinds₁ t ≠ .typeII)
          (Finset.univ.filter fun t : Fin Kpre => kinds₁ t = .typeII) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hunion : (Finset.univ.filter fun t : Fin Kpre => kinds₁ t ≠ .typeII) ∪
          (Finset.univ.filter fun t : Fin Kpre => kinds₁ t = .typeII) = Finset.univ := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (Classical.em _).symm
      have hpart : cI_III + (Finset.univ.filter fun t : Fin Kpre => kinds₁ t = .typeII).card =
          Kpre := by
        dsimp only [cI_III]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
    have hdecay := prefix_potential_decay sts₁ fs₁ kinds₁ steps₁
    have hpot₀_le : potential (sts₁ 0).capB (fs₁ 0) ≤ Mtot ^ 2 := by
      rw [hs₁0, hf₁0, hMtot_eq]
      exact initState_potential_le hnd hB hG hf₀.1
    have hA_ge1 : 1 ≤ A := by
      dsimp only [A]
      have : 1 ≤ max n (m ^ 2) := hn_ge1.trans (le_max_left _ _)
      nlinarith
    have h1sub_nn : 0 ≤ 1 - 1 / A := by
      have : 1 / A ≤ 1 := div_le_one_of_le₀ hA_ge1 (by linarith)
      linarith
    have h1sub_le_exp : 1 - 1 / A ≤ Real.exp (-(1 / A)) := by
      have := Real.add_one_le_exp (-(1 / A)); linarith
    have hpow_le : (1 - 1 / A) ^ cI_III ≤ Real.exp (-(K₁ : ℝ) / A) := by
      have h1 : (1 - 1 / A) ^ cI_III ≤ (1 - 1 / A) ^ K₁ :=
        pow_le_pow_of_le_one h1sub_nn (by linarith [one_div_pos.mpr hA_pos]) hc_ge
      have h2 : (1 - 1 / A) ^ K₁ ≤ (Real.exp (-(1 / A))) ^ K₁ :=
        pow_le_pow_left₀ h1sub_nn h1sub_le_exp K₁
      have h3 : (Real.exp (-(1 / A))) ^ K₁ = Real.exp (-(K₁ : ℝ) / A) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith
    have hlog_ratio : Real.log (n * Mtot ^ 2 / ε ^ 2) ≤ Llog := by
      have hε_eq : 1 / ε ^ 2 = (U : ℝ) ^ 2 * m ^ 4 * (U : ℝ) ^ (4 * (Fintype.card G - 1)) := by
        dsimp only [ε, m]
        have hpow : (((Fintype.card G : ℝ) * (U : ℝ) ^ (Fintype.card G - 1)) ^ 2) ^ 2 =
            (Fintype.card G : ℝ) ^ 4 * (U : ℝ) ^ (4 * (Fintype.card G - 1)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          congr 1; ring
        rw [closeThreshold_eq, one_div, one_div, inv_pow, inv_inv, mul_pow, hpow]; ring
      have hprod_eq : n * Mtot ^ 2 / ε ^ 2 =
          n * Mtot ^ 2 * m ^ 4 * (U : ℝ) ^ (4 * (Fintype.card G - 1) + 2) := by
        rw [div_eq_mul_one_div, hε_eq, pow_add]; ring
      rw [hprod_eq, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      have hexp_le : ((4 * (Fintype.card G - 1) + 2 : ℕ) : ℝ) ≤ 4 * m := by
        have hm1 : 1 ≤ Fintype.card G := Fintype.card_pos
        have hnat : 4 * (Fintype.card G - 1) + 2 ≤ 4 * Fintype.card G := by omega
        dsimp only [m]; exact_mod_cast hnat
      have hlogU_nn := Real.log_nonneg hU_ge1
      have hmul_le : ((4 * (Fintype.card G - 1) + 2 : ℕ) : ℝ) * Real.log (U : ℝ) ≤
          4 * m * Real.log (U : ℝ) := mul_le_mul_of_nonneg_right hexp_le hlogU_nn
      dsimp only [Llog]
      push_cast at hmul_le ⊢
      linarith
    have hK₁_gt : A * Real.log (n * Mtot ^ 2 / ε ^ 2) < (K₁ : ℝ) := by
      have h1 : A * Llog ≤ (Nat.ceil (A * Llog) : ℝ) := Nat.le_ceil _
      have h2 : (K₁ : ℝ) = (Nat.ceil (A * Llog) : ℝ) + 1 := by simp [K₁]
      nlinarith [hlog_ratio, hA_pos]
    have hexp_lt : Real.exp (-(K₁ : ℝ) / A) < ε ^ 2 / (n * Mtot ^ 2) := by
      have harg : -(K₁ : ℝ) / A < -Real.log (n * Mtot ^ 2 / ε ^ 2) := by
        rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ hA_pos]; linarith
      have hexp1 : Real.exp (-(K₁ : ℝ) / A) < Real.exp (-Real.log (n * Mtot ^ 2 / ε ^ 2)) :=
        Real.exp_lt_exp.mpr harg
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp1
      exact hexp1
    set stMid := sts₁ ⟨Kpre, Nat.lt_succ_self Kpre⟩
    set fMid := fs₁ ⟨Kpre, Nat.lt_succ_self Kpre⟩
    have hpotMid_lt : potential stMid.capB fMid < ε ^ 2 / n := by
      have h1 : potential stMid.capB fMid ≤ Mtot ^ 2 * Real.exp (-(K₁ : ℝ) / A) := by
        have hdec : potential stMid.capB fMid ≤
            potential (sts₁ 0).capB (fs₁ 0) * (1 - 1 / A) ^ cI_III := hdecay
        calc potential stMid.capB fMid
            ≤ potential (sts₁ 0).capB (fs₁ 0) * (1 - 1 / A) ^ cI_III := hdec
          _ ≤ Mtot ^ 2 * (1 - 1 / A) ^ cI_III :=
              mul_le_mul_of_nonneg_right hpot₀_le (pow_nonneg h1sub_nn _)
          _ ≤ Mtot ^ 2 * Real.exp (-(K₁ : ℝ) / A) :=
              mul_le_mul_of_nonneg_left hpow_le (sq_nonneg Mtot)
      have h2 : Mtot ^ 2 * Real.exp (-(K₁ : ℝ) / A) < Mtot ^ 2 * (ε ^ 2 / (n * Mtot ^ 2)) :=
        mul_lt_mul_of_pos_left hexp_lt (by positivity)
      have h3 : Mtot ^ 2 * (ε ^ 2 / (n * Mtot ^ 2)) = ε ^ 2 / n := by
        field_simp [(by positivity : Mtot ≠ 0)]
      linarith
    have hsatMid : ∀ j : G, goodFlow fMid j = stMid.p j := fun j =>
      hendBal₁.isMaxFlow.goodFlow_eq stMid.price_nonneg stMid.capB_nonneg
        (stMid.capB_eq_leftover.symm ▸ stMid.invariant) j
    have hcloseMid : ∑ j : G, (pStar j - stMid.p j) < ε := by
      have hgap := stMid.sum_price_gap_le_sum_surplus hnd heq hsatMid
      have hcs := sq_sum_le_card_mul_sum_sq (surplus stMid.capB fMid)
      rw [← potential_eq_sum] at hcs
      have hsq_lt : (∑ i : B, surplus stMid.capB fMid i) ^ 2 < ε ^ 2 := by
        have h1 : n * potential stMid.capB fMid < n * (ε ^ 2 / n) :=
          mul_lt_mul_of_pos_left hpotMid_lt (by linarith)
        have h2 : n * (ε ^ 2 / n) = ε ^ 2 := mul_div_cancel₀ _ (by linarith)
        dsimp only [n] at h1 h2
        linarith
      have hsum_nn : 0 ≤ ∑ i : B, surplus stMid.capB fMid i :=
        Finset.sum_nonneg fun i _ => surplus_nonneg hendBal₁.1 i
      have hsum_lt : ∑ i : B, surplus stMid.capB fMid i < ε := by nlinarith
      linarith
    obtain ⟨Ktail, sts₂, fs₂, kinds₂, hKtail_le, hs₂0, hf₂0, hsteps₂, hendBal₂, hendPot₂⟩ :=
      exists_post_threshold_tail hnd hU hm hu huU heq (lexMeasure stMid pStar) stMid fMid
        hendBal₁ hcloseMid le_rfl
    let run := concatRuns sts₁ fs₁ kinds₁ hs₁0 (by rw [hs₁0, hf₁0]; exact hf₀) hsteps₁
      sts₂ fs₂ kinds₂ hs₂0 hf₂0 hsteps₂ hendBal₂ hendPot₂
    refine ⟨Kpre + Ktail, run, ?_, run.totalIters_le⟩
    have hceil : (K₁ : ℝ) ≤ A * Llog + 2 := by
      have h1 : (Nat.ceil (A * Llog) : ℝ) < A * Llog + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (K₁ : ℝ) = (Nat.ceil (A * Llog) : ℝ) + 1 := by simp [K₁]
      linarith
    have hlex_lt := lexMeasure_lt stMid pStar
    have hKtail_R : (Ktail : ℝ) ≤ (m + 1) * (n + 1) := by
      have h1 : Ktail ≤ (Fintype.card G + 1) * (Fintype.card B + 1) :=
        hKtail_le.trans hlex_lt.le
      have h2 : (Ktail : ℝ) ≤ (((Fintype.card G + 1) * (Fintype.card B + 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h2
    have hKpre_R : (Kpre : ℝ) = n + (K₁ : ℝ) := by
      rw [hKpre_eq]; simp [N, n]
    rw [Nat.cast_add, hKpre_R]
    linarith

/-- **Theorem 4** (`thm.time`, `m ≤ n` specialization matching `main.tex:1152-1266`):
when `m ≤ n`, Algorithm 1 terminates at an equilibrium in `O(n³ (log n + n log U + log M))`
phases and `O(n⁵ (log n + n log U + log M))` max-flows. -/
theorem alg_running_time_int_of_le [DecidableEq B] [DecidableEq G] {M : ArcticAuction B G}
    (hnd : M.IsNonDegenerate) (hB : Nonempty B) (hG : Nonempty G)
    (hmn : Fintype.card G ≤ Fintype.card B)
    {mNat : B → ℕ} {uNat : B → G → ℕ} {U : ℕ} (hU : 1 ≤ U)
    (hm : ∀ i : B, M.budget i = (mNat i : ℝ))
    (hu : ∀ i : B, ∀ j : G, M.utility i j = (uNat i j : ℝ))
    (huU : ∀ i : B, ∀ j : G, uNat i j ≤ U) :
    let n : ℝ := (Fintype.card B : ℝ)
    let Mtot : ℝ := (∑ i : B, mNat i : ℕ)
    ∃ (K : ℕ) (run : AlgRun hnd hB hG K),
      (K : ℝ) ≤ n + 4 * n ^ 3 *
          (5 * Real.log n + 4 * n * Real.log (U : ℝ) + 2 * Real.log Mtot) +
        (n + 1) ^ 2 + 2 ∧
      run.totalIters ≤ K * Fintype.card B := by
  intro n Mtot
  obtain ⟨K, run, hK, hiters⟩ := alg_running_time_int hnd hB hG hU hm hu huU
  refine ⟨K, run, ?_, hiters.trans (Nat.mul_le_mul_left K hmn)⟩
  set m : ℝ := (Fintype.card G : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_le_n : m ≤ n := Nat.cast_le.mpr hmn
  have hn_ge1 : (1 : ℝ) ≤ n := hm_ge1.trans hm_le_n
  have hmax_le : max n (m ^ 2) ≤ n ^ 2 := max_le (by nlinarith) (by nlinarith)
  have hlogm_le : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) hm_le_n
  have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hU)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  have hMtot_ge1 : (1 : ℝ) ≤ Mtot := by
    obtain ⟨i₀⟩ := hB
    have hm_pos : 0 < mNat i₀ := by
      have := hnd.budget_pos i₀; rw [hm i₀] at this; exact Nat.cast_pos.mp this
    exact Nat.one_le_cast.mpr
      (hm_pos.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)))
  have hlogM_nn : 0 ≤ Real.log Mtot := Real.log_nonneg hMtot_ge1
  have hlog_le : Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) + 2 * Real.log Mtot ≤
      5 * Real.log n + 4 * n * Real.log (U : ℝ) + 2 * Real.log Mtot := by
    nlinarith
  have hprod_le : 4 * n * max n (m ^ 2) *
        (Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) + 2 * Real.log Mtot) ≤
      4 * n ^ 3 * (5 * Real.log n + 4 * n * Real.log (U : ℝ) + 2 * Real.log Mtot) := by
    have h1 : 4 * n * max n (m ^ 2) ≤ 4 * n ^ 3 := by nlinarith
    have h2 : 0 ≤ Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) + 2 * Real.log Mtot := by
      have := Real.log_nonneg hm_ge1; positivity
    calc 4 * n * max n (m ^ 2) *
            (Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) + 2 * Real.log Mtot)
        ≤ 4 * n ^ 3 *
            (Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) + 2 * Real.log Mtot) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ 4 * n ^ 3 * (5 * Real.log n + 4 * n * Real.log (U : ℝ) + 2 * Real.log Mtot) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hsq_le : (m + 1) * (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
  linarith

/-- **Theorem 4** (`thm.time`, rational-input version with explicit bit-size `L = M.inputBitSize`):
clearing denominators by `D ≤ 2^L` and applying scaling invariance yields an explicit polynomial
running-time bound in `(n, m, L)` for every non-degenerate rational-input Arctic Auction. -/
theorem alg_running_time_rat [DecidableEq B] [DecidableEq G] (M : RatArcticAuction B G)
    (hnd : M.toArcticAuction.IsNonDegenerate) (hB : Nonempty B) (hG : Nonempty G) :
    let n : ℝ := (Fintype.card B : ℝ)
    let m : ℝ := (Fintype.card G : ℝ)
    let L : ℝ := (M.inputBitSize : ℝ)
    ∃ (K : ℕ) (run : AlgRun hnd hB hG K),
      (K : ℝ) ≤ n + 4 * n * max n (m ^ 2) *
          (3 * Real.log n + 4 * Real.log m + 8 * (m + 1) * L * Real.log 2) +
        (m + 1) * (n + 1) + 2 ∧
      run.totalIters ≤ K * Fintype.card G := by
  intro n m L
  set D : ℕ := (∏ i : B, (M.budget i).den) * ∏ i : B, ∏ j : G, (M.utility i j).den
  have hD_pos : 0 < D :=
    Nat.mul_pos (Finset.prod_pos fun i _ => (M.budget i).den_pos)
      (Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (M.utility i j).den_pos)
  have hD_Rpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hD_le : D ≤ 2 ^ M.inputBitSize := by
    have hprod_b : ∀ (s : Finset B) (f : B → ℕ), ∏ x ∈ s, f x ≤ 2 ^ ∑ x ∈ s, (f x).size := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Nat.mul_le_mul (Nat.lt_size_self (f a)).le ih
    have hprod_g : ∀ (s : Finset G) (f : G → ℕ), ∏ x ∈ s, f x ≤ 2 ^ ∑ x ∈ s, (f x).size := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
        exact Nat.mul_le_mul (Nat.lt_size_self (f a)).le ih
    have hprod_pow : ∀ (s : Finset B) (f : B → ℕ),
        ∏ i ∈ s, (2 : ℕ) ^ f i = 2 ^ ∑ i ∈ s, f i := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, ih]
    have h1 : ∏ i : B, (M.budget i).den ≤ 2 ^ ∑ i : B, (M.budget i).den.size := hprod_b _ _
    have h2 : ∏ i : B, ∏ j : G, (M.utility i j).den ≤
        2 ^ ∑ i : B, ∑ j : G, (M.utility i j).den.size := by
      calc ∏ i : B, ∏ j : G, (M.utility i j).den
          ≤ ∏ i : B, 2 ^ ∑ j : G, (M.utility i j).den.size :=
            Finset.prod_le_prod fun i _ => hprod_g _ _
        _ = 2 ^ ∑ i : B, ∑ j : G, (M.utility i j).den.size := hprod_pow _ _
    have hsum_le : (∑ i : B, (M.budget i).den.size) +
        (∑ i : B, ∑ j : G, (M.utility i j).den.size) ≤ M.inputBitSize := by
      rw [RatArcticAuction.inputBitSize_eq]
      have ha : ∑ i : B, (M.budget i).den.size ≤ ∑ i : B, ratBitSize (M.budget i) :=
        Finset.sum_le_sum fun i _ => by rw [ratBitSize_eq]; omega
      have hb : ∑ i : B, ∑ j : G, (M.utility i j).den.size ≤
          ∑ i : B, ∑ j : G, ratBitSize (M.utility i j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by rw [ratBitSize_eq]; omega
      omega
    calc D ≤ 2 ^ (∑ i : B, (M.budget i).den.size) *
            2 ^ (∑ i : B, ∑ j : G, (M.utility i j).den.size) := Nat.mul_le_mul h1 h2
      _ = 2 ^ ((∑ i : B, (M.budget i).den.size) +
            (∑ i : B, ∑ j : G, (M.utility i j).den.size)) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ M.inputBitSize := Nat.pow_le_pow_right (by norm_num) hsum_le
  have hdvd_b : ∀ i : B, (M.budget i).den ∣ D := fun i =>
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun b => (M.budget b).den) (Finset.mem_univ i)) _
  have hdvd_u : ∀ i : B, ∀ j : G, (M.utility i j).den ∣ D := fun i j =>
    dvd_mul_of_dvd_right
      ((Finset.dvd_prod_of_mem (fun g => (M.utility i g).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun b => ∏ g : G, (M.utility b g).den) (Finset.mem_univ i))) _
  let mNat : B → ℕ := fun i => (M.budget i).num.natAbs * (D / (M.budget i).den)
  let uNat : B → G → ℕ := fun i j => (M.utility i j).num.natAbs * (D / (M.utility i j).den)
  have hm_eq : ∀ i : B, (M.toArcticAuction.scale (D : ℝ) hD_Rpos).budget i = (mNat i : ℝ) := by
    intro i
    rw [ArcticAuction.scale_budget, RatArcticAuction.toArcticAuction_budget]
    have hq_nn : 0 ≤ (M.budget i).num := Rat.num_nonneg.mpr (M.budget_nonneg i)
    have hnum_int : ((M.budget i).num.natAbs : ℤ) = (M.budget i).num :=
      Int.natAbs_of_nonneg hq_nn
    have hnum : ((M.budget i).num.natAbs : ℝ) = ((M.budget i).num : ℝ) := by
      rw [← Int.cast_natCast, hnum_int]
    have hdiv : ((D / (M.budget i).den : ℕ) : ℝ) * ((M.budget i).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd_b i)
    have hrat : ((M.budget i : ℚ) : ℝ) = ((M.budget i).num : ℝ) / ((M.budget i).den : ℝ) := by
      rw [Rat.cast_def]
    have hm_cast : (mNat i : ℝ) =
        ((M.budget i).num.natAbs : ℝ) * ((D / (M.budget i).den : ℕ) : ℝ) := Nat.cast_mul _ _
    rw [hrat, hm_cast, hnum]
    have hden_ne : ((M.budget i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.budget i).den_nz
    field_simp [hden_ne]; rw [← hdiv]; ring
  have hu_eq : ∀ i : B, ∀ j : G,
      (M.toArcticAuction.scale (D : ℝ) hD_Rpos).utility i j = (uNat i j : ℝ) := by
    intro i j
    rw [ArcticAuction.scale_utility, RatArcticAuction.toArcticAuction_utility]
    have hq_nn : 0 ≤ (M.utility i j).num := Rat.num_nonneg.mpr (M.utility_nonneg i j)
    have hnum_int : ((M.utility i j).num.natAbs : ℤ) = (M.utility i j).num :=
      Int.natAbs_of_nonneg hq_nn
    have hnum : ((M.utility i j).num.natAbs : ℝ) = ((M.utility i j).num : ℝ) := by
      rw [← Int.cast_natCast, hnum_int]
    have hdiv : ((D / (M.utility i j).den : ℕ) : ℝ) * ((M.utility i j).den : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd_u i j)
    have hrat : ((M.utility i j : ℚ) : ℝ) =
        ((M.utility i j).num : ℝ) / ((M.utility i j).den : ℝ) := by
      rw [Rat.cast_def]
    have hu_cast : (uNat i j : ℝ) =
        ((M.utility i j).num.natAbs : ℝ) * ((D / (M.utility i j).den : ℕ) : ℝ) := Nat.cast_mul _ _
    rw [hrat, hu_cast, hnum]
    have hden_ne : ((M.utility i j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (M.utility i j).den_nz
    field_simp [hden_ne]; rw [← hdiv]; ring
  set U : ℕ := 2 ^ (2 * M.inputBitSize)
  have hU_ge1 : 1 ≤ U := Nat.one_le_pow _ _ (by norm_num)
  have hu_leU : ∀ i : B, ∀ j : G, uNat i j ≤ U := fun i j => by
    have hnum_le : (M.utility i j).num.natAbs ≤ 2 ^ M.inputBitSize := by
      have hsz : (M.utility i j).num.natAbs.size ≤ M.inputBitSize := by
        rw [RatArcticAuction.inputBitSize_eq]
        have h1 : (M.utility i j).num.natAbs.size ≤ ratBitSize (M.utility i j) := by
          rw [ratBitSize_eq]; omega
        have h2a : ratBitSize (M.utility i j) ≤ ∑ g : G, ratBitSize (M.utility i g) :=
          Finset.single_le_sum (f := fun g => ratBitSize (M.utility i g))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have h2b : (∑ g : G, ratBitSize (M.utility i g)) ≤
            ∑ b : B, ∑ g : G, ratBitSize (M.utility b g) :=
          Finset.single_le_sum (f := fun b => ∑ g : G, ratBitSize (M.utility b g))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) hsz)
    have hquot_le : D / (M.utility i j).den ≤ 2 ^ M.inputBitSize :=
      (Nat.div_le_self D _).trans hD_le
    calc uNat i j ≤ 2 ^ M.inputBitSize * 2 ^ M.inputBitSize := Nat.mul_le_mul hnum_le hquot_le
      _ = U := by dsimp only [U]; rw [← pow_add, two_mul]
  have hm_leU : ∀ i : B, mNat i ≤ U := fun i => by
    have hnum_le : (M.budget i).num.natAbs ≤ 2 ^ M.inputBitSize := by
      have hsz : (M.budget i).num.natAbs.size ≤ M.inputBitSize := by
        rw [RatArcticAuction.inputBitSize_eq]
        have h1 : (M.budget i).num.natAbs.size ≤ ratBitSize (M.budget i) := by
          rw [ratBitSize_eq]; omega
        have h2 : ratBitSize (M.budget i) ≤ ∑ b : B, ratBitSize (M.budget b) :=
          Finset.single_le_sum (f := fun b => ratBitSize (M.budget b))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by norm_num) hsz)
    have hquot_le : D / (M.budget i).den ≤ 2 ^ M.inputBitSize := (Nat.div_le_self D _).trans hD_le
    calc mNat i ≤ 2 ^ M.inputBitSize * 2 ^ M.inputBitSize := Nat.mul_le_mul hnum_le hquot_le
      _ = U := by dsimp only [U]; rw [← pow_add, two_mul]
  obtain ⟨K, runD, hK, _⟩ :=
    alg_running_time_int (hnd.scale hD_Rpos) hB hG hU_ge1 hm_eq hu_eq hu_leU
  have hinv_pos : 0 < (D : ℝ)⁻¹ := inv_pos.mpr hD_Rpos
  have hM_back : (M.toArcticAuction.scale (D : ℝ) hD_Rpos).scale (D : ℝ)⁻¹ hinv_pos =
      M.toArcticAuction := by
    ext i
    · rw [ArcticAuction.scale_budget, ArcticAuction.scale_budget, inv_mul_cancel_left₀ hD_Rpos.ne']
    · rw [ArcticAuction.scale_utility, ArcticAuction.scale_utility,
        inv_mul_cancel_left₀ hD_Rpos.ne']
  let runBack : AlgRun ((hnd.scale hD_Rpos).scale hinv_pos) hB hG K := runD.scale (D : ℝ)⁻¹ hinv_pos
  have hrun_cast : ∃ run : AlgRun hnd hB hG K, run.totalIters ≤ K * Fintype.card G := by
    have hnd_eq : ∀ {M₁ M₂ : ArcticAuction B G} (hM : M₁ = M₂)
        {hnd₁ : M₁.IsNonDegenerate} {hnd₂ : M₂.IsNonDegenerate} (r : AlgRun hnd₁ hB hG K),
        ∃ r' : AlgRun hnd₂ hB hG K, r'.totalIters ≤ K * Fintype.card G := by
      intro M₁ M₂ hM hnd₁ hnd₂ r
      subst hM; exact ⟨r, r.totalIters_le⟩
    exact hnd_eq hM_back runBack
  obtain ⟨run, hrun_it⟩ := hrun_cast
  refine ⟨K, run, ?_, hrun_it⟩
  have hMtot_le : ((∑ i : B, mNat i : ℕ) : ℝ) ≤ n * (U : ℝ) := by
    have hnat : ∑ i : B, mNat i ≤ Fintype.card B * U := by
      calc ∑ i : B, mNat i ≤ ∑ _i : B, U := Finset.sum_le_sum fun i _ => hm_leU i
        _ = Fintype.card B * U := by simp
    dsimp only [n]; exact_mod_cast hnat
  have hMtot_pos : (0 : ℝ) < ((∑ i : B, mNat i : ℕ) : ℝ) := by
    obtain ⟨i₀⟩ := hB
    have hpos := (hnd.scale hD_Rpos).budget_pos i₀
    rw [hm_eq i₀] at hpos
    have h1 : 0 < mNat i₀ := Nat.cast_pos.mp hpos
    exact Nat.cast_pos.mpr
      (h1.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)))
  have hlogU : Real.log (U : ℝ) = 2 * L * Real.log 2 := by
    dsimp only [U, L]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hlogM : Real.log ((∑ i : B, mNat i : ℕ) : ℝ) ≤ Real.log n + 2 * L * Real.log 2 := by
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr hU_ge1
    calc Real.log ((∑ i : B, mNat i : ℕ) : ℝ)
        ≤ Real.log (n * (U : ℝ)) := Real.log_le_log hMtot_pos hMtot_le
      _ = Real.log n + Real.log (U : ℝ) := Real.log_mul hn_pos.ne' hU_pos.ne'
      _ = Real.log n + 2 * L * Real.log 2 := by rw [hlogU]
  have hcoeff_nn : 0 ≤ 4 * n * max n (m ^ 2) := by
    have : 0 ≤ max n (m ^ 2) := le_trans (Nat.cast_nonneg _) (le_max_left _ _)
    positivity
  have hlog_bound :
      Real.log n + 4 * Real.log m + 4 * m * Real.log (U : ℝ) +
          2 * Real.log ((∑ i : B, mNat i : ℕ) : ℝ) ≤
        3 * Real.log n + 4 * Real.log m + 8 * (m + 1) * L * Real.log 2 := by
    rw [hlogU]
    have h2L : 0 ≤ L * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    linarith [hlogM]
  have hmul := mul_le_mul_of_nonneg_left hlog_bound hcoeff_nn
  linarith

/-- **Theorem 4** (`thm.time`, rational-input `m ≤ n` specialization):
when `m ≤ n`, Algorithm 1 terminates in `O(n³ (log n + n * L))` phases and
`O(n⁵ (log n + n * L))` max-flows for any non-degenerate rational Arctic Auction of bit-size `L`. -/
theorem alg_running_time_rat_of_le [DecidableEq B] [DecidableEq G] (M : RatArcticAuction B G)
    (hnd : M.toArcticAuction.IsNonDegenerate) (hB : Nonempty B) (hG : Nonempty G)
    (hmn : Fintype.card G ≤ Fintype.card B) :
    let n : ℝ := (Fintype.card B : ℝ)
    let L : ℝ := (M.inputBitSize : ℝ)
    ∃ (K : ℕ) (run : AlgRun hnd hB hG K),
      (K : ℝ) ≤ n + 4 * n ^ 3 * (7 * Real.log n + 8 * (n + 1) * L * Real.log 2) +
        (n + 1) ^ 2 + 2 ∧
      run.totalIters ≤ K * Fintype.card B := by
  intro n L
  obtain ⟨K, run, hK, hiters⟩ := alg_running_time_rat M hnd hB hG
  refine ⟨K, run, ?_, hiters.trans (Nat.mul_le_mul_left K hmn)⟩
  set m : ℝ := (Fintype.card G : ℝ)
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_le_n : m ≤ n := Nat.cast_le.mpr hmn
  have hn_ge1 : (1 : ℝ) ≤ n := hm_ge1.trans hm_le_n
  have hmax_le : max n (m ^ 2) ≤ n ^ 2 := max_le (by nlinarith) (by nlinarith)
  have hlogm_le : Real.log m ≤ Real.log n := Real.log_le_log (by linarith) hm_le_n
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg hn_ge1
  have hL2_nn : 0 ≤ L * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hlog_le : 3 * Real.log n + 4 * Real.log m + 8 * (m + 1) * L * Real.log 2 ≤
      7 * Real.log n + 8 * (n + 1) * L * Real.log 2 := by
    have : 8 * (m + 1) * (L * Real.log 2) ≤ 8 * (n + 1) * (L * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hL2_nn
    linarith
  have hprod_le : 4 * n * max n (m ^ 2) *
        (3 * Real.log n + 4 * Real.log m + 8 * (m + 1) * L * Real.log 2) ≤
      4 * n ^ 3 * (7 * Real.log n + 8 * (n + 1) * L * Real.log 2) := by
    have h1 : 4 * n * max n (m ^ 2) ≤ 4 * n ^ 3 := by nlinarith
    have h2 : 0 ≤ 3 * Real.log n + 4 * Real.log m + 8 * (m + 1) * L * Real.log 2 := by
      have := Real.log_nonneg hm_ge1
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      positivity
    calc 4 * n * max n (m ^ 2) *
            (3 * Real.log n + 4 * Real.log m + 8 * (m + 1) * L * Real.log 2)
        ≤ 4 * n ^ 3 * (3 * Real.log n + 4 * Real.log m + 8 * (m + 1) * L * Real.log 2) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ ≤ 4 * n ^ 3 * (7 * Real.log n + 8 * (n + 1) * L * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hsq_le : (m + 1) * (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
  linarith

end TheoremTime

end Papers.arxiv_2511_21637
