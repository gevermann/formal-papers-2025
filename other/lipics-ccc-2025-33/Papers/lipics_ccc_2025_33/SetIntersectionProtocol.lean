module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi-Ying (Miryam) Huang, Xinyu Mao, Shuo
   Wang, Guangxu Yang, and Jiapeng Zhang, "A Min-Entropy Approach to Multi-Party Communication
   Lower Bounds", lipics-ccc-2025-33, DOI: https://doi.org/10.4230/LIPIcs.CCC.2025.33.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2025_33.Defs

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Set Intersection Candidate-Sampling Protocol & Bernoulli Helpers (`lipics-ccc-2025-33`, §3.4)

Protocol primitives (`pathLen`, `expectedPathLen`, `setInterCandidateProtocol`, `pickByPermList`)
and Bernoulli product / `PMF.bind` outer-measure calculations supporting Theorem 21 and Theorem 3.
-/

public section

namespace Papers.lipics_ccc_2025_33

open Finset PaperLib.CommunicationComplexity
open scoped BigOperators ENNReal

/-! ### 1. Protocol Path Length and Expected Communication -/

/-- Exact number of bits transmitted by `P` on input `x`. -/
def pathLen {t : ℕ} {X : Fin t → Type*} {Z : Type*}
    (P : NIHProtocol X Z) (x : ∀ i, X i) : ℕ :=
  match P with
  | .output _ => 0
  | .send p bit p0 p1 => 1 + cond (bit (x p)) (pathLen p1 x) (pathLen p0 x)

lemma pathLen_le_depth {t : ℕ} {X : Fin t → Type*} {Z : Type*}
    (P : NIHProtocol X Z) (x : ∀ i, X i) : pathLen P x ≤ P.depth := by
  induction P with
  | output _ => simp [pathLen, NIHProtocol.depth_output]
  | send p bit p0 p1 ih0 ih1 =>
      simp only [pathLen, NIHProtocol.depth_send]
      cases bit (x p)
      · simp only [Bool.cond_false]; omega
      · simp only [Bool.cond_true]; omega

/-- Expected transcript length of a deterministic protocol `P` on finite distribution `D`. -/
noncomputable def expectedPathLen {k N : ℕ}
    (P : NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) : ℝ :=
  ∑ S : ∀ _ : Fin k, Finset (Fin N), (D S).toReal * (pathLen P S : ℝ)

lemma expectedPathLen_eq {k N : ℕ}
    (P : NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (D : PMF (∀ _ : Fin k, Finset (Fin N))) :
    expectedPathLen P D =
      ∑ S : ∀ _ : Fin k, Finset (Fin N), (D S).toReal * (pathLen P S : ℝ) := by
  rw [expectedPathLen]

/-! ### 2. Explicit Protocol Primitives (§3.4) -/

private def readNatBits {k : ℕ} {X : Fin k → Type*} {Z : Type*} (p : Fin k) (val : X p → ℕ) :
    (rem : ℕ) → (acc : ℕ) → (ℕ → NIHProtocol X Z) → NIHProtocol X Z
  | 0, acc, cont => cont acc
  | rem + 1, acc, cont =>
      NIHProtocol.send p (fun xp => Nat.testBit (val xp) rem)
        (readNatBits p val rem (2 * acc) cont)
        (readNatBits p val rem (2 * acc + 1) cont)

private lemma readNatBits_spec {k : ℕ} {X : Fin k → Type*} {Z : Type*} (p : Fin k)
    (val : X p → ℕ) (rem acc : ℕ) (cont : ℕ → NIHProtocol X Z) (x : ∀ i, X i) :
    (readNatBits p val rem acc cont).run x =
        (cont (acc * 2 ^ rem + val (x p) % 2 ^ rem)).run x ∧
      pathLen (readNatBits p val rem acc cont) x =
        rem + pathLen (cont (acc * 2 ^ rem + val (x p) % 2 ^ rem)) x := by
  induction rem generalizing acc with
  | zero => simp [readNatBits, Nat.mod_one]
  | succ rem ih =>
      have hdiv_mod : val (x p) % 2 ^ (rem + 1) =
          (if Nat.testBit (val (x p)) rem then 1 else 0) * 2 ^ rem + val (x p) % 2 ^ rem := by
        have h1 : Nat.testBit (val (x p)) rem = decide (val (x p) / 2 ^ rem % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdm := Nat.div_add_mod (val (x p) % (2 ^ rem * 2)) (2 ^ rem)
        have hm1 : val (x p) % (2 ^ rem * 2) % 2 ^ rem = val (x p) % 2 ^ rem :=
          Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
        have hm2 : val (x p) % (2 ^ rem * 2) / 2 ^ rem = val (x p) / 2 ^ rem % 2 := by
          rw [Nat.mod_mul_right_div_self]
        have hdiv : val (x p) % 2 ^ (rem + 1) =
            (val (x p) / 2 ^ rem % 2) * 2 ^ rem + val (x p) % 2 ^ rem := by
          rw [hm1, hm2] at hdm; rw [pow_succ]
          linarith [mul_comm (2 ^ rem) (val (x p) / 2 ^ rem % 2)]
        rw [h1, hdiv]
        cases hq : val (x p) / 2 ^ rem % 2 with
        | zero => simp
        | succ n =>
            have : n = 0 := by omega
            subst this; simp
      by_cases hbit : Nat.testBit (val (x p)) rem
      · have ih1 := ih (2 * acc + 1)
        have hacc : (2 * acc + 1) * 2 ^ rem + val (x p) % 2 ^ rem =
            acc * 2 ^ (rem + 1) + val (x p) % 2 ^ (rem + 1) := by
          rw [hdiv_mod, ite_eq_left_iff.mpr fun h => absurd hbit h, pow_succ]; ring
        rw [hacc] at ih1
        simp only [readNatBits, NIHProtocol.run_send, pathLen, hbit, Bool.cond_true]
        exact ⟨ih1.1, by omega⟩
      · have ih0 := ih (2 * acc)
        have hacc : (2 * acc) * 2 ^ rem + val (x p) % 2 ^ rem =
            acc * 2 ^ (rem + 1) + val (x p) % 2 ^ (rem + 1) := by
          rw [hdiv_mod, ite_eq_right_iff.mpr fun h => absurd h hbit, pow_succ]; ring
        rw [hacc] at ih0
        simp only [readNatBits, NIHProtocol.run_send, pathLen, hbit, Bool.cond_false]
        exact ⟨ih0.1, by omega⟩

private lemma readNatBits_depth_le {k : ℕ} {X : Fin k → Type*} {Z : Type*} (p : Fin k)
    (val : X p → ℕ) (rem acc d : ℕ) (cont : ℕ → NIHProtocol X Z)
    (hcont : ∀ v, (cont v).depth ≤ d) :
    (readNatBits p val rem acc cont).depth ≤ rem + d := by
  induction rem generalizing acc with
  | zero => simpa [readNatBits] using hcont acc
  | succ rem ih =>
      simp only [readNatBits, NIHProtocol.depth_send]
      have h0 := ih (2 * acc)
      have h1 := ih (2 * acc + 1)
      omega

private def filterParty {k N : ℕ} (p : Fin k) :
    List (Fin N) → (List (Fin N) → NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)) →
      NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)
  | [], cont => cont []
  | a :: as, cont =>
      NIHProtocol.send p (fun S => decide (a ∈ S))
        (filterParty p as cont)
        (filterParty p as fun rest => cont (a :: rest))

private lemma filterParty_spec {k N : ℕ} (p : Fin k) (cands : List (Fin N))
    (cont : List (Fin N) → NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (S : ∀ _ : Fin k, Finset (Fin N)) :
    (filterParty p cands cont).run S = (cont (cands.filter fun a => decide (a ∈ S p))).run S ∧
      pathLen (filterParty p cands cont) S =
        cands.length + pathLen (cont (cands.filter fun a => decide (a ∈ S p))) S := by
  induction cands generalizing cont with
  | nil => simp [filterParty]
  | cons a as ih =>
      by_cases ha : a ∈ S p
      · have h1 := ih (fun rest => cont (a :: rest))
        simp only [filterParty, NIHProtocol.run_send, pathLen, ha, decide_true, Bool.cond_true,
          ↓reduceIte, List.filter_cons, List.length_cons]
        exact ⟨h1.1, by omega⟩
      · have h0 := ih cont
        simp only [filterParty, NIHProtocol.run_send, pathLen, ha, decide_false, Bool.cond_false,
          Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.length_cons]
        exact ⟨h0.1, by omega⟩

private lemma filterParty_depth_le {k N : ℕ} (p : Fin k) (cands : List (Fin N))
    (cont : List (Fin N) → NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)) (d : ℕ)
    (hcont : ∀ l, l.length ≤ cands.length → (cont l).depth ≤ d) :
    (filterParty p cands cont).depth ≤ cands.length + d := by
  induction cands generalizing cont d with
  | nil => simpa [filterParty] using hcont [] le_rfl
  | cons a as ih =>
      simp only [filterParty, NIHProtocol.depth_send, List.length_cons]
      have h0 := ih cont d (fun l hl => hcont l (by simp; omega))
      have h1 := ih (fun rest => cont (a :: rest)) d
        (fun l hl => hcont (a :: l) (by simp; omega))
      omega

/-- Sequentially filter candidate list `cands` across parties in `ps`. -/
def filterAllParties {k N : ℕ} [NeZero N] :
    List (Fin k) → List (Fin N) → NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)
  | _, [] => NIHProtocol.output ⟨0, NeZero.pos N⟩
  | [], a :: _ => NIHProtocol.output a
  | p :: ps, cands => filterParty p cands (filterAllParties ps)

private lemma filterAllParties_run_mem {k N : ℕ} [NeZero N] (ps : List (Fin k))
    (cands : List (Fin N)) (S : ∀ _ : Fin k, Finset (Fin N)) :
    (∃ a ∈ cands, ∀ p ∈ ps, a ∈ S p) →
      (filterAllParties ps cands).run S ∈ cands ∧
        ∀ p ∈ ps, (filterAllParties ps cands).run S ∈ S p := by
  induction ps generalizing cands with
  | nil =>
      intro ⟨a, ha, _⟩
      cases cands with
      | nil => simp at ha
      | cons b bs =>
          simp only [filterAllParties, NIHProtocol.run_output]
          exact ⟨List.mem_cons_self, fun _ h => by simp at h⟩
  | cons p ps ih =>
      intro ⟨a, ha, hmem⟩
      cases cands with
      | nil => simp at ha
      | cons b bs =>
          simp only [filterAllParties]
          rw [(filterParty_spec p (b :: bs) (filterAllParties ps) S).1]
          have hsub : ∃ a' ∈ (b :: bs).filter (fun x => decide (x ∈ S p)), ∀ q ∈ ps, a' ∈ S q :=
            ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (hmem p (by simp))⟩,
              fun q hq => hmem q (by simp [hq])⟩
          obtain ⟨h1, h2⟩ := ih _ hsub
          have h1' := List.mem_filter.mp h1
          refine ⟨h1'.1, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact decide_eq_true_eq.mp h1'.2
          · exact h2 q hq'

private lemma filterAllParties_depth_le {k N : ℕ} [NeZero N] (ps : List (Fin k))
    (cands : List (Fin N)) :
    (filterAllParties ps cands).depth ≤ ps.length * cands.length := by
  induction ps generalizing cands with
  | nil => cases cands <;> simp [filterAllParties, NIHProtocol.depth_output]
  | cons p ps ih =>
      cases cands with
      | nil => simp [filterAllParties, NIHProtocol.depth_output]
      | cons b bs =>
          simp only [filterAllParties, List.length_cons]
          have h := filterParty_depth_le p (b :: bs) (filterAllParties ps)
            (ps.length * (b :: bs).length)
            (fun l hl => (ih l).trans (Nat.mul_le_mul_left _ hl))
          calc _ ≤ (b :: bs).length + ps.length * (b :: bs).length := h
            _ = (ps.length + 1) * (b :: bs).length := by ring

lemma filterAllParties_pathLen_le {k N : ℕ} [NeZero N] (ps : List (Fin k))
    (cands : List (Fin N)) (S : ∀ _ : Fin k, Finset (Fin N)) :
    pathLen (filterAllParties ps cands) S ≤
      ∑ r : Fin ps.length,
        (cands.filter fun a => decide (∀ j : Fin r.1, a ∈ S (ps[j.1]))).length := by
  induction ps generalizing cands with
  | nil => cases cands <;> simp [filterAllParties, pathLen]
  | cons p ps ih =>
      cases cands with
      | nil => simp [filterAllParties, pathLen]
      | cons b bs =>
          simp only [filterAllParties]
          rw [(filterParty_spec p (b :: bs) (filterAllParties ps) S).2]
          have h0 := ih ((b :: bs).filter fun a => decide (a ∈ S p))
          have hlen : (p :: ps).length = ps.length + 1 := List.length_cons
          have hsum_cast : (∑ r : Fin (p :: ps).length,
              ((b :: bs).filter fun a => decide (∀ j : Fin r.1, a ∈ S ((p :: ps)[j.1]))).length) =
              ∑ r : Fin (ps.length + 1),
                ((b :: bs).filter fun a =>
                  decide (∀ j : Fin r.1, a ∈ S ((p :: ps)[j.1]))).length := by
            congr 1
          rw [hsum_cast, Fin.sum_univ_succ]
          refine Nat.add_le_add ?_ ?_
          · simp
          · refine h0.trans (Finset.sum_le_sum fun r _ => ?_)
            have hfilt_eq : (((b :: bs).filter fun a => decide (a ∈ S p)).filter
                fun a => decide (∀ j : Fin r.1, a ∈ S (ps[j.1]))) =
                ((b :: bs).filter fun a => decide (∀ j : Fin r.succ.1,
                  a ∈ S ((p :: ps)[j.1]))) := by
              rw [List.filter_filter]
              refine List.filter_congr fun a _ => ?_
              rw [← Bool.decide_and, decide_eq_decide]
              constructor
              · intro ⟨hps, hp⟩ ⟨j, hj⟩
                cases j with
                | zero => exact hp
                | succ j => exact hps ⟨j, by rw [Fin.val_succ] at hj; omega⟩
              · intro hall
                exact ⟨fun ⟨j, hj⟩ => hall ⟨j + 1, by rw [Fin.val_succ]; omega⟩,
                  hall ⟨0, Nat.zero_lt_succ _⟩⟩
            rw [hfilt_eq]

private def sendInitialCands {k N : ℕ} [NeZero N] (i₀ : Fin k) (b : ℕ)
    (candList : Finset (Fin N) → List (Fin N)) (rem : ℕ) (acc : List (Fin N))
    (cont : List (Fin N) → NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N)) :
    NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N) :=
  match rem with
  | 0 => cont acc.reverse
  | rem + 1 =>
      NIHProtocol.send i₀ (fun S => decide (acc.length < (candList S).length))
        (cont acc.reverse)
        (readNatBits i₀
          (fun S =>
            if h : acc.length < (candList S).length then ((candList S)[acc.length]).val else 0)
          b 0 fun v =>
          if hv : v < N then sendInitialCands i₀ b candList rem (⟨v, hv⟩ :: acc) cont
          else NIHProtocol.output ⟨0, NeZero.pos N⟩)

private lemma sendInitialCands_spec {k N : ℕ} [NeZero N] (i₀ : Fin k) (b : ℕ)
    (hb : N ≤ 2 ^ b) (candList : Finset (Fin N) → List (Fin N))
    (rem : ℕ) (acc : List (Fin N))
    (cont : List (Fin N) → NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (S : ∀ _ : Fin k, Finset (Fin N))
    (hpref : acc.reverse <+: candList (S i₀))
    (hlen : (candList (S i₀)).length ≤ acc.length + rem) :
    (sendInitialCands i₀ b candList rem acc cont).run S = (cont (candList (S i₀))).run S ∧
      pathLen (sendInitialCands i₀ b candList rem acc cont) S ≤
        1 + ((candList (S i₀)).length - acc.length) * (b + 1) +
          pathLen (cont (candList (S i₀))) S := by
  induction rem generalizing acc with
  | zero =>
      have hlen_eq : acc.reverse.length = (candList (S i₀)).length := by
        have := hpref.length_le; simp at this ⊢; omega
      have heq : acc.reverse = candList (S i₀) := hpref.eq_of_length hlen_eq
      simp only [sendInitialCands]
      rw [heq]; exact ⟨rfl, by omega⟩
  | succ rem ih =>
      simp only [sendInitialCands, NIHProtocol.run_send, pathLen]
      by_cases hlt : acc.length < (candList (S i₀)).length
      · simp only [decide_eq_true hlt, Bool.cond_true]
        have hval_lt : ((candList (S i₀))[acc.length]).val < 2 ^ b :=
          ((candList (S i₀))[acc.length]).isLt.trans_le hb
        have hspec := readNatBits_spec i₀
          (fun Si =>
            if h : acc.length < (candList Si).length then ((candList Si)[acc.length]).val else 0)
          b 0 (fun v => if hv : v < N then sendInitialCands i₀ b candList rem (⟨v, hv⟩ :: acc) cont
            else NIHProtocol.output ⟨0, NeZero.pos N⟩) S
        have hmod : (if h : acc.length < (candList (S i₀)).length then
            ((candList (S i₀))[acc.length]).val else 0) % 2 ^ b =
            ((candList (S i₀))[acc.length]).val := by
          split_ifs
          · exact Nat.mod_eq_of_lt hval_lt
        rw [zero_mul, zero_add, hmod] at hspec
        have hv_lt : ((candList (S i₀))[acc.length]).val < N :=
          ((candList (S i₀))[acc.length]).isLt
        have hpref' : ((⟨_, hv_lt⟩ : Fin N) :: acc).reverse <+: candList (S i₀) := by
          obtain ⟨t, ht⟩ := hpref
          cases t with
          | nil =>
              rw [List.append_nil] at ht
              have hlen_c := congrArg List.length ht
              simp at hlen_c; omega
          | cons x xs =>
              refine ⟨xs, ?_⟩
              have hx : x = (candList (S i₀))[acc.length] := by
                have hget : (acc.reverse ++ x :: xs)[acc.length]'(by
                    rw [ht]; exact hlt) = x := by
                  simp
                simp_rw [← ht]; exact hget.symm
              rw [List.reverse_cons, List.append_assoc, List.singleton_append, Fin.eta, ← hx, ht]
        have hih := ih (⟨_, hv_lt⟩ :: acc) hpref' (by simp; omega)
        have hite_run : (if hv : ((candList (S i₀))[acc.length]).val < N then
            sendInitialCands i₀ b candList rem (⟨_, hv⟩ :: acc) cont
            else NIHProtocol.output ⟨0, NeZero.pos N⟩) =
            sendInitialCands i₀ b candList rem (⟨_, hv_lt⟩ :: acc) cont := by
          split_ifs
          · rfl
        rw [hspec.1, hite_run, hih.1, hspec.2, hite_run]
        refine ⟨rfl, ?_⟩
        have hsub : (candList (S i₀)).length - acc.length =
            ((candList (S i₀)).length - (⟨_, hv_lt⟩ :: acc).length) + 1 := by
          simp; omega
        rw [hsub]
        linarith [hih.2]
      · have hlen_eq : acc.reverse.length = (candList (S i₀)).length := by
          have := hpref.length_le; simp at this ⊢; omega
        have heq : acc.reverse = candList (S i₀) := hpref.eq_of_length hlen_eq
        simp only [decide_eq_false hlt, Bool.cond_false]
        rw [heq]; exact ⟨rfl, by omega⟩

private lemma sendInitialCands_depth_le {k N : ℕ} [NeZero N] (i₀ : Fin k) (b : ℕ)
    (candList : Finset (Fin N) → List (Fin N)) (rem : ℕ) (acc : List (Fin N))
    (cont : List (Fin N) → NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N))
    (d : ℕ) (hcont : ∀ l, l.length ≤ acc.length + rem → (cont l).depth ≤ d) :
    (sendInitialCands i₀ b candList rem acc cont).depth ≤ 1 + rem * (b + 1) + d := by
  induction rem generalizing acc with
  | zero =>
      simp only [sendInitialCands, zero_mul, add_zero]
      exact (hcont acc.reverse (by simp)).trans (Nat.le_add_left _ _)
  | succ rem ih =>
      simp only [sendInitialCands, NIHProtocol.depth_send]
      have h0 : (cont acc.reverse).depth ≤ d := hcont acc.reverse (by simp)
      have h1 := readNatBits_depth_le i₀
        (fun Si =>
          if h : acc.length < (candList Si).length then ((candList Si)[acc.length]).val else 0)
        b 0 (1 + rem * (b + 1) + d)
        (fun v => if hv : v < N then sendInitialCands i₀ b candList rem (⟨v, hv⟩ :: acc) cont
          else NIHProtocol.output ⟨0, NeZero.pos N⟩)
        (fun v => by
          split_ifs with hv
          · exact ih (⟨v, hv⟩ :: acc) (fun l hl => hcont l (by simp at hl; omega))
          · simp [NIHProtocol.depth_output])
      calc max (cont acc.reverse).depth _ + 1
          ≤ max d (b + (1 + rem * (b + 1) + d)) + 1 := by omega
        _ = 1 + (rem + 1) * (b + 1) + d := by
            have hmax2 : max d (b + (1 + rem * (b + 1) + d)) = b + (1 + rem * (b + 1) + d) :=
              max_eq_right (by omega)
            rw [hmax2]
            ring

/-- Deterministic prefix of `B` elements from `S` ordered by permutation `σ`. -/
noncomputable def pickByPermList {N : ℕ} (σ : Equiv.Perm (Fin N)) (B : ℕ)
    (S : Finset (Fin N)) : List (Fin N) :=
  (((S.image σ).sort (· ≤ ·)).take B).map σ.symm

lemma pickByPermList_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) (B : ℕ)
    (S : Finset (Fin N)) :
    pickByPermList σ B S = (((S.image σ).sort (· ≤ ·)).take B).map σ.symm := by
  rw [pickByPermList]

lemma list_toFinset_map_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (l : List α) (f : α → β) : (l.map f).toFinset = l.toFinset.image f := by
  ext b; simp

lemma pickByPermList_subset {N : ℕ} (σ : Equiv.Perm (Fin N)) (B : ℕ)
    (S : Finset (Fin N)) : ∀ a ∈ pickByPermList σ B S, a ∈ S := by
  intro a ha
  rw [pickByPermList, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hb' := (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hb)
  obtain ⟨a', ha', ha'b⟩ := Finset.mem_image.mp hb'
  rwa [← ha'b, Equiv.symm_apply_apply]

lemma pickByPermList_length {N : ℕ} (σ : Equiv.Perm (Fin N)) (B : ℕ)
    (S : Finset (Fin N)) : (pickByPermList σ B S).length = min B S.card := by
  rw [pickByPermList, List.length_map, List.length_take, Finset.length_sort,
    Finset.card_image_of_injective _ σ.injective]

lemma pickByPermList_nodup {N : ℕ} (σ : Equiv.Perm (Fin N)) (B : ℕ)
    (S : Finset (Fin N)) : (pickByPermList σ B S).Nodup := by
  rw [pickByPermList]
  exact List.Nodup.map σ.symm.injective (Finset.sort_nodup (S.image σ) (· ≤ ·)).take

lemma pickByPermList_equivariant {N : ℕ} (σ π : Equiv.Perm (Fin N)) (B : ℕ)
    (S : Finset (Fin N)) :
    pickByPermList (σ * π⁻¹) B (S.image π) = (pickByPermList σ B S).map π := by
  have himg : (S.image π).image (σ * π⁻¹) = S.image σ := by ext b; simp
  have hsymm : ∀ b : Fin N, (σ * π⁻¹).symm b = π (σ.symm b) := fun b => rfl
  rw [pickByPermList, himg, pickByPermList, List.map_map]
  exact List.map_congr_left fun b _ => hsymm b

/-- Candidate-list protocol where party `i₀` sends `B` elements and the remaining parties filter. -/
noncomputable def setInterCandidateProtocol (k N : ℕ) [NeZero N]
    (i₀ : Fin k) (B : ℕ) (candList : Finset (Fin N) → List (Fin N)) :
    NIHProtocol (fun _ : Fin k => Finset (Fin N)) (Fin N) :=
  sendInitialCands i₀ (Nat.clog 2 N) candList B []
    (filterAllParties ((List.finRange k).erase i₀))

lemma setInterCandidateProtocol_depth_le {k N : ℕ} [NeZero N]
    (i₀ : Fin k) (B : ℕ) (candList : Finset (Fin N) → List (Fin N)) :
    (setInterCandidateProtocol k N i₀ B candList).depth ≤
      1 + B * (Nat.clog 2 N + 1) + (k - 1) * B := by
  rw [setInterCandidateProtocol]
  refine sendInitialCands_depth_le i₀ (Nat.clog 2 N) candList B [] _ ((k - 1) * B)
    fun l hl => ?_
  have hlen : ((List.finRange k).erase i₀).length = k - 1 := by
    rw [List.length_erase_of_mem (List.mem_finRange i₀), List.length_finRange]
  refine (filterAllParties_depth_le _ l).trans ?_
  rw [hlen]; exact Nat.mul_le_mul_left _ (by simpa using hl)

lemma setInterCandidateProtocol_pathLen_le {k N : ℕ} [NeZero N]
    (i₀ : Fin k) (B : ℕ) (candList : Finset (Fin N) → List (Fin N))
    (hcand_len : ∀ Si, (candList Si).length ≤ B) (S : ∀ _ : Fin k, Finset (Fin N)) :
    pathLen (setInterCandidateProtocol k N i₀ B candList) S ≤
      1 + (candList (S i₀)).length * (Nat.clog 2 N + 1) +
        pathLen (filterAllParties ((List.finRange k).erase i₀) (candList (S i₀))) S := by
  have hb : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by omega) N
  have hspec := sendInitialCands_spec i₀ (Nat.clog 2 N) hb candList B []
    (filterAllParties ((List.finRange k).erase i₀)) S List.nil_prefix
    (by simpa using hcand_len (S i₀))
  simpa [setInterCandidateProtocol] using hspec.2

lemma setInterCandidateProtocol_correct {k N : ℕ} [NeZero N]
    (i₀ : Fin k) (B : ℕ) (candList : Finset (Fin N) → List (Fin N))
    (hcand_sub : ∀ Si a, a ∈ candList Si → a ∈ Si)
    (hcand_len : ∀ Si, (candList Si).length ≤ B)
    (S : ∀ _ : Fin k, Finset (Fin N))
    (hhit : ∃ a ∈ candList (S i₀), ∀ j : Fin k, j ≠ i₀ → a ∈ S j) :
    setInterRel S ((setInterCandidateProtocol k N i₀ B candList).run S) := by
  have hb : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by omega) N
  have hspec := sendInitialCands_spec i₀ (Nat.clog 2 N) hb candList B []
    (filterAllParties ((List.finRange k).erase i₀)) S List.nil_prefix
    (by simpa using hcand_len (S i₀))
  rw [setInterCandidateProtocol, hspec.1]
  have hhit' : ∃ a ∈ candList (S i₀), ∀ p ∈ (List.finRange k).erase i₀, a ∈ S p := by
    obtain ⟨a, ha, hall⟩ := hhit
    exact ⟨a, ha, fun p hp => hall p ((List.nodup_finRange k).mem_erase_iff.mp hp).1⟩
  obtain ⟨hmem_cand, hmem_ps⟩ := filterAllParties_run_mem _ (candList (S i₀)) S hhit'
  intro j
  by_cases hj : j = i₀
  · subst hj; exact hcand_sub (S j) _ hmem_cand
  · exact hmem_ps j ((List.mem_erase_of_ne hj).mpr (List.mem_finRange j))

/-! ### 3. Bernoulli Product & `PMF.bind` Outer-Measure Helpers -/

lemma hardnessDist3_apply_toReal {k N : ℕ} (hN : 1 ≤ N) {α : Fin k → ℝ}
    (hα0 : ∀ i, 0 ≤ α i) (S : ∀ _ : Fin k, Finset (Fin N)) :
    ((hardnessDist3 α hN hα0) S).toReal =
      ∏ i : Fin k, ∏ a : Fin N,
        if a ∈ S i then (N : ℝ) ^ (-α i) else 1 - (N : ℝ) ^ (-α i) := by
  rw [hardnessDist3_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  let p := (N : ℝ) ^ (-α i)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hN) (neg_nonpos.mpr (hα0 i))
  let b := boolBernoulliPMF p hp0 hp1
  let fS : Fin N → Bool := fun a => decide (a ∈ S i)
  have huniq : ∀ f : Fin N → Bool, (Finset.univ.filter (fun a => f a = true) = S i) ↔ f = fS := by
    intro f; constructor
    · intro hf; ext a; simp only [fS, ← hf, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    · intro hf; subst hf; ext a; simp [fS]
  rw [PMF.map_apply, tsum_eq_single fS]
  · have hfS : S i = Finset.univ.filter (fun a => fS a = true) := ((huniq fS).mpr rfl).symm
    refine (congrArg ENNReal.toReal
      (a₂ := Cslib.Probability.PMF.pi (fun _ : Fin N => b) fS) ?_).trans ?_
    · convert ite_eq_left_iff.mpr fun h => absurd hfS h
    · rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun a _ => ?_
      dsimp only [fS, b]; rw [boolBernoulliPMF_apply]
      by_cases ha : a ∈ S i <;> simp [p, ha, hp0, sub_nonneg.mpr hp1]
  · intro f hf
    have hne : S i ≠ Finset.univ.filter (fun a => f a = true) := fun h => hf ((huniq f).mp h.symm)
    convert ite_eq_right_iff.mpr fun h => absurd h hne

lemma pi_finset_split_coord {k N : ℕ} (i₀ : Fin k) (w : Fin k → Bool → ℝ)
    (g : Finset (Fin N) → ({j : Fin k // j ≠ i₀} → Finset (Fin N)) → ℝ) :
    ∑ S : ∀ _ : Fin k, Finset (Fin N),
      (∏ i : Fin k, ∏ a : Fin N, w i (decide (a ∈ S i))) *
        g (S i₀) (fun j => S j.1) =
    ∑ S₀ : Finset (Fin N),
      (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) *
      ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
        (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j))) *
          g S₀ S' := by
  let e : (∀ _ : Fin k, Finset (Fin N)) ≃
      (Finset (Fin N) × ({j : Fin k // j ≠ i₀} → Finset (Fin N))) :=
    { toFun := fun S => (S i₀, fun j => S j.1)
      invFun := fun p i => if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun S => funext fun i => by by_cases h : i = i₀ <;> simp [h]
      right_inv := fun ⟨S₀, S'⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S₀ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S' _ => ?_
  have hS0 : e.symm (S₀, S') i₀ = S₀ := by simp [e]
  have hS' : (fun j : {j : Fin k // j ≠ i₀} => e.symm (S₀, S') j.1) = S' := by
    ext j a; simp [e, j.2]
  have hprod : (∏ i : Fin k, ∏ a : Fin N, w i (decide (a ∈ e.symm (S₀, S') i))) =
      (∏ a : Fin N, w i₀ (decide (a ∈ S₀))) *
      ∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hS0]
    congr 1
    refine Finset.prod_bij (fun j (hj : j ∈ Finset.univ.erase i₀) =>
        (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : Fin k // j ≠ i₀}))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      fun j hj => by
        simp [e, (Finset.mem_erase.mp hj).1]
  rw [hprod, hS0, hS']; ring

private lemma pi_finset_other_prod {k N : ℕ} (i₀ : Fin k) (w : Fin k → Bool → ℝ)
    (g : Fin N → ({j : Fin k // j ≠ i₀} → Bool) → ℝ) :
    ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
      (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j))) *
        (∏ a : Fin N, g a (fun j => decide (a ∈ S' j))) =
    ∏ a : Fin N, ∑ v : {j : Fin k // j ≠ i₀} → Bool,
      g a v * ∏ j : {j : Fin k // j ≠ i₀}, w j.1 (v j) := by
  let e : ({j : Fin k // j ≠ i₀} → Finset (Fin N)) ≃ (Fin N → {j : Fin k // j ≠ i₀} → Bool) :=
    { toFun := fun S' a j => decide (a ∈ S' j)
      invFun := fun f j => Finset.univ.filter fun a => f a j = true
      left_inv := fun S' => funext fun j => by ext a; simp
      right_inv := fun f => funext fun a => funext fun j => by simp }
  rw [← Equiv.sum_comp e.symm]
  have hswap : ∀ f : Fin N → {j : Fin k // j ≠ i₀} → Bool,
      (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ e.symm f j))) *
        (∏ a : Fin N, g a (fun j => decide (a ∈ e.symm f j))) =
      ∏ a : Fin N, g a (f a) * ∏ j : {j : Fin k // j ≠ i₀}, w j.1 (f a j) := by
    intro f
    have he : ∀ j a, decide (a ∈ e.symm f j) = f a j := fun j a => by simp [e]
    simp_rw [he]
    rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => by ring
  simp_rw [hswap]
  exact (Fintype.prod_sum fun a v => g a v * ∏ j : {j : Fin k // j ≠ i₀}, w j.1 (v j)).symm

lemma bernoulli_sum_other_miss {k N : ℕ} (p : Fin k → ℝ) (i₀ : Fin k) (M₁ : Finset (Fin N)) :
    ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
      (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N,
        (if a ∈ S' j then p j.1 else 1 - p j.1)) *
      (if (∀ a ∈ M₁, ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j) then (1 : ℝ) else 0) =
    (1 - ∏ j : {j : Fin k // j ≠ i₀}, p j.1) ^ M₁.card := by
  let w : Fin k → Bool → ℝ := fun i b => if b then p i else 1 - p i
  let w' : {j : Fin k // j ≠ i₀} → Bool → ℝ := fun j b => w j.1 b
  let g : Fin N → ({j : Fin k // j ≠ i₀} → Bool) → ℝ := fun a v =>
    if a ∈ M₁ then (if ∃ j : {j : Fin k // j ≠ i₀}, v j = false then 1 else 0) else 1
  have hprod_g : ∀ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
      (if (∀ a ∈ M₁, ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j) then (1 : ℝ) else 0) =
      ∏ a : Fin N, g a (fun j => decide (a ∈ S' j)) := by
    intro S'
    by_cases hall : ∀ a ∈ M₁, ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j
    · rw [ite_eq_left_iff.mpr fun h => absurd hall h]; symm; refine Finset.prod_eq_one fun a _ => ?_
      dsimp only [g]; by_cases ha : a ∈ M₁
      · rw [ite_eq_left_iff.mpr fun h => absurd ha h]; obtain ⟨j, hj⟩ := hall a ha
        exact ite_eq_left_iff.mpr fun h => absurd ⟨j, by simp [hj]⟩ h
      · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hall]; push Not at hall
      obtain ⟨a₀, ha₀, hnone⟩ := hall
      symm; refine Finset.prod_eq_zero (Finset.mem_univ a₀) ?_
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd ha₀ h]
      exact ite_eq_right_iff.mpr fun ⟨j, hj⟩ => by simp [hnone j] at hj
  have hsum_v : ∀ a : Fin N,
      (∑ v : {j : Fin k // j ≠ i₀} → Bool, g a v * ∏ j : {j : Fin k // j ≠ i₀}, w j.1 (v j)) =
      if a ∈ M₁ then 1 - ∏ j : {j : Fin k // j ≠ i₀}, p j.1 else 1 := by
    intro a
    have htot : (∑ v : {j : Fin k // j ≠ i₀} → Bool, ∏ j : {j : Fin k // j ≠ i₀}, w j.1 (v j)) =
        1 := by
      change (∑ v : {j : Fin k // j ≠ i₀} → Bool, ∏ j, w' j (v j)) = 1
      rw [← Fintype.prod_sum (fun j b => w' j b)]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Fintype.sum_bool]; simp [w', w]
    by_cases ha : a ∈ M₁
    · rw [ite_eq_left_iff.mpr fun h => absurd ha h]
      have hsplit : ∀ v : {j : Fin k // j ≠ i₀} → Bool,
          g a v * (∏ j, w j.1 (v j)) =
            (∏ j, w j.1 (v j)) -
            (if v = (fun _ => true) then ∏ j, w j.1 (v j) else 0) := by
        intro v; dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd ha h]
        by_cases hv : v = fun _ => true
        · subst hv; simp
        · have hex : ∃ j, v j = false := by
            by_contra h; push Not at h; apply hv; ext j; exact Bool.eq_true_of_not_eq_false (h j)
          simp [hv, hex]
      simp_rw [hsplit, Finset.sum_sub_distrib, htot, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [w]
    · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
      have hg1 : ∀ v, g a v = 1 := fun v => by simp [g, ha]
      simp_rw [hg1, one_mul]; exact htot
  have hmain := pi_finset_other_prod i₀ w g
  have hmatch : ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
      (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j))) *
        (∏ a : Fin N, g a (fun j => decide (a ∈ S' j))) =
      ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
        (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, if a ∈ S' j then p j.1 else 1 - p j.1) *
        (if (∀ a ∈ M₁, ∃ j : {j : Fin k // j ≠ i₀}, a ∉ S' j) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [← hprod_g S']; congr 1
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ => ?_
    by_cases ha : a ∈ S' j <;> simp [w, ha]
  rw [← hmatch, hmain]
  simp_rw [hsum_v]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma bernoulli_sum_other_subinter {k N : ℕ} (p : Fin k → ℝ) (i₀ : Fin k)
    (T : Finset {j : Fin k // j ≠ i₀}) (a₀ : Fin N) :
    ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
      (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N,
        (if a ∈ S' j then p j.1 else 1 - p j.1)) *
      (if (∀ j ∈ T, a₀ ∈ S' j) then (1 : ℝ) else 0) =
    ∏ j ∈ T, p j.1 := by
  let w : Fin k → Bool → ℝ := fun i b => if b then p i else 1 - p i
  let g : Fin N → ({j : Fin k // j ≠ i₀} → Bool) → ℝ := fun a v =>
    if a = a₀ then (if ∀ j ∈ T, v j = true then 1 else 0) else 1
  have hprod_g : ∀ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
      (if (∀ j ∈ T, a₀ ∈ S' j) then (1 : ℝ) else 0) =
      ∏ a : Fin N, g a (fun j => decide (a ∈ S' j)) := by
    intro S'
    rw [Finset.prod_eq_single a₀]
    · dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      by_cases hall : ∀ j ∈ T, a₀ ∈ S' j
      · rw [ite_eq_left_iff.mpr fun h => absurd hall h,
          ite_eq_left_iff.mpr fun h => absurd (fun j hj => decide_eq_true (hall j hj)) h]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hall,
          ite_eq_right_iff.mpr fun h => absurd (fun j hj => decide_eq_true_eq.mp (h j hj)) hall]
    · intro a _ hne; dsimp only [g]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]
    · intro h; exact absurd (Finset.mem_univ a₀) h
  have hsum_v : ∀ a : Fin N,
      (∑ v : {j : Fin k // j ≠ i₀} → Bool, g a v * ∏ j : {j : Fin k // j ≠ i₀}, w j.1 (v j)) =
      if a = a₀ then ∏ j ∈ T, p j.1 else 1 := by
    intro a
    let w' : {j : Fin k // j ≠ i₀} → Bool → ℝ := fun j b => w j.1 b
    have htot : (∑ v : {j : Fin k // j ≠ i₀} → Bool, ∏ j : {j : Fin k // j ≠ i₀}, w j.1 (v j)) =
        1 := by
      change (∑ v : {j : Fin k // j ≠ i₀} → Bool, ∏ j, w' j (v j)) = 1
      rw [← Fintype.prod_sum (fun j b => w' j b)]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [Fintype.sum_bool]; simp [w', w]
    by_cases ha : a = a₀
    · rw [ite_eq_left_iff.mpr fun h => absurd ha h]
      have hrewrite : ∀ v : {j : Fin k // j ≠ i₀} → Bool,
          g a v * (∏ j : {j : Fin k // j ≠ i₀}, w j.1 (v j)) =
            ∏ j : {j : Fin k // j ≠ i₀},
              (if j ∈ T then (if v j = true then p j.1 else 0) else w j.1 (v j)) := by
        intro v; dsimp only [g]; rw [ite_eq_left_iff.mpr fun h => absurd ha h]
        by_cases hall : ∀ j ∈ T, v j = true
        · rw [ite_eq_left_iff.mpr fun h => absurd hall h, one_mul]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j ∈ T
          · simp [hj, hall j hj, w]
          · simp [hj]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hall, zero_mul]
          symm; push Not at hall; obtain ⟨j₀, hj₀, hfalse⟩ := hall
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          simp [hj₀, hfalse]
      simp_rw [hrewrite]
      let f' : {j : Fin k // j ≠ i₀} → Bool → ℝ := fun j b =>
        if j ∈ T then (if b = true then p j.1 else 0) else w j.1 b
      have hpf : (∑ v : {j : Fin k // j ≠ i₀} → Bool, ∏ j : {j : Fin k // j ≠ i₀}, f' j (v j)) =
          ∏ j : {j : Fin k // j ≠ i₀}, ∑ b : Bool, f' j b := (Fintype.prod_sum f').symm
      rw [show (∑ v : {j : Fin k // j ≠ i₀} → Bool,
          ∏ j : {j : Fin k // j ≠ i₀},
            if j ∈ T then (if v j = true then p j.1 else 0) else w j.1 (v j)) =
          ∏ j : {j : Fin k // j ≠ i₀}, ∑ b : Bool, f' j b from hpf]
      calc ∏ j : {j : Fin k // j ≠ i₀}, ∑ b : Bool, f' j b
          = ∏ j : {j : Fin k // j ≠ i₀}, if j ∈ T then p j.1 else 1 := by
              refine Finset.prod_congr rfl fun j _ => ?_
              by_cases hj : j ∈ T
              · simp [f', hj]
              · simp [f', hj, w]
        _ = ∏ j ∈ T, p j.1 := by
              rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
    · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
      have hg1 : ∀ v, g a v = 1 := fun v => by simp [g, ha]
      simp_rw [hg1, one_mul]; exact htot
  have hmain := pi_finset_other_prod i₀ w g
  have hmatch : ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
      (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, w j.1 (decide (a ∈ S' j))) *
        (∏ a : Fin N, g a (fun j => decide (a ∈ S' j))) =
      ∑ S' : {j : Fin k // j ≠ i₀} → Finset (Fin N),
        (∏ j : {j : Fin k // j ≠ i₀}, ∏ a : Fin N, if a ∈ S' j then p j.1 else 1 - p j.1) *
        (if (∀ j ∈ T, a₀ ∈ S' j) then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [← hprod_g S']; congr 1
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun a _ => ?_
    by_cases ha : a ∈ S' j <;> simp [w, ha]
  rw [← hmatch, hmain]
  simp_rw [hsum_v, Finset.prod_ite_eq', Finset.mem_univ, ite_true]

lemma bind_map_eval_toOuterMeasure_eq {α β γ : Type*}
    (D : PMF α) (μ : PMF γ) (eval : γ → α → β) (R : α → β → Prop) :
    (D.bind fun x => μ.map fun c => (x, eval c x)).toOuterMeasure {xp | R xp.1 xp.2} =
      ∑' c, μ c * D.toOuterMeasure {x | R x (eval c x)} := by
  classical
  let E : Set (α × β) := {xp | R xp.1 xp.2}
  rw [PMF.toOuterMeasure_apply]
  have h1 : ∀ xp, E.indicator (D.bind fun x => μ.map fun c => (x, eval c x)) xp =
      ∑' c, μ c * ∑' x, D x *
        if (x, eval c x) ∈ E ∧ (x, eval c x) = xp then (1 : ℝ≥0∞) else 0 := by
    intro xp
    by_cases hxp : xp ∈ E
    · rw [Set.indicator_of_mem hxp, PMF.bind_apply]
      simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun c => ?_
      refine tsum_congr fun x => ?_
      by_cases heq : (x, eval c x) = xp
      · subst heq
        trans (D x * μ c)
        · congr 1; split_ifs with h <;> [rfl; exact absurd rfl h]
        · symm; split_ifs with h <;> [simp [mul_comm]; exact absurd ⟨hxp, rfl⟩ h]
      · have hne : xp ≠ (x, eval c x) := Ne.symm heq
        trans (0 : ℝ≥0∞)
        · split_ifs with h <;> [exact absurd h hne; simp]
        · symm; split_ifs with h <;> [exact absurd h.2 heq; simp]
    · rw [Set.indicator_of_notMem hxp]
      symm; rw [tsum_eq_zero_iff]; intro c
      rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro x
      rw [mul_eq_zero]; right; split_ifs with h
      · exact absurd (h.2 ▸ h.1) hxp
      · rfl
  rw [show (∑' xp, {xp | R xp.1 xp.2}.indicator (D.bind fun x => μ.map fun c => (x, eval c x)) xp) =
      ∑' xp, ∑' c, μ c * ∑' x, D x *
        if (x, eval c x) ∈ E ∧ (x, eval c x) = xp then (1 : ℝ≥0∞) else 0 from tsum_congr h1]
  rw [tsum_comm]
  refine tsum_congr fun c => ?_
  rw [ENNReal.tsum_mul_left]; congr 1
  rw [tsum_comm, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left]
  have hmem : x ∈ {x | R x (eval c x)} ↔ (x, eval c x) ∈ E := Iff.rfl
  by_cases hxE : (x, eval c x) ∈ E
  · rw [Set.indicator_of_mem (hmem.mpr hxE)]
    have hsum : (∑' xp, if (x, eval c x) ∈ E ∧ (x, eval c x) = xp then (1 : ℝ≥0∞) else 0) = 1 := by
      rw [tsum_eq_single (x, eval c x)]
      · simp [hxE]
      · intro xp hne
        split_ifs with h <;> [exact absurd h.2 (Ne.symm hne); rfl]
    rw [hsum, mul_one]
  · rw [Set.indicator_of_notMem (fun h => hxE (hmem.mp h))]
    have hsum : (∑' xp, if (x, eval c x) ∈ E ∧ (x, eval c x) = xp then (1 : ℝ≥0∞) else 0) = 0 := by
      rw [tsum_eq_zero_iff]; intro xp; split_ifs with h
      · exact absurd h.1 hxE
      · rfl
    rw [hsum, mul_zero]

end Papers.lipics_ccc_2025_33
