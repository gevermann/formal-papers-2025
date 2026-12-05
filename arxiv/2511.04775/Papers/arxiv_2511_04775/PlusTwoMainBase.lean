module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2511_04775.Defs
public import Papers.arxiv_2511_04775.GraphTools
public import Papers.arxiv_2511_04775.MinPlus
public import Papers.arxiv_2511_04775.MinPlusGroups
public import Papers.arxiv_2511_04775.MinPlusGroupsBase
public import Papers.arxiv_2511_04775.PlusTwoCommon
public import Papers.arxiv_2511_04775.PlusTwoWarmup
public import Papers.arxiv_2511_04775.RectMatMul
public import Papers.arxiv_2511_04775.SparseAPSP
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Bounded-Degree $+2$-Approximate APSP (Lemma 3.5)

Formalizes the randomized bounded-degree $+2$-approximate APSP subroutine of
Jin–Kirkpatrick–Stawarz–Williams (`arXiv:2511.04775`):

* **PMF event probability and sequencing**: `pmfProb`, `seqPMF`, and independent union-bound
  lemmas used to combine randomized subroutines across dyadic degree scales.
* **Lemma 3.5** (`lem:newnew`, `main.tex:622-643`): randomized bounded-degree $+2$-APSP combining
  the cluster decomposition (`lem:decomp`), group-bounded-difference $(\min,+)$-product
  (`lem:minplusgroups`), and two symmetric rounds of remainder extension (`lem:extendtoall`),
  achieving failure probability `≤ 1 / (n + 1)^c` and worst-case cost
  $\widetilde{O}((c+1)(n^2 d + (n/d)^2 (n/D) + q \mathrm{MM}(n, n/D, n) +
  (n/d)^2 \mathrm{MM}(d, \lceil n/(Dq) \rceil, d)))$.

## Main definitions

* `Papers.arxiv_2511_04775.pmfProb`, `seqPMF`: event probability on `PMF` and independent
  sequencing of a list of `PMF`s with union bound.
* `Papers.arxiv_2511_04775.plusTwoMainDegProg`: randomized bounded-degree $+2$-APSP program
  (Lemma 3.5).

## Main results

* `Papers.arxiv_2511_04775.lem_newnew`: Lemma 3.5 (`lem:newnew`).
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Algorithms.Dijkstra Finset

/-! ### PMF event probability and independent list sequencing -/

section PMFUnionBound

/-- Probability of an event `E : α → Prop` under a `PMF α`. -/
@[expose] noncomputable def pmfProb {α : Type*} (P : PMF α) (E : α → Prop) : ENNReal := by
  classical
  exact ∑' a, if E a then P a else 0

theorem pmfProb_le_one {α : Type*} (P : PMF α) (E : α → Prop) : pmfProb P E ≤ 1 := by
  classical
  unfold pmfProb
  calc (∑' a, if E a then P a else 0) ≤ ∑' a, P a :=
        tsum_le_tsum fun a => by split_ifs <;> simp
    _ = 1 := P.tsum_coe

theorem pmfProb_mono {α : Type*} (P : PMF α) {E₁ E₂ : α → Prop} (h : ∀ a, E₁ a → E₂ a) :
    pmfProb P E₁ ≤ pmfProb P E₂ := by
  classical
  unfold pmfProb
  refine tsum_le_tsum fun a => ?_
  by_cases h1 : E₁ a
  · simp [h1, h a h1]
  · simp [h1]

theorem pmfProb_add_compl {α : Type*} (P : PMF α) (E : α → Prop) :
    pmfProb P E + pmfProb P (fun a => ¬ E a) = 1 := by
  classical
  unfold pmfProb
  rw [← tsum_add]
  convert P.tsum_coe using 1
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [h]

theorem pmfProb_map {α β : Type*} (P : PMF α) (f : α → β) (E : β → Prop) :
    pmfProb (P.map f) E = pmfProb P (fun a => E (f a)) := by
  classical
  unfold pmfProb
  have h1 : ∀ b : β, (if E b then (P.map f) b else 0) =
      ∑' a : α, if E b ∧ b = f a then P a else 0 := by
    intro b
    by_cases hEb : E b
    · simp only [hEb, ite_true, true_and, PMF.map_apply]
    · simp only [hEb, ite_false, false_and, tsum_zero]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a)]
  · by_cases hE : E (f a) <;> simp [hE]
  · intro b hb; simp [hb]

theorem pmfProb_bind {α β : Type*} (P : PMF α) (f : α → PMF β) (E : β → Prop) :
    pmfProb (P.bind f) E = ∑' a : α, P a * pmfProb (f a) E := by
  classical
  unfold pmfProb
  have h1 : ∀ b : β, (if E b then (P.bind f) b else 0) =
      ∑' a : α, P a * (if E b then (f a) b else 0) := by
    intro b
    by_cases hEb : E b
    · simp [hEb, PMF.bind_apply]
    · simp [hEb]
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left]

theorem pmfProb_pure_compl {α : Type*} (x : α) {E : α → Prop} (hx : E x) :
    pmfProb (PMF.pure x) (fun a => ¬ E a) = 0 := by
  classical
  unfold pmfProb
  rw [tsum_eq_zero_iff]
  intro a
  by_cases ha : a = x
  · subst ha; simp [hx]
  · simp [PMF.pure_apply, ha]

theorem pmfProb_eq_singleton {α : Type*} (P : PMF α) (x : α) :
    pmfProb P (fun a => a = x) = P x := by
  classical
  unfold pmfProb
  rw [tsum_eq_single x]
  · simp
  · intro a ha; simp [ha]

theorem pmfProb_toReal_ge_of_compl_le {α : Type*} (P : PMF α) {E : α → Prop} {δ : ℝ}
    (hδ : 0 ≤ δ) (hfail : pmfProb P (fun a => ¬ E a) ≤ ENNReal.ofReal δ) :
    1 - δ ≤ (pmfProb P E).toReal := by
  have hadd := pmfProb_add_compl P E
  have h1 : pmfProb P E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pmfProb_le_one P E)
  have h2 : pmfProb P (fun a => ¬ E a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmfProb_le_one P _)
  have hsumR : (pmfProb P E).toReal + (pmfProb P (fun a => ¬ E a)).toReal = 1 := by
    have := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_one] at this
    exact this
  have hfailR : (pmfProb P (fun a => ¬ E a)).toReal ≤ δ := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfail
    rwa [ENNReal.toReal_ofReal hδ] at this
  linarith

theorem pmfProb_compl_le_of_toReal_ge {α : Type*} (P : PMF α) {E : α → Prop} {δ : ℝ}
    (hsucc : 1 - δ ≤ (pmfProb P E).toReal) :
    pmfProb P (fun a => ¬ E a) ≤ ENNReal.ofReal δ := by
  have hadd := pmfProb_add_compl P E
  have h1 : pmfProb P E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (pmfProb_le_one P E)
  have h2 : pmfProb P (fun a => ¬ E a) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmfProb_le_one P _)
  have hsumR : (pmfProb P E).toReal + (pmfProb P (fun a => ¬ E a)).toReal = 1 := by
    have := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_one] at this
    exact this
  have hfailR : (pmfProb P (fun a => ¬ E a)).toReal ≤ δ := by linarith
  calc pmfProb P (fun a => ¬ E a) = ENNReal.ofReal (pmfProb P (fun a => ¬ E a)).toReal :=
        (ENNReal.ofReal_toReal h2).symm
    _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hfailR

/-- Independent product sequencing of a list of `PMF`s. -/
noncomputable def seqPMF {α : Type*} : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p :: ps => p.bind fun x => (seqPMF ps).map fun xs => x :: xs

theorem mem_support_seqPMF {α : Type*} :
    ∀ (ps : List (PMF α)) (xs : List α),
      xs ∈ (seqPMF ps).support ↔ List.Forall₂ (fun x p => x ∈ p.support) xs ps
  | [], xs => by
    simp only [seqPMF, PMF.support_pure, Set.mem_singleton_iff]
    constructor
    · rintro rfl; exact List.Forall₂.nil
    · intro h; cases h; rfl
  | p :: ps, xs => by
    simp only [seqPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
    constructor
    · rintro ⟨x, hx, ys, hys, rfl⟩
      exact List.Forall₂.cons hx ((mem_support_seqPMF ps ys).mp hys)
    · intro h
      cases h with
      | cons hx hrest =>
        exact ⟨_, hx, _, (mem_support_seqPMF ps _).mpr hrest, rfl⟩

theorem pmfFail_seqPMF_le {α : Type*} :
    ∀ (ps : List (PMF α)) (Es : List (α → Prop)), ps.length = Es.length →
      pmfProb (seqPMF ps) (fun xs => ¬ List.Forall₂ (fun x E => E x) xs Es) ≤
        (List.zipWith (fun p E => pmfProb p (fun x => ¬ E x)) ps Es).sum
  | [], [], _ => by
    simp only [seqPMF, List.zipWith_nil_left, List.sum_nil]
    exact (pmfProb_pure_compl (E := fun xs => List.Forall₂ (fun x (F : α → Prop) => F x) xs []) []
      List.Forall₂.nil).le
  | p :: ps, E :: Es, hlen => by
    classical
    simp only [seqPMF, List.zipWith_cons_cons, List.sum_cons]
    rw [pmfProb_bind]
    have hstep : ∀ x : α,
        p x * pmfProb ((seqPMF ps).map fun xs => x :: xs)
            (fun xs => ¬ List.Forall₂ (fun a F => F a) xs (E :: Es)) ≤
          (if ¬ E x then p x else 0) +
            p x * pmfProb (seqPMF ps) (fun xs => ¬ List.Forall₂ (fun a F => F a) xs Es) := by
      intro x
      rw [pmfProb_map]
      by_cases hEx : E x
      · simp only [hEx, not_true_eq_false, ite_false, zero_add]
        have hiff : ∀ xs, (¬ List.Forall₂ (fun a F => F a) (x :: xs) (E :: Es)) →
            ¬ List.Forall₂ (fun a F => F a) xs Es := fun xs h hrest =>
          h (List.Forall₂.cons hEx hrest)
        exact mul_le_mul_right (pmfProb_mono (seqPMF ps) hiff) (p x)
      · simp only [hEx, not_false_eq_true, ite_true]
        calc p x * pmfProb (seqPMF ps)
              (fun xs => ¬ List.Forall₂ (fun a F => F a) (x :: xs) (E :: Es))
            ≤ p x * 1 := mul_le_mul_right (pmfProb_le_one _ _) (p x)
          _ = p x := mul_one _
          _ ≤ p x + _ := le_self_add
    have ih := pmfFail_seqPMF_le ps Es (by simpa using hlen)
    calc (∑' x : α, p x * pmfProb ((seqPMF ps).map fun xs => x :: xs)
            (fun xs => ¬ List.Forall₂ (fun a F => F a) xs (E :: Es)))
        ≤ ∑' x : α, ((if ¬ E x then p x else 0) +
            p x * pmfProb (seqPMF ps) (fun xs => ¬ List.Forall₂ (fun a F => F a) xs Es)) :=
          tsum_le_tsum hstep
      _ = (∑' x : α, if ¬ E x then p x else 0) +
            ∑' x : α, p x * pmfProb (seqPMF ps) (fun xs => ¬ List.Forall₂ (fun a F => F a) xs Es) :=
          tsum_add
      _ = pmfProb p (fun x => ¬ E x) +
            (∑' x : α, p x) * pmfProb (seqPMF ps)
              (fun xs => ¬ List.Forall₂ (fun a F => F a) xs Es) := by
          rw [ENNReal.tsum_mul_right]
          congr 1
          unfold pmfProb
          exact tsum_congr fun x => by by_cases h : E x <;> simp [h]
      _ = pmfProb p (fun x => ¬ E x) +
            pmfProb (seqPMF ps) (fun xs => ¬ List.Forall₂ (fun a F => F a) xs Es) := by
          rw [p.tsum_coe, one_mul]
      _ ≤ pmfProb p (fun x => ¬ E x) +
            (List.zipWith (fun p E => pmfProb p (fun x => ¬ E x)) ps Es).sum :=
          add_le_add le_rfl ih

end PMFUnionBound

/-! ### Prime-window polylog bounds and Lemma 3.5 (`lem:newnew`) -/

section MainBoundedDegPlusTwo

private theorem natLog2_mul_le (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) := Nat.mul_lt_mul'' h1 h2
      _ = 2 ^ ((Nat.log 2 a + 1) + (Nat.log 2 b + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by congr 1; omega
  have hlt := Nat.log_lt_of_lt_pow (by positivity) hmul
  omega

private theorem natLog2_le_self (a : ℕ) : Nat.log 2 a ≤ a := by
  by_cases ha : a = 0
  · subst ha; simp
  have hpow : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha
  have hlin : Nat.log 2 a < 2 ^ Nat.log 2 a := Nat.lt_two_pow_self
  omega

/-- Universal integer constant for the prime-window polylog overhead in Lemma 3.5. -/
noncomputable def mainPrimeConst : ℕ :=
  3000 * (kPrime + 1) * (kPrime + 2) + 200

private theorem two_mul_primeWindowHalf_bound {n q : ℕ} (hq : 1 ≤ q) :
    let lg := Nat.log 2 (n + 2) + 1
    let lgQ := Nat.log 2 (q + 2) + 1
    2 * primeWindowHalf q (3 * n) ≤ mainPrimeConst * q * lg ^ 2 * lgQ ∧
    Nat.log 2 (16 * (2 * primeWindowHalf q (3 * n)) + 2) + 1 ≤ mainPrimeConst * lg * lgQ := by
  set lg := Nat.log 2 (n + 2) + 1
  set lgQ := Nat.log 2 (q + 2) + 1
  have hlg1 : 1 ≤ lg := Nat.succ_pos _
  have hlgQ1 : 1 ≤ lgQ := Nat.succ_pos _
  set kp := kPrime + 1
  have hk1 : 1 ≤ kp := Nat.succ_pos _
  have hkk : kPrime ≤ kp := Nat.le_succ _
  set B := Nat.log 2 (4 * (3 * n) + 10) + 1
  have hB_le : B ≤ 6 * lg := by
    have h1 : 4 * (3 * n) + 10 ≤ 2 ^ 4 * (n + 2) := by omega
    have h2 : Nat.log 2 (4 * (3 * n) + 10) ≤ Nat.log 2 (2 ^ 4 * (n + 2)) := Nat.log_mono_right h1
    have h3 := natLog2_mul_le (2 ^ 4) (n + 2)
    have h4 : Nat.log 2 (2 ^ 4) = 4 := by decide
    omega
  set M0 := max 8 (14 * kPrime * q * B)
  have hM0_le : M0 ≤ 84 * kp * q * lg := by
    have h1 : 14 * kPrime * q * B ≤ 14 * kp * q * (6 * lg) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right q (Nat.mul_le_mul_left 14 hkk)) hB_le
    have h2 : 14 * kp * q * (6 * lg) = 84 * kp * q * lg := by ring
    have h3 : 8 ≤ 84 * kp * q * lg := by
      have hpos : 1 ≤ kp * q * lg := Nat.mul_pos (Nat.mul_pos hk1 hq) hlg1
      have : 84 * kp * q * lg = 84 * (kp * q * lg) := by ring
      omega
    exact max_le h3 (by omega)
  have hlogK : Nat.log 2 (84 * kp) ≤ 7 + kp := by
    have h1 := natLog2_mul_le 84 kp
    have h84 : Nat.log 2 84 = 6 := by decide
    have hk_l := natLog2_le_self kp
    omega
  have hlogM0 : Nat.log 2 M0 + 2 ≤ (kp + 15) * lg * lgQ := by
    have h1 : Nat.log 2 M0 ≤ Nat.log 2 ((84 * kp) * (q * lg)) := by
      have : 84 * kp * q * lg = (84 * kp) * (q * lg) := by ring
      exact Nat.log_mono_right (this ▸ hM0_le)
    have h2 := natLog2_mul_le (84 * kp) (q * lg)
    have h3 := natLog2_mul_le q lg
    have h5 : Nat.log 2 q ≤ lgQ :=
      (Nat.log_mono_right (by omega : q ≤ q + 2)).trans (Nat.le_succ _)
    have h6 : Nat.log 2 lg ≤ lg := natLog2_le_self _
    have h7 : 1 ≤ lg * lgQ := Nat.mul_pos hlg1 hlgQ1
    have h8 : lg ≤ lg * lgQ := Nat.le_mul_of_pos_right lg hlgQ1
    have h9 : lgQ ≤ lg * lgQ := Nat.le_mul_of_pos_left lgQ hlg1
    have h10 : (kp + 15) * lg * lgQ = kp * (lg * lgQ) + 15 * (lg * lgQ) := by ring
    have h11 : kp ≤ kp * (lg * lgQ) := Nat.le_mul_of_pos_right _ h7
    omega
  have hp_raw : 2 * primeWindowHalf q (3 * n) ≤
      (168 * kp * (kp + 15)) * (q * lg ^ 2 * lgQ) := by
    have hbase := two_mul_primeWindowHalf_le q (3 * n)
    have h1 : 2 * M0 * (Nat.log 2 M0 + 2) ≤
        2 * (84 * kp * q * lg) * ((kp + 15) * lg * lgQ) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM0_le) hlogM0
    have hring : 2 * (84 * kp * q * lg) * ((kp + 15) * lg * lgQ) =
        (168 * kp * (kp + 15)) * (q * lg ^ 2 * lgQ) := by ring
    exact hbase.trans (h1.trans_eq hring)
  have h168_le : 168 * kp * (kp + 15) ≤ mainPrimeConst := by
    dsimp only [mainPrimeConst, kp]
    nlinarith only [hk1]
  have hp_le : 2 * primeWindowHalf q (3 * n) ≤ mainPrimeConst * q * lg ^ 2 * lgQ := by
    calc 2 * primeWindowHalf q (3 * n)
        ≤ (168 * kp * (kp + 15)) * (q * lg ^ 2 * lgQ) := hp_raw
      _ ≤ mainPrimeConst * (q * lg ^ 2 * lgQ) := Nat.mul_le_mul_right _ h168_le
      _ = mainPrimeConst * q * lg ^ 2 * lgQ := by ring
  refine ⟨hp_le, ?_⟩
  have h16_le : 16 * (2 * primeWindowHalf q (3 * n)) + 2 ≤
      (2856 * kp * (kp + 15)) * (q * lg ^ 2 * lgQ) := by
    have hpos : 1 ≤ q * lg ^ 2 * lgQ :=
      Nat.mul_pos (Nat.mul_pos hq (Nat.one_le_pow 2 lg hlg1)) hlgQ1
    have h2le : 2 ≤ 168 * kp * (kp + 15) * (q * lg ^ 2 * lgQ) := by
      have : 1 ≤ kp * (kp + 15) := Nat.mul_pos hk1 (by omega)
      nlinarith only [this, hpos]
    have hring : 16 * (168 * kp * (kp + 15) * (q * lg ^ 2 * lgQ)) +
        168 * kp * (kp + 15) * (q * lg ^ 2 * lgQ) =
        (2856 * kp * (kp + 15)) * (q * lg ^ 2 * lgQ) := by ring
    have h16 := Nat.mul_le_mul_left 16 hp_raw
    omega
  have hlog16 : Nat.log 2 (16 * (2 * primeWindowHalf q (3 * n)) + 2) ≤
      Nat.log 2 ((2856 * kp * (kp + 15)) * (q * lg ^ 2 * lgQ)) :=
    Nat.log_mono_right h16_le
  have hl1 := natLog2_mul_le (2856 * kp * (kp + 15)) (q * lg ^ 2 * lgQ)
  have hl2 := natLog2_mul_le (2856 * kp) (kp + 15)
  have hl3 := natLog2_mul_le 2856 kp
  have hl4 : Nat.log 2 2856 = 11 := by decide
  have hl5 := natLog2_le_self kp
  have hl6 := natLog2_le_self (kp + 15)
  have hl7 := natLog2_mul_le (q * lg ^ 2) lgQ
  have hl8 := natLog2_mul_le q (lg ^ 2)
  have hl9 := natLog2_mul_le lg lg
  have hl9' : Nat.log 2 (lg ^ 2) ≤ 2 * lg + 1 := by
    rw [sq]; have h := natLog2_le_self lg; linarith only [hl9, h]
  have hl10 : Nat.log 2 q ≤ lgQ :=
    (Nat.log_mono_right (by omega : q ≤ q + 2)).trans (Nat.le_succ _)
  have hl11 : Nat.log 2 lgQ ≤ lgQ := natLog2_le_self _
  have hprod1 : 1 ≤ lg * lgQ := Nat.mul_pos hlg1 hlgQ1
  have hlg_p : lg ≤ lg * lgQ := Nat.le_mul_of_pos_right lg hlgQ1
  have hlgQ_p : lgQ ≤ lg * lgQ := Nat.le_mul_of_pos_left lgQ hlg1
  have hk_p : 2 * kp + 40 ≤ mainPrimeConst := by
    dsimp only [mainPrimeConst, kp]; nlinarith only [hk1]
  have hmul_p : (2 * kp + 40) * (lg * lgQ) ≤ mainPrimeConst * lg * lgQ := by
    calc (2 * kp + 40) * (lg * lgQ) ≤ mainPrimeConst * (lg * lgQ) :=
          Nat.mul_le_mul_right _ hk_p
      _ = mainPrimeConst * lg * lgQ := by ring
  have h2k : 2 * kp ≤ (2 * kp) * (lg * lgQ) := Nat.le_mul_of_pos_right _ hprod1
  have hsplit : (2 * kp + 40) * (lg * lgQ) =
      (2 * kp) * (lg * lgQ) + 40 * (lg * lgQ) := by ring
  omega

/-- Deterministic continuation for **Lemma 3.5** (`lem:newnew`, `main.tex:622-643`) taking a
sampled matrix program `matProg` of fixed graph-independent dimensions `(hMax * d, sCap, hMax * d)`:
reads `lowDegGraph G (2 * D)`, runs BFS from `detHittingSetOnAdj`, decomposes clusters into blocks
padded to `hMax`, pads `S` to `sCap`, lifts `matProg`, and runs two symmetric rounds of Lemma 3.3
(`extendToAllOnAdjProg`) to extend `(V \ R) × (V \ R)` → `(V \ R) × V` → `V × V`. -/
noncomputable def plusTwoMainDegDetProg (n D d : ℕ)
    (hMax sCap : ℕ)
    (matProg : MatrixProg (hMax * d) sCap (hMax * d) (Matrix (Fin (hMax * d)) (Fin (hMax * d)) ℤ)) :
    GraphProg n (Fin n → Fin n → ℕ∞) :=
  if hcond : 1 ≤ n ∧ 1 ≤ d ∧ d < D ∧ D ≤ n ∧ hMax = max 1 (2 * n / d) ∧
      sCap = ((n + D - 1) / D) * (Nat.log 2 (n + 2) + 2) then do
    let hd := hcond.2.1
    let adjH ← lowDegAdjProg n (2 * D)
    GraphProg.charge (n * n + 2 * n * min (2 * D) n + 1)
    let S := detHittingSetOnAdj n D adjH
    let edgesH := fullGraphEdges n adjH
    let distS ← runOnFinset S fun s => FreeM.lift (.dijkstra n s edgesH)
    GraphProg.charge (2 * n + 4 * n * min (2 * D) n + 1)
    let decomp := clusterDecompOnAdj n d adjH
    let R := decomp.1
    let clusters := decomp.2
    let blocks := clusterBlocks d clusters
    let sList := S.toList
    if hne : 1 ≤ sList.length ∧ 1 ≤ blocks.length then do
      let s0v : Fin n := sList[0]'(by omega)
      let f0 : Fin d → Fin n := blocks[0]'(by omega)
      let fAt : Fin hMax → Fin d → Fin n := fun ih => blocks.getD ih.val f0
      let sAt : Fin sCap → Fin n := fun k => sList.getD k.val s0v
      let vAt : Fin (hMax * d) → Fin n := fun idx => fAt (grpIdx idx) (locIdx hd idx)
      let A_mat : Matrix (Fin (hMax * d)) (Fin sCap) (WithTop ℤ) :=
        Matrix.of fun i k => WithTop.some (edistToInt n (distS (sAt k) (vAt i)))
      let B_mat : Matrix (Fin sCap) (Fin (hMax * d)) (WithTop ℤ) :=
        Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (vAt j)))
      let C_mat ← liftMatrixProg A_mat B_mat matProg
      GraphProg.charge (n * n + 1)
      let est0 : Fin n → Fin n → ℕ∞ := fun u w =>
        match (List.finRange (hMax * d)).find? fun i => decide (vAt i = u) with
        | none => ⊤
        | some i =>
          match (List.finRange (hMax * d)).find? fun j => decide (vAt j = w) with
          | none => ⊤
          | some j => intToEdist n (C_mat i j)
      let est1 ← runOnFinset (Finset.univ \ R) fun u => extendToAllOnAdjProg n adjH R (est0 u) u
      runAllFin fun v => extendToAllOnAdjProg n adjH R (fun u => est1 u v) v
    else
      pure fun _ _ => ⊤
  else
    pure fun _ _ => ⊤

/-- Randomized bounded-degree $+2$-APSP algorithm (**Lemma 3.5**, `lem:newnew`,
`main.tex:622-643`): samples a group-bounded-difference $(\min,+)$-product program with fixed
graph-independent dimensions `(hMax, d, sCap, L = 4, q, U = 3 * n)` and boosted failure exponent
`c_fail * (Nat.log 2 (n + 2) + 1)`, then maps it into `GraphProg n` via `plusTwoMainDegDetProg`. -/
noncomputable def plusTwoMainDegProg (n D d q c_fail : ℕ) :
    RandGraphProg n (Fin n → Fin n → ℕ∞) :=
  let hMax := max 1 (2 * n / d)
  let sCap := ((n + D - 1) / D) * (Nat.log 2 (n + 2) + 2)
  let cBoost := c_fail * (Nat.log 2 (n + 2) + 1)
  (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost).map
    (plusTwoMainDegDetProg n D d hMax sCap)

/-- **Lemma 3.5** (`lem:newnew`, `main.tex:622-643`):
for `n ≥ 1`, `1 ≤ d < D ≤ n`, `q ≥ 1`, failure exponent `c_fail : ℕ`, and any unweighted
undirected graph `G` on `Fin n`, `plusTwoMainDegProg n D d q c_fail`:
1. computes `IsBoundedDegApprox G D 2` with probability at least
   `1 - 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail`, and
2. on **every** program `prog` in its support, has worst-case cost
   $\widetilde{O}((c_{\mathrm{fail}} + 1) \cdot (n^2 d + (n / d)^2 \lceil n / D \rceil +
   q \cdot \mathrm{MM}(n, \lceil n / D \rceil, n) +
   (n / d)^2 \cdot \mathrm{MM}(d, \lceil \lceil n / D \rceil / q \rceil, d)))$. -/
theorem lem_newnew {n D d q c_fail : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hdD : d < D) (hDn : D ≤ n) (hq : 1 ≤ q) :
    let P := plusTwoMainDegProg n D d q c_fail
    let s0 := (n + D - 1) / D
    let cap0 := max 1 ((s0 + q - 1) / q)
    (1 - 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail ≤
      (pmfProb P fun prog => IsBoundedDegApprox G D 2 (prog.eval (graphOracle G))).toReal) ∧
    (∀ prog ∈ P.support,
      prog.cost (graphOracle G) (graphWeight G) ≤
        8000000 * (c_fail + 1) * mainPrimeConst ^ 2 *
          (Nat.log 2 (n + 2) + 1) ^ 6 * (Nat.log 2 (q + 2) + 1) ^ 2 *
          (n * n * d + (n / d) * (n / d) * s0 +
            q * rectMatMulSize ℂ n s0 n +
            (n / d) * (n / d) * rectMatMulSize ℂ d cap0 d)) := by
  classical
  set lg := Nat.log 2 (n + 2) + 1
  set lgQ := Nat.log 2 (q + 2) + 1
  set s0 := (n + D - 1) / D
  set cap0 := max 1 ((s0 + q - 1) / q)
  set hMax := max 1 (2 * n / d)
  set sCap := s0 * (Nat.log 2 (n + 2) + 2)
  set cBoost := c_fail * lg
  have hlg1 : 1 ≤ lg := Nat.succ_pos _
  have hlgQ1 : 1 ≤ lgQ := Nat.succ_pos _
  have hs0_pos : 1 ≤ s0 := Nat.div_pos (by omega) (by omega)
  have hhMax1 : 1 ≤ hMax := le_max_left _ _
  have hhMax_eq : hMax = 2 * n / d := by
    have hge1 : 1 ≤ 2 * n / d := Nat.div_pos (by omega) hd
    dsimp only [hMax]; exact max_eq_right hge1
  have hhMax_le_3 : hMax ≤ 3 * (n / d) := by
    rw [hhMax_eq]
    have h1 : (2 * n / d) * d ≤ 2 * n := Nat.div_mul_le_self (2 * n) d
    have h2 : n < (n / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := n) (b := d) (by omega); linarith
    have h3 : 1 ≤ n / d := Nat.div_pos (by omega) hd
    have h4 : (2 * n / d) * d < (3 * (n / d) + 1) * d := by nlinarith only [h1, h2, h3]
    have h5 := Nat.lt_of_mul_lt_mul_right h4
    omega
  have hhMax_mul_d : hMax * d ≤ 2 * n := by
    rw [hhMax_eq]; exact Nat.div_mul_le_self (2 * n) d
  have hsCap_pos : 1 ≤ sCap := Nat.mul_pos hs0_pos (by omega)
  have hcond : 1 ≤ n ∧ 1 ≤ d ∧ d < D ∧ D ≤ n ∧ hMax = max 1 (2 * n / d) ∧
      sCap = ((n + D - 1) / D) * (Nat.log 2 (n + 2) + 2) :=
    ⟨hn, hd, hdD, hDn, rfl, rfl⟩
  set H := lowDegGraph G (2 * D)
  have hlowSpec := lowDegAdjProg_spec G (2 * D)
  set adjH := (lowDegAdjProg n (2 * D)).eval (graphOracle G)
  have hnodupH : ∀ u, (adjH u).Nodup := hlowSpec.1
  have hadjH : ∀ u v, v ∈ adjH u ↔ H.Adj u v := hlowSpec.2.1
  have hcostLow := hlowSpec.2.2
  set S := detHittingSetOnAdj n D adjH
  have hS_spec := detHittingSetOnAdj_spec H adjH hnodupH hadjH (by omega) hDn
  have hS_hit : IsHittingSet H D S := hS_spec.1
  have hS_card_le : S.card ≤ sCap :=
    hS_spec.2.trans (hittingSet_card_le_ceil_mul_log hn (by omega))
  set edgesH := fullGraphEdges n adjH
  set distS := (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).eval
    (graphOracle G)
  have hdistS_eq : ∀ s ∈ S, ∀ v : Fin n, distS s v = H.edist s v := by
    intro s hs v
    dsimp only [distS]
    rw [eval_runOnFinset_of_mem G S _ hs]
    simp only [FreeM.eval_lift, graphOracle_dijkstra, edgesH]
    exact dijkstra_fullGraphEdges_adj_eq_edist H adjH hadjH s v
  set decomp := clusterDecompOnAdj n d adjH
  set R := decomp.1
  set clusters := decomp.2
  have hdecomp := clusterDecompOnAdj_spec (d := d) H adjH hadjH
  set blocks := clusterBlocks d clusters
  have hblocks := clusterBlocks_spec H hd clusters hdecomp.1 hdecomp.2.2.2.1
  have hblocks_le : blocks.length ≤ hMax := by
    rw [hhMax_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hblocks.2.2.2
  have hcostBFS : (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
      (graphOracle G) (graphWeight G) ≤ 24 * n * n * lg ^ 2 := by
    rw [cost_runOnFinset]
    have hH_edges_le : H.edgeFinset.card ≤ 2 * D * n := by
      have heq : H = lowDegGraph G (min (2 * D) n) := (lowDegGraph_eq_min G (2 * D)).symm
      have hset : H.edgeFinset = (lowDegGraph G (min (2 * D) n)).edgeFinset := by
        ext e; simp [SimpleGraph.mem_edgeFinset, heq]
      have hmin : H.edgeFinset.card ≤ n * min (2 * D) n :=
        hset ▸ lowDegGraph_edgeCard_le G (min (2 * D) n)
      have h1 : n * min (2 * D) n ≤ n * (2 * D) := Nat.mul_le_mul_left n (min_le_left _ _)
      have h2 : n * (2 * D) = 2 * D * n := by ring
      omega
    have hper : ∀ s ∈ S, (FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
        (graphOracle G) (graphWeight G) ≤ 6 * D * n * lg := by
      intro s _
      simp only [FreeM.cost_lift, graphWeight_dijkstra, edgesH]
      rw [fullGraphEdges_length_eq H adjH hnodupH hadjH]
      have h1 : 1 ≤ D * n := Nat.mul_pos (by omega) hn
      have h2 : n ≤ D * n := Nat.le_mul_of_pos_left n (by omega)
      have h6 : 6 * D * n = 2 * (2 * D * n) + D * n + D * n := by ring
      exact Nat.mul_le_mul_right lg (by omega)
    have hsum := Finset.sum_le_sum hper
    rw [Finset.sum_const, smul_eq_mul] at hsum
    have hs0D : s0 * D ≤ 2 * n := by
      have h1 : s0 * D ≤ n + D - 1 := Nat.div_mul_le_self (n + D - 1) D
      omega
    have hsCap_2 : sCap ≤ s0 * (2 * lg) :=
      Nat.mul_le_mul_left s0 (by omega : Nat.log 2 (n + 2) + 2 ≤ 2 * lg)
    calc ∑ u ∈ S, (FreeM.lift (GraphOp.dijkstra n u edgesH)).cost
          (graphOracle G) (graphWeight G)
        ≤ S.card * (6 * D * n * lg) := hsum
      _ ≤ sCap * (6 * D * n * lg) := Nat.mul_le_mul_right _ hS_card_le
      _ ≤ (s0 * (2 * lg)) * (6 * D * n * lg) := Nat.mul_le_mul_right _ hsCap_2
      _ = 12 * (s0 * D) * n * lg ^ 2 := by ring
      _ ≤ 12 * (2 * n) * n * lg ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 hs0D))
      _ = 24 * n * n * lg ^ 2 := by ring
  have hpre_cost : (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
      (n * n + 2 * n * min (2 * D) n + 1) +
      (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
        (graphOracle G) (graphWeight G) +
      (2 * n + 4 * n * min (2 * D) n + 1) ≤ 57 * n * n * lg ^ 2 := by
    have hmin_le : min (2 * D) n ≤ n := min_le_right _ _
    have h1 : n * (min (2 * D) n + 1) ≤ 2 * (n * n) := by nlinarith only [hmin_le, hn]
    have h2 : n * min (2 * D) n ≤ n * n := Nat.mul_le_mul_left n hmin_le
    have h3 : n ≤ n * n := Nat.le_mul_self n
    have h4 : 1 ≤ n * n := Nat.mul_pos hn hn
    have hlg2 : 1 ≤ lg ^ 2 := Nat.one_le_pow 2 lg hlg1
    have hnn : 33 * (n * n) ≤ 33 * (n * n) * lg ^ 2 := Nat.le_mul_of_pos_right _ hlg2
    have h5 : 5 * n * (min (2 * D) n + 1) = 5 * (n * (min (2 * D) n + 1)) := by ring
    have h2m : 2 * n * min (2 * D) n = 2 * (n * min (2 * D) n) := by ring
    have h4m : 4 * n * min (2 * D) n = 4 * (n * min (2 * D) n) := by ring
    have hring : 33 * (n * n) * lg ^ 2 + 24 * n * n * lg ^ 2 = 57 * n * n * lg ^ 2 := by ring
    omega
  set sList := S.toList
  have hne_raw_iff : (1 ≤ sList.length ∧ 1 ≤ blocks.length) ↔
      (1 ≤ (detHittingSetOnAdj n D ((lowDegAdjProg n (2 * D)).eval (graphOracle G))).toList.length ∧
       1 ≤ (clusterBlocks d (clusterDecompOnAdj n d
         ((lowDegAdjProg n (2 * D)).eval (graphOracle G))).2).length) := Iff.rfl
  by_cases hne : 1 ≤ sList.length ∧ 1 ≤ blocks.length
  · have hne_raw := hne_raw_iff.mp hne
    set s0v : Fin n := sList[0]'(by omega)
    set f0 : Fin d → Fin n := blocks[0]'(by omega)
    set fAt : Fin hMax → Fin d → Fin n := fun ih => blocks.getD ih.val f0
    set sAt : Fin sCap → Fin n := fun k => sList.getD k.val s0v
    set vAt : Fin (hMax * d) → Fin n := fun idx => fAt (grpIdx idx) (locIdx hd idx)
    have hfAt_mem : ∀ ih : Fin hMax, fAt ih ∈ blocks := by
      intro ih
      dsimp only [fAt]
      rw [List.getD_eq_getElem?_getD]
      by_cases hi : ih.val < blocks.length
      · rw [List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
        exact List.getElem_mem (by omega)
    have hsAt_mem : ∀ k : Fin sCap, sAt k ∈ S := by
      intro k
      dsimp only [sAt]
      rw [List.getD_eq_getElem?_getD]
      by_cases hk : k.val < sList.length
      · rw [List.getElem?_eq_getElem hk, Option.getD_some]
        exact Finset.mem_toList.mp (List.getElem_mem hk)
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none]
        dsimp only [s0v]
        exact Finset.mem_toList.mp (List.getElem_mem (show 0 < sList.length by omega))
    have hsAt_surj : ∀ x ∈ S, ∃ k : Fin sCap, sAt k = x := by
      intro x hx
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hx)
      have hk_cap : k < sCap :=
        lt_of_lt_of_le hk_lt (by rw [Finset.length_toList]; exact hS_card_le)
      refine ⟨⟨k, hk_cap⟩, ?_⟩
      dsimp only [sAt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
      exact hk_eq
    have hvAt_surj : ∀ w : Fin n, w ∉ R → ∃ idx : Fin (hMax * d), vAt idx = w := by
      intro w hwR
      have hw_u : w ∈ R ∪ clusters.foldr (fun C acc => C ∪ acc) ∅ := by
        rw [hdecomp.2.2.2.2.1]; exact Finset.mem_univ w
      have hw_f : w ∈ clusters.foldr (fun C acc => C ∪ acc) ∅ :=
        (Finset.mem_union.mp hw_u).resolve_left hwR
      have hmem : ∀ (cs : List (Finset (Fin n))),
          w ∈ cs.foldr (fun C acc => C ∪ acc) ∅ → ∃ C ∈ cs, w ∈ C := by
        intro cs
        induction cs with
        | nil => intro h; simp at h
        | cons C rest ih =>
          intro h
          simp only [List.foldr_cons, Finset.mem_union] at h
          rcases h with hC | hrest
          · exact ⟨C, List.mem_cons_self, hC⟩
          · obtain ⟨C', hC', hwC'⟩ := ih hrest
            exact ⟨C', List.mem_cons_of_mem _ hC', hwC'⟩
      obtain ⟨C, hC, hwC⟩ := hmem clusters hw_f
      obtain ⟨f, hf, j, hj⟩ := hblocks.2.2.1 C hC w hwC
      obtain ⟨bi, hbi_lt, hbi_eq⟩ := List.getElem_of_mem hf
      have hbi_max : bi < hMax := lt_of_lt_of_le hbi_lt hblocks_le
      refine ⟨flatIdx ⟨bi, hbi_max⟩ j, ?_⟩
      dsimp only [vAt]
      rw [grpIdx_flatIdx hd, locIdx_flatIdx hd]
      dsimp only [fAt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbi_lt, Option.getD_some, hbi_eq]
      exact hj
    set A_int : Matrix (Fin (hMax * d)) (Fin sCap) ℤ :=
      Matrix.of fun i k => edistToInt n (H.edist (vAt i) (sAt k))
    set B_int : Matrix (Fin sCap) (Fin (hMax * d)) ℤ :=
      Matrix.of fun k j => edistToInt n (H.edist (sAt k) (vAt j))
    set A_mat : Matrix (Fin (hMax * d)) (Fin sCap) (WithTop ℤ) :=
      Matrix.of fun i k => WithTop.some (edistToInt n (distS (sAt k) (vAt i)))
    set B_mat : Matrix (Fin sCap) (Fin (hMax * d)) (WithTop ℤ) :=
      Matrix.of fun k j => WithTop.some (edistToInt n (distS (sAt k) (vAt j)))
    have hA_eq : A_mat = A_int.map WithTop.some := by
      ext i k
      simp only [A_mat, A_int, Matrix.of_apply, Matrix.map_apply]
      rw [hdistS_eq (sAt k) (hsAt_mem k) (vAt i), SimpleGraph.edist_comm]
    have hB_eq : B_mat = B_int.map WithTop.some := by
      ext k j
      simp only [B_mat, B_int, Matrix.of_apply, Matrix.map_apply]
      rw [hdistS_eq (sAt k) (hsAt_mem k) (vAt j)]
    have hUA : ∀ i k, |A_int i k| ≤ ((3 * n : ℕ) : ℤ) := fun i k => by
      simpa [A_int] using abs_edistToInt_le H (vAt i) (sAt k)
    have hUB : ∀ k j, |B_int k j| ≤ ((3 * n : ℕ) : ℤ) := fun k j => by
      simpa [B_int] using abs_edistToInt_le H (sAt k) (vAt j)
    have hdiffA : ∀ (i i' : Fin (hMax * d)) (k : Fin sCap),
        i.val / d = i'.val / d → |A_int i k - A_int i' k| ≤ (4 : ℕ) := by
      intro i i' k hgrp
      have hg_eq : grpIdx i = grpIdx i' := Fin.ext hgrp
      have hed : H.edist (vAt i) (vAt i') ≤ 4 := by
        dsimp only [vAt]; rw [hg_eq]
        exact hblocks.2.1 (fAt (grpIdx i')) (hfAt_mem _) _ _
      simp only [A_int, Matrix.of_apply]
      rw [SimpleGraph.edist_comm (u := vAt i), SimpleGraph.edist_comm (u := vAt i')]
      exact edistToInt_abs_sub_le H (sAt k) (vAt i) (vAt i') hed
    have hdiffB : ∀ (k : Fin sCap) (j j' : Fin (hMax * d)),
        j.val / d = j'.val / d → |B_int k j - B_int k j'| ≤ (4 : ℕ) := by
      intro k j j' hgrp
      have hg_eq : grpIdx j = grpIdx j' := Fin.ext hgrp
      have hed : H.edist (vAt j) (vAt j') ≤ 4 := by
        dsimp only [vAt]; rw [hg_eq]
        exact hblocks.2.1 (fAt (grpIdx j')) (hfAt_mem _) _ _
      simp only [B_int, Matrix.of_apply]
      exact edistToInt_abs_sub_le H (sAt k) (vAt j) (vAt j') hed
    have : Nonempty (Fin sCap) := ⟨⟨0, hsCap_pos⟩⟩
    have hmpg := lem_minplusgroups (c_fail := cBoost) hhMax1 hd hsCap_pos (by norm_num : 1 ≤ 4) hq
      A_int B_int hUA hUB hdiffA hdiffB
    have hdet_correct : ∀ matProg : MatrixProg (hMax * d) sCap (hMax * d)
        (Matrix (Fin (hMax * d)) (Fin (hMax * d)) ℤ),
        matProg.eval (matrixOracle (A_int.map WithTop.some) (B_int.map WithTop.some)) =
          minPlusMulInt A_int B_int →
        IsBoundedDegApprox G D 2
          ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G)) := by
      intro matProg hmat_eq
      set C_mat := (liftMatrixProg A_mat B_mat matProg).eval (graphOracle G)
      have hC_eq : C_mat = minPlusMulInt A_int B_int := by
        dsimp only [C_mat]; rw [eval_liftMatrixProg, hA_eq, hB_eq, hmat_eq]
      set est0 : Fin n → Fin n → ℕ∞ := fun u w =>
        match (List.finRange (hMax * d)).find? fun i => decide (vAt i = u) with
        | none => ⊤
        | some i =>
          match (List.finRange (hMax * d)).find? fun j => decide (vAt j = w) with
          | none => ⊤
          | some j => intToEdist n (C_mat i j)
      have hest0_spec : ∀ u : Fin n, u ∉ R → ∀ w : Fin n, w ∉ R →
          H.edist u w ≤ est0 u w ∧ est0 u w ≤ distAtLeastDeg H D u w + 2 := by
        intro u huR w hwR
        obtain ⟨i0, hi0⟩ := hvAt_surj u huR
        obtain ⟨j0, hj0⟩ := hvAt_surj w hwR
        have hex_i : ∃ i ∈ List.finRange (hMax * d), decide (vAt i = u) = true :=
          ⟨i0, List.mem_finRange _, decide_eq_true hi0⟩
        have hex_j : ∃ j ∈ List.finRange (hMax * d), decide (vAt j = w) = true :=
          ⟨j0, List.mem_finRange _, decide_eq_true hj0⟩
        obtain ⟨i, hi_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_i)
        obtain ⟨j, hj_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_j)
        have hi_eq : vAt i = u :=
          of_decide_eq_true (List.find?_some (p := fun i : Fin (hMax * d) =>
            decide (vAt i = u)) hi_find)
        have hj_eq : vAt j = w :=
          of_decide_eq_true (List.find?_some (p := fun j : Fin (hMax * d) =>
            decide (vAt j = w)) hj_find)
        have hval : est0 u w = intToEdist n (C_mat i j) := by
          simp only [est0, hi_find, hj_find]
        rw [hval, hC_eq]
        have hentry : minPlusMulInt A_int B_int i j =
            Finset.univ.inf' Finset.univ_nonempty fun k : Fin sCap =>
              edistToInt n (H.edist u (sAt k)) + edistToInt n (H.edist (sAt k) w) := by
          simp only [minPlusMulInt_apply, Matrix.of_apply, A_int, B_int, hi_eq, hj_eq]
        rw [hentry]
        exact hittingSet_min_edistToInt_spec H S hS_hit hsCap_pos sAt hsAt_surj u w
      set est1 := (runOnFinset (Finset.univ \ R) fun u =>
        extendToAllOnAdjProg n adjH R (est0 u) u).eval (graphOracle G)
      have hest1_spec : ∀ u : Fin n, u ∉ R → ∀ v : Fin n,
          H.edist u v ≤ est1 u v ∧ est1 u v ≤ distAtLeastDeg H D u v + 2 := by
        intro u huR v
        have hu_mem : u ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huR⟩
        dsimp only [est1]
        rw [eval_runOnFinset_of_mem G (Finset.univ \ R) _ hu_mem]
        exact (lem_extendtoall_on_adj H G adjH hnodupH hadjH R hdecomp.2.1 hdD u (est0 u)
          (hest0_spec u huR)).1 v
      have hest1_symm : ∀ v : Fin n, ∀ u : Fin n, u ∉ R →
          H.edist v u ≤ est1 u v ∧ est1 u v ≤ distAtLeastDeg H D v u + 2 := by
        intro v u huR
        have h := hest1_spec u huR v
        rw [SimpleGraph.edist_comm (u := v) (v := u), distAtLeastDeg_comm (u := v) (v := u)]
        exact h
      have hev_all : (plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G) =
          (runAllFin fun v => extendToAllOnAdjProg n adjH R (fun u => est1 u v) v).eval
            (graphOracle G) := by
        simp only [plusTwoMainDegDetProg, dite_eq_left hcond, FreeM.eval_bind, dite_eq_left hne_raw]
        rfl
      intro v w
      rw [hev_all, eval_runAllFin]
      have hext2 := (lem_extendtoall_on_adj H G adjH hnodupH hadjH R hdecomp.2.1 hdD v
        (fun u => est1 u v) (hest1_symm v)).1 w
      exact ⟨(edist_le_lowDegGraph_edist G (2 * D) v w).trans hext2.1,
        hext2.2.trans (add_le_add (lowDegGraph_distAtLeastDeg_le_distDegRange G D v w) le_rfl)⟩
    constructor
    · -- Probability bound via `lem_minplusgroups`
      dsimp only [plusTwoMainDegProg]
      rw [pmfProb_map]
      have hprob_mono :
          (PMF.map (fun prog => prog.eval (matrixOracle (A_int.map WithTop.some)
              (B_int.map WithTop.some)))
            (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost) (minPlusMulInt A_int B_int)) ≤
          pmfProb (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost)
            (fun matProg => IsBoundedDegApprox G D 2
              ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G))) := by
        rw [← pmfProb_eq_singleton, pmfProb_map]
        exact pmfProb_mono _ hdet_correct
      have hne_top : pmfProb (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost)
          (fun matProg => IsBoundedDegApprox G D 2
            ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G))) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (pmfProb_le_one _ _)
      have htoReal : (PMF.map (fun prog => prog.eval (matrixOracle (A_int.map WithTop.some)
            (B_int.map WithTop.some)))
          (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost) (minPlusMulInt A_int B_int)).toReal ≤
          (pmfProb (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost)
            (fun matProg => IsBoundedDegApprox G D 2
              ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G)))).toReal :=
        ENNReal.toReal_mono hne_top hprob_mono
      have hpow_ge : (n + 1) ^ c_fail ≤ (hMax + 1) ^ cBoost := by
        have hlt : n + 2 < 2 ^ lg := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
        have hbase : n + 1 ≤ 2 ^ lg := by omega
        calc (n + 1) ^ c_fail ≤ (2 ^ lg) ^ c_fail := Nat.pow_le_pow_left hbase _
          _ = 2 ^ (lg * c_fail) := (pow_mul 2 _ _).symm
          _ = 2 ^ cBoost := by rw [mul_comm]
          _ ≤ (hMax + 1) ^ cBoost := Nat.pow_le_pow_left (by omega) _
      have hdiv_le : 1 / ((hMax + 1 : ℕ) : ℝ) ^ cBoost ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail := by
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ c_fail := by positivity
        exact one_div_le_one_div_of_le hpos (by exact_mod_cast hpow_ge)
      have hmpg1 := hmpg.1
      linarith
    · -- Worst-case cost bound on EVERY `prog ∈ P.support`
      intro prog hprog
      dsimp only [plusTwoMainDegProg] at hprog
      rw [PMF.mem_support_map_iff] at hprog
      obtain ⟨matProg, hmat_supp, rfl⟩ := hprog
      have hmat_cost := hmpg.2 matProg hmat_supp
      set C_mat := (liftMatrixProg A_mat B_mat matProg).eval (graphOracle G)
      set est0 : Fin n → Fin n → ℕ∞ := fun u w =>
        match (List.finRange (hMax * d)).find? fun i => decide (vAt i = u) with
        | none => ⊤
        | some i =>
          match (List.finRange (hMax * d)).find? fun j => decide (vAt j = w) with
          | none => ⊤
          | some j => intToEdist n (C_mat i j)
      set est1 := (runOnFinset (Finset.univ \ R) fun u =>
        extendToAllOnAdjProg n adjH R (est0 u) u).eval (graphOracle G)
      have hdet_cost : (plusTwoMainDegDetProg n D d hMax sCap matProg).cost
          (graphOracle G) (graphWeight G) =
          (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
          ((n * n + 2 * n * min (2 * D) n + 1) +
            ((runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                (graphOracle G) (graphWeight G) +
              ((2 * n + 4 * n * min (2 * D) n + 1) +
                ((liftMatrixProg A_mat B_mat matProg).cost (graphOracle G) (graphWeight G) +
                  ((n * n + 1) +
                    ((runOnFinset (Finset.univ \ R) fun u =>
                        extendToAllOnAdjProg n adjH R (est0 u) u).cost
                        (graphOracle G) (graphWeight G) +
                      (runAllFin fun v =>
                        extendToAllOnAdjProg n adjH R (fun u => est1 u v) v).cost
                        (graphOracle G) (graphWeight G))))))) := by
        simp only [plusTwoMainDegDetProg, dite_eq_left hcond, FreeM.cost_bind, cost_graphCharge,
          dite_eq_left hne_raw]
        rfl
      rw [hdet_cost, cost_liftMatrixProg, hA_eq, hB_eq]
      -- Bound the two extension rounds (`≤ 20 * n * n * d * lg`)
      have hext_single : ∀ (est : Fin n → ℕ∞) (v : Fin n),
          (extendToAllOnAdjProg n adjH R est v).cost (graphOracle G) (graphWeight G) ≤
            10 * n * d * lg := by
        intro est v
        have hcost := extendToAllOnAdjProg_cost_le H G adjH hnodupH hadjH R hdecomp.2.1 est v
        have hnd1 : 1 ≤ n * d := Nat.mul_pos hn hd
        have hn_nd : n ≤ n * d := Nat.le_mul_of_pos_right n hd
        have h2nd : 2 * n * d = 2 * (n * d) := by ring
        have hinner : 2 * n * d + 2 * n + 1 ≤ 5 * (n * d) := by omega
        have ha : (2 * n * d + 2 * n + 1) * lg ≤ 5 * n * d * lg := by
          calc (2 * n * d + 2 * n + 1) * lg ≤ (5 * (n * d)) * lg := Nat.mul_le_mul_right lg hinner
            _ = 5 * n * d * lg := by ring
        have hb : 2 * n * d + 2 * n + 1 ≤ 5 * n * d * lg := by
          calc 2 * n * d + 2 * n + 1 ≤ 5 * (n * d) := hinner
            _ = 5 * n * d * 1 := by ring
            _ ≤ 5 * n * d * lg := Nat.mul_le_mul_left _ hlg1
        have h10 : 5 * n * d * lg + 5 * n * d * lg = 10 * n * d * lg := by ring
        have hre : (2 * n * d + 2 * n + 1) * lg + 2 * n * d + 2 * n + 1 =
            (2 * n * d + 2 * n + 1) * lg + (2 * n * d + 2 * n + 1) := by ring
        exact hcost.trans (by rw [hre]; exact (Nat.add_le_add ha hb).trans_eq h10)
      have hcost_ext1 : (runOnFinset (Finset.univ \ R) fun u =>
          extendToAllOnAdjProg n adjH R (est0 u) u).cost (graphOracle G) (graphWeight G) ≤
          10 * n * n * d * lg := by
        rw [cost_runOnFinset]
        calc ∑ u ∈ Finset.univ \ R,
              (extendToAllOnAdjProg n adjH R (est0 u) u).cost (graphOracle G) (graphWeight G)
            ≤ ∑ _u ∈ Finset.univ \ R, (10 * n * d * lg) :=
              Finset.sum_le_sum fun u _ => hext_single (est0 u) u
          _ = (Finset.univ \ R).card * (10 * n * d * lg) := by simp
          _ ≤ n * (10 * n * d * lg) :=
              Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
          _ = 10 * n * n * d * lg := by ring
      have hcost_ext2 : (runAllFin fun v =>
          extendToAllOnAdjProg n adjH R (fun u => est1 u v) v).cost
            (graphOracle G) (graphWeight G) ≤ 10 * n * n * d * lg := by
        rw [cost_runAllFin]
        calc ∑ v : Fin n, (extendToAllOnAdjProg n adjH R (fun u => est1 u v) v).cost
              (graphOracle G) (graphWeight G)
            ≤ ∑ _v : Fin n, (10 * n * d * lg) :=
              Finset.sum_le_sum fun v _ => hext_single (fun u => est1 u v) v
          _ = n * (10 * n * d * lg) := by simp [Finset.sum_const, Fintype.card_fin]
          _ = 10 * n * n * d * lg := by ring
      -- Bound the 3 matrix-product terms from `hmat_cost`
      set R_rd := numPrimeRounds hMax cBoost
      set pMax := 2 * primeWindowHalf q (3 * n)
      set cap := max 1 ((sCap + q - 1) / q)
      have hR_le : R_rd ≤ 14 * (c_fail + 1) * lg ^ 2 := by
        have hlogH : Nat.log 2 (hMax + 2) + 1 ≤ 3 * lg := by
          have h1 : hMax + 2 ≤ 2 * (n + 2) := by
            have : hMax ≤ 2 * n := by rw [hhMax_eq]; exact Nat.div_le_self _ _
            omega
          have h2 : Nat.log 2 (hMax + 2) ≤ Nat.log 2 (2 * (n + 2)) := Nat.log_mono_right h1
          have h3 := natLog2_mul_le 2 (n + 2)
          have h4 : Nat.log 2 2 = 1 := by decide
          omega
        have hc : cBoost + 3 ≤ 4 * (c_fail + 1) * lg := by
          dsimp only [cBoost]
          have h3 : 3 ≤ 3 * lg := by omega
          nlinarith only [hlg1, h3]
        have h2le : 2 ≤ 2 * (c_fail + 1) * lg ^ 2 := by
          have h1 : 1 ≤ (c_fail + 1) * lg ^ 2 :=
            Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 lg hlg1)
          calc 2 = 2 * 1 := (mul_one 2).symm
            _ ≤ 2 * ((c_fail + 1) * lg ^ 2) := Nat.mul_le_mul_left 2 h1
            _ = 2 * (c_fail + 1) * lg ^ 2 := by ring
        calc R_rd ≤ (cBoost + 3) * (Nat.log 2 (hMax + 2) + 1) + 2 := numPrimeRounds_le hMax cBoost
          _ ≤ (4 * (c_fail + 1) * lg) * (3 * lg) + 2 * (c_fail + 1) * lg ^ 2 :=
              Nat.add_le_add (Nat.mul_le_mul hc hlogH) h2le
          _ = 14 * (c_fail + 1) * lg ^ 2 := by ring
      have hpBound := two_mul_primeWindowHalf_bound (n := n) hq
      have hM1 : 1 ≤ mainPrimeConst := by
        dsimp only [mainPrimeConst]; exact le_add_of_le_right (by norm_num)
      have hlg2_le : sCap ≤ (2 * lg) * s0 := by
        dsimp only [sCap]
        calc s0 * (Nat.log 2 (n + 2) + 2) ≤ s0 * (2 * lg) :=
              Nat.mul_le_mul_left s0 (by omega)
          _ = (2 * lg) * s0 := mul_comm _ _
      have hcap_le : cap ≤ (2 * lg) * cap0 := by
        have hs0_le : s0 ≤ cap0 * q := by
          have hlt := Nat.lt_div_mul_add (a := s0 + q - 1) (b := q) (by omega)
          have h1 : (s0 + q - 1) / q ≤ cap0 := le_max_right _ _
          have h2 : ((s0 + q - 1) / q) * q ≤ cap0 * q := Nat.mul_le_mul_right q h1
          omega
        have hsc : sCap ≤ (2 * lg * cap0) * q := by
          calc sCap ≤ (2 * lg) * s0 := hlg2_le
            _ ≤ (2 * lg) * (cap0 * q) := Nat.mul_le_mul_left _ hs0_le
            _ = (2 * lg * cap0) * q := by ring
        have hdiv : (sCap + q - 1) / q ≤ 2 * lg * cap0 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
          have hadd : sCap + (q - 1) ≤ (2 * lg * cap0) * q + (q - 1) :=
            Nat.add_le_add_right hsc (q - 1)
          have hsub : sCap + q - 1 = sCap + (q - 1) := by omega
          rw [hsub, mul_comm q]; exact hadd
        have hcap0_1 : 1 ≤ cap0 := le_max_left 1 _
        have h1le : 1 ≤ 2 * lg * cap0 := Nat.mul_pos (by omega) hcap0_1
        exact max_le h1le hdiv
      have hMM_big : rectMatMulSize ℂ (hMax * d) sCap (hMax * d) ≤
          57 * lg * rectMatMulSize ℂ n s0 n := by
        have hmono : rectMatMulSize ℂ (hMax * d) sCap (hMax * d) ≤
            rectMatMulSize ℂ (2 * n) ((2 * lg) * s0) (2 * n) + 1 :=
          rectMatMulSize_mono hhMax_mul_d hlg2_le hhMax_mul_d
        have htile := rectMatMulSize_tiling_mul (p₁ := 2) (p₂ := 2 * lg) (p₃ := 2)
          (by norm_num) (by omega) (by norm_num) hn hs0_pos hn
        have hR1 : 1 ≤ rectMatMulSize ℂ n s0 n := by
          have hio := io_le_five_mul_rectMatMulSize (K := ℂ) hn hs0_pos hn
          have : 1 ≤ n * s0 := Nat.mul_pos hn hs0_pos
          omega
        have h1le : 1 ≤ lg * rectMatMulSize ℂ n s0 n := Nat.mul_pos hlg1 hR1
        have h56 : 7 * 2 * (2 * lg) * 2 * rectMatMulSize ℂ n s0 n =
            56 * (lg * rectMatMulSize ℂ n s0 n) := by ring
        have h57 : 57 * lg * rectMatMulSize ℂ n s0 n =
            57 * (lg * rectMatMulSize ℂ n s0 n) := by ring
        have hc := hmono.trans (Nat.add_le_add_right htile 1)
        omega
      have hMM_sm : rectMatMulSize ℂ d cap d ≤ 15 * lg * rectMatMulSize ℂ d cap0 d := by
        have hcap0_1 : 1 ≤ cap0 := le_max_left 1 _
        have hmono : rectMatMulSize ℂ d cap d ≤
            rectMatMulSize ℂ (1 * d) ((2 * lg) * cap0) (1 * d) + 1 := by
          rw [one_mul]
          exact rectMatMulSize_mono le_rfl hcap_le le_rfl
        have htile := rectMatMulSize_tiling_mul (p₁ := 1) (p₂ := 2 * lg) (p₃ := 1)
          le_rfl (by omega) le_rfl hd hcap0_1 hd
        have hR1 : 1 ≤ rectMatMulSize ℂ d cap0 d := by
          have hio := io_le_five_mul_rectMatMulSize (K := ℂ) hd hcap0_1 hd
          have : 1 ≤ d * cap0 := Nat.mul_pos hd hcap0_1
          omega
        have h1le : 1 ≤ lg * rectMatMulSize ℂ d cap0 d := Nat.mul_pos hlg1 hR1
        have h14 : 7 * 1 * (2 * lg) * 1 * rectMatMulSize ℂ d cap0 d =
            14 * (lg * rectMatMulSize ℂ d cap0 d) := by ring
        have h15 : 15 * lg * rectMatMulSize ℂ d cap0 d =
            15 * (lg * rectMatMulSize ℂ d cap0 d) := by ring
        have hc := hmono.trans (Nat.add_le_add_right htile 1)
        omega
      set K := 8000000 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2
      have hK_fac : (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 ≥ 1 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 _ hM1))
          (Nat.one_le_pow 6 _ hlg1)) (Nat.one_le_pow 2 _ hlgQ1)
      have hT1 : (10 * R_rd + 6) * hMax * hMax * sCap ≤ K * ((n / d) * (n / d) * s0) := by
        have h10 : 10 * R_rd + 6 ≤ 146 * (c_fail + 1) * lg ^ 2 := by
          have h1 : 6 ≤ 6 * (c_fail + 1) * lg ^ 2 := by
            have hpos := Nat.mul_pos (Nat.succ_pos c_fail) (Nat.one_le_pow 2 lg hlg1)
            calc 6 = 6 * 1 := (mul_one 6).symm
              _ ≤ 6 * ((c_fail + 1) * lg ^ 2) := Nat.mul_le_mul_left 6 hpos
              _ = 6 * (c_fail + 1) * lg ^ 2 := by ring
          have h2 : 10 * (14 * (c_fail + 1) * lg ^ 2) + 6 * (c_fail + 1) * lg ^ 2 =
              146 * (c_fail + 1) * lg ^ 2 := by ring
          have h3 := Nat.mul_le_mul_left 10 hR_le
          omega
        have hpow_le : lg ^ 3 ≤ mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 := by
          have h36 : lg ^ 3 ≤ lg ^ 6 := Nat.pow_le_pow_right hlg1 (by norm_num)
          have hm : 1 ≤ mainPrimeConst ^ 2 * lgQ ^ 2 :=
            Nat.mul_pos (Nat.one_le_pow 2 _ hM1) (Nat.one_le_pow 2 _ hlgQ1)
          calc lg ^ 3 ≤ lg ^ 6 := h36
            _ = lg ^ 6 * 1 := (mul_one _).symm
            _ ≤ lg ^ 6 * (mainPrimeConst ^ 2 * lgQ ^ 2) := Nat.mul_le_mul_left _ hm
            _ = mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 := by ring
        calc (10 * R_rd + 6) * hMax * hMax * sCap
            ≤ (146 * (c_fail + 1) * lg ^ 2) * (3 * (n / d)) * (3 * (n / d)) * ((2 * lg) * s0) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h10 hhMax_le_3) hhMax_le_3) hlg2_le
          _ = 2628 * (c_fail + 1) * lg ^ 3 * ((n / d) * (n / d) * s0) := by ring
          _ ≤ 8000000 * (c_fail + 1) * (mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2) *
                ((n / d) * (n / d) * s0) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul
                (Nat.mul_le_mul_right _ (by norm_num)) hpow_le)
          _ = K * ((n / d) * (n / d) * s0) := by dsimp only [K]; ring
      have hT2 : (200 * R_rd * pMax * 4 * (Nat.log 2 (4 * pMax * 4 + 2) + 1) + 40) *
            rectMatMulSize ℂ (hMax * d) sCap (hMax * d) ≤
          K * (q * rectMatMulSize ℂ n s0 n) := by
        have hlog16 : Nat.log 2 (4 * pMax * 4 + 2) + 1 ≤ mainPrimeConst * lg * lgQ := by
          have heq : 4 * pMax * 4 + 2 = 16 * (2 * primeWindowHalf q (3 * n)) + 2 := by
            dsimp only [pMax]; ring
          rw [heq]; exact hpBound.2
        have hcoef : 200 * R_rd * pMax * 4 * (Nat.log 2 (4 * pMax * 4 + 2) + 1) + 40 ≤
            12000 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q := by
          have h1 : 200 * R_rd * pMax * 4 * (Nat.log 2 (4 * pMax * 4 + 2) + 1) ≤
              200 * (14 * (c_fail + 1) * lg ^ 2) * (mainPrimeConst * q * lg ^ 2 * lgQ) * 4 *
                (mainPrimeConst * lg * lgQ) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right 4 (Nat.mul_le_mul
              (Nat.mul_le_mul_left 200 hR_le) hpBound.1)) hlog16
          have hring : 200 * (14 * (c_fail + 1) * lg ^ 2) * (mainPrimeConst * q * lg ^ 2 * lgQ) *
              4 * (mainPrimeConst * lg * lgQ) =
              11200 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q := by ring
          have h40 : 40 ≤ 800 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q := by
            have hpos : 1 ≤ (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _)
                (Nat.one_le_pow 2 _ hM1)) (Nat.one_le_pow 5 _ hlg1))
                (Nat.one_le_pow 2 _ hlgQ1)) hq
            have : 800 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q =
                800 * ((c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q) := by ring
            omega
          have hsum : 11200 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q +
              800 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q =
              12000 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q := by ring
          omega
        calc (200 * R_rd * pMax * 4 * (Nat.log 2 (4 * pMax * 4 + 2) + 1) + 40) *
              rectMatMulSize ℂ (hMax * d) sCap (hMax * d)
            ≤ (12000 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 5 * lgQ ^ 2 * q) *
                (57 * lg * rectMatMulSize ℂ n s0 n) := Nat.mul_le_mul hcoef hMM_big
          _ = 684000 * ((c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 *
                (q * rectMatMulSize ℂ n s0 n)) := by ring
          _ ≤ 8000000 * ((c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 *
                (q * rectMatMulSize ℂ n s0 n)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = K * (q * rectMatMulSize ℂ n s0 n) := by dsimp only [K]; ring
      have hT3 : 200 * R_rd * hMax * hMax * 4 * (Nat.log 2 (4 * 4 + 2) + 1) *
            rectMatMulSize ℂ d cap d ≤ K * ((n / d) * (n / d) * rectMatMulSize ℂ d cap0 d) := by
        have hlog18 : Nat.log 2 (4 * 4 + 2) + 1 = 5 := by decide
        rw [hlog18]
        have hpow_le : lg ^ 3 ≤ mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 := by
          have h36 : lg ^ 3 ≤ lg ^ 6 := Nat.pow_le_pow_right hlg1 (by norm_num)
          have hm : 1 ≤ mainPrimeConst ^ 2 * lgQ ^ 2 :=
            Nat.mul_pos (Nat.one_le_pow 2 _ hM1) (Nat.one_le_pow 2 _ hlgQ1)
          calc lg ^ 3 ≤ lg ^ 6 := h36
            _ = lg ^ 6 * 1 := (mul_one _).symm
            _ ≤ lg ^ 6 * (mainPrimeConst ^ 2 * lgQ ^ 2) := Nat.mul_le_mul_left _ hm
            _ = mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 := by ring
        calc 200 * R_rd * hMax * hMax * 4 * 5 * rectMatMulSize ℂ d cap d
            ≤ 200 * (14 * (c_fail + 1) * lg ^ 2) * (3 * (n / d)) * (3 * (n / d)) * 4 * 5 *
                (15 * lg * rectMatMulSize ℂ d cap0 d) :=
              Nat.mul_le_mul (Nat.mul_le_mul_right 5 (Nat.mul_le_mul_right 4
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 200 hR_le) hhMax_le_3)
                  hhMax_le_3))) hMM_sm
          _ = 7560000 * (c_fail + 1) * lg ^ 3 * ((n / d) * (n / d) * rectMatMulSize ℂ d cap0 d) :=
              by ring
          _ ≤ 8000000 * (c_fail + 1) * (mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2) *
                ((n / d) * (n / d) * rectMatMulSize ℂ d cap0 d) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul
                (Nat.mul_le_mul_right _ (by norm_num)) hpow_le)
          _ = K * ((n / d) * (n / d) * rectMatMulSize ℂ d cap0 d) := by dsimp only [K]; ring
      have hT0 : ((lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
            (n * n + 2 * n * min (2 * D) n + 1) +
            (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
              (graphOracle G) (graphWeight G) +
            (2 * n + 4 * n * min (2 * D) n + 1)) +
          (n * n + 1) +
          (runOnFinset (Finset.univ \ R) fun u => extendToAllOnAdjProg n adjH R (est0 u) u).cost
            (graphOracle G) (graphWeight G) +
          (runAllFin fun v => extendToAllOnAdjProg n adjH R (fun u => est1 u v) v).cost
            (graphOracle G) (graphWeight G) ≤ K * (n * n * d) := by
        have h1 : 57 * n * n * lg ^ 2 ≤ 57 * n * n * d * lg ^ 2 := by
          have : 57 * n * n * lg ^ 2 * 1 ≤ 57 * n * n * lg ^ 2 * d := Nat.mul_le_mul_left _ hd
          linarith
        have h2 : n * n + 1 ≤ 2 * n * n * d * lg ^ 2 := by
          have h1n : 1 ≤ n * n := Nat.mul_pos hn hn
          have h1dl : 1 ≤ d * lg ^ 2 := Nat.mul_pos hd (Nat.one_le_pow 2 lg hlg1)
          calc n * n + 1 ≤ n * n + n * n := Nat.add_le_add le_rfl h1n
            _ = 2 * n * n * 1 := by ring
            _ ≤ 2 * n * n * (d * lg ^ 2) := Nat.mul_le_mul_left _ h1dl
            _ = 2 * n * n * d * lg ^ 2 := by ring
        have h3 : 10 * n * n * d * lg ≤ 10 * n * n * d * lg ^ 2 := by
          have : 10 * n * n * d * lg * 1 ≤ 10 * n * n * d * lg * lg := Nat.mul_le_mul_left _ hlg1
          linarith
        have h79 : 57 * n * n * d * lg ^ 2 + 2 * n * n * d * lg ^ 2 + 10 * n * n * d * lg ^ 2 +
            10 * n * n * d * lg ^ 2 = 79 * lg ^ 2 * (n * n * d) := by ring
        have h79_K : 79 * lg ^ 2 ≤ K := by
          have h26 : lg ^ 2 ≤ lg ^ 6 := Nat.pow_le_pow_right hlg1 (by norm_num)
          have hrest : 1 ≤ (c_fail + 1) * mainPrimeConst ^ 2 * lgQ ^ 2 :=
            Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 _ hM1))
              (Nat.one_le_pow 2 _ hlgQ1)
          calc 79 * lg ^ 2 ≤ 8000000 * lg ^ 6 := Nat.mul_le_mul (by norm_num) h26
            _ = 8000000 * lg ^ 6 * 1 := (mul_one _).symm
            _ ≤ 8000000 * lg ^ 6 * ((c_fail + 1) * mainPrimeConst ^ 2 * lgQ ^ 2) :=
                Nat.mul_le_mul_left _ hrest
            _ = K := by dsimp only [K]; ring
        have hsum0 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (hpre_cost.trans h1) h2) (hcost_ext1.trans h3)) (hcost_ext2.trans h3)
        rw [h79] at hsum0
        exact hsum0.trans (Nat.mul_le_mul_right _ h79_K)
      have hmat_tot : matProg.cost (matrixOracle (A_int.map WithTop.some) (B_int.map WithTop.some))
          matrixWeight ≤
          K * ((n / d) * (n / d) * s0) + K * (q * rectMatMulSize ℂ n s0 n) +
            K * ((n / d) * (n / d) * rectMatMulSize ℂ d cap0 d) :=
        hmat_cost.trans (Nat.add_le_add (Nat.add_le_add hT1 hT2) hT3)
      have hrearr : (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
          ((n * n + 2 * n * min (2 * D) n + 1) +
            ((runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                (graphOracle G) (graphWeight G) +
              ((2 * n + 4 * n * min (2 * D) n + 1) +
                (matProg.cost (matrixOracle (A_int.map WithTop.some) (B_int.map WithTop.some))
                    matrixWeight +
                  ((n * n + 1) +
                    ((runOnFinset (Finset.univ \ R) fun u =>
                        extendToAllOnAdjProg n adjH R (est0 u) u).cost
                        (graphOracle G) (graphWeight G) +
                      (runAllFin fun v =>
                        extendToAllOnAdjProg n adjH R (fun u => est1 u v) v).cost
                        (graphOracle G) (graphWeight G))))))) =
          (((lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
              (n * n + 2 * n * min (2 * D) n + 1) +
              (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                (graphOracle G) (graphWeight G) +
              (2 * n + 4 * n * min (2 * D) n + 1)) +
            (n * n + 1) +
            (runOnFinset (Finset.univ \ R) fun u => extendToAllOnAdjProg n adjH R (est0 u) u).cost
              (graphOracle G) (graphWeight G) +
            (runAllFin fun v => extendToAllOnAdjProg n adjH R (fun u => est1 u v) v).cost
              (graphOracle G) (graphWeight G)) +
          matProg.cost (matrixOracle (A_int.map WithTop.some) (B_int.map WithTop.some))
            matrixWeight := by ring
      rw [hrearr]
      calc _ ≤ K * (n * n * d) +
            (K * ((n / d) * (n / d) * s0) + K * (q * rectMatMulSize ℂ n s0 n) +
              K * ((n / d) * (n / d) * rectMatMulSize ℂ d cap0 d)) :=
            Nat.add_le_add hT0 hmat_tot
        _ = K * (n * n * d + (n / d) * (n / d) * s0 +
              q * rectMatMulSize ℂ n s0 n +
              (n / d) * (n / d) * rectMatMulSize ℂ d cap0 d) := by ring
  · -- Degenerate case: either `S = ∅` or `blocks = []` (so `R = univ`); `distDegRange G D = ⊤`!
    have hne_raw : ¬ (1 ≤ (detHittingSetOnAdj n D
          ((lowDegAdjProg n (2 * D)).eval (graphOracle G))).toList.length ∧
        1 ≤ (clusterBlocks d (clusterDecompOnAdj n d
          ((lowDegAdjProg n (2 * D)).eval (graphOracle G))).2).length) := hne
    have htopG : ∀ u v : Fin n, distDegRange G D u v = ⊤ := by
      intro u v
      have htopH : distAtLeastDeg H D u v = ⊤ := by
        by_contra hfin
        obtain ⟨p, hpD, _⟩ := exists_walk_of_distAtLeastDeg_ne_top hfin
        obtain ⟨x, _, hdx⟩ := (le_walkMaxDeg_iff p).mp hpD
        have hS_ne : 1 ≤ sList.length := by
          obtain ⟨s0, hs0, _⟩ := hS_hit x hdx
          have hmem : s0 ∈ sList := Finset.mem_toList.mpr hs0
          have hpos : 0 < sList.length := List.length_pos_of_mem hmem
          omega
        have hB_ne : 1 ≤ blocks.length := by
          have hx_notR : x ∉ R := fun hxR => by have := hdecomp.2.1 x hxR; omega
          have hx_u : x ∈ R ∪ clusters.foldr (fun C acc => C ∪ acc) ∅ := by
            rw [hdecomp.2.2.2.2.1]; exact Finset.mem_univ x
          have hx_f := (Finset.mem_union.mp hx_u).resolve_left hx_notR
          have hmem : ∀ (cs : List (Finset (Fin n))),
              x ∈ cs.foldr (fun C acc => C ∪ acc) ∅ → ∃ C ∈ cs, x ∈ C := by
            intro cs
            induction cs with
            | nil => intro h; simp at h
            | cons C rest ih =>
              intro h
              simp only [List.foldr_cons, Finset.mem_union] at h
              rcases h with hC | hrest
              · exact ⟨C, List.mem_cons_self, hC⟩
              · obtain ⟨C', hC', hxC'⟩ := ih hrest
                exact ⟨C', List.mem_cons_of_mem _ hC', hxC'⟩
          obtain ⟨C, hC, hxC⟩ := hmem clusters hx_f
          obtain ⟨f, hf, _, _⟩ := hblocks.2.2.1 C hC x hxC
          have hpos : 0 < blocks.length := List.length_pos_of_mem hf
          omega
        exact hne ⟨hS_ne, hB_ne⟩
      exact top_le_iff.mp (htopH ▸ lowDegGraph_distAtLeastDeg_le_distDegRange G D u v)
    constructor
    · dsimp only [plusTwoMainDegProg]
      rw [pmfProb_map]
      have hall : ∀ matProg, IsBoundedDegApprox G D 2
          ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G)) := by
        intro matProg u v
        have hev : (plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G) =
            fun _ _ => ⊤ := by
          simp only [plusTwoMainDegDetProg, dite_eq_left hcond, FreeM.eval_bind,
            dite_eq_right hne_raw, FreeM.eval_pure]
        rw [hev, htopG u v]
        exact ⟨le_top, le_top⟩
      have hprob1 : pmfProb (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost)
          (fun matProg => IsBoundedDegApprox G D 2
            ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G))) = 1 := by
        have hcomp0 : pmfProb (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost)
            (fun matProg => ¬ IsBoundedDegApprox G D 2
              ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G))) = 0 := by
          unfold pmfProb
          rw [tsum_eq_zero_iff]
          intro m; simp [hall m]
        have hadd := pmfProb_add_compl (minPlusGroupsProg hMax d sCap 4 q (3 * n) cBoost)
          (fun matProg => IsBoundedDegApprox G D 2
            ((plusTwoMainDegDetProg n D d hMax sCap matProg).eval (graphOracle G)))
        rwa [hcomp0, add_zero] at hadd
      rw [hprob1, ENNReal.toReal_one]
      have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ c_fail := by positivity
      linarith
    · intro prog hprog
      dsimp only [plusTwoMainDegProg] at hprog
      rw [PMF.mem_support_map_iff] at hprog
      obtain ⟨matProg, _, rfl⟩ := hprog
      have hcost_eq : (plusTwoMainDegDetProg n D d hMax sCap matProg).cost
          (graphOracle G) (graphWeight G) =
          (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
          ((n * n + 2 * n * min (2 * D) n + 1) +
            ((runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                (graphOracle G) (graphWeight G) +
              ((2 * n + 4 * n * min (2 * D) n + 1) + 0))) := by
        simp only [plusTwoMainDegDetProg, dite_eq_left hcond, FreeM.cost_bind, cost_graphCharge,
          dite_eq_right hne_raw, FreeM.cost_pure]
        rfl
      rw [hcost_eq]
      have hM1 : 1 ≤ mainPrimeConst := by
        dsimp only [mainPrimeConst]; exact le_add_of_le_right (by norm_num)
      have h26 : lg ^ 2 ≤ lg ^ 6 := Nat.pow_le_pow_right hlg1 (by norm_num)
      have hrest : 1 ≤ (c_fail + 1) * mainPrimeConst ^ 2 * lgQ ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow 2 _ hM1))
          (Nat.one_le_pow 2 _ hlgQ1)
      have h57 : 57 * n * n * lg ^ 2 ≤
          8000000 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 * (n * n * d) := by
        have h1 : 57 * lg ^ 2 ≤ 8000000 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2 := by
          calc 57 * lg ^ 2 ≤ 8000000 * lg ^ 6 := Nat.mul_le_mul (by norm_num) h26
            _ = 8000000 * lg ^ 6 * 1 := (mul_one _).symm
            _ ≤ 8000000 * lg ^ 6 * ((c_fail + 1) * mainPrimeConst ^ 2 * lgQ ^ 2) :=
                Nat.mul_le_mul_left _ hrest
            _ = _ := by ring
        calc 57 * n * n * lg ^ 2 = (57 * lg ^ 2) * (n * n * 1) := by ring
          _ ≤ (8000000 * (c_fail + 1) * mainPrimeConst ^ 2 * lg ^ 6 * lgQ ^ 2) * (n * n * d) :=
              Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ hd)
      have hsum_le : (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
          ((n * n + 2 * n * min (2 * D) n + 1) +
            ((runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                (graphOracle G) (graphWeight G) +
              ((2 * n + 4 * n * min (2 * D) n + 1) + 0))) ≤ 57 * n * n * lg ^ 2 := by
        have hre : (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
            ((n * n + 2 * n * min (2 * D) n + 1) +
              ((runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
                  (graphOracle G) (graphWeight G) +
                ((2 * n + 4 * n * min (2 * D) n + 1) + 0))) =
            (lowDegAdjProg n (2 * D)).cost (graphOracle G) (graphWeight G) +
            (n * n + 2 * n * min (2 * D) n + 1) +
            (runOnFinset S fun s => FreeM.lift (GraphOp.dijkstra n s edgesH)).cost
              (graphOracle G) (graphWeight G) +
            (2 * n + 4 * n * min (2 * D) n + 1) := by ring
        rw [hre]; exact hpre_cost
      exact hsum_le.trans (h57.trans (Nat.mul_le_mul_left _ (by omega)))

end MainBoundedDegPlusTwo

end Papers.arxiv_2511_04775
