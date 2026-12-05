module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10851.RandomizedDDFOuter

/-!
# Theorem 4.8 Core: Probabilistic Correctness & Bit Cost of `randomizedDDFProg`

This module proves probabilistic correctness (`≥ 3 / 4`, in fact `≥ 15 / 16`) and explicit
dynamic bit-operation bounds under `quasiLinearMcCost` and `kuMcCost ε` for `randomizedDDFProg`
(Theorem 4.8, `distinct_degree_factor.tex` lines 355–379) of Chris
Umans and Siki Wang, `arXiv:2511.10851`, under standard Lean axioms.
-/

noncomputable section

public section

namespace Papers.arxiv_2511_10851

open Polynomial
open scoped BigOperators

universe u

section RandomizedDDFTheorem

private def splitBoolEquivRddf (a b : ℕ) :
    ((Fin a → Bool) × (Fin b → Bool)) ≃ (Fin (a + b) → Bool) where
  toFun fg i :=
    if hi : i.val < a then fg.1 ⟨i.val, hi⟩
    else fg.2 ⟨i.val - a, by have := i.isLt; omega⟩
  invFun h :=
    (fun i ↦ h ⟨i.val, by have := i.isLt; omega⟩,
     fun j ↦ h ⟨a + j.val, by have := j.isLt; omega⟩)
  left_inv := by
    rintro ⟨f, g⟩; ext i
    · simp [i.isLt]
    · simp [show ¬ (a + i.val < a) by omega]
  right_inv := by
    intro h; ext i; dsimp only; split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega

private lemma take_ofFn_splitBoolEquivRddf (a b : ℕ) (fg : (Fin a → Bool) × (Fin b → Bool)) :
    (List.ofFn (splitBoolEquivRddf a b fg)).take a = List.ofFn fg.1 := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  have hia : i < a := by simpa using hi₂
  simp [splitBoolEquivRddf, hia]

private lemma drop_ofFn_splitBoolEquivRddf (a b : ℕ) (fg : (Fin a → Bool) × (Fin b → Bool)) :
    (List.ofFn (splitBoolEquivRddf a b fg)).drop a = List.ofFn fg.2 := by
  refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
  simp [splitBoolEquivRddf, show ¬ (a + j < a) by omega]

private lemma ofFn_splitBoolEquivRddf_symm {n a b : ℕ} (h : n = a + b) (cs : Fin n → Bool) :
    List.ofFn (splitBoolEquivRddf a b
      (((Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)).trans
        (splitBoolEquivRddf a b).symm) cs)) = List.ofFn cs := by
  dsimp only [Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  exact List.ext_getElem (by simp [h]) fun i _ _ ↦ by simp

private lemma natIterVal_succ_const_rddf {α : Type*} (n : ℕ) (init : α) (g : α → α) :
    Computability.natIterVal (n + 1) init (fun _ x ↦ g x) =
      Computability.natIterVal n (g init) (fun _ x ↦ g x) := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih =>
    change g (Computability.natIterVal (n + 1) init (fun _ x ↦ g x)) =
      g (Computability.natIterVal n (g init) (fun _ x ↦ g x))
    rw [ih init]

private lemma card_pair_bad_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (BadA : Finset α) (Bad : Finset (α × β))
    {pA pB : ℝ} (hpB : 0 ≤ pB)
    (hA : (BadA.card : ℝ) ≤ pA * (Fintype.card α : ℝ))
    (hB : ∀ a : α, a ∉ BadA →
      ((Bad.filter fun x ↦ x.1 = a).card : ℝ) ≤ pB * (Fintype.card β : ℝ)) :
    (Bad.card : ℝ) ≤ (pA + pB) * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
  classical
  have hfib : Bad.card = ∑ a : α, (Bad.filter fun x ↦ x.1 = a).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro a₁ _ a₂ _ hne
      exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
    (p := (· ∈ BadA)) (f := fun a ↦ ((Bad.filter fun x ↦ x.1 = a).card : ℝ))).symm
  have hcast_fib : (Bad.card : ℝ) = ∑ a : α, ((Bad.filter fun x ↦ x.1 = a).card : ℝ) := by
    exact_mod_cast hfib
  rw [hcast_fib, hsplit]
  have hsum1 : (∑ a ∈ Finset.univ.filter (· ∈ BadA),
      ((Bad.filter fun x ↦ x.1 = a).card : ℝ)) ≤
      pA * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
    have hf_eq : Finset.univ.filter (· ∈ BadA) = BadA := by ext a; simp
    rw [hf_eq]
    have hle_b : ∀ a ∈ BadA,
        ((Bad.filter fun x ↦ x.1 = a).card : ℝ) ≤ (Fintype.card β : ℝ) := by
      intro a _
      have hinj : (Bad.filter fun x ↦ x.1 = a).card ≤ (Finset.univ : Finset β).card :=
        Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ hsnd ↦ Prod.ext
            ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) hsnd)
      exact_mod_cast hinj.trans_eq Finset.card_univ
    calc (∑ a ∈ BadA, ((Bad.filter fun x ↦ x.1 = a).card : ℝ))
        ≤ ∑ _a ∈ BadA, (Fintype.card β : ℝ) := Finset.sum_le_sum hle_b
      _ = (BadA.card : ℝ) * (Fintype.card β : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (pA * (Fintype.card α : ℝ)) * (Fintype.card β : ℝ) :=
          mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
      _ = pA * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring
  have hsum2 : (∑ a ∈ Finset.univ.filter (fun a ↦ ¬ a ∈ BadA),
      ((Bad.filter fun x ↦ x.1 = a).card : ℝ)) ≤
      pB * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by
    calc _ ≤ ∑ _a ∈ Finset.univ.filter (fun a ↦ ¬ a ∈ BadA), (pB * (Fintype.card β : ℝ)) :=
          Finset.sum_le_sum fun a ha ↦ hB a (Finset.mem_filter.mp ha).2
      _ = ((Finset.univ.filter (fun a ↦ ¬ a ∈ BadA)).card : ℝ) *
            (pB * (Fintype.card β : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card α : ℝ) * (pB * (Fintype.card β : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
      _ = pB * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) := by ring
  linarith

/-- Good state predicate after `t` successful BFS rounds: deterministic validity, exact product
conservation, and split-depth witnesses `(k1, k2)` with `k1 + k2 = t` on every active node. -/
def RddfGoodAtRound {F : Type u} [Field F] (w : F[X]) (R : List ℕ) (t : ℕ)
    (wst : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) : Prop :=
  let dw := w.natDegree
  let L0 := rddfL0 dw
  let B_small := rddfBSmall dw
  RddfDetStateValid w R B_small wst ∧
    (wst.1.map Prod.fst).prod * (wst.2.map List.prod).prod = w ∧
    ∀ ns ∈ wst.1, ∃ k1 k2 : ℕ, k1 + k2 = t ∧
      (ns.1.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ k2 * (dw : ℝ) ∧
      (ns.2.length : ℝ) ≤ (1 - 1 / (8 * (L0 : ℝ))) ^ k1 * (R.length : ℝ)

private lemma one_sub_inv_pow_le_half {M : ℕ} (hM : 2 ≤ M) :
    (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have ha_nn : (0 : ℝ) ≤ 1 / ((M : ℝ) - 1) := by positivity
  have hbern := one_add_mul_le_pow (a := 1 / ((M : ℝ) - 1)) (by linarith) M
  have hgt2 : (2 : ℝ) ≤ (1 + 1 / ((M : ℝ) - 1)) ^ M := by
    have hmul : (M : ℝ) * (1 / ((M : ℝ) - 1)) = (M : ℝ) / ((M : ℝ) - 1) := by ring
    have hge1 : (1 : ℝ) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
      rw [le_div_iff₀ hM1_pos]; linarith
    linarith
  have hrec : (1 - 1 / (M : ℝ)) * (1 + 1 / ((M : ℝ) - 1)) = 1 := by
    field_simp [hM_pos.ne', hM1_pos.ne']; ring
  have hrec_pow : (1 - 1 / (M : ℝ)) ^ M * (1 + 1 / ((M : ℝ) - 1)) ^ M = 1 := by
    rw [← mul_pow, hrec, one_pow]
  have hnn : 0 ≤ (1 - 1 / (M : ℝ)) ^ M := by
    refine pow_nonneg ?_ M
    have : 1 / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
    linarith
  nlinarith

private lemma rddfGoodAtRound_dMax_empty {F : Type u} [Field F] {w : F[X]} {R : List ℕ}
    {wst : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])}
    (hgood : RddfGoodAtRound w R (rddfDMax w.natDegree R.length) wst) :
    wst.1 = [] := by
  set dw := w.natDegree
  set rLen := R.length
  set L0 := rddfL0 dw
  set bR := Computability.bitLen (rLen + 2)
  have hL0_2 : 2 ≤ L0 := rddfL0_ge_two dw
  by_contra hne
  obtain ⟨ns, hns⟩ := List.exists_mem_of_ne_nil wst.1 hne
  have hdet := hgood.1.1 ns hns
  obtain ⟨k1, k2, hsum, hdeg_ub, hlen_ub⟩ := hgood.2.2 ns hns
  have hd_ge2 : (2 : ℝ) ≤ (ns.1.natDegree : ℝ) := by exact_mod_cast hdet.2.2.1
  have hB_ge : (64 : ℝ) ≤ (ns.2.length : ℝ) := by
    have : 64 ≤ rddfBSmall dw := by rw [rddfBSmall_eq]; nlinarith only [hL0_2]
    exact_mod_cast this.trans hdet.2.2.2.2.1
  have hD_eq : k1 + k2 = 8 * L0 * bR + 8 * L0 := hsum
  by_cases hk2 : 8 * L0 ≤ k2
  · have h78_8 : (7 / 8 : ℝ) ^ 8 ≤ 1 / 2 := by norm_num
    have hpow_le : (7 / 8 : ℝ) ^ k2 ≤ (1 / 2 : ℝ) ^ L0 := by
      calc (7 / 8 : ℝ) ^ k2
          ≤ (7 / 8 : ℝ) ^ (8 * L0) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
        _ = ((7 / 8 : ℝ) ^ 8) ^ L0 := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ L0 := pow_le_pow_left₀ (by norm_num) h78_8 L0
    have hdw_lt : (dw : ℝ) < (2 : ℝ) ^ L0 := by
      have hle : dw ≤ rddfN0 dw := by rw [rddfN0_eq]; split_ifs <;> omega
      have hlt : rddfN0 dw < 2 ^ L0 := bitLen_lt_two_pow (rddfN0 dw)
      exact_mod_cast lt_of_le_of_lt hle hlt
    have hprod_lt : (7 / 8 : ℝ) ^ k2 * (dw : ℝ) < 1 := by
      calc (7 / 8 : ℝ) ^ k2 * (dw : ℝ)
          ≤ (1 / 2 : ℝ) ^ L0 * (dw : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg dw)
        _ < (1 / 2 : ℝ) ^ L0 * (2 : ℝ) ^ L0 :=
            mul_lt_mul_of_pos_left hdw_lt (pow_pos (by norm_num) L0)
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith
  · have hk1 : 8 * L0 * bR ≤ k1 := by omega
    have hbase_nn : 0 ≤ 1 - 1 / (8 * (L0 : ℝ)) := by
      have : 1 / (8 * (L0 : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ L0 by exact_mod_cast hL0_2]
      linarith
    have hbase_1 : 1 - 1 / (8 * (L0 : ℝ)) ≤ 1 := by
      linarith [show (0 : ℝ) ≤ 1 / (8 * (L0 : ℝ)) by positivity]
    have hstep_half : (1 - 1 / (8 * (L0 : ℝ))) ^ (8 * L0) ≤ 1 / 2 := by
      simpa [Nat.cast_mul] using one_sub_inv_pow_le_half (M := 8 * L0) (by omega)
    have hpow_le : (1 - 1 / (8 * (L0 : ℝ))) ^ k1 ≤ (1 / 2 : ℝ) ^ bR := by
      calc (1 - 1 / (8 * (L0 : ℝ))) ^ k1
          ≤ (1 - 1 / (8 * (L0 : ℝ))) ^ (8 * L0 * bR) :=
            pow_le_pow_of_le_one hbase_nn hbase_1 hk1
        _ = ((1 - 1 / (8 * (L0 : ℝ))) ^ (8 * L0)) ^ bR := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ bR := pow_le_pow_left₀ (by positivity) hstep_half bR
    have hr_lt : (rLen : ℝ) < (2 : ℝ) ^ bR := by
      have hlt : rLen + 2 < 2 ^ bR := bitLen_lt_two_pow (rLen + 2)
      exact_mod_cast (by omega : rLen < 2 ^ bR)
    have hprod_lt : (1 - 1 / (8 * (L0 : ℝ))) ^ k1 * (rLen : ℝ) < 1 := by
      calc (1 - 1 / (8 * (L0 : ℝ))) ^ k1 * (rLen : ℝ)
          ≤ (1 / 2 : ℝ) ^ bR * (rLen : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg rLen)
        _ < (1 / 2 : ℝ) ^ bR * (2 : ℝ) ^ bR :=
            mul_lt_mul_of_pos_left hr_lt (pow_pos (by norm_num) bR)
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith

private lemma rddfNodeTrials_fail_card_le {F : Type u} [Field F] [Fintype F]
    {w : F[X]} (hdw1 : 1 ≤ w.natDegree) {R : List ℕ}
    {nd : F[X] × List (ULift.{u} ℕ)}
    (hnd : RddfDetNodeValid w R (rddfBSmall w.natDegree) nd) :
    let dw := w.natDegree
    let rLen := R.length
    let L0 := rddfL0 dw
    let k_block := rddfKBlock rLen
    let trialCoins := rddfTrialCoins rLen
    let T_trials := rddfTTrials dw rLen
    let nodeCoins := rddfNodeCoins dw rLen
    let D_max := rddfDMax dw rLen
    ((Finset.univ.filter fun nc : Fin nodeCoins → Bool ↦
      (rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins T_trials
        (List.ofFn nc)).1 = false).card : ℝ) ≤
      (1 / (16 * (dw : ℝ) * (D_max : ℝ))) * (2 : ℝ) ^ nodeCoins := by
  classical
  intro dw rLen L0 k_block trialCoins T_trials nodeCoins D_max
  obtain ⟨hu_mon, hu_sq, _, hu_le_w, hS_B, hS_sub, hS_pr, hu_dvd⟩ := hnd
  set u := nd.1
  set S := nd.2.map ULift.down
  have hS_len_B : 16 * (Computability.bitLen (rddfN0 dw)) ^ 2 ≤ S.length := by
    have h1 : 16 * (Computability.bitLen (rddfN0 dw)) ^ 2 = rddfBSmall w.natDegree := by
      dsimp only [dw]; rw [rddfBSmall_eq, rddfL0_eq]; ring
    have h2 : nd.2.length = S.length := (List.length_map _).symm
    omega
  have hn0_2 : 2 ≤ rddfN0 dw := by rw [rddfN0_eq]; split_ifs <;> omega
  have hu_le_n0 : u.natDegree ≤ rddfN0 dw :=
    hu_le_w.trans (by rw [rddfN0_eq]; split_ifs <;> omega)
  have hk_ge : 2 * Computability.bitLen S.length + 4 ≤ k_block :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Computability.bitLen_mono hS_sub.length_le)) 4
  have hmc_ge : (S.length - S.length / (4 * Computability.bitLen (rddfN0 dw))) * k_block ≤
      trialCoins :=
    Nat.mul_le_mul_right k_block ((Nat.sub_le _ _).trans hS_sub.length_le)
  have h1_fail : ((Finset.univ.filter fun tc : Fin trialCoins → Bool ↦
      ¬ (u.natDegree ≤ 8 * (rddfTrialCand u S L0 k_block (List.ofFn tc)).1.natDegree)).card : ℝ) ≤
      (7 / 8 : ℝ) * (2 : ℝ) ^ trialCoins := by
    have hfy_ge := fisherYatesSample_alg_prob_ge_one_eighth (F := F) hn0_2 hS_pr hu_mon hu_sq
      hu_le_n0 hu_dvd hS_len_B hk_ge hmc_ge
    have heq_pred : ∀ tc : Fin trialCoins → Bool,
        (rddfTrialCand u S L0 k_block (List.ofFn tc)).1 =
          Computability.monicGcd
            (X ^ (Fintype.card F ^
              (fisherYatesSample S (S.length - S.length / (4 * L0)) k_block
                (List.ofFn tc)).prod) - X) u := fun tc ↦
      rddfTrialCand_fst hu_mon S L0 k_block (List.ofFn tc)
    let Good1 : (Fin trialCoins → Bool) → Prop := fun tc ↦
      u.natDegree ≤ 8 * (rddfTrialCand u S L0 k_block (List.ofFn tc)).1.natDegree
    have hgood1 : (1 / 8 : ℝ) * (2 : ℝ) ^ trialCoins ≤
        ((Finset.univ.filter Good1).card : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ trialCoins := pow_pos (by norm_num) trialCoins
      have h1 := (le_div_iff₀ hpos).mp hfy_ge
      refine h1.trans_eq ?_
      congr 2
      ext tc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Good1, heq_pred tc]
      rfl
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin trialCoins → Bool))) Good1
    have hcast : ((Finset.univ.filter Good1).card : ℝ) +
        ((Finset.univ.filter fun tc ↦ ¬ Good1 tc).card : ℝ) = (2 : ℝ) ^ trialCoins := by
      exact_mod_cast hpart.trans (by simp)
    linarith
  have ht_fail : ∀ t : ℕ,
      ((Finset.univ.filter fun nc : Fin (t * trialCoins) → Bool ↦
        (Computability.natIterVal t ((false, ((1 : F[X]), ([] : List ℕ))), List.ofFn nc)
          (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)).1.1 = false).card : ℝ) ≤
        (7 / 8 : ℝ) ^ t * (2 : ℝ) ^ (t * trialCoins) := by
    intro t; induction t with
    | zero =>
      rw [pow_zero, one_mul]
      have hle : (Finset.univ.filter fun nc : Fin (0 * trialCoins) → Bool ↦
          (Computability.natIterVal 0 ((false, ((1 : F[X]), ([] : List ℕ))), List.ofFn nc)
            (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)).1.1 = false).card ≤
          2 ^ (0 * trialCoins) :=
        (Finset.card_filter_le _ _).trans_eq (by simp)
      exact_mod_cast hle
    | succ t ih =>
      have htrue_pres : ∀ s : (Bool × (F[X] × List ℕ)) × List Bool,
          s.1.1 = true →
          ∀ k, (Computability.natIterVal k s
            (fun _ x ↦ rddfTrialStepSem u S L0 k_block trialCoins x)).1.1 = true := by
        intro s hs k; induction k generalizing s with
        | zero => exact hs
        | succ k ihk =>
          rw [natIterVal_succ_const_rddf]
          refine ihk _ ?_
          rw [rddfTrialStepSem_of_true _ _ _ _ _ _ hs]
      have hmul_eq : (t + 1) * trialCoins = trialCoins + t * trialCoins := by ring
      let e := ((Equiv.arrowCongr (finCongr hmul_eq) (Equiv.refl Bool))).trans
        (splitBoolEquivRddf trialCoins (t * trialCoins)).symm
      let BadSucc := Finset.univ.filter fun nc : Fin ((t + 1) * trialCoins) → Bool ↦
        (Computability.natIterVal (t + 1) ((false, ((1 : F[X]), ([] : List ℕ))), List.ofFn nc)
          (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)).1.1 = false
      let Bad1 := Finset.univ.filter fun tc : Fin trialCoins → Bool ↦
        ¬ (u.natDegree ≤ 8 * (rddfTrialCand u S L0 k_block (List.ofFn tc)).1.natDegree)
      let BadTl := Finset.univ.filter fun tl : Fin (t * trialCoins) → Bool ↦
        (Computability.natIterVal t ((false, ((1 : F[X]), ([] : List ℕ))), List.ofFn tl)
          (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)).1.1 = false
      have hsub : BadSucc.map e.toEmbedding ⊆ Bad1 ×ˢ BadTl := by
        intro p hp
        rcases Finset.mem_map.mp hp with ⟨nc, hnc, rfl⟩
        have hnc_f := (Finset.mem_filter.mp hnc).2
        set ht_pair := e nc
        have hof : List.ofFn nc =
            List.ofFn (splitBoolEquivRddf trialCoins (t * trialCoins) ht_pair) :=
          (ofFn_splitBoolEquivRddf_symm hmul_eq nc).symm
        have htk : (List.ofFn nc).take trialCoins = List.ofFn ht_pair.1 := by
          rw [hof, take_ofFn_splitBoolEquivRddf]
        have hdr : (List.ofFn nc).drop trialCoins = List.ofFn ht_pair.2 := by
          rw [hof, drop_ofFn_splitBoolEquivRddf]
        rw [natIterVal_succ_const_rddf, rddfTrialStepSem_of_false _ _ _ _ _ _ rfl] at hnc_f
        dsimp only at hnc_f
        rw [htk, hdr] at hnc_f
        by_cases hok : u.natDegree ≤
            8 * (rddfTrialCand u S L0 k_block (List.ofFn ht_pair.1)).1.natDegree
        · simp only [hok, ↓reduceIte] at hnc_f
          have htrue := htrue_pres
            ((true, rddfTrialCand u S L0 k_block (List.ofFn ht_pair.1)), List.ofFn ht_pair.2)
            rfl t
          rw [htrue] at hnc_f; simp at hnc_f
        · simp only [hok, ↓reduceIte] at hnc_f
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hok⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc_f⟩⟩
      have hcard_le : BadSucc.card ≤ Bad1.card * BadTl.card := by
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
        rwa [Finset.card_map] at this
      have hcast_le : (BadSucc.card : ℝ) ≤ (Bad1.card : ℝ) * (BadTl.card : ℝ) := by
        exact_mod_cast hcard_le
      calc (BadSucc.card : ℝ)
          ≤ ((7 / 8 : ℝ) * (2 : ℝ) ^ trialCoins) *
              ((7 / 8 : ℝ) ^ t * (2 : ℝ) ^ (t * trialCoins)) :=
            hcast_le.trans (mul_le_mul h1_fail ih (Nat.cast_nonneg _) (by positivity))
        _ = (7 / 8 : ℝ) ^ (t + 1) * (2 : ℝ) ^ ((t + 1) * trialCoins) := by
            rw [pow_succ, hmul_eq, pow_add]; ring
  have hT : ((Finset.univ.filter fun nc : Fin nodeCoins → Bool ↦
      (Computability.natIterVal T_trials ((false, ((1 : F[X]), ([] : List ℕ))), List.ofFn nc)
        (fun _ s ↦ rddfTrialStepSem u S L0 k_block trialCoins s)).1.1 = false).card : ℝ) ≤
      (7 / 8 : ℝ) ^ T_trials * (2 : ℝ) ^ nodeCoins := ht_fail T_trials
  have hT' : ((Finset.univ.filter fun nc : Fin nodeCoins → Bool ↦
      (rddfNodeTrialsSem u S L0 k_block trialCoins T_trials (List.ofFn nc)).1 = false).card : ℝ) ≤
      (7 / 8 : ℝ) ^ T_trials * (2 : ℝ) ^ nodeCoins := by
    simpa only [rddfNodeTrialsSem_eq] using hT
  refine hT'.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  set bR := Computability.bitLen (rLen + 2)
  set M := 3 * L0 + bR + 8
  have h78_T : (7 / 8 : ℝ) ^ T_trials ≤ (1 / 2 : ℝ) ^ M := by
    have h6 : (7 / 8 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
    dsimp only [T_trials]; rw [rddfTTrials_eq]
    change (7 / 8 : ℝ) ^ (6 * M) ≤ (1 / 2 : ℝ) ^ M
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) h6 M
  have h16_le_2M : 16 * dw * D_max ≤ 2 ^ M := by
    have hdw_lt : dw ≤ 2 ^ L0 := by
      have h1 : dw ≤ rddfN0 dw := by rw [rddfN0_eq]; split_ifs <;> omega
      exact h1.trans (bitLen_lt_two_pow (rddfN0 dw)).le
    have hL0_pow : L0 ≤ 2 ^ L0 := (Nat.lt_two_pow_self (n := L0)).le
    have hbR1_pow : bR + 1 ≤ 2 ^ (bR + 1) := (Nat.lt_two_pow_self (n := bR + 1)).le
    have hD_eq : D_max = 8 * L0 * (bR + 1) := by dsimp only [D_max, L0, bR]; rw [rddfDMax_eq]; ring
    calc 16 * dw * D_max
        = 128 * dw * L0 * (bR + 1) := by rw [hD_eq]; ring
      _ ≤ 2 ^ 7 * 2 ^ L0 * 2 ^ L0 * 2 ^ (bR + 1) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 128 ≤ 2 ^ 7) hdw_lt) hL0_pow)
            hbR1_pow
      _ = 2 ^ (2 * L0 + bR + 8) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega)
  have hD_pos : 1 ≤ D_max := by
    have := rddfL0_ge_two dw; dsimp only [D_max]; rw [rddfDMax_eq]; omega
  have h16_pos : (0 : ℝ) < 16 * (dw : ℝ) * (D_max : ℝ) := by
    have : 1 ≤ 16 * dw * D_max := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have h2M_r : 16 * (dw : ℝ) * (D_max : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast h16_le_2M
  have hhalf_M : (1 / 2 : ℝ) ^ M = 1 / (2 : ℝ) ^ M := one_div_pow 2 M
  exact h78_T.trans (hhalf_M ▸ one_div_le_one_div_of_le h16_pos h2M_r)

private lemma rddfPushSem_all_props {F : Type u} [Field F] [Finite F]
    {w : F[X]} {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    {u : F[X]} (hu_mon : u.Monic) (hu_sq : Squarefree u) (hu_le_w : u.natDegree ≤ w.natDegree)
    {S : List ℕ} (hS_sub : S.Subperm R)
    (hu_dvd : ∀ p : F[X], Irreducible p → p ∣ u → p.natDegree ∣ S.prod)
    {k1 k2 t_next : ℕ} (hk_sum : k1 + k2 = t_next)
    (hu_k2 : (u.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ k2 * (w.natDegree : ℝ))
    (hS_k1 : (S.length : ℝ) ≤ (1 - 1 / (8 * (rddfL0 w.natDegree : ℝ))) ^ k1 * (R.length : ℝ))
    {wst : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])}
    (hact : ∀ ns ∈ wst.1, RddfDetNodeValid w R (rddfBSmall w.natDegree) ns ∧
      ∃ a b : ℕ, a + b = t_next ∧
        (ns.1.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ b * (w.natDegree : ℝ) ∧
        (ns.2.length : ℝ) ≤ (1 - 1 / (8 * (rddfL0 w.natDegree : ℝ))) ^ a * (R.length : ℝ))
    (hlvs : ∀ fs ∈ wst.2, RddfDetLeafValid fs) :
    let wst' := rddfPushSem (rddfBSmall w.natDegree) u S wst
    (∀ ns ∈ wst'.1, RddfDetNodeValid w R (rddfBSmall w.natDegree) ns ∧
      ∃ a b : ℕ, a + b = t_next ∧
        (ns.1.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ b * (w.natDegree : ℝ) ∧
        (ns.2.length : ℝ) ≤ (1 - 1 / (8 * (rddfL0 w.natDegree : ℝ))) ^ a * (R.length : ℝ)) ∧
    (∀ fs ∈ wst'.2, RddfDetLeafValid fs) ∧
    (wst'.1.map Prod.fst).prod * (wst'.2.map List.prod).prod =
      u * ((wst.1.map Prod.fst).prod * (wst.2.map List.prod).prod) ∧
    ((wst'.1.map Prod.fst).map Polynomial.natDegree).sum +
      (wst'.2.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum =
      u.natDegree + ((wst.1.map Prod.fst).map Polynomial.natDegree).sum +
        (wst.2.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum ∧
    wst'.2.length ≤ wst.2.length + u.natDegree := by
  set B_small := rddfBSmall w.natDegree
  have hS_pr : ∀ r ∈ S, r.Prime := fun r hr ↦ hR_prime r (hS_sub.subset hr)
  dsimp -zetaDelta only
  rw [rddfPushSem_eq]
  by_cases hd0 : u.natDegree = 0
  · have hu1 : u = 1 := Polynomial.eq_one_of_monic_natDegree_zero hu_mon hd0
    simp only [hd0, ↓reduceIte]
    exact ⟨hact, hlvs, by rw [hu1, one_mul], by rw [zero_add], by rw [add_zero]⟩
  · simp only [hd0, ↓reduceIte]
    by_cases hd1 : u.natDegree = 1
    · simp only [hd1, ↓reduceIte]
      have hlf : RddfDetLeafValid [u] := by
        refine ⟨u, hu_mon, hu_sq, by omega, ?_⟩
        refine eq_distinctDegreeFactors_of_isDistinctDegreeFactorization hu_mon hu_sq ?_
        rw [isDistinctDegreeFactorization_iff]
        refine ⟨by simp [hd1], fun i hi ↦ ?_, by simp⟩
        simp only [List.length_singleton] at hi
        obtain rfl : i = 0 := by omega
        refine ⟨hu_mon, fun p hp hpu ↦ ?_⟩
        simp only [List.getElem_cons_zero] at hpu
        have := hp.natDegree_pos
        have := Polynomial.natDegree_le_of_dvd hpu hu_mon.ne_zero
        omega
      refine ⟨hact, fun fs hfs ↦ ?_, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hfs with rfl | hmem
        · exact hlf
        · exact hlvs fs hmem
      · simp only [List.map_cons, List.prod_cons, List.prod_nil, mul_one]; ring
      · simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, hd1]; omega
      · simp only [List.length_cons]; omega
    · simp only [hd1, ↓reduceIte]
      by_cases hsm : S.length < B_small
      · simp only [hsm, ↓reduceIte]
        have hev := ddfSmallRProg_eval hu_mon hu_sq hS_pr hu_dvd
        have hsan := rddfSanitized_distinctDegreeFactors hu_mon hu_sq
        have hprod_u : (distinctDegreeFactors u).prod = u :=
          (isDistinctDegreeFactorization_iff.mp
            (distinctDegreeFactors_isDistinctDegreeFactorization hu_mon hu_sq)).2.2
        have hlf : RddfDetLeafValid (distinctDegreeFactors u) := ⟨u, hu_mon, hu_sq, by omega, rfl⟩
        refine ⟨hact, fun fs hfs ↦ ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hfs with rfl | hmem
          · exact hev ▸ hlf
          · exact hlvs fs hmem
        · simp only [List.map_cons, List.prod_cons, hev, hprod_u]; ring
        · simp only [List.map_cons, List.sum_cons, hev, hsan.2]; omega
        · simp only [List.length_cons, hev]
          have := length_distinctDegreeFactors u; omega
      · simp only [hsm, ↓reduceIte]
        have hd2 : 2 ≤ u.natDegree := by omega
        have hnd : RddfDetNodeValid w R B_small (u, S.map ULift.up) :=
          ⟨hu_mon, hu_sq, hd2, hu_le_w, by simp only [List.length_map]; omega,
            by simpa [Function.comp_def] using hS_sub,
            by simpa [Function.comp_def] using hS_pr,
            by simpa [Function.comp_def] using hu_dvd⟩
        refine ⟨fun ns hns ↦ ?_, hlvs, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hns with rfl | hmem
          · exact ⟨hnd, k1, k2, hk_sum, hu_k2, by simpa only [List.length_map] using hS_k1⟩
          · exact hact ns hmem
        · simp only [List.map_cons, List.prod_cons, mul_assoc]
        · simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
        · exact Nat.le_add_right _ _

private def FoldGoodProp {F : Type u} [Field F] (w : F[X]) (R : List ℕ) (t_next : ℕ)
    (xs : List (F[X] × List (ULift.{u} ℕ)))
    (a0 fSem : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])) : Prop :=
  (∀ ns ∈ fSem.1, RddfDetNodeValid w R (rddfBSmall w.natDegree) ns ∧
    ∃ k1 k2 : ℕ, k1 + k2 = t_next ∧
      (ns.1.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ k2 * (w.natDegree : ℝ) ∧
      (ns.2.length : ℝ) ≤ (1 - 1 / (8 * (rddfL0 w.natDegree : ℝ))) ^ k1 * (R.length : ℝ)) ∧
  (∀ fs ∈ fSem.2, RddfDetLeafValid fs) ∧
  (fSem.1.map Prod.fst).prod * (fSem.2.map List.prod).prod =
    (xs.map Prod.fst).prod * ((a0.1.map Prod.fst).prod * (a0.2.map List.prod).prod) ∧
  ((fSem.1.map Prod.fst).map Polynomial.natDegree).sum +
    (fSem.2.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum =
    ((xs.map Prod.fst).map Polynomial.natDegree).sum +
      ((a0.1.map Prod.fst).map Polynomial.natDegree).sum +
      (a0.2.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum

private lemma rddfRound_fail_card_le {F : Type u} [Field F] [Fintype F]
    {w : F[X]} (hdw1 : 1 ≤ w.natDegree)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    {t : ℕ} {wst : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])}
    (hgood : RddfGoodAtRound w R t wst) :
    let dw := w.natDegree
    let rLen := R.length
    let L0 := rddfL0 dw
    let B_small := rddfBSmall dw
    let k_block := rddfKBlock rLen
    let trialCoins := rddfTrialCoins rLen
    let T_trials := rddfTTrials dw rLen
    let nodeCoins := rddfNodeCoins dw rLen
    let roundCoins := rddfRoundCoins dw rLen
    let D_max := rddfDMax dw rLen
    ∀ (BadR0 : Finset (Fin roundCoins → Bool)),
      (∀ rc ∈ BadR0,
        ¬ RddfGoodAtRound w R (t + 1)
          (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
            (wst, List.ofFn rc)).1) →
      (BadR0.card : ℝ) ≤ (1 / (16 * (D_max : ℝ))) * (2 : ℝ) ^ roundCoins := by
  classical
  intro dw rLen L0 B_small k_block trialCoins T_trials nodeCoins roundCoins D_max BadR0 hBadR0
  have hsub_canon : BadR0 ⊆ (Finset.univ.filter fun rc : Fin roundCoins → Bool ↦
      ¬ RddfGoodAtRound w R (t + 1)
        (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
          (wst, List.ofFn rc)).1) :=
    fun rc hrc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ rc, hBadR0 rc hrc⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub_canon)).trans ?_
  have hL0_2 : 2 ≤ L0 := rddfL0_ge_two dw
  have hD_pos : 1 ≤ D_max := by dsimp only [D_max]; rw [rddfDMax_eq]; omega
  by_cases hlen0 : wst.1.length = 0
  · have hnil : wst.1 = [] := List.eq_nil_of_length_eq_zero hlen0
    have hgood_next : ∀ rc : Fin roundCoins → Bool,
        RddfGoodAtRound w R (t + 1)
          (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
            (wst, List.ofFn rc)).1 := fun rc ↦ by
      rw [rddfRoundStepSem_of_length_zero B_small L0 k_block trialCoins T_trials nodeCoins
        roundCoins (wst, List.ofFn rc) hlen0]
      refine ⟨hgood.1, hgood.2.1, ?_⟩
      rw [hnil]; intro _ h; nomatch h
    have hemp : (Finset.univ.filter fun rc : Fin roundCoins → Bool ↦
        ¬ RddfGoodAtRound w R (t + 1)
          (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
            (wst, List.ofFn rc)).1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro rc _; exact not_not.mpr (hgood_next rc)
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hact_len_le : wst.1.length ≤ dw := by
      have hdeg_sum := hgood.1.2.2.1
      have hge1 : ∀ ns ∈ wst.1, 1 ≤ ns.1.natDegree := fun ns hns ↦ by
        have := (hgood.1.1 ns hns).2.2.1; omega
      have hlen_le_sum : ∀ ys : List (F[X] × List (ULift.{u} ℕ)),
          (∀ ns ∈ ys, 1 ≤ ns.1.natDegree) →
          ys.length ≤ ((ys.map Prod.fst).map Polynomial.natDegree).sum := by
        intro ys; induction ys with
        | nil => intro _; simp
        | cons x tl ih =>
          intro hall; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hall x List.mem_cons_self
          have := ih fun y hy ↦ hall y (List.mem_cons_of_mem x hy)
          omega
      have := hlen_le_sum wst.1 hge1
      omega
    have hfold_good : ∀ (xs : List (F[X] × List (ULift.{u} ℕ))) (s : ℕ),
        xs.length ≤ s →
        (∀ ns ∈ xs, RddfDetNodeValid w R B_small ns ∧
          ∃ k1 k2 : ℕ, k1 + k2 = t ∧
            (ns.1.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ k2 * (dw : ℝ) ∧
            (ns.2.length : ℝ) ≤ (1 - 1 / (8 * (L0 : ℝ))) ^ k1 * (rLen : ℝ)) →
        ∀ a0 : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X]),
        (∀ ns ∈ a0.1, RddfDetNodeValid w R B_small ns ∧
          ∃ k1 k2 : ℕ, k1 + k2 = t + 1 ∧
            (ns.1.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ k2 * (dw : ℝ) ∧
            (ns.2.length : ℝ) ≤ (1 - 1 / (8 * (L0 : ℝ))) ^ k1 * (rLen : ℝ)) →
        (∀ fs ∈ a0.2, RddfDetLeafValid fs) →
        ((Finset.univ.filter fun c : Fin (s * nodeCoins) → Bool ↦
          ¬ FoldGoodProp w R (t + 1) xs a0
            (xs.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
              (a0, List.ofFn c)).1).card : ℝ) ≤
          ((xs.length : ℝ) / (16 * (dw : ℝ) * (D_max : ℝ))) * (2 : ℝ) ^ (s * nodeCoins) := by
      intro xs; induction xs with
      | nil =>
        intro s _ _ a0 ha0 hl0
        have hemp : (Finset.univ.filter fun c : Fin (s * nodeCoins) → Bool ↦
            ¬ FoldGoodProp w R (t + 1) [] a0
              (([] : List (F[X] × List (ULift.{u} ℕ))).foldl
                (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
                (a0, List.ofFn c)).1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c _; refine not_not.mpr ⟨ha0, hl0, by simp, by simp⟩
        rw [hemp]; simp
      | cons nd tl ih =>
        intro s hs hxs a0 ha0 hl0
        rcases s with _ | s'
        · simp at hs
        obtain ⟨hnd_det, k1, k2, hk_sum, hnd_deg, hnd_len⟩ := hxs nd List.mem_cons_self
        obtain ⟨hu_mon, hu_sq, _, hu_le_w, hS_B, hS_sub, _, hu_dvd⟩ := hnd_det
        have hstep_good : ∀ (h : Fin nodeCoins → Bool) (tl_c : Fin (s' * nodeCoins) → Bool),
            (rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins T_trials
              (List.ofFn h)).1 = true →
            let wst2 := (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins
              (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c))) nd)
            wst2.2 = List.ofFn tl_c ∧
              FoldGoodProp w R (t + 1) [nd] a0 wst2.1 := by
          intro h tl_c hfb_t
          set S := nd.2.map ULift.down
          have hS_len_eq : S.length = nd.2.length := List.length_map _
          have htk : (List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c))).take
              nodeCoins = List.ofFn h :=
            take_ofFn_splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c)
          have hdr : (List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c))).drop
              nodeCoins = List.ofFn tl_c :=
            drop_ofFn_splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c)
          set fb := rddfNodeTrialsSem nd.1 S L0 k_block trialCoins T_trials (List.ofFn h)
          obtain ⟨hw'_mon, hw'_sq, hw'_dvd, hw'_deg8, _, hS'_subR, hS'_len, hw'_irr⟩ :=
            rddfNodeTrialsSem_props hu_mon hu_sq hS_sub L0 k_block trialCoins T_trials
              (List.ofFn h) hfb_t
          rw [show rddfNodeTrialsSem nd.1 S L0 k_block trialCoins T_trials (List.ofFn h) = fb
            from rfl] at hw'_mon hw'_sq hw'_dvd hw'_deg8 hS'_subR hS'_len hw'_irr
          obtain ⟨hmul_q, hq_mon, hq_sq, hq_dvd, hq_deg⟩ :=
            monic_divByMonic_of_dvd hu_mon hu_sq hw'_mon hw'_dvd
          have hw'_le_u : fb.2.1.natDegree ≤ nd.1.natDegree :=
            Polynomial.natDegree_le_of_dvd hw'_dvd hu_mon.ne_zero
          have hq_le_u : (nd.1 /ₘ fb.2.1).natDegree ≤ nd.1.natDegree := by omega
          have hw'_k2 : (fb.2.1.natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ k2 * (dw : ℝ) :=
            (show (fb.2.1.natDegree : ℝ) ≤ nd.1.natDegree by exact_mod_cast hw'_le_u).trans hnd_deg
          have hS'_k1 : (fb.2.2.length : ℝ) ≤
              (1 - 1 / (8 * (L0 : ℝ))) ^ (k1 + 1) * (rLen : ℝ) := by
            have hq_ge : (S.length : ℝ) / (8 * (L0 : ℝ)) ≤ ((S.length / (4 * L0) : ℕ) : ℝ) := by
              set q0 := S.length / (4 * L0)
              have hq0_ge : 4 * L0 ≤ q0 := by
                have h16 : (4 * L0) * (4 * L0) ≤ S.length := by
                  have hSB : 16 * L0 * L0 ≤ S.length := hS_len_eq ▸ hS_B
                  calc (4 * L0) * (4 * L0) = 16 * L0 * L0 := by ring
                    _ ≤ S.length := hSB
                exact (Nat.le_div_iff_mul_le (by omega)).mpr h16
              have hlt_mod : S.length < (q0 + 1) * (4 * L0) := by
                have hdiv := Nat.div_add_mod S.length (4 * L0)
                have hmod := Nat.mod_lt S.length (by omega : 0 < 4 * L0)
                change (4 * L0) * q0 + S.length % (4 * L0) = S.length at hdiv
                linarith only [hdiv, hmod]
              have hle_8 : S.length ≤ 8 * L0 * q0 := by nlinarith only [hq0_ge, hlt_mod]
              have hle_r : (S.length : ℝ) ≤ 8 * (L0 : ℝ) * (q0 : ℝ) := by exact_mod_cast hle_8
              exact (div_le_iff₀ (by positivity)).mpr (by linarith)
            have hS'_r : (fb.2.2.length : ℝ) ≤ (1 - 1 / (8 * (L0 : ℝ))) * (S.length : ℝ) := by
              rw [hS'_len, Nat.cast_sub (Nat.div_le_self _ _)]
              linarith [show (1 - 1 / (8 * (L0 : ℝ))) * (S.length : ℝ) =
                (S.length : ℝ) - (S.length : ℝ) / (8 * (L0 : ℝ)) by ring]
            have hbase_nn : 0 ≤ 1 - 1 / (8 * (L0 : ℝ)) := by
              have : 1 / (8 * (L0 : ℝ)) ≤ 1 := by
                rw [div_le_one (by positivity)]
                linarith [show (2 : ℝ) ≤ L0 by exact_mod_cast hL0_2]
              linarith
            calc (fb.2.2.length : ℝ)
                ≤ (1 - 1 / (8 * (L0 : ℝ))) * (S.length : ℝ) := hS'_r
              _ ≤ (1 - 1 / (8 * (L0 : ℝ))) *
                  ((1 - 1 / (8 * (L0 : ℝ))) ^ k1 * (rLen : ℝ)) :=
                  mul_le_mul_of_nonneg_left (hS_len_eq ▸ hnd_len) hbase_nn
              _ = (1 - 1 / (8 * (L0 : ℝ))) ^ (k1 + 1) * (rLen : ℝ) := by rw [pow_succ']; ring
          have hq_k2 : ((nd.1 /ₘ fb.2.1).natDegree : ℝ) ≤ (7 / 8 : ℝ) ^ (k2 + 1) * (dw : ℝ) := by
            have h8q : 8 * (nd.1 /ₘ fb.2.1).natDegree ≤ 7 * nd.1.natDegree := by omega
            have hq_r : ((nd.1 /ₘ fb.2.1).natDegree : ℝ) ≤
                (7 / 8 : ℝ) * (nd.1.natDegree : ℝ) := by
              have : (8 : ℝ) * ((nd.1 /ₘ fb.2.1).natDegree : ℝ) ≤ 7 * (nd.1.natDegree : ℝ) := by
                exact_mod_cast h8q
              linarith
            calc ((nd.1 /ₘ fb.2.1).natDegree : ℝ)
                ≤ (7 / 8 : ℝ) * ((7 / 8 : ℝ) ^ k2 * (dw : ℝ)) :=
                  hq_r.trans (mul_le_mul_of_nonneg_left hnd_deg (by norm_num))
              _ = (7 / 8 : ℝ) ^ (k2 + 1) * (dw : ℝ) := by rw [pow_succ']; ring
          set wst1 := rddfPushSem B_small fb.2.1 fb.2.2 a0
          obtain ⟨ha1, hl1, hp1, hd1, _⟩ := rddfPushSem_all_props hR_prime hw'_mon hw'_sq
            (hw'_le_u.trans hu_le_w) hS'_subR hw'_irr (show (k1 + 1) + k2 = t + 1 by omega)
            hw'_k2 hS'_k1 ha0 hl0
          rw [show rddfPushSem (rddfBSmall w.natDegree) fb.2.1 fb.2.2 a0 = wst1 from rfl]
            at ha1 hl1 hp1 hd1
          set wst2 := rddfPushSem B_small (nd.1 /ₘ fb.2.1) S wst1
          obtain ⟨ha2, hl2, hp2, hd2, _⟩ := rddfPushSem_all_props hR_prime hq_mon hq_sq
            (hq_le_u.trans hu_le_w) hS_sub (fun p hp hpd ↦ hu_dvd p hp (hpd.trans hq_dvd))
            (show k1 + (k2 + 1) = t + 1 by omega) hq_k2 (hS_len_eq ▸ hnd_len) ha1 hl1
          rw [show rddfPushSem (rddfBSmall w.natDegree) (nd.1 /ₘ fb.2.1) S wst1 = wst2 from rfl]
            at ha2 hl2 hp2 hd2
          have hstep_eq : rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins
              (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c))) nd =
              (wst2, List.ofFn tl_c) := by
            rw [rddfNodeFoldStepSem_of_true B_small L0 k_block trialCoins T_trials nodeCoins
              (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c))) nd
              (by simpa only [htk] using hfb_t)]
            dsimp only [wst2, wst1, fb, S]
            rw [htk, hdr]
          dsimp -zetaDelta only
          rw [hstep_eq]
          refine ⟨rfl, ha2, hl2, ?_, ?_⟩
          · simp only [List.map_singleton, List.prod_singleton]
            rw [hp2, hp1, ← mul_assoc, mul_comm (nd.1 /ₘ fb.2.1) fb.2.1, hmul_q]
          · simp only [List.map_singleton, List.sum_singleton]
            omega
        -- Apply `card_pair_bad_le` across `(h, tl_c)`
        have hmul_eq : (s' + 1) * nodeCoins = nodeCoins + s' * nodeCoins := by ring
        let e := (Equiv.arrowCongr (finCongr hmul_eq) (Equiv.refl Bool)).trans
          (splitBoolEquivRddf nodeCoins (s' * nodeCoins)).symm
        let BadFold := Finset.univ.filter fun c : Fin ((s' + 1) * nodeCoins) → Bool ↦
          ¬ FoldGoodProp w R (t + 1) (nd :: tl) a0
            ((nd :: tl).foldl
              (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
              (a0, List.ofFn c)).1
        let BadPairs := BadFold.map e.toEmbedding
        let BadNode := Finset.univ.filter fun h : Fin nodeCoins → Bool ↦
          (rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins T_trials
            (List.ofFn h)).1 = false
        have hA_le : (BadNode.card : ℝ) ≤
            (1 / (16 * (dw : ℝ) * (D_max : ℝ))) *
              (Fintype.card (Fin nodeCoins → Bool) : ℝ) := by
          have h1 : (BadNode.card : ℝ) ≤
              (1 / (16 * (dw : ℝ) * (D_max : ℝ))) * (2 : ℝ) ^ nodeCoins :=
            rddfNodeTrials_fail_card_le hdw1 (hxs nd List.mem_cons_self).1
          have h2 : (Fintype.card (Fin nodeCoins → Bool) : ℝ) = (2 : ℝ) ^ nodeCoins := by simp
          rwa [h2]
        have hB_le : ∀ h : Fin nodeCoins → Bool, h ∉ BadNode →
            ((BadPairs.filter fun x ↦ x.1 = h).card : ℝ) ≤
              ((tl.length : ℝ) / (16 * (dw : ℝ) * (D_max : ℝ))) *
                (Fintype.card (Fin (s' * nodeCoins) → Bool) : ℝ) := by
          intro h hh_good
          have hfb_t : (rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins
              T_trials (List.ofFn h)).1 = true := by
            simp only [BadNode, Finset.mem_filter, Finset.mem_univ, true_and] at hh_good
            cases hr : (rddfNodeTrialsSem nd.1 (nd.2.map ULift.down) L0 k_block trialCoins
                T_trials (List.ofFn h)).1
            · exact False.elim (hh_good hr)
            · rfl
          set wst_h := (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins
            (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins)
              (h, fun _ ↦ false))) nd).1
          have hwst_indep : ∀ tl_c : Fin (s' * nodeCoins) → Bool,
              (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins
                (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c))) nd) =
              (wst_h, List.ofFn tl_c) := fun tl_c ↦ by
            have h1 := rddfNodeFoldStepSem_of_true B_small L0 k_block trialCoins T_trials nodeCoins
              (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, tl_c))) nd
              (by simpa only [take_ofFn_splitBoolEquivRddf] using hfb_t)
            have h2 := rddfNodeFoldStepSem_of_true B_small L0 k_block trialCoins T_trials nodeCoins
              (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, fun _ ↦ false))) nd
              (by simpa only [take_ofFn_splitBoolEquivRddf] using hfb_t)
            dsimp only [wst_h]
            rw [h1, h2]
            simp only [take_ofFn_splitBoolEquivRddf, drop_ofFn_splitBoolEquivRddf]
          obtain ⟨_, ha_h, hl_h, hp_h, hd_h⟩ := hstep_good h (fun _ ↦ false) hfb_t
          rw [show (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins
            (a0, List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins)
              (h, fun _ ↦ false))) nd).1 = wst_h from rfl] at ha_h hl_h hp_h hd_h
          let BadTl := Finset.univ.filter fun tl_c : Fin (s' * nodeCoins) → Bool ↦
            ¬ FoldGoodProp w R (t + 1) tl wst_h
              (tl.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
                (wst_h, List.ofFn tl_c)).1
          have hinj_tl : (BadPairs.filter fun x ↦ x.1 = h).card ≤ BadTl.card := by
            refine Finset.card_le_card_of_injOn Prod.snd (fun x hx ↦ ?_)
              (fun x₁ hx₁ x₂ hx₂ hsnd ↦ Prod.ext
                ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) hsnd)
            obtain ⟨hx_bp, hx1⟩ := Finset.mem_filter.mp hx
            rcases Finset.mem_map.mp hx_bp with ⟨c, hc, rfl⟩
            have hc_bad := (Finset.mem_filter.mp hc).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun htl_good ↦ hc_bad ?_⟩
            have hof : List.ofFn c =
                List.ofFn (splitBoolEquivRddf nodeCoins (s' * nodeCoins) (h, (e c).2)) := by
              change (e c).1 = h at hx1
              rw [← hx1, Prod.mk.eta]
              exact (ofFn_splitBoolEquivRddf_symm hmul_eq c).symm
            rw [List.foldl_cons, hof, hwst_indep]
            obtain ⟨ha_t, hl_t, hp_t, hd_t⟩ := htl_good
            rw [Equiv.coe_toEmbedding] at ha_t hl_t hp_t hd_t
            simp only [List.map_singleton, List.prod_singleton, List.sum_singleton] at hp_h hd_h
            refine ⟨ha_t, hl_t, ?_, ?_⟩
            · simp only [List.map_cons, List.prod_cons]
              rw [hp_t, hp_h]; ring
            · simp only [List.map_cons, List.sum_cons]; omega
          have hih := ih s' (by simp at hs; omega)
            (fun y hy ↦ hxs y (List.mem_cons_of_mem nd hy)) wst_h ha_h hl_h
          have hcard_r : ((BadPairs.filter fun x ↦ x.1 = h).card : ℝ) ≤ (BadTl.card : ℝ) := by
            exact_mod_cast hinj_tl
          have hcard_f : (Fintype.card (Fin (s' * nodeCoins) → Bool) : ℝ) =
              (2 : ℝ) ^ (s' * nodeCoins) := by simp
          rw [hcard_f]
          exact hcard_r.trans hih
        have htot := card_pair_bad_le BadNode BadPairs (by positivity) hA_le hB_le
        have hbp_eq : (BadFold.card : ℝ) = (BadPairs.card : ℝ) := by
          dsimp [BadPairs]; rw [Finset.card_map]
        rw [hbp_eq]
        refine htot.trans_eq ?_
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
          Nat.cast_ofNat, List.length_cons]
        rw [hmul_eq, pow_add]
        push_cast; ring
    -- Apply `hfold_good` to `xs = wst.1`, `s = dw`, `a0 = ([], wst.2)`
    have hround_fold : ((Finset.univ.filter fun c : Fin roundCoins → Bool ↦
        ¬ FoldGoodProp w R (t + 1) wst.1 ([], wst.2)
          (wst.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
            (([], wst.2), List.ofFn c)).1).card : ℝ) ≤
        ((wst.1.length : ℝ) / (16 * (dw : ℝ) * (D_max : ℝ))) * (2 : ℝ) ^ roundCoins :=
      hfold_good wst.1 dw hact_len_le
        (fun ns hns ↦ ⟨hgood.1.1 ns hns, hgood.2.2 ns hns⟩) ([], wst.2)
        (fun _ h ↦ nomatch h) hgood.1.2.1
    let BadRound := Finset.univ.filter fun rc : Fin roundCoins → Bool ↦
      ¬ RddfGoodAtRound w R (t + 1)
        (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
          (wst, List.ofFn rc)).1
    let BadFoldTop := Finset.univ.filter fun c : Fin roundCoins → Bool ↦
      ¬ FoldGoodProp w R (t + 1) wst.1 ([], wst.2)
        (wst.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials nodeCoins)
          (([], wst.2), List.ofFn c)).1
    have hsub_top : BadRound ⊆ BadFoldTop := by
      intro rc hrc
      have hbad := (Finset.mem_filter.mp hrc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hfg ↦ hbad ?_⟩
      rw [rddfRoundStepSem_of_length_ne_zero B_small L0 k_block trialCoins T_trials nodeCoins
        roundCoins (wst, List.ofFn rc) hlen0]
      have htk_all : (List.ofFn rc).take roundCoins = List.ofFn rc :=
        List.take_of_length_le (by simp)
      simp only [htk_all]
      obtain ⟨ha_f, hl_f, hp_f, hd_f⟩ := hfg
      simp only [List.map_nil, List.prod_nil, one_mul] at hp_f
      simp only [List.map_nil, List.sum_nil] at hd_f
      have hd_le : ((wst.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials
            nodeCoins) (([], wst.2), List.ofFn rc)).1.1.map Prod.fst
          |>.map Polynomial.natDegree).sum +
          ((wst.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials
            nodeCoins) (([], wst.2), List.ofFn rc)).1.2.map
            fun fs ↦ (fs.map Polynomial.natDegree).sum).sum ≤ dw :=
        hd_f.trans_le hgood.1.2.2.1
      have hl_le : (wst.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins T_trials
          nodeCoins) (([], wst.2), List.ofFn rc)).1.2.length ≤ dw := by
        have hge1 : ∀ fs ∈ (wst.1.foldl (rddfNodeFoldStepSem B_small L0 k_block trialCoins
            T_trials nodeCoins) (([], wst.2), List.ofFn rc)).1.2,
            1 ≤ (fs.map Polynomial.natDegree).sum := fun fs hfs ↦ by
          obtain ⟨h1, h2, _⟩ := rddfDetLeaf_props (hl_f fs hfs); omega
        have hls : ∀ ys : List (List F[X]),
            (∀ fs ∈ ys, 1 ≤ (fs.map Polynomial.natDegree).sum) →
            ys.length ≤ (ys.map fun fs ↦ (fs.map Polynomial.natDegree).sum).sum := by
          intro ys; induction ys with
          | nil => intro _; simp
          | cons y tl ihy =>
            intro hall; simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := hall y List.mem_cons_self
            have := ihy fun z hz ↦ hall z (List.mem_cons_of_mem y hz)
            omega
        have := hls _ hge1; omega
      exact ⟨⟨fun ns hns ↦ (ha_f ns hns).1, hl_f, hd_le, hl_le⟩,
        hp_f.trans hgood.2.1, fun ns hns ↦ (ha_f ns hns).2⟩
    have hcard_top : (BadRound.card : ℝ) ≤ (BadFoldTop.card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_top
    have hfrac_le : (wst.1.length : ℝ) / (16 * (dw : ℝ) * (D_max : ℝ)) ≤
        1 / (16 * (D_max : ℝ)) := by
      have hdw_pos : (0 : ℝ) < (dw : ℝ) := by exact_mod_cast hdw1
      have hD_pos_r : (0 : ℝ) < (D_max : ℝ) := by exact_mod_cast hD_pos
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlen_r : (wst.1.length : ℝ) ≤ (dw : ℝ) := by exact_mod_cast hact_len_le
      nlinarith only [hdw_pos, hD_pos_r, hlen_r]
    exact hcard_top.trans (hround_fold.trans
      (mul_le_mul_of_nonneg_right hfrac_le (by positivity)))

/-- Probabilistic correctness of `randomizedDDFProg` (`≥ 3 / 4`, in fact `≥ 15 / 16`) for any
monic squarefree `w : F[X]` and prime list `R` whose product is divisible by every irreducible
factor degree of `w`. -/
theorem randomizedDDFProg_succeedsWithProb {F : Type u} [Field F] [Finite F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod) :
    randomizedDDFProg.succeedsWithProb F (w, R)
      (fun out ↦ IsDistinctDegreeFactorization w out ∧ out = distinctDegreeFactors w) (3 / 4) := by
  classical
  cases nonempty_fintype F
  have hnc_eq := (rddfNumCoinsProg_spec Computability.quasiLinearMcCost w R).1
  change randomizedDDFProg.numCoins.eval F (w, R) = rddfTotalCoins w.natDegree R.length at hnc_eq
  by_cases hd0 : w.natDegree = 0
  · have hw1 : w = 1 := Polynomial.eq_one_of_monic_natDegree_zero hw_mon hd0
    have hddf1 : distinctDegreeFactors (1 : F[X]) = [] := by
      exact List.eq_nil_of_length_eq_zero
        ((length_distinctDegreeFactors (1 : F[X])).trans Polynomial.natDegree_one)
    have hprop1 : IsDistinctDegreeFactorization (1 : F[X]) [] ∧
        ([] : List F[X]) = distinctDegreeFactors (1 : F[X]) :=
      ⟨hddf1 ▸ isDistinctDegreeFactorization_distinctDegreeFactors Polynomial.monic_one
        squarefree_one, hddf1.symm⟩
    rw [randAlgProg_succeedsWithProb_eq, randAlgProg_successCount_eq]
    have hall : ∀ c : Fin (randomizedDDFProg.numCoins.eval F (w, R)) → Bool,
        IsDistinctDegreeFactorization w (randomizedDDFProg.evalWithCoins F (w, R) c) ∧
          randomizedDDFProg.evalWithCoins F (w, R) c = distinctDegreeFactors w := by
      intro c
      rw [randAlgProg_evalWithCoins_eq,
        (rddfBodyProg_deg_zero Computability.quasiLinearMcCost hd0 R (List.ofFn c)).1]
      subst hw1; exact hprop1
    have hu : ((Finset.univ :
        Finset (Fin (randomizedDDFProg.numCoins.eval F (w, R)) → Bool)).card : ℝ) =
        (2 : ℝ) ^ (randomizedDDFProg.numCoins.eval F (w, R)) := by simp
    refine (mul_le_of_le_one_left (by positivity) (by norm_num)).trans ?_
    rw [← hu]
    exact Nat.cast_le.mpr (Finset.card_le_card fun c _ ↦
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ c, hall c⟩)
  · have hdw1 : 1 ≤ w.natDegree := by omega
    set dw := w.natDegree
    set rLen := R.length
    set L0 := rddfL0 dw
    set B_small := rddfBSmall dw
    set k_block := rddfKBlock rLen
    set trialCoins := rddfTrialCoins rLen
    set T_trials := rddfTTrials dw rLen
    set nodeCoins := rddfNodeCoins dw rLen
    set roundCoins := rddfRoundCoins dw rLen
    set D_max := rddfDMax dw rLen
    have hD_pos : 1 ≤ D_max := by
      have := rddfL0_ge_two dw; dsimp only [D_max]; rw [rddfDMax_eq]; omega
    -- Initial state `wstInit` satisfies `RddfGoodAtRound w R 0 wstInit`
    set wstInit := rddfPushSem B_small w R ([], [])
    have hinit_good : RddfGoodAtRound w R 0 wstInit := by
      obtain ⟨ha0, hl0, hp0, hd0_sum, hlen0_ub⟩ := rddfPushSem_all_props hR_prime hw_mon hw_sq
        le_rfl (List.Subperm.refl R) hw_dvd (k1 := 0) (k2 := 0) (t_next := 0) rfl
        (by simp) (by simp) (wst := ([], [])) (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
      rw [show rddfPushSem (rddfBSmall w.natDegree) w R ([], []) = wstInit from rfl]
        at ha0 hl0 hp0 hd0_sum hlen0_ub
      simp only [List.map_nil, List.prod_nil, mul_one] at hp0
      simp only [List.map_nil, List.sum_nil, add_zero] at hd0_sum
      simp only [List.length_nil, zero_add] at hlen0_ub
      exact ⟨⟨fun ns hns ↦ (ha0 ns hns).1, hl0, hd0_sum.le, hlen0_ub⟩,
        hp0, fun ns hns ↦ (ha0 ns hns).2⟩
    -- Multi-round induction over `r` rounds
    have hrounds_bad : ∀ (r t : ℕ)
        (wst : List (F[X] × List (ULift.{u} ℕ)) × List (List F[X])),
        RddfGoodAtRound w R t wst →
        ((Finset.univ.filter fun cs : Fin (r * roundCoins) → Bool ↦
          ¬ RddfGoodAtRound w R (t + r)
            (Computability.natIterVal r (wst, List.ofFn cs)
              (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials
                nodeCoins roundCoins s)).1).card : ℝ) ≤
          ((r : ℝ) / (16 * (D_max : ℝ))) * (2 : ℝ) ^ (r * roundCoins) := by
      intro r; induction r with
      | zero =>
        intro t wst hgood
        rw [Finset.filter_eq_empty_iff.mpr fun cs _ ↦ by simp [hgood]]
        simp
      | succ r ih =>
        intro t wst hgood
        have hmul_eq : (r + 1) * roundCoins = roundCoins + r * roundCoins := by ring
        let e := (Equiv.arrowCongr (finCongr hmul_eq) (Equiv.refl Bool)).trans
          (splitBoolEquivRddf roundCoins (r * roundCoins)).symm
        let BadAll := Finset.univ.filter fun cs : Fin ((r + 1) * roundCoins) → Bool ↦
          ¬ RddfGoodAtRound w R (t + (r + 1))
            (Computability.natIterVal (r + 1) (wst, List.ofFn cs)
              (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials
                nodeCoins roundCoins s)).1
        let BadPairs := BadAll.map e.toEmbedding
        let BadR0 := Finset.univ.filter fun rc : Fin roundCoins → Bool ↦
          ¬ RddfGoodAtRound w R (t + 1)
            (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
              (wst, List.ofFn rc)).1
        have hA_le : (BadR0.card : ℝ) ≤
            (1 / (16 * (D_max : ℝ))) * (Fintype.card (Fin roundCoins → Bool) : ℝ) := by
          have h1 : (BadR0.card : ℝ) ≤ (1 / (16 * (D_max : ℝ))) * (2 : ℝ) ^ roundCoins :=
            rddfRound_fail_card_le hdw1 hR_prime hgood BadR0
              (fun _ h ↦ (Finset.mem_filter.mp h).2)
          have h2 : (Fintype.card (Fin roundCoins → Bool) : ℝ) = (2 : ℝ) ^ roundCoins := by simp
          rwa [h2]
        have hB_le : ∀ rc : Fin roundCoins → Bool, rc ∉ BadR0 →
            ((BadPairs.filter fun x ↦ x.1 = rc).card : ℝ) ≤
              ((r : ℝ) / (16 * (D_max : ℝ))) *
                (Fintype.card (Fin (r * roundCoins) → Bool) : ℝ) := by
          intro rc hrc_ok
          have hgood1 : RddfGoodAtRound w R (t + 1)
              (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
                (wst, List.ofFn rc)).1 := by
            simp only [BadR0, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hrc_ok
            exact hrc_ok
          set wst1 := (rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins
            roundCoins (wst, List.ofFn rc)).1
          have hstep_rc : ∀ rest : Fin (r * roundCoins) → Bool,
              rddfRoundStepSem B_small L0 k_block trialCoins T_trials nodeCoins roundCoins
                (wst, List.ofFn (splitBoolEquivRddf roundCoins (r * roundCoins) (rc, rest))) =
              (wst1, List.ofFn rest) := fun rest ↦ by
            dsimp only [wst1]
            by_cases hz : wst.1.length = 0
            · rw [rddfRoundStepSem_of_length_zero _ _ _ _ _ _ _ _ hz,
                rddfRoundStepSem_of_length_zero _ _ _ _ _ _ _ _ hz,
                drop_ofFn_splitBoolEquivRddf]
            · rw [rddfRoundStepSem_of_length_ne_zero _ _ _ _ _ _ _ _ hz,
                rddfRoundStepSem_of_length_ne_zero _ _ _ _ _ _ _ _ hz,
                take_ofFn_splitBoolEquivRddf, drop_ofFn_splitBoolEquivRddf,
                List.take_of_length_le (by simp)]
          let BadRest := Finset.univ.filter fun rest : Fin (r * roundCoins) → Bool ↦
            ¬ RddfGoodAtRound w R (t + 1 + r)
              (Computability.natIterVal r (wst1, List.ofFn rest)
                (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials
                  nodeCoins roundCoins s)).1
          have hinj : (BadPairs.filter fun x ↦ x.1 = rc).card ≤ BadRest.card := by
            refine Finset.card_le_card_of_injOn Prod.snd (fun x hx ↦ ?_)
              (fun x₁ hx₁ x₂ hx₂ hsnd ↦ Prod.ext
                ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) hsnd)
            obtain ⟨hx_bp, hx1⟩ := Finset.mem_filter.mp hx
            rcases Finset.mem_map.mp hx_bp with ⟨cs, hcs, rfl⟩
            have hcs_bad := (Finset.mem_filter.mp hcs).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hrest_ok ↦ hcs_bad ?_⟩
            have hof : List.ofFn cs =
                List.ofFn (splitBoolEquivRddf roundCoins (r * roundCoins) (rc, (e cs).2)) := by
              change (e cs).1 = rc at hx1
              rw [← hx1, Prod.mk.eta]
              exact (ofFn_splitBoolEquivRddf_symm hmul_eq cs).symm
            rw [natIterVal_succ_const_rddf, hof, hstep_rc, show t + (r + 1) = t + 1 + r by omega]
            exact hrest_ok
          have hih := ih (t + 1) wst1 hgood1
          have hcard_r : ((BadPairs.filter fun x ↦ x.1 = rc).card : ℝ) ≤ (BadRest.card : ℝ) := by
            exact_mod_cast hinj
          have hcard_f : (Fintype.card (Fin (r * roundCoins) → Bool) : ℝ) =
              (2 : ℝ) ^ (r * roundCoins) := by simp
          rw [hcard_f]
          exact hcard_r.trans hih
        have htot := card_pair_bad_le BadR0 BadPairs (by positivity) hA_le hB_le
        have hbp_eq : (BadAll.card : ℝ) = (BadPairs.card : ℝ) := by
          dsimp [BadPairs]; rw [Finset.card_map]
        rw [hbp_eq]
        refine htot.trans_eq ?_
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
          Nat.cast_ofNat]
        rw [hmul_eq, pow_add]
        push_cast; ring
    have hD_bad := hrounds_bad D_max 0 wstInit hinit_good
    rw [zero_add] at hD_bad
    have hnc_tot : randomizedDDFProg.numCoins.eval F (w, R) = D_max * roundCoins := by
      rw [hnc_eq, rddfTotalCoins_eq]
      simp only [hd0, ↓reduceIte]; rfl
    -- Use `rddfBodyProg_eval_and_cost` with a valid `H_deg` to connect `RddfGoodAtRound` to output
    set bP0 := Computability.bitLen (R.prod + 2)
    set bbP0 := Computability.bitLen bP0
    set qB0 := Computability.bitLen (Fintype.card F)
    set H0 := 1400 * (Computability.bitLen dw) ^ 2 * qB0 ^ 2 * (qB0 + bP0) +
      320 * bP0 * bbP0 ^ 3 + 1
    have hHQ0 : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ dw →
        ∀ e ≤ R.prod, highQPowerProg.bitCost F Computability.quasiLinearMcCost (u, e) ≤
          u.natDegree * H0 := fun u hu_m hu1 hu_dw e he ↦ by
      have hb := highQPowerProg_bitCost_quasiLinear_le hu_m hu1 e
      have hbl_u : (Computability.bitLen u.natDegree) ^ 2 ≤ (Computability.bitLen dw) ^ 2 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono hu_dw) 2
      have hbl_e : Computability.bitLen e ≤ bP0 := Computability.bitLen_mono (by omega)
      have hbbl_e : (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤ bbP0 ^ 3 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono hbl_e) 3
      have ht1 : 1400 * u.natDegree * (Computability.bitLen u.natDegree) ^ 2 * qB0 ^ 2 *
          (qB0 + Computability.bitLen e) ≤
          u.natDegree * (1400 * (Computability.bitLen dw) ^ 2 * qB0 ^ 2 * (qB0 + bP0)) := by
        calc _ = u.natDegree * (1400 * (Computability.bitLen u.natDegree) ^ 2 * qB0 ^ 2 *
                (qB0 + Computability.bitLen e)) := by ring
          _ ≤ u.natDegree * (1400 * (Computability.bitLen dw) ^ 2 * qB0 ^ 2 * (qB0 + bP0)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1400 hbl_u)) (by omega))
      have ht2 : 320 * Computability.bitLen e *
          (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤
          u.natDegree * (320 * bP0 * bbP0 ^ 3) := by
        have h1 : 320 * Computability.bitLen e *
            (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤ 320 * bP0 * bbP0 ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 320 hbl_e) hbbl_e
        exact h1.trans (Nat.le_mul_of_pos_left _ hu1)
      dsimp only [H0]; linarith
    let eCoins := Equiv.arrowCongr (finCongr hnc_tot) (Equiv.refl Bool)
    let GoodOut : (Fin (randomizedDDFProg.numCoins.eval F (w, R)) → Bool) → Prop := fun c ↦
      IsDistinctDegreeFactorization w (randomizedDDFProg.evalWithCoins F (w, R) c) ∧
        randomizedDDFProg.evalWithCoins F (w, R) c = distinctDegreeFactors w
    let BadOut := Finset.univ.filter fun c ↦ ¬ GoodOut c
    let BadD := Finset.univ.filter fun cs : Fin (D_max * roundCoins) → Bool ↦
      ¬ RddfGoodAtRound w R D_max
        (Computability.natIterVal D_max (wstInit, List.ofFn cs)
          (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials
            nodeCoins roundCoins s)).1
    have hsub_out : BadOut.map eCoins.toEmbedding ⊆ BadD := by
      intro cs' hcs'
      rcases Finset.mem_map.mp hcs' with ⟨c, hc, rfl⟩
      have hc_bad := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hgood_fin ↦ hc_bad ?_⟩
      have hof : List.ofFn (eCoins c) = List.ofFn c :=
        List.ext_getElem (by simp [hnc_tot]) fun i _ _ ↦ by simp [eCoins]
      rw [Equiv.coe_toEmbedding, hof] at hgood_fin
      have hemp_act : (Computability.natIterVal D_max (wstInit, List.ofFn c)
          (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials
            nodeCoins roundCoins s)).1.1 = [] :=
        rddfGoodAtRound_dMax_empty hgood_fin
      have hprod_w : ((Computability.natIterVal D_max (wstInit, List.ofFn c)
          (fun _ s ↦ rddfRoundStepSem B_small L0 k_block trialCoins T_trials
            nodeCoins roundCoins s)).1.2.map List.prod).prod = w := by
        have hp := hgood_fin.2.1
        rwa [hemp_act, List.map_nil, List.prod_nil, one_mul] at hp
      have hbody := (rddfBodyProg_eval_and_cost Computability.quasiLinearMcCost hw_mon hw_sq hdw1
        hR_prime hw_dvd le_rfl (by dsimp [H0]; omega) hHQ0 (List.ofFn c)).2.2.2.1 hemp_act hprod_w
      have hout : randomizedDDFProg.evalWithCoins F (w, R) c = distinctDegreeFactors w := by
        rw [randAlgProg_evalWithCoins_eq]; exact hbody
      exact ⟨hout ▸ isDistinctDegreeFactorization_distinctDegreeFactors hw_mon hw_sq, hout⟩
    have hbad_le : (BadOut.card : ℝ) ≤
        (1 / 16 : ℝ) * (2 : ℝ) ^ (randomizedDDFProg.numCoins.eval F (w, R)) := by
      have hc1 : (BadOut.card : ℝ) ≤ (BadD.card : ℝ) := by
        have := Finset.card_le_card hsub_out; rw [Finset.card_map] at this; exact_mod_cast this
      have hD_pos_r : (0 : ℝ) < (D_max : ℝ) := by exact_mod_cast hD_pos
      have hfrac : (D_max : ℝ) / (16 * (D_max : ℝ)) = 1 / 16 := by field_simp [hD_pos_r.ne']
      calc (BadOut.card : ℝ) ≤ (BadD.card : ℝ) := hc1
        _ ≤ ((D_max : ℝ) / (16 * (D_max : ℝ))) * (2 : ℝ) ^ (D_max * roundCoins) := hD_bad
        _ = (1 / 16 : ℝ) * (2 : ℝ) ^ (randomizedDDFProg.numCoins.eval F (w, R)) := by
            rw [hfrac, hnc_tot]
    rw [randAlgProg_succeedsWithProb_eq, randAlgProg_successCount_eq]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (randomizedDDFProg.numCoins.eval F (w, R)) → Bool))) GoodOut
    have hcast : ((Finset.univ.filter GoodOut).card : ℝ) + (BadOut.card : ℝ) =
        (2 : ℝ) ^ (randomizedDDFProg.numCoins.eval F (w, R)) := by
      exact_mod_cast hpart.trans (by simp)
    have hgood_15 : (15 / 16 : ℝ) * (2 : ℝ) ^ (randomizedDDFProg.numCoins.eval F (w, R)) ≤
        ((Finset.univ.filter GoodOut).card : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_right (by norm_num : (3 / 4 : ℝ) ≤ 15 / 16)
      (by positivity)).trans (hgood_15.trans ?_)
    exact Nat.cast_le.mpr (Finset.card_le_card fun c hc ↦
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
        ⟨Finset.mem_univ c, (Finset.mem_filter.mp hc).2⟩)

/-- Output polynomial degree bound for `randomizedDDFProg.body` (used when wiring into
`recurSplitProg` in Theorem 4.9). -/
theorem randomizedDDFProg_body_deg_le {F : Type u} [Field F] [Finite F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod)
    (allCoins : List Bool) :
    ∀ p ∈ randomizedDDFProg.body.eval F ((w, R), allCoins), p.natDegree ≤ w.natDegree := by
  cases nonempty_fintype F
  by_cases hd0 : w.natDegree = 0
  · rw [(rddfBodyProg_deg_zero Computability.quasiLinearMcCost hd0 R allCoins).1]
    intro _ h; nomatch h
  · have hdw1 : 1 ≤ w.natDegree := by omega
    set bP0 := Computability.bitLen (R.prod + 2)
    set bbP0 := Computability.bitLen bP0
    set qB0 := Computability.bitLen (Fintype.card F)
    set H0 := 1400 * (Computability.bitLen w.natDegree) ^ 2 * qB0 ^ 2 * (qB0 + bP0) +
      320 * bP0 * bbP0 ^ 3 + 1
    have hHQ0 : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ w.natDegree →
        ∀ e ≤ R.prod, highQPowerProg.bitCost F Computability.quasiLinearMcCost (u, e) ≤
          u.natDegree * H0 := fun u hu_m hu1 hu_dw e he ↦ by
      have hb := highQPowerProg_bitCost_quasiLinear_le hu_m hu1 e
      have hbl_u : (Computability.bitLen u.natDegree) ^ 2 ≤
          (Computability.bitLen w.natDegree) ^ 2 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono hu_dw) 2
      have hbl_e : Computability.bitLen e ≤ bP0 := Computability.bitLen_mono (by omega)
      have hbbl_e : (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤ bbP0 ^ 3 :=
        Nat.pow_le_pow_left (Computability.bitLen_mono hbl_e) 3
      have ht1 : 1400 * u.natDegree * (Computability.bitLen u.natDegree) ^ 2 * qB0 ^ 2 *
          (qB0 + Computability.bitLen e) ≤
          u.natDegree *
            (1400 * (Computability.bitLen w.natDegree) ^ 2 * qB0 ^ 2 * (qB0 + bP0)) := by
        calc _ = u.natDegree * (1400 * (Computability.bitLen u.natDegree) ^ 2 * qB0 ^ 2 *
                (qB0 + Computability.bitLen e)) := by ring
          _ ≤ u.natDegree *
                (1400 * (Computability.bitLen w.natDegree) ^ 2 * qB0 ^ 2 * (qB0 + bP0)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1400 hbl_u)) (by omega))
      have ht2 : 320 * Computability.bitLen e *
          (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤
          u.natDegree * (320 * bP0 * bbP0 ^ 3) :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left 320 hbl_e) hbbl_e).trans
          (Nat.le_mul_of_pos_left _ hu1)
      dsimp only [H0]; linarith
    exact (rddfBodyProg_eval_and_cost Computability.quasiLinearMcCost hw_mon hw_sq hdw1
      hR_prime hw_dvd le_rfl (by dsimp [H0]; omega) hHQ0 allCoins).2.2.1

/-- Explicit dynamic bit-cost bound for `randomizedDDFProg.body` under `quasiLinearMcCost` when
`1 ≤ w.natDegree`. -/
theorem randomizedDDFProg_body_bitCost_quasiLinear_le {F : Type u} [Field F] [Fintype F]
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w) (hdw1 : 1 ≤ w.natDegree)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod)
    {P : ℕ} (hP : R.prod ≤ P) (allCoins : List Bool) :
    let dw := w.natDegree
    let rLen := R.length
    let bW := Computability.bitLen (2 * dw + rLen + 16)
    let bP := Computability.bitLen (P + 2)
    let bbP := Computability.bitLen bP
    let qB := Computability.bitLen (Fintype.card F)
    randomizedDDFProg.body.bitCost F Computability.quasiLinearMcCost ((w, R), allCoins) ≤
      2600000000000 * dw * (rLen + bP + 1) * bW ^ 11 * bbP ^ 3 * qB ^ 3 := by
  intro dw rLen bW bP bbP qB
  set H_ql := 1400 * bW ^ 2 * qB ^ 2 * (qB + bP) + 320 * bP * bbP ^ 3 + 1
  have hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ dw →
      ∀ e ≤ P, highQPowerProg.bitCost F Computability.quasiLinearMcCost (u, e) ≤
        u.natDegree * H_ql := fun u hu_m hu1 hu_dw e he ↦ by
    have hb := highQPowerProg_bitCost_quasiLinear_le hu_m hu1 e
    have hbl_u : (Computability.bitLen u.natDegree) ^ 2 ≤ bW ^ 2 :=
      Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 2
    have hbl_e : Computability.bitLen e ≤ bP := Computability.bitLen_mono (by omega)
    have hbbl_e : (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤ bbP ^ 3 :=
      Nat.pow_le_pow_left (Computability.bitLen_mono hbl_e) 3
    have ht1 : 1400 * u.natDegree * (Computability.bitLen u.natDegree) ^ 2 * qB ^ 2 *
        (qB + Computability.bitLen e) ≤
        u.natDegree * (1400 * bW ^ 2 * qB ^ 2 * (qB + bP)) := by
      calc _ = u.natDegree * (1400 * (Computability.bitLen u.natDegree) ^ 2 * qB ^ 2 *
              (qB + Computability.bitLen e)) := by ring
        _ ≤ u.natDegree * (1400 * bW ^ 2 * qB ^ 2 * (qB + bP)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1400 hbl_u)) (by omega))
    have ht2 : 320 * Computability.bitLen e *
        (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤
        u.natDegree * (320 * bP * bbP ^ 3) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 320 hbl_e) hbbl_e).trans
        (Nat.le_mul_of_pos_left _ hu1)
    dsimp only [H_ql]; linarith
  have hmain := (rddfBodyProg_eval_and_cost Computability.quasiLinearMcCost hw_mon hw_sq hdw1
    hR_prime hw_dvd hP (by dsimp [H_ql]; omega) hHQ allCoins).2.2.2.2
  have hbW1 : 1 ≤ bW := Computability.bitLen_pos _
  have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  set U := (rLen + bP + 1) * bW ^ 3 * bbP ^ 3 * qB ^ 3
  have hU1 : 1 ≤ U :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hH_U : H_ql ≤ 3121 * U := by
    have h1 : bW ^ 2 * qB ^ 2 * qB ≤ U := by
      calc bW ^ 2 * qB ^ 2 * qB = 1 * bW ^ 2 * 1 * qB ^ 3 := by ring
        _ ≤ U := Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hbW1 (by decide : 2 ≤ 3)))
            (Nat.one_le_pow 3 bbP (by omega)))
    have h2 : bW ^ 2 * qB ^ 2 * bP ≤ U := by
      calc bW ^ 2 * qB ^ 2 * bP = bP * bW ^ 2 * 1 * qB ^ 2 := by ring
        _ ≤ U := Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
              (Nat.pow_le_pow_right hbW1 (by decide : 2 ≤ 3))) (Nat.one_le_pow 3 bbP (by omega)))
            (Nat.pow_le_pow_right hqB1 (by decide : 2 ≤ 3))
    have h3 : bP * bbP ^ 3 ≤ U := by
      calc bP * bbP ^ 3 = bP * 1 * bbP ^ 3 * 1 := by ring
        _ ≤ U := Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.one_le_pow 3 bW (by omega))))
            (Nat.one_le_pow 3 qB (by omega))
    have hdist : 1400 * bW ^ 2 * qB ^ 2 * (qB + bP) =
        1400 * (bW ^ 2 * qB ^ 2 * qB) + 1400 * (bW ^ 2 * qB ^ 2 * bP) := by ring
    dsimp only [H_ql]; linarith only [h1, h2, h3, hdist, hU1]
  have ht2_U : (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 ≤ U := by
    calc (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 = (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 * 1 := by ring
      _ ≤ U := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbbP1 (by decide : 2 ≤ 3)))
          (Nat.one_le_pow 3 qB (by omega))
  have ht3_U : bW ^ 3 * qB ^ 2 ≤ U := by
    calc bW ^ 3 * qB ^ 2 = 1 * bW ^ 3 * 1 * qB ^ 2 := by ring
      _ ≤ U := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (Nat.one_le_pow 3 bbP (by omega)))
          (Nat.pow_le_pow_right hqB1 (by decide : 2 ≤ 3))
  have hV_le : H_ql + (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 + bW ^ 3 * qB ^ 2 ≤ 3123 * U := by
    linarith only [hH_U, ht2_U, ht3_U]
  calc randomizedDDFProg.body.bitCost F Computability.quasiLinearMcCost ((w, R), allCoins)
      ≤ 800000000 * dw * bW ^ 8 * (3123 * U) :=
        hmain.trans (Nat.mul_le_mul_left _ hV_le)
    _ = 2498400000000 * dw * (rLen + bP + 1) * bW ^ 11 * bbP ^ 3 * qB ^ 3 := by
        dsimp only [U]; ring
    _ ≤ 2600000000000 * dw * (rLen + bP + 1) * bW ^ 11 * bbP ^ 3 * qB ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))))

/-- Explicit dynamic bit-cost bound for `randomizedDDFProg.body` under `kuMcCost ε` (`0 ≤ ε ≤ 1`)
when `1 ≤ w.natDegree`. -/
theorem randomizedDDFProg_body_bitCost_ku_le {F : Type u} [Field F] [Fintype F]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {w : F[X]} (hw_mon : w.Monic) (hw_sq : Squarefree w) (hdw1 : 1 ≤ w.natDegree)
    {R : List ℕ} (hR_prime : ∀ r ∈ R, r.Prime)
    (hw_dvd : ∀ u : F[X], Irreducible u → u ∣ w → u.natDegree ∣ R.prod)
    {P : ℕ} (hP : R.prod ≤ P) (allCoins : List Bool) :
    let dw := w.natDegree
    let rLen := R.length
    let bW := Computability.bitLen (2 * dw + rLen + 16)
    let bP := Computability.bitLen (P + 2)
    let bbP := Computability.bitLen bP
    let qB := Computability.bitLen (Fintype.card F)
    (randomizedDDFProg.body.bitCost F (Computability.kuMcCost ε) ((w, R), allCoins) : ℝ) ≤
      24000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε * ((rLen + bP + 1 : ℕ) : ℝ) *
        (bW : ℝ) ^ 11 * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3 := by
  intro dw rLen bW bP bbP qB
  set K_dw := ⌈(dw : ℝ) ^ ε⌉₊
  have hK_pos : 1 ≤ K_dw := by
    have h1 : (1 : ℝ) ≤ (dw : ℝ) ^ ε :=
      Real.one_le_rpow (by exact_mod_cast hdw1) hε0
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have hK_ub : (K_dw : ℝ) ≤ 2 * (dw : ℝ) ^ ε := by
    have h1 : (1 : ℝ) ≤ (dw : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hdw1) hε0
    have hlt := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (dw : ℝ) ^ ε)).le
    linarith
  set H_ku := 7000 * K_dw * bW ^ 2 * qB ^ 2 * (qB + bP) + 320 * bP * bbP ^ 3 + 1
  have hHQ : ∀ u : F[X], u.Monic → 1 ≤ u.natDegree → u.natDegree ≤ dw →
      ∀ e ≤ P, highQPowerProg.bitCost F (Computability.kuMcCost ε) (u, e) ≤
        u.natDegree * H_ku := fun u hu_m hu1 hu_dw e he ↦ by
    have hb := highQPowerProg_bitCost_ku_le hε0 hu_m hu1 e
    have hceil_u : ⌈((u.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ ≤ 5 * u.natDegree * K_dw := by
      have hu_r : ((u.natDegree + 1 : ℕ) : ℝ) ≤ 2 * (u.natDegree : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ u.natDegree by exact_mod_cast hu1]
      have h2_pow : (2 : ℝ) ^ (1 + ε) ≤ 4 := by
        calc (2 : ℝ) ^ (1 + ε) ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      have hrpow : ((u.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε) ≤
          4 * (u.natDegree : ℝ) * (dw : ℝ) ^ ε := by
        calc ((u.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε)
            ≤ (2 * (u.natDegree : ℝ)) ^ (1 + ε) :=
              Real.rpow_le_rpow (by positivity) hu_r (by linarith)
          _ = (2 : ℝ) ^ (1 + ε) * ((u.natDegree : ℝ) ^ (1 : ℝ) * (u.natDegree : ℝ) ^ ε) := by
              rw [Real.mul_rpow (by norm_num) (by positivity),
                Real.rpow_add (x := (u.natDegree : ℝ))
                  (by exact_mod_cast (by omega : 0 < u.natDegree))]
          _ ≤ 4 * ((u.natDegree : ℝ) * (dw : ℝ) ^ ε) := by
              rw [Real.rpow_one]
              exact mul_le_mul h2_pow
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu_dw) hε0)
                  (by positivity))
                (by positivity) (by norm_num)
          _ = 4 * (u.natDegree : ℝ) * (dw : ℝ) ^ ε := by ring
      refine Nat.ceil_le.mpr (hrpow.trans ?_)
      have hle_c : (dw : ℝ) ^ ε ≤ (K_dw : ℝ) := Nat.le_ceil _
      push_cast
      calc 4 * (u.natDegree : ℝ) * (dw : ℝ) ^ ε
          ≤ 4 * (u.natDegree : ℝ) * (K_dw : ℝ) :=
            mul_le_mul_of_nonneg_left hle_c (by positivity)
        _ ≤ 5 * (u.natDegree : ℝ) * (K_dw : ℝ) := by
            have h0 : 0 ≤ (u.natDegree : ℝ) * (K_dw : ℝ) := by positivity
            linarith only [h0]
    have hbl_u : (Computability.bitLen u.natDegree) ^ 2 ≤ bW ^ 2 :=
      Nat.pow_le_pow_left (Computability.bitLen_mono (by omega)) 2
    have hbl_e : Computability.bitLen e ≤ bP := Computability.bitLen_mono (by omega)
    have hbbl_e : (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤ bbP ^ 3 :=
      Nat.pow_le_pow_left (Computability.bitLen_mono hbl_e) 3
    have ht1 : 1400 * ⌈((u.natDegree + 1 : ℕ) : ℝ) ^ (1 + ε)⌉₊ *
        (Computability.bitLen u.natDegree) ^ 2 * qB ^ 2 * (qB + Computability.bitLen e) ≤
        u.natDegree * (7000 * K_dw * bW ^ 2 * qB ^ 2 * (qB + bP)) := by
      calc _ ≤ 1400 * (5 * u.natDegree * K_dw) * bW ^ 2 * qB ^ 2 * (qB + bP) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _
              (Nat.mul_le_mul (Nat.mul_le_mul_left 1400 hceil_u) hbl_u)) (by omega)
        _ = u.natDegree * (7000 * K_dw * bW ^ 2 * qB ^ 2 * (qB + bP)) := by ring
    have ht2 : 320 * Computability.bitLen e *
        (Computability.bitLen (Computability.bitLen e)) ^ 3 ≤
        u.natDegree * (320 * bP * bbP ^ 3) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 320 hbl_e) hbbl_e).trans
        (Nat.le_mul_of_pos_left _ hu1)
    dsimp only [H_ku]; linarith
  have hmain := (rddfBodyProg_eval_and_cost (Computability.kuMcCost ε) hw_mon hw_sq hdw1
    hR_prime hw_dvd hP (by dsimp [H_ku]; omega) hHQ allCoins).2.2.2.2
  have hbW1 : 1 ≤ bW := Computability.bitLen_pos _
  have hbbP1 : 1 ≤ bbP := Computability.bitLen_pos _
  have hqB1 : 1 ≤ qB := Computability.bitLen_pos _
  set U := K_dw * (rLen + bP + 1) * bW ^ 3 * bbP ^ 3 * qB ^ 3
  have hH_U : H_ku ≤ 14321 * U := by
    have h1 : K_dw * bW ^ 2 * qB ^ 2 * qB ≤ U := by
      calc K_dw * bW ^ 2 * qB ^ 2 * qB = K_dw * 1 * bW ^ 2 * 1 * qB ^ 3 := by ring
        _ ≤ U := Nat.mul_le_mul_right _ (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left K_dw (by omega))
              (Nat.pow_le_pow_right hbW1 (by decide : 2 ≤ 3)))
            (Nat.one_le_pow 3 bbP (by omega)))
    have h2 : K_dw * bW ^ 2 * qB ^ 2 * bP ≤ U := by
      calc K_dw * bW ^ 2 * qB ^ 2 * bP = K_dw * bP * bW ^ 2 * 1 * qB ^ 2 := by ring
        _ ≤ U := Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left K_dw (by omega))
              (Nat.pow_le_pow_right hbW1 (by decide : 2 ≤ 3))) (Nat.one_le_pow 3 bbP (by omega)))
            (Nat.pow_le_pow_right hqB1 (by decide : 2 ≤ 3))
    have h3 : bP * bbP ^ 3 ≤ U := by
      calc bP * bbP ^ 3 = 1 * bP * 1 * bbP ^ 3 * 1 := by ring
        _ ≤ U := Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hK_pos (by omega))
              (Nat.one_le_pow 3 bW (by omega))))
            (Nat.one_le_pow 3 qB (by omega))
    have hU1 : 1 ≤ U :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
    have hdist : 7000 * K_dw * bW ^ 2 * qB ^ 2 * (qB + bP) =
        7000 * (K_dw * bW ^ 2 * qB ^ 2 * qB) + 7000 * (K_dw * bW ^ 2 * qB ^ 2 * bP) := by ring
    dsimp only [H_ku]; linarith only [h1, h2, h3, hU1, hdist]
  have ht2_U : (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 ≤ U := by
    calc (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 =
          1 * (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 * 1 := by ring
      _ ≤ U := Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_pos))
            (Nat.pow_le_pow_right hbbP1 (by decide : 2 ≤ 3)))
          (Nat.one_le_pow 3 qB (by omega))
  have ht3_U : bW ^ 3 * qB ^ 2 ≤ U := by
    calc bW ^ 3 * qB ^ 2 = 1 * 1 * bW ^ 3 * 1 * qB ^ 2 := by ring
      _ ≤ U := Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul hK_pos (by omega)))
            (Nat.one_le_pow 3 bbP (by omega)))
          (Nat.pow_le_pow_right hqB1 (by decide : 2 ≤ 3))
  have hnat_ub : randomizedDDFProg.body.bitCost F (Computability.kuMcCost ε) ((w, R), allCoins) ≤
      11500000000000 * dw * K_dw * (rLen + bP + 1) * bW ^ 11 * bbP ^ 3 * qB ^ 3 := by
    have hV : H_ku + (rLen + bP + 1) * bW ^ 3 * bbP ^ 2 + bW ^ 3 * qB ^ 2 ≤ 14323 * U := by
      linarith only [hH_U, ht2_U, ht3_U]
    calc _ ≤ 800000000 * dw * bW ^ 8 * (14323 * U) :=
          hmain.trans (Nat.mul_le_mul_left _ hV)
      _ = 11458400000000 * dw * K_dw * (rLen + bP + 1) * bW ^ 11 * bbP ^ 3 * qB ^ 3 := by
          dsimp only [U]; ring
      _ ≤ 11500000000000 * dw * K_dw * (rLen + bP + 1) * bW ^ 11 * bbP ^ 3 * qB ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (by norm_num))))))
  have hcast : (randomizedDDFProg.body.bitCost F (Computability.kuMcCost ε)
      ((w, R), allCoins) : ℝ) ≤
      11500000000000 * (dw : ℝ) * (K_dw : ℝ) * ((rLen + bP + 1 : ℕ) : ℝ) *
        (bW : ℝ) ^ 11 * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3 :=
    (Nat.cast_le.mpr hnat_ub).trans_eq (by push_cast; ring)
  refine hcast.trans ?_
  set Z : ℝ := (dw : ℝ) * (dw : ℝ) ^ ε * ((rLen + bP + 1 : ℕ) : ℝ) *
    (bW : ℝ) ^ 11 * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3
  have hZ_nn : 0 ≤ Z := by dsimp only [Z]; positivity
  calc 11500000000000 * (dw : ℝ) * (K_dw : ℝ) * ((rLen + bP + 1 : ℕ) : ℝ) *
        (bW : ℝ) ^ 11 * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3
      ≤ 11500000000000 * (dw : ℝ) * (2 * (dw : ℝ) ^ ε) * ((rLen + bP + 1 : ℕ) : ℝ) *
          (bW : ℝ) ^ 11 * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3 := by gcongr
    _ = 23000000000000 * Z := by dsimp only [Z]; ring
    _ ≤ 24000000000000 * Z := mul_le_mul_of_nonneg_right (by norm_num) hZ_nn
    _ = 24000000000000 * (dw : ℝ) * (dw : ℝ) ^ ε * ((rLen + bP + 1 : ℕ) : ℝ) *
          (bW : ℝ) ^ 11 * (bbP : ℝ) ^ 3 * (qB : ℝ) ^ 3 := by dsimp only [Z]; ring

end RandomizedDDFTheorem

end Papers.arxiv_2511_10851
