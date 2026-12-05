module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
public import Papers.arxiv_2502_00680.DiophantineTMDefs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of the Diophantine Multi-Tape Turing Machine Encoding

This module proves soundness (`tmDiophSet_sound`) of the Jones–Matiyasevich base-`2^B` Diophantine
witness system `tmDiophSet` defined in `DiophantineTMDefs`: any satisfying witness vector yields a
bitstring `w` encoded by `v₀ 0` on which `tm` halts.

## Main results

* `Papers.arxiv_2502_00680.tmDiophSet_sound`
-/

public section

namespace Papers.arxiv_2502_00680

open Dioph Turing Turing.MultiTapeTM
open scoped Dioph

/-- Soundness: any witness `x` satisfying `Sum.elim v₀ x ∈ tmDiophSet tm` yields a bitstring `w`
encoded by `v₀ 0` on which `tm` halts. -/
theorem tmDiophSet_sound {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (v₀ : Fin 1 → ℕ) (x : TMWitness k State → ℕ)
    (hx : Sum.elim v₀ x ∈ tmDiophSet tm) :
    ∃ w : List Bool, wordToNat w = v₀ 0 ∧ tm.Halts w := by
  classical
  replace hx := (sum_elim_mem_tmDiophSet_iff tm v₀ x).mp hx
  dsimp only at hx
  let Key := State × Option Bool × (Fin k → Option Bool)
  let K : ℕ := Fintype.card Key
  set N := v₀ 0
  set L := x .lenL
  set T := x .stepsT
  set B := 2 * T + L + K + 8
  set S := T + 3
  let M := 2 ^ B
  rcases hx with ⟨⟨⟨hlo, hhi⟩, hT1⟩, ⟨hE_le, hE_sum, hNextHalt, hStateEq⟩,
    ⟨⟨hinSplit, hinPrevLe, hinLastLe, hinHalf⟩,
     ⟨hinReadSum, hinReadAll, hinReadF, hinReadT, hinReadN⟩,
     ⟨hinMvSum, hLM_h, hLC_h, hS_h, hRM_h, hRC_h, hLC_g, hLM_g, hRC_g, hRM_g,
      hLM_k, hLC_k, hS_k, hRM_k, hRC_k, hinUpd⟩⟩,
    hwork⟩
  have hBpos : 0 < B := by omega
  have hB2 : 2 ≤ B := by omega
  have hMgt1 : 1 < M := Nat.one_lt_two_pow (by omega)
  have hKB : K < M := lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  set w := natToWord L N
  have hw_len : w.length = L := List.length_ofFn
  have hw_enc : wordToNat w = N := wordToNat_natToWord hlo hhi
  -- Step 1: Unique transition key `κOf t` fired at each step `t < T`.
  have hE01 (κ : Key) (t : ℕ) :
      digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) = 0 ∨
        (t < T ∧ digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) = 1) := by
    have hle := le_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp
      (hE_le κ (Finset.mem_univ κ)) t)
    rw [digitAt_geomSum hBpos t] at hle
    split_ifs at hle with ht <;> omega
  have hE_nc (s : Finset Key) (t : ℕ) :
      ∑ κ ∈ s, digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) < M := by
    have h1 : ∑ κ ∈ s, digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) ≤ ∑ _κ ∈ s, 1 :=
      Finset.sum_le_sum fun κ _ => by rcases hE01 κ t with h0 | ⟨_, h1⟩ <;> omega
    have h2 : ∑ _κ ∈ s, 1 = s.card := by simp
    have h3 : s.card ≤ K := Finset.card_le_univ s
    omega
  have hsum_all (t : ℕ) :
      ∑ κ ∈ (Finset.univ : Finset Key), digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) =
        if t < T then 1 else 0 := by
    rw [← digitAt_sum_of_noCarry Finset.univ
      (fun κ : Key => x (.keyMask κ.1 κ.2.1 κ.2.2)) (fun j _ => hE_nc _ j)]
    have heq := congrArg (digitAt B t) hE_sum
    exact heq.trans (digitAt_geomSum hBpos t)
  have huniq : ∀ t, t < T → ∃! κ : Key, digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) = 1 := by
    intro t ht
    have hs1 := hsum_all t; rw [ite_eq_left ht] at hs1
    have hex : ∃ κ ∈ (Finset.univ : Finset Key),
        digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) = 1 := by
      by_contra hall; push Not at hall
      have hzero : ∑ κ ∈ (Finset.univ : Finset Key),
          digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) = 0 :=
        Finset.sum_eq_zero fun κ hκ => by
          rcases hE01 κ t with h0 | ⟨_, h1⟩
          · exact h0
          · exact absurd h1 (hall κ hκ)
      omega
    obtain ⟨κ₀, _, hκ₀⟩ := hex
    refine ⟨κ₀, hκ₀, fun κ hκ => ?_⟩
    by_contra hne
    have hsum2 := Finset.sum_le_sum_of_subset
      (f := fun κ' => digitAt B t (x (.keyMask κ'.1 κ'.2.1 κ'.2.2)))
      (Finset.subset_univ ({κ₀, κ} : Finset Key))
    rw [Finset.sum_pair (Ne.symm hne)] at hsum2; omega
  let κOf (t : ℕ) (ht : t < T) : Key := (huniq t ht).choose
  have hκOf_one {t : ℕ} (ht : t < T) :
      digitAt B t (x (.keyMask (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2)) = 1 :=
    (huniq t ht).choose_spec.1
  have hκOf_eq {t : ℕ} (ht : t < T) {κ : Key}
      (h : digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) = 1) :
      κ = κOf t ht := (huniq t ht).choose_spec.2 κ h
  have hsumE_dig (P : Key → Prop) (t : ℕ) :
      digitAt B t (∑ κ ∈ Finset.univ.filter P, x (.keyMask κ.1 κ.2.1 κ.2.2)) =
        if ht : t < T then (if P (κOf t ht) then 1 else 0) else 0 := by
    rw [digitAt_sum_of_noCarry _ _ (fun j _ => hE_nc _ j)]
    by_cases ht : t < T
    · rw [dite_eq_left ht]
      by_cases hP : P (κOf t ht)
      · rw [ite_eq_left hP]
        have hmem : κOf t ht ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
        rw [← Finset.add_sum_erase _ _ hmem, hκOf_one ht]
        have hrest : ∑ κ ∈ (Finset.univ.filter P).erase (κOf t ht),
            digitAt B t (x (.keyMask κ.1 κ.2.1 κ.2.2)) = 0 :=
          Finset.sum_eq_zero fun κ hκ => by
            rcases hE01 κ t with h0 | ⟨_, h1⟩
            · exact h0
            · exact absurd (hκOf_eq ht h1) (Finset.mem_erase.mp hκ).1
        omega
      · rw [ite_eq_right hP]
        refine Finset.sum_eq_zero fun κ hκ => ?_
        rcases hE01 κ t with h0 | ⟨_, h1⟩
        · exact h0
        · have heq := hκOf_eq ht h1; subst heq; exact absurd (Finset.mem_filter.mp hκ).2 hP
    · rw [dite_eq_right ht]
      refine Finset.sum_eq_zero fun κ _ => ?_
      rcases hE01 κ t with h0 | ⟨h1, _⟩
      · exact h0
      · exact absurd h1 ht
  have hmaskE_dig (P : Key → Prop) {t : ℕ} (ht : t < T) :
      digitAt B t ((∑ κ ∈ Finset.univ.filter P, x (.keyMask κ.1 κ.2.1 κ.2.2)) * (2 ^ B - 1)) =
        if P (κOf t ht) then 2 ^ B - 1 else 0 := by
    have h01 : ∀ j, digitAt B j (∑ κ ∈ Finset.univ.filter P, x (.keyMask κ.1 κ.2.1 κ.2.2)) = 0 ∨
        digitAt B j (∑ κ ∈ Finset.univ.filter P, x (.keyMask κ.1 κ.2.1 κ.2.2)) = 1 := fun j => by
      rw [hsumE_dig P j]; split_ifs <;> simp
    rw [digitAt_mul_mask hBpos h01 t, hsumE_dig P t, dite_eq_left ht]
    by_cases hP : P (κOf t ht) <;> simp [hP]
  have hkey_of_mask {P : Key → Prop} {X : ℕ} {t : ℕ} (ht : t < T)
      (hmask : BitLe X ((∑ κ ∈ Finset.univ.filter P, x (.keyMask κ.1 κ.2.1 κ.2.2)) * (2 ^ B - 1)))
      (hpos : 0 < digitAt B t X) : P (κOf t ht) := by
    have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp hmask t
    rw [hmaskE_dig P ht] at h1
    exact bitLe_mask_pos h1 hpos
  have hhalt_iff {t : ℕ} (ht : t < T) :
      (tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).state = none ↔ t = T - 1 := by
    have hd := congrArg (digitAt B t) hNextHalt
    rw [hsumE_dig _ t, dite_eq_left ht, digitAt_pow_base hBpos t] at hd
    split_ifs at hd with h1 h2 h2 <;> simp_all
  have hq0 : (κOf 0 (by omega)).1 = tm.q₀ := by
    have hd := congrArg (digitAt B 0) (hStateEq tm.q₀ (Finset.mem_univ _))
    rw [hsumE_dig _ 0, dite_eq_left (by omega)] at hd
    simp only [↓reduceIte] at hd
    rw [digitAt_const_add_shift hMgt1 0, ite_eq_left rfl] at hd
    by_cases hq : (κOf 0 (by omega)).1 = tm.q₀
    · exact hq
    · simp [hq] at hd
  have hq_succ {t : ℕ} (ht1 : t + 1 < T) :
      (tm.tr (κOf t (by omega)).1 (κOf t (by omega)).2.1 (κOf t (by omega)).2.2).state =
        some (κOf (t + 1) ht1).1 := by
    set q := (κOf (t + 1) ht1).1
    have hd := congrArg (digitAt B (t + 1)) (hStateEq q (Finset.mem_univ _))
    rw [hsumE_dig _ (t + 1), dite_eq_left ht1, ite_eq_left rfl] at hd
    have hcq : (if q = tm.q₀ then 1 else 0) < 2 ^ B := by split_ifs <;> omega
    rw [digitAt_const_add_shift hcq (t + 1), ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel,
      hsumE_dig _ t, dite_eq_left (by omega)] at hd
    by_cases hst :
        (tm.tr (κOf t (by omega)).1 (κOf t (by omega)).2.1 (κOf t (by omega)).2.2).state =
        some q
    · exact hst
    · simp [hst] at hd
  have hin_split := digitAt_of_split hBpos hinSplit hinPrevLe hinLastLe
  have hin_mul2 := digitAt_two_mul_of_bitLe_uhalf hB2 hinHalf
  have hinpM := inpMask_props hlo hhi (by omega : L + 2 < B)
  have hwork_split (r : Fin k) :=
    digitAt_of_split hBpos (hwork r (Finset.mem_univ r)).1.1
      (hwork r (Finset.mem_univ r)).1.2.1 (hwork r (Finset.mem_univ r)).1.2.2.1
  have hwork_mul2 (r : Fin k) :=
    digitAt_two_mul_of_bitLe_uhalf hB2 (hwork r (Finset.mem_univ r)).1.2.2.2
  have hcell_split (r : Fin k) (b : Bool) :=
    digitAt_of_split hBpos
      ((hwork r (Finset.mem_univ r)).2.1 b (Finset.mem_univ b)).1
      ((hwork r (Finset.mem_univ r)).2.1 b (Finset.mem_univ b)).2.1
      ((hwork r (Finset.mem_univ r)).2.1 b (Finset.mem_univ b)).2.2
  -- Step 2: Strong induction on `t ≤ T`.
  let Inv (t : ℕ) : Prop :=
    let c := tm.runFrom (tm.initCfg w) t
    digitAt B t (x .inHead) = 2 ^ c.inputPos.val ∧
    (∀ r : Fin k,
      digitAt B t (x (.workHead r)) = 2 ^ ((S : ℤ) + c.workTapePos r).toNat ∧
      ∀ (b : Bool) (j : ℕ), j < B →
        (digitAt B t (x (.workCell r b))).testBit j =
          decide (c.workTapes r ((j : ℤ) - (S : ℤ)) = some b)) ∧
    (∀ ht : t < T, c.state = some (κOf t ht).1) ∧
    (t = T → c.state = none)
  have hInv : ∀ t, t ≤ T → ∀ t' ≤ t, Inv t' := by
    intro t
    induction t with
    | zero =>
      intro _ t' ht'
      have ht0 : t' = 0 := by omega
      subst ht0
      dsimp only [Inv]
      have hinit : tm.runFrom (tm.initCfg w) 0 = tm.initCfg w := rfl
      rw [hinit]
      have h4lt : 4 < M := lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h2S : 2 * 2 ^ S < M := by
        rw [← pow_succ']; exact Nat.pow_lt_pow_right (by decide) (by omega)
      refine ⟨?_, fun r => ⟨?_, ?_⟩, fun _ => ?_, fun h => by omega⟩
      · have hd := congrArg (digitAt B 0) hinUpd
        rw [hin_mul2.2 0] at hd
        change 2 * digitAt B 0 (x .inHead) = digitAt B 0 (4 + 2 ^ B * _) at hd
        rw [digitAt_const_add_shift h4lt 0, ite_eq_left rfl] at hd
        change digitAt B 0 (x .inHead) = 2 ^ (1 : Fin (w.length + 2)).val
        have : (1 : Fin (w.length + 2)).val = 1 :=
          Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos _))
        rw [this]; omega
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hwhUpd⟩ := hwork r (Finset.mem_univ r)
        have hd := congrArg (digitAt B 0) hwhUpd
        rw [(hwork_mul2 r).2 0] at hd
        change 2 * digitAt B 0 (x (.workHead r)) = digitAt B 0 (2 * 2 ^ S + 2 ^ B * _) at hd
        rw [digitAt_const_add_shift h2S 0, ite_eq_left rfl] at hd
        change digitAt B 0 (x (.workHead r)) = 2 ^ ((S : ℤ) + 0).toNat
        simp only [add_zero, Int.toNat_natCast]; omega
      · intro b j _
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hcellF, hcellT, _, _, _⟩ :=
          hwork r (Finset.mem_univ r)
        have hcell0 : digitAt B 0 (x (.workCell r b)) = 0 := by
          cases b
          · have hd := congrArg (digitAt B 0) hcellF
            change digitAt B 0 (x (.workCell r false)) = digitAt B 0 (2 ^ B * _) at hd
            rwa [digitAt_mul_two_pow, ite_eq_left rfl] at hd
          · have hd := congrArg (digitAt B 0) hcellT
            change digitAt B 0 (x (.workCell r true)) = digitAt B 0 (2 ^ B * _) at hd
            rwa [digitAt_mul_two_pow, ite_eq_left rfl] at hd
        rw [hcell0]; simp [MultiTapeNTM.initCfg]
      · change some tm.q₀ = some (κOf 0 (by omega)).1; rw [hq0]
    | succ t ih =>
      intro ht1 t' ht'
      rcases Nat.lt_or_eq_of_le ht' with hlt | rfl
      · exact ih (by omega) t' (Nat.le_of_lt_succ hlt)
      · have ht : t < T := by omega
        have hprev := ih (by omega)
        have ht_inv := hprev t le_rfl
        set c := tm.runFrom (tm.initCfg w) t
        have hst_t : c.state = some (κOf t ht).1 := ht_inv.2.2.1 ht
        have hin_prev_eq : ∀ j ≤ t,
            digitAt B j (x .inHeadPrev) =
              2 ^ (tm.runFrom (tm.initCfg w) j).inputPos.val := fun j hj => by
          rw [(hin_split.1 j (by omega)).1, (hprev j hj).1]
        have h8in : 8 * 2 ^ (L + 1) < M := by
          have : 8 * 2 ^ (L + 1) = 2 ^ (L + 4) := by
            have : 8 = 2 ^ 3 := rfl; rw [this, ← pow_add]; congr 1; omega
          rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        have h8w : 8 * 2 ^ (2 * T + 3) < M := by
          have : 8 * 2 ^ (2 * T + 3) = 2 ^ (2 * T + 6) := by
            have : 8 = 2 ^ 3 := rfl; rw [this, ← pow_add]; congr 1; omega
          rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        have hin_le_bound (idx : TMWitness k State) (hbl : BitLe (x idx) (x .inHeadPrev))
            (j : ℕ) (hj : j ≤ t) : digitAt B j (x idx) ≤ 2 ^ (L + 1) := by
          have h1 := le_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hbl j)
          rw [hin_prev_eq j hj] at h1
          have h2 : (tm.runFrom (tm.initCfg w) j).inputPos.val ≤ L + 1 := by
            have := (tm.runFrom (tm.initCfg w) j).inputPos.isLt; omega
          exact h1.trans (Nat.pow_le_pow_right (by decide) h2)
        -- (A) Identify `(κOf t ht).2.1 = c.inputSymbol`.
        have hin_sym_eq : (κOf t ht).2.1 = c.inputSymbol := by
          have hread_sum :
              digitAt B t (x (.inRead none)) + digitAt B t (x (.inRead (some false))) +
                digitAt B t (x (.inRead (some true))) = 2 ^ c.inputPos.val := by
            have h1 := congrArg (digitAt B t) hinReadSum
            rw [hin_prev_eq t le_rfl] at h1
            rw [digitAt_add3 (fun j hj => by
              have := hin_le_bound (.inRead none) (hinReadAll none (Finset.mem_univ _)).1 j hj
              have := hin_le_bound (.inRead (some false))
                (hinReadAll (some false) (Finset.mem_univ _)).1 j hj
              have := hin_le_bound (.inRead (some true))
                (hinReadAll (some true) (Finset.mem_univ _)).1 j hj
              omega)] at h1
            exact h1.symm
          have hread_le (s : Option Bool) :
              BitLe (digitAt B t (x (.inRead s))) (2 ^ c.inputPos.val) := by
            have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp
              (hinReadAll s (Finset.mem_univ s)).1 t
            rwa [hin_prev_eq t le_rfl] at h1
          have hInp0_dig (j : ℕ) :
              digitAt B j (((2 ^ B) ^ T - 1) / (2 ^ B - 1) *
                (2 * (2 ^ L - 1) - 2 * (N - 2 ^ L))) =
                  if j < T then 2 * (2 ^ L - 1) - 2 * (N - 2 ^ L) else 0 :=
            digitAt_mul_geom hBpos hinpM.2.1 j
          have hInp1_dig (j : ℕ) :
              digitAt B j (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (N - 2 ^ L))) =
                if j < T then 2 * (N - 2 ^ L) else 0 :=
            digitAt_mul_geom hBpos hinpM.1 j
          have hInpSum_le : BitLe
              (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (2 ^ L - 1) - 2 * (N - 2 ^ L)) +
                ((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (N - 2 ^ L)))
              ((2 ^ B) ^ T - 1) := by
            rw [bitLe_iff_forall_digitAt hBpos]
            intro j
            have hnc : ∀ i ≤ j,
                digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) *
                  (2 * (2 ^ L - 1) - 2 * (N - 2 ^ L))) +
                digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (N - 2 ^ L))) < M := by
              intro i _; rw [hInp0_dig i, hInp1_dig i]
              have h1 := le_of_bitLe hinpM.2.2.2.1; split_ifs <;> omega
            rw [(mod_and_digitAt_add_of_noCarry hnc).2, hInp0_dig j, hInp1_dig j,
              digitAt_two_pow_sub_one_mul hBpos]
            split_ifs
            · exact hinpM.2.2.2.1
            · exact bitLe_zero_left _
          rcases one_hot_three_partition (hread_le none) (hread_le (some false))
            (hread_le (some true)) hread_sum with ⟨hN, _, _⟩ | ⟨_, hF, _⟩ | ⟨_, _, hT'⟩
          · have hκ : (κOf t ht).2.1 = none := hkey_of_mask ht
              (hinReadAll none (Finset.mem_univ _)).2 (by rw [hN]; exact pow_pos (by decide) _)
            have hbit := (bitLe_iff_forall_digitAt hBpos _ _).mp hinReadN t
            rw [hN, digitAt_sub_of_bitLe hBpos hInpSum_le t] at hbit
            have hnc : ∀ i ≤ t,
                digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) *
                  (2 * (2 ^ L - 1) - 2 * (N - 2 ^ L))) +
                digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (N - 2 ^ L))) < M := by
              intro i _; rw [hInp0_dig i, hInp1_dig i]
              have h1 := le_of_bitLe hinpM.2.2.2.1; split_ifs <;> omega
            rw [(mod_and_digitAt_add_of_noCarry hnc).2, hInp0_dig t, hInp1_dig t,
              ite_eq_left ht, ite_eq_left ht, hinpM.2.2.1] at hbit
            have hUdig : digitAt B t ((2 ^ B) ^ T - 1) = 2 ^ B - 1 := by
              rw [digitAt_two_pow_sub_one_mul hBpos, ite_eq_left ht]
            rw [hUdig] at hbit
            have hsub := hbit c.inputPos.val (by simp)
            have h2L : BitLe (2 * (2 ^ L - 1)) (2 ^ B - 1) := hinpM.2.2.1 ▸ hinpM.2.2.2.1
            rw [testBit_sub_of_bitLe h2L, Nat.testBit_two_pow_sub_one] at hsub
            have hnot : (2 * (2 ^ L - 1)).testBit c.inputPos.val = false := by
              cases hb : (2 * (2 ^ L - 1)).testBit c.inputPos.val
              · rfl
              · simp [hb] at hsub
            have hbdry : c.inputPos.val = 0 ∨ c.inputPos.val = w.length + 1 := by
              by_contra hnb; push Not at hnb
              obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hnb.1
              have hb1 : (2 * (2 ^ L - 1)).testBit c.inputPos.val = true := by
                rw [hp', Nat.testBit_succ, Nat.mul_div_right _ (by decide),
                  Nat.testBit_two_pow_sub_one]
                have := c.inputPos.isLt; simp; omega
              rw [hb1] at hnot; simp at hnot
            rw [hκ, inputSymbol_eq_none_of_boundary hbdry]
          · have hκ : (κOf t ht).2.1 = some false := hkey_of_mask ht
              (hinReadAll (some false) (Finset.mem_univ _)).2
                (by rw [hF]; exact pow_pos (by decide) _)
            have hbit := (bitLe_iff_forall_digitAt hBpos _ _).mp hinReadF t
            rw [hF, hInp0_dig t, ite_eq_left ht] at hbit
            have hb := hbit c.inputPos.val (by simp)
            rw [hinpM.2.2.2.2.2 c.inputPos.val] at hb
            split_ifs at hb with hrng
            have hwf : w[c.inputPos.val - 1]'(by omega) = false := by
              cases hw : w[c.inputPos.val - 1]'(by omega)
              · rfl
              · change (!w[c.inputPos.val - 1]'(by omega)) = true at hb; simp [hw] at hb
            have hins := inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) (by omega)
            rw [hκ, hins, hwf]
          · have hκ : (κOf t ht).2.1 = some true := hkey_of_mask ht
              (hinReadAll (some true) (Finset.mem_univ _)).2
                (by rw [hT']; exact pow_pos (by decide) _)
            have hbit := (bitLe_iff_forall_digitAt hBpos _ _).mp hinReadT t
            rw [hT', hInp1_dig t, ite_eq_left ht] at hbit
            have hb := hbit c.inputPos.val (by simp)
            rw [hinpM.2.2.2.2.1 c.inputPos.val] at hb
            split_ifs at hb with hrng
            have hins := inputSymbolInner (cfg := c) (c.inputPos.val - 1) (by omega) (by omega)
            rw [hκ, hins, hb]
        -- (B) Identify `(κOf t ht).2.2 r = c.workTapeSymbols r` for every work tape `r`.
        have hwork_sym_eq (r : Fin k) : (κOf t ht).2.2 r = c.workTapeSymbols r := by
          obtain ⟨_, hCellSplit, hCellDisj, hWReadSum, hWReadAll, hWReadF, hWReadT, hWReadN,
            _, _, _, _, _, _, _⟩ := hwork r (Finset.mem_univ r)
          set pr := ((S : ℤ) + c.workTapePos r).toNat
          have hpr_bd : 3 ≤ pr ∧ pr ≤ 2 * T + 3 := by
            have hb := (workTape_bounds tm w t r).1
            dsimp only [pr, S, c] at *; omega
          have hw_prev_eq : ∀ j ≤ t,
              digitAt B j (x (.workHeadPrev r)) =
                2 ^ ((S : ℤ) + (tm.runFrom (tm.initCfg w) j).workTapePos r).toNat := fun j hj => by
            rw [((hwork_split r).1 j (by omega)).1, ((hprev j hj).2.1 r).1]
          have hw_le_bd (idx : TMWitness k State) (hbl : BitLe (x idx) (x (.workHeadPrev r)))
              (j : ℕ) (hj : j ≤ t) : digitAt B j (x idx) ≤ 2 ^ (2 * T + 3) := by
            have h1 := le_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hbl j)
            rw [hw_prev_eq j hj] at h1
            have hb := (workTape_bounds tm w j r).1
            exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
          have hread_sum :
              digitAt B t (x (.workRead r none)) + digitAt B t (x (.workRead r (some false))) +
                digitAt B t (x (.workRead r (some true))) = 2 ^ pr := by
            have h1 := congrArg (digitAt B t) hWReadSum
            rw [hw_prev_eq t le_rfl] at h1
            rw [digitAt_add3 (fun j hj => by
              have := hw_le_bd (.workRead r none) (hWReadAll none (Finset.mem_univ _)).1 j hj
              have := hw_le_bd (.workRead r (some false))
                (hWReadAll (some false) (Finset.mem_univ _)).1 j hj
              have := hw_le_bd (.workRead r (some true))
                (hWReadAll (some true) (Finset.mem_univ _)).1 j hj
              omega)] at h1
            exact h1.symm
          have hread_le (s : Option Bool) :
              BitLe (digitAt B t (x (.workRead r s))) (2 ^ pr) := by
            have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp
              (hWReadAll s (Finset.mem_univ s)).1 t
            rwa [hw_prev_eq t le_rfl] at h1
          have hcell_test (b : Bool) :
              (digitAt B t (x (.workCellPrev r b))).testBit pr =
                decide (c.workTapeSymbols r = some b) := by
            rw [((hcell_split r b).1 t ht).1, (ht_inv.2.1 r).2 b pr (by omega)]
            have hz : (pr : ℤ) - (S : ℤ) = c.workTapePos r := by
              have hb := (workTape_bounds tm w t r).1; dsimp [pr]; omega
            rw [hz]; rfl
          have hsub_disj := (bitLe_sub_iff (hCellSplit true (Finset.mem_univ _)).2.1).mp hCellDisj
          have hcell_sum_le : BitLe (x (.workCellPrev r false) + x (.workCellPrev r true))
              ((2 ^ B) ^ T - 1) := fun i hi => by
            rw [testBit_add_of_disjoint hsub_disj.2] at hi
            rcases Bool.or_eq_true_iff.mp hi with h1 | h1
            · exact hsub_disj.1 i h1
            · exact (hCellSplit true (Finset.mem_univ _)).2.1 i h1
          rcases one_hot_three_partition (hread_le none) (hread_le (some false))
            (hread_le (some true)) hread_sum with ⟨hN, _, _⟩ | ⟨_, hF, _⟩ | ⟨_, _, hT'⟩
          · have hκ : (κOf t ht).2.2 r = none := hkey_of_mask ht
              (hWReadAll none (Finset.mem_univ _)).2 (by rw [hN]; exact pow_pos (by decide) _)
            have hbit := (bitLe_iff_forall_digitAt hBpos _ _).mp hWReadN t
            rw [hN, digitAt_sub_of_bitLe hBpos hcell_sum_le t] at hbit
            have hbit_sum : (digitAt B t (x (.workCellPrev r false) +
                x (.workCellPrev r true))).testBit pr =
                ((digitAt B t (x (.workCellPrev r false))).testBit pr ||
                  (digitAt B t (x (.workCellPrev r true))).testBit pr) := by
              rw [testBit_digitAt, ite_eq_left (by omega), testBit_add_of_disjoint hsub_disj.2,
                testBit_digitAt, testBit_digitAt, ite_eq_left (by omega), ite_eq_left (by omega)]
            have hsub := hbit pr (by simp)
            rw [testBit_sub_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hcell_sum_le t),
              hbit_sum, hcell_test false, hcell_test true] at hsub
            cases hsym : c.workTapeSymbols r with
            | none => exact hκ
            | some b => cases b <;> simp [hsym] at hsub
          · have hκ : (κOf t ht).2.2 r = some false := hkey_of_mask ht
              (hWReadAll (some false) (Finset.mem_univ _)).2
                (by rw [hF]; exact pow_pos (by decide) _)
            have hbit := (bitLe_iff_forall_digitAt hBpos _ _).mp hWReadF t
            rw [hF] at hbit
            have hb := hbit pr (by simp)
            rw [hcell_test false, decide_eq_true_eq] at hb
            rw [hκ, hb]
          · have hκ : (κOf t ht).2.2 r = some true := hkey_of_mask ht
              (hWReadAll (some true) (Finset.mem_univ _)).2
                (by rw [hT']; exact pow_pos (by decide) _)
            have hbit := (bitLe_iff_forall_digitAt hBpos _ _).mp hWReadT t
            rw [hT'] at hbit
            have hb := hbit pr (by simp)
            rw [hcell_test true, decide_eq_true_eq] at hb
            rw [hκ, hb]
        -- (C) The executed transition is `tm.tr (κOf t ht)`.
        have htr_eq : tm.tr (κOf t ht).1 c.inputSymbol c.workTapeSymbols =
            tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2 := by
          congr 1
          · exact hin_sym_eq.symm
          · funext r; exact (hwork_sym_eq r).symm
        have hstep_eq : tm.runFrom (tm.initCfg w) (t + 1) =
            (tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).apply c := by
          rw [runFrom_succ, MultiTapeTM.step_of_state hst_t, htr_eq]
        dsimp only [Inv]
        rw [hstep_eq]
        refine ⟨?_, fun r => ⟨?_, ?_⟩, fun ht1' => ?_, fun htT => ?_⟩
        · -- Next input head position.
          have hmv_sum :
              digitAt B t (x .inMoveLMove) + digitAt B t (x .inMoveLClamp) +
                digitAt B t (x .inMoveS) + digitAt B t (x .inMoveRMove) +
                digitAt B t (x .inMoveRClamp) = 2 ^ c.inputPos.val := by
            have h1 := congrArg (digitAt B t) hinMvSum
            rw [hin_prev_eq t le_rfl] at h1
            rw [digitAt_add5 (fun j hj => by
              have := hin_le_bound .inMoveLMove hLM_h j hj
              have := hin_le_bound .inMoveLClamp hLC_h j hj
              have := hin_le_bound .inMoveS hS_h j hj
              have := hin_le_bound .inMoveRMove hRM_h j hj
              have := hin_le_bound .inMoveRClamp hRC_h j hj
              omega)] at h1
            exact h1.symm
          have hmv_le (idx : TMWitness k State) (hbl : BitLe (x idx) (x .inHeadPrev)) :
              BitLe (digitAt B t (x idx)) (2 ^ c.inputPos.val) := by
            have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp hbl t
            rwa [hin_prev_eq t le_rfl] at h1
          have hmid_eq : ∀ j ≤ t,
              digitAt B j (x .inMoveLClamp + x .inMoveS + x .inMoveRClamp) =
                digitAt B j (x .inMoveLClamp) + digitAt B j (x .inMoveS) +
                  digitAt B j (x .inMoveRClamp) := fun j hj =>
            digitAt_add3 fun i hi => by
              have := hin_le_bound .inMoveLClamp hLC_h i (hi.trans hj)
              have := hin_le_bound .inMoveS hS_h i (hi.trans hj)
              have := hin_le_bound .inMoveRClamp hRC_h i (hi.trans hj)
              omega
          have hnext_eq : 2 * digitAt B (t + 1) (x .inHead) =
              digitAt B t (x .inMoveLMove) +
                2 * (digitAt B t (x .inMoveLClamp) + digitAt B t (x .inMoveS) +
                  digitAt B t (x .inMoveRClamp)) + 4 * digitAt B t (x .inMoveRMove) := by
            have hd := congrArg (digitAt B (t + 1)) hinUpd
            rw [hin_mul2.2 (t + 1)] at hd
            have h4lt : 4 < M := lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
              (Nat.pow_le_pow_right (by decide) (by omega))
            change 2 * digitAt B (t + 1) (x .inHead) = digitAt B (t + 1) (4 + 2 ^ B * _) at hd
            rw [digitAt_const_add_shift h4lt (t + 1), ite_eq_right (Nat.succ_ne_zero t),
              Nat.add_sub_cancel] at hd
            rw [digitAt_linComb3
              (fun j hj => by have := hin_le_bound .inMoveLMove hLM_h j hj; omega)
              (fun j hj => by
                rw [hmid_eq j hj]
                have := hin_le_bound .inMoveLClamp hLC_h j hj
                have := hin_le_bound .inMoveS hS_h j hj
                have := hin_le_bound .inMoveRClamp hRC_h j hj
                have h32 : 24 * 2 ^ (L + 1) < M := by
                  have : 32 * 2 ^ (L + 1) = 2 ^ (L + 6) := by
                    have : 32 = 2 ^ 5 := rfl; rw [this, ← pow_add]; congr 1; omega
                  have hltM : 2 ^ (L + 6) < M := Nat.pow_lt_pow_right (by decide) (by omega)
                  omega
                omega)
              (fun j hj => by have := hin_le_bound .inMoveRMove hRM_h j hj; omega),
              hmid_eq t le_rfl] at hd
            exact hd
          have hG_le_U : BitLe (((2 ^ B) ^ T - 1) / (2 ^ B - 1)) ((2 ^ B) ^ T - 1) := by
            rw [bitLe_iff_forall_digitAt hBpos]
            intro j
            rw [digitAt_geomSum hBpos, digitAt_two_pow_sub_one_mul hBpos]
            split_ifs
            · intro i hi
              have hi0 : i = 0 := by
                rw [← Nat.pow_zero 2, Nat.testBit_two_pow] at hi
                exact (of_decide_eq_true hi).symm
              subst hi0; rw [Nat.testBit_two_pow_sub_one]; simp [hBpos]
            · exact bitLe_zero_left _
          have h2Lp1 : 2 ^ (L + 1) < M := Nat.pow_lt_pow_right (by decide) (by omega)
          have hGR_le_U : BitLe (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * 2 ^ (L + 1))
              ((2 ^ B) ^ T - 1) := by
            rw [bitLe_iff_forall_digitAt hBpos]
            intro j
            rw [digitAt_mul_geom hBpos h2Lp1, digitAt_two_pow_sub_one_mul hBpos]
            split_ifs
            · intro i hi; rw [Nat.testBit_two_pow] at hi
              have : L + 1 = i := by simpa using hi
              subst this; rw [Nat.testBit_two_pow_sub_one]; simp; omega
            · exact bitLe_zero_left _
          simp only [Action.apply_inputPos]
          rcases one_hot_five_partition (hmv_le .inMoveLMove hLM_h) (hmv_le .inMoveLClamp hLC_h)
            (hmv_le .inMoveS hS_h) (hmv_le .inMoveRMove hRM_h) (hmv_le .inMoveRClamp hRC_h)
            hmv_sum with ⟨hA, hB', hC, hD, hE'⟩ | ⟨hA, hB', hC, hD, hE'⟩ |
            ⟨hA, hB', hC, hD, hE'⟩ | ⟨hA, hB', hC, hD, hE'⟩ | ⟨hA, hB', hC, hD, hE'⟩
          · have hmv : (tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).inputTape = .neg :=
              hkey_of_mask ht hLM_k (by rw [hA]; exact pow_pos (by decide) _)
            have hne0 : c.inputPos ≠ 0 := by
              intro hz
              have hbl := (bitLe_iff_forall_digitAt hBpos _ _).mp hLM_g t
              rw [hA, hz, Fin.val_zero, digitAt_sub_of_bitLe hBpos hG_le_U t] at hbl
              have h0 := hbl 0 (by simp)
              change ((digitAt B t ((2 ^ B) ^ T - 1) -
                digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1)))).testBit 0 = true at h0
              rw [digitAt_two_pow_sub_one_mul hBpos, digitAt_geomSum hBpos, ite_eq_left ht,
                ite_eq_left ht] at h0
              have hbl1 : BitLe 1 (2 ^ B - 1) := fun i hi => by
                have hi0 : i = 0 := by
                  rw [← Nat.pow_zero 2, Nat.testBit_two_pow] at hi
                  exact (of_decide_eq_true hi).symm
                subst hi0; rw [Nat.testBit_two_pow_sub_one]; simp [hBpos]
              rw [testBit_sub_of_bitLe hbl1] at h0; simp at h0
            rw [hmv, moveInputPos_neg_of_ne_left c.inputPos hne0]
            rw [hA, hB', hC, hD, hE'] at hnext_eq
            have hpos : 1 ≤ c.inputPos.val := Nat.pos_of_ne_zero fun h0 => hne0 (Fin.ext h0)
            have hpow : 2 ^ c.inputPos.val = 2 * 2 ^ (c.inputPos.val - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            dsimp only; omega
          · have hmv : (tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).inputTape = .neg :=
              hkey_of_mask ht hLC_k (by rw [hB']; exact pow_pos (by decide) _)
            have heq0 : c.inputPos = 0 := by
              have hbl := (bitLe_iff_forall_digitAt hBpos _ _).mp hLC_g t
              rw [hB'] at hbl
              change BitLe (2 ^ c.inputPos.val) (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1)))
                at hbl
              rw [digitAt_geomSum hBpos, ite_eq_left ht] at hbl
              have hle := le_of_bitLe hbl
              apply Fin.ext
              by_contra hne
              simp only [Fin.val_zero] at hne
              have : 2 ^ 1 ≤ 2 ^ c.inputPos.val :=
                Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
              omega
            rw [hmv, heq0]
            change digitAt B (t + 1) (x .inHead) = 2 ^ (moveInputPos 0 (-1)).val
            rw [moveInputPos_leftBoundary, Fin.val_zero]
            rw [hA, hB', hC, hD, hE', heq0, Fin.val_zero] at hnext_eq; omega
          · have hmv : (tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).inputTape = .zero :=
              hkey_of_mask ht hS_k (by rw [hC]; exact pow_pos (by decide) _)
            rw [hmv]
            change digitAt B (t + 1) (x .inHead) = 2 ^ (moveInputPos c.inputPos 0).val
            rw [moveInputPos_zero]
            rw [hA, hB', hC, hD, hE'] at hnext_eq; omega
          · have hmv : (tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).inputTape = .pos :=
              hkey_of_mask ht hRM_k (by rw [hD]; exact pow_pos (by decide) _)
            have hneR : c.inputPos.val ≠ w.length + 1 := by
              intro hR
              have hbl := (bitLe_iff_forall_digitAt hBpos _ _).mp hRM_g t
              rw [hD, hR, hw_len, digitAt_sub_of_bitLe hBpos hGR_le_U t] at hbl
              have h0 := hbl (L + 1) (by simp)
              change ((digitAt B t ((2 ^ B) ^ T - 1) -
                digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * 2 ^ (L + 1)))).testBit (L + 1) =
                true at h0
              rw [digitAt_two_pow_sub_one_mul hBpos, digitAt_mul_geom hBpos h2Lp1, ite_eq_left ht,
                ite_eq_left ht] at h0
              have hbl1 : BitLe (2 ^ (L + 1)) (2 ^ B - 1) := fun i hi => by
                rw [Nat.testBit_two_pow] at hi
                have : L + 1 = i := by simpa using hi
                subst this; rw [Nat.testBit_two_pow_sub_one]; simp; omega
              rw [testBit_sub_of_bitLe hbl1] at h0; simp at h0
            rw [hmv, moveInputPos_pos_of_ne_right c.inputPos hneR]
            rw [hA, hB', hC, hD, hE'] at hnext_eq
            have hpow : 2 ^ (c.inputPos.val + 1) = 2 * 2 ^ c.inputPos.val := by rw [pow_succ']
            dsimp only; omega
          · have hmv : (tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).inputTape = .pos :=
              hkey_of_mask ht hRC_k (by rw [hE']; exact pow_pos (by decide) _)
            have hR : c.inputPos = ⟨w.length + 1, by omega⟩ := by
              have hbl := (bitLe_iff_forall_digitAt hBpos _ _).mp hRC_g t
              rw [hE'] at hbl
              change BitLe (2 ^ c.inputPos.val)
                (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * 2 ^ (L + 1))) at hbl
              rw [digitAt_mul_geom hBpos h2Lp1, ite_eq_left ht] at hbl
              rcases (bitLe_two_pow_iff _ _).mp hbl with h0 | heq
              · exact absurd h0 (Nat.ne_of_gt (pow_pos (by decide) _))
              · have hval : c.inputPos.val = L + 1 :=
                  Nat.pow_right_injective (by decide : 2 ≤ 2) heq
                exact Fin.ext (by simp [hval, hw_len])
            rw [hmv, hR]
            change digitAt B (t + 1) (x .inHead) = 2 ^ (moveInputPos ⟨w.length + 1, by omega⟩ 1).val
            rw [moveInputPos_rightBoundary]
            rw [hA, hB', hC, hD, hE', hR] at hnext_eq; omega
        · -- Next work head `r` position.
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hWMvSum, hWMvAll, hWHeadUpd⟩ :=
            hwork r (Finset.mem_univ r)
          set pr := ((S : ℤ) + c.workTapePos r).toNat
          have hpr_bd : 3 ≤ pr ∧ pr ≤ 2 * T + 3 := by
            have hb := (workTape_bounds tm w t r).1
            dsimp only [pr, S, c] at *; omega
          have hw_prev_eq : ∀ j ≤ t,
              digitAt B j (x (.workHeadPrev r)) =
                2 ^ ((S : ℤ) + (tm.runFrom (tm.initCfg w) j).workTapePos r).toNat := fun j hj => by
            rw [((hwork_split r).1 j (by omega)).1, ((hprev j hj).2.1 r).1]
          have hw_le_bd (m : SignType) (j : ℕ) (hj : j ≤ t) :
              digitAt B j (x (.workMove r m)) ≤ 2 ^ (2 * T + 3) := by
            have h1 := le_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp
              (hWMvAll m (Finset.mem_univ m)).1 j)
            rw [hw_prev_eq j hj] at h1
            have hb := (workTape_bounds tm w j r).1
            exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
          have hmv_sum :
              digitAt B t (x (.workMove r .neg)) + digitAt B t (x (.workMove r .zero)) +
                digitAt B t (x (.workMove r .pos)) = 2 ^ pr := by
            have h1 := congrArg (digitAt B t) hWMvSum
            rw [hw_prev_eq t le_rfl] at h1
            rw [digitAt_add3 (fun j hj => by
              have := hw_le_bd .neg j hj; have := hw_le_bd .zero j hj
              have := hw_le_bd .pos j hj; omega)] at h1
            exact h1.symm
          have hmv_le (m : SignType) : BitLe (digitAt B t (x (.workMove r m))) (2 ^ pr) := by
            have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp
              (hWMvAll m (Finset.mem_univ m)).1 t
            rwa [hw_prev_eq t le_rfl] at h1
          have h2S : 2 * 2 ^ S < M := by
            rw [← pow_succ']; exact Nat.pow_lt_pow_right (by decide) (by omega)
          have hnext_eq : 2 * digitAt B (t + 1) (x (.workHead r)) =
              digitAt B t (x (.workMove r .neg)) + 2 * digitAt B t (x (.workMove r .zero)) +
                4 * digitAt B t (x (.workMove r .pos)) := by
            have hd := congrArg (digitAt B (t + 1)) hWHeadUpd
            rw [(hwork_mul2 r).2 (t + 1)] at hd
            change 2 * digitAt B (t + 1) (x (.workHead r)) =
              digitAt B (t + 1) (2 * 2 ^ S + 2 ^ B * _) at hd
            rw [digitAt_const_add_shift h2S (t + 1), ite_eq_right (Nat.succ_ne_zero t),
              Nat.add_sub_cancel] at hd
            rw [digitAt_linComb3
              (fun j hj => by have := hw_le_bd .neg j hj; omega)
              (fun j hj => by have := hw_le_bd .zero j hj; omega)
              (fun j hj => by have := hw_le_bd .pos j hj; omega)] at hd
            exact hd
          have hpos_app :
              ((tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).apply c).workTapePos r =
              c.workTapePos r +
                ((tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).workTapes r).2 :=
            rfl
          rw [hpos_app]
          have hbd_t := (workTape_bounds tm w t r).1
          rcases one_hot_three_partition (hmv_le .neg) (hmv_le .zero) (hmv_le .pos) hmv_sum with
            ⟨hL, hZ, hR⟩ | ⟨hL, hZ, hR⟩ | ⟨hL, hZ, hR⟩
          · have hmv : ((tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).workTapes r).2 = .neg :=
              hkey_of_mask ht (hWMvAll .neg (Finset.mem_univ _)).2
                (by rw [hL]; exact pow_pos (by decide) _)
            rw [hmv]; rw [hL, hZ, hR] at hnext_eq
            have hto : ((S : ℤ) + (c.workTapePos r + SignType.neg)).toNat = pr - 1 := by
              change ((S : ℤ) + (c.workTapePos r + (-1 : ℤ))).toNat = pr - 1
              dsimp only [pr, S, c] at *; omega
            rw [hto]
            have hpow : 2 ^ pr = 2 * 2 ^ (pr - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            omega
          · have hmv : ((tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).workTapes r).2 = .zero :=
              hkey_of_mask ht (hWMvAll .zero (Finset.mem_univ _)).2
                (by rw [hZ]; exact pow_pos (by decide) _)
            rw [hmv]; rw [hL, hZ, hR] at hnext_eq
            have hto : ((S : ℤ) + (c.workTapePos r + SignType.zero)).toNat = pr := by
              change ((S : ℤ) + (c.workTapePos r + (0 : ℤ))).toNat = pr
              dsimp only [pr]; simp
            rw [hto]; omega
          · have hmv : ((tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).workTapes r).2 = .pos :=
              hkey_of_mask ht (hWMvAll .pos (Finset.mem_univ _)).2
                (by rw [hR]; exact pow_pos (by decide) _)
            rw [hmv]; rw [hL, hZ, hR] at hnext_eq
            have hto : ((S : ℤ) + (c.workTapePos r + SignType.pos)).toNat = pr + 1 := by
              change ((S : ℤ) + (c.workTapePos r + (1 : ℤ))).toNat = pr + 1
              dsimp only [pr, S, c] at *; omega
            rw [hto, pow_succ']; omega
        · -- Next work tape `r` cell contents.
          intro b j hjB
          obtain ⟨_, _, _, hWReadSum, hWReadAll, hWReadF, hWReadT, _, hWWriteSum, hWWriteAll,
            hCellF, hCellT, _, _, _⟩ := hwork r (Finset.mem_univ r)
          set pr := ((S : ℤ) + c.workTapePos r).toNat
          have hpr_bd : 3 ≤ pr ∧ pr ≤ 2 * T + 3 := by
            have hb := (workTape_bounds tm w t r).1
            dsimp only [pr, S, c] at *; omega
          have hw_prev_eq : ∀ i ≤ t,
              digitAt B i (x (.workHeadPrev r)) =
                2 ^ ((S : ℤ) + (tm.runFrom (tm.initCfg w) i).workTapePos r).toNat := fun i hi => by
            rw [((hwork_split r).1 i (by omega)).1, ((hprev i hi).2.1 r).1]
          have hw_le_bd (idx : TMWitness k State) (hbl : BitLe (x idx) (x (.workHeadPrev r)))
              (i : ℕ) (hi : i ≤ t) : digitAt B i (x idx) ≤ 2 ^ (2 * T + 3) := by
            have h1 := le_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hbl i)
            rw [hw_prev_eq i hi] at h1
            have hb := (workTape_bounds tm w i r).1
            exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
          -- Determine exact `digitAt B t (x (.workRead r (some b)))` and `workWrite r (some b)`.
          have hread_eq : digitAt B t (x (.workRead r (some b))) =
              if c.workTapeSymbols r = some b then 2 ^ pr else 0 := by
            have hsum : digitAt B t (x (.workRead r none)) +
                digitAt B t (x (.workRead r (some false))) +
                digitAt B t (x (.workRead r (some true))) = 2 ^ pr := by
              have h1 := congrArg (digitAt B t) hWReadSum
              rw [hw_prev_eq t le_rfl] at h1
              rw [digitAt_add3 (fun i hi => by
                have := hw_le_bd (.workRead r none) (hWReadAll none (Finset.mem_univ _)).1 i hi
                have := hw_le_bd (.workRead r (some false))
                  (hWReadAll (some false) (Finset.mem_univ _)).1 i hi
                have := hw_le_bd (.workRead r (some true))
                  (hWReadAll (some true) (Finset.mem_univ _)).1 i hi; omega)] at h1
              exact h1.symm
            have hle (s : Option Bool) : BitLe (digitAt B t (x (.workRead r s))) (2 ^ pr) := by
              have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp
                (hWReadAll s (Finset.mem_univ s)).1 t
              rwa [hw_prev_eq t le_rfl] at h1
            have hmask (s : Option Bool) (hpos : 0 < digitAt B t (x (.workRead r s))) :
                c.workTapeSymbols r = s := by
              have hκ : (κOf t ht).2.2 r = s :=
                hkey_of_mask ht (hWReadAll s (Finset.mem_univ s)).2 hpos
              rw [← hwork_sym_eq r, hκ]
            rcases one_hot_three_partition (hle none) (hle (some false)) (hle (some true)) hsum
              with ⟨hN, hF, hT'⟩ | ⟨hN, hF, hT'⟩ | ⟨hN, hF, hT'⟩
            · have hs := hmask none (by rw [hN]; exact pow_pos (by decide) _)
              cases b <;> simp [hs, hF, hT']
            · have hs := hmask (some false) (by rw [hF]; exact pow_pos (by decide) _)
              cases b <;> simp [hs, hF, hT']
            · have hs := hmask (some true) (by rw [hT']; exact pow_pos (by decide) _)
              cases b <;> simp [hs, hF, hT']
          have hwrite_eq : digitAt B t (x (.workWrite r (some b))) =
              if writeSym tm (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2 r = some b then 2 ^ pr
              else 0 := by
            have hsum : digitAt B t (x (.workWrite r none)) +
                digitAt B t (x (.workWrite r (some false))) +
                digitAt B t (x (.workWrite r (some true))) = 2 ^ pr := by
              have h1 := congrArg (digitAt B t) hWWriteSum
              rw [hw_prev_eq t le_rfl] at h1
              rw [digitAt_add3 (fun i hi => by
                have := hw_le_bd (.workWrite r none) (hWWriteAll none (Finset.mem_univ _)).1 i hi
                have := hw_le_bd (.workWrite r (some false))
                  (hWWriteAll (some false) (Finset.mem_univ _)).1 i hi
                have := hw_le_bd (.workWrite r (some true))
                  (hWWriteAll (some true) (Finset.mem_univ _)).1 i hi; omega)] at h1
              exact h1.symm
            have hle (s : Option Bool) : BitLe (digitAt B t (x (.workWrite r s))) (2 ^ pr) := by
              have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp
                (hWWriteAll s (Finset.mem_univ s)).1 t
              rwa [hw_prev_eq t le_rfl] at h1
            have hmask (s : Option Bool) (hpos : 0 < digitAt B t (x (.workWrite r s))) :
                writeSym tm (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2 r = s :=
              hkey_of_mask ht (hWWriteAll s (Finset.mem_univ s)).2 hpos
            rcases one_hot_three_partition (hle none) (hle (some false)) (hle (some true)) hsum
              with ⟨hN, hF, hT'⟩ | ⟨hN, hF, hT'⟩ | ⟨hN, hF, hT'⟩
            · have hs := hmask none (by rw [hN]; exact pow_pos (by decide) _)
              cases b <;> simp [hs, hF, hT']
            · have hs := hmask (some false) (by rw [hF]; exact pow_pos (by decide) _)
              cases b <;> simp [hs, hF, hT']
            · have hs := hmask (some true) (by rw [hT']; exact pow_pos (by decide) _)
              cases b <;> simp [hs, hF, hT']
          have hcell_eq : x (.workCell r b) =
              2 ^ B * (x (.workCellPrev r b) - x (.workRead r (some b)) +
                x (.workWrite r (some b))) := by
            cases b
            · exact hCellF
            · exact hCellT
          have hread_cell_le : BitLe (x (.workRead r (some b))) (x (.workCellPrev r b)) := by
            cases b
            · exact hWReadF
            · exact hWReadT
          -- Disjointness of `workCellPrev r b - workRead r (some b)` and `workWrite r (some b)`
          -- on ALL blocks `i ≤ t` (since at block `i`, `workWrite` only touches bit `p_i`, which
          -- was cleared from `workCellPrev - workRead`!).
          have hbit_update :
              (digitAt B (t + 1) (x (.workCell r b))).testBit j =
                if j = pr then
                  decide (writeSym tm (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2 r = some b)
                else (digitAt B t (x (.workCellPrev r b))).testBit j := by
            have hdig := congrArg (digitAt B (t + 1)) hcell_eq
            rw [digitAt_mul_two_pow, ite_eq_right (Nat.succ_ne_zero t), Nat.add_sub_cancel] at hdig
            have hdisj_all : ∀ i ≤ t,
                ∀ bit, ¬ ((digitAt B i (x (.workCellPrev r b) -
                  x (.workRead r (some b)))).testBit bit = true ∧
                  (digitAt B i (x (.workWrite r (some b)))).testBit bit = true) := by
              intro i hi bit ⟨h1, h2⟩
              rw [digitAt_sub_of_bitLe hBpos hread_cell_le i,
                testBit_sub_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hread_cell_le i)]
                at h1
              have hwbl := (bitLe_iff_forall_digitAt hBpos _ _).mp
                (hWWriteAll (some b) (Finset.mem_univ _)).1 i
              rw [hw_prev_eq i hi] at hwbl
              have hbit_eq :
                  bit = ((S : ℤ) + (tm.runFrom (tm.initCfg w) i).workTapePos r).toNat := by
                have := hwbl bit h2
                rw [Nat.testBit_two_pow] at this
                exact (of_decide_eq_true this).symm
              subst hbit_eq
              set ci := tm.runFrom (tm.initCfg w) i
              set pi := ((S : ℤ) + ci.workTapePos r).toNat
              have hpi_B : pi < B := by
                have := (workTape_bounds tm w i r).1
                dsimp only [pi, S, ci] at *; omega
              have h1' := Bool.and_eq_true _ _ |>.mp h1
              have hcp : (digitAt B i (x (.workCellPrev r b))).testBit pi = true := h1'.1
              have hnr : (digitAt B i (x (.workRead r (some b)))).testBit pi = false := by
                have h2' := h1'.2
                cases hr : (digitAt B i (x (.workRead r (some b)))).testBit pi
                · rfl
                · simp [hr] at h2'
              -- At step `i ≤ t`, `cellPrev` had bit `pi = true`, so `workTapeSymbols r = some b`,
              -- hence `workRead r (some b)` MUST equal `2 ^ pi`, contradicting `hnr`!
              rw [((hcell_split r b).1 i (by omega)).1, ((hprev i hi).2.1 r).2 b pi hpi_B,
                decide_eq_true_eq] at hcp
              have hzi : (pi : ℤ) - (S : ℤ) = ci.workTapePos r := by
                have := (workTape_bounds tm w i r).1
                dsimp only [pi, S, ci] at *; omega
              rw [hzi] at hcp
              have hread_i_sum : digitAt B i (x (.workRead r none)) +
                  digitAt B i (x (.workRead r (some false))) +
                  digitAt B i (x (.workRead r (some true))) = 2 ^ pi := by
                have h1 := congrArg (digitAt B i) hWReadSum
                rw [hw_prev_eq i hi] at h1
                rw [digitAt_add3 (fun j' hj' => by
                  have := hw_le_bd (.workRead r none)
                    (hWReadAll none (Finset.mem_univ _)).1 j' (hj'.trans hi)
                  have := hw_le_bd (.workRead r (some false))
                    (hWReadAll (some false) (Finset.mem_univ _)).1 j' (hj'.trans hi)
                  have := hw_le_bd (.workRead r (some true))
                    (hWReadAll (some true) (Finset.mem_univ _)).1 j' (hj'.trans hi); omega)] at h1
                exact h1.symm
              have hread_i_le (s : Option Bool) :
                  BitLe (digitAt B i (x (.workRead r s))) (2 ^ pi) := by
                have h1 := (bitLe_iff_forall_digitAt hBpos _ _).mp
                  (hWReadAll s (Finset.mem_univ s)).1 i
                rwa [hw_prev_eq i hi] at h1
              rcases one_hot_three_partition (hread_i_le none) (hread_i_le (some false))
                (hread_i_le (some true)) hread_i_sum with
                ⟨hN, hF, hT'⟩ | ⟨hN, hF, hT'⟩ | ⟨hN, hF, hT'⟩
              · -- Impossible: `workRead none` bit `pi` = `1` contradicts `cellPrev b` bit `pi`.
                obtain ⟨_, hCS, hCD, _, _, _, _, hRN, _, _, _, _, _, _, _⟩ :=
                  hwork r (Finset.mem_univ r)
                have hsd := (bitLe_sub_iff (hCS true (Finset.mem_univ _)).2.1).mp hCD
                have hcsum : BitLe (x (.workCellPrev r false) + x (.workCellPrev r true))
                    ((2 ^ B) ^ T - 1) := fun k hk => by
                  rw [testBit_add_of_disjoint hsd.2] at hk
                  rcases Bool.or_eq_true_iff.mp hk with h' | h'
                  · exact hsd.1 k h'
                  · exact (hCS true (Finset.mem_univ _)).2.1 k h'
                have hbN := (bitLe_iff_forall_digitAt hBpos _ _).mp hRN i
                rw [hN, digitAt_sub_of_bitLe hBpos hcsum i] at hbN
                have hsub := hbN pi (by simp)
                rw [testBit_sub_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hcsum i)] at hsub
                simp only [testBit_digitAt, ite_eq_left hpi_B] at hsub
                rw [testBit_add_of_disjoint hsd.2] at hsub
                have hcp' : (x (.workCellPrev r b)).testBit (i * B + pi) = true := by
                  have htmp := h1'.1
                  rwa [testBit_digitAt, ite_eq_left hpi_B] at htmp
                cases b <;> simp [hcp'] at hsub
              · cases b
                · rw [hF] at hnr; simp at hnr
                · have hbF := (bitLe_iff_forall_digitAt hBpos _ _).mp hWReadF i
                  rw [hF] at hbF
                  have hfp := hbF pi (by simp)
                  rw [((hcell_split r false).1 i (by omega)).1,
                    ((hprev i hi).2.1 r).2 false pi hpi_B, hzi, hcp] at hfp
                  simp at hfp
              · cases b
                · have hbT := (bitLe_iff_forall_digitAt hBpos _ _).mp hWReadT i
                  rw [hT'] at hbT
                  have htp := hbT pi (by simp)
                  rw [((hcell_split r true).1 i (by omega)).1,
                    ((hprev i hi).2.1 r).2 true pi hpi_B, hzi, hcp] at htp
                  simp at htp
                · rw [hT'] at hnr; simp at hnr
            have hnc_add : ∀ i ≤ t,
                digitAt B i (x (.workCellPrev r b) - x (.workRead r (some b))) +
                  digitAt B i (x (.workWrite r (some b))) < M := by
              intro i hi
              have hbl : BitLe (digitAt B i (x (.workCellPrev r b) - x (.workRead r (some b))) +
                  digitAt B i (x (.workWrite r (some b)))) (2 ^ B - 1) := fun bit hbit => by
                rw [testBit_add_of_disjoint (hdisj_all i hi)] at hbit
                rw [Nat.testBit_two_pow_sub_one]
                rcases Bool.or_eq_true_iff.mp hbit with h1 | h1 <;>
                  (rw [testBit_digitAt] at h1; split_ifs at h1 with hb; simp [hb])
              have := le_of_bitLe hbl; omega
            rw [hdig, (mod_and_digitAt_add_of_noCarry hnc_add).2,
              testBit_add_of_disjoint (hdisj_all t le_rfl),
              digitAt_sub_of_bitLe hBpos hread_cell_le t,
              testBit_sub_of_bitLe ((bitLe_iff_forall_digitAt hBpos _ _).mp hread_cell_le t),
              hread_eq, hwrite_eq]
            by_cases hjpr : j = pr
            · subst hjpr
              simp only [↓reduceIte]
              have hcp_eq : (digitAt B t (x (.workCellPrev r b))).testBit pr =
                  decide (c.workTapeSymbols r = some b) := by
                rw [((hcell_split r b).1 t ht).1, (ht_inv.2.1 r).2 b pr (by omega)]
                have hz : (pr : ℤ) - (S : ℤ) = c.workTapePos r := by
                  have := (workTape_bounds tm w t r).1; dsimp [pr]; omega
                rw [hz]; rfl
              rw [hcp_eq]
              by_cases hcb : c.workTapeSymbols r = some b <;>
                by_cases hwb : writeSym tm (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2 r = some b <;>
                simp [hcb, hwb]
            · simp only [hjpr, ↓reduceIte]
              have h1 : (if c.workTapeSymbols r = some b then 2 ^ pr else 0).testBit j = false := by
                split_ifs
                · rw [Nat.testBit_two_pow]; simp [Ne.symm hjpr]
                · exact Nat.zero_testBit j
              have h2 : (if writeSym tm (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2 r = some b
                  then 2 ^ pr else 0).testBit j = false := by
                split_ifs
                · rw [Nat.testBit_two_pow]; simp [Ne.symm hjpr]
                · exact Nat.zero_testBit j
              simp [h1, h2]
          rw [hbit_update, ((hcell_split r b).1 t ht).1, (ht_inv.2.1 r).2 b j hjB]
          have hcell_app :
              ((tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).apply c).workTapes r
                ((j : ℤ) - (S : ℤ)) =
              if j = pr then writeSym tm (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2 r
              else c.workTapes r ((j : ℤ) - (S : ℤ)) := by
            have hpr_z : (j : ℤ) - (S : ℤ) = c.workTapePos r ↔ j = pr := by
              have := (workTape_bounds tm w t r).1; dsimp [pr]; omega
            simp only [Action.apply]
            cases hopt : ((tm.tr (κOf t ht).1 (κOf t ht).2.1 (κOf t ht).2.2).workTapes r).1 with
            | none =>
              rw [writeSym_of_none tm hopt, hwork_sym_eq r]
              split_ifs with hj
              · rw [hpr_z.mpr hj]; rfl
              · rfl
            | some s =>
              dsimp only
              rw [writeSym_of_some tm hopt]
              split_ifs with hj
              · rw [hpr_z.mpr hj, Function.update_self]
              · rw [Function.update_of_ne (mt hpr_z.mp hj)]
          rw [hcell_app]
          split_ifs <;> rfl
        · simp only [Action.apply_state]; exact hq_succ ht1'
        · simp only [Action.apply_state]; exact (hhalt_iff ht).mpr (by omega)
  exact ⟨w, hw_enc, T, (hInv T le_rfl T le_rfl).2.2.2 rfl⟩

end Papers.arxiv_2502_00680
