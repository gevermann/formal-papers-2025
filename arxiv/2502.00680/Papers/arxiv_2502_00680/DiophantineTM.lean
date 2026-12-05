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
public import Mathlib.NumberTheory.Dioph
public import Papers.arxiv_2502_00680.DiophantineBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_00680.DiophantineTMDefs
import Papers.arxiv_2502_00680.DiophantineTMSound

/-!
# Diophantine Encoding of Multi-Tape Turing Machine Computations

This module completes the DPRM arithmetization of arbitrary finite-state binary multi-tape
Turing machines (`Turing.MultiTapeTM`) unconditionally under standard Lean axioms, building on
`DiophantineBits`, `DiophantineTMDefs`, and `DiophantineTMSound`:

1. `dioph_halts_multiTapeTM`: the halting set of any finite-state binary `MultiTapeTM k Bool State`
   is Diophantine under the leading-`1` binary word encoding `wordToNat : List Bool → ℕ`.
2. `exists_universal_halting_multiTapeTM`: via `exists_partial_iterateWhile` applied to the
   universal simulator step, a single fixed finite-state binary `MultiTapeTM` halts on exactly
   `selfHaltingProblem`.
3. `dioph_selfHaltingProblem`: `selfHaltingProblem` (under `wordToNat`) is Diophantine.

## Main results

* `Papers.arxiv_2502_00680.dioph_halts_multiTapeTM`
* `Papers.arxiv_2502_00680.exists_universal_halting_multiTapeTM`
* `Papers.arxiv_2502_00680.dioph_selfHaltingProblem`
-/

public section

namespace Papers.arxiv_2502_00680

open Dioph Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped Dioph

private theorem ite_lt_of_lt {P : Prop} [Decidable P] {a b c : ℕ} (ha : a < c) (hb : b < c) :
    (if P then a else b) < c := by
  split_ifs <;> assumption

/-- Completeness: any halting run of `tm` on `w` yields a witness `x` satisfying
`Sum.elim v₀ x ∈ tmDiophSet tm`. -/
private theorem tmDiophSet_complete {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (v₀ : Fin 1 → ℕ) (w : List Bool)
    (hw : wordToNat w = v₀ 0) (hhalts : tm.Halts w) :
    ∃ x : TMWitness k State → ℕ, Sum.elim v₀ x ∈ tmDiophSet tm := by
  classical
  let Key := State × Option Bool × (Fin k → Option Bool)
  let K : ℕ := Fintype.card Key
  let α := Fin 1 ⊕ TMWitness k State
  let N_fn : (α → ℕ) → ℕ := fun v => v (Sum.inl 0)
  let W_fn (idx : TMWitness k State) : (α → ℕ) → ℕ := fun v => v (Sum.inr idx)
  let L_fn := W_fn .lenL
  let T_fn := W_fn .stepsT
  let B_fn : (α → ℕ) → ℕ := fun v => 2 * T_fn v + L_fn v + K + 8
  let M_fn : (α → ℕ) → ℕ := fun v => 2 ^ B_fn v
  let S_fn : (α → ℕ) → ℕ := fun v => T_fn v + 3
  let Gprev_fn : (α → ℕ) → ℕ := fun v => (M_fn v ^ T_fn v - 1) / (M_fn v - 1)
  let G_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v + M_fn v ^ T_fn v
  let Uprev_fn : (α → ℕ) → ℕ := fun v => M_fn v ^ T_fn v - 1
  let Ulast_fn : (α → ℕ) → ℕ := fun v => M_fn v ^ T_fn v * (M_fn v - 1)
  let Uhalf_fn : (α → ℕ) → ℕ := fun v => G_fn v * (2 ^ (B_fn v - 2) - 1)
  let inp1Blk_fn : (α → ℕ) → ℕ := fun v => 2 * (N_fn v - 2 ^ L_fn v)
  let inp0Blk_fn : (α → ℕ) → ℕ := fun v => 2 * (2 ^ L_fn v - 1) - inp1Blk_fn v
  let Inp1_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v * inp1Blk_fn v
  let Inp0_fn : (α → ℕ) → ℕ := fun v => Gprev_fn v * inp0Blk_fn v
  let E_fn (κ : Key) : (α → ℕ) → ℕ := W_fn (.keyMask κ.1 κ.2.1 κ.2.2)
  let sumE (P : Key → Prop) : (α → ℕ) → ℕ :=
    fun v => ∑ κ ∈ Finset.univ.filter P, E_fn κ v
  set T := Nat.find hhalts
  have hT_halt : (tm.runFrom (tm.initCfg w) T).state = none := Nat.find_spec hhalts
  have hT_min : ∀ t < T, (tm.runFrom (tm.initCfg w) t).state ≠ none :=
    fun t ht => Nat.find_min hhalts ht
  have hT1 : 1 ≤ T := by
    by_contra h0; have hT0 : T = 0 := by omega
    rw [hT0] at hT_halt
    change (tm.initCfg w).state = none at hT_halt
    simp [MultiTapeNTM.initCfg] at hT_halt
  set L := w.length
  set B := 2 * T + L + K + 8
  set M := 2 ^ B
  set S := T + 3
  have hBpos : 0 < B := by omega
  have hB2 : 2 ≤ B := by omega
  have hMgt1 : 1 < M := Nat.one_lt_two_pow (by omega)
  have hlo : 2 ^ L ≤ v₀ 0 := hw ▸ wordToNat_ge w
  have hhi : v₀ 0 < 2 ^ (L + 1) := hw ▸ wordToNat_lt w
  have hnatW : natToWord L (v₀ 0) = w :=
    wordToNat_injective ((wordToNat_natToWord hlo hhi).trans hw.symm)
  have hinpM := inpMask_props hlo hhi (by omega : L + 2 < B)
  let cfg (t : ℕ) := tm.runFrom (tm.initCfg w) t
  let qAt (t : ℕ) : State := ((cfg t).state).getD tm.q₀
  have hcfg_state {t : ℕ} (ht : t < T) : (cfg t).state = some (qAt t) := by
    cases hst : (cfg t).state with
    | none => exact absurd hst (hT_min t ht)
    | some q => simp [qAt, hst]
  let keyAt (t : ℕ) : Key := (qAt t, (cfg t).inputSymbol, (cfg t).workTapeSymbols)
  let inPos (t : ℕ) : ℕ := (cfg t).inputPos.val
  let wPos (r : Fin k) (t : ℕ) : ℕ := ((S : ℤ) + (cfg t).workTapePos r).toNat
  let wCell (r : Fin k) (b : Bool) (t : ℕ) : ℕ :=
    cellMask B fun j => (cfg t).workTapes r ((j : ℤ) - (S : ℤ)) = some b
  have hinPos_lt (t : ℕ) : inPos t ≤ L + 1 := by
    dsimp only [inPos]; have := (cfg t).inputPos.isLt; omega
  have hinPow_lt (t : ℕ) : 2 ^ inPos t < 2 ^ (B - 2) :=
    Nat.pow_lt_pow_right (by decide) (by have := hinPos_lt t; omega)
  have hwPos_bd (r : Fin k) {t : ℕ} (ht : t ≤ T) : 3 ≤ wPos r t ∧ wPos r t ≤ 2 * T + 3 := by
    have := (workTape_bounds tm w t r).1; dsimp only [wPos, cfg]; omega
  have hwPow_lt (r : Fin k) {t : ℕ} (ht : t ≤ T) : 2 ^ wPos r t < 2 ^ (B - 2) :=
    Nat.pow_lt_pow_right (by decide) (by have := (hwPos_bd r ht).2; omega)
  have h2Bm2_lt : 2 ^ (B - 2) < M := Nat.pow_lt_pow_right (by decide) (by omega)
  -- Construct the witness assignment `x : TMWitness k State → ℕ`.
  let x : TMWitness k State → ℕ
    | .lenL => L
    | .stepsT => T
    | .inHead => packDigits B (T + 1) fun t => 2 ^ inPos t
    | .inHeadPrev => packDigits B T fun t => 2 ^ inPos t
    | .inHeadLast => 2 ^ inPos T * M ^ T
    | .inRead s => packDigits B T fun t => if (cfg t).inputSymbol = s then 2 ^ inPos t else 0
    | .inMoveLMove => packDigits B T fun t =>
        if (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .neg ∧ inPos t ≠ 0 then
          2 ^ inPos t else 0
    | .inMoveLClamp => packDigits B T fun t =>
        if (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .neg ∧ inPos t = 0 then
          2 ^ inPos t else 0
    | .inMoveS => packDigits B T fun t =>
        if (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .zero then
          2 ^ inPos t else 0
    | .inMoveRMove => packDigits B T fun t =>
        if (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .pos ∧ inPos t ≠ L + 1 then
          2 ^ inPos t else 0
    | .inMoveRClamp => packDigits B T fun t =>
        if (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .pos ∧ inPos t = L + 1 then
          2 ^ inPos t else 0
    | .keyMask q inp work => packDigits B T fun t => if keyAt t = (q, inp, work) then 1 else 0
    | .workHead r => packDigits B (T + 1) fun t => 2 ^ wPos r t
    | .workHeadPrev r => packDigits B T fun t => 2 ^ wPos r t
    | .workHeadLast r => 2 ^ wPos r T * M ^ T
    | .workCell r b => packDigits B (T + 1) fun t => wCell r b t
    | .workCellPrev r b => packDigits B T fun t => wCell r b t
    | .workCellLast r b => wCell r b T * M ^ T
    | .workRead r s => packDigits B T fun t =>
        if (cfg t).workTapeSymbols r = s then 2 ^ wPos r t else 0
    | .workWrite r s => packDigits B T fun t =>
        if writeSym tm (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2 r = s then 2 ^ wPos r t else 0
    | .workMove r m => packDigits B T fun t =>
        if ((tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).workTapes r).2 = m then
          2 ^ wPos r t else 0
  -- Helper: `digitAt B t (d * M^T) = if t = T then d else 0` when `d < M`.
  have hdig_last {d : ℕ} (hd : d < M) (t : ℕ) :
      digitAt B t (d * M ^ T) = if t = T then d else 0 := by
    have h1 : d * M ^ T = packDigits B (T + 1) (fun j => if j = T then d else 0) := by
      rw [packDigits_succ]
      have hz : packDigits B T (fun j => if j = T then d else 0) = 0 := by
        refine eq_of_digitAt_eq hBpos fun j => ?_
        have h0 : digitAt B j 0 = 0 := by
          have h := digitAt_packDigits (B := B) (T := 0) (d := fun _ => 0) (by simp) j
          have hp0 : packDigits B 0 (fun _ => 0) = 0 := rfl
          rw [hp0] at h
          simpa using h
        rw [digitAt_packDigits (fun i _ => by split_ifs <;> omega), h0]
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
      rw [hz, zero_add, ite_eq_left rfl, ← pow_mul, mul_comm B T]
    rw [h1, digitAt_packDigits]
    · by_cases ht : t = T
      · subst ht; simp
      · simp [ht]
    · intro j _; split_ifs
      · exact hd
      · exact pow_pos (by decide) B
  -- Helper: `packDigits B (T + 1) d = packDigits B T d + d T * M^T`.
  have hpack_split (d : ℕ → ℕ) : packDigits B (T + 1) d = packDigits B T d + d T * M ^ T := by
    rw [packDigits_succ, show 2 ^ (T * B) = M ^ T by dsimp [M]; rw [← pow_mul, mul_comm]]
  -- Helper: `BitLe (2^p) (2^(B-2) - 1)` when `p < B - 2`.
  have hbitLe_pow_sub {p m : ℕ} (hp : p < m) : BitLe (2 ^ p) (2 ^ m - 1) := fun i hi => by
    rw [Nat.testBit_two_pow] at hi; have : p = i := by simpa using hi
    subst this; rw [Nat.testBit_two_pow_sub_one]; simp [hp]
  -- Helper: `BitLe a (2^B - 1)` when `a < 2^B`.
  have hbitLe_lt {a : ℕ} (ha : a < M) : BitLe a (M - 1) := fun i hi => by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    by_contra hge
    have hdiv : a / 2 ^ i = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hi; simp at hi
  -- Helper: digit of `sumE P (Sum.elim v₀ x)`.
  have hsumE_x (P : Key → Prop) (t : ℕ) :
      digitAt B t (sumE P (Sum.elim v₀ x)) = if t < T ∧ P (keyAt t) then 1 else 0 := by
    unfold sumE
    have hE_dig (κ : Key) (j : ℕ) :
        digitAt B j (E_fn κ (Sum.elim v₀ x)) = if j < T ∧ keyAt j = κ then 1 else 0 := by
      change digitAt B j (packDigits B T fun i => if keyAt i = κ then 1 else 0) = _
      rw [digitAt_packDigits (fun i _ => by split_ifs <;> omega)]
      by_cases hj : j < T <;> simp [hj]
    have hKB : K < M := lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [digitAt_sum_of_noCarry _ _ (fun j _ => by
      have h1 : ∑ κ ∈ Finset.univ.filter P, digitAt B j (E_fn κ (Sum.elim v₀ x)) ≤
          ∑ _κ ∈ Finset.univ.filter P, 1 := Finset.sum_le_sum fun κ _ => by
        rw [hE_dig]; split_ifs <;> omega
      have h2 : (Finset.univ.filter P).card ≤ K :=
        (Finset.card_le_univ _).trans le_rfl
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1; omega)]
    simp only [hE_dig]
    by_cases ht : t < T
    · by_cases hP : P (keyAt t)
      · rw [ite_eq_left ⟨ht, hP⟩]
        have hmem : keyAt t ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
        rw [← Finset.add_sum_erase _ _ hmem, ite_eq_left ⟨ht, rfl⟩]
        have hzero : ∑ κ ∈ (Finset.univ.filter P).erase (keyAt t),
            (if t < T ∧ keyAt t = κ then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun κ hκ => ite_eq_right fun ⟨_, heq⟩ =>
            (Finset.mem_erase.mp hκ).1 heq.symm
        omega
      · rw [ite_eq_right (by simp [ht, hP])]
        exact Finset.sum_eq_zero fun κ hκ => ite_eq_right fun ⟨_, heq⟩ =>
          hP (heq ▸ (Finset.mem_filter.mp hκ).2)
    · rw [ite_eq_right (by simp [ht])]
      exact Finset.sum_eq_zero fun κ _ => ite_eq_right (by simp [ht])
  have hmaskE_x (P : Key → Prop) (t : ℕ) :
      digitAt B t (sumE P (Sum.elim v₀ x) * (M - 1)) = if t < T ∧
        P (keyAt t) then M - 1 else 0 := by
    have h01 : ∀ j, digitAt B j (sumE P (Sum.elim v₀ x)) = 0 ∨
      digitAt B j (sumE P (Sum.elim v₀ x)) = 1 :=
      fun j => by rw [hsumE_x]; split_ifs <;> simp
    dsimp only [M]
    rw [digitAt_mul_mask hBpos h01 t, hsumE_x]
    by_cases h : t < T ∧ P (keyAt t) <;> simp [h]
  refine ⟨x, (sum_elim_mem_tmDiophSet_iff tm v₀ x).mpr ⟨⟨⟨hlo, hhi⟩, hT1⟩, ?_, ?_, ?_⟩⟩
  -- (1) Verify `R_keys`.
  · refine ⟨fun κ _ => ?_, ?_, ?_, fun q _ => ?_⟩
    · rw [bitLe_iff_forall_digitAt hBpos]
      intro t
      change BitLe (digitAt B t (packDigits B T fun i => if keyAt i = κ then 1 else 0))
        (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1)))
      rw [digitAt_packDigits (fun _ _ => by split_ifs <;> omega), digitAt_geomSum hBpos]
      split_ifs
      · exact bitLe_refl 1
      · exact bitLe_zero_left 1
      · exact bitLe_zero_left 0
    · apply eq_of_digitAt_eq hBpos
      intro t
      have h1 := hsumE_x (fun _ => True) t
      simp only [sumE, Finset.filter_true, and_true] at h1
      change digitAt B t (∑ κ ∈ (Finset.univ : Finset Key), E_fn κ (Sum.elim v₀ x)) =
        digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1))
      rw [h1, digitAt_geomSum hBpos]
    · apply eq_of_digitAt_eq hBpos
      intro t
      change digitAt B t (sumE _ (Sum.elim v₀ x)) = _
      rw [hsumE_x]
      rw [digitAt_pow_base hBpos]
      have hstep_st {i : ℕ} (hi : i < T) :
          (tm.tr (keyAt i).1 (keyAt i).2.1 (keyAt i).2.2).state = (cfg (i + 1)).state := by
        have : cfg (i + 1) = (tm.tr (keyAt i).1 (keyAt i).2.1 (keyAt i).2.2).apply (cfg i) := by
          dsimp [cfg]; rw [runFrom_succ]
          exact MultiTapeTM.step_of_state (hcfg_state hi)
        rw [this]; rfl
      by_cases ht : t = T - 1
      · subst ht
        have hst : (tm.tr (keyAt (T - 1)).1 (keyAt (T - 1)).2.1 (keyAt (T - 1)).2.2).state =
            none := by
          rw [hstep_st (by omega), Nat.sub_add_cancel hT1]; exact hT_halt
        rw [ite_eq_left rfl, ite_eq_left ⟨by omega, hst⟩]
      · rw [ite_eq_right ht, ite_eq_right]
        rintro ⟨hlt, hnone⟩
        rw [hstep_st hlt] at hnone
        exact hT_min (t + 1) (by omega) hnone
    · apply eq_of_digitAt_eq hBpos
      intro t
      have hcq : (if q = tm.q₀ then 1 else 0) < M := by split_ifs <;> omega
      change digitAt B t (sumE _ (Sum.elim v₀ x)) = _
      rw [hsumE_x]
      change (if t < T ∧ (keyAt t).1 = q then 1 else 0) =
        digitAt B t ((if q = tm.q₀ then 1 else 0) + 2 ^ B * sumE _ (Sum.elim v₀ x))
      rw [digitAt_const_add_shift hcq t]
      cases t with
      | zero =>
        have hq0 : (keyAt 0).1 = tm.q₀ := by
          change ((tm.initCfg w).state).getD tm.q₀ = tm.q₀
          simp [MultiTapeNTM.initCfg]
        have hTpos : 0 < T := hT1
        by_cases hq : q = tm.q₀ <;> simp [hq0, hq, hTpos, Ne.symm]
      | succ t' =>
        rw [ite_eq_right (Nat.succ_ne_zero t'), Nat.add_sub_cancel, hsumE_x]
        by_cases ht1 : t' + 1 < T
        · have hst' : (tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).state =
              some (keyAt (t' + 1)).1 := by
            have h1 : cfg (t' + 1) =
                (tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).apply (cfg t') := by
              dsimp [cfg]; rw [runFrom_succ]
              exact MultiTapeTM.step_of_state (hcfg_state (by omega))
            have h2 := hcfg_state ht1
            rw [h1] at h2; exact h2
          simp [ht1, show t' < T by omega, hst']
        · have hfalse : ¬ (t' < T ∧
          (tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).state = some q) := by
            rintro ⟨ht', hst⟩
            have ht'eq : t' = T - 1 := by omega
            subst ht'eq
            have h1 : cfg (T - 1 + 1) =
                (tm.tr (keyAt (T - 1)).1 (keyAt (T - 1)).2.1 (keyAt (T - 1)).2.2).apply
                  (cfg (T - 1)) := by
              dsimp [cfg]; rw [runFrom_succ]
              exact MultiTapeTM.step_of_state (hcfg_state (by omega))
            have h2 : (cfg T).state = some q := by
              rw [← Nat.sub_add_cancel hT1, h1]; exact hst
            rw [hT_halt] at h2; simp at h2
          simp [ht1, hfalse]
  -- (2) Verify `R_inHead`.
  · have h8in : 8 * 2 ^ (L + 1) < M := by
      have : 8 * 2 ^ (L + 1) = 2 ^ (L + 4) := by
        have : 8 = 2 ^ 3 := rfl; rw [this, ← pow_add]; congr 1; omega
      rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have h2Lp1 : 2 ^ (L + 1) < M := Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨⟨hpack_split _, ?_, ?_, ?_⟩, ⟨?_, fun s _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t ((2 ^ B) ^ T - 1))
      rw [digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt),
        digitAt_two_pow_sub_one_mul hBpos]
      split_ifs
      · exact hbitLe_lt ((hinPow_lt t).trans h2Bm2_lt)
      · exact bitLe_zero_left 0
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (2 ^ inPos T * M ^ T)) (digitAt B t ((2 ^ B) ^ T * (2 ^ B - 1)))
      rw [hdig_last ((hinPow_lt T).trans h2Bm2_lt), digitAt_lastMask hBpos]
      split_ifs
      · exact hbitLe_lt ((hinPow_lt T).trans h2Bm2_lt)
      · exact bitLe_zero_left 0
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B (T + 1) _))
        (digitAt B t ((((2 ^ B) ^ T - 1) / (2 ^ B - 1) + (2 ^ B) ^ T) * (2 ^ (B - 2) - 1)))
      rw [digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt), digitAt_uhalf hB2]
      split_ifs
      · exact hbitLe_pow_sub (by have := hinPos_lt t; omega)
      · exact bitLe_zero_left 0
    · apply eq_of_digitAt_eq hBpos; intro t
      have hdigB : ∀ (P : ℕ → Prop) [DecidablePred P] (i : ℕ), i < T →
          (if P i then 2 ^ inPos i else 0) < 2 ^ B := fun P _ i _ => by
        split_ifs
        · exact (hinPow_lt i).trans h2Bm2_lt
        · exact pow_pos (by decide) B
      change digitAt B t (packDigits B T _) =
        digitAt B t (packDigits B T _ + packDigits B T _ + packDigits B T _)
      rw [digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt),
        digitAt_add3 (fun j _ => by
          rw [digitAt_packDigits (hdigB _), digitAt_packDigits (hdigB _),
            digitAt_packDigits (hdigB _)]
          have hle : 2 ^ inPos j ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (hinPos_lt j)
          split_ifs <;> omega),
        digitAt_packDigits (hdigB _), digitAt_packDigits (hdigB _),
        digitAt_packDigits (hdigB _)]
      by_cases ht : t < T
      · cases (cfg t).inputSymbol with
        | none => simp [ht]
        | some b => cases b <;> simp [ht]
      · simp [ht]
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      have hdigB : ∀ (P : ℕ → Prop) [DecidablePred P] (i : ℕ), i < T →
          (if P i then 2 ^ inPos i else 0) < 2 ^ B := fun P _ i _ => by
        split_ifs
        · exact (hinPow_lt i).trans h2Bm2_lt
        · exact pow_pos (by decide) B
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (hdigB _),
        digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
      split_ifs
      · exact bitLe_refl _
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      have hdigB : ∀ (i : ℕ), i < T →
          (if (cfg i).inputSymbol = s then 2 ^ inPos i else 0) < 2 ^ B := fun i _ => by
        split_ifs
        · exact (hinPow_lt i).trans h2Bm2_lt
        · exact pow_pos (by decide) B
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits hdigB, hmaskE_x]
      by_cases ht : t < T
      · by_cases hs : (cfg t).inputSymbol = s
        · rw [ite_eq_left ht, ite_eq_left hs, ite_eq_left ⟨ht,
          hs⟩]; exact hbitLe_lt ((hinPow_lt t).trans h2Bm2_lt)
        · rw [ite_eq_left ht, ite_eq_right hs]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      have hdigB : ∀ (i : ℕ), i < T →
          (if (cfg i).inputSymbol = some false then 2 ^ inPos i else 0) < 2 ^ B := fun i _ => by
        split_ifs
        · exact (hinPow_lt i).trans h2Bm2_lt
        · exact pow_pos (by decide) B
      change BitLe (digitAt B t (packDigits B T _))
        (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (2 ^ L - 1) - 2 * (v₀ 0 - 2 ^ L))))
      rw [digitAt_packDigits hdigB, digitAt_mul_geom hBpos hinpM.2.1]
      by_cases ht : t < T
      · rw [ite_eq_left ht, ite_eq_left ht]
        split_ifs with hs
        · intro i hi; rw [Nat.testBit_two_pow] at hi; have : inPos t = i := by simpa using hi
          subst this; rw [hinpM.2.2.2.2.2]
          have hne0 : (cfg t).inputPos.val ≠ 0 := fun h0 => by
            have := inputSymbol_eq_none_of_boundary (cfg := cfg t) (Or.inl h0); simp [hs] at this
          have hneR : (cfg t).inputPos.val ≠ w.length + 1 := fun hR => by
            have := inputSymbol_eq_none_of_boundary (cfg := cfg t) (Or.inr hR); simp [hs] at this
          have hrng : 1 ≤ inPos t ∧ inPos t ≤ L := by
            have := hinPos_lt t; dsimp only [inPos, L] at *; omega
          rw [dite_eq_left hrng]
          have hins := inputSymbolInner (cfg := cfg t) (inPos t - 1)
            (by dsimp only [inPos, L] at *; omega) (by dsimp only [inPos, L] at *; omega)
          rw [hs] at hins
          have hget : w[inPos t - 1]'(by dsimp only [inPos, L] at *; omega) = false := by
            have := Option.some.inj hins; exact this.symm
          simp only [hnatW, hget, Bool.not_false]
        · exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      have hdigB : ∀ (i : ℕ), i < T →
          (if (cfg i).inputSymbol = some true then 2 ^ inPos i else 0) < 2 ^ B := fun i _ => by
        split_ifs
        · exact (hinPow_lt i).trans h2Bm2_lt
        · exact pow_pos (by decide) B
      change BitLe (digitAt B t (packDigits B T _))
        (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (v₀ 0 - 2 ^ L))))
      rw [digitAt_packDigits hdigB, digitAt_mul_geom hBpos hinpM.1]
      by_cases ht : t < T
      · rw [ite_eq_left ht, ite_eq_left ht]
        split_ifs with hs
        · intro i hi; rw [Nat.testBit_two_pow] at hi; have : inPos t = i := by simpa using hi
          subst this; rw [hinpM.2.2.2.2.1]
          have hne0 : (cfg t).inputPos.val ≠ 0 := fun h0 => by
            have := inputSymbol_eq_none_of_boundary (cfg := cfg t) (Or.inl h0); simp [hs] at this
          have hneR : (cfg t).inputPos.val ≠ w.length + 1 := fun hR => by
            have := inputSymbol_eq_none_of_boundary (cfg := cfg t) (Or.inr hR); simp [hs] at this
          have hrng : 1 ≤ inPos t ∧ inPos t ≤ L := by
            have := hinPos_lt t; dsimp only [inPos, L] at *; omega
          rw [dite_eq_left hrng]
          have hins := inputSymbolInner (cfg := cfg t) (inPos t - 1)
            (by dsimp only [inPos, L] at *; omega) (by dsimp only [inPos, L] at *; omega)
          rw [hs] at hins
          have hget : w[inPos t - 1]'(by dsimp only [inPos, L] at *; omega) = true :=
            (Option.some.inj hins).symm
          simp only [hnatW, hget]
        · exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · rw [bitLe_iff_forall_digitAt hBpos]; intro t
      have hInpSum_le : BitLe (Inp0_fn (Sum.elim v₀ x) +
        Inp1_fn (Sum.elim v₀ x)) (Uprev_fn (Sum.elim v₀ x)) := by
        rw [bitLe_iff_forall_digitAt hBpos]; intro j
        have hnc : ∀ i ≤
          j, digitAt B i (Inp0_fn (Sum.elim v₀ x)) + digitAt B i (Inp1_fn (Sum.elim v₀ x)) < M := by
          intro i _
          change digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (2 ^ L - 1) - 2 * (v₀ 0 -
            2 ^ L))) +
            digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (v₀ 0 - 2 ^ L))) < M
          rw [digitAt_mul_geom hBpos hinpM.2.1, digitAt_mul_geom hBpos hinpM.1]
          have := le_of_bitLe hinpM.2.2.2.1; split_ifs <;> omega
        rw [(mod_and_digitAt_add_of_noCarry hnc).2]
        change BitLe (digitAt B j (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (2 ^ L - 1) - 2 * (v₀ 0 -
          2 ^ L))) +
          digitAt B j (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (v₀ 0 -
            2 ^ L)))) (digitAt B j ((2 ^ B) ^ T - 1))
        rw [digitAt_mul_geom hBpos hinpM.2.1, digitAt_mul_geom hBpos hinpM.1,
          digitAt_two_pow_sub_one_mul hBpos]
        split_ifs
        · exact hinpM.2.2.2.1
        · exact bitLe_zero_left _
      change BitLe _
        (digitAt B t (Uprev_fn (Sum.elim v₀ x) -
          (Inp0_fn (Sum.elim v₀ x) + Inp1_fn (Sum.elim v₀ x))))
      rw [digitAt_sub_of_bitLe hBpos hInpSum_le t]
      change BitLe (digitAt B t (packDigits B T _)) _
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B))]
      by_cases ht : t < T
      · rw [ite_eq_left ht]
        split_ifs with hs
        · have hnc : ∀ i ≤
          t, digitAt B i (Inp0_fn (Sum.elim v₀ x)) + digitAt B i (Inp1_fn (Sum.elim v₀ x)) < M := by
            intro i _
            change digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (2 ^ L - 1) - 2 * (v₀ 0 -
              2 ^ L))) +
              digitAt B i (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (v₀ 0 - 2 ^ L))) < M
            rw [digitAt_mul_geom hBpos hinpM.2.1, digitAt_mul_geom hBpos hinpM.1]
            have := le_of_bitLe hinpM.2.2.2.1; split_ifs <;> omega
          rw [(mod_and_digitAt_add_of_noCarry hnc).2]
          change BitLe (2 ^ inPos t) (digitAt B t ((2 ^ B) ^ T - 1) -
            (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (2 ^ L - 1) - 2 * (v₀ 0 -
              2 ^ L))) +
             digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * (2 * (v₀ 0 - 2 ^ L)))))
          rw [digitAt_two_pow_sub_one_mul hBpos, digitAt_mul_geom hBpos hinpM.2.1,
            digitAt_mul_geom hBpos hinpM.1]
          simp only [ht, ↓reduceIte]
          rw [hinpM.2.2.1]
          intro i hi; rw [Nat.testBit_two_pow] at hi; have : inPos t = i := by simpa using hi
          subst this
          have hbl : BitLe (2 * (2 ^ L - 1)) (2 ^ B - 1) := hinpM.2.2.1 ▸ hinpM.2.2.2.1
          rw [testBit_sub_of_bitLe hbl, Nat.testBit_two_pow_sub_one]
          have hbdry : inPos t = 0 ∨ inPos t = L + 1 := by
            by_contra hnb; push Not at hnb
            have hrng : 1 ≤ inPos t ∧ inPos t ≤ L := by have := hinPos_lt t; omega
            have hins := inputSymbolInner (cfg := cfg t) (inPos t - 1)
              (by dsimp only [inPos, L] at *; omega) (by dsimp only [inPos, L] at *; omega)
            rw [hs] at hins; simp at hins
          have hB_lt : inPos t < B := by have := hinPos_lt t; omega
          rcases hbdry with h0 | hR
          · rw [h0]; simp [hBpos, Nat.testBit_zero]
          · simp only [hB_lt, decide_true, Bool.true_and, Bool.not_eq_true']
            rw [hR, Nat.testBit_succ, Nat.mul_div_right _ (by decide),
              Nat.testBit_two_pow_sub_one]; simp
        · exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `inHeadPrev = inMoveLMove + inMoveLClamp + inMoveS + inMoveRMove + inMoveRClamp`
      apply eq_of_digitAt_eq hBpos; intro t
      change digitAt B t (packDigits B T _) =
        digitAt B t (packDigits B T _ + packDigits B T _ + packDigits B T _ +
          packDigits B T _ + packDigits B T _)
      rw [digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt),
        digitAt_add5 (fun j _ => by
          repeat rw [digitAt_packDigits (fun i _ =>
            ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B))]
          have hle : 2 ^ inPos j ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (hinPos_lt j)
          split_ifs <;> omega)]
      repeat rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B))]
      by_cases ht : t < T
      · cases (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape <;>
          by_cases h0 : inPos t = 0 <;> by_cases hR : inPos t = L + 1 <;>
          simp [ht, h0, hR]
      · simp [ht]
    · -- `inMoveLMove ≼ inHeadPrev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
          digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
      split_ifs <;> first | exact bitLe_refl _ | exact bitLe_zero_left _
    · -- `inMoveLClamp ≼ inHeadPrev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
          digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
      split_ifs <;> first | exact bitLe_refl _ | exact bitLe_zero_left _
    · -- `inMoveS ≼ inHeadPrev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
          digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
      split_ifs <;> first | exact bitLe_refl _ | exact bitLe_zero_left _
    · -- `inMoveRMove ≼ inHeadPrev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
          digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
      split_ifs <;> first | exact bitLe_refl _ | exact bitLe_zero_left _
    · -- `inMoveRClamp ≼ inHeadPrev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
          digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
      split_ifs <;> first | exact bitLe_refl _ | exact bitLe_zero_left _
    · -- `inMoveLClamp ≼ Gprev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        digitAt_geomSum hBpos]
      split_ifs with ht hcond
      · rw [hcond.2]; exact bitLe_refl 1
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · -- `inMoveLMove ≼ Uprev - Gprev`
      have hG_le_U : BitLe (Gprev_fn (Sum.elim v₀ x)) (Uprev_fn (Sum.elim v₀ x)) := by
        rw [bitLe_iff_forall_digitAt hBpos]; intro j
        change BitLe (digitAt B j (((2 ^ B) ^ T - 1) / (2 ^ B - 1))) (digitAt B j ((2 ^ B) ^ T - 1))
        rw [digitAt_geomSum hBpos, digitAt_two_pow_sub_one_mul hBpos]
        split_ifs
        · intro i hi
          have hi0 : i = 0 := by
            cases i with | zero => rfl | succ _ => simp [Nat.testBit_succ] at hi
          subst hi0; rw [Nat.testBit_two_pow_sub_one]; simp [hBpos]
        · exact bitLe_zero_left _
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe _ (digitAt B t (Uprev_fn (Sum.elim v₀ x) - Gprev_fn (Sum.elim v₀ x)))
      rw [digitAt_sub_of_bitLe hBpos hG_le_U t]
      change BitLe (digitAt B t (packDigits B T _))
        (digitAt B t ((2 ^ B) ^ T - 1) - digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        digitAt_two_pow_sub_one_mul hBpos, digitAt_geomSum hBpos]
      split_ifs with ht hcond
      · intro i hi; rw [Nat.testBit_two_pow] at hi; have : inPos t = i := by simpa using hi
        subst this
        have hbl1 : BitLe 1 (2 ^ B - 1) := fun k hk => by
          have hk0 : k = 0 := by
            cases k with | zero => rfl | succ _ => simp [Nat.testBit_succ] at hk
          subst hk0; rw [Nat.testBit_two_pow_sub_one]; simp [hBpos]
        rw [testBit_sub_of_bitLe hbl1, Nat.testBit_two_pow_sub_one]
        have hltB : inPos t < B := by have := hinPos_lt t; omega
        have h1bit : (1 : ℕ).testBit (inPos t) = false := by
          obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hcond.2
          rw [hp']; simp [Nat.testBit_succ]
        simp [hltB, h1bit]
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · -- `inMoveRClamp ≼ Gprev * 2^(L+1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _))
        (digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * 2 ^ (L + 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        digitAt_mul_geom hBpos h2Lp1]
      split_ifs with ht hcond
      · rw [hcond.2]; exact bitLe_refl _
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · -- `inMoveRMove ≼ Uprev - Gprev * 2^(L+1)`
      have hGR_le_U : BitLe (Gprev_fn (Sum.elim v₀ x) * 2 ^ (L +
        1)) (Uprev_fn (Sum.elim v₀ x)) := by
        rw [bitLe_iff_forall_digitAt hBpos]; intro j
        change BitLe (digitAt B j (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * 2 ^ (L + 1)))
          (digitAt B j ((2 ^ B) ^ T - 1))
        rw [digitAt_mul_geom hBpos h2Lp1, digitAt_two_pow_sub_one_mul hBpos]
        split_ifs
        · exact hbitLe_pow_sub (by omega)
        · exact bitLe_zero_left _
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe _ (digitAt B t (Uprev_fn (Sum.elim v₀ x) - Gprev_fn (Sum.elim v₀ x) * 2 ^ (L +
        1)))
      rw [digitAt_sub_of_bitLe hBpos hGR_le_U t]
      change BitLe (digitAt B t (packDigits B T _))
        (digitAt B t ((2 ^ B) ^ T - 1) - digitAt B t (((2 ^ B) ^ T - 1) / (2 ^ B - 1) * 2 ^ (L +
          1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        digitAt_two_pow_sub_one_mul hBpos, digitAt_mul_geom hBpos h2Lp1]
      split_ifs with ht hcond
      · intro i hi; rw [Nat.testBit_two_pow] at hi; have : inPos t = i := by simpa using hi
        subst this
        rw [testBit_sub_of_bitLe (hbitLe_pow_sub (by omega : L + 1 < B)),
          Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
        have hltB : inPos t < B := by have := hinPos_lt t; omega
        simp [hltB, Ne.symm hcond.2]
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · -- `inMoveLMove ≼ sumE (inputTape = .neg) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hcond : (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .neg ∧
        inPos t ≠ 0
        · rw [ite_eq_left ht, ite_eq_left hcond, ite_eq_left ⟨ht, hcond.1⟩]
          exact hbitLe_lt ((hinPow_lt t).trans h2Bm2_lt)
        · rw [ite_eq_left ht, ite_eq_right hcond]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `inMoveLClamp ≼ sumE (inputTape = .neg) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hcond : (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .neg ∧
        inPos t = 0
        · rw [ite_eq_left ht, ite_eq_left hcond, ite_eq_left ⟨ht, hcond.1⟩]
          exact hbitLe_lt ((hinPow_lt t).trans h2Bm2_lt)
        · rw [ite_eq_left ht, ite_eq_right hcond]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `inMoveS ≼ sumE (inputTape = .zero) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hcond : (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .zero
        · rw [ite_eq_left ht, ite_eq_left hcond, ite_eq_left ⟨ht, hcond⟩]
          exact hbitLe_lt ((hinPow_lt t).trans h2Bm2_lt)
        · rw [ite_eq_left ht, ite_eq_right hcond]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `inMoveRMove ≼ sumE (inputTape = .pos) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hcond : (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .pos ∧
        inPos t ≠ L + 1
        · rw [ite_eq_left ht, ite_eq_left hcond, ite_eq_left ⟨ht, hcond.1⟩]
          exact hbitLe_lt ((hinPow_lt t).trans h2Bm2_lt)
        · rw [ite_eq_left ht, ite_eq_right hcond]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `inMoveRClamp ≼ sumE (inputTape = .pos) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i _ =>
        ite_lt_of_lt ((hinPow_lt i).trans h2Bm2_lt) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hcond : (tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).inputTape = .pos ∧
        inPos t = L + 1
        · rw [ite_eq_left ht, ite_eq_left hcond, ite_eq_left ⟨ht, hcond.1⟩]
          exact hbitLe_lt ((hinPow_lt t).trans h2Bm2_lt)
        · rw [ite_eq_left ht, ite_eq_right hcond]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `2 * inHead = 4 + M * (...)`
      apply eq_of_digitAt_eq hBpos; intro t
      have h4lt : 4 < M := lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h2mul : digitAt B t (2 * x .inHead) = 2 * digitAt B t (x .inHead) := by
        rw [two_mul, two_mul]
        exact (mod_and_digitAt_add_of_noCarry fun j _ => by
          change digitAt B j (packDigits B (T + 1) _) + digitAt B j (packDigits B (T + 1) _) < M
          rw [digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
          split_ifs
          · have := hinPos_lt j; have : 2 ^ inPos j ≤ 2 ^ (L + 1) :=
              Nat.pow_le_pow_right (by decide) this; omega
          · exact pow_pos (by decide) B).2
      change digitAt B t (2 * x .inHead) = digitAt B t (4 + 2 ^ B * _)
      rw [h2mul, digitAt_const_add_shift h4lt t]
      change 2 * digitAt B t (packDigits B (T + 1) _) = _
      rw [digitAt_packDigits (fun i _ => (hinPow_lt i).trans h2Bm2_lt)]
      cases t with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte]
        have : inPos 0 = 1 := by
          change (tm.initCfg w).inputPos.val = 1; rfl
        rw [this]; norm_num
      | succ t' =>
        rw [ite_eq_right (Nat.succ_ne_zero t'), Nat.add_sub_cancel]
        have hmid (j : ℕ) : digitAt B j (x .inMoveLClamp + x .inMoveS + x .inMoveRClamp) =
            digitAt B j (x .inMoveLClamp) + digitAt B j (x .inMoveS) +
              digitAt B j (x .inMoveRClamp) :=
          digitAt_add3 fun i _ => by
            change digitAt B i (packDigits B T _) + digitAt B i (packDigits B T _) +
              digitAt B i (packDigits B T _) < M
            repeat rw [digitAt_packDigits (fun m _ =>
              ite_lt_of_lt ((hinPow_lt m).trans h2Bm2_lt) (pow_pos (by decide) B))]
            have hle : 2 ^ inPos i ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (hinPos_lt i)
            split_ifs <;> omega
        have h32 : 32 * 2 ^ (L + 1) < M := by
          have : 32 * 2 ^ (L + 1) = 2 ^ (L + 6) := by
            have : 32 = 2 ^ 5 := rfl; rw [this, ← pow_add]; congr 1; omega
          rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        rw [digitAt_linComb3
          (fun j _ => by
            change 8 * digitAt B j (packDigits B T _) < M
            rw [digitAt_packDigits (fun m _ =>
              ite_lt_of_lt ((hinPow_lt m).trans h2Bm2_lt) (pow_pos (by decide) B))]
            have hle : 2 ^ inPos j ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (hinPos_lt j)
            split_ifs <;> omega)
          (fun j _ => by
            change 8 * digitAt B j (x .inMoveLClamp + x .inMoveS + x .inMoveRClamp) < M
            rw [hmid j]
            change 8 * (digitAt B j (packDigits B T _) + digitAt B j (packDigits B T _) +
              digitAt B j (packDigits B T _)) < M
            repeat rw [digitAt_packDigits (fun m _ =>
              ite_lt_of_lt ((hinPow_lt m).trans h2Bm2_lt) (pow_pos (by decide) B))]
            have hle : 2 ^ inPos j ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (hinPos_lt j)
            split_ifs <;> omega)
          (fun j _ => by
            change 8 * digitAt B j (packDigits B T _) < M
            rw [digitAt_packDigits (fun m _ =>
              ite_lt_of_lt ((hinPow_lt m).trans h2Bm2_lt) (pow_pos (by decide) B))]
            have hle : 2 ^ inPos j ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by decide) (hinPos_lt j)
            split_ifs <;> omega)]
        change 2 * (if t' + 1 < T + 1 then 2 ^ inPos (t' + 1) else 0) =
          digitAt B t' (x .inMoveLMove) +
          2 * digitAt B t' (x .inMoveLClamp + x .inMoveS + x .inMoveRClamp) +
          4 * digitAt B t' (x .inMoveRMove)
        rw [hmid t']
        change 2 * (if t' + 1 < T + 1 then _ else _) =
          digitAt B t' (packDigits B T _) +
          2 * (digitAt B t' (packDigits B T _) + digitAt B t' (packDigits B T _) +
            digitAt B t' (packDigits B T _)) + 4 * digitAt B t' (packDigits B T _)
        repeat rw [digitAt_packDigits (fun m _ =>
          ite_lt_of_lt ((hinPow_lt m).trans h2Bm2_lt) (pow_pos (by decide) B))]
        by_cases ht' : t' < T
        · have hst := MultiTapeTM.step_inputPos_of_state (tm := tm) (hcfg_state ht')
          have hnext_pos : inPos (t' + 1) =
              (moveInputPos (cfg t').inputPos
                (tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).inputTape).val := by
            dsimp [inPos, cfg, keyAt]; rw [runFrom_succ]; exact congrArg Fin.val hst
          rw [ite_eq_left (by omega), ite_eq_left ht', ite_eq_left ht', ite_eq_left ht',
            ite_eq_left ht', ite_eq_left ht',
            hnext_pos]
          cases hmv : (tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).inputTape
          · -- `.zero`
            change 2 * 2 ^ (moveInputPos (cfg t').inputPos 0).val = _
            rw [moveInputPos_zero]; simp [inPos]
          · -- `.neg`
            by_cases h0 : inPos t' = 0
            · have hc0 : (cfg t').inputPos = 0 := Fin.ext h0
              rw [hc0]
              change 2 * 2 ^ (moveInputPos 0 (-1)).val = _
              rw [moveInputPos_leftBoundary, Fin.val_zero]; simp [h0]
            · have hc0 : (cfg t').inputPos ≠ 0 := fun hz => h0 (congrArg Fin.val hz)
              rw [moveInputPos_neg_of_ne_left _ hc0]
              have hpos : 1 ≤ inPos t' := Nat.pos_of_ne_zero h0
              have hpow : 2 ^ inPos t' = 2 * 2 ^ (inPos t' - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel hpos]
              simp [h0, inPos, hpow]
          · -- `.pos`
            by_cases hR : inPos t' = L + 1
            · have hcR : (cfg t').inputPos = ⟨w.length + 1, by omega⟩ := Fin.ext hR
              rw [hcR]
              change 2 * 2 ^ (moveInputPos ⟨w.length + 1, by omega⟩ 1).val = _
              rw [moveInputPos_rightBoundary]; simp [hR, L]
            · rw [moveInputPos_pos_of_ne_right _ hR]
              simp [hR, inPos, pow_succ']; ring
        · simp [ht', show ¬ (t' + 1 < T + 1) by omega]
  -- (3) Verify `R_workTape r` for each work tape `r : Fin k`.
  · intro r _
    have h8w : 8 * 2 ^ (2 * T + 3) < M := by
      have : 8 * 2 ^ (2 * T + 3) = 2 ^ (2 * T + 6) := by
        have : 8 = 2 ^ 3 := rfl; rw [this, ← pow_add]; congr 1; omega
      rw [this]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    have hwPow_lt_M {t : ℕ} (ht : t ≤ T) : 2 ^ wPos r t < M :=
      (hwPow_lt r ht).trans h2Bm2_lt
    have hcell_lt (b : Bool) (t : ℕ) : wCell r b t < M := cellMask_lt B _
    have hupd_b (b : Bool) : x (.workCell r b) =
        2 ^ B * (x (.workCellPrev r b) - x (.workRead r (some b)) +
          x (.workWrite r (some b))) := by
      have hread_le : BitLe (x (.workRead r (some b))) (x (.workCellPrev r b)) := by
        rw [bitLe_iff_forall_digitAt hBpos]; intro t
        change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
        rw [digitAt_packDigits (fun i hi =>
          ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
          digitAt_packDigits (fun i _ => hcell_lt b i)]
        by_cases ht : t < T
        · rw [ite_eq_left ht, ite_eq_left ht]
          split_ifs with hs
          · intro i hi; rw [Nat.testBit_two_pow] at hi; have : wPos r t = i := by simpa using hi
            subst this
            rw [testBit_cellMask,
              ite_eq_left (by have := (hwPos_bd r (t := t) (by omega)).2; omega)]
            have hz : (wPos r t : ℤ) - (S : ℤ) = (cfg t).workTapePos r := by
              have := (workTape_bounds tm w t r).1; dsimp only [wPos, cfg]; omega
            rw [hz]; exact decide_eq_true hs
          · exact bitLe_zero_left _
        · rw [ite_eq_right ht]; exact bitLe_zero_left _
      have hdisj_rw : ∀ i, ¬ ((x (.workCellPrev r b) - x (.workRead r (some b))).testBit i = true ∧
          (x (.workWrite r (some b))).testBit i = true) := fun i ⟨h1, h2⟩ => by
        rw [testBit_sub_of_bitLe hread_le] at h1
        have h1' := Bool.and_eq_true _ _ |>.mp h1
        rw [testBit_eq_digitAt_testBit hBpos] at h1' h2
        change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true at h2
        rw [digitAt_packDigits (fun j hj =>
          ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))] at h2
        split_ifs at h2 with ht hws
        · rw [Nat.testBit_two_pow] at h2
          have hmod : wPos r (i / B) = i % B := by simpa using h2
          have hz : ((i % B : ℕ) : ℤ) - (S : ℤ) = (cfg (i / B)).workTapePos r := by
            rw [← hmod]; have := (workTape_bounds tm w (i / B) r).1; dsimp only [wPos, cfg]; omega
          have hcp : (digitAt B (i / B) (x (.workCellPrev r b))).testBit (i % B) = true := h1'.1
          change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true at hcp
          rw [digitAt_packDigits (fun j _ => hcell_lt b j), ite_eq_left ht, testBit_cellMask,
            ite_eq_left (Nat.mod_lt i hBpos), decide_eq_true_eq, hz] at hcp
          change (cfg (i / B)).workTapeSymbols r = some b at hcp
          have hr1 : (digitAt B (i / B) (x (.workRead r (some b)))).testBit (i % B) = true := by
            change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true
            rw [digitAt_packDigits (fun j hj =>
              ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
              ite_eq_left ht, ite_eq_left hcp, hmod, Nat.testBit_two_pow]; simp
          have hnr := h1'.2
          rw [testBit_eq_digitAt_testBit hBpos, hr1] at hnr; simp at hnr
        · simp at h2
        · simp at h2
      apply eq_of_digitAt_eq hBpos; intro t
      change digitAt B t (packDigits B (T + 1) _) = digitAt B t (2 ^ B * _)
      rw [digitAt_packDigits (fun i _ => hcell_lt b i), digitAt_mul_two_pow]
      cases t with
      | zero =>
        rw [ite_eq_left rfl, ite_eq_left (Nat.zero_lt_succ T)]
        apply Nat.eq_of_testBit_eq; intro j
        rw [testBit_cellMask]
        have hwt0 : (cfg 0).workTapes r ((j : ℤ) - (S : ℤ)) = none := rfl
        simp [hwt0]
      | succ t' =>
        rw [ite_eq_right (Nat.succ_ne_zero t'), Nat.add_sub_cancel]
        apply Nat.eq_of_testBit_eq; intro j
        rw [testBit_digitAt]
        by_cases hjB : j < B
        · have hb1 : (x (.workCellPrev r b)).testBit (t' * B + j) =
              (digitAt B t' (x (.workCellPrev r b))).testBit j := by
            rw [testBit_digitAt]; simp [hjB]
          have hb2 : (x (.workRead r (some b))).testBit (t' * B + j) =
              (digitAt B t' (x (.workRead r (some b)))).testBit j := by
            rw [testBit_digitAt]; simp [hjB]
          have hb3 : (x (.workWrite r (some b))).testBit (t' * B + j) =
              (digitAt B t' (x (.workWrite r (some b)))).testBit j := by
            rw [testBit_digitAt]; simp [hjB]
          rw [ite_eq_left hjB, testBit_add_of_disjoint hdisj_rw, testBit_sub_of_bitLe hread_le,
            hb1, hb2, hb3]
          change _ = (((digitAt B t' (packDigits B T _)).testBit j &&
              !(digitAt B t' (packDigits B T _)).testBit j) ||
            (digitAt B t' (packDigits B T _)).testBit j)
          rw [digitAt_packDigits (fun i _ => hcell_lt b i),
            digitAt_packDigits (fun i hi =>
              ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
            digitAt_packDigits (fun i hi =>
              ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
          by_cases ht' : t' < T
          · rw [ite_eq_left (by omega), ite_eq_left ht', ite_eq_left ht', ite_eq_left ht',
              testBit_cellMask, testBit_cellMask, ite_eq_left hjB, ite_eq_left hjB]
            have hstep_wt := MultiTapeTM.step_workTapes_of_state (tm := tm) (hcfg_state ht') r
            have hpr_z : (j : ℤ) - (S : ℤ) = (cfg t').workTapePos r ↔ j = wPos r t' := by
              have := (workTape_bounds tm w t' r).1; dsimp only [wPos, cfg]; omega
            by_cases hj : j = wPos r t'
            · subst hj
              have hz : ((wPos r t' : ℕ) : ℤ) - (S : ℤ) = (cfg t').workTapePos r :=
                hpr_z.mpr rfl
              have hnext_val : (cfg (t' + 1)).workTapes r ((wPos r t' : ℕ) - (S : ℤ)) =
                  writeSym tm (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2 r := by
                have hcfgs : cfg (t' + 1) = tm.step (cfg t') := runFrom_succ _ _ _
                rw [hcfgs, hstep_wt, hz]
                cases hopt : ((tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).workTapes r).1 with
                | none =>
                  rw [writeSym_of_none tm hopt]; simp [keyAt, Cfg.workTapeSymbols]
                | some s =>
                  rw [writeSym_of_some tm hopt]; simp
              rw [hnext_val, hz]
              by_cases hcb : (cfg t').workTapeSymbols r = some b <;>
                by_cases hwb : writeSym tm (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2 r = some b
              all_goals
                simp only [Cfg.workTapeSymbols] at hcb
                simp [hcb, hwb, Cfg.workTapeSymbols]
            · have hne_z : (j : ℤ) - (S : ℤ) ≠ (cfg t').workTapePos r := mt hpr_z.mp hj
              have hnext_val : (cfg (t' + 1)).workTapes r ((j : ℤ) - (S : ℤ)) =
                  (cfg t').workTapes r ((j : ℤ) - (S : ℤ)) := by
                have hcfgs : cfg (t' + 1) = tm.step (cfg t') := runFrom_succ _ _ _
                rw [hcfgs, hstep_wt]
                cases hopt : ((tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).workTapes r).1
                · rfl
                · simp [Function.update_of_ne hne_z]
              rw [hnext_val]
              have h1 : (if (cfg t').workTapeSymbols r =
                some b then 2 ^ wPos r t' else 0).testBit j =
                  false := by
                split_ifs
                · rw [Nat.testBit_two_pow]; simp [Ne.symm hj]
                · exact Nat.zero_testBit j
              have h2 : (if writeSym tm (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2 r = some b
                  then 2 ^ wPos r t' else 0).testBit j = false := by
                split_ifs
                · rw [Nat.testBit_two_pow]; simp [Ne.symm hj]
                · exact Nat.zero_testBit j
              simp [h1, h2]
          · simp [ht', show ¬ (t' + 1 < T + 1) by omega]
        · rw [ite_eq_right hjB]
          split_ifs
          · rw [testBit_cellMask, ite_eq_right hjB]
          · simp
    refine ⟨⟨hpack_split _, ?_, ?_, ?_⟩,
      ⟨fun b _ => ⟨hpack_split _, ?_, ?_⟩, ?_, ?_, fun s _ => ⟨?_, ?_⟩, ?_, ?_, ?_,
       ?_, fun s _ => ⟨?_, ?_⟩, ?_, ?_, ?_, fun m _ => ⟨?_, ?_⟩, ?_⟩⟩
    · -- `workHeadPrev r ≼ Uprev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t ((2 ^ B) ^ T - 1))
      rw [digitAt_packDigits (fun i hi => hwPow_lt_M (by omega)),
        digitAt_two_pow_sub_one_mul hBpos]
      split_ifs with ht
      · exact hbitLe_lt (hwPow_lt_M (by omega))
      · exact bitLe_zero_left 0
    · -- `workHeadLast r ≼ Ulast`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (2 ^ wPos r T * M ^ T)) (digitAt B t ((2 ^ B) ^ T * (2 ^ B - 1)))
      rw [hdig_last (hwPow_lt_M le_rfl), digitAt_lastMask hBpos]
      split_ifs
      · exact hbitLe_lt (hwPow_lt_M le_rfl)
      · exact bitLe_zero_left 0
    · -- `workHead r ≼ Uhalf`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B (T + 1) _))
        (digitAt B t ((((2 ^ B) ^ T - 1) / (2 ^ B - 1) + (2 ^ B) ^ T) * (2 ^ (B - 2) - 1)))
      rw [digitAt_packDigits (fun i hi => hwPow_lt_M (by omega)), digitAt_uhalf hB2]
      split_ifs with ht
      · exact hbitLe_pow_sub (by have := (hwPos_bd r (t := t) (by omega)).2; omega)
      · exact bitLe_zero_left 0
    · -- `workCellPrev r b ≼ Uprev`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t ((2 ^ B) ^ T - 1))
      rw [digitAt_packDigits (fun i _ => hcell_lt b i), digitAt_two_pow_sub_one_mul hBpos]
      split_ifs
      · exact hbitLe_lt (hcell_lt b t)
      · exact bitLe_zero_left 0
    · -- `workCellLast r b ≼ Ulast`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (wCell r b T * M ^ T)) (digitAt B t ((2 ^ B) ^ T * (2 ^ B - 1)))
      rw [hdig_last (hcell_lt b T), digitAt_lastMask hBpos]
      split_ifs
      · exact hbitLe_lt (hcell_lt b T)
      · exact bitLe_zero_left 0
    · -- `workCellPrev r false ≼ Uprev - workCellPrev r true`
      have hCT_le : BitLe (x (.workCellPrev r true)) (Uprev_fn (Sum.elim v₀ x)) := by
        rw [bitLe_iff_forall_digitAt hBpos]; intro t
        change BitLe (digitAt B t (packDigits B T _)) (digitAt B t ((2 ^ B) ^ T - 1))
        rw [digitAt_packDigits (fun i _ => hcell_lt true i), digitAt_two_pow_sub_one_mul hBpos]
        split_ifs
        · exact hbitLe_lt (hcell_lt true t)
        · exact bitLe_zero_left 0
      change BitLe _ (Uprev_fn (Sum.elim v₀ x) - x (.workCellPrev r true))
      rw [bitLe_sub_iff hCT_le]
      refine ⟨?_, fun i ⟨hF, hT'⟩ => ?_⟩
      · rw [bitLe_iff_forall_digitAt hBpos]; intro t
        change BitLe (digitAt B t (packDigits B T _)) (digitAt B t ((2 ^ B) ^ T - 1))
        rw [digitAt_packDigits (fun i _ => hcell_lt false i), digitAt_two_pow_sub_one_mul hBpos]
        split_ifs
        · exact hbitLe_lt (hcell_lt false t)
        · exact bitLe_zero_left 0
      · rw [testBit_eq_digitAt_testBit hBpos] at hF hT'
        change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true at hF hT'
        rw [digitAt_packDigits (fun j _ => hcell_lt false j)] at hF
        rw [digitAt_packDigits (fun j _ => hcell_lt true j)] at hT'
        split_ifs at hF hT' with ht
        · rw [testBit_cellMask] at hF hT'
          simp only [Nat.mod_lt i hBpos, ↓reduceIte, decide_eq_true_eq] at hF hT'
          rw [hF] at hT'; simp at hT'
        · simp at hF
    · -- `workHeadPrev = workRead none + workRead false + workRead true`
      apply eq_of_digitAt_eq hBpos; intro t
      change digitAt B t (packDigits B T _) =
        digitAt B t (packDigits B T _ + packDigits B T _ + packDigits B T _)
      rw [digitAt_packDigits (fun i hi => hwPow_lt_M (by omega)),
        digitAt_add3 (fun j _ => by
          repeat rw [digitAt_packDigits (fun i hi =>
            ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
          by_cases hj : j < T
          · have hle : 2 ^ wPos r j ≤ 2 ^ (2 * T + 3) :=
              Nat.pow_le_pow_right (by decide) (hwPos_bd r (by omega)).2
            split_ifs <;> omega
          · simp [hj])]
      repeat rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
      by_cases ht : t < T
      · cases (cfg t).workTapeSymbols r with
        | none => simp [ht]
        | some b => cases b <;> simp [ht]
      · simp [ht]
    · -- `workRead r s ≼ workHeadPrev r`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        digitAt_packDigits (fun i hi => hwPow_lt_M (by omega))]
      split_ifs
      · exact bitLe_refl _
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · -- `workRead r s ≼ sumE (work r = s) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hs : (cfg t).workTapeSymbols r = s
        · rw [ite_eq_left ht, ite_eq_left hs, ite_eq_left ⟨ht,
          hs⟩]; exact hbitLe_lt (hwPow_lt_M (by omega))
        · rw [ite_eq_left ht, ite_eq_right hs]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `workRead r (some false) ≼ workCellPrev r false`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        digitAt_packDigits (fun i _ => hcell_lt false i)]
      by_cases ht : t < T
      · rw [ite_eq_left ht, ite_eq_left ht]
        split_ifs with hs
        · intro i hi; rw [Nat.testBit_two_pow] at hi; have : wPos r t = i := by simpa using hi
          subst this
          rw [testBit_cellMask, ite_eq_left (by have := (hwPos_bd r (t := t) (by omega)).2; omega)]
          have hz : (wPos r t : ℤ) - (S : ℤ) = (cfg t).workTapePos r := by
            have := (workTape_bounds tm w t r).1; dsimp only [wPos, cfg]; omega
          rw [hz]; exact decide_eq_true hs
        · exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `workRead r (some true) ≼ workCellPrev r true`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        digitAt_packDigits (fun i _ => hcell_lt true i)]
      by_cases ht : t < T
      · rw [ite_eq_left ht, ite_eq_left ht]
        split_ifs with hs
        · intro i hi; rw [Nat.testBit_two_pow] at hi; have : wPos r t = i := by simpa using hi
          subst this
          rw [testBit_cellMask, ite_eq_left (by have := (hwPos_bd r (t := t) (by omega)).2; omega)]
          have hz : (wPos r t : ℤ) - (S : ℤ) = (cfg t).workTapePos r := by
            have := (workTape_bounds tm w t r).1; dsimp only [wPos, cfg]; omega
          rw [hz]; exact decide_eq_true hs
        · exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `workRead r none ≼ Uprev - (workCellPrev r false + workCellPrev r true)`
      have hdisj_c : ∀ i, ¬ ((x (.workCellPrev r false)).testBit i = true ∧
          (x (.workCellPrev r true)).testBit i = true) := fun i ⟨hF, hT'⟩ => by
        rw [testBit_eq_digitAt_testBit hBpos] at hF hT'
        change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true at hF hT'
        rw [digitAt_packDigits (fun j _ => hcell_lt false j)] at hF
        rw [digitAt_packDigits (fun j _ => hcell_lt true j)] at hT'
        split_ifs at hF hT' with ht
        · rw [testBit_cellMask] at hF hT'
          simp only [Nat.mod_lt i hBpos, ↓reduceIte, decide_eq_true_eq] at hF hT'
          rw [hF] at hT'; simp at hT'
        · simp at hF
      have hcsum_le : BitLe (x (.workCellPrev r false) + x (.workCellPrev r true))
          (Uprev_fn (Sum.elim v₀ x)) := fun i hi => by
        rw [testBit_add_of_disjoint hdisj_c] at hi
        rw [testBit_eq_digitAt_testBit hBpos]
        change (digitAt B (i / B) ((2 ^ B) ^ T - 1)).testBit (i % B) = true
        rw [digitAt_two_pow_sub_one_mul hBpos]
        rcases Bool.or_eq_true_iff.mp hi with h1 | h1 <;>
          (rw [testBit_eq_digitAt_testBit hBpos] at h1;
           change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true at h1;
           rw [digitAt_packDigits (fun j _ => hcell_lt _ j)] at h1;
           split_ifs at h1 with ht;
           · rw [ite_eq_left ht, Nat.testBit_two_pow_sub_one]; simp [Nat.mod_lt i hBpos];
           · simp at h1)
      change BitLe _ (Uprev_fn (Sum.elim v₀ x) - (x (.workCellPrev r false) +
        x (.workCellPrev r true)))
      rw [bitLe_sub_iff hcsum_le]
      refine ⟨?_, fun i ⟨hN, hFT⟩ => ?_⟩
      · rw [bitLe_iff_forall_digitAt hBpos]; intro t
        change BitLe (digitAt B t (packDigits B T _)) (digitAt B t ((2 ^ B) ^ T - 1))
        rw [digitAt_packDigits (fun i hi =>
          ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
          digitAt_two_pow_sub_one_mul hBpos]
        split_ifs with ht
        · exact hbitLe_lt (hwPow_lt_M (by omega))
        · exact bitLe_zero_left _
        · exact bitLe_zero_left _
      · rw [testBit_add_of_disjoint hdisj_c] at hFT
        rw [testBit_eq_digitAt_testBit hBpos] at hN
        change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true at hN
        rw [digitAt_packDigits (fun j hj =>
          ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))] at hN
        split_ifs at hN with ht hs
        · rw [Nat.testBit_two_pow] at hN
          have hmod : wPos r (i / B) = i % B := by simpa using hN
          have hz : ((i % B : ℕ) : ℤ) - (S : ℤ) = (cfg (i / B)).workTapePos r := by
            rw [← hmod]; have := (workTape_bounds tm w (i / B) r).1; dsimp only [wPos, cfg]; omega
          rcases Bool.or_eq_true_iff.mp hFT with h1 | h1 <;>
            (rw [testBit_eq_digitAt_testBit hBpos] at h1;
             change (digitAt B (i / B) (packDigits B T _)).testBit (i % B) = true at h1;
             rw [digitAt_packDigits (fun j _ => hcell_lt _ j), ite_eq_left ht, testBit_cellMask,
               ite_eq_left (Nat.mod_lt i hBpos), decide_eq_true_eq, hz] at h1;
             change (cfg (i / B)).workTapeSymbols r = some _ at h1;
             rw [hs] at h1; simp at h1)
        · simp at hN
        · simp at hN
    · -- `workHeadPrev = workWrite none + workWrite false + workWrite true`
      apply eq_of_digitAt_eq hBpos; intro t
      change digitAt B t (packDigits B T _) =
        digitAt B t (packDigits B T _ + packDigits B T _ + packDigits B T _)
      rw [digitAt_packDigits (fun i hi => hwPow_lt_M (by omega)),
        digitAt_add3 (fun j _ => by
          repeat rw [digitAt_packDigits (fun i hi =>
            ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
          by_cases hj : j < T
          · have hle : 2 ^ wPos r j ≤ 2 ^ (2 * T + 3) :=
              Nat.pow_le_pow_right (by decide) (hwPos_bd r (by omega)).2
            split_ifs <;> omega
          · simp [hj])]
      repeat rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
      by_cases ht : t < T
      · cases writeSym tm (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2 r with
        | none => simp [ht]
        | some b => cases b <;> simp [ht]
      · simp [ht]
    · -- `workWrite r s ≼ workHeadPrev r`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        digitAt_packDigits (fun i hi => hwPow_lt_M (by omega))]
      split_ifs
      · exact bitLe_refl _
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · -- `workWrite r s ≼ sumE (writeSym r = s) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hs : writeSym tm (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2 r = s
        · rw [ite_eq_left ht, ite_eq_left hs, ite_eq_left ⟨ht,
          hs⟩]; exact hbitLe_lt (hwPow_lt_M (by omega))
        · rw [ite_eq_left ht, ite_eq_right hs]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · exact hupd_b false
    · exact hupd_b true
    · -- `workHeadPrev = workMove neg + workMove zero + workMove pos`
      apply eq_of_digitAt_eq hBpos; intro t
      change digitAt B t (packDigits B T _) =
        digitAt B t (packDigits B T _ + packDigits B T _ + packDigits B T _)
      rw [digitAt_packDigits (fun i hi => hwPow_lt_M (by omega)),
        digitAt_add3 (fun j _ => by
          repeat rw [digitAt_packDigits (fun i hi =>
            ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
          by_cases hj : j < T
          · have hle : 2 ^ wPos r j ≤ 2 ^ (2 * T + 3) :=
              Nat.pow_le_pow_right (by decide) (hwPos_bd r (by omega)).2
            split_ifs <;> omega
          · simp [hj])]
      repeat rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
      by_cases ht : t < T
      · cases ((tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).workTapes r).2 <;> simp [ht]
      · simp [ht]
    · -- `workMove r m ≼ workHeadPrev r`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (packDigits B T _))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        digitAt_packDigits (fun i hi => hwPow_lt_M (by omega))]
      split_ifs
      · exact bitLe_refl _
      · exact bitLe_zero_left _
      · exact bitLe_zero_left _
    · -- `workMove r m ≼ sumE (move r = m) * (M - 1)`
      rw [bitLe_iff_forall_digitAt hBpos]; intro t
      change BitLe (digitAt B t (packDigits B T _)) (digitAt B t (sumE _ (Sum.elim v₀ x) * (M - 1)))
      rw [digitAt_packDigits (fun i hi =>
        ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B)),
        hmaskE_x]
      by_cases ht : t < T
      · by_cases hm : ((tm.tr (keyAt t).1 (keyAt t).2.1 (keyAt t).2.2).workTapes r).2 = m
        · rw [ite_eq_left ht, ite_eq_left hm, ite_eq_left ⟨ht,
          hm⟩]; exact hbitLe_lt (hwPow_lt_M (by omega))
        · rw [ite_eq_left ht, ite_eq_right hm]; exact bitLe_zero_left _
      · rw [ite_eq_right ht]; exact bitLe_zero_left _
    · -- `2 * workHead r = 2 * 2^S + M * (...)`
      apply eq_of_digitAt_eq hBpos; intro t
      have h2S : 2 * 2 ^ S < M := by
        rw [← pow_succ']; exact Nat.pow_lt_pow_right (by decide) (by omega)
      have h2mul : digitAt B t (2 * x (.workHead r)) = 2 * digitAt B t (x (.workHead r)) := by
        rw [two_mul, two_mul]
        exact (mod_and_digitAt_add_of_noCarry fun j _ => by
          change digitAt B j (packDigits B (T + 1) _) + digitAt B j (packDigits B (T + 1) _) < M
          rw [digitAt_packDigits (fun i hi => hwPow_lt_M (by omega))]
          split_ifs with hj
          · have hle : 2 ^ wPos r j ≤ 2 ^ (2 * T + 3) :=
              Nat.pow_le_pow_right (by decide) (hwPos_bd r (t := j) (by omega)).2
            omega
          · exact pow_pos (by decide) B).2
      change digitAt B t (2 * x (.workHead r)) = digitAt B t (2 * 2 ^ S + 2 ^ B * _)
      rw [h2mul, digitAt_const_add_shift h2S t]
      change 2 * digitAt B t (packDigits B (T + 1) _) = _
      rw [digitAt_packDigits (fun i hi => hwPow_lt_M (by omega))]
      cases t with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte]
        have : wPos r 0 = S := by
          change ((S : ℤ) + (tm.initCfg w).workTapePos r).toNat = S; simp [MultiTapeNTM.initCfg]
        rw [this]
      | succ t' =>
        rw [ite_eq_right (Nat.succ_ne_zero t'), Nat.add_sub_cancel]
        rw [digitAt_linComb3
          (fun j _ => by
            change 8 * digitAt B j (packDigits B T _) < M
            rw [digitAt_packDigits (fun i hi =>
              ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
            by_cases hj : j < T
            · have hle : 2 ^ wPos r j ≤ 2 ^ (2 * T + 3) :=
                Nat.pow_le_pow_right (by decide) (hwPos_bd r (t := j) (by omega)).2
              split_ifs <;> omega
            · simp only [hj, ↓reduceIte, mul_zero]; exact pow_pos (by decide) B)
          (fun j _ => by
            change 8 * digitAt B j (packDigits B T _) < M
            rw [digitAt_packDigits (fun i hi =>
              ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
            by_cases hj : j < T
            · have hle : 2 ^ wPos r j ≤ 2 ^ (2 * T + 3) :=
                Nat.pow_le_pow_right (by decide) (hwPos_bd r (t := j) (by omega)).2
              split_ifs <;> omega
            · simp only [hj, ↓reduceIte, mul_zero]; exact pow_pos (by decide) B)
          (fun j _ => by
            change 8 * digitAt B j (packDigits B T _) < M
            rw [digitAt_packDigits (fun i hi =>
              ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
            by_cases hj : j < T
            · have hle : 2 ^ wPos r j ≤ 2 ^ (2 * T + 3) :=
                Nat.pow_le_pow_right (by decide) (hwPos_bd r (t := j) (by omega)).2
              split_ifs <;> omega
            · simp only [hj, ↓reduceIte, mul_zero]; exact pow_pos (by decide) B)]
        change 2 * (if t' + 1 < T + 1 then _ else _) =
          digitAt B t' (packDigits B T _) + 2 * digitAt B t' (packDigits B T _) +
            4 * digitAt B t' (packDigits B T _)
        repeat rw [digitAt_packDigits (fun i hi =>
          ite_lt_of_lt (hwPow_lt_M (by omega)) (pow_pos (by decide) B))]
        by_cases ht' : t' < T
        · have hst := MultiTapeTM.step_workTapePos_of_state (tm := tm) (hcfg_state ht') r
          have hbd : ((cfg t').workTapePos r).natAbs ≤ t' := (workTape_bounds tm w t' r).1
          rw [ite_eq_left (by omega), ite_eq_left ht', ite_eq_left ht', ite_eq_left ht']
          cases hmv : ((tm.tr (keyAt t').1 (keyAt t').2.1 (keyAt t').2.2).workTapes r).2
          · have hnext : wPos r (t' + 1) = wPos r t' := by
              have hcfgs : cfg (t' + 1) = tm.step (cfg t') := runFrom_succ _ _ _
              dsimp only [wPos]; rw [hcfgs, hst]
              dsimp [keyAt] at hmv; rw [hmv]; simp [SignType.cast]
            simp [hnext]
          · have hnext : wPos r (t' + 1) = wPos r t' - 1 := by
              have hcfgs : cfg (t' + 1) = tm.step (cfg t') := runFrom_succ _ _ _
              dsimp only [wPos]; rw [hcfgs, hst]
              dsimp [keyAt] at hmv; rw [hmv]; simp [SignType.cast]
              have hS : S = T + 3 := rfl; omega
            have hpos : 1 ≤ wPos r t' := by have := (hwPos_bd r (t := t') (by omega)).1; omega
            have hpow : 2 ^ wPos r t' = 2 * 2 ^ (wPos r t' - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            simp [hnext, hpow]
          · have hnext : wPos r (t' + 1) = wPos r t' + 1 := by
              have hcfgs : cfg (t' + 1) = tm.step (cfg t') := runFrom_succ _ _ _
              dsimp only [wPos]; rw [hcfgs, hst]
              dsimp [keyAt] at hmv; rw [hmv]; simp [SignType.cast]
              have hS : S = T + 3 := rfl; omega
            simp [hnext, pow_succ']; ring
        · simp [ht', show ¬ (t' + 1 < T + 1) by omega]


/-- **Any finite-state binary multi-tape Turing machine has a Diophantine halting set** under
the leading-`1` binary word encoding `wordToNat`. -/
theorem dioph_halts_multiTapeTM {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) :
    Dioph {v : Fin 1 → ℕ | ∃ w : List Bool, wordToNat w = v 0 ∧ tm.Halts w} := by
  have : Fintype State := Fintype.ofFinite State
  refine Dioph.ext (Dioph.ex_dioph (dioph_tmDiophSet tm)) fun v₀ => ?_
  constructor
  · rintro ⟨x, hx⟩; exact tmDiophSet_sound tm v₀ x hx
  · rintro ⟨w, hw, hhalts⟩; exact tmDiophSet_complete tm v₀ w hw hhalts

/-! ### Universal halting binary multi-tape Turing machine -/

/-- A fixed finite-state binary `MultiTapeTM` halts on `w` iff `w ∈ selfHaltingProblem`. -/
theorem exists_universal_halting_multiTapeTM :
    ∃ (k : ℕ) (State : Type) (_ : Fintype State) (tm : MultiTapeTM k Bool State),
      ∀ w : List Bool, tm.Halts w ↔ w ∈ selfHaltingProblem := by
  have hdec : ComputableInPolyTime decodeDesc encBits eDesc := by
    obtain ⟨d, e, h⟩ := exists_computableInDegree_decodeDesc
    exact h.computableInPolyTime
  have heBit : ComputableInPolyTime (fun b : Bool => eBit b) encBool encUnary :=
    ComputableInPolyTime.of_finite (fun b : Bool => eBit b)
  have hmap : ComputableInPolyTime (fun w : List Bool => w.map eBit) encBits (encList encUnary) :=
    (ComputableInPolyTime.map heBit).comp (bits_encList_polyTime encBool).1
  let initLoop (w : List Bool) : Option Ctx :=
    some ((decodeDesc w, w.map eBit), Universal.init (decodeDesc w))
  let stepLoop : Option Ctx → Option Ctx
    | none => none
    | some ctx =>
      if ctx.cfg.state.isNone then none
      else some ((ctx.desc, ctx.input), (Universal.step ctx.desc ctx.input ctx.cfg).1)
  let finLoop (_ : Option Ctx) : List Bool := []
  have hinit : ComputableInPolyTime initLoop encBits (encOption eCtx) := by
    have h1 : ComputableInPolyTime (fun w : List Bool => (decodeDesc w, w.map eBit))
        encBits (encPair eDesc (encList encUnary)) := hdec.prod hmap
    have h2 : ComputableInPolyTime (fun w : List Bool => Universal.init (decodeDesc w))
        encBits eCfg := computableInPolyTime_init.comp hdec
    exact (ComputableInPolyTime.optionSome eCtx).comp (h1.prod h2)
  have hstep : ComputableInPolyTime stepLoop (encOption eCtx) (encOption eCtx) := by
    let body (ctx : Ctx) : Option Ctx :=
      if ctx.cfg.state.isNone then none
      else some ((ctx.desc, ctx.input), (Universal.step ctx.desc ctx.input ctx.cfg).1)
    have hisNone : ComputableInPolyTime (fun ctx : Ctx => ctx.cfg.state.isNone) eCtx encBool := by
      have hstate : ComputableInPolyTime (fun ctx : Ctx => ctx.cfg.state) eCtx eSym :=
        (eCfg_state_polyTime .id').comp (ComputableInPolyTime.snd' .id')
      exact (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.optionIsSome hstate)).of_enc_eq fun ctx => by
          cases hst : ctx.cfg.state <;> simp [hst]
    have hnext : ComputableInPolyTime
        (fun ctx : Ctx => some ((ctx.desc, ctx.input),
          (Universal.step ctx.desc ctx.input ctx.cfg).1))
        eCtx (encOption eCtx) :=
      (ComputableInPolyTime.optionSome eCtx).comp
        ((ComputableInPolyTime.fst' .id').prod (computableInPolyTime_step.fst'))
    have hbody : ComputableInPolyTime body eCtx (encOption eCtx) :=
      ComputableInPolyTime.ite' hisNone (ComputableInPolyTime.const none) hnext
    have hstep' : ComputableInPolyTime
        (fun o : Option Ctx => o.elim none body) (encOption eCtx) (encOption eCtx) :=
      ComputableInPolyTime.optionElimWithInput
        .id'
        (ComputableInPolyTime.const none)
        (hbody.comp (ComputableInPolyTime.snd' .id'))
    exact hstep'.of_enc_eq fun o => by cases o <;> rfl
  have hfin : ComputableInPolyTime finLoop (encOption eCtx) encBits :=
    ComputableInPolyTime.const []
  obtain ⟨k, State, hFin, tm, c, d, hterm, hdiv⟩ :=
    exists_partial_iterateWhile hinit hstep hfin
  have : Fintype State := Fintype.ofFinite State
  refine ⟨k, State, inferInstance, tm, fun w => ?_⟩
  set descW := decodeDesc w
  set inpW := w.map eBit
  have hrun_eq : ∀ n, (∀ m < n, (Universal.run descW inpW m).state.isNone = false) →
      stepLoop^[n] (initLoop w) = some ((descW, inpW), Universal.run descW inpW n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hlt
      rw [Function.iterate_succ_apply', ih fun m hm => hlt m (Nat.lt_succ_of_lt hm)]
      have hnot : (Universal.run descW inpW n).state.isNone = false := hlt n (Nat.lt_succ_self n)
      simp only [stepLoop, Ctx.cfg, Ctx.desc, Ctx.input, hnot, Bool.false_eq_true, ↓reduceIte]
      rw [Universal.run_succ]
  have hnone_enc : encOption eCtx none = [] := OptionEncoding.none_eq eCtx
  have hsome_ne (ctx : Ctx) : encOption eCtx (some ctx) ≠ [] := fun h => by
    cases (encOption eCtx).injective (h.trans hnone_enc.symm)
  rw [mem_selfHaltingProblem, Desc.Halts]
  constructor
  · intro hhalts
    by_contra hnot
    push Not at hnot
    have hfalse : ∀ m, (Universal.run descW inpW m).state.isNone = false := fun m => by
      have hm := hnot m
      cases hst : (Universal.run descW inpW m).state.isNone
      · rfl
      · exact absurd hst hm
    have hne : ∀ n, encOption eCtx (stepLoop^[n + 1] (initLoop w)) ≠ [] := fun n => by
      rw [hrun_eq (n + 1) fun m _ => hfalse m]
      exact hsome_ne _
    exact hdiv w hne hhalts
  · rintro ⟨t, ht⟩
    have hex : ∃ n, (Universal.run descW inpW n).state.isNone = true := ⟨t, ht⟩
    classical
    let r := Nat.find hex
    have hr : (Universal.run descW inpW r).state.isNone = true := Nat.find_spec hex
    have hmin : ∀ m < r, (Universal.run descW inpW m).state.isNone = false := fun m hm => by
      have hne := Nat.find_min hex hm
      cases hst : (Universal.run descW inpW m).state.isNone <;> simp_all
    let s := (Finset.range (r + 1)).image fun n =>
      (encOption eCtx (stepLoop^[n] (initLoop w))).length
    let l := s.max' (Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero r)) _)
    have hl : ∀ n ≤ r, (encOption eCtx (stepLoop^[n] (initLoop w))).length ≤ l := fun n hn =>
      Finset.le_max' s _
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
    have hne : ∀ n < r, encOption eCtx (stepLoop^[n + 1] (initLoop w)) ≠ [] := fun n hn => by
      rw [hrun_eq (n + 1) fun m hm => hmin m (lt_of_lt_of_le hm hn)]
      exact hsome_ne _
    have hnil : encOption eCtx (stepLoop^[r + 1] (initLoop w)) = [] := by
      rw [Function.iterate_succ_apply', hrun_eq r hmin]
      simp only [stepLoop, Ctx.cfg, hr, ↓reduceIte, hnone_enc]
    exact (hterm w r l hl hne hnil).1.halts

/-- **`selfHaltingProblem` (under `wordToNat`) is Diophantine.** -/
theorem dioph_selfHaltingProblem :
    Dioph {v : Fin 1 → ℕ | ∃ w : List Bool, wordToNat w = v 0 ∧ w ∈ selfHaltingProblem} := by
  obtain ⟨k, State, _, tm, htm⟩ := exists_universal_halting_multiTapeTM
  exact Dioph.ext (dioph_halts_multiTapeTM tm) fun v =>
    exists_congr fun w => and_congr_right fun _ => htm w

end Papers.arxiv_2502_00680
