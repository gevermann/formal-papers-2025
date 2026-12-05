module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.LinearTM
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Bit-Indexing, Right-Shift, and Low-Bit Masking

Builds a 2-tape amortized-decrement Turing machine establishing strictly linear-time
(`ComputableInDegree ... 1 1`) computability of `Nat.testBit`, binary right-shift `a / 2 ^ b`,
and low-bit masking `a % 2 ^ b` on binary natural numbers.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Turing Turing.MultiTapeTM

private inductive ShiftMode
  | testBit | shiftRight | takeLow
  deriving DecidableEq

private inductive ShiftState
  | copyTag | copyBit | rewind0 | copyB | rewind1
  | loopCheck | dec | rewindDec | advanceA | emitRest
  deriving DecidableEq

private instance instFiniteShiftState : Finite ShiftState :=
  Finite.of_equiv (Fin 10)
    { toFun := fun i => match i.val with
        | 0 => .copyTag | 1 => .copyBit | 2 => .rewind0 | 3 => .copyB | 4 => .rewind1
        | 5 => .loopCheck | 6 => .dec | 7 => .rewindDec | 8 => .advanceA | _ => .emitRest
      invFun := fun s => match s with
        | .copyTag => ⟨0, by decide⟩ | .copyBit => ⟨1, by decide⟩
        | .rewind0 => ⟨2, by decide⟩ | .copyB => ⟨3, by decide⟩
        | .rewind1 => ⟨4, by decide⟩ | .loopCheck => ⟨5, by decide⟩
        | .dec => ⟨6, by decide⟩ | .rewindDec => ⟨7, by decide⟩
        | .advanceA => ⟨8, by decide⟩ | .emitRest => ⟨9, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private def shiftTMTr (mode : ShiftMode) (q : ShiftState) (inp : Option Bool)
    (w : Fin 2 → Option Bool) : Action 2 Bool ShiftState :=
  let stay : Fin 2 → Option (Option Bool) × SignType := fun _ => (none, 0)
  match q with
  | .copyTag =>
    match inp with
    | some true => ⟨1, stay, none, some .copyBit⟩
    | some false => ⟨1, ![(none, -1), (none, 0)], none, some .rewind0⟩
    | none => ⟨0, stay, none, none⟩
  | .copyBit =>
    match inp with
    | some b => ⟨1, ![(some (some b), 1), (none, 0)], none, some .copyTag⟩
    | none => ⟨0, stay, none, none⟩
  | .rewind0 =>
    match w 0 with
    | some _ => ⟨0, ![(none, -1), (none, 0)], none, some .rewind0⟩
    | none => ⟨0, ![(none, 1), (none, 0)], none, some .copyB⟩
  | .copyB =>
    match inp with
    | some b => ⟨1, ![(none, 0), (some (some b), 1)], none, some .copyB⟩
    | none => ⟨0, ![(none, 0), (none, -1)], none, some .rewind1⟩
  | .rewind1 =>
    match w 1 with
    | some _ => ⟨0, ![(none, 0), (none, -1)], none, some .rewind1⟩
    | none => ⟨0, ![(none, 0), (none, 1)], none, some .loopCheck⟩
  | .loopCheck =>
    match w 0 with
    | none =>
      match mode with
      | .testBit => ⟨0, stay, some false, none⟩
      | _ => ⟨0, stay, none, none⟩
    | some _ => ⟨0, stay, none, some .dec⟩
  | .dec =>
    match w 1 with
    | some false => ⟨0, ![(none, 0), (some (some true), 1)], none, some .dec⟩
    | some true => ⟨0, ![(none, 0), (some (some false), -1)], none, some .rewindDec⟩
    | none =>
      match mode with
      | .testBit => ⟨0, stay, some ((w 0).getD false), none⟩
      | .shiftRight => ⟨0, ![(none, 1), (none, 0)], w 0, some .emitRest⟩
      | .takeLow => ⟨0, stay, none, none⟩
  | .rewindDec =>
    match w 1 with
    | some _ => ⟨0, ![(none, 0), (none, -1)], none, some .rewindDec⟩
    | none => ⟨0, ![(none, 0), (none, 1)], none, some .advanceA⟩
  | .advanceA =>
    match mode with
    | .takeLow => ⟨0, ![(none, 1), (none, 0)], w 0, some .loopCheck⟩
    | _ => ⟨0, ![(none, 1), (none, 0)], none, some .loopCheck⟩
  | .emitRest =>
    match w 0 with
    | some b => ⟨0, ![(none, 1), (none, 0)], some b, some .emitRest⟩
    | none => ⟨0, stay, none, none⟩

private def shiftTM (mode : ShiftMode) : MultiTapeTM 2 Bool ShiftState :=
  MultiTapeTM.ofTr .copyTag (shiftTMTr mode)

private def fixedBits (L v : ℕ) : List Bool :=
  (List.range L).map (fun j => v.testBit j)

private lemma length_fixedBits (L v : ℕ) : (fixedBits L v).length = L := by
  simp [fixedBits]

private lemma getElem_fixedBits (L v j : ℕ) (hj : j < L) :
    (fixedBits L v)[j]'(by simp [fixedBits, hj]) = v.testBit j := by
  simp [fixedBits]

private lemma bits_getElem (n j : ℕ) (h : j < n.bits.length) : n.bits[j] = n.testBit j := by
  induction n using Nat.binaryRec' generalizing j with
  | zero => simp at h
  | bit b m hm ih =>
    simp only [Nat.bits_append_bit m b hm] at h ⊢
    cases j with
    | zero => simp
    | succ j => simp [Nat.testBit_bit_succ, ih j (by simpa using h)]

private lemma fixedBits_of_bits (b : ℕ) : fixedBits b.bits.length b = b.bits := by
  refine List.ext_getElem (by simp [fixedBits]) fun j hj1 hj2 => ?_
  rw [getElem_fixedBits _ _ _ (by simpa [fixedBits] using hj1), bits_getElem]

private lemma fixedBits_zero (L : ℕ) : fixedBits L 0 = List.replicate L false := by
  refine List.ext_getElem (by simp [fixedBits]) fun j hj1 _ => ?_
  simp [fixedBits]

private lemma fixedBits_pred_set (L v : ℕ) (hv : 0 < v) (hvL : v < 2 ^ L) :
    let z := trailingZeros v
    ∃ hz : z < L,
      (∀ j (hj : j < z), (fixedBits L v)[j]'(by simp [fixedBits]; omega) = false) ∧
      (fixedBits L v)[z]'(by simp [fixedBits]; omega) = true ∧
      fixedBits L (v - 1) =
        List.replicate z true ++ [false] ++ (fixedBits L v).drop (z + 1) := by
  have htz_dvd : ∀ k, k ≤ trailingZeros v ↔ 2 ^ k ∣ v := by
    intro k
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rcases Nat.even_or_odd' v with ⟨m, rfl | rfl⟩
      · have hm : 0 < m := by omega
        rw [trailingZeros_two_mul hm, Nat.add_le_add_iff_right, ih m hm (by omega),
          pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
      · rw [trailingZeros_two_mul_add_one]
        constructor
        · intro h; omega
        · intro hdvd
          have h2 : 2 ∣ 2 * m + 1 := (Nat.pow_dvd_pow 2 (Nat.succ_pos k)).trans hdvd
          omega
  set z := trailingZeros v
  have hz_lt : z < L := by
    by_contra hge
    push Not at hge
    have hdvd : 2 ^ L ∣ v := (htz_dvd L).mp hge
    have hle := Nat.le_of_dvd hv hdvd
    omega
  refine ⟨hz_lt, fun j hj => ?_, ?_, ?_⟩
  · rw [getElem_fixedBits L v j (by omega), testBit_eq_false_of_lt_two_pow_dvd]
    exact (htz_dvd (j + 1)).mp (by omega)
  · rw [getElem_fixedBits L v z hz_lt]
    have hd1 : 2 ^ z ∣ v := (htz_dvd z).mp le_rfl
    have hd2 : ¬(2 ^ (z + 1) ∣ v) := fun h => by
      have := (htz_dvd (z + 1)).mpr h; omega
    rcases hd1 with ⟨q, hq⟩
    have hqodd : q % 2 = 1 := by
      by_contra hne
      have hq2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hq2 with ⟨r, rfl⟩
      apply hd2
      exact ⟨r, by rw [hq, pow_succ]; ring⟩
    rw [hq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.land_comm, Nat.and_one_is_mod]
    simp [hqodd]
  · refine List.ext_getElem (by simp [fixedBits]; omega) fun j hj1 hj2 => ?_
    have hjL : j < L := by simpa [fixedBits] using hj1
    rw [getElem_fixedBits L (v - 1) j hjL]
    have hd1 : 2 ^ z ∣ v := (htz_dvd z).mp le_rfl
    rcases hd1 with ⟨q, hq⟩
    have hqpos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hp
      · simp at hq; omega
      · exact hp
    have hqodd : q % 2 = 1 := by
      by_contra hne
      have hq2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hq2 with ⟨r, rfl⟩
      have hd2 : 2 ^ (z + 1) ∣ v := ⟨r, by rw [hq, pow_succ]; ring⟩
      have := (htz_dvd (z + 1)).mpr hd2; omega
    have hsub : v - 1 = 2 ^ z * (q - 1) + (2 ^ z - 1) := by
      have hp := Nat.two_pow_pos z
      have hq1 : 2 ^ z * q = 2 ^ z * (q - 1) + 2 ^ z := by
        rw [Nat.mul_sub_one]; have : 2 ^ z ≤ 2 ^ z * q := Nat.le_mul_of_pos_right _ hqpos; omega
      omega
    by_cases h1 : j < z
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_replicate]
      rw [hsub, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hqdiv : (2 ^ z * (q - 1) + (2 ^ z - 1)) / 2 ^ j =
          2 ^ (z - j) * (q - 1) + (2 ^ (z - j) - 1) := by
        have hpow : 2 ^ z = 2 ^ j * 2 ^ (z - j) := by
          rw [← pow_add, Nat.add_sub_of_le h1.le]
        have hlt : 2 ^ j - 1 < 2 ^ j := Nat.sub_lt (Nat.two_pow_pos j) Nat.one_pos
        have hrew : 2 ^ z * (q - 1) + (2 ^ z - 1) =
            (2 ^ j - 1) + 2 ^ j * (2 ^ (z - j) * (q - 1) + (2 ^ (z - j) - 1)) := by
          have hp1 := Nat.two_pow_pos j
          have hp2 := Nat.two_pow_pos (z - j)
          have hms : 2 ^ j * (2 ^ (z - j) - 1) = 2 ^ j * 2 ^ (z - j) - 2 ^ j :=
            Nat.mul_sub_one _ _
          have hle1 : 2 ^ j ≤ 2 ^ j * 2 ^ (z - j) := Nat.le_mul_of_pos_right _ hp2
          rw [hpow, mul_add, hms]
          have hassoc : 2 ^ j * (2 ^ (z - j) * (q - 1)) = 2 ^ j * 2 ^ (z - j) * (q - 1) := by ring
          rw [hassoc]; omega
        rw [hrew, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt, zero_add]
      rw [hqdiv]
      have hev : 2 ∣ 2 ^ (z - j) := by
        rw [show z - j = (z - j - 1) + 1 by omega, pow_succ']
        exact dvd_mul_right 2 _
      rcases hev with ⟨t, ht⟩
      have htpos : 0 < t := by have := Nat.two_pow_pos (z - j); omega
      rw [ht, Nat.land_comm, Nat.and_one_is_mod]
      have hodd : (2 * t * (q - 1) + (2 * t - 1)) % 2 = 1 := by
        rw [Nat.add_mod, show 2 * t * (q - 1) = 2 * (t * (q - 1)) by ring, Nat.mul_mod_right,
          zero_add, Nat.mod_mod]
        omega
      simp [hodd]
    · by_cases h2 : j = z
      · subst h2
        rw [List.getElem_append_left (by simp [z]), List.getElem_append_right (by simp [z])]
        simp only [List.length_replicate, z, Nat.sub_self, List.getElem_cons_zero]
        rw [hsub, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.mul_add_div (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos), add_zero,
          Nat.land_comm, Nat.and_one_is_mod]
        have hev : (q - 1) % 2 = 0 := by omega
        simp [hev]
      · have hgt : z + 1 ≤ j := by omega
        have hlen_pre : (List.replicate (trailingZeros v) true ++ [false]).length = z + 1 := by
          simp [z]
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        have hidx : trailingZeros v + 1 +
            (j - (List.replicate (trailingZeros v) true ++ [false]).length) = j := by
          have : trailingZeros v = z := rfl; omega
        have hge : (fixedBits L v)[trailingZeros v + 1 +
            (j - (List.replicate (trailingZeros v) true ++ [false]).length)]'
            (by simp [fixedBits]; omega) = (fixedBits L v)[j]'(by simp [fixedBits]; omega) := by
          congr 1
        rw [hge, getElem_fixedBits L v j hjL]
        have hpow : 2 ^ j = 2 ^ z * 2 ^ (j - z) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hqeq : q = 2 * (q / 2) + 1 := by omega
        have hsub2 : (v - 1) / 2 ^ j = v / 2 ^ j := by
          have hpow2 : 2 ^ (j - z) = 2 * 2 ^ (j - z - 1) := by
            conv_lhs => rw [show j - z = (j - z - 1) + 1 by omega]
            rw [pow_succ']
          have h1 : v = 2 ^ z * (2 * (q / 2)) + 2 ^ z := by
            conv_lhs => rw [hq, hqeq]
            ring
          have h2' : v - 1 = 2 ^ z * (2 * (q / 2)) + (2 ^ z - 1) := by
            have := Nat.two_pow_pos z; omega
          set d := 2 ^ (j - z - 1)
          have hpow' : 2 ^ j = 2 ^ z * (2 * d) := by rw [hpow, hpow2]
          have hqdiv_v : v / 2 ^ j = (q / 2) / d := by
            rw [h1, hpow', ← Nat.div_div_eq_div_mul,
              show 2 ^ z * (2 * (q / 2)) + 2 ^ z =
                2 ^ z * (2 * (q / 2) + 1) by ring,
              Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
              ← Nat.div_div_eq_div_mul, show (2 * (q / 2) + 1) / 2 = q / 2 by omega]
          have hqdiv_v1 : (v - 1) / 2 ^ j = (q / 2) / d := by
            rw [h2', hpow', ← Nat.div_div_eq_div_mul,
              Nat.mul_add_div (Nat.two_pow_pos _),
              Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos), add_zero,
              ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          rw [hqdiv_v, hqdiv_v1]
        rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hsub2]
where
  testBit_eq_false_of_lt_two_pow_dvd {k n : ℕ} (h : 2 ^ (k + 1) ∣ n) :
      n.testBit k = false := by
    rcases h with ⟨q, rfl⟩
    rw [pow_succ, mul_assoc, Nat.testBit, Nat.shiftRight_eq_div_pow,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos k), Nat.land_comm, Nat.and_one_is_mod]
    simp

private lemma shiftTM_rewind0 (mode : ShiftMode) {input : List Bool}
    (ip : Fin (input.length + 2)) (l0 l1 : List Bool) (pos0 : ℕ) (hpos0 : pos0 ≤ l0.length)
    (out : List Bool) :
    let cfg : Cfg 2 Bool ShiftState input :=
      ⟨some .rewind0, ip, ![listTape l0, listTape l1], ![(pos0 : ℤ) - 1, 0], out⟩
    (shiftTM mode).runFrom cfg (pos0 + 1) =
      ⟨some .copyB, ip, ![listTape l0, listTape l1], ![0, 0], out⟩ ∧
    ∀ u ≤ pos0 + 1, ∀ i : Fin 2,
      (((shiftTM mode).runFrom cfg u).workTapePos i).natAbs ≤ max 1 l0.length := by
  induction pos0 with
  | zero =>
    dsimp only
    have hstep1 : (shiftTM mode).step
        ⟨some .rewind0, ip, ![listTape l0, listTape l1], ![((0 : ℕ) : ℤ) - 1, 0], out⟩ =
        ⟨some .copyB, ip, ![listTape l0, listTape l1], ![0, 0], out⟩ := by
      have h0 : listTape l0 (-1) = none := listTape_neg l0 (by omega)
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, ![(none, 1), (none, 0)], none, some .copyB⟩)
        (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
    refine ⟨by rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1], fun u hu i => ?_⟩
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with rfl | rfl
    · fin_cases i <;> simp [MultiTapeTM.runFrom]
    · rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1]
      fin_cases i <;> simp
  | succ pos0 ih =>
    have hlt : pos0 < l0.length := by omega
    have hstep1 : (shiftTM mode).step
        ⟨some .rewind0, ip, ![listTape l0, listTape l1], ![((pos0 + 1 : ℕ) : ℤ) - 1, 0], out⟩ =
        ⟨some .rewind0, ip, ![listTape l0, listTape l1], ![(pos0 : ℤ) - 1, 0], out⟩ := by
      have h0 : listTape l0 (pos0 : ℤ) = some l0[pos0] := listTape_of_lt l0 hlt
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, ![(none, -1), (none, 0)], none, some .rewind0⟩)
        (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> simp [Action.apply]; omega) (by simp [Action.apply])
    obtain ⟨hrun, hwin⟩ := ih (by omega)
    refine ⟨?_, fun u hu i => ?_⟩
    · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
      exact hrun
    · cases u with
      | zero => fin_cases i <;> simp [MultiTapeTM.runFrom]; omega
      | succ u =>
        rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
        exact hwin u (by omega) i

private lemma shiftTM_rewind1 (mode : ShiftMode) {input : List Bool}
    (ip : Fin (input.length + 2)) (l0 l1 : List Bool) (pos0 pos1 : ℕ) (hpos1 : pos1 ≤ l1.length)
    (nextSt : ShiftState) (qStart : ShiftState)
    (hq : (qStart = .rewind1 ∧ nextSt = .loopCheck) ∨ (qStart = .rewindDec ∧ nextSt = .advanceA))
    (out : List Bool) :
    let cfg : Cfg 2 Bool ShiftState input :=
      ⟨some qStart, ip, ![listTape l0, listTape l1], ![(pos0 : ℤ), (pos1 : ℤ) - 1], out⟩
    (shiftTM mode).runFrom cfg (pos1 + 1) =
      ⟨some nextSt, ip, ![listTape l0, listTape l1], ![(pos0 : ℤ), 0], out⟩ ∧
    ∀ u ≤ pos1 + 1, ∀ i : Fin 2,
      (((shiftTM mode).runFrom cfg u).workTapePos i).natAbs ≤ max pos0 (max 1 l1.length) := by
  induction pos1 with
  | zero =>
    dsimp only
    have hstep1 : (shiftTM mode).step
        ⟨some qStart, ip, ![listTape l0, listTape l1], ![(pos0 : ℤ), ((0 : ℕ) : ℤ) - 1], out⟩ =
        ⟨some nextSt, ip, ![listTape l0, listTape l1], ![(pos0 : ℤ), 0], out⟩ := by
      have h1 : listTape l1 (-1) = none := listTape_neg l1 (by omega)
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, ![(none, 0), (none, 1)], none, some _⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h1]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i <;> rfl)
          (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
    refine ⟨by rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1], fun u hu i => ?_⟩
    have hu01 : u = 0 ∨ u = 1 := by omega
    rcases hu01 with rfl | rfl
    · fin_cases i <;> simp [MultiTapeTM.runFrom]
    · rw [MultiTapeTM.runFrom, Function.iterate_one, hstep1]
      fin_cases i <;> simp
  | succ pos1 ih =>
    have hlt : pos1 < l1.length := by omega
    have hstep1 : (shiftTM mode).step
        ⟨some qStart, ip, ![listTape l0, listTape l1],
          ![(pos0 : ℤ), ((pos1 + 1 : ℕ) : ℤ) - 1], out⟩ =
        ⟨some qStart, ip, ![listTape l0, listTape l1],
          ![(pos0 : ℤ), (pos1 : ℤ) - 1], out⟩ := by
      have h1 : listTape l1 (pos1 : ℤ) = some l1[pos1] := listTape_of_lt l1 hlt
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, ![(none, 0), (none, -1)], none, some _⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h1]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i <;> rfl)
          (fun i => by fin_cases i <;> simp [Action.apply]; omega) (by simp [Action.apply])
    obtain ⟨hrun, hwin⟩ := ih (by omega)
    refine ⟨?_, fun u hu i => ?_⟩
    · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
      exact hrun
    · cases u with
      | zero => fin_cases i <;> simp [MultiTapeTM.runFrom]; omega
      | succ u =>
        rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hstep1]
        exact hwin u (by omega) i

private lemma shiftTM_dec_pos (mode : ShiftMode) {input : List Bool}
    (ip : Fin (input.length + 2)) (l0 : List Bool) (pos0 L v : ℕ)
    (hv : 0 < v) (hvL : v < 2 ^ L) (out : List Bool) :
    let cfg : Cfg 2 Bool ShiftState input :=
      ⟨some .dec, ip, ![listTape l0, listTape (fixedBits L v)], ![(pos0 : ℤ), 0], out⟩
    (shiftTM mode).runFrom cfg (2 * trailingZeros v + 2) =
      ⟨some .advanceA, ip, ![listTape l0, listTape (fixedBits L (v - 1))],
        ![(pos0 : ℤ), 0], out⟩ ∧
    ∀ u ≤ 2 * trailingZeros v + 2, ∀ i : Fin 2,
      (((shiftTM mode).runFrom cfg u).workTapePos i).natAbs ≤ max pos0 (max 1 L) := by
  obtain ⟨hzL, hzero, htrue, hpred⟩ := fixedBits_pred_set L v hv hvL
  set z := trailingZeros v
  have hscan : ∀ j ≤ z,
      let cur := List.replicate j true ++ (fixedBits L v).drop j
      (shiftTM mode).runFrom
        ⟨some .dec, ip, ![listTape l0, listTape (fixedBits L v)], ![(pos0 : ℤ), 0], out⟩ j =
        ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (j : ℤ)], out⟩ ∧
      ∀ u ≤ j, ∀ i : Fin 2,
        (((shiftTM mode).runFrom
          ⟨some .dec, ip, ![listTape l0, listTape (fixedBits L v)],
            ![(pos0 : ℤ), 0], out⟩ u).workTapePos i).natAbs ≤ max pos0 (max 1 L) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by simp [MultiTapeTM.runFrom], fun u hu i => by
        have : u = 0 := by omega
        subst this; fin_cases i <;> simp [MultiTapeTM.runFrom]⟩
    | succ j ih =>
      obtain ⟨hprev, hwin_prev⟩ := ih (by omega)
      set cur := List.replicate j true ++ (fixedBits L v).drop j
      have hcur_len : cur.length = L := by simp [cur, length_fixedBits]; omega
      have hjlt : j < cur.length := by omega
      have hcur_j : cur[j]'hjlt = false := by
        dsimp only [cur]
        rw [List.getElem_append_right (by simp), List.getElem_drop]
        simp only [List.length_replicate, Nat.sub_self, add_zero]
        exact hzero j (by omega)
      have hcur_set : cur.set j true =
          List.replicate (j + 1) true ++ (fixedBits L v).drop (j + 1) := by
        refine List.ext_getElem (by simp [cur, length_fixedBits]; omega) fun t ht1 ht2 => ?_
        by_cases ht : t = j
        · subst ht; rw [List.getElem_set_self, List.getElem_append_left (by simp),
            List.getElem_replicate]
        · rw [List.getElem_set_ne (Ne.symm ht)]
          by_cases hlt : t < j
          · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
          · dsimp only [cur]
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop,
              List.getElem_append_right (by simp; omega), List.getElem_drop]
            simp only [List.length_replicate]
            congr 1; omega
      have hstep : (shiftTM mode).step
          ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (j : ℤ)], out⟩ =
          ⟨some .dec, ip, ![listTape l0, listTape (cur.set j true)],
            ![(pos0 : ℤ), ((j + 1 : ℕ) : ℤ)], out⟩ := by
        have h1 : listTape cur (j : ℤ) = some false := by
          rw [listTape_of_lt cur hjlt, hcur_j]
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, ![(none, 0), (some (some true), 1)], none, some .dec⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h1]) rfl (by simp [Action.apply])
          (fun i => by
            fin_cases i
            · rfl
            · simpa [Action.apply] using listTape_update_bit cur hjlt true)
          (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
      refine ⟨?_, fun u hu i => ?_⟩
      · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
          hprev, hstep, hcur_set]
      · rcases Nat.eq_or_lt_of_le hu with rfl | hlt
        · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
            hprev, hstep]
          fin_cases i
          · simp
          · simp; omega
        · exact hwin_prev u (by omega) i
  obtain ⟨hmid, hwin_mid⟩ := hscan z le_rfl
  set cur := List.replicate z true ++ (fixedBits L v).drop z
  have hcur_len : cur.length = L := by simp [cur, length_fixedBits]; omega
  have hzlt' : z < cur.length := by omega
  have hcur_z : cur[z]'hzlt' = true := by
    dsimp only [cur]
    rw [List.getElem_append_right (by simp), List.getElem_drop]
    simp only [List.length_replicate, Nat.sub_self, add_zero]
    exact htrue
  have hcur_set : cur.set z false = fixedBits L (v - 1) := by
    rw [hpred]
    refine List.ext_getElem (by simp [cur, length_fixedBits]; omega) fun t ht1 ht2 => ?_
    by_cases ht : t = z
    · subst ht
      rw [List.getElem_set_self, List.getElem_append_left (by simp),
        List.getElem_append_right (by simp)]
      simp
    · rw [List.getElem_set_ne (Ne.symm ht)]
      by_cases hlt : t < z
      · dsimp only [cur]
        rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
          List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_replicate]
      · dsimp only [cur]
        rw [List.getElem_append_right (by simp; omega), List.getElem_drop,
          List.getElem_append_right (by simp; omega), List.getElem_drop]
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        congr 1; omega
  have hflip : (shiftTM mode).step
      ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (z : ℤ)], out⟩ =
      ⟨some .rewindDec, ip, ![listTape l0, listTape (fixedBits L (v - 1))],
        ![(pos0 : ℤ), (z : ℤ) - 1], out⟩ := by
    have h1 : listTape cur (z : ℤ) = some true := by
      rw [listTape_of_lt cur hzlt', hcur_z]
    exact cfg_eq_of_step_ofTr rfl
      (act := ⟨0, ![(none, 0), (some (some false), -1)], none, some .rewindDec⟩)
      (by simp [shiftTMTr, Cfg.workTapeSymbols, h1]) rfl (by simp [Action.apply])
      (fun i => by
        fin_cases i
        · rfl
        · simpa [Action.apply, hcur_set] using listTape_update_bit cur hzlt' false)
      (fun i => by fin_cases i <;> simp [Action.apply]; omega) (by simp [Action.apply])
  obtain ⟨hrew, hwin_rew⟩ := shiftTM_rewind1 mode ip l0 (fixedBits L (v - 1)) pos0 z
    (by simp [length_fixedBits]; omega) .advanceA .rewindDec (Or.inr ⟨rfl, rfl⟩) out
  have hrew_win : ∀ u ≤ z + 1, ∀ i : Fin 2,
      (((shiftTM mode).runFrom
        ⟨some .rewindDec, ip, ![listTape l0, listTape (fixedBits L (v - 1))],
          ![(pos0 : ℤ), (z : ℤ) - 1], out⟩ u).workTapePos i).natAbs ≤ max pos0 (max 1 L) := by
    intro u hu i
    simpa [length_fixedBits] using hwin_rew u hu i
  have htot : 2 * z + 2 = z + 1 + (z + 1) := by omega
  refine ⟨?_, fun u hu i => ?_⟩
  · rw [htot, runFrom_add_one_add, hmid, hflip, hrew]
  · by_cases hu1 : u ≤ z
    · exact hwin_mid u hu1 i
    · have hsp : u = z + 1 + (u - z - 1) := by omega
      rw [hsp, runFrom_add_one_add, hmid, hflip]
      exact hrew_win (u - z - 1) (by omega) i

private lemma shiftTM_dec_zero (mode : ShiftMode) {input : List Bool}
    (ip : Fin (input.length + 2)) (l0 : List Bool) (pos0 L : ℕ) (hpos0 : pos0 < l0.length)
    (out : List Bool) :
    let cfg : Cfg 2 Bool ShiftState input :=
      ⟨some .dec, ip, ![listTape l0, listTape (fixedBits L 0)], ![(pos0 : ℤ), 0], out⟩
    ∃ T ≤ L + 1 + (l0.length - pos0),
      ((shiftTM mode).runFrom cfg T).Halted ∧
      ((shiftTM mode).runFrom cfg T).output =
        (match mode with
          | .testBit => out ++ [l0[pos0]]
          | .shiftRight => out ++ l0.drop pos0
          | .takeLow => out) ∧
      ∀ u ≤ T, ∀ i : Fin 2,
        (((shiftTM mode).runFrom cfg u).workTapePos i).natAbs ≤ max l0.length (max 1 L) := by
  have hscan : ∀ j ≤ L,
      let cur := List.replicate j true ++ List.replicate (L - j) false
      (shiftTM mode).runFrom
        ⟨some .dec, ip, ![listTape l0, listTape (fixedBits L 0)], ![(pos0 : ℤ), 0], out⟩ j =
        ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (j : ℤ)], out⟩ ∧
      ∀ u ≤ j, ∀ i : Fin 2,
        (((shiftTM mode).runFrom
          ⟨some .dec, ip, ![listTape l0, listTape (fixedBits L 0)],
            ![(pos0 : ℤ), 0], out⟩ u).workTapePos i).natAbs ≤ max l0.length (max 1 L) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by simp [MultiTapeTM.runFrom, fixedBits_zero], fun u hu i => by
        have : u = 0 := by omega
        subst this; fin_cases i <;> simp [MultiTapeTM.runFrom]; omega⟩
    | succ j ih =>
      obtain ⟨hprev, hwin_prev⟩ := ih (by omega)
      set cur := List.replicate j true ++ List.replicate (L - j) false
      have hcur_len : cur.length = L := by simp [cur]; omega
      have hjlt : j < cur.length := by omega
      have hcur_j : cur[j]'hjlt = false := by
        dsimp only [cur]
        rw [List.getElem_append_right (by simp), List.getElem_replicate]
      have hcur_set : cur.set j true =
          List.replicate (j + 1) true ++ List.replicate (L - (j + 1)) false := by
        refine List.ext_getElem (by simp [cur]; omega) fun t ht1 _ => ?_
        by_cases ht : t = j
        · subst ht; rw [List.getElem_set_self, List.getElem_append_left (by simp),
            List.getElem_replicate]
        · rw [List.getElem_set_ne (Ne.symm ht)]
          by_cases hlt : t < j
          · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
              List.getElem_append_left (by simp; omega), List.getElem_replicate]
          · dsimp only [cur]
            rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
              List.getElem_append_right (by simp; omega), List.getElem_replicate]
      have hstep : (shiftTM mode).step
          ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (j : ℤ)], out⟩ =
          ⟨some .dec, ip, ![listTape l0, listTape (cur.set j true)],
            ![(pos0 : ℤ), ((j + 1 : ℕ) : ℤ)], out⟩ := by
        have h1 : listTape cur (j : ℤ) = some false := by
          rw [listTape_of_lt cur hjlt, hcur_j]
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, ![(none, 0), (some (some true), 1)], none, some .dec⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h1]) rfl (by simp [Action.apply])
          (fun i => by
            fin_cases i
            · rfl
            · simpa [Action.apply] using listTape_update_bit cur hjlt true)
          (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
      refine ⟨?_, fun u hu i => ?_⟩
      · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
          hprev, hstep, hcur_set]
      · rcases Nat.eq_or_lt_of_le hu with rfl | hlt
        · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
            hprev, hstep]
          fin_cases i <;> (simp; omega)
        · exact hwin_prev u (by omega) i
  obtain ⟨hmid, hwin_mid⟩ := hscan L le_rfl
  set cur := List.replicate L true ++ List.replicate (L - L) false
  have hcur_len : cur.length = L := by simp [cur]
  have h0 : listTape l0 (pos0 : ℤ) = some l0[pos0] := listTape_of_lt l0 hpos0
  have h1 : listTape cur (L : ℤ) = none := listTape_of_ge cur (by omega)
  cases mode with
  | testBit =>
    have hfin : (shiftTM .testBit).step
        ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (L : ℤ)], out⟩ =
        ⟨none, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (L : ℤ)], out ++ [l0[pos0]]⟩ := by
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, fun _ => (none, 0), some l0[pos0], none⟩)
        (by simp [shiftTMTr, Cfg.workTapeSymbols, h0, h1]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
    refine ⟨L + 1, by omega, ?_, ?_, fun u hu i => ?_⟩
    · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hmid, hfin]
    · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hmid, hfin]
    · rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hmid, hfin]
        fin_cases i <;> simp; omega
      · exact hwin_mid u (by omega) i
  | takeLow =>
    have hfin : (shiftTM .takeLow).step
        ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (L : ℤ)], out⟩ =
        ⟨none, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (L : ℤ)], out⟩ := by
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, fun _ => (none, 0), none, none⟩)
        (by simp [shiftTMTr, Cfg.workTapeSymbols, h1]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
    refine ⟨L + 1, by omega, ?_, ?_, fun u hu i => ?_⟩
    · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hmid, hfin]
    · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hmid, hfin]
    · rcases Nat.eq_or_lt_of_le hu with rfl | hlt
      · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hmid, hfin]
        fin_cases i <;> simp; omega
      · exact hwin_mid u (by omega) i
  | shiftRight =>
    have hgo : (shiftTM .shiftRight).step
        ⟨some .dec, ip, ![listTape l0, listTape cur], ![(pos0 : ℤ), (L : ℤ)], out⟩ =
        ⟨some .emitRest, ip, ![listTape l0, listTape cur],
          ![((pos0 + 1 : ℕ) : ℤ), (L : ℤ)], out ++ [l0[pos0]]⟩ := by
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, ![(none, 1), (none, 0)], some l0[pos0], some .emitRest⟩)
        (by simp [shiftTMTr, Cfg.workTapeSymbols, h0, h1]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
    have hemit : ∀ d, ∀ p0, p0 + d = l0.length → ∀ o,
        (shiftTM .shiftRight).runFrom
          ⟨some .emitRest, ip, ![listTape l0, listTape cur], ![(p0 : ℤ), (L : ℤ)], o⟩ (d + 1) =
          ⟨none, ip, ![listTape l0, listTape cur], ![(l0.length : ℤ), (L : ℤ)],
            o ++ l0.drop p0⟩ ∧
        ∀ u ≤ d + 1, ∀ i : Fin 2,
          (((shiftTM .shiftRight).runFrom
            ⟨some .emitRest, ip, ![listTape l0, listTape cur],
              ![(p0 : ℤ), (L : ℤ)], o⟩ u).workTapePos i).natAbs ≤ max l0.length (max 1 L) := by
      intro d
      induction d with
      | zero =>
        intro p0 hp o
        have hp' : p0 = l0.length := by omega
        subst hp'
        have hs : (shiftTM .shiftRight).step
            ⟨some .emitRest, ip, ![listTape l0, listTape cur],
              ![(l0.length : ℤ), (L : ℤ)], o⟩ =
            ⟨none, ip, ![listTape l0, listTape cur], ![(l0.length : ℤ), (L : ℤ)], o⟩ := by
          have h0' : listTape l0 (l0.length : ℤ) = none := listTape_of_ge l0 le_rfl
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, fun _ => (none, 0), none, none⟩)
            (by simp [shiftTMTr, Cfg.workTapeSymbols, h0']) rfl (by simp [Action.apply])
            (fun i => by fin_cases i <;> rfl)
            (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
        refine ⟨by rw [MultiTapeTM.runFrom, Function.iterate_one, hs]; simp, fun u hu i => ?_⟩
        have hu01 : u = 0 ∨ u = 1 := by omega
        rcases hu01 with rfl | rfl
        · fin_cases i <;> simp [MultiTapeTM.runFrom]
        · rw [MultiTapeTM.runFrom, Function.iterate_one, hs]; fin_cases i <;> simp
      | succ d ih =>
        intro p0 hp o
        have hlt : p0 < l0.length := by omega
        have hs : (shiftTM .shiftRight).step
            ⟨some .emitRest, ip, ![listTape l0, listTape cur], ![(p0 : ℤ), (L : ℤ)], o⟩ =
            ⟨some .emitRest, ip, ![listTape l0, listTape cur],
              ![((p0 + 1 : ℕ) : ℤ), (L : ℤ)], o ++ [l0[p0]]⟩ := by
          have h0' : listTape l0 (p0 : ℤ) = some l0[p0] := listTape_of_lt l0 hlt
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, ![(none, 1), (none, 0)], some l0[p0], some .emitRest⟩)
            (by simp [shiftTMTr, Cfg.workTapeSymbols, h0']) rfl (by simp [Action.apply])
            (fun i => by fin_cases i <;> rfl)
            (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
        obtain ⟨hr, hw⟩ := ih (p0 + 1) (by omega) (o ++ [l0[p0]])
        have hdrop : o ++ [l0[p0]] ++ l0.drop (p0 + 1) = o ++ l0.drop p0 := by
          rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ]
        refine ⟨?_, fun u hu i => ?_⟩
        · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hs, hr,
            hdrop]
        · cases u with
          | zero => fin_cases i <;> simp [MultiTapeTM.runFrom]; omega
          | succ u =>
            rw [MultiTapeTM.runFrom, Function.iterate_succ_apply, ← MultiTapeTM.runFrom, hs]
            exact hw u (by omega) i
    obtain ⟨hr, hw⟩ := hemit (l0.length - (pos0 + 1)) (pos0 + 1) (by omega) (out ++ [l0[pos0]])
    have hdrop : out ++ [l0[pos0]] ++ l0.drop (pos0 + 1) = out ++ l0.drop pos0 := by
      rw [List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ]
    refine ⟨L + 1 + (l0.length - (pos0 + 1) + 1), by omega, ?_, ?_, fun u hu i => ?_⟩
    · rw [runFrom_add_one_add, hmid, hgo, hr]
    · rw [runFrom_add_one_add, hmid, hgo, hr, hdrop]
    · by_cases hu1 : u ≤ L
      · exact hwin_mid u hu1 i
      · have hsp : u = L + 1 + (u - L - 1) := by omega
        rw [hsp, runFrom_add_one_add, hmid, hgo]
        exact hw (u - L - 1) (by omega) i

private def shiftOutput (mode : ShiftMode) (p : ℕ × ℕ) : List Bool :=
  match mode with
  | .testBit => [p.1.testBit p.2]
  | .shiftRight => p.1.bits.drop p.2
  | .takeLow => p.1.bits.take p.2

private lemma frame_getElem_pair (l : List Bool) (r : ℕ) (hr : r < l.length) :
    (frame l)[2 * r]'(by simp; omega) = true ∧
    (frame l)[2 * r + 1]'(by simp; omega) = l[r] := by
  induction l generalizing r with
  | nil => simp at hr
  | cons x xs ih =>
    cases r with
    | zero => simp [frame]
    | succ r =>
      have hr' : r < xs.length := by simpa using hr
      simpa [frame, show 2 * (r + 1) = 2 * r + 2 by omega] using ih r hr'

private lemma frame_getElem_end (l : List Bool) :
    (frame l)[2 * l.length]'(by simp) = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simpa [frame, show 2 * (xs.length + 1) = 2 * xs.length + 2 by omega] using ih

private lemma shiftTM_computable (mode : ShiftMode) :
    ComputableInTimeAndSpace (shiftOutput mode) (encPair encNat encNat) encBits
      (fun p => 12 * (encPair encNat encNat p).length + 20)
      (fun p => 2 * (2 * ((encPair encNat encNat p).length + 2) + 1)) := by
  refine ⟨2, ShiftState, inferInstance, shiftTM mode, fun ⟨a, b⟩ => ?_⟩
  let u := a.bits
  let v := b.bits
  let inp := frame u ++ v
  change (shiftTM mode).ComputesInTimeAndSpace inp (shiftOutput mode (a, b))
    (12 * inp.length + 20) (2 * (2 * (inp.length + 2) + 1))
  have hinp_len : inp.length = 2 * u.length + 1 + v.length := by simp [inp]
  have hcopyA : ∀ j (hj : j ≤ u.length),
      (shiftTM mode).runFrom ((shiftTM mode).initCfg inp) (2 * j) =
        ⟨some .copyTag, ⟨1 + 2 * j, by omega⟩,
          ![listTape (u.take j), listTape []], ![(j : ℤ), 0], []⟩ ∧
      ∀ t ≤ 2 * j, ∀ i : Fin 2,
        (((shiftTM mode).runFrom ((shiftTM mode).initCfg inp) t).workTapePos i).natAbs ≤
          inp.length + 2 := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨?_, fun t ht i => by
        have : t = 0 := by omega
        subst this; fin_cases i <;> simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg, Cfg.init]⟩
      exact Cfg.ext rfl rfl
        (funext fun i => by fin_cases i <;> (funext z; simp [MultiTapeTM.runFrom,
          MultiTapeNTM.initCfg, Cfg.init, listTape_eq_dite]))
        (funext fun i => by fin_cases i <;> rfl) rfl
    | succ j ih =>
      obtain ⟨hprev, hwin_prev⟩ := ih (by omega)
      have hidx_tag : inp[2 * j]'(by omega) = true := by
        dsimp only [inp]
        rw [List.getElem_append_left (by simp; omega)]
        exact (frame_getElem_pair u j (by omega)).1
      have hidx_bit : inp[2 * j + 1]'(by omega) = u[j]'(by omega) := by
        dsimp only [inp]
        rw [List.getElem_append_left (by simp; omega)]
        exact (frame_getElem_pair u j (by omega)).2
      let c1 : Cfg 2 Bool ShiftState inp :=
        ⟨some .copyTag, ⟨1 + 2 * j, by omega⟩,
          ![listTape (u.take j), listTape []], ![(j : ℤ), 0], []⟩
      have hst1 : (shiftTM mode).step c1 =
          ⟨some .copyBit, ⟨1 + (2 * j + 1), by omega⟩,
            ![listTape (u.take j), listTape []], ![(j : ℤ), 0], []⟩ := by
        have hin : c1.inputSymbol = some true := by
          have h := Turing.inputSymbolInner (cfg := c1) (2 * j) rfl (by omega)
          rwa [hidx_tag] at h
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨1, fun _ => (none, 0), none, some .copyBit⟩)
          (by simp only [shiftTMTr, hin]) rfl
          (by ext; simp [c1, Action.apply, moveInputPos]; split_ifs <;> simp <;> omega)
          (fun i => by fin_cases i <;> rfl)
          (fun i => by fin_cases i <;> simp [c1, Action.apply]) (by simp [c1, Action.apply])
      have htake_len : ((j : ℕ) : ℤ) = ((u.take j).length : ℤ) := by simp; omega
      have htake_app : u.take j ++ [u[j]'(by omega)] = u.take (j + 1) :=
        (List.take_succ_eq_append_getElem (by omega)).symm
      have hupd : Function.update (listTape (u.take j)) (j : ℤ) (some (u[j]'(by omega))) =
          listTape (u.take (j + 1)) := by
        rw [htake_len, listTape_append, htake_app]
      let c2 : Cfg 2 Bool ShiftState inp :=
        ⟨some .copyBit, ⟨1 + (2 * j + 1), by omega⟩,
          ![listTape (u.take j), listTape []], ![(j : ℤ), 0], []⟩
      have hst2 : (shiftTM mode).step c2 =
          ⟨some .copyTag, ⟨1 + 2 * (j + 1), by omega⟩,
            ![listTape (u.take (j + 1)), listTape []], ![((j + 1 : ℕ) : ℤ), 0], []⟩ := by
        have hin : c2.inputSymbol = some (u[j]'(by omega)) := by
          have h := Turing.inputSymbolInner (cfg := c2) (2 * j + 1) rfl (by omega)
          rwa [hidx_bit] at h
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨1, ![(some (some (u[j]'(by omega))), 1), (none, 0)], none, some .copyTag⟩)
          (by simp only [shiftTMTr, hin]) rfl
          (by ext; simp [c2, Action.apply, moveInputPos]; split_ifs <;> simp <;> omega)
          (fun i => by
            fin_cases i
            · exact hupd
            · rfl)
          (fun i => by fin_cases i <;> simp [c2, Action.apply]) (by simp [c2, Action.apply])
      refine ⟨?_, fun t ht i => ?_⟩
      · conv_lhs => rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
        rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← MultiTapeTM.runFrom, hprev, hst1, hst2]
      · by_cases ht1 : t ≤ 2 * j
        · exact hwin_prev t ht1 i
        · have ht_cases : t = 2 * j + 1 ∨ t = 2 * j + 2 := by omega
          rcases ht_cases with rfl | rfl
          · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom,
              hprev, hst1]
            fin_cases i <;> simp; omega
          · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', Function.iterate_succ_apply',
              ← MultiTapeTM.runFrom, hprev, hst1, hst2]
            fin_cases i <;> simp; omega
  obtain ⟨hA_done, hwinA⟩ := hcopyA u.length le_rfl
  rw [List.take_length] at hA_done
  have hsep : inp[2 * u.length]'(by omega) = false := by
    dsimp only [inp]
    rw [List.getElem_append_left (by simp)]
    exact frame_getElem_end u
  let cSep : Cfg 2 Bool ShiftState inp :=
    ⟨some .copyTag, ⟨1 + 2 * u.length, by omega⟩,
      ![listTape u, listTape []], ![(u.length : ℤ), 0], []⟩
  have hst_sep : (shiftTM mode).step cSep =
      ⟨some .rewind0, ⟨1 + (2 * u.length + 1), by omega⟩,
        ![listTape u, listTape []], ![(u.length : ℤ) - 1, 0], []⟩ := by
    have hin : cSep.inputSymbol = some false := by
      have h := Turing.inputSymbolInner (cfg := cSep) (2 * u.length) rfl (by omega)
      rwa [hsep] at h
    exact cfg_eq_of_step_ofTr rfl
      (act := ⟨1, ![(none, -1), (none, 0)], none, some .rewind0⟩)
      (by simp only [shiftTMTr, hin]) rfl
      (by ext; simp [cSep, Action.apply, moveInputPos]; split_ifs <;> simp <;> omega)
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [cSep, Action.apply]; omega) (by simp [cSep, Action.apply])
  obtain ⟨hrew0, hwin_rew0⟩ := shiftTM_rewind0 mode (input := inp)
    ⟨1 + (2 * u.length + 1), by omega⟩ u [] u.length le_rfl []
  have hcopyB : ∀ j (hj : j ≤ v.length),
      (shiftTM mode).runFrom
        (⟨some .copyB, ⟨1 + (2 * u.length + 1), by omega⟩,
          ![listTape u, listTape []], ![0, 0], []⟩ : Cfg 2 Bool ShiftState inp) j =
        ⟨some .copyB, ⟨1 + (2 * u.length + 1 + j), by omega⟩,
          ![listTape u, listTape (v.take j)], ![0, (j : ℤ)], []⟩ ∧
      ∀ t ≤ j, ∀ i : Fin 2,
        (((shiftTM mode).runFrom
          (⟨some .copyB, ⟨1 + (2 * u.length + 1), by omega⟩, ![listTape u, listTape []],
            ![0, 0], []⟩ : Cfg 2 Bool ShiftState inp) t).workTapePos i).natAbs ≤
              inp.length + 2 := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by simp [MultiTapeTM.runFrom], fun t ht i => by
        have : t = 0 := by omega
        subst this; fin_cases i <;> simp [MultiTapeTM.runFrom]⟩
    | succ j ih =>
      obtain ⟨hprev, hwin_prev⟩ := ih (by omega)
      have hidx : inp[2 * u.length + 1 + j]'(by omega) = v[j]'(by omega) := by
        dsimp only [inp]
        rw [List.getElem_append_right (by simp)]
        simp
      have htake_len : ((j : ℕ) : ℤ) = ((v.take j).length : ℤ) := by simp; omega
      have htake_app : v.take j ++ [v[j]'(by omega)] = v.take (j + 1) :=
        (List.take_succ_eq_append_getElem (by omega)).symm
      have hupd : Function.update (listTape (v.take j)) (j : ℤ) (some (v[j]'(by omega))) =
          listTape (v.take (j + 1)) := by
        rw [htake_len, listTape_append, htake_app]
      let cB : Cfg 2 Bool ShiftState inp :=
        ⟨some .copyB, ⟨1 + (2 * u.length + 1 + j), by omega⟩,
          ![listTape u, listTape (v.take j)], ![0, (j : ℤ)], []⟩
      have hst : (shiftTM mode).step cB =
          ⟨some .copyB, ⟨1 + (2 * u.length + 1 + (j + 1)), by omega⟩,
            ![listTape u, listTape (v.take (j + 1))], ![0, ((j + 1 : ℕ) : ℤ)], []⟩ := by
        have hin : cB.inputSymbol = some (v[j]'(by omega)) := by
          have h := Turing.inputSymbolInner (cfg := cB) (2 * u.length + 1 + j) rfl (by omega)
          rwa [hidx] at h
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨1, ![(none, 0), (some (some (v[j]'(by omega))), 1)], none, some .copyB⟩)
          (by simp only [shiftTMTr, hin]) rfl
          (by ext; simp [cB, Action.apply, moveInputPos]; split_ifs <;> simp <;> omega)
          (fun i => by
            fin_cases i
            · rfl
            · exact hupd)
          (fun i => by fin_cases i <;> simp [cB, Action.apply]) (by simp [cB, Action.apply])
      refine ⟨?_, fun t ht i => ?_⟩
      · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hprev, hst]
      · rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · rw [MultiTapeTM.runFrom, Function.iterate_succ_apply', ← MultiTapeTM.runFrom, hprev, hst]
          fin_cases i <;> simp; omega
        · exact hwin_prev t (by omega) i
  obtain ⟨hB_done, hwinB⟩ := hcopyB v.length le_rfl
  rw [List.take_length] at hB_done
  have hip_end : 1 + (2 * u.length + 1 + v.length) = inp.length + 1 := by omega
  let cEndB : Cfg 2 Bool ShiftState inp :=
    ⟨some .copyB, ⟨1 + (2 * u.length + 1 + v.length), by omega⟩,
      ![listTape u, listTape v], ![0, (v.length : ℤ)], []⟩
  have hst_endB : (shiftTM mode).step cEndB =
      ⟨some .rewind1, ⟨1 + (2 * u.length + 1 + v.length), by omega⟩,
        ![listTape u, listTape v], ![0, (v.length : ℤ) - 1], []⟩ := by
    have hin : cEndB.inputSymbol = none :=
      Turing.inputSymbol_eq_none_of_boundary (Or.inr hip_end)
    exact cfg_eq_of_step_ofTr rfl
      (act := ⟨0, ![(none, 0), (none, -1)], none, some .rewind1⟩)
      (by simp only [shiftTMTr, hin]) rfl (by simp [cEndB, Action.apply])
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [cEndB, Action.apply]; omega) (by simp [cEndB,
        Action.apply])
  obtain ⟨hrew1, hwin_rew1⟩ := shiftTM_rewind1 mode (input := inp)
    ⟨1 + (2 * u.length + 1 + v.length), by omega⟩ u v 0 v.length le_rfl .loopCheck
    .rewind1 (Or.inl ⟨rfl, rfl⟩) []
  let ipEnd : Fin (inp.length + 2) := ⟨1 + (2 * u.length + 1 + v.length), by omega⟩
  set T_init := 2 * u.length + 1 + (u.length + 1) + v.length + 1 + (v.length + 1)
  have hInit : (shiftTM mode).runFrom ((shiftTM mode).initCfg inp) T_init =
      ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length b)], ![0, 0], []⟩ ∧
    ∀ t ≤ T_init, ∀ i : Fin 2,
      (((shiftTM mode).runFrom ((shiftTM mode).initCfg inp) t).workTapePos i).natAbs ≤
        inp.length + 2 := by
    rw [fixedBits_of_bits]
    constructor
    · dsimp only [T_init]
      simp only [Nat.cast_zero] at hrew1
      rw [runFrom_add_one_add, runFrom_add (t₁ := 2 * u.length + 1 + (u.length + 1)),
        runFrom_add_one_add, hA_done, hst_sep, hrew0, hB_done, hst_endB, hrew1]
    · intro t ht i
      by_cases h1 : t ≤ 2 * u.length
      · exact hwinA t h1 i
      · by_cases h2 : t ≤ 2 * u.length + 1 + (u.length + 1)
        · have hsp : t = 2 * u.length + 1 + (t - (2 * u.length + 1)) := by omega
          rw [hsp, runFrom_add_one_add, hA_done, hst_sep]
          exact (hwin_rew0 (t - (2 * u.length + 1)) (by omega) i).trans (by omega)
        · by_cases h3 : t ≤ 2 * u.length + 1 + (u.length + 1) + v.length
          · have hsp : t = 2 * u.length + 1 + (u.length + 1) +
                (t - (2 * u.length + 1 + (u.length + 1))) := by omega
            rw [hsp, runFrom_add (t₁ := 2 * u.length + 1 + (u.length + 1)),
              runFrom_add_one_add, hA_done, hst_sep, hrew0]
            exact hwinB (t - (2 * u.length + 1 + (u.length + 1))) (by omega) i
          · have hsp : t = 2 * u.length + 1 + (u.length + 1) + v.length + 1 +
                (t - (2 * u.length + 1 + (u.length + 1) + v.length + 1)) := by omega
            rw [hsp, runFrom_add_one_add,
              runFrom_add (t₁ := 2 * u.length + 1 + (u.length + 1)),
              runFrom_add_one_add, hA_done, hst_sep, hrew0, hB_done, hst_endB]
            exact (hwin_rew1 (t - (2 * u.length + 1 + (u.length + 1) + v.length + 1))
              (by omega) i).trans (by omega)
  have hbL : b < 2 ^ v.length := by
    rw [bits_length_eq_ell]; exact lt_two_pow_ell b
  let outPrefix (k : ℕ) : List Bool :=
    match mode with | .takeLow => u.take k | _ => []
  have hloop : ∀ m ≤ min u.length b,
      let Tm := ∑ k ∈ range m, (2 * trailingZeros (b - k) + 4)
      (shiftTM mode).runFrom
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length b)], ![0, 0], []⟩ Tm =
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length (b - m))],
          ![(m : ℤ), 0], outPrefix m⟩ ∧
      ∀ t ≤ Tm, ∀ i : Fin 2,
        (((shiftTM mode).runFrom
          ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length b)],
            ![0, 0], []⟩ t).workTapePos i).natAbs ≤ inp.length + 2 := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by cases mode <;> simp [MultiTapeTM.runFrom, outPrefix], fun t ht i => by
        have : t = 0 := by simp only [Finset.range_zero, Finset.sum_empty] at ht; omega
        subst this; fin_cases i <;> simp [MultiTapeTM.runFrom]⟩
    | succ m ih =>
      obtain ⟨hprev, hwin_prev⟩ := ih (by omega)
      have hmlt : m < u.length := by omega
      have hbm : 0 < b - m := by omega
      have hbmL : b - m < 2 ^ v.length := by omega
      have hst_lc : (shiftTM mode).step
          ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length (b - m))],
            ![(m : ℤ), 0], outPrefix m⟩ =
          ⟨some .dec, ipEnd, ![listTape u, listTape (fixedBits v.length (b - m))],
            ![(m : ℤ), 0], outPrefix m⟩ := by
        have h0 : listTape u (m : ℤ) = some u[m] := listTape_of_lt u hmlt
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, fun _ => (none, 0), none, some .dec⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i <;> rfl)
          (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
      obtain ⟨hdec, hwin_dec⟩ := shiftTM_dec_pos mode ipEnd u m v.length (b - m) hbm hbmL
        (outPrefix m)
      have hst_adv : (shiftTM mode).step
          ⟨some .advanceA, ipEnd, ![listTape u, listTape (fixedBits v.length (b - m - 1))],
            ![(m : ℤ), 0], outPrefix m⟩ =
          ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length (b - (m + 1)))],
            ![((m + 1 : ℕ) : ℤ), 0], outPrefix (m + 1)⟩ := by
        have h0 : listTape u (m : ℤ) = some u[m] := listTape_of_lt u hmlt
        have hsub : b - m - 1 = b - (m + 1) := by omega
        cases mode with
        | takeLow =>
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, ![(none, 1), (none, 0)], some u[m], some .loopCheck⟩)
            (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
            (fun i => by fin_cases i <;> simp [Action.apply, hsub])
            (fun i => by fin_cases i <;> simp [Action.apply])
            (by simp only [Action.apply,
              outPrefix]; exact (List.take_succ_eq_append_getElem hmlt).symm)
        | testBit =>
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, ![(none, 1), (none, 0)], none, some .loopCheck⟩)
            (by simp [shiftTMTr]) rfl (by simp [Action.apply])
            (fun i => by fin_cases i <;> simp [Action.apply, hsub])
            (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply, outPrefix])
        | shiftRight =>
          exact cfg_eq_of_step_ofTr rfl
            (act := ⟨0, ![(none, 1), (none, 0)], none, some .loopCheck⟩)
            (by simp [shiftTMTr]) rfl (by simp [Action.apply])
            (fun i => by fin_cases i <;> simp [Action.apply, hsub])
            (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply, outPrefix])
      set T0 := ∑ k ∈ range m, (2 * trailingZeros (b - k) + 4)
      have hsum : ∑ k ∈ range (m + 1), (2 * trailingZeros (b - k) + 4) =
          T0 + 1 + (2 * trailingZeros (b - m) + 2) + 1 := by
        rw [Finset.sum_range_succ]; omega
      refine ⟨?_, fun t ht i => ?_⟩
      · rw [hsum, runFrom_add (t₁ := T0 + 1 + (2 * trailingZeros (b - m) + 2)),
          runFrom_add_one_add, hprev, hst_lc, hdec, runFrom_one, hst_adv]
      · rw [hsum] at ht
        by_cases ht1 : t ≤ T0
        · exact hwin_prev t ht1 i
        · by_cases ht2 : t ≤ T0 + 1 + (2 * trailingZeros (b - m) + 2)
          · have hsp : t = T0 + 1 + (t - (T0 + 1)) := by omega
            rw [hsp, runFrom_add_one_add, hprev, hst_lc]
            exact (hwin_dec (t - (T0 + 1)) (by omega) i).trans (by omega)
          · have hteq : t = T0 + 1 + (2 * trailingZeros (b - m) + 2) + 1 := by omega
            rw [hteq, runFrom_add (t₁ := T0 + 1 + (2 * trailingZeros (b - m) + 2)),
              runFrom_add_one_add, hprev, hst_lc, hdec, runFrom_one, hst_adv]
            fin_cases i <;> simp
            omega
  set m := min u.length b
  obtain ⟨hLoop, hwinL⟩ := hloop m le_rfl
  set T_loop := ∑ k ∈ range m, (2 * trailingZeros (b - k) + 4)
  have hTloop_le : T_loop ≤ 6 * m + 2 * v.length := by
    have h1 := sum_trailingZeros_Ioc_le v.length b m (min_le_right _ _) hbL
    have h2 : T_loop = 2 * (∑ k ∈ range m, trailingZeros (b - k)) + 4 * m := by
      dsimp only [T_loop]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_comm m 4]
    omega
  by_cases hbu : b < u.length
  · have hm_eq : m = b := min_eq_right hbu.le
    have hbm0 : b - m = 0 := by omega
    have hst_lc : (shiftTM mode).step
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length 0)],
          ![(b : ℤ), 0], outPrefix b⟩ =
        ⟨some .dec, ipEnd, ![listTape u, listTape (fixedBits v.length 0)],
          ![(b : ℤ), 0], outPrefix b⟩ := by
      have h0 : listTape u (b : ℤ) = some u[b] := listTape_of_lt u hbu
      exact cfg_eq_of_step_ofTr rfl
        (act := ⟨0, fun _ => (none, 0), none, some .dec⟩)
        (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
        (fun i => by fin_cases i <;> rfl)
        (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply])
    obtain ⟨T_end, hTend_le, hhalt, hout, hwin_end⟩ :=
      shiftTM_dec_zero mode ipEnd u b v.length hbu (outPrefix b)
    have hLoop' : (shiftTM mode).runFrom
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length b)], ![0, 0], []⟩
        T_loop =
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length 0)],
          ![(b : ℤ), 0], outPrefix b⟩ := by
      simpa [hm_eq, hbm0] using hLoop
    refine computesInTimeAndSpace_of_runFrom (T := T_init + T_loop + 1 + T_end)
      (S := inp.length + 2) ?_ ?_ ?_ ?_
    · omega
    · rw [runFrom_add_one_add, runFrom_add (t₁ := T_init), hInit.1, hLoop', hst_lc]
      exact hhalt
    · rw [runFrom_add_one_add, runFrom_add (t₁ := T_init), hInit.1, hLoop', hst_lc, hout]
      cases mode with
      | testBit =>
        simp only [outPrefix, List.nil_append, shiftOutput, List.cons.injEq, and_true]
        exact bits_getElem a b hbu
      | shiftRight => simp [outPrefix, shiftOutput, u]
      | takeLow => simp [outPrefix, shiftOutput, u]
    · intro t ht i
      by_cases h1 : t ≤ T_init
      · exact hInit.2 t h1 i
      · by_cases h2 : t ≤ T_init + T_loop
        · have hsp : t = T_init + (t - T_init) := by omega
          rw [hsp, runFrom_add, hInit.1]
          exact hwinL (t - T_init) (by omega) i
        · have hsp : t = T_init + T_loop + 1 + (t - (T_init + T_loop + 1)) := by omega
          rw [hsp, runFrom_add_one_add, runFrom_add (t₁ := T_init), hInit.1, hLoop', hst_lc]
          exact (hwin_end (t - (T_init + T_loop + 1)) (by omega) i).trans (by omega)
  · have hm_eq : m = u.length := min_eq_left (by omega)
    have hLoop' : (shiftTM mode).runFrom
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length b)], ![0, 0], []⟩
        T_loop =
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length (b - u.length))],
          ![(u.length : ℤ), 0], outPrefix u.length⟩ := by
      simpa [hm_eq] using hLoop
    have hfin : (shiftTM mode).step
        ⟨some .loopCheck, ipEnd, ![listTape u, listTape (fixedBits v.length (b - u.length))],
          ![(u.length : ℤ), 0], outPrefix u.length⟩ =
        ⟨none, ipEnd, ![listTape u, listTape (fixedBits v.length (b - u.length))],
          ![(u.length : ℤ), 0],
          match mode with | .testBit => [false] | _ => outPrefix u.length⟩ := by
      have h0 : listTape u (u.length : ℤ) = none := listTape_of_ge u le_rfl
      cases mode with
      | testBit =>
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, fun _ => (none, 0), some false, none⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i <;> rfl)
          (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply, outPrefix])
      | shiftRight =>
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, fun _ => (none, 0), none, none⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i <;> rfl)
          (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply, outPrefix])
      | takeLow =>
        exact cfg_eq_of_step_ofTr rfl
          (act := ⟨0, fun _ => (none, 0), none, none⟩)
          (by simp [shiftTMTr, Cfg.workTapeSymbols, h0]) rfl (by simp [Action.apply])
          (fun i => by fin_cases i <;> rfl)
          (fun i => by fin_cases i <;> simp [Action.apply]) (by simp [Action.apply, outPrefix])
    refine computesInTimeAndSpace_of_runFrom (T := T_init + T_loop + 1)
      (S := inp.length + 2) ?_ ?_ ?_ ?_
    · omega
    · rw [runFrom_add (t₁ := T_init + T_loop), runFrom_add (t₁ := T_init), hInit.1, hLoop',
        runFrom_one, hfin]
    · rw [runFrom_add (t₁ := T_init + T_loop), runFrom_add (t₁ := T_init), hInit.1, hLoop',
        runFrom_one, hfin]
      dsimp only [u] at hbu
      cases mode with
      | testBit =>
        simp only [shiftOutput, List.cons.injEq, and_true]
        have hlt : a < 2 ^ b := by
          have := lt_two_pow_ell a
          rw [← bits_length_eq_ell] at this
          exact this.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.testBit_lt_two_pow hlt).symm
      | shiftRight =>
        simp only [outPrefix, shiftOutput]
        exact (List.drop_eq_nil_of_le (by omega)).symm
      | takeLow =>
        simp only [outPrefix, shiftOutput, u]
        rw [List.take_length, List.take_of_length_le (by omega)]
    · intro t ht i
      by_cases h1 : t ≤ T_init
      · exact hInit.2 t h1 i
      · by_cases h2 : t ≤ T_init + T_loop
        · have hsp : t = T_init + (t - T_init) := by omega
          rw [hsp, runFrom_add, hInit.1]
          exact hwinL (t - T_init) (by omega) i
        · have hteq : t = T_init + T_loop + 1 := by omega
          rw [hteq, runFrom_add (t₁ := T_init + T_loop), runFrom_add (t₁ := T_init), hInit.1,
            hLoop', runFrom_one, hfin]
          fin_cases i <;> simp
          omega

/-- `a.testBit b` on binary naturals in linear time (`1 0`). -/
theorem cid_natTestBit :
    ComputableInDegree (fun p : ℕ × ℕ => p.1.testBit p.2)
      (encPair encNat encNat) encBool 1 0 := by
  have h11 : ComputableInDegree (shiftOutput .testBit) (encPair encNat encNat) encBits 1 1 :=
    ComputableInDegree.of_bounds ⟨20, fun p => by simp only [pow_one]; omega⟩
      ⟨12, fun p => by simp only [pow_one]; omega⟩ (shiftTM_computable .testBit)
  exact ⟨(h11.of_enc_eq (g := fun p : ℕ × ℕ => p.1.testBit p.2) (encOut := encBool)
      fun _ => rfl).1, DegreeBounded.const 1 |>.mono fun _ => by simp⟩

/-- Binary right-shift `a / 2 ^ b` in linear time (`1 1`). -/
theorem cid_natShiftRight :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 / 2 ^ p.2)
      (encPair encNat encNat) encNat 1 1 := by
  have h11 : ComputableInDegree (shiftOutput .shiftRight) (encPair encNat encNat) encBits 1 1 :=
    ComputableInDegree.of_bounds ⟨20, fun p => by simp only [pow_one]; omega⟩
      ⟨12, fun p => by simp only [pow_one]; omega⟩ (shiftTM_computable .shiftRight)
  refine h11.of_enc_eq fun ⟨a, b⟩ => ?_
  rw [encNat_apply, encBits_apply, shiftOutput]
  induction b generalizing a with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ih (a / 2)]
    rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [Nat.bit0_bits m hm.ne', show 2 * m / 2 = m by omega, List.drop_succ_cons]
    · rw [Nat.bit1_bits, show (2 * m + 1) / 2 = m by omega, List.drop_succ_cons]

/-- Binary low-bit masking `a % 2 ^ b` in linear time (`1 1`). -/
theorem cid_natModTwoPow :
    ComputableInDegree (fun p : ℕ × ℕ => p.1 % 2 ^ p.2)
      (encPair encNat encNat) encNat 1 1 := by
  have h11 : ComputableInDegree (shiftOutput .takeLow) (encPair encNat encNat) encBits 1 1 :=
    ComputableInDegree.of_bounds ⟨20, fun p => by simp only [pow_one]; omega⟩
      ⟨12, fun p => by simp only [pow_one]; omega⟩ (shiftTM_computable .takeLow)
  have hstrip := h11.comp_le (d := 1) (e := 1) cid_stripTrailingZeros (by decide) (by decide)
  refine hstrip.of_enc_eq fun ⟨a, b⟩ => ?_
  rw [encNat_apply, encBits_apply, shiftOutput]
  induction b generalizing a with
  | zero => simp [stripTrailingZeros_eq_rev_drop, Nat.mod_one]
  | succ b ih =>
    rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [stripTrailingZeros_eq_rev_drop]
      · rw [Nat.bit0_bits m hm.ne', List.take_succ_cons, stripTrailingZeros_cons, ← ih m]
        have hmod : 2 * m % 2 ^ (b + 1) = 2 * (m % 2 ^ b) := by
          rw [pow_succ', Nat.mul_mod_mul_left]
        rw [hmod]
        by_cases h0 : m % 2 ^ b = 0
        · simp [h0]
        · have hnil : (m % 2 ^ b).bits ≠ [] := fun h => h0 (bits_eq_nil_iff.mp h)
          rw [ite_eq_right (by simp [hnil]), Nat.bit0_bits _ h0]
    · rw [Nat.bit1_bits, List.take_succ_cons, stripTrailingZeros_cons, ← ih m]
      have hmod : (2 * m + 1) % 2 ^ (b + 1) = 2 * (m % 2 ^ b) + 1 := by
        rw [pow_succ']
        have h1 := Nat.div_add_mod m (2 ^ b)
        have h2 : 2 * m + 1 = 2 * 2 ^ b * (m / 2 ^ b) + (2 * (m % 2 ^ b) + 1) := by linarith
        have hlt : 2 * (m % 2 ^ b) + 1 < 2 * 2 ^ b := by
          have := Nat.mod_lt m (Nat.two_pow_pos b); omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hmod, Nat.bit1_bits, ite_eq_right (by simp)]

end Papers.arxiv_2508_19392
