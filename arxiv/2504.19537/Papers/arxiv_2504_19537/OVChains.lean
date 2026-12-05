module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Becker, Giuseppa Castiglione,
   Giovanna D'Agostino, Alberto Policriti, Nicola Prezza, Antonio Restivo, Brian Riccardi,
   "Universally Wheeler Languages", arXiv:2504.19537, https://arxiv.org/abs/2504.19537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19537.OVReduction
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.Linarith

/-!
# Path and Chain Evaluation Helpers for the OV Reduction DFA (Section 4.2)

This module proves path-evaluation lemmas for the chains (`vecA`, `vecB`, `tailA`, `midB`,
`sepB4`, `sepB5`) and arithmetic tries (`entA`, `entB`, `fwdA`, `fwdB`, `revA`, `revB`) of
`ovCoreDFA` (`OVReduction.lean`), supporting the trimmedness, minimality, and cycle-synchronization
proofs in `OVMinimality.lean` and `OVLemma9.lean`.

## Main definitions

* `Papers.arxiv_2504_19537.tailAWord`
* `Papers.arxiv_2504_19537.midBWord`

## Main results

* `Papers.arxiv_2504_19537.evalFrom_vecA_zeros`
* `Papers.arxiv_2504_19537.evalFrom_vecB_ones`
* `Papers.arxiv_2504_19537.evalFrom_tailA_of_mask`
* `Papers.arxiv_2504_19537.evalFrom_midB_of_mask`
* `Papers.arxiv_2504_19537.evalFrom_sepB4`
* `Papers.arxiv_2504_19537.evalFrom_sepB5`
-/

public section

namespace Papers.arxiv_2504_19537

open Cslib.Complexity

section ChainHelpers

variable (A B : List (List Bool)) (hA : 0 < A.length) (hB : 0 < B.length)

theorem ovBinWord_zero (m : ℕ) : ovBinWord m 0 = List.replicate m .zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [ih, List.replicate_succ]

private theorem testBit_mul_add_div' (val rem : ℕ) (hrem : 1 ≤ rem) :
    let q := val / 2 ^ rem
    let b := if Nat.testBit val (rem - 1) then 1 else 0
    2 * q + b = val / 2 ^ (rem - 1) := by
  dsimp only
  have hpow : 2 ^ rem = 2 * 2 ^ (rem - 1) := by
    cases rem with
    | zero => omega
    | succ r => simp [pow_succ, mul_comm]
  have hdiv : val / 2 ^ rem = (val / 2 ^ (rem - 1)) / 2 := by
    rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
  have hbit : (if Nat.testBit val (rem - 1) then 1 else 0) = (val / 2 ^ (rem - 1)) % 2 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    cases hm : (val / 2 ^ (rem - 1)) % 2 with
    | zero => rfl
    | succ m =>
      have hm0 : m = 0 := by
        have := Nat.mod_lt (val / 2 ^ (rem - 1)) (by decide : 0 < 2)
        omega
      subst hm0; rfl
  rw [hdiv, hbit, Nat.div_add_mod]

/-- Default witness word of length `m` matching `tailAIsHash` from offset `t`. -/
@[expose]
def tailAWord (k : ℕ) : ℕ → ℕ → List OVAlpha
  | _, 0 => []
  | t, m + 1 => (if tailAIsHash k t then .hash else .zero) :: tailAWord k (t + 1) m

theorem tailAWord_length (k t m : ℕ) : (tailAWord k t m).length = m := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => simp [tailAWord, ih]

theorem tailAWord_getElem_isHash (k t m : ℕ) :
    ∀ s (hs : s < m),
      ((tailAWord k t m)[s]'(by rw [tailAWord_length]; exact hs)).isHash =
        tailAIsHash k (t + s) := by
  induction m generalizing t with
  | zero => intro s hs; omega
  | succ m ih =>
    intro s hs
    cases s with
    | zero =>
      simp only [tailAWord, List.getElem_cons_zero, Nat.add_zero]
      cases tailAIsHash k t <;> rfl
    | succ s' =>
      simpa [tailAWord, Nat.add_assoc, Nat.add_comm 1 s'] using ih (t + 1) s' (by omega)

/-- Default witness word of length `m` matching `midBIsHash` from offset `t`. -/
@[expose]
def midBWord (k : ℕ) : ℕ → ℕ → List OVAlpha
  | _, 0 => []
  | t, m + 1 => (if midBIsHash k t then .hash else .zero) :: midBWord k (t + 1) m

theorem midBWord_length (k t m : ℕ) : (midBWord k t m).length = m := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih => simp [midBWord, ih]

theorem midBWord_getElem_isHash (k t m : ℕ) :
    ∀ s (hs : s < m),
      ((midBWord k t m)[s]'(by rw [midBWord_length]; exact hs)).isHash =
        midBIsHash k (t + s) := by
  induction m generalizing t with
  | zero => intro s hs; omega
  | succ m ih =>
    intro s hs
    cases s with
    | zero =>
      simp only [midBWord, List.getElem_cons_zero, Nat.add_zero]
      cases midBIsHash k t <;> rfl
    | succ s' =>
      simpa [midBWord, Nat.add_assoc, Nat.add_comm 1 s'] using ih (t + 1) s' (by omega)

theorem evalFrom_vecA_zeros_step (i : Fin A.length) :
    ∀ (r m : ℕ) (hrm : r + m ≤ OV.dim (A, B)),
      (ovCoreDFA A B hA hB).evalFrom (.vecA i ⟨r, by omega⟩) (List.replicate m .zero) =
        some (.vecA i ⟨r + m, by omega⟩) := by
  intro r m
  induction m generalizing r with
  | zero => intro _; rfl
  | succ m ih =>
    intro hrm
    rw [List.replicate_succ, PDFA.evalFrom_cons]
    have hst : (ovCoreDFA A B hA hB).step (.vecA i ⟨r, by omega⟩) .zero =
        some (.vecA i ⟨r + 1, by omega⟩) := by
      have hr : r < OV.dim (A, B) := by omega
      simp [hr]
    rw [hst, Option.bind_some]
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using ih (r + 1) (by omega)

theorem evalFrom_vecA_zeros (i : Fin A.length) (r : Fin (OV.dim (A, B) + 1)) :
    (ovCoreDFA A B hA hB).evalFrom (.vecA i r) (List.replicate (OV.dim (A, B) - r.1) .zero) =
      some (.vecA i ⟨OV.dim (A, B), Nat.lt_succ_self _⟩) := by
  have h := evalFrom_vecA_zeros_step A B hA hB i r.1 (OV.dim (A, B) - r.1) (by omega)
  have hadd : r.1 + (OV.dim (A, B) - r.1) = OV.dim (A, B) := by omega
  convert h using 2
  exact OVState.toNat_injective (by simp [hadd])

theorem evalFrom_vecB_ones_step (j : Fin B.length) :
    ∀ (r m : ℕ) (hrm : r + m ≤ OV.dim (A, B)),
      (ovCoreDFA A B hA hB).evalFrom (.vecB j ⟨r, by omega⟩) (List.replicate m .one) =
        some (.vecB j ⟨r + m, by omega⟩) := by
  intro r m
  induction m generalizing r with
  | zero => intro _; rfl
  | succ m ih =>
    intro hrm
    rw [List.replicate_succ, PDFA.evalFrom_cons]
    have hst : (ovCoreDFA A B hA hB).step (.vecB j ⟨r, by omega⟩) .one =
        some (.vecB j ⟨r + 1, by omega⟩) := by
      have hr : r < OV.dim (A, B) := by omega
      simp [hr]
    rw [hst, Option.bind_some]
    simpa [Nat.add_assoc, Nat.add_comm 1 m] using ih (r + 1) (by omega)

theorem evalFrom_vecB_ones (j : Fin B.length) (r : Fin (OV.dim (A, B) + 1)) :
    (ovCoreDFA A B hA hB).evalFrom (.vecB j r) (List.replicate (OV.dim (A, B) - r.1) .one) =
      some (.vecB j ⟨OV.dim (A, B), Nat.lt_succ_self _⟩) := by
  have h := evalFrom_vecB_ones_step A B hA hB j r.1 (OV.dim (A, B) - r.1) (by omega)
  have hadd : r.1 + (OV.dim (A, B) - r.1) = OV.dim (A, B) := by omega
  convert h using 2
  exact OVState.toNat_injective (by simp [hadd])

theorem evalFrom_tailA_step (i : Fin A.length) :
    ∀ (t m : ℕ) (htm : t + m < 2 * ovK A.length B.length + 12) (w : List OVAlpha)
      (hw : w.length = m)
      (_ : ∀ s (hs : s < m),
        (w[s]'(by omega)).isHash = tailAIsHash (ovK A.length B.length) (t + s)),
      (ovCoreDFA A B hA hB).evalFrom (.tailA i ⟨t, by omega⟩) w =
        some (.tailA i ⟨t + m, htm⟩) := by
  intro t m
  induction m generalizing t with
  | zero =>
    intro _ w hw _
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  | succ m ih =>
    intro htm w hw hmask
    cases w with
    | nil => simp at hw
    | cons c ws =>
      rw [PDFA.evalFrom_cons]
      have hc : c.isHash = tailAIsHash (ovK A.length B.length) t := by
        simpa using hmask 0 (Nat.zero_lt_succ m)
      have ht1 : t + 1 < 2 * ovK A.length B.length + 12 := by omega
      have hst : (ovCoreDFA A B hA hB).step (.tailA i ⟨t, by omega⟩) c =
          some (.tailA i ⟨t + 1, ht1⟩) := by
        simp only [ovCoreDFA_step, ovCoreStep_tailA]
        cases hth : tailAIsHash (ovK A.length B.length) t <;> rw [hth] at hc
        · cases c <;> simp [ht1] at hc ⊢
        · cases c <;> simp [ht1] at hc ⊢
      rw [hst, Option.bind_some]
      have hrec := ih (t + 1) (by omega) ws (by simp at hw; omega)
        (fun s hs => by
          simpa [Nat.add_assoc, Nat.add_comm 1 s] using hmask (s + 1) (by omega))
      convert hrec using 2
      exact OVState.toNat_injective (by simp; omega)

theorem evalFrom_tailA_of_mask (i : Fin A.length) (t : Fin (2 * ovK A.length B.length + 12))
    (w : List OVAlpha) (hw : w.length = 2 * ovK A.length B.length + 12 - t.1)
    (hmask : ∀ s (hs : s < w.length),
      (w[s]'hs).isHash = tailAIsHash (ovK A.length B.length) (t.1 + s)) :
    (ovCoreDFA A B hA hB).evalFrom (.tailA i t) w = some (ovAHat i) := by
  have hm : 1 ≤ w.length := by omega
  have hsplit : w = w.take (w.length - 1) ++ [w[w.length - 1]'(by omega)] := by
    have hne : w ≠ [] := by intro h; rw [h] at hm; simp at hm
    have hdl := List.dropLast_append_getLast hne
    rw [List.dropLast_eq_take, List.getLast_eq_getElem] at hdl
    exact hdl.symm
  rw [hsplit, PDFA.evalFrom_append]
  have hpre := evalFrom_tailA_step A B hA hB i t.1 (w.length - 1) (by omega)
    (w.take (w.length - 1)) (by simp [hw])
    (fun s hs => by
      have hs' : s < w.length := by omega
      simpa [List.getElem_take] using hmask s hs')
  rw [hpre, Option.bind_some]
  have hlast : (w[w.length - 1]'(by omega)).isHash = true := by
    rw [hmask (w.length - 1) (by omega), tailAIsHash_eq_decide]
    simp only [decide_eq_true_eq]
    omega
  have hc_hash : w[w.length - 1]'(by omega) = .hash := by
    cases h : w[w.length - 1]'(by omega) <;> simp [h] at hlast ⊢
  rw [hc_hash, PDFA.evalFrom_singleton]
  have hth : tailAIsHash (ovK A.length B.length) (t.1 + (w.length - 1)) = true := by
    rw [tailAIsHash_eq_decide]; simp only [decide_eq_true_eq]; omega
  have hnot : ¬ (t.1 + (w.length - 1) + 1 < 2 * ovK A.length B.length + 12) := by omega
  rw [ovAHat_eq_vecA]
  simp [hth, hnot]

theorem evalFrom_midB_step (j : Fin B.length) :
    ∀ (t m : ℕ) (htm : t + m < 2 * ovK A.length B.length + 5) (w : List OVAlpha)
      (hw : w.length = m)
      (_ : ∀ s (hs : s < m),
        (w[s]'(by omega)).isHash = midBIsHash (ovK A.length B.length) (t + s)),
      (ovCoreDFA A B hA hB).evalFrom (.midB j ⟨t, by omega⟩) w =
        some (.midB j ⟨t + m, htm⟩) := by
  intro t m
  induction m generalizing t with
  | zero =>
    intro _ w hw _
    cases w with
    | nil => rfl
    | cons _ _ => simp at hw
  | succ m ih =>
    intro htm w hw hmask
    cases w with
    | nil => simp at hw
    | cons c ws =>
      rw [PDFA.evalFrom_cons]
      have hc : c.isHash = midBIsHash (ovK A.length B.length) t := by
        simpa using hmask 0 (Nat.zero_lt_succ m)
      have ht1 : t + 1 < 2 * ovK A.length B.length + 5 := by omega
      have hst : (ovCoreDFA A B hA hB).step (.midB j ⟨t, by omega⟩) c =
          some (.midB j ⟨t + 1, ht1⟩) := by
        simp only [ovCoreDFA_step, ovCoreStep_midB]
        cases hth : midBIsHash (ovK A.length B.length) t <;> rw [hth] at hc
        · cases c <;> simp [ht1] at hc ⊢
        · cases c <;> simp [ht1] at hc ⊢
      rw [hst, Option.bind_some]
      have hrec := ih (t + 1) (by omega) ws (by simp at hw; omega)
        (fun s hs => by
          simpa [Nat.add_assoc, Nat.add_comm 1 s] using hmask (s + 1) (by omega))
      convert hrec using 2
      exact OVState.toNat_injective (by simp; omega)

theorem evalFrom_midB_of_mask (j : Fin B.length) (t : Fin (2 * ovK A.length B.length + 5))
    (w : List OVAlpha) (hw : w.length = 2 * ovK A.length B.length + 5 - t.1)
    (hmask : ∀ s (hs : s < w.length),
      (w[s]'hs).isHash = midBIsHash (ovK A.length B.length) (t.1 + s)) :
    (ovCoreDFA A B hA hB).evalFrom (.midB j t) w =
      some (.revB (ovK A.length B.length) j.1 le_rfl j.2 (lt_two_pow_ovK_right j.2)) := by
  have hm : 1 ≤ w.length := by omega
  have hsplit : w = w.take (w.length - 1) ++ [w[w.length - 1]'(by omega)] := by
    have hne : w ≠ [] := by intro h; rw [h] at hm; simp at hm
    have hdl := List.dropLast_append_getLast hne
    rw [List.dropLast_eq_take, List.getLast_eq_getElem] at hdl
    exact hdl.symm
  rw [hsplit, PDFA.evalFrom_append]
  have hpre := evalFrom_midB_step A B hA hB j t.1 (w.length - 1) (by omega)
    (w.take (w.length - 1)) (by simp [hw])
    (fun s hs => by
      have hs' : s < w.length := by omega
      simpa [List.getElem_take] using hmask s hs')
  rw [hpre, Option.bind_some]
  have hlast : (w[w.length - 1]'(by omega)).isHash = true := by
    rw [hmask (w.length - 1) (by omega), midBIsHash_eq_decide]
    simp only [decide_eq_true_eq]
    omega
  have hc_hash : w[w.length - 1]'(by omega) = .hash := by
    cases h : w[w.length - 1]'(by omega) <;> simp [h] at hlast ⊢
  rw [hc_hash, PDFA.evalFrom_singleton]
  have hth : midBIsHash (ovK A.length B.length) (t.1 + (w.length - 1)) = true := by
    rw [midBIsHash_eq_decide]; simp only [decide_eq_true_eq]; omega
  have hnot : ¬ (t.1 + (w.length - 1) + 1 < 2 * ovK A.length B.length + 5) := by omega
  simp [hth, hnot]

theorem evalFrom_sepB5 (j : Fin B.length) (t : Fin 5) :
    (ovCoreDFA A B hA hB).evalFrom (.sepB5 j t) (List.replicate (5 - t.1) .hash) =
      some (ovBHat j) := by
  fin_cases t <;> rfl

theorem evalFrom_sepB4 (t : Fin 3) :
    (ovCoreDFA A B hA hB).evalFrom (.sepB4 t) (List.replicate (3 - t.1) .hash) =
      some (.fwdB 0 0 (ovK_pos A.length B.length) (by simpa using hB)) := by
  fin_cases t <;> rfl

theorem evalFrom_revA_zeros (h val : ℕ) (hh : h ≤ ovK A.length B.length)
    (hval1 : val < A.length) (hval2 : val < 2 ^ h) :
    (ovCoreDFA A B hA hB).evalFrom
      (.revA (ovK A.length B.length) val le_rfl hval1 (lt_two_pow_ovK_left hval1))
      (List.replicate (ovK A.length B.length - h) .zero) =
      some (.revA h val hh hval1 hval2) := by
  suffices ∀ (m : ℕ) (hm : h + m ≤ ovK A.length B.length),
      (ovCoreDFA A B hA hB).evalFrom
        (.revA (h + m) val hm hval1
          (lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega))))
        (List.replicate m .zero) = some (.revA h val hh hval1 hval2) by
    have h0 := this (ovK A.length B.length - h) (by omega)
    have hadd : h + (ovK A.length B.length - h) = ovK A.length B.length := by omega
    convert h0 using 2
    exact OVState.toNat_injective (by simp [hadd])
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.replicate_succ, PDFA.evalFrom_cons]
    have hlt : val < 2 ^ (h + m) :=
      lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega))
    have htb : Nat.testBit val (h + m) = false := Nat.testBit_lt_two_pow hlt
    have hmod : val % 2 ^ (h + m) = val := Nat.mod_eq_of_lt hlt
    have hst : (ovCoreDFA A B hA hB).step
        (.revA (h + (m + 1)) val hm hval1
          (lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega)))) .zero =
        some (.revA (h + m) val (by omega) hval1 hlt) := by
      have hEq : (ovCoreDFA A B hA hB).step
          (.revA (h + (m + 1)) val hm hval1
            (lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega)))) .zero =
          if OVAlpha.zero = ovBit (Nat.testBit val (h + m)) then
            some (.revA (h + m) (val % 2 ^ (h + m)) (by omega)
              (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos (h + m))))
          else none := rfl
      rw [hEq]
      simp only [htb, ovBit_false, ↓reduceIte]
      exact congrArg some (OVState.toNat_injective (by simp [hmod]))
    rw [hst, Option.bind_some]
    exact ih (by omega)

theorem evalFrom_revB_zeros (h val : ℕ) (hh : h ≤ ovK A.length B.length)
    (hval1 : val < B.length) (hval2 : val < 2 ^ h) :
    (ovCoreDFA A B hA hB).evalFrom
      (.revB (ovK A.length B.length) val le_rfl hval1 (lt_two_pow_ovK_right hval1))
      (List.replicate (ovK A.length B.length - h) .zero) =
      some (.revB h val hh hval1 hval2) := by
  suffices ∀ (m : ℕ) (hm : h + m ≤ ovK A.length B.length),
      (ovCoreDFA A B hA hB).evalFrom
        (.revB (h + m) val hm hval1
          (lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega))))
        (List.replicate m .zero) = some (.revB h val hh hval1 hval2) by
    have h0 := this (ovK A.length B.length - h) (by omega)
    have hadd : h + (ovK A.length B.length - h) = ovK A.length B.length := by omega
    convert h0 using 2
    exact OVState.toNat_injective (by simp [hadd])
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [List.replicate_succ, PDFA.evalFrom_cons]
    have hlt : val < 2 ^ (h + m) :=
      lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega))
    have htb : Nat.testBit val (h + m) = false := Nat.testBit_lt_two_pow hlt
    have hmod : val % 2 ^ (h + m) = val := Nat.mod_eq_of_lt hlt
    have hst : (ovCoreDFA A B hA hB).step
        (.revB (h + (m + 1)) val hm hval1
          (lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega)))) .zero =
        some (.revB (h + m) val (by omega) hval1 hlt) := by
      have hEq : (ovCoreDFA A B hA hB).step
          (.revB (h + (m + 1)) val hm hval1
            (lt_of_lt_of_le hval2 (Nat.pow_le_pow_right (by omega) (by omega)))) .zero =
          if OVAlpha.zero = ovBit (Nat.testBit val (h + m)) then
            some (.revB (h + m) (val % 2 ^ (h + m)) (by omega)
              (lt_of_le_of_lt (Nat.mod_le val _) hval1) (Nat.mod_lt _ (Nat.two_pow_pos (h + m))))
          else none := rfl
      rw [hEq]
      simp only [htb, ovBit_false, ↓reduceIte]
      exact congrArg some (OVState.toNat_injective (by simp [hmod]))
    rw [hst, Option.bind_some]
    exact ih (by omega)

private theorem div_pow_mul_pow_lt {k len rem val n : ℕ} (hlen : len < k) (hrem : rem ≤ len)
    (hval : val * 2 ^ (k - len) < n) :
    (val / 2 ^ rem) * 2 ^ (k - (len - rem)) < n := by
  have hsub : k - (len - rem) = rem + (k - len) := by omega
  rw [hsub, pow_add, ← mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.div_mul_le_self val _)) hval

private theorem val_lt_two_pow_of_mul_lt {k len val n : ℕ} (hlen : len < k)
    (hval : val * 2 ^ (k - len) < n) (hn : n < 2 ^ k) : val < 2 ^ len := by
  have h1 : val * 2 ^ (k - len) < 2 ^ len * 2 ^ (k - len) := by
    rw [← pow_add, show len + (k - len) = k by omega]
    exact lt_trans hval hn
  exact Nat.lt_of_mul_lt_mul_right h1

private theorem length_lt_two_pow_ovK_left (n₁ n₂ : ℕ) : n₁ < 2 ^ ovK n₁ n₂ := by
  have h1 : n₁ + n₂ < 2 ^ Nat.size (n₁ + n₂) := Nat.lt_size_self (n₁ + n₂)
  have h2 : 2 ^ Nat.size (n₁ + n₂) ≤ 2 ^ ovK n₁ n₂ :=
    Nat.pow_le_pow_right (by omega : 0 < 2) (le_max_left _ _)
  omega

private theorem length_lt_two_pow_ovK_right (n₁ n₂ : ℕ) : n₂ < 2 ^ ovK n₁ n₂ := by
  have h1 : n₁ + n₂ < 2 ^ Nat.size (n₁ + n₂) := Nat.lt_size_self (n₁ + n₂)
  have h2 : 2 ^ Nat.size (n₁ + n₂) ≤ 2 ^ ovK n₁ n₂ :=
    Nat.pow_le_pow_right (by omega : 0 < 2) (le_max_left _ _)
  omega

private theorem evalFrom_trie_prefix {n : ℕ} (hn : n < 2 ^ ovK A.length B.length)
    (node : ∀ (len val : ℕ), len < ovK A.length B.length →
      val * 2 ^ (ovK A.length B.length - len) < n →
      OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length))
    (hstep : ∀ (len val : ℕ) (hlen : len < ovK A.length B.length)
      (hval : val * 2 ^ (ovK A.length B.length - len) < n)
      (hlen' : len + 1 < ovK A.length B.length) (b : Bool)
      (hval' : (if b then 2 * val + 1 else 2 * val) *
        2 ^ (ovK A.length B.length - (len + 1)) < n),
      (ovCoreDFA A B hA hB).step (node len val hlen hval) (ovBit b) =
        some (node (len + 1) (if b then 2 * val + 1 else 2 * val) hlen' hval'))
    (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < n)
    (h0 : 0 * 2 ^ (ovK A.length B.length - 0) < n) :
    (ovCoreDFA A B hA hB).evalFrom (node 0 0 (ovK_pos A.length B.length) h0)
      (ovBinWord len val) = some (node len val hlen hval) := by
  have hnode_congr : ∀ {l₁ l₂ v₁ v₂ : ℕ} {h1 h2 h1' h2'},
      l₁ = l₂ → v₁ = v₂ → node l₁ v₁ h1 h2 = node l₂ v₂ h1' h2' := by
    rintro l _ v _ _ _ _ _ rfl rfl; rfl
  suffices ∀ (rem : ℕ) (hrem : rem ≤ len),
      (ovCoreDFA A B hA hB).evalFrom
        (node (len - rem) (val / 2 ^ rem) (by omega) (div_pow_mul_pow_lt hlen hrem hval))
        (ovBinWord rem (val % 2 ^ rem)) = some (node len val hlen hval) by
    have hlt : val < 2 ^ len := val_lt_two_pow_of_mul_lt hlen hval hn
    have hbase := this len le_rfl
    have hdiv : val / 2 ^ len = 0 := Nat.div_eq_of_lt hlt
    have hmod : val % 2 ^ len = val := Nat.mod_eq_of_lt hlt
    simp only [Nat.sub_self, hdiv, hmod] at hbase
    exact hbase
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, pow_zero, Nat.div_one, ovBinWord_zero_len, PDFA.evalFrom_nil]
  | succ r ih =>
    intro hrem
    have hbit_eq : Nat.testBit (val % 2 ^ (r + 1)) r = Nat.testBit val r := by
      rw [Nat.testBit_mod_two_pow]; simp
    have hmod_eq : (val % 2 ^ (r + 1)) % 2 ^ r = val % 2 ^ r :=
      Nat.mod_mod_of_dvd val (Nat.pow_dvd_pow 2 (Nat.le_succ r))
    have hval_step := testBit_mul_add_div' val (r + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hval_step
    have hstep_val : (if Nat.testBit val r then 2 * (val / 2 ^ (r + 1)) + 1
        else 2 * (val / 2 ^ (r + 1))) = val / 2 ^ r := by
      split_ifs at hval_step ⊢ <;> omega
    have hsub1 : len - (r + 1) + 1 = len - r := by omega
    have hok : (if Nat.testBit val r then 2 * (val / 2 ^ (r + 1)) + 1
        else 2 * (val / 2 ^ (r + 1))) *
        2 ^ (ovK A.length B.length - (len - (r + 1) + 1)) < n := by
      rw [hstep_val, hsub1]; exact div_pow_mul_pow_lt hlen (by omega) hval
    simp only [ovBinWord_succ, hbit_eq, hmod_eq, PDFA.evalFrom_cons]
    rw [hstep (len - (r + 1)) (val / 2 ^ (r + 1)) (by omega)
        (div_pow_mul_pow_lt hlen hrem hval) (by omega) (Nat.testBit val r) hok,
      Option.bind_some, hnode_congr hsub1 hstep_val]
    exact ih (by omega)

theorem evalFrom_entA_prefix (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < A.length) :
    (ovCoreDFA A B hA hB).evalFrom (.entA 0 0 (ovK_pos A.length B.length) (by simpa using hA))
      (ovBinWord len val) = some (.entA len val hlen hval) :=
  evalFrom_trie_prefix A B hA hB (length_lt_two_pow_ovK_left A.length B.length)
    (fun l v h1 h2 => .entA l v h1 h2)
    (fun _ _ _ _ h1 b h2 => by
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h2; simp [h1, h2]))
    len val hlen hval (by simpa using hA)

theorem evalFrom_entB_prefix (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < B.length) :
    (ovCoreDFA A B hA hB).evalFrom (.entB 0 0 (ovK_pos A.length B.length) (by simpa using hB))
      (ovBinWord len val) = some (.entB len val hlen hval) :=
  evalFrom_trie_prefix A B hA hB (length_lt_two_pow_ovK_right A.length B.length)
    (fun l v h1 h2 => .entB l v h1 h2)
    (fun _ _ _ _ h1 b h2 => by
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h2; simp [h1, h2]))
    len val hlen hval (by simpa using hB)

theorem evalFrom_fwdA_prefix (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < A.length) :
    (ovCoreDFA A B hA hB).evalFrom (.fwdA 0 0 (ovK_pos A.length B.length) (by simpa using hA))
      (ovBinWord len val) = some (.fwdA len val hlen hval) :=
  evalFrom_trie_prefix A B hA hB (length_lt_two_pow_ovK_left A.length B.length)
    (fun l v h1 h2 => .fwdA l v h1 h2)
    (fun _ _ _ _ h1 b h2 => by
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h2; simp [h1, h2]))
    len val hlen hval (by simpa using hA)

theorem evalFrom_fwdB_prefix (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < B.length) :
    (ovCoreDFA A B hA hB).evalFrom (.fwdB 0 0 (ovK_pos A.length B.length) (by simpa using hB))
      (ovBinWord len val) = some (.fwdB len val hlen hval) :=
  evalFrom_trie_prefix A B hA hB (length_lt_two_pow_ovK_right A.length B.length)
    (fun l v h1 h2 => .fwdB l v h1 h2)
    (fun _ _ _ _ h1 b h2 => by
      cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at h2; simp [h1, h2]))
    len val hlen hval (by simpa using hB)

private theorem evalFrom_trie_zeros {n : ℕ}
    (node : ∀ (len val : ℕ), len < ovK A.length B.length →
      val * 2 ^ (ovK A.length B.length - len) < n →
      OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length))
    (leaf : Fin n → OVState A.length B.length (OV.dim (A, B)) (ovK A.length B.length))
    (hto : ∀ (idx : Fin n) (rem : ℕ) (hrem : rem ≤ ovK A.length B.length) (hpos : 1 ≤ rem),
      let len := ovK A.length B.length - rem
      let val := idx.1 / 2 ^ rem
      (ovCoreDFA A B hA hB).evalFrom
        (node len val (by omega)
          (lt_of_le_of_lt (by
            have hsub : ovK A.length B.length - len = rem := by omega
            rw [hsub]; exact Nat.div_mul_le_self idx.1 _) idx.2))
        (ovBinWord rem (idx.1 % 2 ^ rem)) = some (leaf idx))
    (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < n) :
    (ovCoreDFA A B hA hB).evalFrom (node len val hlen hval)
      (List.replicate (ovK A.length B.length - len) .zero) =
      some (leaf ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩) := by
  have h := hto ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩
    (ovK A.length B.length - len) (by omega) (by omega)
  have hdiv : (val * 2 ^ (ovK A.length B.length - len)) / 2 ^ (ovK A.length B.length - len) =
      val := Nat.mul_div_cancel val (Nat.two_pow_pos _)
  have hmod : (val * 2 ^ (ovK A.length B.length - len)) % 2 ^ (ovK A.length B.length - len) =
      0 := Nat.mul_mod_left val _
  have hsub : ovK A.length B.length - (ovK A.length B.length - len) = len := by omega
  have hnode : ∀ {l₁ l₂ v₁ v₂ : ℕ} {h1 h2 h1' h2'},
      l₁ = l₂ → v₁ = v₂ → node l₁ v₁ h1 h2 = node l₂ v₂ h1' h2' := by
    rintro l _ v _ _ _ _ _ rfl rfl; rfl
  rw [← ovBinWord_zero]
  convert h using 2
  · exact hnode hsub.symm hdiv.symm
  · rw [hmod]

theorem evalFrom_entA_zeros (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < A.length) :
    (ovCoreDFA A B hA hB).evalFrom (.entA len val hlen hval)
      (List.replicate (ovK A.length B.length - len) .zero) =
      some (.entALeaf ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩) :=
  evalFrom_trie_zeros A B hA hB (fun l v h1 h2 => .entA l v h1 h2) .entALeaf
    (evalFrom_entA_to_leaf A B hA hB) len val hlen hval

theorem evalFrom_entB_zeros (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < B.length) :
    (ovCoreDFA A B hA hB).evalFrom (.entB len val hlen hval)
      (List.replicate (ovK A.length B.length - len) .zero) =
      some (.entBLeaf ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩) :=
  evalFrom_trie_zeros A B hA hB (fun l v h1 h2 => .entB l v h1 h2) .entBLeaf
    (evalFrom_entB_to_leaf A B hA hB) len val hlen hval

theorem evalFrom_fwdA_zeros (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < A.length) :
    (ovCoreDFA A B hA hB).evalFrom (.fwdA len val hlen hval)
      (List.replicate (ovK A.length B.length - len) .zero) =
      some (.tailA ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩ ⟨0, by omega⟩) :=
  evalFrom_trie_zeros A B hA hB (fun l v h1 h2 => .fwdA l v h1 h2)
    (fun x => .tailA x ⟨0, by omega⟩) (evalFrom_fwdA_to_tail A B hA hB) len val hlen hval

theorem evalFrom_fwdB_zeros (len val : ℕ) (hlen : len < ovK A.length B.length)
    (hval : val * 2 ^ (ovK A.length B.length - len) < B.length) :
    (ovCoreDFA A B hA hB).evalFrom (.fwdB len val hlen hval)
      (List.replicate (ovK A.length B.length - len) .zero) =
      some (.sepB5 ⟨val * 2 ^ (ovK A.length B.length - len), hval⟩ ⟨0, by omega⟩) :=
  evalFrom_trie_zeros A B hA hB (fun l v h1 h2 => .fwdB l v h1 h2)
    (fun x => .sepB5 x ⟨0, by omega⟩) (evalFrom_fwdB_to_sepB5 A B hA hB) len val hlen hval

end ChainHelpers

end Papers.arxiv_2504_19537
