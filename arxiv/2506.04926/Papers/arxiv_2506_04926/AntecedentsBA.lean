module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Anaïs Denis, Bastien
   Cazaux, "Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the
   Extended Burrows-Wheeler Transform", arXiv:2506.04926, https://arxiv.org/abs/2506.04926.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.LinearAlgebra.Matrix.CirculantPrimeDivisibility
public import Papers.arxiv_2506_04926.BestDecomp
public import Papers.arxiv_2506_04926.EBWTInversion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Antecedents of $(ba)^n$, Ratio Unboundedness, and Appendix Results

Formalizes Section 5 (`sec:antecedents_ba`, `main.tex:381-544`), Theorem 3 (`thm:ratio`,
`main.tex:254-262`), Appendix A (`app:artin_conjecture`, `prop:mantaci`, `main.tex:554-565`),
and Appendix B (`app:proof_matrix_invertible`, `lemma:matrix_invertible`, `main.tex:517-520,
566-578`) of *Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the
Extended Burrows-Wheeler Transform* (`arXiv:2506.04926`).

## Main definitions

- `baPow`: the alternating binary word $(ba)^n$ over `Bool` (`false` = $a < b$ = `true`).
- `W_ba`: the canonical eBWT antecedent multiset $W(n) = \texttt{invertEBWT}((ba)^n)$ with
  $\texttt{ebwt}(W(n)) = (ba)^n$.
- `shiftMatrix`: the $k \times k$ cyclic shift matrix $S$, realized via `Matrix.rowCirculant`
  from `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`.

## Main results

- `lemma_matrix_invertible`: Lemma 3 (`lemma:matrix_invertible`, Appendix B, `main.tex:517-520,
  566-578`): $2S - I$ is invertible with inverse $(2^k - 1)^{-1} C(1, 2, \dots, 2^{k-1})$.
- `no_cycle_length_one_baPow`, `cycle_length_two_baPow_mod_three`,
  `no_cycle_of_dvd_baPow`: Section 5 cycle-length obstructions via the linear system
  $(2S - I)\mathbf{i} = (nI + S)\mathbf{t}$.
- `thm_infinite_n`: Theorem 4 (`thm:infinite_n`, `main.tex:387-389`), proving that for every
  $k \ge 1$ there are infinitely many $n \ge 1$ for which every word in $W(n)$ has length $> k$.
- `thm_ratio`: Theorem 3 (`thm:ratio`, `main.tex:254-256`), proving that over any finite
  nontrivial ordered alphabet, the worst-to-best ratio
  $\max_{W \in \mathcal{D}_k(w)} \rho(W) / \min_{W \in \mathcal{D}_k(w)} \rho(W)$ is unbounded.
- `prop_mantaci_counterexample_one`, `prop_mantaci_counterexample_four`,
  `prop_mantaci_repaired`: refutation of both directions of the literal modulus-$n+1$ statement
  in Appendix A (`prop:mantaci`, `main.tex:558-560`) and proof of the exact repaired
  characterization modulo $2n + 1$ using `Nat.GeneratesUnitsMod`.
-/

public section

namespace Papers.arxiv_2506_04926

open Cslib.Algorithms.Lean.BurrowsWheeler
open scoped Matrix

/-! ### The Alternating Word $(ba)^n$ and Its eBWT Antecedent $W(n)$ (`main.tex:383-401`) -/

section AlternatingBA

/-- The alternating binary word $(ba)^n$ over `Bool` (`false < true` represents $a < b$). -/
def baPow (n : ℕ) : List Bool :=
  wordPow [true, false] n

/-- The canonical eBWT antecedent multiset $W(n)$ satisfying $\texttt{ebwt}(W(n)) = (ba)^n$
(`main.tex:383`). -/
noncomputable def W_ba (n : ℕ) : Multiset (List Bool) :=
  invertEBWT (baPow n)

theorem length_baPow (n : ℕ) : (baPow n).length = 2 * n := by
  rw [baPow, length_wordPow]
  simp [Nat.mul_comm]

theorem getElem_baPow (n : ℕ) {i : ℕ} (hi : i < (baPow n).length) :
    (baPow n)[i] = decide (i % 2 = 0) := by
  have hi' : i < (wordPow [true, false] n).length := hi
  have h := getElem_wordPow (v := [true, false]) (n := n) (i := i) hi'
  refine Eq.trans (by rfl : (baPow n)[i]'hi = (wordPow [true, false] n)[i]'hi') (h.trans ?_)
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · simp [h0]
  · simp [h1]

theorem baPow_no_adj_eq (n : ℕ) (i : ℕ) (hi : i + 1 < (baPow n).length) :
    (baPow n)[i]'(by omega) ≠ (baPow n)[i + 1]'hi := by
  rw [getElem_baPow, getElem_baPow]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · have h1' : (i + 1) % 2 = 1 := by omega
    simp [h0, h1']
  · have h0' : (i + 1) % 2 = 0 := by omega
    simp [h1, h0']

theorem ebwt_W_ba (n : ℕ) : ebwt (W_ba n) = baPow n :=
  ebwt_invertEBWT (baPow n)

theorem runs_baPow {n : ℕ} (hn : 1 ≤ n) : runs (baPow n) = 2 * n - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [baPow, wordPow_one]
      simp [runs_cons_cons]
    | succ k =>
      have hne1 : ([true, false] : List Bool) ≠ [] := List.cons_ne_nil _ _
      have hne2 : baPow (k + 1) ≠ [] := by
        rw [← List.length_pos_iff, length_baPow]; omega
      rw [baPow, wordPow_succ]
      change runs ([true, false] ++ baPow (k + 1)) = _
      rw [runs_append_of_ne_nil hne1 hne2, ih (by omega)]
      have hhead : (baPow (k + 1)).head hne2 = true := by
        rw [List.head_eq_getElem_zero, getElem_baPow]
        simp
      rw [hhead]
      have hruns2 : runs [true, false] = 1 := by simp [runs_cons_cons]
      simp [hruns2]
      omega

theorem rho_W_ba {n : ℕ} (hn : 1 ≤ n) : rho (W_ba n) = 2 * n - 1 := by
  rw [rho_eq_runs_ebwt, ebwt_W_ba, runs_baPow hn]

theorem sum_lengths_W_ba (n : ℕ) : ((W_ba n).map List.length).sum = 2 * n := by
  rw [← length_ebwtMatrix, ← length_ebwt, ebwt_W_ba, length_baPow]

theorem W_ba_ne_zero {n : ℕ} (hn : 1 ≤ n) : W_ba n ≠ 0 := by
  intro h
  have hs := sum_lengths_W_ba n
  rw [h] at hs
  simp at hs
  omega

/-- Any multiset `W` with `ebwt W = (ba)^n` has every nonempty word's length realized in `W_ba n`
(`main.tex:383`). -/
theorem unique_lengths_of_ebwt_eq_baPow {W : Multiset (List Bool)} {n : ℕ}
    (hW : ebwt W = baPow n) {w : List Bool} (hw : w ∈ W) (hwne : w ≠ []) :
    ∃ u ∈ W_ba n, u.length = w.length := by
  have hno : ∀ i (hi : i + 1 < (ebwt W).length),
      (ebwt W)[i]'(by omega) ≠ (ebwt W)[i + 1]'hi := by
    intro i hi
    have hi' : i + 1 < (baPow n).length := by rwa [← hW]
    have h1 : (ebwt W)[i]'(by omega) = (baPow n)[i]'(by omega) := by simp [hW]
    have h2 : (ebwt W)[i + 1]'hi = (baPow n)[i + 1]'hi' := by simp [hW]
    rw [h1, h2]
    exact baPow_no_adj_eq n i hi'
  simpa [W_ba, hW] using mem_lengths_of_ebwt_no_adj_eq hno hw hwne

/-- Prefix character counts in `(ba)^n` (`main.tex:397-401`). -/
private theorem count_take_baPow (n : ℕ) :
    ∀ r ≤ 2 * n,
      ((baPow n).take r).count false = r / 2 ∧
      ((baPow n).take r).count true = (r + 1) / 2 := by
  intro r hr
  induction r with
  | zero => simp
  | succ m ih =>
    have hm : m < (baPow n).length := by rw [length_baPow]; omega
    have hih := ih (by omega)
    rw [List.take_add_one, List.getElem?_eq_getElem hm, Option.toList_some,
      List.count_append, List.count_append, getElem_baPow n hm]
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp only [h0, decide_true, List.count_singleton]
      constructor <;> simp <;> omega
    · simp only [h1, Nat.one_ne_zero, decide_false, List.count_singleton]
      constructor <;> simp <;> omega

private theorem countP_lt_baPow_true (n : ℕ) : (baPow n).countP (· < true) = n := by
  have h1 : (baPow n).countP (· < true) = (baPow n).count false := by
    rw [List.count_eq_countP]
    refine List.countP_congr fun b _ => ?_
    cases b <;> decide
  rw [h1]
  have htake : (baPow n).take (2 * n) = baPow n :=
    List.take_of_length_le (by rw [length_baPow])
  have hc := (count_take_baPow n (2 * n) le_rfl).1
  rw [htake] at hc
  omega

/-- Explicit formula for `lfMap (baPow n)` (`main.tex:399-400`). -/
theorem lfMap_baPow (n : ℕ) {r : ℕ} (hr : r < 2 * n) :
    lfMap (baPow n) r = if r % 2 = 0 then n + r / 2 else r / 2 := by
  have hr' : r < (baPow n).length := by rw [length_baPow]; exact hr
  have hget : (baPow n)[r]? = some (decide (r % 2 = 0)) := by
    rw [List.getElem?_eq_getElem hr', getElem_baPow n hr']
  simp only [lfMap, hget]
  have hcnt := count_take_baPow n r (le_of_lt hr)
  rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
  · simp only [h0, decide_true, ↓reduceIte, countP_lt_baPow_true, hcnt.2]
    omega
  · simp only [h1, Nat.one_ne_zero, decide_false, ↓reduceIte, hcnt.1]
    have hlt0 : (baPow n).countP (· < false) = 0 := by
      rw [List.countP_eq_zero]
      intro b _
      cases b <;> decide
    rw [hlt0, Nat.zero_add]

theorem val_lfPerm_baPow (n : ℕ) (r : Fin (baPow n).length) :
    (lfPerm (baPow n) r).val = if r.val % 2 = 0 then n + r.val / 2 else r.val / 2 := by
  have hr : r.val < 2 * n := length_baPow n ▸ r.isLt
  rw [val_lfPerm, lfMap_baPow n hr]

/-- Explicit formula for `flPerm (baPow n)` (`main.tex:399-400`). -/
theorem val_flPerm_baPow (n : ℕ) (r : Fin (baPow n).length) :
    (flPerm (baPow n) r).val = if r.val < n then 2 * r.val + 1 else 2 * (r.val - n) := by
  have hr : r.val < 2 * n := length_baPow n ▸ r.isLt
  set sVal := if r.val < n then 2 * r.val + 1 else 2 * (r.val - n)
  have hs_lt : sVal < (baPow n).length := by
    rw [length_baPow]; dsimp only [sVal]; split_ifs <;> omega
  let s : Fin (baPow n).length := ⟨sVal, hs_lt⟩
  have hlf : lfPerm (baPow n) s = r := by
    apply Fin.ext
    rw [val_lfPerm_baPow]
    dsimp only [s, sVal]
    split_ifs <;> omega
  have hfl : flPerm (baPow n) r = s := by
    rw [← hlf, flPerm_lfPerm]
  exact congrArg Fin.val hfl

/-- In 1-indexed coordinates modulo `2 * n + 1`, `flPerm (baPow n)` acts by multiplication by
`2`. -/
theorem flPerm_baPow_zmod (n : ℕ) (r : Fin (baPow n).length) :
    (((flPerm (baPow n) r).val + 1 : ℕ) : ZMod (2 * n + 1)) =
      (2 : ZMod (2 * n + 1)) * ((r.val + 1 : ℕ) : ZMod (2 * n + 1)) := by
  have hr : r.val < 2 * n := length_baPow n ▸ r.isLt
  rw [val_flPerm_baPow]
  split_ifs with hlt
  · have hnat : 2 * r.val + 1 + 1 = 2 * (r.val + 1) := by omega
    rw [hnat, Nat.cast_mul, Nat.cast_ofNat]
  · have hnat : 2 * (r.val - n) + 1 + (2 * n + 1) = 2 * (r.val + 1) := by omega
    have hcast : ((2 * (r.val - n) + 1 + (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) =
        ((2 * (r.val + 1) : ℕ) : ZMod (2 * n + 1)) := by rw [hnat]
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast

/-- Iterates of `flPerm (baPow n)` act by powers of `2` in `ZMod (2 * n + 1)`. -/
theorem iterate_flPerm_baPow_zmod (n : ℕ) (r : Fin (baPow n).length) (t : ℕ) :
    ((((flPerm (baPow n))^[t] r).val + 1 : ℕ) : ZMod (2 * n + 1)) =
      (2 : ZMod (2 * n + 1)) ^ t * ((r.val + 1 : ℕ) : ZMod (2 * n + 1)) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', flPerm_baPow_zmod, ih, pow_succ', mul_assoc]

end AlternatingBA

/-! ### Lemma 3: Invertibility of the Circulant Matrix $2S - I$ (`main.tex:517-520, 566-578`) -/

section CirculantInverse

/-- The $k \times k$ cyclic shift matrix $S$ (`main.tex:466-472`), defined as a row-circulant
matrix via `Matrix.rowCirculant` from `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`. -/
def shiftMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.rowCirculant fun j : Fin k => if j.val = 1 % k then (1 : ℚ) else 0

theorem shiftMatrix_apply (k : ℕ) (i j : Fin k) :
    shiftMatrix k i j = if (j - i).val = 1 % k then (1 : ℚ) else 0 := by
  simp [shiftMatrix, Matrix.rowCirculant_apply]

theorem shiftMatrix_mulVec {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℚ) (i : Fin k) :
    (shiftMatrix k *ᵥ v) i = v (i + ⟨1, by omega⟩) := by
  have : NeZero k := ⟨by omega⟩
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (i + ⟨1, by omega⟩)]
  · rw [shiftMatrix_apply, add_sub_cancel_left]
    simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
  · intro l _ hne
    rw [shiftMatrix_apply]
    have hneq : (l - i).val ≠ 1 % k := by
      rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
      intro hval
      apply hne
      have hsub : l - i = ⟨1, by omega⟩ := Fin.ext hval
      exact eq_add_of_sub_eq' hsub
    simp [hneq]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- **Lemma 3** (`lemma:matrix_invertible`, Appendix B, `main.tex:517-520, 566-578`): for any
$k \ge 1$, the row-circulant matrix $2S - I$ is invertible over $\mathbb{Q}$, with inverse
$(2S - I)^{-1} = \frac{1}{2^k - 1} C(1, 2, \dots, 2^{k-1})$. -/
theorem lemma_matrix_invertible {k : ℕ} (hk : 1 ≤ k) :
    IsUnit ((2 : ℚ) • shiftMatrix k - 1) ∧
    ((2 : ℚ) • shiftMatrix k - 1)⁻¹ =
      ((2 ^ k - 1 : ℚ)⁻¹) • Matrix.rowCirculant (fun j : Fin k => (2 : ℚ) ^ j.val) := by
  have : NeZero k := ⟨by omega⟩
  set P : Matrix (Fin k) (Fin k) ℚ := (2 : ℚ) • shiftMatrix k - 1
  set Q : Matrix (Fin k) (Fin k) ℚ :=
    ((2 ^ k - 1 : ℚ)⁻¹) • Matrix.rowCirculant (fun j : Fin k => (2 : ℚ) ^ j.val)
  have hden_ne : (2 ^ k - 1 : ℚ) ≠ 0 := by
    have hpow : (2 : ℕ) ≤ 2 ^ k := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hq : (2 : ℚ) ≤ (2 : ℚ) ^ k := by exact_mod_cast hpow
    linarith
  have hP_rc : P = Matrix.rowCirculant
      (fun j : Fin k => (2 : ℚ) * (if j.val = 1 % k then 1 else 0) - if j = 0 then 1 else 0) := by
    ext i j
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, shiftMatrix_apply,
      Matrix.one_apply, Matrix.rowCirculant_apply, sub_eq_zero, eq_comm]
  have hQ_rc : Q = Matrix.rowCirculant (fun j : Fin k => (2 ^ k - 1 : ℚ)⁻¹ * (2 : ℚ) ^ j.val) := by
    ext i j
    simp [Q, Matrix.smul_apply, Matrix.rowCirculant_apply]
  have hPQ : P * Q = 1 := by
    by_cases hk1 : k = 1
    · subst hk1
      ext i j
      fin_cases i; fin_cases j
      simp [P, Q, Matrix.mul_apply, shiftMatrix_apply]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hsum : (∑ l : Fin k, P i l * Q l j) =
          (2 : ℚ) * Q (i + ⟨1, by omega⟩) j - Q i j := by
        have hP_split : ∀ l : Fin k, P i l * Q l j =
            (2 : ℚ) * (shiftMatrix k i l * Q l j) -
            (1 : Matrix (Fin k) (Fin k) ℚ) i l * Q l j := by
          intro l
          simp only [P, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        simp_rw [hP_split]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h1 : (∑ l : Fin k, shiftMatrix k i l * Q l j) = Q (i + ⟨1, by omega⟩) j := by
          simpa [Matrix.mulVec, dotProduct] using shiftMatrix_mulVec hk2 (fun l => Q l j) i
        have h2 : (∑ l : Fin k, (1 : Matrix (Fin k) (Fin k) ℚ) i l * Q l j) = Q i j := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [h1, h2]
      rw [hsum]
      simp only [Q, Matrix.smul_apply, smul_eq_mul, Matrix.rowCirculant_apply]
      by_cases hij : i = j
      · subst hij
        have hval0 : (i - i).val = 0 := by simp
        have hval1 : (i - (i + ⟨1, by omega⟩)).val = k - 1 := by
          have heq : i - (i + ⟨1, by omega⟩) = -⟨1, by omega⟩ := by abel
          rw [heq, Fin.val_neg]
          simp
        rw [hval0, hval1]
        have hpow_k : (2 : ℚ) * (2 : ℚ) ^ (k - 1) = (2 : ℚ) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        simp only [↓reduceIte, pow_zero]
        have hnum : (2 : ℚ) * ((2 ^ k - 1 : ℚ)⁻¹ * (2 : ℚ) ^ (k - 1)) -
            (2 ^ k - 1 : ℚ)⁻¹ * 1 = (2 ^ k - 1 : ℚ)⁻¹ * ((2 : ℚ) * (2 : ℚ) ^ (k - 1) - 1) := by
          ring
        rw [hnum, hpow_k, inv_mul_cancel₀ hden_ne]
      · simp only [hij, ↓reduceIte]
        set p := (j - i).val
        have hp_pos : 1 ≤ p := by
          have hne0 : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
          have : (j - i).val ≠ 0 := fun h => hne0 (Fin.ext h)
          omega
        have hval_sub : (j - (i + ⟨1, by omega⟩)).val = p - 1 := by
          have h1_fin : (⟨1, by omega⟩ : Fin k) = 1 :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < k)])
          have heq : j - (i + ⟨1, by omega⟩) = (j - i) - 1 := by
            rw [h1_fin]; abel
          rw [heq, Fin.val_sub_one_of_ne_zero (sub_ne_zero.mpr (Ne.symm hij))]
        rw [hval_sub]
        have hpow_p : (2 : ℚ) * (2 : ℚ) ^ (p - 1) = (2 : ℚ) ^ p := by
          rw [← pow_succ', Nat.sub_add_cancel hp_pos]
        have hnum : (2 : ℚ) * ((2 ^ k - 1 : ℚ)⁻¹ * (2 : ℚ) ^ (p - 1)) -
            (2 ^ k - 1 : ℚ)⁻¹ * (2 : ℚ) ^ p =
            (2 ^ k - 1 : ℚ)⁻¹ * ((2 : ℚ) * (2 : ℚ) ^ (p - 1) - (2 : ℚ) ^ p) := by ring
        rw [hnum, hpow_p, sub_self, mul_zero]
  have hQP : Q * P = 1 := by
    rw [hP_rc, hQ_rc, Matrix.rowCirculant_mul_comm, ← hP_rc, ← hQ_rc, hPQ]
  refine ⟨⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, Matrix.inv_eq_right_inv hPQ⟩

end CirculantInverse

/-! ### Cycle Obstructions and Theorem 4 (`thm:infinite_n`, `main.tex:387-544`) -/

section CycleObstructions

/-- **Section 5, $k = 1$** (`main.tex:403`): for every $n$, `flPerm (baPow n)` has no fixed
points (no cycles of length $1$). -/
theorem no_cycle_length_one_baPow (n : ℕ) (r : Fin (baPow n).length) :
    Function.minimalPeriod (flPerm (baPow n)) r ≠ 1 := by
  intro h1
  have hfix : flPerm (baPow n) r = r := by
    have := Function.iterate_minimalPeriod (f := flPerm (baPow n)) (x := r)
    rwa [h1, Function.iterate_one] at this
  have hval := congrArg Fin.val hfix
  rw [val_flPerm_baPow] at hval
  have hr : r.val < 2 * n := length_baPow n ▸ r.isLt
  split_ifs at hval <;> omega

/-- **Section 5, $k = 2$** (`main.tex:405-442`): a cycle of length $2$ in `flPerm (baPow n)`
can occur only when $n \equiv 1 \pmod 3$. -/
theorem cycle_length_two_baPow_mod_three (n : ℕ) (r : Fin (baPow n).length)
    (h2 : Function.minimalPeriod (flPerm (baPow n)) r = 2) :
    n % 3 = 1 := by
  have hper : (flPerm (baPow n))^[2] r = r := by
    rw [← h2]; exact Function.iterate_minimalPeriod
  have hz := iterate_flPerm_baPow_zmod n r 2
  rw [hper] at hz
  have hmul : (3 : ZMod (2 * n + 1)) * ((r.val + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := by
    have : ((2 : ZMod (2 * n + 1)) ^ 2 - 1) * ((r.val + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := by
      rw [sub_mul, one_mul, ← hz, sub_self]
    convert this using 1
    ring
  have hdvd : (2 * n + 1) ∣ 3 * (r.val + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hmul
  have hr : r.val < 2 * n := length_baPow n ▸ r.isLt
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 1 ≤ q := by nlinarith
  have hq_lt : q ≤ 2 := by nlinarith
  have hq_cases : q = 1 ∨ q = 2 := by omega
  rcases hq_cases with rfl | rfl <;> omega

/-- Helper: $\sum_{l \in \mathrm{Fin}\, d} 2^l = 2^d - 1$. -/
private theorem sum_two_pow_fin (d : ℕ) : (∑ l : Fin d, 2 ^ l.val) = 2 ^ d - 1 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [pow_succ']
    omega

/-- **Section 5, general $d \ge 2$ matrix-system obstruction** (`main.tex:444-543`):
if `(2 ^ d - 1) ∣ n`, then `flPerm (baPow n)` has no cycle of length `d`. -/
theorem no_cycle_of_dvd_baPow {n d : ℕ} (hd : 2 ≤ d)
    (hdvd : (2 ^ d - 1) ∣ n) (r : Fin (baPow n).length) :
    Function.minimalPeriod (flPerm (baPow n)) r ≠ d := by
  intro hper_fl
  have : NeZero d := ⟨by omega⟩
  -- `lfPerm` and `flPerm` are inverse permutations, so `(lfPerm)^[d] r = r`.
  have hper_lf : (lfPerm (baPow n))^[d] r = r := by
    have hfl : (flPerm (baPow n))^[d] r = r := by
      rw [← hper_fl]; exact Function.iterate_minimalPeriod
    have hinv : ∀ m : ℕ, (lfPerm (baPow n))^[m] ((flPerm (baPow n))^[m] r) = r := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply', lfPerm_flPerm, ih]
    simpa [hfl] using hinv d
  -- Enumerate the LF-cycle `pos j = (lfPerm)^[j] r`.
  let pos : Fin d → Fin (baPow n).length := fun j => (lfPerm (baPow n))^[j.val] r
  have hpos_step : ∀ j : Fin d, pos (j + ⟨1, by omega⟩) = lfPerm (baPow n) (pos j) := by
    intro j
    dsimp only [pos]
    by_cases hlast : j.val + 1 < d
    · have hval : (j + ⟨1, by omega⟩).val = j.val + 1 := by
        rw [Fin.val_add, Nat.mod_eq_of_lt hlast]
      rw [hval, Function.iterate_succ_apply']
    · have hj : j.val + 1 = d := by omega
      have hval : (j + ⟨1, by omega⟩).val = 0 := by
        rw [Fin.val_add, hj, Nat.mod_self]
      rw [hval, Function.iterate_zero_apply, ← Function.iterate_succ_apply' (lfPerm (baPow n)),
        Nat.succ_eq_add_one, hj, hper_lf]
  -- Define `tNat j ∈ {0, 1}` and `iNat j ∈ {1, ..., n}` (`main.tex:445-447`).
  let tNat : Fin d → ℕ := fun j => if (pos j).val < n then 0 else 1
  let iNat : Fin d → ℕ := fun j => if (pos j).val < n then (pos j).val + 1 else (pos j).val - n + 1
  have hi_bounds : ∀ j : Fin d, 1 ≤ iNat j ∧ iNat j ≤ n := by
    intro j
    have hlt : (pos j).val < 2 * n := length_baPow n ▸ (pos j).isLt
    dsimp only [iNat]; split_ifs <;> omega
  have ht_le : ∀ j : Fin d, tNat j ≤ 1 := by
    intro j; dsimp only [tNat]; split_ifs <;> omega
  -- Verify the scalar recurrence `n * t_j + i_j = 2 * i_{j+1} - t_{j+1}` (`main.tex:454-456`).
  have hrec : ∀ j : Fin d,
      n * tNat j + iNat j + tNat (j + ⟨1, by omega⟩) = 2 * iNat (j + ⟨1, by omega⟩) := by
    intro j
    have hfl_eq : flPerm (baPow n) (pos (j + ⟨1, by omega⟩)) = pos j := by
      rw [hpos_step j, flPerm_lfPerm]
    have hval := congrArg Fin.val hfl_eq
    rw [val_flPerm_baPow] at hval
    have hlt1 : (pos j).val < 2 * n := length_baPow n ▸ (pos j).isLt
    have hlt2 : (pos (j + ⟨1, by omega⟩)).val < 2 * n :=
      length_baPow n ▸ (pos (j + ⟨1, by omega⟩)).isLt
    dsimp only [tNat, iNat]
    split_ifs at hval ⊢ <;> omega
  -- Rewrite in matrix form `(2S - I) *ᵥ i = (nI + S) *ᵥ t` over `ℚ` (`main.tex:492`).
  let iVec : Fin d → ℚ := fun j => (iNat j : ℚ)
  let tVec : Fin d → ℚ := fun j => (tNat j : ℚ)
  have hmat : ((2 : ℚ) • shiftMatrix d - 1) *ᵥ iVec =
      ((n : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) + shiftMatrix d) *ᵥ tVec := by
    ext j
    have hrec_q : (n : ℚ) * tVec j + iVec j + tVec (j + ⟨1, by omega⟩) =
        2 * iVec (j + ⟨1, by omega⟩) := by
      dsimp only [iVec, tVec]
      exact_mod_cast hrec j
    have hlhs : (((2 : ℚ) • shiftMatrix d - 1) *ᵥ iVec) j =
        2 * iVec (j + ⟨1, by omega⟩) - iVec j := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, shiftMatrix_mulVec hd]
    have hrhs : (((n : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) + shiftMatrix d) *ᵥ tVec) j =
        (n : ℚ) * tVec j + tVec (j + ⟨1, by omega⟩) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, shiftMatrix_mulVec hd]
    rw [hlhs, hrhs]
    linarith
  -- Apply Lemma 3 (`lemma_matrix_invertible`) to solve for `iVec` (`main.tex:527-534`).
  obtain ⟨hunit, hinv⟩ := lemma_matrix_invertible (k := d) (by omega)
  set C : Matrix (Fin d) (Fin d) ℚ := Matrix.rowCirculant (fun l : Fin d => (2 : ℚ) ^ l.val)
  have hmul_inv : ((2 : ℚ) • shiftMatrix d - 1)⁻¹ * ((2 : ℚ) • shiftMatrix d - 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hsol : iVec =
      ((2 ^ d - 1 : ℚ)⁻¹) • (C *ᵥ (((n : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) +
        shiftMatrix d) *ᵥ tVec)) := by
    have h1 := congrArg (((2 : ℚ) • shiftMatrix d - 1)⁻¹ *ᵥ ·) hmat
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, hinv, Matrix.smul_mulVec] at h1
    exact h1
  -- Extract the exact natural-number formula `(2^d - 1) * i_0 = α * n + β` (`main.tex:533-536`).
  let α : ℕ := ∑ l : Fin d, 2 ^ l.val * tNat l
  let β : ℕ := ∑ l : Fin d, 2 ^ (l - ⟨1, by omega⟩).val * tNat l
  have hpow_ge : 2 ≤ 2 ^ d := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hden_ne : (2 ^ d - 1 : ℚ) ≠ 0 := by
    have hq : (2 : ℚ) ≤ (2 : ℚ) ^ d := by exact_mod_cast hpow_ge
    linarith
  have heq_q : ((2 ^ d - 1 : ℚ)) * iVec 0 = (α : ℚ) * (n : ℚ) + (β : ℚ) := by
    have h0 := congrFun hsol 0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    have hmul : (2 ^ d - 1 : ℚ) * iVec 0 =
        (C *ᵥ (((n : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ) + shiftMatrix d) *ᵥ tVec)) 0 := by
      rw [h0, ← mul_assoc, mul_inv_cancel₀ hden_ne, one_mul]
    rw [hmul, Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hC1 : (C *ᵥ tVec) 0 = (α : ℚ) := by
      simp only [C, Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, sub_zero, α, tVec,
        Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hC2 : (C *ᵥ (shiftMatrix d *ᵥ tVec)) 0 = (β : ℚ) := by
      simp only [C, Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, sub_zero, β, tVec,
        Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      refine Finset.sum_equiv (Equiv.addRight (⟨1, by omega⟩ : Fin d)) (fun _ => by simp)
        fun m _ => ?_
      have hs : (shiftMatrix d *ᵥ fun j => (tNat j : ℚ)) m = (tNat (m + ⟨1, by omega⟩) : ℚ) :=
        shiftMatrix_mulVec hd (fun j => (tNat j : ℚ)) m
      change (2 : ℚ) ^ m.val * (shiftMatrix d *ᵥ fun j => (tNat j : ℚ)) m =
        (2 : ℚ) ^ ((m + ⟨1, by omega⟩) - ⟨1, by omega⟩).val * (tNat (m + ⟨1, by omega⟩) : ℚ)
      rw [hs, add_sub_cancel_right]
    rw [hC1, hC2]
    ring
  have heq_nat : (2 ^ d - 1) * iNat 0 = α * n + β := by
    have hcast : (((2 ^ d - 1) * iNat 0 : ℕ) : ℚ) = ((α * n + β : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 ^ d)]
      exact heq_q
    exact Nat.cast_injective hcast
  -- Show `0 < β < 2^d - 1` because `tNat` is neither identically `0` nor identically `1`.
  have hsum_shifted : (∑ l : Fin d, 2 ^ (l - ⟨1, by omega⟩).val) = 2 ^ d - 1 := by
    have hbij : (∑ l : Fin d, 2 ^ (l - ⟨1, by omega⟩).val) = ∑ m : Fin d, 2 ^ m.val :=
      Finset.sum_equiv (Equiv.subRight (⟨1, by omega⟩ : Fin d)) (fun _ => by simp)
        fun _ _ => rfl
    rw [hbij, sum_two_pow_fin]
  have hβ_pos : 0 < β := by
    by_contra h0
    have hβ0 : β = 0 := by omega
    have hall0 : ∀ l : Fin d, tNat l = 0 := by
      intro l
      have hterm : 2 ^ (l - ⟨1, by omega⟩).val * tNat l = 0 :=
        (Finset.sum_eq_zero_iff.mp hβ0) l (Finset.mem_univ l)
      have hpow_pos : 0 < 2 ^ (l - ⟨1, by omega⟩).val := Nat.pos_of_ne_zero (by positivity)
      exact (Nat.mul_eq_zero.mp hterm).resolve_left (by omega)
    have hα0 : α = 0 := Finset.sum_eq_zero fun l _ => by simp [hall0 l]
    rw [hα0, hβ0] at heq_nat
    have hi0 := (hi_bounds 0).1
    have hpos_prod : 0 < (2 ^ d - 1) * iNat 0 := Nat.mul_pos (by omega) hi0
    omega
  have hβ_lt : β < 2 ^ d - 1 := by
    have hex0 : ∃ l₀ : Fin d, tNat l₀ = 0 := by
      by_contra hall1
      push Not at hall1
      have ht1 : ∀ l : Fin d, tNat l = 1 := fun l => by
        have := ht_le l; have := hall1 l; omega
      have hα_eq : α = 2 ^ d - 1 := by
        simp only [α, ht1, mul_one, sum_two_pow_fin]
      have hβ_eq : β = 2 ^ d - 1 := by
        simp only [β, ht1, mul_one, hsum_shifted]
      rw [hα_eq, hβ_eq] at heq_nat
      have hmul_eq : (2 ^ d - 1) * iNat 0 = (2 ^ d - 1) * (n + 1) := by
        calc (2 ^ d - 1) * iNat 0 = (2 ^ d - 1) * n + (2 ^ d - 1) := heq_nat
          _ = (2 ^ d - 1) * (n + 1) := by ring
      have hi_eq : iNat 0 = n + 1 := Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
      have hi_le := (hi_bounds 0).2
      omega
    obtain ⟨l₀, hl₀⟩ := hex0
    have hlt_sum : β < ∑ l : Fin d, 2 ^ (l - ⟨1, by omega⟩).val := by
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ l₀, ?_⟩
      · calc 2 ^ (l - ⟨1, by omega⟩).val * tNat l
            ≤ 2 ^ (l - ⟨1, by omega⟩).val * 1 := Nat.mul_le_mul_left _ (ht_le l)
          _ = 2 ^ (l - ⟨1, by omega⟩).val := mul_one _
      · rw [hl₀, mul_zero]
        exact Nat.pos_of_ne_zero (by positivity)
    rwa [hsum_shifted] at hlt_sum
  -- Contradiction: `(2^d - 1)` divides both `(2^d - 1) * iNat 0` and `α * n`, hence divides `β`.
  have hdvd_β : (2 ^ d - 1) ∣ β := by
    have h1 : (2 ^ d - 1) ∣ α * n + β := heq_nat ▸ dvd_mul_right (2 ^ d - 1) (iNat 0)
    have h2 : (2 ^ d - 1) ∣ α * n := dvd_mul_of_dvd_right hdvd α
    exact (Nat.dvd_add_right h2).mp h1
  have hle_β := Nat.le_of_dvd hβ_pos hdvd_β
  omega

/-- Every positive multiple of $\prod_{k'=2}^k (2^{k'} - 1)$ has all words of $W(n)$ of length
strictly greater than $k$ (`main.tex:541-543`). -/
theorem forall_length_gt_of_prod_dvd {k n : ℕ}
    (hdvd : (∏ k' ∈ Finset.Icc 2 k, (2 ^ k' - 1)) ∣ n) :
    ∀ w ∈ W_ba n, k < w.length := by
  intro w hw
  by_contra hle
  push Not at hle
  obtain ⟨r, hr⟩ := (mem_lengths_invertEBWT_iff (baPow n) w.length).mp ⟨w, hw, rfl⟩
  have hpos : 0 < w.length := hr ▸ minimalPeriod_flPerm_pos (baPow n) r
  by_cases h1 : w.length = 1
  · exact no_cycle_length_one_baPow n r (hr.trans h1)
  · have hge2 : 2 ≤ w.length := by omega
    have hmem : w.length ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hge2, hle⟩
    have hdvd_w : (2 ^ w.length - 1) ∣ n :=
      dvd_trans (Finset.dvd_prod_of_mem (fun k' => 2 ^ k' - 1) hmem) hdvd
    exact no_cycle_of_dvd_baPow hge2 hdvd_w r hr

/-- **Theorem 4** (`thm:infinite_n`, `main.tex:387-389`): for any $k \ge 1$, there are infinitely
many integers $n \ge 1$ such that every word $w \in W(n)$ has length strictly greater than $k$
(equivalently $\min_{w \in W(n)} |w| > k$, since $W(n)$ is nonempty for all $n \ge 1$). -/
theorem thm_infinite_n {k : ℕ} (_hk : 1 ≤ k) :
    {n : ℕ | 1 ≤ n ∧ ∀ w ∈ W_ba n, k < w.length}.Infinite := by
  set M := ∏ k' ∈ Finset.Icc 2 k, (2 ^ k' - 1)
  have hM_pos : 0 < M := by
    refine Finset.prod_pos fun k' hk' => ?_
    have hk'2 : 2 ≤ k' := (Finset.mem_Icc.mp hk').1
    have hpow : 4 ≤ 2 ^ k' := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k' := Nat.pow_le_pow_right (by omega) hk'2
    omega
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m + 1) * M) ?_ ?_
  · intro m₁ m₂ h
    have h1 := Nat.eq_of_mul_eq_mul_right hM_pos h
    omega
  · intro m
    have hn : 1 ≤ (m + 1) * M := Nat.mul_pos (Nat.succ_pos m) hM_pos
    exact ⟨hn, forall_length_gt_of_prod_dvd (dvd_mul_left M (m + 1))⟩

end CycleObstructions

/-! ### Theorem 3: Unbounded Worst-to-Best Decomposition Ratio (`main.tex:254-262`) -/

section RatioTheorem

/-- **Theorem 3** (`thm:ratio`, `main.tex:254-256`): over any finite nontrivial linearly ordered
alphabet $\Sigma$, for any $M \ge 0$ and any $k \ge 1$, there exists a word $w \in \Sigma^*$
admitting a $k$-restricted decomposition with $\min_{W \in \mathcal{D}_k(w)} \rho(W) > 0$ and
$\max_{W \in \mathcal{D}_k(w)} \rho(W) / \min_{W \in \mathcal{D}_k(w)} \rho(W) \ge M$. -/
theorem thm_ratio {α : Type*} [Finite α] [LinearOrder α] [Nontrivial α]
    {M : ℝ} (hM : 0 ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (w : List α) (hw : (kRestrictedDecomps k w).Nonempty),
      0 < minRho k w hw ∧
      M ≤ (maxRho k w hw : ℝ) / (minRho k w hw : ℝ) := by
  let _ : Fintype α := Fintype.ofFinite α
  -- Choose two distinct letters `a < b` in `α` and embed `Bool ↪o α`.
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  obtain ⟨a, b, hab⟩ : ∃ a b : α, a < b := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h⟩
    · exact ⟨y, x, h⟩
  let emb : Bool ↪o α := OrderEmbedding.ofStrictMono (fun c => if c then b else a) fun c₁ c₂ h => by
    cases c₁ <;> cases c₂
    · exact absurd h (by decide)
    · exact hab
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  -- Pick `n ≥ 1` from Theorem 4 large enough that `2 * n - 1 ≥ M * (σ^(k+1) + 4*k + 2)`.
  set B : ℕ := (Fintype.card α) ^ (k + 1) + 4 * k + 2
  obtain ⟨N, hN⟩ := exists_nat_gt (M * (B : ℝ))
  have hinf := thm_infinite_n hk
  obtain ⟨n, ⟨hn1, hlen⟩, hn_gt⟩ := hinf.exists_gt N
  -- Realize `W_ba n` as a concrete list `L_bool`, map via `emb`, and flatten to `w`.
  obtain ⟨L_bool, hL_bool⟩ := Quotient.exists_rep (W_ba n)
  have hL_coe : (L_bool : Multiset (List Bool)) = W_ba n := hL_bool
  let L_α : List (List α) := L_bool.map (List.map emb)
  let w : List α := L_α.flatten
  have hL_mem : L_α ∈ kRestrictedDecomps k w := by
    rw [mem_kRestrictedDecomps]
    refine ⟨rfl, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    rw [List.length_map]
    exact hlen v (hL_coe ▸ Multiset.mem_coe.mpr hv)
  have hw_ne : (kRestrictedDecomps k w).Nonempty := ⟨L_α, hL_mem⟩
  have hw_len : w.length = 2 * n := by
    have h1 : w.length = (L_α.map List.length).sum := List.length_flatten
    have h2 : L_α.map List.length = L_bool.map List.length := by
      simp only [L_α, List.map_map, Function.comp_def, List.length_map]
    have h3 : (L_bool.map List.length).sum = ((W_ba n).map List.length).sum := by
      rw [← hL_coe]; rfl
    rw [h1, h2, h3, sum_lengths_W_ba]
  have hw_gt_k : k < w.length := by
    obtain ⟨u₀, hu₀⟩ := Multiset.exists_mem_of_ne_zero (W_ba_ne_zero hn1)
    have hu₀_in : u₀ ∈ L_bool := Multiset.mem_coe.mp (hL_coe.symm ▸ hu₀)
    have hu₀_len := hlen u₀ hu₀
    have hsum_ge : u₀.length ≤ (L_bool.map List.length).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hu₀_in)
    have hlen_eq : (L_bool.map List.length).sum = 2 * n := by
      have : (L_bool.map List.length).sum = ((W_ba n).map List.length).sum := by
        rw [← hL_coe]; rfl
      rw [this, sum_lengths_W_ba]
    omega
  -- Upper bound on `minRho` from Theorem 2 (`thm_best`).
  have hmin_le : minRho k w hw_ne ≤ B := thm_best hk w hw_gt_k
  -- Lower bound `2 * n - 1 ≤ maxRho`.
  have hrho_L : rho (L_α : Multiset (List α)) = 2 * n - 1 := by
    have hms : (L_α : Multiset (List α)) = (W_ba n).map (List.map emb) := by
      rw [← hL_coe]; rfl
    rw [hms, rho_map_orderEmbedding, rho_W_ba hn1]
  have hmax_ge : 2 * n - 1 ≤ maxRho k w hw_ne := by
    rw [← hrho_L]
    exact le_maxRho hw_ne hL_mem
  -- Positivity `0 < minRho` since both `a` and `b` appear in `w`, hence in `ebwt U` for every `U`.
  have hmin_pos : 0 < minRho k w hw_ne := by
    obtain ⟨U, hU_mem, hU_eq⟩ := exists_eq_minRho hw_ne
    have hU_flat : U.flatten = w := (mem_kRestrictedDecomps.mp hU_mem).1
    have hperm_U : List.Perm (ebwt (U : Multiset (List α))) w := by
      simpa [hU_flat] using ebwt_perm_flatten U
    have hperm_L : List.Perm (ebwt (L_α : Multiset (List α))) w := by
      simpa [w] using ebwt_perm_flatten L_α
    have hebwt_L : ebwt (L_α : Multiset (List α)) = (baPow n).map emb := by
      have hms : (L_α : Multiset (List α)) = (W_ba n).map (List.map emb) := by
        rw [← hL_coe]; rfl
      rw [hms, ebwt_map_orderEmbedding, ebwt_W_ba]
    have htrue_mem : true ∈ baPow n := by
      have h0 : 0 < (baPow n).length := by rw [length_baPow]; omega
      have hget : (baPow n)[0]'h0 = true := by rw [getElem_baPow]; simp
      rw [← hget]; exact List.getElem_mem h0
    have hfalse_mem : false ∈ baPow n := by
      have h1 : 1 < (baPow n).length := by rw [length_baPow]; omega
      have hget : (baPow n)[1]'h1 = false := by rw [getElem_baPow]; simp
      rw [← hget]; exact List.getElem_mem h1
    have ha_w : a ∈ w := hperm_L.subset (hebwt_L ▸ List.mem_map.mpr ⟨false, hfalse_mem, rfl⟩)
    have hb_w : b ∈ w := hperm_L.subset (hebwt_L ▸ List.mem_map.mpr ⟨true, htrue_mem, rfl⟩)
    have ha_U : a ∈ ebwt (U : Multiset (List α)) := hperm_U.symm.subset ha_w
    have hb_U : b ∈ ebwt (U : Multiset (List α)) := hperm_U.symm.subset hb_w
    have hruns_pos : 0 < runs (ebwt (U : Multiset (List α))) :=
      runs_pos_of_mem_ne ha_U hb_U (ne_of_lt hab)
    rw [← hU_eq, rho_eq_runs_ebwt]
    exact hruns_pos
  -- Combine bounds to conclude `M ≤ maxRho / minRho`.
  refine ⟨w, hw_ne, hmin_pos, ?_⟩
  have hmin_pos_r : (0 : ℝ) < (minRho k w hw_ne : ℝ) := by exact_mod_cast hmin_pos
  rw [le_div_iff₀ hmin_pos_r]
  have hmin_le_r : (minRho k w hw_ne : ℝ) ≤ (B : ℝ) := by exact_mod_cast hmin_le
  have hN_le : N ≤ 2 * n - 1 := by omega
  have hmax_ge_r : (N : ℝ) ≤ (maxRho k w hw_ne : ℝ) := by
    exact_mod_cast (le_trans hN_le hmax_ge)
  have hMB : M * (minRho k w hw_ne : ℝ) ≤ M * (B : ℝ) :=
    mul_le_mul_of_nonneg_left hmin_le_r hM
  linarith

end RatioTheorem

/-! ### Appendix A: BWT Antecedents of $(ba)^n$ (`prop:mantaci`, `main.tex:554-565`) -/

section MantaciCharacterization

/-- `2` is coprime to `2 * n + 1` for every `n : ℕ`. -/
private theorem coprime_two_two_mul_add_one (n : ℕ) : Nat.Coprime 2 (2 * n + 1) := by
  rw [Nat.coprime_two_left]
  exact ⟨n, rfl⟩

/-- The orbit period of position `0` under `flPerm (baPow n)` equals the multiplicative order of
`2` in `(ZMod (2 * n + 1))ˣ`. -/
private theorem minimalPeriod_zero_flPerm_baPow_eq_orderOf {n : ℕ} (hn : 1 ≤ n) :
    Function.minimalPeriod (flPerm (baPow n)) ⟨0, by rw [length_baPow]; omega⟩ =
      orderOf (ZMod.unitOfCoprime 2 (coprime_two_two_mul_add_one n)) := by
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  set r₀ : Fin (baPow n).length := ⟨0, by rw [length_baPow]; omega⟩
  set u₂ : (ZMod (2 * n + 1))ˣ := ZMod.unitOfCoprime 2 (coprime_two_two_mul_add_one n)
  have hper_iff : ∀ t : ℕ, Function.IsPeriodicPt (flPerm (baPow n)) t r₀ ↔ u₂ ^ t = 1 := by
    intro t
    have hz := iterate_flPerm_baPow_zmod n r₀ t
    have hr₀_val : ((r₀.val + 1 : ℕ) : ZMod (2 * n + 1)) = 1 := by simp [r₀]
    rw [hr₀_val, mul_one] at hz
    have hu_coe : ((u₂ ^ t : (ZMod (2 * n + 1))ˣ) : ZMod (2 * n + 1)) =
        (2 : ZMod (2 * n + 1)) ^ t := by
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      norm_cast
    rw [Function.IsPeriodicPt, Function.IsFixedPt]
    constructor
    · intro hfix
      apply Units.ext
      rw [hu_coe, Units.val_one, ← hz, hfix]
      simp [r₀]
    · intro hu1
      have hz1 : ((((flPerm (baPow n))^[t] r₀).val + 1 : ℕ) : ZMod (2 * n + 1)) =
          ((1 : ℕ) : ZMod (2 * n + 1)) := by
        rw [hz, ← hu_coe, hu1, Units.val_one, Nat.cast_one]
      have hlt_len : ((flPerm (baPow n))^[t] r₀).val < 2 * n :=
        length_baPow n ▸ ((flPerm (baPow n))^[t] r₀).isLt
      have hlt : ((flPerm (baPow n))^[t] r₀).val + 1 < 2 * n + 1 := by omega
      have hval1 := congrArg ZMod.val hz1
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt (by omega : 1 < 2 * n + 1)] at hval1
      apply Fin.ext
      have h0 : ((flPerm (baPow n))^[t] r₀).val = 0 := by omega
      exact h0
  have hdvd1 : Function.minimalPeriod (flPerm (baPow n)) r₀ ∣ orderOf u₂ :=
    Function.IsPeriodicPt.minimalPeriod_dvd ((hper_iff (orderOf u₂)).mpr (pow_orderOf_eq_one u₂))
  have hdvd2 : orderOf u₂ ∣ Function.minimalPeriod (flPerm (baPow n)) r₀ :=
    orderOf_dvd_of_pow_eq_one ((hper_iff _).mp Function.iterate_minimalPeriod)
  exact Nat.dvd_antisymm hdvd1 hdvd2

/-- **Repaired Proposition `prop:mantaci`** (`main.tex:558-560`; Mantaci et al. 2017,
Proposition 4.3): for any $n \ge 1$, the binary word $(ba)^n$ (of length $2n$) admits a
single-word BWT antecedent if and only if $2n + 1$ is an odd prime and $2$ generates the
multiplicative group $(\mathbb{Z}/(2n + 1)\mathbb{Z})^\times$. -/
theorem prop_mantaci_repaired {n : ℕ} (hn : 1 ≤ n) :
    (∃ w : List Bool, bwtLast w = baPow n) ↔
      Nat.Prime (2 * n + 1) ∧ Odd (2 * n + 1) ∧ Nat.GeneratesUnitsMod 2 (2 * n + 1) := by
  have : NeZero (2 * n + 1) := ⟨by omega⟩
  set r₀ : Fin (baPow n).length := ⟨0, by rw [length_baPow]; omega⟩
  set u₂ : (ZMod (2 * n + 1))ˣ := ZMod.unitOfCoprime 2 (coprime_two_two_mul_add_one n)
  have hper_eq := minimalPeriod_zero_flPerm_baPow_eq_orderOf hn
  -- Step 1: BWT antecedent ↔ `minimalPeriod (flPerm (baPow n)) r₀ = 2 * n`.
  have hbwt_iff : (∃ w : List Bool, bwtLast w = baPow n) ↔
      Function.minimalPeriod (flPerm (baPow n)) r₀ = 2 * n := by
    constructor
    · rintro ⟨w, hw⟩
      have hebwt_w : ebwt ({w} : Multiset (List Bool)) = baPow n := by
        rw [ebwt_singleton, hw]
      have hw_len : w.length = 2 * n := by
        have h1 : (ebwt ({w} : Multiset (List Bool))).length = w.length := by
          rw [length_ebwt, length_ebwtMatrix]; simp
        rw [← h1, hebwt_w, length_baPow]
      have hw_ne : w ≠ [] := by intro h; simp [h] at hw_len; omega
      obtain ⟨u, hu_mem, hu_len⟩ :=
        unique_lengths_of_ebwt_eq_baPow hebwt_w (Multiset.mem_singleton_self w) hw_ne
      obtain ⟨r, hr⟩ := (mem_lengths_invertEBWT_iff (baPow n) (2 * n)).mp
        ⟨u, hu_mem, hu_len.trans hw_len⟩
      -- The orbit of `r` has size `2 * n = Fintype.card (Fin (baPow n).length)`, so it hits `r₀`.
      let orb : Finset (Fin (baPow n).length) :=
        (Finset.range (2 * n)).image fun t => (flPerm (baPow n))^[t] r
      have horb_card : orb.card = 2 * n := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        exact Function.iterate_injOn_Iio_minimalPeriod
          (by simpa [hr] using Finset.mem_range.mp ha)
          (by simpa [hr] using Finset.mem_range.mp hb) hab
      have horb_eq : orb = Finset.univ := Finset.eq_univ_of_card orb
        (by rw [horb_card, Fintype.card_fin, length_baPow])
      have hr₀_mem : r₀ ∈ orb := by rw [horb_eq]; exact Finset.mem_univ r₀
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hr₀_mem
      rw [← ht, Function.minimalPeriod_apply_iterate
        (Function.Injective.mem_periodicPts (flPerm (baPow n)).injective r) t, hr]
    · intro hper
      -- When the orbit of `r₀` has size `2 * n`, `r₀` is the unique orbit minimum of `flPerm`.
      let orb : Finset (Fin (baPow n).length) :=
        (Finset.range (2 * n)).image fun t => (flPerm (baPow n))^[t] r₀
      have horb_card : orb.card = 2 * n := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        exact Function.iterate_injOn_Iio_minimalPeriod
          (by simpa [hper] using Finset.mem_range.mp ha)
          (by simpa [hper] using Finset.mem_range.mp hb) hab
      have horb_eq : orb = Finset.univ := Finset.eq_univ_of_card orb
        (by rw [horb_card, Fintype.card_fin, length_baPow])
      have homin : orbitMinFinset (baPow n) = {r₀} := by
        ext r
        rw [mem_orbitMinFinset, Finset.mem_singleton, isOrbitMin_iff]
        constructor
        · intro hr_min
          have hr_in : r ∈ orb := by rw [horb_eq]; exact Finset.mem_univ r
          obtain ⟨t, ht, htr⟩ := Finset.mem_image.mp hr_in
          have ht_lt : t < 2 * n := Finset.mem_range.mp ht
          have hreach : (flPerm (baPow n))^[2 * n - t] r = r₀ := by
            rw [← htr, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt ht_lt),
              ← hper]
            exact Function.iterate_minimalPeriod
          have hle : r ≤ r₀ := hreach ▸ hr_min (2 * n - t)
          exact le_antisymm hle (Fin.le_iff_val_le_val.mpr (Nat.zero_le r.val))
        · rintro rfl t
          exact Fin.le_iff_val_le_val.mpr (Nat.zero_le _)
      refine ⟨cycleWord (baPow n) r₀, ?_⟩
      have hW_sing : W_ba n = {cycleWord (baPow n) r₀} := by
        rw [W_ba, invertEBWT_eq_map, homin]
        simp
      rw [← ebwt_singleton, ← hW_sing, ebwt_W_ba]
  -- Step 2: `orderOf u₂ = 2 * n ↔ Nat.Prime (2 * n + 1) ∧ Odd (2 * n + 1) ∧ GeneratesUnitsMod`.
  rw [hbwt_iff, hper_eq]
  have hord_le_tot : orderOf u₂ ≤ Nat.totient (2 * n + 1) := by
    have hdvd : orderOf u₂ ∣ Fintype.card (ZMod (2 * n + 1))ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient] at hdvd
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd
  have htot_le : Nat.totient (2 * n + 1) ≤ 2 * n := by
    have hlt : Nat.totient (2 * n + 1) < 2 * n + 1 := Nat.totient_lt (2 * n + 1) (by omega)
    omega
  constructor
  · intro hord
    change orderOf u₂ = 2 * n at hord
    have htot_eq : Nat.totient (2 * n + 1) = 2 * n := by omega
    have hprime : Nat.Prime (2 * n + 1) :=
      (Nat.totient_eq_iff_prime (by omega)).mp (by simpa using htot_eq)
    have hgen : Nat.GeneratesUnitsMod 2 (2 * n + 1) :=
      (Nat.generatesUnitsMod_iff_orderOf_eq_totient (coprime_two_two_mul_add_one n)).mpr
        (hord.trans htot_eq.symm)
    exact ⟨hprime, ⟨n, rfl⟩, hgen⟩
  · rintro ⟨hprime, _, hgen⟩
    have hord_tot :=
      (Nat.generatesUnitsMod_iff_orderOf_eq_totient (coprime_two_two_mul_add_one n)).mp hgen
    have htot_eq : Nat.totient (2 * n + 1) = 2 * n := by
      simpa using Nat.totient_prime hprime
    exact hord_tot.trans htot_eq

/-- Counterexample 1 to the literal modulus-$n+1$ statement of Proposition `prop:mantaci`
(`main.tex:558-560`): for $n = 1$, $(ba)^1 = \texttt{bwt}(ab)$ DOES admit a BWT antecedent,
even though $n + 1 = 2$ is neither odd nor coprime to $2$. -/
theorem prop_mantaci_counterexample_one :
    (∃ w : List Bool, bwtLast w = baPow 1) ∧
    ¬ (Nat.Prime (1 + 1) ∧ Odd (1 + 1) ∧ Nat.GeneratesUnitsMod 2 (1 + 1)) := by
  constructor
  · refine (prop_mantaci_repaired (n := 1) le_rfl).mpr ⟨by decide, ⟨1, rfl⟩, ?_⟩
    rw [Nat.generatesUnitsMod_iff_orderOf_eq_totient (coprime_two_two_mul_add_one 1)]
    have htot : Nat.totient 3 = 2 := by decide
    rw [htot]
    set u := ZMod.unitOfCoprime 2 (coprime_two_two_mul_add_one 1)
    have hpow2 : u ^ 2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      decide
    have hne1 : u ≠ 1 := by
      intro h
      have h1 := congrArg Units.val h
      rw [ZMod.coe_unitOfCoprime] at h1
      exact absurd h1 (by decide)
    have hdvd : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one hpow2
    have hpos : 0 < orderOf u := orderOf_pos u
    have hne_one : orderOf u ≠ 1 := by intro h; exact hne1 (orderOf_eq_one_iff.mp h)
    have hle : orderOf u ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  · rintro ⟨_, ⟨k, hk⟩, _⟩
    omega

/-- Counterexample 2 to the literal modulus-$n+1$ statement of Proposition `prop:mantaci`
(`main.tex:558-560`): for $n = 4$, $n + 1 = 5$ IS an odd prime with primitive root $2$, yet
$(ba)^4$ admits NO single-word BWT antecedent (since $2 \cdot 4 + 1 = 9$ is composite). -/
theorem prop_mantaci_counterexample_four :
    (Nat.Prime (4 + 1) ∧ Odd (4 + 1) ∧ Nat.GeneratesUnitsMod 2 (4 + 1)) ∧
    ¬ (∃ w : List Bool, bwtLast w = baPow 4) := by
  constructor
  · refine ⟨by decide, ⟨2, rfl⟩, ?_⟩
    have hcop : Nat.Coprime 2 5 := by decide
    rw [Nat.generatesUnitsMod_iff_orderOf_eq_totient hcop]
    have htot : Nat.totient 5 = 4 := by decide
    rw [htot]
    set u := ZMod.unitOfCoprime 2 hcop
    have hpow4 : u ^ 4 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      decide
    have hne1 : u ^ 1 ≠ 1 := by
      intro h
      have h1 := congrArg Units.val h
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at h1
      exact absurd h1 (by decide)
    have hne2 : u ^ 2 ≠ 1 := by
      intro h
      have h1 := congrArg Units.val h
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at h1
      exact absurd h1 (by decide)
    have hdvd : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one hpow4
    have hpos : 0 < orderOf u := orderOf_pos u
    have hle : orderOf u ≤ 4 := Nat.le_of_dvd (by omega) hdvd
    have hne_1 : orderOf u ≠ 1 := fun h => hne1 (by rw [← h]; exact pow_orderOf_eq_one u)
    have hne_2 : orderOf u ≠ 2 := fun h => hne2 (by rw [← h]; exact pow_orderOf_eq_one u)
    have hne_3 : orderOf u ≠ 3 := fun h => by rw [h] at hdvd; exact absurd hdvd (by decide)
    omega
  · intro hex
    have h9 := ((prop_mantaci_repaired (n := 4) (by omega)).mp hex).1
    exact absurd h9 (by decide)

/-- Concrete non-vacuity witness for Section 5 and Appendix A: for $n = 2$ ($2n + 1 = 5$ prime
with primitive root $2$), $(ba)^2$ has the explicit single-word BWT antecedent `aabb`, and for
$k = 2, n = 3$, every word in $W(3)$ has length strictly greater than $2$. -/
theorem section5_concrete_witnesses :
    bwtLast [false, false, true, true] = baPow 2 ∧
    (∀ w ∈ W_ba 3, 2 < w.length) := by
  constructor
  · rw [← ebwt_singleton]
    have hrot : rotations [false, false, true, true] =
        [[false, false, true, true], [false, true, true, false],
         [true, true, false, false], [true, false, false, true]] := by
      refine List.ext_getElem (by rw [length_rotations]; rfl) fun i hi1 hi2 => ?_
      rw [getElem_rotations]
      simp only [List.length_cons, List.length_nil] at hi2
      interval_cases i <;> rfl
    have hsort : ebwtMatrix ({[false, false, true, true]} : Multiset (List Bool)) =
        [[false, false, true, true], [false, true, true, false],
         [true, false, false, true], [true, true, false, false]] := by
      rw [ebwtMatrix_eq_sort]
      change (ebwtRotations ([false, false, true, true] ::ₘ 0)).sort omegaLe = _
      rw [ebwtRotations_cons]
      simp only [ebwtRotations_zero, add_zero, hrot]
      have hperm : List.Perm
          (([[false, false, true, true], [false, true, true, false],
             [true, true, false, false], [true, false, false, true]] : Multiset (List Bool)).sort
            omegaLe)
          [[false, false, true, true], [false, true, true, false],
           [true, false, false, true], [true, true, false, false]] := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_eq_coe]
        exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))
      have hpair : List.Pairwise omegaLe
          [[false, false, true, true], [false, true, true, false],
           [true, false, false, true], [true, true, false, false]] := by
        have hle : ∀ u v : List Bool, u.length = v.length → u ≤ v → omegaLe u v :=
          fun _ _ hlen h => (omegaLe_iff_le_of_length_eq hlen).mpr h
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff]
        exact ⟨⟨hle _ _ rfl (by decide), hle _ _ rfl (by decide), hle _ _ rfl (by decide)⟩,
          ⟨hle _ _ rfl (by decide), hle _ _ rfl (by decide)⟩,
          ⟨hle _ _ rfl (by decide), fun _ => trivial⟩⟩
      exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair
    rw [ebwt_eq_filterMap, hsort, baPow, wordPow_succ, wordPow_one]
    rfl
  · refine forall_length_gt_of_prod_dvd (k := 2) (n := 3) ?_
    have hprod : (∏ k' ∈ Finset.Icc 2 2, (2 ^ k' - 1)) = 3 := by simp
    rw [hprod]

end MantaciCharacterization

end Papers.arxiv_2506_04926
