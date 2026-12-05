module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingquan Luo, Guanzhong Li, Lvzhou Li,
   "Space-time tradeoff for sparse quantum state preparation", arXiv:2506.16964,
   https://arxiv.org/abs/2506.16964. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16964.U2NRCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unary to `(n, r)`-Unary Encoding Transformation (Lemma 7)

This module proves the exact basis-state semantics of `u2nrBlocksOn` (`eval_u2nrBlocksOn_match` and
`eval_u2nrBlocksOn_fix`) and derives the standalone **Lemma 7** (`u2nr_exists`, `lemma:u2nr`,
`main.tex:429-439`, proof `main.tex:600-642`) covering all three equations `(equ:cc21)`,
`(equ:cc22)`, and `(equ:cc23)` with `(nk/r + k)` clean ancillas.

## Main results

* `Papers.arxiv_2506_16964.eval_u2nrBlocksOn_match`: exact transformation `Eq. (equ:cc21)`.
* `Papers.arxiv_2506_16964.eval_u2nrBlocksOn_fix`: unified identity action covering both
  `Eq. (equ:cc22)` (`x ∉ X`) and `Eq. (equ:cc23)` (`|0^k⟩|0⟩`).
* `Papers.arxiv_2506_16964.u2nr_exists`: standalone **Lemma 7** (`lemma:u2nr`) for `r ∣ n`.
-/

public section

namespace Papers.arxiv_2506_16964

open Cslib.Quantum

private theorem blockEmb_val_u2m {k N : ℕ} (offset : ℕ) (h : offset + k ≤ N) (i : Fin k) :
    (blockEmb offset h i).val = i.val + offset :=
  rfl

private theorem fin_mul_add_lt_u2m {a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val * b + j.val < a * b := by
  have hi : i.val + 1 ≤ a := i.isLt
  have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul, one_mul] at h1
  omega

/-! ### Exact basis-state semantics of `u2nrBlocksOn` -/

/-- Matching transformation (`Eq. (equ:cc21)`): when `regA` holds unary `|e_i⟩` (`i < m`),
`regB = 0`, and ancillas `copyAnc = tofAnc = 0`, `u2nrBlocksOn` clears `regA` to `0`, writes the
block-wise unary code `code i` into `regB`, restores all ancillas to `0`, and fixes all other
wires. -/
theorem eval_u2nrBlocksOn_match {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j)) (hcode_inj : Function.Injective code)
    (regA : Fin k ↪ Fin N) (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAB : ∀ r j l, regA r ≠ regB j l)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (hBT : ∀ j l r, regB j l ≠ tofAnc r)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2)
    (x : Fin N → Bool) (i : Fin m)
    (hA : ∀ r : Fin k, x (regA r) = decide (r.val = i.val))
    (hB0 : ∀ j l, x (regB j l) = false)
    (hC0 : ∀ j r, x (copyAnc j r) = false)
    (hT0 : ∀ r, x (tofAnc r) = false) :
    Circuit.eval (u2nrBlocksOn hm sz code regA regB copyAnc tofAnc hC_disj hAC hAT hBC hCT)
      (ket x) =
      ket (fun w =>
        if ∃ r : Fin k, regA r = w then false
        else if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
          decide (code i (Classical.choose h) = Classical.choose (Classical.choose_spec h))
        else x w) := by
  set fanA := u2FanA regA copyAnc hC_disj hAC
  set parXor := u2ParXor hm sz code regB copyAnc hBC
  set fanB := u2FanB hm sz code regB copyAnc hBC
  set parTof := u2ParTof hm regA copyAnc tofAnc hC_disj hAC hAT hCT
  have hfanA := eval_u2_fanA regA copyAnc hC_disj hAC
  have hfanA_dag := actsClassically_dagger_of_involutive hfanA (u2_fanA_invol regA copyAnc hAC)
  have hparXor := eval_u2_parXor hm sz code regB copyAnc hB_disj hBC
  have hfanB := eval_u2_fanB hm sz code regB copyAnc hC_disj hBC
  have hfanB_dag := actsClassically_dagger_of_involutive hfanB
    (u2_fanB_invol hm sz code regB copyAnc hBC)
  rw [u2nrBlocksOn_eq, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, Circuit.eval_append]
  let s1 : Fin N → Bool := fun w =>
    if h : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w then
      decide ((Classical.choose (Classical.choose_spec h)).val = i.val)
    else x w
  let s2 : Fin N → Bool := fun w =>
    if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
      decide (code i (Classical.choose h) = Classical.choose (Classical.choose_spec h))
    else s1 w
  let s3 : Fin N → Bool := fun w =>
    if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
      decide (code i (Classical.choose h) = Classical.choose (Classical.choose_spec h))
    else x w
  let s4 : Fin N → Bool := fun w =>
    if h : ∃ j : Fin B, ∃ i' : Fin m, copyAnc j ⟨i'.val, by omega⟩ = w then
      decide (code i (Classical.choose h) =
        code (Classical.choose (Classical.choose_spec h)) (Classical.choose h))
    else s3 w
  let s5 : Fin N → Bool := fun w =>
    if ∃ r : Fin k, regA r = w then false else s4 w
  let s6 : Fin N → Bool := fun w =>
    if ∃ r : Fin k, regA r = w then false
    else if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
      decide (code i (Classical.choose h) = Classical.choose (Classical.choose_spec h))
    else x w
  have hs1 : Circuit.eval fanA (ket x) = ket s1 := by
    rw [actsClassically_apply hfanA]; congr 1; funext w
    by_cases h : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w
    · obtain ⟨j, r, rfl⟩ := h
      have hex : ∃ j' : Fin B, ∃ r' : Fin k, copyAnc j' r' = copyAnc j r := ⟨j, r, rfl⟩
      simp only [hex, ↓reduceDIte, s1, hC0 j r, hA, Bool.false_xor]
    · simp only [h, ↓reduceDIte, s1]
  have hs1_C : ∀ j (i' : Fin m), s1 (copyAnc j ⟨i'.val, by omega⟩) = decide (i' = i) :=
    fun j i' => by
    have hex : ∃ j' : Fin B, ∃ r' : Fin k, copyAnc j' r' = copyAnc j ⟨i'.val, by omega⟩ :=
      ⟨j, ⟨i'.val, by omega⟩, rfl⟩
    have hr : Classical.choose (Classical.choose_spec hex) = ⟨i'.val, by omega⟩ :=
      copyAnc_eq_snd copyAnc hC_disj (Classical.choose_spec (Classical.choose_spec hex))
    dsimp only [s1]; simp only [hex, ↓reduceDIte, hr]; simp [Fin.ext_iff]
  have hs2 : Circuit.eval parXor (ket s1) = ket s2 := by
    rw [actsClassically_apply hparXor]; congr 1; funext w
    by_cases h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w
    · obtain ⟨j, l, rfl⟩ := h
      have hex : ∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = regB j l := ⟨j, l, rfl⟩
      have hnoC : ¬∃ j' : Fin B, ∃ r' : Fin k, copyAnc j' r' = regB j l :=
        fun ⟨j', r', heq⟩ => hBC j l j' r' heq.symm
      have hxor : listXor (u2Bucket hm sz code copyAnc (Classical.choose hex)
          (Classical.choose (Classical.choose_spec hex))) s1 =
          decide (code i (Classical.choose hex) = Classical.choose (Classical.choose_spec hex)) :=
        listXor_u2Bucket_singleton hm sz code copyAnc _ _ i s1 (hs1_C _)
      dsimp only [s2]
      simp only [hex, ↓reduceDIte, hxor]
      have hs1_b : s1 (regB j l) = false := by dsimp only [s1]; simp [hnoC, hB0]
      rw [hs1_b, Bool.false_xor]
    · simp only [h, ↓reduceDIte, s2]
  have hs3 : Circuit.eval (dagger fanA) (ket s2) = ket s3 := by
    rw [actsClassically_apply hfanA_dag]; congr 1; funext w
    by_cases h : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w
    · obtain ⟨j, r, rfl⟩ := h
      have hex : ∃ j' : Fin B, ∃ r' : Fin k, copyAnc j' r' = copyAnc j r := ⟨j, r, rfl⟩
      have hnoB : ¬∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = copyAnc j r :=
        fun ⟨j', l', heq⟩ => hBC j' l' j r heq
      have hnoBA : ∀ r', ¬∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = regA r' :=
        fun r' ⟨j', l', heq⟩ => hAB r' j' l' heq.symm
      have hnoCA : ∀ r', ¬∃ j' : Fin B, ∃ r'' : Fin k, copyAnc j' r'' = regA r' :=
        fun r' ⟨j', r'', heq⟩ => hAC r' j' r'' heq.symm
      dsimp only [s3, s2, s1]
      simp only [hex, ↓reduceDIte, hnoB, hnoBA, hnoCA, hA, Bool.xor_self, hC0 j r]
    · dsimp only [s3, s2, s1]; simp only [h, ↓reduceDIte]
  have hs4 : Circuit.eval fanB (ket s3) = ket s4 := by
    rw [actsClassically_apply hfanB]; congr 1; funext w
    by_cases h : ∃ j : Fin B, ∃ i' : Fin m, copyAnc j ⟨i'.val, by omega⟩ = w
    · obtain ⟨j, i', rfl⟩ := h
      have hex : ∃ j' : Fin B, ∃ i'' : Fin m, copyAnc j' ⟨i''.val, by omega⟩ =
          copyAnc j ⟨i'.val, by omega⟩ := ⟨j, i', rfl⟩
      have hnoB : ¬∃ j' : Fin B, ∃ l' : Fin (sz j'),
          regB j' l' = copyAnc j ⟨i'.val, by omega⟩ :=
        fun ⟨j', l', heq⟩ => hBC j' l' j _ heq
      have hexB : ∃ j' : Fin B, ∃ l' : Fin (sz j'),
          regB j' l' = regB (Classical.choose hex)
            (code (Classical.choose (Classical.choose_spec hex)) (Classical.choose hex)) :=
        ⟨Classical.choose hex, code (Classical.choose (Classical.choose_spec hex))
          (Classical.choose hex), rfl⟩
      have hsig : (⟨Classical.choose hexB, Classical.choose (Classical.choose_spec hexB)⟩ :
          Σ j : Fin B, Fin (sz j)) =
          ⟨Classical.choose hex, code (Classical.choose (Classical.choose_spec hex))
            (Classical.choose hex)⟩ :=
        regB_eq_sigma regB hB_disj (Classical.choose_spec (Classical.choose_spec hexB))
      have hs3_b : s3 (regB (Classical.choose hex)
          (code (Classical.choose (Classical.choose_spec hex)) (Classical.choose hex))) =
          decide (code i (Classical.choose hex) =
            code (Classical.choose (Classical.choose_spec hex)) (Classical.choose hex)) := by
        dsimp only [s3]; simp only [hexB, ↓reduceDIte]
        exact congrArg (fun p : Σ j : Fin B, Fin (sz j) => decide (code i p.1 = p.2)) hsig
      have hs3_c : s3 (copyAnc j ⟨i'.val, by omega⟩) = false := by
        dsimp only [s3]; simp [hnoB, hC0]
      dsimp only [s4]; simp only [hex, ↓reduceDIte, hs3_c, hs3_b, Bool.false_xor]
    · simp only [h, ↓reduceDIte, s4]
  have hs4_T : ∀ i' : Fin m, s4 (tofAnc ⟨i'.val, by omega⟩) = false := fun i' => by
    have hnoC : ¬∃ j : Fin B, ∃ i'' : Fin m,
        copyAnc j ⟨i''.val, by omega⟩ = tofAnc ⟨i'.val, by omega⟩ :=
      fun ⟨j, _, h⟩ => hCT j _ _ h
    have hnoB : ¬∃ j : Fin B, ∃ l : Fin (sz j), regB j l = tofAnc ⟨i'.val, by omega⟩ :=
      fun ⟨j, l, h⟩ => hBT j l _ h
    dsimp only [s4, s3]; simp [hnoC, hnoB, hT0]
  have hs4_C : ∀ j (i' : Fin m), s4 (copyAnc j ⟨i'.val, by omega⟩) =
      decide (code i j = code i' j) := fun j i' => by
    have hex : ∃ j' : Fin B, ∃ i'' : Fin m, copyAnc j' ⟨i''.val, by omega⟩ =
        copyAnc j ⟨i'.val, by omega⟩ := ⟨j, i', rfl⟩
    have hsp := Classical.choose_spec (Classical.choose_spec hex)
    have hj := hC_disj _ j _ _ hsp
    have hi' : Classical.choose (Classical.choose_spec hex) = i' :=
      Fin.ext (congrArg (Fin.val : Fin k → ℕ) (copyAnc_eq_snd copyAnc hC_disj hsp))
    dsimp only [s4]; simp only [hex, ↓reduceDIte]; rw [hi', hj]
  have hs5 : Circuit.eval parTof (ket s4) = ket s5 := by
    rw [eval_u2_parTof hm regA copyAnc tofAnc hC_disj hAC hAT hCT s4 hs4_T]
    congr 1; funext w
    by_cases hwA : ∃ r : Fin k, regA r = w
    · obtain ⟨r, rfl⟩ := hwA
      have hexA : ∃ r' : Fin k, regA r' = regA r := ⟨r, rfl⟩
      have hnoC : ¬∃ j : Fin B, ∃ i' : Fin m, copyAnc j ⟨i'.val, by omega⟩ = regA r :=
        fun ⟨j, _, h⟩ => hAC r j _ h.symm
      have hnoB : ¬∃ j : Fin B, ∃ l : Fin (sz j), regB j l = regA r :=
        fun ⟨j, l, h⟩ => hAB r j l h.symm
      have hs4_A : s4 (regA r) = decide (r.val = i.val) := by
        dsimp only [s4, s3]; simp [hnoC, hnoB, hA]
      dsimp only [s5]; simp only [hexA, ↓reduceIte]
      by_cases hrm : r.val < m
      · have hexM : ∃ i' : Fin m, regA ⟨i'.val, by omega⟩ = regA r :=
          ⟨⟨r.val, hrm⟩, congrArg regA (Fin.ext rfl)⟩
        have hchM : Classical.choose hexM = ⟨r.val, hrm⟩ :=
          Fin.ext (congrArg (Fin.val : Fin k → ℕ) (regA.injective (Classical.choose_spec hexM)))
        simp only [hexM, ↓reduceDIte, hchM, hs4_A]
        have hC : ∀ j : Fin B, s4 (copyAnc j ⟨r.val, r.isLt⟩) =
            decide (code i j = code ⟨r.val, hrm⟩ j) := fun j => hs4_C j ⟨r.val, hrm⟩
        simp only [hC]
        have heq_iff : (∀ j : Fin B, code i j = code ⟨r.val, hrm⟩ j) ↔ r.val = i.val := by
          constructor
          · intro hall
            exact (congrArg Fin.val (hcode_inj (funext hall))).symm
          · intro heq j
            have : (⟨r.val, hrm⟩ : Fin m) = i := Fin.ext heq
            rw [this]
        have hdec : decide (∀ j : Fin B, decide (code i j = code ⟨r.val, hrm⟩ j) = true) =
            decide (r.val = i.val) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          exact heq_iff
        rw [hdec, Bool.xor_self]
      · have hnoM : ¬∃ i' : Fin m, regA ⟨i'.val, by omega⟩ = regA r := fun ⟨i', hi'⟩ => by
          have := congrArg (Fin.val : Fin k → ℕ) (regA.injective hi'); dsimp at this; omega
        have hne : r.val ≠ i.val := by omega
        simp only [hnoM, ↓reduceDIte, hs4_A, hne, decide_false]
    · have hnoM : ¬∃ i' : Fin m, regA ⟨i'.val, by omega⟩ = w :=
        fun ⟨i', hi'⟩ => hwA ⟨⟨i'.val, by omega⟩, hi'⟩
      dsimp only [s5]; simp only [hwA, ↓reduceIte, hnoM, ↓reduceDIte]
  have hs6 : Circuit.eval (dagger fanB) (ket s5) = ket s6 := by
    rw [actsClassically_apply hfanB_dag]; congr 1; funext w
    by_cases h : ∃ j : Fin B, ∃ i' : Fin m, copyAnc j ⟨i'.val, by omega⟩ = w
    · obtain ⟨j, i', rfl⟩ := h
      have hex : ∃ j' : Fin B, ∃ i'' : Fin m, copyAnc j' ⟨i''.val, by omega⟩ =
          copyAnc j ⟨i'.val, by omega⟩ := ⟨j, i', rfl⟩
      have hnoA : ¬∃ r : Fin k, regA r = copyAnc j ⟨i'.val, by omega⟩ :=
        fun ⟨r, hr⟩ => hAC r j _ hr
      have hnoB : ¬∃ j' : Fin B, ∃ l' : Fin (sz j'),
          regB j' l' = copyAnc j ⟨i'.val, by omega⟩ :=
        fun ⟨j', l', hr⟩ => hBC j' l' j _ hr
      have hnoAB : ∀ j' l', ¬∃ r : Fin k, regA r = regB j' l' :=
        fun j' l' ⟨r, hr⟩ => hAB r j' l' hr
      have hnoCB : ∀ j' l', ¬∃ j'' : Fin B, ∃ i'' : Fin m,
          copyAnc j'' ⟨i''.val, by omega⟩ = regB j' l' :=
        fun j' l' ⟨j'', i'', hr⟩ => hBC j' l' j'' _ hr.symm
      have hsp := Classical.choose_spec (Classical.choose_spec hex)
      have hj := hC_disj _ j _ _ hsp
      have hi' : Classical.choose (Classical.choose_spec hex) = i' :=
        Fin.ext (congrArg (Fin.val : Fin k → ℕ) (copyAnc_eq_snd copyAnc hC_disj hsp))
      have hs5_b : s5 (regB j (code i' j)) = decide (code i j = code i' j) := by
        have hexB : ∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = regB j (code i' j) :=
          ⟨j, code i' j, rfl⟩
        have hsig := regB_eq_sigma regB hB_disj (Classical.choose_spec (Classical.choose_spec hexB))
        dsimp only [s5, s4, s3]
        simp only [hnoAB, ↓reduceIte, hnoCB, hexB, ↓reduceDIte]
        exact congrArg (fun p : Σ j : Fin B, Fin (sz j) => decide (code i p.1 = p.2)) hsig
      dsimp only [s6]
      simp only [hex, ↓reduceDIte, hnoA, ↓reduceIte, hnoB, hC0 j ⟨i'.val, by omega⟩]
      rw [hi', hj, hs5_b]
      have hs5_c : s5 (copyAnc j ⟨i'.val, by omega⟩) = decide (code i j = code i' j) := by
        dsimp only [s5]; simp only [hnoA, ↓reduceIte, hs4_C]
      rw [hs5_c, Bool.xor_self]
    · dsimp only [s6, s5, s4, s3]; simp only [h, ↓reduceDIte]
  rw [hs1, hs2, hs3, hs4, hs5, hs6]

/-- Unified identity action of `u2nrBlocksOn` covering both `Eq. (equ:cc22)` (`x ∉ X`) and
`Eq. (equ:cc23)` (`|0^k⟩|0⟩`): whenever `regA = 0`, `copyAnc = 0`, `tofAnc = 0`, and no `code i`
(`i < m`) is completely matched in `regB`, `u2nrBlocksOn` fixes `ket x` identically. -/
theorem eval_u2nrBlocksOn_fix {N B k m : ℕ} (hm : m ≤ k) (sz : Fin B → ℕ)
    (code : Fin m → (j : Fin B) → Fin (sz j))
    (regA : Fin k ↪ Fin N) (regB : (j : Fin B) → Fin (sz j) ↪ Fin N)
    (copyAnc : Fin B → Fin k ↪ Fin N) (tofAnc : Fin k ↪ Fin N)
    (hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2)
    (hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2)
    (hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2)
    (hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2)
    (hBC : ∀ j1 l j2 r, regB j1 l ≠ copyAnc j2 r)
    (hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2)
    (x : Fin N → Bool)
    (hA0 : ∀ r : Fin k, x (regA r) = false)
    (hC0 : ∀ j r, x (copyAnc j r) = false)
    (hT0 : ∀ r, x (tofAnc r) = false)
    (hmiss : ∀ i : Fin m, ∃ j : Fin B, x (regB j (code i j)) = false) :
    Circuit.eval (u2nrBlocksOn hm sz code regA regB copyAnc tofAnc hC_disj hAC hAT hBC hCT)
      (ket x) = ket x := by
  have hfanA := eval_u2_fanA regA copyAnc hC_disj hAC
  have hfanA_dag := actsClassically_dagger_of_involutive hfanA (u2_fanA_invol regA copyAnc hAC)
  have hparXor := eval_u2_parXor hm sz code regB copyAnc hB_disj hBC
  have hfanB := eval_u2_fanB hm sz code regB copyAnc hC_disj hBC
  have hfanB_dag := actsClassically_dagger_of_involutive hfanB
    (u2_fanB_invol hm sz code regB copyAnc hBC)
  rw [u2nrBlocksOn_eq, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    Circuit.eval_append, Circuit.eval_append]
  have hfA_id : (fun w => if h : ∃ j : Fin B, ∃ r : Fin k, copyAnc j r = w then
      x w ^^ x (regA (Classical.choose (Classical.choose_spec h))) else x w) = x := by
    funext w; split_ifs with h
    · simp [hA0]
    · rfl
  have hpX_id : (fun w => if h : ∃ j : Fin B, ∃ l : Fin (sz j), regB j l = w then
      x w ^^ listXor (u2Bucket hm sz code copyAnc (Classical.choose h)
        (Classical.choose (Classical.choose_spec h))) x else x w) = x := by
    funext w; split_ifs with h
    · rw [listXor_u2Bucket_false hm sz code copyAnc _ _ x (fun _ => hC0 _ _), Bool.xor_false]
    · rfl
  rw [actsClassically_apply hfanA, hfA_id, actsClassically_apply hparXor, hpX_id,
    actsClassically_apply hfanA_dag, hfA_id]
  let y : Fin N → Bool := fun w =>
    if h : ∃ j : Fin B, ∃ i : Fin m, copyAnc j ⟨i.val, by omega⟩ = w then
      x w ^^ x (regB (Classical.choose h)
        (code (Classical.choose (Classical.choose_spec h)) (Classical.choose h)))
    else x w
  have hy_T : ∀ i : Fin m, y (tofAnc ⟨i.val, by omega⟩) = false := fun i => by
    have hno : ¬∃ j : Fin B, ∃ i' : Fin m,
        copyAnc j ⟨i'.val, by omega⟩ = tofAnc ⟨i.val, by omega⟩ :=
      fun ⟨j, _, h⟩ => hCT j _ _ h
    dsimp only [y]; simp [hno, hT0]
  have hy_C : ∀ j (i : Fin m), y (copyAnc j ⟨i.val, by omega⟩) = x (regB j (code i j)) := by
    intro j i
    have hex : ∃ j' : Fin B, ∃ i' : Fin m, copyAnc j' ⟨i'.val, by omega⟩ =
        copyAnc j ⟨i.val, by omega⟩ := ⟨j, i, rfl⟩
    have hsp := Classical.choose_spec (Classical.choose_spec hex)
    have hj := hC_disj _ j _ _ hsp
    have hi : Classical.choose (Classical.choose_spec hex) = i :=
      Fin.ext (congrArg (Fin.val : Fin k → ℕ) (copyAnc_eq_snd copyAnc hC_disj hsp))
    dsimp only [y]; simp only [hex, ↓reduceDIte, hC0 j ⟨i.val, by omega⟩, Bool.false_xor]
    rw [hi, hj]
  have htof_id : (fun w =>
      if h : ∃ i : Fin m, regA ⟨i.val, by omega⟩ = w then
        y w ^^ decide (∀ j : Fin B, y (copyAnc j ⟨(Classical.choose h).val, by omega⟩) = true)
      else y w) = y := by
    funext w; split_ifs with h
    · obtain ⟨j0, hj0⟩ := hmiss (Classical.choose h)
      have hnot : ¬∀ j : Fin B, y (copyAnc j ⟨(Classical.choose h).val, by omega⟩) = true := by
        intro hall
        have := hall j0
        rw [hy_C j0 (Classical.choose h), hj0] at this
        exact Bool.false_ne_true this
      simp [hnot]
    · rfl
  rw [actsClassically_apply hfanB]
  change Circuit.eval _ (Circuit.eval _ (ket y)) = ket x
  rw [eval_u2_parTof hm regA copyAnc tofAnc hC_disj hAC hAT hCT y hy_T, htof_id,
    actsClassically_apply hfanB_dag]
  congr 1; exact u2_fanB_invol hm sz code regB copyAnc hBC x

/-! ### Standalone Lemma 7 (`lemma:u2nr`, `main.tex:429-439`) -/

/-- **Lemma 7** (`lemma:u2nr`, `main.tex:429-439`): for `r > 0` dividing `n > 0`, `m ≤ k`, and a
subset `X = {x_0, …, x_{m-1}} ⊆ {0, 1}^n` of `m` distinct `n`-bit strings, there exists an
elementary quantum circuit `C` on `k + (n / r) * 2^r + ((n / r) * k + k)` qubits (using
`nk / r + k` clean ancillas) of size `O(nk / r)` and depth `O(log(nk))` satisfying all three
equations `(equ:cc21)`, `(equ:cc22)`, `(equ:cc23)`:
* `|e_i⟩_A |0⟩_B |0⟩_anc ↦ |0^k⟩_A |nr(x_i)⟩_B |0⟩_anc` for all `i < m`,
* `|0^k⟩_A |nr(x)⟩_B |0⟩_anc ↦ |0^k⟩_A |nr(x)⟩_B |0⟩_anc` for all `x ∉ X`,
* `|0^k⟩_A |0⟩_B |0⟩_anc ↦ |0^k⟩_A |0⟩_B |0⟩_anc`. -/
theorem u2nr_exists {n r k m : ℕ} (hn : 0 < n) (hr : 0 < r) (hdvd : r ∣ n) (hm : m ≤ k)
    (X : Fin m ↪ (Fin n → Bool)) :
    let B := n / r
    let L := B * 2 ^ r
    let A := B * k + k
    ∃ C : Circuit (k + L + A),
      IsElementary C ∧
      circuitSize C ≤ 7440 * B * k ∧
      circuitDepth C ≤ 5404 * Nat.clog 2 (B + 1) + 6 * Nat.clog 2 k + 2803 ∧
      (∀ i : Fin m,
        Circuit.eval C (ket (fun q : Fin (k + L + A) =>
            if q.val < k then decide (q.val = i.val) else false)) =
          ket (fun q : Fin (k + L + A) =>
            if h : k ≤ q.val ∧ q.val < k + L then
              nrUnaryEncode n r hr hdvd (X i) ⟨q.val - k, by dsimp only [B, L] at h; omega⟩
            else false)) ∧
      (∀ x : Fin n → Bool, (∀ i : Fin m, X i ≠ x) →
        let st : Fin (k + L + A) → Bool := fun q =>
          if h : k ≤ q.val ∧ q.val < k + L then
            nrUnaryEncode n r hr hdvd x ⟨q.val - k, by dsimp only [B, L] at h; omega⟩
          else false
        Circuit.eval C (ket st) = ket st) ∧
      Circuit.eval C (ket (fun _ : Fin (k + L + A) => false)) =
        ket (fun _ : Fin (k + L + A) => false) := by
  intro B L A
  have hB : 1 ≤ B := Nat.div_pos (Nat.le_of_dvd hn hdvd) hr
  let N := k + L + A
  let sz : Fin B → ℕ := fun _ => 2 ^ r
  have hj_bound : ∀ j : Fin B, (j.val + 1) * r ≤ n := fun j =>
    calc (j.val + 1) * r ≤ B * r := Nat.mul_le_mul_right r j.isLt
      _ = n := Nat.div_mul_cancel hdvd
  let code : Fin m → (j : Fin B) → Fin (sz j) := fun i j =>
    ⟨bitStringToNat (bitSlice (X i) (j.val * r) ((j.val + 1) * r) (hj_bound j)),
      by simpa [sz, Nat.add_mul, one_mul] using
        bitStringToNat_lt (bitSlice (X i) (j.val * r) ((j.val + 1) * r) (hj_bound j))⟩
  have hcode_inj : Function.Injective code := by
    intro i1 i2 h
    apply X.injective
    funext idx
    have hj_lt : idx.val / r < B := by
      have h1 : idx.val < r * B := by rw [mul_comm, Nat.div_mul_cancel hdvd]; exact idx.isLt
      exact Nat.div_lt_of_lt_mul h1
    let j : Fin B := ⟨idx.val / r, hj_lt⟩
    have hval := congrArg Fin.val (congrFun h j)
    dsimp only [code] at hval
    have hslice := bitStringToNat_injective hval
    have hmod_lt : idx.val % r < (j.val + 1) * r - j.val * r := by
      have : (j.val + 1) * r - j.val * r = r := by rw [Nat.add_mul, one_mul]; omega
      rw [this]; exact Nat.mod_lt idx.val hr
    have hbit := congrFun hslice ⟨idx.val % r, hmod_lt⟩
    rw [bitSlice_get, bitSlice_get] at hbit
    have hdm : j.val * r + idx.val % r = idx.val := by
      dsimp only [j]; rw [mul_comm]; exact Nat.div_add_mod idx.val r
    have hidx_eq : (⟨j.val * r + idx.val % r, by omega⟩ : Fin n) = idx := Fin.ext hdm
    simpa [hidx_eq] using hbit
  let regA : Fin k ↪ Fin N := blockEmb 0 (by omega)
  let regB : (j : Fin B) → Fin (sz j) ↪ Fin N := fun j =>
    blockEmb (k + j.val * 2 ^ r) (by
      have h1 : (j.val + 1) * 2 ^ r ≤ B * 2 ^ r := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, one_mul] at h1; dsimp only [sz, N, L]; omega)
  let copyAnc : Fin B → Fin k ↪ Fin N := fun j =>
    blockEmb (k + L + j.val * k) (by
      have h1 : (j.val + 1) * k ≤ B * k := Nat.mul_le_mul_right _ j.isLt
      rw [Nat.add_mul, one_mul] at h1; dsimp only [N, A]; omega)
  let tofAnc : Fin k ↪ Fin N := blockEmb (k + L + B * k) (by dsimp only [N, A]; omega)
  have hB_disj : ∀ j1 j2 l1 l2, regB j1 l1 = regB j2 l2 → j1 = j2 := fun j1 j2 l1 l2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv
    have h1 := l1.isLt; have h2 := l2.isLt; dsimp only [sz] at h1 h2
    have hpos : 0 < 2 ^ r := by positivity
    have hd1 : (l1.val + (k + j1.val * 2 ^ r) - k) / 2 ^ r = j1.val := by
      have : l1.val + (k + j1.val * 2 ^ r) - k = 2 ^ r * j1.val + l1.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, add_zero]
    have hd2 : (l2.val + (k + j2.val * 2 ^ r) - k) / 2 ^ r = j2.val := by
      have : l2.val + (k + j2.val * 2 ^ r) - k = 2 ^ r * j2.val + l2.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hpos, Nat.div_eq_of_lt h2, add_zero]
    exact Fin.ext (by rw [← hd1, hv, hd2])
  have hC_disj : ∀ j1 j2 r1 r2, copyAnc j1 r1 = copyAnc j2 r2 → j1 = j2 := fun j1 j2 r1 r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv
    have h1 := r1.isLt; have h2 := r2.isLt
    have hk_pos : 0 < k := by omega
    have hd1 : (r1.val + (k + L + j1.val * k) - (k + L)) / k = j1.val := by
      have : r1.val + (k + L + j1.val * k) - (k + L) = k * j1.val + r1.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt h1, add_zero]
    have hd2 : (r2.val + (k + L + j2.val * k) - (k + L)) / k = j2.val := by
      have : r2.val + (k + L + j2.val * k) - (k + L) = k * j2.val + r2.val := by ring_nf; omega
      rw [this, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt h2, add_zero]
    exact Fin.ext (by rw [← hd1, hv, hd2])
  have hAB : ∀ r1 j l, regA r1 ≠ regB j l := fun r1 j l h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv; omega
  have hAC : ∀ r1 j r2, regA r1 ≠ copyAnc j r2 := fun r1 j r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv; omega
  have hAT : ∀ r1 r2, regA r1 ≠ tofAnc r2 := fun r1 r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv; omega
  have hBC : ∀ j1 l j2 r2, regB j1 l ≠ copyAnc j2 r2 := fun j1 l j2 r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv
    have hlt := fin_mul_add_lt_u2m j1 l; dsimp only [sz] at hlt; omega
  have hBT : ∀ j l r2, regB j l ≠ tofAnc r2 := fun j l r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv
    have hlt := fin_mul_add_lt_u2m j l; dsimp only [sz] at hlt; omega
  have hCT : ∀ j r1 r2, copyAnc j r1 ≠ tofAnc r2 := fun j r1 r2 h => by
    have hv := congrArg Fin.val h; rw [blockEmb_val_u2m, blockEmb_val_u2m] at hv
    have hlt := fin_mul_add_lt_u2m j r1; omega
  have hprops := u2nrBlocksOn_props hB hm sz code regA regB copyAnc tofAnc
    hB_disj hC_disj hAC hAT hBC hCT
  refine ⟨u2nrBlocksOn hm sz code regA regB copyAnc tofAnc hC_disj hAC hAT hBC hCT,
    hprops.1, hprops.2.2.1, hprops.2.2.2, ?_, ?_, ?_⟩
  · -- Eq. (equ:cc21)
    intro i
    rw [eval_u2nrBlocksOn_match hm sz code hcode_inj regA regB copyAnc tofAnc
      hB_disj hC_disj hAB hAC hAT hBC hBT hCT _ i]
    · congr 1; funext q
      by_cases hqk : q.val < k
      · have hexA : ∃ r : Fin k, regA r = q :=
          ⟨⟨q.val, hqk⟩, Fin.ext (by rw [blockEmb_val_u2m]; simp)⟩
        have hnotB : ¬(k ≤ q.val ∧ q.val < k + L) := by omega
        simp [hexA, hnotB]
      · have hnoA : ¬∃ r : Fin k, regA r = q := fun ⟨r, hr⟩ => by
          have := congrArg Fin.val hr; rw [blockEmb_val_u2m] at this; omega
        simp only [hnoA, ↓reduceIte]
        by_cases hqB : k ≤ q.val ∧ q.val < k + L
        · have hpos : 0 < 2 ^ r := by positivity
          let j : Fin B := ⟨(q.val - k) / 2 ^ r,
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp only [L] at hqB; omega)⟩
          let l : Fin (sz j) := ⟨(q.val - k) % 2 ^ r, Nat.mod_lt _ hpos⟩
          have hql : regB j l = q := Fin.ext (by
            rw [blockEmb_val_u2m]
            have hdm := Nat.div_add_mod (q.val - k) (2 ^ r)
            dsimp only [j, l]; rw [mul_comm] at hdm; omega)
          have hexB : ∃ j' : Fin B, ∃ l' : Fin (sz j'), regB j' l' = q := ⟨j, l, hql⟩
          have hsig := regB_eq_sigma regB hB_disj
            ((Classical.choose_spec (Classical.choose_spec hexB)).trans hql.symm)
          simp only [hexB, ↓reduceDIte, hqB, and_self]
          have hdec : decide (code i (Classical.choose hexB) =
              Classical.choose (Classical.choose_spec hexB)) = decide (code i j = l) :=
            congrArg (fun p : Σ j : Fin B, Fin (sz j) => decide (code i p.1 = p.2)) hsig
          rw [hdec]
          have hnr := nrUnaryEncode_block hr hdvd (X i) j l (hj_bound j)
          have hidx_eq : (⟨j.val * 2 ^ r + l.val, by
              have hlt := fin_mul_add_lt_u2m j l; dsimp only [sz] at hlt; exact hlt⟩ :
              Fin (B * 2 ^ r)) = ⟨q.val - k, by dsimp only [B, L] at hqB ⊢; omega⟩ := Fin.ext (by
            have hdm := Nat.div_add_mod (q.val - k) (2 ^ r)
            dsimp only [j, l]; rw [mul_comm] at hdm; omega)
          rw [← hidx_eq, hnr]
          have hiff : (code i j = l) ↔
              (l.val = bitStringToNat (bitSlice (X i) (j.val * r) ((j.val +
                1) * r) (hj_bound j))) := by
            rw [Fin.ext_iff]; dsimp only [code]; exact eq_comm
          exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact hiff)
        · have hnoB : ¬∃ j : Fin B, ∃ l : Fin (sz j), regB j l = q := fun ⟨j, l, h⟩ => by
            have hv := congrArg Fin.val h; rw [blockEmb_val_u2m] at hv
            have hlt := fin_mul_add_lt_u2m j l; dsimp only [sz] at hlt
            exact hqB ⟨by omega, by omega⟩
          simp only [hnoB, ↓reduceDIte, hqB, hqk, ↓reduceIte]
    · intro r; rw [blockEmb_val_u2m]; simp [r.isLt]
    · intro j l
      have hge : ¬(regB j l).val < k := by rw [blockEmb_val_u2m]; omega
      simp [hge]
    · intro j r
      have hge : ¬(copyAnc j r).val < k := by rw [blockEmb_val_u2m]; omega
      simp [hge]
    · intro r
      have hge : ¬(tofAnc r).val < k := by rw [blockEmb_val_u2m]; omega
      simp [hge]
  · -- Eq. (equ:cc22)
    intro x hx st
    refine eval_u2nrBlocksOn_fix hm sz code regA regB copyAnc tofAnc
      hB_disj hC_disj hAC hAT hBC hCT st ?_ ?_ ?_ ?_
    · intro r
      have hno : ¬(k ≤ (regA r).val ∧ (regA r).val < k + L) := by rw [blockEmb_val_u2m]; omega
      simp [st, hno]
    · intro j r
      have hno : ¬(k ≤ (copyAnc j r).val ∧ (copyAnc j r).val < k + L) := by
        rw [blockEmb_val_u2m]; omega
      simp [st, hno]
    · intro r
      have hno : ¬(k ≤ (tofAnc r).val ∧ (tofAnc r).val < k + L) := by rw [blockEmb_val_u2m]; omega
      simp [st, hno]
    · intro i
      have hne : X i ≠ x := hx i
      have hex_idx : ∃ idx : Fin n, X i idx ≠ x idx := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨idx, hidx⟩ := hex_idx
      have hj_lt : idx.val / r < B := by
        have h1 : idx.val < r * B := by rw [mul_comm, Nat.div_mul_cancel hdvd]; exact idx.isLt
        exact Nat.div_lt_of_lt_mul h1
      let j : Fin B := ⟨idx.val / r, hj_lt⟩
      refine ⟨j, ?_⟩
      have hB_mem : k ≤ (regB j (code i j)).val ∧ (regB j (code i j)).val < k + L := by
        rw [blockEmb_val_u2m]
        have hlt := fin_mul_add_lt_u2m j (code i j); dsimp only [sz] at hlt; omega
      simp only [st, hB_mem, and_self, ↓reduceDIte]
      have hnr := nrUnaryEncode_block hr hdvd x j (code i j) (hj_bound j)
      have hsub : (⟨(regB j (code i j)).val - k, by dsimp only [B, L] at hB_mem ⊢; omega⟩ :
          Fin (B * 2 ^ r)) =
          ⟨j.val * 2 ^ r + (code i j).val, by
            have hlt := fin_mul_add_lt_u2m j (code i j); dsimp only [sz] at hlt; exact hlt⟩ :=
        Fin.ext (by dsimp only; rw [blockEmb_val_u2m]; omega)
      rw [hsub, hnr, decide_eq_false_iff_not]
      intro heq
      have hslice := bitStringToNat_injective heq
      have hmod_lt : idx.val % r < (j.val + 1) * r - j.val * r := by
        have : (j.val + 1) * r - j.val * r = r := by rw [Nat.add_mul, one_mul]; omega
        rw [this]; exact Nat.mod_lt idx.val hr
      have hbit := congrFun hslice ⟨idx.val % r, hmod_lt⟩
      rw [bitSlice_get, bitSlice_get] at hbit
      have hdm : j.val * r + idx.val % r = idx.val := by
        dsimp only [j]; rw [mul_comm]; exact Nat.div_add_mod idx.val r
      have hidx_eq : (⟨j.val * r + idx.val % r, by omega⟩ : Fin n) = idx := Fin.ext hdm
      rw [hidx_eq] at hbit
      exact hidx hbit
  · -- Eq. (equ:cc23)
    refine eval_u2nrBlocksOn_fix hm sz code regA regB copyAnc tofAnc
      hB_disj hC_disj hAC hAT hBC hCT _ (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ => ⟨⟨0, hB⟩, rfl⟩)

end Papers.arxiv_2506_16964
