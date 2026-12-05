module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Burns, "Chung-Graham and Zeckendorf
   representations", arXiv:2502.18870, https://arxiv.org/abs/2502.18870. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18870.AutomataBase
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith

/-!
# Least-Significant-Digit-First Zeckendorf Addition Automaton (`?lsd_fib u = y + z`)

This module formalizes the least-significant-digit-first Zeckendorf addition relation
`?lsd_fib u = y + z` used in Sections 2 and 3 of Rob Burns,
*Chung-Graham and Zeckendorf representations* (`arXiv:2502.18870`), constructing an explicit
deterministic finite automaton `zeckAddDFA` and proving regularity of `zeckAddLanguage`.

## Main declarations

* `Papers.arxiv_2502_18870.zeckAddLanguage`, `Papers.arxiv_2502_18870.mem_zeckAddLanguage_iff`:
  equal-length LSD Zeckendorf addition relation `u = y + z`.
* `Papers.arxiv_2502_18870.zeckAddDFA`, `Papers.arxiv_2502_18870.zeckAddDFA_accepts_eq`,
  `Papers.arxiv_2502_18870.isRegular_zeckAddLanguage`: explicit finite-state DFA and proof that
  `zeckAddLanguage` is regular.

## Source correspondence

* Section 2 (`?lsd_fib u = y + z`): `zeckAddLanguage`, `mem_zeckAddLanguage_iff`,
  `zeckAddDFA`, `zeckAddDFA_accepts_eq`, `isRegular_zeckAddLanguage`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_18870

/-! ### Zeckendorf addition language and DFA (`?lsd_fib u = y + z`) -/

/-- Language over `Fin 2 × Fin 2 × Fin 2` of equal-length LSD triples `(u, y, z)` of valid
Zeckendorf words satisfying `finWordEval u = finWordEval y + finWordEval z`. -/
def zeckAddLanguage : Language (Fin 2 × Fin 2 × Fin 2) :=
  { t | IsValidZeckWord (t.map Prod.fst) ∧
        IsValidZeckWord (t.map (fun x ↦ x.2.1)) ∧
        IsValidZeckWord (t.map (fun x ↦ x.2.2)) ∧
        finWordEval (t.map Prod.fst) =
          finWordEval (t.map (fun x ↦ x.2.1)) + finWordEval (t.map (fun x ↦ x.2.2)) }

/-- Definitional unfolding of `zeckAddLanguage`. -/
theorem zeckAddLanguage_def :
    zeckAddLanguage =
      { t : List (Fin 2 × Fin 2 × Fin 2) |
        IsValidZeckWord (t.map Prod.fst) ∧
        IsValidZeckWord (t.map (fun x ↦ x.2.1)) ∧
        IsValidZeckWord (t.map (fun x ↦ x.2.2)) ∧
        finWordEval (t.map Prod.fst) =
          finWordEval (t.map (fun x ↦ x.2.1)) + finWordEval (t.map (fun x ↦ x.2.2)) } := by
  unfold zeckAddLanguage; rfl

/-- Membership characterization for `zeckAddLanguage` on equal-length binary words. -/
theorem mem_zeckAddLanguage_iff {u y z : List (Fin 2)} (huy : u.length = y.length)
    (huz : u.length = z.length) :
    List.zip u (List.zip y z) ∈ zeckAddLanguage ↔
      IsValidZeckWord u ∧ IsValidZeckWord y ∧ IsValidZeckWord z ∧
        finWordEval u = finWordEval y + finWordEval z := by
  have hp : u.length = (List.zip y z).length := by simp [← huy, ← huz]
  have hu : (List.zip u (List.zip y z)).map Prod.fst = u := map_fst_zip_eq hp
  have hyz : (List.zip u (List.zip y z)).map Prod.snd = List.zip y z := map_snd_zip_eq hp
  have hy : (List.zip u (List.zip y z)).map (fun x ↦ x.2.1) = y := by
    change (List.zip u (List.zip y z)).map (Prod.fst ∘ Prod.snd) = y
    rw [← List.map_map, hyz]; exact map_fst_zip_eq (huy.symm.trans huz)
  have hz : (List.zip u (List.zip y z)).map (fun x ↦ x.2.2) = z := by
    change (List.zip u (List.zip y z)).map (Prod.snd ∘ Prod.snd) = z
    rw [← List.map_map, hyz]; exact map_snd_zip_eq (huy.symm.trans huz)
  change IsValidZeckWord ((List.zip u (List.zip y z)).map Prod.fst) ∧
      IsValidZeckWord ((List.zip u (List.zip y z)).map (fun x ↦ x.2.1)) ∧
      IsValidZeckWord ((List.zip u (List.zip y z)).map (fun x ↦ x.2.2)) ∧
      finWordEval ((List.zip u (List.zip y z)).map Prod.fst) =
        finWordEval ((List.zip u (List.zip y z)).map (fun x ↦ x.2.1)) +
          finWordEval ((List.zip u (List.zip y z)).map (fun x ↦ x.2.2)) ↔ _
  rw [hu, hy, hz]

/-- Internal state of `zeckAddDFA` tracking prefix length class (`0`, `1`, `≥ 2`), normalized
carry pair `(c₁, c₂) ∈ {-1, 0, 1}²` (encoded by `0, 1, 2`), and previous input bits. -/
structure ZeckAddState where
  /-- Prefix length class: `0` for empty, `1` for length `1`, `2` for length `≥ 2`. -/
  idx : Fin 3
  /-- First normalized carry `c₁ + 1 ∈ {0, 1, 2}`. -/
  c1 : Fin 3
  /-- Second normalized carry `c₂ + 1 ∈ {0, 1, 2}`. -/
  c2 : Fin 3
  /-- Previous digit of track `u`. -/
  pu : Fin 2
  /-- Previous digit of track `y`. -/
  py : Fin 2
  /-- Previous digit of track `z`. -/
  pz : Fin 2
  deriving DecidableEq

/-- Explicit finite enumeration of `ZeckAddState`. -/
instance instFintypeZeckAddState : Fintype ZeckAddState :=
  Fintype.ofEquiv (Fin 3 × Fin 3 × Fin 3 × Fin 2 × Fin 2 × Fin 2)
    { toFun := fun ⟨i, c1, c2, pu, py, pz⟩ ↦ ⟨i, c1, c2, pu, py, pz⟩
      invFun := fun st ↦ ⟨st.idx, st.c1, st.c2, st.pu, st.py, st.pz⟩
      left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl }

private def zeckAddC1Val (st : ZeckAddState) : ℤ := (st.c1 : ℤ) - 1

private def zeckAddC2Val (st : ZeckAddState) : ℤ := (st.c2 : ℤ) - 1

private def zeckAddRawStep (i : ℕ) (c1 c2 : ℤ) (a : Fin 2 × Fin 2 × Fin 2) : ℤ × ℤ :=
  let s : ℤ := (a.2.1 : ℤ) + (a.2.2 : ℤ) - (a.1 : ℤ)
  let c1' := c2 + s - c1
  let c2' := c1
  if i = 0 ∧ c1' = 2 ∧ c2' = 0 then (0, 1)
  else if i = 1 ∧ c1' = 2 ∧ c2' = -1 then (-1, 1)
  else if i = 1 ∧ c1' = -2 ∧ c2' = 1 then (1, -1)
  else if i = 1 ∧ c1' = 3 ∧ c2' = -1 then (0, 1)
  else (c1', c2')

private def zeckAddRawEvalRev : List (Fin 2 × Fin 2 × Fin 2) → ℤ × ℤ
  | [] => (0, 0)
  | a :: t =>
    let p := zeckAddRawEvalRev t
    zeckAddRawStep t.length p.1 p.2 a

private def zeckAddRawEval (t : List (Fin 2 × Fin 2 × Fin 2)) : ℤ × ℤ :=
  zeckAddRawEvalRev t.reverse

private lemma zeckAddRawEval_nil : zeckAddRawEval [] = (0, 0) := rfl

private lemma zeckAddRawEval_append_singleton (t : List (Fin 2 × Fin 2 × Fin 2))
    (a : Fin 2 × Fin 2 × Fin 2) :
    zeckAddRawEval (t ++ [a]) =
      zeckAddRawStep t.length (zeckAddRawEval t).1 (zeckAddRawEval t).2 a := by
  simp [zeckAddRawEval, zeckAddRawEvalRev]

private lemma zeckAddRawStep_fib_identity (i : ℕ) (c1 c2 : ℤ) (a : Fin 2 × Fin 2 × Fin 2) :
    (zeckAddRawStep i c1 c2 a).1 * (Nat.fib (i + 2) : ℤ) +
      (zeckAddRawStep i c1 c2 a).2 * (Nat.fib (i + 3) : ℤ) =
    c1 * (Nat.fib (i + 1) : ℤ) + c2 * (Nat.fib (i + 2) : ℤ) +
      ((a.2.1 : ℤ) + (a.2.2 : ℤ) - (a.1 : ℤ)) * (Nat.fib (i + 2) : ℤ) := by
  have hfib : (Nat.fib (i + 3) : ℤ) = (Nat.fib (i + 1) : ℤ) + (Nat.fib (i + 2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := i + 1)
  dsimp only [zeckAddRawStep]
  split_ifs with h0 h1 h2 h3
  · rcases h0 with ⟨rfl, hc1, hc2⟩
    have hf1 : (Nat.fib 1 : ℤ) = 1 := rfl
    have hf2 : (Nat.fib 2 : ℤ) = 1 := rfl
    have hf3 : (Nat.fib 3 : ℤ) = 2 := rfl
    change _ * (Nat.fib 2 : ℤ) + _ * (Nat.fib 3 : ℤ) =
      c1 * (Nat.fib 1 : ℤ) + c2 * (Nat.fib 2 : ℤ) + _ * (Nat.fib 2 : ℤ)
    rw [hf1, hf2, hf3]; omega
  · rcases h1 with ⟨rfl, hc1, hc2⟩
    have hf2 : (Nat.fib 2 : ℤ) = 1 := rfl
    have hf3 : (Nat.fib 3 : ℤ) = 2 := rfl
    have hf4 : (Nat.fib 4 : ℤ) = 3 := rfl
    change _ * (Nat.fib 3 : ℤ) + _ * (Nat.fib 4 : ℤ) =
      c1 * (Nat.fib 2 : ℤ) + c2 * (Nat.fib 3 : ℤ) + _ * (Nat.fib 3 : ℤ)
    rw [hf2, hf3, hf4]; omega
  · rcases h2 with ⟨rfl, hc1, hc2⟩
    have hf2 : (Nat.fib 2 : ℤ) = 1 := rfl
    have hf3 : (Nat.fib 3 : ℤ) = 2 := rfl
    have hf4 : (Nat.fib 4 : ℤ) = 3 := rfl
    change _ * (Nat.fib 3 : ℤ) + _ * (Nat.fib 4 : ℤ) =
      c1 * (Nat.fib 2 : ℤ) + c2 * (Nat.fib 3 : ℤ) + _ * (Nat.fib 3 : ℤ)
    rw [hf2, hf3, hf4]; omega
  · rcases h3 with ⟨rfl, hc1, hc2⟩
    have hf2 : (Nat.fib 2 : ℤ) = 1 := rfl
    have hf3 : (Nat.fib 3 : ℤ) = 2 := rfl
    have hf4 : (Nat.fib 4 : ℤ) = 3 := rfl
    change _ * (Nat.fib 3 : ℤ) + _ * (Nat.fib 4 : ℤ) =
      c1 * (Nat.fib 2 : ℤ) + c2 * (Nat.fib 3 : ℤ) + _ * (Nat.fib 3 : ℤ)
    rw [hf2, hf3, hf4]; omega
  · rw [hfib]; ring

private lemma zeckAddRawEval_spec (t : List (Fin 2 × Fin 2 × Fin 2)) :
    (zeckAddRawEval t).1 * (Nat.fib (t.length + 1) : ℤ) +
      (zeckAddRawEval t).2 * (Nat.fib (t.length + 2) : ℤ) =
    (finWordEval (t.map (fun x ↦ x.2.1)) : ℤ) +
      (finWordEval (t.map (fun x ↦ x.2.2)) : ℤ) -
      (finWordEval (t.map Prod.fst) : ℤ) := by
  induction t using List.reverseRecOn with
  | nil => simp [zeckAddRawEval_nil]
  | append_singleton t a ih =>
    rw [zeckAddRawEval_append_singleton, List.length_append, List.length_singleton,
      zeckAddRawStep_fib_identity, ih]
    simp only [List.map_append, List.map_cons, List.map_nil, finWordEval_append_singleton,
      List.length_map, Nat.cast_add, Nat.cast_mul]
    ring

private def zeckAddStep (q : Option ZeckAddState) (a : Fin 2 × Fin 2 × Fin 2) :
    Option ZeckAddState :=
  match q with
  | none => none
  | some st =>
    if (st.pu == 1 && a.1 == 1) || (st.py == 1 && a.2.1 == 1) || (st.pz == 1 && a.2.2 == 1) then
      none
    else
      let p := zeckAddRawStep st.idx.1 (zeckAddC1Val st) (zeckAddC2Val st) a
      if h : -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1 then
        let nidx : Fin 3 := if st.idx.1 = 0 then 1 else 2
        some ⟨nidx, ⟨(p.1 + 1).toNat, by omega⟩, ⟨(p.2 + 1).toNat, by omega⟩, a.1, a.2.1, a.2.2⟩
      else
        none

/-- Explicit finite-state DFA recognizing `zeckAddLanguage` (`?lsd_fib u = y + z`). -/
def zeckAddDFA : DFA (Fin 2 × Fin 2 × Fin 2) (Option ZeckAddState) where
  step := zeckAddStep
  start := some ⟨0, 1, 1, 0, 0, 0⟩
  accept := { q | ∃ st, q = some st ∧ st.c1 = 1 ∧ st.c2 = 1 }

private lemma zeckAddRawStep_idx_congr {i j : ℕ} (hij : min i 2 = min j 2) (c1 c2 : ℤ)
    (a : Fin 2 × Fin 2 × Fin 2) :
    zeckAddRawStep i c1 c2 a = zeckAddRawStep j c1 c2 a := by
  dsimp only [zeckAddRawStep]
  have h0 : i = 0 ↔ j = 0 := by omega
  have h1 : i = 1 ↔ j = 1 := by omega
  simp only [h0, h1]

private lemma zeckAddDFA_eval_some_spec {t : List (Fin 2 × Fin 2 × Fin 2)} {st : ZeckAddState}
    (heval : zeckAddDFA.eval t = some st) :
    st.idx.1 = min t.length 2 ∧
      (zeckAddC1Val st, zeckAddC2Val st) = zeckAddRawEval t ∧
      IsValidZeckWord (t.map Prod.fst) ∧
      IsValidZeckWord (t.map (fun x ↦ x.2.1)) ∧
      IsValidZeckWord (t.map (fun x ↦ x.2.2)) ∧
      (∀ b ∈ (t.map Prod.fst).getLast?, st.pu = b) ∧
      (∀ b ∈ (t.map (fun x ↦ x.2.1)).getLast?, st.py = b) ∧
      (∀ b ∈ (t.map (fun x ↦ x.2.2)).getLast?, st.pz = b) := by
  induction t using List.reverseRecOn generalizing st with
  | nil =>
    change some ⟨0, 1, 1, 0, 0, 0⟩ = some st at heval
    injection heval with hst; subst hst
    refine ⟨rfl, ?_, isValidZeckWord_nil, isValidZeckWord_nil, isValidZeckWord_nil, ?_⟩
    · rfl
    · simp
  | append_singleton t a ih =>
    rw [DFA.eval_append_singleton] at heval
    cases hprev : zeckAddDFA.eval t with
    | none => rw [hprev] at heval; simp [zeckAddDFA, zeckAddStep] at heval
    | some st₀ =>
      obtain ⟨hidx, hraw, hu, hy, hz, hpu, hpy, hpz⟩ := ih hprev
      rw [hprev] at heval
      change zeckAddStep (some st₀) a = some st at heval
      dsimp only [zeckAddStep] at heval
      set p := zeckAddRawStep st₀.idx.1 (zeckAddC1Val st₀) (zeckAddC2Val st₀) a
      by_cases hbad : ((st₀.pu == 1 && a.1 == 1) || (st₀.py == 1 && a.2.1 == 1) ||
          (st₀.pz == 1 && a.2.2 == 1)) = true
      · simp [hbad] at heval
      rw [ite_eq_right hbad] at heval
      by_cases hbound : -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1
      swap
      · rw [dite_eq_right hbound] at heval; simp at heval
      rw [dite_eq_left hbound] at heval
      injection heval with hst; subst hst
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or, not_and] at hbad
      obtain ⟨⟨hpu_ok, hpy_ok⟩, hpz_ok⟩ := hbad
      have hidx_eq : min st₀.idx.1 2 = min t.length 2 := by omega
      have hraw1 : zeckAddC1Val st₀ = (zeckAddRawEval t).1 := congrArg Prod.fst hraw
      have hraw2 : zeckAddC2Val st₀ = (zeckAddRawEval t).2 := congrArg Prod.snd hraw
      have hstep_eq : p = zeckAddRawEval (t ++ [a]) := by
        dsimp only [p]
        rw [zeckAddRawStep_idx_congr hidx_eq, hraw1, hraw2, zeckAddRawEval_append_singleton]
      have hval_c1 : zeckAddC1Val ⟨if st₀.idx.1 = 0 then 1 else 2,
          ⟨(p.1 + 1).toNat, by omega⟩, ⟨(p.2 + 1).toNat, by omega⟩, a.1, a.2.1, a.2.2⟩ = p.1 := by
        dsimp only [zeckAddC1Val]; omega
      have hval_c2 : zeckAddC2Val ⟨if st₀.idx.1 = 0 then 1 else 2,
          ⟨(p.1 + 1).toNat, by omega⟩, ⟨(p.2 + 1).toNat, by omega⟩, a.1, a.2.1, a.2.2⟩ = p.2 := by
        dsimp only [zeckAddC2Val]; omega
      have hvalid_app : ∀ {w : List (Fin 2)} {b : Fin 2} {pb : Fin 2},
          IsValidZeckWord w → (∀ c ∈ w.getLast?, pb = c) → (pb = 1 → b ≠ 1) →
          IsValidZeckWord (w ++ [b]) := by
        intro w b pb hw hlast hok
        rcases w.eq_nil_or_concat with rfl | ⟨v, c, rfl⟩
        · exact isValidZeckWord_singleton b
        · rw [List.concat_eq_append] at hw hlast ⊢
          have hc : pb = c := hlast c (by simp)
          intro i hi ⟨h1, h2⟩
          have hi1 : i + 1 < v.length + 2 := by simpa using hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi1) with hlt | heq
          · rw [List.getElem_append_left (by simp; omega)] at h1
            rw [List.getElem_append_left (by simp; omega)] at h2
            exact hw i (by simp; omega) ⟨h1, h2⟩
          · have hlast_c : (v ++ [c] ++ [b])[i]'(by simp; omega) = c := by
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
              simp [show i - v.length = 0 by omega]
            have hlast_b : (v ++ [c] ++ [b])[i + 1]'hi = b := by
              rw [List.getElem_append_right (by simp; omega)]
              simp
            exact hok (hc.trans (hlast_c.symm.trans h1)) (hlast_b.symm.trans h2)
      refine ⟨?_, ?_, by simpa using hvalid_app hu hpu hpu_ok,
        by simpa using hvalid_app hy hpy hpy_ok,
        by simpa using hvalid_app hz hpz hpz_ok, by simp, by simp, by simp⟩
      · dsimp only; split_ifs <;> simp <;> omega
      · rw [Prod.ext_iff]
        exact ⟨hval_c1.trans (congrArg Prod.fst hstep_eq),
          hval_c2.trans (congrArg Prod.snd hstep_eq)⟩

private lemma fin2_triple_int_bounds (a : Fin 2 × Fin 2 × Fin 2) :
    (a.1 : ℤ) ≤ 1 ∧ (a.2.1 : ℤ) ≤ 1 ∧ (a.2.2 : ℤ) ≤ 1 ∧
      0 ≤ (a.1 : ℤ) ∧ 0 ≤ (a.2.1 : ℤ) ∧ 0 ≤ (a.2.2 : ℤ) :=
  ⟨by exact_mod_cast Nat.le_of_lt_succ a.1.2,
   by exact_mod_cast Nat.le_of_lt_succ a.2.1.2,
   by exact_mod_cast Nat.le_of_lt_succ a.2.2.2,
   Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _⟩

private lemma zeckAddRawEval_len2_bounds_all :
    ∀ p : (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2),
      ¬ (p.1.1 = 1 ∧ p.2.1 = 1) → ¬ (p.1.2.1 = 1 ∧ p.2.2.1 = 1) →
      ¬ (p.1.2.2 = 1 ∧ p.2.2.2 = 1) →
        -1 ≤ (zeckAddRawEval [p.1, p.2]).1 ∧ (zeckAddRawEval [p.1, p.2]).1 ≤ 2 ∧
          -2 ≤ (zeckAddRawEval [p.1, p.2]).2 - (zeckAddRawEval [p.1, p.2]).1 ∧
          (zeckAddRawEval [p.1, p.2]).2 - (zeckAddRawEval [p.1, p.2]).1 ≤ 2 := by
  decide

private lemma zeckAddRawEval_len1_eq_zero :
    ∀ a0 : Fin 2 × Fin 2 × Fin 2,
      (a0.1 : ℕ) * Nat.fib 2 = (a0.2.1 : ℕ) * Nat.fib 2 + (a0.2.2 : ℕ) * Nat.fib 2 →
        zeckAddRawEval [a0] = (0, 0) := by
  decide

private lemma zeckAddRawEval_len2_eq_zero :
    ∀ p : (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2),
      (p.1.1 : ℕ) * Nat.fib 2 + (p.2.1 : ℕ) * Nat.fib 3 =
        ((p.1.2.1 : ℕ) * Nat.fib 2 + (p.2.2.1 : ℕ) * Nat.fib 3) +
          ((p.1.2.2 : ℕ) * Nat.fib 2 + (p.2.2.2 : ℕ) * Nat.fib 3) →
        zeckAddRawEval [p.1, p.2] = (0, 0) := by
  decide

private lemma zeckAddRawEval_len1_step_bounds :
    ∀ a0 : Fin 2 × Fin 2 × Fin 2,
      -1 ≤ (zeckAddRawEval [a0]).1 ∧ (zeckAddRawEval [a0]).1 ≤ 1 ∧
        -1 ≤ (zeckAddRawEval [a0]).2 ∧ (zeckAddRawEval [a0]).2 ≤ 1 := by
  decide

private lemma zeckAddRawEval_bound_three_le :
    ∀ {k : ℕ}, 3 ≤ k → ∀ {s : List (Fin 2 × Fin 2 × Fin 2)}, s.length = k →
      IsValidZeckWord (s.map Prod.fst) →
      IsValidZeckWord (s.map (fun x ↦ x.2.1)) →
      IsValidZeckWord (s.map (fun x ↦ x.2.2)) →
      -(Nat.fib (k + 2) : ℤ) + 2 ≤ (zeckAddRawEval s).1 ∧
        (zeckAddRawEval s).1 ≤ (Nat.fib (k + 2) : ℤ) - 1 ∧
        -(Nat.fib (k + 1) : ℤ) + 2 ≤ (zeckAddRawEval s).2 ∧
        (zeckAddRawEval s).2 ≤ (Nat.fib (k + 1) : ℤ) - 1
  | 3, _, s, hs, hu, hy, hz => by
    rcases s with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp at hs
    have h2 := zeckAddRawEval_len2_bounds_all (a0, a1)
      (by simpa using hu 0 (by simp))
      (by simpa using hy 0 (by simp))
      (by simpa using hz 0 (by simp))
    dsimp only at h2
    have hstep : zeckAddRawEval [a0, a1, a2] =
        zeckAddRawStep 2 (zeckAddRawEval [a0, a1]).1 (zeckAddRawEval [a0, a1]).2 a2 :=
      zeckAddRawEval_append_singleton [a0, a1] a2
    rw [hstep]
    dsimp only [zeckAddRawStep]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, false_and, ↓reduceIte]
    have hf4 : (Nat.fib 4 : ℤ) = 3 := rfl
    have hf5 : (Nat.fib 5 : ℤ) = 5 := rfl
    obtain ⟨ha1, ha2, ha3, ha0⟩ := fin2_triple_int_bounds a2
    rw [hf4, hf5]
    exact ⟨by omega, by omega, by omega, by omega⟩
  | k + 4, _, s, hs, hu, hy, hz => by
    rcases s.eq_nil_or_concat with rfl | ⟨p, a, rfl⟩
    · simp at hs
    · rw [List.concat_eq_append, List.length_append, List.length_singleton] at hs
      have hplen : p.length = k + 3 := by omega
      have hpu : IsValidZeckWord (p.map Prod.fst) := by
        rw [List.concat_eq_append, List.map_append] at hu
        exact isValidZeckWord_of_append_right hu
      have hpy : IsValidZeckWord (p.map (fun x ↦ x.2.1)) := by
        rw [List.concat_eq_append, List.map_append] at hy
        exact isValidZeckWord_of_append_right hy
      have hpz : IsValidZeckWord (p.map (fun x ↦ x.2.2)) := by
        rw [List.concat_eq_append, List.map_append] at hz
        exact isValidZeckWord_of_append_right hz
      obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ :=
        zeckAddRawEval_bound_three_le (k := k + 3) (by omega) hplen hpu hpy hpz
      rw [List.concat_eq_append, zeckAddRawEval_append_singleton, hplen]
      dsimp only [zeckAddRawStep]
      simp only [show k + 3 ≠ 0 by omega, show k + 3 ≠ 1 by omega, false_and, ↓reduceIte]
      have hfib : (Nat.fib (k + 4 + 2) : ℤ) =
          (Nat.fib (k + 3 + 1) : ℤ) + (Nat.fib (k + 3 + 2) : ℤ) := by
        have h := Nat.fib_add_two (n := k + 4)
        rw [show k + 4 + 1 = k + 3 + 2 by omega, show k + 4 = k + 3 + 1 by omega] at h
        exact_mod_cast h
      have hfib1 : (Nat.fib (k + 4 + 1) : ℤ) = (Nat.fib (k + 3 + 2) : ℤ) := by
        rw [show k + 4 + 1 = k + 3 + 2 by omega]
      obtain ⟨ha1, ha2, ha3, ha0⟩ := fin2_triple_int_bounds a
      rw [hfib, hfib1]
      exact ⟨by omega, by omega, by omega, by omega⟩

private lemma zeckAddRawEval_eq_zero_of_eval_eq {t : List (Fin 2 × Fin 2 × Fin 2)}
    (hu : IsValidZeckWord (t.map Prod.fst))
    (hy : IsValidZeckWord (t.map (fun x ↦ x.2.1)))
    (hz : IsValidZeckWord (t.map (fun x ↦ x.2.2)))
    (heq : finWordEval (t.map Prod.fst) =
      finWordEval (t.map (fun x ↦ x.2.1)) + finWordEval (t.map (fun x ↦ x.2.2))) :
    zeckAddRawEval t = (0, 0) := by
  have hspec0 : (zeckAddRawEval t).1 * (Nat.fib (t.length + 1) : ℤ) +
      (zeckAddRawEval t).2 * (Nat.fib (t.length + 2) : ℤ) = 0 := by
    have hs := zeckAddRawEval_spec t; omega
  rcases Nat.lt_or_ge t.length 3 with hlt | hge
  · rcases (by omega : t.length = 0 ∨ t.length = 1 ∨ t.length = 2) with h0 | h1 | h2
    · obtain rfl : t = [] := List.eq_nil_of_length_eq_zero h0; rfl
    · rcases t with _ | ⟨a0, _ | _⟩ <;> simp at h1
      simp only [List.map_cons, List.map_nil, finWordEval_cons, finWordEvalFrom_nil, add_zero]
        at heq
      exact zeckAddRawEval_len1_eq_zero a0 heq
    · rcases t with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> simp at h2
      simp only [List.map_cons, List.map_nil, finWordEval_cons, finWordEvalFrom_cons,
        finWordEvalFrom_nil, add_zero] at heq
      exact zeckAddRawEval_len2_eq_zero (a0, a1) heq
  · obtain ⟨h1lo, h1hi, _, _⟩ := zeckAddRawEval_bound_three_le hge rfl hu hy hz
    have hcop : Nat.Coprime (Nat.fib (t.length + 2)) (Nat.fib (t.length + 1)) :=
      (Nat.fib_coprime_fib_succ (t.length + 1)).symm
    have hdvd_nat : Nat.fib (t.length + 2) ∣
        (zeckAddRawEval t).1.natAbs * Nat.fib (t.length + 1) := by
      refine ⟨(zeckAddRawEval t).2.natAbs, ?_⟩
      have hmul_eq : (zeckAddRawEval t).1 * (Nat.fib (t.length + 1) : ℤ) =
          -(zeckAddRawEval t).2 * (Nat.fib (t.length + 2) : ℤ) := by linarith
      have habs := congrArg Int.natAbs hmul_eq
      simpa [Int.natAbs_mul, mul_comm] using habs
    have hdvd : Nat.fib (t.length + 2) ∣ (zeckAddRawEval t).1.natAbs :=
      hcop.dvd_of_dvd_mul_right hdvd_nat
    have hlt_fib : (zeckAddRawEval t).1.natAbs < Nat.fib (t.length + 2) := by omega
    have hc1_abs : (zeckAddRawEval t).1.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt_fib
    have hc1 : (zeckAddRawEval t).1 = 0 := Int.natAbs_eq_zero.mp hc1_abs
    rw [hc1, zero_mul, zero_add] at hspec0
    have hf2pos : (0 : ℤ) < Nat.fib (t.length + 2) := by
      exact_mod_cast Nat.fib_pos.mpr (by omega)
    have hc2 : (zeckAddRawEval t).2 = 0 := (mul_eq_zero.mp hspec0).resolve_right hf2pos.ne'
    exact Prod.ext hc1 hc2

private lemma zeckAddRawEval_prefix_bounded {t p s : List (Fin 2 × Fin 2 × Fin 2)}
    (hu : IsValidZeckWord (t.map Prod.fst))
    (hy : IsValidZeckWord (t.map (fun x ↦ x.2.1)))
    (hz : IsValidZeckWord (t.map (fun x ↦ x.2.2)))
    (heq : finWordEval (t.map Prod.fst) =
      finWordEval (t.map (fun x ↦ x.2.1)) + finWordEval (t.map (fun x ↦ x.2.2)))
    (hps : p ++ s = t) :
    -1 ≤ (zeckAddRawEval p).1 ∧ (zeckAddRawEval p).1 ≤ 1 ∧
      -1 ≤ (zeckAddRawEval p).2 ∧ (zeckAddRawEval p).2 ≤ 1 := by
  have hend := zeckAddRawEval_eq_zero_of_eval_eq hu hy hz heq
  suffices h : ∀ m, ∀ p' s' : List (Fin 2 × Fin 2 × Fin 2),
      p' ++ s' = t → s'.length = m →
      -1 ≤ (zeckAddRawEval p').1 ∧ (zeckAddRawEval p').1 ≤ 1 ∧
        -1 ≤ (zeckAddRawEval p').2 ∧ (zeckAddRawEval p').2 ≤ 1 by
    exact h s.length p s hps rfl
  intro m
  induction m with
  | zero =>
    intro p' s' hps' hs'
    obtain rfl : s' = [] := List.eq_nil_of_length_eq_zero hs'
    rw [List.append_nil] at hps'; subst hps'
    simp [hend]
  | succ m ih =>
    intro p' s' hps' hs'
    rcases s' with _ | ⟨a, s''⟩
    · simp at hs'
    · have hps'' : (p' ++ [a]) ++ s'' = t := by simpa using hps'
      obtain ⟨h1', h2', h3', h4'⟩ := ih (p' ++ [a]) s'' hps'' (by simpa using hs')
      rw [zeckAddRawEval_append_singleton] at h1' h2' h3' h4'
      rcases Nat.lt_or_ge p'.length 2 with hplt | hpge
      · rcases (by omega : p'.length = 0 ∨ p'.length = 1) with hp0 | hp1
        · obtain rfl : p' = [] := List.eq_nil_of_length_eq_zero hp0
          simp [zeckAddRawEval_nil]
        · rcases p' with _ | ⟨a0, _ | _⟩ <;> simp at hp1
          exact zeckAddRawEval_len1_step_bounds a0
      · dsimp only [zeckAddRawStep] at h1' h2' h3' h4'
        have h0 : p'.length ≠ 0 := by omega
        have h1ne : p'.length ≠ 1 := by omega
        simp only [h0, false_and, ↓reduceIte, h1ne] at h1' h2' h3' h4'
        have hspec := zeckAddRawEval_spec p'
        have hpu : IsValidZeckWord (p'.map Prod.fst) := by
          have hm := hu
          rw [← hps', List.map_append] at hm
          exact isValidZeckWord_of_append_right hm
        have hpy : IsValidZeckWord (p'.map (fun x ↦ x.2.1)) := by
          have hm := hy
          rw [← hps', List.map_append] at hm
          exact isValidZeckWord_of_append_right hm
        have hpz : IsValidZeckWord (p'.map (fun x ↦ x.2.2)) := by
          have hm := hz
          rw [← hps', List.map_append] at hm
          exact isValidZeckWord_of_append_right hm
        have hlt_u : (finWordEval (p'.map Prod.fst) : ℤ) < (Nat.fib (p'.length + 2) : ℤ) := by
          have h := finWordEval_lt_fib_of_isValidZeckWord hpu
          rw [List.length_map] at h; exact_mod_cast h
        have hlt_y : (finWordEval (p'.map (fun x ↦ x.2.1)) : ℤ) <
            (Nat.fib (p'.length + 2) : ℤ) := by
          have h := finWordEval_lt_fib_of_isValidZeckWord hpy
          rw [List.length_map] at h; exact_mod_cast h
        have hlt_z : (finWordEval (p'.map (fun x ↦ x.2.2)) : ℤ) <
            (Nat.fib (p'.length + 2) : ℤ) := by
          have h := finWordEval_lt_fib_of_isValidZeckWord hpz
          rw [List.length_map] at h; exact_mod_cast h
        have hnn_u : (0 : ℤ) ≤ finWordEval (p'.map Prod.fst) := Nat.cast_nonneg _
        have hnn_y : (0 : ℤ) ≤ finWordEval (p'.map (fun x ↦ x.2.1)) := Nat.cast_nonneg _
        have hnn_z : (0 : ℤ) ≤ finWordEval (p'.map (fun x ↦ x.2.2)) := Nat.cast_nonneg _
        have hfA : (2 : ℤ) ≤ Nat.fib (p'.length + 1) := by
          have h : Nat.fib 3 ≤ Nat.fib (p'.length + 1) := Nat.fib_mono (by omega)
          exact_mod_cast h
        have hfB : (Nat.fib (p'.length + 1) : ℤ) + 1 ≤ Nat.fib (p'.length + 2) := by
          have hrec : Nat.fib (p'.length + 2) = Nat.fib p'.length + Nat.fib (p'.length + 1) :=
            Nat.fib_add_two
          have hpos : 1 ≤ Nat.fib p'.length := Nat.fib_pos.mpr (by omega)
          exact_mod_cast (by omega : Nat.fib (p'.length + 1) + 1 ≤ Nat.fib (p'.length + 2))
        obtain ⟨ha1, ha2, ha3, ha0⟩ := fin2_triple_int_bounds a
        refine ⟨h3', h4', ?_, ?_⟩
        · by_contra! hlt
          have hmul1 : (zeckAddRawEval p').1 * (Nat.fib (p'.length + 1) : ℤ) ≤
              1 * (Nat.fib (p'.length + 1) : ℤ) := by nlinarith
          have hmul2 : (zeckAddRawEval p').2 * (Nat.fib (p'.length + 2) : ℤ) ≤
              (-2) * (Nat.fib (p'.length + 2) : ℤ) := by nlinarith
          linarith
        · by_contra! hgt
          rcases (by omega : (zeckAddRawEval p').1 = -1 ∨ 0 ≤ (zeckAddRawEval p').1) with hc1 | hc1
          · omega
          · have hmul1 : 0 ≤ (zeckAddRawEval p').1 * (Nat.fib (p'.length + 1) : ℤ) := by nlinarith
            have hmul2 : 2 * (Nat.fib (p'.length + 2) : ℤ) ≤
                (zeckAddRawEval p').2 * (Nat.fib (p'.length + 2) : ℤ) := by nlinarith
            linarith

/-- `zeckAddDFA` accepts precisely `zeckAddLanguage`. -/
@[simp, grind =]
theorem zeckAddDFA_accepts_eq : zeckAddDFA.accepts = zeckAddLanguage := by
  ext t
  rw [DFA.mem_accepts]
  constructor
  · rintro ⟨st, heval, hc1, hc2⟩
    obtain ⟨_, hraw, hu, hy, hz, _⟩ := zeckAddDFA_eval_some_spec heval
    have h01 : zeckAddC1Val st = 0 := by simp [zeckAddC1Val, hc1]
    have h02 : zeckAddC2Val st = 0 := by simp [zeckAddC2Val, hc2]
    rw [h01, h02] at hraw
    have hspec := zeckAddRawEval_spec t
    rw [← congrArg Prod.fst hraw, ← congrArg Prod.snd hraw] at hspec
    refine ⟨hu, hy, hz, ?_⟩
    omega
  · rintro ⟨hu, hy, hz, heq⟩
    suffices h : ∀ p s : List (Fin 2 × Fin 2 × Fin 2), p ++ s = t →
        ∃ st, zeckAddDFA.eval p = some st ∧
          st.idx.1 = min p.length 2 ∧
          (zeckAddC1Val st, zeckAddC2Val st) = zeckAddRawEval p ∧
          (∀ b ∈ (p.map Prod.fst).getLast?, st.pu = b) ∧
          (∀ b ∈ (p.map (fun x ↦ x.2.1)).getLast?, st.py = b) ∧
          (∀ b ∈ (p.map (fun x ↦ x.2.2)).getLast?, st.pz = b) by
      obtain ⟨st, heval, _, hraw, _⟩ := h t [] (List.append_nil t)
      have hend := zeckAddRawEval_eq_zero_of_eval_eq hu hy hz heq
      rw [hend] at hraw
      have hc1 : st.c1 = 1 := by
        have h1 : zeckAddC1Val st = 0 := congrArg Prod.fst hraw
        dsimp only [zeckAddC1Val] at h1; omega
      have hc2 : st.c2 = 1 := by
        have h2 : zeckAddC2Val st = 0 := congrArg Prod.snd hraw
        dsimp only [zeckAddC2Val] at h2; omega
      exact ⟨st, heval, hc1, hc2⟩
    intro p
    induction p using List.reverseRecOn with
    | nil =>
      intro _ _
      exact ⟨⟨0, 1, 1, 0, 0, 0⟩, rfl, rfl, rfl, by simp⟩
    | append_singleton p a ih =>
      intro s hps
      obtain ⟨st₀, heval₀, hidx₀, hraw₀, hpu₀, hpy₀, hpz₀⟩ := ih (a :: s) (by simpa using hps)
      have hpu_ok : ¬ (st₀.pu = 1 ∧ a.1 = 1) := by
        rintro ⟨h1, h2⟩
        rcases p.eq_nil_or_concat with rfl | ⟨v, c, rfl⟩
        · change some ⟨0, 1, 1, 0, 0, 0⟩ = some st₀ at heval₀
          injection heval₀ with hst; subst hst; simp at h1
        · have hlast : c.1 ∈ ((v.concat c).map Prod.fst).getLast? := by simp
          have hpu_eq := hpu₀ c.1 hlast
          have hvu : IsValidZeckWord (((v.concat c ++ [a]) ++ s).map Prod.fst) := hps ▸ hu
          rw [List.map_append] at hvu
          have hvp : IsValidZeckWord ((v.concat c ++ [a]).map Prod.fst) :=
            isValidZeckWord_of_append_right hvu
          simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at hvp
          have hnot := hvp v.length (by simp)
          have hge1 : ((v.map Prod.fst ++ [c.1]) ++ [a.1])[v.length]'(by simp) = c.1 := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hge2 : ((v.map Prod.fst ++ [c.1]) ++ [a.1])[v.length + 1]'(by simp) = a.1 := by
            rw [List.getElem_append_right (by simp)]; simp
          exact hnot ⟨hge1.trans (hpu_eq.symm.trans h1), hge2.trans h2⟩
      have hpy_ok : ¬ (st₀.py = 1 ∧ a.2.1 = 1) := by
        rintro ⟨h1, h2⟩
        rcases p.eq_nil_or_concat with rfl | ⟨v, c, rfl⟩
        · change some ⟨0, 1, 1, 0, 0, 0⟩ = some st₀ at heval₀
          injection heval₀ with hst; subst hst; simp at h1
        · have hlast : c.2.1 ∈ ((v.concat c).map (fun x ↦ x.2.1)).getLast? := by simp
          have hpy_eq := hpy₀ c.2.1 hlast
          have hvy : IsValidZeckWord (((v.concat c ++ [a]) ++ s).map (fun x ↦ x.2.1)) := hps ▸ hy
          rw [List.map_append] at hvy
          have hvp : IsValidZeckWord ((v.concat c ++ [a]).map (fun x ↦ x.2.1)) :=
            isValidZeckWord_of_append_right hvy
          simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at hvp
          have hnot := hvp v.length (by simp)
          have hge1 : ((v.map (fun x ↦ x.2.1) ++ [c.2.1]) ++ [a.2.1])[v.length]'(by simp) =
              c.2.1 := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hge2 : ((v.map (fun x ↦ x.2.1) ++ [c.2.1]) ++ [a.2.1])[v.length + 1]'(by simp) =
              a.2.1 := by
            rw [List.getElem_append_right (by simp)]; simp
          exact hnot ⟨hge1.trans (hpy_eq.symm.trans h1), hge2.trans h2⟩
      have hpz_ok : ¬ (st₀.pz = 1 ∧ a.2.2 = 1) := by
        rintro ⟨h1, h2⟩
        rcases p.eq_nil_or_concat with rfl | ⟨v, c, rfl⟩
        · change some ⟨0, 1, 1, 0, 0, 0⟩ = some st₀ at heval₀
          injection heval₀ with hst; subst hst; simp at h1
        · have hlast : c.2.2 ∈ ((v.concat c).map (fun x ↦ x.2.2)).getLast? := by simp
          have hpz_eq := hpz₀ c.2.2 hlast
          have hvz : IsValidZeckWord (((v.concat c ++ [a]) ++ s).map (fun x ↦ x.2.2)) := hps ▸ hz
          rw [List.map_append] at hvz
          have hvp : IsValidZeckWord ((v.concat c ++ [a]).map (fun x ↦ x.2.2)) :=
            isValidZeckWord_of_append_right hvz
          simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at hvp
          have hnot := hvp v.length (by simp)
          have hge1 : ((v.map (fun x ↦ x.2.2) ++ [c.2.2]) ++ [a.2.2])[v.length]'(by simp) =
              c.2.2 := by
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hge2 : ((v.map (fun x ↦ x.2.2) ++ [c.2.2]) ++ [a.2.2])[v.length + 1]'(by simp) =
              a.2.2 := by
            rw [List.getElem_append_right (by simp)]; simp
          exact hnot ⟨hge1.trans (hpz_eq.symm.trans h1), hge2.trans h2⟩
      have hidx_eq : min st₀.idx.1 2 = min p.length 2 := by omega
      have hraw1 : zeckAddC1Val st₀ = (zeckAddRawEval p).1 := congrArg Prod.fst hraw₀
      have hraw2 : zeckAddC2Val st₀ = (zeckAddRawEval p).2 := congrArg Prod.snd hraw₀
      have hstep_eq : zeckAddRawStep st₀.idx.1 (zeckAddC1Val st₀) (zeckAddC2Val st₀) a =
          zeckAddRawEval (p ++ [a]) := by
        rw [zeckAddRawStep_idx_congr hidx_eq, hraw1, hraw2, zeckAddRawEval_append_singleton]
      set r := zeckAddRawStep st₀.idx.1 (zeckAddC1Val st₀) (zeckAddC2Val st₀) a
      have hbd_step : -1 ≤ r.1 ∧ r.1 ≤ 1 ∧ -1 ≤ r.2 ∧ r.2 ≤ 1 := by
        rw [hstep_eq]
        exact zeckAddRawEval_prefix_bounded hu hy hz heq hps
      let nidx : Fin 3 := if st₀.idx.1 = 0 then 1 else 2
      let st : ZeckAddState :=
        ⟨nidx, ⟨(r.1 + 1).toNat, by omega⟩, ⟨(r.2 + 1).toNat, by omega⟩, a.1, a.2.1, a.2.2⟩
      refine ⟨st, ?_, ?_, ?_, by simp [st], by simp [st], by simp [st]⟩
      · rw [DFA.eval_append_singleton, heval₀]
        change zeckAddStep (some st₀) a = some st
        dsimp only [zeckAddStep]
        have hcond : ((st₀.pu == 1 && a.1 == 1) || (st₀.py == 1 && a.2.1 == 1) ||
            (st₀.pz == 1 && a.2.2 == 1)) = false := by
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [ite_eq_right (by simp [hcond]), dite_eq_left hbd_step]
      · dsimp only [st, nidx]; split_ifs <;> simp <;> omega
      · rw [Prod.ext_iff]
        have hc1 : zeckAddC1Val st = r.1 := by dsimp only [zeckAddC1Val, st]; omega
        have hc2 : zeckAddC2Val st = r.2 := by dsimp only [zeckAddC2Val, st]; omega
        exact ⟨hc1.trans (congrArg Prod.fst hstep_eq), hc2.trans (congrArg Prod.snd hstep_eq)⟩

/-- The Zeckendorf addition language `zeckAddLanguage` (`?lsd_fib u = y + z`) is regular. -/
theorem isRegular_zeckAddLanguage : Language.IsRegular zeckAddLanguage :=
  ⟨Option ZeckAddState, inferInstanceAs (Fintype (Option ZeckAddState)), zeckAddDFA,
    zeckAddDFA_accepts_eq⟩

end Papers.arxiv_2502_18870
