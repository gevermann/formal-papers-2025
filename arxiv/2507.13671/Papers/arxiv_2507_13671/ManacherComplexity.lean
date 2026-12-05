module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Combinatorics of
   Palindromes", arXiv:2507.13671, https://arxiv.org/abs/2507.13671. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2507_13671.Basic
public import Papers.arxiv_2507_13671.CounterArrays
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Combinatorial Complexity of the Manacher Array

This module formalizes Section 3 (`sec:ent`, `main.tex:261-297, 461-578`) of Michael Itzhaki,
*Combinatorics of Palindromes* (`arXiv:2507.13671`):

* The count `ρ_n` (`manacherCount n`) of distinct Manacher arrays of length-`n` strings.
* The lower bound `ρ_n = Ω(3^n)` (`main.tex:268-271`) via permutation uniqueness of ternary
  strings (I et al., SPIRE 2010, Lemma 2).
* The `O(n)`-bit (`≤ 3n - 1` bits) compact Manacher representation and reconstruction algorithm
  (`l:compact-man`, `main.tex:466-548`), powered by
  `Cslib.Algorithms.Lean.Palindrome.min_radius_mirror`.
* The explicit bijection between compact Manacher representations and counter arrays
  (`lem:compact-is-counter`, `main.tex:554-570`).
* The upper bound `ρ_n ≤ r_{n+1}` (`thm:tandem-trees`, `main.tex:275-277`, Corollary at
  `main.tex:573-575`) and strictness `ρ_3 < r_4` (`main.tex:463`).

## Main definitions

* `Papers.arxiv_2507_13671.ValidManacherArray`, `Papers.arxiv_2507_13671.manacherCount`:
  distinct Manacher arrays of length-`n` strings and their count `ρ_n`.
* `Papers.arxiv_2507_13671.CompactManacherRep`: the compact difference-array representation `B`
  of length `n` (`l:compact-man`, `lem:compact-is-counter`).
* `Papers.arxiv_2507_13671.encodeCompactBits`, `Papers.arxiv_2507_13671.decodeCompactBits`,
  `Papers.arxiv_2507_13671.reconstructManacherFromBits`: unary bit encoding in `≤ 3n - 1` bits
  and Manacher-array reconstruction.
* `Papers.arxiv_2507_13671.compactRepEquivCounterArray`: explicit equivalence
  `CompactManacherRep n ≃ CounterArray n`.

## Main results

* `Papers.arxiv_2507_13671.manacherCount_lower_bound` and
  `Papers.arxiv_2507_13671.manacherCount_isOmega_three_pow`: `3^n ≤ 6 * ρ_n` and `ρ_n = Ω(3^n)`
  (`main.tex:268-271`).
* `Papers.arxiv_2507_13671.compact_manacher_representation`: `≤ 3n - 1`-bit lossless
  representation of `manacherArray w` (`l:compact-man`, `main.tex:466-468`).
* `Papers.arxiv_2507_13671.manacherCount_le_compactRepCount`: `ρ_n ≤ |CompactManacherRep n|`
  (Corollary, `main.tex:573-575`).
* `Papers.arxiv_2507_13671.manacherCount_le_rootedDuplicationTreeCount`: `ρ_n ≤ r_{n+1}`
  (`thm:tandem-trees`, `main.tex:275-277`).
* `Papers.arxiv_2507_13671.manacherCount_three_lt_rootedDuplicationTreeCount_four`:
  strictness `ρ_3 < r_4` via the unrealizable counter array `[1, 1, 2]` (`main.tex:463`).
-/

public section

namespace Papers.arxiv_2507_13671

open Cslib.Algorithms.Lean.Palindrome
open Asymptotics Filter

/-! ### Valid Manacher Arrays and `ρ_n` -/

/-- Every string `w : List α` over an arbitrary alphabet has the same Manacher array as a canonical
string of the same length over `Fin w.length` (mapping each character to its first occurrence). -/
theorem exists_fin_sameManacher {α : Type*} [DecidableEq α] (w : List α) :
    ∃ u : List (Fin w.length), SameManacher w u := by
  let u : List (Fin w.length) := List.ofFn fun i : Fin w.length =>
    ⟨w.idxOf w[i.1], List.idxOf_lt_length_iff.mpr (List.getElem_mem i.2)⟩
  refine ⟨u, ?_⟩
  rw [sameManacher_iff_palindrome_extract]
  have hlen : w.length = u.length := by simp only [u, List.length_ofFn]
  refine ⟨hlen, fun a b hab hb => ?_⟩
  have heq_iff : ∀ i j (hi : i < w.length) (hj : j < w.length),
      w[i]'hi = w[j]'hj ↔ u[i]'(hlen ▸ hi) = u[j]'(hlen ▸ hj) := by
    intro i j hi hj
    simp only [u, List.getElem_ofFn, Fin.mk.injEq]
    constructor
    · intro h; rw [h]
    · intro h
      have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hi))
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hj))
      rw [← h1, ← h2]
      congr 1
  rw [List.palindrome_extract_iff hb, List.palindrome_extract_iff (hlen ▸ hb)]
  refine forall_congr' fun i => imp_congr_right fun hai => imp_congr_right fun hib => ?_
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    Option.some.injEq, Option.some.injEq]
  exact heq_iff i (a + b - 1 - i) (by omega) (by omega)

/-- A valid Manacher array of a length-`n` string (`main.tex:264`). By `exists_fin_sameManacher`,
realizability over `Fin n` is equivalent to realizability over any alphabet type. -/
@[ext]
structure ValidManacherArray (n : ℕ) where
  /-- The `(2 * n - 1)`-entry Manacher array. -/
  entries : List ℕ
  /-- Realized by some length-`n` string over `Fin n`. -/
  realizable : ∃ w : List (Fin n), w.length = n ∧ manacherArray w = entries
  deriving DecidableEq

/-- Package `manacherArray w` of any string `w : List α` as a `ValidManacherArray w.length`. -/
noncomputable def validManacherArrayOfString {α : Type*} [DecidableEq α] (w : List α) :
    ValidManacherArray w.length :=
  ⟨manacherArray w, by
    obtain ⟨u, hu⟩ := exists_fin_sameManacher w
    exact ⟨u, hu.length_eq.symm, hu.manacherArray_eq.symm⟩⟩

@[simp]
theorem validManacherArrayOfString_entries {α : Type*} [DecidableEq α] (w : List α) :
    (validManacherArrayOfString w).entries = manacherArray w := by
  simp only [validManacherArrayOfString]

theorem ValidManacherArray.length_entries {n : ℕ} (v : ValidManacherArray n) :
    v.entries.length = 2 * n - 1 := by
  obtain ⟨w, hw, hman⟩ := v.realizable
  rw [← hman, length_manacherArray, hw]

/-- `ValidManacherArray n` is finite (embeds into `Fin (2 * n - 1) → Fin (n + 1)`). -/
noncomputable instance instFintypeValidManacherArray (n : ℕ) :
    Fintype (ValidManacherArray n) := by
  classical
  refine Fintype.ofInjective (fun (v : ValidManacherArray n) (i : Fin (2 * n - 1)) =>
      (⟨v.entries[i.1]'(by rw [v.length_entries]; exact i.2), by
        obtain ⟨w, hw, hman⟩ := v.realizable
        have hget : v.entries[i.1]'(by rw [v.length_entries]; exact i.2) =
            (manacherArray w)[i.1]'(by rw [length_manacherArray, hw]; exact i.2) := by
          simp only [hman]
        rw [hget, getElem_manacherArray]
        have hr := radius_le_half w (i.1 + 1)
        omega⟩ : Fin (n + 1))) ?_
  intro v₁ v₂ h
  ext1
  apply List.ext_getElem (v₁.length_entries.trans v₂.length_entries.symm)
  intro i hi1 hi2
  have hfn := congrFun h ⟨i, v₁.length_entries ▸ hi1⟩
  exact Fin.mk.inj hfn

/-- The number `ρ_n` of distinct Manacher arrays corresponding to strings of length `n`
(`main.tex:264`). -/
noncomputable def manacherCount (n : ℕ) : ℕ :=
  Fintype.card (ValidManacherArray n)

/-! ### Lower Bound `ρ_n = Ω(3^n)` (`main.tex:268-271`) -/

/-- **I et al. (SPIRE 2010), Lemma 2** (`main.tex:271`): Any two ternary strings with the same
Manacher array agree up to a permutation of the 3-letter alphabet `Fin 3`. -/
theorem ternary_sameManacher_exists_perm {w u : List (Fin 3)} (h : SameManacher w u) :
    ∃ π : Equiv.Perm (Fin 3), u = w.map π := by
  have hlen : w.length = u.length := h.length_eq
  have hpal := (sameManacher_iff_palindrome_extract.mp h).2
  suffices hpref : ∀ m (hm : m ≤ w.length),
      ∃ π : Equiv.Perm (Fin 3), ∀ k (hk : k < m), u[k]'(by omega) = π (w[k]'(by omega)) by
    obtain ⟨π, hπ⟩ := hpref w.length le_rfl
    refine ⟨π, List.ext_getElem (by rw [List.length_map, hlen]) fun i hi1 hi2 => ?_⟩
    rw [List.getElem_map]
    exact hπ i (by omega)
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Equiv.refl _, fun k hk => by omega⟩
  | succ m ih =>
    intro hm
    obtain ⟨π, hπ⟩ := ih (by omega)
    by_cases hdep : ∃ i < m, (w.extract i (m + 1)).Palindrome
    · -- Palindromically dependent: `w[m] = w[i]` and `u[m] = u[i] = π (w[i]) = π (w[m])`.
      obtain ⟨i, him, hwp⟩ := hdep
      have hup : (u.extract i (m + 1)).Palindrome := (hpal i (m + 1) (by omega) hm).mp hwp
      have hw_eq : w[i]'(by omega) = w[m]'(by omega) := by
        have hidx := (List.palindrome_extract_iff hm).mp hwp i le_rfl (by omega)
        rw [show i + (m + 1) - 1 - i = m by omega,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hidx
        exact Option.some.inj hidx
      have hu_eq : u[i]'(by omega) = u[m]'(by omega) := by
        have hidx := (List.palindrome_extract_iff (by omega)).mp hup i le_rfl (by omega)
        rw [show i + (m + 1) - 1 - i = m by omega,
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hidx
        exact Option.some.inj hidx
      refine ⟨π, fun k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact hπ k hlt
      · rw [← hu_eq, ← hw_eq]; exact hπ i him
    · -- Palindromically independent at `m`.
      cases m with
      | zero =>
        refine ⟨Equiv.swap (w[0]'(by omega)) (u[0]'(by omega)), fun k hk => ?_⟩
        have hk0 : k = 0 := by omega
        subst hk0
        exact (Equiv.swap_apply_left _ _).symm
      | succ m' =>
        have hne_pair : ∀ (v : List (Fin 3)) (hv : m' + 1 < v.length),
            ¬ (v.extract m' (m' + 2)).Palindrome →
            v[m']'(by omega) ≠ v[m' + 1]'hv := by
          intro v hv hnp heq
          apply hnp
          rw [List.palindrome_extract_iff (by omega)]
          intro j hj1 hj2
          have hj_cases : j = m' ∨ j = m' + 1 := by omega
          rcases hj_cases with hj | hj
          · rw [hj, show m' + (m' + 2) - 1 - m' = m' + 1 by omega,
              List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hv, heq]
          · rw [hj, show m' + (m' + 2) - 1 - (m' + 1) = m' by omega,
              List.getElem?_eq_getElem hv, List.getElem?_eq_getElem (by omega), heq]
        have hnp_w : ¬ (w.extract m' (m' + 2)).Palindrome := fun hp => hdep ⟨m', by omega, hp⟩
        have hnp_u : ¬ (u.extract m' (m' + 2)).Palindrome := fun hp =>
          hnp_w ((hpal m' (m' + 2) (by omega) hm).mpr hp)
        have hw_ne_prev : w[m']'(by omega) ≠ w[m' + 1]'(by omega) :=
          hne_pair w (by omega) hnp_w
        have hu_ne_prev : u[m']'(by omega) ≠ u[m' + 1]'(by omega) :=
          hne_pair u (by omega) hnp_u
        by_cases hconst : ∀ j (hj : j < m' + 1), w[j]'(by omega) = w[m']'(by omega)
        · -- Prefix `0..m'` is constant: swap `π (w[m' + 1])` and `u[m' + 1]`, fixing `u[m']`.
          let a := w[m']'(by omega)
          let b := w[m' + 1]'(by omega)
          let c := u[m' + 1]'(by omega)
          let π' : Equiv.Perm (Fin 3) := π.trans (Equiv.swap (π b) c)
          have hπa_eq : π a = u[m']'(by omega) := (hπ m' (by omega)).symm
          have hπa_ne_πb : π a ≠ π b := fun heq => hw_ne_prev (π.injective heq)
          have hπa_ne_c : π a ≠ c := by rw [hπa_eq]; exact hu_ne_prev
          refine ⟨π', fun k hk => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · have hwk : w[k]'(by omega) = a := hconst k hlt
            rw [hπ k hlt, hwk]
            simp only [π', Equiv.trans_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hπa_ne_πb hπa_ne_c]
          · simp only [π', Equiv.trans_apply, b, c, Equiv.swap_apply_left]
        · -- Prefix `0..m'` contains a distinct symbol; let `j` be the largest index with
          -- `w[j] ≠ w[m']`.
          push Not at hconst
          obtain ⟨j₀, hj₀, hne₀⟩ := hconst
          let S : Finset ℕ := (Finset.range (m' + 1)).filter fun j =>
            ∃ hj : j < w.length, w[j]'hj ≠ w[m']'(by omega)
          have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hj₀, ⟨by omega, hne₀⟩⟩⟩
          let j := S.max' hS_ne
          have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
          obtain ⟨hj_lt, ⟨hj_w, hj_ne⟩⟩ := Finset.mem_filter.mp hj_mem
          rw [Finset.mem_range] at hj_lt
          have hj_lt' : j < m' := by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj_lt) with hlt | heq
            · exact hlt
            · exfalso; apply hj_ne; simp only [heq]
          have hrun : ∀ r (hr1 : j + 1 ≤ r) (hr2 : r < m' + 1),
              w[r]'(by omega) = w[m']'(by omega) := by
            intro r hr1 hr2
            by_contra hne_r
            have hr_mem : r ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hr2, ⟨by omega, hne_r⟩⟩
            have hle : r ≤ j := Finset.le_max' S r hr_mem
            omega
          have hmid_w : (w.extract (j + 1) (m' + 1)).Palindrome := by
            rw [List.palindrome_extract_iff (by omega)]
            intro r hr1 hr2
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
            congr 1
            rw [hrun r hr1 hr2, hrun (j + 1 + (m' + 1) - 1 - r) (by omega) (by omega)]
          have hmid_u : (u.extract (j + 1) (m' + 1)).Palindrome :=
            (hpal (j + 1) (m' + 1) (by omega) (by omega)).mp hmid_w
          have hnp_wj : ¬ (w.extract j (m' + 2)).Palindrome := fun hp =>
            hdep ⟨j, by omega, hp⟩
          have hnp_uj : ¬ (u.extract j (m' + 2)).Palindrome := fun hp =>
            hnp_wj ((hpal j (m' + 2) (by omega) hm).mpr hp)
          have hw_ne_j : w[j]'hj_w ≠ w[m' + 1]'(by omega) := by
            intro heq
            apply hnp_wj
            have := (List.palindrome_extract_sub_one_add_one_iff (l := w) (a := j + 1)
              (b := m' + 1) (by omega) (by omega) (by omega)).mpr ⟨hmid_w, by
                rw [show j + 1 - 1 = j by omega, List.getElem?_eq_getElem hj_w,
                  List.getElem?_eq_getElem (by omega), heq]⟩
            simpa only [show j + 1 - 1 = j by omega] using this
          have hu_ne_j : u[j]'(by omega) ≠ u[m' + 1]'(by omega) := by
            intro heq
            apply hnp_uj
            have := (List.palindrome_extract_sub_one_add_one_iff (l := u) (a := j + 1)
              (b := m' + 1) (by omega) (by omega) (by omega)).mpr ⟨hmid_u, by
                rw [show j + 1 - 1 = j by omega, List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (by omega), heq]⟩
            simpa only [show j + 1 - 1 = j by omega] using this
          have hfin3 : ∀ x y z₁ z₂ : Fin 3,
              x ≠ y → z₁ ≠ x → z₁ ≠ y → z₂ ≠ x → z₂ ≠ y → z₁ = z₂ := by
            intro x y z₁ z₂ hxy hz1x hz1y hz2x hz2y
            apply Fin.ext
            have h1 : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
            have h2 : z₁.1 ≠ x.1 := fun h => hz1x (Fin.ext h)
            have h3 : z₁.1 ≠ y.1 := fun h => hz1y (Fin.ext h)
            have h4 : z₂.1 ≠ x.1 := fun h => hz2x (Fin.ext h)
            have h5 : z₂.1 ≠ y.1 := fun h => hz2y (Fin.ext h)
            omega
          have hu_eq : u[m' + 1]'(by omega) = π (w[m' + 1]'(by omega)) := by
            apply hfin3 (π (w[j]'hj_w)) (π (w[m']'(by omega)))
            · exact fun heq => hj_ne (π.injective heq)
            · rw [← hπ j hj_lt]; exact hu_ne_j.symm
            · rw [← hπ m' (by omega)]; exact hu_ne_prev.symm
            · exact fun heq => hw_ne_j (π.injective heq.symm)
            · exact fun heq => hw_ne_prev (π.injective heq.symm)
          refine ⟨π, fun k hk => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
          · exact hπ k hlt
          · exact hu_eq

/-- Explicit lower bound `3^n ≤ 6 * ρ_n` for all `n : ℕ` (`main.tex:268-271`). -/
theorem manacherCount_lower_bound (n : ℕ) : 3 ^ n ≤ 6 * manacherCount n := by
  classical
  let toMan : (Fin n → Fin 3) → ValidManacherArray n := fun f =>
    ⟨manacherArray (List.ofFn f), by
      obtain ⟨u, hu⟩ := exists_fin_sameManacher (List.ofFn f)
      have hlen : (List.ofFn f).length = n := List.length_ofFn
      refine ⟨u.map (Fin.cast hlen), by rw [List.length_map, ← hu.length_eq, hlen], ?_⟩
      have hsame : SameManacher (u.map (Fin.cast hlen)) u := by
        rw [sameManacher_iff_palindrome_extract]
        refine ⟨List.length_map _, fun a b hab hb => ?_⟩
        rw [List.length_map] at hb
        rw [List.palindrome_extract_iff (by rw [List.length_map]; exact hb),
          List.palindrome_extract_iff hb]
        refine forall_congr' fun i => imp_congr_right fun hai => imp_congr_right fun hib => ?_
        rw [List.getElem?_eq_getElem (by rw [List.length_map]; omega),
          List.getElem?_eq_getElem (by rw [List.length_map]; omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
          List.getElem_map, List.getElem_map, Option.some.injEq, Option.some.injEq]
        exact ⟨fun heq => Fin.cast_injective hlen heq, fun heq => congrArg (Fin.cast hlen) heq⟩
      exact hsame.manacherArray_eq.trans hu.manacherArray_eq.symm⟩
  have hrep : ∀ f : Fin n → Fin 3, ∃ g : Fin n → Fin 3, toMan g = toMan f := fun f => ⟨f, rfl⟩
  let rep : (v : ValidManacherArray n) → (∃ g, toMan g = v) → (Fin n → Fin 3) :=
    fun _ h => h.choose
  have hperm : ∀ f : Fin n → Fin 3,
      ∃ π : Equiv.Perm (Fin 3), List.ofFn f = (List.ofFn (rep (toMan f) (hrep f))).map π := by
    intro f
    apply ternary_sameManacher_exists_perm
    refine SameManacher.mk (by simp only [List.length_ofFn]) ?_
    exact congrArg ValidManacherArray.entries (hrep f).choose_spec
  let embed : (Fin n → Fin 3) → ValidManacherArray n × Equiv.Perm (Fin 3) :=
    fun f => (toMan f, (hperm f).choose)
  have hinj : Function.Injective embed := by
    intro f₁ f₂ heq
    have hman : toMan f₁ = toMan f₂ := congrArg Prod.fst heq
    have hπ : (hperm f₁).choose = (hperm f₂).choose := congrArg Prod.snd heq
    have hrep_eq : rep (toMan f₁) (hrep f₁) = rep (toMan f₂) (hrep f₂) := by
      simp only [rep, hman]
    have hlist : List.ofFn f₁ = List.ofFn f₂ := by
      have hl₁ := (hperm f₁).choose_spec
      have hl₂ := (hperm f₂).choose_spec
      calc List.ofFn f₁ = (List.ofFn (rep (toMan f₁) (hrep f₁))).map (hperm f₁).choose := hl₁
        _ = (List.ofFn (rep (toMan f₂) (hrep f₂))).map (hperm f₂).choose := by
            rw [hπ, hrep_eq]
        _ = List.ofFn f₂ := hl₂.symm
    exact List.ofFn_injective hlist
  have hcard := Fintype.card_le_of_injective embed hinj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_fin] at hcard
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hfac] at hcard
  unfold manacherCount
  omega

/-- **Lemma (Section 3)** (`main.tex:268-270`): `ρ_n = Ω(3^n)` as `n → ∞`, formalized as
`(fun n => (3 : ℝ) ^ n) =O[atTop] (fun n => (manacherCount n : ℝ))`. -/
theorem manacherCount_isOmega_three_pow :
    (fun n : ℕ => (3 : ℝ) ^ n) =O[atTop] (fun n : ℕ => (manacherCount n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨6, Filter.Eventually.of_forall fun n => ?_⟩
  have hle : ((3 ^ n : ℕ) : ℝ) ≤ ((6 * manacherCount n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (manacherCount_lower_bound n)
  push_cast at hle
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-! ### Lemma `l:compact-man`: Compact Manacher Representation -/

/-- Starting index `a < i` of the longest palindromic suffix `w.extract a i` of the prefix
`w.take i` (for `1 ≤ i ≤ w.length`; returns `0` for `i = 0`). -/
def maxPalSuffixStart {α : Type*} [DecidableEq α] (w : List α) (i : ℕ) : ℕ :=
  ((List.range i).find? fun a => decide (w.extract a i).Palindrome).getD (i - 1)

private theorem maxPalSuffixStart_spec {α : Type*} [DecidableEq α] {w : List α} {i : ℕ}
    (hi1 : 1 ≤ i) (hiw : i ≤ w.length) :
    maxPalSuffixStart w i < i ∧
    (w.extract (maxPalSuffixStart w i) i).Palindrome ∧
    ∀ a < maxPalSuffixStart w i, ¬ (w.extract a i).Palindrome := by
  have hex : ∃ a ∈ List.range i, decide (w.extract a i).Palindrome = true := by
    refine ⟨i - 1, List.mem_range.mpr (by omega), decide_eq_true ?_⟩
    rw [List.palindrome_extract_iff hiw]
    intro j hj1 hj2
    have : j = i - 1 := by omega
    subst this
    congr 1; omega
  obtain ⟨a, ha_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hval : maxPalSuffixStart w i = a := by
    simp only [maxPalSuffixStart, ha_find, Option.getD_some]
  rw [hval]
  have ha_mem := List.mem_of_find?_eq_some ha_find
  have ha_lt : a < i := List.mem_range.mp ha_mem
  have ha_pal : (w.extract a i).Palindrome :=
    of_decide_eq_true (List.find?_some (p := fun x => decide (w.extract x i).Palindrome) ha_find)
  refine ⟨ha_lt, ha_pal, fun b hb hbp => ?_⟩
  have hfalse : (!decide (w.extract b i).Palindrome) = true := by
    have hfind_idx := List.find?_eq_some_iff_getElem.mp ha_find
    obtain ⟨_, k, hk_lt, hk_eq, hprev⟩ := hfind_idx
    simp only [List.getElem_range] at hk_eq
    have hb_lt : b < (List.range i).length := by rw [List.length_range]; omega
    have := hprev b (by omega)
    simpa only [List.getElem_range] using this
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hfalse
  exact hfalse hbp

private theorem maxPalSuffixStart_take {α : Type*} [DecidableEq α] {w : List α} {m i : ℕ}
    (him : i ≤ m) :
    maxPalSuffixStart (w.take m) i = maxPalSuffixStart w i := by
  unfold maxPalSuffixStart
  congr 1
  apply List.find?_congr
  intro a _
  have hext : (w.take m).extract a i = w.extract a i := by
    simp only [List.extract_eq_take_drop, List.drop_take, List.take_take]
    congr 1; omega
  rw [hext]

/-- Twice the 1-indexed center `2 * c_i` of the maximal palindromic suffix of `w.take i`
(`main.tex:490, 559`). For `1 ≤ i ≤ w.length`, `i + 1 ≤ maxPalSuffixCenter w i ≤ 2 * i`, and in
CslibFrontier center coordinates the center is `maxPalSuffixCenter w i - 1`. -/
def maxPalSuffixCenter {α : Type*} [DecidableEq α] (w : List α) (i : ℕ) : ℕ :=
  maxPalSuffixStart w i + i + 1

theorem maxPalSuffixCenter_bounds {α : Type*} [DecidableEq α] {w : List α} {i : ℕ}
    (hi1 : 1 ≤ i) (hiw : i ≤ w.length) :
    i + 1 ≤ maxPalSuffixCenter w i ∧ maxPalSuffixCenter w i ≤ 2 * i := by
  have hspec := maxPalSuffixStart_spec hi1 hiw
  simp only [maxPalSuffixCenter]
  omega

/-- Monotonicity of maximal palindromic suffix centers (`main.tex:500-501`): `c_i ≤ c_{i+1}`. -/
theorem maxPalSuffixCenter_mono {α : Type*} [DecidableEq α] {w : List α} {i : ℕ}
    (hi1 : 1 ≤ i) (hiw : i + 1 ≤ w.length) :
    maxPalSuffixCenter w i ≤ maxPalSuffixCenter w (i + 1) := by
  have h1 := maxPalSuffixStart_spec (w := w) hi1 (by omega)
  have h2 := maxPalSuffixStart_spec (w := w) (by omega) hiw
  simp only [maxPalSuffixCenter]
  by_contra hlt
  have hstep : maxPalSuffixStart w (i + 1) + 1 < maxPalSuffixStart w i := by omega
  have hsub_pal : (w.extract (maxPalSuffixStart w (i + 1) + 1) i).Palindrome := by
    have := (List.palindrome_extract_sub_one_add_one_iff (l := w)
      (a := maxPalSuffixStart w (i + 1) + 1) (b := i) (by omega) (by omega) (by omega)).mp
      (by simpa only [Nat.add_sub_cancel] using h2.2.1)
    exact this.1
  exact h1.2.2 (maxPalSuffixStart w (i + 1) + 1) hstep hsub_pal

/-- Validity predicate for the compact Manacher difference array `B = (b_1, …, b_n)`
(`l:compact-man`, `lem:compact-is-counter`, `main.tex:492, 559-569`): its prefix sums
`P_i = ∑_{j ≤ i} b_j` satisfy `i + 1 ≤ P_i ≤ 2 * i` (in 1-indexed notation; `i + 2 ≤ P_i ≤ 2*(i+1)`
in 0-indexed notation). Non-negativity of `b : List ℕ` automatically enforces monotonicity of the
prefix sums and `b_0 = 2`. -/
def IsCompactManacherRep (b : List ℕ) : Prop :=
  ∀ i < b.length, i + 2 ≤ (b.take (i + 1)).sum ∧ (b.take (i + 1)).sum ≤ 2 * (i + 1)

theorem isCompactManacherRep_iff (b : List ℕ) :
    IsCompactManacherRep b ↔
      ∀ i < b.length, i + 2 ≤ (b.take (i + 1)).sum ∧ (b.take (i + 1)).sum ≤ 2 * (i + 1) := Iff.rfl

/-- A compact Manacher representation of length `n` (`l:compact-man`, `lem:compact-is-counter`). -/
@[ext]
structure CompactManacherRep (n : ℕ) where
  /-- The non-negative difference array `B = (b_1, …, b_n)`. -/
  diffs : List ℕ
  /-- Length equals `n`. -/
  length_eq : diffs.length = n
  /-- Prefix-sum bounds hold. -/
  valid : IsCompactManacherRep diffs
  deriving DecidableEq

private theorem sum_take_succ_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    ((List.ofFn f).take (i + 1)).sum =
      if _ : i = 0 then f ⟨0, by omega⟩
      else ((List.ofFn f).take i).sum + f ⟨i, hi⟩ := by
  rw [List.take_succ_eq_append_getElem (by rw [List.length_ofFn]; exact hi),
    List.sum_append, List.sum_singleton, List.getElem_ofFn]
  split_ifs with h0
  · subst h0; simp only [List.take_zero, List.sum_nil, zero_add]
  · rfl

/-- Construct the compact Manacher representation of a string `w : List α` (`main.tex:490-498`):
`b_0 = 2 * c_1 = 2`, and `b_i = 2 * (c_{i+1} - c_i)` for `i ≥ 1`. -/
def compactManacherRepOfString {α : Type*} [DecidableEq α] (w : List α) :
    CompactManacherRep w.length where
  diffs := List.ofFn fun i : Fin w.length =>
    if i.1 = 0 then maxPalSuffixCenter w 1
    else maxPalSuffixCenter w (i.1 + 1) - maxPalSuffixCenter w i.1
  length_eq := List.length_ofFn
  valid := by
    have hsum : ∀ i (hi : i < w.length),
        ((List.ofFn fun j : Fin w.length =>
          if j.1 = 0 then maxPalSuffixCenter w 1
          else maxPalSuffixCenter w (j.1 + 1) - maxPalSuffixCenter w j.1).take (i + 1)).sum =
        maxPalSuffixCenter w (i + 1) := by
      intro i
      induction i with
      | zero =>
        intro hi
        rw [sum_take_succ_ofFn _ 0 hi]
        simp only [↓reduceDIte, ↓reduceIte]
      | succ i ih =>
        intro hi
        rw [sum_take_succ_ofFn _ (i + 1) hi]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte]
        rw [ih (by omega)]
        have hmono := maxPalSuffixCenter_mono (w := w) (i := i + 1) (by omega) hi
        omega
    intro i hi
    rw [List.length_ofFn] at hi
    rw [hsum i hi]
    have hb := maxPalSuffixCenter_bounds (w := w) (i := i + 1) (by omega) (by omega)
    omega

/-- Unary encoding of a list of non-negative integers separated by single `false` bits
(`main.tex:481-482, 506`). -/
def encodeCompactBits : List ℕ → List Bool
  | [] => []
  | [b] => List.replicate b true
  | b :: b' :: bs => List.replicate b true ++ false :: encodeCompactBits (b' :: bs)

/-- Decode a `false`-separated unary bitstring back to its list of non-negative integers. -/
def decodeCompactBitsAux (acc : ℕ) : List Bool → List ℕ
  | [] => [acc]
  | true :: bs => decodeCompactBitsAux (acc + 1) bs
  | false :: bs => acc :: decodeCompactBitsAux 0 bs

/-- Decode a compact Manacher bitstring back into the difference array `B`. -/
def decodeCompactBits : List Bool → List ℕ
  | [] => []
  | b :: bs => decodeCompactBitsAux 0 (b :: bs)

private theorem length_encodeCompactBits : ∀ (l : List ℕ),
    l ≠ [] → (encodeCompactBits l).length = l.sum + l.length - 1
  | [], h => (h rfl).elim
  | [b], _ => by simp only [encodeCompactBits, List.length_replicate, List.sum_singleton,
      List.length_singleton]; omega
  | b :: b' :: bs, _ => by
    have ih := length_encodeCompactBits (b' :: bs) (List.cons_ne_nil _ _)
    simp only [encodeCompactBits, List.length_append, List.length_replicate, List.length_cons,
      List.sum_cons] at ih ⊢
    omega

private theorem decodeCompactBitsAux_replicate_true (k acc : ℕ) (rest : List Bool) :
    decodeCompactBitsAux acc (List.replicate k true ++ rest) =
      decodeCompactBitsAux (acc + k) rest := by
  induction k generalizing acc with
  | zero => simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, decodeCompactBitsAux]
    rw [ih (acc + 1)]
    congr 1; omega

private theorem decodeCompactBitsAux_encodeCompactBits :
    ∀ (l : List ℕ), l ≠ [] → decodeCompactBitsAux 0 (encodeCompactBits l) = l
  | [], h => (h rfl).elim
  | [b], _ => by
    have := decodeCompactBitsAux_replicate_true b 0 []
    simpa only [encodeCompactBits, List.append_nil, decodeCompactBitsAux, zero_add] using this
  | b :: b' :: bs, _ => by
    simp only [encodeCompactBits]
    rw [decodeCompactBitsAux_replicate_true b 0 (false :: encodeCompactBits (b' :: bs)),
      zero_add, decodeCompactBitsAux,
      decodeCompactBitsAux_encodeCompactBits (b' :: bs) (List.cons_ne_nil _ _)]

/-- Space bound (`main.tex:481-482, 506`): for `n ≥ 1`, the unary bit encoding of any
`CompactManacherRep n` uses at most `3 * n - 1` bits (and `0` bits for `n = 0`). -/
theorem encodeCompactBits_length_le {n : ℕ} (r : CompactManacherRep n) :
    (encodeCompactBits r.diffs).length ≤ 3 * n - 1 := by
  cases n with
  | zero =>
    have hnil : r.diffs = [] := List.eq_nil_of_length_eq_zero r.length_eq
    simp only [hnil, encodeCompactBits, List.length_nil, Nat.zero_le]
  | succ m =>
    have hne : r.diffs ≠ [] := by
      intro h; have := r.length_eq; rw [h, List.length_nil] at this; omega
    rw [length_encodeCompactBits r.diffs hne, r.length_eq]
    have hsum_le : r.diffs.sum ≤ 2 * (m + 1) := by
      have hv := (r.valid m (by rw [r.length_eq]; omega)).2
      rwa [show r.diffs.take (m + 1) = r.diffs from
        List.take_of_length_le (by rw [r.length_eq])] at hv
    omega

/-- Lossless bit decoding: `decodeCompactBits (encodeCompactBits r.diffs) = r.diffs` for every
compact Manacher representation `r : CompactManacherRep n`. -/
theorem decodeCompactBits_encodeCompactBits {n : ℕ} (r : CompactManacherRep n) :
    decodeCompactBits (encodeCompactBits r.diffs) = r.diffs := by
  cases hl : r.diffs with
  | nil => rfl
  | cons b bs =>
    have hb2 : b = 2 := by
      have hv := r.valid 0 (by rw [hl, List.length_cons]; omega)
      simp only [hl, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
        Nat.add_zero] at hv
      omega
    have hne_bits : encodeCompactBits (b :: bs) ≠ [] := by
      cases bs with
      | nil =>
        simp only [encodeCompactBits, hb2, List.replicate_succ, ne_eq, reduceCtorEq,
          not_false_eq_true]
      | cons b' bs' =>
        simp only [encodeCompactBits, hb2, List.replicate_succ, List.cons_append, ne_eq,
          reduceCtorEq, not_false_eq_true]
    cases hbits : encodeCompactBits (b :: bs) with
    | nil => exact (hne_bits hbits).elim
    | cons bit rest =>
      simp only [decodeCompactBits, ← hbits]
      exact decodeCompactBitsAux_encodeCompactBits (b :: bs) (List.cons_ne_nil _ _)

/-! ### Reconstruction of the Manacher Array from Compact Representation -/

/-- One inductive step of Manacher-array reconstruction (`main.tex:520-545`): given the radii
`prev` of the length-`m` prefix and the CslibFrontier center `C` (`m + 1 ≤ C ≤ 2 * m + 1`) of the
longest palindromic suffix of the length-`(m + 1)` prefix, returns the radii of the length-`(m + 1)`
prefix. -/
def reconstructRadiiStep (m : ℕ) (prev : ℕ → ℕ) (C : ℕ) (c : ℕ) : ℕ :=
  if c = 0 ∨ 2 * m + 1 < c then 0
  else if c < C then prev c
  else if c = C then m + 1 - (C + 1) / 2
  else min (m + 1 - (c + 1) / 2) (prev (2 * C - c))

/-- Fold `reconstructRadiiStep` across the difference array `B` to recover `radius w c`. -/
def reconstructRadiiAux (m accSum : ℕ) (prev : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [] => prev
  | d :: ds =>
    let s := accSum + d
    reconstructRadiiAux (m + 1) s (reconstructRadiiStep m prev (s - 1)) ds

/-- Reconstruct the palindromic radius at center `c` from the compact difference array `B`. -/
def reconstructRadius (diffs : List ℕ) (c : ℕ) : ℕ :=
  reconstructRadiiAux 0 0 (fun _ => 0) diffs c

/-- Reconstruct the `(2 * n - 1)`-entry Manacher array from the compact difference array `B`. -/
def reconstructManacherArray (diffs : List ℕ) : List ℕ :=
  List.ofFn (n := 2 * diffs.length - 1) fun i => reconstructRadius diffs (i.1 + 1)

/-- Reconstruct the Manacher array directly from its `≤ 3n - 1`-bit unary encoding. -/
def reconstructManacherFromBits (bits : List Bool) : List ℕ :=
  reconstructManacherArray (decodeCompactBits bits)

private theorem reconstructRadiiAux_append (m accSum : ℕ) (prev : ℕ → ℕ) (ds₁ ds₂ : List ℕ) :
    reconstructRadiiAux m accSum prev (ds₁ ++ ds₂) =
      reconstructRadiiAux (m + ds₁.length) (accSum + ds₁.sum)
        (reconstructRadiiAux m accSum prev ds₁) ds₂ := by
  induction ds₁ generalizing m accSum prev with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero, List.sum_nil,
      reconstructRadiiAux]
  | cons d ds₁ ih =>
    simp only [List.cons_append, reconstructRadiiAux, List.length_cons, List.sum_cons]
    rw [ih (m + 1) (accSum + d)]
    congr 1 <;> omega

private theorem radius_take_succ_eq_step {α : Type*} [DecidableEq α] {w : List α} {m : ℕ}
    (hm : m + 1 ≤ w.length) (c : ℕ) :
    radius (w.take (m + 1)) c =
      reconstructRadiiStep m (radius (w.take m)) (maxPalSuffixCenter w (m + 1) - 1) c := by
  set w' := w.take (m + 1)
  set w₀ := w.take m
  have hw'_len : w'.length = m + 1 := List.length_take_of_le hm
  have hw₀_len : w₀.length = m := List.length_take_of_le (by omega)
  have hspec := maxPalSuffixStart_spec (w := w) (i := m + 1) (by omega) hm
  set a := maxPalSuffixStart w (m + 1)
  set C := maxPalSuffixCenter w (m + 1) - 1
  have hC_eq : C = a + (m + 1) := by simp only [C, maxPalSuffixCenter, a]; omega
  have hC_bounds : m + 1 ≤ C ∧ C ≤ 2 * m + 1 := by omega
  have hext_w' : ∀ x y, y ≤ m + 1 → w'.extract x y = w.extract x y := by
    intro x y hy
    simp only [w', List.extract_eq_take_drop, List.drop_take, List.take_take]
    congr 1; omega
  have hext_w₀ : ∀ x y, y ≤ m → w₀.extract x y = w.extract x y := by
    intro x y hy
    simp only [w₀, List.extract_eq_take_drop, List.drop_take, List.take_take]
    congr 1; omega
  -- Helper: for `1 ≤ c' < C`, no palindrome at `c'` in `w'` reaches `m + 1`, so radii agree.
  have hlt_eq : ∀ c', c' < C → radius w' c' = radius w₀ c' := by
    intro c' hc'
    apply le_antisymm
    · have hc'n : c' ≤ 2 * w'.length := by rw [hw'_len]; omega
      have hpr := (isPalRadius_iff_le_radius (w := w') hc'n).mpr le_rfl
      have hnot_reach : (c' + 1) / 2 + radius w' c' ≠ m + 1 := by
        intro hreach
        have hstart_lt : c' / 2 - radius w' c' < a := by
          have := hpr.1; omega
        have hpal_w : (w.extract (c' / 2 - radius w' c') (m + 1)).Palindrome := by
          rw [← hext_w' _ _ le_rfl, ← hreach]
          exact hpr.2.2
        exact hspec.2.2 (c' / 2 - radius w' c') hstart_lt hpal_w
      have hle_m : (c' + 1) / 2 + radius w' c' ≤ m := by
        have := hpr.2.1; rw [hw'_len] at this; omega
      by_cases hc'0 : c' ≤ 2 * w₀.length
      · refine (isPalRadius_iff_le_radius (w := w₀) hc'0).mp
          ⟨hpr.1, by rw [hw₀_len]; exact hle_m, ?_⟩
        rw [hext_w₀ _ _ hle_m, ← hext_w' _ _ (by omega)]
        exact hpr.2.2
      · rw [hw₀_len] at hc'0; omega
    · by_cases hc'0 : c' ≤ 2 * w₀.length
      · have hpr := (isPalRadius_iff_le_radius (w := w₀) hc'0).mpr le_rfl
        have hle_m : (c' + 1) / 2 + radius w₀ c' ≤ m := by rw [← hw₀_len]; exact hpr.2.1
        refine (isPalRadius_iff_le_radius (w := w') (by rw [hw'_len]; omega)).mp
          ⟨hpr.1, by rw [hw'_len]; omega, ?_⟩
        rw [hext_w' _ _ (by omega), ← hext_w₀ _ _ hle_m]
        exact hpr.2.2
      · rw [radius_eq_zero_of_length_lt (by omega)]
        exact Nat.zero_le _
  -- Helper: at `C`, `radius w' C = m + 1 - (C + 1) / 2`.
  have hC_rad : radius w' C = m + 1 - (C + 1) / 2 := by
    apply le_antisymm
    · have := add_radius_le_length w' (c := C) (by rw [hw'_len]; omega)
      rw [hw'_len] at this; omega
    · refine (isPalRadius_iff_le_radius (w := w') (by rw [hw'_len]; omega)).mp
        ⟨by omega, by rw [hw'_len]; omega, ?_⟩
      rw [hext_w' _ _ (by omega)]
      have hl : C / 2 - (m + 1 - (C + 1) / 2) = a := by omega
      have hr : (C + 1) / 2 + (m + 1 - (C + 1) / 2) = m + 1 := by omega
      rw [hl, hr]
      exact hspec.2.1
  unfold reconstructRadiiStep
  split_ifs with h_out h_lt h_eq
  · rcases h_out with rfl | hgt
    · exact radius_zero_eq_zero w'
    · by_cases h2 : c = 2 * w'.length
      · rw [h2]; exact radius_two_mul_length_eq_zero w'
      · exact radius_eq_zero_of_length_lt (by rw [hw'_len]; omega)
  · exact hlt_eq c h_lt
  · subst h_eq; exact hC_rad
  · -- Case `C < c ≤ 2 * m + 1`: apply CslibFrontier's `min_radius_mirror`.
    have hc_gt : C < c := by omega
    have hc_le : c ≤ 2 * m + 1 := by omega
    have hmir := min_radius_mirror (w := w') (C := C) (c := c) (R := m + 1)
      (by omega) (by rw [hC_rad]; omega) (by rw [hw'_len])
    have hrad_le : radius w' c ≤ m + 1 - (c + 1) / 2 := by
      have := add_radius_le_length w' (c := c) (by rw [hw'_len]; omega)
      rw [hw'_len] at this; omega
    rw [Nat.min_eq_left hrad_le] at hmir
    rw [hmir, Nat.min_comm, hlt_eq (2 * C - c) (by omega)]

private theorem compactManacherRepOfString_take {α : Type*} [DecidableEq α] {w : List α} {m : ℕ}
    (hm : m + 1 ≤ w.length) :
    (compactManacherRepOfString (w.take (m + 1))).diffs =
      (compactManacherRepOfString (w.take m)).diffs ++
        [if m = 0 then maxPalSuffixCenter w 1
         else maxPalSuffixCenter w (m + 1) - maxPalSuffixCenter w m] := by
  have hlen1 : (w.take (m + 1)).length = m + 1 := List.length_take_of_le hm
  have hlen0 : (w.take m).length = m := List.length_take_of_le (by omega)
  apply List.ext_getElem
  · simp only [compactManacherRepOfString, List.length_ofFn, List.length_append,
      List.length_singleton, hlen1, hlen0]
  · intro i hi1 hi2
    simp only [compactManacherRepOfString, List.length_ofFn, hlen1] at hi1
    simp only [compactManacherRepOfString]
    rw [List.getElem_ofFn, List.getElem_append]
    by_cases hlt : i < m
    · have hlt' : i < (List.ofFn fun i : Fin (w.take m).length =>
          if i.1 = 0 then maxPalSuffixCenter (w.take m) 1
          else maxPalSuffixCenter (w.take m) (i.1 + 1) -
            maxPalSuffixCenter (w.take m) i.1).length := by
        rw [List.length_ofFn, hlen0]; exact hlt
      simp only [hlt', ↓reduceDIte, List.getElem_ofFn]
      split_ifs with hi0
      · simp only [maxPalSuffixCenter, maxPalSuffixStart_take (by omega : 1 ≤ m + 1),
          maxPalSuffixStart_take (by omega : 1 ≤ m)]
      · simp only [maxPalSuffixCenter, maxPalSuffixStart_take (by omega : i + 1 ≤ m + 1),
          maxPalSuffixStart_take (by omega : i ≤ m + 1),
          maxPalSuffixStart_take (by omega : i + 1 ≤ m),
          maxPalSuffixStart_take (by omega : i ≤ m)]
    · have hge' : ¬ i < (List.ofFn fun i : Fin (w.take m).length =>
          if i.1 = 0 then maxPalSuffixCenter (w.take m) 1
          else maxPalSuffixCenter (w.take m) (i.1 + 1) -
            maxPalSuffixCenter (w.take m) i.1).length := by
        rw [List.length_ofFn, hlen0]; exact hlt
      simp only [hge', ↓reduceDIte]
      have him : i = m := by omega
      subst him
      have hsub0 : i - (List.ofFn fun j : Fin (w.take i).length =>
          if j.1 = 0 then maxPalSuffixCenter (w.take i) 1
          else maxPalSuffixCenter (w.take i) (j.1 + 1) -
            maxPalSuffixCenter (w.take i) j.1).length = 0 := by
        rw [List.length_ofFn, hlen0]; omega
      simp only [hsub0, List.getElem_cons_zero]
      split_ifs with hi0
      · simp only [maxPalSuffixCenter, maxPalSuffixStart_take (by omega : 1 ≤ i + 1)]
      · simp only [maxPalSuffixCenter, maxPalSuffixStart_take (by omega : i + 1 ≤ i + 1),
          maxPalSuffixStart_take (by omega : i ≤ i + 1)]

private theorem compactManacherRepOfString_sum {α : Type*} [DecidableEq α] (w : List α)
    (hw : 1 ≤ w.length) :
    (compactManacherRepOfString w).diffs.sum = maxPalSuffixCenter w w.length := by
  have hsum : ∀ i (hi : i < w.length),
      ((compactManacherRepOfString w).diffs.take (i + 1)).sum = maxPalSuffixCenter w (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp only [compactManacherRepOfString]
      rw [sum_take_succ_ofFn _ 0 hi]
      simp only [↓reduceDIte, ↓reduceIte]
    | succ i ih =>
      intro hi
      simp only [compactManacherRepOfString] at ih ⊢
      rw [sum_take_succ_ofFn _ (i + 1) hi]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte]
      rw [ih (by omega)]
      have hmono := maxPalSuffixCenter_mono (w := w) (i := i + 1) (by omega) hi
      omega
  have h := hsum (w.length - 1) (by omega)
  rwa [show w.length - 1 + 1 = w.length by omega,
    List.take_of_length_le (by rw [(compactManacherRepOfString w).length_eq])] at h

/-- Exact reconstruction of all palindromic radii `radius w c` from
`compactManacherRepOfString w`. -/
theorem reconstructRadius_compactManacherRepOfString {α : Type*} [DecidableEq α]
    (w : List α) (c : ℕ) :
    reconstructRadius (compactManacherRepOfString w).diffs c = radius w c := by
  suffices hpref : ∀ m ≤ w.length,
      reconstructRadius (compactManacherRepOfString (w.take m)).diffs = radius (w.take m) by
    have h := congrFun (hpref w.length le_rfl) c
    rwa [List.take_length] at h
  intro m
  induction m with
  | zero =>
    intro _
    funext c'
    have hnil : (compactManacherRepOfString (w.take 0)).diffs = [] :=
      List.eq_nil_of_length_eq_zero (by rw [(compactManacherRepOfString _).length_eq]; simp)
    rw [reconstructRadius, hnil]
    simp only [reconstructRadiiAux, List.take_zero]
    by_cases hc0 : c' = 0
    · subst hc0; exact (radius_zero_eq_zero []).symm
    · exact (radius_eq_zero_of_length_lt (by simp only [List.length_nil]; omega)).symm
  | succ m ih =>
    intro hm
    have hstep := ih (by omega)
    rw [compactManacherRepOfString_take hm]
    unfold reconstructRadius
    rw [reconstructRadiiAux_append]
    have hlen_d : (compactManacherRepOfString (w.take m)).diffs.length = m := by
      rw [(compactManacherRepOfString _).length_eq, List.length_take_of_le (by omega)]
    rw [hlen_d, Nat.zero_add, Nat.zero_add]
    have hprev : reconstructRadiiAux 0 0 (fun _ => 0)
        (compactManacherRepOfString (w.take m)).diffs = radius (w.take m) := hstep
    rw [hprev]
    have hsum_step : (compactManacherRepOfString (w.take m)).diffs.sum +
        (if m = 0 then maxPalSuffixCenter w 1
         else maxPalSuffixCenter w (m + 1) - maxPalSuffixCenter w m) =
        maxPalSuffixCenter w (m + 1) := by
      by_cases hm0 : m = 0
      · subst hm0
        have hnil : (compactManacherRepOfString (w.take 0)).diffs = [] :=
          List.eq_nil_of_length_eq_zero (by rw [(compactManacherRepOfString _).length_eq]; simp)
        simp only [hnil, List.sum_nil, zero_add, ↓reduceIte]
      · simp only [hm0, ↓reduceIte]
        have hwm : (w.take m).length = m := List.length_take_of_le (by omega)
        have hsum_m := compactManacherRepOfString_sum (w.take m) (by omega)
        conv_rhs at hsum_m => rw [hwm]
        have htake_eq : maxPalSuffixCenter (w.take m) m = maxPalSuffixCenter w m := by
          simp only [maxPalSuffixCenter, maxPalSuffixStart_take le_rfl]
        rw [hsum_m, htake_eq]
        have hmono := maxPalSuffixCenter_mono (w := w) (i := m) (by omega) hm
        omega
    simp only [reconstructRadiiAux, hsum_step]
    funext c'
    exact (radius_take_succ_eq_step hm c').symm

/-- **Lemma `l:compact-man` (Compact Manacher Array)** (`main.tex:466-468`):
The Manacher array `manacherArray w` of any string `w` of length `n` can be encoded as a binary
string of length at most `3 * n - 1` bits (hence `O(n)` bits) from which `manacherArray w` is
losslessly reconstructed. -/
theorem compact_manacher_representation {α : Type*} [DecidableEq α] (w : List α) :
    let bits := encodeCompactBits (compactManacherRepOfString w).diffs
    bits.length ≤ 3 * w.length - 1 ∧
      reconstructManacherFromBits bits = manacherArray w := by
  dsimp only
  refine ⟨encodeCompactBits_length_le (compactManacherRepOfString w), ?_⟩
  unfold reconstructManacherFromBits
  rw [decodeCompactBits_encodeCompactBits]
  unfold reconstructManacherArray
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_manacherArray, (compactManacherRepOfString w).length_eq]
  · intro i hi1 hi2
    rw [List.getElem_ofFn, getElem_manacherArray]
    exact reconstructRadius_compactManacherRepOfString w (i + 1)

/-! ### Lemma `lem:compact-is-counter`: Equivalence with Counter Arrays -/

/-- Prefix-sums of a list of natural numbers: `(prefixSums b)[i] = (b.take (i + 1)).sum`. -/
private def prefixSums (b : List ℕ) : List ℕ :=
  List.ofFn (n := b.length) fun i => (b.take (i.1 + 1)).sum

/-- **Lemma `lem:compact-is-counter`** (`main.tex:554-570`):
Explicit bijection between compact Manacher representations of length `n` and counter arrays of
length `n`. -/
def compactRepEquivCounterArray (n : ℕ) : CompactManacherRep n ≃ CounterArray n where
  toFun r :=
    { entries := List.ofFn (n := n) fun i =>
        (r.diffs.take (i.1 + 1)).sum - (i.1 + 1)
      length_eq := List.length_ofFn
      valid := by
        rw [isCounterArray_iff]
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rw [List.length_ofFn] at hi
          rw [List.getElem_ofFn]
          dsimp only
          have hv := r.valid i (by rw [r.length_eq]; exact hi)
          omega
        · rw [List.length_ofFn] at hi
          rw [List.getElem_ofFn, List.getElem_ofFn]
          dsimp only
          have hv1 := r.valid i (by rw [r.length_eq]; omega)
          have hv2 := r.valid (i + 1) (by rw [r.length_eq]; exact hi)
          have hstep : (r.diffs.take (i + 1 + 1)).sum =
              (r.diffs.take (i + 1)).sum + r.diffs[i + 1]'(by rw [r.length_eq]; exact hi) := by
            rw [List.take_succ_eq_append_getElem (by rw [r.length_eq]; exact hi),
              List.sum_append, List.sum_singleton]
          omega }
  invFun c :=
    { diffs := List.ofFn (n := n) fun i =>
        if _ : i.1 = 0 then c.entries[0]'(by rw [c.length_eq]; omega) + 1
        else (c.entries[i.1]'(by rw [c.length_eq]; exact i.2) + (i.1 + 1)) -
          (c.entries[i.1 - 1]'(by rw [c.length_eq]; omega) + i.1)
      length_eq := List.length_ofFn
      valid := by
        have hcv := (isCounterArray_iff _).mp c.valid
        have hsum : ∀ i (hi : i < n),
            ((List.ofFn (n := n) fun j =>
              if _ : j.1 = 0 then c.entries[0]'(by rw [c.length_eq]; omega) + 1
              else (c.entries[j.1]'(by rw [c.length_eq]; exact j.2) + (j.1 + 1)) -
                (c.entries[j.1 - 1]'(by rw [c.length_eq]; omega) + j.1)).take (i + 1)).sum =
            c.entries[i]'(by rw [c.length_eq]; exact hi) + (i + 1) := by
          intro i
          induction i with
          | zero =>
            intro hi
            rw [sum_take_succ_ofFn _ 0 hi]
            simp only [↓reduceDIte]
          | succ i ih =>
            intro hi
            rw [sum_take_succ_ofFn _ (i + 1) hi]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
            rw [ih (by omega)]
            have hstep := hcv.2 i (by rw [c.length_eq]; exact hi)
            omega
        intro i hi
        rw [List.length_ofFn] at hi
        rw [hsum i hi]
        have hb := hcv.1 i (by rw [c.length_eq]; exact hi)
        omega }
  left_inv r := by
    ext1
    dsimp only
    apply List.ext_getElem
    · simp only [List.length_ofFn, r.length_eq]
    · intro i hi1 hi2
      rw [List.length_ofFn] at hi1
      rw [List.getElem_ofFn]
      dsimp only
      by_cases h0 : i = 0
      · simp only [h0, ↓reduceDIte, List.getElem_ofFn]
        subst h0
        have hv := r.valid 0 hi2
        have htake1 : (r.diffs.take 1).sum = r.diffs[0]'hi2 := by
          rw [List.take_succ_eq_append_getElem hi2, List.take_zero, List.nil_append,
            List.sum_singleton]
        rw [htake1] at hv ⊢
        omega
      · simp only [h0, ↓reduceDIte, List.getElem_ofFn]
        have hv1 := r.valid (i - 1) (by omega)
        have hv2 := r.valid i hi2
        have htake_eq : (r.diffs.take (i + 1)).sum = (r.diffs.take i).sum + r.diffs[i]'hi2 := by
          rw [List.take_succ_eq_append_getElem hi2, List.sum_append, List.sum_singleton]
        have hsub : i - 1 + 1 = i := by omega
        rw [hsub] at hv1 ⊢
        omega
  right_inv c := by
    ext1
    dsimp only
    apply List.ext_getElem
    · simp only [List.length_ofFn, c.length_eq]
    · intro i hi1 hi2
      rw [List.length_ofFn] at hi1
      rw [List.getElem_ofFn]
      dsimp only
      have hcv := (isCounterArray_iff _).mp c.valid
      have hsum : ∀ k (hk : k < n),
          ((List.ofFn (n := n) fun j =>
            if _ : j.1 = 0 then c.entries[0]'(by rw [c.length_eq]; omega) + 1
            else (c.entries[j.1]'(by rw [c.length_eq]; exact j.2) + (j.1 + 1)) -
              (c.entries[j.1 - 1]'(by rw [c.length_eq]; omega) + j.1)).take (k + 1)).sum =
          c.entries[k]'(by rw [c.length_eq]; exact hk) + (k + 1) := by
        intro k
        induction k with
        | zero =>
          intro hk
          rw [sum_take_succ_ofFn _ 0 hk]
          simp only [↓reduceDIte]
        | succ k ih =>
          intro hk
          rw [sum_take_succ_ofFn _ (k + 1) hk]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          rw [ih (by omega)]
          have hstep := hcv.2 k (by rw [c.length_eq]; exact hk)
          omega
      rw [hsum i hi1]
      omega

private theorem compactRepEquivCounterArray_entries_getElem {n : ℕ} (r : CompactManacherRep n)
    {i : ℕ} (hi : i < n) :
    (compactRepEquivCounterArray n r).entries[i]'(by
        rw [(compactRepEquivCounterArray n r).length_eq]; exact hi) =
      (r.diffs.take (i + 1)).sum - (i + 1) := by
  simp only [compactRepEquivCounterArray, Equiv.coe_fn_mk, List.getElem_ofFn]

/-- `CompactManacherRep n` is finite (in bijection with `CounterArray n`). -/
noncomputable instance instFintypeCompactManacherRep (n : ℕ) :
    Fintype (CompactManacherRep n) :=
  Fintype.ofEquiv (CounterArray n) (compactRepEquivCounterArray n).symm

/-! ### Corollary and Theorem `thm:tandem-trees` (`ρ_n ≤ r_{n+1}`) -/

/-- **Corollary** (`main.tex:573-575`): `ρ_n` is at most the number of compact Manacher
representations of length `n`. -/
theorem manacherCount_le_compactRepCount (n : ℕ) :
    manacherCount n ≤ Fintype.card (CompactManacherRep n) := by
  let toRep : ValidManacherArray n → CompactManacherRep n := fun v =>
    let w := v.realizable.choose
    let hw : w.length = n := v.realizable.choose_spec.1
    ⟨(compactManacherRepOfString w).diffs,
      by rw [(compactManacherRepOfString w).length_eq, hw],
      (compactManacherRepOfString w).valid⟩
  have hinj : Function.Injective toRep := by
    intro v₁ v₂ h
    have hdiffs : (compactManacherRepOfString v₁.realizable.choose).diffs =
        (compactManacherRepOfString v₂.realizable.choose).diffs :=
      congrArg CompactManacherRep.diffs h
    have hrec₁ := (compact_manacher_representation v₁.realizable.choose).2
    have hrec₂ := (compact_manacher_representation v₂.realizable.choose).2
    unfold reconstructManacherFromBits at hrec₁ hrec₂
    rw [decodeCompactBits_encodeCompactBits] at hrec₁ hrec₂
    ext1
    rw [← v₁.realizable.choose_spec.2, ← v₂.realizable.choose_spec.2, ← hrec₁, ← hrec₂, hdiffs]
  exact Fintype.card_le_of_injective toRep hinj

/-- **Theorem `thm:tandem-trees`** (`main.tex:275-277`):
For every `n : ℕ`, the number `ρ_n` of distinct Manacher arrays of strings of length `n` satisfies
`ρ_n ≤ r_{n+1}`, where `r_{n+1}` is the number of rooted tandem duplication trees with `n + 1`
leaves. -/
theorem manacherCount_le_rootedDuplicationTreeCount (n : ℕ) :
    manacherCount n ≤ rootedDuplicationTreeCount (n + 1) := by
  calc manacherCount n
      ≤ Fintype.card (CompactManacherRep n) := manacherCount_le_compactRepCount n
    _ = counterArrayCount n := by
        rw [counterArrayCount_eq_card]
        exact Fintype.card_congr (compactRepEquivCounterArray n)
    _ = rootedDuplicationTreeCount (n + 1) :=
        (rootedDuplicationTreeCount_eq_counterArrayCount n).symm

/-! ### Non-Tightness of the Upper Bound (`main.tex:463`): `ρ_3 < r_4` -/

/-- The counter array `[1, 1, 2]` of length `3` is valid, yet does not arise from the compact
Manacher representation of any length-`3` string (`main.tex:463`). -/
theorem exists_unrealizable_counterArray :
    ∃ c : CounterArray 3,
      ∀ {α : Type*} [DecidableEq α] (w : List α) (hw : w.length = 3),
        (compactRepEquivCounterArray 3)
          ⟨(compactManacherRepOfString w).diffs,
            by rw [(compactManacherRepOfString w).length_eq, hw],
            (compactManacherRepOfString w).valid⟩ ≠ c := by
  let c : CounterArray 3 :=
    ⟨[1, 1, 2], rfl, (isCounterArray_iff _).mpr ⟨fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i <;> simp,
      fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        have hi2 : i < 2 := by omega
        interval_cases i <;> simp⟩⟩
  refine ⟨c, fun {α} _ w hw heq => ?_⟩
  let r : CompactManacherRep 3 :=
    ⟨(compactManacherRepOfString w).diffs,
      by rw [(compactManacherRepOfString w).length_eq, hw],
      (compactManacherRepOfString w).valid⟩
  have hent : (compactRepEquivCounterArray 3 r).entries = [1, 1, 2] :=
    congrArg CounterArray.entries heq
  have hsum : ∀ i (hi : i < 3),
      ((compactManacherRepOfString w).diffs.take (i + 1)).sum = maxPalSuffixCenter w (i + 1) := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp only [compactManacherRepOfString]
      rw [sum_take_succ_ofFn _ 0 (by omega)]
      simp only [↓reduceDIte, ↓reduceIte]
    | succ i ih =>
      intro hi
      simp only [compactManacherRepOfString] at ih ⊢
      rw [sum_take_succ_ofFn _ (i + 1) (by omega)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ↓reduceIte]
      rw [ih (by omega)]
      have hmono := maxPalSuffixCenter_mono (w := w) (i := i + 1) (by omega) (by omega)
      omega
  have hget1 : (compactRepEquivCounterArray 3 r).entries[1]'(by
      rw [(compactRepEquivCounterArray 3 r).length_eq]; omega) = 1 := by
    have h := congrArg (fun l : List ℕ => l[1]?) hent
    rw [List.getElem?_eq_getElem (by rw [(compactRepEquivCounterArray 3 r).length_eq]; omega)] at h
    exact Option.some.inj h
  have hget2 : (compactRepEquivCounterArray 3 r).entries[2]'(by
      rw [(compactRepEquivCounterArray 3 r).length_eq]; omega) = 2 := by
    have h := congrArg (fun l : List ℕ => l[2]?) hent
    rw [List.getElem?_eq_getElem (by rw [(compactRepEquivCounterArray 3 r).length_eq]; omega)] at h
    exact Option.some.inj h
  rw [compactRepEquivCounterArray_entries_getElem r (by omega)] at hget1
  rw [compactRepEquivCounterArray_entries_getElem r (by omega)] at hget2
  change ((compactManacherRepOfString w).diffs.take 2).sum - 2 = 1 at hget1
  change ((compactManacherRepOfString w).diffs.take 3).sum - 3 = 2 at hget2
  rw [hsum 1 (by omega)] at hget1
  rw [hsum 2 (by omega)] at hget2
  change maxPalSuffixStart w 2 + 2 + 1 - 2 = 1 at hget1
  change maxPalSuffixStart w 3 + 3 + 1 - 3 = 2 at hget2
  have hs2 : maxPalSuffixStart w 2 = 0 := by omega
  have hs3 : maxPalSuffixStart w 3 = 1 := by omega
  have hsp2 := maxPalSuffixStart_spec (w := w) (i := 2) (by omega) (by omega)
  have hsp3 := maxPalSuffixStart_spec (w := w) (i := 3) (by omega) (by omega)
  rw [hs2] at hsp2
  rw [hs3] at hsp3
  have hw01 : w[0]'(by omega) = w[1]'(by omega) := by
    have hidx := (List.palindrome_extract_iff (by omega)).mp hsp2.2.1 0 le_rfl (by omega)
    rw [show 0 + 2 - 1 - 0 = 1 by omega, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at hidx
    exact Option.some.inj hidx
  have hw12 : w[1]'(by omega) = w[2]'(by omega) := by
    have hidx := (List.palindrome_extract_iff (by omega)).mp hsp3.2.1 1 le_rfl (by omega)
    rw [show 1 + 3 - 1 - 1 = 2 by omega, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at hidx
    exact Option.some.inj hidx
  have hpal03 : (w.extract 0 3).Palindrome := by
    rw [List.palindrome_extract_iff (by omega)]
    intro j hj1 hj2
    interval_cases j
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hw01, hw12]
    · rfl
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), hw01, hw12]
  exact hsp3.2.2 0 (by omega) hpal03

/-- Strictness of Theorem `thm:tandem-trees` (`main.tex:463`): `ρ_3 < r_4` (the counter array
`[1, 1, 2]` has no realizing Manacher array). -/
theorem manacherCount_three_lt_rootedDuplicationTreeCount_four :
    manacherCount 3 < rootedDuplicationTreeCount 4 := by
  rw [rootedDuplicationTreeCount_eq_counterArrayCount 3, counterArrayCount_eq_card]
  unfold manacherCount
  obtain ⟨c_bad, hc_bad⟩ := exists_unrealizable_counterArray
  let toCounter : ValidManacherArray 3 → CounterArray 3 := fun v =>
    compactRepEquivCounterArray 3
      ⟨(compactManacherRepOfString v.realizable.choose).diffs,
        by rw [(compactManacherRepOfString _).length_eq, v.realizable.choose_spec.1],
        (compactManacherRepOfString v.realizable.choose).valid⟩
  have hinj : Function.Injective toCounter := by
    intro v₁ v₂ h
    have hrep := (compactRepEquivCounterArray 3).injective h
    have hdiffs := congrArg CompactManacherRep.diffs hrep
    have hrec₁ := (compact_manacher_representation v₁.realizable.choose).2
    have hrec₂ := (compact_manacher_representation v₂.realizable.choose).2
    unfold reconstructManacherFromBits at hrec₁ hrec₂
    rw [decodeCompactBits_encodeCompactBits] at hrec₁ hrec₂
    ext1
    rw [← v₁.realizable.choose_spec.2, ← v₂.realizable.choose_spec.2, ← hrec₁, ← hrec₂, hdiffs]
  have hnot_surj : ¬ Function.Surjective toCounter := fun hsurj => by
    obtain ⟨v, hv⟩ := hsurj c_bad
    exact hc_bad v.realizable.choose v.realizable.choose_spec.1 hv
  have hle : Fintype.card (ValidManacherArray 3) ≤ Fintype.card (CounterArray 3) :=
    Fintype.card_le_of_injective toCounter hinj
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    exact hnot_surj ((Fintype.bijective_iff_injective_and_card toCounter).mpr ⟨hinj, heq⟩).2

end Papers.arxiv_2507_13671
