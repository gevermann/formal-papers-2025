module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, "Exploring
   Word-Representable Temporal Graphs", arXiv:2502.07496, https://arxiv.org/abs/2502.07496.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.WordRepresentable

import Mathlib.Data.List.Count
import Mathlib.Data.List.DropRight
import Mathlib.Data.List.Nodup

/-!
# Core Definitions for Word-Representable Temporal Graphs

This module formalizes Section 2 (Preliminaries) of Duncan Adamson,
*Exploring Word-Representable Temporal Graphs* (`arXiv:2502.07496`):

- Word projections (`wordProj`, corresponding to $\pi_{\mathcal{S}}(w)$) and word powers
  (`wordPow`, corresponding to $w^k$), linked directly to `SimpleGraph.AlternatesIn` and
  `SimpleGraph.Represents` from `PaperLib.Combinatorics.SimpleGraph.WordRepresentable`.
- The word-representable graph `wordGraph w` ($G(w)$) and its preservation under uniform powers.
- Greedy duplicate-free timestep factors (`timestepFactors w`) and start points
  (`startPoints w`, `startPoint1 w`), together with their partition, nonemptiness,
  duplicate-freeness, maximality, and uniqueness characterizations.
- Temporal graphs (`TemporalGraph`), underlying graphs (`TemporalGraph.underlyingGraph`),
  always-connected temporal graphs (`TemporalGraph.IsAlwaysConnected`), and word-representable
  temporal graphs (`wordTemporalGraph w`, corresponding to $TG(w)$).
- Strict temporal walks (`TemporalWalk`), exploration (`TemporalWalk.Explores`,
  `TemporalGraph.Explorable` for Problem 1 `\label{prob:graph_exploration}`, and
  `TemporalGraph.ExplorableWithin`), and basic walk-duration and periodic-realization lemmas.
-/

public section

namespace Papers.arxiv_2502_07496

section WordOperations

variable {V : Type*}

/-- The projection $\pi_{\mathcal{S}}(w)$ of a word `w` onto a finite subset of symbols `S`,
retaining the longest subsequence of `w` composed solely of symbols in `S`. -/
def wordProj [DecidableEq V] (S : Finset V) (w : List V) : List V :=
  w.filter fun a ↦ decide (a ∈ S)

/-- Projection of the empty word is empty. -/
@[simp] theorem wordProj_nil [DecidableEq V] (S : Finset V) :
    wordProj S ([] : List V) = [] := by
  rfl

/-- Recursive step of `wordProj` when the leading symbol lies in `S`. -/
theorem wordProj_cons_of_mem [DecidableEq V] {S : Finset V} {a : V} (ha : a ∈ S) (w : List V) :
    wordProj S (a :: w) = a :: wordProj S w := by
  simp [wordProj, ha]

/-- Recursive step of `wordProj` when the leading symbol does not lie in `S`. -/
theorem wordProj_cons_of_not_mem [DecidableEq V] {S : Finset V} {a : V} (ha : a ∉ S)
    (w : List V) : wordProj S (a :: w) = wordProj S w := by
  simp [wordProj, ha]

/-- Word projection distributes over concatenation. -/
@[simp] theorem wordProj_append [DecidableEq V] (S : Finset V) (w₁ w₂ : List V) :
    wordProj S (w₁ ++ w₂) = wordProj S w₁ ++ wordProj S w₂ := by
  simp [wordProj, List.filter_append]

/-- The length of the singleton projection $\pi_{\{x\}}(w)$ equals the multiplicity of `x` in
`w`. -/
@[simp] theorem length_wordProj_singleton [DecidableEq V] (x : V) (w : List V) :
    (wordProj {x} w).length = w.count x := by
  induction w with
  | nil => simp
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax
      simp [wordProj_cons_of_mem, ih]
    · have hnot : a ∉ ({x} : Finset V) := by simp [hax]
      simp [wordProj_cons_of_not_mem hnot, hax, ih]

/-- The `k`-th power $w^k$ of a word `w`, obtained by concatenating `k` copies of `w`. -/
def wordPow (w : List V) (k : ℕ) : List V :=
  (List.replicate k w).flatten

/-- The zeroth power of any word is empty. -/
@[simp] theorem wordPow_zero (w : List V) : wordPow w 0 = [] := by
  rfl

/-- The first power of any word is the word itself. -/
@[simp] theorem wordPow_one (w : List V) : wordPow w 1 = w := by
  simp [wordPow]

/-- Unfolding `wordPow w (k + 1)` on the left. -/
theorem wordPow_succ_left (w : List V) (k : ℕ) : wordPow w (k + 1) = w ++ wordPow w k := by
  simp [wordPow, List.replicate_succ]

/-- Unfolding `wordPow w (k + 1)` on the right. -/
theorem wordPow_succ (w : List V) (k : ℕ) : wordPow w (k + 1) = wordPow w k ++ w := by
  induction k with
  | zero => simp [wordPow]
  | succ k ih =>
    rw [wordPow_succ_left, ih, ← List.append_assoc, ← wordPow_succ_left]
    rw [ih]

/-- Additive law for word powers: $w^{m + n} = w^m w^n$. -/
theorem wordPow_add (w : List V) (m n : ℕ) : wordPow w (m + n) = wordPow w m ++ wordPow w n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, wordPow_succ_left, ih, wordPow_succ_left, List.append_assoc]

/-- Multiplicative law for word powers: $(w^m)^k = w^{k m}$. -/
theorem wordPow_wordPow (w : List V) (m k : ℕ) :
    wordPow (wordPow w m) k = wordPow w (k * m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ_left, ih, Nat.succ_mul, Nat.add_comm, wordPow_add]

/-- The length of $w^k$ is $k \cdot |w|$. -/
@[simp] theorem length_wordPow (w : List V) (k : ℕ) : (wordPow w k).length = k * w.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ_left, List.length_append, ih, Nat.succ_mul]
    omega

/-- Mapping a function over a word power commutes with `wordPow`. -/
theorem map_wordPow {W : Type*} (f : V → W) (w : List V) (k : ℕ) :
    (wordPow w k).map f = wordPow (w.map f) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [wordPow_succ_left, ih]

/-- Word projection distributes over word powers. -/
theorem wordProj_wordPow [DecidableEq V] (S : Finset V) (w : List V) (k : ℕ) :
    wordProj S (wordPow w k) = wordPow (wordProj S w) k := by
  induction k with
  | zero => simp
  | succ k ih => simp [wordPow_succ_left, ih]

/-- A symbol belongs to $w^k$ (for $k \ge 1$) if and only if it belongs to $w$. -/
theorem mem_wordPow_iff {w : List V} {k : ℕ} (hk : 1 ≤ k) {x : V} :
    x ∈ wordPow w k ↔ x ∈ w := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [wordPow_succ_left, List.mem_append, ih (Nat.succ_pos _), or_self]

/-- The multiplicity of `x` in $w^k$ is $k$ times its multiplicity in `w`. -/
@[simp] theorem count_wordPow [DecidableEq V] (w : List V) (k : ℕ) (x : V) :
    (wordPow w k).count x = k * w.count x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ_left, List.count_append, ih, Nat.succ_mul]
    omega

/-- Indexing into a word power $w^k$ at position `q * w.length + r` (for `q < k` and
`r < w.length`) retrieves `w[r]`. -/
theorem getElem_wordPow {w : List V} {k q r : ℕ} (hq : q < k) (hr : r < w.length) :
    (wordPow w k)[q * w.length + r]'(by
      rw [length_wordPow]
      have : (q + 1) * w.length ≤ k * w.length := Nat.mul_le_mul_right _ hq
      rw [Nat.succ_mul] at this
      omega) = w[r] := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add]
      have h : (wordPow w (k + 1))[r]'(by
        rw [length_wordPow, Nat.succ_mul]; omega) =
        (w ++ wordPow w k)[r]'(by rw [List.length_append]; omega) := by
        simp [wordPow_succ_left]
      rw [h, List.getElem_append_left hr]
    | succ q' =>
      have hq' : q' < k := Nat.lt_of_succ_lt_succ hq
      have hlen : w.length ≤ (q' + 1) * w.length + r := by
        rw [Nat.succ_mul]; omega
      have hsub : (q' + 1) * w.length + r - w.length = q' * w.length + r := by
        rw [Nat.succ_mul]; omega
      have hlt' : (q' + 1) * w.length + r - w.length < (wordPow w k).length := by
        rw [hsub, length_wordPow]
        have hmul := Nat.mul_le_mul_right w.length hq'
        rw [Nat.succ_mul] at hmul
        omega
      have h : (wordPow w (k + 1))[(q' + 1) * w.length + r]'(by
        rw [length_wordPow]
        have := Nat.mul_le_mul_right w.length hq
        rw [Nat.succ_mul] at this
        omega) =
        (w ++ wordPow w k)[(q' + 1) * w.length + r]'(by
          rw [List.length_append, length_wordPow]
          have : (q' + 1) * w.length ≤ k * w.length := Nat.mul_le_mul_right w.length hq'
          omega) := by
        simp [wordPow_succ_left]
      rw [h, List.getElem_append_right hlen]
      have hidx_eq : (q' + 1) * w.length + r - w.length = q' * w.length + r := hsub
      simpa only [hidx_eq] using ih hq'

/-- Explicit form of an alternating two-letter word over `{x, y}`:
$(xy)^k$, $(xy)^k x$, $(yx)^k$, or $(yx)^k y$ for some $k \in \mathbb{N}$. -/
def IsAlternatingPairWord (x y : V) (u : List V) : Prop :=
  ∃ k : ℕ,
    u = wordPow [x, y] k ∨
    u = wordPow [x, y] k ++ [x] ∨
    u = wordPow [y, x] k ∨
    u = wordPow [y, x] k ++ [y]

private lemma cons_wordPow_yx_append (x y : V) (m : ℕ) :
    x :: (wordPow [y, x] m ++ [y]) = wordPow [x, y] (m + 1) := by
  induction m with
  | zero => simp [wordPow]
  | succ m' ih =>
    rw [wordPow_succ_left, wordPow_succ_left (k := m' + 1)]
    simpa [List.cons_append] using congrArg (fun l ↦ x :: y :: l) ih

private lemma cons_wordPow_yx (x y : V) (m : ℕ) :
    x :: wordPow [y, x] m = wordPow [x, y] m ++ [x] := by
  induction m with
  | zero => simp [wordPow]
  | succ m' ih =>
    rw [wordPow_succ_left, wordPow_succ_left (k := m')]
    simpa [List.cons_append] using congrArg (fun l ↦ x :: y :: l) ih

private lemma isAlternatingPairWord_cons_x {x y : V} (u : List V) :
    (∃ k : ℕ, u = wordPow [y, x] k ∨ u = wordPow [y, x] k ++ [y]) ↔
      (∃ k : ℕ, x :: u = wordPow [x, y] (k + 1) ∨ x :: u = wordPow [x, y] k ++ [x]) := by
  constructor
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨k, Or.inr (cons_wordPow_yx x y k)⟩
    · exact ⟨k, Or.inl (cons_wordPow_yx_append x y k)⟩
  · rintro ⟨k, h | h⟩
    · exact ⟨k, Or.inr (List.cons.inj (h.trans (cons_wordPow_yx_append x y k).symm)).2⟩
    · exact ⟨k, Or.inl (List.cons.inj (h.trans (cons_wordPow_yx x y k).symm)).2⟩

private lemma isAlternatingPairWord_of_mem_pair {x y : V} (hxy : x ≠ y) :
    ∀ u : List V, (∀ z ∈ u, z = x ∨ z = y) →
      (((∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length),
          i < j → u[i] = x → u[j] = x →
          ∃ (k : ℕ) (hk : k < u.length), i < k ∧ k < j ∧ u[k] = y) ∧
       (∀ (i j : ℕ) (hi : i < u.length) (hj : j < u.length),
          i < j → u[i] = y → u[j] = y →
          ∃ (k : ℕ) (hk : k < u.length), i < k ∧ k < j ∧ u[k] = x)) ↔
      IsAlternatingPairWord x y u) := by
  intro u hmem
  induction u with
  | nil =>
    refine ⟨fun _ ↦ ⟨0, Or.inl rfl⟩,
      fun _ ↦ ⟨fun i j hi ↦ by simp at hi, fun i j hi ↦ by simp at hi⟩⟩
  | cons a us ih =>
    have hmem_us : ∀ z ∈ us, z = x ∨ z = y := fun z hz ↦ hmem z (List.mem_cons_of_mem a hz)
    rcases hmem a List.mem_cons_self with hax | hay
    · subst a
      constructor
      · rintro ⟨hx, hy⟩
        have hsub :
            (∀ (i j : ℕ) (hi : i < us.length) (hj : j < us.length),
              i < j → us[i] = x → us[j] = x →
              ∃ (k : ℕ) (hk : k < us.length), i < k ∧ k < j ∧ us[k] = y) ∧
            (∀ (i j : ℕ) (hi : i < us.length) (hj : j < us.length),
              i < j → us[i] = y → us[j] = y →
              ∃ (k : ℕ) (hk : k < us.length), i < k ∧ k < j ∧ us[k] = x) := by
          refine ⟨fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
          · obtain ⟨k, hk, hik, hkj, hwk⟩ := hx (i + 1) (j + 1)
              (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
            cases k with
            | zero => omega
            | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
          · obtain ⟨k, hk, hik, hkj, hwk⟩ := hy (i + 1) (j + 1)
              (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
            cases k with
            | zero => omega
            | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
        obtain ⟨k, hcase⟩ := (ih hmem_us).mp hsub
        have hhead : us ≠ [] → us.head? ≠ some x := by
          intro hne hhd
          cases us with
          | nil => exact hne rfl
          | cons b bs =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            obtain ⟨m, hm, hm0, hm1, _⟩ := hx 0 1 (by simp) (by simp) (by omega) rfl rfl
            omega
        rcases hcase with h | h | h | h
        · cases k with
          | zero => subst h; exact ⟨0, Or.inr (Or.inl rfl)⟩
          | succ k' =>
            exfalso
            rw [wordPow_succ_left] at h
            exact hhead (by simp [h]) (by simp [h])
        · exfalso
          cases k with
          | zero => exact hhead (by simp [h]) (by simp [h])
          | succ k' =>
            rw [wordPow_succ_left] at h
            exact hhead (by simp [h]) (by simp [h])
        · obtain ⟨m, hm | hm⟩ := (isAlternatingPairWord_cons_x us).mp ⟨k, Or.inl h⟩
          · exact ⟨m + 1, Or.inl hm⟩
          · exact ⟨m, Or.inr (Or.inl hm)⟩
        · obtain ⟨m, hm | hm⟩ := (isAlternatingPairWord_cons_x us).mp ⟨k, Or.inr h⟩
          · exact ⟨m + 1, Or.inl hm⟩
          · exact ⟨m, Or.inr (Or.inl hm)⟩
      · intro h
        have h' : ∃ k : ℕ,
            x :: us = wordPow [x, y] (k + 1) ∨ x :: us = wordPow [x, y] k ++ [x] := by
          rcases h with ⟨k, h1 | h2 | h3 | h4⟩
          · cases k with
            | zero => simp at h1
            | succ k' => exact ⟨k', Or.inl h1⟩
          · exact ⟨k, Or.inr h2⟩
          · cases k with
            | zero => simp at h3
            | succ k' =>
              rw [wordPow_succ_left] at h3
              exact absurd (List.cons.inj h3).1 hxy
          · cases k with
            | zero => exact absurd (List.cons.inj h4).1 hxy
            | succ k' =>
              rw [wordPow_succ_left] at h4
              exact absurd (List.cons.inj h4).1 hxy
        obtain ⟨k, h1 | h2⟩ := (isAlternatingPairWord_cons_x us).mpr h'
        · have ⟨hux, huy⟩ := (ih hmem_us).mpr ⟨k, Or.inr (Or.inr (Or.inl h1))⟩
          refine ⟨fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
          · cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwj
                cases k with
                | zero => simp [h1] at hj
                | succ k' =>
                  have hus0 : us[0]'(by rw [h1, length_wordPow]; simp) = y := by
                    simp [h1, wordPow_succ_left]
                  have hj'pos : 0 < j' := by
                    by_contra h0
                    have hj0 : j' = 0 := by omega
                    subst hj0
                    exact hxy (hwj.symm.trans hus0)
                  exact ⟨1, by rw [List.length_cons, h1, length_wordPow]; simp,
                    Nat.zero_lt_one, Nat.succ_lt_succ hj'pos, hus0⟩
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := hux i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩
          · cases i with
            | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hxy
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := huy i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩
        · have ⟨hux, huy⟩ := (ih hmem_us).mpr ⟨k, Or.inr (Or.inr (Or.inr h2))⟩
          refine ⟨fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
          · cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwj
                have hus0 : us[0]'(by rw [h2]; simp) = y := by
                  cases k with
                  | zero => simp [h2]
                  | succ k' => simp [h2, wordPow_succ_left]
                have hj'pos : 0 < j' := by
                  by_contra h0
                  have hj0 : j' = 0 := by omega
                  subst hj0
                  exact hxy (hwj.symm.trans hus0)
                exact ⟨1, by rw [List.length_cons, h2]; simp,
                  Nat.zero_lt_one, Nat.succ_lt_succ hj'pos, hus0⟩
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := hux i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩
          · cases i with
            | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hxy
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := huy i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩
    · subst a
      constructor
      · rintro ⟨hx, hy⟩
        have hsub :
            (∀ (i j : ℕ) (hi : i < us.length) (hj : j < us.length),
              i < j → us[i] = x → us[j] = x →
              ∃ (k : ℕ) (hk : k < us.length), i < k ∧ k < j ∧ us[k] = y) ∧
            (∀ (i j : ℕ) (hi : i < us.length) (hj : j < us.length),
              i < j → us[i] = y → us[j] = y →
              ∃ (k : ℕ) (hk : k < us.length), i < k ∧ k < j ∧ us[k] = x) := by
          refine ⟨fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
          · obtain ⟨k, hk, hik, hkj, hwk⟩ := hx (i + 1) (j + 1)
              (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
            cases k with
            | zero => omega
            | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
          · obtain ⟨k, hk, hik, hkj, hwk⟩ := hy (i + 1) (j + 1)
              (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hwi hwj
            cases k with
            | zero => omega
            | succ k' => exact ⟨k', Nat.lt_of_succ_lt_succ hk, by omega, by omega, hwk⟩
        obtain ⟨k, hcase⟩ := (ih hmem_us).mp hsub
        have hhead : us ≠ [] → us.head? ≠ some y := by
          intro hne hhd
          cases us with
          | nil => exact hne rfl
          | cons b bs =>
            simp only [List.head?_cons, Option.some.injEq] at hhd
            subst hhd
            obtain ⟨m, hm, hm0, hm1, _⟩ := hy 0 1 (by simp) (by simp) (by omega) rfl rfl
            omega
        rcases hcase with h | h | h | h
        · obtain ⟨m, hm | hm⟩ :=
            (isAlternatingPairWord_cons_x (x := y) (y := x) us).mp ⟨k, Or.inl h⟩
          · exact ⟨m + 1, Or.inr (Or.inr (Or.inl hm))⟩
          · exact ⟨m, Or.inr (Or.inr (Or.inr hm))⟩
        · obtain ⟨m, hm | hm⟩ :=
            (isAlternatingPairWord_cons_x (x := y) (y := x) us).mp ⟨k, Or.inr h⟩
          · exact ⟨m + 1, Or.inr (Or.inr (Or.inl hm))⟩
          · exact ⟨m, Or.inr (Or.inr (Or.inr hm))⟩
        · cases k with
          | zero => subst h; exact ⟨0, Or.inr (Or.inr (Or.inr rfl))⟩
          | succ k' =>
            exfalso
            rw [wordPow_succ_left] at h
            exact hhead (by simp [h]) (by simp [h])
        · exfalso
          cases k with
          | zero => exact hhead (by simp [h]) (by simp [h])
          | succ k' =>
            rw [wordPow_succ_left] at h
            exact hhead (by simp [h]) (by simp [h])
      · intro h
        have h' : ∃ k : ℕ,
            y :: us = wordPow [y, x] (k + 1) ∨ y :: us = wordPow [y, x] k ++ [y] := by
          rcases h with ⟨k, h1 | h2 | h3 | h4⟩
          · cases k with
            | zero => simp at h1
            | succ k' =>
              rw [wordPow_succ_left] at h1
              exact absurd (List.cons.inj h1).1 hxy.symm
          · cases k with
            | zero => exact absurd (List.cons.inj h2).1 hxy.symm
            | succ k' =>
              rw [wordPow_succ_left] at h2
              exact absurd (List.cons.inj h2).1 hxy.symm
          · cases k with
            | zero => simp at h3
            | succ k' => exact ⟨k', Or.inl h3⟩
          · exact ⟨k, Or.inr h4⟩
        obtain ⟨k, h1 | h2⟩ := (isAlternatingPairWord_cons_x (x := y) (y := x) us).mpr h'
        · have ⟨hux, huy⟩ := (ih hmem_us).mpr ⟨k, Or.inl h1⟩
          refine ⟨fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
          · cases i with
            | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hxy.symm
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := hux i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩
          · cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwj
                cases k with
                | zero => simp [h1] at hj
                | succ k' =>
                  have hus0 : us[0]'(by rw [h1, length_wordPow]; simp) = x := by
                    simp [h1, wordPow_succ_left]
                  have hj'pos : 0 < j' := by
                    by_contra h0
                    have hj0 : j' = 0 := by omega
                    subst hj0
                    exact hxy.symm (hwj.symm.trans hus0)
                  exact ⟨1, by rw [List.length_cons, h1, length_wordPow]; simp,
                    Nat.zero_lt_one, Nat.succ_lt_succ hj'pos, hus0⟩
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := huy i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩
        · have ⟨hux, huy⟩ := (ih hmem_us).mpr ⟨k, Or.inr (Or.inl h2)⟩
          refine ⟨fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
          · cases i with
            | zero => simp only [List.getElem_cons_zero] at hwi; exact absurd hwi hxy.symm
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := hux i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩
          · cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwj
                have hus0 : us[0]'(by rw [h2]; simp) = x := by
                  cases k with
                  | zero => simp [h2]
                  | succ k' => simp [h2, wordPow_succ_left]
                have hj'pos : 0 < j' := by
                  by_contra h0
                  have hj0 : j' = 0 := by omega
                  subst hj0
                  exact hxy.symm (hwj.symm.trans hus0)
                exact ⟨1, by rw [List.length_cons, h2]; simp,
                  Nat.zero_lt_one, Nat.succ_lt_succ hj'pos, hus0⟩
            | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                simp only [List.getElem_cons_succ] at hwi hwj
                obtain ⟨m, hm, him, hmj, hwm⟩ := huy i' j'
                  (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
                  (Nat.lt_of_succ_lt_succ hij) hwi hwj
                exact ⟨m + 1, Nat.succ_lt_succ hm, Nat.succ_lt_succ him,
                  Nat.succ_lt_succ hmj, hwm⟩

/-- Equivalence between `SimpleGraph.AlternatesIn` (from `PaperLib`) and the projection-based
characterization $\pi_{\{x, y\}}(w) \in \{(xy)^k, (xy)^k x, (yx)^k, (yx)^k y\}$
from Section 2 of `arXiv:2502.07496` (when both symbols appear in `w`). -/
theorem alternatesIn_iff_wordProj_isAlternatingPairWord [DecidableEq V] {w : List V} {x y : V}
    (hxy : x ≠ y) (hx : x ∈ w) (hy : y ∈ w) :
    SimpleGraph.AlternatesIn w x y ↔ IsAlternatingPairWord x y (wordProj {x, y} w) := by
  have hpx : decide (x ∈ ({x, y} : Finset V)) = true := by simp
  have hpy : decide (y ∈ ({x, y} : Finset V)) = true := by simp
  rw [← SimpleGraph.alternatesIn_filter_iff
    (p := fun a ↦ decide (a ∈ ({x, y} : Finset V))) hpx hpy]
  change SimpleGraph.AlternatesIn (wordProj {x, y} w) x y ↔ _
  rw [SimpleGraph.alternatesIn_def]
  have hmem : ∀ z ∈ wordProj {x, y} w, z = x ∨ z = y := by
    intro z hz
    simp only [wordProj, List.mem_filter, decide_eq_true_eq, Finset.mem_insert,
      Finset.mem_singleton] at hz
    exact hz.2
  have hx' : x ∈ wordProj {x, y} w := by simp [wordProj, hx]
  have hy' : y ∈ wordProj {x, y} w := by simp [wordProj, hy]
  rw [← isAlternatingPairWord_of_mem_pair hxy (wordProj {x, y} w) hmem]
  simp [hxy, hx', hy']

private lemma count_wordPow_pair_left [DecidableEq V] {x y : V} (hxy : x ≠ y) (k : ℕ) :
    (wordPow [x, y] k).count x = k := by
  rw [count_wordPow]
  simp [hxy]

private lemma count_wordPow_pair_right [DecidableEq V] {x y : V} (hxy : x ≠ y) (k : ℕ) :
    (wordPow [x, y] k).count y = k := by
  rw [count_wordPow]
  simp [hxy]

/-- If `x` and `y` appear equally often in `w` and `k ≥ 1`, then `x` and `y` alternate in $w^k$
if and only if they alternate in `w`. -/
theorem alternatesIn_wordPow_iff [DecidableEq V] {w : List V} {x y : V} {k : ℕ}
    (hk : 1 ≤ k) (hcnt : w.count x = w.count y) :
    SimpleGraph.AlternatesIn (wordPow w k) x y ↔ SimpleGraph.AlternatesIn w x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hne : x ≠ y := hxy
  by_cases hx : x ∈ w
  · have hy : y ∈ w := by
      have hxpos : 0 < w.count x := List.count_pos_iff.mpr hx
      exact List.count_pos_iff.mp (by omega)
    have hxk : x ∈ wordPow w k := (mem_wordPow_iff hk).mpr hx
    have hyk : y ∈ wordPow w k := (mem_wordPow_iff hk).mpr hy
    rw [alternatesIn_iff_wordProj_isAlternatingPairWord hne hxk hyk,
      alternatesIn_iff_wordProj_isAlternatingPairWord hne hx hy, wordProj_wordPow]
    set u := wordProj {x, y} w
    have hux : u.count x = w.count x := by simp [u, wordProj, List.count_filter]
    have huy : u.count y = w.count y := by simp [u, wordProj, List.count_filter]
    have hucnt : u.count x = u.count y := by omega
    constructor
    · intro h
      have hmem_u : ∀ z ∈ u, z = x ∨ z = y := by
        intro z hz
        simp only [u, wordProj, List.mem_filter, decide_eq_true_eq, Finset.mem_insert,
          Finset.mem_singleton] at hz
        exact hz.2
      have hmem_uk : ∀ z ∈ wordPow u k, z = x ∨ z = y := fun z hz ↦
        hmem_u z ((mem_wordPow_iff hk).mp hz)
      have ⟨h1, h2⟩ := (isAlternatingPairWord_of_mem_pair hne (wordPow u k) hmem_uk).mpr h
      rw [← isAlternatingPairWord_of_mem_pair hne u hmem_u]
      have hprefix : wordPow u k = u ++ wordPow u (k - 1) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        simpa [Nat.add_sub_cancel] using wordPow_succ_left u k'
      refine ⟨fun i j hi hj hij hwi hwj ↦ ?_, fun i j hi hj hij hwi hwj ↦ ?_⟩
      · have hi' : i < (wordPow u k).length := by rw [hprefix, List.length_append]; omega
        have hj' : j < (wordPow u k).length := by rw [hprefix, List.length_append]; omega
        have hwi' : (wordPow u k)[i]'hi' = x := by
          simp only [hprefix, List.getElem_append_left hi, hwi]
        have hwj' : (wordPow u k)[j]'hj' = x := by
          simp only [hprefix, List.getElem_append_left hj, hwj]
        obtain ⟨m, hm, him, hmj, hwm⟩ := h1 i j hi' hj' hij hwi' hwj'
        have hm' : m < u.length := by omega
        refine ⟨m, hm', him, hmj, ?_⟩
        simpa [hprefix, List.getElem_append_left hm'] using hwm
      · have hi' : i < (wordPow u k).length := by rw [hprefix, List.length_append]; omega
        have hj' : j < (wordPow u k).length := by rw [hprefix, List.length_append]; omega
        have hwi' : (wordPow u k)[i]'hi' = y := by
          simp only [hprefix, List.getElem_append_left hi, hwi]
        have hwj' : (wordPow u k)[j]'hj' = y := by
          simp only [hprefix, List.getElem_append_left hj, hwj]
        obtain ⟨m, hm, him, hmj, hwm⟩ := h2 i j hi' hj' hij hwi' hwj'
        have hm' : m < u.length := by omega
        refine ⟨m, hm', him, hmj, ?_⟩
        simpa [hprefix, List.getElem_append_left hm'] using hwm
    · rintro ⟨m, h | h | h | h⟩
      · exact ⟨k * m, Or.inl (by rw [h, wordPow_wordPow])⟩
      · exfalso
        have h1 : u.count x = m + 1 := by
          rw [h, List.count_append, count_wordPow_pair_left hne]; simp
        have h2 : u.count y = m := by
          rw [h, List.count_append, count_wordPow_pair_right hne, List.count_singleton]
          simp [hne]
        omega
      · exact ⟨k * m, Or.inr (Or.inr (Or.inl (by rw [h, wordPow_wordPow])))⟩
      · exfalso
        have h1 : u.count x = m := by
          rw [h, List.count_append, count_wordPow_pair_right hne.symm, List.count_singleton]
          simp [hne.symm]
        have h2 : u.count y = m + 1 := by
          rw [h, List.count_append, count_wordPow_pair_left hne.symm]; simp
        omega
  · constructor
    · intro h; exact absurd ((mem_wordPow_iff hk).mp h.mem_left) hx
    · intro h; exact absurd h.mem_left hx

/-- The simple graph $G(w)$ represented by a word `w`: two vertices are adjacent if and only if
they alternate in `w` (`SimpleGraph.AlternatesIn`). -/
def wordGraph (w : List V) : SimpleGraph V where
  Adj x y := SimpleGraph.AlternatesIn w x y
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ SimpleGraph.not_alternatesIn_self w _ h⟩

/-- Adjacency in `wordGraph w` is precisely alternation in `w`. -/
theorem wordGraph_adj_iff (w : List V) (x y : V) :
    (wordGraph w).Adj x y ↔ SimpleGraph.AlternatesIn w x y := Iff.rfl

/-- If every vertex of `V` appears in `w`, then `w` represents `wordGraph w` in the canonical
sense of `PaperLib`'s `SimpleGraph.Represents`. -/
theorem wordGraph_represents {w : List V} (hmem : ∀ v : V, v ∈ w) :
    (wordGraph w).Represents w :=
  (SimpleGraph.represents_def w (wordGraph w)).mpr ⟨hmem, fun _ _ _ ↦ Iff.rfl⟩

/-- Every uniform power $w^k$ ($k \ge 1$) represents the same graph as `w`. -/
theorem wordGraph_wordPow_eq [DecidableEq V] {w : List V} {k : ℕ} (hk : 1 ≤ k)
    (hunif : ∀ x y : V, w.count x = w.count y) :
    wordGraph (wordPow w k) = wordGraph w := by
  ext x y
  exact alternatesIn_wordPow_iff hk (hunif x y)

end WordOperations

/-! ### Greedy Duplicate-Free Timestep Factors and Start Points -/

section TimestepFactors

variable {V : Type*}

/-- Auxiliary accumulator for greedy partitioning of a word into maximal duplicate-free factors.
`cur` stores the current factor in reverse order. -/
def splitFactorsAux [DecidableEq V] : List V → List V → List (List V)
  | cur, [] => if cur.isEmpty then [] else [cur.reverse]
  | cur, a :: rest =>
    if a ∈ cur then
      cur.reverse :: splitFactorsAux [a] rest
    else
      splitFactorsAux (a :: cur) rest

/-- The partition of a word `w` into greedy maximal duplicate-free timestep factors
$w[S_1, S_2 - 1], w[S_2, S_3 - 1], \dots, w[S_T, |w|]$. -/
def timestepFactors [DecidableEq V] (w : List V) : List (List V) :=
  splitFactorsAux [] w

/-- The empty word has no timestep factors. -/
@[simp] theorem timestepFactors_nil [DecidableEq V] :
    timestepFactors ([] : List V) = [] := by
  rfl

private lemma flatten_splitFactorsAux [DecidableEq V] (cur rest : List V) :
    (splitFactorsAux cur rest).flatten = cur.reverse ++ rest := by
  induction rest generalizing cur with
  | nil =>
    cases cur with
    | nil => simp [splitFactorsAux]
    | cons c cs => simp [splitFactorsAux]
  | cons a rest ih =>
    simp only [splitFactorsAux]
    split_ifs with h
    · rw [List.flatten_cons, ih [a]]
      simp
    · rw [ih (a :: cur)]
      simp [List.append_assoc]

/-- Concatenating all timestep factors of `w` recovers `w` identically. -/
@[simp] theorem flatten_timestepFactors [DecidableEq V] (w : List V) :
    (timestepFactors w).flatten = w := by
  simpa [timestepFactors] using flatten_splitFactorsAux ([] : List V) w

private lemma mem_splitFactorsAux_ne_nil_and_nodup [DecidableEq V] {cur : List V}
    (hnodup : cur.Nodup) (rest : List V) :
    ∀ f ∈ splitFactorsAux cur rest, f ≠ [] ∧ f.Nodup := by
  induction rest generalizing cur with
  | nil =>
    cases cur with
    | nil => simp [splitFactorsAux]
    | cons c cs =>
      intro f hf
      simp only [splitFactorsAux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton] at hf
      subst hf
      exact ⟨by simp, List.nodup_reverse.mpr hnodup⟩
  | cons a rest ih =>
    simp only [splitFactorsAux]
    split_ifs with ha
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · have hne : cur ≠ [] := fun h ↦ by simp [h] at ha
        exact ⟨by simpa using hne, List.nodup_reverse.mpr hnodup⟩
      · exact ih (List.nodup_singleton a) f hf'
    · exact ih (List.nodup_cons.mpr ⟨ha, hnodup⟩)

/-- Every timestep factor of `w` is nonempty. -/
theorem mem_timestepFactors_ne_nil [DecidableEq V] {w f : List V} (hf : f ∈ timestepFactors w) :
    f ≠ [] :=
  (mem_splitFactorsAux_ne_nil_and_nodup List.nodup_nil w f hf).1

/-- Every timestep factor of `w` is duplicate-free (`Nodup`). -/
theorem mem_timestepFactors_nodup [DecidableEq V] {w f : List V} (hf : f ∈ timestepFactors w) :
    f.Nodup :=
  (mem_splitFactorsAux_ne_nil_and_nodup List.nodup_nil w f hf).2

private lemma splitFactorsAux_head_getElem_zero [DecidableEq V] {cur : List V} (hcur : cur ≠ [])
    (rest : List V) :
    ∃ a, (splitFactorsAux cur rest).head? = some a ∧ a.head? = cur.reverse.head? := by
  induction rest generalizing cur with
  | nil =>
    cases cur with
    | nil => exact absurd rfl hcur
    | cons c cs => exact ⟨(c :: cs).reverse, by simp [splitFactorsAux], rfl⟩
  | cons x xs ih =>
    simp only [splitFactorsAux]
    split_ifs
    · exact ⟨cur.reverse, rfl, rfl⟩
    · obtain ⟨a, ha, hhd⟩ := ih (List.cons_ne_nil x cur)
      refine ⟨a, ha, hhd.trans ?_⟩
      cases hr : cur.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hcur
      | cons y ys => simp [List.reverse_cons, hr]

private lemma splitFactorsAux_adj_head_mem [DecidableEq V] {cur : List V} (hnodup : cur.Nodup)
    (rest : List V) :
    ∀ (i : ℕ) (hi : i + 1 < (splitFactorsAux cur rest).length),
      ∃ hne : (splitFactorsAux cur rest)[i + 1] ≠ [],
        ((splitFactorsAux cur rest)[i + 1]).head hne ∈ (splitFactorsAux cur rest)[i] := by
  induction rest generalizing cur with
  | nil =>
    cases cur with
    | nil => intro i hi; simp [splitFactorsAux] at hi
    | cons c cs => intro i hi; simp [splitFactorsAux] at hi
  | cons a rest ih =>
    simp only [splitFactorsAux]
    split_ifs with ha
    · intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        obtain ⟨hd, hhd, ha_eq⟩ := splitFactorsAux_head_getElem_zero (List.cons_ne_nil a []) rest
        have h0eq : (splitFactorsAux [a] rest)[0]'(by
            simp only [List.length_cons] at hi; omega) = hd := by
          rw [List.head?_eq_some_iff] at hhd
          obtain ⟨t, ht⟩ := hhd
          simp [ht]
        have hne : (splitFactorsAux [a] rest)[0]'(by
            simp only [List.length_cons] at hi; omega) ≠ [] := by
          intro hempty
          rw [h0eq] at hempty
          simp [hempty] at ha_eq
        refine ⟨hne, ?_⟩
        have hhead_eq : ((splitFactorsAux [a] rest)[0]'(by
            simp only [List.length_cons] at hi; omega)).head hne = a := by
          have h1 : ((splitFactorsAux [a] rest)[0]'(by
              simp only [List.length_cons] at hi; omega)).head? =
              some (((splitFactorsAux [a] rest)[0]'(by
                simp only [List.length_cons] at hi; omega)).head hne) :=
            List.head?_eq_some_head hne
          have h2 : ((splitFactorsAux [a] rest)[0]'(by
              simp only [List.length_cons] at hi; omega)).head? = some a := by
            rw [h0eq]; simpa using ha_eq
          exact Option.some.inj (h1.symm.trans h2)
        rw [hhead_eq, List.mem_reverse]
        exact ha
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        simpa using ih (List.nodup_singleton a) i' hi
    · exact ih (List.nodup_cons.mpr ⟨ha, hnodup⟩)

/-- Greedy maximality of `timestepFactors`: for every pair of consecutive factors, the first symbol
of factor `i + 1` already appeared in factor `i`. -/
theorem head_mem_prev_of_timestepFactors [DecidableEq V] (w : List V) (i : ℕ)
    (hi : i + 1 < (timestepFactors w).length) :
    ((timestepFactors w)[i + 1]).head
        (mem_timestepFactors_ne_nil (List.getElem_mem _)) ∈
      (timestepFactors w)[i] := by
  obtain ⟨hne, hmem⟩ := splitFactorsAux_adj_head_mem List.nodup_nil w i hi
  exact hmem

private lemma splitFactorsAux_eq_of_partition [DecidableEq V] :
    ∀ (fs : List (List V)) (cur : List V),
      (∀ f ∈ fs, f ≠ [] ∧ f.Nodup) →
      (∀ (i : ℕ) (hi : i + 1 < fs.length),
        ∃ hne : fs[i + 1] ≠ [], (fs[i + 1]).head hne ∈ fs[i]) →
      (match fs with
        | [] => cur = []
        | f :: _ => cur.reverse <+: f) →
      ∀ rest : List V, cur.reverse ++ rest = fs.flatten →
        splitFactorsAux cur rest = fs := by
  intro fs
  induction fs with
  | nil =>
    intro cur _ _ hcur rest hflat
    subst hcur
    simp only [List.reverse_nil, List.nil_append, List.flatten_nil] at hflat
    subst hflat
    rfl
  | cons f fs ih =>
    intro cur hne_nd hadj hpref rest hflat
    obtain ⟨f_ne, f_nd⟩ := hne_nd f List.mem_cons_self
    obtain ⟨tail_f, htail_f⟩ := hpref
    induction tail_f generalizing cur rest with
    | nil =>
      simp only [List.append_nil] at htail_f
      have hrest : rest = fs.flatten := by
        rw [List.flatten_cons, ← htail_f] at hflat
        exact List.append_cancel_left hflat
      subst hrest
      cases fs with
      | nil =>
        have hne_cur : cur ≠ [] := fun h ↦ f_ne (by simp [← htail_f, h])
        cases cur with
        | nil => exact absurd rfl hne_cur
        | cons c cs =>
          simp only [List.flatten_nil, splitFactorsAux, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, htail_f]
      | cons g gs =>
        obtain ⟨hg_ne, hghd⟩ := hadj 0 (by simp)
        cases g with
        | nil => exact absurd rfl hg_ne
        | cons a g' =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.head_cons] at hghd
          have ha_cur : a ∈ cur := by
            rw [← List.mem_reverse, htail_f]; exact hghd
          simp only [List.flatten_cons, List.cons_append, splitFactorsAux, ha_cur, ↓reduceIte,
            htail_f]
          congr 1
          refine ih [a]
            (fun x hx ↦ hne_nd x (List.mem_cons_of_mem f hx))
            (fun i hi ↦ hadj (i + 1) (Nat.succ_lt_succ hi))
            ⟨g', by simp⟩ (g' ++ gs.flatten) (by simp)
    | cons a tail_f ih_tail =>
      have hrest : rest = a :: (tail_f ++ fs.flatten) := by
        rw [List.flatten_cons, ← htail_f, List.append_assoc, List.cons_append] at hflat
        exact List.append_cancel_left hflat
      subst hrest
      have ha_not_cur : a ∉ cur := by
        intro hmem
        have hrev : a ∈ cur.reverse := List.mem_reverse.mpr hmem
        rw [← htail_f, List.nodup_append] at f_nd
        exact f_nd.2.2 a hrev a List.mem_cons_self rfl
      simp only [splitFactorsAux, ha_not_cur, ↓reduceIte]
      refine ih_tail (a :: cur) (tail_f ++ fs.flatten) ?_ ?_
      · rw [List.flatten_cons, ← htail_f]
        simp [List.reverse_cons, List.append_assoc]
      · simpa [List.reverse_cons, List.append_assoc] using htail_f

/-- **Uniqueness of greedy timestep factors**: any partition `fs` of `w` into nonempty,
duplicate-free factors where each consecutive factor starts with a symbol present in the previous
factor must equal `timestepFactors w`. -/
theorem timestepFactors_eq_of_partition [DecidableEq V] {w : List V} {fs : List (List V)}
    (hflat : fs.flatten = w)
    (hvalid : ∀ f ∈ fs, f ≠ [] ∧ f.Nodup)
    (hgreedy : ∀ (i : ℕ) (hi : i + 1 < fs.length),
      ∃ hne : fs[i + 1] ≠ [], (fs[i + 1]).head hne ∈ fs[i]) :
    fs = timestepFactors w := by
  symm
  refine splitFactorsAux_eq_of_partition fs [] hvalid hgreedy
    (by cases fs <;> simp) w (by simp [hflat])

/-- Auxiliary prefix-length accumulator for computing 0-indexed timestep start points. -/
def prefixLengths (fs : List (List V)) (acc : ℕ) : List ℕ :=
  match fs with
  | [] => []
  | f :: rest => acc :: prefixLengths rest (acc + f.length)

/-- The 0-indexed start positions $S_1 - 1, S_2 - 1, \dots, S_T - 1$ of the timestep factors
of `w`. -/
def startPoints [DecidableEq V] (w : List V) : List ℕ :=
  prefixLengths (timestepFactors w) 0

/-- The length of `prefixLengths fs acc` equals `fs.length`. -/
@[simp] theorem length_prefixLengths (fs : List (List V)) (acc : ℕ) :
    (prefixLengths fs acc).length = fs.length := by
  induction fs generalizing acc with
  | nil => rfl
  | cons f rest ih => simp [prefixLengths, ih]

/-- The number of start points equals the number of timestep factors. -/
@[simp] theorem length_startPoints [DecidableEq V] (w : List V) :
    (startPoints w).length = (timestepFactors w).length :=
  length_prefixLengths _ 0

private lemma getElem_prefixLengths (fs : List (List V)) (acc : ℕ) :
    ∀ (i : ℕ) (hi : i < fs.length),
      (prefixLengths fs acc)[i]'(by rw [length_prefixLengths]; exact hi) =
        acc + (fs.take i).flatten.length := by
  induction fs generalizing acc with
  | nil => intro i hi; simp at hi
  | cons f rest ih =>
    intro i hi
    cases i with
    | zero => simp [prefixLengths]
    | succ i' =>
      simp only [prefixLengths, List.getElem_cons_succ, List.take_succ_cons, List.flatten_cons,
        List.length_append]
      rw [ih (acc + f.length) i' (Nat.lt_of_succ_lt_succ hi)]
      omega

/-- The `t`-th 0-indexed start point of `w` is the total length of the first `t` timestep factors.
-/
theorem getElem_startPoints [DecidableEq V] (w : List V) (t : ℕ)
    (ht : t < (timestepFactors w).length) :
    (startPoints w)[t]'(by rw [length_startPoints]; exact ht) =
      ((timestepFactors w).take t).flatten.length := by
  simpa [startPoints] using getElem_prefixLengths (timestepFactors w) 0 t ht

/-- The 1-indexed start point $S_i$ (for $i \in [1, T]$), matching Section 2 of `arXiv:2502.07496`.
-/
def startPoint1 [DecidableEq V] (w : List V) (i : ℕ) (hi1 : 1 ≤ i)
    (hiT : i ≤ (timestepFactors w).length) : ℕ :=
  (startPoints w)[i - 1]'(by rw [length_startPoints]; omega) + 1

/-- Semantic formula for `startPoint1`: the 1-indexed start position of timestep `i` is the total
length of the first `i - 1` timestep factors plus `1`. -/
theorem startPoint1_eq [DecidableEq V] (w : List V) (i : ℕ) (hi1 : 1 ≤ i)
    (hiT : i ≤ (timestepFactors w).length) :
    startPoint1 w i hi1 hiT = ((timestepFactors w).take (i - 1)).flatten.length + 1 := by
  unfold startPoint1
  rw [getElem_startPoints w (i - 1) (by omega)]

/-- Every factor index `t < (timestepFactors w).length` has start point strictly less than
`w.length`. -/
theorem startPoints_lt_length [DecidableEq V] (w : List V) (t : ℕ)
    (ht : t < (timestepFactors w).length) :
    (startPoints w)[t]'(by rw [length_startPoints]; exact ht) < w.length := by
  rw [getElem_startPoints w t ht]
  have hsplit : timestepFactors w =
      (timestepFactors w).take t ++ (timestepFactors w).drop t :=
    (List.take_append_drop t _).symm
  have hlen : w.length =
      ((timestepFactors w).take t).flatten.length +
        ((timestepFactors w).drop t).flatten.length := by
    conv_lhs => rw [← flatten_timestepFactors w, hsplit, List.flatten_append, List.length_append]
  have hdrop_pos : 0 < ((timestepFactors w).drop t).flatten.length := by
    rw [List.drop_eq_getElem_cons ht, List.flatten_cons, List.length_append]
    have hne : (timestepFactors w)[t] ≠ [] := mem_timestepFactors_ne_nil (List.getElem_mem ht)
    have hpos : 0 < ((timestepFactors w)[t]).length := List.length_pos_of_ne_nil hne
    omega
  omega

/-- Consecutive timestep factors `t, t+1, ..., t+k-1` concatenate to the contiguous subword
`w.drop S_t |>.take (S_{t+k} - S_t)`. -/
theorem flatten_slice_timestepFactors [DecidableEq V] (w : List V) (t k : ℕ) :
    (((timestepFactors w).drop t).take k).flatten =
      (w.drop ((timestepFactors w).take t).flatten.length).take
        (((timestepFactors w).drop t).take k).flatten.length := by
  set a := ((timestepFactors w).take t).flatten
  set b := (((timestepFactors w).drop t).take k).flatten
  set c := (((timestepFactors w).drop t).drop k).flatten
  have hsplit : w = a ++ (b ++ c) := by
    rw [← flatten_timestepFactors w]
    rw [← List.flatten_append, ← List.flatten_append, List.take_append_drop,
      List.take_append_drop]
  rw [hsplit, List.drop_left, List.take_left]

/-- Every element in the `t`-th timestep factor appears at a valid index in `w` within
`[startPoints[t], startPoints[t] + factor.length)`. -/
theorem exists_index_of_mem_timestepFactor [DecidableEq V] (w : List V) {t : ℕ}
    (ht : t < (timestepFactors w).length) {x : V} (hx : x ∈ (timestepFactors w)[t]) :
    ∃ (p : ℕ) (hp : p < w.length),
      ((timestepFactors w).take t).flatten.length ≤ p ∧
      p < ((timestepFactors w).take (t + 1)).flatten.length ∧
      w[p]'hp = x := by
  obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem hx
  set fs := timestepFactors w
  set pre := (fs.take t).flatten
  set mid := fs[t]'ht
  set suf := (fs.drop (t + 1)).flatten
  have hsplit : w = pre ++ (mid ++ suf) := by
    have h1 : fs = fs.take t ++ mid :: fs.drop (t + 1) := by
      have hdrop : fs.drop t = mid :: fs.drop (t + 1) := List.drop_eq_getElem_cons ht
      rw [← hdrop, List.take_append_drop]
    have hflat : w = fs.flatten := (flatten_timestepFactors w).symm
    rw [hflat, h1, List.flatten_append, List.flatten_cons]
  have htake1 : (fs.take (t + 1)).flatten.length = pre.length + mid.length := by
    rw [List.take_succ_eq_append_getElem ht, List.flatten_append, List.flatten_singleton,
      List.length_append]
  have hp : pre.length + r < w.length := by
    rw [hsplit, List.length_append, List.length_append]
    omega
  refine ⟨pre.length + r, hp, by omega, by omega, ?_⟩
  have hidx : pre.length + r < (pre ++ (mid ++ suf)).length := by
    rw [← hsplit]; exact hp
  have hget : w[pre.length + r]'hp = (pre ++ (mid ++ suf))[pre.length + r]'hidx := by
    simp [hsplit]
  rw [hget, List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hr, hrx]

/-- Conversely, every position `p < w.length` belongs to a unique timestep factor `t`. -/
theorem exists_timestepFactor_of_index [DecidableEq V] (w : List V) {p : ℕ} (hp : p < w.length) :
    ∃ (t : ℕ) (ht : t < (timestepFactors w).length),
      ((timestepFactors w).take t).flatten.length ≤ p ∧
      p < ((timestepFactors w).take (t + 1)).flatten.length ∧
      w[p]'hp ∈ (timestepFactors w)[t] := by
  have hgen : ∀ (fs : List (List V)) (q : ℕ) (hq : q < fs.flatten.length),
      ∃ (t : ℕ) (ht : t < fs.length),
        (fs.take t).flatten.length ≤ q ∧
        q < (fs.take (t + 1)).flatten.length ∧
        fs.flatten[q]'hq ∈ fs[t]'ht := by
    intro fs
    induction fs with
    | nil => intro q hq; simp at hq
    | cons f rest ih =>
      intro q hq
      have hq_len : q < f.length + rest.flatten.length := by
        simpa [List.flatten_cons, List.length_append] using hq
      by_cases hqf : q < f.length
      · refine ⟨0, Nat.succ_pos _, by simp, by simp [hqf], ?_⟩
        have heq : (f :: rest).flatten[q]'hq = f[q]'hqf := by
          simp only [List.flatten_cons, List.getElem_append_left hqf]
        rw [heq]
        exact List.getElem_mem hqf
      · have hq' : q - f.length < rest.flatten.length := by omega
        obtain ⟨t', ht', hle, hlt, hmem⟩ := ih (q - f.length) hq'
        refine ⟨t' + 1, Nat.succ_lt_succ ht', ?_, ?_, ?_⟩
        · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
          omega
        · simp only [List.take_succ_cons, List.flatten_cons, List.length_append]
          omega
        · have heq : (f :: rest).flatten[q]'hq = rest.flatten[q - f.length]'hq' := by
            simp only [List.flatten_cons]
            exact List.getElem_append_right (Nat.not_lt.mp hqf)
          rw [heq]
          simpa using hmem
  have hp' : p < (timestepFactors w).flatten.length := by simpa using hp
  obtain ⟨t, ht, hle, hlt, hmem⟩ := hgen (timestepFactors w) p hp'
  refine ⟨t, ht, hle, hlt, ?_⟩
  convert hmem using 1
  simp

end TimestepFactors

/-! ### Temporal Graphs, Word-Representable Temporal Graphs, and Temporal Walks -/

section TemporalGraphs

variable {V : Type*}

/-- A **temporal graph** $\mathcal{G} = (V, E_1, E_2, \dots, E_T)$ over vertex set `V` with
lifetime `T`, assigning an undirected snapshot `SimpleGraph V` to each timestep `t : Fin T`. -/
@[ext] structure TemporalGraph (V : Type*) where
  /-- The number of timesteps (lifetime $T$) of the temporal graph. -/
  lifetime : ℕ
  /-- The active simple graph $G_t = (V, E_t)$ at timestep `t`. -/
  snapshot : Fin lifetime → SimpleGraph V

/-- The **underlying graph** $U(\mathcal{G}) = (V, \bigcup_{t=1}^T E_t)$ of a temporal graph. -/
def TemporalGraph.underlyingGraph (G : TemporalGraph V) : SimpleGraph V :=
  ⨆ t : Fin G.lifetime, G.snapshot t

/-- Adjacency in `G.underlyingGraph` holds iff the edge is active in at least one timestep. -/
theorem TemporalGraph.underlyingGraph_adj_iff (G : TemporalGraph V) (u v : V) :
    G.underlyingGraph.Adj u v ↔ ∃ t : Fin G.lifetime, (G.snapshot t).Adj u v := by
  simp [TemporalGraph.underlyingGraph]

/-- Every snapshot of `G` is a subgraph of `G.underlyingGraph`. -/
theorem TemporalGraph.snapshot_le_underlyingGraph (G : TemporalGraph V) (t : Fin G.lifetime) :
    G.snapshot t ≤ G.underlyingGraph :=
  le_iSup G.snapshot t

/-- A temporal graph $\mathcal{G}$ is **always connected** if every snapshot $G_t$ is connected. -/
def TemporalGraph.IsAlwaysConnected (G : TemporalGraph V) : Prop :=
  ∀ t : Fin G.lifetime, (G.snapshot t).Connected

/-- Characterization of `TemporalGraph.IsAlwaysConnected`. -/
theorem TemporalGraph.isAlwaysConnected_iff (G : TemporalGraph V) :
    G.IsAlwaysConnected ↔ ∀ t : Fin G.lifetime, (G.snapshot t).Connected := Iff.rfl

/-- Every snapshot of an always-connected temporal graph is connected. -/
theorem TemporalGraph.IsAlwaysConnected.connected {G : TemporalGraph V}
    (hconn : G.IsAlwaysConnected) (t : Fin G.lifetime) : (G.snapshot t).Connected :=
  hconn t

/-- If a temporal graph is always connected and has positive lifetime, its underlying graph is
connected. -/
theorem TemporalGraph.IsAlwaysConnected.underlyingGraph_connected {G : TemporalGraph V}
    (hconn : G.IsAlwaysConnected) (hpos : 0 < G.lifetime) :
    G.underlyingGraph.Connected :=
  (hconn ⟨0, hpos⟩).mono (G.snapshot_le_underlyingGraph ⟨0, hpos⟩)

/-- The **word-representable temporal graph** $TG(w)$ represented by a word `w` over `V`:
its lifetime is the number of greedy duplicate-free timestep factors of `w`, and an edge of
`wordGraph w` is active at timestep `t` iff at least one of its endpoints appears in the `t`-th
timestep factor. -/
def wordTemporalGraph [DecidableEq V] (w : List V) : TemporalGraph V where
  lifetime := (timestepFactors w).length
  snapshot t :=
    { Adj x y :=
        (wordGraph w).Adj x y ∧
          (x ∈ (timestepFactors w)[t.val] ∨ y ∈ (timestepFactors w)[t.val])
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ (wordGraph w).loopless.irrefl _ h.1⟩ }

/-- The lifetime of `wordTemporalGraph w` equals the number of timestep factors of `w`. -/
@[simp] theorem lifetime_wordTemporalGraph [DecidableEq V] (w : List V) :
    (wordTemporalGraph w).lifetime = (timestepFactors w).length := by
  rfl

/-- Characterization of active edges at timestep `t` in `wordTemporalGraph w`. -/
theorem wordTemporalGraph_snapshot_adj_iff [DecidableEq V] (w : List V)
    (t : Fin (wordTemporalGraph w).lifetime) (x y : V) :
    ((wordTemporalGraph w).snapshot t).Adj x y ↔
      (wordGraph w).Adj x y ∧
        (x ∈ (timestepFactors w)[t.val]'(by simpa [lifetime_wordTemporalGraph] using t.isLt) ∨
          y ∈ (timestepFactors w)[t.val]'(by simpa [lifetime_wordTemporalGraph] using t.isLt)) :=
  Iff.rfl

/-- The underlying graph $U(TG(w))$ of a word-representable temporal graph equals $G(w)$. -/
@[simp] theorem underlyingGraph_wordTemporalGraph [DecidableEq V] (w : List V) :
    (wordTemporalGraph w).underlyingGraph = wordGraph w := by
  ext x y
  rw [TemporalGraph.underlyingGraph_adj_iff]
  constructor
  · rintro ⟨t, hadj, _⟩
    exact hadj
  · intro hadj
    have hx : x ∈ w := hadj.mem_left
    obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hx
    obtain ⟨t, ht, _, _, hmem⟩ := exists_timestepFactor_of_index w hp
    exact ⟨⟨t, ht⟩, hadj, Or.inl (hpx ▸ hmem)⟩

/-- A strict **temporal walk** $(e_1, t_1), \dots, (e_k, t_k)$ in a temporal graph `G`:
a sequence of `stepCount + 1` vertices and strictly increasing timesteps `time i : Fin G.lifetime`
such that each edge `(vertex i, vertex (i+1))` is active at timestep `time i`. -/
structure TemporalWalk (G : TemporalGraph V) where
  /-- The number of edges $k$ traversed by the walk. -/
  stepCount : ℕ
  /-- The sequence of vertices visited at each step ($0, 1, \dots, k$). -/
  vertex : Fin (stepCount + 1) → V
  /-- The strictly increasing sequence of timesteps at which each edge is traversed. -/
  time : Fin stepCount → Fin G.lifetime
  /-- Strict monotonicity $t_1 < t_2 < \dots < t_k$. -/
  strictMono_time : StrictMono time
  /-- Every edge in the walk is active at its assigned timestep. -/
  adj_step : ∀ i : Fin stepCount,
    (G.snapshot (time i)).Adj (vertex i.castSucc) (vertex i.succ)

/-- The starting vertex of a temporal walk. -/
def TemporalWalk.start {G : TemporalGraph V} (W : TemporalWalk G) : V :=
  W.vertex 0

/-- The starting vertex equals `W.vertex 0`. -/
@[simp] theorem TemporalWalk.start_eq {G : TemporalGraph V} (W : TemporalWalk G) :
    W.start = W.vertex 0 := by
  rfl

/-- The ending vertex of a temporal walk. -/
def TemporalWalk.finish {G : TemporalGraph V} (W : TemporalWalk G) : V :=
  W.vertex (Fin.last W.stepCount)

/-- A temporal walk **visits** vertex `v` if `v` appears along its vertex sequence. -/
def TemporalWalk.Visits {G : TemporalGraph V} (W : TemporalWalk G) (v : V) : Prop :=
  ∃ i : Fin (W.stepCount + 1), W.vertex i = v

/-- Characterization of `TemporalWalk.Visits`. -/
theorem TemporalWalk.visits_iff {G : TemporalGraph V} (W : TemporalWalk G) (v : V) :
    W.Visits v ↔ ∃ i : Fin (W.stepCount + 1), W.vertex i = v := Iff.rfl

/-- A temporal walk **explores** `G` if it visits every vertex `v : V`. -/
def TemporalWalk.Explores {G : TemporalGraph V} (W : TemporalWalk G) : Prop :=
  ∀ v : V, W.Visits v

/-- Characterization of `TemporalWalk.Explores`. -/
theorem TemporalWalk.explores_iff {G : TemporalGraph V} (W : TemporalWalk G) :
    W.Explores ↔ ∀ v : V, W.Visits v := Iff.rfl

/-- The **length** (arrival timestep, 1-indexed) of a temporal walk: `0` if it takes no edges,
and $t_k \in [1, T]$ (the 1-indexed timestep of its final edge) otherwise. -/
def TemporalWalk.duration {G : TemporalGraph V} (W : TemporalWalk G) : ℕ :=
  if h : 0 < W.stepCount then
    (W.time ⟨W.stepCount - 1, Nat.sub_lt h Nat.zero_lt_one⟩).val + 1
  else
    0

/-- Duration formula for a temporal walk with at least one edge. -/
theorem TemporalWalk.duration_of_pos {G : TemporalGraph V} (W : TemporalWalk G)
    (h : 0 < W.stepCount) :
    W.duration = (W.time ⟨W.stepCount - 1, Nat.sub_lt h Nat.zero_lt_one⟩).val + 1 := by
  simp [TemporalWalk.duration, h]

/-- Duration of a zero-edge temporal walk is `0`. -/
theorem TemporalWalk.duration_of_eq_zero {G : TemporalGraph V} (W : TemporalWalk G)
    (h : W.stepCount = 0) : W.duration = 0 := by
  simp [TemporalWalk.duration, h]

/-- Every step index `i` of a temporal walk satisfies `(W.time i).val + 1 ≤ W.duration`. -/
theorem TemporalWalk.time_add_one_le_duration {G : TemporalGraph V} (W : TemporalWalk G)
    (i : Fin W.stepCount) : (W.time i).val + 1 ≤ W.duration := by
  have hpos : 0 < W.stepCount := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  simp only [TemporalWalk.duration, hpos, ↓reduceDIte]
  have hle : i ≤ ⟨W.stepCount - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by
    change i.val ≤ W.stepCount - 1; omega
  have hmono := W.strictMono_time.monotone hle
  exact Nat.succ_le_succ hmono

/-- The duration of any temporal walk is bounded above by the temporal graph's lifetime. -/
theorem TemporalWalk.duration_le_lifetime {G : TemporalGraph V} (W : TemporalWalk G) :
    W.duration ≤ G.lifetime := by
  unfold TemporalWalk.duration
  split_ifs with h
  · exact (W.time ⟨W.stepCount - 1, Nat.sub_lt h Nat.zero_lt_one⟩).isLt
  · exact Nat.zero_le _

/-- Strict monotonicity gives `i ≤ (W.time i).val` for every step `i`. -/
theorem TemporalWalk.index_le_time {G : TemporalGraph V} (W : TemporalWalk G)
    (i : Fin W.stepCount) : i.val ≤ (W.time i).val := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hlt : W.time ⟨i, Nat.lt_of_succ_lt hi⟩ < W.time ⟨i + 1, hi⟩ :=
      W.strictMono_time (Nat.lt_succ_self i)
    have hprev : i ≤ (W.time ⟨i, Nat.lt_of_succ_lt hi⟩).val := ih (Nat.lt_of_succ_lt hi)
    have hlt' : (W.time ⟨i, Nat.lt_of_succ_lt hi⟩).val < (W.time ⟨i + 1, hi⟩).val := hlt
    change i + 1 ≤ (W.time ⟨i + 1, hi⟩).val
    omega

/-- The number of edges in a temporal walk is at most its duration. -/
theorem TemporalWalk.stepCount_le_duration {G : TemporalGraph V} (W : TemporalWalk G) :
    W.stepCount ≤ W.duration := by
  unfold TemporalWalk.duration
  split_ifs with h
  · have hidx := W.index_le_time ⟨W.stepCount - 1, Nat.sub_lt h Nat.zero_lt_one⟩
    change W.stepCount - 1 ≤ _ at hidx
    omega
  · omega

/-- Any temporal walk exploring a finite graph visits at least `|V|` vertices, so
`Fintype.card V ≤ W.stepCount + 1`. -/
theorem TemporalWalk.card_le_stepCount_add_one [Fintype V] {G : TemporalGraph V}
    (W : TemporalWalk G) (hexp : W.Explores) :
    Fintype.card V ≤ W.stepCount + 1 := by
  have hsurj : Function.Surjective W.vertex := hexp
  have hle := Fintype.card_le_of_surjective W.vertex hsurj
  simpa using hle

/-- Any temporal walk exploring a finite graph requires at least `|V| - 1` timesteps. -/
theorem TemporalWalk.card_sub_one_le_duration [Fintype V] {G : TemporalGraph V}
    (W : TemporalWalk G) (hexp : W.Explores) :
    Fintype.card V - 1 ≤ W.duration := by
  have h1 := W.card_le_stepCount_add_one hexp
  have h2 := W.stepCount_le_duration
  omega

/-- **Problem 1**: `G` is **explorable** from starting vertex
`u` if there exists a temporal walk in `G` starting at `u` and visiting every vertex of `V`. -/
def TemporalGraph.Explorable (G : TemporalGraph V) (u : V) : Prop :=
  ∃ W : TemporalWalk G, W.start = u ∧ W.Explores

/-- Characterization of `TemporalGraph.Explorable`. -/
theorem TemporalGraph.explorable_iff (G : TemporalGraph V) (u : V) :
    G.Explorable u ↔ ∃ W : TemporalWalk G, W.start = u ∧ W.Explores := Iff.rfl

/-- `G` is **explorable within `B` timesteps** from starting vertex `u` if there exists a temporal
walk starting at `u`, visiting every vertex of `V`, and having duration at most `B`. -/
def TemporalGraph.ExplorableWithin (G : TemporalGraph V) (u : V) (B : ℕ) : Prop :=
  ∃ W : TemporalWalk G, W.start = u ∧ W.Explores ∧ W.duration ≤ B

/-- Characterization of `TemporalGraph.ExplorableWithin`. -/
theorem TemporalGraph.explorableWithin_iff (G : TemporalGraph V) (u : V) (B : ℕ) :
    G.ExplorableWithin u B ↔ ∃ W : TemporalWalk G, W.start = u ∧ W.Explores ∧ W.duration ≤ B :=
  Iff.rfl

/-- Any walk exploring `G` within `B` timesteps witnesses that `G` is explorable. -/
theorem TemporalGraph.ExplorableWithin.explorable {G : TemporalGraph V} {u : V} {B : ℕ}
    (h : G.ExplorableWithin u B) : G.Explorable u :=
  let ⟨W, hstart, hexp, _⟩ := h
  ⟨W, hstart, hexp⟩

/-- Realizing a static walk of length `L` in `G.underlyingGraph` as a `TemporalWalk` whenever
`G` contains `L` disjoint time blocks of width `P` in each of which every edge of
`G.underlyingGraph` appears at least once. -/
theorem TemporalWalk.ofStaticWalk_blocks {G : TemporalGraph V} {u v : V}
    (p : G.underlyingGraph.Walk u v) {P : ℕ}
    (hblock : ∀ (k : ℕ) (_hk : k < p.length) {a b : V}, G.underlyingGraph.Adj a b →
      ∃ (t : Fin G.lifetime), k * P ≤ t.val ∧ t.val < (k + 1) * P ∧ (G.snapshot t).Adj a b) :
    ∃ W : TemporalWalk G,
      W.start = u ∧ W.stepCount = p.length ∧
      (∀ x ∈ p.support, W.Visits x) ∧ W.duration ≤ p.length * P := by
  classical
  let vert : Fin (p.length + 1) → V := fun i ↦ p.getVert i.val
  have hadj : ∀ i : Fin p.length, G.underlyingGraph.Adj (vert i.castSucc) (vert i.succ) := by
    intro i
    simpa [vert] using p.adj_getVert_succ i.isLt
  have hchoose : ∀ i : Fin p.length,
      ∃ t : Fin G.lifetime, i.val * P ≤ t.val ∧ t.val < (i.val + 1) * P ∧
        (G.snapshot t).Adj (vert i.castSucc) (vert i.succ) :=
    fun i ↦ hblock i.val i.isLt (hadj i)
  let tfn : Fin p.length → Fin G.lifetime := fun i ↦ Classical.choose (hchoose i)
  have hspec : ∀ i : Fin p.length,
      i.val * P ≤ (tfn i).val ∧ (tfn i).val < (i.val + 1) * P ∧
        (G.snapshot (tfn i)).Adj (vert i.castSucc) (vert i.succ) :=
    fun i ↦ Classical.choose_spec (hchoose i)
  have hstrict : StrictMono tfn := by
    intro i j hij
    have hi := (hspec i).2.1
    have hj := (hspec j).1
    have hle : (i.val + 1) * P ≤ j.val * P := Nat.mul_le_mul_right P hij
    change (tfn i).val < (tfn j).val
    omega
  refine ⟨⟨p.length, vert, tfn, hstrict, fun i ↦ (hspec i).2.2⟩, ?_, rfl, ?_, ?_⟩
  · simp [TemporalWalk.start, vert]
  · intro x hx
    obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
    have hlen : p.support.length = p.length + 1 := p.length_support
    have hk' : k < p.length + 1 := hlen ▸ hk
    refine ⟨⟨k, hk'⟩, ?_⟩
    rw [← hkx]
    exact SimpleGraph.Walk.getVert_eq_support_getElem p (Nat.le_of_lt_succ hk')
  · unfold TemporalWalk.duration
    split_ifs with hpos
    · have hlt := (hspec ⟨p.length - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).2.1
      have hsub : p.length - 1 + 1 = p.length := Nat.sub_add_cancel hpos
      rw [hsub] at hlt
      exact hlt
    · exact Nat.zero_le _

/-- In any finite connected simple graph, there exists a static walk starting at any vertex `u`
that visits every vertex. -/
theorem exists_spanning_walk [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (u : V) :
    ∃ (v : V) (p : G.Walk u v), ∀ x : V, x ∈ p.support := by
  classical
  cases nonempty_fintype V
  have hgen : ∀ (S : Finset V), ∃ (v : V) (p : G.Walk u v), ∀ x ∈ S, x ∈ p.support := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨u, SimpleGraph.Walk.nil, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert a S _ ih =>
      obtain ⟨v, p, hp⟩ := ih
      obtain ⟨q⟩ := hconn v a
      refine ⟨a, p.append q, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact SimpleGraph.Walk.end_mem_support _
      · rw [SimpleGraph.Walk.support_append]
        exact List.mem_append_left _ (hp x hxS)
  obtain ⟨v, p, hp⟩ := hgen Finset.univ
  exact ⟨v, p, fun x ↦ hp x (Finset.mem_univ x)⟩

end TemporalGraphs

end Papers.arxiv_2502_07496
