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
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.Sort

import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.List.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Order.Hom.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Word Decompositions and the Extended Burrows-Wheeler Transform

Formalizes the foundational definitions of Section 2 (`sec:definition`, `main.tex:90-230`) of
*Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the Extended
Burrows-Wheeler Transform* (`arXiv:2506.04926`):

- `runs`: the run-transition count $\sum_{i=1}^{n-1} \mathbf{1}_{a_i \neq a_{i+1}}$
  (`main.tex:92`).
- `IsPeriodic`, `IsPrimitive`, `primitiveRoot`, `primitiveExp`: periodic/primitive words and
  unique primitive-root factorization (`main.tex:114`).
- `omegaStream`, `omegaStreamLt`, `omegaLe`: the $\omega$-order on finite words (`main.tex:114`),
  proved equivalent to `(u ++ v < v ++ u) ∨ (u ++ v = v ++ u ∧ |u| ≤ |v|)`.
- `rotations`, `ebwtRotations`, `ebwtMatrix`, `ebwtFirst`, `ebwt`, `rho`: the extended
  Burrows-Wheeler transform (eBWT) of a multiset of words (`main.tex:114, 222`), proved to coincide
  with `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` on singletons.
- `kRestrictedDecomps`, `minRho`, `maxRho`: $k$-restricted decompositions $\mathcal{D}_k(w)$
  (`main.tex:218, 272-274`) and their extremal eBWT run counts.
- `example_inverting_ebwt`: verification of Example 1 (`exple:inverting_ebwt`, `main.tex:116-118`).
-/

public section

namespace Papers.arxiv_2506_04926

/-! ### Number of Runs (`main.tex:92`) -/

section Runs

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The number of runs (run transitions) of a word $w = a_1 \cdots a_n$, defined as
$\sum_{i=1}^{n-1} \mathbf{1}_{a_i \neq a_{i+1}}$ (`main.tex:92`). -/
def runs : List α → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: l => (if a ≠ b then 1 else 0) + runs (b :: l)

@[simp]
theorem runs_nil : runs ([] : List α) = 0 := by rw [runs]

@[simp]
theorem runs_singleton (a : α) : runs [a] = 0 := by rw [runs]

@[simp]
theorem runs_cons_cons (a b : α) (l : List α) :
    runs (a :: b :: l) = (if a ≠ b then 1 else 0) + runs (b :: l) := by rw [runs]

/-- Characterization of `runs w` matching the explicit summation formula
$\sum_{i=1}^{n-1} \mathbf{1}_{a_i \neq a_{i+1}}$ in `main.tex:92`. -/
theorem runs_eq_sum (w : List α) :
    runs w = ∑ i ∈ Finset.range (w.length - 1),
      if h : i + 1 < w.length then (if w[i] ≠ w[i + 1] then 1 else 0) else 0 := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b l =>
      rw [runs_cons_cons, ih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ', Nat.add_comm]
      have h0 : 0 + 1 < l.length + 1 + 1 := by omega
      simp only [h0, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < l.length := Finset.mem_range.mp hi
      have h1 : i + 1 < l.length + 1 := by omega
      have h2 : i + 1 + 1 < l.length + 1 + 1 := by omega
      simp only [h1, h2, ↓reduceDIte]

/-- Splitting `runs` at an internal character. -/
theorem runs_append_cons (u : List α) (a : α) (v : List α) :
    runs (u ++ a :: v) = runs (u ++ [a]) + runs (a :: v) := by
  induction u with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y l =>
      simp only [List.cons_append, runs_cons_cons] at ih ⊢
      omega

/-- Appending two nonempty words adds at most `1` at the boundary. -/
theorem runs_append_of_ne_nil {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    runs (u ++ v) =
      runs u + (if u.getLast hu ≠ v.head hv then 1 else 0) + runs v := by
  obtain ⟨u', a, rfl⟩ : ∃ u' a, u = u' ++ [a] :=
    ⟨u.dropLast, u.getLast hu, (List.dropLast_append_getLast hu).symm⟩
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  rw [List.append_assoc, List.singleton_append, runs_append_cons, runs_cons_cons]
  simp only [List.getLast_append_singleton, List.head_cons]
  omega

/-- For any word $w$, $\texttt{runs}(w) \le |w| - 1$. -/
theorem runs_le_length_sub_one (w : List α) : runs w ≤ w.length - 1 := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b l =>
      simp only [runs_cons_cons, List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- A constant repetition of a single letter has zero run transitions. -/
@[simp]
theorem runs_replicate (n : ℕ) (a : α) : runs (List.replicate n a) = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ, List.replicate_succ, runs_cons_cons]
      simp [← List.replicate_succ, ih]

/-- If a word contains two distinct characters, then `runs w ≥ 1`. -/
theorem runs_pos_of_mem_ne {w : List α} {a b : α} (ha : a ∈ w) (hb : b ∈ w) (hab : a ≠ b) :
    0 < runs w := by
  induction w with
  | nil => simp at ha
  | cons x t ih =>
    cases t with
    | nil =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
    | cons y l =>
      rw [runs_cons_cons]
      by_cases hxy : x = y
      · subst hxy
        have ha' : a ∈ x :: l := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact List.mem_cons_self
          · exact h
        have hb' : b ∈ x :: l := by
          rcases List.mem_cons.mp hb with rfl | h
          · exact List.mem_cons_self
          · exact h
        have := ih ha' hb'
        omega
      · simp [hxy]

/-- An injective map on the alphabet preserves `runs`. -/
theorem runs_map_injective {f : α → β} (hf : Function.Injective f) (w : List α) :
    runs (w.map f) = runs w := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b l =>
      simp only [List.map_cons, runs_cons_cons] at ih ⊢
      simp [hf.ne_iff, ih]

/-- Deleting a single letter from a word can only decrease `runs`, and by at most `2`. -/
theorem runs_eraseIdx_le (w : List α) (i : ℕ) :
    runs (w.eraseIdx i) ≤ runs w ∧ runs w - runs (w.eraseIdx i) ≤ 2 := by
  induction w generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero =>
      cases t with
      | nil => simp
      | cons b l =>
        simp only [List.eraseIdx_cons_zero, runs_cons_cons]
        split_ifs <;> omega
    | succ j =>
      cases t with
      | nil => simp
      | cons b l =>
        cases j with
        | zero =>
          cases l with
          | nil =>
            simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, runs_singleton,
              runs_cons_cons]
            split_ifs <;> omega
          | cons c l' =>
            simp only [List.eraseIdx_cons_succ, List.eraseIdx_cons_zero, runs_cons_cons]
            by_cases hab : a = b
            · subst hab
              by_cases hbc : a = c
              · subst hbc; simp
              · simp [hbc]
            · by_cases hbc : b = c
              · subst hbc; simp [hab]
              · by_cases hac : a = c
                · subst hac
                  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, hab,
                    not_false_eq_true, hbc]
                  omega
                · simp [hab, hbc, hac]
        | succ k =>
          have hih := ih (k + 1)
          simp only [List.eraseIdx_cons_succ, runs_cons_cons] at hih ⊢
          omega

/-- Duplicating an element adjacent to an equal element does not change `runs`. -/
theorem runs_insert_dup (u : List α) (a : α) (v : List α) :
    runs (u ++ a :: a :: v) = runs (u ++ a :: v) := by
  rw [runs_append_cons u a (a :: v), runs_cons_cons, runs_append_cons u a v]
  simp

end Runs

/-! ### Periodic Words, Primitive Root, and $\omega$-Order (`main.tex:114`) -/

section PrimitiveAndOmega

variable {α : Type*}

/-- Power of a word: $v^n$ as the $n$-fold concatenation of $v$. -/
def wordPow (v : List α) (n : ℕ) : List α :=
  (List.replicate n v).flatten

@[simp]
theorem wordPow_zero (v : List α) : wordPow v 0 = [] := by simp [wordPow]

@[simp]
theorem wordPow_one (v : List α) : wordPow v 1 = v := by simp [wordPow]

theorem wordPow_succ (v : List α) (n : ℕ) : wordPow v (n + 1) = v ++ wordPow v n := by
  simp [wordPow, List.replicate_succ]

theorem wordPow_add (v : List α) (m n : ℕ) :
    wordPow v (m + n) = wordPow v m ++ wordPow v n := by
  rw [wordPow, wordPow, wordPow, List.replicate_add, List.flatten_append]

theorem wordPow_mul (v : List α) (m n : ℕ) :
    wordPow (wordPow v m) n = wordPow v (n * m) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, ih, Nat.succ_mul, Nat.add_comm (k * m), wordPow_add]

@[simp]
theorem length_wordPow (v : List α) (n : ℕ) : (wordPow v n).length = n * v.length := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [wordPow_succ, List.length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem wordPow_ne_nil {v : List α} {n : ℕ} (hv : v ≠ []) (hn : 0 < n) :
    wordPow v n ≠ [] := by
  intro h
  have := congrArg List.length h
  rw [length_wordPow, List.length_nil] at this
  have hv' : 0 < v.length := List.length_pos_iff.mpr hv
  exact Nat.ne_of_gt (Nat.mul_pos hn hv') this

theorem getElem_wordPow (v : List α) (n i : ℕ) (hi : i < (wordPow v n).length) :
    (wordPow v n)[i] = v[i % v.length]'(by
      have hlen : 0 < v.length := by
        rw [length_wordPow] at hi
        exact Nat.pos_of_ne_zero fun h => by simp [h] at hi
      exact Nat.mod_lt i hlen) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ k ih =>
    have hv : 0 < v.length := by
      rw [length_wordPow] at hi
      exact Nat.pos_of_ne_zero fun h => by simp [h] at hi
    simp only [wordPow_succ] at hi ⊢
    by_cases hlt : i < v.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      rw [ih (i - v.length) (by rw [List.length_append] at hi; omega)]
      congr 1
      rw [← Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt)]

/-- A word $w$ is *periodic* if $w = v^n$ for some word $v$ and integer $n \ge 2$
(`main.tex:114`). -/
def IsPeriodic (w : List α) : Prop :=
  ∃ v : List α, ∃ n : ℕ, 2 ≤ n ∧ w = wordPow v n

theorem isPeriodic_iff {w : List α} :
    IsPeriodic w ↔ ∃ v : List α, ∃ n : ℕ, 2 ≤ n ∧ w = wordPow v n := by
  rw [IsPeriodic]

/-- A nonempty word $w$ is *primitive* if it is not periodic (`main.tex:114`). -/
def IsPrimitive (w : List α) : Prop :=
  w ≠ [] ∧ ¬ IsPeriodic w

theorem isPrimitive_iff {w : List α} : IsPrimitive w ↔ w ≠ [] ∧ ¬ IsPeriodic w := by
  rw [IsPrimitive]

/-- Two commuting nonempty words share a common nonempty root (Lyndon-Schützenberger). -/
theorem exists_wordPow_of_append_comm :
    ∀ (u v : List α), u ≠ [] → v ≠ [] → u ++ v = v ++ u →
      ∃ z : List α, z ≠ [] ∧ (∃ a : ℕ, 1 ≤ a ∧ u = wordPow z a) ∧
        (∃ b : ℕ, 1 ≤ b ∧ v = wordPow z b) := by
  intro u v
  induction hsum : u.length + v.length using Nat.strong_induction_on generalizing u v with
  | ind m ih =>
    intro hu hv hcomm
    rcases lt_trichotomy u.length v.length with hlt | heq | hgt
    · have htake : v.take u.length = u := by
        have h1 := congrArg (List.take u.length) hcomm
        simpa [List.take_append_of_le_length, le_of_lt hlt] using h1.symm
      set v' := v.drop u.length with hv'_def
      have hv_eq : v = u ++ v' := by rw [← htake, List.take_append_drop]
      have hv'_ne : v' ≠ [] := by
        intro h
        have := congrArg List.length hv_eq
        simp [h] at this
        omega
      have hcomm' : u ++ v' = v' ++ u := by
        have h1 : u ++ (u ++ v') = u ++ (v' ++ u) := by
          rw [← hv_eq, hcomm, hv_eq, List.append_assoc]
        exact List.append_cancel_left h1
      have hlen' : u.length + v'.length < m := by
        have := congrArg List.length hv_eq
        rw [List.length_append] at this
        have hu_pos : 0 < u.length := List.length_pos_iff.mpr hu
        omega
      obtain ⟨z, hz, ⟨a, ha, rfl⟩, ⟨b, hb, hv'z⟩⟩ := ih _ hlen' u v' rfl hu hv'_ne hcomm'
      refine ⟨z, hz, ⟨a, ha, rfl⟩, ⟨a + b, by omega, ?_⟩⟩
      rw [hv_eq, hv'z, wordPow_add]
    · have huv : u = v := by
        have h1 := congrArg (List.take u.length) hcomm
        simpa [heq] using h1
      subst huv
      exact ⟨u, hu, ⟨1, le_rfl, (wordPow_one u).symm⟩, ⟨1, le_rfl, (wordPow_one u).symm⟩⟩
    · have htake : u.take v.length = v := by
        have h1 := congrArg (List.take v.length) hcomm
        simpa [List.take_append_of_le_length, le_of_lt hgt] using h1
      set u' := u.drop v.length with hu'_def
      have hu_eq : u = v ++ u' := by rw [← htake, List.take_append_drop]
      have hu'_ne : u' ≠ [] := by
        intro h
        have := congrArg List.length hu_eq
        simp [h] at this
        omega
      have hcomm' : u' ++ v = v ++ u' := by
        have h1 : v ++ (u' ++ v) = v ++ (v ++ u') := by
          rw [← List.append_assoc, ← hu_eq, hcomm, hu_eq]
        exact List.append_cancel_left h1
      have hlen' : u'.length + v.length < m := by
        have := congrArg List.length hu_eq
        rw [List.length_append] at this
        have hv_pos : 0 < v.length := List.length_pos_iff.mpr hv
        omega
      obtain ⟨z, hz, ⟨a, ha, hu'z⟩, ⟨b, hb, rfl⟩⟩ := ih _ hlen' u' v rfl hu'_ne hv hcomm'
      refine ⟨z, hz, ⟨b + a, by omega, ?_⟩, ⟨b, hb, rfl⟩⟩
      rw [hu_eq, hu'z, wordPow_add]

/-- The infinite periodic stream $w^\omega = w \cdot w \cdot w \cdots$ for nonempty $w$
(`main.tex:114`). -/
def omegaStream (w : List α) (hw : w ≠ []) (i : ℕ) : α :=
  w[i % w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hw))

theorem omegaStream_eq_getElem (w : List α) (hw : w ≠ []) (i : ℕ) :
    omegaStream w hw i = w[i % w.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hw)) := by
  rw [omegaStream]

theorem omegaStream_periodic (w : List α) (hw : w ≠ []) (i : ℕ) :
    omegaStream w hw (i + w.length) = omegaStream w hw i := by
  simp [omegaStream]

theorem omegaStream_wordPow (v : List α) (hv : v ≠ []) {n : ℕ} (hn : 0 < n) :
    omegaStream (wordPow v n) (wordPow_ne_nil hv hn) = omegaStream v hv := by
  funext i
  simp only [omegaStream]
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  rw [getElem_wordPow]
  congr 1
  rw [length_wordPow, Nat.mod_mul_left_mod]

/-- Two nonempty words generate the same infinite stream $u^\omega = v^\omega$ if and only if
they commute under concatenation ($uv = vu$). -/
theorem omegaStream_eq_iff_append_comm {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    omegaStream u hu = omegaStream v hv ↔ u ++ v = v ++ u := by
  constructor
  · intro heq
    refine List.ext_getElem (by simp [Nat.add_comm]) fun i hi1 hi2 => ?_
    have huv : (u ++ v)[i] = omegaStream u hu i := by
      by_cases hiu : i < u.length
      · rw [List.getElem_append_left hiu, omegaStream]
        congr 1
        exact (Nat.mod_eq_of_lt hiu).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiu)]
        have hiv : i - u.length < v.length := by rw [List.length_append] at hi1; omega
        have h1 : v[i - u.length] = omegaStream v hv (i - u.length) := by
          simp only [omegaStream]
          congr 1
          exact (Nat.mod_eq_of_lt hiv).symm
        rw [h1, ← heq, ← omegaStream_periodic u hu (i - u.length),
          Nat.sub_add_cancel (Nat.le_of_not_lt hiu)]
    have hvu : (v ++ u)[i] = omegaStream v hv i := by
      by_cases hiv : i < v.length
      · rw [List.getElem_append_left hiv, omegaStream]
        congr 1
        exact (Nat.mod_eq_of_lt hiv).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hiv)]
        have hiu : i - v.length < u.length := by rw [List.length_append] at hi2; omega
        have h1 : u[i - v.length] = omegaStream u hu (i - v.length) := by
          simp only [omegaStream]
          congr 1
          exact (Nat.mod_eq_of_lt hiu).symm
        rw [h1, heq, ← omegaStream_periodic v hv (i - v.length),
          Nat.sub_add_cancel (Nat.le_of_not_lt hiv)]
    rw [huv, hvu, heq]
  · intro hcomm
    obtain ⟨z, hz, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := exists_wordPow_of_append_comm u v hu hv hcomm
    rw [omegaStream_wordPow z hz ha, omegaStream_wordPow z hz hb]

/-- Unique primitive-root factorization (`main.tex:114`, Lothaire 1997): every nonempty word $w$
has a unique primitive word $v = \mathrm{root}(w)$ and integer $k = \exp(w) \ge 1$ with
$w = v^k$. -/
theorem existsUnique_primitiveRoot_exp {w : List α} (hw : w ≠ []) :
    ∃! p : List α × ℕ, IsPrimitive p.1 ∧ w = wordPow p.1 p.2 := by
  classical
  have hex : ∃ p : List α × ℕ, IsPrimitive p.1 ∧ w = wordPow p.1 p.2 := by
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      by_cases hper : IsPeriodic w
      · obtain ⟨v, k, hk, hwv⟩ := hper
        have hv_ne : v ≠ [] := by
          intro h
          rw [h] at hwv
          have := congrArg List.length hwv
          rw [length_wordPow, List.length_nil, Nat.mul_zero, List.length_eq_zero_iff] at this
          exact hw this
        have hv_lt : v.length < n := by
          have := congrArg List.length hwv
          rw [length_wordPow, hlen] at this
          have hvpos : 0 < v.length := List.length_pos_iff.mpr hv_ne
          nlinarith
        obtain ⟨⟨r, e⟩, hr, hvr⟩ := ih v.length hv_lt hv_ne rfl
        exact ⟨⟨r, k * e⟩, hr, by rw [hwv, hvr, wordPow_mul]⟩
      · exact ⟨⟨w, 1⟩, ⟨hw, hper⟩, (wordPow_one w).symm⟩
  obtain ⟨⟨v, k⟩, hv, hwk⟩ := hex
  refine ⟨⟨v, k⟩, ⟨hv, hwk⟩, ?_⟩
  rintro ⟨u, m⟩ ⟨hu, hwm⟩
  have hkpos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, wordPow_zero] at hwk
    exact hw hwk
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, wordPow_zero] at hwm
    exact hw hwm
  have hstream : omegaStream u hu.1 = omegaStream v hv.1 := by
    have h1 := omegaStream_wordPow u hu.1 hmpos
    have h2 := omegaStream_wordPow v hv.1 hkpos
    rw [← h1, ← h2]
    congr 1
    exact hwm.symm.trans hwk
  have hcomm : u ++ v = v ++ u := (omegaStream_eq_iff_append_comm hu.1 hv.1).mp hstream
  obtain ⟨z, hz, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩ := exists_wordPow_of_append_comm u v hu.1 hv.1 hcomm
  have ha1 : a = 1 := by
    by_contra hne
    exact hu.2 ⟨z, a, by omega, rfl⟩
  have hb1 : b = 1 := by
    by_contra hne
    exact hv.2 ⟨z, b, by omega, rfl⟩
  subst ha1 hb1
  simp only [wordPow_one] at hwm hwk ⊢
  have hlen : m * z.length = k * z.length := by
    have := congrArg List.length (hwm.symm.trans hwk)
    simpa [length_wordPow] using this
  have hmk : m = k := Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.mpr hz) hlen
  exact Prod.ext rfl hmk

/-- The unique primitive root $\mathrm{root}(w)$ of a nonempty word $w$ (`main.tex:114`). -/
noncomputable def primitiveRoot (w : List α) (hw : w ≠ []) : List α :=
  (existsUnique_primitiveRoot_exp hw).choose.1

/-- The unique exponent $\exp(w)$ of a nonempty word $w$ (`main.tex:114`). -/
noncomputable def primitiveExp (w : List α) (hw : w ≠ []) : ℕ :=
  (existsUnique_primitiveRoot_exp hw).choose.2

theorem isPrimitive_primitiveRoot (w : List α) (hw : w ≠ []) :
    IsPrimitive (primitiveRoot w hw) :=
  (existsUnique_primitiveRoot_exp hw).choose_spec.1.1

theorem wordPow_primitiveRoot_primitiveExp (w : List α) (hw : w ≠ []) :
    wordPow (primitiveRoot w hw) (primitiveExp w hw) = w :=
  (existsUnique_primitiveRoot_exp hw).choose_spec.1.2.symm

theorem primitiveExp_pos (w : List α) (hw : w ≠ []) : 0 < primitiveExp w hw := by
  by_contra h
  have h0 : primitiveExp w hw = 0 := by omega
  have heq := wordPow_primitiveRoot_primitiveExp w hw
  rw [h0, wordPow_zero] at heq
  exact hw heq.symm

theorem primitiveRoot_eq_of_isPrimitive_wordPow {w v : List α} (hw : w ≠ []) (hv : IsPrimitive v)
    {k : ℕ} (h : w = wordPow v k) : primitiveRoot w hw = v ∧ primitiveExp w hw = k := by
  have huniq := (existsUnique_primitiveRoot_exp hw).choose_spec.2 (v, k) ⟨hv, h⟩
  exact ⟨congrArg Prod.fst huniq.symm, congrArg Prod.snd huniq.symm⟩

theorem primitiveRoot_eq_iff_append_comm {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    primitiveRoot u hu = primitiveRoot v hv ↔ u ++ v = v ++ u := by
  constructor
  · intro heq
    rw [← omegaStream_eq_iff_append_comm hu hv]
    have h1 := omegaStream_wordPow (primitiveRoot u hu) (isPrimitive_primitiveRoot u hu).1
      (primitiveExp_pos u hu)
    have h2 := omegaStream_wordPow (primitiveRoot v hv) (isPrimitive_primitiveRoot v hv).1
      (primitiveExp_pos v hv)
    calc omegaStream u hu
        = omegaStream (wordPow (primitiveRoot u hu) (primitiveExp u hu))
            (wordPow_ne_nil (isPrimitive_primitiveRoot u hu).1 (primitiveExp_pos u hu)) := by
              congr 1; exact (wordPow_primitiveRoot_primitiveExp u hu).symm
      _ = omegaStream (primitiveRoot u hu) (isPrimitive_primitiveRoot u hu).1 := h1
      _ = omegaStream (primitiveRoot v hv) (isPrimitive_primitiveRoot v hv).1 := by
            congr 1
      _ = omegaStream (wordPow (primitiveRoot v hv) (primitiveExp v hv))
            (wordPow_ne_nil (isPrimitive_primitiveRoot v hv).1 (primitiveExp_pos v hv)) := h2.symm
      _ = omegaStream v hv := by congr 1; exact wordPow_primitiveRoot_primitiveExp v hv
  · intro hcomm
    obtain ⟨z, hz, ⟨a, _, hua⟩, ⟨b, _, hvb⟩⟩ := exists_wordPow_of_append_comm u v hu hv hcomm
    obtain ⟨r, hr_prim, hzr⟩ := (existsUnique_primitiveRoot_exp hz).exists
    have hu' : u = wordPow r.1 (a * r.2) := by rw [hua, hzr, wordPow_mul]
    have hv' : v = wordPow r.1 (b * r.2) := by rw [hvb, hzr, wordPow_mul]
    rw [(primitiveRoot_eq_of_isPrimitive_wordPow hu hr_prim hu').1,
      (primitiveRoot_eq_of_isPrimitive_wordPow hv hr_prim hv').1]

/-- Rotating by 1 shifts the $\omega$-stream by 1. -/
theorem omegaStream_rotate_one {u : List α} (hu : u ≠ []) (i : ℕ) :
    omegaStream (u.rotate 1) (by simpa using hu) i = omegaStream u hu (i + 1) := by
  simp only [omegaStream, List.length_rotate]
  have hlen : 0 < u.length := List.length_pos_iff.mpr hu
  rw [List.getElem_rotate]
  congr 1
  simp [Nat.add_mod]

/-- Helper: if `u ++ v` and `v ++ u` agree on all indices `< i` (with `i < u.length + v.length`),
then at every `j ≤ i`, `(u ++ v)[j] = u^ω[j]` and `(v ++ u)[j] = v^ω[j]`. -/
private theorem getElem_append_eq_omegaStream_of_agree {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    {i : ℕ} (hi : i < u.length + v.length)
    (hagree : ∀ j (hj : j < i),
      (u ++ v)[j]'(by rw [List.length_append]; omega) =
      (v ++ u)[j]'(by rw [List.length_append]; omega)) :
    ∀ j (hji : j ≤ i),
      (u ++ v)[j]'(by rw [List.length_append]; omega) = omegaStream u hu j ∧
      (v ++ u)[j]'(by rw [List.length_append]; omega) = omegaStream v hv j := by
  have hupos : 0 < u.length := List.length_pos_iff.mpr hu
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hji
    constructor
    · by_cases hju : j < u.length
      · rw [List.getElem_append_left hju, omegaStream]
        congr 1
        exact (Nat.mod_eq_of_lt hju).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hju)]
        have hjv : j - u.length < v.length := by omega
        have hlt : j - u.length < j := Nat.sub_lt (by omega) hupos
        have hprev := ih (j - u.length) hlt (by omega)
        have heq := hagree (j - u.length) (by omega)
        have h1 : v[j - u.length] = omegaStream v hv (j - u.length) := by
          simp only [omegaStream]
          congr 1
          exact (Nat.mod_eq_of_lt hjv).symm
        rw [h1, ← hprev.2, ← heq, hprev.1, ← omegaStream_periodic u hu (j - u.length),
          Nat.sub_add_cancel (Nat.le_of_not_lt hju)]
    · by_cases hjv : j < v.length
      · rw [List.getElem_append_left hjv, omegaStream]
        congr 1
        exact (Nat.mod_eq_of_lt hjv).symm
      · rw [List.getElem_append_right (Nat.le_of_not_lt hjv)]
        have hju : j - v.length < u.length := by omega
        have hlt : j - v.length < j := Nat.sub_lt (by omega) hvpos
        have hprev := ih (j - v.length) hlt (by omega)
        have heq := hagree (j - v.length) (by omega)
        have h1 : u[j - v.length] = omegaStream u hu (j - v.length) := by
          simp only [omegaStream]
          congr 1
          exact (Nat.mod_eq_of_lt hju).symm
        rw [h1, ← hprev.1, heq, hprev.2, ← omegaStream_periodic v hv (j - v.length),
          Nat.sub_add_cancel (Nat.le_of_not_lt hjv)]

variable [LinearOrder α]

/-- Strict lexicographical order on infinite periodic streams:
$u^\omega \prec_{\mathrm{lex}} v^\omega$ (`main.tex:114`). -/
def omegaStreamLt (u : List α) (hu : u ≠ []) (v : List α) (hv : v ≠ []) : Prop :=
  ∃ i : ℕ, (∀ j < i, omegaStream u hu j = omegaStream v hv j) ∧
    omegaStream u hu i < omegaStream v hv i

theorem omegaStreamLt_iff {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    omegaStreamLt u hu v hv ↔
      ∃ i : ℕ, (∀ j < i, omegaStream u hu j = omegaStream v hv j) ∧
        omegaStream u hu i < omegaStream v hv i := by
  rw [omegaStreamLt]

/-- For equal-length lists, Mathlib's `List` `<` holds iff there is a first mismatch with `<`. -/
private theorem list_lt_iff_exists_first_diff {x y : List α} (hlen : x.length = y.length) :
    x < y ↔ ∃ i : ℕ, ∃ hi : i < x.length,
      (∀ j (hj : j < i), x[j]'(by omega) = y[j]'(by omega)) ∧
      x[i]'hi < y[i]'(by omega) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a xs ih =>
    cases y with
    | nil => simp at hlen
    | cons b ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      rw [List.cons_lt_cons_iff]
      constructor
      · rintro (hab | ⟨rfl, hlt⟩)
        · exact ⟨0, Nat.zero_lt_succ _, fun j hj => absurd hj (Nat.not_lt_zero _), hab⟩
        · obtain ⟨i, hi, hpre, hdiff⟩ := (ih hlen').mp hlt
          refine ⟨i + 1, Nat.succ_lt_succ hi, fun j hj => ?_, hdiff⟩
          cases j with
          | zero => rfl
          | succ k => exact hpre k (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨i, hi, hpre, hdiff⟩
        cases i with
        | zero => exact Or.inl hdiff
        | succ k =>
          have hab : a = b := hpre 0 (Nat.zero_lt_succ _)
          refine Or.inr ⟨hab, (ih hlen').mpr ?_⟩
          refine ⟨k, Nat.lt_of_succ_lt_succ hi, fun j hj => ?_, hdiff⟩
          exact hpre (j + 1) (Nat.succ_lt_succ hj)

/-- Strict $\omega$-stream order equals lexicographical comparison of `u ++ v` and `v ++ u`. -/
theorem omegaStreamLt_iff_append_lt {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    omegaStreamLt u hu v hv ↔ u ++ v < v ++ u := by
  have hlen : (u ++ v).length = (v ++ u).length := by simp [Nat.add_comm]
  rw [list_lt_iff_exists_first_diff hlen]
  constructor
  · rintro ⟨i, hpre, hlt⟩
    have hi_lt : i < (u ++ v).length := by
      by_contra hge
      rw [List.length_append] at hge
      have hcomm : u ++ v = v ++ u := by
        refine List.ext_getElem (by simp [Nat.add_comm]) fun k hk1 hk2 => ?_
        have hk_lt : k < i := by rw [List.length_append] at hk1; omega
        have h1 : ∀ j < u.length + v.length, omegaStream u hu j = omegaStream v hv j :=
          fun j hj => hpre j (by omega)
        have hstep : ∀ m (hmk : m ≤ k),
            (u ++ v)[m]'(by omega) = omegaStream u hu m ∧
            (v ++ u)[m]'(by omega) = omegaStream v hv m := by
          intro m hmk
          constructor
          · by_cases hmu : m < u.length
            · rw [List.getElem_append_left hmu, omegaStream]
              congr 1; exact (Nat.mod_eq_of_lt hmu).symm
            · rw [List.getElem_append_right (Nat.le_of_not_lt hmu)]
              have hmv : m - u.length < v.length := by rw [List.length_append] at hk1; omega
              have h2 : v[m - u.length] = omegaStream v hv (m - u.length) := by
                simp only [omegaStream]; congr 1; exact (Nat.mod_eq_of_lt hmv).symm
              rw [h2, ← h1 (m - u.length) (by rw [List.length_append] at hk1; omega),
                ← omegaStream_periodic u hu (m - u.length),
                Nat.sub_add_cancel (Nat.le_of_not_lt hmu)]
          · by_cases hmv : m < v.length
            · rw [List.getElem_append_left hmv, omegaStream]
              congr 1; exact (Nat.mod_eq_of_lt hmv).symm
            · rw [List.getElem_append_right (Nat.le_of_not_lt hmv)]
              have hmu : m - v.length < u.length := by rw [List.length_append] at hk2; omega
              have h2 : u[m - v.length] = omegaStream u hu (m - v.length) := by
                simp only [omegaStream]; congr 1; exact (Nat.mod_eq_of_lt hmu).symm
              rw [h2, h1 (m - v.length) (by rw [List.length_append] at hk2; omega),
                ← omegaStream_periodic v hv (m - v.length),
                Nat.sub_add_cancel (Nat.le_of_not_lt hmv)]
        rw [(hstep k le_rfl).1, (hstep k le_rfl).2, hpre k hk_lt]
      have hstr := (omegaStream_eq_iff_append_comm hu hv).mpr hcomm
      exact lt_irrefl _ (hstr ▸ hlt)
    have hstep : ∀ m (hmi : m ≤ i),
        (u ++ v)[m]'(by omega) = omegaStream u hu m ∧
        (v ++ u)[m]'(by omega) = omegaStream v hv m := by
      intro m hmi
      constructor
      · by_cases hmu : m < u.length
        · rw [List.getElem_append_left hmu, omegaStream]
          congr 1; exact (Nat.mod_eq_of_lt hmu).symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hmu)]
          have hmv : m - u.length < v.length := by rw [List.length_append] at hi_lt; omega
          have h2 : v[m - u.length] = omegaStream v hv (m - u.length) := by
            simp only [omegaStream]; congr 1; exact (Nat.mod_eq_of_lt hmv).symm
          have hlt' : m - u.length < i := by
            have := List.length_pos_iff.mpr hu; omega
          rw [h2, ← hpre (m - u.length) hlt', ← omegaStream_periodic u hu (m - u.length),
            Nat.sub_add_cancel (Nat.le_of_not_lt hmu)]
      · by_cases hmv : m < v.length
        · rw [List.getElem_append_left hmv, omegaStream]
          congr 1; exact (Nat.mod_eq_of_lt hmv).symm
        · rw [List.getElem_append_right (Nat.le_of_not_lt hmv)]
          have hmu : m - v.length < u.length := by rw [List.length_append] at hi_lt; omega
          have h2 : u[m - v.length] = omegaStream u hu (m - v.length) := by
            simp only [omegaStream]; congr 1; exact (Nat.mod_eq_of_lt hmu).symm
          have hlt' : m - v.length < i := by
            have := List.length_pos_iff.mpr hv; omega
          rw [h2, hpre (m - v.length) hlt', ← omegaStream_periodic v hv (m - v.length),
            Nat.sub_add_cancel (Nat.le_of_not_lt hmv)]
    refine ⟨i, hi_lt, fun j hj => ?_, ?_⟩
    · rw [(hstep j (le_of_lt hj)).1, (hstep j (le_of_lt hj)).2, hpre j hj]
    · rw [(hstep i le_rfl).1, (hstep i le_rfl).2]; exact hlt
  · rintro ⟨i, hi, hpre, hlt⟩
    rw [List.length_append] at hi
    have hstep := getElem_append_eq_omegaStream_of_agree hu hv hi (fun j hj => hpre j hj)
    refine ⟨i, fun j hj => ?_, ?_⟩
    · rw [← (hstep j (le_of_lt hj)).1, ← (hstep j (le_of_lt hj)).2, hpre j hj]
    · rw [← (hstep i le_rfl).1, ← (hstep i le_rfl).2]; exact hlt

/-- The $\omega$-order $\preceq_\omega$ on words (`main.tex:114`). On nonempty words this coincides
with comparing infinite periodic extensions $u^\omega$ lexicographically, breaking ties by
length (equivalently exponent $\exp(u) \le \exp(v)$). -/
def omegaLe (u v : List α) : Prop :=
  u ++ v < v ++ u ∨ (u ++ v = v ++ u ∧ u.length ≤ v.length)

theorem omegaLe_iff {u v : List α} :
    omegaLe u v ↔ u ++ v < v ++ u ∨ (u ++ v = v ++ u ∧ u.length ≤ v.length) := by
  rw [omegaLe]

theorem omegaLe_nil_iff {u : List α} : omegaLe u [] ↔ u = [] := by
  constructor
  · rintro (hlt | ⟨_, hlen⟩)
    · simp at hlt
    · simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
      exact hlen
  · rintro rfl; exact Or.inr ⟨rfl, le_rfl⟩

instance instDecidableRelOmegaLe : DecidableRel (omegaLe (α := α)) := fun u v =>
  inferInstanceAs (Decidable (u ++ v < v ++ u ∨ (u ++ v = v ++ u ∧ u.length ≤ v.length)))

/-- Faithfulness check: on nonempty words, `omegaLe` matches the exact $\omega$-order definition
in `main.tex:114` using `primitiveRoot`, `primitiveExp`, and `omegaStreamLt`. -/
theorem omegaLe_iff_root_exp_omegaStream {u v : List α} (hu : u ≠ []) (hv : v ≠ []) :
    omegaLe u v ↔
      (primitiveRoot u hu = primitiveRoot v hv ∧ primitiveExp u hu ≤ primitiveExp v hv) ∨
      (primitiveRoot u hu ≠ primitiveRoot v hv ∧ omegaStreamLt u hu v hv) := by
  rw [omegaLe, ← omegaStreamLt_iff_append_lt hu hv, ← primitiveRoot_eq_iff_append_comm hu hv]
  constructor
  · rintro (hlt | ⟨hroot, hlen⟩)
    · refine Or.inr ⟨?_, hlt⟩
      intro hroot
      have hcomm := (primitiveRoot_eq_iff_append_comm hu hv).mp hroot
      have hstr := (omegaStream_eq_iff_append_comm hu hv).mpr hcomm
      obtain ⟨i, _, hi⟩ := hlt
      exact lt_irrefl _ (hstr ▸ hi)
    · refine Or.inl ⟨hroot, ?_⟩
      have hlu : u.length = primitiveExp u hu * (primitiveRoot u hu).length := by
        rw [← length_wordPow, wordPow_primitiveRoot_primitiveExp]
      have hlv : v.length = primitiveExp v hv * (primitiveRoot v hv).length := by
        rw [← length_wordPow, wordPow_primitiveRoot_primitiveExp]
      rw [hlu, hlv, hroot] at hlen
      exact Nat.le_of_mul_le_mul_right hlen
        (List.length_pos_iff.mpr (isPrimitive_primitiveRoot v hv).1)
  · rintro (⟨hroot, hexp⟩ | ⟨_, hlt⟩)
    · refine Or.inr ⟨hroot, ?_⟩
      have hlu : u.length = primitiveExp u hu * (primitiveRoot u hu).length := by
        rw [← length_wordPow, wordPow_primitiveRoot_primitiveExp]
      have hlv : v.length = primitiveExp v hv * (primitiveRoot v hv).length := by
        rw [← length_wordPow, wordPow_primitiveRoot_primitiveExp]
      rw [hlu, hlv, hroot]
      exact Nat.mul_le_mul_right _ hexp
    · exact Or.inl hlt

private theorem omegaStreamLt_trans {u v w : List α} (hu : u ≠ []) (hv : v ≠ []) (hw : w ≠ [])
    (huv : omegaStreamLt u hu v hv) (hvw : omegaStreamLt v hv w hw) :
    omegaStreamLt u hu w hw := by
  obtain ⟨i, hi_eq, hi_lt⟩ := huv
  obtain ⟨j, hj_eq, hj_lt⟩ := hvw
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k (lt_trans hk hij)), ?_⟩
    rw [← hj_eq i hij]; exact hi_lt
  · refine ⟨i, fun k hk => (hi_eq k hk).trans (hj_eq k hk), lt_trans hi_lt hj_lt⟩
  · refine ⟨j, fun k hk => (hi_eq k (lt_trans hk hji)).trans (hj_eq k hk), ?_⟩
    rw [hi_eq j hji]; exact hj_lt

theorem omegaLe_refl (u : List α) : omegaLe u u :=
  Or.inr ⟨rfl, le_rfl⟩

theorem omegaLe_trans {u v w : List α} (huv : omegaLe u v) (hvw : omegaLe v w) :
    omegaLe u w := by
  rcases eq_or_ne u [] with rfl | hu
  · exact Or.inr ⟨by simp, Nat.zero_le _⟩
  rcases eq_or_ne v [] with rfl | hv
  · rcases huv with hlt | ⟨_, hlen⟩
    · simp at hlt
    · simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
      exact absurd hlen hu
  rcases eq_or_ne w [] with rfl | hw
  · rcases hvw with hlt | ⟨_, hlen⟩
    · simp at hlt
    · simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
      exact absurd hlen hv
  rcases huv with huv_lt | ⟨huv_eq, huv_len⟩
  · rcases hvw with hvw_lt | ⟨hvw_eq, _⟩
    · exact Or.inl ((omegaStreamLt_iff_append_lt hu hw).mp
        (omegaStreamLt_trans hu hv hw
          ((omegaStreamLt_iff_append_lt hu hv).mpr huv_lt)
          ((omegaStreamLt_iff_append_lt hv hw).mpr hvw_lt)))
    · have hstr := (omegaStream_eq_iff_append_comm hv hw).mpr hvw_eq
      obtain ⟨i, hpre, hi⟩ := (omegaStreamLt_iff_append_lt hu hv).mpr huv_lt
      exact Or.inl ((omegaStreamLt_iff_append_lt hu hw).mp ⟨i, fun j hj => by
        rw [hpre j hj, hstr], by rwa [← hstr]⟩)
  · rcases hvw with hvw_lt | ⟨hvw_eq, hvw_len⟩
    · have hstr := (omegaStream_eq_iff_append_comm hu hv).mpr huv_eq
      obtain ⟨i, hpre, hi⟩ := (omegaStreamLt_iff_append_lt hv hw).mpr hvw_lt
      exact Or.inl ((omegaStreamLt_iff_append_lt hu hw).mp ⟨i, fun j hj => by
        rw [hstr, hpre j hj], by rwa [hstr]⟩)
    · have hstr1 := (omegaStream_eq_iff_append_comm hu hv).mpr huv_eq
      have hstr2 := (omegaStream_eq_iff_append_comm hv hw).mpr hvw_eq
      exact Or.inr ⟨(omegaStream_eq_iff_append_comm hu hw).mp (hstr1.trans hstr2),
        le_trans huv_len hvw_len⟩

theorem omegaLe_antisymm {u v : List α} (huv : omegaLe u v) (hvu : omegaLe v u) : u = v := by
  rcases huv with h1 | ⟨heq, hle1⟩
  · rcases hvu with h2 | ⟨heq, _⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd h1 (by rw [heq]; exact lt_irrefl _)
  · rcases hvu with h2 | ⟨_, hle2⟩
    · exact absurd h2 (by rw [heq]; exact lt_irrefl _)
    · have hlen : u.length = v.length := le_antisymm hle1 hle2
      have h1 := congrArg (List.take u.length) heq
      simpa [hlen] using h1

theorem omegaLe_total (u v : List α) : omegaLe u v ∨ omegaLe v u := by
  rcases lt_trichotomy (u ++ v) (v ++ u) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total u.length v.length with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

instance instIsTransOmegaLe : IsTrans (List α) (omegaLe (α := α)) where
  trans _ _ _ := omegaLe_trans

instance instAntisymmOmegaLe : Std.Antisymm (omegaLe (α := α)) where
  antisymm _ _ := omegaLe_antisymm

instance instTotalOmegaLe : Std.Total (omegaLe (α := α)) where
  total := omegaLe_total

/-- On equal-length words, `omegaLe` coincides with the lexicographical order (`main.tex:114`). -/
theorem omegaLe_iff_le_of_length_eq {u v : List α} (hlen : u.length = v.length) :
    omegaLe u v ↔ u ≤ v := by
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · rcases lt_trichotomy u v with huv | rfl | hvu
      · exact le_of_lt huv
      · exact le_rfl
      · have h2 : v ++ u < u ++ v := List.append_lt_append_of_lt_of_length_eq hvu hlen.symm u v
        exact absurd (lt_trans hlt h2) (lt_irrefl _)
    · have h1 := congrArg (List.take u.length) heq
      have huv : u = v := by simpa [hlen] using h1
      exact huv ▸ le_rfl
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact omegaLe_refl u
    · exact Or.inl (List.append_lt_append_of_lt_of_length_eq hlt hlen v u)

/-- If `u ≤_ω v` and both are nonempty, then `u.head ≤ v.head`. -/
theorem head_le_of_omegaLe {u v : List α} (hu : u ≠ []) (hv : v ≠ []) (h : omegaLe u v) :
    u.head hu ≤ v.head hv := by
  obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
  simp only [List.head_cons]
  rcases h with hlt | ⟨heq, _⟩
  · simp only [List.cons_append, List.cons_lt_cons_iff] at hlt
    rcases hlt with hab | ⟨rfl, _⟩
    · exact le_of_lt hab
    · exact le_rfl
  · simp only [List.cons_append, List.cons.injEq] at heq
    exact heq.1.le

/-- Key LF-mapping order-preservation lemma for eBWT: for nonempty words sharing the same first
character, rotating left by 1 preserves `omegaLe`. -/
theorem omegaLe_rotate_one_iff_of_head?_eq {u v : List α} (hu : u ≠ []) (hv : v ≠ [])
    (hh : u.head? = v.head?) :
    omegaLe (u.rotate 1) (v.rotate 1) ↔ omegaLe u v := by
  have hu' : u.rotate 1 ≠ [] := by simpa using hu
  have hv' : v.rotate 1 ≠ [] := by simpa using hv
  have h0 : omegaStream u hu 0 = omegaStream v hv 0 := by
    obtain ⟨a, u', rfl⟩ := List.exists_cons_of_ne_nil hu
    obtain ⟨b, v', rfl⟩ := List.exists_cons_of_ne_nil hv
    simp only [List.head?_cons, Option.some.injEq] at hh
    simp [omegaStream, hh]
  have hstream_eq :
      omegaStream (u.rotate 1) hu' = omegaStream (v.rotate 1) hv' ↔
        omegaStream u hu = omegaStream v hv := by
    constructor
    · intro h
      funext i
      cases i with
      | zero => exact h0
      | succ k =>
        have hk := congrFun h k
        rwa [omegaStream_rotate_one hu, omegaStream_rotate_one hv] at hk
    · intro h
      funext i
      rw [omegaStream_rotate_one hu, omegaStream_rotate_one hv, h]
  have hstream_lt :
      omegaStreamLt (u.rotate 1) hu' (v.rotate 1) hv' ↔ omegaStreamLt u hu v hv := by
    constructor
    · rintro ⟨i, hpre, hlt⟩
      refine ⟨i + 1, fun j hj => ?_, ?_⟩
      · cases j with
        | zero => exact h0
        | succ k =>
          have hk := hpre k (Nat.lt_of_succ_lt_succ hj)
          rwa [omegaStream_rotate_one hu, omegaStream_rotate_one hv] at hk
      · rwa [omegaStream_rotate_one hu, omegaStream_rotate_one hv] at hlt
    · rintro ⟨i, hpre, hlt⟩
      cases i with
      | zero => exact absurd hlt (by rw [h0]; exact lt_irrefl _)
      | succ k =>
        refine ⟨k, fun j hj => ?_, ?_⟩
        · rw [omegaStream_rotate_one hu, omegaStream_rotate_one hv]
          exact hpre (j + 1) (Nat.succ_lt_succ hj)
        · rw [omegaStream_rotate_one hu, omegaStream_rotate_one hv]
          exact hlt
  simp only [omegaLe, List.length_rotate, ← omegaStreamLt_iff_append_lt hu' hv',
    ← omegaStream_eq_iff_append_comm hu' hv', ← omegaStreamLt_iff_append_lt hu hv,
    ← omegaStream_eq_iff_append_comm hu hv, hstream_eq, hstream_lt]

/-- A strict order embedding on alphabets preserves `omegaLe`. -/
theorem omegaLe_map_orderEmbedding {β : Type*} [LinearOrder β] (f : α ↪o β) (u v : List α) :
    omegaLe (u.map f) (v.map f) ↔ omegaLe u v := by
  have hlt_iff : ∀ x y : List α, x.length = y.length → (x.map f < y.map f ↔ x < y) := by
    intro x y hlen
    rw [list_lt_iff_exists_first_diff (by simpa using hlen), list_lt_iff_exists_first_diff hlen]
    constructor
    · rintro ⟨i, hi, hpre, hdiff⟩
      rw [List.length_map] at hi
      refine ⟨i, hi, fun j hj => ?_, ?_⟩
      · have := hpre j hj
        simp only [List.getElem_map] at this
        exact f.injective this
      · simp only [List.getElem_map] at hdiff
        exact f.lt_iff_lt.mp hdiff
    · rintro ⟨i, hi, hpre, hdiff⟩
      refine ⟨i, by simpa using hi, fun j hj => ?_, ?_⟩
      · simp [hpre j hj]
      · simp [f.lt_iff_lt.mpr hdiff]
  have hlen : (u ++ v).length = (v ++ u).length := by simp [Nat.add_comm]
  simp only [omegaLe, ← List.map_append, List.length_map, hlt_iff _ _ hlen,
    (List.map_injective_iff.mpr f.injective).eq_iff]

end PrimitiveAndOmega

/-! ### Extended Burrows-Wheeler Transform (`main.tex:114, 222`) -/

section EBWT

variable {α : Type*}

/-- The `w.length` circular rotations of a word `w` (`main.tex:112, 114`). For `w = []` this is
`[]`; for `w ≠ []` it equals `w.cyclicPermutations`. -/
def rotations (w : List α) : List (List α) :=
  (List.range w.length).map w.rotate

@[simp]
theorem rotations_nil : rotations ([] : List α) = [] := by simp [rotations]

@[simp]
theorem length_rotations (w : List α) : (rotations w).length = w.length := by
  simp [rotations]

theorem getElem_rotations (w : List α) {i : ℕ} (hi : i < (rotations w).length) :
    (rotations w)[i]'hi = w.rotate i := by
  simp [rotations]

theorem mem_rotations_iff {w u : List α} :
    u ∈ rotations w ↔ ∃ k < w.length, w.rotate k = u := by
  simp [rotations]

theorem length_of_mem_rotations {w u : List α} (hu : u ∈ rotations w) : u.length = w.length := by
  obtain ⟨k, _, rfl⟩ := mem_rotations_iff.mp hu
  exact List.length_rotate _ _

theorem ne_nil_of_mem_rotations {w u : List α} (hu : u ∈ rotations w) : u ≠ [] := by
  obtain ⟨k, hk, rfl⟩ := mem_rotations_iff.mp hu
  intro h
  have := congrArg List.length h
  rw [List.length_rotate, List.length_nil] at this
  omega

theorem rotations_eq_cyclicPermutations {w : List α} (hw : w ≠ []) :
    rotations w = w.cyclicPermutations := by
  refine List.ext_getElem (by rw [length_rotations, List.length_cyclicPermutations_of_ne_nil w hw])
    fun i hi1 hi2 => ?_
  simp [rotations]

theorem map_rotate_one_rotations (w : List α) :
    (rotations w).map (·.rotate 1) = (rotations w).rotate 1 := by
  rcases eq_or_ne w [] with rfl | hw
  · simp
  · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp only [rotations, List.getElem_map, List.getElem_range, List.getElem_rotate,
      List.length_map, List.length_range, List.rotate_rotate]
    rw [← List.rotate_mod w (i + 1)]

theorem rotations_map {β : Type*} (f : α → β) (w : List α) :
    rotations (w.map f) = (rotations w).map (List.map f) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp [rotations, List.map_rotate]

/-- The multiset of all circular rotations of the words in a multiset `W`. -/
def ebwtRotations (W : Multiset (List α)) : Multiset (List α) :=
  W.bind fun w => (rotations w : Multiset (List α))

theorem ebwtRotations_eq_bind (W : Multiset (List α)) :
    ebwtRotations W = W.bind (fun w => (rotations w : Multiset (List α))) := by
  rw [ebwtRotations]

theorem mem_ebwtRotations_iff {W : Multiset (List α)} {u : List α} :
    u ∈ ebwtRotations W ↔ ∃ w ∈ W, u ∈ rotations w := by
  simp [ebwtRotations]

@[simp]
theorem ebwtRotations_zero : ebwtRotations (0 : Multiset (List α)) = 0 := by
  simp [ebwtRotations]

@[simp]
theorem ebwtRotations_cons (w : List α) (W : Multiset (List α)) :
    ebwtRotations (w ::ₘ W) = (rotations w : Multiset (List α)) + ebwtRotations W := by
  simp [ebwtRotations]

theorem ebwtRotations_add (A B : Multiset (List α)) :
    ebwtRotations (A + B) = ebwtRotations A + ebwtRotations B := by
  simp [ebwtRotations]

theorem card_ebwtRotations (W : Multiset (List α)) :
    (ebwtRotations W).card = (W.map List.length).sum := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons w W ih => simp [ih]

theorem ne_nil_of_mem_ebwtRotations {W : Multiset (List α)} {u : List α}
    (hu : u ∈ ebwtRotations W) : u ≠ [] := by
  rw [ebwtRotations, Multiset.mem_bind] at hu
  obtain ⟨w, _, huw⟩ := hu
  exact ne_nil_of_mem_rotations (Multiset.mem_coe.mp huw)

variable [LinearOrder α]

/-- The eBWT matrix of a multiset of strings `W`: all circular rotations of words in `W`,
sorted in ascending $\omega$-order (`main.tex:114`). -/
def ebwtMatrix (W : Multiset (List α)) : List (List α) :=
  (ebwtRotations W).sort omegaLe

theorem ebwtMatrix_eq_sort (W : Multiset (List α)) :
    ebwtMatrix W = (ebwtRotations W).sort omegaLe := by
  rw [ebwtMatrix]

/-- The first column $F$ of the eBWT matrix (`main.tex:114`). -/
def ebwtFirst (W : Multiset (List α)) : List α :=
  (ebwtMatrix W).filterMap List.head?

theorem ebwtFirst_eq_filterMap (W : Multiset (List α)) :
    ebwtFirst W = (ebwtMatrix W).filterMap List.head? := by
  rw [ebwtFirst]

/-- The extended Burrows-Wheeler transform $\texttt{ebwt}(W)$, i.e. the last column $L$ of the
eBWT matrix (`main.tex:114`). -/
def ebwt (W : Multiset (List α)) : List α :=
  (ebwtMatrix W).filterMap List.getLast?

theorem ebwt_eq_filterMap (W : Multiset (List α)) :
    ebwt W = (ebwtMatrix W).filterMap List.getLast? := by
  rw [ebwt]

/-- Shortcut $\rho(W) = \texttt{runs}(\texttt{ebwt}(W))$ (`main.tex:222`). -/
def rho (W : Multiset (List α)) : ℕ :=
  runs (ebwt W)

theorem rho_eq_runs_ebwt (W : Multiset (List α)) : rho W = runs (ebwt W) := by
  rw [rho]

@[simp]
theorem ebwtMatrix_zero : ebwtMatrix (0 : Multiset (List α)) = [] := by
  simp [ebwtMatrix]

@[simp]
theorem ebwtFirst_zero : ebwtFirst (0 : Multiset (List α)) = [] := by
  simp [ebwtFirst]

@[simp]
theorem ebwt_zero : ebwt (0 : Multiset (List α)) = [] := by
  simp [ebwt]

@[simp]
theorem rho_zero : rho (0 : Multiset (List α)) = 0 := by
  simp [rho]

theorem coe_ebwtMatrix (W : Multiset (List α)) :
    (ebwtMatrix W : Multiset (List α)) = ebwtRotations W :=
  Multiset.sort_eq _ _

theorem pairwise_ebwtMatrix (W : Multiset (List α)) :
    (ebwtMatrix W).Pairwise omegaLe :=
  Multiset.pairwise_sort _ _

theorem mem_ebwtMatrix_iff {W : Multiset (List α)} {u : List α} :
    u ∈ ebwtMatrix W ↔ u ∈ ebwtRotations W :=
  Multiset.mem_sort _

theorem ne_nil_of_mem_ebwtMatrix {W : Multiset (List α)} {u : List α}
    (hu : u ∈ ebwtMatrix W) : u ≠ [] :=
  ne_nil_of_mem_ebwtRotations (mem_ebwtMatrix_iff.mp hu)

theorem length_ebwtMatrix (W : Multiset (List α)) :
    (ebwtMatrix W).length = (W.map List.length).sum := by
  rw [ebwtMatrix, Multiset.length_sort, card_ebwtRotations]

theorem getElem?_ebwt (W : Multiset (List α)) (r : ℕ) :
    (ebwt W)[r]? = (ebwtMatrix W)[r]?.bind List.getLast? := by
  refine List.getElem?_filterMap_of_forall_isSome (fun u hu => ?_) r
  exact Option.isSome_iff_ne_none.mpr
    (mt List.getLast?_eq_none_iff.mp (ne_nil_of_mem_ebwtMatrix hu))

theorem getElem?_ebwtFirst (W : Multiset (List α)) (r : ℕ) :
    (ebwtFirst W)[r]? = (ebwtMatrix W)[r]?.bind List.head? := by
  refine List.getElem?_filterMap_of_forall_isSome (fun u hu => ?_) r
  exact Option.isSome_iff_ne_none.mpr
    (mt List.head?_eq_none_iff.mp (ne_nil_of_mem_ebwtMatrix hu))

@[simp]
theorem length_ebwt (W : Multiset (List α)) : (ebwt W).length = (ebwtMatrix W).length := by
  rw [ebwt, List.filterMap_length_eq_length.mpr]
  intro u hu
  exact Option.isSome_iff_ne_none.mpr
    (mt List.getLast?_eq_none_iff.mp (ne_nil_of_mem_ebwtMatrix hu))

@[simp]
theorem length_ebwtFirst (W : Multiset (List α)) :
    (ebwtFirst W).length = (ebwtMatrix W).length := by
  rw [ebwtFirst, List.filterMap_length_eq_length.mpr]
  intro u hu
  exact Option.isSome_iff_ne_none.mpr
    (mt List.head?_eq_none_iff.mp (ne_nil_of_mem_ebwtMatrix hu))

/-- On a singleton multiset `{w}`, the extended BWT coincides with the classical BWT
`Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast w` (`main.tex:67, 114`). -/
theorem ebwt_singleton (w : List α) :
    ebwt {w} = Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast w := by
  rcases eq_or_ne w [] with rfl | hw
  · simp [ebwt, ebwtMatrix, ebwtRotations]
  · have hmat : ebwtMatrix {w} = Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix w := by
      have hperm :
          List.Perm (ebwtMatrix {w}) (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix w) := by
        have h1 : (ebwtMatrix {w} : Multiset (List α)) = (w.cyclicPermutations : Multiset _) := by
          rw [coe_ebwtMatrix, ebwtRotations, Multiset.singleton_bind,
            rotations_eq_cyclicPermutations hw]
        have h2 : (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix w : Multiset (List α)) =
            (w.cyclicPermutations : Multiset _) :=
          Quot.sound (Cslib.Algorithms.Lean.BurrowsWheeler.bwtMatrix_perm w)
        exact Multiset.coe_eq_coe.mp (h1.trans h2.symm)
      refine hperm.eq_of_pairwise' (r := (· ≤ ·)) ?_
        (Cslib.Algorithms.Lean.BurrowsWheeler.pairwise_bwtMatrix w)
      refine (List.Pairwise.and_mem.mp (pairwise_ebwtMatrix {w})).imp ?_
      rintro u v ⟨hu, hv, huv⟩
      have hlu : u.length = w.length := by
        rw [mem_ebwtMatrix_iff, ebwtRotations, Multiset.singleton_bind, Multiset.mem_coe] at hu
        exact length_of_mem_rotations hu
      have hlv : v.length = w.length := by
        rw [mem_ebwtMatrix_iff, ebwtRotations, Multiset.singleton_bind, Multiset.mem_coe] at hv
        exact length_of_mem_rotations hv
      exact (omegaLe_iff_le_of_length_eq (hlu.trans hlv.symm)).mp huv
    apply List.ext_getElem?
    intro r
    rw [getElem?_ebwt, Cslib.Algorithms.Lean.BurrowsWheeler.getElem?_bwtLast, hmat]

/-- Applying an order embedding to all letters commutes with `ebwtMatrix`, `ebwt`, and `rho`. -/
theorem ebwtMatrix_map_orderEmbedding {β : Type*} [LinearOrder β] (f : α ↪o β)
    (W : Multiset (List α)) :
    ebwtMatrix (W.map (List.map f)) = (ebwtMatrix W).map (List.map f) := by
  have hrot : ebwtRotations (W.map (List.map f)) = (ebwtRotations W).map (List.map f) := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons w W ih =>
      simp only [Multiset.map_cons, ebwtRotations_cons, Multiset.map_add, ih]
      congr 1
      rw [rotations_map, Multiset.map_coe]
  rw [ebwtMatrix, hrot, ebwtMatrix]
  exact (Multiset.map_sort (List.map f) (ebwtRotations W) omegaLe omegaLe
    (fun a _ b _ => (omegaLe_map_orderEmbedding f a b).symm)).symm

theorem ebwt_map_orderEmbedding {β : Type*} [LinearOrder β] (f : α ↪o β)
    (W : Multiset (List α)) :
    ebwt (W.map (List.map f)) = (ebwt W).map f := by
  apply List.ext_getElem?
  intro r
  rw [List.getElem?_map, getElem?_ebwt, getElem?_ebwt, ebwtMatrix_map_orderEmbedding,
    List.getElem?_map]
  cases (ebwtMatrix W)[r]? with
  | none => rfl
  | some u => simp [List.getLast?_map]

theorem rho_map_orderEmbedding {β : Type*} [LinearOrder β] (f : α ↪o β)
    (W : Multiset (List α)) :
    rho (W.map (List.map f)) = rho W := by
  rw [rho, ebwt_map_orderEmbedding, runs_map_injective f.injective, rho]

end EBWT

/-! ### $k$-Restricted Decompositions (`main.tex:218, 272-274`) -/

section Decompositions

variable {α : Type*}

/-- Splits a word `w` into consecutive factors of lengths given by `ts`. -/
def splitByLengths : List ℕ → List α → List (List α)
  | [], _ => []
  | t :: ts, w => w.take t :: splitByLengths ts (w.drop t)

@[simp]
theorem splitByLengths_nil (w : List α) : splitByLengths [] w = [] := by rw [splitByLengths]

@[simp]
theorem splitByLengths_cons (t : ℕ) (ts : List ℕ) (w : List α) :
    splitByLengths (t :: ts) w = w.take t :: splitByLengths ts (w.drop t) := by rw [splitByLengths]

theorem flatten_splitByLengths :
    ∀ (ts : List ℕ) (w : List α), ts.sum = w.length → (splitByLengths ts w).flatten = w
  | [], w, h => by
    simp only [List.sum_nil] at h
    exact (List.eq_nil_of_length_eq_zero h.symm).symm
  | t :: ts, w, h => by
    simp only [List.sum_cons] at h
    simp only [splitByLengths, List.flatten_cons]
    have hdrop : ts.sum = (w.drop t).length := by simp [List.length_drop]; omega
    rw [flatten_splitByLengths ts (w.drop t) hdrop, List.take_append_drop]

theorem map_length_splitByLengths :
    ∀ (ts : List ℕ) (w : List α), ts.sum = w.length →
      (splitByLengths ts w).map List.length = ts
  | [], _, _ => by simp [splitByLengths]
  | t :: ts, w, h => by
    simp only [List.sum_cons] at h
    simp only [splitByLengths, List.map_cons, List.length_take]
    have hle : t ≤ w.length := by omega
    have hdrop : ts.sum = (w.drop t).length := by simp [List.length_drop]; omega
    rw [Nat.min_eq_left hle, map_length_splitByLengths ts (w.drop t) hdrop]

theorem splitByLengths_map_length :
    ∀ (W : List (List α)), splitByLengths (W.map List.length) W.flatten = W
  | [] => by simp
  | u :: us => by
    simp only [List.map_cons, List.flatten_cons, splitByLengths_cons, List.take_left,
      List.drop_left]
    rw [splitByLengths_map_length us]

/-- All ordered compositions of `n` whose parts are all strictly greater than `k`
(i.e. $(k+1)$-restricted compositions of `n`, `main.tex:274`). -/
def compositionsGe (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 =>
    ((List.range (n + 1)).filter (fun i => k < i + 1)).flatMap fun i =>
      (compositionsGe k (n - i)).map ((i + 1) :: ·)

theorem mem_compositionsGe (k : ℕ) :
    ∀ (n : ℕ) (ts : List ℕ), ts ∈ compositionsGe k n ↔ ts.sum = n ∧ ∀ t ∈ ts, k < t := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts
    cases n with
    | zero =>
      simp only [compositionsGe, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hsum, hpos⟩
        cases ts with
        | nil => rfl
        | cons t ts' =>
          have ht : k < t := hpos t List.mem_cons_self
          simp only [List.sum_cons] at hsum
          omega
    | succ m =>
      rw [compositionsGe]
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.mem_map]
      constructor
      · rintro ⟨i, ⟨hi_lt, hi_gt⟩, ts', hts', rfl⟩
        have hlt : m - i < m + 1 := by omega
        obtain ⟨hsum', hpos'⟩ := (ih (m - i) hlt ts').mp hts'
        refine ⟨by simp [hsum']; omega, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hi_gt
        · exact hpos' t ht'
      · rintro ⟨hsum, hpos⟩
        cases ts with
        | nil => simp at hsum
        | cons t ts' =>
          have ht : k < t := hpos t List.mem_cons_self
          simp only [List.sum_cons] at hsum
          refine ⟨t - 1, ⟨by omega, by omega⟩, ts', ?_,
            by simp [Nat.sub_add_cancel (by omega : 1 ≤ t)]⟩
          have hlt : m - (t - 1) < m + 1 := by omega
          exact (ih (m - (t - 1)) hlt ts').mpr
            ⟨by omega, fun x hx => hpos x (List.mem_cons_of_mem t hx)⟩

theorem nodup_compositionsGe (k : ℕ) : ∀ n : ℕ, (compositionsGe k n).Nodup := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [compositionsGe]
    | succ m =>
      rw [compositionsGe, List.nodup_flatMap]
      refine ⟨fun i hi => ?_, ?_⟩
      · have hlt : m - i < m + 1 := by omega
        exact (ih (m - i) hlt).map List.cons_injective
      · refine ((List.nodup_range).filter _).imp_of_mem fun {i j} _ _ hij l hl1 hl2 => ?_
        simp only [List.mem_map] at hl1 hl2
        obtain ⟨_, _, rfl⟩ := hl1
        obtain ⟨_, _, hcons⟩ := hl2
        exact hij (Nat.succ.inj (List.cons.inj hcons).1).symm

/-- The finite set $\mathcal{D}_k(w)$ of all $k$-restricted decompositions of $w$: ordered
factorizations `[w₁, …, wₘ]` with `w₁ ++ … ++ wₘ = w` and `∀ i, |wᵢ| > k`
(`main.tex:218, 272-274`). -/
def kRestrictedDecomps [DecidableEq α] (k : ℕ) (w : List α) : Finset (List (List α)) :=
  ((compositionsGe k w.length).map (splitByLengths · w)).toFinset

theorem mem_kRestrictedDecomps [DecidableEq α] {k : ℕ} {w : List α} {W : List (List α)} :
    W ∈ kRestrictedDecomps k w ↔ W.flatten = w ∧ ∀ u ∈ W, k < u.length := by
  simp only [kRestrictedDecomps, List.mem_toFinset, List.mem_map, mem_compositionsGe]
  constructor
  · rintro ⟨ts, ⟨hsum, hpos⟩, rfl⟩
    refine ⟨flatten_splitByLengths ts w hsum, fun u hu => ?_⟩
    have hlen : u.length ∈ ts := by
      rw [← map_length_splitByLengths ts w hsum]
      exact List.mem_map_of_mem hu
    exact hpos u.length hlen
  · rintro ⟨hflat, hpos⟩
    refine ⟨W.map List.length, ⟨?_, fun t ht => ?_⟩, ?_⟩
    · rw [← hflat, List.length_flatten]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact hpos u hu
    · rw [← hflat, splitByLengths_map_length]

/-- The cardinality of $\mathcal{D}_k(w)$ depends only on `k` and `w.length`, and equals the
number of $(k+1)$-restricted compositions of `w.length` (`main.tex:274`). -/
theorem card_kRestrictedDecomps [DecidableEq α] (k : ℕ) (w : List α) :
    (kRestrictedDecomps k w).card = (compositionsGe k w.length).length := by
  rw [kRestrictedDecomps, List.toFinset_card_of_nodup]
  · simp
  · refine (nodup_compositionsGe k w.length).map_on ?_
    intro ts₁ h₁ ts₂ h₂ heq
    have hs₁ := ((mem_compositionsGe k w.length ts₁).mp h₁).1
    have hs₂ := ((mem_compositionsGe k w.length ts₂).mp h₂).1
    have h1 := map_length_splitByLengths ts₁ w hs₁
    have h2 := map_length_splitByLengths ts₂ w hs₂
    rw [← h1, heq, h2]

/-- Whenever `k < w.length`, the trivial singleton decomposition `[w]` belongs to
$\mathcal{D}_k(w)$, so $\mathcal{D}_k(w)$ is nonempty. -/
theorem kRestrictedDecomps_nonempty_of_lt [DecidableEq α] {k : ℕ} {w : List α}
    (hw : k < w.length) : (kRestrictedDecomps k w).Nonempty :=
  ⟨[w], mem_kRestrictedDecomps.mpr ⟨by simp, by simpa using hw⟩⟩

/-- The minimum number of eBWT runs $\min_{W \in \mathcal{D}_k(w)} \rho(W)$ over all
$k$-restricted decompositions of `w` (`main.tex:246, 255`). -/
def minRho [LinearOrder α] (k : ℕ) (w : List α) (hw : (kRestrictedDecomps k w).Nonempty) : ℕ :=
  ((kRestrictedDecomps k w).image
    fun W : List (List α) => rho (W : Multiset (List α))).min' (hw.image _)

/-- The maximum number of eBWT runs $\max_{W \in \mathcal{D}_k(w)} \rho(W)$ over all
$k$-restricted decompositions of `w` (`main.tex:255`). -/
def maxRho [LinearOrder α] (k : ℕ) (w : List α) (hw : (kRestrictedDecomps k w).Nonempty) : ℕ :=
  ((kRestrictedDecomps k w).image
    fun W : List (List α) => rho (W : Multiset (List α))).max' (hw.image _)

theorem minRho_le [LinearOrder α] {k : ℕ} {w : List α} (hw : (kRestrictedDecomps k w).Nonempty)
    {W : List (List α)} (hW : W ∈ kRestrictedDecomps k w) :
    minRho k w hw ≤ rho (W : Multiset (List α)) := by
  rw [minRho]
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem (fun L : List (List α) => rho (L : Multiset (List α))) hW)

theorem le_maxRho [LinearOrder α] {k : ℕ} {w : List α} (hw : (kRestrictedDecomps k w).Nonempty)
    {W : List (List α)} (hW : W ∈ kRestrictedDecomps k w) :
    rho (W : Multiset (List α)) ≤ maxRho k w hw := by
  rw [maxRho]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun L : List (List α) => rho (L : Multiset (List α))) hW)

theorem exists_eq_minRho [LinearOrder α] {k : ℕ} {w : List α}
    (hw : (kRestrictedDecomps k w).Nonempty) :
    ∃ W ∈ kRestrictedDecomps k w, rho (W : Multiset (List α)) = minRho k w hw := by
  rw [minRho]
  have hmem := Finset.min'_mem
    ((kRestrictedDecomps k w).image fun L : List (List α) => rho (L : Multiset (List α)))
    (hw.image _)
  exact Finset.mem_image.mp hmem

end Decompositions

/-! ### Example 1 (`exple:inverting_ebwt`, `main.tex:116-118`) -/

section Example1

/-- Verification of Example 1 (`exple:inverting_ebwt`, `main.tex:116-118`): for the binary alphabet
`false < true` ($a < b$) and $W = \{\!\{baa, bab\}\!\}$, we obtain $F = aaabbb$ and
$L = \texttt{ebwt}(W) = bababa$. -/
theorem example_inverting_ebwt :
    let a := false
    let b := true
    let W : Multiset (List Bool) := {([b, a, a] : List Bool), [b, a, b]}
    ebwtFirst W = [a, a, a, b, b, b] ∧ ebwt W = [b, a, b, a, b, a] := by
  dsimp only
  have hrot : ebwtRotations ({([true, false, false] : List Bool), [true, false, true]} :
      Multiset (List Bool)) =
      ([[true, false, false], [false, false, true], [false, true, false],
        [true, false, true], [false, true, true], [true, true, false]] : Multiset (List Bool)) := by
    simp [ebwtRotations, rotations, List.range_succ]
  have hmat : ebwtMatrix ({([true, false, false] : List Bool), [true, false, true]} :
      Multiset (List Bool)) =
      [[false, false, true], [false, true, false], [false, true, true],
       [true, false, false], [true, false, true], [true, true, false]] := by
    rw [ebwtMatrix, hrot]
    refine List.Perm.eq_of_pairwise' (r := omegaLe) (Multiset.pairwise_sort _ _) ?_ ?_
    · decide
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      decide
  rw [ebwtFirst, ebwt, hmat]
  decide

end Example1

end Papers.arxiv_2506_04926
