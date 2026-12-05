module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08976.PseudoCommutator

/-!
# Central Series, Upper and Lower Central Series, and Nilpotence

This module formalizes Section 4 (`\label{nilpotence}`, lines 463–648) of C. Matthew Evans,
*Nilpotent BCK-algebras* (`arXiv:2507.08976`, v3, `Nilpotent_BCK-algebras__draft_2_.tex`), building
on the core definitions in `Papers.arxiv_2507_08976.Defs`: ascending and descending central
series, left-normed higher-order pseudocommutators $[x_1, x_2, \dots, x_c]$, the upper central
series $Z_n(\mathbf{A})$ and lower central series $\mathbf{A}_{(n)}$, the extremal speed
inequalities (`lowerCentralSeries_le_of_descending`, `le_upperCentralSeries_of_ascending`),
equivalence of nilpotence via ascending and descending central series with matching minimal length
(`nilpotenceClass`), characterization of commutative BCK-algebras as nilpotent of class $\le 1$
(and class $= 1$ when nontrivial), and the inclusion of nilpotent BCK-algebras in solvable
BCK-algebras.

## Main declarations

- `IsAscendingCentralSeries.reverse`, `IsDescendingCentralSeries.reverse`: index reversal
  converting finite ascending and descending central series of matching length.
- `zero_iteratedPseudoComm`, `map_iteratedPseudoComm`: zero and homomorphism laws for left-normed
  pseudocommutators.
- `upperCentralGenSet_zero`, `upperCentralSeries_monotone`: basic properties of the upper central
  generator sets $S_n(\mathbf{A})$ and series $Z_n(\mathbf{A})$.
- `lowerCentralSeries_succ_le`, `lowerCentralSeries_isDescendingCentralSeries`,
  `iteratedPseudoComm_mem_lowerCentralSeries`: descending central series structure of
  $\mathbf{A}_{(n)}$.
- `lowerCentralSeries_le_of_descending`, `le_upperCentralSeries_of_ascending`: Theorem
  `\ref{central series props}`(1)–(2) showing $\mathbf{A}_{(k)} \le \mathbf{B}_k$ and
  $\mathbf{B}_k \le Z_k(\mathbf{A})$.
- `isNilpotent_iff_lowerCentralSeries`, `isNilpotent_iff_descendingCentralSeries`,
  `upperCentralGenSet_eq_univ_of_lowerCentralSeries_eq_bot`,
  `upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot`, `lowerCentralSeries_nilpotenceClass`,
  `IsNilpotent.upperCentralSeries_nilpotenceClass`, `IsNilpotent.exists_upperCentralSeries_eq_top`,
  `nilpotenceClass_le_of_lowerCentralSeries_eq_bot`, `isNilpotent_and_nilpotenceClass_le_iff`,
  `nilpotenceClass_le_of_ascendingCentralSeries`, `nilpotenceClass_le_of_descendingCentralSeries`,
  `exists_ascendingCentralSeries_nilpotenceClass`: equivalence of finite ascending and descending
  central series, matching nilpotence class, and forward upper-series termination.
- `isCommutative_iff_lowerCentralSeries_one`, `isCommutative_iff_nilpotenceClass_le_one`,
  `isCommutative_iff_nilpotenceClass_eq_one`, `isCommutative_iff_upperCentralGenSet_one`,
  `IsCommutative.upperCentralSeries_one`: characterizations of commutative BCK-algebras and the
  forward upper-series implication $Z_1(\mathbf{A}) = \mathbf{A}$.
- `derivedSeries_le_lowerCentralSeries`, `IsNilpotent.isSolvable`: Proposition
  `\ref{nil implies solvable}` showing every nilpotent BCK-algebra is solvable.

## Source correspondence

Corresponds to `Nilpotent_BCK-algebras__draft_2_.tex` (v3,
Section 4, lines 463–648):

- Definition (`Nilpotent_BCK-algebras__draft_2_.tex:469-479`, item (3) at L477):
  `nilpotenceClass_le_of_ascendingCentralSeries`, `nilpotenceClass_le_of_descendingCentralSeries`,
  `exists_ascendingCentralSeries_nilpotenceClass`.
- Left-normed pseudocommutators and upper central series
  (`Nilpotent_BCK-algebras__draft_2_.tex:484-488`) and Lemma
  (`Nilpotent_BCK-algebras__draft_2_.tex:490-492`, monotonicity part):
  `zero_iteratedPseudoComm`, `map_iteratedPseudoComm`, `upperCentralGenSet_zero`,
  `upperCentralSeries_monotone`.
- Lower central series (`Nilpotent_BCK-algebras__draft_2_.tex:537`):
  `lowerCentralSeries_succ_le`, `lowerCentralSeries_isDescendingCentralSeries`,
  `iteratedPseudoComm_mem_lowerCentralSeries`.
- Theorem `\ref{central series props}`(1)–(2)
  (`Nilpotent_BCK-algebras__draft_2_.tex:541-545`):
  `lowerCentralSeries_le_of_descending`, `le_upperCentralSeries_of_ascending`.
- Theorem `\ref{central series props}`(3) and first Corollary
  (`Nilpotent_BCK-algebras__draft_2_.tex:547, 566-568`, valid directions):
  `isNilpotent_iff_lowerCentralSeries`, `isNilpotent_iff_descendingCentralSeries`,
  `upperCentralGenSet_eq_univ_of_lowerCentralSeries_eq_bot`,
  `upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot`,
  `IsNilpotent.upperCentralSeries_nilpotenceClass`, `IsNilpotent.exists_upperCentralSeries_eq_top`,
  `isNilpotent_and_nilpotenceClass_le_iff`.
- Second Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:570-572`, valid characterizations and
  forward upper-series direction):
  `isCommutative_iff_lowerCentralSeries_one`, `isCommutative_iff_nilpotenceClass_le_one`,
  `isCommutative_iff_nilpotenceClass_eq_one`, `isCommutative_iff_upperCentralGenSet_one`,
  `IsCommutative.upperCentralSeries_one`.
- Proposition `\ref{nil implies solvable}` (`Nilpotent_BCK-algebras__draft_2_.tex:631-633`):
  `derivedSeries_le_lowerCentralSeries`, `IsNilpotent.isSolvable`.

## Formalization notes

In Section 4 of `Nilpotent_BCK-algebras__draft_2_.tex` (`arXiv:2507.08976` v3), the Lemma at lines
490–492 asserts that the upper central series
$Z_n(\mathbf{A}) := \langle \{x \in \mathbf{A} \mid \forall y_1, \dots, y_n,\,
[x, y_1, \dots, y_n] = 0\} \rangle$ is an ascending central series, and Theorem
`\ref{central series props}`(3) (line 547) together with the Corollaries at lines 566–572 deduce
that $Z_n(\mathbf{A}) = \mathbf{A} \iff \mathbf{A}_{(n)} = \{0\}$ (with matching minimal index) and
that $\mathbf{A}$ is commutative $\iff Z_1(\mathbf{A}) = \mathbf{A}$. Because taking the generated
subalgebra $\langle \cdot \rangle$ can adjoin elements outside the generator set, $Z_n(\mathbf{A})$
need not form an ascending central series and $Z_1(\mathbf{A}) = \mathbf{A}$ need not imply
commutativity or nilpotence.

In `Papers/arxiv_2507_08976/ErrataCounterexamples.lean` (see also
`Papers/arxiv_2507_08976/README.md`), the 4-element `v3` counterexample
`UpperSeriesCounterexample` ($\mathbf{E}_4 = \{0, 1, 2, 3\}$) satisfies
$Z_1(\mathbf{E}_4) = \mathbf{E}_4$ yet $(\mathbf{E}_4)_{(n)} = \{0, 1\} \ne \{0\}$ for all
$n \ge 1$, so $[Z_1(\mathbf{E}_4), \mathbf{E}_4] \not\le Z_0(\mathbf{E}_4)$, $\mathbf{E}_4$ is not
nilpotent, and $\mathbf{E}_4$ is not commutative — refuting the Lemma at lines 490–492, the
forward direction ($Z_n(\mathbf{A}) = \mathbf{A} \implies \mathbf{A}_{(n)} = \{0\}$) and
equal-minimal-index claim of Theorem `\ref{central series props}`(3) (line 547), the backward
direction of the Corollary at lines 566–568, and the backward direction of the Corollary at lines
570–572.

The valid directions hold unconditionally: index reversal gives the equivalence between finite
ascending and descending central series with matching minimal length
(`IsAscendingCentralSeries.reverse`, `IsDescendingCentralSeries.reverse`), lower-series
annihilation implies $Z_n(\mathbf{A}) = \mathbf{A}$
(`upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot`), nilpotent algebras satisfy
$Z_{\mathrm{class}(\mathbf{A})}(\mathbf{A}) = \mathbf{A}$
(`IsNilpotent.upperCentralSeries_nilpotenceClass`, `IsNilpotent.exists_upperCentralSeries_eq_top`),
commutative algebras satisfy $Z_1(\mathbf{A}) = \mathbf{A}$
(`IsCommutative.upperCentralSeries_one`), and the full two-sided characterizations hold on the
generator sets `upperCentralGenSet` (`upperCentralGenSet_eq_univ_of_lowerCentralSeries_eq_bot`,
`isCommutative_iff_upperCentralGenSet_one`).
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section CentralSeries

/-- Reversing a finite ascending central series of length `n` (`seq n = ⊤`) yields a descending
central series reaching `⊥` at step `n`. -/
theorem IsAscendingCentralSeries.reverse {A : Type*} [SubtractiveBCKAlgebra A]
    {seq : ℕ → BCKSubalgebra A}
    (h : IsAscendingCentralSeries A seq) {n : ℕ} (hn : seq n = ⊤) :
    IsDescendingCentralSeries A (fun k ↦ seq (n - k)) where
  zero_eq := by simpa only [Nat.sub_zero] using hn
  antitone i j hij := h.monotone (Nat.sub_le_sub_left hij n)
  central i := by
    by_cases hi : i < n
    · have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub]
      exact h.central (n - (i + 1))
    · have h0 : n - i = 0 := Nat.sub_eq_zero_of_le (Nat.not_lt.1 hi)
      have h0' : n - (i + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, h0', h.zero_eq, commSubalgebra_def]
      apply BCKSubalgebra.closure_le
      rintro _ ⟨s, hs, a, _, rfl⟩
      rw [SetLike.mem_coe, BCKSubalgebra.mem_bot] at hs ⊢
      rw [hs, zero_pseudoComm]

/-- Reversing a finite descending central series of length `n` (`seq n = ⊥`) yields an ascending
central series reaching `⊤` at step `n`. -/
theorem IsDescendingCentralSeries.reverse {A : Type*} [SubtractiveBCKAlgebra A]
    {seq : ℕ → BCKSubalgebra A}
    (h : IsDescendingCentralSeries A seq) {n : ℕ} (hn : seq n = ⊥) :
    IsAscendingCentralSeries A (fun k ↦ seq (n - k)) where
  zero_eq := by simpa only [Nat.sub_zero] using hn
  monotone i j hij := h.antitone (Nat.sub_le_sub_left hij n)
  central i := by
    by_cases hi : i < n
    · have hsub : n - i = (n - (i + 1)) + 1 := by omega
      rw [hsub]
      exact h.central (n - (i + 1))
    · have h0 : n - i = 0 := Nat.sub_eq_zero_of_le (Nat.not_lt.1 hi)
      have h0' : n - (i + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [h0, h0', h.zero_eq]
      exact le_top

@[simp]
theorem zero_iteratedPseudoComm {A : Type*} [SubtractiveBCKAlgebra A] (ys : List A) :
    iteratedPseudoComm (0 : A) ys = 0 := by
  induction ys with
  | nil => rfl
  | cons y tl ih => simp only [iteratedPseudoComm_cons, zero_pseudoComm, ih]

@[simp]
theorem map_iteratedPseudoComm {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (φ : BCKHom A B) (x : A) (ys : List A) :
    φ (iteratedPseudoComm x ys) = iteratedPseudoComm (φ x) (ys.map φ) := by
  induction ys generalizing x with
  | nil => rfl
  | cons y tl ih =>
    simp only [iteratedPseudoComm_cons, List.map_cons, ← map_pseudoComm, ih]

@[simp]
theorem upperCentralGenSet_zero (A : Type*) [SubtractiveBCKAlgebra A] :
    upperCentralGenSet A 0 = {0} := by
  ext x
  simp only [mem_upperCentralGenSet, List.length_eq_zero_iff, forall_eq,
    iteratedPseudoComm_nil, Set.mem_singleton_iff]

/-- Section 4 Lemma (`Nilpotent_BCK-algebras__draft_2_.tex:490-492`, monotonicity):
The upper central series is ascending: $Z_k(\mathbf{A}) \le Z_{k+1}(\mathbf{A})$. -/
theorem upperCentralSeries_monotone (A : Type*) [SubtractiveBCKAlgebra A] :
    Monotone (upperCentralSeries A) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases n with
  | zero =>
    rw [upperCentralSeries_zero]
    exact bot_le
  | succ k =>
    rw [upperCentralSeries_succ, upperCentralSeries_succ]
    apply BCKSubalgebra.closure_mono
    intro x hx
    rw [mem_upperCentralGenSet] at hx ⊢
    intro ys hys
    cases ys using List.reverseRecOn with
    | nil => simp at hys
    | append_singleton tl y =>
      rw [List.length_append, List.length_singleton] at hys
      have hlen : tl.length = k + 1 := Nat.succ.inj hys
      have h0 : iteratedPseudoComm x tl = 0 := hx tl hlen
      rw [iteratedPseudoComm_append, h0]
      simp only [iteratedPseudoComm_cons, zero_pseudoComm, iteratedPseudoComm_nil]

/-- Each term of the lower central series is contained in the preceding term:
$\mathbf{A}_{(k+1)} \le \mathbf{A}_{(k)}$. -/
theorem lowerCentralSeries_succ_le (A : Type*) [SubtractiveBCKAlgebra A] (k : ℕ) :
    lowerCentralSeries A (k + 1) ≤ lowerCentralSeries A k := by
  induction k with
  | zero =>
    rw [lowerCentralSeries_zero]
    exact le_top
  | succ k ih =>
    conv_lhs => rw [lowerCentralSeries_succ]
    conv_rhs => rw [lowerCentralSeries_succ]
    exact commSubalgebra_mono_left ih

/-- The lower central series is a descending central series. -/
theorem lowerCentralSeries_isDescendingCentralSeries (A : Type*) [SubtractiveBCKAlgebra A] :
    IsDescendingCentralSeries A (lowerCentralSeries A) where
  zero_eq := lowerCentralSeries_zero A
  antitone := antitone_nat_of_succ_le (lowerCentralSeries_succ_le A)
  central _ := by
    rw [lowerCentralSeries_succ]

/-- Every left-normed pseudocommutator of length $n$ lies in $\mathbf{A}_{(n)}$. -/
theorem iteratedPseudoComm_mem_lowerCentralSeries {A : Type*} [SubtractiveBCKAlgebra A]
    (x : A) (ys : List A) :
    iteratedPseudoComm x ys ∈ lowerCentralSeries A ys.length := by
  induction ys using List.reverseRecOn with
  | nil =>
    rw [List.length_nil, lowerCentralSeries_zero]
    exact BCKSubalgebra.mem_top x
  | append_singleton tl y ih =>
    simp only [iteratedPseudoComm_append, iteratedPseudoComm_cons, iteratedPseudoComm_nil,
      List.length_append, List.length_singleton, lowerCentralSeries_succ]
    rw [commSubalgebra_def]
    exact BCKSubalgebra.subset_closure ⟨iteratedPseudoComm x tl, ih, y, Set.mem_univ y, rfl⟩

/-- Theorem `\ref{central series props}`(1) (`Nilpotent_BCK-algebras__draft_2_.tex:541-543`):
If $\{\mathbf{B}_n\}$ is a descending central series of $\mathbf{A}$, then
$\mathbf{A}_{(k)} \le \mathbf{B}_k$ for all $k \in \mathbb{N}$. -/
theorem lowerCentralSeries_le_of_descending {A : Type*} [SubtractiveBCKAlgebra A]
    {seq : ℕ → BCKSubalgebra A}
    (h : IsDescendingCentralSeries A seq) (k : ℕ) :
    lowerCentralSeries A k ≤ seq k := by
  induction k with
  | zero =>
    rw [lowerCentralSeries_zero, h.zero_eq]
  | succ k ih =>
    rw [lowerCentralSeries_succ]
    exact _root_.le_trans (commSubalgebra_mono_left ih) (h.central k)

/-- Every element of a term $\mathbf{B}_k$ of an ascending central series annihilates all
$k$-element right commutator tails. -/
theorem iteratedPseudoComm_mem_of_ascending {A : Type*} [SubtractiveBCKAlgebra A]
    {seq : ℕ → BCKSubalgebra A}
    (h : IsAscendingCentralSeries A seq) :
    ∀ {k : ℕ} {x : A} (_hx : x ∈ seq k) {ys : List A} (_hys : ys.length = k),
      iteratedPseudoComm x ys = 0
  | 0, x, hx, ys, hys => by
    rw [h.zero_eq, BCKSubalgebra.mem_bot] at hx
    cases ys with
    | nil => exact hx
    | cons _ _ => simp at hys
  | k + 1, x, hx, ys, hys => by
    cases ys with
    | nil => simp at hys
    | cons y tl =>
      have hlen : tl.length = k := Nat.succ.inj hys
      have hcomm : pseudoComm x y ∈ seq k :=
        h.central k (by
          rw [commSubalgebra_def]
          exact BCKSubalgebra.subset_closure ⟨x, hx, y, Set.mem_univ y, rfl⟩)
      exact iteratedPseudoComm_mem_of_ascending h hcomm hlen

/-- Theorem `\ref{central series props}`(2) (`Nilpotent_BCK-algebras__draft_2_.tex:545`):
If $\{\mathbf{B}_n\}$ is an ascending central series of $\mathbf{A}$, then
$\mathbf{B}_k \le Z_k(\mathbf{A})$ for all $k \in \mathbb{N}$. -/
theorem le_upperCentralSeries_of_ascending {A : Type*} [SubtractiveBCKAlgebra A]
    {seq : ℕ → BCKSubalgebra A}
    (h : IsAscendingCentralSeries A seq) (k : ℕ) :
    seq k ≤ upperCentralSeries A k := by
  cases k with
  | zero =>
    rw [h.zero_eq, upperCentralSeries_zero]
  | succ k =>
    rw [upperCentralSeries_succ]
    intro x hx
    exact BCKSubalgebra.subset_closure (mem_upperCentralGenSet.2 fun ys hys ↦
      iteratedPseudoComm_mem_of_ascending h hx hys)

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:566-568`, descending
characterization): $\mathbf{A}$ is nilpotent if and only if $\mathbf{A}_{(n)} = \{0\}$ for some
$n \in \mathbb{N}$. -/
theorem isNilpotent_iff_lowerCentralSeries (A : Type*) [SubtractiveBCKAlgebra A] :
    IsNilpotent A ↔ ∃ n : ℕ, lowerCentralSeries A n = ⊥ := by
  rw [isNilpotent_iff]
  constructor
  · rintro ⟨seq, n, hasc, hn⟩
    refine ⟨n, _root_.le_antisymm ?_ bot_le⟩
    have hle := lowerCentralSeries_le_of_descending (hasc.reverse hn) n
    simpa only [Nat.sub_self, hasc.zero_eq] using hle
  · rintro ⟨n, hn⟩
    refine ⟨fun k ↦ lowerCentralSeries A (n - k), n,
      (lowerCentralSeries_isDescendingCentralSeries A).reverse hn, ?_⟩
    simp only [Nat.sub_self, lowerCentralSeries_zero]

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:474-478, 566-568`, general
descending series characterization): $\mathbf{A}$ is nilpotent if and only if it admits a
descending central series reaching $\{0\}$ in finitely many steps. -/
theorem isNilpotent_iff_descendingCentralSeries (A : Type*) [SubtractiveBCKAlgebra A] :
    IsNilpotent A ↔ ∃ (seq : ℕ → BCKSubalgebra A) (n : ℕ),
      IsDescendingCentralSeries A seq ∧ seq n = ⊥ := by
  rw [isNilpotent_iff_lowerCentralSeries]
  exact ⟨fun ⟨n, hn⟩ ↦
      ⟨lowerCentralSeries A, n, lowerCentralSeries_isDescendingCentralSeries A, hn⟩,
    fun ⟨_, n, hdesc, hn⟩ ↦
      ⟨n, _root_.le_antisymm (hn ▸ lowerCentralSeries_le_of_descending hdesc n) bot_le⟩⟩

/-- When $\mathbf{A}_{(n)} = \{0\}$, the upper central generator set $S_n(\mathbf{A})$ equals all
of $\mathbf{A}$ and hence $Z_n(\mathbf{A}) = \mathbf{A}$. -/
theorem upperCentralGenSet_eq_univ_of_lowerCentralSeries_eq_bot {A : Type*}
    [SubtractiveBCKAlgebra A] {n : ℕ}
    (hn : lowerCentralSeries A n = ⊥) :
    upperCentralGenSet A n = Set.univ := by
  ext x
  simp only [mem_upperCentralGenSet, Set.mem_univ, iff_true]
  intro ys hys
  have hmem : iteratedPseudoComm x ys ∈ lowerCentralSeries A n :=
    hys ▸ iteratedPseudoComm_mem_lowerCentralSeries x ys
  rwa [hn, BCKSubalgebra.mem_bot] at hmem

/-- Theorem `\ref{central series props}`(3) (`Nilpotent_BCK-algebras__draft_2_.tex:547`, forward
implication): If $\mathbf{A}_{(n)} = \{0\}$, then $Z_n(\mathbf{A}) = \mathbf{A}$. -/
theorem upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot {A : Type*}
    [SubtractiveBCKAlgebra A] {n : ℕ}
    (hn : lowerCentralSeries A n = ⊥) :
    upperCentralSeries A n = ⊤ := by
  cases n with
  | zero =>
    rw [lowerCentralSeries_zero] at hn
    ext x
    simp only [upperCentralSeries_zero, BCKSubalgebra.mem_bot, BCKSubalgebra.mem_top, iff_true]
    have hx : x ∈ (⊤ : BCKSubalgebra A) := BCKSubalgebra.mem_top x
    rwa [hn, BCKSubalgebra.mem_bot] at hx
  | succ k =>
    rw [upperCentralSeries_succ]
    refine _root_.le_antisymm le_top fun x _ ↦ BCKSubalgebra.subset_closure ?_
    rw [upperCentralGenSet_eq_univ_of_lowerCentralSeries_eq_bot hn]
    exact Set.mem_univ x

/-- If $\mathbf{A}$ is nilpotent, then $\mathbf{A}_{(\mathrm{class}(\mathbf{A}))} = \{0\}$. -/
theorem lowerCentralSeries_nilpotenceClass {A : Type*} [SubtractiveBCKAlgebra A]
    (h : IsNilpotent A) :
    lowerCentralSeries A (nilpotenceClass A) = ⊥ := by
  classical
  have hex : ∃ n : ℕ, lowerCentralSeries A n = ⊥ := (isNilpotent_iff_lowerCentralSeries A).1 h
  rw [nilpotenceClass_eq_find hex]
  exact Nat.find_spec hex

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:566-568`, forward upper-series
direction at the nilpotence class): if $\mathbf{A}$ is nilpotent, then
$Z_{\mathrm{class}(\mathbf{A})}(\mathbf{A}) = \mathbf{A}$. -/
theorem IsNilpotent.upperCentralSeries_nilpotenceClass {A : Type*} [SubtractiveBCKAlgebra A]
    (h : IsNilpotent A) :
    upperCentralSeries A (nilpotenceClass A) = ⊤ :=
  upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot (lowerCentralSeries_nilpotenceClass h)

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:566-568`, forward upper-series
direction): if $\mathbf{A}$ is nilpotent, then the upper central series terminates at $\mathbf{A}$
in finitely many steps. -/
theorem IsNilpotent.exists_upperCentralSeries_eq_top {A : Type*} [SubtractiveBCKAlgebra A]
    (h : IsNilpotent A) :
    ∃ n : ℕ, upperCentralSeries A n = ⊤ :=
  ⟨nilpotenceClass A, h.upperCentralSeries_nilpotenceClass⟩

/-- If $\mathbf{A}_{(n)} = \{0\}$, then $\mathbf{A}$ is nilpotent and
$\mathrm{class}(\mathbf{A}) \le n$. -/
theorem nilpotenceClass_le_of_lowerCentralSeries_eq_bot {A : Type*} [SubtractiveBCKAlgebra A]
    {n : ℕ}
    (hn : lowerCentralSeries A n = ⊥) :
    IsNilpotent A ∧ nilpotenceClass A ≤ n := by
  classical
  have hex : ∃ m : ℕ, lowerCentralSeries A m = ⊥ := ⟨n, hn⟩
  refine ⟨(isNilpotent_iff_lowerCentralSeries A).2 hex, ?_⟩
  rw [nilpotenceClass_eq_find hex]
  exact Nat.find_min' hex hn

/-- Characterization of `IsNilpotent A ∧ nilpotenceClass A ≤ c`. -/
theorem isNilpotent_and_nilpotenceClass_le_iff {A : Type*} [SubtractiveBCKAlgebra A] (c : ℕ) :
    IsNilpotent A ∧ nilpotenceClass A ≤ c ↔ lowerCentralSeries A c = ⊥ := by
  refine ⟨fun ⟨hnil, hle⟩ ↦ ?_, nilpotenceClass_le_of_lowerCentralSeries_eq_bot⟩
  exact _root_.le_antisymm
    (_root_.le_trans ((lowerCentralSeries_isDescendingCentralSeries A).antitone hle)
      (lowerCentralSeries_nilpotenceClass hnil).le)
    bot_le

/-- Section 4 Definition (3) (`Nilpotent_BCK-algebras__draft_2_.tex:477`): Any ascending central
series reaching $\mathbf{A}$ at step $n$ bounds the nilpotence class by $n$. -/
theorem nilpotenceClass_le_of_ascendingCentralSeries {A : Type*} [SubtractiveBCKAlgebra A]
    {seq : ℕ → BCKSubalgebra A}
    (h : IsAscendingCentralSeries A seq) {n : ℕ} (hn : seq n = ⊤) :
    nilpotenceClass A ≤ n := by
  have hbot : lowerCentralSeries A n = ⊥ := by
    refine _root_.le_antisymm ?_ bot_le
    have hle := lowerCentralSeries_le_of_descending (h.reverse hn) n
    simpa only [Nat.sub_self, h.zero_eq] using hle
  exact (nilpotenceClass_le_of_lowerCentralSeries_eq_bot hbot).2

/-- Section 4 Definition (3) (`Nilpotent_BCK-algebras__draft_2_.tex:477`): Any descending central
series reaching $\{0\}$ at step $n$ bounds the nilpotence class by $n$. -/
theorem nilpotenceClass_le_of_descendingCentralSeries {A : Type*} [SubtractiveBCKAlgebra A]
    {seq : ℕ → BCKSubalgebra A}
    (h : IsDescendingCentralSeries A seq) {n : ℕ} (hn : seq n = ⊥) :
    nilpotenceClass A ≤ n := by
  have hbot : lowerCentralSeries A n = ⊥ :=
    _root_.le_antisymm (hn ▸ lowerCentralSeries_le_of_descending h n) bot_le
  exact (nilpotenceClass_le_of_lowerCentralSeries_eq_bot hbot).2

/-- Section 4 Definition (3) (`Nilpotent_BCK-algebras__draft_2_.tex:477`): Every nilpotent
BCK-algebra admits an ascending central series reaching $\mathbf{A}$ in exactly
$\mathrm{class}(\mathbf{A})$ steps. -/
theorem exists_ascendingCentralSeries_nilpotenceClass {A : Type*} [SubtractiveBCKAlgebra A]
    (h : IsNilpotent A) :
    ∃ seq : ℕ → BCKSubalgebra A,
      IsAscendingCentralSeries A seq ∧ seq (nilpotenceClass A) = ⊤ := by
  refine ⟨fun k ↦ lowerCentralSeries A (nilpotenceClass A - k),
    (lowerCentralSeries_isDescendingCentralSeries A).reverse
      (lowerCentralSeries_nilpotenceClass h), ?_⟩
  simp only [Nat.sub_self, lowerCentralSeries_zero]

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:570-572`, lower series / nilpotence
class version): $\mathbf{A}$ is commutative if and only if $\mathbf{A}_{(1)} = \{0\}$, i.e.,
$\mathbf{A}$ is nilpotent of class $\le 1$. -/
theorem isCommutative_iff_lowerCentralSeries_one (A : Type*) [SubtractiveBCKAlgebra A] :
    IsCommutative A ↔ lowerCentralSeries A 1 = ⊥ := by
  rw [lowerCentralSeries_one]
  exact isCommutative_iff_derivedSubalgebra_eq_bot A

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:570-572`): $\mathbf{A}$ is
commutative if and only if $\mathbf{A}$ is nilpotent of nilpotence class at most $1$. -/
theorem isCommutative_iff_nilpotenceClass_le_one (A : Type*) [SubtractiveBCKAlgebra A] :
    IsCommutative A ↔ IsNilpotent A ∧ nilpotenceClass A ≤ 1 := by
  rw [isCommutative_iff_lowerCentralSeries_one, isNilpotent_and_nilpotenceClass_le_iff]

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:570-572`): A nontrivial BCK-algebra
$\mathbf{A}$ is commutative if and only if $\mathbf{A}$ is nilpotent of nilpotence class $1$. -/
theorem isCommutative_iff_nilpotenceClass_eq_one (A : Type*) [SubtractiveBCKAlgebra A]
    [Nontrivial A] :
    IsCommutative A ↔ IsNilpotent A ∧ nilpotenceClass A = 1 := by
  rw [isCommutative_iff_nilpotenceClass_le_one]
  refine ⟨fun ⟨hnil, hle⟩ ↦ ⟨hnil, ?_⟩, fun ⟨hnil, heq⟩ ↦ ⟨hnil, heq.le⟩⟩
  have hne0 : nilpotenceClass A ≠ 0 := by
    intro h0
    have hbot := lowerCentralSeries_nilpotenceClass hnil
    rw [h0, lowerCentralSeries_zero] at hbot
    rcases exists_pair_ne A with ⟨x, y, hxy⟩
    have hx : x ∈ (⊥ : BCKSubalgebra A) := hbot ▸ BCKSubalgebra.mem_top x
    have hy : y ∈ (⊥ : BCKSubalgebra A) := hbot ▸ BCKSubalgebra.mem_top y
    rw [BCKSubalgebra.mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  omega

/-- Trivial-variety boundary (`c = 0`): a BCK-algebra is nilpotent of class `0` if and only
if it is subsingleton (`A = {0}`). -/
theorem isNilpotent_and_nilpotenceClass_le_zero_iff (A : Type*) [SubtractiveBCKAlgebra A] :
    IsNilpotent A ∧ nilpotenceClass A ≤ 0 ↔ Subsingleton A := by
  rw [isNilpotent_and_nilpotenceClass_le_iff 0, lowerCentralSeries_zero]
  refine ⟨fun htop ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hx : x ∈ (⊥ : BCKSubalgebra A) := htop ▸ BCKSubalgebra.mem_top x
    have hy : y ∈ (⊥ : BCKSubalgebra A) := htop ▸ BCKSubalgebra.mem_top y
    rw [BCKSubalgebra.mem_bot] at hx hy
    exact hx.trans hy.symm
  · ext x
    simp only [BCKSubalgebra.mem_top, BCKSubalgebra.mem_bot, true_iff]
    exact Subsingleton.elim x 0

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:570-572`, upper generator version):
$\mathbf{A}$ is commutative if and only if every element belongs to
$S_1(\mathbf{A}) = \{x \in \mathbf{A} \mid \forall y \in \mathbf{A},\, [x, y] = 0\}$. -/
theorem isCommutative_iff_upperCentralGenSet_one (A : Type*) [SubtractiveBCKAlgebra A] :
    IsCommutative A ↔ upperCentralGenSet A 1 = Set.univ := by
  constructor
  · intro hcomm
    exact upperCentralGenSet_eq_univ_of_lowerCentralSeries_eq_bot
      ((isCommutative_iff_lowerCentralSeries_one A).1 hcomm)
  · intro huniv x y
    have hx : x ∈ upperCentralGenSet A 1 := by rw [huniv]; exact Set.mem_univ x
    have hy : y ∈ upperCentralGenSet A 1 := by rw [huniv]; exact Set.mem_univ y
    have hxy : pseudoComm x y = 0 := mem_upperCentralGenSet.1 hx [y] rfl
    have hyx : pseudoComm y x = 0 := mem_upperCentralGenSet.1 hy [x] rfl
    exact bckMeet_comm_of_pseudoComm_eq_zero hxy hyx

/-- Section 4 Corollary (`Nilpotent_BCK-algebras__draft_2_.tex:570-572`, forward upper-series
direction): if $\mathbf{A}$ is commutative, then $Z_1(\mathbf{A}) = \mathbf{A}$. -/
theorem IsCommutative.upperCentralSeries_one {A : Type*} [SubtractiveBCKAlgebra A]
    (h : IsCommutative A) :
    upperCentralSeries A 1 = ⊤ :=
  upperCentralSeries_eq_top_of_lowerCentralSeries_eq_bot
    ((isCommutative_iff_lowerCentralSeries_one A).1 h)

/-- Proposition `\ref{nil implies solvable}` (`Nilpotent_BCK-algebras__draft_2_.tex:631-639`,
step inclusion): For every $n \in \mathbb{N}$, $\mathbf{A}^{(n)} \le \mathbf{A}_{(n)}$. -/
theorem derivedSeries_le_lowerCentralSeries (A : Type*) [SubtractiveBCKAlgebra A] (n : ℕ) :
    derivedSeries A n ≤ lowerCentralSeries A n := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, lowerCentralSeries_zero]
  | succ k ih =>
    rw [derivedSeries_succ, lowerCentralSeries_succ]
    exact commSubalgebra_mono ih (Set.subset_univ _)

/-- Proposition `\ref{nil implies solvable}` (`Nilpotent_BCK-algebras__draft_2_.tex:631-633`):
Every nilpotent BCK-algebra is solvable. -/
theorem IsNilpotent.isSolvable {A : Type*} [SubtractiveBCKAlgebra A] (h : IsNilpotent A) :
    IsSolvable A := by
  rw [isSolvable_iff]
  rcases (isNilpotent_iff_lowerCentralSeries A).1 h with ⟨n, hn⟩
  refine ⟨n, _root_.le_antisymm ?_ bot_le⟩
  exact hn ▸ derivedSeries_le_lowerCentralSeries A n

end CentralSeries

end

end Papers.arxiv_2507_08976
