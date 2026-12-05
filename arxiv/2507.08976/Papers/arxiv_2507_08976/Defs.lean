module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.SubtractiveBCK

/-!
# Core Definitions for Nilpotent BCK-Algebras

This module collects the core definitions from C. Matthew Evans, *Nilpotent BCK-algebras*
(`arXiv:2507.08976`, v3, `Nilpotent_BCK-algebras__draft_2_.tex`, Sections 2–5):

- `paperMeet`, `pseudoComm`, and `commSubalgebra`: the v3 term operation
  $x \wedge y := x \cdot (x \cdot y)$ (`bckMeet y x`), pseudocommutators
  $[x, y] := (x \wedge y) \cdot (y \wedge x)$, and commutator subalgebras $[S, T]$.
- `derivedSubalgebra`, `derivedSeries`, `IsSolvable`: the derived subalgebra $\mathbf{A}'$, the
  derived series $\mathbf{A}^{(k)}$, and solvability.
- `derivedIdeal`, `Commutativization`, `commutativizationMk`: the derived ideal
  $\mathrm{DI}(\mathbf{A}) := (\mathbf{A}']$ and commutativization $\mathbf{A}^{\mathrm{comm}} :=
  \mathbf{A} / \mathrm{DI}(\mathbf{A})$.
- `IsAscendingCentralSeries`, `IsDescendingCentralSeries`, `iteratedPseudoComm`,
  `upperCentralGenSet`, `upperCentralSeries`, `lowerCentralSeries`, `IsNilpotent`,
  `nilpotenceClass`: central series, upper and lower central series, nilpotence, and nilpotence
  class.
- `WronskiElem`: carrier of Wroński's 3-sorted BCK-algebra $\mathbf{U} = N \cup A \cup B$.
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section Section3Defs

/-- Term operation $x \wedge y := x \cdot (x \cdot y)$ from Section 2 (`\label{prelims}`,
`Nilpotent_BCK-algebras__draft_2_.tex:174`), which equals `bckMeet y x` in
`PaperLib.Logic.QuantumAlgebra.SubtractiveBCK`. -/
@[expose]
def paperMeet {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) : A :=
  bckSub x (bckSub x y)

/-- Definition lemma for `paperMeet`. -/
theorem paperMeet_def {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) :
    paperMeet x y = bckSub x (bckSub x y) := rfl

/-- Relationship between `paperMeet` ($x \cdot (x \cdot y)$) and `SubtractiveBCKAlgebra.bckMeet`
($y \cdot (y \cdot x)$). -/
theorem paperMeet_eq_bckMeet_swap {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) :
    paperMeet x y = bckMeet y x := rfl

/-- Section 3 (`Nilpotent_BCK-algebras__draft_2_.tex:275-277`): The *pseudocommutator* of $x$ and
$y$ in a subtractive BCK-algebra: $[x, y] := (x \wedge y) \cdot (y \wedge x)$ with
$x \wedge y := x \cdot (x \cdot y)$. -/
@[expose]
def pseudoComm {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) : A :=
  bckSub (paperMeet x y) (paperMeet y x)

/-- Definition lemma for `pseudoComm`. -/
theorem pseudoComm_def {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) :
    pseudoComm x y = bckSub (paperMeet x y) (paperMeet y x) := rfl

/-- The commutator subalgebra $[S, T] := \langle \{[s, t] \mid s \in S, t \in T\} \rangle$. -/
def commSubalgebra {A : Type*} [SubtractiveBCKAlgebra A] (S T : Set A) : BCKSubalgebra A :=
  BCKSubalgebra.closure {z : A | ∃ s ∈ S, ∃ t ∈ T, z = pseudoComm s t}

/-- Definition lemma for `commSubalgebra`. -/
theorem commSubalgebra_def {A : Type*} [SubtractiveBCKAlgebra A] (S T : Set A) :
    commSubalgebra S T =
      BCKSubalgebra.closure {z : A | ∃ s ∈ S, ∃ t ∈ T, z = pseudoComm s t} := by
  rfl

/-- Product of two subalgebras `S ≤ A` and `T ≤ B` as a subalgebra of `A × B`. -/
@[expose]
def prodSubalgebra {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (S : BCKSubalgebra A) (T : BCKSubalgebra B) : BCKSubalgebra (A × B) where
  carrier := (S : Set A) ×ˢ (T : Set B)
  zero_mem' := ⟨S.zero_mem, T.zero_mem⟩
  bckSub_mem' hx hy := ⟨S.bckSub_mem hx.1 hy.1, T.bckSub_mem hx.2 hy.2⟩

@[simp]
theorem mem_prodSubalgebra {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    {S : BCKSubalgebra A} {T : BCKSubalgebra B} {p : A × B} :
    p ∈ prodSubalgebra S T ↔ p.1 ∈ S ∧ p.2 ∈ T := Iff.rfl

/-- The *derived subalgebra* $\mathbf{A}' := [\mathbf{A}, \mathbf{A}]$. -/
def derivedSubalgebra (A : Type*) [SubtractiveBCKAlgebra A] : BCKSubalgebra A :=
  commSubalgebra (Set.univ : Set A) (Set.univ : Set A)

/-- Definition lemma for `derivedSubalgebra`. -/
theorem derivedSubalgebra_def (A : Type*) [SubtractiveBCKAlgebra A] :
    derivedSubalgebra A = commSubalgebra Set.univ Set.univ := by rfl

/-- The *derived series* $\mathbf{A}^{(0)} := \mathbf{A}$,
$\mathbf{A}^{(k+1)} := [\mathbf{A}^{(k)}, \mathbf{A}^{(k)}]$. -/
def derivedSeries (A : Type*) [SubtractiveBCKAlgebra A] : ℕ → BCKSubalgebra A
  | 0 => ⊤
  | k + 1 => commSubalgebra (derivedSeries A k) (derivedSeries A k)

@[simp]
theorem derivedSeries_zero (A : Type*) [SubtractiveBCKAlgebra A] :
    derivedSeries A 0 = ⊤ := by rfl

theorem derivedSeries_one (A : Type*) [SubtractiveBCKAlgebra A] :
    derivedSeries A 1 = derivedSubalgebra A := by
  rw [derivedSeries, derivedSeries_zero, derivedSubalgebra_def]; rfl

@[simp]
theorem derivedSeries_succ (A : Type*) [SubtractiveBCKAlgebra A] (k : ℕ) :
    derivedSeries A (k + 1) = commSubalgebra (derivedSeries A k) (derivedSeries A k) := by rfl

/-- A subtractive BCK-algebra $\mathbf{A}$ is *solvable* if $\mathbf{A}^{(n)} = \{0\}$ for some
$n \in \mathbb{N}$. -/
def IsSolvable (A : Type*) [SubtractiveBCKAlgebra A] : Prop :=
  ∃ n : ℕ, derivedSeries A n = ⊥

/-- Characterization lemma for `IsSolvable`. -/
theorem isSolvable_iff (A : Type*) [SubtractiveBCKAlgebra A] :
    IsSolvable A ↔ ∃ n : ℕ, derivedSeries A n = ⊥ := by rfl

/-- Section 3 (`Nilpotent_BCK-algebras__draft_2_.tex:350-353`): The *derived ideal*
$\mathrm{DI}(\mathbf{A}) := (\mathbf{A}']$, the ideal generated by the derived subalgebra
$\mathbf{A}'$. -/
def derivedIdeal (A : Type*) [SubtractiveBCKAlgebra A] : BCKIdeal A :=
  BCKIdeal.closure (derivedSubalgebra A : Set A)

/-- Definition lemma for `derivedIdeal`. -/
theorem derivedIdeal_def (A : Type*) [SubtractiveBCKAlgebra A] :
    derivedIdeal A = BCKIdeal.closure (derivedSubalgebra A : Set A) := by rfl

/-- Section 3 (`Nilpotent_BCK-algebras__draft_2_.tex:404-406`): The *commutativization*
$\mathbf{A}^{\mathrm{comm}} := \mathbf{A} / \mathrm{DI}(\mathbf{A})$. -/
abbrev Commutativization (A : Type*) [SubtractiveBCKAlgebra A] : Type _ :=
  BCKIdeal.Quotient (derivedIdeal A)

/-- Natural projection $\pi : \mathbf{A} \to \mathbf{A}^{\mathrm{comm}}$. -/
@[expose]
def commutativizationMk (A : Type*) [SubtractiveBCKAlgebra A] :
    BCKHom A (Commutativization A) :=
  BCKIdeal.Quotient.mk (derivedIdeal A)

theorem commutativizationMk_def (A : Type*) [SubtractiveBCKAlgebra A] :
    commutativizationMk A = BCKIdeal.Quotient.mk (derivedIdeal A) := rfl

end Section3Defs

section Section4And5Defs

/-- Section 4 (`Nilpotent_BCK-algebras__draft_2_.tex:469-473`): An *ascending central series* of
$\mathbf{A}$ is a sequence of subalgebras
$\{0\} = \mathbf{B}_0 \le \mathbf{B}_1 \le \cdots \le \mathbf{A}$ with
$[\mathbf{B}_{i+1}, \mathbf{A}] \le \mathbf{B}_i$. -/
structure IsAscendingCentralSeries (A : Type*) [SubtractiveBCKAlgebra A]
    (seq : ℕ → BCKSubalgebra A) : Prop where
  /-- Initial term is trivial: $\mathbf{B}_0 = \{0\}$. -/
  zero_eq : seq 0 = ⊥
  /-- The sequence is ascending: $\mathbf{B}_i \le \mathbf{B}_{i+1}$. -/
  monotone : Monotone seq
  /-- Centrality condition: $[\mathbf{B}_{i+1}, \mathbf{A}] \le \mathbf{B}_i$. -/
  central (i : ℕ) : commSubalgebra (seq (i + 1)) Set.univ ≤ seq i

/-- Section 4 (`Nilpotent_BCK-algebras__draft_2_.tex:474-476`): A *descending central series* of
$\mathbf{A}$ is a sequence of subalgebras
$\mathbf{A} = \mathbf{B}_0 \ge \mathbf{B}_1 \ge \cdots \ge \{0\}$ with
$[\mathbf{B}_i, \mathbf{A}] \le \mathbf{B}_{i+1}$. -/
structure IsDescendingCentralSeries (A : Type*) [SubtractiveBCKAlgebra A]
    (seq : ℕ → BCKSubalgebra A) : Prop where
  /-- Initial term is the whole algebra: $\mathbf{B}_0 = \mathbf{A}$. -/
  zero_eq : seq 0 = ⊤
  /-- The sequence is descending: $\mathbf{B}_{i+1} \le \mathbf{B}_i$. -/
  antitone : Antitone seq
  /-- Centrality condition: $[\mathbf{B}_i, \mathbf{A}] \le \mathbf{B}_{i+1}$. -/
  central (i : ℕ) : commSubalgebra (seq i) Set.univ ≤ seq (i + 1)

/-- Left-normed pseudocommutator $[x, y_1, \dots, y_n] := [\cdots[[x, y_1], y_2], \dots, y_n]$
(`Nilpotent_BCK-algebras__draft_2_.tex:484-485`). -/
@[expose]
def iteratedPseudoComm {A : Type*} [SubtractiveBCKAlgebra A] (x : A) (ys : List A) : A :=
  ys.foldl pseudoComm x

@[simp]
theorem iteratedPseudoComm_nil {A : Type*} [SubtractiveBCKAlgebra A] (x : A) :
    iteratedPseudoComm x [] = x := rfl

@[simp]
theorem iteratedPseudoComm_cons {A : Type*} [SubtractiveBCKAlgebra A] (x y : A) (ys : List A) :
    iteratedPseudoComm x (y :: ys) = iteratedPseudoComm (pseudoComm x y) ys := rfl

@[simp]
theorem iteratedPseudoComm_append {A : Type*} [SubtractiveBCKAlgebra A] (x : A) (ys zs : List A) :
    iteratedPseudoComm x (ys ++ zs) = iteratedPseudoComm (iteratedPseudoComm x ys) zs :=
  List.foldl_append

/-- Generator set $\{x \in \mathbf{A} \mid [x, y_1, \dots, y_n] = 0 \text{ for all }
y_1, \dots, y_n \in \mathbf{A}\}$ for the $n$-th upper central term. -/
def upperCentralGenSet (A : Type*) [SubtractiveBCKAlgebra A] (n : ℕ) : Set A :=
  {x : A | ∀ ys : List A, ys.length = n → iteratedPseudoComm x ys = 0}

theorem upperCentralGenSet_def (A : Type*) [SubtractiveBCKAlgebra A] (n : ℕ) :
    upperCentralGenSet A n =
      {x : A | ∀ ys : List A, ys.length = n → iteratedPseudoComm x ys = 0} := by
  rfl

@[simp]
theorem mem_upperCentralGenSet {A : Type*} [SubtractiveBCKAlgebra A] {n : ℕ} {x : A} :
    x ∈ upperCentralGenSet A n ↔ ∀ ys : List A, ys.length = n → iteratedPseudoComm x ys = 0 := by
  rfl

/-- The *upper central series* $Z_0(\mathbf{A}) := \{0\}$ and for $n \ge 1$,
$Z_n(\mathbf{A}) := \langle \{x \in \mathbf{A} \mid [x, y_1, \dots, y_n] = 0 \text{ for all }
y_1, \dots, y_n \in \mathbf{A}\} \rangle$
(`Nilpotent_BCK-algebras__draft_2_.tex:485-488`). -/
def upperCentralSeries (A : Type*) [SubtractiveBCKAlgebra A] : ℕ → BCKSubalgebra A
  | 0 => ⊥
  | n + 1 => BCKSubalgebra.closure (upperCentralGenSet A (n + 1))

@[simp]
theorem upperCentralSeries_zero (A : Type*) [SubtractiveBCKAlgebra A] :
    upperCentralSeries A 0 = ⊥ := by rfl

@[simp]
theorem upperCentralSeries_succ (A : Type*) [SubtractiveBCKAlgebra A] (n : ℕ) :
    upperCentralSeries A (n + 1) = BCKSubalgebra.closure (upperCentralGenSet A (n + 1)) := by rfl

/-- The *lower central series* $\mathbf{A}_{(0)} := \mathbf{A}$, $\mathbf{A}_{(k+1)} :=
[\mathbf{A}_{(k)}, \mathbf{A}]$ (`Nilpotent_BCK-algebras__draft_2_.tex:537`). -/
def lowerCentralSeries (A : Type*) [SubtractiveBCKAlgebra A] : ℕ → BCKSubalgebra A
  | 0 => ⊤
  | k + 1 => commSubalgebra (lowerCentralSeries A k) Set.univ

@[simp]
theorem lowerCentralSeries_zero (A : Type*) [SubtractiveBCKAlgebra A] :
    lowerCentralSeries A 0 = ⊤ := by rfl

theorem lowerCentralSeries_one (A : Type*) [SubtractiveBCKAlgebra A] :
    lowerCentralSeries A 1 = derivedSubalgebra A := by
  rw [lowerCentralSeries, lowerCentralSeries_zero, derivedSubalgebra_def]; rfl

@[simp]
theorem lowerCentralSeries_succ (A : Type*) [SubtractiveBCKAlgebra A] (k : ℕ) :
    lowerCentralSeries A (k + 1) = commSubalgebra (lowerCentralSeries A k) Set.univ := by rfl

/-- Section 4 (`Nilpotent_BCK-algebras__draft_2_.tex:477`): A subtractive BCK-algebra
$\mathbf{A}$ is *nilpotent* if it admits an ascending central series reaching $\mathbf{A}$ in
finitely many steps (equivalently, a descending central series reaching $\{0\}$ in finitely many
steps). -/
def IsNilpotent (A : Type*) [SubtractiveBCKAlgebra A] : Prop :=
  ∃ (seq : ℕ → BCKSubalgebra A) (n : ℕ), IsAscendingCentralSeries A seq ∧ seq n = ⊤

theorem isNilpotent_iff (A : Type*) [SubtractiveBCKAlgebra A] :
    IsNilpotent A ↔
      ∃ (seq : ℕ → BCKSubalgebra A) (n : ℕ), IsAscendingCentralSeries A seq ∧ seq n = ⊤ := by
  rfl

/-- The *nilpotence class* of a nilpotent BCK-algebra $\mathbf{A}$: the minimum length of a finite
central series, equivalently $\min \{n \in \mathbb{N} \mid \mathbf{A}_{(n)} = \{0\}\}$
(defaulting to $0$ when $\mathbf{A}$ is not nilpotent). -/
noncomputable def nilpotenceClass (A : Type*) [SubtractiveBCKAlgebra A] : ℕ := by
  classical
  exact if h : ∃ n : ℕ, lowerCentralSeries A n = ⊥ then Nat.find h else 0

theorem nilpotenceClass_eq_find {A : Type*} [SubtractiveBCKAlgebra A]
    (h : ∃ n : ℕ, lowerCentralSeries A n = ⊥) :
    nilpotenceClass A =
      @Nat.find (fun n : ℕ ↦ lowerCentralSeries A n = ⊥)
        (fun _ ↦ Classical.propDecidable _) h := by
  classical
  unfold nilpotenceClass
  simp only [dite_eq_left h]

/-- Elements of Wroński's 3-sorted algebra $\mathbf{U} = N \cup A \cup B$ (`\cite{wronski83}`,
`Nilpotent_BCK-algebras__draft_2_.tex:750-759`):
- `num n` represents $n \in N = \{0, 1, 2, \dots\}$,
- `a n` represents $a_n \in A$,
- `b n` represents $b_n \in B$. -/
inductive WronskiElem : Type
  | num : ℕ → WronskiElem
  | a : ℕ → WronskiElem
  | b : ℕ → WronskiElem
  deriving DecidableEq

end Section4And5Defs

end

end Papers.arxiv_2507_08976
