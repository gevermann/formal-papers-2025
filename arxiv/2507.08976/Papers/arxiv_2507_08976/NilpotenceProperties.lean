module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Order
import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2507_08976.CentralSeries

/-!
# Closure Properties of Nilpotent BCK-Algebras

This module formalizes the closure properties from Section 5 of C. Matthew
Evans, *Nilpotent BCK-algebras* (`arXiv:2507.08976`, v3, `Nilpotent_BCK-algebras__draft_2_.tex`,
Theorem `\ref{not quite pseudo}`, lines 655–690): inheritance of nilpotence and upper bounds on
nilpotence class under subalgebras, surjective homomorphic images, ideal quotients, and finite
direct products.

## Main declarations

- `lowerCentralSeries_subalgebra_le`, `BCKSubalgebra.isNilpotent`,
  `BCKSubalgebra.nilpotenceClass_le`, `BCKSubalgebra.isCommutative`: subalgebra closure and
  class bound (`Nilpotent_BCK-algebras__draft_2_.tex:660-662`).
- `map_lowerCentralSeries_of_surjective`, `isNilpotent_of_surjective`,
  `nilpotenceClass_le_of_surjective`, `isNilpotent_quotient`, `nilpotenceClass_quotient_le`:
  surjective homomorphic image and ideal-quotient closure
  (`Nilpotent_BCK-algebras__draft_2_.tex:677-689, 701`).
- `lowerCentralSeries_prod`, `isNilpotent_prod_iff`, `nilpotenceClass_prod`,
  `isNilpotent_iff_of_bijective`, `nilpotenceClass_eq_of_bijective`, `isNilpotent_pi_iff`,
  `nilpotenceClass_pi`: finite direct product closure and $\max$-class formula
  (`Nilpotent_BCK-algebras__draft_2_.tex:664-675`).

## Source correspondence

Corresponds to `Nilpotent_BCK-algebras__draft_2_.tex` (Section 5, Theorem `\ref{not quite
pseudo}`, lines 655–703):

- Subalgebras (`Nilpotent_BCK-algebras__draft_2_.tex:660-662`):
  `lowerCentralSeries_subalgebra_le`, `BCKSubalgebra.isNilpotent`,
  `BCKSubalgebra.nilpotenceClass_le`, `BCKSubalgebra.isCommutative`.
- Surjective homomorphisms and quotients (`Nilpotent_BCK-algebras__draft_2_.tex:677-689, 701`):
  `map_lowerCentralSeries_of_surjective`, `isNilpotent_of_surjective`,
  `nilpotenceClass_le_of_surjective`, `isNilpotent_quotient`, `nilpotenceClass_quotient_le`.
- Finite direct products (`Nilpotent_BCK-algebras__draft_2_.tex:664-675`):
  `lowerCentralSeries_prod`, `isNilpotent_prod_iff`, `nilpotenceClass_prod`,
  `isNilpotent_iff_of_bijective`, `nilpotenceClass_eq_of_bijective`, `isNilpotent_pi_iff`,
  `nilpotenceClass_pi`.
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section SubalgebrasAndHomomorphisms

variable {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]

/-- Theorem `\ref{not quite pseudo}` (subalgebras,
`Nilpotent_BCK-algebras__draft_2_.tex:660-662`): For any subalgebra $\mathbf{B} \le \mathbf{A}$,
$\mathbf{B}_{(n)} \le \mathbf{A}_{(n)}$ for all $n \in \mathbb{N}$. -/
theorem lowerCentralSeries_subalgebra_le (S : BCKSubalgebra A) (n : ℕ) :
    ∀ x ∈ lowerCentralSeries S n, (x : A) ∈ lowerCentralSeries A n := by
  induction n with
  | zero =>
    intro x _
    rw [lowerCentralSeries_zero]
    exact BCKSubalgebra.mem_top (x : A)
  | succ k ih =>
    intro x hx
    rw [lowerCentralSeries_succ, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
    induction hx with
    | basic hx =>
      rcases hx with ⟨s, hs, t, _, rfl⟩
      rw [lowerCentralSeries_succ, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure ⟨(s : A), ih s hs, (t : A), Set.mem_univ _, rfl⟩
    | zero => exact (lowerCentralSeries A (k + 1)).zero_mem
    | bckSub _ _ ih₁ ih₂ => exact (lowerCentralSeries A (k + 1)).bckSub_mem ih₁ ih₂

/-- Theorem `\ref{not quite pseudo}` (subalgebras): Subalgebras of nilpotent BCK-algebras are
nilpotent, with nilpotence class at most that of the ambient algebra. -/
theorem BCKSubalgebra.isNilpotent (S : BCKSubalgebra A) (h : IsNilpotent A) :
    IsNilpotent S := by
  rcases (isNilpotent_iff_lowerCentralSeries A).1 h with ⟨n, hn⟩
  refine (isNilpotent_iff_lowerCentralSeries S).2 ⟨n, _root_.le_antisymm ?_ bot_le⟩
  intro x hx
  have hmem : (x : A) ∈ lowerCentralSeries A n := lowerCentralSeries_subalgebra_le S n x hx
  rw [hn, BCKSubalgebra.mem_bot] at hmem
  exact BCKSubalgebra.mem_bot.2 (Subtype.ext hmem)

/-- Nilpotence class of a subalgebra is bounded above by the nilpotence class of the ambient
algebra. -/
theorem BCKSubalgebra.nilpotenceClass_le (S : BCKSubalgebra A) (h : IsNilpotent A) :
    nilpotenceClass S ≤ nilpotenceClass A := by
  refine (nilpotenceClass_le_of_lowerCentralSeries_eq_bot (_root_.le_antisymm ?_ bot_le)).2
  intro x hx
  have hmem : (x : A) ∈ lowerCentralSeries A (nilpotenceClass A) :=
    lowerCentralSeries_subalgebra_le S (nilpotenceClass A) x hx
  rw [lowerCentralSeries_nilpotenceClass h, BCKSubalgebra.mem_bot] at hmem
  exact BCKSubalgebra.mem_bot.2 (Subtype.ext hmem)

/-- Subalgebras of commutative BCK-algebras are commutative. -/
theorem BCKSubalgebra.isCommutative (S : BCKSubalgebra A) (h : IsCommutative A) :
    IsCommutative S :=
  fun x y ↦ Subtype.ext (h x y)

/-- Theorem `\ref{not quite pseudo}` (surjective images,
`Nilpotent_BCK-algebras__draft_2_.tex:677-686`): If $\varphi : \mathbf{A} \to \mathbf{B}$ is a
surjective BCK-homomorphism, then $\varphi(\mathbf{A}_{(n)}) = \mathbf{B}_{(n)}$ for all
$n \in \mathbb{N}$. -/
theorem map_lowerCentralSeries_of_surjective {φ : BCKHom A B} (hφ : Function.Surjective φ)
    (n : ℕ) :
    φ '' (lowerCentralSeries A n : Set A) = (lowerCentralSeries B n : Set B) := by
  induction n with
  | zero =>
    ext b
    simp only [lowerCentralSeries_zero, Set.mem_image, SetLike.mem_coe,
      BCKSubalgebra.mem_top, true_and, iff_true]
    exact hφ b
  | succ k ih =>
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      change x ∈ lowerCentralSeries A (k + 1) at hx
      rw [lowerCentralSeries_succ, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hx
      induction hx with
      | basic hx =>
        rcases hx with ⟨s, hs, a, _, rfl⟩
        have hsB : φ s ∈ lowerCentralSeries B k := by
          change φ s ∈ (lowerCentralSeries B k : Set B)
          rw [← ih]
          exact ⟨s, hs, rfl⟩
        rw [map_pseudoComm, lowerCentralSeries_succ, commSubalgebra_def]
        exact BCKSubalgebra.subset_closure ⟨φ s, hsB, φ a, Set.mem_univ _, rfl⟩
      | zero =>
        rw [φ.map_zero]
        exact (lowerCentralSeries B (k + 1)).zero_mem
      | bckSub _ _ ih₁ ih₂ =>
        rw [φ.map_bckSub]
        exact (lowerCentralSeries B (k + 1)).bckSub_mem ih₁ ih₂
    · intro b hb
      change b ∈ lowerCentralSeries B (k + 1) at hb
      rw [lowerCentralSeries_succ, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hb
      induction hb with
      | basic hb =>
        rcases hb with ⟨t, ht, y, _, rfl⟩
        have ht' : t ∈ φ '' (lowerCentralSeries A k : Set A) := ih.symm ▸ ht
        rcases ht' with ⟨s, hs, rfl⟩
        rcases hφ y with ⟨a, rfl⟩
        refine ⟨pseudoComm s a, ?_, map_pseudoComm φ s a⟩
        rw [lowerCentralSeries_succ, commSubalgebra_def]
        exact BCKSubalgebra.subset_closure ⟨s, hs, a, Set.mem_univ _, rfl⟩
      | zero =>
        exact ⟨0, (lowerCentralSeries A (k + 1)).zero_mem, φ.map_zero⟩
      | bckSub _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨x₁, hx₁, rfl⟩
        rcases ih₂ with ⟨x₂, hx₂, rfl⟩
        exact ⟨bckSub x₁ x₂, (lowerCentralSeries A (k + 1)).bckSub_mem hx₁ hx₂, φ.map_bckSub x₁ x₂⟩

/-- Theorem `\ref{not quite pseudo}` (surjective images,
`Nilpotent_BCK-algebras__draft_2_.tex:688`): Surjective homomorphic images of nilpotent
BCK-algebras are nilpotent, with nilpotence class at most that of the domain. -/
theorem isNilpotent_of_surjective {φ : BCKHom A B} (hφ : Function.Surjective φ)
    (h : IsNilpotent A) :
    IsNilpotent B := by
  rcases (isNilpotent_iff_lowerCentralSeries A).1 h with ⟨n, hn⟩
  refine (isNilpotent_iff_lowerCentralSeries B).2 ⟨n, _root_.le_antisymm ?_ bot_le⟩
  intro b hb
  have hb' : b ∈ φ '' (lowerCentralSeries A n : Set A) :=
    (map_lowerCentralSeries_of_surjective hφ n).symm ▸ hb
  rcases hb' with ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, hn, BCKSubalgebra.mem_bot] at ha
  rw [ha, φ.map_zero]
  exact BCKSubalgebra.mem_bot.2 rfl

/-- Nilpotence class of a surjective homomorphic image is bounded above by that of the domain. -/
theorem nilpotenceClass_le_of_surjective {φ : BCKHom A B} (hφ : Function.Surjective φ)
    (h : IsNilpotent A) :
    nilpotenceClass B ≤ nilpotenceClass A := by
  refine (nilpotenceClass_le_of_lowerCentralSeries_eq_bot (_root_.le_antisymm ?_ bot_le)).2
  intro b hb
  have hb' : b ∈ φ '' (lowerCentralSeries A (nilpotenceClass A) : Set A) :=
    (map_lowerCentralSeries_of_surjective hφ (nilpotenceClass A)).symm ▸ hb
  rcases hb' with ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, lowerCentralSeries_nilpotenceClass h, BCKSubalgebra.mem_bot] at ha
  rw [ha, φ.map_zero]
  exact BCKSubalgebra.mem_bot.2 rfl

/-- Theorem `\ref{not quite pseudo}` (quotients, `Nilpotent_BCK-algebras__draft_2_.tex:701`):
Every quotient $\mathbf{A}/I$ of a nilpotent BCK-algebra by an ideal $I \trianglelefteq \mathbf{A}$
is nilpotent. -/
theorem isNilpotent_quotient (I : BCKIdeal A) (h : IsNilpotent A) :
    IsNilpotent (BCKIdeal.Quotient I) :=
  isNilpotent_of_surjective (BCKIdeal.Quotient.mk_surjective I) h

/-- Nilpotence class of $\mathbf{A}/I$ is at most that of $\mathbf{A}$. -/
theorem nilpotenceClass_quotient_le (I : BCKIdeal A) (h : IsNilpotent A) :
    nilpotenceClass (BCKIdeal.Quotient I) ≤ nilpotenceClass A :=
  nilpotenceClass_le_of_surjective (BCKIdeal.Quotient.mk_surjective I) h

end SubalgebrasAndHomomorphisms

section Products

/-- Lower central series of a binary direct product: $(\mathbf{A} \times \mathbf{B})_n =
\mathbf{A}_n \times \mathbf{B}_n$. -/
theorem lowerCentralSeries_prod (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (n : ℕ) :
    lowerCentralSeries (A × B) n =
      prodSubalgebra (lowerCentralSeries A n) (lowerCentralSeries B n) := by
  induction n with
  | zero =>
    ext ⟨a, b⟩
    simp only [lowerCentralSeries_zero, BCKSubalgebra.mem_top, mem_prodSubalgebra, true_and]
  | succ k ih =>
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_succ, ih]
    have huniv : (Set.univ : Set (A × B)) = (Set.univ : Set A) ×ˢ (Set.univ : Set B) :=
      Set.univ_prod_univ.symm
    have hcoe : (prodSubalgebra (lowerCentralSeries A k) (lowerCentralSeries B k) : Set (A × B)) =
        (lowerCentralSeries A k : Set A) ×ˢ (lowerCentralSeries B k : Set B) := rfl
    rw [hcoe, huniv]
    exact commSubalgebra_subalgebra_prod (lowerCentralSeries A k) ⊤ (lowerCentralSeries B k) ⊤

/-- Binary direct product of nilpotent BCK-algebras is nilpotent (and conversely). -/
theorem isNilpotent_prod_iff (A B : Type*) [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B] :
    IsNilpotent (A × B) ↔ IsNilpotent A ∧ IsNilpotent B := by
  have heq : ∀ n : ℕ, lowerCentralSeries (A × B) n = ⊥ ↔
      lowerCentralSeries A n = ⊥ ∧ lowerCentralSeries B n = ⊥ := by
    intro n
    rw [lowerCentralSeries_prod]
    constructor
    · intro h
      refine ⟨_root_.le_antisymm ?_ bot_le, _root_.le_antisymm ?_ bot_le⟩
      · intro a ha
        have hmem : (a, (0 : B)) ∈ prodSubalgebra (lowerCentralSeries A n)
            (lowerCentralSeries B n) := ⟨ha, (lowerCentralSeries B n).zero_mem⟩
        rw [h, BCKSubalgebra.mem_bot, Prod.mk_eq_zero] at hmem
        exact BCKSubalgebra.mem_bot.2 hmem.1
      · intro b hb
        have hmem : ((0 : A), b) ∈ prodSubalgebra (lowerCentralSeries A n)
            (lowerCentralSeries B n) := ⟨(lowerCentralSeries A n).zero_mem, hb⟩
        rw [h, BCKSubalgebra.mem_bot, Prod.mk_eq_zero] at hmem
        exact BCKSubalgebra.mem_bot.2 hmem.2
    · rintro ⟨hA, hB⟩
      ext ⟨a, b⟩
      simp only [mem_prodSubalgebra, hA, hB, BCKSubalgebra.mem_bot, Prod.mk_eq_zero]
  rw [isNilpotent_iff_lowerCentralSeries, isNilpotent_iff_lowerCentralSeries,
    isNilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨n, hn⟩
    rcases (heq n).1 hn with ⟨hA, hB⟩
    exact ⟨⟨n, hA⟩, ⟨n, hB⟩⟩
  · rintro ⟨⟨n, hA⟩, ⟨m, hB⟩⟩
    refine ⟨max n m, (heq (max n m)).2 ⟨?_, ?_⟩⟩
    · exact _root_.le_antisymm
        (_root_.le_trans ((lowerCentralSeries_isDescendingCentralSeries A).antitone
          (le_max_left n m)) hA.le)
        bot_le
    · exact _root_.le_antisymm
        (_root_.le_trans ((lowerCentralSeries_isDescendingCentralSeries B).antitone
          (le_max_right n m)) hB.le)
        bot_le

/-- Nilpotence class of a binary direct product equals the maximum of the factor classes. -/
theorem nilpotenceClass_prod {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    (hA : IsNilpotent A) (hB : IsNilpotent B) :
    nilpotenceClass (A × B) = max (nilpotenceClass A) (nilpotenceClass B) := by
  have hAB : IsNilpotent (A × B) := (isNilpotent_prod_iff A B).2 ⟨hA, hB⟩
  apply Nat.le_antisymm
  · refine (nilpotenceClass_le_of_lowerCentralSeries_eq_bot ?_).2
    rw [lowerCentralSeries_prod]
    ext ⟨a, b⟩
    simp only [mem_prodSubalgebra, BCKSubalgebra.mem_bot, Prod.mk_eq_zero]
    constructor
    · rintro ⟨ha, hb⟩
      have ha' := (lowerCentralSeries_isDescendingCentralSeries A).antitone
        (le_max_left (nilpotenceClass A) (nilpotenceClass B)) ha
      have hb' := (lowerCentralSeries_isDescendingCentralSeries B).antitone
        (le_max_right (nilpotenceClass A) (nilpotenceClass B)) hb
      rw [SetLike.mem_coe, lowerCentralSeries_nilpotenceClass hA, BCKSubalgebra.mem_bot] at ha'
      rw [SetLike.mem_coe, lowerCentralSeries_nilpotenceClass hB, BCKSubalgebra.mem_bot] at hb'
      exact ⟨ha', hb'⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨(lowerCentralSeries A _).zero_mem, (lowerCentralSeries B _).zero_mem⟩
  · apply max_le
    · exact nilpotenceClass_le_of_surjective (fun b ↦ ⟨(b, 0), rfl⟩)
        (φ := ⟨Prod.fst, rfl, fun _ _ ↦ rfl⟩) hAB
    · exact nilpotenceClass_le_of_surjective (fun b ↦ ⟨(0, b), rfl⟩)
        (φ := ⟨Prod.snd, rfl, fun _ _ ↦ rfl⟩) hAB

/-- Bijective BCK-homomorphisms preserve `IsNilpotent`. -/
theorem isNilpotent_iff_of_bijective {A B : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra B] (φ : BCKHom A B) (hφ : Function.Bijective φ) :
    IsNilpotent A ↔ IsNilpotent B := by
  refine ⟨isNilpotent_of_surjective hφ.2, fun hB ↦ ?_⟩
  rcases (isNilpotent_iff_lowerCentralSeries B).1 hB with ⟨n, hn⟩
  refine (isNilpotent_iff_lowerCentralSeries A).2 ⟨n, _root_.le_antisymm ?_ bot_le⟩
  intro a ha
  have hmem : φ a ∈ (lowerCentralSeries B n : Set B) :=
    (map_lowerCentralSeries_of_surjective hφ.2 n) ▸ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, hn, BCKSubalgebra.mem_bot] at hmem
  exact BCKSubalgebra.mem_bot.2 (hφ.1 (hmem.trans φ.map_zero.symm))

/-- Bijective BCK-homomorphisms preserve `nilpotenceClass`. -/
theorem nilpotenceClass_eq_of_bijective {A B : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra B] (φ : BCKHom A B) (hφ : Function.Bijective φ)
    (hA : IsNilpotent A) :
    nilpotenceClass A = nilpotenceClass B := by
  have hB : IsNilpotent B := isNilpotent_of_surjective hφ.2 hA
  apply Nat.le_antisymm
  · refine (nilpotenceClass_le_of_lowerCentralSeries_eq_bot (_root_.le_antisymm ?_ bot_le)).2
    intro a ha
    have hmem : φ a ∈ (lowerCentralSeries B (nilpotenceClass B) : Set B) :=
      (map_lowerCentralSeries_of_surjective hφ.2 (nilpotenceClass B)) ▸ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, lowerCentralSeries_nilpotenceClass hB, BCKSubalgebra.mem_bot] at hmem
    exact BCKSubalgebra.mem_bot.2 (hφ.1 (hmem.trans φ.map_zero.symm))
  · exact nilpotenceClass_le_of_surjective hφ.2 hA

private def piSplitHom {ι : Type*} (C : ι → Type*) [∀ i, SubtractiveBCKAlgebra (C i)] (a : ι) :
    BCKHom (∀ i, C i) (C a × (∀ j : {j : ι // j ≠ a}, C j)) where
  toFun f := (f a, fun j ↦ f j.1)
  map_zero' := rfl
  map_bckSub' _ _ := rfl

private theorem piSplitHom_bijective {ι : Type*} (C : ι → Type*)
    [∀ i, SubtractiveBCKAlgebra (C i)] (a : ι) :
    Function.Bijective (piSplitHom C a) := by
  classical
  constructor
  · intro f g hfg
    ext i
    by_cases hia : i = a
    · subst hia; exact congrArg Prod.fst hfg
    · exact congrFun (congrArg Prod.snd hfg) ⟨i, hia⟩
  · rintro ⟨ca, fs⟩
    refine ⟨fun i ↦ if hi : i = a then hi ▸ ca else fs ⟨i, hi⟩, Prod.ext ?_ ?_⟩
    · dsimp only
      exact dite_eq_left rfl
    · funext j
      dsimp only
      exact dite_eq_right j.2

private lemma card_subtype_ne_add_one {κ : Type*} [Fintype κ] [DecidableEq κ] (a : κ) :
    Fintype.card {j : κ // j ≠ a} + 1 = Fintype.card κ := by
  rw [Fintype.card_subtype_compl (· = a), Fintype.card_unique (α := {x : κ // x = a})]
  have hpos : 1 ≤ Fintype.card κ := Fintype.card_pos_iff.2 ⟨a⟩
  omega

/-- Theorem `\ref{not quite pseudo}` (finite products,
`Nilpotent_BCK-algebras__draft_2_.tex:664-675`): A finite direct product
$\prod_{i \in I} \mathbf{A}_i$ is nilpotent if and only if each factor $\mathbf{A}_i$ is
nilpotent. -/
theorem isNilpotent_pi_iff.{u, v} {ι : Type u} [Finite ι] (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] :
    IsNilpotent (∀ i, C i) ↔ ∀ i, IsNilpotent (C i) := by
  classical
  have hcard : ∀ (m : ℕ) (κ : Type u) [Fintype κ] (D : κ → Type v)
      [∀ i, SubtractiveBCKAlgebra (D i)], Fintype.card κ = m →
      (IsNilpotent (∀ i, D i) ↔ ∀ i, IsNilpotent (D i)) := by
    intro m
    induction m with
    | zero =>
      intro κ _ D _ h0
      have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
      simp only [IsEmpty.forall_iff, iff_true]
      refine (isNilpotent_iff_lowerCentralSeries (∀ i, D i)).2
        ⟨0, _root_.le_antisymm ?_ bot_le⟩
      intro f _
      exact BCKSubalgebra.mem_bot.2 (Subsingleton.elim f 0)
    | succ m ih =>
      intro κ _ D _ hm
      have hne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
      rcases hne with ⟨a⟩
      have hsubcard : Fintype.card {j : κ // j ≠ a} = m := by
        have h1 := card_subtype_ne_add_one a
        omega
      rw [isNilpotent_iff_of_bijective (piSplitHom D a) (piSplitHom_bijective D a),
        isNilpotent_prod_iff, ih {j : κ // j ≠ a} (fun j ↦ D j.1) hsubcard]
      constructor
      · rintro ⟨ha, hrest⟩ i
        by_cases hia : i = a
        · subst hia; exact ha
        · exact hrest ⟨i, hia⟩
      · intro hall
        exact ⟨hall a, fun j ↦ hall j.1⟩
  have : Fintype ι := Fintype.ofFinite ι
  exact hcard (Fintype.card ι) ι C rfl

/-- Theorem `\ref{not quite pseudo}` (finite products, class formula,
`Nilpotent_BCK-algebras__draft_2_.tex:675`): If every factor $\mathbf{A}_i$ in a finite direct
product is nilpotent, then $\mathrm{class}(\prod_{i \in I} \mathbf{A}_i) =
\sup_{i \in I} \mathrm{class}(\mathbf{A}_i)$. -/
theorem nilpotenceClass_pi.{u, v} {ι : Type u} [Fintype ι] (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] (h : ∀ i, IsNilpotent (C i)) :
    nilpotenceClass (∀ i, C i) = Finset.univ.sup fun i ↦ nilpotenceClass (C i) := by
  classical
  have hcard : ∀ (m : ℕ) (κ : Type u) [Fintype κ] (D : κ → Type v)
      [∀ i, SubtractiveBCKAlgebra (D i)], Fintype.card κ = m →
      (∀ i, IsNilpotent (D i)) →
      nilpotenceClass (∀ i, D i) = Finset.univ.sup fun i ↦ nilpotenceClass (D i) := by
    intro m
    induction m with
    | zero =>
      intro κ _ D _ h0 _
      have hemp : IsEmpty κ := Fintype.card_eq_zero_iff.1 h0
      have huniv : (Finset.univ : Finset κ) = ∅ := Finset.univ_eq_empty
      rw [huniv, Finset.sup_empty]
      refine Nat.eq_zero_of_le_zero (nilpotenceClass_le_of_lowerCentralSeries_eq_bot
        (_root_.le_antisymm ?_ bot_le)).2
      intro f _
      exact BCKSubalgebra.mem_bot.2 (Subsingleton.elim f 0)
    | succ m ih =>
      intro κ _ D _ hm hD
      have hne : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
      rcases hne with ⟨a⟩
      have hsubcard : Fintype.card {j : κ // j ≠ a} = m := by
        have h1 := card_subtype_ne_add_one a
        omega
      have hrestNil : IsNilpotent (∀ j : {j : κ // j ≠ a}, D j.1) :=
        (isNilpotent_pi_iff (fun j : {j : κ // j ≠ a} ↦ D j.1)).2 (fun j ↦ hD j.1)
      rw [nilpotenceClass_eq_of_bijective (piSplitHom D a) (piSplitHom_bijective D a)
          ((isNilpotent_pi_iff D).2 hD),
        nilpotenceClass_prod (hD a) hrestNil,
        ih {j : κ // j ≠ a} (fun j ↦ D j.1) hsubcard (fun j ↦ hD j.1)]
      apply Nat.le_antisymm
      · apply max_le
        · exact Finset.le_sup (f := fun i ↦ nilpotenceClass (D i)) (Finset.mem_univ a)
        · rw [Finset.sup_le_iff]
          intro j _
          exact Finset.le_sup (f := fun i ↦ nilpotenceClass (D i)) (Finset.mem_univ j.1)
      · rw [Finset.sup_le_iff]
        intro i _
        by_cases hia : i = a
        · subst hia; exact le_max_left _ _
        · exact le_trans
            (Finset.le_sup (f := fun j : {j : κ // j ≠ a} ↦ nilpotenceClass (D j.1))
              (Finset.mem_univ ⟨i, hia⟩))
            (le_max_right _ _)
  exact hcard (Fintype.card ι) ι C rfl h

end Products

end

end Papers.arxiv_2507_08976
