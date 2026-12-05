module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Commuting degree for
   BCK-algebras", arXiv:2504.17283v1, https://arxiv.org/abs/2504.17283v1. Original paper copyright
   (c) 2025 C. Matthew Evans, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17283.Constructions
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Tactic.Positivity

/-!
# Commuting Degrees, Sharp Bounds, and Extremal Families $\mathbf{B}_n$ and $\mathbf{M}_n$

This module formalizes Section 3.1–3.3 of C. Matthew Evans, *Commuting degrees for BCK-algebras*
(`arXiv:2504.17283v1`): commuting pairs $C(\mathbf{A})$, the commuting degree
$\mathrm{cd}(\mathbf{A}) = |C(\mathbf{A})| / |\mathbf{A}|^2$, the sharp lower and upper bounds
$(3n - 2)/n^2 \le \mathrm{cd}(\mathbf{A}) \le (n^2 - 2)/n^2$ for non-commutative BCK-algebras of
order $n$, Lemma 3.1, Theorem 3.2, Lemma 3.3, and Theorem 3.4.

## Main definitions and results

- `commutingPairs`, `commutingDegree`: $C(\mathbf{A})$ and $\mathrm{cd}(\mathbf{A})$
  (`Commuting_degrees.tex:194-195`), invariance under `BCKEquiv`, and equality with the first-order
  degree of satisfiability $\mathrm{ds}(\phi_{\mathrm{comm}}, \mathbf{A})$.
- `three_mul_card_sub_two_le_card_commutingPairs`, `min_commutingDegree_le`,
  `card_commutingPairs_eq_three_mul_sub_two_iff`: sharp lower bound $|C(\mathbf{A})| \ge 3n - 2$ and
  characterization of equality (`Commuting_degrees.tex:196-197`).
- `even_sq_sub_card_commutingPairs`, `card_commutingPairs_le_sq_sub_two_of_not_isCommutative`,
  `commutingDegree_le_max_of_not_isCommutative`: evenness of $n^2 - |C(\mathbf{A})|$ and sharp
  upper bound $\mathrm{cd}(\mathbf{A}) \le (n^2 - 2)/n^2$ for non-commutative BCK-algebras
  (`Commuting_degrees.tex:197, 442`).
- `card_commutingPairs_bckUnion2`, `commutingDegree_bckUnion2`: Lemma 3.1 (`\label{union with 2}`,
  `Commuting_degrees.tex:210-213`).
- `MaxCDIter`, `exists_max_commutingDegree`, `not_hasSomeFiniteSatisfiabilityGap_bckComm`:
  Theorem 3.2 (`\label{max cd}`, `Commuting_degrees.tex:215-226`) and the Section 1 corollary that
  the commutativity equation for BCK-algebras has no finite satisfiability gap
  (`Commuting_degrees.tex:128-129`).
- `card_commutingPairs_isekiExt`, `commutingDegree_isekiExt`: Lemma 3.3 (`\label{cd of sum}`,
  `Commuting_degrees.tex:257-260`).
- `MinCDAlgebra`, `MinCDAlgebra.equivIsekiExt`, `MinCDAlgebra.equivBCK3p`,
  `exists_min_commutingDegree`: Theorem 3.4 (`\label{min cd}`, `Commuting_degrees.tex:264-274`).
-/

public section

namespace Papers.arxiv_2504_17283

open SubtractiveBCKAlgebra FirstOrder FirstOrder.Language

/-! ## Section 3.1: Commuting Pairs $C(\mathbf{A})$ and Commuting Degree
$\mathrm{cd}(\mathbf{A})$ -/

/-- The finite set $C(\mathbf{A}) = \{(x, y) \in A^2 \mid x \wedge y = y \wedge x\}$ of commuting
pairs of a finite BCK-algebra $\mathbf{A}$ (`Commuting_degrees.tex:194`). -/
def commutingPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    Finset (A × A) :=
  Finset.univ.filter (fun p : A × A => bckMeet p.1 p.2 = bckMeet p.2 p.1)

@[simp]
theorem mem_commutingPairs {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A]
    {p : A × A} :
    p ∈ commutingPairs A ↔ BCKCommutes p.1 p.2 := by
  simp [commutingPairs]

/-- The *commuting degree* $\mathrm{cd}(\mathbf{A}) = |C(\mathbf{A})| / |\mathbf{A}|^2$ of a finite
BCK-algebra $\mathbf{A}$ (`Commuting_degrees.tex:194-195`). -/
def commutingDegree (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] : ℚ :=
  ((commutingPairs A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2)

theorem commutingDegree_def (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    commutingDegree A = ((commutingPairs A).card : ℚ) / ((Fintype.card A : ℚ) ^ 2) := by
  unfold commutingDegree
  rfl

/-- The commuting degree $\mathrm{cd}(\mathbf{A})$ equals the degree of satisfiability
$\mathrm{ds}(\phi_{\mathrm{comm}}, \mathbf{A})$ of the first-order commutativity equation
$x_1 \wedge x_2 = x_2 \wedge x_1$ (`Commuting_degrees.tex:194-195`). -/
theorem commutingDegree_eq_degreeOfSatisfiability (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] :
    commutingDegree A = degreeOfSatisfiability bckLanguage A bckCommFormula := by
  rw [commutingDegree_def, degreeOfSatisfiability_def]
  congr 2
  have heq :
      (commutingPairs A).card = (satisfyingTuples bckLanguage A bckCommFormula).card := by
    apply Finset.card_bij (fun (p : A × A) _ => ![p.1, p.2])
    · intro ⟨x, y⟩ hxy
      rw [mem_satisfyingTuples, realize_bckCommFormula]
      simpa [mem_commutingPairs] using hxy
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      exact Prod.ext h0 h1
    · intro v hv
      refine ⟨(v 0, v 1), ?_, ?_⟩
      · rw [mem_satisfyingTuples, realize_bckCommFormula] at hv
        simpa [mem_commutingPairs] using hv
      · ext i
        rcases i with ⟨_ | _ | n, hn⟩
        · rfl
        · rfl
        · omega
  exact_mod_cast heq

/-- Isomorphic finite BCK-algebras have the same number of commuting pairs. -/
theorem card_commutingPairs_congr {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : BCKEquiv A B) :
    (commutingPairs A).card = (commutingPairs B).card := by
  apply Finset.card_bij (fun (p : A × A) _ => (e p.1, e p.2))
  · intro ⟨x, y⟩ hxy
    simp only [mem_commutingPairs, bckCommutes_iff] at hxy ⊢
    rw [← e.map_bckMeet, ← e.map_bckMeet, hxy]
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨x, y⟩ hxy
    refine ⟨(e.symm x, e.symm y), ?_, by simp⟩
    simp only [mem_commutingPairs, bckCommutes_iff] at hxy ⊢
    apply EquivLike.injective e
    simp [hxy]

/-- Isomorphic finite BCK-algebras have the same commuting degree. -/
theorem commutingDegree_congr {A B : Type*} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : BCKEquiv A B) :
    commutingDegree A = commutingDegree B := by
  rw [commutingDegree_def, commutingDegree_def, card_commutingPairs_congr e,
    Fintype.card_congr e.toEquiv]

/-- The set of trivial commuting pairs $\{(x, 0), (0, x), (x, x) \mid x \in \mathbf{A}\}$
(`Commuting_degrees.tex:196`). -/
def trivialCommutingPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    Finset (A × A) :=
  Finset.univ.filter (fun p : A × A => p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2)

@[simp]
theorem mem_trivialCommutingPairs {A : Type*} [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] {p : A × A} :
    p ∈ trivialCommutingPairs A ↔ p.1 = 0 ∨ p.2 = 0 ∨ p.1 = p.2 := by
  simp [trivialCommutingPairs]

theorem trivialCommutingPairs_subset_commutingPairs (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] :
    trivialCommutingPairs A ⊆ commutingPairs A := by
  intro ⟨x, y⟩ hxy
  rw [mem_trivialCommutingPairs] at hxy
  rw [mem_commutingPairs]
  dsimp at hxy ⊢
  rcases hxy with hx0 | hy0 | hxy_eq
  · rw [hx0]; exact bckCommutes_zero_left y
  · rw [hy0]; exact bckCommutes_zero_right x
  · rw [hxy_eq]; exact bckCommutes_self y

/-- The complement of `trivialCommutingPairs A` in `Finset.univ` has cardinality
$(n - 1)(n - 2)$, so `trivialCommutingPairs A` has cardinality $3n - 2$ for
$|\mathbf{A}| = n \ge 1$ (`Commuting_degrees.tex:196`). -/
theorem card_trivialCommutingPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    (trivialCommutingPairs A).card = 3 * Fintype.card A - 2 := by
  let S : Finset A := Finset.univ.erase 0
  have hS : S.card = Fintype.card A - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  let T : Finset (A × A) := S.offDiag
  have hTcard : T.card = (Fintype.card A - 1) * (Fintype.card A - 1) - (Fintype.card A - 1) := by
    rw [Finset.offDiag_card, hS]
  have hcompl : (trivialCommutingPairs A)ᶜ = T := by
    ext ⟨x, y⟩
    simp [trivialCommutingPairs, T, S, Finset.mem_offDiag, Finset.mem_erase, not_or]
  have hsum : (trivialCommutingPairs A).card + T.card = Fintype.card A * Fintype.card A := by
    rw [← hcompl, Finset.card_add_card_compl, Fintype.card_prod]
  have hpos : 1 ≤ Fintype.card A := Fintype.card_pos
  have hmul :
      (Fintype.card A - 1) * (Fintype.card A - 1) - (Fintype.card A - 1) +
        (3 * Fintype.card A - 2) = Fintype.card A * Fintype.card A := by
    rcases Nat.exists_eq_add_of_le hpos with ⟨m, hm⟩
    rw [hm]
    have h1 : 1 + m - 1 = m := by omega
    rw [h1]
    have h2 : 3 * (1 + m) - 2 = 3 * m + 1 := by omega
    rw [h2]
    rcases m with _ | k
    · rfl
    · have h3 : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      rw [h3]
      linarith
  omega

/-- Lower bound on commuting pairs (`Commuting_degrees.tex:196`): if $|\mathbf{A}| = n$, then
$|C(\mathbf{A})| \ge 3n - 2$. -/
theorem three_mul_card_sub_two_le_card_commutingPairs (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] :
    3 * Fintype.card A - 2 ≤ (commutingPairs A).card := by
  rw [← card_trivialCommutingPairs A]
  exact Finset.card_le_card (trivialCommutingPairs_subset_commutingPairs A)

/-- Lower bound on commuting degree (`Commuting_degrees.tex:196-197`):
$\mathrm{cd}(\mathbf{A}) \ge (3n - 2) / n^2$. -/
theorem min_commutingDegree_le (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] :
    ((3 * Fintype.card A - 2 : ℕ) : ℚ) / ((Fintype.card A : ℚ) ^ 2) ≤ commutingDegree A := by
  rw [commutingDegree_def]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast three_mul_card_sub_two_le_card_commutingPairs A

/-- Equality $|C(\mathbf{A})| = 3n - 2$ holds if and only if no two distinct non-zero elements of
$\mathbf{A}$ commute (`Commuting_degrees.tex:196, 285, 380`). -/
theorem card_commutingPairs_eq_three_mul_sub_two_iff (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] :
    (commutingPairs A).card = 3 * Fintype.card A - 2 ↔
      ∀ x y : A, x ≠ 0 → y ≠ 0 → x ≠ y → ¬BCKCommutes x y := by
  rw [← card_trivialCommutingPairs A]
  have hsub := trivialCommutingPairs_subset_commutingPairs A
  constructor
  · intro hcard x y hx hy hxy hcomm
    have heq : trivialCommutingPairs A = commutingPairs A :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard)
    have hmem : (x, y) ∈ trivialCommutingPairs A := by
      rw [heq, mem_commutingPairs]
      exact hcomm
    rw [mem_trivialCommutingPairs] at hmem
    dsimp at hmem
    rcases hmem with hx0 | hy0 | hxy_eq
    · exact hx hx0
    · exact hy hy0
    · exact hxy hxy_eq
  · intro hno
    apply le_antisymm _ (Finset.card_le_card hsub)
    apply Finset.card_le_card
    intro ⟨x, y⟩ hxy
    rw [mem_commutingPairs] at hxy
    rw [mem_trivialCommutingPairs]
    dsimp at hxy ⊢
    by_contra hnot
    push Not at hnot
    exact hno x y hnot.1 hnot.2.1 hnot.2.2 hxy

theorem card_commutingPairs_le_sq (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    (commutingPairs A).card ≤ Fintype.card A ^ 2 := by
  have hle : (commutingPairs A).card ≤ (Finset.univ : Finset (A × A)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [sq, Fintype.card_prod] using hle

theorem card_commutingPairs_eq_sq_iff (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    (commutingPairs A).card = Fintype.card A ^ 2 ↔ IsCommutative A := by
  have huniv : Fintype.card A ^ 2 = (Finset.univ : Finset (A × A)).card := by
    simp [sq, Fintype.card_prod]
  rw [huniv, commutingPairs, Finset.card_filter_eq_iff, SubtractiveBCKAlgebra.isCommutative_iff]
  constructor
  · intro h x y
    exact h (x, y) (Finset.mem_univ _)
  · intro h ⟨x, y⟩ _
    exact h x y

theorem commutingDegree_eq_one_iff (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    commutingDegree A = 1 ↔ IsCommutative A := by
  rw [commutingDegree_def]
  have hpos : ((Fintype.card A : ℚ) ^ 2) ≠ 0 := by
    have hcard : (0 : ℚ) < (Fintype.card A : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
    exact ne_of_gt (pow_pos hcard 2)
  rw [div_eq_one_iff_eq hpos, ← Nat.cast_pow, Nat.cast_inj]
  exact card_commutingPairs_eq_sq_iff A

/-- The set of non-commuting pairs $(A \times A) \setminus C(\mathbf{A})$ is irreflexive and
symmetric under $(x, y) \mapsto (y, x)$, so its cardinality $n^2 - |C(\mathbf{A})|$ is always
even (`Commuting_degrees.tex:442`). -/
theorem even_sq_sub_card_commutingPairs (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    Even (Fintype.card A ^ 2 - (commutingPairs A).card) := by
  let N : Finset (A × A) := (commutingPairs A)ᶜ
  have hNcard : N.card = Fintype.card A ^ 2 - (commutingPairs A).card := by
    have hsum : (commutingPairs A).card + N.card = Fintype.card A ^ 2 := by
      have h1 := Finset.card_add_card_compl (commutingPairs A)
      rw [Fintype.card_prod, ← sq] at h1
      exact h1
    omega
  rw [← hNcard]
  have hinv : ∀ p ∈ N, p.swap ∈ N := by
    intro ⟨x, y⟩ hp
    simp only [N, Finset.mem_compl, mem_commutingPairs] at hp ⊢
    intro hcomm
    exact hp (bckCommutes_symm hcomm)
  have hno_fix : ∀ p ∈ N, p.swap ≠ p := by
    intro ⟨x, y⟩ hp hfix
    have hxy : y = x := (Prod.ext_iff.mp hfix).1
    subst hxy
    simp [N] at hp
  classical
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let Nlt : Finset (A × A) := N.filter (fun p => (e p.1).val < (e p.2).val)
  let Ngt : Finset (A × A) := N.filter (fun p => (e p.2).val < (e p.1).val)
  have hdisj : Disjoint Nlt Ngt := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hunion : Nlt ∪ Ngt = N := by
    ext ⟨x, y⟩
    simp only [Nlt, Ngt, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : x ≠ y := by
        intro hxy; subst hxy
        exact hno_fix (x, x) h rfl
      have hval : (e x).val ≠ (e y).val := fun hval => hne (e.injective (Fin.ext hval))
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hbij : Nlt.card = Ngt.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro ⟨x, y⟩ hp
      simp only [Nlt, Ngt, Finset.mem_filter] at hp ⊢
      exact ⟨hinv (x, y) hp.1, hp.2⟩
    · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ h
      exact Prod.swap_injective h
    · intro ⟨x, y⟩ hp
      simp only [Nlt, Ngt, Finset.mem_filter] at hp ⊢
      exact ⟨(y, x), ⟨hinv (x, y) hp.1, hp.2⟩, rfl⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij]
  exact ⟨Nlt.card, rfl⟩

/-- Upper bound on commuting pairs for non-commutative BCK-algebras
(`Commuting_degrees.tex:197`): if $\mathbf{A}$ is non-commutative, then
$|C(\mathbf{A})| \le n^2 - 2$. -/
theorem card_commutingPairs_le_sq_sub_two_of_not_isCommutative (A : Type*)
    [SubtractiveBCKAlgebra A] [Fintype A] [DecidableEq A] (hA : ¬IsCommutative A) :
    (commutingPairs A).card ≤ Fintype.card A ^ 2 - 2 := by
  have hle : (commutingPairs A).card ≤ Fintype.card A ^ 2 := card_commutingPairs_le_sq A
  have hne : (commutingPairs A).card ≠ Fintype.card A ^ 2 :=
    mt (card_commutingPairs_eq_sq_iff A).mp hA
  obtain ⟨k, hk⟩ := even_sq_sub_card_commutingPairs A
  omega

/-- Upper bound on commuting degree for non-commutative BCK-algebras
(`Commuting_degrees.tex:197`): if $\mathbf{A}$ is non-commutative, then
$\mathrm{cd}(\mathbf{A}) \le (n^2 - 2) / n^2$. -/
theorem commutingDegree_le_max_of_not_isCommutative (A : Type*) [SubtractiveBCKAlgebra A]
    [Fintype A] [DecidableEq A] (hA : ¬IsCommutative A) :
    commutingDegree A ≤ ((Fintype.card A ^ 2 - 2 : ℕ) : ℚ) / ((Fintype.card A : ℚ) ^ 2) := by
  rw [commutingDegree_def]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast card_commutingPairs_le_sq_sub_two_of_not_isCommutative A hA

/-! ## Section 3.2: Lemma 3.1 and Theorem 3.2 -/

/-- In $\mathbf{A} \sqcup \mathbf{2}$, the number of commuting pairs is
$|C(\mathbf{A} \sqcup \mathbf{2})| = |C(\mathbf{A})| + 2|\mathbf{A}| + 1$
(Lemma 3.1, `Commuting_degrees.tex:210-213`). -/
theorem card_commutingPairs_bckUnion2 (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    (commutingPairs (BCKUnion2 A)).card =
      (commutingPairs A).card + 2 * Fintype.card A + 1 := by
  let f₁ : A × A → BCKUnion2 A × BCKUnion2 A := fun p => (BCKUnion2.inl p.1, BCKUnion2.inl p.2)
  let f₂ : A → BCKUnion2 A × BCKUnion2 A := fun x => (BCKUnion2.inl x, BCKUnion2.atom)
  let f₃ : A → BCKUnion2 A × BCKUnion2 A := fun x => (BCKUnion2.atom, BCKUnion2.inl x)
  have hf₁ : Function.Injective f₁ := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [f₁, Prod.mk.injEq, BCKUnion2.inl_inj] at h
    exact Prod.ext h.1 h.2
  have hf₂ : Function.Injective f₂ := by
    intro x y h
    simpa [f₂] using h
  have hf₃ : Function.Injective f₃ := by
    intro x y h
    simpa [f₃] using h
  let S₁ := (commutingPairs A).image f₁
  let S₂ := (Finset.univ : Finset A).image f₂
  let S₃ := (Finset.univ : Finset A).image f₃
  let S₄ : Finset (BCKUnion2 A × BCKUnion2 A) := {(BCKUnion2.atom, BCKUnion2.atom)}
  have hunion : commutingPairs (BCKUnion2 A) = S₁ ∪ S₂ ∪ S₃ ∪ S₄ := by
    ext ⟨u, v⟩
    simp only [mem_commutingPairs, S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.mem_singleton, Prod.exists, f₁, f₂, f₃]
    cases u <;> cases v <;> simp
  have h12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨⟨x, y⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨z, _, hz⟩
    exact BCKUnion2.inl_ne_atom y (Prod.ext_iff.mp hz).2.symm
  have h123 : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    rcases Finset.mem_image.mp hp3 with ⟨z, _, rfl⟩
    rcases Finset.mem_union.mp hp12 with hp1 | hp2
    · rcases Finset.mem_image.mp hp1 with ⟨⟨x, y⟩, _, h⟩
      exact BCKUnion2.inl_ne_atom x (Prod.ext_iff.mp h).1
    · rcases Finset.mem_image.mp hp2 with ⟨x, _, h⟩
      exact BCKUnion2.inl_ne_atom x (Prod.ext_iff.mp h).1
  have h1234 : Disjoint (S₁ ∪ S₂ ∪ S₃) S₄ := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_union]
    rintro ((hp1 | hp2) | hp3)
    · rcases Finset.mem_image.mp hp1 with ⟨⟨x, y⟩, _, h⟩
      exact BCKUnion2.inl_ne_atom x (Prod.ext_iff.mp h).1
    · rcases Finset.mem_image.mp hp2 with ⟨x, _, h⟩
      exact BCKUnion2.inl_ne_atom x (Prod.ext_iff.mp h).1
    · rcases Finset.mem_image.mp hp3 with ⟨x, _, h⟩
      exact BCKUnion2.inl_ne_atom x (Prod.ext_iff.mp h).2
  rw [hunion, Finset.card_union_of_disjoint h1234, Finset.card_union_of_disjoint h123,
    Finset.card_union_of_disjoint h12, Finset.card_image_of_injective _ hf₁,
    Finset.card_image_of_injective _ hf₂, Finset.card_image_of_injective _ hf₃,
    Finset.card_univ, Finset.card_singleton]
  omega

/-- Lemma 3.1 (`\label{union with 2}`, `Commuting_degrees.tex:210-213`): If $\mathbf{A}$ is a
BCK-algebra with $|\mathbf{A}| = n$ and $\mathrm{cd}(\mathbf{A}) = k / n^2$, then
$\mathrm{cd}(\mathbf{A} \sqcup \mathbf{2}) = (k + 2n + 1) / (n + 1)^2$. -/
theorem commutingDegree_bckUnion2 (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] {n : ℕ} {k : ℚ} (hn : Fintype.card A = n)
    (hcd : commutingDegree A = k / (n : ℚ) ^ 2) :
    commutingDegree (BCKUnion2 A) = (k + 2 * (n : ℚ) + 1) / ((n : ℚ) + 1) ^ 2 := by
  have hn0 : (n : ℚ) ^ 2 ≠ 0 := by
    have hpos : 0 < n := hn ▸ Fintype.card_pos
    have hq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hpos
    exact ne_of_gt (pow_pos hq 2)
  have hk : ((commutingPairs A).card : ℚ) = k := by
    rw [commutingDegree_def, hn, div_eq_iff hn0, div_mul_cancel₀ _ hn0] at hcd
    exact hcd
  rw [commutingDegree_def, BCKUnion2.card, card_commutingPairs_bckUnion2, hn]
  push_cast
  rw [hk]

/-- The recursive family $\mathbf{B}_n$ of non-commutative BCK-algebras from the proof of
Theorem 3.2 (`\label{max cd}`, `Commuting_degrees.tex:219-225`):
$\mathbf{B}_3 = \mathbf{3}^{\text{p}}$ and $\mathbf{B}_{n} = \mathbf{B}_{n-1} \sqcup \mathbf{2}$
for $n > 3$ (indexed as `MaxCDIter m` representing $\mathbf{B}_{m + 3}$). -/
@[expose] def MaxCDIter : ℕ → Type
  | 0 => BCK3p
  | m + 1 => BCKUnion2 (MaxCDIter m)

namespace MaxCDIter

instance instSubtractiveBCKAlgebra : ∀ m : ℕ, SubtractiveBCKAlgebra (MaxCDIter m)
  | 0 => BCK3p.instSubtractiveBCKAlgebra
  | m + 1 => @BCKUnion2.instSubtractiveBCKAlgebra (MaxCDIter m) (instSubtractiveBCKAlgebra m)

instance instFintype : ∀ m : ℕ, Fintype (MaxCDIter m)
  | 0 => BCK3p.instFintype
  | m + 1 => @BCKUnion2.instFintype (MaxCDIter m) (instFintype m)

instance instDecidableEq : ∀ m : ℕ, DecidableEq (MaxCDIter m)
  | 0 => inferInstanceAs (DecidableEq BCK3p)
  | m + 1 => @instDecidableEqBCKUnion2 (MaxCDIter m) (instDecidableEq m)

@[simp]
theorem card (m : ℕ) : Fintype.card (MaxCDIter m) = m + 3 := by
  induction m with
  | zero => exact BCK3p.card
  | succ m ih =>
    rw [show Fintype.card (MaxCDIter (m + 1)) = Fintype.card (BCKUnion2 (MaxCDIter m)) from rfl,
      BCKUnion2.card, ih]

theorem not_isCommutative (m : ℕ) : ¬IsCommutative (MaxCDIter m) := by
  induction m with
  | zero => exact BCK3p.not_isCommutative
  | succ m ih => exact BCKUnion2.not_isCommutative_of_not_isCommutative ih

@[simp]
theorem card_commutingPairs (m : ℕ) :
    (commutingPairs (MaxCDIter m)).card = (m + 3) ^ 2 - 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show (commutingPairs (MaxCDIter (m + 1))).card =
          (commutingPairs (BCKUnion2 (MaxCDIter m))).card from rfl,
      card_commutingPairs_bckUnion2, ih, card]
    have hge : 2 ≤ (m + 3) ^ 2 := by
      have h0 : (m + 3) ^ 2 = m * m + 6 * m + 9 := by ring
      omega
    have hsq : (m + 1 + 3) ^ 2 = (m + 3) ^ 2 + 2 * (m + 3) + 1 := by ring
    omega

theorem commutingDegree_eq (m : ℕ) :
    commutingDegree (MaxCDIter m) = (((m + 3) ^ 2 - 2 : ℕ) : ℚ) / ((m + 3 : ℚ) ^ 2) := by
  rw [commutingDegree_def, card_commutingPairs, card]
  push_cast
  rfl

end MaxCDIter

/-- Theorem 3.2 (`\label{max cd}`, `Commuting_degrees.tex:215-217`): For each $n \ge 3$, there is
a non-commutative BCK-algebra of order $n$ realizing the maximum commuting degree
$(n^2 - 2) / n^2$. -/
theorem exists_max_commutingDegree (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬IsCommutative A ∧
      commutingDegree A = ((n ^ 2 - 2 : ℕ) : ℚ) / ((n : ℚ) ^ 2) := by
  refine ⟨MaxCDIter (n - 3), inferInstance, inferInstance, inferInstance, ?_,
    MaxCDIter.not_isCommutative (n - 3), ?_⟩
  · rw [MaxCDIter.card]; omega
  · rw [MaxCDIter.commutingDegree_eq]
    have h : n - 3 + 3 = n := by omega
    have hq : ((n - 3 : ℕ) : ℚ) + 3 = (n : ℚ) := by exact_mod_cast h
    rw [h, hq]

/-- Corollary noted in Section 1 (`Commuting_degrees.tex:128-129`): The commutativity equation
$x_1 \wedge x_2 = x_2 \wedge x_1$ for BCK-algebras does not have a finite satisfiability gap. -/
theorem not_hasSomeFiniteSatisfiabilityGap_bckComm :
    ¬HasSomeFiniteSatisfiabilityGap bckLanguage bckTheory bckCommFormula := by
  rw [hasSomeFiniteSatisfiabilityGap_def]
  rintro ⟨ε, hgap_def⟩
  rw [hasFiniteSatisfiabilityGap_def] at hgap_def
  rcases hgap_def with ⟨hε, hgap⟩
  let m : ℕ := (2 / ε).num.toNat + 1
  have hm : 2 / ε < (m : ℚ) := by
    have hq_pos : 0 ≤ 2 / ε := by positivity
    have h1 : 2 / ε ≤ ((2 / ε).num : ℚ) := by
      have hnum : (0 : ℚ) ≤ ((2 / ε).num : ℚ) := by
        exact_mod_cast Rat.num_nonneg.mpr hq_pos
      have hden : (1 : ℚ) ≤ ((2 / ε).den : ℚ) := by
        exact_mod_cast Nat.succ_le_of_lt (2 / ε).den_pos
      have hdiv := div_le_self hnum hden
      rwa [Rat.num_div_den (2 / ε)] at hdiv
    have h2 : ((2 / ε).num : ℚ) ≤ (((2 / ε).num.toNat : ℕ) : ℚ) := by
      exact_mod_cast Int.self_le_toNat (2 / ε).num
    have h3 : (((2 / ε).num.toNat : ℕ) : ℚ) < (m : ℚ) := by
      dsimp [m]; push_cast; linarith
    linarith
  let N : ℕ := m + 3
  have hNpos : (0 : ℚ) < (N : ℚ) := by positivity
  have hNsq_pos : (0 : ℚ) < (N : ℚ) ^ 2 := pow_pos hNpos 2
  have hds := hgap (MaxCDIter m)
  rw [← commutingDegree_eq_degreeOfSatisfiability (MaxCDIter m)] at hds
  have hne1 : commutingDegree (MaxCDIter m) ≠ 1 :=
    mt (commutingDegree_eq_one_iff (MaxCDIter m)).mp (MaxCDIter.not_isCommutative m)
  have hle : commutingDegree (MaxCDIter m) ≤ 1 - ε := hds.resolve_left hne1
  rw [MaxCDIter.commutingDegree_eq] at hle
  have hnum : (((m + 3) ^ 2 - 2 : ℕ) : ℚ) = (N : ℚ) ^ 2 - 2 := by
    have hge : 2 ≤ (m + 3) ^ 2 := by
      have h0 : (m + 3) ^ 2 = m * m + 6 * m + 9 := by ring
      omega
    rw [Nat.cast_sub hge]
    dsimp [N]
    push_cast
    rfl
  have hNcast : ((m : ℚ) + 3) = (N : ℚ) := by
    dsimp [N]; push_cast; rfl
  rw [hnum, hNcast, sub_div, div_self (ne_of_gt hNsq_pos)] at hle
  have hε_le : ε ≤ 2 / ((N : ℚ) ^ 2) := by linarith
  have hm_lt : (m : ℚ) < (N : ℚ) ^ 2 := by
    have h1 : (m : ℚ) < (N : ℚ) := by
      dsimp [N]; push_cast; linarith
    have h2 : (N : ℚ) ≤ (N : ℚ) ^ 2 := by
      have h3 : (1 : ℚ) ≤ (N : ℚ) := by
        dsimp [N]; push_cast; linarith
      nlinarith
    linarith
  have h2 : 2 < (m : ℚ) * ε := (div_lt_iff₀ hε).mp hm
  have h3 : ε * (N : ℚ) ^ 2 ≤ 2 := (le_div_iff₀ hNsq_pos).mp hε_le
  have h4 : ε * (m : ℚ) < ε * (N : ℚ) ^ 2 := mul_lt_mul_of_pos_left hm_lt hε
  linarith

/-! ## Section 3.3: Lemma 3.3 and Theorem 3.4 -/

/-- In Iséki's extension $\mathbf{A} \oplus \top$, the new top element $\top$ commutes only with
$0$ and itself, so $|C(\mathbf{A} \oplus \top)| = |C(\mathbf{A})| + 3$
(Lemma 3.3, `Commuting_degrees.tex:257-263`). -/
theorem card_commutingPairs_isekiExt (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] :
    (commutingPairs (IsekiExt A)).card = (commutingPairs A).card + 3 := by
  let f₁ : A × A → IsekiExt A × IsekiExt A := fun p => (IsekiExt.inl p.1, IsekiExt.inl p.2)
  have hf₁ : Function.Injective f₁ := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [f₁, Prod.mk.injEq, IsekiExt.inl_inj] at h
    exact Prod.ext h.1 h.2
  let S₁ : Finset (IsekiExt A × IsekiExt A) := (commutingPairs A).image f₁
  let S₂ : Finset (IsekiExt A × IsekiExt A) :=
    {(IsekiExt.inl 0, IsekiExt.top), (IsekiExt.top, IsekiExt.inl 0),
     (IsekiExt.top, IsekiExt.top)}
  have hunion : commutingPairs (IsekiExt A) = S₁ ∪ S₂ := by
    ext ⟨u, v⟩
    simp only [mem_commutingPairs, S₁, S₂, Finset.mem_union, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists, f₁]
    cases u <;> cases v <;> simp [eq_comm]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨⟨x, y⟩, _, rfl⟩
    simp [S₂, f₁] at hp2
  have hS₂ : S₂.card = 3 := by
    dsimp [S₂]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf₁, hS₂]

/-- Lemma 3.3 (`\label{cd of sum}`, `Commuting_degrees.tex:257-260`): Suppose $\mathbf{A}$ is a
BCK-algebra with $|\mathbf{A}| = n$ and $\mathrm{cd}(\mathbf{A}) = k / n^2$. Then
$\mathrm{cd}(\mathbf{A} \oplus \top) = (k + 3) / (n + 1)^2$. -/
theorem commutingDegree_isekiExt (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    [DecidableEq A] {n : ℕ} {k : ℚ} (hn : Fintype.card A = n)
    (hcd : commutingDegree A = k / (n : ℚ) ^ 2) :
    commutingDegree (IsekiExt A) = (k + 3) / ((n : ℚ) + 1) ^ 2 := by
  have hn0 : (n : ℚ) ^ 2 ≠ 0 := by
    have hpos : 0 < n := hn ▸ Fintype.card_pos
    have hq : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hpos
    exact ne_of_gt (pow_pos hq 2)
  have hk : ((commutingPairs A).card : ℚ) = k := by
    rw [commutingDegree_def, hn, div_eq_iff hn0, div_mul_cancel₀ _ hn0] at hcd
    exact hcd
  rw [commutingDegree_def, IsekiExt.card, card_commutingPairs_isekiExt, hn]
  push_cast
  rw [hk]

/-- The canonical chain BCK-algebra $\mathbf{M}_n$ of order $n$ achieving the minimum commuting
degree $(3n - 2)/n^2$ (`Commuting_degrees.tex:269-277, 289-303`), with elements indexed by
`Fin n` ($n \ge 1$) and operation $i \cdot j = 0$ if $i \le j$ and $i \cdot j = i$ if $i > j$. -/
@[ext]
structure MinCDAlgebra (n : ℕ) where
  /-- Underlying index in `Fin n`. -/
  toFin : Fin n
  deriving DecidableEq

namespace MinCDAlgebra

variable {n : ℕ}

/-- Value of an element in `{0, ..., n - 1}`. -/
@[expose] def val (x : MinCDAlgebra n) : ℕ := x.toFin.val

theorem val_lt (x : MinCDAlgebra n) : x.val < n := x.toFin.isLt

theorem ext_val {x y : MinCDAlgebra n} (h : x.val = y.val) : x = y :=
  MinCDAlgebra.ext (Fin.ext h)

/-- Canonical equivalence between `MinCDAlgebra n` and `Fin n`. -/
@[expose] def equivFin (n : ℕ) : MinCDAlgebra n ≃ Fin n where
  toFun := toFin
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (n : ℕ) : Fintype (MinCDAlgebra n) :=
  Fintype.ofEquiv (Fin n) (equivFin n).symm

@[simp]
theorem card (n : ℕ) : Fintype.card (MinCDAlgebra n) = n := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

variable [NeZero n]

instance instZero : Zero (MinCDAlgebra n) := ⟨⟨0⟩⟩

@[simp]
theorem toFin_zero : (0 : MinCDAlgebra n).toFin = 0 := by
  rfl

@[simp]
theorem val_zero : (0 : MinCDAlgebra n).val = 0 :=
  Fin.val_zero n

theorem eq_zero_iff_val_eq_zero {x : MinCDAlgebra n} : x = 0 ↔ x.val = 0 :=
  ⟨fun h => h ▸ val_zero, fun h => ext_val (h.trans val_zero.symm)⟩

/-- Operation table of $\mathbf{M}_n$: $i \cdot j = 0$ if $i \le j$, and $i \cdot j = i$ if
$i > j$ (Table 2 & Table 3, `Commuting_degrees.tex:289-303, 424-438`). -/
@[expose] def sub (x y : MinCDAlgebra n) : MinCDAlgebra n :=
  if x.val ≤ y.val then 0 else x

theorem sub_eq_zero_of_le {x y : MinCDAlgebra n} (h : x.val ≤ y.val) :
    sub x y = 0 := by
  unfold sub
  simp [h]

theorem sub_eq_self_of_lt {x y : MinCDAlgebra n} (h : y.val < x.val) :
    sub x y = x := by
  unfold sub
  have hnot : ¬(x.val ≤ y.val) := not_le.mpr h
  simp [hnot]

theorem sub_val_le (x y : MinCDAlgebra n) : (sub x y).val ≤ x.val := by
  by_cases h : x.val ≤ y.val
  · rw [sub_eq_zero_of_le h, val_zero]
    exact Nat.zero_le _
  · rw [sub_eq_self_of_lt (not_le.mp h)]

theorem sub_eq_zero_iff (x y : MinCDAlgebra n) :
    sub x y = 0 ↔ x.val ≤ y.val := by
  constructor
  · intro h
    by_contra hnot
    have hlt : y.val < x.val := not_le.mp hnot
    rw [sub_eq_self_of_lt hlt] at h
    have hx0 : x.val = 0 := eq_zero_iff_val_eq_zero.mp h
    omega
  · exact sub_eq_zero_of_le

instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra (MinCDAlgebra n) where
  bckSub := sub
  le x y := x.val ≤ y.val
  bckSub_trans x y z := by
    rw [sub_eq_zero_iff]
    by_cases hxy : x.val ≤ y.val
    · rw [sub_eq_zero_of_le hxy, sub_eq_zero_of_le (by rw [val_zero]; exact Nat.zero_le _),
        val_zero]
      exact Nat.zero_le _
    · have hyx : y.val < x.val := not_le.mp hxy
      rw [sub_eq_self_of_lt hyx]
      by_cases hxz : x.val ≤ z.val
      · have hyz : y.val < z.val := lt_of_lt_of_le hyx hxz
        rw [sub_eq_zero_of_le hxz, sub_eq_self_of_lt hyz]
        exact le_trans (sub_val_le x 0) hxz
      · rw [sub_eq_self_of_lt (not_le.mp hxz), sub_eq_zero_of_le (le_refl _), val_zero]
        exact Nat.zero_le _
  bckSub_bckSub_self x y := by
    rw [sub_eq_zero_iff]
    by_cases hxy : x.val ≤ y.val
    · exact le_trans (sub_val_le x (sub x y)) hxy
    · rw [sub_eq_self_of_lt (not_le.mp hxy), sub_eq_zero_of_le (le_refl _), val_zero]
      exact Nat.zero_le _
  bckSub_self x := sub_eq_zero_of_le (le_refl _)
  zero_bckSub x := sub_eq_zero_of_le (by rw [val_zero]; exact Nat.zero_le _)
  bckSub_antisymm {x y} hxy hyx :=
    ext_val (Nat.le_antisymm ((sub_eq_zero_iff x y).mp hxy) ((sub_eq_zero_iff y x).mp hyx))
  le_iff_bckSub_eq_zero x y := (sub_eq_zero_iff x y).symm

@[simp]
theorem bckSub_eq_zero_of_le {x y : MinCDAlgebra n} (h : x.val ≤ y.val) :
    bckSub x y = 0 :=
  sub_eq_zero_of_le h

@[simp]
theorem bckSub_eq_self_of_lt {x y : MinCDAlgebra n} (h : y.val < x.val) :
    bckSub x y = x :=
  sub_eq_self_of_lt h

theorem le_iff_val_le (x y : MinCDAlgebra n) :
    x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

theorem lt_iff_val_lt (x y : MinCDAlgebra n) :
    @LT.lt (MinCDAlgebra n) (SubtractiveBCKAlgebra.toPartialOrder (MinCDAlgebra n)).toLT x y ↔
      x.val < y.val := by
  change (x ≤ y ∧ ¬y ≤ x) ↔ x.val < y.val
  rw [le_iff_val_le, le_iff_val_le]
  omega

theorem isChain : IsChainBCK (MinCDAlgebra n) := by
  rw [isChainBCK_iff]
  intro x y
  rw [le_iff_val_le, le_iff_val_le]
  exact Nat.le_total x.val y.val

theorem bckMeet_of_lt {x y : MinCDAlgebra n} (h : x.val < y.val) :
    bckMeet x y = 0 ∧ bckMeet y x = x := by
  constructor
  · rw [bckMeet_def, bckSub_eq_self_of_lt h, bckSub_self]
  · rw [bckMeet_def, bckSub_eq_zero_of_le (le_of_lt h), bckSub_zero]

/-- In $\mathbf{M}_n$, no two distinct non-zero elements commute
(`Commuting_degrees.tex:273-274`). -/
theorem not_bckCommutes_of_ne_zero {x y : MinCDAlgebra n} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) : ¬BCKCommutes x y := by
  have hval : x.val ≠ y.val := fun h => hxy (ext_val h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · obtain ⟨h1, h2⟩ := bckMeet_of_lt hlt
    rw [bckCommutes_iff, h1, h2]
    exact hx.symm
  · obtain ⟨h1, h2⟩ := bckMeet_of_lt hgt
    rw [bckCommutes_iff, h1, h2]
    exact hy

@[simp]
theorem card_commutingPairs :
    (commutingPairs (MinCDAlgebra n)).card = 3 * n - 2 := by
  have h := (card_commutingPairs_eq_three_mul_sub_two_iff (MinCDAlgebra n)).mpr
    (fun _ _ => not_bckCommutes_of_ne_zero)
  simpa [card] using h

theorem commutingDegree_eq :
    commutingDegree (MinCDAlgebra n) = ((3 * n - 2 : ℕ) : ℚ) / ((n : ℚ) ^ 2) := by
  rw [commutingDegree_def, card_commutingPairs, card]

theorem not_isCommutative (hn : 3 ≤ n) : ¬IsCommutative (MinCDAlgebra n) := by
  intro h
  have hcard := (card_commutingPairs_eq_sq_iff (MinCDAlgebra n)).mpr h
  rw [card_commutingPairs, card, sq] at hcard
  have h1 : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

/-- Canonical isomorphism $\mathbf{M}_{n + 1} \cong \mathbf{M}_n \oplus \top$
(`Commuting_degrees.tex:270-273`). -/
def equivIsekiExt :
    BCKEquiv (MinCDAlgebra (n + 1)) (IsekiExt (MinCDAlgebra n)) where
  toFun i :=
    if h : i.val < n then
      IsekiExt.inl ⟨⟨i.val, h⟩⟩
    else
      IsekiExt.top
  invFun
    | IsekiExt.inl j => ⟨⟨j.val, Nat.lt_succ_of_lt j.val_lt⟩⟩
    | IsekiExt.top => ⟨⟨n, Nat.lt_succ_self n⟩⟩
  left_inv i := by
    dsimp
    split_ifs with h
    · exact ext_val rfl
    · apply ext_val
      have hi := i.val_lt
      change n = i.val
      omega
  right_inv u := by
    cases u with
    | top =>
      simp [val]
    | inl j =>
      have hj : j.val < n := j.val_lt
      dsimp
      split_ifs with h
      · rfl
      · exact (h hj).elim
  map_bckSub' x y := by
    have h0lt : 0 < n := NeZero.pos n
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · by_cases hxy : x.val ≤ y.val
      · have hsub : bckSub x y = 0 := bckSub_eq_zero_of_le hxy
        have hsub' : bckSub (⟨⟨x.val, hx⟩⟩ : MinCDAlgebra n) ⟨⟨y.val, hy⟩⟩ = 0 :=
          bckSub_eq_zero_of_le hxy
        simp only [hx, hy, hsub, hsub', val_zero, h0lt, ↓reduceDIte, IsekiExt.bckSub_inl_inl]
        rfl
      · have hyx : y.val < x.val := not_le.mp hxy
        have hsub : bckSub x y = x := bckSub_eq_self_of_lt hyx
        have hsub' : bckSub (⟨⟨x.val, hx⟩⟩ : MinCDAlgebra n) ⟨⟨y.val, hy⟩⟩ = ⟨⟨x.val, hx⟩⟩ :=
          bckSub_eq_self_of_lt hyx
        simp [hx, hy, hsub, hsub']
    · have hxy : x.val ≤ y.val := by
        have hy_lt := y.val_lt
        omega
      have hsub : bckSub x y = 0 := bckSub_eq_zero_of_le hxy
      simp only [hx, hy, hsub, val_zero, h0lt, ↓reduceDIte, IsekiExt.bckSub_inl_top]
      rfl
    · have hyx : y.val < x.val := by omega
      have hsub : bckSub x y = x := bckSub_eq_self_of_lt hyx
      simp [hx, hy, hsub]
    · have hxy : x.val ≤ y.val := by
        have hx_lt := x.val_lt
        have hy_lt := y.val_lt
        omega
      have hsub : bckSub x y = 0 := bckSub_eq_zero_of_le hxy
      simp only [hx, hy, hsub, val_zero, h0lt, ↓reduceDIte, IsekiExt.bckSub_top_top]
      rfl

/-- Canonical isomorphism $\mathbf{M}_2 \cong \mathbf{2}$ (`Commuting_degrees.tex:276`). -/
def equivBCK2 : BCKEquiv (MinCDAlgebra 2) BCK2 where
  toFun i := if i.val = 0 then .e0 else .e1
  invFun
    | .e0 => ⟨0⟩
    | .e1 => ⟨1⟩
  left_inv := by decide
  right_inv := by decide
  map_bckSub' := by decide

/-- Canonical isomorphism $\mathbf{M}_3 \cong \mathbf{3}^{\text{p}}$
(`Commuting_degrees.tex:271`). -/
def equivBCK3p : BCKEquiv (MinCDAlgebra 3) BCK3p where
  toFun i :=
    if i.val = 0 then .e0
    else if i.val = 1 then .e1
    else .e2
  invFun
    | .e0 => ⟨0⟩
    | .e1 => ⟨1⟩
    | .e2 => ⟨2⟩
  left_inv := by decide
  right_inv := by decide
  map_bckSub' := by decide

end MinCDAlgebra

/-- Theorem 3.4 (`\label{min cd}`, `Commuting_degrees.tex:264-266`): For each $n \ge 3$, there is
a non-commutative BCK-algebra of order $n$ realizing the minimum commuting degree
$(3n - 2) / n^2$. -/
theorem exists_min_commutingDegree (n : ℕ) (hn : 3 ≤ n) :
    ∃ (A : Type) (_ : SubtractiveBCKAlgebra A) (_ : Fintype A) (_ : DecidableEq A),
      Fintype.card A = n ∧ ¬IsCommutative A ∧
      commutingDegree A = ((3 * n - 2 : ℕ) : ℚ) / ((n : ℚ) ^ 2) := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨MinCDAlgebra n, inferInstance, inferInstance, inferInstance,
    MinCDAlgebra.card n, MinCDAlgebra.not_isCommutative hn, MinCDAlgebra.commutingDegree_eq⟩

end Papers.arxiv_2504_17283
