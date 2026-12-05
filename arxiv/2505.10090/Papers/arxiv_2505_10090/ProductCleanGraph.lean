module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Badie, R. Nikandish, and M. Pirniia,
   "Sombor index of clean graphs", arXiv:2505.10090 (sombor_index_clean_graph.tex),
   https://arxiv.org/abs/2505.10090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2505_10090.CleanGraph

/-!
# Clean Graphs over Finite Products of Local Commutative Rings

Lean 4 formalization (under standard Lean axioms) of idempotent and self-inverse counts, exact
support-cardinality vertex degrees, and connectedness of the reduced clean graph $Cl_2(R)$ over
finite products $R = \prod_{i \in \iota} R_i$ of local commutative rings, from
`sombor_index_clean_graph.tex`.

## Main declarations

- **Idempotents and self-inverse elements over products**:
  `Papers.arxiv_2505_10090.piIdempotentsEquivFinset`,
  `Papers.arxiv_2505_10090.pi_natCard_idempotents`,
  `Papers.arxiv_2505_10090.pi_card_idempotents`,
  `Papers.arxiv_2505_10090.piNonzeroIdempotentsEquivNonemptyFinset`,
  `Papers.arxiv_2505_10090.pi_card_nonzeroIdempotents`,
  `Papers.arxiv_2505_10090.pi_nonzeroIdempotents_mul_eq_zero_iff_disjoint`,
  `Papers.arxiv_2505_10090.piSelfInverseSetEquiv`,
  `Papers.arxiv_2505_10090.pi_card_selfInverseSet`.
- **Vertex degrees and connectedness of $Cl_2(\prod_i R_i)$**:
  `Papers.arxiv_2505_10090.cleanDegreeSelfInv`,
  `Papers.arxiv_2505_10090.cleanDegreeNonSelfInv`,
  `Papers.arxiv_2505_10090.degree_cleanGraph₂_pi`,
  `Papers.arxiv_2505_10090.connected_cleanGraph₂_pi`.

## Source correspondence

Corresponds to `sombor_index_clean_graph.tex`:
- Section 2: Boolean support classification of
  idempotents (`piIdempotentsEquivFinset`, `pi_card_idempotents`,
  `piNonzeroIdempotentsEquivNonemptyFinset`, `pi_card_nonzeroIdempotents`), exact vertex degrees
  (`degree_cleanGraph₂_pi`), and connectedness for `2 ≤ Fintype.card ι`
  (`connected_cleanGraph₂_pi`).

## Formalization Notes

See `README.md#formalization-notes` for the statement discrepancies in Theorem `\label{akhar}`
regarding support-dependent orthogonal-idempotent multiplicities and internal edges of non-identity
idempotent blocks.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2505_10090

/-! ### 1. Idempotents and Self-Inverse Elements in Products of Local Rings -/

private lemma isIdempotentElem_iff_eq_zero_or_one_local {L : Type*} [Ring L] [IsLocalRing L]
    {e : L} : IsIdempotentElem e ↔ e = 0 ∨ e = 1 := by
  constructor
  · intro he
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
    · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp he)
    · exact Or.inl (h.mul_right_eq_zero.mp he.one_sub_mul_self)
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

section LocalPiIdempotents

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]

/-- Explicit bijection between `idempotents (∀ i : ι, R i)` and `Finset ι` when each `R i` is a
local commutative ring. -/
noncomputable def piIdempotentsEquivFinset : idempotents (∀ i : ι, R i) ≃ Finset ι where
  toFun e := by classical exact Finset.univ.filter (fun i ↦ (e : ∀ i, R i) i = 1)
  invFun A := ⟨fun i ↦ if i ∈ A then 1 else 0, funext fun i ↦ by by_cases hi : i ∈ A <;> simp [hi]⟩
  left_inv e := Subtype.ext <| funext fun i ↦ by
    classical
    rcases isIdempotentElem_iff_eq_zero_or_one_local.mp (congr_fun e.2 i) with h0 | h1
    · simp [h0, (zero_ne_one : (0 : R i) ≠ 1)]
    · simp [h1]
  right_inv A := Finset.ext fun i ↦ by
    classical
    by_cases hi : i ∈ A <;> simp [hi]

/-- Membership in `piIdempotentsEquivFinset e` holds iff the `i`-th coordinate of `e` is `1`. -/
theorem mem_piIdempotentsEquivFinset_iff (e : idempotents (∀ i : ι, R i)) (i : ι) :
    i ∈ piIdempotentsEquivFinset e ↔ (e : ∀ i, R i) i = 1 := by
  classical
  simp [piIdempotentsEquivFinset]

@[simp] theorem piIdempotentsEquivFinset_apply [∀ i, DecidableEq (R i)]
    (e : idempotents (∀ i : ι, R i)) :
    piIdempotentsEquivFinset e = Finset.univ.filter (fun i ↦ (e : ∀ i, R i) i = 1) := by
  ext i; simp [mem_piIdempotentsEquivFinset_iff]

@[simp] theorem piIdempotentsEquivFinset_symm_apply (A : Finset ι) :
    ((piIdempotentsEquivFinset (R := R)).symm A : ∀ i, R i) = fun i ↦ if i ∈ A then 1 else 0 :=
  rfl

omit [DecidableEq ι] in
/-- The cardinality (`Nat.card`) of `idempotents (∀ i : ι, R i)` is `2 ^ Fintype.card ι`. -/
theorem pi_natCard_idempotents :
    Nat.card (idempotents (∀ i : ι, R i)) = 2 ^ Fintype.card ι := by
  classical
  rw [Nat.card_congr (piIdempotentsEquivFinset (R := R)), Nat.card_eq_fintype_card,
    Fintype.card_finset]

/-- The cardinality of `idempotents (∀ i : ι, R i)` is `2 ^ Fintype.card ι`. -/
theorem pi_card_idempotents [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    Fintype.card (idempotents (∀ i : ι, R i)) = 2 ^ Fintype.card ι := by
  rw [Fintype.card_congr (piIdempotentsEquivFinset (R := R)), Fintype.card_finset]

/-- Explicit bijection between `nonzeroIdempotents (∀ i : ι, R i)` and nonempty finsets of `ι`
when each `R i` is a local commutative ring. -/
noncomputable def piNonzeroIdempotentsEquivNonemptyFinset :
    nonzeroIdempotents (∀ i : ι, R i) ≃ {A : Finset ι // A.Nonempty} where
  toFun e :=
    ⟨piIdempotentsEquivFinset ⟨e.1, e.2.1⟩, Finset.nonempty_iff_ne_empty.mpr fun hEmpty ↦ by
      apply e.2.2
      have hsymm := congrArg (fun x : idempotents (∀ i : ι, R i) ↦ (x : ∀ i, R i))
        ((piIdempotentsEquivFinset (R := R)).symm_apply_apply ⟨e.1, e.2.1⟩)
      rw [hEmpty, piIdempotentsEquivFinset_symm_apply] at hsymm
      funext i; simpa using (congr_fun hsymm i).symm⟩
  invFun A :=
    ⟨((piIdempotentsEquivFinset (R := R)).symm A.1).1,
      ((piIdempotentsEquivFinset (R := R)).symm A.1).2, by
        obtain ⟨i, hi⟩ := A.2; intro h0
        have hi1 := congr_fun h0 i; simp [hi] at hi1⟩
  left_inv e := Subtype.ext <|
    congrArg (fun x : idempotents (∀ i : ι, R i) ↦ (x : ∀ i, R i))
      ((piIdempotentsEquivFinset (R := R)).symm_apply_apply ⟨e.1, e.2.1⟩)
  right_inv A := Subtype.ext <| (piIdempotentsEquivFinset (R := R)).apply_symm_apply A.1

/-- Membership in `piNonzeroIdempotentsEquivNonemptyFinset e` holds iff `e i = 1`. -/
theorem mem_piNonzeroIdempotentsEquivNonemptyFinset_iff
    (e : nonzeroIdempotents (∀ i : ι, R i)) (i : ι) :
    i ∈ (piNonzeroIdempotentsEquivNonemptyFinset e).1 ↔ (e : ∀ i, R i) i = 1 :=
  mem_piIdempotentsEquivFinset_iff ⟨e.1, e.2.1⟩ i

@[simp] theorem piNonzeroIdempotentsEquivNonemptyFinset_apply_coe [∀ i, DecidableEq (R i)]
    (e : nonzeroIdempotents (∀ i : ι, R i)) :
    (piNonzeroIdempotentsEquivNonemptyFinset e).1 =
      Finset.univ.filter (fun i ↦ (e : ∀ i, R i) i = 1) :=
  piIdempotentsEquivFinset_apply ⟨e.1, e.2.1⟩

@[simp] theorem piNonzeroIdempotentsEquivNonemptyFinset_symm_apply
    (A : {A : Finset ι // A.Nonempty}) :
    ((piNonzeroIdempotentsEquivNonemptyFinset (R := R)).symm A : ∀ i, R i) =
      fun i ↦ if i ∈ A.1 then 1 else 0 := rfl

private lemma card_nonempty_finset (α : Type*) [Fintype α] :
    Fintype.card {A : Finset α // A.Nonempty} = 2 ^ Fintype.card α - 1 := by
  classical
  have heq : {A : Finset α // A.Nonempty} ≃ {A : Finset α // ¬ A = ∅} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.nonempty_iff_ne_empty
  rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_finset]
  have h1 : Fintype.card {A : Finset α // A = ∅} = 1 := Fintype.card_unique
  rw [h1]

/-- The cardinality of `nonzeroIdempotents (∀ i : ι, R i)` is `2 ^ Fintype.card ι - 1`. -/
theorem pi_card_nonzeroIdempotents [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    Fintype.card (nonzeroIdempotents (∀ i : ι, R i)) = 2 ^ Fintype.card ι - 1 := by
  rw [Fintype.card_congr (piNonzeroIdempotentsEquivNonemptyFinset (R := R)), card_nonempty_finset]

/-- Two nonzero idempotents in `∀ i : ι, R i` have zero product iff their supporting subsets are
disjoint. -/
theorem pi_nonzeroIdempotents_mul_eq_zero_iff_disjoint
    (e f : nonzeroIdempotents (∀ i : ι, R i)) :
    (e : ∀ i, R i) * (f : ∀ i, R i) = 0 ↔
      Disjoint (piNonzeroIdempotentsEquivNonemptyFinset e).1
        (piNonzeroIdempotentsEquivNonemptyFinset f).1 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hie hif
    rw [mem_piNonzeroIdempotentsEquivNonemptyFinset_iff] at hie hif
    have h0 := congr_fun h i; simp [Pi.mul_apply, hie, hif] at h0
  · intro h; funext i
    rcases isIdempotentElem_iff_eq_zero_or_one_local.mp (congr_fun e.2.1 i) with he0 | he1
    · simp [Pi.mul_apply, he0]
    · rcases isIdempotentElem_iff_eq_zero_or_one_local.mp (congr_fun f.2.1 i) with hf0 | hf1
      · simp [Pi.mul_apply, hf0]
      · exact False.elim (h ((mem_piNonzeroIdempotentsEquivNonemptyFinset_iff e i).mpr he1)
          ((mem_piNonzeroIdempotentsEquivNonemptyFinset_iff f i).mpr hf1))

end LocalPiIdempotents

section PiSelfInverse

/-- Equivalence between `selfInverseSet (∀ i : ι, M i)` and
`∀ i : ι, selfInverseSet (M i)`. -/
def piSelfInverseSetEquiv {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)] :
    selfInverseSet (∀ i : ι, M i) ≃ ∀ i : ι, selfInverseSet (M i) where
  toFun u i := ⟨u.1 i, congr_fun u.2 i⟩
  invFun u := ⟨fun i ↦ (u i).1, funext fun i ↦ (u i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem piSelfInverseSetEquiv_apply {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    (u : selfInverseSet (∀ i : ι, M i)) (i : ι) :
    (piSelfInverseSetEquiv u i : M i) = (u : ∀ i, M i) i := rfl

@[simp] theorem piSelfInverseSetEquiv_symm_apply {ι : Type*} {M : ι → Type*} [∀ i, Monoid (M i)]
    (u : ∀ i : ι, selfInverseSet (M i)) :
    (piSelfInverseSetEquiv.symm u : ∀ i, M i) = fun i ↦ (u i : M i) := rfl

/-- The cardinality of `selfInverseSet (∀ i : ι, M i)` is the product of component
cardinalities. -/
theorem pi_card_selfInverseSet {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, Monoid (M i)] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] :
    Fintype.card (selfInverseSet (∀ i : ι, M i)) =
      ∏ i : ι, Fintype.card (selfInverseSet (M i)) := by
  rw [Fintype.card_congr piSelfInverseSetEquiv, Fintype.card_pi]

end PiSelfInverse

/-! ### 2. Degrees and Connectedness on `cleanGraph₂ (∀ i, R i)` -/

section CleanDegrees

/-- Degree of a self-inverse vertex `(e, u)` in `cleanGraph₂ (∀ i : ι, R i)` where `k` is the
number of local factors, `φ` is the unit group order, and `t` is the support size of `e`. -/
def cleanDegreeSelfInv (k φ t : ℕ) : ℕ := (2 ^ (k - t) - 1) * (φ - 1) + (2 ^ k - 2)

/-- Definitional expansion of `cleanDegreeSelfInv`. -/
theorem cleanDegreeSelfInv_def (k φ t : ℕ) :
    cleanDegreeSelfInv k φ t = (2 ^ (k - t) - 1) * (φ - 1) + (2 ^ k - 2) := rfl

/-- Degree of a non-self-inverse vertex `(e, u)` in `cleanGraph₂ (∀ i : ι, R i)` where `k` is
the number of local factors, `φ` is the unit group order, and `t` is the support size of `e`. -/
def cleanDegreeNonSelfInv (k φ t : ℕ) : ℕ := (2 ^ (k - t) - 1) * (φ - 1) + (2 ^ k - 1)

/-- Definitional expansion of `cleanDegreeNonSelfInv`. -/
theorem cleanDegreeNonSelfInv_def (k φ t : ℕ) :
    cleanDegreeNonSelfInv k φ t = (2 ^ (k - t) - 1) * (φ - 1) + (2 ^ k - 1) := rfl

end CleanDegrees

section PiDegreeHelpers

private lemma card_filter_disjoint_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) :
    Fintype.card {B : {X : Finset ι // X.Nonempty} // Disjoint A B.1} =
      2 ^ (Fintype.card ι - A.card) - 1 := by
  have heq :
      {B : {X : Finset ι // X.Nonempty} // Disjoint A B.1} ≃
        {B : Finset ι // B ∈ (Finset.univ \ A).powerset.erase ∅} :=
    { toFun := fun B ↦ ⟨B.1.1, Finset.mem_erase.mpr
        ⟨B.1.2.ne_empty, Finset.mem_powerset.mpr fun x hx ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp B.2 hx⟩⟩⟩
      invFun := fun B ↦
        have hB := Finset.mem_erase.mp B.2
        ⟨⟨B.1, Finset.nonempty_iff_ne_empty.mpr hB.1⟩,
          Finset.disjoint_right.mpr fun x hx ↦ (Finset.mem_sdiff.mp
            (Finset.mem_powerset.mp hB.2 hx)).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]

private lemma card_filter_not_disjoint_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : {X : Finset ι // X.Nonempty}) :
    Fintype.card {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1} =
      2 ^ Fintype.card ι - 2 ^ (Fintype.card ι - A.1.card) := by
  have hsum := Fintype.card_subtype_compl (fun B : {X : Finset ι // X.Nonempty} ↦ Disjoint A.1 B.1)
  have hcard : Fintype.card {X : Finset ι // X.Nonempty} = 2 ^ Fintype.card ι - 1 := by
    have heq : {X : Finset ι // X.Nonempty} ≃ {X : Finset ι // ¬ X = ∅} :=
      Equiv.subtypeEquivRight fun _ ↦ Finset.nonempty_iff_ne_empty
    rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_finset]
    have h1 : Fintype.card {X : Finset ι // X = ∅} = 1 := Fintype.card_unique
    rw [h1]
  have hpow1 : 1 ≤ 2 ^ (Fintype.card ι - A.1.card) := Nat.one_le_two_pow
  have hpow2 : 2 ^ (Fintype.card ι - A.1.card) ≤ 2 ^ Fintype.card ι :=
    Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  rw [card_filter_disjoint_nonempty, hcard] at hsum
  omega

private lemma card_filter_not_disjoint_ne_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : {X : Finset ι // X.Nonempty}) :
    Fintype.card {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1 ∧ B ≠ A} =
      2 ^ Fintype.card ι - 2 ^ (Fintype.card ι - A.1.card) - 1 := by
  have heq :
      {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1 ∧ B ≠ A} ≃
        {B : {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1} // B.1 ≠ A} :=
    { toFun := fun B ↦ ⟨⟨B.1, B.2.1⟩, B.2.2⟩
      invFun := fun B ↦ ⟨B.1.1, B.1.2, B.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq]
  have hnot : ¬ Disjoint A.1 A.1 := by rw [Finset.disjoint_self_iff_empty]; exact A.2.ne_empty
  have hsum := Fintype.card_subtype_compl
    (fun B : {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1} ↦ B.1 = A)
  have huniq :
      Fintype.card {B : {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1} // B.1 = A} =
        1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨⟨A, hnot⟩, rfl⟩, fun x ↦ Subtype.ext (Subtype.ext x.2)⟩
  rw [huniq, card_filter_not_disjoint_nonempty] at hsum
  omega

private lemma mem_selfInverseSet_units_iff_inv_eq {M : Type*} [Monoid M] (u : Mˣ) :
    (u : M) ∈ selfInverseSet M ↔ u⁻¹ = u := by
  rw [mem_selfInverseSet_iff]
  refine ⟨fun h ↦ (eq_inv_of_mul_eq_one_right (Units.ext h)).symm, fun h ↦ ?_⟩
  have hu : u * u = 1 := by nth_rw 2 [← h]; exact mul_inv_cancel u
  exact congrArg Units.val hu

end PiDegreeHelpers

section PiMainTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*}
  [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)]

/-- Exact vertex degree formula for `cleanGraph₂ (∀ i : ι, R i)` over a finite product of finite
local commutative rings. -/
theorem degree_cleanGraph₂_pi [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (v : nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ) :
    (cleanGraph₂ (∀ i : ι, R i)).degree v =
      if (v.2 : ∀ i : ι, R i) ∈ selfInverseSet (∀ i : ι, R i) then
        cleanDegreeSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ)
          (piNonzeroIdempotentsEquivNonemptyFinset v.1).1.card
      else
        cleanDegreeNonSelfInv (Fintype.card ι) (Fintype.card (∀ i : ι, R i)ˣ)
          (piNonzeroIdempotentsEquivNonemptyFinset v.1).1.card := by
  classical
  set A := piNonzeroIdempotentsEquivNonemptyFinset v.1
  have hadj : ∀ w : nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ,
      (cleanGraph₂ (∀ i : ι, R i)).Adj v w ↔
        (piNonzeroIdempotentsEquivNonemptyFinset w.1 ≠ A ∨ w.2 ≠ v.2) ∧
          (Disjoint A.1 (piNonzeroIdempotentsEquivNonemptyFinset w.1).1 ∨ v.2 * w.2 = 1) := by
    intro w
    rw [cleanGraph₂_adj, pi_nonzeroIdempotents_mul_eq_zero_iff_disjoint]
    refine ⟨fun ⟨hne, h⟩ ↦ ⟨?_, h⟩, fun ⟨hne, h⟩ ↦ ⟨?_, h⟩⟩
    · by_contra hcon; push Not at hcon
      exact hne (Prod.ext (piNonzeroIdempotentsEquivNonemptyFinset.injective hcon.1.symm)
        hcon.2.symm)
    · intro hveq; subst hveq; exact hne.elim (fun hA ↦ hA rfl) (fun hu ↦ hu rfl)
  let adjEquiv :
      (cleanGraph₂ (∀ i : ι, R i)).neighborSet v ≃
        ({B : {X : Finset ι // X.Nonempty} // Disjoint A.1 B.1} × (∀ i : ι, R i)ˣ) ⊕
          {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1 ∧ (B ≠ A ∨ v.2⁻¹ ≠ v.2)} :=
    { toFun := fun ⟨w, hw⟩ ↦ by
        have hw' := (hadj w).mp hw
        by_cases hdisj : Disjoint A.1 (piNonzeroIdempotentsEquivNonemptyFinset w.1).1
        · exact Sum.inl (⟨piNonzeroIdempotentsEquivNonemptyFinset w.1, hdisj⟩, w.2)
        · have hinv : w.2 = v.2⁻¹ := eq_inv_of_mul_eq_one_right (hw'.2.resolve_left hdisj)
          exact Sum.inr ⟨piNonzeroIdempotentsEquivNonemptyFinset w.1, hdisj,
            hw'.1.imp id (fun hx ↦ hinv ▸ hx)⟩
      invFun := fun
        | Sum.inl (B, x) =>
          ⟨(piNonzeroIdempotentsEquivNonemptyFinset.symm B.1, x), (hadj _).mpr
            ⟨Or.inl <| by
              simp only [Equiv.apply_symm_apply]
              intro hBA
              have hdisj : Disjoint A.1 A.1 := by nth_rw 2 [← congrArg Subtype.val hBA]; exact B.2
              rw [Finset.disjoint_self_iff_empty] at hdisj
              exact A.2.ne_empty hdisj,
            Or.inl <| by simpa using B.2⟩⟩
        | Sum.inr B =>
          ⟨(piNonzeroIdempotentsEquivNonemptyFinset.symm B.1, v.2⁻¹), (hadj _).mpr
            ⟨by simpa using B.2.2, Or.inr (mul_inv_cancel v.2)⟩⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only
        split_ifs with hdisj
        · exact Subtype.ext (Prod.ext (Equiv.symm_apply_apply _ _) rfl)
        · have hinv : w.2 = v.2⁻¹ :=
            eq_inv_of_mul_eq_one_right (((hadj w).mp hw).2.resolve_left hdisj)
          exact Subtype.ext (Prod.ext (Equiv.symm_apply_apply _ _) hinv.symm)
      right_inv := fun
        | Sum.inl (B, x) => by
          dsimp only; split_ifs with hdisj
          · simp
          · exact absurd (by simpa using B.2) hdisj
        | Sum.inr B => by
          dsimp only; split_ifs with hdisj
          · exact absurd (by simpa using hdisj) B.2.1
          · simp }
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr adjEquiv, Fintype.card_sum,
    Fintype.card_prod, card_filter_disjoint_nonempty]
  set k := Fintype.card ι
  set φ := Fintype.card (∀ i : ι, R i)ˣ
  set t := A.1.card
  have h1le : 1 ≤ t := Finset.card_pos.mpr A.2
  have htle : t ≤ k := Finset.card_le_univ A.1
  have hpow_lt : 2 ^ (k - t) < 2 ^ k :=
    Nat.pow_lt_pow_right (by omega) (Nat.sub_lt (h1le.trans htle) h1le)
  have hpow1 : 1 ≤ 2 ^ (k - t) := Nat.one_le_two_pow
  have hpow2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (h1le.trans htle)
  have hphi : 1 ≤ φ := Fintype.card_pos_iff.mpr ⟨v.2⟩
  have hmul : (2 ^ (k - t) - 1) * φ = (2 ^ (k - t) - 1) * (φ - 1) + (2 ^ (k - t) - 1) := by
    rw [← mul_add_one, Nat.sub_add_cancel hphi]
  by_cases hsi : (v.2 : ∀ i : ι, R i) ∈ selfInverseSet (∀ i : ι, R i)
  · have hinv : ¬ (v.2⁻¹ ≠ v.2) := not_not.mpr ((mem_selfInverseSet_units_iff_inv_eq v.2).mp hsi)
    have hcard_rhs :
        Fintype.card {B : {X : Finset ι // X.Nonempty} //
          ¬ Disjoint A.1 B.1 ∧ (B ≠ A ∨ v.2⁻¹ ≠ v.2)} = 2 ^ k - 2 ^ (k - t) - 1 := by
      have heq :
          {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1 ∧ (B ≠ A ∨ v.2⁻¹ ≠ v.2)} ≃
            {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1 ∧ B ≠ A} :=
        Equiv.subtypeEquivRight fun B ↦ by simp [hinv]
      rw [Fintype.card_congr heq, card_filter_not_disjoint_ne_nonempty A]
    simp only [hsi, ↓reduceIte]
    rw [hcard_rhs, cleanDegreeSelfInv_def, hmul]
    omega
  · have hinv : v.2⁻¹ ≠ v.2 := fun h ↦ hsi ((mem_selfInverseSet_units_iff_inv_eq v.2).mpr h)
    have hcard_rhs :
        Fintype.card {B : {X : Finset ι // X.Nonempty} //
          ¬ Disjoint A.1 B.1 ∧ (B ≠ A ∨ v.2⁻¹ ≠ v.2)} = 2 ^ k - 2 ^ (k - t) := by
      have heq :
          {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1 ∧ (B ≠ A ∨ v.2⁻¹ ≠ v.2)} ≃
            {B : {X : Finset ι // X.Nonempty} // ¬ Disjoint A.1 B.1} :=
        Equiv.subtypeEquivRight fun B ↦ by simp [hinv]
      rw [Fintype.card_congr heq, card_filter_not_disjoint_nonempty A]
    simp only [hsi, ↓reduceIte]
    rw [hcard_rhs, cleanDegreeNonSelfInv_def, hmul]
    omega

omit [DecidableEq ι] in
/-- When `2 ≤ Fintype.card ι`, `cleanGraph₂ (∀ i : ι, R i)` is connected. -/
theorem connected_cleanGraph₂_pi (hι : 2 ≤ Fintype.card ι) :
    (cleanGraph₂ (∀ i : ι, R i)).Connected := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let mkV : {X : Finset ι // X.Nonempty} → (∀ i : ι, R i)ˣ →
      nonzeroIdempotents (∀ i : ι, R i) × (∀ i : ι, R i)ˣ :=
    fun X u ↦ (piNonzeroIdempotentsEquivNonemptyFinset.symm X, u)
  let p₀ := mkV ⟨{i₀}, Finset.singleton_nonempty i₀⟩ 1
  let p₁ := mkV ⟨{i₁}, Finset.singleton_nonempty i₁⟩ 1
  have hadj_of_disj : ∀ (X Y : {A : Finset ι // A.Nonempty}) (u w : (∀ i : ι, R i)ˣ),
      Disjoint X.1 Y.1 → (cleanGraph₂ (∀ i : ι, R i)).Adj (mkV X u) (mkV Y w) := by
    intro X Y u w hdisj
    rw [cleanGraph₂_adj]
    refine ⟨?_, Or.inl ?_⟩
    · intro heq
      have hXeq := congrArg (fun z ↦ (piNonzeroIdempotentsEquivNonemptyFinset z.1).1) heq
      simp only [mkV, Equiv.apply_symm_apply] at hXeq
      have hdisj' : Disjoint X.1 X.1 := by rw [← hXeq] at hdisj; exact hdisj
      rw [Finset.disjoint_self_iff_empty] at hdisj'
      exact X.2.ne_empty hdisj'
    · rw [pi_nonzeroIdempotents_mul_eq_zero_iff_disjoint]; simpa [mkV] using hdisj
  have hp01 : (cleanGraph₂ (∀ i : ι, R i)).Adj p₁ p₀ :=
    hadj_of_disj _ _ 1 1 (Finset.disjoint_singleton.mpr hne.symm)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨p₀, fun v ↦ ?_⟩
  rw [SimpleGraph.reachable_comm]
  set X := piNonzeroIdempotentsEquivNonemptyFinset v.1
  have hv_eq : v = mkV X v.2 :=
    Prod.ext (piNonzeroIdempotentsEquivNonemptyFinset.symm_apply_apply v.1).symm rfl
  rw [hv_eq]
  by_cases hi₀ : i₀ ∉ X.1
  · exact (hadj_of_disj X _ v.2 1 (Finset.disjoint_singleton_right.mpr hi₀)).reachable
  · push Not at hi₀
    by_cases hi₁ : i₁ ∉ X.1
    · exact (hadj_of_disj X _ v.2 1 (Finset.disjoint_singleton_right.mpr hi₁)).reachable.trans
        hp01.reachable
    · push Not at hi₁
      have hne_X : X ≠ ⟨{i₀}, Finset.singleton_nonempty i₀⟩ := fun hEq ↦ by
        have hmem := congrArg (fun Z ↦ i₁ ∈ Z.1) hEq
        simp [hi₁, hne.symm] at hmem
      have hadj_inv : (cleanGraph₂ (∀ i : ι, R i)).Adj (mkV X v.2)
          (mkV ⟨{i₀}, Finset.singleton_nonempty i₀⟩ v.2⁻¹) := by
        rw [cleanGraph₂_adj]
        refine ⟨fun heq ↦ hne_X ?_, Or.inr (mul_inv_cancel v.2)⟩
        simpa [mkV] using congrArg (fun z ↦ piNonzeroIdempotentsEquivNonemptyFinset z.1) heq
      have hadj_mid : (cleanGraph₂ (∀ i : ι, R i)).Adj
          (mkV ⟨{i₀}, Finset.singleton_nonempty i₀⟩ v.2⁻¹) p₁ :=
        hadj_of_disj _ _ v.2⁻¹ 1 (Finset.disjoint_singleton.mpr hne)
      exact hadj_inv.reachable.trans (hadj_mid.reachable.trans hp01.reachable)

end PiMainTheorems

end Papers.arxiv_2505_10090
