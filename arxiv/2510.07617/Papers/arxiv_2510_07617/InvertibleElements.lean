module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Adjoining universal
   inverses to families of elements of free monoids", arXiv:2510.07617,
   https://arxiv.org/abs/2510.07617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07617.FiniteNormalForm
public import PaperLib.GroupTheory.Monoid.Rewriting.SignedMonoid

/-!
# Invertible Elements, Free Group of Units, and Uniqueness of Overlap-Free Sets

This module formalizes the characterizations of one-sided and two-sided invertible elements in
$\langle X : \mathbf{i}(T)\rangle$ and the intrinsic uniqueness of overlap-free inverse-equivalent
subsets:

1. **One-sided invertible elements**:
   characterizations of right-invertible and left-invertible elements of
   $\langle X : \mathbf{i}(T)\rangle$ and $\langle X\rangle$ via nonempty initial and final
   subwords of members of $T$, impossibility of triple-cancellation subwords across normal-form
   products equal to $1$, and non-uniqueness of one-sided inverses in
   $\langle x, y, z : \mathbf{i}(x y), \mathbf{i}(x z)\rangle$.
2. **Two-sided invertible elements, free submonoid, and free group of units**:
   characterization of units in $\langle X : \mathbf{i}(T)\rangle$ as products of $T \cup
   \mathbf{i}(T)$ with unique reduced signed decompositions, characterization of words in
   $\langle X\rangle$ becoming units as $\mathrm{Submonoid.closure}\;T$ with unique $T$-word
   factorizations, canonical multiplicative isomorphisms
   $\langle T\rangle \simeq^* \mathrm{invertibleWordSubmonoid}\;X\;T$ and
   $F(T) \simeq^* \langle X : \mathbf{i}(T)\rangle^\times$, and injectivity of the universal
   arrow $\langle X\rangle \to \langle X : \mathbf{i}(T)\rangle$.
3. **Uniqueness of overlap-free inverse-equivalent subsets and internal subwords**:
   intrinsic recovery of an overlap-free set $T$ as the indecomposable invertible words of
   $\langle X\rangle$, uniqueness of overlap-free inverse-equivalent representatives, computable
   canonical overlap-free reduction `reduceToOverlapFree` on `Finset (FreeMonoid X)`, and the
   internal-subword example $\langle x, y, z : \mathbf{i}(x y z), \mathbf{i}(y)\rangle$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_07617.IsNonemptyPrefixOfMem`,
  `Papers.arxiv_2510_07617.IsNonemptySuffixOfMem`,
  `Papers.arxiv_2510_07617.rightInvAtoms`, `Papers.arxiv_2510_07617.leftInvAtoms`,
  `Papers.arxiv_2510_07617.isRightInvertible_freeAdjoinInv_iff`,
  `Papers.arxiv_2510_07617.isRightInvertible_freeAdjoinInv_of_iff`,
  `Papers.arxiv_2510_07617.isLeftInvertible_freeAdjoinInv_iff`,
  `Papers.arxiv_2510_07617.isLeftInvertible_freeAdjoinInv_of_iff`,
  `Papers.arxiv_2510_07617.normalForm_mul_not_contains_triple`,
  `Papers.arxiv_2510_07617.xyXzSet`, `Papers.arxiv_2510_07617.isOverlapFreeSet_xyXzSet`,
  `Papers.arxiv_2510_07617.xyXz_distinct_right_inverses`.
- `Papers.arxiv_2510_07617.unitAtoms`, `Papers.arxiv_2510_07617.signedTMap`,
  `Papers.arxiv_2510_07617.signedTMap_injective`,
  `Papers.arxiv_2510_07617.isNormalFormWord_signedTMap_iff`,
  `Papers.arxiv_2510_07617.isUnit_freeAdjoinInv_iff`,
  `Papers.arxiv_2510_07617.existsUnique_reduced_signedTMap_of_isUnit`,
  `Papers.arxiv_2510_07617.isUnit_freeAdjoinInv_of_iff`,
  `Papers.arxiv_2510_07617.freeMonoidLiftVal_injective`,
  `Papers.arxiv_2510_07617.existsUnique_freeMonoidT_of_isUnit`,
  `Papers.arxiv_2510_07617.invertibleWordSubmonoid`,
  `Papers.arxiv_2510_07617.freeMonoidEquivInvertibleWordSubmonoid`,
  `Papers.arxiv_2510_07617.freeGroupEquivUnits`,
  `Papers.arxiv_2510_07617.freeAdjoinInv_of_injective_of_isOverlapFreeSet`.
- `Papers.arxiv_2510_07617.indecomposableInvertibleWords`,
  `Papers.arxiv_2510_07617.eq_indecomposableInvertibleWords_of_isOverlapFreeSet`,
  `Papers.arxiv_2510_07617.eq_indecomposableInvertibleWords_of_isInverseEquiv`,
  `Papers.arxiv_2510_07617.overlapFree_unique_of_isInverseEquiv`,
  `Papers.arxiv_2510_07617.existsUnique_overlapFree_isInverseEquiv_of_finite`,
  `Papers.arxiv_2510_07617.reduceToOverlapFree`,
  `Papers.arxiv_2510_07617.isOverlapFreeSet_coe_reduceToOverlapFree`,
  `Papers.arxiv_2510_07617.isInverseEquiv_coe_reduceToOverlapFree`,
  `Papers.arxiv_2510_07617.xyzYSet`, `Papers.arxiv_2510_07617.isOverlapFreeSet_xyzYSet`,
  `Papers.arxiv_2510_07617.xyzY_ne_inv_y`, `Papers.arxiv_2510_07617.xyzY_mul_left_eq`,
  `Papers.arxiv_2510_07617.xyzY_mul_right_eq`.

## Source correspondence

- `monoids_and_invs.tex`:
  - Section 3 (`\label{S.main}`, lines 518–730):
    - Proposition 3.5, Display `(3.3)`, and
      remarks on lines 577–602: `IsNonemptyPrefixOfMem`, `IsNonemptySuffixOfMem`, `rightInvAtoms`,
      `leftInvAtoms`, `isRightInvertible_freeAdjoinInv_iff`,
      `isRightInvertible_freeAdjoinInv_of_iff`, `isLeftInvertible_freeAdjoinInv_iff`,
      `isLeftInvertible_freeAdjoinInv_of_iff`, `normalForm_mul_not_contains_triple`,
      `xyXzSet`, `isOverlapFreeSet_xyXzSet`, `xyXz_distinct_right_inverses`
    - Proposition 3.7: `unitAtoms`, `signedTMap`, `signedTMap_injective`,
      `isNormalFormWord_signedTMap_iff`, `isUnit_freeAdjoinInv_iff`,
      `existsUnique_reduced_signedTMap_of_isUnit`, `isUnit_freeAdjoinInv_of_iff`,
      `freeMonoidLiftVal_injective`, `existsUnique_freeMonoidT_of_isUnit`,
      `invertibleWordSubmonoid`, `freeMonoidEquivInvertibleWordSubmonoid`, `freeGroupEquivUnits`
    - Proposition 3.8 and lines 718–730: `indecomposableInvertibleWords`,
      `eq_indecomposableInvertibleWords_of_isOverlapFreeSet`,
      `eq_indecomposableInvertibleWords_of_isInverseEquiv`,
      `overlapFree_unique_of_isInverseEquiv`, `existsUnique_overlapFree_isInverseEquiv_of_finite`,
      `reduceToOverlapFree`, `isOverlapFreeSet_coe_reduceToOverlapFree`,
      `isInverseEquiv_coe_reduceToOverlapFree`, `xyzYSet`, `isOverlapFreeSet_xyzYSet`,
      `xyzY_ne_inv_y`, `xyzY_mul_left_eq`, `xyzY_mul_right_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07617

universe u

/-! ### 1. One-Sided Invertible Elements of $\langle X : \mathbf{i}(T)\rangle$ -/

section OneSidedInvertibles

variable {X : Type u}

private lemma eq_one_of_len_eq_zero {α : Type*} {w : FreeMonoid α}
    (h : w.toList.length = 0) : w = 1 :=
  FreeMonoid.ext (List.length_eq_zero_iff.mp h)

private lemma len_pos_of_ne_one {α : Type*} {w : FreeMonoid α} (hw : w ≠ 1) :
    0 < w.toList.length :=
  Nat.pos_of_ne_zero fun h ↦ hw (eq_one_of_len_eq_zero h)

/-- A word $w_1 \in \langle X\rangle$ is a nonempty initial subword (prefix) of a member of $T$ if
$w_1 \ne 1$ and $w_1 w_2 \in T$ for some $w_2 \in \langle X\rangle$. -/
def IsNonemptyPrefixOfMem (T : Set (FreeMonoid X)) (w₁ : FreeMonoid X) : Prop :=
  w₁ ≠ 1 ∧ ∃ w₂ : FreeMonoid X, w₁ * w₂ ∈ T

lemma isNonemptyPrefixOfMem_def (T : Set (FreeMonoid X)) (w₁ : FreeMonoid X) :
    IsNonemptyPrefixOfMem T w₁ = (w₁ ≠ 1 ∧ ∃ w₂ : FreeMonoid X, w₁ * w₂ ∈ T) := by rfl

@[simp, grind =] lemma isNonemptyPrefixOfMem_iff {T : Set (FreeMonoid X)} {w₁ : FreeMonoid X} :
    IsNonemptyPrefixOfMem T w₁ ↔ w₁ ≠ 1 ∧ ∃ w₂ : FreeMonoid X, w₁ * w₂ ∈ T := by exact Iff.rfl

/-- A word $w_2 \in \langle X\rangle$ is a nonempty final subword (suffix) of a member of $T$ if
$w_2 \ne 1$ and $w_1 w_2 \in T$ for some $w_1 \in \langle X\rangle$. -/
def IsNonemptySuffixOfMem (T : Set (FreeMonoid X)) (w₂ : FreeMonoid X) : Prop :=
  w₂ ≠ 1 ∧ ∃ w₁ : FreeMonoid X, w₁ * w₂ ∈ T

lemma isNonemptySuffixOfMem_def (T : Set (FreeMonoid X)) (w₂ : FreeMonoid X) :
    IsNonemptySuffixOfMem T w₂ = (w₂ ≠ 1 ∧ ∃ w₁ : FreeMonoid X, w₁ * w₂ ∈ T) := by rfl

@[simp, grind =] lemma isNonemptySuffixOfMem_iff {T : Set (FreeMonoid X)} {w₂ : FreeMonoid X} :
    IsNonemptySuffixOfMem T w₂ ↔ w₂ ≠ 1 ∧ ∃ w₁ : FreeMonoid X, w₁ * w₂ ∈ T := by exact Iff.rfl

/-- Generating set of right-invertible normal-form building blocks in $\langle X \oplus T\rangle$:
formal inverses $\mathbf{i}(t)$ ($t \in T$) together with nonempty prefixes of elements of $T$. -/
def rightInvAtoms (T : Set (FreeMonoid X)) : Set (FreeMonoid (X ⊕ T)) :=
  Set.range (invGen T) ∪ (embedWord X T '' {w₁ | IsNonemptyPrefixOfMem T w₁})

lemma rightInvAtoms_def (T : Set (FreeMonoid X)) :
    rightInvAtoms T =
      Set.range (invGen T) ∪ (embedWord X T '' {w₁ | IsNonemptyPrefixOfMem T w₁}) := by rfl

/-- Generating set of left-invertible normal-form building blocks in $\langle X \oplus T\rangle$:
formal inverses $\mathbf{i}(t)$ ($t \in T$) together with nonempty suffixes of elements of $T$. -/
def leftInvAtoms (T : Set (FreeMonoid X)) : Set (FreeMonoid (X ⊕ T)) :=
  Set.range (invGen T) ∪ (embedWord X T '' {w₂ | IsNonemptySuffixOfMem T w₂})

lemma leftInvAtoms_def (T : Set (FreeMonoid X)) :
    leftInvAtoms T =
      Set.range (invGen T) ∪ (embedWord X T '' {w₂ | IsNonemptySuffixOfMem T w₂}) := by rfl

private lemma isRightInvertible_mk_of_mem_closure_rightInvAtoms {T : Set (FreeMonoid X)}
    {u : FreeMonoid (X ⊕ T)} (hu : u ∈ Submonoid.closure (rightInvAtoms T)) :
    IsRightInvertible (FreeAdjoinInv.mk T u) := by
  induction hu using Submonoid.closure_induction with
  | mem g hg =>
    rcases hg with ⟨t, rfl⟩ | ⟨w₁, hw₁, rfl⟩
    · rw [FreeAdjoinInv.mk_invGen]; exact ⟨FreeAdjoinInv.of T t.1, FreeAdjoinInv.inv_mul_of T t⟩
    · rcases isNonemptyPrefixOfMem_iff.mp hw₁ with ⟨_, w₂, hw₁₂⟩
      rw [FreeAdjoinInv.mk_embedWord]
      refine ⟨FreeAdjoinInv.of T w₂ * FreeAdjoinInv.inv T ⟨w₁ * w₂, hw₁₂⟩, ?_⟩
      rw [← mul_assoc, ← map_mul]; exact FreeAdjoinInv.of_mul_inv T ⟨w₁ * w₂, hw₁₂⟩
  | one => rw [map_one]; exact IsRightInvertible.one
  | mul a b _ _ iha ihb => rw [map_mul]; exact iha.mul ihb

private lemma isLeftInvertible_mk_of_mem_closure_leftInvAtoms {T : Set (FreeMonoid X)}
    {u : FreeMonoid (X ⊕ T)} (hu : u ∈ Submonoid.closure (leftInvAtoms T)) :
    IsLeftInvertible (FreeAdjoinInv.mk T u) := by
  induction hu using Submonoid.closure_induction with
  | mem g hg =>
    rcases hg with ⟨t, rfl⟩ | ⟨w₂, hw₂, rfl⟩
    · rw [FreeAdjoinInv.mk_invGen]; exact ⟨FreeAdjoinInv.of T t.1, FreeAdjoinInv.of_mul_inv T t⟩
    · rcases isNonemptySuffixOfMem_iff.mp hw₂ with ⟨_, w₁, hw₁₂⟩
      rw [FreeAdjoinInv.mk_embedWord]
      refine ⟨FreeAdjoinInv.inv T ⟨w₁ * w₂, hw₁₂⟩ * FreeAdjoinInv.of T w₁, ?_⟩
      rw [mul_assoc, ← map_mul]; exact FreeAdjoinInv.inv_mul_of T ⟨w₁ * w₂, hw₁₂⟩
  | one => rw [map_one]; exact IsLeftInvertible.one
  | mul a b _ _ iha ihb => rw [map_mul]; exact iha.mul ihb

private lemma not_isNormalFormWord_mul_of_mk_mul_eq_one {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) {u v : FreeMonoid (X ⊕ T)}
    (hne : u ≠ 1 ∨ v ≠ 1) (huv : FreeAdjoinInv.mk T (u * v) = 1) :
    ¬ IsNormalFormWord T (u * v) := by
  intro huv_nf
  have heq := (mk_eq_mk_iff_normalFormWord_eq hT).mp (huv.trans (map_one _).symm)
  rw [normalFormWord_mk_of_isNormalFormWord hT huv_nf, map_one, normalFormWord_one hT] at heq
  have hlen := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) heq
  simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
    List.length_nil] at hlen
  rcases hne with hu | hv
  · have := len_pos_of_ne_one hu; omega
  · have := len_pos_of_ne_one hv; omega

private lemma normalForm_mem_closure_rightInvAtoms {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) :
    ∀ n : ℕ, ∀ u : FreeMonoid (X ⊕ T), u.toList.length = n → IsNormalFormWord T u →
      IsRightInvertible (FreeAdjoinInv.mk T u) → u ∈ Submonoid.closure (rightInvAtoms T)
  | 0, u, hlen, _, _ => eq_one_of_len_eq_zero hlen ▸ Submonoid.one_mem _
  | n + 1, u, hlen, hu_nf, hu_ri => by
    rcases isRightInvertible_iff.mp hu_ri with ⟨r, hr⟩
    have hu_ne : u ≠ 1 := fun h0 ↦ by simp [h0] at hlen
    have hnot_nf := not_isNormalFormWord_mul_of_mk_mul_eq_one hT (Or.inl hu_ne)
      (by rw [map_mul, mk_normalFormWord hT r, hr])
    rcases normalForm_mul_redex_cases hu_nf (isNormalFormWord_normalFormWord hT r) hnot_nf
      with ⟨u', _, t, w₁, w₂, hw₁_ne, htw, rfl, _⟩ | ⟨u', _, t, w₁, w₂, _, htw, rfl, _⟩
    · have hu'_ri : IsRightInvertible (FreeAdjoinInv.mk T u') :=
        hu_ri.of_isLeftDivisor ⟨FreeAdjoinInv.of T w₁, by rw [map_mul, FreeAdjoinInv.mk_embedWord]⟩
      have hw₁_pos : 0 < (embedWord X T w₁).toList.length :=
        len_pos_of_ne_one (by simpa using hw₁_ne)
      have hlt : u'.toList.length < n + 1 := by
        rw [FreeMonoid.toList_mul, List.length_append] at hlen; omega
      exact Submonoid.mul_mem _
        (normalForm_mem_closure_rightInvAtoms hT _ u' rfl (isNormalFormWord_of_mul_left hu_nf)
          hu'_ri)
        (Submonoid.subset_closure (by
          rw [rightInvAtoms_def]; exact Or.inr ⟨w₁, isNonemptyPrefixOfMem_iff.mpr
            ⟨hw₁_ne, w₂, htw ▸ t.2⟩, rfl⟩))
    · have hu'_ri : IsRightInvertible (FreeAdjoinInv.mk T u') :=
        hu_ri.of_isLeftDivisor ⟨FreeAdjoinInv.inv T t * FreeAdjoinInv.of T w₁, by
          simp only [map_mul, mul_assoc, FreeAdjoinInv.mk_invGen, FreeAdjoinInv.mk_embedWord]⟩
      have hlt : u'.toList.length < n + 1 := by
        simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
          List.length_singleton] at hlen; omega
      have hw₁_mem : embedWord X T w₁ ∈ Submonoid.closure (rightInvAtoms T) := by
        by_cases hw₁_one : w₁ = 1
        · rw [hw₁_one, map_one]; exact Submonoid.one_mem _
        · exact Submonoid.subset_closure (by
            rw [rightInvAtoms_def]
            exact Or.inr ⟨w₁, isNonemptyPrefixOfMem_iff.mpr ⟨hw₁_one, w₂, htw ▸ t.2⟩, rfl⟩)
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (normalForm_mem_closure_rightInvAtoms hT _ u' rfl
            (isNormalFormWord_of_mul_left (isNormalFormWord_of_mul_left hu_nf)) hu'_ri)
          (Submonoid.subset_closure (by rw [rightInvAtoms_def]; exact Or.inl ⟨t, rfl⟩)))
        hw₁_mem
termination_by n => n
decreasing_by all_goals exact hlt

private lemma normalForm_mem_closure_leftInvAtoms {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) :
    ∀ n : ℕ, ∀ v : FreeMonoid (X ⊕ T), v.toList.length = n → IsNormalFormWord T v →
      IsLeftInvertible (FreeAdjoinInv.mk T v) → v ∈ Submonoid.closure (leftInvAtoms T)
  | 0, v, hlen, _, _ => eq_one_of_len_eq_zero hlen ▸ Submonoid.one_mem _
  | n + 1, v, hlen, hv_nf, hv_li => by
    rcases isLeftInvertible_iff.mp hv_li with ⟨l, hl⟩
    have hv_ne : v ≠ 1 := fun h0 ↦ by simp [h0] at hlen
    have hnot_nf := not_isNormalFormWord_mul_of_mk_mul_eq_one hT (Or.inr hv_ne)
      (by rw [map_mul, mk_normalFormWord hT l, hl])
    rcases normalForm_mul_redex_cases (isNormalFormWord_normalFormWord hT l) hv_nf hnot_nf
      with ⟨_, v', t, w₁, w₂, _, htw, _, rfl⟩ | ⟨_, v', t, w₁, w₂, hw₂_ne, htw, _, rfl⟩
    · have hv'_li : IsLeftInvertible (FreeAdjoinInv.mk T v') :=
        hv_li.of_isRightDivisor ⟨FreeAdjoinInv.of T w₂ * FreeAdjoinInv.inv T t, by
          simp only [map_mul, FreeAdjoinInv.mk_embedWord, FreeAdjoinInv.mk_invGen]⟩
      have hlt : v'.toList.length < n + 1 := by
        simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
          List.length_singleton] at hlen; omega
      have hw₂_mem : embedWord X T w₂ ∈ Submonoid.closure (leftInvAtoms T) := by
        by_cases hw₂_one : w₂ = 1
        · rw [hw₂_one, map_one]; exact Submonoid.one_mem _
        · exact Submonoid.subset_closure (by
            rw [leftInvAtoms_def]
            exact Or.inr ⟨w₂, isNonemptySuffixOfMem_iff.mpr ⟨hw₂_one, w₁, htw ▸ t.2⟩, rfl⟩)
      exact Submonoid.mul_mem _
        (Submonoid.mul_mem _ hw₂_mem
          (Submonoid.subset_closure (by rw [leftInvAtoms_def]; exact Or.inl ⟨t, rfl⟩)))
        (normalForm_mem_closure_leftInvAtoms hT _ v' rfl (isNormalFormWord_of_mul_right hv_nf)
          hv'_li)
    · have hv'_li : IsLeftInvertible (FreeAdjoinInv.mk T v') :=
        hv_li.of_isRightDivisor ⟨FreeAdjoinInv.of T w₂, by rw [map_mul, FreeAdjoinInv.mk_embedWord]⟩
      have hw₂_pos : 0 < (embedWord X T w₂).toList.length :=
        len_pos_of_ne_one (by simpa using hw₂_ne)
      have hlt : v'.toList.length < n + 1 := by
        rw [FreeMonoid.toList_mul, List.length_append] at hlen; omega
      exact Submonoid.mul_mem _
        (Submonoid.subset_closure (by
          rw [leftInvAtoms_def]
          exact Or.inr ⟨w₂, isNonemptySuffixOfMem_iff.mpr ⟨hw₂_ne, w₁, htw ▸ t.2⟩, rfl⟩))
        (normalForm_mem_closure_leftInvAtoms hT _ v' rfl (isNormalFormWord_of_mul_right hv_nf)
          hv'_li)
termination_by n => n
decreasing_by all_goals exact hlt

/-- Characterization of right-invertible elements of $\langle X : \mathbf{i}(T)\rangle$ for an
overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$: $x$ is right-invertible if and
only if its normal form is a product of elements of $\mathbf{i}(T)$ and nonempty initial subwords
of members of $T$. -/
theorem isRightInvertible_freeAdjoinInv_iff {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {x : FreeAdjoinInv X T} :
    IsRightInvertible x ↔ normalFormWord hT x ∈ Submonoid.closure (rightInvAtoms T) :=
  ⟨fun hx ↦ normalForm_mem_closure_rightInvAtoms hT _ _ rfl (isNormalFormWord_normalFormWord hT x)
      (by rwa [mk_normalFormWord]),
    fun hmem ↦ by simpa only [mk_normalFormWord] using
      isRightInvertible_mk_of_mem_closure_rightInvAtoms hmem⟩

private lemma embedWord_mem_closure_atoms_iff {T : Set (FreeMonoid X)} {P : FreeMonoid X → Prop}
    {w : FreeMonoid X} :
    embedWord X T w ∈ Submonoid.closure (Set.range (invGen T) ∪ (embedWord X T '' {u | P u})) ↔
      w ∈ Submonoid.closure {u | P u} := by
  constructor
  · intro hw
    have hmem : ∀ z ∈ Submonoid.closure (Set.range (invGen T) ∪ (embedWord X T '' {u | P u})),
        Multiplicative.toAdd (inrCount z) = 0 →
        ∃ u ∈ Submonoid.closure {u | P u}, z = embedWord X T u := by
      intro z hz
      induction hz using Submonoid.closure_induction with
      | mem g hg =>
        intro hg0
        rcases hg with ⟨t, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [toAdd_inrCount_invGen] at hg0; omega
        · exact ⟨u, Submonoid.subset_closure hu, rfl⟩
      | one => intro _; exact ⟨1, Submonoid.one_mem _, (map_one _).symm⟩
      | mul a b _ _ iha ihb =>
        intro hab0; rw [toAdd_inrCount_mul] at hab0
        rcases iha (by omega) with ⟨ua, hua, rfl⟩
        rcases ihb (by omega) with ⟨ub, hub, rfl⟩
        exact ⟨ua * ub, Submonoid.mul_mem _ hua hub, (map_mul _ _ _).symm⟩
    rcases hmem _ hw (toAdd_inrCount_embedWord w) with ⟨u, hu, heq⟩
    exact embedWord_injective X T heq ▸ hu
  · intro hw
    have hmap := Submonoid.mem_map_of_mem (embedWord X T) hw
    rw [MonoidHom.map_mclosure] at hmap
    exact Submonoid.closure_mono Set.subset_union_right hmap

/-- A word $w \in \langle X\rangle$ becomes right-invertible in $\langle X : \mathbf{i}(T)\rangle$
(with $T$ overlap-free) if and only if $w$ belongs to the submonoid generated by the nonempty
initial subwords of members of $T$. -/
theorem isRightInvertible_freeAdjoinInv_of_iff {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {w : FreeMonoid X} :
    IsRightInvertible (FreeAdjoinInv.of T w) ↔
      w ∈ Submonoid.closure {w₁ | IsNonemptyPrefixOfMem T w₁} := by
  rw [isRightInvertible_freeAdjoinInv_iff hT, normalFormWord_of, rightInvAtoms_def,
    embedWord_mem_closure_atoms_iff]

/-- Characterization of left-invertible elements of $\langle X : \mathbf{i}(T)\rangle$ for an
overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$: $x$ is left-invertible if and
only if its normal form is a product of elements of $\mathbf{i}(T)$ and nonempty final subwords of
members of $T$. -/
theorem isLeftInvertible_freeAdjoinInv_iff {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {x : FreeAdjoinInv X T} :
    IsLeftInvertible x ↔ normalFormWord hT x ∈ Submonoid.closure (leftInvAtoms T) :=
  ⟨fun hx ↦ normalForm_mem_closure_leftInvAtoms hT _ _ rfl (isNormalFormWord_normalFormWord hT x)
      (by rwa [mk_normalFormWord]),
    fun hmem ↦ by simpa only [mk_normalFormWord] using
      isLeftInvertible_mk_of_mem_closure_leftInvAtoms hmem⟩

/-- A word $w \in \langle X\rangle$ becomes left-invertible in $\langle X : \mathbf{i}(T)\rangle$
(with $T$ overlap-free) if and only if $w$ belongs to the submonoid generated by the nonempty
final subwords of members of $T$. -/
theorem isLeftInvertible_freeAdjoinInv_of_iff {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {w : FreeMonoid X} :
    IsLeftInvertible (FreeAdjoinInv.of T w) ↔
      w ∈ Submonoid.closure {w₂ | IsNonemptySuffixOfMem T w₂} := by
  rw [isLeftInvertible_freeAdjoinInv_iff hT, normalFormWord_of, leftInvAtoms_def,
    embedWord_mem_closure_atoms_iff]

/-- If $u, v \in \langle X \oplus T\rangle$ are normal-form words (with $T$ overlap-free) whose
product in $\langle X : \mathbf{i}(T)\rangle$ equals $1$, then the concatenated word $u v$ contains
no factor $\mathbf{i}(t) \, t \, \mathbf{i}(t)$ and no factor $t \, \mathbf{i}(t) \, t$ for any
$t \in T$. -/
theorem normalForm_mul_not_contains_triple {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {u v : FreeMonoid (X ⊕ T)} (hu : IsNormalFormWord T u) (hv : IsNormalFormWord T v)
    (huv : FreeAdjoinInv.mk T u * FreeAdjoinInv.mk T v = 1)
    (p q : FreeMonoid (X ⊕ T)) (t : T) :
    u * v ≠ p * (invGen T t * embedWord X T t.1 * invGen T t) * q ∧
      u * v ≠ p * (embedWord X T t.1 * invGen T t * embedWord X T t.1) * q := by
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · rcases le_or_gt u.toList.length p.toList.length with hup | hpu
    · have h1' : u * v = p * (((invGen T t * embedWord X T t.1) * invGen T t) * q) := by
        simpa only [mul_assoc] using h1
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le h1' hup with ⟨m, rfl, rfl⟩
      exact ((isNormalFormWord_iff.mp hv) m (invGen T t * q) t).2 (by simp only [mul_assoc])
    · have h1' : p * ((invGen T t * embedWord X T t.1 * invGen T t) * q) = u * v := by
        simpa only [mul_assoc] using h1.symm
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le h1' hpu.le with ⟨m₁, rfl, hm₁⟩
      have hm₁_pos : 0 < m₁.toList.length := by
        simp only [FreeMonoid.toList_mul, List.length_append] at hpu; omega
      rcases le_or_gt (invGen T t * embedWord X T t.1).toList.length m₁.toList.length with
          hlm | hml
      · have hm₁' : (invGen T t * embedWord X T t.1) * (invGen T t * q) = m₁ * v := by
          simpa only [mul_assoc] using hm₁
        rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hm₁' hlm with ⟨m₂, rfl, _⟩
        exact ((isNormalFormWord_iff.mp hu) p m₂ t).2 (by simp only [mul_assoc])
      · rcases le_or_gt (invGen T t * embedWord X T t.1 * invGen T t).toList.length
            m₁.toList.length with hlm2 | hml2
        · simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
            List.length_singleton] at hml hlm2; omega
        · rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hm₁.symm hml2.le with
            ⟨m₂, hsplit, rfl⟩
          have hm₂_pos : 0 < m₂.toList.length := by
            have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hsplit
            simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
              List.length_singleton] at hml this ⊢; omega
          have hm₁_ne : m₁ ≠ 1 := fun h0 ↦ by simp [h0] at hm₁_pos
          have hm₂_ne : m₂ ≠ 1 := fun h0 ↦ by simp [h0] at hm₂_pos
          rcases split_head_invGen hm₁_ne
              (by simpa only [mul_assoc] using hsplit ▸ head_invGen_mul t _) with ⟨m₁', rfl⟩
          rcases split_last_invGen hm₂_ne (hsplit ▸ getLast_mul_invGen _ t) with ⟨m₂', rfl⟩
          have hmid : embedWord X T t.1 = m₁' * m₂' := by
            have hleft := (eq_of_invGen_mul_eq_invGen_mul (t₁ := t) (t₂ := t)
              (by simpa only [mul_assoc] using hsplit)).2
            exact (eq_of_mul_invGen_eq_mul_invGen (by simpa only [mul_assoc] using hleft)).1
          rcases embedWord_split_of_mul_eq hmid with ⟨w₁, w₂, rfl, rfl, htw⟩
          have hred : FreeAdjoinInv.mk T (p * (invGen T t * q)) = 1 := by
            calc
              FreeAdjoinInv.mk T (p * (invGen T t * q))
                  = FreeAdjoinInv.mk T p * (FreeAdjoinInv.inv T t * FreeAdjoinInv.of T t.1) *
                      FreeAdjoinInv.inv T t * FreeAdjoinInv.mk T q := by
                    rw [FreeAdjoinInv.inv_mul_of, mul_one]
                    simp only [map_mul, mul_assoc, FreeAdjoinInv.mk_invGen]
              _ = FreeAdjoinInv.mk T (p * (invGen T t * embedWord X T w₁)) *
                    FreeAdjoinInv.mk T (embedWord X T w₂ * invGen T t * q) := by
                    rw [htw]; simp only [map_mul, mul_assoc, FreeAdjoinInv.mk_invGen,
                      FreeAdjoinInv.mk_embedWord]
              _ = 1 := huv
          have hnot_piq : ¬ IsNormalFormWord T (p * (invGen T t * q)) :=
            not_isNormalFormWord_mul_of_mk_mul_eq_one hT
              (Or.inr fun h0 ↦ by
                have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) h0
                simp [toList_invGen] at this)
              hred
          have hti_nf : IsNormalFormWord T (invGen T t * q) := by
            by_contra hq_nf
            rcases normalForm_mul_redex_cases (isNormalFormWord_invGen hT t)
                (isNormalFormWord_of_mul_right hv) hq_nf with
                ⟨u'', _, _, z₁, _, hz₁_ne, _, hu_eq, _⟩ |
                ⟨u'', v'', s, z₁, z₂, _, hsz, hu_eq, hq_eq⟩
            · exact not_getLast_mul_embedWord u'' hz₁_ne t
                (hu_eq ▸ by simpa only [one_mul] using getLast_mul_invGen 1 t)
            · have hz₁_one : z₁ = 1 := by
                by_contra hz₁_ne
                exact not_getLast_mul_embedWord (u'' * invGen T s) hz₁_ne t
                  (hu_eq ▸ by simpa only [one_mul] using getLast_mul_invGen 1 t)
              subst hz₁_one; rw [map_one, mul_one] at hu_eq
              have hu''_one : u'' = 1 := eq_one_of_len_eq_zero <| by
                have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hu_eq
                simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
                  List.length_singleton] at this; omega
              subst hu''_one; rw [one_mul] at hu_eq
              rcases eq_of_invGen_mul_eq_invGen_mul (u₁ := 1) (u₂ := 1)
                  (by simpa only [mul_one] using hu_eq) with ⟨rfl, _⟩
              rw [one_mul] at hsz
              exact ((isNormalFormWord_iff.mp hv) (embedWord X T w₂) v'' t).2
                (by rw [hq_eq, ← hsz]; simp only [mul_assoc])
          rcases normalForm_mul_redex_cases (isNormalFormWord_of_mul_left hu) hti_nf hnot_piq
            with ⟨u'', v'', s, z₁, z₂, _, hsz, hp_eq, hti_eq⟩ |
              ⟨_, v'', _, _, z₂, hz₂_ne, _, _, hti_eq⟩
          · have hz₂_one : z₂ = 1 := by
              by_contra hz₂_ne
              have hhd : (embedWord X T z₂ * (invGen T s * v'')).toList.head? =
                  some (Sum.inr t) := by
                rw [← mul_assoc, ← hti_eq]; exact head_invGen_mul t q
              exact not_head_embedWord_mul hz₂_ne (invGen T s * v'') t hhd
            subst hz₂_one; rw [map_one, one_mul] at hti_eq
            rcases eq_of_invGen_mul_eq_invGen_mul hti_eq with ⟨rfl, _⟩
            rw [mul_one] at hsz
            exact ((isNormalFormWord_iff.mp hu) u'' (embedWord X T w₁) t).1
              (by rw [hp_eq, ← hsz]; simp only [mul_assoc])
          · exact not_head_embedWord_mul hz₂_ne v'' t (hti_eq ▸ head_invGen_mul t q)
  · rcases le_or_gt u.toList.length (p * embedWord X T t.1).toList.length with hup | hpu
    · have h2'' : u * v = (p * embedWord X T t.1) * ((invGen T t * embedWord X T t.1) * q) := by
        simpa only [mul_assoc] using h2
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le h2'' hup with ⟨m, _, rfl⟩
      exact ((isNormalFormWord_iff.mp hv) m q t).2 (by simp only [mul_assoc])
    · have h2'' : (p * embedWord X T t.1 * invGen T t) * (embedWord X T t.1 * q) = u * v := by
        simpa only [mul_assoc] using h2.symm
      have hle : (p * embedWord X T t.1 * invGen T t).toList.length ≤ u.toList.length := by
        simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
          List.length_singleton] at hpu ⊢; omega
      rcases PaperLib.FreeMonoid.levi_prefix_of_length_le h2'' hle with ⟨m, rfl, _⟩
      exact ((isNormalFormWord_iff.mp hu) p m t).1 (by simp only [mul_assoc])

/-- Two-element set $\{x y, x z\} \subseteq \langle \mathrm{Fin}\;3\rangle$ witnessing
non-uniqueness of one-sided inverses in $\langle x, y, z : \mathbf{i}(x y), \mathbf{i}(x z)\rangle$.
-/
@[expose] def xyXzSet : Set (FreeMonoid (Fin 3)) :=
  {FreeMonoid.of 0 * FreeMonoid.of 1, FreeMonoid.of 0 * FreeMonoid.of 2}

lemma xyXzSet_def :
    xyXzSet = {FreeMonoid.of 0 * FreeMonoid.of 1, FreeMonoid.of 0 * FreeMonoid.of 2} := by rfl

/-- The set $\{x y, x z\} \subseteq \langle \mathrm{Fin}\;3\rangle$ is overlap-free. -/
theorem isOverlapFreeSet_xyXzSet : IsOverlapFreeSet xyXzSet := by
  let _ : DecidableEq (FreeMonoid (Fin 3)) :=
    fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm
  let U : Finset (FreeMonoid (Fin 3)) :=
    {FreeMonoid.of 0 * FreeMonoid.of 1, FreeMonoid.of 0 * FreeMonoid.of 2}
  have hcoe : (U : Set (FreeMonoid (Fin 3))) = xyXzSet := by simp [U, xyXzSet_def]
  rw [← hcoe]
  decide

private lemma isNormalFormWord_of_xyXzSet (a : Fin 3) (t : xyXzSet) :
    IsNormalFormWord xyXzSet (embedWord (Fin 3) xyXzSet (FreeMonoid.of a) * invGen xyXzSet t) := by
  rw [isNormalFormWord_iff]
  intro p q s
  have hs_len : s.1.toList.length = 2 := by rcases s with ⟨_, rfl | rfl⟩ <;> rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    (have hlen := congrArg (fun z : FreeMonoid (Fin 3 ⊕ xyXzSet) ↦ z.toList.length) h
     simp only [FreeMonoid.toList_mul, List.length_append, toList_embedWord, List.length_map,
       FreeMonoid.toList_of, List.length_singleton, toList_invGen, hs_len] at hlen; omega)

/-- In $\langle x, y, z : \mathbf{i}(x y), \mathbf{i}(x z)\rangle$, the element $x$ admits two
distinct right inverses $y \, \mathbf{i}(x y)$ and $z \, \mathbf{i}(x z)$. -/
theorem xyXz_distinct_right_inverses :
    let x := FreeAdjoinInv.of xyXzSet (FreeMonoid.of 0)
    let r₁ := FreeAdjoinInv.of xyXzSet (FreeMonoid.of 1) *
      FreeAdjoinInv.inv xyXzSet ⟨FreeMonoid.of 0 * FreeMonoid.of 1, Or.inl rfl⟩
    let r₂ := FreeAdjoinInv.of xyXzSet (FreeMonoid.of 2) *
      FreeAdjoinInv.inv xyXzSet ⟨FreeMonoid.of 0 * FreeMonoid.of 2, Or.inr rfl⟩
    x * r₁ = 1 ∧ x * r₂ = 1 ∧ r₁ ≠ r₂ := by
  intro x r₁ r₂
  refine ⟨by simp only [x, r₁, ← mul_assoc, ← map_mul]; exact FreeAdjoinInv.of_mul_inv _ _,
    by simp only [x, r₂, ← mul_assoc, ← map_mul]; exact FreeAdjoinInv.of_mul_inv _ _,
    fun heq ↦ ?_⟩
  let t₁ : xyXzSet := ⟨FreeMonoid.of 0 * FreeMonoid.of 1, Or.inl rfl⟩
  let t₂ : xyXzSet := ⟨FreeMonoid.of 0 * FreeMonoid.of 2, Or.inr rfl⟩
  let w₁ := embedWord (Fin 3) xyXzSet (FreeMonoid.of 1) * invGen xyXzSet t₁
  let w₂ := embedWord (Fin 3) xyXzSet (FreeMonoid.of 2) * invGen xyXzSet t₂
  have hmk : FreeAdjoinInv.mk xyXzSet w₁ = FreeAdjoinInv.mk xyXzSet w₂ := by
    simpa only [w₁, w₂, r₁, r₂, map_mul, FreeAdjoinInv.mk_embedWord, FreeAdjoinInv.mk_invGen]
      using heq
  have hnf_eq : w₁ = w₂ := by
    have h := (mk_eq_mk_iff_normalFormWord_eq isOverlapFreeSet_xyXzSet).mp hmk
    rwa [normalFormWord_mk_of_isNormalFormWord isOverlapFreeSet_xyXzSet
        (isNormalFormWord_of_xyXzSet 1 t₁),
      normalFormWord_mk_of_isNormalFormWord isOverlapFreeSet_xyXzSet
        (isNormalFormWord_of_xyXzSet 2 t₂)] at h
  have hhd := congrArg (fun z : FreeMonoid (Fin 3 ⊕ xyXzSet) ↦ z.toList.head?) hnf_eq
  simp only [w₁, w₂, FreeMonoid.toList_mul, toList_embedWord, FreeMonoid.toList_of, List.map_cons,
    List.map_nil, List.singleton_append, List.head?_cons, Option.some.injEq, Sum.inl.injEq] at hhd
  omega

end OneSidedInvertibles

/-! ### 2. Two-Sided Invertible Elements, Free Submonoid, and Free Group of Units -/

section TwoSidedInvertibles

variable {X : Type u}

/-- Generating set $T \cup \mathbf{i}(T) \subseteq \langle X \oplus T\rangle$ of two-sided
invertible normal-form building blocks. -/
def unitAtoms (T : Set (FreeMonoid X)) : Set (FreeMonoid (X ⊕ T)) :=
  (embedWord X T '' T) ∪ Set.range (invGen T)

lemma unitAtoms_def (T : Set (FreeMonoid X)) :
    unitAtoms T = (embedWord X T '' T) ∪ Set.range (invGen T) := by rfl

/-- Evaluation map from signed words `FreeMonoid (T × Bool)` to `FreeMonoid (X ⊕ T)`, sending
`(t, true)` to `embedWord X T t.1` and `(t, false)` to `invGen T t`. -/
def signedTMap (T : Set (FreeMonoid X)) : FreeMonoid (T × Bool) →* FreeMonoid (X ⊕ T) :=
  FreeMonoid.lift fun p ↦ if p.2 then embedWord X T p.1.1 else invGen T p.1

lemma signedTMap_def (T : Set (FreeMonoid X)) :
    signedTMap T =
      FreeMonoid.lift fun p : T × Bool ↦ if p.2 then embedWord X T p.1.1 else invGen T p.1 := by
  rfl

@[simp, grind =] lemma signedTMap_of_true (T : Set (FreeMonoid X)) (t : T) :
    signedTMap T (FreeMonoid.of (t, true)) = embedWord X T t.1 := by
  rw [signedTMap_def, FreeMonoid.lift_eval_of]; rfl

@[simp, grind =] lemma signedTMap_of_false (T : Set (FreeMonoid X)) (t : T) :
    signedTMap T (FreeMonoid.of (t, false)) = invGen T t := by
  rw [signedTMap_def, FreeMonoid.lift_eval_of]; rfl

@[simp, grind =] lemma mk_signedTMap_mul_wordInv (T : Set (FreeMonoid X))
    (w : FreeMonoid (T × Bool)) :
    FreeAdjoinInv.mk T (signedTMap T w) *
      FreeAdjoinInv.mk T (signedTMap T (PaperLib.FreeMonoid.wordInv w)) = 1 := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul p u ih =>
    rcases p with ⟨t, b⟩
    rw [PaperLib.FreeMonoid.wordInv_mul, PaperLib.FreeMonoid.wordInv_of,
      map_mul, map_mul, map_mul, map_mul, mul_assoc,
      ← mul_assoc (FreeAdjoinInv.mk T (signedTMap T u)), ih, one_mul]
    cases b
    · simp only [signedTMap_of_false, PaperLib.FreeMonoid.signedInv_mk, Bool.not_false,
        signedTMap_of_true, FreeAdjoinInv.mk_invGen, FreeAdjoinInv.mk_embedWord,
        FreeAdjoinInv.inv_mul_of]
    · simp only [signedTMap_of_true, PaperLib.FreeMonoid.signedInv_mk, Bool.not_true,
        signedTMap_of_false, FreeAdjoinInv.mk_embedWord, FreeAdjoinInv.mk_invGen,
        FreeAdjoinInv.of_mul_inv]

@[simp, grind =] lemma mk_signedTMap_wordInv_mul (T : Set (FreeMonoid X))
    (w : FreeMonoid (T × Bool)) :
    FreeAdjoinInv.mk T (signedTMap T (PaperLib.FreeMonoid.wordInv w)) *
      FreeAdjoinInv.mk T (signedTMap T w) = 1 := by
  simpa only [PaperLib.FreeMonoid.wordInv_wordInv] using
    mk_signedTMap_mul_wordInv T (PaperLib.FreeMonoid.wordInv w)

lemma mrange_signedTMap (T : Set (FreeMonoid X)) :
    MonoidHom.mrange (signedTMap T) = Submonoid.closure (unitAtoms T) := by
  rw [signedTMap_def, FreeMonoid.mrange_lift]
  apply congrArg Submonoid.closure
  ext u
  simp only [Set.mem_range, unitAtoms_def, Set.mem_union, Set.mem_image, Prod.exists,
    Bool.exists_bool]
  exact ⟨fun ⟨t, h⟩ ↦ h.elim (fun h1 ↦ Or.inr ⟨t, h1⟩) (fun h1 ↦ Or.inl ⟨t.1, t.2, h1⟩),
    fun h ↦ h.elim (fun ⟨w, hw, h1⟩ ↦ ⟨⟨w, hw⟩, Or.inr h1⟩) (fun ⟨t, h1⟩ ↦ ⟨t, Or.inl h1⟩)⟩

private lemma isUnit_mk_of_mem_closure_unitAtoms {T : Set (FreeMonoid X)}
    {u : FreeMonoid (X ⊕ T)} (hu : u ∈ Submonoid.closure (unitAtoms T)) :
    IsUnit (FreeAdjoinInv.mk T u) := by
  rw [← mrange_signedTMap] at hu
  rcases hu with ⟨w, rfl⟩
  exact isUnit_iff_exists.mpr ⟨FreeAdjoinInv.mk T (signedTMap T (PaperLib.FreeMonoid.wordInv w)),
    mk_signedTMap_mul_wordInv T w, mk_signedTMap_wordInv_mul T w⟩

private lemma mem_of_isNonemptyPrefix_and_isNonemptySuffix {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) {w : FreeMonoid X}
    (hpre : IsNonemptyPrefixOfMem T w) (hsuf : IsNonemptySuffixOfMem T w) : w ∈ T := by
  rcases isNonemptyPrefixOfMem_iff.mp hpre with ⟨hw_ne, c, hwc⟩
  rcases isNonemptySuffixOfMem_iff.mp hsuf with ⟨_, a, haw⟩
  by_cases hac : a = 1 ∧ c = 1
  · rcases hac with ⟨rfl, rfl⟩; simpa only [mul_one] using hwc
  · exfalso
    have hac_or : a ≠ 1 ∨ c ≠ 1 := by
      by_cases ha : a = 1
      exacts [Or.inr fun hc ↦ hac ⟨ha, hc⟩, Or.inl ha]
    exact hT.not_wordsOverlap haw hwc
      (wordsOverlap_iff.mpr (Or.inl ⟨a, w, c, hw_ne, hac_or, rfl, rfl⟩))

private lemma eq_of_mem_of_mul_eq_mem {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {t₁ t₂ : T} {c : FreeMonoid X} (hc : t₂.1 = t₁.1 * c) : t₁ = t₂ ∧ c = 1 := by
  have hc1 : c = 1 := by
    by_contra hc_ne
    exact hT.not_wordsOverlap t₁.2 t₂.2
      (wordsOverlap_iff.mpr (Or.inl ⟨1, t₁.1, c, hT.ne_one t₁.2, Or.inr hc_ne,
        (one_mul _).symm, hc⟩))
  subst hc1; rw [mul_one] at hc
  exact ⟨Subtype.ext hc.symm, rfl⟩

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, the evaluation map
`signedTMap T : FreeMonoid (T × Bool) →* FreeMonoid (X ⊕ T)` is injective. -/
theorem signedTMap_injective {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    Function.Injective (signedTMap T) := by
  have haux : ∀ n : ℕ, ∀ w₁ w₂ : FreeMonoid (T × Bool), w₁.toList.length = n →
      signedTMap T w₁ = signedTMap T w₂ → w₁ = w₂ := by
    intro n
    induction n with
    | zero =>
      intro w₁ w₂ hlen₁ heq
      have hw₁ := eq_one_of_len_eq_zero hlen₁; subst hw₁
      rw [map_one] at heq
      induction w₂ using FreeMonoid.inductionOn' with
      | one => rfl
      | of_mul p v _ =>
        exfalso
        rcases p with ⟨t, b⟩; cases b
        · simp only [map_mul, signedTMap_of_false] at heq
          have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) heq
          simp [toList_invGen] at this
        · simp only [map_mul, signedTMap_of_true] at heq
          have ht_pos := len_pos_of_ne_one (hT.ne_one t.2)
          have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) heq
          simp only [FreeMonoid.toList_one, List.length_nil, FreeMonoid.toList_mul,
            List.length_append, toList_embedWord, List.length_map] at this; omega
    | succ n ih =>
      intro w₁ w₂ hlen₁ heq
      induction w₁ using FreeMonoid.inductionOn' with
      | one => simp at hlen₁
      | of_mul p₁ v₁ _ =>
        have hlen_v₁ : v₁.toList.length = n := by
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
            List.length_cons] at hlen₁; omega
        induction w₂ using FreeMonoid.inductionOn' with
        | one =>
          exfalso
          rcases p₁ with ⟨t₁, b₁⟩; cases b₁
          · simp only [map_mul, signedTMap_of_false, map_one] at heq
            have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) heq
            simp [toList_invGen] at this
          · simp only [map_mul, signedTMap_of_true, map_one] at heq
            have ht_pos := len_pos_of_ne_one (hT.ne_one t₁.2)
            have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) heq
            simp only [FreeMonoid.toList_mul, List.length_append, toList_embedWord,
              List.length_map, FreeMonoid.toList_one, List.length_nil] at this; omega
        | of_mul p₂ v₂ _ =>
          rcases p₁ with ⟨t₁, b₁⟩; rcases p₂ with ⟨t₂, b₂⟩
          cases b₁ <;> cases b₂
          · simp only [map_mul, signedTMap_of_false] at heq
            rcases eq_of_invGen_mul_eq_invGen_mul heq with ⟨rfl, hv⟩
            rw [ih v₁ v₂ hlen_v₁ hv]
          · exfalso
            simp only [map_mul, signedTMap_of_false, signedTMap_of_true] at heq
            exact not_head_embedWord_mul (hT.ne_one t₂.2) (signedTMap T v₂) t₁
              (heq ▸ head_invGen_mul t₁ _)
          · exfalso
            simp only [map_mul, signedTMap_of_true, signedTMap_of_false] at heq
            exact not_head_embedWord_mul (hT.ne_one t₁.2) (signedTMap T v₁) t₂
              (heq.symm ▸ head_invGen_mul t₂ _)
          · simp only [map_mul, signedTMap_of_true] at heq
            have ht_eq : t₁ = t₂ := by
              rcases le_or_gt (embedWord X T t₁.1).toList.length
                  (embedWord X T t₂.1).toList.length with hle | hgt
              · rcases PaperLib.FreeMonoid.levi_prefix_of_length_le heq hle with ⟨m, hm_emb, _⟩
                rcases embedWord_split_of_mul_eq hm_emb with ⟨z₁, z₂, hz₁, _, htz⟩
                rw [← embedWord_injective X T hz₁] at htz
                exact (eq_of_mem_of_mul_eq_mem hT htz).1
              · rcases PaperLib.FreeMonoid.levi_prefix_of_length_le heq.symm hgt.le with
                  ⟨m, hm_emb, _⟩
                rcases embedWord_split_of_mul_eq hm_emb with ⟨z₁, z₂, hz₁, _, htz⟩
                rw [← embedWord_injective X T hz₁] at htz
                exact (eq_of_mem_of_mul_eq_mem hT htz).1.symm
            subst ht_eq
            rw [ih v₁ v₂ hlen_v₁ (mul_left_cancel heq)]
  exact fun w₁ w₂ heq ↦ haux w₁.toList.length w₁ w₂ rfl heq

private lemma mem_closure_iff_exists_list_nonempty {M : Type*} [Monoid M] {S : Set M} {x : M}
    (hx : x ≠ 1) :
    x ∈ Submonoid.closure S ↔
      ∃ L : List M, L ≠ [] ∧ (∀ a ∈ L, a ∈ S ∧ a ≠ 1) ∧ L.prod = x := by
  constructor
  · intro hx_mem
    have hex : ∃ L : List M, (∀ a ∈ L, a ∈ S ∧ a ≠ 1) ∧ L.prod = x := by
      clear hx
      induction hx_mem using Submonoid.closure_induction with
      | mem g hg =>
        by_cases hg1 : g = 1
        · exact ⟨[], by simp, hg1.symm⟩
        · exact ⟨[g], fun a ha ↦ (List.mem_singleton.mp ha) ▸ ⟨hg, hg1⟩, List.prod_singleton⟩
      | one => exact ⟨[], by simp, rfl⟩
      | mul a b _ _ iha ihb =>
        rcases iha with ⟨La, hLa, hpa⟩; rcases ihb with ⟨Lb, hLb, hpb⟩
        exact ⟨La ++ Lb, fun z hz ↦ (List.mem_append.mp hz).elim (hLa z) (hLb z),
          by rw [List.prod_append, hpa, hpb]⟩
    rcases hex with ⟨L, hL, hprod⟩
    exact ⟨L, fun hnil ↦ hx (by rw [← hprod, hnil, List.prod_nil]), hL, hprod⟩
  · rintro ⟨L, hnil, hLS, rfl⟩
    clear hx hnil
    induction L with
    | nil => exact Submonoid.one_mem _
    | cons a tl ih =>
      rw [List.prod_cons]
      exact Submonoid.mul_mem _ (Submonoid.subset_closure (hLS a (by simp)).1)
        (ih fun b hb ↦ hLS b (by simp [hb]))

private lemma isUnit_factors_of_mul {M : Type*} [Monoid M] {u₁ u₂ : M}
    (hu : IsUnit (u₁ * u₂)) (h₂_ri : IsRightInvertible u₂) : IsUnit u₁ ∧ IsUnit u₂ := by
  have hu_ri := IsUnit.isRightInvertible hu
  have hu_li := IsUnit.isLeftInvertible hu
  have h₂_li : IsLeftInvertible u₂ := hu_li.of_isRightDivisor ⟨u₁, rfl⟩
  have h₂_unit : IsUnit u₂ := isUnit_of_isRightInvertible_of_isLeftInvertible h₂_ri h₂_li
  have h₁_ri : IsRightInvertible u₁ := hu_ri.of_isLeftDivisor ⟨u₂, rfl⟩
  exact ⟨isUnit_of_isRightInvertible_of_isLeftInvertible h₁_ri
    (hu_li.of_isUnit_mul_right h₂_unit), h₂_unit⟩

private lemma isUnit_factors_of_mul_left {M : Type*} [Monoid M] {u₁ u₂ : M}
    (hu : IsUnit (u₁ * u₂)) (h₁_li : IsLeftInvertible u₁) : IsUnit u₁ ∧ IsUnit u₂ := by
  have hu_ri := IsUnit.isRightInvertible hu
  have hu_li := IsUnit.isLeftInvertible hu
  have h₁_ri : IsRightInvertible u₁ := hu_ri.of_isLeftDivisor ⟨u₂, rfl⟩
  have h₁_unit : IsUnit u₁ := isUnit_of_isRightInvertible_of_isLeftInvertible h₁_ri h₁_li
  have h₂_li : IsLeftInvertible u₂ := hu_li.of_isRightDivisor ⟨u₁, rfl⟩
  exact ⟨h₁_unit, isUnit_of_isRightInvertible_of_isLeftInvertible
    (hu_ri.of_isUnit_mul_left h₁_unit) h₂_li⟩

private lemma prod_ne_one_of_ne_nil {α : Type*} {L : List (FreeMonoid α)}
    (hL : L ≠ []) (hne : ∀ a ∈ L, a ≠ 1) : L.prod ≠ 1 := by
  rcases List.exists_cons_of_ne_nil hL with ⟨a, tl, rfl⟩
  have ha_pos := len_pos_of_ne_one (hne a (by simp))
  intro h1
  have := congrArg (fun z : FreeMonoid α ↦ z.toList.length) h1
  simp only [List.prod_cons, FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_one,
    List.length_nil] at this; omega

private lemma normalForm_mem_closure_unitAtoms {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) :
    ∀ n : ℕ, ∀ u : FreeMonoid (X ⊕ T), u.toList.length = n → IsNormalFormWord T u →
      IsUnit (FreeAdjoinInv.mk T u) → u ∈ Submonoid.closure (unitAtoms T)
  | 0, u, hlen, _, _ => eq_one_of_len_eq_zero hlen ▸ Submonoid.one_mem _
  | n + 1, u, hlen, hu_nf, hu_unit => by
    have hu_ne : u ≠ 1 := fun h0 ↦ by simp [h0] at hlen
    have hu_ri := IsUnit.isRightInvertible hu_unit
    have hu_li := IsUnit.isLeftInvertible hu_unit
    have hmem_R : u ∈ Submonoid.closure (rightInvAtoms T) := by
      simpa [normalFormWord_mk_of_isNormalFormWord hT hu_nf] using
        (isRightInvertible_freeAdjoinInv_iff hT).mp hu_ri
    have hmem_L : u ∈ Submonoid.closure (leftInvAtoms T) := by
      simpa [normalFormWord_mk_of_isNormalFormWord hT hu_nf] using
        (isLeftInvertible_freeAdjoinInv_iff hT).mp hu_li
    rcases (mem_closure_iff_exists_list_nonempty hu_ne).mp hmem_R with ⟨LR, hLR_ne, hLR_mem, hLR_p⟩
    rcases (mem_closure_iff_exists_list_nonempty hu_ne).mp hmem_L with ⟨LL, hLL_ne, hLL_mem, hLL_p⟩
    by_cases hsingle : LR.length = 1 ∧ LL.length = 1
    · rcases List.length_eq_one_iff.mp hsingle.1 with ⟨gR, hgR_eq⟩
      rcases List.length_eq_one_iff.mp hsingle.2 with ⟨gL, hgL_eq⟩
      have hgR : u ∈ rightInvAtoms T :=
        (by simpa [hgR_eq] using hLR_p : gR = u) ▸ (hLR_mem gR (by simp [hgR_eq])).1
      have hgL : u ∈ leftInvAtoms T :=
        (by simpa [hgL_eq] using hLL_p : gL = u) ▸ (hLL_mem gL (by simp [hgL_eq])).1
      rw [rightInvAtoms_def] at hgR; rw [leftInvAtoms_def] at hgL
      rcases hgR with ⟨t, rfl⟩ | ⟨w₁, hw₁, rfl⟩
      · exact Submonoid.subset_closure (by rw [unitAtoms_def]; exact Or.inr ⟨t, rfl⟩)
      · rcases hgL with ⟨t, ht_eq⟩ | ⟨w₂, hw₂, hw_eq⟩
        · exact False.elim (invGen_not_mem_embedWord t w₁ (by rw [← ht_eq, toList_invGen]; simp))
        · cases embedWord_injective X T hw_eq
          exact Submonoid.subset_closure (by
            rw [unitAtoms_def]
            exact Or.inl ⟨w₁, mem_of_isNonemptyPrefix_and_isNonemptySuffix hT hw₁ hw₂, rfl⟩)
    · have hgt1 : 1 < LR.length ∨ 1 < LL.length := by
        have := List.length_pos_iff_ne_nil.mpr hLR_ne
        have := List.length_pos_iff_ne_nil.mpr hLL_ne; omega
      rcases hgt1 with hLR_gt | hLL_gt
      · let u₁ := LR.dropLast.prod
        let u₂ := LR.getLast hLR_ne
        have hu_fac : u₁ * u₂ = u := by
          have := congrArg List.prod (List.dropLast_append_getLast hLR_ne)
          simpa [u₁, u₂, List.prod_append, hLR_p] using this
        have hu₂_mem := hLR_mem u₂ (List.getLast_mem hLR_ne)
        have hdl_ne : LR.dropLast ≠ [] := fun hnil ↦ by
          have hdl := LR.length_dropLast; rw [hnil, List.length_nil] at hdl; omega
        have hu₁_ne : u₁ ≠ 1 :=
          prod_ne_one_of_ne_nil hdl_ne fun a ha ↦ (hLR_mem a (List.mem_of_mem_dropLast ha)).2
        rcases isUnit_factors_of_mul (by rwa [← map_mul, hu_fac])
          (isRightInvertible_mk_of_mem_closure_rightInvAtoms
            (Submonoid.subset_closure hu₂_mem.1)) with ⟨hu₁_unit, hu₂_unit⟩
        have hlt₁ : u₁.toList.length < n + 1 := by
          have := len_pos_of_ne_one hu₂_mem.2
          rw [← hu_fac, FreeMonoid.toList_mul, List.length_append] at hlen; omega
        have hlt₂ : u₂.toList.length < n + 1 := by
          have := len_pos_of_ne_one hu₁_ne
          rw [← hu_fac, FreeMonoid.toList_mul, List.length_append] at hlen; omega
        rw [← hu_fac]
        exact Submonoid.mul_mem _
          (normalForm_mem_closure_unitAtoms hT _ u₁ rfl
            (isNormalFormWord_of_mul_left (hu_fac.symm ▸ hu_nf)) hu₁_unit)
          (normalForm_mem_closure_unitAtoms hT _ u₂ rfl
            (isNormalFormWord_of_mul_right (hu_fac.symm ▸ hu_nf)) hu₂_unit)
      · rcases List.exists_cons_of_ne_nil hLL_ne with ⟨u₁, rest, hLL_eq⟩
        let u₂ := rest.prod
        have hu_fac : u₁ * u₂ = u := by simpa [u₂, hLL_eq] using hLL_p
        have hu₁_mem := hLL_mem u₁ (by simp [hLL_eq])
        have hrest_ne : rest ≠ [] := fun hnil ↦ by simp [hLL_eq, hnil] at hLL_gt
        have hu₂_ne : u₂ ≠ 1 :=
          prod_ne_one_of_ne_nil hrest_ne fun a ha ↦ (hLL_mem a (by simp [hLL_eq, ha])).2
        rcases isUnit_factors_of_mul_left (by rwa [← map_mul, hu_fac])
          (isLeftInvertible_mk_of_mem_closure_leftInvAtoms
            (Submonoid.subset_closure hu₁_mem.1)) with ⟨hu₁_unit, hu₂_unit⟩
        have hlt₁ : u₁.toList.length < n + 1 := by
          have := len_pos_of_ne_one hu₂_ne
          rw [← hu_fac, FreeMonoid.toList_mul, List.length_append] at hlen; omega
        have hlt₂ : u₂.toList.length < n + 1 := by
          have := len_pos_of_ne_one hu₁_mem.2
          rw [← hu_fac, FreeMonoid.toList_mul, List.length_append] at hlen; omega
        rw [← hu_fac]
        exact Submonoid.mul_mem _
          (normalForm_mem_closure_unitAtoms hT _ u₁ rfl
            (isNormalFormWord_of_mul_left (hu_fac.symm ▸ hu_nf)) hu₁_unit)
          (normalForm_mem_closure_unitAtoms hT _ u₂ rfl
            (isNormalFormWord_of_mul_right (hu_fac.symm ▸ hu_nf)) hu₂_unit)
termination_by n => n
decreasing_by
  · exact hlt₁
  · exact hlt₂
  · exact hlt₁
  · exact hlt₂

/-- Characterization of units of $\langle X : \mathbf{i}(T)\rangle$ for an overlap-free subset
$T \subseteq \langle X\rangle \setminus \{1\}$: an element $x \in \langle X : \mathbf{i}(T)\rangle$
is a unit if and only if its normal form is a product of elements of $T \cup \mathbf{i}(T)$. -/
theorem isUnit_freeAdjoinInv_iff {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {x : FreeAdjoinInv X T} :
    IsUnit x ↔ normalFormWord hT x ∈ Submonoid.closure (unitAtoms T) :=
  ⟨fun hx ↦ normalForm_mem_closure_unitAtoms hT _ _ rfl (isNormalFormWord_normalFormWord hT x)
      (by rwa [mk_normalFormWord]),
    fun hmem ↦ by simpa only [mk_normalFormWord] using isUnit_mk_of_mem_closure_unitAtoms hmem⟩

/-- An element $x \in \langle X : \mathbf{i}(T)\rangle$ ($T$ overlap-free) is a unit if and only if
it lies in the image of `signedTMap T` under `FreeAdjoinInv.mk T`. -/
theorem isUnit_freeAdjoinInv_iff_exists_signedTMap {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) {x : FreeAdjoinInv X T} :
    IsUnit x ↔ ∃ w : FreeMonoid (T × Bool), FreeAdjoinInv.mk T (signedTMap T w) = x := by
  constructor
  · intro hx
    have hmem : normalFormWord hT x ∈ MonoidHom.mrange (signedTMap T) := by
      rw [mrange_signedTMap]; exact (isUnit_freeAdjoinInv_iff hT).mp hx
    rcases hmem with ⟨w, hw⟩
    exact ⟨w, by rw [hw, mk_normalFormWord]⟩
  · rintro ⟨w, rfl⟩
    apply isUnit_mk_of_mem_closure_unitAtoms
    rw [← mrange_signedTMap]; exact ⟨w, rfl⟩

/-- If `signedTMap T w` is in normal form in $\langle X \oplus T\rangle$, then $w$ is reduced
(contains no adjacent inverse pair `(t, true) * (t, false)` or `(t, false) * (t, true)`). -/
theorem isReduced_of_isNormalFormWord_signedTMap {T : Set (FreeMonoid X)}
    {w : FreeMonoid (T × Bool)} (hnf : IsNormalFormWord T (signedTMap T w)) :
    PaperLib.FreeMonoid.IsRewriteIrreducible
      (PaperLib.FreeMonoid.freeGroupCancelRel T) w := by
  rw [PaperLib.FreeMonoid.isRewriteIrreducible_iff_forall_ne_mul]
  intro p q l r hlr heq
  rcases PaperLib.FreeMonoid.freeGroupCancelRel_iff.mp hlr with ⟨rfl, ⟨t, b⟩, rfl⟩
  have hmap := congrArg (signedTMap T) heq
  cases b
  · simp only [PaperLib.FreeMonoid.signedInv_mk, Bool.not_false, map_mul,
      signedTMap_of_false, signedTMap_of_true] at hmap
    exact ((isNormalFormWord_iff.mp hnf) (signedTMap T p) (signedTMap T q) t).2 hmap
  · simp only [PaperLib.FreeMonoid.signedInv_mk, Bool.not_true, map_mul,
      signedTMap_of_true, signedTMap_of_false] at hmap
    exact ((isNormalFormWord_iff.mp hnf) (signedTMap T p) (signedTMap T q) t).1 hmap

/-- For an overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$, a signed word
$w \in \langle T \times \mathrm{Bool}\rangle$ maps to a normal-form word in
$\langle X \oplus T\rangle$ under `signedTMap T` if and only if $w$ is reduced (irreducible under
`FreeMonoid.freeGroupCancelRel T`). -/
theorem isNormalFormWord_signedTMap_iff {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {w : FreeMonoid (T × Bool)} :
    IsNormalFormWord T (signedTMap T w) ↔
      PaperLib.FreeMonoid.IsRewriteIrreducible
        (PaperLib.FreeMonoid.freeGroupCancelRel T) w := by
  constructor
  · exact isReduced_of_isNormalFormWord_signedTMap
  · induction w using FreeMonoid.inductionOn' with
    | one => intro _; simpa only [map_one] using isNormalFormWord_one T
    | of_mul p v ih =>
      intro hred
      rw [map_mul]
      have hp_nf : IsNormalFormWord T (signedTMap T (FreeMonoid.of p)) := by
        rcases p with ⟨t, b⟩; cases b
        · rw [signedTMap_of_false]; exact isNormalFormWord_invGen hT t
        · rw [signedTMap_of_true]; exact isNormalFormWord_embedWord T t.1
      have hv_nf : IsNormalFormWord T (signedTMap T v) := ih hred.of_mul_right
      by_contra hnot
      rcases normalForm_mul_redex_cases hp_nf hv_nf hnot with
          ⟨u', v', t, w₁, w₂, hw₁_ne, htw, hp_eq, hv_eq⟩ |
          ⟨u', v', t, w₁, w₂, hw₂_ne, htw, hp_eq, hv_eq⟩
      · rcases p with ⟨s, b⟩; cases b
        · rw [signedTMap_of_false] at hp_eq
          exact not_getLast_mul_embedWord u' hw₁_ne s
            (hp_eq ▸ by simpa only [one_mul] using getLast_mul_invGen 1 s)
        · rw [signedTMap_of_true] at hp_eq
          rcases embedWord_split_of_mul_eq hp_eq with ⟨y₁, y₂, _, hy₂, hsy⟩
          cases embedWord_injective X T hy₂
          have hyw : y₁ = 1 ∧ w₂ = 1 := by
            by_contra hnot_one
            have hor : y₁ ≠ 1 ∨ w₂ ≠ 1 := by
              by_cases hy₁ : y₁ = 1
              exacts [Or.inr fun hw₂ ↦ hnot_one ⟨hy₁, hw₂⟩, Or.inl hy₁]
            exact hT.not_wordsOverlap s.2 t.2
              (wordsOverlap_iff.mpr (Or.inl ⟨y₁, w₁, w₂, hw₁_ne, hor, hsy, htw⟩))
          rcases hyw with ⟨rfl, rfl⟩
          rw [one_mul] at hsy; rw [mul_one] at htw
          have hst : s = t := Subtype.ext (hsy.trans htw.symm)
          subst hst
          rw [map_one, one_mul] at hv_eq
          cases v using FreeMonoid.inductionOn' with
          | one =>
            rw [map_one] at hv_eq
            have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hv_eq
            simp [toList_invGen] at this
          | of_mul q v_rem _ =>
            rcases q with ⟨s₂, b₂⟩; cases b₂
            · simp only [map_mul, signedTMap_of_false] at hv_eq
              rcases eq_of_invGen_mul_eq_invGen_mul hv_eq with ⟨rfl, _⟩
              exact (PaperLib.FreeMonoid.isRewriteIrreducible_iff_forall_ne_mul.mp hred)
                1 v_rem _ 1 (PaperLib.FreeMonoid.freeGroupCancelRel_of (s₂, true))
                (by simp [mul_assoc])
            · simp only [map_mul, signedTMap_of_true] at hv_eq
              exact not_head_embedWord_mul (hT.ne_one s₂.2) (signedTMap T v_rem) s
                (hv_eq ▸ head_invGen_mul s _)
      · rcases p with ⟨s, b⟩; cases b
        · rw [signedTMap_of_false] at hp_eq
          have hw₁_one : w₁ = 1 := by
            by_contra hw₁_ne
            exact not_getLast_mul_embedWord (u' * invGen T t) hw₁_ne s
              (hp_eq ▸ by simpa only [one_mul] using getLast_mul_invGen 1 s)
          subst hw₁_one; rw [map_one, mul_one] at hp_eq; rw [one_mul] at htw
          have hu'_one : u' = 1 := eq_one_of_len_eq_zero <| by
            have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hp_eq
            simp only [FreeMonoid.toList_mul, List.length_append, toList_invGen,
              List.length_singleton] at this; omega
          subst hu'_one; rw [one_mul] at hp_eq
          rcases eq_of_invGen_mul_eq_invGen_mul (u₁ := 1) (u₂ := 1)
              (by simpa only [mul_one] using hp_eq) with ⟨rfl, _⟩
          subst htw
          cases v using FreeMonoid.inductionOn' with
          | one =>
            rw [map_one] at hv_eq
            have := congrArg (fun z : FreeMonoid (X ⊕ T) ↦ z.toList.length) hv_eq
            have hs_pos := len_pos_of_ne_one (hT.ne_one s.2)
            simp only [FreeMonoid.toList_one, List.length_nil, FreeMonoid.toList_mul,
              List.length_append, toList_embedWord, List.length_map] at this; omega
          | of_mul q v_rem _ =>
            rcases q with ⟨s₂, b₂⟩; cases b₂
            · simp only [map_mul, signedTMap_of_false] at hv_eq
              exact not_head_embedWord_mul (hT.ne_one s.2) v' s₂
                (hv_eq ▸ head_invGen_mul s₂ _)
            · simp only [map_mul, signedTMap_of_true] at hv_eq
              have hs_eq : s = s₂ := by
                rcases le_or_gt (embedWord X T s₂.1).toList.length
                    (embedWord X T s.1).toList.length with hle | hgt
                · rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hv_eq hle with
                    ⟨m, hm_emb, _⟩
                  rcases embedWord_split_of_mul_eq hm_emb with ⟨z₁, z₂, hz₁, _, hsz⟩
                  rw [← embedWord_injective X T hz₁] at hsz
                  exact (eq_of_mem_of_mul_eq_mem hT hsz).1.symm
                · rcases PaperLib.FreeMonoid.levi_prefix_of_length_le hv_eq.symm hgt.le with
                    ⟨m, hm_emb, _⟩
                  rcases embedWord_split_of_mul_eq hm_emb with ⟨z₁, z₂, hz₁, _, hsz⟩
                  rw [← embedWord_injective X T hz₁] at hsz
                  exact (eq_of_mem_of_mul_eq_mem hT hsz).1
              subst hs_eq
              exact (PaperLib.FreeMonoid.isRewriteIrreducible_iff_forall_ne_mul.mp hred)
                1 v_rem _ 1 (PaperLib.FreeMonoid.freeGroupCancelRel_of (s, false))
                (by simp [mul_assoc])
        · rw [signedTMap_of_true] at hp_eq
          have hc := congrArg (fun z ↦ Multiplicative.toAdd (inrCount z)) hp_eq
          rw [toAdd_inrCount_embedWord, toAdd_inrCount_mul, toAdd_inrCount_mul,
            toAdd_inrCount_invGen] at hc
          omega

/-- For an overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$ and any unit
$x \in \langle X : \mathbf{i}(T)\rangle$, there exists a unique reduced signed word
$w \in \langle T \times \mathrm{Bool}\rangle$ representing $x$, and `signedTMap T w` is precisely
the normal form of $x$. -/
theorem existsUnique_reduced_signedTMap_of_isUnit {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) {x : FreeAdjoinInv X T} (hx : IsUnit x) :
    ∃! w : FreeMonoid (T × Bool),
      PaperLib.FreeMonoid.IsRewriteIrreducible
        (PaperLib.FreeMonoid.freeGroupCancelRel T) w ∧
        FreeAdjoinInv.mk T (signedTMap T w) = x := by
  have hmem : normalFormWord hT x ∈ MonoidHom.mrange (signedTMap T) := by
    rw [mrange_signedTMap]; exact (isUnit_freeAdjoinInv_iff hT).mp hx
  rcases hmem with ⟨w, hw⟩
  have hred : PaperLib.FreeMonoid.IsRewriteIrreducible
      (PaperLib.FreeMonoid.freeGroupCancelRel T) w :=
    isReduced_of_isNormalFormWord_signedTMap (hw.symm ▸ isNormalFormWord_normalFormWord hT x)
  refine ⟨w, ⟨hred, by rw [hw, mk_normalFormWord]⟩, fun w' ⟨hw'_red, hw'_mk⟩ ↦ ?_⟩
  have hnf' : IsNormalFormWord T (signedTMap T w') :=
    (isNormalFormWord_signedTMap_iff hT).mpr hw'_red
  have hw' : signedTMap T w' = normalFormWord hT x := by
    rw [← hw'_mk, normalFormWord_mk_of_isNormalFormWord hT hnf']
  exact signedTMap_injective hT (hw'.trans hw.symm)

/-- Canonical monoid homomorphism $\langle T\rangle \to^* \langle X\rangle$ multiplying words in
$T$. -/
def freeMonoidLiftVal (T : Set (FreeMonoid X)) : FreeMonoid T →* FreeMonoid X :=
  FreeMonoid.lift Subtype.val

lemma freeMonoidLiftVal_def (T : Set (FreeMonoid X)) :
    freeMonoidLiftVal T = FreeMonoid.lift Subtype.val := by rfl

@[simp, grind =] lemma freeMonoidLiftVal_of (T : Set (FreeMonoid X)) (t : T) :
    freeMonoidLiftVal T (FreeMonoid.of t) = t.1 := by
  rw [freeMonoidLiftVal_def, FreeMonoid.lift_eval_of]

lemma embedWord_comp_freeMonoidLiftVal (T : Set (FreeMonoid X)) :
    (embedWord X T).comp (freeMonoidLiftVal T) =
      (signedTMap T).comp (FreeMonoid.map fun t : T ↦ (t, true)) := by
  ext t; simp

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, the multiplication map
`freeMonoidLiftVal T : FreeMonoid T →* FreeMonoid X` is injective (every product of elements of $T$
has a unique factorization into elements of $T$). -/
theorem freeMonoidLiftVal_injective {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    Function.Injective (freeMonoidLiftVal T) := by
  intro u₁ u₂ heq
  have hmap : signedTMap T (FreeMonoid.map (fun t : T ↦ (t, true)) u₁) =
      signedTMap T (FreeMonoid.map (fun t : T ↦ (t, true)) u₂) := by
    have h1 := DFunLike.congr_fun (embedWord_comp_freeMonoidLiftVal T) u₁
    have h2 := DFunLike.congr_fun (embedWord_comp_freeMonoidLiftVal T) u₂
    simp only [MonoidHom.comp_apply] at h1 h2
    rw [← h1, ← h2, heq]
  have hinj_map := signedTMap_injective hT hmap
  have hl := congrArg FreeMonoid.toList hinj_map
  simp only [FreeMonoid.toList_map] at hl
  exact FreeMonoid.ext ((List.map_injective_iff.mpr fun _ _ h ↦ (Prod.mk.inj h).1) hl)

/-- A word $w \in \langle X\rangle$ becomes a two-sided unit in $\langle X : \mathbf{i}(T)\rangle$
($T$ overlap-free) if and only if $w \in \mathrm{Submonoid.closure}\;T$. -/
theorem isUnit_freeAdjoinInv_of_iff {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {w : FreeMonoid X} :
    IsUnit (FreeAdjoinInv.of T w) ↔ w ∈ Submonoid.closure T := by
  rw [isUnit_freeAdjoinInv_iff hT, normalFormWord_of, unitAtoms_def, Set.union_comm]
  exact embedWord_mem_closure_atoms_iff

/-- Every word $w \in \langle X\rangle$ that is invertible in $\langle X : \mathbf{i}(T)\rangle$
($T$ overlap-free) admits a unique expression as a product of elements of $T$. -/
theorem existsUnique_freeMonoidT_of_isUnit {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T)
    {w : FreeMonoid X} (hw : IsUnit (FreeAdjoinInv.of T w)) :
    ∃! u : FreeMonoid T, freeMonoidLiftVal T u = w := by
  have hmem : w ∈ MonoidHom.mrange (freeMonoidLiftVal T) := by
    rw [freeMonoidLiftVal_def, FreeMonoid.mrange_lift, Subtype.range_coe]
    exact (isUnit_freeAdjoinInv_of_iff hT).mp hw
  rcases hmem with ⟨u, rfl⟩
  exact ⟨u, rfl, fun u' hu' ↦ freeMonoidLiftVal_injective hT hu'⟩

/-- The submonoid of words in $\langle X\rangle$ that become two-sided units in
$\langle X : \mathbf{i}(T)\rangle$. -/
def invertibleWordSubmonoid (X : Type u) (T : Set (FreeMonoid X)) : Submonoid (FreeMonoid X) where
  carrier := {w | IsUnit (FreeAdjoinInv.of T w)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_mul]; exact ha.mul hb

@[simp, grind =] lemma mem_invertibleWordSubmonoid_iff {T : Set (FreeMonoid X)}
    {w : FreeMonoid X} :
    w ∈ invertibleWordSubmonoid X T ↔ IsUnit (FreeAdjoinInv.of T w) := by rfl

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, the submonoid of words in
$\langle X\rangle$ invertible in $\langle X : \mathbf{i}(T)\rangle$ is canonically isomorphic to the
free monoid $\langle T\rangle$. -/
noncomputable def freeMonoidEquivInvertibleWordSubmonoid {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) :
    FreeMonoid T ≃* invertibleWordSubmonoid X T :=
  (MulEquiv.ofBijective (MonoidHom.mrangeRestrict (freeMonoidLiftVal T))
    ⟨fun _ _ hab ↦ freeMonoidLiftVal_injective hT (congrArg Subtype.val hab),
      MonoidHom.mrangeRestrict_surjective _⟩).trans
    (MulEquiv.submonoidCongr (by
      ext w
      rw [MonoidHom.mem_mrange]
      constructor
      · rintro ⟨u, rfl⟩
        rw [mem_invertibleWordSubmonoid_iff, isUnit_freeAdjoinInv_of_iff hT]
        have h : freeMonoidLiftVal T u ∈ MonoidHom.mrange (freeMonoidLiftVal T) := ⟨u, rfl⟩
        rwa [freeMonoidLiftVal_def, FreeMonoid.mrange_lift, Subtype.range_coe] at h
      · intro hw
        rcases existsUnique_freeMonoidT_of_isUnit hT hw with ⟨u, rfl, _⟩
        exact ⟨u, rfl⟩))

@[simp, grind =] theorem coe_freeMonoidEquivInvertibleWordSubmonoid_of {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) (t : T) :
    ((freeMonoidEquivInvertibleWordSubmonoid hT (FreeMonoid.of t)) : FreeMonoid X) = t.1 := by
  change freeMonoidLiftVal T (FreeMonoid.of t) = t.1
  exact freeMonoidLiftVal_of T t

/-- Canonical group homomorphism $F(T) \to^* \langle X : \mathbf{i}(T)\rangle^\times$ sending each
generator $t \in T$ to the unit `(of T t.1, inv T t)`. -/
def freeGroupToUnits (T : Set (FreeMonoid X)) : FreeGroup T →* (FreeAdjoinInv X T)ˣ :=
  FreeGroup.lift fun t ↦ FreeAdjoinInv.unitOfMem T t.2

lemma freeGroupToUnits_def (T : Set (FreeMonoid X)) :
    freeGroupToUnits T = FreeGroup.lift fun t ↦ FreeAdjoinInv.unitOfMem T t.2 := by rfl

@[simp, grind =] lemma val_freeGroupToUnits_of (T : Set (FreeMonoid X)) (t : T) :
    ((freeGroupToUnits T (FreeGroup.of t)) : FreeAdjoinInv X T) = FreeAdjoinInv.of T t.1 := by
  rw [freeGroupToUnits_def, FreeGroup.lift_apply_of, FreeAdjoinInv.val_unitOfMem]

private lemma val_freeGroupToUnits_toFreeGroup (T : Set (FreeMonoid X))
    (w : FreeMonoid (T × Bool)) :
    ((freeGroupToUnits T (PaperLib.FreeMonoid.toFreeGroup w)) : FreeAdjoinInv X T) =
      FreeAdjoinInv.mk T (signedTMap T w) := by
  have hhom : ((Units.coeHom (FreeAdjoinInv X T)).comp (freeGroupToUnits T)).comp
      PaperLib.FreeMonoid.toFreeGroup = (FreeAdjoinInv.mk T).comp (signedTMap T) := by
    ext ⟨t, b⟩; cases b <;> simp [freeGroupToUnits_def]
  exact DFunLike.congr_fun hhom w

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, the group of units
$\langle X : \mathbf{i}(T)\rangle^\times$ is canonically isomorphic to the free group $F(T)$ via
`freeGroupToUnits T`. -/
noncomputable def freeGroupEquivUnits {T : Set (FreeMonoid X)} (hT : IsOverlapFreeSet T) :
    FreeGroup T ≃* (FreeAdjoinInv X T)ˣ :=
  MulEquiv.ofBijective (freeGroupToUnits T) ⟨by
    intro g₁ g₂ hg
    rcases PaperLib.FreeMonoid.toFreeGroup_surjective g₁ with ⟨w₁, rfl⟩
    rcases PaperLib.FreeMonoid.toFreeGroup_surjective g₂ with ⟨w₂, rfl⟩
    have hconv := PaperLib.FreeMonoid.isConvergentSystem_freeGroupCancelRel T
    let r₁ := hconv.1.normalForm w₁
    let r₂ := hconv.1.normalForm w₂
    have hr₁ := hconv.1.hasNormalForm_normalForm w₁
    have hr₂ := hconv.1.hasNormalForm_normalForm w₂
    have hfg₁ : PaperLib.FreeMonoid.toFreeGroup w₁ = PaperLib.FreeMonoid.toFreeGroup r₁ :=
      PaperLib.FreeMonoid.toFreeGroup_eq_of_rewritesTo_freeGroupCancelRel hr₁.1
    have hfg₂ : PaperLib.FreeMonoid.toFreeGroup w₂ = PaperLib.FreeMonoid.toFreeGroup r₂ :=
      PaperLib.FreeMonoid.toFreeGroup_eq_of_rewritesTo_freeGroupCancelRel hr₂.1
    rw [hfg₁, hfg₂] at hg ⊢
    have hval : FreeAdjoinInv.mk T (signedTMap T r₁) = FreeAdjoinInv.mk T (signedTMap T r₂) := by
      simpa only [← val_freeGroupToUnits_toFreeGroup] using congrArg Units.val hg
    have hmap_eq : signedTMap T r₁ = signedTMap T r₂ := by
      have h := (mk_eq_mk_iff_normalFormWord_eq hT).mp hval
      rwa [normalFormWord_mk_of_isNormalFormWord hT
          ((isNormalFormWord_signedTMap_iff hT).mpr hr₁.2),
        normalFormWord_mk_of_isNormalFormWord hT
          ((isNormalFormWord_signedTMap_iff hT).mpr hr₂.2)] at h
    exact congrArg PaperLib.FreeMonoid.toFreeGroup (signedTMap_injective hT hmap_eq),
  fun u ↦ by
    rcases (isUnit_freeAdjoinInv_iff_exists_signedTMap hT).mp u.isUnit with ⟨w, hw⟩
    exact ⟨PaperLib.FreeMonoid.toFreeGroup w,
      Units.ext (by rw [val_freeGroupToUnits_toFreeGroup, hw])⟩⟩

@[simp, grind =] theorem val_freeGroupEquivUnits_of {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) (t : T) :
    ((freeGroupEquivUnits hT (FreeGroup.of t)) : FreeAdjoinInv X T) = FreeAdjoinInv.of T t.1 :=
  val_freeGroupToUnits_of T t

/-- When $T \subseteq \langle X\rangle \setminus \{1\}$ is overlap-free, the canonical universal
homomorphism `FreeAdjoinInv.of T : FreeMonoid X →* FreeAdjoinInv X T` is injective. -/
theorem freeAdjoinInv_of_injective_of_isOverlapFreeSet {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) : Function.Injective (FreeAdjoinInv.of T) := by
  intro w₁ w₂ heq
  have hnf := congrArg (normalFormWord hT) heq
  rw [normalFormWord_of, normalFormWord_of] at hnf
  exact embedWord_injective X T hnf

end TwoSidedInvertibles

/-! ### 3. Uniqueness of Overlap-Free Inverse-Equivalent Subsets and Internal Subwords -/

section UniquenessAndInternalSubwords

variable {X : Type u}

/-- The set of nonidentity words in $\langle X\rangle$ that become two-sided units in
$\langle X : \mathbf{i}(S)\rangle$ and have no factorization into two nonidentity words of
$\langle X\rangle$ invertible in $\langle X : \mathbf{i}(S)\rangle$. -/
def indecomposableInvertibleWords (X : Type u) (S : Set (FreeMonoid X)) : Set (FreeMonoid X) :=
  {w | w ≠ 1 ∧ IsUnit (FreeAdjoinInv.of S w) ∧
    ¬ ∃ a b : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧
      IsUnit (FreeAdjoinInv.of S a) ∧ IsUnit (FreeAdjoinInv.of S b) ∧ w = a * b}

lemma indecomposableInvertibleWords_def (X : Type u) (S : Set (FreeMonoid X)) :
    indecomposableInvertibleWords X S =
      {w | w ≠ 1 ∧ IsUnit (FreeAdjoinInv.of S w) ∧
        ¬ ∃ a b : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧
          IsUnit (FreeAdjoinInv.of S a) ∧ IsUnit (FreeAdjoinInv.of S b) ∧ w = a * b} := by
  rfl

@[simp, grind =] lemma mem_indecomposableInvertibleWords_iff {S : Set (FreeMonoid X)}
    {w : FreeMonoid X} :
    w ∈ indecomposableInvertibleWords X S ↔
      w ≠ 1 ∧ IsUnit (FreeAdjoinInv.of S w) ∧
        ¬ ∃ a b : FreeMonoid X, a ≠ 1 ∧ b ≠ 1 ∧
          IsUnit (FreeAdjoinInv.of S a) ∧ IsUnit (FreeAdjoinInv.of S b) ∧ w = a * b := by
  rfl

/-- Inverse-equivalent subsets $S_1, S_2 \subseteq \langle X\rangle$ have identical sets of
invertible words in $\langle X\rangle$ and hence identical sets of indecomposable invertible words.
-/
theorem indecomposableInvertibleWords_eq_of_isInverseEquiv {S₁ S₂ : Set (FreeMonoid X)}
    (h : IsInverseEquiv S₁ S₂) :
    indecomposableInvertibleWords X S₁ = indecomposableInvertibleWords X S₂ := by
  ext w
  simp only [mem_indecomposableInvertibleWords_iff, h.isUnit_freeAdjoinInv_of_iff]

/-- An overlap-free subset $T \subseteq \langle X\rangle \setminus \{1\}$ is equal to the set of
indecomposable nonidentity words of $\langle X\rangle$ invertible in
$\langle X : \mathbf{i}(T)\rangle$. -/
theorem eq_indecomposableInvertibleWords_of_isOverlapFreeSet {T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) :
    T = indecomposableInvertibleWords X T := by
  ext w
  rw [mem_indecomposableInvertibleWords_iff]
  constructor
  · intro hwT
    refine ⟨hT.ne_one hwT, FreeAdjoinInv.isUnit_of_mem T hwT, ?_⟩
    rintro ⟨a, b, ha_ne, hb_ne, ha_u, hb_u, rfl⟩
    rcases existsUnique_freeMonoidT_of_isUnit hT ha_u with ⟨ua, rfl, _⟩
    rcases existsUnique_freeMonoidT_of_isUnit hT hb_u with ⟨ub, rfl, _⟩
    have hua_ne : ua ≠ 1 := fun h0 ↦ ha_ne (by simp [h0])
    have hub_ne : ub ≠ 1 := fun h0 ↦ hb_ne (by simp [h0])
    let t : T := ⟨freeMonoidLiftVal T ua * freeMonoidLiftVal T ub, hwT⟩
    have hu_eq : ua * ub = FreeMonoid.of t :=
      freeMonoidLiftVal_injective hT (by rw [map_mul, freeMonoidLiftVal_of])
    have hlen := congrArg (fun z : FreeMonoid T ↦ z.toList.length) hu_eq
    have := len_pos_of_ne_one hua_ne; have := len_pos_of_ne_one hub_ne
    simp only [FreeMonoid.toList_mul, List.length_append, FreeMonoid.toList_of,
      List.length_singleton] at hlen; omega
  · rintro ⟨hw_ne, hw_u, hindecomp⟩
    rcases existsUnique_freeMonoidT_of_isUnit hT hw_u with ⟨u, rfl, _⟩
    cases hu_list : u.toList with
    | nil => exact False.elim (hw_ne (by simp [FreeMonoid.ext hu_list]))
    | cons t tl =>
      cases tl with
      | nil => simp [FreeMonoid.ext hu_list]
      | cons t₂ tl' =>
        exfalso
        let b_u : FreeMonoid T := FreeMonoid.ofList (t₂ :: tl')
        have hu_split : u = FreeMonoid.of t * b_u := FreeMonoid.ext (by simp [hu_list, b_u])
        have hb_ne : freeMonoidLiftVal T b_u ≠ 1 := fun h0 ↦ by
          have hb_one : b_u = 1 := freeMonoidLiftVal_injective hT (h0.trans (map_one _).symm)
          have := congrArg FreeMonoid.toList hb_one
          simp [b_u] at this
        have hb_u : IsUnit (FreeAdjoinInv.of T (freeMonoidLiftVal T b_u)) := by
          rw [isUnit_freeAdjoinInv_of_iff hT]
          have hmem : freeMonoidLiftVal T b_u ∈ MonoidHom.mrange (freeMonoidLiftVal T) := ⟨b_u, rfl⟩
          rwa [freeMonoidLiftVal_def, FreeMonoid.mrange_lift, Subtype.range_coe] at hmem
        exact hindecomp ⟨t.1, freeMonoidLiftVal T b_u, hT.ne_one t.2, hb_ne,
          FreeAdjoinInv.isUnit_of_mem T t.2, hb_u, by rw [hu_split, map_mul, freeMonoidLiftVal_of]⟩

/-- If $T \subseteq \langle X\rangle \setminus \{1\}$ is an overlap-free subset inverse-equivalent
to $S \subseteq \langle X\rangle$, then $T$ equals `indecomposableInvertibleWords X S`. -/
theorem eq_indecomposableInvertibleWords_of_isInverseEquiv {S T : Set (FreeMonoid X)}
    (hT : IsOverlapFreeSet T) (hTS : IsInverseEquiv T S) :
    T = indecomposableInvertibleWords X S :=
  (eq_indecomposableInvertibleWords_of_isOverlapFreeSet hT).trans
    (indecomposableInvertibleWords_eq_of_isInverseEquiv hTS)

/-- Any two overlap-free subsets $T_1, T_2 \subseteq \langle X\rangle \setminus \{1\}$ that are
inverse-equivalent to the same subset $S \subseteq \langle X\rangle$ are equal. -/
theorem overlapFree_unique_of_isInverseEquiv {S T₁ T₂ : Set (FreeMonoid X)}
    (hT₁ : IsOverlapFreeSet T₁) (hT₂ : IsOverlapFreeSet T₂)
    (h₁ : IsInverseEquiv T₁ S) (h₂ : IsInverseEquiv T₂ S) : T₁ = T₂ :=
  (eq_indecomposableInvertibleWords_of_isInverseEquiv hT₁ h₁).trans
    (eq_indecomposableInvertibleWords_of_isInverseEquiv hT₂ h₂).symm

/-- Every finite subset $S \subseteq \langle X\rangle$ admits a unique overlap-free subset
$T \subseteq \langle X\rangle \setminus \{1\}$ inverse-equivalent to $S$, and $T$ is finite. -/
theorem existsUnique_overlapFree_isInverseEquiv_of_finite {S : Set (FreeMonoid X)}
    (hS : S.Finite) :
    ∃! T : Set (FreeMonoid X), IsOverlapFreeSet T ∧ IsInverseEquiv T S := by
  rcases exists_finite_overlapFree_isInverseEquiv hS with ⟨T, _, hT_of, hTS⟩
  exact ⟨T, ⟨hT_of, hTS⟩, fun T' ⟨hT'_of, hT'S⟩ ↦
    overlapFree_unique_of_isInverseEquiv hT'_of hT_of hT'S hTS⟩

private def reduceMultisetOverlapFree [DecidableEq X] (M : Multiset (FreeMonoid X)) :
    Finset (FreeMonoid X) :=
  Quot.liftOn M (fun L ↦ reduceListOverlapFree L) fun L₁ L₂ hperm ↦ by
    have hset : ({w | w ∈ L₁} : Set (FreeMonoid X)) = ({w | w ∈ L₂} : Set (FreeMonoid X)) := by
      ext w; exact hperm.mem_iff
    exact Finset.coe_inj.mp (overlapFree_unique_of_isInverseEquiv
      (isOverlapFreeSet_coe_reduceListOverlapFree L₁)
      (isOverlapFreeSet_coe_reduceListOverlapFree L₂)
      (hset ▸ isInverseEquiv_coe_reduceListOverlapFree L₁)
      (isInverseEquiv_coe_reduceListOverlapFree L₂))

private lemma reduceMultisetOverlapFree_spec [DecidableEq X] (M : Multiset (FreeMonoid X)) :
    IsOverlapFreeSet (reduceMultisetOverlapFree M : Set (FreeMonoid X)) ∧
      IsInverseEquiv (reduceMultisetOverlapFree M : Set (FreeMonoid X))
        ({w | w ∈ M} : Set (FreeMonoid X)) :=
  Quot.inductionOn M fun L ↦
    ⟨isOverlapFreeSet_coe_reduceListOverlapFree L, isInverseEquiv_coe_reduceListOverlapFree L⟩

/-- Computable canonical overlap-free `Finset` inverse-equivalent to a finite subset
$S : \mathrm{Finset}\;(\mathrm{FreeMonoid}\;X)$ over an alphabet with decidable equality. -/
def reduceToOverlapFree [DecidableEq X] (S : Finset (FreeMonoid X)) : Finset (FreeMonoid X) :=
  reduceMultisetOverlapFree S.val

/-- `reduceToOverlapFree S` is overlap-free. -/
theorem isOverlapFreeSet_coe_reduceToOverlapFree [DecidableEq X] (S : Finset (FreeMonoid X)) :
    IsOverlapFreeSet (reduceToOverlapFree S : Set (FreeMonoid X)) := by
  unfold reduceToOverlapFree
  exact (reduceMultisetOverlapFree_spec S.val).1

/-- `reduceToOverlapFree S` is inverse-equivalent to `S`. -/
theorem isInverseEquiv_coe_reduceToOverlapFree [DecidableEq X] (S : Finset (FreeMonoid X)) :
    IsInverseEquiv (reduceToOverlapFree S : Set (FreeMonoid X)) (S : Set (FreeMonoid X)) := by
  unfold reduceToOverlapFree
  exact (reduceMultisetOverlapFree_spec S.val).2

/-- Two-element set $\{x y z, y\} \subseteq \langle \mathrm{Fin}\;3\rangle$ illustrating that
internal subwords do not count as overlaps, so $z \, \mathbf{i}(x y z) \, x \ne \mathbf{i}(y)$ in
$\langle x, y, z : \mathbf{i}(x y z), \mathbf{i}(y)\rangle$ even though left-multiplying by $x y$
or right-multiplying by $y z$ makes them equal. -/
@[expose] def xyzYSet : Set (FreeMonoid (Fin 3)) :=
  {FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, FreeMonoid.of 1}

lemma xyzYSet_def :
    xyzYSet = {FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, FreeMonoid.of 1} := by rfl

/-- The set $\{x y z, y\} \subseteq \langle \mathrm{Fin}\;3\rangle$ is overlap-free. -/
theorem isOverlapFreeSet_xyzYSet : IsOverlapFreeSet xyzYSet := by
  let _ : DecidableEq (FreeMonoid (Fin 3)) :=
    fun u v ↦ decidable_of_iff (u.toList = v.toList) FreeMonoid.ext_iff.symm
  let U : Finset (FreeMonoid (Fin 3)) :=
    {FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, FreeMonoid.of 1}
  have hcoe : (U : Set (FreeMonoid (Fin 3))) = xyzYSet := by simp [U, xyzYSet_def]
  rw [← hcoe]
  decide

/-- In $\langle x, y, z : \mathbf{i}(x y z), \mathbf{i}(y)\rangle$, the element
$z \, \mathbf{i}(x y z) \, x$ is distinct from $\mathbf{i}(y)$. -/
theorem xyzY_ne_inv_y :
    let x := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 0)
    let z := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 2)
    let ixyz := FreeAdjoinInv.inv xyzYSet
      ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, Or.inl rfl⟩
    let iy := FreeAdjoinInv.inv xyzYSet ⟨FreeMonoid.of 1, Or.inr rfl⟩
    z * ixyz * x ≠ iy := by
  intro x z ixyz iy heq
  let t₁ : xyzYSet := ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, Or.inl rfl⟩
  let t₂ : xyzYSet := ⟨FreeMonoid.of 1, Or.inr rfl⟩
  let w₁ : FreeMonoid (Fin 3 ⊕ xyzYSet) :=
    embedWord (Fin 3) xyzYSet (FreeMonoid.of 2) * invGen xyzYSet t₁ *
      embedWord (Fin 3) xyzYSet (FreeMonoid.of 0)
  let w₂ : FreeMonoid (Fin 3 ⊕ xyzYSet) := invGen xyzYSet t₂
  have hw₁_nf : IsNormalFormWord xyzYSet w₁ := by
    rw [isNormalFormWord_iff]
    intro p q s
    rcases s with ⟨sw, rfl | rfl⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
        (have hlen := congrArg (fun u : FreeMonoid (Fin 3 ⊕ xyzYSet) ↦ u.toList.length) h
         simp only [w₁, FreeMonoid.toList_mul, List.length_append, toList_embedWord,
           List.length_map, FreeMonoid.toList_of, List.length_singleton, toList_invGen] at hlen
         omega)
    · have ht₂_not_mem : Sum.inr t₂ ∉ w₁.toList := by
        intro hm
        have hlist : w₁.toList = [Sum.inl 2, Sum.inr t₁, Sum.inl 0] := rfl
        rw [hlist, List.mem_cons, List.mem_cons, List.mem_singleton] at hm
        rcases hm with h0 | h0 | h0
        · cases h0
        · have hv := congrArg Subtype.val (Sum.inr.inj h0)
          simp only [t₂, t₁, FreeMonoid.ext_iff, FreeMonoid.toList_mul,
            FreeMonoid.toList_of] at hv
          cases hv
        · cases h0
      refine ⟨fun h ↦ ht₂_not_mem ?_, fun h ↦ ht₂_not_mem ?_⟩
      · rw [h]; simp [FreeMonoid.toList_mul, toList_invGen, t₂]
      · rw [h]; simp [FreeMonoid.toList_mul, toList_invGen, t₂]
  have hw₂_nf : IsNormalFormWord xyzYSet w₂ := isNormalFormWord_invGen isOverlapFreeSet_xyzYSet t₂
  have hmk : FreeAdjoinInv.mk xyzYSet w₁ = FreeAdjoinInv.mk xyzYSet w₂ := by
    simpa only [w₁, w₂, x, z, ixyz, iy, map_mul, FreeAdjoinInv.mk_embedWord,
      FreeAdjoinInv.mk_invGen] using heq
  have hnf_eq : w₁ = w₂ := by
    have h := (mk_eq_mk_iff_normalFormWord_eq isOverlapFreeSet_xyzYSet).mp hmk
    rwa [normalFormWord_mk_of_isNormalFormWord isOverlapFreeSet_xyzYSet hw₁_nf,
      normalFormWord_mk_of_isNormalFormWord isOverlapFreeSet_xyzYSet hw₂_nf] at h
  have hlen := congrArg (fun u : FreeMonoid (Fin 3 ⊕ xyzYSet) ↦ u.toList.length) hnf_eq
  simp only [w₁, w₂, FreeMonoid.toList_mul, List.length_append, toList_embedWord, List.length_map,
    FreeMonoid.toList_of, List.length_singleton, toList_invGen] at hlen
  omega

/-- Left-multiplying $z \, \mathbf{i}(x y z) \, x$ and $\mathbf{i}(y)$ by $x y$ makes them equal in
$\langle x, y, z : \mathbf{i}(x y z), \mathbf{i}(y)\rangle$. -/
theorem xyzY_mul_left_eq :
    let x := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 0)
    let y := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 1)
    let z := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 2)
    let ixyz := FreeAdjoinInv.inv xyzYSet
      ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, Or.inl rfl⟩
    let iy := FreeAdjoinInv.inv xyzYSet ⟨FreeMonoid.of 1, Or.inr rfl⟩
    (x * y) * (z * ixyz * x) = (x * y) * iy := by
  intro x y z ixyz iy
  let t₁ : xyzYSet := ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, Or.inl rfl⟩
  let t₂ : xyzYSet := ⟨FreeMonoid.of 1, Or.inr rfl⟩
  calc
    (x * y) * (z * ixyz * x) =
        (FreeAdjoinInv.of xyzYSet t₁.1 * FreeAdjoinInv.inv xyzYSet t₁) * x :=
      by simp only [x, y, z, ixyz, t₁, map_mul, mul_assoc]
    _ = x := by rw [FreeAdjoinInv.of_mul_inv, one_mul]
    _ = x * (FreeAdjoinInv.of xyzYSet t₂.1 * FreeAdjoinInv.inv xyzYSet t₂) := by
      rw [FreeAdjoinInv.of_mul_inv, mul_one]
    _ = (x * y) * iy := by simp only [x, y, iy, t₂, mul_assoc]

/-- Right-multiplying $z \, \mathbf{i}(x y z) \, x$ and $\mathbf{i}(y)$ by $y z$ makes them equal in
$\langle x, y, z : \mathbf{i}(x y z), \mathbf{i}(y)\rangle$. -/
theorem xyzY_mul_right_eq :
    let x := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 0)
    let y := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 1)
    let z := FreeAdjoinInv.of xyzYSet (FreeMonoid.of 2)
    let ixyz := FreeAdjoinInv.inv xyzYSet
      ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, Or.inl rfl⟩
    let iy := FreeAdjoinInv.inv xyzYSet ⟨FreeMonoid.of 1, Or.inr rfl⟩
    (z * ixyz * x) * (y * z) = iy * (y * z) := by
  intro x y z ixyz iy
  let t₁ : xyzYSet := ⟨FreeMonoid.of 0 * FreeMonoid.of 1 * FreeMonoid.of 2, Or.inl rfl⟩
  let t₂ : xyzYSet := ⟨FreeMonoid.of 1, Or.inr rfl⟩
  calc
    (z * ixyz * x) * (y * z) =
        z * (FreeAdjoinInv.inv xyzYSet t₁ * FreeAdjoinInv.of xyzYSet t₁.1) :=
      by simp only [x, y, z, ixyz, t₁, map_mul, mul_assoc]
    _ = z := by rw [FreeAdjoinInv.inv_mul_of, mul_one]
    _ = (FreeAdjoinInv.inv xyzYSet t₂ * FreeAdjoinInv.of xyzYSet t₂.1) * z := by
      rw [FreeAdjoinInv.inv_mul_of, one_mul]
    _ = iy * (y * z) := by simp only [y, z, iy, t₂, mul_assoc]

end UniquenessAndInternalSubwords

end Papers.arxiv_2510_07617
