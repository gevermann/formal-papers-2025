module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karianne Calta, Timothy E. Goldberg, Lauren
   L. Rose, "How Many Cards Should You Lay Out in Quad-128: A Classification of Caps in
   AG(7,2)", arXiv:2501.11173, https://arxiv.org/abs/2501.11173v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Restrict
public import Mathlib.LinearAlgebra.Projection

/-!
# Affine Geometry over $\mathbb{Z}_2$ and Card-Game Encodings for Quad-128

This module formalizes the foundational binary affine-geometric framework and card-game encodings
for caps in $\mathrm{AG}(n, 2)$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_11173.AG2`: canonical model `Fin n → ZMod 2` of $\mathrm{AG}(n, 2)$.
* `Papers.arxiv_2501_11173.QuadCard`, `Papers.arxiv_2501_11173.Quad128Card`: card types for
  $m$-attribute Quads and Quad-128 decks, with bijections `quadCardEquiv`, `quad128CardEquiv` and
  zero-sum characterizations `isQuadCard_iff_sum_eq_zero`, `isQuad128_iff_sum_eq_zero`.
* `Papers.arxiv_2501_11173.mem_affineSpan_iff_odd_finset_sum`,
  `Papers.arxiv_2501_11173.mem_affineSpan_iff_odd_tuple_sum`: odd-sum affine-span criteria.
* `Papers.arxiv_2501_11173.AffinelyEquivalent`, `Papers.arxiv_2501_11173.IsAffineDepRel`:
  affine equivalence of finite point sets and even zero-sum affine dependence relations.
* `Papers.arxiv_2501_11173.affineDim`, `Papers.arxiv_2501_11173.HasAffineDim`,
  `Papers.arxiv_2501_11173.IsSetBasis`, `Papers.arxiv_2501_11173.basisSupport`,
  `Papers.arxiv_2501_11173.depSymmDiff`: affine dimension, set bases, unique odd basis support,
  and symmetric-difference decomposition of affine dependence relations.
* `Papers.arxiv_2501_11173.HasBasisType`, `Papers.arxiv_2501_11173.HasOrderedExtendedType`,
  `Papers.arxiv_2501_11173.HasBasisExtendedType`, `Papers.arxiv_2501_11173.FitsTemplate`:
  types, extended types, dependent set templates, standard template realization, the dimension-8
  extended-type counterexample, and the Affine Basis Exchange Theorem `affineBasisExchange`.

## Source correspondence

* `arXiv:2501.11173v1`, Section 1.1: card encodings for Quads and Quad-128, zero-sum
  characterization of quads.
* Section 2: odd-sum affine combinations, affine equivalence, affine
  dependence relations, bases and unique odd basis support,
  types and extended types, dependent set templates, dimension-8 non-equivalence example, and the
  Affine Basis Exchange Theorem.

## Formalization Notes

None.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2501_11173

/-! ### Ambient space $\mathrm{AG}(n, 2)$ and characteristic-2 vector identities -/

/-- The finite affine geometry $\mathrm{AG}(n, 2)$ modeled as the vector space `Fin n → ZMod 2`. -/
abbrev AG2 (n : ℕ) : Type := Fin n → ZMod 2

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide
private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-- Every vector in a `ZMod 2`-module has order at most $2$ under addition. -/
@[scoped simp] theorem zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by rw [← one_smul (ZMod 2) v, ← add_smul, zmod2_one_add_one, zero_smul]

/-- In `AG2 n`, adding any vector to itself yields zero. -/
theorem add_self_eq_zero {n : ℕ} (v : AG2 n) : v + v = 0 := zmod2_add_self v

/-- In `AG2 n`, doubling any vector via natural-number scalar multiplication yields zero. -/
theorem two_smul_eq_zero {n : ℕ} (v : AG2 n) : (2 : ℕ) • v = 0 := by rw [two_smul, add_self_eq_zero]

/-- Negation equals identity in any `ZMod 2`-module. -/
@[scoped simp] theorem zmod2_neg_eq_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : V) : -v = v := neg_eq_iff_add_eq_zero.mpr (zmod2_add_self v)
private theorem zmod2_sub_eq_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u v : V) :
    u - v = u + v := by rw [sub_eq_add_neg, zmod2_neg_eq_self]

/-- In `AG2 n`, vector subtraction coincides with vector addition. -/
theorem sub_eq_add {n : ℕ} (u v : AG2 n) : u - v = u + v := zmod2_sub_eq_add u v

/-- In `AG2 n`, affine point subtraction `-ᵥ` coincides with vector addition. -/
theorem vsub_eq_add {n : ℕ} (u v : AG2 n) : u -ᵥ v = u + v := sub_eq_add u v

private theorem zmod2_natCast_eq_one_iff_odd (k : ℕ) : (k : ZMod 2) = 1 ↔ Odd k := by
  rw [Nat.odd_iff]; rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · refine ⟨fun hc ↦ ?_, by omega⟩; have hk : k = 2 * (k / 2) := by omega
    rw [hk, Nat.cast_mul, Nat.cast_ofNat, zmod2_two_eq_zero, zero_mul] at hc; cases hc
  · refine ⟨fun _ ↦ h1, fun _ ↦ ?_⟩; have hk : k = 2 * (k / 2) + 1 := by omega
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, zmod2_two_eq_zero, zero_mul, zero_add,
      Nat.cast_one]
private theorem zmod2_sum_eq_card_filter {ι : Type*} (s : Finset ι) (w : ι → ZMod 2) :
    ∑ i ∈ s, w i = ({i ∈ s | w i = 1}.card : ZMod 2) := by
  calc ∑ i ∈ s, w i = ∑ i ∈ s, if w i = 1 then (1 : ZMod 2) else 0 := Finset.sum_congr rfl
        fun i _ ↦ by rcases zmod2_eq_zero_or_one (w i) with h | h <;> [simp [h]; simp [h]]
    _ = ({i ∈ s | w i = 1}.card : ZMod 2) := by rw [← Finset.sum_filter]; simp
private theorem zmod2_sum_eq_one_iff_odd_filter {ι : Type*} (s : Finset ι) (w : ι → ZMod 2) :
    ∑ i ∈ s, w i = 1 ↔ Odd {i ∈ s | w i = 1}.card := by
  rw [zmod2_sum_eq_card_filter, zmod2_natCast_eq_one_iff_odd]
private theorem zmod2_sum_eq_zero_iff_even_filter {ι : Type*} (s : Finset ι) (w : ι → ZMod 2) :
    ∑ i ∈ s, w i = 0 ↔ Even {i ∈ s | w i = 1}.card := by
  rw [zmod2_sum_eq_card_filter, ZMod.natCast_eq_zero_iff_even]

/-! ### Quads and Quad-128 card-game encodings -/

/-- A card in an $m$-attribute Quads deck, where each attribute takes one of $4$ values. -/
abbrev QuadCard (m : ℕ) : Type := Fin m → Fin 4

/-- A card in the Quad-128 deck ($3$ four-state attributes and $1$ two-state half-attribute). -/
abbrev Quad128Card : Type := (Fin 3 → Fin 4) × ZMod 2

/-- Four values of a four-state attribute satisfy the Quads pattern when they are all equal,
pairwise distinct, or partitioned into two pairs of equal values. -/
def IsFullAttrPattern (a b c d : Fin 4) : Prop :=
  (a = b ∧ b = c ∧ c = d) ∨ ({a, b, c, d} : Finset (Fin 4)).card = 4 ∨
    (((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧ ¬(a = b ∧ b = c ∧ c = d))
theorem isFullAttrPattern_def (a b c d : Fin 4) :
    IsFullAttrPattern a b c d = ((a = b ∧ b = c ∧ c = d) ∨
      ({a, b, c, d} : Finset (Fin 4)).card = 4 ∨
      (((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧ ¬(a = b ∧ b = c ∧ c = d))) := by
  unfold IsFullAttrPattern; rfl

/-- Compact characterization of `IsFullAttrPattern`: either all four values are distinct, or they
partition into two equal pairs (which subsumes the all-equal case). -/
@[simp, grind =] theorem isFullAttrPattern_iff (a b c d : Fin 4) :
    IsFullAttrPattern a b c d ↔ ({a, b, c, d} : Finset (Fin 4)).card = 4 ∨
      (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold IsFullAttrPattern; by_cases hall : a = b ∧ b = c ∧ c = d
  · rcases hall with ⟨rfl, rfl, rfl⟩; simp
  · simp [hall]

/-- Mutual exclusivity of the three disjoint clauses in `IsFullAttrPattern`. -/
theorem isFullAttrPattern_trichotomy (a b c d : Fin 4) :
    ¬((a = b ∧ b = c ∧ c = d) ∧ ({a, b, c, d} : Finset (Fin 4)).card = 4) ∧
      ¬(({a, b, c, d} : Finset (Fin 4)).card = 4 ∧
        (((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧ ¬(a = b ∧ b = c ∧ c = d))) ∧
      ¬((a = b ∧ b = c ∧ c = d) ∧
        (((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧ ¬(a = b ∧ b = c ∧ c = d))) := by
  refine ⟨fun ⟨⟨rfl, rfl, rfl⟩, hc⟩ ↦ by simp at hc, ?_, fun h ↦ h.2.2 h.1⟩
  rintro ⟨hcard, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
  · have heq : ({a, a, c, c} : Finset (Fin 4)) = {a, c} := by ext x; simp
    have := Finset.card_le_two (a := a) (b := c); rw [heq] at hcard; omega
  · have heq : ({a, b, a, b} : Finset (Fin 4)) = {a, b} := by ext x; simp
    have := Finset.card_le_two (a := a) (b := b); rw [heq] at hcard; omega
  · have heq : ({a, b, b, a} : Finset (Fin 4)) = {a, b} := by ext x; simp [or_comm]
    have := Finset.card_le_two (a := a) (b := b); rw [heq] at hcard; omega

/-- Four values of a two-state half-attribute satisfy the Quads pattern when they are all equal
or split into two pairs of equal values. -/
def IsHalfAttrPattern (a b c d : ZMod 2) : Prop :=
  (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
theorem isHalfAttrPattern_def (a b c d : ZMod 2) :
    IsHalfAttrPattern a b c d = ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  unfold IsHalfAttrPattern; rfl
@[simp, grind =] theorem isHalfAttrPattern_iff (a b c d : ZMod 2) :
    IsHalfAttrPattern a b c d ↔ (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := Iff.rfl

/-- Four cards in `QuadCard m` form a card-game quad when they are pairwise distinct and satisfy
`IsFullAttrPattern` in every attribute. -/
def IsQuadCard {m : ℕ} (A B C D : QuadCard m) : Prop :=
  ({A, B, C, D} : Finset (QuadCard m)).card = 4 ∧
    ∀ i : Fin m, IsFullAttrPattern (A i) (B i) (C i) (D i)
theorem isQuadCard_def {m : ℕ} (A B C D : QuadCard m) :
    IsQuadCard A B C D = (({A, B, C, D} : Finset (QuadCard m)).card = 4 ∧
      ∀ i : Fin m, IsFullAttrPattern (A i) (B i) (C i) (D i)) := by unfold IsQuadCard; rfl

/-- Four cards in `Quad128Card` form a card-game quad when they are pairwise distinct, satisfy
`IsFullAttrPattern` in the $3$ full attributes, and satisfy `IsHalfAttrPattern` in the $4$-th. -/
def IsQuad128 (A B C D : Quad128Card) : Prop :=
  ({A, B, C, D} : Finset Quad128Card).card = 4 ∧
    (∀ i : Fin 3, IsFullAttrPattern (A.1 i) (B.1 i) (C.1 i) (D.1 i)) ∧
    IsHalfAttrPattern A.2 B.2 C.2 D.2
theorem isQuad128_def (A B C D : Quad128Card) :
    IsQuad128 A B C D = (({A, B, C, D} : Finset Quad128Card).card = 4 ∧
      (∀ i : Fin 3, IsFullAttrPattern (A.1 i) (B.1 i) (C.1 i) (D.1 i)) ∧
      IsHalfAttrPattern A.2 B.2 C.2 D.2) := by unfold IsQuad128; rfl

/-- Bijective binary encoding of a four-state attribute `Fin 4` as `ZMod 2 × ZMod 2`. -/
def encodeAttr4 : Fin 4 ≃ (ZMod 2 × ZMod 2) where
  toFun x := ((x.val / 2 : ℕ), (x.val % 2 : ℕ))
  invFun p := ⟨2 * p.1.val + p.2.val, by have := p.1.val_lt; have := p.2.val_lt; omega⟩
  left_inv x := by fin_cases x <;> decide
  right_inv p := by rcases p with ⟨p1, p2⟩; fin_cases p1 <;> fin_cases p2 <;> decide

private theorem isFullAttrPattern_iff_encodeAttr4_sum_eq_zero (a b c d : Fin 4) :
    IsFullAttrPattern a b c d ↔
      encodeAttr4 a + encodeAttr4 b + encodeAttr4 c + encodeAttr4 d = 0 := by
  unfold IsFullAttrPattern encodeAttr4; revert a b c d; decide
private theorem isHalfAttrPattern_iff_sum_eq_zero (a b c d : ZMod 2) :
    IsHalfAttrPattern a b c d ↔ a + b + c + d = 0 := by
  unfold IsHalfAttrPattern; revert a b c d; decide

/-- Bijective encoding of an $m$-attribute Quads card as a vector in `AG2 (2 * m)`. -/
def quadCardEquiv (m : ℕ) : QuadCard m ≃ AG2 (2 * m) where
  toFun A j :=
    let attr := encodeAttr4 (A ⟨j.val / 2, by omega⟩)
    if j.val % 2 = 0 then attr.1 else attr.2
  invFun v i := encodeAttr4.symm (v ⟨2 * i.val, by omega⟩, v ⟨2 * i.val + 1, by omega⟩)
  left_inv A := by
    ext i; have h : (2 * i.val) / 2 = i.val ∧ (2 * i.val + 1) / 2 = i.val ∧
      (2 * i.val) % 2 = 0 ∧ (2 * i.val + 1) % 2 = 1 := by omega
    simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  right_inv v := by
    ext j; by_cases hj : j.val % 2 = 0
    · have heq : (⟨2 * (j.val / 2), by omega⟩ : Fin (2 * m)) = j := by
        apply Fin.ext; change 2 * (j.val / 2) = j.val; omega
      simp [hj, heq]
    · have heq : (⟨2 * (j.val / 2) + 1, by omega⟩ : Fin (2 * m)) = j := by
        apply Fin.ext; change 2 * (j.val / 2) + 1 = j.val; omega
      simp [hj, heq]

/-- Bijective encoding of a Quad-128 card as a vector in `AG2 7`. -/
def quad128CardEquiv : Quad128Card ≃ AG2 7 where
  toFun A j := if hj : j.val < 6 then quadCardEquiv 3 A.1 ⟨j.val, hj⟩ else A.2
  invFun v := ((quadCardEquiv 3).symm (fun j : Fin 6 ↦ v ⟨j.val, by omega⟩), v ⟨6, by decide⟩)
  left_inv A := by
    rcases A with ⟨f, z⟩
    have hfun : (fun j : Fin 6 ↦
        if hj : (⟨j.val, by omega⟩ : Fin 7).val < 6 then quadCardEquiv 3 f ⟨j.val, hj⟩ else z) =
          quadCardEquiv 3 f := by ext j; simp [j.isLt]
    exact Prod.ext (by simp only [hfun, Equiv.symm_apply_apply]) (by simp)
  right_inv v := by
    ext j; by_cases hj : j.val < 6
    · simp [hj]
    · have hj6 : j = ⟨6, by decide⟩ := by apply Fin.ext; change j.val = 6; have := j.isLt; omega
      subst hj6; simp

/-- Four cards in `QuadCard m` form a quad if and only if they are pairwise distinct and their
encoded vectors in `AG2 (2 * m)` sum to zero. -/
theorem isQuadCard_iff_sum_eq_zero {m : ℕ} (A B C D : QuadCard m) :
    IsQuadCard A B C D ↔ ({A, B, C, D} : Finset (QuadCard m)).card = 4 ∧
      quadCardEquiv m A + quadCardEquiv m B + quadCardEquiv m C + quadCardEquiv m D = 0 := by
  unfold IsQuadCard; refine and_congr_right fun _ ↦ ?_
  simp_rw [isFullAttrPattern_iff_encodeAttr4_sum_eq_zero]; constructor
  · intro h; ext j; have hi := Prod.ext_iff.mp (h ⟨j.val / 2, by omega⟩)
    by_cases hj : j.val % 2 = 0 <;> [simpa [quadCardEquiv, hj] using hi.1;
      simpa [quadCardEquiv, hj] using hi.2]
  · intro h i; have h0 := congr_fun h ⟨2 * i.val, by omega⟩
    have h1 := congr_fun h ⟨2 * i.val + 1, by omega⟩
    have hd : (2 * i.val) / 2 = i.val ∧ (2 * i.val + 1) / 2 = i.val ∧
      (2 * i.val) % 2 = 0 ∧ (2 * i.val + 1) % 2 = 1 := by omega
    simp only [quadCardEquiv, Equiv.coe_fn_mk, Pi.add_apply, Pi.zero_apply, hd.1, hd.2.1, hd.2.2.1,
      hd.2.2.2, ↓reduceIte, one_ne_zero] at h0 h1
    exact Prod.ext h0 h1

/-- Four cards in `Quad128Card` form a quad if and only if they are pairwise distinct and their
encoded vectors in `AG2 7` sum to zero. -/
theorem isQuad128_iff_sum_eq_zero (A B C D : Quad128Card) :
    IsQuad128 A B C D ↔ ({A, B, C, D} : Finset Quad128Card).card = 4 ∧
      quad128CardEquiv A + quad128CardEquiv B + quad128CardEquiv C + quad128CardEquiv D = 0 := by
  unfold IsQuad128; refine and_congr_right fun _ ↦ ?_
  simp_rw [isFullAttrPattern_iff_encodeAttr4_sum_eq_zero, isHalfAttrPattern_iff_sum_eq_zero]
  constructor
  · rintro ⟨hfull, hhalf⟩; ext j; by_cases hj : j.val < 6
    · have hi := Prod.ext_iff.mp (hfull ⟨j.val / 2, by omega⟩)
      by_cases hm : j.val % 2 = 0 <;> [simpa [quad128CardEquiv, hj, quadCardEquiv, hm] using hi.1;
        simpa [quad128CardEquiv, hj, quadCardEquiv, hm] using hi.2]
    · simpa [quad128CardEquiv, hj] using hhalf
  · intro h; refine ⟨fun i ↦ ?_, by simpa [quad128CardEquiv] using congr_fun h ⟨6, by decide⟩⟩
    have h0 := congr_fun h ⟨2 * i.val, by omega⟩; have h1 := congr_fun h ⟨2 * i.val + 1, by omega⟩
    have hd : 2 * i.val < 6 ∧ 2 * i.val + 1 < 6 ∧ (2 * i.val) / 2 = i.val ∧
      (2 * i.val + 1) / 2 = i.val ∧ (2 * i.val) % 2 = 0 ∧ (2 * i.val + 1) % 2 = 1 := by omega
    simp only [quad128CardEquiv, Equiv.coe_fn_mk, Pi.add_apply, Pi.zero_apply, hd.1, hd.2.1,
      ↓reduceDIte, quadCardEquiv, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2, ↓reduceIte,
      one_ne_zero] at h0 h1
    exact Prod.ext h0 h1

/-! ### Affine combinations as odd sums, affine maps, and flat cardinalities -/

/-- Any affine map between `ZMod 2`-modules preserves sums over odd-cardinality finite sets. -/
theorem map_odd_finset_sum {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] (f : V₁ →ᵃ[ZMod 2] V₂) {T : Finset V₁}
    (hodd : Odd T.card) : f (∑ x ∈ T, x) = ∑ x ∈ T, f x := by
  have hw : ∑ _x ∈ T, (1 : ZMod 2) = 1 := by
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one, zmod2_natCast_eq_one_iff_odd]
  have h1 : T.affineCombination (ZMod 2) id (fun _ ↦ (1 : ZMod 2)) = ∑ x ∈ T, x := by
    rw [Finset.affineCombination_eq_linear_combination T id _ hw]; simp
  have h2 : T.affineCombination (ZMod 2) f (fun _ ↦ (1 : ZMod 2)) = ∑ x ∈ T, f x := by
    rw [Finset.affineCombination_eq_linear_combination T f _ hw]; simp
  rw [← h1, ← h2]; exact T.map_affineCombination _ _ hw f

/-- Any affine map between `ZMod 2`-modules preserves sums of odd-length tuples. -/
theorem map_odd_tuple_sum {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] (f : V₁ →ᵃ[ZMod 2] V₂) {k : ℕ}
    (g : Fin (2 * k + 1) → V₁) : f (∑ i, g i) = ∑ i, f (g i) := by
  have hw : ∑ _i : Fin (2 * k + 1), (1 : ZMod 2) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      zmod2_natCast_eq_one_iff_odd]; exact ⟨k, rfl⟩
  have h1 : Finset.univ.affineCombination (ZMod 2) g (fun _ ↦ (1 : ZMod 2)) = ∑ i, g i := by
    rw [Finset.affineCombination_eq_linear_combination _ g _ hw]; simp
  have h2 : Finset.univ.affineCombination (ZMod 2) (f ∘ g) (fun _ ↦ (1 : ZMod 2)) =
      ∑ i, f (g i) := by rw [Finset.affineCombination_eq_linear_combination _ (f ∘ g) _ hw]; simp
  rw [← h1, ← h2]; exact Finset.univ.map_affineCombination g _ hw f

/-- Any affine map between `ZMod 2`-modules is linear on sums over even-cardinality finite sets. -/
theorem map_even_finset_sum_eq_linear_sum {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] (f : V₁ →ᵃ[ZMod 2] V₂) {T : Finset V₁}
    (heven : Even T.card) : ∑ x ∈ T, f x = f.linear (∑ x ∈ T, x) := by
  have hdecomp : ∀ x : V₁, f x = f.linear x + f 0 := fun x ↦ by
    simpa [vadd_eq_add] using f.map_vadd 0 x
  calc ∑ x ∈ T, f x = ∑ x ∈ T, (f.linear x + f 0) := Finset.sum_congr rfl fun x _ ↦ hdecomp x
    _ = f.linear (∑ x ∈ T, x) + T.card • f 0 := by
      rw [Finset.sum_add_distrib, map_sum, Finset.sum_const]
    _ = f.linear (∑ x ∈ T, x) := by
      rcases heven with ⟨k, hk⟩; have htwo : (2 : ℕ) • f 0 = 0 := by rw [two_smul, zmod2_add_self]
      rw [hk, ← two_mul, mul_comm, mul_smul, htwo, smul_zero, add_zero]

/-- An injective affine map between `ZMod 2`-modules preserves and reflects even zero-sum sets. -/
theorem map_even_finset_sum_eq_zero_iff {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] {f : V₁ →ᵃ[ZMod 2] V₂}
    (hf : Function.Injective f) {T : Finset V₁} (heven : Even T.card) :
    ∑ x ∈ T, f x = 0 ↔ ∑ x ∈ T, x = 0 := by
  rw [map_even_finset_sum_eq_linear_sum f heven]
  exact map_eq_zero_iff f.linear (f.linear_injective_iff.mpr hf)

/-- An affine equivalence between `ZMod 2`-modules preserves and reflects even zero-sum sets. -/
theorem affineEquiv_even_finset_sum_eq_zero_iff {V₁ V₂ : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂] (e : V₁ ≃ᵃ[ZMod 2] V₂)
    {T : Finset V₁} (heven : Even T.card) : ∑ x ∈ T, e x = 0 ↔ ∑ x ∈ T, x = 0 :=
  map_even_finset_sum_eq_zero_iff (f := e.toAffineMap) e.injective heven

/-- In `AG2 n`, a point belongs to `affineSpan (ZMod 2) S` if and only if it is the sum of an
odd-cardinality finite subset of `S`. -/
theorem mem_affineSpan_iff_odd_finset_sum {n : ℕ} {S : Set (AG2 n)} {p : AG2 n} :
    p ∈ affineSpan (ZMod 2) S ↔
      ∃ T : Finset (AG2 n), (T : Set (AG2 n)) ⊆ S ∧ Odd T.card ∧ ∑ x ∈ T, x = p := by
  have hS : S = id '' S := (Set.image_id S).symm; constructor
  · intro hp; rw [hS] at hp
    obtain ⟨fs, w, hsub, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_image hp
    refine ⟨{x ∈ fs | w x = 1}, fun x hx ↦ hsub (Finset.mem_filter.mp hx).1,
      (zmod2_sum_eq_one_iff_odd_filter fs w).mp hw, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination fs id w hw]
    calc ∑ x ∈ {x ∈ fs | w x = 1}, x = ∑ x ∈ fs, if w x = 1 then (1 : ZMod 2) • x else 0 := by
          rw [← Finset.sum_filter]; simp
      _ = ∑ x ∈ fs, w x • id x := Finset.sum_congr rfl fun x _ ↦ by
        rcases zmod2_eq_zero_or_one (w x) with h0 | h1 <;> [simp [h0]; simp [h1]]
  · rintro ⟨T, hsub, hodd, rfl⟩
    have hw : ∑ _x ∈ T, (1 : ZMod 2) = 1 := by
      rwa [Finset.sum_const, nsmul_eq_mul, mul_one, zmod2_natCast_eq_one_iff_odd]
    have hcomb : T.affineCombination (ZMod 2) id (fun _ ↦ (1 : ZMod 2)) = ∑ x ∈ T, x := by
      rw [Finset.affineCombination_eq_linear_combination T id _ hw]; simp
    rw [hS, ← hcomb]
    exact affineCombination_mem_affineSpan_image hw (fun x hx hxS ↦ absurd (hsub hx) hxS) id

/-- Specialization of `mem_affineSpan_iff_odd_finset_sum` to `S : Finset (AG2 n)`. -/
theorem mem_affineSpan_finset_iff_odd_finset_sum {n : ℕ} {S : Finset (AG2 n)} {p : AG2 n} :
    p ∈ affineSpan (ZMod 2) (S : Set (AG2 n)) ↔
      ∃ T : Finset (AG2 n), T ⊆ S ∧ Odd T.card ∧ ∑ x ∈ T, x = p := by
  simpa [Finset.coe_subset] using (mem_affineSpan_iff_odd_finset_sum (S := (S : Set (AG2 n))))

/-- In `AG2 n`, a point belongs to `affineSpan (ZMod 2) S` if and only if it is the sum of an
odd-length tuple of elements of `S`. -/
theorem mem_affineSpan_iff_odd_tuple_sum {n : ℕ} {S : Set (AG2 n)} {p : AG2 n} :
    p ∈ affineSpan (ZMod 2) S ↔
      ∃ (k : ℕ) (f : Fin (2 * k + 1) → AG2 n), (∀ i, f i ∈ S) ∧ ∑ i, f i = p := by
  rw [mem_affineSpan_iff_odd_finset_sum]; constructor
  · rintro ⟨T, hsub, ⟨k, hk⟩, rfl⟩
    have e : Fin (2 * k + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hk])).symm
    exact ⟨k, fun i ↦ (e i : AG2 n), fun i ↦ hsub (e i).2,
      (Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans (Finset.sum_coe_sort T id)⟩
  · rintro ⟨k, f, hfS, rfl⟩
    have hw : ∑ _i : Fin (2 * k + 1), (1 : ZMod 2) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        zmod2_natCast_eq_one_iff_odd]; exact ⟨k, rfl⟩
    have hcomb : Finset.univ.affineCombination (ZMod 2) f (fun _ ↦ (1 : ZMod 2)) = ∑ i, f i := by
      rw [Finset.affineCombination_eq_linear_combination _ f _ hw]; simp
    have hrange : Set.range f ⊆ S := by rintro _ ⟨i, rfl⟩; exact hfS i
    exact mem_affineSpan_iff_odd_finset_sum.mp <|
      hcomb ▸ affineSpan_mono (ZMod 2) hrange (affineCombination_mem_affineSpan hw f)

/-- Cardinality (`Nat.card`) of the affine span of a nonempty set in `AG2 n` equals $2^d$. -/
theorem natCard_affineSpan_eq_two_pow {n : ℕ} {S : Set (AG2 n)} (hS : S.Nonempty) :
    Nat.card (affineSpan (ZMod 2) S) =
      2 ^ Module.finrank (ZMod 2) (affineSpan (ZMod 2) S).direction := by
  obtain ⟨p₀, hp₀S⟩ := hS
  have hp₀ : p₀ ∈ affineSpan (ZMod 2) S := mem_affineSpan (ZMod 2) hp₀S
  let D := (affineSpan (ZMod 2) S).direction
  let e : D ≃ affineSpan (ZMod 2) S :=
    { toFun := fun v ↦ ⟨v.1 +ᵥ p₀, AffineSubspace.vadd_mem_of_mem_direction v.2 hp₀⟩
      invFun := fun q ↦ ⟨q.1 -ᵥ p₀, AffineSubspace.vsub_mem_direction q.2 hp₀⟩
      left_inv := fun v ↦ Subtype.ext (vadd_vsub v.1 p₀)
      right_inv := fun q ↦ Subtype.ext (vsub_vadd q.1 p₀) }
  calc Nat.card (affineSpan (ZMod 2) S) = Nat.card D := Nat.card_congr e.symm
    _ = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) D :=
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := D)
    _ = 2 ^ Module.finrank (ZMod 2) D := by rw [Nat.card_zmod]

/-- Decidability of membership in `affineSpan (ZMod 2) (S : Set (AG2 n))`. -/
scoped instance instDecidableMemAffineSpanFinset {n : ℕ} (S : Finset (AG2 n)) (p : AG2 n) :
    Decidable (p ∈ affineSpan (ZMod 2) (S : Set (AG2 n))) :=
  decidable_of_iff (∃ T ∈ S.powerset, Odd T.card ∧ ∑ x ∈ T, x = p)
    (by rw [mem_affineSpan_finset_iff_odd_finset_sum]; simp [Finset.mem_powerset])

/-- Decidability of membership in `(affineSpan (ZMod 2) (S : Set (AG2 n)) : Set (AG2 n))`. -/
scoped instance instDecidableMemCoeAffineSpanFinset {n : ℕ} (S : Finset (AG2 n)) (p : AG2 n) :
    Decidable (p ∈ (affineSpan (ZMod 2) (S : Set (AG2 n)) : Set (AG2 n))) :=
  instDecidableMemAffineSpanFinset S p

/-- Finite-type structure on `(affineSpan (ZMod 2) (S : Set (AG2 n)) : Set (AG2 n))`. -/
scoped instance instFintypeCoeAffineSpanFinset {n : ℕ} (S : Finset (AG2 n)) :
    Fintype (affineSpan (ZMod 2) (S : Set (AG2 n)) : Set (AG2 n)) :=
  Subtype.fintype fun p ↦ p ∈ (affineSpan (ZMod 2) (S : Set (AG2 n)) : Set (AG2 n))

/-- Finite-set cardinality of the affine span of a nonempty `S : Finset (AG2 n)` equals $2^d$. -/
theorem card_toFinset_affineSpan_eq_two_pow {n : ℕ} {S : Finset (AG2 n)} (hS : S.Nonempty) :
    ((affineSpan (ZMod 2) (S : Set (AG2 n)) : Set (AG2 n)).toFinset).card =
      2 ^ Module.finrank (ZMod 2) (affineSpan (ZMod 2) (S : Set (AG2 n))).direction := by
  rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
  exact natCard_affineSpan_eq_two_pow (by simpa using hS)

/-! ### Affine equivalence and affine dependence relations -/

private theorem image_symm_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (S : Finset α) : (S.image e).image e.symm = S := by
  ext x; simp only [Finset.mem_image]; refine ⟨?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, by simp⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz

/-- Two finite point sets in `AG2 n` are affinely equivalent if there exists an ambient affine
automorphism of `AG2 n` carrying one set onto the other. -/
def AffinelyEquivalent {n : ℕ} (S₁ S₂ : Finset (AG2 n)) : Prop :=
  ∃ e : AG2 n ≃ᵃ[ZMod 2] AG2 n, S₁.image e = S₂
theorem affinelyEquivalent_def {n : ℕ} (S₁ S₂ : Finset (AG2 n)) :
    AffinelyEquivalent S₁ S₂ = ∃ e : AG2 n ≃ᵃ[ZMod 2] AG2 n, S₁.image e = S₂ := by
  unfold AffinelyEquivalent; rfl
@[refl] theorem AffinelyEquivalent.refl {n : ℕ} (S : Finset (AG2 n)) : AffinelyEquivalent S S :=
  ⟨AffineEquiv.refl (ZMod 2) (AG2 n), by simp⟩

theorem AffinelyEquivalent.symm {n : ℕ} {S₁ S₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent S₁ S₂) : AffinelyEquivalent S₂ S₁ := by
  obtain ⟨e, rfl⟩ := h; exact ⟨e.symm, image_symm_image e.toEquiv S₁⟩

theorem AffinelyEquivalent.trans {n : ℕ} {S₁ S₂ S₃ : Finset (AG2 n)}
    (h₁₂ : AffinelyEquivalent S₁ S₂) (h₂₃ : AffinelyEquivalent S₂ S₃) :
    AffinelyEquivalent S₁ S₃ := by
  obtain ⟨e₁, rfl⟩ := h₁₂; obtain ⟨e₂, rfl⟩ := h₂₃
  exact ⟨e₁.trans e₂, by rw [Finset.image_image]; rfl⟩

/-- Setoid of finite point sets in `AG2 n` modulo affine equivalence. -/
def affinelyEquivalentSetoid (n : ℕ) : Setoid (Finset (AG2 n)) where
  r := AffinelyEquivalent
  iseqv := ⟨AffinelyEquivalent.refl, AffinelyEquivalent.symm, AffinelyEquivalent.trans⟩

theorem AffinelyEquivalent.card_eq {n : ℕ} {S₁ S₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent S₁ S₂) : S₁.card = S₂.card := by
  obtain ⟨e, rfl⟩ := h; exact (Finset.card_image_of_injective S₁ e.injective).symm
theorem AffinelyEquivalent.nonempty_iff {n : ℕ} {S₁ S₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent S₁ S₂) : S₁.Nonempty ↔ S₂.Nonempty := by obtain ⟨e, rfl⟩ := h; simp

/-- Intrinsic characterization of `AffinelyEquivalent` via affine isomorphism of affine spans. -/
theorem affinelyEquivalent_iff_exists_affineSpan_equiv {n : ℕ} {S₁ S₂ : Finset (AG2 n)}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    have _ : Nonempty (affineSpan (ZMod 2) (S₁ : Set (AG2 n))) :=
      ⟨⟨h₁.choose, mem_affineSpan (ZMod 2) h₁.choose_spec⟩⟩
    have _ : Nonempty (affineSpan (ZMod 2) (S₂ : Set (AG2 n))) :=
      ⟨⟨h₂.choose, mem_affineSpan (ZMod 2) h₂.choose_spec⟩⟩
    AffinelyEquivalent S₁ S₂ ↔
      ∃ e : affineSpan (ZMod 2) (S₁ : Set (AG2 n)) ≃ᵃ[ZMod 2]
          affineSpan (ZMod 2) (S₂ : Set (AG2 n)),
        Subtype.val '' (e '' {x | (x : AG2 n) ∈ S₁}) = (S₂ : Set (AG2 n)) := by
  extract_lets; let E₁ := affineSpan (ZMod 2) (S₁ : Set (AG2 n))
  let E₂ := affineSpan (ZMod 2) (S₂ : Set (AG2 n)); let p₁ : AG2 n := h₁.choose
  have hp₁ : p₁ ∈ E₁ := mem_affineSpan (ZMod 2) h₁.choose_spec; constructor
  · rintro ⟨g, hg⟩; have hmap : E₁.map g.toAffineMap = E₂ := by
      change (affineSpan (ZMod 2) (S₁ : Set (AG2 n))).map g.toAffineMap = E₂
      rw [AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, ← Finset.coe_image, hg]
    have hbij : Function.Bijective (g.toAffineMap.restrict (le_of_eq hmap)) :=
      ⟨AffineMap.restrict.injective g.injective (le_of_eq hmap),
        AffineMap.restrict.surjective g.toAffineMap hmap⟩
    refine ⟨AffineEquiv.ofBijective hbij, ?_⟩
    have hcoe : (S₂ : Set (AG2 n)) = g '' (S₁ : Set (AG2 n)) := by rw [← hg, Finset.coe_image]
    ext y; conv_rhs => rw [hcoe]
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun ⟨_, ⟨x, hxS, hxe⟩, hy⟩ ↦ ⟨x.1, hxS, (congr_arg Subtype.val hxe).trans hy⟩,
      fun ⟨x, hxS, hy⟩ ↦ ⟨AffineEquiv.ofBijective hbij ⟨x, mem_affineSpan (ZMod 2) hxS⟩,
        ⟨⟨x, mem_affineSpan (ZMod 2) hxS⟩, hxS, rfl⟩, hy⟩⟩
  · rintro ⟨e, himg⟩; obtain ⟨A, hA⟩ := Submodule.exists_linearEquiv_restrict_eq e.linear
    let g : AG2 n ≃ᵃ[ZMod 2] AG2 n := AffineEquiv.ofLinearEquiv A p₁ (e ⟨p₁, hp₁⟩).1
    have hg_eq : ∀ x : E₁, g x.1 = (e x).1 := fun x ↦ by
      have hv : x.1 -ᵥ p₁ ∈ E₁.direction := AffineSubspace.vsub_mem_direction x.2 hp₁
      have hdecomp : x = (⟨x.1 -ᵥ p₁, hv⟩ : E₁.direction) +ᵥ (⟨p₁, hp₁⟩ : E₁) := by ext; simp
      have hev : (e x).1 = (e.linear ⟨x.1 -ᵥ p₁, hv⟩).1 +ᵥ (e ⟨p₁, hp₁⟩).1 := by
        nth_rw 1 [hdecomp]; rw [e.map_vadd]; rfl
      rw [hev]; simp only [g, AffineEquiv.ofLinearEquiv_apply, ← hA ⟨x.1 -ᵥ p₁, hv⟩]
    refine ⟨g, Finset.coe_injective ?_⟩; rw [Finset.coe_image, ← himg]; ext y
    simp only [Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hxS, hy⟩ ↦ ⟨e ⟨x, mem_affineSpan (ZMod 2) hxS⟩,
        ⟨⟨x, mem_affineSpan (ZMod 2) hxS⟩, hxS, rfl⟩, hy ▸ (hg_eq _).symm⟩,
      fun ⟨_, ⟨x, hxS, hxe⟩, hy⟩ ↦ ⟨x.1, hxS, (hg_eq x).trans (hxe ▸ hy)⟩⟩

/-- An affine dependence relation in `S : Finset (AG2 n)` is a nonempty even-cardinality subset
`R ⊆ S` whose elements sum to zero. -/
def IsAffineDepRel {n : ℕ} (R S : Finset (AG2 n)) : Prop :=
  R ⊆ S ∧ R.Nonempty ∧ Even R.card ∧ ∑ x ∈ R, x = 0
theorem isAffineDepRel_def {n : ℕ} (R S : Finset (AG2 n)) :
    IsAffineDepRel R S = (R ⊆ S ∧ R.Nonempty ∧ Even R.card ∧ ∑ x ∈ R, x = 0) := by
  unfold IsAffineDepRel; rfl
instance instDecidableIsAffineDepRel {n : ℕ} (R S : Finset (AG2 n)) :
    Decidable (IsAffineDepRel R S) :=
  decidable_of_iff (R ⊆ S ∧ R.Nonempty ∧ Even R.card ∧ ∑ x ∈ R, x = 0) (by rw [isAffineDepRel_def])

/-- `IsAffineDepRel R S` holds iff `R ⊆ S` and some `x ∈ R` is the odd sum of `R.erase x`. -/
theorem isAffineDepRel_iff_exists_eq_odd_sum {n : ℕ} {R S : Finset (AG2 n)} :
    IsAffineDepRel R S ↔ R ⊆ S ∧ ∃ x ∈ R, Odd (R.erase x).card ∧ ∑ y ∈ R.erase x, y = x := by
  unfold IsAffineDepRel; constructor
  · rintro ⟨hRS, ⟨x, hx⟩, ⟨k, hk⟩, hsum⟩; have hcard := Finset.card_erase_add_one hx
    have hsplit : x + ∑ y ∈ R.erase x, y = 0 := (Finset.add_sum_erase R id hx).trans hsum
    refine ⟨hRS, x, hx, ⟨k - 1, by omega⟩, ?_⟩
    rw [← zero_add (∑ y ∈ R.erase x, y), ← add_self_eq_zero x, add_assoc, hsplit, add_zero]
  · rintro ⟨hRS, x, hx, ⟨k, hk⟩, hsum⟩; have hcard := Finset.card_erase_add_one hx
    exact ⟨hRS, ⟨x, hx⟩, ⟨k + 1, by omega⟩,
      by rw [← Finset.add_sum_erase R (fun y ↦ y) hx, hsum, add_self_eq_zero]⟩

/-- Every affine dependence relation in `AG2 n` has cardinality at least $4$. -/
theorem IsAffineDepRel.four_le_card {n : ℕ} {R S : Finset (AG2 n)}
    (h : IsAffineDepRel R S) : 4 ≤ R.card := by
  rcases h with ⟨_, ⟨x, hx⟩, ⟨k, hk⟩, hsum⟩; by_contra hlt
  have hk1 : R.card = 2 := by have := Finset.card_pos.mpr ⟨x, hx⟩; omega
  rcases Finset.card_eq_two.mp hk1 with ⟨a, b, hab, rfl⟩; rw [Finset.sum_pair hab] at hsum
  exact hab (by rw [← add_zero a, ← hsum, ← add_assoc, add_self_eq_zero, zero_add])

/-- Image of an affine dependence relation under an affine equivalence is an affine dependence
relation. -/
theorem IsAffineDepRel.image_affineEquiv {n : ℕ} {R S : Finset (AG2 n)}
    (h : IsAffineDepRel R S) (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) :
    IsAffineDepRel (R.image e) (S.image e) := by
  rcases h with ⟨hRS, hne, heven, hsum⟩
  refine ⟨Finset.image_subset_image hRS, hne.image e,
    by rwa [Finset.card_image_of_injective R e.injective], ?_⟩
  rw [Finset.sum_image fun _ _ _ _ hxy ↦ e.injective hxy]
  exact (affineEquiv_even_finset_sum_eq_zero_iff e heven).mpr hsum

/-- Bijection between affine dependence relations of `S₁` and `S₂` induced by an affine
equivalence mapping `S₁` onto `S₂`. -/
def affineDepRelEquiv {n : ℕ} {S₁ S₂ : Finset (AG2 n)} (e : AG2 n ≃ᵃ[ZMod 2] AG2 n)
    (he : S₁.image e = S₂) :
    {R : Finset (AG2 n) // IsAffineDepRel R S₁} ≃
      {R : Finset (AG2 n) // IsAffineDepRel R S₂} where
  toFun R := ⟨R.1.image e, he ▸ R.2.image_affineEquiv e⟩
  invFun R :=
    ⟨R.1.image e.symm, (he ▸ image_symm_image e.toEquiv S₁) ▸ R.2.image_affineEquiv e.symm⟩
  left_inv R := Subtype.ext (image_symm_image e.toEquiv R.1)
  right_inv R := Subtype.ext (image_symm_image e.symm.toEquiv R.1)
@[simp, grind =] theorem affineDepRelEquiv_apply_coe {n : ℕ} {S₁ S₂ : Finset (AG2 n)}
    (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) (he : S₁.image e = S₂)
    (R : {R : Finset (AG2 n) // IsAffineDepRel R S₁}) :
    (affineDepRelEquiv e he R : Finset (AG2 n)) = R.1.image e := by unfold affineDepRelEquiv; rfl

/-- Subset of elements of `S` belonging to at least one affine dependence relation of `S`. -/
noncomputable def activeInDepRel {n : ℕ} (S : Finset (AG2 n)) : Finset (AG2 n) := by
  classical exact S.filter fun x ↦ ∃ R, IsAffineDepRel R S ∧ x ∈ R
@[simp, grind =] theorem mem_activeInDepRel {n : ℕ} {S : Finset (AG2 n)} {x : AG2 n} :
    x ∈ activeInDepRel S ↔ x ∈ S ∧ ∃ R, IsAffineDepRel R S ∧ x ∈ R := by
  classical unfold activeInDepRel; simp

/-- Affine equivalence preserves the number of elements participating in affine dependence
relations. -/
theorem card_activeInDepRel_eq_of_affinelyEquivalent {n : ℕ} {S₁ S₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent S₁ S₂) : (activeInDepRel S₁).card = (activeInDepRel S₂).card := by
  obtain ⟨e, rfl⟩ := h; have himg : (activeInDepRel S₁).image e = activeInDepRel (S₁.image e) := by
    ext y; simp only [Finset.mem_image, mem_activeInDepRel]; constructor
    · rintro ⟨x, ⟨hxS, R, hR, hxR⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, R.image e, hR.image_affineEquiv e, Finset.mem_image_of_mem e hxR⟩
    · rintro ⟨⟨x, hxS, rfl⟩, R', hR', hexR'⟩
      exact ⟨x, ⟨hxS, R'.image e.symm, (image_symm_image e.toEquiv S₁) ▸
        hR'.image_affineEquiv e.symm, by simpa using Finset.mem_image_of_mem e.symm hexR'⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ e.injective]

/-! ### Affine dimension, set bases, and unique odd basis support -/

/-- The affine dimension of `S : Finset (AG2 n)` is the `finrank` of `(affineSpan S).direction`. -/
noncomputable def affineDim {n : ℕ} (S : Finset (AG2 n)) : ℕ :=
  Module.finrank (ZMod 2) (affineSpan (ZMod 2) (S : Set (AG2 n))).direction
theorem affineDim_def {n : ℕ} (S : Finset (AG2 n)) :
    affineDim S = Module.finrank (ZMod 2) (affineSpan (ZMod 2) (S : Set (AG2 n))).direction := by
  unfold affineDim; rfl

/-- Guarded affine-dimension predicate (`S` is nonempty and `affineDim S = m`). -/
def HasAffineDim {n : ℕ} (S : Finset (AG2 n)) (m : ℕ) : Prop := S.Nonempty ∧ affineDim S = m
theorem hasAffineDim_def {n : ℕ} (S : Finset (AG2 n)) (m : ℕ) :
    HasAffineDim S m = (S.Nonempty ∧ affineDim S = m) := by unfold HasAffineDim; rfl
@[simp, grind =] theorem hasAffineDim_iff {n : ℕ} {S : Finset (AG2 n)} {m : ℕ} :
    HasAffineDim S m ↔ S.Nonempty ∧ affineDim S = m := Iff.rfl

/-- The affine dimension of any subset of `AG2 n` is at most $n$. -/
theorem affineDim_le_ambient {n : ℕ} (S : Finset (AG2 n)) : affineDim S ≤ n := by
  unfold affineDim; exact (Submodule.finrank_le _).trans_eq (by simp)

/-- Monotonicity of `affineDim` under inclusion of finite subsets. -/
theorem affineDim_mono {n : ℕ} {S₁ S₂ : Finset (AG2 n)} (h : S₁ ⊆ S₂) :
    affineDim S₁ ≤ affineDim S₂ :=
  Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono (ZMod 2) h))

/-- Affine equivalence preserves `affineDim`. -/
theorem AffinelyEquivalent.affineDim_eq {n : ℕ} {S₁ S₂ : Finset (AG2 n)}
    (h : AffinelyEquivalent S₁ S₂) : affineDim S₁ = affineDim S₂ := by
  obtain ⟨e, rfl⟩ := h; unfold affineDim
  have hmap : (affineSpan (ZMod 2) (S₁ : Set (AG2 n))).map e.toAffineMap =
      affineSpan (ZMod 2) ((S₁.image e : Finset (AG2 n)) : Set (AG2 n)) := by
    rw [AffineSubspace.map_span, AffineEquiv.coe_toAffineMap, Finset.coe_image]
  rw [← hmap, AffineSubspace.map_direction, AffineEquiv.linear_toAffineMap]
  exact (LinearEquiv.finrank_map_eq e.linear _).symm

/-- Affine equivalence preserves `HasAffineDim`. -/
theorem AffinelyEquivalent.hasAffineDim_iff {n : ℕ} {S₁ S₂ : Finset (AG2 n)} {m : ℕ}
    (h : AffinelyEquivalent S₁ S₂) : HasAffineDim S₁ m ↔ HasAffineDim S₂ m := by
  unfold HasAffineDim; rw [h.nonempty_iff, h.affineDim_eq]

/-- `B` is a set basis for `S` if `B ⊆ S` is nonempty, affinely independent, and spans `aff(S)`. -/
def IsSetBasis {n : ℕ} (B S : Finset (AG2 n)) : Prop :=
  B ⊆ S ∧ B.Nonempty ∧ AffineIndependent (ZMod 2) ((↑) : B → AG2 n) ∧
    affineSpan (ZMod 2) (B : Set (AG2 n)) = affineSpan (ZMod 2) (S : Set (AG2 n))
theorem isSetBasis_def {n : ℕ} (B S : Finset (AG2 n)) :
    IsSetBasis B S = (B ⊆ S ∧ B.Nonempty ∧ AffineIndependent (ZMod 2) ((↑) : B → AG2 n) ∧
      affineSpan (ZMod 2) (B : Set (AG2 n)) = affineSpan (ZMod 2) (S : Set (AG2 n))) := by
  unfold IsSetBasis; rfl

/-- Every nonempty finite subset `S : Finset (AG2 n)` possesses a set basis `B`. -/
theorem exists_isSetBasis {n : ℕ} {S : Finset (AG2 n)} (hS : S.Nonempty) :
    ∃ B : Finset (AG2 n), IsSetBasis B S := by
  obtain ⟨t, htS, hspan, hind⟩ := exists_affineIndependent (ZMod 2) (AG2 n) (S : Set (AG2 n))
  have htfin : t.Finite := S.finite_toSet.subset htS; let B : Finset (AG2 n) := htfin.toFinset
  have hcoe : (B : Set (AG2 n)) = t := htfin.coe_toFinset
  have hne : B.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [← hcoe, hempty, Finset.coe_empty, AffineSubspace.span_empty] at hspan
    obtain ⟨p, hp⟩ := hS
    have hpbot : p ∈ (⊥ : AffineSubspace (ZMod 2) (AG2 n)) := hspan.symm ▸ mem_affineSpan _ hp
    simp [AffineSubspace.notMem_bot] at hpbot
  refine ⟨B, Finset.coe_subset.mp (hcoe.trans_subset htS), hne, ?_, by rw [hcoe, hspan]⟩
  rw [affineIndependent_subtype_iff] at hind ⊢; rwa [hcoe]

/-- Every set basis `B` of `S` has cardinality `affineDim S + 1`. -/
theorem IsSetBasis.card_eq_affineDim_add_one {n : ℕ} {B S : Finset (AG2 n)}
    (hB : IsSetBasis B S) : B.card = affineDim S + 1 := by
  rcases hB with ⟨_, hne, hind, hspan⟩; have _ : Nonempty B := hne.to_subtype; unfold affineDim
  have hfin := hind.finrank_vectorSpan_add_one; rw [Fintype.card_coe] at hfin
  have hvs : vectorSpan (ZMod 2) (Set.range ((↑) : B → AG2 n)) =
      (affineSpan (ZMod 2) (S : Set (AG2 n))).direction := by
    rw [Subtype.range_coe, ← direction_affineSpan, hspan]
  have hrk := (LinearEquiv.ofEq _ _ hvs).finrank_eq; omega

/-- If `HasAffineDim S m` and `IsSetBasis B S`, then `B.card = m + 1`. -/
theorem IsSetBasis.card_eq_dim_add_one {n m : ℕ} {B S : Finset (AG2 n)}
    (hS : HasAffineDim S m) (hB : IsSetBasis B S) : B.card = m + 1 := by
  rw [hB.card_eq_affineDim_add_one, hS.2]

/-- If `IsSetBasis B S`, then `HasAffineDim S (B.card - 1)`. -/
theorem IsSetBasis.hasAffineDim_card_sub_one {n : ℕ} {B S : Finset (AG2 n)}
    (hB : IsSetBasis B S) : HasAffineDim S (B.card - 1) := by
  have hc := hB.card_eq_affineDim_add_one; exact ⟨hB.2.1.mono hB.1, by omega⟩

/-- Finite-dimensional criterion for `IsSetBasis` from spanning and cardinality. -/
theorem isSetBasis_of_span_eq_of_card_eq {n : ℕ} {B S : Finset (AG2 n)}
    (hBS : B ⊆ S) (hne : B.Nonempty)
    (hspan : affineSpan (ZMod 2) (B : Set (AG2 n)) = affineSpan (ZMod 2) (S : Set (AG2 n)))
    (hcard : B.card = affineDim S + 1) : IsSetBasis B S := by
  refine ⟨hBS, hne, (affineIndependent_iff_finrank_vectorSpan_eq (ZMod 2) ((↑) : B → AG2 n)
    (by rw [Fintype.card_coe, hcard])).mpr ?_, hspan⟩
  have hvs : vectorSpan (ZMod 2) (Set.range ((↑) : B → AG2 n)) =
      (affineSpan (ZMod 2) (S : Set (AG2 n))).direction := by
    rw [Subtype.range_coe, ← direction_affineSpan, hspan]
  exact (LinearEquiv.ofEq _ _ hvs).finrank_eq

/-- Image of a set basis under an ambient affine equivalence is a set basis of the image set. -/
theorem IsSetBasis.image_affineEquiv {n : ℕ} {B S : Finset (AG2 n)}
    (hB : IsSetBasis B S) (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) :
    IsSetBasis (B.image e) (S.image e) := by
  have hspan : affineSpan (ZMod 2) ((B.image e : Finset (AG2 n)) : Set (AG2 n)) =
      affineSpan (ZMod 2) ((S.image e : Finset (AG2 n)) : Set (AG2 n)) := by
    rw [Finset.coe_image, Finset.coe_image, ← AffineEquiv.coe_toAffineMap,
      ← AffineSubspace.map_span, ← AffineSubspace.map_span, hB.2.2.2]
  exact isSetBasis_of_span_eq_of_card_eq (Finset.image_subset_image hB.1) (hB.2.1.image e) hspan
    (by rw [Finset.card_image_of_injective B e.injective, hB.card_eq_affineDim_add_one,
      AffinelyEquivalent.affineDim_eq ⟨e, rfl⟩])

/-- In `AG2 n`, no nonempty even-cardinality subset of an affinely independent set `B` sums to
zero. -/
theorem even_subset_sum_ne_zero_of_affineIndependent {n : ℕ} {B T : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n)) (hTB : T ⊆ B)
    (hne : T.Nonempty) (heven : Even T.card) (hsum : ∑ b ∈ T, b = 0) : False := by
  let w : B → ZMod 2 := fun b ↦ if (b : AG2 n) ∈ T then 1 else 0
  have himg : ({b ∈ (Finset.univ : Finset B) | w b = 1}).image Subtype.val = T := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, w]
    refine ⟨?_, fun hxT ↦ ⟨⟨x, hTB hxT⟩, by simp [hxT], rfl⟩⟩
    rintro ⟨b, hb, rfl⟩; by_contra hxT; simp [hxT] at hb
  have hw0 : ∑ b : B, w b = 0 := by
    rwa [zmod2_sum_eq_zero_iff_even_filter,
      ← Finset.card_image_of_injective _ Subtype.coe_injective, himg]
  have hwvsub : (Finset.univ : Finset B).weightedVSub ((↑) : B → AG2 n) w = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination (Finset.univ : Finset B) hw0]
    calc ∑ b : B, w b • (b : AG2 n) = ∑ b ∈ {b ∈ Finset.univ | w b = 1}, (b : AG2 n) := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : (b : AG2 n) ∈ T <;> simp [w, hb]
      _ = 0 := by rw [← hsum, ← himg, Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
  obtain ⟨x, hxT⟩ := hne; have hx0 : w ⟨x, hTB hxT⟩ = 0 :=
    (affineIndependent_iff_of_fintype (ZMod 2) ((↑) : B → AG2 n)).mp hind w hw0 hwvsub ⟨x, hTB hxT⟩
  simp [w, hxT] at hx0

private theorem sum_symmDiff_eq_add {n : ℕ} (A B : Finset (AG2 n)) :
    ∑ x ∈ A ∆ B, x = (∑ x ∈ A, x) + ∑ x ∈ B, x := by
  have hsA : ∑ x ∈ A, x = (∑ x ∈ A \ B, x) + ∑ x ∈ A ∩ B, x := by
    conv_lhs => rw [← Finset.sdiff_union_inter A B]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter A B)
  have hsB : ∑ x ∈ B, x = (∑ x ∈ B \ A, x) + ∑ x ∈ A ∩ B, x := by
    conv_lhs => rw [← Finset.sdiff_union_inter B A, Finset.inter_comm]
    exact Finset.sum_union (Finset.inter_comm B A ▸ Finset.disjoint_sdiff_inter B A)
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff, hsA, hsB]
  calc (∑ x ∈ A \ B, x) + ∑ x ∈ B \ A, x =
      (∑ x ∈ A \ B, x) + ∑ x ∈ B \ A, x + ((∑ x ∈ A ∩ B, x) + ∑ x ∈ A ∩ B, x) := by
        rw [add_self_eq_zero, add_zero]
    _ = ((∑ x ∈ A \ B, x) + ∑ x ∈ A ∩ B, x) + ((∑ x ∈ B \ A, x) + ∑ x ∈ A ∩ B, x) := by abel
private theorem card_symmDiff_add_two_mul_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hcA := Finset.card_sdiff_add_card_inter A B
  have hcB := Finset.inter_comm B A ▸ Finset.card_sdiff_add_card_inter B A
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
private theorem even_card_symmDiff {α : Type*} [DecidableEq α] {A B : Finset α}
    (hpar : Even A.card ↔ Even B.card) : Even (A ∆ B).card := by
  have := card_symmDiff_add_two_mul_inter A B
  rcases Nat.even_add.mpr hpar with ⟨k, hk⟩; exact ⟨k - (A ∩ B).card, by omega⟩

/-- Every `x ∈ affineSpan (ZMod 2) B` for affinely independent `B` is the sum of a unique
odd-cardinality subset `T ⊆ B`. -/
theorem existsUnique_odd_subset_sum_eq {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n))
    {x : AG2 n} (hx : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n))) :
    ∃! T : Finset (AG2 n), T ⊆ B ∧ Odd T.card ∧ ∑ b ∈ T, b = x := by
  obtain ⟨T, hTB, hTodd, hTsum⟩ := mem_affineSpan_finset_iff_odd_finset_sum.mp hx
  refine ⟨T, ⟨hTB, hTodd, hTsum⟩, fun T' ⟨hT'B, hT'odd, hT'sum⟩ ↦ ?_⟩
  by_contra hne; exact even_subset_sum_ne_zero_of_affineIndependent hind
    (Finset.symmDiff_subset_union.trans (Finset.union_subset hT'B hTB))
    (Finset.symmDiff_nonempty.mpr hne)
    (even_card_symmDiff (iff_of_false (Nat.not_even_iff_odd.mpr hT'odd)
      (Nat.not_even_iff_odd.mpr hTodd)))
    (by rw [sum_symmDiff_eq_add, hT'sum, hTsum, add_self_eq_zero])

/-- Unique odd-cardinality subset `B_x ⊆ B` summing to `x` (`∅` if no unique such subset exists). -/
noncomputable def basisSupport {n : ℕ} (B : Finset (AG2 n)) (x : AG2 n) : Finset (AG2 n) := by
  classical
  exact if h : ∃! T : Finset (AG2 n), T ⊆ B ∧ Odd T.card ∧ ∑ b ∈ T, b = x then h.choose else ∅

private theorem basisSupport_spec {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n))
    {x : AG2 n} (hx : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n))) :
    basisSupport B x ⊆ B ∧ Odd (basisSupport B x).card ∧ ∑ b ∈ basisSupport B x, b = x := by
  classical have hex := existsUnique_odd_subset_sum_eq hind hx
  unfold basisSupport; rw [dite_eq_left hex]; exact hex.choose_spec.1

theorem basisSupport_subset {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n))
    {x : AG2 n} (hx : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n))) : basisSupport B x ⊆ B :=
  (basisSupport_spec hind hx).1

theorem odd_card_basisSupport {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n))
    {x : AG2 n} (hx : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n))) : Odd (basisSupport B x).card :=
  (basisSupport_spec hind hx).2.1

theorem sum_basisSupport {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n))
    {x : AG2 n} (hx : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n))) : ∑ b ∈ basisSupport B x, b = x :=
  (basisSupport_spec hind hx).2.2

/-- Characterization of `basisSupport B x` by uniqueness of the odd subset of `B` summing to `x`. -/
theorem basisSupport_eq_iff {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n))
    {x : AG2 n} (hx : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n))) (T : Finset (AG2 n)) :
    basisSupport B x = T ↔ T ⊆ B ∧ Odd T.card ∧ ∑ b ∈ T, b = x := by
  classical have hex := existsUnique_odd_subset_sum_eq hind hx
  refine ⟨fun h ↦ h ▸ basisSupport_spec hind hx, fun hT ↦ ?_⟩
  unfold basisSupport; rw [dite_eq_left hex]; exact (hex.choose_spec.2 T hT).symm

@[simp, grind =] theorem basisSupport_mem_self {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n)) {b : AG2 n} (hb : b ∈ B) :
    basisSupport B b = {b} :=
  (basisSupport_eq_iff hind (mem_affineSpan (ZMod 2) hb) {b}).mpr
    ⟨Finset.singleton_subset_iff.mpr hb, ⟨0, by simp⟩, by simp⟩

/-- Covariance of `basisSupport` under ambient affine equivalences. -/
theorem basisSupport_image_affineEquiv {n : ℕ} {B : Finset (AG2 n)}
    (hind : AffineIndependent (ZMod 2) ((↑) : B → AG2 n)) {x : AG2 n}
    (hx : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n))) (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) :
    basisSupport (B.image e) (e x) = (basisSupport B x).image e := by
  have hBne : B.Nonempty :=
    let ⟨T, hTB, ⟨_, hk⟩, _⟩ := mem_affineSpan_finset_iff_odd_finset_sum.mp hx
    (Finset.card_pos.mp (by omega)).mono hTB
  have hind' := (IsSetBasis.image_affineEquiv ⟨Finset.Subset.rfl, hBne, hind, rfl⟩ e).2.2.1
  have hx' : e x ∈ affineSpan (ZMod 2) ((B.image e : Finset (AG2 n)) : Set (AG2 n)) := by
    rw [Finset.coe_image, ← AffineEquiv.coe_toAffineMap, ← AffineSubspace.map_span]
    exact AffineSubspace.mem_map.mpr ⟨x, hx, rfl⟩
  have hspec := basisSupport_spec hind hx; rw [basisSupport_eq_iff hind' hx']
  refine ⟨Finset.image_subset_image hspec.1,
    by rw [Finset.card_image_of_injective _ e.injective]; exact hspec.2.1, ?_⟩
  rw [Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
  simpa [hspec.2.2] using (map_odd_finset_sum e.toAffineMap hspec.2.1).symm

/-- Symmetric difference $\bigtriangleup_{x \in D_0} B_x$ of basis supports over `D₀`. -/
noncomputable def depSymmDiff {n : ℕ} (B D₀ : Finset (AG2 n)) : Finset (AG2 n) :=
  D₀.fold symmDiff ∅ (basisSupport B)

theorem depSymmDiff_def {n : ℕ} (B D₀ : Finset (AG2 n)) :
    depSymmDiff B D₀ = D₀.fold symmDiff ∅ (basisSupport B) := by unfold depSymmDiff; rfl

@[simp, grind =] theorem depSymmDiff_empty {n : ℕ} (B : Finset (AG2 n)) : depSymmDiff B ∅ = ∅ := by
  unfold depSymmDiff; simp

theorem depSymmDiff_insert {n : ℕ} (B : Finset (AG2 n)) {x : AG2 n} {D₀ : Finset (AG2 n)}
    (hx : x ∉ D₀) : depSymmDiff B (insert x D₀) = basisSupport B x ∆ depSymmDiff B D₀ :=
  Finset.fold_insert hx

@[simp, grind =] theorem depSymmDiff_singleton {n : ℕ} (B : Finset (AG2 n)) (x : AG2 n) :
    depSymmDiff B {x} = basisSupport B x := by unfold depSymmDiff; simp

theorem depSymmDiff_subset {n : ℕ} {B S D₀ : Finset (AG2 n)}
    (hB : IsSetBasis B S) (hD₀ : D₀ ⊆ S) : depSymmDiff B D₀ ⊆ B := by
  induction D₀ using Finset.induction_on with
  | empty => simp
  | insert x D' hx ih =>
    rw [Finset.insert_subset_iff] at hD₀; rw [depSymmDiff_insert B hx]
    exact Finset.symmDiff_subset_union.trans (Finset.union_subset
      (basisSupport_subset (x := x) hB.2.2.1 (hB.2.2.2 ▸ mem_affineSpan _ hD₀.1)) (ih hD₀.2))

/-- For `IsSetBasis B S` and `D₀ ⊆ S`, `∑ b ∈ depSymmDiff B D₀, b = ∑ x ∈ D₀, x`. -/
theorem sum_depSymmDiff {n : ℕ} {B S D₀ : Finset (AG2 n)}
    (hB : IsSetBasis B S) (hD₀ : D₀ ⊆ S) : ∑ b ∈ depSymmDiff B D₀, b = ∑ x ∈ D₀, x := by
  induction D₀ using Finset.induction_on with
  | empty => simp
  | insert x D' hx ih =>
    rcases Finset.insert_subset_iff.mp hD₀ with ⟨hxS, hD'S⟩
    rw [depSymmDiff_insert B hx, sum_symmDiff_eq_add, Finset.sum_insert hx, ih hD'S,
      sum_basisSupport (x := x) hB.2.2.1 (hB.2.2.2 ▸ mem_affineSpan _ hxS)]

/-- For `IsSetBasis B S` and `D₀ ⊆ S`, `(depSymmDiff B D₀).card + D₀.card` is even. -/
theorem even_card_depSymmDiff_add_card {n : ℕ} {B S D₀ : Finset (AG2 n)}
    (hB : IsSetBasis B S) (hD₀ : D₀ ⊆ S) : Even ((depSymmDiff B D₀).card + D₀.card) := by
  induction D₀ using Finset.induction_on with
  | empty => simp
  | insert x D' hx ih =>
    rcases Finset.insert_subset_iff.mp hD₀ with ⟨hxS, hD'S⟩
    rcases odd_card_basisSupport (x := x) hB.2.2.1 (hB.2.2.2 ▸ mem_affineSpan _ hxS) with ⟨k, hk⟩
    rcases ih hD'S with ⟨k₂, hk₂⟩
    have := card_symmDiff_add_two_mul_inter (basisSupport B x) (depSymmDiff B D')
    rw [depSymmDiff_insert B hx, Finset.card_insert_of_notMem hx, Nat.even_iff]; omega

theorem disjoint_depSymmDiff_of_subset_sdiff {n : ℕ} {B S D₀ : Finset (AG2 n)}
    (hB : IsSetBasis B S) (hD₀ : D₀ ⊆ S \ B) : Disjoint (depSymmDiff B D₀) D₀ := by
  have hsubB := depSymmDiff_subset hB (hD₀.trans Finset.sdiff_subset)
  exact Finset.disjoint_left.mpr fun _ hz₁ hz₂ ↦ (Finset.mem_sdiff.mp (hD₀ hz₂)).2 (hsubB hz₁)

/-- Master characterization of affine dependence relations relative to a set basis `B` of `S`. -/
theorem isAffineDepRel_iff_exists_depSymmDiff {n : ℕ} {B S R : Finset (AG2 n)}
    (hB : IsSetBasis B S) :
    IsAffineDepRel R S ↔ ∃ D₀ ⊆ S \ B, D₀.Nonempty ∧ R = depSymmDiff B D₀ ∪ D₀ := by
  constructor
  · rintro ⟨hRS, hRne, hReven, hRsum⟩; let D₀ := R \ B
    have hD₀sub : D₀ ⊆ S \ B := Finset.sdiff_subset_sdiff hRS Finset.Subset.rfl
    have hD₀S : D₀ ⊆ S := hD₀sub.trans Finset.sdiff_subset
    have hD₀ne : D₀.Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
      exact even_subset_sum_ne_zero_of_affineIndependent hB.2.2.1 h0 hRne hReven hRsum
    have hRsplit : R = (R ∩ B) ∪ D₀ := by rw [Finset.union_comm, Finset.sdiff_union_inter]
    have hdisjRB : Disjoint (R ∩ B) D₀ := (Finset.disjoint_sdiff_inter R B).symm
    have hsumRB : (∑ b ∈ R ∩ B, b) + ∑ x ∈ D₀, x = 0 := by
      rw [← Finset.sum_union hdisjRB, ← hRsplit, hRsum]
    have hsum_eq : ∑ b ∈ R ∩ B, b = ∑ b ∈ depSymmDiff B D₀, b := by
      rw [sum_depSymmDiff hB hD₀S, ← add_zero (∑ b ∈ R ∩ B, b), ← hsumRB, ← add_assoc,
        add_self_eq_zero, zero_add]
    have hpar : Even (R ∩ B).card ↔ Even (depSymmDiff B D₀).card := by
      have hcardR : (R ∩ B).card + D₀.card = R.card := by
        rw [← Finset.card_union_of_disjoint hdisjRB, ← hRsplit]
      rcases hReven with ⟨k₁, hk₁⟩; rcases even_card_depSymmDiff_add_card hB hD₀S with ⟨k₂, hk₂⟩
      rw [Nat.even_iff, Nat.even_iff]; omega
    have hRB_eq : R ∩ B = depSymmDiff B D₀ := by
      by_contra hne; exact even_subset_sum_ne_zero_of_affineIndependent hB.2.2.1
        (Finset.symmDiff_subset_union.trans
          (Finset.union_subset Finset.inter_subset_right (depSymmDiff_subset hB hD₀S)))
        (Finset.symmDiff_nonempty.mpr hne) (even_card_symmDiff hpar)
        (by rw [sum_symmDiff_eq_add, hsum_eq, add_self_eq_zero])
    exact ⟨D₀, hD₀sub, hD₀ne, by rw [hRsplit, hRB_eq]⟩
  · rintro ⟨D₀, hD₀, hD₀ne, rfl⟩; have hD₀S : D₀ ⊆ S := hD₀.trans Finset.sdiff_subset
    have hdisj := disjoint_depSymmDiff_of_subset_sdiff hB hD₀
    exact ⟨Finset.union_subset ((depSymmDiff_subset hB hD₀S).trans hB.1) hD₀S,
      hD₀ne.mono Finset.subset_union_right,
      by rw [Finset.card_union_of_disjoint hdisj]; exact even_card_depSymmDiff_add_card hB hD₀S,
      by rw [Finset.sum_union hdisj, sum_depSymmDiff hB hD₀S, add_self_eq_zero]⟩

private theorem depSymmDiff_subset_biUnion {n : ℕ} (B D₀ : Finset (AG2 n)) :
    depSymmDiff B D₀ ⊆ D₀.biUnion (basisSupport B) := by
  induction D₀ using Finset.induction_on with
  | empty => simp
  | insert x D' hx ih =>
    rw [depSymmDiff_insert B hx, Finset.biUnion_insert]
    exact Finset.symmDiff_subset_union.trans (Finset.union_subset_union Finset.Subset.rfl ih)

/-- For `IsSetBasis B S`, the elements of `S` belonging to at least one affine dependence relation
are `(S \ B).biUnion (basisSupport B) ∪ (S \ B)`. -/
theorem activeInDepRel_eq_biUnion_union {n : ℕ} {B S : Finset (AG2 n)} (hB : IsSetBasis B S) :
    activeInDepRel S = (S \ B).biUnion (basisSupport B) ∪ (S \ B) := by
  ext z; rw [mem_activeInDepRel]; simp only [Finset.mem_union, Finset.mem_biUnion]; constructor
  · rintro ⟨_, R, hR, hzR⟩
    obtain ⟨D₀, hD₀, _, rfl⟩ := (isAffineDepRel_iff_exists_depSymmDiff hB).mp hR
    exact (Finset.mem_union.mp hzR).elim
      (fun hz ↦ let ⟨x, hxD₀, hzx⟩ := Finset.mem_biUnion.mp (depSymmDiff_subset_biUnion B D₀ hz)
        Or.inl ⟨x, hD₀ hxD₀, hzx⟩)
      (fun hzD₀ ↦ Or.inr (hD₀ hzD₀))
  · rintro (⟨x, hxSB, hzx⟩ | hxSB)
    · have hxspan : x ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) :=
        hB.2.2.2 ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hxSB).1
      exact ⟨hB.1 (basisSupport_subset hB.2.2.1 hxspan hzx), basisSupport B x ∪ {x},
        (isAffineDepRel_iff_exists_depSymmDiff hB).mpr
          ⟨{x}, Finset.singleton_subset_iff.mpr hxSB, Finset.singleton_nonempty x, by simp⟩,
        Finset.mem_union_left _ hzx⟩
    · exact ⟨(Finset.mem_sdiff.mp hxSB).1, basisSupport B z ∪ {z},
        (isAffineDepRel_iff_exists_depSymmDiff hB).mpr
          ⟨{z}, Finset.singleton_subset_iff.mpr hxSB, Finset.singleton_nonempty z, by simp⟩,
        Finset.mem_union_right _ (Finset.mem_singleton_self z)⟩

/-! ### Types, extended types, dependent set templates, and affine basis exchange -/

/-- Lexicographically ordered list of pairwise basis-support intersection cardinalities
$|B_{i j}| = |B_{x_i} \cap B_{x_j}|$ for $0 \le i < j < r$. -/
@[expose] noncomputable def orderedPairInterCards {n r : ℕ} (B : Finset (AG2 n))
    (x : Fin r → AG2 n) : List ℕ :=
  (List.finRange r).flatMap fun i ↦ ((List.finRange r).filter (i < ·)).map fun j ↦
    (basisSupport B (x i) ∩ basisSupport B (x j)).card

theorem orderedPairInterCards_def {n r : ℕ} (B : Finset (AG2 n)) (x : Fin r → AG2 n) :
    orderedPairInterCards B x = (List.finRange r).flatMap fun i ↦
      ((List.finRange r).filter (i < ·)).map fun j ↦
        (basisSupport B (x i) ∩ basisSupport B (x j)).card := rfl
@[simp, grind =] theorem orderedPairInterCards_two {n : ℕ} (B : Finset (AG2 n))
    (x : Fin 2 → AG2 n) :
    orderedPairInterCards B x = [(basisSupport B (x 0) ∩ basisSupport B (x 1)).card] := by
  unfold orderedPairInterCards; rw [(by decide : List.finRange 2 = [0, 1])]; rfl
@[simp, grind =] theorem orderedPairInterCards_three {n : ℕ} (B : Finset (AG2 n))
    (x : Fin 3 → AG2 n) : orderedPairInterCards B x =
      [(basisSupport B (x 0) ∩ basisSupport B (x 1)).card,
       (basisSupport B (x 0) ∩ basisSupport B (x 2)).card,
       (basisSupport B (x 1) ∩ basisSupport B (x 2)).card] := by
  unfold orderedPairInterCards; rw [(by decide : List.finRange 3 = [0, 1, 2])]; rfl
@[simp, grind =] theorem orderedPairInterCards_four {n : ℕ} (B : Finset (AG2 n))
    (x : Fin 4 → AG2 n) : orderedPairInterCards B x =
      [(basisSupport B (x 0) ∩ basisSupport B (x 1)).card,
       (basisSupport B (x 0) ∩ basisSupport B (x 2)).card,
       (basisSupport B (x 0) ∩ basisSupport B (x 3)).card,
       (basisSupport B (x 1) ∩ basisSupport B (x 2)).card,
       (basisSupport B (x 1) ∩ basisSupport B (x 3)).card,
       (basisSupport B (x 2) ∩ basisSupport B (x 3)).card] := by
  unfold orderedPairInterCards; rw [(by decide : List.finRange 4 = [0, 1, 2, 3])]; rfl

/-- Ordered extended type of a set basis `B` of `S` with respect to `x : Fin r ≃ ↑(S \ B)`. -/
@[expose] def HasOrderedExtendedType {n r : ℕ} (B S : Finset (AG2 n)) (x : Fin r ≃ ↑(S \ B))
    (sizes pairs : List ℕ) : Prop :=
  IsSetBasis B S ∧ sizes = List.ofFn (fun i ↦ (basisSupport B (x i : AG2 n)).card) ∧
    sizes.Pairwise (· ≥ ·) ∧ pairs = orderedPairInterCards B (fun i ↦ (x i : AG2 n))
@[simp, grind =] theorem hasOrderedExtendedType_iff {n r : ℕ} {B S : Finset (AG2 n)}
    {x : Fin r ≃ ↑(S \ B)} {sizes pairs : List ℕ} :
    HasOrderedExtendedType B S x sizes pairs ↔
      IsSetBasis B S ∧ sizes = List.ofFn (fun i ↦ (basisSupport B (x i : AG2 n)).card) ∧
        sizes.Pairwise (· ≥ ·) ∧ pairs = orderedPairInterCards B (fun i ↦ (x i : AG2 n)) := Iff.rfl

/-- Extended type `sizes-pairs` of a set basis `B` for `S`. -/
@[expose] def HasBasisExtendedType {n : ℕ} (B S : Finset (AG2 n)) (sizes pairs : List ℕ) : Prop :=
  ∃ x : Fin sizes.length ≃ ↑(S \ B), HasOrderedExtendedType B S x sizes pairs
@[simp, grind =] theorem hasBasisExtendedType_iff {n : ℕ} {B S : Finset (AG2 n)}
    {sizes pairs : List ℕ} : HasBasisExtendedType B S sizes pairs ↔
      ∃ x : Fin sizes.length ≃ ↑(S \ B), HasOrderedExtendedType B S x sizes pairs := Iff.rfl

/-- Type `sizes` of a set basis `B` for `S`. -/
@[expose] def HasBasisType {n : ℕ} (B S : Finset (AG2 n)) (sizes : List ℕ) : Prop :=
  ∃ pairs : List ℕ, HasBasisExtendedType B S sizes pairs
@[simp, grind =] theorem hasBasisType_iff {n : ℕ} {B S : Finset (AG2 n)} {sizes : List ℕ} :
    HasBasisType B S sizes ↔ ∃ pairs : List ℕ, HasBasisExtendedType B S sizes pairs := Iff.rfl

/-- Image of a set basis under an ambient affine equivalence has the same extended type. -/
theorem HasBasisExtendedType.image_affineEquiv {n : ℕ} {B S : Finset (AG2 n)}
    {sizes pairs : List ℕ} (h : HasBasisExtendedType B S sizes pairs)
    (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) :
    HasBasisExtendedType (B.image e) (S.image e) sizes pairs := by
  rcases h with ⟨x, hB, hsizes, hpairw, hpairs⟩
  have hsdiff : S.image e \ B.image e = (S \ B).image e := (Finset.image_sdiff S B e.injective).symm
  let x' : Fin sizes.length ≃ ↑(S.image e \ B.image e) := x.trans
    { toFun := fun y ↦ ⟨e y.1, by rw [hsdiff]; exact Finset.mem_image_of_mem e y.2⟩
      invFun := fun z ↦ ⟨e.symm z.1, by
        have hz : z.1 ∈ (S \ B).image e := by rw [← hsdiff]; exact z.2
        rcases Finset.mem_image.mp hz with ⟨w, hw, hwe⟩; simpa [← hwe] using hw⟩
      left_inv := fun y ↦ by ext; simp
      right_inv := fun z ↦ by ext; simp }
  have hsup : ∀ i, basisSupport (B.image e) (x' i : AG2 n) =
      (basisSupport B (x i : AG2 n)).image e := fun i ↦
    basisSupport_image_affineEquiv hB.2.2.1
      (hB.2.2.2 ▸ mem_affineSpan _ (Finset.mem_sdiff.mp (x i).2).1) e
  refine ⟨x', hB.image_affineEquiv e, hsizes.trans (List.ofFn_inj.mpr (funext fun i ↦ ?_)),
    hpairw, ?_⟩
  · rw [hsup i, Finset.card_image_of_injective _ e.injective]
  · rw [hpairs]; unfold orderedPairInterCards; congr 1; funext i; congr 1; funext j
    rw [hsup i, hsup j, ← Finset.image_inter _ _ e.injective,
      Finset.card_image_of_injective _ e.injective]

/-- Image of a set basis under an ambient affine equivalence has the same type. -/
theorem HasBasisType.image_affineEquiv {n : ℕ} {B S : Finset (AG2 n)} {sizes : List ℕ}
    (h : HasBasisType B S sizes) (e : AG2 n ≃ᵃ[ZMod 2] AG2 n) :
    HasBasisType (B.image e) (S.image e) sizes :=
  let ⟨pairs, hp⟩ := h; ⟨pairs, hp.image_affineEquiv e⟩

/-- `FitsTemplate B S T` means `B` is a set basis of `S` and `B`, `S \ B` admit enumerations
`a : Fin b ≃ ↑B` and `x : Fin r ≃ ↑(S \ B)` matching `basisSupport B (x j)` with `T j`. -/
@[expose] def FitsTemplate {n b r : ℕ} (B S : Finset (AG2 n))
    (T : Fin r → Finset (Fin b)) : Prop :=
  IsSetBasis B S ∧ ∃ (a : Fin b ≃ ↑B) (x : Fin r ≃ ↑(S \ B)),
    ∀ j : Fin r, basisSupport B (x j : AG2 n) =
      (T j).map ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
@[simp, grind =] theorem fitsTemplate_iff {n b r : ℕ} {B S : Finset (AG2 n)}
    {T : Fin r → Finset (Fin b)} : FitsTemplate B S T ↔
      IsSetBasis B S ∧ ∃ (a : Fin b ≃ ↑B) (x : Fin r ≃ ↑(S \ B)),
        ∀ j : Fin r, basisSupport B (x j : AG2 n) =
          (T j).map ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩ := Iff.rfl

private theorem exists_affineEquiv_extending_basis_equiv {n b : ℕ} {B₁ B₂ : Finset (AG2 n)}
    (hne₁ : B₁.Nonempty) (hind₁ : AffineIndependent (ZMod 2) ((↑) : B₁ → AG2 n))
    (hind₂ : AffineIndependent (ZMod 2) ((↑) : B₂ → AG2 n))
    (a₁ : Fin b ≃ ↑B₁) (a₂ : Fin b ≃ ↑B₂) :
    ∃ g : AG2 n ≃ᵃ[ZMod 2] AG2 n, ∀ i : Fin b, g (a₁ i : AG2 n) = (a₂ i : AG2 n) := by
  have hbpos : 0 < b := by
    have hc : b = B₁.card := by simpa using Fintype.card_congr a₁
    have := Finset.card_pos.mpr hne₁; omega
  let i₀ : Fin b := ⟨0, hbpos⟩; let f₁ : Fin b → AG2 n := fun i ↦ (a₁ i : AG2 n)
  let f₂ : Fin b → AG2 n := fun i ↦ (a₂ i : AG2 n)
  have hli₁ : LinearIndependent (ZMod 2) (fun j : {x : Fin b // x ≠ i₀} ↦ f₁ j - f₁ i₀) := by
    simpa [vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub (ZMod 2) f₁ i₀).mp
      (hind₁.comp_embedding a₁.toEmbedding)
  have hli₂ : LinearIndependent (ZMod 2) (fun j : {x : Fin b // x ≠ i₀} ↦ f₂ j - f₂ i₀) := by
    simpa [vsub_eq_sub] using (affineIndependent_iff_linearIndependent_vsub (ZMod 2) f₂ i₀).mp
      (hind₂.comp_embedding a₂.toEmbedding)
  let bas₁ := Module.Basis.span hli₁; let bas₂ := Module.Basis.span hli₂
  let eW := bas₁.equiv bas₂ (Equiv.refl _)
  obtain ⟨A, hA⟩ := Submodule.exists_linearEquiv_restrict_eq eW
  refine ⟨AffineEquiv.ofLinearEquiv A (f₁ i₀) (f₂ i₀), fun i ↦ ?_⟩
  change A (f₁ i - f₁ i₀) + f₂ i₀ = f₂ i; by_cases hi : i = i₀
  · subst hi; simp
  · let j : {x : Fin b // x ≠ i₀} := ⟨i, hi⟩
    have hjW : f₁ j - f₁ i₀ ∈ Submodule.span (ZMod 2)
        (Set.range fun k : {x : Fin b // x ≠ i₀} ↦ f₁ k - f₁ i₀) := Submodule.subset_span ⟨j, rfl⟩
    have hsub : ⟨f₁ j - f₁ i₀, hjW⟩ = bas₁ j :=
      Subtype.ext (by simp [bas₁, Module.Basis.span_apply])
    have heW : (eW ⟨f₁ j - f₁ i₀, hjW⟩ : AG2 n) = f₂ j - f₂ i₀ := by
      rw [hsub]; simp [eW, bas₂, Module.Basis.span_apply]
    have hAj : A (f₁ j - f₁ i₀) = f₂ j - f₂ i₀ := by rw [← heW, hA ⟨f₁ j - f₁ i₀, hjW⟩]
    rw [hAj, sub_eq_add, add_assoc, add_self_eq_zero, add_zero]

/-- Two finite subsets of `AG2 n` whose set bases fit the same dependent-set template `T` are
affinely equivalent. -/
theorem affinelyEquivalent_of_fitsTemplate {n b r : ℕ} {B₁ S₁ B₂ S₂ : Finset (AG2 n)}
    {T : Fin r → Finset (Fin b)} (h₁ : FitsTemplate B₁ S₁ T) (h₂ : FitsTemplate B₂ S₂ T) :
    AffinelyEquivalent S₁ S₂ := by
  rcases h₁ with ⟨hB₁, a₁, x₁, hsup₁⟩; rcases h₂ with ⟨hB₂, a₂, x₂, hsup₂⟩
  obtain ⟨g, hg⟩ := exists_affineEquiv_extending_basis_equiv hB₁.2.1 hB₁.2.2.1 hB₂.2.2.1 a₁ a₂
  have hBimg : B₁.image g = B₂ := by
    ext z; simp only [Finset.mem_image]; refine ⟨?_, fun hzB₂ ↦
      ⟨(a₁ (a₂.symm ⟨z, hzB₂⟩) : AG2 n), (a₁ _).2, by rw [hg]; simp⟩⟩
    rintro ⟨w, hwB₁, rfl⟩; have hw : w = (a₁ (a₁.symm ⟨w, hwB₁⟩) : AG2 n) := by simp
    rw [hw, hg]; exact (a₂ _).2
  have hDimg : ∀ j : Fin r, g (x₁ j : AG2 n) = (x₂ j : AG2 n) := fun j ↦ by
    have hx₁sp : (x₁ j : AG2 n) ∈ affineSpan (ZMod 2) (B₁ : Set (AG2 n)) :=
      hB₁.2.2.2 ▸ mem_affineSpan _ (Finset.mem_sdiff.mp (x₁ j).2).1
    have hx₂sp : (x₂ j : AG2 n) ∈ affineSpan (ZMod 2) (B₂ : Set (AG2 n)) :=
      hB₂.2.2.2 ▸ mem_affineSpan _ (Finset.mem_sdiff.mp (x₂ j).2).1
    have hmap := map_odd_finset_sum g.toAffineMap (odd_card_basisSupport hB₁.2.2.1 hx₁sp)
    simp only [AffineEquiv.coe_toAffineMap] at hmap
    rw [← sum_basisSupport hB₁.2.2.1 hx₁sp, hmap, hsup₁ j, Finset.sum_map,
      ← sum_basisSupport hB₂.2.2.1 hx₂sp, hsup₂ j, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ hg i
  refine ⟨g, ?_⟩; rw [← Finset.union_sdiff_of_subset hB₁.1, ← Finset.union_sdiff_of_subset hB₂.1,
    Finset.image_union, hBimg]
  congr 1; ext z; simp only [Finset.mem_image]; refine ⟨?_, fun hzD₂ ↦
    ⟨(x₁ (x₂.symm ⟨z, hzD₂⟩) : AG2 n), (x₁ _).2, by rw [hDimg]; simp⟩⟩
  rintro ⟨w, hwD₁, rfl⟩; have hw : w = (x₁ (x₁.symm ⟨w, hwD₁⟩) : AG2 n) := by simp
  rw [hw, hDimg]; exact (x₂ _).2

/-- Standard $i$-th affine basis point in `AG2 n` (`e_0, ..., e_{b-2}, 0`). -/
@[expose] def stdAffineBasisVec (n b : ℕ) (hbn : b ≤ n + 1) (i : Fin b) : AG2 n :=
  if h : i.val < b - 1 then Pi.single ⟨i.val, by omega⟩ 1 else 0

/-- Standard affinely independent set of size `b` in `AG2 n` (`1 ≤ b ≤ n + 1`). -/
@[expose] def stdAffineBasis (n b : ℕ) (_hb : 1 ≤ b) (hbn : b ≤ n + 1) : Finset (AG2 n) :=
  Finset.univ.image (stdAffineBasisVec n b hbn)

private theorem stdAffineBasisVec_injective {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1) :
    Function.Injective (stdAffineBasisVec n b hbn) := by
  intro i₁ i₂ heq; by_cases h₁ : i₁.val < b - 1 <;> by_cases h₂ : i₂.val < b - 1
  · simp only [stdAffineBasisVec, h₁, h₂, ↓reduceDIte] at heq; by_contra hne
    have hval : (⟨i₁.val, by omega⟩ : Fin n) ≠ ⟨i₂.val, by omega⟩ := fun hc ↦
      hne (Fin.ext (Fin.mk.inj hc))
    simpa [Pi.single_eq_same, Pi.single_eq_of_ne hval] using congr_fun heq ⟨i₁.val, by omega⟩
  · simp only [stdAffineBasisVec, h₁, h₂, ↓reduceDIte] at heq
    simpa [Pi.single_eq_same] using congr_fun heq ⟨i₁.val, by omega⟩
  · simp only [stdAffineBasisVec, h₁, h₂, ↓reduceDIte] at heq
    simpa [Pi.single_eq_same] using congr_fun heq ⟨i₂.val, by omega⟩
  · have := i₁.isLt; have := i₂.isLt; exact Fin.ext (by omega)

/-- Affine independence of `stdAffineBasisVec n b hbn`. -/
theorem affineIndependent_stdAffineBasisVec {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1) :
    AffineIndependent (ZMod 2) (stdAffineBasisVec n b hbn) := by
  let i₀ : Fin b := ⟨b - 1, by omega⟩
  rw [affineIndependent_iff_linearIndependent_vsub (ZMod 2) _ i₀, Fintype.linearIndependent_iff]
  have hi₀ : stdAffineBasisVec n b hbn i₀ = 0 := by simp [stdAffineBasisVec, i₀]
  intro c hc j; have hjne : j.1.val ≠ b - 1 := fun h ↦ j.2 (Fin.ext h)
  have hjlt : j.1.val < b - 1 := by have := j.1.isLt; omega
  have heval := congr_fun hc ⟨j.1.val, by omega⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at heval
  have hsingle : ∀ k : {x : Fin b // x ≠ i₀},
      (stdAffineBasisVec n b hbn k.1 -ᵥ stdAffineBasisVec n b hbn i₀) ⟨j.1.val, by omega⟩ =
        if k = j then 1 else 0 := fun k ↦ by
    have hkne : k.1.val ≠ b - 1 := fun h ↦ k.2 (Fin.ext h)
    have hklt : k.1.val < b - 1 := by have := k.1.isLt; omega
    rw [vsub_eq_sub, hi₀, sub_zero]; simp only [stdAffineBasisVec, hklt, ↓reduceDIte]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hne : (⟨j.1.val, by omega⟩ : Fin n) ≠ ⟨k.1.val, by omega⟩ := fun h ↦
        hkj (Subtype.ext (Fin.ext (Fin.mk.inj h.symm)))
      simp [hkj, Pi.single_eq_of_ne hne]
  simp_rw [hsingle] at heval; simpa using heval

/-- Cardinality of `stdAffineBasis n b hb hbn` equals `b`. -/
@[simp, grind =] theorem card_stdAffineBasis {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1) :
    (stdAffineBasis n b hb hbn).card = b := by
  unfold stdAffineBasis
  rw [Finset.card_image_of_injective _ (stdAffineBasisVec_injective hb hbn), Finset.card_univ,
    Fintype.card_fin]

/-- `stdAffineBasis n b hb hbn` is a set basis of itself. -/
theorem isSetBasis_stdAffineBasis {n b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1) :
    IsSetBasis (stdAffineBasis n b hb hbn) (stdAffineBasis n b hb hbn) := by
  let v := stdAffineBasisVec n b hbn; let B := stdAffineBasis n b hb hbn
  let a : Fin b ≃ ↑B := Equiv.ofBijective
    (fun i ↦ ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩)
    ⟨fun i₁ i₂ h ↦ stdAffineBasisVec_injective hb hbn (Subtype.ext_iff.mp h), fun y ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp y.2; ⟨i, Subtype.ext hi⟩⟩
  have hcomp : ((↑) : B → AG2 n) = v ∘ a.symm := funext fun y ↦
    (congr_arg Subtype.val (a.apply_symm_apply y)).symm
  exact ⟨Finset.Subset.rfl, ⟨v ⟨0, by omega⟩, Finset.mem_image_of_mem v (Finset.mem_univ _)⟩,
    hcomp ▸ (affineIndependent_stdAffineBasisVec hb hbn).comp_embedding a.symm.toEmbedding, rfl⟩

/-- Canonical point-set realization in `AG2 n` of a combinatorial template `T`. -/
@[expose] def realizeTemplate (n : ℕ) {b r : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1)
    (T : Fin r → Finset (Fin b)) : Finset (AG2 n) :=
  stdAffineBasis n b hb hbn ∪
    Finset.univ.image (fun j : Fin r ↦ ∑ i ∈ T j, stdAffineBasisVec n b hbn i)

/-- Any injective template `T` of odd subsets of size `≥ 3` is realized by `realizeTemplate`. -/
theorem fitsTemplate_realizeTemplate {n b r : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n + 1)
    {T : Fin r → Finset (Fin b)} (hinj : Function.Injective T)
    (hodd : ∀ j, Odd (T j).card) (hcard : ∀ j, 3 ≤ (T j).card) :
    FitsTemplate (stdAffineBasis n b hb hbn) (realizeTemplate n hb hbn T) T := by
  let v := stdAffineBasisVec n b hbn; let B := stdAffineBasis n b hb hbn
  let S := realizeTemplate n hb hbn T; have hBstd := isSetBasis_stdAffineBasis hb hbn
  let a : Fin b ≃ ↑B := Equiv.ofBijective
    (fun i ↦ ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩)
    ⟨fun i₁ i₂ h ↦ stdAffineBasisVec_injective hb hbn (Subtype.ext_iff.mp h), fun y ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp y.2; ⟨i, Subtype.ext hi⟩⟩
  have ha_val : ∀ i : Fin b, (a i : AG2 n) = v i := fun _ ↦ rfl
  let emb : Fin b ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  let d : Fin r → AG2 n := fun j ↦ ∑ i ∈ T j, v i
  have hsum_emb : ∀ j, ∑ z ∈ (T j).map emb, z = d j := fun j ↦ by simp [d, emb, ha_val]
  have hsubB : ∀ j, (T j).map emb ⊆ B := fun j z hz ↦
    let ⟨i, _, hi⟩ := Finset.mem_map.mp hz; hi ▸ (a i).2
  have hd_span : ∀ j, d j ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) := fun j ↦
    mem_affineSpan_finset_iff_odd_finset_sum.mpr
      ⟨(T j).map emb, hsubB j, by simpa using hodd j, hsum_emb j⟩
  have hd_sup : ∀ j, basisSupport B (d j) = (T j).map emb := fun j ↦
    (basisSupport_eq_iff hBstd.2.2.1 (hd_span j) _).mpr
      ⟨hsubB j, by simpa using hodd j, hsum_emb j⟩
  have hd_notMemB : ∀ j, d j ∉ B := fun j hjB ↦ by
    have h3 : 3 ≤ (basisSupport B (d j)).card := by rw [hd_sup j, Finset.card_map]; exact hcard j
    rw [basisSupport_mem_self hBstd.2.2.1 hjB, Finset.card_singleton] at h3; omega
  have hd_inj : Function.Injective d := fun j₁ j₂ h12 ↦ by
    have hs := congr_arg (basisSupport B) h12
    rw [hd_sup j₁, hd_sup j₂] at hs; exact hinj (Finset.map_injective emb hs)
  have hBbasis : IsSetBasis B S := ⟨Finset.subset_union_left, hBstd.2.1, hBstd.2.2.1, le_antisymm
    (affineSpan_mono (ZMod 2) (Finset.coe_subset.mpr Finset.subset_union_left)) <|
    affineSpan_le.mpr fun z hz ↦ (Finset.mem_union.mp hz).elim (mem_affineSpan _) fun hzD ↦
      let ⟨j, _, hj⟩ := Finset.mem_image.mp hzD; hj ▸ hd_span j⟩
  have hsdiff : S \ B = Finset.univ.image d := by
    ext z; simp only [S, realizeTemplate, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hB ↦ absurd hB h2) id,
      fun ⟨j, hj⟩ ↦ ⟨Or.inr ⟨j, hj⟩, hj ▸ hd_notMemB j⟩⟩
  let x : Fin r ≃ ↑(S \ B) := Equiv.ofBijective
    (fun j ↦ ⟨d j, by rw [hsdiff]; exact Finset.mem_image_of_mem d (Finset.mem_univ j)⟩)
    ⟨fun j₁ j₂ h ↦ hd_inj (Subtype.ext_iff.mp h), fun z ↦ by
      have hz : z.1 ∈ Finset.univ.image d := hsdiff ▸ z.2
      rcases Finset.mem_image.mp hz with ⟨j, _, hj⟩; exact ⟨j, Subtype.ext hj⟩⟩
  exact ⟨hBbasis, a, x, fun j ↦ hd_sup j⟩

/-- Cardinality, affine-dimension, and quad-freeness consequences of `FitsTemplate B S T`. -/
theorem fitsTemplate_props {n b r : ℕ} {B S : Finset (AG2 n)} {T : Fin r → Finset (Fin b)}
    (hfit : FitsTemplate B S T) :
    B.card = b ∧ S.card = b + r ∧ HasAffineDim S (b - 1) ∧
      ((∀ U : Finset (Fin r), U.Nonempty → (U.fold symmDiff ∅ T).card + U.card ≠ 4) →
        ∀ R, IsAffineDepRel R S → R.card ≠ 4) := by
  rcases hfit with ⟨hB, a, x, hsup⟩
  have hBcard : B.card = b := by rw [← Fintype.card_coe]; simpa using (Fintype.card_congr a).symm
  have hDcard : (S \ B).card = r := by
    rw [← Fintype.card_coe]; simpa using (Fintype.card_congr x).symm
  have hScard : S.card = b + r := by have := Finset.card_sdiff_add_card_eq_card hB.1; omega
  refine ⟨hBcard, hScard, hBcard ▸ hB.hasAffineDim_card_sub_one, fun hno4 R hR ↦ ?_⟩
  obtain ⟨D₀, hD₀, hD₀ne, rfl⟩ := (isAffineDepRel_iff_exists_depSymmDiff hB).mp hR
  rw [Finset.card_union_of_disjoint (disjoint_depSymmDiff_of_subset_sdiff hB hD₀)]
  let emb : Fin b ↪ AG2 n := ⟨fun i ↦ (a i : AG2 n), fun _ _ h ↦ a.injective (Subtype.ext h)⟩
  let xemb : Fin r ↪ AG2 n := ⟨fun j ↦ (x j : AG2 n), fun _ _ h ↦ x.injective (Subtype.ext h)⟩
  let U : Finset (Fin r) := Finset.univ.filter fun j ↦ (x j : AG2 n) ∈ D₀
  have hD₀_eq : D₀ = U.map xemb := by
    ext z; simp only [U, xemb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hz ↦ ?_, fun ⟨j, hj, hzj⟩ ↦ hzj ▸ hj⟩
    have hj : (x (x.symm ⟨z, hD₀ hz⟩) : AG2 n) = z :=
      congr_arg Subtype.val (x.apply_symm_apply ⟨z, hD₀ hz⟩)
    exact ⟨x.symm ⟨z, hD₀ hz⟩, by rwa [hj], hj⟩
  have hdep_eq : depSymmDiff B D₀ = (U.fold symmDiff ∅ T).map emb := by
    rw [hD₀_eq, depSymmDiff_def, Finset.fold_map]
    have hcg : U.fold symmDiff ∅ (basisSupport B ∘ ⇑xemb) =
        U.fold symmDiff ∅ (fun j ↦ (T j).map emb) := Finset.fold_congr fun j _ ↦ hsup j
    rw [hcg]; clear hD₀_eq hcg; induction U using Finset.induction_on with
    | empty => simp
    | insert j U' hj ih =>
      rw [Finset.fold_insert hj, Finset.fold_insert hj, ih]
      simp only [Finset.map_eq_image, ← Finset.image_symmDiff _ _ emb.injective]
  have hUne : U.Nonempty := by
    rcases hD₀ne with ⟨z, hz⟩; have hj := congr_arg Subtype.val (x.apply_symm_apply ⟨z, hD₀ hz⟩)
    exact ⟨x.symm ⟨z, hD₀ hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hj]⟩⟩
  rw [hdep_eq, hD₀_eq, Finset.card_map, Finset.card_map]; exact hno4 U hUne

/-- Any set basis fitting template `T : Fin r → Finset (Fin b)` with nonincreasing template
cardinalities admits an ordering of `S \ B` with ordered extended type determined by `T`. -/
theorem hasOrderedExtendedType_of_fitsTemplate {n b r : ℕ} {B S : Finset (AG2 n)}
    {T : Fin r → Finset (Fin b)} (hfit : FitsTemplate B S T) (sizes pairs : List ℕ)
    (hs : sizes = List.ofFn (fun j ↦ (T j).card)) (hpw : sizes.Pairwise (· ≥ ·))
    (hp : pairs = (List.finRange r).flatMap fun i ↦
      ((List.finRange r).filter (i < ·)).map fun j ↦ (T i ∩ T j).card) :
    ∃ x : Fin r ≃ ↑(S \ B), HasOrderedExtendedType B S x sizes pairs := by
  rcases hfit with ⟨hB, _, x, hsup⟩
  refine ⟨x, hB, hs.trans (List.ofFn_inj.mpr (funext fun j ↦ ?_)), hpw, hp.trans ?_⟩
  · rw [hsup j, Finset.card_map]
  · unfold orderedPairInterCards; congr 1; funext i; congr 1; funext j
    rw [hsup i, hsup j, ← Finset.map_inter, Finset.card_map]

/-- Any set basis fitting template `T : Fin r → Finset (Fin b)` with nonincreasing template
cardinalities `sizes` and pairwise intersection sizes `pairs` has extended type `sizes-pairs`. -/
theorem hasBasisExtendedType_of_fitsTemplate {n b r : ℕ} {B S : Finset (AG2 n)}
    {T : Fin r → Finset (Fin b)} (hfit : FitsTemplate B S T) (sizes pairs : List ℕ)
    (hs : sizes = List.ofFn (fun j ↦ (T j).card)) (hpw : sizes.Pairwise (· ≥ ·))
    (hp : pairs = (List.finRange r).flatMap fun i ↦
      ((List.finRange r).filter (i < ·)).map fun j ↦ (T i ∩ T j).card) :
    HasBasisExtendedType B S sizes pairs := by
  have hlen : r = sizes.length := by rw [hs, List.length_ofFn]
  subst hlen; exact hasOrderedExtendedType_of_fitsTemplate hfit sizes pairs hs hpw hp

/-- Extended type `[s₀, s₁]-[p₀₁]` of a set basis fitting a $2$-element template `T`. -/
theorem hasBasisExtendedType_of_fitsTemplate2 {n b : ℕ} {B S : Finset (AG2 n)}
    {T : Fin 2 → Finset (Fin b)} (hfit : FitsTemplate B S T) (s₀ s₁ p₀₁ : ℕ)
    (hs : (T 0).card = s₀ ∧ (T 1).card = s₁) (hpw : [s₀, s₁].Pairwise (· ≥ ·))
    (hp : (T 0 ∩ T 1).card = p₀₁) : HasBasisExtendedType B S [s₀, s₁] [p₀₁] :=
  hasBasisExtendedType_of_fitsTemplate hfit [s₀, s₁] [p₀₁] (by simp [List.ofFn_succ, hs.1, hs.2])
    hpw (by rw [(by decide : List.finRange 2 = [0, 1])]; simp [hp])

/-- Extended type `[s₀, s₁, s₂]-[p₀₁, p₀₂, p₁₂]` of a set basis fitting a $3$-element template
`T`. -/
theorem hasBasisExtendedType_of_fitsTemplate3 {n b : ℕ} {B S : Finset (AG2 n)}
    {T : Fin 3 → Finset (Fin b)} (hfit : FitsTemplate B S T) (s₀ s₁ s₂ p₀₁ p₀₂ p₁₂ : ℕ)
    (hs : (T 0).card = s₀ ∧ (T 1).card = s₁ ∧ (T 2).card = s₂) (hpw : [s₀, s₁, s₂].Pairwise (· ≥ ·))
    (hp : (T 0 ∩ T 1).card = p₀₁ ∧ (T 0 ∩ T 2).card = p₀₂ ∧ (T 1 ∩ T 2).card = p₁₂) :
    HasBasisExtendedType B S [s₀, s₁, s₂] [p₀₁, p₀₂, p₁₂] :=
  hasBasisExtendedType_of_fitsTemplate hfit [s₀, s₁, s₂] [p₀₁, p₀₂, p₁₂]
    (by simp [List.ofFn_succ, hs.1, hs.2.1, hs.2.2]) hpw
    (by rw [(by decide : List.finRange 3 = [0, 1, 2])]; simp [hp.1, hp.2.1, hp.2.2])

/-- Extended type `[s₀, s₁, s₂, s₃]-[p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃]` of a set basis fitting a
$4$-element template `T`. -/
theorem hasBasisExtendedType_of_fitsTemplate4 {n b : ℕ} {B S : Finset (AG2 n)}
    {T : Fin 4 → Finset (Fin b)} (hfit : FitsTemplate B S T)
    (s₀ s₁ s₂ s₃ p₀₁ p₀₂ p₀₃ p₁₂ p₁₃ p₂₃ : ℕ)
    (hs : (T 0).card = s₀ ∧ (T 1).card = s₁ ∧ (T 2).card = s₂ ∧ (T 3).card = s₃)
    (hpw : [s₀, s₁, s₂, s₃].Pairwise (· ≥ ·))
    (hp : (T 0 ∩ T 1).card = p₀₁ ∧ (T 0 ∩ T 2).card = p₀₂ ∧ (T 0 ∩ T 3).card = p₀₃ ∧
      (T 1 ∩ T 2).card = p₁₂ ∧ (T 1 ∩ T 3).card = p₁₃ ∧ (T 2 ∩ T 3).card = p₂₃) :
    HasBasisExtendedType B S [s₀, s₁, s₂, s₃] [p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃] :=
  hasBasisExtendedType_of_fitsTemplate hfit [s₀, s₁, s₂, s₃] [p₀₁, p₀₂, p₀₃, p₁₂, p₁₃, p₂₃]
    (by simp [List.ofFn_succ, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]) hpw (by
      rw [(by decide : List.finRange 4 = [0, 1, 2, 3])]
      simp [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2])

/-! ### Higher-dimensional extended-type non-equivalence example (`AG2 8`) -/

private def ex210T1 : Fin 3 → Finset (Fin 9)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {0, 1, 2, 5, 6}
  | ⟨2, _⟩ => {0, 1, 2, 7, 8}
private def ex210T2 : Fin 3 → Finset (Fin 9)
  | ⟨0, _⟩ => {0, 1, 2, 3, 4}
  | ⟨1, _⟩ => {0, 1, 2, 5, 6}
  | ⟨2, _⟩ => {0, 1, 3, 5, 7}
private theorem ex210T1_covers : ∀ i : Fin 9, ∃ j : Fin 3, i ∈ ex210T1 j := by decide
private theorem ex210T2_avoids8 : ∀ j : Fin 3, (⟨8, by omega⟩ : Fin 9) ∉ ex210T2 j := by decide

/-- In `AG2 8`, there exist two $8$-dimensional quad-free sets `C, C'` of cardinality $12$ sharing
a basis `B` of cardinality $9$ such that both `(B, C)` and `(B, C')` have extended type
`5-5-5-(3,3,3)`, yet `C` and `C'` are not affinely equivalent. -/
theorem exists_higherDim_same_extendedType_not_affinelyEquivalent :
    ∃ B C C' : Finset (AG2 8),
      B.card = 9 ∧ C.card = 12 ∧ C'.card = 12 ∧ HasAffineDim C 8 ∧ HasAffineDim C' 8 ∧
      (∀ R, IsAffineDepRel R C → R.card ≠ 4) ∧ (∀ R, IsAffineDepRel R C' → R.card ≠ 4) ∧
      HasBasisExtendedType B C [5, 5, 5] [3, 3, 3] ∧
      HasBasisExtendedType B C' [5, 5, 5] [3, 3, 3] ∧ ¬AffinelyEquivalent C C' := by
  have hfit1 := fitsTemplate_realizeTemplate (n := 8) (b := 9) (by omega) (by omega)
    (T := ex210T1) (by decide) (by decide) (by decide)
  have hfit2 := fitsTemplate_realizeTemplate (n := 8) (b := 9) (by omega) (by omega)
    (T := ex210T2) (by decide) (by decide) (by decide)
  obtain ⟨hBcard, hCcard, hdim1, hcap1_fn⟩ := fitsTemplate_props hfit1
  obtain ⟨_, hC'card, hdim2, hcap2_fn⟩ := fitsTemplate_props hfit2
  have hext1 := hasBasisExtendedType_of_fitsTemplate3 hfit1 5 5 5 3 3 3
    (by decide) (by decide) (by decide)
  have hext2 := hasBasisExtendedType_of_fitsTemplate3 hfit2 5 5 5 3 3 3
    (by decide) (by decide) (by decide)
  set B := stdAffineBasis 8 9 (by omega) (by omega)
  set C := realizeTemplate 8 (by omega) (by omega) ex210T1
  set C' := realizeTemplate 8 (by omega) (by omega) ex210T2
  rcases hfit1 with ⟨hB1, a1, x1, hsup1⟩; rcases hfit2 with ⟨hB2, a2, x2, hsup2⟩
  let emb1 : Fin 9 ↪ AG2 8 := ⟨fun i ↦ (a1 i : AG2 8), fun _ _ h ↦ a1.injective (Subtype.ext h)⟩
  let emb2 : Fin 9 ↪ AG2 8 := ⟨fun i ↦ (a2 i : AG2 8), fun _ _ h ↦ a2.injective (Subtype.ext h)⟩
  have hact1 : (activeInDepRel C).card = 12 := by
    have hall : activeInDepRel C = C := by
      rw [activeInDepRel_eq_biUnion_union hB1]
      refine Finset.Subset.antisymm (Finset.union_subset (Finset.biUnion_subset.mpr fun z hz ↦
        (basisSupport_subset (x := z) hB1.2.2.1
          (hB1.2.2.2 ▸ mem_affineSpan _ (Finset.mem_sdiff.mp hz).1)).trans hB1.1)
        Finset.sdiff_subset) fun z hzC ↦ ?_
      by_cases hzB : z ∈ B
      · apply Finset.mem_union_left; rw [Finset.mem_biUnion]
        rcases ex210T1_covers (a1.symm ⟨z, hzB⟩) with ⟨j, hj⟩
        have hz_eq : z = emb1 (a1.symm ⟨z, hzB⟩) :=
          (congr_arg Subtype.val (a1.apply_symm_apply ⟨z, hzB⟩)).symm
        exact ⟨(x1 j : AG2 8), (x1 j).2, by rw [hsup1 j, hz_eq]; exact Finset.mem_map_of_mem _ hj⟩
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzC, hzB⟩)
    rw [hall, hCcard]
  have hact2 : (activeInDepRel C').card ≠ 12 := by
    have hnot : (a2 ⟨8, by omega⟩ : AG2 8) ∉ activeInDepRel C' := by
      rw [activeInDepRel_eq_biUnion_union hB2, Finset.mem_union, Finset.mem_biUnion]; push Not
      refine ⟨fun z hzD hmem ↦ ?_, fun hzD ↦ (Finset.mem_sdiff.mp hzD).2 (a2 ⟨8, by omega⟩).2⟩
      have hz : z = (x2 (x2.symm ⟨z, hzD⟩) : AG2 8) :=
        (congr_arg Subtype.val (x2.apply_symm_apply ⟨z, hzD⟩)).symm
      rw [hz, hsup2 (x2.symm ⟨z, hzD⟩)] at hmem
      rcases Finset.mem_map.mp hmem with ⟨i, hiT, hieq⟩
      exact ex210T2_avoids8 _ (emb2.injective hieq ▸ hiT)
    have hlt : (activeInDepRel C').card < C'.card := Finset.card_lt_card
      ⟨fun _ hz ↦ (mem_activeInDepRel.mp hz).1, fun hc ↦ hnot (hc (hB2.1 (a2 ⟨8, by omega⟩).2))⟩
    omega
  exact ⟨B, C, C', hBcard, hCcard, hC'card, hdim1, hdim2, hcap1_fn (by decide),
    hcap2_fn (by decide), hext1, hext2,
    fun heq ↦ hact2 ((card_activeInDepRel_eq_of_affinelyEquivalent heq).symm.trans hact1)⟩

/-- Affine Basis Exchange Theorem: given a set basis `B` of `S`, distinct dependent points
`x₁, x₂ ∈ S \ B`, and `a ∈ B_{x₁} ∩ B_{x₂}` absent from `B_y` for every `y ∈ (S \ B) \ {x₁, x₂}`,
`B' = (B \ {a}) ∪ {x₂}` is a set basis for `S` with explicit formulas for all basis supports. -/
theorem affineBasisExchange {n : ℕ} {B S : Finset (AG2 n)} (hB : IsSetBasis B S)
    {x₁ x₂ a : AG2 n} (hx₁ : x₁ ∈ S \ B) (hx₂ : x₂ ∈ S \ B) (hne : x₁ ≠ x₂)
    (ha₁ : a ∈ basisSupport B x₁) (ha₂ : a ∈ basisSupport B x₂)
    (ha_other : ∀ y ∈ (S \ B) \ {x₁, x₂}, a ∉ basisSupport B y) :
    let B' := (B \ {a}) ∪ {x₂}
    IsSetBasis B' S ∧ S \ B' = ((S \ B) \ {x₂}) ∪ {a} ∧ x₁ ∈ S \ B' ∧
      basisSupport B' x₁ = (basisSupport B x₁ ∆ basisSupport B x₂) ∪ {x₂} ∧
      basisSupport B' a = (basisSupport B x₂ \ {a}) ∪ {x₂} ∧
      ∀ y ∈ (S \ B) \ {x₁, x₂}, basisSupport B' y = basisSupport B y := by
  intro B'; rcases Finset.mem_sdiff.mp hx₁ with ⟨hx₁S, hx₁notB⟩
  rcases Finset.mem_sdiff.mp hx₂ with ⟨hx₂S, hx₂notB⟩
  have hx₁notB' : x₁ ∈ S \ B' := Finset.mem_sdiff.mpr ⟨hx₁S, fun hm ↦
    (Finset.mem_union.mp hm).elim (fun h1 ↦ hx₁notB (Finset.mem_sdiff.mp h1).1)
      (fun h2 ↦ hne (Finset.mem_singleton.mp h2))⟩
  have hx₁sp : x₁ ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) := hB.2.2.2 ▸ mem_affineSpan _ hx₁S
  have hx₂sp : x₂ ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) := hB.2.2.2 ▸ mem_affineSpan _ hx₂S
  have haB : a ∈ B := basisSupport_subset hB.2.2.1 hx₂sp ha₂
  have hax₂ : a ≠ x₂ := fun h ↦ hx₂notB (h ▸ haB)
  have hB'sub : B' ⊆ S := Finset.union_subset (Finset.sdiff_subset.trans hB.1)
    (Finset.singleton_subset_iff.mpr hx₂S)
  have hB'ne : B'.Nonempty := ⟨x₂, Finset.mem_union_right _ (Finset.mem_singleton_self x₂)⟩
  have hB'card : B'.card = affineDim S + 1 := by
    have hdisj : Disjoint (B \ {a}) {x₂} :=
      Finset.disjoint_singleton_right.mpr fun hm ↦ hx₂notB (Finset.mem_sdiff.mp hm).1
    have hcs := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr haB)
    rw [Finset.card_singleton] at hcs
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
    have := hB.card_eq_affineDim_add_one; omega
  let Ta : Finset (AG2 n) := (basisSupport B x₂ \ {a}) ∪ {x₂}
  have hTa_sub : Ta ⊆ B' := Finset.union_subset_union
    (Finset.sdiff_subset_sdiff (basisSupport_subset hB.2.2.1 hx₂sp) Finset.Subset.rfl)
    Finset.Subset.rfl
  have hTa_disj : Disjoint (basisSupport B x₂ \ {a}) {x₂} := Finset.disjoint_singleton_right.mpr
    fun hm ↦ hx₂notB (basisSupport_subset hB.2.2.1 hx₂sp (Finset.mem_sdiff.mp hm).1)
  have hTa_odd : Odd Ta.card := by
    rw [Finset.card_union_of_disjoint hTa_disj, Finset.card_singleton]
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr ha₂)
    rw [Finset.card_singleton] at hc; rw [hc]; exact odd_card_basisSupport hB.2.2.1 hx₂sp
  have hTa_sum : ∑ z ∈ Ta, z = a := by
    rw [Finset.sum_union hTa_disj, Finset.sum_singleton]
    have hs := Finset.sum_sdiff (Finset.singleton_subset_iff.mpr ha₂) (f := fun z ↦ z)
    rw [Finset.sum_singleton, sum_basisSupport hB.2.2.1 hx₂sp] at hs
    exact (congr_arg ((∑ z ∈ basisSupport B x₂ \ {a}, z) + ·) hs.symm).trans
      (by rw [← add_assoc, add_self_eq_zero, zero_add])
  have ha_spanB' : a ∈ affineSpan (ZMod 2) (B' : Set (AG2 n)) :=
    mem_affineSpan_finset_iff_odd_finset_sum.mpr ⟨Ta, hTa_sub, hTa_odd, hTa_sum⟩
  have hB'span :
      affineSpan (ZMod 2) (B' : Set (AG2 n)) = affineSpan (ZMod 2) (S : Set (AG2 n)) := by
    apply le_antisymm (affineSpan_mono (ZMod 2) (Finset.coe_subset.mpr hB'sub))
    rw [← hB.2.2.2, affineSpan_le]; intro b hbB; by_cases hba : b = a
    · exact hba ▸ ha_spanB'
    · exact mem_affineSpan (ZMod 2)
        (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hbB, Finset.notMem_singleton.mpr hba⟩))
  have hB'basis : IsSetBasis B' S := isSetBasis_of_span_eq_of_card_eq hB'sub hB'ne hB'span hB'card
  have hsdiff_eq : S \ B' = ((S \ B) \ {x₂}) ∪ {a} := by
    ext z; simp only [B', Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]; constructor
    · rintro ⟨hzS, hnot⟩; push Not at hnot
      exact if hzB : z ∈ B then Or.inr (hnot.1 hzB) else Or.inl ⟨⟨hzS, hzB⟩, hnot.2⟩
    · rintro (⟨⟨hzS, hznotB⟩, hzx₂⟩ | rfl)
      · exact ⟨hzS, fun h ↦ h.elim (fun h1 ↦ hznotB h1.1) hzx₂⟩
      · exact ⟨hB.1 haB, fun h ↦ h.elim (fun h1 ↦ h1.2 rfl) hax₂⟩
  have hsup_a : basisSupport B' a = Ta :=
    (basisSupport_eq_iff hB'basis.2.2.1 ha_spanB' Ta).mpr ⟨hTa_sub, hTa_odd, hTa_sum⟩
  let Tx₁ : Finset (AG2 n) := (basisSupport B x₁ ∆ basisSupport B x₂) ∪ {x₂}
  have hsym_sub : basisSupport B x₁ ∆ basisSupport B x₂ ⊆ B :=
    Finset.symmDiff_subset_union.trans (Finset.union_subset
      (basisSupport_subset hB.2.2.1 hx₁sp) (basisSupport_subset hB.2.2.1 hx₂sp))
  have hTx₁_sub : Tx₁ ⊆ B' := Finset.union_subset_union (fun z hz ↦ Finset.mem_sdiff.mpr
    ⟨hsym_sub hz, Finset.notMem_singleton.mpr fun hza ↦ (Finset.mem_symmDiff.mp (hza ▸ hz)).elim
      (fun h ↦ h.2 ha₂) (fun h ↦ h.2 ha₁)⟩) Finset.Subset.rfl
  have hTx₁_disj : Disjoint (basisSupport B x₁ ∆ basisSupport B x₂) {x₂} :=
    Finset.disjoint_singleton_right.mpr fun hm ↦ hx₂notB (hsym_sub hm)
  have hTx₁_odd : Odd Tx₁.card := by
    rw [Finset.card_union_of_disjoint hTx₁_disj, Finset.card_singleton]
    exact let ⟨k, hk⟩ := even_card_symmDiff (iff_of_false
      (Nat.not_even_iff_odd.mpr (odd_card_basisSupport hB.2.2.1 hx₁sp))
      (Nat.not_even_iff_odd.mpr (odd_card_basisSupport hB.2.2.1 hx₂sp))); ⟨k, by omega⟩
  have hTx₁_sum : ∑ z ∈ Tx₁, z = x₁ := by
    rw [Finset.sum_union hTx₁_disj, Finset.sum_singleton, sum_symmDiff_eq_add,
      sum_basisSupport hB.2.2.1 hx₁sp, sum_basisSupport hB.2.2.1 hx₂sp, add_assoc,
      add_self_eq_zero, add_zero]
  have hx₁_spB' : x₁ ∈ affineSpan (ZMod 2) (B' : Set (AG2 n)) :=
    hB'basis.2.2.2 ▸ mem_affineSpan _ hx₁S
  refine ⟨hB'basis, hsdiff_eq, hx₁notB',
    (basisSupport_eq_iff hB'basis.2.2.1 hx₁_spB' Tx₁).mpr ⟨hTx₁_sub, hTx₁_odd, hTx₁_sum⟩,
    hsup_a, fun y hy ↦ ?_⟩
  have hyS : y ∈ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
  have hysp : y ∈ affineSpan (ZMod 2) (B : Set (AG2 n)) := hB.2.2.2 ▸ mem_affineSpan _ hyS
  rw [basisSupport_eq_iff (x := y) hB'basis.2.2.1 (hB'basis.2.2.2 ▸ mem_affineSpan _ hyS)]
  exact ⟨fun z hz ↦ Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨basisSupport_subset hB.2.2.1 hysp hz,
      Finset.notMem_singleton.mpr fun hza ↦ ha_other y hy (hza ▸ hz)⟩),
    odd_card_basisSupport hB.2.2.1 hysp, sum_basisSupport hB.2.2.1 hysp⟩

end Papers.arxiv_2501_11173
