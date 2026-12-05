module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weixi Chen, Mee Seong Im, Mikhail Khovanov,
   Catherine Lillja, Nicolas Rugo, "Pairs of eventually constant maps and nilpotent pairs",
   arXiv:2512.03367 (v1), https://arxiv.org/abs/2512.03367v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2512_03367.BalancedBijection
public import Papers.arxiv_2512_03367.FiniteFieldPairCounts
public import Papers.arxiv_2512_03367.QuadrupleInvolution

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Main Enumeration and Nilpotent-Pair Probabilities

This module formalizes the constructive wedge-union main bijection, closed finite-field formula,
uniform probability limit, and balanced-vector probability from Section 3.3 of `arXiv:2512.03367v1`
under standard Lean axioms:

- **Wedge union and constructive main bijection**: `WedgeUnion`,
  `natCard_wedgeUnion`, `nilpotentPairQuadrupleSumHomPairEquiv`, and the constructive bijection
  `homPairWedgeEquivNilpotentPairProd` over any field $K$ (finite or infinite) establishing
  $\mathrm{Hom}_K(V, W) \times \mathrm{Hom}_K(W, V) \times (V \cup_0 W) \simeq
  \mathcal{N}(V, W) \times V \times W$.
- **Closed finite-field cardinality formulas**:
  `natCard_nilpotentPair_mul_pow_eq`, `natCard_nilpotentPair_cast_rat_eq`,
  `natCard_nilpotentPair_eq_closed`, and `natCard_nilpotentPair_eq_one_of_subsingleton`.
- **Uniform nilpotent-pair probability and $n \to \infty$ limit**:
  `probNilpotentPair`, `probNilpotentPair_eq_div`, `probNilpotentPair_eq_zpow`, and
  `tendsto_probNilpotentPair_fin_atTop` showing convergence to $q^{-m} = 1/|V|$, coinciding with
  `probNilpotentEnd`.
- **Balanced-vector conditional probability**: `probBalancedVector`,
  `probBalancedVector_eq`, rational rewrites, comparisons with $1/2$ across $m < n$, $m = n$, and
  $n < m$, and asymptotic limits.

## Main declarations

- `Papers.arxiv_2512_03367.WedgeUnion`, `Papers.arxiv_2512_03367.natCard_wedgeUnion`,
  `Papers.arxiv_2512_03367.nilpotentPairQuadrupleSumHomPairEquiv`,
  `Papers.arxiv_2512_03367.homPairWedgeEquivNilpotentPairProd`
- `Papers.arxiv_2512_03367.natCard_nilpotentPair_mul_pow_eq`,
  `Papers.arxiv_2512_03367.natCard_nilpotentPair_cast_rat_eq`,
  `Papers.arxiv_2512_03367.natCard_nilpotentPair_eq_closed`
- `Papers.arxiv_2512_03367.probNilpotentPair`,
  `Papers.arxiv_2512_03367.probNilpotentPair_eq_div`,
  `Papers.arxiv_2512_03367.probNilpotentPair_eq_zpow`,
  `Papers.arxiv_2512_03367.tendsto_probNilpotentPair_fin_atTop`
- `Papers.arxiv_2512_03367.probBalancedVector`,
  `Papers.arxiv_2512_03367.probBalancedVector_eq`,
  `Papers.arxiv_2512_03367.one_half_lt_probBalancedVector_of_lt`,
  `Papers.arxiv_2512_03367.probBalancedVector_le_one_half_of_lt`

## Source correspondence

Corresponds to Section 3.3 (`\label{subsection_nilp_pairs_bal_finite_field}`, lines 814--935) of
`arXiv:2512.03367v1` (`main.tex`):
- Theorem 3.17: `WedgeUnion`,
  `nilpotentPairQuadrupleSumHomPairEquiv`, `homPairWedgeEquivNilpotentPairProd`,
  `natCard_nilpotentPair_mul_pow_eq`, `natCard_nilpotentPair_cast_rat_eq`,
  `natCard_nilpotentPair_eq_closed`.
- Corollary 3.18: `probNilpotentPair`,
  `probNilpotentPair_eq_div`, `probNilpotentPair_eq_zpow`, `tendsto_probNilpotentPair_fin_atTop`.
- Remark 3.19 (lines 908--935): `probBalancedVector`, `probBalancedVector_eq`,
  `probBalancedVector_eq_inv_add_sub`, `probBalancedVector_eq_inv_one_add`,
  `probBalancedVector_eq_of_finrank_eq`, `one_half_lt_probBalancedVector_of_lt`,
  `probBalancedVector_lt_one_half_of_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

private lemma natCard_space_eq_pow_me {K U : Type*} [Field K] [Fintype K] [AddCommGroup U]
    [Module K U] [FiniteDimensional K U] :
    Nat.card U = Fintype.card K ^ Module.finrank K U := by
  rw [Nat.card_congr (Module.finBasis K U).equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_fin]

private lemma natCard_linearMap_eq_pow_me {K X Y : Type*} [Field K] [Fintype K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] :
    Nat.card (X →ₗ[K] Y) = Fintype.card K ^ (Module.finrank K X * Module.finrank K Y) := by
  let e : (X →ₗ[K] Y) ≃ₗ[K] Matrix (Fin (Module.finrank K Y)) (Fin (Module.finrank K X)) K :=
    LinearMap.toMatrix (Module.finBasis K X) (Module.finBasis K Y)
  let ec : Matrix (Fin (Module.finrank K Y)) (Fin (Module.finrank K X)) K ≃
      (Fin (Module.finrank K Y) × Fin (Module.finrank K X) → K) :=
    (Equiv.curry _ _ _).symm
  rw [Nat.card_congr (e.toEquiv.trans ec), Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_fin, Nat.card_fin, mul_comm]

private lemma natCard_homPair_eq_pow_me {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card ((V →ₗ[K] W) × (W →ₗ[K] V)) =
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) := by
  rw [Nat.card_prod, natCard_linearMap_eq_pow_me, natCard_linearMap_eq_pow_me, ← pow_add]
  exact congrArg (Fintype.card K ^ ·) (by ring)

/-! ### Wedge Union and Constructive Main Bijection -/

section WedgeAndMainBijection

/-- Wedge union $V \cup_0 W = \{(v, w) \in V \times W \mid v = 0 \lor w = 0\}$ along the zero
vectors of $V$ and $W$. -/
abbrev WedgeUnion (V W : Type*) [Zero V] [Zero W] :=
  {p : V × W // p.1 = 0 ∨ p.2 = 0}

/-- Constructive equivalence $V \oplus W \simeq (V \cup_0 W) \oplus \mathrm{Unit}$ collapsing
`Sum.inl (0 : V)` and `Sum.inr (0 : W)` into the glued zero vector `⟨(0, 0), Or.inl rfl⟩` and
sending `Sum.inl (0 : V)` to `Sum.inr ()`. -/
noncomputable def sumEquivWedgeUnionSumUnit (V W : Type*) [Zero V] [Zero W] :
    V ⊕ W ≃ WedgeUnion V W ⊕ Unit where
  toFun := by
    classical
    exact fun s ↦ match s with
      | Sum.inl v => if _ : v = 0 then Sum.inr () else Sum.inl ⟨(v, 0), Or.inr rfl⟩
      | Sum.inr w => Sum.inl ⟨(0, w), Or.inl rfl⟩
  invFun := by
    classical
    exact fun s ↦ match s with
      | Sum.inr () => Sum.inl 0
      | Sum.inl ⟨⟨v, w⟩, _⟩ =>
        if _ : v = 0 then Sum.inr w else Sum.inl v
  left_inv s := by
    classical
    rcases s with v | w
    · dsimp only
      split_ifs with hv
      · simp [hv]
      · simp [hv]
    · dsimp only
      simp
  right_inv s := by
    classical
    rcases s with ⟨⟨v, w⟩, h⟩ | ⟨⟩
    · dsimp only at h ⊢
      by_cases hv0 : v = 0
      · subst hv0
        simp
      · have hw0 : w = 0 := by
          rcases h with hv | hw
          · exact absurd hv hv0
          · exact hw
        subst hw0
        simp [hv0]
    · simp

/-- `sumEquivWedgeUnionSumUnit` maps `Sum.inl 0` to `Sum.inr ()`. -/
@[simp, grind =]
theorem sumEquivWedgeUnionSumUnit_inl_zero (V W : Type*) [Zero V] [Zero W] :
    sumEquivWedgeUnionSumUnit V W (Sum.inl 0) = Sum.inr () := by
  classical
  simp [sumEquivWedgeUnionSumUnit]

/-- Cardinality of the wedge union $V \cup_0 W$: $|V \cup_0 W| = |V| + |W| - 1$ for finite $V$ and
$W$ with zero elements. -/
theorem natCard_wedgeUnion (V W : Type*) [Zero V] [Zero W] [Finite V] [Finite W] :
    Nat.card (WedgeUnion V W) = Nat.card V + Nat.card W - 1 := by
  have : Nonempty V := ⟨0⟩
  have : Nonempty W := ⟨0⟩
  have : Finite (WedgeUnion V W) := Subtype.finite
  have hcard := Nat.card_congr (sumEquivWedgeUnionSumUnit V W)
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  rw [Nat.card_sum, Nat.card_sum, hunit] at hcard
  have hV : 1 ≤ Nat.card V := Nat.card_pos
  omega

private def cancelToFun {A B C : Type*} (e : A ⊕ C ≃ B ⊕ C)
    (hinr : ∀ c : C, e (Sum.inr c) = Sum.inr c) (a : A) : B :=
  match h : e (Sum.inl a) with
  | Sum.inl b => b
  | Sum.inr c => False.elim (by
      have h1 : e (Sum.inl a) = e (Sum.inr c) := h.trans (hinr c).symm
      cases e.injective h1)

private lemma eq_inl_cancelToFun {A B C : Type*} (e : A ⊕ C ≃ B ⊕ C)
    (hinr : ∀ c : C, e (Sum.inr c) = Sum.inr c) (a : A) :
    e (Sum.inl a) = Sum.inl (cancelToFun e hinr a) := by
  have heq : ∃ b : B, e (Sum.inl a) = Sum.inl b := by
    cases h : e (Sum.inl a) with
    | inl b => exact ⟨b, rfl⟩
    | inr c =>
      exfalso
      have h1 : e (Sum.inl a) = e (Sum.inr c) := h.trans (hinr c).symm
      cases e.injective h1
  obtain ⟨b, hb⟩ := heq
  rw [hb]
  congr 1
  dsimp [cancelToFun]
  split
  next b' hb' =>
    have hbb' : Sum.inl b = Sum.inl b' := hb.symm.trans hb'
    exact Sum.inl.inj hbb'
  next c hc =>
    exfalso
    have hbc : Sum.inl b = Sum.inr c := hb.symm.trans hc
    cases hbc

/-- Constructive cancellation lemma on disjoint sums: any equivalence `e : A ⊕ C ≃ B ⊕ C`
fixing `Sum.inr` restricts to an equivalence `A ≃ B` without finiteness or `Classical`. -/
def cancelSumRightOfInr {A B C : Type*} (e : A ⊕ C ≃ B ⊕ C)
    (hinr : ∀ c : C, e (Sum.inr c) = Sum.inr c) : A ≃ B where
  toFun := cancelToFun e hinr
  invFun := cancelToFun e.symm fun c ↦ (e.symm_apply_eq).mpr (hinr c).symm
  left_inv a := by
    have h1 := eq_inl_cancelToFun e hinr a
    have h2 := eq_inl_cancelToFun e.symm (fun c ↦ (e.symm_apply_eq).mpr (hinr c).symm)
      (cancelToFun e hinr a)
    rw [← h1, Equiv.symm_apply_apply] at h2
    exact Sum.inl.inj h2.symm
  right_inv b := by
    have h1 := eq_inl_cancelToFun e.symm (fun c ↦ (e.symm_apply_eq).mpr (hinr c).symm) b
    have h2 := eq_inl_cancelToFun e hinr
      (cancelToFun e.symm (fun c ↦ (e.symm_apply_eq).mpr (hinr c).symm) b)
    rw [← h1, Equiv.apply_symm_apply] at h2
    exact Sum.inl.inj h2.symm

section MainBijection

variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

private noncomputable def nilpotentProdSplitFourEquiv :
    (NilpotentPair K V W × V × W) ≃
      ((BalancedQuadruple K V W ⊕
          {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
            IsNilpotentPair q.1 q.2.1 ∧ IsBalanced q.1 q.2.1 q.2.2.1 ∧
              IsUnbalanced q.2.1 q.1 q.2.2.2}) ⊕
        ({q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
            IsNilpotentPair q.1 q.2.1 ∧ IsUnbalanced q.1 q.2.1 q.2.2.1 ∧
              IsBalanced q.2.1 q.1 q.2.2.2} ⊕
          UnbalancedQuadruple K V W)) where
  toFun p := by
    classical
    exact if hv : IsBalanced p.1.1.1 p.1.1.2 p.2.1 then
      if hw : IsBalanced p.1.1.2 p.1.1.1 p.2.2 then
        Sum.inl (Sum.inl ⟨(p.1.1.1, p.1.1.2, p.2.1, p.2.2), p.1.2, hv, hw⟩)
      else
        Sum.inl (Sum.inr ⟨(p.1.1.1, p.1.1.2, p.2.1, p.2.2), p.1.2, hv,
          (not_isBalanced_iff_isUnbalanced (isNilpotentPair_comm.mp p.1.2)).mp hw⟩)
    else
      if hw : IsBalanced p.1.1.2 p.1.1.1 p.2.2 then
        Sum.inr (Sum.inl ⟨(p.1.1.1, p.1.1.2, p.2.1, p.2.2), p.1.2,
          (not_isBalanced_iff_isUnbalanced p.1.2).mp hv, hw⟩)
      else
        Sum.inr (Sum.inr ⟨(p.1.1.1, p.1.1.2, p.2.1, p.2.2), p.1.2,
          (not_isBalanced_iff_isUnbalanced p.1.2).mp hv,
          (not_isBalanced_iff_isUnbalanced (isNilpotentPair_comm.mp p.1.2)).mp hw⟩)
  invFun s := match s with
    | Sum.inl (Sum.inl q) => (⟨(q.1.1, q.1.2.1), q.2.1⟩, q.1.2.2.1, q.1.2.2.2)
    | Sum.inl (Sum.inr q) => (⟨(q.1.1, q.1.2.1), q.2.1⟩, q.1.2.2.1, q.1.2.2.2)
    | Sum.inr (Sum.inl q) => (⟨(q.1.1, q.1.2.1), q.2.1⟩, q.1.2.2.1, q.1.2.2.2)
    | Sum.inr (Sum.inr q) => (⟨(q.1.1, q.1.2.1), q.2.1⟩, q.1.2.2.1, q.1.2.2.2)
  left_inv p := by
    classical
    rcases p with ⟨⟨⟨f, g⟩, hnil⟩, v, w⟩
    dsimp only
    split_ifs <;> rfl
  right_inv s := by
    classical
    rcases s with (⟨⟨f, g, v, w⟩, hnil, hv, hw⟩ | ⟨⟨f, g, v, w⟩, hnil, hv, hw⟩) |
        (⟨⟨f, g, v, w⟩, hnil, hv, hw⟩ | ⟨⟨f, g, v, w⟩, hnil, hv, hw⟩)
    · dsimp only; rw [dite_eq_left hv, dite_eq_left hw]
    · dsimp only
      have hnw : ¬ IsBalanced g f w :=
        (not_isBalanced_iff_isUnbalanced (isNilpotentPair_comm.mp hnil)).mpr hw
      rw [dite_eq_left hv, dite_eq_right hnw]
    · dsimp only
      have hnv : ¬ IsBalanced f g v := (not_isBalanced_iff_isUnbalanced hnil).mpr hv
      rw [dite_eq_right hnv, dite_eq_left hw]
    · dsimp only
      have hnv : ¬ IsBalanced f g v := (not_isBalanced_iff_isUnbalanced hnil).mpr hv
      have hnw : ¬ IsBalanced g f w :=
        (not_isBalanced_iff_isUnbalanced (isNilpotentPair_comm.mp hnil)).mpr hw
      rw [dite_eq_right hnv, dite_eq_right hnw]

private noncomputable def leftBalancedQuadPairEquiv :
    (BalancedQuadruple K V W ⊕
      {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
        IsNilpotentPair q.1 q.2.1 ∧ IsBalanced q.1 q.2.1 q.2.2.1 ∧
          IsUnbalanced q.2.1 q.1 q.2.2.2}) ≃
      (BalancedTriple K V W × W) where
  toFun s := match s with
    | Sum.inl q => (⟨(q.1.1, q.1.2.1, q.1.2.2.1), q.2.1, q.2.2.1⟩, q.1.2.2.2)
    | Sum.inr q => (⟨(q.1.1, q.1.2.1, q.1.2.2.1), q.2.1, q.2.2.1⟩, q.1.2.2.2)
  invFun tw := by
    classical
    exact if hw : IsBalanced tw.1.1.2.1 tw.1.1.1 tw.2 then
      Sum.inl ⟨(tw.1.1.1, tw.1.1.2.1, tw.1.1.2.2, tw.2), tw.1.2.1, tw.1.2.2, hw⟩
    else
      Sum.inr ⟨(tw.1.1.1, tw.1.1.2.1, tw.1.1.2.2, tw.2), tw.1.2.1, tw.1.2.2,
        (not_isBalanced_iff_isUnbalanced (isNilpotentPair_comm.mp tw.1.2.1)).mp hw⟩
  left_inv s := by
    classical
    rcases s with ⟨⟨f, g, v, w⟩, hnil, hv, hw⟩ | ⟨⟨f, g, v, w⟩, hnil, hv, hw⟩
    · dsimp only; rw [dite_eq_left hw]
    · dsimp only
      have hnw : ¬ IsBalanced g f w :=
        (not_isBalanced_iff_isUnbalanced (isNilpotentPair_comm.mp hnil)).mpr hw
      rw [dite_eq_right hnw]
  right_inv tw := by
    classical
    rcases tw with ⟨⟨⟨f, g, v⟩, hnil, hv⟩, w⟩
    dsimp only
    split_ifs <;> rfl

private noncomputable def rightBalancedQuadPairEquiv :
    (BalancedQuadruple K V W ⊕
      {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
        IsNilpotentPair q.1 q.2.1 ∧ IsUnbalanced q.1 q.2.1 q.2.2.1 ∧
          IsBalanced q.2.1 q.1 q.2.2.2}) ≃
      (BalancedTripleRight K V W × V) where
  toFun s := match s with
    | Sum.inl q => (⟨(q.1.1, q.1.2.1, q.1.2.2.2), q.2.1, q.2.2.2⟩, q.1.2.2.1)
    | Sum.inr q => (⟨(q.1.1, q.1.2.1, q.1.2.2.2), q.2.1, q.2.2.2⟩, q.1.2.2.1)
  invFun tv := by
    classical
    exact if hv : IsBalanced tv.1.1.1 tv.1.1.2.1 tv.2 then
      Sum.inl ⟨(tv.1.1.1, tv.1.1.2.1, tv.2, tv.1.1.2.2), tv.1.2.1, hv, tv.1.2.2⟩
    else
      Sum.inr ⟨(tv.1.1.1, tv.1.1.2.1, tv.2, tv.1.1.2.2), tv.1.2.1,
        (not_isBalanced_iff_isUnbalanced tv.1.2.1).mp hv, tv.1.2.2⟩
  left_inv s := by
    classical
    rcases s with ⟨⟨f, g, v, w⟩, hnil, hv, hw⟩ | ⟨⟨f, g, v, w⟩, hnil, hv, hw⟩
    · dsimp only; rw [dite_eq_left hv]
    · dsimp only
      have hnv : ¬ IsBalanced f g v := (not_isBalanced_iff_isUnbalanced hnil).mpr hv
      rw [dite_eq_right hnv]
  right_inv tv := by
    classical
    rcases tv with ⟨⟨⟨f, g, w⟩, hnil, hw⟩, v⟩
    dsimp only
    split_ifs <;> rfl

/-- Intermediate bijection between the disjoint sum
$(\mathcal{N}(V, W) \times V \times W) \sqcup (\mathrm{Hom}(V, W) \times \mathrm{Hom}(W, V))$ and
$(\mathrm{Hom}(V, W) \times \mathrm{Hom}(W, V)) \times (V \oplus W)$,
mapping `Sum.inr fg` specifically to `(fg, Sum.inl (0 : V))` so that the extra copy of
$\mathrm{Hom}(V, W) \times \mathrm{Hom}(W, V)$ can be cancelled constructively. -/
noncomputable def nilpotentPairQuadrupleSumHomPairEquiv :
    (NilpotentPair K V W × V × W) ⊕ ((V →ₗ[K] W) × (W →ₗ[K] V)) ≃
      ((V →ₗ[K] W) × (W →ₗ[K] V)) × (V ⊕ W) :=
  let e1 : (NilpotentPair K V W × V × W) ⊕ ((V →ₗ[K] W) × (W →ₗ[K] V)) ≃
      ((BalancedQuadruple K V W ⊕
          {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
            IsNilpotentPair q.1 q.2.1 ∧ IsBalanced q.1 q.2.1 q.2.2.1 ∧
              IsUnbalanced q.2.1 q.1 q.2.2.2}) ⊕
        ({q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
            IsNilpotentPair q.1 q.2.1 ∧ IsUnbalanced q.1 q.2.1 q.2.2.1 ∧
              IsBalanced q.2.1 q.1 q.2.2.2} ⊕
          (UnbalancedQuadruple K V W ⊕ BalancedTripleRight K V W))) :=
    (Equiv.sumCongr (nilpotentProdSplitFourEquiv K V W)
        (balancedTripleRightEquivHomPair K V W).symm).trans
      { toFun
          | Sum.inl (Sum.inl a) => Sum.inl a
          | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl b)
          | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inl c))
          | Sum.inr d => Sum.inr (Sum.inr (Sum.inr d))
        invFun
          | Sum.inl a => Sum.inl (Sum.inl a)
          | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr (Sum.inl b))
          | Sum.inr (Sum.inr (Sum.inl c)) => Sum.inl (Sum.inr (Sum.inr c))
          | Sum.inr (Sum.inr (Sum.inr d)) => Sum.inr d
        left_inv := by rintro ((_ | (_ | _)) | _) <;> rfl
        right_inv := by rintro (_ | (_ | (_ | _))) <;> rfl }
  let e2 : ((BalancedQuadruple K V W ⊕
          {q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
            IsNilpotentPair q.1 q.2.1 ∧ IsBalanced q.1 q.2.1 q.2.2.1 ∧
              IsUnbalanced q.2.1 q.1 q.2.2.2}) ⊕
        ({q : (V →ₗ[K] W) × (W →ₗ[K] V) × V × W //
            IsNilpotentPair q.1 q.2.1 ∧ IsUnbalanced q.1 q.2.1 q.2.2.1 ∧
              IsBalanced q.2.1 q.1 q.2.2.2} ⊕
          (UnbalancedQuadruple K V W ⊕ BalancedTripleRight K V W))) ≃
      (BalancedTripleRight K V W × V) ⊕ (BalancedTriple K V W × W) :=
    { toFun := fun s ↦ match s with
        | Sum.inl p => Sum.inr (leftBalancedQuadPairEquiv K V W p)
        | Sum.inr (Sum.inl q) => Sum.inl (rightBalancedQuadPairEquiv K V W (Sum.inr q))
        | Sum.inr (Sum.inr r) =>
          Sum.inl (rightBalancedQuadPairEquiv K V W
            (Sum.inl ((balancedQuadrupleEquivSum K V W).symm r)))
      invFun := fun t ↦ match t with
        | Sum.inl p =>
          match (rightBalancedQuadPairEquiv K V W).symm p with
          | Sum.inl b => Sum.inr (Sum.inr (balancedQuadrupleEquivSum K V W b))
          | Sum.inr q => Sum.inr (Sum.inl q)
        | Sum.inr p => Sum.inl ((leftBalancedQuadPairEquiv K V W).symm p)
      left_inv := fun s ↦ by
        rcases s with p | (q | r)
        · simp
        · dsimp only
          have hq : (rightBalancedQuadPairEquiv K V W).symm
              (rightBalancedQuadPairEquiv K V W (Sum.inr q)) = Sum.inr q :=
            (rightBalancedQuadPairEquiv K V W).symm_apply_apply (Sum.inr q)
          rw [hq]
        · dsimp only
          have hr : (rightBalancedQuadPairEquiv K V W).symm
              (rightBalancedQuadPairEquiv K V W
                (Sum.inl ((balancedQuadrupleEquivSum K V W).symm r))) =
              Sum.inl ((balancedQuadrupleEquivSum K V W).symm r) :=
            (rightBalancedQuadPairEquiv K V W).symm_apply_apply _
          rw [hr]
          dsimp only
          rw [(balancedQuadrupleEquivSum K V W).apply_symm_apply]
      right_inv := fun t ↦ by
        rcases t with p | p
        · dsimp only
          cases h : (rightBalancedQuadPairEquiv K V W).symm p with
          | inl b =>
            dsimp only
            rw [Equiv.symm_apply_apply, ← h, Equiv.apply_symm_apply]
          | inr q =>
            dsimp only
            rw [← h, Equiv.apply_symm_apply]
        · simp }
  let e3 : (BalancedTripleRight K V W × V) ⊕ (BalancedTriple K V W × W) ≃
      ((V →ₗ[K] W) × (W →ₗ[K] V)) × (V ⊕ W) :=
    (Equiv.sumCongr
        (Equiv.prodCongr (balancedTripleRightEquivHomPair K V W) (Equiv.refl V))
        (Equiv.prodCongr (balancedTripleEquivHomPair K V W) (Equiv.refl W))).trans
      (Equiv.prodSumDistrib ((V →ₗ[K] W) × (W →ₗ[K] V)) V W).symm
  (e1.trans e2).trans e3

/-- Evaluation of `nilpotentPairQuadrupleSumHomPairEquiv` on the extra right summand `Sum.inr fg`
produces `(fg, Sum.inl (0 : V))` cleanly with no case splitting. -/
@[simp, grind =]
theorem nilpotentPairQuadrupleSumHomPairEquiv_inr (fg : (V →ₗ[K] W) × (W →ₗ[K] V)) :
    nilpotentPairQuadrupleSumHomPairEquiv K V W (Sum.inr fg) = (fg, Sum.inl 0) := by
  let t : BalancedTripleRight K V W := (balancedTripleRightEquivHomPair K V W).symm fg
  let b := (balancedQuadrupleEquivSum K V W).symm (Sum.inr t)
  have hb : b = ⟨(t.1.1, t.1.2.1, 0, t.1.2.2), t.2.1, isBalanced_zero t.1.1 t.1.2.1, t.2.2⟩ :=
    balancedQuadrupleEquivSum_symm_inr t
  have h2 : rightBalancedQuadPairEquiv K V W (Sum.inl b) = (t, (0 : V)) := by
    rw [hb]; rfl
  change (Equiv.prodSumDistrib ((V →ₗ[K] W) × (W →ₗ[K] V)) V W).symm
    (Sum.inl (balancedTripleRightEquivHomPair K V W
      (rightBalancedQuadPairEquiv K V W (Sum.inl b)).1,
      (rightBalancedQuadPairEquiv K V W (Sum.inl b)).2)) = (fg, Sum.inl 0)
  rw [h2]
  simp [t]

/-- Constructive two-space nilpotent-pair bijection over **any** field $K$
(finite or infinite) and finite-dimensional $K$-vector spaces $V$ and $W$:
$\mathrm{Hom}_K(V, W) \times \mathrm{Hom}_K(W, V) \times (V \cup_0 W) \simeq
\mathcal{N}(V, W) \times V \times W$. -/
noncomputable def homPairWedgeEquivNilpotentPairProd :
    ((V →ₗ[K] W) × (W →ₗ[K] V) × WedgeUnion V W) ≃ (NilpotentPair K V W × V × W) :=
  let H := (V →ₗ[K] W) × (W →ₗ[K] V)
  let eDist : H × (WedgeUnion V W ⊕ Unit) ≃ (H × WedgeUnion V W) ⊕ H :=
    (Equiv.prodSumDistrib H (WedgeUnion V W) Unit).trans
      (Equiv.sumCongr (Equiv.refl _) (Equiv.prodPUnit H))
  let eLeft : ((H × WedgeUnion V W) ⊕ H) ≃ (H × (V ⊕ W)) :=
    eDist.symm.trans (Equiv.prodCongr (Equiv.refl H) (sumEquivWedgeUnionSumUnit V W).symm)
  let eFull : (H × WedgeUnion V W) ⊕ H ≃ (NilpotentPair K V W × V × W) ⊕ H :=
    eLeft.trans (nilpotentPairQuadrupleSumHomPairEquiv K V W).symm
  let hinr : ∀ fg : H, eFull (Sum.inr fg) = Sum.inr fg := fun fg ↦ by
    apply (nilpotentPairQuadrupleSumHomPairEquiv K V W).injective
    dsimp only [eFull, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    have hs : eLeft (Sum.inr fg) = (fg, Sum.inl 0) := by
      have h0 : (sumEquivWedgeUnionSumUnit V W).symm (Sum.inr ()) = Sum.inl (0 : V) := by
        apply (sumEquivWedgeUnionSumUnit V W).injective
        simp [sumEquivWedgeUnionSumUnit_inl_zero V W]
      simp [eLeft, eDist, h0]
    rw [hs]
    exact (nilpotentPairQuadrupleSumHomPairEquiv_inr K V W fg).symm
  let eCancel := cancelSumRightOfInr eFull hinr
  (Equiv.prodAssoc (V →ₗ[K] W) (W →ₗ[K] V) (WedgeUnion V W)).symm.trans eCancel

end MainBijection

section FiniteFieldClosedFormula

/-- Cleared-denominator finite-field nilpotent-pair identity, valid unconditionally for all
finite fields $K$ and finite-dimensional $K$-vector spaces $V, W$ (including zero-dimensional):
$|\mathcal{N}(V, W)| \cdot q^{m + n} = q^{2mn}(q^m + q^n - 1)$. -/
theorem natCard_nilpotentPair_mul_pow_eq (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Nat.card (NilpotentPair K V W) * Fintype.card K ^ (Module.finrank K V + Module.finrank K W) =
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) *
        (Fintype.card K ^ Module.finrank K V + Fintype.card K ^ Module.finrank K W - 1) := by
  have : Finite V := Module.finite_of_finite K
  have : Finite W := Module.finite_of_finite K
  have hcard := Nat.card_congr (homPairWedgeEquivNilpotentPairProd K V W)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    natCard_wedgeUnion, natCard_space_eq_pow_me (K := K) (U := V),
    natCard_space_eq_pow_me (K := K) (U := W)] at hcard
  have hhom : Nat.card (V →ₗ[K] W) * Nat.card (W →ₗ[K] V) =
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) := by
    rw [← Nat.card_prod]
    exact natCard_homPair_eq_pow_me (K := K) (V := V) (W := W)
  rw [← mul_assoc (Nat.card (V →ₗ[K] W)) (Nat.card (W →ₗ[K] V)), hhom, ← pow_add,
    mul_assoc] at hcard
  rw [mul_assoc]
  convert hcard.symm using 2

/-- Unconditional rational closed formula for $|\mathcal{N}(V, W)|$ over any finite field $K$,
using integer powers `zpow` so that it holds for all $m, n \in \mathbb{N}$ including $m = 0$ or
$n = 0$. -/
theorem natCard_nilpotentPair_cast_rat_eq (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    (Nat.card (NilpotentPair K V W) : ℚ) =
      (Fintype.card K : ℚ) ^
          (2 * (Module.finrank K V : ℤ) * Module.finrank K W -
            Module.finrank K V - Module.finrank K W) *
        ((Fintype.card K : ℚ) ^ Module.finrank K V +
          (Fintype.card K : ℚ) ^ Module.finrank K W - 1) := by
  let q : ℚ := Fintype.card K
  let m := Module.finrank K V
  let n := Module.finrank K W
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (natCard_nilpotentPair_mul_pow_eq K V W)
  have h1 : 1 ≤ Fintype.card K ^ m + Fintype.card K ^ n :=
    le_add_of_le_of_nonneg (Nat.one_le_pow m _ Fintype.card_pos) (Nat.zero_le _)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub h1, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hnat
  have hpow_ne : q ^ (m + n) ≠ 0 := pow_ne_zero _ hq
  have hdiv : (Nat.card (NilpotentPair K V W) : ℚ) =
      (q ^ (2 * m * n) * (q ^ m + q ^ n - 1)) / q ^ (m + n) :=
    eq_div_of_mul_eq hpow_ne hnat
  rw [hdiv, mul_comm (q ^ (2 * m * n)), mul_div_assoc, mul_comm (q ^ m + q ^ n - 1),
    ← zpow_natCast q (2 * m * n), ← zpow_natCast q (m + n), ← zpow_sub₀ hq]
  have hexp : ((2 * m * n : ℕ) : ℤ) - ((m + n : ℕ) : ℤ) =
      2 * (m : ℤ) * n - m - n := by
    push_cast
    ring
  rw [hexp]

/-- Guarded natural-number closed formula for $|\mathcal{N}(V, W)|$ when both $V$ and $W$ are
nontrivial ($m, n \ge 1$, ensuring $m + n \le 2mn$ without natural-number subtraction truncation):
$|\mathcal{N}(V, W)| = q^{2mn - m - n}(q^m + q^n - 1)$. -/
theorem natCard_nilpotentPair_eq_closed (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W] :
    Nat.card (NilpotentPair K V W) =
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W -
          Module.finrank K V - Module.finrank K W) *
        (Fintype.card K ^ Module.finrank K V + Fintype.card K ^ Module.finrank K W - 1) := by
  have hm : 1 ≤ Module.finrank K V := Module.finrank_pos
  have hn : 1 ≤ Module.finrank K W := Module.finrank_pos
  have hexp :
      2 * Module.finrank K V * Module.finrank K W - Module.finrank K V - Module.finrank K W +
        (Module.finrank K V + Module.finrank K W) =
        2 * Module.finrank K V * Module.finrank K W := by
    have hmn : Module.finrank K V + Module.finrank K W ≤
        2 * Module.finrank K V * Module.finrank K W := by
      nlinarith
    omega
  have hmul := natCard_nilpotentPair_mul_pow_eq K V W
  have hrhs :
      Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) *
          (Fintype.card K ^ Module.finrank K V + Fintype.card K ^ Module.finrank K W - 1) =
        (Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W -
            Module.finrank K V - Module.finrank K W) *
          (Fintype.card K ^ Module.finrank K V + Fintype.card K ^ Module.finrank K W - 1)) *
        Fintype.card K ^ (Module.finrank K V + Module.finrank K W) := by
    have hr1 : Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W) =
        Fintype.card K ^ (2 * Module.finrank K V * Module.finrank K W -
            Module.finrank K V - Module.finrank K W) *
          Fintype.card K ^ (Module.finrank K V + Module.finrank K W) := by
      rw [← pow_add, hexp]
    rw [hr1]
    ring
  rw [hrhs] at hmul
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos Fintype.card_pos) hmul

/-- Boundary case for nilpotent-pair enumeration: when either $V$ or $W$ is trivial
(`Subsingleton`), there is a unique nilpotent pair $(0, 0)$. -/
theorem natCard_nilpotentPair_eq_one_of_subsingleton (K V W : Type*) [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (h : Subsingleton V ∨ Subsingleton W) :
    Nat.card (NilpotentPair K V W) = 1 := by
  rcases h with hV | hW
  · have : Subsingleton (V →ₗ[K] W) := inferInstance
    have : Subsingleton (W →ₗ[K] V) := inferInstance
    have : Subsingleton (NilpotentPair K V W) := inferInstance
    have : Nonempty (NilpotentPair K V W) := nonempty_nilpotentPair K V W
    exact Nat.card_unique
  · have : Subsingleton (V →ₗ[K] W) := inferInstance
    have : Subsingleton (W →ₗ[K] V) := inferInstance
    have : Subsingleton (NilpotentPair K V W) := inferInstance
    have : Nonempty (NilpotentPair K V W) := nonempty_nilpotentPair K V W
    exact Nat.card_unique

end FiniteFieldClosedFormula

end WedgeAndMainBijection

/-! ### Uniform Probability of a Nilpotent Pair and $n \to \infty$ Limit -/

section ProbabilityNilpotentPair

/-- Uniform probability that a randomly chosen pair $(f, g) \in \mathrm{Hom}_K(V, W) \times
\mathrm{Hom}_K(W, V)$ is nilpotent. -/
noncomputable def probNilpotentPair (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : ℚ :=
  (Nat.card (NilpotentPair K V W) : ℚ) /
    (Nat.card ((V →ₗ[K] W) × (W →ₗ[K] V)) : ℚ)

/-- Definitional unfolding of `probNilpotentPair`. -/
theorem probNilpotentPair_def (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :
    probNilpotentPair K V W =
      (Nat.card (NilpotentPair K V W) : ℚ) /
        (Nat.card ((V →ₗ[K] W) × (W →ₗ[K] V)) : ℚ) := by rfl

/-- Uniform probability that a uniformly random endomorphism $T \in \mathrm{End}_K(V)$ is
nilpotent. -/
noncomputable def probNilpotentEnd (K V : Type*) [Field K] [AddCommGroup V] [Module K V] : ℚ :=
  (Nat.card {T : Module.End K V // IsNilpotent T} : ℚ) / (Nat.card (Module.End K V) : ℚ)

/-- Definitional unfolding of `probNilpotentEnd`. -/
theorem probNilpotentEnd_def (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    probNilpotentEnd K V =
      (Nat.card {T : Module.End K V // IsNilpotent T} : ℚ) /
        (Nat.card (Module.End K V) : ℚ) := by rfl

/-- By the Fine--Herstein theorem, `probNilpotentEnd K V = q^{-m} = 1 / |V|`. -/
theorem probNilpotentEnd_eq (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    probNilpotentEnd K V = (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ)) ∧
      probNilpotentEnd K V = 1 / (Nat.card V : ℚ) := by
  let q : ℚ := Fintype.card K
  let m := Module.finrank K V
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [probNilpotentEnd_def, natCard_isNilpotent_end, natCard_linearMap_eq_pow_me (K := K),
    Nat.cast_pow, Nat.cast_pow]
  have h1 : q ^ (m * (m - 1)) / q ^ (m * m) = q ^ (-(m : ℤ)) := by
    rw [← zpow_natCast q (m * (m - 1)), ← zpow_natCast q (m * m), ← zpow_sub₀ hq]
    have hexp : ((m * (m - 1) : ℕ) : ℤ) - ((m * m : ℕ) : ℤ) = -(m : ℤ) := by
      cases m with
      | zero => rfl
      | succ k =>
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [hexp]
  have h2 : q ^ (-(m : ℤ)) = 1 / (Nat.card V : ℚ) := by
    rw [natCard_space_eq_pow_me (K := K), Nat.cast_pow, zpow_neg, zpow_natCast, one_div]
  exact ⟨h1, h1.trans h2⟩

/-- Fractional form of the uniform nilpotent-pair probability over any finite field $K$ and
finite-dimensional spaces $V, W$:
$\mathbb{P}((f, g) \in \mathcal{N}(V, W)) = (q^m + q^n - 1) / q^{m + n}$. -/
theorem probNilpotentPair_eq_div (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    probNilpotentPair K V W =
      ((Fintype.card K : ℚ) ^ Module.finrank K V +
          (Fintype.card K : ℚ) ^ Module.finrank K W - 1) /
        (Fintype.card K : ℚ) ^ (Module.finrank K V + Module.finrank K W) := by
  let q : ℚ := Fintype.card K
  let m := Module.finrank K V
  let n := Module.finrank K W
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [probNilpotentPair_def, natCard_homPair_eq_pow_me, natCard_nilpotentPair_cast_rat_eq,
    Nat.cast_pow]
  rw [← zpow_natCast q (2 * m * n), ← zpow_natCast q (m + n)]
  calc q ^ (2 * (m : ℤ) * n - m - n) * (q ^ m + q ^ n - 1) / q ^ (2 * m * n : ℤ)
      = (q ^ (2 * (m : ℤ) * n - m - n) / q ^ (2 * m * n : ℤ)) * (q ^ m + q ^ n - 1) := by ring
    _ = q ^ (-((m + n : ℕ) : ℤ)) * (q ^ m + q ^ n - 1) := by
        rw [← zpow_sub₀ hq]
        congr 2
        omega
    _ = (q ^ m + q ^ n - 1) / q ^ ((m + n : ℕ) : ℤ) := by
        rw [zpow_neg, inv_mul_eq_div]

/-- Negative-exponent form of the uniform nilpotent-pair probability:
$\mathbb{P}((f, g) \in \mathcal{N}(V, W)) = q^{-m} + q^{-n} - q^{-m-n}$. -/
theorem probNilpotentPair_eq_zpow (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    probNilpotentPair K V W =
      (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ)) +
        (Fintype.card K : ℚ) ^ (-(Module.finrank K W : ℤ)) -
        (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ) - (Module.finrank K W : ℤ)) := by
  let q : ℚ := Fintype.card K
  let m := Module.finrank K V
  let n := Module.finrank K W
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [probNilpotentPair_eq_div]
  change (q ^ m + q ^ n - 1) / q ^ (m + n) = q ^ (-(m : ℤ)) + q ^ (-(n : ℤ)) - q ^ (-(m : ℤ) - n)
  rw [← zpow_natCast q m, ← zpow_natCast q n, ← zpow_natCast q (m + n)]
  rw [sub_div, add_div]
  have h1 : q ^ (m : ℤ) / q ^ ((m + n : ℕ) : ℤ) = q ^ (-(n : ℤ)) := by
    rw [← zpow_sub₀ hq]; congr 1; omega
  have h2 : q ^ (n : ℤ) / q ^ ((m + n : ℕ) : ℤ) = q ^ (-(m : ℤ)) := by
    rw [← zpow_sub₀ hq]; congr 1; omega
  have h3 : 1 / q ^ ((m + n : ℕ) : ℤ) = q ^ (-(m : ℤ) - (n : ℤ)) := by
    rw [one_div, ← zpow_neg]; congr 1; omega
  rw [h1, h2, h3]
  ring

/-- Asymptotic limit of the nilpotent-pair probability: with $V$ fixed of dimension $m$ and
$W = K^n$, as $n \to \infty$, $\mathbb{P}((f, g) \in \mathcal{N}(V, K^n)) \to q^{-m} = 1/|V| =
\mathbb{P}(T \in \mathcal{N}(V))$. -/
theorem tendsto_probNilpotentPair_fin_atTop (K V : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Filter.Tendsto (fun n : ℕ ↦ (probNilpotentPair K V (Fin n → K) : ℝ))
      Filter.atTop (nhds ((Fintype.card K : ℝ) ^ (-(Module.finrank K V : ℤ)))) ∧
      (Fintype.card K : ℝ) ^ (-(Module.finrank K V : ℤ)) = 1 / (Nat.card V : ℝ) ∧
      (Fintype.card K : ℝ) ^ (-(Module.finrank K V : ℤ)) = (probNilpotentEnd K V : ℝ) := by
  let q : ℝ := Fintype.card K
  have hq1 : (1 : ℝ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have hinv_pos : 0 ≤ q⁻¹ := inv_nonneg.mpr (by positivity)
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  have ht0 : Filter.Tendsto (fun n : ℕ ↦ q⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_pos hinv_lt
  have hfn : ∀ n : ℕ, (probNilpotentPair K V (Fin n → K) : ℝ) =
      q ^ (-(Module.finrank K V : ℤ)) +
        q⁻¹ ^ n * (1 - q ^ (-(Module.finrank K V : ℤ))) := fun n ↦ by
    rw [probNilpotentPair_eq_zpow, Module.finrank_fin_fun]
    push_cast
    rw [sub_eq_add_neg (-((Module.finrank K V : ℤ))), zpow_add₀ (by positivity)]
    simp only [zpow_neg, zpow_natCast, inv_pow]
    ring
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (probNilpotentPair K V (Fin n → K) : ℝ))
      Filter.atTop (nhds (q ^ (-(Module.finrank K V : ℤ)))) := by
    simp_rw [hfn]
    have hmul := ht0.mul_const (1 - q ^ (-(Module.finrank K V : ℤ)))
    simpa using tendsto_const_nhds.add hmul
  refine ⟨hlim, ?_, ?_⟩
  · rw [natCard_space_eq_pow_me (K := K), Nat.cast_pow, zpow_neg, zpow_natCast, one_div]
  · have hp := (probNilpotentEnd_eq K V).1
    have hq_cast : (q ^ (-(Module.finrank K V : ℤ))) = ((probNilpotentEnd K V : ℚ) : ℝ) := by
      rw [hp]
      push_cast
      rfl
    exact hq_cast

end ProbabilityNilpotentPair

/-! ### Probability of a Balanced Vector -/

section ProbabilityBalancedVector

/-- Conditional probability that a uniformly random pair $(v, (f, g)) \in V \times
\mathcal{N}(V, W)$ has $v$ balanced for $(f, g)$. -/
noncomputable def probBalancedVector (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] : ℚ :=
  (Nat.card (BalancedTriple K V W) : ℚ) / (Nat.card (NilpotentPair K V W × V) : ℚ)

/-- Definitional unfolding of `probBalancedVector`. -/
theorem probBalancedVector_def (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] :
    probBalancedVector K V W =
      (Nat.card (BalancedTriple K V W) : ℚ) / (Nat.card (NilpotentPair K V W × V) : ℚ) := by
  rfl

/-- Closed rational formula for the balanced-vector probability: unconditionally for all finite
fields $K$ and finite-dimensional $V, W$ of dimensions $m, n$,
$\mathbb{P}(v \text{ is balanced}) = \frac{q^n}{q^m + q^n - 1}$. -/
theorem probBalancedVector_eq (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    probBalancedVector K V W =
      (Fintype.card K : ℚ) ^ Module.finrank K W /
        ((Fintype.card K : ℚ) ^ Module.finrank K V +
          (Fintype.card K : ℚ) ^ Module.finrank K W - 1) := by
  let q : ℚ := Fintype.card K
  let m := Module.finrank K V
  let n := Module.finrank K W
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq1 : (1 : ℚ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have hden : q ^ m + q ^ n - 1 ≠ 0 := by
    have hm1 : 1 ≤ q ^ m := one_le_pow₀ hq1.le
    have hn0 : 0 < q ^ n := pow_pos (by positivity) n
    linarith
  rw [probBalancedVector_def, Nat.card_prod, natCard_balancedTriple_eq,
    natCard_space_eq_pow_me (K := K) (U := V), Nat.cast_mul,
    natCard_nilpotentPair_cast_rat_eq, Nat.cast_pow, Nat.cast_pow]
  have hpow : q ^ (2 * m * n) =
      q ^ (2 * (m : ℤ) * n - m - n) * q ^ m * q ^ n := by
    have hmul_assoc : q ^ (2 * m * n) = q ^ ((2 * (m * n) : ℕ) : ℤ) := by
      rw [zpow_natCast, mul_assoc]
    rw [hmul_assoc, ← zpow_natCast q m, ← zpow_natCast q n,
      mul_assoc, ← zpow_add₀ hq, ← zpow_add₀ hq]
    have hexp : ((2 * (m * n) : ℕ) : ℤ) = (2 * (m : ℤ) * n - m - n) + ((m : ℤ) + n) := by
      push_cast
      ring
    rw [hexp]
  change q ^ (2 * m * n) /
      ((q ^ (2 * (m : ℤ) * n - m - n) * (q ^ m + q ^ n - 1)) * q ^ m) =
      q ^ n / (q ^ m + q ^ n - 1)
  have hzpow_ne : q ^ (2 * (m : ℤ) * n - m - n) ≠ 0 := zpow_ne_zero _ hq
  have hqm_ne : q ^ m ≠ 0 := pow_ne_zero _ hq
  rw [hpow]
  field_simp [hden, hzpow_ne, hqm_ne]

/-- First algebraic rewrite of `probBalancedVector`:
$\mathbb{P}(v \text{ is balanced}) = \frac{1}{q^{m - n} + 1 - q^{-n}}$. -/
theorem probBalancedVector_eq_inv_add_sub (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    probBalancedVector K V W =
      1 / ((Fintype.card K : ℚ) ^ ((Module.finrank K V : ℤ) - Module.finrank K W) + 1 -
        (Fintype.card K : ℚ) ^ (-(Module.finrank K W : ℤ))) := by
  let q : ℚ := Fintype.card K
  let m := Module.finrank K V
  let n := Module.finrank K W
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [probBalancedVector_eq]
  rw [div_eq_div_iff (by
    have hq1 : (1 : ℚ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
    have hm1 : 1 ≤ q ^ m := one_le_pow₀ hq1.le
    have hn0 : 0 < q ^ n := pow_pos (by positivity) n
    linarith) (by
    have hq1 : (1 : ℚ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
    have hqm : 0 < q ^ ((m : ℤ) - n) := zpow_pos (by positivity) _
    have hinv : q ^ (-(n : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
    linarith)]
  rw [one_mul, mul_sub, mul_add, mul_one, ← zpow_natCast q n, ← zpow_add₀ hq, ← zpow_add₀ hq]
  have e1 : (n : ℤ) + ((m : ℤ) - n) = m := by omega
  have e2 : (n : ℤ) + -(n : ℤ) = 0 := by omega
  rw [e1, e2, zpow_natCast, zpow_natCast, zpow_zero]

/-- Second algebraic rewrite of `probBalancedVector`:
$\mathbb{P}(v \text{ is balanced}) = \frac{1}{1 + q^{-n}(q^m - 1)}$. -/
theorem probBalancedVector_eq_inv_one_add (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    probBalancedVector K V W =
      1 / (1 + (Fintype.card K : ℚ) ^ (-(Module.finrank K W : ℤ)) *
        ((Fintype.card K : ℚ) ^ Module.finrank K V - 1)) := by
  let q : ℚ := Fintype.card K
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [probBalancedVector_eq_inv_add_sub]
  congr 1
  rw [mul_sub, mul_one, ← zpow_natCast q (Module.finrank K V), ← zpow_add₀ hq]
  have e : -(Module.finrank K W : ℤ) + Module.finrank K V =
      (Module.finrank K V : ℤ) - Module.finrank K W := by omega
  rw [e]
  ring

/-- Equal-dimension formula for `probBalancedVector`: when $m = n$,
$\mathbb{P}(v \text{ is balanced}) = \frac{1}{2 - q^{-m}}$, which strictly exceeds $1/2$. -/
theorem probBalancedVector_eq_of_finrank_eq (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hdim : Module.finrank K V = Module.finrank K W) :
    probBalancedVector K V W =
        1 / (2 - (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ))) ∧
      (1 / 2 : ℚ) < probBalancedVector K V W := by
  have heq : probBalancedVector K V W =
      1 / (2 - (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ))) := by
    rw [probBalancedVector_eq_inv_add_sub, hdim, sub_self, zpow_zero]
    ring_nf
  have hq1 : (1 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card (α := K)
  have hpos : 0 < (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ)) :=
    zpow_pos (by positivity) _
  have hle : (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1.le)
  have hlt : (1 / 2 : ℚ) < 1 / (2 - (Fintype.card K : ℚ) ^ (-(Module.finrank K V : ℤ))) := by
    rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    linarith
  exact ⟨heq, heq ▸ hlt⟩

/-- When $\dim_K V < \dim_K W$, $\mathbb{P}(v \text{ is balanced}) > 1/2$ over every finite field
$K$. -/
theorem one_half_lt_probBalancedVector_of_lt (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hmn : Module.finrank K V < Module.finrank K W) :
    (1 / 2 : ℚ) < probBalancedVector K V W := by
  cases nonempty_fintype K
  let q : ℚ := Fintype.card K
  have hq1 : (1 : ℚ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have hpow : q ^ Module.finrank K V < q ^ Module.finrank K W := pow_lt_pow_right₀ hq1 hmn
  have hden : 0 < q ^ Module.finrank K V + q ^ Module.finrank K W - 1 := by
    have hm1 : 1 ≤ q ^ Module.finrank K V := one_le_pow₀ hq1.le
    have hn0 : 0 < q ^ Module.finrank K W := pow_pos (by positivity) _
    linarith
  rw [probBalancedVector_eq, div_lt_div_iff₀ (by positivity) hden]
  linarith

/-- Non-strict bound when $\dim_K W < \dim_K V$: $\mathbb{P}(v \text{ is balanced}) \le 1/2$
(equality holds at $q = 2, m = 1, n = 0$ where $2^0 / (2^1 + 2^0 - 1) = 1/2$). -/
theorem probBalancedVector_le_one_half_of_lt (K V W : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hnm : Module.finrank K W < Module.finrank K V) :
    probBalancedVector K V W ≤ 1 / 2 := by
  cases nonempty_fintype K
  let q : ℚ := Fintype.card K
  have hq2 : (2 : ℚ) ≤ q := by
    dsimp [q]
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    exact_mod_cast this
  have hq1 : (1 : ℚ) < q := by linarith
  have hpow : q ^ Module.finrank K W + 1 ≤ q ^ Module.finrank K V := by
    have hdiff : q ^ (Module.finrank K W + 1) ≤ q ^ Module.finrank K V :=
      pow_le_pow_right₀ hq1.le hnm
    have hw1 : 1 ≤ q ^ Module.finrank K W := one_le_pow₀ hq1.le
    rw [pow_succ'] at hdiff
    nlinarith
  have hden : 0 < q ^ Module.finrank K V + q ^ Module.finrank K W - 1 := by
    have hw1 : 1 ≤ q ^ Module.finrank K W := one_le_pow₀ hq1.le
    linarith
  rw [probBalancedVector_eq, div_le_div_iff₀ hden (by positivity)]
  linarith

/-- Strict inequality $\mathbb{P}(v \text{ is balanced}) < 1/2$ when $\dim_K W < \dim_K V$ and
either $W \ne 0$, $|K| > 2$, or $2 \le \dim_K V$. -/
theorem probBalancedVector_lt_one_half_of_lt (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hnm : Module.finrank K W < Module.finrank K V)
    (hguard : 1 ≤ Module.finrank K W ∨ 2 < Fintype.card K ∨ 2 ≤ Module.finrank K V) :
    probBalancedVector K V W < 1 / 2 := by
  let q : ℚ := Fintype.card K
  have hq2 : (2 : ℚ) ≤ q := by
    dsimp [q]
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    exact_mod_cast this
  have hq1 : (1 : ℚ) < q := by linarith
  have hstrict : q ^ Module.finrank K W + 1 < q ^ Module.finrank K V := by
    rcases hguard with hw | hq | hm
    · have hpow : q ^ (Module.finrank K W + 1) ≤ q ^ Module.finrank K V :=
        pow_le_pow_right₀ hq1.le hnm
      have hw2 : 2 ≤ q ^ Module.finrank K W := by
        calc (2 : ℚ) = 2 ^ 1 := by ring
          _ ≤ q ^ 1 := pow_le_pow_left₀ (by norm_num) hq2 1
          _ ≤ q ^ Module.finrank K W := pow_le_pow_right₀ hq1.le hw
      rw [pow_succ'] at hpow
      nlinarith
    · have hq3 : (3 : ℚ) ≤ q := by
        dsimp [q]
        have : 3 ≤ Fintype.card K := hq
        exact_mod_cast this
      have hpow : q ^ (Module.finrank K W + 1) ≤ q ^ Module.finrank K V :=
        pow_le_pow_right₀ hq1.le hnm
      have hw1 : 1 ≤ q ^ Module.finrank K W := one_le_pow₀ hq1.le
      rw [pow_succ'] at hpow
      nlinarith
    · have hpow : q ^ 2 ≤ q ^ Module.finrank K V := pow_le_pow_right₀ hq1.le hm
      have hpowW : q ^ Module.finrank K W ≤ q ^ (Module.finrank K V - 1) :=
        pow_le_pow_right₀ hq1.le (by omega)
      have hm1 : 1 ≤ Module.finrank K V := by omega
      have hsplit : q ^ Module.finrank K V = q * q ^ (Module.finrank K V - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm1]
      have h2m : 2 ≤ q ^ (Module.finrank K V - 1) := by
        calc (2 : ℚ) = 2 ^ 1 := by ring
          _ ≤ q ^ 1 := pow_le_pow_left₀ (by norm_num) hq2 1
          _ ≤ q ^ (Module.finrank K V - 1) := pow_le_pow_right₀ hq1.le (by omega)
      nlinarith
  have hden : 0 < q ^ Module.finrank K V + q ^ Module.finrank K W - 1 := by
    have hw1 : 1 ≤ q ^ Module.finrank K W := one_le_pow₀ hq1.le
    linarith
  rw [probBalancedVector_eq, div_lt_div_iff₀ hden (by positivity)]
  linarith

/-- Fixed-$V$ asymptotic limit of `probBalancedVector`: as $n \to \infty$,
$\mathbb{P}(v \text{ is balanced}) \to 1$. -/
theorem tendsto_probBalancedVector_fin_right_atTop (K V : Type*) [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Filter.Tendsto (fun n : ℕ ↦ (probBalancedVector K V (Fin n → K) : ℝ))
      Filter.atTop (nhds 1) := by
  cases nonempty_fintype K
  let q : ℝ := Fintype.card K
  have hq1 : (1 : ℝ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have ht0 : Filter.Tendsto (fun n : ℕ ↦ q⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ hq1)
  have hfn : ∀ n : ℕ, (probBalancedVector K V (Fin n → K) : ℝ) =
      1 / (1 + q⁻¹ ^ n * (q ^ Module.finrank K V - 1)) := fun n ↦ by
    rw [probBalancedVector_eq_inv_one_add, Module.finrank_fin_fun]
    push_cast
    simp only [zpow_neg, zpow_natCast, inv_pow]
    rfl
  simp_rw [hfn]
  have hden : Filter.Tendsto (fun n : ℕ ↦ 1 + q⁻¹ ^ n * (q ^ Module.finrank K V - 1))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (ht0.mul_const (q ^ Module.finrank K V - 1))
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 + q⁻¹ ^ n * (q ^ Module.finrank K V - 1)))
      Filter.atTop (nhds ((1 : ℝ) / 1)) :=
    Filter.Tendsto.div tendsto_const_nhds hden one_ne_zero
  simpa using hdiv

/-- Fixed-$W$ asymptotic limit of `probBalancedVector`: as $m \to \infty$,
$\mathbb{P}(v \text{ is balanced}) \to 0$. -/
theorem tendsto_probBalancedVector_fin_left_atTop (K W : Type*) [Field K] [Finite K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Filter.Tendsto (fun m : ℕ ↦ (probBalancedVector K (Fin m → K) W : ℝ))
      Filter.atTop (nhds 0) := by
  cases nonempty_fintype K
  let q : ℝ := Fintype.card K
  have hq1 : (1 : ℝ) < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have ht0 : Filter.Tendsto (fun m : ℕ ↦ q⁻¹ ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ hq1)
  have hfn : ∀ m : ℕ, (probBalancedVector K (Fin m → K) W : ℝ) =
      (q ^ Module.finrank K W * q⁻¹ ^ m) /
        (1 + (q ^ Module.finrank K W - 1) * q⁻¹ ^ m) := by
    intro m
    rw [probBalancedVector_eq, Module.finrank_fin_fun]
    push_cast
    have hqm : q ^ m ≠ 0 := pow_ne_zero _ (by positivity)
    change q ^ Module.finrank K W / (q ^ m + q ^ Module.finrank K W - 1) =
      (q ^ Module.finrank K W * q⁻¹ ^ m) / (1 + (q ^ Module.finrank K W - 1) * q⁻¹ ^ m)
    rw [inv_pow]
    field_simp [hqm]
    ring
  simp_rw [hfn]
  have hnum : Filter.Tendsto (fun m : ℕ ↦ q ^ Module.finrank K W * q⁻¹ ^ m)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul ht0
  have hden : Filter.Tendsto (fun m : ℕ ↦ 1 + (q ^ Module.finrank K W - 1) * q⁻¹ ^ m)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul ht0)
  have hdiv : Filter.Tendsto
      (fun m : ℕ ↦ (q ^ Module.finrank K W * q⁻¹ ^ m) /
        (1 + (q ^ Module.finrank K W - 1) * q⁻¹ ^ m))
      Filter.atTop (nhds (0 / 1)) :=
    Filter.Tendsto.div hnum hden one_ne_zero
  simpa using hdiv

end ProbabilityBalancedVector

end Papers.arxiv_2512_03367
