module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Daisey, Yue Ren, Yuvraj Singh,
   "Embedding polynomial systems into vertically parametrised families: A case study on
   ODEbase", arXiv:2501.00156 (v1), https://arxiv.org/abs/2501.00156. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2501_00156.LaurentSystem

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finset.Max

/-!
# Monomial-Support Alignment and the Greedy Alignment Algorithm

Formalization of Section 4 (Problem 4.1 and Algorithm 4.3) of Oliver Daisey, Yue Ren, and
Yuvraj Singh, *Embedding polynomial systems into vertically parametrised families: A case study
on ODEbase* (`arXiv:2501.00156v1`).

## Main declarations

- **Support alignment and Laurent monomial shifts**:
  - `card_vadd_finset_eq`, `zero_vadd_finset_eq`
  - `alignedUnion`, `alignedUnion_def`, `mem_alignedUnion`, `alignmentCost`, `alignmentCost_def`
  - `IsOptimalAlignment`, `isOptimalAlignment_iff`, `exists_isOptimalAlignment`,
    `alignedUnion_add_const`, `alignmentCost_add_const`, `isOptimalAlignment_add_const_iff`,
    `exists_isOptimalAlignment_first_eq_zero`
  - `support_mul_single_one`, `alignedUnion_support_single_mul`,
    `alignmentCost_support_single_mul`, `alignedUnion_support_single_mul_eq_systemSupport`,
    `alignmentCost_support_single_mul_eq_systemSupport_card`
- **Pairwise difference sets and greedy alignment**:
  - `disjoint_vadd_of_notMem_sub`, `card_union_vadd_eq_add_of_notMem_sub`,
    `card_union_vadd_lt_of_mem_sub`, `mem_sub_of_card_union_vadd_lt`,
    `isMinOn_card_union_vadd_sub_implies_global`, `mem_sub_of_isMinOn_univ`
  - `greedyStep`, `greedyStep_def`, `greedyStep_mem_sub`, `isMinOn_greedyStep`,
    `card_union_vadd_greedyStep_le`
  - `IsGreedyAlignment`, `isGreedyAlignment_iff`, `greedyAlignment`, `greedyAlignment_zero`,
    `greedyAlignment_isGreedyAlignment`, `greedyAlignment_mem_sub`

## Source correspondence

References to `arXiv:2501.00156v1`:
- Section 4, Problem 4.1 (`\label{prob:alignmentProblem}`): `alignedUnion`, `alignmentCost`,
  `IsOptimalAlignment`, `exists_isOptimalAlignment`, `alignmentCost_add_const`,
  `exists_isOptimalAlignment_first_eq_zero`, `support_mul_single_one`,
  `alignmentCost_support_single_mul`, `alignmentCost_support_single_mul_eq_systemSupport_card`.
- Section 4, Algorithm 4.3 (`\label{alg:greedyAlignment}`):
  `card_union_vadd_eq_add_of_notMem_sub`, `isMinOn_card_union_vadd_sub_implies_global`,
  `greedyStep`, `IsGreedyAlignment`, `greedyAlignment`, `greedyAlignment_isGreedyAlignment`,
  `greedyAlignment_mem_sub`.
-/

public section

namespace Papers.arxiv_2501_00156

open scoped Pointwise

/-! ### Support alignment problem -/

section AlignmentProblem

/-- Translating a finite subset of `ℤ^n` by a vector preserves its cardinality. -/
theorem card_vadd_finset_eq {n : ℕ} (v : Fin n → ℤ) (s : Finset (Fin n → ℤ)) :
    (v +ᵥ s).card = s.card := by
  rw [Finset.vadd_finset_def]
  exact Finset.card_image_of_injective _ fun _ _ h ↦ by simpa [vadd_eq_add] using h

/-- Translating a finite subset of `ℤ^n` by the zero vector leaves it unchanged. -/
theorem zero_vadd_finset_eq {n : ℕ} (s : Finset (Fin n → ℤ)) :
    (0 : Fin n → ℤ) +ᵥ s = s := by
  ext x
  simp [Finset.mem_vadd_finset, vadd_eq_add]

/-- The union of translates `⋃ i, (v i +ᵥ S i)` of finite exponent sets
`S 0, ..., S (k - 1) ⊆ ℤ^n` by translation vectors `v 0, ..., v (k - 1) ∈ ℤ^n`. -/
def alignedUnion {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ)) (v : Fin k → Fin n → ℤ) :
    Finset (Fin n → ℤ) :=
  Finset.univ.biUnion fun i ↦ v i +ᵥ S i

/-- Definitional unfolding of `alignedUnion`. -/
theorem alignedUnion_def {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ)) (v : Fin k → Fin n → ℤ) :
    alignedUnion S v = Finset.univ.biUnion fun i ↦ v i +ᵥ S i := by rfl

/-- Membership characterization for `alignedUnion`. -/
@[simp, grind =]
theorem mem_alignedUnion {k n : ℕ} {S : Fin k → Finset (Fin n → ℤ)} {v : Fin k → Fin n → ℤ}
    {x : Fin n → ℤ} :
    x ∈ alignedUnion S v ↔ ∃ i, x ∈ v i +ᵥ S i := by
  simp [alignedUnion_def]

/-- The alignment cost `|⋃ i, (v i +ᵥ S i)|`, counting the number of distinct points in the
aligned union. -/
def alignmentCost {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ)) (v : Fin k → Fin n → ℤ) : ℕ :=
  (alignedUnion S v).card

/-- Definitional unfolding of `alignmentCost`. -/
theorem alignmentCost_def {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ)) (v : Fin k → Fin n → ℤ) :
    alignmentCost S v = (alignedUnion S v).card := by rfl

/-- A translation tuple `v : Fin k → Fin n → ℤ` is an optimal alignment of `S` if it minimizes
`alignmentCost S` over all translation tuples in `(ℤ^n)^k`. -/
def IsOptimalAlignment {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ))
    (v : Fin k → Fin n → ℤ) : Prop :=
  ∀ w : Fin k → Fin n → ℤ, alignmentCost S v ≤ alignmentCost S w

/-- Definitional characterization of `IsOptimalAlignment`. -/
theorem isOptimalAlignment_iff {k n : ℕ} {S : Fin k → Finset (Fin n → ℤ)}
    {v : Fin k → Fin n → ℤ} :
    IsOptimalAlignment S v ↔ ∀ w : Fin k → Fin n → ℤ, alignmentCost S v ≤ alignmentCost S w := by
  rfl

/-- Every finite family of exponent sets admits an optimal alignment. -/
theorem exists_isOptimalAlignment {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ)) :
    ∃ v : Fin k → Fin n → ℤ, IsOptimalAlignment S v := by
  classical
  have hne : ∃ c : ℕ, ∃ w : Fin k → Fin n → ℤ, alignmentCost S w = c :=
    ⟨alignmentCost S 0, 0, rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hne
  refine ⟨v, fun w ↦ ?_⟩
  rw [hv]
  exact Nat.find_min' hne ⟨w, rfl⟩

/-- Adding a uniform constant vector `c` to every translation vector translates `alignedUnion`
by `c`. -/
@[simp]
theorem alignedUnion_add_const {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ))
    (v : Fin k → Fin n → ℤ) (c : Fin n → ℤ) :
    alignedUnion S (fun i ↦ v i + c) = c +ᵥ alignedUnion S v := by
  ext x
  simp only [mem_alignedUnion, Finset.mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨v i + s, ⟨i, s, hs, rfl⟩, by rw [add_comm (v i) c, add_assoc]⟩
  · rintro ⟨y, ⟨i, s, hs, rfl⟩, rfl⟩
    exact ⟨i, s, hs, by rw [← add_assoc, add_comm c (v i)]⟩

/-- Adding a uniform constant vector `c` to every translation vector leaves the alignment cost
unchanged. -/
@[simp]
theorem alignmentCost_add_const {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ))
    (v : Fin k → Fin n → ℤ) (c : Fin n → ℤ) :
    alignmentCost S (fun i ↦ v i + c) = alignmentCost S v := by
  rw [alignmentCost_def, alignmentCost_def, alignedUnion_add_const, card_vadd_finset_eq]

/-- Uniform translation preserves and reflects optimality of an alignment. -/
@[simp]
theorem isOptimalAlignment_add_const_iff {k n : ℕ} {S : Fin k → Finset (Fin n → ℤ)}
    {v : Fin k → Fin n → ℤ} {c : Fin n → ℤ} :
    IsOptimalAlignment S (fun i ↦ v i + c) ↔ IsOptimalAlignment S v := by
  simp only [isOptimalAlignment_iff, alignmentCost_add_const]

/-- Whenever `0 < k`, there exists an optimal alignment whose first translation vector is `0`. -/
theorem exists_isOptimalAlignment_first_eq_zero {k n : ℕ} (hk : 0 < k)
    (S : Fin k → Finset (Fin n → ℤ)) :
    ∃ v : Fin k → Fin n → ℤ, v ⟨0, hk⟩ = 0 ∧ IsOptimalAlignment S v := by
  obtain ⟨w, hw⟩ := exists_isOptimalAlignment S
  refine ⟨fun i ↦ w i + (-w ⟨0, hk⟩), ?_, ?_⟩
  · simp
  · exact isOptimalAlignment_add_const_iff.2 hw

end AlignmentProblem

/-! ### Connection to Laurent monomial shifts and vertical embeddings -/

section MonoidAlgebraConnection

/-- Multiplying an element `f` of an additive monoid algebra by the monomial `single v 1`
translates its coefficient support by `v +ᵥ ·`. -/
theorem support_mul_single_one {K G : Type*} [Semiring K] [Add G] [IsLeftCancelAdd G]
    [DecidableEq G] (v : G) (f : AddMonoidAlgebra K G) :
    (AddMonoidAlgebra.single v (1 : K) * f).coeff.support = v +ᵥ f.coeff.support := by
  have hr : ∀ y : K, (1 : K) * y = 0 ↔ y = 0 := by simp
  rw [AddMonoidAlgebra.support_coeff_single_mul f 1 hr v, Finset.vadd_finset_def,
    Finset.map_eq_image]
  rfl

/-- The aligned union of the coefficient supports of a Laurent polynomial system `F` under `v`
equals the union of the supports of the monomial-shifted polynomials `single (v i) 1 * F i`. -/
theorem alignedUnion_support_single_mul {K : Type*} [Semiring K] {k n : ℕ}
    (F : Fin k → AddMonoidAlgebra K (Fin n → ℤ)) (v : Fin k → Fin n → ℤ) :
    alignedUnion (fun i ↦ (F i).coeff.support) v =
      Finset.univ.biUnion fun i ↦ (AddMonoidAlgebra.single (v i) (1 : K) * F i).coeff.support := by
  simp only [alignedUnion_def, support_mul_single_one]

/-- The alignment cost of the coefficient supports of `F` under `v` equals the number of distinct
monomials in the shifted system `fun i ↦ single (v i) 1 * F i`. -/
theorem alignmentCost_support_single_mul {K : Type*} [Semiring K] {k n : ℕ}
    (F : Fin k → AddMonoidAlgebra K (Fin n → ℤ)) (v : Fin k → Fin n → ℤ) :
    alignmentCost (fun i ↦ (F i).coeff.support) v =
      (Finset.univ.biUnion
        fun i ↦ (AddMonoidAlgebra.single (v i) (1 : K) * F i).coeff.support).card := by
  rw [alignmentCost_def, alignedUnion_support_single_mul]

/-- The aligned union of the coefficient supports of a Laurent polynomial system `F` under `v`
equals `systemSupport` of the monomial-shifted system `fun i ↦ single (v i) 1 * F i`. -/
theorem alignedUnion_support_single_mul_eq_systemSupport {K : Type*} [CommSemiring K] {k n : ℕ}
    (F : Fin k → MvLaurent n K) (v : Fin k → Fin n → ℤ) :
    alignedUnion (fun i ↦ (F i).coeff.support) v =
      systemSupport (fun i ↦ AddMonoidAlgebra.single (v i) (1 : K) * F i) := by
  rw [alignedUnion_support_single_mul, systemSupport_def]

/-- The alignment cost of the coefficient supports of a Laurent polynomial system `F` under `v`
equals `(systemSupport (fun i ↦ single (v i) 1 * F i)).card`, the number of parameters in the
minimal vertical embedding of the monomial-shifted system. -/
theorem alignmentCost_support_single_mul_eq_systemSupport_card {K : Type*} [CommSemiring K]
    {k n : ℕ} (F : Fin k → MvLaurent n K) (v : Fin k → Fin n → ℤ) :
    alignmentCost (fun i ↦ (F i).coeff.support) v =
      (systemSupport (fun i ↦ AddMonoidAlgebra.single (v i) (1 : K) * F i)).card := by
  rw [alignmentCost_def, alignedUnion_support_single_mul_eq_systemSupport]

end MonoidAlgebraConnection

/-! ### Pairwise difference sets and the greedy alignment algorithm -/

section GreedyAlignment

/-- If `w ∉ A - B`, then `A` and `w +ᵥ B` are disjoint. -/
theorem disjoint_vadd_of_notMem_sub {n : ℕ} {A B : Finset (Fin n → ℤ)} {w : Fin n → ℤ}
    (hw : w ∉ A - B) : Disjoint A (w +ᵥ B) := by
  rw [Finset.disjoint_left]
  intro x hxA hxwB
  rw [Finset.mem_vadd_finset] at hxwB
  obtain ⟨b, hb, rfl⟩ := hxwB
  exact hw (Finset.mem_sub.2 ⟨w +ᵥ b, hxA, b, hb, by simp [vadd_eq_add]⟩)

/-- Outside the pairwise difference set `A - B`, the union `A ∪ (w +ᵥ B)` has cardinality
`A.card + B.card`. -/
theorem card_union_vadd_eq_add_of_notMem_sub {n : ℕ} {A B : Finset (Fin n → ℤ)} {w : Fin n → ℤ}
    (hw : w ∉ A - B) : (A ∪ (w +ᵥ B)).card = A.card + B.card := by
  rw [Finset.card_union_of_disjoint (disjoint_vadd_of_notMem_sub hw), card_vadd_finset_eq]

/-- Every translation `v ∈ A - B` achieves strictly smaller union cardinality than
`A.card + B.card`. -/
theorem card_union_vadd_lt_of_mem_sub {n : ℕ} {A B : Finset (Fin n → ℤ)} {v : Fin n → ℤ}
    (hv : v ∈ A - B) : (A ∪ (v +ᵥ B)).card < A.card + B.card := by
  obtain ⟨a, haA, b, hbB, rfl⟩ := Finset.mem_sub.1 hv
  have haInt : a ∈ A ∩ ((a - b) +ᵥ B) :=
    Finset.mem_inter.2 ⟨haA, Finset.mem_vadd_finset.2 ⟨b, hbB, by simp [vadd_eq_add]⟩⟩
  have hcard : 0 < (A ∩ ((a - b) +ᵥ B)).card := Finset.card_pos.2 ⟨a, haInt⟩
  have hsum := Finset.card_union_add_card_inter A ((a - b) +ᵥ B)
  have hB : ((a - b) +ᵥ B).card = B.card := card_vadd_finset_eq _ _
  omega

/-- Any translation `w` achieving `(A ∪ (w +ᵥ B)).card < A.card + B.card` belongs to `A - B`. -/
theorem mem_sub_of_card_union_vadd_lt {n : ℕ} {A B : Finset (Fin n → ℤ)} {w : Fin n → ℤ}
    (hw : (A ∪ (w +ᵥ B)).card < A.card + B.card) : w ∈ A - B := by
  by_contra hnot
  have heq := card_union_vadd_eq_add_of_notMem_sub hnot
  omega

/-- Any local minimizer of `w ↦ (A ∪ (w +ᵥ B)).card` over the pairwise difference set `A - B`
minimizes `w ↦ (A ∪ (w +ᵥ B)).card` over all `w : Fin n → ℤ`. -/
theorem isMinOn_card_union_vadd_sub_implies_global {n : ℕ} {A B : Finset (Fin n → ℤ)}
    {v : Fin n → ℤ}
    (hv : IsMinOn (fun w : Fin n → ℤ ↦ (A ∪ (w +ᵥ B)).card) (↑(A - B) : Set (Fin n → ℤ)) v) :
    ∀ w : Fin n → ℤ, (A ∪ (v +ᵥ B)).card ≤ (A ∪ (w +ᵥ B)).card := by
  intro w
  by_cases hw : w ∈ A - B
  · exact hv hw
  · rw [card_union_vadd_eq_add_of_notMem_sub hw]
    exact (Finset.card_union_le A (v +ᵥ B)).trans_eq (by rw [card_vadd_finset_eq])

/-- For nonempty `A` and `B`, every global minimizer of `w ↦ (A ∪ (w +ᵥ B)).card` lies in
`A - B`. -/
theorem mem_sub_of_isMinOn_univ {n : ℕ} {A B : Finset (Fin n → ℤ)}
    (hA : A.Nonempty) (hB : B.Nonempty) {v : Fin n → ℤ}
    (hv : ∀ w : Fin n → ℤ, (A ∪ (v +ᵥ B)).card ≤ (A ∪ (w +ᵥ B)).card) :
    v ∈ A - B := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hlt := card_union_vadd_lt_of_mem_sub (Finset.mem_sub.2 ⟨a, ha, b, hb, rfl⟩)
  exact mem_sub_of_card_union_vadd_lt ((hv (a - b)).trans_lt hlt)

/-- One greedy alignment step: returns a minimizer of `w ↦ (U ∪ (w +ᵥ B)).card` over `U - B`
when `U - B` is nonempty, and `0` otherwise. -/
noncomputable def greedyStep {n : ℕ} (U B : Finset (Fin n → ℤ)) : Fin n → ℤ :=
  if h : (U - B).Nonempty then
    (Finset.exists_min_image (U - B) (fun w ↦ (U ∪ (w +ᵥ B)).card) h).choose
  else 0

/-- Definitional unfolding of `greedyStep`. -/
theorem greedyStep_def {n : ℕ} (U B : Finset (Fin n → ℤ)) :
    greedyStep U B =
      if h : (U - B).Nonempty then
        (Finset.exists_min_image (U - B) (fun w ↦ (U ∪ (w +ᵥ B)).card) h).choose
      else 0 := by rfl

/-- When `U - B` is nonempty, `greedyStep U B` lies in `U - B`. -/
theorem greedyStep_mem_sub {n : ℕ} {U B : Finset (Fin n → ℤ)} (h : (U - B).Nonempty) :
    greedyStep U B ∈ U - B := by
  rw [greedyStep_def]
  split_ifs
  exact (Finset.exists_min_image (U - B) (fun w ↦ (U ∪ (w +ᵥ B)).card) h).choose_spec.1

/-- When `U - B` is nonempty, `greedyStep U B` minimizes `w ↦ (U ∪ (w +ᵥ B)).card` on `U - B`. -/
theorem isMinOn_greedyStep {n : ℕ} {U B : Finset (Fin n → ℤ)} (h : (U - B).Nonempty) :
    IsMinOn (fun w : Fin n → ℤ ↦ (U ∪ (w +ᵥ B)).card) (↑(U - B) : Set (Fin n → ℤ))
      (greedyStep U B) := by
  rw [greedyStep_def]
  split_ifs
  intro w hw
  exact (Finset.exists_min_image (U - B) (fun w ↦ (U ∪ (w +ᵥ B)).card) h).choose_spec.2 w hw

/-- Every translation `w` yields at least as many points in `U ∪ (w +ᵥ B)` as `greedyStep U B`. -/
theorem card_union_vadd_greedyStep_le {n : ℕ} (U B : Finset (Fin n → ℤ)) (w : Fin n → ℤ) :
    (U ∪ (greedyStep U B +ᵥ B)).card ≤ (U ∪ (w +ᵥ B)).card := by
  by_cases h : (U - B).Nonempty
  · exact isMinOn_card_union_vadd_sub_implies_global (isMinOn_greedyStep h) w
  · have h0 : (0 : Fin n → ℤ) ∉ U - B := fun hc ↦ h ⟨0, hc⟩
    have hw : w ∉ U - B := fun hc ↦ h ⟨w, hc⟩
    have hg : greedyStep U B = 0 := by simp [greedyStep_def, h]
    rw [hg, card_union_vadd_eq_add_of_notMem_sub h0, card_union_vadd_eq_add_of_notMem_sub hw]

/-- Postcondition for greedy alignment: the initial translation vector (when `0 < k`) is `0`, and
every subsequent vector `v ℓ` minimizes the incremental union cardinality given the preceding
aligned sets. -/
def IsGreedyAlignment {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ))
    (v : Fin k → Fin n → ℤ) : Prop :=
  (∀ h : 0 < k, v ⟨0, h⟩ = 0) ∧
    ∀ ℓ : Fin k, 0 < ℓ.val → ∀ w : Fin n → ℤ,
      ((Finset.univ.filter (· < ℓ)).biUnion (fun i ↦ v i +ᵥ S i) ∪ (v ℓ +ᵥ S ℓ)).card ≤
        ((Finset.univ.filter (· < ℓ)).biUnion (fun i ↦ v i +ᵥ S i) ∪ (w +ᵥ S ℓ)).card

/-- Definitional characterization of `IsGreedyAlignment`. -/
theorem isGreedyAlignment_iff {k n : ℕ} {S : Fin k → Finset (Fin n → ℤ)}
    {v : Fin k → Fin n → ℤ} :
    IsGreedyAlignment S v ↔
      (∀ h : 0 < k, v ⟨0, h⟩ = 0) ∧
        ∀ ℓ : Fin k, 0 < ℓ.val → ∀ w : Fin n → ℤ,
          ((Finset.univ.filter (· < ℓ)).biUnion (fun i ↦ v i +ᵥ S i) ∪ (v ℓ +ᵥ S ℓ)).card ≤
            ((Finset.univ.filter (· < ℓ)).biUnion (fun i ↦ v i +ᵥ S i) ∪ (w +ᵥ S ℓ)).card := by
  rfl

/-- Recursive construction of a greedy alignment tuple for a finite sequence of exponent sets. -/
noncomputable def greedyAlignment {n : ℕ} :
    ∀ {k : ℕ}, (Fin k → Finset (Fin n → ℤ)) → Fin k → Fin n → ℤ
  | 0, _ => Fin.elim0
  | 1, _ => fun _ ↦ 0
  | m + 2, S =>
    let S' := Fin.init S
    let v' := greedyAlignment S'
    Fin.snoc (α := fun _ ↦ Fin n → ℤ) v'
      (greedyStep (alignedUnion S' v') (S (Fin.last (m + 1))))

private lemma greedyAlignment_castSucc {m n : ℕ} (S : Fin (m + 2) → Finset (Fin n → ℤ))
    (j : Fin (m + 1)) :
    greedyAlignment S j.castSucc = greedyAlignment (Fin.init S) j := by
  simp [greedyAlignment]

private lemma greedyAlignment_last {m n : ℕ} (S : Fin (m + 2) → Finset (Fin n → ℤ)) :
    greedyAlignment S (Fin.last (m + 1)) =
      greedyStep (alignedUnion (Fin.init S) (greedyAlignment (Fin.init S)))
        (S (Fin.last (m + 1))) := by
  simp [greedyAlignment]

/-- Whenever `0 < k`, the first translation vector returned by `greedyAlignment S` is `0`. -/
theorem greedyAlignment_zero {k n : ℕ} (hk : 0 < k) (S : Fin k → Finset (Fin n → ℤ)) :
    greedyAlignment S ⟨0, hk⟩ = 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [greedyAlignment]
    | succ r =>
      have h0 : (⟨0, hk⟩ : Fin (r + 2)) = Fin.castSucc ⟨0, Nat.succ_pos r⟩ := rfl
      rw [h0, greedyAlignment_castSucc]
      exact ih (Nat.succ_pos r) (Fin.init S)

private lemma biUnion_filter_lt_castSucc {m : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin (m + 1) → Finset α) (j : Fin m) :
    (Finset.univ.filter (· < j.castSucc)).biUnion f =
      (Finset.univ.filter (· < j)).biUnion (fun i ↦ f i.castSucc) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hxi⟩
    exact ⟨⟨i.val, lt_of_lt_of_le hi (Nat.le_of_lt j.isLt)⟩, hi, hxi⟩
  · rintro ⟨i, hi, hxi⟩
    exact ⟨i.castSucc, hi, hxi⟩

private lemma biUnion_filter_lt_last {m : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin (m + 1) → Finset α) :
    (Finset.univ.filter (· < Fin.last m)).biUnion f =
      Finset.univ.biUnion (fun i : Fin m ↦ f i.castSucc) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hxi⟩
    exact ⟨⟨i.val, hi⟩, hxi⟩
  · rintro ⟨i, hxi⟩
    exact ⟨i.castSucc, i.isLt, hxi⟩

/-- `greedyAlignment S` satisfies the greedy optimality postcondition `IsGreedyAlignment`. -/
theorem greedyAlignment_isGreedyAlignment {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ)) :
    IsGreedyAlignment S (greedyAlignment S) := by
  induction k with
  | zero => exact ⟨fun h ↦ (Nat.not_lt_zero 0 h).elim, fun ℓ ↦ ℓ.elim0⟩
  | succ m ih =>
    cases m with
    | zero => exact ⟨fun h ↦ greedyAlignment_zero h S, fun ℓ hℓ ↦ by omega⟩
    | succ r =>
      refine ⟨fun h ↦ greedyAlignment_zero h S, fun ℓ hℓ w ↦ ?_⟩
      cases ℓ using Fin.lastCases with
      | cast j =>
        rw [biUnion_filter_lt_castSucc]
        simp only [greedyAlignment_castSucc]
        exact (ih (Fin.init S)).2 j hℓ w
      | last =>
        rw [biUnion_filter_lt_last]
        simp only [greedyAlignment_castSucc, greedyAlignment_last]
        exact card_union_vadd_greedyStep_le
          (alignedUnion (Fin.init S) (greedyAlignment (Fin.init S))) (S (Fin.last (r + 1))) w

/-- When every set `S i` is nonempty, every subsequent vector `greedyAlignment S ℓ` (`0 < ℓ.val`)
lies in the pairwise difference set between the preceding union and `S ℓ`. -/
theorem greedyAlignment_mem_sub {k n : ℕ} (S : Fin k → Finset (Fin n → ℤ))
    (hS : ∀ i, (S i).Nonempty) (ℓ : Fin k) (hℓ : 0 < ℓ.val) :
    greedyAlignment S ℓ ∈
      (Finset.univ.filter (· < ℓ)).biUnion (fun i ↦ greedyAlignment S i +ᵥ S i) - S ℓ := by
  induction k with
  | zero => exact ℓ.elim0
  | succ m ih =>
    cases m with
    | zero => omega
    | succ r =>
      have hS' : ∀ i, (Fin.init S i).Nonempty := fun i ↦ hS i.castSucc
      cases ℓ using Fin.lastCases with
      | cast j =>
        rw [biUnion_filter_lt_castSucc]
        simp only [greedyAlignment_castSucc]
        exact ih (Fin.init S) hS' j hℓ
      | last =>
        rw [biUnion_filter_lt_last]
        simp only [greedyAlignment_castSucc, greedyAlignment_last]
        have hU : (alignedUnion (Fin.init S) (greedyAlignment (Fin.init S))).Nonempty := by
          obtain ⟨a, ha⟩ := hS' ⟨0, Nat.succ_pos r⟩
          exact ⟨greedyAlignment (Fin.init S) ⟨0, Nat.succ_pos r⟩ +ᵥ a,
            mem_alignedUnion.2 ⟨⟨0, Nat.succ_pos r⟩, Finset.mem_vadd_finset.2 ⟨a, ha, rfl⟩⟩⟩
        exact greedyStep_mem_sub (hU.sub (hS (Fin.last (r + 1))))

end GreedyAlignment

end Papers.arxiv_2501_00156
