module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Wood, "Exploring Commutative Matrix
   Multiplication Schemes via Flip Graphs", arXiv:2506.22113, https://arxiv.org/abs/2506.22113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2506_22113.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Commutative Quotient Basis, Commutative Flip Graph Connectivity, and Remark 3.4

This module proves the main theoretical result of Isaac Wood's `arXiv:2506.22113` unconditionally
under standard Lean axioms:

* **Basis of the commutative quotient space** (`commTensorBasis`, `commTensorCoord`): for any
  finite bases `b₁ : Module.Basis ι₁ F U₁` and `b₂ : Module.Basis ι₂ F U₂` over any field `F`
  (including characteristic `2`), the elements `commPure F (b₁ i) (b₁ j) (b₂ k)` indexed by
  `Sym2 ι₁ × ι₂` form an explicit `F`-basis of `CommTensorSpace F U₁ U₂`.
* **Theorem 3.5** (`main.tex:334-336`):
  - Weak connectivity (`commAdaptiveFlipGraph_connected`,
    `commAdaptiveMatMulFlipGraph_connected`, `commAdaptiveMatMulFlipGraph_zmod2_connected`) for
    all `l, m, n : ℕ` over every field `F` (including `ZMod 2`).
  - Strong directed connectivity (`commAdaptiveFlip_strongly_connected`,
    `commAdaptiveMatMulFlipGraph_strongly_connected`,
    `commAdaptiveMatMulFlipGraph_zmod2_strongly_connected`) whenever `2 ≤ commTensorRank F T`
    (in particular for all `1 ≤ l`, `1 ≤ m`, `1 ≤ n`, `2 ≤ l * m * n`), over every field `F` and
    in particular `ZMod 2`.
  - Sharpness counterexample (`not_strongly_connected_commAdaptiveMatMulFlipGraph_one`) at
    `(1, 1, 1)`.
* **Remark 3.4** (`main.tex:323-331`): all four distinct commutative flips of
  `a₁ ⊗ b₁ ⊗ c + a₂ ⊗ b₂ ⊗ c` (`commFlip_four_ways_*`), together with compiling counterexamples
  to the literal sign/term typos in items 2 and 3 of Remark 3.4.
-/

public section

open scoped Sym2

namespace Papers.arxiv_2506_22113

/-! ### Explicit `Sym2` basis for `CommTensorSpace F U₁ U₂` over any field `F` -/

section CommBasis

variable (F : Type*) [Field F]
variable {U₁ U₂ : Type*} [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]
variable {ι₁ ι₂ : Type*}

/-- Basis element of `CommTensorSpace F U₁ U₂` indexed by `(s(i, j), k) : Sym2 ι₁ × ι₂`. -/
noncomputable def commBasisElem (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (p : Sym2 ι₁ × ι₂) : CommTensorSpace F U₁ U₂ :=
  Sym2.lift ⟨fun i j ↦ commPure F (b₁ i) (b₁ j) (b₂ p.2),
    fun i j ↦ commPure_swap F (b₁ i) (b₁ j) (b₂ p.2)⟩ p.1

/-- Evaluation of `commBasisElem` on `(s(i, j), k)`. -/
@[simp]
theorem commBasisElem_mk (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (i j : ι₁) (k : ι₂) :
    commBasisElem F b₁ b₂ (s(i, j), k) = commPure F (b₁ i) (b₁ j) (b₂ k) := by
  rfl

/-- Coordinate extraction linear map `CommTensorSpace F U₁ U₂ →ₗ[F] (Sym2 ι₁ × ι₂ → F)` valid
over every field `F` (including characteristic `2`). -/
noncomputable def commTensorCoord [Fintype ι₁]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂) :
    CommTensorSpace F U₁ U₂ →ₗ[F] (Sym2 ι₁ × ι₂ → F) := by
  classical
  exact liftCommTensor F
    (LinearMap.mk₂' F F
      (fun u₁ u₂ ↦
        { toFun := fun w sk ↦
            ∑ i : ι₁, ∑ j : ι₁,
              if s(i, j) = sk.1 then b₁.repr u₁ i * b₁.repr u₂ j * b₂.repr w sk.2 else 0
          map_add' := fun w₁ w₂ ↦ by
            funext sk
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, ite_add_zero,
              Finset.sum_add_distrib]
          map_smul' := fun r w ↦ by
            funext sk
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> ring })
      (fun u₁ u₁' u₂ ↦ by
        ext w sk
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, Finsupp.coe_add, Pi.add_apply,
          add_mul, ite_add_zero, Finset.sum_add_distrib, LinearMap.add_apply])
      (fun r u₁ u₂ ↦ by
        ext w sk
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, LinearMap.smul_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring)
      (fun u₁ u₂ u₂' ↦ by
        ext w sk
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, Finsupp.coe_add, Pi.add_apply,
          mul_add, add_mul, ite_add_zero, Finset.sum_add_distrib, LinearMap.add_apply])
      (fun r u₁ u₂ ↦ by
        ext w sk
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, LinearMap.smul_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring))
    (fun u₁ u₂ w ↦ by
      funext sk
      simp only [LinearMap.mk₂'_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Sym2.eq_swap]
      split_ifs <;> ring)

/-- Explicit formula for `commTensorCoord` on a pure commutative tensor. -/
theorem commTensorCoord_commPure [Fintype ι₁]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (u₁ u₂ : U₁) (w : U₂) (sk : Sym2 ι₁ × ι₂) :
    commTensorCoord F b₁ b₂ (commPure F u₁ u₂ w) sk =
      by classical
      exact ∑ i : ι₁, ∑ j : ι₁,
        if s(i, j) = sk.1 then b₁.repr u₁ i * b₁.repr u₂ j * b₂.repr w sk.2 else 0 := by
  classical
  simp [commTensorCoord]

/-- `commTensorCoord` sends basis elements `commBasisElem` to Kronecker delta functions. -/
theorem commTensorCoord_commBasisElem [Fintype ι₁]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (p sk : Sym2 ι₁ × ι₂) :
    commTensorCoord F b₁ b₂ (commBasisElem F b₁ b₂ p) sk =
      by classical exact if p = sk then 1 else 0 := by
  classical
  rcases p with ⟨s, k₀⟩
  rcases sk with ⟨s', k'⟩
  induction s using Sym2.ind with
  | _ i₀ j₀ =>
    rw [commBasisElem_mk, commTensorCoord_commPure]
    simp only [b₁.repr_self, b₂.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Prod.mk.injEq]
        split_ifs <;> tauto
      · intro j _ hj; simp [Ne.symm hj]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Explicit evaluation of `commTensorCoord` on a pure commutative tensor at a pair of distinct
basis indices `x ≠ y`. -/
theorem commTensorCoord_commPure_ne [Fintype ι₁]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (u₁ u₂ : U₁) (w : U₂) {x y : ι₁} (hxy : x ≠ y) (k : ι₂) :
    commTensorCoord F b₁ b₂ (commPure F u₁ u₂ w) (s(x, y), k) =
      (b₁.repr u₁ x * b₁.repr u₂ y + b₁.repr u₁ y * b₁.repr u₂ x) * b₂.repr w k := by
  classical
  rw [commTensorCoord_commPure, Finset.sum_eq_add x y hxy]
  · rw [Finset.sum_eq_single y, Finset.sum_eq_single x]
    · simp only [↓reduceIte, Sym2.eq_swap]; ring
    · intro j _ hj
      have hne : s(y, j) ≠ s(x, y) := fun h ↦ by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxy h1.symm
        · exact hj h2
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro j _ hj
      have hne : s(x, j) ≠ s(x, y) := fun h ↦ by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hj h2
        · exact hxy h1
      simp [hne]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · rintro i _ ⟨hix, hiy⟩
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : s(i, j) ≠ s(x, y) := fun h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hix h1
      · exact hiy h1
    simp [hne]
  · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro hy; exact absurd (Finset.mem_univ y) hy

/-- Explicit evaluation of `commTensorCoord` on a pure commutative tensor at a diagonal pair
`s(x, x)`. -/
theorem commTensorCoord_commPure_diag [Fintype ι₁]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (u₁ u₂ : U₁) (w : U₂) (x : ι₁) (k : ι₂) :
    commTensorCoord F b₁ b₂ (commPure F u₁ u₂ w) (s(x, x), k) =
      b₁.repr u₁ x * b₁.repr u₂ x * b₂.repr w k := by
  classical
  rw [commTensorCoord_commPure, Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro j _ hj
      have hne : s(x, j) ≠ s(x, x) := fun h ↦ by
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hj h2
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : s(i, j) ≠ s(x, x) := fun h ↦ by
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact hi h1
    simp [hne]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Linear isomorphism `CommTensorSpace F U₁ U₂ ≃ₗ[F] (Sym2 ι₁ × ι₂ → F)` for finite-dimensional
spaces over any field `F`. -/
noncomputable def commTensorCoordEquiv [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂) :
    CommTensorSpace F U₁ U₂ ≃ₗ[F] (Sym2 ι₁ × ι₂ → F) := by
  classical
  let inv : (Sym2 ι₁ × ι₂ → F) →ₗ[F] CommTensorSpace F U₁ U₂ :=
    { toFun := fun f ↦ ∑ p : Sym2 ι₁ × ι₂, f p • commBasisElem F b₁ b₂ p
      map_add' := fun f g ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by simp [mul_smul, Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap (commTensorCoord F b₁ b₂) inv ?_ ?_
  · apply LinearMap.ext; intro f; funext sk
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      commTensorCoord_commBasisElem]
    rw [Finset.sum_eq_single sk]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ sk) h
  · apply LinearMap.ext; intro T
    rcases exists_commRankOne_sum F T with ⟨r, t, ht, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply, map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rcases (isCommRankOne_iff F).1 (ht idx) with ⟨u₁, u₂, w, hti⟩
    rw [hti]
    have hunit : ∀ (i₀ j₀ : ι₁) (k₀ : ι₂),
        inv (commTensorCoord F b₁ b₂ (commPure F (b₁ i₀) (b₁ j₀) (b₂ k₀))) =
          commPure F (b₁ i₀) (b₁ j₀) (b₂ k₀) := by
      intro i₀ j₀ k₀
      change ∑ p : Sym2 ι₁ × ι₂,
        commTensorCoord F b₁ b₂ (commBasisElem F b₁ b₂ (s(i₀, j₀), k₀)) p •
          commBasisElem F b₁ b₂ p = commBasisElem F b₁ b₂ (s(i₀, j₀), k₀)
      simp only [commTensorCoord_commBasisElem]
      rw [Finset.sum_eq_single (s(i₀, j₀), k₀)]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [← b₁.sum_repr u₁, ← b₁.sum_repr u₂, ← b₂.sum_repr w]
    conv_rhs => rw [← b₁.sum_repr u₁, ← b₁.sum_repr u₂, ← b₂.sum_repr w]
    simp only [commPure_sum_left, commPure_sum_mid, commPure_sum_right,
      commPure_smul_left, commPure_smul_mid, commPure_smul_right,
      map_sum, map_smul, hunit]

/-- Explicit `F`-basis of `CommTensorSpace F U₁ U₂` indexed by `Sym2 ι₁ × ι₂` over any field `F`.
-/
noncomputable def commTensorBasis [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂) :
    Module.Basis (Sym2 ι₁ × ι₂) F (CommTensorSpace F U₁ U₂) :=
  Module.Basis.ofEquivFun (commTensorCoordEquiv F b₁ b₂)

/-- The basis elements of `commTensorBasis` are `commBasisElem`. -/
theorem commTensorBasis_apply [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂) (p : Sym2 ι₁ × ι₂) :
    commTensorBasis F b₁ b₂ p = commBasisElem F b₁ b₂ p := by
  classical
  apply (commTensorCoordEquiv F b₁ b₂).injective
  funext sk
  change commTensorCoord F b₁ b₂ (commTensorBasis F b₁ b₂ p) sk =
    commTensorCoord F b₁ b₂ (commBasisElem F b₁ b₂ p) sk
  rw [commTensorCoord_commBasisElem]
  have hrep : (commTensorBasis F b₁ b₂).repr (commTensorBasis F b₁ b₂ p) = Finsupp.single p 1 :=
    (commTensorBasis F b₁ b₂).repr_self p
  have hev := congrArg (fun f : (Sym2 ι₁ × ι₂) →₀ F ↦ f sk) hrep
  simpa [commTensorBasis, Module.Basis.ofEquivFun, Finsupp.single_apply, commTensorCoordEquiv]
    using hev

end CommBasis

/-! ### Core symmetric step relation and directed `0`-insertion on commutative schemes -/

section CommCoreStep

variable (F : Type*) [Field F]
variable {U₁ U₂ : Type*} [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]

/-- Prepending a zero summand to a commutative scheme. -/
def CommTensorScheme.consZero {T : CommTensorSpace F U₁ U₂} (S : CommTensorScheme F T) :
    CommTensorScheme F T where
  terms := 0 ::ₘ S.terms
  isRankOne := by
    intro t ht
    rcases Multiset.mem_cons.1 ht with rfl | ht'
    · exact isCommRankOne_zero F
    · exact S.isRankOne t ht'
  sum_eq := by simp [S.sum_eq]

/-- Symmetric core step on commutative schemes: a commutative flip, dropping `0`, or inserting
`0`. -/
def CommCoreStep {T : CommTensorSpace F U₁ U₂} (S₁ S₂ : CommTensorScheme F T) : Prop :=
  IsCommFlip F S₁ S₂ ∨ S₁.terms = 0 ::ₘ S₂.terms ∨ S₂.terms = 0 ::ₘ S₁.terms

/-- `CommCoreStep` is symmetric. -/
theorem CommCoreStep.symm {T : CommTensorSpace F U₁ U₂} {S₁ S₂ : CommTensorScheme F T}
    (h : CommCoreStep F S₁ S₂) : CommCoreStep F S₂ S₁ := by
  rcases h with hf | hd | hi
  · exact Or.inl hf.symm
  · exact Or.inr (Or.inr hd)
  · exact Or.inr (Or.inl hi)

/-- Every `CommCoreStep` induces reachability in the undirected `commAdaptiveFlipGraph`. -/
theorem commAdaptiveFlipGraph_reachable_of_coreStep {T : CommTensorSpace F U₁ U₂}
    {S₁ S₂ : CommTensorScheme F T} (h : CommCoreStep F S₁ S₂) :
    (commAdaptiveFlipGraph F T).Reachable S₁ S₂ := by
  rcases h with hf | hd | hi
  · exact commAdaptiveFlipGraph_reachable_of_step F (commAdaptiveFlipStep_of_flip F hf)
  · exact commAdaptiveFlipGraph_reachable_of_step F
      (commAdaptiveFlipStep_of_reduction F (isCommReduction_of_zero_cons F hd))
  · exact (commAdaptiveFlipGraph_reachable_of_step F
      (commAdaptiveFlipStep_of_reduction F (isCommReduction_of_zero_cons F hi))).symm

private lemma multiset_exists_cons_cons_comm {α : Type*} {m : Multiset α} (h : 2 ≤ m.card) :
    ∃ a b R, m = a ::ₘ b ::ₘ R := by
  have h1 : 0 < m.card := lt_of_lt_of_le (by omega) h
  rcases Multiset.card_pos_iff_exists_mem.1 h1 with ⟨a, ha⟩
  rcases Multiset.exists_cons_of_mem ha with ⟨m', hm'⟩
  have h2 : 0 < m'.card := by rw [hm', Multiset.card_cons] at h; omega
  rcases Multiset.card_pos_iff_exists_mem.1 h2 with ⟨b, hb⟩
  rcases Multiset.exists_cons_of_mem hb with ⟨R, hR⟩
  exact ⟨a, b, R, hm'.trans (congrArg (a ::ₘ ·) hR)⟩

/-- Any commutative scheme `S` with `2 ≤ S.rank` reaches `S.consZero` in three directed
commutative adaptive steps (`plus`, `flip`, `flip`). -/
theorem commAdaptiveFlipStep_consZero {T : CommTensorSpace F U₁ U₂}
    (S : CommTensorScheme F T) (hr : 2 ≤ S.rank) :
    Relation.ReflTransGen (CommAdaptiveFlipStep F) S (S.consZero F) := by
  rw [CommTensorScheme.rank_eq_card] at hr
  rcases multiset_exists_cons_cons_comm hr with ⟨t₁, t₂, R, hS⟩
  have ht₁ : IsCommRankOne F t₁ := S.isRankOne t₁ (hS ▸ Multiset.mem_cons_self _ _)
  have ht₂ : IsCommRankOne F t₂ :=
    S.isRankOne t₂ (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hR : ∀ x ∈ R, IsCommRankOne F x := fun x hx ↦
    S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  rcases (isCommRankOne_iff F).1 ht₁ with ⟨a₁, b₁, c₁, rfl⟩
  rcases (isCommRankOne_iff F).1 ht₂ with ⟨a₂, b₂, c₂, rfl⟩
  have hsumS : commPure F a₁ b₁ c₁ + commPure F a₂ b₂ c₂ + R.sum = T := by
    have := S.sum_eq
    rw [hS, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc] at this
    exact this
  let x₁ := commPure F a₁ (b₁ + b₂) c₁
  let x₂ := commPure F (a₂ - a₁) b₂ c₂
  let x₃ := commPure F a₁ b₂ (c₂ - c₁)
  let S₁ : CommTensorScheme F T :=
    { terms := x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R
      isRankOne := by
        intro t ht
        rcases Multiset.mem_cons.1 ht with rfl | ht
        · exact isCommRankOne_commPure F _ _ _
        · rcases Multiset.mem_cons.1 ht with rfl | ht
          · exact isCommRankOne_commPure F _ _ _
          · rcases Multiset.mem_cons.1 ht with rfl | ht
            · exact isCommRankOne_commPure F _ _ _
            · exact hR t ht
      sum_eq := by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, ← add_assoc]
        have htri := isCommPlusTriple_variant1 F a₁ a₂ b₁ b₂ c₁ c₂
        rw [htri.sum_eq, hsumS] }
  have hstep1 : CommAdaptiveFlipStep F S S₁ :=
    commAdaptiveFlipStep_of_plus F (isCommPlus_of_triple F
      (isCommPlusTriple_variant1 F a₁ a₂ b₁ b₂ c₁ c₂) hS rfl)
  let y₁ := commPure F a₁ b₁ c₁
  let y₂ := commPure F a₁ b₂ c₂
  let S₂ : CommTensorScheme F T :=
    { terms := y₁ ::ₘ y₂ ::ₘ x₂ ::ₘ R
      isRankOne := by
        intro t ht
        rcases Multiset.mem_cons.1 ht with rfl | ht
        · exact isCommRankOne_commPure F _ _ _
        · rcases Multiset.mem_cons.1 ht with rfl | ht
          · exact isCommRankOne_commPure F _ _ _
          · rcases Multiset.mem_cons.1 ht with rfl | ht
            · exact isCommRankOne_commPure F _ _ _
            · exact hR t ht
      sum_eq := by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, ← add_assoc]
        have heq : y₁ + y₂ + x₂ = commPure F a₁ b₁ c₁ + commPure F a₂ b₂ c₂ := by
          simp only [y₁, y₂, x₂, commPure_sub_left]; abel
        rw [heq, hsumS] }
  have hpair2 : IsCommFlipPair F x₁ x₃ y₁ y₂ := by
    have h0 := isCommFlipPair_first_addMid F a₁ (b₁ + b₂) (-b₂) c₁ (c₁ - c₂)
    have hx₃ : commPure F a₁ (-b₂) (c₁ - c₂) = x₃ := by
      simp only [x₃]
      rw [commPure_neg_mid, ← commPure_neg_right, neg_sub]
    have hy₁ : commPure F a₁ (b₁ + b₂ + -b₂) c₁ = y₁ := by simp [y₁]
    have hy₂ : commPure F a₁ (-b₂) (c₁ - c₂ - c₁) = y₂ := by
      rw [sub_sub_cancel_left, commPure_neg_mid, commPure_neg_right, neg_neg]
    rwa [hx₃, hy₁, hy₂] at h0
  have hstep2 : CommAdaptiveFlipStep F S₁ S₂ :=
    commAdaptiveFlipStep_of_flip F (isCommFlip_of_pair F hpair2
      (by change x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R = x₁ ::ₘ x₃ ::ₘ x₂ ::ₘ R; rw [Multiset.cons_swap x₂ x₃])
      rfl)
  have hpair3 : IsCommFlipPair F x₂ y₂ (commPure F a₂ b₂ c₂) 0 := by
    have h0 := isCommFlipPair_mid_addLeft F (a₂ - a₁) a₁ b₂ c₂ c₂
    have hz₁ : commPure F (a₂ - a₁ + a₁) b₂ c₂ = commPure F a₂ b₂ c₂ := by simp
    have hz₂ : commPure F a₁ b₂ (c₂ - c₂) = 0 := by simp
    rwa [hz₁, hz₂] at h0
  have hstep3 : CommAdaptiveFlipStep F S₂ (S.consZero F) :=
    commAdaptiveFlipStep_of_flip F (isCommFlip_of_pair F hpair3
      (by
        change y₁ ::ₘ y₂ ::ₘ x₂ ::ₘ R = x₂ ::ₘ y₂ ::ₘ y₁ ::ₘ R
        rw [Multiset.cons_swap y₁ y₂, Multiset.cons_swap y₁ x₂, Multiset.cons_swap y₂ x₂])
      (by
        change 0 ::ₘ S.terms = commPure F a₂ b₂ c₂ ::ₘ 0 ::ₘ y₁ ::ₘ R
        rw [hS, Multiset.cons_swap (commPure F a₂ b₂ c₂) 0,
          Multiset.cons_swap (commPure F a₁ b₁ c₁) (commPure F a₂ b₂ c₂)]))
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep1)
      (Relation.ReflTransGen.single hstep2))
    (Relation.ReflTransGen.single hstep3)

/-- When `2 ≤ commTensorRank F T`, every `CommCoreStep` is realized by directed
`CommAdaptiveFlipStep`s. -/
theorem commAdaptiveFlipStep_of_coreStep {T : CommTensorSpace F U₁ U₂}
    (hr : 2 ≤ commTensorRank F T) {S₁ S₂ : CommTensorScheme F T}
    (h : CommCoreStep F S₁ S₂) :
    Relation.ReflTransGen (CommAdaptiveFlipStep F) S₁ S₂ := by
  rcases h with hf | hd | hi
  · exact Relation.ReflTransGen.single (commAdaptiveFlipStep_of_flip F hf)
  · exact Relation.ReflTransGen.single
      (commAdaptiveFlipStep_of_reduction F (isCommReduction_of_zero_cons F hd))
  · have hEq : S₂ = S₁.consZero F := CommTensorScheme.ext hi
    rw [hEq]
    exact commAdaptiveFlipStep_consZero F S₁ (hr.trans S₁.commTensorRank_le_rank)

/-! ### Splitting, combining, and normal form in `CommTensorSpace F U₁ U₂` -/

private lemma commCoreStep_split_left {T : CommTensorSpace F U₁ U₂}
    (S : CommTensorScheme F T) (a₁ a₂ b : U₁) (c : U₂)
    (R : Multiset (CommTensorSpace F U₁ U₂))
    (hS : S.terms = commPure F (a₁ + a₂) b c ::ₘ R) :
    ∃ S' : CommTensorScheme F T,
      S'.terms = commPure F a₁ b c ::ₘ commPure F a₂ b c ::ₘ R ∧
      Relation.ReflTransGen (CommCoreStep F) S S' := by
  have hR : ∀ x ∈ R, IsCommRankOne F x := fun x hx ↦
    S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem hx)
  let S' : CommTensorScheme F T :=
    { terms := commPure F a₁ b c ::ₘ commPure F a₂ b c ::ₘ R
      isRankOne := by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact isCommRankOne_commPure F _ _ _
        · rcases Multiset.mem_cons.1 hx with rfl | hx
          · exact isCommRankOne_commPure F _ _ _
          · exact hR x hx
      sum_eq := by
        have := S.sum_eq
        rw [hS, Multiset.sum_cons, commPure_add_left] at this
        simpa [add_assoc] using this }
  have h1 : CommCoreStep F S (S.consZero F) := Or.inr (Or.inr rfl)
  have hpair : IsCommFlipPair F (commPure F (a₁ + a₂) b c) 0
      (commPure F a₁ b c) (commPure F a₂ b c) := by
    have h0 := isCommFlipPair_mid_addLeft F (a₁ + a₂) (-a₂) b c (0 : U₂)
    have hzero : commPure F (-a₂) b (0 : U₂) = 0 := commPure_zero_right F (-a₂) b
    have hfst : commPure F (a₁ + a₂ + -a₂) b c = commPure F a₁ b c := by simp
    have hsnd : commPure F (-a₂) b ((0 : U₂) - c) = commPure F a₂ b c := by
      rw [zero_sub, commPure_neg_left, commPure_neg_right, neg_neg]
    rwa [hzero, hfst, hsnd] at h0
  have h2 : CommCoreStep F (S.consZero F) S' :=
    Or.inl (isCommFlip_of_pair F hpair
      (by change 0 ::ₘ S.terms = commPure F (a₁ + a₂) b c ::ₘ 0 ::ₘ R
          rw [hS, Multiset.cons_swap])
      rfl)
  exact ⟨S', rfl, Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
    (Relation.ReflTransGen.single h2)⟩

private lemma commCoreStep_split_mid {T : CommTensorSpace F U₁ U₂}
    (S : CommTensorScheme F T) (a b₁ b₂ : U₁) (c : U₂)
    (R : Multiset (CommTensorSpace F U₁ U₂))
    (hS : S.terms = commPure F a (b₁ + b₂) c ::ₘ R) :
    ∃ S' : CommTensorScheme F T,
      S'.terms = commPure F a b₁ c ::ₘ commPure F a b₂ c ::ₘ R ∧
      Relation.ReflTransGen (CommCoreStep F) S S' := by
  rw [commPure_swap F a (b₁ + b₂) c] at hS
  rcases commCoreStep_split_left F S b₁ b₂ a c R hS with ⟨S', hS', hr⟩
  rw [commPure_swap F b₁ a c, commPure_swap F b₂ a c] at hS'
  exact ⟨S', hS', hr⟩

private lemma commCoreStep_split_right {T : CommTensorSpace F U₁ U₂}
    (S : CommTensorScheme F T) (a b : U₁) (c₁ c₂ : U₂)
    (R : Multiset (CommTensorSpace F U₁ U₂))
    (hS : S.terms = commPure F a b (c₁ + c₂) ::ₘ R) :
    ∃ S' : CommTensorScheme F T,
      S'.terms = commPure F a b c₁ ::ₘ commPure F a b c₂ ::ₘ R ∧
      Relation.ReflTransGen (CommCoreStep F) S S' := by
  have hR : ∀ x ∈ R, IsCommRankOne F x := fun x hx ↦
    S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem hx)
  let S' : CommTensorScheme F T :=
    { terms := commPure F a b c₁ ::ₘ commPure F a b c₂ ::ₘ R
      isRankOne := by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact isCommRankOne_commPure F _ _ _
        · rcases Multiset.mem_cons.1 hx with rfl | hx
          · exact isCommRankOne_commPure F _ _ _
          · exact hR x hx
      sum_eq := by
        have := S.sum_eq
        rw [hS, Multiset.sum_cons, commPure_add_right] at this
        simpa [add_assoc] using this }
  have h1 : CommCoreStep F S (S.consZero F) := Or.inr (Or.inr rfl)
  have hpair : IsCommFlipPair F (commPure F a b (c₁ + c₂)) 0
      (commPure F a b c₁) (commPure F a b c₂) := by
    have h0 := isCommFlipPair_first_addRight F a b (0 : U₁) (c₁ + c₂) (-c₂)
    have hzero : commPure F a (0 : U₁) (-c₂) = 0 := commPure_zero_mid F a (-c₂)
    have hfst : commPure F a b (c₁ + c₂ + -c₂) = commPure F a b c₁ := by simp
    have hsnd : commPure F a ((0 : U₁) - b) (-c₂) = commPure F a b c₂ := by
      rw [zero_sub, commPure_neg_mid, commPure_neg_right, neg_neg]
    rwa [hzero, hfst, hsnd] at h0
  have h2 : CommCoreStep F (S.consZero F) S' :=
    Or.inl (isCommFlip_of_pair F hpair
      (by change 0 ::ₘ S.terms = commPure F a b (c₁ + c₂) ::ₘ 0 ::ₘ R
          rw [hS, Multiset.cons_swap])
      rfl)
  exact ⟨S', rfl, Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
    (Relation.ReflTransGen.single h2)⟩

private lemma commCoreStep_split_sum {ι W : Type*} [AddCommMonoid W]
    {T : CommTensorSpace F U₁ U₂} (φ : W → CommTensorSpace F U₁ U₂) (h0 : φ 0 = 0)
    (hsplit : ∀ (S : CommTensorScheme F T) (x y : W) (R : Multiset (CommTensorSpace F U₁ U₂)),
      S.terms = φ (x + y) ::ₘ R →
      ∃ S' : CommTensorScheme F T,
        S'.terms = φ x ::ₘ φ y ::ₘ R ∧ Relation.ReflTransGen (CommCoreStep F) S S')
    (s : Finset ι) (f : ι → W) :
    ∀ (S : CommTensorScheme F T) (R : Multiset (CommTensorSpace F U₁ U₂)),
      S.terms = φ (∑ i ∈ s, f i) ::ₘ R →
      ∃ S' : CommTensorScheme F T,
        S'.terms = (s.val.map fun i ↦ φ (f i)) + R ∧
        Relation.ReflTransGen (CommCoreStep F) S S' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S R hS
    rw [Finset.sum_empty, h0] at hS
    let S' : CommTensorScheme F T :=
      { terms := R
        isRankOne := fun x hx ↦ S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem hx)
        sum_eq := by have := S.sum_eq; rw [hS, Multiset.sum_cons, zero_add] at this; exact this }
    exact ⟨S', by simp [S'], Relation.ReflTransGen.single (Or.inr (Or.inl hS))⟩
  | @insert i s hi ih =>
    intro S R hS
    rw [Finset.sum_insert hi] at hS
    rcases hsplit S (f i) (∑ j ∈ s, f j) R hS with ⟨S₁, hS₁, hr₁⟩
    rw [Multiset.cons_swap] at hS₁
    rcases ih S₁ (φ (f i) ::ₘ R) hS₁ with ⟨S₂, hS₂, hr₂⟩
    refine ⟨S₂, ?_, hr₁.trans hr₂⟩
    rw [hS₂, Finset.insert_val_of_notMem hi, Multiset.map_cons]
    simp [Multiset.cons_add, Multiset.add_cons]

private lemma commCoreStep_combine_same {T : CommTensorSpace F U₁ U₂}
    (S : CommTensorScheme F T) (r₁ r₂ : F) (a b : U₁) (c : U₂)
    (R : Multiset (CommTensorSpace F U₁ U₂))
    (hS : S.terms = (r₁ • commPure F a b c) ::ₘ (r₂ • commPure F a b c) ::ₘ R) :
    ∃ S' : CommTensorScheme F T,
      S'.terms = ((r₁ + r₂) • commPure F a b c) ::ₘ R ∧
      Relation.ReflTransGen (CommCoreStep F) S S' := by
  have hR : ∀ x ∈ R, IsCommRankOne F x := fun x hx ↦
    S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  let S' : CommTensorScheme F T :=
    { terms := ((r₁ + r₂) • commPure F a b c) ::ₘ R
      isRankOne := by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact (isCommRankOne_commPure F a b c).smul F (r₁ + r₂)
        · exact hR x hx
      sum_eq := by
        have := S.sum_eq
        rw [hS, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, ← add_smul] at this
        simpa using this }
  have hpair : IsCommFlipPair F (r₁ • commPure F a b c) (r₂ • commPure F a b c)
      ((r₁ + r₂) • commPure F a b c) 0 := by
    have h0 := isCommFlipPair_first_addMid F a (r₁ • b) (r₂ • b) c c
    rw [commPure_smul_mid, commPure_smul_mid, ← add_smul, commPure_smul_mid,
      sub_self, commPure_zero_right] at h0
    exact h0
  have h1 : CommCoreStep F S (S'.consZero F) :=
    Or.inl (isCommFlip_of_pair F hpair hS
      (by change 0 ::ₘ ((r₁ + r₂) • commPure F a b c) ::ₘ R =
            ((r₁ + r₂) • commPure F a b c) ::ₘ 0 ::ₘ R
          rw [Multiset.cons_swap]))
  have h2 : CommCoreStep F (S'.consZero F) S' := Or.inr (Or.inl rfl)
  exact ⟨S', rfl, Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
    (Relation.ReflTransGen.single h2)⟩

section CommBasisConnectivity

variable {ι₁ ι₂ : Type*}

private noncomputable def canonicalCommScheme [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (T : CommTensorSpace F U₁ U₂) : CommTensorScheme F T := by
  classical
  let B := commTensorBasis F b₁ b₂
  exact
    { terms := (Finset.univ.filter fun p ↦ B.repr T p ≠ 0).val.map fun p ↦ B.repr T p • B p
      isRankOne := by
        intro x hx
        rcases Multiset.mem_map.1 hx with ⟨p, _, rfl⟩
        rw [commTensorBasis_apply]
        rcases p with ⟨s, k⟩
        induction s using Sym2.ind with
        | _ i j =>
          rw [commBasisElem_mk]
          exact (isCommRankOne_commPure F (b₁ i) (b₁ j) (b₂ k)).smul F _
      sum_eq := by
        change ∑ p ∈ Finset.univ.filter fun p ↦ B.repr T p ≠ 0, B.repr T p • B p = T
        rw [Finset.sum_subset (Finset.filter_subset _ Finset.univ)]
        · exact B.sum_repr T
        · intro p _ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          simp [hp] }

private lemma commCoreStep_expand_single_term [Finite ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    {T : CommTensorSpace F U₁ U₂} (S : CommTensorScheme F T)
    (a b : U₁) (c : U₂) (R : Multiset (CommTensorSpace F U₁ U₂))
    (hS : S.terms = commPure F a b c ::ₘ R) :
    ∃ (m : Multiset (F × Sym2 ι₁ × ι₂)) (S' : CommTensorScheme F T),
      S'.terms = (m.map fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) + R ∧
      Relation.ReflTransGen (CommCoreStep F) S S' := by
  classical
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  have ha : a = ∑ i : ι₁, b₁.repr a i • b₁ i := (b₁.sum_repr a).symm
  rw [ha] at hS
  rcases commCoreStep_split_sum F (fun u ↦ commPure F u b c) (commPure_zero_left F b c)
      (fun S' x y R' h ↦ commCoreStep_split_left F S' x y b c R' h)
      Finset.univ (fun i ↦ b₁.repr a i • b₁ i) S R hS with
    ⟨S₁, hS₁, hr₁⟩
  have hmid : ∀ (l : List ι₁) (Scur : CommTensorScheme F T)
      (Rcur : Multiset (CommTensorSpace F U₁ U₂)),
      Scur.terms = (l.map fun i ↦ commPure F (b₁.repr a i • b₁ i) b c : Multiset _) + Rcur →
      ∃ (m₂ : Multiset (F × ι₁ × ι₁)) (S₂ : CommTensorScheme F T),
        S₂.terms = (m₂.map fun q ↦ commPure F (q.1 • b₁ q.2.1) (b₁ q.2.2) c) + Rcur ∧
        Relation.ReflTransGen (CommCoreStep F) Scur S₂ := by
    intro l
    induction l with
    | nil =>
      intro Scur Rcur hcur
      exact ⟨0, Scur, by simpa using hcur, Relation.ReflTransGen.refl⟩
    | cons i ls ih =>
      intro Scur Rcur hcur
      have hcur' : Scur.terms =
          commPure F (b₁.repr a i • b₁ i) (∑ j : ι₁, b₁.repr b j • b₁ j) c ::ₘ
          ((ls.map fun i' ↦ commPure F (b₁.repr a i' • b₁ i') b c : Multiset _) + Rcur) := by
        rw [b₁.sum_repr b, hcur, List.map_cons, ← Multiset.cons_coe, Multiset.cons_add]
      rcases commCoreStep_split_sum F (fun v ↦ commPure F (b₁.repr a i • b₁ i) v c)
          (commPure_zero_mid F (b₁.repr a i • b₁ i) c)
          (fun S' x y R' h ↦ commCoreStep_split_mid F S' (b₁.repr a i • b₁ i) x y c R' h)
          Finset.univ (fun j ↦ b₁.repr b j • b₁ j) Scur _ hcur' with ⟨Smid, hSmid, hrmid⟩
      have hSmid' : Smid.terms =
          (ls.map fun i' ↦ commPure F (b₁.repr a i' • b₁ i') b c : Multiset _) +
          ((Finset.univ.val.map fun j ↦
              commPure F ((b₁.repr a i * b₁.repr b j) • b₁ i) (b₁ j) c) + Rcur) := by
        rw [hSmid]
        have hmap : (Finset.univ.val.map fun j ↦
            commPure F (b₁.repr a i • b₁ i) (b₁.repr b j • b₁ j) c) =
          (Finset.univ.val.map fun j ↦
            commPure F ((b₁.repr a i * b₁.repr b j) • b₁ i) (b₁ j) c) := by
          congr 1; funext j
          rw [commPure_smul_mid, commPure_smul_left, commPure_smul_left, mul_comm, mul_smul]
        rw [hmap]
        abel
      rcases ih Smid _ hSmid' with ⟨m₂, S₂, hS₂, hr₂⟩
      refine ⟨m₂ + Finset.univ.val.map (fun j ↦ (b₁.repr a i * b₁.repr b j, i, j)), S₂, ?_,
        hrmid.trans hr₂⟩
      rw [hS₂, Multiset.map_add, Multiset.map_map]
      simp only [Function.comp_def, add_assoc]
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : List ι₁, (l₁ : Multiset ι₁) = Finset.univ.val :=
    Quotient.exists_rep _
  rw [← hl₁] at hS₁
  rcases hmid l₁ S₁ R (by simpa using hS₁) with ⟨m₂, S₂, hS₂, hr₂⟩
  have hright : ∀ (l : List (F × ι₁ × ι₁)) (Scur : CommTensorScheme F T)
      (Rcur : Multiset (CommTensorSpace F U₁ U₂)),
      Scur.terms = (l.map fun q ↦ commPure F (q.1 • b₁ q.2.1) (b₁ q.2.2) c : Multiset _) + Rcur →
      ∃ (m₃ : Multiset (F × Sym2 ι₁ × ι₂)) (S₃ : CommTensorScheme F T),
        S₃.terms = (m₃.map fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) + Rcur ∧
        Relation.ReflTransGen (CommCoreStep F) Scur S₃ := by
    intro l
    induction l with
    | nil =>
      intro Scur Rcur hcur
      exact ⟨0, Scur, by simpa using hcur, Relation.ReflTransGen.refl⟩
    | cons q qs ih =>
      intro Scur Rcur hcur
      have hcur' : Scur.terms =
          commPure F (q.1 • b₁ q.2.1) (b₁ q.2.2) (∑ k : ι₂, b₂.repr c k • b₂ k) ::ₘ
          ((qs.map fun q' ↦ commPure F (q'.1 • b₁ q'.2.1) (b₁ q'.2.2) c : Multiset _) +
            Rcur) := by
        rw [b₂.sum_repr c, hcur, List.map_cons, ← Multiset.cons_coe, Multiset.cons_add]
      rcases commCoreStep_split_sum F (fun w ↦ commPure F (q.1 • b₁ q.2.1) (b₁ q.2.2) w)
          (commPure_zero_right F (q.1 • b₁ q.2.1) (b₁ q.2.2))
          (fun S' x y R' h ↦ commCoreStep_split_right F S' (q.1 • b₁ q.2.1) (b₁ q.2.2) x y R' h)
          Finset.univ (fun k ↦ b₂.repr c k • b₂ k) Scur _ hcur' with ⟨Sr, hSr, hrr⟩
      have hSr' : Sr.terms =
          (qs.map fun q' ↦ commPure F (q'.1 • b₁ q'.2.1) (b₁ q'.2.2) c : Multiset _) +
          ((Finset.univ.val.map fun k ↦
              (q.1 * b₂.repr c k) • commBasisElem F b₁ b₂ (s(q.2.1, q.2.2), k)) + Rcur) := by
        rw [hSr]
        have hmap : (Finset.univ.val.map fun k ↦
            commPure F (q.1 • b₁ q.2.1) (b₁ q.2.2) (b₂.repr c k • b₂ k)) =
          (Finset.univ.val.map fun k ↦
            (q.1 * b₂.repr c k) • commBasisElem F b₁ b₂ (s(q.2.1, q.2.2), k)) := by
          congr 1; funext k
          rw [commPure_smul_right, commPure_smul_left, mul_comm, mul_smul, commBasisElem_mk]
        rw [hmap]
        abel
      rcases ih Sr _ hSr' with ⟨m₃, S₃, hS₃, hr₃⟩
      refine ⟨m₃ + Finset.univ.val.map (fun k ↦ (q.1 * b₂.repr c k, s(q.2.1, q.2.2), k)), S₃, ?_,
        hrr.trans hr₃⟩
      rw [hS₃, Multiset.map_add, Multiset.map_map]
      simp only [Function.comp_def, add_assoc]
  obtain ⟨l₂, hl₂⟩ : ∃ l₂ : List (F × ι₁ × ι₁), (l₂ : Multiset _) = m₂ := Quotient.exists_rep _
  rw [← hl₂] at hS₂
  rcases hright l₂ S₂ R (by simpa using hS₂) with ⟨m₃, S₃, hS₃, hr₃⟩
  exact ⟨m₃, S₃, hS₃, (hr₁.trans hr₂).trans hr₃⟩

private lemma commCoreStep_expand_all [Finite ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    {T : CommTensorSpace F U₁ U₂} (S : CommTensorScheme F T) :
    ∃ (m : Multiset (F × Sym2 ι₁ × ι₂)) (S' : CommTensorScheme F T),
      S'.terms = m.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) ∧
      Relation.ReflTransGen (CommCoreStep F) S S' := by
  have hgen : ∀ (l : List (CommTensorSpace F U₁ U₂)) (Scur : CommTensorScheme F T)
      (mAcc : Multiset (F × Sym2 ι₁ × ι₂)),
      Scur.terms = (l : Multiset _) + mAcc.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) →
      ∃ (m : Multiset (F × Sym2 ι₁ × ι₂)) (S' : CommTensorScheme F T),
        S'.terms = m.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) ∧
        Relation.ReflTransGen (CommCoreStep F) Scur S' := by
    intro l
    induction l with
    | nil =>
      intro Scur mAcc hcur
      exact ⟨mAcc, Scur, by simpa using hcur, Relation.ReflTransGen.refl⟩
    | cons t ts ih =>
      intro Scur mAcc hcur
      have ht : IsCommRankOne F t := Scur.isRankOne t (hcur ▸ by simp)
      rcases (isCommRankOne_iff F).1 ht with ⟨a, b, c, rfl⟩
      have hcur' : Scur.terms = commPure F a b c ::ₘ
          ((ts : Multiset _) + mAcc.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2)) := by
        rw [hcur, ← Multiset.cons_coe, Multiset.cons_add]
      rcases commCoreStep_expand_single_term F b₁ b₂ Scur a b c _ hcur' with ⟨m₁, S₁, hS₁, hr₁⟩
      have hS₁' : S₁.terms = (ts : Multiset _) +
          (m₁ + mAcc).map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) := by
        rw [hS₁, Multiset.map_add]
        abel
      rcases ih S₁ (m₁ + mAcc) hS₁' with ⟨m', S', hS', hr₂⟩
      exact ⟨m', S', hS', hr₁.trans hr₂⟩
  obtain ⟨l, hl⟩ : ∃ l : List (CommTensorSpace F U₁ U₂), (l : Multiset _) = S.terms :=
    Quotient.exists_rep _
  exact hgen l S 0 (by simp [hl])

private lemma commCoreStep_reduce_monomials [Fintype ι₁] [Fintype ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    {T : CommTensorSpace F U₁ U₂} :
    ∀ (n : ℕ) (m : Multiset (F × Sym2 ι₁ × ι₂)) (S : CommTensorScheme F T),
      m.card = n →
      S.terms = m.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) →
      Relation.ReflTransGen (CommCoreStep F) S (canonicalCommScheme F b₁ b₂ T) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m S hcard hS
    by_cases hzero : ∃ q ∈ m, q.1 = 0
    · rcases hzero with ⟨⟨r, p⟩, hmem, hr0⟩
      subst hr0
      rcases Multiset.exists_cons_of_mem hmem with ⟨m', hm'⟩
      have hS0 : S.terms = 0 ::ₘ m'.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) := by
        rw [hS, hm', Multiset.map_cons, zero_smul]
      let S₁ : CommTensorScheme F T :=
        { terms := m'.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2)
          isRankOne := fun x hx ↦ S.isRankOne x (hS0 ▸ Multiset.mem_cons_of_mem hx)
          sum_eq := by
            have := S.sum_eq; rw [hS0, Multiset.sum_cons, zero_add] at this; exact this }
      have hstep : CommCoreStep F S S₁ := Or.inr (Or.inl hS0)
      have hlt : m'.card < n := by rw [← hcard, hm', Multiset.card_cons]; omega
      exact (Relation.ReflTransGen.single hstep).trans (ih m'.card hlt m' S₁ rfl rfl)
    · push Not at hzero
      by_cases hdup : (m.map Prod.snd).Nodup
      · have heq : S = canonicalCommScheme F b₁ b₂ T := by
          let B := commTensorBasis F b₁ b₂
          have hcoeff : ∀ p : Sym2 ι₁ × ι₂,
              B.repr T p = if h : ∃ r, (r, p) ∈ m then h.choose else 0 := by
            intro p
            have hT : T = (m.map (fun q ↦ q.1 • B q.2)).sum := by
              rw [← S.sum_eq, hS]
              congr 1
              refine Multiset.map_congr rfl fun q _ ↦ ?_
              rw [commTensorBasis_apply]
            rw [hT, map_multiset_sum, Multiset.map_map]
            have hsum_apply : ∀ (m₀ : Multiset (F × Sym2 ι₁ × ι₂)),
                ((m₀.map (B.repr.toLinearMap ∘ fun q ↦ q.1 • B q.2)).sum) p =
                (m₀.map (fun q ↦ if q.2 = p then q.1 else 0)).sum := by
              intro m₀
              induction m₀ using Multiset.induction_on with
              | empty => simp
              | @cons q m₀ ihm =>
                rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
                  Finsupp.coe_add, Pi.add_apply, ihm]
                congr 1
                simp only [Function.comp_apply, LinearEquiv.coe_coe, map_smul, B.repr_self,
                  Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
                  mul_zero]
            change ((m.map (B.repr.toLinearMap ∘ fun q ↦ q.1 • B q.2)).sum) p = _
            rw [hsum_apply]
            split_ifs with hex
            · let r := hex.choose
              have hr : (r, p) ∈ m := hex.choose_spec
              rcases Multiset.exists_cons_of_mem hr with ⟨m', hm'⟩
              conv_lhs => rw [hm']
              rw [Multiset.map_cons, Multiset.sum_cons]
              simp only [↓reduceIte]
              have hrest : (m'.map (fun q ↦ if q.2 = p then q.1 else 0)).sum = 0 := by
                have hp_not : p ∉ m'.map Prod.snd := by
                  rw [hm', Multiset.map_cons, Multiset.nodup_cons] at hdup
                  exact hdup.1
                have hzero_map : m'.map (fun q ↦ if q.2 = p then q.1 else 0) =
                    m'.map (fun _ ↦ (0 : F)) := by
                  refine Multiset.map_congr rfl fun q hq ↦ ?_
                  have hne : q.2 ≠ p := fun hqp ↦
                    hp_not (Multiset.mem_map.2 ⟨q, hq, hqp⟩)
                  simp [hne]
                rw [hzero_map, Multiset.map_const', Multiset.sum_replicate, smul_zero]
              rw [hrest, add_zero]
            · have hzero_map : m.map (fun q ↦ if q.2 = p then q.1 else 0) =
                  m.map (fun _ ↦ (0 : F)) := by
                refine Multiset.map_congr rfl fun q hq ↦ ?_
                have hne : q.2 ≠ p := fun hqp ↦ hex ⟨q.1, hqp ▸ hq⟩
                simp [hne]
              rw [hzero_map, Multiset.map_const', Multiset.sum_replicate, smul_zero]
          have hm_mem : ∀ q ∈ m, q.1 = B.repr T q.2 := by
            intro ⟨r, p⟩ hmem
            have h1 := hcoeff p
            have hex : ∃ r', (r', p) ∈ m := ⟨r, hmem⟩
            simp only [hex, ↓reduceDIte] at h1
            have huniq : hex.choose = r := by
              rcases Multiset.exists_cons_of_mem hmem with ⟨m', hm'⟩
              have hmem' : (hex.choose, p) ∈ (r, p) ::ₘ m' := hm' ▸ hex.choose_spec
              rcases Multiset.mem_cons.1 hmem' with heq' | hmem''
              · exact congrArg Prod.fst heq'
              · rw [hm', Multiset.map_cons, Multiset.nodup_cons] at hdup
                exact absurd (Multiset.mem_map.2 ⟨(hex.choose, p), hmem'', rfl⟩) hdup.1
            rw [h1, huniq]
          have hsupp : m.map Prod.snd = (Finset.univ.filter fun p ↦ B.repr T p ≠ 0).val := by
            refine (Multiset.Nodup.ext hdup (Finset.nodup _)).2 fun p ↦ ?_
            simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨⟨r, p'⟩, hmem, rfl⟩
              rw [← hm_mem (r, p') hmem]
              exact hzero (r, p') hmem
            · intro hne
              have h1 := hcoeff p
              by_contra hnot
              have hnot' : ¬ ∃ r, (r, p) ∈ m := fun ⟨r, hr⟩ ↦ hnot ⟨(r, p), hr, rfl⟩
              simp only [hnot', ↓reduceDIte] at h1
              exact hne h1
          apply CommTensorScheme.ext
          rw [hS]
          have hS_rew : m.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) =
              (m.map Prod.snd).map (fun p ↦ B.repr T p • B p) := by
            rw [Multiset.map_map]
            refine Multiset.map_congr rfl fun q hq ↦ ?_
            simp only [Function.comp_def, hm_mem q hq, B, commTensorBasis_apply]
          rw [hS_rew, hsupp]
          rfl
        rw [heq]
      · have hexdup : ∃ (r₁ r₂ : F) (p : Sym2 ι₁ × ι₂) (m' : Multiset (F × Sym2 ι₁ × ι₂)),
            m = (r₁, p) ::ₘ (r₂, p) ::ₘ m' := by
          obtain ⟨l, rfl⟩ : ∃ l : List (F × Sym2 ι₁ × ι₂), (l : Multiset _) = m :=
            Quotient.exists_rep m
          have hlnodup : ¬ (l.map Prod.snd).Nodup := by simpa using hdup
          have hfind : ∀ (xs : List (F × Sym2 ι₁ × ι₂)), ¬ (xs.map Prod.snd).Nodup →
              ∃ (r₁ r₂ : F) (p : Sym2 ι₁ × ι₂) (m' : Multiset (F × Sym2 ι₁ × ι₂)),
                (xs : Multiset _) = (r₁, p) ::ₘ (r₂, p) ::ₘ m' := by
            intro xs
            induction xs with
            | nil => intro h; exact absurd List.nodup_nil h
            | cons x xs ihx =>
              intro hnot
              rw [List.map_cons, List.nodup_cons] at hnot
              by_cases hmem : x.2 ∈ xs.map Prod.snd
              · rcases List.mem_map.1 hmem with ⟨y, hy, hyx⟩
                rcases Multiset.exists_cons_of_mem (Multiset.mem_coe.2 hy) with ⟨m', hm'⟩
                refine ⟨x.1, y.1, x.2, m', ?_⟩
                have hx : x = (x.1, x.2) := rfl
                have hy' : y = (y.1, x.2) := Prod.ext rfl hyx
                calc ((x :: xs : List _) : Multiset _)
                    = x ::ₘ (xs : Multiset _) := rfl
                  _ = (x.1, x.2) ::ₘ (y ::ₘ m') := by rw [hm', ← hx]
                  _ = (x.1, x.2) ::ₘ (y.1, x.2) ::ₘ m' := by rw [← hy']
              · have hsub : ¬ (xs.map Prod.snd).Nodup := fun hnd ↦ hnot ⟨hmem, hnd⟩
                rcases ihx hsub with ⟨r₁, r₂, p, m', hm'⟩
                refine ⟨r₁, r₂, p, x ::ₘ m', ?_⟩
                change x ::ₘ (xs : Multiset _) = _
                rw [hm', Multiset.cons_swap x (r₁, p), Multiset.cons_swap x (r₂, p)]
          exact hfind l hlnodup
        rcases hexdup with ⟨r₁, r₂, ⟨s, k⟩, m', hm'⟩
        induction s using Sym2.ind with
        | _ i j =>
          have hS' : S.terms = (r₁ • commPure F (b₁ i) (b₁ j) (b₂ k)) ::ₘ
              (r₂ • commPure F (b₁ i) (b₁ j) (b₂ k)) ::ₘ
              m'.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) := by
            rw [hS, hm', Multiset.map_cons, Multiset.map_cons, commBasisElem_mk]
          rcases commCoreStep_combine_same F S r₁ r₂ (b₁ i) (b₁ j) (b₂ k) _ hS' with
            ⟨S₁, hS₁, hreach1⟩
          let m₁ : Multiset (F × Sym2 ι₁ × ι₂) := (r₁ + r₂, s(i, j), k) ::ₘ m'
          have hS₁' : S₁.terms = m₁.map (fun q ↦ q.1 • commBasisElem F b₁ b₂ q.2) := by
            simpa [m₁, commBasisElem_mk] using hS₁
          have hlt : m₁.card < n := by rw [← hcard, hm']; simp [m₁]
          exact hreach1.trans (ih m₁.card hlt m₁ S₁ rfl hS₁')

private lemma commCoreStep_symm_trans {T : CommTensorSpace F U₁ U₂}
    {A B : CommTensorScheme F T} (h : Relation.ReflTransGen (CommCoreStep F) A B) :
    Relation.ReflTransGen (CommCoreStep F) B A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- Any two `CommTensorScheme F T` over finite-dimensional spaces are connected by
`CommCoreStep`s. -/
theorem commCoreStep_connected [Finite ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    {T : CommTensorSpace F U₁ U₂} (S₁ S₂ : CommTensorScheme F T) :
    Relation.ReflTransGen (CommCoreStep F) S₁ S₂ := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  rcases commCoreStep_expand_all F b₁ b₂ S₁ with ⟨m₁, T₁, hT₁, hr₁⟩
  rcases commCoreStep_expand_all F b₁ b₂ S₂ with ⟨m₂, T₂, hT₂, hr₂⟩
  have hc₁ := hr₁.trans (commCoreStep_reduce_monomials F b₁ b₂ m₁.card m₁ T₁ rfl hT₁)
  have hc₂ := hr₂.trans (commCoreStep_reduce_monomials F b₁ b₂ m₂.card m₂ T₂ rfl hT₂)
  exact hc₁.trans (commCoreStep_symm_trans F hc₂)

/-- Weak connectivity of the commutative adaptive flip graph for any tensor `T` in a
finite-dimensional `CommTensorSpace F U₁ U₂` over any field `F`. -/
theorem commAdaptiveFlipGraph_connected [Finite ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (T : CommTensorSpace F U₁ U₂) :
    (commAdaptiveFlipGraph F T).Connected := by
  refine ⟨fun S₁ S₂ ↦ ?_⟩
  have h := commCoreStep_connected F b₁ b₂ S₁ S₂
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hstep ih => exact ih.trans (commAdaptiveFlipGraph_reachable_of_coreStep F hstep)

/-- Strong (directed) connectivity of the commutative adaptive flip graph for any commutative
tensor `T` of commutative rank at least `2` over any field `F`. -/
theorem commAdaptiveFlip_strongly_connected [Finite ι₁] [Finite ι₂]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    {T : CommTensorSpace F U₁ U₂} (hr : 2 ≤ commTensorRank F T)
    (S₁ S₂ : CommTensorScheme F T) :
    Relation.ReflTransGen (CommAdaptiveFlipStep F) S₁ S₂ := by
  have h := commCoreStep_connected F b₁ b₂ S₁ S₂
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (commAdaptiveFlipStep_of_coreStep F hr hstep)

end CommBasisConnectivity

end CommCoreStep

/-! ### Specialization to `(l, m, n)` commutative matrix multiplication (Theorem 3.5) -/

section CommMatMulConnectivity

variable (F : Type*) [Field F]

/-- Basis index type for `CommInputSpace F l m n`: matrix coordinates of `A` or `B`. -/
abbrev CommInputIdx (l m n : ℕ) :=
  (Fin l × Fin m) ⊕ (Fin m × Fin n)

/-- Standard basis of `CommInputSpace F l m n` indexed by `(Fin l × Fin m) ⊕ (Fin m × Fin n)`. -/
noncomputable def commInputBasis (l m n : ℕ) :
    Module.Basis (CommInputIdx l m n) F (CommInputSpace F l m n) :=
  Module.Basis.ofEquivFun
    { toFun := fun u x ↦ match x with
        | Sum.inl (i, j) => u.1 i j
        | Sum.inr (j, k) => u.2 j k
      invFun := fun f ↦
        (Matrix.of fun i j ↦ f (Sum.inl (i, j)), Matrix.of fun j k ↦ f (Sum.inr (j, k)))
      map_add' := fun _ _ ↦ by funext x; rcases x with ⟨i, j⟩ | ⟨j, k⟩ <;> rfl
      map_smul' := fun _ _ ↦ by funext x; rcases x with ⟨i, j⟩ | ⟨j, k⟩ <;> rfl
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
      right_inv := fun f ↦ by funext x; rcases x with ⟨i, j⟩ | ⟨j, k⟩ <;> rfl }

/-- Standard basis of `CommOutputSpace F n l` indexed by `Fin n × Fin l`. -/
noncomputable def commOutputBasis (n l : ℕ) :
    Module.Basis (Fin n × Fin l) F (CommOutputSpace F n l) :=
  Module.Basis.ofEquivFun
    { toFun := fun M ki ↦ M ki.1 ki.2
      invFun := fun f ↦ Matrix.of fun k i ↦ f (k, i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `commInputBasis` applied to `Sum.inl (i, j)` equals `commMatUnitA F l m n i j`. -/
theorem commInputBasis_inl (l m n : ℕ) (i : Fin l) (j : Fin m) :
    commInputBasis F l m n (Sum.inl (i, j)) = commMatUnitA F l m n i j := by
  apply (commInputBasis F l m n).repr.injective
  ext x
  rw [Module.Basis.repr_self]
  rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [commInputBasis, matUnit_apply, Finsupp.single_apply]

/-- `commInputBasis` applied to `Sum.inr (j, k)` equals `commMatUnitB F l m n j k`. -/
theorem commInputBasis_inr (l m n : ℕ) (j : Fin m) (k : Fin n) :
    commInputBasis F l m n (Sum.inr (j, k)) = commMatUnitB F l m n j k := by
  apply (commInputBasis F l m n).repr.injective
  ext x
  rw [Module.Basis.repr_self]
  rcases x with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [commInputBasis, matUnit_apply, Finsupp.single_apply]

/-- `commOutputBasis` applied to `(k, i)` equals `matUnit F k i`. -/
theorem commOutputBasis_apply (n l : ℕ) (k : Fin n) (i : Fin l) :
    commOutputBasis F n l (k, i) = matUnit F k i := by
  apply (commOutputBasis F n l).repr.injective
  ext x
  rw [Module.Basis.repr_self]
  change Finsupp.single (k, i) (1 : F) x = matUnit F k i x.1 x.2
  rcases x with ⟨a, b⟩
  simp [Finsupp.single_apply, matUnit_apply]

/-- Coordinate map specialized to `CommMatMulTensorSpace F l m n`. -/
noncomputable def commMatMulCoord (l m n : ℕ) :
    CommMatMulTensorSpace F l m n →ₗ[F] (Sym2 (CommInputIdx l m n) × (Fin n × Fin l) → F) :=
  commTensorCoord F (commInputBasis F l m n) (commOutputBasis F n l)

/-- Unfolding equation for `commMatMulCoord`. -/
theorem commMatMulCoord_eq (l m n : ℕ) :
    commMatMulCoord F l m n =
      commTensorCoord F (commInputBasis F l m n) (commOutputBasis F n l) := by
  rfl

/-- Explicit evaluation of `commMatMulCoord` on `commPure` at a mixed `(A, B)` pair. -/
theorem commMatMulCoord_commPure_AB (l m n : ℕ)
    (X₁ X₂ : Matrix (Fin l) (Fin m) F) (Y₁ Y₂ : Matrix (Fin m) (Fin n) F)
    (W : Matrix (Fin n) (Fin l) F)
    (i : Fin l) (j₁ j₂ : Fin m) (k : Fin n) (k' : Fin n) (i' : Fin l) :
    commMatMulCoord F l m n (commPure F (X₁, Y₁) (X₂, Y₂) W)
        (s(Sum.inl (i, j₁), Sum.inr (j₂, k)), (k', i')) =
      (X₁ i j₁ * Y₂ j₂ k + X₂ i j₁ * Y₁ j₂ k) * W k' i' := by
  rw [commMatMulCoord, commTensorCoord_commPure_ne F _ _ _ _ _ (by simp)]
  change (X₁ i j₁ * Y₂ j₂ k + Y₁ j₂ k * X₂ i j₁) * W k' i' = _
  ring

/-- Explicit evaluation of `commMatMulCoord` on `commPure` at a diagonal `(A, A)` pair. -/
theorem commMatMulCoord_commPure_AA_diag (l m n : ℕ)
    (X₁ X₂ : Matrix (Fin l) (Fin m) F) (Y₁ Y₂ : Matrix (Fin m) (Fin n) F)
    (W : Matrix (Fin n) (Fin l) F)
    (i : Fin l) (j : Fin m) (k' : Fin n) (i' : Fin l) :
    commMatMulCoord F l m n (commPure F (X₁, Y₁) (X₂, Y₂) W)
        (s(Sum.inl (i, j), Sum.inl (i, j)), (k', i')) =
      X₁ i j * X₂ i j * W k' i' :=
  commTensorCoord_commPure_diag F (commInputBasis F l m n) (commOutputBasis F n l)
    (X₁, Y₁) (X₂, Y₂) W (Sum.inl (i, j)) (k', i')

/-- Explicit evaluation of `commMatMulCoord` on `commPure` at an off-diagonal `(A, A)` pair. -/
theorem commMatMulCoord_commPure_AA_off (l m n : ℕ)
    (X₁ X₂ : Matrix (Fin l) (Fin m) F) (Y₁ Y₂ : Matrix (Fin m) (Fin n) F)
    (W : Matrix (Fin n) (Fin l) F)
    (i : Fin l) {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) (k' : Fin n) (i' : Fin l) :
    commMatMulCoord F l m n (commPure F (X₁, Y₁) (X₂, Y₂) W)
        (s(Sum.inl (i, j₁), Sum.inl (i, j₂)), (k', i')) =
      (X₁ i j₁ * X₂ i j₂ + X₂ i j₁ * X₁ i j₂) * W k' i' := by
  have hne : (Sum.inl (i, j₁) : CommInputIdx l m n) ≠ Sum.inl (i, j₂) := fun h ↦
    hj (Prod.mk.inj (Sum.inl.inj h)).2
  rw [commMatMulCoord, commTensorCoord_commPure_ne F _ _ _ _ _ hne]
  change (X₁ i j₁ * X₂ i j₂ + X₁ i j₂ * X₂ i j₁) * W k' i' = _
  ring

/-- Explicit evaluation of `commMatMulCoord` on `commPure` at a diagonal `(B, B)` pair. -/
theorem commMatMulCoord_commPure_BB_diag (l m n : ℕ)
    (X₁ X₂ : Matrix (Fin l) (Fin m) F) (Y₁ Y₂ : Matrix (Fin m) (Fin n) F)
    (W : Matrix (Fin n) (Fin l) F)
    (j : Fin m) (k : Fin n) (k' : Fin n) (i' : Fin l) :
    commMatMulCoord F l m n (commPure F (X₁, Y₁) (X₂, Y₂) W)
        (s(Sum.inr (j, k), Sum.inr (j, k)), (k', i')) =
      Y₁ j k * Y₂ j k * W k' i' :=
  commTensorCoord_commPure_diag F (commInputBasis F l m n) (commOutputBasis F n l)
    (X₁, Y₁) (X₂, Y₂) W (Sum.inr (j, k)) (k', i')

/-- Coordinates of `commMatMulTensor F l m n`: equal to `1` on
`(s(Sum.inl (i, j), Sum.inr (j, k)), (k, i))` and `0` elsewhere. -/
theorem commMatMulCoord_commMatMulTensor (l m n : ℕ)
    (sk : Sym2 (CommInputIdx l m n) × (Fin n × Fin l)) :
    commMatMulCoord F l m n (commMatMulTensor F l m n) sk =
      ∑ i : Fin l, ∑ j : Fin m, ∑ k : Fin n,
        if (s(Sum.inl (i, j), Sum.inr (j, k)), (k, i)) = sk then 1 else 0 := by
  rw [commMatMulTensor_eq_sum, map_sum]
  simp only [Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← commInputBasis_inl, ← commInputBasis_inr, ← commOutputBasis_apply, commMatMulCoord]
  have h := commTensorCoord_commBasisElem F (commInputBasis F l m n) (commOutputBasis F n l)
    (s(Sum.inl (i, j), Sum.inr (j, k)), (k, i)) sk
  rw [commBasisElem_mk] at h
  convert h

/-- Mixed `(A, B)` coordinate of `commMatMulTensor F l m n`. -/
theorem commMatMulCoord_commMatMulTensor_AB (l m n : ℕ)
    (i i' : Fin l) (j₁ j₂ : Fin m) (k k' : Fin n) :
    commMatMulCoord F l m n (commMatMulTensor F l m n)
        (s(Sum.inl (i, j₁), Sum.inr (j₂, k)), (k', i')) =
      if i = i' ∧ j₁ = j₂ ∧ k = k' then 1 else 0 := by
  classical
  rw [commMatMulCoord_commMatMulTensor]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single k]
      · have hiff :
            ((s(Sum.inl (i, j₁), Sum.inr (j₁, k)), (k, i)) =
              (s(Sum.inl (i, j₁), Sum.inr (j₂, k)), (k', i'))) ↔
            (i = i' ∧ j₁ = j₂ ∧ k = k') := by
          simp only [Prod.mk.injEq, Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq,
            and_false, or_false, true_and, and_true]
          tauto
        simp [hiff]
      · intro k₀ _ hk₀
        have hne : (s(Sum.inl (i, j₁), Sum.inr (j₁, k₀)), (k₀, i)) ≠
            (s(Sum.inl (i, j₁), Sum.inr (j₂, k)), (k', i')) := by
          intro h
          have hs := congrArg Prod.fst h
          rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · cases h2; exact hk₀ rfl
          · cases h1
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro j₀ _ hj₀
      refine Finset.sum_eq_zero fun k₀ _ ↦ ?_
      have hne : (s(Sum.inl (i, j₀), Sum.inr (j₀, k₀)), (k₀, i)) ≠
          (s(Sum.inl (i, j₁), Sum.inr (j₂, k)), (k', i')) := by
        intro h
        have hs := congrArg Prod.fst h
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
        · cases h1; exact hj₀ rfl
        · cases h1
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j₁) hj
  · intro i₀ _ hi₀
    refine Finset.sum_eq_zero fun j₀ _ ↦ Finset.sum_eq_zero fun k₀ _ ↦ ?_
    have hne : (s(Sum.inl (i₀, j₀), Sum.inr (j₀, k₀)), (k₀, i₀)) ≠
        (s(Sum.inl (i, j₁), Sum.inr (j₂, k)), (k', i')) := by
      intro h
      have hs := congrArg Prod.fst h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1; exact hi₀ rfl
      · cases h1
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma commMatMulCoord_commMatMulTensor_AA (l m n : ℕ)
    (i₁ i₂ : Fin l) (j₁ j₂ : Fin m) (k' : Fin n) (i' : Fin l) :
    commMatMulCoord F l m n (commMatMulTensor F l m n)
        (s(Sum.inl (i₁, j₁), Sum.inl (i₂, j₂)), (k', i')) = 0 := by
  classical
  rw [commMatMulCoord_commMatMulTensor]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : (s(Sum.inl (i, j), Sum.inr (j, k)), (k, i)) ≠
      (s(Sum.inl (i₁, j₁), Sum.inl (i₂, j₂)), (k', i')) := by
    intro h
    have hs := congrArg Prod.fst h
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2
  simp [hne]

private lemma commMatMulCoord_commMatMulTensor_BB (l m n : ℕ)
    (j₁ j₂ : Fin m) (k₁ k₂ : Fin n) (k' : Fin n) (i' : Fin l) :
    commMatMulCoord F l m n (commMatMulTensor F l m n)
        (s(Sum.inr (j₁, k₁), Sum.inr (j₂, k₂)), (k', i')) = 0 := by
  classical
  rw [commMatMulCoord_commMatMulTensor]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : (s(Sum.inl (i, j), Sum.inr (j, k)), (k, i)) ≠
      (s(Sum.inr (j₁, k₁), Sum.inr (j₂, k₂)), (k', i')) := by
    intro h
    have hs := congrArg Prod.fst h
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  simp [hne]

/-- Whenever `1 ≤ l`, `1 ≤ m`, `1 ≤ n`, and `2 ≤ l * m * n`, the `(l, m, n)` commutative matrix
multiplication tensor has commutative rank at least `2` over every field `F` (including
`ZMod 2`). -/
theorem two_le_commTensorRank_matMulTensor {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n) :
    2 ≤ commTensorRank F (commMatMulTensor F l m n) := by
  by_contra hlt
  have hle : commTensorRank F (commMatMulTensor F l m n) ≤ 1 := by omega
  rcases (commTensorRank_le_iff F).1 hle with ⟨t, ht, hsum⟩
  rw [Fin.sum_univ_one] at hsum
  rcases (isCommRankOne_iff F).1 (ht 0) with ⟨⟨X₁, Y₁⟩, ⟨X₂, Y₂⟩, W, h0⟩
  have hM : commMatMulTensor F l m n = commPure F (X₁, Y₁) (X₂, Y₂) W := hsum.symm.trans h0
  have hdiag : ∀ (i : Fin l) (j : Fin m) (k : Fin n),
      (X₁ i j * Y₂ j k + X₂ i j * Y₁ j k) * W k i = 1 := by
    intro i j k
    have h := congrArg (fun T ↦ commMatMulCoord F l m n T
      (s(Sum.inl (i, j), Sum.inr (j, k)), (k, i))) hM
    rw [commMatMulCoord_commMatMulTensor_AB, commMatMulCoord_commPure_AB] at h
    simpa using h.symm
  have hW_ne : ∀ (i : Fin l) (k : Fin n), W k i ≠ 0 := by
    intro i k
    have h := hdiag i ⟨0, hm⟩ k
    exact right_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  have hcase : 2 ≤ l ∨ 2 ≤ m ∨ 2 ≤ n := by
    by_contra hnot
    push Not at hnot
    have hl1 : l ≤ 1 := by omega
    have hm1 : m ≤ 1 := by omega
    have hn1 : n ≤ 1 := by omega
    have hmul : l * m * n ≤ 1 * 1 * 1 := Nat.mul_le_mul (Nat.mul_le_mul hl1 hm1) hn1
    omega
  let i0 : Fin l := ⟨0, hl⟩
  let j0 : Fin m := ⟨0, hm⟩
  let k0 : Fin n := ⟨0, hn⟩
  rcases hcase with hl2 | hm2 | hn2
  · let i1 : Fin l := ⟨1, hl2⟩
    have hne : i0 ≠ i1 := fun h ↦ by have hv := congrArg Fin.val h; simp [i0, i1] at hv
    have h1 := hdiag i0 j0 k0
    have hneS : X₁ i0 j0 * Y₂ j0 k0 + X₂ i0 j0 * Y₁ j0 k0 ≠ 0 :=
      left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have h0' := congrArg (fun T ↦ commMatMulCoord F l m n T
      (s(Sum.inl (i0, j0), Sum.inr (j0, k0)), (k0, i1))) hM
    rw [commMatMulCoord_commMatMulTensor_AB, commMatMulCoord_commPure_AB] at h0'
    simp only [hne, false_and, ↓reduceIte] at h0'
    exact mul_ne_zero hneS (hW_ne i1 k0) h0'.symm
  · let j1 : Fin m := ⟨1, hm2⟩
    have hne : j0 ≠ j1 := fun h ↦ by have hv := congrArg Fin.val h; simp [j0, j1] at hv
    have hW := hW_ne i0 k0
    have h00 : X₁ i0 j0 * Y₂ j0 k0 + X₂ i0 j0 * Y₁ j0 k0 ≠ 0 :=
      left_ne_zero_of_mul ((hdiag i0 j0 k0).symm ▸ one_ne_zero)
    have h11 : X₁ i0 j1 * Y₂ j1 k0 + X₂ i0 j1 * Y₁ j1 k0 ≠ 0 :=
      left_ne_zero_of_mul ((hdiag i0 j1 k0).symm ▸ one_ne_zero)
    have h01 : X₁ i0 j0 * Y₂ j1 k0 + X₂ i0 j0 * Y₁ j1 k0 = 0 := by
      have h := congrArg (fun T ↦ commMatMulCoord F l m n T
        (s(Sum.inl (i0, j0), Sum.inr (j1, k0)), (k0, i0))) hM
      rw [commMatMulCoord_commMatMulTensor_AB, commMatMulCoord_commPure_AB] at h
      simp only [hne, false_and, and_false, ↓reduceIte] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hW
    have h10 : X₁ i0 j1 * Y₂ j0 k0 + X₂ i0 j1 * Y₁ j0 k0 = 0 := by
      have h := congrArg (fun T ↦ commMatMulCoord F l m n T
        (s(Sum.inl (i0, j1), Sum.inr (j0, k0)), (k0, i0))) hM
      rw [commMatMulCoord_commMatMulTensor_AB, commMatMulCoord_commPure_AB] at h
      simp only [hne.symm, false_and, and_false, ↓reduceIte] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hW
    have hAA0 : X₁ i0 j0 * X₂ i0 j0 = 0 := by
      have h := congrArg (fun T ↦ commMatMulCoord F l m n T
        (s(Sum.inl (i0, j0), Sum.inl (i0, j0)), (k0, i0))) hM
      rw [commMatMulCoord_commMatMulTensor_AA, commMatMulCoord_commPure_AA_diag] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hW
    have hAA01 : X₁ i0 j0 * X₂ i0 j1 + X₂ i0 j0 * X₁ i0 j1 = 0 := by
      have h := congrArg (fun T ↦ commMatMulCoord F l m n T
        (s(Sum.inl (i0, j0), Sum.inl (i0, j1)), (k0, i0))) hM
      rw [commMatMulCoord_commMatMulTensor_AA, commMatMulCoord_commPure_AA_off F l m n _ _ _ _ _
        _ hne] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hW
    have hBB0 : Y₁ j0 k0 * Y₂ j0 k0 = 0 := by
      have h := congrArg (fun T ↦ commMatMulCoord F l m n T
        (s(Sum.inr (j0, k0), Sum.inr (j0, k0)), (k0, i0))) hM
      rw [commMatMulCoord_commMatMulTensor_BB, commMatMulCoord_commPure_BB_diag] at h
      exact (mul_eq_zero.1 h.symm).resolve_right hW
    rcases mul_eq_zero.1 hAA0 with hX1 | hX2
    · rw [hX1, zero_mul, zero_add] at h00 h01 hAA01
      have hX2ne : X₂ i0 j0 ≠ 0 := left_ne_zero_of_mul h00
      have hY1ne : Y₁ j0 k0 ≠ 0 := right_ne_zero_of_mul h00
      have hY2z : Y₂ j0 k0 = 0 := (mul_eq_zero.1 hBB0).resolve_left hY1ne
      have hY1'z : Y₁ j1 k0 = 0 := (mul_eq_zero.1 h01).resolve_left hX2ne
      have hX1'z : X₁ i0 j1 = 0 := (mul_eq_zero.1 hAA01).resolve_left hX2ne
      rw [hX1'z, hY1'z, zero_mul, mul_zero, add_zero] at h11
      exact h11 rfl
    · rw [hX2, zero_mul, add_zero] at h00 h01 hAA01
      have hX1ne : X₁ i0 j0 ≠ 0 := left_ne_zero_of_mul h00
      have hY2'z : Y₂ j1 k0 = 0 := (mul_eq_zero.1 h01).resolve_left hX1ne
      have hX2'z : X₂ i0 j1 = 0 := (mul_eq_zero.1 hAA01).resolve_left hX1ne
      rw [hY2'z, hX2'z, mul_zero, zero_mul, add_zero] at h11
      exact h11 rfl
  · let k1 : Fin n := ⟨1, hn2⟩
    have hne : k0 ≠ k1 := fun h ↦ by have hv := congrArg Fin.val h; simp [k0, k1] at hv
    have h1 := hdiag i0 j0 k0
    have hneS : X₁ i0 j0 * Y₂ j0 k0 + X₂ i0 j0 * Y₁ j0 k0 ≠ 0 :=
      left_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    have h0' := congrArg (fun T ↦ commMatMulCoord F l m n T
      (s(Sum.inl (i0, j0), Sum.inr (j0, k0)), (k1, i0))) hM
    rw [commMatMulCoord_commMatMulTensor_AB, commMatMulCoord_commPure_AB] at h0'
    simp only [hne, and_false, ↓reduceIte] at h0'
    exact mul_ne_zero hneS (hW_ne i0 k1) h0'.symm

/-- **Theorem 3.5 (weak connectivity over any field `F`)** (`main.tex:334-336`): the underlying
undirected graph of the commutative adaptive `(l, m, n)` flip graph is connected for all
`l, m, n : ℕ`. -/
theorem commAdaptiveMatMulFlipGraph_connected (l m n : ℕ) :
    (commAdaptiveMatMulFlipGraph F l m n).Connected :=
  commAdaptiveFlipGraph_connected F (commInputBasis F l m n) (commOutputBasis F n l)
    (commMatMulTensor F l m n)

/-- **Theorem 3.5 (weak connectivity over `ZMod 2`)** (`main.tex:334-336`). -/
theorem commAdaptiveMatMulFlipGraph_zmod2_connected (l m n : ℕ) :
    (commAdaptiveMatMulFlipGraph (ZMod 2) l m n).Connected :=
  commAdaptiveMatMulFlipGraph_connected (ZMod 2) l m n

/-- **Theorem 3.5 (strong directed connectivity over any field `F`)** (`main.tex:334-336`): for
all `1 ≤ l`, `1 ≤ m`, `1 ≤ n` with `2 ≤ l * m * n`, any two `(l, m, n)` commutative schemes are
connected by a directed path of commutative flips, pluses, and reductions. -/
theorem commAdaptiveMatMulFlipGraph_strongly_connected {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n)
    (S₁ S₂ : CommMatMulScheme F l m n) :
    Relation.ReflTransGen (CommAdaptiveFlipStep F) S₁ S₂ :=
  commAdaptiveFlip_strongly_connected F (commInputBasis F l m n) (commOutputBasis F n l)
    (two_le_commTensorRank_matMulTensor F hl hm hn h2) S₁ S₂

/-- **Theorem 3.5 (strong directed connectivity over `ZMod 2`)** (`main.tex:334-336`, main
theorem of `arXiv:2506.22113`). -/
theorem commAdaptiveMatMulFlipGraph_zmod2_strongly_connected {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n)
    (S₁ S₂ : CommMatMulScheme (ZMod 2) l m n) :
    Relation.ReflTransGen (CommAdaptiveFlipStep (ZMod 2)) S₁ S₂ :=
  commAdaptiveMatMulFlipGraph_strongly_connected (ZMod 2) hl hm hn h2 S₁ S₂

/-- Sharpness of the `2 ≤ l * m * n` threshold for directed strong connectivity of the
commutative adaptive flip graph: at `(1, 1, 1)` over `ZMod 2`, `standardCommScheme` has rank `1`
and zero outgoing directed edges. -/
theorem not_strongly_connected_commAdaptiveMatMulFlipGraph_one :
    ¬ Relation.ReflTransGen (CommAdaptiveFlipStep (ZMod 2))
        (standardCommScheme (ZMod 2) 1 1 1)
        ((standardCommScheme (ZMod 2) 1 1 1).consZero (ZMod 2)) := by
  have hno : ∀ S' : CommMatMulScheme (ZMod 2) 1 1 1,
      ¬ CommAdaptiveFlipStep (ZMod 2) (standardCommScheme (ZMod 2) 1 1 1) S' := by
    intro S' hstep
    have hrank1 : (standardCommScheme (ZMod 2) 1 1 1).rank = 1 :=
      standardCommScheme_rank (ZMod 2) 1 1 1
    rcases hstep.cases with hf | hp | hr
    · have := hf.two_le_rank; omega
    · have := hp.two_le_rank; omega
    · have h0 : S'.rank = 0 := by have := hr.rank_eq; omega
      have hT0 : commMatMulTensor (ZMod 2) 1 1 1 = 0 := by
        have htr : commTensorRank (ZMod 2) (commMatMulTensor (ZMod 2) 1 1 1) = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ S'.commTensorRank_le_rank)
        exact (commTensorRank_eq_zero_iff (ZMod 2)).1 htr
      have hev := congrArg (fun T ↦ commMatMulCoord (ZMod 2) 1 1 1 T
        (s(Sum.inl (0, 0), Sum.inr (0, 0)), (0, 0))) hT0
      rw [commMatMulCoord_commMatMulTensor_AB, map_zero] at hev
      simp at hev
  intro hreach
  have hfixed : ∀ S₁ S₂ : CommMatMulScheme (ZMod 2) 1 1 1,
      Relation.ReflTransGen (CommAdaptiveFlipStep (ZMod 2)) S₁ S₂ →
      S₁ = standardCommScheme (ZMod 2) 1 1 1 → S₂ = S₁ := by
    intro S₁ S₂ hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; rfl
    | head hstep _ _ => intro hEq; exact absurd (hEq ▸ hstep) (hno _)
  have heq := hfixed _ _ hreach rfl
  have hcard := congrArg (CommTensorScheme.rank (ZMod 2)) heq
  simp [CommTensorScheme.rank_eq_card, CommTensorScheme.consZero] at hcard

end CommMatMulConnectivity

/-! ### Remark 3.4: four commutative flips and literal-formula counterexamples -/

section Remark34

variable (F : Type*) [Field F]
variable {U₁ U₂ : Type*} [AddCommGroup U₁] [Module F U₁] [AddCommGroup U₂] [Module F U₂]

/-- The four distinct commutative flips of `a₁ ⊗ b₁ ⊗ c + a₂ ⊗ b₂ ⊗ c` in the commutative
quotient space `CommTensorSpace F U₁ U₂` (repaired Remark 3.4, `main.tex:323-331`). -/
theorem commFlip_four_ways (a₁ a₂ b₁ b₂ : U₁) (c : U₂) :
    IsCommFlipPair F (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F a₁ (b₁ + b₂) c) (commPure F (a₂ - a₁) b₂ c) ∧
    IsCommFlipPair F (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F (a₁ + a₂) b₁ c) (commPure F a₂ (b₂ - b₁) c) ∧
    IsCommFlipPair F (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F a₁ (b₁ + a₂) c) (commPure F a₂ (b₂ - a₁) c) ∧
    IsCommFlipPair F (commPure F a₁ b₁ c) (commPure F a₂ b₂ c)
      (commPure F (a₁ + b₂) b₁ c) (commPure F (a₂ - b₁) b₂ c) := by
  refine ⟨isCommFlipPair_right_addMid F a₁ a₂ b₁ b₂ c,
    isCommFlipPair_right_addLeft F a₁ a₂ b₁ b₂ c, ?_, ?_⟩
  · have h := isCommFlipPair_right_addMid F a₁ b₂ b₁ a₂ c
    rwa [commPure_swap F b₂ a₂ c, commPure_swap F (b₂ - a₁) a₂ c] at h
  · have h := isCommFlipPair_right_addLeft F b₁ b₂ a₁ a₂ c
    rw [commPure_swap F b₁ a₁ c, commPure_swap F b₂ a₂ c,
      commPure_swap F (b₁ + b₂) a₁ c, commPure_swap F b₂ (a₂ - a₁) c] at h
    have h' := isCommFlipPair_right_addMid F b₁ a₂ a₁ b₂ c
    rwa [commPure_swap F b₁ a₁ c, commPure_swap F b₁ (a₁ + b₂) c] at h'

/-- Counterexample over `ZMod 2` to literal item 3 of Remark 3.4 (`main.tex:328`):
`a₁ ⊗ (b₁ + a₂) ⊗ c + (a₂ - b₁) ⊗ b₂ ⊗ c` fails to equal `a₁ ⊗ b₁ ⊗ c + a₂ ⊗ b₂ ⊗ c` in
`CommMatMulTensorSpace (ZMod 2) 1 1 1`. -/
theorem remark34_item3_literal_false_zmod2 :
    let a₁ : CommInputSpace (ZMod 2) 1 1 1 := commMatUnitA (ZMod 2) 1 1 1 0 0
    let a₂ : CommInputSpace (ZMod 2) 1 1 1 := commMatUnitA (ZMod 2) 1 1 1 0 0
    let b₁ : CommInputSpace (ZMod 2) 1 1 1 := commMatUnitB (ZMod 2) 1 1 1 0 0
    let b₂ : CommInputSpace (ZMod 2) 1 1 1 := 0
    let c : CommOutputSpace (ZMod 2) 1 1 := matUnit (ZMod 2) 0 0
    commPure (ZMod 2) a₁ (b₁ + a₂) c + commPure (ZMod 2) (a₂ - b₁) b₂ c ≠
      commPure (ZMod 2) a₁ b₁ c + commPure (ZMod 2) a₂ b₂ c := by
  dsimp only
  intro h
  have hev := congrArg (fun T ↦ commMatMulCoord (ZMod 2) 1 1 1 T
    (s(Sum.inl (0, 0), Sum.inl (0, 0)), (0, 0))) h
  simp only [commPure_zero_mid, add_zero, map_add, commPure_add_mid] at hev
  rw [← commInputBasis_inl, ← commInputBasis_inr, ← commOutputBasis_apply] at hev
  have h1 := commTensorCoord_commBasisElem (ZMod 2) (commInputBasis (ZMod 2) 1 1 1)
    (commOutputBasis (ZMod 2) 1 1) (s(Sum.inl (0, 0), Sum.inr (0, 0)), (0, 0))
    (s(Sum.inl (0, 0), Sum.inl (0, 0)), (0, 0))
  have h2 := commTensorCoord_commBasisElem (ZMod 2) (commInputBasis (ZMod 2) 1 1 1)
    (commOutputBasis (ZMod 2) 1 1) (s(Sum.inl (0, 0), Sum.inl (0, 0)), (0, 0))
    (s(Sum.inl (0, 0), Sum.inl (0, 0)), (0, 0))
  simp only [commBasisElem_mk, ↓reduceIte] at h1 h2
  change commTensorCoord (ZMod 2) _ _ _ _ + commTensorCoord (ZMod 2) _ _ _ _ =
    commTensorCoord (ZMod 2) _ _ _ _ at hev
  rw [h1, h2] at hev
  have hne : (s(Sum.inl ((0 : Fin 1), (0 : Fin 1)), Sum.inr ((0 : Fin 1), (0 : Fin 1))),
      ((0 : Fin 1), (0 : Fin 1))) ≠
      (s(Sum.inl (0, 0), Sum.inl (0, 0)), (0, 0)) := by
    intro hc
    have hs := congrArg Prod.fst hc
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  simp [hne] at hev

/-- Counterexample over `ℚ` to the sign in literal item 2 of Remark 3.4 (`main.tex:327`):
`(a₁ + a₂) ⊗ b₁ ⊗ c + a₂ ⊗ (b₁ - b₂) ⊗ c` fails to equal `a₁ ⊗ b₁ ⊗ c + a₂ ⊗ b₂ ⊗ c`. -/
theorem remark34_item2_literal_false_rat :
    let a₁ : CommInputSpace ℚ 1 1 1 := 0
    let a₂ : CommInputSpace ℚ 1 1 1 := commMatUnitA ℚ 1 1 1 0 0
    let b₁ : CommInputSpace ℚ 1 1 1 := commMatUnitB ℚ 1 1 1 0 0
    let b₂ : CommInputSpace ℚ 1 1 1 := 0
    let c : CommOutputSpace ℚ 1 1 := matUnit ℚ 0 0
    commPure ℚ (a₁ + a₂) b₁ c + commPure ℚ a₂ (b₁ - b₂) c ≠
      commPure ℚ a₁ b₁ c + commPure ℚ a₂ b₂ c := by
  dsimp only
  intro h
  have hev := congrArg (fun T ↦ commMatMulCoord ℚ 1 1 1 T
    (s(Sum.inl (0, 0), Sum.inr (0, 0)), (0, 0))) h
  simp only [zero_add, sub_zero, commPure_zero_left, commPure_zero_mid, add_zero, map_add,
    map_zero] at hev
  rw [← commInputBasis_inl, ← commInputBasis_inr, ← commOutputBasis_apply] at hev
  have h1 := commTensorCoord_commBasisElem ℚ (commInputBasis ℚ 1 1 1) (commOutputBasis ℚ 1 1)
    (s(Sum.inl (0, 0), Sum.inr (0, 0)), (0, 0)) (s(Sum.inl (0, 0), Sum.inr (0, 0)), (0, 0))
  simp only [commBasisElem_mk, ↓reduceIte] at h1
  change commTensorCoord ℚ _ _ _ _ + commTensorCoord ℚ _ _ _ _ = 0 at hev
  rw [h1] at hev
  norm_num at hev

end Remark34

end Papers.arxiv_2506_22113
