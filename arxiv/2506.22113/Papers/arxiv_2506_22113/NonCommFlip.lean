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
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Logic.Relation
public import Papers.arxiv_2506_22113.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Non-Commutative Flip Graph and Adaptive Flip Graph Connectivity

This module proves the non-commutative flip graph connectivity theorems from Section 2 of
`arXiv:2506.22113` unconditionally under standard Lean axioms:

* Theorem 2.10 (`main.tex:167-169`, citing Kauers–Moosbauer 2023): `flipGraph_connected` (for any
  3-tensor in a finite-dimensional tensor product space) and `matMulFlipGraph_connected` (for
  every `(l, m, n)` and every field `F`).
* Theorem 2.15 (`main.tex:208-211`, citing Arai–Ichikawa–Hukushima 2024):
  - Weak connectivity (`adaptiveFlipGraph_connected`, `adaptiveMatMulFlipGraph_connected`, and
    `adaptiveMatMulFlipGraph_zmod2_connected`) for all `l, m, n : ℕ`.
  - Strong directed connectivity (`adaptiveFlip_strongly_connected`,
    `adaptiveMatMulFlipGraph_strongly_connected`,
    `adaptiveMatMulFlipGraph_zmod2_strongly_connected`) whenever `2 ≤ tensorRank F T` (in
    particular for all `1 ≤ l`, `1 ≤ m`, `1 ≤ n`, `2 ≤ l * m * n`), over every field `F` and in
    particular `ZMod 2`.
* Sharpness & formalization-note counterexamples:
  - `not_strongly_connected_adaptiveMatMulFlipGraph_one`: strong connectivity fails at
    `(1, 1, 1)` because `standardScheme` has rank `1` and zero outgoing adaptive edges.
  - `literal_reduction_fails_sum_zmod2` and `literal_reduction_fails_sum_rat`: counterexamples to
    the literal proportionality wording in Definition 2.8 (`main.tex:154-161`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2506_22113

/-! ### Core symmetric step relation and directed `0`-insertion via `plus` -/

section CoreStep

variable (F : Type*) [Field F]
variable {U₁ U₂ U₃ : Type*} [AddCommGroup U₁] [Module F U₁]
variable [AddCommGroup U₂] [Module F U₂] [AddCommGroup U₃] [Module F U₃]

/-- Prepending a zero summand to a scheme. -/
def TensorScheme.consZero {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S : TensorScheme F T) :
    TensorScheme F T where
  terms := 0 ::ₘ S.terms
  isRankOne := by
    intro t ht
    rcases Multiset.mem_cons.1 ht with rfl | ht'
    · exact isRankOne_zero F
    · exact S.isRankOne t ht'
  sum_eq := by simp [S.sum_eq]

/-- Symmetric core step: a flip, dropping a zero summand, or inserting a zero summand. -/
def CoreStep {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S₁ S₂ : TensorScheme F T) : Prop :=
  IsFlip F S₁ S₂ ∨ S₁.terms = 0 ::ₘ S₂.terms ∨ S₂.terms = 0 ::ₘ S₁.terms

/-- `CoreStep` is symmetric. -/
theorem CoreStep.symm {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : CoreStep F S₁ S₂) : CoreStep F S₂ S₁ := by
  rcases h with hf | hd | hi
  · exact Or.inl hf.symm
  · exact Or.inr (Or.inr hd)
  · exact Or.inr (Or.inl hi)

/-- Every `CoreStep` induces reachability in the undirected `flipGraph`. -/
theorem flipGraph_reachable_of_coreStep {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {S₁ S₂ : TensorScheme F T}
    (h : CoreStep F S₁ S₂) : (flipGraph F T).Reachable S₁ S₂ := by
  rcases h with hf | hd | hi
  · exact flipGraph_reachable_of_flip F hf
  · exact flipGraph_reachable_of_reduction F (isReduction_of_zero_cons F hd)
  · exact flipGraph_reachable_of_reduction_symm F (isReduction_of_zero_cons F hi)

/-- Every `CoreStep` induces reachability in the undirected `adaptiveFlipGraph`. -/
theorem adaptiveFlipGraph_reachable_of_coreStep {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    {S₁ S₂ : TensorScheme F T} (h : CoreStep F S₁ S₂) :
    (adaptiveFlipGraph F T).Reachable S₁ S₂ := by
  rcases h with hf | hd | hi
  · exact adaptiveFlipGraph_reachable_of_step F (adaptiveFlipStep_of_flip F hf)
  · exact adaptiveFlipGraph_reachable_of_step F
      (adaptiveFlipStep_of_reduction F (isReduction_of_zero_cons F hd))
  · exact (adaptiveFlipGraph_reachable_of_step F
      (adaptiveFlipStep_of_reduction F (isReduction_of_zero_cons F hi))).symm

private lemma multiset_exists_cons_cons {α : Type*} {m : Multiset α} (h : 2 ≤ m.card) :
    ∃ a b R, m = a ::ₘ b ::ₘ R := by
  have h1 : 0 < m.card := lt_of_lt_of_le (by omega) h
  rcases Multiset.card_pos_iff_exists_mem.1 h1 with ⟨a, ha⟩
  rcases Multiset.exists_cons_of_mem ha with ⟨m', hm'⟩
  have h2 : 0 < m'.card := by
    rw [hm', Multiset.card_cons] at h
    omega
  rcases Multiset.card_pos_iff_exists_mem.1 h2 with ⟨b, hb⟩
  rcases Multiset.exists_cons_of_mem hb with ⟨R, hR⟩
  exact ⟨a, b, R, hm'.trans (congrArg (a ::ₘ ·) hR)⟩

/-- Key directed lemma: any scheme `S` with `2 ≤ S.rank` reaches `S.consZero` in three directed
adaptive steps (`plus`, `flip`, `flip`). -/
theorem adaptiveFlipStep_consZero {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (S : TensorScheme F T)
    (hr : 2 ≤ S.rank) :
    Relation.ReflTransGen (AdaptiveFlipStep F) S (S.consZero F) := by
  rw [TensorScheme.rank_eq_card] at hr
  rcases multiset_exists_cons_cons hr with ⟨t₁, t₂, R, hS⟩
  have ht₁ : IsRankOne F t₁ := S.isRankOne t₁ (hS ▸ Multiset.mem_cons_self _ _)
  have ht₂ : IsRankOne F t₂ :=
    S.isRankOne t₂ (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hR : ∀ x ∈ R, IsRankOne F x := fun x hx ↦
    S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  rcases (isRankOne_iff F).1 ht₁ with ⟨a₁, b₁, c₁, rfl⟩
  rcases (isRankOne_iff F).1 ht₂ with ⟨a₂, b₂, c₂, rfl⟩
  have hsumS : pureTensor F a₁ b₁ c₁ + pureTensor F a₂ b₂ c₂ + R.sum = T := by
    have := S.sum_eq
    rw [hS, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc] at this
    exact this
  let x₁ := pureTensor F a₁ (b₁ + b₂) c₁
  let x₂ := pureTensor F (a₂ - a₁) b₂ c₂
  let x₃ := pureTensor F a₁ b₂ (c₂ - c₁)
  let S₁ : TensorScheme F T :=
    { terms := x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R
      isRankOne := by
        intro t ht
        rcases Multiset.mem_cons.1 ht with rfl | ht
        · exact isRankOne_pureTensor F _ _ _
        · rcases Multiset.mem_cons.1 ht with rfl | ht
          · exact isRankOne_pureTensor F _ _ _
          · rcases Multiset.mem_cons.1 ht with rfl | ht
            · exact isRankOne_pureTensor F _ _ _
            · exact hR t ht
      sum_eq := by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, ← add_assoc]
        have htri := isPlusTriple_variant1 F a₁ a₂ b₁ b₂ c₁ c₂
        rw [htri.sum_eq, hsumS] }
  have hstep1 : AdaptiveFlipStep F S S₁ :=
    adaptiveFlipStep_of_plus F (isPlus_of_triple F
      (isPlusTriple_variant1 F a₁ a₂ b₁ b₂ c₁ c₂) hS rfl)
  let y₁ := pureTensor F a₁ b₁ c₁
  let y₂ := pureTensor F a₁ b₂ c₂
  let S₂ : TensorScheme F T :=
    { terms := y₁ ::ₘ y₂ ::ₘ x₂ ::ₘ R
      isRankOne := by
        intro t ht
        rcases Multiset.mem_cons.1 ht with rfl | ht
        · exact isRankOne_pureTensor F _ _ _
        · rcases Multiset.mem_cons.1 ht with rfl | ht
          · exact isRankOne_pureTensor F _ _ _
          · rcases Multiset.mem_cons.1 ht with rfl | ht
            · exact isRankOne_pureTensor F _ _ _
            · exact hR t ht
      sum_eq := by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, ← add_assoc]
        have heq : y₁ + y₂ + x₂ = pureTensor F a₁ b₁ c₁ + pureTensor F a₂ b₂ c₂ := by
          simp only [y₁, y₂, x₂, pureTensor_sub_left]; abel
        rw [heq, hsumS] }
  have hpair2 : IsFlipPair F x₁ x₃ y₁ y₂ := by
    have h0 := isFlipPair_first_addMid F a₁ (b₁ + b₂) (-b₂) c₁ (c₁ - c₂)
    have hx₃ : pureTensor F a₁ (-b₂) (c₁ - c₂) = x₃ := by
      simp only [x₃]
      rw [pureTensor_neg_mid, ← pureTensor_neg_right, neg_sub]
    have hy₁ : pureTensor F a₁ (b₁ + b₂ + -b₂) c₁ = y₁ := by simp [y₁]
    have hy₂ : pureTensor F a₁ (-b₂) (c₁ - c₂ - c₁) = y₂ := by
      rw [sub_sub_cancel_left, pureTensor_neg_mid, pureTensor_neg_right, neg_neg]
    rwa [hx₃, hy₁, hy₂] at h0
  have hstep2 : AdaptiveFlipStep F S₁ S₂ :=
    adaptiveFlipStep_of_flip F (isFlip_of_pair F hpair2
      (by change x₁ ::ₘ x₂ ::ₘ x₃ ::ₘ R = x₁ ::ₘ x₃ ::ₘ x₂ ::ₘ R; rw [Multiset.cons_swap x₂ x₃])
      rfl)
  have hpair3 : IsFlipPair F x₂ y₂ (pureTensor F a₂ b₂ c₂) 0 := by
    have h0 := isFlipPair_mid_addLeft F (a₂ - a₁) a₁ b₂ c₂ c₂
    have hz₁ : pureTensor F (a₂ - a₁ + a₁) b₂ c₂ = pureTensor F a₂ b₂ c₂ := by simp
    have hz₂ : pureTensor F a₁ b₂ (c₂ - c₂) = 0 := by simp
    rwa [hz₁, hz₂] at h0
  have hstep3 : AdaptiveFlipStep F S₂ (S.consZero F) :=
    adaptiveFlipStep_of_flip F (isFlip_of_pair F hpair3
      (by
        change y₁ ::ₘ y₂ ::ₘ x₂ ::ₘ R = x₂ ::ₘ y₂ ::ₘ y₁ ::ₘ R
        rw [Multiset.cons_swap y₁ y₂, Multiset.cons_swap y₁ x₂, Multiset.cons_swap y₂ x₂])
      (by
        change 0 ::ₘ S.terms = pureTensor F a₂ b₂ c₂ ::ₘ 0 ::ₘ y₁ ::ₘ R
        rw [hS, Multiset.cons_swap (pureTensor F a₂ b₂ c₂) 0,
          Multiset.cons_swap (pureTensor F a₁ b₁ c₁) (pureTensor F a₂ b₂ c₂)]))
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hstep1)
      (Relation.ReflTransGen.single hstep2))
    (Relation.ReflTransGen.single hstep3)

/-- When `2 ≤ tensorRank F T`, every `CoreStep` is realized by directed `AdaptiveFlipStep`s. -/
theorem adaptiveFlipStep_of_coreStep {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (hr : 2 ≤ tensorRank F T) {S₁ S₂ : TensorScheme F T} (h : CoreStep F S₁ S₂) :
    Relation.ReflTransGen (AdaptiveFlipStep F) S₁ S₂ := by
  rcases h with hf | hd | hi
  · exact Relation.ReflTransGen.single (adaptiveFlipStep_of_flip F hf)
  · exact Relation.ReflTransGen.single
      (adaptiveFlipStep_of_reduction F (isReduction_of_zero_cons F hd))
  · have hEq : S₂ = S₁.consZero F := TensorScheme.ext hi
    rw [hEq]
    exact adaptiveFlipStep_consZero F S₁ (hr.trans S₁.tensorRank_le_rank)

/-! ### Splitting and combining pure tensors via `CoreStep` -/

private lemma coreStep_split_left {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (S : TensorScheme F T) (a₁ a₂ : U₁) (b : U₂) (c : U₃)
    (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃))
    (hS : S.terms = pureTensor F (a₁ + a₂) b c ::ₘ R) :
    ∃ S' : TensorScheme F T,
      S'.terms = pureTensor F a₁ b c ::ₘ pureTensor F a₂ b c ::ₘ R ∧
      Relation.ReflTransGen (CoreStep F) S S' := by
  have hR : ∀ x ∈ R, IsRankOne F x := fun x hx ↦ S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem hx)
  let S' : TensorScheme F T :=
    { terms := pureTensor F a₁ b c ::ₘ pureTensor F a₂ b c ::ₘ R
      isRankOne := by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact isRankOne_pureTensor F _ _ _
        · rcases Multiset.mem_cons.1 hx with rfl | hx
          · exact isRankOne_pureTensor F _ _ _
          · exact hR x hx
      sum_eq := by
        have := S.sum_eq
        rw [hS, Multiset.sum_cons, pureTensor_add_left] at this
        simpa [add_assoc] using this }
  have h1 : CoreStep F S (S.consZero F) := Or.inr (Or.inr rfl)
  have hpair : IsFlipPair F (pureTensor F (a₁ + a₂) b c) 0
      (pureTensor F a₁ b c) (pureTensor F a₂ b c) := by
    have h0 := isFlipPair_mid_addLeft F (a₁ + a₂) (-a₂) b c (0 : U₃)
    have hzero : pureTensor F (-a₂) b (0 : U₃) = 0 := pureTensor_zero_right F (-a₂) b
    have hfst : pureTensor F (a₁ + a₂ + -a₂) b c = pureTensor F a₁ b c := by simp
    have hsnd : pureTensor F (-a₂) b ((0 : U₃) - c) = pureTensor F a₂ b c := by
      rw [zero_sub, pureTensor_neg_left, pureTensor_neg_right, neg_neg]
    rwa [hzero, hfst, hsnd] at h0
  have h2 : CoreStep F (S.consZero F) S' :=
    Or.inl (isFlip_of_pair F hpair
      (by change 0 ::ₘ S.terms = pureTensor F (a₁ + a₂) b c ::ₘ 0 ::ₘ R
          rw [hS, Multiset.cons_swap])
      rfl)
  exact ⟨S', rfl, Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
    (Relation.ReflTransGen.single h2)⟩

private lemma coreStep_split_mid {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (S : TensorScheme F T) (a : U₁) (b₁ b₂ : U₂) (c : U₃)
    (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃))
    (hS : S.terms = pureTensor F a (b₁ + b₂) c ::ₘ R) :
    ∃ S' : TensorScheme F T,
      S'.terms = pureTensor F a b₁ c ::ₘ pureTensor F a b₂ c ::ₘ R ∧
      Relation.ReflTransGen (CoreStep F) S S' := by
  have hR : ∀ x ∈ R, IsRankOne F x := fun x hx ↦ S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem hx)
  let S' : TensorScheme F T :=
    { terms := pureTensor F a b₁ c ::ₘ pureTensor F a b₂ c ::ₘ R
      isRankOne := by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact isRankOne_pureTensor F _ _ _
        · rcases Multiset.mem_cons.1 hx with rfl | hx
          · exact isRankOne_pureTensor F _ _ _
          · exact hR x hx
      sum_eq := by
        have := S.sum_eq
        rw [hS, Multiset.sum_cons, pureTensor_add_mid] at this
        simpa [add_assoc] using this }
  have h1 : CoreStep F S (S.consZero F) := Or.inr (Or.inr rfl)
  have hpair : IsFlipPair F (pureTensor F a (b₁ + b₂) c) 0
      (pureTensor F a b₁ c) (pureTensor F a b₂ c) := by
    have h0 := isFlipPair_first_addMid F a (b₁ + b₂) (-b₂) c (0 : U₃)
    have hzero : pureTensor F a (-b₂) (0 : U₃) = 0 := pureTensor_zero_right F a (-b₂)
    have hfst : pureTensor F a (b₁ + b₂ + -b₂) c = pureTensor F a b₁ c := by simp
    have hsnd : pureTensor F a (-b₂) ((0 : U₃) - c) = pureTensor F a b₂ c := by
      rw [zero_sub, pureTensor_neg_mid, pureTensor_neg_right, neg_neg]
    rwa [hzero, hfst, hsnd] at h0
  have h2 : CoreStep F (S.consZero F) S' :=
    Or.inl (isFlip_of_pair F hpair
      (by change 0 ::ₘ S.terms = pureTensor F a (b₁ + b₂) c ::ₘ 0 ::ₘ R
          rw [hS, Multiset.cons_swap])
      rfl)
  exact ⟨S', rfl, Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
    (Relation.ReflTransGen.single h2)⟩

private lemma coreStep_split_right {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (S : TensorScheme F T) (a : U₁) (b : U₂) (c₁ c₂ : U₃)
    (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃))
    (hS : S.terms = pureTensor F a b (c₁ + c₂) ::ₘ R) :
    ∃ S' : TensorScheme F T,
      S'.terms = pureTensor F a b c₁ ::ₘ pureTensor F a b c₂ ::ₘ R ∧
      Relation.ReflTransGen (CoreStep F) S S' := by
  have hR : ∀ x ∈ R, IsRankOne F x := fun x hx ↦ S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem hx)
  let S' : TensorScheme F T :=
    { terms := pureTensor F a b c₁ ::ₘ pureTensor F a b c₂ ::ₘ R
      isRankOne := by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact isRankOne_pureTensor F _ _ _
        · rcases Multiset.mem_cons.1 hx with rfl | hx
          · exact isRankOne_pureTensor F _ _ _
          · exact hR x hx
      sum_eq := by
        have := S.sum_eq
        rw [hS, Multiset.sum_cons, pureTensor_add_right] at this
        simpa [add_assoc] using this }
  have h1 : CoreStep F S (S.consZero F) := Or.inr (Or.inr rfl)
  have hpair : IsFlipPair F (pureTensor F a b (c₁ + c₂)) 0
      (pureTensor F a b c₁) (pureTensor F a b c₂) := by
    have h0 := isFlipPair_first_addRight F a b (0 : U₂) (c₁ + c₂) (-c₂)
    have hzero : pureTensor F a (0 : U₂) (-c₂) = 0 := pureTensor_zero_mid F a (-c₂)
    have hfst : pureTensor F a b (c₁ + c₂ + -c₂) = pureTensor F a b c₁ := by simp
    have hsnd : pureTensor F a ((0 : U₂) - b) (-c₂) = pureTensor F a b c₂ := by
      rw [zero_sub, pureTensor_neg_mid, pureTensor_neg_right, neg_neg]
    rwa [hzero, hfst, hsnd] at h0
  have h2 : CoreStep F (S.consZero F) S' :=
    Or.inl (isFlip_of_pair F hpair
      (by change 0 ::ₘ S.terms = pureTensor F a b (c₁ + c₂) ::ₘ 0 ::ₘ R
          rw [hS, Multiset.cons_swap])
      rfl)
  exact ⟨S', rfl, Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
    (Relation.ReflTransGen.single h2)⟩

private lemma coreStep_split_sum {ι W : Type*} [AddCommMonoid W]
    {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (φ : W → U₁ ⊗[F] U₂ ⊗[F] U₃) (h0 : φ 0 = 0)
    (hsplit : ∀ (S : TensorScheme F T) (x y : W) (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)),
      S.terms = φ (x + y) ::ₘ R →
      ∃ S' : TensorScheme F T,
        S'.terms = φ x ::ₘ φ y ::ₘ R ∧ Relation.ReflTransGen (CoreStep F) S S')
    (s : Finset ι) (f : ι → W) :
    ∀ (S : TensorScheme F T) (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)),
      S.terms = φ (∑ i ∈ s, f i) ::ₘ R →
      ∃ S' : TensorScheme F T,
        S'.terms = (s.val.map fun i ↦ φ (f i)) + R ∧
        Relation.ReflTransGen (CoreStep F) S S' := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S R hS
    rw [Finset.sum_empty, h0] at hS
    let S' : TensorScheme F T :=
      { terms := R
        isRankOne := fun x hx ↦ S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem hx)
        sum_eq := by have := S.sum_eq; rw [hS, Multiset.sum_cons, zero_add] at this; exact this }
    exact ⟨S', by simp [S'], Relation.ReflTransGen.single (Or.inr (Or.inl hS))⟩
  | @insert i s hi ih =>
    intro S R hS
    rw [Finset.sum_insert hi] at hS
    rcases hsplit S (f i) (∑ j ∈ s, f j) R hS with ⟨S₁, hS₁, hreach1⟩
    rw [Multiset.cons_swap] at hS₁
    rcases ih S₁ (φ (f i) ::ₘ R) hS₁ with ⟨S₂, hS₂, hreach2⟩
    refine ⟨S₂, ?_, hreach1.trans hreach2⟩
    rw [hS₂, Finset.insert_val_of_notMem hi, Multiset.map_cons]
    simp [Multiset.cons_add, Multiset.add_cons]

private lemma coreStep_combine_same {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (S : TensorScheme F T) (r₁ r₂ : F) (a : U₁) (b : U₂) (c : U₃)
    (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃))
    (hS : S.terms = (r₁ • pureTensor F a b c) ::ₘ (r₂ • pureTensor F a b c) ::ₘ R) :
    ∃ S' : TensorScheme F T,
      S'.terms = ((r₁ + r₂) • pureTensor F a b c) ::ₘ R ∧
      Relation.ReflTransGen (CoreStep F) S S' := by
  have hR : ∀ x ∈ R, IsRankOne F x := fun x hx ↦
    S.isRankOne x (hS ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hx))
  let S' : TensorScheme F T :=
    { terms := ((r₁ + r₂) • pureTensor F a b c) ::ₘ R
      isRankOne := by
        intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact (isRankOne_pureTensor F a b c).smul F (r₁ + r₂)
        · exact hR x hx
      sum_eq := by
        have := S.sum_eq
        rw [hS, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc, ← add_smul] at this
        simpa using this }
  have hpair : IsFlipPair F (r₁ • pureTensor F a b c) (r₂ • pureTensor F a b c)
      ((r₁ + r₂) • pureTensor F a b c) 0 := by
    have h0 := isFlipPair_first_addMid F a (r₁ • b) (r₂ • b) c c
    rw [pureTensor_smul_mid, pureTensor_smul_mid, ← add_smul, pureTensor_smul_mid,
      sub_self, pureTensor_zero_right] at h0
    exact h0
  have h1 : CoreStep F S (S'.consZero F) :=
    Or.inl (isFlip_of_pair F hpair hS
      (by change 0 ::ₘ ((r₁ + r₂) • pureTensor F a b c) ::ₘ R =
            ((r₁ + r₂) • pureTensor F a b c) ::ₘ 0 ::ₘ R
          rw [Multiset.cons_swap]))
  have h2 : CoreStep F (S'.consZero F) S' := Or.inr (Or.inl rfl)
  exact ⟨S', rfl, Relation.ReflTransGen.trans (Relation.ReflTransGen.single h1)
    (Relation.ReflTransGen.single h2)⟩

/-! ### Normal form over finite bases and connectivity -/

section BasisConnectivity

variable {ι₁ ι₂ ι₃ : Type*}

/-- Tensor product basis element `pureTensor F (b₁ i) (b₂ j) (b₃ k)`. -/
noncomputable def basisPure (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) (p : ι₁ × ι₂ × ι₃) : U₁ ⊗[F] U₂ ⊗[F] U₃ :=
  pureTensor F (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2)

/-- The canonical tensor product basis of `U₁ ⊗[F] U₂ ⊗[F] U₃` indexed by `ι₁ × ι₂ × ι₃`. -/
noncomputable def tensorBasis3 (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) :
    Module.Basis (ι₁ × ι₂ × ι₃) F (U₁ ⊗[F] U₂ ⊗[F] U₃) :=
  ((b₁.tensorProduct b₂).tensorProduct b₃).reindex (Equiv.prodAssoc ι₁ ι₂ ι₃)

private lemma tensorBasis3_apply (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) (p : ι₁ × ι₂ × ι₃) :
    tensorBasis3 F b₁ b₂ b₃ p = basisPure F b₁ b₂ b₃ p := by
  simp only [tensorBasis3, Module.Basis.reindex_apply, Equiv.prodAssoc_symm_apply,
    Module.Basis.tensorProduct_apply, basisPure]

/-- Canonical normal-form scheme of `T` with respect to finite bases `b₁, b₂, b₃`: all nonzero
basis monomials in the expansion of `T`. -/
private noncomputable def canonicalBasisScheme [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) (T : U₁ ⊗[F] U₂ ⊗[F] U₃) : TensorScheme F T := by
  classical
  let B := tensorBasis3 F b₁ b₂ b₃
  exact
    { terms := (Finset.univ.filter fun p ↦ B.repr T p ≠ 0).val.map fun p ↦ B.repr T p • B p
      isRankOne := by
        intro x hx
        rcases Multiset.mem_map.1 hx with ⟨p, _, rfl⟩
        rw [tensorBasis3_apply]
        exact (isRankOne_pureTensor F _ _ _).smul F _
      sum_eq := by
        change ∑ p ∈ Finset.univ.filter fun p ↦ B.repr T p ≠ 0, B.repr T p • B p = T
        rw [Finset.sum_subset (Finset.filter_subset _ Finset.univ)]
        · exact B.sum_repr T
        · intro p _ hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
          simp [hp] }

private lemma coreStep_expand_single_term [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (S : TensorScheme F T) (a : U₁) (b : U₂) (c : U₃)
    (R : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃))
    (hS : S.terms = pureTensor F a b c ::ₘ R) :
    ∃ (m : Multiset (F × ι₁ × ι₂ × ι₃)) (S' : TensorScheme F T),
      S'.terms = (m.map fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) + R ∧
      Relation.ReflTransGen (CoreStep F) S S' := by
  classical
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  cases nonempty_fintype ι₃
  have ha : a = ∑ i : ι₁, b₁.repr a i • b₁ i := (b₁.sum_repr a).symm
  rw [ha] at hS
  rcases coreStep_split_sum F (fun u ↦ pureTensor F u b c) (pureTensor_zero_left F b c)
      (fun S' x y R' h ↦ coreStep_split_left F S' x y b c R' h)
      Finset.univ (fun i ↦ b₁.repr a i • b₁ i) S R hS with
    ⟨S₁, hS₁, hr₁⟩
  have hmid : ∀ (l : List ι₁) (Scur : TensorScheme F T)
      (Rcur : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)),
      Scur.terms = (l.map fun i ↦ pureTensor F (b₁.repr a i • b₁ i) b c : Multiset _) + Rcur →
      ∃ (m₂ : Multiset (F × ι₁ × ι₂)) (S₂ : TensorScheme F T),
        S₂.terms = (m₂.map fun q ↦ pureTensor F (q.1 • b₁ q.2.1) (b₂ q.2.2) c) + Rcur ∧
        Relation.ReflTransGen (CoreStep F) Scur S₂ := by
    intro l
    induction l with
    | nil =>
      intro Scur Rcur hcur
      exact ⟨0, Scur, by simpa using hcur, Relation.ReflTransGen.refl⟩
    | cons i ls ih =>
      intro Scur Rcur hcur
      have hcur' : Scur.terms =
          pureTensor F (b₁.repr a i • b₁ i) (∑ j : ι₂, b₂.repr b j • b₂ j) c ::ₘ
          ((ls.map fun i' ↦ pureTensor F (b₁.repr a i' • b₁ i') b c : Multiset _) + Rcur) := by
        rw [b₂.sum_repr b, hcur, List.map_cons, ← Multiset.cons_coe, Multiset.cons_add]
      rcases coreStep_split_sum F (fun v ↦ pureTensor F (b₁.repr a i • b₁ i) v c)
          (pureTensor_zero_mid F (b₁.repr a i • b₁ i) c)
          (fun S' x y R' h ↦ coreStep_split_mid F S' (b₁.repr a i • b₁ i) x y c R' h)
          Finset.univ (fun j ↦ b₂.repr b j • b₂ j) Scur _ hcur' with ⟨Smid, hSmid, hrmid⟩
      have hSmid' : Smid.terms =
          (ls.map fun i' ↦ pureTensor F (b₁.repr a i' • b₁ i') b c : Multiset _) +
          ((Finset.univ.val.map fun j ↦
              pureTensor F ((b₁.repr a i * b₂.repr b j) • b₁ i) (b₂ j) c) + Rcur) := by
        rw [hSmid]
        have hmap : (Finset.univ.val.map fun j ↦
            pureTensor F (b₁.repr a i • b₁ i) (b₂.repr b j • b₂ j) c) =
          (Finset.univ.val.map fun j ↦
            pureTensor F ((b₁.repr a i * b₂.repr b j) • b₁ i) (b₂ j) c) := by
          congr 1; funext j
          rw [pureTensor_smul_mid, pureTensor_smul_left, pureTensor_smul_left, mul_comm, mul_smul]
        rw [hmap]
        abel
      rcases ih Smid _ hSmid' with ⟨m₂, S₂, hS₂, hr₂⟩
      refine ⟨m₂ + Finset.univ.val.map (fun j ↦ (b₁.repr a i * b₂.repr b j, i, j)), S₂, ?_,
        hrmid.trans hr₂⟩
      rw [hS₂, Multiset.map_add, Multiset.map_map]
      simp only [Function.comp_def, add_assoc]
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : List ι₁, (l₁ : Multiset ι₁) = Finset.univ.val :=
    Quotient.exists_rep _
  rw [← hl₁] at hS₁
  rcases hmid l₁ S₁ R (by simpa using hS₁) with ⟨m₂, S₂, hS₂, hr₂⟩
  have hright : ∀ (l : List (F × ι₁ × ι₂)) (Scur : TensorScheme F T)
      (Rcur : Multiset (U₁ ⊗[F] U₂ ⊗[F] U₃)),
      Scur.terms = (l.map fun q ↦ pureTensor F (q.1 • b₁ q.2.1) (b₂ q.2.2) c : Multiset _) + Rcur →
      ∃ (m₃ : Multiset (F × ι₁ × ι₂ × ι₃)) (S₃ : TensorScheme F T),
        S₃.terms = (m₃.map fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) + Rcur ∧
        Relation.ReflTransGen (CoreStep F) Scur S₃ := by
    intro l
    induction l with
    | nil =>
      intro Scur Rcur hcur
      exact ⟨0, Scur, by simpa using hcur, Relation.ReflTransGen.refl⟩
    | cons q qs ih =>
      intro Scur Rcur hcur
      have hcur' : Scur.terms =
          pureTensor F (q.1 • b₁ q.2.1) (b₂ q.2.2) (∑ k : ι₃, b₃.repr c k • b₃ k) ::ₘ
          ((qs.map fun q' ↦ pureTensor F (q'.1 • b₁ q'.2.1) (b₂ q'.2.2) c : Multiset _) +
            Rcur) := by
        rw [b₃.sum_repr c, hcur, List.map_cons, ← Multiset.cons_coe, Multiset.cons_add]
      rcases coreStep_split_sum F (fun w ↦ pureTensor F (q.1 • b₁ q.2.1) (b₂ q.2.2) w)
          (pureTensor_zero_right F (q.1 • b₁ q.2.1) (b₂ q.2.2))
          (fun S' x y R' h ↦ coreStep_split_right F S' (q.1 • b₁ q.2.1) (b₂ q.2.2) x y R' h)
          Finset.univ (fun k ↦ b₃.repr c k • b₃ k) Scur _ hcur' with ⟨Sr, hSr, hrr⟩
      have hSr' : Sr.terms =
          (qs.map fun q' ↦ pureTensor F (q'.1 • b₁ q'.2.1) (b₂ q'.2.2) c : Multiset _) +
          ((Finset.univ.val.map fun k ↦
              (q.1 * b₃.repr c k) • basisPure F b₁ b₂ b₃ (q.2.1, q.2.2, k)) + Rcur) := by
        rw [hSr]
        have hmap : (Finset.univ.val.map fun k ↦
            pureTensor F (q.1 • b₁ q.2.1) (b₂ q.2.2) (b₃.repr c k • b₃ k)) =
          (Finset.univ.val.map fun k ↦
            (q.1 * b₃.repr c k) • basisPure F b₁ b₂ b₃ (q.2.1, q.2.2, k)) := by
          congr 1; funext k
          rw [pureTensor_smul_right, pureTensor_smul_left, mul_comm, mul_smul, basisPure]
        rw [hmap]
        abel
      rcases ih Sr _ hSr' with ⟨m₃, S₃, hS₃, hr₃⟩
      refine ⟨m₃ + Finset.univ.val.map (fun k ↦ (q.1 * b₃.repr c k, q.2.1, q.2.2, k)), S₃, ?_,
        hrr.trans hr₃⟩
      rw [hS₃, Multiset.map_add, Multiset.map_map]
      simp only [Function.comp_def, add_assoc]
  obtain ⟨l₂, hl₂⟩ : ∃ l₂ : List (F × ι₁ × ι₂), (l₂ : Multiset _) = m₂ := Quotient.exists_rep _
  rw [← hl₂] at hS₂
  rcases hright l₂ S₂ R (by simpa using hS₂) with ⟨m₃, S₃, hS₃, hr₃⟩
  exact ⟨m₃, S₃, hS₃, (hr₁.trans hr₂).trans hr₃⟩

private lemma coreStep_expand_all [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (S : TensorScheme F T) :
    ∃ (m : Multiset (F × ι₁ × ι₂ × ι₃)) (S' : TensorScheme F T),
      S'.terms = m.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) ∧
      Relation.ReflTransGen (CoreStep F) S S' := by
  have hgen : ∀ (l : List (U₁ ⊗[F] U₂ ⊗[F] U₃)) (Scur : TensorScheme F T)
      (mAcc : Multiset (F × ι₁ × ι₂ × ι₃)),
      Scur.terms = (l : Multiset _) + mAcc.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) →
      ∃ (m : Multiset (F × ι₁ × ι₂ × ι₃)) (S' : TensorScheme F T),
        S'.terms = m.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) ∧
        Relation.ReflTransGen (CoreStep F) Scur S' := by
    intro l
    induction l with
    | nil =>
      intro Scur mAcc hcur
      exact ⟨mAcc, Scur, by simpa using hcur, Relation.ReflTransGen.refl⟩
    | cons t ts ih =>
      intro Scur mAcc hcur
      have ht : IsRankOne F t := Scur.isRankOne t (hcur ▸ by simp)
      rcases (isRankOne_iff F).1 ht with ⟨a, b, c, rfl⟩
      have hcur' : Scur.terms = pureTensor F a b c ::ₘ
          ((ts : Multiset _) + mAcc.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2)) := by
        rw [hcur, ← Multiset.cons_coe, Multiset.cons_add]
      rcases coreStep_expand_single_term F b₁ b₂ b₃ Scur a b c _ hcur' with ⟨m₁, S₁, hS₁, hr₁⟩
      have hS₁' : S₁.terms = (ts : Multiset _) +
          (m₁ + mAcc).map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) := by
        rw [hS₁, Multiset.map_add]
        abel
      rcases ih S₁ (m₁ + mAcc) hS₁' with ⟨m', S', hS', hr₂⟩
      exact ⟨m', S', hS', hr₁.trans hr₂⟩
  obtain ⟨l, hl⟩ : ∃ l : List (U₁ ⊗[F] U₂ ⊗[F] U₃), (l : Multiset _) = S.terms :=
    Quotient.exists_rep _
  exact hgen l S 0 (by simp [hl])

private lemma coreStep_reduce_monomials [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) {T : U₁ ⊗[F] U₂ ⊗[F] U₃} :
    ∀ (n : ℕ) (m : Multiset (F × ι₁ × ι₂ × ι₃)) (S : TensorScheme F T),
      m.card = n →
      S.terms = m.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) →
      Relation.ReflTransGen (CoreStep F) S (canonicalBasisScheme F b₁ b₂ b₃ T) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m S hcard hS
    by_cases hzero : ∃ q ∈ m, q.1 = 0
    · rcases hzero with ⟨⟨r, p⟩, hmem, hr0⟩
      subst hr0
      rcases Multiset.exists_cons_of_mem hmem with ⟨m', hm'⟩
      have hS0 : S.terms = 0 ::ₘ m'.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) := by
        rw [hS, hm', Multiset.map_cons, zero_smul]
      let S₁ : TensorScheme F T :=
        { terms := m'.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2)
          isRankOne := fun x hx ↦ S.isRankOne x (hS0 ▸ Multiset.mem_cons_of_mem hx)
          sum_eq := by
            have := S.sum_eq; rw [hS0, Multiset.sum_cons, zero_add] at this; exact this }
      have hstep : CoreStep F S S₁ := Or.inr (Or.inl hS0)
      have hlt : m'.card < n := by rw [← hcard, hm', Multiset.card_cons]; omega
      exact (Relation.ReflTransGen.single hstep).trans (ih m'.card hlt m' S₁ rfl rfl)
    · push Not at hzero
      by_cases hdup : (m.map Prod.snd).Nodup
      · have heq : S = canonicalBasisScheme F b₁ b₂ b₃ T := by
          let B := tensorBasis3 F b₁ b₂ b₃
          have hcoeff : ∀ p : ι₁ × ι₂ × ι₃,
              B.repr T p = if h : ∃ r, (r, p) ∈ m then h.choose else 0 := by
            intro p
            have hT : T = (m.map (fun q ↦ q.1 • B q.2)).sum := by
              rw [← S.sum_eq, hS]
              congr 1
              refine Multiset.map_congr rfl fun q _ ↦ ?_
              rw [tensorBasis3_apply]
            rw [hT, map_multiset_sum, Multiset.map_map]
            have hsum_apply : ∀ (m₀ : Multiset (F × ι₁ × ι₂ × ι₃)),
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
          apply TensorScheme.ext
          rw [hS]
          have hS_rew : m.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) =
              (m.map Prod.snd).map (fun p ↦ B.repr T p • B p) := by
            rw [Multiset.map_map]
            refine Multiset.map_congr rfl fun q hq ↦ ?_
            simp only [Function.comp_def, hm_mem q hq, B, tensorBasis3_apply]
          rw [hS_rew, hsupp]
          rfl
        rw [heq]
      · have hexdup : ∃ (r₁ r₂ : F) (p : ι₁ × ι₂ × ι₃) (m' : Multiset (F × ι₁ × ι₂ × ι₃)),
            m = (r₁, p) ::ₘ (r₂, p) ::ₘ m' := by
          obtain ⟨l, rfl⟩ : ∃ l : List (F × ι₁ × ι₂ × ι₃), (l : Multiset _) = m :=
            Quotient.exists_rep m
          have hlnodup : ¬ (l.map Prod.snd).Nodup := by simpa using hdup
          have hfind : ∀ (xs : List (F × ι₁ × ι₂ × ι₃)), ¬ (xs.map Prod.snd).Nodup →
              ∃ (r₁ r₂ : F) (p : ι₁ × ι₂ × ι₃) (m' : Multiset (F × ι₁ × ι₂ × ι₃)),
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
        rcases hexdup with ⟨r₁, r₂, p, m', hm'⟩
        have hS' : S.terms = (r₁ • basisPure F b₁ b₂ b₃ p) ::ₘ
            (r₂ • basisPure F b₁ b₂ b₃ p) ::ₘ
            m'.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) := by
          rw [hS, hm', Multiset.map_cons, Multiset.map_cons]
        rcases coreStep_combine_same F S r₁ r₂ (b₁ p.1) (b₂ p.2.1) (b₃ p.2.2) _ hS' with
          ⟨S₁, hS₁, hreach1⟩
        let m₁ : Multiset (F × ι₁ × ι₂ × ι₃) := (r₁ + r₂, p) ::ₘ m'
        have hS₁' : S₁.terms = m₁.map (fun q ↦ q.1 • basisPure F b₁ b₂ b₃ q.2) := by
          simpa [m₁, basisPure] using hS₁
        have hlt : m₁.card < n := by
          rw [← hcard, hm']
          simp [m₁]
        exact hreach1.trans (ih m₁.card hlt m₁ S₁ rfl hS₁')

private lemma coreStep_symm_trans {T : U₁ ⊗[F] U₂ ⊗[F] U₃} {A B : TensorScheme F T}
    (h : Relation.ReflTransGen (CoreStep F) A B) :
    Relation.ReflTransGen (CoreStep F) B A := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single hstep.symm).trans ih

/-- Any two `TensorScheme F T` over finite-dimensional spaces are connected by `CoreStep`s. -/
theorem coreStep_connected [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) {T : U₁ ⊗[F] U₂ ⊗[F] U₃}
    (S₁ S₂ : TensorScheme F T) :
    Relation.ReflTransGen (CoreStep F) S₁ S₂ := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  cases nonempty_fintype ι₃
  rcases coreStep_expand_all F b₁ b₂ b₃ S₁ with ⟨m₁, T₁, hT₁, hr₁⟩
  rcases coreStep_expand_all F b₁ b₂ b₃ S₂ with ⟨m₂, T₂, hT₂, hr₂⟩
  have hc₁ := hr₁.trans (coreStep_reduce_monomials F b₁ b₂ b₃ m₁.card m₁ T₁ rfl hT₁)
  have hc₂ := hr₂.trans (coreStep_reduce_monomials F b₁ b₂ b₃ m₂.card m₂ T₂ rfl hT₂)
  exact hc₁.trans (coreStep_symm_trans F hc₂)

/-- General Kauers–Moosbauer connectivity: the undirected flip graph of any tensor `T` in a
finite-dimensional 3-tensor space over any field `F` is connected. -/
theorem flipGraph_connected [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) (T : U₁ ⊗[F] U₂ ⊗[F] U₃) :
    (flipGraph F T).Connected := by
  refine ⟨fun S₁ S₂ ↦ ?_⟩
  have h := coreStep_connected F b₁ b₂ b₃ S₁ S₂
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hstep ih => exact ih.trans (flipGraph_reachable_of_coreStep F hstep)

/-- Weak connectivity of the adaptive flip graph for any tensor `T` in a finite-dimensional
3-tensor space over any field `F`. -/
theorem adaptiveFlipGraph_connected [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) (T : U₁ ⊗[F] U₂ ⊗[F] U₃) :
    (adaptiveFlipGraph F T).Connected := by
  refine ⟨fun S₁ S₂ ↦ ?_⟩
  have h := coreStep_connected F b₁ b₂ b₃ S₁ S₂
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | tail _ hstep ih => exact ih.trans (adaptiveFlipGraph_reachable_of_coreStep F hstep)

/-- Strong (directed) connectivity of the adaptive flip graph for any tensor `T` of rank at least
`2` in a finite-dimensional 3-tensor space over any field `F`. -/
theorem adaptiveFlip_strongly_connected [Finite ι₁] [Finite ι₂] [Finite ι₃]
    (b₁ : Module.Basis ι₁ F U₁) (b₂ : Module.Basis ι₂ F U₂)
    (b₃ : Module.Basis ι₃ F U₃) {T : U₁ ⊗[F] U₂ ⊗[F] U₃} (hr : 2 ≤ tensorRank F T)
    (S₁ S₂ : TensorScheme F T) :
    Relation.ReflTransGen (AdaptiveFlipStep F) S₁ S₂ := by
  have h := coreStep_connected F b₁ b₂ b₃ S₁ S₂
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.trans (adaptiveFlipStep_of_coreStep F hr hstep)

end BasisConnectivity

end CoreStep

/-! ### Specialization to `(l, m, n)` matrix multiplication (Theorems 2.10 and 2.15) -/

section MatMulConnectivity

variable (F : Type*) [Field F]

/-- Standard entry basis of `Matrix (Fin p) (Fin q) F` indexed by `Fin p × Fin q`. -/
noncomputable def matrixBasis (p q : ℕ) :
    Module.Basis (Fin p × Fin q) F (Matrix (Fin p) (Fin q) F) :=
  Module.Basis.ofEquivFun
    { toFun := fun M ij ↦ M ij.1 ij.2
      invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Theorem 2.10** (`main.tex:167-169`, Kauers–Moosbauer 2023): the `(l, m, n)` flip graph is
connected for all `l, m, n : ℕ` over every field `F`. -/
theorem matMulFlipGraph_connected (l m n : ℕ) :
    (matMulFlipGraph F l m n).Connected :=
  flipGraph_connected F (matrixBasis F l m) (matrixBasis F m n) (matrixBasis F n l)
    (matMulTensor F l m n)

/-- **Theorem 2.15 (weak connectivity)** (`main.tex:208-211`): the underlying undirected graph of
the adaptive `(l, m, n)` flip graph is connected for all `l, m, n : ℕ` over every field `F`. -/
theorem adaptiveMatMulFlipGraph_connected (l m n : ℕ) :
    (adaptiveMatMulFlipGraph F l m n).Connected :=
  adaptiveFlipGraph_connected F (matrixBasis F l m) (matrixBasis F m n) (matrixBasis F n l)
    (matMulTensor F l m n)

/-- **Theorem 2.15 (weak connectivity over `ZMod 2`)** (`main.tex:208-211`). -/
theorem adaptiveMatMulFlipGraph_zmod2_connected (l m n : ℕ) :
    (adaptiveMatMulFlipGraph (ZMod 2) l m n).Connected :=
  adaptiveMatMulFlipGraph_connected (ZMod 2) l m n

/-- Coordinate extraction linear functional on `MatMulTensorSpace F l m n` sending
`pureTensor F A B C ↦ A i₁ j₁ * B j₂ k₁ * C k₂ i₂`. -/
private noncomputable def coordEval (l m n : ℕ)
    (i₁ i₂ : Fin l) (j₁ j₂ : Fin m) (k₁ k₂ : Fin n) :
    MatMulTensorSpace F l m n →ₗ[F] F :=
  liftTensor3 F
    (LinearMap.mk₂' F F
      (fun A B ↦
        { toFun := fun C ↦ A i₁ j₁ * B j₂ k₁ * C k₂ i₂
          map_add' := fun C₁ C₂ ↦ by simp [Matrix.add_apply, mul_add]
          map_smul' := fun r C ↦ by
            simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring })
      (fun A₁ A₂ B ↦ by ext C; simp [Matrix.add_apply, add_mul])
      (fun r A B ↦ by ext C; simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
        smul_eq_mul, LinearMap.smul_apply]; ring)
      (fun A B₁ B₂ ↦ by ext C; simp [Matrix.add_apply, mul_add, add_mul])
      (fun r A B ↦ by ext C; simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
        smul_eq_mul, LinearMap.smul_apply]; ring))

private lemma coordEval_pureTensor (l m n : ℕ)
    (i₁ i₂ : Fin l) (j₁ j₂ : Fin m) (k₁ k₂ : Fin n)
    (A : Matrix (Fin l) (Fin m) F) (B : Matrix (Fin m) (Fin n) F)
    (C : Matrix (Fin n) (Fin l) F) :
    coordEval F l m n i₁ i₂ j₁ j₂ k₁ k₂ (pureTensor F A B C) =
      A i₁ j₁ * B j₂ k₁ * C k₂ i₂ := by
  simp [coordEval]

private lemma coordEval_matMulTensor (l m n : ℕ)
    (i₁ i₂ : Fin l) (j₁ j₂ : Fin m) (k₁ k₂ : Fin n) :
    coordEval F l m n i₁ i₂ j₁ j₂ k₁ k₂ (matMulTensor F l m n) =
      if i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ then 1 else 0 := by
  classical
  rw [matMulTensor_eq_sum]
  simp only [map_sum, coordEval_pureTensor, matUnit_apply]
  rw [Finset.sum_eq_single i₁]
  · rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single k₁]
      · split_ifs <;> simp_all
      · intro k _ hk; simp [hk]
      · intro hk; exact absurd (Finset.mem_univ k₁) hk
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ ↦ by simp [hj]
    · intro hj; exact absurd (Finset.mem_univ j₁) hj
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hi]
  · intro hi; exact absurd (Finset.mem_univ i₁) hi

/-- Whenever `1 ≤ l`, `1 ≤ m`, `1 ≤ n`, and `2 ≤ l * m * n`, the `(l, m, n)` matrix multiplication
tensor has rank at least `2` over every field `F`. -/
theorem two_le_tensorRank_matMulTensor {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n) :
    2 ≤ tensorRank F (matMulTensor F l m n) := by
  by_contra hlt
  have hle : tensorRank F (matMulTensor F l m n) ≤ 1 := by omega
  rcases (tensorRank_le_iff F).1 hle with ⟨t, ht, hsum⟩
  rw [Fin.sum_univ_one] at hsum
  rcases (isRankOne_iff F).1 (ht 0) with ⟨A, B, C, h0⟩
  have hM : matMulTensor F l m n = pureTensor F A B C := hsum.symm.trans h0
  have hdiag : ∀ (i : Fin l) (j : Fin m) (k : Fin n), A i j * B j k * C k i = 1 := by
    intro i j k
    have h := congrArg (coordEval F l m n i i j j k k) hM
    rw [coordEval_matMulTensor, coordEval_pureTensor] at h
    simpa using h.symm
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
    have hzero : A i0 j0 * B j0 k0 * C k0 i1 = 0 := by
      have h := congrArg (coordEval F l m n i0 i1 j0 j0 k0 k0) hM
      rw [coordEval_matMulTensor, coordEval_pureTensor] at h
      simp only [hne, false_and, ↓reduceIte] at h
      exact h.symm
    have h1 := hdiag i0 j0 k0
    have h2' := hdiag i1 j0 k0
    have hA : A i0 j0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (h1.symm ▸ one_ne_zero))
    have hB : B j0 k0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (h1.symm ▸ one_ne_zero))
    have hC : C k0 i1 ≠ 0 := right_ne_zero_of_mul (h2'.symm ▸ one_ne_zero)
    exact mul_ne_zero (mul_ne_zero hA hB) hC hzero
  · let j1 : Fin m := ⟨1, hm2⟩
    have hne : j0 ≠ j1 := fun h ↦ by have hv := congrArg Fin.val h; simp [j0, j1] at hv
    have hzero : A i0 j0 * B j1 k0 * C k0 i0 = 0 := by
      have h := congrArg (coordEval F l m n i0 i0 j0 j1 k0 k0) hM
      rw [coordEval_matMulTensor, coordEval_pureTensor] at h
      simp only [hne, false_and, and_false, ↓reduceIte] at h
      exact h.symm
    have h1 := hdiag i0 j0 k0
    have h2' := hdiag i0 j1 k0
    have hA : A i0 j0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (h1.symm ▸ one_ne_zero))
    have hB : B j1 k0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (h2'.symm ▸ one_ne_zero))
    have hC : C k0 i0 ≠ 0 := right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
    exact mul_ne_zero (mul_ne_zero hA hB) hC hzero
  · let k1 : Fin n := ⟨1, hn2⟩
    have hne : k0 ≠ k1 := fun h ↦ by have hv := congrArg Fin.val h; simp [k0, k1] at hv
    have hzero : A i0 j0 * B j0 k0 * C k1 i0 = 0 := by
      have h := congrArg (coordEval F l m n i0 i0 j0 j0 k0 k1) hM
      rw [coordEval_matMulTensor, coordEval_pureTensor] at h
      simp only [hne, and_false, ↓reduceIte] at h
      exact h.symm
    have h1 := hdiag i0 j0 k0
    have h2' := hdiag i0 j0 k1
    have hA : A i0 j0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (h1.symm ▸ one_ne_zero))
    have hB : B j0 k0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (h1.symm ▸ one_ne_zero))
    have hC : C k1 i0 ≠ 0 := right_ne_zero_of_mul (h2'.symm ▸ one_ne_zero)
    exact mul_ne_zero (mul_ne_zero hA hB) hC hzero

/-- **Theorem 2.15 (strong directed connectivity over any field `F`)** (`main.tex:208-211`,
Arai–Ichikawa–Hukushima 2024): for all `1 ≤ l`, `1 ≤ m`, `1 ≤ n` with `2 ≤ l * m * n`, any two
`(l, m, n)` schemes are connected by a directed path of flips, pluses, and reductions. -/
theorem adaptiveMatMulFlipGraph_strongly_connected {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n)
    (S₁ S₂ : MatMulScheme F l m n) :
    Relation.ReflTransGen (AdaptiveFlipStep F) S₁ S₂ :=
  adaptiveFlip_strongly_connected F (matrixBasis F l m) (matrixBasis F m n) (matrixBasis F n l)
    (two_le_tensorRank_matMulTensor F hl hm hn h2) S₁ S₂

/-- **Theorem 2.15 (strong directed connectivity over `ZMod 2`)** (`main.tex:208-211`). -/
theorem adaptiveMatMulFlipGraph_zmod2_strongly_connected {l m n : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (h2 : 2 ≤ l * m * n)
    (S₁ S₂ : MatMulScheme (ZMod 2) l m n) :
    Relation.ReflTransGen (AdaptiveFlipStep (ZMod 2)) S₁ S₂ :=
  adaptiveMatMulFlipGraph_strongly_connected (ZMod 2) hl hm hn h2 S₁ S₂

/-! ### Sharpness and formalization-note counterexamples -/

/-- Sharpness of the `2 ≤ l * m * n` hypothesis for directed strong connectivity: at `(1, 1, 1)`
over `ZMod 2`, `standardScheme (ZMod 2) 1 1 1` has rank `1` and zero outgoing directed adaptive
edges, so it cannot reach `(standardScheme (ZMod 2) 1 1 1).consZero`. -/
theorem not_strongly_connected_adaptiveMatMulFlipGraph_one :
    ¬ Relation.ReflTransGen (AdaptiveFlipStep (ZMod 2))
        (standardScheme (ZMod 2) 1 1 1)
        ((standardScheme (ZMod 2) 1 1 1).consZero (ZMod 2)) := by
  have hno : ∀ S' : MatMulScheme (ZMod 2) 1 1 1,
      ¬ AdaptiveFlipStep (ZMod 2) (standardScheme (ZMod 2) 1 1 1) S' := by
    intro S' hstep
    have hrank1 : (standardScheme (ZMod 2) 1 1 1).rank = 1 := standardScheme_rank (ZMod 2) 1 1 1
    rcases hstep.cases with hf | hp | hr
    · have := hf.two_le_rank; omega
    · have := hp.two_le_rank; omega
    · have h0 : S'.rank = 0 := by have := hr.rank_eq; omega
      have hT0 : matMulTensor (ZMod 2) 1 1 1 = 0 := by
        have htr : tensorRank (ZMod 2) (matMulTensor (ZMod 2) 1 1 1) = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ S'.tensorRank_le_rank)
        exact (tensorRank_eq_zero_iff (ZMod 2)).1 htr
      have hev := congrArg (coordEval (ZMod 2) 1 1 1 0 0 0 0 0 0) hT0
      rw [coordEval_matMulTensor, map_zero] at hev
      simp at hev
  intro hreach
  have hfixed : ∀ S₁ S₂ : MatMulScheme (ZMod 2) 1 1 1,
      Relation.ReflTransGen (AdaptiveFlipStep (ZMod 2)) S₁ S₂ →
      S₁ = standardScheme (ZMod 2) 1 1 1 → S₂ = S₁ := by
    intro S₁ S₂ hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; rfl
    | head hstep _ _ => intro hEq; exact absurd (hEq ▸ hstep) (hno _)
  have heq := hfixed _ _ hreach rfl
  have hcard := congrArg (TensorScheme.rank (ZMod 2)) heq
  simp [TensorScheme.rank_eq_card, TensorScheme.consZero] at hcard

/-- Counterexample over `ZMod 2` to the literal proportionality formula in Definition 2.8
(`main.tex:154-161`): taking `a₁ = 0 • a`, `a₂ = 1 • a`, `b₂ = 1 • b₁` (`t = 2`), the literal
formula `a₁ ⊗ b₁ ⊗ (c₁ + α₁ β₁ c₂)` yields `0`, failing to preserve the tensor sum `a ⊗ b₁ ⊗ c₂`.
-/
theorem literal_reduction_fails_sum_zmod2 :
    let a : Matrix (Fin 1) (Fin 1) (ZMod 2) := matUnit (ZMod 2) 0 0
    let b₁ : Matrix (Fin 1) (Fin 1) (ZMod 2) := matUnit (ZMod 2) 0 0
    let c₁ : Matrix (Fin 1) (Fin 1) (ZMod 2) := matUnit (ZMod 2) 0 0
    let c₂ : Matrix (Fin 1) (Fin 1) (ZMod 2) := matUnit (ZMod 2) 0 0
    let α₁ : ZMod 2 := 0
    let α₂ : ZMod 2 := 1
    let β₁ : ZMod 2 := 1
    pureTensor (ZMod 2) (α₁ • a) b₁ (c₁ + (α₁ * β₁) • c₂) ≠
      pureTensor (ZMod 2) (α₁ • a) b₁ c₁ + pureTensor (ZMod 2) (α₂ • a) (β₁ • b₁) c₂ := by
  dsimp only
  intro h
  have hev := congrArg (coordEval (ZMod 2) 1 1 1 0 0 0 0 0 0) h
  simp only [zero_smul, pureTensor_zero_left, map_zero, map_add, one_smul,
    coordEval_pureTensor, matUnit_apply] at hev
  simp at hev

/-- Counterexample over `ℚ` with all `αᵢ ≠ 0` to the literal proportionality formula in
Definition 2.8 (`main.tex:154-161`): taking `a₁ = 2 • a`, `a₂ = 1 • a`, `b₂ = 1 • b₁` (`t = 2`),
the original sum has coefficient `3` while the literal formula `a₁ ⊗ b₁ ⊗ (c₁ + α₁ β₁ c₂)` has
coefficient `6 ≠ 3`. -/
theorem literal_reduction_fails_sum_rat :
    let a : Matrix (Fin 1) (Fin 1) ℚ := matUnit ℚ 0 0
    let b₁ : Matrix (Fin 1) (Fin 1) ℚ := matUnit ℚ 0 0
    let c₁ : Matrix (Fin 1) (Fin 1) ℚ := matUnit ℚ 0 0
    let c₂ : Matrix (Fin 1) (Fin 1) ℚ := matUnit ℚ 0 0
    let α₁ : ℚ := 2
    let α₂ : ℚ := 1
    let β₁ : ℚ := 1
    (α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ β₁ ≠ 0) ∧
    pureTensor ℚ (α₁ • a) b₁ (c₁ + (α₁ * β₁) • c₂) ≠
      pureTensor ℚ (α₁ • a) b₁ c₁ + pureTensor ℚ (α₂ • a) (β₁ • b₁) c₂ := by
  dsimp only
  refine ⟨by norm_num, fun h ↦ ?_⟩
  have hev := congrArg (coordEval ℚ 1 1 1 0 0 0 0 0 0) h
  simp only [map_add, coordEval_pureTensor, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    matUnit_apply] at hev
  norm_num at hev

end MatMulConnectivity

end Papers.arxiv_2506_22113
