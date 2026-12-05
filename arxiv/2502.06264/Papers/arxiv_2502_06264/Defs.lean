module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Manuel Kauers, "Flip Graphs
   for Polynomial Multiplication", arXiv:2502.06264, https://arxiv.org/abs/2502.06264. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tensors, Flip Graphs, and the Polynomial Multiplication Tensor

Core definitions and Section 2–3 results for Shaoshi Chen and Manuel Kauers,
*Flip Graphs for Polynomial Multiplication* (`arXiv:2502.06264`, `main.tex:191-376`).

## Main definitions

- `Papers.arxiv_2502_06264.IsPureTensor`: rank-one (pure) tensors `u ⊗ₜ v ⊗ₜ w` in
  `U ⊗[K] V ⊗[K] W`.
- `Papers.arxiv_2502_06264.TensorRep`: finite multiset representation of a 3-tensor as a sum
  of pure tensors.
- `Papers.arxiv_2502_06264.tensorRank`: the tensor rank of `T : U ⊗[K] V ⊗[K] W`.
- `Papers.arxiv_2502_06264.IsFlip`, `Papers.arxiv_2502_06264.IsReduction`,
  `Papers.arxiv_2502_06264.IsSplit`, `Papers.arxiv_2502_06264.FlipPath`: single flip,
  reduction, and split operations and flip-graph paths tracking flip and reduction counts.
- `Papers.arxiv_2502_06264.polyMulTensor`, `Papers.arxiv_2502_06264.stdPolyMulRep`,
  `Papers.arxiv_2502_06264.lagrangePoly`, `Papers.arxiv_2502_06264.toomCookPolyMulRep`:
  Definition 1, Lagrange basis polynomials `c^{(k)}` (`eq:ck`), and the Toom–Cook representation
  (`eq:toomcook`).

## Main results

- `Papers.arxiv_2502_06264.IsFlip.symm`, `Papers.arxiv_2502_06264.IsFlip.exists_split_red`:
  reversibility of flips and decomposition of every flip into a split followed by a reduction.
- `Papers.arxiv_2502_06264.FlipPath.mapSemilinear`, `Papers.arxiv_2502_06264.FlipPath.swapUV`,
  `Papers.arxiv_2502_06264.FlipPath.add_left`, `Papers.arxiv_2502_06264.FlipPath.add_right`,
  `Papers.arxiv_2502_06264.FlipPath.exists_intermediate_card`: functoriality, symmetry,
  direct-sum lifting, and intermediate-rank extraction for flip-graph paths.
- `Papers.arxiv_2502_06264.lemma_A`: Lemma A (`\label{A}`, `main.tex:351-366`), expressing
  each monomial `c_{i+j}` in the Lagrange basis.
- `Papers.arxiv_2502_06264.tensorRank_polyMulTensor_eq`: optimality of the Toom–Cook rank
  `n + m + 1` over fields containing at least `n + m + 1` distinct elements (`main.tex:370-375`).
-/

public section

namespace Papers.arxiv_2502_06264

open scoped TensorProduct
open Polynomial

/-! ### 1. Pure Tensors, Representations, and Tensor Rank -/

section TensorRep

variable (K : Type*) {U V W : Type*}
variable [CommRing K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module K U] [Module K V] [Module K W]

/-- A 3-tensor `t : U ⊗[K] V ⊗[K] W` is pure (rank at most one) if it has the form
`u ⊗ₜ[K] v ⊗ₜ[K] w`. -/
def IsPureTensor (t : U ⊗[K] V ⊗[K] W) : Prop :=
  ∃ u : U, ∃ v : V, ∃ w : W, t = u ⊗ₜ[K] v ⊗ₜ[K] w

/-- Pure tensor constructor lemma. -/
theorem isPureTensor_tmul (u : U) (v : V) (w : W) :
    IsPureTensor K (u ⊗ₜ[K] v ⊗ₜ[K] w) :=
  ⟨u, v, w, rfl⟩

/-- The zero tensor is pure. -/
theorem isPureTensor_zero : IsPureTensor K (0 : U ⊗[K] V ⊗[K] W) :=
  ⟨0, 0, 0, by simp⟩

/-- Unpacking a pure tensor into its three factor vectors. -/
theorem IsPureTensor.exists_tmul {t : U ⊗[K] V ⊗[K] W} (h : IsPureTensor K t) :
    ∃ u : U, ∃ v : V, ∃ w : W, t = u ⊗ₜ[K] v ⊗ₜ[K] w :=
  h

/-- A finite representation of a 3-tensor `T : U ⊗[K] V ⊗[K] W` as a multiset of pure tensors
summing to `T` (a vertex of the flip graph of `T`, `main.tex:204-208, 271-273`). -/
@[ext]
structure TensorRep (T : U ⊗[K] V ⊗[K] W) where
  /-- The multiset of pure tensor summands. -/
  terms : Multiset (U ⊗[K] V ⊗[K] W)
  /-- Every summand in `terms` is a pure tensor. -/
  all_pure : ∀ t ∈ terms, IsPureTensor K t
  /-- The summands sum to `T`. -/
  sum_eq : terms.sum = T

/-- Every element of `U ⊗[K] V ⊗[K] W` admits a finite representation as a sum of pure tensors. -/
theorem exists_tensorRep (T : U ⊗[K] V ⊗[K] W) : Nonempty (TensorRep K T) := by
  refine TensorProduct.inductionOn (motive := fun T ↦ Nonempty (TensorRep K T)) T ?_ ?_
  · intro uv w
    refine TensorProduct.inductionOn (motive := fun uv ↦ Nonempty (TensorRep K (uv ⊗ₜ[K] w)))
      uv ?_ ?_
    · intro u v
      exact ⟨⟨{u ⊗ₜ[K] v ⊗ₜ[K] w}, fun t ht ↦ by
        rw [Multiset.mem_singleton.mp ht]; exact isPureTensor_tmul K u v w, by simp⟩⟩
    · rintro x y ⟨Rx⟩ ⟨Ry⟩
      refine ⟨⟨Rx.terms + Ry.terms, ?_, ?_⟩⟩
      · intro t ht
        rcases Multiset.mem_add.mp ht with hx | hy
        · exact Rx.all_pure t hx
        · exact Ry.all_pure t hy
      · rw [Multiset.sum_add, Rx.sum_eq, Ry.sum_eq, TensorProduct.add_tmul]
  · rintro x y ⟨Rx⟩ ⟨Ry⟩
    refine ⟨⟨Rx.terms + Ry.terms, ?_, ?_⟩⟩
    · intro t ht
      rcases Multiset.mem_add.mp ht with hx | hy
      · exact Rx.all_pure t hx
      · exact Ry.all_pure t hy
    · rw [Multiset.sum_add, Rx.sum_eq, Ry.sum_eq]

/-- The tensor rank of `T : U ⊗[K] V ⊗[K] W` is the minimum number of pure tensors summing to `T`
(`main.tex:122-124, 210-212`). -/
noncomputable def tensorRank (T : U ⊗[K] V ⊗[K] W) : ℕ :=
  sInf {k : ℕ | ∃ R : TensorRep K T, R.terms.card = k}

/-- Every tensor representation bounds the tensor rank from above. -/
theorem tensorRank_le_card {T : U ⊗[K] V ⊗[K] W} (R : TensorRep K T) :
    tensorRank K T ≤ R.terms.card :=
  Nat.sInf_le ⟨R, rfl⟩

/-- There exists a tensor representation achieving the tensor rank. -/
theorem exists_tensorRep_card_eq_tensorRank (T : U ⊗[K] V ⊗[K] W) :
    ∃ R : TensorRep K T, R.terms.card = tensorRank K T := by
  obtain ⟨R₀⟩ := exists_tensorRep K T
  exact Nat.sInf_mem (s := {k : ℕ | ∃ R : TensorRep K T, R.terms.card = k}) ⟨R₀.terms.card, R₀, rfl⟩

/-- Lower bound characterization of `tensorRank`. -/
theorem le_tensorRank_iff {T : U ⊗[K] V ⊗[K] W} {r : ℕ} :
    r ≤ tensorRank K T ↔ ∀ R : TensorRep K T, r ≤ R.terms.card := by
  constructor
  · intro h R
    exact h.trans (tensorRank_le_card K R)
  · intro h
    obtain ⟨R, hR⟩ := exists_tensorRep_card_eq_tensorRank K T
    rw [← hR]
    exact h R

/-- Addition (direct concatenation of multisets) of two tensor representations. -/
def TensorRep.add {T₁ T₂ : U ⊗[K] V ⊗[K] W}
    (R₁ : TensorRep K T₁) (R₂ : TensorRep K T₂) : TensorRep K (T₁ + T₂) where
  terms := R₁.terms + R₂.terms
  all_pure t ht := by
    rcases Multiset.mem_add.mp ht with h₁ | h₂
    · exact R₁.all_pure t h₁
    · exact R₂.all_pure t h₂
  sum_eq := by rw [Multiset.sum_add, R₁.sum_eq, R₂.sum_eq]

@[simp]
theorem TensorRep.add_terms {T₁ T₂ : U ⊗[K] V ⊗[K] W}
    (R₁ : TensorRep K T₁) (R₂ : TensorRep K T₂) :
    (R₁.add K R₂).terms = R₁.terms + R₂.terms := by
  rfl

theorem TensorRep.card_add {T₁ T₂ : U ⊗[K] V ⊗[K] W}
    (R₁ : TensorRep K T₁) (R₂ : TensorRep K T₂) :
    (R₁.add K R₂).terms.card = R₁.terms.card + R₂.terms.card := by
  simp [TensorRep.add_terms]

/-- Transport a `TensorRep` along a tensor equality. -/
def TensorRep.cast {T₁ T₂ : U ⊗[K] V ⊗[K] W} (h : T₁ = T₂) (R : TensorRep K T₁) :
    TensorRep K T₂ where
  terms := R.terms
  all_pure := R.all_pure
  sum_eq := R.sum_eq.trans h

@[simp]
theorem TensorRep.cast_terms {T₁ T₂ : U ⊗[K] V ⊗[K] W} (h : T₁ = T₂) (R : TensorRep K T₁) :
    (R.cast K h).terms = R.terms := by
  rfl

end TensorRep

/-! ### 2. Flips, Reductions, Splits, and Flip-Graph Paths -/

section FlipGraph

variable (K : Type*) {U V W : Type*}
variable [CommRing K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module K U] [Module K V] [Module K W]

/-- A single flip on multisets of 3-tensors (`main.tex:242-250`): two summands agreeing in one
of the three tensor modes are transformed by subtracting a scalar multiple in a second mode and
adding the corresponding multiple in the third mode. Because summands are actual elements of
`U ⊗[K] V ⊗[K] W`, scalar movement `(α • u) ⊗ₜ v ⊗ₜ w = u ⊗ₜ (α • v) ⊗ₜ w = u ⊗ₜ v ⊗ₜ (α • w)`
is built directly into equality of pure tensors (`main.tex:200, 864-866`). -/
inductive IsFlipMultiset :
    Multiset (U ⊗[K] V ⊗[K] W) → Multiset (U ⊗[K] V ⊗[K] W) → Prop
  | mode1 (rest : Multiset (U ⊗[K] V ⊗[K] W)) (u : U) (v₁ v₂ : V) (w₁ w₂ : W) (lam : K) :
      IsFlipMultiset
        ((u ⊗ₜ[K] v₁ ⊗ₜ[K] w₁) ::ₘ (u ⊗ₜ[K] v₂ ⊗ₜ[K] w₂) ::ₘ rest)
        ((u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁) ::ₘ
          (u ⊗ₜ[K] v₂ ⊗ₜ[K] (w₂ + lam • w₁)) ::ₘ rest)
  | mode2 (rest : Multiset (U ⊗[K] V ⊗[K] W)) (u₁ u₂ : U) (v : V) (w₁ w₂ : W) (lam : K) :
      IsFlipMultiset
        ((u₁ ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ (u₂ ⊗ₜ[K] v ⊗ₜ[K] w₂) ::ₘ rest)
        (((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ
          (u₂ ⊗ₜ[K] v ⊗ₜ[K] (w₂ + lam • w₁)) ::ₘ rest)
  | mode3 (rest : Multiset (U ⊗[K] V ⊗[K] W)) (u₁ u₂ : U) (v₁ v₂ : V) (w : W) (lam : K) :
      IsFlipMultiset
        ((u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ (u₂ ⊗ₜ[K] v₂ ⊗ₜ[K] w) ::ₘ rest)
        (((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ
          (u₂ ⊗ₜ[K] (v₂ + lam • v₁) ⊗ₜ[K] w) ::ₘ rest)

/-- A single reduction on multisets of 3-tensors (`main.tex:221-225`): two summands agreeing in
two modes are merged into one summand. -/
inductive IsReductionMultiset :
    Multiset (U ⊗[K] V ⊗[K] W) → Multiset (U ⊗[K] V ⊗[K] W) → Prop
  | mode1 (rest : Multiset (U ⊗[K] V ⊗[K] W)) (u₁ u₂ : U) (v : V) (w : W) :
      IsReductionMultiset
        ((u₁ ⊗ₜ[K] v ⊗ₜ[K] w) ::ₘ (u₂ ⊗ₜ[K] v ⊗ₜ[K] w) ::ₘ rest)
        (((u₁ + u₂) ⊗ₜ[K] v ⊗ₜ[K] w) ::ₘ rest)
  | mode2 (rest : Multiset (U ⊗[K] V ⊗[K] W)) (u : U) (v₁ v₂ : V) (w : W) :
      IsReductionMultiset
        ((u ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ (u ⊗ₜ[K] v₂ ⊗ₜ[K] w) ::ₘ rest)
        ((u ⊗ₜ[K] (v₁ + v₂) ⊗ₜ[K] w) ::ₘ rest)
  | mode3 (rest : Multiset (U ⊗[K] V ⊗[K] W)) (u : U) (v : V) (w₁ w₂ : W) :
      IsReductionMultiset
        ((u ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ (u ⊗ₜ[K] v ⊗ₜ[K] w₂) ::ₘ rest)
        ((u ⊗ₜ[K] v ⊗ₜ[K] (w₁ + w₂)) ::ₘ rest)

/-- A single flip between two tensor representations of the same tensor `T`. -/
def IsFlip {T : U ⊗[K] V ⊗[K] W} (R₁ R₂ : TensorRep K T) : Prop :=
  IsFlipMultiset K R₁.terms R₂.terms

/-- Characterization of `IsFlip` in terms of `IsFlipMultiset`. -/
theorem isFlip_iff {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} :
    IsFlip K R₁ R₂ ↔ IsFlipMultiset K R₁.terms R₂.terms :=
  Iff.rfl

/-- A single reduction between two tensor representations of the same tensor `T`. -/
def IsReduction {T : U ⊗[K] V ⊗[K] W} (R₁ R₂ : TensorRep K T) : Prop :=
  IsReductionMultiset K R₁.terms R₂.terms

/-- Characterization of `IsReduction` in terms of `IsReductionMultiset`. -/
theorem isReduction_iff {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} :
    IsReduction K R₁ R₂ ↔ IsReductionMultiset K R₁.terms R₂.terms :=
  Iff.rfl

/-- A single split between two tensor representations of the same tensor `T` (a reduction applied
backwards, `main.tex:214-219, 225`). -/
def IsSplit {T : U ⊗[K] V ⊗[K] W} (R₁ R₂ : TensorRep K T) : Prop :=
  IsReduction K R₂ R₁

/-- A flip preserves the multiset sum. -/
theorem IsFlipMultiset.sum_eq {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) : s₁.sum = s₂.sum := by
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    simp only [Multiset.sum_cons, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    abel
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    simp only [Multiset.sum_cons, TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    simp only [Multiset.sum_cons, TensorProduct.sub_tmul, TensorProduct.tmul_add,
      TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    abel

/-- A flip preserves the number of summands (`main.tex:253`). -/
theorem IsFlipMultiset.card_eq {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) : s₁.card = s₂.card := by
  cases h <;> simp

/-- A flip is reversible (`main.tex:267-269`). -/
theorem IsFlipMultiset.symm {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) : IsFlipMultiset K s₂ s₁ := by
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    have h1 := IsFlipMultiset.mode1 (K := K) rest u (v₁ - lam • v₂) v₂ w₁ (w₂ + lam • w₁) (-lam)
    simpa [sub_neg_eq_add, neg_smul, sub_add_cancel, add_neg_cancel_right] using h1
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    have h1 := IsFlipMultiset.mode2 (K := K) rest (u₁ - lam • u₂) u₂ v w₁ (w₂ + lam • w₁) (-lam)
    simpa [sub_neg_eq_add, neg_smul, sub_add_cancel, add_neg_cancel_right] using h1
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    have h1 := IsFlipMultiset.mode3 (K := K) rest (u₁ - lam • u₂) u₂ v₁ (v₂ + lam • v₁) w (-lam)
    simpa [sub_neg_eq_add, neg_smul, sub_add_cancel, add_neg_cancel_right] using h1

/-- Reversibility of flips on `TensorRep` (`main.tex:267-269`). -/
theorem IsFlip.symm {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T}
    (h : IsFlip K R₁ R₂) : IsFlip K R₂ R₁ :=
  IsFlipMultiset.symm K h

/-- A reduction preserves the multiset sum. -/
theorem IsReductionMultiset.sum_eq {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsReductionMultiset K s₁ s₂) : s₁.sum = s₂.sum := by
  cases h with
  | mode1 rest u₁ u₂ v w =>
    simp only [Multiset.sum_cons, TensorProduct.add_tmul]
    abel
  | mode2 rest u v₁ v₂ w =>
    simp only [Multiset.sum_cons, TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel
  | mode3 rest u v w₁ w₂ =>
    simp only [Multiset.sum_cons, TensorProduct.tmul_add]
    abel

/-- A reduction decreases the number of summands by exactly one (`main.tex:252-253`). -/
theorem IsReductionMultiset.card_eq {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsReductionMultiset K s₁ s₂) : s₁.card = s₂.card + 1 := by
  cases h <;> simp

/-- Every flip on multisets decomposes into a split followed by a reduction (`main.tex:253-266`). -/
theorem IsFlipMultiset.exists_split_red {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) (hpure : ∀ t ∈ s₁, IsPureTensor K t) :
    ∃ smid : Multiset (U ⊗[K] V ⊗[K] W),
      (∀ t ∈ smid, IsPureTensor K t) ∧
      IsReductionMultiset K smid s₁ ∧ IsReductionMultiset K smid s₂ := by
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    have hrest_pure : ∀ t ∈ rest, IsPureTensor K t := fun t ht ↦
      hpure t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))
    let smid : Multiset (U ⊗[K] V ⊗[K] W) :=
      (u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁) ::ₘ
        (u ⊗ₜ[K] (lam • v₂) ⊗ₜ[K] w₁) ::ₘ
        (u ⊗ₜ[K] v₂ ⊗ₜ[K] w₂) ::ₘ rest
    have hsplit : IsReductionMultiset K smid
        ((u ⊗ₜ[K] v₁ ⊗ₜ[K] w₁) ::ₘ (u ⊗ₜ[K] v₂ ⊗ₜ[K] w₂) ::ₘ rest) := by
      have hr := IsReductionMultiset.mode2 (K := K) ((u ⊗ₜ[K] v₂ ⊗ₜ[K] w₂) ::ₘ rest)
        u (v₁ - lam • v₂) (lam • v₂) w₁
      simpa [smid, sub_add_cancel] using hr
    have hred : IsReductionMultiset K smid
        ((u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁) ::ₘ
          (u ⊗ₜ[K] v₂ ⊗ₜ[K] (w₂ + lam • w₁)) ::ₘ rest) := by
      have hmid_eq : smid =
          (u ⊗ₜ[K] v₂ ⊗ₜ[K] w₂) ::ₘ
            (u ⊗ₜ[K] v₂ ⊗ₜ[K] (lam • w₁)) ::ₘ
            (u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁) ::ₘ rest := by
        have hsmul : u ⊗ₜ[K] (lam • v₂) ⊗ₜ[K] w₁ = u ⊗ₜ[K] v₂ ⊗ₜ[K] (lam • w₁) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
        dsimp [smid]
        rw [hsmul]
        rw [Multiset.cons_swap (u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁),
          Multiset.cons_swap (u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁),
          Multiset.cons_swap (u ⊗ₜ[K] v₂ ⊗ₜ[K] (lam • w₁))]
      rw [hmid_eq, Multiset.cons_swap (u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁)]
      exact IsReductionMultiset.mode3 ((u ⊗ₜ[K] (v₁ - lam • v₂) ⊗ₜ[K] w₁) ::ₘ rest)
        u v₂ w₂ (lam • w₁)
    refine ⟨smid, ?_, hsplit, hred⟩
    intro t ht
    simp only [smid, Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | htr
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact hrest_pure t htr
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    have hrest_pure : ∀ t ∈ rest, IsPureTensor K t := fun t ht ↦
      hpure t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))
    let smid : Multiset (U ⊗[K] V ⊗[K] W) :=
      ((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ
        ((lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ
        (u₂ ⊗ₜ[K] v ⊗ₜ[K] w₂) ::ₘ rest
    have hsplit : IsReductionMultiset K smid
        ((u₁ ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ (u₂ ⊗ₜ[K] v ⊗ₜ[K] w₂) ::ₘ rest) := by
      have hr := IsReductionMultiset.mode1 (K := K) ((u₂ ⊗ₜ[K] v ⊗ₜ[K] w₂) ::ₘ rest)
        (u₁ - lam • u₂) (lam • u₂) v w₁
      simpa [smid, sub_add_cancel] using hr
    have hred : IsReductionMultiset K smid
        (((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ
          (u₂ ⊗ₜ[K] v ⊗ₜ[K] (w₂ + lam • w₁)) ::ₘ rest) := by
      have hmid_eq : smid =
          (u₂ ⊗ₜ[K] v ⊗ₜ[K] w₂) ::ₘ
            (u₂ ⊗ₜ[K] v ⊗ₜ[K] (lam • w₁)) ::ₘ
            ((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ rest := by
        have hsmul : (lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁ = u₂ ⊗ₜ[K] v ⊗ₜ[K] (lam • w₁) := by
          rw [← TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        dsimp [smid]
        rw [hsmul]
        rw [Multiset.cons_swap ((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁),
          Multiset.cons_swap ((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁),
          Multiset.cons_swap (u₂ ⊗ₜ[K] v ⊗ₜ[K] (lam • w₁))]
      rw [hmid_eq, Multiset.cons_swap ((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁)]
      exact IsReductionMultiset.mode3 (((u₁ - lam • u₂) ⊗ₜ[K] v ⊗ₜ[K] w₁) ::ₘ rest)
        u₂ v w₂ (lam • w₁)
    refine ⟨smid, ?_, hsplit, hred⟩
    intro t ht
    simp only [smid, Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | htr
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact hrest_pure t htr
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    have hrest_pure : ∀ t ∈ rest, IsPureTensor K t := fun t ht ↦
      hpure t (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem ht))
    let smid : Multiset (U ⊗[K] V ⊗[K] W) :=
      ((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ
        ((lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ
        (u₂ ⊗ₜ[K] v₂ ⊗ₜ[K] w) ::ₘ rest
    have hsplit : IsReductionMultiset K smid
        ((u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ (u₂ ⊗ₜ[K] v₂ ⊗ₜ[K] w) ::ₘ rest) := by
      have hr := IsReductionMultiset.mode1 (K := K) ((u₂ ⊗ₜ[K] v₂ ⊗ₜ[K] w) ::ₘ rest)
        (u₁ - lam • u₂) (lam • u₂) v₁ w
      simpa [smid, sub_add_cancel] using hr
    have hred : IsReductionMultiset K smid
        (((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ
          (u₂ ⊗ₜ[K] (v₂ + lam • v₁) ⊗ₜ[K] w) ::ₘ rest) := by
      have hmid_eq : smid =
          (u₂ ⊗ₜ[K] v₂ ⊗ₜ[K] w) ::ₘ
            (u₂ ⊗ₜ[K] (lam • v₁) ⊗ₜ[K] w) ::ₘ
            ((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ rest := by
        have hsmul : (lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w = u₂ ⊗ₜ[K] (lam • v₁) ⊗ₜ[K] w := by
          rw [TensorProduct.smul_tmul]
        dsimp [smid]
        rw [hsmul]
        rw [Multiset.cons_swap ((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w),
          Multiset.cons_swap ((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w),
          Multiset.cons_swap (u₂ ⊗ₜ[K] (lam • v₁) ⊗ₜ[K] w)]
      rw [hmid_eq, Multiset.cons_swap ((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w)]
      exact IsReductionMultiset.mode2 (((u₁ - lam • u₂) ⊗ₜ[K] v₁ ⊗ₜ[K] w) ::ₘ rest)
        u₂ v₂ (lam • v₁) w
    refine ⟨smid, ?_, hsplit, hred⟩
    intro t ht
    simp only [smid, Multiset.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | htr
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact isPureTensor_tmul K _ _ _
    · exact hrest_pure t htr

/-- Every flip decomposes into a split followed by a reduction (`main.tex:253-266`). -/
theorem IsFlip.exists_split_red {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T}
    (h : IsFlip K R₁ R₂) : ∃ Rmid : TensorRep K T, IsSplit K R₁ Rmid ∧ IsReduction K Rmid R₂ := by
  obtain ⟨smid, hpure, hsplit, hred⟩ := IsFlipMultiset.exists_split_red K h R₁.all_pure
  exact ⟨⟨smid, hpure, (IsReductionMultiset.sum_eq K hsplit).trans R₁.sum_eq⟩, hsplit, hred⟩

/-- A directed path in the flip graph of `T` from `R₁` to `R₂` consisting of exactly `f` flips
and `r` reductions (`main.tex:271-274`). -/
inductive FlipPath {T : U ⊗[K] V ⊗[K] W} :
    TensorRep K T → TensorRep K T → ℕ → ℕ → Prop
  | refl (R : TensorRep K T) : FlipPath R R 0 0
  | flip {R₁ R₂ R₃ : TensorRep K T} {f r : ℕ} :
      IsFlip K R₁ R₂ → FlipPath R₂ R₃ f r → FlipPath R₁ R₃ (f + 1) r
  | red {R₁ R₂ R₃ : TensorRep K T} {f r : ℕ} :
      IsReduction K R₁ R₂ → FlipPath R₂ R₃ f r → FlipPath R₁ R₃ f (r + 1)

/-- Single-flip path constructor. -/
theorem FlipPath.single_flip {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T}
    (h : IsFlip K R₁ R₂) : FlipPath K R₁ R₂ 1 0 :=
  FlipPath.flip h (FlipPath.refl R₂)

/-- Single-reduction path constructor. -/
theorem FlipPath.single_red {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T}
    (h : IsReduction K R₁ R₂) : FlipPath K R₁ R₂ 0 1 :=
  FlipPath.red h (FlipPath.refl R₂)

/-- Concatenation of two flip-graph paths adds their flip and reduction counts. -/
theorem FlipPath.trans {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ R₃ : TensorRep K T} {f₁ r₁ f₂ r₂ : ℕ}
    (p : FlipPath K R₁ R₂ f₁ r₁) (q : FlipPath K R₂ R₃ f₂ r₂) :
    FlipPath K R₁ R₃ (f₁ + f₂) (r₁ + r₂) := by
  induction p with
  | refl _ => simpa using q
  | flip h _ ih =>
    have h' := FlipPath.flip h (ih q)
    rwa [Nat.add_right_comm]
  | red h _ ih =>
    have h' := FlipPath.red h (ih q)
    rwa [Nat.add_right_comm]

/-- A flip-graph path with `r` reductions decreases the number of summands by exactly `r`. -/
theorem FlipPath.card_eq {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} {f r : ℕ}
    (p : FlipPath K R₁ R₂ f r) : R₁.terms.card = R₂.terms.card + r := by
  induction p with
  | refl _ => simp
  | flip h _ ih => rw [IsFlipMultiset.card_eq K h, ih]
  | red h _ ih => rw [IsReductionMultiset.card_eq K h, ih]; omega

/-- Discrete intermediate value property along a flip-graph path: if `R₁` reaches `R₂` via
flips and reductions, then for every `k` between `R₂.terms.card` and `R₁.terms.card`, some
prefix of the path ends at a representation with exactly `k` summands. -/
theorem FlipPath.exists_intermediate_card {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T}
    {f r k : ℕ} (p : FlipPath K R₁ R₂ f r) (hk₁ : R₂.terms.card ≤ k) (hk₂ : k ≤ R₁.terms.card) :
    ∃ (R' : TensorRep K T) (f' r' : ℕ), FlipPath K R₁ R' f' r' ∧ R'.terms.card = k := by
  induction p with
  | refl R =>
    have hk : R.terms.card = k := le_antisymm hk₁ hk₂
    exact ⟨R, 0, 0, FlipPath.refl R, hk⟩
  | flip h _ ih =>
    have hc := IsFlipMultiset.card_eq K h
    obtain ⟨R', f', r', hp, hcard⟩ := ih hk₁ (hc ▸ hk₂)
    exact ⟨R', f' + 1, r', FlipPath.flip h hp, hcard⟩
  | @red R₁ R₂ R₃ f r h _ ih =>
    have hc := IsReductionMultiset.card_eq K h
    by_cases heq : k = R₁.terms.card
    · exact ⟨R₁, 0, 0, FlipPath.refl R₁, heq.symm⟩
    · have hk₂' : k ≤ R₂.terms.card := by omega
      obtain ⟨R', f', r', hp, hcard⟩ := ih hk₁ hk₂'
      exact ⟨R', f', r' + 1, FlipPath.red h hp, hcard⟩

/-- A flip-only path is reversible. -/
theorem FlipPath.symm_of_zero_red {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} {f : ℕ}
    (p : FlipPath K R₁ R₂ f 0) : FlipPath K R₂ R₁ f 0 := by
  generalize hr : (0 : ℕ) = r at p
  induction p with
  | refl R => exact FlipPath.refl R
  | flip h _ ih =>
    have hq := ih hr
    have h1 := FlipPath.single_flip K (IsFlip.symm K h)
    exact hq.trans K h1
  | red _ _ _ => omega

/-- Adding a fixed context multiset preserves a flip step. -/
theorem IsFlipMultiset.add_right {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) (ctx : Multiset (U ⊗[K] V ⊗[K] W)) :
    IsFlipMultiset K (s₁ + ctx) (s₂ + ctx) := by
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    simpa [Multiset.cons_add] using
      IsFlipMultiset.mode1 (K := K) (rest + ctx) u v₁ v₂ w₁ w₂ lam
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    simpa [Multiset.cons_add] using
      IsFlipMultiset.mode2 (K := K) (rest + ctx) u₁ u₂ v w₁ w₂ lam
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    simpa [Multiset.cons_add] using
      IsFlipMultiset.mode3 (K := K) (rest + ctx) u₁ u₂ v₁ v₂ w lam

/-- Adding a fixed context multiset preserves a reduction step. -/
theorem IsReductionMultiset.add_right {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsReductionMultiset K s₁ s₂) (ctx : Multiset (U ⊗[K] V ⊗[K] W)) :
    IsReductionMultiset K (s₁ + ctx) (s₂ + ctx) := by
  cases h with
  | mode1 rest u₁ u₂ v w =>
    simpa [Multiset.cons_add] using IsReductionMultiset.mode1 (K := K) (rest + ctx) u₁ u₂ v w
  | mode2 rest u v₁ v₂ w =>
    simpa [Multiset.cons_add] using IsReductionMultiset.mode2 (K := K) (rest + ctx) u v₁ v₂ w
  | mode3 rest u v w₁ w₂ =>
    simpa [Multiset.cons_add] using IsReductionMultiset.mode3 (K := K) (rest + ctx) u v w₁ w₂

/-- Transport a flip-graph path along a tensor equality. -/
theorem FlipPath.cast {T₁ T₂ : U ⊗[K] V ⊗[K] W} (h : T₁ = T₂) {R₁ R₂ : TensorRep K T₁}
    {f r : ℕ} (p : FlipPath K R₁ R₂ f r) :
    FlipPath K (R₁.cast K h) (R₂.cast K h) f r := by
  subst h
  exact p

/-- Adding a fixed context representation on the right preserves flip-graph paths. -/
theorem FlipPath.add_right {T₁ T₂ : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T₁} {f r : ℕ}
    (p : FlipPath K R₁ R₂ f r) (S : TensorRep K T₂) :
    FlipPath K (R₁.add K S) (R₂.add K S) f r := by
  induction p with
  | refl R => exact FlipPath.refl (R.add K S)
  | flip h _ ih =>
    exact FlipPath.flip (by simpa [IsFlip] using IsFlipMultiset.add_right K h S.terms) ih
  | red h _ ih =>
    exact FlipPath.red (by simpa [IsReduction] using IsReductionMultiset.add_right K h S.terms) ih

/-- Adding a fixed context representation on the left preserves flip-graph paths. -/
theorem FlipPath.add_left {T₁ T₂ : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T₂} {f r : ℕ}
    (S : TensorRep K T₁) (p : FlipPath K R₁ R₂ f r) :
    FlipPath K (S.add K R₁) (S.add K R₂) f r := by
  have h1 : S.add K R₁ = (R₁.add K S).cast K (add_comm T₂ T₁) := by
    ext; simp [add_comm]
  have h2 : S.add K R₂ = (R₂.add K S).cast K (add_comm T₂ T₁) := by
    ext; simp [add_comm]
  rw [h1, h2]
  exact (p.add_right K S).cast K (add_comm T₂ T₁)

end FlipGraph

/-! ### 3. Functoriality (Semilinear Pushforward & Symmetry) -/

section Functoriality

variable {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂] {σ : K₁ →+* K₂}
variable {U₁ V₁ W₁ U₂ V₂ W₂ : Type*}
variable [AddCommGroup U₁] [AddCommGroup V₁] [AddCommGroup W₁]
variable [AddCommGroup U₂] [AddCommGroup V₂] [AddCommGroup W₂]
variable [Module K₁ U₁] [Module K₁ V₁] [Module K₁ W₁]
variable [Module K₂ U₂] [Module K₂ V₂] [Module K₂ W₂]

/-- Triple semilinear tensor product map induced by `φ`, `ψ`, `χ` over `σ : K₁ →+* K₂`. -/
noncomputable def tripleMap (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂) (χ : W₁ →ₛₗ[σ] W₂) :
    (U₁ ⊗[K₁] V₁ ⊗[K₁] W₁) →ₛₗ[σ] (U₂ ⊗[K₂] V₂ ⊗[K₂] W₂) :=
  TensorProduct.map (TensorProduct.map φ ψ) χ

@[simp]
theorem tripleMap_tmul (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂) (χ : W₁ →ₛₗ[σ] W₂)
    (u : U₁) (v : V₁) (w : W₁) :
    tripleMap φ ψ χ (u ⊗ₜ[K₁] v ⊗ₜ[K₁] w) = φ u ⊗ₜ[K₂] ψ v ⊗ₜ[K₂] χ w := by
  rfl

/-- Pushforward of a `TensorRep` along three `σ`-semilinear maps. -/
noncomputable def TensorRep.mapSemilinear (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂)
    (χ : W₁ →ₛₗ[σ] W₂) {T : U₁ ⊗[K₁] V₁ ⊗[K₁] W₁} (R : TensorRep K₁ T) :
    TensorRep K₂ (tripleMap φ ψ χ T) where
  terms := R.terms.map (tripleMap φ ψ χ)
  all_pure t ht := by
    rcases Multiset.mem_map.mp ht with ⟨s, hs, rfl⟩
    rcases R.all_pure s hs with ⟨u, v, w, rfl⟩
    exact ⟨φ u, ψ v, χ w, rfl⟩
  sum_eq := by
    rw [← map_multiset_sum, R.sum_eq]

@[simp]
theorem TensorRep.mapSemilinear_terms (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂)
    (χ : W₁ →ₛₗ[σ] W₂) {T : U₁ ⊗[K₁] V₁ ⊗[K₁] W₁} (R : TensorRep K₁ T) :
    (R.mapSemilinear φ ψ χ).terms = R.terms.map (tripleMap φ ψ χ) := by
  rfl

theorem TensorRep.card_mapSemilinear (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂)
    (χ : W₁ →ₛₗ[σ] W₂) {T : U₁ ⊗[K₁] V₁ ⊗[K₁] W₁} (R : TensorRep K₁ T) :
    (R.mapSemilinear φ ψ χ).terms.card = R.terms.card := by
  simp [TensorRep.mapSemilinear_terms]

/-- Pushforward of a multiset flip along three `σ`-semilinear maps. -/
theorem IsFlipMultiset.mapSemilinear (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂) (χ : W₁ →ₛₗ[σ] W₂)
    {s₁ s₂ : Multiset (U₁ ⊗[K₁] V₁ ⊗[K₁] W₁)} (h : IsFlipMultiset K₁ s₁ s₂) :
    IsFlipMultiset K₂ (s₁.map (tripleMap φ ψ χ)) (s₂.map (tripleMap φ ψ χ)) := by
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    simpa only [Multiset.map_cons, tripleMap_tmul, map_sub, map_add, map_smulₛₗ] using
      IsFlipMultiset.mode1 (K := K₂) (rest.map (tripleMap φ ψ χ))
        (φ u) (ψ v₁) (ψ v₂) (χ w₁) (χ w₂) (σ lam)
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    simpa only [Multiset.map_cons, tripleMap_tmul, map_sub, map_add, map_smulₛₗ] using
      IsFlipMultiset.mode2 (K := K₂) (rest.map (tripleMap φ ψ χ))
        (φ u₁) (φ u₂) (ψ v) (χ w₁) (χ w₂) (σ lam)
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    simpa only [Multiset.map_cons, tripleMap_tmul, map_sub, map_add, map_smulₛₗ] using
      IsFlipMultiset.mode3 (K := K₂) (rest.map (tripleMap φ ψ χ))
        (φ u₁) (φ u₂) (ψ v₁) (ψ v₂) (χ w) (σ lam)

/-- Pushforward of a multiset reduction along three `σ`-semilinear maps. -/
theorem IsReductionMultiset.mapSemilinear (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂)
    (χ : W₁ →ₛₗ[σ] W₂) {s₁ s₂ : Multiset (U₁ ⊗[K₁] V₁ ⊗[K₁] W₁)}
    (h : IsReductionMultiset K₁ s₁ s₂) :
    IsReductionMultiset K₂ (s₁.map (tripleMap φ ψ χ)) (s₂.map (tripleMap φ ψ χ)) := by
  cases h with
  | mode1 rest u₁ u₂ v w =>
    simpa only [Multiset.map_cons, tripleMap_tmul, map_add] using
      IsReductionMultiset.mode1 (K := K₂) (rest.map (tripleMap φ ψ χ))
        (φ u₁) (φ u₂) (ψ v) (χ w)
  | mode2 rest u v₁ v₂ w =>
    simpa only [Multiset.map_cons, tripleMap_tmul, map_add] using
      IsReductionMultiset.mode2 (K := K₂) (rest.map (tripleMap φ ψ χ))
        (φ u) (ψ v₁) (ψ v₂) (χ w)
  | mode3 rest u v w₁ w₂ =>
    simpa only [Multiset.map_cons, tripleMap_tmul, map_add] using
      IsReductionMultiset.mode3 (K := K₂) (rest.map (tripleMap φ ψ χ))
        (φ u) (ψ v) (χ w₁) (χ w₂)

/-- Pushforward of a flip-graph path along three `σ`-semilinear maps (covers both `K`-linear
maps and field/ring base change along `σ : K₁ →+* K₂`). -/
theorem FlipPath.mapSemilinear (φ : U₁ →ₛₗ[σ] U₂) (ψ : V₁ →ₛₗ[σ] V₂) (χ : W₁ →ₛₗ[σ] W₂)
    {T : U₁ ⊗[K₁] V₁ ⊗[K₁] W₁} {R₁ R₂ : TensorRep K₁ T} {f r : ℕ}
    (p : FlipPath K₁ R₁ R₂ f r) :
    FlipPath K₂ (R₁.mapSemilinear φ ψ χ) (R₂.mapSemilinear φ ψ χ) f r := by
  induction p with
  | refl R => exact FlipPath.refl _
  | flip h _ ih =>
    exact FlipPath.flip (by simpa [IsFlip] using IsFlipMultiset.mapSemilinear φ ψ χ h) ih
  | red h _ ih =>
    exact FlipPath.red (by simpa [IsReduction] using IsReductionMultiset.mapSemilinear φ ψ χ h) ih

end Functoriality

section SwapUV

variable (K : Type*) {U V W : Type*}
variable [CommRing K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module K U] [Module K V] [Module K W]

/-- Linear equivalence swapping the first two tensor factors of `U ⊗[K] V ⊗[K] W`. -/
noncomputable def swapUVEquiv :
    (U ⊗[K] V ⊗[K] W) ≃ₗ[K] (V ⊗[K] U ⊗[K] W) :=
  TensorProduct.congr (TensorProduct.comm K U V) (LinearEquiv.refl K W)

@[simp]
theorem swapUVEquiv_tmul (u : U) (v : V) (w : W) :
    swapUVEquiv K (u ⊗ₜ[K] v ⊗ₜ[K] w) = v ⊗ₜ[K] u ⊗ₜ[K] w := by
  rfl

/-- Swap the first two tensor factors of a `TensorRep`. -/
noncomputable def TensorRep.swapUV {T : U ⊗[K] V ⊗[K] W} (R : TensorRep K T) :
    TensorRep K (swapUVEquiv K T) where
  terms := R.terms.map (swapUVEquiv K)
  all_pure t ht := by
    rcases Multiset.mem_map.mp ht with ⟨s, hs, rfl⟩
    rcases R.all_pure s hs with ⟨u, v, w, rfl⟩
    exact ⟨v, u, w, rfl⟩
  sum_eq := by rw [← map_multiset_sum, R.sum_eq]

@[simp]
theorem TensorRep.swapUV_terms {T : U ⊗[K] V ⊗[K] W} (R : TensorRep K T) :
    (R.swapUV K).terms = R.terms.map (swapUVEquiv K) := by
  rfl

theorem TensorRep.card_swapUV {T : U ⊗[K] V ⊗[K] W} (R : TensorRep K T) :
    (R.swapUV K).terms.card = R.terms.card := by
  simp [TensorRep.swapUV_terms]

/-- Swapping the first two tensor factors preserves multiset flips. -/
theorem IsFlipMultiset.swapUV {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsFlipMultiset K s₁ s₂) :
    IsFlipMultiset K (s₁.map (swapUVEquiv K)) (s₂.map (swapUVEquiv K)) := by
  cases h with
  | mode1 rest u v₁ v₂ w₁ w₂ lam =>
    simpa only [Multiset.map_cons, swapUVEquiv_tmul] using
      IsFlipMultiset.mode2 (K := K) (rest.map (swapUVEquiv K)) v₁ v₂ u w₁ w₂ lam
  | mode2 rest u₁ u₂ v w₁ w₂ lam =>
    simpa only [Multiset.map_cons, swapUVEquiv_tmul] using
      IsFlipMultiset.mode1 (K := K) (rest.map (swapUVEquiv K)) v u₁ u₂ w₁ w₂ lam
  | mode3 rest u₁ u₂ v₁ v₂ w lam =>
    simp only [Multiset.map_cons, swapUVEquiv_tmul]
    rw [Multiset.cons_swap (v₁ ⊗ₜ[K] u₁ ⊗ₜ[K] w),
      Multiset.cons_swap (v₁ ⊗ₜ[K] (u₁ - lam • u₂) ⊗ₜ[K] w)]
    have h3 := IsFlipMultiset.mode3 (K := K) (rest.map (swapUVEquiv K))
      v₂ v₁ u₂ u₁ w (-lam)
    simpa [sub_neg_eq_add, neg_smul, sub_eq_add_neg, add_comm] using h3

/-- Swapping the first two tensor factors preserves multiset reductions. -/
theorem IsReductionMultiset.swapUV {s₁ s₂ : Multiset (U ⊗[K] V ⊗[K] W)}
    (h : IsReductionMultiset K s₁ s₂) :
    IsReductionMultiset K (s₁.map (swapUVEquiv K)) (s₂.map (swapUVEquiv K)) := by
  cases h with
  | mode1 rest u₁ u₂ v w =>
    simpa only [Multiset.map_cons, swapUVEquiv_tmul] using
      IsReductionMultiset.mode2 (K := K) (rest.map (swapUVEquiv K)) v u₁ u₂ w
  | mode2 rest u v₁ v₂ w =>
    simpa only [Multiset.map_cons, swapUVEquiv_tmul] using
      IsReductionMultiset.mode1 (K := K) (rest.map (swapUVEquiv K)) v₁ v₂ u w
  | mode3 rest u v w₁ w₂ =>
    simpa only [Multiset.map_cons, swapUVEquiv_tmul] using
      IsReductionMultiset.mode3 (K := K) (rest.map (swapUVEquiv K)) v u w₁ w₂

/-- Swapping the first two tensor factors preserves flip-graph paths and flip/reduction counts. -/
theorem FlipPath.swapUV {T : U ⊗[K] V ⊗[K] W} {R₁ R₂ : TensorRep K T} {f r : ℕ}
    (p : FlipPath K R₁ R₂ f r) :
    FlipPath K (R₁.swapUV K) (R₂.swapUV K) f r := by
  induction p with
  | refl R => exact FlipPath.refl _
  | flip h _ ih => exact FlipPath.flip (by simpa [IsFlip] using IsFlipMultiset.swapUV K h) ih
  | red h _ ih =>
    exact FlipPath.red (by simpa [IsReduction] using IsReductionMultiset.swapUV K h) ih

/-- Swapping twice returns the original 3-tensor. -/
theorem swapUVEquiv_swapUVEquiv (T : U ⊗[K] V ⊗[K] W) :
    swapUVEquiv K (swapUVEquiv K T) = T := by
  refine TensorProduct.inductionOn (motive := fun T ↦ swapUVEquiv K (swapUVEquiv K T) = T) T ?_ ?_
  · intro uv w
    refine TensorProduct.inductionOn
      (motive := fun uv ↦ swapUVEquiv K (swapUVEquiv K (uv ⊗ₜ[K] w)) = uv ⊗ₜ[K] w) uv ?_ ?_
    · intro u v; simp
    · intro x y hx hy
      simp [TensorProduct.add_tmul, hx, hy]
  · intro x y hx hy
    simp [hx, hy]

/-- Swapping the first two tensor factors preserves tensor rank. -/
theorem tensorRank_swapUV (T : U ⊗[K] V ⊗[K] W) :
    tensorRank K (swapUVEquiv K T) = tensorRank K T := by
  apply le_antisymm
  · obtain ⟨R, hR⟩ := exists_tensorRep_card_eq_tensorRank K T
    calc tensorRank K (swapUVEquiv K T)
      _ ≤ (R.swapUV K).terms.card := tensorRank_le_card K _
      _ = R.terms.card := TensorRep.card_swapUV K R
      _ = tensorRank K T := hR
  · obtain ⟨R, hR⟩ := exists_tensorRep_card_eq_tensorRank K (swapUVEquiv K T)
    calc tensorRank K T
      _ ≤ ((R.swapUV K).cast K (swapUVEquiv_swapUVEquiv K T)).terms.card := tensorRank_le_card K _
      _ = R.terms.card := by simp
      _ = tensorRank K (swapUVEquiv K T) := hR

end SwapUV

/-! ### 4. Polynomial Multiplication Tensor, Lagrange Basis, and Lemma A -/

section PolyMul

variable (K : Type*) [Field K]

/-- The space `K[x]_{≤ d}` of polynomials of degree at most `d : ℕ`. -/
abbrev PolySpace (d : ℕ) : Type _ :=
  Polynomial.degreeLE K (d : WithBot ℕ)

/-- The ambient 3-tensor space `K[x]_{≤ n} ⊗_K K[x]_{≤ m} ⊗_K K[x]_{≤ n + m}` for multiplying
polynomials of degrees at most `n` and `m` (`main.tex:149, 317`). -/
abbrev PolyMulSpace (n m : ℕ) : Type _ :=
  PolySpace K n ⊗[K] PolySpace K m ⊗[K] PolySpace K (n + m)

/-- The standard monomial basis `{1, X, …, X^d}` of `PolySpace K d`, indexed by `Fin (d + 1)`. -/
noncomputable def monomialBasis (d : ℕ) :
    Module.Basis (Fin (d + 1)) K (PolySpace K d) :=
  Module.Basis.ofRepr
    (((LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE.symm).trans
      (Polynomial.degreeLTEquiv K (d + 1))).trans
      (Finsupp.linearEquivFunOnFinite K K (Fin (d + 1))).symm)

@[simp]
theorem monomialBasis_repr_apply {d : ℕ} (p : PolySpace K d) (i : Fin (d + 1)) :
    (monomialBasis K d).repr p i = (p : K[X]).coeff i := by
  rfl

/-- The `i`-th monomial basis vector `x^i ∈ K[x]_{≤ d}`. -/
noncomputable def mono (d : ℕ) (i : Fin (d + 1)) : PolySpace K d :=
  monomialBasis K d i

/-- Semantic identity relating `mono` to `monomialBasis`. -/
theorem mono_eq_basis (d : ℕ) (i : Fin (d + 1)) :
    mono K d i = monomialBasis K d i := by
  rfl

@[simp]
theorem coe_mono (d : ℕ) (i : Fin (d + 1)) :
    ((mono K d i : PolySpace K d) : K[X]) = X ^ (i : ℕ) := by
  classical
  ext k
  by_cases hk : k < d + 1
  · let ik : Fin (d + 1) := ⟨k, hk⟩
    have hrepr := monomialBasis_repr_apply K (mono K d i) ik
    change (monomialBasis K d).repr (monomialBasis K d i) ik = _ at hrepr
    rw [Module.Basis.repr_self, Finsupp.single_apply] at hrepr
    change ((mono K d i : PolySpace K d) : K[X]).coeff ik = _
    rw [← hrepr, Polynomial.coeff_X_pow]
    simp [ik, Fin.ext_iff, eq_comm]
  · have hdeg := Polynomial.mem_degreeLE.mp (mono K d i).2
    have hlt : (d : WithBot ℕ) < (k : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
    have hcoeff0 : ((mono K d i : PolySpace K d) : K[X]).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg hlt)
    have hne : k ≠ (i : ℕ) := by omega
    rw [hcoeff0, Polynomial.coeff_X_pow]
    simp [hne]

/-- Helper index embedding `i + j` into `Fin (n + m + 1)`. -/
def addFin {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) : Fin (n + m + 1) :=
  ⟨i.val + j.val, by omega⟩

@[simp]
theorem addFin_val {n m : ℕ} (i : Fin (n + 1)) (j : Fin (m + 1)) :
    (addFin i j).val = i.val + j.val := by
  rfl

/-- **Definition 1** (`main.tex:313-321`): the polynomial multiplication tensor for degrees `n`
and `m` over `K`, `∑_{i=0}^n ∑_{j=0}^m a_i ⊗ b_j ⊗ c_{i+j}`. -/
noncomputable def polyMulTensor (n m : ℕ) : PolyMulSpace K n m :=
  ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
    mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K] mono K (n + m) (addFin i j)

/-- Expansion of `polyMulTensor` as a double sum over monomial basis tensors. -/
theorem polyMulTensor_eq_sum (n m : ℕ) :
    polyMulTensor K n m =
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K] mono K (n + m) (addFin i j) := by
  rfl

/-- The multiset of summands of the standard representation of `polyMulTensor K n m`. -/
noncomputable def stdPolyMulTerms (n m : ℕ) : Multiset (PolyMulSpace K n m) :=
  (Finset.univ (α := Fin (n + 1) × Fin (m + 1))).val.map fun p ↦
    mono K n p.1 ⊗ₜ[K] mono K m p.2 ⊗ₜ[K] mono K (n + m) (addFin p.1 p.2)

/-- Explicit multiset formula for `stdPolyMulTerms`. -/
theorem stdPolyMulTerms_eq (n m : ℕ) :
    stdPolyMulTerms K n m =
      (Finset.univ (α := Fin (n + 1) × Fin (m + 1))).val.map fun p ↦
        mono K n p.1 ⊗ₜ[K] mono K m p.2 ⊗ₜ[K] mono K (n + m) (addFin p.1 p.2) := by
  rfl

/-- **Definition 1** (`main.tex:313-321`): the standard representation of the polynomial
multiplication tensor, of length `(n + 1)(m + 1)`. -/
noncomputable def stdPolyMulRep (n m : ℕ) : TensorRep K (polyMulTensor K n m) where
  terms := stdPolyMulTerms K n m
  all_pure t ht := by
    rcases Multiset.mem_map.mp ht with ⟨p, _, rfl⟩
    exact isPureTensor_tmul K _ _ _
  sum_eq := by
    dsimp only [stdPolyMulTerms, polyMulTensor]
    change ∑ p : Fin (n + 1) × Fin (m + 1),
      mono K n p.1 ⊗ₜ[K] mono K m p.2 ⊗ₜ[K] mono K (n + m) (addFin p.1 p.2) = _
    exact Fintype.sum_prod_type _

@[simp]
theorem stdPolyMulRep_terms (n m : ℕ) :
    (stdPolyMulRep K n m).terms = stdPolyMulTerms K n m := by
  rfl

theorem card_stdPolyMulRep (n m : ℕ) :
    (stdPolyMulRep K n m).terms.card = (n + 1) * (m + 1) := by
  simp [stdPolyMulRep, stdPolyMulTerms]

/-- Polynomial degree-bounded base change along a ring homomorphism `σ : F →+* K`. -/
noncomputable def mapDegreeLE {F : Type*} [Field F] (σ : F →+* K) (d : ℕ) :
    PolySpace F d →ₛₗ[σ] PolySpace K d where
  toFun p := ⟨p.1.map σ, Polynomial.mem_degreeLE.mpr
    ((Polynomial.degree_map_le).trans (Polynomial.mem_degreeLE.mp p.2))⟩
  map_add' p q := by ext; simp [Polynomial.map_add]
  map_smul' r p := by
    ext
    simp [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C]

@[simp]
theorem mapDegreeLE_mono {F : Type*} [Field F] (σ : F →+* K) (d : ℕ) (i : Fin (d + 1)) :
    mapDegreeLE K σ d (mono F d i) = mono K d i := by
  apply Subtype.ext
  change ((mono F d i : F[X]).map σ) = (mono K d i : K[X])
  simp [coe_mono]

/-- Base change along `σ : F →+* K` sends `polyMulTensor F n m` to `polyMulTensor K n m`. -/
theorem tripleMap_polyMulTensor {F : Type*} [Field F] (σ : F →+* K) (n m : ℕ) :
    tripleMap (mapDegreeLE K σ n) (mapDegreeLE K σ m) (mapDegreeLE K σ (n + m))
      (polyMulTensor F n m) = polyMulTensor K n m := by
  unfold polyMulTensor
  simp only [map_sum, tripleMap_tmul, mapDegreeLE_mono]

/-- Base change along `σ : F →+* K` sends `stdPolyMulRep F n m` to `stdPolyMulRep K n m`. -/
theorem mapSemilinear_stdPolyMulRep {F : Type*} [Field F] (σ : F →+* K) (n m : ℕ) :
    ((stdPolyMulRep F n m).mapSemilinear
      (mapDegreeLE K σ n) (mapDegreeLE K σ m) (mapDegreeLE K σ (n + m))).cast K
      (tripleMap_polyMulTensor K σ n m) = stdPolyMulRep K n m := by
  ext
  simp only [TensorRep.cast_terms, TensorRep.mapSemilinear_terms, stdPolyMulRep, stdPolyMulTerms,
    Multiset.map_map, Function.comp_def, tripleMap_tmul, mapDegreeLE_mono]

/-- Pushing forward a flip-graph path from `stdPolyMulRep F n m` along `σ : F →+* K`. -/
theorem FlipPath.baseChange_polyMul {F : Type*} [Field F] (σ : F →+* K) {n m f r : ℕ}
    {R : TensorRep F (polyMulTensor F n m)} (p : FlipPath F (stdPolyMulRep F n m) R f r) :
    ∃ R' : TensorRep K (polyMulTensor K n m),
      FlipPath K (stdPolyMulRep K n m) R' f r ∧ R'.terms.card = R.terms.card := by
  let φ := mapDegreeLE K σ n
  let ψ := mapDegreeLE K σ m
  let χ := mapDegreeLE K σ (n + m)
  refine ⟨(R.mapSemilinear φ ψ χ).cast K (tripleMap_polyMulTensor K σ n m), ?_, ?_⟩
  · have hp := (p.mapSemilinear φ ψ χ).cast K (tripleMap_polyMulTensor K σ n m)
    rwa [mapSemilinear_stdPolyMulRep K σ n m] at hp
  · simp [TensorRep.cast_terms]

/-- The `k`-th Lagrange basis polynomial `c^{(k)} = ∏_{ℓ ≠ k} (X - x_ℓ) / (x_k - x_ℓ)` in
`K[x]_{≤ n + m}` (`eq:ck`, `main.tex:339-341`). -/
noncomputable def lagrangePoly (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) (k : Fin (n + m + 1)) : PolySpace K (n + m) :=
  ⟨Lagrange.basis Finset.univ x k, by
    rw [Polynomial.mem_degreeLE, Lagrange.degree_basis hx.injOn (Finset.mem_univ k)]
    simp⟩

@[simp]
theorem coe_lagrangePoly (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) (k : Fin (n + m + 1)) :
    ((lagrangePoly K n m x hx k : PolySpace K (n + m)) : K[X]) =
      Lagrange.basis Finset.univ x k := by
  rfl

/-- **Lemma A** (`\label{A}`, `main.tex:351-366`): for all `0 ≤ i ≤ n` and `0 ≤ j ≤ m`,
`∑_{k=0}^{n+m} x_k^{i+j} c^{(k)} = c_{i+j}`. -/
theorem lemma_A (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    ∑ k : Fin (n + m + 1), (x k) ^ (i.val + j.val) • lagrangePoly K n m x hx k =
      mono K (n + m) (addFin i j) := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [SetLike.val_smul, coe_lagrangePoly, coe_mono, addFin_val]
  have hdeg : (X ^ (i.val + j.val) : K[X]).degree <
      ((Finset.univ : Finset (Fin (n + m + 1))).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show i.val + j.val < n + m + 1 by omega)
  have hint := Lagrange.eq_interpolate (f := (X ^ (i.val + j.val) : K[X]))
    (s := Finset.univ) (v := x) hx.injOn hdeg
  rw [Lagrange.interpolate_apply] at hint
  conv_rhs => rw [hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.smul_eq_C_mul]

/-- The Lagrange polynomials `c^{(0)}, …, c^{(n+m)}` form a `K`-basis of `K[x]_{≤ n + m}`
(`main.tex:371-372`). -/
noncomputable def lagrangeBasis (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) : Module.Basis (Fin (n + m + 1)) K (PolySpace K (n + m)) :=
  Module.Basis.mk
    (v := lagrangePoly K n m x hx)
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have hcoe : (∑ l : Fin (n + m + 1), g l • (lagrangePoly K n m x hx l : K[X])) = 0 := by
        have h1 := congrArg Subtype.val hg
        simpa [Submodule.coe_sum, SetLike.val_smul] using h1
      have heval : (∑ l : Fin (n + m + 1), g l • (lagrangePoly K n m x hx l : K[X])).eval (x k) =
          0 := by
        rw [hcoe, Polynomial.eval_zero]
      rw [Polynomial.eval_finsetSum] at heval
      rw [Finset.sum_eq_single k] at heval
      · simp only [coe_lagrangePoly, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Lagrange.eval_basis_self hx.injOn (Finset.mem_univ k), mul_one]
            at heval
        exact heval
      · intro l _ hlk
        simp [Polynomial.smul_eq_C_mul, Lagrange.eval_basis_of_ne hlk (Finset.mem_univ k)]
      · intro hk; exact (hk (Finset.mem_univ k)).elim)
    (by
      intro p _
      have hdeg : (p : K[X]).degree <
          ((Finset.univ : Finset (Fin (n + m + 1))).card : WithBot ℕ) := by
        have hp := Polynomial.mem_degreeLE.mp p.2
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt hp (by exact_mod_cast Nat.lt_succ_self (n + m))
      have hint := Lagrange.eq_interpolate (f := (p : K[X])) (s := Finset.univ) (v := x)
        hx.injOn hdeg
      have hp_eq : p = ∑ k : Fin (n + m + 1),
          ((p : K[X]).eval (x k)) • lagrangePoly K n m x hx k := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        conv_lhs => rw [hint, Lagrange.interpolate_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [SetLike.val_smul, coe_lagrangePoly, Polynomial.smul_eq_C_mul]
      rw [hp_eq]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

@[simp]
theorem lagrangeBasis_apply (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) (k : Fin (n + m + 1)) :
    lagrangeBasis K n m x hx k = lagrangePoly K n m x hx k := by
  simp [lagrangeBasis]

/-- Evaluation of a polynomial basis sum `∑_{i=0}^d t^i a_i` in `K[x]_{≤ d}`. -/
noncomputable def evalVec (d : ℕ) (t : K) : PolySpace K d :=
  ∑ i : Fin (d + 1), t ^ (i : ℕ) • mono K d i

/-- Expansion of `evalVec` as a sum over monomials. -/
theorem evalVec_eq_sum (d : ℕ) (t : K) :
    evalVec K d t = ∑ i : Fin (d + 1), t ^ (i : ℕ) • mono K d i := by
  rfl

/-- At degree `0`, `evalVec K 0 t = a_0`. -/
@[simp]
theorem evalVec_zero_deg (t : K) : evalVec K 0 t = mono K 0 0 := by
  simp [evalVec]

/-- Difference of two `evalVec` sums cancels the constant `i = 0` term. -/
theorem evalVec_sub_evalVec (d : ℕ) (x y : K) :
    evalVec K d y - evalVec K d x =
      ∑ i : Fin d, (y ^ (i.val + 1) - x ^ (i.val + 1)) • mono K d i.succ := by
  rw [evalVec_eq_sum, evalVec_eq_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, sub_smul, Finset.sum_sub_distrib]
  abel

/-- Splitting the constant term off `evalVec K d t`. -/
theorem evalVec_eq_add_sum_succ (d : ℕ) (t : K) :
    evalVec K d t = mono K d 0 + ∑ i : Fin d, t ^ (i.val + 1) • mono K d i.succ := by
  rw [evalVec_eq_sum, Fin.sum_univ_succ]
  simp

/-- The Toom–Cook identity (`eq:toomcook`, `main.tex:343-348`): the Toom–Cook sum equals
`polyMulTensor K n m`. -/
theorem toomCook_sum_eq (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    ∑ k : Fin (n + m + 1),
      evalVec K n (x k) ⊗ₜ[K] evalVec K m (x k) ⊗ₜ[K] lagrangePoly K n m x hx k =
    polyMulTensor K n m := by
  have hterm : ∀ k : Fin (n + m + 1),
      evalVec K n (x k) ⊗ₜ[K] evalVec K m (x k) ⊗ₜ[K] lagrangePoly K n m x hx k =
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
          mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K]
            ((x k) ^ (i.val + j.val) • lagrangePoly K n m x hx k) := by
    intro k
    calc evalVec K n (x k) ⊗ₜ[K] evalVec K m (x k) ⊗ₜ[K] lagrangePoly K n m x hx k
      _ = (∑ i : Fin (n + 1),
            ((x k) ^ (i : ℕ) • mono K n i) ⊗ₜ[K] evalVec K m (x k)) ⊗ₜ[K]
            lagrangePoly K n m x hx k := by
          rw [evalVec, TensorProduct.sum_tmul]
      _ = ∑ i : Fin (n + 1),
            (((x k) ^ (i : ℕ) • mono K n i) ⊗ₜ[K] evalVec K m (x k)) ⊗ₜ[K]
              lagrangePoly K n m x hx k := TensorProduct.sum_tmul _ _ _
      _ = ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
            mono K n i ⊗ₜ[K] mono K m j ⊗ₜ[K]
              ((x k) ^ (i.val + j.val) • lagrangePoly K n m x hx k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [evalVec, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : ((x k) ^ (i : ℕ) • mono K n i) ⊗ₜ[K] ((x k) ^ (j : ℕ) • mono K m j) =
              ((x k) ^ (i.val + j.val)) • (mono K n i ⊗ₜ[K] mono K m j) := by
            rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← pow_add]
          rw [h1, TensorProduct.smul_tmul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← TensorProduct.tmul_sum, lemma_A K n m x hx i j]

/-- The multiset of summands of the Toom–Cook representation (`eq:toomcook`, `main.tex:343-348,
368-370`). -/
noncomputable def toomCookPolyMulTerms (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) : Multiset (PolyMulSpace K n m) :=
  (Finset.univ (α := Fin (n + m + 1))).val.map fun k ↦
    evalVec K n (x k) ⊗ₜ[K] evalVec K m (x k) ⊗ₜ[K] lagrangePoly K n m x hx k

/-- Explicit multiset formula for `toomCookPolyMulTerms`. -/
theorem toomCookPolyMulTerms_eq (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) :
    toomCookPolyMulTerms K n m x hx =
      (Finset.univ (α := Fin (n + m + 1))).val.map fun k ↦
        evalVec K n (x k) ⊗ₜ[K] evalVec K m (x k) ⊗ₜ[K] lagrangePoly K n m x hx k := by
  rfl

/-- The Toom–Cook representation of `polyMulTensor K n m` at distinct nodes `x_0, …, x_{n+m}`,
of length `n + m + 1` (`eq:toomcook`, `main.tex:343-348, 368-370`). -/
noncomputable def toomCookPolyMulRep (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) : TensorRep K (polyMulTensor K n m) where
  terms := toomCookPolyMulTerms K n m x hx
  all_pure t ht := by
    rcases Multiset.mem_map.mp ht with ⟨k, _, rfl⟩
    exact isPureTensor_tmul K _ _ _
  sum_eq := toomCook_sum_eq K n m x hx

@[simp]
theorem toomCookPolyMulRep_terms (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) :
    (toomCookPolyMulRep K n m x hx).terms = toomCookPolyMulTerms K n m x hx := by
  rfl

theorem card_toomCookPolyMulRep (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) :
    (toomCookPolyMulRep K n m x hx).terms.card = n + m + 1 := by
  simp [toomCookPolyMulRep, toomCookPolyMulTerms]

/-- Output-slice linear map: contracting the first two factors with `(f, g)` sends
`u ⊗ₜ v ⊗ₜ w` to `(f u * g v) • w`. -/
noncomputable def contractUV {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (f : U →ₗ[K] K) (g : V →ₗ[K] K) : (U ⊗[K] V ⊗[K] W) →ₗ[K] W :=
  let fg : (U ⊗[K] V) →ₗ[K] K := TensorProduct.lift ((LinearMap.mul K K).compl₂ g |>.comp f)
  TensorProduct.lift ((LinearMap.lsmul K W).comp fg)

@[simp]
theorem contractUV_tmul {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (f : U →ₗ[K] K) (g : V →ₗ[K] K) (u : U) (v : V) (w : W) :
    contractUV K f g (u ⊗ₜ[K] v ⊗ₜ[K] w) = (f u * g v) • w := by
  simp [contractUV]

/-- For every field `K` and degrees `n, m`, the tensor rank of `polyMulTensor K n m` is at least
`n + m + 1` (`main.tex:371-373`). -/
theorem le_tensorRank_polyMulTensor (n m : ℕ) :
    n + m + 1 ≤ tensorRank K (polyMulTensor K n m) := by
  rw [le_tensorRank_iff]
  intro R
  classical
  let wOf : PolyMulSpace K n m → PolySpace K (n + m) := fun t ↦
    if h : IsPureTensor K t then h.choose_spec.choose_spec.choose else 0
  let sW : Finset (PolySpace K (n + m)) := R.terms.toFinset.image wOf
  let S : Submodule K (PolySpace K (n + m)) := Submodule.span K (sW : Set (PolySpace K (n + m)))
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp_span : p ∈ Submodule.span K (Set.range (mono K (n + m))) := by
      change p ∈ Submodule.span K (Set.range (monomialBasis K (n + m)))
      rw [(monomialBasis K (n + m)).span_eq]
      exact Submodule.mem_top
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy)
      (fun r _ _ hx ↦ Submodule.smul_mem _ r hx) hp_span
    rintro _ ⟨k, rfl⟩
    let i : Fin (n + 1) := ⟨min k.val n, by omega⟩
    let j : Fin (m + 1) := ⟨k.val - min k.val n, by omega⟩
    have hij : addFin i j = k := by ext; dsimp [addFin, i, j]; omega
    let fi : PolySpace K n →ₗ[K] K := (monomialBasis K n).coord i
    let gj : PolySpace K m →ₗ[K] K := (monomialBasis K m).coord j
    have hval : contractUV K fi gj (polyMulTensor K n m) = mono K (n + m) k := by
      simp only [polyMulTensor, map_sum, contractUV_tmul]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [fi, gj, mono, hij]
        · intro j' _ hj'
          have h0 : gj (mono K m j') = 0 := by
            simp [gj, mono, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne (Ne.symm hj')]
          simp [h0]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have h0 : fi (mono K n i') = 0 := by
          simp [fi, mono, Module.Basis.coord_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hi')]
        simp [h0]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [← hval, ← R.sum_eq, map_multiset_sum]
    have hmem : ∀ s ∈ R.terms, contractUV K fi gj s ∈ S := by
      intro s hs
      have hp : IsPureTensor K s := R.all_pure s hs
      have hspec := hp.choose_spec.choose_spec.choose_spec
      rw [hspec, contractUV_tmul]
      refine Submodule.smul_mem S _ (Submodule.subset_span ?_)
      simp only [Finset.mem_coe, sW, Finset.mem_image, Multiset.mem_toFinset]
      refine ⟨s, hs, ?_⟩
      simp [wOf, hp]
    have hlist : ∀ l : List (PolyMulSpace K n m),
        (∀ s ∈ l, contractUV K fi gj s ∈ S) → (l.map (contractUV K fi gj)).sum ∈ S := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Submodule.add_mem S (hl a List.mem_cons_self)
          (ih fun s hs ↦ hl s (List.mem_cons_of_mem a hs))
    obtain ⟨l, hl⟩ := Quotient.exists_rep R.terms
    rw [← hl] at hmem ⊢
    exact hlist l hmem
  have hfin : Module.finrank K (PolySpace K (n + m)) = n + m + 1 := by
    rw [Module.finrank_eq_card_basis (monomialBasis K (n + m)), Fintype.card_fin]
  have hcard : Module.finrank K S ≤ R.terms.card := by
    calc Module.finrank K S
      _ ≤ sW.card := (finrank_span_le_card (R := K) (sW : Set (PolySpace K (n + m)))).trans_eq
          (by simp)
      _ ≤ R.terms.toFinset.card := Finset.card_image_le
      _ ≤ R.terms.card := Multiset.toFinset_card_le R.terms
  rw [hS_top, finrank_top, hfin] at hcard
  exact hcard

/-- Optimality of the Toom–Cook representation (`main.tex:370-375`): over any field containing
at least `n + m + 1` distinct elements, the rank of the polynomial multiplication tensor is
exactly `n + m + 1`. -/
theorem tensorRank_polyMulTensor_eq (n m : ℕ) (x : Fin (n + m + 1) → K)
    (hx : Function.Injective x) :
    tensorRank K (polyMulTensor K n m) = n + m + 1 := by
  apply le_antisymm
  · exact (tensorRank_le_card K (toomCookPolyMulRep K n m x hx)).trans_eq
      (card_toomCookPolyMulRep K n m x hx)
  · exact le_tensorRank_polyMulTensor K n m

end PolyMul

end Papers.arxiv_2502_06264

end
