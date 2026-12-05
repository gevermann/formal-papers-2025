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

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2502_06264.MainPath
public import Papers.arxiv_2502_06264.SmallFieldsCerts

import Mathlib.Algebra.CharP.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Small-Field Flip-Graph Upper Bounds and Theorem 3

Direct-sum block composition, universal Karatsuba flip-graph paths (`(1,1) → 3`, `(2,2) → 6`,
`(3,3) → 9`), and the complete proof of Theorem 3 (`main.tex:757-807`) of Shaoshi Chen and
Manuel Kauers, *Flip Graphs for Polynomial Multiplication* (`arXiv:2502.06264`).

## Main results

- `Papers.arxiv_2502_06264.FlipPath.polyMul_block_add`: horizontal direct-sum composition of
  flip-graph paths from `(n₁, m)` and `(n₂, m)` into `(n₁ + n₂ + 1, m)`.
- `Papers.arxiv_2502_06264.karatsuba_11_path`, `karatsuba_22_path`, `karatsuba_33_path`:
  universal flip-graph paths over any field reaching ranks `3`, `6`, and `9`.
- `Papers.arxiv_2502_06264.theorem_small_fields_deg_one`: Theorem 3 Part 1 (degrees `n` and `1`
  over an arbitrary field reach rank `⌈(3 / 2) * (n + 1)⌉`).
- `Papers.arxiv_2502_06264.theorem_small_fields_deg_two`: Theorem 3 Part 2 (degrees `n ≥ 5` and
  `2` over an arbitrary field reach rank `2 * n + 1`).
-/

public section

namespace Papers.arxiv_2502_06264

open scoped TensorProduct

local instance instFactPrimeTwoUpper : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrimeThreeUpper : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### 1. Block Direct-Sum Composition -/

section Structural

variable (K : Type*) [Field K]

/-- Shifted linear inclusion `PolySpace K d →ₗ[K] PolySpace K D` sending `X^i` to `X^{i + off}`. -/
private noncomputable def shiftPolyMap (d D off : ℕ) (h : d + off ≤ D) :
    PolySpace K d →ₗ[K] PolySpace K D :=
  (monomialBasis K d).constr K fun i : Fin (d + 1) ↦ mono K D ⟨i.val + off, by omega⟩

private theorem shiftPolyMap_mono (d D off : ℕ) (h : d + off ≤ D) (i : Fin (d + 1)) :
    shiftPolyMap K d D off h (mono K d i) = mono K D ⟨i.val + off, by omega⟩ := by
  rw [mono_eq_basis]
  exact Module.Basis.constr_basis _ _ _ _

private theorem finset_univ_fin_add_split (a b c : ℕ) (hc : a + b = c) :
    (Finset.univ : Finset (Fin c)).val =
      (Finset.univ : Finset (Fin a)).val.map (fun i ↦ (⟨i.val, by omega⟩ : Fin c)) +
      (Finset.univ : Finset (Fin b)).val.map (fun i ↦ (⟨i.val + a, by omega⟩ : Fin c)) := by
  classical
  let s₁ : Finset (Fin c) :=
    Finset.univ.map ⟨fun i : Fin a ↦ ⟨i.val, by omega⟩, fun x y h ↦ Fin.ext (by simpa using h)⟩
  let s₂ : Finset (Fin c) :=
    Finset.univ.map ⟨fun i : Fin b ↦ ⟨i.val + a, by omega⟩,
      fun x y h ↦ Fin.ext (by have h' := congrArg Fin.val h; dsimp at h'; omega)⟩
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_map.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨j, _, hj⟩
    have hval : j.val + a = i.val := congrArg Fin.val hj
    omega
  have hunion : s₁.disjUnion s₂ hdisj = Finset.univ := by
    ext x
    simp only [Finset.mem_disjUnion, Finset.mem_univ, iff_true, s₁, s₂, Finset.mem_map, true_and]
    by_cases hx : x.val < a
    · exact Or.inl ⟨⟨x.val, hx⟩, by ext; rfl⟩
    · exact Or.inr ⟨⟨x.val - a, by omega⟩, by ext; change x.val - a + a = x.val; omega⟩
  rw [← hunion, Finset.disjUnion_val]
  simp only [s₁, s₂, Finset.map_val]
  rfl

private theorem finset_prod_split_left {α β : Type*} [Fintype α] [Fintype β]
    {m₁ m₂ : Multiset α} (h : (Finset.univ : Finset α).val = m₁ + m₂) :
    (Finset.univ : Finset (α × β)).val =
      m₁.bind (fun a ↦ (Finset.univ : Finset β).val.map (fun b ↦ (a, b))) +
      m₂.bind (fun a ↦ (Finset.univ : Finset β).val.map (fun b ↦ (a, b))) := by
  rw [← Finset.univ_product_univ, Finset.product_val]
  change ((Finset.univ : Finset α).val.bind
    (fun a ↦ (Finset.univ : Finset β).val.map (fun b ↦ (a, b)))) = _
  rw [h, Multiset.add_bind]

/-- Horizontal direct-sum composition of flip-graph paths (`main.tex:777-805`):
given paths for `(n₁, m)` and `(n₂, m)` reaching ranks `k₁` and `k₂`, there is a flip-graph path
for `(n₁ + n₂ + 1, m)` reaching rank `k₁ + k₂` in `f₁ + f₂` flips and `r₁ + r₂` reductions. -/
theorem FlipPath.polyMul_block_add {n₁ n₂ m f₁ r₁ f₂ r₂ : ℕ}
    {R₁ : TensorRep K (polyMulTensor K n₁ m)}
    {R₂ : TensorRep K (polyMulTensor K n₂ m)}
    (p₁ : FlipPath K (stdPolyMulRep K n₁ m) R₁ f₁ r₁)
    (p₂ : FlipPath K (stdPolyMulRep K n₂ m) R₂ f₂ r₂) :
    ∃ R : TensorRep K (polyMulTensor K (n₁ + n₂ + 1) m),
      FlipPath K (stdPolyMulRep K (n₁ + n₂ + 1) m) R (f₁ + f₂) (r₁ + r₂) ∧
      R.terms.card = R₁.terms.card + R₂.terms.card := by
  let N := n₁ + n₂ + 1
  let ιL_U : PolySpace K n₁ →ₗ[K] PolySpace K N := shiftPolyMap K n₁ N 0 (by omega)
  let ιL_W : PolySpace K (n₁ + m) →ₗ[K] PolySpace K (N + m) :=
    shiftPolyMap K (n₁ + m) (N + m) 0 (by omega)
  let ιR_U : PolySpace K n₂ →ₗ[K] PolySpace K N := shiftPolyMap K n₂ N (n₁ + 1) (by omega)
  let ιR_W : PolySpace K (n₂ + m) →ₗ[K] PolySpace K (N + m) :=
    shiftPolyMap K (n₂ + m) (N + m) (n₁ + 1) (by omega)
  have h1 := (p₁.mapSemilinear ιL_U LinearMap.id ιL_W).toMultiset K
  have h2 := (p₂.mapSemilinear ιR_U LinearMap.id ιR_W).toMultiset K
  let s₁_src := ((stdPolyMulRep K n₁ m).mapSemilinear ιL_U LinearMap.id ιL_W).terms
  let s₂_src := ((stdPolyMulRep K n₂ m).mapSemilinear ιR_U LinearMap.id ιR_W).terms
  let s₁_tgt := (R₁.mapSemilinear ιL_U LinearMap.id ιL_W).terms
  let s₂_tgt := (R₂.mapSemilinear ιR_U LinearMap.id ιR_W).terms
  have hsplit_src : stdPolyMulTerms K N m = s₁_src + s₂_src := by
    rw [stdPolyMulTerms_eq]
    have hidx := finset_univ_fin_add_split (n₁ + 1) (n₂ + 1) (N + 1) (by omega)
    rw [finset_prod_split_left hidx, Multiset.map_add, Multiset.map_bind, Multiset.map_bind]
    congr 1
    · dsimp only [s₁_src]
      rw [TensorRep.mapSemilinear_terms, stdPolyMulRep_terms, stdPolyMulTerms_eq,
        Multiset.map_map, ← Finset.univ_product_univ, Finset.product_val]
      change _ = ((Finset.univ : Finset (Fin (n₁ + 1))).val.bind
        (fun i ↦ (Finset.univ : Finset (Fin (m + 1))).val.map (fun j ↦ (i, j)))).map _
      rw [Multiset.map_bind, Multiset.bind_map]
      refine Multiset.bind_congr fun i _ ↦ ?_
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [tripleMap_tmul, LinearMap.id_apply, shiftPolyMap_mono, shiftPolyMap_mono]
      congr 2
      ext
      simp [addFin_val]
    · dsimp only [s₂_src]
      rw [TensorRep.mapSemilinear_terms, stdPolyMulRep_terms, stdPolyMulTerms_eq,
        Multiset.map_map, ← Finset.univ_product_univ, Finset.product_val]
      change _ = ((Finset.univ : Finset (Fin (n₂ + 1))).val.bind
        (fun i ↦ (Finset.univ : Finset (Fin (m + 1))).val.map (fun j ↦ (i, j)))).map _
      rw [Multiset.map_bind, Multiset.bind_map]
      refine Multiset.bind_congr fun i _ ↦ ?_
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun j _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [tripleMap_tmul, LinearMap.id_apply, shiftPolyMap_mono, shiftPolyMap_mono]
      congr 2
      ext
      simp [addFin_val]; omega
  have hpath : FlipPathMultiset K (stdPolyMulTerms K N m) (s₁_tgt + s₂_tgt)
      (f₁ + f₂) (r₁ + r₂) := by
    rw [hsplit_src]
    exact (h1.add_right K s₂_src).trans K (h2.add_left K s₁_tgt)
  let R : TensorRep K (polyMulTensor K N m) :=
    { terms := s₁_tgt + s₂_tgt
      all_pure := hpath.all_pure K (stdPolyMulRep_terms K N m ▸ (stdPolyMulRep K N m).all_pure)
      sum_eq := (hpath.sum_eq K).symm.trans
        (stdPolyMulRep_terms K N m ▸ (stdPolyMulRep K N m).sum_eq) }
  refine ⟨R, FlipPathMultiset.toFlipPath K (by simpa [R, stdPolyMulRep_terms] using hpath), ?_⟩
  simp [R, s₁_tgt, s₂_tgt]

end Structural

/-! ### 2. Universal Karatsuba Paths Over Any Field and Theorem 5 Part 1 -/

section KaratsubaAndDegOne

variable (K : Type*) [Field K]

/-- Universal 4-term Karatsuba reduction gadget: transforms
`u₀⊗v₀⊗w₀ + u₀⊗v₁⊗w₁ + u₁⊗v₀⊗w₁ + u₁⊗v₁⊗w₂` into
`u₀⊗v₀⊗(w₀ - w₁) + u₁⊗v₁⊗(w₂ - w₁) + (u₀ + u₁)⊗(v₀ + v₁)⊗w₁`
in `2` flips and `1` reduction over any field `K`. -/
private theorem karatsuba_quad_path {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W]
    (u₀ u₁ : U) (v₀ v₁ : V) (w₀ w₁ w₂ : W) :
    FlipPathMultiset K
      ((u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] w₀) ::ₘ (u₀ ⊗ₜ[K] v₁ ⊗ₜ[K] w₁) ::ₘ
        (u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂})
      ((u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)) ::ₘ (u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ - w₁)) ::ₘ
        {(u₀ + u₁) ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁})
      2 1 := by
  have hf1 : IsFlipMultiset K
      ((u₀ ⊗ₜ[K] v₁ ⊗ₜ[K] w₁) ::ₘ (u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] w₀) ::ₘ
        ((u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂}))
      ((u₀ ⊗ₜ[K] (v₁ - (-1 : K) • v₀) ⊗ₜ[K] w₁) ::ₘ
        (u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ + (-1 : K) • w₁)) ::ₘ
        ((u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂})) :=
    IsFlipMultiset.mode1 _ u₀ v₁ v₀ w₁ w₀ (-1)
  have hp1 := FlipPathMultiset.single_flip K hf1
  have hv1 : v₁ - (-1 : K) • v₀ = v₀ + v₁ := by
    rw [neg_smul, one_smul, sub_neg_eq_add, add_comm]
  have hw0 : w₀ + (-1 : K) • w₁ = w₀ - w₁ := by
    rw [neg_smul, one_smul, ← sub_eq_add_neg]
  rw [hv1, hw0] at hp1
  have hf2 : IsFlipMultiset K
      ((u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ (u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂) ::ₘ
        ((u₀ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ {u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)}))
      ((u₁ ⊗ₜ[K] (v₀ - (-1 : K) • v₁) ⊗ₜ[K] w₁) ::ₘ
        (u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ + (-1 : K) • w₁)) ::ₘ
        ((u₀ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ {u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)})) :=
    IsFlipMultiset.mode1 _ u₁ v₀ v₁ w₁ w₂ (-1)
  have hp2 := FlipPathMultiset.single_flip K hf2
  have hv2 : v₀ - (-1 : K) • v₁ = v₀ + v₁ := by
    rw [neg_smul, one_smul, sub_neg_eq_add]
  have hw2 : w₂ + (-1 : K) • w₁ = w₂ - w₁ := by
    rw [neg_smul, one_smul, ← sub_eq_add_neg]
  rw [hv2, hw2] at hp2
  have hred : IsReductionMultiset K
      ((u₀ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ (u₁ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ
        ((u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ - w₁)}))
      (((u₀ + u₁) ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ
        ((u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ - w₁)})) :=
    IsReductionMultiset.mode1 _ u₀ u₁ (v₀ + v₁) w₁
  have hp3 := FlipPathMultiset.single_red K hred
  have heq0 :
      ((u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] w₀) ::ₘ (u₀ ⊗ₜ[K] v₁ ⊗ₜ[K] w₁) ::ₘ
        (u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂}) =
      ((u₀ ⊗ₜ[K] v₁ ⊗ₜ[K] w₁) ::ₘ (u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] w₀) ::ₘ
        (u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂}) := by
    classical
    ext x; simp only [Multiset.count_cons, Multiset.count_singleton]; omega
  have heq1 :
      ((u₀ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ (u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)) ::ₘ
        (u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂}) =
      ((u₁ ⊗ₜ[K] v₀ ⊗ₜ[K] w₁) ::ₘ (u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] w₂) ::ₘ
        (u₀ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ {u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)}) := by
    classical
    ext x; simp only [Multiset.count_cons, Multiset.count_singleton]; omega
  have heq2 :
      ((u₁ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ (u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ - w₁)) ::ₘ
        (u₀ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ {u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)}) =
      ((u₀ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ (u₁ ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ
        (u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ - w₁)}) := by
    classical
    ext x; simp only [Multiset.count_cons, Multiset.count_singleton]; omega
  have heq3 :
      (((u₀ + u₁) ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁) ::ₘ
        (u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)) ::ₘ {u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ - w₁)}) =
      ((u₀ ⊗ₜ[K] v₀ ⊗ₜ[K] (w₀ - w₁)) ::ₘ (u₁ ⊗ₜ[K] v₁ ⊗ₜ[K] (w₂ - w₁)) ::ₘ
        {(u₀ + u₁) ⊗ₜ[K] (v₀ + v₁) ⊗ₜ[K] w₁}) := by
    classical
    ext x; simp only [Multiset.count_cons, Multiset.count_singleton]; omega
  rw [← heq0, heq1] at hp1
  rw [heq2] at hp2
  rw [heq3] at hp3
  exact (hp1.trans K hp2).trans K hp3

/-- Universal Karatsuba path for `(1, 1)` over any field `K`: `2` flips and `1` reduction to rank
`3` (`main.tex:784-795`). -/
theorem karatsuba_11_path :
    ∃ R : TensorRep K (polyMulTensor K 1 1),
      FlipPath K (stdPolyMulRep K 1 1) R 2 1 ∧ R.terms.card = 3 := by
  let a := mono K 1
  let b := mono K 1
  let c := mono K 2
  have hsrc : stdPolyMulTerms K 1 1 =
      (a 0 ⊗ₜ[K] b 0 ⊗ₜ[K] c 0) ::ₘ (a 0 ⊗ₜ[K] b 1 ⊗ₜ[K] c 1) ::ₘ
        (a 1 ⊗ₜ[K] b 0 ⊗ₜ[K] c 1) ::ₘ {a 1 ⊗ₜ[K] b 1 ⊗ₜ[K] c 2} := by
    rw [stdPolyMulTerms_eq]
    have hu : (Finset.univ : Finset (Fin 2 × Fin 2)).val =
        (0, 0) ::ₘ (0, 1) ::ₘ (1, 0) ::ₘ {(1, 1)} := by decide
    rw [hu]
    simp only [Multiset.map_cons, Multiset.map_singleton]
    have h00 : addFin (0 : Fin 2) (0 : Fin 2) = (0 : Fin 3) := by ext; simp [addFin_val]
    have h01 : addFin (0 : Fin 2) (1 : Fin 2) = (1 : Fin 3) := by ext; simp [addFin_val]
    have h10 : addFin (1 : Fin 2) (0 : Fin 2) = (1 : Fin 3) := by ext; simp [addFin_val]
    have h11 : addFin (1 : Fin 2) (1 : Fin 2) = (2 : Fin 3) := by ext; simp [addFin_val]
    rw [h00, h01, h10, h11]
  have hp := karatsuba_quad_path K (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) (c 2)
  rw [← hsrc] at hp
  let R : TensorRep K (polyMulTensor K 1 1) :=
    { terms := (a 0 ⊗ₜ[K] b 0 ⊗ₜ[K] (c 0 - c 1)) ::ₘ (a 1 ⊗ₜ[K] b 1 ⊗ₜ[K] (c 2 - c 1)) ::ₘ
        {(a 0 + a 1) ⊗ₜ[K] (b 0 + b 1) ⊗ₜ[K] c 1}
      all_pure := hp.all_pure K (stdPolyMulRep_terms K 1 1 ▸ (stdPolyMulRep K 1 1).all_pure)
      sum_eq := (hp.sum_eq K).symm.trans
        (stdPolyMulRep_terms K 1 1 ▸ (stdPolyMulRep K 1 1).sum_eq) }
  exact ⟨R, FlipPathMultiset.toFlipPath K (by simpa [R, stdPolyMulRep_terms] using hp), by simp [R]⟩

/-- Universal 3-pair Karatsuba path for `(2, 2)` over any field `K`: `6` flips and `3` reductions
to rank `6` (`main.tex:805`). -/
theorem karatsuba_22_path :
    ∃ R : TensorRep K (polyMulTensor K 2 2),
      FlipPath K (stdPolyMulRep K 2 2) R 6 3 ∧ R.terms.card = 6 := by
  let a := mono K 2
  let b := mono K 2
  let c := mono K 4
  have hsrc : stdPolyMulTerms K 2 2 =
      ((a 0 ⊗ₜ[K] b 0 ⊗ₜ[K] c 0) ::ₘ (a 0 ⊗ₜ[K] b 1 ⊗ₜ[K] c 1) ::ₘ
        (a 1 ⊗ₜ[K] b 0 ⊗ₜ[K] c 1) ::ₘ {a 1 ⊗ₜ[K] b 1 ⊗ₜ[K] c 2}) +
      ((a 0 ⊗ₜ[K] b 2 ⊗ₜ[K] c 2) ::ₘ (a 2 ⊗ₜ[K] b 0 ⊗ₜ[K] c 2) ::ₘ
        (a 1 ⊗ₜ[K] b 2 ⊗ₜ[K] c 3) ::ₘ (a 2 ⊗ₜ[K] b 1 ⊗ₜ[K] c 3) ::ₘ
        {a 2 ⊗ₜ[K] b 2 ⊗ₜ[K] c 4}) := by
    rw [stdPolyMulTerms_eq]
    have hu : (Finset.univ : Finset (Fin 3 × Fin 3)).val =
        ((0, 0) ::ₘ (0, 1) ::ₘ (1, 0) ::ₘ {(1, 1)}) +
        ((0, 2) ::ₘ (2, 0) ::ₘ (1, 2) ::ₘ (2, 1) ::ₘ {(2, 2)}) := by decide
    rw [hu]
    simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_singleton]
    have h00 : addFin (0 : Fin 3) (0 : Fin 3) = (0 : Fin 5) := by ext; simp [addFin_val]
    have h01 : addFin (0 : Fin 3) (1 : Fin 3) = (1 : Fin 5) := by ext; simp [addFin_val]
    have h10 : addFin (1 : Fin 3) (0 : Fin 3) = (1 : Fin 5) := by ext; simp [addFin_val]
    have h11 : addFin (1 : Fin 3) (1 : Fin 3) = (2 : Fin 5) := by ext; simp [addFin_val]
    have h02 : addFin (0 : Fin 3) (2 : Fin 3) = (2 : Fin 5) := by ext; simp [addFin_val]
    have h20 : addFin (2 : Fin 3) (0 : Fin 3) = (2 : Fin 5) := by ext; simp [addFin_val]
    have h12 : addFin (1 : Fin 3) (2 : Fin 3) = (3 : Fin 5) := by ext; simp [addFin_val]
    have h21 : addFin (2 : Fin 3) (1 : Fin 3) = (3 : Fin 5) := by ext; simp [addFin_val]
    have h22 : addFin (2 : Fin 3) (2 : Fin 3) = (4 : Fin 5) := by ext; simp [addFin_val]
    rw [h00, h01, h10, h11, h02, h20, h12, h21, h22]
  let rem1 : Multiset (PolyMulSpace K 2 2) :=
    (a 0 ⊗ₜ[K] b 2 ⊗ₜ[K] c 2) ::ₘ (a 2 ⊗ₜ[K] b 0 ⊗ₜ[K] c 2) ::ₘ
      (a 1 ⊗ₜ[K] b 2 ⊗ₜ[K] c 3) ::ₘ (a 2 ⊗ₜ[K] b 1 ⊗ₜ[K] c 3) ::ₘ
      {a 2 ⊗ₜ[K] b 2 ⊗ₜ[K] c 4}
  have hp1 := (karatsuba_quad_path K (a 0) (a 1) (b 0) (b 1) (c 0) (c 1) (c 2)).add_right K rem1
  let rem2 : Multiset (PolyMulSpace K 2 2) :=
    (a 1 ⊗ₜ[K] b 1 ⊗ₜ[K] (c 2 - c 1)) ::ₘ ((a 0 + a 1) ⊗ₜ[K] (b 0 + b 1) ⊗ₜ[K] c 1) ::ₘ
      (a 1 ⊗ₜ[K] b 2 ⊗ₜ[K] c 3) ::ₘ {a 2 ⊗ₜ[K] b 1 ⊗ₜ[K] c 3}
  have hp2 :=
    (karatsuba_quad_path K (a 0) (a 2) (b 0) (b 2) (c 0 - c 1) (c 2) (c 4)).add_right K rem2
  let rem3 : Multiset (PolyMulSpace K 2 2) :=
    (a 0 ⊗ₜ[K] b 0 ⊗ₜ[K] (c 0 - c 1 - c 2)) ::ₘ ((a 0 + a 2) ⊗ₜ[K] (b 0 + b 2) ⊗ₜ[K] c 2) ::ₘ
      {(a 0 + a 1) ⊗ₜ[K] (b 0 + b 1) ⊗ₜ[K] c 1}
  have hp3 :=
    (karatsuba_quad_path K (a 1) (a 2) (b 1) (b 2) (c 2 - c 1) (c 3) (c 4 - c 2)).add_right K rem3
  have heq12 :
      ((a 0 ⊗ₜ[K] b 0 ⊗ₜ[K] (c 0 - c 1)) ::ₘ (a 1 ⊗ₜ[K] b 1 ⊗ₜ[K] (c 2 - c 1)) ::ₘ
        {(a 0 + a 1) ⊗ₜ[K] (b 0 + b 1) ⊗ₜ[K] c 1}) + rem1 =
      ((a 0 ⊗ₜ[K] b 0 ⊗ₜ[K] (c 0 - c 1)) ::ₘ (a 0 ⊗ₜ[K] b 2 ⊗ₜ[K] c 2) ::ₘ
        (a 2 ⊗ₜ[K] b 0 ⊗ₜ[K] c 2) ::ₘ {a 2 ⊗ₜ[K] b 2 ⊗ₜ[K] c 4}) + rem2 := by
    classical
    dsimp only [rem1, rem2]
    ext x
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    omega
  have heq23 :
      ((a 0 ⊗ₜ[K] b 0 ⊗ₜ[K] (c 0 - c 1 - c 2)) ::ₘ (a 2 ⊗ₜ[K] b 2 ⊗ₜ[K] (c 4 - c 2)) ::ₘ
        {(a 0 + a 2) ⊗ₜ[K] (b 0 + b 2) ⊗ₜ[K] c 2}) + rem2 =
      ((a 1 ⊗ₜ[K] b 1 ⊗ₜ[K] (c 2 - c 1)) ::ₘ (a 1 ⊗ₜ[K] b 2 ⊗ₜ[K] c 3) ::ₘ
        (a 2 ⊗ₜ[K] b 1 ⊗ₜ[K] c 3) ::ₘ {a 2 ⊗ₜ[K] b 2 ⊗ₜ[K] (c 4 - c 2)}) + rem3 := by
    classical
    dsimp only [rem2, rem3]
    ext x
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    omega
  rw [← hsrc, heq12] at hp1
  rw [heq23] at hp2
  have htot := (hp1.trans K hp2).trans K hp3
  let tgt :=
    ((a 1 ⊗ₜ[K] b 1 ⊗ₜ[K] (c 2 - c 1 - c 3)) ::ₘ
      (a 2 ⊗ₜ[K] b 2 ⊗ₜ[K] (c 4 - c 2 - c 3)) ::ₘ
      {(a 1 + a 2) ⊗ₜ[K] (b 1 + b 2) ⊗ₜ[K] c 3}) + rem3
  let R : TensorRep K (polyMulTensor K 2 2) :=
    { terms := tgt
      all_pure := htot.all_pure K (stdPolyMulRep_terms K 2 2 ▸ (stdPolyMulRep K 2 2).all_pure)
      sum_eq := (htot.sum_eq K).symm.trans
        (stdPolyMulRep_terms K 2 2 ▸ (stdPolyMulRep K 2 2).sum_eq) }
  refine ⟨R, FlipPathMultiset.toFlipPath K (by simpa [R, tgt, stdPolyMulRep_terms] using htot), ?_⟩
  simp [R, tgt, rem3]

/-- Universal 2-level Karatsuba path for `(3, 3)` over any field `K`: `14` flips and `7`
reductions to rank `9`. -/
theorem karatsuba_33_path :
    ∃ R : TensorRep K (polyMulTensor K 3 3),
      FlipPath K (stdPolyMulRep K 3 3) R 14 7 ∧ R.terms.card = 9 := by
  let a := mono K 3
  let b := mono K 3
  let c := mono K 6
  let quadIn : Fin 2 × Fin 2 → Multiset (PolyMulSpace K 3 3) := fun p ↦
    let i0 : Fin 4 := ⟨p.1.val, by omega⟩
    let i1 : Fin 4 := ⟨p.1.val + 2, by omega⟩
    let j0 : Fin 4 := ⟨p.2.val, by omega⟩
    let j1 : Fin 4 := ⟨p.2.val + 2, by omega⟩
    let k0 : Fin 7 := ⟨p.1.val + p.2.val, by omega⟩
    let k1 : Fin 7 := ⟨p.1.val + p.2.val + 2, by omega⟩
    let k2 : Fin 7 := ⟨p.1.val + p.2.val + 4, by omega⟩
    (a i0 ⊗ₜ[K] b j0 ⊗ₜ[K] c k0) ::ₘ (a i0 ⊗ₜ[K] b j1 ⊗ₜ[K] c k1) ::ₘ
      (a i1 ⊗ₜ[K] b j0 ⊗ₜ[K] c k1) ::ₘ {a i1 ⊗ₜ[K] b j1 ⊗ₜ[K] c k2}
  let quadOut : Fin 2 × Fin 2 → Multiset (PolyMulSpace K 3 3) := fun p ↦
    let i0 : Fin 4 := ⟨p.1.val, by omega⟩
    let i1 : Fin 4 := ⟨p.1.val + 2, by omega⟩
    let j0 : Fin 4 := ⟨p.2.val, by omega⟩
    let j1 : Fin 4 := ⟨p.2.val + 2, by omega⟩
    let k0 : Fin 7 := ⟨p.1.val + p.2.val, by omega⟩
    let k1 : Fin 7 := ⟨p.1.val + p.2.val + 2, by omega⟩
    let k2 : Fin 7 := ⟨p.1.val + p.2.val + 4, by omega⟩
    (a i0 ⊗ₜ[K] b j0 ⊗ₜ[K] (c k0 - c k1)) ::ₘ
      (a i1 ⊗ₜ[K] b j1 ⊗ₜ[K] (c k2 - c k1)) ::ₘ
      {(a i0 + a i1) ⊗ₜ[K] (b j0 + b j1) ⊗ₜ[K] c k1}
  have houter_each : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
      FlipPathMultiset K (quadIn p) (quadOut p) 2 1 := fun p _ ↦
    karatsuba_quad_path K _ _ _ _ _ _ _
  have houter := FlipPathMultiset.sum_finset K Finset.univ quadIn quadOut
    (fun _ ↦ 2) (fun _ ↦ 1) houter_each
  let φ0 : PolySpace K 1 →ₗ[K] PolySpace K 3 := shiftPolyMap K 1 3 0 (by omega)
  let φ2 : PolySpace K 1 →ₗ[K] PolySpace K 3 := shiftPolyMap K 1 3 2 (by omega)
  let φS : PolySpace K 1 →ₗ[K] PolySpace K 3 := φ0 + φ2
  let χ0 : PolySpace K 2 →ₗ[K] PolySpace K 6 :=
    shiftPolyMap K 2 6 0 (by omega) - shiftPolyMap K 2 6 2 (by omega)
  let χ2 : PolySpace K 2 →ₗ[K] PolySpace K 6 :=
    shiftPolyMap K 2 6 4 (by omega) - shiftPolyMap K 2 6 2 (by omega)
  let χM : PolySpace K 2 →ₗ[K] PolySpace K 6 := shiftPolyMap K 2 6 2 (by omega)
  obtain ⟨R11, p11, hR11⟩ := karatsuba_11_path K
  have hpA := (p11.mapSemilinear φ0 φ0 χ0).toMultiset K
  have hpB := (p11.mapSemilinear φ2 φ2 χ2).toMultiset K
  have hpC := (p11.mapSemilinear φS φS χM).toMultiset K
  let sA0 := ((stdPolyMulRep K 1 1).mapSemilinear φ0 φ0 χ0).terms
  let sB0 := ((stdPolyMulRep K 1 1).mapSemilinear φ2 φ2 χ2).terms
  let sC0 := ((stdPolyMulRep K 1 1).mapSemilinear φS φS χM).terms
  let sA1 := (R11.mapSemilinear φ0 φ0 χ0).terms
  let sB1 := (R11.mapSemilinear φ2 φ2 χ2).terms
  let sC1 := (R11.mapSemilinear φS φS χM).terms
  have hsum4 : ∀ f : Fin 2 × Fin 2 → Multiset (PolyMulSpace K 3 3),
      (Finset.univ : Finset (Fin 2 × Fin 2)).sum f =
        f (0, 0) + (f (0, 1) + (f (1, 0) + f (1, 1))) := fun f ↦ by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, add_assoc]
  have hsrc_eq : (Finset.univ : Finset (Fin 2 × Fin 2)).sum quadIn = stdPolyMulTerms K 3 3 := by
    classical
    have h16 : (Finset.univ : Finset (Fin 4 × Fin 4)).val =
        ((0, 0) ::ₘ (0, 2) ::ₘ (2, 0) ::ₘ {(2, 2)}) +
        ((0, 1) ::ₘ (0, 3) ::ₘ (2, 1) ::ₘ {(2, 3)}) +
        ((1, 0) ::ₘ (1, 2) ::ₘ (3, 0) ::ₘ {(3, 2)}) +
        ((1, 1) ::ₘ (1, 3) ::ₘ (3, 1) ::ₘ {(3, 3)}) := by decide
    rw [hsum4, stdPolyMulTerms_eq, h16]
    have hfin : ∀ (i j : Fin 4),
        addFin i j = (⟨i.val + j.val, by omega⟩ : Fin 7) := fun i j ↦ by ext; simp [addFin_val]
    simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_singleton, hfin, quadIn]
    ext x
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    have h4_0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
    have h4_1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
    have h4_2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
    have h4_3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
    have h4v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h4v3, Nat.add_zero, Nat.zero_add,
      Nat.reduceAdd, h4_0, h4_1, h4_2, h4_3, a, b, c]
    omega
  have hmid_eq : (Finset.univ : Finset (Fin 2 × Fin 2)).sum quadOut = sA0 + (sB0 + sC0) := by
    classical
    have h4v : (Finset.univ : Finset (Fin 2 × Fin 2)).val =
        (0, 0) ::ₘ (0, 1) ::ₘ (1, 0) ::ₘ {(1, 1)} := by decide
    have hmap : ∀ (f : PolySpace K 1 →ₗ[K] PolySpace K 3) (g : PolySpace K 1 →ₗ[K] PolySpace K 3)
        (h : PolySpace K 2 →ₗ[K] PolySpace K 6),
        ((stdPolyMulRep K 1 1).mapSemilinear f g h).terms =
          (f (mono K 1 0) ⊗ₜ[K] g (mono K 1 0) ⊗ₜ[K] h (mono K 2 0)) ::ₘ
          (f (mono K 1 0) ⊗ₜ[K] g (mono K 1 1) ⊗ₜ[K] h (mono K 2 1)) ::ₘ
          (f (mono K 1 1) ⊗ₜ[K] g (mono K 1 0) ⊗ₜ[K] h (mono K 2 1)) ::ₘ
          {f (mono K 1 1) ⊗ₜ[K] g (mono K 1 1) ⊗ₜ[K] h (mono K 2 2)} := by
      intro f g h
      rw [TensorRep.mapSemilinear_terms, stdPolyMulRep_terms, stdPolyMulTerms_eq, h4v]
      simp only [Multiset.map_cons, Multiset.map_singleton, tripleMap_tmul]
      have h00 : addFin (0 : Fin 2) (0 : Fin 2) = (0 : Fin 3) := by ext; simp [addFin_val]
      have h01 : addFin (0 : Fin 2) (1 : Fin 2) = (1 : Fin 3) := by ext; simp [addFin_val]
      have h10 : addFin (1 : Fin 2) (0 : Fin 2) = (1 : Fin 3) := by ext; simp [addFin_val]
      have h11 : addFin (1 : Fin 2) (1 : Fin 2) = (2 : Fin 3) := by ext; simp [addFin_val]
      rw [h00, h01, h10, h11]
    dsimp only [sA0, sB0, sC0]
    rw [hsum4, hmap φ0 φ0 χ0, hmap φ2 φ2 χ2, hmap φS φS χM]
    simp only [quadOut, φ0, φ2, φS, χ0, χ2, χM, LinearMap.add_apply, LinearMap.sub_apply,
      shiftPolyMap_mono, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero, Nat.zero_add,
      Nat.reduceAdd, a, b, c]
    ext x
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    omega
  rw [hsrc_eq, hmid_eq] at houter
  have hinner : FlipPathMultiset K (sA0 + (sB0 + sC0)) (sA1 + (sB1 + sC1)) 6 3 := by
    have p1 := hpA.add_right K (sB0 + sC0)
    have p2 := (hpB.add_right K sC0).add_left K sA1
    have p3 := (hpC.add_left K sB1).add_left K sA1
    exact (p1.trans K p2).trans K p3
  have htot := houter.trans K hinner
  have hfl : (Finset.univ : Finset (Fin 2 × Fin 2)).sum (fun _ ↦ (2 : ℕ)) + 6 = 14 := by decide
  have hrd : (Finset.univ : Finset (Fin 2 × Fin 2)).sum (fun _ ↦ (1 : ℕ)) + 3 = 7 := by decide
  rw [hfl, hrd] at htot
  let R : TensorRep K (polyMulTensor K 3 3) :=
    { terms := sA1 + (sB1 + sC1)
      all_pure := htot.all_pure K (stdPolyMulRep_terms K 3 3 ▸ (stdPolyMulRep K 3 3).all_pure)
      sum_eq := (htot.sum_eq K).symm.trans
        (stdPolyMulRep_terms K 3 3 ▸ (stdPolyMulRep K 3 3).sum_eq) }
  refine ⟨R, FlipPathMultiset.toFlipPath K (by simpa [R, stdPolyMulRep_terms] using htot), ?_⟩
  simp [R, sA1, sB1, sC1, hR11]

/-- Closed form `⌈(3 / 2) * (n + 1)⌉₊ = (3 * (n + 1) + 1) / 2` for all `n : ℕ`. -/
theorem ceil_three_halves_eq (n : ℕ) :
    Nat.ceil ((3 : ℚ) / 2 * ((n : ℚ) + 1)) = (3 * (n + 1) + 1) / 2 := by
  have hne : (3 * (n + 1) + 1) / 2 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hne]
  have hq : (3 : ℚ) / 2 * ((n : ℚ) + 1) = (3 * (n + 1 : ℕ) : ℚ) / 2 := by push_cast; ring
  rw [hq]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : (3 * (k + k + 1) + 1) / 2 = 3 * k + 2 := by omega
    rw [hdiv]
    constructor <;> (push_cast; linarith)
  · have hdiv : (3 * (2 * k + 1 + 1) + 1) / 2 = 3 * k + 3 := by omega
    rw [hdiv]
    constructor <;> (push_cast; linarith)

/-- **Theorem 3, Part 1** (`main.tex:757-762`): over an arbitrary field `K` and for every `n : ℕ`,
there is a flip-graph path from the standard representation for degrees `n` and `1` to a
representation of rank `⌈(3 / 2) * (n + 1)⌉`. -/
theorem theorem_small_fields_deg_one (n : ℕ) :
    ∃ (R : TensorRep K (polyMulTensor K n 1)) (f r : ℕ),
      FlipPath K (stdPolyMulRep K n 1) R f r ∧
      R.terms.card = Nat.ceil ((3 : ℚ) / 2 * ((n : ℚ) + 1)) := by
  rw [ceil_three_halves_eq]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      refine ⟨stdPolyMulRep K 0 1, 0, 0, FlipPath.refl _, ?_⟩
      simp [stdPolyMulRep_terms, stdPolyMulTerms_eq]
    | 1 =>
      obtain ⟨R, hp, hcard⟩ := karatsuba_11_path K
      exact ⟨R, 2, 1, hp, by simpa using hcard⟩
    | n' + 2 =>
      obtain ⟨R1, f1, r1, hp1, hc1⟩ := ih n' (by omega)
      obtain ⟨R2, hp2, hc2⟩ := karatsuba_11_path K
      obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_block_add K hp1 hp2
      refine ⟨R, f1 + 2, r1 + 1, hp, ?_⟩
      rw [hc, hc1, hc2]
      omega

end KaratsubaAndDegOne

/-! ### 3. Theorem 3 Part 2 (`n ≥ 5` and `m = 2` Over Any Field) -/

section DegTwo

variable (K : Type*) [Field K]

private theorem exists_five_distinct_of_char_ne_two_three
    (h2 : ringChar K ≠ 2) (h3 : ringChar K ≠ 3) :
    ∃ x : Fin 5 → K, Function.Injective x := by
  refine ⟨fun i ↦ (i.val : K), fun a b hab ↦ ?_⟩
  dsimp only at hab
  have hcp := ringChar.charP K
  have hpo := CharP.char_is_prime_or_zero K (ringChar K)
  have hge5 : ringChar K = 0 ∨ 5 ≤ ringChar K := by
    rcases hpo with hp | h0
    · right
      have hge2 := hp.two_le
      have hne4 : ringChar K ≠ 4 := fun h4 ↦ by
        rw [h4] at hp; exact absurd hp (by decide)
      omega
    · exact Or.inl h0
  have hnat_ne : ∀ d : ℕ, 0 < d → d < 5 → (d : K) ≠ 0 := by
    intro d hd0 hd5 hzero
    have hdvd := (ringChar.spec K d).mp hzero
    rcases hge5 with h0 | h5
    · rw [h0, zero_dvd_iff] at hdvd; omega
    · have hle := Nat.le_of_dvd hd0 hdvd; omega
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exfalso
    have hdiff : ((b.val - a.val : ℕ) : K) = 0 := by
      rw [Nat.cast_sub (le_of_lt hlt), hab, sub_self]
    exact hnat_ne (b.val - a.val) (by omega) (by omega) hdiff
  · exact Fin.ext heq
  · exfalso
    have hdiff : ((a.val - b.val : ℕ) : K) = 0 := by
      rw [Nat.cast_sub (le_of_lt hgt), hab, sub_self]
    exact hnat_ne (a.val - b.val) (by omega) (by omega) hdiff

private theorem deg_two_base_567 (n : ℕ) (hn : n = 5 ∨ n = 6 ∨ n = 7) :
    ∃ (R : TensorRep K (polyMulTensor K n 2)) (f r : ℕ),
      FlipPath K (stdPolyMulRep K n 2) R f r ∧ R.terms.card = 2 * n + 1 := by
  by_cases h2 : ringChar K = 2
  · have : CharP K 2 := by rw [← h2]; exact ringChar.charP K
    let σ : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K
    rcases hn with rfl | rfl | rfl
    · obtain ⟨R0, f, r, hp, hc⟩ := zmod2_path_52
      obtain ⟨R, hp', hc'⟩ := hp.baseChange_polyMul K σ
      exact ⟨R, f, r, hp', by omega⟩
    · obtain ⟨R0, f, r, hp, hc⟩ := zmod2_path_62
      obtain ⟨R, hp', hc'⟩ := hp.baseChange_polyMul K σ
      exact ⟨R, f, r, hp', by omega⟩
    · obtain ⟨R0, f, r, hp, hc⟩ := zmod2_path_72
      obtain ⟨R, hp', hc'⟩ := hp.baseChange_polyMul K σ
      exact ⟨R, f, r, hp', by omega⟩
  · by_cases h3 : ringChar K = 3
    · have : CharP K 3 := by rw [← h3]; exact ringChar.charP K
      let σ : ZMod 3 →+* K := ZMod.castHom (dvd_refl 3) K
      obtain ⟨R32, f32, r32, hp32, hc32⟩ := zmod3_path_32
      obtain ⟨R32K, hp32K, hc32K⟩ := hp32.baseChange_polyMul K σ
      rcases hn with rfl | rfl | rfl
      · obtain ⟨R12, f12, r12, hp12, hc12⟩ := zmod3_path_12
        obtain ⟨R12K, hp12K, hc12K⟩ := hp12.baseChange_polyMul K σ
        obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_block_add K hp32K hp12K
        exact ⟨R, f32 + f12, r32 + r12, hp, by omega⟩
      · obtain ⟨R22K, hp22K, hc22K⟩ := karatsuba_22_path K
        obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_block_add K hp32K hp22K
        exact ⟨R, f32 + 6, r32 + 3, hp, by omega⟩
      · obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_block_add K hp32K hp32K
        have hhi : 15 ≤ (stdPolyMulRep K 7 2).terms.card := by
          simp [stdPolyMulRep_terms, stdPolyMulTerms_eq]
        exact hp.exists_intermediate_card K (by omega) hhi
    · obtain ⟨x5, hx5⟩ := exists_five_distinct_of_char_ne_two_three K h2 h3
      obtain ⟨f22, _, hp22⟩ := theorem_main_repaired K 2 2 x5 hx5
      have hc22 : (toomCookPolyMulRep K 2 2 x5 hx5).terms.card = 5 := by
        simp [toomCookPolyMulRep_terms, toomCookPolyMulTerms_eq]
      obtain ⟨R5, hp5, hc5⟩ := FlipPath.polyMul_block_add K hp22 hp22
      rcases hn with rfl | rfl | rfl
      · have hhi : 11 ≤ (stdPolyMulRep K 5 2).terms.card := by
          simp [stdPolyMulRep_terms, stdPolyMulTerms_eq]
        exact hp5.exists_intermediate_card K (by omega) hhi
      · have hp02 := FlipPath.refl (K := K) (stdPolyMulRep K 0 2)
        have hc02 : (stdPolyMulRep K 0 2).terms.card = 3 := by
          simp [stdPolyMulRep_terms, stdPolyMulTerms_eq]
        obtain ⟨R6, hp6, hc6⟩ := FlipPath.polyMul_block_add K hp5 hp02
        exact ⟨R6, _, _, hp6, by omega⟩
      · let x4 : Fin 4 → K := fun i ↦ x5 i.castSucc
        have hx4 : Function.Injective x4 := hx5.comp (Fin.castSucc_injective 4)
        obtain ⟨f12, _, hp12⟩ := theorem_main_repaired K 1 2 x4 hx4
        have hc12 : (toomCookPolyMulRep K 1 2 x4 hx4).terms.card = 4 := by
          simp [toomCookPolyMulRep_terms, toomCookPolyMulTerms_eq]
        obtain ⟨R7, hp7, hc7⟩ := FlipPath.polyMul_block_add K hp5 hp12
        have hhi : 15 ≤ (stdPolyMulRep K 7 2).terms.card := by
          simp [stdPolyMulRep_terms, stdPolyMulTerms_eq]
        exact hp7.exists_intermediate_card K (by omega) hhi

/-- **Theorem 3, Part 2** (`main.tex:763-767`): over an arbitrary field `K` and for every `n ≥ 5`,
there is a flip-graph path from the standard representation for degrees `n` and `2` to a
representation of rank `2 * n + 1`. -/
theorem theorem_small_fields_deg_two {n : ℕ} (hn : 5 ≤ n) :
    ∃ (R : TensorRep K (polyMulTensor K n 2)) (f r : ℕ),
      FlipPath K (stdPolyMulRep K n 2) R f r ∧ R.terms.card = 2 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hbase : n ≤ 7
    · exact deg_two_base_567 K n (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      obtain ⟨R1, f1, r1, hp1, hc1⟩ := ih k (by omega) (by omega)
      obtain ⟨R2, hp2, hc2⟩ := karatsuba_22_path K
      obtain ⟨R, hp, hc⟩ := FlipPath.polyMul_block_add K hp1 hp2
      exact ⟨R, f1 + 6, r1 + 3, hp, by omega⟩

end DegTwo

end Papers.arxiv_2502_06264

end
