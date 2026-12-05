module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismar Volic, Leah Valentiner, "The topology
   of simple games", arXiv:2503.12578 (v1), https://arxiv.org/abs/2503.12578. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedSimplicialHomology.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Ring

/-!
# Order-Free Betti Numbers and Skeleton Homology Rigidity

Auxiliary combinatorial and homological infrastructure for Theorem `\label{T:HomologySymmetric}` of
Leah Valentiner and Ismar Volic, *The topology of simple games*
(`main.tex`, `arXiv:2503.12578v1`), under standard Lean axioms.

## Main declarations

- `alternating_sum_choose`, `choose_lt_choose_of_lt`: alternating binomial sum identity and
  strict monotonicity of binomial coefficients in the top parameter.
- `orderFreeBetti`, `orderFreeBetti_succ`, `orderFreeBetti_zero_add_one`,
  `orderFreeBetti_zero_of_isEmpty`, `orderFreeBetti_eq_bettiNumber`, `orderFreeBetti_eq_of_equiv`,
  `orderFreeBetti_eq_zero_of_cone`: order-free unreduced simplicial Betti numbers and their relation
  to `AbstractSimplicialComplex.orderFreeReducedBetti`.
- `orderFreeReducedBetti_top_skeleton`, `reducedBettiNumber_le_choose`,
  `eq_skeleton_of_reducedBettiNumber_eq_choose`, `orderFreeReducedBetti_eq_choose_iff_eq_skeleton`:
  computation of the reduced Betti numbers of the `d`-skeleton `(⊤).skeleton d` and the rigidity
  theorem that attaining `\binom{n - 1}{d + 1}` in degree `d` characterizes `(⊤).skeleton d`.
-/

@[expose] public section

namespace AbstractSimplicialComplex
export PaperLib.AbstractSimplicialComplex (
  AugmentedChain
  augmentedChainBoundary
  augmentedChainBoundary_zero
  augmentedChainBoundary_succ
  augmentedChainBoundary_comp
  ReducedSimplicialHomology
  reducedSimplicialHomologyEquivQuotient
  reducedBettiNumber
  reducedBettiNumber_def
  reducedBettiNumber_succ
  reducedBettiNumber_zero_add_one
  reducedBettiNumber_eq_zero_of_cone
  orderFreeReducedBetti
  orderFreeReducedBetti_def
  orderFreeReducedBetti_eq_reducedBettiNumber
  orderFreeReducedBetti_eq_of_equiv
  orderFreeReducedBetti_eq_zero_of_cone
  simplicialHomologyZeroLinearEquiv
  reducedEulerChar_eq_sum_orderFreeReducedBetti
)
end AbstractSimplicialComplex

namespace Papers.arxiv_2503_12578

section BinomialLemmas

/-- Alternating binomial sum identity: for `n ≥ 1`,
`∑_{j = 0}^k (-1)^j \binom{n}{j} = (-1)^k \binom{n - 1}{k}`. -/
theorem alternating_sum_choose {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) =
      (-1 : ℤ) ^ k * ((n - 1).choose k : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_sub_one, Nat.choose_succ_succ m k]
    push_cast
    rw [pow_succ]
    ring

/-- Strict monotonicity of binomial coefficients in the upper argument when `1 ≤ r ≤ b` and
`a < b`. -/
theorem choose_lt_choose_of_lt {a b r : ℕ} (hr1 : 1 ≤ r) (hrb : r ≤ b) (hab : a < b) :
    a.choose r < b.choose r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  by_cases hsa : s + 1 ≤ a + 1
  · have hstep : a.choose (s + 1) < (a + 1).choose (s + 1) := by
      rw [Nat.choose_succ_succ]
      exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega : s ≤ a))
    exact lt_of_lt_of_le hstep (Nat.choose_le_choose (s + 1) hab)
  · have hzero : a.choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero]
    exact Nat.choose_pos hrb

end BinomialLemmas

section OrderFreeBetti

universe u v w

/-- Order-free unreduced `k`-th simplicial Betti number `β_k(K; 𝔽)`, defined via a canonical
well-order on the vertex type `ι` and independent of that choice. -/
noncomputable def orderFreeBetti {ι : Type u} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) : ℕ :=
  @AbstractSimplicialComplex.bettiNumber ι (IsWellOrder.linearOrder WellOrderingRel) K 𝔽 _ k

/-- Definitional equation for `orderFreeBetti`. -/
theorem orderFreeBetti_def {ι : Type u} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti K 𝔽 k =
      @AbstractSimplicialComplex.bettiNumber ι (IsWellOrder.linearOrder WellOrderingRel) K 𝔽 _ k :=
  rfl

/-- In positive degrees `k + 1`, unreduced Betti numbers coincide with reduced Betti numbers. -/
theorem orderFreeBetti_succ {ι : Type u} (K : AbstractSimplicialComplex ι)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti K 𝔽 (k + 1) = K.orderFreeReducedBetti 𝔽 (k + 1) := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [orderFreeBetti_def, AbstractSimplicialComplex.orderFreeReducedBetti_def]
  exact (K.reducedBettiNumber_succ 𝔽 k).symm

/-- On a nonempty finite vertex type, `β̃_0(K; 𝔽) + 1 = β_0(K; 𝔽)`. -/
theorem orderFreeBetti_zero_add_one {ι : Type u} [Nonempty ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] :
    K.orderFreeReducedBetti 𝔽 0 + 1 = orderFreeBetti K 𝔽 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [orderFreeBetti_def, AbstractSimplicialComplex.orderFreeReducedBetti_def]
  exact K.reducedBettiNumber_zero_add_one 𝔽

/-- Over an empty vertex type, every unreduced Betti number vanishes. -/
theorem orderFreeBetti_of_isEmpty {ι : Type u} [IsEmpty ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti K 𝔽 k = 0 := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [orderFreeBetti_def]
  exact K.bettiNumber_eq_zero_of_bound 𝔽
    (fun σ hσ ↦ False.elim ((K.isRelLowerSet_faces hσ).1.elim fun v _ ↦ IsEmpty.false v))
    (Nat.zero_le k)

/-- Under any `[LinearOrder ι]`, `orderFreeBetti K 𝔽 k` agrees with `K.bettiNumber 𝔽 k`. -/
@[simp, grind =]
theorem orderFreeBetti_eq_bettiNumber {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti K 𝔽 k = K.bettiNumber 𝔽 k := by
  cases k with
  | zero =>
    exact ((@AbstractSimplicialComplex.simplicialHomologyZeroLinearEquiv ι
        (IsWellOrder.linearOrder WellOrderingRel) K 𝔽 _).trans
      (K.simplicialHomologyZeroLinearEquiv 𝔽).symm).finrank_eq
  | succ m =>
    rw [orderFreeBetti_succ, AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      AbstractSimplicialComplex.reducedBettiNumber_succ]

/-- Isomorphic abstract simplicial complexes have the same order-free unreduced Betti numbers. -/
theorem orderFreeBetti_eq_of_equiv {ι : Type u} {κ : Type w}
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (e : ι ≃ κ) (he : ∀ σ : Finset ι, σ.map e.toEmbedding ∈ L ↔ σ ∈ K)
    (𝔽 : Type v) [DivisionRing 𝔽] (k : ℕ) :
    orderFreeBetti K 𝔽 k = orderFreeBetti L 𝔽 k := by
  cases k with
  | zero =>
    classical
    let ordK : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    let ordL : LinearOrder κ := IsWellOrder.linearOrder WellOrderingRel
    have hadj : ∀ u v : ι, K.oneSkeleton.Adj u v ↔ L.oneSkeleton.Adj (e u) (e v) := fun u v ↦ by
      rw [AbstractSimplicialComplex.oneSkeleton_adj, AbstractSimplicialComplex.oneSkeleton_adj,
        e.injective.ne_iff]
      have hpair : ({u, v} : Finset ι).map e.toEmbedding = {e u, e v} := by ext x; simp
      rw [← hpair, he]
    let eG : K.oneSkeleton ≃g L.oneSkeleton := ⟨e, fun {u v} ↦ (hadj u v).symm⟩
    let eComp : K.oneSkeleton.ConnectedComponent ≃ L.oneSkeleton.ConnectedComponent :=
      { toFun := SimpleGraph.ConnectedComponent.map eG.toHom
        invFun := SimpleGraph.ConnectedComponent.map eG.symm.toHom
        left_inv := fun C ↦ by
          rw [SimpleGraph.ConnectedComponent.map_comp]
          have hid : eG.symm.toHom.comp eG.toHom = SimpleGraph.Hom.id := by
            ext x; exact eG.symm_apply_apply x
          rw [hid, SimpleGraph.ConnectedComponent.map_id]
        right_inv := fun D ↦ by
          rw [SimpleGraph.ConnectedComponent.map_comp]
          have hid : eG.toHom.comp eG.symm.toHom = SimpleGraph.Hom.id := by
            ext y; exact eG.apply_symm_apply y
          rw [hid, SimpleGraph.ConnectedComponent.map_id] }
    let eK : (@AbstractSimplicialComplex.SimplicialHomology ι ordK K 𝔽 _) 0 ≃ₗ[𝔽]
        (K.oneSkeleton.ConnectedComponent →₀ 𝔽) :=
      @AbstractSimplicialComplex.simplicialHomologyZeroLinearEquiv ι ordK K 𝔽 _
    let eL : (@AbstractSimplicialComplex.SimplicialHomology κ ordL L 𝔽 _) 0 ≃ₗ[𝔽]
        (L.oneSkeleton.ConnectedComponent →₀ 𝔽) :=
      @AbstractSimplicialComplex.simplicialHomologyZeroLinearEquiv κ ordL L 𝔽 _
    let eFin : (K.oneSkeleton.ConnectedComponent →₀ 𝔽) ≃ₗ[𝔽]
        (L.oneSkeleton.ConnectedComponent →₀ 𝔽) :=
      Finsupp.domLCongr eComp
    rw [orderFreeBetti_def, orderFreeBetti_def,
      @AbstractSimplicialComplex.bettiNumber_def ι ordK K 𝔽 _ 0,
      @AbstractSimplicialComplex.bettiNumber_def κ ordL L 𝔽 _ 0,
      (eK.trans (eFin.trans eL.symm)).finrank_eq]
  | succ m =>
    rw [orderFreeBetti_succ, orderFreeBetti_succ]
    exact AbstractSimplicialComplex.orderFreeReducedBetti_eq_of_equiv e he 𝔽 (m + 1)

/-- Every cone on a finite vertex type has `β_0 = 1` and `β_k = 0` for `k ≥ 1`. -/
theorem orderFreeBetti_eq_of_cone {ι : Type u} [DecidableEq ι] [Finite ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] {v₀ : ι}
    (hv₀ : ∀ σ ∈ K, insert v₀ σ ∈ K) (k : ℕ) :
    orderFreeBetti K 𝔽 k = if k = 0 then 1 else 0 := by
  have : Nonempty ι := ⟨v₀⟩
  cases k with
  | zero =>
    have h0 := K.orderFreeReducedBetti_eq_zero_of_cone 𝔽 hv₀ 0
    have h1 := orderFreeBetti_zero_add_one K 𝔽
    rw [h0, zero_add] at h1
    simp [h1.symm]
  | succ m =>
    rw [orderFreeBetti_succ, K.orderFreeReducedBetti_eq_zero_of_cone 𝔽 hv₀ (m + 1)]
    simp

end OrderFreeBetti

section SubcomplexChainInclusion

open AbstractSimplicialComplex

universe u v

variable {ι : Type u}

private def subcomplexCellEmb {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (n : ℕ) :
    K.RealizationCell n ↪ L.RealizationCell n where
  toFun c := ⟨⟨c.1.1, hKL c.1.2⟩, c.2⟩
  inj' _ _ h := RealizationCell.ext (congrArg (fun d : L.RealizationCell n ↦ d.1.1) h)

private noncomputable def subcomplexAugChainMap {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (R : Type v) [Semiring R] :
    (m : ℕ) → K.AugmentedChain R m →ₗ[R] L.AugmentedChain R m
  | 0 => LinearMap.id
  | n + 1 => Finsupp.lmapDomain R R (subcomplexCellEmb hKL n)

private lemma subcomplexAugChainMap_injective {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (R : Type v) [Semiring R] :
    (m : ℕ) → Function.Injective (subcomplexAugChainMap hKL R m)
  | 0 => Function.injective_id
  | n + 1 => Finsupp.mapDomain_injective (subcomplexCellEmb hKL n).injective

private lemma subcomplexCellEmb_vertexEmbedding [LinearOrder ι]
    {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (n : ℕ) (c : K.RealizationCell n) :
    ⇑(subcomplexCellEmb hKL n c).vertexEmbedding = c.vertexEmbedding := by
  refine ((subcomplexCellEmb hKL n c).strictMono_vertexEmbedding.range_inj_of_wellFoundedLT
    c.strictMono_vertexEmbedding).mp (Set.ext fun y ↦ ?_)
  rw [Set.mem_range, Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    have hmem : (subcomplexCellEmb hKL n c).vertexEmbedding j ∈
        (subcomplexCellEmb hKL n c).1.1 :=
      (subcomplexCellEmb hKL n c).vertexEmbedding_mem j
    change (subcomplexCellEmb hKL n c).vertexEmbedding j ∈ c.1.1 at hmem
    rw [← c.image_vertexEmbedding, Finset.mem_image] at hmem
    obtain ⟨k, -, hk⟩ := hmem
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    have hmem : c.vertexEmbedding k ∈ (subcomplexCellEmb hKL n c).1.1 :=
      c.vertexEmbedding_mem k
    rw [← (subcomplexCellEmb hKL n c).image_vertexEmbedding, Finset.mem_image] at hmem
    obtain ⟨j, -, hj⟩ := hmem
    exact ⟨j, hj⟩

private lemma subcomplexCellEmb_face [LinearOrder ι] {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (n : ℕ) (c : K.RealizationCell (n + 1)) (j : Fin (n + 2)) :
    (subcomplexCellEmb hKL (n + 1) c).face j = subcomplexCellEmb hKL n (c.face j) := by
  apply RealizationCell.ext
  rw [RealizationCell.face_val]
  change (subcomplexCellEmb hKL (n + 1) c).1.1.erase
      ((subcomplexCellEmb hKL (n + 1) c).vertexEmbedding j) =
    (c.face j).1.1
  rw [RealizationCell.face_val, subcomplexCellEmb_vertexEmbedding]
  rfl

private lemma subcomplexAugChainMap_boundary [LinearOrder ι] {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (R : Type v) [Ring R] (m : ℕ) (x : K.AugmentedChain R (m + 1)) :
    subcomplexAugChainMap hKL R m (K.augmentedChainBoundary R m x) =
      L.augmentedChainBoundary R m (subcomplexAugChainMap hKL R (m + 1) x) := by
  have hcomp :
      (subcomplexAugChainMap hKL R m).comp (K.augmentedChainBoundary R m) =
        (L.augmentedChainBoundary R m).comp (subcomplexAugChainMap hKL R (m + 1)) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
    cases m with
    | zero =>
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, subcomplexAugChainMap,
        LinearMap.id_apply, augmentedChainBoundary_zero, Finsupp.linearCombination_single,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    | succ k =>
      let c' : K.RealizationCell (k + 1) := c
      change subcomplexAugChainMap hKL R (k + 1)
          (TauCeti.OrderedSimplicialChain.boundary R k (Finsupp.single c' 1)) =
        TauCeti.OrderedSimplicialChain.boundary R k
          (Finsupp.mapDomain (subcomplexCellEmb hKL (k + 1)) (Finsupp.single c' 1))
      rw [TauCeti.OrderedSimplicialChain.boundary_single, Finsupp.mapDomain_single,
        TauCeti.OrderedSimplicialChain.boundary_single, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul]
        change (-1 : R) ^ (j : ℕ) • Finsupp.mapDomain (subcomplexCellEmb hKL k)
            (Finsupp.single (c'.face j) 1) =
          (-1 : R) ^ (j : ℕ) • Finsupp.single ((subcomplexCellEmb hKL (k + 1) c').face j) 1
        rw [Finsupp.mapDomain_single, subcomplexCellEmb_face]
  exact LinearMap.congr_fun hcomp x

private lemma ker_subcomplex_finrank_le [LinearOrder ι] {K L : AbstractSimplicialComplex ι}
    (hKL : K ≤ L) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ)
    [Finite (L.RealizationCell d)] :
    Module.finrank 𝔽 (LinearMap.ker (K.augmentedChainBoundary 𝔽 d)) ≤
      Module.finrank 𝔽 (LinearMap.ker (L.augmentedChainBoundary 𝔽 d)) := by
  have : Module.Finite 𝔽 (L.AugmentedChain 𝔽 (d + 1)) :=
    Module.finite_finsupp_self_iff.mpr (Or.inr ‹_›)
  let φ : LinearMap.ker (K.augmentedChainBoundary 𝔽 d) →ₗ[𝔽]
      LinearMap.ker (L.augmentedChainBoundary 𝔽 d) :=
    { toFun := fun x ↦ ⟨subcomplexAugChainMap hKL 𝔽 (d + 1) x.1, LinearMap.mem_ker.mpr (by
        rw [← subcomplexAugChainMap_boundary, LinearMap.mem_ker.mp x.2, map_zero])⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext
    (subcomplexAugChainMap_injective hKL 𝔽 (d + 1) (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hφ_inj

end SubcomplexChainInclusion

section SkeletonHomologyAndRigidity

open AbstractSimplicialComplex

universe u v

variable {ι : Type u}

private lemma cellEquiv_skeleton_top_of_le (d : ℕ) {k : ℕ} (hk : k ≤ d) :
    Function.Bijective
      (subcomplexCellEmb (AbstractSimplicialComplex.skeleton_le
        (⊤ : AbstractSimplicialComplex ι) d) k) := by
  refine ⟨(subcomplexCellEmb _ k).injective, fun c ↦ ?_⟩
  have hmem : c.1.1 ∈ (⊤ : AbstractSimplicialComplex ι).skeleton d :=
    AbstractSimplicialComplex.mem_skeleton.mpr ⟨c.1.2, by rw [c.2]; omega⟩
  exact ⟨⟨⟨c.1.1, hmem⟩, c.2⟩, RealizationCell.ext rfl⟩

private noncomputable def augChainEquiv_skeleton_top_of_le (𝔽 : Type v) [Semiring 𝔽]
    (d : ℕ) {m : ℕ} (hm : m ≤ d + 1) :
    ((⊤ : AbstractSimplicialComplex ι).skeleton d).AugmentedChain 𝔽 m ≃ₗ[𝔽]
      (⊤ : AbstractSimplicialComplex ι).AugmentedChain 𝔽 m :=
  match m with
  | 0 => LinearEquiv.refl 𝔽 _
  | k + 1 => Finsupp.mapDomain.linearEquiv 𝔽 𝔽
      (Equiv.ofBijective _ (cellEquiv_skeleton_top_of_le d (by omega)))

private lemma augChainEquiv_skeleton_top_of_le_apply (𝔽 : Type v) [Semiring 𝔽]
    (d : ℕ) {m : ℕ} (hm : m ≤ d + 1)
    (x : ((⊤ : AbstractSimplicialComplex ι).skeleton d).AugmentedChain 𝔽 m) :
    augChainEquiv_skeleton_top_of_le 𝔽 d hm x =
      subcomplexAugChainMap
        (AbstractSimplicialComplex.skeleton_le (⊤ : AbstractSimplicialComplex ι) d) 𝔽 m x := by
  cases m with
  | zero => rfl
  | succ k =>
    change (Finsupp.mapDomain.linearEquiv 𝔽 𝔽 _) x = _
    rw [Finsupp.mapDomain.coe_linearEquiv]
    rfl

private lemma reducedBettiNumber_top_skeleton_eq_top_of_lt [LinearOrder ι]
    (𝔽 : Type v) [DivisionRing 𝔽] {d k : ℕ} (hk : k < d) :
    ((⊤ : AbstractSimplicialComplex ι).skeleton d).reducedBettiNumber 𝔽 k =
      (⊤ : AbstractSimplicialComplex ι).reducedBettiNumber 𝔽 k := by
  let S := (⊤ : AbstractSimplicialComplex ι).skeleton d
  let T := (⊤ : AbstractSimplicialComplex ι)
  let hST : S ≤ T := AbstractSimplicialComplex.skeleton_le T d
  let c0 : S.AugmentedChain 𝔽 k ≃ₗ[𝔽] T.AugmentedChain 𝔽 k :=
    augChainEquiv_skeleton_top_of_le 𝔽 d (by omega)
  let c1 : S.AugmentedChain 𝔽 (k + 1) ≃ₗ[𝔽] T.AugmentedChain 𝔽 (k + 1) :=
    augChainEquiv_skeleton_top_of_le 𝔽 d (by omega)
  let c2 : S.AugmentedChain 𝔽 (k + 2) ≃ₗ[𝔽] T.AugmentedChain 𝔽 (k + 2) :=
    augChainEquiv_skeleton_top_of_le 𝔽 d (by omega)
  have hc0 : ∀ x, c0 x = subcomplexAugChainMap hST 𝔽 k x :=
    augChainEquiv_skeleton_top_of_le_apply 𝔽 d (by omega)
  have hc1 : ∀ x, c1 x = subcomplexAugChainMap hST 𝔽 (k + 1) x :=
    augChainEquiv_skeleton_top_of_le_apply 𝔽 d (by omega)
  have hc2 : ∀ x, c2 x = subcomplexAugChainMap hST 𝔽 (k + 2) x :=
    augChainEquiv_skeleton_top_of_le_apply 𝔽 d (by omega)
  have hbd_k (x : S.AugmentedChain 𝔽 (k + 1)) :
      c0 (S.augmentedChainBoundary 𝔽 k x) = T.augmentedChainBoundary 𝔽 k (c1 x) := by
    rw [hc0, hc1, subcomplexAugChainMap_boundary]
  have hbd_k1 (x : S.AugmentedChain 𝔽 (k + 2)) :
      c1 (S.augmentedChainBoundary 𝔽 (k + 1) x) = T.augmentedChainBoundary 𝔽 (k + 1) (c2 x) := by
    rw [hc1, hc2, subcomplexAugChainMap_boundary]
  let fK : LinearMap.ker (S.augmentedChainBoundary 𝔽 k) ≃ₗ[𝔽]
      LinearMap.ker (T.augmentedChainBoundary 𝔽 k) :=
    { toFun := fun x ↦ ⟨c1 x.1, LinearMap.mem_ker.mpr (by
        rw [← hbd_k, LinearMap.mem_ker.mp x.2, map_zero])⟩
      invFun := fun y ↦ ⟨c1.symm y.1, LinearMap.mem_ker.mpr (by
        apply c0.injective
        rw [map_zero, hbd_k, c1.apply_symm_apply]
        exact LinearMap.mem_ker.mp y.2)⟩
      left_inv := fun x ↦ Subtype.ext (c1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (c1.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add c1 _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul c1 _ _) }
  let BS : Submodule 𝔽 (LinearMap.ker (S.augmentedChainBoundary 𝔽 k)) :=
    (LinearMap.range (S.augmentedChainBoundary 𝔽 (k + 1))).comap
      (LinearMap.ker (S.augmentedChainBoundary 𝔽 k)).subtype
  let BT : Submodule 𝔽 (LinearMap.ker (T.augmentedChainBoundary 𝔽 k)) :=
    (LinearMap.range (T.augmentedChainBoundary 𝔽 (k + 1))).comap
      (LinearMap.ker (T.augmentedChainBoundary 𝔽 k)).subtype
  let eQ : (LinearMap.ker (S.augmentedChainBoundary 𝔽 k) ⧸ BS) ≃ₗ[𝔽]
      (LinearMap.ker (T.augmentedChainBoundary 𝔽 k) ⧸ BT) :=
    Submodule.Quotient.equiv BS BT fK (by
      ext ⟨y, hy⟩
      simp only [BS, BT, Submodule.mem_map, Submodule.mem_comap, LinearMap.mem_range,
        Submodule.coe_subtype, fK, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        refine ⟨c2 w, ?_⟩
        have hxy' : c1 x = y := congrArg Subtype.val hxy
        rw [← hbd_k1, hw, hxy']
      · rintro ⟨u, hu⟩
        refine ⟨⟨c1.symm y, LinearMap.mem_ker.mpr (by
            apply c0.injective
            rw [map_zero, hbd_k, c1.apply_symm_apply]
            exact LinearMap.mem_ker.mp hy)⟩,
          ⟨c2.symm u, c1.injective (by
            rw [hbd_k1, c2.apply_symm_apply, c1.apply_symm_apply, hu])⟩,
          Subtype.ext (c1.apply_symm_apply y)⟩)
  rw [AbstractSimplicialComplex.reducedBettiNumber_def,
    AbstractSimplicialComplex.reducedBettiNumber_def]
  exact ((S.reducedSimplicialHomologyEquivQuotient 𝔽 k).trans
    (eQ.trans (T.reducedSimplicialHomologyEquivQuotient 𝔽 k).symm)).finrank_eq

/-- Every `d`-skeleton `(⊤).skeleton d` on a nonempty finite vertex type `ι` has reduced Betti
numbers concentrated in degree `d` and equal to `\binom{|ι| - 1}{d + 1}`. -/
theorem orderFreeReducedBetti_top_skeleton [Fintype ι] [Nonempty ι]
    (𝔽 : Type v) [DivisionRing 𝔽] (d k : ℕ) :
    ((⊤ : AbstractSimplicialComplex ι).skeleton d).orderFreeReducedBetti 𝔽 k =
      if k = d then (Fintype.card ι - 1).choose (d + 1) else 0 := by
  classical
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let S := (⊤ : AbstractSimplicialComplex ι).skeleton d
  have hd_bound : ∀ σ ∈ S, σ.card ≤ d + 1 := fun σ hσ ↦
    (AbstractSimplicialComplex.mem_skeleton.mp hσ).2
  have hlt_zero : ∀ m < d, S.orderFreeReducedBetti 𝔽 m = 0 := by
    intro m hm
    rw [AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      reducedBettiNumber_top_skeleton_eq_top_of_lt 𝔽 hm]
    obtain ⟨v₀⟩ := ‹Nonempty ι›
    exact AbstractSimplicialComplex.reducedBettiNumber_eq_zero_of_cone
      (⊤ : AbstractSimplicialComplex ι) 𝔽 (v₀ := v₀)
      (fun _ _ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)) m
  have hgt_zero : ∀ m, d < m → S.orderFreeReducedBetti 𝔽 m = 0 := by
    intro m hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
      AbstractSimplicialComplex.reducedBettiNumber_succ _ 𝔽 n]
    exact AbstractSimplicialComplex.bettiNumber_eq_zero_of_bound 𝔽 hd_bound (by omega)
  by_cases hkd : k = d
  · subst hkd
    have hSfin : S.faces.Finite := Set.toFinite _
    have : Finite (TauCeti.SetLike.Face S) := hSfin
    have hfc : ∀ m ≤ k, S.faceCount m = (Fintype.card ι).choose (m + 1) := by
      intro m hm
      rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
      have heq : {σ : Finset ι | σ ∈ S.toPreAbstractSimplicialComplex ∧ σ.card = m + 1} =
          ((Finset.univ : Finset ι).powersetCard (m + 1) : Set (Finset ι)) := by
        ext σ
        rw [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          Finset.mem_coe, Finset.mem_powersetCard]
        dsimp only [S]
        rw [AbstractSimplicialComplex.mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff]
        exact ⟨fun ⟨_, hc⟩ ↦ ⟨Finset.subset_univ _, hc⟩,
          fun ⟨_, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), by omega⟩, hc⟩⟩
      rw [heq, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ]
    have hchi1 := S.reducedEulerChar_eq_sum_orderFreeReducedBetti 𝔽 hd_bound
    have hsum1 : ∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ m * (S.orderFreeReducedBetti 𝔽 m : ℤ) =
        (-1 : ℤ) ^ k * (S.orderFreeReducedBetti 𝔽 k : ℤ) := by
      rw [Finset.sum_eq_single k]
      · intro m hm hmk
        have hlt : m < k := by rw [Finset.mem_range] at hm; omega
        rw [hlt_zero m hlt, Nat.cast_zero, mul_zero]
      · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
    have hchi2 : S.reducedEulerChar =
        (-1 : ℤ) ^ k * ((Fintype.card ι - 1).choose (k + 1) : ℤ) := by
      rw [S.reducedEulerChar_eq_sub_one, S.eulerChar_eq_sum_faceCount hSfin hd_bound]
      have hfc_sum : ∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ m * (S.faceCount m : ℤ) =
          ∑ m ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ m * ((Fintype.card ι).choose (m + 1) : ℤ) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [hfc m (by rw [Finset.mem_range] at hm; omega)]
      have halt := alternating_sum_choose (Fintype.card_pos (α := ι)) (k + 1)
      rw [Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at halt
      have hsub : ∑ m ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (m + 1) * ((Fintype.card ι).choose (m + 1) : ℤ) =
          - ∑ m ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ m * ((Fintype.card ι).choose (m + 1) : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
      rw [hsub] at halt
      rw [hfc_sum]
      have hpow : (-1 : ℤ) ^ (k + 1) = -(-1 : ℤ) ^ k := by rw [pow_succ]; ring
      rw [hpow, neg_mul] at halt
      linarith
    rw [hsum1] at hchi1
    have hZ : (S.orderFreeReducedBetti 𝔽 k : ℤ) = ((Fintype.card ι - 1).choose (k + 1) : ℤ) :=
      mul_left_cancel₀ (pow_ne_zero k (by decide : (-1 : ℤ) ≠ 0)) (hchi1.symm.trans hchi2)
    simpa using Int.ofNat.inj hZ
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkd)]
    rcases lt_or_gt_of_ne hkd with hlt | hgt
    · exact hlt_zero k hlt
    · exact hgt_zero k hgt

private lemma finrank_ker_top_eq_choose [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    Module.finrank 𝔽
        (LinearMap.ker ((⊤ : AbstractSimplicialComplex ι).augmentedChainBoundary 𝔽 d)) =
      (Fintype.card ι - 1).choose (d + 1) := by
  let S := (⊤ : AbstractSimplicialComplex ι).skeleton d
  let T := (⊤ : AbstractSimplicialComplex ι)
  let hST : S ≤ T := AbstractSimplicialComplex.skeleton_le T d
  let c0 : S.AugmentedChain 𝔽 d ≃ₗ[𝔽] T.AugmentedChain 𝔽 d :=
    augChainEquiv_skeleton_top_of_le 𝔽 d (by omega)
  let c1 : S.AugmentedChain 𝔽 (d + 1) ≃ₗ[𝔽] T.AugmentedChain 𝔽 (d + 1) :=
    augChainEquiv_skeleton_top_of_le 𝔽 d (by omega)
  have hc0 : ∀ x, c0 x = subcomplexAugChainMap hST 𝔽 d x :=
    augChainEquiv_skeleton_top_of_le_apply 𝔽 d (by omega)
  have hc1 : ∀ x, c1 x = subcomplexAugChainMap hST 𝔽 (d + 1) x :=
    augChainEquiv_skeleton_top_of_le_apply 𝔽 d (by omega)
  have hbd_d (x : S.AugmentedChain 𝔽 (d + 1)) :
      c0 (S.augmentedChainBoundary 𝔽 d x) = T.augmentedChainBoundary 𝔽 d (c1 x) := by
    rw [hc0, hc1, subcomplexAugChainMap_boundary]
  let fK : LinearMap.ker (S.augmentedChainBoundary 𝔽 d) ≃ₗ[𝔽]
      LinearMap.ker (T.augmentedChainBoundary 𝔽 d) :=
    { toFun := fun x ↦ ⟨c1 x.1, LinearMap.mem_ker.mpr (by
        rw [← hbd_d, LinearMap.mem_ker.mp x.2, map_zero])⟩
      invFun := fun y ↦ ⟨c1.symm y.1, LinearMap.mem_ker.mpr (by
        apply c0.injective
        rw [map_zero, hbd_d, c1.apply_symm_apply]
        exact LinearMap.mem_ker.mp y.2)⟩
      left_inv := fun x ↦ Subtype.ext (c1.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (c1.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add c1 _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul c1 _ _) }
  have hempty : IsEmpty (S.RealizationCell (d + 1)) := ⟨fun c ↦ by
    have hle := (AbstractSimplicialComplex.mem_skeleton.mp c.1.2).2
    have hcard := c.2
    omega⟩
  have hsub : Subsingleton (S.AugmentedChain 𝔽 (d + 2)) := inferInstance
  have hbot : (LinearMap.range (S.augmentedChainBoundary 𝔽 (d + 1))).comap
      (LinearMap.ker (S.augmentedChainBoundary 𝔽 d)).subtype = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨z, hz⟩ ⟨w, hw⟩
    rw [Subsingleton.elim w 0, map_zero] at hw
    exact Subtype.ext hw.symm
  let eQuot : S.ReducedSimplicialHomology 𝔽 d ≃ₗ[𝔽]
      LinearMap.ker (S.augmentedChainBoundary 𝔽 d) :=
    (S.reducedSimplicialHomologyEquivQuotient 𝔽 d).trans
      (Submodule.quotEquivOfEqBot _ hbot)
  have htop_rank := (eQuot.trans fK).finrank_eq
  rw [← AbstractSimplicialComplex.reducedBettiNumber_def,
    ← AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber,
    orderFreeReducedBetti_top_skeleton, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at htop_rank
  exact htop_rank.symm

/-- Universal upper bound: every abstract simplicial complex on `ι` satisfies
`\tilde{β}_d(K; 𝔽) ≤ \binom{|ι| - 1}{d + 1}`. -/
theorem reducedBettiNumber_le_choose [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (K : AbstractSimplicialComplex ι) (𝔽 : Type v) [DivisionRing 𝔽] (d : ℕ) :
    K.reducedBettiNumber 𝔽 d ≤ (Fintype.card ι - 1).choose (d + 1) := by
  have hfinT : Finite ((⊤ : AbstractSimplicialComplex ι).RealizationCell d) :=
    AbstractSimplicialComplex.finite_realizationCell_of_finite (Set.toFinite _)
  have hfinK : Finite (K.RealizationCell d) :=
    AbstractSimplicialComplex.finite_realizationCell_of_finite (Set.toFinite _)
  have : Module.Finite 𝔽 (K.AugmentedChain 𝔽 (d + 1)) :=
    Module.finite_finsupp_self_iff.mpr (Or.inr hfinK)
  let kerK := LinearMap.ker (K.augmentedChainBoundary 𝔽 d)
  let Bsub : Submodule 𝔽 kerK :=
    (LinearMap.range (K.augmentedChainBoundary 𝔽 (d + 1))).comap kerK.subtype
  have hq := Submodule.finrank_quotient_add_finrank Bsub
  have hker := ker_subcomplex_finrank_le (le_top : K ≤ ⊤) 𝔽 d
  rw [finrank_ker_top_eq_choose] at hker
  change Module.finrank 𝔽 kerK ≤ (Fintype.card ι - 1).choose (d + 1) at hker
  have hbet : K.reducedBettiNumber 𝔽 d = Module.finrank 𝔽 (kerK ⧸ Bsub) :=
    (K.reducedSimplicialHomologyEquivQuotient 𝔽 d).finrank_eq
  omega

/-- Rigidity theorem for `d`-skeleta: if `d + 2 ≤ |ι|` and `K.reducedBettiNumber 𝔽 d` attains
the upper bound `\binom{|ι| - 1}{d + 1}`, then `K = (⊤).skeleton d`. -/
theorem eq_skeleton_of_reducedBettiNumber_eq_choose [LinearOrder ι] [Fintype ι] [Nonempty ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hd : d + 2 ≤ Fintype.card ι)
    (hbet : K.reducedBettiNumber 𝔽 d = (Fintype.card ι - 1).choose (d + 1)) :
    K = (⊤ : AbstractSimplicialComplex ι).skeleton d := by
  have hfinT : Finite ((⊤ : AbstractSimplicialComplex ι).RealizationCell d) :=
    AbstractSimplicialComplex.finite_realizationCell_of_finite (Set.toFinite _)
  have hfinK : Finite (K.RealizationCell d) :=
    AbstractSimplicialComplex.finite_realizationCell_of_finite (Set.toFinite _)
  have : Module.Finite 𝔽 (K.AugmentedChain 𝔽 (d + 1)) :=
    Module.finite_finsupp_self_iff.mpr (Or.inr hfinK)
  have : Module.Finite 𝔽 ((⊤ : AbstractSimplicialComplex ι).AugmentedChain 𝔽 (d + 1)) :=
    Module.finite_finsupp_self_iff.mpr (Or.inr hfinT)
  let kerK := LinearMap.ker (K.augmentedChainBoundary 𝔽 d)
  let kerT := LinearMap.ker ((⊤ : AbstractSimplicialComplex ι).augmentedChainBoundary 𝔽 d)
  let Bsub : Submodule 𝔽 kerK :=
    (LinearMap.range (K.augmentedChainBoundary 𝔽 (d + 1))).comap kerK.subtype
  have hq := Submodule.finrank_quotient_add_finrank Bsub
  have hker_le := ker_subcomplex_finrank_le (le_top : K ≤ ⊤) 𝔽 d
  rw [finrank_ker_top_eq_choose] at hker_le
  change Module.finrank 𝔽 kerK ≤ (Fintype.card ι - 1).choose (d + 1) at hker_le
  have hbet_eq : K.reducedBettiNumber 𝔽 d = Module.finrank 𝔽 (kerK ⧸ Bsub) :=
    (K.reducedSimplicialHomologyEquivQuotient 𝔽 d).finrank_eq
  have hBzero : Module.finrank 𝔽 Bsub = 0 := by omega
  have hker_eq : Module.finrank 𝔽 kerK = Module.finrank 𝔽 kerT := by
    change Module.finrank 𝔽 kerK = Module.finrank 𝔽
      (LinearMap.ker ((⊤ : AbstractSimplicialComplex ι).augmentedChainBoundary 𝔽 d))
    rw [finrank_ker_top_eq_choose]
    omega
  have hBbot : Bsub = ⊥ := Submodule.finrank_eq_zero.mp hBzero
  have him_bot : LinearMap.range (K.augmentedChainBoundary 𝔽 (d + 1)) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨w, rfl⟩
    have hw_ker : K.augmentedChainBoundary 𝔽 (d + 1) w ∈ kerK := by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, K.augmentedChainBoundary_comp 𝔽 d,
        LinearMap.zero_apply]
    have hmemB : (⟨K.augmentedChainBoundary 𝔽 (d + 1) w, hw_ker⟩ : kerK) ∈ Bsub :=
      ⟨w, rfl⟩
    rw [hBbot] at hmemB
    exact congrArg Subtype.val hmemB
  have hle_skel : ∀ σ ∈ K, σ.card ≤ d + 1 := by
    intro σ hσ
    by_contra hgt
    obtain ⟨τ, hτσ, hτc⟩ := Finset.exists_subset_card_eq (by omega : d + 2 ≤ σ.card)
    have hτK : τ ∈ K := K.isRelLowerSet_faces.mem_of_le hσ hτσ (Finset.card_pos.mp (by omega))
    let cτ : K.RealizationCell (d + 1) := ⟨⟨τ, hτK⟩, by omega⟩
    have hbd0 : K.augmentedChainBoundary 𝔽 (d + 1) (Finsupp.single cτ 1) = 0 := by
      have hmem : K.augmentedChainBoundary 𝔽 (d + 1) (Finsupp.single cτ 1) ∈
          LinearMap.range (K.augmentedChainBoundary 𝔽 (d + 1)) := ⟨_, rfl⟩
      rw [him_bot] at hmem
      exact hmem
    have heval := congrArg (fun f : K.AugmentedChain 𝔽 (d + 1) ↦ f (cτ.face 0)) hbd0
    rw [AbstractSimplicialComplex.augmentedChainBoundary_succ,
      TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Fin.val_zero, pow_zero] at heval
    exact one_ne_zero heval
  let φ : kerK →ₗ[𝔽] kerT :=
    { toFun := fun x ↦ ⟨subcomplexAugChainMap (le_top : K ≤ ⊤) 𝔽 (d + 1) x.1,
        LinearMap.mem_ker.mpr (by
          rw [← subcomplexAugChainMap_boundary, LinearMap.mem_ker.mp x.2, map_zero])⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext
    (subcomplexAugChainMap_injective (le_top : K ≤ ⊤) 𝔽 (d + 1) (congrArg Subtype.val h))
  have hrange_fin : Module.finrank 𝔽 (LinearMap.range φ) = Module.finrank 𝔽 kerT := by
    rw [(LinearEquiv.ofInjective φ hφ_inj).symm.finrank_eq, hker_eq]
  have hrange_top : LinearMap.range φ = ⊤ := Submodule.eq_top_of_finrank_eq hrange_fin
  have hcard_mem : ∀ σ : Finset ι, σ.card = d + 1 → σ ∈ K := by
    intro σ hσc
    have hlt_univ : σ.card < Fintype.card ι := by omega
    have hne_univ : σ ≠ Finset.univ := fun heq ↦ by
      rw [heq, Finset.card_univ] at hlt_univ
      exact lt_irrefl _ hlt_univ
    obtain ⟨v, _, hvσ⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne_univ)
    let τ := insert v σ
    have hτc : τ.card = d + 2 := by rw [Finset.card_insert_of_notMem hvσ, hσc]
    have hσT : σ ∈ (⊤ : AbstractSimplicialComplex ι) :=
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.card_pos.mp (by omega))
    have hτT : τ ∈ (⊤ : AbstractSimplicialComplex ι) :=
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty v σ)
    let cσ : (⊤ : AbstractSimplicialComplex ι).RealizationCell d := ⟨⟨σ, hσT⟩, hσc⟩
    let cτ : (⊤ : AbstractSimplicialComplex ι).RealizationCell (d + 1) := ⟨⟨τ, hτT⟩, by omega⟩
    obtain ⟨j, hj⟩ := (cτ.exists_face_eq_iff_subset cσ).mpr (Finset.subset_insert v σ)
    let z : (⊤ : AbstractSimplicialComplex ι).AugmentedChain 𝔽 (d + 1) :=
      (⊤ : AbstractSimplicialComplex ι).augmentedChainBoundary 𝔽 (d + 1) (Finsupp.single cτ 1)
    have hz_ker : z ∈ kerT := by
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun
        ((⊤ : AbstractSimplicialComplex ι).augmentedChainBoundary_comp 𝔽 d) (Finsupp.single cτ 1)
    have hmem_range : (⟨z, hz_ker⟩ : kerT) ∈ LinearMap.range φ := hrange_top ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := hmem_range
    have hyz : Finsupp.mapDomain (subcomplexCellEmb (le_top : K ≤ ⊤) d) y.1 = z :=
      congrArg Subtype.val hy
    by_contra hσK
    have hcσ_notin : cσ ∉ Set.range (subcomplexCellEmb (le_top : K ≤ ⊤) d) := by
      rintro ⟨c, hc⟩
      have hce : c.1.1 = σ := congrArg (fun d ↦ d.1.1) hc
      exact hσK (hce ▸ c.1.2)
    have hsupp : cσ ∉ (Finsupp.mapDomain (subcomplexCellEmb (le_top : K ≤ ⊤) d) y.1).support := by
      rw [Finsupp.support_mapDomain_embedding, Finset.mem_map]
      rintro ⟨c, _, hc⟩
      exact hcσ_notin ⟨c, hc⟩
    have hval0 : z cσ = 0 := by
      rw [← hyz]
      exact Finsupp.notMem_support_iff.mp hsupp
    have hval_nz : z cσ ≠ 0 := by
      change ((⊤ : AbstractSimplicialComplex ι).augmentedChainBoundary 𝔽 (d + 1)
        (Finsupp.single cτ 1)) cσ ≠ 0
      rw [AbstractSimplicialComplex.augmentedChainBoundary_succ,
        TauCeti.OrderedSimplicialChain.boundary_single_one, ← hj,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
      exact pow_ne_zero _ (by simp : (-1 : 𝔽) ≠ 0)
    exact hval_nz hval0
  apply AbstractSimplicialComplex.toPreAbstractSimplicialComplex_injective
  refine SetLike.ext fun η ↦ ?_
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_skeleton, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  constructor
  · intro hη
    exact ⟨(K.isRelLowerSet_faces hη).1, hle_skel η hη⟩
  · rintro ⟨hηne, hηc⟩
    obtain ⟨σ, hησ, hσc⟩ := Finset.exists_superset_card_eq hηc (by omega : d + 1 ≤ Fintype.card ι)
    exact K.isRelLowerSet_faces.mem_of_le (hcard_mem σ hσc) hησ hηne

/-- Order-free single-degree characterization of `(⊤).skeleton d` when `d + 2 ≤ |ι|`:
`K.orderFreeReducedBetti 𝔽 d = \binom{|ι| - 1}{d + 1}` holds iff `K = (⊤).skeleton d`. -/
theorem orderFreeReducedBetti_eq_choose_iff_eq_skeleton [Fintype ι] [Nonempty ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type v) [DivisionRing 𝔽] {d : ℕ}
    (hd : d + 2 ≤ Fintype.card ι) :
    K.orderFreeReducedBetti 𝔽 d = (Fintype.card ι - 1).choose (d + 1) ↔
      K = (⊤ : AbstractSimplicialComplex ι).skeleton d := by
  constructor
  · intro hbet
    classical
    let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    rw [AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber] at hbet
    exact eq_skeleton_of_reducedBettiNumber_eq_choose 𝔽 hd hbet
  · rintro rfl
    simp [orderFreeReducedBetti_top_skeleton (ι := ι) 𝔽 d d]

end SkeletonHomologyAndRigidity

end Papers.arxiv_2503_12578
