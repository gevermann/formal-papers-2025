module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haran Mouli, "The Index Problem for
   Subgroup Intersections", arXiv:2511.22750, https://arxiv.org/abs/2511.22750. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22750.Defs
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.IsPrimePow
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Papers.arxiv_2511_22750.CosetGraph

/-!
# Geometric Triples from Complementary Subspaces

This module formalizes Proposition `\label{prop: Geometric triples}` from Section 3 of
`arXiv:2511.22750` under standard Lean axioms: for every prime power `q` and integers `0 < d < n`,
the triple `(\binom{n}{d}_q, \binom{n}{d}_q, q^{d(n-d)} \binom{n}{d}_q)` is index-realizable.

Following the paper's proof, we construct the bipartite graph whose two parts consist of the
`d`-dimensional and `(n - d)`-dimensional subspaces of `F^n` over a finite field `F` of
cardinality `q`, with adjacency given by complementary subspaces (`IsCompl h k`). Using subspace
counting over finite fields, every vertex has degree `q^{d(n-d)}`, so there are no isolated
vertices. Moreover, `GL_n(F)` acts transitively on pairs of complementary subspaces of fixed
dimensions, making the bipartite automorphism group edge-transitive, so the graph-theoretic
criterion yields the index-realizable triple.

## Main declarations

- `Papers.arxiv_2511_22750.indexRealizable_qBinom_of_finiteField`: geometric triple realization
  over an arbitrary finite field `F`.
- `Papers.arxiv_2511_22750.indexRealizable_qBinom_of_isPrimePow`: geometric triple realization
  for any prime power `q`, proved by instantiating `F := GaloisField p m`.

## Source correspondence

- `main.tex` (`arXiv:2511.22750`, Section 3):
  - `\label{prop: Geometric triples}`: `indexRealizable_qBinom_of_finiteField`,
    `indexRealizable_qBinom_of_isPrimePow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22750

section ComplementSubspaceGraph

private abbrev SubspaceOfFinrank (F : Type*) [Field F] (n k : ℕ) :=
  {W : Submodule F (Fin n → F) // Module.finrank F W = k}

private def complementSubspaceGraph (F : Type*) [Field F] (n d : ℕ) :
    SimpleGraph (SubspaceOfFinrank F n d ⊕ SubspaceOfFinrank F n (n - d)) where
  Adj
    | .inl h, .inr k => IsCompl h.1 k.1
    | .inr k, .inl h => IsCompl h.1 k.1
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private theorem complementSubspaceGraph_adj_inl_inr {F : Type*} [Field F] (n d : ℕ)
    (h : SubspaceOfFinrank F n d) (k : SubspaceOfFinrank F n (n - d)) :
    (complementSubspaceGraph F n d).Adj (Sum.inl h) (Sum.inr k) ↔ IsCompl h.1 k.1 :=
  Iff.rfl

private theorem complementSubspaceGraph_adj_inr_inl {F : Type*} [Field F] (n d : ℕ)
    (k : SubspaceOfFinrank F n (n - d)) (h : SubspaceOfFinrank F n d) :
    (complementSubspaceGraph F n d).Adj (Sum.inr k) (Sum.inl h) ↔ IsCompl h.1 k.1 :=
  Iff.rfl

private theorem complementSubspaceGraph_isBipartiteWith (F : Type*) [Field F] (n d : ℕ) :
    (complementSubspaceGraph F n d).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by simp [Set.disjoint_left]
  mem_of_adj u v huv := by
    cases u <;> cases v
    · exact False.elim huv
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim huv

end ComplementSubspaceGraph

section Counting

private theorem natCard_subspaceOfFinrank (F : Type*) [Field F] [Finite F] (n k : ℕ) :
    Nat.card (SubspaceOfFinrank F n k) = qBinom (Nat.card F) n k := by
  rw [Submodule.natCard_finrank_eq (F := F) (V := Fin n → F) k, Module.finrank_fin_fun]

private theorem natCard_subspaceOfFinrank_sub (F : Type*) [Field F] [Finite F]
    {n d : ℕ} (hdn : d ≤ n) :
    Nat.card (SubspaceOfFinrank F n (n - d)) = qBinom (Nat.card F) n d := by
  rw [natCard_subspaceOfFinrank, qBinom_symm (Nat.card F) hdn]

private theorem isCompl_iff_inf_eq_bot_of_finrank {F : Type*} [Field F] {n m : ℕ}
    (hm : m ≤ n) {a b : Submodule F (Fin n → F)}
    (ha : Module.finrank F a = m) (hb : Module.finrank F b = n - m) :
    IsCompl a b ↔ b ⊓ a = ⊥ := by
  have hdim : Module.finrank F (Fin n → F) ≤ Module.finrank F b + Module.finrank F a := by
    rw [Module.finrank_fin_fun, ha, hb]
    omega
  rw [isCompl_comm, Submodule.isCompl_iff_disjoint b a hdim, disjoint_iff]

private theorem natCard_isCompl_subspace (F : Type*) [Field F] [Finite F] {n m : ℕ}
    (hm : m ≤ n) (a : Submodule F (Fin n → F)) (ha : Module.finrank F a = m) :
    Nat.card {b : Submodule F (Fin n → F) // Module.finrank F b = n - m ∧ IsCompl a b} =
      Nat.card F ^ (m * (n - m)) := by
  let S₁ := {b : Submodule F (Fin n → F) // Module.finrank F b = n - m ∧ IsCompl a b}
  let S₂ := {b : Submodule F (Fin n → F) //
    Module.finrank F b = Module.finrank F (⊥ : Submodule F (Fin n → F)) + (n - m) ∧
      b ⊓ a = ⊥}
  let e : S₁ ≃ S₂ :=
    { toFun := fun ⟨b, hb1, hb2⟩ ↦
        ⟨b, by rw [finrank_bot, zero_add]; exact hb1,
          (isCompl_iff_inf_eq_bot_of_finrank hm ha hb1).mp hb2⟩
      invFun := fun ⟨b, hb1, hb2⟩ ↦ by
        have hb1' : Module.finrank F b = n - m := by simpa [finrank_bot] using hb1
        exact ⟨b, hb1', (isCompl_iff_inf_eq_bot_of_finrank hm ha hb1').mpr hb2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Submodule.natCard_finrank_eq_add_and_inf_eq a ⊥ bot_le (n - m),
    Module.finrank_fin_fun, ha, finrank_bot, Nat.sub_zero, qBinom_self, one_mul]

private theorem natCard_neighborSet_inl (F : Type*) [Field F] [Finite F]
    {n d : ℕ} (hdn : d ≤ n) (h : SubspaceOfFinrank F n d) :
    Nat.card ((complementSubspaceGraph F n d).neighborSet (Sum.inl h)) =
      Nat.card F ^ (d * (n - d)) := by
  let S := {k : Submodule F (Fin n → F) // Module.finrank F k = n - d ∧ IsCompl h.1 k}
  let e : (complementSubspaceGraph F n d).neighborSet (Sum.inl h) ≃ S :=
    { toFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .inr k, hk => ⟨k.1, k.2, hk⟩
      invFun := fun ⟨k, hk1, hk2⟩ ↦ ⟨Sum.inr ⟨k, hk1⟩, hk2⟩
      left_inv := fun ⟨v, hv⟩ ↦ by cases v with | inl _ => exact False.elim hv | inr _ => rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e]
  exact natCard_isCompl_subspace F hdn h.1 h.2

private theorem natCard_neighborSet_inr (F : Type*) [Field F] [Finite F]
    {n d : ℕ} (hdn : d ≤ n) (k : SubspaceOfFinrank F n (n - d)) :
    Nat.card ((complementSubspaceGraph F n d).neighborSet (Sum.inr k)) =
      Nat.card F ^ ((n - d) * d) := by
  let S := {h : Submodule F (Fin n → F) // Module.finrank F h = n - (n - d) ∧ IsCompl k.1 h}
  let e : (complementSubspaceGraph F n d).neighborSet (Sum.inr k) ≃ S :=
    { toFun := fun ⟨v, hv⟩ ↦
        match v, hv with
        | .inl h, hh =>
          have hcompl : IsCompl h.1 k.1 := hh
          ⟨h.1, (Nat.sub_sub_self hdn).symm ▸ h.2, hcompl.symm⟩
      invFun := fun ⟨h, hh1, hh2⟩ ↦ ⟨Sum.inl ⟨h, (Nat.sub_sub_self hdn) ▸ hh1⟩, hh2.symm⟩
      left_inv := fun ⟨v, hv⟩ ↦ by cases v with | inl _ => rfl | inr _ => exact False.elim hv
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e, natCard_isCompl_subspace F (Nat.sub_le n d) k.1 k.2,
    Nat.sub_sub_self hdn]

private theorem complementSubspaceGraph_not_isIsolated (F : Type*) [Field F] [Finite F]
    {n d : ℕ} (hdn : d ≤ n)
    (v : SubspaceOfFinrank F n d ⊕ SubspaceOfFinrank F n (n - d)) :
    ¬ (complementSubspaceGraph F n d).IsIsolated v := by
  rw [← SimpleGraph.exists_adj_iff_not_isIsolated]
  have hF : 0 < Nat.card F := Nat.card_pos_iff.mpr ⟨inferInstance, inferInstance⟩
  cases v with
  | inl h =>
    have hpos : 0 < Nat.card ((complementSubspaceGraph F n d).neighborSet (Sum.inl h)) := by
      rw [natCard_neighborSet_inl F hdn h]
      exact pow_pos hF _
    obtain ⟨w, hw⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨w, hw⟩
  | inr k =>
    have hpos : 0 < Nat.card ((complementSubspaceGraph F n d).neighborSet (Sum.inr k)) := by
      rw [natCard_neighborSet_inr F hdn k]
      exact pow_pos hF _
    obtain ⟨w, hw⟩ := (Nat.card_pos_iff.mp hpos).1
    exact ⟨w, hw⟩

end Counting

section Transitivity

private noncomputable def linearEquivOfComplementPair {F : Type*} [Field F] {n d : ℕ}
    {h₁ h₂ : SubspaceOfFinrank F n d} {k₁ k₂ : SubspaceOfFinrank F n (n - d)}
    (hc₁ : IsCompl h₁.1 k₁.1) (hc₂ : IsCompl h₂.1 k₂.1) :
    (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  let eh : h₁.1 ≃ₗ[F] h₂.1 := LinearEquiv.ofFinrankEq h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  let ek : k₁.1 ≃ₗ[F] k₂.1 := LinearEquiv.ofFinrankEq k₁.1 k₂.1 (k₁.2.trans k₂.2.symm)
  (Submodule.prodEquivOfIsCompl h₁.1 k₁.1 hc₁).symm.trans
    ((eh.prodCongr ek).trans (Submodule.prodEquivOfIsCompl h₂.1 k₂.1 hc₂))

private theorem linearEquivOfComplementPair_map_left {F : Type*} [Field F] {n d : ℕ}
    {h₁ h₂ : SubspaceOfFinrank F n d} {k₁ k₂ : SubspaceOfFinrank F n (n - d)}
    (hc₁ : IsCompl h₁.1 k₁.1) (hc₂ : IsCompl h₂.1 k₂.1) :
    h₁.1.map (linearEquivOfComplementPair hc₁ hc₂ : (Fin n → F) →ₗ[F] (Fin n → F)) = h₂.1 := by
  let eh : h₁.1 ≃ₗ[F] h₂.1 := LinearEquiv.ofFinrankEq h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  let ek : k₁.1 ≃ₗ[F] k₂.1 := LinearEquiv.ofFinrankEq k₁.1 k₂.1 (k₁.2.trans k₂.2.symm)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmap :
        (linearEquivOfComplementPair hc₁ hc₂ : (Fin n → F) →ₗ[F] (Fin n → F)) y =
          (eh ⟨y, hy⟩ : Fin n → F) := by
      change (Submodule.prodEquivOfIsCompl h₂.1 k₂.1 hc₂)
          ((eh.prodCongr ek) ((Submodule.prodEquivOfIsCompl h₁.1 k₁.1 hc₁).symm
            ((⟨y, hy⟩ : h₁.1) : Fin n → F))) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearEquiv.prodCongr_apply,
        map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero]
    rw [hmap]
    exact (eh ⟨y, hy⟩).2
  · intro hx
    let y : h₁.1 := eh.symm ⟨x, hx⟩
    refine ⟨y, y.2, ?_⟩
    change (Submodule.prodEquivOfIsCompl h₂.1 k₂.1 hc₂)
        ((eh.prodCongr ek) ((Submodule.prodEquivOfIsCompl h₁.1 k₁.1 hc₁).symm
          (y : Fin n → F))) = x
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left, LinearEquiv.prodCongr_apply,
      map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, add_zero,
      LinearEquiv.apply_symm_apply]

private theorem linearEquivOfComplementPair_map_right {F : Type*} [Field F] {n d : ℕ}
    {h₁ h₂ : SubspaceOfFinrank F n d} {k₁ k₂ : SubspaceOfFinrank F n (n - d)}
    (hc₁ : IsCompl h₁.1 k₁.1) (hc₂ : IsCompl h₂.1 k₂.1) :
    k₁.1.map (linearEquivOfComplementPair hc₁ hc₂ : (Fin n → F) →ₗ[F] (Fin n → F)) = k₂.1 := by
  let eh : h₁.1 ≃ₗ[F] h₂.1 := LinearEquiv.ofFinrankEq h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  let ek : k₁.1 ≃ₗ[F] k₂.1 := LinearEquiv.ofFinrankEq k₁.1 k₂.1 (k₁.2.trans k₂.2.symm)
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmap :
        (linearEquivOfComplementPair hc₁ hc₂ : (Fin n → F) →ₗ[F] (Fin n → F)) y =
          (ek ⟨y, hy⟩ : Fin n → F) := by
      change (Submodule.prodEquivOfIsCompl h₂.1 k₂.1 hc₂)
          ((eh.prodCongr ek) ((Submodule.prodEquivOfIsCompl h₁.1 k₁.1 hc₁).symm
            ((⟨y, hy⟩ : k₁.1) : Fin n → F))) = _
      rw [Submodule.prodEquivOfIsCompl_symm_apply_right, LinearEquiv.prodCongr_apply,
        map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, zero_add]
    rw [hmap]
    exact (ek ⟨y, hy⟩).2
  · intro hx
    let y : k₁.1 := ek.symm ⟨x, hx⟩
    refine ⟨y, y.2, ?_⟩
    change (Submodule.prodEquivOfIsCompl h₂.1 k₂.1 hc₂)
        ((eh.prodCongr ek) ((Submodule.prodEquivOfIsCompl h₁.1 k₁.1 hc₁).symm
          (y : Fin n → F))) = x
    rw [Submodule.prodEquivOfIsCompl_symm_apply_right, LinearEquiv.prodCongr_apply,
      map_zero, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_zero, zero_add,
      LinearEquiv.apply_symm_apply]

private def subspaceMapPerm {F : Type*} [Field F] {n m : ℕ}
    (T : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    Equiv.Perm (SubspaceOfFinrank F n m) where
  toFun p := ⟨p.1.map (T : (Fin n → F) →ₗ[F] (Fin n → F)),
    (LinearEquiv.finrank_map_eq T p.1).trans p.2⟩
  invFun p := ⟨p.1.map (T.symm : (Fin n → F) →ₗ[F] (Fin n → F)),
    (LinearEquiv.finrank_map_eq T.symm p.1).trans p.2⟩
  left_inv p := Subtype.ext (by
    change Submodule.map (T.symm : (Fin n → F) →ₗ[F] (Fin n → F))
      (Submodule.map (T : (Fin n → F) →ₗ[F] (Fin n → F)) p.1) = p.1
    rw [← Submodule.map_comp, LinearEquiv.comp_coe, T.self_trans_symm,
      LinearEquiv.refl_toLinearMap, Submodule.map_id])
  right_inv p := Subtype.ext (by
    change Submodule.map (T : (Fin n → F) →ₗ[F] (Fin n → F))
      (Submodule.map (T.symm : (Fin n → F) →ₗ[F] (Fin n → F)) p.1) = p.1
    rw [← Submodule.map_comp, LinearEquiv.comp_coe, T.symm_trans_self,
      LinearEquiv.refl_toLinearMap, Submodule.map_id])

private def bipartiteAutOfLinearEquiv {F : Type*} [Field F] {n d : ℕ}
    (T : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    bipartiteAut (complementSubspaceGraph F n d) :=
  bipartiteAut.ofEquiv (complementSubspaceGraph_isBipartiteWith F n d)
    (subspaceMapPerm T) (subspaceMapPerm T)
    (fun h k ↦ by
      simp only [complementSubspaceGraph_adj_inl_inr, subspaceMapPerm, Equiv.coe_fn_mk]
      exact (OrderIso.isCompl_iff (Submodule.orderIsoMapComap T)).symm)

private theorem complementSubspaceGraph_edge_isPretransitive (F : Type*) [Field F] (n d : ℕ) :
    MulAction.IsPretransitive (bipartiteAutEdgeHom (complementSubspaceGraph F n d)).range
      (complementSubspaceGraph F n d).edgeSet := by
  rw [isPretransitive_bipartiteAutEdgeHom_range_iff]
  have hbip := complementSubspaceGraph_isBipartiteWith F n d
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
  have hcanon :
      ∀ e : Sym2 (SubspaceOfFinrank F n d ⊕ SubspaceOfFinrank F n (n - d)),
        e ∈ (complementSubspaceGraph F n d).edgeSet →
          ∃ h k, IsCompl h.1 k.1 ∧ e = s(Sum.inl h, Sum.inr k) := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases hbip.mem_of_adj he with ⟨⟨h, rfl⟩, ⟨k, rfl⟩⟩ | ⟨⟨k, rfl⟩, ⟨h, rfl⟩⟩
    · exact ⟨h, k, (complementSubspaceGraph_adj_inl_inr n d h k).mp he, rfl⟩
    · exact ⟨h, k, (complementSubspaceGraph_adj_inr_inl n d k h).mp he, Sym2.eq_swap⟩
  obtain ⟨h₁, k₁, hc₁, rfl⟩ := hcanon e₁ he₁
  obtain ⟨h₂, k₂, hc₂, rfl⟩ := hcanon e₂ he₂
  let T := linearEquivOfComplementPair hc₁ hc₂
  refine ⟨bipartiteAutOfLinearEquiv T, Subtype.ext ?_⟩
  have hL : subspaceMapPerm T h₁ = h₂ :=
    Subtype.ext (linearEquivOfComplementPair_map_left hc₁ hc₂)
  have hR : subspaceMapPerm T k₁ = k₂ :=
    Subtype.ext (linearEquivOfComplementPair_map_right hc₁ hc₂)
  simp only [bipartiteAutEdge_coe, Sym2.map_mk, bipartiteAut_apply_inl, bipartiteAut_apply_inr,
    bipartiteAutOfLinearEquiv, bipartiteAutLeft_ofEquiv, bipartiteAutRight_ofEquiv, hL, hR]

end Transitivity

private theorem one_lt_qBinom {q n d : ℕ} (hq : 0 < q) (hd : 0 < d) (hdn : d < n) :
    1 < qBinom q n d := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hdn)
  have hdn' : d' + 1 ≤ n' := by omega
  rw [hn', qBinom_succ_succ]
  have h1 : 1 ≤ q ^ (d' + 1) * qBinom q n' (d' + 1) :=
    Nat.mul_pos (pow_pos hq _) (Nat.qBinom_pos q hdn')
  have h2 : 1 ≤ qBinom q n' d' := Nat.qBinom_pos q (Nat.le_of_succ_le hdn')
  omega

/-- Over any finite field `F` of cardinality `q = Nat.card F` and positive integers `0 < d < n`,
the geometric triple `(\binom{n}{d}_q, \binom{n}{d}_q, q^{d(n-d)} \binom{n}{d}_q)` is
index-realizable. -/
theorem indexRealizable_qBinom_of_finiteField {F : Type*} [Field F] [Finite F]
    {n d : ℕ} (hd : 0 < d) (hdn : d < n) :
    IndexRealizable (qBinom (Nat.card F) n d) (qBinom (Nat.card F) n d)
      (Nat.card F ^ (d * (n - d)) * qBinom (Nat.card F) n d) := by
  classical
  let Γ := complementSubspaceGraph F n d
  have hbip : Γ.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    complementSubspaceGraph_isBipartiteWith F n d
  have hiso := complementSubspaceGraph_not_isIsolated F hdn.le
  have htrans := complementSubspaceGraph_edge_isPretransitive F n d
  have ha : Nat.card (SubspaceOfFinrank F n d) = qBinom (Nat.card F) n d :=
    natCard_subspaceOfFinrank F n d
  have hb : Nat.card (SubspaceOfFinrank F n (n - d)) = qBinom (Nat.card F) n d :=
    natCard_subspaceOfFinrank_sub F hdn.le
  have hF : 0 < Nat.card F := Nat.card_pos_iff.mpr ⟨inferInstance, inferInstance⟩
  have hqpos : 0 < qBinom (Nat.card F) n d := Nat.zero_lt_of_lt (one_lt_qBinom hF hd hdn)
  have hapos : 0 < Nat.card (SubspaceOfFinrank F n d) := ha ▸ hqpos
  obtain ⟨h₀⟩ : Nonempty (SubspaceOfFinrank F n d) := (Nat.card_pos_iff.mp hapos).1
  have : Fintype (SubspaceOfFinrank F n d) := Fintype.ofFinite _
  have : Fintype (SubspaceOfFinrank F n (n - d)) := Fintype.ofFinite _
  have hleft := bipartiteAut_isPretransitive_left Γ hbip hiso htrans
  have hcard_edges :
      Nat.card Γ.edgeSet = Nat.card F ^ (d * (n - d)) * qBinom (Nat.card F) n d := by
    have hmul := bipartiteGraph_card_edgeSet_eq_mul_degree_left Γ hbip hleft h₀
    have hdeg : Γ.degree (Sum.inl h₀) = Nat.card F ^ (d * (n - d)) := by
      rw [← SimpleGraph.ncard_neighborSet, ← Nat.card_coe_set_eq]
      exact natCard_neighborSet_inl F hdn.le h₀
    rw [← Nat.card_eq_fintype_card, ha, hdeg, mul_comm] at hmul
    exact hmul.symm
  have hcpos : 0 < Nat.card F ^ (d * (n - d)) * qBinom (Nat.card F) n d :=
    Nat.mul_pos (pow_pos hF _) hqpos
  exact indexRealizable_of_bipartiteGraph Γ hbip hiso ha hb hcard_edges hcpos htrans

/-- For any prime power `q` and integers `0 < d < n`, the geometric triple
`(\binom{n}{d}_q, \binom{n}{d}_q, q^{d(n-d)} \binom{n}{d}_q)` is index-realizable. -/
theorem indexRealizable_qBinom_of_isPrimePow {q n d : ℕ}
    (hq : IsPrimePow q) (hd : 0 < d) (hdn : d < n) :
    IndexRealizable (qBinom q n d) (qBinom q n d) (q ^ (d * (n - d)) * qBinom q n d) := by
  obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  have h := indexRealizable_qBinom_of_finiteField (F := GaloisField p m) hd hdn
  rwa [GaloisField.card p (n := m) hm.ne'] at h

end Papers.arxiv_2511_22750
