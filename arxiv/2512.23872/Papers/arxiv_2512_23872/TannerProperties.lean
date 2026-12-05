module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily McMillon, Kathryn Haymaker,
   "Hierarchical Quasi-cyclic Codes from Reed-Solomon and Polynomial Evaluation Codes",
   arXiv:2512.23872 (v1), https://arxiv.org/abs/2512.23872v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2512_23872.DisjunctConstruction

import Mathlib.Tactic.FinCases

/-!
# Tanner Graph Regularity, Density, and Girth for Construction I

This module formalizes the structural properties of the binary parity-check matrix `H_C` and its
bipartite Tanner graph (`arXiv:2512.23872v1`).

## Main declarations

* `Papers.arxiv_2512_23872.tannerGraphMhIsoKs`: graph isomorphism between the Tanner graphs of
  `mhParityCheckMatrix` and `ksMatrix`.
* `Papers.arxiv_2512_23872.isBipartiteWith_and_part_ncard_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.card_varTannerEdges_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.ncard_neighborSet_inl_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.degree_inl_tannerGraph_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.card_chkTannerEdges_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.ncard_neighborSet_inr_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.degree_inr_tannerGraph_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.card_ones_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.density_ones_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.hammingNorm_row_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.row_density_mhParityCheckMatrix`: dimensions, variable and check node
  degrees, total density of ones, and row weight of `mhParityCheckMatrix`.
* `Papers.arxiv_2512_23872.six_le_egirth_tannerGraph_mhParityCheckMatrix`,
  `Papers.arxiv_2512_23872.six_le_egirth_tannerGraph_mhParityCheckMatrix_of_isMDS`,
  `Papers.arxiv_2512_23872.girth_tannerGraph_mhParityCheckMatrix_of_isMDS_dim_two`,
  `Papers.arxiv_2512_23872.girth_tannerGraph_mhParityCheckMatrix_top_fin_two`,
  `Papers.arxiv_2512_23872.girth_tannerGraph_mhParityCheckMatrix_eq_four`,
  `Papers.arxiv_2512_23872.girth_tannerGraph_mhParityCheckMatrix_reedSolomon_eq_four`: Tanner
  graph girth bounds, exact girth `6` for `k = 2` MDS codes with `3 ≤ n`, degenerate girth `8` at
  `n = 2`, and exact girth `4` when `d < n - 1`.

## Source correspondence

* `arxiv-journal-version.tex`:
  `\label{prop:properties}` (lines 420–435).

## Formalization Notes

* In `\label{prop:properties}`(3) (line 427), the Tanner graph of `H_C` for a `k = 2` MDS code has
  no 4-cycles (`6 ≤ egirth`) for all `n`, and exact girth `6` when `3 ≤ n`; at the degenerate length
  `n = 2` (`C = F^2`), the Tanner graph is the 1-subdivision of `K_{q, q}` and has girth `8`. See
  `README.md#formalization-notes`.
-/

public section

open Matrix Finset SimpleGraph
open scoped BigOperators

namespace TauCeti

/-- Bipartite Tanner graph of a matrix `H : Matrix ρ ι R` on `ι ⊕ ρ`. -/
def tannerGraph {R ρ ι : Type*} [Zero R] (H : Matrix ρ ι R) : SimpleGraph (ι ⊕ ρ) where
  Adj
    | Sum.inl v, Sum.inr c => H c v ≠ 0
    | Sum.inr c, Sum.inl v => H c v ≠ 0
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> exact h⟩
  loopless := ⟨by
    intro x h
    cases x <;> exact h⟩

@[simp]
theorem tannerGraph_adj_inl_inr {R ρ ι : Type*} [Zero R] (H : Matrix ρ ι R) (v : ι) (c : ρ) :
    (tannerGraph H).Adj (Sum.inl v) (Sum.inr c) ↔ H c v ≠ 0 := Iff.rfl

@[simp]
theorem tannerGraph_adj_inr_inl {R ρ ι : Type*} [Zero R] (H : Matrix ρ ι R) (c : ρ) (v : ι) :
    (tannerGraph H).Adj (Sum.inr c) (Sum.inl v) ↔ H c v ≠ 0 := Iff.rfl

@[simp]
theorem tannerGraph_adj_inl_inl {R ρ ι : Type*} [Zero R] (H : Matrix ρ ι R) (v₁ v₂ : ι) :
    (tannerGraph H).Adj (Sum.inl v₁) (Sum.inl v₂) ↔ False := Iff.rfl

@[simp]
theorem tannerGraph_adj_inr_inr {R ρ ι : Type*} [Zero R] (H : Matrix ρ ι R) (c₁ c₂ : ρ) :
    (tannerGraph H).Adj (Sum.inr c₁) (Sum.inr c₂) ↔ False := Iff.rfl

theorem tannerGraph_isBipartiteWith {R ρ ι : Type*} [Zero R] (H : Matrix ρ ι R) :
    (tannerGraph H).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    cases h
  · intro u v huv
    cases u <;> cases v
    · exact False.elim huv
    · exact Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim huv

@[ext]
structure TannerEdge {R ρ ι : Type*} [Zero R] (H : Matrix ρ ι R) where
  var : ι
  chk : ρ
  ne_zero : H chk var ≠ 0

noncomputable instance {R ρ ι : Type*} [Zero R] [Fintype ι] [Fintype ρ] (H : Matrix ρ ι R) :
    Fintype (TannerEdge H) := by
  classical
  exact Fintype.ofEquiv {p : ι × ρ // H p.2 p.1 ≠ 0}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun e ↦ ⟨(e.var, e.chk), e.ne_zero⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

noncomputable def varTannerEdges {R ρ ι : Type*} [Zero R] [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι R) (v : ι) : Finset (TannerEdge H) := by
  classical
  exact Finset.univ.filter fun e ↦ e.var = v

theorem mem_varTannerEdges_iff {R ρ ι : Type*} [Zero R] [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι R) (v : ι) (e : TannerEdge H) :
    e ∈ varTannerEdges H v ↔ e.var = v := by
  classical
  simp [varTannerEdges]

noncomputable def chkTannerEdges {R ρ ι : Type*} [Zero R] [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι R) (c : ρ) : Finset (TannerEdge H) := by
  classical
  exact Finset.univ.filter fun e ↦ e.chk = c

theorem mem_chkTannerEdges_iff {R ρ ι : Type*} [Zero R] [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι R) (c : ρ) (e : TannerEdge H) :
    e ∈ chkTannerEdges H c ↔ e.chk = c := by
  classical
  simp [chkTannerEdges]

noncomputable def tannerGraphNeighborSetInlEquiv {R ρ ι : Type*} [Zero R] [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι R) (v : ι) :
    (tannerGraph H).neighborSet (Sum.inl v) ≃ varTannerEdges H v where
  toFun x := match x with
    | ⟨Sum.inr c, hx⟩ => ⟨⟨v, c, hx⟩, (mem_varTannerEdges_iff H v _).mpr rfl⟩
    | ⟨Sum.inl _, hx⟩ => False.elim hx
  invFun e := ⟨Sum.inr e.1.chk, by
    have hv := (mem_varTannerEdges_iff H v e.1).mp e.2
    simpa [hv] using e.1.ne_zero⟩
  left_inv x := by
    rcases x with ⟨u, hx⟩
    cases u with
    | inl _ => exact False.elim hx
    | inr _ => rfl
  right_inv e := by
    rcases e with ⟨⟨u, c, hne⟩, he⟩
    have hv : u = v := (mem_varTannerEdges_iff H v _).mp he
    subst hv
    rfl

noncomputable def tannerGraphNeighborSetInrEquiv {R ρ ι : Type*} [Zero R] [Fintype ι] [Fintype ρ]
    (H : Matrix ρ ι R) (c : ρ) :
    (tannerGraph H).neighborSet (Sum.inr c) ≃ chkTannerEdges H c where
  toFun x := match x with
    | ⟨Sum.inl v, hx⟩ => ⟨⟨v, c, hx⟩, (mem_chkTannerEdges_iff H c _).mpr rfl⟩
    | ⟨Sum.inr _, hx⟩ => False.elim hx
  invFun e := ⟨Sum.inl e.1.var, by
    have hc := (mem_chkTannerEdges_iff H c e.1).mp e.2
    simpa [hc] using e.1.ne_zero⟩
  left_inv x := by
    rcases x with ⟨u, hx⟩
    cases u with
    | inl _ => rfl
    | inr _ => exact False.elim hx
  right_inv e := by
    rcases e with ⟨⟨v, u, hne⟩, he⟩
    have hc : u = c := (mem_chkTannerEdges_iff H c _).mp he
    subst hc
    rfl

end TauCeti

namespace Papers.arxiv_2512_23872

/-! ### Tanner Graph Regularity, Density, and Girth -/

section TannerProperties

private lemma finrank_eq_of_equiv_fin_pow {F : Type*} [Field F] [Fintype F]
    {q k : ℕ} (hcard : Fintype.card F = q) {ι : Type*} {C : TauCeti.LinearCode F ι}
    (eC : C ≃ Fin (q ^ k)) :
    Module.finrank F C = k := by
  let _ : Fintype C := Fintype.ofEquiv _ eC.symm
  have hq : 1 < q := hcard ▸ Fintype.one_lt_card
  have hc : Fintype.card C = q ^ k := by simpa using Fintype.card_congr eC
  have hm : Fintype.card C = q ^ Module.finrank F C := by
    rw [← hcard]
    exact Module.card_eq_pow_finrank
  exact Nat.pow_right_injective hq (hm.symm.trans hc)

private def tannerGraphReindexIso {R ρ ρ' ι ι' : Type*} [Zero R]
    (M : Matrix ρ ι R) (eRow : ρ ≃ ρ') (eCol : ι ≃ ι') :
    TauCeti.tannerGraph (Matrix.reindex eRow eCol M) ≃g TauCeti.tannerGraph M where
  toEquiv := Equiv.sumCongr eCol.symm eRow.symm
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [Matrix.reindex_apply]

/-- Graph isomorphism between the Tanner graph of `mhParityCheckMatrix hcard hα C eC` and the
Tanner graph of the Kautz–Singleton matrix `ksMatrix C`. -/
noncomputable def tannerGraphMhIsoKs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) :
    TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC) ≃g
      TauCeti.tannerGraph (ksMatrix C) := by
  rw [mhParityCheckMatrix_eq_reindex_ksMatrix]
  exact tannerGraphReindexIso (ksMatrix C)
    (Equiv.prodCongr (Equiv.refl (Fin n)) (pAryIndexEquiv hcard hα)) eC

/-- Bipartition and part cardinalities of the Tanner graph of `mhParityCheckMatrix`: `(p ^ r) ^ k`
variable vertices (`Set.range Sum.inl`) and `n * p ^ r` check vertices (`Set.range Sum.inr`). -/
theorem isBipartiteWith_and_part_ncard_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) :
    let G := TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (Set.range (Sum.inl : Fin ((p ^ r) ^ k) →
        Fin ((p ^ r) ^ k) ⊕ (Fin n × Fin (p ^ r)))).ncard = (p ^ r) ^ k ∧
      (Set.range (Sum.inr : Fin n × Fin (p ^ r) →
        Fin ((p ^ r) ^ k) ⊕ (Fin n × Fin (p ^ r)))).ncard = n * p ^ r := by
  refine ⟨TauCeti.tannerGraph_isBipartiteWith _, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private noncomputable def varEdgesEquivFin {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (col : Fin ((p ^ r) ^ k)) :
    TauCeti.varTannerEdges (mhParityCheckMatrix hcard hα C eC) col ≃ Fin n where
  toFun e := e.1.chk.1
  invFun i :=
    ⟨⟨col, (i, pAryIndexEquiv hcard hα ((eC.symm col).1 i)), by
      simp [mhParityCheckMatrix_apply]⟩,
      (TauCeti.mem_varTannerEdges_iff _ _ _).mpr rfl⟩
  left_inv e := by
    rcases e with ⟨⟨v, ⟨i, b⟩, hne⟩, hv⟩
    have hv' : v = col := (TauCeti.mem_varTannerEdges_iff _ _ _).mp hv
    subst hv'
    simp only [mhParityCheckMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hne
    have hb : pAryIndexEquiv hcard hα ((eC.symm v).1 i) = b := by
      rw [hne, Equiv.apply_symm_apply]
    ext <;> simp [hb]
  right_inv _ := rfl

/-- Every variable node `col` of `mhParityCheckMatrix` is incident to `n` Tanner edges. -/
theorem card_varTannerEdges_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (col : Fin ((p ^ r) ^ k)) :
    #(TauCeti.varTannerEdges (mhParityCheckMatrix hcard hα C eC) col) = n := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (varEdgesEquivFin hcard hα C eC col) |>.trans (Fintype.card_fin n)

/-- Every variable vertex `Sum.inl col` in the Tanner graph of `mhParityCheckMatrix` has neighbor
set of cardinality `n`. -/
theorem ncard_neighborSet_inl_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (col : Fin ((p ^ r) ^ k)) :
    ((TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).neighborSet
      (Sum.inl col)).ncard = n := by
  let e := (TauCeti.tannerGraphNeighborSetInlEquiv (mhParityCheckMatrix hcard hα C eC) col).trans
    (varEdgesEquivFin hcard hα C eC col)
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Degree of every variable vertex `Sum.inl col` in `TauCeti.tannerGraph (mhParityCheckMatrix ...)`
equals `n`. -/
theorem degree_inl_tannerGraph_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (col : Fin ((p ^ r) ^ k))
    [Fintype ↑((TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).neighborSet
      (Sum.inl col))] :
    (TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).degree (Sum.inl col) = n := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  exact ncard_neighborSet_inl_mhParityCheckMatrix hcard hα C eC col

private lemma natCard_coord_fiber_eq {F : Type*} [Field F] [Fintype F]
    {n q k : ℕ} (hcard : Fintype.card F = q) {C : TauCeti.LinearCode F (Fin n)}
    (hk : Module.finrank F C = k) {i : Fin n} (hi : ∃ c ∈ C, c i ≠ 0) (β : F) :
    Nat.card {c : C // c.1 i = β} = q ^ (k - 1) := by
  obtain ⟨c₀, hc₀, hc₀i⟩ := hi
  let evalMap : C →ₗ[F] F := (LinearMap.proj i).domRestrict C
  have hsurj : Function.Surjective evalMap := fun y ↦
    ⟨(y * (c₀ i)⁻¹) • ⟨c₀, hc₀⟩, by
      change (y * (c₀ i)⁻¹) * c₀ i = y
      rw [mul_assoc, inv_mul_cancel₀ hc₀i, mul_one]⟩
  obtain ⟨u₀, hu₀⟩ := hsurj β
  let fibEquiv : {c : C // c.1 i = β} ≃ LinearMap.ker evalMap :=
    { toFun := fun c ↦ ⟨c.1 - u₀, LinearMap.mem_ker.mpr (by
        change c.1.1 i - u₀.1 i = 0
        rw [c.2, show u₀.1 i = β from hu₀, sub_self])⟩
      invFun := fun w ↦ ⟨w.1 + u₀, by
        have hw : w.1.1 i = 0 := LinearMap.mem_ker.mp w.2
        change w.1.1 i + u₀.1 i = β
        rw [hw, zero_add, show u₀.1 i = β from hu₀]⟩
      left_inv := fun c ↦ Subtype.ext (sub_add_cancel c.1 u₀)
      right_inv := fun w ↦ Subtype.ext (add_sub_cancel_right w.1 u₀) }
  have hrng : LinearMap.range evalMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
  rw [hrng, finrank_top, Module.finrank_self, hk] at hrn
  have hker_dim : Module.finrank F (LinearMap.ker evalMap) = k - 1 := by omega
  let _ : Fintype (LinearMap.ker evalMap) := Fintype.ofFinite (LinearMap.ker evalMap)
  rw [Nat.card_congr fibEquiv, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F),
    hcard, hker_dim]

/-- When `C` has no coordinate fixed at `0`, every row `(i, b)` of `mhParityCheckMatrix` has
Hamming weight `(p ^ r) ^ (k - 1)`. -/
theorem hammingNorm_row_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hfix : ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0)
    (i : Fin n) (b : Fin (p ^ r)) :
    hammingNorm (mhParityCheckMatrix hcard hα C eC (i, b)) = (p ^ r) ^ (k - 1) := by
  classical
  let _ : Fintype C := Fintype.ofEquiv _ eC.symm
  have hk : Module.finrank F C = k := finrank_eq_of_equiv_fin_pow hcard eC
  let β := (pAryIndexEquiv hcard hα).symm b
  let S := Finset.univ.filter fun col : Fin ((p ^ r) ^ k) ↦
    mhParityCheckMatrix hcard hα C eC (i, b) col ≠ 0
  change #S = (p ^ r) ^ (k - 1)
  let eFib : S ≃ {c : C // c.1 i = β} :=
    { toFun := fun col ↦ ⟨eC.symm col.1, by
        have h := (Finset.mem_filter.mp col.2).2
        simpa [mhParityCheckMatrix_apply, β] using h⟩
      invFun := fun c ↦ ⟨eC c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [mhParityCheckMatrix_apply, β, c.2]⟩⟩
      left_inv := fun col ↦ Subtype.ext (eC.apply_symm_apply col.1)
      right_inv := fun c ↦ Subtype.ext (eC.symm_apply_apply c.1) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr eFib]
  exact natCard_coord_fiber_eq hcard hk (hfix i) β

/-- When `C` has no coordinate fixed at `0`, the fraction of `1`s in every row `(i, b)` of
`mhParityCheckMatrix` equals `1 / (p ^ r : ℚ)`. -/
theorem row_density_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hfix : ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0)
    (i : Fin n) (b : Fin (p ^ r)) :
    ((hammingNorm (mhParityCheckMatrix hcard hα C eC (i, b)) : ℚ) /
      (((p ^ r) ^ k : ℕ) : ℚ)) = 1 / (p ^ r : ℚ) := by
  let _ : Fintype C := Fintype.ofEquiv _ eC.symm
  have hk : Module.finrank F C = k := finrank_eq_of_equiv_fin_pow hcard eC
  obtain ⟨c₀, hc₀, hc₀i⟩ := hfix i
  have hnt : Nontrivial C := ⟨⟨c₀, hc₀⟩, 0, fun h ↦ hc₀i (congrFun (congrArg Subtype.val h) i)⟩
  have hk1 : 1 ≤ k := hk ▸ Module.finrank_pos
  rw [hammingNorm_row_mhParityCheckMatrix hcard hα C eC hfix i b]
  have hp : (p ^ r : ℚ) ≠ 0 := by
    exact_mod_cast (pow_pos (Fact.out : Nat.Prime p).pos r).ne'
  have hpow : (p ^ r) ^ k = (p ^ r) ^ (k - 1) * p ^ r := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow]
  push_cast
  have hpk : ((p ^ r : ℚ) ^ (k - 1)) ≠ 0 := pow_ne_zero _ hp
  field_simp

/-- When `C` has no coordinate fixed at `0`, every check node `(i, b)` of `mhParityCheckMatrix` is
incident to `(p ^ r) ^ (k - 1)` Tanner edges. -/
theorem card_chkTannerEdges_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hfix : ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0)
    (i : Fin n) (b : Fin (p ^ r)) :
    #(TauCeti.chkTannerEdges (mhParityCheckMatrix hcard hα C eC) (i, b)) =
      (p ^ r) ^ (k - 1) := by
  classical
  let H := mhParityCheckMatrix hcard hα C eC
  let S := Finset.univ.filter fun col : Fin ((p ^ r) ^ k) ↦ H (i, b) col ≠ 0
  let e : TauCeti.chkTannerEdges H (i, b) ≃ S :=
    { toFun := fun edge ↦ ⟨edge.1.var, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hc := (TauCeti.mem_chkTannerEdges_iff H (i, b) edge.1).mp edge.2
        have hnz := edge.1.ne_zero
        rwa [hc] at hnz⟩⟩
      invFun := fun col ↦ ⟨⟨col.1, (i, b), (Finset.mem_filter.mp col.2).2⟩,
        (TauCeti.mem_chkTannerEdges_iff H (i, b) _).mpr rfl⟩
      left_inv := fun edge ↦ by
        rcases edge with ⟨⟨v, c, hne⟩, hc⟩
        have hc' : c = (i, b) := (TauCeti.mem_chkTannerEdges_iff H (i, b) _).mp hc
        subst hc'
        rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe]
  exact hammingNorm_row_mhParityCheckMatrix hcard hα C eC hfix i b

/-- When `C` has no coordinate fixed at `0`, every check vertex `Sum.inr (i, b)` in the Tanner
graph of `mhParityCheckMatrix` has neighbor set of cardinality `(p ^ r) ^ (k - 1)`. -/
theorem ncard_neighborSet_inr_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hfix : ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0)
    (i : Fin n) (b : Fin (p ^ r)) :
    ((TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).neighborSet
      (Sum.inr (i, b))).ncard = (p ^ r) ^ (k - 1) := by
  let e := TauCeti.tannerGraphNeighborSetInrEquiv (mhParityCheckMatrix hcard hα C eC) (i, b)
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact card_chkTannerEdges_mhParityCheckMatrix hcard hα C eC hfix i b

/-- When `C` has no coordinate fixed at `0`, every check vertex `Sum.inr (i, b)` in
`TauCeti.tannerGraph (mhParityCheckMatrix ...)` has degree `(p ^ r) ^ (k - 1)`. -/
theorem degree_inr_tannerGraph_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hfix : ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0)
    (i : Fin n) (b : Fin (p ^ r))
    [Fintype ↑((TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).neighborSet
      (Sum.inr (i, b)))] :
    (TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).degree (Sum.inr (i, b)) =
      (p ^ r) ^ (k - 1) := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  exact ncard_neighborSet_inr_mhParityCheckMatrix hcard hα C eC hfix i b

/-- Total number of `1` entries in `mhParityCheckMatrix` is `n * (p ^ r) ^ k`. -/
theorem card_ones_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) :
    #(Finset.univ.filter fun rc : (Fin n × Fin (p ^ r)) × Fin ((p ^ r) ^ k) ↦
      mhParityCheckMatrix hcard hα C eC rc.1 rc.2 = 1) = n * (p ^ r) ^ k := by
  let H := mhParityCheckMatrix hcard hα C eC
  let Ones := Finset.univ.filter fun rc : (Fin n × Fin (p ^ r)) × Fin ((p ^ r) ^ k) ↦
    H rc.1 rc.2 = 1
  let e : Ones ≃ Fin n × Fin ((p ^ r) ^ k) :=
    { toFun := fun rc ↦ (rc.1.1.1, rc.1.2)
      invFun := fun ic ↦ ⟨((ic.1, pAryIndexEquiv hcard hα ((eC.symm ic.2).1 ic.1)), ic.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [H, mhParityCheckMatrix_apply]⟩⟩
      left_inv := fun rc ↦ by
        rcases rc with ⟨⟨⟨i, b⟩, col⟩, hmem⟩
        have h1 : H (i, b) col = 1 := (Finset.mem_filter.mp hmem).2
        simp only [H, mhParityCheckMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false,
          not_not] at h1
        have hb : pAryIndexEquiv hcard hα ((eC.symm col).1 i) = b := by
          rw [h1, Equiv.apply_symm_apply]
        ext <;> simp [hb]
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- For `1 ≤ n`, the fraction of `1` entries in `mhParityCheckMatrix` is `1 / (p ^ r : ℚ)`. -/
theorem density_ones_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hn : 1 ≤ n) :
    ((#(Finset.univ.filter fun rc : (Fin n × Fin (p ^ r)) × Fin ((p ^ r) ^ k) ↦
        mhParityCheckMatrix hcard hα C eC rc.1 rc.2 = 1) : ℚ) /
      (((n * p ^ r) * (p ^ r) ^ k : ℕ) : ℚ)) = 1 / (p ^ r : ℚ) := by
  rw [card_ones_mhParityCheckMatrix]
  have hp : (0 : ℚ) < (p ^ r : ℚ) := by
    exact_mod_cast pow_pos (Fact.out : Nat.Prime p).pos r
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hpk : ((p ^ r : ℚ) ^ k) ≠ 0 := pow_ne_zero k hp.ne'
  push_cast
  field_simp

private def tannerSide {ι ρ : Type*} : ι ⊕ ρ → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

private lemma tannerWalk_even_length_iff {R ρ ι : Type*} [Zero R] {H : Matrix ρ ι R}
    {u v : ι ⊕ ρ} (w : (TauCeti.tannerGraph H).Walk u v) :
    Even w.length ↔ (tannerSide u = tannerSide v) := by
  induction w with
  | nil => simp
  | @cons x y z hadj rest ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
    cases x <;> cases y <;> cases z <;>
      first | exact False.elim hadj | simp [tannerSide]

private lemma tannerWalk_even_length_closed {R ρ ι : Type*} [Zero R] {H : Matrix ρ ι R}
    {u : ι ⊕ ρ} (w : (TauCeti.tannerGraph H).Walk u u) :
    Even w.length :=
  (tannerWalk_even_length_iff w).mpr rfl

private lemma four_le_length_of_isCycle_tannerGraph {R ρ ι : Type*} [Zero R] {H : Matrix ρ ι R}
    {u : ι ⊕ ρ} {w : (TauCeti.tannerGraph H).Walk u u} (hw : w.IsCycle) :
    4 ≤ w.length := by
  have h3 : 3 ≤ w.length := hw.three_le_length
  obtain ⟨m, hm⟩ := tannerWalk_even_length_closed w
  omega

private lemma walk_cons_isCycle_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) (p : G.Walk v u) :
    (SimpleGraph.Walk.cons h p).IsCycle ↔ p.support.Nodup ∧ 2 ≤ p.length := by
  have htail : (SimpleGraph.Walk.cons h p).tail.IsPath ↔ p.support.Nodup := by
    rw [SimpleGraph.Walk.tail_cons]
    exact (SimpleGraph.Walk.isPath_copy p (p.getVert_zero).symm rfl).trans
      (SimpleGraph.Walk.isPath_def p)
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, htail,
    SimpleGraph.Walk.length_cons]
  exact and_congr_right' (by omega)

private lemma girth_eq_of_le_egirth_of_isCycle {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hle : (m : ℕ∞) ≤ G.egirth) {u : V} {w : G.Walk u u} (hw : w.IsCycle)
    (hlen : w.length = m) :
    G.girth = m := by
  have hub : G.girth ≤ m := hlen ▸ hw.girth_le_length
  have hnot_acyc : ¬ G.IsAcyclic := fun ha ↦ ha w hw
  obtain ⟨a, w', hw', hg⟩ := SimpleGraph.exists_girth_eq_length.mpr hnot_acyc
  have hlb_enat : (m : ℕ∞) ≤ (w'.length : ℕ∞) := hle.trans hw'.egirth_le_length
  have hlb : m ≤ G.girth := hg ▸ WithTop.coe_le_coe.mp hlb_enat
  omega

private lemma ks_adj_eq {F ι : Type*} [Semiring F] [DecidableEq F]
    {C : TauCeti.LinearCode F ι} {c : C} {r : ι × F}
    (h : (TauCeti.tannerGraph (ksMatrix C)).Adj (Sum.inl c) (Sum.inr r)) :
    c.1 r.1 = r.2 := by
  have h' : ksMatrix C r c ≠ 0 := h
  rw [ksMatrix_apply] at h'
  by_contra hne
  simp [hne] at h'

private lemma exists_pair_agree_of_four_cycle_ksMatrix {F : Type*} [Semiring F] [DecidableEq F]
    {ι : Type*} {C : TauCeti.LinearCode F ι} {u : C ⊕ (ι × F)}
    {w : (TauCeti.tannerGraph (ksMatrix C)).Walk u u}
    (hw : w.IsCycle) (hlen : w.length = 4) :
    ∃ (c₁ c₂ : C) (i₁ i₂ : ι), c₁ ≠ c₂ ∧ i₁ ≠ i₂ ∧ c₁.1 i₁ = c₂.1 i₁ ∧ c₁.1 i₂ = c₂.1 i₂ := by
  have hinj := hw.getVert_injOn'
  have hne02 : w.getVert 0 ≠ w.getVert 2 := fun h ↦
    absurd (hinj (by simp [hlen]) (by simp [hlen]) h) (by omega)
  have hne13 : w.getVert 1 ≠ w.getVert 3 := fun h ↦
    absurd (hinj (by simp [hlen]) (by simp [hlen]) h) (by omega)
  have hadj0 : (TauCeti.tannerGraph (ksMatrix C)).Adj (w.getVert 0) (w.getVert 1) :=
    w.adj_getVert_succ (by omega)
  have hadj1 : (TauCeti.tannerGraph (ksMatrix C)).Adj (w.getVert 1) (w.getVert 2) :=
    w.adj_getVert_succ (by omega)
  have hadj2 : (TauCeti.tannerGraph (ksMatrix C)).Adj (w.getVert 2) (w.getVert 3) :=
    w.adj_getVert_succ (by omega)
  have hadj3 : (TauCeti.tannerGraph (ksMatrix C)).Adj (w.getVert 3) (w.getVert 0) := by
    have h4 : w.getVert 4 = w.getVert 0 := by rw [← hlen, w.getVert_length, w.getVert_zero]
    exact h4 ▸ w.adj_getVert_succ (by omega)
  rcases h0 : w.getVert 0 with c₁ | r₁ <;> rcases h1 : w.getVert 1 with c₁' | r₁' <;>
    rcases h2 : w.getVert 2 with c₂ | r₂ <;> rcases h3 : w.getVert 3 with c₂' | r₂'
  all_goals rw [h0, h1] at hadj0; rw [h1, h2] at hadj1; rw [h2, h3] at hadj2; rw [h3, h0] at hadj3
  all_goals try exact False.elim hadj0
  all_goals try exact False.elim hadj1
  all_goals try exact False.elim hadj2
  · rw [h0, h2] at hne02
    rw [h1, h3] at hne13
    have e0 := ks_adj_eq hadj0
    have e1 := ks_adj_eq hadj1.symm
    have e2 := ks_adj_eq hadj2
    have e3 := ks_adj_eq hadj3.symm
    have hc_ne : c₁ ≠ c₂ := fun h ↦ hne02 (congrArg Sum.inl h)
    have hi_ne : r₁'.1 ≠ r₂'.1 := fun hi ↦ hne13 <| congrArg Sum.inr <| Prod.ext hi <| by
      rw [← e0, ← e3, hi]
    exact ⟨c₁, c₂, r₁'.1, r₂'.1, hc_ne, hi_ne, e0.trans e1.symm, e3.trans e2.symm⟩
  · rw [h0, h2] at hne02
    rw [h1, h3] at hne13
    have e0 := ks_adj_eq hadj0.symm
    have e1 := ks_adj_eq hadj1
    have e2 := ks_adj_eq hadj2.symm
    have e3 := ks_adj_eq hadj3
    have hc_ne : c₁' ≠ c₂' := fun h ↦ hne13 (congrArg Sum.inl h)
    have hi_ne : r₁.1 ≠ r₂.1 := fun hi ↦ hne02 <| congrArg Sum.inr <| Prod.ext hi <| by
      rw [← e0, ← e1, hi]
    exact ⟨c₁', c₂', r₁.1, r₂.1, hc_ne, hi_ne, e0.trans e3.symm, e1.trans e2.symm⟩

private lemma six_le_egirth_ksMatrix {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (hd : n - 1 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    (6 : ℕ∞) ≤ (TauCeti.tannerGraph (ksMatrix C)).egirth := by
  rw [SimpleGraph.le_egirth]
  intro u w hw
  have h4 := four_le_length_of_isCycle_tannerGraph hw
  obtain ⟨m, hm⟩ := tannerWalk_even_length_closed w
  by_cases hlen4 : w.length = 4
  · obtain ⟨c₁, c₂, i₁, i₂, hc_ne, hi_ne, heq1, heq2⟩ :=
      exists_pair_agree_of_four_cycle_ksMatrix hw hlen4
    have hc_val_ne : c₁.1 ≠ c₂.1 := fun h ↦ hc_ne (Subtype.ext h)
    have hdist_ge : n - 1 ≤ hammingDist c₁.1 c₂.1 :=
      hd.trans (Set.hammingMinDist_le c₁.2 c₂.2 hc_val_ne)
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i ↦ c₁.1 i = c₂.1 i)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hpair_sub : ({i₁, i₂} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun i ↦ c₁.1 i = c₂.1 i) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq1⟩
      · rw [Finset.mem_singleton.mp hi2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq2⟩
    have h2 : 2 ≤ #(Finset.univ.filter fun i : Fin n ↦ c₁.1 i = c₂.1 i) := by
      simpa [Finset.card_pair hi_ne] using Finset.card_le_card hpair_sub
    change #(Finset.univ.filter fun i : Fin n ↦ c₁.1 i = c₂.1 i) + hammingDist c₁.1 c₂.1 = n
      at hpart
    omega
  · have h6 : 6 ≤ w.length := by omega
    exact_mod_cast h6

/-- Whenever `(C : Set (Fin n → F)).hammingMinDist ≥ n - 1`, the Tanner graph of
`mhParityCheckMatrix` contains no 4-cycles and satisfies `6 ≤ egirth`. -/
theorem six_le_egirth_tannerGraph_mhParityCheckMatrix
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hd : n - 1 ≤ (C : Set (Fin n → F)).hammingMinDist) :
    (6 : ℕ∞) ≤ (TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).egirth := by
  rw [(tannerGraphMhIsoKs hcard hα C eC).egirth_eq]
  exact six_le_egirth_ksMatrix hd

/-- For any 2-dimensional MDS code `C`, the Tanner graph of `mhParityCheckMatrix` has no 4-cycles
(`6 ≤ egirth`). -/
theorem six_le_egirth_tannerGraph_mhParityCheckMatrix_of_isMDS
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ 2)) (hMDS : TauCeti.IsMDS C) :
    (6 : ℕ∞) ≤ (TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).egirth := by
  have hk : Module.finrank F C = 2 := finrank_eq_of_equiv_fin_pow hcard eC
  have hd : n - 1 ≤ (C : Set (Fin n → F)).hammingMinDist := by
    rw [hMDS.hammingMinDist_eq, Fintype.card_fin, hk]
    have hle : 2 ≤ n := by
      have h := Submodule.finrank_le C
      rwa [Module.finrank_fin_fun, hk] at h
    omega
  exact six_le_egirth_tannerGraph_mhParityCheckMatrix hcard hα C eC hd

/-- Sharp girth theorem for `k = 2` MDS codes of length `3 ≤ n`: the Tanner graph of
`mhParityCheckMatrix` has exact girth `6`. -/
theorem girth_tannerGraph_mhParityCheckMatrix_of_isMDS_dim_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ 2)) (hMDS : TauCeti.IsMDS C) (hn : 3 ≤ n) :
    (TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).girth = 6 := by
  rw [(tannerGraphMhIsoKs hcard hα C eC).girth_eq]
  have hk : Module.finrank F C = 2 := finrank_eq_of_equiv_fin_pow hcard eC
  have hd : n - 1 ≤ (C : Set (Fin n → F)).hammingMinDist := by
    rw [hMDS.hammingMinDist_eq, Fintype.card_fin, hk]
    omega
  have heg : (6 : ℕ∞) ≤ (TauCeti.tannerGraph (ksMatrix C)).egirth := six_le_egirth_ksMatrix hd
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  have h02 : i₀ ≠ i₂ := fun h ↦ by simpa [i₀, i₂] using congrArg Fin.val h
  have h12 : i₁ ≠ i₂ := fun h ↦ by simpa [i₁, i₂] using congrArg Fin.val h
  have hinfo : ∀ (a b : Fin n), a ≠ b → TauCeti.IsInformationSet C ({a, b} : Set (Fin n)) := by
    intro a b hab
    apply (TauCeti.isMDS_iff_forall_isInformationSet hMDS.ne_bot).mp hMDS
    rw [Set.ncard_pair hab, hk]
  obtain ⟨c₂, ⟨hc₂_spec, -⟩⟩ :=
    (TauCeti.isInformationSet_iff_existsUnique C ({i₀, i₁} : Set (Fin n))).mp
      (hinfo i₀ i₁ h01) (fun j ↦ if j.1 = i₀ then (0 : F) else (1 : F))
  have hc₂0 : c₂.1 i₀ = 0 := by
    simpa [i₀] using hc₂_spec ⟨i₀, Set.mem_insert i₀ _⟩
  have hc₂1 : c₂.1 i₁ = 1 := by
    simpa [h01.symm] using hc₂_spec ⟨i₁, Set.mem_insert_of_mem i₀ (Set.mem_singleton i₁)⟩
  have hc₂_ne0 : c₂ ≠ 0 := fun h ↦ zero_ne_one (α := F) (by simpa [h] using hc₂1.symm)
  have hc₂2_ne : c₂.1 i₂ ≠ 0 := by
    intro hc₂2
    have huniq := (TauCeti.isInformationSet_iff_existsUnique C ({i₀, i₂} : Set (Fin n))).mp
      (hinfo i₀ i₂ h02) 0
    obtain ⟨_, _, huniq_eq⟩ := huniq
    have hc₂_eq := huniq_eq c₂ fun j ↦ by
      rcases j.2 with hj | hj
      · rw [hj]; exact hc₂0
      · rw [Set.mem_singleton_iff.mp hj]; exact hc₂2
    have h0_eq := huniq_eq 0 fun _ ↦ rfl
    exact hc₂_ne0 (hc₂_eq.trans h0_eq.symm)
  obtain ⟨c₃, ⟨hc₃_spec, -⟩⟩ :=
    (TauCeti.isInformationSet_iff_existsUnique C ({i₁, i₂} : Set (Fin n))).mp
      (hinfo i₁ i₂ h12) (fun j ↦ if j.1 = i₁ then (1 : F) else (0 : F))
  have hc₃1 : c₃.1 i₁ = 1 := by
    simpa [i₁] using hc₃_spec ⟨i₁, Set.mem_insert i₁ _⟩
  have hc₃2 : c₃.1 i₂ = 0 := by
    simpa [h12.symm] using hc₃_spec ⟨i₂, Set.mem_insert_of_mem i₁ (Set.mem_singleton i₂)⟩
  have hc₃_ne0 : c₃ ≠ 0 := fun h ↦ zero_ne_one (α := F) (by simpa [h] using hc₃1.symm)
  have hc₂_ne_c₃ : c₂ ≠ c₃ := fun h ↦ hc₂2_ne (by rw [h, hc₃2])
  let G := TauCeti.tannerGraph (ksMatrix C)
  have ha1 : G.Adj (Sum.inl (0 : C)) (Sum.inr (i₀, (0 : F))) := by simp [G]
  have ha2 : G.Adj (Sum.inr (i₀, (0 : F))) (Sum.inl c₂) := by simp [G, hc₂0]
  have ha3 : G.Adj (Sum.inl c₂) (Sum.inr (i₁, (1 : F))) := by simp [G, hc₂1]
  have ha4 : G.Adj (Sum.inr (i₁, (1 : F))) (Sum.inl c₃) := by simp [G, hc₃1]
  have ha5 : G.Adj (Sum.inl c₃) (Sum.inr (i₂, (0 : F))) := by simp [G, hc₃2]
  have ha6 : G.Adj (Sum.inr (i₂, (0 : F))) (Sum.inl (0 : C)) := by simp [G]
  let tail : G.Walk (Sum.inr (i₀, (0 : F))) (Sum.inl (0 : C)) :=
    Walk.cons ha2 (Walk.cons ha3 (Walk.cons ha4 (Walk.cons ha5 (Walk.cons ha6 Walk.nil))))
  have hcyc : (Walk.cons ha1 tail).IsCycle := by
    rw [walk_cons_isCycle_iff]
    refine ⟨?_, by simp [tail]⟩
    simp [tail, h01, h02, h12, hc₂_ne0, hc₃_ne0, hc₂_ne_c₃]
  exact girth_eq_of_le_egirth_of_isCycle heg hcyc rfl

private lemma eight_le_egirth_ksMatrix_fin_two {F : Type*} [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F (Fin 2)) :
    (8 : ℕ∞) ≤ (TauCeti.tannerGraph (ksMatrix C)).egirth := by
  rw [SimpleGraph.le_egirth]
  intro u w hw
  have h4 := four_le_length_of_isCycle_tannerGraph hw
  obtain ⟨m, hm⟩ := tannerWalk_even_length_closed w
  have hnot4 : w.length ≠ 4 := by
    intro hlen4
    obtain ⟨c₁, c₂, i₁, i₂, hc_ne, hi_ne, heq1, heq2⟩ :=
      exists_pair_agree_of_four_cycle_ksMatrix hw hlen4
    apply hc_ne
    ext j
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
      first | exact False.elim (hi_ne rfl) | exact heq1 | exact heq2
  have hnot6 : w.length ≠ 6 := by
    intro hlen6
    have hinj := hw.getVert_injOn'
    have chk_diff : ∀ a b : ℕ, a ≤ 5 → b ≤ 5 → a ≠ b →
        ∀ (r₁ r₂ : Fin 2 × F) (c : C),
          w.getVert a = Sum.inr r₁ → w.getVert b = Sum.inr r₂ →
          (TauCeti.tannerGraph (ksMatrix C)).Adj (Sum.inl c) (Sum.inr r₁) →
          (TauCeti.tannerGraph (ksMatrix C)).Adj (Sum.inl c) (Sum.inr r₂) →
          r₁.1 ≠ r₂.1 := by
      intro a b ha hb hab r₁ r₂ c hr₁ hr₂ hadj1 hadj2 hi
      have hr_ne : r₁ ≠ r₂ := fun h ↦ hab <| hinj
        (by simp [hlen6]; omega) (by simp [hlen6]; omega) (hr₁.trans (h ▸ hr₂.symm))
      have e1 := ks_adj_eq hadj1
      have e2 := ks_adj_eq hadj2
      exact hr_ne (Prod.ext hi (e1.symm.trans (hi ▸ e2)))
    have hadj : ∀ k < 6, (TauCeti.tannerGraph (ksMatrix C)).Adj
        (w.getVert k) (w.getVert (k + 1)) := fun k hk ↦ w.adj_getVert_succ (by omega)
    have h60 : w.getVert 6 = w.getVert 0 := by rw [← hlen6, w.getVert_length, w.getVert_zero]
    rcases h0 : w.getVert 0 with c₀ | r₀
    · rcases h1 : w.getVert 1 with _ | r₁
      · have := hadj 0 (by omega); rw [h0, h1] at this; exact False.elim this
      rcases h2 : w.getVert 2 with c₁ | _
      · rcases h3 : w.getVert 3 with _ | r₂
        · have := hadj 2 (by omega); rw [h2, h3] at this; exact False.elim this
        rcases h4v : w.getVert 4 with c₂ | _
        · rcases h5 : w.getVert 5 with _ | r₃
          · have := hadj 4 (by omega); rw [h4v, h5] at this; exact False.elim this
          have h12 : r₁.1 ≠ r₂.1 := chk_diff 1 3 (by omega) (by omega) (by omega) r₁ r₂ c₁ h1 h3
            (by have := hadj 1 (by omega); rwa [h1, h2, SimpleGraph.adj_comm] at this)
            (by have := hadj 2 (by omega); rwa [h2, h3] at this)
          have h23 : r₂.1 ≠ r₃.1 := chk_diff 3 5 (by omega) (by omega) (by omega) r₂ r₃ c₂ h3 h5
            (by have := hadj 3 (by omega); rwa [h3, h4v, SimpleGraph.adj_comm] at this)
            (by have := hadj 4 (by omega); rwa [h4v, h5] at this)
          have h31 : r₃.1 ≠ r₁.1 := chk_diff 5 1 (by omega) (by omega) (by omega) r₃ r₁ c₀ h5 h1
            (by have := hadj 5 (by omega); rwa [h5, h60, h0, SimpleGraph.adj_comm] at this)
            (by have := hadj 0 (by omega); rwa [h0, h1] at this)
          rcases r₁ with ⟨j₁, _⟩; rcases r₂ with ⟨j₂, _⟩; rcases r₃ with ⟨j₃, _⟩
          fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j₃ <;> contradiction
        · have := hadj 3 (by omega); rw [h3, h4v] at this; exact False.elim this
      · have := hadj 1 (by omega); rw [h1, h2] at this; exact False.elim this
    · rcases h1 : w.getVert 1 with c₀ | _
      · rcases h2 : w.getVert 2 with _ | r₁
        · have := hadj 1 (by omega); rw [h1, h2] at this; exact False.elim this
        rcases h3 : w.getVert 3 with c₁ | _
        · rcases h4v : w.getVert 4 with _ | r₂
          · have := hadj 3 (by omega); rw [h3, h4v] at this; exact False.elim this
          rcases h5 : w.getVert 5 with c₂ | _
          · have h01 : r₀.1 ≠ r₁.1 := chk_diff 0 2 (by omega) (by omega) (by omega) r₀ r₁ c₀ h0 h2
              (by have := hadj 0 (by omega); rwa [h0, h1, SimpleGraph.adj_comm] at this)
              (by have := hadj 1 (by omega); rwa [h1, h2] at this)
            have h12 : r₁.1 ≠ r₂.1 := chk_diff 2 4 (by omega) (by omega) (by omega) r₁ r₂ c₁ h2 h4v
              (by have := hadj 2 (by omega); rwa [h2, h3, SimpleGraph.adj_comm] at this)
              (by have := hadj 3 (by omega); rwa [h3, h4v] at this)
            have h20 : r₂.1 ≠ r₀.1 := chk_diff 4 0 (by omega) (by omega) (by omega) r₂ r₀ c₂ h4v h0
              (by have := hadj 4 (by omega); rwa [h4v, h5, SimpleGraph.adj_comm] at this)
              (by have := hadj 5 (by omega); rwa [h5, h60, h0] at this)
            rcases r₀ with ⟨j₀, _⟩; rcases r₁ with ⟨j₁, _⟩; rcases r₂ with ⟨j₂, _⟩
            fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;> contradiction
          · have := hadj 4 (by omega); rw [h4v, h5] at this; exact False.elim this
        · have := hadj 2 (by omega); rw [h2, h3] at this; exact False.elim this
      · have := hadj 0 (by omega); rw [h0, h1] at this; exact False.elim this
  have h8 : 8 ≤ w.length := by omega
  exact_mod_cast h8

/-- Degenerate `n = 2, k = 2` girth witness: `⊤ : LinearCode F (Fin 2)` is a `2`-dimensional MDS
code over `F`, yet the Tanner graph of `mhParityCheckMatrix` has girth `8` (hence `≠ 6`). -/
theorem girth_tannerGraph_mhParityCheckMatrix_top_fin_two
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤)
    (eC : (⊤ : TauCeti.LinearCode F (Fin 2)) ≃ Fin ((p ^ r) ^ 2)) :
    TauCeti.IsMDS (⊤ : TauCeti.LinearCode F (Fin 2)) ∧
      Module.finrank F (⊤ : TauCeti.LinearCode F (Fin 2)) = 2 ∧
      (TauCeti.tannerGraph
        (mhParityCheckMatrix hcard hα (⊤ : TauCeti.LinearCode F (Fin 2)) eC)).girth = 8 ∧
      (TauCeti.tannerGraph
        (mhParityCheckMatrix hcard hα (⊤ : TauCeti.LinearCode F (Fin 2)) eC)).girth ≠ 6 := by
  have hmds : TauCeti.IsMDS (⊤ : TauCeti.LinearCode F (Fin 2)) := TauCeti.isMDS_top
  have hdim : Module.finrank F (⊤ : TauCeti.LinearCode F (Fin 2)) = 2 := by
    rw [finrank_top, Module.finrank_fin_fun]
  have hgirth :
      (TauCeti.tannerGraph
        (mhParityCheckMatrix hcard hα (⊤ : TauCeti.LinearCode F (Fin 2)) eC)).girth = 8 := by
    rw [(tannerGraphMhIsoKs hcard hα (⊤ : TauCeti.LinearCode F (Fin 2)) eC).girth_eq]
    let C := (⊤ : TauCeti.LinearCode F (Fin 2))
    let G := TauCeti.tannerGraph (ksMatrix C)
    let w₀₀ : C := ⟨![0, 0], trivial⟩
    let w₀₁ : C := ⟨![0, 1], trivial⟩
    let w₁₁ : C := ⟨![1, 1], trivial⟩
    let w₁₀ : C := ⟨![1, 0], trivial⟩
    have hw00_01 : w₀₀ ≠ w₀₁ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 1)
    have hw00_11 : w₀₀ ≠ w₁₁ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
    have hw00_10 : w₀₀ ≠ w₁₀ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
    have hw01_11 : w₀₁ ≠ w₁₁ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
    have hw01_10 : w₀₁ ≠ w₁₀ := fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)
    have hw11_10 : w₁₁ ≠ w₁₀ := fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) 1)
    have ha1 : G.Adj (Sum.inl w₀₀) (Sum.inr (0, (0 : F))) := by simp [G, w₀₀]
    have ha2 : G.Adj (Sum.inr (0, (0 : F))) (Sum.inl w₀₁) := by simp [G, w₀₁]
    have ha3 : G.Adj (Sum.inl w₀₁) (Sum.inr (1, (1 : F))) := by simp [G, w₀₁]
    have ha4 : G.Adj (Sum.inr (1, (1 : F))) (Sum.inl w₁₁) := by simp [G, w₁₁]
    have ha5 : G.Adj (Sum.inl w₁₁) (Sum.inr (0, (1 : F))) := by simp [G, w₁₁]
    have ha6 : G.Adj (Sum.inr (0, (1 : F))) (Sum.inl w₁₀) := by simp [G, w₁₀]
    have ha7 : G.Adj (Sum.inl w₁₀) (Sum.inr (1, (0 : F))) := by simp [G, w₁₀]
    have ha8 : G.Adj (Sum.inr (1, (0 : F))) (Sum.inl w₀₀) := by simp [G, w₀₀]
    let tail : G.Walk (Sum.inr (0, (0 : F))) (Sum.inl w₀₀) :=
      Walk.cons ha2 (Walk.cons ha3 (Walk.cons ha4 (Walk.cons ha5
        (Walk.cons ha6 (Walk.cons ha7 (Walk.cons ha8 Walk.nil))))))
    have hcyc : (Walk.cons ha1 tail).IsCycle := by
      rw [walk_cons_isCycle_iff]
      refine ⟨?_, by simp [tail]⟩
      simp [tail, hw00_01.symm, hw00_11.symm, hw00_10.symm, hw01_11, hw01_10, hw11_10]
    exact girth_eq_of_le_egirth_of_isCycle (eight_le_egirth_ksMatrix_fin_two C) hcyc rfl
  exact ⟨hmds, hdim, hgirth, by omega⟩

/-- Whenever `C ≠ ⊥` and `(C : Set (Fin n → F)).hammingMinDist + 1 < n` (`d < n - 1`), the Tanner
graph of `mhParityCheckMatrix` has exact girth `4`. -/
theorem girth_tannerGraph_mhParityCheckMatrix_eq_four
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) (C : TauCeti.LinearCode F (Fin n))
    (eC : C ≃ Fin ((p ^ r) ^ k)) (hne : C ≠ ⊥)
    (hd : (C : Set (Fin n → F)).hammingMinDist + 1 < n) :
    (TauCeti.tannerGraph (mhParityCheckMatrix hcard hα C eC)).girth = 4 := by
  rw [(tannerGraphMhIsoKs hcard hα C eC).girth_eq]
  let G := TauCeti.tannerGraph (ksMatrix C)
  have heg : (4 : ℕ∞) ≤ G.egirth :=
    SimpleGraph.le_egirth.mpr fun _ _ hw ↦ by
      exact_mod_cast four_le_length_of_isCycle_tannerGraph hw
  have hne_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc_mem, hc0, hwt⟩ := Set.exists_hammingNorm_eq_hammingMinDist hne_add
  rw [Submodule.mem_toAddSubgroup] at hc_mem
  rw [Submodule.coe_toAddSubgroup] at hwt
  let Z := (Finset.univ : Finset (Fin n)).filter fun i ↦ c i = 0
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i ↦ c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  change #Z + hammingNorm c = n at hpart
  have hZ : 1 < #Z := by omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi_ne⟩ := Finset.one_lt_card.mp hZ
  have hc_i₁ : c i₁ = 0 := (Finset.mem_filter.mp hi₁).2
  have hc_i₂ : c i₂ = 0 := (Finset.mem_filter.mp hi₂).2
  let cSub : C := ⟨c, hc_mem⟩
  have hcSub_ne : cSub ≠ 0 := fun h ↦ hc0 (congrArg Subtype.val h)
  have ha1 : G.Adj (Sum.inl (0 : C)) (Sum.inr (i₁, (0 : F))) := by simp [G]
  have ha2 : G.Adj (Sum.inr (i₁, (0 : F))) (Sum.inl cSub) := by simp [G, cSub, hc_i₁]
  have ha3 : G.Adj (Sum.inl cSub) (Sum.inr (i₂, (0 : F))) := by simp [G, cSub, hc_i₂]
  have ha4 : G.Adj (Sum.inr (i₂, (0 : F))) (Sum.inl (0 : C)) := by simp [G]
  let tail : G.Walk (Sum.inr (i₁, (0 : F))) (Sum.inl (0 : C)) :=
    Walk.cons ha2 (Walk.cons ha3 (Walk.cons ha4 Walk.nil))
  have hcyc : (Walk.cons ha1 tail).IsCycle := by
    rw [walk_cons_isCycle_iff]
    refine ⟨?_, by simp [tail]⟩
    simp [tail, hi_ne, hcSub_ne]
  exact girth_eq_of_le_egirth_of_isCycle heg hcyc rfl

/-- Specialization to Reed–Solomon codes of dimension `3 ≤ k ≤ n`: the Tanner graph of
`mhParityCheckMatrix` has exact girth `4`. -/
theorem girth_tannerGraph_mhParityCheckMatrix_reedSolomon_eq_four
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p r n k : ℕ} [Fact p.Prime] [CharP F p] (hcard : Fintype.card F = p ^ r)
    {α : Fˣ} (hα : Subgroup.zpowers α = ⊤) {β : Fin n → F} (hβ : Function.Injective β)
    (hk3 : 3 ≤ k) (hkn : k ≤ n)
    (eC : TauCeti.reedSolomonCode β k ≃ Fin ((p ^ r) ^ k)) :
    (TauCeti.tannerGraph (mhParityCheckMatrix hcard hα (TauCeti.reedSolomonCode β k) eC)).girth =
      4 := by
  have hne : TauCeti.reedSolomonCode β k ≠ ⊥ := by
    rw [TauCeti.reedSolomonCode_def]
    exact TauCeti.grsCode_ne_bot hβ 1 (by omega) (by simpa using hkn)
  have hd : (TauCeti.reedSolomonCode β k : Set (Fin n → F)).hammingMinDist + 1 < n := by
    rw [TauCeti.hammingMinDist_reedSolomonCode hβ (by omega) (by simpa using hkn),
      Fintype.card_fin]
    omega
  exact girth_tannerGraph_mhParityCheckMatrix_eq_four hcard hα _ eC hne hd

end TannerProperties

end Papers.arxiv_2512_23872
