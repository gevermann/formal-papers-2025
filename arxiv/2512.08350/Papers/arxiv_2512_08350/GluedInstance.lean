module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "A tight example for
   approximation ratio 5 for covering small cuts by the primal-dual method", arXiv:2512.08350,
   https://arxiv.org/abs/2512.08350. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08350.SmallCutsCover

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Glued `p`-Copy Instance and Lemmas 3–4 (`l:cores'`, `l:feasible'`)

This module formalizes the general `(4p + 3)`-node **Small Cuts Cover** instance `(G, c, L)`
obtained by gluing `p` copies of the base gadget along the axis `(r, b, z)` (`main.tex:310–491`)
for integers `q ≥ 1`, `p ≥ 1` (in particular `p ≥ 2`), and `k ≥ 2pq + 1` (Eq. (2)),
and proves Lemma 3 and Lemma 4.

## Main definitions

- `Papers.arxiv_2512_08350.GluedVertex`, `Papers.arxiv_2512_08350.GluedEdge`,
  `Papers.arxiv_2512_08350.gluedEnds`: the `(4p + 3)`-node multigraph `G`.
- `Papers.arxiv_2512_08350.gluedA`, `Papers.arxiv_2512_08350.gluedX`,
  `Papers.arxiv_2512_08350.gluedY`, `Papers.arxiv_2512_08350.gluedC`,
  `Papers.arxiv_2512_08350.gluedAFamily`, `Papers.arxiv_2512_08350.gluedCoreSet`:
  the cuts `A_i, X_i, Y_i`, the core `C`, the union family `𝒜`, and the core family `𝒞`.
- `Papers.arxiv_2512_08350.GluedLink`, `Papers.arxiv_2512_08350.gluedLinkEnds`,
  `Papers.arxiv_2512_08350.gluedLinkCost`, `Papers.arxiv_2512_08350.gluedRedLinks`,
  `Papers.arxiv_2512_08350.gluedBlueLinks`: the red and blue links and their costs.

## Main results

- `Papers.arxiv_2512_08350.card_gluedVertex`: `Fintype.card (GluedVertex p) = 4 * p + 3`.
- `Papers.arxiv_2512_08350.lemma_cores_glued` (`\label{l:cores'}`, `main.tex:386–393`):
  `𝒞 = {{r}, {t_1}, ..., {t_p}, C}` and
  `ℱ^r \ ℱ^r_C = {{t_1}, ..., {t_p}} ∪ 𝒜 ∪ {X_1, ..., X_p} ∪ {Y_1, ..., Y_p}`.
- `Papers.arxiv_2512_08350.lemma_feasible_glued` (`\label{l:feasible'}`, `main.tex:454–456`):
  each of `L_red` and `L_blue` is an inclusion-minimal feasible cover.
-/

public section

namespace Papers.arxiv_2512_08350

open Finset Cslib.Multigraph Cslib.WeightedCut

/-- Vertices of the glued `p`-copy instance: three shared axis vertices `r, b, z` and four
petal vertices `t_i, a_i, x_i, y_i` for each copy `i : Fin p` (`main.tex:316–330`). -/
inductive GluedVertex (p : ℕ) where
  | r
  | b
  | z
  | t (i : Fin p)
  | a (i : Fin p)
  | x (i : Fin p)
  | y (i : Fin p)
  deriving DecidableEq, Repr

/-- Explicit equivalence `GluedVertex p ≃ Fin 3 ⊕ (Fin 4 × Fin p)`. -/
def gluedVertexEquiv (p : ℕ) : GluedVertex p ≃ Fin 3 ⊕ (Fin 4 × Fin p) where
  toFun
    | .r => Sum.inl 0
    | .b => Sum.inl 1
    | .z => Sum.inl 2
    | .t i => Sum.inr (0, i)
    | .a i => Sum.inr (1, i)
    | .x i => Sum.inr (2, i)
    | .y i => Sum.inr (3, i)
  invFun
    | Sum.inl ⟨0, _⟩ => .r
    | Sum.inl ⟨1, _⟩ => .b
    | Sum.inl ⟨2, _⟩ => .z
    | Sum.inr (⟨0, _⟩, i) => .t i
    | Sum.inr (⟨1, _⟩, i) => .a i
    | Sum.inr (⟨2, _⟩, i) => .x i
    | Sum.inr (⟨3, _⟩, i) => .y i
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with j | ⟨j, i⟩ <;> fin_cases j <;> rfl

instance instFintypeGluedVertex (p : ℕ) : Fintype (GluedVertex p) :=
  Fintype.ofEquiv _ (gluedVertexEquiv p).symm

/-- The glued instance has `4p + 3` nodes (`main.tex:316, 506`). -/
theorem card_gluedVertex (p : ℕ) : Fintype.card (GluedVertex p) = 4 * p + 3 := by
  rw [Fintype.card_congr (gluedVertexEquiv p)]
  simp
  omega

/-- Parallel-edge bundles of the glued multigraph `G`: axis bundles `rb, bz` and six petal
bundles `ta_i, tx_i, ax_i, ar_i, xy_i, yz_i` for each `i : Fin p`. -/
inductive GluedEdgeKind (p : ℕ) where
  | rb
  | bz
  | ta (i : Fin p)
  | tx (i : Fin p)
  | ax (i : Fin p)
  | ar (i : Fin p)
  | xy (i : Fin p)
  | yz (i : Fin p)
  deriving DecidableEq, Repr

/-- Explicit equivalence `GluedEdgeKind p ≃ Fin 2 ⊕ (Fin 6 × Fin p)`. -/
def gluedEdgeKindEquiv (p : ℕ) : GluedEdgeKind p ≃ Fin 2 ⊕ (Fin 6 × Fin p) where
  toFun
    | .rb => Sum.inl 0
    | .bz => Sum.inl 1
    | .ta i => Sum.inr (0, i)
    | .tx i => Sum.inr (1, i)
    | .ax i => Sum.inr (2, i)
    | .ar i => Sum.inr (3, i)
    | .xy i => Sum.inr (4, i)
    | .yz i => Sum.inr (5, i)
  invFun
    | Sum.inl ⟨0, _⟩ => .rb
    | Sum.inl ⟨1, _⟩ => .bz
    | Sum.inr (⟨0, _⟩, i) => .ta i
    | Sum.inr (⟨1, _⟩, i) => .tx i
    | Sum.inr (⟨2, _⟩, i) => .ax i
    | Sum.inr (⟨3, _⟩, i) => .ar i
    | Sum.inr (⟨4, _⟩, i) => .xy i
    | Sum.inr (⟨5, _⟩, i) => .yz i
  left_inv e := by cases e <;> rfl
  right_inv s := by
    rcases s with j | ⟨j, i⟩ <;> fin_cases j <;> rfl

instance instFintypeGluedEdgeKind (p : ℕ) : Fintype (GluedEdgeKind p) :=
  Fintype.ofEquiv _ (gluedEdgeKindEquiv p).symm

/-- Edge multiplicities of the glued multigraph `G` (`main.tex:323–324`). -/
def gluedMult (p q k : ℕ) : GluedEdgeKind p → ℕ
  | .rb => k - p * q
  | .bz => k - p * q - 1
  | .ta _ => k - q
  | .tx _ => q - 1
  | .ax _ => 1
  | .ar _ => q - 1
  | .xy _ => k - q
  | .yz _ => k - q

/-- Endpoints of each parallel-edge bundle in the glued multigraph `G`. -/
def gluedKindEnds {p : ℕ} : GluedEdgeKind p → Sym2 (GluedVertex p)
  | .rb => s(.r, .b)
  | .bz => s(.b, .z)
  | .ta i => s(.t i, .a i)
  | .tx i => s(.t i, .x i)
  | .ax i => s(.a i, .x i)
  | .ar i => s(.a i, .r)
  | .xy i => s(.x i, .y i)
  | .yz i => s(.y i, .z)

/-- Edge index type of the glued multigraph `G`. -/
abbrev GluedEdge (p q k : ℕ) := Σ e : GluedEdgeKind p, Fin (gluedMult p q k e)

/-- Endpoint map of the glued multigraph `G`. -/
def gluedEnds (p q k : ℕ) (e : GluedEdge p q k) : Sym2 (GluedVertex p) :=
  gluedKindEnds e.1

/-- The glued multigraph `G` is loopless. -/
theorem gluedEnds_not_isDiag (p q k : ℕ) (e : GluedEdge p q k) :
    ¬ (gluedEnds p q k e).IsDiag := by
  rcases e with ⟨kind, _⟩
  cases kind <;> simp [gluedEnds, gluedKindEnds]

/-- Contribution of copy `i`'s six petal bundles to the cut size `d(S)`. -/
def petalCut (p q k : ℕ) (S : Finset (GluedVertex p)) (i : Fin p) : ℕ :=
  (if GluedVertex.t i ∈ S ↔ GluedVertex.a i ∉ S then k - q else 0) +
  (if GluedVertex.t i ∈ S ↔ GluedVertex.x i ∉ S then q - 1 else 0) +
  (if GluedVertex.a i ∈ S ↔ GluedVertex.x i ∉ S then 1 else 0) +
  (if GluedVertex.a i ∈ S ↔ GluedVertex.r ∉ S then q - 1 else 0) +
  (if GluedVertex.x i ∈ S ↔ GluedVertex.y i ∉ S then k - q else 0) +
  (if GluedVertex.y i ∈ S ↔ GluedVertex.z ∉ S then k - q else 0)

/-- Exact cut-size decomposition `d(S)` for any vertex subset `S` of the glued multigraph `G`. -/
theorem card_edgeCut_gluedEnds (p q k : ℕ) (S : Finset (GluedVertex p)) :
    #(edgeCut (gluedEnds p q k) S) =
      (if GluedVertex.r ∈ S ↔ GluedVertex.b ∉ S then k - p * q else 0) +
      (if GluedVertex.b ∈ S ↔ GluedVertex.z ∉ S then k - p * q - 1 else 0) +
      ∑ i : Fin p, petalCut p q k S i := by
  change #(edgeCut (fun e : GluedEdge p q k ↦ gluedKindEnds e.1) S) = _
  rw [card_edgeCut_sigma]
  rw [Fintype.sum_equiv (gluedEdgeKindEquiv p) _
    (fun s ↦ if (∃ u ∈ S, ∃ v ∈ Sᶜ,
        gluedKindEnds ((gluedEdgeKindEquiv p).symm s) = s(u, v))
      then gluedMult p q k ((gluedEdgeKindEquiv p).symm s) else 0)
    (fun e ↦ by simp)]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_prod_type_right]
  simp only [gluedEdgeKindEquiv, Equiv.coe_fn_symm_mk, gluedKindEnds, gluedMult,
    exists_crosses_mk_iff, Fin.sum_univ_six, petalCut]

/-- The cut `A_i = {t_i, a_i}` (`main.tex:342, 376`). -/
def gluedA (p : ℕ) (i : Fin p) : Finset (GluedVertex p) := {.t i, .a i}

/-- The cut `X_i = {t_i, a_i, x_i}` (`main.tex:342`). -/
def gluedX (p : ℕ) (i : Fin p) : Finset (GluedVertex p) := {.t i, .a i, .x i}

/-- The cut `Y_i = {t_i, a_i, x_i, y_i}` (`main.tex:342`). -/
def gluedY (p : ℕ) (i : Fin p) : Finset (GluedVertex p) := {.t i, .a i, .x i, .y i}

/-- The core `C = {z} ∪ ⋃_{i} {x_i, y_i}` (`main.tex:344`). -/
def gluedC (p : ℕ) : Finset (GluedVertex p) :=
  insert .z (Finset.univ.biUnion fun i : Fin p ↦ {.x i, .y i})

/-- Membership characterization for `gluedC`. -/
theorem mem_gluedC {p : ℕ} {v : GluedVertex p} :
    v ∈ gluedC p ↔ v = .z ∨ ∃ i : Fin p, v = .x i ∨ v = .y i := by
  simp [gluedC]

/-- The family `𝒜 = {⋃_{i ∈ I} A_i : ∅ ≠ I ⊆ Fin p}` (`main.tex:379`). -/
def gluedAFamily (p : ℕ) : Finset (Finset (GluedVertex p)) :=
  (Finset.univ.filter fun I : Finset (Fin p) ↦ I.Nonempty).image fun I ↦ I.biUnion (gluedA p)

/-- The core family `𝒞 = {{r}, {t_1}, ..., {t_p}, C}` (`main.tex:388`). -/
def gluedCoreSet (p : ℕ) : Finset (Finset (GluedVertex p)) :=
  insert {.r} (insert (gluedC p)
    (Finset.univ.image fun i : Fin p ↦ ({.t i} : Finset (GluedVertex p))))

/-- Membership characterization for `gluedCoreSet`. -/
theorem mem_gluedCoreSet {p : ℕ} {S : Finset (GluedVertex p)} :
    S ∈ gluedCoreSet p ↔ S = {.r} ∨ S = gluedC p ∨ ∃ i : Fin p, S = {.t i} := by
  simp [gluedCoreSet, eq_comm]

/-- `{r}` belongs to `gluedCoreSet p`. -/
@[simp]
theorem r_mem_gluedCoreSet (p : ℕ) :
    ({.r} : Finset (GluedVertex p)) ∈ gluedCoreSet p :=
  mem_gluedCoreSet.mpr (Or.inl rfl)

/-- `C` belongs to `gluedCoreSet p`. -/
@[simp]
theorem gluedC_mem_gluedCoreSet (p : ℕ) :
    gluedC p ∈ gluedCoreSet p :=
  mem_gluedCoreSet.mpr (Or.inr (Or.inl rfl))

/-- `{t_i}` belongs to `gluedCoreSet p`. -/
@[simp]
theorem singleton_t_mem_gluedCoreSet (p : ℕ) (i : Fin p) :
    ({.t i} : Finset (GluedVertex p)) ∈ gluedCoreSet p :=
  mem_gluedCoreSet.mpr (Or.inr (Or.inr ⟨i, rfl⟩))

/-- Cardinality `|𝒞| = p + 2` (`main.tex:495`). -/
theorem card_gluedCoreSet (p : ℕ) : #(gluedCoreSet p) = p + 2 := by
  have h1 : ({.r} : Finset (GluedVertex p)) ∉
      insert (gluedC p)
        (Finset.univ.image fun i : Fin p ↦ ({.t i} : Finset (GluedVertex p))) := by
    simp only [mem_insert, mem_image, mem_univ, true_and, not_or, not_exists]
    refine ⟨fun h ↦ ?_, fun i h ↦ ?_⟩
    · have : (GluedVertex.z : GluedVertex p) ∈ ({.r} : Finset (GluedVertex p)) :=
        h ▸ mem_gluedC.mpr (Or.inl rfl)
      simp at this
    · have : (GluedVertex.r : GluedVertex p) ∈ ({.t i} : Finset (GluedVertex p)) :=
        h ▸ mem_singleton_self _
      simp at this
  have h2 : gluedC p ∉
      (Finset.univ.image fun i : Fin p ↦ ({.t i} : Finset (GluedVertex p))) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro i h
    have : (GluedVertex.z : GluedVertex p) ∈ ({.t i} : Finset (GluedVertex p)) :=
      h ▸ mem_gluedC.mpr (Or.inl rfl)
    simp at this
  have hinj : Set.InjOn (fun i : Fin p ↦ ({.t i} : Finset (GluedVertex p)))
      (Finset.univ : Finset (Fin p)) := by
    intro i _ j _ hij
    dsimp only at hij
    have : GluedVertex.t i ∈ ({.t j} : Finset (GluedVertex p)) := hij ▸ mem_singleton_self _
    simpa using this
  rw [gluedCoreSet, card_insert_of_notMem h1, card_insert_of_notMem h2,
    card_image_of_injOn hinj, card_univ, Fintype.card_fin]

private theorem glued_isNonTrivialCut_of_mem_notMem {p : ℕ} {S : Finset (GluedVertex p)}
    {u v : GluedVertex p} (hu : u ∈ S) (hv : v ∉ S) : IsNonTrivialCut S :=
  ⟨⟨u, hu⟩, fun huniv ↦ hv (huniv ▸ Finset.mem_univ v)⟩

/-- Exact cut degree `d({t_i}) = k - 1` (`main.tex:399`). -/
theorem card_edgeCut_glued_t {p q k : ℕ} (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (i : Fin p) :
    #(edgeCut (gluedEnds p q k) {.t i}) = k - 1 := by
  have h1p : 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hqk : q ≤ k := by nlinarith
  rw [card_edgeCut_gluedEnds]
  have hsum : ∑ j : Fin p, petalCut p q k {.t i} j = (k - q) + (q - 1) := by
    rw [Finset.sum_eq_single i]
    · simp [petalCut]
    · intro j _ hji
      simp [petalCut, hji]
    · intro h; exact absurd (mem_univ i) h
  simp [hsum]
  omega

/-- Exact cut degree `d({r}) = k - p` (`main.tex:401`). -/
theorem card_edgeCut_glued_r {p q k : ℕ} (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    #(edgeCut (gluedEnds p q k) {.r}) = k - p := by
  have h2pq : 2 * (p * q) + 1 ≤ k := by linarith
  rw [card_edgeCut_gluedEnds]
  have hsum : ∑ i : Fin p, petalCut p q k {.r} i = p * (q - 1) := by
    have hpt : ∀ i : Fin p, petalCut p q k {.r} i = q - 1 := fun i ↦ by simp [petalCut]
    simp [hpt]
  simp only [mem_singleton, reduceCtorEq, not_false_eq_true, iff_true, ↓reduceIte, add_zero, hsum]
  have hpq : p * (q - 1) + p = p * q := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hq]
  omega

/-- Exact cut degree `d(C) = k - 1` (`main.tex:403`). -/
theorem card_edgeCut_gluedC {p q k : ℕ} (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    #(edgeCut (gluedEnds p q k) (gluedC p)) = k - 1 := by
  have h2pq : 2 * (p * q) + 1 ≤ k := by linarith
  rw [card_edgeCut_gluedEnds]
  have hr : (GluedVertex.r : GluedVertex p) ∉ gluedC p := by simp [mem_gluedC]
  have hb : (GluedVertex.b : GluedVertex p) ∉ gluedC p := by simp [mem_gluedC]
  have hz : (GluedVertex.z : GluedVertex p) ∈ gluedC p := mem_gluedC.mpr (Or.inl rfl)
  have hsum : ∑ i : Fin p, petalCut p q k (gluedC p) i = p * q := by
    have hpt : ∀ i : Fin p, petalCut p q k (gluedC p) i = q := by
      intro i
      have ht : GluedVertex.t i ∉ gluedC p := by simp [mem_gluedC]
      have ha : GluedVertex.a i ∉ gluedC p := by simp [mem_gluedC]
      have hx : GluedVertex.x i ∈ gluedC p := mem_gluedC.mpr (Or.inr ⟨i, Or.inl rfl⟩)
      have hy : GluedVertex.y i ∈ gluedC p := mem_gluedC.mpr (Or.inr ⟨i, Or.inr rfl⟩)
      simp only [petalCut, ht, ha, hx, hy, hr, hz, not_false_eq_true, not_true_eq_false,
        iff_false, iff_true, ↓reduceIte, add_zero, zero_add]
      omega
    simp [hpt]
  simp only [hr, hb, hz, not_false_eq_true, not_true_eq_false, iff_true,
    ↓reduceIte, zero_add, hsum]
  omega

/-- Exact cut degree `d(X_i) = k - 1`. -/
theorem card_edgeCut_gluedX {p q k : ℕ} (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (i : Fin p) :
    #(edgeCut (gluedEnds p q k) (gluedX p i)) = k - 1 := by
  have h1p : 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hqk : q ≤ k := by nlinarith
  rw [card_edgeCut_gluedEnds]
  have hsum : ∑ j : Fin p, petalCut p q k (gluedX p i) j = (q - 1) + (k - q) := by
    rw [Finset.sum_eq_single i]
    · simp [petalCut, gluedX]
    · intro j _ hji
      simp [petalCut, gluedX, hji]
    · intro h; exact absurd (mem_univ i) h
  rw [hsum]
  simp [gluedX]
  omega

/-- Exact cut degree `d(Y_i) = k - 1`. -/
theorem card_edgeCut_gluedY {p q k : ℕ} (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) (i : Fin p) :
    #(edgeCut (gluedEnds p q k) (gluedY p i)) = k - 1 := by
  have h1p : 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hqk : q ≤ k := by nlinarith
  rw [card_edgeCut_gluedEnds]
  have hsum : ∑ j : Fin p, petalCut p q k (gluedY p i) j = (q - 1) + (k - q) := by
    rw [Finset.sum_eq_single i]
    · simp [petalCut, gluedY]
    · intro j _ hji
      simp [petalCut, gluedY, hji]
    · intro h; exact absurd (mem_univ i) h
  rw [hsum]
  simp [gluedY]
  omega

/-- Exact cut degree `d(⋃_{i ∈ I} A_i) = |I| · (2q - 1)` (`main.tex:376–377`). -/
theorem card_edgeCut_biUnion_gluedA {p q k : ℕ} (hq : 1 ≤ q) (I : Finset (Fin p)) :
    #(edgeCut (gluedEnds p q k) (I.biUnion (gluedA p))) = #I * (2 * q - 1) := by
  rw [card_edgeCut_gluedEnds]
  have hr : (GluedVertex.r : GluedVertex p) ∉ I.biUnion (gluedA p) := by
    simp [gluedA]
  have hb : (GluedVertex.b : GluedVertex p) ∉ I.biUnion (gluedA p) := by
    simp [gluedA]
  have hz : (GluedVertex.z : GluedVertex p) ∉ I.biUnion (gluedA p) := by
    simp [gluedA]
  have hpt : ∀ j : Fin p, petalCut p q k (I.biUnion (gluedA p)) j =
      if j ∈ I then 2 * q - 1 else 0 := by
    intro j
    have ht : GluedVertex.t j ∈ I.biUnion (gluedA p) ↔ j ∈ I := by simp [gluedA]
    have ha : GluedVertex.a j ∈ I.biUnion (gluedA p) ↔ j ∈ I := by simp [gluedA]
    have hx : GluedVertex.x j ∉ I.biUnion (gluedA p) := by simp [gluedA]
    have hy : GluedVertex.y j ∉ I.biUnion (gluedA p) := by simp [gluedA]
    by_cases hj : j ∈ I
    · simp only [petalCut, ht.mpr hj, ha.mpr hj, hx, hy, hr, hz, hj, ↓reduceIte,
        not_false_eq_true, not_true_eq_false, iff_false, iff_true, zero_add, add_zero]
      omega
    · simp only [petalCut, mt ht.mp hj, mt ha.mp hj, hx, hy, hr, hz, hj, ↓reduceIte,
        not_false_eq_true, iff_true, add_zero]
  simp only [hr, hb, hz, not_false_eq_true, iff_true, ↓reduceIte, add_zero, zero_add, hpt,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

/-- Complete 16-case classification of a single petal's contribution `petalCut p q k S i` when
`r ∉ S` and `z ∉ S`. -/
private theorem petalCut_cases {p q k : ℕ} (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k)
    {S : Finset (GluedVertex p)} (hr : GluedVertex.r ∉ S) (hz : GluedVertex.z ∉ S) (i : Fin p) :
    (GluedVertex.t i ∉ S ∧ GluedVertex.a i ∉ S ∧ GluedVertex.x i ∉ S ∧ GluedVertex.y i ∉ S ∧
      petalCut p q k S i = 0) ∨
    (GluedVertex.t i ∈ S ∧ GluedVertex.a i ∈ S ∧ GluedVertex.x i ∉ S ∧ GluedVertex.y i ∉ S ∧
      petalCut p q k S i = 2 * q - 1) ∨
    (((GluedVertex.t i ∈ S ∧ GluedVertex.a i ∉ S ∧ GluedVertex.x i ∉ S ∧ GluedVertex.y i ∉ S) ∨
      (GluedVertex.t i ∈ S ∧ GluedVertex.a i ∈ S ∧ GluedVertex.x i ∈ S ∧ GluedVertex.y i ∉ S) ∨
      (GluedVertex.t i ∈ S ∧ GluedVertex.a i ∈ S ∧ GluedVertex.x i ∈ S ∧ GluedVertex.y i ∈ S)) ∧
      petalCut p q k S i = k - 1) ∨
    k ≤ petalCut p q k S i := by
  have h1p : 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have h2q : 2 * q + 1 ≤ k := by nlinarith
  unfold petalCut
  by_cases ht : GluedVertex.t i ∈ S <;> by_cases ha : GluedVertex.a i ∈ S <;>
    by_cases hx : GluedVertex.x i ∈ S <;> by_cases hy : GluedVertex.y i ∈ S
  · right; right; left
    exact ⟨Or.inr (Or.inr ⟨ht, ha, hx, hy⟩), by simp [ht, ha, hx, hy, hr, hz]; omega⟩
  · right; right; left
    exact ⟨Or.inr (Or.inl ⟨ht, ha, hx, hy⟩), by simp [ht, ha, hx, hy, hr, hz]; omega⟩
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; left; exact ⟨ht, ha, hx, hy, by simp [ht, ha, hx, hy, hr, hz]; omega⟩
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; left; exact ⟨Or.inl ⟨ht, ha, hx, hy⟩, by simp [ht, ha, hx, hy, hr, hz]; omega⟩
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · right; right; right; simp [ht, ha, hx, hy, hr, hz]; omega
  · left; exact ⟨ht, ha, hx, hy, by simp [ht, ha, hx, hy, hr, hz]⟩

/-- Lower bound for Case (i) of Lemma 3 (`main.tex:421–431`): if `z ∈ S`, `r ∉ S`, and
`¬ gluedC p ⊆ S`, then `k ≤ d(S)`. -/
private theorem glued_case_z_mem_ge {p q k : ℕ} (hp : 1 ≤ p)
    (hk : 2 * p * q + 1 ≤ k) {S : Finset (GluedVertex p)}
    (hr : GluedVertex.r ∉ S) (hz : GluedVertex.z ∈ S) (hnotC : ¬ gluedC p ⊆ S) :
    k ≤ #(edgeCut (gluedEnds p q k) S) := by
  have hex : ∃ i : Fin p, GluedVertex.y i ∉ S ∨ GluedVertex.x i ∉ S := by
    by_contra hall
    push Not at hall
    apply hnotC
    intro v hv
    rcases mem_gluedC.mp hv with rfl | ⟨i, rfl | rfl⟩
    · exact hz
    · exact (hall i).2
    · exact (hall i).1
  rcases hex with ⟨i, hi⟩
  have haxis : k - p * q - 1 ≤
      (if GluedVertex.r ∈ S ↔ GluedVertex.b ∉ S then k - p * q else 0) +
      (if GluedVertex.b ∈ S ↔ GluedVertex.z ∉ S then k - p * q - 1 else 0) := by
    by_cases hb : GluedVertex.b ∈ S <;> simp [hr, hz, hb]
  have hpet : k - q ≤ petalCut p q k S i := by
    unfold petalCut
    by_cases hy : GluedVertex.y i ∈ S
    · have hx : GluedVertex.x i ∉ S := hi.resolve_left (not_not.mpr hy)
      simp only [hx, hy, not_false_eq_true, not_true_eq_false, iff_true, ↓reduceIte]
      omega
    · simp only [hy, hz, not_false_eq_true, not_true_eq_false, iff_true, ↓reduceIte]
      omega
  have hsum : petalCut p q k S i ≤ ∑ j : Fin p, petalCut p q k S j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  rw [card_edgeCut_gluedEnds]
  have hpq : p * q + q + 1 ≤ k := by nlinarith
  omega

/-- First part of Lemma 3:
`𝒞 = {{r}, {t_1}, ..., {t_p}, C}`. -/
theorem glued_cores_eq {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    cores (smallCuts (gluedEnds p q k) k) = gluedCoreSet p := by
  have h2pq : 2 * (p * q) + 1 ≤ k := by linarith
  have hr_small : ({.r} : Finset (GluedVertex p)) ∈ smallCuts (gluedEnds p q k) k := by
    rw [mem_smallCuts, card_edgeCut_glued_r hq hk]
    exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .r) (by simp) (v := .z) (by simp), by omega⟩
  have ht_small : ∀ i : Fin p,
      ({.t i} : Finset (GluedVertex p)) ∈ smallCuts (gluedEnds p q k) k := by
    intro i
    rw [mem_smallCuts, card_edgeCut_glued_t hq hk i]
    exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp) (v := .r) (by simp), by omega⟩
  have hC_small : gluedC p ∈ smallCuts (gluedEnds p q k) k := by
    rw [mem_smallCuts, card_edgeCut_gluedC hq hk]
    exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .z) (mem_gluedC.mpr (Or.inl rfl))
      (v := .r) (by simp [mem_gluedC]), by omega⟩
  have hr_core : ({.r} : Finset (GluedVertex p)) ∈ cores (smallCuts (gluedEnds p q k) k) := by
    rw [mem_cores, isCore_iff]
    refine ⟨hr_small, fun T hT hsub ↦ ?_⟩
    rcases (mem_smallCuts.mp hT).1.1 with ⟨v, hv⟩
    have hvr : v = .r := by simpa using hsub hv
    exact Subset.antisymm hsub (by simp [← hvr, hv])
  have ht_core : ∀ i : Fin p,
      ({.t i} : Finset (GluedVertex p)) ∈ cores (smallCuts (gluedEnds p q k) k) := by
    intro i
    rw [mem_cores, isCore_iff]
    refine ⟨ht_small i, fun T hT hsub ↦ ?_⟩
    rcases (mem_smallCuts.mp hT).1.1 with ⟨v, hv⟩
    have hvt : v = .t i := by simpa using hsub hv
    exact Subset.antisymm hsub (by simp [← hvt, hv])
  have hC_core : gluedC p ∈ cores (smallCuts (gluedEnds p q k) k) := by
    rw [mem_cores, isCore_iff]
    refine ⟨hC_small, fun T hT hsub ↦ ?_⟩
    by_contra hne
    have hT_lt : #(edgeCut (gluedEnds p q k) T) < k := (mem_smallCuts.mp hT).2
    have hrT : GluedVertex.r ∉ T := fun h ↦ by
      have := hsub h; simp [mem_gluedC] at this
    have hnotC : ¬ gluedC p ⊆ T := fun h ↦ hne (Subset.antisymm hsub h)
    by_cases hz : GluedVertex.z ∈ T
    · have hge := glued_case_z_mem_ge hp hk hrT hz hnotC
      omega
    · rcases (mem_smallCuts.mp hT).1.1 with ⟨v, hv⟩
      rcases mem_gluedC.mp (hsub hv) with rfl | ⟨i, rfl | rfl⟩
      · exact hz hv
      · have hti : GluedVertex.t i ∉ T := fun h ↦ by
          have := hsub h; simp [mem_gluedC] at this
        have hpc := petalCut_cases hq hk hrT hz i
        have hge : k ≤ petalCut p q k T i := by
          rcases hpc with h | h | h | h
          · exact absurd hv h.2.2.1
          · exact absurd h.1 hti
          · rcases h.1 with h' | h' | h' <;> exact absurd h'.1 hti
          · exact h
        have hsum : petalCut p q k T i ≤ ∑ j : Fin p, petalCut p q k T j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        rw [card_edgeCut_gluedEnds] at hT_lt
        omega
      · have hti : GluedVertex.t i ∉ T := fun h ↦ by
          have := hsub h; simp [mem_gluedC] at this
        have hpc := petalCut_cases hq hk hrT hz i
        have hge : k ≤ petalCut p q k T i := by
          rcases hpc with h | h | h | h
          · exact absurd hv h.2.2.2.1
          · exact absurd h.1 hti
          · rcases h.1 with h' | h' | h' <;> exact absurd h'.1 hti
          · exact h
        have hsum : petalCut p q k T i ≤ ∑ j : Fin p, petalCut p q k T j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        rw [card_edgeCut_gluedEnds] at hT_lt
        omega
  ext S
  simp only [mem_gluedCoreSet]
  constructor
  · intro hS
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hne_r, hne_C, hne_t⟩
    have hdisj_r := disjoint_of_mem_cores_smallCuts hS hr_core hne_r
    have hdisj_C := disjoint_of_mem_cores_smallCuts hS hC_core hne_C
    have hr : GluedVertex.r ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj_r h (by simp)
    have hz : GluedVertex.z ∉ S :=
      fun h ↦ Finset.disjoint_left.mp hdisj_C h (mem_gluedC.mpr (Or.inl rfl))
    have ht : ∀ i : Fin p, GluedVertex.t i ∉ S := fun i h ↦
      Finset.disjoint_left.mp (disjoint_of_mem_cores_smallCuts hS (ht_core i) (hne_t i))
        h (by simp)
    have hx : ∀ i : Fin p, GluedVertex.x i ∉ S := fun i h ↦
      Finset.disjoint_left.mp hdisj_C h (mem_gluedC.mpr (Or.inr ⟨i, Or.inl rfl⟩))
    have hy : ∀ i : Fin p, GluedVertex.y i ∉ S := fun i h ↦
      Finset.disjoint_left.mp hdisj_C h (mem_gluedC.mpr (Or.inr ⟨i, Or.inr rfl⟩))
    have hS_small : S ∈ smallCuts (gluedEnds p q k) k := (isCore_iff.mp (mem_cores.mp hS)).1
    have hS_lt : #(edgeCut (gluedEnds p q k) S) < k := (mem_smallCuts.mp hS_small).2
    rcases (mem_smallCuts.mp hS_small).1.1 with ⟨v, hv⟩
    rw [card_edgeCut_gluedEnds] at hS_lt
    cases v with
    | r => exact hr hv
    | z => exact hz hv
    | t i => exact ht i hv
    | x i => exact hx i hv
    | y i => exact hy i hv
    | b =>
      simp only [hr, hv, hz, not_false_eq_true, not_true_eq_false, ↓reduceIte] at hS_lt
      omega
    | a i =>
      have hpc := petalCut_cases hq hk hr hz i
      have hge : k ≤ petalCut p q k S i := by
        rcases hpc with h | h | h | h
        · exact absurd hv h.2.1
        · exact absurd h.1 (ht i)
        · rcases h.1 with h' | h' | h' <;> exact absurd h'.1 (ht i)
        · exact h
      have hsum : petalCut p q k S i ≤ ∑ j : Fin p, petalCut p q k S j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      omega
  · rintro (rfl | rfl | ⟨i, rfl⟩)
    · exact hr_core
    · exact hC_core
    · exact ht_core i

/-- Second part of Lemma 3:
`ℱ^r \ ℱ^r_C = {{t_1}, ..., {t_p}} ∪ 𝒜 ∪ {X_1, ..., X_p} ∪ {Y_1, ..., Y_p}`. -/
theorem glued_smallCutsNoR_sdiff_eq {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hk : 2 * p * q + 1 ≤ k) :
    cutsWithout (smallCuts (gluedEnds p q k) k) .r \
      cutsContainingWithout (smallCuts (gluedEnds p q k) k) (gluedC p) .r =
      (Finset.univ.image fun i : Fin p ↦ ({.t i} : Finset (GluedVertex p))) ∪
        gluedAFamily p ∪
        (Finset.univ.image (gluedX p)) ∪
        (Finset.univ.image (gluedY p)) := by
  have h2pq : 2 * (p * q) + 1 ≤ k := by linarith
  have h2q : 2 * q + 1 ≤ k := by nlinarith
  ext S
  simp only [mem_sdiff, mem_cutsWithout, mem_cutsContainingWithout, mem_smallCuts,
    mem_union, mem_image, mem_univ, true_and, gluedAFamily, mem_filter]
  constructor
  · rintro ⟨⟨⟨hS_nt, hS_lt⟩, hr⟩, hnotC⟩
    have hnotCsub : ¬ gluedC p ⊆ S := fun hsub ↦ hnotC ⟨⟨hS_nt, hS_lt⟩, hr, hsub⟩
    -- Case (i): `z ∈ S`.
    by_cases hz : GluedVertex.z ∈ S
    · exact absurd (glued_case_z_mem_ge hp hk hr hz hnotCsub) (not_le.mpr hS_lt)
    -- Case (ii): `z ∉ S`. Then also `b ∉ S`.
    have hb : GluedVertex.b ∉ S := by
      intro hb
      rw [card_edgeCut_gluedEnds] at hS_lt
      simp only [hr, hb, hz, not_false_eq_true, not_true_eq_false, ↓reduceIte] at hS_lt
      omega
    have hd_sum : #(edgeCut (gluedEnds p q k) S) = ∑ i : Fin p, petalCut p q k S i := by
      rw [card_edgeCut_gluedEnds]
      simp [hr, hb, hz]
    rw [hd_sum] at hS_lt
    -- Classify each petal `i`: none can contribute `≥ k`.
    have hlt_each : ∀ i : Fin p, petalCut p q k S i < k := fun i ↦
      lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)) hS_lt
    -- Check if some petal `i₀` has `petalCut = k - 1` (i.e. `{t_{i₀}}`, `X_{i₀}`, or `Y_{i₀}`).
    by_cases hbig : ∃ i₀ : Fin p, petalCut p q k S i₀ = k - 1
    · rcases hbig with ⟨i₀, hi₀⟩
      -- Every other petal `j ≠ i₀` must be empty in `S`, else `d(S) ≥ (k - 1) + 1 = k`.
      have hother : ∀ j : Fin p, j ≠ i₀ →
          GluedVertex.t j ∉ S ∧ GluedVertex.a j ∉ S ∧
          GluedVertex.x j ∉ S ∧ GluedVertex.y j ∉ S := by
        intro j hji
        rcases petalCut_cases hq hk hr hz j with h0 | hA | hB | hge
        · exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
        · have hpair : petalCut p q k S i₀ + petalCut p q k S j ≤
              ∑ l : Fin p, petalCut p q k S l :=
            Finset.add_le_sum (s := Finset.univ) (f := petalCut p q k S)
              (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀) (mem_univ j) hji.symm
          have h1 : 1 ≤ 2 * q - 1 := by omega
          have hAj := hA.2.2.2.2
          omega
        · have hpair : petalCut p q k S i₀ + petalCut p q k S j ≤
              ∑ l : Fin p, petalCut p q k S l :=
            Finset.add_le_sum (s := Finset.univ) (f := petalCut p q k S)
              (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀) (mem_univ j) hji.symm
          have hBj := hB.2
          omega
        · exact absurd hge (not_le.mpr (hlt_each j))
      -- Identify `S` from the case of petal `i₀`.
      rcases petalCut_cases hq hk hr hz i₀ with h0 | hA | ⟨hcase, _⟩ | hge
      · have h0' := h0.2.2.2.2; omega
      · have hA' := hA.2.2.2.2; omega
      · rcases hcase with ⟨ht, ha, hx, hy⟩ | ⟨ht, ha, hx, hy⟩ | ⟨ht, ha, hx, hy⟩
        · left; left; left; refine ⟨i₀, ?_⟩
          ext v; cases v with
          | r => simp [hr]
          | b => simp [hb]
          | z => simp [hz]
          | t j =>
            by_cases hji : j = i₀
            · subst hji; simp [ht]
            · simp [hji, (hother j hji).1]
          | a j =>
            by_cases hji : j = i₀
            · subst hji; simp [ha]
            · simp [(hother j hji).2.1]
          | x j =>
            by_cases hji : j = i₀
            · subst hji; simp [hx]
            · simp [(hother j hji).2.2.1]
          | y j =>
            by_cases hji : j = i₀
            · subst hji; simp [hy]
            · simp [(hother j hji).2.2.2]
        · left; right; refine ⟨i₀, ?_⟩
          ext v; cases v with
          | r => simp [gluedX, hr]
          | b => simp [gluedX, hb]
          | z => simp [gluedX, hz]
          | t j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedX, ht]
            · simp [gluedX, hji, (hother j hji).1]
          | a j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedX, ha]
            · simp [gluedX, hji, (hother j hji).2.1]
          | x j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedX, hx]
            · simp [gluedX, hji, (hother j hji).2.2.1]
          | y j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedX, hy]
            · simp [gluedX, (hother j hji).2.2.2]
        · right; refine ⟨i₀, ?_⟩
          ext v; cases v with
          | r => simp [gluedY, hr]
          | b => simp [gluedY, hb]
          | z => simp [gluedY, hz]
          | t j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedY, ht]
            · simp [gluedY, hji, (hother j hji).1]
          | a j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedY, ha]
            · simp [gluedY, hji, (hother j hji).2.1]
          | x j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedY, hx]
            · simp [gluedY, hji, (hother j hji).2.2.1]
          | y j =>
            by_cases hji : j = i₀
            · subst hji; simp [gluedY, hy]
            · simp [gluedY, hji, (hother j hji).2.2.2]
      · exact absurd hge (not_le.mpr (hlt_each i₀))
    · -- Otherwise every petal is either empty or `A_i`, so `S ∈ 𝒜`.
      push Not at hbig
      left; left; right
      let I : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ GluedVertex.t i ∈ S
      have hpetal_dich : ∀ i : Fin p,
          (GluedVertex.t i ∉ S ∧ GluedVertex.a i ∉ S ∧ GluedVertex.x i ∉ S ∧
            GluedVertex.y i ∉ S) ∨
          (GluedVertex.t i ∈ S ∧ GluedVertex.a i ∈ S ∧ GluedVertex.x i ∉ S ∧
            GluedVertex.y i ∉ S) := by
        intro i
        rcases petalCut_cases hq hk hr hz i with h0 | hA | hB | hge
        · exact Or.inl ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
        · exact Or.inr ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
        · exact absurd hB.2 (hbig i)
        · exact absurd hge (not_le.mpr (hlt_each i))
      have hS_eq : I.biUnion (gluedA p) = S := by
        ext v
        cases v with
        | r => simp [gluedA, hr]
        | b => simp [gluedA, hb]
        | z => simp [gluedA, hz]
        | t i => simp [I, gluedA]
        | a i =>
          have hmem : GluedVertex.a i ∈ I.biUnion (gluedA p) ↔ GluedVertex.t i ∈ S := by
            simp [I, gluedA]
          rw [hmem]
          rcases hpetal_dich i with ⟨ht, ha, _, _⟩ | ⟨ht, ha, _, _⟩
          · exact iff_of_false ht ha
          · exact iff_of_true ht ha
        | x i =>
          simp only [mem_biUnion, gluedA, mem_insert, mem_singleton, reduceCtorEq, or_self,
            and_false, exists_false, false_iff]
          rcases hpetal_dich i with ⟨_, _, hx, _⟩ | ⟨_, _, hx, _⟩ <;> exact hx
        | y i =>
          simp only [mem_biUnion, gluedA, mem_insert, mem_singleton, reduceCtorEq, or_self,
            and_false, exists_false, false_iff]
          rcases hpetal_dich i with ⟨_, _, _, hy⟩ | ⟨_, _, _, hy⟩ <;> exact hy
      have hI_ne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.biUnion_empty] at hS_eq
        rcases hS_nt.1 with ⟨v, hv⟩
        rw [← hS_eq] at hv
        simp at hv
      exact ⟨I, hI_ne, hS_eq⟩
  · rintro (((⟨i, rfl⟩ | ⟨I, hI_ne, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨⟨⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp) (v := .r) (by simp),
        ?_⟩, by simp⟩, ?_⟩
      · rw [card_edgeCut_glued_t hq hk i]; omega
      · rintro ⟨_, _, hsub⟩
        have : (GluedVertex.z : GluedVertex p) ∈ ({.t i} : Finset (GluedVertex p)) :=
          hsub (mem_gluedC.mpr (Or.inl rfl))
        simp at this
    · rcases hI_ne with ⟨i₀, hi₀⟩
      refine ⟨⟨⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i₀)
          (mem_biUnion.mpr ⟨i₀, hi₀, by simp [gluedA]⟩)
          (v := .r) (by simp [gluedA]), ?_⟩, by simp [gluedA]⟩, ?_⟩
      · rw [card_edgeCut_biUnion_gluedA hq I]
        have hcard : #I ≤ p := by
          calc #I ≤ #(Finset.univ : Finset (Fin p)) := card_le_card (subset_univ I)
          _ = p := by simp
        have hmul : #I * (2 * q - 1) ≤ p * (2 * q - 1) := Nat.mul_le_mul_right _ hcard
        have hlt : p * (2 * q - 1) < 2 * p * q + 1 := by
          have : p * (2 * q - 1) ≤ p * (2 * q) := Nat.mul_le_mul_left p (Nat.sub_le _ _)
          linarith
        omega
      · rintro ⟨_, _, hsub⟩
        have : (GluedVertex.z : GluedVertex p) ∈ I.biUnion (gluedA p) :=
          hsub (mem_gluedC.mpr (Or.inl rfl))
        simp [gluedA] at this
    · refine ⟨⟨⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp [gluedX])
          (v := .r) (by simp [gluedX]), ?_⟩, by simp [gluedX]⟩, ?_⟩
      · rw [card_edgeCut_gluedX hq hk i]; omega
      · rintro ⟨_, _, hsub⟩
        have : (GluedVertex.z : GluedVertex p) ∈ gluedX p i :=
          hsub (mem_gluedC.mpr (Or.inl rfl))
        simp [gluedX] at this
    · refine ⟨⟨⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp [gluedY])
          (v := .r) (by simp [gluedY]), ?_⟩, by simp [gluedY]⟩, ?_⟩
      · rw [card_edgeCut_gluedY hq hk i]; omega
      · rintro ⟨_, _, hsub⟩
        have : (GluedVertex.z : GluedVertex p) ∈ gluedY p i :=
          hsub (mem_gluedC.mpr (Or.inl rfl))
        simp [gluedY] at this

/-- **Lemma 3** (`\label{l:cores'}`, `main.tex:386–393`):
The family of `ℱ`-cores is `𝒞 = {{r}, {t_1}, ..., {t_p}, C}` and
`ℱ^r \ ℱ^r_C = {{t_1}, ..., {t_p}} ∪ 𝒜 ∪ {X_1, ..., X_p} ∪ {Y_1, ..., Y_p}`. -/
theorem lemma_cores_glued {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    cores (smallCuts (gluedEnds p q k) k) = gluedCoreSet p ∧
      cutsWithout (smallCuts (gluedEnds p q k) k) .r \
        cutsContainingWithout (smallCuts (gluedEnds p q k) k) (gluedC p) .r =
        (Finset.univ.image fun i : Fin p ↦ ({.t i} : Finset (GluedVertex p))) ∪
          gluedAFamily p ∪
          (Finset.univ.image (gluedX p)) ∪
          (Finset.univ.image (gluedY p)) :=
  ⟨glued_cores_eq hp hq hk, glued_smallCutsNoR_sdiff_eq hp hq hk⟩

/-- The `4p + 1` links `L = L_red ∪ L_blue` of the glued `p`-copy instance (`main.tex:337–340`). -/
inductive GluedLink (p : ℕ) where
  | tx (i : Fin p)
  | ay (i : Fin p)
  | yr (i : Fin p)
  | tb (i : Fin p)
  | rz
  deriving DecidableEq, Repr

/-- Explicit equivalence `GluedLink p ≃ Unit ⊕ (Fin 4 × Fin p)`. -/
def gluedLinkEquiv (p : ℕ) : GluedLink p ≃ Unit ⊕ (Fin 4 × Fin p) where
  toFun
    | .rz => Sum.inl ()
    | .tx i => Sum.inr (0, i)
    | .ay i => Sum.inr (1, i)
    | .yr i => Sum.inr (2, i)
    | .tb i => Sum.inr (3, i)
  invFun
    | Sum.inl () => .rz
    | Sum.inr (⟨0, _⟩, i) => .tx i
    | Sum.inr (⟨1, _⟩, i) => .ay i
    | Sum.inr (⟨2, _⟩, i) => .yr i
    | Sum.inr (⟨3, _⟩, i) => .tb i
  left_inv e := by cases e <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | ⟨j, i⟩
    · rfl
    · fin_cases j <;> rfl

instance instFintypeGluedLink (p : ℕ) : Fintype (GluedLink p) :=
  Fintype.ofEquiv _ (gluedLinkEquiv p).symm

/-- Endpoints of each link in the glued instance (`main.tex:337–340`). -/
def gluedLinkEnds (p : ℕ) : GluedLink p → Sym2 (GluedVertex p)
  | .tx i => s(.t i, .x i)
  | .ay i => s(.a i, .y i)
  | .yr i => s(.y i, .r)
  | .tb i => s(.t i, .b)
  | .rz => s(.r, .z)

/-- Endpoint pair of red link `t_i x_i`. -/
@[simp] theorem gluedLinkEnds_tx (p : ℕ) (i : Fin p) :
    gluedLinkEnds p (.tx i) = s(.t i, .x i) := by rfl

/-- Endpoint pair of red link `a_i y_i`. -/
@[simp] theorem gluedLinkEnds_ay (p : ℕ) (i : Fin p) :
    gluedLinkEnds p (.ay i) = s(.a i, .y i) := by rfl

/-- Endpoint pair of red link `y_i r`. -/
@[simp] theorem gluedLinkEnds_yr (p : ℕ) (i : Fin p) :
    gluedLinkEnds p (.yr i) = s(.y i, .r) := by rfl

/-- Endpoint pair of blue link `t_i b`. -/
@[simp] theorem gluedLinkEnds_tb (p : ℕ) (i : Fin p) :
    gluedLinkEnds p (.tb i) = s(.t i, .b) := by rfl

/-- Endpoint pair of blue link `r z`. -/
@[simp] theorem gluedLinkEnds_rz (p : ℕ) :
    gluedLinkEnds p .rz = s(.r, .z) := by rfl

/-- No link in the glued instance is a self-loop. -/
theorem gluedLinkEnds_not_isDiag (p : ℕ) (e : GluedLink p) : ¬ (gluedLinkEnds p e).IsDiag := by
  cases e <;> simp [gluedLinkEnds]

/-- Distinct links in `GluedLink p` connect distinct unordered vertex pairs (so `L` is a simple
set of links on `V`). -/
theorem gluedLinkEnds_injective (p : ℕ) : Function.Injective (gluedLinkEnds p) := by
  intro e₁ e₂ h
  cases e₁ <;> cases e₂ <;> simp [gluedLinkEnds] at h <;> simp [h]

/-- Exact link costs `c_e` of the glued instance (`main.tex:339–340`):
links `a_i y_i` and `t_i b` have cost `1`; all other links (`t_i x_i`, `y_i r`, `r z`)
have cost `2`. -/
def gluedLinkCost (p : ℕ) : GluedLink p → ℝ
  | .tx _ => 2
  | .ay _ => 1
  | .yr _ => 2
  | .tb _ => 1
  | .rz => 2

/-- Cost of red link `t_i x_i` is `2`. -/
@[simp] theorem gluedLinkCost_tx (p : ℕ) (i : Fin p) : gluedLinkCost p (.tx i) = 2 := by rfl

/-- Cost of red link `a_i y_i` is `1`. -/
@[simp] theorem gluedLinkCost_ay (p : ℕ) (i : Fin p) : gluedLinkCost p (.ay i) = 1 := by rfl

/-- Cost of red link `y_i r` is `2`. -/
@[simp] theorem gluedLinkCost_yr (p : ℕ) (i : Fin p) : gluedLinkCost p (.yr i) = 2 := by rfl

/-- Cost of blue link `t_i b` is `1`. -/
@[simp] theorem gluedLinkCost_tb (p : ℕ) (i : Fin p) : gluedLinkCost p (.tb i) = 1 := by rfl

/-- Cost of blue link `r z` is `2`. -/
@[simp] theorem gluedLinkCost_rz (p : ℕ) : gluedLinkCost p .rz = 2 := by rfl

/-- Every link cost in the glued instance is nonnegative. -/
theorem gluedLinkCost_nonneg (p : ℕ) (e : GluedLink p) : 0 ≤ gluedLinkCost p e := by
  cases e <;> simp [gluedLinkCost]

/-- The red link set `L_red = {t_i x_i, a_i y_i, y_i r : i ∈ Fin p}`. -/
def gluedRedLinks (p : ℕ) : Finset (GluedLink p) :=
  (Finset.univ.image GluedLink.tx) ∪
    (Finset.univ.image GluedLink.ay) ∪
    (Finset.univ.image GluedLink.yr)

/-- The blue link set `L_blue = {t_i b : i ∈ Fin p} ∪ {rz}`. -/
def gluedBlueLinks (p : ℕ) : Finset (GluedLink p) :=
  insert .rz (Finset.univ.image GluedLink.tb)

/-- Membership in `gluedRedLinks`. -/
theorem mem_gluedRedLinks {p : ℕ} {e : GluedLink p} :
    e ∈ gluedRedLinks p ↔ (∃ i, e = .tx i) ∨ (∃ i, e = .ay i) ∨ (∃ i, e = .yr i) := by
  simp [gluedRedLinks, eq_comm]

/-- Membership in `gluedBlueLinks`. -/
theorem mem_gluedBlueLinks {p : ℕ} {e : GluedLink p} :
    e ∈ gluedBlueLinks p ↔ e = .rz ∨ ∃ i, e = .tb i := by
  simp [gluedBlueLinks, eq_comm]

/-- `L_red` and `L_blue` are disjoint. -/
theorem disjoint_gluedRedLinks_blue (p : ℕ) : Disjoint (gluedRedLinks p) (gluedBlueLinks p) := by
  rw [Finset.disjoint_left]
  intro e heR heB
  rw [mem_gluedRedLinks] at heR
  rw [mem_gluedBlueLinks] at heB
  cases e <;> simp at heR heB

/-- `L_red ∪ L_blue = univ`. -/
theorem gluedRedLinks_union_blue (p : ℕ) :
    gluedRedLinks p ∪ gluedBlueLinks p = Finset.univ := by
  ext e
  simp only [mem_union, mem_gluedRedLinks, mem_gluedBlueLinks, mem_univ, iff_true]
  cases e <;> simp

/-- Total cost `c(L_red) = 5p` (`main.tex:303, 497`). -/
theorem linkCost_gluedRedLinks (p : ℕ) :
    linkCost (gluedLinkCost p) (gluedRedLinks p) = 5 * (p : ℝ) := by
  have hd1 : Disjoint (Finset.univ.image (GluedLink.tx (p := p)))
      (Finset.univ.image (GluedLink.ay (p := p))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [mem_image, mem_univ, true_and] at h1 h2
    rcases h1 with ⟨i, rfl⟩
    rcases h2 with ⟨j, h⟩
    cases h
  have hd2 : Disjoint ((Finset.univ.image (GluedLink.tx (p := p))) ∪
      (Finset.univ.image (GluedLink.ay (p := p))))
      (Finset.univ.image (GluedLink.yr (p := p))) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [mem_union, mem_image, mem_univ, true_and] at h1 h2
    rcases h2 with ⟨j, rfl⟩
    rcases h1 with ⟨i, h⟩ | ⟨i, h⟩ <;> cases h
  rw [gluedRedLinks, linkCost_union hd2, linkCost_union hd1,
    linkCost_image (fun _ _ _ _ h ↦ GluedLink.tx.inj h),
    linkCost_image (fun _ _ _ _ h ↦ GluedLink.ay.inj h),
    linkCost_image (fun _ _ _ _ h ↦ GluedLink.yr.inj h)]
  simp only [gluedLinkCost_tx, gluedLinkCost_ay, gluedLinkCost_yr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Generic cost formula on `gluedBlueLinks p` for any link cost function `f`. -/
theorem linkCost_gluedBlueLinks_of (p : ℕ) (f : GluedLink p → ℝ) :
    linkCost f (gluedBlueLinks p) = f .rz + ∑ i : Fin p, f (.tb i) := by
  have hnot : (GluedLink.rz : GluedLink p) ∉ Finset.univ.image GluedLink.tb := by
    simp
  rw [gluedBlueLinks, linkCost_insert hnot,
    linkCost_image (fun _ _ _ _ h ↦ GluedLink.tb.inj h)]

/-- Total cost `c(L_blue) = p + 2` (`main.tex:304, 499`). -/
theorem linkCost_gluedBlueLinks (p : ℕ) :
    linkCost (gluedLinkCost p) (gluedBlueLinks p) = (p : ℝ) + 2 := by
  rw [linkCost_gluedBlueLinks_of]
  simp only [gluedLinkCost_rz, gluedLinkCost_tb, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `L_red` is an inclusion-minimal feasible cover of the glued instance's small cuts. -/
theorem glued_red_isMinimalCover {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hk : 2 * p * q + 1 ≤ k) :
    IsMinimalCover (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k) (gluedRedLinks p) := by
  have hcov : CoversFamily (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k)
      (gluedRedLinks p) := by
    rw [coversFamily_iff_cutsWithout (compl_mem_smallCuts_iff (gluedEnds p q k) k) .r,
      coversFamily_iff]
    intro S hS
    rw [coversCut_iff]
    by_cases hC : gluedC p ⊆ S
    · let i₀ : Fin p := ⟨0, hp⟩
      refine ⟨.yr i₀, mem_gluedRedLinks.mpr (Or.inr (Or.inr ⟨i₀, rfl⟩)), mem_edgeCut.mpr ?_⟩
      exact ⟨.y i₀, hC (mem_gluedC.mpr (Or.inr ⟨i₀, Or.inr rfl⟩)), .r,
        mem_compl.mpr (mem_cutsWithout.mp hS).2, rfl⟩
    · have hmem : S ∈ cutsWithout (smallCuts (gluedEnds p q k) k) .r \
          cutsContainingWithout (smallCuts (gluedEnds p q k) k) (gluedC p) .r := by
        rw [mem_sdiff, mem_cutsContainingWithout]
        exact ⟨hS, fun ⟨_, _, h⟩ ↦ hC h⟩
      rw [glued_smallCutsNoR_sdiff_eq hp hq hk] at hmem
      simp only [mem_union, mem_image, mem_univ, true_and, gluedAFamily, mem_filter] at hmem
      rcases hmem with ((⟨i, rfl⟩ | ⟨I, ⟨i, hiI⟩, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨.tx i, mem_gluedRedLinks.mpr (Or.inl ⟨i, rfl⟩),
          mem_edgeCut.mpr ⟨.t i, by simp, .x i, by simp, rfl⟩⟩
      · exact ⟨.tx i, mem_gluedRedLinks.mpr (Or.inl ⟨i, rfl⟩),
          mem_edgeCut.mpr ⟨.t i, mem_biUnion.mpr ⟨i, hiI, by simp [gluedA]⟩,
            .x i, by simp [gluedA], rfl⟩⟩
      · exact ⟨.ay i, mem_gluedRedLinks.mpr (Or.inr (Or.inl ⟨i, rfl⟩)),
          mem_edgeCut.mpr ⟨.a i, by simp [gluedX], .y i, by simp [gluedX], rfl⟩⟩
      · exact ⟨.yr i, mem_gluedRedLinks.mpr (Or.inr (Or.inr ⟨i, rfl⟩)),
          mem_edgeCut.mpr ⟨.y i, by simp [gluedY], .r, by simp [gluedY], rfl⟩⟩
  rw [isMinimalCover_iff]
  refine ⟨hcov, fun e he hcov' ↦ ?_⟩
  rw [coversFamily_iff] at hcov'
  rw [mem_gluedRedLinks] at he
  rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have ht_mem : ({.t i} : Finset (GluedVertex p)) ∈ smallCuts (gluedEnds p q k) k := by
      rw [mem_smallCuts, card_edgeCut_glued_t hq hk i]
      exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp) (v := .r) (by simp),
        by omega⟩
    rcases coversCut_iff.mp (hcov' {.t i} ht_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase, mem_gluedRedLinks] at hl
    rcases hl with ⟨hne, ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut
      have hji : j = i := by simpa using hcut
      exact hne (congrArg GluedLink.tx hji)
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
  · have hX_mem : gluedX p i ∈ smallCuts (gluedEnds p q k) k := by
      rw [mem_smallCuts, card_edgeCut_gluedX hq hk i]
      exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp [gluedX])
        (v := .r) (by simp [gluedX]), by omega⟩
    rcases coversCut_iff.mp (hcov' (gluedX p i) hX_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase, mem_gluedRedLinks] at hl
    rcases hl with ⟨hne, ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut
      by_cases hji : j = i <;> simp [gluedX, hji] at hcut
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut
      have hji : j = i := by simpa [gluedX] using hcut
      exact hne (congrArg GluedLink.ay hji)
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut; simp [gluedX] at hcut
  · have hY_mem : gluedY p i ∈ smallCuts (gluedEnds p q k) k := by
      rw [mem_smallCuts, card_edgeCut_gluedY hq hk i]
      exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp [gluedY])
        (v := .r) (by simp [gluedY]), by omega⟩
    rcases coversCut_iff.mp (hcov' (gluedY p i) hY_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase, mem_gluedRedLinks] at hl
    rcases hl with ⟨hne, ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩⟩
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut
      by_cases hji : j = i <;> simp [gluedY, hji] at hcut
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut
      by_cases hji : j = i <;> simp [gluedY, hji] at hcut
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut
      have hji : j = i := by simpa [gluedY] using hcut
      exact hne (congrArg GluedLink.yr hji)

/-- `L_blue` is an inclusion-minimal feasible cover of the glued instance's small cuts. -/
theorem glued_blue_isMinimalCover {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hk : 2 * p * q + 1 ≤ k) :
    IsMinimalCover (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k) (gluedBlueLinks p) := by
  have hcov : CoversFamily (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k)
      (gluedBlueLinks p) := by
    rw [coversFamily_iff_cutsWithout (compl_mem_smallCuts_iff (gluedEnds p q k) k) .r,
      coversFamily_iff]
    intro S hS
    rw [coversCut_iff]
    by_cases hC : gluedC p ⊆ S
    · refine ⟨.rz, mem_gluedBlueLinks.mpr (Or.inl rfl), mem_edgeCut.mpr ?_⟩
      exact ⟨.z, hC (mem_gluedC.mpr (Or.inl rfl)), .r, mem_compl.mpr (mem_cutsWithout.mp hS).2,
        by simp [gluedLinkEnds, Sym2.eq_swap]⟩
    · have hmem : S ∈ cutsWithout (smallCuts (gluedEnds p q k) k) .r \
          cutsContainingWithout (smallCuts (gluedEnds p q k) k) (gluedC p) .r := by
        rw [mem_sdiff, mem_cutsContainingWithout]
        exact ⟨hS, fun ⟨_, _, h⟩ ↦ hC h⟩
      rw [glued_smallCutsNoR_sdiff_eq hp hq hk] at hmem
      simp only [mem_union, mem_image, mem_univ, true_and, gluedAFamily, mem_filter] at hmem
      rcases hmem with ((⟨i, rfl⟩ | ⟨I, ⟨i, hiI⟩, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨.tb i, mem_gluedBlueLinks.mpr (Or.inr ⟨i, rfl⟩),
          mem_edgeCut.mpr ⟨.t i, by simp, .b, by simp, rfl⟩⟩
      · exact ⟨.tb i, mem_gluedBlueLinks.mpr (Or.inr ⟨i, rfl⟩),
          mem_edgeCut.mpr ⟨.t i, mem_biUnion.mpr ⟨i, hiI, by simp [gluedA]⟩,
            .b, by simp [gluedA], rfl⟩⟩
      · exact ⟨.tb i, mem_gluedBlueLinks.mpr (Or.inr ⟨i, rfl⟩),
          mem_edgeCut.mpr ⟨.t i, by simp [gluedX], .b, by simp [gluedX], rfl⟩⟩
      · exact ⟨.tb i, mem_gluedBlueLinks.mpr (Or.inr ⟨i, rfl⟩),
          mem_edgeCut.mpr ⟨.t i, by simp [gluedY], .b, by simp [gluedY], rfl⟩⟩
  rw [isMinimalCover_iff]
  refine ⟨hcov, fun e he hcov' ↦ ?_⟩
  rw [coversFamily_iff] at hcov'
  rw [mem_gluedBlueLinks] at he
  rcases he with rfl | ⟨i, rfl⟩
  · have hr_mem : ({.r} : Finset (GluedVertex p))ᶜ ∈ smallCuts (gluedEnds p q k) k := by
      rw [compl_mem_smallCuts_iff, mem_smallCuts, card_edgeCut_glued_r hq hk]
      exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .r) (by simp) (v := .z) (by simp), by omega⟩
    rcases coversCut_iff.mp (hcov' ({.r} : Finset (GluedVertex p))ᶜ hr_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase, mem_gluedBlueLinks] at hl
    rcases hl with ⟨hne, rfl | ⟨j, rfl⟩⟩
    · exact hne rfl
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
  · have ht_mem : ({.t i} : Finset (GluedVertex p)) ∈ smallCuts (gluedEnds p q k) k := by
      rw [mem_smallCuts, card_edgeCut_glued_t hq hk i]
      exact ⟨glued_isNonTrivialCut_of_mem_notMem (u := .t i) (by simp) (v := .r) (by simp),
        by omega⟩
    rcases coversCut_iff.mp (hcov' {.t i} ht_mem) with ⟨l, hl, hcut⟩
    rw [mem_erase, mem_gluedBlueLinks] at hl
    rcases hl with ⟨hne, rfl | ⟨j, rfl⟩⟩
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut; simp at hcut
    · rw [mem_edgeCut, gluedLinkEnds, exists_crosses_mk_iff] at hcut
      have hji : j = i := by simpa using hcut
      exact hne (congrArg GluedLink.tb hji)

/-- **Lemma 4** (`\label{l:feasible'}`, `main.tex:454–456`):
Each one of the link sets `L_red` and `L_blue` is an inclusion-minimal feasible solution for
the glued `p`-copy instance. -/
theorem lemma_feasible_glued {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 2 * p * q + 1 ≤ k) :
    IsMinimalCover (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k) (gluedRedLinks p) ∧
      IsMinimalCover (gluedLinkEnds p) (smallCuts (gluedEnds p q k) k) (gluedBlueLinks p) :=
  ⟨glued_red_isMinimalCover hp hq hk, glued_blue_isMinimalCover hp hq hk⟩

end Papers.arxiv_2512_08350
