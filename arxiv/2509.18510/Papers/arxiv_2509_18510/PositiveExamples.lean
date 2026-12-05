module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Detherage, "Curvature of basis
   exchange walks", arXiv:2509.18510, https://arxiv.org/abs/2509.18510. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_18510.LowerBound
public import Papers.arxiv_2509_18510.UpperBound
public import PaperLib.Combinatorics.Matroid.Rank

import Mathlib.Data.Sym.Sym2.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Examples of Non-Negatively and Positively Curved Basis Exchange Walks

This module formalizes Sections 4.1–4.3 of Isabel Detherage, *"Curvature of basis exchange walks"*
(`arXiv:2509.18510`) under standard Lean axioms, together with the exact uniform-matroid curvature
identity and a concrete `Matroid.unif 1 2` disproof of the minimum phrasing in Definition 2.6:

1. **Smallness bounds** (`Section 4.1`):
   - Corollary 4.1: `ollivierRicci_rank_two_pos` (`κ > 0` for rank `2`).
   - Corollary 4.2: `ollivierRicci_ncard_le_seven_pos` and
     `ollivierRicci_ncard_le_seven_nonneg` (`κ > 0`, hence `κ ≥ 0`, for `0 < M.rank` and
     `M.E.ncard ≤ 7`).
   - Corollary 4.3: `graphicMatroid_ncard_ground_le_six`,
     `ollivierRicci_graphicMatroid_card_le_four_pos`, and
     `ollivierRicci_graphicMatroid_card_le_four_nonneg` (`κ > 0`, hence `κ ≥ 0`, for graphic
     matroids of simple graphs on at most `4` vertices).
2. **Uniform matroids** (`Section 4.2`, Lemma 4.4):
   - Lower bounds `ollivierRicci_unifOn_ge` and `ollivierRicci_unif_ge`:
     `κ ≥ 1 - (k - 1)(n - k) / (k(n - k + 1))` for `0 < k ≤ n`.
   - Exactness `ollivierRicci_unifOn_eq` and `ollivierRicci_unif_eq` for `0 < k < n`, combining
     `LowerBound` and `UpperBound` via `exchangeA = ∅`.
   - Concrete Definition 2.6 erratum disproof on `Matroid.unif 1 2`:
     `not_exists_isLeast_unif_one_two`.
3. **Vámoš matroid** (`Section 4.3`, Lemma 4.5):
   - `vamosMatroid_pairOllivierRicci_ge_quarter`, `ollivierRicci_vamosMatroid_ge_quarter`, and
     `ollivierRicci_vamosMatroid_pos` (`κ ≥ 1 / 4 > 0`).

## Source correspondence

In `arXiv:2509.18510`, Section 4:
- Section 4.1, Corollaries 4.1–4.3: `ollivierRicci_rank_two_pos`,
  `ollivierRicci_ncard_le_seven_pos`, `ollivierRicci_ncard_le_seven_nonneg`,
  `ollivierRicci_graphicMatroid_card_le_four_pos`,
  `ollivierRicci_graphicMatroid_card_le_four_nonneg`.
- Section 4.2, Lemma 4.4: `ollivierRicci_unifOn_ge`, `ollivierRicci_unif_ge`,
  `ollivierRicci_unifOn_eq`, `ollivierRicci_unif_eq`.
- Section 2.2, Definition 2.6 concrete witness on `U_{1,2}`: `not_exists_isLeast_unif_one_two`.
- Section 4.3, Lemma 4.5: `vamosMatroid_pairOllivierRicci_ge_quarter`,
  `ollivierRicci_vamosMatroid_ge_quarter`, `ollivierRicci_vamosMatroid_pos`.

## Formalization Notes

On `Matroid.unif 1 2`, the basis exchange walk has positive rank `1` and global Ollivier–Ricci
curvature `κ = 1`, which is the *greatest* (`IsGreatest`) contraction constant `c` satisfying
`W₁(P(S, ·), P(T, ·)) ≤ (1 - c) · d(S, T)`, whereas no *least* (`IsLeast`) such constant exists
(`not_exists_isLeast_unif_one_two`), illustrating the Definition 2.6 phrasing erratum.
-/

public section

namespace Papers.arxiv_2509_18510

open ProbabilityTheory Set
open scoped BigOperators

/-! ### 1. Non-Negative and Positive Curvature from Smallness (`Corollaries 4.1–4.3`) -/

section SmallMatroids

private lemma rank_le_ncard_ground {α : Type*} (M : Matroid α) [M.Finite] :
    M.rank ≤ M.E.ncard := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  simpa only [hB.ncard_eq_rank] using Set.ncard_le_ncard hB.subset_ground M.ground_finite

/-- **Rank-`2` positivity (Corollary 4.1)**: the basis exchange walk on any finite rank-`2`
matroid has strictly positive Ollivier–Ricci curvature. -/
theorem ollivierRicci_rank_two_pos {α : Type*} (M : Matroid α) [M.Finite]
    (hrk : M.rank = 2) :
    0 < Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M)
      (M.basisExchangeWalk (by omega)) := by
  have hrk_pos : 0 < M.rank := by omega
  have hle : M.rank ≤ M.E.ncard := rank_le_ncard_ground M
  rcases Nat.lt_trichotomy M.E.ncard (M.rank + 1) with hlt | heq | hgt
  · rw [ollivierRicci_eq_top_of_eq_rank M hrk_pos (by omega)]
    exact WithTop.coe_lt_top 0
  · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_)
      (ollivierRicci_ge_of_eq_rank_add_one M hrk_pos heq)
    rw [hrk]; norm_num
  · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_)
      (ollivierRicci_ge_of_gt_rank_add_one M hrk_pos hgt)
    have hn : (3 : ℝ) < M.E.ncard := by exact_mod_cast (by omega : 3 < M.E.ncard)
    have heq0 : (-1 + 2 / ((2 : ℕ) : ℝ) +
        3 * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) * ((M.E.ncard : ℝ) - ((2 : ℕ) : ℝ) + 1)) :
          ℝ) = 3 / (2 * ((M.E.ncard : ℝ) - 2 + 1)) := by norm_num
    rw [hrk, heq0]
    exact div_pos (by norm_num) (by linarith)

/-- **Small ground-set positivity (Corollary 4.2, strict form)**: the basis exchange walk on any
finite positive-rank matroid on at most `7` elements has strictly positive Ollivier–Ricci
curvature. -/
theorem ollivierRicci_ncard_le_seven_pos {α : Type*} (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) (hn : M.E.ncard ≤ 7) :
    0 < Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M)
      (M.basisExchangeWalk hrk) := by
  have hle : M.rank ≤ M.E.ncard := rank_le_ncard_ground M
  rcases Nat.lt_trichotomy M.E.ncard (M.rank + 1) with hlt | heq | hgt
  · rw [ollivierRicci_eq_top_of_eq_rank M hrk (by omega)]
    exact WithTop.coe_lt_top 0
  · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_)
      (ollivierRicci_ge_of_eq_rank_add_one M hrk heq)
    exact one_div_pos.mpr (Nat.cast_pos.mpr hrk)
  · refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_)
      (ollivierRicci_ge_of_gt_rank_add_one M hrk hgt)
    have hk_le5 : M.rank ≤ 5 := by omega
    have hk_pos : (0 : ℝ) < M.rank := Nat.cast_pos.mpr hrk
    have hk_ne : (M.rank : ℝ) ≠ 0 := hk_pos.ne'
    have hn_le7 : (M.E.ncard : ℝ) ≤ 7 := by exact_mod_cast hn
    have hgt_r : (M.rank : ℝ) + 1 < M.E.ncard := by exact_mod_cast hgt
    have hsub_ne : (M.E.ncard : ℝ) - (M.rank : ℝ) + 1 ≠ 0 := by linarith
    have hden_pos : (0 : ℝ) < (M.rank : ℝ) * ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1) :=
      mul_pos hk_pos (by linarith)
    have hrew :
        -1 + 2 / (M.rank : ℝ) +
          3 * ((M.rank : ℝ) - 1) / ((M.rank : ℝ) * ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1)) =
        ((2 - (M.rank : ℝ)) * ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1) + 3 * ((M.rank : ℝ) - 1)) /
          ((M.rank : ℝ) * ((M.E.ncard : ℝ) - (M.rank : ℝ) + 1)) := by
      field_simp; ring
    rw [hrew]
    refine div_pos ?_ hden_pos
    interval_cases hk : M.rank <;> norm_num <;> linarith

/-- **Small ground-set non-negativity (Corollary 4.2)**: the basis exchange walk on any finite
positive-rank matroid on at most `7` elements has non-negative Ollivier–Ricci curvature. -/
theorem ollivierRicci_ncard_le_seven_nonneg {α : Type*} (M : Matroid α) [M.Finite]
    (hrk : 0 < M.rank) (hn : M.E.ncard ≤ 7) :
    0 ≤ Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M)
      (M.basisExchangeWalk hrk) :=
  (ollivierRicci_ncard_le_seven_pos M hrk hn).le

/-- The graphic matroid of any simple graph on at most `4` vertices has at most `6` ground
elements (edges). -/
theorem graphicMatroid_ncard_ground_le_six {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 4) :
    G.graphicMatroid.E.ncard ≤ 6 := by
  have hsub : G.edgeSet ⊆ (@Sym2.diagSet V)ᶜ := fun e he hdiag ↦
    G.not_isDiag_of_mem_edgeSet he hdiag
  have hfin_sym2 : Finite (Sym2 V) := Sym2.finite_sym2_iff.mpr inferInstance
  have hfin_compl : ((@Sym2.diagSet V)ᶜ).Finite := Set.toFinite _
  have hle : G.graphicMatroid.E.ncard ≤ ((@Sym2.diagSet V)ᶜ).ncard := by
    rw [SimpleGraph.graphicMatroid_ground]
    exact Set.ncard_le_ncard hsub hfin_compl
  have hid := Sym2.two_mul_encard_diagSet_compl_add_enatCard V
  rw [← hfin_compl.cast_ncard_eq, ENat.card_eq_coe_natCard] at hid
  have hnat_id : 2 * ((@Sym2.diagSet V)ᶜ).ncard + Nat.card V = Nat.card V * Nat.card V := by
    exact_mod_cast hid
  have hbound : ((@Sym2.diagSet V)ᶜ).ncard ≤ 6 := by
    interval_cases hcard : Nat.card V <;> omega
  exact hle.trans hbound

/-- **Small graphic-matroid positivity (Corollary 4.3, strict form)**: the basis exchange walk
on the graphic matroid of any simple graph on at most `4` vertices with positive rank has
strictly positive Ollivier–Ricci curvature. -/
theorem ollivierRicci_graphicMatroid_card_le_four_pos {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 4) (hrk : 0 < G.graphicMatroid.rank) :
    0 < Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph G.graphicMatroid)
      (G.graphicMatroid.basisExchangeWalk hrk) :=
  ollivierRicci_ncard_le_seven_pos G.graphicMatroid hrk
    ((graphicMatroid_ncard_ground_le_six G hV).trans (by omega))

/-- **Small graphic-matroid non-negativity (Corollary 4.3)**: the basis exchange walk on the
graphic matroid of any simple graph on at most `4` vertices with positive rank has non-negative
Ollivier–Ricci curvature. -/
theorem ollivierRicci_graphicMatroid_card_le_four_nonneg {V : Type*} [Finite V]
    (G : SimpleGraph V) (hV : Nat.card V ≤ 4) (hrk : 0 < G.graphicMatroid.rank) :
    0 ≤ Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph G.graphicMatroid)
      (G.graphicMatroid.basisExchangeWalk hrk) :=
  (ollivierRicci_graphicMatroid_card_le_four_pos G hV hrk).le

end SmallMatroids

/-! ### 2. Uniform Matroid Curvature (`Lemma 4.4`, Exact Identity, and `U_{1,2}` Erratum Witness) -/

section UniformMatroid

private lemma unifOn_rank_eq {α : Type*} {E : Set α} (hE : E.Finite) (k : ℕ) :
    (Matroid.unifOn E k).rank = min E.ncard k := by
  rw [← (Matroid.unifOn E k).rk_ground, Matroid.unifOn_ground, Matroid.unifOn_rk_eq hE,
    Set.inter_self]

private lemma unifOn_upNeighbors_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) {B : Set α} (hB : (Matroid.unifOn E k).IsBase B)
    {u : α} (hu : u ∈ B) :
    (Matroid.unifOn E k).upNeighbors B u = E \ (B \ {u}) := by
  have hk_enc : (k : ℕ∞) ≤ E.encard := hE.cast_ncard_eq ▸ Nat.cast_le.mpr hkn
  have hBsub : B ⊆ E := Matroid.unifOn_ground E k ▸ hB.subset_ground
  have hBfin : B.Finite := hE.subset hBsub
  have hBncard : B.ncard = k := by rw [hB.ncard_eq_rank, unifOn_rank_eq hE, min_eq_right hkn]
  have hBu_ncard : (B \ {u}).ncard = k - 1 := by
    have := Set.ncard_sdiff_singleton_add_one hu hBfin; omega
  ext x
  rw [Matroid.mem_upNeighbors_iff, Matroid.unifOn_isBase_iff_of_le hk_enc, Set.mem_sdiff]
  refine ⟨fun ⟨hins_sub, hins_enc⟩ ↦ ⟨hins_sub (Set.mem_insert x _), fun hxBu ↦ ?_⟩,
    fun ⟨hxE, hxBu⟩ ↦ ⟨Set.insert_subset hxE (Set.sdiff_subset.trans hBsub), ?_⟩⟩
  · rw [Set.insert_eq_of_mem hxBu, ← hBfin.sdiff.cast_ncard_eq, hBu_ncard] at hins_enc
    have : k - 1 = k := by exact_mod_cast hins_enc
    omega
  · rw [Set.encard_insert_of_notMem hxBu, ← hBfin.sdiff.cast_ncard_eq, hBu_ncard]
    exact_mod_cast Nat.sub_add_cancel hk

private lemma unifOn_ncard_upNeighbors_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) {B : Set α} (hB : (Matroid.unifOn E k).IsBase B)
    {u : α} (hu : u ∈ B) :
    ((Matroid.unifOn E k).upNeighbors B u).ncard = E.ncard - k + 1 := by
  have hBsub : B ⊆ E := Matroid.unifOn_ground E k ▸ hB.subset_ground
  have hBfin : B.Finite := hE.subset hBsub
  have hBncard : B.ncard = k := by rw [hB.ncard_eq_rank, unifOn_rank_eq hE, min_eq_right hkn]
  have hBu_ncard : (B \ {u}).ncard = k - 1 := by
    have := Set.ncard_sdiff_singleton_add_one hu hBfin; omega
  rw [unifOn_upNeighbors_eq hE hk hkn hB hu,
    Set.ncard_sdiff (Set.sdiff_subset.trans hBsub) hBfin.sdiff, hBu_ncard]
  omega

private lemma unifOn_exchangeJ_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) {S T : (Matroid.unifOn E k).BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k)).Adj S T) :
    exchangeJ (Matroid.unifOn E k) S T = S.val ∩ T.val := by
  obtain ⟨_, t, _, _, htT, htS, _, _, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  ext u
  rw [mem_exchangeJ_of_sdiff ht]
  refine ⟨And.left, fun hu ↦ ⟨hu, ?_⟩⟩
  rw [unifOn_upNeighbors_eq hE hk hkn S.isBase hu.1]
  exact ⟨T.subset_ground htT, fun hmem ↦ htS hmem.1⟩

private lemma unifOn_ncard_exchangeJ_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) {S T : (Matroid.unifOn E k).BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k)).Adj S T) :
    (exchangeJ (Matroid.unifOn E k) S T).ncard = k - 1 := by
  obtain ⟨s, _, hsS, hsT, _, _, _, hs, _, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hinter : S.val ∩ T.val = S.val \ {s} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxS, hxT⟩ ↦ ⟨hxS, fun hxs ↦ hsT (hxs ▸ hxT)⟩,
      fun ⟨hxS, hxs⟩ ↦ ⟨hxS, by_contra fun hxT ↦ hxs (Set.mem_singleton_iff.mp (hs ▸ ⟨hxS, hxT⟩))⟩⟩
  rw [unifOn_exchangeJ_eq hE hk hkn hadj, hinter, Set.ncard_sdiff_singleton_of_mem hsS,
    S.ncard_eq_rank, unifOn_rank_eq hE, min_eq_right hkn]

private lemma unifOn_sdiff_upNeighbors_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) {S T : (Matroid.unifOn E k).BasisSet} {t u : α}
    (ht : T.val \ S.val = {t}) (hu : u ∈ S.val ∩ T.val) :
    (Matroid.unifOn E k).upNeighbors S.val u \ (Matroid.unifOn E k).upNeighbors T.val u = {t} := by
  have ht_mem : t ∈ T.val \ S.val := ht ▸ Set.mem_singleton t
  rw [unifOn_upNeighbors_eq hE hk hkn S.isBase hu.1,
    unifOn_upNeighbors_eq hE hk hkn T.isBase hu.2]
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hxE, hxS⟩, hnot⟩ ↦ ?_, ?_⟩
  · have hxTu : x ∈ T.val \ {u} := by_contra fun hxnot ↦ hnot ⟨hxE, hxnot⟩
    exact Set.mem_singleton_iff.mp (ht ▸ ⟨hxTu.1, fun hmem ↦ hxS ⟨hmem, hxTu.2⟩⟩)
  · rintro rfl
    exact ⟨⟨T.subset_ground ht_mem.1, fun h ↦ ht_mem.2 h.1⟩,
      fun ⟨_, hnot⟩ ↦ hnot ⟨ht_mem.1, fun h ↦ ht_mem.2 (h ▸ hu.1)⟩⟩

private lemma unifOn_exchangeA_eq_empty {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) {S T : (Matroid.unifOn E k).BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k)).Adj S T)
    {u : α} (hu : u ∈ exchangeJ (Matroid.unifOn E k) S T) :
    exchangeA (Matroid.unifOn E k) S T u = ∅ := by
  obtain ⟨_, t, _, _, _, _, _, _, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  ext x
  simp only [mem_exchangeA_of_sdiff ht, Set.mem_empty_iff_false, iff_false, not_and, not_not]
  intro hxS hxt
  by_contra hxnotT
  have hmem : x ∈ (Matroid.unifOn E k).upNeighbors S.val u \
      (Matroid.unifOn E k).upNeighbors T.val u := ⟨hxS, hxnotT⟩
  rw [unifOn_sdiff_upNeighbors_eq hE hk hkn ht (exchangeJ_subset_inter _ S T hu)] at hmem
  exact hxt hmem

private lemma unifOn_ncard_inter_upNeighbors_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) {S T : (Matroid.unifOn E k).BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k)).Adj S T)
    {u : α} (hu : u ∈ exchangeJ (Matroid.unifOn E k) S T) :
    ((Matroid.unifOn E k).upNeighbors S.val u ∩
      (Matroid.unifOn E k).upNeighbors T.val u).ncard = E.ncard - k := by
  obtain ⟨_, t, _, _, _, _, _, _, ht, _⟩ :=
    Matroid.BasisSet.exists_sdiff_eq_of_basisExchangeGraph_adj hadj
  have hu_inter := exchangeJ_subset_inter _ S T hu
  have htN : t ∈ (Matroid.unifOn E k).upNeighbors S.val u := ((mem_exchangeJ_of_sdiff ht).mp hu).2
  have hsdiff := unifOn_sdiff_upNeighbors_eq hE hk hkn ht hu_inter
  have hinter_eq : (Matroid.unifOn E k).upNeighbors S.val u ∩
      (Matroid.unifOn E k).upNeighbors T.val u =
      (Matroid.unifOn E k).upNeighbors S.val u \ {t} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxS, hxT⟩ ↦ ⟨hxS, fun hxt ↦ ?_⟩, fun ⟨hxS, hxt⟩ ↦ ⟨hxS, by_contra fun hxT ↦ ?_⟩⟩
    · have hmem : x ∈ ({t} : Set α) := hxt ▸ Set.mem_singleton t
      rw [← hsdiff] at hmem; exact hmem.2 hxT
    · have hmem : x ∈ (Matroid.unifOn E k).upNeighbors S.val u \
          (Matroid.unifOn E k).upNeighbors T.val u := ⟨hxS, hxT⟩
      rw [hsdiff] at hmem; exact hxt hmem
  rw [hinter_eq, Set.ncard_sdiff_singleton_of_mem htN,
    unifOn_ncard_upNeighbors_eq hE hk hkn S.isBase hu_inter.1]
  omega

private lemma unifOn_exists_adj {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k < E.ncard) :
    ∃ S T : (Matroid.unifOn E k).BasisSet,
      (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k)).Adj S T := by
  have hk_enc : (k : ℕ∞) ≤ E.encard := hE.cast_ncard_eq ▸ Nat.cast_le.mpr hkn.le
  obtain ⟨S₀, hS₀E, hS₀enc⟩ := Set.exists_subset_encard_eq hk_enc
  have hS₀fin : S₀.Finite := hE.subset hS₀E
  have hS₀ncard : S₀.ncard = k := by
    have := hS₀fin.cast_ncard_eq; rw [hS₀enc] at this; exact_mod_cast this
  obtain ⟨s, hsS⟩ := (Set.ncard_pos hS₀fin).mp (hS₀ncard ▸ hk)
  have hnot_sub : ¬ E ⊆ S₀ := fun hsub ↦ by
    have := Set.ncard_le_ncard hsub hS₀fin; omega
  obtain ⟨t, htE, htS⟩ := Set.not_subset.mp hnot_sub
  let T₀ : Set α := insert t (S₀ \ {s})
  have ht_not : t ∉ S₀ \ {s} := fun h ↦ htS h.1
  have hT₀enc : T₀.encard = k := by
    have hS₀s : (S₀ \ {s}).ncard = k - 1 := by
      have := Set.ncard_sdiff_singleton_add_one hsS hS₀fin; omega
    rw [Set.encard_insert_of_notMem ht_not, ← hS₀fin.sdiff.cast_ncard_eq, hS₀s]
    exact_mod_cast Nat.sub_add_cancel hk
  refine ⟨Matroid.BasisSet.mk S₀ ((Matroid.unifOn_isBase_iff_of_le hk_enc).mpr ⟨hS₀E, hS₀enc⟩),
    Matroid.BasisSet.mk T₀ ((Matroid.unifOn_isBase_iff_of_le hk_enc).mpr
      ⟨Set.insert_subset htE (Set.sdiff_subset.trans hS₀E), hT₀enc⟩), ?_⟩
  rw [Matroid.BasisSet.basisExchangeGraph_adj_iff, Matroid.BasisSet.val_mk,
    Matroid.BasisSet.val_mk]
  have hsdiff : S₀ \ T₀ = {s} := by
    ext x
    simp only [T₀, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, not_and,
      not_not]
    exact ⟨fun ⟨hxS, _, hxs⟩ ↦ hxs hxS,
      by rintro rfl; exact ⟨hsS, fun h ↦ htS (h ▸ hsS), fun _ ↦ rfl⟩⟩
  rw [hsdiff, Set.encard_singleton]

private lemma unifOn_jsum_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k < E.ncard) {S T : (Matroid.unifOn E k).BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k)).Adj S T) :
    -((exchangeJ (Matroid.unifOn E k) S T).ncard : ℝ) / ((Matroid.unifOn E k).rank : ℝ) +
      1 / ((Matroid.unifOn E k).rank : ℝ) +
      (1 / ((Matroid.unifOn E k).rank : ℝ)) * ∑ u ∈
        (have _ : (Matroid.unifOn E k).Finite := ⟨Matroid.unifOn_ground E k ▸ hE⟩
        exchangeJFinset (Matroid.unifOn E k) S T),
        (2 + (((Matroid.unifOn E k).upNeighbors S.val u ∩
          (Matroid.unifOn E k).upNeighbors T.val u).ncard : ℝ)) /
          max (((Matroid.unifOn E k).upNeighbors S.val u).ncard : ℝ)
            (((Matroid.unifOn E k).upNeighbors T.val u).ncard : ℝ) =
      1 - ((k : ℝ) - 1) * ((E.ncard : ℝ) - k) / ((k : ℝ) * ((E.ncard : ℝ) - k + 1)) := by
  let _ : (Matroid.unifOn E k).Finite := ⟨Matroid.unifOn_ground E k ▸ hE⟩
  have hterm : ∀ u ∈ exchangeJFinset (Matroid.unifOn E k) S T,
      (2 + (((Matroid.unifOn E k).upNeighbors S.val u ∩
        (Matroid.unifOn E k).upNeighbors T.val u).ncard : ℝ)) /
        max (((Matroid.unifOn E k).upNeighbors S.val u).ncard : ℝ)
          (((Matroid.unifOn E k).upNeighbors T.val u).ncard : ℝ) =
      (2 + ((E.ncard : ℝ) - k)) / ((E.ncard : ℝ) - k + 1) := fun u hu ↦ by
    have huJ := mem_exchangeJFinset.mp hu
    have hu_inter := exchangeJ_subset_inter _ S T huJ
    rw [unifOn_ncard_upNeighbors_eq hE hk hkn.le S.isBase hu_inter.1,
      unifOn_ncard_upNeighbors_eq hE hk hkn.le T.isBase hu_inter.2,
      unifOn_ncard_inter_upNeighbors_eq hE hk hkn.le hadj huJ, max_self,
      Nat.cast_sub hkn.le, Nat.cast_add, Nat.cast_sub hkn.le, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_exchangeJFinset,
    unifOn_ncard_exchangeJ_eq hE hk hkn.le hadj, unifOn_rank_eq hE, min_eq_right hkn.le,
    Nat.cast_sub hk, Nat.cast_one]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hden_ne : (E.ncard : ℝ) - k + 1 ≠ 0 := by
    have : (k : ℝ) < E.ncard := by exact_mod_cast hkn
    linarith
  field_simp; ring

private lemma unifOn_ub_eq {α : Type*} {E : Set α} (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k < E.ncard) {S T : (Matroid.unifOn E k).BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k)).Adj S T) :
    1 / ((Matroid.unifOn E k).rank : ℝ) +
      (1 / ((Matroid.unifOn E k).rank : ℝ)) * ∑ u ∈
        (have _ : (Matroid.unifOn E k).Finite := ⟨Matroid.unifOn_ground E k ▸ hE⟩
        exchangeJFinset (Matroid.unifOn E k) S T),
        (1 / (((Matroid.unifOn E k).upNeighbors T.val u).ncard : ℝ) -
          ((exchangeA (Matroid.unifOn E k) S T u).ncard : ℝ) /
            (((Matroid.unifOn E k).upNeighbors S.val u).ncard : ℝ)) =
      1 - ((k : ℝ) - 1) * ((E.ncard : ℝ) - k) / ((k : ℝ) * ((E.ncard : ℝ) - k + 1)) := by
  let _ : (Matroid.unifOn E k).Finite := ⟨Matroid.unifOn_ground E k ▸ hE⟩
  have hterm : ∀ u ∈ exchangeJFinset (Matroid.unifOn E k) S T,
      (1 / (((Matroid.unifOn E k).upNeighbors T.val u).ncard : ℝ) -
        ((exchangeA (Matroid.unifOn E k) S T u).ncard : ℝ) /
          (((Matroid.unifOn E k).upNeighbors S.val u).ncard : ℝ)) =
      1 / ((E.ncard : ℝ) - k + 1) := fun u hu ↦ by
    have huJ := mem_exchangeJFinset.mp hu
    have hu_inter := exchangeJ_subset_inter _ S T huJ
    rw [unifOn_ncard_upNeighbors_eq hE hk hkn.le T.isBase hu_inter.2,
      unifOn_exchangeA_eq_empty hE hk hkn.le hadj huJ, Set.ncard_empty, Nat.cast_zero,
      zero_div, sub_zero, Nat.cast_add, Nat.cast_sub hkn.le, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_exchangeJFinset,
    unifOn_ncard_exchangeJ_eq hE hk hkn.le hadj, unifOn_rank_eq hE, min_eq_right hkn.le,
    Nat.cast_sub hk, Nat.cast_one]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hden_ne : (E.ncard : ℝ) - k + 1 ≠ 0 := by
    have : (k : ℝ) < E.ncard := by exact_mod_cast hkn
    linarith
  field_simp; ring

/-- **Uniform matroid curvature lower bound (Lemma 4.4, `unifOn` form)**: on any finite uniform
matroid `Matroid.unifOn E k` with `0 < k ≤ E.ncard`, the Ollivier–Ricci curvature satisfies
`κ ≥ 1 - (k - 1)(|E| - k) / (k(|E| - k + 1))`. -/
theorem ollivierRicci_unifOn_ge {α : Type*} (E : Set α) (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k ≤ E.ncard) :
    let _ : (Matroid.unifOn E k).Finite := ⟨Matroid.unifOn_ground E k ▸ hE⟩
    ((1 - ((k : ℝ) - 1) * ((E.ncard : ℝ) - k) /
      ((k : ℝ) * ((E.ncard : ℝ) - k + 1)) : ℝ) : WithTop ℝ) ≤
      Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k))
        ((Matroid.unifOn E k).basisExchangeWalk
          (by rw [unifOn_rank_eq hE, min_eq_right hkn]; exact hk)) := by
  intro _
  have hrk : 0 < (Matroid.unifOn E k).rank := by
    rw [unifOn_rank_eq hE, min_eq_right hkn]; exact hk
  rcases hkn.eq_or_lt with heq | hlt
  · have hE_rk : (Matroid.unifOn E k).E.ncard = (Matroid.unifOn E k).rank := by
      rw [Matroid.unifOn_ground, unifOn_rank_eq hE, min_eq_right hkn, heq]
    rw [ollivierRicci_eq_top_of_eq_rank (Matroid.unifOn E k) hrk hE_rk]
    exact le_top
  · exact coe_le_ollivierRicci_of_forall_adj_jsum (Matroid.unifOn E k) hrk _ fun _ _ hadj ↦
      (unifOn_jsum_eq hE hk hlt hadj).ge

/-- **Uniform matroid exact curvature (`unifOn` form)**: on any finite uniform matroid
`Matroid.unifOn E k` with `0 < k < E.ncard`, the Ollivier–Ricci curvature equals
`1 - (k - 1)(|E| - k) / (k(|E| - k + 1))`. -/
theorem ollivierRicci_unifOn_eq {α : Type*} (E : Set α) (hE : E.Finite) {k : ℕ}
    (hk : 0 < k) (hkn : k < E.ncard) :
    let _ : (Matroid.unifOn E k).Finite := ⟨Matroid.unifOn_ground E k ▸ hE⟩
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph (Matroid.unifOn E k))
        ((Matroid.unifOn E k).basisExchangeWalk
          (by rw [unifOn_rank_eq hE, min_eq_right hkn.le]; exact hk)) =
      ((1 - ((k : ℝ) - 1) * ((E.ncard : ℝ) - k) /
        ((k : ℝ) * ((E.ncard : ℝ) - k + 1)) : ℝ) : WithTop ℝ) := by
  intro _
  have hrk : 0 < (Matroid.unifOn E k).rank := by
    rw [unifOn_rank_eq hE, min_eq_right hkn.le]; exact hk
  refine le_antisymm ?_ (ollivierRicci_unifOn_ge E hE hk hkn.le)
  obtain ⟨S, T, hadj⟩ := unifOn_exists_adj hE hk hkn
  exact (ollivierRicci_le (Matroid.unifOn E k) hrk hadj).trans_eq
    (congrArg (fun x : ℝ ↦ (x : WithTop ℝ)) (unifOn_ub_eq hE hk hkn hadj))

private lemma ollivierRicci_basisExchangeWalk_congr {α : Type*} {M₁ M₂ : Matroid α}
    (hM : M₁ = M₂) [M₁.Finite] [M₂.Finite] (hrk₁ : 0 < M₁.rank) (hrk₂ : 0 < M₂.rank) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M₁) (M₁.basisExchangeWalk hrk₁) =
      Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph M₂)
        (M₂.basisExchangeWalk hrk₂) := by
  subst hM; rfl

/-- **Uniform matroid curvature lower bound (Lemma 4.4)**: for `0 < k ≤ n`, the basis exchange
walk on `Matroid.unif k n` satisfies `κ ≥ 1 - (k - 1)(n - k) / (k(n - k + 1))`. -/
theorem ollivierRicci_unif_ge {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    ((1 - ((k : ℝ) - 1) * ((n : ℝ) - k) /
      ((k : ℝ) * ((n : ℝ) - k + 1)) : ℝ) : WithTop ℝ) ≤
      Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph (Matroid.unif k n))
        ((Matroid.unif k n).basisExchangeWalk (by simp [hk, hkn])) := by
  have hncard : (Set.univ : Set (Fin n)).ncard = n := by simp
  have hge := ollivierRicci_unifOn_ge (Set.univ : Set (Fin n)) Set.finite_univ hk
    (hncard.symm ▸ hkn)
  dsimp only at hge; simp only [hncard] at hge
  let _ : (Matroid.unifOn (Set.univ : Set (Fin n)) k).Finite :=
    ⟨Matroid.unifOn_ground _ k ▸ Set.finite_univ⟩
  rw [ollivierRicci_basisExchangeWalk_congr (Matroid.unif_def k n) _
    (by rw [unifOn_rank_eq Set.finite_univ, hncard, min_eq_right hkn]; exact hk)]
  exact hge

/-- **Uniform matroid exact curvature**: for `0 < k < n`, the Ollivier–Ricci curvature of the
basis exchange walk on `Matroid.unif k n` equals `1 - (k - 1)(n - k) / (k(n - k + 1))`. -/
theorem ollivierRicci_unif_eq {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph (Matroid.unif k n))
        ((Matroid.unif k n).basisExchangeWalk (by simp [hk, hkn.le])) =
      ((1 - ((k : ℝ) - 1) * ((n : ℝ) - k) /
        ((k : ℝ) * ((n : ℝ) - k + 1)) : ℝ) : WithTop ℝ) := by
  have hncard : (Set.univ : Set (Fin n)).ncard = n := by simp
  have heq := ollivierRicci_unifOn_eq (Set.univ : Set (Fin n)) Set.finite_univ hk
    (hncard.symm ▸ hkn)
  dsimp only at heq; simp only [hncard] at heq
  let _ : (Matroid.unifOn (Set.univ : Set (Fin n)) k).Finite :=
    ⟨Matroid.unifOn_ground _ k ▸ Set.finite_univ⟩
  rw [ollivierRicci_basisExchangeWalk_congr (Matroid.unif_def k n) _
    (by rw [unifOn_rank_eq Set.finite_univ, hncard, min_eq_right hkn.le]; exact hk)]
  exact heq

/-- **Concrete Definition 2.6 erratum disproof on `Matroid.unif 1 2`**: the basis exchange walk
on `U_{1,2}` has global Ollivier–Ricci curvature `κ = 1`, which is the *greatest* (`IsGreatest`)
real contraction constant `c` satisfying `W₁(P(S, ·), P(T, ·)) ≤ (1 - c) · d(S, T)`, whereas no
*least* (`IsLeast`) such constant exists. -/
theorem not_exists_isLeast_unif_one_two :
    Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2))
        ((Matroid.unif 1 2).basisExchangeWalk (by simp)) = ((1 : ℝ) : WithTop ℝ) ∧
    IsGreatest { c : ℝ | ∀ S T : (Matroid.unif 1 2).BasisSet,
      (Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2)).Reachable S T →
        (Kernel.wassersteinGraphEDist
          (Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2))
          ((Matroid.unif 1 2).basisExchangeWalk (by simp)) S T).toReal ≤
          (1 - c) *
            ((Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2)).dist S T : ℝ) } 1 ∧
    ¬ ∃ m : ℝ, IsLeast { c : ℝ | ∀ S T : (Matroid.unif 1 2).BasisSet,
      (Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2)).Reachable S T →
        (Kernel.wassersteinGraphEDist
          (Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2))
          ((Matroid.unif 1 2).basisExchangeWalk (by simp)) S T).toReal ≤
          (1 - c) *
            ((Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2)).dist S T : ℝ) } m := by
  have hrk : 0 < (Matroid.unif 1 2).rank := by simp
  have hk_eq : Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2))
      ((Matroid.unif 1 2).basisExchangeWalk hrk) = ((1 : ℝ) : WithTop ℝ) := by
    have h := ollivierRicci_unif_eq (k := 1) (n := 2) (by omega) (by omega)
    norm_num at h; exact h
  have hadj : ∃ S T : (Matroid.unif 1 2).BasisSet,
      (Matroid.BasisSet.basisExchangeGraph (Matroid.unif 1 2)).Adj S T := by
    simpa only [← Matroid.unif_def] using
      unifOn_exists_adj (E := (Set.univ : Set (Fin 2))) Set.finite_univ (k := 1) (by omega)
        (by simp)
  obtain ⟨κ₀, hκ₀, hgreatest, hnot⟩ :=
    exists_kappa_isGreatest_wasserstein_contraction_of_adj (Matroid.unif 1 2) hrk hadj
  have hκ₁ : κ₀ = 1 := WithTop.coe_injective (hκ₀.symm.trans hk_eq)
  subst hκ₁
  exact ⟨hk_eq, hgreatest, hnot⟩

end UniformMatroid

/-! ### 3. The Vámoš Matroid (`Lemma 4.5`) -/

section VamosMatroid

private lemma vamosMatroid_sum_ncard_upNeighbors_le {S T : vamosMatroid.BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph vamosMatroid).Adj S T)
    {u : Fin 8} (hu : u ∈ S.val ∩ T.val) :
    (vamosMatroid.upNeighbors S.val u).ncard + (vamosMatroid.upNeighbors T.val u).ncard ≤
      6 + (vamosMatroid.upNeighbors S.val u ∩ vamosMatroid.upNeighbors T.val u).ncard := by
  have hsdiff1 : (S.toFinset \ T.toFinset).card = 1 := by
    rw [← Set.ncard_coe_finset, Finset.coe_sdiff, S.coe_toFinset, T.coe_toFinset]
    exact (Matroid.BasisSet.basisExchangeGraph_adj_iff_ncard vamosMatroid S T).mp hadj
  have hS4 : S.toFinset.card = 4 := by rw [S.card_toFinset, vamosMatroid_rank]
  have hinter3 : (S.toFinset ∩ T.toFinset).card = 3 := by
    have := Finset.card_sdiff_add_card_inter S.toFinset T.toFinset; omega
  let U : Finset (Fin 8) := (S.toFinset ∩ T.toFinset).erase u
  have hU2 : U.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨S.mem_toFinset.mpr hu.1,
      T.mem_toFinset.mpr hu.2⟩), hinter3]
  let NS := vamosMatroid.upNeighborsFinset S.val u
  let NT := vamosMatroid.upNeighborsFinset T.val u
  have hsub : NS ∪ NT ⊆ Finset.univ \ U := Finset.union_subset
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦
      Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff S.isBase hu.1)
        ((vamosMatroid.mem_upNeighborsFinset S.val u x).mp hx)
        ⟨S.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hxU).2).1,
          (Finset.mem_erase.mp hxU).1⟩⟩)
    (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU ↦
      Set.disjoint_left.mp (Matroid.disjoint_upNeighbors_sdiff T.isBase hu.2)
        ((vamosMatroid.mem_upNeighborsFinset T.val u x).mp hx)
        ⟨T.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hxU).2).2,
          (Finset.mem_erase.mp hxU).1⟩⟩)
  have hunion_le : (NS ∪ NT).card ≤ 6 := by
    have hle := Finset.card_le_card hsub
    rwa [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
      Fintype.card_fin, hU2] at hle
  have hci := Finset.card_union_add_card_inter NS NT
  have hint : (NS ∩ NT).card =
      (vamosMatroid.upNeighbors S.val u ∩ vamosMatroid.upNeighbors T.val u).ncard := by
    rw [← Set.ncard_coe_finset, Finset.coe_inter, vamosMatroid.coe_upNeighborsFinset,
      vamosMatroid.coe_upNeighborsFinset]
  dsimp only [NS, NT] at hunion_le hci hint
  rw [← vamosMatroid.card_upNeighborsFinset S.val u,
    ← vamosMatroid.card_upNeighborsFinset T.val u, ← hint]
  omega

/-- **Vámoš matroid pairwise curvature lower bound**: for every pair of adjacent bases `S ~ T` of
`vamosMatroid`, `pairOllivierRicci S T ≥ 1 / 4`. -/
theorem vamosMatroid_pairOllivierRicci_ge_quarter {S T : vamosMatroid.BasisSet}
    (hadj : (Matroid.BasisSet.basisExchangeGraph vamosMatroid).Adj S T) :
    (1 / 4 : ℝ) ≤
      Kernel.pairOllivierRicci (Matroid.BasisSet.basisExchangeGraph vamosMatroid)
        (vamosMatroid.basisExchangeWalk vamosMatroid_rank_pos) S T := by
  have hJ_le := le_pairOllivierRicci_of_jsum vamosMatroid vamosMatroid_rank_pos hadj
  have hterm : ∀ u ∈ exchangeJFinset vamosMatroid S T,
      (1 : ℝ) ≤ (2 + ((vamosMatroid.upNeighbors S.val u ∩
        vamosMatroid.upNeighbors T.val u).ncard : ℝ)) /
        max ((vamosMatroid.upNeighbors S.val u).ncard : ℝ)
          ((vamosMatroid.upNeighbors T.val u).ncard : ℝ) := by
    intro u hu
    have hu_inter := exchangeJ_subset_inter vamosMatroid S T (mem_exchangeJFinset.mp hu)
    have h4S := vamosMatroid_four_le_ncard_upNeighbors S.isBase hu_inter.1
    have h4T := vamosMatroid_four_le_ncard_upNeighbors T.isBase hu_inter.2
    have hsum_le := vamosMatroid_sum_ncard_upNeighbors_le hadj hu_inter
    have hmax_pos : (0 : ℝ) < max ((vamosMatroid.upNeighbors S.val u).ncard : ℝ)
        ((vamosMatroid.upNeighbors T.val u).ncard : ℝ) := by
      have : (4 : ℝ) ≤ (vamosMatroid.upNeighbors S.val u).ncard := by exact_mod_cast h4S
      exact lt_of_lt_of_le (by norm_num) (le_trans this (le_max_left _ _))
    rw [le_div_iff₀ hmax_pos, one_mul]
    exact_mod_cast max_le (by omega : (vamosMatroid.upNeighbors S.val u).ncard ≤ _)
      (by omega : (vamosMatroid.upNeighbors T.val u).ncard ≤ _)
  have hsum_ge : ((exchangeJ vamosMatroid S T).ncard : ℝ) ≤
      ∑ u ∈ exchangeJFinset vamosMatroid S T,
        (2 + ((vamosMatroid.upNeighbors S.val u ∩
          vamosMatroid.upNeighbors T.val u).ncard : ℝ)) /
          max ((vamosMatroid.upNeighbors S.val u).ncard : ℝ)
            ((vamosMatroid.upNeighbors T.val u).ncard : ℝ) := by
    have h1 := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one, card_exchangeJFinset] at h1
  have hrk4 : (vamosMatroid.rank : ℝ) = 4 := by rw [vamosMatroid_rank]; norm_num
  rw [hrk4] at hJ_le
  linarith

/-- **Vámoš matroid global curvature lower bound (Lemma 4.5)**: the basis exchange walk on
`vamosMatroid` satisfies `κ ≥ 1 / 4`. -/
theorem ollivierRicci_vamosMatroid_ge_quarter :
    ((1 / 4 : ℝ) : WithTop ℝ) ≤
      Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph vamosMatroid)
        (vamosMatroid.basisExchangeWalk vamosMatroid_rank_pos) := by
  rw [coe_le_ollivierRicci_basisExchangeWalk_iff_forall_adj]
  exact fun _ _ hadj ↦ vamosMatroid_pairOllivierRicci_ge_quarter hadj

/-- **Vámoš matroid positivity (Lemma 4.5)**: the basis exchange walk on `vamosMatroid` has
strictly positive Ollivier–Ricci curvature. -/
theorem ollivierRicci_vamosMatroid_pos :
    0 < Kernel.ollivierRicci (Matroid.BasisSet.basisExchangeGraph vamosMatroid)
      (vamosMatroid.basisExchangeWalk vamosMatroid_rank_pos) :=
  lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) ollivierRicci_vamosMatroid_ge_quarter

end VamosMatroid

end Papers.arxiv_2509_18510
