module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Beers, Gillian Grindstaff, "Intrinsic
   Bottleneck Distance for Merge Trees", arXiv:2509.02755, https://arxiv.org/abs/2509.02755.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.MergeTree.ElderRule
public import PaperLib.AlgebraicTopology.MergeTree.Labeled

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Non-Existence of Local Isometries Between Bottleneck and Interleaving Metrics

This module formalizes the local non-isometry result in `arXiv:2509.02755` showing that in every
neighborhood $W$ in the merge tree moduli space $\mathrm{MT}$, there exist two non-isomorphic merge
trees $(T_1, f_1), (T_2, f_2) \in W$ whose Elder Rule barcodes coincide
($d_{\mathrm{B}}((T_1, f_1), (T_2, f_2)) = 0$) while their interleaving distance is strictly
positive ($d_{\mathrm{I}}((T_1, f_1), (T_2, f_2)) \neq 0$). Consequently, the centered local
equality $d_{\mathrm{B}}((T, f), \cdot) = d_{\mathrm{I}}((T, f), \cdot)$ cannot be strengthened to
a pairwise isometry on any open subset of $\mathrm{MT}$.

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_02755.curryMat₁`, `Papers.arxiv_2509_02755.curryMat₂`: the $3 \times 3$
  cophenetic matrices realizing the two non-isomorphic three-bar lifts of
  $\{[h_x - \varepsilon, \infty), [h_x - 3\varepsilon/4, h_x),
  [h_x - \varepsilon/2, h_x - \varepsilon/4)\}$.
- `Papers.arxiv_2509_02755.curryTree₁`, `Papers.arxiv_2509_02755.curryTree₂`: the standalone
  three-leaf merge trees $(\tau_1, f_{\tau_1})$ and $(\tau_2, f_{\tau_2})$ realized from
  `curryMat₁` and `curryMat₂`.
- `Papers.arxiv_2509_02755.curryTree₁_elderBarcode`,
  `Papers.arxiv_2509_02755.curryTree₂_elderBarcode`,
  `Papers.arxiv_2509_02755.curryTree₁_elderBarcode_eq_curryTree₂`,
  `Papers.arxiv_2509_02755.curryTree₁_toMT_ne_curryTree₂`: explicit barcode evaluation, barcode
  equality, and non-isomorphism of the two Curry three-bar merge trees.
- `Papers.arxiv_2509_02755.exists_gluing_point_disjoint_criticalValues`,
  `Papers.arxiv_2509_02755.exists_grafted_pair_lt_dist`: gluing-window disjointness from
  `T.criticalValues` and existence of non-isomorphic equal-barcode merge trees arbitrarily close to
  any center merge tree $T$.
- `Papers.arxiv_2509_02755.no_local_isometry_nhds`,
  `Papers.arxiv_2509_02755.no_local_isometry_isOpen`: every neighborhood (and every nonempty open
  set) in $\mathrm{MT}$ contains pairs at zero bottleneck distance and nonzero interleaving
  distance.

## Source correspondence

- `main.tex`, lines 330–381, Proposition `\label{prop:no_isometry}`
  and Figure `\label{fig:no_isometry}` (`arXiv:2509.02755`):
  - Gluing height window disjoint from critical values (lines 340–344):
    `exists_gluing_point_disjoint_criticalValues`.
  - Standalone three-bar lifts $(\tau_1, f_{\tau_1}), (\tau_2, f_{\tau_2})$ (lines 346–351):
    `curryTree₁`, `curryTree₂`, `curryTree₁_elderBarcode`, `curryTree₂_elderBarcode`,
    `curryTree₁_elderBarcode_eq_curryTree₂`, `curryTree₁_toMT_ne_curryTree₂`,
    `curryTree₁_bottleneckDist_eq_zero`, `curryTree₁_dist_pos`.
  - Grafting onto an arbitrary center $(T, f)$ and local non-isometry (lines 332–372):
    `exists_grafted_pair_lt_dist`, `no_local_isometry_nhds`, `no_local_isometry_isOpen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02755

open AlgebraicTopology Filter Topology
open ExtendedPersistence

/-! ### 1. Strict-Diagonal Cophenetic Matrices, Elder Barcodes, and Non-Isomorphism -/

section StrictDiagHelpers

private lemma ofFinite_congr {b₁ b₂ d₁ d₂ : ℝ} (hb : b₁ = b₂) (hd : d₁ = d₂)
    (h₁ : b₁ ≤ d₁) (h₂ : b₂ ≤ d₂) :
    BarcodeInterval.ofFinite b₁ d₁ h₁ = BarcodeInterval.ofFinite b₂ d₂ h₂ := by
  subst hb; subst hd; rfl

private theorem label_mem_leaves_of_strictDiag {W : Type*} [Fintype W] {m : ℕ}
    (L : LabeledMergeTree W m)
    (hstrict : ∀ a b : Fin m, a ≠ b → L.copheneticMatrix a a < L.copheneticMatrix a b)
    (a : Fin m) : L.label a ∈ L.tree.leaves := by
  obtain ⟨l, hl_mem, hl_le⟩ := L.tree.exists_leaf_le (L.label a)
  obtain ⟨b, hb⟩ := L.leaves_subset l hl_mem
  have hab : a = b := by
    by_contra hne
    have hlca : L.tree.lca (L.label a) (L.label b) = L.label a := by
      rw [L.tree.lca_comm, L.tree.lca_eq_self_of_le (hb ▸ hl_le)]
    have heq : L.copheneticMatrix a b = L.copheneticMatrix a a := by
      rw [L.copheneticMatrix_apply, hlca, L.copheneticMatrix_diag]
    exact (hstrict a b hne).ne heq.symm
  exact hab ▸ hb ▸ hl_mem

private theorem label_injective_of_strictDiag {W : Type*} [Fintype W] {m : ℕ}
    (L : LabeledMergeTree W m)
    (hstrict : ∀ a b : Fin m, a ≠ b → L.copheneticMatrix a a < L.copheneticMatrix a b) :
    Function.Injective L.label := fun a b h ↦ by
  by_contra hne
  have heq : L.copheneticMatrix a b = L.copheneticMatrix a a := by
    rw [L.copheneticMatrix_apply, h, L.tree.lca_eq_self_of_le le_rfl, ← h, L.copheneticMatrix_diag]
  exact (hstrict a b hne).ne heq.symm

private theorem leaves_card_eq_of_strictDiag {W : Type*} [Fintype W] {m : ℕ}
    (L : LabeledMergeTree W m)
    (hstrict : ∀ a b : Fin m, a ≠ b → L.copheneticMatrix a a < L.copheneticMatrix a b) :
    L.tree.leaves.card = m := by
  classical
  refine le_antisymm L.leaves_card_le ?_
  have hcard := Finset.card_le_card (Finset.image_subset_iff.mpr fun a (_ : a ∈ Finset.univ) ↦
    label_mem_leaves_of_strictDiag L hstrict a)
  rwa [Finset.card_image_of_injective _ (label_injective_of_strictDiag L hstrict),
    Finset.card_fin] at hcard

private noncomputable def monoLeafOrderOfStrictDiag {W : Type*} [Fintype W] {m : ℕ}
    (L : LabeledMergeTree W m)
    (hstrict : ∀ a b : Fin m, a ≠ b → L.copheneticMatrix a a < L.copheneticMatrix a b)
    (hmono : Monotone fun a : Fin m ↦ L.copheneticMatrix a a) :
    L.tree.MonoLeafOrder where
  toFun i := L.label (Fin.cast (leaves_card_eq_of_strictDiag L hstrict) i)
  injective := (label_injective_of_strictDiag L hstrict).comp (Fin.cast_injective _)
  mem_leaves i := label_mem_leaves_of_strictDiag L hstrict _
  monotone_height _ _ hij := by simp only [← L.copheneticMatrix_diag]; exact hmono hij

private theorem elderInterval_strictDiag_of_pos {W : Type*} [Fintype W] {m : ℕ}
    (L : LabeledMergeTree W m)
    (hstrict : ∀ a b : Fin m, a ≠ b → L.copheneticMatrix a a < L.copheneticMatrix a b)
    (hmono : Monotone fun a : Fin m ↦ L.copheneticMatrix a a)
    (a : Fin m) (ha : 0 < a.val) (hne : (Finset.univ.filter (· < a)).Nonempty) :
    L.tree.elderInterval (monoLeafOrderOfStrictDiag L hstrict hmono)
        (Fin.cast (leaves_card_eq_of_strictDiag L hstrict).symm a) =
      BarcodeInterval.ofFinite (L.copheneticMatrix a a)
        ((Finset.univ.filter (· < a)).inf' hne (fun b ↦ L.copheneticMatrix a b))
        (Finset.le_inf' _ _ fun b _ ↦ L.copheneticMatrix_isCopheneticMatrix.diag_le a b) := by
  let hcard := leaves_card_eq_of_strictDiag L hstrict
  let ord := monoLeafOrderOfStrictDiag L hstrict hmono
  let i : Fin L.tree.leaves.card := Fin.cast hcard.symm a
  have hi : 0 < i.val := ha
  have hcast : Fin.cast hcard i = a := by ext; rfl
  rw [L.tree.elderInterval_of_pos ord hi]
  refine ofFinite_congr ?_ ?_ _ _
  · change L.tree (L.label (Fin.cast hcard i)) = L.copheneticMatrix a a
    rw [hcast, L.copheneticMatrix_diag]
  · refine le_antisymm (Finset.le_inf' _ _ fun b hb ↦ ?_) ?_
    · let j : Fin L.tree.leaves.card := Fin.cast hcard.symm b
      have hji : j < i := (Finset.mem_filter.mp hb).2
      have hcand : L.tree.lca (ord i) (ord j) ∈ L.tree.elderDeathCandidates ord i :=
        (L.tree.mem_elderDeathCandidates_iff ord i _).mpr ⟨j, hji, rfl⟩
      have hjc : Fin.cast hcard j = b := by ext; rfl
      have hoi : ord i = L.label a := by change L.label (Fin.cast hcard i) = _; rw [hcast]
      have hoj : ord j = L.label b := by change L.label (Fin.cast hcard j) = _; rw [hjc]
      rw [L.copheneticMatrix_apply, ← hoi, ← hoj]
      exact L.tree.elderDeath_min_candidates ord i hi hcand
    · obtain ⟨j, hji, hEq⟩ := L.tree.exists_lt_elderDeath_eq_lca ord i hi
      let b : Fin m := Fin.cast hcard j
      have hb : b ∈ Finset.univ.filter (· < a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
      have hoi : ord i = L.label a := by change L.label (Fin.cast hcard i) = _; rw [hcast]
      calc (Finset.univ.filter (· < a)).inf' hne (fun c ↦ L.copheneticMatrix a c)
          ≤ L.copheneticMatrix a b := Finset.inf'_le _ hb
        _ = L.tree (L.tree.lca (ord i) (ord j)) := by rw [L.copheneticMatrix_apply, hoi]; rfl
        _ = L.tree (L.tree.elderDeath ord i hi) := by rw [hEq]

private theorem elderBarcode_eq_of_strictDiag {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂] {m : ℕ}
    (L₁ : LabeledMergeTree W₁ m) (L₂ : LabeledMergeTree W₂ m)
    (hstrict₁ : ∀ a b : Fin m, a ≠ b → L₁.copheneticMatrix a a < L₁.copheneticMatrix a b)
    (hmono₁ : Monotone fun a : Fin m ↦ L₁.copheneticMatrix a a)
    (hstrict₂ : ∀ a b : Fin m, a ≠ b → L₂.copheneticMatrix a a < L₂.copheneticMatrix a b)
    (hmono₂ : Monotone fun a : Fin m ↦ L₂.copheneticMatrix a a)
    (hdiag : ∀ a : Fin m, L₁.copheneticMatrix a a = L₂.copheneticMatrix a a)
    (hinf : ∀ (a : Fin m) (hne : (Finset.univ.filter (· < a)).Nonempty),
      (Finset.univ.filter (· < a)).inf' hne (fun b ↦ L₁.copheneticMatrix a b) =
        (Finset.univ.filter (· < a)).inf' hne (fun b ↦ L₂.copheneticMatrix a b)) :
    L₁.tree.elderBarcode = L₂.tree.elderBarcode := by
  let hcard₁ := leaves_card_eq_of_strictDiag L₁ hstrict₁
  let hcard₂ := leaves_card_eq_of_strictDiag L₂ hstrict₂
  let ord₁ := monoLeafOrderOfStrictDiag L₁ hstrict₁ hmono₁
  let ord₂ := monoLeafOrderOfStrictDiag L₂ hstrict₂ hmono₂
  rw [L₁.tree.elderBarcode_eq_elderBarcodeWith ord₁,
    L₂.tree.elderBarcode_eq_elderBarcodeWith ord₂,
    MergeTree.elderBarcodeWith_def, MergeTree.elderBarcodeWith_def]
  have huniv : ∀ {k : ℕ} (hk : k = m),
      (Finset.univ : Finset (Fin k)).val =
        (Finset.univ : Finset (Fin m)).val.map (Fin.cast hk.symm) := by
    intro k hk; subst hk; simp
  rw [huniv hcard₁, huniv hcard₂, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  dsimp only [Function.comp_apply]
  by_cases ha : 0 < a.val
  · let hne : (Finset.univ.filter (· < a)).Nonempty :=
      ⟨⟨0, lt_trans ha a.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    rw [elderInterval_strictDiag_of_pos L₁ hstrict₁ hmono₁ a ha hne,
      elderInterval_strictDiag_of_pos L₂ hstrict₂ hmono₂ a ha hne]
    exact ofFinite_congr (hdiag a) (hinf a hne) _ _
  · have ha0 : a.val = 0 := Nat.eq_zero_of_not_pos ha
    rw [L₁.tree.elderInterval_of_eq_zero ord₁ ha0, L₂.tree.elderInterval_of_eq_zero ord₂ ha0]
    congr 1
    have hc₁ : Fin.cast hcard₁ (Fin.cast hcard₁.symm a) = a := by ext; rfl
    have hc₂ : Fin.cast hcard₂ (Fin.cast hcard₂.symm a) = a := by ext; rfl
    change L₁.tree (L₁.label (Fin.cast hcard₁ (Fin.cast hcard₁.symm a))) =
      L₂.tree (L₂.label (Fin.cast hcard₂ (Fin.cast hcard₂.symm a)))
    rw [hc₁, hc₂, ← L₁.copheneticMatrix_diag, ← L₂.copheneticMatrix_diag, hdiag a]

private theorem map_label_eq_of_strictDiag_unique_height {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {m : ℕ} (L₁ : LabeledMergeTree W₁ m) (L₂ : LabeledMergeTree W₂ m)
    (hstrict₁ : ∀ a b : Fin m, a ≠ b → L₁.copheneticMatrix a a < L₁.copheneticMatrix a b)
    (φ : L₁.tree.Iso L₂.tree) (p : Fin m)
    (hp : ∀ c : Fin m, L₂.copheneticMatrix c c = L₁.copheneticMatrix p p → c = p) :
    φ.toHomeomorph (L₁.label p) = L₂.label p := by
  have hleaf₁ := L₁.tree.mem_leaves_iff.mp (label_mem_leaves_of_strictDiag L₁ hstrict₁ p)
  obtain ⟨c, hc⟩ := L₂.leaves_subset _ (L₂.tree.mem_leaves_iff.mpr ((φ.isLeaf_iff _).mpr hleaf₁))
  have hcp : c = p := hp c (by
    rw [L₂.copheneticMatrix_diag, hc, φ.map_toFun, ← L₁.copheneticMatrix_diag])
  rw [← hc, hcp]

private theorem toMT_ne_of_strictDiag_unique_heights {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {m : ℕ} (L₁ : LabeledMergeTree W₁ m) (L₂ : LabeledMergeTree W₂ m)
    (hstrict₁ : ∀ a b : Fin m, a ≠ b → L₁.copheneticMatrix a a < L₁.copheneticMatrix a b)
    (p q : Fin m)
    (hp : ∀ c : Fin m, L₂.copheneticMatrix c c = L₁.copheneticMatrix p p → c = p)
    (hq : ∀ c : Fin m, L₂.copheneticMatrix c c = L₁.copheneticMatrix q q → c = q)
    (hne : L₁.copheneticMatrix p q ≠ L₂.copheneticMatrix p q) :
    L₁.tree.toMT ≠ L₂.tree.toMT := fun heq ↦ by
  obtain ⟨φ⟩ := toMT_eq_iff_nonempty_iso.mp heq
  apply hne
  rw [L₁.copheneticMatrix_apply, ← φ.map_toFun (L₁.tree.lca (L₁.label p) (L₁.label q)),
    φ.map_lca, map_label_eq_of_strictDiag_unique_height L₁ L₂ hstrict₁ φ p hp,
    map_label_eq_of_strictDiag_unique_height L₁ L₂ hstrict₁ φ q hq, ← L₂.copheneticMatrix_apply]

private theorem elderBarcode_treeOfCopheneticMatrix3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.IsCopheneticMatrix) (hstrict : ∀ a b : Fin 3, a ≠ b → M a a < M a b)
    (hmono : Monotone fun a : Fin 3 ↦ M a a) :
    (treeOfCopheneticMatrix M (by decide) hM).elderBarcode =
      {BarcodeInterval.ofInfinite (M 0 0),
       BarcodeInterval.ofFinite (M 1 1) (M 1 0) (hM.diag_le 1 0),
       BarcodeInterval.ofFinite (M 2 2) (min (M 2 0) (M 2 1))
         (le_min (hM.diag_le 2 0) (hM.diag_le 2 1))} := by
  let L := labeledOfCopheneticMatrix M (by decide) hM
  have hLM : L.copheneticMatrix = M := copheneticMatrix_labeledOfCopheneticMatrix _ _ _
  have hstrictL : ∀ a b : Fin 3, a ≠ b → L.copheneticMatrix a a < L.copheneticMatrix a b :=
    fun a b hab ↦ by rw [hLM]; exact hstrict a b hab
  have hmonoL : Monotone fun a : Fin 3 ↦ L.copheneticMatrix a a := by rw [hLM]; exact hmono
  let hcard := leaves_card_eq_of_strictDiag L hstrictL
  let ord := monoLeafOrderOfStrictDiag L hstrictL hmonoL
  rw [← labeledOfCopheneticMatrix_tree]
  change L.tree.elderBarcode = _
  rw [L.tree.elderBarcode_eq_elderBarcodeWith ord, MergeTree.elderBarcodeWith_def]
  have huniv : ∀ {k : ℕ} (hk : k = 3), (Finset.univ : Finset (Fin k)).val =
      (Finset.univ : Finset (Fin 3)).val.map (Fin.cast hk.symm) := by intro k hk; subst hk; simp
  have hfin3 : (Finset.univ : Finset (Fin 3)).val = (0 : Fin 3) ::ₘ (1 : Fin 3) ::ₘ {2} := by
    decide
  rw [huniv hcard, hfin3]
  simp only [Multiset.map_cons, Multiset.map_singleton]
  have h0 : L.tree.elderInterval ord (Fin.cast hcard.symm 0) =
      BarcodeInterval.ofInfinite (M 0 0) := by
    rw [L.tree.elderInterval_of_eq_zero ord (rfl : (Fin.cast hcard.symm (0 : Fin 3)).val = 0)]
    have hc : Fin.cast hcard (Fin.cast hcard.symm (0 : Fin 3)) = 0 := by ext; rfl
    change BarcodeInterval.ofInfinite (L.tree (L.label (Fin.cast hcard _))) = _
    rw [hc, ← L.copheneticMatrix_diag, hLM]
  have h1 : L.tree.elderInterval ord (Fin.cast hcard.symm 1) =
      BarcodeInterval.ofFinite (M 1 1) (M 1 0) (hM.diag_le 1 0) := by
    rw [elderInterval_strictDiag_of_pos L hstrictL hmonoL 1 (by decide) ⟨0, by decide⟩]
    refine ofFinite_congr (by rw [hLM]) ?_ _ _
    simp only [hLM]
    refine le_antisymm ((Finset.inf'_le _ (show (0 : Fin 3) ∈ _ by decide)).trans le_rfl)
      (Finset.le_inf' _ _ fun b hb ↦ ?_)
    fin_cases b <;> simp at hb ⊢
  have h2 : L.tree.elderInterval ord (Fin.cast hcard.symm 2) =
      BarcodeInterval.ofFinite (M 2 2) (min (M 2 0) (M 2 1))
        (le_min (hM.diag_le 2 0) (hM.diag_le 2 1)) := by
    rw [elderInterval_strictDiag_of_pos L hstrictL hmonoL 2 (by decide) ⟨0, by decide⟩]
    refine ofFinite_congr (by rw [hLM]) ?_ _ _
    simp only [hLM]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun b hb ↦ ?_)
    · exact le_min (Finset.inf'_le _ (show (0 : Fin 3) ∈ _ by decide))
        (Finset.inf'_le _ (show (1 : Fin 3) ∈ _ by decide))
    · fin_cases b <;> simp at hb ⊢
  rw [h0, h1, h2]
  rfl

end StrictDiagHelpers

/-! ### 2. Standalone Three-Bar Curry Merge Trees (`τ₁` and `τ₂`) -/

section CurryThreeBar

/-- Cophenetic matrix of the first three-leaf Curry merge tree at gluing height `hx` and scale
`ε`, where leaves `1` and `2` merge at height `hx - ε / 4` and join leaf `0` at height `hx`. -/
noncomputable def curryMat₁ (ε hx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then hx - ε
    else if i = 1 ∧ j = 1 then hx - 3 * ε / 4
    else if i = 2 ∧ j = 2 then hx - ε / 2
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then hx - ε / 4
    else hx

lemma curryMat₁_def (ε hx : ℝ) :
    curryMat₁ ε hx = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then hx - ε
      else if i = 1 ∧ j = 1 then hx - 3 * ε / 4
      else if i = 2 ∧ j = 2 then hx - ε / 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then hx - ε / 4
      else hx := by rfl

@[simp, grind =] lemma curryMat₁_apply (ε hx : ℝ) (i j : Fin 3) :
    curryMat₁ ε hx i j =
      if i = 0 ∧ j = 0 then hx - ε
      else if i = 1 ∧ j = 1 then hx - 3 * ε / 4
      else if i = 2 ∧ j = 2 then hx - ε / 2
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then hx - ε / 4
      else hx := by rfl

/-- Cophenetic matrix of the second three-leaf Curry merge tree at gluing height `hx` and scale
`ε`, where leaves `0` and `2` merge at height `hx - ε / 4` and join leaf `1` at height `hx`. -/
noncomputable def curryMat₂ (ε hx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then hx - ε
    else if i = 1 ∧ j = 1 then hx - 3 * ε / 4
    else if i = 2 ∧ j = 2 then hx - ε / 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then hx - ε / 4
    else hx

lemma curryMat₂_def (ε hx : ℝ) :
    curryMat₂ ε hx = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then hx - ε
      else if i = 1 ∧ j = 1 then hx - 3 * ε / 4
      else if i = 2 ∧ j = 2 then hx - ε / 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then hx - ε / 4
      else hx := by rfl

@[simp, grind =] lemma curryMat₂_apply (ε hx : ℝ) (i j : Fin 3) :
    curryMat₂ ε hx i j =
      if i = 0 ∧ j = 0 then hx - ε
      else if i = 1 ∧ j = 1 then hx - 3 * ε / 4
      else if i = 2 ∧ j = 2 then hx - ε / 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then hx - ε / 4
      else hx := by rfl

/-- For `0 ≤ ε`, `curryMat₁ ε hx` is a valid cophenetic (reverse-ultrametric) matrix. -/
theorem curryMat₁_isCopheneticMatrix {ε hx : ℝ} (hε : 0 ≤ ε) :
    (curryMat₁ ε hx).IsCopheneticMatrix where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  diag_le i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith
  ultra i j k := by
    rcases le_total (curryMat₁ ε hx i k) (curryMat₁ ε hx k j) with h | h
    · rw [max_eq_right h]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> linarith
    · rw [max_eq_left h]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> linarith

/-- For `0 ≤ ε`, `curryMat₂ ε hx` is a valid cophenetic (reverse-ultrametric) matrix. -/
theorem curryMat₂_isCopheneticMatrix {ε hx : ℝ} (hε : 0 ≤ ε) :
    (curryMat₂ ε hx).IsCopheneticMatrix where
  symm := by ext i j; fin_cases i <;> fin_cases j <;> simp
  diag_le i j := by fin_cases i <;> fin_cases j <;> simp <;> linarith
  ultra i j k := by
    rcases le_total (curryMat₂ ε hx i k) (curryMat₂ ε hx k j) with h | h
    · rw [max_eq_right h]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> linarith
    · rw [max_eq_left h]; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h ⊢ <;> linarith

private lemma curryMat₁_bounds {ε hx : ℝ} (hε : 0 ≤ ε) (i j : Fin 3) :
    hx - ε ≤ curryMat₁ ε hx i j ∧ curryMat₁ ε hx i j ≤ hx := by
  constructor <;> (fin_cases i <;> fin_cases j <;> simp <;> linarith)

private lemma curryMat₂_bounds {ε hx : ℝ} (hε : 0 ≤ ε) (i j : Fin 3) :
    hx - ε ≤ curryMat₂ ε hx i j ∧ curryMat₂ ε hx i j ≤ hx := by
  constructor <;> (fin_cases i <;> fin_cases j <;> simp <;> linarith)

private lemma curryMat₁_diag_lt_hx {ε hx : ℝ} (hε : 0 < ε) (p : Fin 3) :
    curryMat₁ ε hx p p < hx := by fin_cases p <;> simp <;> linarith

private lemma curryMat₂_diag_lt_hx {ε hx : ℝ} (hε : 0 < ε) (p : Fin 3) :
    curryMat₂ ε hx p p < hx := by fin_cases p <;> simp <;> linarith

private lemma curryMat₁_diag_eq_curryMat₂_diag (ε hx : ℝ) (p : Fin 3) :
    curryMat₁ ε hx p p = curryMat₂ ε hx p p := by fin_cases p <;> simp

private lemma curryMat₁_strictDiag {ε hx : ℝ} (hε : 0 < ε) {i j : Fin 3} (hne : i ≠ j) :
    curryMat₁ ε hx i i < curryMat₁ ε hx i j := by
  fin_cases i <;> fin_cases j <;> simp at hne ⊢ <;> linarith

private lemma curryMat₂_strictDiag {ε hx : ℝ} (hε : 0 < ε) {i j : Fin 3} (hne : i ≠ j) :
    curryMat₂ ε hx i i < curryMat₂ ε hx i j := by
  fin_cases i <;> fin_cases j <;> simp at hne ⊢ <;> linarith

private lemma curryMat₁_monotoneDiag {ε hx : ℝ} (hε : 0 ≤ ε) :
    Monotone fun i : Fin 3 ↦ curryMat₁ ε hx i i := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma curryMat₂_monotoneDiag {ε hx : ℝ} (hε : 0 ≤ ε) :
    Monotone fun i : Fin 3 ↦ curryMat₂ ε hx i i := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- First standalone three-leaf Curry merge tree realizing the three-bar barcode
`{[hx - ε, ∞), [hx - 3ε/4, hx), [hx - ε/2, hx - ε/4)}`, where the two shorter finite bars share a
branch point at height `hx - ε / 4`. -/
noncomputable def curryTree₁ (ε hx : ℝ) (hε : 0 < ε) :
    MergeTree (ClusterVertex (curryMat₁ ε hx)) :=
  treeOfCopheneticMatrix (curryMat₁ ε hx) (by decide) (curryMat₁_isCopheneticMatrix hε.le)

lemma curryTree₁_def (ε hx : ℝ) (hε : 0 < ε) :
    curryTree₁ ε hx hε =
      treeOfCopheneticMatrix (curryMat₁ ε hx) (by decide)
        (curryMat₁_isCopheneticMatrix hε.le) := by rfl

/-- Second standalone three-leaf Curry merge tree realizing the three-bar barcode
`{[hx - ε, ∞), [hx - 3ε/4, hx), [hx - ε/2, hx - ε/4)}`, where the shortest finite bar merges
directly onto the infinite branch at height `hx - ε / 4`. -/
noncomputable def curryTree₂ (ε hx : ℝ) (hε : 0 < ε) :
    MergeTree (ClusterVertex (curryMat₂ ε hx)) :=
  treeOfCopheneticMatrix (curryMat₂ ε hx) (by decide) (curryMat₂_isCopheneticMatrix hε.le)

lemma curryTree₂_def (ε hx : ℝ) (hε : 0 < ε) :
    curryTree₂ ε hx hε =
      treeOfCopheneticMatrix (curryMat₂ ε hx) (by decide)
        (curryMat₂_isCopheneticMatrix hε.le) := by rfl

/-- Explicit Elder Rule barcode of `curryTree₁ ε hx hε`:
`{[hx - ε, ∞), [hx - 3ε/4, hx), [hx - ε/2, hx - ε/4)}`. -/
theorem curryTree₁_elderBarcode {ε hx : ℝ} (hε : 0 < ε) :
    (curryTree₁ ε hx hε).elderBarcode =
      {BarcodeInterval.ofInfinite (hx - ε),
       BarcodeInterval.ofFinite (hx - 3 * ε / 4) hx (by linarith),
       BarcodeInterval.ofFinite (hx - ε / 2) (hx - ε / 4) (by linarith)} := by
  rw [curryTree₁_def, elderBarcode_treeOfCopheneticMatrix3 (curryMat₁_isCopheneticMatrix hε.le)
    (fun _ _ h ↦ curryMat₁_strictDiag hε h) (curryMat₁_monotoneDiag hε.le)]
  have h0 : BarcodeInterval.ofInfinite (curryMat₁ ε hx 0 0) =
      BarcodeInterval.ofInfinite (hx - ε) := by simp
  have h1 : BarcodeInterval.ofFinite (curryMat₁ ε hx 1 1) (curryMat₁ ε hx 1 0)
      ((curryMat₁_isCopheneticMatrix hε.le).diag_le 1 0) =
      BarcodeInterval.ofFinite (hx - 3 * ε / 4) hx (by linarith) :=
    ofFinite_congr (by simp) (by simp) _ _
  have h2 : BarcodeInterval.ofFinite (curryMat₁ ε hx 2 2)
      (min (curryMat₁ ε hx 2 0) (curryMat₁ ε hx 2 1))
      (le_min ((curryMat₁_isCopheneticMatrix hε.le).diag_le 2 0)
        ((curryMat₁_isCopheneticMatrix hε.le).diag_le 2 1)) =
      BarcodeInterval.ofFinite (hx - ε / 2) (hx - ε / 4) (by linarith) :=
    ofFinite_congr (by simp)
      (by simp only [curryMat₁_apply, Fin.isValue]; exact min_eq_right (by norm_num; linarith)) _ _
  rw [h0, h1, h2]

/-- Explicit Elder Rule barcode of `curryTree₂ ε hx hε`:
`{[hx - ε, ∞), [hx - 3ε/4, hx), [hx - ε/2, hx - ε/4)}`. -/
theorem curryTree₂_elderBarcode {ε hx : ℝ} (hε : 0 < ε) :
    (curryTree₂ ε hx hε).elderBarcode =
      {BarcodeInterval.ofInfinite (hx - ε),
       BarcodeInterval.ofFinite (hx - 3 * ε / 4) hx (by linarith),
       BarcodeInterval.ofFinite (hx - ε / 2) (hx - ε / 4) (by linarith)} := by
  rw [curryTree₂_def, elderBarcode_treeOfCopheneticMatrix3 (curryMat₂_isCopheneticMatrix hε.le)
    (fun _ _ h ↦ curryMat₂_strictDiag hε h) (curryMat₂_monotoneDiag hε.le)]
  have h0 : BarcodeInterval.ofInfinite (curryMat₂ ε hx 0 0) =
      BarcodeInterval.ofInfinite (hx - ε) := by simp
  have h1 : BarcodeInterval.ofFinite (curryMat₂ ε hx 1 1) (curryMat₂ ε hx 1 0)
      ((curryMat₂_isCopheneticMatrix hε.le).diag_le 1 0) =
      BarcodeInterval.ofFinite (hx - 3 * ε / 4) hx (by linarith) :=
    ofFinite_congr (by simp) (by simp) _ _
  have h2 : BarcodeInterval.ofFinite (curryMat₂ ε hx 2 2)
      (min (curryMat₂ ε hx 2 0) (curryMat₂ ε hx 2 1))
      (le_min ((curryMat₂_isCopheneticMatrix hε.le).diag_le 2 0)
        ((curryMat₂_isCopheneticMatrix hε.le).diag_le 2 1)) =
      BarcodeInterval.ofFinite (hx - ε / 2) (hx - ε / 4) (by linarith) :=
    ofFinite_congr (by simp)
      (by simp only [curryMat₂_apply, Fin.isValue]; exact min_eq_left (by norm_num; linarith)) _ _
  rw [h0, h1, h2]

/-- The two standalone Curry merge trees `curryTree₁` and `curryTree₂` have identical Elder Rule
barcodes. -/
theorem curryTree₁_elderBarcode_eq_curryTree₂ {ε hx : ℝ} (hε : 0 < ε) :
    (curryTree₁ ε hx hε).elderBarcode = (curryTree₂ ε hx hε).elderBarcode :=
  (curryTree₁_elderBarcode hε).trans (curryTree₂_elderBarcode hε).symm

/-- The two standalone Curry merge trees `curryTree₁` and `curryTree₂` are non-isomorphic in
`MT`. -/
theorem curryTree₁_toMT_ne_curryTree₂ {ε hx : ℝ} (hε : 0 < ε) :
    (curryTree₁ ε hx hε).toMT ≠ (curryTree₂ ε hx hε).toMT := by
  let L₁ := labeledOfCopheneticMatrix (curryMat₁ ε hx) (by decide)
    (curryMat₁_isCopheneticMatrix hε.le)
  let L₂ := labeledOfCopheneticMatrix (curryMat₂ ε hx) (by decide)
    (curryMat₂_isCopheneticMatrix hε.le)
  have hM₁ : L₁.copheneticMatrix = curryMat₁ ε hx :=
    copheneticMatrix_labeledOfCopheneticMatrix _ _ _
  have hM₂ : L₂.copheneticMatrix = curryMat₂ ε hx :=
    copheneticMatrix_labeledOfCopheneticMatrix _ _ _
  rw [curryTree₁_def, curryTree₂_def, ← labeledOfCopheneticMatrix_tree,
    ← labeledOfCopheneticMatrix_tree]
  refine toMT_ne_of_strictDiag_unique_heights L₁ L₂
    (fun a b hab ↦ by rw [hM₁]; exact curryMat₁_strictDiag hε hab) 1 2
    (fun c hc ↦ ?_) (fun c hc ↦ ?_) (by rw [hM₁, hM₂]; simp; linarith)
  · rw [hM₁, hM₂] at hc; fin_cases c <;> simp at hc ⊢ <;> linarith
  · rw [hM₁, hM₂] at hc; fin_cases c <;> simp at hc ⊢ <;> linarith

/-- The standalone Curry merge trees `curryTree₁` and `curryTree₂` have bottleneck distance `0`. -/
theorem curryTree₁_bottleneckDist_eq_zero {ε hx : ℝ} (hε : 0 < ε) :
    MT.bottleneckPseudoMetric.dist (curryTree₁ ε hx hε).toMT (curryTree₂ ε hx hε).toMT = 0 := by
  rw [MT.bottleneckPseudoMetric_dist, toMT_elderBarcode, toMT_elderBarcode,
    curryTree₁_elderBarcode_eq_curryTree₂ hε, bottleneckRealDist_self]

/-- The standalone Curry merge trees `curryTree₁` and `curryTree₂` have strictly positive
interleaving distance. -/
theorem curryTree₁_dist_pos {ε hx : ℝ} (hε : 0 < ε) :
    0 < dist (curryTree₁ ε hx hε).toMT (curryTree₂ ε hx hε).toMT :=
  dist_pos.mpr (curryTree₁_toMT_ne_curryTree₂ hε)

end CurryThreeBar

/-! ### 3. Grafting Three-Bar Curry Trees onto an Arbitrary Center Merge Tree -/

section Grafting

private def graftMatrix {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ) (hx : ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun a b ↦
    if ha : a.val < n then
      if hb : b.val < n then M₀ ⟨a.val, ha⟩ ⟨b.val, hb⟩ else hx
    else
      if hb : b.val < n then hx else C ⟨a.val - n, by omega⟩ ⟨b.val - n, by omega⟩

private lemma graftMatrix_apply {n : ℕ} (M₀ : Matrix (Fin n) (Fin n) ℝ) (hx : ℝ)
    (C : Matrix (Fin 3) (Fin 3) ℝ) (a b : Fin (n + 3)) :
    graftMatrix M₀ hx C a b =
      if ha : a.val < n then
        if hb : b.val < n then M₀ ⟨a.val, ha⟩ ⟨b.val, hb⟩ else hx
      else
        if hb : b.val < n then hx else C ⟨a.val - n, by omega⟩ ⟨b.val - n, by omega⟩ := by rfl

private theorem graftMatrix_isCopheneticMatrix {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ} {hx : ℝ}
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hM₀ : M₀.IsCopheneticMatrix) (hC : C.IsCopheneticMatrix)
    (hM₀_le : ∀ i j : Fin n, M₀ i j ≤ hx) (hC_le : ∀ p q : Fin 3, C p q ≤ hx) :
    (graftMatrix M₀ hx C).IsCopheneticMatrix where
  symm := by
    ext a b; rw [Matrix.transpose_apply, graftMatrix_apply, graftMatrix_apply]
    split_ifs with hb ha ha'
    · exact hM₀.apply_comm _ _
    · rfl
    · rfl
    · exact hC.apply_comm _ _
  diag_le a b := by
    rw [graftMatrix_apply, graftMatrix_apply]; split_ifs with ha hb hb'
    · exact hM₀.diag_le _ _
    · exact hM₀_le _ _
    · exact hC_le _ _
    · exact hC.diag_le _ _
  ultra a b c := by
    rw [graftMatrix_apply, graftMatrix_apply, graftMatrix_apply]
    by_cases ha : a.val < n <;> by_cases hb : b.val < n <;> by_cases hc : c.val < n <;>
      simp only [ha, hb, hc, ↓reduceDIte]
    · exact hM₀.ultra _ _ _
    · rw [max_self]; exact hM₀_le _ _
    · exact le_max_right _ _
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [max_self]; exact hC_le _ _
    · exact hC.ultra _ _ _

private theorem graftMatrix_strictDiag {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ} {hx : ℝ}
    {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₀_strict : ∀ i j : Fin n, i ≠ j → M₀ i i < M₀ i j)
    (hC_strict : ∀ p q : Fin 3, p ≠ q → C p p < C p q)
    (hM₀_lt_hx : ∀ i : Fin n, M₀ i i < hx) (hC_lt_hx : ∀ p : Fin 3, C p p < hx)
    {a b : Fin (n + 3)} (hab : a ≠ b) :
    graftMatrix M₀ hx C a a < graftMatrix M₀ hx C a b := by
  rw [graftMatrix_apply, graftMatrix_apply]; split_ifs with ha hb hb'
  · refine hM₀_strict _ _ fun h ↦ hab (Fin.ext (congrArg (@Fin.val n) h))
  · exact hM₀_lt_hx _
  · exact hC_lt_hx _
  · refine hC_strict _ _ fun h ↦ ?_
    have hv : a.val - n = b.val - n := congrArg (@Fin.val 3) h
    exact hab (Fin.ext (by omega))

private theorem graftMatrix_monotoneDiag {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ} {hx : ℝ}
    {C : Matrix (Fin 3) (Fin 3) ℝ} (hM₀_mono : Monotone fun i : Fin n ↦ M₀ i i)
    (hC_mono : Monotone fun p : Fin 3 ↦ C p p) (hM₀_le_C0 : ∀ i : Fin n, M₀ i i ≤ C 0 0) :
    Monotone fun a : Fin (n + 3) ↦ graftMatrix M₀ hx C a a := by
  intro a b hab; dsimp only; rw [graftMatrix_apply, graftMatrix_apply]; split_ifs with ha hb
  · exact hM₀_mono (Fin.le_iff_val_le_val.mpr hab)
  · exact (hM₀_le_C0 _).trans (hC_mono (Fin.zero_le _))
  · omega
  · exact hC_mono (Fin.le_iff_val_le_val.mpr (by dsimp; omega))

private lemma graftMatrix_inf_last {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ} {ε hx : ℝ}
    (hε : 0 < ε) {C : Matrix (Fin 3) (Fin 3) ℝ}
    {q₀ : Fin 3} (hq₀_lt : q₀.val < 2) (hq₀_eq : C 2 q₀ = hx - ε / 4)
    (hge : ∀ q : Fin 3, q.val < 2 → hx - ε / 4 ≤ C 2 q)
    (a : Fin (n + 3)) (ha2 : a.val = n + 2) (hne : (Finset.univ.filter (· < a)).Nonempty) :
    (Finset.univ.filter (· < a)).inf' hne (fun b ↦ graftMatrix M₀ hx C a b) = hx - ε / 4 := by
  have ha_n : ¬ a.val < n := by omega
  have hp2 : (⟨a.val - n, by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun b hb ↦ ?_)
  · let b₀ : Fin (n + 3) := ⟨n + q₀.val, by omega⟩
    have hb₀ : b₀ ∈ Finset.univ.filter (· < a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp [b₀]; omega)⟩
    have hb_n : ¬ b₀.val < n := by dsimp [b₀]; omega
    have hq_eq : (⟨b₀.val - n, by omega⟩ : Fin 3) = q₀ := Fin.ext (by dsimp [b₀]; omega)
    refine (Finset.inf'_le _ hb₀).trans ?_
    rw [graftMatrix_apply]
    simp only [ha_n, hb_n, ↓reduceDIte, hp2, hq_eq, hq₀_eq, le_rfl]
  · have hba : b.val < n + 2 := ha2 ▸ (Finset.mem_filter.mp hb).2
    rw [graftMatrix_apply]; simp only [ha_n, ↓reduceDIte, hp2]
    split_ifs with hb_n
    · linarith
    · exact hge ⟨b.val - n, by omega⟩ (by dsimp; omega)

private theorem graftMatrix_curry_inf_eq {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ} {ε hx : ℝ}
    (hε : 0 < ε) (a : Fin (n + 3)) (hne : (Finset.univ.filter (· < a)).Nonempty) :
    (Finset.univ.filter (· < a)).inf' hne (fun b ↦ graftMatrix M₀ hx (curryMat₁ ε hx) a b) =
      (Finset.univ.filter (· < a)).inf' hne (fun b ↦ graftMatrix M₀ hx (curryMat₂ ε hx) a b) := by
  by_cases han : a.val < n + 2
  · refine Finset.inf'_congr hne rfl fun b hb ↦ ?_
    have hba : b.val < a.val := (Finset.mem_filter.mp hb).2
    rw [graftMatrix_apply, graftMatrix_apply]; split_ifs with ha_lt hb_lt
    · rfl
    · omega
    · rfl
    · have hp : (⟨a.val - n, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
      have hq : (⟨b.val - n, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
      rw [hp, hq]; simp
  · have ha2 : a.val = n + 2 := by omega
    rw [graftMatrix_inf_last hε (q₀ := 1) (by decide) (by simp)
        (fun q hq ↦ by fin_cases q <;> simp at hq ⊢; linarith) a ha2 hne,
      graftMatrix_inf_last hε (q₀ := 0) (by decide) (by simp)
        (fun q hq ↦ by fin_cases q <;> simp at hq ⊢; linarith) a ha2 hne]

private noncomputable def baseLabeled {V : Type*} [Fintype V] (T : MergeTree V) :
    LabeledMergeTree V T.leaves.card where
  tree := T
  label := T.defaultMonoLeafOrder
  leaves_subset := T.defaultMonoLeafOrder.surjective_leaves

private theorem baseLabeled_strictDiag {V : Type*} [Fintype V] (T : MergeTree V)
    {i j : Fin T.leaves.card} (hij : i ≠ j) :
    (baseLabeled T).copheneticMatrix i i < (baseLabeled T).copheneticMatrix i j := by
  let ord := T.defaultMonoLeafOrder
  rw [(baseLabeled T).copheneticMatrix_diag, (baseLabeled T).copheneticMatrix_apply]
  change T (ord i) < T (T.lca (ord i) (ord j))
  have hle : ord i ≤ T.lca (ord i) (ord j) := T.le_lca_left (ord i) (ord j)
  refine lt_of_le_of_ne (T.monotone_toFun hle) fun heq ↦ hij ?_
  have hpt_eq : ord i = T.lca (ord i) (ord j) :=
    eq_of_le_of_not_lt hle fun hlt ↦ (T.strictMono_of_le hlt).ne heq
  exact ord.apply_injective
    ((T.isLeaf_def (ord i) ▸ ord.isLeaf i) (ord j) (hpt_eq ▸ T.le_lca_right _ _)).symm

private noncomputable def leavesLca {V : Type*} [Fintype V] (T : MergeTree V) : T :=
  T.lcaFinset T.leaves
    ⟨T.defaultMonoLeafOrder ⟨0, T.one_le_leaves_card⟩, T.defaultMonoLeafOrder.mem_leaves _⟩

private theorem leaf_le_leavesLca {V : Type*} [Fintype V] (T : MergeTree V) {l : T}
    (hl : l ∈ T.leaves) : l ≤ leavesLca T :=
  (T.lcaFinset_spec T.leaves _).1 l hl

private theorem baseLabeled_le_leavesLca {V : Type*} [Fintype V] (T : MergeTree V)
    (i j : Fin T.leaves.card) :
    (baseLabeled T).copheneticMatrix i j ≤ T (leavesLca T) := by
  rw [(baseLabeled T).copheneticMatrix_apply]
  exact T.monotone_toFun (T.lca_le
    (leaf_le_leavesLca T (T.defaultMonoLeafOrder.mem_leaves i))
    (leaf_le_leavesLca T (T.defaultMonoLeafOrder.mem_leaves j)))

/-- For every cellular merge tree `T` and `0 < ε`, there exists a gluing point `x : T` above all
leaves of `T` whose height window `[T x - ε, T x]` is disjoint from `T.criticalValues`. -/
theorem exists_gluing_point_disjoint_criticalValues {V : Type*} [Fintype V] (T : MergeTree V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x : T, (∀ l ∈ T.leaves, l ≤ x) ∧
      Disjoint (Set.Icc (T x - ε) (T x)) (T.criticalValues : Set ℝ) := by
  refine ⟨T.iShift (2 * ε) (by linarith) (leavesLca T), fun l hl ↦
    (leaf_le_leavesLca T hl).trans (T.le_iShift (2 * ε) (by linarith) (leavesLca T)),
    Set.disjoint_left.mpr fun c hc_win hc_crit ↦ ?_⟩
  rw [T.toFun_iShift] at hc_win
  obtain ⟨y, hy, rfl⟩ := T.mem_criticalValues_iff.mp hc_crit
  have hy_le : T y ≤ T (leavesLca T) := by
    rcases hy with hleaf | hbp
    · exact T.monotone_toFun (leaf_le_leavesLca T (T.mem_leaves_iff.mpr hleaf))
    · obtain ⟨l₁, l₂, hl₁, hl₂, -, rfl⟩ := T.isBranchPoint_def y ▸ hbp
      exact T.monotone_toFun (T.lca_le (leaf_le_leavesLca T (T.mem_leaves_iff.mpr hl₁))
        (leaf_le_leavesLca T (T.mem_leaves_iff.mpr hl₂)))
  linarith [hc_win.1]

private noncomputable def extBaseLabeled {V : Type*} [Fintype V] (T : MergeTree V)
    {ε : ℝ} (hε : 0 < ε) : LabeledMergeTree V (T.leaves.card + 3) where
  tree := T
  label a :=
    if ha : a.val < T.leaves.card then T.defaultMonoLeafOrder ⟨a.val, ha⟩
    else T.iShift (2 * ε) (by linarith) (leavesLca T)
  leaves_subset l hl := by
    obtain ⟨i, hi⟩ := T.defaultMonoLeafOrder.surjective_leaves l hl
    exact ⟨⟨i.val, by omega⟩, by simp [i.isLt, hi]⟩

private theorem extBaseLabeled_copheneticMatrix {V : Type*} [Fintype V] (T : MergeTree V)
    {ε : ℝ} (hε : 0 < ε) :
    (extBaseLabeled T hε).copheneticMatrix =
      graftMatrix (baseLabeled T).copheneticMatrix (T (leavesLca T) + 2 * ε)
        (Matrix.of fun _ _ ↦ T (leavesLca T) + 2 * ε) := by
  ext a b; rw [(extBaseLabeled T hε).copheneticMatrix_apply, graftMatrix_apply]
  dsimp only [extBaseLabeled, Matrix.of_apply]
  let x_glue : T := T.iShift (2 * ε) (by linarith) (leavesLca T)
  have hx_glue : T x_glue = T (leavesLca T) + 2 * ε := T.toFun_iShift _ _ _
  have hord_le : ∀ i : Fin T.leaves.card, T.defaultMonoLeafOrder i ≤ x_glue := fun i ↦
    (leaf_le_leavesLca T (T.defaultMonoLeafOrder.mem_leaves i)).trans (T.le_iShift _ _ _)
  split_ifs with ha hb hb'
  · exact ((baseLabeled T).copheneticMatrix_apply ⟨a.val, ha⟩ ⟨b.val, hb⟩).symm
  · rw [T.lca_eq_self_of_le (hord_le ⟨a.val, ha⟩), hx_glue]
  · rw [T.lca_comm, T.lca_eq_self_of_le (hord_le ⟨b.val, hb'⟩), hx_glue]
  · rw [T.lca_eq_self_of_le le_rfl, hx_glue]

private theorem dist_graftLabeled_le {V W : Type*} [Fintype V] [Fintype W] (T : MergeTree V)
    {ε : ℝ} (hε : 0 < ε) (L : LabeledMergeTree W (T.leaves.card + 3))
    (C : Matrix (Fin 3) (Fin 3) ℝ)
    (hLC : L.copheneticMatrix =
      graftMatrix (baseLabeled T).copheneticMatrix (T (leavesLca T) + 2 * ε) C)
    (hCb : ∀ p q : Fin 3,
      (T (leavesLca T) + 2 * ε) - ε ≤ C p q ∧ C p q ≤ T (leavesLca T) + 2 * ε) :
    dist L.tree.toMT T.toMT ≤ ε := by
  have hLdist : (extBaseLabeled T hε).labeledInterleavingDist L ≤ ε := by
    rw [LabeledMergeTree.labeledInterleavingDist_le_iff, extBaseLabeled_copheneticMatrix T hε, hLC]
    intro a b; rw [graftMatrix_apply, graftMatrix_apply]; split_ifs with ha hb
    · rw [sub_self, abs_zero]; exact hε.le
    · rw [sub_self, abs_zero]; exact hε.le
    · rw [sub_self, abs_zero]; exact hε.le
    · dsimp only [Matrix.of_apply]
      obtain ⟨hlo, hhi⟩ := hCb ⟨a.val - T.leaves.card, by omega⟩ ⟨b.val - T.leaves.card, by omega⟩
      rw [abs_le]; constructor <;> linarith
  rw [toMT_dist_eq, MergeTree.interleavingDist_symm]
  exact ((extBaseLabeled T hε).interleavingDist_le_labeledInterleavingDist L).trans hLdist

private theorem graftMatrix_unique_height_index {n : ℕ} {M₀ : Matrix (Fin n) (Fin n) ℝ}
    {ε hx : ℝ} (hε : 0 < ε) (hM₀_lt : ∀ i : Fin n, M₀ i i < hx - ε)
    (k : Fin 3) (hk : k = 1 ∨ k = 2) (c : Fin (n + 3))
    (hc : graftMatrix M₀ hx (curryMat₂ ε hx) c c = curryMat₁ ε hx k k) :
    c = ⟨n + k.val, by omega⟩ := by
  rw [graftMatrix_apply] at hc; split_ifs at hc with hc_n
  · exfalso; have hlt := hM₀_lt ⟨c.val, hc_n⟩
    rcases hk with rfl | rfl <;> simp at hc <;> linarith
  · generalize hr : (⟨c.val - n, by omega⟩ : Fin 3) = r at hc
    have hrk : r = k := by rcases hk with rfl | rfl <;> fin_cases r <;> simp at hc ⊢ <;> linarith
    have hrv : c.val - n = k.val := by rw [← hrk, ← hr]
    exact Fin.ext (by dsimp; omega)

/-- For every cellular merge tree `T` and positive radius `ε₀ > 0`, there exist two merge trees
`y₁, y₂ : MT` at interleaving distance strictly less than `ε₀` from `T.toMT` satisfying
`MT.bottleneckPseudoMetric.dist y₁ y₂ = 0` and `dist y₁ y₂ ≠ 0`. -/
theorem exists_grafted_pair_lt_dist {V : Type*} [Fintype V] (T : MergeTree V)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ y₁ y₂ : MT, dist y₁ T.toMT < ε₀ ∧ dist y₂ T.toMT < ε₀ ∧
      MT.bottleneckPseudoMetric.dist y₁ y₂ = 0 ∧ dist y₁ y₂ ≠ 0 := by
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  have hε_lt : ε < ε₀ := half_lt_self hε₀
  let hx : ℝ := T (leavesLca T) + 2 * ε
  have hM₀_lt : ∀ i j : Fin T.leaves.card, (baseLabeled T).copheneticMatrix i j < hx - ε :=
    fun i j ↦ by linarith [baseLabeled_le_leavesLca T i j]
  have hM₀_le : ∀ i j : Fin T.leaves.card, (baseLabeled T).copheneticMatrix i j ≤ hx :=
    fun i j ↦ by linarith [hM₀_lt i j]
  have hG₁ := graftMatrix_isCopheneticMatrix (baseLabeled T).copheneticMatrix_isCopheneticMatrix
    (curryMat₁_isCopheneticMatrix hε.le) hM₀_le (fun p q ↦ (curryMat₁_bounds hε.le p q).2)
  have hG₂ := graftMatrix_isCopheneticMatrix (baseLabeled T).copheneticMatrix_isCopheneticMatrix
    (curryMat₂_isCopheneticMatrix hε.le) hM₀_le (fun p q ↦ (curryMat₂_bounds hε.le p q).2)
  let L₁ := labeledOfCopheneticMatrix
    (graftMatrix (baseLabeled T).copheneticMatrix hx (curryMat₁ ε hx)) (by omega) hG₁
  let L₂ := labeledOfCopheneticMatrix
    (graftMatrix (baseLabeled T).copheneticMatrix hx (curryMat₂ ε hx)) (by omega) hG₂
  have hLM₁ : L₁.copheneticMatrix =
      graftMatrix (baseLabeled T).copheneticMatrix hx (curryMat₁ ε hx) :=
    copheneticMatrix_labeledOfCopheneticMatrix _ _ _
  have hLM₂ : L₂.copheneticMatrix =
      graftMatrix (baseLabeled T).copheneticMatrix hx (curryMat₂ ε hx) :=
    copheneticMatrix_labeledOfCopheneticMatrix _ _ _
  have hstrict₁ : ∀ a b : Fin (T.leaves.card + 3), a ≠ b →
      L₁.copheneticMatrix a a < L₁.copheneticMatrix a b := fun a b hab ↦ by
    rw [hLM₁]; exact graftMatrix_strictDiag (fun _ _ hij ↦ baseLabeled_strictDiag T hij)
      (fun _ _ hpq ↦ curryMat₁_strictDiag hε hpq) (fun i ↦ by linarith [hM₀_lt i i])
      (curryMat₁_diag_lt_hx hε) hab
  have hstrict₂ : ∀ a b : Fin (T.leaves.card + 3), a ≠ b →
      L₂.copheneticMatrix a a < L₂.copheneticMatrix a b := fun a b hab ↦ by
    rw [hLM₂]; exact graftMatrix_strictDiag (fun _ _ hij ↦ baseLabeled_strictDiag T hij)
      (fun _ _ hpq ↦ curryMat₂_strictDiag hε hpq) (fun i ↦ by linarith [hM₀_lt i i])
      (curryMat₂_diag_lt_hx hε) hab
  have hmono₀ : Monotone fun i : Fin T.leaves.card ↦ (baseLabeled T).copheneticMatrix i i :=
    fun _ _ hij ↦ by
      simp only [(baseLabeled T).copheneticMatrix_diag]
      exact T.defaultMonoLeafOrder.monotone_toFun hij
  have hmono₁ : Monotone fun a : Fin (T.leaves.card + 3) ↦ L₁.copheneticMatrix a a := by
    rw [hLM₁]; refine graftMatrix_monotoneDiag hmono₀ (curryMat₁_monotoneDiag hε.le) fun i ↦ ?_
    simp only [curryMat₁_apply, Fin.isValue, and_self, ↓reduceIte]; exact (hM₀_lt i i).le
  have hmono₂ : Monotone fun a : Fin (T.leaves.card + 3) ↦ L₂.copheneticMatrix a a := by
    rw [hLM₂]; refine graftMatrix_monotoneDiag hmono₀ (curryMat₂_monotoneDiag hε.le) fun i ↦ ?_
    simp only [curryMat₂_apply, Fin.isValue, and_self, ↓reduceIte]; exact (hM₀_lt i i).le
  have hbc : L₁.tree.elderBarcode = L₂.tree.elderBarcode :=
    elderBarcode_eq_of_strictDiag L₁ L₂ hstrict₁ hmono₁ hstrict₂ hmono₂
      (fun a ↦ by
        rw [hLM₁, hLM₂, graftMatrix_apply, graftMatrix_apply]; split_ifs with han
        · rfl
        · exact curryMat₁_diag_eq_curryMat₂_diag ε hx ⟨a.val - T.leaves.card, by omega⟩)
      (fun a hne ↦ by simp only [hLM₁, hLM₂]; exact graftMatrix_curry_inf_eq hε a hne)
  have hne_toMT : L₁.tree.toMT ≠ L₂.tree.toMT := by
    let p : Fin (T.leaves.card + 3) := ⟨T.leaves.card + 1, by omega⟩
    let q : Fin (T.leaves.card + 3) := ⟨T.leaves.card + 2, by omega⟩
    have hp_n : ¬ p.val < T.leaves.card := by dsimp [p]; omega
    have hq_n : ¬ q.val < T.leaves.card := by dsimp [q]; omega
    have hp_idx : (⟨p.val - T.leaves.card, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp [p]; omega)
    have hq_idx : (⟨q.val - T.leaves.card, by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp [q]; omega)
    refine toMT_ne_of_strictDiag_unique_heights L₁ L₂ hstrict₁ p q
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) ?_
    · have hp_val : L₁.copheneticMatrix p p = curryMat₁ ε hx 1 1 := by
        rw [hLM₁, graftMatrix_apply]; simp only [hp_n, ↓reduceDIte, hp_idx]
      rw [hp_val, hLM₂] at hc
      exact graftMatrix_unique_height_index hε (fun i ↦ hM₀_lt i i) 1 (Or.inl rfl) c hc
    · have hq_val : L₁.copheneticMatrix q q = curryMat₁ ε hx 2 2 := by
        rw [hLM₁, graftMatrix_apply]; simp only [hq_n, ↓reduceDIte, hq_idx]
      rw [hq_val, hLM₂] at hc
      exact graftMatrix_unique_height_index hε (fun i ↦ hM₀_lt i i) 2 (Or.inr rfl) c hc
    · rw [hLM₁, hLM₂, graftMatrix_apply, graftMatrix_apply]
      simp only [hp_n, hq_n, ↓reduceDIte, hp_idx, hq_idx]; simp; linarith
  refine ⟨L₁.tree.toMT, L₂.tree.toMT,
    (dist_graftLabeled_le T hε L₁ (curryMat₁ ε hx) hLM₁ (curryMat₁_bounds hε.le)).trans_lt hε_lt,
    (dist_graftLabeled_le T hε L₂ (curryMat₂ ε hx) hLM₂ (curryMat₂_bounds hε.le)).trans_lt hε_lt,
    ?_, dist_ne_zero.mpr hne_toMT⟩
  rw [MT.bottleneckPseudoMetric_dist, toMT_elderBarcode, toMT_elderBarcode, hbc,
    bottleneckRealDist_self]

private lemma exists_rep_MT (x : MT) : ∃ (k : ℕ) (T : MergeTree (Fin k)), T.toMT = x := by
  rcases Quotient.exists_rep x with ⟨⟨k, T⟩, hx⟩
  refine ⟨k, T, ?_⟩
  rw [MergeTree.toMT_def]
  have hsound :
      Quotient.mk mtSetoid ⟨Fintype.card (Fin k), T.reindex (Fintype.equivFin (Fin k))⟩ =
        Quotient.mk mtSetoid ⟨k, T⟩ :=
    Quotient.sound ⟨(MergeTree.isoReindex (Fintype.equivFin (Fin k)) T).symm⟩
  exact hsound.trans hx

/-- Every neighborhood `W ∈ 𝓝 x` of any merge tree `x : MT` contains two merge trees `y₁, y₂ ∈ W`
whose bottleneck distance is `0` while their interleaving distance is nonzero. -/
theorem no_local_isometry_nhds {x : MT} {W : Set MT} (hW : W ∈ 𝓝 x) :
    ∃ y₁ ∈ W, ∃ y₂ ∈ W, MT.bottleneckPseudoMetric.dist y₁ y₂ = 0 ∧ dist y₁ y₂ ≠ 0 := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨k, T, rfl⟩ := exists_rep_MT x
  obtain ⟨y₁, y₂, hy₁, hy₂, hdB, hdI⟩ := exists_grafted_pair_lt_dist T hε₀
  exact ⟨y₁, hball (Metric.mem_ball.mpr hy₁), y₂, hball (Metric.mem_ball.mpr hy₂), hdB, hdI⟩

/-- Every nonempty open subset `W` of `MT` contains two merge trees `y₁, y₂ ∈ W` whose bottleneck
distance is `0` while their interleaving distance is nonzero. -/
theorem no_local_isometry_isOpen {W : Set MT} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ y₁ ∈ W, ∃ y₂ ∈ W, MT.bottleneckPseudoMetric.dist y₁ y₂ = 0 ∧ dist y₁ y₂ ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  exact no_local_isometry_nhds (hW.mem_nhds hx)

end Grafting

end Papers.arxiv_2509_02755
