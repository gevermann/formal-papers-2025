module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manju S Nair, Aparna Lakshmanan S, S
   Arumugam, "The k-Sudoku Number of Graphs", arXiv:2505.04920,
   https://arxiv.org/abs/2505.04920v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Attach
public import Papers.arxiv_2505_04920.Forcing
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Pendant-Attached Bipartite Families with $\mathrm{sn}(G, 3) = n - 2$

Formalization under standard Lean axioms of the forward exact $3$-Sudoku number evaluations for
the three pendant-attached bipartite families in Theorem 3.3 of Nair, Lakshmanan S., and Arumugam
(`arXiv:2505.04920v1`, `k-sudoku_number.tex`, lines 245--263):
- `cycleGraph 4` with one pendant vertex attached at any vertex (`sn = 3 = 5 - 2`),
- `pathGraph 4` with `l > 1` pendant vertices attached at an endpoint (`sn = l + 2 = (4 + l) - 2`),
- `pathGraph 5` with one pendant vertex attached at the central vertex (`sn = 4 = 6 - 2`).

## Main declarations

- `attachGraph_cycleGraph_four_iso`, `kSudokuNumber_attachGraph_cycleGraph_four_unit_three`,
  `kSudokuNumber_attachGraph_cycleGraph_four_unit_three_at`:
  rotational symmetry and `(attachGraph (cycleGraph 4) i Set.univ ⊥).kSudokuNumber 3 = 3`.
- `attachGraph_pathGraph_four_zero_iso_three`, `kSudokuNumber_attachGraph_pathGraph_four_three`,
  `kSudokuNumber_attachGraph_pathGraph_four_zero_three`:
  endpoint-reversal symmetry and `(attachGraph (pathGraph 4) i Set.univ ⊥).kSudokuNumber 3 = l + 2`
  for `i ∈ {0, 3}` and `1 < l`.
- `kSudokuNumber_attachGraph_pathGraph_five_center_three`:
  `(attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)).kSudokuNumber 3 = 4`.

## Source correspondence

Corresponds to the forward evaluations in Theorem 3.3 of
`k-sudoku_number.tex` (`arXiv:2505.04920v1`, lines 250--263):
- `C_4 + K_1`: `attachGraph_cycleGraph_four_iso`,
  `kSudokuNumber_attachGraph_cycleGraph_four_unit_three`,
  `kSudokuNumber_attachGraph_cycleGraph_four_unit_three_at`.
- `P_4 + lK_1`: `attachGraph_pathGraph_four_zero_iso_three`,
  `kSudokuNumber_attachGraph_pathGraph_four_three`,
  `kSudokuNumber_attachGraph_pathGraph_four_zero_three`.
- `P_5 + K_1`: `kSudokuNumber_attachGraph_pathGraph_five_center_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_04920

open SimpleGraph

section AttachedFamilies

private lemma uniq_c4_attach_clue :
    ∀ x w₁ w₂ : Fin 4 ⊕ Unit,
      (w₁ = Sum.inr () ∨ w₁ = Sum.inl 2) →
      (w₂ = Sum.inr () ∨ w₂ = Sum.inl 2) →
      (attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit)).Adj x w₁ →
      (attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit)).Adj x w₂ →
      w₁ = w₂ := by
  intro x w₁ w₂ hw₁ hw₂ h₁ h₂
  rcases x with i | ⟨⟩ <;> rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
  all_goals first | rfl | (exfalso; revert h₁ h₂; fin_cases i <;> decide) |
    (exfalso; simp at h₁ h₂)

private lemma uniq_p5_attach_clue :
    ∀ x w₁ w₂ : Fin 5 ⊕ Unit,
      (w₁ = Sum.inl 0 ∨ w₁ = Sum.inl 4 ∨ w₁ = Sum.inr ()) →
      (w₂ = Sum.inl 0 ∨ w₂ = Sum.inl 4 ∨ w₂ = Sum.inr ()) →
      (attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)).Adj x w₁ →
      (attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)).Adj x w₂ →
      w₁ = w₂ := by
  intro x w₁ w₂ hw₁ hw₂ h₁ h₂
  rcases x with i | ⟨⟩ <;> rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with rfl | rfl | rfl
  all_goals first | rfl | (exfalso; revert h₁ h₂; fin_cases i <;> decide) |
    (exfalso; simp at h₁ h₂)

/-- Rotational symmetry isomorphism identifying `attachGraph (cycleGraph 4) i Set.univ ⊥` with
`attachGraph (cycleGraph 4) 0 Set.univ ⊥` via `x ↦ x - i` on `cycleGraph 4`. -/
@[expose, simps!]
def attachGraph_cycleGraph_four_iso (i : Fin 4) :
    attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit) ≃g
      attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit) where
  toFun := Sum.map (fun x ↦ x - i) id
  invFun := Sum.map (fun x ↦ x + i) id
  left_inv
    | Sum.inl x => congrArg Sum.inl (sub_add_cancel x i)
    | Sum.inr _ => rfl
  right_inv
    | Sum.inl x => congrArg Sum.inl (add_sub_cancel_right x i)
    | Sum.inr _ => rfl
  map_rel_iff' {a b} := by
    rcases a with x | u <;> rcases b with y | w
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, attachGraph_adj_inl_inl, cycleGraph_adj,
        sub_sub_sub_cancel_right]
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, id_eq, attachGraph_adj_inl_inr,
        Set.mem_univ, and_true, sub_eq_zero]
    · simp only [Equiv.coe_fn_mk, Sum.map_inr, Sum.map_inl, id_eq, attachGraph_adj_inr_inl,
        Set.mem_univ, and_true, sub_eq_zero]
    · simp only [Equiv.coe_fn_mk, Sum.map_inr, id_eq, attachGraph_adj_inr_inr]

private def c4UnitCol : Fin 4 ⊕ Unit → Fin 3
  | Sum.inl 0 => 0
  | Sum.inl 1 => 2
  | Sum.inl 2 => 1
  | Sum.inl 3 => 2
  | Sum.inr () => 2

private def p5CenterCol : Fin 5 ⊕ Unit → Fin 3
  | Sum.inl 0 => 0
  | Sum.inl 1 => 2
  | Sum.inl 2 => 1
  | Sum.inl 3 => 2
  | Sum.inl 4 => 0
  | Sum.inr () => 0

/-- Attaching a single pendant vertex to `cycleGraph 4` at `0` produces a $5$-vertex graph whose
`3`-Sudoku number equals `3`. -/
theorem kSudokuNumber_attachGraph_cycleGraph_four_unit_three :
    (attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit)).kSudokuNumber 3 = 3 := by
  classical
  let G := attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit)
  have hvalid : ∀ u v : Fin 4 ⊕ Unit, G.Adj u v → c4UnitCol u ≠ c4UnitCol v := by
    rintro (x | u) (y | w) huv
    · change (cycleGraph 4).Adj x y at huv
      fin_cases x <;> fin_cases y <;> revert huv <;> decide
    · cases w
      obtain ⟨rfl, -⟩ := (attachGraph_adj_inl_inr 0 Set.univ x ()).mp huv
      decide
    · cases u
      obtain ⟨rfl, -⟩ := (attachGraph_adj_inr_inl 0 Set.univ () y).mp huv
      decide
    · exact False.elim ((attachGraph_adj_inr_inr 0 Set.univ u w).mp huv)
  let c : G.Coloring (Fin 3) := Coloring.mk c4UnitCol fun {u v} huv ↦ hvalid u v huv
  apply le_antisymm
  · let S₀ : Set (Fin 4 ⊕ Unit) := {Sum.inl 0, Sum.inl 2, Sum.inr ()}
    have hcardS₀ : S₀.ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
    have hcol02 : c (Sum.inl 0) ≠ c (Sum.inl 2) := by change (0 : Fin 3) ≠ 1; decide
    have hle := kSudokuNumber_le_of_forall_eq (S := S₀) c fun c' hc' z ↦ by
      have h0 : c' (Sum.inl 0) = c (Sum.inl 0) := hc' (Sum.inl 0) (by simp [S₀])
      have h2 : c' (Sum.inl 2) = c (Sum.inl 2) := hc' (Sum.inl 2) (by simp [S₀])
      rcases z with x | ⟨⟩
      · fin_cases x
        · exact h0
        · exact eq_of_adj_two_colors
            ((attachGraph_adj_inl_inl 0 Set.univ 1 0).mpr (by decide))
            ((attachGraph_adj_inl_inl 0 Set.univ 1 2).mpr (by decide))
            h0 h2 hcol02
        · exact h2
        · exact eq_of_adj_two_colors
            ((attachGraph_adj_inl_inl 0 Set.univ 3 0).mpr (by decide))
            ((attachGraph_adj_inl_inl 0 Set.univ 3 2).mpr (by decide))
            h0 h2 hcol02
      · exact hc' (Sum.inr ()) (by simp [S₀])
    exact hle.trans_eq hcardS₀
  · rw [le_kSudokuNumber_iff ⟨c⟩]
    intro S c₀ hS
    by_contra hlt
    have hleaf_inr : G.IsLeaf (Sum.inr ()) := by
      rw [isLeaf_iff]
      refine ⟨Sum.inl 0, by simp [G], fun w hw ↦ ?_⟩
      rcases w with x | ⟨⟩
      · obtain ⟨rfl, -⟩ := (attachGraph_adj_inr_inl 0 Set.univ () x).mp hw
        rfl
      · exact False.elim ((attachGraph_adj_inr_inr 0 Set.univ () ()).mp hw)
    have hinrS : (Sum.inr () : Fin 4 ⊕ Unit) ∈ S :=
      subset_of_isKSudokuColoring_of_three_le (by omega) hS hleaf_inr
    have hcyc4_nei : ∀ i x : Fin 4, (cycleGraph 4).Adj i x → x = i - 1 ∨ x = i + 1 := by decide
    have hdeg_le : ∀ i : Fin 4, i ≠ 0 → G.degree (Sum.inl i) ≤ 2 := fun i hi0 ↦ by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset (Sum.inl i) ⊆ {Sum.inl (i - 1), Sum.inl (i + 1)} := by
        intro z hz
        rw [mem_neighborFinset] at hz
        rcases z with x | ⟨⟩
        · rcases hcyc4_nei i x ((attachGraph_adj_inl_inl 0 Set.univ i x).mp hz) with rfl | rfl <;>
            simp
        · obtain ⟨rfl, -⟩ := (attachGraph_adj_inl_inr 0 Set.univ i ()).mp hz
          exact False.elim (hi0 rfl)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    by_cases h2S : (Sum.inl 2 : Fin 4 ⊕ Unit) ∈ S
    · have hpair_sub : ({Sum.inr (), Sum.inl 2} : Set (Fin 4 ⊕ Unit)) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl
        · exact hinrS
        · exact h2S
      have hpair_ncard : ({Sum.inr (), Sum.inl 2} : Set (Fin 4 ⊕ Unit)).ncard = 2 :=
        Set.ncard_pair (by simp)
      have hS_eq : S = {Sum.inr (), Sum.inl 2} :=
        (Set.eq_of_subset_of_ncard_le hpair_sub (by omega) (Set.toFinite S)).symm
      let f_val : Fin 3 → Fin 4 ⊕ Unit
        | 0 => Sum.inl 1
        | 1 => Sum.inl 0
        | 2 => Sum.inl 3
      have hf_mem : ∀ j : Fin 3, f_val j ∈ Sᶜ := fun j ↦ by
        fin_cases j <;> simp [f_val, hS_eq]
      let f_inv : Fin 3 → (Sᶜ : Set (Fin 4 ⊕ Unit)) := fun j ↦ ⟨f_val j, hf_mem j⟩
      let f_to : (Sᶜ : Set (Fin 4 ⊕ Unit)) → Fin 3 := fun z ↦
        match z.1 with
        | Sum.inl 1 => 0
        | Sum.inl 0 => 1
        | Sum.inl 3 => 2
        | Sum.inl 2 => 0
        | Sum.inr () => 0
      have heq_sc : ∀ z : (Sᶜ : Set (Fin 4 ⊕ Unit)), f_inv (f_to z) = z := by
        rintro ⟨x | ⟨⟩, hz⟩
        · fin_cases x
          · rfl
          · rfl
          · exact False.elim (hz (by simp [hS_eq]))
          · rfl
        · exact False.elim (hz (by simp [hS_eq]))
      have hadj_f : ∀ j₁ j₂ : Fin 3,
          (attachGraph (cycleGraph 4) 0 Set.univ (⊥ : SimpleGraph Unit)).Adj
            (match j₁ with | 0 => Sum.inl 1 | 1 => Sum.inl 0 | 2 => Sum.inl 3)
            (match j₂ with | 0 => Sum.inl 1 | 1 => Sum.inl 0 | 2 => Sum.inl 3) ↔
          (pathGraph 3).Adj j₁ j₂ := by decide
      let e_symm : pathGraph 3 ≃g G.induce Sᶜ :=
        { toFun := f_inv
          invFun := f_to
          left_inv := fun j ↦ by fin_cases j <;> rfl
          right_inv := heq_sc
          map_rel_iff' := fun {j₁ j₂} ↦ hadj_f j₁ j₂ }
      exact not_isKSudokuColoring_three_of_iso_pathGraph hS (by omega : 1 ≤ 3) e_symm.symm
        fun z w₁ hw₁ w₂ hw₂ hadj₁ hadj₂ ↦
          uniq_c4_attach_clue z.1 w₁ w₂ (by simpa [hS_eq] using hw₁)
            (by simpa [hS_eq] using hw₂) hadj₁ hadj₂
    · have h1S : (Sum.inl 1 : Fin 4 ⊕ Unit) ∈ S := by
        by_contra h1S
        exact not_isKSudokuColoring_of_adj_degree_le (by omega) hS.isExtendablePartialColoring
          ((attachGraph_adj_inl_inl 0 Set.univ 1 2).mpr (by decide))
          h1S h2S (hdeg_le 1 (by decide)) (hdeg_le 2 (by decide)) hS
      have h3S : (Sum.inl 3 : Fin 4 ⊕ Unit) ∈ S := by
        by_contra h3S
        exact not_isKSudokuColoring_of_adj_degree_le (by omega) hS.isExtendablePartialColoring
          ((attachGraph_adj_inl_inl 0 Set.univ 2 3).mpr (by decide))
          h2S h3S (hdeg_le 2 (by decide)) (hdeg_le 3 (by decide)) hS
      have hsub : ({Sum.inr (), Sum.inl 1, Sum.inl 3} : Set (Fin 4 ⊕ Unit)) ⊆ S := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact hinrS
        · exact h1S
        · exact h3S
      have hcard3 : ({Sum.inr (), Sum.inl 1, Sum.inl 3} : Set (Fin 4 ⊕ Unit)).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide)]
      have hle_nc := Set.ncard_le_ncard hsub (Set.toFinite S)
      omega

/-- Attaching a single pendant vertex to `cycleGraph 4` at any vertex `i : Fin 4` produces a
$5$-vertex graph whose `3`-Sudoku number equals `3`. -/
theorem kSudokuNumber_attachGraph_cycleGraph_four_unit_three_at (i : Fin 4) :
    (attachGraph (cycleGraph 4) i Set.univ (⊥ : SimpleGraph Unit)).kSudokuNumber 3 = 3 := by
  rw [(attachGraph_cycleGraph_four_iso i).kSudokuNumber_eq,
    kSudokuNumber_attachGraph_cycleGraph_four_unit_three]

/-- Endpoint-reversal isomorphism between attaching `l` pendant vertices to `pathGraph 4` at `0`
and attaching `l` pendant vertices to `pathGraph 4` at `3`. -/
@[expose, simps!]
def attachGraph_pathGraph_four_zero_iso_three (l : ℕ) :
    attachGraph (pathGraph 4) 0 Set.univ (⊥ : SimpleGraph (Fin l)) ≃g
      attachGraph (pathGraph 4) 3 Set.univ (⊥ : SimpleGraph (Fin l)) where
  toFun := Sum.map (TauCeti.pathGraphRevIso 4) id
  invFun := Sum.map (TauCeti.pathGraphRevIso 4).symm id
  left_inv
    | Sum.inl x => congrArg Sum.inl ((TauCeti.pathGraphRevIso 4).symm_apply_apply x)
    | Sum.inr _ => rfl
  right_inv
    | Sum.inl x => congrArg Sum.inl ((TauCeti.pathGraphRevIso 4).apply_symm_apply x)
    | Sum.inr _ => rfl
  map_rel_iff' {a b} := by
    rcases a with x | u <;> rcases b with y | w
    · exact (TauCeti.pathGraphRevIso 4).map_adj_iff
    · change TauCeti.pathGraphRevIso 4 x = 3 ∧ w ∈ Set.univ ↔ x = 0 ∧ w ∈ Set.univ
      rw [TauCeti.pathGraphRevIso_apply]
      simp only [Set.mem_univ, and_true]
      fin_cases x <;> decide
    · change TauCeti.pathGraphRevIso 4 y = 3 ∧ u ∈ Set.univ ↔ y = 0 ∧ u ∈ Set.univ
      rw [TauCeti.pathGraphRevIso_apply]
      simp only [Set.mem_univ, and_true]
      fin_cases y <;> decide
    · rfl

/-- For every `l > 1`, attaching `l` pendant vertices to one endpoint of `pathGraph 4` yields a
graph of order `4 + l` whose `3`-Sudoku number equals `l + 2`. -/
theorem kSudokuNumber_attachGraph_pathGraph_four_three {l : ℕ} (hl : 1 < l) :
    (attachGraph (pathGraph 4) 3 Set.univ (⊥ : SimpleGraph (Fin l))).kSudokuNumber 3 = l + 2 := by
  classical
  let G := attachGraph (pathGraph 4) 3 Set.univ (⊥ : SimpleGraph (Fin l))
  let colInl : Fin 4 → Fin 3
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | 3 => 2
  let c : G.Coloring (Fin 3) :=
    Coloring.mk
      (fun z ↦ match z with
        | Sum.inl x => colInl x
        | Sum.inr j => if j.val = 0 then 0 else 1)
      fun {u v} huv ↦ by
        rcases u with x | i <;> rcases v with y | j
        · change (pathGraph 4).Adj x y at huv
          fin_cases x <;> fin_cases y <;> simp [colInl, pathGraph_adj] at huv ⊢
        · obtain ⟨rfl, -⟩ := (attachGraph_adj_inl_inr 3 Set.univ x j).mp huv
          change (2 : Fin 3) ≠ if j.val = 0 then 0 else 1
          split_ifs <;> decide
        · obtain ⟨rfl, -⟩ := (attachGraph_adj_inr_inl 3 Set.univ i y).mp huv
          change (if i.val = 0 then (0 : Fin 3) else 1) ≠ 2
          split_ifs <;> decide
        · exact False.elim ((attachGraph_adj_inr_inr 3 Set.univ i j).mp huv)
  apply le_antisymm
  · let S₀ : Set (Fin 4 ⊕ Fin l) := ({Sum.inl 2, Sum.inl 3} : Set (Fin 4 ⊕ Fin l))ᶜ
    have hcardS₀ : S₀.ncard = l + 2 := by
      rw [Set.ncard_compl, Set.ncard_pair (Sum.inl_injective.ne (by decide)),
        Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    have hle := kSudokuNumber_le_of_forall_eq (S := S₀) c fun c' hc' z ↦ by
      have h3 : c' (Sum.inl 3) = c (Sum.inl 3) := by
        let j₀ : Fin l := ⟨0, by omega⟩
        let j₁ : Fin l := ⟨1, hl⟩
        have hadj₀ : G.Adj (Sum.inl 3) (Sum.inr j₀) := by simp [G]
        have hadj₁ : G.Adj (Sum.inl 3) (Sum.inr j₁) := by simp [G]
        have hj₀S : Sum.inr j₀ ∈ S₀ := by simp [S₀]
        have hj₁S : Sum.inr j₁ ∈ S₀ := by simp [S₀]
        have hcol_ne : c (Sum.inr j₀) ≠ c (Sum.inr j₁) := by
          change (if j₀.val = 0 then (0 : Fin 3) else 1) ≠ (if j₁.val = 0 then 0 else 1)
          simp only [j₀, j₁, one_ne_zero, ↓reduceIte]; decide
        exact eq_of_adj_two_colors hadj₀ hadj₁ (hc' _ hj₀S) (hc' _ hj₁S) hcol_ne
      have h2 : c' (Sum.inl 2) = c (Sum.inl 2) := by
        have hadj₁ : G.Adj (Sum.inl 2) (Sum.inl 1) := show (pathGraph 4).Adj 2 1 by decide
        have hadj₃ : G.Adj (Sum.inl 2) (Sum.inl 3) := show (pathGraph 4).Adj 2 3 by decide
        have h1S : (Sum.inl 1 : Fin 4 ⊕ Fin l) ∈ S₀ := by simp [S₀]
        have hcol13 : c (Sum.inl 1) ≠ c (Sum.inl 3) := by change (1 : Fin 3) ≠ 2; decide
        exact eq_of_adj_two_colors hadj₁ hadj₃ (hc' _ h1S) h3 hcol13
      by_cases hz2 : z = Sum.inl 2
      · exact hz2 ▸ h2
      · by_cases hz3 : z = Sum.inl 3
        · exact hz3 ▸ h3
        · exact hc' z (by simp [S₀, hz2, hz3])
    exact hle.trans_eq hcardS₀
  · rw [le_kSudokuNumber_iff ⟨c⟩]
    intro S c₀ hS
    have hleaves := subset_of_isKSudokuColoring_of_three_le (by omega) hS
    have hleaf0 : G.IsLeaf (Sum.inl 0) := by
      rw [isLeaf_iff]
      refine ⟨Sum.inl 1, show (pathGraph 4).Adj 0 1 by decide, fun w hw ↦ ?_⟩
      rcases w with y | j
      · have hp : (pathGraph 4).Adj 0 y := (attachGraph_adj_inl_inl 3 Set.univ 0 y).mp hw
        fin_cases y <;> simp_all [pathGraph_adj]
      · obtain ⟨h03, -⟩ := (attachGraph_adj_inl_inr 3 Set.univ 0 j).mp hw
        exact False.elim ((by decide : (0 : Fin 4) ≠ 3) h03)
    have hleaf_inr : ∀ j : Fin l, G.IsLeaf (Sum.inr j) := fun j ↦ by
      rw [isLeaf_iff]
      refine ⟨Sum.inl 3, by simp [G], fun w hw ↦ ?_⟩
      rcases w with y | j'
      · obtain ⟨rfl, -⟩ := (attachGraph_adj_inr_inl 3 Set.univ j y).mp hw
        rfl
      · exact False.elim ((attachGraph_adj_inr_inr 3 Set.univ j j').mp hw)
    have hdeg1 : G.degree (Sum.inl 1) ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset (Sum.inl 1) ⊆ {Sum.inl 0, Sum.inl 2} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rcases w with y | j
        · have hp : (pathGraph 4).Adj 1 y := (attachGraph_adj_inl_inl 3 Set.univ 1 y).mp hw
          fin_cases y <;> simp_all [pathGraph_adj]
        · obtain ⟨h13, -⟩ := (attachGraph_adj_inl_inr 3 Set.univ 1 j).mp hw
          exact False.elim ((by decide : (1 : Fin 4) ≠ 3) h13)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hdeg2 : G.degree (Sum.inl 2) ≤ 2 := by
      rw [← card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset (Sum.inl 2) ⊆ {Sum.inl 1, Sum.inl 3} := by
        intro w hw
        rw [mem_neighborFinset] at hw
        rcases w with y | j
        · have hp : (pathGraph 4).Adj 2 y := (attachGraph_adj_inl_inl 3 Set.univ 2 y).mp hw
          fin_cases y <;> simp_all [pathGraph_adj]
        · obtain ⟨h23, -⟩ := (attachGraph_adj_inl_inr 3 Set.univ 2 j).mp hw
          exact False.elim ((by decide : (2 : Fin 4) ≠ 3) h23)
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have h12_mem : (Sum.inl 1 : Fin 4 ⊕ Fin l) ∈ S ∨ (Sum.inl 2 : Fin 4 ⊕ Fin l) ∈ S := by
      by_contra hneither
      rw [not_or] at hneither
      exact not_isKSudokuColoring_of_adj_degree_le (by omega) hS.isExtendablePartialColoring
        ((attachGraph_adj_inl_inl 3 Set.univ 1 2).mpr (by decide))
        hneither.1 hneither.2 hdeg1 hdeg2 hS
    let z₀ : Fin 4 ⊕ Fin l := if (Sum.inl 1 : Fin 4 ⊕ Fin l) ∈ S then Sum.inl 1 else Sum.inl 2
    have hz₀S : z₀ ∈ S := by
      dsimp only [z₀]
      split_ifs with h1
      · exact h1
      · exact h12_mem.resolve_left h1
    have hz₀_not : z₀ ∉ insert (Sum.inl 0) (Set.range (Sum.inr : Fin l → Fin 4 ⊕ Fin l)) := by
      dsimp only [z₀]
      split_ifs <;> simp
    have hsub : insert z₀ (insert (Sum.inl 0) (Set.range Sum.inr)) ⊆ S := by
      intro w hw
      rcases hw with rfl | rfl | ⟨j, rfl⟩
      · exact hz₀S
      · exact hleaves hleaf0
      · exact hleaves (hleaf_inr j)
    have hcard_base :
        (insert z₀ (insert (Sum.inl 0) (Set.range (Sum.inr : Fin l → Fin 4 ⊕ Fin l)))).ncard =
          l + 2 := by
      rw [Set.ncard_insert_of_notMem hz₀_not (Set.toFinite _),
        Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard_base ▸ Set.ncard_le_ncard hsub (Set.toFinite S)

/-- For every `l > 1`, attaching `l` pendant vertices to endpoint `0` of `pathGraph 4` yields a
graph of order `4 + l` whose `3`-Sudoku number equals `l + 2`. -/
theorem kSudokuNumber_attachGraph_pathGraph_four_zero_three {l : ℕ} (hl : 1 < l) :
    (attachGraph (pathGraph 4) 0 Set.univ (⊥ : SimpleGraph (Fin l))).kSudokuNumber 3 = l + 2 := by
  rw [(attachGraph_pathGraph_four_zero_iso_three l).kSudokuNumber_eq,
    kSudokuNumber_attachGraph_pathGraph_four_three hl]

/-- Attaching a single pendant vertex to the central vertex `2` of `pathGraph 5` yields a $6$-vertex
graph whose `3`-Sudoku number equals `4`. -/
theorem kSudokuNumber_attachGraph_pathGraph_five_center_three :
    (attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)).kSudokuNumber 3 = 4 := by
  classical
  let G := attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)
  have hvalid : ∀ u v : Fin 5 ⊕ Unit, G.Adj u v → p5CenterCol u ≠ p5CenterCol v := by
    rintro (x | u) (y | w) huv
    · change (pathGraph 5).Adj x y at huv
      fin_cases x <;> fin_cases y <;> revert huv <;> decide
    · cases w
      obtain ⟨rfl, -⟩ := (attachGraph_adj_inl_inr 2 Set.univ x ()).mp huv
      decide
    · cases u
      obtain ⟨rfl, -⟩ := (attachGraph_adj_inr_inl 2 Set.univ () y).mp huv
      decide
    · exact False.elim ((attachGraph_adj_inr_inr 2 Set.univ u w).mp huv)
  let c : G.Coloring (Fin 3) := Coloring.mk p5CenterCol fun {u v} huv ↦ hvalid u v huv
  apply le_antisymm
  · let S₀ : Set (Fin 5 ⊕ Unit) := {Sum.inl 0, Sum.inl 2, Sum.inl 4, Sum.inr ()}
    have hcardS₀ : S₀.ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
        Set.ncard_pair (by simp)]
    have hcol02 : c (Sum.inl 0) ≠ c (Sum.inl 2) := by change (0 : Fin 3) ≠ 1; decide
    have hcol24 : c (Sum.inl 2) ≠ c (Sum.inl 4) := by change (1 : Fin 3) ≠ 0; decide
    have hle := kSudokuNumber_le_of_forall_eq (S := S₀) c fun c' hc' z ↦ by
      have h0 : c' (Sum.inl 0) = c (Sum.inl 0) := hc' (Sum.inl 0) (by simp [S₀])
      have h2 : c' (Sum.inl 2) = c (Sum.inl 2) := hc' (Sum.inl 2) (by simp [S₀])
      have h4 : c' (Sum.inl 4) = c (Sum.inl 4) := hc' (Sum.inl 4) (by simp [S₀])
      rcases z with x | ⟨⟩
      · fin_cases x
        · exact h0
        · exact eq_of_adj_two_colors
            ((attachGraph_adj_inl_inl 2 Set.univ 1 0).mpr (by decide))
            ((attachGraph_adj_inl_inl 2 Set.univ 1 2).mpr (by decide))
            h0 h2 hcol02
        · exact h2
        · exact eq_of_adj_two_colors
            ((attachGraph_adj_inl_inl 2 Set.univ 3 2).mpr (by decide))
            ((attachGraph_adj_inl_inl 2 Set.univ 3 4).mpr (by decide))
            h2 h4 hcol24
        · exact h4
      · exact hc' (Sum.inr ()) (by simp [S₀])
    exact hle.trans_eq hcardS₀
  · rw [le_kSudokuNumber_iff ⟨c⟩]
    intro S c₀ hS
    by_contra hlt
    have hleaves := subset_of_isKSudokuColoring_of_three_le (by omega) hS
    have hleaf0 : G.IsLeaf (Sum.inl 0) := by
      rw [isLeaf_iff]
      refine ⟨Sum.inl 1, show (pathGraph 5).Adj 0 1 by decide, fun w hw ↦ ?_⟩
      rcases w with y | ⟨⟩
      · have hp : (pathGraph 5).Adj 0 y := (attachGraph_adj_inl_inl 2 Set.univ 0 y).mp hw
        fin_cases y <;> simp_all [pathGraph_adj]
      · obtain ⟨h02, -⟩ := (attachGraph_adj_inl_inr 2 Set.univ 0 ()).mp hw
        exact False.elim ((by decide : (0 : Fin 5) ≠ 2) h02)
    have hleaf4 : G.IsLeaf (Sum.inl 4) := by
      rw [isLeaf_iff]
      refine ⟨Sum.inl 3, show (pathGraph 5).Adj 4 3 by decide, fun w hw ↦ ?_⟩
      rcases w with y | ⟨⟩
      · have hp : (pathGraph 5).Adj 4 y := (attachGraph_adj_inl_inl 2 Set.univ 4 y).mp hw
        fin_cases y <;> simp_all [pathGraph_adj]
      · obtain ⟨h42, -⟩ := (attachGraph_adj_inl_inr 2 Set.univ 4 ()).mp hw
        exact False.elim ((by decide : (4 : Fin 5) ≠ 2) h42)
    have hleaf_inr : G.IsLeaf (Sum.inr ()) := by
      rw [isLeaf_iff]
      refine ⟨Sum.inl 2, by simp [G], fun w hw ↦ ?_⟩
      rcases w with y | ⟨⟩
      · obtain ⟨rfl, -⟩ := (attachGraph_adj_inr_inl 2 Set.univ () y).mp hw
        rfl
      · exact False.elim ((attachGraph_adj_inr_inr 2 Set.univ () ()).mp hw)
    have htriple_sub : ({Sum.inl 0, Sum.inl 4, Sum.inr ()} : Set (Fin 5 ⊕ Unit)) ⊆ S := by
      intro z hz
      rcases hz with rfl | rfl | rfl
      · exact hleaves hleaf0
      · exact hleaves hleaf4
      · exact hleaves hleaf_inr
    have htriple_ncard : ({Sum.inl 0, Sum.inl 4, Sum.inr ()} : Set (Fin 5 ⊕ Unit)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
    have hS_eq : S = {Sum.inl 0, Sum.inl 4, Sum.inr ()} :=
      (Set.eq_of_subset_of_ncard_le htriple_sub (by omega) (Set.toFinite S)).symm
    let f_val : Fin 3 → Fin 5 ⊕ Unit
      | 0 => Sum.inl 1
      | 1 => Sum.inl 2
      | 2 => Sum.inl 3
    have hf_mem : ∀ j : Fin 3, f_val j ∈ Sᶜ := fun j ↦ by
      fin_cases j <;> simp [f_val, hS_eq]
    let f_inv : Fin 3 → (Sᶜ : Set (Fin 5 ⊕ Unit)) := fun j ↦ ⟨f_val j, hf_mem j⟩
    let f_to : (Sᶜ : Set (Fin 5 ⊕ Unit)) → Fin 3 := fun z ↦
      match z.1 with
      | Sum.inl 1 => 0
      | Sum.inl 2 => 1
      | Sum.inl 3 => 2
      | Sum.inl 0 => 0
      | Sum.inl 4 => 0
      | Sum.inr () => 0
    have heq_sc : ∀ z : (Sᶜ : Set (Fin 5 ⊕ Unit)), f_inv (f_to z) = z := by
      rintro ⟨x | ⟨⟩, hz⟩
      · fin_cases x
        · exact False.elim (hz (by simp [hS_eq]))
        · rfl
        · rfl
        · rfl
        · exact False.elim (hz (by simp [hS_eq]))
      · exact False.elim (hz (by simp [hS_eq]))
    have hadj_f : ∀ j₁ j₂ : Fin 3,
        (attachGraph (pathGraph 5) 2 Set.univ (⊥ : SimpleGraph Unit)).Adj
          (match j₁ with | 0 => Sum.inl 1 | 1 => Sum.inl 2 | 2 => Sum.inl 3)
          (match j₂ with | 0 => Sum.inl 1 | 1 => Sum.inl 2 | 2 => Sum.inl 3) ↔
        (pathGraph 3).Adj j₁ j₂ := by decide
    let e_symm : pathGraph 3 ≃g G.induce Sᶜ :=
      { toFun := f_inv
        invFun := f_to
        left_inv := fun j ↦ by fin_cases j <;> rfl
        right_inv := heq_sc
        map_rel_iff' := fun {j₁ j₂} ↦ hadj_f j₁ j₂ }
    exact not_isKSudokuColoring_three_of_iso_pathGraph hS (by omega : 1 ≤ 3) e_symm.symm
      fun z w₁ hw₁ w₂ hw₂ hadj₁ hadj₂ ↦
        uniq_p5_attach_clue z.1 w₁ w₂ (by simpa [hS_eq] using hw₁)
          (by simpa [hS_eq] using hw₂) hadj₁ hadj₂

end AttachedFamilies

end Papers.arxiv_2505_04920
