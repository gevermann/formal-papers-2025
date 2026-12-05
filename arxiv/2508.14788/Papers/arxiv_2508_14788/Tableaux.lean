module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Multiset.Count
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Hom.PowersetCard
public import TauCeti.Data.Sym.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Sort

/-!
# Young Tableaux, Place Permutations, and Row/Column Orders

Combinatorial foundation for Young tableaux of shape `μ : YoungDiagram` with entries in a
universe-polymorphic type `ι`, proved under standard Lean axioms.

## Main declarations

* `Cell`, `rowBoxes`, `colBoxes`, `rowCellEquiv`, `colCellEquiv`: cells of a Young diagram,
  row/column slices, and sigma regrouping equivalences.
* `Tableau`, `placeAct`, `stabTableau`, `RPP`, `rppEquivPiPerm`, `CPP`, `cppEquivPiPerm`,
  `sign_cppEquivPiPerm`, `rstab`: right place permutation action, row/column permutation
  subgroups, sign factorization, and row stabilizers.
* `supportPermSubgroup`, `prodSupportSubgroup`, `rowPermsIn`, `rowPermsIn_union_eq_prodSupport`,
  `stab_inf_prod_rowPermsIn_eq`, `cpp_inf_supportPermSubgroup_union_eq_prodSupport`: support
  permutation subgroups and disjoint-support splitting lemmas.
* `IsRowSemistandard`, `IsColStandard`, `IsSemistandard`, `RSSYT`, `CSYT`, `SSYT`, `rowMultiset`,
  `colMultiset`, `RowEquiv`, `ColEquiv`, `rssytEquivPiSym`, `rowSort`, `HasDistinctCols`,
  `csytEquivPiPowersetCard`, `colSort`, `colSortPerm`: standardness predicates, row/column
  equivalences, sorting maps, and canonical basis bijections.
* `ColLt`, `ColLe`, `RowLt`, `RowLe`, `colLe_placeAct_of_isRowSemistandard`,
  `colEquiv_placeAct_iff_mem_rstab`, `rowLe_placeAct_of_isColStandard`,
  `rowEquiv_placeAct_iff_eq_one`: strict weak column and row orders and monotonicity under
  row- and column-preserving place permutations.

## Source correspondence

Formalizes Sections 2.1, 2.2, and 2.6 (including Definition 2.4) and the monotonicity claims used
in Proposition 4.3 of `arXiv:2508.14788`.

## Formalization notes

`stab_inf_prod_rowPermsIn_eq` provides the disjoint-support stabilizer splitting property used
to repair Lemma 5.1(iii) downstream.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset Equiv YoungDiagram

/-! ### Cells, rows, columns, and regrouping equivalences -/

/-- A cell (box) of a Young diagram `μ`. -/
abbrev Cell (μ : YoungDiagram) : Type := ↥μ.cells

/-- The finset of cells in row `i` of a Young diagram `μ`. -/
def rowBoxes (μ : YoungDiagram) (i : ℕ) : Finset (Cell μ) :=
  univ.filter fun b ↦ b.1.1 = i

/-- Membership in `rowBoxes μ i` holds precisely for cells with first coordinate `i`. -/
@[simp] theorem mem_rowBoxes {μ : YoungDiagram} {i : ℕ} {b : Cell μ} :
    b ∈ rowBoxes μ i ↔ b.1.1 = i := by simp [rowBoxes]

private def rowFinEmb (μ : YoungDiagram) (i : ℕ) : Fin (μ.rowLen i) ↪ Cell μ :=
  ⟨fun j ↦ ⟨(i, j.1), mem_iff_lt_rowLen.mpr j.2⟩,
    fun _ _ h ↦ Fin.ext (Prod.mk.inj (Subtype.ext_iff.mp h)).2⟩

private theorem rowBoxes_eq_map (μ : YoungDiagram) (i : ℕ) :
    rowBoxes μ i = univ.map (rowFinEmb μ i) := by
  ext ⟨⟨r, c⟩, hrc⟩
  simp only [mem_rowBoxes, mem_map, mem_univ, true_and, rowFinEmb]
  exact ⟨fun h ↦ h ▸ ⟨⟨c, mem_iff_lt_rowLen.mp hrc⟩, rfl⟩,
    fun ⟨_, hj⟩ ↦ (Prod.mk.inj (Subtype.ext_iff.mp hj)).1.symm⟩

/-- The number of cells in row `i` of `μ` equals `μ.rowLen i`. -/
@[simp] theorem card_rowBoxes (μ : YoungDiagram) (i : ℕ) : (rowBoxes μ i).card = μ.rowLen i := by
  rw [rowBoxes_eq_map, card_map, card_univ, Fintype.card_fin]

/-- Distinct rows of a Young diagram are disjoint. -/
theorem rowBoxes_disjoint {μ : YoungDiagram} {i₁ i₂ : ℕ} (hi : i₁ ≠ i₂) :
    Disjoint (rowBoxes μ i₁) (rowBoxes μ i₂) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ hi ((mem_rowBoxes.mp h₁).symm.trans (mem_rowBoxes.mp h₂))

/-- The finset of cells in column `j` of a Young diagram `μ`. -/
def colBoxes (μ : YoungDiagram) (j : ℕ) : Finset (Cell μ) :=
  univ.filter fun b ↦ b.1.2 = j

/-- Membership in `colBoxes μ j` holds precisely for cells with second coordinate `j`. -/
@[simp] theorem mem_colBoxes {μ : YoungDiagram} {j : ℕ} {b : Cell μ} :
    b ∈ colBoxes μ j ↔ b.1.2 = j := by simp [colBoxes]

private def colFinEmb (μ : YoungDiagram) (j : ℕ) : Fin (μ.colLen j) ↪ Cell μ :=
  ⟨fun i ↦ ⟨(i.1, j), mem_iff_lt_colLen.mpr i.2⟩,
    fun _ _ h ↦ Fin.ext (Prod.mk.inj (Subtype.ext_iff.mp h)).1⟩

private theorem colBoxes_eq_map (μ : YoungDiagram) (j : ℕ) :
    colBoxes μ j = univ.map (colFinEmb μ j) := by
  ext ⟨⟨r, c⟩, hrc⟩
  simp only [mem_colBoxes, mem_map, mem_univ, true_and, colFinEmb]
  exact ⟨fun h ↦ h ▸ ⟨⟨r, mem_iff_lt_colLen.mp hrc⟩, rfl⟩,
    fun ⟨_, hi⟩ ↦ (Prod.mk.inj (Subtype.ext_iff.mp hi)).2.symm⟩

/-- The number of cells in column `j` of `μ` equals `μ.colLen j`. -/
@[simp] theorem card_colBoxes (μ : YoungDiagram) (j : ℕ) : (colBoxes μ j).card = μ.colLen j := by
  rw [colBoxes_eq_map, card_map, card_univ, Fintype.card_fin]

/-- Distinct columns of a Young diagram are disjoint. -/
theorem colBoxes_disjoint {μ : YoungDiagram} {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) :
    Disjoint (colBoxes μ j₁) (colBoxes μ j₂) :=
  disjoint_left.mpr fun _ h₁ h₂ ↦ hj ((mem_colBoxes.mp h₁).symm.trans (mem_colBoxes.mp h₂))

private theorem cell_fst_lt {μ : YoungDiagram} (b : Cell μ) : b.1.1 < μ.colLen 0 :=
  lt_of_lt_of_le (mem_iff_lt_colLen.mp b.2) (μ.colLen_anti 0 b.1.2 (Nat.zero_le _))

private theorem cell_snd_lt {μ : YoungDiagram} (b : Cell μ) : b.1.2 < μ.rowLen 0 :=
  lt_of_lt_of_le (mem_iff_lt_rowLen.mp b.2) (μ.rowLen_anti 0 b.1.1 (Nat.zero_le _))

/-- Regrouping equivalence decomposing `Cell μ` by rows. -/
def rowCellEquiv (μ : YoungDiagram) : (Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i)) ≃ Cell μ where
  toFun p := ⟨(p.1.1, p.2.1), mem_iff_lt_rowLen.mpr p.2.2⟩
  invFun b := ⟨⟨b.1.1, cell_fst_lt b⟩, ⟨b.1.2, mem_iff_lt_rowLen.mp b.2⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Coordinates of a cell constructed via `rowCellEquiv`. -/
@[simp] theorem rowCellEquiv_apply_val (μ : YoungDiagram)
    (p : Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i)) :
    (rowCellEquiv μ p).1 = (p.1.1, p.2.1) := by rfl

/-- First (row) index of `(rowCellEquiv μ).symm b`. -/
@[simp] theorem rowCellEquiv_symm_fst (μ : YoungDiagram) (b : Cell μ) :
    ((rowCellEquiv μ).symm b).1.1 = b.1.1 := by rfl

/-- Second (column) index of `(rowCellEquiv μ).symm b`. -/
@[simp] theorem rowCellEquiv_symm_snd (μ : YoungDiagram) (b : Cell μ) :
    ((rowCellEquiv μ).symm b).2.1 = b.1.2 := by rfl

/-- Regrouping equivalence decomposing `Cell μ` by columns. -/
def colCellEquiv (μ : YoungDiagram) : (Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) ≃ Cell μ where
  toFun p := ⟨(p.2.1, p.1.1), mem_iff_lt_colLen.mpr p.2.2⟩
  invFun b := ⟨⟨b.1.2, cell_snd_lt b⟩, ⟨b.1.1, mem_iff_lt_colLen.mp b.2⟩⟩
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Coordinates of a cell constructed via `colCellEquiv`. -/
@[simp] theorem colCellEquiv_apply_val (μ : YoungDiagram)
    (p : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j)) :
    (colCellEquiv μ p).1 = (p.2.1, p.1.1) := by rfl

/-- First (column) index of `(colCellEquiv μ).symm b`. -/
@[simp] theorem colCellEquiv_symm_fst (μ : YoungDiagram) (b : Cell μ) :
    ((colCellEquiv μ).symm b).1.1 = b.1.2 := by rfl

/-- Second (row) index of `(colCellEquiv μ).symm b`. -/
@[simp] theorem colCellEquiv_symm_snd (μ : YoungDiagram) (b : Cell μ) :
    ((colCellEquiv μ).symm b).2.1 = b.1.1 := by rfl

/-! ### Tableaux and right place permutation action -/

/-- A tableau of shape `μ` with entries in `ι`. -/
abbrev Tableau (μ : YoungDiagram) (ι : Type*) : Type _ := Cell μ → ι

section PlaceAction

variable {μ : YoungDiagram} {ι : Type*}

/-- Right place permutation action of `Perm (Cell μ)` on tableaux of shape `μ`. -/
def placeAct (t : Tableau μ ι) (σ : Perm (Cell μ)) : Tableau μ ι := fun b ↦ t (σ b)

/-- Unapplied definitional equation for `placeAct`. -/
theorem placeAct_def (t : Tableau μ ι) (σ : Perm (Cell μ)) :
    placeAct t σ = fun b ↦ t (σ b) := by rfl

/-- Evaluation of `placeAct t σ` at a cell `b`. -/
@[simp] theorem placeAct_apply (t : Tableau μ ι) (σ : Perm (Cell μ)) (b : Cell μ) :
    placeAct t σ b = t (σ b) := by rfl

/-- The identity permutation acts trivially on tableaux. -/
@[simp] theorem placeAct_one (t : Tableau μ ι) : placeAct t 1 = t := by rfl

/-- Right action law for `placeAct`. -/
@[simp] theorem placeAct_mul (t : Tableau μ ι) (σ τ : Perm (Cell μ)) :
    placeAct (placeAct t σ) τ = placeAct t (σ * τ) := by rfl

/-- Moving a place permutation across an equality of tableaux. -/
theorem placeAct_eq_iff {t u : Tableau μ ι} {σ : Perm (Cell μ)} :
    placeAct t σ = u ↔ t = placeAct u σ⁻¹ := by constructor <;> rintro rfl <;> simp

/-- The stabilizer subgroup of a tableau `t` under the right place permutation action. -/
def stabTableau (t : Tableau μ ι) : Subgroup (Perm (Cell μ)) where
  carrier := { σ | placeAct t σ = t }
  mul_mem' {σ τ} hσ hτ := by change placeAct t (σ * τ) = t; rw [← placeAct_mul, hσ, hτ]
  one_mem' := placeAct_one t
  inv_mem' {σ} hσ := (placeAct_eq_iff.mp hσ).symm

/-- Membership criterion for `stabTableau t`. -/
@[simp] theorem mem_stabTableau {t : Tableau μ ι} {σ : Perm (Cell μ)} :
    σ ∈ stabTableau t ↔ placeAct t σ = t := Iff.rfl

/-- Elementwise conjugation formula for the stabilizer of a permuted tableau. -/
theorem mem_stabTableau_placeAct (t : Tableau μ ι) (τ σ : Perm (Cell μ)) :
    σ ∈ stabTableau (placeAct t τ) ↔ τ * σ * τ⁻¹ ∈ stabTableau t := by
  simp only [mem_stabTableau, placeAct_mul]
  refine ⟨fun h ↦ by rw [← placeAct_mul, h, placeAct_mul, mul_inv_cancel, placeAct_one],
    fun h ↦ by calc placeAct t (τ * σ) = placeAct (placeAct t (τ * σ * τ⁻¹)) τ := by
                      simp [mul_assoc]
                  _ = placeAct t τ := by rw [h]⟩

/-- Stabilizer of a permuted tableau as a conjugate subgroup. -/
theorem stabTableau_placeAct (t : Tableau μ ι) (τ : Perm (Cell μ)) :
    stabTableau (placeAct t τ) = Subgroup.map (MulAut.conj τ⁻¹).toMonoidHom (stabTableau t) := by
  ext σ; rw [mem_stabTableau_placeAct, Subgroup.mem_map]
  exact ⟨fun h ↦ ⟨τ * σ * τ⁻¹, h, by simp [mul_assoc]⟩,
    fun ⟨ρ, hρ, h⟩ ↦ by subst h; simpa [mul_assoc] using hρ⟩

end PlaceAction

private def sigmaFiberPerm {α : Type*} {β : α → Type*} (π : Perm (Σ a, β a))
    (hπ : ∀ p, (π p).1 = p.1) (a : α) : Perm (β a) :=
  have hinv : ∀ y : β a, (π⁻¹ ⟨a, y⟩).1 = a := fun y ↦ by
    have h := hπ (π⁻¹ ⟨a, y⟩); simpa using h.symm
  { toFun := fun y ↦ cast (congrArg β (hπ ⟨a, y⟩)) (π ⟨a, y⟩).2
    invFun := fun y ↦ cast (congrArg β (hinv y)) (π⁻¹ ⟨a, y⟩).2
    left_inv := fun y ↦ by
      set z := cast (congrArg β (hπ ⟨a, y⟩)) (π ⟨a, y⟩).2
      have hz : (⟨a, z⟩ : Σ x, β x) = π ⟨a, y⟩ := Sigma.ext (hπ ⟨a, y⟩).symm (cast_heq _ _)
      have h2 : (⟨a, cast (congrArg β (hinv z)) (π⁻¹ ⟨a, z⟩).2⟩ : Σ x, β x) = ⟨a, y⟩ :=
        calc (⟨a, cast (congrArg β (hinv z)) (π⁻¹ ⟨a, z⟩).2⟩ : Σ x, β x)
            = π⁻¹ ⟨a, z⟩ := Sigma.ext (hinv z).symm (cast_heq _ _)
          _ = π⁻¹ (π ⟨a, y⟩) := congrArg (fun p ↦ π⁻¹ p) hz
          _ = ⟨a, y⟩ := π.symm_apply_apply _
      exact eq_of_heq (Sigma.mk.inj h2).2
    right_inv := fun y ↦ by
      set z := cast (congrArg β (hinv y)) (π⁻¹ ⟨a, y⟩).2
      have hz : (⟨a, z⟩ : Σ x, β x) = π⁻¹ ⟨a, y⟩ := Sigma.ext (hinv y).symm (cast_heq _ _)
      have h2 : (⟨a, cast (congrArg β (hπ ⟨a, z⟩)) (π ⟨a, z⟩).2⟩ : Σ x, β x) = ⟨a, y⟩ :=
        calc (⟨a, cast (congrArg β (hπ ⟨a, z⟩)) (π ⟨a, z⟩).2⟩ : Σ x, β x)
            = π ⟨a, z⟩ := Sigma.ext (hπ ⟨a, z⟩).symm (cast_heq _ _)
          _ = π (π⁻¹ ⟨a, y⟩) := congrArg (fun p ↦ π p) hz
          _ = ⟨a, y⟩ := π.apply_symm_apply _
      exact eq_of_heq (Sigma.mk.inj h2).2 }

private theorem sigmaFiberPerm_mk {α : Type*} {β : α → Type*} (π : Perm (Σ a, β a))
    (hπ : ∀ p, (π p).1 = p.1) (a : α) (y : β a) :
    (⟨a, sigmaFiberPerm π hπ a y⟩ : Σ x, β x) = π ⟨a, y⟩ :=
  Sigma.ext (hπ ⟨a, y⟩).symm (cast_heq _ _)

private def sigmaSubgroupEquivPiPerm {α γ : Type*} {β : α → Type*} (e : (Σ a, β a) ≃ γ)
    (H : Subgroup (Perm γ)) (hH : ∀ σ, σ ∈ H ↔ ∀ x, (e.symm (σ x)).1 = (e.symm x).1) :
    H ≃* ((a : α) → Perm (β a)) where
  toFun σ a := sigmaFiberPerm (e.symm.permCongr σ.1)
    (fun p ↦ by simpa [permCongr_apply] using (hH σ.1).mp σ.2 (e p)) a
  invFun f := ⟨e.permCongr (sigmaCongrRight f), (hH _).mpr fun x ↦ by simp [permCongr_apply]⟩
  left_inv σ := Subtype.ext <| Equiv.ext fun x ↦ by
    obtain ⟨⟨a, y⟩, rfl⟩ := e.surjective x
    have h := congrArg e (sigmaFiberPerm_mk (e.symm.permCongr σ.1)
      (fun p ↦ by simpa [permCongr_apply] using (hH σ.1).mp σ.2 (e p)) a y)
    simpa [permCongr_apply] using h
  right_inv f := funext fun a ↦ Equiv.ext fun y ↦ by
    have h := sigmaFiberPerm_mk (e.symm.permCongr (e.permCongr (sigmaCongrRight f)))
      (fun p ↦ by simp [permCongr_apply]) a y
    simp only [permCongr_apply, symm_symm, symm_apply_apply, sigmaCongrRight_apply] at h
    exact eq_of_heq (Sigma.mk.inj h).2
  map_mul' σ τ := funext fun a ↦ Equiv.ext fun y ↦ by
    have hσ := sigmaFiberPerm_mk (e.symm.permCongr σ.1)
      (fun p ↦ by simpa [permCongr_apply] using (hH σ.1).mp σ.2 (e p)) a
    have hτ := sigmaFiberPerm_mk (e.symm.permCongr τ.1)
      (fun p ↦ by simpa [permCongr_apply] using (hH τ.1).mp τ.2 (e p)) a y
    have hστ := sigmaFiberPerm_mk (e.symm.permCongr (σ * τ).1)
      (fun p ↦ by simpa [permCongr_apply] using (hH (σ * τ).1).mp (σ * τ).2 (e p)) a y
    have hmul : (e.symm.permCongr (σ * τ).1) ⟨a, y⟩ =
        (e.symm.permCongr σ.1) ((e.symm.permCongr τ.1) ⟨a, y⟩) := by simp [permCongr_apply]
    exact eq_of_heq (Sigma.mk.inj <|
      hστ.trans (hmul.trans ((congrArg (e.symm.permCongr σ.1) hτ.symm).trans (hσ _).symm))).2

/-- The subgroup of row-preserving place permutations of `μ`. -/
def RPP (μ : YoungDiagram) : Subgroup (Perm (Cell μ)) where
  carrier := { σ | ∀ b : Cell μ, (σ b).1.1 = b.1.1 }
  mul_mem' hσ hτ b := (hσ _).trans (hτ b)
  one_mem' _ := rfl
  inv_mem' {σ} hσ b := by have h := hσ (σ⁻¹ b); simpa using h.symm

/-- Membership criterion for `RPP μ`. -/
@[simp] theorem mem_RPP {μ : YoungDiagram} {σ : Perm (Cell μ)} :
    σ ∈ RPP μ ↔ ∀ b : Cell μ, (σ b).1.1 = b.1.1 := Iff.rfl

/-- Group isomorphism between `RPP μ` and the product of row symmetric groups. -/
def rppEquivPiPerm (μ : YoungDiagram) :
    RPP μ ≃* ((i : Fin (μ.colLen 0)) → Perm (Fin (μ.rowLen i))) :=
  sigmaSubgroupEquivPiPerm (rowCellEquiv μ) (RPP μ) fun _ ↦
    ⟨fun h b ↦ Fin.ext (h b), fun h b ↦ congrArg Fin.val (h b)⟩

/-- Action of `rppEquivPiPerm` intertwined with `rowCellEquiv`. -/
@[simp] theorem rowCellEquiv_rppEquivPiPerm (μ : YoungDiagram) (σ : RPP μ)
    (i : Fin (μ.colLen 0)) (j : Fin (μ.rowLen i)) :
    rowCellEquiv μ ⟨i, rppEquivPiPerm μ σ i j⟩ = σ.1 (rowCellEquiv μ ⟨i, j⟩) := by
  have h := congrArg (rowCellEquiv μ) (sigmaFiberPerm_mk ((rowCellEquiv μ).symm.permCongr σ.1)
    (fun p ↦ Fin.ext (by simpa [permCongr_apply] using σ.2 (rowCellEquiv μ p))) i j)
  simpa [rppEquivPiPerm, sigmaSubgroupEquivPiPerm, permCongr_apply] using h

/-- Coordinate evaluation of `rppEquivPiPerm`. -/
theorem rppEquivPiPerm_apply (μ : YoungDiagram) (σ : RPP μ)
    (i : Fin (μ.colLen 0)) (j : Fin (μ.rowLen i)) :
    (rppEquivPiPerm μ σ i j).1 = (σ.1 (rowCellEquiv μ ⟨i, j⟩)).1.2 := by
  rw [← rowCellEquiv_rppEquivPiPerm]; rfl

/-- Evaluation of the inverse of `rppEquivPiPerm` on a row-indexed cell. -/
@[simp] theorem rppEquivPiPerm_symm_apply (μ : YoungDiagram)
    (f : (i : Fin (μ.colLen 0)) → Perm (Fin (μ.rowLen i)))
    (i : Fin (μ.colLen 0)) (j : Fin (μ.rowLen i)) :
    ((rppEquivPiPerm μ).symm f).1 (rowCellEquiv μ ⟨i, j⟩) = rowCellEquiv μ ⟨i, f i j⟩ := by
  simp [rppEquivPiPerm, sigmaSubgroupEquivPiPerm, permCongr_apply]

/-- The subgroup of column-preserving place permutations of `μ`. -/
def CPP (μ : YoungDiagram) : Subgroup (Perm (Cell μ)) where
  carrier := { σ | ∀ b : Cell μ, (σ b).1.2 = b.1.2 }
  mul_mem' hσ hτ b := (hσ _).trans (hτ b)
  one_mem' _ := rfl
  inv_mem' {σ} hσ b := by have h := hσ (σ⁻¹ b); simpa using h.symm

/-- Membership criterion for `CPP μ`. -/
@[simp] theorem mem_CPP {μ : YoungDiagram} {σ : Perm (Cell μ)} :
    σ ∈ CPP μ ↔ ∀ b : Cell μ, (σ b).1.2 = b.1.2 := Iff.rfl

/-- Group isomorphism between `CPP μ` and the product of column symmetric groups. -/
def cppEquivPiPerm (μ : YoungDiagram) :
    CPP μ ≃* ((j : Fin (μ.rowLen 0)) → Perm (Fin (μ.colLen j))) :=
  sigmaSubgroupEquivPiPerm (colCellEquiv μ) (CPP μ) fun _ ↦
    ⟨fun h b ↦ Fin.ext (h b), fun h b ↦ congrArg Fin.val (h b)⟩

/-- Action of `cppEquivPiPerm` intertwined with `colCellEquiv`. -/
@[simp] theorem colCellEquiv_cppEquivPiPerm (μ : YoungDiagram) (σ : CPP μ)
    (j : Fin (μ.rowLen 0)) (i : Fin (μ.colLen j)) :
    colCellEquiv μ ⟨j, cppEquivPiPerm μ σ j i⟩ = σ.1 (colCellEquiv μ ⟨j, i⟩) := by
  have h := congrArg (colCellEquiv μ) (sigmaFiberPerm_mk ((colCellEquiv μ).symm.permCongr σ.1)
    (fun p ↦ Fin.ext (by simpa [permCongr_apply] using σ.2 (colCellEquiv μ p))) j i)
  simpa [cppEquivPiPerm, sigmaSubgroupEquivPiPerm, permCongr_apply] using h

/-- Coordinate evaluation of `cppEquivPiPerm`. -/
theorem cppEquivPiPerm_apply (μ : YoungDiagram) (σ : CPP μ)
    (j : Fin (μ.rowLen 0)) (i : Fin (μ.colLen j)) :
    (cppEquivPiPerm μ σ j i).1 = (σ.1 (colCellEquiv μ ⟨j, i⟩)).1.1 := by
  rw [← colCellEquiv_cppEquivPiPerm]; rfl

/-- Evaluation of the inverse of `cppEquivPiPerm` on a column-indexed cell. -/
@[simp] theorem cppEquivPiPerm_symm_apply (μ : YoungDiagram)
    (f : (j : Fin (μ.rowLen 0)) → Perm (Fin (μ.colLen j)))
    (j : Fin (μ.rowLen 0)) (i : Fin (μ.colLen j)) :
    ((cppEquivPiPerm μ).symm f).1 (colCellEquiv μ ⟨j, i⟩) = colCellEquiv μ ⟨j, f j i⟩ := by
  simp [cppEquivPiPerm, sigmaSubgroupEquivPiPerm, permCongr_apply]

private def sigmaFiberEquiv {α : Type*} {β : α → Type*} (a : α) :
    β a ≃ { p : Σ x, β x // p.1 = a } :=
  ⟨fun y ↦ ⟨⟨a, y⟩, rfl⟩, fun p ↦ p.2 ▸ p.1.2, fun _ ↦ rfl, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩

private theorem list_prod_sigmaExtend {α : Type*} [DecidableEq α] {β : α → Type*}
    (f : (a : α) → Perm (β a)) :
    ∀ {l : List α}, l.Nodup → ∀ p : Σ x, β x,
      (l.map fun a ↦ (f a).extendDomain (sigmaFiberEquiv a)).prod p =
        if p.1 ∈ l then ⟨p.1, f p.1 p.2⟩ else p
  | [], _, _ => by simp
  | a :: l, hl, p => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, Perm.mul_apply, list_prod_sigmaExtend f hl.2 p]
    by_cases hp : p.1 ∈ l
    · simp only [hp, List.mem_cons_of_mem a hp, ↓reduceIte]
      exact Perm.extendDomain_apply_not_subtype (f a) (sigmaFiberEquiv a) fun h ↦ hl.1 (h ▸ hp)
    · simp only [hp, ↓reduceIte]
      by_cases hpa : p.1 = a
      · rcases p with ⟨x, y⟩; subst hpa; simp only [List.mem_cons_self, ↓reduceIte]
        simpa [sigmaFiberEquiv] using Perm.extendDomain_apply_image (f x) (sigmaFiberEquiv x) y
      · simp only [List.mem_cons, hpa, hp, or_self, ↓reduceIte]
        exact Perm.extendDomain_apply_not_subtype (f a) (sigmaFiberEquiv a) hpa

/-- The sign of a column-preserving place permutation is the product of its column signs. -/
theorem sign_cppEquivPiPerm (μ : YoungDiagram) (σ : CPP μ) :
    Perm.sign (σ : Perm (Cell μ)) =
      ∏ j : Fin (μ.rowLen 0), Perm.sign (cppEquivPiPerm μ σ j) := by
  have hσ : (σ : Perm (Cell μ)) =
      (colCellEquiv μ).permCongr (sigmaCongrRight (cppEquivPiPerm μ σ)) := by
    simpa [cppEquivPiPerm, sigmaSubgroupEquivPiPerm] using
      (congrArg Subtype.val ((cppEquivPiPerm μ).symm_apply_apply σ)).symm
  rw [hσ, Perm.sign_permCongr]
  let β : Fin (μ.rowLen 0) → Type := fun j ↦ Fin (μ.colLen j)
  let f : (j : Fin (μ.rowLen 0)) → Perm (β j) := cppEquivPiPerm μ σ
  let l : List (Fin (μ.rowLen 0)) := univ.toList
  have hprod : (l.map fun j ↦ (f j).extendDomain (sigmaFiberEquiv (β := β) j)).prod =
      sigmaCongrRight f := Equiv.ext fun p ↦ by
    rw [list_prod_sigmaExtend f (nodup_toList _),
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_toList.mpr (mem_univ p.1)) h]; rfl
  rw [← hprod, map_list_prod, List.map_map]
  have hsign : (Perm.sign ∘ fun j ↦ (f j).extendDomain (sigmaFiberEquiv (β := β) j)) =
      fun j ↦ Perm.sign (f j) :=
    funext fun j ↦ Perm.sign_extendDomain (f j) (sigmaFiberEquiv (β := β) j)
  rw [hsign, ← Multiset.prod_coe, ← Multiset.map_coe, coe_toList]; rfl

/-- The row stabilizer subgroup `stabTableau t ⊓ RPP μ` of a tableau `t`. -/
def rstab {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι) : Subgroup (Perm (Cell μ)) :=
  stabTableau t ⊓ RPP μ

/-- Definitional equality for `rstab`. -/
theorem rstab_def {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι) :
    rstab t = stabTableau t ⊓ RPP μ := by rfl

/-- Membership criterion for `rstab t` in `simp`-normal form. -/
@[simp] theorem mem_rstab {μ : YoungDiagram} {ι : Type*} {t : Tableau μ ι} {σ : Perm (Cell μ)} :
    σ ∈ rstab t ↔ placeAct t σ = t ∧ ∀ b : Cell μ, (σ b).1.1 = b.1.1 := Iff.rfl

/-- Membership in `rstab t` as conjunction of membership in `stabTableau t` and `RPP μ`. -/
theorem mem_rstab_iff {μ : YoungDiagram} {ι : Type*} {t : Tableau μ ι} {σ : Perm (Cell μ)} :
    σ ∈ rstab t ↔ σ ∈ stabTableau t ∧ σ ∈ RPP μ := Iff.rfl

/-- `rstab t` is contained in `RPP μ`. -/
theorem rstab_le_RPP {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι) : rstab t ≤ RPP μ :=
  inf_le_right

/-- `rstab t` is contained in `stabTableau t`. -/
theorem rstab_le_stabTableau {μ : YoungDiagram} {ι : Type*} (t : Tableau μ ι) :
    rstab t ≤ stabTableau t := inf_le_left

/-! ### Support permutation subgroups and splitting properties -/

section SupportSubgroups

variable {μ : YoungDiagram}

/-- The subgroup of permutations fixing every cell outside `S`. -/
def supportPermSubgroup (S : Finset (Cell μ)) : Subgroup (Perm (Cell μ)) where
  carrier := { σ | ∀ b : Cell μ, b ∉ S → σ b = b }
  mul_mem' {σ τ} hσ hτ b hb := by change σ (τ b) = b; rw [hτ b hb, hσ b hb]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ b hb := σ.symm_apply_eq.mpr (hσ b hb).symm

/-- Membership criterion for `supportPermSubgroup S`. -/
@[simp] theorem mem_supportPermSubgroup {S : Finset (Cell μ)} {σ : Perm (Cell μ)} :
    σ ∈ supportPermSubgroup S ↔ ∀ b : Cell μ, b ∉ S → σ b = b := Iff.rfl

/-- Permutations supported on `S` map `S` into itself. -/
theorem supportPermSubgroup_apply_mem {S : Finset (Cell μ)} {σ : Perm (Cell μ)}
    (hσ : σ ∈ supportPermSubgroup S) {b : Cell μ} (hb : b ∈ S) : σ b ∈ S := by
  by_contra hnot
  have hinv := (supportPermSubgroup S).inv_mem hσ (σ b) hnot
  rw [Perm.inv_def, symm_apply_apply] at hinv
  exact hnot (hinv ▸ hb)

/-- Monotonicity of `supportPermSubgroup` in the support finset. -/
theorem supportPermSubgroup_mono {A B : Finset (Cell μ)} (h : A ⊆ B) :
    supportPermSubgroup A ≤ supportPermSubgroup B := fun _ hσ b hb ↦ hσ b fun hA ↦ hb (h hA)

/-- Permutations supported on disjoint finsets commute. -/
theorem supportPermSubgroup_disjoint_commute {A B : Finset (Cell μ)} (hAB : Disjoint A B)
    {σ τ : Perm (Cell μ)} (hσ : σ ∈ supportPermSubgroup A) (hτ : τ ∈ supportPermSubgroup B) :
    Commute σ τ := Equiv.ext fun b ↦ by
  change σ (τ b) = τ (σ b)
  by_cases hbA : b ∈ A
  · rw [hτ b (disjoint_left.mp hAB hbA),
      hτ (σ b) (disjoint_left.mp hAB (supportPermSubgroup_apply_mem hσ hbA))]
  · by_cases hbB : b ∈ B
    · rw [hσ b hbA, hσ (τ b) (disjoint_right.mp hAB (supportPermSubgroup_apply_mem hτ hbB))]
    · rw [hσ b hbA, hτ b hbB, hσ b hbA]

/-- The intersection of support permutation subgroups on disjoint finsets is trivial. -/
theorem supportPermSubgroup_inf_eq_bot {A B : Finset (Cell μ)} (hAB : Disjoint A B) :
    supportPermSubgroup A ⊓ supportPermSubgroup B = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hA, hB⟩ ↦ Subgroup.mem_bot.mpr <| Equiv.ext fun b ↦
    if hbA : b ∈ A then hB b (disjoint_left.mp hAB hbA) else hA b hbA

/-- The subgroup supported on `Finset.univ` is the full symmetric group. -/
theorem supportPermSubgroup_univ (μ : YoungDiagram) :
    supportPermSubgroup (univ : Finset (Cell μ)) = ⊤ := by ext; simp

/-- The join `supportPermSubgroup A ⊔ supportPermSubgroup B`, modeling `S_A × S_B`. -/
def prodSupportSubgroup (A B : Finset (Cell μ)) : Subgroup (Perm (Cell μ)) :=
  supportPermSubgroup A ⊔ supportPermSubgroup B

/-- Definitional equality for `prodSupportSubgroup`. -/
theorem prodSupportSubgroup_def (A B : Finset (Cell μ)) :
    prodSupportSubgroup A B = supportPermSubgroup A ⊔ supportPermSubgroup B := by rfl

/-- `prodSupportSubgroup A B` is contained in `supportPermSubgroup (A ∪ B)`. -/
theorem prodSupportSubgroup_le_union (A B : Finset (Cell μ)) :
    prodSupportSubgroup A B ≤ supportPermSubgroup (A ∪ B) :=
  sup_le (supportPermSubgroup_mono subset_union_left) (supportPermSubgroup_mono subset_union_right)

/-- For disjoint `A, B`, `prodSupportSubgroup A B` consists of products `a * b` with
`a ∈ supportPermSubgroup A` and `b ∈ supportPermSubgroup B`. -/
theorem mem_prodSupportSubgroup_iff_exists {A B : Finset (Cell μ)} (hAB : Disjoint A B)
    {σ : Perm (Cell μ)} :
    σ ∈ prodSupportSubgroup A B ↔
      ∃ a ∈ supportPermSubgroup A, ∃ b ∈ supportPermSubgroup B, σ = a * b := by
  refine ⟨fun hσ ↦ ?_, fun ⟨a, ha, b, hb, h⟩ ↦ h ▸
    mul_mem (le_sup_left (a := supportPermSubgroup A) ha)
      (le_sup_right (b := supportPermSubgroup B) hb)⟩
  let P : Subgroup (Perm (Cell μ)) :=
    { carrier := { τ | ∃ a ∈ supportPermSubgroup A, ∃ b ∈ supportPermSubgroup B, τ = a * b }
      one_mem' := ⟨1, one_mem _, 1, one_mem _, by simp⟩
      mul_mem' := fun ⟨a₁, ha₁, b₁, hb₁, h₁⟩ ⟨a₂, ha₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ * a₂, mul_mem ha₁ ha₂, b₁ * b₂, mul_mem hb₁ hb₂, by
          rw [h₁, h₂, mul_assoc, ← mul_assoc b₁,
            (supportPermSubgroup_disjoint_commute hAB ha₂ hb₁).symm.eq,
            mul_assoc a₂, ← mul_assoc]⟩
      inv_mem' := fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a⁻¹, inv_mem ha, b⁻¹, inv_mem hb, by
        rw [h, mul_inv_rev,
          (supportPermSubgroup_disjoint_commute hAB (inv_mem ha) (inv_mem hb)).symm.eq]⟩ }
  exact (sup_le (fun a ha ↦ ⟨a, ha, 1, one_mem _, by simp⟩)
    (fun b hb ↦ ⟨1, one_mem _, b, hb, by simp⟩) : prodSupportSubgroup A B ≤ P) hσ

private def restrictPermOfMapsTo (A : Finset (Cell μ)) (σ : Perm (Cell μ))
    (hA : ∀ b ∈ A, σ b ∈ A) : Perm (Cell μ) :=
  have hImg : A.image σ = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr hA) (by rw [card_image_of_injective _ σ.injective])
  have hAinv : ∀ b ∈ A, σ.symm b ∈ A := fun b hb ↦ by
    rw [← hImg, mem_image] at hb; obtain ⟨c, hc, rfl⟩ := hb; simpa using hc
  ⟨fun b ↦ if b ∈ A then σ b else b, fun b ↦ if b ∈ A then σ.symm b else b,
    fun b ↦ by by_cases hb : b ∈ A <;> simp [hb, hA],
    fun b ↦ by by_cases hb : b ∈ A <;> simp [hb, hAinv]⟩

/-- For disjoint `A, B`, `prodSupportSubgroup A B` consists of permutations preserving `A` and `B`
and fixing the complement of `A ∪ B`. -/
theorem mem_prodSupportSubgroup_iff_mapsTo {A B : Finset (Cell μ)} (hAB : Disjoint A B)
    {σ : Perm (Cell μ)} :
    σ ∈ prodSupportSubgroup A B ↔
      (∀ b ∈ A, σ b ∈ A) ∧ (∀ b ∈ B, σ b ∈ B) ∧ (∀ b ∉ A ∪ B, σ b = b) := by
  rw [mem_prodSupportSubgroup_iff_exists hAB]
  refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ h ▸ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
    fun ⟨hA, hB, hout⟩ ↦ ⟨restrictPermOfMapsTo A σ hA,
      fun x hx ↦ by simp [restrictPermOfMapsTo, hx], restrictPermOfMapsTo B σ hB,
      fun x hx ↦ by simp [restrictPermOfMapsTo, hx], Equiv.ext fun x ↦ ?_⟩⟩
  · change a (b x) ∈ A; rw [hb x (disjoint_left.mp hAB hx)]
    exact supportPermSubgroup_apply_mem ha hx
  · have hbx := supportPermSubgroup_apply_mem hb hx
    change a (b x) ∈ B; rw [ha (b x) (disjoint_right.mp hAB hbx)]; exact hbx
  · simp only [mem_union, not_or] at hx; change a (b x) = x; rw [hb x hx.2, ha x hx.1]
  · change σ x = restrictPermOfMapsTo A σ hA (restrictPermOfMapsTo B σ hB x)
    by_cases hxA : x ∈ A
    · simp [restrictPermOfMapsTo, hxA, disjoint_left.mp hAB hxA]
    · by_cases hxB : x ∈ B
      · simp [restrictPermOfMapsTo, hxB, disjoint_right.mp hAB (hB x hxB)]
      · simp [restrictPermOfMapsTo, hxA, hxB, hout x (by simp [hxA, hxB])]

/-- Row-preserving permutations supported on `D`: `RPP μ ⊓ supportPermSubgroup D`. -/
def rowPermsIn (μ : YoungDiagram) (D : Finset (Cell μ)) : Subgroup (Perm (Cell μ)) :=
  RPP μ ⊓ supportPermSubgroup D

/-- Definitional equality for `rowPermsIn`. -/
theorem rowPermsIn_def (μ : YoungDiagram) (D : Finset (Cell μ)) :
    rowPermsIn μ D = RPP μ ⊓ supportPermSubgroup D := by rfl

/-- Membership criterion for `rowPermsIn μ D` in `simp`-normal form. -/
@[simp] theorem mem_rowPermsIn {D : Finset (Cell μ)} {σ : Perm (Cell μ)} :
    σ ∈ rowPermsIn μ D ↔
      (∀ b : Cell μ, (σ b).1.1 = b.1.1) ∧ (∀ b : Cell μ, b ∉ D → σ b = b) := Iff.rfl

/-- Row-preserving permutations supported on all cells equal `RPP μ`. -/
theorem rowPermsIn_univ (μ : YoungDiagram) : rowPermsIn μ univ = RPP μ := by
  rw [rowPermsIn_def, supportPermSubgroup_univ, inf_top_eq]

/-- Row-preserving permutations supported on disjoint finsets commute. -/
theorem rowPermsIn_disjoint_commute {C Z : Finset (Cell μ)} (hCZ : Disjoint C Z)
    {σ τ : Perm (Cell μ)} (hσ : σ ∈ rowPermsIn μ C) (hτ : τ ∈ rowPermsIn μ Z) :
    Commute σ τ := supportPermSubgroup_disjoint_commute hCZ hσ.2 hτ.2

/-- Intersection of `rowPermsIn` subgroups on disjoint finsets is trivial. -/
theorem rowPermsIn_inf_eq_bot {C Z : Finset (Cell μ)} (hCZ : Disjoint C Z) :
    rowPermsIn μ C ⊓ rowPermsIn μ Z = ⊥ :=
  eq_bot_iff.mpr ((inf_le_inf inf_le_right inf_le_right).trans
    (supportPermSubgroup_inf_eq_bot hCZ).le)

private theorem coordPerms_union_eq_prodSupport (coord : Cell μ → ℕ)
    (H : Subgroup (Perm (Cell μ))) (hH : ∀ σ, σ ∈ H ↔ ∀ b, coord (σ b) = coord b)
    {k k' : ℕ} (hk : k ≠ k') {A B : Finset (Cell μ)}
    (hA : ∀ b ∈ A, coord b = k) (hB : ∀ b ∈ B, coord b = k') :
    H ⊓ supportPermSubgroup (A ∪ B) = prodSupportSubgroup A B := by
  have hAB : Disjoint A B := disjoint_left.mpr fun b h₁ h₂ ↦ hk ((hA b h₁).symm.trans (hB b h₂))
  ext σ
  rw [Subgroup.mem_inf, hH, mem_supportPermSubgroup, mem_prodSupportSubgroup_iff_mapsTo hAB]
  refine ⟨fun ⟨hc, hsupp⟩ ↦ ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, hsupp⟩,
    fun ⟨hmA, hmB, hout⟩ ↦ ⟨fun b ↦ ?_, hout⟩⟩
  · rcases mem_union.mp (supportPermSubgroup_apply_mem hsupp (mem_union_left B hb)) with h | h
    · exact h
    · exact absurd (((hc b).trans (hA b hb)).symm.trans (hB _ h)) hk
  · rcases mem_union.mp (supportPermSubgroup_apply_mem hsupp (mem_union_right A hb)) with h | h
    · exact absurd ((hA _ h).symm.trans ((hc b).trans (hB b hb))) hk
    · exact h
  · by_cases hbA : b ∈ A
    · rw [hA _ (hmA b hbA), hA b hbA]
    · by_cases hbB : b ∈ B
      · rw [hB _ (hmB b hbB), hB b hbB]
      · rw [hout b (by simp [hbA, hbB])]

/-- For subsets `A, B` of distinct rows, `rowPermsIn μ (A ∪ B) = prodSupportSubgroup A B`. -/
theorem rowPermsIn_union_eq_prodSupport {i i' : ℕ} (hi : i ≠ i')
    {A B : Finset (Cell μ)} (hA : A ⊆ rowBoxes μ i) (hB : B ⊆ rowBoxes μ i') :
    rowPermsIn μ (A ∪ B) = prodSupportSubgroup A B :=
  coordPerms_union_eq_prodSupport (fun b ↦ b.1.1) (RPP μ) (fun _ ↦ mem_RPP) hi
    (fun _ hb ↦ mem_rowBoxes.mp (hA hb)) (fun _ hb ↦ mem_rowBoxes.mp (hB hb))

/-- Disjoint-support splitting property of tableau stabilizers on `rowPermsIn`. -/
theorem stab_inf_prod_rowPermsIn_eq {ι : Type*} {C Z : Finset (Cell μ)} (hCZ : Disjoint C Z)
    (u : Tableau μ ι) :
    ∀ x ∈ rowPermsIn μ C, ∀ y ∈ rowPermsIn μ Z,
      x * y ∈ stabTableau u → x ∈ stabTableau u ∧ y ∈ stabTableau u := by
  intro x hx y hy hxy
  rw [mem_stabTableau] at hxy ⊢
  refine ⟨funext fun b ↦ ?_, funext fun b ↦ ?_⟩
  · change u (x b) = u b
    by_cases hbC : b ∈ C
    · have h1 : u (x (y b)) = u b := congrFun hxy b
      rwa [hy.2 b (disjoint_left.mp hCZ hbC)] at h1
    · rw [hx.2 b hbC]
  · change u (y b) = u b
    by_cases hbZ : b ∈ Z
    · have h1 : u (x (y b)) = u b := congrFun hxy b
      rwa [hx.2 (y b) (disjoint_right.mp hCZ (supportPermSubgroup_apply_mem hy.2 hbZ))] at h1
    · rw [hy.2 b hbZ]

/-- For subsets `A, B` of distinct columns, `CPP μ ⊓ supportPermSubgroup (A ∪ B)` equals
`prodSupportSubgroup A B`. -/
theorem cpp_inf_supportPermSubgroup_union_eq_prodSupport {j j' : ℕ} (hj : j ≠ j')
    {A B : Finset (Cell μ)} (hA : A ⊆ colBoxes μ j) (hB : B ⊆ colBoxes μ j') :
    CPP μ ⊓ supportPermSubgroup (A ∪ B) = prodSupportSubgroup A B :=
  coordPerms_union_eq_prodSupport (fun b ↦ b.1.2) (CPP μ) (fun _ ↦ mem_CPP) hj
    (fun _ hb ↦ mem_colBoxes.mp (hA hb)) (fun _ hb ↦ mem_colBoxes.mp (hB hb))

/-- For subsets `A, B` of distinct columns, `prodSupportSubgroup A B ≤ CPP μ`. -/
theorem prodSupportSubgroup_le_CPP {j j' : ℕ} (hj : j ≠ j')
    {A B : Finset (Cell μ)} (hA : A ⊆ colBoxes μ j) (hB : B ⊆ colBoxes μ j') :
    prodSupportSubgroup A B ≤ CPP μ := by
  rw [← cpp_inf_supportPermSubgroup_union_eq_prodSupport hj hA hB]; exact inf_le_left

end SupportSubgroups

/-! ### Standardness predicates, multisets, equivalences, sorting, and basis bijections -/

section MultisetsEquiv

variable {μ : YoungDiagram} {ι : Type*}

/-- The multiset of entries in row `i` of a tableau `t`. -/
def rowMultiset (t : Tableau μ ι) (i : ℕ) : Multiset ι := (rowBoxes μ i).val.map t

/-- Definitional equation for `rowMultiset`. -/
theorem rowMultiset_def (t : Tableau μ ι) (i : ℕ) :
    rowMultiset t i = (rowBoxes μ i).val.map t := by rfl

private theorem rowMultiset_eq_ofFn_fin (t : Tableau μ ι) (i : Fin (μ.colLen 0)) :
    rowMultiset t i.1 =
      (Sym.ofFn fun j : Fin (μ.rowLen i) ↦ t (rowCellEquiv μ ⟨i, j⟩) : Multiset ι) := by
  rw [rowMultiset_def, rowBoxes_eq_map, map_val, Multiset.map_map, Sym.coe_ofFn,
    List.ofFn_eq_map]; rfl

private theorem rowMultiset_eq_zero_of_ge (t : Tableau μ ι) {i : ℕ} (hi : μ.colLen 0 ≤ i) :
    rowMultiset t i = 0 := by
  have hempty : rowBoxes μ i = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
    have := cell_fst_lt b; rw [mem_rowBoxes] at hb; omega
  simp [rowMultiset_def, hempty]

/-- Row-preserving place permutations leave every row multiset unchanged. -/
theorem rowMultiset_placeAct_of_mem_RPP (t : Tableau μ ι) {σ : Perm (Cell μ)}
    (hσ : σ ∈ RPP μ) (i : ℕ) : rowMultiset (placeAct t σ) i = rowMultiset t i := by
  by_cases hi : i < μ.colLen 0
  · let i' : Fin (μ.colLen 0) := ⟨i, hi⟩
    rw [rowMultiset_eq_ofFn_fin (placeAct t σ) i', rowMultiset_eq_ofFn_fin t i']
    have hfn : (fun j : Fin (μ.rowLen i') ↦ placeAct t σ (rowCellEquiv μ ⟨i', j⟩)) =
        (fun j ↦ t (rowCellEquiv μ ⟨i', j⟩)) ∘ rppEquivPiPerm μ ⟨σ, hσ⟩ i' :=
      funext fun j ↦ by simp
    rw [hfn, Sym.ofFn_comp_perm]
  · rw [rowMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hi),
      rowMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hi)]

/-- The multiset of entries in column `j` of a tableau `t`. -/
def colMultiset (t : Tableau μ ι) (j : ℕ) : Multiset ι := (colBoxes μ j).val.map t

/-- Definitional equation for `colMultiset`. -/
theorem colMultiset_def (t : Tableau μ ι) (j : ℕ) :
    colMultiset t j = (colBoxes μ j).val.map t := by rfl

private theorem colMultiset_eq_ofFn_fin (t : Tableau μ ι) (j : Fin (μ.rowLen 0)) :
    colMultiset t j.1 =
      (Sym.ofFn fun i : Fin (μ.colLen j) ↦ t (colCellEquiv μ ⟨j, i⟩) : Multiset ι) := by
  rw [colMultiset_def, colBoxes_eq_map, map_val, Multiset.map_map, Sym.coe_ofFn,
    List.ofFn_eq_map]; rfl

private theorem colMultiset_eq_zero_of_ge (t : Tableau μ ι) {j : ℕ} (hj : μ.rowLen 0 ≤ j) :
    colMultiset t j = 0 := by
  have hempty : colBoxes μ j = ∅ := eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
    have := cell_snd_lt b; rw [mem_colBoxes] at hb; omega
  simp [colMultiset_def, hempty]

/-- Column-preserving place permutations leave every column multiset unchanged. -/
theorem colMultiset_placeAct_of_mem_CPP (t : Tableau μ ι) {σ : Perm (Cell μ)}
    (hσ : σ ∈ CPP μ) (j : ℕ) : colMultiset (placeAct t σ) j = colMultiset t j := by
  by_cases hj : j < μ.rowLen 0
  · let j' : Fin (μ.rowLen 0) := ⟨j, hj⟩
    rw [colMultiset_eq_ofFn_fin (placeAct t σ) j', colMultiset_eq_ofFn_fin t j']
    have hfn : (fun i : Fin (μ.colLen j') ↦ placeAct t σ (colCellEquiv μ ⟨j', i⟩)) =
        (fun i ↦ t (colCellEquiv μ ⟨j', i⟩)) ∘ cppEquivPiPerm μ ⟨σ, hσ⟩ j' :=
      funext fun i ↦ by simp
    rw [hfn, Sym.ofFn_comp_perm]
  · rw [colMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hj),
      colMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hj)]

/-- Two tableaux are row-equivalent when every row has the same multiset of entries. -/
def RowEquiv (t u : Tableau μ ι) : Prop := ∀ i : ℕ, rowMultiset t i = rowMultiset u i

/-- Definitional characterization of `RowEquiv`. -/
theorem rowEquiv_iff {t u : Tableau μ ι} :
    RowEquiv t u ↔ ∀ i : ℕ, rowMultiset t i = rowMultiset u i := Iff.rfl

/-- Reflexivity of `RowEquiv`. -/
theorem rowEquiv_refl (t : Tableau μ ι) : RowEquiv t t := fun _ ↦ rfl

/-- Symmetry of `RowEquiv`. -/
theorem rowEquiv_symm {t u : Tableau μ ι} (h : RowEquiv t u) : RowEquiv u t := fun i ↦ (h i).symm

/-- Transitivity of `RowEquiv`. -/
theorem rowEquiv_trans {t u v : Tableau μ ι} (h₁ : RowEquiv t u) (h₂ : RowEquiv u v) :
    RowEquiv t v := fun i ↦ (h₁ i).trans (h₂ i)

/-- Two tableaux are row-equivalent if and only if they lie in the same `RPP μ`-orbit. -/
theorem rowEquiv_iff_exists_RPP {t u : Tableau μ ι} :
    RowEquiv t u ↔ ∃ σ ∈ RPP μ, placeAct t σ = u := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, h⟩ i ↦ h ▸ (rowMultiset_placeAct_of_mem_RPP t hσ i).symm⟩
  have hex : ∀ i : Fin (μ.colLen 0), ∃ π : Perm (Fin (μ.rowLen i)),
      (fun j ↦ t (rowCellEquiv μ ⟨i, j⟩)) ∘ π = fun j ↦ u (rowCellEquiv μ ⟨i, j⟩) := fun i ↦ by
    rw [← Sym.ofFn_eq_ofFn_iff, ← Sym.coe_inj, ← rowMultiset_eq_ofFn_fin,
      ← rowMultiset_eq_ofFn_fin]
    exact h i.1
  choose f hf using hex
  refine ⟨((rppEquivPiPerm μ).symm f).1, ((rppEquivPiPerm μ).symm f).2, funext fun b ↦ ?_⟩
  obtain ⟨⟨i, j⟩, rfl⟩ := (rowCellEquiv μ).surjective b
  simpa [placeAct_apply] using congrFun (hf i) j

/-- Two tableaux are column-equivalent when every column has the same multiset of entries. -/
def ColEquiv (t u : Tableau μ ι) : Prop := ∀ j : ℕ, colMultiset t j = colMultiset u j

/-- Definitional characterization of `ColEquiv`. -/
theorem colEquiv_iff {t u : Tableau μ ι} :
    ColEquiv t u ↔ ∀ j : ℕ, colMultiset t j = colMultiset u j := Iff.rfl

/-- Reflexivity of `ColEquiv`. -/
theorem colEquiv_refl (t : Tableau μ ι) : ColEquiv t t := fun _ ↦ rfl

/-- Symmetry of `ColEquiv`. -/
theorem colEquiv_symm {t u : Tableau μ ι} (h : ColEquiv t u) : ColEquiv u t := fun j ↦ (h j).symm

/-- Transitivity of `ColEquiv`. -/
theorem colEquiv_trans {t u v : Tableau μ ι} (h₁ : ColEquiv t u) (h₂ : ColEquiv u v) :
    ColEquiv t v := fun j ↦ (h₁ j).trans (h₂ j)

/-- Two tableaux are column-equivalent if and only if they lie in the same `CPP μ`-orbit. -/
theorem colEquiv_iff_exists_CPP {t u : Tableau μ ι} :
    ColEquiv t u ↔ ∃ σ ∈ CPP μ, placeAct t σ = u := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, h⟩ j ↦ h ▸ (colMultiset_placeAct_of_mem_CPP t hσ j).symm⟩
  have hex : ∀ j : Fin (μ.rowLen 0), ∃ π : Perm (Fin (μ.colLen j)),
      (fun i ↦ t (colCellEquiv μ ⟨j, i⟩)) ∘ π = fun i ↦ u (colCellEquiv μ ⟨j, i⟩) := fun j ↦ by
    rw [← Sym.ofFn_eq_ofFn_iff, ← Sym.coe_inj, ← colMultiset_eq_ofFn_fin,
      ← colMultiset_eq_ofFn_fin]
    exact h j.1
  choose f hf using hex
  refine ⟨((cppEquivPiPerm μ).symm f).1, ((cppEquivPiPerm μ).symm f).2, funext fun b ↦ ?_⟩
  obtain ⟨⟨j, i⟩, rfl⟩ := (colCellEquiv μ).surjective b
  simpa [placeAct_apply] using congrFun (hf j) i

/-- A tableau has distinct entries in every column. -/
def HasDistinctCols (t : Tableau μ ι) : Prop :=
  ∀ b₁ b₂ : Cell μ, b₁.1.2 = b₂.1.2 → t b₁ = t b₂ → b₁ = b₂

/-- Definitional characterization of `HasDistinctCols`. -/
theorem hasDistinctCols_iff {t : Tableau μ ι} :
    HasDistinctCols t ↔ ∀ b₁ b₂ : Cell μ, b₁.1.2 = b₂.1.2 → t b₁ = t b₂ → b₁ = b₂ := Iff.rfl

end MultisetsEquiv

section OrderedPreds

variable {μ : YoungDiagram} {ι : Type*} [LinearOrder ι]

/-- A tableau is row semistandard if entries weakly increase along each row. -/
def IsRowSemistandard (t : Tableau μ ι) : Prop :=
  ∀ b₁ b₂ : Cell μ, b₁.1.1 = b₂.1.1 → b₁.1.2 ≤ b₂.1.2 → t b₁ ≤ t b₂

/-- Definitional characterization of `IsRowSemistandard`. -/
theorem isRowSemistandard_iff {t : Tableau μ ι} :
    IsRowSemistandard t ↔
      ∀ b₁ b₂ : Cell μ, b₁.1.1 = b₂.1.1 → b₁.1.2 ≤ b₂.1.2 → t b₁ ≤ t b₂ := Iff.rfl

/-- A tableau is column standard if entries strictly increase down each column. -/
def IsColStandard (t : Tableau μ ι) : Prop :=
  ∀ b₁ b₂ : Cell μ, b₁.1.2 = b₂.1.2 → b₁.1.1 < b₂.1.1 → t b₁ < t b₂

/-- Definitional characterization of `IsColStandard`. -/
theorem isColStandard_iff {t : Tableau μ ι} :
    IsColStandard t ↔
      ∀ b₁ b₂ : Cell μ, b₁.1.2 = b₂.1.2 → b₁.1.1 < b₂.1.1 → t b₁ < t b₂ := Iff.rfl

/-- A column standard tableau has distinct entries in every column. -/
theorem IsColStandard.hasDistinctCols {t : Tableau μ ι} (ht : IsColStandard t) :
    HasDistinctCols t := fun b₁ b₂ hcol heq ↦ Subtype.ext <| Prod.ext (by
  rcases lt_trichotomy b₁.1.1 b₂.1.1 with hlt | heqr | hgt
  · exact absurd heq (ne_of_lt (ht b₁ b₂ hcol hlt))
  · exact heqr
  · exact absurd heq.symm (ne_of_lt (ht b₂ b₁ hcol.symm hgt))) hcol

/-- A tableau is semistandard if it is both row semistandard and column standard. -/
def IsSemistandard (t : Tableau μ ι) : Prop := IsRowSemistandard t ∧ IsColStandard t

/-- Definitional characterization of `IsSemistandard`. -/
theorem isSemistandard_iff {t : Tableau μ ι} :
    IsSemistandard t ↔ IsRowSemistandard t ∧ IsColStandard t := Iff.rfl

end OrderedPreds

/-- The subtype of row semistandard tableaux of shape `μ` with entries in `ι`. -/
abbrev RSSYT (μ : YoungDiagram) (ι : Type*) [LinearOrder ι] : Type _ :=
  { t : Tableau μ ι // IsRowSemistandard t }

/-- The subtype of column standard tableaux of shape `μ` with entries in `ι`. -/
abbrev CSYT (μ : YoungDiagram) (ι : Type*) [LinearOrder ι] : Type _ :=
  { t : Tableau μ ι // IsColStandard t }

/-- The subtype of semistandard tableaux of shape `μ` with entries in `ι`. -/
abbrev SSYT (μ : YoungDiagram) (ι : Type*) [LinearOrder ι] : Type _ :=
  { t : Tableau μ ι // IsSemistandard t }

section OrderedTableaux

variable {μ : YoungDiagram} {ι : Type*} [LinearOrder ι]

private theorem eq_of_monotone_of_ofFn_eq {n : ℕ} {f g : Fin n → ι}
    (hf : Monotone f) (hg : Monotone g) (h : Sym.ofFn f = Sym.ofFn g) : f = g := by
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, ← Sym.coe_ofFn, ← Sym.coe_ofFn, h]
  have hpw : ∀ {u : Fin n → ι}, Monotone u → (List.ofFn u).Pairwise (· ≤ ·) := fun hu ↦
    List.pairwise_iff_getElem.mpr fun _ _ _ _ hab ↦ by
      simp only [List.getElem_ofFn]; exact hu (Nat.le_of_lt hab)
  funext i
  simpa using congrArg (fun l : List ι ↦ l[i.1]?) (hperm.eq_of_pairwise' (hpw hf) (hpw hg))

/-- Row-equivalent row semistandard tableaux are equal. -/
theorem eq_of_rowEquiv_of_isRowSemistandard {t u : Tableau μ ι}
    (ht : IsRowSemistandard t) (hu : IsRowSemistandard u) (h : RowEquiv t u) : t = u :=
  funext fun b ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := (rowCellEquiv μ).surjective b
    have hsym : Sym.ofFn (fun k : Fin (μ.rowLen i) ↦ t (rowCellEquiv μ ⟨i, k⟩)) =
        Sym.ofFn (fun k : Fin (μ.rowLen i) ↦ u (rowCellEquiv μ ⟨i, k⟩)) := by
      rw [← Sym.coe_inj, ← rowMultiset_eq_ofFn_fin, ← rowMultiset_eq_ofFn_fin]; exact h i.1
    exact congrFun (eq_of_monotone_of_ofFn_eq
      (fun k₁ k₂ hk ↦ ht (rowCellEquiv μ ⟨i, k₁⟩) (rowCellEquiv μ ⟨i, k₂⟩) rfl hk)
      (fun k₁ k₂ hk ↦ hu (rowCellEquiv μ ⟨i, k₁⟩) (rowCellEquiv μ ⟨i, k₂⟩) rfl hk) hsym) j

/-- Column-equivalent column standard tableaux are equal. -/
theorem eq_of_colEquiv_of_isColStandard {t u : Tableau μ ι}
    (ht : IsColStandard t) (hu : IsColStandard u) (h : ColEquiv t u) : t = u :=
  funext fun b ↦ by
    obtain ⟨⟨j, i⟩, rfl⟩ := (colCellEquiv μ).surjective b
    have hsym : Sym.ofFn (fun k : Fin (μ.colLen j) ↦ t (colCellEquiv μ ⟨j, k⟩)) =
        Sym.ofFn (fun k : Fin (μ.colLen j) ↦ u (colCellEquiv μ ⟨j, k⟩)) := by
      rw [← Sym.coe_inj, ← colMultiset_eq_ofFn_fin, ← colMultiset_eq_ofFn_fin]; exact h j.1
    have toMono : ∀ {v : Tableau μ ι}, IsColStandard v →
        Monotone fun k : Fin (μ.colLen j) ↦ v (colCellEquiv μ ⟨j, k⟩) := fun hv k₁ k₂ hk ↦
      (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ le_rfl)
        (fun hlt ↦ le_of_lt (hv (colCellEquiv μ ⟨j, k₁⟩) (colCellEquiv μ ⟨j, k₂⟩) rfl hlt))
    exact congrFun (eq_of_monotone_of_ofFn_eq (toMono ht) (toMono hu) hsym) i

private def symToMono {n : ℕ} (s : Sym ι n) : Fin n → ι :=
  fun j ↦ ((s : Multiset ι).sort (· ≤ ·)).get
    (j.cast ((Multiset.length_sort (· ≤ ·)).trans s.2).symm)

private theorem symToMono_mono {n : ℕ} (s : Sym ι n) : Monotone (symToMono s) := fun _ _ hj ↦
  (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
    (List.pairwise_iff_get.mp (Multiset.pairwise_sort (s : Multiset ι) (· ≤ ·))) _ _ hlt

private theorem ofFn_symToMono {n : ℕ} (s : Sym ι n) : Sym.ofFn (symToMono s) = s := by
  apply Sym.coe_injective; rw [Sym.coe_ofFn]
  have hlist : List.ofFn (symToMono s) = (s : Multiset ι).sort (· ≤ ·) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp [symToMono]; rfl
  rw [hlist, Multiset.sort_eq]

/-- Canonical bijection between `RSSYT μ ι` and tuples of unordered row multisets. -/
noncomputable def rssytEquivPiSym :
    RSSYT μ ι ≃ ((i : Fin (μ.colLen 0)) → Sym ι (μ.rowLen i)) where
  toFun t i := Sym.ofFn fun j : Fin (μ.rowLen i) ↦ t.1 (rowCellEquiv μ ⟨i, j⟩)
  invFun f :=
    ⟨fun b ↦ (fun p : Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i) ↦ symToMono (f p.1) p.2)
      ((rowCellEquiv μ).symm b), fun b₁ b₂ hrow hle ↦ by
      obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (rowCellEquiv μ).surjective b₁
      obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (rowCellEquiv μ).surjective b₂
      obtain rfl : i₁ = i₂ := Fin.ext hrow
      dsimp only; rw [symm_apply_apply, symm_apply_apply]; exact symToMono_mono (f i₁) hle⟩
  left_inv t := Subtype.ext <| funext fun b ↦ by
    obtain ⟨⟨i, j⟩, rfl⟩ := (rowCellEquiv μ).surjective b
    dsimp only; rw [symm_apply_apply]
    exact congrFun (eq_of_monotone_of_ofFn_eq
      (symToMono_mono (Sym.ofFn fun k : Fin (μ.rowLen i) ↦ t.1 (rowCellEquiv μ ⟨i, k⟩)))
      (fun k₁ k₂ hk ↦ t.2 (rowCellEquiv μ ⟨i, k₁⟩) (rowCellEquiv μ ⟨i, k₂⟩) rfl hk)
      (ofFn_symToMono _)) j
  right_inv f := funext fun i ↦ by
    have hfn : (fun j : Fin (μ.rowLen i) ↦
        (fun p : Σ i : Fin (μ.colLen 0), Fin (μ.rowLen i) ↦ symToMono (f p.1) p.2)
          ((rowCellEquiv μ).symm (rowCellEquiv μ ⟨i, j⟩))) = symToMono (f i) :=
      funext fun j ↦ by rw [symm_apply_apply]
    change Sym.ofFn _ = f i; rw [hfn]; exact ofFn_symToMono (f i)

/-- Forward evaluation formula for `rssytEquivPiSym`. -/
@[simp] theorem rssytEquivPiSym_apply (t : RSSYT μ ι) (i : Fin (μ.colLen 0)) :
    rssytEquivPiSym t i = Sym.ofFn fun j : Fin (μ.rowLen i) ↦ t.1 (rowCellEquiv μ ⟨i, j⟩) := by
  rfl

/-- The row multisets of `rssytEquivPiSym.symm f` recover `f`. -/
@[simp] theorem rowMultiset_rssytEquivPiSym_symm
    (f : (i : Fin (μ.colLen 0)) → Sym ι (μ.rowLen i)) (i : Fin (μ.colLen 0)) :
    rowMultiset (rssytEquivPiSym.symm f).1 i.1 = (f i : Multiset ι) := by
  rw [rowMultiset_eq_ofFn_fin]
  exact congrArg (fun s : Sym ι (μ.rowLen i) ↦ (s : Multiset ι))
    (congrFun (rssytEquivPiSym.apply_symm_apply f) i)

/-- The unique row semistandard tableau row-equivalent to `t`. -/
noncomputable def rowSort (t : Tableau μ ι) : RSSYT μ ι :=
  rssytEquivPiSym.symm fun i ↦ Sym.ofFn fun j : Fin (μ.rowLen i) ↦ t (rowCellEquiv μ ⟨i, j⟩)

/-- Sorting rows produces a row-equivalent tableau. -/
theorem rowEquiv_rowSort (t : Tableau μ ι) : RowEquiv t (rowSort t).1 := fun i ↦ by
  by_cases hi : i < μ.colLen 0
  · let i' : Fin (μ.colLen 0) := ⟨i, hi⟩
    rw [rowSort, rowMultiset_rssytEquivPiSym_symm _ i', rowMultiset_eq_ofFn_fin t i']
  · rw [rowMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hi),
      rowMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hi)]

/-- Row-sorting a row semistandard tableau leaves it unchanged. -/
theorem rowSort_eq_of_isRowSemistandard {t : Tableau μ ι} (ht : IsRowSemistandard t) :
    (rowSort t).1 = t :=
  eq_of_rowEquiv_of_isRowSemistandard (rowSort t).2 ht (rowEquiv_symm (rowEquiv_rowSort t))

/-- Row-sorting is invariant under row-preserving place permutations. -/
theorem rowSort_placeAct_of_mem_RPP (t : Tableau μ ι) {σ : Perm (Cell μ)} (hσ : σ ∈ RPP μ) :
    rowSort (placeAct t σ) = rowSort t := Subtype.ext <|
  eq_of_rowEquiv_of_isRowSemistandard (rowSort _).2 (rowSort _).2
    (rowEquiv_trans (rowEquiv_symm (rowEquiv_rowSort _))
      (rowEquiv_trans (fun i ↦ rowMultiset_placeAct_of_mem_RPP t hσ i) (rowEquiv_rowSort t)))

/-- Canonical bijection between column standard tableaux and tuples of fixed-size subsets. -/
noncomputable def csytEquivPiPowersetCard :
    CSYT μ ι ≃ ((j : Fin (μ.rowLen 0)) → Set.powersetCard ι (μ.colLen j)) where
  toFun t j := Set.powersetCard.ofFinEmbEquiv
    (OrderEmbedding.ofStrictMono (fun i : Fin (μ.colLen j) ↦ t.1 (colCellEquiv μ ⟨j, i⟩))
      fun i₁ i₂ h ↦ t.2 (colCellEquiv μ ⟨j, i₁⟩) (colCellEquiv μ ⟨j, i₂⟩) rfl h)
  invFun f :=
    ⟨fun b ↦ (fun p : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j) ↦
      Set.powersetCard.ofFinEmbEquiv.symm (f p.1) p.2) ((colCellEquiv μ).symm b),
      fun b₁ b₂ hcol hlt ↦ by
        obtain ⟨⟨j₁, i₁⟩, rfl⟩ := (colCellEquiv μ).surjective b₁
        obtain ⟨⟨j₂, i₂⟩, rfl⟩ := (colCellEquiv μ).surjective b₂
        obtain rfl : j₁ = j₂ := Fin.ext hcol
        dsimp only; rw [symm_apply_apply, symm_apply_apply]
        exact (Set.powersetCard.ofFinEmbEquiv.symm (f j₁)).strictMono hlt⟩
  left_inv t := Subtype.ext <| funext fun b ↦ by
    obtain ⟨⟨j, i⟩, rfl⟩ := (colCellEquiv μ).surjective b
    dsimp only; rw [symm_apply_apply, symm_apply_apply]; rfl
  right_inv f := funext fun j ↦ by
    have hemb : OrderEmbedding.ofStrictMono
        (fun i : Fin (μ.colLen j) ↦ (fun p : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j) ↦
          Set.powersetCard.ofFinEmbEquiv.symm (f p.1) p.2)
            ((colCellEquiv μ).symm (colCellEquiv μ ⟨j, i⟩)))
        (fun i₁ i₂ h ↦ by
          dsimp only; rw [symm_apply_apply, symm_apply_apply]
          exact (Set.powersetCard.ofFinEmbEquiv.symm (f j)).strictMono h) =
        Set.powersetCard.ofFinEmbEquiv.symm (f j) := by
      ext i
      change (fun p : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j) ↦
        Set.powersetCard.ofFinEmbEquiv.symm (f p.1) p.2)
          ((colCellEquiv μ).symm (colCellEquiv μ ⟨j, i⟩)) = _
      rw [symm_apply_apply]
    change Set.powersetCard.ofFinEmbEquiv _ = f j
    rw [hemb]; exact Set.powersetCard.ofFinEmbEquiv.apply_symm_apply (f j)

/-- Underlying finset of each column under `csytEquivPiPowersetCard`. -/
@[simp] theorem csytEquivPiPowersetCard_apply_val (t : CSYT μ ι) (j : Fin (μ.rowLen 0)) :
    ((csytEquivPiPowersetCard t j) : Finset ι) =
      univ.image fun i : Fin (μ.colLen j) ↦ t.1 (colCellEquiv μ ⟨j, i⟩) := by
  ext x
  simp [csytEquivPiPowersetCard, Set.powersetCard.mem_coe_iff,
    Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range, OrderEmbedding.ofStrictMono]

/-- Evaluation of `csytEquivPiPowersetCard.symm` on a column-indexed cell. -/
@[simp] theorem csytEquivPiPowersetCard_symm_apply
    (f : (j : Fin (μ.rowLen 0)) → Set.powersetCard ι (μ.colLen j))
    (j : Fin (μ.rowLen 0)) (i : Fin (μ.colLen j)) :
    (csytEquivPiPowersetCard.symm f).1 (colCellEquiv μ ⟨j, i⟩) =
      Set.powersetCard.ofFinEmbEquiv.symm (f j) i := by
  change (fun p : Σ j : Fin (μ.rowLen 0), Fin (μ.colLen j) ↦
    Set.powersetCard.ofFinEmbEquiv.symm (f p.1) p.2)
    ((colCellEquiv μ).symm (colCellEquiv μ ⟨j, i⟩)) = _
  rw [symm_apply_apply]

/-- The unique column standard tableau column-equivalent to a tableau with distinct columns. -/
noncomputable def colSort (t : Tableau μ ι) (h : HasDistinctCols t) : CSYT μ ι :=
  csytEquivPiPowersetCard.symm fun j ↦
    ⟨univ.image fun i : Fin (μ.colLen j) ↦ t (colCellEquiv μ ⟨j, i⟩), by
      rw [Set.powersetCard.mem_iff, card_image_of_injective, card_univ, Fintype.card_fin]
      exact fun i₁ i₂ heq ↦ Fin.ext (Prod.mk.inj (Subtype.ext_iff.mp
        (h (colCellEquiv μ ⟨j, i₁⟩) (colCellEquiv μ ⟨j, i₂⟩) rfl heq))).1⟩

/-- Column-sorting produces a column-equivalent tableau. -/
theorem colEquiv_colSort (t : Tableau μ ι) (h : HasDistinctCols t) :
    ColEquiv t (colSort t h).1 := fun j ↦ by
  by_cases hj : j < μ.rowLen 0
  · let j' : Fin (μ.rowLen 0) := ⟨j, hj⟩
    rw [colMultiset_eq_ofFn_fin t j', colMultiset_eq_ofFn_fin (colSort t h).1 j']
    have hinj : ∀ {v : Tableau μ ι}, HasDistinctCols v →
        Function.Injective fun i : Fin (μ.colLen j') ↦ v (colCellEquiv μ ⟨j', i⟩) :=
      fun hv i₁ i₂ heq ↦ Fin.ext (Prod.mk.inj (Subtype.ext_iff.mp
        (hv (colCellEquiv μ ⟨j', i₁⟩) (colCellEquiv μ ⟨j', i₂⟩) rfl heq))).1
    have hnd : ∀ {v : Tableau μ ι}, HasDistinctCols v →
        (Sym.ofFn fun i : Fin (μ.colLen j') ↦ v (colCellEquiv μ ⟨j', i⟩) : Multiset ι).Nodup :=
      fun hv ↦ by rw [Sym.coe_ofFn, Multiset.coe_nodup, List.nodup_ofFn]; exact hinj hv
    rw [Multiset.Nodup.ext (hnd h) (hnd (colSort t h).2.hasDistinctCols)]; intro x
    simp only [Sym.mem_coe, Sym.mem_ofFn, colSort, csytEquivPiPowersetCard_symm_apply]
    have := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (⟨univ.image fun i : Fin (μ.colLen j') ↦ t (colCellEquiv μ ⟨j', i⟩), by
        rw [Set.powersetCard.mem_iff, card_image_of_injective _ (hinj h),
          card_univ, Fintype.card_fin]⟩ : Set.powersetCard ι (μ.colLen j')) x
    simpa [Set.mem_range, Set.powersetCard.mem_coe_iff] using this.symm
  · rw [colMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hj),
      colMultiset_eq_zero_of_ge _ (Nat.le_of_not_lt hj)]

/-- The unique column-preserving place permutation sorting the columns of `t`. -/
noncomputable def colSortPerm (t : Tableau μ ι) (h : HasDistinctCols t) : CPP μ :=
  let hex := colEquiv_iff_exists_CPP.mp (colEquiv_colSort t h)
  ⟨hex.choose, hex.choose_spec.1⟩

/-- Applying `colSortPerm t h` to `t` yields `colSort t h`. -/
theorem colSort_eq_placeAct_colSortPerm (t : Tableau μ ι) (h : HasDistinctCols t) :
    (colSort t h).1 = placeAct t (colSortPerm t h).1 :=
  (colEquiv_iff_exists_CPP.mp (colEquiv_colSort t h)).choose_spec.2.symm

/-- Uniqueness of the column-sorting permutation in `CPP μ`. -/
theorem colSortPerm_unique (t : Tableau μ ι) (h : HasDistinctCols t)
    {σ : Perm (Cell μ)} (hσ : σ ∈ CPP μ) (hstd : IsColStandard (placeAct t σ)) :
    σ = (colSortPerm t h).1 := by
  have heq : placeAct t σ = placeAct t (colSortPerm t h).1 := by
    rw [← colSort_eq_placeAct_colSortPerm t h]
    exact eq_of_colEquiv_of_isColStandard hstd (colSort t h).2
      (colEquiv_trans (fun j ↦ colMultiset_placeAct_of_mem_CPP t hσ j) (colEquiv_colSort t h))
  exact Equiv.ext fun b ↦ h _ _ ((hσ b).trans ((colSortPerm t h).2 b).symm) (congrFun heq b)

/-! ### Column ordering and row ordering -/

private def MultisetFamLt (f g : ℕ → Multiset ι) : Prop :=
  ∃ (m : ι) (k : ℕ),
    (∀ m' : ι, m < m' → ∀ k' : ℕ, (f k').count m' = (g k').count m') ∧
    (∀ k' : ℕ, k' < k → (f k').count m = (g k').count m) ∧
    (f k).count m < (g k).count m

private theorem multisetFamLt_irrefl (f : ℕ → Multiset ι) : ¬ MultisetFamLt f f :=
  fun ⟨_, _, _, _, hlt⟩ ↦ lt_irrefl _ hlt

private theorem multisetFamLt_trans {f g h : ℕ → Multiset ι}
    (hfg : MultisetFamLt f g) (hgh : MultisetFamLt g h) : MultisetFamLt f h := by
  rcases hfg with ⟨m₁, k₁, hgt₁, hlt₁, hc₁⟩; rcases hgh with ⟨m₂, k₂, hgt₂, hlt₂, hc₂⟩
  rcases lt_trichotomy m₁ m₂ with hm | rfl | hm
  · exact ⟨m₂, k₂, fun m' hm' k' ↦ (hgt₁ m' (lt_trans hm hm') k').trans (hgt₂ m' hm' k'),
      fun k' hk' ↦ (hgt₁ m₂ hm k').trans (hlt₂ k' hk'), (hgt₁ m₂ hm k₂).symm ▸ hc₂⟩
  · rcases lt_trichotomy k₁ k₂ with hk | rfl | hk
    · exact ⟨m₁, k₁, fun m' hm' k' ↦ (hgt₁ m' hm' k').trans (hgt₂ m' hm' k'),
        fun k' hk' ↦ (hlt₁ k' hk').trans (hlt₂ k' (lt_trans hk' hk)), (hlt₂ k₁ hk) ▸ hc₁⟩
    · exact ⟨m₁, k₁, fun m' hm' k' ↦ (hgt₁ m' hm' k').trans (hgt₂ m' hm' k'),
        fun k' hk' ↦ (hlt₁ k' hk').trans (hlt₂ k' hk'), lt_trans hc₁ hc₂⟩
    · exact ⟨m₁, k₂, fun m' hm' k' ↦ (hgt₁ m' hm' k').trans (hgt₂ m' hm' k'),
        fun k' hk' ↦ (hlt₁ k' (lt_trans hk' hk)).trans (hlt₂ k' hk'), (hlt₁ k₂ hk).symm ▸ hc₂⟩
  · exact ⟨m₁, k₁, fun m' hm' k' ↦ (hgt₁ m' hm' k').trans (hgt₂ m' (lt_trans hm hm') k'),
      fun k' hk' ↦ (hlt₁ k' hk').trans (hgt₂ m₁ hm k'), (hgt₂ m₁ hm k₁) ▸ hc₁⟩

private theorem multisetFamLt_trichotomy {f g : ℕ → Multiset ι} {N : ℕ}
    (hf : ∀ k ≥ N, f k = 0) (hg : ∀ k ≥ N, g k = 0) :
    MultisetFamLt f g ∨ (∀ k, f k = g k) ∨ MultisetFamLt g f := by
  by_cases heq : ∀ k, f k = g k
  · exact Or.inr (Or.inl heq)
  · let diffEntries : Finset ι :=
      ((range N).biUnion fun k ↦ (f k).toFinset ∪ (g k).toFinset).filter
        fun a ↦ ∃ k < N, (f k).count a ≠ (g k).count a
    have mem_diff : ∀ {a k}, k < N → (f k).count a ≠ (g k).count a → a ∈ diffEntries :=
      fun {a k} hk ha ↦ mem_filter.mpr ⟨mem_biUnion.mpr ⟨k, mem_range.mpr hk, by
        by_contra hnot; simp only [mem_union, Multiset.mem_toFinset, not_or] at hnot
        exact ha (by rw [Multiset.count_eq_zero_of_notMem hnot.1,
          Multiset.count_eq_zero_of_notMem hnot.2])⟩, k, hk, ha⟩
    have hne : diffEntries.Nonempty := by
      push Not at heq; obtain ⟨k, hk⟩ := heq
      have hkN : k < N := not_le.mp fun hge ↦ hk ((hf k hge).trans (hg k hge).symm)
      have hex : ∃ a : ι, (f k).count a ≠ (g k).count a := by
        by_contra hall; push Not at hall; exact hk (Multiset.ext.mpr hall)
      obtain ⟨a, ha⟩ := hex; exact ⟨a, mem_diff hkN ha⟩
    let m : ι := diffEntries.max' hne
    have hex_k : ∃ k : ℕ, (f k).count m ≠ (g k).count m := by
      obtain ⟨k, -, hk⟩ := (mem_filter.mp (max'_mem diffEntries hne)).2; exact ⟨k, hk⟩
    classical
    let k : ℕ := Nat.find hex_k
    have hgt : ∀ m' : ι, m < m' → ∀ k' : ℕ, (f k').count m' = (g k').count m' :=
      fun m' hm' k' ↦ by
        by_contra hne'
        have hk'N : k' < N := not_le.mp fun hge ↦ hne' (by rw [hf k' hge, hg k' hge])
        exact not_le_of_gt hm' (le_max' diffEntries m' (mem_diff hk'N hne'))
    have hlt : ∀ k' : ℕ, k' < k → (f k').count m = (g k').count m :=
      fun k' hk' ↦ by by_contra hne'; exact Nat.find_min hex_k hk' hne'
    rcases lt_or_gt_of_ne (Nat.find_spec hex_k) with hltc | hgtc
    · exact Or.inl ⟨m, k, hgt, hlt, hltc⟩
    · exact Or.inr (Or.inr ⟨m, k, fun m' hm' k' ↦ (hgt m' hm' k').symm,
        fun k' hk' ↦ (hlt k' hk').symm, hgtc⟩)

private theorem multisetFamLt_iff_max_min {f g : ℕ → Multiset ι} :
    MultisetFamLt f g ↔ ∃ (m : ι) (k : ℕ),
      IsGreatest { a : ι | ∃ k', (f k').count a ≠ (g k').count a } m ∧
      IsLeast { k' : ℕ | (f k').count m ≠ (g k').count m } k ∧
      m ∈ g k - f k := by
  refine ⟨fun ⟨m, k, hgt, hlt, hc⟩ ↦
      ⟨m, k, ⟨⟨k, ne_of_lt hc⟩, fun a ⟨k', hk'⟩ ↦ not_lt.mp fun h ↦ hk' (hgt a h k')⟩,
        ⟨ne_of_lt hc, fun k' hk' ↦ not_lt.mp fun h ↦ hk' (hlt k' h)⟩,
        by rw [← Multiset.count_pos, Multiset.count_sub]; omega⟩,
    fun ⟨m, k, ⟨_, hmax⟩, ⟨_, hmin⟩, hmem⟩ ↦
      ⟨m, k, fun m' hm' k' ↦ not_ne_iff.mp fun h ↦ not_le_of_gt hm' (hmax ⟨k', h⟩),
        fun k' hk' ↦ not_ne_iff.mp fun h ↦ not_le_of_gt hk' (hmin h),
        by rw [← Multiset.count_pos, Multiset.count_sub] at hmem; omega⟩⟩

private theorem count_slice_eq {α : Type*} [Fintype α] (coord : α → ℕ) (f : α → ι)
    (k : ℕ) (a : ι) :
    ((univ.filter fun x ↦ coord x = k).val.map f).count a =
      ((univ.filter fun x ↦ coord x = k).filter fun x ↦ f x = a).card := by
  rw [Multiset.count_map]
  change (Multiset.filter (fun x ↦ a = f x) (univ.filter fun x ↦ coord x = k).val).card = _
  congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm

private theorem multisetFamLt_perm_of_monotone {α : Type*} [Fintype α]
    (coord₁ coord₂ : α → ℕ) (t : α → ι) (τ : Perm α)
    (ht : ∀ a₁ a₂, coord₁ a₁ = coord₁ a₂ → coord₂ a₁ ≤ coord₂ a₂ → t a₁ ≤ t a₂)
    (hτ : ∀ a, coord₁ (τ a) = coord₁ a) (hne : (fun a ↦ t (τ a)) ≠ t) :
    MultisetFamLt
      (fun k ↦ (univ.filter fun a ↦ coord₂ a = k).val.map t)
      (fun k ↦ (univ.filter fun a ↦ coord₂ a = k).val.map fun a ↦ t (τ a)) := by
  classical
  let u : α → ι := fun a ↦ t (τ a)
  let S : Finset α := univ.filter fun a ↦ u a ≠ t a
  have hS : S.Nonempty := by
    by_contra hemp; apply hne; funext a; by_contra ha
    exact (not_nonempty_iff_eq_empty.mp hemp ▸
      mem_filter.mpr ⟨mem_univ a, ha⟩ : a ∈ (∅ : Finset α)) |> notMem_empty a
  let M : Finset ι := S.image t ∪ S.image u
  have hM : M.Nonempty := Nonempty.inl (hS.image t)
  set m : ι := M.max' hM with hm_def
  have hgt : ∀ m' : ι, m < m' → ∀ k' : ℕ,
      ((univ.filter fun a ↦ coord₂ a = k').val.map t).count m' =
      ((univ.filter fun a ↦ coord₂ a = k').val.map u).count m' := fun m' hm' k' ↦ by
    rw [count_slice_eq, count_slice_eq]; congr 1; ext a
    simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]; intro _
    by_cases haS : a ∈ S
    · have hta : t a ≤ m := le_max' M _ (mem_union_left _ (mem_image_of_mem t haS))
      have hua : u a ≤ m := le_max' M _ (mem_union_right _ (mem_image_of_mem u haS))
      exact ⟨fun h ↦ absurd (h ▸ hta) (not_le_of_gt hm'),
        fun h ↦ absurd (h ▸ hua) (not_le_of_gt hm')⟩
    · simp only [S, mem_filter, mem_univ, true_and, not_not] at haS; rw [haS]
  let slice₁ (i : ℕ) : Finset α := univ.filter fun a ↦ coord₁ a = i
  let Ui (i : ℕ) : Finset α := (slice₁ i).filter fun a ↦ u a = m ∧ t a ≠ m
  let Ti (i : ℕ) : Finset α := (slice₁ i).filter fun a ↦ t a = m ∧ u a ≠ m
  have hcard_eq : ∀ i : ℕ, (Ui i).card = (Ti i).card := fun i ↦ by
    have hbij : ((slice₁ i).filter fun a ↦ u a = m).card =
        ((slice₁ i).filter fun a ↦ t a = m).card :=
      card_bij (fun a _ ↦ τ a)
        (fun a ha ↦ by
          simp only [slice₁, mem_filter, mem_univ, true_and] at ha ⊢
          exact ⟨(hτ a).trans ha.1, ha.2⟩)
        (fun _ _ _ _ h ↦ τ.injective h)
        (fun b hb ↦ ⟨τ⁻¹ b, by
          simp only [slice₁, mem_filter, mem_univ, true_and] at hb ⊢
          have h1 : coord₁ (τ⁻¹ b) = coord₁ b := by have := hτ (τ⁻¹ b); simpa using this.symm
          exact ⟨h1.trans hb.1, by simp [u, hb.2]⟩, by simp⟩)
    have h1 : ((slice₁ i).filter fun a ↦ u a = m).card =
        ((slice₁ i).filter fun a ↦ u a = m ∧ t a = m).card + (Ui i).card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun a h₁ h₂ ↦
        (mem_filter.mp h₂).2.2 (mem_filter.mp h₁).2.2)]
      congr 1; ext a; simp only [Ui, mem_union, mem_filter]; tauto
    have h2 : ((slice₁ i).filter fun a ↦ t a = m).card =
        ((slice₁ i).filter fun a ↦ t a = m ∧ u a = m).card + (Ti i).card := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun a h₁ h₂ ↦
        (mem_filter.mp h₂).2.2 (mem_filter.mp h₁).2.2)]
      congr 1; ext a; simp only [Ti, mem_union, mem_filter]; tauto
    have hcomm : ((slice₁ i).filter fun a ↦ t a = m ∧ u a = m) =
        ((slice₁ i).filter fun a ↦ u a = m ∧ t a = m) := by ext a; simp only [mem_filter]; tauto
    rw [hcomm] at h2; omega
  have hlt_coord : ∀ i, ∀ a₁ ∈ Ui i, ∀ a₂ ∈ Ti i, coord₂ a₁ < coord₂ a₂ :=
    fun i a₁ ha₁ a₂ ha₂ ↦ by
      simp only [Ui, Ti, slice₁, mem_filter, mem_univ, true_and] at ha₁ ha₂
      have ha₁S : a₁ ∈ S :=
        mem_filter.mpr ⟨mem_univ a₁, fun h ↦ ha₁.2.2 (h.symm.trans ha₁.2.1)⟩
      have hta₁ : t a₁ < t a₂ := ha₂.2.1.symm ▸ lt_of_le_of_ne
        (le_max' M _ (mem_union_left _ (mem_image_of_mem t ha₁S))) ha₁.2.2
      exact not_le.mp fun hge ↦ not_le_of_gt hta₁ (ht a₂ a₁ (ha₂.1.trans ha₁.1.symm) hge)
  let U : Finset α := univ.filter fun a ↦ u a = m ∧ t a ≠ m
  have hU : U.Nonempty := by
    rcases mem_union.mp (hm_def ▸ max'_mem M hM : m ∈ S.image t ∪ S.image u) with hmt | hmu
    · obtain ⟨a₀, ha₀S, ha₀t⟩ := mem_image.mp hmt
      have ha₀Ti : a₀ ∈ Ti (coord₁ a₀) := by
        simp [Ti, slice₁, ha₀t, show u a₀ ≠ m by rw [← ha₀t]; exact (mem_filter.mp ha₀S).2]
      obtain ⟨a₁, ha₁⟩ := card_pos.mp (hcard_eq _ ▸ card_pos.mpr ⟨a₀, ha₀Ti⟩)
      exact ⟨a₁, mem_filter.mpr ⟨mem_univ a₁, (mem_filter.mp ha₁).2⟩⟩
    · obtain ⟨a₀, ha₀S, ha₀u⟩ := mem_image.mp hmu
      exact ⟨a₀, mem_filter.mpr
        ⟨mem_univ a₀, ha₀u, by rw [← ha₀u]; exact Ne.symm (mem_filter.mp ha₀S).2⟩⟩
  let k : ℕ := (U.image coord₂).min' (hU.image coord₂)
  have hT_gt : ∀ a : α, t a = m → u a ≠ m → k < coord₂ a := fun a hta hua ↦ by
    have haTi : a ∈ Ti (coord₁ a) := by simp [Ti, slice₁, hta, hua]
    obtain ⟨a₁, ha₁⟩ := card_pos.mp (hcard_eq _ ▸ card_pos.mpr ⟨a, haTi⟩)
    have ha₁U : a₁ ∈ U := mem_filter.mpr ⟨mem_univ a₁, (mem_filter.mp ha₁).2⟩
    exact lt_of_le_of_lt (min'_le _ _ (mem_image_of_mem coord₂ ha₁U)) (hlt_coord _ a₁ ha₁ a haTi)
  have hlt : ∀ k' : ℕ, k' < k →
      ((univ.filter fun a ↦ coord₂ a = k').val.map t).count m =
      ((univ.filter fun a ↦ coord₂ a = k').val.map u).count m := fun k' hk' ↦ by
    rw [count_slice_eq, count_slice_eq]; congr 1; ext a
    simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]; intro hc
    exact ⟨fun hta ↦ by by_contra hua; have := hT_gt a hta hua; omega,
      fun hua ↦ by
        by_contra hta
        have := min'_le (U.image coord₂) (coord₂ a)
          (mem_image_of_mem coord₂ (mem_filter.mpr ⟨mem_univ a, hua, hta⟩))
        omega⟩
  have hstrict :
      ((univ.filter fun a ↦ coord₂ a = k).val.map t).count m <
      ((univ.filter fun a ↦ coord₂ a = k).val.map u).count m := by
    rw [count_slice_eq, count_slice_eq]; apply card_lt_card
    refine ssubset_iff_of_subset (fun a ha ↦ ?_) |>.mpr ?_
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ⟨ha.1, by by_contra hua; have := hT_gt a ha.2 hua; omega⟩
    · obtain ⟨a0, ha0U, ha0k⟩ := mem_image.mp (min'_mem _ (hU.image coord₂))
      have ha0 := (mem_filter.mp ha0U).2
      exact ⟨a0, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ a0, ha0k⟩, ha0.1⟩,
        fun h ↦ ha0.2 (mem_filter.mp h).2⟩
  exact ⟨m, k, hgt, hlt, hstrict⟩

/-- Strict column ordering on tableaux of shape `μ`. -/
def ColLt (u t : Tableau μ ι) : Prop := MultisetFamLt (colMultiset u) (colMultiset t)

/-- Definitional characterization of `ColLt`. -/
theorem colLt_iff {u t : Tableau μ ι} :
    ColLt u t ↔ ∃ (m : ι) (j : ℕ),
      (∀ m' : ι, m < m' → ∀ j' : ℕ, (colMultiset u j').count m' = (colMultiset t j').count m') ∧
      (∀ j' : ℕ, j' < j → (colMultiset u j').count m = (colMultiset t j').count m) ∧
      (colMultiset u j).count m < (colMultiset t j).count m := Iff.rfl

/-- Maximal-entry, minimal-column characterization of `ColLt`. -/
theorem colLt_iff_max_min {u t : Tableau μ ι} :
    ColLt u t ↔ ∃ (m : ι) (j : ℕ),
      IsGreatest { a : ι | ∃ j', (colMultiset u j').count a ≠ (colMultiset t j').count a } m ∧
      IsLeast { j' : ℕ | (colMultiset u j').count m ≠ (colMultiset t j').count m } j ∧
      m ∈ colMultiset t j - colMultiset u j := multisetFamLt_iff_max_min

/-- Weak column ordering on tableaux of shape `μ`. -/
def ColLe (u t : Tableau μ ι) : Prop := ColLt u t ∨ ColEquiv u t

/-- Definitional characterization of `ColLe`. -/
theorem colLe_iff {u t : Tableau μ ι} : ColLe u t ↔ ColLt u t ∨ ColEquiv u t := Iff.rfl

/-- Irreflexivity of `ColLt`. -/
theorem colLt_irrefl (t : Tableau μ ι) : ¬ ColLt t t := multisetFamLt_irrefl (colMultiset t)

/-- Transitivity of `ColLt`. -/
theorem colLt_trans {t u v : Tableau μ ι} (h₁ : ColLt t u) (h₂ : ColLt u v) : ColLt t v :=
  multisetFamLt_trans h₁ h₂

/-- Asymmetry of `ColLt`. -/
theorem colLt_asymm {t u : Tableau μ ι} (h : ColLt t u) : ¬ ColLt u t :=
  fun h' ↦ colLt_irrefl t (colLt_trans h h')

/-- Trichotomy for `ColLt` and `ColEquiv`. -/
theorem colLt_trichotomy (u t : Tableau μ ι) : ColLt u t ∨ ColEquiv u t ∨ ColLt t u :=
  multisetFamLt_trichotomy (N := μ.rowLen 0)
    (fun _ hj ↦ colMultiset_eq_zero_of_ge u hj) (fun _ hj ↦ colMultiset_eq_zero_of_ge t hj)

/-- `ColLt` respects `ColEquiv` in both arguments. -/
theorem colLt_congr {u₁ u₂ t₁ t₂ : Tableau μ ι} (hu : ColEquiv u₁ u₂) (ht : ColEquiv t₁ t₂) :
    ColLt u₁ t₁ ↔ ColLt u₂ t₂ := by
  have h1 : colMultiset u₁ = colMultiset u₂ := funext hu
  have h2 : colMultiset t₁ = colMultiset t₂ := funext ht
  simp [ColLt, h1, h2]

/-- `ColLt` is well-founded when the entry alphabet `ι` is finite. -/
theorem colLt_wf [Finite ι] : WellFounded (ColLt (μ := μ) (ι := ι)) := by
  have : IsTrans (Tableau μ ι) ColLt := ⟨fun _ _ _ ↦ colLt_trans⟩
  have : Std.Irrefl (ColLt (μ := μ) (ι := ι)) := ⟨colLt_irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Strict row ordering on tableaux of shape `μ`. -/
def RowLt (u t : Tableau μ ι) : Prop := MultisetFamLt (rowMultiset u) (rowMultiset t)

/-- Definitional characterization of `RowLt`. -/
theorem rowLt_iff {u t : Tableau μ ι} :
    RowLt u t ↔ ∃ (m : ι) (i : ℕ),
      (∀ m' : ι, m < m' → ∀ i' : ℕ, (rowMultiset u i').count m' = (rowMultiset t i').count m') ∧
      (∀ i' : ℕ, i' < i → (rowMultiset u i').count m = (rowMultiset t i').count m) ∧
      (rowMultiset u i).count m < (rowMultiset t i).count m := Iff.rfl

/-- Maximal-entry, minimal-row characterization of `RowLt`. -/
theorem rowLt_iff_max_min {u t : Tableau μ ι} :
    RowLt u t ↔ ∃ (m : ι) (i : ℕ),
      IsGreatest { a : ι | ∃ i', (rowMultiset u i').count a ≠ (rowMultiset t i').count a } m ∧
      IsLeast { i' : ℕ | (rowMultiset u i').count m ≠ (rowMultiset t i').count m } i ∧
      m ∈ rowMultiset t i - rowMultiset u i := multisetFamLt_iff_max_min

/-- Weak row ordering on tableaux of shape `μ`. -/
def RowLe (u t : Tableau μ ι) : Prop := RowLt u t ∨ RowEquiv u t

/-- Definitional characterization of `RowLe`. -/
theorem rowLe_iff {u t : Tableau μ ι} : RowLe u t ↔ RowLt u t ∨ RowEquiv u t := Iff.rfl

/-- Irreflexivity of `RowLt`. -/
theorem rowLt_irrefl (t : Tableau μ ι) : ¬ RowLt t t := multisetFamLt_irrefl (rowMultiset t)

/-- Transitivity of `RowLt`. -/
theorem rowLt_trans {t u v : Tableau μ ι} (h₁ : RowLt t u) (h₂ : RowLt u v) : RowLt t v :=
  multisetFamLt_trans h₁ h₂

/-- Asymmetry of `RowLt`. -/
theorem rowLt_asymm {t u : Tableau μ ι} (h : RowLt t u) : ¬ RowLt u t :=
  fun h' ↦ rowLt_irrefl t (rowLt_trans h h')

/-- Trichotomy for `RowLt` and `RowEquiv`. -/
theorem rowLt_trichotomy (u t : Tableau μ ι) : RowLt u t ∨ RowEquiv u t ∨ RowLt t u :=
  multisetFamLt_trichotomy (N := μ.colLen 0)
    (fun _ hi ↦ rowMultiset_eq_zero_of_ge u hi) (fun _ hi ↦ rowMultiset_eq_zero_of_ge t hi)

/-- `RowLt` respects `RowEquiv` in both arguments. -/
theorem rowLt_congr {u₁ u₂ t₁ t₂ : Tableau μ ι} (hu : RowEquiv u₁ u₂) (ht : RowEquiv t₁ t₂) :
    RowLt u₁ t₁ ↔ RowLt u₂ t₂ := by
  have h1 : rowMultiset u₁ = rowMultiset u₂ := funext hu
  have h2 : rowMultiset t₁ = rowMultiset t₂ := funext ht
  simp [RowLt, h1, h2]

/-- `RowLt` is well-founded when the entry alphabet `ι` is finite. -/
theorem rowLt_wf [Finite ι] : WellFounded (RowLt (μ := μ) (ι := ι)) := by
  have : IsTrans (Tableau μ ι) RowLt := ⟨fun _ _ _ ↦ rowLt_trans⟩
  have : Std.Irrefl (RowLt (μ := μ) (ι := ι)) := ⟨rowLt_irrefl⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- Strict column-order monotonicity for non-stabilizing row permutations of an `RSSYT`. -/
theorem colLt_placeAct_of_not_mem_rstab {t : Tableau μ ι} (ht : IsRowSemistandard t)
    {τ : Perm (Cell μ)} (hτ : τ ∈ RPP μ) (hnot : τ ∉ rstab t) :
    ColLt t (placeAct t τ) :=
  multisetFamLt_perm_of_monotone (fun b : Cell μ ↦ b.1.1) (fun b : Cell μ ↦ b.1.2)
    t τ ht hτ fun h ↦ hnot ⟨h, hτ⟩

/-- Weak column-order monotonicity for row permutations of a row semistandard tableau. -/
theorem colLe_placeAct_of_isRowSemistandard {t : Tableau μ ι} (ht : IsRowSemistandard t)
    {τ : Perm (Cell μ)} (hτ : τ ∈ RPP μ) : ColLe t (placeAct t τ) := by
  by_cases hmem : τ ∈ rstab t
  · exact Or.inr (by rw [hmem.1]; exact colEquiv_refl t)
  · exact Or.inl (colLt_placeAct_of_not_mem_rstab ht hτ hmem)

/-- A row permutation of a row semistandard tableau preserves column equivalence if and only if
it lies in the row stabilizer. -/
theorem colEquiv_placeAct_iff_mem_rstab {t : Tableau μ ι} (ht : IsRowSemistandard t)
    {τ : Perm (Cell μ)} (hτ : τ ∈ RPP μ) : ColEquiv t (placeAct t τ) ↔ τ ∈ rstab t :=
  ⟨fun heq ↦ by
    by_contra hnot
    exact colLt_irrefl t ((colLt_congr (colEquiv_refl t) (colEquiv_symm heq)).mp
      (colLt_placeAct_of_not_mem_rstab ht hτ hnot)),
    fun hmem ↦ by rw [hmem.1]; exact colEquiv_refl t⟩

/-- Strict row-order monotonicity for nontrivial column permutations of a `CSYT`. -/
theorem rowLt_placeAct_of_ne_one {t : Tableau μ ι} (ht : IsColStandard t)
    {σ : Perm (Cell μ)} (hσ : σ ∈ CPP μ) (hne : σ ≠ 1) : RowLt t (placeAct t σ) := by
  have hne_act : placeAct t σ ≠ t := fun heq ↦ hne <| Equiv.ext fun b ↦
    ht.hasDistinctCols (σ b) b (hσ b) (congrFun heq b)
  have hmono : ∀ b₁ b₂ : Cell μ, b₁.1.2 = b₂.1.2 → b₁.1.1 ≤ b₂.1.1 → t b₁ ≤ t b₂ :=
    fun b₁ b₂ hcol hle ↦ (eq_or_lt_of_le hle).elim
      (fun hrow ↦ by rw [(Subtype.ext (Prod.ext hrow hcol) : b₁ = b₂)])
      (fun hlt ↦ le_of_lt (ht b₁ b₂ hcol hlt))
  exact multisetFamLt_perm_of_monotone (fun b : Cell μ ↦ b.1.2) (fun b : Cell μ ↦ b.1.1)
    t σ hmono hσ hne_act

/-- Weak row-order monotonicity for column permutations of a column standard tableau. -/
theorem rowLe_placeAct_of_isColStandard {t : Tableau μ ι} (ht : IsColStandard t)
    {σ : Perm (Cell μ)} (hσ : σ ∈ CPP μ) : RowLe t (placeAct t σ) :=
  if h1 : σ = 1 then Or.inr (by rw [h1, placeAct_one]; exact rowEquiv_refl t)
  else Or.inl (rowLt_placeAct_of_ne_one ht hσ h1)

/-- A column permutation of a column standard tableau preserves row equivalence if and only if
it is the identity permutation. -/
theorem rowEquiv_placeAct_iff_eq_one {t : Tableau μ ι} (ht : IsColStandard t)
    {σ : Perm (Cell μ)} (hσ : σ ∈ CPP μ) : RowEquiv t (placeAct t σ) ↔ σ = 1 :=
  ⟨fun heq ↦ by
    by_contra hne
    exact rowLt_irrefl t ((rowLt_congr (rowEquiv_refl t) (rowEquiv_symm heq)).mp
      (rowLt_placeAct_of_ne_one ht hσ hne)),
    fun h1 ↦ by rw [h1, placeAct_one]; exact rowEquiv_refl t⟩

end OrderedTableaux

end Papers.arxiv_2508_14788
