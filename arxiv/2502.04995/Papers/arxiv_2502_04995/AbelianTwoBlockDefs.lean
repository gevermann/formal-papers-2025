module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "A Variant of the Bravyi–Terhal Bound for Arbitrary
   Boundary Conditions", arXiv:2502.04995, https://arxiv.org/abs/2502.04995, DOI:
   https://doi.org/10.1109/tit.2025.3629670. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Data.Fintype.EquivFin
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Abelian Two-Block Group Algebra Codes and Lattice Locality

This module formalizes Section 2.2 and Section 4 (Lemmas 4.2, 4.3, and 4.4) of
Arnault–Gaborit–Rozendaal–Saussay–Zémor, *A Variant of the Bravyi–Terhal Bound for Arbitrary
Boundary Conditions* (`arXiv:2502.04995`).

## Main declarations

* `groupPermMatrix`, `groupAlgMatrix`, `abelian2BGACode`, `card_qubit_abelian2BGA`,
  `rank_hX_eq_rank_hZ_abelian2BGA`, `even_numLogicalQubits_abelian2BGA`,
  `distX_eq_distZ_abelian2BGA`, `supp`, `hammingNorm_eq_card_supp`,
  `hammingNorm_hX_row_abelian2BGA`, `hammingNorm_hZ_row_abelian2BGA`, `abelian2BGAGen`,
  `stabilizer_abelian2BGACode_eq_closure`.
* `CSSCodeEquiv`, `LocalCliffordStabilizerEquiv`, `abelian2BGA_equiv_one_mem_supp`,
  `lemma_4_2_counterexample`.
* `suppDim`, `psiGens`, `psiHom`, `psiSubgroup`, `restrictA`, `restrictB`, `psiHomSub`,
  `abelian2BGA_equiv_replicate_subgroup`, `zLatticeLinearMap`, `kerPsiLattice`,
  `kerPsiLattice_le_zLattice`, `instDiscreteTopology_kerPsiLattice`,
  `instIsZLattice_kerPsiLattice`, `kerPsiQuotEquiv`, `abelian2BGAQubitVertex`,
  `abelian2BGA_subgroup_geometrically_local`, `pos_dim_of_one_mem_supp_of_pos_numLogicalQubits`,
  `two_le_suppDim_of_one_mem_supp_of_pos_numLogicalQubits`.

## Source correspondence

* `main.tex`: `\label{sec: 2BGA codes}` and Section 4
  (`Lemma 4.2`, `Lemma 4.3`).

## Formalization Notes

* Lemma 4.2 of `main.tex` claims that any non-trivial Abelian 2BGA code (`a ≠ 0 ∨ b ≠ 0` by
  `\label{sec: 2BGA codes}`) is equivalent to one with `a 1 = b 1 = 1`. When `G = Multiplicative
  (ZMod 2)`, `a = fun _ ↦ 1`, and `b = 0`, the code is nontrivial (`a ≠ 0`, `numLogicalQubits = 2`)
  yet no Abelian 2BGA code with `a' 1 = b' 1 = 1` is locally Clifford or CSS equivalent
  (`lemma_4_2_counterexample`). Requiring both `a ≠ 0` and `b ≠ 0` gives the sharp repair
  `abelian2BGA_equiv_one_mem_supp`.
-/

public section

noncomputable section

open Finset Matrix Submodule
open scoped BigOperators

namespace Papers.arxiv_2502_04995

open InformationTheory.Coding

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

/-! ### 1. Group algebra matrices and commutativity -/

section GroupAlgebraMatrices

section PermDef
variable {G : Type*} [Mul G] [DecidableEq G]

/-- Left-multiplication permutation matrix $\mathbb{B}(g) \in M_G(\mathbb{F}_2)$ with
entry `1` at `(x, y)` iff `x = g * y`. -/
def groupPermMatrix (g : G) : Matrix G G (ZMod 2) :=
  Matrix.of fun x y ↦ if x = g * y then 1 else 0

theorem groupPermMatrix_def (g : G) :
    groupPermMatrix g = Matrix.of fun x y ↦ if x = g * y then 1 else 0 := by rfl

@[simp, grind =] theorem groupPermMatrix_apply (g x y : G) :
    groupPermMatrix g x y = if x = g * y then 1 else 0 := by rfl
end PermDef

theorem groupPermMatrix_one {G : Type*} [Monoid G] [DecidableEq G] :
    groupPermMatrix (1 : G) = 1 := by
  ext x y; simp [Matrix.one_apply]

theorem groupPermMatrix_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g h : G) :
    groupPermMatrix (g * h) = groupPermMatrix g * groupPermMatrix h := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (h * y)]
  · simp [mul_assoc]
  · intro z _ hz; simp [hz]
  · intro hmem; exact (hmem (mem_univ _)).elim

theorem groupPermMatrix_comm {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (g h : G) :
    groupPermMatrix g * groupPermMatrix h = groupPermMatrix h * groupPermMatrix g := by
  rw [← groupPermMatrix_mul, ← groupPermMatrix_mul, mul_comm]

theorem groupPermMatrix_transpose {G : Type*} [Group G] [DecidableEq G] (g : G) :
    (groupPermMatrix g).transpose = groupPermMatrix g⁻¹ := by
  ext x y
  simp only [Matrix.transpose_apply, groupPermMatrix_apply]
  have hiff : y = g * x ↔ x = g⁻¹ * y := eq_comm.trans eq_inv_mul_iff_mul_eq.symm
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h3)).elim
  · rfl

section AlgMatrix
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Binary group-algebra matrix $\sum_{g \in G} a_g \mathbb{B}(g) \in M_G(\mathbb{F}_2)$. -/
def groupAlgMatrix (a : G → ZMod 2) : Matrix G G (ZMod 2) :=
  ∑ g : G, a g • groupPermMatrix g

theorem groupAlgMatrix_def (a : G → ZMod 2) :
    groupAlgMatrix a = ∑ g : G, a g • groupPermMatrix g := by rfl

@[simp, grind =] theorem groupAlgMatrix_apply (a : G → ZMod 2) (x y : G) :
    groupAlgMatrix a x y = a (x * y⁻¹) := by
  simp only [groupAlgMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    groupPermMatrix_apply]
  rw [Finset.sum_eq_single (x * y⁻¹)]
  · simp
  · intro g _ hg
    have hne : x ≠ g * y := fun h ↦ hg (eq_mul_inv_iff_mul_eq.mpr h.symm)
    simp [hne]
  · intro hmem; exact (hmem (mem_univ _)).elim

/-- Transpose of a group-algebra matrix: `(groupAlgMatrix a)ᵀ = groupAlgMatrix (fun g ↦ a g⁻¹)`. -/
theorem groupAlgMatrix_transpose (a : G → ZMod 2) :
    (groupAlgMatrix a).transpose = groupAlgMatrix (fun g ↦ a g⁻¹) := by
  ext x y
  simp only [Matrix.transpose_apply, groupAlgMatrix_apply, _root_.mul_inv_rev, inv_inv]

/-- A group-algebra matrix vanishes iff its coefficient vector vanishes. -/
theorem groupAlgMatrix_eq_zero_iff (a : G → ZMod 2) :
    groupAlgMatrix a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ funext fun g ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrFun₂ h g 1
  · ext x y; simp [h]
end AlgMatrix

/-- Group-algebra matrices over a finite abelian group commute under multiplication. -/
theorem groupAlgMatrix_mul_comm {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a b : G → ZMod 2) :
    groupAlgMatrix a * groupAlgMatrix b = groupAlgMatrix b * groupAlgMatrix a := by
  simp only [groupAlgMatrix_def, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [mul_comm (b h) (a g), groupPermMatrix_comm]

end GroupAlgebraMatrices

/-! ### 2. Abelian 2BGA CSS codes and basic parameters -/

section Abelian2BGACode

section Defs
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The Abelian Two-Block Group Algebra (2BGA) CSS code associated with `a, b : G → ZMod 2`,
defined by $H_X = [A \mid B]$ and $H_Z = [B^\top \mid A^\top]$. -/
def abelian2BGACode (a b : G → ZMod 2) : CSSCode G G (G ⊕ G) where
  hX := Matrix.of fun i q ↦ match q with
    | Sum.inl j => groupAlgMatrix a i j
    | Sum.inr j => groupAlgMatrix b i j
  hZ := Matrix.of fun i q ↦ match q with
    | Sum.inl j => (groupAlgMatrix b).transpose i j
    | Sum.inr j => (groupAlgMatrix a).transpose i j
  orth := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply,
      Fintype.sum_sum_type]
    have hcomm := congrFun₂ (groupAlgMatrix_mul_comm a b) i k
    simp only [Matrix.mul_apply] at hcomm
    change (∑ j : G, groupAlgMatrix a i j * groupAlgMatrix b j k) +
      (∑ j : G, groupAlgMatrix b i j * groupAlgMatrix a j k) = 0
    rw [hcomm]
    exact zmod_two_add_self _

@[simp] theorem hX_abelian2BGACode_inl (a b : G → ZMod 2) (i j : G) :
    (abelian2BGACode a b).hX i (Sum.inl j) = groupAlgMatrix a i j := by rfl

@[simp] theorem hX_abelian2BGACode_inr (a b : G → ZMod 2) (i j : G) :
    (abelian2BGACode a b).hX i (Sum.inr j) = groupAlgMatrix b i j := by rfl

@[simp] theorem hZ_abelian2BGACode_inl (a b : G → ZMod 2) (i j : G) :
    (abelian2BGACode a b).hZ i (Sum.inl j) = groupAlgMatrix b j i := by rfl

@[simp] theorem hZ_abelian2BGACode_inr (a b : G → ZMod 2) (i j : G) :
    (abelian2BGACode a b).hZ i (Sum.inr j) = groupAlgMatrix a j i := by rfl
end Defs

/-- The physical qubit count of an Abelian 2BGA code on `G` is `2 * Fintype.card G`. -/
theorem card_qubit_abelian2BGA (G : Type*) [Fintype G] :
    Fintype.card (G ⊕ G) = 2 * Fintype.card G := by
  rw [Fintype.card_sum, two_mul]

private def swapInvEquiv (G : Type*) [Group G] : G ⊕ G ≃ G ⊕ G where
  toFun
    | Sum.inl j => Sum.inr j⁻¹
    | Sum.inr j => Sum.inl j⁻¹
  invFun
    | Sum.inl j => Sum.inr j⁻¹
    | Sum.inr j => Sum.inl j⁻¹
  left_inv q := by rcases q with j | j <;> simp
  right_inv q := by rcases q with j | j <;> simp

private lemma generatedBy_submatrix_rowEquiv {ρ₁ ρ₂ ι : Type*} [Fintype ρ₁] [Fintype ρ₂]
    (M : Matrix ρ₂ ι (ZMod 2)) (e : ρ₁ ≃ ρ₂) :
    (M.submatrix e id).generatedBy = M.generatedBy := by
  simp only [Matrix.generatedBy_eq_span_rows]
  congr 1; ext v; simp only [Set.mem_range]
  exact ⟨fun ⟨r₁, hr⟩ ↦ ⟨e r₁, hr⟩, fun ⟨r₂, hr⟩ ↦ ⟨e.symm r₂, by rw [← hr]; ext c; simp⟩⟩

private lemma rank_submatrix_equiv {ρ₁ ρ₂ ι₁ ι₂ : Type*} [Finite ρ₁] [Finite ρ₂]
    [Fintype ι₁] [Fintype ι₂] (M : Matrix ρ₂ ι₂ (ZMod 2)) (eR : ρ₁ ≃ ρ₂) (eC : ι₁ ≃ ι₂) :
    (M.submatrix eR eC).rank = M.rank := by
  let _ := Fintype.ofFinite ρ₁; let _ := Fintype.ofFinite ρ₂
  rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy]
  have hsub : M.submatrix eR eC = (M.submatrix eR id).submatrix id eC := by ext r c; rfl
  rw [hsub, Matrix.generatedBy_submatrix_equiv, generatedBy_submatrix_rowEquiv,
    LinearEquiv.finrank_map_eq]

private lemma hZ_submatrix_swapInv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a b : G → ZMod 2) :
    (abelian2BGACode a b).hZ.submatrix (Equiv.inv G) (swapInvEquiv G) =
      (abelian2BGACode a b).hX := by
  ext i q; rcases q with j | j <;> simp [swapInvEquiv, mul_comm]

private lemma hX_submatrix_swapInv {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a b : G → ZMod 2) :
    (abelian2BGACode a b).hX.submatrix (Equiv.inv G) (swapInvEquiv G) =
      (abelian2BGACode a b).hZ := by
  ext i q; rcases q with j | j <;> simp [swapInvEquiv, mul_comm]

section Supp
variable {G : Type*} [Fintype G]

/-- Support finset of a binary group-algebra element `c : G → ZMod 2`. -/
def supp (c : G → ZMod 2) : Finset G := Finset.univ.filter fun g ↦ c g ≠ 0

theorem supp_def (c : G → ZMod 2) : supp c = Finset.univ.filter fun g ↦ c g ≠ 0 := by rfl

@[simp, grind =] theorem mem_supp_iff {c : G → ZMod 2} {g : G} : g ∈ supp c ↔ c g ≠ 0 := by
  simp [supp_def]

theorem hammingNorm_eq_card_supp (c : G → ZMod 2) : hammingNorm c = (supp c).card := by
  rw [hammingNorm, supp_def]
end Supp

section BasicProps
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The $X$ and $Z$ parity-check matrices of an Abelian 2BGA code have equal binary rank. -/
theorem rank_hX_eq_rank_hZ_abelian2BGA (a b : G → ZMod 2) :
    (abelian2BGACode a b).hX.rank = (abelian2BGACode a b).hZ.rank := by
  rw [← hZ_submatrix_swapInv a b, rank_submatrix_equiv]

/-- Every Abelian 2BGA code encodes an even number of logical qubits. -/
theorem even_numLogicalQubits_abelian2BGA (a b : G → ZMod 2) :
    Even (abelian2BGACode a b).toStabilizerCode.numLogicalQubits := by
  have hle := (abelian2BGACode a b).toStabilizerCode.finrank_symplecticSubspace_le_card
  rw [CSSCode.finrank_symplecticSubspace_toStabilizerCode,
    ← rank_hX_eq_rank_hZ_abelian2BGA a b, card_qubit_abelian2BGA] at hle
  rw [CSSCode.numLogicalQubits_toStabilizerCode, ← rank_hX_eq_rank_hZ_abelian2BGA a b,
    card_qubit_abelian2BGA]
  exact ⟨Fintype.card G - (abelian2BGACode a b).hX.rank, by omega⟩

/-- Every row of `hX` in an Abelian 2BGA code has Hamming weight `(supp a).card + (supp b).card`. -/
theorem hammingNorm_hX_row_abelian2BGA (a b : G → ZMod 2) (i : G) :
    hammingNorm ((abelian2BGACode a b).hX i) = (supp a).card + (supp b).card := by
  have hrow : (abelian2BGACode a b).hX i =
      Sum.elim (fun j ↦ a (i * j⁻¹)) (fun j ↦ b (i * j⁻¹)) := by
    ext q; rcases q with j | j <;> simp
  have ha : (fun j ↦ a (i * j⁻¹)) = a ∘ ⇑((Equiv.inv G).trans (Equiv.mulLeft i)) := rfl
  have hb : (fun j ↦ b (i * j⁻¹)) = b ∘ ⇑((Equiv.inv G).trans (Equiv.mulLeft i)) := rfl
  rw [hrow, TauCeti.hammingNorm_sumElim, ha, hb, Equiv.hammingNorm_comp, Equiv.hammingNorm_comp,
    hammingNorm_eq_card_supp, hammingNorm_eq_card_supp]

/-- Every row of `hZ` in an Abelian 2BGA code has Hamming weight `(supp a).card + (supp b).card`. -/
theorem hammingNorm_hZ_row_abelian2BGA (a b : G → ZMod 2) (i : G) :
    hammingNorm ((abelian2BGACode a b).hZ i) = (supp a).card + (supp b).card := by
  have hrow : (abelian2BGACode a b).hZ i =
      Sum.elim (fun j ↦ b (j * i⁻¹)) (fun j ↦ a (j * i⁻¹)) := by
    ext q; rcases q with j | j <;> simp
  have hb : (fun j ↦ b (j * i⁻¹)) = b ∘ ⇑(Equiv.mulRight i⁻¹) := rfl
  have ha : (fun j ↦ a (j * i⁻¹)) = a ∘ ⇑(Equiv.mulRight i⁻¹) := rfl
  rw [hrow, TauCeti.hammingNorm_sumElim, ha, hb, Equiv.hammingNorm_comp, Equiv.hammingNorm_comp,
    hammingNorm_eq_card_supp, hammingNorm_eq_card_supp, add_comm]

/-- Standard $X$- and $Z$-type Pauli stabilizer generators of an Abelian 2BGA code. -/
def abelian2BGAGen (a b : G → ZMod 2) : Set (PauliOp (G ⊕ G)) :=
  {PauliOp.pauliX ((abelian2BGACode a b).hX i) | i} ∪
    {PauliOp.pauliZ ((abelian2BGACode a b).hZ i) | i}

theorem abelian2BGAGen_def (a b : G → ZMod 2) :
    abelian2BGAGen a b =
      {PauliOp.pauliX ((abelian2BGACode a b).hX i) | i} ∪
        {PauliOp.pauliZ ((abelian2BGACode a b).hZ i) | i} := by rfl

/-- The stabilizer subgroup of `(abelian2BGACode a b).toStabilizerCode` is generated by
`abelian2BGAGen a b`. -/
theorem stabilizer_abelian2BGACode_eq_closure (a b : G → ZMod 2) :
    Subgroup.closure (abelian2BGAGen a b) =
      (abelian2BGACode a b).toStabilizerCode.stabilizer :=
  (CSSCode.stabilizer_toStabilizerCode_eq_closure (abelian2BGACode a b)).symm

/-- Every generator in `abelian2BGAGen a b` has Pauli weight `(supp a).card + (supp b).card`. -/
theorem weight_mem_abelian2BGAGen (a b : G → ZMod 2) {P : PauliOp (G ⊕ G)}
    (hP : P ∈ abelian2BGAGen a b) : P.weight = (supp a).card + (supp b).card := by
  rcases hP with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [PauliOp.weight_eq_hammingNorm]
    have hsymp : (PauliOp.pauliX ((abelian2BGACode a b).hX i)).symplecticVec =
        fun q ↦ ((abelian2BGACode a b).hX i q, (0 : ZMod 2)) := by
      ext q <;> simp
    rw [hsymp, hammingNorm_comp (fun _ (x : ZMod 2) ↦ (x, (0 : ZMod 2)))
      (fun _ x y h ↦ (Prod.ext_iff.mp h).1) (fun _ ↦ rfl)]
    exact hammingNorm_hX_row_abelian2BGA a b i
  · rw [PauliOp.weight_eq_hammingNorm]
    have hsymp : (PauliOp.pauliZ ((abelian2BGACode a b).hZ i)).symplecticVec =
        fun q ↦ ((0 : ZMod 2), (abelian2BGACode a b).hZ i q) := by
      ext q <;> simp
    rw [hsymp, hammingNorm_comp (fun _ (z : ZMod 2) ↦ ((0 : ZMod 2), z))
      (fun _ x y h ↦ (Prod.ext_iff.mp h).2) (fun _ ↦ rfl)]
    exact hammingNorm_hZ_row_abelian2BGA a b i

end BasicProps

end Abelian2BGACode

/-! ### 3. Code equivalence, Lemma 4.2, and counterexample -/

section Equivalence

/-- Permutation equivalence of CSS codes: a qubit bijection `qubitEquiv : ι₁ ≃ ι₂` transporting
the $X$- and $Z$-stabilizer row spaces `hX.generatedBy` and `hZ.generatedBy`. -/
@[ext]
structure CSSCodeEquiv {rX₁ rZ₁ ι₁ rX₂ rZ₂ ι₂ : Type*}
    [Fintype rX₁] [Fintype rZ₁] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype rX₂] [Fintype rZ₂] [Fintype ι₂] [DecidableEq ι₂]
    (C₁ : CSSCode rX₁ rZ₁ ι₁) (C₂ : CSSCode rX₂ rZ₂ ι₂) where
  /-- Bijection between the physical qubit index sets. -/
  qubitEquiv : ι₁ ≃ ι₂
  /-- Forward coordinate transport maps `C₁.hX.generatedBy` onto `C₂.hX.generatedBy`. -/
  map_hX :
    C₁.hX.generatedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) qubitEquiv.symm).toLinearMap =
      C₂.hX.generatedBy
  /-- Forward coordinate transport maps `C₁.hZ.generatedBy` onto `C₂.hZ.generatedBy`. -/
  map_hZ :
    C₁.hZ.generatedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) qubitEquiv.symm).toLinearMap =
      C₂.hZ.generatedBy

namespace CSSCodeEquiv

private lemma funCongrLeft_symm_comp {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap.comp
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap = LinearMap.id :=
  LinearMap.ext fun v ↦ funext fun q ↦ by simp

private lemma funCongrLeft_comp_symm {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e).toLinearMap.comp
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap = LinearMap.id :=
  LinearMap.ext fun v ↦ funext fun q ↦ by simp

private lemma hammingNorm_funCongrLeft {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₂ ≃ ι₁) (v : ι₁ → ZMod 2) :
    hammingNorm (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e v) = hammingNorm v :=
  Equiv.hammingNorm_comp e v

private lemma mem_map_funCongrLeft_iff {ι₁ ι₂ : Type*}
    {S₁ : Submodule (ZMod 2) (ι₁ → ZMod 2)} {S₂ : Submodule (ZMod 2) (ι₂ → ZMod 2)}
    (e : ι₁ ≃ ι₂)
    (hmap : S₁.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).toLinearMap = S₂)
    (v : ι₁ → ZMod 2) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm v ∈ S₂ ↔ v ∈ S₁ := by
  rw [← hmap, Submodule.mem_map]
  exact ⟨fun ⟨w, hw, hwv⟩ ↦
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm).injective hwv ▸ hw,
    fun hv ↦ ⟨v, hv, rfl⟩⟩

section
variable {rX₁ rZ₁ ι₁ rX₂ rZ₂ ι₂ : Type*}
  [Fintype rX₁] [Fintype rZ₁] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype rX₂] [Fintype rZ₂] [Fintype ι₂] [DecidableEq ι₂]
  {C₁ : CSSCode rX₁ rZ₁ ι₁} {C₂ : CSSCode rX₂ rZ₂ ι₂}

/-- Construct a `CSSCodeEquiv C₁ C₂` from row and column permutation identities
`C₂.hX.submatrix rowXEquiv qubitEquiv = C₁.hX` and `C₂.hZ.submatrix rowZEquiv qubitEquiv = C₁.hZ`.
-/
def of_submatrix (rowXEquiv : rX₁ ≃ rX₂) (rowZEquiv : rZ₁ ≃ rZ₂) (qubitEquiv : ι₁ ≃ ι₂)
    (hhX : C₂.hX.submatrix rowXEquiv qubitEquiv = C₁.hX)
    (hhZ : C₂.hZ.submatrix rowZEquiv qubitEquiv = C₁.hZ) : CSSCodeEquiv C₁ C₂ where
  qubitEquiv := qubitEquiv
  map_hX := by
    have h1 : C₁.hX.generatedBy = C₂.hX.generatedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) qubitEquiv).toLinearMap := by
      have hsub : C₁.hX = (C₂.hX.submatrix rowXEquiv id).submatrix id qubitEquiv := by
        rw [← hhX]; ext r c; rfl
      rw [hsub, Matrix.generatedBy_submatrix_equiv, generatedBy_submatrix_rowEquiv]
    rw [h1, ← Submodule.map_comp, funCongrLeft_symm_comp, Submodule.map_id]
  map_hZ := by
    have h1 : C₁.hZ.generatedBy = C₂.hZ.generatedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) qubitEquiv).toLinearMap := by
      have hsub : C₁.hZ = (C₂.hZ.submatrix rowZEquiv id).submatrix id qubitEquiv := by
        rw [← hhZ]; ext r c; rfl
      rw [hsub, Matrix.generatedBy_submatrix_equiv, generatedBy_submatrix_rowEquiv]
    rw [h1, ← Submodule.map_comp, funCongrLeft_symm_comp, Submodule.map_id]

/-- Reflexivity of `CSSCodeEquiv`. -/
def refl (C : CSSCode rX₁ rZ₁ ι₁) : CSSCodeEquiv C C where
  qubitEquiv := Equiv.refl ι₁
  map_hX := by
    have hid : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.refl ι₁).symm).toLinearMap =
        LinearMap.id := LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
    rw [hid, Submodule.map_id]
  map_hZ := by
    have hid : (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.refl ι₁).symm).toLinearMap =
        LinearMap.id := LinearMap.ext fun _ ↦ funext fun _ ↦ rfl
    rw [hid, Submodule.map_id]

/-- Symmetry of `CSSCodeEquiv`. -/
def symm (e : CSSCodeEquiv C₁ C₂) : CSSCodeEquiv C₂ C₁ where
  qubitEquiv := e.qubitEquiv.symm
  map_hX := by
    have h := congrArg (Submodule.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv).toLinearMap) e.map_hX
    rw [← Submodule.map_comp, funCongrLeft_comp_symm, Submodule.map_id] at h
    exact h.symm
  map_hZ := by
    have h := congrArg (Submodule.map
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv).toLinearMap) e.map_hZ
    rw [← Submodule.map_comp, funCongrLeft_comp_symm, Submodule.map_id] at h
    exact h.symm

/-- `CSSCodeEquiv` preserves `hX.checkedBy`. -/
theorem map_checkedBy_hX (e : CSSCodeEquiv C₁ C₂) :
    C₁.hX.checkedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv.symm).toLinearMap =
      C₂.hX.checkedBy := by
  have hgen : (C₂.hX.submatrix id e.qubitEquiv).generatedBy = C₁.hX.generatedBy := by
    rw [Matrix.generatedBy_submatrix_equiv, ← e.map_hX, ← Submodule.map_comp,
      funCongrLeft_comp_symm, Submodule.map_id]
  have hchk := Matrix.checkedBy_eq_of_generatedBy_eq hgen
  rw [Matrix.checkedBy_submatrix_equiv] at hchk
  have h := congrArg (Submodule.map
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv.symm).toLinearMap) hchk
  rw [← Submodule.map_comp, funCongrLeft_symm_comp, Submodule.map_id] at h
  exact h.symm

/-- `CSSCodeEquiv` preserves `hZ.checkedBy`. -/
theorem map_checkedBy_hZ (e : CSSCodeEquiv C₁ C₂) :
    C₁.hZ.checkedBy.map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv.symm).toLinearMap =
      C₂.hZ.checkedBy := by
  have hgen : (C₂.hZ.submatrix id e.qubitEquiv).generatedBy = C₁.hZ.generatedBy := by
    rw [Matrix.generatedBy_submatrix_equiv, ← e.map_hZ, ← Submodule.map_comp,
      funCongrLeft_comp_symm, Submodule.map_id]
  have hchk := Matrix.checkedBy_eq_of_generatedBy_eq hgen
  rw [Matrix.checkedBy_submatrix_equiv] at hchk
  have h := congrArg (Submodule.map
    (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv.symm).toLinearMap) hchk
  rw [← Submodule.map_comp, funCongrLeft_symm_comp, Submodule.map_id] at h
  exact h.symm

/-- Equivalent CSS codes have equal `numLogicalQubits`. -/
theorem numLogicalQubits_eq (e : CSSCodeEquiv C₁ C₂) :
    C₁.toStabilizerCode.numLogicalQubits = C₂.toStabilizerCode.numLogicalQubits := by
  have hrX : C₁.hX.rank = C₂.hX.rank := by
    rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy, ← e.map_hX,
      LinearEquiv.finrank_map_eq]
  have hrZ : C₁.hZ.rank = C₂.hZ.rank := by
    rw [← Matrix.finrank_generatedBy, ← Matrix.finrank_generatedBy, ← e.map_hZ,
      LinearEquiv.finrank_map_eq]
  simp only [CSSCode.numLogicalQubits_toStabilizerCode, Fintype.card_congr e.qubitEquiv, hrX, hrZ]

/-- Equivalent CSS codes have equal `distX`. -/
theorem distX_eq (e : CSSCodeEquiv C₁ C₂) : C₁.distX = C₂.distX := by
  rw [CSSCode.distX_def, CSSCode.distX_def]
  congr 1; ext w
  constructor
  · rintro ⟨z, hz, hz_not, rfl⟩
    refine ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv.symm z, ?_, ?_,
      hammingNorm_funCongrLeft e.qubitEquiv.symm z⟩
    · rw [← Matrix.mem_checkedBy_iff]
      exact (mem_map_funCongrLeft_iff e.qubitEquiv e.map_checkedBy_hX z).mpr
        (Matrix.mem_checkedBy_iff.mpr hz)
    · exact (mem_map_funCongrLeft_iff e.qubitEquiv e.map_hZ z).not.mpr hz_not
  · rintro ⟨z, hz, hz_not, rfl⟩
    refine ⟨LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.qubitEquiv z, ?_, ?_,
      hammingNorm_funCongrLeft e.qubitEquiv z⟩
    · rw [← Matrix.mem_checkedBy_iff]
      exact (mem_map_funCongrLeft_iff e.qubitEquiv.symm e.symm.map_checkedBy_hX z).mpr
        (Matrix.mem_checkedBy_iff.mpr hz)
    · exact (mem_map_funCongrLeft_iff e.qubitEquiv.symm e.symm.map_hZ z).not.mpr hz_not

/-- Equivalent CSS codes have equal `distZ`. -/
theorem distZ_eq (e : CSSCodeEquiv C₁ C₂) : C₁.distZ = C₂.distZ := by
  have eswap : CSSCodeEquiv C₁.swapXZ C₂.swapXZ :=
    ⟨e.qubitEquiv, by simpa using e.map_hZ, by simpa using e.map_hX⟩
  simpa only [CSSCode.distX_swapXZ] using eswap.distX_eq

/-- Equivalent CSS codes have equal `minDist`. -/
theorem minDist_eq (e : CSSCodeEquiv C₁ C₂) :
    C₁.toStabilizerCode.minDist = C₂.toStabilizerCode.minDist := by
  rcases Nat.eq_zero_or_pos C₁.toStabilizerCode.numLogicalQubits with hk0 | hk
  · have hk2 : C₂.toStabilizerCode.numLogicalQubits = 0 := by rw [← e.numLogicalQubits_eq, hk0]
    rw [StabilizerCode.minDist_eq_zero_of_numLogicalQubits_eq_zero hk0,
      StabilizerCode.minDist_eq_zero_of_numLogicalQubits_eq_zero hk2]
  · have hk2 : 0 < C₂.toStabilizerCode.numLogicalQubits := by rwa [← e.numLogicalQubits_eq]
    rw [C₁.minDist_toStabilizerCode hk, C₂.minDist_toStabilizerCode hk2, e.distX_eq, e.distZ_eq]
end

end CSSCodeEquiv

/-- In an Abelian 2BGA code, the $X$ and $Z$ distances are equal: `distX = distZ`. -/
theorem distX_eq_distZ_abelian2BGA {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (a b : G → ZMod 2) : (abelian2BGACode a b).distX = (abelian2BGACode a b).distZ := by
  let C := abelian2BGACode a b
  have heq : CSSCodeEquiv C C.swapXZ :=
    CSSCodeEquiv.of_submatrix (Equiv.inv G) (Equiv.inv G) (swapInvEquiv G)
      (by simpa using hZ_submatrix_swapInv a b)
      (by simpa using hX_submatrix_swapInv a b)
  simpa [CSSCode.distX_swapXZ] using heq.distX_eq

/-- Local Clifford equivalence of stabilizer codes: existence of a qubit bijection `π : ι₁ ≃ ι₂`
and local binary symplectic automorphisms `σ q : ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2` mapping
`C₁.symplecticSubspace` onto `C₂.symplecticSubspace`. -/
def LocalCliffordStabilizerEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (C₁ : StabilizerCode ι₁) (C₂ : StabilizerCode ι₂) : Prop :=
  ∃ (π : ι₁ ≃ ι₂) (σ : ι₁ → (ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2)),
    ∀ v : ι₁ → ZMod 2 × ZMod 2,
      v ∈ C₁.symplecticSubspace ↔ (fun q₂ ↦ σ (π.symm q₂) (v (π.symm q₂))) ∈ C₂.symplecticSubspace

/-- Characterization of `LocalCliffordStabilizerEquiv` in terms of qubit permutation and local
symplectic automorphisms. -/
theorem localCliffordStabilizerEquiv_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (C₁ : StabilizerCode ι₁) (C₂ : StabilizerCode ι₂) :
    LocalCliffordStabilizerEquiv C₁ C₂ ↔
      ∃ (π : ι₁ ≃ ι₂) (σ : ι₁ → (ZMod 2 × ZMod 2 ≃+ ZMod 2 × ZMod 2)),
        ∀ v : ι₁ → ZMod 2 × ZMod 2,
          v ∈ C₁.symplecticSubspace ↔
            (fun q₂ ↦ σ (π.symm q₂) (v (π.symm q₂))) ∈ C₂.symplecticSubspace :=
  Iff.rfl

theorem LocalCliffordStabilizerEquiv.of_cssCodeEquiv {rX₁ rZ₁ ι₁ rX₂ rZ₂ ι₂ : Type*}
    [Fintype rX₁] [Fintype rZ₁] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype rX₂] [Fintype rZ₂] [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : CSSCode rX₁ rZ₁ ι₁} {C₂ : CSSCode rX₂ rZ₂ ι₂} (e : CSSCodeEquiv C₁ C₂) :
    LocalCliffordStabilizerEquiv C₁.toStabilizerCode C₂.toStabilizerCode := by
  refine ⟨e.qubitEquiv, fun _ ↦ AddEquiv.refl (ZMod 2 × ZMod 2), fun v ↦ ?_⟩
  rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff,
    CSSCode.mem_symplecticSubspace_toStabilizerCode_iff]
  exact and_congr
    (CSSCodeEquiv.mem_map_funCongrLeft_iff e.qubitEquiv e.map_hX (fun q ↦ (v q).1)).symm
    (CSSCodeEquiv.mem_map_funCongrLeft_iff e.qubitEquiv e.map_hZ (fun q ↦ (v q).2)).symm

theorem LocalCliffordStabilizerEquiv.numLogicalQubits_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : StabilizerCode ι₁} {C₂ : StabilizerCode ι₂}
    (h : LocalCliffordStabilizerEquiv C₁ C₂) :
    C₁.numLogicalQubits = C₂.numLogicalQubits := by
  rcases h with ⟨π, σ, hmap⟩
  let φ : (ι₁ → ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ι₂ → ZMod 2 × ZMod 2) :=
    { toFun := fun v q₂ ↦ σ (π.symm q₂) (v (π.symm q₂))
      invFun := fun w q₁ ↦ (σ q₁).symm (w (π q₁))
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun c _ ↦ funext fun _ ↦ by rcases zmod2_cases c with rfl | rfl <;> simp
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ funext fun _ ↦ by simp }
  have hsub : C₁.symplecticSubspace.map φ.toLinearMap = C₂.symplecticSubspace := by
    ext w; rw [Submodule.mem_map]
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ (hmap v).mp hv, fun hw ↦
      ⟨φ.symm w, (hmap (φ.symm w)).mpr (by simpa [φ] using hw), φ.apply_symm_apply w⟩⟩
  have hfin : Module.finrank (ZMod 2) C₁.symplecticSubspace =
      Module.finrank (ZMod 2) C₂.symplecticSubspace := by
    rw [← hsub, LinearEquiv.finrank_map_eq]
  rw [StabilizerCode.numLogicalQubits_def, StabilizerCode.numLogicalQubits_def,
    Fintype.card_congr π, hfin]

theorem LocalCliffordStabilizerEquiv.exists_hammingNorm_eq {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {C₁ : StabilizerCode ι₁} {C₂ : StabilizerCode ι₂}
    (h : LocalCliffordStabilizerEquiv C₁ C₂) {v : ι₁ → ZMod 2 × ZMod 2}
    (hv : v ∈ C₁.symplecticSubspace) :
    ∃ w ∈ C₂.symplecticSubspace, hammingNorm w = hammingNorm v := by
  rcases h with ⟨π, σ, hmap⟩
  refine ⟨fun q₂ ↦ σ (π.symm q₂) (v (π.symm q₂)), (hmap v).mp hv, ?_⟩
  rw [show (fun q₂ ↦ σ (π.symm q₂) (v (π.symm q₂))) = (fun q₁ ↦ σ q₁ (v q₁)) ∘ π.symm from rfl,
    Equiv.hammingNorm_comp]
  exact hammingNorm_comp (fun q₁ ↦ (σ q₁ : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2))
    (fun q₁ ↦ (σ q₁).injective) (fun q₁ ↦ map_zero _)

/-- **Sharp repair of Lemma 4.2**: any Abelian 2BGA code with `a ≠ 0` and `b ≠ 0` is CSS
equivalent to an Abelian 2BGA code with `a' 1 = 1` and `b' 1 = 1`, preserving block support
sizes. -/
theorem abelian2BGA_equiv_one_mem_supp {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {a b : G → ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ a' b' : G → ZMod 2, a' 1 = 1 ∧ b' 1 = 1 ∧
      (supp a').card = (supp a).card ∧ (supp b').card = (supp b).card ∧
      Nonempty (CSSCodeEquiv (abelian2BGACode a b) (abelian2BGACode a' b')) := by
  obtain ⟨gₐ, hgₐ⟩ := Function.ne_iff.mp ha
  obtain ⟨g_b, hg_b⟩ := Function.ne_iff.mp hb
  have ha_one : a gₐ = 1 := (zmod2_cases (a gₐ)).resolve_left hgₐ
  have hb_one : b g_b = 1 := (zmod2_cases (b g_b)).resolve_left hg_b
  let a' : G → ZMod 2 := fun g ↦ a (gₐ * g)
  let b' : G → ZMod 2 := fun g ↦ b (g_b * g)
  let qEquiv : G ⊕ G ≃ G ⊕ G :=
    { toFun
        | Sum.inl j => Sum.inl (gₐ * j)
        | Sum.inr j => Sum.inr (g_b * j)
      invFun
        | Sum.inl j => Sum.inl (gₐ⁻¹ * j)
        | Sum.inr j => Sum.inr (g_b⁻¹ * j)
      left_inv q := by rcases q with j | j <;> simp [← mul_assoc]
      right_inv q := by rcases q with j | j <;> simp [← mul_assoc] }
  have hsubX : (abelian2BGACode a' b').hX.submatrix (Equiv.refl G) qEquiv =
      (abelian2BGACode a b).hX := by
    ext i q
    rcases q with j | j
    · simp only [Matrix.submatrix_apply, Equiv.refl_apply, qEquiv, Equiv.coe_fn_mk,
        hX_abelian2BGACode_inl, groupAlgMatrix_apply, a', _root_.mul_inv_rev]
      congr 1
      calc _ = (gₐ * gₐ⁻¹) * (i * j⁻¹) := by ac_rfl
        _ = i * j⁻¹ := by rw [mul_inv_cancel, one_mul]
    · simp only [Matrix.submatrix_apply, Equiv.refl_apply, qEquiv, Equiv.coe_fn_mk,
        hX_abelian2BGACode_inr, groupAlgMatrix_apply, b', _root_.mul_inv_rev]
      congr 1
      calc _ = (g_b * g_b⁻¹) * (i * j⁻¹) := by ac_rfl
        _ = i * j⁻¹ := by rw [mul_inv_cancel, one_mul]
  have hsubZ : (abelian2BGACode a' b').hZ.submatrix (Equiv.mulLeft (gₐ * g_b)) qEquiv =
      (abelian2BGACode a b).hZ := by
    ext i q
    rcases q with j | j
    · simp only [Matrix.submatrix_apply, Equiv.coe_mulLeft, qEquiv,
        Equiv.coe_fn_mk, hZ_abelian2BGACode_inl, groupAlgMatrix_apply, b', _root_.mul_inv_rev]
      congr 1
      calc _ = (g_b * g_b⁻¹) * (gₐ * gₐ⁻¹) * (j * i⁻¹) := by ac_rfl
        _ = j * i⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    · simp only [Matrix.submatrix_apply, Equiv.coe_mulLeft, qEquiv,
        Equiv.coe_fn_mk, hZ_abelian2BGACode_inr, groupAlgMatrix_apply, a', _root_.mul_inv_rev]
      congr 1
      calc _ = (gₐ * gₐ⁻¹) * (g_b * g_b⁻¹) * (j * i⁻¹) := by ac_rfl
        _ = j * i⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
  refine ⟨a', b', by simpa [a'], by simpa [b'],
    Finset.card_equiv (Equiv.mulLeft gₐ) fun g ↦ by simp [supp, a'],
    Finset.card_equiv (Equiv.mulLeft g_b) fun g ↦ by simp [supp, b'],
    ⟨CSSCodeEquiv.of_submatrix (Equiv.refl G) (Equiv.mulLeft (gₐ * g_b)) qEquiv hsubX hsubZ⟩⟩

private lemma z2_rank_two_of_diag_off {f : Multiplicative (ZMod 2) → ZMod 2}
    (hf1 : f 1 = 1) (hfg : f (Multiplicative.ofAdd (1 : ZMod 2)) = 0)
    (M : Matrix (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2) ⊕ Multiplicative (ZMod 2))
      (ZMod 2))
    (hM' : (∀ i j, M i (Sum.inl j) = f (i * j⁻¹)) ∨
      (∀ i j, M i (Sum.inr j) = f (i * j⁻¹))) : M.rank = 2 := by
  let G := Multiplicative (ZMod 2)
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₁_ne : g₁ ≠ 1 := by decide
  have hG_cases : ∀ x : G, x = 1 ∨ x = g₁ := by decide
  have hcardG : Fintype.card G = 2 := by
    rw [Fintype.card_congr (Multiplicative.toAdd (α := ZMod 2)), ZMod.card]
  have hli_from : ∀ (q₁ qg : G ⊕ G), (∀ x : G, M x q₁ = f (x * 1⁻¹)) →
      (∀ x : G, M x qg = f (x * g₁⁻¹)) → LinearIndependent (ZMod 2) M.row := by
    intro q₁ qg hq₁ hqg
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc1 := congrFun hc q₁
    have hcg := congrFun hc qg
    have hsum : ∀ u : G → ZMod 2, (∑ x : G, u x) = u 1 + u g₁ := fun u ↦ by
      rw [← Finset.sum_pair hg₁_ne.symm]
      exact Finset.sum_congr (by ext x; rcases hG_cases x with rfl | rfl <;> simp) fun _ _ ↦ rfl
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Pi.zero_apply]
      at hc1 hcg
    simp_rw [hq₁] at hc1
    simp_rw [hqg] at hcg
    rw [hsum] at hc1 hcg
    have h11 : (1 : G) * 1⁻¹ = 1 := by simp
    have hg1 : g₁ * 1⁻¹ = g₁ := by simp
    have h1g : (1 : G) * g₁⁻¹ = g₁ := by decide
    have hgg : g₁ * g₁⁻¹ = 1 := by simp
    rw [h11, hg1, hf1, hfg, mul_one, mul_zero, add_zero] at hc1
    rw [h1g, hgg, hfg, hf1, mul_zero, zero_add, mul_one] at hcg
    rcases hG_cases i with rfl | rfl <;> assumption
  have hli : LinearIndependent (ZMod 2) M.row := by
    rcases hM' with hl | hr
    · exact hli_from (Sum.inl 1) (Sum.inl g₁) (fun x ↦ hl x 1) (fun x ↦ hl x g₁)
    · exact hli_from (Sum.inr 1) (Sum.inr g₁) (fun x ↦ hr x 1) (fun x ↦ hr x g₁)
  rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli,
    hcardG]

/-- **Counterexample to literal Lemma 4.2**: on `G = Multiplicative (ZMod 2)` with `a = 1` and
`b = 0`, the Abelian 2BGA code is nontrivial (`a ≠ 0` and `numLogicalQubits = 2`), yet no Abelian
2BGA code on `G` with `a' 1 = 1` and `b' 1 = 1` is locally Clifford or CSS equivalent to it. -/
theorem lemma_4_2_counterexample :
    let a : Multiplicative (ZMod 2) → ZMod 2 := fun _ ↦ 1
    let b : Multiplicative (ZMod 2) → ZMod 2 := 0
    a ≠ 0 ∧
    (abelian2BGACode a b).toStabilizerCode.numLogicalQubits = 2 ∧
    (¬ ∃ a' b' : Multiplicative (ZMod 2) → ZMod 2, a' 1 = 1 ∧ b' 1 = 1 ∧
      LocalCliffordStabilizerEquiv (abelian2BGACode a b).toStabilizerCode
        (abelian2BGACode a' b').toStabilizerCode) ∧
    (¬ ∃ a' b' : Multiplicative (ZMod 2) → ZMod 2, a' 1 = 1 ∧ b' 1 = 1 ∧
      Nonempty (CSSCodeEquiv (abelian2BGACode a b) (abelian2BGACode a' b'))) := by
  classical
  let G := Multiplicative (ZMod 2)
  let a : G → ZMod 2 := fun _ ↦ 1
  let b : G → ZMod 2 := 0
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  have hg₁_ne : g₁ ≠ 1 := by decide
  have hG_cases : ∀ x : G, x = 1 ∨ x = g₁ := by decide
  have hcardG : Fintype.card G = 2 := by
    rw [Fintype.card_congr (Multiplicative.toAdd (α := ZMod 2)), ZMod.card]
  have ha_ne : a ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  have hk_eq : (abelian2BGACode a b).toStabilizerCode.numLogicalQubits = 2 := by
    have hgen : (abelian2BGACode a b).hX.generatedBy =
        Submodule.span (ZMod 2) {(abelian2BGACode a b).hX.row 1} := by
      rw [Matrix.generatedBy_eq_span_rows]
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (by simp))
      rintro _ ⟨i, rfl⟩
      have hrow : (abelian2BGACode a b).hX.row i = (abelian2BGACode a b).hX.row 1 := by
        ext q; rcases q with j | j <;> simp [a, b]
      rw [hrow]; exact Submodule.subset_span rfl
    have hne0 : (abelian2BGACode a b).hX.row 1 ≠ 0 := fun h ↦ by
      have h1 := congrFun h (Sum.inl 1)
      simp [a] at h1
    have hrankX : (abelian2BGACode a b).hX.rank = 1 := by
      rw [← Matrix.finrank_generatedBy, hgen, finrank_span_singleton hne0]
    rw [CSSCode.numLogicalQubits_toStabilizerCode, ← rank_hX_eq_rank_hZ_abelian2BGA,
      card_qubit_abelian2BGA, hcardG, hrankX]
  have hno_lc : ¬ ∃ a' b' : G → ZMod 2, a' 1 = 1 ∧ b' 1 = 1 ∧
      LocalCliffordStabilizerEquiv (abelian2BGACode a b).toStabilizerCode
        (abelian2BGACode a' b').toStabilizerCode := by
    rintro ⟨a', b', ha'1, hb'1, hlc⟩
    have hk' : (abelian2BGACode a' b').toStabilizerCode.numLogicalQubits = 2 :=
      hlc.numLogicalQubits_eq.symm.trans hk_eq
    let v₀ : G ⊕ G → ZMod 2 × ZMod 2 := fun q ↦ ((abelian2BGACode a b).hX 1 q, 0)
    have hv₀_mem : v₀ ∈ (abelian2BGACode a b).toStabilizerCode.symplecticSubspace := by
      rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff]
      exact ⟨(abelian2BGACode a b).hX.row_mem_generatedBy 1,
        (abelian2BGACode a b).hZ.generatedBy.zero_mem⟩
    have hv₀_wt : hammingNorm v₀ = 2 := by
      have hfilter : (Finset.univ.filter fun q : G ⊕ G ↦ v₀ q ≠ 0) =
          {Sum.inl 1, Sum.inl g₁} := by
        ext q; rcases q with j | j
        · rcases hG_cases j with rfl | rfl <;> simp [v₀, a, hg₁_ne]
        · simp [v₀, b]
      simp only [hammingNorm, hfilter]
      exact Finset.card_pair (fun h ↦ hg₁_ne (Sum.inl.inj h).symm)
    obtain ⟨w, hw_mem, hw_wt⟩ := hlc.exists_hammingNorm_eq hv₀_mem
    rw [hv₀_wt] at hw_wt
    rcases zmod2_cases (a' g₁) with ha'g | ha'g <;> rcases zmod2_cases (b' g₁) with hb'g | hb'g
    · have hrank := z2_rank_two_of_diag_off ha'1 ha'g (abelian2BGACode a' b').hX
        (Or.inl fun i j ↦ by simp)
      rw [CSSCode.numLogicalQubits_toStabilizerCode, ← rank_hX_eq_rank_hZ_abelian2BGA,
        card_qubit_abelian2BGA, hcardG, hrank] at hk'; omega
    · have hrank := z2_rank_two_of_diag_off ha'1 ha'g (abelian2BGACode a' b').hX
        (Or.inl fun i j ↦ by simp)
      rw [CSSCode.numLogicalQubits_toStabilizerCode, ← rank_hX_eq_rank_hZ_abelian2BGA,
        card_qubit_abelian2BGA, hcardG, hrank] at hk'; omega
    · have hrank := z2_rank_two_of_diag_off hb'1 hb'g (abelian2BGACode a' b').hX
        (Or.inr fun i j ↦ by simp)
      rw [CSSCode.numLogicalQubits_toStabilizerCode, ← rank_hX_eq_rank_hZ_abelian2BGA,
        card_qubit_abelian2BGA, hcardG, hrank] at hk'; omega
    · have ha'all : ∀ g : G, a' g = 1 := fun g ↦ by rcases hG_cases g with rfl | rfl <;> assumption
      have hb'all : ∀ g : G, b' g = 1 := fun g ↦ by rcases hG_cases g with rfl | rfl <;> assumption
      have hconst : ∀ M : Matrix G (G ⊕ G) (ZMod 2), (∀ i q, M i q = 1) →
          ∀ v ∈ M.generatedBy, v = 0 ∨ v = fun _ ↦ 1 := fun M hM v hv ↦ by
        obtain ⟨c, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
        rcases zmod2_cases (∑ i : G, c i) with hs | hs
        · left; ext q; simp [Matrix.vecMul, dotProduct, hM, hs]
        · right; ext q; simp [Matrix.vecMul, dotProduct, hM, hs]
      rw [CSSCode.mem_symplecticSubspace_toStabilizerCode_iff] at hw_mem
      have hx_c := hconst (abelian2BGACode a' b').hX
        (fun i q ↦ by rcases q with j | j <;> simp [ha'all, hb'all]) _ hw_mem.1
      have hz_c := hconst (abelian2BGACode a' b').hZ
        (fun i q ↦ by rcases q with j | j <;> simp [ha'all, hb'all]) _ hw_mem.2
      have hwt4 : ∀ {f : G ⊕ G → ZMod 2 × ZMod 2}, (∀ q, f q ≠ 0) → hammingNorm f = 4 := by
        intro f hf
        have hall : (Finset.univ.filter fun q : G ⊕ G ↦ f q ≠ 0) = Finset.univ := by
          ext q; simp [hf q]
        simp only [hammingNorm, hall, Finset.card_univ, card_qubit_abelian2BGA, hcardG]
      rcases hx_c with hx0 | hx1 <;> rcases hz_c with hz0 | hz1
      · have hw0 : w = 0 := by ext q <;> [exact congrFun hx0 q; exact congrFun hz0 q]
        rw [hw0, hammingNorm_zero] at hw_wt; omega
      · have h := hwt4 (f := w) fun q ↦ by simp [Prod.ext_iff, congrFun hz1 q]
        omega
      · have h := hwt4 (f := w) fun q ↦ by simp [Prod.ext_iff, congrFun hx1 q]
        omega
      · have h := hwt4 (f := w) fun q ↦ by simp [Prod.ext_iff, congrFun hx1 q]
        omega
  refine ⟨ha_ne, hk_eq, hno_lc, fun ⟨a', b', ha'1, hb'1, ⟨e⟩⟩ ↦
    hno_lc ⟨a', b', ha'1, hb'1, LocalCliffordStabilizerEquiv.of_cssCodeEquiv e⟩⟩

end Equivalence

/-! ### 4. Homomorphism $\Psi$, coset reduction (Lemma 4.3), sublattice, and locality (Lemma 4.4) -/

section HomomorphismAndLocality

section PsiSetup

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Dimension $D = |( \mathrm{supp}(a) \setminus \{1\} )| + |( \mathrm{supp}(b) \setminus \{1\} )|$
for the homomorphism $\Psi : \mathbb{Z}^D \to G$. -/
abbrev suppDim (a b : G → ZMod 2) : ℕ :=
  ((supp a).erase 1).card + ((supp b).erase 1).card

/-- Generators $g_{a_1}, \dots, g_{a_r}, g_{b_1}, \dots, g_{b_s} \in G$ indexing the domain of
$\Psi$. -/
def psiGens (a b : G → ZMod 2) : Fin (suppDim a b) → G :=
  Fin.addCases
    (fun i ↦ ((Finset.equivFin ((supp a).erase 1)).symm i : G))
    (fun j ↦ ((Finset.equivFin ((supp b).erase 1)).symm j : G))

/-- The group homomorphism $\Psi : \mathbb{Z}^D \to \mathrm{Additive}(G)$ sending standard basis
vectors to `psiGens a b`. -/
def psiHom (a b : G → ZMod 2) : (Fin (suppDim a b) → ℤ) →+ Additive G where
  toFun k := Additive.ofMul (∏ i : Fin (suppDim a b), psiGens a b i ^ k i)
  map_zero' := by simp
  map_add' k₁ k₂ := by
    have hprod : (∏ i : Fin (suppDim a b), psiGens a b i ^ (k₁ i + k₂ i)) =
        (∏ i, psiGens a b i ^ k₁ i) * (∏ i, psiGens a b i ^ k₂ i) := by
      simp_rw [_root_.zpow_add, Finset.prod_mul_distrib]
    exact congrArg Additive.ofMul hprod

@[simp] theorem psiHom_apply (a b : G → ZMod 2) (k : Fin (suppDim a b) → ℤ) :
    psiHom a b k = Additive.ofMul (∏ i : Fin (suppDim a b), psiGens a b i ^ k i) := by rfl

theorem psiHom_single_one (a b : G → ZMod 2) (i : Fin (suppDim a b)) :
    psiHom a b (Pi.single i (1 : ℤ)) = Additive.ofMul (psiGens a b i) := by
  rw [psiHom_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact (h (mem_univ i)).elim

/-- Subgroup $H = \mathrm{im}(\Psi) \le G$ generated by the non-identity support elements of
`a` and `b`. -/
def psiSubgroup (a b : G → ZMod 2) : Subgroup G where
  carrier := {g : G | Additive.ofMul g ∈ (psiHom a b).range}
  mul_mem' hx hy := (psiHom a b).range.add_mem hx hy
  one_mem' := (psiHom a b).range.zero_mem
  inv_mem' hx := (psiHom a b).range.neg_mem hx

@[simp, grind =] theorem mem_psiSubgroup_iff {a b : G → ZMod 2} {g : G} :
    g ∈ psiSubgroup a b ↔ Additive.ofMul g ∈ (psiHom a b).range := by rfl

theorem mem_psiSubgroup_iff_exists_fin (a b : G → ZMod 2) (g : G) :
    g ∈ psiSubgroup a b ↔
      ∃ k : Fin (suppDim a b) → Fin (Fintype.card G),
        (∏ i : Fin (suppDim a b), psiGens a b i ^ (k i : ℕ)) = g := by
  rw [mem_psiSubgroup_iff, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨k, hk⟩
    have hn : 0 < Fintype.card G := Fintype.card_pos
    refine ⟨fun i ↦ ⟨(k i % (Fintype.card G : ℤ)).toNat, ?_⟩, ?_⟩
    · have hlt := Int.emod_lt_of_pos (k i) (Int.natCast_pos.mpr hn)
      have hnn := Int.emod_nonneg (k i) (Int.natCast_ne_zero.mpr hn.ne')
      omega
    · have hk_eq : (∏ i, psiGens a b i ^ ((k i % (Fintype.card G : ℤ)).toNat)) =
          ∏ i, psiGens a b i ^ k i := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hnn := Int.emod_nonneg (k i) (Int.natCast_ne_zero.mpr hn.ne')
        have hdiv : k i = (Fintype.card G : ℤ) * (k i / (Fintype.card G : ℤ)) +
            ((k i % (Fintype.card G : ℤ)).toNat : ℤ) := by
          rw [Int.toNat_of_nonneg hnn, Int.mul_ediv_add_emod]
        conv_rhs => rw [hdiv, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, pow_card_eq_one,
          _root_.one_zpow, one_mul, zpow_natCast]
      rw [hk_eq]
      exact congrArg Additive.toMul hk
  · rintro ⟨k, hk⟩
    refine ⟨fun i ↦ (k i : ℤ), ?_⟩
    simp only [psiHom_apply, zpow_natCast]
    exact congrArg Additive.ofMul hk

/-- Computable decidable membership in `psiSubgroup a b` over a finite abelian group `G`. -/
instance instDecidablePredMemPsiSubgroup (a b : G → ZMod 2) :
    DecidablePred (· ∈ psiSubgroup a b) := fun g ↦
  decidable_of_iff
    (∃ k : Fin (suppDim a b) → Fin (Fintype.card G),
      (∏ i : Fin (suppDim a b), psiGens a b i ^ (k i : ℕ)) = g)
    (mem_psiSubgroup_iff_exists_fin a b g).symm

/-- Restriction of `a` to the subgroup `psiSubgroup a b`. -/
def restrictA (a b : G → ZMod 2) : psiSubgroup a b → ZMod 2 := fun g ↦ a g.1

/-- Restriction of `b` to the subgroup `psiSubgroup a b`. -/
def restrictB (a b : G → ZMod 2) : psiSubgroup a b → ZMod 2 := fun g ↦ b g.1

@[simp] theorem restrictA_apply (a b : G → ZMod 2) (g : psiSubgroup a b) :
    restrictA a b g = a g.1 := by rfl

@[simp] theorem restrictB_apply (a b : G → ZMod 2) (g : psiSubgroup a b) :
    restrictB a b g = b g.1 := by rfl

/-- Corestriction of $\Psi$ to a surjective homomorphism onto `Additive (psiSubgroup a b)`. -/
def psiHomSub (a b : G → ZMod 2) : (Fin (suppDim a b) → ℤ) →+ Additive (psiSubgroup a b) where
  toFun k := Additive.ofMul ⟨∏ i : Fin (suppDim a b), psiGens a b i ^ k i,
    mem_psiSubgroup_iff.mpr ⟨k, rfl⟩⟩
  map_zero' := by ext; simp
  map_add' k₁ k₂ := by
    apply Additive.toMul.injective
    ext
    simp only [toMul_add, toMul_ofMul, Subgroup.coe_mul, Pi.add_apply]
    simp_rw [_root_.zpow_add, Finset.prod_mul_distrib]

@[simp] theorem psiHomSub_apply (a b : G → ZMod 2) (k : Fin (suppDim a b) → ℤ) :
    ((Additive.toMul (psiHomSub a b k) : psiSubgroup a b) : G) =
      ∏ i : Fin (suppDim a b), psiGens a b i ^ k i := by rfl

/-- `psiHomSub a b` is surjective onto `Additive (psiSubgroup a b)`. -/
theorem psiHomSub_surjective (a b : G → ZMod 2) : Function.Surjective (psiHomSub a b) := by
  intro y
  obtain ⟨k, hk⟩ := mem_psiSubgroup_iff.mp (Additive.toMul y).2
  refine ⟨k, Additive.toMul.injective (Subtype.ext ?_)⟩
  simpa using congrArg Additive.toMul hk

theorem supp_subset_psiSubgroup_left (a b : G → ZMod 2) :
    (supp a : Set G) ⊆ (psiSubgroup a b : Set G) := by
  intro g hg
  by_cases hg1 : g = 1
  · subst hg1; exact (psiSubgroup a b).one_mem
  · have hmem : g ∈ (supp a).erase 1 := Finset.mem_erase.mpr ⟨hg1, hg⟩
    let i : Fin ((supp a).erase 1).card := Finset.equivFin ((supp a).erase 1) ⟨g, hmem⟩
    refine mem_psiSubgroup_iff.mpr ⟨Pi.single (Fin.castAdd _ i) 1, ?_⟩
    rw [psiHom_single_one]
    simp [psiGens, Fin.addCases_left, i]

theorem supp_subset_psiSubgroup_right (a b : G → ZMod 2) :
    (supp b : Set G) ⊆ (psiSubgroup a b : Set G) := by
  intro g hg
  by_cases hg1 : g = 1
  · subst hg1; exact (psiSubgroup a b).one_mem
  · have hmem : g ∈ (supp b).erase 1 := Finset.mem_erase.mpr ⟨hg1, hg⟩
    let j : Fin ((supp b).erase 1).card := Finset.equivFin ((supp b).erase 1) ⟨g, hmem⟩
    refine mem_psiSubgroup_iff.mpr ⟨Pi.single (Fin.natAdd _ j) 1, ?_⟩
    rw [psiHom_single_one]
    simp [psiGens, Fin.addCases_right, j]

theorem card_supp_restrictA (a b : G → ZMod 2) :
    (supp (restrictA a b)).card = (supp a).card := by
  refine Finset.card_bij (fun g _ ↦ g.1) (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun g hg ↦ ⟨⟨g, supp_subset_psiSubgroup_left a b hg⟩, by simpa [supp] using hg, rfl⟩)
  simpa [supp] using hg

theorem card_supp_restrictB (a b : G → ZMod 2) :
    (supp (restrictB a b)).card = (supp b).card := by
  refine Finset.card_bij (fun g _ ↦ g.1) (fun g hg ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun g hg ↦ ⟨⟨g, supp_subset_psiSubgroup_right a b hg⟩, by simpa [supp] using hg, rfl⟩)
  simpa [supp] using hg

theorem card_supp_add_eq_suppDim_add_two {a b : G → ZMod 2} (ha1 : a 1 = 1) (hb1 : b 1 = 1) :
    (supp a).card + (supp b).card = suppDim a b + 2 := by
  have ha := Finset.card_erase_add_one (show (1 : G) ∈ supp a by simp [ha1])
  have hb := Finset.card_erase_add_one (show (1 : G) ∈ supp b by simp [hb1])
  rw [suppDim]; omega

/-- **Lemma 4.3 (coset direct-sum reduction)**: `abelian2BGACode a b` is CSS equivalent to the
`[G : psiSubgroup a b]`-fold block replication of `abelian2BGACode (restrictA a b) (restrictB a b)`.
-/
theorem abelian2BGA_equiv_replicate_subgroup (a b : G → ZMod 2) :
    Nonempty (CSSCodeEquiv (abelian2BGACode a b)
      ((abelian2BGACode (restrictA a b) (restrictB a b)).replicate (G ⧸ psiSubgroup a b))) ∧
    (abelian2BGACode a b).toStabilizerCode.numLogicalQubits =
      Fintype.card (G ⧸ psiSubgroup a b) *
        (abelian2BGACode (restrictA a b) (restrictB a b)).toStabilizerCode.numLogicalQubits ∧
    (abelian2BGACode a b).toStabilizerCode.minDist =
      (abelian2BGACode (restrictA a b) (restrictB a b)).toStabilizerCode.minDist ∧
    (supp (restrictA a b)).card = (supp a).card ∧
    (supp (restrictB a b)).card = (supp b).card := by
  let H := psiSubgroup a b
  let C₀ := abelian2BGACode (restrictA a b) (restrictB a b)
  let CRep := C₀.replicate (G ⧸ H)
  let cosetSplit : G ≃ (G ⧸ H) × H :=
    { toFun := fun g ↦ ((g : G ⧸ H), ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g,
        QuotientGroup.eq.mp (Quotient.out_eq (g : G ⧸ H))⟩)
      invFun := fun p ↦ Quotient.out p.1 * p.2.1
      left_inv := fun g ↦ by simp
      right_inv := fun ⟨q, h⟩ ↦ by
        have hq : ((Quotient.out q * h.1 : G) : G ⧸ H) = q := by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr h.2, mul_one]
          simp
        ext
        · exact hq
        · simp only [hq, inv_mul_cancel_left] }
  let qEquiv : G ⊕ G ≃ (G ⧸ H) × (H ⊕ H) :=
    { toFun
        | Sum.inl j => ((cosetSplit j).1, Sum.inl (cosetSplit j).2)
        | Sum.inr j => ((cosetSplit j).1, Sum.inr (cosetSplit j).2)
      invFun
        | (q, Sum.inl h) => Sum.inl (cosetSplit.symm (q, h))
        | (q, Sum.inr h) => Sum.inr (cosetSplit.symm (q, h))
      left_inv q := by rcases q with j | j <;> simp
      right_inv p := by rcases p with ⟨q, h | h⟩ <;> simp }
  have hcoset_eq : ∀ (c : G → ZMod 2), ((supp c : Set G) ⊆ (H : Set G)) →
      ∀ (x y : G),
        (if (cosetSplit x).1 = (cosetSplit y).1 then
          c ((cosetSplit x).2.1 * (cosetSplit y).2.1⁻¹) else 0) = c (x * y⁻¹) := by
    intro c hc x y
    by_cases hq : (cosetSplit x).1 = (cosetSplit y).1
    · have hq' : (x : G ⧸ H) = (y : G ⧸ H) := hq
      simp only [hq, ↓reduceIte]
      congr 1
      calc (cosetSplit x).2.1 * (cosetSplit y).2.1⁻¹
          = (Quotient.out (x : G ⧸ H))⁻¹ * x * ((Quotient.out (y : G ⧸ H))⁻¹ * y)⁻¹ := rfl
        _ = ((Quotient.out (x : G ⧸ H))⁻¹ * Quotient.out (y : G ⧸ H)) * (x * y⁻¹) := by
            rw [_root_.mul_inv_rev, inv_inv]; ac_rfl
        _ = x * y⁻¹ := by rw [hq', inv_mul_cancel, one_mul]
    · simp only [hq, ↓reduceIte]
      symm; by_contra hnz
      have hmem : x * y⁻¹ ∈ H := hc (mem_supp_iff.mpr hnz)
      have hq' : (x : G ⧸ H) = (y : G ⧸ H) := by
        rw [QuotientGroup.eq]; simpa [mul_comm] using H.inv_mem hmem
      exact hq hq'
  have hsubX : CRep.hX.submatrix cosetSplit qEquiv = (abelian2BGACode a b).hX := by
    ext i q
    simp only [CRep, CSSCode.hX_replicate, Matrix.submatrix_apply, Matrix.of_apply]
    rcases q with j | j
    · simpa [qEquiv, C₀] using hcoset_eq a (supp_subset_psiSubgroup_left a b) i j
    · simpa [qEquiv, C₀] using hcoset_eq b (supp_subset_psiSubgroup_right a b) i j
  have hsubZ : CRep.hZ.submatrix cosetSplit qEquiv = (abelian2BGACode a b).hZ := by
    ext i q
    simp only [CRep, CSSCode.hZ_replicate, Matrix.submatrix_apply, Matrix.of_apply]
    rcases q with j | j
    · simp only [qEquiv, Equiv.coe_fn_mk, eq_comm (a := (cosetSplit i).1), C₀,
        hZ_abelian2BGACode_inl, groupAlgMatrix_apply, restrictB_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv]
      exact hcoset_eq b (supp_subset_psiSubgroup_right a b) j i
    · simp only [qEquiv, Equiv.coe_fn_mk, eq_comm (a := (cosetSplit i).1), C₀,
        hZ_abelian2BGACode_inr, groupAlgMatrix_apply, restrictA_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv]
      exact hcoset_eq a (supp_subset_psiSubgroup_left a b) j i
  let e := CSSCodeEquiv.of_submatrix cosetSplit cosetSplit qEquiv hsubX hsubZ
  refine ⟨⟨e⟩, ?_, ?_, card_supp_restrictA a b, card_supp_restrictB a b⟩
  · rw [e.numLogicalQubits_eq, C₀.numLogicalQubits_replicate (G ⧸ H)]
  · rw [e.minDist_eq, C₀.minDist_replicate (G ⧸ H)]

/-- Canonical $\mathbb{Z}$-linear embedding of $\mathbb{Z}^D$ into `EuclideanSpace ℝ (Fin D)`. -/
def zLatticeLinearMap (D : ℕ) : (Fin D → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin D) where
  toFun := MeasureTheory.zLatticeVec
  map_add' _ _ := MeasureTheory.zLatticeVec_add _ _
  map_smul' c k := by ext i; simp

@[simp] theorem zLatticeLinearMap_apply (D : ℕ) (k : Fin D → ℤ) :
    zLatticeLinearMap D k = MeasureTheory.zLatticeVec k := by rfl

/-- The kernel sublattice $\Lambda = \ker \Psi \le \mathbb{Z}^D \subset \mathbb{R}^D$. -/
def kerPsiLattice (a b : G → ZMod 2) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (suppDim a b))) :=
  Submodule.map (zLatticeLinearMap (suppDim a b)) (LinearMap.ker (psiHomSub a b).toIntLinearMap)

theorem mem_kerPsiLattice_iff {a b : G → ZMod 2}
    {x : EuclideanSpace ℝ (Fin (suppDim a b))} :
    x ∈ kerPsiLattice a b ↔
      ∃ k : Fin (suppDim a b) → ℤ, psiHomSub a b k = 0 ∧ MeasureTheory.zLatticeVec k = x := by
  simp only [kerPsiLattice, Submodule.mem_map]
  exact exists_congr fun _ ↦ Iff.rfl

theorem kerPsiLattice_le_zLattice (a b : G → ZMod 2) :
    (kerPsiLattice a b).toAddSubgroup ≤ MeasureTheory.zLattice (suppDim a b) := by
  intro x hx
  rcases mem_kerPsiLattice_iff.mp hx with ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

instance instDiscreteTopology_kerPsiLattice (a b : G → ZMod 2) :
    DiscreteTopology (kerPsiLattice a b) := by
  refine ZLattice.discreteTopology_of_norm_sq_mem_int_mul (c := 1) zero_lt_one fun x hx ↦ ?_
  rcases mem_kerPsiLattice_iff.mp hx with ⟨k, _, rfl⟩
  refine ⟨∑ i : Fin (suppDim a b), k i ^ 2, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]
  simp [MeasureTheory.zLatticeVec_apply]

instance instIsZLattice_kerPsiLattice (a b : G → ZMod 2) :
    IsZLattice ℝ (kerPsiLattice a b) := by
  refine ⟨Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
  let m : ℕ := Fintype.card (psiSubgroup a b)
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hsingle : ∀ i : Fin (suppDim a b),
      EuclideanSpace.single i (1 : ℝ) ∈
        Submodule.span ℝ (kerPsiLattice a b : Set (EuclideanSpace ℝ (Fin (suppDim a b)))) := by
    intro i
    have hker : (m : ℤ) • Pi.single i (1 : ℤ) ∈ (psiHomSub a b).ker := by
      rw [AddMonoidHom.mem_ker, map_zsmul]
      apply Additive.toMul.injective
      change (Additive.toMul (psiHomSub a b (Pi.single i (1 : ℤ)))) ^ (m : ℤ) = 1
      rw [zpow_natCast, pow_card_eq_one]
    have hmem : MeasureTheory.zLatticeVec ((m : ℤ) • Pi.single i (1 : ℤ)) ∈ kerPsiLattice a b :=
      mem_kerPsiLattice_iff.mpr ⟨_, hker, rfl⟩
    have hvec : MeasureTheory.zLatticeVec ((m : ℤ) • Pi.single i (1 : ℤ)) =
        (m : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
      ext j; by_cases hj : j = i <;> simp [EuclideanSpace.single, hj]
    rw [hvec] at hmem
    have hspan := Submodule.smul_mem _ (m : ℝ)⁻¹ (Submodule.subset_span hmem)
    rwa [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at hspan
  have hx_eq : x = ∑ i : Fin (suppDim a b), x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  rw [hx_eq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (x i) (hsingle i)

private def kerPsiQuotMkHom (a b : G → ZMod 2) :
    (Fin (suppDim a b) → ℤ) →+
      (MeasureTheory.zLattice (suppDim a b)).map
        (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup) where
  toFun k := ⟨QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup
      (MeasureTheory.zLatticeVec k),
    ⟨MeasureTheory.zLatticeVec k, ⟨k, rfl⟩, rfl⟩⟩
  map_zero' := Subtype.ext (by simp)
  map_add' k₁ k₂ := Subtype.ext (by simp [MeasureTheory.zLatticeVec_add])

private lemma kerPsiQuotMkHom_surjective (a b : G → ZMod 2) :
    Function.Surjective (kerPsiQuotMkHom a b) := by
  rintro ⟨_, v, ⟨k, rfl⟩, hv⟩
  exact ⟨k, Subtype.ext hv⟩

private lemma kerPsiQuotMkHom_ker (a b : G → ZMod 2) :
    (kerPsiQuotMkHom a b).ker = (psiHomSub a b).ker := by
  ext k
  simp only [AddMonoidHom.mem_ker, kerPsiQuotMkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Subtype.ext_iff, AddSubgroup.coe_zero, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  change MeasureTheory.zLatticeVec k ∈ kerPsiLattice a b ↔ _
  rw [mem_kerPsiLattice_iff]
  exact ⟨fun ⟨k', hk', hkk'⟩ ↦ MeasureTheory.zLatticeVec_injective _ hkk' ▸ hk',
    fun hk ↦ ⟨k, hk, rfl⟩⟩

/-- Canonical additive isomorphism $\mathbb{Z}^D / \ker \Psi \simeq^+ \mathrm{Additive}(H)$
identifying the lattice quotient vertices with the subgroup $H = \mathrm{im}(\Psi) \le G$. -/
def kerPsiQuotEquiv (a b : G → ZMod 2) :
    (MeasureTheory.zLattice (suppDim a b)).map
        (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup) ≃+
      Additive (psiSubgroup a b) :=
  (QuotientAddGroup.quotientKerEquivOfSurjective (kerPsiQuotMkHom a b)
    (kerPsiQuotMkHom_surjective a b)).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (kerPsiQuotMkHom_ker a b)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective (psiHomSub a b) (psiHomSub_surjective a b)))

private lemma kerPsiQuotEquiv_mk_zLatticeVec (a b : G → ZMod 2) (k : Fin (suppDim a b) → ℤ) :
    kerPsiQuotEquiv a b (kerPsiQuotMkHom a b k) = psiHomSub a b k := by
  rw [kerPsiQuotEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply]
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective (kerPsiQuotMkHom a b)
      (kerPsiQuotMkHom_surjective a b)).symm (kerPsiQuotMkHom a b k) =
      QuotientAddGroup.mk k := by
    apply (QuotientAddGroup.quotientKerEquivOfSurjective (kerPsiQuotMkHom a b)
      (kerPsiQuotMkHom_surjective a b)).injective
    rw [AddEquiv.apply_symm_apply]; rfl
  rw [h1, QuotientAddGroup.quotientAddEquivOfEq_mk]; rfl

theorem val_kerPsiQuotEquiv_symm_psiHomSub (a b : G → ZMod 2) (k : Fin (suppDim a b) → ℤ) :
    ((kerPsiQuotEquiv a b).symm (psiHomSub a b k) :
        EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) =
      QuotientAddGroup.mk (MeasureTheory.zLatticeVec k) := by
  have h := congrArg (kerPsiQuotEquiv a b).symm (kerPsiQuotEquiv_mk_zLatticeVec a b k)
  rw [AddEquiv.symm_apply_apply] at h
  exact congrArg Subtype.val h.symm

/-- The index of `kerPsiLattice a b` in `zLattice (suppDim a b)` equals
`Fintype.card (psiSubgroup a b)`. -/
theorem natCard_kerPsiQuot (a b : G → ZMod 2) :
    Nat.card ((MeasureTheory.zLattice (suppDim a b)).map
        (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup)) =
      Fintype.card (psiSubgroup a b) := by
  rw [Nat.card_congr (kerPsiQuotEquiv a b).toEquiv, Nat.card_congr Additive.toMul,
    Nat.card_eq_fintype_card]

/-- Placement of physical qubits of `abelian2BGACode (restrictA a b) (restrictB a b)` at vertices
of $\mathbb{Z}^D / \ker \Psi$ (`2` qubits per vertex). -/
def abelian2BGAQubitVertex (a b : G → ZMod 2) (q : psiSubgroup a b ⊕ psiSubgroup a b) :
    EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup :=
  match q with
  | Sum.inl g => ((kerPsiQuotEquiv a b).symm (Additive.ofMul g) :
      EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup)
  | Sum.inr g => ((kerPsiQuotEquiv a b).symm (Additive.ofMul g) :
      EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup)

@[simp] theorem abelian2BGAQubitVertex_inl (a b : G → ZMod 2) (g : psiSubgroup a b) :
    abelian2BGAQubitVertex a b (Sum.inl g) =
      ((kerPsiQuotEquiv a b).symm (Additive.ofMul g) :
        EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) := by rfl

@[simp] theorem abelian2BGAQubitVertex_inr (a b : G → ZMod 2) (g : psiSubgroup a b) :
    abelian2BGAQubitVertex a b (Sum.inr g) =
      ((kerPsiQuotEquiv a b).symm (Additive.ofMul g) :
        EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) := by rfl

theorem abelian2BGAQubitVertex_mem (a b : G → ZMod 2) (q : psiSubgroup a b ⊕ psiSubgroup a b) :
    abelian2BGAQubitVertex a b q ∈
      (MeasureTheory.zLattice (suppDim a b)).map
        (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup) := by
  rcases q with g | g <;> exact ((kerPsiQuotEquiv a b).symm (Additive.ofMul g)).2

/-- Every vertex of $\mathbb{Z}^D / \ker \Psi$ has a fiber of cardinality `2` under
`abelian2BGAQubitVertex`. -/
theorem card_fiber_abelian2BGAQubitVertex (a b : G → ZMod 2)
    {v : EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup}
    (hv : v ∈ (MeasureTheory.zLattice (suppDim a b)).map
      (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup)) :
    Nat.card {q : psiSubgroup a b ⊕ psiSubgroup a b // abelian2BGAQubitVertex a b q = v} = 2 := by
  let g₀ : psiSubgroup a b := Additive.toMul (kerPsiQuotEquiv a b ⟨v, hv⟩)
  have hmem : ∀ g : psiSubgroup a b,
      ((kerPsiQuotEquiv a b).symm (Additive.ofMul g) :
        EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) = v ↔
      g = g₀ := fun g ↦
    ⟨fun h ↦ congrArg Additive.toMul ((kerPsiQuotEquiv a b).symm_apply_eq.mp (Subtype.ext h)),
      by rintro rfl; exact congrArg Subtype.val ((kerPsiQuotEquiv a b).symm_apply_apply ⟨v, hv⟩)⟩
  let e : {q : psiSubgroup a b ⊕ psiSubgroup a b // abelian2BGAQubitVertex a b q = v} ≃ Bool :=
    { toFun := fun q ↦ match q.1 with | Sum.inl _ => true | Sum.inr _ => false
      invFun := fun
        | true => ⟨Sum.inl g₀, (hmem g₀).mpr rfl⟩
        | false => ⟨Sum.inr g₀, (hmem g₀).mpr rfl⟩
      left_inv := fun ⟨q, hq⟩ ↦ by
        rcases q with g | g
        · have hg := (hmem g).mp (by simpa using hq); subst hg; rfl
        · have hg := (hmem g).mp (by simpa using hq); subst hg; rfl
      right_inv := fun b ↦ by cases b <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `Finset.card` version of `card_fiber_abelian2BGAQubitVertex` for any decidable equality
predicate on fibers. -/
theorem finsetCard_fiber_abelian2BGAQubitVertex (a b : G → ZMod 2)
    {v : EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup}
    (hv : v ∈ (MeasureTheory.zLattice (suppDim a b)).map
      (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup))
    [DecidablePred fun q : psiSubgroup a b ⊕ psiSubgroup a b ↦ abelian2BGAQubitVertex a b q = v] :
    (Finset.univ.filter fun q ↦ abelian2BGAQubitVertex a b q = v).card = 2 := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact card_fiber_abelian2BGAQubitVertex a b hv

private lemma dist_mk_single_le_one {D : ℕ} (Λ : AddSubgroup (EuclideanSpace ℝ (Fin D)))
    (i : Fin D) :
    ‖(QuotientAddGroup.mk (MeasureTheory.zLatticeVec (Pi.single i (1 : ℤ))) :
      EuclideanSpace ℝ (Fin D) ⧸ Λ)‖ ≤ 1 := by
  refine (QuotientAddGroup.norm_mk_le_norm).trans ?_
  rw [MeasureTheory.zLatticeVec_single_one]
  simp [EuclideanSpace.single]

private lemma closedBall_of_diff_single (a b : G → ZMod 2)
    (q : psiSubgroup a b ⊕ psiSubgroup a b) (i j : psiSubgroup a b)
    (hq : q = Sum.inl j ∨ q = Sum.inr j)
    (hs : j = i ∨ ∃ d : Fin (suppDim a b),
      Additive.ofMul j - Additive.ofMul i = -(psiHomSub a b (Pi.single d (1 : ℤ))) ∨
      Additive.ofMul j - Additive.ofMul i = psiHomSub a b (Pi.single d (1 : ℤ))) :
    abelian2BGAQubitVertex a b q ∈ Metric.closedBall
      ((kerPsiQuotEquiv a b).symm (Additive.ofMul i) :
        EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) 1 := by
  have hv : abelian2BGAQubitVertex a b q =
      ((kerPsiQuotEquiv a b).symm (Additive.ofMul j) :
        EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) := by
    rcases hq with rfl | rfl <;> simp
  rw [hv, Metric.mem_closedBall, dist_eq_norm]
  rcases hs with rfl | ⟨d, hd | hd⟩
  · simp
  · have hq : ((kerPsiQuotEquiv a b).symm (Additive.ofMul j) :
          EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) -
        ((kerPsiQuotEquiv a b).symm (Additive.ofMul i) : _) =
        -(QuotientAddGroup.mk (MeasureTheory.zLatticeVec (Pi.single d (1 : ℤ))) :
          EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) := by
      rw [← AddSubgroup.coe_sub, ← map_sub, hd, map_neg, AddSubgroup.coe_neg,
        val_kerPsiQuotEquiv_symm_psiHomSub]
    rw [hq, norm_neg]
    exact dist_mk_single_le_one _ d
  · have hq : ((kerPsiQuotEquiv a b).symm (Additive.ofMul j) :
          EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) -
        ((kerPsiQuotEquiv a b).symm (Additive.ofMul i) : _) =
        (QuotientAddGroup.mk (MeasureTheory.zLatticeVec (Pi.single d (1 : ℤ))) :
          EuclideanSpace ℝ (Fin (suppDim a b)) ⧸ (kerPsiLattice a b).toAddSubgroup) := by
      rw [← AddSubgroup.coe_sub, ← map_sub, hd, val_kerPsiQuotEquiv_symm_psiHomSub]
    rw [hq]
    exact dist_mk_single_le_one _ d

/-- **Lemma 4.4 (`lem:geometric locality`)**: under `abelian2BGAQubitVertex`, every vertex of
$\mathbb{Z}^D / \ker \Psi$ hosts `2` qubits and the support of every stabilizer generator of
`abelian2BGACode (restrictA a b) (restrictB a b)` lies inside a closed ball of radius `1`. -/
theorem abelian2BGA_subgroup_geometrically_local (a b : G → ZMod 2) :
    (∀ q, abelian2BGAQubitVertex a b q ∈
      (MeasureTheory.zLattice (suppDim a b)).map
        (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup)) ∧
    (∀ v ∈ (MeasureTheory.zLattice (suppDim a b)).map
      (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup),
      Nat.card {q : psiSubgroup a b ⊕ psiSubgroup a b // abelian2BGAQubitVertex a b q = v} = 2) ∧
    (∀ P ∈ abelian2BGAGen (restrictA a b) (restrictB a b),
      ∃ c ∈ (MeasureTheory.zLattice (suppDim a b)).map
        (QuotientAddGroup.mk' (kerPsiLattice a b).toAddSubgroup),
        ∀ q ∈ P.support, abelian2BGAQubitVertex a b q ∈ Metric.closedBall c 1) := by
  refine ⟨abelian2BGAQubitVertex_mem a b, fun _ hv ↦ card_fiber_abelian2BGAQubitVertex a b hv,
    fun P hP ↦ ?_⟩
  have hsingle_A : ∀ {x : psiSubgroup a b}, a x.1 ≠ 0 → x.1 ≠ 1 →
      ∃ d : Fin (suppDim a b), Additive.ofMul x = psiHomSub a b (Pi.single d (1 : ℤ)) := by
    intro x hx hx1
    let idx := Finset.equivFin ((supp a).erase 1)
      ⟨x.1, Finset.mem_erase.mpr ⟨hx1, mem_supp_iff.mpr hx⟩⟩
    refine ⟨Fin.castAdd _ idx, Additive.toMul.injective (Subtype.ext ?_)⟩
    simp only [toMul_ofMul, psiHomSub_apply]
    rw [Finset.prod_eq_single (Fin.castAdd _ idx)]
    · simp [psiGens, Fin.addCases_left, idx]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (mem_univ _)).elim
  have hsingle_B : ∀ {x : psiSubgroup a b}, b x.1 ≠ 0 → x.1 ≠ 1 →
      ∃ d : Fin (suppDim a b), Additive.ofMul x = psiHomSub a b (Pi.single d (1 : ℤ)) := by
    intro x hx hx1
    let idx := Finset.equivFin ((supp b).erase 1)
      ⟨x.1, Finset.mem_erase.mpr ⟨hx1, mem_supp_iff.mpr hx⟩⟩
    refine ⟨Fin.natAdd _ idx, Additive.toMul.injective (Subtype.ext ?_)⟩
    simp only [toMul_ofMul, psiHomSub_apply]
    rw [Finset.prod_eq_single (Fin.natAdd _ idx)]
    · simp [psiGens, Fin.addCases_right, idx]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (mem_univ _)).elim
  have hneg_diff : ∀ {i j : psiSubgroup a b} {d : Fin (suppDim a b)},
      Additive.ofMul (i * j⁻¹) = psiHomSub a b (Pi.single d (1 : ℤ)) →
      Additive.ofMul j - Additive.ofMul i = -(psiHomSub a b (Pi.single d (1 : ℤ))) := by
    intro i j d hd
    have h1 : Additive.ofMul i - Additive.ofMul j = psiHomSub a b (Pi.single d (1 : ℤ)) := by
      simpa [sub_eq_add_neg] using hd
    rw [← h1]; abel
  have hpos_diff : ∀ {i j : psiSubgroup a b} {d : Fin (suppDim a b)},
      Additive.ofMul (j * i⁻¹) = psiHomSub a b (Pi.single d (1 : ℤ)) →
      Additive.ofMul j - Additive.ofMul i = psiHomSub a b (Pi.single d (1 : ℤ)) := by
    intro i j d hd
    simpa [sub_eq_add_neg] using hd
  rcases hP with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨((kerPsiQuotEquiv a b).symm (Additive.ofMul i) : _),
      ((kerPsiQuotEquiv a b).symm (Additive.ofMul i)).2, fun q hq ↦ ?_⟩
    rw [PauliOp.mem_support_iff] at hq
    have hq' : (abelian2BGACode (restrictA a b) (restrictB a b)).hX i q ≠ 0 := by simpa using hq
    rcases q with j | j
    · refine closedBall_of_diff_single a b (Sum.inl j) i j (Or.inl rfl) ?_
      simp only [hX_abelian2BGACode_inl, groupAlgMatrix_apply, restrictA_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv] at hq'
      by_cases hij : (i * j⁻¹).1 = 1
      · exact Or.inl (Subtype.ext (eq_of_mul_inv_eq_one hij).symm)
      · obtain ⟨d, hd⟩ := hsingle_A hq' hij
        exact Or.inr ⟨d, Or.inl (hneg_diff hd)⟩
    · refine closedBall_of_diff_single a b (Sum.inr j) i j (Or.inr rfl) ?_
      simp only [hX_abelian2BGACode_inr, groupAlgMatrix_apply, restrictB_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv] at hq'
      by_cases hij : (i * j⁻¹).1 = 1
      · exact Or.inl (Subtype.ext (eq_of_mul_inv_eq_one hij).symm)
      · obtain ⟨d, hd⟩ := hsingle_B hq' hij
        exact Or.inr ⟨d, Or.inl (hneg_diff hd)⟩
  · refine ⟨((kerPsiQuotEquiv a b).symm (Additive.ofMul i) : _),
      ((kerPsiQuotEquiv a b).symm (Additive.ofMul i)).2, fun q hq ↦ ?_⟩
    rw [PauliOp.mem_support_iff] at hq
    have hq' : (abelian2BGACode (restrictA a b) (restrictB a b)).hZ i q ≠ 0 := by simpa using hq
    rcases q with j | j
    · refine closedBall_of_diff_single a b (Sum.inl j) i j (Or.inl rfl) ?_
      simp only [hZ_abelian2BGACode_inl, groupAlgMatrix_apply, restrictB_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv] at hq'
      by_cases hji : (j * i⁻¹).1 = 1
      · exact Or.inl (Subtype.ext (eq_of_mul_inv_eq_one hji))
      · obtain ⟨d, hd⟩ := hsingle_B hq' hji
        exact Or.inr ⟨d, Or.inr (hpos_diff hd)⟩
    · refine closedBall_of_diff_single a b (Sum.inr j) i j (Or.inr rfl) ?_
      simp only [hZ_abelian2BGACode_inr, groupAlgMatrix_apply, restrictA_apply, Subgroup.coe_mul,
        InvMemClass.coe_inv] at hq'
      by_cases hji : (j * i⁻¹).1 = 1
      · exact Or.inl (Subtype.ext (eq_of_mul_inv_eq_one hji))
      · obtain ⟨d, hd⟩ := hsingle_A hq' hji
        exact Or.inr ⟨d, Or.inr (hpos_diff hd)⟩

private lemma pos_erase_one_of_pos_numLogicalQubits_left (a b : G → ZMod 2) (ha1 : a 1 = 1)
    (hk : 0 < (abelian2BGACode a b).toStabilizerCode.numLogicalQubits) :
    0 < ((supp a).erase 1).card := by
  by_contra h0
  have hae : (supp a).erase 1 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  have ha_id : ∀ g : G, g ≠ 1 → a g = 0 := fun g hg ↦ by
    by_contra hnz
    have hmem : g ∈ (supp a).erase 1 := Finset.mem_erase.mpr ⟨hg, mem_supp_iff.mpr hnz⟩
    rw [hae] at hmem; exact Finset.notMem_empty g hmem
  have hli : LinearIndependent (ZMod 2) (abelian2BGACode a b).hX.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrFun hc (Sum.inl j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      hX_abelian2BGACode_inl, groupAlgMatrix_apply] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa [ha1] using hj
    · intro i _ hij
      simp [ha_id _ (fun h ↦ hij (eq_of_mul_inv_eq_one h))]
    · intro hmem; exact (hmem (mem_univ j)).elim
  have hrank : (abelian2BGACode a b).hX.rank = Fintype.card G := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli]
  rw [CSSCode.numLogicalQubits_toStabilizerCode, ← rank_hX_eq_rank_hZ_abelian2BGA,
    card_qubit_abelian2BGA, hrank] at hk
  omega

private lemma pos_erase_one_of_pos_numLogicalQubits_right (a b : G → ZMod 2) (hb1 : b 1 = 1)
    (hk : 0 < (abelian2BGACode a b).toStabilizerCode.numLogicalQubits) :
    0 < ((supp b).erase 1).card := by
  by_contra h0
  have hbe : (supp b).erase 1 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  have hb_id : ∀ g : G, g ≠ 1 → b g = 0 := fun g hg ↦ by
    by_contra hnz
    have hmem : g ∈ (supp b).erase 1 := Finset.mem_erase.mpr ⟨hg, mem_supp_iff.mpr hnz⟩
    rw [hbe] at hmem; exact Finset.notMem_empty g hmem
  have hli : LinearIndependent (ZMod 2) (abelian2BGACode a b).hX.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hj := congrFun hc (Sum.inr j)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
      hX_abelian2BGACode_inr, groupAlgMatrix_apply] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa [hb1] using hj
    · intro i _ hij
      simp [hb_id _ (fun h ↦ hij (eq_of_mul_inv_eq_one h))]
    · intro hmem; exact (hmem (mem_univ j)).elim
  have hrank : (abelian2BGACode a b).hX.rank = Fintype.card G := by
    rw [← Matrix.finrank_generatedBy, Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hli]
  rw [CSSCode.numLogicalQubits_toStabilizerCode, ← rank_hX_eq_rank_hZ_abelian2BGA,
    card_qubit_abelian2BGA, hrank] at hk
  omega

/-- If `a 1 = 1` and `abelian2BGACode a b` encodes a positive number of logical qubits, then
`suppDim a b = ((supp a).erase 1).card + ((supp b).erase 1).card > 0`. -/
theorem pos_dim_of_one_mem_supp_of_pos_numLogicalQubits (a b : G → ZMod 2)
    (ha1 : a 1 = 1) (hk : 0 < (abelian2BGACode a b).toStabilizerCode.numLogicalQubits) :
    0 < suppDim a b := by
  have ha := pos_erase_one_of_pos_numLogicalQubits_left a b ha1 hk
  rw [suppDim]; omega

/-- If `a 1 = 1`, `b 1 = 1`, and `abelian2BGACode a b` encodes a positive number of logical
qubits, then `2 ≤ suppDim a b`. -/
theorem two_le_suppDim_of_one_mem_supp_of_pos_numLogicalQubits (a b : G → ZMod 2)
    (ha1 : a 1 = 1) (hb1 : b 1 = 1)
    (hk : 0 < (abelian2BGACode a b).toStabilizerCode.numLogicalQubits) :
    2 ≤ suppDim a b := by
  have ha := pos_erase_one_of_pos_numLogicalQubits_left a b ha1 hk
  have hb := pos_erase_one_of_pos_numLogicalQubits_right a b hb1 hk
  rw [suppDim]; omega

end PsiSetup

end HomomorphismAndLocality

end Papers.arxiv_2502_04995
