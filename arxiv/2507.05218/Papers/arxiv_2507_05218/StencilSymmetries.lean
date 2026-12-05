module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2507_05218.FluxSubgroups
public import Papers.arxiv_2507_05218.MeshArchitecture

/-!
# 3D Cubic Stencil Symmetries, Exact Geometric Flux, and Dataset Enrichment

This module formalizes the action of the 3D octahedral symmetry group `CubeSymmetry` (`O_h`) on
3D discrete stencils and flattened stencil vectors, the equivariance of exact cell volume-fraction
stencils under spatial cubic symmetries, the exact geometric outgoing `x`-flux and its invariance
under `fluxPreservingSubgroup` (`S_=`) versus variation under `T₁` and `T₂`, and `6`-fold training
dataset enrichment via `fluxVaryingTransversal` from Moreno Pintore and Bruno Després,
*A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction*
(`arXiv:2507.05218v1`). All declarations are verified under standard Lean axioms.

## Main declarations

- **3D stencil carrier and flattening**: `Stencil3D`, `instMulActionCubeSymmetryFin3Fin`,
  `smul_fin3Fin_apply`, `instMulActionCubeSymmetryStencil3D`, `smul_stencil3D_def`,
  `smul_stencil3D_rotCyclicAxes`, `smul_stencil3D_reflX`, `smul_stencil3D_rotXPiHalf`,
  `smul_stencil3D_reflY`, `smul_stencil3D_reflZ`, `tripleEquivFin3`, `stencilFin3Equiv`,
  `stencilCoordEquiv`, `stencilEquivVec`, `stencilVecPerm`, `instMulActionCubeSymmetryStencilVec`,
  `smul_stencilVec_apply`, `stencilEquivVec_smul`.
- **Geometric subcell partition and volume-fraction equivariance**: `stencilCell`,
  `measurableSet_stencilCell`, `stencilCell_subset_cube`, `volume_stencilCell`,
  `disjoint_stencilCell`, `smul_stencilCell`, `measurableSet_smul`, `geometricStencil`,
  `geometricStencil_smul`, `stencilEquivVec_geometricStencil_smul`, `geometricStencil_mem_Icc`,
  `geometricStencil_add_compl`.
- **Exact geometric outgoing `x`-flux**: `outgoingSlabX`, `measurableSet_outgoingSlabX`,
  `outgoingSlabX_eq_empty_of_nonpos`, `volume_outgoingSlabX`, `smul_outgoingSlabX`,
  `exactGeometricFluxX`, `exactGeometricFluxX_of_nonpos`, `exactGeometricFluxX_of_pos`,
  `exactGeometricFluxX_mem_Icc`, `exactGeometricFluxX_smul`, `exactGeometricFluxX_add_compl`,
  `exactGeometricFluxX_reflX_ne`, `exactGeometricFluxX_rotCyclicAxes_ne`.
- **Dataset enrichment**: `enrichDatasetInputs`, `mem_enrichDatasetInputs_iff`,
  `subset_enrichDatasetInputs`, `card_enrichDatasetInputs_le`, `card_enrichDatasetInputs_eq`,
  `card_enrichDatasetInputs_table1`, `fluxLabeledDataset`, `fluxLabeledDataset_subset_enriched`,
  `card_fluxLabeledDataset_enrich_table1`, `exists_table1_dataset_witness`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`):

- Section 3.1 (`\label{sec:symms}`, lines 605–607): `Stencil3D`, `stencilFin3Equiv`,
  `stencilEquivVec`, `stencilVecPerm`, `stencilEquivVec_smul`, `stencilCell`, `smul_stencilCell`,
  `geometricStencil`, `geometricStencil_smul`.
- Section 3.1 (`\label{sec:symms}`, lines 611–627, Figure 7 `\label{fig:vof_idea_symms}`):
  `outgoingSlabX`, `volume_outgoingSlabX`, `smul_outgoingSlabX`, `exactGeometricFluxX`,
  `exactGeometricFluxX_smul`, `exactGeometricFluxX_add_compl`, `exactGeometricFluxX_reflX_ne`,
  `exactGeometricFluxX_rotCyclicAxes_ne`.
- Section 3.1 (`\label{eq:dodo2}`, lines 638–655) and Section 4 (Table 1 `\label{tab:dataset}`,
  line 955): `enrichDatasetInputs`, `subset_enrichDatasetInputs`, `card_enrichDatasetInputs_eq`,
  `card_enrichDatasetInputs_table1`, `fluxLabeledDataset`, `fluxLabeledDataset_subset_enriched`,
  `card_fluxLabeledDataset_enrich_table1`, `exists_table1_dataset_witness`.
-/

public section

namespace Papers.arxiv_2507_05218

open EuclideanGeometry
open scoped Pointwise

/-! ### 1. 3D Stencil Carrier, Flattening Equivalences, and `CubeSymmetry` Actions -/

section StencilActions

/-- A 3D discrete cubic stencil of side length `n`, assigning a real volume fraction to each grid
entry `(i, j, k) ∈ (Fin n)³`. -/
abbrev Stencil3D (n : ℕ) : Type := Fin n → Fin n → Fin n → ℝ

/-- Left action of `CubeSymmetry` on discrete 3D grid coordinates `Fin 3 → Fin n` via axis
permutations and discrete index reversals `Fin.rev`. -/
scoped instance instMulActionCubeSymmetryFin3Fin (n : ℕ) :
    MulAction CubeSymmetry (Fin 3 → Fin n) where
  smul g idx d := if g.signs d then Fin.rev (idx (g.perm⁻¹ d)) else idx (g.perm⁻¹ d)
  one_smul idx := by
    funext d
    change (if false then Fin.rev (idx ((1 : Equiv.Perm (Fin 3))⁻¹ d))
      else idx ((1 : Equiv.Perm (Fin 3))⁻¹ d)) = idx d
    have h1 : (1 : Equiv.Perm (Fin 3))⁻¹ d = d := by rw [inv_one]; rfl
    rw [h1]; simp
  mul_smul g₁ g₂ idx := by
    funext d
    change (if Bool.xor (g₁.signs d) (g₂.signs (g₁.perm.symm d)) then
        Fin.rev (idx ((g₁.perm * g₂.perm)⁻¹ d)) else idx ((g₁.perm * g₂.perm)⁻¹ d)) =
      if g₁.signs d then
        Fin.rev (if g₂.signs (g₁.perm⁻¹ d) then Fin.rev (idx (g₂.perm⁻¹ (g₁.perm⁻¹ d)))
          else idx (g₂.perm⁻¹ (g₁.perm⁻¹ d)))
      else
        (if g₂.signs (g₁.perm⁻¹ d) then Fin.rev (idx (g₂.perm⁻¹ (g₁.perm⁻¹ d)))
          else idx (g₂.perm⁻¹ (g₁.perm⁻¹ d)))
    have hp : (g₁.perm * g₂.perm)⁻¹ d = g₂.perm⁻¹ (g₁.perm⁻¹ d) := by rw [mul_inv_rev]; rfl
    have hsymm : g₁.perm.symm d = g₁.perm⁻¹ d := rfl
    rw [hp, hsymm]; cases g₁.signs d <;> cases g₂.signs (g₁.perm⁻¹ d) <;> simp

@[scoped simp, grind =] lemma smul_fin3Fin_apply {n : ℕ} (g : CubeSymmetry)
    (idx : Fin 3 → Fin n) (d : Fin 3) :
    (g • idx) d = if g.signs d then Fin.rev (idx (g.perm⁻¹ d)) else idx (g.perm⁻¹ d) := by rfl

private lemma fin3_vec_eta {α : Type*} (c : Fin 3 → α) : ![c 0, c 1, c 2] = c := by
  ext d; fin_cases d <;> rfl

/-- Left action of `CubeSymmetry` on 3D cubic stencils `Stencil3D n` by precomposition with `g⁻¹`
on grid indices. -/
scoped instance instMulActionCubeSymmetryStencil3D (n : ℕ) :
    MulAction CubeSymmetry (Stencil3D n) where
  smul g S i j k := let c := g⁻¹ • (![i, j, k] : Fin 3 → Fin n); S (c 0) (c 1) (c 2)
  one_smul S := by
    funext i j k
    change S ((1⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 0)
      ((1⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 1)
      ((1⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 2) = S i j k
    simp
  mul_smul g₁ g₂ S := by
    funext i j k
    change S (((g₁ * g₂)⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 0)
        (((g₁ * g₂)⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 1)
        (((g₁ * g₂)⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 2) =
      S ((g₂⁻¹ • ![((g₁⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 0),
          ((g₁⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 1),
          ((g₁⁻¹ • (![i, j, k] : Fin 3 → Fin n)) 2)]) 0) _ _
    rw [fin3_vec_eta, ← mul_smul, ← mul_inv_rev]

lemma smul_stencil3D_def {n : ℕ} (g : CubeSymmetry) (S : Stencil3D n) (i j k : Fin n) :
    (g • S) i j k = let c := g⁻¹ • (![i, j, k] : Fin 3 → Fin n); S (c 0) (c 1) (c 2) := by rfl

private lemma swap12_zero : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

/-- Cyclic axis rotation `rotCyclicAxes` acts on `Stencil3D n` by `(i, j, k) ↦ S j k i`. -/
@[simp, grind =] lemma smul_stencil3D_rotCyclicAxes {n : ℕ} (S : Stencil3D n) (i j k : Fin n) :
    (rotCyclicAxes • S) i j k = S j k i := by
  simp [smul_stencil3D_def, SignedPerm.inv_signs, SignedPerm.inv_perm]

/-- First-axis reflection `reflX` reverses the first stencil index: `S (Fin.rev i) j k`. -/
@[simp, grind =] lemma smul_stencil3D_reflX {n : ℕ} (S : Stencil3D n) (i j k : Fin n) :
    (reflX • S) i j k = S (Fin.rev i) j k := by
  simp [smul_stencil3D_def, SignedPerm.inv_signs, SignedPerm.inv_perm]

/-- Quarter-turn `rotXPiHalf` around the first axis maps `(i, j, k)` to `S i k (Fin.rev j)`. -/
@[simp, grind =] lemma smul_stencil3D_rotXPiHalf {n : ℕ} (S : Stencil3D n) (i j k : Fin n) :
    (rotXPiHalf • S) i j k = S i k (Fin.rev j) := by
  simp [smul_stencil3D_def, SignedPerm.inv_signs, SignedPerm.inv_perm, swap12_zero]

/-- Second-axis reflection `reflY` reverses the second stencil index: `S i (Fin.rev j) k`. -/
@[simp, grind =] lemma smul_stencil3D_reflY {n : ℕ} (S : Stencil3D n) (i j k : Fin n) :
    (reflY • S) i j k = S i (Fin.rev j) k := by
  simp [smul_stencil3D_def, SignedPerm.inv_signs, SignedPerm.inv_perm]

/-- Third-axis reflection `reflZ` reverses the third stencil index: `S i j (Fin.rev k)`. -/
@[simp, grind =] lemma smul_stencil3D_reflZ {n : ℕ} (S : Stencil3D n) (i j k : Fin n) :
    (reflZ • S) i j k = S i j (Fin.rev k) := by
  simp [smul_stencil3D_def, SignedPerm.inv_signs, SignedPerm.inv_perm]

/-- Canonical equivalence between index triples `Fin n × Fin n × Fin n` and `Fin 3 → Fin n`. -/
def tripleEquivFin3 (n : ℕ) : (Fin n × Fin n × Fin n) ≃ (Fin 3 → Fin n) where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun c := (c 0, c 1, c 2)
  left_inv _ := rfl
  right_inv c := fin3_vec_eta c

@[simp, grind =] lemma tripleEquivFin3_apply (n : ℕ) (t : Fin n × Fin n × Fin n) :
    tripleEquivFin3 n t = ![t.1, t.2.1, t.2.2] := by rfl

@[simp, grind =] lemma tripleEquivFin3_symm_apply (n : ℕ) (c : Fin 3 → Fin n) :
    (tripleEquivFin3 n).symm c = (c 0, c 1, c 2) := by rfl

/-- Lexicographic flattening equivalence `Fin n × Fin n × Fin n ≃ Fin (n ^ 3)`. -/
def stencilFin3Equiv (n : ℕ) : Fin n × Fin n × Fin n ≃ Fin (n ^ 3) :=
  ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _))).trans
    (finProdFinEquiv.trans (finCongr (by ring)))

lemma stencilFin3Equiv_def (n : ℕ) :
    stencilFin3Equiv n =
      ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _))).trans
        (finProdFinEquiv.trans (finCongr (by ring))) := by rfl

/-- Equivalence flattening `Fin 3 → Fin n` grid coordinates into `Fin (n ^ 3)`. -/
def stencilCoordEquiv (n : ℕ) : (Fin 3 → Fin n) ≃ Fin (n ^ 3) :=
  (tripleEquivFin3 n).symm.trans (stencilFin3Equiv n)

lemma stencilCoordEquiv_def (n : ℕ) :
    stencilCoordEquiv n = (tripleEquivFin3 n).symm.trans (stencilFin3Equiv n) := by rfl

lemma stencilCoordEquiv_apply_eq (n : ℕ) (c : Fin 3 → Fin n) :
    stencilCoordEquiv n c = stencilFin3Equiv n (c 0, c 1, c 2) := by rfl

/-- Equivalence flattening a 3D cubic stencil `Stencil3D n` into a vector `Fin (n ^ 3) → ℝ`. -/
def stencilEquivVec (n : ℕ) : Stencil3D n ≃ (Fin (n ^ 3) → ℝ) where
  toFun S idx := let c := (stencilCoordEquiv n).symm idx; S (c 0) (c 1) (c 2)
  invFun x i j k := x (stencilFin3Equiv n (i, j, k))
  left_inv S := by
    funext i j k
    change S (((stencilCoordEquiv n).symm (stencilCoordEquiv n ![i, j, k])) 0)
      (((stencilCoordEquiv n).symm (stencilCoordEquiv n ![i, j, k])) 1)
      (((stencilCoordEquiv n).symm (stencilCoordEquiv n ![i, j, k])) 2) = S i j k
    rw [Equiv.symm_apply_apply]; rfl
  right_inv x := by
    funext idx
    change x (stencilCoordEquiv n ![((stencilCoordEquiv n).symm idx) 0,
      ((stencilCoordEquiv n).symm idx) 1, ((stencilCoordEquiv n).symm idx) 2]) = x idx
    rw [fin3_vec_eta, Equiv.apply_symm_apply]

lemma stencilEquivVec_def (n : ℕ) (S : Stencil3D n) (idx : Fin (n ^ 3)) :
    stencilEquivVec n S idx =
      S ((stencilFin3Equiv n).symm idx).1 ((stencilFin3Equiv n).symm idx).2.1
        ((stencilFin3Equiv n).symm idx).2.2 := by rfl

/-- Evaluating `stencilEquivVec n S` at `stencilFin3Equiv n (i, j, k)` recovers `S i j k`. -/
@[simp, grind =] lemma stencilEquivVec_apply (n : ℕ) (S : Stencil3D n) (i j k : Fin n) :
    stencilEquivVec n S (stencilFin3Equiv n (i, j, k)) = S i j k := by
  rw [stencilEquivVec_def, Equiv.symm_apply_apply]

/-- Evaluating `(stencilEquivVec n).symm x` at `(i, j, k)` reads `x` at
`stencilFin3Equiv n (i, j, k)`. -/
@[simp, grind =] lemma stencilEquivVec_symm_apply (n : ℕ) (x : Fin (n ^ 3) → ℝ) (i j k : Fin n) :
    (stencilEquivVec n).symm x i j k = x (stencilFin3Equiv n (i, j, k)) := by rfl

/-- Flattening a pointwise complementary stencil `1 - S` subtracts each flattened entry from
`1`. -/
theorem stencilEquivVec_one_sub (n : ℕ) (S : Stencil3D n) :
    stencilEquivVec n (fun i j k ↦ 1 - S i j k) = fun idx ↦ 1 - stencilEquivVec n S idx := by rfl

/-- Permutation on flattened stencil indices `Fin (n ^ 3)` induced by `g : CubeSymmetry`. -/
noncomputable def stencilVecPerm (n : ℕ) (g : CubeSymmetry) : Equiv.Perm (Fin (n ^ 3)) where
  toFun idx := stencilCoordEquiv n (g • (stencilCoordEquiv n).symm idx)
  invFun idx := stencilCoordEquiv n (g⁻¹ • (stencilCoordEquiv n).symm idx)
  left_inv idx := by simp
  right_inv idx := by simp

lemma stencilVecPerm_def (n : ℕ) (g : CubeSymmetry) (idx : Fin (n ^ 3)) :
    stencilVecPerm n g idx = stencilCoordEquiv n (g • (stencilCoordEquiv n).symm idx) := by rfl

lemma stencilVecPerm_symm_def (n : ℕ) (g : CubeSymmetry) (idx : Fin (n ^ 3)) :
    (stencilVecPerm n g).symm idx =
      stencilCoordEquiv n (g⁻¹ • (stencilCoordEquiv n).symm idx) := by rfl

@[simp, grind =] lemma stencilVecPerm_apply (n : ℕ) (g : CubeSymmetry) (c : Fin 3 → Fin n) :
    stencilVecPerm n g (stencilCoordEquiv n c) = stencilCoordEquiv n (g • c) := by
  rw [stencilVecPerm_def, Equiv.symm_apply_apply]

@[simp, grind =] lemma stencilVecPerm_symm_apply (n : ℕ) (g : CubeSymmetry) (c : Fin 3 → Fin n) :
    (stencilVecPerm n g).symm (stencilCoordEquiv n c) = stencilCoordEquiv n (g⁻¹ • c) := by
  rw [stencilVecPerm_symm_def, Equiv.symm_apply_apply]

@[simp, grind =] lemma stencilVecPerm_one (n : ℕ) : stencilVecPerm n 1 = 1 := by
  apply Equiv.ext; intro idx; simp [stencilVecPerm_def]

@[simp, grind =] lemma stencilVecPerm_mul (n : ℕ) (g₁ g₂ : CubeSymmetry) :
    stencilVecPerm n (g₁ * g₂) = stencilVecPerm n g₁ * stencilVecPerm n g₂ := by
  apply Equiv.ext; intro idx; simp [stencilVecPerm_def, Equiv.Perm.mul_def, mul_smul]

lemma stencilVecPerm_inv (n : ℕ) (g : CubeSymmetry) :
    (stencilVecPerm n g)⁻¹ = stencilVecPerm n g⁻¹ := by
  apply Equiv.ext; intro idx; rfl

/-- Transported left action of `CubeSymmetry` on flattened stencil vectors `Fin (n ^ 3) → ℝ`. -/
noncomputable scoped instance instMulActionCubeSymmetryStencilVec (n : ℕ) :
    MulAction CubeSymmetry (Fin (n ^ 3) → ℝ) where
  smul g x idx := x ((stencilVecPerm n g)⁻¹ idx)
  one_smul x := by
    funext idx; change x ((stencilVecPerm n 1)⁻¹ idx) = x idx; rw [stencilVecPerm_one]; simp
  mul_smul g₁ g₂ x := by
    funext idx; change x ((stencilVecPerm n (g₁ * g₂))⁻¹ idx) =
      x ((stencilVecPerm n g₂)⁻¹ ((stencilVecPerm n g₁)⁻¹ idx))
    rw [stencilVecPerm_mul, mul_inv_rev]; rfl

@[scoped simp, grind =] lemma smul_stencilVec_apply {n : ℕ} (g : CubeSymmetry)
    (x : Fin (n ^ 3) → ℝ) (idx : Fin (n ^ 3)) :
    (g • x) idx = x ((stencilVecPerm n g)⁻¹ idx) := by rfl

/-- Flattening via `stencilEquivVec n` is equivariant with respect to the `CubeSymmetry` actions
on `Stencil3D n` and `Fin (n ^ 3) → ℝ`. -/
@[simp, grind =] theorem stencilEquivVec_smul {n : ℕ} (g : CubeSymmetry) (S : Stencil3D n) :
    stencilEquivVec n (g • S) = g • stencilEquivVec n S := by
  funext idx
  rw [smul_stencilVec_apply, Equiv.Perm.inv_def, stencilVecPerm_symm_def]
  let c := (stencilCoordEquiv n).symm idx
  change (g • S) (c 0) (c 1) (c 2) =
    S (((stencilCoordEquiv n).symm (stencilCoordEquiv n (g⁻¹ • c))) 0)
      (((stencilCoordEquiv n).symm (stencilCoordEquiv n (g⁻¹ • c))) 1)
      (((stencilCoordEquiv n).symm (stencilCoordEquiv n (g⁻¹ • c))) 2)
  rw [smul_stencil3D_def, fin3_vec_eta, Equiv.symm_apply_apply]

/-- Unflattening via `(stencilEquivVec n).symm` is equivariant under `CubeSymmetry`. -/
@[simp, grind =] theorem stencilEquivVec_symm_smul {n : ℕ} (g : CubeSymmetry)
    (x : Fin (n ^ 3) → ℝ) :
    (stencilEquivVec n).symm (g • x) = g • (stencilEquivVec n).symm x :=
  (stencilEquivVec n).injective <| by
    rw [stencilEquivVec_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end StencilActions

/-! ### 2. Geometric Subcell Partition and Volume-Fraction Stencil Equivariance -/

section GeometricStencil

/-- Continuous open subcell `idx : Fin 3 → Fin n` of the uniform `n × n × n` partition of the
centered cube `[-R, R]³`. -/
def stencilCell (n : ℕ) (R : ℝ) (idx : Fin 3 → Fin n) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | ∀ d : Fin 3,
    -R + (2 * R / n) * (idx d : ℝ) < p d ∧ p d < -R + (2 * R / n) * ((idx d : ℝ) + 1)}

lemma stencilCell_def (n : ℕ) (R : ℝ) (idx : Fin 3 → Fin n) :
    stencilCell n R idx =
      {p : Fin 3 → ℝ | ∀ d : Fin 3,
        -R + (2 * R / n) * (idx d : ℝ) < p d ∧
          p d < -R + (2 * R / n) * ((idx d : ℝ) + 1)} := by rfl

@[simp, grind =] lemma mem_stencilCell_iff (n : ℕ) (R : ℝ) (idx : Fin 3 → Fin n)
    (p : Fin 3 → ℝ) :
    p ∈ stencilCell n R idx ↔ ∀ d : Fin 3,
      -R + (2 * R / n) * (idx d : ℝ) < p d ∧
        p d < -R + (2 * R / n) * ((idx d : ℝ) + 1) := by rfl

private lemma stencilCell_eq_pi (n : ℕ) (R : ℝ) (idx : Fin 3 → Fin n) :
    stencilCell n R idx = Set.pi Set.univ fun d : Fin 3 ↦
      Set.Ioo (-R + (2 * R / n) * (idx d : ℝ)) (-R + (2 * R / n) * ((idx d : ℝ) + 1)) := by
  ext p; simp [stencilCell_def, Set.mem_pi, Set.mem_Ioo]

/-- Every open stencil subcell `stencilCell n R idx` is measurable. -/
theorem measurableSet_stencilCell (n : ℕ) (R : ℝ) (idx : Fin 3 → Fin n) :
    MeasurableSet (stencilCell n R idx) := by
  rw [stencilCell_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- Every open stencil subcell for `n > 0` and `R > 0` lies inside the cube `[-R, R]³`. -/
theorem stencilCell_subset_cube {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    (idx : Fin 3 → Fin n) :
    stencilCell n R idx ⊆ Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (-R) R) := by
  intro p hp; rw [mem_stencilCell_iff] at hp
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro d
  have hstep : 0 < 2 * R / (n : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hn)
  have hlo : (0 : ℝ) ≤ (2 * R / n) * (idx d : ℝ) := mul_nonneg hstep.le (Nat.cast_nonneg _)
  have hle_n : ((idx d : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (idx d).isLt
  have hhi : -R + (2 * R / n) * ((idx d : ℝ) + 1) ≤ R := by
    have hmul : (2 * R / n) * ((idx d : ℝ) + 1) ≤ (2 * R / n) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hle_n hstep.le
    have hsimp : (2 * R / n) * (n : ℝ) = 2 * R := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
    linarith
  exact ⟨by linarith [(hp d).1], (hp d).2.le.trans hhi⟩

/-- Exact Lebesgue volume `ENNReal.ofReal ((2 * R / n) ^ 3)` of each subcell for `n > 0` and
`R > 0`. -/
theorem volume_stencilCell {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R) (idx : Fin 3 → Fin n) :
    MeasureTheory.volume (stencilCell n R idx) = ENNReal.ofReal ((2 * R / n) ^ 3) := by
  have hstep : 0 ≤ 2 * R / (n : ℝ) := (div_pos (by linarith) (Nat.cast_pos.mpr hn)).le
  rw [stencilCell_eq_pi, Real.volume_pi_Ioo, Fin.prod_univ_three]
  have hd : ∀ d : Fin 3,
      (-R + (2 * R / n) * ((idx d : ℝ) + 1)) - (-R + (2 * R / n) * (idx d : ℝ)) = 2 * R / n :=
    fun _ ↦ by ring
  simp only [hd]
  rw [show ENNReal.ofReal (2 * R / n) * ENNReal.ofReal (2 * R / n) * ENNReal.ofReal (2 * R / n) =
    ENNReal.ofReal (2 * R / n) ^ 3 by ring, ENNReal.ofReal_pow hstep]

/-- Distinct subcells of `stencilCell n R` are pairwise disjoint for `n > 0` and `R > 0`. -/
theorem disjoint_stencilCell {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {idx₁ idx₂ : Fin 3 → Fin n} (hne : idx₁ ≠ idx₂) :
    Disjoint (stencilCell n R idx₁) (stencilCell n R idx₂) := by
  rw [Set.disjoint_left]; intro p hp₁ hp₂
  have hex : ∃ d : Fin 3, idx₁ d ≠ idx₂ d := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨d, hd⟩
  have h1 := (mem_stencilCell_iff n R idx₁ p).mp hp₁ d
  have h2 := (mem_stencilCell_iff n R idx₂ p).mp hp₂ d
  have hstep : 0 < 2 * R / (n : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hn)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hd) with hlt | hgt
  · have hle : ((idx₁ d : ℝ) + 1) ≤ (idx₂ d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [mul_le_mul_of_nonneg_left hle hstep.le]
  · have hle : ((idx₂ d : ℝ) + 1) ≤ (idx₁ d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [mul_le_mul_of_nonneg_left hle hstep.le]

/-- Every cubic symmetry maps grid subcell `stencilCell n R idx` onto
`stencilCell n R (g • idx)`. -/
theorem smul_stencilCell {n : ℕ} (hn : 0 < n) {R : ℝ} (g : CubeSymmetry) (idx : Fin 3 → Fin n) :
    g • stencilCell n R idx = stencilCell n R (g • idx) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrev_real : ∀ k : Fin n, ((Fin.rev k : ℕ) : ℝ) = (n : ℝ) - ((k : ℝ) + 1) := fun k ↦ by
    have hk : (k : ℕ) + 1 ≤ n := k.isLt
    have hnat : n - (k : ℕ) - 1 + ((k : ℕ) + 1) = n := by omega
    have hcast : ((n - (k : ℕ) - 1 : ℕ) : ℝ) + ((k : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hnat
    have hval : (Fin.rev k : ℕ) = n - (k : ℕ) - 1 := by rw [Fin.val_rev]; omega
    rw [hval]; linarith
  have hrev : ∀ k : Fin n, -R + (2 * R / n) * ((Fin.rev k : ℕ) : ℝ) =
      R - (2 * R / n) * ((k : ℝ) + 1) := fun k ↦ by rw [hrev_real]; field_simp; ring
  have hrev1 : ∀ k : Fin n, -R + (2 * R / n) * (((Fin.rev k : ℕ) : ℝ) + 1) =
      R - (2 * R / n) * (k : ℝ) := fun k ↦ by rw [hrev_real]; field_simp; ring
  ext p; rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [mem_stencilCell_iff, smul_R3_apply, smul_fin3Fin_apply, SignedPerm.inv_perm, inv_inv,
    SignedPerm.inv_signs]
  constructor
  · intro h d
    have hd := h (g.perm⁻¹ d)
    have hperm : g.perm (g.perm⁻¹ d) = d := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    simp only [hperm] at hd
    cases hf : g.signs d <;> simp only [hf, ↓reduceIte] at hd ⊢
    · simpa using hd
    · simp only [neg_mul, one_mul] at hd; rw [hrev, hrev1]
      exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  · intro h d
    have hd := h (g.perm d)
    have hperm : g.perm⁻¹ (g.perm d) = d := by rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    simp only [hperm] at hd
    cases hf : g.signs (g.perm d) <;> simp only [hf, ↓reduceIte] at hd ⊢
    · simpa using hd
    · simp only [neg_mul, one_mul]; rw [hrev, hrev1] at hd
      exact ⟨by linarith [hd.2], by linarith [hd.1]⟩

/-- Spatial cubic symmetries preserve measurability of subsets of `Fin 3 → ℝ`. -/
theorem measurableSet_smul (g : CubeSymmetry) {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (g • A) := by
  have heq : g • A = (fun p : Fin 3 → ℝ ↦ g⁻¹ • p) ⁻¹' A := by
    ext p; exact Set.mem_smul_set_iff_inv_smul_mem
  have hcont : Continuous (fun p : Fin 3 → ℝ ↦ g⁻¹ • p) :=
    continuous_pi fun d ↦ by
      have hfun : (fun p : Fin 3 → ℝ ↦ (g⁻¹ • p) d) =
          fun p ↦ (if g⁻¹.signs d then (-1 : ℝ) else 1) * p (g⁻¹.perm⁻¹ d) := rfl
      rw [hfun]; exact continuous_const.mul (continuous_apply _)
  rw [heq]; exact hA.preimage hcont.measurable

/-- Exact volume-fraction stencil associated with a fluid region `A ⊆ ℝ³` over the `n × n × n`
subcell partition of `[-R, R]³`. -/
noncomputable def geometricStencil (n : ℕ) (R : ℝ) (A : Set (Fin 3 → ℝ)) : Stencil3D n :=
  fun i j k ↦
    cellVolumeFraction (stencilCell n R ![i, j, k]) (A.indicator (1 : (Fin 3 → ℝ) → ℝ))

lemma geometricStencil_def (n : ℕ) (R : ℝ) (A : Set (Fin 3 → ℝ)) :
    geometricStencil n R A = fun i j k ↦
      cellVolumeFraction (stencilCell n R ![i, j, k])
        (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) := by rfl

@[simp, grind =] lemma geometricStencil_apply (n : ℕ) (R : ℝ) (A : Set (Fin 3 → ℝ))
    (i j k : Fin n) :
    geometricStencil n R A i j k =
      cellVolumeFraction (stencilCell n R ![i, j, k])
        (A.indicator (1 : (Fin 3 → ℝ) → ℝ)) := by rfl

/-- Applying a spatial cubic symmetry `g` to a measurable fluid region `A` permutes the cell
volume-fraction stencil via the discrete stencil action `g • geometricStencil n R A`. -/
theorem geometricStencil_smul {n : ℕ} (hn : 0 < n) {R : ℝ} (g : CubeSymmetry)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) :
    geometricStencil n R (g • A) = g • geometricStencil n R A := by
  funext i j k
  rw [geometricStencil_apply, smul_stencil3D_def, geometricStencil_apply, fin3_vec_eta,
    cellVolumeFraction_indicator_eq (measurableSet_smul g hA), cellVolumeFraction_indicator_eq hA,
    ← smul_stencilCell hn g⁻¹ ![i, j, k]]
  have hinter : (g⁻¹ • stencilCell n R ![i, j, k]) ∩ A =
      g⁻¹ • (stencilCell n R ![i, j, k] ∩ (g • A)) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, inv_smul_smul]
  rw [hinter, MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
    MeasureTheory.Measure.real_def, MeasureTheory.Measure.real_def,
    volume_smul_set g⁻¹, volume_smul_set g⁻¹]

/-- Flattened equivariance: transforming a measurable fluid region `A` by `g : CubeSymmetry`
permutes its flattened volume-fraction vector by `g • ·`. -/
theorem stencilEquivVec_geometricStencil_smul {n : ℕ} (hn : 0 < n) {R : ℝ} (g : CubeSymmetry)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) :
    stencilEquivVec n (geometricStencil n R (g • A)) =
      g • stencilEquivVec n (geometricStencil n R A) := by
  rw [geometricStencil_smul hn g hA, stencilEquivVec_smul]

/-- For `n > 0`, `R > 0`, and measurable `A`, every entry of `geometricStencil n R A` lies in
`[0, 1]`. -/
theorem geometricStencil_mem_Icc {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) (i j k : Fin n) :
    geometricStencil n R A i j k ∈ Set.Icc 0 1 := by
  have hstep : 0 < 2 * R / (n : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hn)
  rw [geometricStencil_apply]
  exact cellVolumeFraction_mem_Icc_of_indicator
    (by rw [volume_stencilCell hn hR]; exact ENNReal.ofReal_pos.mpr (pow_pos hstep 3))
    (by rw [volume_stencilCell hn hR]; exact ENNReal.ofReal_ne_top) hA

/-- Fluid-interchange additivity of geometric stencils: for `n > 0`, `R > 0`, and measurable `A`,
`geometricStencil n R A i j k + geometricStencil n R Aᶜ i j k = 1`. -/
theorem geometricStencil_add_compl {n : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A) (i j k : Fin n) :
    geometricStencil n R A i j k + geometricStencil n R Aᶜ i j k = 1 := by
  have hstep : 0 < 2 * R / (n : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hn)
  rw [geometricStencil_apply, geometricStencil_apply]
  exact cellVolumeFraction_add_compl (measurableSet_stencilCell n R _)
    (by rw [volume_stencilCell hn hR]; exact ENNReal.ofReal_pos.mpr (pow_pos hstep 3))
    (by rw [volume_stencilCell hn hR]; exact ENNReal.ofReal_ne_top) hA

end GeometricStencil

/-! ### 3. Exact Geometric Outgoing `x`-Flux and Symmetry Invariance vs. Variation -/

section ExactGeometricFlux

/-- Open outgoing `x`-flux slab `{p | 1/2 - β < p 0 ∧ p 0 < 1/2 ∧ |p 1| < 1/2 ∧ |p 2| < 1/2}`
swept across the right face of `(-1/2, 1/2)³` at Courant number `β`. -/
def outgoingSlabX (β : ℝ) : Set (Fin 3 → ℝ) :=
  {p : Fin 3 → ℝ | 1 / 2 - β < p 0 ∧ p 0 < 1 / 2 ∧ |p 1| < 1 / 2 ∧ |p 2| < 1 / 2}

lemma outgoingSlabX_def (β : ℝ) :
    outgoingSlabX β =
      {p : Fin 3 → ℝ | 1 / 2 - β < p 0 ∧ p 0 < 1 / 2 ∧ |p 1| < 1 / 2 ∧ |p 2| < 1 / 2} := by rfl

@[simp, grind =] lemma mem_outgoingSlabX_iff (β : ℝ) (p : Fin 3 → ℝ) :
    p ∈ outgoingSlabX β ↔
      1 / 2 - β < p 0 ∧ p 0 < 1 / 2 ∧ |p 1| < 1 / 2 ∧ |p 2| < 1 / 2 := by rfl

private lemma outgoingSlabX_eq_pi (β : ℝ) :
    outgoingSlabX β = Set.pi Set.univ fun i : Fin 3 ↦
      Set.Ioo (if i.val = 0 then (1 / 2 : ℝ) - β else (-1 / 2 : ℝ)) (1 / 2 : ℝ) := by
  ext p; simp only [mem_outgoingSlabX_iff, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨h0l, h0u, h1, h2⟩ d
    rw [abs_lt] at h1 h2
    fin_cases d
    · exact Set.mem_Ioo.mpr ⟨h0l, h0u⟩
    · change p 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
      exact Set.mem_Ioo.mpr ⟨by linarith [h1.1], h1.2⟩
    · change p 2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
      exact Set.mem_Ioo.mpr ⟨by linarith [h2.1], h2.2⟩
  · intro h
    have h0 : p 0 ∈ Set.Ioo ((1 / 2 : ℝ) - β) (1 / 2 : ℝ) := h 0
    have h1 : p 1 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := h 1
    have h2 : p 2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := h 2
    rw [Set.mem_Ioo] at h0 h1 h2
    exact ⟨h0.1, h0.2, abs_lt.mpr ⟨by linarith [h1.1], h1.2⟩,
      abs_lt.mpr ⟨by linarith [h2.1], h2.2⟩⟩

/-- The outgoing `x`-flux slab `outgoingSlabX β` is measurable for every `β : ℝ`. -/
theorem measurableSet_outgoingSlabX (β : ℝ) : MeasurableSet (outgoingSlabX β) := by
  rw [outgoingSlabX_eq_pi]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo

/-- For nonpositive Courant number `β ≤ 0`, the outgoing slab `outgoingSlabX β` is empty. -/
theorem outgoingSlabX_eq_empty_of_nonpos {β : ℝ} (hβ : β ≤ 0) : outgoingSlabX β = ∅ := by
  ext p; simp only [mem_outgoingSlabX_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2 _ _; linarith

/-- Lebesgue volume of `outgoingSlabX β` equals `ENNReal.ofReal β`. -/
@[simp] theorem volume_outgoingSlabX (β : ℝ) :
    MeasureTheory.volume (outgoingSlabX β) = ENNReal.ofReal β := by
  rw [outgoingSlabX_eq_pi, Real.volume_pi_Ioo, Fin.prod_univ_three]
  have h0 :
      (1 / 2 : ℝ) - (if (0 : Fin 3).val = 0 then (1 / 2 : ℝ) - β else (-1 / 2 : ℝ)) = β := by
    simp
  have h1 :
      (1 / 2 : ℝ) - (if (1 : Fin 3).val = 0 then (1 / 2 : ℝ) - β else (-1 / 2 : ℝ)) = 1 := by
    simp; ring
  have h2 :
      (1 / 2 : ℝ) - (if (2 : Fin 3).val = 0 then (1 / 2 : ℝ) - β else (-1 / 2 : ℝ)) = 1 := by
    simp; ring
  rw [h0, h1, h2, ENNReal.ofReal_one, mul_one, mul_one]

/-- Every symmetry in `fluxPreservingSubgroup` (`S_=`) maps `outgoingSlabX β` onto itself. -/
theorem smul_outgoingSlabX {g : CubeSymmetry} (hg : g ∈ fluxPreservingSubgroup) (β : ℝ) :
    g • outgoingSlabX β = outgoingSlabX β := by
  have hg_inv : g⁻¹ ∈ fluxPreservingSubgroup := fluxPreservingSubgroup.inv_mem hg
  obtain ⟨_, hf0⟩ := (mem_fluxPreservingSubgroup_iff g⁻¹).mp hg_inv
  have hinv0 : (g⁻¹).perm⁻¹ 0 = 0 := by
    rw [SignedPerm.inv_perm, inv_inv]; exact ((mem_fluxPreservingSubgroup_iff g).mp hg).1
  ext p; rw [Set.mem_smul_set_iff_inv_smul_mem]
  have h0 : (g⁻¹ • p) 0 = p 0 := by rw [smul_R3_apply, hf0, hinv0]; simp
  have habs : ∀ d : Fin 3, |(g⁻¹ • p) d| = |p ((g⁻¹).perm⁻¹ d)| := fun d ↦ by
    rw [smul_R3_apply, abs_mul]; cases (g⁻¹).signs d <;> simp
  have h12 : (|(g⁻¹ • p) 1| < 1 / 2 ∧ |(g⁻¹ • p) 2| < 1 / 2) ↔
      (|p 1| < 1 / 2 ∧ |p 2| < 1 / 2) := by
    rw [habs 1, habs 2, SignedPerm.inv_perm, inv_inv]
    have hperm_inv := ((mem_fluxPreservingSubgroup_iff g).mp hg).1
    have hne1 : g.perm 1 ≠ 0 := fun h ↦
      absurd (g.perm.injective (h.trans hperm_inv.symm)) (by decide)
    have hne2 : g.perm 2 ≠ 0 := fun h ↦
      absurd (g.perm.injective (h.trans hperm_inv.symm)) (by decide)
    have hne12 : g.perm 1 ≠ g.perm 2 := fun h ↦ absurd (g.perm.injective h) (by decide)
    have hdec : ∀ a b : Fin 3, a ≠ 0 → b ≠ 0 → a ≠ b → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
      decide
    rcases hdec (g.perm 1) (g.perm 2) hne1 hne2 hne12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [h1, h2, and_comm]
  simp only [mem_outgoingSlabX_iff]; rw [h0, h12]

/-- Exact geometric outgoing `x`-flux fraction across the right face of `(-1/2, 1/2)³` for a
fluid region `A ⊆ ℝ³` and Courant number `β` (equal to `0` when `β ≤ 0`). -/
noncomputable def exactGeometricFluxX (A : Set (Fin 3 → ℝ)) (β : ℝ) : ℝ :=
  if β ≤ 0 then 0 else (MeasureTheory.volume (A ∩ outgoingSlabX β)).toReal / β

lemma exactGeometricFluxX_def (A : Set (Fin 3 → ℝ)) (β : ℝ) :
    exactGeometricFluxX A β =
      if β ≤ 0 then 0 else (MeasureTheory.volume (A ∩ outgoingSlabX β)).toReal / β := by rfl

/-- When `β ≤ 0`, `exactGeometricFluxX A β = 0`. -/
theorem exactGeometricFluxX_of_nonpos (A : Set (Fin 3 → ℝ)) {β : ℝ} (hβ : β ≤ 0) :
    exactGeometricFluxX A β = 0 := by
  rw [exactGeometricFluxX_def, ite_eq_left_iff.mpr fun h ↦ absurd hβ h]

/-- When `0 < β`, `exactGeometricFluxX A β = (volume (A ∩ outgoingSlabX β)).toReal / β`. -/
theorem exactGeometricFluxX_of_pos (A : Set (Fin 3 → ℝ)) {β : ℝ} (hβ : 0 < β) :
    exactGeometricFluxX A β = (MeasureTheory.volume (A ∩ outgoingSlabX β)).toReal / β := by
  rw [exactGeometricFluxX_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hβ)]

/-- The exact geometric outgoing `x`-flux always lies in `[0, 1]`. -/
theorem exactGeometricFluxX_mem_Icc (A : Set (Fin 3 → ℝ)) (β : ℝ) :
    exactGeometricFluxX A β ∈ Set.Icc 0 1 := by
  by_cases hβ0 : β ≤ 0
  · rw [exactGeometricFluxX_of_nonpos A hβ0]; exact ⟨le_rfl, zero_le_one⟩
  · have hβ : 0 < β := lt_of_not_ge hβ0
    rw [exactGeometricFluxX_of_pos A hβ, Set.mem_Icc]
    refine ⟨div_nonneg ENNReal.toReal_nonneg hβ.le, (div_le_one hβ).mpr ?_⟩
    have hle : MeasureTheory.volume (A ∩ outgoingSlabX β) ≤
        MeasureTheory.volume (outgoingSlabX β) :=
      MeasureTheory.measure_mono Set.inter_subset_right
    have hfin : MeasureTheory.volume (outgoingSlabX β) ≠ ⊤ := by
      rw [volume_outgoingSlabX]; exact ENNReal.ofReal_ne_top
    have hto := ENNReal.toReal_mono hfin hle
    rwa [volume_outgoingSlabX, ENNReal.toReal_ofReal hβ.le] at hto

/-- Every symmetry in `fluxPreservingSubgroup` (`S_=`) preserves `exactGeometricFluxX`. -/
theorem exactGeometricFluxX_smul {g : CubeSymmetry} (hg : g ∈ fluxPreservingSubgroup)
    (A : Set (Fin 3 → ℝ)) (β : ℝ) :
    exactGeometricFluxX (g • A) β = exactGeometricFluxX A β := by
  by_cases hβ0 : β ≤ 0
  · rw [exactGeometricFluxX_of_nonpos _ hβ0, exactGeometricFluxX_of_nonpos _ hβ0]
  · have hβ : 0 < β := lt_of_not_ge hβ0
    have hinter : (g • A) ∩ outgoingSlabX β = g • (A ∩ outgoingSlabX β) := by
      have hs := smul_outgoingSlabX hg β; ext y; constructor
      · rintro ⟨⟨a, ha, rfl⟩, hy⟩
        exact ⟨a, ⟨ha, (Set.smul_mem_smul_set_iff (a := g)).mp (hs.symm ▸ hy)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haS⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, hs ▸ ⟨a, haS, rfl⟩⟩
    rw [exactGeometricFluxX_of_pos _ hβ, exactGeometricFluxX_of_pos _ hβ, hinter,
      volume_smul_set g]

/-- Fluid-interchange additivity of the exact geometric outgoing `x`-flux for measurable fluid
regions when `0 < β`: `exactGeometricFluxX A β + exactGeometricFluxX Aᶜ β = 1`. -/
theorem exactGeometricFluxX_add_compl {A : Set (Fin 3 → ℝ)} (hA : MeasurableSet A)
    {β : ℝ} (hβ : 0 < β) :
    exactGeometricFluxX A β + exactGeometricFluxX Aᶜ β = 1 := by
  have hdisj : Disjoint (A ∩ outgoingSlabX β) (Aᶜ ∩ outgoingSlabX β) := by
    rw [Set.disjoint_iff]; intro x ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact h2 h1
  have hunion : (A ∩ outgoingSlabX β) ∪ (Aᶜ ∩ outgoingSlabX β) = outgoingSlabX β := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hS : MeasurableSet (outgoingSlabX β) := measurableSet_outgoingSlabX β
  have hsum : MeasureTheory.volume (A ∩ outgoingSlabX β) +
      MeasureTheory.volume (Aᶜ ∩ outgoingSlabX β) = MeasureTheory.volume (outgoingSlabX β) := by
    rw [← MeasureTheory.measure_union hdisj (hA.compl.inter hS), hunion]
  have hfin : ∀ B : Set (Fin 3 → ℝ), MeasureTheory.volume (B ∩ outgoingSlabX β) ≠ ⊤ := fun B ↦
    ne_top_of_le_ne_top (by rw [volume_outgoingSlabX]; exact ENNReal.ofReal_ne_top)
      (MeasureTheory.measure_mono Set.inter_subset_right)
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (hfin A) (hfin Aᶜ), volume_outgoingSlabX,
    ENNReal.toReal_ofReal hβ.le] at hreal
  rw [exactGeometricFluxX_of_pos _ hβ, exactGeometricFluxX_of_pos _ hβ, ← add_div, hreal,
    div_self hβ.ne']

/-- Concrete half-space witness `A = {p | 0 < p 0}` demonstrating that `reflX` (`T₂`) changes the
exact outgoing `x`-flux whenever `0 < β ≤ 1/2`. -/
theorem exactGeometricFluxX_reflX_ne {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) :
    let A : Set (Fin 3 → ℝ) := {p : Fin 3 → ℝ | 0 < p 0}
    exactGeometricFluxX (reflX • A) β ≠ exactGeometricFluxX A β := by
  intro A
  have hA : A ∩ outgoingSlabX β = outgoingSlabX β := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_outgoingSlabX_iff, A]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩
  have hrefl : (reflX • A) ∩ outgoingSlabX β = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hp hpS
    rw [Set.mem_ofPred_eq] at hp; rw [mem_outgoingSlabX_iff] at hpS
    have h0 : (reflX⁻¹ • p) 0 = -p 0 := by
      rw [smul_R3_apply, SignedPerm.inv_signs, SignedPerm.inv_perm]; simp
    rw [h0] at hp; linarith [hpS.1]
  rw [exactGeometricFluxX_of_pos _ hβ0, hrefl, MeasureTheory.measure_empty, ENNReal.toReal_zero,
    zero_div, exactGeometricFluxX_of_pos _ hβ0, hA, volume_outgoingSlabX,
    ENNReal.toReal_ofReal hβ0.le, div_self hβ0.ne']
  norm_num

/-- Concrete half-space witness `A = {p | 0 < p 0}` demonstrating that `rotCyclicAxes` (`T₁`)
changes the exact outgoing `x`-flux (`1/2 ≠ 1` at `β = 1/2`). -/
theorem exactGeometricFluxX_rotCyclicAxes_ne :
    let A : Set (Fin 3 → ℝ) := {p : Fin 3 → ℝ | 0 < p 0}
    exactGeometricFluxX (rotCyclicAxes • A) (1 / 2) ≠ exactGeometricFluxX A (1 / 2) := by
  intro A
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have h0 : ∀ p : Fin 3 → ℝ, (rotCyclicAxes⁻¹ • p) 0 = p 1 := fun p ↦ by
    rw [smul_R3_apply, SignedPerm.inv_signs, SignedPerm.inv_perm, inv_inv]; simp
  have hrot : (rotCyclicAxes • A) ∩ outgoingSlabX (1 / 2) =
      Set.pi Set.univ fun i : Fin 3 ↦
        Set.Ioo (if i.val = 2 then (-1 / 2 : ℝ) else 0) (1 / 2 : ℝ) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq, h0,
      mem_outgoingSlabX_iff, Set.mem_pi, Set.mem_univ, true_implies, A]
    constructor
    · rintro ⟨hp1, h0l, h0u, h1, h2⟩ d
      rw [abs_lt] at h1 h2
      fin_cases d
      · change p 0 ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)
        exact Set.mem_Ioo.mpr ⟨by linarith, h0u⟩
      · change p 1 ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ)
        exact Set.mem_Ioo.mpr ⟨hp1, h1.2⟩
      · change p 2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)
        exact Set.mem_Ioo.mpr ⟨by linarith [h2.1], h2.2⟩
    · intro h
      have h0' : p 0 ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := h 0
      have h1' : p 1 ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ) := h 1
      have h2' : p 2 ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ) := h 2
      rw [Set.mem_Ioo] at h0' h1' h2'
      refine ⟨h1'.1, ⟨by linarith [h0'.1], h0'.2,
        abs_lt.mpr ⟨by linarith [h1'.1], h1'.2⟩, abs_lt.mpr ⟨by linarith [h2'.1], h2'.2⟩⟩⟩
  have hA : A ∩ outgoingSlabX (1 / 2) = outgoingSlabX (1 / 2) := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_outgoingSlabX_iff, A]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith [h.1], h⟩⟩
  rw [exactGeometricFluxX_of_pos _ hpos, hrot,
    Real.volume_pi_Ioo_toReal (fun i ↦ by fin_cases i <;> norm_num), Fin.prod_univ_three,
    exactGeometricFluxX_of_pos _ hpos, hA, volume_outgoingSlabX,
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

end ExactGeometricFlux

/-! ### 4. Six-Fold Training Dataset Enrichment via `fluxVaryingTransversal` -/

section DatasetEnrichment

/-- Six-fold symmetry enrichment `D_inp^σ = {(σ • x, β) | σ ∈ fluxVaryingTransversal, (x, β) ∈ D}`
of an input dataset of flattened stencil vectors and Courant numbers. -/
noncomputable def enrichDatasetInputs {n : ℕ}
    (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ)) :
    Finset ((Fin (n ^ 3) → ℝ) × ℝ) :=
  by classical exact (fluxVaryingTransversal ×ˢ D_inp).image fun p ↦ (p.1 • p.2.1, p.2.2)

lemma enrichDatasetInputs_def {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ)) :
    enrichDatasetInputs D_inp =
      by
        classical
        exact (fluxVaryingTransversal ×ˢ D_inp).image fun p ↦ (p.1 • p.2.1, p.2.2) := by
  rfl

@[simp, grind =] lemma mem_enrichDatasetInputs_iff {n : ℕ}
    (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ)) (q : (Fin (n ^ 3) → ℝ) × ℝ) :
    q ∈ enrichDatasetInputs D_inp ↔
      ∃ σ ∈ fluxVaryingTransversal, ∃ p ∈ D_inp, (σ • p.1, p.2) = q := by
  classical
  rw [enrichDatasetInputs_def, Finset.mem_image]
  simp only [Finset.mem_product]
  exact ⟨fun ⟨⟨σ, p⟩, ⟨hσ, hp⟩, hq⟩ ↦ ⟨σ, hσ, p, hp, hq⟩,
    fun ⟨σ, hσ, p, hp, hq⟩ ↦ ⟨⟨σ, p⟩, ⟨hσ, hp⟩, hq⟩⟩

/-- Every original input pair belongs to the enriched dataset (`1 ∈ fluxVaryingTransversal`). -/
theorem subset_enrichDatasetInputs {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ)) :
    D_inp ⊆ enrichDatasetInputs D_inp := fun p hp ↦
  (mem_enrichDatasetInputs_iff D_inp p).mpr ⟨1, one_mem_fluxVaryingTransversal, p, hp, by simp⟩

/-- Enriching `D_inp` by the 6-element transversal produces at most `6 * D_inp.card` pairs. -/
theorem card_enrichDatasetInputs_le {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ)) :
    (enrichDatasetInputs D_inp).card ≤ 6 * D_inp.card := by
  classical
  exact (enrichDatasetInputs_def D_inp ▸ Finset.card_image_le).trans
    (by rw [Finset.card_product, card_fluxVaryingTransversal])

/-- When distinct elements of `fluxVaryingTransversal` produce disjoint transformed datasets,
dataset enrichment multiplies cardinality by `6`. -/
theorem card_enrichDatasetInputs_eq {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ))
    (hdisj : ∀ σ₁ ∈ fluxVaryingTransversal, ∀ σ₂ ∈ fluxVaryingTransversal, σ₁ ≠ σ₂ →
      ∀ p₁ ∈ D_inp, ∀ p₂ ∈ D_inp, (σ₁ • p₁.1, p₁.2) ≠ (σ₂ • p₂.1, p₂.2)) :
    (enrichDatasetInputs D_inp).card = 6 * D_inp.card := by
  classical
  have hinj : Set.InjOn (fun p : CubeSymmetry × ((Fin (n ^ 3) → ℝ) × ℝ) ↦ (p.1 • p.2.1, p.2.2))
      ↑(fluxVaryingTransversal ×ˢ D_inp) := by
    rintro ⟨σ₁, ⟨x₁, β₁⟩⟩ h1 ⟨σ₂, ⟨x₂, β₂⟩⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product] at h1 h2
    have hσ : σ₁ = σ₂ := by
      by_contra hne; exact hdisj σ₁ h1.1 σ₂ h2.1 hne (x₁, β₁) h1.2 (x₂, β₂) h2.2 heq
    subst hσ; have hx : x₁ = x₂ := smul_left_cancel σ₁ (congrArg Prod.fst heq)
    have hβ : β₁ = β₂ := congrArg Prod.snd heq; subst hx; subst hβ; rfl
  rw [enrichDatasetInputs_def, Finset.card_image_of_injOn hinj, Finset.card_product,
    card_fluxVaryingTransversal]

/-- Cardinality `144000` of the 6-fold symmetry-enriched input dataset for an unenriched sample
set of `3000 + 6000 + 9000 + 6000` input pairs with pairwise disjoint transversal orbits. -/
theorem card_enrichDatasetInputs_table1 {n : ℕ} {D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ)}
    (hcard : D_inp.card = 3000 + 6000 + 9000 + 6000)
    (hdisj : ∀ σ₁ ∈ fluxVaryingTransversal, ∀ σ₂ ∈ fluxVaryingTransversal, σ₁ ≠ σ₂ →
      ∀ p₁ ∈ D_inp, ∀ p₂ ∈ D_inp, (σ₁ • p₁.1, p₁.2) ≠ (σ₂ • p₂.1, p₂.2)) :
    (enrichDatasetInputs D_inp).card = 144000 := by
  rw [card_enrichDatasetInputs_eq D_inp hdisj, hcard]

/-- Total labeled flux dataset `D = {(x, β, α(x, β)) | (x, β) ∈ D_inp}` pairing each
stencil-Courant input with its exact flux value. -/
noncomputable def fluxLabeledDataset {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ))
    (flux : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) : Finset ((Fin (n ^ 3) → ℝ) × ℝ × ℝ) :=
  by classical exact D_inp.image fun p ↦ (p.1, p.2, flux p.1 p.2)

lemma fluxLabeledDataset_def {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ))
    (flux : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) :
    fluxLabeledDataset D_inp flux =
      by classical exact D_inp.image fun p ↦ (p.1, p.2, flux p.1 p.2) := by rfl

@[simp, grind =] lemma mem_fluxLabeledDataset_iff {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ))
    (flux : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) (t : (Fin (n ^ 3) → ℝ) × ℝ × ℝ) :
    t ∈ fluxLabeledDataset D_inp flux ↔ ∃ p ∈ D_inp, (p.1, p.2, flux p.1 p.2) = t := by
  classical simp [fluxLabeledDataset_def]

/-- Labeling each input pair `(x, β)` with `flux x β` preserves dataset cardinality. -/
@[simp] theorem card_fluxLabeledDataset {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ))
    (flux : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) :
    (fluxLabeledDataset D_inp flux).card = D_inp.card := by
  classical
  rw [fluxLabeledDataset_def]
  refine Finset.card_image_of_injective _ fun ⟨x₁, β₁⟩ ⟨x₂, β₂⟩ h ↦ ?_
  rcases Prod.mk.inj h with ⟨hx, hrest⟩
  exact Prod.ext hx (Prod.mk.inj hrest).1

/-- Inclusion `D ⊆ D^σ` of the unenriched labeled dataset inside the symmetry-enriched labeled
dataset (`1 ∈ fluxVaryingTransversal`). -/
theorem fluxLabeledDataset_subset_enriched {n : ℕ} (D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ))
    (flux : (Fin (n ^ 3) → ℝ) → ℝ → ℝ) :
    fluxLabeledDataset D_inp flux ⊆ fluxLabeledDataset (enrichDatasetInputs D_inp) flux := by
  intro t ht; rw [mem_fluxLabeledDataset_iff] at ht ⊢
  rcases ht with ⟨p, hp, rfl⟩
  exact ⟨p, subset_enrichDatasetInputs D_inp hp, rfl⟩

/-- Cardinality `144000` of the enriched total labeled dataset `D^σ` for an unenriched sample set
of `3000 + 6000 + 9000 + 6000` pairs with pairwise disjoint transversal orbits. -/
theorem card_fluxLabeledDataset_enrich_table1 {n : ℕ} {D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ)}
    (flux : (Fin (n ^ 3) → ℝ) → ℝ → ℝ)
    (hcard : D_inp.card = 3000 + 6000 + 9000 + 6000)
    (hdisj : ∀ σ₁ ∈ fluxVaryingTransversal, ∀ σ₂ ∈ fluxVaryingTransversal, σ₁ ≠ σ₂ →
      ∀ p₁ ∈ D_inp, ∀ p₂ ∈ D_inp, (σ₁ • p₁.1, p₁.2) ≠ (σ₂ • p₂.1, p₂.2)) :
    (fluxLabeledDataset (enrichDatasetInputs D_inp) flux).card = 144000 := by
  rw [card_fluxLabeledDataset, card_enrichDatasetInputs_table1 hcard hdisj]

private noncomputable def asymmetricStencil {n : ℕ} : Stencil3D n :=
  fun i j k ↦
    ((if i.val = 0 then (1 : ℝ) else 0) +
      2 * (if j.val = 0 then (1 : ℝ) else 0) +
      4 * (if k.val = 0 then (1 : ℝ) else 0)) / 8

private lemma smul_asymmetricStencil_inj {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun g : CubeSymmetry ↦ g • (asymmetricStencil (n := n))) := by
  intro g₁ g₂ heq
  suffices h1 : g₁⁻¹ * g₂ = 1 from eq_of_inv_mul_eq_one h1
  set g := g₁⁻¹ * g₂
  have hgS : g • (asymmetricStencil (n := n)) = asymmetricStencil := by
    rw [mul_smul, inv_smul_eq_iff]; exact heq.symm
  let z : Fin n := ⟨0, by omega⟩
  let w : Fin n := Fin.rev z
  have hz_val : z.val = 0 := rfl
  have hw_val : w.val ≠ 0 := by change (Fin.rev z).val ≠ 0; rw [Fin.val_rev, hz_val]; omega
  have hzzz := congrFun (congrFun (congrFun hgS z) z) z
  rw [smul_stencil3D_def] at hzzz
  have hcz : ∀ d : Fin 3, ((g⁻¹ • (![z, z, z] : Fin 3 → Fin n)) d).val = 0 ↔
      g⁻¹.signs d = false := fun d ↦ by
    have hv : (![z, z, z] : Fin 3 → Fin n) (g⁻¹.perm⁻¹ d) = z := by
      generalize g⁻¹.perm⁻¹ d = u; fin_cases u <;> rfl
    rw [smul_fin3Fin_apply, hv]
    cases g⁻¹.signs d
    · simp [hz_val]
    · simp [show z.rev = w from rfl, hw_val]
  have hsigns_inv : ∀ d : Fin 3, g⁻¹.signs d = false := by
    have h0 := hcz 0; have h1 := hcz 1; have h2 := hcz 2
    change asymmetricStencil ((g⁻¹ • (![z, z, z] : Fin 3 → Fin n)) 0)
        ((g⁻¹ • (![z, z, z] : Fin 3 → Fin n)) 1)
        ((g⁻¹ • (![z, z, z] : Fin 3 → Fin n)) 2) = asymmetricStencil z z z at hzzz
    dsimp only [asymmetricStencil] at hzzz
    intro d
    cases hs0 : g⁻¹.signs 0 <;> cases hs1 : g⁻¹.signs 1 <;> cases hs2 : g⁻¹.signs 2
    · fin_cases d <;> assumption
    all_goals
      exfalso
      simp only [hz_val, h0, h1, h2, hs0, hs1, hs2, Bool.true_eq_false, ↓reduceIte] at hzzz
      norm_num at hzzz
  have hsigns : ∀ d : Fin 3, g.signs d = false := fun d ↦ by
    have h := hsigns_inv (g.perm⁻¹ d)
    rwa [SignedPerm.inv_signs, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  let e : Fin 3 → Fin 3 → Fin n := fun a d ↦ if d = a then z else w
  have he_val : ∀ a : Fin 3,
      asymmetricStencil (e a 0) (e a 1) (e a 2) = ![1 / 8, 2 / 8, 4 / 8] a := fun a ↦ by
    fin_cases a <;> simp [asymmetricStencil, e, hz_val, hw_val]
  have hperm_inv : ∀ a : Fin 3, g.perm⁻¹ a = a := fun a ↦ by
    have hea := congrFun (congrFun (congrFun hgS (e a 0)) (e a 1)) (e a 2)
    rw [smul_stencil3D_def, fin3_vec_eta] at hea
    dsimp only at hea
    have hge : g⁻¹ • e a = e (g.perm⁻¹ a) := by
      funext d
      rw [smul_fin3Fin_apply, hsigns_inv d, SignedPerm.inv_perm, inv_inv]
      change e a (g.perm d) = e (g.perm⁻¹ a) d
      simp only [e, Equiv.Perm.inv_def]
      by_cases hda : d = g.perm.symm a
      · subst hda; simp
      · have hne : g.perm d ≠ a := fun h ↦ hda (by rw [← h, Equiv.symm_apply_apply])
        simp [hda, hne]
    rw [hge, he_val, he_val] at hea
    generalize g.perm⁻¹ a = b at hea
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals norm_num at hea
  have hperm_eq : ∀ d : Fin 3, g.perm d = d := fun d ↦ by
    have h := congrArg g.perm (hperm_inv d)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    exact h.symm
  exact SignedPerm.ext (Equiv.ext fun d ↦ by simpa using hperm_eq d)
    (funext fun d ↦ by simpa using hsigns d)

/-- Joint satisfiability witness: for any stencil grid size `n ≥ 2` (including `n = 3`), there
exists a finite dataset `D_inp` of `24000` `[0, 1]`-valued stencil vectors and `(0, 1)`-valued
Courant numbers whose `fluxVaryingTransversal`-orbits are pairwise disjoint and whose enriched
dataset has cardinality `144000`. -/
theorem exists_table1_dataset_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ D_inp : Finset ((Fin (n ^ 3) → ℝ) × ℝ),
      D_inp.card = 3000 + 6000 + 9000 + 6000 ∧
      (∀ p ∈ D_inp, (∀ idx, p.1 idx ∈ Set.Icc (0 : ℝ) 1) ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ σ₁ ∈ fluxVaryingTransversal, ∀ σ₂ ∈ fluxVaryingTransversal, σ₁ ≠ σ₂ →
        ∀ p₁ ∈ D_inp, ∀ p₂ ∈ D_inp, (σ₁ • p₁.1, p₁.2) ≠ (σ₂ • p₂.1, p₂.2)) ∧
      (enrichDatasetInputs D_inp).card = 144000 := by
  classical
  let x₀ : Fin (n ^ 3) → ℝ := stencilEquivVec n asymmetricStencil
  let f : Fin 24000 → (Fin (n ^ 3) → ℝ) × ℝ := fun k ↦ (x₀, ((k.val : ℝ) + 1) / 24001)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h2 := congrArg Prod.snd h
    dsimp only [f] at h2
    have hnat : (k₁.val : ℝ) = (k₂.val : ℝ) := by linarith
    exact Fin.ext (Nat.cast_injective hnat)
  have hdisj : ∀ σ₁ ∈ fluxVaryingTransversal, ∀ σ₂ ∈ fluxVaryingTransversal, σ₁ ≠ σ₂ →
      ∀ p₁ ∈ Finset.univ.image f, ∀ p₂ ∈ Finset.univ.image f,
        (σ₁ • p₁.1, p₁.2) ≠ (σ₂ • p₂.1, p₂.2) := by
    intro σ₁ _ σ₂ _ hne p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨k₁, -, rfl⟩; rcases hp₂ with ⟨k₂, -, rfl⟩
    have hx := congrArg Prod.fst heq; dsimp only [f, x₀] at hx
    rw [← stencilEquivVec_smul, ← stencilEquivVec_smul] at hx
    exact hne (smul_asymmetricStencil_inj hn ((stencilEquivVec n).injective hx))
  have hcard : (Finset.univ.image f).card = 3000 + 6000 + 9000 + 6000 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨Finset.univ.image f, hcard, ?_, hdisj, card_enrichDatasetInputs_table1 hcard hdisj⟩
  intro p hp; rw [Finset.mem_image] at hp; rcases hp with ⟨k, -, rfl⟩
  refine ⟨fun idx ↦ ?_, ?_⟩
  · rw [Set.mem_Icc]; dsimp only [f, x₀]
    rw [stencilEquivVec_def]; dsimp only [asymmetricStencil]
    split_ifs <;> norm_num
  · rw [Set.mem_Ioo]; dsimp only [f]
    have hk : (k.val : ℝ) < 24000 := by exact_mod_cast k.isLt
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    exact ⟨by positivity, (div_lt_one (by norm_num)).mpr (by linarith)⟩

end DatasetEnrichment

end Papers.arxiv_2507_05218
