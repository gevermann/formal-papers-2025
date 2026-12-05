module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra,
   Uddipto Mandal, "On Construction of Approximate Real Mutually Unbiased Bases for an infinite
   class of dimensions $d \not\equiv 0 \bmod 4$", arXiv:2507.07028,
   https://arxiv.org/abs/2507.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07028.Defs
public import Papers.arxiv_2507_07028.CaseThree
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RBD-to-ARMUB Construction, Paley Hadamard Matrices, and Theorem `ch6:ARMUB`

This module formalizes:
- **Construction `ch6:cons:1`** (Section 2.2): transforming a Resolvable Block Design (RBD)
  together with per-block unitary/orthogonal matrices into a family of orthonormal bases of
  `𝕜^d`, with the cross-basis inner-product bound `‖⟪u, v⟫‖ ≤ μ · B₁ · B₂` and specialization to
  `ε`-Hadamard matrices yielding `β`-ARMUBs with `β = √(s / k) · (1 + ε)²`.
- **Affine-Plane RBD** (`[ak23, Construction 3, Lemma 5]`): for any prime power `s` and `k ≤ s`,
  an explicit `ResolvableBlockDesign (Fin (k * s)) s s k 1` over `GaloisField p e`.
- **Paley Type I Hadamard Matrices**: unconditional construction of a `(q + 1) × (q + 1)` real
  Hadamard matrix for every prime power `q ≡ 3 (mod 4)`.
- **Theorem `ch6:ARMUB`** (Section 3.3): exact and asymptotic `β ≤ 1 + C · d ^ (-1/4)` ARMUB
  bounds, an unconditional infinite class of odd dimensions `d = (q - 2) * q` (`¬ 4 ∣ d`) with
  `s ≥ ⌈√d⌉` many `β`-ARMUBs and `β ≤ 1 + C · d ^ (-1/4) < 2`, an unconditional infinite class of
  dimensions `d ≡ 2 (mod 4)`, an unconditional `t = 1` infinite class via Sylvester Hadamard
  matrices and Bertrand's postulate, and a conditional `t = 1` asymptotic corollary under
  `HadamardConjecture`.
-/

namespace Papers.arxiv_2507_07028

open scoped Matrix

public section

/-! ### Construction `ch6:cons:1`: Orthonormal Bases from Resolvable Block Designs -/

section RBDConstruction

/-- The `d × d` matrix associated with the `l`-th parallel class of a constant-block-size
`ResolvableBlockDesign` under Construction `ch6:cons:1` (Section 2.2), using unitary matrix
`U l i` on the `i`-th block `b_i^l`. Column `eCol (i, a)` is
`∑ j : Fin k, (U l i) a j • e_{D.elem l i j}`. -/
noncomputable def rbdMatrix {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) (l : Fin r) : Matrix (Fin d) (Fin d) 𝕜 :=
  let eCol : Fin s × Fin k ≃ Fin d := finProdFinEquiv.trans (finCongr hd)
  Matrix.of fun x col ↦
    let px := (D.classEquiv l).symm x
    let pc := eCol.symm col
    if px.1 = pc.1 then (U l pc.1 : Matrix (Fin k) (Fin k) 𝕜) pc.2 px.2 else 0

/-- Entry evaluation lemma for `rbdMatrix`. -/
theorem rbdMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) (l : Fin r) (x col : Fin d) :
    let eCol : Fin s × Fin k ≃ Fin d := finProdFinEquiv.trans (finCongr hd)
    rbdMatrix D U hd l x col =
      if ((D.classEquiv l).symm x).1 = (eCol.symm col).1 then
        (U l (eCol.symm col).1 : Matrix (Fin k) (Fin k) 𝕜)
          (eCol.symm col).2 ((D.classEquiv l).symm x).2
      else 0 := by
  rfl

/-- Every parallel-class matrix constructed by Construction `ch6:cons:1` is unitary. -/
theorem rbdMatrix_mem_unitaryGroup {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) (l : Fin r) :
    rbdMatrix D U hd l ∈ Matrix.unitaryGroup (Fin d) 𝕜 := by
  let eCol : Fin s × Fin k ≃ Fin d := finProdFinEquiv.trans (finCongr hd)
  rw [Matrix.mem_unitaryGroup_iff']
  ext col₁ col₂
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  have hsum :
      ∑ x : Fin d, star (rbdMatrix D U hd l x col₁) * rbdMatrix D U hd l x col₂ =
        ∑ p : Fin s × Fin k,
          star (rbdMatrix D U hd l (D.classEquiv l p) col₁) *
            rbdMatrix D U hd l (D.classEquiv l p) col₂ :=
    (Equiv.sum_comp (D.classEquiv l) _).symm
  rw [hsum, Fintype.sum_prod_type]
  set pc₁ := eCol.symm col₁
  set pc₂ := eCol.symm col₂
  have hterm : ∀ i : Fin s, ∀ j : Fin k,
      star (rbdMatrix D U hd l (D.classEquiv l (i, j)) col₁) *
        rbdMatrix D U hd l (D.classEquiv l (i, j)) col₂ =
      if i = pc₁.1 ∧ i = pc₂.1 then
        (U l pc₂.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 j *
          star ((U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 j)
      else 0 := by
    intro i j
    simp only [rbdMatrix_apply, Equiv.symm_apply_apply]
    change (star (if i = pc₁.1 then (U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 j else 0)) *
        (if i = pc₂.1 then (U l pc₂.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 j else 0) = _
    by_cases h1 : i = pc₁.1
    · subst h1
      by_cases h2 : pc₁.1 = pc₂.1
      · simp [h2, mul_comm]
      · simp [h2]
    · simp [h1]
  simp_rw [hterm]
  by_cases hblk : pc₁.1 = pc₂.1
  · have hsingle :
        ∑ i : Fin s, ∑ j : Fin k,
          (if i = pc₁.1 ∧ i = pc₂.1 then
            (U l pc₂.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 j *
              star ((U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 j)
          else 0) =
        ∑ j : Fin k,
          (U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 j *
            star ((U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 j) := by
      rw [Finset.sum_eq_single pc₁.1]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [hblk]
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle]
    have hUU : ((U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) *
        (U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜)ᴴ) pc₂.2 pc₁.2 =
        (1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 pc₁.2 := by
      have hunit := (Matrix.mem_unitaryGroup_iff).mp (U l pc₁.1).2
      rw [Matrix.star_eq_conjTranspose] at hunit
      rw [hunit]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hUU
    rw [hUU]
    have hiff : pc₂.2 = pc₁.2 ↔ col₁ = col₂ := by
      constructor
      · intro h2
        apply eCol.symm.injective
        exact Prod.ext hblk h2.symm
      · intro hcol
        have hpc : pc₁ = pc₂ := congrArg eCol.symm hcol
        exact (congrArg Prod.snd hpc).symm
    by_cases heq : col₁ = col₂
    · simp [heq, hiff.mpr heq]
    · have hne : pc₂.2 ≠ pc₁.2 := fun h ↦ heq (hiff.mp h)
      simp [heq, hne]
  · have hzero :
        ∑ i : Fin s, ∑ j : Fin k,
          (if i = pc₁.1 ∧ i = pc₂.1 then
            (U l pc₂.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 j *
              star ((U l pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 j)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      have hfalse : ¬ (i = pc₁.1 ∧ i = pc₂.1) := by
        rintro ⟨rfl, h2⟩; exact hblk h2
      simp [hfalse]
    rw [hzero]
    have hcol : col₁ ≠ col₂ := fun h ↦ hblk (congrArg (fun c ↦ (eCol.symm c).1) h)
    simp [hcol]

/-- The unitary matrix in `Matrix.unitaryGroup (Fin d) 𝕜` corresponding to parallel class `l`
under Construction `ch6:cons:1`. -/
noncomputable def rbdUnitary {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) (l : Fin r) : Matrix.unitaryGroup (Fin d) 𝕜 :=
  ⟨rbdMatrix D U hd l, rbdMatrix_mem_unitaryGroup D U hd l⟩

/-- Underlying matrix of `rbdUnitary`. -/
@[simp]
theorem coe_rbdUnitary {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) (l : Fin r) :
    (rbdUnitary D U hd l : Matrix (Fin d) (Fin d) 𝕜) = rbdMatrix D U hd l := by
  rfl

/-- The family of `r` orthonormal bases of `𝕜^d` obtained from a constant-block-size RBD via
Construction `ch6:cons:1`. -/
noncomputable def rbdBasis {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) (l : Fin r) :
    OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d)) :=
  orthonormalBasisOfUnitary (rbdUnitary D U hd l)

/-- Characterization of `rbdBasis` in terms of `orthonormalBasisOfUnitary`. -/
theorem rbdBasis_eq {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) (l : Fin r) :
    rbdBasis D U hd l = orthonormalBasisOfUnitary (rbdUnitary D U hd l) := by
  rfl

/-- **Cross-basis inner-product bound for Construction `ch6:cons:1`** (Section 2.2 & Section 3.3,
L811): if every entry of `U l₁ i` has norm at most `B₁` and every entry of `U l₂ i` has norm at
most `B₂`, then any two vectors from distinct bases `l₁ ≠ l₂` satisfy
`‖⟪rbdBasis l₁ col₁, rbdBasis l₂ col₂⟫‖ ≤ μ · B₁ · B₂`. -/
theorem rbdBasis_inner_le {𝕜 : Type*} [RCLike 𝕜] {d r s k μ : ℕ}
    (D : ResolvableBlockDesign (Fin d) r s k μ)
    (U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) 𝕜)
    (hd : s * k = d) {l₁ l₂ : Fin r} (hl : l₁ ≠ l₂)
    {B₁ B₂ : ℝ} (hB₁_nn : 0 ≤ B₁) (hB₂_nn : 0 ≤ B₂)
    (hB₁ : ∀ i a j, ‖(U l₁ i : Matrix (Fin k) (Fin k) 𝕜) a j‖ ≤ B₁)
    (hB₂ : ∀ i a j, ‖(U l₂ i : Matrix (Fin k) (Fin k) 𝕜) a j‖ ≤ B₂)
    (col₁ col₂ : Fin d) :
    ‖@inner 𝕜 _ _ (rbdBasis D U hd l₁ col₁) (rbdBasis D U hd l₂ col₂)‖ ≤
      (μ : ℝ) * (B₁ * B₂) := by
  let eCol : Fin s × Fin k ≃ Fin d := finProdFinEquiv.trans (finCongr hd)
  set pc₁ := eCol.symm col₁
  set pc₂ := eCol.symm col₂
  rw [rbdBasis, rbdBasis, inner_orthonormalBasisOfUnitary]
  change ‖((rbdMatrix D U hd l₁)ᴴ * rbdMatrix D U hd l₂) col₁ col₂‖ ≤ (μ : ℝ) * (B₁ * B₂)
  rw [Matrix.mul_apply]
  set S : Finset (Fin d) :=
    (Finset.univ.image (D.elem l₁ pc₁.1)) ∩ (Finset.univ.image (D.elem l₂ pc₂.1))
  have hmem_of_fst : ∀ (l : Fin r) (i : Fin s) (x : Fin d),
      ((D.classEquiv l).symm x).1 = i → x ∈ Finset.univ.image (D.elem l i) := by
    intro l i x hfst
    set p := (D.classEquiv l).symm x
    have hxeq : x = D.elem l i p.2 := by
      rw [← hfst, ← D.classEquiv_apply l p.1 p.2, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hxeq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsum_eq :
      ∑ x : Fin d, (rbdMatrix D U hd l₁)ᴴ col₁ x * rbdMatrix D U hd l₂ x col₂ =
        ∑ x ∈ S, (rbdMatrix D U hd l₁)ᴴ col₁ x * rbdMatrix D U hd l₂ x col₂ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_
    simp only [Matrix.conjTranspose_apply, rbdMatrix_apply]
    change (star (if ((D.classEquiv l₁).symm x).1 = pc₁.1 then
        (U l₁ pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 ((D.classEquiv l₁).symm x).2 else 0)) *
      (if ((D.classEquiv l₂).symm x).1 = pc₂.1 then
        (U l₂ pc₂.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 ((D.classEquiv l₂).symm x).2 else 0) = 0
    by_cases h1 : ((D.classEquiv l₁).symm x).1 = pc₁.1
    · by_cases h2 : ((D.classEquiv l₂).symm x).1 = pc₂.1
      · exfalso
        exact hxS (Finset.mem_inter.mpr ⟨hmem_of_fst l₁ pc₁.1 x h1, hmem_of_fst l₂ pc₂.1 x h2⟩)
      · simp [h2]
    · simp [h1]
  rw [hsum_eq]
  have hterm_le : ∀ x ∈ S,
      ‖(rbdMatrix D U hd l₁)ᴴ col₁ x * rbdMatrix D U hd l₂ x col₂‖ ≤ B₁ * B₂ := by
    intro x _
    rw [norm_mul, Matrix.conjTranspose_apply, norm_star, rbdMatrix_apply, rbdMatrix_apply]
    change ‖if ((D.classEquiv l₁).symm x).1 = pc₁.1 then
        (U l₁ pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 ((D.classEquiv l₁).symm x).2 else 0‖ *
      ‖if ((D.classEquiv l₂).symm x).1 = pc₂.1 then
        (U l₂ pc₂.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 ((D.classEquiv l₂).symm x).2 else 0‖ ≤
      B₁ * B₂
    have hnorm1 : ‖if ((D.classEquiv l₁).symm x).1 = pc₁.1 then
        (U l₁ pc₁.1 : Matrix (Fin k) (Fin k) 𝕜) pc₁.2 ((D.classEquiv l₁).symm x).2
      else 0‖ ≤ B₁ := by
      split_ifs
      · exact hB₁ _ _ _
      · simpa using hB₁_nn
    have hnorm2 : ‖if ((D.classEquiv l₂).symm x).1 = pc₂.1 then
        (U l₂ pc₂.1 : Matrix (Fin k) (Fin k) 𝕜) pc₂.2 ((D.classEquiv l₂).symm x).2
      else 0‖ ≤ B₂ := by
      split_ifs
      · exact hB₂ _ _ _
      · simpa using hB₂_nn
    exact mul_le_mul hnorm1 hnorm2 (norm_nonneg _) hB₁_nn
  have hcard : (S.card : ℝ) ≤ (μ : ℝ) :=
    Nat.cast_le.mpr (D.inter_card_le l₁ l₂ hl pc₁.1 pc₂.1)
  calc ‖∑ x ∈ S, (rbdMatrix D U hd l₁)ᴴ col₁ x * rbdMatrix D U hd l₂ x col₂‖
      ≤ ∑ x ∈ S, ‖(rbdMatrix D U hd l₁)ᴴ col₁ x * rbdMatrix D U hd l₂ x col₂‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ S, (B₁ * B₂) := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * (B₁ * B₂) := by simp
    _ ≤ (μ : ℝ) * (B₁ * B₂) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hB₁_nn hB₂_nn)

/-- Converting a real orthogonal matrix `Y ∈ O(k)` to `Matrix.unitaryGroup (Fin k) ℝ`. -/
def orthogonalToUnitary {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ)
    (hY : Y ∈ Matrix.orthogonalGroup (Fin k) ℝ) : Matrix.unitaryGroup (Fin k) ℝ :=
  ⟨Y, by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_orthogonalGroup_iff _ _).mp hY⟩

/-- Underlying matrix of `orthogonalToUnitary`. -/
@[simp]
theorem coe_orthogonalToUnitary {k : ℕ} (Y : Matrix (Fin k) (Fin k) ℝ)
    (hY : Y ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    (orthogonalToUnitary Y hY : Matrix (Fin k) (Fin k) ℝ) = Y := by
  rfl

/-- Specialization of Construction `ch6:cons:1` to an `ε`-Hadamard matrix `Y` of order `k` and a
`μ = 1` RBD of order `d = k * s`: the resulting `r` real orthonormal bases form a `β`-ARMUB family
with `β = √(s / k) · (1 + ε) ^ 2`. -/
theorem rbdBasis_isBetaARMUB_of_epsHadamard {r s k : ℕ} (hk : 0 < k) (hs : 0 < s)
    (D : ResolvableBlockDesign (Fin (k * s)) r s k 1)
    {Y : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ} (hY : IsEpsHadamard Y ε) (hε : 0 ≤ ε) :
    let U : Fin r → Fin s → Matrix.unitaryGroup (Fin k) ℝ :=
      fun _ _ ↦ orthogonalToUnitary Y hY.mem_orthogonalGroup
    IsBetaARMUB (Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2)
      (rbdBasis D U (mul_comm s k)) := by
  intro U
  rw [isBetaARMUB_iff]
  intro l₁ l₂ hl col₁ col₂
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hB_nn : 0 ≤ (1 + ε) / Real.sqrt k := div_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hB : ∀ (l : Fin r) (i : Fin s) (a j : Fin k),
      ‖(U l i : Matrix (Fin k) (Fin k) ℝ) a j‖ ≤ (1 + ε) / Real.sqrt k := fun _ _ a j ↦ by
    simpa [U, orthogonalToUnitary, Real.norm_eq_abs] using hY.abs_entry_le hk a j
  have hinner := rbdBasis_inner_le D U (mul_comm s k) hl hB_nn hB_nn (hB l₁) (hB l₂) col₁ col₂
  have hrhs : (1 : ℝ) * (((1 + ε) / Real.sqrt k) * ((1 + ε) / Real.sqrt k)) =
      (Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2) / Real.sqrt (k * s : ℕ) := by
    have hsk : Real.sqrt (k * s : ℕ) = Real.sqrt k * Real.sqrt s := by
      rw [Nat.cast_mul, Real.sqrt_mul hk_pos.le]
    have hdiv : Real.sqrt ((s : ℝ) / (k : ℝ)) = Real.sqrt s / Real.sqrt k :=
      Real.sqrt_div hs_pos.le (k : ℝ)
    have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
    have hss_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    rw [hsk, hdiv]
    field_simp [hsk_pos.ne', hss_pos.ne']
  rw [Nat.cast_one] at hinner
  exact hinner.trans_eq hrhs

end RBDConstruction

/-! ### Affine-Plane Resolvable Block Design (`[ak23, Construction 3, Lemma 5]`) -/

section AffinePlaneRBD

/-- **Affine-Plane RBD** (`[ak23, Construction 3, Lemma 5]`): for any prime power `s` and any
`k ≤ s`, there exists a `ResolvableBlockDesign (Fin (k * s)) s s k 1` having `s` parallel classes,
`s` blocks per class of constant size `k`, and cross-class intersection bound `μ = 1`. -/
noncomputable def affinePlaneRBD {k s : ℕ} (hs : IsPrimePow s) (hk : k ≤ s) :
    ResolvableBlockDesign (Fin (k * s)) s s k 1 := by
  classical
  have hpe := (isPrimePow_nat_iff s).mp hs
  let p : ℕ := hpe.choose
  let e : ℕ := hpe.choose_spec.choose
  have hspec : p.Prime ∧ 0 < e ∧ p ^ e = s := hpe.choose_spec.choose_spec
  have : Fact p.Prime := ⟨hspec.1⟩
  let F := GaloisField p e
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e hspec.2.1.ne', hspec.2.2]
  let eF : Fin s ≃ F := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let eX : Fin k × F ≃ Fin (k * s) :=
    (Equiv.prodCongr (Equiv.refl (Fin k)) eF.symm).trans finProdFinEquiv
  let embK : Fin k → F := fun j ↦ eF ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  have hembK_inj : Function.Injective embK := by
    intro j₁ j₂ h
    have h1 := eF.injective h
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  refine
    { elem := fun m c j ↦ eX (j, eF m * embK j + eF c)
      elem_injective := fun m c j₁ j₂ h ↦ by
        have hp := eX.injective h
        exact congrArg Prod.fst hp
      disjoint_in_class := fun m c₁ c₂ hc ↦ by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨j₂, _, h2⟩
        have hp := eX.injective h2
        have hj : j₂ = j₁ := congrArg Prod.fst hp
        subst hj
        have hy : eF m * embK j₂ + eF c₂ = eF m * embK j₂ + eF c₁ := congrArg Prod.snd hp
        have hc' : eF c₂ = eF c₁ := add_left_cancel hy
        exact hc (eF.injective hc').symm
      cover_class := fun m x ↦ by
        let p0 := eX.symm x
        let c := eF.symm (p0.2 - eF m * embK p0.1)
        refine ⟨c, p0.1, ?_⟩
        simp only [c, Equiv.apply_symm_apply, add_sub_cancel, p0]
        exact eX.apply_symm_apply x
      inter_card_le := fun m₁ m₂ hm c₁ c₂ ↦ by
        refine Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
        have huniq : ∀ x ∈ (Finset.univ.image (fun j ↦ eX (j, eF m₁ * embK j + eF c₁))) ∩
            (Finset.univ.image (fun j ↦ eX (j, eF m₂ * embK j + eF c₂))),
            ∃ j : Fin k, x = eX (j, eF m₁ * embK j + eF c₁) ∧
              embK j = (eF m₁ - eF m₂)⁻¹ * (eF c₂ - eF c₁) := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
          rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨j₂, _, h2eq⟩
          have hp := eX.injective h2eq
          have hj : j₂ = j₁ := congrArg Prod.fst hp
          subst hj
          have hy : eF m₂ * embK j₂ + eF c₂ = eF m₁ * embK j₂ + eF c₁ := congrArg Prod.snd hp
          have hdiff_ne : eF m₁ - eF m₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hm (eF.injective h))
          have hlin : (eF m₁ - eF m₂) * embK j₂ = eF c₂ - eF c₁ := by
            linear_combination -hy
          refine ⟨j₂, rfl, ?_⟩
          rw [← hlin, inv_mul_cancel_left₀ hdiff_ne]
        obtain ⟨j₁, rfl, hj₁⟩ := huniq x₁ hx₁
        obtain ⟨j₂, rfl, hj₂⟩ := huniq x₂ hx₂
        have hj : j₁ = j₂ := hembK_inj (hj₁.trans hj₂.symm)
        rw [hj] }

end AffinePlaneRBD

/-! ### Paley Type I Hadamard Matrices (`q ≡ 3 [MOD 4]`) -/

section PaleyHadamard

/-- The Paley Type I Hadamard matrix of order `|F| + 1` over a finite field `F` with
`|F| ≡ 3 (mod 4)`, indexed by `Option F`: row/column `none` is the border `(1, 1, …, 1)` /
`(1, -1, …, -1)ᵀ` and the core `(some a, some b)` entry is `1` if `a = b` and
`quadraticChar F (a - b)` otherwise. -/
noncomputable def paleyMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ :=
  Matrix.of fun r c ↦
    match r, c with
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some a, some b => if a = b then 1 else quadraticChar F (a - b)

/-- Every finite field `F` with `|F| ≡ 3 (mod 4)` has characteristic `≠ 2`. -/
private theorem ringChar_ne_two_of_card_mod_four (F : Type*) [Field F] [Fintype F]
    (hmod : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h2
  have htwo_zero : (2 : F) = 0 := by
    have hrc := ringChar.Nat.cast_ringChar (R := F)
    rw [h2, Nat.cast_ofNat] at hrc
    exact hrc
  have hord : addOrderOf (1 : F) = 2 := by
    rw [addOrderOf_eq_iff (by norm_num : 0 < 2)]
    refine ⟨by simpa [two_nsmul, one_add_one_eq_two] using htwo_zero, fun m hm hmpos ↦ ?_⟩
    have hm1 : m = 1 := by omega
    subst hm1
    simp
  have hdvd : 2 ∣ Fintype.card F := by
    rw [← hord]
    exact addOrderOf_dvd_card
  omega

/-- The Paley Type I matrix over any finite field `F` with `Fintype.card F % 4 = 3` is a real
(integer) Hadamard matrix of order `|F| + 1`. -/
theorem paleyMatrix_isHadamard (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hmod : Fintype.card F % 4 = 3) : (paleyMatrix F).IsHadamard := by
  classical
  have hchar : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four F hmod
  have hneg1 : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.χ₄_nat_three_mod_four hmod]
  have hanti : ∀ x : F, quadraticChar F (-x) = -quadraticChar F x := fun x ↦ by
    rw [show -x = (-1 : F) * x by ring, map_mul, hneg1]; ring
  have hsum_zero : ∑ x : F, quadraticChar F x = 0 := quadraticChar_sum_zero hchar
  have hchi_pm : ∀ x : F, x ≠ 0 → quadraticChar F x = 1 ∨ quadraticChar F x = -1 :=
    fun _ hx ↦ quadraticChar_dichotomy hx
  have hchi_sq : ∀ x : F, x ≠ 0 → quadraticChar F x * quadraticChar F x = 1 := by
    intro x hx
    rcases hchi_pm x hx with h | h <;> simp [h]
  have hcard_reg : IsRegular (Fintype.card (Option F) : ℤ) := by
    have hne : (Fintype.card (Option F) : ℤ) ≠ 0 := by
      simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]
      omega
    exact ⟨fun a b h ↦ mul_left_cancel₀ hne h, fun a b h ↦ mul_right_cancel₀ hne h⟩
  rw [Matrix.isHadamard_iff_mul_conjTranspose hcard_reg]
  refine ⟨fun r c ↦ ?_, ?_⟩
  · cases r with
    | none =>
      cases c with
      | none => simp [paleyMatrix]
      | some _ => simp [paleyMatrix]
    | some a =>
      cases c with
      | none => simp [paleyMatrix, Unitary.mem_iff]
      | some b =>
        simp only [paleyMatrix, Matrix.of_apply]
        split_ifs with hab
        · simp
        · rcases hchi_pm (a - b) (sub_ne_zero.mpr hab) with h | h <;> simp [h, Unitary.mem_iff]
  · ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fintype.sum_option, Fintype.card_option]
    cases r with
    | none =>
      cases c with
      | none =>
        simp [paleyMatrix]
        ring
      | some a =>
        simp only [paleyMatrix, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero,
          one_mul, mul_neg, mul_one]
        have hsum_a : ∑ b : F, (if a = b then (1 : ℤ) else quadraticChar F (a - b)) = 1 := by
          have heq : ∀ b : F, (if a = b then (1 : ℤ) else quadraticChar F (a - b)) =
              (if b = a then 1 else 0) + quadraticChar F (a - b) := fun b ↦ by
            by_cases hba : b = a
            · subst hba; simp
            · have hab : a ≠ b := Ne.symm hba
              simp [hba, hab]
          simp_rw [heq, Finset.sum_add_distrib]
          have h1 : ∑ b : F, (if b = a then (1 : ℤ) else 0) = 1 := by simp
          have h2 : ∑ b : F, quadraticChar F (a - b) = 0 := by
            rw [← hsum_zero]
            exact Equiv.sum_comp (Equiv.subLeft a) (fun x : F ↦ quadraticChar F x)
          omega
        rw [hsum_a]
        ring
    | some a =>
      cases c with
      | none =>
        simp only [paleyMatrix, Matrix.of_apply, reduceCtorEq, ↓reduceIte, mul_zero, mul_one]
        have hsum_a : ∑ b : F, (if a = b then (1 : ℤ) else quadraticChar F (a - b)) = 1 := by
          have heq : ∀ b : F, (if a = b then (1 : ℤ) else quadraticChar F (a - b)) =
              (if b = a then 1 else 0) + quadraticChar F (a - b) := fun b ↦ by
            by_cases hba : b = a
            · subst hba; simp
            · have hab : a ≠ b := Ne.symm hba
              simp [hba, hab]
          simp_rw [heq, Finset.sum_add_distrib]
          have h1 : ∑ b : F, (if b = a then (1 : ℤ) else 0) = 1 := by simp
          have h2 : ∑ b : F, quadraticChar F (a - b) = 0 := by
            rw [← hsum_zero]
            exact Equiv.sum_comp (Equiv.subLeft a) (fun x : F ↦ quadraticChar F x)
          omega
        rw [hsum_a]
        ring
      | some c =>
        simp only [paleyMatrix, Matrix.of_apply, Option.some.injEq]
        by_cases hac : a = c
        · subst hac
          simp only [↓reduceIte, mul_one, neg_mul, one_mul, neg_neg]
          have hsq1 : ∀ b : F,
              (if a = b then (1 : ℤ) else quadraticChar F (a - b)) *
                (if a = b then 1 else quadraticChar F (a - b)) = 1 := fun b ↦ by
            by_cases hab : a = b
            · simp [hab]
            · simp only [hab, ↓reduceIte]
              exact hchi_sq (a - b) (sub_ne_zero.mpr hab)
          simp_rw [hsq1]
          simp
          ring
        · simp only [hac, ↓reduceIte, mul_zero, neg_mul, one_mul, neg_neg]
          have hterm : ∀ b : F,
              (if a = b then (1 : ℤ) else quadraticChar F (a - b)) *
                (if c = b then 1 else quadraticChar F (c - b)) =
              (if b = a then quadraticChar F (c - a) else 0) +
              (if b = c then quadraticChar F (a - c) else 0) +
              quadraticChar F (a - b) * quadraticChar F (c - b) := fun b ↦ by
            by_cases hba : b = a
            · subst hba
              have hcb : c ≠ b := Ne.symm hac
              simp [hac, hcb]
            · by_cases hbc : b = c
              · subst hbc
                simp [hac, hba]
              · have hab : a ≠ b := Ne.symm hba
                have hcb : c ≠ b := Ne.symm hbc
                simp [hba, hbc, hab, hcb]
          simp_rw [hterm, Finset.sum_add_distrib]
          have hca_cancel :
              (∑ b : F, if b = a then quadraticChar F (c - a) else 0) +
                (∑ b : F, if b = c then quadraticChar F (a - c) else 0) = 0 := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have : c - a = -(a - c) := by ring
            rw [this, hanti]
            ring
          have hcorr : ∑ b : F, quadraticChar F (a - b) * quadraticChar F (c - b) = -1 := by
            have hshift :
                ∑ b : F, quadraticChar F (a - b) * quadraticChar F (c - b) =
                  ∑ x : F, quadraticChar F x * quadraticChar F (x + (c - a)) := by
              have hcomp := Equiv.sum_comp (Equiv.subLeft a)
                (fun x : F ↦ quadraticChar F x * quadraticChar F (x + (c - a)))
              rw [← hcomp]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [Equiv.subLeft_apply]
              have hring : a - b + (c - a) = c - b := by ring
              rw [hring]
            rw [hshift]
            have herase0 :
                ∑ x : F, quadraticChar F x * quadraticChar F (x + (c - a)) =
                  ∑ x ∈ Finset.univ.erase (0 : F),
                    quadraticChar F x * quadraticChar F (x + (c - a)) := by
              rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : F))]
              simp
            rw [herase0]
            have hsimp :
                ∑ x ∈ Finset.univ.erase (0 : F),
                    quadraticChar F x * quadraticChar F (x + (c - a)) =
                  ∑ x ∈ Finset.univ.erase (0 : F),
                    quadraticChar F (1 + (c - a) * x⁻¹) := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
              have hfac : x + (c - a) = x * (1 + (c - a) * x⁻¹) := by
                field_simp [hx0]
              rw [hfac, map_mul, ← mul_assoc, hchi_sq x hx0, one_mul]
            rw [hsimp]
            have hca0 : c - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hac)
            have hbij :
                ∑ x ∈ Finset.univ.erase (0 : F), quadraticChar F (1 + (c - a) * x⁻¹) =
                  ∑ u ∈ Finset.univ.erase (1 : F), quadraticChar F u := by
              refine Finset.sum_bij (fun x _ ↦ 1 + (c - a) * x⁻¹) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro x hx
                have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
                refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
                intro heq
                have : (c - a) * x⁻¹ = 0 := by linear_combination heq
                exact mul_ne_zero hca0 (inv_ne_zero hx0) this
              · intro x₁ hx₁ x₂ hx₂ heq
                have hx₁0 : x₁ ≠ 0 := (Finset.mem_erase.mp hx₁).1
                have hx₂0 : x₂ ≠ 0 := (Finset.mem_erase.mp hx₂).1
                have hinv : (c - a) * x₁⁻¹ = (c - a) * x₂⁻¹ := add_left_cancel heq
                exact inv_injective (mul_left_cancel₀ hca0 hinv)
              · intro u hu
                have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
                have hu_sub : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
                refine ⟨(u - 1)⁻¹ * (c - a),
                  Finset.mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hu_sub) hca0, Finset.mem_univ _⟩,
                  ?_⟩
                field_simp [hu_sub, hca0]
                ring
            rw [hbij, Finset.sum_erase_eq_sub (Finset.mem_univ (1 : F)), hsum_zero, map_one]
            ring
          omega

/-- **Unconditional Paley Type I Hadamard existence**: for every prime power `q ≡ 3 (mod 4)`,
there exists a `(q + 1) × (q + 1)` real (integer) Hadamard matrix. -/
theorem exists_paley_hadamard {q : ℕ} (hq : IsPrimePow q) (hmod : q % 4 = 3) :
    ∃ H : Matrix (Fin (q + 1)) (Fin (q + 1)) ℤ, H.IsHadamard := by
  classical
  obtain ⟨p, e, hp, he, hpe⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e he.ne', hpe]
  have hFmod : Fintype.card F % 4 = 3 := by rw [hcard]; exact hmod
  let eOpt : Fin (q + 1) ≃ Option F :=
    Fintype.equivOfCardEq (by simp [Fintype.card_option, hcard])
  refine ⟨(paleyMatrix F).submatrix eOpt eOpt, ?_⟩
  exact (Matrix.isHadamard_submatrix_equiv_iff eOpt eOpt).mpr (paleyMatrix_isHadamard F hFmod)

end PaleyHadamard

/-! ### Theorem `ch6:ARMUB` (Section 3.3) -/

section TheoremARMUB

/-- **Theorem `ch6:ARMUB` (exact finite-dimensional construction)**: for `0 < k < s` with `s` a
prime power and any `ε`-Hadamard matrix `Y` of order `k` (`0 ≤ ε`), Construction `ch6:cons:1`
together with the affine-plane RBD produces `s ≥ ⌈√(k * s)⌉` many real orthonormal bases in
`ℝ^(k * s)` forming a `β`-ARMUB family with `β = √(s / k) · (1 + ε) ^ 2`. -/
theorem armub_of_epsHadamard {k s : ℕ} (hk : 0 < k) (hks : k < s) (hs : IsPrimePow s)
    {Y : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ} (hY : IsEpsHadamard Y ε) (hε : 0 ≤ ε) :
    ∃ M : Fin s → OrthonormalBasis (Fin (k * s)) ℝ (EuclideanSpace ℝ (Fin (k * s))),
      IsBetaARMUB (Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2) M ∧
      ⌈Real.sqrt (k * s : ℕ)⌉₊ ≤ s := by
  let D := affinePlaneRBD hs hks.le
  let U : Fin s → Fin s → Matrix.unitaryGroup (Fin k) ℝ :=
    fun _ _ ↦ orthogonalToUnitary Y hY.mem_orthogonalGroup
  refine ⟨rbdBasis D U (mul_comm s k),
    rbdBasis_isBetaARMUB_of_epsHadamard hk (by omega) D hY hε, ?_⟩
  rw [Nat.ceil_le, Real.sqrt_le_iff]
  refine ⟨Nat.cast_nonneg s, ?_⟩
  have hks' : (k : ℝ) ≤ s := Nat.cast_le.mpr hks.le
  have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  rw [Nat.cast_mul, sq]
  exact mul_le_mul_of_nonneg_right hks' hs_nn

/-- **Theorem `ch6:ARMUB` (asymptotic `1 + O(d ^ (-1/4))` bound)**: whenever `1 ≤ k < s ≤ 2k`,
`s - k ≤ C₁ · √k`, and `0 ≤ ε ≤ min 1 (C₂ / √k)`, the ARMUB parameter
`β = √(s / k) · (1 + ε) ^ 2` satisfies
`β ≤ 1 + (C₁ + 6 · C₂ + 3 · C₁ · C₂) · (k * s) ^ (-1/4)`. -/
theorem armub_beta_asymptotic {k s : ℕ} (hk : 1 ≤ k) (hks : k < s) (hs2k : s ≤ 2 * k)
    {C₁ C₂ ε : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hgap : (s : ℝ) - k ≤ C₁ * Real.sqrt k)
    (hε_nn : 0 ≤ ε) (hε_le1 : ε ≤ 1) (hε_le : ε ≤ C₂ / Real.sqrt k) :
    Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2 ≤
      1 + (C₁ + 6 * C₂ + 3 * C₁ * C₂) * ((k * s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hsk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsk_ge1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) hk_pos.le]
    exact_mod_cast hk
  have hsqrt_le : Real.sqrt ((s : ℝ) / (k : ℝ)) ≤ 1 + (C₁ / 2) / Real.sqrt k := by
    have hgap_div : ((s : ℝ) - k) / k ≤ C₁ / Real.sqrt k := by
      rw [div_le_div_iff₀ hk_pos hsk_pos]
      have hsq : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
      nlinarith
    have h1 : (s : ℝ) / (k : ℝ) ≤ (1 + (C₁ / 2) / Real.sqrt k) ^ 2 := by
      have hdiv : (s : ℝ) / (k : ℝ) = 1 + ((s : ℝ) - k) / k := by
        field_simp [hk_pos.ne']
        ring
      have hsq : (1 + (C₁ / 2) / Real.sqrt k) ^ 2 =
          1 + C₁ / Real.sqrt k + ((C₁ / 2) / Real.sqrt k) ^ 2 := by ring
      have hnn : 0 ≤ ((C₁ / 2) / Real.sqrt k) ^ 2 := sq_nonneg _
      linarith
    exact Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
  have heps_sq : (1 + ε) ^ 2 ≤ 1 + (3 * C₂) / Real.sqrt k := by
    have h1 : (1 + ε) ^ 2 ≤ 1 + 3 * ε := by nlinarith
    have h2 : 3 * ε ≤ (3 * C₂) / Real.sqrt k := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hε_le (by norm_num)
    linarith
  have hprod_le : Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2 ≤
      1 + (C₁ / 2 + 3 * C₂ + 3 / 2 * C₁ * C₂) / Real.sqrt k := by
    have hmul := mul_le_mul hsqrt_le heps_sq (sq_nonneg _) (by positivity)
    have hinv_le1 : 1 / (Real.sqrt k) ^ 2 ≤ 1 / Real.sqrt k := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hsk_pos) hsk_pos]
      nlinarith
    have hcross : ((C₁ / 2) / Real.sqrt k) * ((3 * C₂) / Real.sqrt k) ≤
        (3 / 2 * C₁ * C₂) / Real.sqrt k := by
      have heq1 : ((C₁ / 2) / Real.sqrt k) * ((3 * C₂) / Real.sqrt k) =
          (3 / 2 * C₁ * C₂) * (1 / (Real.sqrt k) ^ 2) := by ring
      have heq2 : (3 / 2 * C₁ * C₂) / Real.sqrt k = (3 / 2 * C₁ * C₂) * (1 / Real.sqrt k) := by
        ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hinv_le1 (by positivity)
    have hexp : (1 + (C₁ / 2) / Real.sqrt k) * (1 + (3 * C₂) / Real.sqrt k) =
        1 + (C₁ / 2 + 3 * C₂) / Real.sqrt k +
          ((C₁ / 2) / Real.sqrt k) * ((3 * C₂) / Real.sqrt k) := by ring
    have hadd : (C₁ / 2 + 3 * C₂) / Real.sqrt k + (3 / 2 * C₁ * C₂) / Real.sqrt k =
        (C₁ / 2 + 3 * C₂ + 3 / 2 * C₁ * C₂) / Real.sqrt k := by ring
    linarith
  have hd_pos : (0 : ℝ) < (k * s : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hd_rpow_le : ((k * s : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt k := by
    have hpow4 : ((k * s : ℕ) : ℝ) ≤ (2 * Real.sqrt k) ^ (4 : ℕ) := by
      have hsq : (2 * Real.sqrt k) ^ (4 : ℕ) = 16 * (k : ℝ) ^ 2 := by
        calc (2 * Real.sqrt k) ^ (4 : ℕ)
            = 16 * ((Real.sqrt k) ^ 2) ^ 2 := by ring
          _ = 16 * (k : ℝ) ^ 2 := by rw [Real.sq_sqrt hk_pos.le]
      rw [hsq, Nat.cast_mul]
      have hs2 : (s : ℝ) ≤ 2 * k := by exact_mod_cast hs2k
      nlinarith
    have hmono := Real.rpow_le_rpow hd_pos.le hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hcancel : ((2 * Real.sqrt k) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 2 * Real.sqrt k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hinv_sk : 1 / Real.sqrt k ≤ 2 * ((k * s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hd_pos.le, mul_comm, ← div_eq_inv_mul]
    rw [div_le_div_iff₀ hsk_pos (Real.rpow_pos_of_pos hd_pos _)]
    linarith
  have hcoeff_nn : 0 ≤ C₁ / 2 + 3 * C₂ + 3 / 2 * C₁ * C₂ := by positivity
  have hfinal : (C₁ / 2 + 3 * C₂ + 3 / 2 * C₁ * C₂) / Real.sqrt k ≤
      (C₁ + 6 * C₂ + 3 * C₁ * C₂) * ((k * s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc (C₁ / 2 + 3 * C₂ + 3 / 2 * C₁ * C₂) / Real.sqrt k
        = (C₁ / 2 + 3 * C₂ + 3 / 2 * C₁ * C₂) * (1 / Real.sqrt k) := by ring
      _ ≤ (C₁ / 2 + 3 * C₂ + 3 / 2 * C₁ * C₂) * (2 * ((k * s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_sk hcoeff_nn
      _ = (C₁ + 6 * C₂ + 3 * C₁ * C₂) * ((k * s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
  linarith

/-- Odd powers of `3` satisfy `3 ^ (2m + 1) % 4 = 3`. -/
private theorem three_pow_odd_mod_four (m : ℕ) : 3 ^ (2 * m + 1) % 4 = 3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hpow : 3 ^ (2 * (m + 1) + 1) = 9 * 3 ^ (2 * m + 1) := by ring
    rw [hpow, Nat.mul_mod, ih]

private theorem odd_mul_not_four_dvd {k s : ℕ} (hk : Odd k) (hs : Odd s) :
    Odd (k * s) ∧ ¬ 4 ∣ k * s := by
  have hodd : Odd (k * s) := hk.mul hs
  refine ⟨hodd, fun ⟨q, hq⟩ ↦ ?_⟩
  rcases hodd with ⟨r, hr⟩
  omega

/-- **Theorem `ch6:ARMUB` (Unconditional infinite class of odd dimensions `d ≢ 0 (mod 4)`)**:
there is an explicit constant `C = 98` such that for every `N : ℕ`, there exist `k < s` with `s`
an odd prime power and `d = k * s ≥ N` odd (`2 < d`, `¬ 4 ∣ d`, so no pair of exact real MUBs
exists in `ℝ^d`), together with `s ≥ ⌈√d⌉` real orthonormal bases forming a `β`-ARMUB family with
`β ≤ 1 + 98 · d ^ (-1/4)` and `β < 2`. -/
theorem exists_infinite_odd_armub_not_dvd_four :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ k s : ℕ,
      let d := k * s
      N ≤ d ∧ 2 < d ∧ Odd d ∧ ¬ 4 ∣ d ∧
      k < s ∧ IsPrimePow s ∧ Odd s ∧ ⌈Real.sqrt d⌉₊ ≤ s ∧
      (¬ ∃ M₁ M₂ : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
          AreMutuallyUnbiased M₁ M₂) ∧
      ∃ (β : ℝ) (M : Fin s → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        IsBetaARMUB β M ∧ β ≤ 1 + C * (d : ℝ) ^ (-(1 / 4 : ℝ)) ∧ β < 2 := by
  refine ⟨98, by norm_num, fun N ↦ ?_⟩
  let m : ℕ := N + 3
  let s : ℕ := 3 ^ (2 * m + 1)
  have hs_pp : IsPrimePow s := (Nat.prime_three.isPrimePow).pow (by omega)
  have hs_mod : s % 4 = 3 := three_pow_odd_mod_four m
  have hs_ge : 2187 ≤ s := by
    have hpow : 3 ^ 7 ≤ 3 ^ (2 * m + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega : 7 ≤ 2 * m + 1)
    exact (by norm_num : 2187 = 3 ^ 7) ▸ hpow
  have hs_ge_N : N ≤ s := by
    have h1 : 2 * m + 1 < s := Nat.lt_pow_self (by norm_num : 1 < 3)
    omega
  let n : ℕ := (s + 1) / 4
  have h4n : 4 * n = s + 1 := by omega
  have hn_ge : 547 ≤ n := by omega
  let k : ℕ := 4 * n - 3
  have hk_eq : k = s - 2 := by omega
  have hk_ge : 2185 ≤ k := by omega
  have hks : k < s := by omega
  have hs2k : s ≤ 2 * k := by omega
  have hs_odd : Odd s := ⟨s / 2, by omega⟩
  obtain ⟨hd_odd, hd_not4⟩ := odd_mul_not_four_dvd (k := k) ⟨k / 2, by omega⟩ hs_odd
  have hd_ge_N : N ≤ k * s := le_trans hs_ge_N (Nat.le_mul_of_pos_left s (by omega))
  have hd_gt2 : 2 < k * s := by nlinarith
  obtain ⟨H0, hH0⟩ := exists_paley_hadamard hs_pp hs_mod
  let eH : Fin (4 * n) ≃ Fin (s + 1) := finCongr h4n
  let H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ := H0.submatrix eH eH
  have hH : H.IsHadamard := (Matrix.isHadamard_submatrix_equiv_iff eH eH).mpr hH0
  obtain ⟨Y, hY, hdev_lt, hdev_lt1⟩ :=
    exists_epsHadamard_four_mul_sub (n := n) (t := 3) (by omega) (Or.inr (Or.inr rfl)) hH
  set ε := hadamardDeviation Y
  have hε_nn : 0 ≤ ε := hadamardDeviation_nonneg Y
  have hε_lt1 : ε < 1 := hdev_lt1 (Or.inr (Or.inr (Or.inr (by omega))))
  have hε_lt4 : ε < 4 / Real.sqrt n := by simpa [rhoCoeff_three] using hdev_lt
  obtain ⟨M, hM, hceil⟩ := armub_of_epsHadamard (by omega) hks hs_pp hY hε_nn
  refine ⟨k, s, hd_ge_N, hd_gt2, hd_odd, hd_not4, hks, hs_pp, hs_odd, hceil,
    not_exists_real_mub_pair_of_not_four_dvd hd_gt2 hd_not4,
    Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2, M, hM, ?_, ?_⟩
  · have hε_le8 : ε ≤ 8 / Real.sqrt k := by
      have hkn : (k : ℝ) ≤ 4 * n := by exact_mod_cast (by omega : k ≤ 4 * n)
      have hsqrt_le : Real.sqrt k ≤ 2 * Real.sqrt n := by
        rw [← sqrt_four_mul n]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ 4 * n))
      have h4_le : 4 / Real.sqrt n ≤ 8 / Real.sqrt k := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))
          (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k)))]
        linarith
      exact hε_lt4.le.trans h4_le
    have hgap : (s : ℝ) - k ≤ 2 * Real.sqrt k := by
      have hdiff : (s : ℝ) - k = 2 := by
        have : s = k + 2 := by omega
        rw [this, Nat.cast_add, Nat.cast_ofNat]; ring
      have h1 : (1 : ℝ) ≤ Real.sqrt k := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hasym := armub_beta_asymptotic (by omega : 1 ≤ k) hks hs2k
      (C₁ := 2) (C₂ := 8) (by norm_num) (by norm_num) hgap hε_nn hε_lt1.le hε_le8
    have h98 : (2 : ℝ) + 6 * 8 + 3 * 2 * 8 = 98 := by norm_num
    rwa [h98] at hasym
  · have hn_sqrt : (23 : ℝ) < Real.sqrt n := by
      rw [Real.lt_sqrt (by norm_num)]
      exact_mod_cast (by omega : 529 < n)
    have hε_small : ε < 1 / 5 := by
      have : 4 / Real.sqrt n < 1 / 5 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hrat_lt : Real.sqrt ((s : ℝ) / (k : ℝ)) < 5 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))]
      have hks_cast : (s : ℝ) = k + 2 := by
        have : s = k + 2 := by omega
        rw [this, Nat.cast_add, Nat.cast_ofNat]
      have hk_cast : (2185 : ℝ) ≤ k := by exact_mod_cast hk_ge
      nlinarith
    have hsq_lt : (1 + ε) ^ 2 < 3 / 2 := by nlinarith
    have hsqrt_nn : 0 ≤ Real.sqrt ((s : ℝ) / (k : ℝ)) := Real.sqrt_nonneg _
    nlinarith

/-- **Theorem `ch6:ARMUB` (Unconditional infinite class of dimensions `d ≡ 2 (mod 4)`)**:
using Paley Type I Hadamard matrices `H_{3^(2m+1) + 1}` and the `t = 2` reduction yields an
unconditional infinite class of dimensions `d ≡ 2 (mod 4)` (`¬ 4 ∣ d`) with `s ≥ ⌈√d⌉` many
`β`-ARMUBs satisfying `β ≤ 1 + 37 · d ^ (-1/4)` and `β < 2`. -/
theorem exists_infinite_two_mod_four_armub :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ k s : ℕ,
      let d := k * s
      N ≤ d ∧ 2 < d ∧ d % 4 = 2 ∧ ¬ 4 ∣ d ∧
      k < s ∧ IsPrimePow s ∧ Odd s ∧ ⌈Real.sqrt d⌉₊ ≤ s ∧
      (¬ ∃ M₁ M₂ : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
          AreMutuallyUnbiased M₁ M₂) ∧
      ∃ (β : ℝ) (M : Fin s → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        IsBetaARMUB β M ∧ β ≤ 1 + C * (d : ℝ) ^ (-(1 / 4 : ℝ)) ∧ β < 2 := by
  refine ⟨37, by norm_num, fun N ↦ ?_⟩
  let m : ℕ := N + 2
  let s : ℕ := 3 ^ (2 * m + 1)
  have hs_pp : IsPrimePow s := (Nat.prime_three.isPrimePow).pow (by omega)
  have hs_mod : s % 4 = 3 := three_pow_odd_mod_four m
  have hs_ge : 243 ≤ s := by
    have hpow : 3 ^ 5 ≤ 3 ^ (2 * m + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ 2 * m + 1)
    exact (by norm_num : 243 = 3 ^ 5) ▸ hpow
  have hs_ge_N : N ≤ s := by
    have h1 : 2 * m + 1 < s := Nat.lt_pow_self (by norm_num : 1 < 3)
    omega
  let n : ℕ := (s + 1) / 4
  have h4n : 4 * n = s + 1 := by omega
  have hn_ge : 61 ≤ n := by omega
  let k : ℕ := 4 * n - 2
  have hk_ge : 242 ≤ k := by omega
  have hks : k < s := by omega
  have hs2k : s ≤ 2 * k := by omega
  have hs_odd : Odd s := ⟨s / 2, by omega⟩
  have hk_mod : k % 4 = 2 := by omega
  have hd_mod : (k * s) % 4 = 2 := by rw [Nat.mul_mod, hk_mod, hs_mod]
  have hd_not4 : ¬ 4 ∣ k * s := by omega
  have hd_ge_N : N ≤ k * s := le_trans hs_ge_N (Nat.le_mul_of_pos_left s (by omega))
  have hd_gt2 : 2 < k * s := by nlinarith
  obtain ⟨H0, hH0⟩ := exists_paley_hadamard hs_pp hs_mod
  let eH : Fin (4 * n) ≃ Fin (s + 1) := finCongr h4n
  let H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ := H0.submatrix eH eH
  have hH : H.IsHadamard := (Matrix.isHadamard_submatrix_equiv_iff eH eH).mpr hH0
  obtain ⟨Y, hY, hdev_lt, hdev_lt1⟩ :=
    exists_epsHadamard_four_mul_sub (n := n) (t := 2) (by omega) (Or.inr (Or.inl rfl)) hH
  set ε := hadamardDeviation Y
  have hε_nn : 0 ≤ ε := hadamardDeviation_nonneg Y
  have hε_lt1 : ε < 1 := hdev_lt1 (Or.inr (Or.inl rfl))
  have hε_lt2 : ε < 2 / Real.sqrt n := by simpa [rhoCoeff_two] using hdev_lt
  obtain ⟨M, hM, hceil⟩ := armub_of_epsHadamard (by omega) hks hs_pp hY hε_nn
  refine ⟨k, s, hd_ge_N, hd_gt2, hd_mod, hd_not4, hks, hs_pp, hs_odd, hceil,
    not_exists_real_mub_pair_of_not_four_dvd hd_gt2 hd_not4,
    Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2, M, hM, ?_, ?_⟩
  · have hε_le4 : ε ≤ 4 / Real.sqrt k := by
      have hsqrt_le : Real.sqrt k ≤ 2 * Real.sqrt n := by
        rw [← sqrt_four_mul n]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ 4 * n))
      have h2_le : 2 / Real.sqrt n ≤ 4 / Real.sqrt k := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n)))
          (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k)))]
        linarith
      exact hε_lt2.le.trans h2_le
    have hgap : (s : ℝ) - k ≤ 1 * Real.sqrt k := by
      have hdiff : (s : ℝ) - k = 1 := by
        have : s = k + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]; ring
      have h1 : (1 : ℝ) ≤ Real.sqrt k := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hasym := armub_beta_asymptotic (by omega : 1 ≤ k) hks hs2k
      (C₁ := 1) (C₂ := 4) (by norm_num) (by norm_num) hgap hε_nn hε_lt1.le hε_le4
    have h37 : (1 : ℝ) + 6 * 4 + 3 * 1 * 4 = 37 := by norm_num
    rwa [h37] at hasym
  · have hn_sqrt : (7 : ℝ) < Real.sqrt n := by
      rw [Real.lt_sqrt (by norm_num)]
      exact_mod_cast (by omega : 49 < n)
    have hε_small : ε < 2 / 7 := by
      have : 2 / Real.sqrt n < 2 / 7 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hrat_lt : Real.sqrt ((s : ℝ) / (k : ℝ)) < 11 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))]
      have hks_cast : (s : ℝ) = k + 1 := by
        have : s = k + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      have hk_cast : (242 : ℝ) ≤ k := by exact_mod_cast hk_ge
      nlinarith
    have hsq_lt : (1 + ε) ^ 2 < 17 / 10 := by nlinarith
    have hsqrt_nn : 0 ≤ Real.sqrt ((s : ℝ) / (k : ℝ)) := Real.sqrt_nonneg _
    nlinarith

/-- **Unconditional `t = 1` infinite class of odd dimensions with `β < 2`**: combining Sylvester
Hadamard matrices `H_{2^(m+4)}` (`t = 1`, `k = 2^(m+4) - 1`) with Bertrand's postulate yields an
unconditional infinite class of odd dimensions `d = k * s` (`s` an odd prime) with `s ≥ ⌈√d⌉` many
`β`-ARMUBs and `β < 2`. -/
theorem exists_infinite_t1_armub_lt_two (N : ℕ) :
    ∃ k s : ℕ,
      let d := k * s
      N ≤ d ∧ 2 < d ∧ Odd d ∧ ¬ 4 ∣ d ∧
      k < s ∧ s.Prime ∧ Odd s ∧ ⌈Real.sqrt d⌉₊ ≤ s ∧
      ∃ (β : ℝ) (M : Fin s → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        IsBetaARMUB β M ∧ β < 2 := by
  let m : ℕ := N + 6
  let n : ℕ := 2 ^ (m - 2)
  have h4n : 4 * n = 2 ^ m := by
    have hm2 : m = (m - 2) + 2 := by omega
    conv_rhs => rw [hm2, pow_add]
    ring
  have hn_ge : 16 ≤ n := by
    have hpow : 2 ^ 4 ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (by norm_num : 16 = 2 ^ 4) ▸ hpow
  let k : ℕ := 4 * n - 1
  have hk_ge : 63 ≤ k := by omega
  have hk_ge_N : N ≤ k := by
    have h1 : m < 2 ^ m := Nat.lt_pow_self (by norm_num : 1 < 2)
    omega
  obtain ⟨s, hs_prime, hks, hs2k⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  have hs_odd : Odd s := hs_prime.odd_of_ne_two (by omega)
  obtain ⟨hd_odd, hd_not4⟩ := odd_mul_not_four_dvd (k := k) ⟨k / 2, by omega⟩ hs_odd
  let eH : Fin (4 * n) ≃ Fin (2 ^ m) := finCongr h4n
  let H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ :=
    (Matrix.sylvesterHadamard ℤ m).submatrix eH eH
  have hH : H.IsHadamard :=
    (Matrix.isHadamard_submatrix_equiv_iff eH eH).mpr (Matrix.isHadamard_sylvesterHadamard ℤ m)
  obtain ⟨Y, hY, hdev_lt, _⟩ :=
    exists_epsHadamard_four_mul_sub (n := n) (t := 1) (by omega) (Or.inl rfl) hH
  set ε := hadamardDeviation Y
  have hε_nn : 0 ≤ ε := hadamardDeviation_nonneg Y
  have hε_lt : ε < 1 / (2 * Real.sqrt n) := by
    rw [rhoCoeff_one, div_div] at hdev_lt
    exact hdev_lt
  obtain ⟨M, hM, hceil⟩ := armub_of_epsHadamard (by omega) hks hs_prime.isPrimePow hY hε_nn
  refine ⟨k, s, le_trans hk_ge_N (Nat.le_mul_of_pos_right k (by omega)), by nlinarith,
    hd_odd, hd_not4, hks, hs_prime, hs_odd, hceil,
    Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2, M, hM, ?_⟩
  have hn_sqrt : (4 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast hn_ge
  have hε_small : ε < 1 / 8 := by
    have : 1 / (2 * Real.sqrt n) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hrat_le : Real.sqrt ((s : ℝ) / (k : ℝ)) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))]
    exact_mod_cast hs2k
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq_lt : (1 + ε) ^ 2 < 4 / 3 := by nlinarith
  have hsqrt_nn : 0 ≤ Real.sqrt ((s : ℝ) / (k : ℝ)) := Real.sqrt_nonneg _
  nlinarith

/-- **Conditional `t = 1` asymptotic `1 + O(d ^ (-1/4))` corollary under `HadamardConjecture`**:
assuming the Real Hadamard Conjecture, for every `N : ℕ` one obtains `d = (4n - 1) * s ≥ N`
(`s` an odd prime power, `Odd d`, `¬ 4 ∣ d`) with `s ≥ ⌈√d⌉` many `β`-ARMUBs satisfying
`β ≤ 1 + 22 · d ^ (-1/4)` and `β < 2`. -/
theorem exists_infinite_t1_armub_of_hadamardConjecture (hHC : HadamardConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ k s : ℕ,
      let d := k * s
      N ≤ d ∧ 2 < d ∧ Odd d ∧ ¬ 4 ∣ d ∧
      k < s ∧ IsPrimePow s ∧ Odd s ∧ ⌈Real.sqrt d⌉₊ ≤ s ∧
      ∃ (β : ℝ) (M : Fin s → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))),
        IsBetaARMUB β M ∧ β ≤ 1 + C * (d : ℝ) ^ (-(1 / 4 : ℝ)) ∧ β < 2 := by
  refine ⟨22, by norm_num, fun N ↦ ?_⟩
  let m : ℕ := N + 3
  let s : ℕ := 3 ^ (m + 1)
  have hs_pp : IsPrimePow s := (Nat.prime_three.isPrimePow).pow (by omega)
  have hs_ge : 81 ≤ s := by
    have hpow : 3 ^ 4 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (by norm_num : 81 = 3 ^ 4) ▸ hpow
  have hs_ge_N : N ≤ s := by
    have h1 : m + 1 < s := Nat.lt_pow_self (by norm_num : 1 < 3)
    omega
  have hs_odd : Odd s := by
    have h3 : Odd (3 : ℕ) := ⟨1, rfl⟩
    exact h3.pow
  let n : ℕ := s / 4
  have hn_ge : 20 ≤ n := by omega
  let k : ℕ := 4 * n - 1
  have hk_ge : 79 ≤ k := by omega
  have hks : k < s := by omega
  have hgap_nat : s - k ≤ 4 := by omega
  have hs2k : s ≤ 2 * k := by omega
  obtain ⟨hd_odd, hd_not4⟩ := odd_mul_not_four_dvd (k := k) ⟨k / 2, by omega⟩ hs_odd
  obtain ⟨H, hH⟩ := hadamardConjecture_iff.mp hHC n (by omega)
  obtain ⟨Y, hY, hdev_lt, hdev_lt1⟩ :=
    exists_epsHadamard_four_mul_sub (n := n) (t := 1) (by omega) (Or.inl rfl) hH
  set ε := hadamardDeviation Y
  have hε_nn : 0 ≤ ε := hadamardDeviation_nonneg Y
  have hε_lt1 : ε < 1 := hdev_lt1 (Or.inl rfl)
  have hε_lt : ε < 1 / (2 * Real.sqrt n) := by
    rw [rhoCoeff_one, div_div] at hdev_lt
    exact hdev_lt
  obtain ⟨M, hM, hceil⟩ := armub_of_epsHadamard (by omega) hks hs_pp hY hε_nn
  refine ⟨k, s, le_trans hs_ge_N (Nat.le_mul_of_pos_left s (by omega)), by nlinarith,
    hd_odd, hd_not4, hks, hs_pp, hs_odd, hceil,
    Real.sqrt ((s : ℝ) / (k : ℝ)) * (1 + ε) ^ 2, M, hM, ?_, ?_⟩
  · have hε_le1 : ε ≤ 1 / Real.sqrt k := by
      have hsqrt_le : Real.sqrt k ≤ 2 * Real.sqrt n := by
        rw [← sqrt_four_mul n]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ 4 * n))
      have h1_le : 1 / (2 * Real.sqrt n) ≤ 1 / Real.sqrt k := by
        rw [div_le_div_iff₀ (by positivity)
          (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k)))]
        linarith
      exact hε_lt.le.trans h1_le
    have hgap : (s : ℝ) - k ≤ 4 * Real.sqrt k := by
      have hdiff : (s : ℝ) - k ≤ 4 := by
        have hle : s ≤ k + 4 := by omega
        have hle' : (s : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast hle
        linarith
      have h1 : (1 : ℝ) ≤ Real.sqrt k := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
        exact_mod_cast (by omega : 1 ≤ k)
      linarith
    have hasym := armub_beta_asymptotic (by omega : 1 ≤ k) hks hs2k
      (C₁ := 4) (C₂ := 1) (by norm_num) (by norm_num) hgap hε_nn hε_lt1.le hε_le1
    have h22 : (4 : ℝ) + 6 * 1 + 3 * 4 * 1 = 22 := by norm_num
    rwa [h22] at hasym
  · have hn_sqrt : (4 : ℝ) < Real.sqrt n := by
      rw [Real.lt_sqrt (by norm_num)]
      exact_mod_cast (by omega : 16 < n)
    have hε_small : ε < 1 / 8 := by
      have : 1 / (2 * Real.sqrt n) < 1 / 8 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hrat_lt : Real.sqrt ((s : ℝ) / (k : ℝ)) < 11 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k))]
      have hle : (s : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast (by omega : s ≤ k + 4)
      have hk_cast : (79 : ℝ) ≤ k := by exact_mod_cast hk_ge
      nlinarith
    have hsq_lt : (1 + ε) ^ 2 < 4 / 3 := by nlinarith
    have hsqrt_nn : 0 ≤ Real.sqrt ((s : ℝ) / (k : ℝ)) := Real.sqrt_nonneg _
    nlinarith

end TheoremARMUB

end

end Papers.arxiv_2507_07028
