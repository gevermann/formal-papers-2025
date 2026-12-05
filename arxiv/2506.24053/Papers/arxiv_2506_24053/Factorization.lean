module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Krushnachandra
   Panigrahy, "Positivity of GCD tensors and their determinants", arXiv:2506.24053,
   https://arxiv.org/abs/2506.24053, DOI: https://doi.org/10.1016/j.laa.2025.11.007. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.StructuredTensor.GeneralProduct
public import Papers.arxiv_2506_24053.CompletelyPositive

import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Mode-Product Factorizations and Order-2 Conjecture 1 (`arXiv:2506.24053v2`, Section 3)

Formalization of the algebraic mode-product and Shao general-product factorizations of Section 3 of
Choudhury–Panigrahy, *Positivity of GCD tensors and their determinants* (`arXiv:2506.24053v2`),
together with the unconditional proof of Conjecture 1 in the matrix case $m = 2$ (Beslin–Ligh /
Bourque–Ligh).

## Main declarations

* `allModeMatrixProd_eq_genProd_recall`: Lemma 3.5 (`\label{lemdet1}`, Shao 2013 Remark 2.3),
  recalling $A \times_1 Q \times_2 \cdots \times_m Q = Q \cdot A \cdot Q^T$.
* `entryMap_natGcdTensor_comp_perm_eq_allModeMatrixProd`,
  `gcdTensor_comp_perm_eq_allModeMatrixProd`,
  `gcdTensor_comp_perm_eq_genProd`,
  `isPermCongruent_gcdTensor_comp_perm`,
  `isPermCongruent_entryMap_natGcdTensor_comp_perm`: Theorem 3.6 part 1
  (`\label{thmsmlr}`, permutational congruence of rearranged GCD tensors).
* `gcdTensor_eq_rectAllModeProd_diagonal`,
  `gcdTensor_eq_seqRectModeProd_diagonal`,
  `gcdTensor_eq_genProd_diagonal_totient`,
  `entryMap_natGcdTensor_eq_genProd_diagonal_moebius`,
  `gcdTensor_eq_genProd_diagonal_genTotient`: Lemma 3.7 and the
  square Shao `genProd` factorizations on factor-closed and GCD-closed sets powering Theorems 1.9,
  3.8, and 3.9.
* `prod_totient_le_det_toMatrix_gcdTensor`,
  `det_toMatrix_gcdTensor_eq_prod_totient_iff`: unconditional resolution of Conjecture 1
  at order $m = 2$ over $\mathbb{R}$ via the Plücker / Cauchy–Binet expansion
  `Matrix.det_mul_transpose_eq_sum_plucker_sq`, proving both $\det(\mathcal{T}_{[S]}) \ge
  \prod_{i=1}^n \Phi(s_i)$ and that equality holds if and only if $S$ is factor-closed.

## Source correspondence

* `GCD-tensor-v9.tex` (`arXiv:2506.24053v2`):
  - Definition 3.1 & Lemma 3.5 (`\label{lemdet1}`, lines 394–423): `CubicTensor.genProd`,
    `CubicTensor.allModeMatrixProd_eq_genProd` (recalled as `allModeMatrixProd_eq_genProd_recall`),
    `CubicTensor.IsCongruent`, `CubicTensor.IsPermCongruent` (from
    `StructuredTensor.GeneralProduct`).
  - Theorem 3.6 part 1 (`\label{thmsmlr}`, lines 425–438):
    `gcdTensor_comp_perm_eq_allModeMatrixProd`,
    `gcdTensor_comp_perm_eq_genProd`,
    `isPermCongruent_gcdTensor_comp_perm`,
    `entryMap_natGcdTensor_comp_perm_eq_allModeMatrixProd`,
    `isPermCongruent_entryMap_natGcdTensor_comp_perm`.
  - Lemma 3.7 (`\label{factodet}`, `\eqref{deteq}`, lines 450–466) and factorizations in the proofs
    of Theorems 1.9, 3.8, and 3.9 (lines 494–552):
    `gcdTensor_eq_rectAllModeProd_diagonal`,
    `gcdTensor_eq_seqRectModeProd_diagonal`,
    `gcdTensor_eq_genProd_diagonal_totient`,
    `entryMap_natGcdTensor_eq_rectAllModeProd_diagonal`,
    `entryMap_natGcdTensor_eq_seqRectModeProd_diagonal`,
    `entryMap_natGcdTensor_eq_genProd_diagonal_moebius`,
    `gcdTensor_eq_rectAllModeProd_diagonal_genTotient`,
    `gcdTensor_eq_seqRectModeProd_diagonal_genTotient`,
    `gcdTensor_eq_genProd_diagonal_genTotient`.
  - Conjecture 1 at $m = 2$ (Section 3, lines 515–521):
    `prod_totient_le_det_toMatrix_gcdTensor`,
    `det_toMatrix_gcdTensor_eq_prod_totient_iff`,
    `det_toMatrix_gcdTensor_two_three_witness`.
-/

@[expose] public section

namespace CubicTensor
export PaperLib.CubicTensor (genProd rectAllModeProd seqRectModeProd IsPermCongruent)
end CubicTensor

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Matrix

namespace Papers.arxiv_2506_24053

open CubicTensor PaperLib.CubicTensor

/-- **Lemma 3.5 (`\label{lemdet1}`, Shao 2013 Remark 2.3)**: for every order `1 ≤ m`,
`A ×_1 Q ×_2 ⋯ ×_m Q = Q · A · Qᵀ`. -/
theorem allModeMatrixProd_eq_genProd_recall {m n : ℕ} {R : Type*} [CommSemiring R]
    (hm : 1 ≤ m) (A : CubicTensor m n R) (Q : Matrix (Fin n) (Fin n) R) :
    A.allModeMatrixProd Q =
      castOrder (by omega) (((ofMatrix Q).genProd A).genProd (ofMatrix Qᵀ)) :=
  allModeMatrixProd_eq_genProd hm A Q

/-! ### Section 1: Permutation congruence of rearranged GCD tensors (Theorem 3.6 part 1) -/

/-- Reindexing `s` by a permutation `σ : Equiv.Perm (Fin n)` transforms `natGcdTensor m s` by
composing multi-indices with `σ`. -/
theorem natGcdTensor_comp_perm (m : ℕ) {n : ℕ} (s : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (idx : Fin m → Fin n) :
    natGcdTensor m (s ∘ σ) idx = natGcdTensor m s (σ ∘ idx) := rfl

/-- All-mode permutation-matrix congruence for `(natGcdTensor m s).entryMap g` under any
rearrangement `s ∘ σ`. -/
theorem entryMap_natGcdTensor_comp_perm_eq_allModeMatrixProd {R : Type*} [CommSemiring R] (m : ℕ)
    {n : ℕ} (s : Fin n → ℕ) (g : ℕ → R) (σ : Equiv.Perm (Fin n)) :
    (natGcdTensor m (s ∘ σ)).entryMap g =
      ((natGcdTensor m s).entryMap g).allModeMatrixProd σ.toPEquiv.toMatrix := by
  funext idx; rw [allModeMatrixProd_permMatrix_apply]; rfl

/-- **Theorem 3.6 part 1 (`\label{thmsmlr}`, all-mode form)**: rearranging `s` by `σ` acts on
`gcdTensor m s` via `allModeMatrixProd σ.toPEquiv.toMatrix`. -/
theorem gcdTensor_comp_perm_eq_allModeMatrixProd (m : ℕ) {n : ℕ} (s : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    gcdTensor m (s ∘ σ) = (gcdTensor m s).allModeMatrixProd σ.toPEquiv.toMatrix :=
  entryMap_natGcdTensor_comp_perm_eq_allModeMatrixProd m s _ σ

/-- Shao `genProd` form of permutation congruence for `(natGcdTensor m s).entryMap g` (`1 ≤ m`). -/
theorem entryMap_natGcdTensor_comp_perm_eq_genProd {R : Type*} [CommSemiring R] {m n : ℕ}
    (hm : 1 ≤ m) (s : Fin n → ℕ) (g : ℕ → R) (σ : Equiv.Perm (Fin n)) :
    (natGcdTensor m (s ∘ σ)).entryMap g =
      castOrder (by omega)
        (((ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)).genProd
          ((natGcdTensor m s).entryMap g)).genProd
          (ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)ᵀ)) := by
  rw [entryMap_natGcdTensor_comp_perm_eq_allModeMatrixProd, allModeMatrixProd_eq_genProd hm]

/-- **Theorem 3.6 part 1 (`\label{thmsmlr}`, Shao `genProd` form)**: for `1 ≤ m`,
`gcdTensor m (s ∘ σ) = P_σ · gcdTensor m s · P_σᵀ`. -/
theorem gcdTensor_comp_perm_eq_genProd {m n : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    gcdTensor m (s ∘ σ) =
      castOrder (by omega)
        (((ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)).genProd
          (gcdTensor m s)).genProd
          (ofMatrix (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ)) :=
  entryMap_natGcdTensor_comp_perm_eq_genProd hm s _ σ

/-- Permutational congruence of `(natGcdTensor m s).entryMap g` under any rearrangement `σ`. -/
theorem isPermCongruent_entryMap_natGcdTensor_comp_perm {R : Type*} [CommSemiring R] (m : ℕ)
    {n : ℕ} (s : Fin n → ℕ) (g : ℕ → R) (σ : Equiv.Perm (Fin n)) :
    ((natGcdTensor m s).entryMap g).IsPermCongruent ((natGcdTensor m (s ∘ σ)).entryMap g) :=
  ⟨σ, entryMap_natGcdTensor_comp_perm_eq_allModeMatrixProd m s g σ⟩

/-- **Theorem 3.6 part 1**: for any permutation `σ : Equiv.Perm (Fin n)`,
`gcdTensor m (s ∘ σ)` is permutationally congruent to `gcdTensor m s`. -/
theorem isPermCongruent_gcdTensor_comp_perm (m : ℕ) {n : ℕ} (s : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) :
    (gcdTensor m s).IsPermCongruent (gcdTensor m (s ∘ σ)) :=
  ⟨σ, gcdTensor_comp_perm_eq_allModeMatrixProd m s σ⟩

/-! ### Section 2: Mode-product and general-product factorizations (Lemma 3.7 & generalizations) -/

/-- General bridge (`1 ≤ m`): the rectangular all-mode product of `diagonal d` by `E` equals the
`d`-weighted sum of symmetric outer powers of the columns of `E`. -/
theorem rectAllModeProd_diagonal_eq_sum_smul_symOuterPow {m n l : ℕ} {R : Type*} [CommSemiring R]
    (hm : 1 ≤ m) (d : Fin l → R) (E : Matrix (Fin n) (Fin l) R) :
    (diagonal (m := m) d).rectAllModeProd E =
      ∑ k : Fin l, d k • symOuterPow m (fun i ↦ E i k) := by
  funext idx
  rw [rectAllModeProd_diagonal_apply hm]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symOuterPow_apply]

/-- **Lemma 3.7 (`\label{factodet}`, `rectAllModeProd` form)**: factor-closed rectangular all-mode
factorization of `gcdTensor m s` (`1 ≤ m`). -/
theorem gcdTensor_eq_rectAllModeProd_diagonal {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : (Finset.univ.image f).IsFactorClosed) (hsub : ∀ i, s i ∈ Set.range f) :
    gcdTensor m s =
      (diagonal (m := m) (fun k : Fin l ↦ ((f k).totient : ℝ))).rectAllModeProd
        (dvdRectMatrix ℝ s f) := by
  rw [rectAllModeProd_diagonal_eq_sum_smul_symOuterPow hm]
  exact gcdTensor_eq_sum_totient_symOuterPow hm s hf_inj hF hsub

/-- **Lemma 3.7 (`\label{factodet}`, `\eqref{deteq}` sequential mode-product form)**:
`gcdTensor m s = D ×_1 E ×_2 ⋯ ×_m E` over any factor-closed superset `Finset.univ.image f`. -/
theorem gcdTensor_eq_seqRectModeProd_diagonal {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : (Finset.univ.image f).IsFactorClosed) (hsub : ∀ i, s i ∈ Set.range f) :
    gcdTensor m s =
      (diagonal (m := m) (fun k : Fin l ↦ ((f k).totient : ℝ))).seqRectModeProd
        (dvdRectMatrix ℝ s f) := by
  rw [seqRectModeProd_eq_rectAllModeProd]
  exact gcdTensor_eq_rectAllModeProd_diagonal hm s hf_inj hF hsub

/-- Square `allModeMatrixProd` factorization of `gcdTensor m s` when `s` is injective and
`Finset.univ.image s` is factor-closed (`1 ≤ m`). -/
theorem gcdTensor_eq_allModeMatrixProd_diagonal_totient {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hS : (Finset.univ.image s).IsFactorClosed) :
    gcdTensor m s =
      (diagonal (m := m) (fun i : Fin n ↦ ((s i).totient : ℝ))).allModeMatrixProd
        (dvdRectMatrix ℝ s s) := by
  rw [← rectAllModeProd_eq_allModeMatrixProd]
  exact gcdTensor_eq_rectAllModeProd_diagonal hm s hs_inj hS fun i ↦ ⟨i, rfl⟩

/-- Square Shao `genProd` factorization `gcdTensor m s = E · D_Φ · Eᵀ` on a factor-closed set
(`1 ≤ m`, proof of Theorem 1.9 `\label{detgcd}`). -/
theorem gcdTensor_eq_genProd_diagonal_totient {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hS : (Finset.univ.image s).IsFactorClosed) :
    gcdTensor m s =
      castOrder (by omega)
        (((ofMatrix (dvdRectMatrix ℝ s s)).genProd
          (diagonal (m := m) (fun i : Fin n ↦ ((s i).totient : ℝ)))).genProd
          (ofMatrix (dvdRectMatrix ℝ s s)ᵀ)) := by
  rw [gcdTensor_eq_allModeMatrixProd_diagonal_totient hm hs_inj hS, allModeMatrixProd_eq_genProd hm]

/-- Rectangular all-mode factorization of `(natGcdTensor m s).entryMap g` via Möbius inversion over
any factor-closed superset (`1 ≤ m`). -/
theorem entryMap_natGcdTensor_eq_rectAllModeProd_diagonal {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    (g : ArithmeticFunction ℝ) {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : (Finset.univ.image f).IsFactorClosed) (hsub : ∀ i, s i ∈ Set.range f) :
    (natGcdTensor m s).entryMap g =
      (diagonal (m := m) (fun k : Fin l ↦ (g * (μ : ArithmeticFunction ℝ)) (f k))).rectAllModeProd
        (dvdRectMatrix ℝ s f) := by
  rw [rectAllModeProd_diagonal_eq_sum_smul_symOuterPow hm]
  exact entryMap_natGcdTensor_eq_sum_moebius_symOuterPow hm s g hf_inj hF hsub

/-- Sequential rectangular mode-product factorization of `(natGcdTensor m s).entryMap g`
(`1 ≤ m`). -/
theorem entryMap_natGcdTensor_eq_seqRectModeProd_diagonal {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    (g : ArithmeticFunction ℝ) {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : (Finset.univ.image f).IsFactorClosed) (hsub : ∀ i, s i ∈ Set.range f) :
    (natGcdTensor m s).entryMap g =
      (diagonal (m := m) (fun k : Fin l ↦ (g * (μ : ArithmeticFunction ℝ)) (f k))).seqRectModeProd
        (dvdRectMatrix ℝ s f) := by
  rw [seqRectModeProd_eq_rectAllModeProd]
  exact entryMap_natGcdTensor_eq_rectAllModeProd_diagonal hm s g hf_inj hF hsub

/-- Square Shao `genProd` factorization `(natGcdTensor m s).entryMap g = E · D_{g*μ} · Eᵀ` on a
factor-closed set (`1 ≤ m`, proof of Theorem 3.8 `\label{gcdmult}`). -/
theorem entryMap_natGcdTensor_eq_genProd_diagonal_moebius {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hS : (Finset.univ.image s).IsFactorClosed)
    (g : ArithmeticFunction ℝ) :
    (natGcdTensor m s).entryMap g =
      castOrder (by omega)
        (((ofMatrix (dvdRectMatrix ℝ s s)).genProd
          (diagonal (m := m) (fun i : Fin n ↦ (g * (μ : ArithmeticFunction ℝ)) (s i)))).genProd
          (ofMatrix (dvdRectMatrix ℝ s s)ᵀ)) := by
  rw [← allModeMatrixProd_eq_genProd hm, ← rectAllModeProd_eq_allModeMatrixProd]
  exact entryMap_natGcdTensor_eq_rectAllModeProd_diagonal hm s g hs_inj hS fun i ↦ ⟨i, rfl⟩

/-- Rectangular all-mode factorization of `gcdTensor m s` via Bhat's generalized Euler totient over
any GCD-closed superset (`1 ≤ m`). -/
theorem gcdTensor_eq_rectAllModeProd_diagonal_genTotient {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : IsGcdClosed (Finset.univ.image f)) (hsub : ∀ i, s i ∈ Set.range f) :
    gcdTensor m s =
      (diagonal (m := m)
        (fun k : Fin l ↦ genTotient (Finset.univ.image f) (f k))).rectAllModeProd
        (dvdRectMatrix ℝ s f) := by
  rw [rectAllModeProd_diagonal_eq_sum_smul_symOuterPow hm]
  exact gcdTensor_eq_sum_genTotient_symOuterPow hm s hf_inj hF hsub

/-- Sequential rectangular mode-product factorization of `gcdTensor m s` via `genTotient`
(`1 ≤ m`). -/
theorem gcdTensor_eq_seqRectModeProd_diagonal_genTotient {m n l : ℕ} (hm : 1 ≤ m) (s : Fin n → ℕ)
    {f : Fin l → ℕ} (hf_inj : Function.Injective f)
    (hF : IsGcdClosed (Finset.univ.image f)) (hsub : ∀ i, s i ∈ Set.range f) :
    gcdTensor m s =
      (diagonal (m := m)
        (fun k : Fin l ↦ genTotient (Finset.univ.image f) (f k))).seqRectModeProd
        (dvdRectMatrix ℝ s f) := by
  rw [seqRectModeProd_eq_rectAllModeProd]
  exact gcdTensor_eq_rectAllModeProd_diagonal_genTotient hm s hf_inj hF hsub

/-- Square Shao `genProd` factorization `gcdTensor m s = E · D_{Ψ_S} · Eᵀ` on a GCD-closed set
(`1 ≤ m`, proof of Theorem 3.9). -/
theorem gcdTensor_eq_genProd_diagonal_genTotient {m n : ℕ} (hm : 1 ≤ m) {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hS : IsGcdClosed (Finset.univ.image s)) :
    gcdTensor m s =
      castOrder (by omega)
        (((ofMatrix (dvdRectMatrix ℝ s s)).genProd
          (diagonal (m := m)
            (fun i : Fin n ↦ genTotient (Finset.univ.image s) (s i)))).genProd
          (ofMatrix (dvdRectMatrix ℝ s s)ᵀ)) := by
  rw [← allModeMatrixProd_eq_genProd hm, ← rectAllModeProd_eq_allModeMatrixProd]
  exact gcdTensor_eq_rectAllModeProd_diagonal_genTotient hm s hs_inj hS fun i ↦ ⟨i, rfl⟩

/-! ### Section 3: Unconditional `m = 2` proof of Conjecture 1 (Beslin–Ligh / Bourque–Ligh) -/

private lemma exists_perm_strictMono_nat {n : ℕ} {s : Fin n → ℕ} (hs_inj : Function.Injective s) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (s ∘ σ) := by
  let S : Finset ℕ := Finset.univ.image s
  have hcard : S.card = n := by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_fin]
  let iso : Fin n ≃o S := S.orderIsoOfFin hcard
  let eS : Fin n ≃ S := Equiv.ofBijective
    (fun i ↦ ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩)
    ⟨fun i j h ↦ hs_inj (Subtype.ext_iff.mp h), fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨i, rfl⟩⟩
  let σ : Equiv.Perm (Fin n) := iso.toEquiv.trans eS.symm
  have hval (a : Fin n) : s (σ a) = (iso a).val := by
    change (eS (eS.symm (iso a))).val = (iso a).val; rw [Equiv.apply_symm_apply]
  exact ⟨σ, fun a b hab ↦ by simp only [Function.comp_apply, hval]; exact iso.strictMono hab⟩

/-- For any injective positive tuple `s : Fin n → ℕ`, `(dvdRectMatrix ℝ s s).det = 1`. -/
theorem det_dvdRectMatrix_self {n : ℕ} {s : Fin n → ℕ} (hs_inj : Function.Injective s)
    (hs_pos : ∀ i, 0 < s i) : (dvdRectMatrix ℝ s s).det = 1 := by
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono_nat hs_inj
  have hsub : (dvdRectMatrix ℝ s s).submatrix σ σ =
      dvdRectMatrix ℝ (s ∘ σ) (s ∘ σ) := by ext a b; rfl
  rw [← Matrix.det_submatrix_equiv_self σ, hsub]
  exact det_dvdRectMatrix_self_of_strictMono hσ fun a ↦ hs_pos (σ a)

private lemma toMatrix_gcdTensor_eq_gram {n l : ℕ} (s : Fin n → ℕ) {f : Fin l → ℕ}
    (hf_inj : Function.Injective f) (hF : (Finset.univ.image f).IsFactorClosed)
    (hsub : ∀ i, s i ∈ Set.range f) :
    (gcdTensor 2 s).toMatrix =
      (dvdRectMatrix ℝ s f *
          Matrix.diagonal (fun k : Fin l ↦ Real.sqrt ((f k).totient : ℝ))) *
        (dvdRectMatrix ℝ s f *
          Matrix.diagonal (fun k : Fin l ↦ Real.sqrt ((f k).totient : ℝ)))ᵀ := by
  ext i j
  rw [CubicTensor.toMatrix_apply,
    gcdTensor_eq_sum_totient_symOuterPow (by decide : 1 ≤ 2) s hf_inj hF hsub,
    Matrix.mul_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, symOuterPow_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mul_diagonal, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsq : Real.sqrt ((f k).totient : ℝ) * Real.sqrt ((f k).totient : ℝ) =
      ((f k).totient : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc ((f k).totient : ℝ) * (dvdRectMatrix ℝ s f i k * dvdRectMatrix ℝ s f j k)
      = (Real.sqrt ((f k).totient : ℝ) * Real.sqrt ((f k).totient : ℝ)) *
          (dvdRectMatrix ℝ s f i k * dvdRectMatrix ℝ s f j k) := by rw [hsq]
    _ = dvdRectMatrix ℝ s f i k * Real.sqrt ((f k).totient : ℝ) *
          (dvdRectMatrix ℝ s f j k * Real.sqrt ((f k).totient : ℝ)) := by ring

private lemma plucker_sq_mul_diagonal_sqrt_totient {n l : ℕ} (E : Matrix (Fin n) (Fin l) ℝ)
    (f : Fin l → ℕ) (e : Fin n ↪ Fin l) :
    TauCeti.plucker
        (E * Matrix.diagonal (fun k : Fin l ↦ Real.sqrt ((f k).totient : ℝ))).row
        (Set.powersetCard.ofFinEmb n (Fin l) e) ^ 2 =
      ((E.submatrix id e).det) ^ 2 * ∏ i : Fin n, ((f (e i)).totient : ℝ) := by
  let w : Fin l → ℝ := fun k ↦ Real.sqrt ((f k).totient : ℝ)
  let A : Matrix (Fin n) (Fin l) ℝ := E * Matrix.diagonal w
  obtain ⟨σ, hσ⟩ := Matrix.exists_det_submatrix_eq_sign_mul_plucker A e
  have hsign_sq : ((σ.sign : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or σ.sign with hsgn | hsgn <;> simp [hsgn]
  have hpl_sq : TauCeti.plucker A.row (Set.powersetCard.ofFinEmb n (Fin l) e) ^ 2 =
      ((A.submatrix id e).det) ^ 2 := by
    rw [hσ, mul_pow, hsign_sq, one_mul]
  have hA_sub : A.submatrix id e = (E.submatrix id e) * Matrix.diagonal (w ∘ e) := by
    ext i j; simp [A, Matrix.mul_diagonal]
  rw [hpl_sq, hA_sub, Matrix.det_mul, Matrix.det_diagonal, mul_pow, ← Finset.prod_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)

private lemma exists_plucker_pos_of_not_isFactorClosed {n l : ℕ} {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) {f : Fin l → ℕ}
    (hF : (Finset.univ.image f).IsFactorClosed)
    (hsub : ∀ i, s i ∈ Set.range f) (hnot_fc : ¬ (Finset.univ.image s).IsFactorClosed)
    (e₀ : Fin n ↪ Fin l) (he₀ : ∀ i, f (e₀ i) = s i) :
    ∃ e₁ : Fin n ↪ Fin l,
      Set.powersetCard.ofFinEmb n (Fin l) e₁ ≠ Set.powersetCard.ofFinEmb n (Fin l) e₀ ∧
        ((dvdRectMatrix ℝ s f).submatrix id e₁).det ^ 2 = 1 ∧
        0 < ∏ b : Fin n, ((f (e₁ b)).totient : ℝ) := by
  let S : Finset ℕ := Finset.univ.image s
  obtain ⟨σ, hσ_mono⟩ := exists_perm_strictMono_nat hs_inj
  let s' : Fin n → ℕ := s ∘ σ
  have hs'_mem (a : Fin n) : s' a ∈ S := Finset.mem_image_of_mem s (Finset.mem_univ (σ a))
  have h0_notMem : 0 ∉ S := by
    rintro h0; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0; exact (hs_pos i).ne' hi
  have hex_bad : ∃ a : Fin n, ∃ d ∈ (s' a).divisors, d ∉ S := by
    by_contra hall; push Not at hall
    refine hnot_fc (Finset.isFactorClosed_iff.mpr ⟨h0_notMem, fun {x} hx {d} hd ↦ ?_⟩)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have ha : s' (σ.symm i) = s i := by simp [s']
    exact hall (σ.symm i) d (Nat.mem_divisors.mpr ⟨ha.symm ▸ hd, ha.symm ▸ (hs_pos i).ne'⟩)
  let badSet : Finset (Fin n) := Finset.univ.filter fun a ↦ ∃ d ∈ (s' a).divisors, d ∉ S
  have hbad_ne : badSet.Nonempty := by
    obtain ⟨a, d, hd, hnot⟩ := hex_bad
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, d, hd, hnot⟩⟩
  let a₀ : Fin n := badSet.min' hbad_ne
  obtain ⟨_, d₀, hd₀_div, hd₀_notMem⟩ := Finset.mem_filter.mp (Finset.min'_mem badSet hbad_ne)
  have hd₀_dvd : d₀ ∣ s' a₀ := Nat.dvd_of_mem_divisors hd₀_div
  have hmin_lt {a : Fin n} (ha : a < a₀) {d : ℕ} (hd : d ∣ s' a) : d ∈ S := by
    by_contra hd_not
    have ha_bad : a ∈ badSet := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      d, Nat.mem_divisors.mpr ⟨hd, (hs_pos (σ a)).ne'⟩, hd_not⟩
    exact not_le_of_gt ha (Finset.min'_le badSet a ha_bad)
  let t : Fin n → ℕ := fun b ↦ if b = a₀ then d₀ else s' b
  have ht_inj : Function.Injective t := by
    intro b₁ b₂ hb; dsimp only [t] at hb
    by_cases h1 : b₁ = a₀ <;> by_cases h2 : b₂ = a₀
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at hb
      exact absurd (hb ▸ hs'_mem b₂) hd₀_notMem
    · simp only [h1, h2, ↓reduceIte] at hb
      exact absurd (hb.symm ▸ hs'_mem b₁) hd₀_notMem
    · simp only [h1, h2, ↓reduceIte] at hb
      exact hσ_mono.injective hb
  have ht_range (b : Fin n) : t b ∈ Set.range f := by
    dsimp only [t]; split_ifs with hb
    · obtain ⟨k₀, hk₀⟩ := hsub (σ a₀)
      have hs'_F : s' a₀ ∈ Finset.univ.image f :=
        Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, hk₀⟩
      obtain ⟨kd, _, hkd⟩ := Finset.mem_image.mp (hF.mem_of_dvd hs'_F hd₀_dvd)
      exact ⟨kd, hkd⟩
    · exact hsub (σ b)
  choose g₁ hg₁ using ht_range
  have hg₁_inj : Function.Injective g₁ := fun b₁ b₂ h ↦
    ht_inj ((hg₁ b₁).symm.trans ((congrArg f h).trans (hg₁ b₂)))
  let e₁ : Fin n ↪ Fin l := ⟨g₁, hg₁_inj⟩
  have hne_P : Set.powersetCard.ofFinEmb n (Fin l) e₁ ≠ Set.powersetCard.ofFinEmb n (Fin l) e₀ := by
    intro heq
    have hmem₁ : e₁ a₀ ∈ (Set.powersetCard.ofFinEmb n (Fin l) e₁).1 := by
      simp [Set.powersetCard.ofFinEmb]
    rw [heq] at hmem₁
    simp only [Set.powersetCard.ofFinEmb] at hmem₁
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem₁
    have hfeq : d₀ = s i := by
      have h1 : f (e₁ a₀) = d₀ := by simpa [e₁, t] using hg₁ a₀
      rw [← h1, ← hi, he₀ i]
    exact hd₀_notMem (hfeq ▸ Finset.mem_image_of_mem s (Finset.mem_univ i))
  let B : Matrix (Fin n) (Fin n) ℝ := ((dvdRectMatrix ℝ s f).submatrix id e₁).submatrix σ id
  have hB_up : Bᵀ.IsUpperTriangular := fun b a hab ↦ by
    change a < b at hab
    simp only [B, e₁, Function.Embedding.coeFn_mk, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, dvdRectMatrix_apply, hg₁, t]
    rw [ite_eq_right_iff]; intro hdiv
    split_ifs at hdiv with hb0
    · subst hb0; exact absurd (hmin_lt hab hdiv) hd₀_notMem
    · exact absurd (Nat.le_of_dvd (hs_pos (σ a)) hdiv) (not_le_of_gt (hσ_mono hab))
  have hB_diag (a : Fin n) : Bᵀ a a = 1 := by
    simp only [B, e₁, Function.Embedding.coeFn_mk, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, dvdRectMatrix_apply, hg₁, t]
    by_cases ha0 : a = a₀
    · subst ha0; simp [show d₀ ∣ s (σ a₀) from hd₀_dvd]
    · simp [ha0, show s' a = s (σ a) from rfl]
  have hB_det : B.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hB_up]
    exact Finset.prod_eq_one fun a _ ↦ hB_diag a
  have hdet_sq : ((dvdRectMatrix ℝ s f).submatrix id e₁).det ^ 2 = 1 := by
    have hperm : B.det = ((σ.sign : ℤ) : ℝ) *
        ((dvdRectMatrix ℝ s f).submatrix id e₁).det := Matrix.det_permute σ _
    have hsign_sq : ((σ.sign : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or σ.sign with hsgn | hsgn <;> simp [hsgn]
    calc ((dvdRectMatrix ℝ s f).submatrix id e₁).det ^ 2
        = (((σ.sign : ℤ) : ℝ) ^ 2) * ((dvdRectMatrix ℝ s f).submatrix id e₁).det ^ 2 := by
            rw [hsign_sq, one_mul]
      _ = B.det ^ 2 := by rw [hperm, mul_pow]
      _ = 1 := by rw [hB_det, one_pow]
  have hprod_pos : 0 < ∏ b : Fin n, ((f (e₁ b)).totient : ℝ) :=
    Finset.prod_pos fun b _ ↦ (Nat.cast_pos (α := ℝ)).mpr (Nat.totient_pos.mpr
      (hF.pos_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ (e₁ b)))))
  exact ⟨e₁, hne_P, hdet_sq, hprod_pos⟩

/-- **Unconditional `m = 2` (GCD matrix) bound of Conjecture 1** (Beslin–Ligh / Bourque–Ligh):
for any `n` distinct positive integers `s : Fin n → ℕ`,
`∏ i : Fin n, φ(s i) ≤ det((gcdTensor 2 s).toMatrix)`. -/
theorem prod_totient_le_det_toMatrix_gcdTensor {n : ℕ} {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) :
    ∏ i : Fin n, ((s i).totient : ℝ) ≤ (gcdTensor 2 s).toMatrix.det := by
  let F : Finset ℕ := Finset.Icc 1 (Finset.univ.sup s)
  let eqv : F ≃ Fin F.card := F.equivFin
  let f : Fin F.card → ℕ := fun k ↦ (eqv.symm k).val
  have hf_inj : Function.Injective f := fun a b h ↦ eqv.symm.injective (Subtype.ext h)
  have himg : Finset.univ.image f = F := by
    ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eqv.symm k).2, fun hd ↦ ⟨eqv ⟨d, hd⟩, by simp⟩⟩
  have hF : (Finset.univ.image f).IsFactorClosed := himg.symm ▸ Finset.isFactorClosed_Icc_one _
  have hsub (i : Fin n) : s i ∈ Set.range f :=
    ⟨eqv ⟨s i, mem_Icc_one_sup_of_pos hs_pos i⟩, by simp [f]⟩
  choose g₀ hg₀ using fun i ↦ hsub i
  have hg₀_inj : Function.Injective g₀ := fun i j h ↦
    hs_inj ((hg₀ i).symm.trans ((congrArg f h).trans (hg₀ j)))
  let e₀ : Fin n ↪ Fin F.card := ⟨g₀, hg₀_inj⟩
  let E : Matrix (Fin n) (Fin F.card) ℝ := dvdRectMatrix ℝ s f
  let A : Matrix (Fin n) (Fin F.card) ℝ :=
    E * Matrix.diagonal (fun k ↦ Real.sqrt ((f k).totient : ℝ))
  rw [toMatrix_gcdTensor_eq_gram s hf_inj hF hsub, Matrix.det_mul_transpose_eq_sum_plucker_sq]
  have hE₀ : E.submatrix id e₀ = dvdRectMatrix ℝ s s := by
    ext i j; simp [E, e₀, hg₀ j]
  have hP₀ : TauCeti.plucker A.row (Set.powersetCard.ofFinEmb n (Fin F.card) e₀) ^ 2 =
      ∏ i : Fin n, ((s i).totient : ℝ) := by
    rw [plucker_sq_mul_diagonal_sqrt_totient E f e₀, hE₀, det_dvdRectMatrix_self hs_inj hs_pos,
      one_pow, one_mul]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [e₀, hg₀ i]
  rw [← hP₀]
  exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)

/-- **Unconditional `m = 2` equality characterization of Conjecture 1**: for any `n` distinct
positive integers `s : Fin n → ℕ`, `(gcdTensor 2 s).toMatrix.det = ∏ i : Fin n, ((s i).totient : ℝ)`
holds **if and only if** `Finset.univ.image s` is factor-closed. -/
theorem det_toMatrix_gcdTensor_eq_prod_totient_iff {n : ℕ} {s : Fin n → ℕ}
    (hs_inj : Function.Injective s) (hs_pos : ∀ i, 0 < s i) :
    (gcdTensor 2 s).toMatrix.det = ∏ i : Fin n, ((s i).totient : ℝ) ↔
      (Finset.univ.image s).IsFactorClosed := by
  refine ⟨fun heq ↦ ?_, fun hS ↦ ?_⟩
  · by_contra hnot_fc
    let F : Finset ℕ := Finset.Icc 1 (Finset.univ.sup s)
    let eqv : F ≃ Fin F.card := F.equivFin
    let f : Fin F.card → ℕ := fun k ↦ (eqv.symm k).val
    have hf_inj : Function.Injective f := fun a b h ↦ eqv.symm.injective (Subtype.ext h)
    have himg : Finset.univ.image f = F := by
      ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (eqv.symm k).2, fun hd ↦ ⟨eqv ⟨d, hd⟩, by simp⟩⟩
    have hF : (Finset.univ.image f).IsFactorClosed := himg.symm ▸ Finset.isFactorClosed_Icc_one _
    have hsub (i : Fin n) : s i ∈ Set.range f :=
      ⟨eqv ⟨s i, mem_Icc_one_sup_of_pos hs_pos i⟩, by simp [f]⟩
    choose g₀ hg₀ using fun i ↦ hsub i
    have hg₀_inj : Function.Injective g₀ := fun i j h ↦
      hs_inj ((hg₀ i).symm.trans ((congrArg f h).trans (hg₀ j)))
    let e₀ : Fin n ↪ Fin F.card := ⟨g₀, hg₀_inj⟩
    obtain ⟨e₁, hne_P, hdet₁, hprod₁⟩ :=
      exists_plucker_pos_of_not_isFactorClosed hs_inj hs_pos hF hsub hnot_fc e₀ hg₀
    let E : Matrix (Fin n) (Fin F.card) ℝ := dvdRectMatrix ℝ s f
    let A : Matrix (Fin n) (Fin F.card) ℝ :=
      E * Matrix.diagonal (fun k ↦ Real.sqrt ((f k).totient : ℝ))
    let P₀ := Set.powersetCard.ofFinEmb n (Fin F.card) e₀
    let P₁ := Set.powersetCard.ofFinEmb n (Fin F.card) e₁
    have hE₀ : E.submatrix id e₀ = dvdRectMatrix ℝ s s := by ext i j; simp [E, e₀, hg₀ j]
    have hP₀ : TauCeti.plucker A.row P₀ ^ 2 = ∏ i : Fin n, ((s i).totient : ℝ) := by
      rw [plucker_sq_mul_diagonal_sqrt_totient E f e₀, hE₀, det_dvdRectMatrix_self hs_inj hs_pos,
        one_pow, one_mul]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [e₀, hg₀ i]
    have hP₁_pos : 0 < TauCeti.plucker A.row P₁ ^ 2 := by
      rw [plucker_sq_mul_diagonal_sqrt_totient E f e₁, hdet₁, one_mul]; exact hprod₁
    have hpair_le : TauCeti.plucker A.row P₁ ^ 2 + TauCeti.plucker A.row P₀ ^ 2 ≤
        (gcdTensor 2 s).toMatrix.det := by
      classical
      rw [toMatrix_gcdTensor_eq_gram s hf_inj hF hsub, Matrix.det_mul_transpose_eq_sum_plucker_sq]
      have hne' : P₁ ≠ P₀ := hne_P
      rw [← Finset.sum_pair (f := fun P ↦ TauCeti.plucker A.row P ^ 2) hne']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    linarith
  · rw [toMatrix_gcdTensor_eq_gram s hs_inj hS (fun i ↦ ⟨i, rfl⟩), Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_mul, det_dvdRectMatrix_self hs_inj hs_pos,
      Matrix.det_diagonal, one_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- Concrete witness for Conjecture 1 at `m = 2, n = 2, s = ![2, 3]`:
`∏ i, φ(s i) = 2 < 5 = det [[2, 1], [1, 3]]` on the non-factor-closed set `{2, 3}`. -/
theorem det_toMatrix_gcdTensor_two_three_witness :
    (∏ i : Fin 2, (((![2, 3] : Fin 2 → ℕ) i).totient : ℝ)) = 2 ∧
      (gcdTensor 2 (![2, 3] : Fin 2 → ℕ)).toMatrix.det = 5 := by
  constructor
  · have h2 : Nat.totient 2 = 1 := by decide
    have h3 : Nat.totient 3 = 2 := by decide
    simp [Fin.prod_univ_two, h2, h3]
  · rw [toMatrix_gcdTensor, Matrix.det_fin_two]
    simp only [Matrix.gcdMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num


end Papers.arxiv_2506_24053
