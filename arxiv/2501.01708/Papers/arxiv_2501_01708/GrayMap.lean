
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha, Anuj Kumar Bhagat, Ritumoni
   Sarma, "$(\Theta, \Delta_\Theta, \mathbf{a})$-cyclic codes over $\mathbb{F}_q^l$ and their
   applications in the construction of quantum codes", arXiv:2501.01708,
   https://arxiv.org/abs/2501.01708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01708.ProductSkewDerivations
public import Papers.arxiv_2501_01708.SkewConstacyclicField
public import Papers.arxiv_2501_01708.SkewConstacyclicProduct
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.StdBasis

/-!
# Gray Maps on $\mathcal{R} = \mathbb{F}_q^l$ and Orthogonality Preservation

Formalization of Section 5 of Akanksha, Bhagat, and Sarma (`arXiv:2501.01708v1`):

1. General Gray map `IsGrayMap` (Definition 5.1): an $F$-linear isomorphism from a
   finite-dimensional $F$-algebra $A$ of dimension $t$ to $\mathrm{Fin}\, t \to F$.
2. Matrix-family Gray map `matrixGrayEquiv` ($\Phi(\mathbf{a}_0, \dots, \mathbf{a}_{n-1}) =
   (\mathbf{a}_0 M_0, \dots, \mathbf{a}_{n-1} M_{n-1})$) attached to invertible matrices
   $M_i \in \mathrm{GL}_l(F)$ (`(Matrix (Fin l) (Fin l) F)ˣ`), and Theorem 5.2 showing it is a
   Gray map.
3. Gray weight `grayWeight` and Gray distance `grayMinDist`, and Theorem 5.3 showing
   `matrixGrayEquiv` is a distance-preserving isometry sending an $\mathcal{R}$-linear code
   $\mathcal{C}$ to a $[nl, \dim_{\mathbb{F}_q}\mathcal{C}, d_G(\mathcal{C})]_q$-linear code over
   $\mathbb{F}_q$.
4. Theorem 5.4 (`\label{Phi preserves orthogonality}`): if $\mathcal{C}$ is Euclidean
   dual-containing over $\mathcal{R} = F^l$ and each $M_i M_i^T = \lambda I_l$ for a shared
   scalar $\lambda \in F^\times$, then $\Phi(\mathcal{C})$ is Euclidean dual-containing over $F$.
-/

@[expose] public section

namespace Papers.arxiv_2501_01708

open TauCeti

section GeneralGrayMap

/-- Definition 5.1 (`\label{defn of Gray map}`): a Gray map from a finite-dimensional
`F`-algebra `A` of dimension `t` to `Fin t → F` is an `F`-linear isomorphism
`A ≃ₗ[F] (Fin t → F)`. -/
def IsGrayMap {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (t : ℕ) (Φ : A →ₗ[F] (Fin t → F)) : Prop :=
  Module.finrank F A = t ∧ Function.Bijective Φ

end GeneralGrayMap

section MatrixGrayMap

/-- Product coordinate equivalence `(Fin n → (Fin l → F)) ≃ Fin n × Fin l → F`. -/
def flattenProdEquiv (F : Type*) (n l : ℕ) :
    (Fin n → (Fin l → F)) ≃ (Fin n × Fin l → F) where
  toFun a p := a p.1 p.2
  invFun b i j := b (i, j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The matrix-family Gray map `Φ_M : (Fin n → (Fin l → F)) ≃ₗ[F] (Fin n × Fin l → F)`
defined by `Φ(a₀, …, a_{n-1})_i = a_i ᵥ* M_i` for a tuple `M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ`.
Note `Fin n × Fin l` has canonical cardinality `n * l` (`Fintype.card_prod`). -/
def matrixGrayEquiv {F : Type*} [CommRing F] (n l : ℕ)
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) :
    (Fin n → (Fin l → F)) ≃ₗ[F] (Fin n × Fin l → F) where
  toFun a p := Matrix.vecMul (a p.1) (M p.1).1 p.2
  invFun b i := Matrix.vecMul (fun j ↦ b (i, j)) ((M i)⁻¹).1
  map_add' a₁ a₂ := funext fun p ↦ by
    change Matrix.vecMul (a₁ p.1 + a₂ p.1) (M p.1).1 p.2 =
      Matrix.vecMul (a₁ p.1) (M p.1).1 p.2 + Matrix.vecMul (a₂ p.1) (M p.1).1 p.2
    rw [Matrix.add_vecMul]
    rfl
  map_smul' c a := funext fun p ↦ by
    change Matrix.vecMul (c • a p.1) (M p.1).1 p.2 =
      c * Matrix.vecMul (a p.1) (M p.1).1 p.2
    rw [Matrix.smul_vecMul]
    rfl
  left_inv a := funext fun i ↦ by
    have hmul : ((M i).1 * ((M i)⁻¹).1) = 1 := Units.mul_inv (M i)
    calc Matrix.vecMul (fun j ↦ Matrix.vecMul (a i) (M i).1 j) ((M i)⁻¹).1
        = Matrix.vecMul (Matrix.vecMul (a i) (M i).1) ((M i)⁻¹).1 := rfl
      _ = Matrix.vecMul (a i) ((M i).1 * ((M i)⁻¹).1) := Matrix.vecMul_vecMul _ _ _
      _ = Matrix.vecMul (a i) 1 := by rw [hmul]
      _ = a i := Matrix.vecMul_one _
  right_inv b := funext fun p ↦ by
    rcases p with ⟨i, j⟩
    have hmul : (((M i)⁻¹).1 * (M i).1) = 1 := Units.inv_mul (M i)
    have hvec : Matrix.vecMul (Matrix.vecMul (fun k ↦ b (i, k)) ((M i)⁻¹).1) (M i).1 =
        fun k ↦ b (i, k) := by
      rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]
    exact congrFun hvec j

@[simp]
theorem matrixGrayEquiv_apply {F : Type*} [CommRing F] {n l : ℕ}
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (a : Fin n → (Fin l → F)) (i : Fin n) (j : Fin l) :
    matrixGrayEquiv n l M a (i, j) = Matrix.vecMul (a i) (M i).1 j := rfl

/-- The `Fin (n * l)`-indexed Gray map obtained via `finProdFinEquiv`. -/
def matrixGrayFinEquiv {F : Type*} [CommRing F] (n l : ℕ)
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) :
    (Fin n → (Fin l → F)) ≃ₗ[F] (Fin (n * l) → F) :=
  (matrixGrayEquiv n l M).trans
    (LinearEquiv.funCongrLeft F F finProdFinEquiv.symm)

/-- Theorem 5.2: `matrixGrayFinEquiv` is an `F`-linear isomorphism `(Fin n → (Fin l → F)) ≃ₗ[F]
(Fin (n * l) → F)` (a Gray map of dimension `n * l`). -/
theorem isGrayMap_matrixGrayFinEquiv {F : Type*} [Field F] (n l : ℕ)
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) :
    Module.finrank F (Fin n → (Fin l → F)) = n * l ∧
      Function.Bijective (matrixGrayFinEquiv n l M) := by
  refine ⟨?_, (matrixGrayFinEquiv n l M).bijective⟩
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Gray weight of `a : Fin n → (Fin l → F)` with respect to `M`:
`w_G(a) = ∑ i, w_H(a_i M_i)`. -/
def grayWeight {F : Type*} [DecidableEq F] {n l : ℕ} [CommRing F]
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (a : Fin n → (Fin l → F)) : ℕ :=
  ∑ i : Fin n, hammingNorm (Matrix.vecMul (a i) (M i).1)

/-- Gray distance `d_G(a, b) = w_G(a - b)` on `Fin n → (Fin l → F)`. -/
def grayDist {F : Type*} [DecidableEq F] [CommRing F] {n l : ℕ}
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (a b : Fin n → (Fin l → F)) : ℕ :=
  grayWeight M (a - b)

/-- Minimum Gray distance of a subset `C ⊆ Fin n → (Fin l → F)` (with `0` when `C` is a
subsingleton, matching `Set.hammingMinDist`). -/
noncomputable def grayMinDist {F : Type*} [DecidableEq F] [CommRing F] {n l : ℕ}
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (C : Set (Fin n → (Fin l → F))) : ℕ :=
  sInf { d : ℕ | ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ grayDist M a b = d }

theorem grayWeight_eq_hammingNorm_matrixGrayEquiv {F : Type*} [DecidableEq F] [CommRing F]
    {n l : ℕ} (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (a : Fin n → (Fin l → F)) :
    grayWeight M a = hammingNorm (matrixGrayEquiv n l M a) := by
  simp only [grayWeight, hammingNorm]
  have hprod : (Finset.univ.filter fun p : Fin n × Fin l ↦
      matrixGrayEquiv n l M a p ≠ 0).card =
      ∑ i : Fin n, (Finset.univ.filter fun j : Fin l ↦
        Matrix.vecMul (a i) (M i).1 j ≠ 0).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun ⟨i, j⟩ hij ↦ ⟨(i, j), ?_, rfl⟩)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
      exact hp
    · exact Prod.ext (congrArg Sigma.fst h) (by
        have heq : (⟨p₁.1, p₁.2⟩ : Sigma fun _ : Fin n ↦ Fin l) = ⟨p₂.1, p₂.2⟩ := h
        exact eq_of_heq (Sigma.ext_iff.mp heq).2)
    · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hij ⊢
      exact hij
  exact hprod.symm

theorem grayWeight_eq_hammingNorm_matrixGrayFinEquiv {F : Type*} [DecidableEq F] [CommRing F]
    {n l : ℕ} (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (a : Fin n → (Fin l → F)) :
    grayWeight M a = hammingNorm (matrixGrayFinEquiv n l M a) := by
  rw [grayWeight_eq_hammingNorm_matrixGrayEquiv]
  change hammingNorm (matrixGrayEquiv n l M a) =
    hammingNorm (fun p : Fin (n * l) ↦ matrixGrayEquiv n l M a (finProdFinEquiv.symm p))
  simp only [hammingNorm]
  symm
  refine Finset.card_bij (fun p _ ↦ finProdFinEquiv.symm p) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ finProdFinEquiv.symm.injective h)
    (fun q hq ↦ ⟨finProdFinEquiv q, ?_, finProdFinEquiv.symm_apply_apply q⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hq ⊢
    exact hq

/-- Theorem 5.3 (`\label{Graymap}`), distance preservation: `Φ` maps Gray distance to Hamming
distance on `Fin (n * l) → F`. -/
theorem grayDist_eq_hammingDist_matrixGrayFinEquiv {F : Type*} [DecidableEq F] [CommRing F]
    {n l : ℕ} (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ) (a b : Fin n → (Fin l → F)) :
    grayDist M a b =
      hammingDist (matrixGrayFinEquiv n l M a) (matrixGrayFinEquiv n l M b) := by
  rw [grayDist, grayWeight_eq_hammingNorm_matrixGrayFinEquiv, map_sub,
    hammingDist_comm, hammingDist_eq_hammingNorm, neg_add_eq_sub]

/-- Theorem 5.3 (`\label{Graymap}`): for any `R`-submodule `C ≤ (Fin n → (Fin l → F))`, its image
`Φ(C)` is an `F`-linear code of length `n * l`, `F`-dimension `dim_F C`, and minimum Hamming
distance equal to `grayMinDist M C`. -/
theorem image_matrixGrayFinEquiv_parameters {F : Type*} [Field F] [DecidableEq F] {n l : ℕ}
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ)
    (C : LinearCode (Fin l → F) (Fin n)) :
    let ΦC : LinearCode F (Fin (n * l)) :=
      (C.restrictScalars F).map (matrixGrayFinEquiv n l M).toLinearMap
    Module.finrank F ΦC = Module.finrank F (C.restrictScalars F) ∧
      (ΦC : Set (Fin (n * l) → F)).hammingMinDist =
        grayMinDist M (C : Set (Fin n → (Fin l → F))) := by
  intro ΦC
  refine ⟨?_, ?_⟩
  · exact (LinearEquiv.finrank_map_eq (matrixGrayFinEquiv n l M) (C.restrictScalars F))
  · rw [Set.hammingMinDist_def, grayMinDist]
    refine congrArg sInf (Set.ext fun d ↦ ?_)
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, y, hy, hne, hdist⟩
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp hy
      refine ⟨a, ha, b, hb, fun hab ↦ hne (hab ▸ rfl), ?_⟩
      rwa [grayDist_eq_hammingDist_matrixGrayFinEquiv]
    · rintro ⟨a, ha, b, hb, hne, hdist⟩
      refine ⟨matrixGrayFinEquiv n l M a, Submodule.mem_map_of_mem ha,
        matrixGrayFinEquiv n l M b, Submodule.mem_map_of_mem hb,
        fun heq ↦ hne ((matrixGrayFinEquiv n l M).injective heq), ?_⟩
      rwa [← grayDist_eq_hammingDist_matrixGrayFinEquiv]

/-- Theorem 5.4 (`\label{Phi preserves orthogonality}`): if `C` is a Euclidean dual-containing
linear code over `Fin l → F` (`C.euclideanDual ≤ C`) and there exists a unit `λ : Fˣ` such that
`M_i * (M_i)ᵀ = λ • 1` for all `0 ≤ i < n`, then `Φ(C)` is Euclidean dual-containing over `F`,
and in fact `Φ(C)ᵀ = Φ(Cᵀ)` where `Φ(C)` is the Gray image of `C`. -/
theorem euclideanDual_matrixGrayFinEquiv_le {F : Type*} [Field F] {n l : ℕ}
    (M : Fin n → (Matrix (Fin l) (Fin l) F)ˣ)
    (C : LinearCode (Fin l → F) (Fin n))
    (hdual : Submodule.euclideanDual C ≤ C)
    (lam : Fˣ)
    (hM : ∀ i : Fin n, (M i).1 * (M i).1.transpose = (lam : F) • (1 : Matrix (Fin l) (Fin l) F)) :
    let ΦC : LinearCode F (Fin (n * l)) :=
      (C.restrictScalars F).map (matrixGrayFinEquiv n l M).toLinearMap
    ΦC.euclideanDual =
        ((Submodule.euclideanDual C).restrictScalars F).map (matrixGrayFinEquiv n l M).toLinearMap ∧
      ΦC.euclideanDual ≤ ΦC := by
  intro ΦC
  let ΦCdual : LinearCode F (Fin (n * l)) :=
    ((Submodule.euclideanDual C).restrictScalars F).map (matrixGrayFinEquiv n l M).toLinearMap
  have hdot : ∀ c d : Fin n → (Fin l → F),
      (matrixGrayFinEquiv n l M c) ⬝ᵥ (matrixGrayFinEquiv n l M d) =
        ∑ i : Fin n, ∑ j : Fin l, (lam : F) * (c i j * d i j) := by
    intro c d
    have hre : (matrixGrayFinEquiv n l M c) ⬝ᵥ (matrixGrayFinEquiv n l M d) =
        (matrixGrayEquiv n l M c) ⬝ᵥ (matrixGrayEquiv n l M d) := by
      change (∑ p : Fin (n * l),
          matrixGrayEquiv n l M c (finProdFinEquiv.symm p) *
            matrixGrayEquiv n l M d (finProdFinEquiv.symm p)) =
        (matrixGrayEquiv n l M c) ⬝ᵥ (matrixGrayEquiv n l M d)
      exact finProdFinEquiv.symm.sum_comp
        (fun p ↦ matrixGrayEquiv n l M c p * matrixGrayEquiv n l M d p)
    rw [hre, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmat : (∑ x : Fin l, matrixGrayEquiv n l M c (i, x) * matrixGrayEquiv n l M d (i, x)) =
        (c i) ⬝ᵥ ((M i).1 * (M i).1.transpose).mulVec (d i) := by
      simp only [matrixGrayEquiv_apply, Matrix.vecMul, dotProduct, Matrix.mulVec,
        Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hmat, hM i, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      dotProduct, Finset.mul_sum]
  have hsub : ΦCdual ≤ ΦC.euclideanDual := by
    rintro _ ⟨d, hd, rfl⟩
    rw [Submodule.mem_euclideanDual]
    rintro _ ⟨c, hc, rfl⟩
    change (matrixGrayFinEquiv n l M c) ⬝ᵥ (matrixGrayFinEquiv n l M d) = 0
    rw [hdot c d]
    have hcd : c ⬝ᵥ d = 0 := Submodule.mem_euclideanDual.mp hd c hc
    have hcoord : ∀ j : Fin l, ∑ i : Fin n, c i j * d i j = 0 := fun j ↦ by
      simpa [dotProduct, Finset.sum_apply] using congrFun hcd j
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, hcoord j, mul_zero]
  have hfin_C : Module.finrank F (C.restrictScalars F) +
      Module.finrank F ((Submodule.euclideanDual C).restrictScalars F) = n * l := by
    have hCeq := eq_prodCodeOfComponents C
    conv_lhs => rw [hCeq]
    rw [finrank_prodCodeOfComponents, euclideanDual_prodCodeOfComponents,
      finrank_prodCodeOfComponents, ← Finset.sum_add_distrib]
    have hsum : ∑ i : Fin l, (Module.finrank F (prodComponentCode C i) +
        Module.finrank F (Submodule.euclideanDual (prodComponentCode C i))) =
        ∑ _i : Fin l, n := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa using Submodule.finrank_add_finrank_euclideanDual (prodComponentCode C i)
    rw [hsum]
    simp [mul_comm]
  have hfin_eq : Module.finrank F ΦCdual = Module.finrank F ΦC.euclideanDual := by
    have h1 : Module.finrank F ΦCdual =
        Module.finrank F ((Submodule.euclideanDual C).restrictScalars F) :=
      LinearEquiv.finrank_map_eq (matrixGrayFinEquiv n l M)
        ((Submodule.euclideanDual C).restrictScalars F)
    have h2 : Module.finrank F ΦC + Module.finrank F ΦC.euclideanDual = n * l := by
      simpa using Submodule.finrank_add_finrank_euclideanDual ΦC
    have h3 : Module.finrank F ΦC = Module.finrank F (C.restrictScalars F) :=
      LinearEquiv.finrank_map_eq (matrixGrayFinEquiv n l M) (C.restrictScalars F)
    omega
  have heq : ΦC.euclideanDual = ΦCdual :=
    (Submodule.eq_of_le_of_finrank_le hsub hfin_eq.ge).symm
  refine ⟨heq, ?_⟩
  rw [heq]
  rintro _ ⟨d, hd, rfl⟩
  exact Submodule.mem_map_of_mem (hdual hd)

end MatrixGrayMap

end Papers.arxiv_2501_01708
