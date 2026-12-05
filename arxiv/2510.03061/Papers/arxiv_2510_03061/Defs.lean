module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Smooth Trade-off for Tensor PCA via Kikuchi Matrices

This module defines the canonical mathematical objects for our Lean 4 formalization of
Pravesh K. Kothari and Jeff Xu, *Smooth Trade-off for Tensor PCA via Sharp Bounds for Kikuchi
Matrices* (`arXiv:2510.03061`):

## Main definitions

* `SubsetIdx n k`: the canonical finite type `{S : Finset (Fin n) // S.card = k}` of `k`-element
  subsets of `Fin n`, of cardinality `n.choose k`.
* `SymTensor n r`: symmetric order-`r` tensors indexed by `r`-element subsets of `Fin n`.
* `plantedTensor`, `spikedTensor`: rank-1 planted tensor `v^{\otimes r}` and spiked Tensor PCA
  instance `G + λ • v^{\otimes r}`.
* `gaussianTensorMeasure`, `rademacherTensorMeasure`, `uniformBoolMeasure`: i.i.d. standard
  Gaussian and Rademacher product measures on symmetric tensors and boolean vectors.
* `matrixSpectralNorm`: the canonical Euclidean operator norm `‖Matrix.toEuclideanCLM M‖`.
* `kikuchiMatrixEven`: the level-`ℓ` Kikuchi matrix for even `r` (`Definition 1.2`,
  `main.tex:219-223`, `main.tex:474-478`).
* `kikuchiMatrixOdd` and `kikuchiCrossOdd`: the level-`ℓ` Kikuchi matrix for odd `r`
  (`Definition 2.2`, `main.tex:486-490`, using the corrected symmetric-difference size `2 * r - 2`
  matching Figure 1(b) and `main.tex:990`), its step-hyperedge formulas
  `kikuchiOddEdge₁_eq_insert` / `kikuchiOddEdge₂_eq_insert`, and its linear cross-term.
* `EvenTraceWalk` and `OddTraceWalk`: closed even-multiplicity trace-walks (`main.tex:550-558`,
  `assignmentscheme.tex:8-25`).
* `BandeiraConjecture`: Bandeira's smooth-trade-off conjecture (`Conjecture 1.1`,
  `main.tex:179-184`).

## Main results

* `even_card_symmDiff_of_card_eq`: for equal-sized finite sets `I, J`, `|I ∆ J| = 2 * |I \ J|`
  is always even (explaining the `2r - 1` vs `2r - 2` typo in `main.tex:489`).
* `kikuchiMatrixEven_isHermitian`, `kikuchiMatrixOdd_isHermitian`: symmetry of even-`r` and
  odd-`r` Kikuchi matrices.
* `kikuchiMatrixEven_example_r4_l6`: verification of the concrete `r = 4, ℓ = 6` example
  (`main.tex:224-228`).
* `kikuchiMatrixOdd_spiked`: exact quadratic decomposition of `M_ℓ(G + λ v^{\otimes r})` for
  odd `r`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff

/-- The canonical type of `k`-element subsets of `Fin n`. -/
public abbrev SubsetIdx (n k : ℕ) : Type :=
  {S : Finset (Fin n) // S.card = k}

/-- Symmetric order-`r` tensors on `Fin n`, indexed by `r`-element subsets `S ⊆ Fin n`. -/
public abbrev SymTensor (n r : ℕ) : Type :=
  SubsetIdx n r → ℝ

/-- The cardinality of `SubsetIdx n k` is `n.choose k`. -/
theorem card_subsetIdx (n k : ℕ) : Fintype.card (SubsetIdx n k) = n.choose k := by
  classical
  have h : (Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [Fintype.card_subtype, h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The rank-1 symmetric order-`r` tensor `v^{\otimes r}` restricted to `r`-element subsets:
entry at `S` is `∏ i ∈ S, v i`. -/
@[expose] def plantedTensor {n r : ℕ} (v : Fin n → ℝ) : SymTensor n r :=
  fun S ↦ ∏ i ∈ S.1, v i

/-- The entry of `plantedTensor v` at `S` is `∏ i ∈ S.1, v i`. -/
theorem plantedTensor_apply {n r : ℕ} (v : Fin n → ℝ) (S : SubsetIdx n r) :
    plantedTensor v S = ∏ i ∈ S.1, v i := by
  unfold plantedTensor; rfl

/-- The spiked Tensor PCA instance `T = G + λ • v^{\otimes r}`. -/
@[expose] def spikedTensor {n r : ℕ} (lam : ℝ) (v : Fin n → ℝ) (G : SymTensor n r) :
    SymTensor n r :=
  fun S ↦ G S + lam * plantedTensor v S

/-- The entry of `spikedTensor lam v G` at `S` is `G S + lam * plantedTensor v S`. -/
theorem spikedTensor_apply {n r : ℕ} (lam : ℝ) (v : Fin n → ℝ) (G : SymTensor n r)
    (S : SubsetIdx n r) :
    spikedTensor lam v G S = G S + lam * plantedTensor v S := by
  unfold spikedTensor; rfl

/-- The i.i.d. standard Gaussian product measure on symmetric order-`r` tensors `SymTensor n r`,
where each `G_S ~ N(0, 1)` independently for `S ∈ SubsetIdx n r`. -/
@[expose] noncomputable def gaussianTensorMeasure (n r : ℕ) : Measure (SymTensor n r) :=
  Measure.pi fun _ : SubsetIdx n r ↦ ProbabilityTheory.gaussianReal 0 1

/-- Explicit product-measure formula for `gaussianTensorMeasure`. -/
theorem gaussianTensorMeasure_eq_pi (n r : ℕ) :
    gaussianTensorMeasure n r =
      Measure.pi fun _ : SubsetIdx n r ↦ ProbabilityTheory.gaussianReal 0 1 := rfl

instance instIsProbabilityMeasureGaussianTensorMeasure (n r : ℕ) :
    IsProbabilityMeasure (gaussianTensorMeasure n r) := by
  dsimp only [gaussianTensorMeasure]
  infer_instance

/-- The i.i.d. Rademacher (`{±1}`) product measure on symmetric order-`r` tensors. -/
@[expose] noncomputable def rademacherTensorMeasure (n r : ℕ) : Measure (SymTensor n r) :=
  Measure.pi fun _ : SubsetIdx n r ↦ TauCeti.Probability.rademacherMeasure

/-- Explicit product-measure formula for `rademacherTensorMeasure`. -/
theorem rademacherTensorMeasure_eq_pi (n r : ℕ) :
    rademacherTensorMeasure n r =
      Measure.pi fun _ : SubsetIdx n r ↦ TauCeti.Probability.rademacherMeasure := rfl

instance instIsProbabilityMeasureRademacherTensorMeasure (n r : ℕ) :
    IsProbabilityMeasure (rademacherTensorMeasure n r) := by
  dsimp only [rademacherTensorMeasure]
  infer_instance

/-- The uniform product measure on boolean vectors `v ∈ {±1}^n`. -/
@[expose] noncomputable def uniformBoolMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure

instance instIsProbabilityMeasureUniformBoolMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformBoolMeasure n) := by
  dsimp only [uniformBoolMeasure]
  infer_instance

/-- The canonical Euclidean spectral norm `‖M‖_{sp} = ‖Matrix.toEuclideanCLM M‖` of a real
square matrix. -/
@[expose] noncomputable def matrixSpectralNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖

/-- Operator-norm characterization of `matrixSpectralNorm`. -/
theorem matrixSpectralNorm_eq_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    matrixSpectralNorm M = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ := rfl

/-- The spectral norm is always nonnegative. -/
theorem matrixSpectralNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) : 0 ≤ matrixSpectralNorm M :=
  norm_nonneg _

/-- The spectral norm of the zero matrix is zero. -/
theorem matrixSpectralNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixSpectralNorm (0 : Matrix ι ι ℝ) = 0 := by
  simp [matrixSpectralNorm]

/-- Triangle inequality for the spectral norm. -/
theorem matrixSpectralNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    matrixSpectralNorm (A + B) ≤ matrixSpectralNorm A + matrixSpectralNorm B := by
  simpa [matrixSpectralNorm, map_add] using
    norm_add_le (Matrix.toEuclideanCLM (𝕜 := ℝ) A) (Matrix.toEuclideanCLM (𝕜 := ℝ) B)

/-- Reverse triangle inequality for the spectral norm. -/
theorem matrixSpectralNorm_sub_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) :
    matrixSpectralNorm A - matrixSpectralNorm B ≤ matrixSpectralNorm (A + B) := by
  have h := matrixSpectralNorm_add_le (A + B) (-B)
  have hneg : matrixSpectralNorm (-B) = matrixSpectralNorm B := by
    simp [matrixSpectralNorm, map_neg]
  have hsum : A + B + -B = A := by simp
  rw [hsum, hneg] at h
  linarith

/-- Homogeneity of the spectral norm under real scalar multiplication. -/
theorem matrixSpectralNorm_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (A : Matrix ι ι ℝ) :
    matrixSpectralNorm (c • A) = |c| * matrixSpectralNorm A := by
  simp [matrixSpectralNorm, map_smul, norm_smul]

/-- For equal-sized finite sets `I` and `J`, the symmetric difference has cardinality
`2 * |I \ J|`, and in particular is always even. -/
theorem card_symmDiff_eq_two_mul_card_sdiff {α : Type*} [DecidableEq α]
    {I J : Finset α} (hcard : I.card = J.card) :
    (I ∆ J).card = 2 * (I \ J).card := by
  have hdisj : Disjoint (I \ J) (J \ I) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  have hsd : (I \ J).card = (J \ I).card := by
    have h1 := Finset.card_sdiff_add_card_inter I J
    have h2 := Finset.card_sdiff_add_card_inter J I
    rw [Finset.inter_comm] at h2
    omega
  rw [symmDiff_def, Finset.card_union_of_disjoint hdisj, ← hsd, two_mul]

/-- The cardinality of the symmetric difference of two equal-sized finite sets is always even. -/
theorem even_card_symmDiff_of_card_eq {α : Type*} [DecidableEq α]
    {I J : Finset α} (hcard : I.card = J.card) :
    Even (I ∆ J).card :=
  ⟨(I \ J).card, by rw [card_symmDiff_eq_two_mul_card_sdiff hcard, two_mul]⟩

/-- Level-`ℓ` Kikuchi matrix for even order `r` (`Definition 1.2`, `main.tex:219-223`,
`main.tex:474-478`): indexed by `I, J ∈ SubsetIdx n ℓ`, with entry `G_{I ∆ J}` when
`|I ∆ J| = r` and `0` otherwise. -/
@[expose] def kikuchiMatrixEven (n r ℓ : ℕ) (G : SymTensor n r) :
    Matrix (SubsetIdx n ℓ) (SubsetIdx n ℓ) ℝ :=
  fun I J ↦ if h : (I.1 ∆ J.1).card = r then G ⟨I.1 ∆ J.1, h⟩ else 0

/-- Entry formula for `kikuchiMatrixEven`. -/
theorem kikuchiMatrixEven_apply (n r ℓ : ℕ) (G : SymTensor n r) (I J : SubsetIdx n ℓ) :
    kikuchiMatrixEven n r ℓ G I J =
      if h : (I.1 ∆ J.1).card = r then G ⟨I.1 ∆ J.1, h⟩ else 0 := by
  unfold kikuchiMatrixEven; rfl

/-- The even-`r` Kikuchi matrix is real symmetric (`IsHermitian`). -/
theorem kikuchiMatrixEven_isHermitian (n r ℓ : ℕ) (G : SymTensor n r) :
    (kikuchiMatrixEven n r ℓ G).IsHermitian := by
  ext I J
  simp only [Matrix.conjTranspose_apply, star_trivial, kikuchiMatrixEven_apply]
  have hsymm : J.1 ∆ I.1 = I.1 ∆ J.1 := symmDiff_comm J.1 I.1
  by_cases h : (I.1 ∆ J.1).card = r
  · have h' : (J.1 ∆ I.1).card = r := by rw [hsymm]; exact h
    rw [dite_eq_left h', dite_eq_left h]
    congr 1
    exact Subtype.ext hsymm
  · have h' : ¬ (J.1 ∆ I.1).card = r := by rw [hsymm]; exact h
    rw [dite_eq_right h', dite_eq_right h]

/-- Linearity of `kikuchiMatrixEven` under addition of tensors. -/
theorem kikuchiMatrixEven_add (n r ℓ : ℕ) (G H : SymTensor n r) :
    kikuchiMatrixEven n r ℓ (fun S ↦ G S + H S) =
      kikuchiMatrixEven n r ℓ G + kikuchiMatrixEven n r ℓ H := by
  ext I J
  simp only [Matrix.add_apply, kikuchiMatrixEven_apply]
  split_ifs <;> simp

/-- Linearity of `kikuchiMatrixEven` under scalar multiplication. -/
theorem kikuchiMatrixEven_smul (n r ℓ : ℕ) (c : ℝ) (G : SymTensor n r) :
    kikuchiMatrixEven n r ℓ (fun S ↦ c * G S) = c • kikuchiMatrixEven n r ℓ G := by
  ext I J
  simp only [Matrix.smul_apply, smul_eq_mul, kikuchiMatrixEven_apply]
  split_ifs <;> simp

/-- Spiked decomposition `M_ℓ(G + λ v^{\otimes r}) = M_ℓ(G) + λ • M_ℓ(v^{\otimes r})` for
even `r`. -/
theorem kikuchiMatrixEven_spiked (n r ℓ : ℕ) (lam : ℝ) (v : Fin n → ℝ) (G : SymTensor n r) :
    kikuchiMatrixEven n r ℓ (spikedTensor lam v G) =
      kikuchiMatrixEven n r ℓ G + lam • kikuchiMatrixEven n r ℓ (plantedTensor v) := by
  rw [← kikuchiMatrixEven_smul, ← kikuchiMatrixEven_add]
  rfl

/-- Verification of the concrete `r = 4, ℓ = 6` example (`main.tex:224-228`): for
`I = {v₁,v₂,v₃,v₄,v₅,v₆}` and `J = {v₁,v₂,v₃,v₄,v₇,v₈}` with all eight vertices distinct,
`M_6(G)[I, J] = G_{v₅,v₆,v₇,v₈}`. -/
theorem kikuchiMatrixEven_example_r4_l6 {n : ℕ} (G : SymTensor n 4)
    (v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ : Fin n)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅) (h16 : v₁ ≠ v₆)
    (h17 : v₁ ≠ v₇) (h18 : v₁ ≠ v₈) (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h26 : v₂ ≠ v₆) (h27 : v₂ ≠ v₇) (h28 : v₂ ≠ v₈) (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅)
    (h36 : v₃ ≠ v₆) (h37 : v₃ ≠ v₇) (h38 : v₃ ≠ v₈) (h45 : v₄ ≠ v₅) (h46 : v₄ ≠ v₆)
    (h47 : v₄ ≠ v₇) (h48 : v₄ ≠ v₈) (h56 : v₅ ≠ v₆) (h57 : v₅ ≠ v₇) (h58 : v₅ ≠ v₈)
    (h67 : v₆ ≠ v₇) (h68 : v₆ ≠ v₈) (h78 : v₇ ≠ v₈) :
    let Iset : Finset (Fin n) := {v₁, v₂, v₃, v₄, v₅, v₆}
    let Jset : Finset (Fin n) := {v₁, v₂, v₃, v₄, v₇, v₈}
    let Eset : Finset (Fin n) := {v₅, v₆, v₇, v₈}
    have hI : Iset.card = 6 := by
      simp [Iset, h12, h13, h14, h15, h16, h23, h24, h25, h26, h34, h35, h36, h45, h46, h56]
    have hJ : Jset.card = 6 := by
      simp [Jset, h12, h13, h14, h17, h18, h23, h24, h27, h28, h34, h37, h38, h47, h48, h78]
    have hE : Eset.card = 4 := by simp [Eset, h56, h57, h58, h67, h68, h78]
    kikuchiMatrixEven n 4 6 G ⟨Iset, hI⟩ ⟨Jset, hJ⟩ = G ⟨Eset, hE⟩ := by
  intro Iset Jset Eset hI hJ hE
  have hsd : Iset ∆ Jset = Eset := by
    ext x
    simp only [Iset, Jset, Eset, Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp_all
    · rintro (rfl | rfl | rfl | rfl)
      · left; exact ⟨by simp, by simp [h57, h58, h15.symm, h25.symm, h35.symm, h45.symm]⟩
      · left; exact ⟨by simp, by simp [h67, h68, h16.symm, h26.symm, h36.symm, h46.symm]⟩
      · right; exact ⟨by simp, by simp [h57.symm, h67.symm, h17.symm, h27.symm, h37.symm, h47.symm]⟩
      · right; exact ⟨by simp, by simp [h58.symm, h68.symm, h18.symm, h28.symm, h38.symm, h48.symm]⟩
  simp only [kikuchiMatrixEven_apply]
  have hc : (Iset ∆ Jset).card = 4 := by rw [hsd]; exact hE
  rw [dite_eq_left hc]
  congr 1
  exact Subtype.ext hsd

/-- The finite set of step-configurations `(t, S₁, T₁)` entering the odd-`r` Kikuchi matrix entry
`M_ℓ[I, J]`: `t ∈ [n] \ (I ∪ J)`, `S₁ ⊆ I \ J` of size `r / 2`, and `T₁ ⊆ J \ I` of size
`r / 2`, where `S₂ = (I \ J) \ S₁` and `T₂ = (J \ I) \ T₁`. -/
@[expose] def kikuchiOddStepSet {n r ℓ : ℕ} (I J : SubsetIdx n ℓ) :
    Finset (Fin n × Finset (Fin n) × Finset (Fin n)) :=
  (Finset.univ \ (I.1 ∪ J.1)) ×ˢ
    ((I.1 \ J.1).powersetCard (r / 2) ×ˢ (J.1 \ I.1).powersetCard (r / 2))

/-- Membership characterization for `kikuchiOddStepSet`. -/
theorem mem_kikuchiOddStepSet {n r ℓ : ℕ} {I J : SubsetIdx n ℓ}
    {cfg : Fin n × Finset (Fin n) × Finset (Fin n)} :
    cfg ∈ kikuchiOddStepSet (r := r) I J ↔
      cfg.1 ∉ I.1 ∪ J.1 ∧
      (cfg.2.1 ⊆ I.1 \ J.1 ∧ cfg.2.1.card = r / 2) ∧
      (cfg.2.2 ⊆ J.1 \ I.1 ∧ cfg.2.2.card = r / 2) := by
  simp only [kikuchiOddStepSet, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_powersetCard]

/-- Exact cardinality formula for `kikuchiOddStepSet`. -/
theorem card_kikuchiOddStepSet {n r ℓ : ℕ} (I J : SubsetIdx n ℓ) :
    (kikuchiOddStepSet (r := r) I J).card =
      (n - (I.1 ∪ J.1).card) *
        ((I.1 \ J.1).card.choose (r / 2) * (J.1 \ I.1).card.choose (r / 2)) := by
  rw [kikuchiOddStepSet, Finset.card_product, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin]

/-- First hyperedge `S₁ ∪ T₁ ∪ {t}` of an odd-`r` Kikuchi step configuration. -/
@[expose] def kikuchiOddEdge₁ {n : ℕ} (cfg : Fin n × Finset (Fin n) × Finset (Fin n)) :
    Finset (Fin n) :=
  insert cfg.1 (cfg.2.1 ∪ cfg.2.2)

/-- Formula for `kikuchiOddEdge₁` as an inserted union. -/
theorem kikuchiOddEdge₁_eq_insert {n : ℕ} (cfg : Fin n × Finset (Fin n) × Finset (Fin n)) :
    kikuchiOddEdge₁ cfg = insert cfg.1 (cfg.2.1 ∪ cfg.2.2) := rfl

/-- Second hyperedge `((I \ J) \ S₁) ∪ ((J \ I) \ T₁) ∪ {t}` of an odd-`r` Kikuchi step
configuration. -/
@[expose] def kikuchiOddEdge₂ {n ℓ : ℕ} (I J : SubsetIdx n ℓ)
    (cfg : Fin n × Finset (Fin n) × Finset (Fin n)) : Finset (Fin n) :=
  insert cfg.1 (((I.1 \ J.1) \ cfg.2.1) ∪ ((J.1 \ I.1) \ cfg.2.2))

/-- Formula for `kikuchiOddEdge₂` as an inserted union. -/
theorem kikuchiOddEdge₂_eq_insert {n ℓ : ℕ} (I J : SubsetIdx n ℓ)
    (cfg : Fin n × Finset (Fin n) × Finset (Fin n)) :
    kikuchiOddEdge₂ I J cfg =
      insert cfg.1 (((I.1 \ J.1) \ cfg.2.1) ∪ ((J.1 \ I.1) \ cfg.2.2)) := rfl

/-- When `r` is odd and `|I ∆ J| = 2 * r - 2`, the first hyperedge of any step configuration in
`kikuchiOddStepSet I J` has cardinality `r`. -/
theorem card_kikuchiOddEdge₁ {n r ℓ : ℕ} (hr : Odd r) {I J : SubsetIdx n ℓ}
    (hIJ : (I.1 ∆ J.1).card = 2 * r - 2) {cfg : Fin n × Finset (Fin n) × Finset (Fin n)}
    (hcfg : cfg ∈ kikuchiOddStepSet (r := r) I J) :
    (kikuchiOddEdge₁ cfg).card = r := by
  rcases cfg with ⟨t, S₁, T₁⟩
  simp only [kikuchiOddStepSet, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_powersetCard, Finset.mem_union] at hcfg
  rcases hcfg with ⟨ht, ⟨hS₁sub, hS₁c⟩, ⟨hT₁sub, hT₁c⟩⟩
  have hdisjST : Disjoint S₁ T₁ := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hT₁sub hy)).2 (Finset.mem_sdiff.mp (hS₁sub hx)).1
  have htnot : t ∉ S₁ ∪ T₁ := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact ht (Or.inl (Finset.mem_sdiff.mp (hS₁sub h)).1)
    · exact ht (Or.inr (Finset.mem_sdiff.mp (hT₁sub h)).1)
  rcases hr with ⟨h, rfl⟩
  have hhalf : (2 * h + 1) / 2 = h := by omega
  rw [kikuchiOddEdge₁, Finset.card_insert_of_notMem htnot,
    Finset.card_union_of_disjoint hdisjST, hS₁c, hT₁c, hhalf]
  omega

/-- When `r` is odd and `|I ∆ J| = 2 * r - 2`, the second hyperedge of any step configuration in
`kikuchiOddStepSet I J` has cardinality `r`. -/
theorem card_kikuchiOddEdge₂ {n r ℓ : ℕ} (hr : Odd r) {I J : SubsetIdx n ℓ}
    (hIJ : (I.1 ∆ J.1).card = 2 * r - 2) {cfg : Fin n × Finset (Fin n) × Finset (Fin n)}
    (hcfg : cfg ∈ kikuchiOddStepSet (r := r) I J) :
    (kikuchiOddEdge₂ I J cfg).card = r := by
  rcases cfg with ⟨t, S₁, T₁⟩
  simp only [kikuchiOddStepSet, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_powersetCard, Finset.mem_union] at hcfg
  rcases hcfg with ⟨ht, ⟨hS₁sub, hS₁c⟩, ⟨hT₁sub, hT₁c⟩⟩
  have hsdI : (I.1 \ J.1).card = r - 1 := by
    have h2 := card_symmDiff_eq_two_mul_card_sdiff (I := I.1) (J := J.1) (I.2.trans J.2.symm)
    omega
  have hsdJ : (J.1 \ I.1).card = r - 1 := by
    have h2 := card_symmDiff_eq_two_mul_card_sdiff (I := J.1) (J := I.1) (J.2.trans I.2.symm)
    rw [symmDiff_comm] at h2
    omega
  have hdisjST : Disjoint ((I.1 \ J.1) \ S₁) ((J.1 \ I.1) \ T₁) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have htnot : t ∉ ((I.1 \ J.1) \ S₁) ∪ ((J.1 \ I.1) \ T₁) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h | h
    · exact ht (Or.inl (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1)
    · exact ht (Or.inr (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1)
  rcases hr with ⟨h, rfl⟩
  have hhalf : (2 * h + 1) / 2 = h := by omega
  rw [kikuchiOddEdge₂, Finset.card_insert_of_notMem htnot,
    Finset.card_union_of_disjoint hdisjST, Finset.card_sdiff_of_subset hS₁sub,
    Finset.card_sdiff_of_subset hT₁sub, hsdI, hsdJ, hS₁c, hT₁c, hhalf]
  omega

/-- Level-`ℓ` Kikuchi matrix for odd order `r ≥ 3` (`Definition 2.2`, `main.tex:486-490`,
with the corrected symmetric-difference size `|I ∆ J| = 2 * r - 2` matching Figure 1(b) and
`main.tex:990`): for `|I ∆ J| = 2 * r - 2`,
`M_ℓ(G)[I, J] = ∑ (t, S₁, T₁) ∈ kikuchiOddStepSet I J, G_{e₁} * G_{e₂}`, and `0` otherwise. -/
@[expose] def kikuchiMatrixOdd (n r ℓ : ℕ) (G : SymTensor n r) :
    Matrix (SubsetIdx n ℓ) (SubsetIdx n ℓ) ℝ :=
  fun I J ↦
    if h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2 then
      ∑ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
        G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
          G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩
    else 0

/-- Entry formula for `kikuchiMatrixOdd`. -/
theorem kikuchiMatrixOdd_apply (n r ℓ : ℕ) (G : SymTensor n r) (I J : SubsetIdx n ℓ) :
    kikuchiMatrixOdd n r ℓ G I J =
      if h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2 then
        ∑ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
          G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
            G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩
      else 0 := rfl

/-- The odd-`r` Kikuchi matrix is real symmetric (`IsHermitian`). -/
theorem kikuchiMatrixOdd_isHermitian (n r ℓ : ℕ) (G : SymTensor n r) :
    (kikuchiMatrixOdd n r ℓ G).IsHermitian := by
  ext I J
  simp only [Matrix.conjTranspose_apply, star_trivial, kikuchiMatrixOdd]
  have hsymm : J.1 ∆ I.1 = I.1 ∆ J.1 := symmDiff_comm J.1 I.1
  by_cases h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2
  · have h' : Odd r ∧ (J.1 ∆ I.1).card = 2 * r - 2 := ⟨h.1, by rw [hsymm]; exact h.2⟩
    rw [dite_eq_left h', dite_eq_left h]
    refine Finset.sum_bij (fun cfg _ ↦ ⟨(cfg.1.1, cfg.1.2.2, cfg.1.2.1), by
      rcases cfg with ⟨⟨t, S₁, T₁⟩, hcfg⟩
      simp only [kikuchiOddStepSet, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_powersetCard, Finset.mem_union] at hcfg ⊢
      exact ⟨fun ht ↦ hcfg.1 (Or.symm ht), hcfg.2.2, hcfg.2.1⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun a _ b _ hab ↦ by
        rcases a with ⟨⟨t1, S1, T1⟩, _⟩
        rcases b with ⟨⟨t2, S2, T2⟩, _⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        rfl)
      (fun b _ ↦ ⟨⟨(b.1.1, b.1.2.2, b.1.2.1), by
        rcases b with ⟨⟨t, S₁, T₁⟩, hb⟩
        simp only [kikuchiOddStepSet, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_powersetCard, Finset.mem_union] at hb ⊢
        exact ⟨fun ht ↦ hb.1 (Or.symm ht), hb.2.2, hb.2.1⟩⟩,
        Finset.mem_attach _ _, by rcases b with ⟨⟨t, S₁, T₁⟩, _⟩; rfl⟩)
      (fun a _ ↦ by
        have he1 : kikuchiOddEdge₁ (a.1.1, a.1.2.2, a.1.2.1) = kikuchiOddEdge₁ a.1 := by
          simp [kikuchiOddEdge₁, Finset.union_comm]
        have he2 : kikuchiOddEdge₂ I J (a.1.1, a.1.2.2, a.1.2.1) =
            kikuchiOddEdge₂ J I a.1 := by
          simp [kikuchiOddEdge₂, Finset.union_comm]
        congr 1 <;> congr 1 <;> apply Subtype.ext <;> [exact he1.symm; exact he2.symm])
  · have h' : ¬ (Odd r ∧ (J.1 ∆ I.1).card = 2 * r - 2) := by
      rwa [hsymm]
    rw [dite_eq_right h', dite_eq_right h]

/-- The linear cross-term matrix arising in `kikuchiMatrixOdd n r ℓ (spikedTensor lam v G)`:
its `(I, J)` entry sums `v_{e₁} * G_{e₂} + G_{e₁} * v_{e₂}` over all odd-`r` step
configurations. -/
@[expose] def kikuchiCrossOdd (n r ℓ : ℕ) (v : Fin n → ℝ) (G : SymTensor n r) :
    Matrix (SubsetIdx n ℓ) (SubsetIdx n ℓ) ℝ :=
  fun I J ↦
    if h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2 then
      ∑ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
        (plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
            G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩ +
          G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
            plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩)
    else 0

/-- Entry formula for `kikuchiCrossOdd`. -/
theorem kikuchiCrossOdd_apply (n r ℓ : ℕ) (v : Fin n → ℝ) (G : SymTensor n r)
    (I J : SubsetIdx n ℓ) :
    kikuchiCrossOdd n r ℓ v G I J =
      if h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2 then
        ∑ cfg ∈ (kikuchiOddStepSet (r := r) I J).attach,
          (plantedTensor v ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
              G ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩ +
            G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ h.1 h.2 cfg.2⟩ *
              plantedTensor v ⟨kikuchiOddEdge₂ I J cfg.1, card_kikuchiOddEdge₂ h.1 h.2 cfg.2⟩)
      else 0 := rfl

/-- Exact quadratic decomposition of the odd-`r` Kikuchi matrix on a spiked tensor
`T = G + λ v^{\otimes r}`:
`M_ℓ(T) = M_ℓ(G) + λ • M_cross(v, G) + λ² • M_ℓ(v^{\otimes r})`. -/
theorem kikuchiMatrixOdd_spiked (n r ℓ : ℕ) (lam : ℝ) (v : Fin n → ℝ) (G : SymTensor n r) :
    kikuchiMatrixOdd n r ℓ (spikedTensor lam v G) =
      kikuchiMatrixOdd n r ℓ G + lam • kikuchiCrossOdd n r ℓ v G +
        lam ^ 2 • kikuchiMatrixOdd n r ℓ (plantedTensor v) := by
  ext I J
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kikuchiMatrixOdd, kikuchiCrossOdd]
  split_ifs with h
  · simp only [spikedTensor_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    ring
  · simp

/-- `kikuchiCrossOdd` is real symmetric (`IsHermitian`). -/
theorem kikuchiCrossOdd_isHermitian (n r ℓ : ℕ) (v : Fin n → ℝ) (G : SymTensor n r) :
    (kikuchiCrossOdd n r ℓ v G).IsHermitian := by
  ext I J
  simp only [Matrix.conjTranspose_apply, star_trivial, kikuchiCrossOdd]
  have hsymm : J.1 ∆ I.1 = I.1 ∆ J.1 := symmDiff_comm J.1 I.1
  by_cases h : Odd r ∧ (I.1 ∆ J.1).card = 2 * r - 2
  · have h' : Odd r ∧ (J.1 ∆ I.1).card = 2 * r - 2 := ⟨h.1, by rw [hsymm]; exact h.2⟩
    rw [dite_eq_left h', dite_eq_left h]
    refine Finset.sum_bij (fun cfg _ ↦ ⟨(cfg.1.1, cfg.1.2.2, cfg.1.2.1), by
      rcases cfg with ⟨⟨t, S₁, T₁⟩, hcfg⟩
      simp only [kikuchiOddStepSet, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_powersetCard, Finset.mem_union] at hcfg ⊢
      exact ⟨fun ht ↦ hcfg.1 (Or.symm ht), hcfg.2.2, hcfg.2.1⟩⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun a _ b _ hab ↦ by
        rcases a with ⟨⟨t1, S1, T1⟩, _⟩
        rcases b with ⟨⟨t2, S2, T2⟩, _⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq] at hab
        rcases hab with ⟨rfl, rfl, rfl⟩
        rfl)
      (fun b _ ↦ ⟨⟨(b.1.1, b.1.2.2, b.1.2.1), by
        rcases b with ⟨⟨t, S₁, T₁⟩, hb⟩
        simp only [kikuchiOddStepSet, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and, Finset.mem_powersetCard, Finset.mem_union] at hb ⊢
        exact ⟨fun ht ↦ hb.1 (Or.symm ht), hb.2.2, hb.2.1⟩⟩,
        Finset.mem_attach _ _, by rcases b with ⟨⟨t, S₁, T₁⟩, _⟩; rfl⟩)
      (fun a _ ↦ by
        have he1 : kikuchiOddEdge₁ (a.1.1, a.1.2.2, a.1.2.1) = kikuchiOddEdge₁ a.1 := by
          simp [kikuchiOddEdge₁, Finset.union_comm]
        have he2 : kikuchiOddEdge₂ I J (a.1.1, a.1.2.2, a.1.2.1) =
            kikuchiOddEdge₂ J I a.1 := by
          simp [kikuchiOddEdge₂, Finset.union_comm]
        congr 1
        · congr 1
          · congr 1; exact Subtype.ext he1.symm
          · congr 1; exact Subtype.ext he2.symm
        · congr 1
          · congr 1; exact Subtype.ext he1.symm
          · congr 1; exact Subtype.ext he2.symm)
  · have h' : ¬ (Odd r ∧ (J.1 ∆ I.1).card = 2 * r - 2) := by
      rwa [hsymm]
    rw [dite_eq_right h', dite_eq_right h]

/-- Closed even-multiplicity trace-walk of length `2 * q` for the level-`ℓ` even-`r` Kikuchi
matrix (`Definition 2.3`, `main.tex:550-558`). -/
@[ext]
structure EvenTraceWalk (n r ℓ q : ℕ) where
  /-- Sequence of `ℓ`-element boundary subsets `S_t` (`t ∈ Fin (2 * q)`), read cyclically. -/
  boundary : Fin (2 * q) → SubsetIdx n ℓ
  /-- Every step traverses a hyperedge of cardinality `r`. -/
  step_card : ∀ t : Fin (2 * q),
    ((boundary t).1 ∆ (boundary (finRotate (2 * q) t)).1).card = r
  /-- Every hyperedge appears in an even number of steps. -/
  even_mul : ∀ e : SubsetIdx n r,
    Even (Finset.univ.filter fun t : Fin (2 * q) ↦
      (boundary t).1 ∆ (boundary (finRotate (2 * q) t)).1 = e.1).card

/-- The hyperedge traversed at step `t` of an even-`r` trace-walk. -/
@[expose] def EvenTraceWalk.edge {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    SubsetIdx n r :=
  ⟨(P.boundary t).1 ∆ (P.boundary (finRotate (2 * q) t)).1, P.step_card t⟩

/-- Underlying subset of the hyperedge traversed at step `t` of an even-`r` trace-walk. -/
theorem EvenTraceWalk.edge_val {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    (P.edge t).1 = (P.boundary t).1 ∆ (P.boundary (finRotate (2 * q) t)).1 := rfl

/-- Multiplicity of hyperedge `e` in an even-`r` trace-walk `P`. -/
@[expose] def EvenTraceWalk.edgeMul {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q)
    (e : SubsetIdx n r) : ℕ :=
  (Finset.univ.filter fun t : Fin (2 * q) ↦ P.edge t = e).card

/-- Filter-cardinality formula for `EvenTraceWalk.edgeMul`. -/
theorem EvenTraceWalk.edgeMul_eq_card_filter {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q)
    (e : SubsetIdx n r) :
    P.edgeMul e = (Finset.univ.filter fun t : Fin (2 * q) ↦ P.edge t = e).card := rfl

/-- Every hyperedge has even multiplicity in an `EvenTraceWalk`. -/
theorem EvenTraceWalk.even_edgeMul {n r ℓ q : ℕ} (P : EvenTraceWalk n r ℓ q) (e : SubsetIdx n r) :
    Even (P.edgeMul e) := by
  have hfilt : (Finset.univ.filter fun t : Fin (2 * q) ↦ P.edge t = e) =
      (Finset.univ.filter fun t : Fin (2 * q) ↦
        (P.boundary t).1 ∆ (P.boundary (finRotate (2 * q) t)).1 = e.1) := by
    ext t; simp [EvenTraceWalk.edge, Subtype.ext_iff]
  rw [EvenTraceWalk.edgeMul, hfilt]
  exact P.even_mul e

noncomputable instance instFintypeEvenTraceWalk (n r ℓ q : ℕ) :
    Fintype (EvenTraceWalk n r ℓ q) :=
  have : Finite (EvenTraceWalk n r ℓ q) :=
    Finite.of_injective EvenTraceWalk.boundary (fun _ _ h ↦ EvenTraceWalk.ext h)
  Fintype.ofFinite _

noncomputable instance instDecidableEqEvenTraceWalk (n r ℓ q : ℕ) :
    DecidableEq (EvenTraceWalk n r ℓ q) :=
  Classical.decEq _

/-- Closed even-multiplicity generalized trace-walk of length `2 * q` for the level-`ℓ` odd-`r`
Kikuchi matrix (`Definition 3.1`, `assignmentscheme.tex:8-25`). -/
@[ext]
structure OddTraceWalk (n r ℓ q : ℕ) where
  /-- Sequence of `ℓ`-element boundary subsets `S_t` (`t ∈ Fin (2 * q)`), read cyclically. -/
  boundary : Fin (2 * q) → SubsetIdx n ℓ
  /-- Intermediate vertex and equal-partition data at each step `t`. -/
  stepCfg : Fin (2 * q) → Fin n × Finset (Fin n) × Finset (Fin n)
  /-- `r` is odd and every step has `|S_t ∆ S_{t+1}| = 2 * r - 2`. -/
  step_card : ∀ t : Fin (2 * q),
    Odd r ∧ ((boundary t).1 ∆ (boundary (finRotate (2 * q) t)).1).card = 2 * r - 2
  /-- Each step configuration lies in `kikuchiOddStepSet`. -/
  stepCfg_mem : ∀ t : Fin (2 * q),
    stepCfg t ∈ kikuchiOddStepSet (r := r) (boundary t) (boundary (finRotate (2 * q) t))
  /-- Every hyperedge appears an even number of times among the `4 * q` edge slots
  `Fin (2 * q) × Bool`. -/
  even_mul : ∀ e : SubsetIdx n r,
    Even (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
      (if p.2 then kikuchiOddEdge₂ (boundary p.1) (boundary (finRotate (2 * q) p.1)) (stepCfg p.1)
        else kikuchiOddEdge₁ (stepCfg p.1)) = e.1).card

/-- The hyperedge traversed in slot `p = (t, b)` (`false` for `e_A`, `true` for `e_B`) of an
odd-`r` trace-walk. -/
@[expose] def OddTraceWalk.edge {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (p : Fin (2 * q) × Bool) : SubsetIdx n r :=
  if p.2 then
    ⟨kikuchiOddEdge₂ (P.boundary p.1) (P.boundary (finRotate (2 * q) p.1)) (P.stepCfg p.1),
      card_kikuchiOddEdge₂ (P.step_card p.1).1 (P.step_card p.1).2 (P.stepCfg_mem p.1)⟩
  else
    ⟨kikuchiOddEdge₁ (P.stepCfg p.1),
      card_kikuchiOddEdge₁ (P.step_card p.1).1 (P.step_card p.1).2 (P.stepCfg_mem p.1)⟩

/-- Underlying subset of the hyperedge traversed in slot `p` of an `OddTraceWalk`. -/
theorem OddTraceWalk.edge_val {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (p : Fin (2 * q) × Bool) :
    (P.edge p).1 =
      if p.2 then
        kikuchiOddEdge₂ (P.boundary p.1) (P.boundary (finRotate (2 * q) p.1)) (P.stepCfg p.1)
      else
        kikuchiOddEdge₁ (P.stepCfg p.1) := by
  cases hp : p.2 <;> simp [OddTraceWalk.edge, hp]

/-- Underlying subset of the first hyperedge (`false` slot) at step `t` of an `OddTraceWalk`. -/
theorem OddTraceWalk.edge_val_false {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    (P.edge (t, false)).1 = kikuchiOddEdge₁ (P.stepCfg t) := by
  simp [OddTraceWalk.edge]

/-- Underlying subset of the second hyperedge (`true` slot) at step `t` of an `OddTraceWalk`. -/
theorem OddTraceWalk.edge_val_true {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (t : Fin (2 * q)) :
    (P.edge (t, true)).1 =
      kikuchiOddEdge₂ (P.boundary t) (P.boundary (finRotate (2 * q) t)) (P.stepCfg t) := by
  simp [OddTraceWalk.edge]

/-- Multiplicity of hyperedge `e` in an odd-`r` trace-walk `P`. -/
@[expose] def OddTraceWalk.edgeMul {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (e : SubsetIdx n r) : ℕ :=
  (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ P.edge p = e).card

/-- Filter-cardinality formula for `OddTraceWalk.edgeMul`. -/
theorem OddTraceWalk.edgeMul_eq_card_filter {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q)
    (e : SubsetIdx n r) :
    P.edgeMul e = (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ P.edge p = e).card := rfl

/-- Every hyperedge has even multiplicity in an `OddTraceWalk`. -/
theorem OddTraceWalk.even_edgeMul {n r ℓ q : ℕ} (P : OddTraceWalk n r ℓ q) (e : SubsetIdx n r) :
    Even (P.edgeMul e) := by
  have hfilt : (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦ P.edge p = e) =
      (Finset.univ.filter fun p : Fin (2 * q) × Bool ↦
        (if p.2 then
            kikuchiOddEdge₂ (P.boundary p.1) (P.boundary (finRotate (2 * q) p.1)) (P.stepCfg p.1)
          else kikuchiOddEdge₁ (P.stepCfg p.1)) = e.1) := by
    ext p; by_cases hp : p.2 <;> simp [OddTraceWalk.edge, hp, Subtype.ext_iff]
  rw [OddTraceWalk.edgeMul, hfilt]
  exact P.even_mul e

noncomputable instance instFintypeOddTraceWalk (n r ℓ q : ℕ) :
    Fintype (OddTraceWalk n r ℓ q) :=
  have : Finite (OddTraceWalk n r ℓ q) :=
    Finite.of_injective (fun P : OddTraceWalk n r ℓ q ↦ (P.boundary, P.stepCfg))
      (fun _ _ h ↦ OddTraceWalk.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  Fintype.ofFinite _

noncomputable instance instDecidableEqOddTraceWalk (n r ℓ q : ℕ) :
    DecidableEq (OddTraceWalk n r ℓ q) :=
  Classical.decEq _

/-- Vertex status for a step from `U` to `V` (optionally through intermediate set `W`):
dormant (`U ∩ V`), outgoing active (`U \ V`), or incoming active (`(V ∪ W) \ U`). -/
inductive VertexStepStatus
  | dormant
  | outgoingActive
  | incomingActive
  deriving DecidableEq, Repr

/-- Vertex status classification at a step from `U` to `V` through intermediate set `W`
(`Definition 2.4`, `main.tex:572-578`, `assignmentscheme.tex:40-46`). -/
@[expose] def vertexStatusAtStep {n : ℕ} (U V W : Finset (Fin n)) (v : Fin n) :
    Option VertexStepStatus :=
  if v ∈ U ∩ V then some .dormant
  else if v ∈ U \ V then some .outgoingActive
  else if v ∈ (V ∪ W) \ U then some .incomingActive
  else none

/-- Edge/step appearance status: first (`F`), middle (`H`), or last (`L`)
(`Definition 3.4`, `assignmentscheme.tex:71-75`). -/
inductive EdgeAppearance
  | first
  | middle
  | last
  deriving DecidableEq, Repr

/-- The detection signal-strength threshold induced by a level-`ℓ` even-`r` Kikuchi spectral
norm bound `B`: `λ_{r,ℓ}(n, B) = 2 * B / (choose (n - ℓ) (r / 2) * choose ℓ (r / 2))`. -/
@[expose] noncomputable def kikuchiDetectionThreshold (n r ℓ : ℕ) (B : ℝ) : ℝ :=
  2 * B / (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ)

/-- Explicit formula for `kikuchiDetectionThreshold`. -/
theorem kikuchiDetectionThreshold_eq (n r ℓ : ℕ) (B : ℝ) :
    kikuchiDetectionThreshold n r ℓ B =
      2 * B / (((n - ℓ).choose (r / 2) * ℓ.choose (r / 2) : ℕ) : ℝ) := rfl

/-- **Bandeira's Conjecture** (`Conjecture 1.1`, `main.tex:179-184`, citing Bandeira 2024):
for any even `r ≥ 4`, there exist level-`ℓ` Kikuchi spectral-norm bounds `B(n, ℓ)` holding with
probability `1 - o_n(1)` such that the resulting threshold `λ_{r,ℓ}(n)` satisfies
`lim_{ℓ → ∞} limsup_{n → ∞} n^{r/4} * λ_{r,ℓ}(n) = 0`. -/
@[expose] def BandeiraConjecture (r : ℕ) : Prop :=
  ∃ (δ : ℝ), 0 < δ ∧
    ∃ (B : ℕ → ℕ → ℝ),
      (∀ ℓ : ℕ, r / 2 ≤ ℓ →
        Filter.Tendsto
          (fun n : ℕ ↦ (gaussianTensorMeasure n r).real
            {G | B n ℓ < matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)})
          Filter.atTop (nhds 0)) ∧
      Filter.Tendsto
        (fun ℓ : ℕ ↦ Filter.limsup
          (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / 4) * kikuchiDetectionThreshold n r ℓ (B n ℓ))
          Filter.atTop)
        Filter.atTop (nhds 0)

end Papers.arxiv_2510_03061
