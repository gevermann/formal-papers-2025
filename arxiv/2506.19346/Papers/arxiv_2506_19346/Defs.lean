module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AlmostMDS
public import PaperLib.InformationTheory.Coding.MDSDefect
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Coding.SingletonBound

import TauCeti.InformationTheory.Coding.EuclideanDual
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Generalized Roth-Lempel Codes, Singleton Defect, and NMDS Predicates

This module formalizes the foundational definitions and matrix presentations from Sections 1–3 of
Zhonghao Liang and Qunying Liao, *"Two classes of NMDS codes from Roth-Lempel codes"*
(`arXiv:2506.19346v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

It reuses the canonical `TauCeti.singletonDefect`, `TauCeti.IsAMDS`, and `TauCeti.IsNMDS`
definitions from `PaperLib.InformationTheory.Coding.{MDSDefect,AlmostMDS}`.

## Main declarations

* `Papers.arxiv_2506_19346.isAMDS_iff_singletonDefect_eq_one`,
  `Papers.arxiv_2506_19346.isNMDS_iff_hammingMinDist_eq`: Section 1 Singleton-defect and
  `[n, k, n - k]` minimum-distance characterizations of `TauCeti.IsAMDS` and `TauCeti.IsNMDS`.
* `Papers.arxiv_2506_19346.grlEvalLinearMap`,
  `Papers.arxiv_2506_19346.grlCode`,
  `Papers.arxiv_2506_19346.rothLempelCode`,
  `Papers.arxiv_2506_19346.rothLempelMat`,
  `Papers.arxiv_2506_19346.rothLempelZeroMat`: the Generalized Roth-Lempel (GRL) polynomial
  evaluation map and linear code, its classical 2-column Roth-Lempel
  specialization, and the `2 × 2` extension matrices `M_δ` and `M_0`.
* `Papers.arxiv_2506_19346.grlGeneratorMatrix`,
  `Papers.arxiv_2506_19346.isGeneratorMatrix_grlGeneratorMatrix`,
  `Papers.arxiv_2506_19346.isParityCheckMatrix_grlGeneratorMatrix`,
  `Papers.arxiv_2506_19346.injective_grlEvalLinearMap`,
  `Papers.arxiv_2506_19346.finrank_grlCode`,
  `Papers.arxiv_2506_19346.finrank_grlCode_euclideanDual`,
  `Papers.arxiv_2506_19346.rothLempelGeneratorMatrix`: explicit generator and dual parity-check
  matrices, exact dimensions of GRL codes and
  their Euclidean duals, and explicit row formulas for Roth-Lempel generator matrices.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Papers.arxiv_2506_19346

/-! ### Singleton defect, AMDS codes, and NMDS codes -/

section SingletonDefectAndNMDS

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A nonzero linear code `C` is AMDS (`TauCeti.IsAMDS`) if and only if its canonical Singleton
defect `TauCeti.singletonDefect C` equals `1`. -/
theorem isAMDS_iff_singletonDefect_eq_one {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) :
    TauCeti.IsAMDS C ↔ TauCeti.singletonDefect C = 1 := by
  rw [TauCeti.isAMDS_iff_of_ne_bot hC, TauCeti.singletonDefect_of_ne_bot hC]
  have hub := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  omega

/-- Parameter characterization of NMDS codes: a linear code `C` of dimension `k` with
`1 ≤ k` and `k + 1 ≤ Fintype.card ι` is NMDS (`TauCeti.IsNMDS`) if and only if `C` has minimum
distance `n - k` and `C.euclideanDual` has minimum distance `k`. -/
theorem isNMDS_iff_hammingMinDist_eq {C : TauCeti.LinearCode F ι} {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ Fintype.card ι) (hdim : Module.finrank F C = k) :
    TauCeti.IsNMDS C ↔
      (C : Set (ι → F)).hammingMinDist = Fintype.card ι - k ∧
        (C.euclideanDual : Set (ι → F)).hammingMinDist = k := by
  have hbot : C ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdim
    omega
  have hdual_dim : Module.finrank F C.euclideanDual = Fintype.card ι - k := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hdual_bot : C.euclideanDual ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdual_dim
    omega
  rw [TauCeti.isNMDS_def, TauCeti.isAMDS_iff_of_ne_bot hbot,
    TauCeti.isAMDS_iff_of_ne_bot hdual_bot, hdim, hdual_dim]
  omega

end SingletonDefectAndNMDS

/-! ### Generalized Roth-Lempel codes and `2 × 2` extension matrices -/

section GRLDefinitions

variable {F ι : Type*} [Field F]

/-- The **Generalized Roth-Lempel (GRL) linear encoding map**
`F[X]_{< k} →ₗ[F] (ι ⊕ Fin l → F)` sending `f` to `v_i f(α_i)` on `Sum.inl i` and
`∑_{r : Fin l} f_{k - l + r} M_{r, j}` on `Sum.inr j`. -/
def grlEvalLinearMap (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) : Polynomial.degreeLT F k →ₗ[F] (ι ⊕ Fin l → F) where
  toFun f :=
    Sum.elim (fun i ↦ (v i : F) * f.1.eval (α i))
      (fun j ↦ ∑ r : Fin l, f.1.coeff (k - l + r) * M r j)
  map_add' f g := by
    ext x
    cases x with
    | inl i => simp [mul_add]
    | inr j => simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    cases x with
    | inl i => simp [mul_left_comm]
    | inr j => simp [Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Explicit linear-map constructor equation for `grlEvalLinearMap`. -/
theorem grlEvalLinearMap_def (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) :
    grlEvalLinearMap α v k l M =
      { toFun := fun f ↦
          Sum.elim (fun i ↦ (v i : F) * f.1.eval (α i))
            (fun j ↦ ∑ r : Fin l, f.1.coeff (k - l + r) * M r j)
        map_add' := fun f g ↦ by
          ext x
          cases x with
          | inl i => simp [mul_add]
          | inr j => simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          ext x
          cases x with
          | inl i => simp [mul_left_comm]
          | inr j => simp [Finset.mul_sum, mul_assoc, mul_left_comm] } :=
  (rfl)

/-- Evaluation of `grlEvalLinearMap` at an evaluation coordinate `Sum.inl i`. -/
@[simp, grind =]
theorem grlEvalLinearMap_apply_inl (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) (f : Polynomial.degreeLT F k) (i : ι) :
    grlEvalLinearMap α v k l M f (Sum.inl i) = (v i : F) * f.1.eval (α i) :=
  (rfl)

/-- Evaluation of `grlEvalLinearMap` at an appended coordinate `Sum.inr j`. -/
@[simp, grind =]
theorem grlEvalLinearMap_apply_inr (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) (f : Polynomial.degreeLT F k) (j : Fin l) :
    grlEvalLinearMap α v k l M f (Sum.inr j) =
      ∑ r : Fin l, f.1.coeff (k - l + r) * M r j :=
  (rfl)

/-- The **Generalized Roth-Lempel (GRL) code** `grlCode α v k l M ≤ ι ⊕ Fin l → F`, defined as the
range of `grlEvalLinearMap α v k l M`. -/
def grlCode (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) : TauCeti.LinearCode F (ι ⊕ Fin l) :=
  LinearMap.range (grlEvalLinearMap α v k l M)

/-- `grlCode α v k l M` is the range of `grlEvalLinearMap α v k l M`. -/
theorem grlCode_def (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) :
    grlCode α v k l M = LinearMap.range (grlEvalLinearMap α v k l M) :=
  (rfl)

/-- Membership characterization for `grlCode α v k l M`. -/
@[simp, grind =]
theorem mem_grlCode {α : ι → F} {v : ι → Fˣ} {k l : ℕ}
    {M : Matrix (Fin l) (Fin l) F} {x : ι ⊕ Fin l → F} :
    x ∈ grlCode α v k l M ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        (∀ i, (v i : F) * f.eval (α i) = x (Sum.inl i)) ∧
        (∀ j, ∑ r : Fin l, f.coeff (k - l + r) * M r j = x (Sum.inr j)) := by
  rw [grlCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rintro ⟨f, hf, h1, h2⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    ext y
    cases y with
    | inl i => exact h1 i
    | inr j => exact h2 j

/-- The **Roth-Lempel code** `rothLempelCode α k M ≤ ι ⊕ Fin 2 → F`, specializing
`grlCode α 1 k 2 M` with trivial column multipliers `v = 1` and `l = 2`. -/
def rothLempelCode (α : ι → F) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F) : TauCeti.LinearCode F (ι ⊕ Fin 2) :=
  grlCode α 1 k 2 M

/-- `rothLempelCode α k M` is `grlCode α 1 k 2 M`. -/
theorem rothLempelCode_def (α : ι → F) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F) :
    rothLempelCode α k M = grlCode α 1 k 2 M :=
  (rfl)

/-- Membership characterization for `rothLempelCode α k M`. -/
@[simp, grind =]
theorem mem_rothLempelCode {α : ι → F} {k : ℕ}
    {M : Matrix (Fin 2) (Fin 2) F} {x : ι ⊕ Fin 2 → F} :
    x ∈ rothLempelCode α k M ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        (∀ i, f.eval (α i) = x (Sum.inl i)) ∧
        (∀ j, ∑ r : Fin 2, f.coeff (k - 2 + r) * M r j = x (Sum.inr j)) := by
  simp [rothLempelCode_def]

end GRLDefinitions

section RothLempelMatrices

/-- The classical `2 × 2` Roth-Lempel extension matrix `M_δ = [[0, 1], [1, δ]]`. -/
def rothLempelMat {F : Type*} [Ring F] (δ : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else δ)

/-- Defining formula for `rothLempelMat`. -/
theorem rothLempelMat_def {F : Type*} [Ring F] (δ : F) :
    rothLempelMat δ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else δ) :=
  (rfl)

/-- `(0, 0)` entry of `rothLempelMat δ`. -/
@[simp, grind =]
theorem rothLempelMat_apply_zero_zero {F : Type*} [Ring F] (δ : F) :
    rothLempelMat δ 0 0 = 0 := by simp [rothLempelMat]

/-- `(0, 1)` entry of `rothLempelMat δ`. -/
@[simp, grind =]
theorem rothLempelMat_apply_zero_one {F : Type*} [Ring F] (δ : F) :
    rothLempelMat δ 0 1 = 1 := by simp [rothLempelMat]

/-- `(1, 0)` entry of `rothLempelMat δ`. -/
@[simp, grind =]
theorem rothLempelMat_apply_one_zero {F : Type*} [Ring F] (δ : F) :
    rothLempelMat δ 1 0 = 1 := by simp [rothLempelMat]

/-- `(1, 1)` entry of `rothLempelMat δ`. -/
@[simp, grind =]
theorem rothLempelMat_apply_one_one {F : Type*} [Ring F] (δ : F) :
    rothLempelMat δ 1 1 = δ := by simp [rothLempelMat]

/-- Determinant of `rothLempelMat δ` equals `-1`. -/
@[simp]
theorem det_rothLempelMat {F : Type*} [CommRing F] (δ : F) :
    (rothLempelMat δ).det = -1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Every `rothLempelMat δ` is invertible (`det` is a unit). -/
theorem isUnit_det_rothLempelMat {F : Type*} [CommRing F] (δ : F) :
    IsUnit (rothLempelMat δ).det := by
  rw [det_rothLempelMat]
  exact isUnit_one.neg

/-- The `2 × 2` anti-diagonal extension matrix `M_0 = [[0, 1], [1, 0]]`. -/
def rothLempelZeroMat (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  rothLempelMat 0

/-- `rothLempelZeroMat F` is `rothLempelMat 0`. -/
theorem rothLempelZeroMat_def (F : Type*) [Ring F] :
    rothLempelZeroMat F = rothLempelMat 0 :=
  (rfl)

end RothLempelMatrices

/-! ### Generator and parity-check matrices, injectivity, and dimensions -/

section GRLMatricesAndParameters

variable {F ι : Type*} [Field F]

/-- The `k × (ι ⊕ Fin l)` generator matrix of `grlCode α v k l M`, having weighted Vandermonde
entries `(v i : F) * α i ^ (r : ℕ)` on the left block `ι` and `M` placed in the bottom `l` rows
`k - l ≤ r < k` on the right block `Fin l`. -/
def grlGeneratorMatrix (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) : Matrix (Fin k) (ι ⊕ Fin l) F :=
  Matrix.of fun r : Fin k ↦
    Sum.elim (fun i ↦ (v i : F) * α i ^ (r : ℕ))
      (fun j ↦
        if h : k - l ≤ (r : ℕ) ∧ (r : ℕ) - (k - l) < l then
          M ⟨(r : ℕ) - (k - l), h.2⟩ j
        else 0)

/-- Entry of `grlGeneratorMatrix` at a left column `Sum.inl i`. -/
@[simp, grind =]
theorem grlGeneratorMatrix_apply_inl (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) (r : Fin k) (i : ι) :
    grlGeneratorMatrix α v k l M r (Sum.inl i) = (v i : F) * α i ^ (r : ℕ) :=
  (rfl)

/-- Entry of `grlGeneratorMatrix` at a right column `Sum.inr j` for rows `r < k - l`. -/
theorem grlGeneratorMatrix_apply_inr_of_lt (α : ι → F) (v : ι → Fˣ) (k l : ℕ)
    (M : Matrix (Fin l) (Fin l) F) {r : Fin k} (hr : (r : ℕ) < k - l) (j : Fin l) :
    grlGeneratorMatrix α v k l M r (Sum.inr j) = 0 := by
  dsimp [grlGeneratorMatrix]
  split_ifs with h
  · omega
  · rfl

/-- Entry of `grlGeneratorMatrix` at a right column `Sum.inr j` for rows `k - l ≤ r` when
`l ≤ k`. -/
theorem grlGeneratorMatrix_apply_inr_of_le (α : ι → F) (v : ι → Fˣ) {k l : ℕ} (hlk : l ≤ k)
    (M : Matrix (Fin l) (Fin l) F) {r : Fin k} (hr : k - l ≤ (r : ℕ)) (j : Fin l) :
    grlGeneratorMatrix α v k l M r (Sum.inr j) = M ⟨(r : ℕ) - (k - l), by omega⟩ j := by
  dsimp [grlGeneratorMatrix]
  split_ifs with h
  · congr 1
  · omega

private lemma sum_grlGeneratorMatrix_inr_eq (α : ι → F) (v : ι → Fˣ) {k l : ℕ} (hlk : l ≤ k)
    (M : Matrix (Fin l) (Fin l) F) (a : Fin k → F) (j : Fin l) :
    (∑ r : Fin k, a r * grlGeneratorMatrix α v k l M r (Sum.inr j)) =
      ∑ s : Fin l, a ⟨k - l + s, by omega⟩ * M s j := by
  let φ : Fin l → Fin k := fun s ↦ ⟨k - l + s, by omega⟩
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    ext
    have hval := congrArg Fin.val h
    dsimp [φ] at hval
    omega
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image φ))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ hφ_inj h)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [φ]
    rw [grlGeneratorMatrix_apply_inr_of_le α v hlk M (by simp)]
    congr 2
    ext
    simp
  · intro r _ hr_not
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hr_not
    have hlt : (r : ℕ) < k - l := by
      by_contra hge
      have hle : k - l ≤ (r : ℕ) := not_lt.mp hge
      apply hr_not ⟨(r : ℕ) - (k - l), by omega⟩
      ext
      dsimp [φ]
      omega
    rw [grlGeneratorMatrix_apply_inr_of_lt α v k l M hlt, mul_zero]

/-- For `l ≤ k`, the row space of `grlGeneratorMatrix α v k l M` equals `grlCode α v k l M`. -/
@[simp]
theorem generatedBy_grlGeneratorMatrix (α : ι → F) (v : ι → Fˣ) {k l : ℕ} (hlk : l ≤ k)
    (M : Matrix (Fin l) (Fin l) F) :
    (grlGeneratorMatrix α v k l M).generatedBy = grlCode α v k l M := by
  ext x
  rw [Matrix.mem_generatedBy_iff, mem_grlCode]
  constructor
  · rintro ⟨a, rfl⟩
    let f := (Polynomial.degreeLTEquiv F k).symm a
    refine ⟨f.1, f.2, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Polynomial.eval_eq_sum_degreeLTEquiv f.2, LinearEquiv.apply_symm_apply,
        Matrix.vecMul_apply, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by simp; ring
    · have hcoeff : ∀ s : Fin l, f.1.coeff (k - l + s) = a ⟨k - l + s, by omega⟩ := by
        intro s
        have hc := LinearEquiv.apply_symm_apply (Polynomial.degreeLTEquiv F k) a
        exact congrFun hc ⟨k - l + s, by omega⟩
      simp_rw [hcoeff]
      rw [Matrix.vecMul_apply, dotProduct]
      exact (sum_grlGeneratorMatrix_inr_eq α v hlk M a j).symm
  · rintro ⟨f, hf, h1, h2⟩
    refine ⟨Polynomial.degreeLTEquiv F k ⟨f, hf⟩, ?_⟩
    ext y
    cases y with
    | inl i =>
      rw [← h1 i, Polynomial.eval_eq_sum_degreeLTEquiv hf, Matrix.vecMul_apply, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by simp; ring
    | inr j =>
      rw [← h2 j, Matrix.vecMul_apply, dotProduct]
      exact sum_grlGeneratorMatrix_inr_eq α v hlk M (Polynomial.degreeLTEquiv F k ⟨f, hf⟩) j

/-- For `l ≤ k`, `grlGeneratorMatrix α v k l M` is a generator matrix for `grlCode α v k l M`. -/
theorem isGeneratorMatrix_grlGeneratorMatrix (α : ι → F) (v : ι → Fˣ) {k l : ℕ} (hlk : l ≤ k)
    (M : Matrix (Fin l) (Fin l) F) :
    (grlCode α v k l M).IsGeneratorMatrix (grlGeneratorMatrix α v k l M) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_grlGeneratorMatrix α v hlk M]

/-- For `l ≤ k`, `grlGeneratorMatrix α v k l M` is a parity-check matrix for the Euclidean dual
`(grlCode α v k l M).euclideanDual`. -/
theorem isParityCheckMatrix_grlGeneratorMatrix [Fintype ι] (α : ι → F) (v : ι → Fˣ)
    {k l : ℕ} (hlk : l ≤ k) (M : Matrix (Fin l) (Fin l) F) :
    TauCeti.LinearCode.IsParityCheckMatrix (grlCode α v k l M).euclideanDual
      (grlGeneratorMatrix α v k l M) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    Submodule.euclideanDual_euclideanDual]
  exact isGeneratorMatrix_grlGeneratorMatrix α v hlk M

/-- When `α` is injective and `k ≤ Fintype.card ι`, `grlEvalLinearMap α v k l M` is injective. -/
theorem injective_grlEvalLinearMap [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) (l : ℕ) (M : Matrix (Fin l) (Fin l) F) :
    Function.Injective (grlEvalLinearMap α v k l M) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply TauCeti.injective_grsEvalLinearMap hα v hk
  rw [map_zero]
  ext i
  rw [TauCeti.grsEvalLinearMap_apply, Pi.zero_apply]
  simpa using congrFun hf (Sum.inl i)

/-- Bundled `F`-linear encoding isomorphism `Polynomial.degreeLT F k ≃ₗ[F] grlCode α v k l M` when
`α` is injective and `k ≤ Fintype.card ι`. -/
def grlEncodingEquiv [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) (l : ℕ) (M : Matrix (Fin l) (Fin l) F) :
    Polynomial.degreeLT F k ≃ₗ[F] grlCode α v k l M :=
  LinearEquiv.ofInjective (grlEvalLinearMap α v k l M)
    (injective_grlEvalLinearMap hα v hk l M)

/-- When `α` is injective and `k ≤ Fintype.card ι`, `grlCode α v k l M` has exact dimension `k`. -/
@[simp]
theorem finrank_grlCode [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) (l : ℕ) (M : Matrix (Fin l) (Fin l) F) :
    Module.finrank F (grlCode α v k l M) = k := by
  rw [← (grlEncodingEquiv hα v hk l M).finrank_eq, (Polynomial.degreeLTEquiv F k).finrank_eq,
    Module.finrank_fin_fun]

/-- When `α` is injective and `k ≤ Fintype.card ι`, the Euclidean dual
`(grlCode α v k l M).euclideanDual` has dimension `Fintype.card ι + l - k`. -/
@[simp]
theorem finrank_grlCode_euclideanDual [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : k ≤ Fintype.card ι) (l : ℕ) (M : Matrix (Fin l) (Fin l) F) :
    Module.finrank F (grlCode α v k l M).euclideanDual = Fintype.card ι + l - k := by
  have h := Submodule.finrank_add_finrank_euclideanDual (grlCode α v k l M)
  rw [finrank_grlCode hα v hk l M, Fintype.card_sum, Fintype.card_fin] at h
  omega

/-- When `α` is injective and `l ≤ k ≤ Fintype.card ι`, the rows of `grlGeneratorMatrix α v k l M`
are linearly independent over `F`. -/
theorem linearIndependent_row_grlGeneratorMatrix [Fintype ι] {α : ι → F}
    (hα : Function.Injective α) (v : ι → Fˣ) {k l : ℕ} (hlk : l ≤ k)
    (hk : k ≤ Fintype.card ι) (M : Matrix (Fin l) (Fin l) F) :
    LinearIndependent F (grlGeneratorMatrix α v k l M).row := by
  have hrk : (grlGeneratorMatrix α v k l M).rank = k := by
    rw [← Matrix.finrank_generatedBy, generatedBy_grlGeneratorMatrix α v hlk M,
      finrank_grlCode hα v hk l M]
  rw [Matrix.rank_eq_finrank_span_row] at hrk
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  exact hrk.symm

/-- For `1 ≤ k ≤ Fintype.card ι` and `α` injective, `grlCode α v k l M` is nonzero. -/
theorem grlCode_ne_bot [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (l : ℕ) (M : Matrix (Fin l) (Fin l) F) :
    grlCode α v k l M ≠ ⊥ := by
  intro h
  have hdim := finrank_grlCode hα v hk l M
  rw [h, finrank_bot] at hdim
  omega

/-- For `1 ≤ l`, `k ≤ Fintype.card ι`, and `α` injective, `grlCode α v k l M` is proper
(`≠ ⊤`). -/
theorem grlCode_ne_top [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k l : ℕ} (hl1 : 1 ≤ l) (hk : k ≤ Fintype.card ι) (M : Matrix (Fin l) (Fin l) F) :
    grlCode α v k l M ≠ ⊤ := by
  intro h
  have hdim := finrank_grlCode hα v hk l M
  rw [h, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin] at hdim
  omega

/-! ### Classical Roth-Lempel generator matrix specialization -/

/-- The `k × (ι ⊕ Fin 2)` generator matrix of `rothLempelCode α k M`, specializing
`grlGeneratorMatrix α 1 k 2 M`. -/
def rothLempelGeneratorMatrix (α : ι → F) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F) : Matrix (Fin k) (ι ⊕ Fin 2) F :=
  grlGeneratorMatrix α 1 k 2 M

/-- `rothLempelGeneratorMatrix α k M` is `grlGeneratorMatrix α 1 k 2 M`. -/
theorem rothLempelGeneratorMatrix_def (α : ι → F) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F) :
    rothLempelGeneratorMatrix α k M = grlGeneratorMatrix α 1 k 2 M :=
  (rfl)

/-- Entry of `rothLempelGeneratorMatrix α k M` at a left column `Sum.inl i`. -/
@[simp, grind =]
theorem rothLempelGeneratorMatrix_apply_inl (α : ι → F) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F) (r : Fin k) (i : ι) :
    rothLempelGeneratorMatrix α k M r (Sum.inl i) = α i ^ (r : ℕ) := by
  simp [rothLempelGeneratorMatrix_def]

/-- For rows `r < k - 2`, the right-block entries of `rothLempelGeneratorMatrix α k M` vanish. -/
theorem rothLempelGeneratorMatrix_apply_inr_of_lt (α : ι → F) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F) {r : Fin k} (hr : (r : ℕ) < k - 2) (j : Fin 2) :
    rothLempelGeneratorMatrix α k M r (Sum.inr j) = 0 :=
  grlGeneratorMatrix_apply_inr_of_lt α 1 k 2 M hr j

/-- Row `r` of `rothLempelGeneratorMatrix α k M` for `r < k - 2`. -/
theorem rothLempelGeneratorMatrix_row_of_lt (α : ι → F) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) F) {r : Fin k} (hr : (r : ℕ) < k - 2) :
    rothLempelGeneratorMatrix α k M r =
      Sum.elim (fun i ↦ α i ^ (r : ℕ)) (fun _ ↦ 0) := by
  ext x
  cases x with
  | inl i => simp
  | inr j => simp [rothLempelGeneratorMatrix_apply_inr_of_lt α k M hr j]

/-- Row `r` of `rothLempelGeneratorMatrix α k M` for `2 ≤ k` and `r = k - 2` carries the first row
of `M` on `Fin 2`. -/
theorem rothLempelGeneratorMatrix_row_sub_two (α : ι → F) {k : ℕ} (hk : 2 ≤ k)
    (M : Matrix (Fin 2) (Fin 2) F) {r : Fin k} (hr : (r : ℕ) = k - 2) :
    rothLempelGeneratorMatrix α k M r =
      Sum.elim (fun i ↦ α i ^ (k - 2)) (fun j ↦ M 0 j) := by
  ext x
  cases x with
  | inl i => simp [hr]
  | inr j =>
    rw [rothLempelGeneratorMatrix_def,
      grlGeneratorMatrix_apply_inr_of_le α 1 hk M (by omega) j, Sum.elim_inr]
    congr 1
    ext
    simp [hr]

/-- Row `r` of `rothLempelGeneratorMatrix α k M` for `2 ≤ k` and `r = k - 1` carries the second row
of `M` on `Fin 2`. -/
theorem rothLempelGeneratorMatrix_row_sub_one (α : ι → F) {k : ℕ} (hk : 2 ≤ k)
    (M : Matrix (Fin 2) (Fin 2) F) {r : Fin k} (hr : (r : ℕ) = k - 1) :
    rothLempelGeneratorMatrix α k M r =
      Sum.elim (fun i ↦ α i ^ (k - 1)) (fun j ↦ M 1 j) := by
  ext x
  cases x with
  | inl i => simp [hr]
  | inr j =>
    rw [rothLempelGeneratorMatrix_def,
      grlGeneratorMatrix_apply_inr_of_le α 1 hk M (by omega) j, Sum.elim_inr]
    congr 1
    ext
    simp [hr]
    omega

/-- For `2 ≤ k`, `rothLempelGeneratorMatrix α k M` is a generator matrix for
`rothLempelCode α k M`. -/
theorem isGeneratorMatrix_rothLempelGeneratorMatrix (α : ι → F) {k : ℕ} (hk : 2 ≤ k)
    (M : Matrix (Fin 2) (Fin 2) F) :
    (rothLempelCode α k M).IsGeneratorMatrix (rothLempelGeneratorMatrix α k M) :=
  isGeneratorMatrix_grlGeneratorMatrix α 1 hk M

/-- For `2 ≤ k`, `rothLempelGeneratorMatrix α k M` is a parity-check matrix for the Euclidean dual
`(rothLempelCode α k M).euclideanDual`. -/
theorem isParityCheckMatrix_rothLempelGeneratorMatrix [Fintype ι] (α : ι → F)
    {k : ℕ} (hk : 2 ≤ k) (M : Matrix (Fin 2) (Fin 2) F) :
    TauCeti.LinearCode.IsParityCheckMatrix (rothLempelCode α k M).euclideanDual
      (rothLempelGeneratorMatrix α k M) :=
  isParityCheckMatrix_grlGeneratorMatrix α 1 hk M

/-- When `α` is injective and `k ≤ Fintype.card ι`, `rothLempelCode α k M` has dimension `k`. -/
@[simp]
theorem finrank_rothLempelCode [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) (M : Matrix (Fin 2) (Fin 2) F) :
    Module.finrank F (rothLempelCode α k M) = k :=
  finrank_grlCode hα 1 hk 2 M

/-- When `α` is injective and `k ≤ Fintype.card ι`, `(rothLempelCode α k M).euclideanDual` has
dimension `Fintype.card ι + 2 - k`. -/
@[simp]
theorem finrank_rothLempelCode_euclideanDual [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) (M : Matrix (Fin 2) (Fin 2) F) :
    Module.finrank F (rothLempelCode α k M).euclideanDual = Fintype.card ι + 2 - k :=
  finrank_grlCode_euclideanDual hα 1 hk 2 M

end GRLMatricesAndParameters

end Papers.arxiv_2506_19346
