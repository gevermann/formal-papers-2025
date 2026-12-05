module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selin Ahipasaoglu, Stefano Cipolla, Jacek
   Gondzio, "A column generation approach to exact experimental design", arXiv:2507.03210,
   https://arxiv.org/abs/2507.03210. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Statistics.OptimalDesign.HarmanPronzato
public import PaperLib.Statistics.OptimalDesign.KieferWolfowitz
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Multiset.Count
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared Definitions for Exact $D$-Optimal Experimental Design

Core definitions, structures, and predicates for exact $D$-optimal experimental design `(ED)`, its
continuous limit `(MP)`, the minimum-volume enclosing ellipsoid dual `(DMP)`, Harman–Pronzato
column generation, and support-restricted local search.
-/

public section
open scoped BigOperators Matrix
namespace Papers.arxiv_2507_03210

/-- The `i`-th column vector `x_i ∈ ℝ^n` of a candidate design matrix `X : Matrix (Fin n) κ ℝ`. -/
@[expose] def col {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (i : κ) : Fin n → ℝ :=
  fun j ↦ X j i
theorem col_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (i : κ) :
    col X i = fun j ↦ X j i := rfl
@[simp, grind =] theorem col_apply {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (i : κ)
    (j : Fin n) : col X i j = X j i := rfl

/-- Candidate design matrix `[x_1 | ⋯ | x_m]` from regression vectors `x : κ → Fin n → ℝ`. -/
@[expose] def designMatrix {n : ℕ} {κ : Type*} (x : κ → Fin n → ℝ) : Matrix (Fin n) κ ℝ :=
  Matrix.of fun j i ↦ x i j
theorem designMatrix_def {n : ℕ} {κ : Type*} (x : κ → Fin n → ℝ) :
    designMatrix x = Matrix.of fun j i ↦ x i j := rfl
@[simp, grind =] theorem designMatrix_apply {n : ℕ} {κ : Type*} (x : κ → Fin n → ℝ) (j : Fin n)
    (i : κ) : designMatrix x j i = x i j := rfl

/-- Normalized Fisher information matrix `X * diag(u) * Xᵀ` associated to `X` and weights `u`. -/
def fisherMatrix {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * Matrix.diagonal u * Xᵀ
theorem fisherMatrix_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) :
    fisherMatrix X u = X * Matrix.diagonal u * Xᵀ := by unfold fisherMatrix; rfl

/-- Statistical Fisher information matrix `(N / σ^2) • fisherMatrix X (counts / N)`. -/
noncomputable def eedFisherInfoMatrix {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (N : ℕ) (σ : ℝ) (counts : κ → ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  ((N : ℝ) / σ ^ 2) • fisherMatrix X (fun i ↦ (counts i : ℝ) / (N : ℝ))
theorem eedFisherInfoMatrix_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (N : ℕ) (σ : ℝ) (counts : κ → ℕ) :
    eedFisherInfoMatrix X N σ counts =
      ((N : ℝ) / σ ^ 2) • fisherMatrix X (fun i ↦ (counts i : ℝ) / (N : ℝ)) := by
  unfold eedFisherInfoMatrix; rfl

/-- Zero-extension of restricted weights `u_bar : S → ℝ` to `κ → ℝ`. -/
@[expose] def zeroExtend {κ : Type*} [DecidableEq κ] (S : Finset κ) (u_bar : S → ℝ) : κ → ℝ :=
  fun i ↦ if hi : i ∈ S then u_bar ⟨i, hi⟩ else 0
theorem zeroExtend_def {κ : Type*} [DecidableEq κ] (S : Finset κ) (u_bar : S → ℝ) :
    zeroExtend S u_bar = fun i ↦ if hi : i ∈ S then u_bar ⟨i, hi⟩ else 0 := rfl

/-- Column-restricted candidate design submatrix indexed by `{M_bar : Finset κ}`. -/
@[expose] def submatrixCols {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) {M_bar : Finset κ} :
    Matrix (Fin n) M_bar ℝ :=
  X.submatrix id Subtype.val
theorem submatrixCols_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (M_bar : Finset κ) :
    submatrixCols (M_bar := M_bar) X = X.submatrix id Subtype.val := rfl
@[simp, grind =] theorem submatrixCols_apply {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (M_bar : Finset κ) (j : Fin n) (i : M_bar) :
    submatrixCols (M_bar := M_bar) X j i = X j i.1 := rfl

/-- Relative zero-extension of weights from `M₁` to `M₂`. -/
@[expose] def zeroExtendSub {κ : Type*} [DecidableEq κ] {M₁ M₂ : Finset κ} (u₁ : M₁ → ℝ) :
    M₂ → ℝ :=
  fun j ↦ if hj : j.1 ∈ M₁ then u₁ ⟨j.1, hj⟩ else 0
theorem zeroExtendSub_def {κ : Type*} [DecidableEq κ] {M₁ M₂ : Finset κ} (u₁ : M₁ → ℝ) :
    (zeroExtendSub u₁ : M₂ → ℝ) = fun j ↦ if hj : j.1 ∈ M₁ then u₁ ⟨j.1, hj⟩ else 0 := rfl
@[simp, grind =] theorem zeroExtendSub_apply {κ : Type*} [DecidableEq κ] {M₁ M₂ : Finset κ}
    (u₁ : M₁ → ℝ) (j : M₂) :
    zeroExtendSub u₁ j = if hj : j.1 ∈ M₁ then u₁ ⟨j.1, hj⟩ else 0 := rfl

/-- Log-determinant primal objective `g_0(u) = ln det (X U Xᵀ)`. -/
noncomputable def primalObj {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) : ℝ := Real.log (fisherMatrix X u).det
theorem primalObj_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) :
    primalObj X u = Real.log (fisherMatrix X u).det := by unfold primalObj; rfl

/-- Extended-real primal objective `-negLogDetEReal (X U Xᵀ)`. -/
noncomputable def primalObjEReal {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) : EReal := -Matrix.negLogDetEReal (fisherMatrix X u)
theorem primalObjEReal_def {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) :
    primalObjEReal X u = -Matrix.negLogDetEReal (fisherMatrix X u) := by
  unfold primalObjEReal; rfl

/-- Exact experimental design feasibility of size `N > 0`. -/
def IsExactFeasible {κ : Type*} [Fintype κ] (N : ℕ) (u : κ → ℝ) : Prop :=
  0 < N ∧ (∑ i : κ, u i = 1) ∧ (∀ i : κ, 0 ≤ u i) ∧
    (∀ i : κ, ∃ z : ℤ, u i * (N : ℝ) = (z : ℝ))
@[simp, grind =] theorem isExactFeasible_iff {κ : Type*} [Fintype κ] (N : ℕ) (u : κ → ℝ) :
    IsExactFeasible N u ↔ 0 < N ∧ (∑ i : κ, u i = 1) ∧ (∀ i : κ, 0 ≤ u i) ∧
      (∀ i : κ, ∃ z : ℤ, u i * (N : ℝ) = (z : ℝ)) := Iff.rfl

/-- Exact $D$-optimality for size-`N` experimental design `(ED)`. -/
def IsExactDOptimal {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (N : ℕ) (u_star : κ → ℝ) : Prop :=
  IsExactFeasible N u_star ∧ (fisherMatrix X u_star).PosDef ∧
    ∀ u : κ → ℝ, IsExactFeasible N u → (fisherMatrix X u).PosDef →
      primalObj X u ≤ primalObj X u_star
@[simp, grind =] theorem isExactDOptimal_iff {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (N : ℕ) (u_star : κ → ℝ) :
    IsExactDOptimal X N u_star ↔ IsExactFeasible N u_star ∧ (fisherMatrix X u_star).PosDef ∧
      ∀ u : κ → ℝ, IsExactFeasible N u → (fisherMatrix X u).PosDef →
        primalObj X u ≤ primalObj X u_star := Iff.rfl

/-- Unit-simplex feasibility for the continuous limit problem `(MP)`. -/
def IsPrimalFeasible {κ : Type*} [Fintype κ] (u : κ → ℝ) : Prop :=
  (∑ i : κ, u i = 1) ∧ ∀ i : κ, 0 ≤ u i
@[simp, grind =] theorem isPrimalFeasible_iff {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    IsPrimalFeasible u ↔ (∑ i : κ, u i = 1) ∧ ∀ i : κ, 0 ≤ u i := Iff.rfl

/-- Primal optimality for the continuous limit problem `(MP)`. -/
def IsPrimalOptimal {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) : Prop :=
  IsPrimalFeasible u_star ∧ (fisherMatrix X u_star).PosDef ∧
    ∀ u : κ → ℝ, IsPrimalFeasible u → (fisherMatrix X u).PosDef → primalObj X u ≤ primalObj X u_star
@[simp, grind =] theorem isPrimalOptimal_iff {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u_star : κ → ℝ) :
    IsPrimalOptimal X u_star ↔ IsPrimalFeasible u_star ∧ (fisherMatrix X u_star).PosDef ∧
      ∀ u : κ → ℝ, IsPrimalFeasible u → (fisherMatrix X u).PosDef →
        primalObj X u ≤ primalObj X u_star := Iff.rfl

/-- MVEE dual objective `f_0(H) = ln det (H⁻¹)`. -/
noncomputable def dualObj {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : ℝ := Real.log (H⁻¹).det
theorem dualObj_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    dualObj H = Real.log (H⁻¹).det := by unfold dualObj; rfl

/-- Feasibility for the MVEE dual problem `(DMP)`. -/
def IsDualFeasible {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  H.PosDef ∧ ∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ)
@[simp, grind =] theorem isDualFeasible_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    IsDualFeasible X H ↔ H.PosDef ∧ ∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ) := Iff.rfl

/-- Optimality for the MVEE dual problem `(DMP)`. -/
def IsDualOptimal {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (H_star : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  IsDualFeasible X H_star ∧
    ∀ H : Matrix (Fin n) (Fin n) ℝ, IsDualFeasible X H → dualObj H_star ≤ dualObj H
@[simp, grind =] theorem isDualOptimal_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (H_star : Matrix (Fin n) (Fin n) ℝ) :
    IsDualOptimal X H_star ↔ IsDualFeasible X H_star ∧
      ∀ H : Matrix (Fin n) (Fin n) ℝ, IsDualFeasible X H → dualObj H_star ≤ dualObj H := Iff.rfl

/-- MVEE Lagrangian `L_0(H, u) = ln det (H⁻¹) + ∑ i, u_i (x_iᵀ H x_i - n)`. -/
noncomputable def lagrangian {n : ℕ} {κ : Type*} [Fintype κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (u : κ → ℝ) : ℝ :=
  dualObj H + ∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ))
theorem lagrangian_def {n : ℕ} {κ : Type*} [Fintype κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (u : κ → ℝ) :
    lagrangian X H u =
      dualObj H + ∑ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) := by
  unfold lagrangian; rfl

/-- Primal-dual KKT optimality system for `(MP)`–`(DMP)`. -/
def IsKKTPair {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  H.PosDef ∧ (∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ)) ∧ (∀ i : κ, 0 ≤ u i) ∧
    (∀ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) = 0) ∧ (-H⁻¹ + fisherMatrix X u = 0)
@[simp, grind =] theorem isKKTPair_iff {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (u : κ → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    IsKKTPair X u H ↔ H.PosDef ∧ (∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (n : ℝ)) ∧
      (∀ i : κ, 0 ≤ u i) ∧ (∀ i : κ, u i * (col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) = 0) ∧
      (-H⁻¹ + fisherMatrix X u = 0) := Iff.rfl

/-- Maximum dual-constraint pricing violation `max_{i ∈ S} {0, x_iᵀ H x_i - n}` on `S`. -/
def pricingViolationOn {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ProbabilityTheory.dPricingViolationOn (col X) S H
theorem pricingViolationOn_eq_dPricingViolationOn {n : ℕ} {κ : Type*}
    (X : Matrix (Fin n) κ ℝ) (S : Finset κ) (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolationOn X S H = ProbabilityTheory.dPricingViolationOn (col X) S H := by
  unfold pricingViolationOn; rfl
theorem pricingViolationOn_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolationOn X S H =
      S.fold max (0 : ℝ) (fun i ↦ col X i ⬝ᵥ (H *ᵥ col X i) - (n : ℝ)) := by
  rw [pricingViolationOn_eq_dPricingViolationOn, ProbabilityTheory.dPricingViolationOn_def,
    Fintype.card_fin]

/-- Maximum dual-constraint pricing violation `z(H)` over the full candidate set `κ`. -/
def pricingViolation {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  pricingViolationOn X Finset.univ H
theorem pricingViolation_def {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolation X H = pricingViolationOn X Finset.univ H := by
  unfold pricingViolation; rfl
theorem pricingViolation_eq_dPricingViolation {n : ℕ} {κ : Type*} [Fintype κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    pricingViolation X H = ProbabilityTheory.dPricingViolation (col X) H := by
  rw [pricingViolation_def, pricingViolationOn_eq_dPricingViolationOn,
    ProbabilityTheory.dPricingViolation_def]

/-- Harman–Pronzato threshold constant `h_n(ε) = n * (1 + ε / 2 - √(ε * (4 + ε - 4 / n)) / 2)`. -/
noncomputable abbrev harmanPronzatoConst (n : ℕ) (ε : ℝ) : ℝ :=
  ProbabilityTheory.harmanPronzatoConst n ε

/-- Harman–Pronzato support-elimination predicate `vᵀ H v < h_n(z(H))`. -/
def MeetsHPCondition {n : ℕ} {κ : Type*} [Fintype κ] (X : Matrix (Fin n) κ ℝ)
    (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  v ⬝ᵥ (H *ᵥ v) < harmanPronzatoConst n (pricingViolation X H)
@[simp, grind =] theorem meetsHPCondition_iff {n : ℕ} {κ : Type*} [Fintype κ]
    (X : Matrix (Fin n) κ ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    MeetsHPCondition X H v ↔ v ⬝ᵥ (H *ᵥ v) < harmanPronzatoConst n (pricingViolation X H) :=
  Iff.rfl

/-- Inner Harman–Pronzato elimination region `{v | vᵀ H v < h_n(ε)}`. -/
def hpInnerRegion {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {v | v ⬝ᵥ (H *ᵥ v) < harmanPronzatoConst n ε}
theorem hpInnerRegion_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    hpInnerRegion H ε = {v | v ⬝ᵥ (H *ᵥ v) < harmanPronzatoConst n ε} := by
  unfold hpInnerRegion; rfl

/-- Annular retention region `{v | h_n(ε) ≤ vᵀ H v ≤ n}`. -/
def hpAnnularRegion {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {v | harmanPronzatoConst n ε ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ (H *ᵥ v) ≤ (n : ℝ)}
theorem hpAnnularRegion_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) :
    hpAnnularRegion H ε =
      {v | harmanPronzatoConst n ε ≤ v ⬝ᵥ (H *ᵥ v) ∧ v ⬝ᵥ (H *ᵥ v) ≤ (n : ℝ)} := by
  unfold hpAnnularRegion; rfl

/-- Exterior dual-violating region `{v | n < vᵀ H v}`. -/
def hpExteriorRegion {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {v | (n : ℝ) < v ⬝ᵥ (H *ᵥ v)}
theorem hpExteriorRegion_def {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :
    hpExteriorRegion H = {v | (n : ℝ) < v ⬝ᵥ (H *ᵥ v)} := by
  unfold hpExteriorRegion; rfl

/-- Positive support `{i ∈ univ | 0 < u i}` of a weight vector `u : κ → ℝ`. -/
noncomputable def primalSupport {κ : Type*} [Fintype κ] (u : κ → ℝ) : Finset κ := by
  classical exact Finset.univ.filter (fun i ↦ 0 < u i)
@[simp, grind =] theorem mem_primalSupport_iff {κ : Type*} [Fintype κ] {u : κ → ℝ} {i : κ} :
    i ∈ primalSupport u ↔ 0 < u i := by classical simp [primalSupport]

/-- Positive support of restricted weights `u_bar : M_bar → ℝ` inside `M_bar`. -/
noncomputable def restrictedPosSupport {κ : Type*} [DecidableEq κ] (M_bar : Finset κ)
    (u_bar : M_bar → ℝ) : Finset κ := by
  classical exact M_bar.filter (fun i ↦ ∃ hi : i ∈ M_bar, 0 < u_bar ⟨i, hi⟩)
@[simp, grind =] theorem mem_restrictedPosSupport_iff {κ : Type*} [DecidableEq κ]
    {M_bar : Finset κ} {u_bar : M_bar → ℝ} {i : κ} :
    i ∈ restrictedPosSupport M_bar u_bar ↔ ∃ hi : i ∈ M_bar, 0 < u_bar ⟨i, hi⟩ := by
  classical simp [restrictedPosSupport]

/-- State and invariants of Harman–Pronzato column generation. -/
structure HPColumnGenState {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) where
  /-- Currently retained candidate pool `M_P`. -/
  pool : Finset κ
  /-- Current active restricted working set `M_bar ⊆ M_P`. -/
  active : Finset κ
  active_subset_pool : active ⊆ pool
  active_rank : (submatrixCols (M_bar := active) X).rank = n
  optimal_support_subset_pool : ∀ u_star : κ → ℝ, IsPrimalOptimal X u_star →
    ∀ i : κ, 0 < u_star i → i ∈ pool

/-- `δ`-approximate primal-dual feasibility `(1 + δ)`-ellipsoid enclosure. -/
def IsDeltaPrimalFeasible {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (δ : ℝ) (u : κ → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPrimalFeasible u ∧ H.PosDef ∧ fisherMatrix X u = H⁻¹ ∧
    ∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (1 + δ) * (n : ℝ)
@[simp, grind =] theorem isDeltaPrimalFeasible_iff {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix (Fin n) κ ℝ) (δ : ℝ) (u : κ → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) :
    IsDeltaPrimalFeasible X δ u H ↔ IsPrimalFeasible u ∧ H.PosDef ∧ fisherMatrix X u = H⁻¹ ∧
      ∀ i : κ, col X i ⬝ᵥ (H *ᵥ col X i) ≤ (1 + δ) * (n : ℝ) := Iff.rfl

/-- Unnormalized Gram matrix `∑_{i ∈ I} x_i x_iᵀ` of a multi-subset `I : Multiset κ`. -/
def gramMultiset {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (I : Multiset κ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (I.map fun i ↦ ProbabilityTheory.elemInfoMatrix (col X i)).sum
theorem gramMultiset_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (I : Multiset κ) :
    gramMultiset X I = (I.map fun i ↦ ProbabilityTheory.elemInfoMatrix (col X i)).sum := by
  unfold gramMultiset; rfl

/-- Normalized count weights `u_i = count_I(i) / N` associated to `I : Multiset κ`. -/
noncomputable def multisetWeights {κ : Type*} [DecidableEq κ] (N : ℕ)
    (I : Multiset κ) : κ → ℝ :=
  fun i ↦ (I.count i : ℝ) / (N : ℝ)
theorem multisetWeights_def {κ : Type*} [DecidableEq κ] (N : ℕ) (I : Multiset κ) :
    multisetWeights N I = fun i ↦ (I.count i : ℝ) / (N : ℝ) := by
  unfold multisetWeights; rfl
@[simp, grind =] theorem multisetWeights_apply {κ : Type*} [DecidableEq κ] (N : ℕ)
    (I : Multiset κ) (i : κ) : multisetWeights N I i = (I.count i : ℝ) / (N : ℝ) := by
  unfold multisetWeights; rfl

/-- Valid input condition for single-exchange local search on `S` of budget `N`. -/
def IsLocalSearchValidInput {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (N : ℕ) (I : Multiset κ) : Prop :=
  I.card = N ∧ (∀ i ∈ I, i ∈ S) ∧ (gramMultiset X I).det ≠ 0
@[simp, grind =] theorem isLocalSearchValidInput_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (S : Finset κ) (N : ℕ) (I : Multiset κ) :
    IsLocalSearchValidInput X S N I ↔
      I.card = N ∧ (∀ i ∈ I, i ∈ S) ∧ (gramMultiset X I).det ≠ 0 := Iff.rfl

/-- Single-exchange local-search stationarity on `S`. -/
def IsLocalSearchStationary {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ) (S : Finset κ)
    (I : Multiset κ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ S,
    (gramMultiset X I - ProbabilityTheory.elemInfoMatrix (col X i) +
      ProbabilityTheory.elemInfoMatrix (col X j)).det ≤ (gramMultiset X I).det
@[simp, grind =] theorem isLocalSearchStationary_iff {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (S : Finset κ) (I : Multiset κ) :
    IsLocalSearchStationary X S I ↔ ∀ i ∈ I, ∀ j ∈ S,
      (gramMultiset X I - ProbabilityTheory.elemInfoMatrix (col X i) +
        ProbabilityTheory.elemInfoMatrix (col X j)).det ≤ (gramMultiset X I).det := Iff.rfl

/-- Diagonal leverage score `τ_i = x_iᵀ G⁻¹ x_i`. -/
noncomputable def leverageDiag {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (i : κ) : ℝ := col X i ⬝ᵥ (G⁻¹ *ᵥ col X i)
theorem leverageDiag_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (i : κ) :
    leverageDiag X G i = col X i ⬝ᵥ (G⁻¹ *ᵥ col X i) := by
  unfold leverageDiag; rfl

/-- Cross leverage score `τ_{ij} = x_iᵀ G⁻¹ x_j`. -/
noncomputable def leverageCross {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (i j : κ) : ℝ := col X i ⬝ᵥ (G⁻¹ *ᵥ col X j)
theorem leverageCross_def {n : ℕ} {κ : Type*} (X : Matrix (Fin n) κ ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (i j : κ) :
    leverageCross X G i j = col X i ⬝ᵥ (G⁻¹ *ᵥ col X j) := by
  unfold leverageCross; rfl

/-- Worst-case logarithmic approximation loss `n * ln(N / (N - n + 1))` of local search. -/
noncomputable def localSearchLoss (n N : ℕ) : ℝ :=
  (n : ℝ) * Real.log ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1))
theorem localSearchLoss_def (n N : ℕ) :
    localSearchLoss n N = (n : ℝ) * Real.log ((N : ℝ) / ((N : ℝ) - (n : ℝ) + 1)) := by
  unfold localSearchLoss; rfl

end Papers.arxiv_2507_03210
