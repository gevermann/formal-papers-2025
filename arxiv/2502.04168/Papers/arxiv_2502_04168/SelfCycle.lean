module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumChannel.Channel
public import PaperLib.InformationTheory.QuantumChannel.Instrument
public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import Mathlib.LinearAlgebra.UnitaryGroup

public import Papers.arxiv_2502_04168.Teleportation
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
/-!
# Self-Cycle Composition and Teleportation-Implementation Invariance

Formalizes Section 4.3 and Appendix A Lemma 25 of `arXiv:2502.04168v1` under standard
Lean axioms, including open-wire partial self-cycles and CP nonnegativity. Source discrepancies:
none.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_04168
open scoped CStarAlgebra ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
open CStarMatrix (ofMatrix stdBasis pureState partialTraceLeftCP IsDensityMatrix reindexₐ trace
  star_apply one_apply_eq ofMatrix_apply ofMatrix_symm_apply pureState_apply stdBasis_apply
  partialTraceLeftCP_apply isDensityMatrix_iff isDensityMatrix_pureState pureState_nonneg
  trace_pureState trace_add trace_smul trace_mul_nonneg trace_partialTraceLeftCP
  matrix_eq_sum_stdBasis linearMap_eq_of_forall_isDensityMatrix_apply_eq
  nonneg_iff_forall_sum_nonneg nonneg_iff_posSemidef)
open Finset (sum_congr sum_eq_zero sum_comm mul_sum sum_mul prod_congr prod_eq_one prod_eq_zero
  prod_pos prod_le_one₀ prod_mul_distrib sum_sub_distrib sum_add_distrib sum_nonneg mem_univ)
private lemma sum_congr₂ {α₁ α₂ M : Type*} [Fintype α₁] [Fintype α₂] [AddCommMonoid M] {f g : α₁ →
    α₂ → M} (h : ∀ a₁ a₂, f a₁ a₂ = g a₁ a₂) : (∑ a₁, ∑ a₂, f a₁ a₂) = ∑ a₁, ∑ a₂, g a₁ a₂ :=
    sum_congr rfl fun a₁ _ ↦ sum_congr rfl fun a₂ _ ↦ h a₁ a₂
private lemma sum_congr₃ {α₁ α₂ α₃ M : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃] [AddCommMonoid
    M] {f g : α₁ → α₂ → α₃ → M} (h : ∀ a₁ a₂ a₃, f a₁ a₂ a₃ = g a₁ a₂ a₃) : (∑ a₁, ∑ a₂, ∑ a₃, f a₁
    a₂ a₃) = ∑ a₁, ∑ a₂, ∑ a₃, g a₁ a₂ a₃ := sum_congr rfl fun a₁ _ ↦ sum_congr₂ (h a₁)
private lemma sum_congr₄ {α₁ α₂ α₃ α₄ M : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
    [AddCommMonoid M] {f g : α₁ → α₂ → α₃ → α₄ → M} (h : ∀ a₁ a₂ a₃ a₄, f a₁ a₂ a₃ a₄ = g a₁ a₂ a₃
    a₄) : (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄) = ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, g a₁ a₂ a₃ a₄ :=
    sum_congr rfl fun a₁ _ ↦ sum_congr₃ (h a₁)
private lemma smul_ofReal_nonneg {n : Type*} [Fintype n] {c : ℝ} (hc : 0 ≤ c) {X : CStarMatrix n n
    ℂ} (hX : 0 ≤ X) : 0 ≤ (c : ℂ) • X := _root_.map_nonneg (CompletelyPositiveMap.smulNonneg c hc
    (CompletelyPositiveMap.id _)) hX
private lemma ofReal_nonneg_iff {r : ℝ} : (0 : ℂ) ≤ (r : ℂ) ↔ 0 ≤ r := by
  rw [Complex.nonneg_iff]; simp
private lemma sum_univ_eq_single {α β : Type*} [Fintype α] [AddCommMonoid β] (a : α) (f : α → β) (h
    : ∀ x : α, x ≠ a → f x = 0) : ∑ x : α, f x = f a := Finset.sum_eq_single a (fun x _ hx ↦ h x hx)
    fun ha ↦ absurd (mem_univ a) ha
private lemma sum_mul_sum_eq_double {α β : Type*} [Fintype α] [Fintype β] (c : ℂ) (f : α → ℂ) (g : β
    → ℂ) : (∑ a : α, ∑ b : β, c * f a * g b) = c * (∑ a : α, f a) * ∑ b : β, g b := by
  simp_rw [← mul_sum, ← sum_mul, mul_sum]
private lemma sum12_comm {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ] [AddCommMonoid R] (f
    : α → β → γ → R) : (∑ a, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
private lemma sum2_comm {α₁ α₂ β₁ β₂ R : Type*} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [AddCommMonoid R] (f : α₁ → α₂ → β₁ → β₂ → R) : (∑ a₁, ∑ a₂, ∑ b₁, ∑ b₂, f a₁ a₂ b₁ b₂) = ∑ b₁,
    ∑ b₂, ∑ a₁, ∑ a₂, f a₁ a₂ b₁ b₂ := by
  rw [← sum12_comm fun b₁ a₁ a₂ ↦ ∑ b₂, f a₁ a₂ b₁ b₂]
  exact sum_congr rfl fun b₁ _ ↦ (sum12_comm fun b₂ a₁ a₂ ↦ f a₁ a₂ b₁ b₂).symm
private lemma sum42_comm {α₁ α₂ α₃ α₄ β₁ β₂ R : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] [Fintype β₁] [Fintype β₂] [AddCommMonoid R] (f : α₁ → α₂ → α₃ → α₄ → β₁ → β₂ → R) :
    (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, f a₁ a₂ a₃ a₄ b₁ b₂) = ∑ b₁, ∑ b₂, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄,
    f a₁ a₂ a₃ a₄ b₁ b₂ := by
  simp_rw [sum2_comm fun a₃ a₄ b₁ b₂ ↦ f _ _ a₃ a₄ b₁ b₂]
  exact sum2_comm fun a₁ a₂ b₁ b₂ ↦ ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄ b₁ b₂
private lemma sum44_comm {α₁ α₂ α₃ α₄ β₁ β₂ β₃ β₄ R : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] [Fintype β₁] [Fintype β₂] [Fintype β₃] [Fintype β₄] [AddCommMonoid R] (f : α₁ → α₂
    → α₃ → α₄ → β₁ → β₂ → β₃ → β₄ → R) : (∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, f a₁ a₂ a₃
    a₄ b₁ b₂ b₃ b₄) = ∑ b₁, ∑ b₂, ∑ b₃, ∑ b₄, ∑ a₁, ∑ a₂, ∑ a₃, ∑ a₄, f a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    := by
  rw [sum42_comm fun a₁ a₂ a₃ a₄ b₁ b₂ ↦ ∑ b₃, ∑ b₄, f a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄]
  exact sum_congr rfl fun b₁ _ ↦ sum_congr rfl fun b₂ _ ↦ sum42_comm fun a₁ a₂ a₃ a₄ b₃ b₄ ↦ f a₁ a₂
      a₃ a₄ b₁ b₂ b₃ b₄
section SelfCycleAndLemma25
/-- The *self-cycle composition* of a linear map `M`. -/
def selfCycle {dA : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA dA ℂ →ₗ[ℂ] CStarMatrix
    dA dA ℂ) : ℂ := ∑ k : dA, ∑ l : dA, M (stdBasis k l) k l
/-- Self-cycle composition relative to an explicit system identification `eAC : dA ≃ dC`. -/
def selfCycleEquiv {dA dC : Type*} [Fintype dA] [DecidableEq dC] (eAC : dA ≃ dC) (M :
    CStarMatrix dC dC ℂ →ₗ[ℂ] CStarMatrix dA dA ℂ) : ℂ := ∑ k : dA, ∑ l : dA, M (stdBasis (eAC k)
    (eAC l)) k l
@[simp] theorem selfCycleEquiv_refl {dA : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA
    dA ℂ →ₗ[ℂ] CStarMatrix dA dA ℂ) : selfCycleEquiv (Equiv.refl dA) M = selfCycle M := rfl
/-- Outer-product matrix $|u\rangle\langle v|$ with `(i, j)`-entry `u i * star (v j)`. -/
def outerProd {n : Type*} (u v : n → ℂ) : CStarMatrix n n ℂ := ofMatrix (Matrix.of fun i j ↦ u i *
    star (v j))
@[simp] theorem outerProd_apply {n : Type*} (u v : n → ℂ) (i j : n) : outerProd u v i j = u i * star
    (v j) := rfl
/-- Orthonormal-basis invariance of `selfCycle` (`gencyclic.tex:893`). -/
theorem selfCycle_basis_eq {dA : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA dA ℂ →ₗ[ℂ]
    CStarMatrix dA dA ℂ) {u : dA → dA → ℂ} (hu : IsOrthonormalBasis u) : (∑ k : dA, ∑ l : dA, ∑ i :
    dA, ∑ j : dA, star (u k i) * M (outerProd (u k) (u l)) i j * u l j) = selfCycle M := by
  have hexpand (k l : dA) : M (outerProd (u k) (u l)) = ∑ a : dA, ∑ b : dA, (u k a * star (u l b)) •
      M (stdBasis a b) := by
    conv_lhs => rw [matrix_eq_sum_stdBasis (outerProd (u k) (u l))]
    simp [map_sum, map_smul, outerProd_apply]
  simp_rw [hexpand, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum42_comm, selfCycle]; refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [sum2_comm]
  have hcoll (i j : dA) : (∑ k, ∑ l, star (u k i) * (u k a * star (u l b) * M (stdBasis a b) i j) *
      u l j) = M (stdBasis a b) i j * (∑ k, u k a * star (u k i)) * (∑ l, u l j * star (u l b))
      := by
    rw [← sum_mul_sum_eq_double (M (stdBasis a b) i j) (fun k ↦ u k a * star (u k i)) (fun l ↦ u l j
        * star (u l b))]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hcoll, hu.2]
  rw [sum_univ_eq_single a _ fun _ hi ↦ sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi],
      sum_univ_eq_single b _ fun _ hj ↦ by simp [hj]]; simp
/-- Tensor product of two linear maps on finite-dimensional matrix C⋆-algebras. -/
def tensorLinearMap {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq
    n₂] (M₁ : CStarMatrix n₁ n₁ ℂ →ₗ[ℂ] CStarMatrix k₁ k₁ ℂ) (M₂ : CStarMatrix n₂ n₂ ℂ →ₗ[ℂ]
    CStarMatrix k₂ k₂ ℂ) : CStarMatrix (n₁ × n₂) (n₁ × n₂) ℂ →ₗ[ℂ] CStarMatrix (k₁ × k₂) (k₁ × k₂) ℂ
    where
  toFun X := ofMatrix (Matrix.of fun a b ↦ ∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂, X (i₁, i₂) (j₁, j₂) * M₁
      (stdBasis i₁ j₁) a.1 b.1 * M₂ (stdBasis i₂ j₂) a.2 b.2)
  map_add' _ _ := by
    ext; simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply, add_mul,
        sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, mul_assoc, mul_sum]
@[simp] theorem tensorLinearMap_stdBasis {n₁ k₁ n₂ k₂ : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype n₂] [DecidableEq n₂] (M₁ : CStarMatrix n₁ n₁ ℂ →ₗ[ℂ] CStarMatrix k₁ k₁ ℂ) (M₂ :
    CStarMatrix n₂ n₂ ℂ →ₗ[ℂ] CStarMatrix k₂ k₂ ℂ) (i₁ j₁ : n₁) (i₂ j₂ : n₂) (a b : k₁ × k₂) :
    tensorLinearMap M₁ M₂ (stdBasis (i₁, i₂) (j₁, j₂)) a b = M₁ (stdBasis i₁ j₁) a.1 b.1 * M₂
    (stdBasis i₂ j₂) a.2 b.2 := by
  change (∑ x₁, ∑ y₁, ∑ x₂, ∑ y₂, stdBasis (i₁, i₂) (j₁, j₂) (x₁, x₂) (y₁, y₂) * M₁ (stdBasis x₁ y₁)
      a.1 b.1 * M₂ (stdBasis x₂ y₂) a.2 b.2) = _
  rw [sum_univ_eq_single i₁ _ fun _ hx₁ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero
      fun _ _ ↦ by simp [Ne.symm hx₁], sum_univ_eq_single j₁ _ fun _ hy₁ ↦ sum_eq_zero fun _ _ ↦
      sum_eq_zero fun _ _ ↦ by simp [Ne.symm hy₁], sum_univ_eq_single i₂ _ fun _ hx₂ ↦ sum_eq_zero
      fun _ _ ↦ by simp [Ne.symm hx₂], sum_univ_eq_single j₂ _ fun _ hy₂ ↦ by simp [Ne.symm hy₂]];
      simp
/-- Multiplicativity of `selfCycle` under tensor products. -/
theorem selfCycle_kronecker {dA₁ dA₂ : Type*} [Fintype dA₁] [DecidableEq dA₁] [Fintype dA₂]
    [DecidableEq dA₂] (M₁ : CStarMatrix dA₁ dA₁ ℂ →ₗ[ℂ] CStarMatrix dA₁ dA₁ ℂ) (M₂ : CStarMatrix dA₂
    dA₂ ℂ →ₗ[ℂ] CStarMatrix dA₂ dA₂ ℂ) : selfCycle (tensorLinearMap M₁ M₂) = selfCycle M₁ *
    selfCycle M₂ := by
  simp only [selfCycle, Fintype.sum_prod_type, tensorLinearMap_stdBasis]
  calc _ = ∑ k₁ : dA₁, ∑ l₁ : dA₁, ∑ k₂ : dA₂, ∑ l₂ : dA₂, M₁ (stdBasis k₁ l₁) k₁ l₁ * M₂ (stdBasis
      k₂ l₂) k₂ l₂ := by
        refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
    _ = _ := by simp_rw [← mul_sum, ← sum_mul]
/-- Sequential-composition link identity (`gencyclic.tex:1418` footnote). -/
theorem selfCycle_swap_tensor {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] (M₁ : CStarMatrix dA dA ℂ →ₗ[ℂ] CStarMatrix dB dB ℂ) (M₂ : CStarMatrix dB dB ℂ
    →ₗ[ℂ] CStarMatrix dA dA ℂ) : selfCycle ((reindexₐ ℂ ℂ (Equiv.prodComm dB
    dA)).toAlgEquiv.toLinearMap.comp (tensorLinearMap M₁ M₂)) = selfCycle (M₂.comp M₁) := by
  simp only [selfCycle, LinearMap.comp_apply]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
  have hentry (a₁ a₂ : dA) (b₁ b₂ : dB) : ((reindexₐ ℂ ℂ (Equiv.prodComm dB
      dA)).toAlgEquiv.toLinearMap (tensorLinearMap M₁ M₂ (stdBasis (a₁, b₁) (a₂, b₂)))) (a₁, b₁)
      (a₂, b₂) = M₁ (stdBasis a₁ a₂) b₁ b₂ * M₂ (stdBasis b₁ b₂) a₁ a₂ := by
    change tensorLinearMap M₁ M₂ (stdBasis (a₁, b₁) (a₂, b₂)) (b₁, a₁) (b₂, a₂) = _
    exact tensorLinearMap_stdBasis M₁ M₂ a₁ a₂ b₁ b₂ (b₁, a₁) (b₂, a₂)
  simp_rw [hentry]
  have hcomp (a₁ a₂ : dA) : M₂ (M₁ (stdBasis a₁ a₂)) a₁ a₂ = ∑ b₁ : dB, ∑ b₂ : dB, M₁ (stdBasis a₁
      a₂) b₁ b₂ * M₂ (stdBasis b₁ b₂) a₁ a₂ := by
    conv_lhs => rw [matrix_eq_sum_stdBasis (M₁ (stdBasis a₁ a₂))]
    simp [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply]
  simp_rw [hcomp]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
/-- Applying `M` to the $C$-subsystem of $\varphi_{BC}$, yielding an operator on `dA × dB`. -/
def applyOnC {dA dB : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA dA ℂ →ₗ[ℂ]
    CStarMatrix dA dA ℂ) (φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ) : CStarMatrix (dA × dB) (dA ×
    dB) ℂ := ofMatrix (Matrix.of fun ab ab' ↦ ∑ c : dA, ∑ c' : dA, φ_BC (ab.2, c) (ab'.2, c') * M
    (stdBasis c c') ab.1 ab'.1)
@[simp] theorem applyOnC_apply {dA dB : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA dA
    ℂ →ₗ[ℂ] CStarMatrix dA dA ℂ) (φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ) (ab ab' : dA × dB) :
    applyOnC M φ_BC ab ab' = ∑ c : dA, ∑ c' : dA, φ_BC (ab.2, c) (ab'.2, c') * M (stdBasis c c')
    ab.1 ab'.1 := rfl
/-- **Lemma 25**: $\mathrm{Tr}_{AB}[E_{AB}
\mathcal{M}_{A|C}(\varphi_{BC})] = p_{\mathrm{tp}} \mathrm{selfcycle}(\mathcal{M})$. -/
theorem PostSelectedTeleportation.trace_povmElem_mul_applyOnC {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] (P : PostSelectedTeleportation dA
    dB) (M : CStarMatrix dA dA ℂ →ₗ[ℂ] CStarMatrix dA dA ℂ) : trace (P.povmElem * applyOnC M
    P.state) = (P.prob : ℂ) * selfCycle M := by
  change (∑ ab : dA × dB, ∑ ab' : dA × dB, P.povmElem ab ab' * applyOnC M P.state ab' ab) = _
  simp only [applyOnC_apply, Fintype.sum_prod_type, mul_sum, ← mul_assoc]
  rw [sum42_comm, selfCycle]; simp_rw [mul_sum]
  exact sum_congr₂ fun c c' ↦ P.sum_povmElem_state_mul c c' fun a a' ↦ M (stdBasis c c') a' a
/-- Partial self-cycle over `dA` of an open-wire linear map. -/
def partialSelfCycle {dA dD₁ dD₂ : Type*} [Fintype dA] [DecidableEq dA] [Fintype dD₁] [DecidableEq
    dD₁] (M : CStarMatrix (dA × dD₁) (dA × dD₁) ℂ →ₗ[ℂ] CStarMatrix (dA × dD₂) (dA × dD₂) ℂ) :
    CStarMatrix dD₁ dD₁ ℂ →ₗ[ℂ] CStarMatrix dD₂ dD₂ ℂ where
  toFun X := ofMatrix (Matrix.of fun d₂ d₂' ↦ ∑ k : dA, ∑ l : dA, ∑ d₁ : dD₁, ∑ d₁' : dD₁, X d₁ d₁'
      * M (stdBasis (k, d₁) (l, d₁')) (k, d₂) (l, d₂'))
  map_add' _ _ := by
    ext; simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.add_apply, add_mul,
        sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply, smul_eq_mul,
        RingHom.id_apply, mul_assoc, mul_sum]
@[simp] theorem partialSelfCycle_apply {dA dD₁ dD₂ : Type*} [Fintype dA] [DecidableEq dA] [Fintype
    dD₁] [DecidableEq dD₁] (M : CStarMatrix (dA × dD₁) (dA × dD₁) ℂ →ₗ[ℂ] CStarMatrix (dA × dD₂) (dA
    × dD₂) ℂ) (X : CStarMatrix dD₁ dD₁ ℂ) (d₂ d₂' : dD₂) : partialSelfCycle M X d₂ d₂' = ∑ k : dA, ∑
    l : dA, ∑ d₁ : dD₁, ∑ d₁' : dD₁, X d₁ d₁' * M (stdBasis (k, d₁) (l, d₁')) (k, d₂) (l, d₂') :=
    rfl
/-- Open-wire teleportation contraction of `(A, C)` using `(E_AB, φ_BC)`. -/
def teleportContractOpen {dA dB dD₁ dD₂ : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [Fintype
    dD₁] [DecidableEq dD₁] (E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ) (φ_BC : CStarMatrix (dB × dA)
    (dB × dA) ℂ) (M : CStarMatrix (dA × dD₁) (dA × dD₁) ℂ →ₗ[ℂ] CStarMatrix (dA × dD₂) (dA × dD₂) ℂ)
    (X : CStarMatrix dD₁ dD₁ ℂ) : CStarMatrix dD₂ dD₂ ℂ := ofMatrix (Matrix.of fun d₂ d₂' ↦ ∑ a :
    dA, ∑ b : dB, ∑ a' : dA, ∑ b' : dB, ∑ c : dA, ∑ c' : dA, ∑ d₁ : dD₁, ∑ d₁' : dD₁, E_AB (a, b)
    (a', b') * φ_BC (b', c) (b, c') * X d₁ d₁' * M (stdBasis (c, d₁) (c', d₁')) (a', d₂) (a, d₂'))
/-- Open-wire generalization of **Lemma 25** (`gencyclic.tex:3280-3285`). -/
theorem PostSelectedTeleportation.teleportContractOpen_eq {dA dB dD₁ dD₂ : Type*} [Fintype dA]
    [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] [Fintype dD₁] [DecidableEq dD₁] (P
    : PostSelectedTeleportation dA dB) (M : CStarMatrix (dA × dD₁) (dA × dD₁) ℂ →ₗ[ℂ] CStarMatrix
    (dA × dD₂) (dA × dD₂) ℂ) (X : CStarMatrix dD₁ dD₁ ℂ) : teleportContractOpen P.povmElem P.state M
    X = (P.prob : ℂ) • partialSelfCycle M X := by
  ext d₂ d₂'
  change (∑ a, ∑ b, ∑ a', ∑ b', ∑ c, ∑ c', ∑ d₁, ∑ d₁', P.povmElem (a, b) (a', b') * P.state (b', c)
      (b, c') * X d₁ d₁' * M (stdBasis (c, d₁) (c', d₁')) (a', d₂) (a, d₂')) = _
  rw [sum44_comm, CStarMatrix.smul_apply, partialSelfCycle_apply, smul_eq_mul]; simp only [mul_sum]
  refine sum_congr₄ fun c c' d₁ d₁' ↦ ?_
  simpa only [mul_assoc] using P.sum_povmElem_state_mul c c' fun a a' ↦ X d₁ d₁' * M (stdBasis (c,
      d₁) (c', d₁')) (a', d₂) (a, d₂')
/-- Positivity of `selfCycle` for completely positive maps: if `M` is completely positive, then `0 ≤
selfCycle M.toLinearMap` in `ComplexOrder`. -/
theorem selfCycle_nonneg_of_cp {dA : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA dA ℂ
    →CP CStarMatrix dA dA ℂ) : 0 ≤ selfCycle M.toLinearMap := by
  by_cases hne : Nonempty dA
  · let B := bellTeleportation dA
    have happly : applyOnC M.toLinearMap (bellState dA) = reindexₐ ℂ ℂ (Equiv.prodComm dA dA)
        (((CompletelyPositiveMap.id (CStarMatrix dA dA ℂ)).kronecker M) (bellState dA)) := by
      ext ⟨a, b⟩ ⟨a', b'⟩; rw [applyOnC_apply]
      change (∑ c, ∑ c', bellState dA (b, c) (b', c') * M (stdBasis c c') a a') =
          CompletelyPositiveMap.kroneckerLinearMap (CompletelyPositiveMap.id (CStarMatrix dA dA ℂ))
          M (bellState dA) (b, a) (b', a')
      rw [CompletelyPositiveMap.kroneckerLinearMap_apply]; symm
      rw [sum_univ_eq_single b _ fun _ hi₁ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero
          fun _ _ ↦ by simp [stdBasis_apply, hi₁], sum_univ_eq_single b' _ fun _ hj₁ ↦ sum_eq_zero
          fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [stdBasis_apply, hj₁]]; simp
    have hnn_apply : 0 ≤ applyOnC M.toLinearMap B.state := by
      simpa [B, happly] using _root_.map_nonneg (reindexₐ ℂ ℂ (Equiv.prodComm dA dA))
          (_root_.map_nonneg _ (isDensityMatrix_bellState dA).nonneg)
    have htr_nn : 0 ≤ (B.prob : ℂ) * selfCycle M.toLinearMap := B.trace_povmElem_mul_applyOnC
        M.toLinearMap ▸ trace_mul_nonneg B.isPOVMElement.1 hnn_apply
    have hmul := mul_nonneg (ofReal_nonneg_iff.mpr (inv_nonneg.mpr B.prob_pos.le)) htr_nn
    have hinv : ((B.prob⁻¹ : ℝ) : ℂ) * (B.prob : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ B.prob_pos.ne', Complex.ofReal_one]
    rwa [← mul_assoc, hinv, one_mul] at hmul
  · have : IsEmpty dA := not_nonempty_iff.mp hne; simp [selfCycle]
/-- The imaginary part of `selfCycle M.toLinearMap` vanishes for any completely positive map. -/
theorem selfCycle_im_eq_zero_of_cp {dA : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA dA
    ℂ →CP CStarMatrix dA dA ℂ) : (selfCycle M.toLinearMap).im = 0 := ((Complex.nonneg_iff.mp
    (selfCycle_nonneg_of_cp M)).2).symm
/-- The real part of `selfCycle M.toLinearMap` is nonnegative for any completely positive map. -/
theorem selfCycle_re_nonneg_of_cp {dA : Type*} [Fintype dA] [DecidableEq dA] (M : CStarMatrix dA dA
    ℂ →CP CStarMatrix dA dA ℂ) : 0 ≤ (selfCycle M.toLinearMap).re := (Complex.nonneg_iff.mp
    (selfCycle_nonneg_of_cp M)).1
end SelfCycleAndLemma25
end Papers.arxiv_2502_04168
