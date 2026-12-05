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

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Post-Selected Quantum Teleportation Protocols and Input-State Independence

Formalizes Section 4.1 and Lemma 22 of `arXiv:2502.04168v1` under standard Lean axioms.
Source discrepancies: none.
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
private lemma piKronecker_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*} [∀ i,
    Fintype (n i)] {A : ∀ i, CStarMatrix (n i) (n i) ℂ} (hA : ∀ i, 0 ≤ A i) : 0 ≤ (ofMatrix
    (Matrix.of fun x y ↦ ∏ i : ι, A i (x i) (y i)) : CStarMatrix (∀ i, n i) (∀ i, n i) ℂ) := by
  choose R hR using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i)
  let S : CStarMatrix (∀ i, n i) (∀ i, n i) ℂ := ofMatrix (Matrix.of fun k x ↦ ∏ i, R i (k i) (x i))
  have hS : ofMatrix (Matrix.of fun x y ↦ ∏ i, A i (x i) (y i)) = star S * S := by
    ext x y; change (∏ i : ι, A i (x i) (y i)) = ∑ k : ∀ i, n i, (star S) x k * S k y
    have hprod : ∏ i, A i (x i) (y i) = ∏ i, ∑ k_i : n i, star (R i k_i (x i)) * R i k_i (y i) :=
        prod_congr rfl fun i _ ↦ by
        simpa [CStarMatrix.mul_apply, star_apply] using congrArg (· (x i) (y i)) (hR i)
    rw [hprod, Fintype.prod_sum]; exact sum_congr rfl fun _ _ ↦ by
      simp [S, star_apply, prod_mul_distrib, star_prod]
  exact hS ▸ star_mul_self_nonneg S
private lemma kronecker_nonneg {m n : Type*} [Fintype m] [Fintype n] {A : CStarMatrix m m ℂ} {B :
    CStarMatrix n n ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ ofMatrix (ofMatrix.symm A ⊗ₖ ofMatrix.symm B)
    := by
  obtain ⟨R₁, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA
  obtain ⟨R₂, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB
  let S : CStarMatrix (m × n) (m × n) ℂ := ofMatrix (ofMatrix.symm R₁ ⊗ₖ ofMatrix.symm R₂)
  have hS : ofMatrix (ofMatrix.symm (star R₁ * R₁) ⊗ₖ ofMatrix.symm (star R₂ * R₂)) = star S * S
      := by
    apply ofMatrix.symm.injective
    change ((ofMatrix.symm R₁)ᴴ * ofMatrix.symm R₁) ⊗ₖ ((ofMatrix.symm R₂)ᴴ * ofMatrix.symm R₂) =
        (ofMatrix.symm R₁ ⊗ₖ ofMatrix.symm R₂)ᴴ * (ofMatrix.symm R₁ ⊗ₖ ofMatrix.symm R₂)
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  exact hS ▸ star_mul_self_nonneg S
private lemma norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private lemma real_sqrt_mul_star {r : ℝ} (hr : 0 ≤ r) : ((Real.sqrt r : ℝ) : ℂ) * star ((Real.sqrt r
    : ℝ) : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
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
private lemma pureState_le_one_iff {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) : pureState v
    ≤ 1 ↔ ∑ i : n, ‖v i‖ ^ 2 ≤ 1 := by
  rw [← sub_nonneg, nonneg_iff_forall_sum_nonneg]
  have hquad (x : n → ℂ) : (∑ i, ∑ j, star (x i) * (1 - pureState v) i j * x j) = (((∑ i, ‖x i‖ ^
      2) - ‖∑ i, star (x i) * v i‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (∑ i, ∑ j, star (x i) * (1 : CStarMatrix n n ℂ) i j * x j) = ((∑ i, ‖x i‖ ^ 2 : ℝ) :
        ℂ) := by
      rw [Complex.ofReal_sum]; refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_univ_eq_single i _ fun j hj ↦ by simp [Ne.symm hj], one_apply_eq, mul_one,
          norm_sq_eq_mul_star, mul_comm]
    have h2 : (∑ i, ∑ j, star (x i) * (v i * star (v j)) * x j) = ((‖∑ i, star (x i) * v i‖ ^ 2 : ℝ)
        : ℂ) := by
      rw [norm_sq_eq_mul_star, star_sum, sum_mul]; refine sum_congr rfl fun _ _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [star_mul, star_star]; ring
    simp only [CStarMatrix.sub_apply, pureState_apply, mul_sub, sub_mul, sum_sub_distrib, h1, h2,
        Complex.ofReal_sub]
  refine ⟨fun h ↦ ?_, fun hv x ↦ ?_⟩
  · have hv := ofReal_nonneg_iff.mp (hquad v ▸ h v)
    have hvv : ‖∑ i : n, star (v i) * v i‖ = ∑ i : n, ‖v i‖ ^ 2 := by
      have heq : (∑ i : n, star (v i) * v i) = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; exact sum_congr rfl fun _ _ ↦ by rw [norm_sq_eq_mul_star, mul_comm]
      rw [heq, Complex.norm_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [hvv] at hv; by_cases hpos : 0 < ∑ i : n, ‖v i‖ ^ 2 <;> nlinarith
  · rw [hquad x, ofReal_nonneg_iff, sub_nonneg]
    have hcs1 : ‖∑ i : n, star (x i) * v i‖ ≤ ∑ i : n, ‖x i‖ * ‖v i‖ := (norm_sum_le _ _).trans_eq
        (sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_star])
    exact ((pow_le_pow_left₀ (norm_nonneg _) hcs1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq
        Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖v i‖))).trans ((mul_le_mul_of_nonneg_left hv
        (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq (mul_one _))
section PostSelectedTeleportation
/-- Post-selected teleportation output $\mathrm{Tr}_{AB}[(E_{AB} \otimes I_C)(\rho_A \otimes
\varphi_{BC})]$. -/
def teleportOutput {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] (E_AB : CStarMatrix
    (dA × dB) (dA × dB) ℂ) (φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ) (ρ_A : CStarMatrix dA dA ℂ) :
    CStarMatrix dA dA ℂ := partialTraceLeftCP (dA × dB) dA (ofMatrix ((ofMatrix.symm E_AB ⊗ₖ (1 :
    Matrix dA dA ℂ)) * Matrix.reindex (Equiv.prodAssoc dA dB dA).symm (Equiv.prodAssoc dA dB
    dA).symm (ofMatrix.symm ρ_A ⊗ₖ ofMatrix.symm φ_BC)))
@[simp] theorem teleportOutput_apply {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    (E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ) (φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ) (ρ_A :
    CStarMatrix dA dA ℂ) (c c' : dA) : teleportOutput E_AB φ_BC ρ_A c c' = ∑ a, ∑ b, ∑ a', ∑ b',
    E_AB (a, b) (a', b') * ρ_A a' a * φ_BC (b', c) (b, c') := by
  rw [teleportOutput, partialTraceLeftCP_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  change (∑ q : (dA × dB) × dA, (ofMatrix.symm E_AB ⊗ₖ (1 : Matrix dA dA ℂ)) ((a, b), c) q *
      (ofMatrix.symm ρ_A ⊗ₖ ofMatrix.symm φ_BC) (Equiv.prodAssoc dA dB dA q) (a, (b, c'))) = _
  rw [Fintype.sum_prod_type]
  have h1 (ab' : dA × dB) : (∑ c₂ : dA, (ofMatrix.symm E_AB ⊗ₖ (1 : Matrix dA dA ℂ)) ((a, b), c)
      (ab', c₂) * (ofMatrix.symm ρ_A ⊗ₖ ofMatrix.symm φ_BC) (Equiv.prodAssoc dA dB dA (ab', c₂)) (a,
      (b, c'))) = E_AB (a, b) ab' * ρ_A ab'.1 a * φ_BC (ab'.2, c) (b, c') := by
    rw [sum_univ_eq_single c _ fun c₂ hc₂ ↦ by simp [Ne.symm hc₂]]; simp [Equiv.prodAssoc,
        mul_assoc]
  simp_rw [h1]; exact Fintype.sum_prod_type _
/-- `teleportOutput E_AB φ_BC` bundled as a `ℂ`-linear map on `CStarMatrix dA dA ℂ`. -/
def teleportOutputLinearMap {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] (E_AB :
    CStarMatrix (dA × dB) (dA × dB) ℂ) (φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ) : CStarMatrix dA
    dA ℂ →ₗ[ℂ] CStarMatrix dA dA ℂ where
  toFun := teleportOutput E_AB φ_BC
  map_add' _ _ := by ext; simp [teleportOutput_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [teleportOutput_apply, CStarMatrix.smul_apply, smul_eq_mul, RingHom.id_apply,
        mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun
        _ _ ↦ by ring
@[simp] theorem teleportOutputLinearMap_apply {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype
    dB] (E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ) (φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ) (X :
    CStarMatrix dA dA ℂ) : teleportOutputLinearMap E_AB φ_BC X = teleportOutput E_AB φ_BC X := rfl
/-- Positivity of `teleportOutput` when all three operator arguments are positive semidefinite. -/
theorem teleportOutput_nonneg {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] {E_AB :
    CStarMatrix (dA × dB) (dA × dB) ℂ} {φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ} {ρ_A : CStarMatrix
    dA dA ℂ} (hE : 0 ≤ E_AB) (hφ : 0 ≤ φ_BC) (hρ : 0 ≤ ρ_A) : 0 ≤ teleportOutput E_AB φ_BC ρ_A := by
  obtain ⟨R₁, hR₁⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE
  obtain ⟨R₂, hR₂⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ
  obtain ⟨R₃, hR₃⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hφ
  let W : Matrix ((dA × dB) × dA × (dB × dA)) dA ℂ := Matrix.of fun s c ↦ ∑ p : dA × dB, star (R₁
      s.1 p) * R₂ s.2.1 p.1 * R₃ s.2.2 (p.2, c)
  have hEq : ofMatrix.symm (teleportOutput E_AB φ_BC ρ_A) = Wᴴ * W := by
    ext c c'
    let f (t : (dA × dB) × (dA × dB)) (s : (dA × dB) × dA × (dB × dA)) : ℂ := (star (R₁ s.1 t.1) *
        R₁ s.1 t.2) * (star (R₂ s.2.1 t.2.1) * R₂ s.2.1 t.1.1) * (star (R₃ s.2.2 (t.2.2, c)) * R₃
        s.2.2 (t.1.2, c'))
    have hlhs : teleportOutput E_AB φ_BC ρ_A c c' = ∑ t, ∑ s, f t s := by
      rw [teleportOutput_apply]
      calc _ = ∑ t : (dA × dB) × (dA × dB), E_AB t.1 t.2 * ρ_A t.2.1 t.1.1 * φ_BC (t.2.2, c) (t.1.2,
          c') := by simp only [Fintype.sum_prod_type]
        _ = ∑ t, ∑ s, f t s := sum_congr rfl fun t _ ↦ by
              rw [hR₁, hR₂, hR₃]; simp only [CStarMatrix.mul_apply, star_apply, f]
              rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
              simp only [← sum_mul, ← mul_sum]
    have hrhs : (Wᴴ * W) c c' = ∑ s, ∑ t, f t s := by
      change (∑ s, star (W s c) * W s c') = _; refine sum_congr rfl fun s _ ↦ ?_
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [W, Matrix.of_apply, star_sum, star_mul, star_star, sum_mul]
      refine sum_congr rfl fun p _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun q _ ↦ by simp only [f]; ring
    exact hlhs.trans (sum_comm.trans hrhs.symm)
  exact nonneg_iff_posSemidef.mpr (hEq ▸ Matrix.posSemidef_conjTranspose_mul_self W)
/-- A matrix $E \in M_n(\mathbb{C})$ is a *POVM element* if $0 \le E \le 1$. -/
def IsPOVMElement {n : Type*} [Fintype n] [DecidableEq n] (E : CStarMatrix n n ℂ) : Prop := 0 ≤ E ∧
    E ≤ 1
@[simp] theorem isPOVMElement_iff {n : Type*} [Fintype n] [DecidableEq n] (E : CStarMatrix n n ℂ) :
    IsPOVMElement E ↔ 0 ≤ E ∧ E ≤ 1 := Iff.rfl
/-- Canonical binary `QuantumObservable n Bool` (`true ↦ E`, `false ↦ 1 - E`) of a POVM element. -/
def povmOfElement {n : Type*} [Fintype n] [DecidableEq n] {E : CStarMatrix n n ℂ} (hE :
    IsPOVMElement E) : QuantumInformation.QuantumObservable n Bool :=
    QuantumInformation.QuantumObservable.mk (fun b ↦ if b then E else 1 - E) (fun b ↦ b.casesOn
    (sub_nonneg.mpr hE.2) hE.1) (by simp)
@[simp] theorem povmOfElement_true {n : Type*} [Fintype n] [DecidableEq n] {E : CStarMatrix n n ℂ}
    (hE : IsPOVMElement E) : povmOfElement hE true = E := rfl
@[simp] theorem povmOfElement_false {n : Type*} [Fintype n] [DecidableEq n] {E : CStarMatrix n n ℂ}
    (hE : IsPOVMElement E) : povmOfElement hE false = 1 - E := rfl
/-- `IsPOVMElement E` holds iff `E` is the `true`-outcome of a `QuantumObservable n Bool`. -/
theorem isPOVMElement_iff_exists_quantumObservable_bool {n : Type*} [Fintype n] [DecidableEq n] (E :
    CStarMatrix n n ℂ) : IsPOVMElement E ↔ ∃ A : QuantumInformation.QuantumObservable n Bool, A true
    = E := by
  refine ⟨fun hE ↦ ⟨povmOfElement hE, rfl⟩, fun ⟨A, hA⟩ ↦ hA ▸ ⟨A.nonneg true, sub_nonneg.mp ?_⟩⟩
  have hsum : A true + A false = 1 := by simpa [Fintype.sum_bool] using A.sum_eq_one
  exact (show 1 - A true = A false by rw [← hsum, add_sub_cancel_left]) ▸ A.nonneg false
/-- A *quantum post-selected teleportation protocol*. -/
structure PostSelectedTeleportation (dA dB : Type*) [Fintype dA] [DecidableEq dA] [Nonempty dA]
    [Fintype dB] [DecidableEq dB] where
  /-- Post-selected measurement effect $E_{AB}$ on $\mathcal{H}_A \otimes \mathcal{H}_B$. -/
  povmElem : CStarMatrix (dA × dB) (dA × dB) ℂ
  /-- Validity $0 \le E_{AB} \le 1$ of the post-selected effect. -/
  isPOVMElement : IsPOVMElement povmElem
  /-- Pre-selected resource state $\varphi_{BC}$ on $\mathcal{H}_B \otimes \mathcal{H}_C$. -/
  state : CStarMatrix (dB × dA) (dB × dA) ℂ
  /-- Density-matrix validity of $\varphi_{BC}$. -/
  isDensityMatrix_state : IsDensityMatrix state
  /-- Post-selection success probability $p_{\mathrm{tp}}$. -/
  prob : ℝ
  /-- Strict positivity $0 < p_{\mathrm{tp}}$. -/
  prob_pos : 0 < prob
  /-- Upper bound $p_{\mathrm{tp}} \le 1$. -/
  prob_le_one : prob ≤ 1
  /-- Teleportation condition on all density matrices $\rho$. -/
  teleport_eq : ∀ ρ : CStarMatrix dA dA ℂ, IsDensityMatrix ρ → teleportOutput povmElem state ρ =
      (prob : ℂ) • ρ
/-- Extending `teleportOutput E_AB φ_BC ρ = c • ρ` from density matrices to all matrices `X`. -/
theorem teleportOutput_eq_smul_of_forall_isDensityMatrix {dA dB : Type*} [Fintype dA] [DecidableEq
    dA] [Fintype dB] {E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ} {φ_BC : CStarMatrix (dB × dA) (dB ×
    dA) ℂ} {c : ℂ} (h : ∀ ρ, IsDensityMatrix ρ → teleportOutput E_AB φ_BC ρ = c • ρ) (X :
    CStarMatrix dA dA ℂ) : teleportOutput E_AB φ_BC X = c • X := by
  have hlin : teleportOutputLinearMap E_AB φ_BC = c • LinearMap.id :=
      linearMap_eq_of_forall_isDensityMatrix_apply_eq fun ρ hρ ↦ by simpa using h ρ hρ
  simpa using DFunLike.congr_fun hlin X
/-- Every post-selected teleportation protocol acts as `(P.prob : ℂ) • X` on all matrices `X`. -/
theorem PostSelectedTeleportation.teleportOutput_eq {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Nonempty dA] [Fintype dB] [DecidableEq dB] (P : PostSelectedTeleportation dA dB) (X :
    CStarMatrix dA dA ℂ) : teleportOutput P.povmElem P.state X = (P.prob : ℂ) • X :=
    teleportOutput_eq_smul_of_forall_isDensityMatrix P.teleport_eq X
/-- Matrix-unit kernel identity for a post-selected teleportation protocol. -/
theorem PostSelectedTeleportation.sum_povmElem_mul_state {dA dB : Type*} [Fintype dA] [DecidableEq
    dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] (P : PostSelectedTeleportation dA dB) (a a' c c'
    : dA) : (∑ b : dB, ∑ b' : dB, P.povmElem (a, b) (a', b') * P.state (b', c) (b, c')) = if a' = c
    ∧ a = c' then (P.prob : ℂ) else 0 := by
  have h := congrArg (fun M ↦ M c c') (P.teleportOutput_eq (stdBasis a' a))
  rw [teleportOutput_apply, CStarMatrix.smul_apply, stdBasis_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at h
  rw [← h, sum_univ_eq_single a _ fun _ hx ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero
      fun _ _ ↦ by simp [Ne.symm hx]]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [sum_univ_eq_single a' _ fun _ hx' ↦ by simp [Ne.symm hx']]; simp
theorem PostSelectedTeleportation.sum_povmElem_state_mul {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] (P : PostSelectedTeleportation dA
    dB) (c c' : dA) (g : dA → dA → ℂ) : (∑ a, ∑ b, ∑ a', ∑ b', P.povmElem (a, b) (a', b') * P.state
    (b', c) (b, c') * g a a') = (P.prob : ℂ) * g c' c := by
  calc _ = ∑ a, ∑ a', (∑ b, ∑ b', P.povmElem (a, b) (a', b') * P.state (b', c) (b, c')) * g a a'
      := by
        refine sum_congr rfl fun a _ ↦ ?_; rw [sum_comm]
        exact sum_congr rfl fun a' _ ↦ by simp_rw [sum_mul]
    _ = (P.prob : ℂ) * g c' c := by
        simp_rw [P.sum_povmElem_mul_state]
        rw [sum_univ_eq_single c' _ fun _ ha ↦ sum_eq_zero fun _ _ ↦ by simp [ha],
            sum_univ_eq_single c _ fun _ ha' ↦ by simp [ha']]; simp
private def piZip {ι : Type*} {X Y : ι → Type*} : ((∀ i, X i) × (∀ i, Y i)) ≃ ∀ i, X i × Y i := ⟨fun
    p i ↦ (p.1 i, p.2 i), fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2), fun _ ↦ rfl, fun _ ↦ rfl⟩
section Pi
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ι → Type*} [∀ i, Fintype (dA i)] [∀ i,
    DecidableEq (dA i)] [∀ i, Nonempty (dA i)] [∀ i, Fintype (dB i)] [∀ i, DecidableEq (dB i)]
/-- Indexed parallel tensor product $\bigotimes_{i \in \iota} P_i$ of teleportation protocols. -/
def PostSelectedTeleportation.pi (P : ∀ i : ι, PostSelectedTeleportation (dA i) (dB i)) :
    PostSelectedTeleportation (∀ i, dA i) (∀ i, dB i) where
  povmElem := ofMatrix (Matrix.of fun ab ab' ↦ ∏ i : ι, (P i).povmElem (ab.1 i, ab.2 i) (ab'.1 i,
      ab'.2 i))
  isPOVMElement := by
    let B (i : ι) (b : Bool) := if b then (P i).povmElem else 1 - (P i).povmElem
    let Q (s : ι → Bool) : CStarMatrix ((∀ i, dA i) × (∀ i, dB i)) _ ℂ := (reindexₐ ℂ ℂ piZip.symm)
        (ofMatrix (Matrix.of fun x y ↦ ∏ i : ι, B i (s i) (x i) (y i)))
    have hQ_nn (s : ι → Bool) : 0 ≤ Q s := _root_.map_nonneg (reindexₐ ℂ ℂ piZip.symm)
        (piKronecker_nonneg fun i ↦ by
        cases s i; exacts [sub_nonneg.mpr (P i).isPOVMElement.2, (P i).isPOVMElement.1])
    have hQ_true : Q (fun _ ↦ true) = ofMatrix (Matrix.of fun ab ab' ↦ ∏ i : ι, (P i).povmElem (ab.1
        i, ab.2 i) (ab'.1 i, ab'.2 i)) := by ext; rfl
    have hsum_one : ∑ s : ι → Bool, Q s = 1 := by
      ext ab ab'; simp only [CStarMatrix.sum_apply, CStarMatrix.one_apply]
      let g (i : ι) (b : Bool) : ℂ := B i b (ab.1 i, ab.2 i) (ab'.1 i, ab'.2 i)
      change (∑ s : ι → Bool, ∏ i : ι, g i (s i)) = _; rw [← Fintype.prod_sum]
      have hg (i : ι) : ∑ b : Bool, g i b = if ab.1 i = ab'.1 i ∧ ab.2 i = ab'.2 i then 1 else 0
          := by
        simp [g, B, CStarMatrix.one_apply, Prod.mk.injEq]
      simp_rw [hg]; by_cases hab : ab = ab'
      · subst hab; simp
      · simp only [hab, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ (ab.1 i = ab'.1 i ∧ ab.2 i = ab'.2 i) := by
          by_contra! hall
          exact hab (Prod.ext (funext fun i ↦ (hall i).1) (funext fun i ↦ (hall i).2))
        exact prod_eq_zero (mem_univ i₀) (by simp [hi₀])
    refine ⟨hQ_true ▸ hQ_nn (fun _ ↦ true), sub_nonneg.mp ?_⟩
    rw [← hQ_true, show 1 - Q (fun _ ↦ true) = ∑ s ∈ Finset.univ.erase (fun _ ↦ true), Q s by
      rw [← hsum_one, ← Finset.add_sum_erase _ _ (mem_univ _), add_sub_cancel_left]]
    exact sum_nonneg fun s _ ↦ hQ_nn s
  state := ofMatrix (Matrix.of fun bc bc' ↦ ∏ i : ι, (P i).state (bc.1 i, bc.2 i) (bc'.1 i, bc'.2
      i))
  isDensityMatrix_state := by
    rw [isDensityMatrix_iff]; refine ⟨?_, ?_⟩
    · have hEq : ofMatrix (Matrix.of fun bc bc' : (∀ i, dB i) × (∀ i, dA i) ↦ ∏ i : ι, (P i).state
        (bc.1 i, bc.2 i) (bc'.1 i, bc'.2 i)) = (reindexₐ ℂ ℂ piZip.symm) (ofMatrix (Matrix.of fun x
        y ↦ ∏ i : ι, (P i).state (x i) (y i))) := by ext; rfl
      exact hEq ▸ _root_.map_nonneg (reindexₐ ℂ ℂ piZip.symm) (piKronecker_nonneg fun i ↦ (P
          i).isDensityMatrix_state.nonneg)
    · let g (i : ι) (x : dB i × dA i) : ℂ := (P i).state x x
      change (∑ bc : (∀ i, dB i) × (∀ i, dA i), ∏ i : ι, g i (piZip bc i)) = 1
      rw [← piZip.symm.sum_comp]; change (∑ f : ∀ i, dB i × dA i, ∏ i : ι, g i (f i)) = 1
      rw [← Fintype.prod_sum]; exact prod_eq_one fun i _ ↦ (P i).isDensityMatrix_state.trace_eq_one
  prob := ∏ i : ι, (P i).prob
  prob_pos := prod_pos fun i _ ↦ (P i).prob_pos
  prob_le_one := prod_le_one₀ (fun i _ ↦ (P i).prob_pos.le) (fun i _ ↦ (P i).prob_le_one)
  teleport_eq := by
    intro ρ _; ext c c'; rw [teleportOutput_apply]
    let E_pi := ofMatrix (Matrix.of fun ab ab' : (∀ i, dA i) × (∀ i, dB i) ↦ ∏ i : ι, (P i).povmElem
        (ab.1 i, ab.2 i) (ab'.1 i, ab'.2 i))
    let φ_pi := ofMatrix (Matrix.of fun bc bc' : (∀ i, dB i) × (∀ i, dA i) ↦ ∏ i : ι, (P i).state
        (bc.1 i, bc.2 i) (bc'.1 i, bc'.2 i))
    change (∑ a, ∑ b, ∑ a', ∑ b', E_pi (a, b) (a', b') * ρ a' a * φ_pi (b', c) (b, c')) = _
    have hinner (a a' : ∀ i, dA i) : (∑ b, ∑ b', E_pi (a, b) (a', b') * ρ a' a * φ_pi (b', c) (b,
        c')) = (if a' = c ∧ a = c' then (((∏ i, (P i).prob : ℝ) : ℂ)) else 0) * ρ a' a := by
      let g (i : ι) (q : dB i × dB i) : ℂ := (P i).povmElem (a i, q.1) (a' i, q.2) * (P i).state
          (q.2, c i) (q.1, c' i)
      have hpull : (∑ b, ∑ b', E_pi (a, b) (a', b') * ρ a' a * φ_pi (b', c) (b, c')) = (∑ f : ∀ i,
          dB i × dB i, ∏ i, g i (f i)) * ρ a' a := by
        rw [sum_mul, ← (piZip (X := dB) (Y := dB)).sum_comp, Fintype.sum_prod_type]
        exact sum_congr₂ fun b b' ↦ by
          simp only [E_pi, φ_pi, ofMatrix_apply, Matrix.of_apply, piZip, g, Equiv.coe_fn_mk,
              prod_mul_distrib]; ring
      rw [hpull]; congr 1; rw [← Fintype.prod_sum]
      have hgi (i : ι) : ∑ q : dB i × dB i, g i q = if a' i = c i ∧ a i = c' i then ((P i).prob : ℂ)
          else 0 := by
        rw [Fintype.sum_prod_type]; exact (P i).sum_povmElem_mul_state (a i) (a' i) (c i) (c' i)
      simp_rw [hgi]; by_cases h : a' = c ∧ a = c'
      · rcases h with ⟨rfl, rfl⟩; simp
      · simp only [h, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ : ∃ i, ¬ (a' i = c i ∧ a i = c' i) := by
          by_contra! hall; exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
        exact prod_eq_zero (mem_univ i₀) (by simp [hi₀])
    rw [sum_congr rfl fun _ _ ↦ sum_comm]; simp_rw [hinner]
    rw [sum_univ_eq_single c' _ fun _ ha ↦ sum_eq_zero fun _ _ ↦ by simp [ha], sum_univ_eq_single c
        _ fun _ ha' ↦ by simp [ha']]; simp
@[simp] theorem PostSelectedTeleportation.povmElem_pi_apply (P : ∀ i : ι, PostSelectedTeleportation
    (dA i) (dB i)) (ab ab' : (∀ i, dA i) × (∀ i, dB i)) : (PostSelectedTeleportation.pi P).povmElem
    ab ab' = ∏ i : ι, (P i).povmElem (ab.1 i, ab.2 i) (ab'.1 i, ab'.2 i) := rfl
@[simp] theorem PostSelectedTeleportation.state_pi_apply (P : ∀ i : ι, PostSelectedTeleportation (dA
    i) (dB i)) (bc bc' : (∀ i, dB i) × (∀ i, dA i)) : (PostSelectedTeleportation.pi P).state bc bc'
    = ∏ i : ι, (P i).state (bc.1 i, bc.2 i) (bc'.1 i, bc'.2 i) := rfl
@[simp] theorem PostSelectedTeleportation.prob_pi (P : ∀ i : ι, PostSelectedTeleportation (dA i) (dB
    i)) : (PostSelectedTeleportation.pi P).prob = ∏ i : ι, (P i).prob := rfl
end Pi
section Prod
variable {dA₁ dB₁ dA₂ dB₂ : Type*} [Fintype dA₁] [DecidableEq dA₁] [Nonempty dA₁] [Fintype dB₁]
    [DecidableEq dB₁] [Fintype dA₂] [DecidableEq dA₂] [Nonempty dA₂] [Fintype dB₂] [DecidableEq dB₂]
/-- Parallel binary tensor product $P_1 \otimes P_2$ of two teleportation protocols. -/
def PostSelectedTeleportation.prod (P₁ : PostSelectedTeleportation dA₁ dB₁) (P₂ :
    PostSelectedTeleportation dA₂ dB₂) : PostSelectedTeleportation (dA₁ × dA₂) (dB₁ × dB₂) where
  povmElem := reindexₐ ℂ ℂ (Equiv.prodProdProdComm dA₁ dA₂ dB₁ dB₂).symm (ofMatrix (ofMatrix.symm
      P₁.povmElem ⊗ₖ ofMatrix.symm P₂.povmElem))
  isPOVMElement := by
    have hnn := kronecker_nonneg P₁.isPOVMElement.1 P₂.isPOVMElement.1
    have hle : ofMatrix (ofMatrix.symm P₁.povmElem ⊗ₖ ofMatrix.symm P₂.povmElem) ≤ 1 := by
      rw [← sub_nonneg]
      have hdec : (1 : CStarMatrix ((dA₁ × dB₁) × (dA₂ × dB₂)) _ ℂ) - ofMatrix (ofMatrix.symm
          P₁.povmElem ⊗ₖ ofMatrix.symm P₂.povmElem) = ofMatrix (ofMatrix.symm (1 - P₁.povmElem) ⊗ₖ
          1) + ofMatrix (ofMatrix.symm P₁.povmElem ⊗ₖ ofMatrix.symm (1 - P₂.povmElem)) := by
        ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
        simp only [CStarMatrix.sub_apply, CStarMatrix.add_apply, CStarMatrix.one_apply,
            ofMatrix_apply, Matrix.kronecker_apply, ofMatrix_symm_apply, Matrix.one_apply,
            Prod.mk.injEq]
        by_cases h1 : p₁ = q₁ <;> by_cases h2 : p₂ = q₂ <;> simp [h1, h2] <;> ring
      rw [hdec]; exact add_nonneg (kronecker_nonneg (sub_nonneg.mpr P₁.isPOVMElement.2) zero_le_one)
          (kronecker_nonneg P₁.isPOVMElement.1 (sub_nonneg.mpr P₂.isPOVMElement.2))
    let Φ := reindexₐ ℂ ℂ (Equiv.prodProdProdComm dA₁ dA₂ dB₁ dB₂).symm
    exact ⟨_root_.map_nonneg Φ hnn, (map_one Φ ▸ _root_.map_nonneg Φ (sub_nonneg.mpr hle) |>
        sub_nonneg.mp)⟩
  state := reindexₐ ℂ ℂ (Equiv.prodProdProdComm dB₁ dB₂ dA₁ dA₂).symm (ofMatrix (ofMatrix.symm
      P₁.state ⊗ₖ ofMatrix.symm P₂.state))
  isDensityMatrix_state := by
    rw [isDensityMatrix_iff]
    refine ⟨_root_.map_nonneg _ (kronecker_nonneg P₁.isDensityMatrix_state.nonneg
        P₂.isDensityMatrix_state.nonneg), ?_⟩
    change (∑ bc : (dB₁ × dB₂) × (dA₁ × dA₂), P₁.state (bc.1.1, bc.2.1) (bc.1.1, bc.2.1) * P₂.state
        (bc.1.2, bc.2.2) (bc.1.2, bc.2.2)) = 1
    rw [← (Equiv.prodProdProdComm dB₁ dB₂ dA₁ dA₂).symm.sum_comp, Fintype.sum_prod_type]
    have hsep : (∑ x : dB₁ × dA₁, ∑ y : dB₂ × dA₂, P₁.state x x * P₂.state y y) = trace P₁.state *
        trace P₂.state := by
      simp only [← mul_sum, ← sum_mul]; rfl
    simpa [P₁.isDensityMatrix_state.trace_eq_one, P₂.isDensityMatrix_state.trace_eq_one] using hsep
  prob := P₁.prob * P₂.prob
  prob_pos := mul_pos P₁.prob_pos P₂.prob_pos
  prob_le_one := by nlinarith [P₁.prob_pos, P₂.prob_pos, P₁.prob_le_one, P₂.prob_le_one]
  teleport_eq := by
    intro ρ _; ext ⟨c₁, c₂⟩ ⟨c₁', c₂'⟩; rw [teleportOutput_apply]
    let E₁₂ := reindexₐ ℂ ℂ (Equiv.prodProdProdComm dA₁ dA₂ dB₁ dB₂).symm (ofMatrix (ofMatrix.symm
        P₁.povmElem ⊗ₖ ofMatrix.symm P₂.povmElem))
    let φ₁₂ := reindexₐ ℂ ℂ (Equiv.prodProdProdComm dB₁ dB₂ dA₁ dA₂).symm (ofMatrix (ofMatrix.symm
        P₁.state ⊗ₖ ofMatrix.symm P₂.state))
    change (∑ a, ∑ b, ∑ a', ∑ b', E₁₂ (a, b) (a', b') * ρ a' a * φ₁₂ (b', (c₁, c₂)) (b, (c₁', c₂')))
        = _
    have hinner (a a' : dA₁ × dA₂) : (∑ b, ∑ b', E₁₂ (a, b) (a', b') * ρ a' a * φ₁₂ (b', (c₁, c₂))
        (b, (c₁', c₂'))) = (if a' = (c₁, c₂) ∧ a = (c₁', c₂') then ((P₁.prob * P₂.prob : ℝ) : ℂ)
        else 0) * ρ a' a := by
      trans (∑ b₁, ∑ b₁', P₁.povmElem (a.1, b₁) (a'.1, b₁') * P₁.state (b₁', c₁) (b₁, c₁')) * (∑ b₂,
          ∑ b₂', P₂.povmElem (a.2, b₂) (a'.2, b₂') * P₂.state (b₂', c₂) (b₂, c₂')) * ρ a' a
      · simp_rw [Fintype.sum_prod_type]; simp_rw [sum_mul]; simp_rw [mul_sum]; simp_rw [sum_mul]
        refine sum_congr rfl fun b₁ _ ↦ ?_; rw [sum_comm]; exact sum_congr₃ fun b₁' b₂ b₂' ↦ by
          change (P₁.povmElem (a.1, b₁) (a'.1, b₁') * P₂.povmElem (a.2, b₂) (a'.2, b₂')) * ρ a' a *
              (P₁.state (b₁', c₁) (b₁, c₁') * P₂.state (b₂', c₂) (b₂, c₂')) = _; ring
      · rw [P₁.sum_povmElem_mul_state, P₂.sum_povmElem_mul_state]; congr 1
        simp only [Prod.ext_iff, Complex.ofReal_mul]
        by_cases h1 : a'.1 = c₁ ∧ a.1 = c₁' <;> by_cases h2 : a'.2 = c₂ ∧ a.2 = c₂' <;> simp [h1,
            h2, and_and_and_comm]
    rw [sum_congr rfl fun _ _ ↦ sum_comm]; simp_rw [hinner]
    rw [sum_univ_eq_single (c₁', c₂') _ fun _ ha ↦ sum_eq_zero fun _ _ ↦ by simp [ha],
        sum_univ_eq_single (c₁, c₂) _ fun _ ha' ↦ by simp [ha']]; simp
@[simp] theorem PostSelectedTeleportation.prob_prod (P₁ : PostSelectedTeleportation dA₁ dB₁) (P₂ :
    PostSelectedTeleportation dA₂ dB₂) : (P₁.prod P₂).prob = P₁.prob * P₂.prob := rfl
@[simp] theorem PostSelectedTeleportation.povmElem_prod_apply (P₁ : PostSelectedTeleportation dA₁
    dB₁) (P₂ : PostSelectedTeleportation dA₂ dB₂) (ab ab' : (dA₁ × dA₂) × (dB₁ × dB₂)) : (P₁.prod
    P₂).povmElem ab ab' = P₁.povmElem (ab.1.1, ab.2.1) (ab'.1.1, ab'.2.1) * P₂.povmElem (ab.1.2,
    ab.2.2) (ab'.1.2, ab'.2.2) := rfl
@[simp] theorem PostSelectedTeleportation.state_prod_apply (P₁ : PostSelectedTeleportation dA₁ dB₁)
    (P₂ : PostSelectedTeleportation dA₂ dB₂) (bc bc' : (dB₁ × dB₂) × (dA₁ × dA₂)) : (P₁.prod
    P₂).state bc bc' = P₁.state (bc.1.1, bc.2.1) (bc'.1.1, bc'.2.1) * P₂.state (bc.1.2, bc.2.2)
    (bc'.1.2, bc'.2.2) := rfl
end Prod
end PostSelectedTeleportation
/-- The maximally entangled Bell vector $|\Phi^+\rangle = d_A^{-1/2} \sum_i |i\rangle|i\rangle$. -/
def bellVec (dA : Type*) [Fintype dA] [DecidableEq dA] : dA × dA → ℂ := fun p ↦ if p.1 = p.2 then
    ((Real.sqrt (Fintype.card dA) : ℝ) : ℂ)⁻¹ else 0
@[simp] theorem bellVec_apply (dA : Type*) [Fintype dA] [DecidableEq dA] (p : dA × dA) : bellVec dA
    p = if p.1 = p.2 then ((Real.sqrt (Fintype.card dA) : ℝ) : ℂ)⁻¹ else 0 := rfl
/-- Maximally entangled Bell vector $d_A^{-1/2} \sum_i |u_i\rangle \otimes |u_i\rangle$ for `U`. -/
def bellVecOfUnitary {dA : Type*} [Fintype dA] [DecidableEq dA] (U : Matrix.unitaryGroup dA ℂ) : dA
    × dA → ℂ := fun p ↦ ((Real.sqrt (Fintype.card dA) : ℝ) : ℂ)⁻¹ * ∑ i : dA, (U : Matrix dA dA ℂ)
    p.1 i * (U : Matrix dA dA ℂ) p.2 i
@[simp] theorem bellVecOfUnitary_one (dA : Type*) [Fintype dA] [DecidableEq dA] : bellVecOfUnitary
    (1 : Matrix.unitaryGroup dA ℂ) = bellVec dA := by
  ext ⟨a, b⟩; change ((Real.sqrt (Fintype.card dA) : ℝ) : ℂ)⁻¹ * (∑ i : dA, (1 : Matrix dA dA ℂ) a i
      * (1 : Matrix dA dA ℂ) b i) = _
  simp [Matrix.one_apply, bellVec_apply, mul_ite]
/-- The Bell density matrix $|\Phi^+\rangle\langle\Phi^+|$ on `dA × dA`. -/
def bellState (dA : Type*) [Fintype dA] [DecidableEq dA] : CStarMatrix (dA × dA) (dA × dA) ℂ :=
    pureState (bellVec dA)
/-- The Bell pure state $|\Phi^+_U\rangle\langle\Phi^+_U|$ for an arbitrary unitary basis `U`. -/
def bellStateOfUnitary {dA : Type*} [Fintype dA] [DecidableEq dA] (U : Matrix.unitaryGroup dA ℂ) :
    CStarMatrix (dA × dA) (dA × dA) ℂ := pureState (bellVecOfUnitary U)
@[simp] theorem bellStateOfUnitary_one (dA : Type*) [Fintype dA] [DecidableEq dA] :
    bellStateOfUnitary (1 : Matrix.unitaryGroup dA ℂ) = bellState dA := by
  simp [bellStateOfUnitary, bellState]
private lemma unitary_sym_row_orthog {dA : Type*} [Fintype dA] [DecidableEq dA] (U :
    Matrix.unitaryGroup dA ℂ) (a c : dA) : (∑ b : dA, (∑ i : dA, (U : Matrix dA dA ℂ) a i * (U :
    Matrix dA dA ℂ) b i) * star (∑ j : dA, (U : Matrix dA dA ℂ) c j * (U : Matrix dA dA ℂ) b j)) =
    if a = c then 1 else 0 := by
  let M : Matrix dA dA ℂ := U; have hUU : M * star M = 1 := Unitary.mul_star_self_of_mem U.2
  have hsU : star M * M = 1 := Unitary.star_mul_self_of_mem U.2
  change (∑ b : dA, (∑ i : dA, M a i * M b i) * star (∑ j : dA, M c j * M b j)) = _
  have step1 : (∑ b : dA, (∑ i : dA, M a i * M b i) * star (∑ j : dA, M c j * M b j)) = ∑ i : dA, ∑
      j : dA, M a i * star (M c j) * ∑ b : dA, star (M b j) * M b i := by
    let f (b : dA) (ij : dA × dA) : ℂ := M a ij.1 * M b ij.1 * (star (M b ij.2) * star (M c ij.2))
    have hl : (∑ b, (∑ i, M a i * M b i) * star (∑ j, M c j * M b j)) = ∑ b, ∑ ij, f b ij := by
      refine sum_congr rfl fun b _ ↦ ?_
      rw [star_sum, sum_mul, Fintype.sum_prod_type]; refine sum_congr rfl fun i _ ↦ ?_
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by simp only [f, star_mul]
    rw [hl, sum_comm]; simp only [Fintype.sum_prod_type, mul_sum, f]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [step1]
  have hsU_entry (j i : dA) : (∑ b : dA, star (M b j) * M b i) = if j = i then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun X ↦ X j i) hsU
  simp_rw [hsU_entry]
  have step2 (i : dA) : (∑ j : dA, M a i * star (M c j) * if j = i then (1 : ℂ) else 0) = M a i *
      star (M c i) := by rw [sum_univ_eq_single i _ fun _ hj ↦ by simp [hj]]; simp
  simp_rw [step2]; simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun X ↦ X a c) hUU
private lemma inv_sqrt_card_mul_star (dA : Type*) [Fintype dA] : (((Real.sqrt
    (Fintype.card dA) : ℝ) : ℂ)⁻¹) * star (((Real.sqrt (Fintype.card dA) : ℝ) : ℂ)⁻¹) =
    ((Fintype.card dA : ℂ))⁻¹ := by
  have hd : (0 : ℝ) ≤ Fintype.card dA := Nat.cast_nonneg _
  rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hd, Complex.ofReal_inv, Complex.ofReal_natCast]
/-- `bellStateOfUnitary U` is a valid density matrix on `dA × dA` when `dA` is nonempty. -/
theorem isDensityMatrix_bellStateOfUnitary {dA : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA]
    (U : Matrix.unitaryGroup dA ℂ) : IsDensityMatrix (bellStateOfUnitary U) := by
  refine isDensityMatrix_pureState ?_; rw [Fintype.sum_prod_type]
  have hrow (a : dA) : (∑ b, bellVecOfUnitary U (a, b) * star (bellVecOfUnitary U (a, b))) =
      ((Fintype.card dA : ℂ))⁻¹ := by
    let c := ((Real.sqrt (Fintype.card dA) : ℝ) : ℂ)⁻¹
    let s (b : dA) := ∑ i : dA, (U : Matrix dA dA ℂ) a i * (U : Matrix dA dA ℂ) b i
    change (∑ b : dA, (c * s b) * star (c * s b)) = _
    have hpull : (∑ b, (c * s b) * star (c * s b)) = (c * star c) * ∑ b, s b * star (s b) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [star_mul]; ring
    rw [hpull, inv_sqrt_card_mul_star dA, unitary_sym_row_orthog U a a]; simp
  simp_rw [hrow]; simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
/-- `bellState dA` is a valid density matrix on `dA × dA` when `dA` is nonempty. -/
theorem isDensityMatrix_bellState (dA : Type*) [Fintype dA] [DecidableEq dA] [Nonempty dA] :
    IsDensityMatrix (bellState dA) := bellStateOfUnitary_one dA ▸ isDensityMatrix_bellStateOfUnitary
    1
/-- `bellStateOfUnitary U` is a valid POVM element. -/
theorem isPOVMElement_bellStateOfUnitary {dA : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA] (U
    : Matrix.unitaryGroup dA ℂ) : IsPOVMElement (bellStateOfUnitary U) := by
  refine ⟨pureState_nonneg _, (pureState_le_one_iff _).mpr ?_⟩
  have htr := (isDensityMatrix_bellStateOfUnitary U).trace_eq_one
  rw [bellStateOfUnitary, trace_pureState] at htr
  have hcast : ((∑ p : dA × dA, ‖bellVecOfUnitary U p‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum]; simpa only [norm_sq_eq_mul_star] using htr
  exact (Complex.ofReal_injective hcast).le
/-- `bellState dA` is a valid POVM element ($0 \le |\Phi^+\rangle\langle\Phi^+| \le 1$). -/
theorem isPOVMElement_bellState (dA : Type*) [Fintype dA] [DecidableEq dA] [Nonempty dA] :
    IsPOVMElement (bellState dA) := bellStateOfUnitary_one dA ▸ isPOVMElement_bellStateOfUnitary 1
/-- Bell post-selected teleportation protocol for unitary basis `U`. -/
def bellTeleportationOfUnitary {dA : Type*} [Fintype dA] [DecidableEq dA] [Nonempty dA] (U :
    Matrix.unitaryGroup dA ℂ) : PostSelectedTeleportation dA dA where
  povmElem := bellStateOfUnitary U
  isPOVMElement := isPOVMElement_bellStateOfUnitary U
  state := bellStateOfUnitary U
  isDensityMatrix_state := isDensityMatrix_bellStateOfUnitary U
  prob := 1 / (Fintype.card dA : ℝ) ^ 2
  prob_pos := by positivity
  prob_le_one := by
    have hc : (1 : ℝ) ≤ Fintype.card dA := by exact_mod_cast Fintype.card_pos (α := dA)
    exact div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
  teleport_eq := by
    intro ρ _; ext c c'; rw [teleportOutput_apply, CStarMatrix.smul_apply, smul_eq_mul]
    let κ : ℂ := ((Real.sqrt (Fintype.card dA) : ℝ) : ℂ)⁻¹; let d : ℂ := ((Fintype.card dA : ℂ))⁻¹
    let W : dA → dA → ℂ := fun a b ↦ ∑ i : dA, (U : Matrix dA dA ℂ) a i * (U : Matrix dA dA ℂ) b i
    have hW_symm (a b : dA) : W a b = W b a := sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hκ : κ * star κ = d := inv_sqrt_card_mul_star dA
    have hentry (a b a' b' : dA) : bellStateOfUnitary U (a, b) (a', b') * ρ a' a *
        bellStateOfUnitary U (b', c) (b, c') = (d * d) * ρ a' a * (W a b * star (W c' b)) * (W c b'
        * star (W a' b')) := by
      change ((κ * W a b) * star (κ * W a' b')) * ρ a' a * ((κ * W b' c) * star (κ * W b c')) = _
      rw [star_mul, star_mul, hW_symm b c', hW_symm b' c, ← hκ]; ring
    simp_rw [hentry]
    trans (d * d) * ∑ a, ∑ a', ρ a' a * (∑ b, W a b * star (W c' b)) * (∑ b', W c b' * star (W a'
        b'))
    · rw [mul_sum]; refine sum_congr rfl fun a _ ↦ ?_; rw [sum_comm, mul_sum]
      refine sum_congr rfl fun a' _ ↦ ?_
      rw [← sum_mul_sum_eq_double (ρ a' a) (fun b ↦ W a b * star (W c' b)) (fun b' ↦ W c b' * star
          (W a' b'))]; simp only [mul_sum]
      exact sum_congr₂ fun _ _ ↦ by ring
    · have hWo (x y : dA) : (∑ b, W x b * star (W y b)) = _ := unitary_sym_row_orthog U x y
      simp_rw [hWo]
      rw [sum_univ_eq_single c' _ fun _ ha ↦ sum_eq_zero fun _ _ ↦ by simp [ha], sum_univ_eq_single
          c _ fun _ ha' ↦ by simp [Ne.symm ha']]; simp [d, one_div, sq]
/-- Canonical Bell post-selected teleportation protocol. -/
def bellTeleportation (dA : Type*) [Fintype dA] [DecidableEq dA] [Nonempty dA] :
    PostSelectedTeleportation dA dA where
  povmElem := bellState dA
  isPOVMElement := isPOVMElement_bellState dA
  state := bellState dA
  isDensityMatrix_state := isDensityMatrix_bellState dA
  prob := 1 / (Fintype.card dA : ℝ) ^ 2
  prob_pos := (bellTeleportationOfUnitary (1 : Matrix.unitaryGroup dA ℂ)).prob_pos
  prob_le_one := (bellTeleportationOfUnitary (1 : Matrix.unitaryGroup dA ℂ)).prob_le_one
  teleport_eq := by
    simpa [bellTeleportationOfUnitary] using (bellTeleportationOfUnitary (1 : Matrix.unitaryGroup dA
        ℂ)).teleport_eq
@[simp] theorem bellTeleportation_povmElem (dA : Type*) [Fintype dA] [DecidableEq dA] [Nonempty dA]
    : (bellTeleportation dA).povmElem = bellState dA := rfl
@[simp] theorem bellTeleportation_state (dA : Type*) [Fintype dA] [DecidableEq dA] [Nonempty dA] :
    (bellTeleportation dA).state = bellState dA := rfl
@[simp] theorem bellTeleportation_prob (dA : Type*) [Fintype dA] [DecidableEq dA] [Nonempty dA] :
    (bellTeleportation dA).prob = 1 / (Fintype.card dA : ℝ) ^ 2 := rfl
/-- **Lemma 22**: input-state independence of $p(\rho)$. -/
theorem teleportProb_eq_of_forall_isDensityMatrix {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] {E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ} {φ_BC : CStarMatrix (dB × dA) (dB × dA)
    ℂ} {p : CStarMatrix dA dA ℂ → ℂ} (hp : ∀ ρ, IsDensityMatrix ρ → teleportOutput E_AB φ_BC ρ = p ρ
    • ρ) {ρ ρ' : CStarMatrix dA dA ℂ} (hρ : IsDensityMatrix ρ) (hρ' : IsDensityMatrix ρ') : p ρ = p
    ρ' := by
  by_cases hEq : ρ = ρ'
  · exact congrArg p hEq
  · have hquad (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (((t : ℂ) * (1 - (t : ℂ))) * (p ρ - p ρ')) •
      (ρ - ρ') = 0 := by
      let σ : CStarMatrix dA dA ℂ := (t : ℂ) • ρ + ((1 - t : ℝ) : ℂ) • ρ'
      have hσ : IsDensityMatrix σ := (isDensityMatrix_iff σ).mpr ⟨add_nonneg (smul_ofReal_nonneg ht0
          hρ.nonneg) (smul_ofReal_nonneg (sub_nonneg.mpr ht1) hρ'.nonneg), by
            rw [trace_add, trace_smul, trace_smul, hρ.trace_eq_one, hρ'.trace_eq_one]; simp⟩
      have hmix : p σ • σ = ((t : ℂ) * p ρ) • ρ + (((1 - t : ℝ) : ℂ) * p ρ') • ρ' := by
        have h := (hp σ hσ).symm
        rwa [← teleportOutputLinearMap_apply, map_add, map_smul, map_smul,
            teleportOutputLinearMap_apply, hp ρ hρ, teleportOutputLinearMap_apply, hp ρ' hρ',
            smul_smul, smul_smul] at h
      have hpσ : p σ = (t : ℂ) * p ρ + ((1 - t : ℝ) : ℂ) * p ρ' := by
        have htr := congrArg trace hmix
        simpa [hσ.trace_eq_one, hρ.trace_eq_one, hρ'.trace_eq_one] using htr
      rw [hpσ] at hmix; ext i j; have hij := congrArg (fun M ↦ M i j) hmix
      simp only [σ, CStarMatrix.add_apply, CStarMatrix.sub_apply, CStarMatrix.smul_apply,
          CStarMatrix.zero_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one] at hij ⊢
      linear_combination -hij
    have hhalf := hquad (1 / 2) (by norm_num) (by norm_num)
    obtain ⟨i, j, hij_ne⟩ : ∃ i j : dA, (ρ - ρ') i j ≠ 0 := by
      by_contra! hall; exact sub_ne_zero.mpr hEq (CStarMatrix.ext hall)
    have hij := congrArg (fun M ↦ M i j) hhalf
    simp only [CStarMatrix.smul_apply, CStarMatrix.zero_apply, smul_eq_mul] at hij
    have hq : ((1 / 2 : ℝ) : ℂ) * (1 - ((1 / 2 : ℝ) : ℂ)) ≠ 0 := by norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hij).resolve_right hij_ne)).resolve_left
        hq)
/-- Real-valued specialization of **Lemma 22**. -/
theorem teleportProb_real_eq_of_forall_isDensityMatrix {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] {E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ} {φ_BC : CStarMatrix (dB × dA) (dB × dA)
    ℂ} {p : CStarMatrix dA dA ℂ → ℝ} (hp : ∀ ρ, IsDensityMatrix ρ → teleportOutput E_AB φ_BC ρ = (p
    ρ : ℂ) • ρ) {ρ ρ' : CStarMatrix dA dA ℂ} (hρ : IsDensityMatrix ρ) (hρ' : IsDensityMatrix ρ') : p
    ρ = p ρ' := Complex.ofReal_injective (teleportProb_eq_of_forall_isDensityMatrix (p := fun σ ↦ (p
    σ : ℂ)) hp hρ hρ')
/-- An indexed family `u : n → n → ℂ` forms an *orthonormal basis* of $\mathbb{C}^n$. -/
def IsOrthonormalBasis {n : Type*} [Fintype n] [DecidableEq n] (u : n → n → ℂ) : Prop := (∀ k l : n,
    ∑ i : n, star (u k i) * u l i = if k = l then 1 else 0) ∧ ∀ i j : n, ∑ k : n, u k i * star (u k
    j) = if i = j then 1 else 0
end Papers.arxiv_2502_04168
