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
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Self-Testing of Post-Selected Teleportation and Maximal Success Probability

Formalizes Appendix A Lemmas 23 and 24 (maximal teleportation
probability $1 / d_A^2$) of `arXiv:2502.04168v1` under standard Lean axioms. Source
discrepancies: none.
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
section SelfTestingAndMaxProb
private lemma isOrthonormalBasis_of_unitary {n : Type*} [Fintype n] [DecidableEq n] (U :
    Matrix.unitaryGroup n ℂ) : IsOrthonormalBasis (fun k i ↦ (U : Matrix n n ℂ) i k) := by
  let M : Matrix n n ℂ := U; refine ⟨fun k l ↦ ?_, fun i j ↦ ?_⟩
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun X ↦ X k l)
      (Unitary.star_mul_self_of_mem U.2)
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (fun X ↦ X i j)
      (Unitary.mul_star_self_of_mem U.2)
private lemma isOrthonormalBasis_of_orthonormalBasis {n : Type*} [Fintype n] [DecidableEq n] (b :
    OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) : IsOrthonormalBasis (fun k i ↦ (b k).ofLp i) := by
  refine ⟨fun k l ↦ ?_, fun i j ↦ ?_⟩
  · have hkl : ⟪b k, b l⟫_ℂ = if k = l then 1 else 0 := by
      by_cases hEq : k = l
      · subst hEq; simp [b.orthonormal.1 k]
      · simp [hEq, b.orthonormal.2 hEq]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hkl; simpa [dotProduct, mul_comm] using hkl
  · let x : EuclideanSpace ℂ n := WithLp.toLp 2 (Pi.single j (1 : ℂ))
    have hrepr := congrArg (fun y : EuclideanSpace ℂ n ↦ y.ofLp i) (b.sum_repr' x)
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, x,
        Pi.single_apply] at hrepr
    have hinner (k : n) : ⟪b k, WithLp.toLp 2 (Pi.single j (1 : ℂ))⟫_ℂ = star ((b k).ofLp j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      rw [sum_univ_eq_single j _ fun l hl ↦ by simp [Pi.single_eq_of_ne hl]]; simp
    simp_rw [hinner] at hrepr
    have hcomm : (∑ k, (b k).ofLp i * star ((b k).ofLp j)) = ∑ k, star ((b k).ofLp j) * (b k).ofLp i
        := sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, hrepr]
/-- Schmidt purification vector $|\varphi\rangle_{BB'C} = \sum_k \varphi_k |k\rangle_{BB'} \otimes
|k\rangle_C$ on `dB' × (dB × dA)`. -/
def selfTestStateVec {dA dB dB' : Type*} [Fintype dA] (φ_coeff : dA → ℝ) (uA : dA → dA → ℂ) (uBB' :
    (dB × dB') → (dB × dB') → ℂ) (ι : dA ↪ dB × dB') : dB' × (dB × dA) → ℂ := fun p ↦ ∑ k : dA,
    (φ_coeff k : ℂ) * uBB' (ι k) (p.2.1, p.1) * uA k p.2.2
/-- Subnormalized self-testing effect vector $|E\rangle_{ABB'} = \sqrt{p_{\mathrm{tp}}} \sum_k
\varphi_k^{-1} |k\rangle_A \otimes |k\rangle_{BB'}$. -/
def selfTestPovmVec {dA dB dB' : Type*} [Fintype dA] (p_tp : ℝ) (φ_coeff : dA → ℝ) (uA : dA → dA →
    ℂ) (uBB' : (dB × dB') → (dB × dB') → ℂ) (ι : dA ↪ dB × dB') : dA × (dB × dB') → ℂ := fun p ↦
    ((Real.sqrt p_tp : ℝ) : ℂ) * ∑ k : dA, ((1 / φ_coeff k : ℝ) : ℂ) * uA k p.1 * uBB' (ι k) p.2
/-- Orthogonal projector $\Pi_{BB'} = \sum_{k=1}^{d_A} |k\rangle\langle k|_{BB'}$. -/
def selfTestProj {dA dB dB' : Type*} [Fintype dA] (uBB' : (dB × dB') → (dB × dB') → ℂ) (ι : dA ↪ dB
    × dB') : CStarMatrix (dB × dB') (dB × dB') ℂ := ∑ k : dA, pureState (uBB' (ι k))
/-- Left identity amplification $I_A \otimes P$ on `m × n`. -/
def amplifyLeftOne {m n : Type*} [DecidableEq m] (P : CStarMatrix n n ℂ) :
    CStarMatrix (m × n) (m × n) ℂ := ofMatrix ((1 : Matrix m m ℂ) ⊗ₖ ofMatrix.symm P)
@[simp] theorem amplifyLeftOne_apply {m n : Type*} [DecidableEq m] (P : CStarMatrix n n ℂ)
    (p q : m × n) : amplifyLeftOne P p q = if p.1 = q.1 then P p.2 q.2 else 0 := by
  simp [amplifyLeftOne, Matrix.one_apply]
/-- Right identity amplification $E_{AB} \otimes I_{B'}$ reindexed to `m × (n × k)`. -/
def amplifyRightOne {m n k : Type*} [DecidableEq k] (E : CStarMatrix (m × n) (m × n) ℂ) :
    CStarMatrix (m × (n × k)) (m × (n × k)) ℂ := ofMatrix
    (Matrix.reindex (Equiv.prodAssoc m n k) (Equiv.prodAssoc m n k) (ofMatrix.symm E ⊗ₖ (1 : Matrix
    k k ℂ)))
@[simp] theorem amplifyRightOne_apply {m n k : Type*} [DecidableEq k]
    (E : CStarMatrix (m × n) (m × n) ℂ) (p q : m × (n × k)) : amplifyRightOne E p q
    = if p.2.2 = q.2.2 then E (p.1, p.2.1) (q.1, q.2.1) else 0 := by
  change (ofMatrix.symm E ⊗ₖ (1 : Matrix k k ℂ)) ((p.1, p.2.1), p.2.2) ((q.1, q.2.1), q.2.2) = _
  simp [Matrix.one_apply]
private lemma card_le_of_teleportOutput {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    {E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ} {φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ} {p_tp : ℝ}
    (hp : p_tp ≠ 0) (htele : ∀ X : CStarMatrix dA dA ℂ, teleportOutput E_AB φ_BC X = (p_tp : ℂ) • X)
    : Fintype.card dA ≤ Fintype.card dB := by
  let O : Matrix dA dA ℂ →ₗ[ℂ] Matrix dB dB ℂ := ⟨⟨fun X ↦ Matrix.of fun b b' ↦ ∑ a : dA, ∑ a' : dA,
      E_AB (a, b) (a', b') * X a' a, fun _ _ ↦ by ext; simp [mul_add, sum_add_distrib]⟩, fun _ _ ↦
      by
        ext; simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.of_apply, mul_sum]
        exact sum_congr₂ fun _ _ ↦ by ring⟩
  let R (Y : Matrix dB dB ℂ) : Matrix dA dA ℂ := Matrix.of fun c c' ↦ ∑ b : dB, ∑ b' : dB, Y b b' *
      φ_BC (b', c) (b, c')
  have hRO (X : Matrix dA dA ℂ) : R (O X) = (p_tp : ℂ) • X := by
    ext c c'
    have hc : (∑ a : dA, ∑ b : dB, ∑ a' : dA, ∑ b' : dB, E_AB (a, b) (a', b') * X a' a * φ_BC (b',
        c) (b, c')) = ((p_tp : ℂ) • X) c c' := by
      simpa [teleportOutput_apply] using congrArg (fun M ↦ M c c') (htele (ofMatrix X))
    rw [← hc]
    change (∑ b : dB, ∑ b' : dB, (∑ a : dA, ∑ a' : dA, E_AB (a, b) (a', b') * X a' a) * φ_BC (b', c)
        (b, c')) = _
    simp only [sum_mul]; rw [sum2_comm]; exact sum_congr rfl fun _ _ ↦ sum_comm
  have hO_inj : Function.Injective O := fun X Y hXY ↦ smul_right_injective (Matrix dA dA ℂ)
      (Complex.ofReal_ne_zero.mpr hp) (by
      change (p_tp : ℂ) • X = (p_tp : ℂ) • Y; rw [← hRO X, hXY, hRO Y])
  have hle := LinearMap.finrank_le_finrank_of_injective hO_inj
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one] at hle
  exact Nat.mul_self_le_mul_self_iff.mp hle
private lemma mul_amplifyLeftOne_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A :
    CStarMatrix (m × n) (m × n) ℂ) (Q : CStarMatrix n n ℂ) (a a' : m) (p q : n) : ((A *
    amplifyLeftOne Q : CStarMatrix (m × n) (m × n) ℂ) (a, p) (a', q)) = ∑ r : n, A (a, p) (a', r) *
    Q r q := by
  rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, sum_univ_eq_single a' _ fun _ hx ↦ sum_eq_zero
      fun _ _ ↦ by simp [hx]]; simp
private lemma amplifyLeftOne_mul_apply {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (Q :
    CStarMatrix n n ℂ) (A : CStarMatrix (m × n) (m × n) ℂ) (a a' : m) (p q : n) : ((amplifyLeftOne Q
    * A : CStarMatrix (m × n) (m × n) ℂ) (a, p) (a', q)) = ∑ r : n, Q p r * A (a, r) (a', q) := by
  rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, sum_univ_eq_single a _ fun _ hx ↦ sum_eq_zero
      fun _ _ ↦ by simp [Ne.symm hx]]; simp
private lemma selfTestProj_fix {dA dB dB' : Type*} [Fintype dA] [Fintype dB] [DecidableEq dB]
    [Fintype dB'] [DecidableEq dB'] {φ_coeff : dA → ℝ} {uA : dA → dA → ℂ} {uBB' : (dB × dB') → (dB ×
    dB') → ℂ} {ι : dA ↪ dB × dB'} (huBB' : IsOrthonormalBasis uBB') (p : dB × dB') (x : dA) : (∑ q :
    dB × dB', selfTestProj uBB' ι p q * selfTestStateVec φ_coeff uA uBB' ι (q.2, q.1, x)) =
    selfTestStateVec φ_coeff uA uBB' ι (p.2, p.1, x) := by
  classical
  simp only [selfTestProj, CStarMatrix.sum_apply, pureState_apply, selfTestStateVec, Prod.mk.eta]
  simp_rw [sum_mul]; simp_rw [mul_sum]; rw [sum12_comm]; refine sum_congr rfl fun m _ ↦ ?_
  have step (k : dA) : (∑ q : dB × dB', uBB' (ι m) p * star (uBB' (ι m) q) * ((φ_coeff k : ℂ) * uBB'
      (ι k) q * uA k x)) = (φ_coeff k : ℂ) * uBB' (ι m) p * uA k x * ∑ q : dB × dB', star (uBB' (ι
      m) q) * uBB' (ι k) q := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [step, huBB'.1, ι.injective.eq_iff]
  rw [sum_univ_eq_single m _ fun _ hk ↦ by simp [Ne.symm hk]]; simp
private abbrev selfTestCompressedPovm {dA dB dB' : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB]
    [Fintype dB'] [DecidableEq dB'] (E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ) (uBB' : (dB × dB') →
    (dB × dB') → ℂ) (ι : dA ↪ dB × dB') : CStarMatrix (dA × (dB × dB')) (dA × (dB × dB')) ℂ :=
    amplifyLeftOne (selfTestProj uBB' ι) * amplifyRightOne E_AB * amplifyLeftOne (selfTestProj uBB'
    ι)
private lemma teleportOutput_selfTest_compression {dA dB dB' : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dB'] [DecidableEq dB'] {E_AB : CStarMatrix (dA × dB) (dA
    × dB) ℂ} {φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ} {φ_coeff : dA → ℝ} {uA : dA → dA → ℂ} {uBB'
    : (dB × dB') → (dB × dB') → ℂ} {ι : dA ↪ dB × dB'} (huBB' : IsOrthonormalBasis uBB') (hφ_eq :
    φ_BC = partialTraceLeftCP dB' (dB × dA) (pureState (selfTestStateVec φ_coeff uA uBB' ι))) (X :
    CStarMatrix dA dA ℂ) (c c' : dA) : teleportOutput E_AB φ_BC X c c' = ∑ a : dA, ∑ p : dB × dB', ∑
    a' : dA, ∑ q : dB × dB', selfTestCompressedPovm E_AB uBB' ι (a, p) (a', q) * X a' a *
    selfTestStateVec φ_coeff uA uBB' ι (q.2, q.1, c) * star (selfTestStateVec φ_coeff uA uBB' ι
    (p.2, p.1, c')) := by
  let ψ (p : dB × dB') (x : dA) : ℂ := selfTestStateVec φ_coeff uA uBB' ι (p.2, p.1, x)
  let proj := selfTestProj uBB' ι
  let ER : CStarMatrix (dA × (dB × dB')) (dA × (dB × dB')) ℂ := amplifyRightOne E_AB
  have hproj_fix (p : dB × dB') (x : dA) : (∑ q : dB × dB', proj p q * ψ q x) = ψ p x :=
      selfTestProj_fix huBB' p x
  have hproj_fix_star (p : dB × dB') (x : dA) : (∑ p' : dB × dB', star (ψ p' x) * proj p' p) = star
      (ψ p x) := by
    have h := congrArg star (hproj_fix p x); rw [star_sum] at h
    refine (sum_congr rfl fun p' _ ↦ ?_).trans h; have hs : proj p' p = star (proj p p') := by
      simp [proj, selfTestProj, CStarMatrix.sum_apply, star_sum, star_mul]
    rw [hs, star_mul, mul_comm]
  have hmul_entry (a a' : dA) (p' q' : dB × dB') : selfTestCompressedPovm E_AB uBB' ι (a, p') (a',
      q') = ∑ p : dB × dB', ∑ q : dB × dB', proj p' p * ER (a, p) (a', q) * proj q q' := by
    rw [selfTestCompressedPovm, mul_amplifyLeftOne_apply]
    simp_rw [amplifyLeftOne_mul_apply, sum_mul]; exact sum_comm
  change teleportOutput E_AB φ_BC X c c' = ∑ a, ∑ p', ∑ a', ∑ q', selfTestCompressedPovm E_AB uBB' ι
      (a, p') (a', q') * X a' a * ψ q' c * star (ψ p' c')
  simp_rw [hmul_entry]
  have hrhs_collapse (a a' : dA) : (∑ p' : dB × dB', ∑ q' : dB × dB', (∑ p, ∑ q, proj p' p * ER (a,
      p) (a', q) * proj q q') * X a' a * ψ q' c * star (ψ p' c')) = ∑ b : dB, ∑ b' : dB, E_AB (a, b)
      (a', b') * X a' a * φ_BC (b', c) (b, c') := by
    trans ∑ p, ∑ q, ER (a, p) (a', q) * X a' a * (∑ q', proj q q' * ψ q' c) * (∑ p', star (ψ p' c')
        * proj p' p)
    · simp_rw [sum_mul]; rw [sum2_comm]; refine sum_congr₂ fun p q ↦ ?_
      rw [← sum_mul_sum_eq_double (ER (a, p) (a', q) * X a' a) (fun q' ↦ proj q q' * ψ q' c) (fun p'
          ↦ star (ψ p' c') * proj p' p), sum_comm]
      exact sum_congr₂ fun _ _ ↦ by ring
    · simp_rw [hproj_fix, hproj_fix_star, Fintype.sum_prod_type, ER, amplifyRightOne_apply]
      refine sum_congr rfl fun b _ ↦ ?_; rw [sum_comm]; refine sum_congr rfl fun b' _ ↦ ?_
      rw [hφ_eq, partialTraceLeftCP_apply]; simp only [pureState_apply, mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [sum_univ_eq_single s _ fun _ hs' ↦ by simp [Ne.symm hs']]; simp [ψ, mul_assoc]
  rw [teleportOutput_apply]; refine sum_congr rfl fun a _ ↦ ?_
  calc (∑ b, ∑ a', ∑ b', E_AB (a, b) (a', b') * X a' a * φ_BC (b', c) (b, c')) = ∑ a', ∑ b, ∑ b',
      E_AB (a, b) (a', b') * X a' a * φ_BC (b', c) (b, c') := sum_comm
    _ = ∑ a', ∑ p', ∑ q', (∑ p, ∑ q, proj p' p * ER (a, p) (a', q) * proj q q') * X a' a * ψ q' c *
      star (ψ p' c') := sum_congr rfl fun a' _ ↦ (hrhs_collapse a a').symm
    _ = _ := sum_comm
private lemma selfTest_schmidt_purification.{u, v} {dA : Type u} {dB : Type v} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB] {E_AB : CStarMatrix
    (dA × dB) (dA × dB) ℂ} (hE : IsPOVMElement E_AB) {φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ} (hφ
    : IsDensityMatrix φ_BC) {p_tp : ℝ} (hp : 0 < p_tp) (htele : ∀ ρ : CStarMatrix dA dA ℂ,
    IsDensityMatrix ρ → teleportOutput E_AB φ_BC ρ = (p_tp : ℂ) • ρ) : ∃ (φ_coeff : dA → ℝ) (uA : dA
    → dA → ℂ) (uBB' : (dB × (dA × dB)) → (dB × (dA × dB)) → ℂ) (ι : dA ↪ dB × (dA × dB)), (∀ k,
    φ_coeff k ≠ 0) ∧ (∑ k, φ_coeff k ^ 2 = 1) ∧ IsOrthonormalBasis uA ∧ IsOrthonormalBasis uBB' ∧
    φ_BC = partialTraceLeftCP (dA × dB) (dB × dA) (pureState (selfTestStateVec φ_coeff uA uBB' ι))
    := by
  let dB' : Type (max u v) := dA × dB; let Mφ := ofMatrix.symm φ_BC
  have hMφ_psd : Mφ.PosSemidef := nonneg_iff_posSemidef.mp hφ.nonneg; let hMφ_herm := hMφ_psd.1
  let Uφ : Matrix (dB × dA) (dB × dA) ℂ := hMφ_herm.eigenvectorUnitary
  let ψ : dB' × (dB × dA) → ℂ := fun p ↦ ((Real.sqrt (hMφ_herm.eigenvalues (p.1.2, p.1.1)) : ℝ) : ℂ)
      * Uφ p.2 (p.1.2, p.1.1)
  have hψ_ptrace : φ_BC = partialTraceLeftCP dB' (dB × dA) (pureState ψ) := by
    ext bc bc'; rw [partialTraceLeftCP_apply]
    change Mφ bc bc' = ∑ r : dA × dB, ψ (r, bc) * star (ψ (r, bc'))
    rw [← (Equiv.prodComm dA dB).symm.sum_comp, hMφ_herm.apply_eq_sum_eigenvalues bc bc']
    refine sum_congr rfl fun s _ ↦ ?_; have hsq := real_sqrt_mul_star (hMφ_psd.eigenvalues_nonneg s)
    change (hMφ_herm.eigenvalues s : ℂ) * Uφ bc s * star (Uφ bc' s) = (((Real.sqrt
        (hMφ_herm.eigenvalues s) : ℝ) : ℂ) * Uφ bc s) * star (((Real.sqrt (hMφ_herm.eigenvalues s) :
        ℝ) : ℂ) * Uφ bc' s)
    rw [star_mul, ← hsq]; ring
  let φ_C := partialTraceLeftCP dB dA φ_BC
  have hφC_psd : (ofMatrix.symm φ_C).PosSemidef := nonneg_iff_posSemidef.mp (_root_.map_nonneg
      (partialTraceLeftCP dB dA) hφ.nonneg)
  let hφC_herm := hφC_psd.1
  let uA : dA → dA → ℂ := fun k c ↦ (hφC_herm.eigenvectorUnitary : Matrix dA dA ℂ) c k
  have huA : IsOrthonormalBasis uA := isOrthonormalBasis_of_unitary hφC_herm.eigenvectorUnitary
  have hφC_spec (c c' : dA) : φ_C c c' = ∑ k : dA, (hφC_herm.eigenvalues k : ℂ) * uA k c * star (uA
      k c') := hφC_herm.apply_eq_sum_eigenvalues c c'
  have hφC_ψ (c c' : dA) : φ_C c c' = ∑ p : dB × dB', ψ (p.2, p.1, c) * star (ψ (p.2, p.1, c'))
      := by
    rw [show φ_C c c' = ∑ b : dB, φ_BC (b, c) (b, c') from partialTraceLeftCP_apply _ _ _ _ _,
        hψ_ptrace, Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ ↦ partialTraceLeftCP_apply _ _ _ _ _
  have htele_one (ρ : CStarMatrix dA dA ℂ) (hρ : IsDensityMatrix ρ) : teleportOutput 1 φ_BC ρ = φ_C
      := by
    ext c c'; rw [teleportOutput_apply, show φ_C c c' = ∑ b : dB, φ_BC (b, c) (b, c') from
        partialTraceLeftCP_apply _ _ _ _ _]
    trans (∑ a : dA, ρ a a) * ∑ b : dB, φ_BC (b, c) (b, c')
    · rw [sum_mul]; refine sum_congr rfl fun a _ ↦ ?_; rw [mul_sum]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [sum_univ_eq_single a _ fun _ ha' ↦ sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha'],
          sum_univ_eq_single b _ fun _ hb' ↦ by simp [Ne.symm hb']]; simp
    · rw [show ∑ a : dA, ρ a a = trace ρ from rfl, hρ.trace_eq_one, one_mul]
  have heig_pos (k : dA) : p_tp ≤ hφC_herm.eigenvalues k := by
    let ρk := pureState (uA k)
    have hρk : IsDensityMatrix ρk := isDensityMatrix_pureState (by simpa [mul_comm] using huA.1 k k)
    have hdiff_nn : 0 ≤ φ_C - (p_tp : ℂ) • ρk := by
      suffices φ_C - (p_tp : ℂ) • ρk = teleportOutput (1 - E_AB) φ_BC ρk from this ▸
          teleportOutput_nonneg (sub_nonneg.mpr hE.2) hφ.nonneg hρk.nonneg
      rw [← htele_one ρk hρk, ← htele ρk hρk]; ext
      simp only [CStarMatrix.sub_apply, teleportOutput_apply, sub_mul, sum_sub_distrib]
    have hq := (nonneg_iff_forall_sum_nonneg.mp hdiff_nn) (uA k)
    have hq1 : (∑ i : dA, ∑ j : dA, star (uA k i) * φ_C i j * uA k j) = (hφC_herm.eigenvalues k : ℂ)
        := by
      simp_rw [hφC_spec, mul_sum, sum_mul]; rw [← sum12_comm fun m i j ↦ _]
      trans ∑ m, (hφC_herm.eigenvalues m : ℂ) * (∑ i, star (uA k i) * uA m i) * ∑ j, star (uA m j) *
          uA k j
      · refine sum_congr rfl fun m _ ↦ ?_
        rw [← sum_mul_sum_eq_double (hφC_herm.eigenvalues m : ℂ) (fun i ↦ star (uA k i) * uA m i)
            (fun j ↦ star (uA m j) * uA k j)]
        exact sum_congr₂ fun _ _ ↦ by ring
      · simp_rw [huA.1]; rw [sum_univ_eq_single k _ fun _ hm ↦ by simp [Ne.symm hm]]; simp
    have hq2 : (∑ i : dA, ∑ j : dA, star (uA k i) * ((p_tp : ℂ) • ρk) i j * uA k j) = (p_tp : ℂ)
        := by
      trans (p_tp : ℂ) * (∑ i, star (uA k i) * uA k i) * ∑ j, star (uA k j) * uA k j
      · rw [← sum_mul_sum_eq_double (p_tp : ℂ) (fun i ↦ star (uA k i) * uA k i) (fun j ↦ star (uA k
          j) * uA k j)]
        exact sum_congr₂ fun _ _ ↦ by
          simp only [CStarMatrix.smul_apply, ρk, pureState_apply, smul_eq_mul]; ring
      · rw [huA.1 k k]; simp
    have hq' : (0 : ℂ) ≤ ((hφC_herm.eigenvalues k - p_tp : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub]
      simpa only [CStarMatrix.sub_apply, mul_sub, sub_mul, sum_sub_distrib, hq1, hq2] using hq
    exact sub_nonneg.mp (ofReal_nonneg_iff.mp hq')
  let φ_coeff : dA → ℝ := fun k ↦ Real.sqrt (hφC_herm.eigenvalues k)
  have hφ_ne (k : dA) : φ_coeff k ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le hp (heig_pos k))).ne'
  have hφ_sum_sq : ∑ k : dA, φ_coeff k ^ 2 = 1 := by
    simp_rw [show ∀ k, φ_coeff k ^ 2 = hφC_herm.eigenvalues k from fun k ↦ Real.sq_sqrt
        (hφC_psd.eigenvalues_nonneg k)]
    have htr := hφC_herm.trace_pow_eq_sum_eigenvalues_pow 1
    have htr1 : (ofMatrix.symm φ_C ^ 1).trace = 1 := by
      rw [pow_one]; exact (trace_partialTraceLeftCP dB dA φ_BC).trans hφ.trace_eq_one
    rw [htr1] at htr; exact Complex.ofReal_injective (by simpa using htr.symm)
  let ic (k : dA) : ℂ := ((φ_coeff k : ℂ))⁻¹
  let z : dA → (dB × dB') → ℂ := fun k p ↦ ic k * ∑ c : dA, ψ (p.2, p.1, c) * star (uA k c)
  have hz_orth (k l : dA) : (∑ p : dB × dB', star (z k p) * z l p) = if k = l then 1 else 0 := by
    have hstar_z (p : dB × dB') : star (z k p) = ic k * ∑ c : dA, uA k c * star (ψ (p.2, p.1, c))
        := by
      simp only [z, ic, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, map_sum,
          map_mul, Complex.conj_conj]
      rw [mul_comm]; congr 1; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    trans ic k * ic l * ∑ c : dA, ∑ c' : dA, uA k c * star (uA l c') * φ_C c' c
    · have hpz (p : dB × dB') : star (z k p) * z l p = ∑ c : dA, ∑ c' : dA, ic k * ic l * uA k c *
        star (uA l c') * (ψ (p.2, p.1, c') * star (ψ (p.2, p.1, c))) := by
        rw [hstar_z p]; change (ic k * ∑ c, uA k c * star (ψ (p.2, p.1, c))) * (ic l * ∑ c', ψ (p.2,
            p.1, c') * star (uA l c')) = _
        simp_rw [mul_sum, sum_mul]; rw [sum_comm]; exact sum_congr₂ fun _ _ ↦ by ring
      simp_rw [hpz]; rw [sum12_comm, mul_sum]; refine sum_congr rfl fun c _ ↦ ?_
      rw [mul_sum]; refine sum_congr rfl fun c' _ ↦ ?_
      rw [hφC_ψ, mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    · trans ic k * ic l * ∑ m : dA, (hφC_herm.eigenvalues m : ℂ) * (∑ c, star (uA m c) * uA k c) *
        (∑ c', star (uA l c') * uA m c')
      · congr 1; simp_rw [hφC_spec]; simp only [mul_sum, sum_mul]
        rw [← sum12_comm fun m c c' ↦ _]; refine sum_congr rfl fun _ _ ↦ ?_
        rw [sum_comm]; exact sum_congr₂ fun _ _ ↦ by ring
      · simp_rw [huA.1]; rw [sum_univ_eq_single k _ fun _ hm ↦ by simp [hm]]
        by_cases hkl : k = l
        · subst hkl; simp only [ic, ↓reduceIte, mul_one]
          have hsq : (hφC_herm.eigenvalues k : ℂ) = (φ_coeff k : ℂ) * (φ_coeff k : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hφC_psd.eigenvalues_nonneg k)]
          have hcne : (φ_coeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ_ne k)
          rw [hsq]; field_simp [hcne]
        · simp [Ne.symm hkl, hkl]
  have hz_rec (p : dB × dB') (c : dA) : (∑ k : dA, (φ_coeff k : ℂ) * z k p * uA k c) = ψ (p.2, p.1,
      c) := by
    have hterm (k : dA) : (φ_coeff k : ℂ) * z k p * uA k c = ∑ c' : dA, ψ (p.2, p.1, c') * (uA k c *
        star (uA k c')) := by
      simp only [z, ic, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hφ_ne k)), sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hterm]; rw [sum_comm]; simp_rw [← mul_sum, huA.2]
    rw [sum_univ_eq_single c _ fun _ hc' ↦ by simp [Ne.symm hc']]; simp
  let b₀ : dB := Classical.arbitrary dB
  let ι : dA ↪ dB × dB' := ⟨fun a ↦ (b₀, (a, b₀)), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).1⟩
  let v : dB × dB' → EuclideanSpace ℂ (dB × dB') := fun p ↦ if hp_mem : p ∈ Set.range ι then
      WithLp.toLp 2 (z hp_mem.choose) else 0
  have hv_apply (k : dA) : v (ι k) = WithLp.toLp 2 (z k) := by
    have hmem : ι k ∈ Set.range ι := ⟨k, rfl⟩
    rw [show v (ι k) = WithLp.toLp 2 (z hmem.choose) from dite_eq_left hmem, ι.injective
        hmem.choose_spec]
  have hv_orth : Orthonormal ℂ ((Set.range ι).domRestrict v) := by
    rw [orthonormal_iff_ite]; rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩
    have hinner : ⟪(Set.range ι).domRestrict v ⟨ι k, ⟨k, rfl⟩⟩, (Set.range ι).domRestrict v ⟨ι l,
        ⟨l, rfl⟩⟩⟫_ℂ = ∑ p, star (z k p) * z l p := by
      rw [Set.domRestrict_apply, Set.domRestrict_apply, hv_apply, hv_apply,
          EuclideanSpace.inner_toLp_toLp, dotProduct]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, hz_orth k l]; by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, show (⟨ι k, ⟨k, rfl⟩⟩ : Set.range ι) ≠ ⟨ι l, ⟨l, rfl⟩⟩ from fun h ↦ hkl
        (ι.injective (congrArg Subtype.val h))]
  obtain ⟨bBB', hbBB'⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := dB × dB'))
  let uBB' : (dB × dB') → (dB × dB') → ℂ := fun p q ↦ (bBB' p).ofLp q
  have huBB'_ι (k : dA) : uBB' (ι k) = z k := by
    ext q
    have h1 := congrArg (fun y : EuclideanSpace ℂ (dB × dB') ↦ y.ofLp q) (hbBB' (ι k) ⟨k, rfl⟩)
    rw [hv_apply k] at h1; exact h1
  have hstate_vec : selfTestStateVec φ_coeff uA uBB' ι = ψ := by
    ext ⟨b', b, c⟩; simp only [selfTestStateVec, huBB'_ι]; exact hz_rec (b, b') c
  exact ⟨φ_coeff, uA, uBB', ι, hφ_ne, hφ_sum_sq, huA, isOrthonormalBasis_of_orthonormalBasis bBB',
      hstate_vec.symm ▸ hψ_ptrace⟩
section SelfTestHelpers
variable {dA dB dB' : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype
    dB'] [DecidableEq dB']
private lemma selfTest_proj_le_one {E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ} (hE : IsPOVMElement
    E_AB) {uBB' : (dB × dB') → (dB × dB') → ℂ} (huBB' : IsOrthonormalBasis uBB') (ι : dA ↪ dB × dB')
    : amplifyLeftOne (selfTestProj uBB' ι) * amplifyRightOne E_AB * amplifyLeftOne (selfTestProj
    uBB' ι) ≤ 1 := by
  let proj : CStarMatrix (dB × dB') (dB × dB') ℂ := selfTestProj uBB' ι
  let P : CStarMatrix (dA × (dB × dB')) (dA × (dB × dB')) ℂ := amplifyLeftOne proj
  let ER : CStarMatrix (dA × (dB × dB')) (dA × (dB × dB')) ℂ := amplifyRightOne E_AB
  have hproj_sa : star proj = proj := by
    ext; simp [proj, selfTestProj, star_apply, CStarMatrix.sum_apply, star_sum, star_mul]
  have hproj_idem : proj * proj = proj := by
    ext p q; simp only [CStarMatrix.mul_apply, proj, selfTestProj, CStarMatrix.sum_apply,
        pureState_apply]
    simp_rw [sum_mul]; simp_rw [mul_sum]; rw [sum12_comm]; refine sum_congr rfl fun k _ ↦ ?_
    have hstep (l : dA) : (∑ r, uBB' (ι k) p * star (uBB' (ι k) r) * (uBB' (ι l) r * star (uBB' (ι
        l) q))) = uBB' (ι k) p * star (uBB' (ι l) q) * ∑ r, star (uBB' (ι k) r) * uBB' (ι l) r := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hstep, huBB'.1, ι.injective.eq_iff]
    rw [sum_univ_eq_single k _ fun _ hl ↦ by simp [Ne.symm hl]]; simp
  have hP_sa : star P = P := by
    ext ⟨a, p⟩ ⟨a', q⟩; have h := congrArg (fun M ↦ M p q) hproj_sa; simp only [star_apply] at h ⊢
    by_cases ha : a' = a
    · subst ha; simp [P, h]
    · simp [P, ha, Ne.symm ha]
  have hP_idem : P * P = P := by
    ext ⟨a, p⟩ ⟨a', q⟩; have h1 := amplifyLeftOne_mul_apply proj (amplifyLeftOne proj) a a' p q
    change ((amplifyLeftOne proj * amplifyLeftOne proj : CStarMatrix (dA × (dB × dB')) (dA × (dB ×
        dB')) ℂ) (a, p) (a', q)) = amplifyLeftOne proj (a, p) (a', q)
    rw [h1]; by_cases ha : a = a'
    · subst ha; simpa [CStarMatrix.mul_apply] using congrArg (fun M ↦ M p q) hproj_idem
    · simp [ha]
  have hamp_one : amplifyRightOne (1 : CStarMatrix (dA × dB) (dA × dB) ℂ) = (1 : CStarMatrix (dA ×
      (dB × dB')) (dA × (dB × dB')) ℂ) := by
    ext ⟨a, b, s⟩ ⟨a', b', s'⟩
    by_cases hs : s = s' <;> simp [amplifyRightOne_apply, CStarMatrix.one_apply, hs]
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hE.2)
  have hamp_diff : P - P * ER * P = star (amplifyRightOne R * P) * (amplifyRightOne R * P) := by
    have hamp_sub : amplifyRightOne (1 : CStarMatrix (dA × dB) (dA × dB) ℂ) - ER = star
        (amplifyRightOne R) * amplifyRightOne R := by
      ext ⟨a, b, s⟩ ⟨a', b', s'⟩; rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
      have hcoll : (∑ x : dA, ∑ y : dB × dB', (star (amplifyRightOne R)) (a, b, s) (x, y) *
          amplifyRightOne R (x, y) (a', b', s')) = if s = s' then (star R * R) (a, b) (a', b') else
          0 := by
        simp only [Fintype.sum_prod_type, star_apply, amplifyRightOne_apply]; by_cases hs : s = s'
        · subst hs
          have h1 (x : dA) (y₁ : dB) : (∑ y₂ : dB', star (if y₂ = s then R (x, y₁) (a, b) else 0) *
              if y₂ = s then R (x, y₁) (a', b') else 0) = star (R (x, y₁) (a, b)) * R (x, y₁) (a',
              b') := by
            rw [sum_univ_eq_single s _ fun _ hy₂ ↦ by simp [hy₂]]; simp
          simp_rw [h1]; simp [CStarMatrix.mul_apply, Fintype.sum_prod_type, star_apply]
        · simp only [hs, ↓reduceIte]
          refine sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun y₂ _ ↦ ?_
          by_cases hy : y₂ = s
          · subst hy; simp [hs]
          · simp [hy]
      rw [hcoll, ← hR]; by_cases hs : s = s' <;> simp [ER, hs]
    calc P - P * ER * P = P * (1 : CStarMatrix (dA × (dB × dB')) _ ℂ) * P - P * ER * P := by
          rw [mul_one, hP_idem]
      _ = P * (amplifyRightOne 1 - ER) * P := by rw [hamp_one, mul_sub, sub_mul]
      _ = star P * (star (amplifyRightOne R) * amplifyRightOne R) * P := by rw [hP_sa, hamp_sub]
      _ = star (amplifyRightOne R * P) * (amplifyRightOne R * P) := by simp [mul_assoc]
  have h1P : 1 - P = star (1 - P) * (1 - P) := by
    rw [star_sub, star_one, hP_sa, sub_mul, one_mul, mul_sub, mul_one, hP_idem, sub_self, sub_zero]
  rw [← sub_nonneg, show 1 - P * ER * P = (1 - P) + (P - P * ER * P) by abel, h1P, hamp_diff]
  exact add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)
private lemma selfTest_basis_coeff_eq {E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ} {φ_BC : CStarMatrix
    (dB × dA) (dB × dA) ℂ} {p_tp : ℝ} {φ_coeff : dA → ℝ} (hφ_ne : ∀ k, φ_coeff k ≠ 0) {uA : dA → dA
    → ℂ} (huA : IsOrthonormalBasis uA) {uBB' : (dB × dB') → (dB × dB') → ℂ} (huBB' :
    IsOrthonormalBasis uBB') {ι : dA ↪ dB × dB'} (hφ_eq : φ_BC = partialTraceLeftCP dB' (dB × dA)
    (pureState (selfTestStateVec φ_coeff uA uBB' ι))) (hteleX : ∀ X : CStarMatrix dA dA ℂ,
    teleportOutput E_AB φ_BC X = (p_tp : ℂ) • X) (i j k l : dA) : (∑ a, ∑ p, ∑ a', ∑ q, star (uA i
    a) * star (uBB' (ι k) p) * selfTestCompressedPovm E_AB uBB' ι (a, p) (a', q) * uA j a' * uBB' (ι
    l) q) = if i = k ∧ j = l then (p_tp : ℂ) * ((φ_coeff k : ℂ))⁻¹ * ((φ_coeff l : ℂ))⁻¹ else 0
    := by
  let E_ABB' := selfTestCompressedPovm E_AB uBB' ι
  let α (n m : dA) : ℂ := ∑ a, ∑ p, ∑ a', ∑ q, star (uA i a) * star (uBB' (ι n) p) * E_ABB' (a, p)
      (a', q) * uA j a' * uBB' (ι m) q
  let Xji : CStarMatrix dA dA ℂ := ofMatrix (Matrix.of fun a' a ↦ uA j a' * star (uA i a))
  have hcomp (c c' : dA) : (∑ m : dA, ∑ n : dA, (φ_coeff m : ℂ) * (φ_coeff n : ℂ) * α n m * uA m c *
      star (uA n c')) = (p_tp : ℂ) * uA j c * star (uA i c') := by
    have h1 := congrArg (fun M ↦ M c c') (hteleX Xji)
    rw [teleportOutput_selfTest_compression huBB' hφ_eq Xji c c', CStarMatrix.smul_apply,
        smul_eq_mul] at h1
    change _ = (p_tp : ℂ) * (uA j c * star (uA i c')) at h1; rw [← mul_assoc] at h1; rw [← h1]; symm
    have hinner (a : dA) (p : dB × dB') (a' : dA) (q : dB × dB') : E_ABB' (a, p) (a', q) * Xji a' a
        * selfTestStateVec φ_coeff uA uBB' ι (q.2, q.1, c) * star (selfTestStateVec φ_coeff uA uBB'
        ι (p.2, p.1, c')) = ∑ m : dA, ∑ n : dA, (φ_coeff m : ℂ) * (φ_coeff n : ℂ) * (star (uA i a) *
        star (uBB' (ι n) p) * E_ABB' (a, p) (a', q) * uA j a' * uBB' (ι m) (q.1, q.2)) * uA m c *
        star (uA n c') := by
      simp only [selfTestStateVec, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Xji,
          ofMatrix_apply, Matrix.of_apply, mul_sum, sum_mul]
      rw [sum_comm]; exact sum_congr₂ fun _ _ ↦ by ring
    rw [sum_congr₄ hinner, sum42_comm]; exact sum_congr₂ fun _ _ ↦ by
      simp only [α, mul_sum, sum_mul]
  have hproj : (φ_coeff l : ℂ) * (φ_coeff k : ℂ) * α k l = if i = k ∧ j = l then (p_tp : ℂ) else 0
      := by
    calc (φ_coeff l : ℂ) * (φ_coeff k : ℂ) * α k l = ∑ c, ∑ c', star (uA l c) * uA k c' * ∑ m, ∑ n,
        (φ_coeff m : ℂ) * (φ_coeff n : ℂ) * α n m * uA m c * star (uA n c') := by
          symm; simp_rw [mul_sum]; rw [sum2_comm]
          have he2 (m n : dA) : (∑ c, ∑ c', star (uA l c) * uA k c' * ((φ_coeff m : ℂ) * (φ_coeff n
              : ℂ) * α n m * uA m c * star (uA n c'))) = (φ_coeff m : ℂ) * (φ_coeff n : ℂ) * α n m *
              (∑ c, star (uA l c) * uA m c) * (∑ c', star (uA n c') * uA k c') := by
            rw [← sum_mul_sum_eq_double ((φ_coeff m : ℂ) * (φ_coeff n : ℂ) * α n m) (fun c ↦ star
                (uA l c) * uA m c) (fun c' ↦ star (uA n c') * uA k c')]
            exact sum_congr₂ fun _ _ ↦ by ring
          simp_rw [he2, huA.1]
          rw [sum_univ_eq_single l _ fun _ hm ↦ sum_eq_zero fun _ _ ↦ by simp [Ne.symm hm],
              sum_univ_eq_single k _ fun _ hn ↦ by simp [hn]]; simp
      _ = (p_tp : ℂ) * (∑ c, star (uA l c) * uA j c) * ∑ c', star (uA i c') * uA k c' := by
          simp_rw [hcomp]
          rw [← sum_mul_sum_eq_double (p_tp : ℂ) (fun c ↦ star (uA l c) * uA j c) (fun c' ↦ star (uA
              i c') * uA k c')]
          exact sum_congr₂ fun _ _ ↦ by ring
      _ = if i = k ∧ j = l then (p_tp : ℂ) else 0 := by
          rw [huA.1 l j, huA.1 i k]
          by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]
  have hck : (φ_coeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ_ne k)
  have hcl : (φ_coeff l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ_ne l)
  change α k l = _; by_cases hcond : i = k ∧ j = l
  · rcases hcond with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte] at hproj ⊢
    calc α i j = ((φ_coeff j : ℂ) * (φ_coeff i : ℂ) * α i j) * ((φ_coeff i : ℂ))⁻¹ * ((φ_coeff j :
        ℂ))⁻¹ := by field_simp [hck, hcl]
      _ = (p_tp : ℂ) * ((φ_coeff i : ℂ))⁻¹ * ((φ_coeff j : ℂ))⁻¹ := by rw [hproj]
  · simp only [hcond, ↓reduceIte] at hproj ⊢
    exact (mul_eq_zero.mp hproj).resolve_left (mul_ne_zero hcl hck)
private lemma selfTest_solve_povm {E_AB : CStarMatrix (dA × dB) (dA × dB) ℂ} (hE : IsPOVMElement
    E_AB) {φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ} {p_tp : ℝ} (hp : 0 < p_tp) {φ_coeff : dA → ℝ}
    (hφ_ne : ∀ k, φ_coeff k ≠ 0) {uA : dA → dA → ℂ} (huA : IsOrthonormalBasis uA) {uBB' : (dB × dB')
    → (dB × dB') → ℂ} (huBB' : IsOrthonormalBasis uBB') {ι : dA ↪ dB × dB'} (hφ_eq : φ_BC =
    partialTraceLeftCP dB' (dB × dA) (pureState (selfTestStateVec φ_coeff uA uBB' ι))) (hteleX : ∀ X
    : CStarMatrix dA dA ℂ, teleportOutput E_AB φ_BC X = (p_tp : ℂ) • X) : amplifyLeftOne
    (selfTestProj uBB' ι) * amplifyRightOne E_AB * amplifyLeftOne (selfTestProj uBB' ι) = pureState
    (selfTestPovmVec p_tp φ_coeff uA uBB' ι) ∧ ∑ k : dA, 1 / φ_coeff k ^ 2 ≤ 1 / p_tp := by
  let proj := selfTestProj uBB' ι
  let ER : CStarMatrix (dA × (dB × dB')) (dA × (dB × dB')) ℂ := amplifyRightOne E_AB
  let ERP := ER * amplifyLeftOne proj; let PER := amplifyLeftOne proj * ER
  let E_ABB' := PER * amplifyLeftOne proj; let E_vec := selfTestPovmVec p_tp φ_coeff uA uBB' ι
  let α (i : dA) (r : dB × dB') (j : dA) (s : dB × dB') : ℂ := ∑ a : dA, ∑ p : dB × dB', ∑ a' : dA,
      ∑ q : dB × dB', star (uA i a) * star (uBB' r p) * E_ABB' (a, p) (a', q) * uA j a' * uBB' s q
  have horth_l {r : dB × dB'} (hr : r ∉ Set.range ι) (p' : dB × dB') : (∑ p : dB × dB', star (uBB' r
      p) * proj p p') = 0 := by
    simp only [proj, selfTestProj, CStarMatrix.sum_apply, pureState_apply, mul_sum]
    rw [sum_comm]; refine sum_eq_zero fun k _ ↦ ?_
    trans (∑ p, star (uBB' r p) * uBB' (ι k) p) * star (uBB' (ι k) p')
    · rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    · rw [huBB'.1 r (ι k)]; simp [show r ≠ ι k from fun h ↦ hr ⟨k, h.symm⟩]
  have horth_r {s : dB × dB'} (hs : s ∉ Set.range ι) (q' : dB × dB') : (∑ q : dB × dB', proj q' q *
      uBB' s q) = 0 := by
    have h := congrArg star (horth_l hs q'); rw [star_sum, star_zero] at h
    refine (sum_congr rfl fun q _ ↦ ?_).trans h; have hs_proj : proj q' q = star (proj q q') := by
      simp [proj, selfTestProj, CStarMatrix.sum_apply, star_sum, star_mul]
    rw [hs_proj, star_mul, star_star, mul_comm]
  have hα_out_left (i j : dA) (r s : dB × dB') (hr : r ∉ Set.range ι) : α i r j s = 0 := by
    have hE_left (a a' : dA) (q : dB × dB') : (∑ p : dB × dB', star (uBB' r p) * E_ABB' (a, p) (a',
        q)) = 0 := by
      have hmul_p (p : dB × dB') : E_ABB' (a, p) (a', q) = ∑ p', proj p p' * ERP (a, p') (a', q)
          := by
        rw [show E_ABB' = amplifyLeftOne proj * ERP from mul_assoc _ _ _]
        exact amplifyLeftOne_mul_apply proj ERP a a' p q
      simp_rw [hmul_p, mul_sum]; rw [sum_comm]; refine sum_eq_zero fun p' _ ↦ ?_
      trans (∑ p, star (uBB' r p) * proj p p') * ERP (a, p') (a', q)
      · rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
      · rw [horth_l hr p', zero_mul]
    simp only [α]; refine sum_eq_zero fun a _ ↦ ?_; rw [sum_comm]; refine sum_eq_zero fun a' _ ↦ ?_
    rw [sum_comm]; refine sum_eq_zero fun q _ ↦ ?_
    trans star (uA i a) * uA j a' * uBB' s q * ∑ p, star (uBB' r p) * E_ABB' (a, p) (a', q)
    · rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    · rw [hE_left a a' q, mul_zero]
  have hα_out_right (i j : dA) (r s : dB × dB') (hs : s ∉ Set.range ι) : α i r j s = 0 := by
    have hE_right (a a' : dA) (p : dB × dB') : (∑ q : dB × dB', E_ABB' (a, p) (a', q) * uBB' s q) =
        0 := by
      simp_rw [show ∀ q, E_ABB' (a, p) (a', q) = ∑ q', PER (a, p) (a', q') * proj q' q from
          mul_amplifyLeftOne_apply PER proj a a' p, sum_mul]
      rw [sum_comm]; refine sum_eq_zero fun q' _ ↦ ?_
      trans PER (a, p) (a', q') * ∑ q, proj q' q * uBB' s q
      · rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      · rw [horth_r hs q', mul_zero]
    simp only [α]; refine sum_eq_zero fun a _ ↦ sum_eq_zero fun p _ ↦ sum_eq_zero fun a' _ ↦ ?_
    trans star (uA i a) * star (uBB' r p) * uA j a' * ∑ q, E_ABB' (a, p) (a', q) * uBB' s q
    · rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    · rw [hE_right a a' p, mul_zero]
  have hα_all (i j : dA) (r s : dB × dB') : α i r j s = if r = ι i ∧ s = ι j then (p_tp : ℂ) *
      ((φ_coeff i : ℂ))⁻¹ * ((φ_coeff j : ℂ))⁻¹ else 0 := by
    by_cases hr : r ∈ Set.range ι
    · rcases hr with ⟨k, rfl⟩
      by_cases hs : s ∈ Set.range ι
      · rcases hs with ⟨l, rfl⟩
        dsimp only [α]; rw [selfTest_basis_coeff_eq hφ_ne huA huBB' hφ_eq hteleX i j k l]
        rcases eq_or_ne i k with rfl | hik
        · rcases eq_or_ne j l with rfl | hjl
          · simp
          · simp [hjl, Ne.symm hjl]
        · simp [hik, Ne.symm hik]
      · simp [show s ≠ ι j from fun h ↦ hs ⟨j, h.symm⟩, hα_out_right i j (ι k) s hs]
    · simp [show r ≠ ι i from fun h ↦ hr ⟨i, h.symm⟩, hα_out_left i j r s hr]
  have hptp : ((Real.sqrt p_tp : ℝ) : ℂ) * ((Real.sqrt p_tp : ℝ) : ℂ) = (p_tp : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp.le]
  have hE_eq : E_ABB' = pureState E_vec := by
    ext ⟨a₀, p₀⟩ ⟨a₁, q₀⟩
    have hrec : E_ABB' (a₀, p₀) (a₁, q₀) = ∑ i, ∑ r, ∑ j, ∑ s, α i r j s * uA i a₀ * uBB' r p₀ *
        star (uA j a₁) * star (uBB' s q₀) := by
      simp only [α, sum_mul]; rw [sum44_comm]; symm
      trans ∑ a, ∑ p, ∑ a', ∑ q, ∑ i, ∑ r, ∑ j, ∑ s, E_ABB' (a, p) (a', q) * (uA i a₀ * star (uA i
          a)) * (uBB' r p₀ * star (uBB' r p)) * (uA j a' * star (uA j a₁)) * (uBB' s q * star (uBB'
          s q₀))
      · exact sum_congr₄ fun _ _ _ _ ↦ sum_congr₄ fun _ _ _ _ ↦ by ring
      · simp only [← sum_mul, ← mul_sum]; simp_rw [huA.2, huBB'.2]
        rw [sum_univ_eq_single a₀ _ fun _ ha ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦
            sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha], sum_univ_eq_single p₀ _ fun _ hp₀ ↦
            sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [Ne.symm hp₀], sum_univ_eq_single a₁
            _ fun _ ha' ↦ sum_eq_zero fun _ _ ↦ by simp [ha'], sum_univ_eq_single q₀ _ fun _ hq ↦
            by simp [hq]]; simp
    rw [hrec]; simp_rw [hα_all]
    trans ∑ i, ∑ j, (p_tp : ℂ) * ((φ_coeff i : ℂ))⁻¹ * ((φ_coeff j : ℂ))⁻¹ * uA i a₀ * uBB' (ι i) p₀
        * star (uA j a₁) * star (uBB' (ι j) q₀)
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_univ_eq_single (ι i) _ fun _ hr ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦
          by simp [hr]]
      exact sum_congr rfl fun j _ ↦ by rw [sum_univ_eq_single (ι j) _ fun _ hs ↦ by simp [hs]]; simp
    · rw [pureState_apply]
      simp only [E_vec, selfTestPovmVec, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal,
          one_div, Complex.ofReal_inv, mul_sum, sum_mul]
      rw [sum_comm]; exact sum_congr₂ fun _ _ ↦ by rw [map_inv₀, Complex.conj_ofReal, ← hptp]; ring
  have hnorm_le : ∑ x : dA × (dB × dB'), ‖E_vec x‖ ^ 2 ≤ 1 := (pureState_le_one_iff E_vec).mp (hE_eq
      ▸ selfTest_proj_le_one hE huBB' ι)
  have hnorm_eq : (∑ x : dA × (dB × dB'), ‖E_vec x‖ ^ 2) = p_tp * ∑ k : dA, 1 / φ_coeff k ^ 2 := by
    apply Complex.ofReal_injective; rw [Complex.ofReal_sum, Fintype.sum_prod_type]
    simp_rw [norm_sq_eq_mul_star]; let invφ (k : dA) : ℂ := ((1 / φ_coeff k : ℝ) : ℂ)
    have he1 (a : dA) (p : dB × dB') : E_vec (a, p) * star (E_vec (a, p)) = ∑ k : dA, ∑ l : dA,
        (p_tp : ℂ) * invφ k * invφ l * (star (uA l a) * uA k a) * (star (uBB' (ι l) p) * uBB' (ι k)
        p) := by
      simp only [E_vec, selfTestPovmVec, invφ, star_mul, star_sum, mul_sum, sum_mul]; rw [sum_comm]
      exact sum_congr₂ fun _ _ ↦ by simp only [Complex.star_def, Complex.conj_ofReal, ← hptp]; ring
    simp_rw [he1]; rw [sum2_comm]
    have he2 (k l : dA) := sum_mul_sum_eq_double ((p_tp : ℂ) * invφ k * invφ l) (fun a ↦ star (uA l
        a) * uA k a) (fun p ↦ star (uBB' (ι l) p) * uBB' (ι k) p)
    simp_rw [he2, huA.1, huBB'.1, ι.injective.eq_iff]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_univ_eq_single k _ fun _ hl ↦ by simp [hl]]; simp [invφ, one_div, sq, mul_assoc]
  exact ⟨hE_eq, (le_div_iff₀' hp).mpr (hnorm_eq ▸ hnorm_le)⟩
end SelfTestHelpers
/-- **Lemma 23** (`\label{lemma:self test}`, self-testing of post-selected teleportation): given a
POVM element $E_{AB}$, a density matrix $\varphi_{BC}$, and $p_{\mathrm{tp}} \in (0, 1]$, $(E_{AB},
\varphi_{BC})$ implements post-selected teleportation with probability $p_{\mathrm{tp}}$ if and only
if $d_A \le d_B$ and there exist nonzero real Schmidt coefficients $\{\varphi_k\}$ satisfying
$\sum_k \varphi_k^2 = 1$ and $\sum_k \varphi_k^{-2} \le p_{\mathrm{tp}}^{-1}$, a nonempty finite
ancilla `dB'`, and orthonormal bases `uA`, `uBB'` (with `ι : dA ↪ dB × dB'`) satisfying the
purification and projected-effect equations. -/
theorem isPostSelectedTeleportation_iff_selfTest.{u, v} {dA : Type u} {dB : Type v} [Fintype dA]
    [DecidableEq dA] [Nonempty dA] [Fintype dB] [DecidableEq dB] {E_AB : CStarMatrix (dA × dB) (dA ×
    dB) ℂ} (hE : IsPOVMElement E_AB) {φ_BC : CStarMatrix (dB × dA) (dB × dA) ℂ} (hφ :
    IsDensityMatrix φ_BC) {p_tp : ℝ} (hp : p_tp ∈ Set.Ioc 0 1) : (∀ ρ : CStarMatrix dA dA ℂ,
    IsDensityMatrix ρ → teleportOutput E_AB φ_BC ρ = (p_tp : ℂ) • ρ) ↔ Fintype.card dA ≤
    Fintype.card dB ∧ ∃ (φ_coeff : dA → ℝ), (∀ k, φ_coeff k ≠ 0) ∧ (∑ k, φ_coeff k ^ 2 = 1) ∧ (∑ k,
    1 / φ_coeff k ^ 2 ≤ 1 / p_tp) ∧ ∃ (dB' : Type (max u v)) (_ : Fintype dB') (_ : DecidableEq dB')
    (_ : Nonempty dB') (uA : dA → dA → ℂ) (uBB' : (dB × dB') → (dB × dB') → ℂ) (ι : dA ↪ dB × dB'),
    IsOrthonormalBasis uA ∧ IsOrthonormalBasis uBB' ∧ φ_BC = partialTraceLeftCP dB' (dB × dA)
    (pureState (selfTestStateVec φ_coeff uA uBB' ι)) ∧ amplifyLeftOne (selfTestProj uBB' ι) *
    amplifyRightOne E_AB * amplifyLeftOne (selfTestProj uBB' ι) = pureState (selfTestPovmVec p_tp
    φ_coeff uA uBB' ι) := by
  constructor
  · intro htele
    have hteleX := teleportOutput_eq_smul_of_forall_isDensityMatrix htele
    have hcard : Fintype.card dA ≤ Fintype.card dB := card_le_of_teleportOutput hp.1.ne' hteleX
    have hneB : Nonempty dB := Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hcard)
    obtain ⟨φ_coeff, uA, uBB', ι, hφ_ne, hφ_sq, huA, huBB', hφ_eq⟩ := selfTest_schmidt_purification
        hE hφ hp.1 htele
    obtain ⟨hE_eq, hinv_bd⟩ := selfTest_solve_povm hE hp.1 hφ_ne huA huBB' hφ_eq hteleX
    exact ⟨hcard, φ_coeff, hφ_ne, hφ_sq, hinv_bd, dA × dB, inferInstance, inferInstance,
        inferInstance, uA, uBB', ι, huA, huBB', hφ_eq, hE_eq⟩
  · rintro ⟨_, φ_coeff, hφ_ne, _, _, dB', _, _, _, uA, uBB', ι, huA, huBB', hφ_eq, hE_eq⟩
    intro ρ _; ext c c'
    rw [teleportOutput_selfTest_compression huBB' hφ_eq ρ c c', show selfTestCompressedPovm E_AB
        uBB' ι = pureState (selfTestPovmVec p_tp φ_coeff uA uBB' ι) from hE_eq]
    let ψ := selfTestStateVec φ_coeff uA uBB' ι; let Ev := selfTestPovmVec p_tp φ_coeff uA uBB' ι
    let rt : ℂ := ((Real.sqrt p_tp : ℝ) : ℂ); let invφ (k : dA) : ℂ := ((1 / φ_coeff k : ℝ) : ℂ)
    have hinner (a' x : dA) : (∑ q : dB × dB', star (Ev (a', q)) * ψ (q.2, q.1, x)) = rt * if x = a'
        then 1 else 0 := by
      have hq (q : dB × dB') : star (Ev (a', q)) * ψ (q.2, q.1, x) = ∑ m : dA, ∑ k : dA, rt * invφ m
          * (φ_coeff k : ℂ) * (uA k x * star (uA m a')) * (star (uBB' (ι m) q) * uBB' (ι k) q) := by
        simp only [Ev, ψ, rt, invφ, selfTestPovmVec, selfTestStateVec, star_mul, star_sum, mul_sum,
            sum_mul]
        rw [sum_comm]; exact sum_congr₂ fun _ _ ↦ by
          simp only [Complex.star_def, Complex.conj_ofReal]; ring
      simp_rw [hq]; rw [sum12_comm]; simp_rw [← mul_sum, huBB'.1, ι.injective.eq_iff]
      trans ∑ m, rt * (uA m x * star (uA m a'))
      · refine sum_congr rfl fun m _ ↦ ?_
        rw [sum_univ_eq_single m _ fun _ hk ↦ by simp [Ne.symm hk]]
        simp [invφ, one_div, inv_mul_cancel_right₀ (Complex.ofReal_ne_zero.mpr (hφ_ne m))]
      · rw [← mul_sum, huA.2]
    have hinner_star (a x : dA) : (∑ p : dB × dB', Ev (a, p) * star (ψ (p.2, p.1, x))) = star rt *
        if x = a then 1 else 0 := by
      have h := congrArg star (hinner a x)
      simp only [star_sum, star_mul, star_star, apply_ite star, star_one, star_zero] at h
      exact (sum_congr rfl fun _ _ ↦ mul_comm _ _).trans (h.trans (mul_comm _ _))
    trans ∑ a, ∑ a', ρ a' a * (∑ p, Ev (a, p) * star (ψ (p.2, p.1, c'))) * (∑ q, star (Ev (a', q)) *
        ψ (q.2, q.1, c))
    · refine sum_congr rfl fun a _ ↦ ?_; rw [sum_comm]; refine sum_congr rfl fun a' _ ↦ ?_
      rw [← sum_mul_sum_eq_double (ρ a' a) (fun p ↦ Ev (a, p) * star (ψ (p.2, p.1, c'))) (fun q ↦
          star (Ev (a', q)) * ψ (q.2, q.1, c))]
      exact sum_congr₂ fun _ _ ↦ by simp only [pureState_apply]; ring
    · simp_rw [hinner, hinner_star]
      rw [sum_univ_eq_single c' _ fun _ ha ↦ sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha],
          sum_univ_eq_single c _ fun _ ha' ↦ by simp [Ne.symm ha']]
      simp only [↓reduceIte, mul_one, CStarMatrix.smul_apply, smul_eq_mul]
      rw [show ρ c c' * star rt * rt = rt * star rt * ρ c c' by ring, real_sqrt_mul_star hp.1.le]
/-- **Lemma 24** (`gencyclic.tex:1907-1929`, maximal teleportation probability): every post-selected
teleportation protocol on `dA` satisfies $p_{\mathrm{tp}} \le 1 / d_A^2$. -/
theorem PostSelectedTeleportation.prob_le_inv_card_sq {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Nonempty dA] [Fintype dB] [DecidableEq dB] (P : PostSelectedTeleportation dA dB) : P.prob ≤ 1 /
    (Fintype.card dA : ℝ) ^ 2 := by
  obtain ⟨_, φ_coeff, hφ_ne, hφ_sq, hinv_bd, _⟩ := (isPostSelectedTeleportation_iff_selfTest
      P.isPOVMElement P.isDensityMatrix_state ⟨P.prob_pos, P.prob_le_one⟩).mp P.teleport_eq
  have hcs : ((Fintype.card dA : ℝ)) ^ 2 ≤ (∑ k : dA, φ_coeff k ^ 2) * (∑ k : dA, 1 / φ_coeff k ^ 2)
      := by
    have h1 : (∑ k : dA, |φ_coeff k| * (1 / |φ_coeff k|)) = Fintype.card dA := by
      have hterm (k : dA) : |φ_coeff k| * (1 / |φ_coeff k|) = 1 := mul_one_div_cancel
          (abs_ne_zero.mpr (hφ_ne k))
      simp_rw [hterm]; simp
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k : dA ↦ |φ_coeff k|) (fun k : dA ↦ 1
        / |φ_coeff k|)
    rw [h1] at h2; simpa [one_div, inv_pow, sq_abs] using h2
  rw [hφ_sq, one_mul] at hcs; have hle : (Fintype.card dA : ℝ) ^ 2 ≤ 1 / P.prob := hcs.trans hinv_bd
  have hd_pos : (0 : ℝ) < (Fintype.card dA : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hd_pos]; exact mul_comm P.prob _ ▸ (le_div_iff₀ P.prob_pos).mp hle
/-- **Lemma 24** (`IsGreatest` formulation): $1 / d_A^2$ is the exact maximum teleportation
probability achievable over all post-selected teleportation protocols on `dA`. -/
theorem isGreatest_teleportationProb.{u} (dA : Type u) [Fintype dA] [DecidableEq dA] [Nonempty dA] :
    IsGreatest {p : ℝ | ∃ (dB : Type u) (_ : Fintype dB) (_ : DecidableEq dB) (P :
    PostSelectedTeleportation dA dB), P.prob = p} (1 / (Fintype.card dA : ℝ) ^ 2) := ⟨⟨dA,
    inferInstance, inferInstance, bellTeleportation dA, rfl⟩, by
    rintro p ⟨dB, _, _, P, rfl⟩; exact P.prob_le_inv_card_sq⟩
end SelfTestingAndMaxProb
end Papers.arxiv_2502_04168
