module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.GameDefs
public import Papers.arxiv_2509_20350.QubitGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CHSH Game Under Noise: Optimal Value and Observable Scaling (`arXiv:2509.20350`, §3.1)

This module formalizes the separable CHSH bound, the Pauli-diagonal SoS bridge, the tight noisy
CHSH violation upper bound, and the observable scaling proposition from Section 3.1 of Fu, Qin,
Xu, and Yao (`arXiv:2509.20350`):

* `chshViolation_le_two_of_isSeparableState`: separable bipartite states attain CHSH violation
  at most `2`.
* `thm_chsh_violation_upper_bound` (`traceless-chsh-vio-upperbound`): under `ChshNoiseModel ρ Ψ`,
  the CHSH violation is at most `2 √2 ρ + √2 ε_tr² / ρ` (tight at `2 √2 ρ` on `depolarizedEpr ρ`).
* `prop_chsh_observable_scaling` (`thm-close-to-deg1`): observable scaling, near-binary structure,
  and noisy player strategy alignment in the Pauli-diagonal frame.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Separable CHSH bound and Pauli-diagonal SoS bridge -/

section CHSHBridge

/-- For any observable `A` and density matrix `σ`, `Tr(A σ)` is real and lies in `[-1, 1]`. -/
theorem trace_mul_isDensityMatrix_real_and_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A σ : Matrix ι ι ℂ} (hA : IsObservable A) (hσ : IsDensityMatrix σ) :
    (A * σ).trace.im = 0 ∧ |(A * σ).trace.re| ≤ 1 := by
  have him : (A * σ).trace.im = 0 := by
    have hconj : star (A * σ).trace = (A * σ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hσ.posSemidef.isHermitian.eq,
        hA.isHermitian.eq, trace_mul_comm]
    have := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  refine ⟨him, ?_⟩
  -- Spectral decomposition of `A` gives `1 - A ≥ 0` and `1 + A ≥ 0`.
  have h1sub : (1 - A).PosSemidef := by
    set W : Matrix ι ι ℂ := ↑hA.isHermitian.eigenvectorUnitary
    have hW : W ∈ unitaryGroup ι ℂ := hA.isHermitian.eigenvectorUnitary.property
    have hWW : W * Wᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW
    have hWHW : Wᴴ * W = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW
    set lam : ι → ℝ := hA.isHermitian.eigenvalues
    have hspec : A = W * diagonal (fun i => (lam i : ℂ)) * Wᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
        star_eq_conjTranspose] using hA.isHermitian.spectral_theorem
    have hdiag_le (i : ι) : lam i ≤ 1 := by
      have hpsd : (Wᴴ * (1 - A * A) * W).PosSemidef := by
        simpa only [conjTranspose_conjTranspose] using
          hA.posSemidef_one_sub_sq.mul_mul_conjTranspose_same Wᴴ
      have heq : Wᴴ * (1 - A * A) * W = diagonal (fun j => ((1 - lam j ^ 2 : ℝ) : ℂ)) := by
        have hA2 : A * A = W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ := by
          rw [hspec]
          calc W * diagonal (fun j => (lam j : ℂ)) * Wᴴ *
                (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ)
              = W * (diagonal (fun j => (lam j : ℂ)) * diagonal (fun j => (lam j : ℂ))) * Wᴴ := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul]
            _ = W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ := by
                rw [diagonal_mul_diagonal]
                congr 2; congr 1; funext j; push_cast; ring
        rw [hA2, mul_sub, sub_mul, Matrix.mul_one, hWHW]
        have h1 : Wᴴ * (W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ) * W =
            diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul,
            Matrix.mul_one]
        rw [h1]
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [heq] at hpsd
      have hnn := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1)
      have hval : (star (Pi.single i (1 : ℂ)) ⬝ᵥ
          (diagonal (fun j => ((1 - lam j ^ 2 : ℝ) : ℂ)) *ᵥ Pi.single i 1)).re = 1 - lam i ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.single_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_one, one_mul, mul_one,
          Complex.ofReal_re]
      have hre := (Complex.nonneg_iff.mp hnn).1
      rw [hval] at hre
      nlinarith
    have heq : 1 - A = W * diagonal (fun i => ((1 - lam i : ℝ) : ℂ)) * Wᴴ := by
      rw [hspec]
      calc (1 : Matrix ι ι ℂ) - W * diagonal (fun i => (lam i : ℂ)) * Wᴴ
          = W * 1 * Wᴴ - W * diagonal (fun i => (lam i : ℂ)) * Wᴴ := by rw [Matrix.mul_one, hWW]
        _ = W * (1 - diagonal (fun i => (lam i : ℂ))) * Wᴴ := by rw [mul_sub, sub_mul]
        _ = W * diagonal (fun i => ((1 - lam i : ℝ) : ℂ)) * Wᴴ := by
            congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
    rw [heq]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same W
    change (0 : ℂ) ≤ ((1 - lam i : ℝ) : ℂ)
    rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [hdiag_le i], rfl⟩
  have h1add : (1 + A).PosSemidef := by
    have hneg : IsObservable (-A) := by
      refine ⟨hA.isHermitian.neg, ?_⟩
      simpa [neg_mul, mul_neg] using hA.posSemidef_one_sub_sq
    set W : Matrix ι ι ℂ := ↑hneg.isHermitian.eigenvectorUnitary
    have hW : W ∈ unitaryGroup ι ℂ := hneg.isHermitian.eigenvectorUnitary.property
    have hWW : W * Wᴴ = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hW
    have hWHW : Wᴴ * W = 1 := by
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hW
    set lam : ι → ℝ := hneg.isHermitian.eigenvalues
    have hspec : -A = W * diagonal (fun i => (lam i : ℂ)) * Wᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
        star_eq_conjTranspose] using hneg.isHermitian.spectral_theorem
    have hdiag_le (i : ι) : lam i ≤ 1 := by
      have hpsd : (Wᴴ * (1 - (-A) * (-A)) * W).PosSemidef := by
        simpa only [conjTranspose_conjTranspose] using
          hneg.posSemidef_one_sub_sq.mul_mul_conjTranspose_same Wᴴ
      have heq : Wᴴ * (1 - (-A) * (-A)) * W = diagonal (fun j => ((1 - lam j ^ 2 : ℝ) : ℂ)) := by
        have hA2 : (-A) * (-A) = W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ := by
          rw [hspec]
          calc W * diagonal (fun j => (lam j : ℂ)) * Wᴴ *
                (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ)
              = W * (diagonal (fun j => (lam j : ℂ)) * diagonal (fun j => (lam j : ℂ))) * Wᴴ := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul]
            _ = W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ := by
                rw [diagonal_mul_diagonal]
                congr 2; congr 1; funext j; push_cast; ring
        rw [hA2, mul_sub, sub_mul, Matrix.mul_one, hWHW]
        have h1 : Wᴴ * (W * diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) * Wᴴ) * W =
            diagonal (fun j => ((lam j ^ 2 : ℝ) : ℂ)) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Wᴴ W, hWHW, Matrix.one_mul,
            Matrix.mul_one]
        rw [h1]
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [heq] at hpsd
      have hnn := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1)
      have hval : (star (Pi.single i (1 : ℂ)) ⬝ᵥ
          (diagonal (fun j => ((1 - lam j ^ 2 : ℝ) : ℂ)) *ᵥ Pi.single i 1)).re = 1 - lam i ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.single_apply, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, star_one, one_mul, mul_one,
          Complex.ofReal_re]
      have hre := (Complex.nonneg_iff.mp hnn).1
      rw [hval] at hre
      nlinarith
    have heq : 1 + A = W * diagonal (fun i => ((1 - lam i : ℝ) : ℂ)) * Wᴴ := by
      have hAeq : 1 + A = 1 - (-A) := by abel
      rw [hAeq, hspec]
      calc (1 : Matrix ι ι ℂ) - W * diagonal (fun i => (lam i : ℂ)) * Wᴴ
          = W * 1 * Wᴴ - W * diagonal (fun i => (lam i : ℂ)) * Wᴴ := by rw [Matrix.mul_one, hWW]
        _ = W * (1 - diagonal (fun i => (lam i : ℂ))) * Wᴴ := by rw [mul_sub, sub_mul]
        _ = W * diagonal (fun i => ((1 - lam i : ℝ) : ℂ)) * Wᴴ := by
            congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
    rw [heq]
    refine (PosSemidef.diagonal fun i => ?_).mul_mul_conjTranspose_same W
    change (0 : ℂ) ≤ ((1 - lam i : ℝ) : ℂ)
    rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [hdiag_le i], rfl⟩
  have htr_nn (X : Matrix ι ι ℂ) (hX : X.PosSemidef) : 0 ≤ (X * σ).trace.re := by
    have hspec := hσ.posSemidef.isHermitian.spectral_theorem
    have heig := hσ.posSemidef.eigenvalues_nonneg
    set U : Matrix ι ι ℂ := ↑hσ.posSemidef.isHermitian.eigenvectorUnitary
    set mu : ι → ℝ := hσ.posSemidef.isHermitian.eigenvalues
    have hσ_eq : σ = U * diagonal (fun k => (mu k : ℂ)) * Uᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
        star_eq_conjTranspose] using hspec
    rw [hσ_eq, ← Matrix.mul_assoc, trace_mul_cycle]
    have hY : (Uᴴ * X * U).PosSemidef := by
      simpa only [conjTranspose_conjTranspose] using hX.mul_mul_conjTranspose_same Uᴴ
    have hassoc : Uᴴ * X * (U * diagonal (fun k => (mu k : ℂ))) =
        (Uᴴ * X * U) * diagonal (fun k => (mu k : ℂ)) := by
      simp only [Matrix.mul_assoc]
    have hmul : ((Uᴴ * X * U) * diagonal (fun k => (mu k : ℂ))).trace =
        ∑ k : ι, (Uᴴ * X * U) k k * (mu k : ℂ) := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diagonal_apply]
    rw [hassoc, hmul, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    have hkk := hY.dotProduct_mulVec_nonneg (Pi.single k 1)
    have hval : star (Pi.single k (1 : ℂ)) ⬝ᵥ ((Uᴴ * X * U) *ᵥ Pi.single k 1) =
        (Uᴴ * X * U) k k := by
      simp [dotProduct, mulVec, Pi.single_apply]
    rw [hval, Complex.nonneg_iff] at hkk
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hkk.1 (heig k)
  have h1 := htr_nn (1 - A) h1sub
  have h2 := htr_nn (1 + A) h1add
  rw [sub_mul, Matrix.one_mul, trace_sub, hσ.trace_eq_one, Complex.sub_re, Complex.one_re] at h1
  rw [add_mul, Matrix.one_mul, trace_add, hσ.trace_eq_one, Complex.add_re, Complex.one_re] at h2
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Tensor product of density matrices is a density matrix. -/
private theorem isDensityMatrix_tensorProd {ι : Type*} [Fintype ι] {n : ℕ}
    {σ : Fin n → Matrix ι ι ℂ} (hσ : ∀ t, IsDensityMatrix (σ t)) :
    IsDensityMatrix (tensorProd σ) := by
  classical
  constructor
  · let U : Fin n → Matrix ι ι ℂ := fun t => ↑(hσ t).posSemidef.isHermitian.eigenvectorUnitary
    let lam : Fin n → ι → ℝ := fun t => (hσ t).posSemidef.isHermitian.eigenvalues
    have hσ_sum (t : Fin n) : σ t = ∑ k : ι, (lam t k : ℂ) •
        vecMulVec (fun p => U t p k) (star fun p => U t p k) := by
      ext p q
      conv_lhs => rw [(hσ t).posSemidef.isHermitian.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
        star_eq_conjTranspose, conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change U t p k * (lam t k : ℂ) * star (U t q k) = (lam t k : ℂ) * (U t p k * star (U t q k))
      ring
    have hpow : tensorProd σ =
        ∑ f : Fin n → ι, ((∏ t, lam t (f t) : ℝ) : ℂ) •
          vecMulVec (fun u : Fin n → ι => ∏ t, U t (u t) (f t))
            (star fun u : Fin n → ι => ∏ t, U t (u t) (f t)) := by
      ext u v
      simp only [tensorProd_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, star_prod]
      have hterm (t : Fin n) : σ t (u t) (v t) =
          ∑ k : ι, (lam t k : ℂ) * (U t (u t) k * star (U t (v t) k)) := by
        conv_lhs => rw [hσ_sum t]
        simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
          smul_eq_mul]
      simp_rw [hterm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rw [hpow]
    refine posSemidef_sum Finset.univ fun f _ => ?_
    have hnn : (0 : ℂ) ≤ ((∏ t, lam t (f t) : ℝ) : ℂ) := by
      rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.prod_nonneg fun t _ => (hσ t).posSemidef.eigenvalues_nonneg (f t), rfl⟩
    exact (posSemidef_vecMulVec_self_star _).smul hnn
  · rw [trace_tensorProd]
    exact Finset.prod_eq_one fun t _ => (hσ t).trace_eq_one

/-- Tensor powers of separable states remain separable. -/
theorem isSeparableState_bipartiteTensorPower {ι : Type*} [Fintype ι] {n : ℕ}
    {Ψ : Matrix (ι × ι) (ι × ι) ℂ} (hsep : IsSeparableState Ψ) :
    IsSeparableState (bipartiteTensorPower n Ψ) := by
  rw [isSeparableState_iff] at hsep ⊢
  obtain ⟨m, p, σ, τ, hp0, hpsum, hσ, hτ, rfl⟩ := hsep
  let e : (Fin n → Fin m) ≃ Fin (Fintype.card (Fin n → Fin m)) := Fintype.equivFin _
  refine ⟨Fintype.card (Fin n → Fin m),
    fun k => ∏ t, p (e.symm k t),
    fun k => tensorProd fun t => σ (e.symm k t),
    fun k => tensorProd fun t => τ (e.symm k t),
    fun k => Finset.prod_nonneg fun t _ => hp0 _,
    ?_,
    fun k => isDensityMatrix_tensorProd fun t => hσ _,
    fun k => isDensityMatrix_tensorProd fun t => hτ _,
    ?_⟩
  · rw [Equiv.sum_comp e.symm (fun f : Fin n → Fin m => ∏ t, p (f t)),
      ← Fintype.prod_sum fun _ (i : Fin m) => p i]
    simp [hpsum]
  · rw [Equiv.sum_comp e.symm (fun f : Fin n → Fin m =>
      ((∏ t, p (f t) : ℝ) : ℂ) • (tensorProd (fun t => σ (f t)) ⊗ₖ tensorProd (fun t => τ (f t))))]
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    simp only [bipartiteTensorPower_apply, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply,
      tensorProd_apply, smul_eq_mul]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

/-- **Separable CHSH bound**: any separable bipartite state attains CHSH violation at most `2`
for any observables `P, Q`. Consequently, violation `> 2` certifies non-separability. -/
theorem chshViolation_le_two_of_isSeparableState {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {φ : Matrix (ι × κ) (ι × κ) ℂ} (hsep : IsSeparableState φ)
    {P : Bool → Matrix ι ι ℂ} {Q : Bool → Matrix κ κ ℂ}
    (hP : ∀ x, IsObservable (P x)) (hQ : ∀ y, IsObservable (Q y)) :
    chshViolation φ P Q ≤ 2 := by
  rw [isSeparableState_iff] at hsep
  obtain ⟨m, p, σ, τ, hp0, hpsum, hσ, hτ, rfl⟩ := hsep
  rw [chshViolation_eq, Finset.mul_sum, trace_sum, Complex.re_sum]
  have hterm (k : Fin m) :
      (((P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q false - Q true)) *
        ((p k : ℂ) • (σ k ⊗ₖ τ k))).trace).re ≤ 2 * p k := by
    have hre_prod (x y : Bool) :
        (((P x ⊗ₖ Q y) * (σ k ⊗ₖ τ k)).trace).re =
        (P x * σ k).trace.re * (Q y * τ k).trace.re := by
      rw [← mul_kronecker_mul, trace_kronecker, Complex.mul_re,
        (trace_mul_isDensityMatrix_real_and_abs_le_one (hP x) (hσ k)).1,
        (trace_mul_isDensityMatrix_real_and_abs_le_one (hQ y) (hτ k)).1]
      ring
    have hlin : (P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q false - Q true)) =
        P false ⊗ₖ Q false + P false ⊗ₖ Q true + P true ⊗ₖ Q false - P true ⊗ₖ Q true := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]; ring
    rw [hlin, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, sub_mul, add_mul,
      add_mul, trace_sub, trace_add, trace_add, Complex.sub_re, Complex.add_re, Complex.add_re,
      hre_prod, hre_prod, hre_prod, hre_prod]
    set a₀ := (P false * σ k).trace.re
    set a₁ := (P true * σ k).trace.re
    set b₀ := (Q false * τ k).trace.re
    set b₁ := (Q true * τ k).trace.re
    have ha₀ : |a₀| ≤ 1 := (trace_mul_isDensityMatrix_real_and_abs_le_one (hP false) (hσ k)).2
    have ha₁ : |a₁| ≤ 1 := (trace_mul_isDensityMatrix_real_and_abs_le_one (hP true) (hσ k)).2
    have hb₀ : |b₀| ≤ 1 := (trace_mul_isDensityMatrix_real_and_abs_le_one (hQ false) (hτ k)).2
    have hb₁ : |b₁| ≤ 1 := (trace_mul_isDensityMatrix_real_and_abs_le_one (hQ true) (hτ k)).2
    have hchsh : a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁ ≤ 2 := by
      have h1 : a₀ * (b₀ + b₁) ≤ |b₀ + b₁| := by
        calc a₀ * (b₀ + b₁) ≤ |a₀ * (b₀ + b₁)| := le_abs_self _
          _ = |a₀| * |b₀ + b₁| := abs_mul _ _
          _ ≤ 1 * |b₀ + b₁| := mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _)
          _ = |b₀ + b₁| := one_mul _
      have h2 : a₁ * (b₀ - b₁) ≤ |b₀ - b₁| := by
        calc a₁ * (b₀ - b₁) ≤ |a₁ * (b₀ - b₁)| := le_abs_self _
          _ = |a₁| * |b₀ - b₁| := abs_mul _ _
          _ ≤ 1 * |b₀ - b₁| := mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _)
          _ = |b₀ - b₁| := one_mul _
      have h3 : |b₀ + b₁| + |b₀ - b₁| ≤ 2 := by
        rw [abs_le] at hb₀ hb₁
        rcases le_total 0 (b₀ + b₁) with hbp | hbp <;> rcases le_total 0 (b₀ - b₁) with hbm | hbm
        · rw [abs_of_nonneg hbp, abs_of_nonneg hbm]; linarith
        · rw [abs_of_nonneg hbp, abs_of_nonpos hbm]; linarith
        · rw [abs_of_nonpos hbp, abs_of_nonneg hbm]; linarith
        · rw [abs_of_nonpos hbp, abs_of_nonpos hbm]; linarith
      linarith
    have := mul_le_mul_of_nonneg_left hchsh (hp0 k)
    linarith
  calc ∑ k : Fin m, (((P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q false - Q true)) *
          ((p k : ℂ) • (σ k ⊗ₖ τ k))).trace).re
      ≤ ∑ k : Fin m, 2 * p k := Finset.sum_le_sum fun k _ => hterm k
    _ = 2 * ∑ k : Fin m, p k := (Finset.mul_sum _ _ _).symm
    _ = 2 := by rw [hpsum, mul_one]

/-- Conjugating an observable by a unitary preserves `IsObservable`. -/
theorem IsObservable.conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (hA : IsObservable A) :
    IsObservable (U * A * Uᴴ) := by
  have hUU : U * Uᴴ = 1 := by simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
  have hUHU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hU
  refine ⟨?_, ?_⟩
  · change (U * A * Uᴴ)ᴴ = U * A * Uᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.isHermitian.eq, Matrix.mul_assoc]
  · have heq : 1 - (U * A * Uᴴ) * (U * A * Uᴴ) = U * (1 - A * A) * Uᴴ := by
      rw [mul_sub, sub_mul, Matrix.mul_one, hUU]
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUHU, Matrix.one_mul]
    rw [heq]
    exact hA.posSemidef_one_sub_sq.mul_mul_conjTranspose_same U

/-- The transpose of an observable is an observable. -/
theorem IsObservable.transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsObservable A) : IsObservable Aᵀ := by
  have hAh : Aᵀ.IsHermitian := by
    change (Aᵀ)ᴴ = Aᵀ
    ext i j
    have := congrFun (congrFun hA.isHermitian.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using this
  refine ⟨hAh, ?_⟩
  have heq : 1 - Aᵀ * Aᵀ = (1 - A * A)ᵀ := by
    rw [transpose_sub, transpose_one, transpose_mul]
  rw [heq]
  exact hA.posSemidef_one_sub_sq.transpose

/-- Helper: `pauliConjBasis.pauliCoeff Q x = pauliBasis.pauliCoeff Qᵀ x`. -/
theorem pauliConjBasis_pauliCoeff_eq_transpose {n : ℕ}
    (Q : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)
    (x : Fin n → Fin (Fintype.card (Fin 2) ^ 2)) :
    pauliConjBasis.pauliCoeff Q x = pauliBasis.pauliCoeff Qᵀ x := by
  rw [StandardONB.pauliCoeff_eq, StandardONB.pauliCoeff_eq]
  congr 1
  have ht : pauliConjBasis.tensorElem x = (pauliBasis.tensorElem x)ᵀ := by
    rw [StandardONB.tensorElem_eq, StandardONB.tensorElem_eq, tensorProd_transpose]
    congr 1; funext t
    have hH : (pauliBasis.elem (x t)).IsHermitian := pauliBasis.isHermitian (x t)
    ext a b
    have h1 := congrFun (congrFun hH.eq b) a
    have h2 : pauliConjBasis.elem (x t) a b = star (pauliBasis.elem (x t) a b) := by
      let k : Fin 4 := ⟨(x t).val, by simpa [Fintype.card_fin] using (x t).isLt⟩
      have hk1 : pauliConjBasis.elem (x t) = (pauliMat k).map star := by
        have : x t = k := Fin.ext rfl
        rw [this, pauliConjBasis_elem]
      have hk2 : pauliBasis.elem (x t) = pauliMat k := by
        have : x t = k := Fin.ext rfl
        rw [this, pauliBasis_elem]
      rw [hk1, hk2, Matrix.map_apply]
    rw [h2, transpose_apply]
    simpa [conjTranspose_apply] using h1
  rw [ht, normTrace_eq, normTrace_eq]
  congr 1
  rw [← trace_transpose (pauliBasis.tensorElem x * Qᵀ), transpose_mul, transpose_transpose,
    trace_mul_comm]

/-- Helper: `∏ t, c (x t) = ∏ j, c j ^ coordCount x j`. -/
theorem prod_eq_prod_pow_coordCount {n k : ℕ} (c : Fin k → ℝ) (x : Fin n → Fin k) :
    ∏ t : Fin n, c (x t) = ∏ j : Fin k, c j ^ StandardONB.coordCount x j := by
  have h1 : ∏ t : Fin n, c (x t) =
      ∏ j : Fin k, ∏ t ∈ Finset.univ.filter (fun t : Fin n => x t = j), c (x t) :=
    (Finset.prod_fiberwise_of_maps_to (fun t _ => Finset.mem_univ (x t)) (fun t => c (x t))).symm
  rw [h1]
  refine Finset.prod_congr rfl fun j _ => ?_
  calc ∏ t ∈ Finset.univ.filter (fun t : Fin n => x t = j), c (x t)
      = ∏ _t ∈ Finset.univ.filter (fun t : Fin n => x t = j), c j :=
        Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    _ = c j ^ StandardONB.coordCount x j := by
        rw [Finset.prod_const, StandardONB.coordCount_eq]

/-- Helper: conjugation of `bipartiteTensorPower n Ψ` by `(U^{⊗ n} ⊗ V^{⊗ n})` equals
`bipartiteTensorPower n ((U ⊗ V) Ψ (U ⊗ V)ᴴ)`. -/
theorem bipartiteTensorPower_conj_local_unitary {ι : Type*} [Fintype ι] {n : ℕ}
    (U V : Matrix ι ι ℂ) (Ψ : Matrix (ι × ι) (ι × ι) ℂ) :
    (tensorProd (fun _ : Fin n => U) ⊗ₖ tensorProd (fun _ : Fin n => V)) *
      bipartiteTensorPower n Ψ *
      (tensorProd (fun _ : Fin n => U) ⊗ₖ tensorProd (fun _ : Fin n => V))ᴴ =
      bipartiteTensorPower n ((U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ) := by
  let e : (Fin n → ι) × (Fin n → ι) ≃ (Fin n → ι × ι) :=
    ⟨fun p t => (p.1 t, p.2 t), fun f => (fun t => (f t).1, fun t => (f t).2),
      fun _ => rfl, fun _ => rfl⟩
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [Matrix.mul_apply, conjTranspose_kronecker, kroneckerMap_apply, tensorProd_apply,
    conjTranspose_apply, bipartiteTensorPower_apply, Fintype.sum_prod_type]
  have hinner (x₁ x₂ : Fin n → ι) :
      (∑ a₁ : Fin n → ι, ∑ a₂ : Fin n → ι,
        ((∏ t, U (u₁ t) (a₁ t)) * (∏ t, V (u₂ t) (a₂ t))) *
          (∏ t, Ψ (a₁ t, a₂ t) (x₁ t, x₂ t))) =
      ∏ t, ∑ a₁ : ι, ∑ a₂ : ι, U (u₁ t) a₁ * V (u₂ t) a₂ * Ψ (a₁, a₂) (x₁ t, x₂ t) := by
    have hprod (a₁ a₂ : Fin n → ι) :
        ((∏ t, U (u₁ t) (a₁ t)) * (∏ t, V (u₂ t) (a₂ t))) *
          (∏ t, Ψ (a₁ t, a₂ t) (x₁ t, x₂ t)) =
        ∏ t, U (u₁ t) (a₁ t) * V (u₂ t) (a₂ t) * Ψ (a₁ t, a₂ t) (x₁ t, x₂ t) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod]
    rw [← Fintype.sum_prod_type (f := fun p : (Fin n → ι) × (Fin n → ι) =>
      ∏ t, U (u₁ t) (p.1 t) * V (u₂ t) (p.2 t) * Ψ (p.1 t, p.2 t) (x₁ t, x₂ t))]
    refine (Fintype.sum_equiv e _ (fun f : Fin n → ι × ι =>
      ∏ t, U (u₁ t) (f t).1 * V (u₂ t) (f t).2 * Ψ ((f t).1, (f t).2) (x₁ t, x₂ t))
      fun _ => rfl).trans ?_
    rw [← Fintype.prod_sum fun t (a : ι × ι) =>
      U (u₁ t) a.1 * V (u₂ t) a.2 * Ψ (a.1, a.2) (x₁ t, x₂ t)]
    exact Finset.prod_congr rfl fun t _ => Fintype.sum_prod_type _
  simp_rw [hinner, star_prod]
  have hprod2 (x₁ x₂ : Fin n → ι) :
      (∏ t, ∑ a₁ : ι, ∑ a₂ : ι, U (u₁ t) a₁ * V (u₂ t) a₂ * Ψ (a₁, a₂) (x₁ t, x₂ t)) *
        ((∏ t, star (U (v₁ t) (x₁ t))) * (∏ t, star (V (v₂ t) (x₂ t)))) =
      ∏ t, (∑ a₁ : ι, ∑ a₂ : ι, U (u₁ t) a₁ * V (u₂ t) a₂ * Ψ (a₁, a₂) (x₁ t, x₂ t)) *
        (star (U (v₁ t) (x₁ t)) * star (V (v₂ t) (x₂ t))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hprod2]
  rw [← Fintype.sum_prod_type (f := fun p : (Fin n → ι) × (Fin n → ι) =>
    ∏ t, (∑ a₁ : ι, ∑ a₂ : ι, U (u₁ t) a₁ * V (u₂ t) a₂ * Ψ (a₁, a₂) (p.1 t, p.2 t)) *
      (star (U (v₁ t) (p.1 t)) * star (V (v₂ t) (p.2 t))))]
  refine (Fintype.sum_equiv e _ (fun f : Fin n → ι × ι =>
    ∏ t, (∑ a₁ : ι, ∑ a₂ : ι, U (u₁ t) a₁ * V (u₂ t) a₂ * Ψ (a₁, a₂) ((f t).1, (f t).2)) *
      (star (U (v₁ t) (f t).1) * star (V (v₂ t) (f t).2))) fun _ => rfl).trans ?_
  rw [← Fintype.prod_sum fun t (x : ι × ι) =>
    (∑ a₁ : ι, ∑ a₂ : ι, U (u₁ t) a₁ * V (u₂ t) a₂ * Ψ (a₁, a₂) (x.1, x.2)) *
      (star (U (v₁ t) x.1) * star (V (v₂ t) x.2))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]

/-- Core Pauli-diagonal trace bridge: if `(U ⊗ V) Ψ (U ⊗ V)ᴴ = (1/4) ∑ c_i (pauli_i ⊗ pauliConj_i)`,
then for Hermitian `P, Q` on `Fin n → Fin 2`, writing `A = U^{⊗ n} P (Uᴴ)^{⊗ n}` and
`B = (V^{⊗ n} Q (Vᴴ)^{⊗ n})ᵀ`,
`Re(Tr((P ⊗ Q) Ψ^{⊗ n})) = Re(Tr̄(A · noisyObs c B)) = Re(Tr̄(noisyObs c A · B))`. -/
theorem trace_kronecker_bipartiteTensorPower_eq_noisyObs {n : ℕ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    {U V : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (hV : V ∈ unitaryGroup (Fin 2) ℂ) (c : Fin 4 → ℝ)
    (hrep : (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
      ((4 : ℂ)⁻¹) • ∑ i : Fin 4, (c i : ℂ) • (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i))
    {P Q : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    let Un := tensorProd (fun _ : Fin n => U)
    let Vn := tensorProd (fun _ : Fin n => V)
    let A := Un * P * Unᴴ
    let B := (Vn * Q * Vnᴴ)ᵀ
    let c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun i => c i
    (((P ⊗ₖ Q) * bipartiteTensorPower n Ψ).trace).re =
      (normTrace (A * pauliBasis.noisyObs c' B)).re ∧
    (((P ⊗ₖ Q) * bipartiteTensorPower n Ψ).trace).re =
      (normTrace (pauliBasis.noisyObs c' A * B)).re := by
  intro Un Vn A B c'
  have hUn : Un ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  have hVn : Vn ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hV
  have hUn' : Unᴴ * Un = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUn
  have hVn' : Vnᴴ * Vn = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hVn
  set Q_rot := Vn * Q * Vnᴴ
  have hA_herm : A.IsHermitian := by
    change (Un * P * Unᴴ)ᴴ = Un * P * Unᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]
  have hQ_rot_herm : Q_rot.IsHermitian := by
    change (Vn * Q * Vnᴴ)ᴴ = Vn * Q * Vnᴴ
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hQ.eq, Matrix.mul_assoc]
  have hB_herm : B.IsHermitian := by
    change Q_rotᵀᴴ = Q_rotᵀ
    ext i j
    have := congrFun (congrFun hQ_rot_herm.eq j) i
    simpa [conjTranspose_apply, transpose_apply] using this
  have hconj_tr : ((P ⊗ₖ Q) * bipartiteTensorPower n Ψ).trace =
      ((A ⊗ₖ Q_rot) * bipartiteTensorPower n ((U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ)).trace := by
    rw [← bipartiteTensorPower_conj_local_unitary U V Ψ]
    have hUVn' : (Un ⊗ₖ Vn)ᴴ * (Un ⊗ₖ Vn) = 1 := by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUn', hVn', one_kronecker_one]
    have h1 : (A ⊗ₖ Q_rot) * ((Un ⊗ₖ Vn) * bipartiteTensorPower n Ψ * (Un ⊗ₖ Vn)ᴴ) =
        (Un ⊗ₖ Vn) * ((P ⊗ₖ Q) * bipartiteTensorPower n Ψ) * (Un ⊗ₖ Vn)ᴴ := by
      have hAQ : A ⊗ₖ Q_rot = (Un ⊗ₖ Vn) * (P ⊗ₖ Q) * (Un ⊗ₖ Vn)ᴴ := by
        simp only [A, Q_rot, conjTranspose_kronecker, ← mul_kronecker_mul]
      rw [hAQ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Un ⊗ₖ Vn)ᴴ (Un ⊗ₖ Vn), hUVn', Matrix.one_mul]
    rw [h1, trace_mul_cycle, hUVn', Matrix.one_mul]
  have hdiag : ∀ i j : Fin (Fintype.card (Fin 2) ^ 2),
      corrMatrix ((U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ) pauliBasis pauliConjBasis i j =
        if i = j then c' i else 0 := by
    intro i j
    rw [corrMatrix_apply, hrep, Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum,
      smul_eq_mul]
    have hcard : Fintype.card (Fin 2) ^ 2 = 4 := by norm_num
    have hsum : ∑ k : Fin 4, ((c k : ℂ) • (pauliBasis.elem k ⊗ₖ pauliConjBasis.elem k) *
          (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem j)).trace =
        ∑ k : Fin (Fintype.card (Fin 2) ^ 2),
          ((c' k : ℂ) • (pauliBasis.elem k ⊗ₖ pauliConjBasis.elem k) *
            (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem j)).trace :=
      (Fintype.sum_equiv (finCongr hcard) _ _ fun _ => rfl).symm
    rw [hsum]
    have hpair (k : Fin (Fintype.card (Fin 2) ^ 2)) :
        ((pauliBasis.elem k ⊗ₖ pauliConjBasis.elem k) *
          (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem j)).trace =
        if k = i ∧ k = j then 4 else 0 := by
      rw [← mul_kronecker_mul, trace_kronecker]
      have h1 : (pauliBasis.elem k * pauliBasis.elem i).trace = if k = i then 2 else 0 := by
        have ho := pauliBasis.orthonormal k i
        rw [normTrace_eq] at ho
        have h2 : (Fintype.card (Fin 2) : ℂ) = 2 := by norm_num
        rw [h2] at ho
        have h3 := congrArg (fun z : ℂ => (2 : ℂ) * z) ho
        rw [← mul_assoc] at h3; norm_num at h3
        by_cases hki : k = i
        · simpa [hki] using h3
        · simpa [hki] using h3
      have h2 : (pauliConjBasis.elem k * pauliConjBasis.elem j).trace = if k = j then 2 else 0 := by
        have ho := pauliConjBasis.orthonormal k j
        rw [normTrace_eq] at ho
        have h2' : (Fintype.card (Fin 2) : ℂ) = 2 := by norm_num
        rw [h2'] at ho
        have h3 := congrArg (fun z : ℂ => (2 : ℂ) * z) ho
        rw [← mul_assoc] at h3; norm_num at h3
        by_cases hkj : k = j
        · simpa [hkj] using h3
        · simpa [hkj] using h3
      rw [h1, h2]
      by_cases hki : k = i
      · subst hki; by_cases hkj : k = j
        · subst hkj; simp only [ite_true, and_self]; norm_num
        · simp [hkj]
      · simp [hki]
    simp_rw [Matrix.smul_mul, trace_smul, smul_eq_mul, hpair]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, and_self]
      rw [Finset.sum_eq_single i (fun k _ hki => by simp [hki]) (by simp)]
      simp only [ite_true]
      have hcalc : ((4 : ℂ)⁻¹ * ((c' i : ℂ) * 4)) = (c' i : ℂ) := by ring
      rw [hcalc, Complex.ofReal_re]
    · simp only [hij, ite_false]
      have hsum0 : ∑ k : Fin (Fintype.card (Fin 2) ^ 2),
          (c' k : ℂ) * (if k = i ∧ k = j then (4 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          split_ifs with h
          · exact absurd (h.1.symm.trans h.2) hij
          · simp
      rw [hsum0, mul_zero, Complex.zero_re]
  have hφ_herm : ((U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ).IsHermitian := by
    rw [hrep]
    have h4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by simp
    change (((4 : ℂ)⁻¹) •
      ∑ i : Fin 4, (c i : ℂ) • (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i))ᴴ = _
    rw [conjTranspose_smul, h4, conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiA : (pauliBasis.elem i)ᴴ = pauliBasis.elem i :=
      (pauliBasis.isHermitian ⟨i.val, by simp [Fintype.card_fin]⟩).eq
    have hiB : (pauliConjBasis.elem i)ᴴ = pauliConjBasis.elem i :=
      (pauliConjBasis.isHermitian ⟨i.val, by simp [Fintype.card_fin]⟩).eq
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, conjTranspose_kronecker,
      hiA, hiB]
  have htr_sum := bipartiteTensorPower_trace_eq_sum (n := n) hφ_herm pauliBasis pauliConjBasis c'
    hdiag hA_herm hQ_rot_herm
  rw [hconj_tr, htr_sum]
  have h1 : (∑ x : Fin n → Fin (Fintype.card (Fin 2) ^ 2),
      (∏ j, c' j ^ StandardONB.coordCount x j) * pauliBasis.pauliCoeff A x *
        pauliConjBasis.pauliCoeff Q_rot x) =
      (normTrace (A * pauliBasis.noisyObs c' B)).re := by
    rw [pauliBasis.normTrace_mul_eq_sum_pauliCoeff hA_herm (pauliBasis.noisyObs_isHermitian c' B)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pauliBasis.pauliCoeff_noisyObs, pauliConjBasis_pauliCoeff_eq_transpose]
    ring
  have h2 : (∑ x : Fin n → Fin (Fintype.card (Fin 2) ^ 2),
      (∏ j, c' j ^ StandardONB.coordCount x j) * pauliBasis.pauliCoeff A x *
        pauliConjBasis.pauliCoeff Q_rot x) =
      (normTrace (pauliBasis.noisyObs c' A * B)).re := by
    rw [pauliBasis.normTrace_mul_eq_sum_pauliCoeff (pauliBasis.noisyObs_isHermitian c' A) hB_herm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [pauliBasis.pauliCoeff_noisyObs, pauliConjBasis_pauliCoeff_eq_transpose]
  exact ⟨h1, h2⟩

/-- **Normalized Frobenius bound for noisy observables** (`almost-deg-one-1`):
if `c 0 = 1`, `|c i| ≤ ρ` for `i ≠ 0`, `IsObservable M`, and `|(normTrace M).re| ≤ ε_tr`, then
`‖B.noisyObs c M‖_2² ≤ ρ² + ε_tr²`. -/
theorem normFrob_noisyObs_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ}
    (B : StandardONB ι) (c : Fin (Fintype.card ι ^ 2) → ℝ) {ρ ε_tr : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc0 : c StandardONB.zeroIdx = 1)
    (hci : ∀ i, i ≠ StandardONB.zeroIdx → |c i| ≤ ρ)
    {M : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hM : IsObservable M)
    (htr : |(normTrace M).re| ≤ ε_tr) :
    normFrob (B.noisyObs c M) ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 := by
  rw [B.normFrob_sq_eq_sum_pauliCoeff (B.noisyObs_isHermitian c M)]
  simp_rw [B.pauliCoeff_noisyObs]
  let z0 : Fin n → Fin (Fintype.card ι ^ 2) := fun _ => StandardONB.zeroIdx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
  have hwt0 : (∏ j, c j ^ StandardONB.coordCount z0 j) = 1 := by
    rw [← prod_eq_prod_pow_coordCount]
    exact Finset.prod_eq_one fun t _ => hc0
  have hcoeff0 : B.pauliCoeff M z0 ^ 2 ≤ ε_tr ^ 2 := by
    have h1 : B.pauliCoeff M z0 = (normTrace M).re := by
      rw [StandardONB.pauliCoeff_eq, B.tensorElem_zero, Matrix.one_mul]
    rw [h1, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) htr)).mpr htr
  have hrest : ∑ x ∈ Finset.univ.erase z0,
      ((∏ j, c j ^ StandardONB.coordCount x j) * B.pauliCoeff M x) ^ 2 ≤
      ρ ^ 2 * ∑ x ∈ Finset.univ.erase z0, B.pauliCoeff M x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx0 : x ≠ z0 := (Finset.mem_erase.mp hx).1
    obtain ⟨t₀, ht₀⟩ : ∃ t, x t ≠ StandardONB.zeroIdx := Function.ne_iff.mp hx0
    have hprod_le : |∏ t, c (x t)| ≤ ρ := by
      rw [Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
      have h1 : |c (x t₀)| ≤ ρ := hci (x t₀) ht₀
      have h2 : ∏ t ∈ Finset.univ.erase t₀, |c (x t)| ≤ 1 :=
        Finset.prod_le_one₀ (fun t _ => abs_nonneg _) fun t _ => by
          by_cases ht : x t = StandardONB.zeroIdx
          · rw [ht, hc0, abs_one]
          · exact (hci (x t) ht).trans hρ1
      calc |c (x t₀)| * ∏ t ∈ Finset.univ.erase t₀, |c (x t)|
          ≤ ρ * 1 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => abs_nonneg _) hρ
        _ = ρ := mul_one ρ
    rw [← prod_eq_prod_pow_coordCount, mul_pow]
    have hsq : (∏ t, c (x t)) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hρ).mpr hprod_le
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hsum_le : ∑ x ∈ Finset.univ.erase z0, B.pauliCoeff M x ^ 2 ≤ 1 := by
    have hall : ∑ x, B.pauliCoeff M x ^ 2 = normFrob M ^ 2 :=
      (B.normFrob_sq_eq_sum_pauliCoeff hM.isHermitian).symm
    have hle1 : normFrob M ^ 2 ≤ 1 := by
      have := hM.normFrob_le_one
      nlinarith [normFrob_nonneg M]
    have hsplit := Finset.add_sum_erase _ (fun x => B.pauliCoeff M x ^ 2) (Finset.mem_univ z0)
    nlinarith [sq_nonneg (B.pauliCoeff M z0)]
  rw [hwt0, one_mul]
  nlinarith [sq_nonneg ρ]

/-- **Core SoS algebraic identity for CHSH** (`C_1` / `C_2` in `main.tex:1725, 1797`) in normalized
Hilbert–Schmidt form. -/
theorem chsh_sos_identity {ι : Type*} [Fintype ι] {ρ : ℝ}
    (hρ : 0 < ρ) {A₀ A₁ X₀ X₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hX₀ : X₀.IsHermitian) (hX₁ : X₁.IsHermitian) :
    2 * Real.sqrt 2 * ρ - (normTrace (A₀ * (X₀ + X₁) + A₁ * (X₀ - X₁))).re =
      (ρ / Real.sqrt 2) *
        normFrob (A₀ - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) • (X₀ + X₁)) ^ 2 +
      (ρ / Real.sqrt 2) *
        normFrob (A₁ - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) • (X₀ - X₁)) ^ 2 +
      (Real.sqrt 2 * ρ - (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) / (Real.sqrt 2 * ρ)) +
      (ρ / Real.sqrt 2) * (1 - normFrob A₀ ^ 2) +
      (ρ / Real.sqrt 2) * (1 - normFrob A₁ ^ 2) := by
  classical
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set c : ℝ := (Real.sqrt 2 * ρ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos hs2 hρ)
  have hnorm_sub (A X : Matrix ι ι ℂ) (hA : A.IsHermitian) (hX : X.IsHermitian) :
      normFrob (A - (c : ℂ) • X) ^ 2 =
        normFrob A ^ 2 + c ^ 2 * normFrob X ^ 2 - 2 * c * (normTrace (A * X)).re := by
    have hAX : (hsInner A ((c : ℂ) • X)).re = c * (normTrace (A * X)).re := by
      rw [hsInner_eq, hA.eq, Matrix.mul_smul, normTrace_smul, Complex.re_ofReal_mul]
    rw [normFrob_sub_sq, normFrob_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc_pos, mul_pow, hAX]
    ring
  have hpara : normFrob (X₀ + X₁) ^ 2 + normFrob (X₀ - X₁) ^ 2 =
      2 * (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) := by
    rw [normFrob_add_sq, normFrob_sub_sq]; ring
  rw [hnorm_sub A₀ (X₀ + X₁) hA₀ (hX₀.add hX₁), hnorm_sub A₁ (X₀ - X₁) hA₁ (hX₀.sub hX₁),
    normTrace_add, Complex.add_re]
  have h1 : (ρ / Real.sqrt 2) * (c ^ 2 * normFrob (X₀ + X₁) ^ 2) +
      (ρ / Real.sqrt 2) * (c ^ 2 * normFrob (X₀ - X₁) ^ 2) =
      (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) / (Real.sqrt 2 * ρ) := by
    have hlhs : (ρ / Real.sqrt 2) * (c ^ 2 * normFrob (X₀ + X₁) ^ 2) +
        (ρ / Real.sqrt 2) * (c ^ 2 * normFrob (X₀ - X₁) ^ 2) =
        (ρ / Real.sqrt 2) * c ^ 2 * (normFrob (X₀ + X₁) ^ 2 + normFrob (X₀ - X₁) ^ 2) := by ring
    rw [hlhs, hpara]
    simp only [c]
    field_simp [hs2.ne', hρ.ne']
    nlinarith [hs2_sq]
  have h2 : (ρ / Real.sqrt 2) * (2 * c) = 1 := by
    simp only [c]
    field_simp [hs2.ne', hρ.ne']
    nlinarith [hs2_sq]
  have h3 : (ρ / Real.sqrt 2) + (ρ / Real.sqrt 2) = Real.sqrt 2 * ρ := by
    field_simp [hs2.ne']
    nlinarith [hs2_sq]
  set t0 := (normTrace (A₀ * (X₀ + X₁))).re
  set t1 := (normTrace (A₁ * (X₀ - X₁))).re
  have hrhs : (ρ / Real.sqrt 2) * (normFrob A₀ ^ 2 + c ^ 2 * normFrob (X₀ + X₁) ^ 2 - 2 * c * t0) +
      (ρ / Real.sqrt 2) * (normFrob A₁ ^ 2 + c ^ 2 * normFrob (X₀ - X₁) ^ 2 - 2 * c * t1) +
      (Real.sqrt 2 * ρ - (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) / (Real.sqrt 2 * ρ)) +
      (ρ / Real.sqrt 2) * (1 - normFrob A₀ ^ 2) +
      (ρ / Real.sqrt 2) * (1 - normFrob A₁ ^ 2) =
      ((ρ / Real.sqrt 2) + (ρ / Real.sqrt 2)) + Real.sqrt 2 * ρ +
      ((ρ / Real.sqrt 2) * (c ^ 2 * normFrob (X₀ + X₁) ^ 2) +
        (ρ / Real.sqrt 2) * (c ^ 2 * normFrob (X₀ - X₁) ^ 2) -
        (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) / (Real.sqrt 2 * ρ)) -
      ((ρ / Real.sqrt 2) * (2 * c)) * t0 - ((ρ / Real.sqrt 2) * (2 * c)) * t1 := by ring
  rw [hrhs, h1, h2, h3]
  ring

end CHSHBridge

/-! ### Optimal noisy CHSH value (`traceless-chsh-vio-upperbound`, Theorem 3.1) -/

section CHSHUpperBound

/-- **Upper bound on noisy CHSH violation** (`traceless-chsh-vio-upperbound`, Theorem 3.1):
if Alice and Bob share `Ψ^{⊗ n}` satisfying `ChshNoiseModel ρ Ψ` and use observables `P, Q` with
maximum normalized-trace error `chshTraceError P Q ≤ ε_tr`, then
`chshViolation (bipartiteTensorPower n Ψ) P Q ≤ 2 √2 ρ + √2 ε_tr² / ρ`. -/
theorem thm_chsh_violation_upper_bound {n : ℕ} {ρ ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    {P Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hP : ∀ x, IsObservable (P x)) (hQ : ∀ y, IsObservable (Q y))
    (htr : chshTraceError P Q ≤ ε_tr) :
    chshViolation (bipartiteTensorPower n Ψ) P Q ≤
      2 * Real.sqrt 2 * ρ + Real.sqrt 2 * ε_tr ^ 2 / ρ := by
  obtain ⟨U, V, c, hU, hV, hc0, _, hc1_nn, hc1_le, hc2_le, hc3_nn, hc3_le, _, hrep⟩ :=
    chshNoiseModel_epr_rep hΨ
  set Un := tensorProd (fun _ : Fin n => U)
  set Vn := tensorProd (fun _ : Fin n => V)
  have hUn : Un ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  have hVn : Vn ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hV
  set A : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x => Un * P x * Unᴴ
  set B : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y => (Vn * Q y * Vnᴴ)ᵀ
  set c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun i => c i
  have hA : ∀ x, IsObservable (A x) := fun x => (hP x).conj_unitary hUn
  have hB : ∀ y, IsObservable (B y) := fun y => ((hQ y).conj_unitary hVn).transpose
  have htrB (y : Bool) : |(normTrace (B y)).re| ≤ ε_tr := by
    rw [normTrace_transpose, normTrace_conj_unitary hVn]
    have hle := (chshTraceError_le_iff P Q ε_tr).mp htr
    cases y
    · exact hle.2.1
    · exact hle.2.2
  have hc0' : c' StandardONB.zeroIdx = 1 := by
    have h0 : (⟨(StandardONB.zeroIdx (ι := Fin 2)).val,
        by simpa [Fintype.card_fin] using (StandardONB.zeroIdx (ι := Fin 2)).isLt⟩ : Fin 4) = 0 :=
      Fin.ext StandardONB.zeroIdx_val
    change c (StandardONB.zeroIdx (ι := Fin 2)) = 1
    exact (congrArg c h0).trans hc0
  have hci' (i : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i ≠ StandardONB.zeroIdx) : |c' i| ≤ ρ := by
    have hval : i.val ≠ 0 := fun h0 => hi (Fin.ext (by rw [h0, StandardONB.zeroIdx_val]))
    have hlt : i.val < 4 := by simpa [Fintype.card_fin] using i.isLt
    change |c ⟨i.val, hlt⟩| ≤ ρ
    have h1 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases h1 with h | h | h
    · have : (⟨i.val, hlt⟩ : Fin 4) = 1 := Fin.ext h
      rw [this, abs_of_nonneg hc1_nn]; exact hc1_le
    · have : (⟨i.val, hlt⟩ : Fin 4) = 2 := Fin.ext h
      rw [this]; exact hc2_le.trans hc1_le
    · have : (⟨i.val, hlt⟩ : Fin 4) = 3 := Fin.ext h
      rw [this, abs_of_nonneg hc3_nn]; exact hc3_le.trans (hc2_le.trans hc1_le)
  have hB0_sq : normFrob (pauliBasis.noisyObs c' (B false)) ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
    normFrob_noisyObs_sq_le pauliBasis c' hΨ.rho_pos.le hΨ.rho_lt_one.le hc0' hci' (hB false)
      (htrB false)
  have hB1_sq : normFrob (pauliBasis.noisyObs c' (B true)) ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
    normFrob_noisyObs_sq_le pauliBasis c' hΨ.rho_pos.le hΨ.rho_lt_one.le hc0' hci' (hB true)
      (htrB true)
  have hvio : chshViolation (bipartiteTensorPower n Ψ) P Q =
      (normTrace (A false * (pauliBasis.noisyObs c' (B false) + pauliBasis.noisyObs c' (B true)) +
        A true * (pauliBasis.noisyObs c' (B false) - pauliBasis.noisyObs c' (B true)))).re := by
    have hbr (x y : Bool) := (trace_kronecker_bipartiteTensorPower_eq_noisyObs hU hV c hrep
      (hP x).isHermitian (hQ y).isHermitian).1
    have hlin : P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q false - Q true) =
        P false ⊗ₖ Q false + P false ⊗ₖ Q true + P true ⊗ₖ Q false - P true ⊗ₖ Q true := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]; ring
    rw [chshViolation_eq, hlin, sub_mul, add_mul, add_mul, trace_sub, trace_add, trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re, hbr false false, hbr false true,
      hbr true false, hbr true true]
    simp only [mul_add, mul_sub, normTrace_add, normTrace_sub, Complex.add_re, Complex.sub_re]
    ring
  have hsos := chsh_sos_identity hΨ.rho_pos (hA false).isHermitian (hA true).isHermitian
    (pauliBasis.noisyObs_isHermitian c' (B false)) (pauliBasis.noisyObs_isHermitian c' (B true))
  have hA0_le : normFrob (A false) ^ 2 ≤ 1 := by
    have := (hA false).normFrob_le_one; nlinarith [normFrob_nonneg (A false)]
  have hA1_le : normFrob (A true) ^ 2 ≤ 1 := by
    have := (hA true).normFrob_le_one; nlinarith [normFrob_nonneg (A true)]
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmid : Real.sqrt 2 * ρ -
      (normFrob (pauliBasis.noisyObs c' (B false)) ^ 2 +
        normFrob (pauliBasis.noisyObs c' (B true)) ^ 2) / (Real.sqrt 2 * ρ) ≥
      -(Real.sqrt 2 * ε_tr ^ 2 / ρ) := by
    have hden : (0 : ℝ) < Real.sqrt 2 * ρ := mul_pos hs2 hΨ.rho_pos
    have hnum : (normFrob (pauliBasis.noisyObs c' (B false)) ^ 2 +
        normFrob (pauliBasis.noisyObs c' (B true)) ^ 2) / (Real.sqrt 2 * ρ) ≤
        (2 * ρ ^ 2 + 2 * ε_tr ^ 2) / (Real.sqrt 2 * ρ) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    have heq : (2 * ρ ^ 2 + 2 * ε_tr ^ 2) / (Real.sqrt 2 * ρ) =
        Real.sqrt 2 * ρ + Real.sqrt 2 * ε_tr ^ 2 / ρ := by
      field_simp [hs2.ne', hΨ.rho_pos.ne']
      nlinarith [hs2_sq]
    linarith
  have ht1 : 0 ≤ (ρ / Real.sqrt 2) *
      normFrob (A false - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) •
        (pauliBasis.noisyObs c' (B false) + pauliBasis.noisyObs c' (B true))) ^ 2 := by
    have := hΨ.rho_pos; positivity
  have ht2 : 0 ≤ (ρ / Real.sqrt 2) *
      normFrob (A true - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) •
        (pauliBasis.noisyObs c' (B false) - pauliBasis.noisyObs c' (B true))) ^ 2 := by
    have := hΨ.rho_pos; positivity
  have ht3 : 0 ≤ (ρ / Real.sqrt 2) * (1 - normFrob (A false) ^ 2) :=
    mul_nonneg (div_nonneg hΨ.rho_pos.le hs2.le) (by linarith)
  have ht4 : 0 ≤ (ρ / Real.sqrt 2) * (1 - normFrob (A true) ^ 2) :=
    mul_nonneg (div_nonneg hΨ.rho_pos.le hs2.le) (by linarith)
  rw [hvio]
  linarith

/-- Winning-probability corollary of `thm_chsh_violation_upper_bound`: for any mixed-state CHSH
strategy on `Ψ^{⊗ n}` with `ChshNoiseModel ρ Ψ` and trace error `≤ ε_tr`,
`val*(CHSH, S) ≤ 1/2 + √2 ρ / 4 + √2 ε_tr² / (8 ρ)`. -/
theorem thm_chsh_winProb_upper_bound {n : ℕ} {ρ ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    (S : MixedQuantumStrategy Bool Bool Bool Bool (Fin n → Fin 2) (Fin n → Fin 2))
    (hstate : S.state = bipartiteTensorPower n Ψ)
    (htr : chshTraceError (fun x => (S.alice x).observable)
      (fun y => (S.bob y).observable) ≤ ε_tr) :
    mixedQuantumWinProb chshGame S ≤
      1 / 2 + Real.sqrt 2 * ρ / 4 + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) := by
  rw [chsh_winProb_eq_half_add_violation_div_eight, hstate]
  have hv := thm_chsh_violation_upper_bound hΨ
    (fun x => POVM.isObservable_observable (S.alice x))
    (fun y => POVM.isObservable_observable (S.bob y)) htr
  have hdiv : (2 * Real.sqrt 2 * ρ + Real.sqrt 2 * ε_tr ^ 2 / ρ) / 8 =
      Real.sqrt 2 * ρ / 4 + Real.sqrt 2 * ε_tr ^ 2 / (8 * ρ) := by ring
  linarith

/-- **Tightness of the noisy CHSH violation bound** (Remark after `traceless-chsh-vio-upperbound`):
for any `n ≥ 1` and `ρ ∈ (0, 1)`, single-register traceless observables on `depolarizedEpr ρ`
attain exact violation `2 √2 ρ`. -/
theorem thm_chsh_violation_tight {n : ℕ} [NeZero n] {ρ : ℝ} :
    let P : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      fun x => embedAt ⟨0, NeZero.pos n⟩ (if x then pauliX₂ else pauliZ₂)
    let Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
      fun y => embedAt ⟨0, NeZero.pos n⟩
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZ₂ + (if y then -pauliX₂ else pauliX₂)))
    (∀ x, IsObservable (P x)) ∧ (∀ y, IsObservable (Q y)) ∧
    chshTraceError P Q = 0 ∧
    chshViolation (bipartiteTensorPower n (depolarizedEpr ρ)) P Q = 2 * Real.sqrt 2 * ρ := by
  intro P Q
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hQ_local (y : Bool) :
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliZ₂ + (if y then -pauliX₂ else pauliX₂))) =
        TauCeti.pauli ![if y then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] := by
    cases y
    · simp only [Bool.false_eq_true, ite_false, pauliZ₂_eq, pauliX₂_eq]
      rw [← map_add]
      have h1 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          TauCeti.pauli ((![0, 0, 1] : Fin 3 → ℝ) + ![1, 0, 0])) =
          TauCeti.pauli ((Real.sqrt 2)⁻¹ • ((![0, 0, 1] : Fin 3 → ℝ) + ![1, 0, 0])) := by
        rw [map_smul]; ext a b; simp [Complex.real_smul]
      rw [h1]; congr 1; ext i; fin_cases i <;>
        simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · simp only [ite_true, pauliZ₂_eq, pauliX₂_eq]
      rw [← map_neg, ← map_add]
      have h1 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          TauCeti.pauli ((![0, 0, 1] : Fin 3 → ℝ) + -![1, 0, 0])) =
          TauCeti.pauli ((Real.sqrt 2)⁻¹ • ((![0, 0, 1] : Fin 3 → ℝ) + -![1, 0, 0])) := by
        rw [map_smul]; ext a b; simp [Complex.real_smul]
      rw [h1]; congr 1; ext i; fin_cases i <;>
        simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hobs_embed (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) (hM2 : M * M = 1) :
      IsObservable (embedAt ⟨0, NeZero.pos n⟩ M) := by
    refine ⟨embedAt_isHermitian _ hM, ?_⟩
    rw [embedAt_mul_same, hM2, embedAt_one, sub_self]
    exact PosSemidef.zero
  have hP_obs : ∀ x, IsObservable (P x) := fun x => by
    cases x
    · exact hobs_embed pauliZ₂ (by rw [pauliZ₂_eq]; exact TauCeti.isHermitian_pauli _)
        (by rw [pauliZ₂_eq, TauCeti.pauli_mul_self]; norm_num [dotProduct, Fin.sum_univ_three])
    · exact hobs_embed pauliX₂ (by rw [pauliX₂_eq]; exact TauCeti.isHermitian_pauli _)
        (by rw [pauliX₂_eq, TauCeti.pauli_mul_self]; norm_num [dotProduct, Fin.sum_univ_three])
  have hQ_obs : ∀ y, IsObservable (Q y) := fun y => by
    simp only [Q, hQ_local]
    refine hobs_embed _ (TauCeti.isHermitian_pauli _) ?_
    rw [TauCeti.pauli_mul_self]
    have hdot : (![if y then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] :
        Fin 3 → ℝ) ⬝ᵥ
        ![if y then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹, 0, (Real.sqrt 2)⁻¹] = 1 := by
      cases y <;> simp only [ite_true, Bool.false_eq_true, ite_false, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, neg_mul_neg]
      all_goals field_simp [hs2.ne']; linarith [hs2_sq]
    rw [hdot, Complex.ofReal_one, one_smul]
  have htr0 : chshTraceError P Q = 0 := by
    have hle : chshTraceError P Q ≤ 0 := by
      rw [chshTraceError_le_iff]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ pauliZ₂)).re| ≤ 0
        rw [normTrace_embedAt, normTrace_eq, pauliZ₂_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ pauliX₂)).re| ≤ 0
        rw [normTrace_embedAt, normTrace_eq, pauliX₂_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ _)).re| ≤ 0
        rw [hQ_local false, normTrace_embedAt, normTrace_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
      · change |(normTrace (embedAt ⟨0, NeZero.pos n⟩ _)).re| ≤ 0
        rw [hQ_local true, normTrace_embedAt, normTrace_eq, TauCeti.trace_pauli, mul_zero,
          Complex.zero_re, abs_zero]
    exact le_antisymm hle (chshTraceError_nonneg P Q)
  refine ⟨hP_obs, hQ_obs, htr0, ?_⟩
  -- Compute `((embedAt 0 M ⊗ embedAt 0 N) * (depolarizedEpr ρ)^{⊗ n}).trace`.
  have hpair (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      ((embedAt ⟨0, NeZero.pos n⟩ M ⊗ₖ embedAt ⟨0, NeZero.pos n⟩ N) *
        bipartiteTensorPower n (depolarizedEpr ρ)).trace =
      ((M ⊗ₖ N) * depolarizedEpr ρ).trace := by
    rw [embedAt_eq, embedAt_eq, trace_kronecker_tensorProd_bipartiteTensorPower,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, NeZero.pos n⟩ : Fin n))]
    simp only [Function.update_self]
    have hrest : ∏ t ∈ Finset.univ.erase (⟨0, NeZero.pos n⟩ : Fin n),
        ((Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⟨0, NeZero.pos n⟩ M t ⊗ₖ
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⟨0, NeZero.pos n⟩ N t) *
          depolarizedEpr ρ).trace = 1 :=
      Finset.prod_eq_one fun t ht => by
        have hne : t ≠ ⟨0, NeZero.pos n⟩ := (Finset.mem_erase.mp ht).1
        simp only [Function.update_of_ne hne, one_kronecker_one, Matrix.one_mul]
        rw [depolarizedEpr_eq, depolarizingChannel_eq, trace_add, trace_smul, trace_smul,
          trace_smul, trace_one, normTrace_eq, eprState_eq, trace_pureState, norm_maxEntangled,
          Fintype.card_prod, Fintype.card_fin, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        norm_num
    rw [hrest, mul_one]
  have hdep_pauli (a b : Fin 3 → ℝ) :
      (((TauCeti.pauli a ⊗ₖ (TauCeti.pauli b).map star) * depolarizedEpr ρ).trace).re =
        ρ * (a ⬝ᵥ b) := by
    rw [depolarizedEpr_eq, depolarizingChannel_eq, eprState_pauli_expansion]
    have hnt_epr : normTrace (((4 : ℂ)⁻¹) •
        ∑ k : Fin 4, pauliBasis.elem k ⊗ₖ pauliConjBasis.elem k) = (4 : ℂ)⁻¹ := by
      rw [← eprState_pauli_expansion, normTrace_eq, eprState_eq, trace_pureState, norm_maxEntangled,
        Fintype.card_prod, Fintype.card_fin]; norm_num
    rw [hnt_epr, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      trace_add, trace_smul, trace_smul, trace_smul, trace_smul, Finset.mul_sum, trace_sum]
    have htr1 : ((TauCeti.pauli a ⊗ₖ (TauCeti.pauli b).map star) * 1).trace = 0 := by
      rw [Matrix.mul_one, trace_kronecker, TauCeti.trace_pauli, zero_mul]
    rw [htr1, smul_zero, smul_zero, add_zero]
    have hconj_eq (k : Fin 4) :
        ((TauCeti.pauli a ⊗ₖ (TauCeti.pauli b).map star) *
          (pauliBasis.elem k ⊗ₖ pauliConjBasis.elem k)).trace =
        (TauCeti.pauli a * pauliMat k).trace *
          star ((TauCeti.pauli b * pauliMat k).trace) := by
      rw [← mul_kronecker_mul, trace_kronecker, pauliBasis_elem, pauliConjBasis_elem]
      congr 1
      have hmap : (TauCeti.pauli b).map star * (pauliMat k).map star =
          (TauCeti.pauli b * pauliMat k).map star :=
        ((RingHom.mapMatrix (starRingEnd ℂ)).map_mul _ _).symm
      rw [hmap]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply]
      exact (star_sum _ _).symm
    simp_rw [hconj_eq, Fin.sum_univ_four, pauliMat_zero, pauliMat_one,
      pauliMat_two, pauliMat_three, Matrix.mul_one, TauCeti.trace_pauli, zero_mul, zero_add,
      TauCeti.trace_pauli_mul_pauli]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, add_zero,
      zero_add, star_mul', Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
      Complex.re_ofReal_mul]
    have h44 : ((4 : ℂ)⁻¹ * (2 * (a 0 : ℂ) * (2 * (b 0 : ℂ)) +
        2 * (a 1 : ℂ) * (2 * (b 1 : ℂ)) + 2 * (a 2 : ℂ) * (2 * (b 2 : ℂ)))).re =
        a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      have hsum : (4 : ℂ)⁻¹ * (2 * (a 0 : ℂ) * (2 * (b 0 : ℂ)) +
          2 * (a 1 : ℂ) * (2 * (b 1 : ℂ)) + 2 * (a 2 : ℂ) * (2 * (b 2 : ℂ))) =
          ((a 0 * b 0 + a 1 * b 1 + a 2 * b 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsum, Complex.ofReal_re]
    have h2conj : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    rw [h2conj, h44]
  have hQ_add : Q false + Q true =
      embedAt ⟨0, NeZero.pos n⟩ ((Real.sqrt 2 : ℂ) • pauliZ₂) := by
    simp only [Q, Bool.false_eq_true, ite_false, ite_true, ← embedAt_add, ← smul_add]
    congr 1; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
    have h2s : ((Real.sqrt 2)⁻¹ : ℝ) * 2 = Real.sqrt 2 := by
      field_simp [hs2.ne']; nlinarith [hs2_sq]
    have h2sc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = (Real.sqrt 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, h2s]
    linear_combination pauliZ₂ i j * h2sc
  have hQ_sub : Q false - Q true =
      embedAt ⟨0, NeZero.pos n⟩ ((Real.sqrt 2 : ℂ) • pauliX₂) := by
    simp only [Q, Bool.false_eq_true, ite_false, ite_true, ← embedAt_sub, ← smul_sub]
    congr 1; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, smul_eq_mul]
    have h2s : ((Real.sqrt 2)⁻¹ : ℝ) * 2 = Real.sqrt 2 := by
      field_simp [hs2.ne']; nlinarith [hs2_sq]
    have h2sc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = (Real.sqrt 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, h2s]
    linear_combination pauliX₂ i j * h2sc
  have hZ_star : pauliZ₂.map star = pauliZ₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ₂_eq, TauCeti.pauli_apply]
  have hX_star : pauliX₂.map star = pauliX₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX₂_eq, TauCeti.pauli_apply]
  rw [chshViolation_eq, hQ_add, hQ_sub, add_mul, trace_add, Complex.add_re]
  simp only [P, Bool.false_eq_true, ite_false, ite_true, hpair]
  have h1 : (((pauliZ₂ ⊗ₖ ((Real.sqrt 2 : ℂ) • pauliZ₂)) * depolarizedEpr ρ).trace).re =
      Real.sqrt 2 * ρ := by
    have hsm : pauliZ₂ ⊗ₖ ((Real.sqrt 2 : ℂ) • pauliZ₂) =
        (Real.sqrt 2 : ℂ) • (pauliZ₂ ⊗ₖ pauliZ₂.map star) := by
      rw [hZ_star]; ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]; ring
    rw [hsm, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, pauliZ₂_eq,
      hdep_pauli]
    norm_num [dotProduct, Fin.sum_univ_three]
  have h2 : (((pauliX₂ ⊗ₖ ((Real.sqrt 2 : ℂ) • pauliX₂)) * depolarizedEpr ρ).trace).re =
      Real.sqrt 2 * ρ := by
    have hsm : pauliX₂ ⊗ₖ ((Real.sqrt 2 : ℂ) • pauliX₂) =
        (Real.sqrt 2 : ℂ) • (pauliX₂ ⊗ₖ pauliX₂.map star) := by
      rw [hX_star]; ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]; ring
    rw [hsm, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, pauliX₂_eq,
      hdep_pauli]
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [h1, h2]; ring

end CHSHUpperBound

/-! ### Observable scaling, anti-commutation, and self-testing (`chsh-selftest-main-thm`) -/

section CHSHSelfTesting

/-- One-sided SoS extraction helper: given observables `A₀, A₁` and Hermitian noisy observables
`X₀, X₁` with `‖X_j‖_2² ≤ ρ² + ε_tr²` and `2 √2 ρ - Tr̄(A₀(X₀+X₁) + A₁(X₀-X₁)) ≤ ε_v`, extracts all
five quadratic bounds simultaneously. -/
private theorem chsh_sos_extract {ι : Type*} [Fintype ι] {ρ ε_v ε_tr : ℝ}
    (hρ : 0 < ρ) {A₀ A₁ X₀ X₁ : Matrix ι ι ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian) (hX₀ : X₀.IsHermitian) (hX₁ : X₁.IsHermitian)
    (hA₀_le : normFrob A₀ ^ 2 ≤ 1) (hA₁_le : normFrob A₁ ^ 2 ≤ 1)
    (hX₀_le : normFrob X₀ ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2) (hX₁_le : normFrob X₁ ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2)
    (hgap : 2 * Real.sqrt 2 * ρ - (normTrace (A₀ * (X₀ + X₁) + A₁ * (X₀ - X₁))).re ≤ ε_v) :
    let ε : ℝ := Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2
    0 ≤ ε ∧
    1 - normFrob A₀ ^ 2 ≤ ε ∧ 1 - normFrob A₁ ^ 2 ≤ ε ∧
    normFrob (A₀ - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) • (X₀ + X₁)) ≤ Real.sqrt ε ∧
    normFrob (A₁ - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) • (X₀ - X₁)) ≤ Real.sqrt ε ∧
    ρ ^ 2 * (1 - ε) ≤ normFrob X₀ ^ 2 ∧ ρ ^ 2 * (1 - ε) ≤ normFrob X₁ ^ 2 := by
  intro ε
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsos := chsh_sos_identity hρ hA₀ hA₁ hX₀ hX₁
  set t0 := normFrob (A₀ - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) • (X₀ + X₁)) ^ 2
  set t1 := normFrob (A₁ - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) • (X₀ - X₁)) ^ 2
  set m := Real.sqrt 2 * ρ - (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) / (Real.sqrt 2 * ρ)
  set a0 := 1 - normFrob A₀ ^ 2
  set a1 := 1 - normFrob A₁ ^ 2
  have ht0 : 0 ≤ t0 := sq_nonneg _
  have ht1 : 0 ≤ t1 := sq_nonneg _
  have ha0 : 0 ≤ a0 := by linarith
  have ha1 : 0 ≤ a1 := by linarith
  have hfac : 0 < ρ / Real.sqrt 2 := div_pos hρ hs2
  have hsum_le : (ρ / Real.sqrt 2) * t0 + (ρ / Real.sqrt 2) * t1 + m +
      (ρ / Real.sqrt 2) * a0 + (ρ / Real.sqrt 2) * a1 ≤ ε_v := by linarith
  have hden : (0 : ℝ) < Real.sqrt 2 * ρ := mul_pos hs2 hρ
  have hm_ge : -(Real.sqrt 2 * ε_tr ^ 2 / ρ) ≤ m := by
    have hnum : (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) / (Real.sqrt 2 * ρ) ≤
        (2 * ρ ^ 2 + 2 * ε_tr ^ 2) / (Real.sqrt 2 * ρ) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    have heq : (2 * ρ ^ 2 + 2 * ε_tr ^ 2) / (Real.sqrt 2 * ρ) =
        Real.sqrt 2 * ρ + Real.sqrt 2 * ε_tr ^ 2 / ρ := by
      field_simp [hs2.ne', hρ.ne']; nlinarith [hs2_sq]
    linarith
  have hcoef : (Real.sqrt 2 / ρ) * (ρ / Real.sqrt 2) = 1 := by field_simp [hs2.ne', hρ.ne']
  have hε_eq : (Real.sqrt 2 / ρ) * (ε_v + Real.sqrt 2 * ε_tr ^ 2 / ρ) = ε := by
    simp only [ε]; field_simp [hρ.ne']; nlinarith [hs2_sq]
  have hscale (u : ℝ) (hu : (ρ / Real.sqrt 2) * u ≤ ε_v + Real.sqrt 2 * ε_tr ^ 2 / ρ) :
      u ≤ ε := by
    have h1 := mul_le_mul_of_nonneg_left hu (div_nonneg hs2.le hρ.le)
    rw [← mul_assoc, hcoef, one_mul, hε_eq] at h1
    exact h1
  have hpt0 : 0 ≤ (ρ / Real.sqrt 2) * t0 := mul_nonneg hfac.le ht0
  have hpt1 : 0 ≤ (ρ / Real.sqrt 2) * t1 := mul_nonneg hfac.le ht1
  have hpa0 : 0 ≤ (ρ / Real.sqrt 2) * a0 := mul_nonneg hfac.le ha0
  have hpa1 : 0 ≤ (ρ / Real.sqrt 2) * a1 := mul_nonneg hfac.le ha1
  have hε_nn : 0 ≤ ε := hscale 0 (by linarith only [hsum_le, hm_ge, hpt0, hpt1, hpa0, hpa1])
  have ha0_le : a0 ≤ ε := hscale a0 (by linarith only [hsum_le, hm_ge, hpt0, hpt1, hpa1])
  have ha1_le : a1 ≤ ε := hscale a1 (by linarith only [hsum_le, hm_ge, hpt0, hpt1, hpa0])
  have ht0_le : t0 ≤ ε := hscale t0 (by linarith only [hsum_le, hm_ge, hpt1, hpa0, hpa1])
  have ht1_le : t1 ≤ ε := hscale t1 (by linarith only [hsum_le, hm_ge, hpt0, hpa0, hpa1])
  have hm_le : m ≤ ε_v := by linarith only [hsum_le, hpt0, hpt1, hpa0, hpa1]
  have hmul := mul_le_mul_of_nonneg_left hm_le hden.le
  have hden_m : (Real.sqrt 2 * ρ) * m = 2 * ρ ^ 2 - (normFrob X₀ ^ 2 + normFrob X₁ ^ 2) := by
    simp only [m, mul_sub, mul_div_cancel₀ _ hden.ne']; nlinarith [hs2_sq]
  have hε_rho : ρ ^ 2 * ε = Real.sqrt 2 * ρ * ε_v + 2 * ε_tr ^ 2 := by
    simp only [ε]; field_simp [hρ.ne']
  have hsq_tr : 0 ≤ ε_tr ^ 2 := sq_nonneg ε_tr
  refine ⟨hε_nn, ha0_le, ha1_le, ?_, ?_,
    by linarith only [hmul, hden_m, hε_rho, hX₁_le, hsq_tr],
    by linarith only [hmul, hden_m, hε_rho, hX₀_le, hsq_tr]⟩
  · rw [← sq_le_sq₀ (normFrob_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hε_nn]; exact ht0_le
  · rw [← sq_le_sq₀ (normFrob_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt hε_nn]; exact ht1_le

/-- **Observable scaling proposition** (`thm-close-to-deg1`, Proposition 3.2) together with the
near-binary bounds and noisy player strategy alignment in the Pauli-diagonal frame of `Ψ`. -/
theorem prop_chsh_observable_scaling {n : ℕ} {ρ ε_v ε_tr : ℝ}
    {Ψ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hΨ : ChshNoiseModel ρ Ψ)
    {P Q : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ}
    (hP : ∀ x, IsObservable (P x)) (hQ : ∀ y, IsObservable (Q y))
    (htr : chshTraceError P Q ≤ ε_tr) (hε_v : 0 ≤ ε_v)
    (hvio_ge : 2 * Real.sqrt 2 * ρ - ε_v ≤ chshViolation (bipartiteTensorPower n Ψ) P Q)
    (U V : Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → ℝ)
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) (hV : V ∈ unitaryGroup (Fin 2) ℂ)
    (hc0 : c 0 = 1) (hc_nn : ∀ i : Fin 4, 0 ≤ c i)
    (hci : ∀ i : Fin 4, i ≠ 0 → c i ≤ ρ)
    (hrep : (U ⊗ₖ V) * Ψ * (U ⊗ₖ V)ᴴ =
      ((4 : ℂ)⁻¹) • ∑ i : Fin 4, (c i : ℂ) • (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem i)) :
    let ε : ℝ := Real.sqrt 2 / ρ * ε_v + 2 / ρ ^ 2 * ε_tr ^ 2
    let Un := tensorProd (fun _ : Fin n => U)
    let Vn := tensorProd (fun _ : Fin n => V)
    let A : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun x => Un * P x * Unᴴ
    let B : Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := fun y => (Vn * Q y * Vnᴴ)ᵀ
    let c' : Fin (Fintype.card (Fin 2) ^ 2) → ℝ := fun i => c i
    0 ≤ ε ∧
    (∀ x, normFrob (pauliBasis.noisyObs c' (A x) - (ρ : ℂ) • A x) ≤ 2 * ρ * Real.sqrt ε) ∧
    (∀ y, normFrob (pauliBasis.noisyObs c' (B y) - (ρ : ℂ) • B y) ≤ 2 * ρ * Real.sqrt ε) ∧
    (∀ x, normFrob (A x * A x - 1) ≤ Real.sqrt (2 * ε)) ∧
    (∀ y, normFrob (B y * B y - 1) ≤ Real.sqrt (2 * ε)) ∧
    (∀ x, normFrob (A x - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) •
      (pauliBasis.noisyObs c' (B false) +
        (if x then -pauliBasis.noisyObs c' (B true) else pauliBasis.noisyObs c' (B true)))) ≤
      Real.sqrt ε) ∧
    (∀ y, normFrob (B y - (((Real.sqrt 2 * ρ)⁻¹ : ℝ) : ℂ) •
      (pauliBasis.noisyObs c' (A false) +
        (if y then -pauliBasis.noisyObs c' (A true) else pauliBasis.noisyObs c' (A true)))) ≤
      Real.sqrt ε) := by
  intro ε Un Vn A B c'
  have hUn : Un ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hU
  have hVn : Vn ∈ unitaryGroup (Fin n → Fin 2) ℂ := tensorProd_mem_unitaryGroup fun _ => hV
  have hA : ∀ x, IsObservable (A x) := fun x => (hP x).conj_unitary hUn
  have hB : ∀ y, IsObservable (B y) := fun y => ((hQ y).conj_unitary hVn).transpose
  have htrA (x : Bool) : |(normTrace (A x)).re| ≤ ε_tr := by
    rw [normTrace_conj_unitary hUn]
    have hle := (chshTraceError_le_iff P Q ε_tr).mp htr
    cases x
    · exact hle.1.1
    · exact hle.1.2
  have htrB (y : Bool) : |(normTrace (B y)).re| ≤ ε_tr := by
    rw [normTrace_transpose, normTrace_conj_unitary hVn]
    have hle := (chshTraceError_le_iff P Q ε_tr).mp htr
    cases y
    · exact hle.2.1
    · exact hle.2.2
  have hc0' : c' StandardONB.zeroIdx = 1 := by
    have h0 : (⟨(StandardONB.zeroIdx (ι := Fin 2)).val,
        by simpa [Fintype.card_fin] using (StandardONB.zeroIdx (ι := Fin 2)).isLt⟩ : Fin 4) = 0 :=
      Fin.ext StandardONB.zeroIdx_val
    change c (StandardONB.zeroIdx (ι := Fin 2)) = 1
    exact (congrArg c h0).trans hc0
  have hc_nn' (i : Fin (Fintype.card (Fin 2) ^ 2)) : 0 ≤ c' i := hc_nn _
  have hci' (i : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i ≠ StandardONB.zeroIdx) : c' i ≤ ρ := by
    have hval : i.val ≠ 0 := fun h0 => hi (Fin.ext (by rw [h0, StandardONB.zeroIdx_val]))
    have hlt : i.val < 4 := by simpa [Fintype.card_fin] using i.isLt
    exact hci ⟨i.val, hlt⟩ fun h => hval (congrArg Fin.val h)
  have hci_abs (i : Fin (Fintype.card (Fin 2) ^ 2)) (hi : i ≠ StandardONB.zeroIdx) :
      |c' i| ≤ ρ := by
    rw [abs_of_nonneg (hc_nn' i)]; exact hci' i hi
  have hA'_sq (x : Bool) : normFrob (pauliBasis.noisyObs c' (A x)) ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
    normFrob_noisyObs_sq_le pauliBasis c' hΨ.rho_pos.le hΨ.rho_lt_one.le hc0' hci_abs (hA x)
      (htrA x)
  have hB'_sq (y : Bool) : normFrob (pauliBasis.noisyObs c' (B y)) ^ 2 ≤ ρ ^ 2 + ε_tr ^ 2 :=
    normFrob_noisyObs_sq_le pauliBasis c' hΨ.rho_pos.le hΨ.rho_lt_one.le hc0' hci_abs (hB y)
      (htrB y)
  have hA_n2 (x : Bool) : normFrob (A x) ^ 2 ≤ 1 := by
    have := (hA x).normFrob_le_one; nlinarith [normFrob_nonneg (A x)]
  have hB_n2 (y : Bool) : normFrob (B y) ^ 2 ≤ 1 := by
    have := (hB y).normFrob_le_one; nlinarith [normFrob_nonneg (B y)]
  have hlin : P false ⊗ₖ (Q false + Q true) + P true ⊗ₖ (Q false - Q true) =
      P false ⊗ₖ Q false + P false ⊗ₖ Q true + P true ⊗ₖ Q false - P true ⊗ₖ Q true := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply]; ring
  have hvio1 : chshViolation (bipartiteTensorPower n Ψ) P Q =
      (normTrace (A false * (pauliBasis.noisyObs c' (B false) + pauliBasis.noisyObs c' (B true)) +
        A true * (pauliBasis.noisyObs c' (B false) - pauliBasis.noisyObs c' (B true)))).re := by
    have hbr (x y : Bool) := (trace_kronecker_bipartiteTensorPower_eq_noisyObs hU hV c hrep
      (hP x).isHermitian (hQ y).isHermitian).1
    rw [chshViolation_eq, hlin, sub_mul, add_mul, add_mul, trace_sub, trace_add, trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re, hbr false false, hbr false true,
      hbr true false, hbr true true]
    simp only [mul_add, mul_sub, normTrace_add, normTrace_sub, Complex.add_re, Complex.sub_re]
    ring
  have hvio2 : chshViolation (bipartiteTensorPower n Ψ) P Q =
      (normTrace (B false * (pauliBasis.noisyObs c' (A false) + pauliBasis.noisyObs c' (A true)) +
        B true * (pauliBasis.noisyObs c' (A false) - pauliBasis.noisyObs c' (A true)))).re := by
    have hbr (x y : Bool) := (trace_kronecker_bipartiteTensorPower_eq_noisyObs hU hV c hrep
      (hP x).isHermitian (hQ y).isHermitian).2
    rw [chshViolation_eq, hlin, sub_mul, add_mul, add_mul, trace_sub, trace_add, trace_add,
      Complex.sub_re, Complex.add_re, Complex.add_re, hbr false false, hbr false true,
      hbr true false, hbr true true]
    simp only [mul_add, mul_sub, normTrace_add, normTrace_sub, Complex.add_re, Complex.sub_re,
      normTrace_mul_comm (B false), normTrace_mul_comm (B true)]
    ring
  obtain ⟨hε_nn, hA0_diff, hA1_diff, hA0_al, hA1_al, hB0_ge, hB1_ge⟩ :=
    chsh_sos_extract (ε_v := ε_v) (ε_tr := ε_tr) hΨ.rho_pos
      (hA false).isHermitian (hA true).isHermitian
      (pauliBasis.noisyObs_isHermitian c' (B false)) (pauliBasis.noisyObs_isHermitian c' (B true))
      (hA_n2 false) (hA_n2 true) (hB'_sq false) (hB'_sq true) (by rw [← hvio1]; linarith)
  obtain ⟨_, hB0_diff, hB1_diff, hB0_al, hB1_al, hA0_ge, hA1_ge⟩ :=
    chsh_sos_extract (ε_v := ε_v) (ε_tr := ε_tr) hΨ.rho_pos
      (hB false).isHermitian (hB true).isHermitian
      (pauliBasis.noisyObs_isHermitian c' (A false)) (pauliBasis.noisyObs_isHermitian c' (A true))
      (hB_n2 false) (hB_n2 true) (hA'_sq false) (hA'_sq true) (by rw [← hvio2]; linarith)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hε_tr_le : 2 * ε_tr ^ 2 ≤ ρ ^ 2 * ε := by
    have h1 : ρ ^ 2 * ε = Real.sqrt 2 * ρ * ε_v + 2 * ε_tr ^ 2 := by
      simp only [ε]; field_simp [hΨ.rho_pos.ne']
    have h2 : 0 ≤ Real.sqrt 2 * ρ * ε_v := mul_nonneg (mul_pos hs2 hΨ.rho_pos).le hε_v
    linarith
  have hscaling (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hM : IsObservable M)
      (hMtr : |(normTrace M).re| ≤ ε_tr)
      (hM' : ρ ^ 2 * (1 - ε) ≤ normFrob (pauliBasis.noisyObs c' M) ^ 2) :
      normFrob (pauliBasis.noisyObs c' M - (ρ : ℂ) • M) ≤ 2 * ρ * Real.sqrt ε := by
    have hgen := lemma_general_obs_scaling pauliBasis c' hc0'
      (fun i hi => ⟨hc_nn' i, hci' i hi⟩) hΨ.rho_lt_one.le hM.isHermitian
    have hM2 : normFrob M ^ 2 ≤ 1 := by
      have := hM.normFrob_le_one; nlinarith [normFrob_nonneg M]
    have htr2 : (normTrace M).re ^ 2 ≤ ε_tr ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) hMtr)).mpr hMtr
    have htr_le : 2 * (1 - ρ) * (normTrace M).re ^ 2 ≤ 2 * ε_tr ^ 2 := by
      have h1 : 1 - ρ ≤ 1 := by linarith [hΨ.rho_pos]
      have h2 : 0 ≤ 1 - ρ := by linarith [hΨ.rho_lt_one]
      nlinarith [sq_nonneg (normTrace M).re]
    have hsq_le : normFrob (pauliBasis.noisyObs c' M - (ρ : ℂ) • M) ^ 2 ≤
        (2 * ρ * Real.sqrt ε) ^ 2 := by
      have hM2ρ : ρ ^ 2 * normFrob M ^ 2 ≤ ρ ^ 2 :=
        (mul_le_mul_of_nonneg_left hM2 (sq_nonneg ρ)).trans_eq (mul_one _)
      have hρ2ε : 0 ≤ ρ ^ 2 * ε := mul_nonneg (sq_nonneg ρ) hε_nn
      rw [mul_pow, mul_pow, Real.sq_sqrt hε_nn]
      linarith only [hgen, hM2ρ, htr_le, hε_tr_le, hM', hρ2ε]
    exact (sq_le_sq₀ (normFrob_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) hΨ.rho_pos.le) (Real.sqrt_nonneg ε))).mp hsq_le
  have hbin (M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hM : IsObservable M)
      (hdiff : 1 - normFrob M ^ 2 ≤ ε) :
      normFrob (M * M - 1) ≤ Real.sqrt (2 * ε) := by
    rw [← sq_le_sq₀ (normFrob_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
    have hcl := lemma_closetobservable hM
    have hnf : normFrob M ^ 2 = (normTrace (M * M)).re := by
      rw [normFrob_sq, hsInner_eq, hM.isHermitian.eq]
    linarith
  refine ⟨hε_nn,
    fun x => by cases x <;> [exact hscaling (A false) (hA false) (htrA false) hA0_ge;
      exact hscaling (A true) (hA true) (htrA true) hA1_ge],
    fun y => by cases y <;> [exact hscaling (B false) (hB false) (htrB false) hB0_ge;
      exact hscaling (B true) (hB true) (htrB true) hB1_ge],
    fun x => by cases x <;> [exact hbin (A false) (hA false) hA0_diff;
      exact hbin (A true) (hA true) hA1_diff],
    fun y => by cases y <;> [exact hbin (B false) (hB false) hB0_diff;
      exact hbin (B true) (hB true) hB1_diff],
    fun x => by
      cases x
      · simpa only [Bool.false_eq_true, ite_false] using hA0_al
      · simpa only [ite_true, ← sub_eq_add_neg] using hA1_al,
    fun y => by
      cases y
      · simpa only [Bool.false_eq_true, ite_false] using hB0_al
      · simpa only [ite_true, ← sub_eq_add_neg] using hB1_al⟩

end CHSHSelfTesting

end Papers.arxiv_2509_20350
