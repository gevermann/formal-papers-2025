module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic J. Williamson, "Partial
   Self-Correction in Layer Codes", arXiv:2510.09218, https://arxiv.org/abs/2510.09218. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09218.StabilizerHamiltonian
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import CslibFrontier.Foundations.Quantum.DensityMatrix

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Davies Thermal Bath Dynamics and Loewner Gibbs Domination

This module formalizes the weak-coupling Davies master equation (`arXiv:2510.09218`, Appendix A,
L416–442) for an arbitrary binary CSS code `C` coupled to a local thermal bath at inverse
temperature `β`:

## Main definitions

* `Papers.arxiv_2510_09218.DaviesBath`: local Hermitian system–bath jump operators `A_α`
  (`‖A_α‖ ≤ 1`) with finite Pauli support of weight `≤ s₀` and energy-penalty shift `≤ f`,
  together with bounded transition rates `0 ≤ h(α, ω) ≤ hMax` satisfying detailed balance
  `h(α, -ω) = e^{-β ω} h(α, ω)`.
* `Papers.arxiv_2510_09218.energyProj`: energy-eigenspace projector `Π_E = ∑_{E(s) = E} Π_s`.
* `Papers.arxiv_2510_09218.bohrJump`: Bohr frequency jump operator
  `A_{α,ω} = ∑_E Π_{E-ω} A_α Π_E`.
* `Papers.arxiv_2510_09218.masterGen`, `Papers.arxiv_2510_09218.evolveState`: Davies Lindblad
  generator `L` and time-evolution semigroup `ρ(t) = exp(t • L)(ρ₀)`.

## Main results

* `bohrJump_conjTranspose`, `bohrJump_norm_le_one`, `bohrJump_mul_exp_hamiltonian`: algebraic and
  norm properties of the Bohr jump operators.
* `masterGen_gibbs_eq_zero`, `evolveState_gibbs`: exact stationarity of the unnormalized Gibbs
  operator `exp (-β H_C)`.
* `trace_evolveState`, `evolveState_posSemidef`, `evolveState_isDensityMatrix`: trace preservation
  and positivity preservation (via finite-dimensional Lie–Trotter splitting).
* `evolveState_le_gibbs`: Loewner domination `ρ(t) ≤ exp (-β H_C)` for every code-space initial
  density matrix `ρ₀` and every `t ≥ 0`.
-/

public section

namespace Papers.arxiv_2510_09218

open Finset Matrix Filter Topology InformationTheory.Coding
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder InnerProductSpace

/-! ### 1. Operator-Norm, Trace-Norm, and Spectral Helpers -/

section MatrixHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Any Hermitian idempotent matrix has L2 operator norm at most `1`. -/
theorem norm_proj_le_one {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hP : P * P = P) :
    ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc
      ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P * P‖ := by rw [hH.eq]
      _ = ‖P‖ := by rw [hP]
  nlinarith [norm_nonneg P]

/-- Any unitary matrix has L2 operator norm at most `1`. -/
theorem norm_unitary_le_one {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖U‖ ≤ 1 := by
  have h1 : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    calc
      ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
      _ = ‖(1 : Matrix ι ι ℂ)‖ := by rw [h1]
      _ ≤ 1 := by
        rw [Matrix.cstar_norm_def, map_one]
        exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg U]

omit [Fintype ι] [DecidableEq ι] in
/-- Finite sums of positive semidefinite matrices are positive semidefinite. -/
theorem posSemidef_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [DecidableEq ι] in
private lemma norm_sum_sq_of_inner_zero {κ : Type*} (s : Finset κ)
    (v : κ → EuclideanSpace ℂ ι)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hinner : ⟪v a, ∑ i ∈ t, v i⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦
        horth a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hpyth := @norm_add_sq ℂ (EuclideanSpace ℂ ι) _ _ _ (v a) (∑ i ∈ t, v i)
    have hre : RCLike.re ⟪v a, ∑ i ∈ t, v i⟫_ℂ = 0 := by rw [hinner, map_zero]
    rw [hre, mul_zero, add_zero] at hpyth
    rw [hpyth, ih fun i hi j hj hne ↦
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne]

/-- Block-diagonal operator-norm bound: if `{Q i}` and `{P i}` are each pairwise orthogonal
Hermitian projections and `‖B i‖ ≤ C`, then `‖∑ i ∈ s, Q i * B i * P i‖ ≤ C`. -/
theorem norm_sum_ortho_proj_mul_le {κ : Type*} [DecidableEq κ] (s : Finset κ)
    (Q P B : κ → Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hQH : ∀ i ∈ s, (Q i).IsHermitian)
    (hQmul : ∀ i ∈ s, ∀ j ∈ s, Q i * Q j = if i = j then Q i else 0)
    (hPH : ∀ i ∈ s, (P i).IsHermitian)
    (hPmul : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0)
    (hB : ∀ i ∈ s, ‖B i‖ ≤ C) :
    ‖∑ i ∈ s, Q i * B i * P i‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  rw [map_sum, sum_apply]
  let v : κ → EuclideanSpace ℂ ι := fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Q i * B i * P i) x
  have hinner_mat : ∀ (M N : Matrix ι ι ℂ) (u w : EuclideanSpace ℂ ι),
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) M u, Matrix.toEuclideanCLM (𝕜 := ℂ) N w⟫_ℂ =
      star (WithLp.ofLp u) ⬝ᵥ ((Mᴴ * N) *ᵥ WithLp.ofLp w) := by
    intro M N u w
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
      Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
    calc
      star (M *ᵥ WithLp.ofLp u) ⬝ᵥ (N *ᵥ WithLp.ofLp w)
        = (star (WithLp.ofLp u) ᵥ* Mᴴ) ⬝ᵥ (N *ᵥ WithLp.ofLp w) := by rw [Matrix.star_mulVec]
      _ = star (WithLp.ofLp u) ⬝ᵥ (Mᴴ *ᵥ (N *ᵥ WithLp.ofLp w)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star (WithLp.ofLp u) ⬝ᵥ ((Mᴴ * N) *ᵥ WithLp.ofLp w) := by rw [Matrix.mulVec_mulVec]
  have horthQ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := by
    intro i hi j hj hne
    have hv_eq : ∀ k, v k =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (Q k) (Matrix.toEuclideanCLM (𝕜 := ℂ) (B k * P k) x) := by
      intro k; simp only [v, Matrix.mul_assoc, map_mul]; rfl
    rw [hv_eq i, hv_eq j, hinner_mat, (hQH i hi).eq, hQmul i hi j hj]
    simp [hne]
  have horthP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) (P i) x, Matrix.toEuclideanCLM (𝕜 := ℂ) (P j) x⟫_ℂ = 0 := by
    intro i hi j hj hne
    rw [hinner_mat, (hPH i hi).eq, hPmul i hi j hj]
    simp [hne]
  have hPsum_H : (∑ i ∈ s, P i).IsHermitian := by
    change (∑ i ∈ s, P i)ᴴ = ∑ i ∈ s, P i
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hPH i hi).eq
  have hPsum_mul : (∑ i ∈ s, P i) * (∑ i ∈ s, P i) = ∑ i ∈ s, P i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [hPmul i hi i hi]; simp
    · intro j hj hne; rw [hPmul i hi j hj]; simp [Ne.symm hne]
    · intro h; exact (h hi).elim
  have hPsum_norm : ‖∑ i ∈ s, P i‖ ≤ 1 := norm_proj_le_one hPsum_H hPsum_mul
  have hsq : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [norm_sum_sq_of_inner_zero s v horthQ]
    calc
      (∑ i ∈ s, ‖v i‖ ^ 2)
        ≤ ∑ i ∈ s, (C * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P i) x‖) ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hvi : ‖v i‖ ≤ C * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P i) x‖ := by
            have hQle : ‖Q i‖ ≤ 1 :=
              norm_proj_le_one (hQH i hi) (by simpa using hQmul i hi i hi)
            have heq : v i = Matrix.toEuclideanCLM (𝕜 := ℂ) (Q i * B i)
                (Matrix.toEuclideanCLM (𝕜 := ℂ) (P i) x) := by
              simp only [v, map_mul]; rfl
            rw [heq]
            refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
            rw [Matrix.l2_opNorm_toEuclideanCLM]
            have hQB : ‖Q i * B i‖ ≤ C := by
              calc
                ‖Q i * B i‖ ≤ ‖Q i‖ * ‖B i‖ := Matrix.l2_opNorm_mul _ _
                _ ≤ 1 * C := mul_le_mul hQle (hB i hi) (norm_nonneg _) zero_le_one
                _ = C := one_mul C
            exact mul_le_mul_of_nonneg_right hQB (norm_nonneg _)
          exact pow_le_pow_left₀ (norm_nonneg _) hvi 2
      _ = C ^ 2 * ∑ i ∈ s, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (P i) x‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ = C ^ 2 * ‖∑ i ∈ s, Matrix.toEuclideanCLM (𝕜 := ℂ) (P i) x‖ ^ 2 := by
          rw [norm_sum_sq_of_inner_zero s _ horthP]
      _ = C ^ 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ i ∈ s, P i) x‖ ^ 2 := by
          rw [map_sum, sum_apply]
      _ ≤ C ^ 2 * (1 * ‖x‖) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
          have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (∑ i ∈ s, P i) x‖ ≤ 1 * ‖x‖ := by
            refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
            rw [Matrix.l2_opNorm_toEuclideanCLM]
            exact mul_le_mul_of_nonneg_right hPsum_norm (norm_nonneg x)
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (C * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (∑ i ∈ s, v i), mul_nonneg hC (norm_nonneg x)]

/-- Trace-norm/operator-norm pairing bound: for any `M` and positive semidefinite `ρ`,
`‖Tr(M ρ)‖ ≤ ‖M‖ · Re Tr(ρ)`. -/
theorem trace_norm_mul_posSemidef_le (M : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : ‖(M * ρ).trace‖ ≤ ‖M‖ * ρ.trace.re := by
  let U : Matrix ι ι ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hρ.isHermitian.eigenvectorUnitary.prop
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  let lam : ι → ℝ := hρ.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hρ.eigenvalues_nonneg
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hρ.isHermitian.spectral_theorem
  have htrM : (M * ρ).trace = ∑ i : ι, (Uᴴ * M * U) i i * (lam i : ℂ) := by
    rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.mul_assoc]
  have htrρ : ρ.trace.re = ∑ i : ι, lam i := by
    rw [hspec, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
    simp [Complex.re_sum]
  have hdiag : ∀ i : ι, ‖(Uᴴ * M * U) i i‖ ≤ ‖M‖ := fun i ↦ by
    let e : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single i (1 : ℂ))
    have he_norm : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : ι, ‖(e : ι → ℂ) j‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [e]
        · intro j _ hne; simp [e, Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hsum, Real.sqrt_one]
    have hinner : ⟪e, Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * M * U) e⟫_ℂ = (Uᴴ * M * U) i i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
      have hmul : (Uᴴ * M * U) *ᵥ WithLp.ofLp e = fun r ↦ (Uᴴ * M * U) r i := by
        ext r
        simp only [Matrix.mulVec, dotProduct, e, Pi.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [hmul, dotProduct]
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hne; simp [e, Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hle := @norm_inner_le_norm ℂ (EuclideanSpace ℂ ι) _ _ _ e
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * M * U) e)
    rw [hinner, he_norm, one_mul] at hle
    have hnorm_UMU : ‖Uᴴ * M * U‖ ≤ ‖M‖ := by
      have hUle : ‖U‖ ≤ 1 := norm_unitary_le_one hU
      have hUle' : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hUle
      calc
        ‖Uᴴ * M * U‖ ≤ ‖Uᴴ * M‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Uᴴ‖ * ‖M‖) * ‖U‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ (1 * ‖M‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hUle' (norm_nonneg _)) hUle
              (norm_nonneg _) (by positivity)
        _ = ‖M‖ := by ring
    refine le_trans hle (le_trans (ContinuousLinearMap.le_opNorm _ _) ?_)
    rw [Matrix.l2_opNorm_toEuclideanCLM, he_norm, mul_one]
    exact hnorm_UMU
  rw [htrM, htrρ, Finset.mul_sum]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam i)]
  exact mul_le_mul_of_nonneg_right (hdiag i) (hlam i)

/-- Triangle inequality for the matrix trace norm. -/
theorem traceNorm_add_le (A B : Matrix ι ι ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (A + B)
  rw [← hmax, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (Matrix.re_trace_conjTranspose_mul_le_traceNorm A U hU)
    (Matrix.re_trace_conjTranspose_mul_le_traceNorm B U hU)

/-- Negation invariance of the matrix trace norm. -/
theorem traceNorm_neg (A : Matrix ι ι ℂ) : (-A).traceNorm = A.traceNorm := by
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace (-A)
  obtain ⟨V, hV, hmax', _⟩ := Matrix.traceNorm_eq_max_re_trace A
  have hnegU : -U ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
    simp [hU]
  have hnegV : -V ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff'] at hV ⊢
    simp [hV]
  have h1 : (-A).traceNorm ≤ A.traceNorm := by
    rw [← hmax]
    have heq : (Uᴴ * (-A)).trace.re = ((-U)ᴴ * A).trace.re := by
      simp [Matrix.conjTranspose_neg]
    rw [heq]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm A (-U) hnegU
  have h2 : A.traceNorm ≤ (-A).traceNorm := by
    rw [← hmax']
    have heq : (Vᴴ * A).trace.re = ((-V)ᴴ * (-A)).trace.re := by
      simp [Matrix.conjTranspose_neg]
    rw [heq]
    exact Matrix.re_trace_conjTranspose_mul_le_traceNorm (-A) (-V) hnegV
  exact le_antisymm h1 h2

/-- The trace norm of a positive semidefinite matrix equals its real trace. -/
theorem traceNorm_posSemidef {H : Matrix ι ι ℂ} (hH : H.PosSemidef) :
    H.traceNorm = H.trace.re := by
  obtain ⟨U, hU, hmax, _⟩ := Matrix.traceNorm_eq_max_re_trace H
  have h1 : H.trace.re ≤ H.traceNorm := by
    have hmem : (1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']; simp
    have h := Matrix.re_trace_conjTranspose_mul_le_traceNorm H 1 hmem
    simpa using h
  have h2 : H.traceNorm ≤ H.trace.re := by
    rw [← hmax]
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    have hconj := hH.isHermitian.re_trace_conjTranspose_mul U
    have hpos := (Complex.nonneg_iff.mp
      ((Matrix.posSemidef_conjTranspose_mul_self (1 - U)).trace_mul_nonneg hH)).1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hUU, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, hconj] at hpos
    linarith
  exact le_antisymm h2 h1

private lemma posSemidef_of_tendsto {κ : Type*} [Finite κ]
    {A : ℕ → Matrix κ κ ℂ} {L : Matrix κ κ ℂ}
    (hlim : Tendsto A atTop (𝓝 L)) (hpos : ∀ n, (A n).PosSemidef) : L.PosSemidef := by
  have := Fintype.ofFinite κ
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    let entry : κ → κ → Matrix κ κ ℂ →ₗ[ℂ] ℂ := fun r c ↦
      { toFun := fun M ↦ M r c
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h1 : Tendsto (fun n ↦ star (A n j i)) atTop (𝓝 (star (L j i))) :=
      (continuous_star.comp (entry j i).continuous_of_finiteDimensional).continuousAt.tendsto.comp
        hlim
    have h2 : Tendsto (fun n ↦ A n i j) atTop (𝓝 (L i j)) :=
      (entry i j).continuous_of_finiteDimensional.continuousAt.tendsto.comp hlim
    have heq : (fun n ↦ star (A n j i)) = fun n ↦ A n i j := funext fun n ↦ by
      have hH := (hpos n).isHermitian.eq
      exact congrFun (congrFun hH i) j
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  · intro x
    let qf : Matrix κ κ ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M ↦ star x ⬝ᵥ (M *ᵥ x)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
    have hqf : Tendsto (fun n ↦ star x ⬝ᵥ (A n *ᵥ x)) atTop (𝓝 (star x ⬝ᵥ (L *ᵥ x))) :=
      qf.continuous_of_finiteDimensional.continuousAt.tendsto.comp hlim
    have hre : 0 ≤ (star x ⬝ᵥ (L *ᵥ x)).re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hqf)
        (Eventually.of_forall fun n ↦
          (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpos n)).2 x)).1)
    have him : 0 = (star x ⬝ᵥ (L *ᵥ x)).im := by
      have him_t : Tendsto (fun n ↦ (star x ⬝ᵥ (A n *ᵥ x)).im) atTop
          (𝓝 (star x ⬝ᵥ (L *ᵥ x)).im) :=
        Complex.continuous_im.continuousAt.tendsto.comp hqf
      have hzero : (fun n ↦ (star x ⬝ᵥ (A n *ᵥ x)).im) = fun _ ↦ 0 := funext fun n ↦
        (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpos n)).2 x)).2.symm
      rw [hzero] at him_t
      exact (tendsto_nhds_unique him_t tendsto_const_nhds).symm
    exact Complex.nonneg_iff.mpr ⟨hre, him⟩

end MatrixHelpers

/-! ### 2. Energy Projectors, Davies Bath, and Bohr Jump Operators -/

section DaviesSetup

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]

/-- A local Davies weak-coupling thermal bath at inverse temperature `β` (`arXiv:2510.09218`,
Appendix A, L416–438): finite family of local Hermitian jump operators `A_α` (`‖A_α‖ ≤ 1`)
expanded in Paulis of weight `≤ s₀` and energy shift `≤ f`, with bounded transition rates
`0 ≤ h(α, ω) ≤ hMax` satisfying detailed balance `h(α, -ω) = e^{-β ω} h(α, ω)`. -/
structure DaviesBath (C : CSSCode rowX rowZ Q) (β : ℝ) (s₀ f : ℕ) (hMax : ℝ)
    (α : Type*) [Fintype α] where
  /-- Local system–bath coupling operators `A_α`. -/
  jumpOp : α → Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ
  /-- Each coupling operator is Hermitian. -/
  jumpOp_isHermitian : ∀ a, (jumpOp a).IsHermitian
  /-- Each coupling operator has operator norm at most `1`. -/
  jumpOp_norm_le : ∀ a, ‖jumpOp a‖ ≤ 1
  /-- Finite set of Pauli operators appearing in `jumpOp a`. -/
  pauliSupport : α → Finset (PauliOp Q)
  /-- Pauli expansion coefficients of `jumpOp a`. -/
  pauliCoeff : α → PauliOp Q → ℂ
  /-- `jumpOp a` equals the linear combination of its Pauli terms. -/
  jumpOp_eq_pauliSum : ∀ a, jumpOp a = ∑ P ∈ pauliSupport a, pauliCoeff a P • P.toMatrix
  /-- Every Pauli term in `jumpOp a` has weight at most `s₀`. -/
  pauli_weight_le : ∀ a, ∀ P ∈ pauliSupport a, P.weight ≤ s₀
  /-- Every Pauli term in `jumpOp a` flips at most `f` stabilizer checks. -/
  pauli_energy_le : ∀ a, ∀ P ∈ pauliSupport a, pauliEnergyPenalty C P ≤ f
  /-- Davies transition rates `h(α, ω)` at Bohr frequency `ω : ℤ`. -/
  rate : α → ℤ → ℝ
  /-- Transition rates are nonnegative. -/
  rate_nonneg : ∀ a ω, 0 ≤ rate a ω
  /-- Transition rates are bounded by `hMax`. -/
  rate_le : ∀ a ω, rate a ω ≤ hMax
  /-- KMS / detailed balance relation `h(α, -ω) = e^{-β ω} h(α, ω)`. -/
  detailed_balance : ∀ a ω, rate a (-ω) = Real.exp (-β * (ω : ℝ)) * rate a ω

/-- Energy eigenspace projector `Π_E = ∑_{E(s) = E} Π_s` for an integer energy level `E : ℤ`. -/
@[expose] noncomputable def energyProj (C : CSSCode rowX rowZ Q) (E : ℤ) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ∑ s ∈ Finset.univ.filter fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ (syndromeEnergy s : ℤ) = E,
    syndromeProj C s

/-- Expansion of `energyProj C E` as a sum over syndrome projectors at energy `E`. -/
theorem energyProj_eq_sum (C : CSSCode rowX rowZ Q) (E : ℤ) : energyProj C E =
    ∑ s ∈ Finset.univ.filter fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦
      (syndromeEnergy s : ℤ) = E, syndromeProj C s := rfl

theorem energyProj_isHermitian (C : CSSCode rowX rowZ Q) (E : ℤ) :
    (energyProj C E).IsHermitian := by
  change (energyProj C E)ᴴ = energyProj C E
  simp only [energyProj, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ ↦ syndromeProj_isHermitian C s

theorem energyProj_mul (C : CSSCode rowX rowZ Q) (E E' : ℤ) :
    energyProj C E * energyProj C E' = if E = E' then energyProj C E else 0 := by
  classical
  by_cases hE : E = E'
  · subst hE
    simp only [↓reduceIte, energyProj, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_eq_single s]
    · rw [syndromeProj_mul]; simp
    · intro s' _ hne; rw [syndromeProj_mul]; simp [hne]
    · intro h; exact (h hs).elim
  · simp only [hE, ↓reduceIte, energyProj, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hne : s' ≠ s := fun h ↦ hE (by
      rw [← (Finset.mem_filter.mp hs').2, h, (Finset.mem_filter.mp hs).2])
    rw [syndromeProj_mul]; simp [hne]

theorem energyProj_mul_syndromeProj (C : CSSCode rowX rowZ Q) (E : ℤ)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) :
    energyProj C E * syndromeProj C s =
      if (syndromeEnergy s : ℤ) = E then syndromeProj C s else 0 := by
  classical
  simp only [energyProj, Finset.sum_mul]
  by_cases hE : (syndromeEnergy s : ℤ) = E
  · simp only [hE, ↓reduceIte]
    rw [Finset.sum_eq_single s]
    · rw [syndromeProj_mul]; simp
    · intro s' _ hne; rw [syndromeProj_mul]; simp [hne]
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hE⟩)).elim
  · simp only [hE, ↓reduceIte]
    refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hne : s' ≠ s := fun h ↦ hE (h ▸ (Finset.mem_filter.mp hs').2)
    rw [syndromeProj_mul]; simp [hne]

theorem syndromeProj_mul_energyProj (C : CSSCode rowX rowZ Q)
    (s : (rowZ → ZMod 2) × (rowX → ZMod 2)) (E : ℤ) :
    syndromeProj C s * energyProj C E =
      if (syndromeEnergy s : ℤ) = E then syndromeProj C s else 0 := by
  have h := congrArg Matrix.conjTranspose (energyProj_mul_syndromeProj C E s)
  rw [Matrix.conjTranspose_mul, syndromeProj_isHermitian, energyProj_isHermitian] at h
  by_cases hE : (syndromeEnergy s : ℤ) = E
  · simp only [hE, ↓reduceIte] at h ⊢
    rw [syndromeProj_isHermitian] at h
    exact h
  · simp only [hE, ↓reduceIte, Matrix.conjTranspose_zero] at h ⊢; exact h

theorem energyProj_eq_zero_of_not_mem_Icc (C : CSSCode rowX rowZ Q) {E : ℤ}
    (hE : E ∉ Finset.Icc (0 : ℤ) ((Fintype.card rowZ + Fintype.card rowX : ℕ) : ℤ)) :
    energyProj C E = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  exfalso
  have hle : syndromeEnergy s ≤ Fintype.card rowZ + Fintype.card rowX :=
    Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
  have heq := (Finset.mem_filter.mp hs).2
  apply hE
  rw [Finset.mem_Icc, ← heq]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr hle⟩

theorem sum_energyProj (C : CSSCode rowX rowZ Q) :
    (∑ E ∈ Finset.Icc (0 : ℤ) ((Fintype.card rowZ + Fintype.card rowX : ℕ) : ℤ),
      energyProj C E) = 1 := by
  classical
  have hle : ∀ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
      (syndromeEnergy s : ℤ) ∈
        Finset.Icc (0 : ℤ) ((Fintype.card rowZ + Fintype.card rowX : ℕ) : ℤ) := fun s ↦ by
    rw [Finset.mem_Icc]
    exact ⟨Int.natCast_nonneg _,
      Int.ofNat_le.mpr (Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _))⟩
  rw [← sum_syndromeProj C, ← Finset.sum_fiberwise_of_maps_to
    (g := fun s : (rowZ → ZMod 2) × (rowX → ZMod 2) ↦ (syndromeEnergy s : ℤ))
    (fun s _ ↦ hle s)]
  rfl

theorem energyProj_mul_exp_hamiltonian (C : CSSCode rowX rowZ Q) (β : ℝ) (E : ℤ) :
    energyProj C E * NormedSpace.exp (-(β • cssHamiltonian C)) =
      (Real.exp (-β * (E : ℝ)) : ℂ) • energyProj C E := by
  classical
  rw [exp_neg_beta_cssHamiltonian, Finset.mul_sum]
  calc
    (∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
        energyProj C E * ((Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s))
      = ∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
          if (syndromeEnergy s : ℤ) = E then
            (Real.exp (-β * (E : ℝ)) : ℂ) • syndromeProj C s
          else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Matrix.mul_smul, energyProj_mul_syndromeProj]
          by_cases hE : (syndromeEnergy s : ℤ) = E
          · have hR : (syndromeEnergy s : ℝ) = (E : ℝ) := by exact_mod_cast hE
            simp [hE, hR]
          · simp [hE]
    _ = (Real.exp (-β * (E : ℝ)) : ℂ) • energyProj C E := by
          rw [energyProj, Finset.smul_sum, Finset.sum_filter]

theorem exp_hamiltonian_mul_energyProj (C : CSSCode rowX rowZ Q) (β : ℝ) (E : ℤ) :
    NormedSpace.exp (-(β • cssHamiltonian C)) * energyProj C E =
      (Real.exp (-β * (E : ℝ)) : ℂ) • energyProj C E := by
  have h := congrArg Matrix.conjTranspose (energyProj_mul_exp_hamiltonian C β E)
  have hexpH : (NormedSpace.exp (-(β • cssHamiltonian C))).IsHermitian := by
    rw [exp_neg_beta_cssHamiltonian]
    change (∑ s, (Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s)ᴴ = _
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.conjTranspose_smul, syndromeProj_isHermitian, Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.conjTranspose_mul, hexpH.eq, energyProj_isHermitian, Matrix.conjTranspose_smul,
    energyProj_isHermitian, Complex.star_def, Complex.conj_ofReal] at h
  exact h

/-- Bohr frequency jump operator `A_{α,ω} = ∑_E Π_{E - ω} A_α Π_E` (`arXiv:2510.09218`, L418). -/
noncomputable def bohrJump {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) (a : α) (ω : ℤ) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  ∑ E ∈ Finset.Icc (0 : ℤ) ((Fintype.card rowZ + Fintype.card rowX : ℕ) : ℤ),
    energyProj C (E - ω) * bath.jumpOp a * energyProj C E

theorem bohrJump_conjTranspose {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) (a : α) (ω : ℤ) :
    (bohrJump bath a ω)ᴴ = bohrJump bath a (-ω) := by
  classical
  let N : ℤ := ((Fintype.card rowZ + Fintype.card rowX : ℕ) : ℤ)
  have h1 : (bohrJump bath a ω)ᴴ =
      ∑ E ∈ Finset.Icc (0 : ℤ) N, energyProj C E * bath.jumpOp a * energyProj C (E - ω) := by
    simp only [bohrJump, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, energyProj_isHermitian,
      energyProj_isHermitian, (bath.jumpOp_isHermitian a).eq, Matrix.mul_assoc]
  rw [h1, bohrJump]
  have hzeroL : ∀ E ∈ Finset.Icc (0 : ℤ) N, E - ω ∉ Finset.Icc (0 : ℤ) N →
      energyProj C E * bath.jumpOp a * energyProj C (E - ω) = 0 := fun E _ hnot ↦ by
    rw [energyProj_eq_zero_of_not_mem_Icc C hnot, Matrix.mul_zero]
  have hzeroR : ∀ E' ∈ Finset.Icc (0 : ℤ) N, E' + ω ∉ Finset.Icc (0 : ℤ) N →
      energyProj C (E' - (-ω)) * bath.jumpOp a * energyProj C E' = 0 := fun E' _ hnot ↦ by
    have hsub : E' - (-ω) = E' + ω := sub_neg_eq_add E' ω
    rw [hsub, energyProj_eq_zero_of_not_mem_Icc C hnot, Matrix.zero_mul, Matrix.zero_mul]
  let S := (Finset.Icc (0 : ℤ) N).filter fun E ↦ E - ω ∈ Finset.Icc (0 : ℤ) N
  let T := (Finset.Icc (0 : ℤ) N).filter fun E' ↦ E' + ω ∈ Finset.Icc (0 : ℤ) N
  have hS : (∑ E ∈ Finset.Icc (0 : ℤ) N, energyProj C E * bath.jumpOp a * energyProj C (E - ω)) =
      ∑ E ∈ S, energyProj C E * bath.jumpOp a * energyProj C (E - ω) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun E hE hnot ↦ ?_
    exact hzeroL E hE (fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hE, hmem⟩))
  have hT : (∑ E' ∈ Finset.Icc (0 : ℤ) N,
        energyProj C (E' - (-ω)) * bath.jumpOp a * energyProj C E') =
      ∑ E' ∈ T, energyProj C (E' - (-ω)) * bath.jumpOp a * energyProj C E' := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun E' hE' hnot ↦ ?_
    exact hzeroR E' hE' (fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hE', hmem⟩))
  rw [hS, hT]
  refine Finset.sum_bij (fun E _ ↦ E - ω) ?_ ?_ ?_ ?_
  · intro E hE
    rcases Finset.mem_filter.mp hE with ⟨hE1, hE2⟩
    exact Finset.mem_filter.mpr ⟨hE2, by simpa [sub_add_cancel] using hE1⟩
  · intro E₁ _ E₂ _ h; omega
  · intro E' hE'
    rcases Finset.mem_filter.mp hE' with ⟨h1, h2⟩
    refine ⟨E' + ω, Finset.mem_filter.mpr ⟨h2, by simpa [add_sub_cancel_right] using h1⟩, ?_⟩
    omega
  · intro E _
    have heq : E - ω - (-ω) = E := by omega
    rw [heq]

theorem bohrJump_norm_le_one {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) (a : α) (ω : ℤ) :
    ‖bohrJump bath a ω‖ ≤ 1 := by
  refine norm_sum_ortho_proj_mul_le _ (fun E ↦ energyProj C (E - ω)) (fun E ↦ energyProj C E)
    (fun _ ↦ bath.jumpOp a) zero_le_one
    (fun E _ ↦ energyProj_isHermitian C (E - ω))
    (fun E _ E' _ ↦ by
      rw [energyProj_mul]
      have hiff : E - ω = E' - ω ↔ E = E' := by omega
      simp [hiff])
    (fun E _ ↦ energyProj_isHermitian C E)
    (fun E _ E' _ ↦ energyProj_mul C E E')
    (fun _ _ ↦ bath.jumpOp_norm_le a)

theorem bohrJump_mul_exp_hamiltonian {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) (a : α) (ω : ℤ) :
    bohrJump bath a ω * NormedSpace.exp (-(β • cssHamiltonian C)) =
      (Real.exp (-β * (ω : ℝ)) : ℂ) •
        (NormedSpace.exp (-(β • cssHamiltonian C)) * bohrJump bath a ω) := by
  simp only [bohrJump, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [Matrix.mul_assoc, energyProj_mul_exp_hamiltonian, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, exp_hamiltonian_mul_energyProj,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2; push_cast; ring

theorem energyProj_mul_bohrJump {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) (a : α) (ω E : ℤ) :
    energyProj C (E - ω) * bohrJump bath a ω =
      energyProj C (E - ω) * bath.jumpOp a * energyProj C E := by
  let N : ℤ := ((Fintype.card rowZ + Fintype.card rowX : ℕ) : ℤ)
  simp only [bohrJump, Finset.mul_sum]
  by_cases hE : E ∈ Finset.Icc (0 : ℤ) N
  · rw [Finset.sum_eq_single E]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, energyProj_mul]; simp
    · intro E' _ hne
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, energyProj_mul]
      have hne' : E - ω ≠ E' - ω := fun h ↦ hne (by omega)
      simp [hne']
    · intro hnot; exact (hnot hE).elim
  · rw [energyProj_eq_zero_of_not_mem_Icc C hE, Matrix.mul_zero]
    refine Finset.sum_eq_zero fun E' hE' ↦ ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, energyProj_mul]
    have hne' : E - ω ≠ E' - ω := fun h ↦ hE (by
      have hEq : E = E' := by omega
      exact hEq ▸ hE')
    simp [hne']

theorem bohrJump_mul_energyProj {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) (a : α) (ω E : ℤ) :
    bohrJump bath a ω * energyProj C E =
      energyProj C (E - ω) * bath.jumpOp a * energyProj C E := by
  let N : ℤ := ((Fintype.card rowZ + Fintype.card rowX : ℕ) : ℤ)
  simp only [bohrJump, Finset.sum_mul]
  by_cases hE : E ∈ Finset.Icc (0 : ℤ) N
  · rw [Finset.sum_eq_single E]
    · rw [Matrix.mul_assoc, energyProj_mul]; simp
    · intro E' _ hne
      rw [Matrix.mul_assoc, energyProj_mul]; simp [hne]
    · intro hnot; exact (hnot hE).elim
  · rw [energyProj_eq_zero_of_not_mem_Icc C hE, Matrix.mul_zero]
    refine Finset.sum_eq_zero fun E' _ ↦ ?_
    simp

theorem commute_bohrJump_conjTranspose_mul_self_exp {C : CSSCode rowX rowZ Q} {β : ℝ}
    {s₀ f : ℕ} {hMax : ℝ} {α : Type*} [Fintype α]
    (bath : DaviesBath C β s₀ f hMax α) (a : α) (ω : ℤ) :
    Commute ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)
      (NormedSpace.exp (-(β • cssHamiltonian C))) := by
  change (bohrJump bath a ω)ᴴ * bohrJump bath a ω * NormedSpace.exp (-(β • cssHamiltonian C)) =
    NormedSpace.exp (-(β • cssHamiltonian C)) * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)
  rw [Matrix.mul_assoc, bohrJump_mul_exp_hamiltonian, Matrix.mul_smul, ← Matrix.mul_assoc,
    bohrJump_conjTranspose, bohrJump_mul_exp_hamiltonian, Matrix.smul_mul, smul_smul,
    ← bohrJump_conjTranspose]
  have h1 : (Real.exp (-β * (ω : ℝ)) : ℂ) * (Real.exp (-β * ((-ω : ℤ) : ℝ)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -β * (ω : ℝ) + -β * ((-ω : ℤ) : ℝ) = 0 := by push_cast; ring
    rw [h0, Real.exp_zero, Complex.ofReal_one]
  rw [h1, one_smul, Matrix.mul_assoc]

end DaviesSetup

/-! ### 3. Davies Master Equation, Stationarity, Trace Preservation, and Positivity -/

section MasterEquation

variable {rowX rowZ Q : Type*} [Fintype rowX] [Fintype rowZ] [Fintype Q]
  [DecidableEq rowX] [DecidableEq rowZ] [DecidableEq Q]

/-- Linear generator `L(ρ) = -i [H_C, ρ] + ∑_{α,ω} h(α,ω) (A ρ Aᴴ - ½ {ρ, Aᴴ A})`
of the weak-coupling Davies master equation (`arXiv:2510.09218`, L423–425). -/
@[expose] noncomputable def masterGenLinear {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →ₗ[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ where
  toFun ρ :=
    -Complex.I • (cssHamiltonian C * ρ - ρ * cssHamiltonian C) +
      ∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
        (bath.rate a ω : ℂ) •
          (bohrJump bath a ω * ρ * (bohrJump bath a ω)ᴴ -
            (1 / 2 : ℂ) • (ρ * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
              ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * ρ))
  map_add' ρ σ := by
    have h1 : -Complex.I • (cssHamiltonian C * (ρ + σ) - (ρ + σ) * cssHamiltonian C) =
        -Complex.I • (cssHamiltonian C * ρ - ρ * cssHamiltonian C) +
          -Complex.I • (cssHamiltonian C * σ - σ * cssHamiltonian C) := by
      rw [Matrix.mul_add, Matrix.add_mul, ← smul_add]; congr 1; abel
    have hterm : ∀ (a : α) (ω : ℤ), (bath.rate a ω : ℂ) •
          (bohrJump bath a ω * (ρ + σ) * (bohrJump bath a ω)ᴴ -
            (1 / 2 : ℂ) • ((ρ + σ) * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
              ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * (ρ + σ))) =
        (bath.rate a ω : ℂ) • (bohrJump bath a ω * ρ * (bohrJump bath a ω)ᴴ -
            (1 / 2 : ℂ) • (ρ * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
              ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * ρ)) +
        (bath.rate a ω : ℂ) • (bohrJump bath a ω * σ * (bohrJump bath a ω)ᴴ -
            (1 / 2 : ℂ) • (σ * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
              ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * σ)) := fun a ω ↦ by
      rw [← smul_add]; congr 1; simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
    simp_rw [hterm, Finset.sum_add_distrib]; rw [h1]; abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, smul_add, Finset.smul_sum]
    congr 1
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_add, smul_smul]
      simp only [mul_comm, mul_assoc]

/-- Continuous linear map version of the Davies master equation generator `L`. -/
@[expose] noncomputable def masterGen {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  (masterGenLinear bath).toContinuousLinearMap

/-- Explicit Lindblad action of `masterGen bath` on an operator `ρ`. -/
theorem masterGen_eq_sum {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : masterGen bath ρ =
    -Complex.I • (cssHamiltonian C * ρ - ρ * cssHamiltonian C) +
      ∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ), (bath.rate a ω : ℂ) •
        (bohrJump bath a ω * ρ * (bohrJump bath a ω)ᴴ - (1 / 2 : ℂ) •
          (ρ * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
            ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * ρ)) := rfl

/-- Davies thermal bath time evolution `ρ(t) = exp(t • L)(ρ₀)` (`arXiv:2510.09218`, L423). -/
@[expose] noncomputable def evolveState {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) (t : ℝ) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  NormedSpace.exp (t • masterGen bath) ρ

/-- Time evolution at `t = 0` is the identity. -/
@[simp] theorem evolveState_zero {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) : evolveState bath ρ 0 = ρ := by
  simp [evolveState]

/-- The unnormalized Gibbs operator `exp (-β H_C)` is a fixed point of the Davies generator `L`. -/
theorem masterGen_gibbs_eq_zero {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) :
    masterGen bath (NormedSpace.exp (-(β • cssHamiltonian C))) = 0 := by
  let G := NormedSpace.exp (-(β • cssHamiltonian C))
  change masterGenLinear bath G = 0
  simp only [masterGenLinear, LinearMap.coe_mk, AddHom.coe_mk]
  have hcommH : cssHamiltonian C * G - G * cssHamiltonian C = 0 := by
    have hH : Commute (cssHamiltonian C) G := by
      change cssHamiltonian C * NormedSpace.exp (-(β • cssHamiltonian C)) =
        NormedSpace.exp (-(β • cssHamiltonian C)) * cssHamiltonian C
      rw [exp_neg_beta_cssHamiltonian, cssHamiltonian_eq_sum_syndromeProj]
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [mul_comm, syndromeProj_mul, syndromeProj_mul]
      by_cases h : s = s' <;> simp [h, eq_comm]
    rw [hH.eq, sub_self]
  rw [hcommH, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hjump : (∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
      (bath.rate a ω : ℂ) • (bohrJump bath a ω * G * (bohrJump bath a ω)ᴴ)) =
      ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
        (bath.rate a ω : ℂ) • (G * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)) := by
    have hstep : ∀ ω : ℤ, (bath.rate a ω : ℂ) • (bohrJump bath a ω * G * (bohrJump bath a ω)ᴴ) =
        (bath.rate a (-ω) : ℂ) • (G * ((bohrJump bath a (-ω))ᴴ * bohrJump bath a (-ω))) := by
      intro ω
      rw [bohrJump_mul_exp_hamiltonian, Matrix.smul_mul, smul_smul, Matrix.mul_assoc,
        bohrJump_conjTranspose]
      have hneg : bohrJump bath a ω = (bohrJump bath a (-ω))ᴴ := by
        rw [bohrJump_conjTranspose, neg_neg]
      rw [← hneg]
      have hrate : (bath.rate a ω : ℂ) * (Real.exp (-β * (ω : ℝ)) : ℂ) =
          (bath.rate a (-ω) : ℂ) := by
        rw [bath.detailed_balance a ω, Complex.ofReal_mul, mul_comm]
      rw [hrate]
    simp_rw [hstep]
    refine Finset.sum_bij (fun ω _ ↦ -ω) ?_ ?_ ?_ ?_
    · intro ω hω; rw [Finset.mem_Icc] at hω ⊢; omega
    · intro ω₁ _ ω₂ _ h; omega
    · intro ω hω; exact ⟨-ω, by rw [Finset.mem_Icc] at hω ⊢; omega, neg_neg ω⟩
    · intro _ _; rfl
  have hanti : (∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
      (bath.rate a ω : ℂ) • ((1 / 2 : ℂ) • (G * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
        ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * G))) =
      ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
        (bath.rate a ω : ℂ) • (G * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [(commute_bohrJump_conjTranspose_mul_self_exp bath a ω).eq, ← two_smul ℂ, smul_smul,
      smul_smul]
    congr 1; ring
  simp only [smul_sub, Finset.sum_sub_distrib, hjump, hanti, sub_self]

/-- The unnormalized Gibbs state `exp (-β H_C)` is invariant under Davies time evolution. -/
theorem evolveState_gibbs {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α) (t : ℝ) :
    evolveState bath (NormedSpace.exp (-(β • cssHamiltonian C))) t =
      NormedSpace.exp (-(β • cssHamiltonian C)) := by
  let G := NormedSpace.exp (-(β • cssHamiltonian C))
  have hpow : ∀ n : ℕ, ((t • masterGen bath) ^ n) G = if n = 0 then G else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k _ =>
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, masterGen_gibbs_eq_zero, smul_zero, map_zero]
      simp
  let evG : (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) →+
      Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
    { toFun := fun T ↦ T G
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hevG_cont : Continuous evG :=
    (ContinuousLinearMap.apply ℂ (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) G).continuous
  have hhas : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (t • masterGen bath) ^ n) G)
      (evolveState bath G t) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • masterGen bath)).map evG hevG_cont
  have hhas' : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (t • masterGen bath) ^ n) G) G := by
    have hfun : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (t • masterGen bath) ^ n) G) =
        fun n ↦ if n = 0 then G else 0 := funext fun n ↦ by
      rw [smul_apply, hpow n]
      cases n with
      | zero => simp
      | succ k => simp
    rw [hfun]
    exact hasSum_ite_eq 0 G
  exact hhas.unique hhas'

/-- The Davies master equation generator is traceless on every operator `ρ`. -/
theorem trace_masterGen_eq_zero {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) :
    (masterGen bath ρ).trace = 0 := by
  change (masterGenLinear bath ρ).trace = 0
  simp only [masterGenLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sum, smul_eq_mul]
  have h1 : (cssHamiltonian C * ρ).trace - (ρ * cssHamiltonian C).trace = 0 := by
    rw [Matrix.trace_mul_comm, sub_self]
  rw [h1, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun ω _ ↦ ?_
  have h2 : (bohrJump bath a ω * ρ * (bohrJump bath a ω)ᴴ).trace =
      (ρ * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have h3 : (((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * ρ).trace =
      (ρ * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)).trace := Matrix.trace_mul_comm _ _
  rw [h2, h3]; ring

/-- Davies time evolution is trace-preserving for all `t : ℝ`. -/
theorem trace_evolveState {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    (ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) (t : ℝ) :
    (evolveState bath ρ t).trace = ρ.trace := by
  have hpow : ∀ n : ℕ, (((t • masterGen bath) ^ n) ρ).trace = if n = 0 then ρ.trace else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, Matrix.trace_smul, trace_masterGen_eq_zero, smul_zero]
      simp
  let evTr : (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) →+ ℂ :=
    { toFun := fun T ↦ (T ρ).trace
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [Matrix.trace_add] }
  have hevTr_cont : Continuous evTr :=
    ((Matrix.traceLinearMap (Q → ZMod 2) ℂ ℂ).continuous_of_finiteDimensional).comp
      (ContinuousLinearMap.apply ℂ (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) ρ).continuous
  have hhas : HasSum (fun n : ℕ ↦ evTr ((n.factorial : ℝ)⁻¹ • (t • masterGen bath) ^ n))
      (evolveState bath ρ t).trace :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • masterGen bath)).map evTr hevTr_cont
  have hhas' : HasSum (fun n : ℕ ↦ evTr ((n.factorial : ℝ)⁻¹ • (t • masterGen bath) ^ n))
      ρ.trace := by
    have hfun : (fun n : ℕ ↦ evTr ((n.factorial : ℝ)⁻¹ • (t • masterGen bath) ^ n)) =
        fun n ↦ if n = 0 then ρ.trace else 0 := funext fun n ↦ by
      change ((((n.factorial : ℝ)⁻¹ : ℝ) • ((t • masterGen bath) ^ n) ρ)).trace = _
      rw [Matrix.trace_smul, hpow n]
      cases n with
      | zero => simp
      | succ k => simp
    rw [hfun]
    exact hasSum_ite_eq 0 ρ.trace
  exact hhas.unique hhas'

/-! #### Banach-Algebra Lie–Trotter Product Formula and Positivity Preservation -/

private lemma norm_exp_le_exp_norm {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (X : 𝔸) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have h2 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ n) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
  have hle : ∀ n : ℕ, ‖(n.factorial : ℝ)⁻¹ • X ^ n‖ ≤ (n.factorial : ℝ)⁻¹ * ‖X‖ ^ n := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le X n) (by positivity)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(n.factorial : ℝ)⁻¹ • X ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle h2.summable
  calc
    ‖NormedSpace.exp X‖ = ‖∑' n : ℕ, (n.factorial : ℝ)⁻¹ • X ^ n‖ := by rw [h1.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖(n.factorial : ℝ)⁻¹ • X ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖X‖ ^ n :=
        hsum_norm.tsum_le_tsum hle h2.summable
    _ = Real.exp ‖X‖ := h2.tsum_eq

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hshift : HasSum (fun k : ℕ ↦ ((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2))
      (NormedSpace.exp X - 1 - X) := by
    have heq : NormedSpace.exp X - 1 - X =
        NormedSpace.exp X - ∑ i ∈ Finset.range 2, (i.factorial : ℝ)⁻¹ • X ^ i := by
      simp [Finset.sum_range_succ]; abel
    rw [heq]
    exact (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • X ^ n) 2).mpr h1
  have h2 : HasSum (fun k : ℕ ↦ ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k))
      (‖X‖ ^ 2 * Real.exp ‖X‖) := by
    have hR : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) (Real.exp ‖X‖) := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖
    exact hR.mul_left (‖X‖ ^ 2)
  have hle : ∀ k : ℕ, ‖((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)‖ ≤
      ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hfac : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
    have hpow : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 * ‖X‖ ^ k := by
      rw [← pow_add, add_comm 2 k]
      exact norm_pow_le' X (by omega)
    calc
      ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2)‖
        ≤ (k.factorial : ℝ)⁻¹ * (‖X‖ ^ 2 * ‖X‖ ^ k) :=
          mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
      _ = ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) := by ring
  have hsum_norm : Summable (fun k : ℕ ↦ ‖((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle h2.summable
  calc
    ‖NormedSpace.exp X - 1 - X‖ = ‖∑' k : ℕ, ((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)‖ := by
        rw [hshift.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖((k + 2).factorial : ℝ)⁻¹ • X ^ (k + 2)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ‖X‖ ^ 2 * ((k.factorial : ℝ)⁻¹ * ‖X‖ ^ k) :=
        hsum_norm.tsum_le_tsum hle h2.summable
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ := h2.tsum_eq

private lemma norm_pow_sub_pow_le_one {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]
    (S T : 𝔸) {M : ℝ} (hM : 1 ≤ M) (hS : ‖S‖ ≤ M) (hT : ‖T‖ ≤ M) (m : ℕ) :
    ‖S ^ m - T ^ m‖ ≤ (m : ℝ) * M ^ m * ‖S - T‖ := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : S ^ (k + 1) - T ^ (k + 1) = (S - T) * S ^ k + T * (S ^ k - T ^ k) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hsplit]
    have hSk : ‖S ^ k‖ ≤ M ^ k := le_trans (norm_pow_le S k) (pow_le_pow_left₀ (norm_nonneg _) hS k)
    have h1 : ‖(S - T) * S ^ k‖ ≤ M ^ (k + 1) * ‖S - T‖ := by
      calc
        ‖(S - T) * S ^ k‖ ≤ ‖S - T‖ * ‖S ^ k‖ := norm_mul_le _ _
        _ ≤ ‖S - T‖ * M ^ k := mul_le_mul_of_nonneg_left hSk (norm_nonneg _)
        _ ≤ ‖S - T‖ * M ^ (k + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg hM0 k) hM
        _ = M ^ (k + 1) * ‖S - T‖ := mul_comm _ _
    have h2 : ‖T * (S ^ k - T ^ k)‖ ≤ (k : ℝ) * M ^ (k + 1) * ‖S - T‖ := by
      calc
        ‖T * (S ^ k - T ^ k)‖ ≤ ‖T‖ * ‖S ^ k - T ^ k‖ := norm_mul_le _ _
        _ ≤ M * ((k : ℝ) * M ^ k * ‖S - T‖) :=
            mul_le_mul hT ih (norm_nonneg _) hM0
        _ = (k : ℝ) * M ^ (k + 1) * ‖S - T‖ := by rw [pow_succ]; ring
    calc
      ‖(S - T) * S ^ k + T * (S ^ k - T ^ k)‖
        ≤ ‖(S - T) * S ^ k‖ + ‖T * (S ^ k - T ^ k)‖ := norm_add_le _ _
      _ ≤ M ^ (k + 1) * ‖S - T‖ + (k : ℝ) * M ^ (k + 1) * ‖S - T‖ := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖S - T‖ := by push_cast; ring

private lemma exp_add_of_commute_real {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {x y : 𝔸} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hxy
    ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)

private lemma exp_pow_eq_nsmul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X : 𝔸) (m : ℕ) : (NormedSpace.exp X) ^ m = NormedSpace.exp ((m : ℝ) • X) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hcomm : Commute ((k : ℝ) • X) X := (Commute.refl X).smul_left (k : ℝ)
    rw [← exp_add_of_commute_real hcomm]
    congr 1
    push_cast
    rw [add_smul, one_smul]

private lemma tendsto_lie_trotter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [Nontrivial E] (K J : E →L[ℂ] E) (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      (NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • K) *
        NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • J)) ^ (n + 1))
      atTop (𝓝 (NormedSpace.exp (t • (K + J)))) := by
  let a : ℝ := |t| * (‖K‖ + ‖J‖)
  have ha : 0 ≤ a := by positivity
  let C : ℝ :=
    t ^ 2 * (‖K‖ * ‖J‖ + (1 + |t| * ‖K‖) * ‖J‖ ^ 2 * Real.exp (|t| * ‖J‖) +
      ‖K‖ ^ 2 * Real.exp (|t| * ‖K‖) * Real.exp (|t| * ‖J‖) +
      (‖K‖ + ‖J‖) ^ 2 * Real.exp a)
  have hC0 : 0 ≤ C := by positivity
  have hbound : ∀ n : ℕ,
      ‖(NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • K) *
          NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • J)) ^ (n + 1) -
        NormedSpace.exp (t • (K + J))‖ ≤
      (C * Real.exp a) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    let m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    let h : ℝ := t / (m : ℝ)
    have hh_abs : |h| = |t| / (m : ℝ) := by rw [abs_div, abs_of_pos hm_pos]
    have hh_le : |h| ≤ |t| := by rw [hh_abs]; exact div_le_self (abs_nonneg t) hm_ge1
    let A : E →L[ℂ] E := h • K
    let B : E →L[ℂ] E := h • J
    have hA_norm : ‖A‖ = |h| * ‖K‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hB_norm : ‖B‖ = |h| * ‖J‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hAB_norm : ‖A + B‖ ≤ |h| * (‖K‖ + ‖J‖) := by
      calc
        ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
        _ = |h| * (‖K‖ + ‖J‖) := by rw [hA_norm, hB_norm]; ring
    let S : E →L[ℂ] E := NormedSpace.exp A * NormedSpace.exp B
    let T : E →L[ℂ] E := NormedSpace.exp (A + B)
    have hTm : T ^ m = NormedSpace.exp (t • (K + J)) := by
      rw [exp_pow_eq_nsmul]
      congr 1
      simp only [A, B, h, ← smul_add, smul_smul, mul_div_cancel₀ t hm_pos.ne']
    have hS_norm : ‖S‖ ≤ Real.exp (a / (m : ℝ)) := by
      calc
        ‖S‖ ≤ ‖NormedSpace.exp A‖ * ‖NormedSpace.exp B‖ := norm_mul_le _ _
        _ ≤ Real.exp ‖A‖ * Real.exp ‖B‖ :=
            mul_le_mul (norm_exp_le_exp_norm A) (norm_exp_le_exp_norm B)
              (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (‖A‖ + ‖B‖) := (Real.exp_add _ _).symm
        _ = Real.exp (a / (m : ℝ)) := by congr 1; rw [hA_norm, hB_norm, hh_abs]; ring
    have hT_norm : ‖T‖ ≤ Real.exp (a / (m : ℝ)) := by
      refine le_trans (norm_exp_le_exp_norm (A + B)) (Real.exp_le_exp.mpr ?_)
      refine le_trans hAB_norm (le_of_eq ?_)
      rw [hh_abs]; ring
    have hST : ‖S - T‖ ≤ C / ((m : ℝ) ^ 2) := by
      let RA := NormedSpace.exp A - 1 - A
      let RB := NormedSpace.exp B - 1 - B
      let RAB := NormedSpace.exp (A + B) - 1 - (A + B)
      have hdecomp : S - T = A * B + (1 + A) * RB + RA * NormedSpace.exp B - RAB := by
        have h1 : NormedSpace.exp A = 1 + A + RA := by simp [RA]
        have h2 : NormedSpace.exp B = 1 + B + RB := by simp [RB]
        have h3 : NormedSpace.exp (A + B) = 1 + (A + B) + RAB := by simp [RAB]
        change NormedSpace.exp A * NormedSpace.exp B - NormedSpace.exp (A + B) = _
        conv_lhs => rw [h1, h3]
        have hexp : (1 + A + RA) * NormedSpace.exp B =
            (1 + A) * (1 + B + RB) + RA * NormedSpace.exp B := by
          rw [← h2]; noncomm_ring
        rw [hexp]
        noncomm_ring
      rw [hdecomp]
      have hRA : ‖RA‖ ≤ h ^ 2 * (‖K‖ ^ 2 * Real.exp (|t| * ‖K‖)) := by
        refine le_trans (norm_exp_sub_one_sub_le A) ?_
        rw [hA_norm, mul_pow, sq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh_le (norm_nonneg K)))
            (sq_nonneg ‖K‖)) (sq_nonneg h)
      have hRB : ‖RB‖ ≤ h ^ 2 * (‖J‖ ^ 2 * Real.exp (|t| * ‖J‖)) := by
        refine le_trans (norm_exp_sub_one_sub_le B) ?_
        rw [hB_norm, mul_pow, sq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh_le (norm_nonneg J)))
            (sq_nonneg ‖J‖)) (sq_nonneg h)
      have hRAB : ‖RAB‖ ≤ h ^ 2 * ((‖K‖ + ‖J‖) ^ 2 * Real.exp a) := by
        refine le_trans (norm_exp_sub_one_sub_le (A + B)) ?_
        have hsq : ‖A + B‖ ^ 2 ≤ h ^ 2 * (‖K‖ + ‖J‖) ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hAB_norm 2
          rwa [mul_pow, sq_abs] at this
        have hexp : Real.exp ‖A + B‖ ≤ Real.exp a :=
          Real.exp_le_exp.mpr (le_trans hAB_norm (mul_le_mul_of_nonneg_right hh_le (by positivity)))
        calc
          ‖A + B‖ ^ 2 * Real.exp ‖A + B‖
            ≤ (h ^ 2 * (‖K‖ + ‖J‖) ^ 2) * Real.exp a :=
              mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)
          _ = h ^ 2 * ((‖K‖ + ‖J‖) ^ 2 * Real.exp a) := by ring
      have h1A : ‖(1 : E →L[ℂ] E) + A‖ ≤ 1 + |t| * ‖K‖ := by
        calc
          ‖(1 : E →L[ℂ] E) + A‖ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖A‖ := norm_add_le _ _
          _ ≤ 1 + |h| * ‖K‖ := by rw [norm_one, hA_norm]
          _ ≤ 1 + |t| * ‖K‖ := by linarith [mul_le_mul_of_nonneg_right hh_le (norm_nonneg K)]
      have hExpB : ‖NormedSpace.exp B‖ ≤ Real.exp (|t| * ‖J‖) := by
        refine le_trans (norm_exp_le_exp_norm B) (Real.exp_le_exp.mpr ?_)
        rw [hB_norm]; exact mul_le_mul_of_nonneg_right hh_le (norm_nonneg J)
      have hAB_mul : ‖A * B‖ ≤ h ^ 2 * (‖K‖ * ‖J‖) := by
        calc
          ‖A * B‖ ≤ ‖A‖ * ‖B‖ := norm_mul_le A B
          _ = |h| * |h| * (‖K‖ * ‖J‖) := by rw [hA_norm, hB_norm]; ring
          _ = h ^ 2 * (‖K‖ * ‖J‖) := by rw [← sq, sq_abs]
      have ht1 : ‖(1 + A) * RB‖ ≤
          h ^ 2 * ((1 + |t| * ‖K‖) * ‖J‖ ^ 2 * Real.exp (|t| * ‖J‖)) := by
        calc
          ‖(1 + A) * RB‖ ≤ ‖(1 : E →L[ℂ] E) + A‖ * ‖RB‖ := norm_mul_le _ _
          _ ≤ (1 + |t| * ‖K‖) * (h ^ 2 * (‖J‖ ^ 2 * Real.exp (|t| * ‖J‖))) :=
              mul_le_mul h1A hRB (norm_nonneg _) (by positivity)
          _ = h ^ 2 * ((1 + |t| * ‖K‖) * ‖J‖ ^ 2 * Real.exp (|t| * ‖J‖)) := by ring
      have ht2 : ‖RA * NormedSpace.exp B‖ ≤
          h ^ 2 * (‖K‖ ^ 2 * Real.exp (|t| * ‖K‖) * Real.exp (|t| * ‖J‖)) := by
        calc
          ‖RA * NormedSpace.exp B‖ ≤ ‖RA‖ * ‖NormedSpace.exp B‖ := norm_mul_le _ _
          _ ≤ (h ^ 2 * (‖K‖ ^ 2 * Real.exp (|t| * ‖K‖))) * Real.exp (|t| * ‖J‖) :=
              mul_le_mul hRA hExpB (norm_nonneg _) (by positivity)
          _ = h ^ 2 * (‖K‖ ^ 2 * Real.exp (|t| * ‖K‖) * Real.exp (|t| * ‖J‖)) := by ring
      have htri : ‖A * B + (1 + A) * RB + RA * NormedSpace.exp B - RAB‖ ≤
          ‖A * B‖ + ‖(1 + A) * RB‖ + ‖RA * NormedSpace.exp B‖ + ‖RAB‖ := by
        have h1 := norm_sub_le (A * B + (1 + A) * RB + RA * NormedSpace.exp B) RAB
        have h2 := norm_add_le (A * B + (1 + A) * RB) (RA * NormedSpace.exp B)
        have h3 := norm_add_le (A * B) ((1 + A) * RB)
        linarith
      calc
        ‖A * B + (1 + A) * RB + RA * NormedSpace.exp B - RAB‖
          ≤ h ^ 2 * (‖K‖ * ‖J‖ + (1 + |t| * ‖K‖) * ‖J‖ ^ 2 * Real.exp (|t| * ‖J‖) +
              ‖K‖ ^ 2 * Real.exp (|t| * ‖K‖) * Real.exp (|t| * ‖J‖) +
              (‖K‖ + ‖J‖) ^ 2 * Real.exp a) := by linarith
        _ = C / ((m : ℝ) ^ 2) := by simp only [C, h, div_pow]; ring
    rw [← hTm]
    have hM1 : 1 ≤ Real.exp (a / (m : ℝ)) := Real.one_le_exp (div_nonneg ha hm_pos.le)
    have hpowM : (Real.exp (a / (m : ℝ))) ^ m = Real.exp a := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ a hm_pos.ne']
    calc
      ‖S ^ m - T ^ m‖ ≤ (m : ℝ) * (Real.exp (a / (m : ℝ))) ^ m * ‖S - T‖ :=
          norm_pow_sub_pow_le_one S T hM1 hS_norm hT_norm m
      _ = (m : ℝ) * Real.exp a * ‖S - T‖ := by rw [hpowM]
      _ ≤ (m : ℝ) * Real.exp a * (C / ((m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hST (by positivity)
      _ = (C * Real.exp a) / (m : ℝ) := by field_simp [hm_pos.ne']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  simpa [div_eq_mul_inv] using hinv.const_mul (C * Real.exp a)

private lemma exp_matrix_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : (NormedSpace.exp M)ᴴ = NormedSpace.exp (Mᴴ) := by
  let adj : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ({ toFun := fun A ↦ Aᴴ
       map_add' := fun A B ↦ Matrix.conjTranspose_add A B
       map_smul' := fun r A ↦ by
         simp [Matrix.conjTranspose_smul] } : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
  have h1 : HasSum (fun n : ℕ ↦ adj ((n.factorial : ℝ)⁻¹ • M ^ n)) (NormedSpace.exp M)ᴴ :=
    adj.hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M)
  have h2 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (Mᴴ) ^ n) (NormedSpace.exp (Mᴴ)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Mᴴ)
  have heq : (fun n : ℕ ↦ adj ((n.factorial : ℝ)⁻¹ • M ^ n)) =
      fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • (Mᴴ) ^ n := funext fun n ↦ by
    change (((n.factorial : ℝ)⁻¹ • M ^ n))ᴴ = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_pow]
  rw [heq] at h1
  exact h1.unique h2

private lemma exp_conj_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M ρ : Matrix ι ι ℂ) (s : ℝ) :
    let K : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
      ({ toFun := fun X ↦ M * X + X * Mᴴ
         map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
         map_smul' := fun c X ↦ by simp [smul_add] } :
        Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ).toContinuousLinearMap
    NormedSpace.exp (s • K) ρ =
      NormedSpace.exp (s • M) * ρ * (NormedSpace.exp (s • M))ᴴ := by
  intro K
  let LM : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    ({ toFun := fun X ↦ M * X
       map_add' := fun X Y ↦ Matrix.mul_add M X Y
       map_smul' := fun c X ↦ by simp } :
      Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ).toContinuousLinearMap
  let RM : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
    ({ toFun := fun X ↦ X * Mᴴ
       map_add' := fun X Y ↦ Matrix.add_mul X Y Mᴴ
       map_smul' := fun c X ↦ by simp } :
      Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ).toContinuousLinearMap
  have hK : K = LM + RM := by ext X i j; rfl
  have hcomm : Commute (s • LM) (s • RM) := by
    have h1 : Commute LM RM := by
      ext X i j
      change (M * (X * Mᴴ)) i j = ((M * X) * Mᴴ) i j
      rw [Matrix.mul_assoc]
    exact (h1.smul_left s).smul_right s
  have hL_act : ∀ X : Matrix ι ι ℂ, NormedSpace.exp (s • LM) X = NormedSpace.exp (s • M) * X := by
    intro X
    have hpow : ∀ n : ℕ, ((s • LM) ^ n) X = (s • M) ^ n * X := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ih, pow_succ', Matrix.mul_assoc]
        change s • (M * ((s • M) ^ k * X)) = (s • M) * ((s • M) ^ k * X)
        rw [Matrix.smul_mul]
    let evX : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →+ Matrix ι ι ℂ :=
      { toFun := fun T ↦ T X, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let mulX : Matrix ι ι ℂ →+ Matrix ι ι ℂ :=
      { toFun := fun A ↦ A * X, map_zero' := Matrix.zero_mul X,
        map_add' := fun A B ↦ Matrix.add_mul A B X }
    have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • LM) ^ n) X)
        (NormedSpace.exp (s • LM) X) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • LM)).map evX
        (ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X).continuous
    have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • M) ^ n) * X)
        (NormedSpace.exp (s • M) * X) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • M)).map mulX (continuous_mul_const X)
    have heq : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • LM) ^ n) X) =
        fun n ↦ ((n.factorial : ℝ)⁻¹ • (s • M) ^ n) * X := funext fun n ↦ by
      rw [smul_apply, hpow n, Matrix.smul_mul]
    rw [heq] at h1
    exact h1.unique h2
  have hR_act : ∀ X : Matrix ι ι ℂ,
      NormedSpace.exp (s • RM) X = X * (NormedSpace.exp (s • M))ᴴ := by
    intro X
    have hpow : ∀ n : ℕ, ((s • RM) ^ n) X = X * (s • Mᴴ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply,
          ih, pow_succ, ← Matrix.mul_assoc]
        change s • (X * (s • Mᴴ) ^ k * Mᴴ) = X * (s • Mᴴ) ^ k * (s • Mᴴ)
        rw [Matrix.mul_smul]
    let evX : (Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ) →+ Matrix ι ι ℂ :=
      { toFun := fun T ↦ T X, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let lmulX : Matrix ι ι ℂ →+ Matrix ι ι ℂ :=
      { toFun := fun A ↦ X * A, map_zero' := Matrix.mul_zero X,
        map_add' := fun A B ↦ Matrix.mul_add X A B }
    have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • RM) ^ n) X)
        (NormedSpace.exp (s • RM) X) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • RM)).map evX
        (ContinuousLinearMap.apply ℂ (Matrix ι ι ℂ) X).continuous
    have h2 : HasSum (fun n : ℕ ↦ X * ((n.factorial : ℝ)⁻¹ • (s • Mᴴ) ^ n))
        (X * NormedSpace.exp (s • Mᴴ)) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • Mᴴ)).map lmulX (continuous_const_mul X)
    have heq : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • (s • RM) ^ n) X) =
        fun n ↦ X * ((n.factorial : ℝ)⁻¹ • (s • Mᴴ) ^ n) := funext fun n ↦ by
      rw [smul_apply, hpow n, Matrix.mul_smul]
    rw [heq] at h1
    have hres := h1.unique h2
    rwa [exp_matrix_conjTranspose, Matrix.conjTranspose_smul, star_trivial]
  rw [hK, smul_add, exp_add_of_commute_real hcomm, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, hR_act, hL_act, Matrix.mul_assoc]

/-- Davies thermal evolution preserves positive semidefiniteness for all `t ≥ 0`
(via Lie–Trotter splitting of the Lindbladian into coherent-dissipative conjugation plus jump
superoperator). -/
theorem evolveState_posSemidef {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    {ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hρ : ρ.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (evolveState bath ρ t).PosSemidef := by
  let S : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
    ∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
      (bath.rate a ω : ℂ) • ((bohrJump bath a ω)ᴴ * bohrJump bath a ω)
  have hSH : Sᴴ = S := by
    simp only [S, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let M : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
    -Complex.I • cssHamiltonian C - (1 / 2 : ℂ) • S
  have hMH : Mᴴ = Complex.I • cssHamiltonian C - (1 / 2 : ℂ) • S := by
    simp only [M, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hSH,
      (cssHamiltonian_isHermitian C).eq, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      map_div₀, map_one, map_ofNat]
  let K : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
    ({ toFun := fun X ↦ M * X + X * Mᴴ
       map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
       map_smul' := fun c X ↦ by simp [smul_add] } :
      Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →ₗ[ℂ]
        Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ).toContinuousLinearMap
  let J : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
    ({ toFun := fun X ↦ ∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
         (bath.rate a ω : ℂ) • (bohrJump bath a ω * X * (bohrJump bath a ω)ᴴ)
       map_add' := fun X Y ↦ by
         simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
       map_smul' := fun c X ↦ by
         simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
         refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
         rw [smul_comm] } :
      Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →ₗ[ℂ]
        Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ).toContinuousLinearMap
  have hL_eq : masterGen bath = K + J := by
    ext X i j
    have hX : masterGen bath X = K X + J X := by
      change masterGenLinear bath X = (M * X + X * Mᴴ) +
        ∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
          (bath.rate a ω : ℂ) • (bohrJump bath a ω * X * (bohrJump bath a ω)ᴴ)
      rw [hMH]
      have hcommH : -Complex.I • (cssHamiltonian C * X - X * cssHamiltonian C) =
          (-Complex.I • cssHamiltonian C) * X + X * (Complex.I • cssHamiltonian C) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
      have hS_part : (∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
          (bath.rate a ω : ℂ) • ((1 / 2 : ℂ) •
            (X * ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) +
              ((bohrJump bath a ω)ᴴ * bohrJump bath a ω) * X))) =
          ((1 / 2 : ℂ) • S) * X + X * ((1 / 2 : ℂ) • S) := by
        simp only [S, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum,
          Finset.smul_sum, smul_add, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1 <;>
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ω _ ↦ smul_comm _ _ _
      simp only [masterGenLinear, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hcommH]
      simp only [smul_sub, Finset.sum_sub_distrib, hS_part, M, Matrix.sub_mul, Matrix.mul_sub]
      abel
    exact congrFun (congrFun hX i) j
  have hK_pos : ∀ s : ℝ, ∀ X : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ,
      X.PosSemidef → (NormedSpace.exp (s • K) X).PosSemidef := fun s X hX ↦ by
    rw [exp_conj_action M X s]
    exact hX.mul_mul_conjTranspose_same _
  have hJ_step : ∀ X : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ,
      X.PosSemidef → (J X).PosSemidef := fun X hX ↦ by
    change (∑ a : α, ∑ ω ∈ Finset.Icc (-(f : ℤ)) (f : ℤ),
      (bath.rate a ω : ℂ) • (bohrJump bath a ω * X * (bohrJump bath a ω)ᴴ)).PosSemidef
    refine posSemidef_sum _ _ fun a _ ↦ posSemidef_sum _ _ fun ω _ ↦ ?_
    have hr : (0 : ℂ) ≤ (bath.rate a ω : ℂ) :=
      Complex.nonneg_iff.mpr ⟨bath.rate_nonneg a ω, rfl⟩
    exact (hX.mul_mul_conjTranspose_same (bohrJump bath a ω)).smul hr
  have hJ_pos : ∀ s : ℝ, 0 ≤ s → ∀ X : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ,
      X.PosSemidef → (NormedSpace.exp (s • J) X).PosSemidef := fun s hs X hX ↦ by
    have hpow : ∀ k : ℕ, (((s • J) ^ k) X).PosSemidef := fun k ↦ by
      induction k with
      | zero => simpa using hX
      | succ j ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, smul_apply]
        have hs' : (0 : ℂ) ≤ (s : ℂ) := Complex.nonneg_iff.mpr ⟨hs, rfl⟩
        have hsm : s • J (((s • J) ^ j) X) = (s : ℂ) • J (((s • J) ^ j) X) :=
          (algebraMap_smul ℂ s _).symm
        rw [hsm]
        exact (hJ_step _ ih).smul hs'
    let evX : (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ →L[ℂ] Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) →+
        Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
      { toFun := fun T ↦ T X, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hhas : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (s • J) ^ k) X)
        (NormedSpace.exp (s • J) X) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • J)).map evX
        (ContinuousLinearMap.apply ℂ (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) X).continuous
    have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k.factorial : ℝ)⁻¹ • (s • J) ^ k) X)
        atTop (𝓝 (NormedSpace.exp (s • J) X)) := hhas.tendsto_sum_nat
    refine posSemidef_of_tendsto hlim fun N ↦ posSemidef_sum _ _ fun k _ ↦ ?_
    rw [smul_apply]
    have hsm : ((k.factorial : ℝ)⁻¹ : ℝ) • ((s • J) ^ k) X =
        (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((s • J) ^ k) X := (algebraMap_smul ℂ _ _).symm
    rw [hsm]
    exact (hpow k).smul (Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg _), rfl⟩)
  have htrot := tendsto_lie_trotter K J t
  have hlim : Tendsto (fun n : ℕ ↦
      ((NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • K) *
        NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • J)) ^ (n + 1)) ρ)
      atTop (𝓝 (evolveState bath ρ t)) := by
    have h1 := (ContinuousLinearMap.apply ℂ (Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ) ρ).continuous
      |>.tendsto (NormedSpace.exp (t • (K + J)))
    simpa [evolveState, hL_eq, Function.comp_def] using h1.comp htrot
  refine posSemidef_of_tendsto hlim fun n ↦ ?_
  have hs0 : 0 ≤ t / ((n + 1 : ℕ) : ℝ) := div_nonneg ht (by positivity)
  have hstep : ∀ X : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ, X.PosSemidef →
      ((NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • K) *
        NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • J)) X).PosSemidef := fun X hX ↦
    hK_pos _ _ (hJ_pos _ hs0 X hX)
  have hiter : ∀ k : ℕ,
      (((NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • K) *
        NormedSpace.exp ((t / ((n + 1 : ℕ) : ℝ)) • J)) ^ k) ρ).PosSemidef := fun k ↦ by
    induction k with
    | zero => simpa using hρ
    | succ j ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact hstep _ ih
  exact hiter (n + 1)

/-- Davies thermal evolution maps density matrices to density matrices for all `t ≥ 0`. -/
theorem evolveState_isDensityMatrix {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    {ρ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    Cslib.Quantum.IsDensityMatrix (evolveState bath ρ t) where
  posSemidef := evolveState_posSemidef bath hρ.posSemidef ht
  trace_eq_one := by rw [trace_evolveState, hρ.trace_eq_one]

/-- **Loewner Gibbs Domination (`arXiv:2510.09218`, Appendix A)**: for any initial code-space
density matrix `ρ₀` (`Π₀ ρ₀ Π₀ = ρ₀`) and any `t ≥ 0`, `ρ(t) ≤ exp (-β H_C)` in the Loewner
order. -/
theorem evolveState_le_gibbs {C : CSSCode rowX rowZ Q} {β : ℝ} {s₀ f : ℕ} {hMax : ℝ}
    {α : Type*} [Fintype α] (bath : DaviesBath C β s₀ f hMax α)
    {ρ₀ : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ}
    (hρ₀ : Cslib.Quantum.IsDensityMatrix ρ₀)
    (hcode : syndromeProj C (0, 0) * ρ₀ * syndromeProj C (0, 0) = ρ₀)
    {t : ℝ} (ht : 0 ≤ t) :
    (NormedSpace.exp (-(β • cssHamiltonian C)) - evolveState bath ρ₀ t).PosSemidef := by
  have h1 : (syndromeProj C (0, 0) - ρ₀).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · change (syndromeProj C (0, 0) - ρ₀)ᴴ = syndromeProj C (0, 0) - ρ₀
      rw [Matrix.conjTranspose_sub, syndromeProj_isHermitian, hρ₀.posSemidef.isHermitian.eq]
    · let y : (Q → ZMod 2) → ℂ := syndromeProj C (0, 0) *ᵥ x
      have hLHS : star x ⬝ᵥ (syndromeProj C (0, 0) *ᵥ x) = star y ⬝ᵥ y := by
        have hsq : syndromeProj C (0, 0) = (syndromeProj C (0, 0))ᴴ * syndromeProj C (0, 0) := by
          rw [syndromeProj_isHermitian, syndromeProj_mul]; simp
        nth_rw 1 [hsq]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      have hRHS : star x ⬝ᵥ (ρ₀ *ᵥ x) = star y ⬝ᵥ (ρ₀ *ᵥ y) := by
        nth_rw 1 [← hcode]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← syndromeProj_isHermitian C (0, 0), Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
          syndromeProj_isHermitian]
      rw [Matrix.sub_mulVec, dotProduct_sub, hLHS, hRHS]
      let U : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
        (hρ₀.posSemidef.isHermitian.eigenvectorUnitary : Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ)
      have hU := hρ₀.posSemidef.isHermitian.eigenvectorUnitary.prop
      have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
      have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
      let lam : (Q → ZMod 2) → ℝ := hρ₀.posSemidef.isHermitian.eigenvalues
      have hspec : ρ₀ = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := by
        simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hρ₀.posSemidef.isHermitian.spectral_theorem
      have hlam_le_one : ∀ i, lam i ≤ 1 := fun i ↦ by
        have htr : ρ₀.trace.re = 1 := by rw [hρ₀.trace_eq_one, Complex.one_re]
        rw [hspec, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal] at htr
        have hsum : ∑ j : Q → ZMod 2, lam j = 1 := by simpa [Complex.re_sum] using htr
        rw [← hsum]
        exact Finset.single_le_sum (fun j _ ↦ hρ₀.posSemidef.eigenvalues_nonneg j)
          (Finset.mem_univ i)
      let z : (Q → ZMod 2) → ℂ := Uᴴ *ᵥ y
      have hnorm_eq : star y ⬝ᵥ y = star z ⬝ᵥ z := by
        symm
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
          Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      have hquad_eq :
          star y ⬝ᵥ (ρ₀ *ᵥ y) = ∑ i : Q → ZMod 2, (lam i : ℂ) * (star (z i) * z i) := by
        rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec,
          show star y ᵥ* U = star z by
            symm; rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]]
        simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Pi.star_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hnorm_eq, hquad_eq]
      have hdiff : star z ⬝ᵥ z - ∑ i : Q → ZMod 2, (lam i : ℂ) * (star (z i) * z i) =
          ∑ i : Q → ZMod 2, (((1 - lam i) * Complex.normSq (z i) : ℝ) : ℂ) := by
        rw [dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnsq : star (z i) * z i = (Complex.normSq (z i) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        simp only [Pi.star_apply, hnsq]; push_cast; ring
      rw [hdiff, ← Complex.ofReal_sum]
      exact Complex.nonneg_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦
        mul_nonneg (sub_nonneg.mpr (hlam_le_one i)) (Complex.normSq_nonneg _), rfl⟩
  have h2 : (NormedSpace.exp (-(β • cssHamiltonian C)) - syndromeProj C (0, 0)).PosSemidef := by
    rw [exp_neg_beta_cssHamiltonian]
    have hsplit : (∑ s : (rowZ → ZMod 2) × (rowX → ZMod 2),
          (Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s) -
          syndromeProj C (0, 0) =
        ∑ s ∈ Finset.univ.erase (0, 0),
          (Real.exp (-β * (syndromeEnergy s : ℝ)) : ℂ) • syndromeProj C s := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((0 : rowZ → ZMod 2), (0 : rowX → ZMod 2)))]
      simp [syndromeEnergy_mk]
    rw [hsplit]
    exact posSemidef_sum _ _ fun s _ ↦
      (syndromeProj_posSemidef C s).smul (Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le, rfl⟩)
  have hinit : (NormedSpace.exp (-(β • cssHamiltonian C)) - ρ₀).PosSemidef := by
    rw [show NormedSpace.exp (-(β • cssHamiltonian C)) - ρ₀ =
        (NormedSpace.exp (-(β • cssHamiltonian C)) - syndromeProj C (0, 0)) +
          (syndromeProj C (0, 0) - ρ₀) by abel]
    exact h2.add h1
  have hev := evolveState_posSemidef bath hinit ht
  have hlin : evolveState bath (NormedSpace.exp (-(β • cssHamiltonian C)) - ρ₀) t =
      NormedSpace.exp (-(β • cssHamiltonian C)) - evolveState bath ρ₀ t := by
    simp only [evolveState, map_sub]
    rw [show NormedSpace.exp (t • masterGen bath) (NormedSpace.exp (-(β • cssHamiltonian C))) =
        NormedSpace.exp (-(β • cssHamiltonian C)) from evolveState_gibbs bath t]
  rwa [hlin] at hev

end MasterEquation

end Papers.arxiv_2510_09218
