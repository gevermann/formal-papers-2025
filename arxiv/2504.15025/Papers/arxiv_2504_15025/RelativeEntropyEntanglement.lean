module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Álvaro Yángüez, "Quantum
   pseudoresources imply cryptography", arXiv:2504.15025, https://arxiv.org/abs/2504.15025, DOI:
   https://doi.org/10.62056/ahbngyl7s. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_15025.RelativeEntropyResource
public import Mathlib.Analysis.Subadditive

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Lagrange

/-!
# Regularised Relative Entropy of Entanglement and Lemma 2.16 (`arXiv:2504.15025`, §§2.3, 2.5)

This module formalizes Definition 2.8 (`main.tex:309–315`: relative entropy of entanglement
`E_R(ρ_{AB})` and its Fekete-convergent regularisation `E_R^∞(ρ_{AB})`) and Lemma 2.16
(`lem:mixFannes`, `main.tex:399–406`: Winter's continuity inequality for `E_R^∞`). All proofs use
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `relativeEntropyOfEntanglement`, `bipartiteTensor`, `bipartitePower`,
  `regularisedRelativeEntropyOfEntanglement`

## Main results

* `relativeEntropyOfEntanglement_pureState_le_entanglementEntropy`,
  `relativeEntropyOfEntanglement_le_logb_min`
* `tendsto_relativeEntropyOfEntanglement_bipartitePower_div`
* `winter_regularisedRelativeEntropyOfEntanglement_continuity_min`,
  `winter_regularisedRelativeEntropyOfEntanglement_continuity`
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

/-! ### Relative entropy of entanglement, Fekete regularisation, and Lemma 2.16 (`lem:mixFannes`) -/

section RelativeEntropyEntanglement

/-- **Relative entropy of entanglement** (`main.tex:314`):
`E_R(ρ_{AB}) = inf_{σ ∈ Sep(A:B)} D(ρ_{AB} ‖ σ_{AB})` in bits. -/
noncomputable def relativeEntropyOfEntanglement {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  relativeEntropyOfResource (separableStates ι κ) ρ

theorem relativeEntropyOfEntanglement_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    relativeEntropyOfEntanglement ρ = relativeEntropyOfResource (separableStates ι κ) ρ := by
  rfl

/-- The maximally mixed bipartite state is positive definite and separable. -/
theorem exists_posDef_separable {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] :
    ∃ σ₀ ∈ separableStates ι κ, σ₀.PosDef := by
  classical
  refine ⟨(Fintype.card (ι × κ) : ℂ)⁻¹ • (1 : Matrix (ι × κ) (ι × κ) ℂ),
    isSeparable_iff_mem_separableStates.mp isSeparable_maximallyMixed, ?_⟩
  have hc_pos : (0 : ℝ) < (Fintype.card (ι × κ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have h1 : ((Fintype.card (ι × κ) : ℂ)⁻¹ • (1 : Matrix (ι × κ) (ι × κ) ℂ)) =
      ((Fintype.card (ι × κ) : ℝ)⁻¹ : ℝ) • (1 : Matrix (ι × κ) (ι × κ) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [h1]
  exact PosDef.one.smul hc_pos

theorem relativeEntropyOfEntanglement_nonneg {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ relativeEntropyOfEntanglement ρ :=
  relativeEntropyOfResource_nonneg (fun _ h => isDensityMatrix_of_mem_separableStates h) hρ

theorem relativeEntropyOfEntanglement_eq_zero_of_isSeparable {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsSeparable ρ) :
    relativeEntropyOfEntanglement ρ = 0 :=
  relativeEntropyOfResource_eq_zero_of_mem (fun _ h => isDensityMatrix_of_mem_separableStates h)
    (isSeparable_iff_mem_separableStates.mp hρ)

theorem relativeEntropyOfEntanglement_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsSeparable σ) {r : ℝ}
    (hr : relativeEntropyBits ρ σ = (r : WithTop ℝ)) :
    relativeEntropyOfEntanglement ρ ≤ r :=
  relativeEntropyOfResource_le (fun _ h => (isDensityMatrix_of_mem_separableStates h).posSemidef)
    ⟨1, fun _ h => by rw [(isDensityMatrix_of_mem_separableStates h).trace_eq_one]; simp⟩ hρ
    (isSeparable_iff_mem_separableStates.mp hσ) hr

/-- Action of the continuous functional calculus on an eigenvector of a Hermitian matrix. -/
private theorem cfc_mulVec_of_mulVec_eq_smul {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : α → ℂ} {c : ℝ}
    (heig : A *ᵥ v = (c : ℂ) • v) :
    cfc f A *ᵥ v = (f c : ℂ) • v := by
  have hT : (spectrum ℝ A ∪ {c}).Finite := A.finite_real_spectrum.union (Set.finite_singleton c)
  let P := Lagrange.interpolate hT.toFinset id f
  have hP : ∀ r ∈ spectrum ℝ A ∪ {c}, P.eval r = f r := fun r hr =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hcfc : cfc f A = Polynomial.aeval A P := by
    rw [← cfc_polynomial P A hA.isSelfAdjoint]
    exact cfc_congr fun r hr => (hP r (Or.inl hr)).symm
  have haeval : ∀ Q : Polynomial ℝ, (Polynomial.aeval A Q) *ᵥ v = ((Q.eval c : ℝ) : ℂ) • v := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, add_mulVec, ihp, ihq, Polynomial.eval_add, Complex.ofReal_add, add_smul]
    | monomial n r =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, smul_mulVec]
      have hpow : ∀ k : ℕ, (A ^ k) *ᵥ v = ((c ^ k : ℝ) : ℂ) • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, pow_succ',
            Complex.ofReal_mul, mul_comm (c : ℂ)]
      rw [hpow n, Complex.ofReal_mul]
      ext i; simp [Complex.real_smul, mul_assoc]
  rw [hcfc, haeval P, hP c (Or.inr rfl)]

/-- For any bipartite pure state `|ψ⟩⟨ψ|`, `E_R(|ψ⟩⟨ψ|) ≤ E_{A/B}(|ψ⟩⟨ψ|) = S(Tr_B |ψ⟩⟨ψ|)`. -/
theorem relativeEntropyOfEntanglement_pureState_le_entanglementEntropy {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ψ : EuclideanSpace ℂ (ι × κ)} (hψ : ‖ψ‖ = 1) :
    relativeEntropyOfEntanglement (pureState ψ) ≤ entanglementEntropy (pureState ψ) := by
  let ρA : Matrix ι ι ℂ := Cslib.Quantum.partialTraceRight (pureState ψ)
  have hψ_dens : IsDensityMatrix (pureState ψ) := isDensityMatrix_pureState hψ
  have hρA_dens : IsDensityMatrix ρA := isDensityMatrix_partialTraceRight hψ_dens
  let hH := hρA_dens.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  let lam : ι → ℝ := hH.eigenvalues
  have hU_star : Uᴴ * U = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let M : Matrix ι κ ℂ := Matrix.of fun a b => ψ.ofLp (a, b)
  have hMM : M * Mᴴ = ρA := by
    ext a a'
    simp only [M, ρA, Matrix.mul_apply, conjTranspose_apply, of_apply,
      Cslib.Quantum.partialTraceRight_apply, pureState_apply]
  let N : Matrix ι κ ℂ := Uᴴ * M
  have hNN : N * Nᴴ = diagonal fun i => (lam i : ℂ) := by
    have hspec : ρA = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
      simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
    dsimp only [N]
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc M,
      hMM, hspec]
    calc
      Uᴴ * (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ * U)
        = (Uᴴ * U) * diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal fun i => (lam i : ℂ) := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  let S : Finset ι := Finset.univ.filter fun i => 0 < lam i
  have hsum_lam : ∑ i ∈ S, lam i = 1 := by
    have hall : ∑ i : ι, lam i = 1 := by
      have h1 := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      simp only [hρA_dens.trace_eq_one, Complex.one_re, Complex.re_sum,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at h1
      exact h1.symm
    rw [← hall]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hρA_dens.posSemidef.eigenvalues_nonneg i)
  let uVec : ι → EuclideanSpace ℂ ι := fun i => WithLp.toLp 2 fun a => U a i
  let vVec : ι → EuclideanSpace ℂ κ := fun i =>
    WithLp.toLp 2 fun b => ((Real.sqrt (lam i))⁻¹ : ℂ) * N i b
  have hu_dot : ∀ i j : ι, star (uVec i).ofLp ⬝ᵥ (uVec j).ofLp = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hU_star i) j
    simpa [uVec, Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using h
  have hN_dot : ∀ i j : ι,
      star (fun b => N i b) ⬝ᵥ (fun b => N j b) = if i = j then (lam i : ℂ) else 0 := by
    intro i j
    have h := congrFun (congrFun hNN j) i
    simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply] at h
    have hcomm : ∑ b : κ, star (N i b) * N j b = ∑ b : κ, N j b * star (N i b) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [dotProduct]
    change ∑ b : κ, star (N i b) * N j b = _
    rw [hcomm, h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hv_dot : ∀ i ∈ S, ∀ j ∈ S,
      star (vVec i).ofLp ⬝ᵥ (vVec j).ofLp = if i = j then 1 else 0 := by
    intro i hi j hj
    have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
    have hlj : 0 < lam j := (Finset.mem_filter.mp hj).2
    have hfactor : star (vVec i).ofLp ⬝ᵥ (vVec j).ofLp =
        ((Real.sqrt (lam i))⁻¹ : ℂ) * ((Real.sqrt (lam j))⁻¹ : ℂ) *
          (star (fun b => N i b) ⬝ᵥ (fun b => N j b)) := by
      simp only [vVec, dotProduct, Pi.star_apply, star_mul', Complex.star_def, map_inv₀,
        Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfactor, hN_dot i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hsq : (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹ * lam i = 1 := by
        have hs : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hli).ne'
        field_simp [hs]
        rw [sq]
        exact (Real.mul_self_sqrt hli.le).symm
      exact_mod_cast hsq
    · simp [hij]
  let wVec : ι → EuclideanSpace ℂ (ι × κ) := fun i =>
    WithLp.toLp 2 fun p : ι × κ => (uVec i).ofLp p.1 * (vVec i).ofLp p.2
  have hw_dot : ∀ i ∈ S, ∀ j ∈ S,
      star (wVec i).ofLp ⬝ᵥ (wVec j).ofLp = if i = j then 1 else 0 := by
    intro i hi j hj
    have hfact : star (wVec i).ofLp ⬝ᵥ (wVec j).ofLp =
        (star (uVec i).ofLp ⬝ᵥ (uVec j).ofLp) * (star (vVec i).ofLp ⬝ᵥ (vVec j).ofLp) := by
      simp only [wVec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, star_mul']
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfact, hu_dot i j, hv_dot i hi j hj]
    by_cases hij : i = j <;> simp [hij]
  have hw_pure : ∀ i : ι, pureState (wVec i) = pureState (uVec i) ⊗ₖ pureState (vVec i) := by
    intro i
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [pureState_apply, kroneckerMap_apply, wVec, star_mul']
    ring
  have hN_zero : ∀ i : ι, i ∉ S → ∀ b : κ, N i b = 0 := by
    intro i hi b
    have hli0 : lam i = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hρA_dens.posSemidef.eigenvalues_nonneg i)
    have hsum0 : ∑ k : κ, ‖N i k‖ ^ 2 = 0 := by
      have h := congrArg Complex.re (hN_dot i i)
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re, ↓reduceIte, hli0] at h
      exact h
    have hb0 : ‖N i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum0 b (Finset.mem_univ b)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hb0)
  have hψ_expand : ψ.ofLp = ∑ i ∈ S, ((Real.sqrt (lam i) : ℝ) : ℂ) • (wVec i).ofLp := by
    ext ⟨a, b⟩
    have hUN : (U * N) a b = ψ.ofLp (a, b) := by
      dsimp only [N]
      rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
      rfl
    rw [← hUN, Matrix.mul_apply, Finset.sum_apply]
    symm
    calc
      ∑ i ∈ S, ((Real.sqrt (lam i) : ℂ) • (wVec i).ofLp) (a, b)
        = ∑ i ∈ S, U a i * N i b := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
          have hs : (Real.sqrt (lam i) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hli).ne'
          simp only [Pi.smul_apply, smul_eq_mul, wVec, uVec, vVec]
          calc
            (Real.sqrt (lam i) : ℂ) * (U a i * ((Real.sqrt (lam i) : ℂ)⁻¹ * N i b))
              = ((Real.sqrt (lam i) : ℂ) * (Real.sqrt (lam i) : ℂ)⁻¹) * (U a i * N i b) := by ring
            _ = U a i * N i b := by rw [mul_inv_cancel₀ hs, one_mul]
      _ = ∑ i : ι, U a i * N i b := by
          refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
          rw [hN_zero i hi b, mul_zero]
  let σ : Matrix (ι × κ) (ι × κ) ℂ := ∑ i ∈ S, lam i • pureState (wVec i)
  have hσ_sep : IsSeparable σ := by
    rw [isSeparable_iff_mem_separableStates]
    refine convex_separableStates.sum_mem (fun i _ => hρA_dens.posSemidef.eigenvalues_nonneg i)
      hsum_lam fun i hi => ?_
    rw [hw_pure i]
    have hu_norm : ‖uVec i‖ = 1 := by
      have hsq : ‖uVec i‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (hu_dot i i)
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re, ↓reduceIte, Complex.one_re] at h
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using h
      nlinarith [norm_nonneg (uVec i)]
    have hv_norm : ‖vVec i‖ = 1 := by
      have hsq : ‖vVec i‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (hv_dot i hi i hi)
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re, ↓reduceIte, Complex.one_re] at h
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs] using h
      nlinarith [norm_nonneg (vVec i)]
    exact isSeparable_iff_mem_separableStates.mp
      (isSeparable_kronecker (isDensityMatrix_pureState hu_norm)
        (isDensityMatrix_pureState hv_norm))
  have hσ_dens : IsDensityMatrix σ := isDensityMatrix_of_isSeparable hσ_sep
  have hσ_eig : ∀ i ∈ S, σ *ᵥ (wVec i).ofLp = (lam i : ℂ) • (wVec i).ofLp := by
    intro i hi
    dsimp only [σ]
    rw [sum_mulVec, Finset.sum_eq_single i]
    · rw [smul_mulVec]
      ext p
      have hpw : (pureState (wVec i) *ᵥ (wVec i).ofLp) p = (wVec i).ofLp p := by
        simp only [mulVec, pureState_apply]
        calc
          ∑ q, (wVec i).ofLp p * star ((wVec i).ofLp q) * (wVec i).ofLp q
            = (wVec i).ofLp p * (star (wVec i).ofLp ⬝ᵥ (wVec i).ofLp) := by
              rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by
                simp only [Pi.star_apply]; ring
          _ = (wVec i).ofLp p := by rw [hw_dot i hi i hi]; simp
      simp [hpw, Complex.real_smul]
    · intro j hj hji
      rw [smul_mulVec]
      ext p
      have hpw : (pureState (wVec j) *ᵥ (wVec i).ofLp) p = 0 := by
        simp only [mulVec, pureState_apply]
        calc
          ∑ q, (wVec j).ofLp p * star ((wVec j).ofLp q) * (wVec i).ofLp q
            = (wVec j).ofLp p * (star (wVec j).ofLp ⬝ᵥ (wVec i).ofLp) := by
              rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by
                simp only [Pi.star_apply]; ring
          _ = 0 := by rw [hw_dot j hj i hi, ite_eq_right hji, mul_zero]
      simp [hpw]
    · intro hni; exact absurd hi hni
  have hsupp : SupportLE (pureState ψ) σ := by
    intro x hx
    have hdot_zero : ∀ i ∈ S, star (wVec i).ofLp ⬝ᵥ x = 0 := by
      intro i hi
      have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
      have h1 : star (σ *ᵥ (wVec i).ofLp) ⬝ᵥ x = 0 := by
        rw [star_mulVec, ← dotProduct_mulVec, hσ_dens.posSemidef.isHermitian.eq, hx,
          dotProduct_zero]
      rw [hσ_eig i hi] at h1
      have h2 : (lam i : ℂ) * (star (wVec i).ofLp ⬝ᵥ x) = 0 := by
        simpa only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
          Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, mul_assoc] using h1
      exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hli.ne')
    have hψx : star ψ.ofLp ⬝ᵥ x = 0 := by
      rw [hψ_expand, star_sum, sum_dotProduct]
      exact Finset.sum_eq_zero fun i hi => by
        have h : star ((Real.sqrt (lam i) : ℂ) • (wVec i).ofLp) ⬝ᵥ x =
            (Real.sqrt (lam i) : ℂ) * (star (wVec i).ofLp ⬝ᵥ x) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]
        rw [h, hdot_zero i hi, mul_zero]
    ext p
    simp only [mulVec, pureState_apply, Pi.zero_apply]
    calc
      ∑ q, ψ.ofLp p * star (ψ.ofLp q) * x q = ψ.ofLp p * (star ψ.ofLp ⬝ᵥ x) := by
        rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by
          simp only [Pi.star_apply]; ring
      _ = 0 := by rw [hψx, mul_zero]
  have hrel : relativeEntropyBitsReal (pureState ψ) σ = entanglementEntropy (pureState ψ) := by
    have hSψ : Cslib.Quantum.vonNeumannEntropy (pureState ψ) = 0 := by
      have h1 := vonNeumannEntropy_eq_matrix_div_log_two hψ_dens.posSemidef.isHermitian
      have h2 : (pureState ψ).vonNeumannEntropy = 0 := by
        have hself : pureState ψ * pureState ψ = pureState ψ :=
          pureState_mul_self_of_norm_eq_one ψ hψ
        let hHψ := hψ_dens.posSemidef.isHermitian
        rw [hHψ.vonNeumannEntropy_eq_sum_negMulLog]
        refine Finset.sum_eq_zero fun i _ => ?_
        have heig := hHψ.mulVec_eigenvectorBasis i
        have hne : (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp ≠ 0 := by
          intro hz
          have hnorm := hHψ.eigenvectorBasis.orthonormal.1 i
          have h0 : hHψ.eigenvectorBasis i = 0 := by
            ext p; exact congrFun hz p
          rw [h0, norm_zero] at hnorm
          exact zero_ne_one hnorm
        have hsq : ((hHψ.eigenvalues i * hHψ.eigenvalues i : ℝ) : ℂ) •
              (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp =
            (hHψ.eigenvalues i : ℂ) •
              (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp := by
          have h1 : (pureState ψ * pureState ψ) *ᵥ
              (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp =
              pureState ψ *ᵥ (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp := by
            rw [hself]
          rw [← mulVec_mulVec] at h1
          have heig' : pureState ψ *ᵥ
              (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp =
              (hHψ.eigenvalues i : ℂ) •
                (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp := by
            simpa [RCLike.ofReal_eq_complex_ofReal] using heig
          rw [heig', mulVec_smul, heig', smul_smul, ← Complex.ofReal_mul] at h1
          exact h1
        have hsub : ((hHψ.eigenvalues i * hHψ.eigenvalues i - hHψ.eigenvalues i : ℝ) : ℂ) •
            (hHψ.eigenvectorBasis i : EuclideanSpace ℂ (ι × κ)).ofLp = 0 := by
          rw [Complex.ofReal_sub, sub_smul, sub_eq_zero]
          exact hsq
        have hzero : hHψ.eigenvalues i * hHψ.eigenvalues i - hHψ.eigenvalues i = 0 :=
          Complex.ofReal_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)
        have hfac : hHψ.eigenvalues i * (hHψ.eigenvalues i - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hr0 | hr1
        · rw [hr0, Real.negMulLog_zero]
        · rw [sub_eq_zero.mp hr1, Real.negMulLog_one]
      rw [h1, h2, zero_div]
    have hcfc_ψ : cfc Real.log σ *ᵥ ψ.ofLp =
        ∑ i ∈ S, ((Real.sqrt (lam i) * Real.log (lam i) : ℝ) : ℂ) • (wVec i).ofLp := by
      rw [hψ_expand, mulVec_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mulVec_smul, cfc_mulVec_of_mulVec_eq_smul hσ_dens.posSemidef.isHermitian Real.log
        (hσ_eig i hi), smul_smul, Complex.ofReal_mul]
    have hcross : (pureState ψ * cfc Real.log σ).trace.re =
        ∑ i ∈ S, lam i * Real.log (lam i) := by
      rw [trace_mul_comm, trace_mul_pureState, hcfc_ψ, hψ_expand, star_sum, sum_dotProduct]
      have hinner : ∑ i ∈ S, star ((Real.sqrt (lam i) : ℂ) • (wVec i).ofLp) ⬝ᵥ
            (∑ j ∈ S, ((Real.sqrt (lam j) * Real.log (lam j) : ℝ) : ℂ) • (wVec j).ofLp) =
          ∑ i ∈ S, ((lam i * Real.log (lam i) : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hli : 0 < lam i := (Finset.mem_filter.mp hi).2
        rw [dotProduct_sum, Finset.sum_eq_single i]
        · have hsmul : star ((Real.sqrt (lam i) : ℂ) • (wVec i).ofLp) ⬝ᵥ
              (((Real.sqrt (lam i) * Real.log (lam i) : ℝ) : ℂ) • (wVec i).ofLp) =
              ((Real.sqrt (lam i) * (Real.sqrt (lam i) * Real.log (lam i)) : ℝ) : ℂ) *
                (star (wVec i).ofLp ⬝ᵥ (wVec i).ofLp) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [hsmul, hw_dot i hi i hi, ite_eq_left rfl, mul_one, ← mul_assoc,
            Real.mul_self_sqrt hli.le]
        · intro j hj hji
          have hsmul : star ((Real.sqrt (lam i) : ℂ) • (wVec i).ofLp) ⬝ᵥ
              (((Real.sqrt (lam j) * Real.log (lam j) : ℝ) : ℂ) • (wVec j).ofLp) =
              ((Real.sqrt (lam i) * (Real.sqrt (lam j) * Real.log (lam j)) : ℝ) : ℂ) *
                (star (wVec i).ofLp ⬝ᵥ (wVec j).ofLp) := by
            simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
              Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
          rw [hsmul, hw_dot i hi j hj, ite_eq_right hji.symm, mul_zero]
        · intro hni; exact absurd hi hni
      rw [hinner, Complex.re_sum]
      simp only [Complex.ofReal_re]
    have hSρA : ρA.vonNeumannEntropy = -∑ i ∈ S, lam i * Real.log (lam i) := by
      rw [hH.vonNeumannEntropy_eq_sum_negMulLog]
      have hsub : ∑ i : ι, Real.negMulLog (lam i) = ∑ i ∈ S, Real.negMulLog (lam i) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        rw [le_antisymm hi (hρA_dens.posSemidef.eigenvalues_nonneg i), Real.negMulLog_zero]
      rw [hsub, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp only [Real.negMulLog]; ring
    rw [relativeEntropyBitsReal_eq, relativeEntropyReal, Matrix.mul_sub, trace_sub, Complex.sub_re,
      sub_div]
    have h1 : (pureState ψ * cfc Real.log (pureState ψ)).trace.re / Real.log 2 = 0 := by
      have hEq : Cslib.Quantum.vonNeumannEntropy (pureState ψ) =
          -((pureState ψ * cfc Real.log (pureState ψ)).trace.re / Real.log 2) := by
        rw [Cslib.Quantum.vonNeumannEntropy]; ring
      linarith
    rw [h1, zero_sub, hcross, entanglementEntropy_eq,
      vonNeumannEntropy_eq_matrix_div_log_two hH, hSρA]
    ring
  rw [← hrel]
  exact relativeEntropyOfEntanglement_le hψ_dens hσ_sep (relativeEntropyBits_of_supportLE hsupp)

/-- `E_R(ρ_{AB}) ≤ log₂ |ι|` for every bipartite density matrix `ρ` on `ι × κ`. -/
theorem relativeEntropyOfEntanglement_le_logb_left {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement ρ ≤ Real.logb 2 (Fintype.card ι) := by
  let hH := hρ.posSemidef.isHermitian
  let U : Matrix (ι × κ) (ι × κ) ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  let vec : ι × κ → EuclideanSpace ℂ (ι × κ) := fun k => WithLp.toLp 2 fun p => U p k
  have hU_star : Uᴴ * U = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hvec_norm : ∀ k : ι × κ, ‖vec k‖ = 1 := by
    intro k
    have h1 := congrArg Complex.re (congrFun (congrFun hU_star k) k)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re] at h1
    have hsq : ‖vec k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [vec, Real.norm_eq_abs] using h1
    nlinarith [norm_nonneg (vec k)]
  have hρ_sum : ρ = ∑ k : ι × κ, lam k • pureState (vec k) := by
    have hspec : ρ = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
      simpa only [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
        Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
    rw [hspec]
    ext a b
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_diagonal, conjTranspose_apply, Matrix.smul_apply, pureState_apply, vec,
      Complex.real_smul]
    ring
  have hlam_nn : ∀ k : ι × κ, 0 ≤ lam k := fun k => hρ.posSemidef.eigenvalues_nonneg k
  have hlam_sum : ∑ k : ι × κ, lam k = 1 := by
    have h1 := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    simp only [hρ.trace_eq_one, Complex.one_re, Complex.re_sum, RCLike.ofReal_eq_complex_ofReal,
      Complex.ofReal_re] at h1
    exact h1.symm
  have hconv_finset : ∀ (s : Finset (ι × κ)) (w : ι × κ → ℝ),
      (∀ k ∈ s, 0 ≤ w k) → ∑ k ∈ s, w k = 1 →
      relativeEntropyOfEntanglement (∑ k ∈ s, w k • pureState (vec k)) ≤
        ∑ k ∈ s, w k * relativeEntropyOfEntanglement (pureState (vec k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ h; simp at h
    | @insert a t ha ih =>
      intro w hw hsum
      simp only [Finset.sum_insert ha] at hsum ⊢
      have hwa : 0 ≤ w a := hw a (Finset.mem_insert_self a t)
      have hwt : 0 ≤ ∑ k ∈ t, w k :=
        Finset.sum_nonneg fun k hk => hw k (Finset.mem_insert_of_mem hk)
      rcases hwt.eq_or_lt with ht0 | ht_pos
      · have hw_zero : ∀ k ∈ t, w k = 0 := fun k hk =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hw j (Finset.mem_insert_of_mem hj)).mp
            ht0.symm k hk
        have hwa1 : w a = 1 := by linarith
        have hsum_mat : ∑ k ∈ t, w k • pureState (vec k) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hw_zero k hk, zero_smul]
        have hsum_val : ∑ k ∈ t, w k * relativeEntropyOfEntanglement (pureState (vec k)) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [hw_zero k hk, zero_mul]
        rw [hwa1, one_smul, one_mul, hsum_mat, hsum_val, add_zero, add_zero]
      · let p := ∑ k ∈ t, w k
        have hp_le1 : p ≤ 1 := by linarith
        have h1p : 1 - p = w a := by dsimp only [p]; linarith
        let w' : ι × κ → ℝ := fun k => w k / p
        have hw'_nn : ∀ k ∈ t, 0 ≤ w' k := fun k hk =>
          div_nonneg (hw k (Finset.mem_insert_of_mem hk)) ht_pos.le
        have hw'_sum : ∑ k ∈ t, w' k = 1 := by
          dsimp only [w']
          rw [← Finset.sum_div, div_self ht_pos.ne']
        have hrest_dens : IsDensityMatrix (∑ k ∈ t, w' k • pureState (vec k)) := by
          refine ⟨posSemidef_sum _ fun k hk =>
            (posSemidef_pureState _).smul (hw'_nn k hk), ?_⟩
          rw [trace_sum]
          have h1 : ∑ k ∈ t, (w' k • pureState (vec k)).trace = ∑ k ∈ t, (w' k : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [trace_smul, trace_pureState, hvec_norm k, one_pow, Complex.ofReal_one,
              Complex.real_smul, mul_one]
          rw [h1, ← Complex.ofReal_sum, hw'_sum, Complex.ofReal_one]
        have hrew : w a • pureState (vec a) + ∑ k ∈ t, w k • pureState (vec k) =
            (1 - p) • pureState (vec a) + p • (∑ k ∈ t, w' k • pureState (vec k)) := by
          rw [h1p, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul]
          dsimp only [w']
          rw [mul_div_cancel₀ _ ht_pos.ne']
        rw [hrew]
        have hmix := relativeEntropyOfResource_mixture_le
          (fun _ h => (isDensityMatrix_of_mem_separableStates h).posSemidef) convex_separableStates
          ⟨1, fun _ h => by rw [(isDensityMatrix_of_mem_separableStates h).trace_eq_one]; simp⟩
          exists_posDef_separable (isDensityMatrix_pureState (hvec_norm a)) hrest_dens
          ht_pos.le hp_le1
        have hih := ih w' hw'_nn hw'_sum
        have hp_ne : p ≠ 0 := ht_pos.ne'
        have hmul_ih : p * relativeEntropyOfEntanglement (∑ k ∈ t, w' k • pureState (vec k)) ≤
            ∑ k ∈ t, w k * relativeEntropyOfEntanglement (pureState (vec k)) := by
          calc
            p * relativeEntropyOfEntanglement (∑ k ∈ t, w' k • pureState (vec k))
              ≤ p * ∑ k ∈ t, w' k * relativeEntropyOfEntanglement (pureState (vec k)) :=
                mul_le_mul_of_nonneg_left hih ht_pos.le
            _ = ∑ k ∈ t, w k * relativeEntropyOfEntanglement (pureState (vec k)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                dsimp only [w']; field_simp [hp_ne]
        change relativeEntropyOfEntanglement _ ≤
          (1 - p) * relativeEntropyOfEntanglement _ + p * relativeEntropyOfEntanglement _ at hmix
        rw [h1p] at hmix ⊢
        linarith
  have hpure_le : ∀ k : ι × κ,
      relativeEntropyOfEntanglement (pureState (vec k)) ≤ Real.logb 2 (Fintype.card ι) := by
    intro k
    refine (relativeEntropyOfEntanglement_pureState_le_entanglementEntropy (hvec_norm k)).trans ?_
    rw [entanglementEntropy_eq]
    have hmarg : IsDensityMatrix (Cslib.Quantum.partialTraceRight (pureState (vec k))) :=
      isDensityMatrix_partialTraceRight (isDensityMatrix_pureState (hvec_norm k))
    have hnn := relativeEntropyBits_nonneg hmarg
      (σ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ))
      (by
        refine ⟨?_, ?_⟩
        · have h1 : ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
              ((Fintype.card ι : ℝ)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) := by
            ext i j; simp [Complex.real_smul]
          rw [h1]; exact PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
        · rw [trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀]
          exact_mod_cast Fintype.card_ne_zero)
    rw [relativeEntropyBits_maximallyMixed hmarg] at hnn
    have h0 : 0 ≤ Real.logb 2 (Fintype.card ι) -
        Cslib.Quantum.vonNeumannEntropy (Cslib.Quantum.partialTraceRight (pureState (vec k))) :=
      WithTop.coe_le_coe.mp hnn
    linarith
  rw [hρ_sum]
  calc
    relativeEntropyOfEntanglement (∑ k : ι × κ, lam k • pureState (vec k))
      ≤ ∑ k : ι × κ, lam k * relativeEntropyOfEntanglement (pureState (vec k)) :=
        hconv_finset Finset.univ lam (fun k _ => hlam_nn k) hlam_sum
    _ ≤ ∑ k : ι × κ, lam k * Real.logb 2 (Fintype.card ι) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpure_le k) (hlam_nn k)
    _ = Real.logb 2 (Fintype.card ι) := by rw [← Finset.sum_mul, hlam_sum, one_mul]

/-- Local reindexing `(eA × eB)` preserves `IsSeparable`. -/
theorem isSeparable_reindex_prodCongr {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (eA : ι₁ ≃ ι₂) (eB : κ₁ ≃ κ₂) {σ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} (hσ : IsSeparable σ) :
    IsSeparable (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) σ) := by
  let f : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ →ₗ[ℝ] Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ :=
    { toFun := Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB)
      map_add' := fun A B => by ext p q; rfl
      map_smul' := fun c A => by ext p q; rfl }
  have hmem : f σ ∈ f '' separableStates ι₁ κ₁ :=
    ⟨σ, isSeparable_iff_mem_separableStates.mp hσ, rfl⟩
  rw [separableStates_eq_convexHull, LinearMap.image_convexHull] at hmem
  rw [isSeparable_iff_mem_separableStates, separableStates_eq_convexHull]
  refine convexHull_mono ?_ hmem
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨ρA, ρB, hA, hB, rfl⟩ := isProductState_iff.mp hM
  change IsProductState _
  rw [isProductState_iff]
  refine ⟨Matrix.reindex eA eA ρA, Matrix.reindex eB eB ρB,
    isDensityMatrix_reindex eA hA, isDensityMatrix_reindex eB hB, ?_⟩
  ext ⟨a, b⟩ ⟨a', b'⟩
  rfl

/-- Local reindexing `(eA × eB)` preserves `relativeEntropyOfEntanglement`. -/
theorem relativeEntropyOfEntanglement_reindex_prodCongr {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    (eA : ι₁ ≃ ι₂) (eB : κ₁ ≃ κ₂) {ρ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) ρ) =
      relativeEntropyOfEntanglement ρ := by
  unfold relativeEntropyOfEntanglement
  rw [relativeEntropyOfResource_eq, relativeEntropyOfResource_eq]
  congr 1; ext r
  constructor
  · rintro ⟨σ, hσ, hEq⟩
    have hσ' := isSeparable_reindex_prodCongr eA.symm eB.symm
      (isSeparable_iff_mem_separableStates.mpr hσ)
    let σ' := Matrix.reindex (eA.symm.prodCongr eB.symm) (eA.symm.prodCongr eB.symm) σ
    refine ⟨σ', isSeparable_iff_mem_separableStates.mp hσ', ?_⟩
    have hre : Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) σ' = σ := by
      ext ⟨a, b⟩ ⟨a', b'⟩; simp [σ']
    rw [← hEq, ← hre, relativeEntropyBits_reindex (eA.prodCongr eB) hρ.posSemidef.isHermitian
      (isDensityMatrix_of_isSeparable hσ').posSemidef]
  · rintro ⟨σ, hσ, hEq⟩
    have hσ' := isSeparable_reindex_prodCongr eA eB (isSeparable_iff_mem_separableStates.mpr hσ)
    refine ⟨Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) σ,
      isSeparable_iff_mem_separableStates.mp hσ', ?_⟩
    rw [relativeEntropyBits_reindex (eA.prodCongr eB) hρ.posSemidef.isHermitian
      (isDensityMatrix_of_mem_separableStates hσ).posSemidef, hEq]

/-- Swapping the two subsystems preserves `IsSeparable`. -/
theorem isSeparable_prodComm {α β : Type*} [Fintype α] [Fintype β]
    {σ : Matrix (α × β) (α × β) ℂ} (hσ : IsSeparable σ) :
    IsSeparable (Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β) σ) := by
  let f : Matrix (α × β) (α × β) ℂ →ₗ[ℝ] Matrix (β × α) (β × α) ℂ :=
    { toFun := Matrix.reindex (Equiv.prodComm α β) (Equiv.prodComm α β)
      map_add' := fun A B => by ext p q; rfl
      map_smul' := fun c A => by ext p q; rfl }
  have hmem : f σ ∈ f '' separableStates α β :=
    ⟨σ, isSeparable_iff_mem_separableStates.mp hσ, rfl⟩
  rw [separableStates_eq_convexHull, LinearMap.image_convexHull] at hmem
  rw [isSeparable_iff_mem_separableStates, separableStates_eq_convexHull]
  refine convexHull_mono ?_ hmem
  rintro _ ⟨M, hM, rfl⟩
  obtain ⟨ρA, ρB, hA, hB, rfl⟩ := isProductState_iff.mp hM
  change IsProductState _
  rw [isProductState_iff]
  exact ⟨ρB, ρA, hB, hA, by ext ⟨b, a⟩ ⟨b', a'⟩; simp [f, kroneckerMap_apply, mul_comm]⟩

/-- Swapping the two subsystems preserves `relativeEntropyOfEntanglement`. -/
theorem relativeEntropyOfEntanglement_prodComm {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement
        (Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ) =
      relativeEntropyOfEntanglement ρ := by
  unfold relativeEntropyOfEntanglement
  rw [relativeEntropyOfResource_eq, relativeEntropyOfResource_eq]
  congr 1; ext r
  constructor
  · rintro ⟨σ, hσ, hEq⟩
    have hσ' := isSeparable_prodComm (isSeparable_iff_mem_separableStates.mpr hσ)
    let σ' := Matrix.reindex (Equiv.prodComm κ ι) (Equiv.prodComm κ ι) σ
    refine ⟨σ', isSeparable_iff_mem_separableStates.mp hσ', ?_⟩
    have hre : Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) σ' = σ := by
      ext ⟨b, a⟩ ⟨b', a'⟩; rfl
    rw [← hEq, ← hre, relativeEntropyBits_reindex (Equiv.prodComm ι κ) hρ.posSemidef.isHermitian
      (isDensityMatrix_of_isSeparable hσ').posSemidef]
  · rintro ⟨σ, hσ, hEq⟩
    have hσ' := isSeparable_prodComm (isSeparable_iff_mem_separableStates.mpr hσ)
    refine ⟨Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) σ,
      isSeparable_iff_mem_separableStates.mp hσ', ?_⟩
    rw [relativeEntropyBits_reindex (Equiv.prodComm ι κ) hρ.posSemidef.isHermitian
      (isDensityMatrix_of_mem_separableStates hσ).posSemidef, hEq]

/-- `E_R(ρ_{AB}) ≤ log₂ (min |ι| |κ|)` for every bipartite density matrix `ρ` on `ι × κ`. -/
theorem relativeEntropyOfEntanglement_le_logb_min {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    relativeEntropyOfEntanglement ρ ≤ Real.logb 2 (min (Fintype.card ι) (Fintype.card κ)) := by
  rcases le_total (Fintype.card ι) (Fintype.card κ) with hle | hle
  · rw [min_eq_left (Nat.cast_le.mpr hle)]
    exact relativeEntropyOfEntanglement_le_logb_left hρ
  · rw [min_eq_right (Nat.cast_le.mpr hle), ← relativeEntropyOfEntanglement_prodComm hρ]
    exact relativeEntropyOfEntanglement_le_logb_left
      (isDensityMatrix_reindex (Equiv.prodComm ι κ) hρ)

/-- Bipartite tensor product `(ρ₁ ⊗ ρ₂)_{(A₁ A₂):(B₁ B₂)}` preserving the `A : B` bipartition. -/
noncomputable def bipartiteTensor {ι₁ κ₁ ι₂ κ₂ : Type*}
    (ρ₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ) (ρ₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ) :
    Matrix ((ι₁ × ι₂) × (κ₁ × κ₂)) ((ι₁ × ι₂) × (κ₁ × κ₂)) ℂ :=
  Matrix.reindex (Equiv.prodProdProdComm ι₁ κ₁ ι₂ κ₂) (Equiv.prodProdProdComm ι₁ κ₁ ι₂ κ₂)
    (ρ₁ ⊗ₖ ρ₂)

theorem isDensityMatrix_bipartiteTensor {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    {ρ₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {ρ₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    IsDensityMatrix (bipartiteTensor ρ₁ ρ₂) :=
  isDensityMatrix_reindex _ (isDensityMatrix_kronecker h₁ h₂)

theorem isSeparable_bipartiteTensor {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    {σ₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {σ₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ}
    (h₁ : IsSeparable σ₁) (h₂ : IsSeparable σ₂) :
    IsSeparable (bipartiteTensor σ₁ σ₂) := by
  have hprod : ∀ {A₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {A₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ},
      IsProductState A₁ → IsProductState A₂ → IsSeparable (bipartiteTensor A₁ A₂) := by
    intro A₁ A₂ hA₁' hA₂'
    obtain ⟨ρA₁, ρB₁, hA₁, hB₁, rfl⟩ := isProductState_iff.mp hA₁'
    obtain ⟨ρA₂, ρB₂, hA₂, hB₂, rfl⟩ := isProductState_iff.mp hA₂'
    have hEq : bipartiteTensor (ρA₁ ⊗ₖ ρB₁) (ρA₂ ⊗ₖ ρB₂) =
        (ρA₁ ⊗ₖ ρA₂) ⊗ₖ (ρB₁ ⊗ₖ ρB₂) := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
      simp only [bipartiteTensor, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, kroneckerMap_apply]
      ring
    rw [hEq]
    exact isSeparable_kronecker (isDensityMatrix_kronecker hA₁ hA₂)
      (isDensityMatrix_kronecker hB₁ hB₂)
  have hfix₁ : ∀ A₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ, IsProductState A₁ →
      IsSeparable (bipartiteTensor A₁ σ₂) := by
    intro A₁ hA₁
    let f : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ →ₗ[ℝ]
        Matrix ((ι₁ × ι₂) × (κ₁ × κ₂)) ((ι₁ × ι₂) × (κ₁ × κ₂)) ℂ :=
      { toFun := fun B => bipartiteTensor A₁ B
        map_add' := fun B C => by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
          simp [bipartiteTensor, kroneckerMap_apply, mul_add]
        map_smul' := fun c B => by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
          simp [bipartiteTensor, kroneckerMap_apply, Complex.real_smul]; ring }
    have hmem : f σ₂ ∈ f '' separableStates ι₂ κ₂ :=
      ⟨σ₂, isSeparable_iff_mem_separableStates.mp h₂, rfl⟩
    rw [separableStates_eq_convexHull, LinearMap.image_convexHull] at hmem
    rw [isSeparable_iff_mem_separableStates]
    refine (convexHull_min ?_ convex_separableStates) hmem
    rintro _ ⟨A₂, hA₂, rfl⟩
    exact isSeparable_iff_mem_separableStates.mp (hprod hA₁ hA₂)
  let g : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ →ₗ[ℝ]
      Matrix ((ι₁ × ι₂) × (κ₁ × κ₂)) ((ι₁ × ι₂) × (κ₁ × κ₂)) ℂ :=
    { toFun := fun A => bipartiteTensor A σ₂
      map_add' := fun A B => by
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
        simp [bipartiteTensor, kroneckerMap_apply, add_mul]
      map_smul' := fun c A => by
        ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
        simp [bipartiteTensor, kroneckerMap_apply, Complex.real_smul]; ring }
  have hmem : g σ₁ ∈ g '' separableStates ι₁ κ₁ :=
    ⟨σ₁, isSeparable_iff_mem_separableStates.mp h₁, rfl⟩
  rw [separableStates_eq_convexHull, LinearMap.image_convexHull] at hmem
  rw [isSeparable_iff_mem_separableStates]
  refine (convexHull_min ?_ convex_separableStates) hmem
  rintro _ ⟨A₁, hA₁, rfl⟩
  exact isSeparable_iff_mem_separableStates.mp (hfix₁ A₁ hA₁)

/-- Subadditivity of `E_R` under `bipartiteTensor`:
`E_R(ρ₁ ⊗ ρ₂) ≤ E_R(ρ₁) + E_R(ρ₂)`. -/
theorem relativeEntropyOfEntanglement_bipartiteTensor_le {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype κ₁] [DecidableEq κ₁] [Nonempty κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂]
    {ρ₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {ρ₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    relativeEntropyOfEntanglement (bipartiteTensor ρ₁ ρ₂) ≤
      relativeEntropyOfEntanglement ρ₁ + relativeEntropyOfEntanglement ρ₂ := by
  have hpair : ∀ (r₁ r₂ : ℝ),
      (∃ σ₁ ∈ separableStates ι₁ κ₁, relativeEntropyBits ρ₁ σ₁ = (r₁ : WithTop ℝ)) →
      (∃ σ₂ ∈ separableStates ι₂ κ₂, relativeEntropyBits ρ₂ σ₂ = (r₂ : WithTop ℝ)) →
      relativeEntropyOfEntanglement (bipartiteTensor ρ₁ ρ₂) ≤ r₁ + r₂ := by
    rintro r₁ r₂ ⟨σ₁, hσ₁, hEq₁⟩ ⟨σ₂, hσ₂, hEq₂⟩
    have hsep := isSeparable_bipartiteTensor
      (isSeparable_iff_mem_separableStates.mpr hσ₁)
      (isSeparable_iff_mem_separableStates.mpr hσ₂)
    have hval : relativeEntropyBits (bipartiteTensor ρ₁ ρ₂) (bipartiteTensor σ₁ σ₂) =
        ((r₁ + r₂ : ℝ) : WithTop ℝ) := by
      dsimp only [bipartiteTensor]
      rw [relativeEntropyBits_reindex _ (isDensityMatrix_kronecker h₁ h₂).posSemidef.isHermitian
          (isDensityMatrix_kronecker (isDensityMatrix_of_mem_separableStates hσ₁)
            (isDensityMatrix_of_mem_separableStates hσ₂)).posSemidef,
        relativeEntropyBits_kronecker h₁ (isDensityMatrix_of_mem_separableStates hσ₁)
          h₂ (isDensityMatrix_of_mem_separableStates hσ₂),
        hEq₁, hEq₂, WithTop.coe_add]
    exact relativeEntropyOfEntanglement_le (isDensityMatrix_bipartiteTensor h₁ h₂) hsep hval
  have hfix₁ : ∀ r₁ : ℝ,
      (∃ σ₁ ∈ separableStates ι₁ κ₁, relativeEntropyBits ρ₁ σ₁ = (r₁ : WithTop ℝ)) →
      relativeEntropyOfEntanglement (bipartiteTensor ρ₁ ρ₂) - r₁ ≤
        relativeEntropyOfEntanglement ρ₂ := by
    intro r₁ hr₁
    conv_rhs => rw [relativeEntropyOfEntanglement, relativeEntropyOfResource_eq]
    refine le_csInf (relativeEntropyOfResource_nonempty exists_posDef_separable ρ₂) ?_
    intro r₂ hr₂
    linarith [hpair r₁ r₂ hr₁ hr₂]
  have hle : relativeEntropyOfEntanglement (bipartiteTensor ρ₁ ρ₂) -
      relativeEntropyOfEntanglement ρ₂ ≤ relativeEntropyOfEntanglement ρ₁ := by
    conv_rhs => rw [relativeEntropyOfEntanglement, relativeEntropyOfResource_eq]
    refine le_csInf (relativeEntropyOfResource_nonempty exists_posDef_separable ρ₁) ?_
    intro r₁ hr₁
    linarith [hfix₁ r₁ hr₁]
  linarith

/-- Monotonicity of `E_R` under discarding a second bipartite system:
`E_R(ρ₁) ≤ E_R(bipartiteTensor ρ₁ ρ₂)`. -/
theorem relativeEntropyOfEntanglement_le_bipartiteTensor {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁] [Fintype κ₁] [DecidableEq κ₁] [Nonempty κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂] [Fintype κ₂] [DecidableEq κ₂] [Nonempty κ₂]
    {ρ₁ : Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ} {ρ₂ : Matrix (ι₂ × κ₂) (ι₂ × κ₂) ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    relativeEntropyOfEntanglement ρ₁ ≤ relativeEntropyOfEntanglement (bipartiteTensor ρ₁ ρ₂) := by
  let e := (Equiv.prodProdProdComm ι₁ κ₁ ι₂ κ₂).symm
  have htr_sep : ∀ σ : Matrix ((ι₁ × ι₂) × (κ₁ × κ₂)) ((ι₁ × ι₂) × (κ₁ × κ₂)) ℂ,
      IsSeparable σ → IsSeparable (Cslib.Quantum.partialTraceRight (Matrix.reindex e e σ)) := by
    intro σ hσ
    let f : Matrix ((ι₁ × ι₂) × (κ₁ × κ₂)) ((ι₁ × ι₂) × (κ₁ × κ₂)) ℂ →ₗ[ℝ]
        Matrix (ι₁ × κ₁) (ι₁ × κ₁) ℂ :=
      { toFun := fun M => Cslib.Quantum.partialTraceRight (Matrix.reindex e e M)
        map_add' := fun A B => by
          ext p q; simp [Cslib.Quantum.partialTraceRight_apply, Finset.sum_add_distrib]
        map_smul' := fun c A => by
          ext p q; simp [Cslib.Quantum.partialTraceRight_apply, Complex.real_smul, Finset.mul_sum] }
    have hmem : f σ ∈ f '' separableStates (ι₁ × ι₂) (κ₁ × κ₂) :=
      ⟨σ, isSeparable_iff_mem_separableStates.mp hσ, rfl⟩
    rw [separableStates_eq_convexHull, LinearMap.image_convexHull] at hmem
    rw [isSeparable_iff_mem_separableStates]
    refine (convexHull_min ?_ convex_separableStates) hmem
    rintro _ ⟨M, hM, rfl⟩
    obtain ⟨ρA, ρB, hA, hB, rfl⟩ := isProductState_iff.mp hM
    have hEq : f (ρA ⊗ₖ ρB) =
        Cslib.Quantum.partialTraceRight ρA ⊗ₖ Cslib.Quantum.partialTraceRight ρB := by
      ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Cslib.Quantum.partialTraceRight_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, e, Equiv.symm_symm,
        Equiv.prodProdProdComm_apply, kroneckerMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]
    rw [hEq]
    exact isSeparable_iff_mem_separableStates.mp
      (isSeparable_kronecker (isDensityMatrix_partialTraceRight hA)
        (isDensityMatrix_partialTraceRight hB))
  have htr_ρ : Cslib.Quantum.partialTraceRight (Matrix.reindex e e (bipartiteTensor ρ₁ ρ₂)) =
      ρ₁ := by
    have hre : Matrix.reindex e e (bipartiteTensor ρ₁ ρ₂) = ρ₁ ⊗ₖ ρ₂ := by
      ext p q; simp [bipartiteTensor, e]
    rw [hre]
    ext p q
    simp only [Cslib.Quantum.partialTraceRight_apply, kroneckerMap_apply, ← Finset.mul_sum]
    have htr2 : ∑ x : ι₂ × κ₂, ρ₂ x x = 1 := h₂.trace_eq_one
    rw [htr2, mul_one]
  conv_rhs => rw [relativeEntropyOfEntanglement, relativeEntropyOfResource_eq]
  refine le_csInf (relativeEntropyOfResource_nonempty exists_posDef_separable _) ?_
  rintro r ⟨σ, hσ, hEq⟩
  have hσ_dens := isDensityMatrix_of_mem_separableStates hσ
  have htrσ_sep := htr_sep σ (isSeparable_iff_mem_separableStates.mpr hσ)
  have hdp := relativeEntropyBits_partialTraceRight_le
    (isDensityMatrix_reindex e (isDensityMatrix_bipartiteTensor h₁ h₂)).posSemidef
    (isDensityMatrix_reindex e hσ_dens).posSemidef
  rw [htr_ρ, relativeEntropyBits_reindex e
      (isDensityMatrix_bipartiteTensor h₁ h₂).posSemidef.isHermitian hσ_dens.posSemidef,
    hEq] at hdp
  have hne_top : relativeEntropyBits ρ₁
      (Cslib.Quantum.partialTraceRight (Matrix.reindex e e σ)) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hdp
  obtain ⟨r', hr'⟩ := WithTop.ne_top_iff_exists.mp hne_top
  rw [← hr', WithTop.coe_le_coe] at hdp
  exact (relativeEntropyOfEntanglement_le h₁ htrσ_sep hr'.symm).trans hdp

/-- The `n`-copy bipartite tensor power `ρ_{AB}^{⊗n}` on `(Fin n → ι) × (Fin n → κ)`. -/
noncomputable def bipartitePower {ι κ : Type*} (ρ : Matrix (ι × κ) (ι × κ) ℂ) (n : ℕ) :
    Matrix ((Fin n → ι) × (Fin n → κ)) ((Fin n → ι) × (Fin n → κ)) ℂ :=
  Matrix.reindex (arrowProdSplitEquiv ι κ (Fin n)) (arrowProdSplitEquiv ι κ (Fin n))
    (ρ.kroneckerPower (Fin n))

theorem bipartitePower_apply {ι κ : Type*} (ρ : Matrix (ι × κ) (ι × κ) ℂ) (n : ℕ)
    (a₁ a₂ : Fin n → ι) (b₁ b₂ : Fin n → κ) :
    bipartitePower ρ n (a₁, b₁) (a₂, b₂) = ∏ i : Fin n, ρ (a₁ i, b₁ i) (a₂ i, b₂ i) := by
  simp [bipartitePower, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerPower_apply,
    arrowProdSplitEquiv_symm_apply]

theorem isDensityMatrix_bipartitePower {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) (n : ℕ) :
    IsDensityMatrix (bipartitePower ρ n) :=
  isDensityMatrix_reindex _ (isDensityMatrix_kroneckerPower hρ)

/-- Subadditivity of `n ↦ E_R(ρ_{AB}^{⊗n})`. -/
theorem subadditive_relativeEntropyOfEntanglement_bipartitePower {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    Subadditive fun n : ℕ => relativeEntropyOfEntanglement (bipartitePower ρ n) := by
  intro m n
  let eSum : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  let eA : (Fin (m + n) → ι) ≃ (Fin m → ι) × (Fin n → ι) :=
    (Equiv.arrowCongr eSum (Equiv.refl ι)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let eB : (Fin (m + n) → κ) ≃ (Fin m → κ) × (Fin n → κ) :=
    (Equiv.arrowCongr eSum (Equiv.refl κ)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hre : Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) (bipartitePower ρ (m + n)) =
      bipartiteTensor (bipartitePower ρ m) (bipartitePower ρ n) := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
    simp only [bipartitePower, bipartiteTensor, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.prodProdProdComm_symm,
      Equiv.prodProdProdComm_apply, kroneckerMap_apply, kroneckerPower_apply,
      arrowProdSplitEquiv_symm_apply, Prod.map_apply]
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp [eA, eB, eSum]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [eA, eB, eSum]
  change relativeEntropyOfEntanglement (bipartitePower ρ (m + n)) ≤
    relativeEntropyOfEntanglement (bipartitePower ρ m) +
      relativeEntropyOfEntanglement (bipartitePower ρ n)
  rw [← relativeEntropyOfEntanglement_reindex_prodCongr eA eB (isDensityMatrix_bipartitePower hρ _),
    hre]
  exact relativeEntropyOfEntanglement_bipartiteTensor_le
    (isDensityMatrix_bipartitePower hρ m) (isDensityMatrix_bipartitePower hρ n)

/-- **Regularised relative entropy of entanglement** (Definition 2.8, `main.tex:309–315`):
`E_R^∞(ρ_{AB}) = lim_{n → ∞} (1 / n) E_R(ρ_{AB}^{⊗n})`, defined via Fekete's subadditive limit
(`sInf_{n ≥ 1} E_R(ρ^{⊗n}) / n`). -/
noncomputable def regularisedRelativeEntropyOfEntanglement {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  sInf ((fun n : ℕ => relativeEntropyOfEntanglement (bipartitePower ρ n) / (n : ℝ)) '' Set.Ici 1)

/-- Fekete convergence for Definition 2.8 (`main.tex:312`):
`(1 / n) E_R(ρ_{AB}^{⊗n}) → E_R^∞(ρ_{AB})` as `n → ∞`. -/
theorem tendsto_relativeEntropyOfEntanglement_bipartitePower_div {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    Tendsto (fun n : ℕ => relativeEntropyOfEntanglement (bipartitePower ρ n) / (n : ℝ))
      atTop (𝓝 (regularisedRelativeEntropyOfEntanglement ρ)) := by
  have hsub := subadditive_relativeEntropyOfEntanglement_bipartitePower hρ
  have hbdd : BddBelow (Set.range fun n : ℕ =>
      relativeEntropyOfEntanglement (bipartitePower ρ n) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (relativeEntropyOfEntanglement_nonneg (isDensityMatrix_bipartitePower hρ n))
      (Nat.cast_nonneg n)
  have ht := hsub.tendsto_lim hbdd
  have hlim_eq : hsub.lim = regularisedRelativeEntropyOfEntanglement ρ := by
    rw [Subadditive.lim, regularisedRelativeEntropyOfEntanglement]
  rwa [hlim_eq] at ht

theorem regularisedRelativeEntropyOfEntanglement_nonneg {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ regularisedRelativeEntropyOfEntanglement ρ :=
  ge_of_tendsto' (tendsto_relativeEntropyOfEntanglement_bipartitePower_div hρ) fun n =>
    div_nonneg (relativeEntropyOfEntanglement_nonneg (isDensityMatrix_bipartitePower hρ n))
      (Nat.cast_nonneg n)

theorem regularisedRelativeEntropyOfEntanglement_le_div {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) {n : ℕ} (hn : n ≠ 0) :
    regularisedRelativeEntropyOfEntanglement ρ ≤
      relativeEntropyOfEntanglement (bipartitePower ρ n) / (n : ℝ) := by
  have hsub := subadditive_relativeEntropyOfEntanglement_bipartitePower hρ
  have hbdd : BddBelow (Set.range fun k : ℕ =>
      relativeEntropyOfEntanglement (bipartitePower ρ k) / (k : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (relativeEntropyOfEntanglement_nonneg (isDensityMatrix_bipartitePower hρ k))
      (Nat.cast_nonneg k)
  simpa only [Subadditive.lim, regularisedRelativeEntropyOfEntanglement] using
    hsub.lim_le_div hbdd hn

/-- Single-copy upper bound `E_R^∞(ρ_{AB}) ≤ E_R(ρ_{AB})`. -/
theorem regularisedRelativeEntropyOfEntanglement_le_single {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    regularisedRelativeEntropyOfEntanglement ρ ≤ relativeEntropyOfEntanglement ρ := by
  have h1 := regularisedRelativeEntropyOfEntanglement_le_div hρ one_ne_zero
  simp only [Nat.cast_one, div_one] at h1
  let eA : (Fin 1 → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
  let eB : (Fin 1 → κ) ≃ κ := Equiv.funUnique (Fin 1) κ
  have hre : Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) (bipartitePower ρ 1) = ρ := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [bipartitePower_apply, Matrix.reindex_apply, Matrix.submatrix_apply, eA, eB]
  rw [← relativeEntropyOfEntanglement_reindex_prodCongr eA eB (isDensityMatrix_bipartitePower hρ 1),
    hre] at h1
  exact h1

/-- Hybrid `n`-copy bipartite state with `σ` on coordinates `< k` and `ρ` on coordinates `≥ k`. -/
private noncomputable def hybridBipartite {ι κ : Type*}
    (ρ σ : Matrix (ι × κ) (ι × κ) ℂ) (n k : ℕ) :
    Matrix ((Fin n → ι) × (Fin n → κ)) ((Fin n → ι) × (Fin n → κ)) ℂ :=
  Matrix.of fun p q =>
    ∏ i : Fin n, (if (i : ℕ) < k then σ else ρ) (p.1 i, p.2 i) (q.1 i, q.2 i)

private theorem isDensityMatrix_hybridBipartite {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ σ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    (n k : ℕ) :
    IsDensityMatrix (hybridBipartite ρ σ n k) := by
  classical
  let e := arrowProdSplitEquiv ι κ (Fin n)
  have hEq : hybridBipartite ρ σ n k =
      Matrix.reindex e e (Matrix.of fun u v : Fin n → ι × κ =>
        ∏ i : Fin n, (if (i : ℕ) < k then σ else ρ) (u i) (v i)) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    rfl
  rw [hEq]
  refine isDensityMatrix_reindex e ?_
  -- Build by induction on `n` using `isDensityMatrix_kronecker`
  have hprod : ∀ (m : ℕ) (f : Fin m → Matrix (ι × κ) (ι × κ) ℂ),
      (∀ i, IsDensityMatrix (f i)) →
      IsDensityMatrix (Matrix.of fun u v : Fin m → ι × κ => ∏ i : Fin m, f i (u i) (v i)) := by
    intro m
    induction m with
    | zero =>
      intro f _
      refine ⟨?_, ?_⟩
      · have h1 : (Matrix.of fun _ _ : Fin 0 → ι × κ => (1 : ℂ)) = 1 := by
          ext u v; simp [Subsingleton.elim u v, Matrix.one_apply]
        simpa [h1] using
          (PosSemidef.one : (1 : Matrix (Fin 0 → ι × κ) (Fin 0 → ι × κ) ℂ).PosSemidef)
      · simp [Matrix.trace]
    | succ m ih =>
      intro f hf
      let es : (Fin (m + 1) → ι × κ) ≃ (ι × κ) × (Fin m → ι × κ) := (Fin.consEquiv _).symm
      have hre : Matrix.reindex es es
          (Matrix.of fun u v : Fin (m + 1) → ι × κ => ∏ i : Fin (m + 1), f i (u i) (v i)) =
          f 0 ⊗ₖ (Matrix.of fun u v : Fin m → ι × κ => ∏ i : Fin m, f i.succ (u i) (v i)) := by
        ext ⟨x, u⟩ ⟨y, v⟩
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, es, Equiv.symm_symm,
          Fin.consEquiv_apply, of_apply, kroneckerMap_apply, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
      have hdens := isDensityMatrix_kronecker (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))
      rw [← hre] at hdens
      simpa using isDensityMatrix_reindex es.symm hdens
  exact hprod n (fun i => if (i : ℕ) < k then σ else ρ)
    (fun i => by split_ifs <;> assumption)

/-- **Lemma 2.16 (Winter's continuity for `E_R^∞`, sharp `min` form, `lem:mixFannes`,
`main.tex:399–406`)**: for any two bipartite density matrices `ρ, σ` on `ι × κ` with `Δ(ρ, σ) ≤ ε`,
`|E_R^∞(ρ) - E_R^∞(σ)| ≤ ε * log₂ (min |ι| |κ|) + (1 + ε) * h₂(ε / (1 + ε))`. -/
theorem winter_regularisedRelativeEntropyOfEntanglement_continuity_min {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ σ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) :
    |regularisedRelativeEntropyOfEntanglement ρ -
        regularisedRelativeEntropyOfEntanglement σ| ≤
      ε * Real.logb 2 (min (Fintype.card ι) (Fintype.card κ)) +
        (1 + ε) * binEntropyBits (ε / (1 + ε)) := by
  let dmin : ℝ := Real.logb 2 (min (Fintype.card ι) (Fintype.card κ))
  have hdmin0 : 0 ≤ dmin :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast le_min Fintype.card_pos Fintype.card_pos)
  have hone : ∀ {A B : Matrix (ι × κ) (ι × κ) ℂ}, IsDensityMatrix A → IsDensityMatrix B →
      traceDistance A B ≤ ε →
      regularisedRelativeEntropyOfEntanglement A -
          regularisedRelativeEntropyOfEntanglement B ≤
        ε * dmin + (1 + ε) * binEntropyBits (ε / (1 + ε)) := by
    intro A B hA hB hAB
    let δ := traceDistance A B
    have hδ0 : 0 ≤ δ := traceDistance_nonneg A B
    rcases hδ0.eq_or_lt with hδ_zero | hδ_pos
    · have hEq : A = B := (traceDistance_eq_zero_iff A B).mp hδ_zero.symm
      rw [hEq, sub_self]
      have hε0 : 0 ≤ ε := hδ0.trans hAB
      have h1ε : 0 < 1 + ε := by linarith
      have hterm : 0 ≤ (1 + ε) * binEntropyBits (ε / (1 + ε)) :=
        mul_nonneg h1ε.le (binEntropyBits_nonneg (div_nonneg hε0 h1ε.le)
          ((div_le_one h1ε).mpr (by linarith)))
      nlinarith
    · obtain ⟨τp, τm, hτp, hτm, hdiff⟩ := exists_jordan_density_diff hA hB hδ_pos
      let p : ℝ := δ / (1 + δ)
      have h1δ : 0 < 1 + δ := by linarith
      have hp0 : 0 < p := div_pos hδ_pos h1δ
      have hp1 : p < 1 := (div_lt_one h1δ).mpr (by linarith)
      have h1p : 1 - p = 1 / (1 + δ) := by dsimp only [p]; field_simp [h1δ.ne']; ring
      have hω_eq : (1 - p) • A + p • τm = (1 - p) • B + p • τp := by
        have h1 : (1 + δ)⁻¹ • (A + δ • τm) = (1 + δ)⁻¹ • (B + δ • τp) :=
          congrArg ((1 + δ)⁻¹ • ·) hdiff
        rw [smul_add, smul_add, smul_smul, smul_smul] at h1
        have hp_eq : (1 + δ)⁻¹ * δ = p := by dsimp only [p]; ring
        have h1p_eq : (1 + δ)⁻¹ = 1 - p := by rw [h1p, one_div]
        rwa [hp_eq, h1p_eq] at h1
      have hstep_n : ∀ n : ℕ, 0 < n →
          relativeEntropyOfEntanglement (bipartitePower A n) -
              relativeEntropyOfEntanglement (bipartitePower B n) ≤
            (n : ℝ) * (δ * dmin + (1 + δ) * binEntropyBits (δ / (1 + δ))) := by
        intro n hn
        have hstep_k : ∀ k : Fin n,
            relativeEntropyOfEntanglement (hybridBipartite A B n k.val) -
                relativeEntropyOfEntanglement (hybridBipartite A B n (k.val + 1)) ≤
              δ * dmin + (1 + δ) * binEntropyBits (δ / (1 + δ)) := by
          intro k
          let eA' : (Fin n → ι) ≃ ({j : Fin n // j ≠ k} → ι) × ι :=
            (Equiv.piSplitAt k (fun _ : Fin n => ι)).trans (Equiv.prodComm _ _)
          let eB' : (Fin n → κ) ≃ ({j : Fin n // j ≠ k} → κ) × κ :=
            (Equiv.piSplitAt k (fun _ : Fin n => κ)).trans (Equiv.prodComm _ _)
          let rest : Matrix (({j : Fin n // j ≠ k} → ι) × ({j : Fin n // j ≠ k} → κ))
              (({j : Fin n // j ≠ k} → ι) × ({j : Fin n // j ≠ k} → κ)) ℂ :=
            Matrix.of fun u v =>
              ∏ j : {j : Fin n // j ≠ k},
                (if (j.1 : ℕ) < k.val then B else A) (u.1 j, u.2 j) (v.1 j, v.2 j)
          have hrest_dens : IsDensityMatrix rest := by
            let eRest : {j : Fin n // j ≠ k} ≃ Fin (n - 1) :=
              Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])
            let eRA : ({j : Fin n // j ≠ k} → ι) ≃ (Fin (n - 1) → ι) :=
              Equiv.arrowCongr eRest (Equiv.refl ι)
            let eRB : ({j : Fin n // j ≠ k} → κ) ≃ (Fin (n - 1) → κ) :=
              Equiv.arrowCongr eRest (Equiv.refl κ)
            have hre_r : Matrix.reindex (eRA.prodCongr eRB) (eRA.prodCongr eRB) rest =
                Matrix.reindex (arrowProdSplitEquiv ι κ (Fin (n - 1)))
                  (arrowProdSplitEquiv ι κ (Fin (n - 1)))
                  (Matrix.of fun u v : Fin (n - 1) → ι × κ =>
                    ∏ i : Fin (n - 1),
                      (if (eRest.symm i : ℕ) < k.val then B else A) (u i) (v i)) := by
              ext ⟨a, b⟩ ⟨a', b'⟩
              simp only [rest, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
                Equiv.prodCongr_apply, of_apply, arrowProdSplitEquiv_symm_apply]
              rw [← eRest.symm.prod_comp]
              refine Finset.prod_congr rfl fun i _ => ?_
              simp [eRA, eRB]
            have hprod : ∀ (m : ℕ) (f : Fin m → Matrix (ι × κ) (ι × κ) ℂ),
                (∀ i, IsDensityMatrix (f i)) →
                IsDensityMatrix (Matrix.of fun u v : Fin m → ι × κ =>
                  ∏ i : Fin m, f i (u i) (v i)) := by
              intro m
              induction m with
              | zero =>
                intro f _
                refine ⟨?_, by simp [Matrix.trace]⟩
                have h1 : (Matrix.of fun _ _ : Fin 0 → ι × κ => (1 : ℂ)) = 1 := by
                  ext u v; simp [Subsingleton.elim u v, Matrix.one_apply]
                simpa [h1] using
                  (PosSemidef.one : (1 : Matrix (Fin 0 → ι × κ) (Fin 0 → ι × κ) ℂ).PosSemidef)
              | succ m ih =>
                intro f hf
                let es : (Fin (m + 1) → ι × κ) ≃ (ι × κ) × (Fin m → ι × κ) := (Fin.consEquiv _).symm
                have hre : Matrix.reindex es es
                    (Matrix.of fun u v : Fin (m + 1) → ι × κ =>
                      ∏ i : Fin (m + 1), f i (u i) (v i)) =
                    f 0 ⊗ₖ (Matrix.of fun u v : Fin m → ι × κ =>
                      ∏ i : Fin m, f i.succ (u i) (v i)) := by
                  ext ⟨x, u⟩ ⟨y, v⟩
                  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, es, Equiv.symm_symm,
                    Fin.consEquiv_apply, of_apply, kroneckerMap_apply, Fin.prod_univ_succ,
                    Fin.cons_zero, Fin.cons_succ]
                have hd := isDensityMatrix_kronecker (hf 0)
                  (ih (fun i => f i.succ) (fun i => hf i.succ))
                rw [← hre] at hd
                simpa using isDensityMatrix_reindex es.symm hd
            have hdens1 := isDensityMatrix_reindex (arrowProdSplitEquiv ι κ (Fin (n - 1)))
              (hprod (n - 1) (fun i => if (eRest.symm i : ℕ) < k.val then B else A)
                (fun i => by split_ifs <;> assumption))
            rw [← hre_r] at hdens1
            have hinv : Matrix.reindex (eRA.prodCongr eRB).symm (eRA.prodCongr eRB).symm
                (Matrix.reindex (eRA.prodCongr eRB) (eRA.prodCongr eRB) rest) = rest := by
              ext ⟨a, b⟩ ⟨a', b'⟩; simp
            rw [← hinv]
            exact isDensityMatrix_reindex (eRA.prodCongr eRB).symm hdens1
          have hre_k : Matrix.reindex (eA'.prodCongr eB') (eA'.prodCongr eB')
              (hybridBipartite A B n k.val) = bipartiteTensor rest A := by
            ext ⟨⟨aR, aK⟩, ⟨bR, bK⟩⟩ ⟨⟨aR', aK'⟩, ⟨bR', bK'⟩⟩
            simp only [hybridBipartite, bipartiteTensor, rest, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
              Prod.map_apply, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
              kroneckerMap_apply, of_apply]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm]
            have hlt : ¬ (k.val < k.val) := lt_irrefl _
            have hak : eA'.symm (aR, aK) k = aK := by simp [eA']
            have hbk : eB'.symm (bR, bK) k = bK := by simp [eB']
            have hak' : eA'.symm (aR', aK') k = aK' := by simp [eA']
            have hbk' : eB'.symm (bR', bK') k = bK' := by simp [eB']
            rw [ite_eq_right hlt, hak, hbk, hak', hbk']
            congr 1
            rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun j => j ≠ k)
              (fun j => by simp)]
            refine Finset.prod_congr rfl fun j _ => ?_
            have haj : eA'.symm (aR, aK) j.1 = aR j := by simp [eA', j.2]
            have hbj : eB'.symm (bR, bK) j.1 = bR j := by simp [eB', j.2]
            have haj' : eA'.symm (aR', aK') j.1 = aR' j := by simp [eA', j.2]
            have hbj' : eB'.symm (bR', bK') j.1 = bR' j := by simp [eB', j.2]
            rw [haj, hbj, haj', hbj']
          have hre_k1 : Matrix.reindex (eA'.prodCongr eB') (eA'.prodCongr eB')
              (hybridBipartite A B n (k.val + 1)) = bipartiteTensor rest B := by
            ext ⟨⟨aR, aK⟩, ⟨bR, bK⟩⟩ ⟨⟨aR', aK'⟩, ⟨bR', bK'⟩⟩
            simp only [hybridBipartite, bipartiteTensor, rest, Matrix.reindex_apply,
              Matrix.submatrix_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
              Prod.map_apply, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
              kroneckerMap_apply, of_apply]
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_comm]
            have hlt : k.val < k.val + 1 := Nat.lt_succ_self _
            have hak : eA'.symm (aR, aK) k = aK := by simp [eA']
            have hbk : eB'.symm (bR, bK) k = bK := by simp [eB']
            have hak' : eA'.symm (aR', aK') k = aK' := by simp [eA']
            have hbk' : eB'.symm (bR', bK') k = bK' := by simp [eB']
            rw [ite_eq_left hlt, hak, hbk, hak', hbk']
            congr 1
            rw [Finset.prod_subtype (Finset.univ.erase k) (p := fun j => j ≠ k)
              (fun j => by simp)]
            refine Finset.prod_congr rfl fun j _ => ?_
            have haj : eA'.symm (aR, aK) j.1 = aR j := by simp [eA', j.2]
            have hbj : eB'.symm (bR, bK) j.1 = bR j := by simp [eB', j.2]
            have haj' : eA'.symm (aR', aK') j.1 = aR' j := by simp [eA', j.2]
            have hbj' : eB'.symm (bR', bK') j.1 = bR' j := by simp [eB', j.2]
            have hne : j.1.val ≠ k.val := fun h => j.2 (Fin.ext h)
            have hiff : j.1.val < k.val + 1 ↔ j.1.val < k.val := by omega
            simp only [hiff, haj, hbj, haj', hbj']
          have hEqA : relativeEntropyOfEntanglement (hybridBipartite A B n k.val) =
              relativeEntropyOfEntanglement (bipartiteTensor rest A) := by
            rw [← hre_k, relativeEntropyOfEntanglement_reindex_prodCongr eA' eB'
              (isDensityMatrix_hybridBipartite hA hB n k.val)]
          have hEqB : relativeEntropyOfEntanglement (hybridBipartite A B n (k.val + 1)) =
              relativeEntropyOfEntanglement (bipartiteTensor rest B) := by
            rw [← hre_k1, relativeEntropyOfEntanglement_reindex_prodCongr eA' eB'
              (isDensityMatrix_hybridBipartite hA hB n (k.val + 1))]
          rw [hEqA, hEqB]
          have hlin : ∀ (X Y : Matrix (ι × κ) (ι × κ) ℂ),
              bipartiteTensor rest ((1 - p) • X + p • Y) =
                (1 - p) • bipartiteTensor rest X + p • bipartiteTensor rest Y := by
            intro X Y
            ext ⟨⟨aR, aK⟩, ⟨bR, bK⟩⟩ ⟨⟨aR', aK'⟩, ⟨bR', bK'⟩⟩
            simp only [bipartiteTensor, Matrix.reindex_apply, Matrix.submatrix_apply,
              Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply, kroneckerMap_apply,
              Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
            ring
          have hω_tens : (1 - p) • bipartiteTensor rest A + p • bipartiteTensor rest τm =
              (1 - p) • bipartiteTensor rest B + p • bipartiteTensor rest τp := by
            rw [← hlin A τm, ← hlin B τp, hω_eq]
          have hlow := relativeEntropyOfResource_mixture_ge
            (fun _ h => (isDensityMatrix_of_mem_separableStates h).posSemidef)
            ⟨1, fun _ h => by rw [(isDensityMatrix_of_mem_separableStates h).trace_eq_one]; simp⟩
            exists_posDef_separable (isDensityMatrix_bipartiteTensor hrest_dens hA)
            (isDensityMatrix_bipartiteTensor hrest_dens hτm) hp0 hp1
          have hup := relativeEntropyOfResource_mixture_le
            (fun _ h => (isDensityMatrix_of_mem_separableStates h).posSemidef)
            convex_separableStates
            ⟨1, fun _ h => by rw [(isDensityMatrix_of_mem_separableStates h).trace_eq_one]; simp⟩
            exists_posDef_separable (isDensityMatrix_bipartiteTensor hrest_dens hB)
            (isDensityMatrix_bipartiteTensor hrest_dens hτp) hp0.le hp1.le
          rw [← hω_tens] at hup
          change (1 - p) * relativeEntropyOfEntanglement _ + p * relativeEntropyOfEntanglement _ -
            binEntropyBits p ≤ relativeEntropyOfEntanglement _ at hlow
          change relativeEntropyOfEntanglement _ ≤
            (1 - p) * relativeEntropyOfEntanglement _ + p * relativeEntropyOfEntanglement _ at hup
          have hτp_up : relativeEntropyOfEntanglement (bipartiteTensor rest τp) ≤
              relativeEntropyOfEntanglement rest + dmin := by
            have h1 := relativeEntropyOfEntanglement_bipartiteTensor_le hrest_dens hτp
            have h2 := relativeEntropyOfEntanglement_le_logb_min hτp
            linarith
          have hτm_low : relativeEntropyOfEntanglement rest ≤
              relativeEntropyOfEntanglement (bipartiteTensor rest τm) :=
            relativeEntropyOfEntanglement_le_bipartiteTensor hrest_dens hτm
          have hstep : (1 - p) * (relativeEntropyOfEntanglement (bipartiteTensor rest A) -
                relativeEntropyOfEntanglement (bipartiteTensor rest B)) ≤
              p * dmin + binEntropyBits p := by
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hstep h1δ.le
          have hlhs : (1 + δ) * ((1 - p) *
              (relativeEntropyOfEntanglement (bipartiteTensor rest A) -
                relativeEntropyOfEntanglement (bipartiteTensor rest B))) =
              relativeEntropyOfEntanglement (bipartiteTensor rest A) -
                relativeEntropyOfEntanglement (bipartiteTensor rest B) := by
            rw [h1p]; field_simp [h1δ.ne']
          have hrhs : (1 + δ) * (p * dmin + binEntropyBits p) =
              δ * dmin + (1 + δ) * binEntropyBits (δ / (1 + δ)) := by
            dsimp only [p]; field_simp [h1δ.ne']
          linarith
        have htele : ∑ k : Fin n,
              (relativeEntropyOfEntanglement (hybridBipartite A B n k.val) -
                relativeEntropyOfEntanglement (hybridBipartite A B n (k.val + 1))) =
            relativeEntropyOfEntanglement (hybridBipartite A B n 0) -
              relativeEntropyOfEntanglement (hybridBipartite A B n n) := by
          have hind : ∀ m : ℕ,
              ∑ k ∈ Finset.range m,
                (relativeEntropyOfEntanglement (hybridBipartite A B n k) -
                  relativeEntropyOfEntanglement (hybridBipartite A B n (k + 1))) =
              relativeEntropyOfEntanglement (hybridBipartite A B n 0) -
                relativeEntropyOfEntanglement (hybridBipartite A B n m) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, ih]; ring
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
            relativeEntropyOfEntanglement (hybridBipartite A B n k) -
              relativeEntropyOfEntanglement (hybridBipartite A B n (k + 1)))]
          exact hind n
        have h0_eq : hybridBipartite A B n 0 = bipartitePower A n := by
          ext ⟨a, b⟩ ⟨a', b'⟩
          simp [hybridBipartite, bipartitePower_apply]
        have hn_eq : hybridBipartite A B n n = bipartitePower B n := by
          ext ⟨a, b⟩ ⟨a', b'⟩
          simp only [hybridBipartite, bipartitePower_apply, of_apply]
          refine Finset.prod_congr rfl fun i _ => by simp [i.isLt]
        have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun k _ => hstep_k k
        rw [htele, h0_eq, hn_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum_le
        exact hsum_le
      have hdiv_le : ∀ᶠ n : ℕ in atTop,
          relativeEntropyOfEntanglement (bipartitePower A n) / (n : ℝ) -
              relativeEntropyOfEntanglement (bipartitePower B n) / (n : ℝ) ≤
            δ * dmin + (1 + δ) * binEntropyBits (δ / (1 + δ)) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [← sub_div, div_le_iff₀ hnR, mul_comm]
        exact hstep_n n hn
      have htend := (tendsto_relativeEntropyOfEntanglement_bipartitePower_div hA).sub
        (tendsto_relativeEntropyOfEntanglement_bipartitePower_div hB)
      have hlim_le : regularisedRelativeEntropyOfEntanglement A -
            regularisedRelativeEntropyOfEntanglement B ≤
          δ * dmin + (1 + δ) * binEntropyBits (δ / (1 + δ)) :=
        le_of_tendsto htend hdiv_le
      have hmono := winter_binEntropyBits_term_mono hδ0 hAB
      nlinarith
  rw [abs_le]
  exact ⟨by linarith [hone hσ hρ (by rwa [traceDistance_comm])], hone hρ hσ hε⟩

/-- **Lemma 2.16 (total-dimension form, `lem:mixFannes`, `main.tex:399–406`)**:
`|E_R^∞(ρ) - E_R^∞(σ)| ≤ ε * log₂ (|ι| * |κ|) + (1 + ε) * h₂(ε / (1 + ε))`. -/
theorem winter_regularisedRelativeEntropyOfEntanglement_continuity {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {ρ σ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : traceDistance ρ σ ≤ ε) :
    |regularisedRelativeEntropyOfEntanglement ρ -
        regularisedRelativeEntropyOfEntanglement σ| ≤
      ε * Real.logb 2 (Fintype.card (ι × κ)) + (1 + ε) * binEntropyBits (ε / (1 + ε)) := by
  have hmin := winter_regularisedRelativeEntropyOfEntanglement_continuity_min hρ hσ hε
  have hε0 : 0 ≤ ε := (traceDistance_nonneg ρ σ).trans hε
  have hle_card : min (Fintype.card ι) (Fintype.card κ) ≤ Fintype.card (ι × κ) := by
    rw [Fintype.card_prod]
    exact (min_le_left _ _).trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have hlog : Real.logb 2 (min (Fintype.card ι) (Fintype.card κ)) ≤
      Real.logb 2 (Fintype.card (ι × κ)) :=
    Real.logb_le_logb_of_le (by norm_num)
      (by exact_mod_cast lt_min Fintype.card_pos Fintype.card_pos) (by exact_mod_cast hle_card)
  nlinarith


end RelativeEntropyEntanglement

end Papers.arxiv_2504_15025
