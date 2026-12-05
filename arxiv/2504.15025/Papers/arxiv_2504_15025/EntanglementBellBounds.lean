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


public import Papers.arxiv_2504_15025.RelativeEntropyEntanglement
public import CslibFrontier.Foundations.Quantum.Bell

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Lagrange

/-!
# Maximally Entangled Overlap Bounds and Exact `E_R(Φ_d)` (`arXiv:2504.15025`)

This module proves that every separable state has overlap at most `1 / d` with the maximally
entangled state `Φ_d`, derives the projective-measurement lower bound
`F(ρ, Φ_d) * log₂ d - h₂(F(ρ, Φ_d)) ≤ E_R(ρ)`, and deduces `E_R(Φ_d) = log₂ d`.
-/

public section

namespace Papers.arxiv_2504_15025

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

section BellOverlapBounds

/-! ### Maximally entangled overlap bound and exact `E_R(Φ_d) = log₂ d` -/

/-- For every separable state `σ` on `ι × ι`, the overlap with the maximally entangled state
`Φ_ι = |Φ_ι⟩⟨Φ_ι|` is at most `|ι|⁻¹`. -/
theorem trace_mul_pureState_maxEntangled_le_of_isSeparable {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {σ : Matrix (ι × ι) (ι × ι) ℂ} (hσ : IsSeparable σ) :
    (σ * pureState (maxEntangled ι)).trace.re ≤ (Fintype.card ι : ℝ)⁻¹ := by
  let f : Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (M * pureState (maxEntangled ι)).trace.re
      map_add' := fun A B => by rw [Matrix.add_mul, trace_add, Complex.add_re]
      map_smul' := fun c A => by
        simp only [Matrix.smul_mul, trace_smul, Complex.smul_re, smul_eq_mul, RingHom.id_apply] }
  have hprod : {A : Matrix (ι × ι) (ι × ι) ℂ | IsProductState A} ⊆
      {M : Matrix (ι × ι) (ι × ι) ℂ | f M ≤ (Fintype.card ι : ℝ)⁻¹} := by
    intro A hA'
    obtain ⟨ρA, ρB, hA, hB, rfl⟩ := isProductState_iff.mp hA'
    change ((ρA ⊗ₖ ρB) * pureState (maxEntangled ι)).trace.re ≤ (Fintype.card ι : ℝ)⁻¹
    rw [trace_mul_pureState, star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace]
    have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have htr_le : (ρAᵀ * ρB).trace.re ≤ 1 := by
      have hA_le1 : (1 - ρAᵀ).PosSemidef := by
        have h1 : (1 - ρA).PosSemidef := by
          let hH := hA.posSemidef.isHermitian
          let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
          have hU_mul : U * Uᴴ = 1 := by
            simpa only [Unitary.coe_star, star_eq_conjTranspose] using
              Unitary.coe_mul_star_self hH.eigenvectorUnitary
          have hρA_eq : ρA = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
            simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
              Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
          have hsub : 1 - ρA = U * diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            have h1U : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * Uᴴ := by
              rw [Matrix.mul_one, hU_mul]
            conv_lhs => rw [h1U, hρA_eq]
            rw [← Matrix.sub_mul, ← Matrix.mul_sub]
            congr 2; ext i j
            by_cases h : i = j
            · subst h; simp [Complex.ofReal_sub]
            · simp [h]
          rw [hsub]
          refine (posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
          have hsum : ∑ j : ι, hH.eigenvalues j = 1 := by
            have hre := congrArg Complex.re hH.trace_eq_sum_eigenvalues
            simp only [hA.trace_eq_one, Complex.one_re, Complex.re_sum,
              RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re] at hre
            exact hre.symm
          have hle1 : hH.eigenvalues i ≤ 1 := by
            rw [← hsum]
            exact Finset.single_le_sum (fun j _ => hA.posSemidef.eigenvalues_nonneg j)
              (Finset.mem_univ i)
          exact_mod_cast sub_nonneg.mpr hle1
        simpa only [transpose_sub, transpose_one] using h1.transpose
      have hnn := (Complex.nonneg_iff.mp (hA_le1.trace_mul_nonneg hB.posSemidef)).1
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hB.trace_eq_one,
        Complex.one_re] at hnn
      linarith
    have hre : ((ρAᵀ * ρB).trace / (Fintype.card ι : ℂ)).re =
        (Fintype.card ι : ℝ)⁻¹ * (ρAᵀ * ρB).trace.re := by
      rw [div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre]
    nlinarith [inv_pos.mpr hd_pos]
  have hconv : Convex ℝ {M : Matrix (ι × ι) (ι × ι) ℂ | f M ≤ (Fintype.card ι : ℝ)⁻¹} := by
    intro A hA B hB a b ha hb hab
    have hA' : f A ≤ (Fintype.card ι : ℝ)⁻¹ := hA
    have hB' : f B ≤ (Fintype.card ι : ℝ)⁻¹ := hB
    change f (a • A + b • B) ≤ _
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      a * f A + b * f B ≤ a * (Fintype.card ι : ℝ)⁻¹ + b * (Fintype.card ι : ℝ)⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left hA' ha) (mul_le_mul_of_nonneg_left hB' hb)
      _ = (a + b) * (Fintype.card ι : ℝ)⁻¹ := by ring
      _ = (Fintype.card ι : ℝ)⁻¹ := by rw [hab, one_mul]
  exact (convexHull_min hprod hconv)
    (by rw [← separableStates_eq_convexHull]; exact isSeparable_iff_mem_separableStates.mp hσ)

/-- **Projective-measurement lower bound on `E_R`** (`D(ρ ‖ σ) ≥ F(ρ, Φ_d) log₂ d - h₂(F(ρ, Φ_d))`
for all `σ ∈ Sep`): for any density matrix `ρ` on `ι × ι`,
`fidelity ρ (pureState (maxEntangled ι)) * log₂ |ι| - 1 ≤ E_R(ρ)`, and when `fidelity = 1`,
`log₂ |ι| ≤ E_R(ρ)`. -/
theorem relativeEntropyOfEntanglement_ge_of_fidelity_maxEntangled {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {ρ : Matrix (ι × ι) (ι × ι) ℂ}
    (hρ : IsDensityMatrix ρ) :
    fidelity ρ (pureState (maxEntangled ι)) * Real.logb 2 (Fintype.card ι) -
        binEntropyBits (fidelity ρ (pureState (maxEntangled ι))) ≤
      relativeEntropyOfEntanglement ρ := by
  let Φ : EuclideanSpace ℂ (ι × ι) := maxEntangled ι
  have hΦ_norm : ‖Φ‖ = 1 := norm_maxEntangled (ι := ι)
  let P : Matrix (ι × ι) (ι × ι) ℂ := pureState Φ
  have hP_sq : P * P = P := pureState_mul_self_of_norm_eq_one Φ hΦ_norm
  have hP_herm : P.IsHermitian := (posSemidef_pureState Φ).isHermitian
  let Q : Matrix (ι × ι) (ι × ι) ℂ := 1 - P
  have hQ_psd : Q.PosSemidef := by
    have hP_le1 : (1 - P).PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨isHermitian_one.sub hP_herm, fun x => ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have hcs : (star x ⬝ᵥ (P *ᵥ x)).re ≤ (star x ⬝ᵥ x).re := by
        have hpx : star x ⬝ᵥ (P *ᵥ x) = ((‖inner ℂ Φ (WithLp.toLp 2 x)‖ ^ 2 : ℝ) : ℂ) := by
          simp only [P, pureState_apply, mulVec, dotProduct, Pi.star_apply,
            EuclideanSpace.inner_eq_star_dotProduct]
          have h1 : ∑ i, star (x i) * ∑ j, Φ.ofLp i * star (Φ.ofLp j) * x j =
              star (∑ j, star (Φ.ofLp j) * x j) * (∑ j, star (Φ.ofLp j) * x j) := by
            simp only [star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          rw [h1, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          have hsum_eq : ∑ j, star (Φ.ofLp j) * x j = ∑ j, x j * (starRingEnd ℂ) (Φ.ofLp j) :=
            Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, mul_comm]
          rw [hsum_eq]
        have hxx : (star x ⬝ᵥ x).re = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (ι × ι))‖ ^ 2 := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
            ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [EuclideanSpace.norm_sq_eq]
        rw [hpx, Complex.ofReal_re, hxx]
        have hnorm := norm_inner_le_norm (𝕜 := ℂ) Φ (WithLp.toLp 2 x)
        rw [hΦ_norm, one_mul] at hnorm
        nlinarith [norm_nonneg (inner ℂ Φ (WithLp.toLp 2 x)),
          norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℂ (ι × ι))]
      have him : (star x ⬝ᵥ x - star x ⬝ᵥ (P *ᵥ x)).im = 0 := by
        have h1 := (Complex.nonneg_iff.mp (PosSemidef.one.dotProduct_mulVec_nonneg x)).2
        have h2 := (Complex.nonneg_iff.mp ((posSemidef_pureState Φ).dotProduct_mulVec_nonneg x)).2
        simp only [Matrix.one_mulVec] at h1
        rw [Complex.sub_im, ← h1, ← h2, sub_self]
      exact Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr hcs, him.symm⟩
    exact hP_le1
  have hQ_herm : Q.IsHermitian := hQ_psd.isHermitian
  -- Spectral basis for `Q` gives Kraus operators mapping `M ↦ diagBool (Tr(P M)) (Tr(Q M))`
  let UQ : Matrix (ι × ι) (ι × ι) ℂ := hQ_herm.eigenvectorUnitary
  let lamQ := hQ_herm.eigenvalues
  let K : Option (ι × ι) → Matrix Bool (ι × ι) ℂ := fun o =>
    match o with
    | none => Matrix.of fun b p => if b then star (Φ.ofLp p) else 0
    | some k => Matrix.of fun b p =>
        if b then 0 else (Real.sqrt (lamQ k) : ℂ) * star (UQ p k)
  have hnone : (K none)ᴴ * K none = P := by
    ext p q
    simp [K, Matrix.mul_apply, conjTranspose_apply, P, pureState_apply, mul_comm]
  have hsome : ∑ k : ι × ι, (K (some k))ᴴ * K (some k) = Q := by
    have hspec : Q = UQ * diagonal (fun k => (lamQ k : ℂ)) * UQᴴ := by
      simpa only [UQ, lamQ, Unitary.conjStarAlgAut_apply, Unitary.coe_star,
        star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
        hQ_herm.spectral_theorem
    rw [hspec]
    ext p q
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_diagonal]
    simp only [K, Matrix.mul_apply, conjTranspose_apply, of_apply, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, map_mul, Complex.conj_ofReal,
      Complex.star_def, starRingEnd_self_apply]
    have hsq : (Real.sqrt (lamQ k) : ℂ) * (Real.sqrt (lamQ k) : ℂ) = (lamQ k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hQ_psd.eigenvalues_nonneg k)]
    calc
      (Real.sqrt (lamQ k) : ℂ) * UQ p k * ((Real.sqrt (lamQ k) : ℂ) * (starRingEnd ℂ) (UQ q k))
        = ((Real.sqrt (lamQ k) : ℂ) * (Real.sqrt (lamQ k) : ℂ)) *
            (UQ p k * (starRingEnd ℂ) (UQ q k)) := by ring
      _ = UQ p k * (lamQ k : ℂ) * (starRingEnd ℂ) (UQ q k) := by rw [hsq]; ring
  have hK_tp : ∑ o : Option (ι × ι), (K o)ᴴ * K o = 1 := by
    rw [Fintype.sum_option, hnone, hsome]
    dsimp only [Q]; abel
  have hK_eval : ∀ M : Matrix (ι × ι) (ι × ι) ℂ, IsDensityMatrix M →
      ∑ o : Option (ι × ι), K o * M * (K o)ᴴ =
        diagonal fun b : Bool =>
          if b then ((M * P).trace.re : ℂ) else ((1 - (M * P).trace.re : ℝ) : ℂ) := by
    intro M hM
    have hMP_im : (M * P).trace.im = 0 :=
      (Complex.nonneg_iff.mp (hM.posSemidef.trace_mul_nonneg (posSemidef_pureState Φ))).2.symm
    have hMP_eq : (M * P).trace = ((M * P).trace.re : ℂ) := Complex.ext rfl hMP_im
    have hMQ_eq : (M * Q).trace = ((1 - (M * P).trace.re : ℝ) : ℂ) := by
      dsimp only [Q]
      rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, hM.trace_eq_one, Complex.ofReal_sub,
        Complex.ofReal_one, ← hMP_eq]
    have hnone_row : ∀ a b, a = false ∨ b = false → (K none * M * (K none)ᴴ) a b = 0 := by
      intro a b hab
      rcases hab with rfl | rfl <;> simp [K, Matrix.mul_apply, conjTranspose_apply]
    have hsome_row : ∀ k a b, a = true ∨ b = true → (K (some k) * M * (K (some k))ᴴ) a b = 0 := by
      intro k a b hab
      rcases hab with rfl | rfl <;> simp [K, Matrix.mul_apply, conjTranspose_apply]
    rw [Fintype.sum_option]
    ext a b
    rw [Matrix.add_apply, Matrix.sum_apply]
    cases a <;> cases b
    · rw [hnone_row false false (Or.inl rfl), zero_add, diagonal_apply_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, ← hMQ_eq]
      have htr : ∀ k : ι × ι,
          (K (some k) * M * (K (some k))ᴴ) false false =
            (M * ((K (some k))ᴴ * K (some k))).trace := by
        intro k
        have ht : (K (some k) * M * (K (some k))ᴴ).trace =
            (K (some k) * M * (K (some k))ᴴ) false false := by
          rw [Matrix.trace, Fintype.sum_bool, Matrix.diag_apply, Matrix.diag_apply,
            hsome_row k true true (Or.inl rfl), zero_add]
        rw [← ht, Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
      simp_rw [htr]
      rw [← trace_sum, ← Matrix.mul_sum, hsome]
    · rw [hnone_row false true (Or.inl rfl), zero_add, Finset.sum_eq_zero (fun k _ =>
        hsome_row k false true (Or.inr rfl)), diagonal_apply_ne _ (by decide)]
    · rw [hnone_row true false (Or.inr rfl), zero_add, Finset.sum_eq_zero (fun k _ =>
        hsome_row k true false (Or.inl rfl)), diagonal_apply_ne _ (by decide)]
    · rw [Finset.sum_eq_zero (fun k _ => hsome_row k true true (Or.inl rfl)), add_zero,
        diagonal_apply_eq]
      simp only [↓reduceIte, ← hMP_eq]
      have ht : (K none * M * (K none)ᴴ).trace = (K none * M * (K none)ᴴ) true true := by
        rw [Matrix.trace, Fintype.sum_bool, Matrix.diag_apply, Matrix.diag_apply,
          hnone_row false false (Or.inl rfl), add_zero]
      rw [← ht, Matrix.trace_mul_cycle, hnone, Matrix.trace_mul_comm]
  let q : ℝ := fidelity ρ P
  have hq_eq : q = (ρ * P).trace.re := fidelity_pureState_right hρ.posSemidef hΦ_norm
  have hq0 : 0 ≤ q := fidelity_nonneg ρ P
  have hq1 : q ≤ 1 := fidelity_le_one hρ (isDensityMatrix_pureState hΦ_norm)
  rw [relativeEntropyOfEntanglement_eq, relativeEntropyOfResource_eq]
  refine le_csInf (relativeEntropyOfResource_nonempty exists_posDef_separable ρ) ?_
  rintro r ⟨σ, hσ, hEq⟩
  have hσ_dens := isDensityMatrix_of_mem_separableStates hσ
  have hp_le : (σ * P).trace.re ≤ (Fintype.card ι : ℝ)⁻¹ :=
    trace_mul_pureState_maxEntangled_le_of_isSeparable (isSeparable_iff_mem_separableStates.mpr hσ)
  have hp0 : 0 ≤ (σ * P).trace.re :=
    (Complex.nonneg_iff.mp (hσ_dens.posSemidef.trace_mul_nonneg (posSemidef_pureState Φ))).1
  let p : ℝ := (σ * P).trace.re
  have hp1 : p ≤ 1 := hp_le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos))
  have hdp := relativeEntropyBits_kraus_le Finset.univ K hK_tp hρ.posSemidef hσ_dens.posSemidef
  rw [hK_eval ρ hρ, hK_eval σ hσ_dens, ← hq_eq, hEq] at hdp
  let Dρ : Matrix Bool Bool ℂ := diagonal fun b : Bool => if b then (q : ℂ) else ((1 - q : ℝ) : ℂ)
  let Dσ : Matrix Bool Bool ℂ := diagonal fun b : Bool => if b then (p : ℂ) else ((1 - p : ℝ) : ℂ)
  have hsupp_D : SupportLE Dρ Dσ := by
    by_contra hns
    rw [relativeEntropyBits_of_not_supportLE hns] at hdp
    exact WithTop.coe_ne_top (top_le_iff.mp hdp)
  rw [relativeEntropyBits_of_supportLE hsupp_D, WithTop.coe_le_coe] at hdp
  have hD_val : relativeEntropyBitsReal Dρ Dσ =
      (-q * Real.logb 2 p - (1 - q) * Real.logb 2 (1 - p)) - binEntropyBits q := by
    have hcfc_diag : ∀ (f : Bool → ℝ),
        cfc Real.log (diagonal fun b : Bool => (f b : ℂ)) =
          diagonal fun b : Bool => (Real.log (f b) : ℂ) := by
      intro f
      have hhd : (diagonal fun b : Bool => (f b : ℂ)).IsHermitian := by
        rw [IsHermitian, diagonal_conjTranspose]; ext a b; cases a <;> cases b <;> simp
      have hT : (spectrum ℝ (diagonal fun b : Bool => (f b : ℂ)) ∪ Set.range f).Finite :=
        (diagonal fun b : Bool => (f b : ℂ)).finite_real_spectrum.union (Set.finite_range f)
      let Pol := Lagrange.interpolate hT.toFinset id Real.log
      have hPol : ∀ x ∈ spectrum ℝ (diagonal fun b : Bool => (f b : ℂ)) ∪ Set.range f,
          Pol.eval x = Real.log x := fun x hx =>
        Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _) (hT.mem_toFinset.mpr hx)
      have hc : cfc Real.log (diagonal fun b : Bool => (f b : ℂ)) =
          Polynomial.aeval (diagonal fun b : Bool => (f b : ℂ)) Pol := by
        rw [← cfc_polynomial Pol _ hhd.isSelfAdjoint]
        exact cfc_congr fun x hx => (hPol x (Or.inl hx)).symm
      have haeval : ∀ Q : Polynomial ℝ,
          Polynomial.aeval (diagonal fun b : Bool => (f b : ℂ)) Q =
            diagonal fun b : Bool => ((Q.eval (f b) : ℝ) : ℂ) := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p q ihp ihq =>
          rw [map_add, ihp, ihq]; ext a b; cases a <;> cases b <;> simp [Polynomial.eval_add]
        | monomial n r =>
          rw [Polynomial.aeval_monomial]; ext a b; cases a <;> cases b <;>
            simp [Algebra.algebraMap_eq_smul_one, diagonal_pow, Polynomial.eval_monomial,
              Complex.real_smul]
      rw [hc, haeval Pol]
      congr 1; funext b
      exact congrArg Complex.ofReal (hPol (f b) (Or.inr ⟨b, rfl⟩))
    have hDρ_eq : Dρ = diagonal fun b : Bool => ((if b then q else 1 - q : ℝ) : ℂ) := by
      ext a b; cases a <;> cases b <;> simp [Dρ]
    have hDσ_eq : Dσ = diagonal fun b : Bool => ((if b then p else 1 - p : ℝ) : ℂ) := by
      ext a b; cases a <;> cases b <;> simp [Dσ]
    rw [relativeEntropyBitsReal_eq, relativeEntropyReal, hDρ_eq, hDσ_eq, hcfc_diag, hcfc_diag,
      Matrix.mul_sub, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_sub, trace_diagonal,
      trace_diagonal, Complex.sub_re, Complex.re_sum, Complex.re_sum, Fintype.sum_bool,
      Fintype.sum_bool, binEntropyBits_eq_div_log_two,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [↓reduceIte, Bool.false_eq_true, ← Complex.ofReal_mul, Complex.ofReal_re,
      Real.negMulLog, Real.logb]
    ring
  rw [hD_val] at hdp
  have hterm1 : q * Real.logb 2 (Fintype.card ι) ≤ -q * Real.logb 2 p := by
    rcases hq0.eq_or_lt with hq_zero | hq_pos
    · rw [← hq_zero]; simp
    · have hp_pos : 0 < p := by
        rcases hp0.eq_or_lt with hp_zero | hpos
        · exfalso
          have hp0' : p = 0 := hp_zero.symm
          have hv : Dσ *ᵥ (fun b : Bool => if b then (1 : ℂ) else 0) = 0 := by
            ext b; cases b <;> simp [Dσ, hp0', mulVec, dotProduct]
          have h0 := congrFun (hsupp_D _ hv) true
          simp only [Dρ, mulVec, dotProduct, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
            diagonal_apply_eq, mul_one, mul_zero, add_zero, Pi.zero_apply] at h0
          exact hq_pos.ne' (Complex.ofReal_eq_zero.mp h0)
        · exact hpos
      have hlogp : Real.logb 2 p ≤ -Real.logb 2 (Fintype.card ι) := by
        calc
          Real.logb 2 p ≤ Real.logb 2 (Fintype.card ι : ℝ)⁻¹ :=
            Real.logb_le_logb_of_le (by norm_num) hp_pos hp_le
          _ = -Real.logb 2 (Fintype.card ι) := Real.logb_inv 2 (Fintype.card ι)
      nlinarith
  have hterm2 : 0 ≤ -(1 - q) * Real.logb 2 (1 - p) := by
    have hlog1p : Real.logb 2 (1 - p) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (sub_nonneg.mpr hp1) (by linarith)
    nlinarith
  linarith

/-- Exact evaluation `E_R(|Φ_ι⟩⟨Φ_ι|) = log₂ |ι|` for the maximally entangled state on `ι × ι`. -/
theorem relativeEntropyOfEntanglement_maxEntangled {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    relativeEntropyOfEntanglement (pureState (maxEntangled ι)) =
      Real.logb 2 (Fintype.card ι) := by
  have hdens := isDensityMatrix_pureState (norm_maxEntangled (ι := ι))
  have hup : relativeEntropyOfEntanglement (pureState (maxEntangled ι)) ≤
      Real.logb 2 (Fintype.card ι) :=
    relativeEntropyOfEntanglement_le_logb_left hdens
  have hlow := relativeEntropyOfEntanglement_ge_of_fidelity_maxEntangled hdens
  rw [fidelity_self hdens, one_mul, binEntropyBits_one, sub_zero] at hlow
  linarith


end BellOverlapBounds

end Papers.arxiv_2504_15025
