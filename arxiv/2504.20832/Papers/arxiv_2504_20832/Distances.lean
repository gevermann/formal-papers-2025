module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.Defs
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distance Inequalities and Exact Algebraic Identities

This module proves:
1. The full diamond-norm / spectral-norm / state-space distance chain of Section 2.1
   (`eq_distances`, L420-436) together with the pure-state fidelity-norm bound
   `√(2 - 2|⟨ω|τ⟩|) ≤ ‖|ω⟩ - |τ⟩‖₂`.
2. Properties of the restricted distance `stateDist` (triangle inequality, left-unitary
   invariance, right-unitary pullback, and monotonicity) and the orthogonal-branch norm identity.
3. Exact algebraic identities for `QFS`, `FPE`, `QFT = SWAP · FPE · QFS · (I ⊗ H^{⊗ n})`
   (L340-344, L789-791), `ADD` in the Fourier basis (`sec:add`, L509-522), and the backward
   QFT decomposition (`eq:backwardqft`, Section 3, L555-568).
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-! ### Trace Norm and Diamond-Norm Inequalities (`eq_distances`, L420-436) -/

section DistanceChain

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

omit [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E] in
private theorem sub_kronecker_right (A B : Matrix ι ι ℂ) (C : Matrix E E ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

/-- The trace norm of any square complex matrix is nonnegative. -/
theorem traceNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ A.traceNorm := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

/-- Triangle inequality for the matrix trace norm, proved directly from the variational
characterization `Matrix.traceNorm_eq_max_re_trace`. -/
theorem traceNorm_add_le (A B : Matrix ι ι ℂ) :
    (A + B).traceNorm ≤ A.traceNorm + B.traceNorm := by
  obtain ⟨U, hU, hUeq, _⟩ := (A + B).traceNorm_eq_max_re_trace
  rw [← hUeq, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (A.re_trace_conjTranspose_mul_le_traceNorm U hU)
    (B.re_trace_conjTranspose_mul_le_traceNorm U hU)

/-- Scaling a matrix by a nonnegative real scales its trace norm accordingly. -/
theorem traceNorm_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    ((c : ℂ) • A).traceNorm = c * A.traceNorm := by
  obtain ⟨U, hU, hUeq, _⟩ := ((c : ℂ) • A).traceNorm_eq_max_re_trace
  obtain ⟨V, hV, hVeq, _⟩ := A.traceNorm_eq_max_re_trace
  apply le_antisymm
  · rw [← hUeq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (A.re_trace_conjTranspose_mul_le_traceNorm U hU) hc
  · have hle := ((c : ℂ) • A).re_trace_conjTranspose_mul_le_traceNorm V hV
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hVeq] at hle
    exact hle

/-- Finite-sum triangle inequality for the matrix trace norm. -/
theorem traceNorm_sum_le {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ) :
    (∑ a ∈ s, f a).traceNorm ≤ ∑ a ∈ s, (f a).traceNorm := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : Matrix ι ι ℂ).traceNorm = 0 := by
      obtain ⟨U, _, hUeq, _⟩ := (0 : Matrix ι ι ℂ).traceNorm_eq_max_re_trace
      simp [← hUeq]
    rw [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-- The trace norm of a rank-one matrix `|a⟩⟨b|` is at most `‖a‖ · ‖b‖`. -/
theorem traceNorm_vecMulVec_le (a b : EuclideanSpace ℂ ι) :
    (Matrix.vecMulVec a.ofLp (star b.ofLp)).traceNorm ≤ ‖a‖ * ‖b‖ := by
  obtain ⟨U, hU, hUeq, _⟩ := (Matrix.vecMulVec a.ofLp (star b.ofLp)).traceNorm_eq_max_re_trace
  rw [← hUeq]
  have hUadj : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hU
  have htr : (Uᴴ * Matrix.vecMulVec a.ofLp (star b.ofLp)).trace =
      inner ℂ b (unitaryEquiv ⟨Uᴴ, hUadj⟩ a) := by
    rw [Matrix.trace, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [htr]
  calc (inner ℂ b (unitaryEquiv ⟨Uᴴ, hUadj⟩ a)).re
      ≤ ‖inner ℂ b (unitaryEquiv ⟨Uᴴ, hUadj⟩ a)‖ := Complex.re_le_norm _
    _ ≤ ‖b‖ * ‖unitaryEquiv ⟨Uᴴ, hUadj⟩ a‖ := norm_inner_le_norm _ _
    _ = ‖b‖ * ‖a‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖a‖ * ‖b‖ := mul_comm _ _

/-- For any two unit pure states `u, v`, half the trace distance between `|u⟩⟨u|` and `|v⟩⟨v|`
is bounded by the Euclidean distance `‖u - v‖₂`. -/
theorem half_traceNorm_pureState_sub_le (u v : EuclideanSpace ℂ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (1 / 2 : ℝ) * (pureState u - pureState v).traceNorm ≤ ‖u - v‖ := by
  have hdecomp : pureState u - pureState v =
      Matrix.vecMulVec u.ofLp (star (u - v).ofLp) +
        Matrix.vecMulVec (u - v).ofLp (star v.ofLp) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, pureState_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, WithLp.ofLp_sub, Pi.sub_apply, star_sub]
    ring
  rw [hdecomp]
  have h1 := traceNorm_add_le (Matrix.vecMulVec u.ofLp (star (u - v).ofLp))
    (Matrix.vecMulVec (u - v).ofLp (star v.ofLp))
  have h2 := traceNorm_vecMulVec_le u (u - v)
  have h3 := traceNorm_vecMulVec_le (u - v) v
  rw [hu, one_mul] at h2
  rw [hv, mul_one] at h3
  linarith

omit [DecidableEq ι] in
/-- Spectral decomposition of a density matrix into a convex combination of pure states:
every density matrix `ρ` satisfies `ρ = ∑ i, λ_i • |v_i⟩⟨v_i|` with `0 ≤ λ_i`, `∑ λ_i = 1`,
and `‖v_i‖ = 1`. -/
theorem exists_convex_pureState_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ (lam : ι → ℝ) (v : ι → EuclideanSpace ℂ ι),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧ (∀ i, ‖v i‖ = 1) ∧
      ρ = ∑ i, (lam i : ℂ) • pureState (v i) := by
  classical
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  refine ⟨hH.eigenvalues, fun i => WithLp.toLp 2 (fun j => U j i), ?_, ?_, ?_, ?_⟩
  · intro i
    exact hρ.posSemidef.eigenvalues_nonneg i
  · have htr := hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  · intro i
    have horth := (Matrix.mem_unitaryGroup_iff_orthonormal_cols U).mp hU
    exact horth.1 i
  · have hspec := hH.spectral_theorem
    ext r c
    have hrc := congrFun (congrFun hspec r) c
    rw [hrc]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, Matrix.sum_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (∑ j, U r j * (if j = k then (hH.eigenvalues j : ℂ) else 0)) * star (U c k) =
      (hH.eigenvalues k : ℂ) * (U r k * star (U c k))
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
    simp only [↓reduceIte]
    ring

/-- Applying a unitary channel `U` to a pure state `|ψ⟩⟨ψ|` produces `|U ψ⟩⟨U ψ|`. -/
theorem unitaryChannel_pureState (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryChannel U (pureState ψ) = pureState (unitaryEquiv U ψ) := by
  ext i j
  rw [unitaryChannel_eq_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pureState_apply, unitaryEquiv_apply,
    mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Global phase invariance of a unitary channel: `(e^{iφ} U) ρ (e^{iφ} U)ᴴ = U ρ Uᴴ`. -/
theorem unitaryChannel_phase_mul (φ : ℝ) (U : unitaryGroup ι ℂ) (ρ : Matrix ι ι ℂ) :
    let eU : unitaryGroup ι ℂ := ⟨Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, ← Complex.exp_conj,
        ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have h0 : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_smul]
      exact Matrix.mem_unitaryGroup_iff.mp U.2⟩
    unitaryChannel eU ρ = unitaryChannel U ρ := by
  intro eU
  rw [unitaryChannel_eq_mul, unitaryChannel_eq_mul]
  change (Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ)) * ρ *
      (Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ))ᴴ = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul,
    Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  have h0 : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero, one_smul]

/-- Operator norm is preserved by tensoring with the identity matrix on a nonempty reference
system `E`: `‖A ⊗ₖ 1_E‖_∞ = ‖A‖_∞` (`eq_distances`, L425). -/
theorem opNorm_kronecker_one [Nonempty E] (A : Matrix ι ι ℂ) :
    ‖A ⊗ₖ (1 : Matrix E E ℂ)‖ = ‖A‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ψ => ?_
    change ‖WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ.ofLp)‖ ≤ ‖A‖ * ‖ψ‖
    have hsq : ‖WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖ψ‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      let ψe : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => ψ.ofLp (i, e))
      have hact : ∑ i : ι, ‖((A ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ.ofLp) (i, e)‖ ^ 2 =
          ‖WithLp.toLp 2 (A *ᵥ ψe.ofLp)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        exact Matrix.kronecker_one_mulVec_apply A ψ.ofLp (i, e)
      rw [hact]
      have hbd : ‖WithLp.toLp 2 (A *ᵥ ψe.ofLp)‖ ≤ ‖A‖ * ‖ψe‖ := Matrix.l2_opNorm_mulVec A ψe
      have hbd2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      have hψe : ‖ψe‖ ^ 2 = ∑ x : ι, ‖ψ.ofLp (x, e)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [mul_pow, hψe] at hbd2
      exact hbd2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A ⊗ₖ (1 : Matrix E E ℂ)‖ * ‖v‖
    let ψ : EuclideanSpace ℂ (ι × E) := prodState v (ket e₀)
    have hnormψ : ‖ψ‖ = ‖v‖ := by rw [norm_prodState, norm_ket, mul_one]
    have hact : ‖WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ.ofLp)‖ =
        ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ := by
      have heq : WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ.ofLp) =
          prodState (WithLp.toLp 2 (A *ᵥ v.ofLp)) (ket e₀) := by
        ext ⟨i, e⟩
        change ((A ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ (prodState v (ket e₀)).ofLp) (i, e) = _
        rw [kronecker_mulVec_prodState, Matrix.one_mulVec, prodState_apply]
      rw [heq, norm_prodState, norm_ket, mul_one]
    rw [← hact, ← hnormψ]
    exact Matrix.l2_opNorm_mulVec (A ⊗ₖ (1 : Matrix E E ℂ)) ψ

/-- Bound from `eq_distances` (L421-424): for every density matrix `ρ_{AE}` and every phase `φ`,
`½ ‖((U - V) ⊗ I_E)(ρ_{AE})‖₁ ≤ ‖e^{iφ} U - V‖_∞`. -/
theorem half_traceNorm_unitaryChannel_sub_le_phase [Nonempty E]
    (U V : unitaryGroup ι ℂ) (φ : ℝ) {ρ : Matrix (ι × E) (ι × E) ℂ} (hρ : IsDensityMatrix ρ) :
    (1 / 2 : ℝ) *
        (unitaryChannel (onFirst (κ := E) U) ρ - unitaryChannel (onFirst (κ := E) V) ρ).traceNorm ≤
      ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ := by
  let eU : unitaryGroup ι ℂ := ⟨Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, ← Complex.exp_conj,
      ← Complex.exp_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have h0 : Complex.I * (φ : ℂ) + -Complex.I * (φ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp U.2⟩
  have hchanU : unitaryChannel (onFirst (κ := E) U) ρ = unitaryChannel (onFirst (κ := E) eU) ρ := by
    let MU : Matrix (ι × E) (ι × E) ℂ := onFirst (κ := E) U
    have hsmul : (onFirst (κ := E) eU : Matrix _ _ ℂ) = Complex.exp (Complex.I * φ) • MU := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [MU, Cslib.Quantum.coe_onFirst, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        smul_eq_mul]
      change (Complex.exp (Complex.I * φ) * (U : Matrix ι ι ℂ) a c) *
          (1 : Matrix E E ℂ) b d = _
      ring
    rw [unitaryChannel_eq_mul, unitaryChannel_eq_mul, hsmul]
    change MU * ρ * MUᴴ = (Complex.exp (Complex.I * φ) • MU) * ρ *
      (Complex.exp (Complex.I * φ) • MU)ᴴ
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_smul, smul_smul,
      Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have h0 : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [hchanU]
  obtain ⟨lam, v, hlam_nn, hlam_sum, hv_norm, rfl⟩ := exists_convex_pureState_of_isDensityMatrix hρ
  let term : (ι × E) → Matrix (ι × E) (ι × E) ℂ := fun i =>
    (lam i : ℂ) • (pureState (unitaryEquiv (onFirst (κ := E) eU) (v i)) -
      pureState (unitaryEquiv (onFirst (κ := E) V) (v i)))
  have hlin : unitaryChannel (onFirst (κ := E) eU) (∑ i, (lam i : ℂ) • pureState (v i)) -
      unitaryChannel (onFirst (κ := E) V) (∑ i, (lam i : ℂ) • pureState (v i)) =
      ∑ i, term i := by
    simp only [unitaryChannel_eq_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, ← Finset.sum_sub_distrib, ← smul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← unitaryChannel_pureState, ← unitaryChannel_pureState, unitaryChannel_eq_mul,
      unitaryChannel_eq_mul]
  rw [hlin]
  have hstep1 := traceNorm_sum_le Finset.univ term
  have hstep2 : (1 / 2 : ℝ) * ∑ i, (term i).traceNorm ≤
      ∑ i, lam i * ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    dsimp only [term]
    rw [traceNorm_smul_nonneg (hlam_nn i)]
    have hpure := half_traceNorm_pureState_sub_le
      (unitaryEquiv (onFirst (κ := E) eU) (v i))
      (unitaryEquiv (onFirst (κ := E) V) (v i))
      (by rw [LinearIsometryEquiv.norm_map, hv_norm i])
      (by rw [LinearIsometryEquiv.norm_map, hv_norm i])
    have hop : ‖unitaryEquiv (onFirst (κ := E) eU) (v i) -
        unitaryEquiv (onFirst (κ := E) V) (v i)‖ ≤
        ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ := by
      have hdiff : unitaryEquiv (onFirst (κ := E) eU) (v i) -
          unitaryEquiv (onFirst (κ := E) V) (v i) =
          WithLp.toLp 2
            ((((Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) ⊗ₖ
              (1 : Matrix E E ℂ))) *ᵥ (v i).ofLp) := by
        ext p
        simp only [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst]
        change ((eU : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix E E ℂ) *ᵥ (v i).ofLp) p -
            ((V : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix E E ℂ) *ᵥ (v i).ofLp) p =
          (((eU : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) ⊗ₖ (1 : Matrix E E ℂ) *ᵥ (v i).ofLp) p
        rw [sub_kronecker_right, Matrix.sub_mulVec]
        rfl
      rw [hdiff]
      calc ‖WithLp.toLp 2 _‖
          ≤ ‖(Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) ⊗ₖ
              (1 : Matrix E E ℂ)‖ * ‖v i‖ := Matrix.l2_opNorm_mulVec _ _
        _ = ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ := by
            rw [opNorm_kronecker_one, hv_norm i, mul_one]
    have hmul := mul_le_mul_of_nonneg_left (hpure.trans hop) (hlam_nn i)
    linarith
  calc (1 / 2 : ℝ) * (∑ i, term i).traceNorm
      ≤ (1 / 2 : ℝ) * ∑ i, (term i).traceNorm := mul_le_mul_of_nonneg_left hstep1 (by norm_num)
    _ ≤ ∑ i, lam i * ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ :=
        hstep2
    _ = (∑ i, lam i) * ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ :=
        (Finset.sum_mul ..).symm
    _ = _ := by rw [hlam_sum, one_mul]

/-- **Equation (`eq_distances`, L421-424)**: the diamond-norm distance between two unitary
channels is bounded by `‖e^{iφ} U - V‖_∞` for every global phase `φ`, and hence by `‖U - V‖_∞`. -/
theorem diamondDist_le_phase_opNorm [Nonempty ι] [Nonempty E]
    (U V : unitaryGroup ι ℂ) (φ : ℝ) :
    diamondDist (E := E) U V ≤
      ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ := by
  rw [diamondDist_eq_half_sSup]
  have hne : { r : ℝ | ∃ ρ : Matrix (ι × E) (ι × E) ℂ, IsDensityMatrix ρ ∧
      r = (unitaryChannel (onFirst (κ := E) U) ρ -
        unitaryChannel (onFirst (κ := E) V) ρ).traceNorm }.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact ⟨_, pureState (ket (i₀, e₀)), isDensityMatrix_pureState (norm_ket _), rfl⟩
  have hle : sSup { r : ℝ | ∃ ρ : Matrix (ι × E) (ι × E) ℂ, IsDensityMatrix ρ ∧
      r = (unitaryChannel (onFirst (κ := E) U) ρ -
        unitaryChannel (onFirst (κ := E) V) ρ).traceNorm } ≤
      2 * ‖Complex.exp (Complex.I * φ) • (U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ := by
    refine csSup_le hne ?_
    rintro r ⟨ρ, hρ, rfl⟩
    have h := half_traceNorm_unitaryChannel_sub_le_phase U V φ hρ
    linarith
  linarith

/-- **Equation (`eq_distances`, L421-424)**: `dist_◇(U, V) ≤ ‖U - V‖_∞`. -/
theorem diamondDist_le_opNorm [Nonempty ι] [Nonempty E] (U V : unitaryGroup ι ℂ) :
    diamondDist (E := E) U V ≤ ‖(U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ := by
  simpa using diamondDist_le_phase_opNorm (E := E) U V 0

/-- **Equation (`eq_distances`, L425-427)**: the spectral norm `‖(U - V) ⊗ I_E‖_∞` equals the
supremum of `‖((U - V) ⊗ I_E) ψ‖₂` over unit pure states `ψ`. -/
theorem opNorm_eq_stateDist_unitSphere [Nonempty ι] [Nonempty E] (U V : unitaryGroup ι ℂ) :
    ‖(U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)‖ =
      stateDist { ψ : EuclideanSpace ℂ (ι × E) | ‖ψ‖ = 1 } U V := by
  rw [← opNorm_kronecker_one (E := E), stateDist_eq_sSup]
  let D : Matrix (ι × E) (ι × E) ℂ :=
    ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) ⊗ₖ (1 : Matrix E E ℂ)
  have hdiff : ∀ ψ : EuclideanSpace ℂ (ι × E),
      unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ =
        WithLp.toLp 2 (D *ᵥ ψ.ofLp) := by
    intro ψ
    ext p
    simp only [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst]
    change (((U : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ.ofLp) p -
        (((V : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ ψ.ofLp) p = (D *ᵥ ψ.ofLp) p
    simp only [D, sub_kronecker_right, Matrix.sub_mulVec]
    rfl
  set S : Set ℝ := { r : ℝ | ∃ ψ : EuclideanSpace ℂ (ι × E), ‖ψ‖ = 1 ∧
    r = ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖ }
  have hne : S.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨e₀⟩ := ‹Nonempty E›
    exact ⟨_, ket (i₀, e₀), norm_ket _, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨‖D‖, ?_⟩
    rintro r ⟨ψ, hψ, rfl⟩
    rw [hdiff ψ]
    simpa [hψ] using Matrix.l2_opNorm_mulVec D ψ
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    obtain ⟨r₀, ⟨ψ₀, hψ₀, rfl⟩⟩ := hne
    refine ContinuousLinearMap.opNorm_le_bound _
      (le_csSup_of_le hbdd ⟨ψ₀, hψ₀, rfl⟩ (norm_nonneg _)) fun ψ => ?_
    change ‖WithLp.toLp 2 (D *ᵥ ψ.ofLp)‖ ≤ sSup S * ‖ψ‖
    by_cases h0 : ψ = 0
    · subst h0; simp
    · have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr h0
      let u : EuclideanSpace ℂ (ι × E) := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
          inv_mul_cancel₀ hpos.ne']
      have hmem : ‖WithLp.toLp 2 (D *ᵥ u.ofLp)‖ ∈ S := ⟨u, hu, by rw [hdiff u]⟩
      have hle : ‖WithLp.toLp 2 (D *ᵥ u.ofLp)‖ ≤ sSup S := le_csSup hbdd hmem
      have hscale : WithLp.toLp 2 (D *ᵥ u.ofLp) =
          ((‖ψ‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (D *ᵥ ψ.ofLp) := by
        ext p
        change (D *ᵥ (((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ.ofLp)) p = _
        rw [Matrix.mulVec_smul]
        rfl
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)] at hle
      have := mul_le_mul_of_nonneg_right hle hpos.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hpos.ne'] at this
  · refine csSup_le hne ?_
    rintro r ⟨ψ, hψ, rfl⟩
    rw [hdiff ψ]
    exact (Matrix.l2_opNorm_mulVec D ψ).trans (by rw [hψ, mul_one])

/-- **Pure-state fidelity-norm bound** (Section 2.1, L431-432): for any two unit vectors
`ω, τ`, `√(2 - 2|⟨ω|τ⟩|) ≤ ‖ω - τ‖₂`, so `ℓ₂`-closeness guarantees high state fidelity. -/
theorem sqrt_two_sub_two_norm_inner_le_norm_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ω τ : H} (hω : ‖ω‖ = 1) (hτ : ‖τ‖ = 1) :
    Real.sqrt (2 - 2 * ‖inner ℂ ω τ‖) ≤ ‖ω - τ‖ := by
  have hsq : ‖ω - τ‖ ^ 2 = 2 - 2 * (inner ℂ ω τ).re := by
    rw [norm_sub_sq (𝕜 := ℂ), hω, hτ]
    simp only [RCLike.re_to_complex, one_pow]
    ring
  have hre : (inner ℂ ω τ).re ≤ ‖inner ℂ ω τ‖ := Complex.re_le_norm _
  have hle : 2 - 2 * ‖inner ℂ ω τ‖ ≤ ‖ω - τ‖ ^ 2 := by linarith
  exact (Real.sqrt_le_left (norm_nonneg _)).mpr hle

/-! ### Properties of Restricted State Distance `stateDist` -/

theorem stateDist_le_of_forall {R : Set (EuclideanSpace ℂ (ι × E))} {U V : unitaryGroup ι ℂ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ ψ ∈ R,
      ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖ ≤ ε) :
    stateDist R U V ≤ ε := by
  rw [stateDist_eq_sSup]
  by_cases hne : R.Nonempty
  · refine csSup_le (by obtain ⟨ψ, hψ⟩ := hne; exact ⟨_, ψ, hψ, rfl⟩) ?_
    rintro r ⟨ψ, hψ, rfl⟩
    exact h ψ hψ
  · have hemp : { r : ℝ | ∃ ψ ∈ R,
        r = ‖unitaryEquiv (onFirst (κ := E) U) ψ -
          unitaryEquiv (onFirst (κ := E) V) ψ‖ } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro ψ hψ; exact False.elim (hne ⟨ψ, hψ⟩)
    rw [hemp, Real.sSup_empty]
    exact hε

theorem stateDist_mul_left (R : Set (EuclideanSpace ℂ (ι × E))) (W U V : unitaryGroup ι ℂ) :
    stateDist R (W * U) (W * V) = stateDist R U V := by
  simp only [stateDist_eq_sSup]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun ψ => and_congr_right fun _ => ?_
  have hmul : ∀ X : unitaryGroup ι ℂ, onFirst (κ := E) (W * X) =
      onFirst (κ := E) W * onFirst (κ := E) X := by
    intro X
    apply Subtype.ext
    simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]
  rw [hmul U, hmul V, unitaryEquiv_mul, unitaryEquiv_mul, ← map_sub,
    LinearIsometryEquiv.norm_map]

theorem stateDist_mul_right (R : Set (EuclideanSpace ℂ (ι × E))) (U V W : unitaryGroup ι ℂ) :
    stateDist R (U * W) (V * W) =
      stateDist (unitaryEquiv (onFirst (κ := E) W) '' R) U V := by
  simp only [stateDist_eq_sSup]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  have hmul : ∀ X : unitaryGroup ι ℂ, onFirst (κ := E) (X * W) =
      onFirst (κ := E) X * onFirst (κ := E) W := by
    intro X
    apply Subtype.ext
    simp [Cslib.Quantum.coe_onFirst, ← Matrix.mul_kronecker_mul]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨unitaryEquiv (onFirst (κ := E) W) ψ, ⟨ψ, hψ, rfl⟩, ?_⟩
    rw [hmul U, hmul V, unitaryEquiv_mul, unitaryEquiv_mul]
  · rintro ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
    refine ⟨ψ, hψ, ?_⟩
    rw [hmul U, hmul V, unitaryEquiv_mul, unitaryEquiv_mul]

theorem stateDist_triangle {R : Set (EuclideanSpace ℂ (ι × E))} (hbd : ∀ ψ ∈ R, ‖ψ‖ = 1)
    (U V W : unitaryGroup ι ℂ) :
    stateDist R U W ≤ stateDist R U V + stateDist R V W := by
  have hbdd : ∀ A B : unitaryGroup ι ℂ,
      BddAbove { r : ℝ | ∃ ψ ∈ R,
        r = ‖unitaryEquiv (onFirst (κ := E) A) ψ - unitaryEquiv (onFirst (κ := E) B) ψ‖ } := by
    intro A B
    refine ⟨2, ?_⟩
    rintro r ⟨ψ, hψ, rfl⟩
    calc ‖unitaryEquiv (onFirst (κ := E) A) ψ - unitaryEquiv (onFirst (κ := E) B) ψ‖
        ≤ ‖unitaryEquiv (onFirst (κ := E) A) ψ‖ + ‖unitaryEquiv (onFirst (κ := E) B) ψ‖ :=
          norm_sub_le _ _
      _ = 2 := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hbd ψ hψ]; norm_num
  have hnn : ∀ A B : unitaryGroup ι ℂ, 0 ≤ stateDist R A B := by
    intro A B
    by_cases hne : R.Nonempty
    · obtain ⟨ψ, hψ⟩ := hne
      rw [stateDist_eq_sSup]
      exact le_csSup_of_le (hbdd A B) ⟨ψ, hψ, rfl⟩ (norm_nonneg _)
    · have hemp : { r : ℝ | ∃ ψ ∈ R,
          r = ‖unitaryEquiv (onFirst (κ := E) A) ψ -
            unitaryEquiv (onFirst (κ := E) B) ψ‖ } = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro ψ hψ; exact False.elim (hne ⟨ψ, hψ⟩)
      rw [stateDist_eq_sSup, hemp, Real.sSup_empty]
  refine stateDist_le_of_forall (add_nonneg (hnn U V) (hnn V W)) fun ψ hψ => ?_
  calc ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) W) ψ‖
      ≤ ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖ +
          ‖unitaryEquiv (onFirst (κ := E) V) ψ - unitaryEquiv (onFirst (κ := E) W) ψ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ stateDist R U V + stateDist R V W := by
        rw [stateDist_eq_sSup, stateDist_eq_sSup]
        exact add_le_add (le_csSup (hbdd U V) ⟨ψ, hψ, rfl⟩) (le_csSup (hbdd V W) ⟨ψ, hψ, rfl⟩)

theorem stateDist_mono {R₁ R₂ : Set (EuclideanSpace ℂ (ι × E))} (hsub : R₁ ⊆ R₂)
    (hbd : ∀ ψ ∈ R₂, ‖ψ‖ = 1) (U V : unitaryGroup ι ℂ) :
    stateDist R₁ U V ≤ stateDist R₂ U V := by
  have hbdd : BddAbove { r : ℝ | ∃ ψ ∈ R₂,
      r = ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖ } := by
    refine ⟨2, ?_⟩
    rintro r ⟨ψ, hψ, rfl⟩
    calc ‖unitaryEquiv (onFirst (κ := E) U) ψ - unitaryEquiv (onFirst (κ := E) V) ψ‖
        ≤ ‖unitaryEquiv (onFirst (κ := E) U) ψ‖ + ‖unitaryEquiv (onFirst (κ := E) V) ψ‖ :=
          norm_sub_le _ _
      _ = 2 := by
          rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hbd ψ hψ]; norm_num
  have hnn : 0 ≤ stateDist R₂ U V := by
    by_cases hne : R₂.Nonempty
    · obtain ⟨ψ, hψ⟩ := hne
      rw [stateDist_eq_sSup]
      exact le_csSup_of_le hbdd ⟨ψ, hψ, rfl⟩ (norm_nonneg _)
    · have hemp : { r : ℝ | ∃ ψ ∈ R₂,
          r = ‖unitaryEquiv (onFirst (κ := E) U) ψ -
            unitaryEquiv (onFirst (κ := E) V) ψ‖ } = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro ψ hψ; exact False.elim (hne ⟨ψ, hψ⟩)
      rw [stateDist_eq_sSup, hemp, Real.sSup_empty]
  refine stateDist_le_of_forall hnn fun ψ hψ => ?_
  rw [stateDist_eq_sSup]
  exact le_csSup hbdd ⟨ψ, hsub hψ, rfl⟩

omit [DecidableEq E] in
/-- **Orthogonal-branch norm-squared identity**: if the environment branch vectors
`w_j = ∑_m β_{j,m} |m⟩` are mutually orthogonal (`∑_m β_{j,m} β_{ℓ,m}^* = 0` for `j ≠ ℓ`),
then `‖∑_j v_j ⊗ w_j‖₂² = ∑_j (∑_m |β_{j,m}|²) ‖v_j‖₂²`. -/
theorem norm_sq_sum_tensor_orthogonal {α κ : Type*} [Fintype α] [Fintype κ]
    (v : α → EuclideanSpace ℂ κ) (β : α → E → ℂ)
    (horth : ∀ j l, j ≠ l → ∑ m : E, β j m * star (β l m) = 0) :
    ‖WithLp.toLp 2 (fun p : κ × E => ∑ j : α, β j p.2 * (v j).ofLp p.1)‖ ^ 2 =
      ∑ j : α, (∑ m : E, ‖β j m‖ ^ 2) * ‖v j‖ ^ 2 := by
  classical
  have hcomplex : ((‖WithLp.toLp 2 (fun p : κ × E =>
        ∑ j : α, β j p.2 * (v j).ofLp p.1)‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : α, (∑ m : E, ‖β j m‖ ^ 2) * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hnorm : ((∑ x : κ, ∑ y : E, ‖∑ j : α, β j y * (v j).ofLp x‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : κ, ∑ y : E, ∑ j : α, ∑ l : α,
          β j y * (v j).ofLp x * (star (β l y) * star ((v l).ofLp x)) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hsq : ((‖∑ j : α, β j y * (v j).ofLp x‖ : ℝ) : ℂ) ^ 2 =
          (∑ j : α, β j y * (v j).ofLp x) * star (∑ l : α, β l y * (v l).ofLp x) := by
        rw [← Complex.ofReal_pow, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul']
    rw [hnorm]
    have hrearr : ∑ x : κ, ∑ y : E, ∑ j : α, ∑ l : α,
        β j y * (v j).ofLp x * (star (β l y) * star ((v l).ofLp x)) =
        ∑ j : α, ∑ l : α,
          (∑ y : E, β j y * star (β l y)) * (∑ x : κ, (v j).ofLp x * star ((v l).ofLp x)) := by
      simp_rw [Finset.sum_mul_sum]
      trans ∑ j : α, ∑ l : α, ∑ y : E, ∑ x : κ,
          β j y * (v j).ofLp x * (star (β l y) * star ((v l).ofLp x))
      · rw [Finset.sum_comm]
        trans ∑ y : E, ∑ j : α, ∑ l : α, ∑ x : κ,
            β j y * (v j).ofLp x * (star (β l y) * star ((v l).ofLp x))
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
        ring
    have hsum1 : ∑ x : κ, ∑ y : E, ∑ j : α, ∑ l : α,
        β j y * (v j).ofLp x * (star (β l y) * star ((v l).ofLp x)) =
        ∑ j : α, (∑ y : E, β j y * star (β j y)) *
          (∑ x : κ, (v j).ofLp x * star ((v j).ofLp x)) := by
      rw [hrearr]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · intro l _ hlj
        rw [horth j l (Ne.symm hlj), zero_mul]
      · simp
    calc ∑ x : κ, ∑ y : E, ∑ i : α, ∑ j : α,
          (β i y * (v i).ofLp x) * (star (β j y) * star ((v j).ofLp x))
        = ∑ j : α, (∑ y : E, β j y * star (β j y)) *
            (∑ x : κ, (v j).ofLp x * star ((v j).ofLp x)) := hsum1
      _ = ((∑ j : α, (∑ m : E, ‖β j m‖ ^ 2) * ‖v j‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          · refine Finset.sum_congr rfl fun m _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
          · rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
            push_cast
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
  exact Complex.ofReal_injective hcomplex

end DistanceChain

/-! ### Exact Algebraic Identities (`eq_QFS`, `eq_FPE`, `eq_overview_eq`, `sec:add`,
`eq:backwardqft`) -/

section ExactIdentities

/-- Reindex a product state on `(Fin n → Bool) × (Fin n → Bool)` onto the meshed `2n`-qubit line. -/
noncomputable def meshedProd (n : ℕ) (φ ψ : Qubits n) : Qubits (2 * n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (meshedEquiv n).symm (prodState φ ψ)

theorem meshedProd_apply (n : ℕ) (φ ψ : Qubits n) (x : Fin (2 * n) → Bool) :
    (meshedProd n φ ψ).ofLp x = φ.ofLp (meshedEquiv n x).1 * ψ.ofLp (meshedEquiv n x).2 := by
  change (prodState φ ψ).ofLp (meshedEquiv n x) = _
  exact prodState_apply φ ψ (meshedEquiv n x)

private theorem reindex_meshedProd (n : ℕ)
    (U : unitaryGroup ((Fin n → Bool) × (Fin n → Bool)) ℂ) (φ ψ : Qubits n) :
    unitaryEquiv (reindexUnitary (meshedEquiv n) U) (meshedProd n φ ψ) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (meshedEquiv n).symm
        (unitaryEquiv U (prodState φ ψ)) := by
  ext x
  simp only [unitaryEquiv_apply, mulVec, dotProduct, reindexUnitary_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply]
  change ∑ y, (U : Matrix _ _ ℂ) (meshedEquiv n x) (meshedEquiv n y) *
      (prodState φ ψ).ofLp (meshedEquiv n y) =
    ∑ p, (U : Matrix _ _ ℂ) (meshedEquiv n x) p * (prodState φ ψ).ofLp p
  exact Fintype.sum_equiv (meshedEquiv n) _ _ fun _ => rfl

/-- **Equation (`eq_QFS`, L443-444)**: `QFS_AB |j⟩_A |φ(b)⟩_B = |j⟩_A |φ(b + j)⟩_B`. -/
theorem qfsAB_eval_ket_fourier (n : ℕ) (j b : ZMod (2 ^ n)) :
    unitaryEquiv (qfsAB n) (meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n b)) =
      meshedProd n (ket ((bitsEquivZMod n).symm j)) (fourierState n (b + j)) := by
  ext x
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
  · rw [qfsAB_apply, ite_eq_left rfl, meshedProd_apply, meshedProd_apply, ket_apply]
    by_cases h1 : (meshedEquiv n x).1 = (bitsEquivZMod n).symm j
    · simp only [h1, ↓reduceIte, one_mul, Equiv.apply_symm_apply, fourierState_apply]
      rw [← mul_assoc, mul_comm (ZMod.stdAddChar _), mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2
      ring
    · simp [h1]
  · intro y _ hy
    rw [qfsAB_apply, ite_eq_right (Ne.symm hy), zero_mul]
  · simp

/-- **Equation (`eq_FPE`, L473)**: `FPE_AB |b⟩_A |φ(j)⟩_B = |b ⊕ j⟩_A |φ(j)⟩_B`. -/
theorem fpeAB_eval_ket_fourier (n : ℕ) (b j : Fin n → Bool) :
    unitaryEquiv (fpeAB n)
        (meshedProd n (ket b) (fourierState n (bitsEquivZMod n j))) =
      meshedProd n (ket (fun i => b i ^^ j i)) (fourierState n (bitsEquivZMod n j)) := by
  rw [fpeAB_eq_reindex, reindex_meshedProd]
  congr 1
  rw [unitaryEquiv_mul, unitaryEquiv_mul]
  have h1 : unitaryEquiv (onSecond (star (qftOnQubits n)))
      (prodState (ket b) (fourierState n (bitsEquivZMod n j))) = prodState (ket b) (ket j) := by
    ext ⟨a, k⟩
    rw [unitaryEquiv_apply, Cslib.Quantum.coe_onSecond, kronecker_mulVec_prodState,
      Matrix.one_mulVec, prodState_apply]
    have hinv : ((star (qftOnQubits n) : unitaryGroup _ ℂ) : Matrix _ _ ℂ) *ᵥ
        (fourierState n (bitsEquivZMod n j)).ofLp = (ket j).ofLp := by
      have hfq : fourierState n (bitsEquivZMod n j) = unitaryEquiv (qftOnQubits n) (ket j) := by
        rw [fourierState_eq_qft, Equiv.symm_apply_apply]
      rw [hfq, unitaryEquiv_apply, Matrix.mulVec_mulVec]
      have hst : (star (qftOnQubits n)).val * (qftOnQubits n).val = 1 := by
        rw [Unitary.coe_star]
        exact (Matrix.mem_unitaryGroup_iff').mp (qftOnQubits n).2
      rw [hst, Matrix.one_mulVec]
    dsimp only
    rw [hinv]
  have h2 : unitaryEquiv (xorBtoA n) (prodState (ket b) (ket j)) =
      prodState (ket (fun i => b i ^^ j i)) (ket j) := by
    ext ⟨a, k⟩
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (b, j)]
    · rw [xorBtoA_apply, prodState_apply, prodState_apply, ket_apply, ket_apply, ket_apply,
        ket_apply]
      simp only [↓reduceIte, mul_one]
      by_cases h1 : a = fun i => b i ^^ j i <;> by_cases h2 : k = j <;> simp [h1, h2]
    · intro p _ hp
      rw [prodState_apply, ket_apply, ket_apply]
      have : ¬(p.1 = b ∧ p.2 = j) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
      by_cases h1 : p.1 = b <;> by_cases h2 : p.2 = j <;> simp_all
    · simp
  have h3 : unitaryEquiv (onSecond (qftOnQubits n))
      (prodState (ket (fun i => b i ^^ j i)) (ket j)) =
      prodState (ket (fun i => b i ^^ j i)) (fourierState n (bitsEquivZMod n j)) := by
    ext ⟨a, k⟩
    rw [unitaryEquiv_apply, Cslib.Quantum.coe_onSecond, kronecker_mulVec_prodState,
      Matrix.one_mulVec, prodState_apply]
    have hfq : (qftOnQubits n).val *ᵥ (ket j).ofLp =
        (fourierState n (bitsEquivZMod n j)).ofLp := by
      have : fourierState n (bitsEquivZMod n j) = unitaryEquiv (qftOnQubits n) (ket j) := by
        rw [fourierState_eq_qft, Equiv.symm_apply_apply]
      rw [this, unitaryEquiv_apply]
    dsimp only
    rw [hfq]
  rw [h1, h2, h3]

private theorem hadamardOnB_ket_zero (n : ℕ) (a : Fin n → Bool) :
    unitaryEquiv (hadamardOnB n) (meshedProd n (ket a) (ket (fun _ => false))) =
      meshedProd n (ket a) (fourierState n 0) := by
  rw [hadamardOnB_eq_reindex, reindex_meshedProd]
  congr 1
  ext ⟨u, k⟩
  rw [unitaryEquiv_apply, Cslib.Quantum.coe_onSecond, kronecker_mulVec_prodState,
    Matrix.one_mulVec, prodState_apply]
  have h0 : ((hadamardN n).val *ᵥ (ket (fun _ => false)).ofLp) k =
      (fourierState n 0).ofLp k :=
    congrArg (fun v : Qubits n => v.ofLp k) (hadamardN_ket_zero n)
  dsimp only
  rw [h0]

/-- **Exact uniform QFT decomposition (`eq_overview_eq`, L340-344, L789-791)**:
on any basis state `|j⟩_A |0⟩_B`,
`SWAP · FPE · QFS · (I_A ⊗ H_B^{⊗ n}) |j⟩_A |0⟩_B = QFT_AB |j⟩_A |0⟩_B`. -/
theorem qftAB_eq_comp_ket_zero (n : ℕ) (a : Fin n → Bool) :
    unitaryEquiv (swapAB n * fpeAB n * qfsAB n * hadamardOnB n)
        (meshedProd n (ket a) (ket (fun _ => false))) =
      unitaryEquiv (qftAB n) (meshedProd n (ket a) (ket (fun _ => false))) := by
  rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul, hadamardOnB_ket_zero]
  have hQFS : unitaryEquiv (qfsAB n) (meshedProd n (ket a) (fourierState n 0)) =
      meshedProd n (ket a) (fourierState n (bitsEquivZMod n a)) := by
    have ha : ket a = ket ((bitsEquivZMod n).symm (bitsEquivZMod n a)) := by simp
    rw [ha, qfsAB_eval_ket_fourier, zero_add]
  rw [hQFS, fpeAB_eval_ket_fourier]
  have hxor : (fun i => a i ^^ a i) = fun _ => false := funext fun i => by simp
  rw [hxor]
  ext x
  rw [unitaryEquiv_apply, unitaryEquiv_apply, qftAB_eq_reindex]
  have hLHS : ((swapAB n : Matrix _ _ ℂ) *ᵥ
      (meshedProd n (ket (fun _ => false)) (fourierState n (bitsEquivZMod n a))).ofLp) x =
      (if (meshedEquiv n x).2 = fun _ => false then
        (fourierState n (bitsEquivZMod n a)).ofLp (bitRev n (meshedEquiv n x).1)
      else 0) := by
    rw [mulVec, dotProduct]
    let y₀ : Fin (2 * n) → Bool :=
      (meshedEquiv n).symm (bitRev n (meshedEquiv n x).2, bitRev n (meshedEquiv n x).1)
    rw [Finset.sum_eq_single y₀]
    · have hy1 : (meshedEquiv n y₀).1 = bitRev n (meshedEquiv n x).2 := by simp [y₀]
      have hy2 : (meshedEquiv n y₀).2 = bitRev n (meshedEquiv n x).1 := by simp [y₀]
      rw [swapAB_apply, hy1, hy2, bitRev_involutive, bitRev_involutive, ite_eq_left ⟨rfl, rfl⟩,
        one_mul, meshedProd_apply, hy1, hy2, ket_apply]
      have hbr : (bitRev n (meshedEquiv n x).2 = fun _ => false) ↔
          (meshedEquiv n x).2 = fun _ => false := by
        constructor
        · intro h
          have := congrArg (bitRev n) h
          rwa [bitRev_involutive, bitRev_false] at this
        · intro h; rw [h, bitRev_false]
      rw [if_congr hbr rfl rfl]
      split_ifs <;> simp
    · intro y _ hy
      rw [swapAB_apply]
      have hne : ¬((meshedEquiv n x).1 = bitRev n (meshedEquiv n y).2 ∧
          (meshedEquiv n x).2 = bitRev n (meshedEquiv n y).1) := by
        rintro ⟨h1, h2⟩
        apply hy
        apply (meshedEquiv n).injective
        apply Prod.ext
        · have := congrArg (bitRev n) h2
          rw [bitRev_involutive] at this
          simp [y₀, this]
        · have := congrArg (bitRev n) h1
          rw [bitRev_involutive] at this
          simp [y₀, this]
      rw [ite_eq_right hne, zero_mul]
    · simp
  have hRHS : (((reindexUnitary (meshedEquiv n) (onFirst (qftReversedOnQubits n)) :
        unitaryGroup _ ℂ) : Matrix _ _ ℂ) *ᵥ
      (meshedProd n (ket a) (ket (fun _ => false))).ofLp) x =
      (if (meshedEquiv n x).2 = fun _ => false then
        (fourierState n (bitsEquivZMod n a)).ofLp (bitRev n (meshedEquiv n x).1)
      else 0) := by
    rw [mulVec, dotProduct]
    let y₀ : Fin (2 * n) → Bool := (meshedEquiv n).symm (a, fun _ => false)
    rw [Finset.sum_eq_single y₀]
    · rw [reindexUnitary_apply, Cslib.Quantum.onFirst_apply, meshedProd_apply]
      simp only [y₀, Equiv.apply_symm_apply, ket_apply, ↓reduceIte, mul_one]
      by_cases hb : (meshedEquiv n x).2 = fun _ => false
      · simp only [hb, ↓reduceIte, mul_one]
        rw [qftReversedOnQubits_eq_mul, Submonoid.coe_mul, Matrix.mul_apply]
        rw [Finset.sum_eq_single (bitRev n (meshedEquiv n x).1)]
        · rw [bitRevUnitary_apply, bitRev_involutive, ite_eq_left rfl, one_mul, qftOnQubits_apply,
            fourierState_apply]
        · intro k _ hk
          rw [bitRevUnitary_apply]
          have hne : (meshedEquiv n x).1 ≠ bitRev n k := fun h => hk (by
            have := congrArg (bitRev n) h
            rw [bitRev_involutive] at this
            exact this.symm)
          rw [ite_eq_right hne, zero_mul]
        · simp
      · simp [hb]
    · intro y _ hy
      rw [meshedProd_apply, ket_apply, ket_apply]
      have : ¬((meshedEquiv n y).1 = a ∧ (meshedEquiv n y).2 = fun _ => false) := by
        rintro ⟨h1, h2⟩
        apply hy
        apply (meshedEquiv n).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext h1 h2
      by_cases h1 : (meshedEquiv n y).1 = a <;>
        by_cases h2 : (meshedEquiv n y).2 = fun _ => false <;>
        simp_all
    · simp
  rw [hLHS]
  exact hRHS.symm

/-- On any tripartite state `ψ ∈ S`, `QFT_AB` agrees with
`SWAP · FPE · QFS · (I_A ⊗ H_B^{⊗ n})` (`eq_overview_eq`, L789-791). -/
theorem qftAB_eq_comp_on_stateSetS (n : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
    {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)} (hψ : ψ ∈ stateSetS n E) :
    unitaryEquiv (onFirst (κ := E) (swapAB n * fpeAB n * qfsAB n * hadamardOnB n)) ψ =
      unitaryEquiv (onFirst (κ := E) (qftAB n)) ψ := by
  rw [mem_stateSetS_iff] at hψ
  ext ⟨x, e⟩
  rw [unitaryEquiv_apply, unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Cslib.Quantum.coe_onFirst,
    Matrix.kronecker_one_mulVec_apply, Matrix.kronecker_one_mulVec_apply]
  have hcol : ∀ y : Fin (2 * n) → Bool, (meshedEquiv n y).2 = (fun _ => false) →
      ((swapAB n * fpeAB n * qfsAB n * hadamardOnB n : unitaryGroup _ ℂ) : Matrix _ _ ℂ) x y =
      ((qftAB n : unitaryGroup _ ℂ) : Matrix _ _ ℂ) x y := by
    intro y hy
    have hyket : meshedProd n (ket (meshedEquiv n y).1) (ket (fun _ => false)) = ket y := by
      ext z
      rw [meshedProd_apply, ket_apply, ket_apply, ket_apply]
      have hiff : ((meshedEquiv n z).1 = (meshedEquiv n y).1 ∧
          (meshedEquiv n z).2 = fun _ => false) ↔ z = y := by
        rw [← hy, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]
      by_cases h1 : (meshedEquiv n z).1 = (meshedEquiv n y).1 <;>
        by_cases h2 : (meshedEquiv n z).2 = fun _ => false <;> simp_all
    have hq := congrArg (fun v : Qubits (2 * n) => v.ofLp x)
      (qftAB_eq_comp_ket_zero n (meshedEquiv n y).1)
    rw [hyket, unitaryEquiv_apply, unitaryEquiv_apply] at hq
    simpa [mulVec, dotProduct] using hq
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : (meshedEquiv n y).2 = fun _ => false
  · rw [hcol y hy]
  · rw [hψ.2 y e hy, mul_zero, mul_zero]

/-- Applying `QFS · (I_A ⊗ H_B^{⊗ n})` maps `S_uni^{(P)}` into `T_uni^{(P)}`
(used in Proof of Lemma 1.1, L805-808). -/
theorem qfs_hadamard_maps_uniformS_to_uniformT (n : ℕ) {E : Type*} [Fintype E] [DecidableEq E]
    (P : ℝ) {ψ : EuclideanSpace ℂ ((Fin (2 * n) → Bool) × E)}
    (hψ : ψ ∈ uniformStateSetS n E P) :
    unitaryEquiv (onFirst (κ := E) (qfsAB n * hadamardOnB n)) ψ ∈ uniformStateSetT n E P := by
  rw [mem_uniformStateSetS_iff, mem_stateSetS_iff] at hψ
  rw [mem_uniformStateSetT_iff]
  refine ⟨ampS n ψ, ?_, ?_, hψ.2⟩
  · rw [LinearIsometryEquiv.norm_map, hψ.1.1]
  · intro x e
    rw [unitaryEquiv_apply, Cslib.Quantum.coe_onFirst, Matrix.kronecker_one_mulVec_apply,
      mulVec, dotProduct]
    have hact : ∀ y : Fin (2 * n) → Bool, (meshedEquiv n y).2 = (fun _ => false) →
        ((qfsAB n * hadamardOnB n : unitaryGroup _ ℂ) : Matrix _ _ ℂ) x y =
          if (meshedEquiv n x).1 = (meshedEquiv n y).1 then
            (fourierState n (bitsEquivZMod n (meshedEquiv n y).1)).ofLp (meshedEquiv n x).2
          else 0 := by
      intro y hy
      have hyket : meshedProd n (ket (meshedEquiv n y).1) (ket (fun _ => false)) = ket y := by
        ext z
        rw [meshedProd_apply, ket_apply, ket_apply, ket_apply]
        have hiff : ((meshedEquiv n z).1 = (meshedEquiv n y).1 ∧
            (meshedEquiv n z).2 = fun _ => false) ↔ z = y := by
          rw [← hy, ← Prod.ext_iff, Equiv.apply_eq_iff_eq]
        by_cases h1 : (meshedEquiv n z).1 = (meshedEquiv n y).1 <;>
          by_cases h2 : (meshedEquiv n z).2 = fun _ => false <;> simp_all
      have h1 : unitaryEquiv (qfsAB n * hadamardOnB n) (ket y) =
          meshedProd n (ket (meshedEquiv n y).1)
            (fourierState n (bitsEquivZMod n (meshedEquiv n y).1)) := by
        rw [← hyket, unitaryEquiv_mul, hadamardOnB_ket_zero]
        have ha : ket (meshedEquiv n y).1 =
            ket ((bitsEquivZMod n).symm (bitsEquivZMod n (meshedEquiv n y).1)) := by simp
        rw [ha, qfsAB_eval_ket_fourier, zero_add]
      have h2 := congrArg (fun v : Qubits (2 * n) => v.ofLp x) h1
      rw [unitaryEquiv_apply, meshedProd_apply, ket_apply] at h2
      simpa [mulVec, dotProduct] using h2
    let y₀ : Fin (2 * n) → Bool := (meshedEquiv n).symm ((meshedEquiv n x).1, fun _ => false)
    rw [Finset.sum_eq_single y₀]
    · have hy0 : (meshedEquiv n y₀).2 = fun _ => false := by simp [y₀]
      rw [hact y₀ hy0]
      simp only [y₀, Equiv.apply_symm_apply, ↓reduceIte]
      rw [ampS_eq_ofLp, Equiv.symm_apply_apply, mul_comm]
    · intro y _ hy
      by_cases hyb : (meshedEquiv n y).2 = fun _ => false
      · rw [hact y hyb]
        have hne : (meshedEquiv n x).1 ≠ (meshedEquiv n y).1 := by
          intro h
          apply hy
          apply (meshedEquiv n).injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext h.symm hyb
        simp [hne]
      · rw [hψ.1.2 y e hyb, mul_zero]
    · simp

/-- **Section 2.4 (`sec:add`, L509-522)**: in the quantum Fourier basis, the modular adder `ADD`
acts as `|φ(j)⟩ |φ(ℓ + j)⟩ ↦ |φ(j)⟩ |φ(ℓ)⟩`. -/
theorem addPair_fourier_basis (n : ℕ) (j l : ZMod (2 ^ n)) :
    unitaryEquiv (addPair n) (prodState (fourierState n j) (fourierState n (l + j))) =
      prodState (fourierState n j) (fourierState n l) := by
  ext ⟨b, c⟩
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  let b' : Fin n → Bool := (bitsEquivZMod n).symm (bitsEquivZMod n b - bitsEquivZMod n c)
  rw [Finset.sum_eq_single (b', c)]
  · rw [addPair_apply]
    have hb : b = (bitsEquivZMod n).symm (bitsEquivZMod n b' + bitsEquivZMod n c) := by
      simp [b']
    rw [ite_eq_left ⟨hb, rfl⟩, one_mul, prodState_apply, prodState_apply, fourierState_apply,
      fourierState_apply, fourierState_apply, fourierState_apply]
    simp only [b', Equiv.apply_symm_apply]
    have h1 : (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) *
          ZMod.stdAddChar ((bitsEquivZMod n b - bitsEquivZMod n c) * j) *
          ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (bitsEquivZMod n c * (l + j))) =
        ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)) *
          (ZMod.stdAddChar ((bitsEquivZMod n b - bitsEquivZMod n c) * j) *
            ZMod.stdAddChar (bitsEquivZMod n c * (l + j))) := by ring
    have h2 : (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (bitsEquivZMod n b * j) *
          ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * ZMod.stdAddChar (bitsEquivZMod n c * l)) =
        ((((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ) : ℂ)) *
          (ZMod.stdAddChar (bitsEquivZMod n b * j) *
            ZMod.stdAddChar (bitsEquivZMod n c * l)) := by ring
    rw [h1, h2, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  · intro p _ hp
    rw [addPair_apply]
    have hne : ¬(b = (bitsEquivZMod n).symm (bitsEquivZMod n p.1 + bitsEquivZMod n p.2) ∧
        c = p.2) := by
      rintro ⟨h1, h2⟩
      apply hp
      apply Prod.ext
      · apply (bitsEquivZMod n).injective
        have h1' := congrArg (bitsEquivZMod n) h1
        simp only [Equiv.apply_symm_apply] at h1'
        simp only [b', Equiv.apply_symm_apply, h2, h1']
        ring
      · exact h2.symm
    rw [ite_eq_right hne, zero_mul]
  · simp

/-- **Section 3 (L555)**: `QFT† |j⟩ = |φ(-j)⟩`. -/
theorem qftOnQubits_star_ket (n : ℕ) (j : ZMod (2 ^ n)) :
    unitaryEquiv (star (qftOnQubits n)) (ket ((bitsEquivZMod n).symm j)) = fourierState n (-j) := by
  ext k
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single ((bitsEquivZMod n).symm j)]
  · rw [ket_apply, ite_eq_left rfl, mul_one, Unitary.coe_star, Matrix.star_apply, qftOnQubits_apply,
      fourierState_apply]
    simp only [Equiv.apply_symm_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← AddChar.map_neg_eq_conj]
    congr 2
    ring
  · intro b _ hb; simp [ket_apply, hb]
  · simp

/-- **Section 3 (`eq:backwardqft`, L562-568)**: replacing `QFS` by `QFS†` and `FPE` by `FPĒ`
implements `(QFT_uni)†` on `|j⟩_A |0⟩_B ↦ |φ^{rev}(-j)⟩_A |0⟩_B`. -/
theorem backward_qft_identity (n : ℕ) (a : Fin n → Bool) :
    unitaryEquiv (swapAB n * fpeBarAB n * star (qfsAB n) * hadamardOnB n)
        (meshedProd n (ket a) (ket (fun _ => false))) =
      meshedProd n (unitaryEquiv (bitRevUnitary n) (fourierState n (-bitsEquivZMod n a)))
        (ket (fun _ => false)) := by
  rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_mul, hadamardOnB_ket_zero]
  have hQFS : unitaryEquiv (star (qfsAB n)) (meshedProd n (ket a) (fourierState n 0)) =
      meshedProd n (ket a) (fourierState n (-bitsEquivZMod n a)) := by
    ext x
    rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x]
    · rw [Unitary.coe_star, Matrix.star_apply, qfsAB_apply, ite_eq_left rfl, meshedProd_apply,
        meshedProd_apply, ket_apply]
      by_cases h1 : (meshedEquiv n x).1 = a
      · simp only [h1, ↓reduceIte, one_mul, fourierState_apply, mul_zero,
          AddChar.map_zero_eq_one, mul_one, Complex.star_def]
        rw [← AddChar.map_neg_eq_conj, mul_comm]
        congr 2
        ring
      · simp [h1]
    · intro y _ hy
      rw [Unitary.coe_star, Matrix.star_apply, qfsAB_apply, ite_eq_right hy, star_zero, zero_mul]
    · simp
  rw [hQFS]
  have hFPEBar : unitaryEquiv (fpeBarAB n)
      (meshedProd n (ket a) (fourierState n (-bitsEquivZMod n a))) =
      meshedProd n (ket (fun _ => false)) (fourierState n (-bitsEquivZMod n a)) := by
    rw [fpeBarAB_eq_reindex, reindex_meshedProd]
    congr 1
    rw [unitaryEquiv_mul, unitaryEquiv_mul]
    have h1 : unitaryEquiv (onSecond (qftOnQubits n))
        (prodState (ket a) (fourierState n (-bitsEquivZMod n a))) = prodState (ket a) (ket a) := by
      ext ⟨u, k⟩
      rw [unitaryEquiv_apply, Cslib.Quantum.coe_onSecond, kronecker_mulVec_prodState,
        Matrix.one_mulVec, prodState_apply]
      have hfq : fourierState n (-bitsEquivZMod n a) =
          unitaryEquiv (star (qftOnQubits n)) (ket a) := by
        have h := qftOnQubits_star_ket n (bitsEquivZMod n a)
        rw [Equiv.symm_apply_apply] at h
        exact h.symm
      rw [hfq, unitaryEquiv_apply, Matrix.mulVec_mulVec]
      have hst : (qftOnQubits n).val * (star (qftOnQubits n)).val = 1 := by
        rw [Unitary.coe_star]
        exact Matrix.mem_unitaryGroup_iff.mp (qftOnQubits n).2
      dsimp only
      rw [hst, Matrix.one_mulVec]
    have h2 : unitaryEquiv (xorBtoA n) (prodState (ket a) (ket a)) =
        prodState (ket (fun _ => false)) (ket a) := by
      ext ⟨u, k⟩
      rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (a, a)]
      · simp only [xorBtoA_apply, prodState_apply, ket_apply, ↓reduceIte, mul_one]
        have hxor : (fun i => a i ^^ a i) = fun _ => false := funext fun i => by simp
        rw [hxor]
        by_cases h1 : u = fun _ => false <;> by_cases h2 : k = a <;> simp [h1, h2]
      · intro p _ hp
        rw [prodState_apply, ket_apply, ket_apply]
        have : ¬(p.1 = a ∧ p.2 = a) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
        by_cases h1 : p.1 = a <;> by_cases h2 : p.2 = a <;> simp_all
      · simp
    have h3 : unitaryEquiv (onSecond (star (qftOnQubits n)))
        (prodState (ket (fun _ : Fin n => false)) (ket a)) =
        prodState (ket (fun _ : Fin n => false)) (fourierState n (-bitsEquivZMod n a)) := by
      ext ⟨u, k⟩
      rw [unitaryEquiv_apply, Cslib.Quantum.coe_onSecond, kronecker_mulVec_prodState,
        Matrix.one_mulVec, prodState_apply]
      have hfq : (star (qftOnQubits n)).val *ᵥ (ket a).ofLp =
          (fourierState n (-bitsEquivZMod n a)).ofLp := by
        have h := qftOnQubits_star_ket n (bitsEquivZMod n a)
        rw [Equiv.symm_apply_apply] at h
        exact congrArg WithLp.ofLp h
      dsimp only
      rw [hfq]
    rw [h1, h2, h3]
  rw [hFPEBar]
  ext x
  rw [unitaryEquiv_apply, mulVec, dotProduct, meshedProd_apply]
  let y₀ : Fin (2 * n) → Bool :=
    (meshedEquiv n).symm (bitRev n (meshedEquiv n x).2, bitRev n (meshedEquiv n x).1)
  rw [Finset.sum_eq_single y₀]
  · have hy1 : (meshedEquiv n y₀).1 = bitRev n (meshedEquiv n x).2 := by simp [y₀]
    have hy2 : (meshedEquiv n y₀).2 = bitRev n (meshedEquiv n x).1 := by simp [y₀]
    rw [swapAB_apply, hy1, hy2, bitRev_involutive, bitRev_involutive, ite_eq_left ⟨rfl, rfl⟩,
      one_mul, meshedProd_apply, hy1, hy2, ket_apply, ket_apply]
    have hbr : (bitRev n (meshedEquiv n x).2 = fun _ => false) ↔
        (meshedEquiv n x).2 = fun _ => false := by
      constructor
      · intro h
        have := congrArg (bitRev n) h
        rwa [bitRev_involutive, bitRev_false] at this
      · intro h; rw [h, bitRev_false]
    rw [if_congr hbr rfl rfl]
    have hrev : (unitaryEquiv (bitRevUnitary n) (fourierState n (-bitsEquivZMod n a))).ofLp
        (meshedEquiv n x).1 =
        (fourierState n (-bitsEquivZMod n a)).ofLp (bitRev n (meshedEquiv n x).1) := by
      rw [unitaryEquiv_apply, mulVec, dotProduct,
        Finset.sum_eq_single (bitRev n (meshedEquiv n x).1)]
      · rw [bitRevUnitary_apply, bitRev_involutive, ite_eq_left rfl, one_mul]
      · intro k _ hk
        rw [bitRevUnitary_apply]
        have hne : (meshedEquiv n x).1 ≠ bitRev n k := fun h => hk (by
          have := congrArg (bitRev n) h
          rw [bitRev_involutive] at this
          exact this.symm)
        rw [ite_eq_right hne, zero_mul]
      · simp
    rw [hrev]
    split_ifs <;> simp
  · intro y _ hy
    rw [swapAB_apply]
    have hne : ¬((meshedEquiv n x).1 = bitRev n (meshedEquiv n y).2 ∧
        (meshedEquiv n x).2 = bitRev n (meshedEquiv n y).1) := by
      rintro ⟨h1, h2⟩
      apply hy
      apply (meshedEquiv n).injective
      apply Prod.ext
      · have := congrArg (bitRev n) h2
        rw [bitRev_involutive] at this
        simp [y₀, this]
      · have := congrArg (bitRev n) h1
        rw [bitRev_involutive] at this
        simp [y₀, this]
    rw [ite_eq_right hne, zero_mul]
  · simp

end ExactIdentities

end Papers.arxiv_2504_20832
