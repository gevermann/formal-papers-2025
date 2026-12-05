module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oumarou Oumarou, Pauline J. Ollitrault,
   Cristian L. Cortes, Maximilian Scheurer, Robert M. Parrish, Christian Gogolin, "Molecular
   Properties from Quantum Krylov Subspace Diagonalization", arXiv:2501.05286,
   https://arxiv.org/abs/2501.05286, DOI: https://doi.org/10.1021/acs.jctc.5c00194. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2501_05286.Defs
public import Papers.arxiv_2501_05286.KrylovSubspace
public import Papers.arxiv_2501_05286.QSPCompletion
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QSP State Preparation, Coherent RDM Evaluation, Variance Scaling, and End-to-End Witness

Formalization of Sections 4 and 5 and Appendix B (`main.tex:508-601`, `main.tex:707-711`,
`main.tex:826-845`) of *Molecular Properties from Quantum Krylov Subspace Diagonalization*
(`arXiv:2501.05286`), together with an unconditional non-degenerate 2-qubit Pauli LCU end-to-end
witness exercising the full QKSD + QSP + coherent RDM pipeline.

## Main results

* `polyInfNorm_nonneg`, `polyInfNorm_achieved`, `polyInfNorm_pos_of_ne_zero`, and
  `abs_eval_normalizedPoly_le_one`: compactness attainment and `|f(x)| ≤ 1` bound for the
  `η`-normalized Chebyshev Krylov polynomial (Eq. `eq:normalized_f`, `main.tex:523-530`).
* `chebyshevCombo_polyKrylovState_eq` and `normalizedPoly_chebyshevCombo_scale`: exact recovery
  of the Chebyshev Krylov eigenstate `|Ψ₀⟩ = η f(H) |ψ₀⟩` (`main.tex:518`, `main.tex:552`).
* `qsp_state_prep_decomp`, `post_selection_success_prob`, and `qsp_state_recovery_and_energy`:
  Eq. `eq:u_phi` orthogonal decomposition, post-selection probability `P_suc = ‖f(H)|ψ₀⟩‖²` via
  `Cslib.Quantum.measureProb`, state recovery, energy expression, and repaired Pauli-sum RDM
  expectation formula (`main.tex:535-566`).
* `counterexample_grad_gs_lambda_factor`: Formalization Note 4 witness showing that Eq.
  `eq:grad_gs` (`main.tex:555-560`) carries a spurious `λ_LCU` prefactor when `λ_LCU ≠ 1`.
* `ancillaReflection_comm_one_kronecker`, `coherentObs_commute`, and
  `coherentObs2_op_isHermitian`: commutativity and joint measurability of `I ⊗ P_ν` and
  `R₀ (I ⊗ P_ν)` (`main.tex:600`).
* `coherentObs1_eq_decomp`, `ancillaReflection_mul_sys_apply`, `coherentObs2_eq_decomp`,
  `coherent_rdm_pauli_sum`, and `coherent_rdm_linear_combo`: full Appendix B derivation of
  Eq. `eq:alt_approach`, `2 ⟨Ψ₀ | P_ν | Ψ₀⟩ = η² (o₁ + o₂)` (`main.tex:588-599`,
  `main.tex:826-845`).
* `rdm_variance_quartic_scaling`: quartic scaling `Var[η² X] = η⁴ Var[X]` (`main.tex:707-711`).
* `witness_two_qubit_qksd_qsp_coherent_rdm`: unconditional non-degenerate 2-qubit Pauli LCU
  end-to-end witness verifying LCU block-encoding, positive-definite Chebyshev Krylov overlap,
  nontrivial `η = 3 > 1` normalization, QSP unitary block-encoding, `0 < P_suc < 1`, and
  coherent RDM recovery.
-/

public section

namespace Papers.arxiv_2501_05286

open Matrix Polynomial MeasureTheory
open scoped ComplexOrder Kronecker

/-! ### Chebyshev Polynomial Normalization (`main.tex:518-530`, Eq. `eq:normalized_f`) -/

section PolyNormalization

private lemma bddAbove_abs_eval_Icc (p : Polynomial ℝ) :
    BddAbove ((fun x ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) := by
  have hcomp : IsCompact ((fun x ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.image (continuous_abs.comp p.continuous)
  exact hcomp.bddAbove

/-- Every value `|p(x)|` for `x ∈ [-1, 1]` is bounded above by `polyInfNorm p`
(`main.tex:523`). -/
theorem abs_eval_le_polyInfNorm (p : Polynomial ℝ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |p.eval x| ≤ polyInfNorm p := by
  rw [polyInfNorm_eq_sSup]
  exact le_csSup (bddAbove_abs_eval_Icc p) ⟨x, hx, rfl⟩

/-- The polynomial infinity norm on `[-1, 1]` is nonnegative. -/
theorem polyInfNorm_nonneg (p : Polynomial ℝ) : 0 ≤ polyInfNorm p :=
  le_trans (abs_nonneg (p.eval 0)) (abs_eval_le_polyInfNorm p ⟨by norm_num, by norm_num⟩)

/-- The supremum `polyInfNorm p` is attained at some point `x ∈ [-1, 1]` (`main.tex:523`). -/
theorem polyInfNorm_achieved (p : Polynomial ℝ) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| = polyInfNorm p := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hcont : ContinuousOn (fun x : ℝ ↦ |p.eval x|) (Set.Icc (-1 : ℝ) 1) :=
    (continuous_abs.comp p.continuous).continuousOn
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  refine ⟨x₀, hx₀, le_antisymm (abs_eval_le_polyInfNorm p hx₀) ?_⟩
  rw [polyInfNorm_eq_sSup]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmax hy

/-- Any nonzero real polynomial has strictly positive infinity norm on `[-1, 1]`. -/
theorem polyInfNorm_pos_of_ne_zero {p : Polynomial ℝ} (hp : p ≠ 0) :
    0 < polyInfNorm p := by
  rcases lt_or_eq_of_le (polyInfNorm_nonneg p) with hpos | hzero
  · exact hpos
  · exfalso
    apply hp
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ { x : ℝ | p.IsRoot x } := by
      intro x hx
      have hle : |p.eval x| ≤ 0 := hzero ▸ abs_eval_le_polyInfNorm p hx
      exact abs_nonpos_iff.mp hle
    exact (Set.Icc_infinite (by norm_num)).mono hsub

/-- Normalized polynomial bound (`main.tex:528-530`, Eq. `eq:normalized_f`):
`|(normalizedPoly p).eval x| ≤ 1` for every `x ∈ [-1, 1]`. -/
theorem abs_eval_normalizedPoly_le_one (p : Polynomial ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(normalizedPoly p).eval x| ≤ 1 := by
  rw [normalizedPoly_eq, Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_inv,
    abs_of_nonneg (polyInfNorm_nonneg p)]
  by_cases hη : polyInfNorm p = 0
  · simp [hη]
  · have hpos : 0 < polyInfNorm p := lt_of_le_of_ne (polyInfNorm_nonneg p) (Ne.symm hη)
    calc
      (polyInfNorm p)⁻¹ * |p.eval x|
        ≤ (polyInfNorm p)⁻¹ * polyInfNorm p :=
          mul_le_mul_of_nonneg_left (abs_eval_le_polyInfNorm p hx) (inv_nonneg.mpr (le_of_lt hpos))
      _ = 1 := inv_mul_cancel₀ hη

private lemma chebyshev_T_map_ofReal (k : ℕ) :
    (Polynomial.Chebyshev.T ℝ (k : ℤ)).map (algebraMap ℝ ℂ) =
      Polynomial.Chebyshev.T ℂ (k : ℤ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [Polynomial.Chebyshev.T_zero]
    | 1 => simp [Polynomial.Chebyshev.T_one]
    | k + 2 =>
      have hk2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
      have hk1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hk2, Polynomial.Chebyshev.T_add_two, Polynomial.Chebyshev.T_add_two,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat,
        Polynomial.map_X, ← hk1, ih (k + 1) (by omega), ih k (by omega)]

/-- Evaluating `chebyshevCombo D c` at `H` acting on `|ψ₀⟩` yields the Chebyshev Krylov linear
combination `∑_{i=0}^{D-1} c_i T_i(H) |ψ₀⟩` (`main.tex:518`). -/
theorem chebyshevCombo_polyKrylovState_eq {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (c : Fin D → ℝ) :
    polyKrylovState H ψ₀ ((chebyshevCombo D c).map (algebraMap ℝ ℂ)) =
      krylovCombination (fun i : Fin D ↦ chebyshevKrylovState H ψ₀ i.1) (fun i ↦ (c i : ℂ)) := by
  rw [polyKrylovState_eq_aeval_apply, chebyshevCombo_eq_sum, krylovCombination_eq_sum,
    Polynomial.map_sum, map_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, chebyshev_T_map_ofReal, map_mul,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    map_smul, smul_apply, chebyshevKrylovState_eq, polyKrylovState_eq_aeval_apply]
  rfl

/-- Rescaling the normalized polynomial state `f(H) |ψ₀⟩` by `η = polyInfNorm p` recovers the
Chebyshev Krylov state `|Ψ₀⟩` (`main.tex:528`, `main.tex:552`). -/
theorem normalizedPoly_chebyshevCombo_scale {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (ψ₀ : EuclideanSpace ℂ n) (D : ℕ) (c : Fin D → ℝ)
    (hη : polyInfNorm (chebyshevCombo D c) ≠ 0) :
    ((polyInfNorm (chebyshevCombo D c) : ℝ) : ℂ) •
        polyKrylovState H ψ₀ ((normalizedPoly (chebyshevCombo D c)).map (algebraMap ℝ ℂ)) =
      krylovCombination (fun i : Fin D ↦ chebyshevKrylovState H ψ₀ i.1) (fun i ↦ (c i : ℂ)) := by
  rw [normalizedPoly_eq, Polynomial.map_mul, Polynomial.map_C, polyKrylovState_eq_aeval_apply,
    map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    map_smul, smul_apply, smul_smul]
  have hmul : ((polyInfNorm (chebyshevCombo D c) : ℝ) : ℂ) *
      (algebraMap ℝ ℂ) (polyInfNorm (chebyshevCombo D c))⁻¹ = 1 := by
    rw [Complex.coe_algebraMap, ← Complex.ofReal_mul, mul_inv_cancel₀ hη, Complex.ofReal_one]
  rw [hmul, one_smul, ← polyKrylovState_eq_aeval_apply, chebyshevCombo_polyKrylovState_eq]

end PolyNormalization

/-! ### QSP State Preparation, Post-Selection, and Energy/RDM Formulas (`main.tex:532-567`) -/

section QspStatePrep

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
private lemma inner_prodState_ket_eq (a₀ : ι) (χ : EuclideanSpace ℂ n)
    (Φ : EuclideanSpace ℂ (ι × n)) :
    inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) χ) Φ =
      inner ℂ χ (Cslib.Quantum.condState a₀ Φ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fintype.sum_prod_type, Cslib.Quantum.prodState_apply,
    Cslib.Quantum.ket_apply, Cslib.Quantum.condState_apply, Pi.star_apply, star_mul']
  rw [Finset.sum_eq_single a₀]
  · simp
  · intro b _ hba
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp [hba]
  · simp

/-- **QSP State-Preparation Decomposition** (Eq. `eq:u_phi`, `main.tex:535-537`): for any unitary
`U` on `ι × n` block-encoding `|φ⟩ = f(H) |ψ₀⟩` on ancilla `a₀`, writing
`|Φ⟩ = U (|a₀⟩ ⊗ |ψ₀⟩)` and `|Φ_⊥⟩ = |Φ⟩ - |a₀⟩ ⊗ |φ⟩`:
1. `|Φ⟩ = |a₀⟩ ⊗ |φ⟩ + |Φ_⊥⟩`;
2. `(⟨a₀|_a ⊗ I) |Φ_⊥⟩ = 0` (`condState a₀ Φ_⊥ = 0`);
3. `|Φ_⊥⟩` is orthogonal to every state `|a₀⟩ ⊗ |χ⟩`;
4. If `‖ψ₀‖ = 1`, then `‖Φ_⊥‖² = 1 - ‖φ‖²`, and `∃ β ≥ 0, β² = 1 - ‖φ‖² ∧ ‖Φ_⊥‖ = β`. -/
theorem qsp_state_prep_decomp {U : Matrix (ι × n) (ι × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × n) ℂ) (a₀ : ι) (ψ₀ φ : EuclideanSpace ℂ n)
    (hblock : Cslib.Quantum.condState a₀
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)) = φ) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    let Φ_perp := Φ - Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ
    Φ = Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ + Φ_perp ∧
    Cslib.Quantum.condState a₀ Φ_perp = 0 ∧
    (∀ χ : EuclideanSpace ℂ n,
      inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) χ) Φ_perp = 0) ∧
    (‖ψ₀‖ = 1 → ‖Φ_perp‖ ^ 2 = 1 - ‖φ‖ ^ 2) := by
  intro Φ Φ_perp
  have hdecomp : Φ = Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ + Φ_perp := by
    simp [Φ_perp]
  have hcond : Cslib.Quantum.condState a₀ Φ_perp = 0 := by
    simp only [Φ_perp, Φ, map_sub, hblock, Cslib.Quantum.condState_prodState,
      Cslib.Quantum.ket_apply, ite_true, one_smul, sub_self]
  have horth : ∀ χ : EuclideanSpace ℂ n,
      inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) χ) Φ_perp = 0 := by
    intro χ
    rw [inner_prodState_ket_eq, hcond, inner_zero_right]
  refine ⟨hdecomp, hcond, horth, fun hψ₀ ↦ ?_⟩
  have hΦ_norm : ‖Φ‖ = 1 := by
    dsimp only [Φ]
    rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU,
      Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, hψ₀, mul_one]
  have hprod_norm : ‖Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ‖ = ‖φ‖ := by
    rw [Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, one_mul]
  have hpyth : ‖Φ‖ ^ 2 = ‖Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ‖ ^ 2 + ‖Φ_perp‖ ^ 2 := by
    have h1 : ((‖Φ‖ ^ 2 : ℝ) : ℂ) = inner ℂ Φ Φ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    conv_rhs at h1 => rw [hdecomp]
    simp only [inner_add_left, inner_add_right, horth φ] at h1
    have hsym : inner ℂ Φ_perp (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ) = 0 := by
      rw [← inner_conj_symm, horth φ, map_zero]
    rw [hsym, zero_add, add_zero, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    exact hre
  rw [hΦ_norm, one_pow, hprod_norm] at hpyth
  linarith

/-- **Post-Selection Success Probability and Post-Measurement State** (`main.tex:566`):
measuring the ancilla register of `|Φ⟩ = U (|a₀⟩ ⊗ |ψ₀⟩)` yields outcome `a₀` with probability
`P_suc = ‖f(H) |ψ₀⟩‖²` (expressed via `Cslib.Quantum.measureProb` and `Cslib.Quantum.measure`),
which equals `‖|Ψ₀⟩‖² / η²` (`= 1 / η²` for normalized `|Ψ₀⟩`), and projects the system register
to `postMeasure a₀ Φ = |Ψ₀⟩ / ‖|Ψ₀⟩‖` (`= |Ψ₀⟩` when normalized and `η > 0`). -/
theorem post_selection_success_prob {U : Matrix (ι × n) (ι × n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × n) ℂ) (a₀ : ι) (ψ₀ φ Ψ₀ : EuclideanSpace ℂ n)
    (η : ℝ) (hblock : Cslib.Quantum.condState a₀
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)) = φ)
    (hscale : Ψ₀ = (η : ℂ) • φ) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    Cslib.Quantum.measureProb Φ (Finset.univ.filter fun p : ι × n ↦ p.1 = a₀) = ‖φ‖ ^ 2 ∧
    (η ≠ 0 → ‖φ‖ ^ 2 = ‖Ψ₀‖ ^ 2 / η ^ 2) ∧
    (∀ hψ₀ : ‖ψ₀‖ = 1,
      have hΦ : ‖Φ‖ = 1 := by
        dsimp only [Φ]
        rw [(Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU,
          Cslib.Quantum.norm_prodState, Cslib.Quantum.norm_ket, hψ₀, mul_one]
      (Cslib.Quantum.measure Φ hΦ).map Prod.fst a₀ = ENNReal.ofReal (‖φ‖ ^ 2)) ∧
    (0 < η → ‖Ψ₀‖ = 1 → Cslib.Quantum.postMeasure a₀ Φ = Ψ₀) := by
  intro Φ
  have hprob : Cslib.Quantum.measureProb Φ (Finset.univ.filter fun p : ι × n ↦ p.1 = a₀) =
      ‖φ‖ ^ 2 := by
    rw [← Cslib.Quantum.norm_condState_sq, hblock]
  refine ⟨hprob, ?_, ?_, ?_⟩
  · intro hη
    have hnorm : ‖Ψ₀‖ = |η| * ‖φ‖ := by
      rw [hscale, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, mul_pow, sq_abs, mul_div_cancel_left₀ _ (pow_ne_zero 2 hη)]
  · intro hψ₀
    dsimp only
    rw [Cslib.Quantum.measure_map_fst_apply, hblock]
  · intro hηpos hΨnorm
    rw [Cslib.Quantum.postMeasure_def, hblock]
    have hφnorm : ‖φ‖ = η⁻¹ := by
      have h1 : ‖Ψ₀‖ = η * ‖φ‖ := by
        rw [hscale, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hηpos]
      rw [hΨnorm] at h1
      have hne : η ≠ 0 := ne_of_gt hηpos
      field_simp [hne] at h1 ⊢
      linarith
    rw [hφnorm, inv_inv, hscale]

/-- Ancilla rank-1 projector `|a₀⟩⟨a₀| ⊗ O` matrix element equals `⟨φ | O | φ⟩`, so for
`|Ψ₀⟩ = η |φ⟩` we have `⟨Ψ₀ | O | Ψ₀⟩ = η² ⟨Φ | (|a₀⟩⟨a₀| ⊗ O) | Φ⟩` (`main.tex:552-560`). -/
theorem qsp_state_recovery_and_energy (U : Matrix (ι × n) (ι × n) ℂ) (a₀ : ι)
    (ψ₀ φ Ψ₀ : EuclideanSpace ℂ n) (η : ℝ)
    (hblock : Cslib.Quantum.condState a₀
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)) = φ)
    (hscale : Ψ₀ = (η : ℂ) • φ) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    let proj0 : Matrix ι ι ℂ :=
      Matrix.vecMulVec (Cslib.Quantum.ket a₀).ofLp (star (Cslib.Quantum.ket a₀).ofLp)
    (∀ O : Matrix n n ℂ,
      inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) O Ψ₀) =
        ((η ^ 2 : ℝ) : ℂ) *
          inner ℂ Φ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (proj0 ⊗ₖ O) Φ)) ∧
    (∀ (lamLcu : ℝ) (H : Matrix n n ℂ),
      inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) ((lamLcu : ℂ) • H) Ψ₀) =
        (lamLcu : ℂ) * ((η ^ 2 : ℝ) : ℂ) *
          inner ℂ Φ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (proj0 ⊗ₖ H) Φ)) := by
  intro Φ proj0
  have hproj_act : ∀ O : Matrix n n ℂ,
      Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (proj0 ⊗ₖ O) Φ =
        Cslib.Quantum.prodState (Cslib.Quantum.ket a₀)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) O φ) := by
    intro O
    ext ⟨a, r⟩
    conv_lhs => rw [Matrix.ofLp_toEuclideanCLM]
    conv_rhs =>
      rw [Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      proj0, Matrix.vecMulVec_apply, Cslib.Quantum.ket_apply, Pi.star_apply]
    rw [Finset.sum_eq_single a₀]
    · by_cases ha : a = a₀
      · subst ha
        simp only [ite_true, star_one, one_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hc : Φ.ofLp (a, c) = φ.ofLp c := by
          have := congrArg (fun x : EuclideanSpace ℂ n ↦ x.ofLp c) hblock
          simpa [Φ, Cslib.Quantum.condState_apply] using this
        rw [hc]
      · simp [ha]
    · intro b _ hba
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [hba]
    · simp
  have hbase : ∀ O : Matrix n n ℂ,
      inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) O Ψ₀) =
        ((η ^ 2 : ℝ) : ℂ) *
          inner ℂ Φ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (proj0 ⊗ₖ O) Φ) := by
    intro O
    rw [hproj_act O, ← inner_conj_symm Φ, inner_prodState_ket_eq, hblock, inner_conj_symm,
      hscale, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast
    ring
  refine ⟨hbase, ?_⟩
  intro lamLcu H
  rw [map_smul, smul_apply, inner_smul_right, hbase H]
  ring

/-- Repaired Jordan–Wigner Pauli-sum expectation formula (`main.tex:558-560`, without the
spurious `λ_LCU` factor):
`⟨Ψ₀ | (∑_ν ω_ν P_ν) | Ψ₀⟩ = η² ∑_ν ω_ν ⟨Φ | (|a₀⟩⟨a₀| ⊗ P_ν) | Φ⟩`. -/
theorem qsp_pauli_sum_recovery {κ : Type*} [Fintype κ]
    (U : Matrix (ι × n) (ι × n) ℂ) (a₀ : ι) (ψ₀ φ Ψ₀ : EuclideanSpace ℂ n) (η : ℝ)
    (hblock : Cslib.Quantum.condState a₀
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)) = φ)
    (hscale : Ψ₀ = (η : ℂ) • φ) (ω : κ → ℝ) (P : κ → Matrix n n ℂ) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    let proj0 : Matrix ι ι ℂ :=
      Matrix.vecMulVec (Cslib.Quantum.ket a₀).ofLp (star (Cslib.Quantum.ket a₀).ofLp)
    inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (∑ ν, (ω ν : ℂ) • P ν) Ψ₀) =
      ((η ^ 2 : ℝ) : ℂ) *
        ∑ ν, (ω ν : ℂ) *
          inner ℂ Φ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (proj0 ⊗ₖ P ν) Φ) := by
  intro Φ proj0
  have hbase := (qsp_state_recovery_and_energy U a₀ ψ₀ φ Ψ₀ η hblock hscale).1
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, smul_apply, inner_smul_right, hbase (P ν)]
  ring

/-- **Formalization Note 4 Witness** (Eq. `eq:grad_gs`, `main.tex:555-560`): for the 1-qubit
Hamiltonian `H_mol(k) = k • σ_Z` at `k = 2` (`λ_LCU = 2`, normalized `H = σ_Z`), reference state
`|ψ₀⟩ = |0⟩` (already an exact eigenstate with `η = 1`, `U = I`, `|Ψ₀⟩ = |0⟩`), the derivative
`∂E₀/∂k = ⟨Ψ₀ | σ_Z | Ψ₀⟩ = 1 = η² ⟨Φ | (|0⟩⟨0| ⊗ σ_Z) | Φ⟩`, whereas including the extra
`λ_LCU = 2` factor as written in Eq. `eq:grad_gs` produces `2 ≠ 1`. -/
theorem counterexample_grad_gs_lambda_factor :
    let ψ₀ : EuclideanSpace ℂ (Fin 2) := Cslib.Quantum.ket (0 : Fin 2)
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1
    let Φ := Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) ψ₀)
    let proj0 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.vecMulVec (Cslib.Quantum.ket (0 : Fin 2)).ofLp
        (star (Cslib.Quantum.ket (0 : Fin 2)).ofLp)
    let lamLcu : ℝ := 2
    let η : ℝ := 1
    HasDerivAt (fun k : ℝ ↦ (inner ℂ ψ₀
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((k : ℂ) • pauliZ2) ψ₀)).re) 1 lamLcu ∧
    inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ2 ψ₀) = 1 ∧
    ((η ^ 2 : ℝ) : ℂ) *
        inner ℂ Φ (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (proj0 ⊗ₖ pauliZ2) Φ) = 1 ∧
    (lamLcu : ℂ) * ((η ^ 2 : ℝ) : ℂ) *
        inner ℂ Φ (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (proj0 ⊗ₖ pauliZ2) Φ) = 2 ∧
    (1 : ℂ) ≠ 2 := by
  intro ψ₀ U Φ proj0 lamLcu η
  have hZ : inner ℂ ψ₀ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ2 ψ₀) = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp [ψ₀, dotProduct, Matrix.mulVec, Cslib.Quantum.ket_apply, pauliZ2_apply]
  have hblock : Cslib.Quantum.condState (0 : Fin 2) Φ = ψ₀ := by
    simp [Φ, U, Cslib.Quantum.condState_prodState]
  have hrec := (qsp_state_recovery_and_energy U (0 : Fin 2) ψ₀ ψ₀ ψ₀ η hblock
    (by simp [η])).1 pauliZ2
  have hproj1 : ((η ^ 2 : ℝ) : ℂ) *
      inner ℂ Φ (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (proj0 ⊗ₖ pauliZ2) Φ) = 1 := by
    rw [← hrec, hZ]
  have hfun : (fun k : ℝ ↦ (inner ℂ ψ₀
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) ((k : ℂ) • pauliZ2) ψ₀)).re) = id := by
    ext k
    rw [map_smul, smul_apply, inner_smul_right, hZ]
    simp
  refine ⟨?_, hZ, hproj1, ?_, by norm_num⟩
  · rw [hfun]; exact hasDerivAt_id lamLcu
  · rw [mul_assoc, hproj1]; norm_num [lamLcu]

end QspStatePrep

/-! ### Coherent RDM Measurement Scheme & Appendix B (`main.tex:583-600`, `main.tex:826-845`) -/

section CoherentScheme

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- **Commutativity of Ancilla Reflection and System Observable** (`main.tex:600`):
`R_v = (2 |v⟩⟨v| - I_a) ⊗ I_s` commutes with `I_a ⊗ P` for any ancilla state `v` and system
operator `P`. -/
theorem ancillaReflection_comm_one_kronecker (v : EuclideanSpace ℂ ι) (P : Matrix n n ℂ) :
    ancillaReflection v * ((1 : Matrix ι ι ℂ) ⊗ₖ P) =
      ((1 : Matrix ι ι ℂ) ⊗ₖ P) * ancillaReflection v := by
  rw [ancillaReflection_eq, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- The two coherent observables `I_a ⊗ P` and `R_v (I_a ⊗ P)` commute and can therefore be
jointly measured (`main.tex:600`). -/
theorem coherentObs_commute (v : EuclideanSpace ℂ ι) (P : Matrix n n ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ P) * (ancillaReflection v * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) =
      (ancillaReflection v * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) * ((1 : Matrix ι ι ℂ) ⊗ₖ P) := by
  calc
    ((1 : Matrix ι ι ℂ) ⊗ₖ P) * (ancillaReflection v * ((1 : Matrix ι ι ℂ) ⊗ₖ P))
      = (((1 : Matrix ι ι ℂ) ⊗ₖ P) * ancillaReflection v) * ((1 : Matrix ι ι ℂ) ⊗ₖ P) := by
        rw [Matrix.mul_assoc]
    _ = (ancillaReflection v * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) * ((1 : Matrix ι ι ℂ) ⊗ₖ P) := by
        rw [ancillaReflection_comm_one_kronecker]

/-- Whenever `P` is Hermitian, both `I_a ⊗ P` and `R_v (I_a ⊗ P)` are Hermitian observables
(`main.tex:588-600`). -/
theorem coherentObs2_op_isHermitian (v : EuclideanSpace ℂ ι) {P : Matrix n n ℂ}
    (hP : P.IsHermitian) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ P).IsHermitian ∧
    (ancillaReflection v * ((1 : Matrix ι ι ℂ) ⊗ₖ P)).IsHermitian := by
  have h1P : ((1 : Matrix ι ι ℂ) ⊗ₖ P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hP.eq]
  refine ⟨h1P, ?_⟩
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, h1P.eq, (ancillaReflection_isHermitian v).eq,
    ancillaReflection_comm_one_kronecker]

private lemma one_kronecker_apply_prodState (v : EuclideanSpace ℂ ι) (P : Matrix n n ℂ)
    (φ : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P)
        (Cslib.Quantum.prodState v φ) =
      Cslib.Quantum.prodState v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P φ) := by
  ext ⟨a, r⟩
  rw [Matrix.ofLp_toEuclideanCLM, Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec,
    Cslib.Quantum.prodState_apply, Matrix.ofLp_toEuclideanCLM]

private lemma condState_one_kronecker (a₀ : ι) (P : Matrix n n ℂ)
    (w : EuclideanSpace ℂ (ι × n)) :
    Cslib.Quantum.condState a₀
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P) w) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P (Cslib.Quantum.condState a₀ w) := by
  ext r
  rw [Cslib.Quantum.condState_apply, Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
    Matrix.one_kronecker_mulVec_apply]
  congr 1
  ext k
  rw [Cslib.Quantum.condState_apply]

private lemma ancilla_perp_orthogonality (a₀ : ι) (Φ : EuclideanSpace ℂ (ι × n)) :
    let φ := Cslib.Quantum.condState a₀ Φ
    let Φ_perp := Φ - Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ
    Φ = Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ + Φ_perp ∧
    Cslib.Quantum.condState a₀ Φ_perp = 0 ∧
    (∀ (P : Matrix n n ℂ) (χ : EuclideanSpace ℂ n),
      inner ℂ (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) χ)
        (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P) Φ_perp) = 0) ∧
    (∀ χ : EuclideanSpace ℂ n,
      inner ℂ Φ_perp (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) χ) = 0) := by
  intro φ Φ_perp
  have hdecomp : Φ = Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ + Φ_perp := by
    simp [Φ_perp]
  have hcond : Cslib.Quantum.condState a₀ Φ_perp = 0 := by
    simp [Φ_perp, φ, Cslib.Quantum.condState_prodState]
  refine ⟨hdecomp, hcond, ?_, ?_⟩
  · intro P χ
    rw [inner_prodState_ket_eq, condState_one_kronecker, hcond, map_zero, inner_zero_right]
  · intro χ
    rw [← inner_conj_symm, inner_prodState_ket_eq, hcond, inner_zero_right, map_zero]

/-- **Appendix B Eq. `pr_eq:1`** (`main.tex:831`):
`o₁ = ⟨φ | P | φ⟩ + ⟨Φ_⊥ | (I_a ⊗ P) | Φ_⊥⟩` where `φ = (⟨a₀|_a ⊗ I) U |a₀⟩|ψ₀⟩` and
`Φ_⊥ = U |a₀⟩|ψ₀⟩ - |a₀⟩ ⊗ φ`. -/
theorem coherentObs1_eq_decomp (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ)
    (a₀ : ι) (ψ₀ : EuclideanSpace ℂ n) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    let φ := Cslib.Quantum.condState a₀ Φ
    let Φ_perp := Φ - Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ
    coherentObs1 U P a₀ ψ₀ =
      inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P φ) +
        inner ℂ Φ_perp (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ)
          ((1 : Matrix ι ι ℂ) ⊗ₖ P) Φ_perp) := by
  intro Φ φ Φ_perp
  obtain ⟨hdecomp, _, horthP, horthL⟩ := ancilla_perp_orthogonality a₀ Φ
  rw [coherentObs1_eq]
  change inner ℂ Φ (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P) Φ) = _
  conv_lhs => rw [hdecomp]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, horthP P φ,
    one_kronecker_apply_prodState, horthL, add_zero, zero_add, Cslib.Quantum.inner_prodState]
  have hkk : inner ℂ (Cslib.Quantum.ket a₀) (Cslib.Quantum.ket a₀) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]; simp
  rw [hkk, one_mul]

/-- **Appendix B Reflection Action** (`main.tex:835-836`):
`R_{a₀} (I_a ⊗ P) Φ = |a₀⟩ ⊗ (P φ) - (I_a ⊗ P) Φ_⊥`. -/
theorem ancillaReflection_mul_sys_apply (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ)
    (a₀ : ι) (ψ₀ : EuclideanSpace ℂ n) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    let φ := Cslib.Quantum.condState a₀ Φ
    let Φ_perp := Φ - Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ
    Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ)
        (ancillaReflection (Cslib.Quantum.ket a₀) * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) Φ =
      Cslib.Quantum.prodState (Cslib.Quantum.ket a₀)
          (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P φ) -
        Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P) Φ_perp := by
  intro Φ φ Φ_perp
  obtain ⟨hdecomp, _, horthP, _⟩ := ancilla_perp_orthogonality a₀ Φ
  rw [map_mul]
  change Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) (ancillaReflection (Cslib.Quantum.ket a₀))
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) ((1 : Matrix ι ι ℂ) ⊗ₖ P) Φ) = _
  rw [hdecomp, map_add, map_add, one_kronecker_apply_prodState,
    ancillaReflection_apply_prodState_self (Cslib.Quantum.norm_ket a₀),
    ancillaReflection_apply_orth (horthP P)]
  abel

/-- **Appendix B Eq. `pr_eq:2`** (`main.tex:837`):
`o₂ = ⟨φ | P | φ⟩ - ⟨Φ_⊥ | (I_a ⊗ P) | Φ_⊥⟩`. -/
theorem coherentObs2_eq_decomp (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ)
    (a₀ : ι) (ψ₀ : EuclideanSpace ℂ n) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    let φ := Cslib.Quantum.condState a₀ Φ
    let Φ_perp := Φ - Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) φ
    coherentObs2 U P a₀ ψ₀ =
      inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P φ) -
        inner ℂ Φ_perp (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ)
          ((1 : Matrix ι ι ℂ) ⊗ₖ P) Φ_perp) := by
  intro Φ φ Φ_perp
  obtain ⟨hdecomp, _, horthP, horthL⟩ := ancilla_perp_orthogonality a₀ Φ
  rw [coherentObs2_eq]
  change inner ℂ Φ
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ)
        (ancillaReflection (Cslib.Quantum.ket a₀) * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) Φ) = _
  rw [ancillaReflection_mul_sys_apply U P a₀ ψ₀]
  conv_lhs => rw [hdecomp]
  rw [inner_add_left, inner_sub_right, inner_sub_right, horthP P φ, horthL, sub_zero, zero_sub,
    Cslib.Quantum.inner_prodState]
  have hkk : inner ℂ (Cslib.Quantum.ket a₀) (Cslib.Quantum.ket a₀) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Cslib.Quantum.norm_ket]; simp
  rw [hkk, one_mul]
  ring

/-- **Main Coherent RDM Recovery Theorem** (Eq. `eq:alt_approach`, `main.tex:598`, Appendix B
`main.tex:839-844`):
1. `o₁ + o₂ = 2 ⟨φ | P | φ⟩` unconditionally;
2. When `|Ψ₀⟩ = η |φ⟩`, `2 ⟨Ψ₀ | P | Ψ₀⟩ = η² (o₁ + o₂)`. -/
theorem coherent_rdm_pauli_sum (U : Matrix (ι × n) (ι × n) ℂ) (P : Matrix n n ℂ)
    (a₀ : ι) (ψ₀ : EuclideanSpace ℂ n) :
    let Φ := Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
      (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀)
    let φ := Cslib.Quantum.condState a₀ Φ
    coherentObs1 U P a₀ ψ₀ + coherentObs2 U P a₀ ψ₀ =
      2 * inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P φ) ∧
    ∀ (Ψ₀ : EuclideanSpace ℂ n) (η : ℝ), Ψ₀ = (η : ℂ) • φ →
      2 * inner ℂ Ψ₀ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P Ψ₀) =
        ((η ^ 2 : ℝ) : ℂ) * (coherentObs1 U P a₀ ψ₀ + coherentObs2 U P a₀ ψ₀) := by
  intro Φ φ
  have hsum : coherentObs1 U P a₀ ψ₀ + coherentObs2 U P a₀ ψ₀ =
      2 * inner ℂ φ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P φ) := by
    rw [coherentObs1_eq_decomp U P a₀ ψ₀, coherentObs2_eq_decomp U P a₀ ψ₀]
    ring
  refine ⟨hsum, fun Ψ₀ η hscale ↦ ?_⟩
  rw [hsum, hscale, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

/-- Coherent RDM recovery summed over a Jordan–Wigner Pauli decomposition `E = ∑_ν ω_ν P_ν`
(`main.tex:558-599`):
`2 ⟨Ψ₀ | E | Ψ₀⟩ = η² ∑_ν ω_ν (o₁(P_ν) + o₂(P_ν))`. -/
theorem coherent_rdm_linear_combo {κ : Type*} [Fintype κ]
    (U : Matrix (ι × n) (ι × n) ℂ) (ω : κ → ℝ) (P : κ → Matrix n n ℂ)
    (a₀ : ι) (ψ₀ Ψ₀ : EuclideanSpace ℂ n) (η : ℝ)
    (hscale : Ψ₀ = (η : ℂ) • Cslib.Quantum.condState a₀
      (Matrix.toEuclideanCLM (n := ι × n) (𝕜 := ℂ) U
        (Cslib.Quantum.prodState (Cslib.Quantum.ket a₀) ψ₀))) :
    2 * inner ℂ Ψ₀
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (∑ ν, (ω ν : ℂ) • P ν) Ψ₀) =
      ((η ^ 2 : ℝ) : ℂ) *
        ∑ ν, (ω ν : ℂ) * (coherentObs1 U (P ν) a₀ ψ₀ + coherentObs2 U (P ν) a₀ ψ₀) := by
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply, inner_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [map_smul, smul_apply, inner_smul_right]
  have hν := (coherent_rdm_pauli_sum U (P ν) a₀ ψ₀).2 Ψ₀ η hscale
  linear_combination (ω ν : ℂ) * hν

end CoherentScheme

/-! ### Section 5: Quartic Variance Scaling in the Infinity Norm `η` (`main.tex:707-711`) -/

section VarianceScaling

/-- **Quartic Variance Scaling Theorem** (`main.tex:707-711`):
rescaling an estimator `X` of `⟨ψ₀ | f(H) E_{pq} f(H) | ψ₀⟩` by `η²` scales its variance
quartically as `Var[η² X] = η⁴ Var[X]`. -/
theorem rdm_variance_quartic_scaling {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (η : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ η ^ 2 * X ω) μ =
      η ^ 4 * ProbabilityTheory.variance X μ := by
  rw [ProbabilityTheory.variance_const_mul]
  ring

end VarianceScaling

/-! ### End-to-End Unconditional Non-Degenerate 2-Qubit Witness -/

section EndToEndWitness

/-- Two-qubit (4-dimensional) Pauli LCU terms `P₀ = Z ⊗ I`, `P₁ = I ⊗ Z`, `P₂ = X ⊗ X`. -/
private noncomputable def twoQubitPauli : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
  | 0 => pauliZ2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  | 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ2
  | 2 => pauliX2 ⊗ₖ pauliX2

/-- Positive LCU coefficients `α = ![1, 2, 4]` with `λ_LCU = 7`. -/
private def twoQubitAlpha : Fin 3 → ℝ := ![1, 2, 4]

private lemma pauliX2_isHermitian : pauliX2.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pauliX2_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma pauliZ2_isHermitian : pauliZ2.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, pauliZ2_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma pauliX2_mul_self : pauliX2 * pauliX2 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliX2_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma pauliZ2_mul_self : pauliZ2 * pauliZ2 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ2_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

private lemma twoQubitPauli_isHermitian (k : Fin 3) : (twoQubitPauli k).IsHermitian := by
  fin_cases k
  · simp only [twoQubitPauli, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, pauliZ2_isHermitian.eq]
  · simp only [twoQubitPauli, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, pauliZ2_isHermitian.eq]
  · simp only [twoQubitPauli, Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      pauliX2_isHermitian.eq]

private lemma twoQubitPauli_mul_self (k : Fin 3) :
    twoQubitPauli k * twoQubitPauli k = 1 := by
  fin_cases k
  · simp only [twoQubitPauli, ← Matrix.mul_kronecker_mul, pauliZ2_mul_self, Matrix.mul_one,
      Matrix.one_kronecker_one]
  · simp only [twoQubitPauli, ← Matrix.mul_kronecker_mul, pauliZ2_mul_self, Matrix.mul_one,
      Matrix.one_kronecker_one]
  · simp only [twoQubitPauli, ← Matrix.mul_kronecker_mul, pauliX2_mul_self,
      Matrix.one_kronecker_one]

/-- **End-to-End Unconditional Non-Degenerate Intended-Domain Witness**:
on the genuine 2-qubit (4-dimensional) electronic-style Pauli LCU Hamiltonian
`H_LCU = (Z ⊗ I) + 2 (I ⊗ Z) + 4 (X ⊗ X)` (`λ_LCU = 7`, normalized `H = H_LCU / 7`) with initial
reference state `|ψ₀⟩ = |00⟩`, Krylov dimension `D = 2`, and Chebyshev linear combination
`p(x) = T₀(x) - 2 T₁(x) = 1 - 2x`:
1. `lcuLambda α = 7 > 0`, every `P_k` is Hermitian and self-inverse, and `H` is Hermitian with
   all eigenvalues in `[-1, 1]`;
2. `chebyshevKrylovOverlap H ψ₀ 2` is strictly positive-definite (linearly independent 2D Krylov
   subspace);
3. `η = polyInfNorm p = 3 > 1` (strictly nontrivial rescaling), and `f = normalizedPoly p`
   satisfies `|f(x)| ≤ 1` on `[-1, 1]`;
4. There exists a unitary `U` on `Fin 2 × (Fin 2 × Fin 2)` block-encoding `f(H)` whose
   post-selection success probability satisfies `0 < P_suc < 1`, and whose coherent observables
   `(o₁, o₂)` for `Z ⊗ I` recover the exact expectation value
   `2 ⟨Ψ₀ | Z ⊗ I | Ψ₀⟩ = η² (o₁ + o₂)` without ancilla post-selection. -/
theorem witness_two_qubit_qksd_qsp_coherent_rdm :
    ∃ (α : Fin 3 → ℝ) (P : Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      (∀ k, 0 < α k) ∧
      lcuLambda α = 7 ∧
      (∀ k, (P k).IsHermitian ∧ P k * P k = 1) ∧
      let H := normalizedLcuHam α P
      let ψ₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) := Cslib.Quantum.ket (0, 0)
      let c : Fin 2 → ℝ := ![1, -2]
      let p : Polynomial ℝ := chebyshevCombo 2 c
      let f : Polynomial ℝ := normalizedPoly p
      let Ψ₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
        krylovCombination (fun i : Fin 2 ↦ chebyshevKrylovState H ψ₀ i.1) (fun i ↦ (c i : ℂ))
      H.IsHermitian ∧
      (chebyshevKrylovOverlap H ψ₀ 2).PosDef ∧
      polyInfNorm p = 3 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ 1) ∧
      ∃ U : Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) ℂ,
        U ∈ Matrix.unitaryGroup (Fin 2 × (Fin 2 × Fin 2)) ℂ ∧
        Cslib.Quantum.condState (0 : Fin 2)
            (Matrix.toEuclideanCLM (n := Fin 2 × (Fin 2 × Fin 2)) (𝕜 := ℂ) U
              (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) ψ₀)) =
          polyKrylovState H ψ₀ (f.map (algebraMap ℝ ℂ)) ∧
        let P_suc := Cslib.Quantum.measureProb
          (Matrix.toEuclideanCLM (n := Fin 2 × (Fin 2 × Fin 2)) (𝕜 := ℂ) U
            (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) ψ₀))
          (Finset.univ.filter fun q : Fin 2 × (Fin 2 × Fin 2) ↦ q.1 = 0)
        0 < P_suc ∧ P_suc < 1 ∧
        2 * inner ℂ Ψ₀
            (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) (P 0) Ψ₀) =
          ((polyInfNorm p ^ 2 : ℝ) : ℂ) *
            (coherentObs1 U (P 0) 0 ψ₀ + coherentObs2 U (P 0) 0 ψ₀) := by
  refine ⟨twoQubitAlpha, twoQubitPauli, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> norm_num [twoQubitAlpha]
  · rw [lcuLambda_eq_sum, Fin.sum_univ_three]; norm_num [twoQubitAlpha]
  · intro k; exact ⟨twoQubitPauli_isHermitian k, twoQubitPauli_mul_self k⟩
  dsimp only
  set H := normalizedLcuHam twoQubitAlpha twoQubitPauli
  let ψ₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) := Cslib.Quantum.ket (0, 0)
  let c : Fin 2 → ℝ := ![1, -2]
  let p : Polynomial ℝ := chebyshevCombo 2 c
  let f : Polynomial ℝ := normalizedPoly p
  let Ψ₀ : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    krylovCombination (fun i : Fin 2 ↦ chebyshevKrylovState H ψ₀ i.1) (fun i ↦ (c i : ℂ))
  have hlam : lcuLambda twoQubitAlpha = 7 := by
    rw [lcuLambda_eq_sum, Fin.sum_univ_three]
    norm_num [twoQubitAlpha]
  have hα : ∀ k : Fin 3, 0 ≤ twoQubitAlpha k := by
    intro k; fin_cases k <;> norm_num [twoQubitAlpha]
  have hH_herm : H.IsHermitian := by
    dsimp only [H]
    rw [normalizedLcuHam_eq, lcuHam_eq_sum, Matrix.IsHermitian, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      (twoQubitPauli_isHermitian k).eq]
  have hPunit : ∀ k : Fin 3, twoQubitPauli k ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    fun k ↦ (twoQubitPauli_isHermitian k).mem_unitaryGroup_of_mul_self (twoQubitPauli_mul_self k)
  have hspec : ∀ k : Fin 2 × Fin 2, hH_herm.eigenvalues k ∈ Set.Icc (-1 : ℝ) 1 := by
    intro k
    have hv_norm : ‖hH_herm.eigenvectorBasis k‖ = 1 :=
      hH_herm.eigenvectorBasis.orthonormal.1 k
    have heig : Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H
        (hH_herm.eigenvectorBasis k) =
        (hH_herm.eigenvalues k : ℂ) • hH_herm.eigenvectorBasis k := by
      ext i
      rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_smul, Pi.smul_apply]
      exact congrArg (fun v : Fin 2 × Fin 2 → ℂ ↦ v i) (hH_herm.mulVec_eigenvectorBasis k)
    exact lcu_eigenvalue_mem_Icc hα (by linarith) hPunit hv_norm heig
  have hHψ₀_apply : ∀ p : Fin 2 × Fin 2,
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀).ofLp p =
        ((7 : ℂ)⁻¹) *
          ((twoQubitPauli 0 p (0, 0)) + 2 * (twoQubitPauli 1 p (0, 0)) +
            4 * (twoQubitPauli 2 p (0, 0))) := by
    intro q
    rw [Matrix.ofLp_toEuclideanCLM]
    dsimp only [H, ψ₀]
    rw [normalizedLcuHam_eq, lcuHam_eq_sum, hlam]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Cslib.Quantum.ket_apply, Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_three,
      smul_eq_mul, twoQubitAlpha, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
      and_false, false_and, ite_true, ite_false, mul_one, mul_zero, add_zero]
    push_cast
    ring
  have hHψ₀_00 : (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀).ofLp (0, 0) =
      ((3 / 7 : ℝ) : ℂ) := by
    rw [hHψ₀_apply]
    simp only [twoQubitPauli, Matrix.kroneckerMap_apply, pauliZ2_apply, pauliX2_apply,
      Matrix.one_apply]
    norm_num
  have hHψ₀_11 : (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀).ofLp (1, 1) =
      ((4 / 7 : ℝ) : ℂ) := by
    rw [hHψ₀_apply]
    simp only [twoQubitPauli, Matrix.kroneckerMap_apply, pauliZ2_apply, pauliX2_apply,
      Matrix.one_apply]
    norm_num
  have hHψ₀_01 : (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀).ofLp (0, 1) = 0 := by
    rw [hHψ₀_apply]
    simp only [twoQubitPauli, Matrix.kroneckerMap_apply, pauliZ2_apply, pauliX2_apply,
      Matrix.one_apply]
    norm_num
  have hHψ₀_10 : (Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀).ofLp (1, 0) = 0 := by
    rw [hHψ₀_apply]
    simp only [twoQubitPauli, Matrix.kroneckerMap_apply, pauliZ2_apply, pauliX2_apply,
      Matrix.one_apply]
    norm_num
  have hT0 : chebyshevKrylovState H ψ₀ 0 = ψ₀ := by
    rw [chebyshevKrylovState_eq, polyKrylovState_eq_aeval_apply]
    simp [Polynomial.Chebyshev.T_zero]
  have hT1 : chebyshevKrylovState H ψ₀ 1 =
      Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀ := by
    rw [chebyshevKrylovState_eq, polyKrylovState_eq_aeval_apply]
    simp [Polynomial.Chebyshev.T_one]
  have hS_posDef : (chebyshevKrylovOverlap H ψ₀ 2).PosDef := by
    have heq : chebyshevKrylovOverlap H ψ₀ 2 =
        overlapMatrix (fun k : Fin 2 ↦ chebyshevKrylovState H ψ₀ k.1) := by
      ext i j; rw [chebyshevKrylovOverlap_apply, overlapMatrix_apply]
    rw [heq, overlapMatrix_posDef_iff_linearIndependent]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • ψ₀ + g 1 • Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀ = 0 := by
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hT0, hT1] at hg
      exact hg
    have h11 := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ v.ofLp (1, 1)) hsum
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, hHψ₀_11] at h11
    have hψ11 : ψ₀.ofLp (1, 1) = 0 := by simp [ψ₀, Cslib.Quantum.ket_apply]
    rw [hψ11, mul_zero, zero_add] at h11
    have hg1 : g 1 = 0 := by
      rcases mul_eq_zero.mp h11 with h | h
      · exact h
      · exfalso; norm_num at h
    have h00 := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ v.ofLp (0, 0)) hsum
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, hg1, zero_mul, add_zero] at h00
    have hψ00 : ψ₀.ofLp (0, 0) = 1 := by simp [ψ₀, Cslib.Quantum.ket_apply]
    rw [hψ00, mul_one] at h00
    fin_cases i
    · exact h00
    · exact hg1
  have hp_eq : p = 1 - Polynomial.C 2 * Polynomial.X := by
    dsimp only [p]
    rw [chebyshevCombo_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one,
      Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one, map_one, map_neg, map_ofNat]
    ring
  have hη : polyInfNorm p = 3 := by
    apply le_antisymm
    · rw [polyInfNorm_eq_sSup]
      refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num)).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [hp_eq]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      rw [abs_le]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · have hle := abs_eval_le_polyInfNorm p (x := -1) ⟨le_refl _, by norm_num⟩
      conv_lhs at hle => rw [hp_eq]
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hle
      norm_num at hle
      exact hle
  have hfbnd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |f.eval x| ≤ 1 :=
    fun x hx ↦ abs_eval_normalizedPoly_le_one p hx
  obtain ⟨U, hU_unit, hU_block⟩ := qsp_hamiltonian_block_encoding hH_herm hspec hfbnd
  have hscale : Ψ₀ = ((polyInfNorm p : ℝ) : ℂ) •
      polyKrylovState H ψ₀ (f.map (algebraMap ℝ ℂ)) :=
    (normalizedPoly_chebyshevCombo_scale H ψ₀ 2 c (by rw [hη]; norm_num)).symm
  have hΨ₀_norm_sq : ‖Ψ₀‖ ^ 2 = (65 : ℝ) / 49 := by
    have hΨ_eq : Ψ₀ = ψ₀ - (2 : ℂ) • Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ) H ψ₀ := by
      dsimp only [Ψ₀]
      rw [krylovCombination_eq_sum, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hT0, hT1]
      simp [c, sub_eq_add_neg]
    rw [hΨ_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hHψ₀_00, hHψ₀_01, hHψ₀_10, hHψ₀_11]
    have hψ00 : ψ₀.ofLp (0, 0) = 1 := by simp [ψ₀, Cslib.Quantum.ket_apply]
    have hψ01 : ψ₀.ofLp (0, 1) = 0 := by simp [ψ₀, Cslib.Quantum.ket_apply]
    have hψ10 : ψ₀.ofLp (1, 0) = 0 := by simp [ψ₀, Cslib.Quantum.ket_apply]
    have hψ11 : ψ₀.ofLp (1, 1) = 0 := by simp [ψ₀, Cslib.Quantum.ket_apply]
    rw [hψ00, hψ01, hψ10, hψ11]
    have h1 : ‖(1 : ℂ) - 2 * ((3 / 7 : ℝ) : ℂ)‖ = 1 / 7 := by
      have : (1 : ℂ) - 2 * ((3 / 7 : ℝ) : ℂ) = ((1 / 7 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have h2 : ‖(0 : ℂ) - 2 * ((4 / 7 : ℝ) : ℂ)‖ = 8 / 7 := by
      have : (0 : ℂ) - 2 * ((4 / 7 : ℝ) : ℂ) = ((-8 / 7 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h1, h2]
    norm_num
  have hprob := post_selection_success_prob hU_unit (0 : Fin 2) ψ₀
    (polyKrylovState H ψ₀ (f.map (algebraMap ℝ ℂ))) Ψ₀ (polyInfNorm p) (hU_block ψ₀) hscale
  have hPsuc_val : Cslib.Quantum.measureProb
      (Matrix.toEuclideanCLM (n := Fin 2 × (Fin 2 × Fin 2)) (𝕜 := ℂ) U
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : Fin 2)) ψ₀))
      (Finset.univ.filter fun q : Fin 2 × (Fin 2 × Fin 2) ↦ q.1 = 0) = 65 / 441 := by
    rw [hprob.1, hprob.2.1 (by rw [hη]; norm_num), hΨ₀_norm_sq, hη]
    norm_num
  have hcoh := (coherent_rdm_pauli_sum U (twoQubitPauli 0) (0 : Fin 2) ψ₀).2 Ψ₀ (polyInfNorm p)
    (by rw [hU_block ψ₀]; exact hscale)
  refine ⟨hH_herm, hS_posDef, hη, hfbnd, U, hU_unit, hU_block ψ₀, ?_, ?_, hcoh⟩
  · rw [hPsuc_val]; norm_num
  · rw [hPsuc_val]; norm_num

end EndToEndWitness

end Papers.arxiv_2501_05286

end
