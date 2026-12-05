module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2508_17370.Asymptotics
public import Papers.arxiv_2508_17370.Divergence
public import Papers.arxiv_2508_17370.ViscosityCapillarity

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Source Statement Discrepancies, Counterexample Witnesses, and Repaired Theorems

This module records formalization notes for three statement discrepancies in the compiled text of
Kogelbauer--Karlin (`arXiv:2508.17370`, staged 2025-10-21;
`main.tex`), pairing each literal compiled claim with a
counterexample witness on the paper's genuine carriers and the corresponding repaired theorem:

1. **Small-`ε` leading coefficients of `A` and `B` (Section 3, lines 244--250)**:
   * Compiled display writes `A = ε + O(ε^2)` and `B = ε^2 + O(ε^3)` as `ε → 0`.
   * Disproofs: `erratum_slowClosureA_expansion_false`, `erratum_slowClosureA_witness_k_one`,
     `erratum_slowClosureB_expansion_false`, and `erratum_slowClosureB_witness_k_one`.
   * Repaired statements: `repaired_slowClosureA_asymptotic` (`A = -(4 / 3) * ε + O(ε^3)`) and
     `repaired_slowClosureB_asymptotic` (`B = -(4 / 3) * ε^2 + O(ε^4)`), consistent with the
     Chapman--Enskog stress display on line 253.
2. **Missing `k ^ 2` factor in the `(2, 2)` entry of the Navier--Stokes matrix (line 272)**:
   * Compiled display writes `-(4 / 3) ε` instead of `-(4 / 3) ε k^2` in entry `(2, 2)`, captured
     by `printedNavierStokesMatrix`.
   * Disproofs: `erratum_printedNavierStokesMatrix_false` (for all `k ^ 2 ≠ 1`), concrete `k = 2`
     witness `erratum_printedNavierStokesMatrix_k_two_false`, propagator disproof
     `erratum_printedNavierStokes_det_exp_false` at `k = 2, t = 1` via the `2 × 2` Jacobi
     determinant-trace identity, and trajectory disproof
     `erratum_printedNavierStokes_trajectory_false`.
   * Repaired statement: `repaired_navierStokes_approximation`.
3. **Capillarity coefficient `-5 / 3` vs `-3 / 10` in `\eqref{visccap}` (Remark 3, line 321)**:
   * Compiled display writes `-(5 / 3) k^2 B(k^2) |p̂|^2` in the capillary functional, captured by
     `printedViscCapEnergy`.
   * Disproof: `slowCapInitialSpec`, `erratum_viscCap_slowCapInitialSpec_false`, and
     `erratum_viscCap_printed_coeff_false` construct an explicit smooth (`C^∞`), `2`-band-limited,
     Hermitian-symmetric, real-valued slow-manifold solution of `IsGradPDESolution 1` on which
     `printedViscCapEnergy` has a strictly different time derivative from `viscCapDissipation` at
     `t = 0`.
   * Repaired statement: `repaired_viscCap_hasDerivAt` (with capillarity weight `-3 / 10`).

## Main declarations

* `Papers.arxiv_2508_17370.slowClosureA_at_zero`,
  `Papers.arxiv_2508_17370.slowClosureB_at_zero`,
  `Papers.arxiv_2508_17370.erratum_slowClosureA_expansion_false`,
  `Papers.arxiv_2508_17370.erratum_slowClosureA_witness_k_one`,
  `Papers.arxiv_2508_17370.erratum_slowClosureB_expansion_false`,
  `Papers.arxiv_2508_17370.erratum_slowClosureB_witness_k_one`,
  `Papers.arxiv_2508_17370.repaired_slowClosureA_asymptotic`,
  `Papers.arxiv_2508_17370.repaired_slowClosureB_asymptotic`
* `Papers.arxiv_2508_17370.printedNavierStokesMatrix`,
  `Papers.arxiv_2508_17370.printedNavierStokesMatrix_def`,
  `Papers.arxiv_2508_17370.printedNavierStokesMatrix_apply`,
  `Papers.arxiv_2508_17370.erratum_printedNavierStokesMatrix_false`,
  `Papers.arxiv_2508_17370.erratum_printedNavierStokesMatrix_k_two_false`,
  `Papers.arxiv_2508_17370.erratum_printedNavierStokes_det_exp_false`,
  `Papers.arxiv_2508_17370.erratum_printedNavierStokes_trajectory_false`,
  `Papers.arxiv_2508_17370.repaired_navierStokes_approximation`
* `Papers.arxiv_2508_17370.printedViscCapEnergy`,
  `Papers.arxiv_2508_17370.printedViscCapEnergy_def`,
  `Papers.arxiv_2508_17370.printedViscCapEnergy_apply`,
  `Papers.arxiv_2508_17370.slowCapInitialSpec`,
  `Papers.arxiv_2508_17370.slowCapInitialSpec_def`,
  `Papers.arxiv_2508_17370.slowCapInitialSpec_apply`,
  `Papers.arxiv_2508_17370.printedViscCapEnergy_hasDerivAt`,
  `Papers.arxiv_2508_17370.erratum_viscCap_slowCapInitialSpec_false`,
  `Papers.arxiv_2508_17370.erratum_viscCap_printed_coeff_false`,
  `Papers.arxiv_2508_17370.repaired_viscCap_hasDerivAt`
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Matrix Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2508_17370

/-! ### 1. Small-`ε` Leading Coefficients of `slowClosureA` and `slowClosureB` (Lines 244--250) -/

section DiscrepancyOne

private lemma not_const_mul_pow_isBigO_pow_succ {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    ¬ ((fun ε : ℝ ↦ c * ε ^ n) =O[𝓝[>] 0] (fun ε : ℝ ↦ ε ^ (n + 1))) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hδ : 0 < |c| / (2 * M) := div_pos (abs_pos.mpr hc) (by positivity)
  obtain ⟨ε, hbound, hIoo⟩ := (hC.and (Ioo_mem_nhdsGT hδ)).exists
  have hε0 : 0 < ε := hIoo.1
  have hε_ub : ε < |c| / (2 * M) := hIoo.2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hε0.le n),
    Real.norm_of_nonneg (pow_nonneg hε0.le (n + 1)), pow_succ] at hbound
  have hCM : C ≤ M := le_max_left C 1
  have hle : |c| * ε ^ n ≤ M * ε * ε ^ n := by
    calc
      |c| * ε ^ n ≤ C * (ε ^ n * ε) := hbound
      _ ≤ M * (ε ^ n * ε) := mul_le_mul_of_nonneg_right hCM (by positivity)
      _ = M * ε * ε ^ n := by ring
  have hc_le : |c| ≤ M * ε := le_of_mul_le_mul_right hle (pow_pos hε0 n)
  have hmul_lt : M * ε < |c| / 2 := by
    calc
      M * ε < M * (|c| / (2 * M)) := mul_lt_mul_of_pos_left hε_ub hM_pos
      _ = |c| / 2 := by field_simp [hM_pos.ne']
  linarith [abs_pos.mpr hc]

/-- Exact evaluation of `slowClosureA ε 0` for `0 < ε`: at `k = 0`, `slowClosureA ε 0` equals
`-(4 / 3) * ε` with zero higher-order remainder. -/
theorem slowClosureA_at_zero {ε : ℝ} (hε : 0 < ε) :
    slowClosureA ε 0 = -(4 / 3 : ℝ) * ε := by
  rw [slowClosureA_eq hε 0, lambdaDiff_zero]
  field_simp [hε.ne']
  ring

/-- Exact evaluation of `slowClosureB ε 0` for `0 < ε`: at `k = 0`, `slowClosureB ε 0` equals
`-(4 / 3) * ε ^ 2` with zero higher-order remainder. -/
theorem slowClosureB_at_zero {ε : ℝ} (hε : 0 < ε) :
    slowClosureB ε 0 = -(4 / 3 : ℝ) * ε ^ 2 := by
  rw [slowClosureB_eq hε 0, lambdaDiff_zero]
  field_simp [hε.ne']
  ring

/-- Formalization note (lines 247, 250): for every wave number `k : ℝ`, the compiled small-`ε`
relation `A = ε + O(ε^2)` does not hold as `ε → 0⁺`, because `slowClosureA ε k` has leading term
`-(4 / 3) * ε`. -/
theorem erratum_slowClosureA_expansion_false (k : ℝ) :
    ¬ ((fun ε ↦ slowClosureA ε k - ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) := by
  intro h
  have hsub := (slowClosureA_isBigO_sq k).sub h
  have hcongr : (fun ε : ℝ ↦ (7 / 3 : ℝ) * ε ^ 1) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) :=
    hsub.congr' (Eventually.of_forall fun ε ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  exact not_const_mul_pow_isBigO_pow_succ (by norm_num : (7 / 3 : ℝ) ≠ 0) 1 hcongr

/-- Concrete wave-number witnesses (`k = 1` and `k = 0`) refuting the compiled expansion
`A = ε + O(ε^2)` as `ε → 0⁺`. -/
theorem erratum_slowClosureA_witness_k_one :
    ¬ ((fun ε ↦ slowClosureA ε 1 - ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
    ¬ ((fun ε ↦ slowClosureA ε 0 - ε) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
    ∀ ε : ℝ, 0 < ε → slowClosureA ε 0 = -(4 / 3 : ℝ) * ε :=
  ⟨erratum_slowClosureA_expansion_false 1, erratum_slowClosureA_expansion_false 0,
    fun _ hε ↦ slowClosureA_at_zero hε⟩

/-- Formalization note (lines 248, 250): for every wave number `k : ℝ`, the compiled small-`ε`
relation `B = ε^2 + O(ε^3)` does not hold as `ε → 0⁺`, because `slowClosureB ε k` has leading term
`-(4 / 3) * ε ^ 2`. -/
theorem erratum_slowClosureB_expansion_false (k : ℝ) :
    ¬ ((fun ε ↦ slowClosureB ε k - ε ^ 2) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3)) := by
  intro h
  have hsub := (slowClosureB_isBigO_cube k).sub h
  have hcongr : (fun ε : ℝ ↦ (7 / 3 : ℝ) * ε ^ 2) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
    hsub.congr' (Eventually.of_forall fun ε ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)
  exact not_const_mul_pow_isBigO_pow_succ (by norm_num : (7 / 3 : ℝ) ≠ 0) 2 hcongr

/-- Concrete wave-number witnesses (`k = 1` and `k = 0`) refuting the compiled expansion
`B = ε^2 + O(ε^3)` as `ε → 0⁺`. -/
theorem erratum_slowClosureB_witness_k_one :
    ¬ ((fun ε ↦ slowClosureB ε 1 - ε ^ 2) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3)) ∧
    ¬ ((fun ε ↦ slowClosureB ε 0 - ε ^ 2) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3)) ∧
    ∀ ε : ℝ, 0 < ε → slowClosureB ε 0 = -(4 / 3 : ℝ) * ε ^ 2 :=
  ⟨erratum_slowClosureB_expansion_false 1, erratum_slowClosureB_expansion_false 0,
    fun _ hε ↦ slowClosureB_at_zero hε⟩

/-- Repaired small-`ε` expansion for `slowClosureA` (lines 247--250): for every wave number
`k : ℝ`, `slowClosureA ε k = -(4 / 3) * ε + O(ε ^ 3)` as `ε → 0⁺`. -/
theorem repaired_slowClosureA_asymptotic (k : ℝ) :
    (fun ε ↦ slowClosureA ε k - (-(4 / 3 : ℝ) * ε)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 3) :=
  slowClosureA_isBigO k

/-- Repaired small-`ε` expansion for `slowClosureB` (lines 248--250): for every wave number
`k : ℝ`, `slowClosureB ε k = -(4 / 3) * ε ^ 2 + O(ε ^ 4)` as `ε → 0⁺`. -/
theorem repaired_slowClosureB_asymptotic (k : ℝ) :
    (fun ε ↦ slowClosureB ε k - (-(4 / 3 : ℝ) * ε ^ 2)) =O[𝓝[>] 0] (fun ε ↦ ε ^ 4) :=
  slowClosureB_isBigO k

end DiscrepancyOne

/-! ### 2. Missing `k ^ 2` Factor in the `(2, 2)` Navier--Stokes Matrix Entry (Line 272) -/

section DiscrepancyTwo

/-- The literal `2 × 2` matrix printed in line 272 of the compiled text, with `(2, 2)` entry
`-(4 / 3) ε` omitting the factor `k ^ 2`. -/
def printedNavierStokesMatrix (ε k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
    | 1, 0 => -(Complex.I * (k : ℂ))
    | 1, 1 => -((4 / 3 : ℂ) * (ε : ℂ))
    | _, _ => 0

/-- Definitional formula for `printedNavierStokesMatrix`. -/
theorem printedNavierStokesMatrix_def (ε k : ℝ) :
    printedNavierStokesMatrix ε k = Matrix.of fun i j ↦
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | 1, 1 => -((4 / 3 : ℂ) * (ε : ℂ))
      | _, _ => 0 := rfl

/-- Entrywise evaluation of `printedNavierStokesMatrix`. -/
@[simp, grind =]
theorem printedNavierStokesMatrix_apply (ε k : ℝ) (i j : Fin 2) :
    printedNavierStokesMatrix ε k i j =
      match i, j with
      | 0, 1 => -((5 / 3 : ℂ) * Complex.I * (k : ℂ))
      | 1, 0 => -(Complex.I * (k : ℂ))
      | 1, 1 => -((4 / 3 : ℂ) * (ε : ℂ))
      | _, _ => 0 := rfl

section PropagatorHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_entry_le_two (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hx2 : ‖x‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases j <;> simp [x]
  have hx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
  have happly : (A *ᵥ x) i = A i j := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j]
    · simp [x]
    · intro m hm; simp [x, Pi.single_eq_of_ne hm]
  rw [← happly]
  exact (PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ x) : EuclideanSpace ℂ (Fin 2)) i).trans
    (by simpa [hx] using Matrix.l2_opNorm_mulVec A x)

private lemma l2_opNorm_le_two_mul_max (A : Matrix (Fin 2) (Fin 2) ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ i j : Fin 2, ‖A i j‖ ≤ C) : ‖A‖ ≤ 2 * C := by
  let T := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A
  rw [Matrix.cstar_norm_def]
  change ‖T‖ ≤ 2 * C
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hrow : ∀ i : Fin 2, ‖(T x).ofLp i‖ ^ 2 ≤ 2 * C ^ 2 * ‖x‖ ^ 2 := fun i ↦ by
    have hsum1 : ‖(T x).ofLp i‖ ≤ C * (‖x.ofLp 0‖ + ‖x.ofLp 1‖) := by
      dsimp only [T]
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      calc
        ‖A i 0 * x.ofLp 0 + A i 1 * x.ofLp 1‖
            ≤ ‖A i 0‖ * ‖x.ofLp 0‖ + ‖A i 1‖ * ‖x.ofLp 1‖ := by
              simpa only [norm_mul] using norm_add_le (A i 0 * x.ofLp 0) (A i 1 * x.ofLp 1)
        _ ≤ C * ‖x.ofLp 0‖ + C * ‖x.ofLp 1‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hA i 0) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hA i 1) (norm_nonneg _))
        _ = C * (‖x.ofLp 0‖ + ‖x.ofLp 1‖) := by ring
    have hnx : ‖x‖ ^ 2 = ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hcs : (‖x.ofLp 0‖ + ‖x.ofLp 1‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
      rw [hnx]
      nlinarith [sq_nonneg (‖x.ofLp 0‖ - ‖x.ofLp 1‖)]
    calc
      ‖(T x).ofLp i‖ ^ 2 ≤ (C * (‖x.ofLp 0‖ + ‖x.ofLp 1‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum1 2
      _ = C ^ 2 * (‖x.ofLp 0‖ + ‖x.ofLp 1‖) ^ 2 := by ring
      _ ≤ C ^ 2 * (2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg C)
      _ = 2 * C ^ 2 * ‖x‖ ^ 2 := by ring
  rw [Fin.sum_univ_two]
  linarith [hrow 0, hrow 1]

private lemma ofReal_hasDerivAt_err (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 s :=
  Complex.ofRealCLM.hasFDerivAt.hasDerivAt

private noncomputable def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact l2_opNorm_entry_le_two A i j)

private lemma det_exp_smul_fin_two (t : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (NormedSpace.exp (t • M)).det = Complex.exp ((t : ℂ) * M.trace) := by
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ NormedSpace.exp (s • M)
  have hE : ∀ s : ℝ, HasDerivAt E (M * E s) s := fun s ↦ by
    have hc := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) M (s : ℂ)).scomp s (ofReal_hasDerivAt_err s)
    simpa only [Function.comp_def, Complex.coe_smul, one_smul, E] using hc
  have hentry : ∀ (i j : Fin 2) (s : ℝ), HasDerivAt (fun r ↦ E r i j) ((M * E s) i j) s :=
    fun i j s ↦ (entryCLM i j).hasFDerivAt.comp_hasDerivAt s (hE s)
  have hdet_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ (E r).det) (M.trace * (E s).det) s := fun s ↦ by
    have hfn : (fun r ↦ (E r).det) = fun r ↦ E r 0 0 * E r 1 1 - E r 0 1 * E r 1 0 :=
      funext fun r ↦ Matrix.det_fin_two (E r)
    rw [hfn]
    refine (((hentry 0 0 s).mul (hentry 1 1 s)).sub
      ((hentry 0 1 s).mul (hentry 1 0 s))).congr_deriv ?_
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-(s : ℂ) * M.trace) * (E s).det
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(r : ℂ) * M.trace) (-M.trace) s :=
      ((ofReal_hasDerivAt_err s).neg.mul_const M.trace).congr_deriv (by ring)
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(r : ℂ) * M.trace))
        (Complex.exp (-(s : ℂ) * M.trace) * (-M.trace)) s :=
      (Complex.hasDerivAt_exp _).comp s hlin
    refine (hexp.mul (hdet_deriv s)).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
    (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = 1 := by
    simp [g, E, zero_smul, NormedSpace.exp_zero]
  rw [hg0] at hconst
  calc
    (E t).det = Complex.exp ((t : ℂ) * M.trace) * (Complex.exp (-(t : ℂ) * M.trace) * (E t).det) :=
      by rw [← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
    _ = Complex.exp ((t : ℂ) * M.trace) * g t := rfl
    _ = Complex.exp ((t : ℂ) * M.trace) := by rw [hconst, mul_one]

private lemma norm_det_sub_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A.det - B.det‖ ≤ 2 * (‖A‖ + ‖B‖) * ‖A - B‖ := by
  have hid : A.det - B.det =
      (A - B) 0 0 * A 1 1 + B 0 0 * (A - B) 1 1 -
        ((A - B) 0 1 * A 1 0 + B 0 1 * (A - B) 1 0) := by
    rw [Matrix.det_fin_two A, Matrix.det_fin_two B]
    simp only [Matrix.sub_apply]
    ring
  rw [hid]
  have h1 : ‖(A - B) 0 0 * A 1 1‖ ≤ ‖A - B‖ * ‖A‖ := by
    rw [norm_mul]
    exact mul_le_mul (l2_opNorm_entry_le_two (A - B) 0 0) (l2_opNorm_entry_le_two A 1 1)
      (norm_nonneg _) (norm_nonneg _)
  have h2 : ‖B 0 0 * (A - B) 1 1‖ ≤ ‖B‖ * ‖A - B‖ := by
    rw [norm_mul]
    exact mul_le_mul (l2_opNorm_entry_le_two B 0 0) (l2_opNorm_entry_le_two (A - B) 1 1)
      (norm_nonneg _) (norm_nonneg _)
  have h3 : ‖(A - B) 0 1 * A 1 0‖ ≤ ‖A - B‖ * ‖A‖ := by
    rw [norm_mul]
    exact mul_le_mul (l2_opNorm_entry_le_two (A - B) 0 1) (l2_opNorm_entry_le_two A 1 0)
      (norm_nonneg _) (norm_nonneg _)
  have h4 : ‖B 0 1 * (A - B) 1 0‖ ≤ ‖B‖ * ‖A - B‖ := by
    rw [norm_mul]
    exact mul_le_mul (l2_opNorm_entry_le_two B 0 1) (l2_opNorm_entry_le_two (A - B) 1 0)
      (norm_nonneg _) (norm_nonneg _)
  have h5 := norm_sub_le ((A - B) 0 0 * A 1 1 + B 0 0 * (A - B) 1 1)
    ((A - B) 0 1 * A 1 0 + B 0 1 * (A - B) 1 0)
  have h6 := norm_add_le ((A - B) 0 0 * A 1 1) (B 0 0 * (A - B) 1 1)
  have h7 := norm_add_le ((A - B) 0 1 * A 1 0) (B 0 1 * (A - B) 1 0)
  linarith

/-- Formalization note (line 272): for every wave number `k : ℝ` with `k ^ 2 ≠ 1`, the compiled
matrix `printedNavierStokesMatrix ε k` fails to approximate `slowHydroMatrix ε k` to order
`O(ε ^ 2)` in `L²` operator norm as `ε → 0⁺`. -/
theorem erratum_printedNavierStokesMatrix_false {k : ℝ} (hk : k ^ 2 ≠ 1) :
    ¬ ((fun ε ↦ slowHydroMatrix ε k - printedNavierStokesMatrix ε k) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2)) := by
  intro h
  have hdiff : (fun ε ↦ navierStokesMatrix ε k - printedNavierStokesMatrix ε k) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2) := by
    refine (h.sub (slowHydroMatrix_sub_navierStokesMatrix_isBigO k)).congr' ?_
      (Eventually.of_forall fun _ ↦ rfl)
    exact Eventually.of_forall fun ε ↦ sub_sub_sub_cancel_left _ _ _
  obtain ⟨C, hC⟩ := hdiff.bound
  have hentry : (fun ε : ℝ ↦ ((4 / 3 : ℝ) * (1 - k ^ 2)) * ε ^ 1) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC] with ε hε
    have h11 : (navierStokesMatrix ε k - printedNavierStokesMatrix ε k) 1 1 =
        ((((4 / 3 : ℝ) * (1 - k ^ 2)) * ε ^ 1 : ℝ) : ℂ) := by
      rw [Matrix.sub_apply, navierStokesMatrix_apply, printedNavierStokesMatrix_apply]
      push_cast
      ring
    have hle := (l2_opNorm_entry_le_two _ 1 1).trans hε
    rwa [h11, Complex.norm_real] at hle
  have hne : (4 / 3 : ℝ) * (1 - k ^ 2) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr hk.symm)
  exact not_const_mul_pow_isBigO_pow_succ hne 1 hentry

/-- Concrete wave-number witness (`k = 2`) refuting the `O(ε ^ 2)` operator-norm approximation of
`slowHydroMatrix ε 2` by `printedNavierStokesMatrix ε 2`. -/
theorem erratum_printedNavierStokesMatrix_k_two_false :
    ¬ ((fun ε ↦ slowHydroMatrix ε 2 - printedNavierStokesMatrix ε 2) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2)) :=
  erratum_printedNavierStokesMatrix_false (by norm_num)

/-- Propagator disproof (line 272) at wave number `k = 2` and time `t = 1`: the matrix-exponential
propagator of `printedNavierStokesMatrix ε 2` fails to approximate that of `slowHydroMatrix ε 2`
to order `O(ε ^ 2)` as `ε → 0⁺`, proved via `det (exp M) = exp (trace M)`. -/
theorem erratum_printedNavierStokes_det_exp_false :
    ¬ ((fun ε ↦ NormedSpace.exp ((1 : ℝ) • slowHydroMatrix ε 2) -
        NormedSpace.exp ((1 : ℝ) • printedNavierStokesMatrix ε 2)) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2)) := by
  intro h
  let E₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ε ↦ NormedSpace.exp ((1 : ℝ) • slowHydroMatrix ε 2)
  let E₂ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun ε ↦ NormedSpace.exp ((1 : ℝ) • printedNavierStokesMatrix ε 2)
  have hE1_bdd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ‖E₁ ε‖ ≤ Real.exp (‖eulerMatrix 2‖ + 216) := by
    intro ε hε
    have hsub : ‖slowHydroMatrix ε 2 - eulerMatrix 2‖ ≤ 216 := by
      have hent : ∀ i j : Fin 2, ‖(slowHydroMatrix ε 2 - eulerMatrix 2) i j‖ ≤ 108 := fun i j ↦ by
        have hb := slowHydroMatrix_sub_eulerMatrix_bound hε.1 hε.2.le 2 i j
        have hval : (108 / 25 : ℝ) * (|(2 : ℝ)| ^ 3 + (2 : ℝ) ^ 2) * ε ≤ 108 := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [hε.2]
        exact hb.trans hval
      simpa only [show (2 : ℝ) * 108 = 216 by norm_num] using
        l2_opNorm_le_two_mul_max _ (by norm_num : (0 : ℝ) ≤ 108) hent
    have hnorm : ‖(1 : ℝ) • slowHydroMatrix ε 2‖ ≤ ‖eulerMatrix 2‖ + 216 := by
      rw [one_smul]
      calc
        ‖slowHydroMatrix ε 2‖ = ‖eulerMatrix 2 + (slowHydroMatrix ε 2 - eulerMatrix 2)‖ := by
          congr 1; abel
        _ ≤ ‖eulerMatrix 2‖ + ‖slowHydroMatrix ε 2 - eulerMatrix 2‖ := norm_add_le _ _
        _ ≤ ‖eulerMatrix 2‖ + 216 := by linarith
    exact (norm_exp_matrix_le _).trans (Real.exp_le_exp.mpr hnorm)
  have hE2_bdd : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ‖E₂ ε‖ ≤ Real.exp 8 := by
    intro ε hε
    have hent : ∀ i j : Fin 2, ‖printedNavierStokesMatrix ε 2 i j‖ ≤ 4 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [printedNavierStokesMatrix_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one]
      · norm_num
      · rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one]
        norm_num
      · rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
        norm_num
      · rw [norm_neg, norm_mul, show ‖(4 / 3 : ℂ)‖ = (4 / 3 : ℝ) by norm_num,
          Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        linarith [hε.2]
    have hnorm : ‖(1 : ℝ) • printedNavierStokesMatrix ε 2‖ ≤ 8 := by
      rw [one_smul]
      simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using
        l2_opNorm_le_two_mul_max _ (by norm_num : (0 : ℝ) ≤ 4) hent
    exact (norm_exp_matrix_le _).trans (Real.exp_le_exp.mpr hnorm)
  obtain ⟨C, hC⟩ := h.bound
  let K : ℝ := 2 * (Real.exp (‖eulerMatrix 2‖ + 216) + Real.exp 8)
  have hlin_isBigO : (fun ε : ℝ ↦ Real.exp (-1) * ε ^ 1) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (K * C) ?_
    filter_upwards [hC, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 20)] with ε hεC hε20
    have hε0 : 0 < ε := hε20.1
    have hε1 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0, by linarith [hε20.2]⟩
    have hdet1 : (E₁ ε).det = ((Real.exp (4 * slowClosureA ε 2) : ℝ) : ℂ) := by
      dsimp only [E₁]
      rw [det_exp_smul_fin_two 1 (slowHydroMatrix ε 2), Matrix.trace_fin_two,
        slowHydroMatrix_apply, slowHydroMatrix_apply, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hdet2 : (E₂ ε).det = ((Real.exp (-(4 / 3 : ℝ) * ε) : ℝ) : ℂ) := by
      dsimp only [E₂]
      rw [det_exp_smul_fin_two 1 (printedNavierStokesMatrix ε 2), Matrix.trace_fin_two,
        printedNavierStokesMatrix_apply, printedNavierStokesMatrix_apply, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hA_err := slowClosureA_sub_neg_four_thirds_bound hε0 2
    have hA_ub : slowClosureA ε 2 ≤ -(4 / 3 : ℝ) * ε + (157968 / 625 : ℝ) * ε ^ 3 := by
      have hsub := (le_abs_self _).trans hA_err
      linarith [show (39492 / 625 : ℝ) * (2 : ℝ) ^ 2 * ε ^ 3 = (157968 / 625 : ℝ) * ε ^ 3 by ring]
    have hε3_le : (631872 / 625 : ℝ) * ε ^ 3 ≤ 3 * ε := by
      have hsq : ε ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [hε20.1, hε20.2]
      have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ (631872 / 625 : ℝ) * ε)
      linarith
    have hgap : ε ≤ -(4 / 3 : ℝ) * ε - 4 * slowClosureA ε 2 := by linarith
    have hA_lb : -1 ≤ 4 * slowClosureA ε 2 := by
      have habs := slowClosureA_abs_le hε0 2
      have hneg := (neg_le_abs _).trans habs
      linarith [hε20.2]
    have hexp_diff : Real.exp (-1) * ε ≤
        ‖(E₁ ε).det - (E₂ ε).det‖ := by
      rw [hdet1, hdet2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hconv := Real.add_one_le_exp (-(4 / 3 : ℝ) * ε - 4 * slowClosureA ε 2)
      have hpos_diff : Real.exp (4 * slowClosureA ε 2) *
          (-(4 / 3 : ℝ) * ε - 4 * slowClosureA ε 2) ≤
          Real.exp (-(4 / 3 : ℝ) * ε) - Real.exp (4 * slowClosureA ε 2) := by
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : -(4 / 3 : ℝ) * ε - 4 * slowClosureA ε 2 ≤
            Real.exp (-(4 / 3 : ℝ) * ε - 4 * slowClosureA ε 2) - 1)
          (Real.exp_pos (4 * slowClosureA ε 2)).le
        have hexp_id : Real.exp (4 * slowClosureA ε 2) *
            (Real.exp (-(4 / 3 : ℝ) * ε - 4 * slowClosureA ε 2) - 1) =
            Real.exp (-(4 / 3 : ℝ) * ε) - Real.exp (4 * slowClosureA ε 2) := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          congr 2
          ring
        rwa [hexp_id] at hmul
      calc
        Real.exp (-1) * ε
            ≤ Real.exp (4 * slowClosureA ε 2) *
                (-(4 / 3 : ℝ) * ε - 4 * slowClosureA ε 2) :=
              mul_le_mul (Real.exp_le_exp.mpr hA_lb) hgap hε0.le
                (Real.exp_pos (4 * slowClosureA ε 2)).le
        _ ≤ Real.exp (-(4 / 3 : ℝ) * ε) - Real.exp (4 * slowClosureA ε 2) := hpos_diff
        _ ≤ |Real.exp (4 * slowClosureA ε 2) - Real.exp (-(4 / 3 : ℝ) * ε)| := by
              rw [abs_sub_comm]
              exact le_abs_self _
    have hdet_ub : ‖(E₁ ε).det - (E₂ ε).det‖ ≤ K * ‖E₁ ε - E₂ ε‖ := by
      calc
        ‖(E₁ ε).det - (E₂ ε).det‖ ≤ 2 * (‖E₁ ε‖ + ‖E₂ ε‖) * ‖E₁ ε - E₂ ε‖ :=
          norm_det_sub_le (E₁ ε) (E₂ ε)
        _ ≤ K * ‖E₁ ε - E₂ ε‖ :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [K]; linarith [hE1_bdd ε hε1, hE2_bdd ε hε1]) (norm_nonneg _)
    have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos (-1)).le (pow_nonneg hε0.le 1)), pow_one]
    calc
      Real.exp (-1) * ε ≤ K * ‖E₁ ε - E₂ ε‖ := hexp_diff.trans hdet_ub
      _ ≤ K * (C * ‖ε ^ 2‖) := mul_le_mul_of_nonneg_left hεC hK_nn
      _ = K * C * ‖ε ^ 2‖ := by ring
  exact not_const_mul_pow_isBigO_pow_succ (Real.exp_pos (-1)).ne' 1 hlin_isBigO

/-- Trajectory corollary at `k = 2, t = 1`: there exists an initial state `w₀ : Fin 2 → ℂ` for
which the trajectory of `printedNavierStokesMatrix ε 2` fails to approximate that of
`slowHydroMatrix ε 2` to order `O(ε ^ 2)` as `ε → 0⁺`. -/
theorem erratum_printedNavierStokes_trajectory_false :
    ∃ w₀ : Fin 2 → ℂ,
      ¬ ((fun ε ↦ NormedSpace.exp ((1 : ℝ) • slowHydroMatrix ε 2) *ᵥ w₀ -
          NormedSpace.exp ((1 : ℝ) • printedNavierStokesMatrix ε 2) *ᵥ w₀) =O[𝓝[>] 0]
        (fun ε ↦ ε ^ 2)) := by
  by_contra h_all
  push Not at h_all
  obtain ⟨C₀, hC₀⟩ := (h_all (Pi.single 0 1)).bound
  obtain ⟨C₁, hC₁⟩ := (h_all (Pi.single 1 1)).bound
  have hmat : (fun ε ↦ NormedSpace.exp ((1 : ℝ) • slowHydroMatrix ε 2) -
      NormedSpace.exp ((1 : ℝ) • printedNavierStokesMatrix ε 2)) =O[𝓝[>] 0]
      (fun ε ↦ ε ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (2 * (max C₀ 0 + max C₁ 0)) ?_
    filter_upwards [hC₀, hC₁] with ε h0 h1
    let D := NormedSpace.exp ((1 : ℝ) • slowHydroMatrix ε 2) -
      NormedSpace.exp ((1 : ℝ) • printedNavierStokesMatrix ε 2)
    have hent : ∀ i j : Fin 2, ‖D i j‖ ≤ (max C₀ 0 + max C₁ 0) * ‖ε ^ 2‖ := fun i j ↦ by
      have hcol : ∀ m : Fin 2, (D *ᵥ Pi.single m 1) i = D i m := fun m ↦ by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single m]
        · simp
        · intro r hr; simp [Pi.single_eq_of_ne hr]
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rw [← hcol 0]
        calc
          ‖(D *ᵥ Pi.single 0 1) i‖ ≤ ‖D *ᵥ Pi.single 0 1‖ := norm_le_pi_norm _ i
          _ ≤ C₀ * ‖ε ^ 2‖ := by simpa only [D, Matrix.sub_mulVec] using h0
          _ ≤ (max C₀ 0 + max C₁ 0) * ‖ε ^ 2‖ :=
            mul_le_mul_of_nonneg_right
              (by linarith [le_max_left C₀ 0, le_max_right C₁ 0]) (norm_nonneg _)
      · rw [← hcol 1]
        calc
          ‖(D *ᵥ Pi.single 1 1) i‖ ≤ ‖D *ᵥ Pi.single 1 1‖ := norm_le_pi_norm _ i
          _ ≤ C₁ * ‖ε ^ 2‖ := by simpa only [D, Matrix.sub_mulVec] using h1
          _ ≤ (max C₀ 0 + max C₁ 0) * ‖ε ^ 2‖ :=
            mul_le_mul_of_nonneg_right
              (by linarith [le_max_right C₀ 0, le_max_left C₁ 0]) (norm_nonneg _)
    have hbd := l2_opNorm_le_two_mul_max D (by positivity) hent
    simpa only [D, mul_assoc] using hbd
  exact erratum_printedNavierStokes_det_exp_false hmat

/-- Repaired `O(ε ^ 2)` Navier--Stokes operator and trajectory approximations (lines 266--276)
using `navierStokesMatrix ε k` with `(2, 2)` entry `-(4 / 3) * ε * k ^ 2`. -/
theorem repaired_navierStokes_approximation (k : ℝ) {t : ℝ} (ht : 0 ≤ t) (w₀ : Fin 2 → ℂ) :
    ((fun ε ↦ slowHydroMatrix ε k - navierStokesMatrix ε k) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) ∧
    ((fun ε ↦ NormedSpace.exp (t • slowHydroMatrix ε k) *ᵥ w₀ -
      NormedSpace.exp (t • navierStokesMatrix ε k) *ᵥ w₀) =O[𝓝[>] 0] (fun ε ↦ ε ^ 2)) :=
  ⟨slowHydroMatrix_sub_navierStokesMatrix_isBigO k,
    slowHydro_navierStokes_trajectory_isBigO k ht w₀⟩

end PropagatorHelpers

end DiscrepancyTwo

/-! ### 3. Capillarity Coefficient `-5 / 3` vs `-3 / 10` in `\eqref{visccap}` (Line 321) -/

section DiscrepancyThree

/-- The literal viscosity-capillarity energy functional printed in `\eqref{visccap}` (Remark 3,
line 321), with capillary weight `-(5 / 3) k^2 B(k^2, ε)` in place of `-(3 / 10) k^2 B(k^2, ε)`. -/
def printedViscCapEnergy (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x : ℝ, (3 / 5 : ℝ) * gradSynthReal ε y₀ 0 t x ^ 2 +
    gradSynthReal ε y₀ 1 t x ^ 2) +
    ∫ k : ℝ, -(5 / 3 : ℝ) * k ^ 2 * slowClosureB ε k * ‖gradFreqFlow ε y₀ t k 0‖ ^ 2

/-- Definitional formula for `printedViscCapEnergy`. -/
theorem printedViscCapEnergy_def (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) :
    printedViscCapEnergy ε y₀ t =
      (1 / 2 : ℝ) * (∫ x : ℝ, (3 / 5 : ℝ) * gradSynthReal ε y₀ 0 t x ^ 2 +
        gradSynthReal ε y₀ 1 t x ^ 2) +
        ∫ k : ℝ, -(5 / 3 : ℝ) * k ^ 2 * slowClosureB ε k * ‖gradFreqFlow ε y₀ t k 0‖ ^ 2 := rfl

@[simp, grind =]
theorem printedViscCapEnergy_apply (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) :
    printedViscCapEnergy ε y₀ t =
      (1 / 2 : ℝ) * (∫ x : ℝ, (3 / 5 : ℝ) * gradSynthReal ε y₀ 0 t x ^ 2 +
        gradSynthReal ε y₀ 1 t x ^ 2) +
        ∫ k : ℝ, -(5 / 3 : ℝ) * k ^ 2 * slowClosureB ε k * ‖gradFreqFlow ε y₀ t k 0‖ ^ 2 := rfl

/-- Explicit initial spectral witness `slowCapInitialSpec` on `slowManifold 1 k` supported on the
annulus `1 ≤ |k| ≤ 2`, with `p̂₀(k) = 1` and `û₀(k) = i sgn(k)` on `1 ≤ |k| ≤ 2`. -/
def slowCapInitialSpec (k : ℝ) : Fin 3 → ℂ :=
  slowLift 1 k fun i : Fin 2 ↦
    match i with
    | 0 => if 1 ≤ |k| ∧ |k| ≤ 2 then 1 else 0
    | 1 => if 1 ≤ |k| ∧ |k| ≤ 2 then (if 0 ≤ k then Complex.I else -Complex.I) else 0

/-- Definitional formula for `slowCapInitialSpec`. -/
theorem slowCapInitialSpec_def (k : ℝ) :
    slowCapInitialSpec k = slowLift 1 k fun i : Fin 2 ↦
      match i with
      | 0 => if 1 ≤ |k| ∧ |k| ≤ 2 then 1 else 0
      | 1 => if 1 ≤ |k| ∧ |k| ≤ 2 then (if 0 ≤ k then Complex.I else -Complex.I) else 0 := rfl

@[simp, grind =]
theorem slowCapInitialSpec_apply (k : ℝ) (i : Fin 3) :
    slowCapInitialSpec k i = (slowLift 1 k fun j : Fin 2 ↦
      match j with
      | 0 => if 1 ≤ |k| ∧ |k| ≤ 2 then 1 else 0
      | 1 => if 1 ≤ |k| ∧ |k| ≤ 2 then (if 0 ≤ k then Complex.I else -Complex.I) else 0) i := rfl

section ViscCapCounterexample

open scoped Matrix.Norms.L2Operator

private lemma continuous_slowClosureB_err {ε : ℝ} (hε : 0 < ε) : Continuous (slowClosureB ε) := by
  rw [show slowClosureB ε = fun k : ℝ ↦ -4 / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2)
    from funext (slowClosureB_eq hε)]
  have hlam := continuous_lambdaDiff ε
  refine continuous_const.div ((continuous_const.mul (hlam.pow 2)).add
    (continuous_const.mul (continuous_pow 2))) fun k ↦ ?_
  have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero (lambdaDiff_ne_zero hε k)
  positivity

private lemma continuous_slowClosureA_err {ε : ℝ} (hε : 0 < ε) : Continuous (slowClosureA ε) := by
  rw [show slowClosureA ε = fun k : ℝ ↦ 4 * lambdaDiff ε k / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2)
    from funext (slowClosureA_eq hε)]
  have hlam := continuous_lambdaDiff ε
  refine (continuous_const.mul hlam).div ((continuous_const.mul (hlam.pow 2)).add
    (continuous_const.mul (continuous_pow 2))) fun k ↦ ?_
  have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero (lambdaDiff_ne_zero hε k)
  positivity

private lemma continuous_exp_gradMatrix_err (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ NormedSpace.exp (p.1 • gradMatrix ε p.2)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := .restrictScalars ℚ ℂ _
  have hM : Continuous (gradMatrix ε) := continuous_pi fun a ↦ continuous_pi fun b ↦ by
    fin_cases a <;> fin_cases b <;>
      simp only [gradMatrix_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
      fun_prop
  exact NormedSpace.exp_continuous.comp (continuous_fst.smul (hM.comp continuous_snd))

private lemma l2_opNorm_mulVec_pi3_err (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (i : Fin 3) : ‖(A *ᵥ v) i‖ ≤ Real.sqrt 3 * ‖A‖ * ‖v‖ := by
  have h3 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ ≤ Real.sqrt 3 * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
    calc
      ∑ j : Fin 3, ‖v j‖ ^ 2 ≤ ∑ _j : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
      _ = 3 * ‖v‖ ^ 2 := by simp
  calc
    ‖(A *ᵥ v) i‖ ≤ ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3))‖ :=
      PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3)) i
    _ ≤ ‖A‖ * (Real.sqrt 3 * ‖v‖) := (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)).trans
      (mul_le_mul_of_nonneg_left h3 (norm_nonneg A))
    _ = Real.sqrt 3 * ‖A‖ * ‖v‖ := by ring

private lemma aestronglyMeasurable_gradFreqFlow_err {ε : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (s : ℝ) (i : Fin 3) :
    AEStronglyMeasurable (fun k : ℝ ↦ gradFreqFlow ε y₀ s k i) volume := by
  have hcont : Continuous (fun k : ℝ ↦ NormedSpace.exp (s • gradMatrix ε k)) :=
    (continuous_exp_gradMatrix_err ε).comp (continuous_const.prodMk continuous_id)
  rw [show (fun k : ℝ ↦ gradFreqFlow ε y₀ s k i) = fun k : ℝ ↦ ∑ j : Fin 3,
      NormedSpace.exp (s • gradMatrix ε k) i j * y₀ k j from funext fun k ↦ by
        rw [gradFreqFlow_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hcont)).aestronglyMeasurable.mul
      ((continuous_apply j).comp_aestronglyMeasurable hy₂.aestronglyMeasurable)

private lemma hasDerivAt_norm_sq_err {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r ↦ ‖f r‖ ^ 2) (2 * ((f s).re * f'.re + (f s).im * f'.im)) s := by
  have hadd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf)).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf))
  rw [show (fun r ↦ ‖f r‖ ^ 2) = (⇑Complex.reCLM ∘ f) * (⇑Complex.reCLM ∘ f) +
      (⇑Complex.imCLM ∘ f) * (⇑Complex.imCLM ∘ f) from funext fun r ↦ by
        simp [Function.comp_def, Complex.sq_norm, Complex.normSq_apply]]
  refine hadd.congr_deriv ?_
  simp
  ring

/-- Exact time derivative of `printedViscCapEnergy ε y₀` on `slowManifold ε k`: because `-5 / 3`
differs from `-3 / 10` by `-41 / 30`, the time derivative equals `viscCapDissipation ε y₀ t` plus
`(-41 / 30)` times the capillary cross-power integral. -/
theorem printedViscCapEnergy_hasDerivAt {ε R : ℝ} (hε : 0 < ε) {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = star (y₀ k i))
    (hy_slow : ∀ k : ℝ, k ≠ 0 → y₀ k ∈ slowManifold ε k) (t : ℝ) :
    HasDerivAt (printedViscCapEnergy ε y₀)
      (viscCapDissipation ε y₀ t + (-41 / 30 : ℝ) *
        ∫ k : ℝ, k ^ 2 * slowClosureB ε k * ((10 / 3 : ℝ) * k *
          ((gradFreqFlow ε y₀ t k 0).re * (gradFreqFlow ε y₀ t k 1).im -
            (gradFreqFlow ε y₀ t k 0).im * (gradFreqFlow ε y₀ t k 1).re))) t := by
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hy_supp' : ∀ k : ℝ, R' < |k| → y₀ k = 0 :=
    fun k hk ↦ hy_supp k (lt_of_le_of_lt (le_max_left R 0) hk)
  let G : ℝ → ℝ → ℝ := fun s k ↦ k ^ 2 * slowClosureB ε k * ‖gradFreqFlow ε y₀ s k 0‖ ^ 2
  let G' : ℝ → ℝ → ℝ := fun s k ↦ k ^ 2 * slowClosureB ε k * ((10 / 3 : ℝ) * k *
    ((gradFreqFlow ε y₀ s k 0).re * (gradFreqFlow ε y₀ s k 1).im -
      (gradFreqFlow ε y₀ s k 0).im * (gradFreqFlow ε y₀ s k 1).re))
  have hG_int : ∀ s : ℝ, Integrable (G s) volume := fun s ↦ by
    obtain ⟨Ce, hCe⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
      ((continuous_exp_gradMatrix_err ε).comp
        (continuous_const.prodMk continuous_id : Continuous fun k : ℝ ↦ (s, k))).continuousOn
    have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans (hCe 0 ⟨by linarith, hR'⟩)
    have hmeas : AEStronglyMeasurable (G s) volume :=
      ((continuous_pow 2).mul (continuous_slowClosureB_err hε)).aestronglyMeasurable.mul
        ((aestronglyMeasurable_gradFreqFlow_err (ε := ε) hy₂ s 0).norm.pow 2)
    refine (((memLp_two_iff_integrable_sq_norm hy₂.aestronglyMeasurable).mp hy₂).const_mul
      (R' ^ 2 * ((108 / 25 : ℝ) * ε ^ 2) * (Real.sqrt 3 * Ce) ^ 2)).mono' hmeas
      (.of_forall fun k ↦ ?_)
    dsimp only [G]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg k), Real.norm_eq_abs,
      Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hk : |k| ≤ R'
    · have hk2 : k ^ 2 ≤ R' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg k) hk 2
      have hB := slowClosureB_abs_le hε k
      have hpi : ‖gradFreqFlow ε y₀ s k 0‖ ≤ Real.sqrt 3 * Ce * ‖y₀ k‖ := by
        rw [gradFreqFlow_apply]
        exact (l2_opNorm_mulVec_pi3_err _ _ 0).trans (by gcongr; exact hCe k (abs_le.mp hk))
      calc
        k ^ 2 * |slowClosureB ε k| * ‖gradFreqFlow ε y₀ s k 0‖ ^ 2
            ≤ (R' ^ 2 * ((108 / 25 : ℝ) * ε ^ 2)) * (Real.sqrt 3 * Ce * ‖y₀ k‖) ^ 2 :=
              mul_le_mul (mul_le_mul hk2 hB (abs_nonneg _) (sq_nonneg R'))
                (pow_le_pow_left₀ (norm_nonneg _) hpi 2) (sq_nonneg _) (by positivity)
        _ = R' ^ 2 * ((108 / 25 : ℝ) * ε ^ 2) * (Real.sqrt 3 * Ce) ^ 2 * ‖y₀ k‖ ^ 2 := by ring
    · rw [gradFreqFlow_eq_zero_of_lt_abs hy_supp' (lt_of_not_ge hk), Pi.zero_apply, norm_zero,
        zero_pow two_ne_zero, mul_zero]
      positivity
  have hG'_meas : AEStronglyMeasurable (G' t) volume := by
    have hm0 := aestronglyMeasurable_gradFreqFlow_err (ε := ε) hy₂ t 0
    have hm1 := aestronglyMeasurable_gradFreqFlow_err (ε := ε) hy₂ t 1
    have hre0 := Complex.continuous_re.comp_aestronglyMeasurable hm0
    have him0 := Complex.continuous_im.comp_aestronglyMeasurable hm0
    have hre1 := Complex.continuous_re.comp_aestronglyMeasurable hm1
    have him1 := Complex.continuous_im.comp_aestronglyMeasurable hm1
    exact ((continuous_pow 2).mul (continuous_slowClosureB_err hε)).aestronglyMeasurable.mul
      ((continuous_const.mul continuous_id).aestronglyMeasurable.mul
        ((hre0.mul him1).sub (him0.mul hre1)))
  obtain ⟨Ce, hCe⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    (isCompact_Icc (a := -R') (b := R'))).exists_bound_of_continuousOn
    (continuous_exp_gradMatrix_err ε).continuousOn
  have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans
    (hCe (t, 0) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hR'⟩⟩)
  let Cdom : ℝ := R' ^ 3 * ((108 / 25 : ℝ) * ε ^ 2) * (20 / 3 : ℝ) * (Real.sqrt 3 * Ce) ^ 2
  have hB_dom : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (t - 1) (t + 1),
      ‖G' s k‖ ≤ Cdom * ‖y₀ k‖ ^ 2 := .of_forall fun k s hs ↦ by
    dsimp only [G']
    by_cases hk : |k| ≤ R'
    · have hk2 : k ^ 2 ≤ R' ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg k) hk 2
      have hp_le : ‖gradFreqFlow ε y₀ s k 0‖ ≤ Real.sqrt 3 * Ce * ‖y₀ k‖ := by
        rw [gradFreqFlow_apply]
        exact (l2_opNorm_mulVec_pi3_err _ _ 0).trans
          (by gcongr; exact hCe (s, k) ⟨hs, abs_le.mp hk⟩)
      have hu_le : ‖gradFreqFlow ε y₀ s k 1‖ ≤ Real.sqrt 3 * Ce * ‖y₀ k‖ := by
        rw [gradFreqFlow_apply]
        exact (l2_opNorm_mulVec_pi3_err _ _ 1).trans
          (by gcongr; exact hCe (s, k) ⟨hs, abs_le.mp hk⟩)
      let p := gradFreqFlow ε y₀ s k 0
      let u := gradFreqFlow ε y₀ s k 1
      have hcross : |p.re * u.im - p.im * u.re| ≤ 2 * (Real.sqrt 3 * Ce * ‖y₀ k‖) ^ 2 := by
        have h1 : |p.re * u.im - p.im * u.re| ≤ ‖p‖ * ‖u‖ + ‖p‖ * ‖u‖ := by
          calc
            |p.re * u.im - p.im * u.re| ≤ |p.re * u.im| + |p.im * u.re| := abs_sub _ _
            _ = |p.re| * |u.im| + |p.im| * |u.re| := by rw [abs_mul, abs_mul]
            _ ≤ ‖p‖ * ‖u‖ + ‖p‖ * ‖u‖ := add_le_add
                (mul_le_mul (Complex.abs_re_le_norm p) (Complex.abs_im_le_norm u)
                  (abs_nonneg _) (norm_nonneg _))
                (mul_le_mul (Complex.abs_im_le_norm p) (Complex.abs_re_le_norm u)
                  (abs_nonneg _) (norm_nonneg _))
        have h2 : ‖p‖ * ‖u‖ ≤ (Real.sqrt 3 * Ce * ‖y₀ k‖) ^ 2 := by
          rw [sq]
          exact mul_le_mul hp_le hu_le (norm_nonneg _) (by positivity)
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg k),
        abs_of_pos (by norm_num : (0 : ℝ) < 10 / 3)]
      have hw : k ^ 2 * |slowClosureB ε k| * ((10 / 3 : ℝ) * |k|) ≤
          R' ^ 3 * ((108 / 25 : ℝ) * ε ^ 2) * (10 / 3 : ℝ) := by
        have hB := slowClosureB_abs_le hε k
        have h12 : k ^ 2 * |slowClosureB ε k| ≤ R' ^ 2 * ((108 / 25 : ℝ) * ε ^ 2) :=
          mul_le_mul hk2 hB (abs_nonneg _) (sq_nonneg R')
        calc
          k ^ 2 * |slowClosureB ε k| * ((10 / 3 : ℝ) * |k|)
              ≤ (R' ^ 2 * ((108 / 25 : ℝ) * ε ^ 2)) * ((10 / 3 : ℝ) * R') :=
                mul_le_mul h12 (mul_le_mul_of_nonneg_left hk (by norm_num))
                  (by positivity) (by positivity)
          _ = R' ^ 3 * ((108 / 25 : ℝ) * ε ^ 2) * (10 / 3 : ℝ) := by ring
      calc
        k ^ 2 * |slowClosureB ε k| * ((10 / 3 : ℝ) * |k| * |p.re * u.im - p.im * u.re|)
            = (k ^ 2 * |slowClosureB ε k| * ((10 / 3 : ℝ) * |k|)) *
                |p.re * u.im - p.im * u.re| := by ring
        _ ≤ (R' ^ 3 * ((108 / 25 : ℝ) * ε ^ 2) * (10 / 3 : ℝ)) *
              (2 * (Real.sqrt 3 * Ce * ‖y₀ k‖) ^ 2) :=
              mul_le_mul hw hcross (abs_nonneg _) (by positivity)
        _ = Cdom * ‖y₀ k‖ ^ 2 := by dsimp only [Cdom]; ring
    · rw [gradFreqFlow_eq_zero_of_lt_abs hy_supp' (lt_of_not_ge hk)]
      simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im, mul_zero, sub_self, norm_zero]
      dsimp only [Cdom]
      positivity
  have hG_diff : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (t - 1) (t + 1),
      HasDerivAt (G · k) (G' s k) s := .of_forall fun k s _ ↦ by
    have hode := gradFreqFlow_isGradFreqODESolution ε y₀ k s
    have hp : HasDerivAt (fun r ↦ gradFreqFlow ε y₀ r k 0)
        (-((5 / 3 : ℝ) : ℂ) * Complex.I * (k : ℂ) * gradFreqFlow ε y₀ s k 1) s :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0 :
        (Fin 3 → ℂ) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt s hode).congr_deriv <| by
          change (gradMatrix ε k *ᵥ gradFreqFlow ε y₀ s k) 0 = _
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          simp [gradMatrix_apply]
    refine ((hasDerivAt_norm_sq_err hp).const_mul (k ^ 2 * slowClosureB ε k)).congr_deriv ?_
    dsimp only [G']
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcap_deriv : HasDerivAt (fun s ↦ ∫ k : ℝ, G s k) (∫ k : ℝ, G' t k) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (by linarith) (by linarith))
      (.of_forall fun s ↦ (hG_int s).aestronglyMeasurable) (hG_int t) hG'_meas hB_dom
      (((memLp_two_iff_integrable_sq_norm hy₂.aestronglyMeasurable).mp hy₂).const_mul Cdom)
      hG_diff).2
  have hfun_eq : printedViscCapEnergy ε y₀ =
      fun s ↦ viscCapEnergy ε y₀ s + (-41 / 30 : ℝ) * ∫ k : ℝ, G s k := by
    ext s
    have h1 : ∫ k : ℝ, -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k *
        ‖gradFreqFlow ε y₀ s k 0‖ ^ 2 = -(3 / 10 : ℝ) * ∫ k : ℝ, G s k := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun k ↦ by dsimp only [G]; ring)
    have h2 : ∫ k : ℝ, -(5 / 3 : ℝ) * k ^ 2 * slowClosureB ε k *
        ‖gradFreqFlow ε y₀ s k 0‖ ^ 2 = -(5 / 3 : ℝ) * ∫ k : ℝ, G s k := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun k ↦ by dsimp only [G]; ring)
    rw [printedViscCapEnergy_def, viscCapEnergy_def, h1, h2]
    ring
  rw [hfun_eq]
  exact (viscCap_hasDerivAt hε hy₂ hy_supp hy_conj hy_slow t).add
    (hcap_deriv.const_mul (-41 / 30 : ℝ))

private lemma slowCapInitialSpec_supp : ∀ k : ℝ, 2 < |k| → slowCapInitialSpec k = 0 := by
  intro k hk
  have hnot : ¬ (1 ≤ |k| ∧ |k| ≤ 2) := fun h ↦ not_lt_of_ge h.2 hk
  ext i
  rw [slowCapInitialSpec_apply]
  fin_cases i <;> simp [slowLift_apply, hnot]

private lemma slowCapInitialSpec_conj_symm :
    ∀ k : ℝ, ∀ i : Fin 3, slowCapInitialSpec (-k) i = star (slowCapInitialSpec k i) := by
  intro k i
  have hp_conj : (if 1 ≤ |-k| ∧ |-k| ≤ 2 then (1 : ℂ) else 0) =
      star (if 1 ≤ |k| ∧ |k| ≤ 2 then (1 : ℂ) else 0) := by
    rw [abs_neg]
    split_ifs <;> simp
  have hu_conj : (if 1 ≤ |-k| ∧ |-k| ≤ 2 then (if 0 ≤ -k then Complex.I else -Complex.I) else 0) =
      star (if 1 ≤ |k| ∧ |k| ≤ 2 then (if 0 ≤ k then Complex.I else -Complex.I) else 0) := by
    rw [abs_neg]
    by_cases hk : 1 ≤ |k| ∧ |k| ≤ 2
    · have hk0 : k ≠ 0 := fun h0 ↦ by subst h0; norm_num at hk
      rw [ite_eq_left hk, ite_eq_left hk]
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · rw [ite_eq_left (by linarith : 0 ≤ -k), ite_eq_right (not_le_of_gt hneg)]
        simp
      · rw [ite_eq_right (by linarith : ¬ 0 ≤ -k), ite_eq_left hpos.le]
        simp
    · rw [ite_eq_right hk, ite_eq_right hk, star_zero]
  fin_cases i
  · simpa only [slowCapInitialSpec_apply, slowLift_apply] using hp_conj
  · simpa only [slowCapInitialSpec_apply, slowLift_apply] using hu_conj
  · simp only [slowCapInitialSpec_apply, slowLift_apply, slowClosureA_neg_k, slowClosureB_neg_k,
      hp_conj, hu_conj, Complex.ofReal_neg, star_sub, star_mul, star_pow, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal]
    ring

private lemma slowCapInitialSpec_memLp : MemLp slowCapInitialSpec 2 volume := by
  have hp_meas : Measurable (fun k : ℝ ↦ if 1 ≤ |k| ∧ |k| ≤ 2 then (1 : ℂ) else 0) :=
    Measurable.ite ((measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const))
      measurable_const measurable_const
  have hu_meas : Measurable (fun k : ℝ ↦
      if 1 ≤ |k| ∧ |k| ≤ 2 then (if 0 ≤ k then Complex.I else -Complex.I) else 0) :=
    Measurable.ite ((measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const))
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        measurable_const measurable_const) measurable_const
  have hmeas : AEStronglyMeasurable slowCapInitialSpec volume := by
    rw [aestronglyMeasurable_iff_aemeasurable, aemeasurable_pi_iff]
    intro i
    fin_cases i
    · simpa only [slowCapInitialSpec_apply, slowLift_apply] using hp_meas.aemeasurable
    · simpa only [slowCapInitialSpec_apply, slowLift_apply] using hu_meas.aemeasurable
    · have hA : Measurable (fun k : ℝ ↦ (slowClosureA 1 k : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (continuous_slowClosureA_err zero_lt_one).measurable
      have hB : Measurable (fun k : ℝ ↦ (slowClosureB 1 k : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (continuous_slowClosureB_err zero_lt_one).measurable
      have h2 : Measurable (fun k : ℝ ↦
          Complex.I * (k : ℂ) * (slowClosureA 1 k : ℂ) *
            (if 1 ≤ |k| ∧ |k| ≤ 2 then (if 0 ≤ k then Complex.I else -Complex.I) else 0) -
          (k : ℂ) ^ 2 * (slowClosureB 1 k : ℂ) *
            (if 1 ≤ |k| ∧ |k| ≤ 2 then (1 : ℂ) else 0)) :=
        (((measurable_const.mul Complex.continuous_ofReal.measurable).mul hA).mul hu_meas).sub
          (((Complex.continuous_ofReal.measurable.pow_const 2).mul hB).mul hp_meas)
      simpa only [slowCapInitialSpec_apply, slowLift_apply] using h2.aemeasurable
  refine memLp_two_of_bdd_of_vanish (R := 2) (C := 30) hmeas (fun k ↦ ?_) slowCapInitialSpec_supp
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  by_cases hk : 1 ≤ |k| ∧ |k| ≤ 2
  · fin_cases i
    · simp only [slowCapInitialSpec_apply, slowLift_apply, ite_eq_left hk, norm_one]
      norm_num
    · simp only [slowCapInitialSpec_apply, slowLift_apply, ite_eq_left hk]
      split_ifs <;> simp
    · simp only [slowCapInitialSpec_apply, slowLift_apply, ite_eq_left hk, mul_one]
      have hA := slowClosureA_abs_le zero_lt_one k
      have hB := slowClosureB_abs_le zero_lt_one k
      have hu1 : ‖if 0 ≤ k then Complex.I else -Complex.I‖ = 1 := by split_ifs <;> simp
      have hsub := norm_sub_le
        (Complex.I * (k : ℂ) * (slowClosureA 1 k : ℂ) *
          (if 0 ≤ k then Complex.I else -Complex.I))
        ((k : ℂ) ^ 2 * (slowClosureB 1 k : ℂ))
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, hu1, mul_one,
        norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hsub
      have hk2 : |k| ^ 2 ≤ 4 := by nlinarith [hk.1, hk.2]
      have hterm1 : |k| * |slowClosureA 1 k| ≤ 2 * (108 / 25 : ℝ) :=
        mul_le_mul hk.2 (by simpa using hA) (abs_nonneg _) (by norm_num)
      have hterm2 : |k| ^ 2 * |slowClosureB 1 k| ≤ 4 * (108 / 25 : ℝ) :=
        mul_le_mul hk2 (by simpa using hB) (abs_nonneg _) (by norm_num)
      linarith
  · fin_cases i <;> simp [slowCapInitialSpec_apply, slowLift_apply, hk]

/-- Concrete witness refutation for `\eqref{visccap}` (Remark 3, line 321) on `slowCapInitialSpec`:
`slowCapInitialSpec` synthesizes a smooth (`C^∞`), `2`-band-limited classical solution of
`IsGradPDESolution 1` on `slowManifold 1 k` whose `viscCapEnergy` satisfies the balance law at
`t = 0`, whereas `printedViscCapEnergy` has a strictly larger derivative at `t = 0`. -/
theorem erratum_viscCap_slowCapInitialSpec_false :
    MemLp slowCapInitialSpec 2 volume ∧
    (∀ k : ℝ, 2 < |k| → slowCapInitialSpec k = 0) ∧
    (∀ k : ℝ, ∀ i : Fin 3, slowCapInitialSpec (-k) i = star (slowCapInitialSpec k i)) ∧
    (∀ k : ℝ, k ≠ 0 → slowCapInitialSpec k ∈ slowManifold 1 k) ∧
    IsGradPDESolution 1 (gradSynthReal 1 slowCapInitialSpec 0)
      (gradSynthReal 1 slowCapInitialSpec 1) (gradSynthReal 1 slowCapInitialSpec 2) ∧
    (∀ i : Fin 3, ∀ t : ℝ,
      MeasureTheory.IsRealBandLimited 2 (gradSynthReal 1 slowCapInitialSpec i t)) ∧
    (∀ i : Fin 3, ∀ t : ℝ, ∀ m : ℕ, ContDiff ℝ m (gradSynthReal 1 slowCapInitialSpec i t)) ∧
    HasDerivAt (viscCapEnergy 1 slowCapInitialSpec)
      (viscCapDissipation 1 slowCapInitialSpec 0) 0 ∧
    ¬ HasDerivAt (printedViscCapEnergy 1 slowCapInitialSpec)
      (viscCapDissipation 1 slowCapInitialSpec 0) 0 := by
  have hy₂ := slowCapInitialSpec_memLp
  have hy_supp := slowCapInitialSpec_supp
  have hy_conj := slowCapInitialSpec_conj_symm
  have hy_conj' : ∀ k : ℝ, ∀ i : Fin 3,
      slowCapInitialSpec (-k) i = starRingEnd ℂ (slowCapInitialSpec k i) :=
    fun k i ↦ by rw [← Complex.star_def]; exact hy_conj k i
  have hy_slow : ∀ k : ℝ, k ≠ 0 → slowCapInitialSpec k ∈ slowManifold 1 k :=
    fun k hk ↦ slowLift_mem_slowManifold zero_lt_one hk _
  refine ⟨hy₂, hy_supp, hy_conj, hy_slow,
    isGradPDESolution_gradSynthReal_of_memLp hy₂ hy_supp hy_conj',
    fun i t ↦ isRealBandLimited_gradSynthReal (by norm_num) hy₂ hy_supp hy_conj' i t,
    fun i t m ↦ contDiff_gradSynthReal (by norm_num) hy₂ hy_supp hy_conj' i t m,
    viscCap_hasDerivAt zero_lt_one hy₂ hy_supp hy_conj hy_slow 0, ?_⟩
  intro hprint
  have htrue := printedViscCapEnergy_hasDerivAt zero_lt_one hy₂ hy_supp hy_conj hy_slow 0
  have heq := htrue.unique hprint
  let g₀ : ℝ → ℝ := fun k ↦ k ^ 2 * slowClosureB 1 k * ((10 / 3 : ℝ) * k *
    ((gradFreqFlow 1 slowCapInitialSpec 0 k 0).re *
      (gradFreqFlow 1 slowCapInitialSpec 0 k 1).im -
    (gradFreqFlow 1 slowCapInitialSpec 0 k 0).im *
      (gradFreqFlow 1 slowCapInitialSpec 0 k 1).re))
  have hg₀_eq : ∀ k : ℝ, g₀ k =
      if 1 ≤ |k| ∧ |k| ≤ 2 then k ^ 2 * slowClosureB 1 k * ((10 / 3 : ℝ) * |k|) else 0 := by
    intro k
    dsimp only [g₀]
    rw [gradFreqFlow_zero, slowCapInitialSpec_apply, slowCapInitialSpec_apply,
      slowLift_apply, slowLift_apply]
    by_cases hk : 1 ≤ |k| ∧ |k| ≤ 2
    · rw [ite_eq_left hk, ite_eq_left hk, ite_eq_left hk]
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [ite_eq_left hk0, abs_of_nonneg hk0]
        simp
      · rw [ite_eq_right (not_le_of_gt hk0), abs_of_neg hk0]
        simp only [Complex.one_re, Complex.one_im, Complex.neg_im, Complex.I_im,
          Complex.neg_re, Complex.I_re]
        ring
    · rw [ite_eq_right hk, ite_eq_right hk, ite_eq_right hk]
      simp
  have hg₀_int : Integrable g₀ volume := by
    have hcont : Continuous (fun k : ℝ ↦ k ^ 2 * slowClosureB 1 k * ((10 / 3 : ℝ) * |k|)) :=
      ((continuous_pow 2).mul (continuous_slowClosureB_err zero_lt_one)).mul
        (continuous_const.mul continuous_abs)
    let S : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
    have hS_meas : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
    have hind : g₀ = S.indicator (fun k ↦ k ^ 2 * slowClosureB 1 k * ((10 / 3 : ℝ) * |k|)) := by
      ext k
      rw [hg₀_eq k]
      by_cases hmem : k ∈ S
      · rw [Set.indicator_of_mem hmem, ite_eq_left]
        rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
        · rw [abs_of_nonneg (by linarith)]; exact ⟨ha, hb⟩
      · rw [Set.indicator_of_notMem hmem, ite_eq_right]
        intro ⟨hl, hu⟩
        apply hmem
        rcases le_or_gt 0 k with hk0 | hk0
        · rw [abs_of_nonneg hk0] at hl hu; exact Or.inr ⟨hl, hu⟩
        · rw [abs_of_neg hk0] at hl hu; exact Or.inl ⟨by linarith, by linarith⟩
    rw [hind]
    exact hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.union isCompact_Icc) |>.integrable_indicator hS_meas
  have hdCap_neg : ∫ k : ℝ, g₀ k < 0 := by
    let u_ind : ℝ → ℝ := (Set.Icc (1 : ℝ) 2).indicator (fun _ ↦ (-40 / 69 : ℝ))
    have hu_int : Integrable u_ind volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hpt : ∀ k : ℝ, g₀ k ≤ u_ind k := by
      intro k
      rw [hg₀_eq k]
      dsimp only [u_ind]
      by_cases hkI : k ∈ Set.Icc (1 : ℝ) 2
      · have hk_abs : 1 ≤ |k| ∧ |k| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [hkI.1])]
          exact hkI
        rw [ite_eq_left hk_abs, Set.indicator_of_mem hkI, abs_of_nonneg (by linarith [hkI.1])]
        have hlam_lb : -1 ≤ lambdaDiff 1 k := by
          have hk0 : k ≠ 0 := by linarith [hkI.1]
          simpa using (neg_inv_lt_lambdaDiff zero_lt_one hk0).le
        have hlam_neg : lambdaDiff 1 k < 0 := lambdaDiff_neg zero_lt_one k
        have hlam_sq : lambdaDiff 1 k ^ 2 ≤ 1 := by nlinarith
        have hD_pos : 0 < 3 * lambdaDiff 1 k ^ 2 + 5 * k ^ 2 := by nlinarith [hkI.1]
        have hD_ub : 3 * lambdaDiff 1 k ^ 2 + 5 * k ^ 2 ≤ 23 := by nlinarith [hkI.1, hkI.2]
        have hB_ub : slowClosureB 1 k ≤ -4 / 23 := by
          rw [slowClosureB_eq zero_lt_one k]
          have hdiv : (4 : ℝ) / 23 ≤ 4 / (3 * lambdaDiff 1 k ^ 2 + 5 * k ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hD_pos hD_ub
          linarith [show -4 / (3 * lambdaDiff 1 k ^ 2 + 5 * k ^ 2) =
            -(4 / (3 * lambdaDiff 1 k ^ 2 + 5 * k ^ 2)) by ring]
        have hpos_fac : (10 / 3 : ℝ) ≤ k ^ 2 * ((10 / 3 : ℝ) * k) := by nlinarith [hkI.1]
        calc
          k ^ 2 * slowClosureB 1 k * ((10 / 3 : ℝ) * k)
              = (k ^ 2 * ((10 / 3 : ℝ) * k)) * slowClosureB 1 k := by ring
          _ ≤ (k ^ 2 * ((10 / 3 : ℝ) * k)) * (-4 / 23 : ℝ) :=
              mul_le_mul_of_nonneg_left hB_ub (by linarith)
          _ ≤ (10 / 3 : ℝ) * (-4 / 23 : ℝ) :=
              mul_le_mul_of_nonpos_right hpos_fac (by norm_num)
          _ = -40 / 69 := by norm_num
      · rw [Set.indicator_of_notMem hkI]
        split_ifs with hk_abs
        · have hB_neg := slowClosureB_neg zero_lt_one k
          exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hB_neg.le) (by positivity)
        · exact le_rfl
    have hle := integral_mono hg₀_int hu_int hpt
    have hu_val : ∫ k : ℝ, u_ind k = -40 / 69 := by
      dsimp only [u_ind]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith
  have hdCap_zero : (-41 / 30 : ℝ) * ∫ k : ℝ, g₀ k = 0 := by
    change viscCapDissipation 1 slowCapInitialSpec 0 + (-41 / 30 : ℝ) * ∫ k : ℝ, g₀ k =
      viscCapDissipation 1 slowCapInitialSpec 0 at heq
    linarith
  nlinarith

/-- Existential disproof of `\eqref{visccap}` with the printed `-5 / 3` capillarity coefficient
(Remark 3, line 321): there exists a compactly supported Hermitian `L²` slow-manifold profile `yS₀`
synthesizing a smooth (`C^∞`), `2`-band-limited classical solution of `IsGradPDESolution 1` on
which `viscCapEnergy` has time derivative `viscCapDissipation` at `t = 0`, whereas
`printedViscCapEnergy` does not. -/
theorem erratum_viscCap_printed_coeff_false :
    ∃ yS₀ : ℝ → Fin 3 → ℂ,
      MemLp yS₀ 2 volume ∧
      (∀ k : ℝ, 2 < |k| → yS₀ k = 0) ∧
      (∀ k : ℝ, ∀ i : Fin 3, yS₀ (-k) i = star (yS₀ k i)) ∧
      (∀ k : ℝ, k ≠ 0 → yS₀ k ∈ slowManifold 1 k) ∧
      IsGradPDESolution 1 (gradSynthReal 1 yS₀ 0)
        (gradSynthReal 1 yS₀ 1) (gradSynthReal 1 yS₀ 2) ∧
      (∀ i : Fin 3, ∀ t : ℝ, MeasureTheory.IsRealBandLimited 2 (gradSynthReal 1 yS₀ i t)) ∧
      (∀ i : Fin 3, ∀ t : ℝ, ∀ m : ℕ, ContDiff ℝ m (gradSynthReal 1 yS₀ i t)) ∧
      HasDerivAt (viscCapEnergy 1 yS₀) (viscCapDissipation 1 yS₀ 0) 0 ∧
      ¬ HasDerivAt (printedViscCapEnergy 1 yS₀) (viscCapDissipation 1 yS₀ 0) 0 :=
  ⟨slowCapInitialSpec, erratum_viscCap_slowCapInitialSpec_false⟩

end ViscCapCounterexample

/-- Repaired viscosity-capillarity energy balance `\eqref{visccap}` (Remark 3, line 321) with
capillarity coefficient `-3 / 10`: for any `0 < ε` and compactly supported Hermitian `L²` initial
profile `y₀` lying in `slowManifold ε k` for all `k ≠ 0`, `viscCapEnergy ε y₀` has time derivative
`viscCapDissipation ε y₀ t`. -/
theorem repaired_viscCap_hasDerivAt {ε R : ℝ} (hε : 0 < ε) {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = star (y₀ k i))
    (hy_slow : ∀ k : ℝ, k ≠ 0 → y₀ k ∈ slowManifold ε k) (t : ℝ) :
    HasDerivAt (viscCapEnergy ε y₀) (viscCapDissipation ε y₀ t) t :=
  viscCap_hasDerivAt hε hy₂ hy_supp hy_conj hy_slow t

end DiscrepancyThree

end Papers.arxiv_2508_17370

end
