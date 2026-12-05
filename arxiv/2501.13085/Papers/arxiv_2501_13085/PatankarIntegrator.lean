module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Cacace, Alessio Oliviero, Mario
   Pezzella, "Modified Patankar Semi-Lagrangian Scheme for the Optimal Control of
   Production-Destruction Systems", arXiv:2501.13085v1, https://arxiv.org/abs/2501.13085v1, DOI:
   https://doi.org/10.1007/s10915-025-03167-7. Original paper copyright (c) 2025-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.PatankarBellman
public import Papers.arxiv_2501_13085.EnzymeReaction
public import Papers.arxiv_2501_13085.EpidemicSIRD

/-!
# Modified Patankar–Euler Integrator, MPSL Scheme, and Optimal Reconstruction

Formalizes Section 3 (lines 397–508) and Section 4 discrete trajectory–control invariants of
S. Cacace, A. Oliviero, and M. Pezzella, *"Modified Patankar Semi-Lagrangian Scheme for the
Optimal Control of Production-Destruction Systems"* (`arXiv:2501.13085v1`), in
`namespace Papers.arxiv_2501_13085` under standard Lean axioms.

## Main declarations

- MPE foot & invariance: `invariantSubsimplex_eq_subsimplex`, `omegaZeroBox_eq_omegaBox`,
  `cpdsPatankarMatrix`, `cpdsPatankarMatrix_eq_paper_formula`, `cpdsPatankarMatrix_mulVec_self`,
  `cpdsMpeFoot`, `isNonsingularMMatrix_one_sub_smul_cpdsPatankarMatrix`,
  `isUnit_one_sub_smul_cpdsPatankarMatrix`, `one_sub_smul_cpdsPatankarMatrix_mulVec_cpdsMpeFoot`,
  `eq_cpdsMpeFoot_of_mulVec_eq`, `cpdsMpeFoot_mem_nonnegOrthant`, `cpdsMpeFoot_pos`,
  `totalMass_cpdsMpeFoot`, `cpdsMpeFoot_mem_invariantSubsimplex`,
  `continuousOn_cpdsMpeFoot_control`, `norm_cpdsMpeFoot_sub_euler_le`.
- Counterexamples: `erratum_sec3_mpeFoot_omegaZeroBox_corner_exit`,
  `erratum_sec3_mpeMatrix_singular_of_neg_modulation`.
- MPSL, reconstruction & benchmarks: `cpdsMPSLGrid`, `abs_cpdsMPSLGrid_le`,
  `exists_mem_eq_cpdsMPSLGrid_step`, `cpdsDiscreteMPSLGrid`, `cpdsDiscreteMPSLGrid_node_indep`,
  `cpdsFeedbackStepControl`, `cpdsReconstructedTrajectory`, `cpdsReconstructedControl`,
  `cpdsReconstructedTrajectory_cached_eq`, `table1_enzyme_reconstructedTrajectory_invariants`,
  `table3_sird_reconstructedTrajectory_invariants`.

## Source correspondence

`Pezzella_Cacace_Oliviero.tex` (`arXiv:2501.13085v1`), lines 397–508, 652–721, 828–908:
Eq. (1.2), Eq. (3.18), Eq. (3.20), Remark 3.2, Algorithms 1–2, Table 1, Table 3.

## Formalization notes

See `README.md#formalization-notes`: (1) lines 420–421 vs Eq. (1.2): unprojected MPE
steps exit $\Omega_0$ from corners with $\bm{e}^{\mathsf{T}}\bm{x}_i > \bm{e}^{\mathsf{T}}\bm{y}^0$
(`erratum_sec3_mpeFoot_omegaZeroBox_corner_exit`), while `invariantSubsimplex y₀` is invariant
(`cpdsMpeFoot_mem_invariantSubsimplex`); (2) Eq. (3.18): without `Pc a ≥ 0`,
$I - \Delta t M(\bm{x}_i,\bm{a})$ can be singular
(`erratum_sec3_mpeMatrix_singular_of_neg_modulation`); (3) MPE M-matrix properties and consistency
are proved under `Pc a ≥ 0` and transpose balance `Pc a = (Dc a)ᵀ` (stronger than the trace-zero
condition Eq. (2.10)).
-/

@[expose] public section
open Filter Function Metric Set
open scoped Matrix Matrix.Norms.Elementwise NNReal Topology RealInnerProductSpace
namespace Papers.arxiv_2501_13085

/-! ### 1. Domain bridges -/

/-- Definitional bridge identifying `invariantSubsimplex y₀` with `NumericalAnalysis.subsimplex`. -/
theorem invariantSubsimplex_eq_subsimplex {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    invariantSubsimplex y₀ = NumericalAnalysis.subsimplex (Fin N) (totalMass y₀) := rfl
/-- Definitional bridge identifying `omegaZeroBox y₀` with `NumericalAnalysis.omegaBox`. -/
theorem omegaZeroBox_eq_omegaBox {N : ℕ} (y₀ : EuclideanSpace ℝ (Fin N)) :
    omegaZeroBox y₀ = NumericalAnalysis.omegaBox (Fin N) (totalMass y₀) := rfl

/-! ### 2. Controlled Patankar matrix, MPE characteristic foot, and invariance / consistency -/

section PatankarFoot
private lemma hadamard_nn {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hPDS : IsPDSRateSystem P D) {Pc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.nonnegOrthant (Fin N))
    {a : EuclideanSpace ℝ (Fin M)} (hPc : (Pc a).IsEntrywiseNonneg) :
    (P x ⊙ Pc a).IsEntrywiseNonneg :=
  Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦ mul_nonneg (hPDS.apply_nonneg_P hx i j) (hPc.apply i j)
private lemma hadamard_bal {N M : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hPDS : IsPDSRateSystem P D) {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.nonnegOrthant (Fin N))
    {a : EuclideanSpace ℝ (Fin M)} (hPcDc : Pc a = (Dc a)ᵀ) (j : Fin N) :
    (∑ i : Fin N, (P x ⊙ Pc a) i j) = ((D x ⊙ Dc a) *ᵥ 1) j :=
  NumericalAnalysis.colBalance_hadamard_of_transpose (hPDS.transpose_eq hx) hPcDc j

/-- Controlled Patankar matrix `M(x, a) = (P(x) ⊙ Pc(a) - Diag((D(x) ⊙ Dc(a)) 𝟏)) Diag(x⁻¹)`. -/
noncomputable def cpdsPatankarMatrix {N M : ℕ}
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M)) : Matrix (Fin N) (Fin N) ℝ :=
  NumericalAnalysis.patankarMatrix (P x ⊙ Pc a) (D x ⊙ Dc a) x.ofLp
/-- Modified Patankar–Euler characteristic foot `(I - Δt M(x, a))⁻¹ x`. -/
noncomputable def cpdsMpeFoot {N M : ℕ} (Δt : ℝ)
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M)) : EuclideanSpace ℝ (Fin N) :=
  NumericalAnalysis.eucMpeStep Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x

section PatankarDefs
variable {N M : ℕ} (Δt : ℝ) (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
  (x : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin M))
/-- Definitional expansion of `cpdsPatankarMatrix` via `NumericalAnalysis.patankarMatrix`. -/
theorem cpdsPatankarMatrix_def : cpdsPatankarMatrix P D Pc Dc x a =
    NumericalAnalysis.patankarMatrix (P x ⊙ Pc a) (D x ⊙ Dc a) x.ofLp := rfl
/-- Entrywise evaluation of `cpdsPatankarMatrix`. -/
@[simp, grind =] theorem cpdsPatankarMatrix_apply (i j : Fin N) :
    cpdsPatankarMatrix P D Pc Dc x a i j =
      ((P x ⊙ Pc a) i j - if i = j then ((D x ⊙ Dc a) *ᵥ 1) i else 0) * (x j)⁻¹ := by
  rw [cpdsPatankarMatrix_def, NumericalAnalysis.patankarMatrix_apply]
/-- Matrix product identity `(P(x) ⊙ Pc(a) - diagPart(((D(x) ⊙ Dc(a)) 𝟏) 𝟏ᵀ)) * diagonal(x⁻¹)`. -/
theorem cpdsPatankarMatrix_eq_paper_formula : cpdsPatankarMatrix P D Pc Dc x a =
    (P x ⊙ Pc a - diagPart (Matrix.of fun i (_ : Fin N) ↦
      ((D x ⊙ Dc a) *ᵥ (1 : Fin N → ℝ)) i)) * Matrix.diagonal (fun i ↦ (x i)⁻¹) := by
  rw [cpdsPatankarMatrix_def, NumericalAnalysis.patankarMatrix_def, NumericalAnalysis.invDiag_def]
  rfl
/-- Identification of `1 - Δt • cpdsPatankarMatrix` with `NumericalAnalysis.mpeStepMatrix`. -/
theorem one_sub_smul_cpdsPatankarMatrix_eq_mpeStepMatrix :
    1 - Δt • cpdsPatankarMatrix P D Pc Dc x a =
      NumericalAnalysis.mpeStepMatrix Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x.ofLp :=
  (NumericalAnalysis.mpeStepMatrix_def Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x.ofLp).symm
/-- Definitional expansion of `cpdsMpeFoot` via `NumericalAnalysis.eucMpeStep`. -/
theorem cpdsMpeFoot_def :
    cpdsMpeFoot Δt P D Pc Dc x a = NumericalAnalysis.eucMpeStep Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x :=
  rfl
/-- Coordinatewise evaluation of `cpdsMpeFoot`. -/
@[simp, grind =] theorem cpdsMpeFoot_apply (i : Fin N) : cpdsMpeFoot Δt P D Pc Dc x a i =
    NumericalAnalysis.mpeStep Δt (P x ⊙ Pc a) (D x ⊙ Dc a) x.ofLp i := rfl
/-- Zero-step identity `cpdsMpeFoot 0 P D Pc Dc x a = x`. -/
@[simp, grind =] theorem cpdsMpeFoot_zero : cpdsMpeFoot 0 P D Pc Dc x a = x := by
  simp [cpdsMpeFoot_def]
end PatankarDefs

/-- Exact vector-field factorization `M(x, a) x = cpdsField P D Pc Dc x a` on `nonnegOrthant`. -/
theorem cpdsPatankarMatrix_mulVec_self {N M : ℕ}
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} (hPDS : IsPDSRateSystem P D)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.nonnegOrthant (Fin N)) (a : EuclideanSpace ℝ (Fin M)) :
    WithLp.toLp 2 (cpdsPatankarMatrix P D Pc Dc x a *ᵥ x.ofLp) = cpdsField P D Pc Dc x a :=
  cpdsPatankarMatrix_def P D Pc Dc x a ▸ congrArg (WithLp.toLp 2)
    (NumericalAnalysis.patankarMatrix_hadamard_mulVec_self (Pc a) (Dc a) fun _ hxi ↦
      ⟨fun j ↦ hPDS.P_eq_zero_of_coord_zero hx j hxi,
        fun j ↦ hPDS.D_eq_zero_of_coord_zero hx hxi j⟩)

section PatankarProperties
variable {N M : ℕ} {Δt : ℝ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  {x : EuclideanSpace ℝ (Fin N)} {a : EuclideanSpace ℝ (Fin M)}

section OrthantStep
variable (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D) (hx : x ∈ ODE.nonnegOrthant (Fin N))
  (hPc : (Pc a).IsEntrywiseNonneg) (hPcDc : Pc a = (Dc a)ᵀ)
include hΔt hPDS hx hPc hPcDc
/-- Nonsingular M-matrix property of `1 - Δt • cpdsPatankarMatrix P D Pc Dc x a` for `Δt ≥ 0`. -/
theorem isNonsingularMMatrix_one_sub_smul_cpdsPatankarMatrix :
    (1 - Δt • cpdsPatankarMatrix P D Pc Dc x a).IsNonsingularMMatrix :=
  one_sub_smul_cpdsPatankarMatrix_eq_mpeStepMatrix Δt P D Pc Dc x a ▸
    NumericalAnalysis.isNonsingularMMatrix_mpeStepMatrix hΔt (hadamard_nn hPDS hx hPc)
      (hadamard_bal hPDS hx hPcDc) (ODE.mem_nonnegOrthant_iff.mp hx)
/-- Unconditional invertibility (`IsUnit`) and nonnegative inverse of `1 - Δt • M(x, a)`. -/
theorem isUnit_one_sub_smul_cpdsPatankarMatrix :
    IsUnit (1 - Δt • cpdsPatankarMatrix P D Pc Dc x a) ∧
      (1 - Δt • cpdsPatankarMatrix P D Pc Dc x a)⁻¹.IsEntrywiseNonneg := by
  have hx0 := ODE.mem_nonnegOrthant_iff.mp hx; rw [one_sub_smul_cpdsPatankarMatrix_eq_mpeStepMatrix]
  exact ⟨NumericalAnalysis.isUnit_mpeStepMatrix hΔt (hadamard_nn hPDS hx hPc)
      (hadamard_bal hPDS hx hPcDc) hx0, NumericalAnalysis.isEntrywiseNonneg_inv_mpeStepMatrix hΔt
      (hadamard_nn hPDS hx hPc) (hadamard_bal hPDS hx hPcDc) hx0⟩
/-- Linear-system characterization `(1 - Δt • M(x, a)) *ᵥ (cpdsMpeFoot ...).ofLp = x.ofLp`. -/
theorem one_sub_smul_cpdsPatankarMatrix_mulVec_cpdsMpeFoot :
    (1 - Δt • cpdsPatankarMatrix P D Pc Dc x a) *ᵥ
      (cpdsMpeFoot Δt P D Pc Dc x a).ofLp = x.ofLp :=
  one_sub_smul_cpdsPatankarMatrix_eq_mpeStepMatrix Δt P D Pc Dc x a ▸
    NumericalAnalysis.mpeStepMatrix_mulVec_mpeStep hΔt (hadamard_nn hPDS hx hPc)
      (hadamard_bal hPDS hx hPcDc) (ODE.mem_nonnegOrthant_iff.mp hx)
/-- Unconditional nonnegativity of `cpdsMpeFoot` on `ODE.nonnegOrthant (Fin N)`. -/
theorem cpdsMpeFoot_mem_nonnegOrthant : cpdsMpeFoot Δt P D Pc Dc x a ∈ ODE.nonnegOrthant (Fin N) :=
  ODE.mem_nonnegOrthant_iff.mpr <| NumericalAnalysis.eucMpeStep_nonneg hΔt (hadamard_nn hPDS hx hPc)
    (hadamard_bal hPDS hx hPcDc) (ODE.mem_nonnegOrthant_iff.mp hx)
/-- Exact discrete mass conservation `totalMass (cpdsMpeFoot Δt P D Pc Dc x a) = totalMass x`. -/
theorem totalMass_cpdsMpeFoot : totalMass (cpdsMpeFoot Δt P D Pc Dc x a) = totalMass x :=
  NumericalAnalysis.sum_eucMpeStep hΔt (hadamard_nn hPDS hx hPc) (hadamard_bal hPDS hx hPcDc)
    (ODE.mem_nonnegOrthant_iff.mp hx)
end OrthantStep

/-- Uniqueness of the solution to `(1 - Δt • M(x, a)) *ᵥ y.ofLp = x.ofLp`. -/
theorem eq_cpdsMpeFoot_of_mulVec_eq (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D)
    {y : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.nonnegOrthant (Fin N))
    (hPc : (Pc a).IsEntrywiseNonneg) (hPcDc : Pc a = (Dc a)ᵀ)
    (hy : (1 - Δt • cpdsPatankarMatrix P D Pc Dc x a) *ᵥ y.ofLp = x.ofLp) :
    y = cpdsMpeFoot Δt P D Pc Dc x a := by
  rw [one_sub_smul_cpdsPatankarMatrix_eq_mpeStepMatrix] at hy; ext i
  exact congr_fun (NumericalAnalysis.eq_mpeStep_of_mpeStepMatrix_mulVec_eq hΔt
    (hadamard_nn hPDS hx hPc) (hadamard_bal hPDS hx hPcDc) (ODE.mem_nonnegOrthant_iff.mp hx) hy) i
/-- Unconditional strict positivity preservation of `cpdsMpeFoot` for strictly positive states. -/
theorem cpdsMpeFoot_pos (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D) (hx : ∀ i : Fin N, 0 < x i)
    (hPc : (Pc a).IsEntrywiseNonneg) (hPcDc : Pc a = (Dc a)ᵀ) (i : Fin N) :
    0 < cpdsMpeFoot Δt P D Pc Dc x a i := by
  have hx0 : x ∈ ODE.nonnegOrthant (Fin N) := ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (hx j).le
  exact NumericalAnalysis.eucMpeStep_pos hΔt (hadamard_nn hPDS hx0 hPc)
    (hadamard_bal hPDS hx0 hPcDc) hx i
/-- Projection-free positive invariance of `invariantSubsimplex y₀` (and `omegaZeroBox y₀`). -/
theorem cpdsMpeFoot_mem_invariantSubsimplex (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hx : x ∈ invariantSubsimplex y₀)
    (hPc : (Pc a).IsEntrywiseNonneg) (hPcDc : Pc a = (Dc a)ᵀ) :
    cpdsMpeFoot Δt P D Pc Dc x a ∈ invariantSubsimplex y₀ ∧
      cpdsMpeFoot Δt P D Pc Dc x a ∈ omegaZeroBox y₀ := by
  have hx0 := invariantSubsimplex_subset_nonnegOrthant y₀ hx
  have hsub : cpdsMpeFoot Δt P D Pc Dc x a ∈ invariantSubsimplex y₀ :=
    NumericalAnalysis.eucMpeStep_mem_subsimplex hΔt (hadamard_nn hPDS hx0 hPc)
      (hadamard_bal hPDS hx0 hPcDc) hx
  exact ⟨hsub, invariantSubsimplex_subset_omegaZeroBox y₀ hsub⟩
/-- Control-parameter continuity of `a ↦ cpdsMpeFoot Δt P D Pc Dc x a` on `A`. -/
theorem continuousOn_cpdsMpeFoot_control (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D)
    {A : Set (EuclideanSpace ℝ (Fin M))} (hPc_cont : ContinuousOn Pc A)
    (hDc_cont : ContinuousOn Dc A) (hPc : ∀ b ∈ A, (Pc b).IsEntrywiseNonneg)
    (hPcDc : ∀ b ∈ A, Pc b = (Dc b)ᵀ) (hx : x ∈ ODE.nonnegOrthant (Fin N)) :
    ContinuousOn (fun b ↦ cpdsMpeFoot Δt P D Pc Dc x b) A :=
  NumericalAnalysis.continuousOn_eucMpeStep_param hΔt (ODE.mem_nonnegOrthant_iff.mp hx)
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ continuousOn_const.mul
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hPc_cont)))
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ continuousOn_const.mul
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hDc_cont)))
    (fun b hb ↦ hadamard_nn hPDS hx (hPc b hb)) (fun b hb ↦ hadamard_bal hPDS hx (hPcDc b hb))
/-- Explicit $O(\Delta t^2)$ local consistency bound comparing `cpdsMpeFoot` with forward Euler. -/
theorem norm_cpdsMpeFoot_sub_euler_le (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D) {LP LD : ℝ≥0}
    (hLP : LipschitzWith LP P) (hLD : LipschitzWith LD D) (hx : x ∈ ODE.nonnegOrthant (Fin N))
    (hPc : (Pc a).IsEntrywiseNonneg) (hPcDc : Pc a = (Dc a)ᵀ) :
    ‖cpdsMpeFoot Δt P D Pc Dc x a - (x + Δt • cpdsField P D Pc Dc x a)‖ ≤
      2 * (N : ℝ) * max ((LP : ℝ) * ‖Pc a‖) ((LD : ℝ) * ‖Dc a‖) *
        (∑ i : Fin N, |cpdsField P D Pc Dc x a i|) * Δt ^ 2 := by
  let K : ℝ := max ((LP : ℝ) * ‖Pc a‖) ((LD : ℝ) * ‖Dc a‖)
  have hx0 : ∀ i : Fin N, 0 ≤ x.ofLp i := ODE.mem_nonnegOrthant_iff.mp hx
  have hEntry {L : ℝ≥0} (M₁ M₂ : Matrix (Fin N) (Fin N) ℝ) (k i j : Fin N)
      (h1 : |M₁ i j| ≤ (L : ℝ) * x k) (hK : (L : ℝ) * ‖M₂‖ ≤ K) :
      |(M₁ ⊙ M₂) i j| ≤ K * |x.ofLp k| := by
    change |M₁ i j * M₂ i j| ≤ K * |x k|; rw [abs_mul, abs_of_nonneg (hx0 k)]
    have h2 : |M₂ i j| ≤ ‖M₂‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm M₂ (i := i) (j := j)
    exact (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg L.coe_nonneg (hx0 k))).trans
      ((by ring : ((L : ℝ) * x k) * ‖M₂‖ = ((L : ℝ) * ‖M₂‖) * x k).le.trans
        (mul_le_mul_of_nonneg_right hK (hx0 k)))
  have hraw := NumericalAnalysis.norm_eucMpeStep_sub_euler_le hΔt (hadamard_nn hPDS hx hPc)
    (hadamard_bal hPDS hx hPcDc) hx0 (fun i ↦ by
      change P x i i * Pc a i i = 0; rw [hPDS.diag_zero_P hx i, zero_mul])
    (le_trans (by positivity) (le_max_left _ _))
    (fun i j ↦ hEntry (P x) (Pc a) j i j (hPDS.abs_P_apply_le_mul_coord hLP hx i j)
      (le_max_left _ _))
    (fun i j ↦ hEntry (D x) (Dc a) i i j (hPDS.abs_D_apply_le_mul_coord hLD hx i j)
      (le_max_right _ _))
  have hfl (i : Fin N) :
      NumericalAnalysis.pdsFlux (P x ⊙ Pc a) (D x ⊙ Dc a) i = cpdsField P D Pc Dc x a i := by
    rw [cpdsField_apply, NumericalAnalysis.pdsFlux_apply]; rfl
  have hflux : WithLp.toLp 2 (NumericalAnalysis.pdsFlux (P x ⊙ Pc a) (D x ⊙ Dc a)) =
      cpdsField P D Pc Dc x a := by ext i; exact hfl i
  have hsum : (∑ i : Fin N, |Δt * NumericalAnalysis.pdsFlux (P x ⊙ Pc a) (D x ⊙ Dc a) i|) =
      Δt * ∑ i : Fin N, |cpdsField P D Pc Dc x a i| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg hΔt, hfl i]
  rw [hflux, Fintype.card_fin, hsum] at hraw
  rw [cpdsMpeFoot_def]; exact hraw.trans_eq (by dsimp [K]; ring)
end PatankarProperties
end PatankarFoot

/-! ### 3. Hypercube corner exit and negative-modulation singularity counterexamples -/

section Counterexamples
private noncomputable def sec3WitnessP (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then max (x 1) 0 else 0
private noncomputable def sec3WitnessD (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (sec3WitnessP x)ᵀ
private lemma sec3Witness_pds_and_lipschitz : IsPDSRateSystem sec3WitnessP sec3WitnessD ∧
    LipschitzWith 1 sec3WitnessP ∧ LipschitzWith 1 sec3WitnessD := by
  have hLP : LipschitzWith 1 sec3WitnessP := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      Matrix.norm_le_iff (norm_nonneg (x - z))]
    have hx1 : |x 1 - z 1| ≤ ‖x - z‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - z) 1
    intro i j; simp only [sec3WitnessP, Matrix.sub_apply, Matrix.of_apply]; split_ifs
    · rw [Real.norm_eq_abs]
      have hmax : |max (x 1) 0 - max (z 1) 0| ≤ |x 1 - z 1| := by
        simpa [Real.dist_eq] using
          (LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))).dist_le_mul (x 1) (z 1)
      exact hmax.trans hx1
    · simp
  have hLD : LipschitzWith 1 sec3WitnessD := LipschitzWith.of_dist_le_mul fun x z ↦ by
    rw [dist_eq_norm, show sec3WitnessD x - sec3WitnessD z = (sec3WitnessP x - sec3WitnessP z)ᵀ by
      ext; simp [sec3WitnessD], Matrix.norm_transpose, ← dist_eq_norm]; exact hLP.dist_le_mul x z
  have hP_nn (x : EuclideanSpace ℝ (Fin 2)) : (sec3WitnessP x).IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_iff.mpr fun _ _ ↦ by
      simp only [sec3WitnessP, Matrix.of_apply]; split_ifs <;> positivity
  refine ⟨⟨⟨fun x _ ↦ ⟨hP_nn x, (hP_nn x).transpose⟩, hLP.continuous.continuousOn,
      hLD.continuous.continuousOn⟩, fun _ _ ↦ by simp [sec3WitnessD],
    fun _ _ i ↦ by fin_cases i <;> simp [sec3WitnessP, sec3WitnessD],
    fun _ _ i j hxj ↦ ?_⟩, hLP, hLD⟩
  by_cases h : i = 0 ∧ j = 1
  · rcases h with ⟨rfl, rfl⟩; simp [sec3WitnessP, hxj]
  · simp [sec3WitnessP, h]

/-- Hypercube corner exit: for `y₀ = (1, 0)` and corner `x_i = (1, 1) ∈ omegaZeroBox y₀`, every
`Δt > 0` sends `cpdsMpeFoot Δt P D Pc Dc x_i 0` outside `omegaZeroBox y₀`. -/
theorem erratum_sec3_mpeFoot_omegaZeroBox_corner_exit :
    ∃ (P D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Pc Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ)
      (A : Set (EuclideanSpace ℝ (Fin 1))) (y₀ x_i : EuclideanSpace ℝ (Fin 2)),
      IsPDSRateSystem P D ∧ LipschitzWith 1 P ∧ LipschitzWith 1 D ∧ IsCompact A ∧ A.Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ A ∧ (∀ a ∈ A, (Pc a).IsEntrywiseNonneg ∧ Pc a = (Dc a)ᵀ) ∧
      IsPositiveCPDS P D Pc Dc A ∧ IsConservativeCPDS P D Pc Dc A ∧ y₀ ∈ ODE.nonnegOrthant (Fin 2) ∧
      x_i = NumericalAnalysis.boxGridNode (Fin 2) (totalMass y₀) 1 (fun _ ↦ 1) ∧
      x_i ∈ omegaZeroBox y₀ ∧ ∀ Δt : ℝ, 0 < Δt → totalMass y₀ < cpdsMpeFoot Δt P D Pc Dc x_i 0 0 ∧
        cpdsMpeFoot Δt P D Pc Dc x_i 0 ∉ omegaZeroBox y₀ := by
  obtain ⟨hPDS, hLP, hLD⟩ := sec3Witness_pds_and_lipschitz
  let Pc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let x_i : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hPc_nn : (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)).IsEntrywiseNonneg :=
    Matrix.isEntrywiseNonneg_iff.mpr fun _ _ ↦ zero_le_one
  have hy₀_nn : y₀ ∈ ODE.nonnegOrthant (Fin 2) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> (change (0 : ℝ) ≤ _; norm_num [y₀])
  have hy₀_mass : totalMass y₀ = 1 := by simp [y₀, totalMass_toLp]
  have hxi_nn : x_i ∈ ODE.nonnegOrthant (Fin 2) := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
    fin_cases i <;> (change (0 : ℝ) ≤ _; norm_num [x_i])
  have hxi_grid : x_i = NumericalAnalysis.boxGridNode (Fin 2) (totalMass y₀) 1 (fun _ ↦ 1) := by
    ext j; rw [NumericalAnalysis.boxGridNode_apply, hy₀_mass]; fin_cases j <;> norm_num [x_i]
  have hxi_box : x_i ∈ omegaZeroBox y₀ := by
    rw [mem_omegaZeroBox_iff, hy₀_mass]
    intro j; fin_cases j <;> (change (0 : ℝ) ≤ _ ∧ _ ≤ 1; norm_num [x_i])
  refine ⟨sec3WitnessP, sec3WitnessD, Pc, Pc, {0}, y₀, x_i, hPDS, hLP, hLD, isCompact_singleton,
    singleton_nonempty 0, mem_singleton 0, fun _ _ ↦ ⟨hPc_nn, by ext; simp [Pc]⟩,
    isPositiveCPDS_of_nonneg_modulation hPDS hLP hLD isCompact_singleton continuousOn_const
      continuousOn_const (fun _ _ _ _ _ ↦ zero_le_one),
    isConservativeCPDS_of_transpose hPDS hLP hLD isCompact_singleton continuousOn_const
      continuousOn_const (fun _ _ _ _ _ ↦ zero_le_one)
      (fun _ _ ↦ by ext; simp [Pc]),
    hy₀_nn, hxi_grid, hxi_box, fun Δt hΔt ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 + Δt / (1 + Δt), 1 / (1 + Δt)]
  have h1pos : 0 < 1 + Δt := by linarith
  have hv_sol : (1 - Δt • cpdsPatankarMatrix sec3WitnessP sec3WitnessD Pc Pc x_i 0) *ᵥ v.ofLp =
      x_i.ofLp := by
    ext k; fin_cases k <;>
    · change ∑ j : Fin 2, (1 - Δt • cpdsPatankarMatrix sec3WitnessP sec3WitnessD Pc Pc x_i 0)
        _ j * v j = 1
      rw [Fin.sum_univ_two]; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, cpdsPatankarMatrix_apply, Matrix.hadamard_apply, sec3WitnessP, sec3WitnessD,
        Pc, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      try change (1 - Δt * ((0 * 1 - (0 * 1 * 1 + 0 * 1 * 1)) * (1 : ℝ)⁻¹)) *
          (1 + Δt / (1 + Δt)) + (0 - Δt * ((max 1 0 * 1 - 0) * (1 : ℝ)⁻¹)) * (1 / (1 + Δt)) = 1
      try change (0 - Δt * ((0 * 1 - 0) * (1 : ℝ)⁻¹)) * (1 + Δt / (1 + Δt)) +
        (1 - Δt * ((0 * 1 - (max 1 0 * 1 * 1 + 0 * 1 * 1)) * (1 : ℝ)⁻¹)) * (1 / (1 + Δt)) = 1
      rw [max_eq_left zero_le_one]; field_simp [h1pos.ne']; ring
  have hv_eq :=
    eq_cpdsMpeFoot_of_mulVec_eq hΔt.le hPDS hxi_nn hPc_nn (by ext; simp [Pc]) hv_sol
  have hgt : totalMass y₀ < cpdsMpeFoot Δt sec3WitnessP sec3WitnessD Pc Pc x_i 0 0 := by
    rw [← hv_eq, hy₀_mass]; change (1 : ℝ) < 1 + Δt / (1 + Δt); linarith [div_pos hΔt h1pos]
  exact ⟨hgt, fun hmem ↦ not_lt_of_ge (mem_omegaZeroBox_iff.mp hmem 0).2 hgt⟩

/-- Negative-modulation singularity: without `(Pc a).IsEntrywiseNonneg`, `1 - 1 • M(x, 0)` can be
singular even when `IsPDSRateSystem P D`, `Pc a = (Dc a)ᵀ`, and `∀ i, 0 < x i` hold. -/
theorem erratum_sec3_mpeMatrix_singular_of_neg_modulation :
    ∃ (P D : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (Pc Dc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      IsPDSRateSystem P D ∧ LipschitzWith 1 P ∧ LipschitzWith 1 D ∧ Continuous Pc ∧ Continuous Dc ∧
      (∀ a, Pc a = (Dc a)ᵀ) ∧ (∀ i : Fin 2, 0 < x i) ∧
      (1 - (1 : ℝ) • cpdsPatankarMatrix P D Pc Dc x 0).det = 0 ∧
      ¬ IsUnit (1 - (1 : ℝ) • cpdsPatankarMatrix P D Pc Dc x 0) := by
  obtain ⟨hPDS, hLP, hLD⟩ := sec3Witness_pds_and_lipschitz
  let Pc : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ -1
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hx_pos : ∀ i : Fin 2, 0 < x i := fun i ↦ by
    fin_cases i <;> (change (0 : ℝ) < _; norm_num [x])
  have hdet : (1 - (1 : ℝ) • cpdsPatankarMatrix sec3WitnessP sec3WitnessD Pc Pc x 0).det = 0 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, cpdsPatankarMatrix_apply, Matrix.hadamard_apply, sec3WitnessP, sec3WitnessD, Pc,
      Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (1 - 1 * ((0 * (-1) - (0 * (-1) * 1 + 0 * (-1) * 1)) * (1 : ℝ)⁻¹)) *
        (1 - 1 * ((0 * (-1) - (max 1 0 * (-1) * 1 + 0 * (-1) * 1)) * (1 : ℝ)⁻¹)) -
      (0 - 1 * ((max 1 0 * (-1) - 0) * (1 : ℝ)⁻¹)) * (0 - 1 * ((0 * (-1) - 0) * (1 : ℝ)⁻¹)) = 0
    norm_num
  exact ⟨sec3WitnessP, sec3WitnessD, Pc, Pc, x, hPDS, hLP, hLD, continuous_const, continuous_const,
    fun _ ↦ by ext; simp [Pc], hx_pos, hdet,
    by rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero⟩
end Counterexamples

/-! ### 4. Backward MPSL Bellman scheme and compact control attainment -/

section MPSLScheme
section MPSLBasic
variable {N M : ℕ} {κ : Type*} (t₀ tf : ℝ) (nBar : ℕ) (A : Set (EuclideanSpace ℝ (Fin M)))
  (nodes : κ → EuclideanSpace ℝ (Fin N)) (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
  (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ)
  (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
  (φ : EuclideanSpace ℝ (Fin N) → ℝ)
/-- Backward-in-time Modified Patankar Semi-Lagrangian (MPSL) discrete Bellman value grid. -/
noncomputable def cpdsMPSLGrid : ℕ → κ → ℝ :=
  NumericalAnalysis.mpslGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ
/-- Definitional expansion of `cpdsMPSLGrid` via `NumericalAnalysis.mpslGrid`. -/
theorem cpdsMPSLGrid_def : cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ =
    NumericalAnalysis.mpslGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ := rfl
/-- Terminal grid condition `cpdsMPSLGrid ... nBar i = φ (nodes i)`. -/
@[simp, grind =] theorem cpdsMPSLGrid_terminal (i : κ) :
    cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ nBar i = φ (nodes i) := by
  simp [cpdsMPSLGrid_def, NumericalAnalysis.mpslGrid_def]
end MPSLBasic

/-- Backward dynamic-programming recursion for `cpdsMPSLGrid` at any step `n < nBar`. -/
theorem cpdsMPSLGrid_step {N M : ℕ} {κ : Type*} (t₀ tf : ℝ) {nBar n : ℕ} (hn : n < nBar)
    (A : Set (EuclideanSpace ℝ (Fin M))) (nodes : κ → EuclideanSpace ℝ (Fin N))
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : κ) :
    let Δt := (tf - t₀) / (nBar : ℝ)
    cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ n i =
      sInf ((fun a ↦ interp (cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ (n + 1))
          (cpdsMpeFoot Δt P D Pc Dc (nodes i) a) +
        Δt * ℓ (nodes i) a (t₀ + ((n + 1 : ℕ) : ℝ) * Δt)) '' A) :=
  NumericalAnalysis.slBellmanGrid_step t₀ tf hn A nodes
    (fun Δt x a ↦ cpdsMpeFoot Δt P D Pc Dc x a) interp ℓ φ i
/-- Uniform $\ell^\infty$ stability bound for `cpdsMPSLGrid` over `invariantSubsimplex y₀`. -/
theorem abs_cpdsMPSLGrid_le {N M : ℕ} {κ : Type*} {t₀ tf : ℝ} (ht : t₀ < tf) {nBar : ℕ}
    (hnBar : 1 ≤ nBar) {y₀ : EuclideanSpace ℝ (Fin N)} {A : Set (EuclideanSpace ℝ (Fin M))}
    (hA : A.Nonempty) {nodes : κ → EuclideanSpace ℝ (Fin N)} {Δx C_I M_ℓ M_φ : ℝ}
    {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ} (hPDS : IsPDSRateSystem P D)
    {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    (hPc : ∀ a ∈ A, (Pc a).IsEntrywiseNonneg) (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ)
    {interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
    {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hI : NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn (invariantSubsimplex y₀)
      nodes Δx C_I interp)
    (hℓ_bnd : ∀ x ∈ invariantSubsimplex y₀, ∀ a ∈ A, ∀ t ∈ Icc t₀ tf, |ℓ x a t| ≤ M_ℓ)
    (hφ_bnd : ∀ x ∈ invariantSubsimplex y₀, |φ x| ≤ M_φ) {n : ℕ} (hn : n ≤ nBar) (i : κ) :
    |cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ n i| ≤
      M_φ + ((nBar - n : ℕ) : ℝ) * ((tf - t₀) / (nBar : ℝ)) * M_ℓ :=
  NumericalAnalysis.abs_slBellmanGrid_le ht hnBar hA hI
    (fun _ hx a ha ↦ (cpdsMpeFoot_mem_invariantSubsimplex
      (div_nonneg (sub_nonneg.mpr ht.le) (Nat.cast_nonneg _)) hPDS hx (hPc a ha) (hPcDc a ha)).1)
    hℓ_bnd hφ_bnd hn i
/-- Existence of a minimizing control `aStar ∈ A` attaining the infimum in `cpdsMPSLGrid_step`. -/
theorem exists_mem_eq_cpdsMPSLGrid_step {N M : ℕ} {κ : Type*} {t₀ tf : ℝ} {nBar n : ℕ}
    (hn : n < nBar) (hΔt : 0 ≤ (tf - t₀) / (nBar : ℝ)) {A : Set (EuclideanSpace ℝ (Fin M))}
    (hA_ne : A.Nonempty) (hA : IsCompact A) {nodes : κ → EuclideanSpace ℝ (Fin N)}
    {y₀ : EuclideanSpace ℝ (Fin N)} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hPDS : IsPDSRateSystem P D) {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
    (hPc_cont : ContinuousOn Pc A) (hDc_cont : ContinuousOn Dc A)
    (hPc : ∀ a ∈ A, (Pc a).IsEntrywiseNonneg) (hPcDc : ∀ a ∈ A, Pc a = (Dc a)ᵀ)
    {interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ}
    {ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ}
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} {i : κ} (hnode : nodes i ∈ invariantSubsimplex y₀)
    (hinterp_cont : ContinuousOn
      (interp (cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ (n + 1)))
      (invariantSubsimplex y₀))
    (hℓ_cont : ContinuousOn
      (fun a ↦ ℓ (nodes i) a (t₀ + ((n + 1 : ℕ) : ℝ) * ((tf - t₀) / (nBar : ℝ)))) A) :
    let Δt := (tf - t₀) / (nBar : ℝ)
    ∃ aStar ∈ A, cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ n i =
      interp (cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ (n + 1))
        (cpdsMpeFoot Δt P D Pc Dc (nodes i) aStar) +
        Δt * ℓ (nodes i) aStar (t₀ + ((n + 1 : ℕ) : ℝ) * Δt) := by
  let Δt := (tf - t₀) / (nBar : ℝ)
  let g : EuclideanSpace ℝ (Fin M) → ℝ := fun a ↦
    interp (cpdsMPSLGrid t₀ tf nBar A nodes P D Pc Dc interp ℓ φ (n + 1))
      (cpdsMpeFoot Δt P D Pc Dc (nodes i) a) + Δt * ℓ (nodes i) a (t₀ + ((n + 1 : ℕ) : ℝ) * Δt)
  have hfoot := continuousOn_cpdsMpeFoot_control hΔt hPDS hPc_cont hDc_cont hPc hPcDc
    (invariantSubsimplex_subset_nonnegOrthant y₀ hnode)
  have hmaps : MapsTo (fun a ↦ cpdsMpeFoot Δt P D Pc Dc (nodes i) a) A (invariantSubsimplex y₀) :=
    fun a ha ↦ (cpdsMpeFoot_mem_invariantSubsimplex hΔt hPDS hnode (hPc a ha) (hPcDc a ha)).1
  obtain ⟨aStar, haStar, hmin⟩ := hA.exists_isMinOn hA_ne
    ((hinterp_cont.comp hfoot hmaps).add (continuousOn_const.mul hℓ_cont))
  refine ⟨aStar, haStar, ?_⟩; rw [cpdsMPSLGrid_step t₀ tf hn]
  exact le_antisymm
    (csInf_le ⟨g aStar, by rintro _ ⟨a, ha, rfl⟩; exact hmin ha⟩ ⟨aStar, haStar, rfl⟩)
    (le_csInf ⟨g aStar, aStar, haStar, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; exact hmin ha))
end MPSLScheme

/-! ### 5. Fully discrete MPSL and forward MPE optimal control–trajectory reconstruction -/

section DiscreteMPSLAndReconstruction
section DiscreteGridBasic
variable {N M : ℕ} {κ : Type*} (t₀ tf : ℝ) (nBar : ℕ)
  (ctrlGrid : Finset (EuclideanSpace ℝ (Fin M))) (hCtrl : ctrlGrid.Nonempty)
  (nodes : κ → EuclideanSpace ℝ (Fin N)) (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
  (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ)
  (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
  (φ : EuclideanSpace ℝ (Fin N) → ℝ)
/-- Fully discrete backward-in-time MPSL value grid minimizing over `ctrlGrid`. -/
noncomputable def cpdsDiscreteMPSLGrid : ℕ → κ → ℝ :=
  NumericalAnalysis.discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ
/-- Definitional expansion of `cpdsDiscreteMPSLGrid` via `NumericalAnalysis.discreteMPSLGrid`. -/
theorem cpdsDiscreteMPSLGrid_def :
    cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ =
      NumericalAnalysis.discreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ := rfl
/-- Terminal grid condition `cpdsDiscreteMPSLGrid ... nBar i = φ (nodes i)`. -/
@[simp, grind =] theorem cpdsDiscreteMPSLGrid_terminal (i : κ) :
    cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ nBar i =
      φ (nodes i) := by simp [cpdsDiscreteMPSLGrid_def]
end DiscreteGridBasic

section DiscreteGridStep
variable {N M : ℕ} {κ : Type*} (t₀ tf : ℝ) {nBar n : ℕ} (hn : n < nBar)
  (ctrlGrid : Finset (EuclideanSpace ℝ (Fin M))) (hCtrl : ctrlGrid.Nonempty)
include hn
/-- Backward Bellman step over `ctrlGrid` for `cpdsDiscreteMPSLGrid` at any `n < nBar`. -/
theorem cpdsDiscreteMPSLGrid_step (nodes : κ → EuclideanSpace ℝ (Fin N))
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (i : κ) :
    let Δt := (tf - t₀) / (nBar : ℝ)
    cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ n i =
      ctrlGrid.inf' hCtrl fun a ↦
        interp (cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ (n + 1))
          (cpdsMpeFoot Δt P D Pc Dc (nodes i) a) +
        Δt * ℓ (nodes i) a (t₀ + ((n + 1 : ℕ) : ℝ) * Δt) :=
  NumericalAnalysis.discreteMPSLGrid_step t₀ tf hn ctrlGrid hCtrl nodes P D Pc Dc interp ℓ φ i
/-- Spatial parallelizability (`parfor` node independence) of `cpdsDiscreteMPSLGrid`. -/
theorem cpdsDiscreteMPSLGrid_node_indep {nodes₁ nodes₂ : κ → EuclideanSpace ℝ (Fin N)}
    (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) {i : κ} (hnode : nodes₁ i = nodes₂ i)
    (hnext : cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₁ P D Pc Dc interp ℓ φ (n + 1) =
      cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₂ P D Pc Dc interp ℓ φ (n + 1)) :
    cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₁ P D Pc Dc interp ℓ φ n i =
      cpdsDiscreteMPSLGrid t₀ tf nBar ctrlGrid hCtrl nodes₂ P D Pc Dc interp ℓ φ n i :=
  NumericalAnalysis.discreteMPSLGrid_node_indep t₀ tf hn ctrlGrid hCtrl P D Pc Dc interp ℓ φ
    hnode hnext
end DiscreteGridStep

section FeedbackStepBasic
variable {N M : ℕ} {κ : Type*} (Δt tn : ℝ) (ctrlGrid : Finset (EuclideanSpace ℝ (Fin M)))
  (hCtrl : ctrlGrid.Nonempty) (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
  (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ) (Vn : κ → ℝ)
  (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin N))
/-- One-step discrete MPE feedback control selector minimizing over `ctrlGrid`. -/
noncomputable def cpdsFeedbackStepControl : EuclideanSpace ℝ (Fin M) :=
  NumericalAnalysis.mpeFeedbackControl Δt tn ctrlGrid hCtrl P D Pc Dc interp Vn ℓ y
/-- Definitional expansion of `cpdsFeedbackStepControl`. -/
theorem cpdsFeedbackStepControl_def :
    cpdsFeedbackStepControl Δt tn ctrlGrid hCtrl P D Pc Dc interp Vn ℓ y =
      NumericalAnalysis.mpeFeedbackControl Δt tn ctrlGrid hCtrl P D Pc Dc interp Vn ℓ y := rfl
end FeedbackStepBasic

section ReconstructionBasic
variable {N M : ℕ} {κ : Type*} (t₀ Δt : ℝ) (ctrlGrid : Finset (EuclideanSpace ℝ (Fin M)))
  (hCtrl : ctrlGrid.Nonempty) (P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
  (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
  (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ) (V : ℕ → κ → ℝ)
  (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ) (y₀ : EuclideanSpace ℝ (Fin N))
/-- Forward-in-time MPE reconstructed trajectory starting at `y₀` under discrete feedback. -/
noncomputable def cpdsReconstructedTrajectory : ℕ → EuclideanSpace ℝ (Fin N) :=
  NumericalAnalysis.mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀
/-- Open-loop discrete control sequence synthesized along `cpdsReconstructedTrajectory`. -/
noncomputable def cpdsReconstructedControl (n : ℕ) : EuclideanSpace ℝ (Fin M) :=
  cpdsFeedbackStepControl Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ
    (cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n)
/-- Definitional expansion of `cpdsReconstructedTrajectory`. -/
theorem cpdsReconstructedTrajectory_def :
    cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ =
      NumericalAnalysis.mpeFeedbackTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ := rfl
/-- Definitional expansion of `cpdsReconstructedControl`. -/
theorem cpdsReconstructedControl_def (n : ℕ) :
    cpdsReconstructedControl t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n =
      cpdsFeedbackStepControl Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ
        (cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n) := rfl
/-- Every synthesized control `cpdsReconstructedControl ... n` belongs to `ctrlGrid`. -/
theorem cpdsReconstructedControl_mem (n : ℕ) :
    cpdsReconstructedControl t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n ∈ ctrlGrid :=
  NumericalAnalysis.mpeFeedbackControl_mem _ _ ctrlGrid hCtrl P D Pc Dc interp (V n) ℓ _
/-- Stepwise optimality of `cpdsReconstructedControl ... n` over `ctrlGrid`. -/
theorem cpdsReconstructedControl_isMin (n : ℕ) {a : EuclideanSpace ℝ (Fin M)} (ha : a ∈ ctrlGrid) :
    let yn := cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    let an := cpdsReconstructedControl t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    let tn := t₀ + (n : ℝ) * Δt
    interp (V n) (cpdsMpeFoot Δt P D Pc Dc yn an) + Δt * ℓ yn an tn ≤
      interp (V n) (cpdsMpeFoot Δt P D Pc Dc yn a) + Δt * ℓ yn a tn :=
  NumericalAnalysis.mpeFeedbackControl_isMin Δt (t₀ + (n : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc
    interp (V n) ℓ _ ha
/-- Initial condition `cpdsReconstructedTrajectory ... y₀ 0 = y₀`. -/
@[simp, grind =] theorem cpdsReconstructedTrajectory_zero :
    cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ 0 = y₀ := rfl
/-- Forward step recursion coupling `cpdsReconstructedTrajectory` and `cpdsReconstructedControl`. -/
theorem cpdsReconstructedTrajectory_succ (n : ℕ) :
    let yn := cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    let an := cpdsReconstructedControl t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
    cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ (n + 1) =
      cpdsMpeFoot Δt P D Pc Dc yn an := rfl
/-- Equivalence between rolling out a cached discrete feedback policy and re-evaluating `V`. -/
theorem cpdsReconstructedTrajectory_cached_eq (n : ℕ) :
    NumericalAnalysis.mpeCachedTrajectory Δt P D Pc Dc
        (fun k y ↦ cpdsFeedbackStepControl Δt (t₀ + (k : ℝ) * Δt) ctrlGrid hCtrl P D Pc Dc interp
          (V k) ℓ y) y₀ n =
      cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n :=
  NumericalAnalysis.mpeFeedbackTrajectory_cached_eq t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n
end ReconstructionBasic

section ReconstructionInvariance
private lemma pds_orth {N : ℕ} {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (hPDS : IsPDSRateSystem P D) :
    (∀ x : EuclideanSpace ℝ (Fin N), (∀ k, 0 ≤ x k) → (P x).IsEntrywiseNonneg) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), (∀ k, 0 ≤ x k) → P x = (D x)ᵀ) :=
  ⟨fun x hx ↦ (hPDS.1.1 x (ODE.mem_nonnegOrthant_iff.mpr hx)).1,
    fun _ hx ↦ hPDS.transpose_eq (ODE.mem_nonnegOrthant_iff.mpr hx)⟩
variable {N M : ℕ} {κ : Type*} (t₀ : ℝ) {Δt : ℝ}
  (ctrlGrid : Finset (EuclideanSpace ℝ (Fin M))) (hCtrl : ctrlGrid.Nonempty)
  {P D : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ}
  (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ) (V : ℕ → κ → ℝ)
  (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)

section OrthantTraj
variable (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D) {y₀ : EuclideanSpace ℝ (Fin N)}
  (hy₀ : y₀ ∈ ODE.nonnegOrthant (Fin N)) (hPc : ∀ a ∈ ctrlGrid, (Pc a).IsEntrywiseNonneg)
  (hPcDc : ∀ a ∈ ctrlGrid, Pc a = (Dc a)ᵀ) (n : ℕ)
include hΔt hPDS hy₀ hPc hPcDc
/-- Unconditional nonnegativity of `cpdsReconstructedTrajectory` for all `Δt ≥ 0` and `n : ℕ`. -/
theorem cpdsReconstructedTrajectory_mem_nonnegOrthant :
    cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n ∈
      ODE.nonnegOrthant (Fin N) :=
  ODE.mem_nonnegOrthant_iff.mpr <| NumericalAnalysis.mpeFeedbackTrajectory_nonneg hΔt ctrlGrid hCtrl
    interp V ℓ (ODE.mem_nonnegOrthant_iff.mp hy₀) (pds_orth hPDS).1 (pds_orth hPDS).2 hPc hPcDc n
/-- Exact mass conservation `totalMass (cpdsReconstructedTrajectory ... n) = totalMass y₀`. -/
theorem totalMass_cpdsReconstructedTrajectory :
    totalMass (cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n) =
      totalMass y₀ :=
  NumericalAnalysis.sum_mpeFeedbackTrajectory hΔt ctrlGrid hCtrl interp V ℓ
    (ODE.mem_nonnegOrthant_iff.mp hy₀) (pds_orth hPDS).1 (pds_orth hPDS).2 hPc hPcDc n
/-- Unconditional confinement of `cpdsReconstructedTrajectory` to `invariantSubsimplex y₀`. -/
theorem cpdsReconstructedTrajectory_mem_invariantSubsimplex :
    cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n ∈
      invariantSubsimplex y₀ :=
  NumericalAnalysis.mpeFeedbackTrajectory_mem_subsimplex hΔt ctrlGrid hCtrl interp V ℓ
    (ODE.mem_nonnegOrthant_iff.mp hy₀) (pds_orth hPDS).1 (pds_orth hPDS).2 hPc hPcDc n
/-- Unconditional confinement of `cpdsReconstructedTrajectory` to `omegaZeroBox y₀`. -/
theorem cpdsReconstructedTrajectory_mem_omegaZeroBox :
    cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n ∈ omegaZeroBox y₀ :=
  NumericalAnalysis.mpeFeedbackTrajectory_mem_omegaBox hΔt ctrlGrid hCtrl interp V ℓ
    (ODE.mem_nonnegOrthant_iff.mp hy₀) (pds_orth hPDS).1 (pds_orth hPDS).2 hPc hPcDc n
end OrthantTraj

/-- Unconditional strict positivity of `cpdsReconstructedTrajectory` from positive initial data. -/
theorem cpdsReconstructedTrajectory_pos (hΔt : 0 ≤ Δt) (hPDS : IsPDSRateSystem P D)
    {y₀ : EuclideanSpace ℝ (Fin N)} (hy₀ : ∀ k : Fin N, 0 < y₀ k)
    (hPc : ∀ a ∈ ctrlGrid, (Pc a).IsEntrywiseNonneg) (hPcDc : ∀ a ∈ ctrlGrid, Pc a = (Dc a)ᵀ)
    (n : ℕ) (k : Fin N) :
    0 < cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl P D Pc Dc interp V ℓ y₀ n k :=
  NumericalAnalysis.mpeFeedbackTrajectory_pos hΔt ctrlGrid hCtrl interp V ℓ hy₀
    (pds_orth hPDS).1 (pds_orth hPDS).2 hPc hPcDc n k
end ReconstructionInvariance
end DiscreteMPSLAndReconstruction

/-! ### 6. Concrete discrete trajectory–control invariants on the enzyme and SIRD benchmarks -/

section CaseStudyReconstructionInvariants
private lemma cpdsFeedbackStepControl_congr_rates {N M : ℕ} {κ : Type*} (Δt tn : ℝ)
    (ctrlGrid : Finset (EuclideanSpace ℝ (Fin M))) (hCtrl : ctrlGrid.Nonempty)
    {P₁ D₁ P₂ D₂ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    (Pc Dc : EuclideanSpace ℝ (Fin M) → Matrix (Fin N) (Fin N) ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ) (Vn : κ → ℝ)
    (ℓ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ → ℝ)
    {y : EuclideanSpace ℝ (Fin N)} (hP : P₁ y = P₂ y) (hD : D₁ y = D₂ y) :
    cpdsFeedbackStepControl Δt tn ctrlGrid hCtrl P₁ D₁ Pc Dc interp Vn ℓ y =
      cpdsFeedbackStepControl Δt tn ctrlGrid hCtrl P₂ D₂ Pc Dc interp Vn ℓ y := by
  let sel : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ → EuclideanSpace ℝ (Fin M) :=
    fun MP MD ↦ Classical.choose <| Finset.exists_min_image ctrlGrid
      (fun a ↦ interp Vn (NumericalAnalysis.eucMpeStep Δt (MP ⊙ Pc a) (MD ⊙ Dc a) y) +
        Δt * ℓ y a tn) hCtrl
  change sel (P₁ y) (D₁ y) = sel (P₂ y) (D₂ y); rw [hP, hD]

/-- Discrete MPE reconstruction invariants (nonnegativity, mass `7 / 10`, subsimplex/hypercube
confinement, control continuity, and strict positivity) for the enzyme reaction benchmark. -/
theorem table1_enzyme_reconstructedTrajectory_invariants {κ : Type*} {R : ℝ} (t₀ : ℝ) {Δt : ℝ}
    (hR : 0 < R) (hΔt : 0 ≤ Δt) (ctrlGrid : Finset (EuclideanSpace ℝ (Fin 1)))
    (hCtrl : ctrlGrid.Nonempty)
    (hSub : (↑ctrlGrid : Set (EuclideanSpace ℝ (Fin 1))) ⊆ table1EnzymeControlSet)
    (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ) (V : ℕ → κ → ℝ) :
    let yStar := cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl table1EnzymeP table1EnzymeD
      (table1EnzymePc R) (table1EnzymeDc R) interp V table1EnzymeRunningCost table1EnzymeInitial
    let aStar := cpdsReconstructedControl t₀ Δt ctrlGrid hCtrl table1EnzymeP table1EnzymeD
      (table1EnzymePc R) (table1EnzymeDc R) interp V table1EnzymeRunningCost table1EnzymeInitial
    (∀ n : ℕ, aStar n ∈ table1EnzymeControlSet ∧ yStar n ∈ ODE.nonnegOrthant (Fin 3) ∧
      totalMass (yStar n) = 7 / 10 ∧ yStar n ∈ invariantSubsimplex table1EnzymeInitial ∧
      yStar n ∈ omegaZeroBox table1EnzymeInitial ∧
      ContinuousOn (fun a ↦ cpdsMpeFoot Δt table1EnzymeP table1EnzymeD
        (table1EnzymePc R) (table1EnzymeDc R) (yStar n) a) table1EnzymeControlSet) ∧
    (∀ y₀ : EuclideanSpace ℝ (Fin 3), (∀ k : Fin 3, 0 < y₀ k) → ∀ n : ℕ, ∀ k : Fin 3,
      0 < cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl table1EnzymeP table1EnzymeD
        (table1EnzymePc R) (table1EnzymeDc R) interp V table1EnzymeRunningCost y₀ n k) := by
  intro yStar aStar
  have hPDS : IsPDSRateSystem table1EnzymeP table1EnzymeD := isPDSRateSystem_michaelisMentenP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_le_one
  have hTmin : (0 : ℝ) < 26315 / 100 := by norm_num
  have hPc_set : ∀ a ∈ table1EnzymeControlSet, (table1EnzymePc R a).IsEntrywiseNonneg :=
    fun a ha ↦ Matrix.isEntrywiseNonneg_iff.mpr fun i j ↦
      michaelisMentenPc_nonneg (200 * R) (220 * R) (190 * R) R hTmin ha i j
  have hPcDc_set : ∀ a ∈ table1EnzymeControlSet, table1EnzymePc R a = (table1EnzymeDc R a)ᵀ :=
    fun _ _ ↦ by
      rw [table1EnzymePc_def, table1EnzymeDc_def, michaelisMentenDc_def, Matrix.transpose_transpose]
  have hPc : ∀ a ∈ ctrlGrid, (table1EnzymePc R a).IsEntrywiseNonneg :=
    fun a ha ↦ hPc_set a (hSub ha)
  have hPcDc : ∀ a ∈ ctrlGrid, table1EnzymePc R a = (table1EnzymeDc R a)ᵀ :=
    fun a ha ↦ hPcDc_set a (hSub ha)
  have hy₀_nn : table1EnzymeInitial ∈ ODE.nonnegOrthant (Fin 3) := by
    rw [table1EnzymeInitial_def]
    exact ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by fin_cases i <;> (change (0 : ℝ) ≤ _; norm_num)
  refine ⟨fun n ↦ ?_, fun y₀ hy₀ n k ↦ cpdsReconstructedTrajectory_pos t₀ ctrlGrid hCtrl interp V
    table1EnzymeRunningCost hΔt hPDS hy₀ hPc hPcDc n k⟩
  have hyn_nn := cpdsReconstructedTrajectory_mem_nonnegOrthant t₀ ctrlGrid hCtrl interp V
    table1EnzymeRunningCost hΔt hPDS hy₀_nn hPc hPcDc n
  exact ⟨hSub (cpdsReconstructedControl_mem ..), hyn_nn,
    (totalMass_cpdsReconstructedTrajectory t₀ ctrlGrid hCtrl interp V table1EnzymeRunningCost hΔt
      hPDS hy₀_nn hPc hPcDc n).trans totalMass_table1EnzymeInitial,
    cpdsReconstructedTrajectory_mem_invariantSubsimplex t₀ ctrlGrid hCtrl interp V
      table1EnzymeRunningCost hΔt hPDS hy₀_nn hPc hPcDc n,
    cpdsReconstructedTrajectory_mem_omegaZeroBox t₀ ctrlGrid hCtrl interp V table1EnzymeRunningCost
      hΔt hPDS hy₀_nn hPc hPcDc n,
    continuousOn_cpdsMpeFoot_control hΔt hPDS
      (continuousOn_michaelisMentenPc (200 * R) (220 * R) (190 * R) (37315 / 100) hR hTmin)
      (continuousOn_michaelisMentenDc (200 * R) (220 * R) (190 * R) (37315 / 100) hR hTmin)
      hPc_set hPcDc_set hyn_nn⟩

/-- Discrete MPE reconstruction invariants (strict compartment bounds, unit mass, deceased
monotonicity, unclamped `σ = 1/2` coincidence, and hypercube confinement) for the Table 3 SIRD
model (`Case Study 2`, `\label{tab:SIRD}`). -/
theorem table3_sird_reconstructedTrajectory_invariants {κ : Type*} (t₀ : ℝ) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (ctrlGrid : Finset (EuclideanSpace ℝ (Fin 1))) (hCtrl : ctrlGrid.Nonempty)
    (hSub : (↑ctrlGrid : Set (EuclideanSpace ℝ (Fin 1))) ⊆ npiControlSet)
    (interp : (κ → ℝ) → EuclideanSpace ℝ (Fin 4) → ℝ) (V : ℕ → κ → ℝ) :
    let rawP := sirdRawP (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000)
    let rawD := sirdRawD (32 / 100) 1 (1 / 2) (12 / 100) (294 / 10000) (94 / 10000)
    let yStar := cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl
      table3SirdP table3SirdD sirdPc sirdDc interp V table3SirdRunningCost table3SirdInitial
    let aStar := cpdsReconstructedControl t₀ Δt ctrlGrid hCtrl
      table3SirdP table3SirdD sirdPc sirdDc interp V table3SirdRunningCost table3SirdInitial
    let yStarRaw := cpdsReconstructedTrajectory t₀ Δt ctrlGrid hCtrl
      rawP rawD sirdPc sirdDc interp V table3SirdRunningCost table3SirdInitial
    let aStarRaw := cpdsReconstructedControl t₀ Δt ctrlGrid hCtrl
      rawP rawD sirdPc sirdDc interp V table3SirdRunningCost table3SirdInitial
    ∀ n : ℕ, (∀ k : Fin 4, 0 < yStar n k ∧ yStar n k < 1) ∧ totalMass (yStar n) = 1 ∧
      yStar n 3 ≤ yStar (n + 1) 3 ∧ 2 / 1000 ≤ yStar n 3 ∧ yStar n 1 ≤ 998 / 1000 ∧
      yStar n = yStarRaw n ∧ aStar n = aStarRaw n ∧ yStar n ∈ omegaZeroBox table3SirdInitial := by
  intro rawP rawD yStar aStar yStarRaw aStarRaw
  have hPDS : IsPDSRateSystem table3SirdP table3SirdD := isPDSRateSystem_sirdP 1 (2 / 1000)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hy₀_pos, hy₀_sim⟩ := table3SirdInitial_mem_massSimplex
  have hy₀_nn : table3SirdInitial ∈ ODE.nonnegOrthant (Fin 4) :=
    ODE.mem_nonnegOrthant_iff.mpr (ODE.mem_massSimplex_iff.mp hy₀_sim).1
  have hPc : ∀ a ∈ ctrlGrid, (sirdPc a).IsEntrywiseNonneg :=
    fun a ha ↦ sirdPc_isEntrywiseNonneg (hSub ha)
  have hPcDc : ∀ a ∈ ctrlGrid, sirdPc a = (sirdDc a)ᵀ := fun _ _ ↦ by
    rw [sirdDc_def, Matrix.transpose_transpose]
  have hpos (m : ℕ) (k : Fin 4) : 0 < yStar m k := cpdsReconstructedTrajectory_pos t₀ ctrlGrid
    hCtrl interp V table3SirdRunningCost hΔt hPDS hy₀_pos hPc hPcDc m k
  have hmass (m : ℕ) : totalMass (yStar m) = 1 :=
    (totalMass_cpdsReconstructedTrajectory t₀ ctrlGrid hCtrl interp V table3SirdRunningCost hΔt
      hPDS hy₀_nn hPc hPcDc m).trans totalMass_table3SirdInitial
  have hlt1 (m : ℕ) (k : Fin 4) : yStar m k < 1 :=
    (hmass m) ▸ apply_lt_totalMass_of_pos (by decide : 1 < 4) (hpos m) k
  have hbox (m : ℕ) : yStar m ∈ omegaZeroBox table3SirdInitial :=
    cpdsReconstructedTrajectory_mem_omegaZeroBox t₀ ctrlGrid hCtrl interp V table3SirdRunningCost
      hΔt hPDS hy₀_nn hPc hPcDc m
  have hd_step (m : ℕ) : yStar (m + 1) 3 = yStar m 3 + Δt * (294 / 10000) * yStar (m + 1) 1 := by
    have han : aStar m ∈ ctrlGrid := cpdsReconstructedControl_mem ..
    have hym_nn : yStar m ∈ ODE.nonnegOrthant (Fin 4) :=
      ODE.mem_nonnegOrthant_iff.mpr fun k ↦ (hpos m k).le
    have hsys := congr_fun (one_sub_smul_cpdsPatankarMatrix_mulVec_cpdsMpeFoot hΔt hPDS hym_nn
      (hPc _ han) (hPcDc _ han)) 3
    rw [show cpdsMpeFoot Δt table3SirdP table3SirdD sirdPc sirdDc (yStar m) (aStar m) =
        yStar (m + 1) from
      (cpdsReconstructedTrajectory_succ t₀ Δt ctrlGrid hCtrl table3SirdP table3SirdD sirdPc
        sirdDc interp V table3SirdRunningCost table3SirdInitial m).symm] at hsys
    change ∑ j : Fin 4,
      (1 - Δt • cpdsPatankarMatrix table3SirdP table3SirdD sirdPc sirdDc (yStar m) (aStar m)) 3 j *
        yStar (m + 1) j = yStar m 3 at hsys
    rw [Fin.sum_univ_four] at hsys
    have hm1_pos : 0 < yStar m 1 := hpos m 1
    have hcl1 : max 0 (min (yStar m 1) 1) = yStar m 1 := by
      rw [min_eq_left (hlt1 m 1).le, max_eq_right hm1_pos.le]
    have hM3 (j : Fin 4) : cpdsPatankarMatrix table3SirdP table3SirdD sirdPc sirdDc
        (yStar m) (aStar m) 3 j = if j = 1 then 294 / 10000 else 0 := by
      rw [cpdsPatankarMatrix_apply, table3SirdP_def, table3SirdD_def, sirdD_def, sirdP_def,
        sirdDc_def, sirdPc_def]
      fin_cases j
      · simp
      · simp only [Matrix.hadamard_apply, Matrix.of_apply, hcl1]
        change ((294 / 10000 : ℝ) * yStar m 1 * 1 - 0) * (yStar m 1)⁻¹ = 294 / 10000
        field_simp [hm1_pos.ne']; ring
      · simp
      · simp [Matrix.mulVec, dotProduct, Matrix.hadamard_apply, Matrix.of_apply, Function.swap]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, hM3] at hsys
    change (0 - Δt * 0) * yStar (m + 1) 0 + (0 - Δt * (294 / 10000)) * yStar (m + 1) 1 +
      (0 - Δt * 0) * yStar (m + 1) 2 + (1 - Δt * 0) * yStar (m + 1) 3 = yStar m 3 at hsys
    linarith
  have hd_mono (m : ℕ) : yStar m 3 ≤ yStar (m + 1) 3 := by
    rw [hd_step m]
    linarith [mul_nonneg (mul_nonneg hΔt (by norm_num : (0 : ℝ) ≤ 294 / 10000)) (hpos (m + 1) 1).le]
  have hd_ge (m : ℕ) : 2 / 1000 ≤ yStar m 3 := by
    induction m with
    | zero => change 2 / 1000 ≤ table3SirdInitial 3; rw [table3SirdInitial_def]; norm_num
    | succ m ih => exact ih.trans (hd_mono m)
  have hi_le (m : ℕ) : yStar m 1 ≤ 998 / 1000 := by
    have hsum := hmass m; rw [totalMass_def, Fin.sum_univ_four] at hsum
    linarith [(hpos m 0).le, (hpos m 2).le, hd_ge m]
  have hPD_raw (m : ℕ) : table3SirdP (yStar m) = rawP (yStar m) ∧
      table3SirdD (yStar m) = rawD (yStar m) := by
    have hboxm : yStar m ∈ ODE.boxCube (Fin 4) 0 1 := by
      simpa only [omegaZeroBox_eq_boxCube, totalMass_table3SirdInitial] using hbox m
    rw [table3SirdP_def, table3SirdD_def]; exact sirdP_eq_raw hboxm (by linarith [hi_le m])
  have ha_of_hy (m : ℕ) (hym : yStar m = yStarRaw m) : aStar m = aStarRaw m := by
    change cpdsFeedbackStepControl Δt (t₀ + (m : ℝ) * Δt) ctrlGrid hCtrl table3SirdP table3SirdD
        sirdPc sirdDc interp (V m) table3SirdRunningCost (yStar m) =
      cpdsFeedbackStepControl Δt (t₀ + (m : ℝ) * Δt) ctrlGrid hCtrl rawP rawD
        sirdPc sirdDc interp (V m) table3SirdRunningCost (yStarRaw m)
    rw [← hym]; exact cpdsFeedbackStepControl_congr_rates _ _ ctrlGrid hCtrl sirdPc sirdDc interp
      (V m) table3SirdRunningCost (hPD_raw m).1 (hPD_raw m).2
  have hy_eq (m : ℕ) : yStar m = yStarRaw m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change cpdsMpeFoot Δt table3SirdP table3SirdD sirdPc sirdDc (yStar m) (aStar m) =
        cpdsMpeFoot Δt rawP rawD sirdPc sirdDc (yStarRaw m) (aStarRaw m)
      simp only [cpdsMpeFoot_def]; rw [(hPD_raw m).1, (hPD_raw m).2, ih, ha_of_hy m ih]
  exact fun n ↦ ⟨fun k ↦ ⟨hpos n k, hlt1 n k⟩, hmass n, hd_mono n, hd_ge n, hi_le n,
    hy_eq n, ha_of_hy n (hy_eq n), hbox n⟩
end CaseStudyReconstructionInvariants
end Papers.arxiv_2501_13085
