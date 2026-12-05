module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# LCU-CPP Foundations and Hadamard Test

This module formalizes the Linear Combination of Unitaries via Classical Post-Processing
(LCU-CPP) integral identities from Section II.A (`subseq:pre_lcucpp`, `main.tex:119-191`) and
the Hadamard test quantum circuit and measurement statistics from Appendix A (`ap:hd`,
`main.tex:778-823`) of Kawamata–Mitarai–Fujii (`arXiv:2509.14451`).

## Main definitions

* `Papers.arxiv_2509_14451.hyperrect`: the $d$-dimensional hyperrectangle
  $V = \prod_{j=1}^d [a_j, b_j]$.
* `Papers.arxiv_2509_14451.hyperrectVolume`: the volume $|V| = \prod_{j=1}^d (b_j - a_j)$.
* `Papers.arxiv_2509_14451.hadamardTestOutputState`: the post-circuit bipartite density
  matrix of the Hadamard test circuit (Figs. 1 and 6).
* `Papers.arxiv_2509_14451.hadamardMeasure`: the $\{-1, +1\}$-valued Hadamard test outcome
  distribution $F_x(s)$ with $\Pr[s = +1] = (1 + x)/2$ and $\Pr[s = -1] = (1 - x)/2$.
* `Papers.arxiv_2509_14451.hadamardSampleMeasure`, `Papers.arxiv_2509_14451.sampleMean`:
  $K$ i.i.d. Hadamard test draws and their sample average $\nu = \frac{1}{K}\sum_{k=1}^K s_k$.

## Main results

* `Papers.arxiv_2509_14451.trace_lcu_eq_integral` and
  `Papers.arxiv_2509_14451.re_trace_lcu_eq_integral`: Eqs. (1)–(2) (`main.tex:131-134`),
  expressing $\mathrm{Tr}(F(A)\rho)$ as $\int_V f(\mathbf{t})\,\mathrm{Re}[\mathrm{Tr}(G\rho)]$.
* `Papers.arxiv_2509_14451.abs_re_trace_unitary_mul_densityMatrix_le_one`: for any unitary
  $U$ and density matrix $\rho$, $|\mathrm{Re}[\mathrm{Tr}(U\rho)]| \le 1$.
* `Papers.arxiv_2509_14451.hadamardTest_prob_plusOne` and
  `Papers.arxiv_2509_14451.hadamardTest_prob_minusOne`: exact measurement probabilities of
  the ancilla qubit in the Hadamard test quantum circuit.
* `Papers.arxiv_2509_14451.hadamardMeasure_expectation`,
  `Papers.arxiv_2509_14451.hadamardMeasure_variance`,
  `Papers.arxiv_2509_14451.hadamardSampleMean_expectation`, and
  `Papers.arxiv_2509_14451.hadamardSampleMean_variance`: Appendix A expectation and variance
  formulas (`main.tex:805-821`).
* `Papers.arxiv_2509_14451.mse_eq_variance_add_bias_sq`: general bias–variance MSE
  decomposition used for MC, Trapezoid, and QMC estimators.
-/

public section

namespace Papers.arxiv_2509_14451

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator Kronecker ComplexOrder ENNReal

/-! ### Hyperrectangular domains -/

/-- The $d$-dimensional closed hyperrectangle $V = \prod_{j=1}^d [a_j, b_j] \subseteq \mathbb{R}^d$.
Corresponds to `main.tex:127`. -/
def hyperrect {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j ↦ Set.Icc (a j) (b j)

/-- The Lebesgue volume $|V| = \prod_{j=1}^d (b_j - a_j)$ of the hyperrectangle
$V = \prod_{j=1}^d [a_j, b_j]$. Corresponds to `main.tex:127`. -/
def hyperrectVolume {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, (b j - a j)

/-- Membership characterization for `hyperrect`. -/
theorem mem_hyperrect_iff {d : ℕ} {a b x : Fin d → ℝ} :
    x ∈ hyperrect a b ↔ ∀ j : Fin d, x j ∈ Set.Icc (a j) (b j) := by
  simp only [hyperrect, Set.mem_univ_pi]

/-- A `0`-dimensional hyperrectangle is the entire space `Fin 0 → ℝ`. -/
theorem hyperrect_fin0 (a b : Fin 0 → ℝ) : hyperrect a b = Set.univ := by
  ext x; simp [mem_hyperrect_iff]

/-- Product formula for `hyperrectVolume`. -/
theorem hyperrectVolume_eq_prod {d : ℕ} (a b : Fin d → ℝ) :
    hyperrectVolume a b = ∏ j : Fin d, (b j - a j) := by
  unfold hyperrectVolume; rfl

/-- Recursive splitting of `hyperrectVolume` along coordinate `0`. -/
theorem hyperrectVolume_succ {d : ℕ} (a b : Fin (d + 1) → ℝ) :
    hyperrectVolume a b =
      (b 0 - a 0) * hyperrectVolume (fun j : Fin d ↦ a j.succ) (fun j : Fin d ↦ b j.succ) := by
  simp only [hyperrectVolume, Fin.prod_univ_succ]

/-- Every hyperrectangle is Borel measurable. -/
@[measurability]
theorem measurableSet_hyperrect {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (hyperrect a b) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Every hyperrectangle is compact. -/
theorem isCompact_hyperrect {d : ℕ} (a b : Fin d → ℝ) :
    IsCompact (hyperrect a b) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Nonnegativity of `hyperrectVolume` when `a j ≤ b j` for all coordinates. -/
theorem hyperrectVolume_nonneg {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) :
    0 ≤ hyperrectVolume a b :=
  Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hab j)

/-- Positivity of `hyperrectVolume` when `a j < b j` for all coordinates. -/
theorem hyperrectVolume_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    0 < hyperrectVolume a b :=
  Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab j)

/-- The Lebesgue measure of `hyperrect a b` equals `ENNReal.ofReal (hyperrectVolume a b)` when
`a j ≤ b j` for all `j`. -/
theorem volume_hyperrect {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) :
    volume (hyperrect a b) = ENNReal.ofReal (hyperrectVolume a b) := by
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
      (Set.univ.pi fun j ↦ Set.Icc (a j) (b j)) = ENNReal.ofReal (hyperrectVolume a b)
  rw [Measure.pi_pi, hyperrectVolume,
    ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hab j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.volume_Icc]

/-- The real-valued Lebesgue volume of `hyperrect a b` equals `hyperrectVolume a b`. -/
theorem volume_real_hyperrect {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j) :
    volume.real (hyperrect a b) = hyperrectVolume a b := by
  rw [Measure.real, volume_hyperrect hab,
    ENNReal.toReal_ofReal (hyperrectVolume_nonneg hab)]

/-! ### LCU-CPP integral trace identities (Section II.A) -/

/-- The trace of a product of two Hermitian matrices has zero imaginary part, in particular
for any Hermitian operator `B` and density matrix `ρ` (`main.tex:134`). -/
theorem trace_hermitian_mul_densityMatrix_im_eq_zero {ι : Type*} [Fintype ι]
    {B ρ : Matrix ι ι ℂ} (hB : B.IsHermitian) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (B * ρ).trace.im = 0 := by
  have hρH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hconj : star (B * ρ).trace = (B * ρ).trace := by
    calc
      star (B * ρ).trace = ((B * ρ)ᴴ).trace := (Matrix.trace_conjTranspose (B * ρ)).symm
      _ = (ρᴴ * Bᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (ρ * B).trace := by rw [hρH.eq, hB.eq]
      _ = (B * ρ).trace := Matrix.trace_mul_comm ρ B
  exact Complex.conj_eq_iff_im.mp hconj

/-- For Hermitian `B` and density matrix `ρ`, `Tr(B ρ)` is real (`main.tex:134`). -/
theorem trace_hermitian_mul_densityMatrix_eq_ofReal {ι : Type*} [Fintype ι]
    {B ρ : Matrix ι ι ℂ} (hB : B.IsHermitian) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (B * ρ).trace = ((B * ρ).trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using trace_hermitian_mul_densityMatrix_im_eq_zero hB hρ

private noncomputable def traceMulCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (X * ρ).trace
      map_add' := fun X Y ↦ by rw [add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        simp only [RingHom.id_apply, smul_mul_assoc, Matrix.trace_smul] }

/-- **LCU-CPP trace identity** (Eq. (2), `main.tex:131`): if
`F = ∫ t in V, (f t : ℂ) • G t`, then `Tr(F ρ) = ∫ t in V, (f t : ℂ) * Tr(G t * ρ)`. -/
theorem trace_lcu_eq_integral {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {V : Set α} {f : α → ℝ} {G : α → Matrix ι ι ℂ}
    {F ρ : Matrix ι ι ℂ}
    (hF : F = ∫ t in V, (f t : ℂ) • G t ∂μ)
    (hint : IntegrableOn (fun t ↦ (f t : ℂ) • G t) V μ) :
    (F * ρ).trace = ∫ t in V, (f t : ℂ) * (G t * ρ).trace ∂μ := by
  let L := traceMulCLM ρ
  have hmap := L.integral_comp_comm hint
  change L F = _
  rw [hF, ← hmap]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  change (((f t : ℂ) • G t) * ρ).trace = (f t : ℂ) * (G t * ρ).trace
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- **Real-part LCU-CPP identity** (`main.tex:134`): if `F = ∫ t in V, (f t : ℂ) • G t`, then
`Re[Tr(F ρ)] = ∫ t in V, f t * Re[Tr(G t * ρ)]`. -/
theorem re_trace_lcu_eq_integral {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {V : Set α} {f : α → ℝ} {G : α → Matrix ι ι ℂ}
    {F ρ : Matrix ι ι ℂ}
    (hF : F = ∫ t in V, (f t : ℂ) • G t ∂μ)
    (hint : IntegrableOn (fun t ↦ (f t : ℂ) • G t) V μ) :
    (F * ρ).trace.re = ∫ t in V, f t * (G t * ρ).trace.re ∂μ := by
  have htr := trace_lcu_eq_integral (ρ := ρ) hF hint
  have hint_tr : IntegrableOn (fun t ↦ (f t : ℂ) * (G t * ρ).trace) V μ := by
    have hcomp := (traceMulCLM ρ).integrable_comp hint
    refine hcomp.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    change (((f t : ℂ) • G t) * ρ).trace = (f t : ℂ) * (G t * ρ).trace
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr]
  change Complex.reCLM (∫ t in V, (f t : ℂ) * (G t * ρ).trace ∂μ) = _
  rw [← Complex.reCLM.integral_comp_comm hint_tr]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [Complex.mul_re]

/-- If `F` is Hermitian and `ρ` is a density matrix, the LCU-CPP integral representation yields
`Tr(F ρ) = (∫ t in V, f t * Re[Tr(G t * ρ)] : ℂ)` (`main.tex:134`). -/
theorem trace_lcu_eq_ofReal_integral_re {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [DecidableEq ι] {μ : Measure α} {V : Set α} {f : α → ℝ} {G : α → Matrix ι ι ℂ}
    {F ρ : Matrix ι ι ℂ} (hFH : F.IsHermitian) (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hF : F = ∫ t in V, (f t : ℂ) • G t ∂μ)
    (hint : IntegrableOn (fun t ↦ (f t : ℂ) • G t) V μ) :
    (F * ρ).trace = ((∫ t in V, f t * (G t * ρ).trace.re ∂μ : ℝ) : ℂ) := by
  rw [trace_hermitian_mul_densityMatrix_eq_ofReal hFH hρ,
    re_trace_lcu_eq_integral hF hint]

/-- For any unitary matrix `U` and density matrix `ρ`, `‖Tr(U ρ)‖ ≤ 1`. -/
theorem norm_trace_unitary_mul_densityMatrix_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ‖(U * ρ).trace‖ ≤ 1 := by
  have hρH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  set Q : Matrix ι ι ℂ := (hρH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hQunit : Q ∈ Matrix.unitaryGroup ι ℂ := hρH.eigenvectorUnitary.property
  have hQmul : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQunit
  have hspec : ρ = Q * Matrix.diagonal (fun i ↦ (hρH.eigenvalues i : ℂ)) * Qᴴ := by
    simpa [Q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using
      hρH.spectral_theorem
  have htr : (U * ρ).trace =
      ∑ i : ι, (hρH.eigenvalues i : ℂ) * (Qᴴ * U * Q) i i := by
    calc
      (U * ρ).trace = (U * (Q * Matrix.diagonal (fun i ↦ (hρH.eigenvalues i : ℂ)) * Qᴴ)).trace :=
        congrArg (fun X ↦ (U * X).trace) hspec
      _ = (Qᴴ * U * Q * Matrix.diagonal (fun i ↦ (hρH.eigenvalues i : ℂ))).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
        simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (hρH.eigenvalues i : ℂ) * (Qᴴ * U * Q) i i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
        refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have heig_nonneg : ∀ i : ι, 0 ≤ hρH.eigenvalues i := hρ.posSemidef.eigenvalues_nonneg
  have heig_sum : ∑ i : ι, hρH.eigenvalues i = 1 := by
    have hsumC : (∑ i : ι, (hρH.eigenvalues i : ℂ)) = 1 := by
      simpa [hρ.trace_eq_one] using hρH.trace_eq_sum_eigenvalues.symm
    have := congrArg Complex.re hsumC
    simpa using this
  have hQUQ_unit : Qᴴ * U * Q ∈ Matrix.unitaryGroup ι ℂ := by
    have hQh : Qᴴ ∈ Matrix.unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      simpa [star_eq_conjTranspose] using hQmul
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hQh hU) hQunit
  have hdiag_le : ∀ i : ι, ‖(Qᴴ * U * Q) i i‖ ≤ 1 := fun i ↦
    entry_norm_bound_of_unitary hQUQ_unit i i
  calc
    ‖(U * ρ).trace‖ = ‖∑ i : ι, (hρH.eigenvalues i : ℂ) * (Qᴴ * U * Q) i i‖ := by rw [htr]
    _ ≤ ∑ i : ι, ‖(hρH.eigenvalues i : ℂ) * (Qᴴ * U * Q) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, hρH.eigenvalues i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nonneg i)]
      exact mul_le_of_le_one_right (heig_nonneg i) (hdiag_le i)
    _ = 1 := heig_sum

/-- For any unitary matrix `U` and density matrix `ρ`, `|Re[Tr(U ρ)]| ≤ 1`, ensuring that
`x = Re[Tr(U ρ)]` lies in `[-1, 1]` as required by Appendix A (`main.tex:794`). -/
theorem abs_re_trace_unitary_mul_densityMatrix_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    |(U * ρ).trace.re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_trace_unitary_mul_densityMatrix_le_one hU hρ)

/-- Membership form: `Re[Tr(U ρ)] ∈ [-1, 1]` for unitary `U` and density matrix `ρ`. -/
theorem re_trace_unitary_mul_densityMatrix_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    (U * ρ).trace.re ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_re_trace_unitary_mul_densityMatrix_le_one hU hρ)

/-! ### Quantum circuit model of the Hadamard test (Figs. 1 and 6) -/

/-- Controlled-`U` gate on `Bool × ι`, acting as `1` when the ancilla qubit is `false` (`|0⟩`)
and as `U` when the ancilla qubit is `true` (`|1⟩`). -/
def controlledUnitary {ι : Type*} [DecidableEq ι] (U : Matrix ι ι ℂ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Matrix.single false false (1 : ℂ) ⊗ₖ (1 : Matrix ι ι ℂ) +
    Matrix.single true true (1 : ℂ) ⊗ₖ U

private lemma bool_single_mul_of_ne (a b c d : Bool) (hbc : b ≠ c) (x y : ℂ) :
    Matrix.single a b x * Matrix.single c d y = 0 := by
  ext p q
  simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;> simp_all

private lemma bool_trace_single_of_ne (a b : Bool) (hab : a ≠ b) (x : ℂ) :
    (Matrix.single a b x).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, Matrix.single, Matrix.of_apply]
  cases a <;> cases b <;> simp_all

/-- The controlled-`U` gate is unitary whenever `U` is unitary. -/
theorem controlledUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    controlledUnitary U ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU1 : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  simp only [controlledUnitary, star_eq_conjTranspose, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_single, conjTranspose_one, star_one, add_mul, mul_add, ← mul_kronecker_mul,
    single_mul_single_same, bool_single_mul_of_ne _ _ _ _ (by decide : false ≠ true),
    bool_single_mul_of_ne _ _ _ _ (by decide : true ≠ false), zero_kronecker, mul_one, one_mul,
    hU1, add_zero, zero_add]
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [Matrix.one_apply, Matrix.single]

/-- The Hadamard gate acting on the ancilla qubit tensored with the identity on the system
register (`H ⊗ I`), using `Cslib.Quantum.Gate.hadamardMatrix`. -/
noncomputable def hadamardAncillaGate (ι : Type*) [DecidableEq ι] :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Cslib.Quantum.Gate.hadamardMatrix ⊗ₖ (1 : Matrix ι ι ℂ)

/-- The Hadamard test circuit unitary `(H ⊗ I) (c-U) (H ⊗ I)` from Figs. 1 and 6
(`main.tex:185-188, 785-788`). -/
noncomputable def hadamardTestCircuitUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  hadamardAncillaGate ι * controlledUnitary U * hadamardAncillaGate ι

/-- The ancilla pure state `|0⟩⟨0|` on `Bool`. -/
def ancillaZeroState : Matrix Bool Bool ℂ :=
  Matrix.single false false (1 : ℂ)

/-- The ancilla state `|0⟩⟨0|` is a density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_ancillaZeroState :
    Cslib.Quantum.IsDensityMatrix ancillaZeroState := by
  have heq : ancillaZeroState =
      Cslib.Quantum.pureState (EuclideanSpace.single false (1 : ℂ)) := by
    ext b₁ b₂
    cases b₁ <;> cases b₂ <;> simp [ancillaZeroState, Cslib.Quantum.pureState_apply,
      EuclideanSpace.single, Matrix.single]
  rw [heq]
  exact Cslib.Quantum.isDensityMatrix_pureState (by simp)

/-- The post-circuit bipartite state of the Hadamard test circuit applied to `|0⟩⟨0| ⊗ ρ`. -/
noncomputable def hadamardTestOutputState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U ρ : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  hadamardTestCircuitUnitary U * (ancillaZeroState ⊗ₖ ρ) * (hadamardTestCircuitUnitary U)ᴴ

private theorem hadamardAncillaGate_mem_unitaryGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    hadamardAncillaGate ι ∈ Matrix.unitaryGroup (Bool × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hH : Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrixᴴ = 1 := by
    simpa [star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  rw [hadamardAncillaGate, star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, hH, mul_one, one_kronecker_one]

/-- The Hadamard test circuit unitary belongs to the unitary group when `U` is unitary. -/
theorem hadamardTestCircuitUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    hadamardTestCircuitUnitary U ∈ Matrix.unitaryGroup (Bool × ι) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _ (hadamardAncillaGate_mem_unitaryGroup ι)
      (controlledUnitary_mem_unitaryGroup hU))
    (hadamardAncillaGate_mem_unitaryGroup ι)

private lemma hadamardMatrix_entry (b₁ b₂ : Bool) :
    Cslib.Quantum.Gate.hadamardMatrix b₁ b₂ =
      (if b₁ && b₂ then (-1 : ℂ) else 1) * ((Real.sqrt 2 : ℂ)⁻¹) := by
  cases b₁ <;> cases b₂ <;> simp [Cslib.Quantum.Gate.hadamardMatrix]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  rfl

private lemma hadamardTestCircuitUnitary_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) :
    hadamardTestCircuitUnitary U =
      Matrix.single false false ((2 : ℂ)⁻¹) ⊗ₖ (1 + U) +
      Matrix.single false true ((2 : ℂ)⁻¹) ⊗ₖ (1 - U) +
      Matrix.single true false ((2 : ℂ)⁻¹) ⊗ₖ (1 - U) +
      Matrix.single true true ((2 : ℂ)⁻¹) ⊗ₖ (1 + U) := by
  have hH0 : Cslib.Quantum.Gate.hadamardMatrix * Matrix.single false false (1 : ℂ) *
      Cslib.Quantum.Gate.hadamardMatrix =
      Matrix.of (fun _ _ : Bool ↦ (2 : ℂ)⁻¹) := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply, Matrix.single]
    cases b₁ <;> cases b₂ <;> simp [hadamardMatrix_entry, inv_sqrt_two_mul_self]
  have hH1 : Cslib.Quantum.Gate.hadamardMatrix * Matrix.single true true (1 : ℂ) *
      Cslib.Quantum.Gate.hadamardMatrix =
      Matrix.of (fun b₁ b₂ : Bool ↦ if b₁ = b₂ then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹) := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.of_apply, Matrix.single]
    cases b₁ <;> cases b₂ <;> simp [hadamardMatrix_entry, inv_sqrt_two_mul_self]
  rw [hadamardTestCircuitUnitary, hadamardAncillaGate, controlledUnitary]
  simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul, hH0, hH1]
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;>
    simp [Matrix.single, Matrix.of_apply] <;> ring

private lemma hadamardTest_ancilla_block_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (b : Bool) :
    ((Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        hadamardTestOutputState U ρ).trace =
      (((1 + (if b then -(1 : ℝ) else 1) * (U * ρ).trace.re) / 2 : ℝ) : ℂ) := by
  set P := (1 : Matrix ι ι ℂ) + U
  set M := (1 : Matrix ι ι ℂ) - U
  have hH : hadamardTestCircuitUnitary U =
      Matrix.single false false ((2 : ℂ)⁻¹) ⊗ₖ P +
      Matrix.single false true ((2 : ℂ)⁻¹) ⊗ₖ M +
      Matrix.single true false ((2 : ℂ)⁻¹) ⊗ₖ M +
      Matrix.single true true ((2 : ℂ)⁻¹) ⊗ₖ P :=
    hadamardTestCircuitUnitary_eq U
  have hρH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hU1 : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have htr_UρU : (U * ρ * Uᴴ).trace = 1 := by
    rw [Matrix.trace_mul_cycle, hU1, one_mul, hρ.trace_eq_one]
  have htr_ρUh : (ρ * Uᴴ).trace = star (U * ρ).trace := by
    calc
      (ρ * Uᴴ).trace = (ρᴴ * Uᴴ).trace := by rw [hρH.eq]
      _ = ((U * ρ)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = star (U * ρ).trace := Matrix.trace_conjTranspose (U * ρ)
  have hsum_re : (U * ρ).trace + star (U * ρ).trace = (2 * (U * ρ).trace.re : ℂ) := by
    simpa [Complex.star_def] using Complex.add_conj (U * ρ).trace
  have htrP : (P * ρ * Pᴴ).trace = 2 + 2 * ((U * ρ).trace.re : ℂ) := by
    simp only [P, conjTranspose_add, conjTranspose_one, add_mul, mul_add, one_mul, mul_one,
      Matrix.trace_add, hρ.trace_eq_one, htr_UρU, htr_ρUh]
    have : (1 : ℂ) + (U * ρ).trace + (star (U * ρ).trace + 1) =
        2 + ((U * ρ).trace + star (U * ρ).trace) := by ring
    rw [this, hsum_re]
  have htrM : (M * ρ * Mᴴ).trace = 2 - 2 * ((U * ρ).trace.re : ℂ) := by
    simp only [M, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one,
      Matrix.trace_sub, hρ.trace_eq_one, htr_UρU, htr_ρUh]
    have : (1 : ℂ) - (U * ρ).trace - (star (U * ρ).trace - 1) =
        2 - ((U * ρ).trace + star (U * ρ).trace) := by ring
    rw [this, hsum_re]
  have hstep1 : hadamardTestCircuitUnitary U * (ancillaZeroState ⊗ₖ ρ) =
      Matrix.single false false ((2 : ℂ)⁻¹) ⊗ₖ (P * ρ) +
      Matrix.single true false ((2 : ℂ)⁻¹) ⊗ₖ (M * ρ) := by
    rw [hH, ancillaZeroState]
    simp only [add_mul, ← mul_kronecker_mul, single_mul_single_same,
      bool_single_mul_of_ne _ _ _ _ (by decide : true ≠ false), zero_kronecker, mul_one, add_zero]
  have hstep2 : (Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *
      hadamardTestOutputState U ρ =
      match b with
      | false =>
          Matrix.single false false ((4 : ℂ)⁻¹) ⊗ₖ (P * ρ * Pᴴ) +
          Matrix.single false true ((4 : ℂ)⁻¹) ⊗ₖ (P * ρ * Mᴴ)
      | true =>
          Matrix.single true false ((4 : ℂ)⁻¹) ⊗ₖ (M * ρ * Pᴴ) +
          Matrix.single true true ((4 : ℂ)⁻¹) ⊗ₖ (M * ρ * Mᴴ) := by
    rw [hadamardTestOutputState, hstep1, hH]
    cases b <;>
      simp only [conjTranspose_add, conjTranspose_kronecker, conjTranspose_single,
        star_inv₀, star_ofNat, mul_add, add_mul, ← mul_kronecker_mul,
        single_mul_single_same,
        bool_single_mul_of_ne _ _ _ _ (by decide : false ≠ true),
        bool_single_mul_of_ne _ _ _ _ (by decide : true ≠ false),
        zero_kronecker, one_mul, add_zero, zero_add] <;>
      norm_num
  rw [hstep2]
  cases b
  · simp only [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_single_eq_same,
      bool_trace_single_of_ne _ _ (by decide : false ≠ true), zero_mul, add_zero,
      htrP, Bool.false_eq_true, ↓reduceIte, one_mul]
    push_cast
    ring
  · simp only [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_single_eq_same,
      bool_trace_single_of_ne _ _ (by decide : true ≠ false), zero_mul, zero_add,
      htrM, ↓reduceIte, neg_mul, one_mul]
    push_cast
    ring

/-- **Hadamard test outcome `+1` probability** (Figs. 1 and 6, `main.tex:189, 789`):
measuring the ancilla qubit of `hadamardTestOutputState U ρ` in the computational basis yields
`|0⟩` (outcome `+1`) with probability `(1 + Re[Tr(U ρ)]) / 2`. -/
theorem hadamardTest_prob_plusOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ((Matrix.single false false (1 : ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        hadamardTestOutputState U ρ).trace =
      (((1 + (U * ρ).trace.re) / 2 : ℝ) : ℂ) := by
  simpa using hadamardTest_ancilla_block_trace hU hρ false

/-- **Hadamard test outcome `-1` probability** (Figs. 1 and 6, `main.tex:189, 789`):
measuring the ancilla qubit of `hadamardTestOutputState U ρ` in the computational basis yields
`|1⟩` (outcome `-1`) with probability `(1 - Re[Tr(U ρ)]) / 2`. -/
theorem hadamardTest_prob_minusOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U ρ : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ((Matrix.single true true (1 : ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) *
        hadamardTestOutputState U ρ).trace =
      (((1 - (U * ρ).trace.re) / 2 : ℝ) : ℂ) := by
  simpa [sub_eq_add_neg] using hadamardTest_ancilla_block_trace hU hρ true

/-! ### Hadamard test probability distribution $F_x(s)$ and sample mean (Appendix A) -/

/-- The `+1` probability parameter `(1 + x) / 2` clamped into `[0, 1]`, agreeing with
`(1 + x) / 2` whenever `x ∈ [-1, 1]`. -/
noncomputable def hadamardProb (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 ((1 + x) / 2)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- For `x ∈ [-1, 1]`, `hadamardProb x = (1 + x) / 2`. -/
theorem hadamardProb_coe_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (hadamardProb x : ℝ) = (1 + x) / 2 := by
  have h0 : 0 ≤ (1 + x) / 2 := by linarith [hx.1]
  have h1 : (1 + x) / 2 ≤ 1 := by linarith [hx.2]
  simp [hadamardProb, min_eq_right h1, max_eq_right h0]

/-- Measurability of `hadamardProb`. -/
@[fun_prop]
theorem measurable_hadamardProb : Measurable hadamardProb := by
  refine Measurable.subtype_mk ?_
  have hlin : Measurable fun x : ℝ ↦ (1 + x) / 2 :=
    (measurable_const.add measurable_id).div_const 2
  exact measurable_const.max (measurable_const.min hlin)

/-- The Hadamard test measurement distribution $F_x(s)$ on $\{-1, +1\} \subset \mathbb{R}$
(Appendix A, Eq. `eq:ap_b_distribution`, `main.tex:797-801`), constructed from Mathlib's
`ProbabilityTheory.bernoulliMeasure`. -/
noncomputable def hadamardMeasure (x : ℝ) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℝ) (-1 : ℝ) (hadamardProb x)

/-- `hadamardMeasure x` is a probability measure for every `x : ℝ`. -/
instance instIsProbabilityMeasureHadamardMeasure (x : ℝ) :
    IsProbabilityMeasure (hadamardMeasure x) := by
  unfold hadamardMeasure
  infer_instance

/-- Probability of outcome `+1` under `hadamardMeasure x` (`main.tex:800`). -/
theorem hadamardMeasure_real_singleton_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (hadamardMeasure x).real {(1 : ℝ)} = (1 + x) / 2 := by
  rw [hadamardMeasure,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem (hadamardProb x)
      (measurableSet_singleton 1) (Set.mem_singleton 1) (by norm_num),
    hadamardProb_coe_of_mem_Icc hx]

/-- Probability of outcome `-1` under `hadamardMeasure x` (`main.tex:799`). -/
theorem hadamardMeasure_real_singleton_neg_one {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (hadamardMeasure x).real {(-1 : ℝ)} = (1 - x) / 2 := by
  rw [hadamardMeasure,
    ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem (hadamardProb x)
      (measurableSet_singleton (-1)) (by norm_num) (Set.mem_singleton (-1)),
    hadamardProb_coe_of_mem_Icc hx]
  ring

/-- Every function on `ℝ` is integrable against `hadamardMeasure x`. -/
theorem integrable_hadamardMeasure (x : ℝ) (φ : ℝ → ℝ) :
    Integrable φ (hadamardMeasure x) :=
  ProbabilityTheory.integrable_bernoulliMeasure 1 (-1) (hadamardProb x) φ

/-- Every measurable function on `ℝ` belongs to `L^2(hadamardMeasure x)` (in fact `L^p`). -/
theorem memLp_id_hadamardMeasure (x : ℝ) :
    MemLp (id : ℝ → ℝ) 2 (hadamardMeasure x) := by
  refine memLp_two_iff_integrable_sq (measurable_id.aestronglyMeasurable) |>.mpr ?_
  exact integrable_hadamardMeasure x (fun s ↦ s ^ 2)

/-- Integral of any function `φ : ℝ → ℝ` against `hadamardMeasure x` for `x ∈ [-1, 1]`. -/
theorem integral_hadamardMeasure {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) (φ : ℝ → ℝ) :
    ∫ s, φ s ∂hadamardMeasure x =
      ((1 + x) / 2) * φ 1 + ((1 - x) / 2) * φ (-1) := by
  rw [hadamardMeasure, ProbabilityTheory.integral_bernoulliMeasure,
    hadamardProb_coe_of_mem_Icc hx]
  simp only [smul_eq_mul]
  ring

/-- **Expected value of a single Hadamard test outcome** (Appendix A, `main.tex:805`):
$\mathrm{Ex}[s] = x$. -/
theorem hadamardMeasure_expectation {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ s, s ∂hadamardMeasure x = x := by
  rw [integral_hadamardMeasure hx (fun s ↦ s)]
  ring

/-- Second moment of a Hadamard test outcome: $\mathrm{Ex}[s^2] = 1$. -/
theorem hadamardMeasure_secondMoment {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ s, s ^ 2 ∂hadamardMeasure x = 1 := by
  rw [integral_hadamardMeasure hx (fun s ↦ s ^ 2)]
  ring

/-- **Variance of a single Hadamard test outcome** (Appendix A, Eq. `eq:ap_basic_var`,
`main.tex:807`): $\mathrm{Var}[s] = (1 + x)(1 - x) = 1 - x^2$. -/
theorem hadamardMeasure_variance {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (id : ℝ → ℝ) (hadamardMeasure x) = (1 + x) * (1 - x) := by
  rw [ProbabilityTheory.variance_eq_sub (memLp_id_hadamardMeasure x)]
  change (∫ s, s ^ 2 ∂hadamardMeasure x) - (∫ s, s ∂hadamardMeasure x) ^ 2 = _
  rw [hadamardMeasure_secondMoment hx, hadamardMeasure_expectation hx]
  ring

/-- Equivalent variance form $\mathrm{Var}[s] = 1 - x^2$. -/
theorem hadamardMeasure_variance_eq_one_sub_sq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (id : ℝ → ℝ) (hadamardMeasure x) = 1 - x ^ 2 := by
  rw [hadamardMeasure_variance hx]
  ring

/-- Product probability measure for `K` i.i.d. Hadamard test outcomes with parameter `x`. -/
noncomputable def hadamardSampleMeasure (K : ℕ) (x : ℝ) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ : Fin K ↦ hadamardMeasure x

/-- `hadamardSampleMeasure K x` is a probability measure. -/
instance instIsProbabilityMeasureHadamardSampleMeasure (K : ℕ) (x : ℝ) :
    IsProbabilityMeasure (hadamardSampleMeasure K x) := by
  unfold hadamardSampleMeasure
  infer_instance

private def signVec (M : ℕ) (σ : Fin M → Bool) : Fin M → ℝ :=
  fun m ↦ if σ m then 1 else -1

private noncomputable def hadamardAtomWeight (x : ℝ) (b : Bool) : ℝ≥0∞ :=
  if b then ENNReal.ofReal (hadamardProb x : ℝ)
  else ENNReal.ofReal (1 - (hadamardProb x : ℝ))

private noncomputable def hadamardVecWeight (M : ℕ) (x : ℝ) (σ : Fin M → Bool) : ℝ≥0∞ :=
  ∏ m : Fin M, hadamardAtomWeight x (σ m)

private lemma hadamardAtomWeight_true (x : ℝ) :
    hadamardAtomWeight x true = (unitInterval.toNNReal (hadamardProb x) : ℝ≥0∞) := by
  simp only [hadamardAtomWeight, ↓reduceIte, ENNReal.ofReal]
  congr 1
  ext
  simp [Real.coe_toNNReal _ (hadamardProb x).2.1]

private lemma hadamardAtomWeight_false (x : ℝ) :
    hadamardAtomWeight x false =
      (unitInterval.toNNReal (unitInterval.symm (hadamardProb x)) : ℝ≥0∞) := by
  simp only [hadamardAtomWeight, Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal]
  congr 1
  ext
  have hnn : 0 ≤ 1 - (hadamardProb x : ℝ) := sub_nonneg.mpr (hadamardProb x).2.2
  simp [Real.coe_toNNReal _ hnn, unitInterval.coe_symm_eq]

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α] (s : Finset β)
    (μ : β → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma hadamardMeasure_apply_eq (x : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] :
    hadamardMeasure x s =
      hadamardAtomWeight x true * (if (1 : ℝ) ∈ s then 1 else 0) +
      hadamardAtomWeight x false * (if (-1 : ℝ) ∈ s then 1 else 0) := by
  rw [hadamardAtomWeight_true, hadamardAtomWeight_false, hadamardMeasure,
    ProbabilityTheory.bernoulliMeasure_apply (hadamardProb x) hs]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (-1 : ℝ) ∈ s
  · simp only [h1, h2, ↓reduceIte, mul_one]
    have hsum : unitInterval.toNNReal (hadamardProb x) +
        unitInterval.toNNReal (unitInterval.symm (hadamardProb x)) = 1 := by
      ext; simp
    rw [← ENNReal.coe_add, hsum, ENNReal.coe_one]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private lemma hadamardSampleMeasure_eq_sum_dirac (M : ℕ) (x : ℝ) :
    hadamardSampleMeasure M x =
      ∑ σ : Fin M → Bool, hadamardVecWeight M x σ • Measure.dirac (signVec M σ) := by
  classical
  unfold hadamardSampleMeasure
  refine Measure.pi_eq (μ := fun _ : Fin M ↦ hadamardMeasure x) fun s hs ↦ ?_
  rw [measure_finset_sum_apply]
  have hterm : ∀ σ : Fin M → Bool,
      (hadamardVecWeight M x σ • Measure.dirac (signVec M σ)) (Set.univ.pi s) =
        ∏ m : Fin M,
          hadamardAtomWeight x (σ m) *
            (if (if σ m then (1 : ℝ) else -1) ∈ s m then 1 else 0) := by
    intro σ
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
      Set.indicator_apply, Pi.one_apply, hadamardVecWeight, Finset.prod_mul_distrib]
    congr 1
    by_cases hmem : signVec M σ ∈ Set.univ.pi s
    · have hall : ∀ m : Fin M, (if σ m then (1 : ℝ) else -1) ∈ s m := fun m ↦
        hmem m (Set.mem_univ m)
      simp [hmem, hall]
    · simp only [hmem, ↓reduceIte]
      simp only [Set.mem_univ_pi, not_forall, signVec] at hmem
      obtain ⟨m₀, hm₀⟩ := hmem
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun m b ↦
    hadamardAtomWeight x b * (if (if b then (1 : ℝ) else -1) ∈ s m then 1 else 0))]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_bool, hadamardMeasure_apply_eq x (hs m)]
  simp [add_comm]

/-- The map `x ↦ hadamardSampleMeasure M x` is measurable into `Measure (Fin M → ℝ)`. -/
@[fun_prop]
theorem measurable_hadamardSampleMeasure (M : ℕ) :
    Measurable fun x : ℝ ↦ hadamardSampleMeasure M x := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hfun : (fun x : ℝ ↦ hadamardSampleMeasure M x s) =
      fun x : ℝ ↦ ∑ σ : Fin M → Bool,
        hadamardVecWeight M x σ * Measure.dirac (signVec M σ) s := by
    ext x
    rw [hadamardSampleMeasure_eq_sum_dirac, measure_finset_sum_apply]
    simp [smul_eq_mul]
  rw [hfun]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.mul ?_ measurable_const
  refine Finset.measurable_prod _ fun m _ ↦ ?_
  have hp : Measurable fun x : ℝ ↦ (hadamardProb x : ℝ) :=
    continuous_subtype_val.measurable.comp measurable_hadamardProb
  cases σ m
  · simp only [hadamardAtomWeight, Bool.false_eq_true, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp (measurable_const.sub hp)
  · simp only [hadamardAtomWeight, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp hp

/-- Every coordinate of `hadamardSampleMeasure M x` has absolute value at most `1` a.e. -/
theorem hadamardSampleMeasure_ae_abs_le_one (M : ℕ) (x : ℝ) :
    ∀ᵐ s ∂hadamardSampleMeasure M x, ∀ m : Fin M, |s m| ≤ 1 := by
  rw [ae_iff]
  have hsub : {s : Fin M → ℝ | ¬∀ m : Fin M, |s m| ≤ 1} ⊆
      (Set.range (signVec M))ᶜ := by
    intro s hs hrange
    obtain ⟨σ, rfl⟩ := hrange
    apply hs
    intro m
    simp only [signVec]
    cases h : σ m <;> simp
  refine measure_mono_null hsub ?_
  rw [hadamardSampleMeasure_eq_sum_dirac, measure_finset_sum_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _
    (Set.Finite.measurableSet (Set.finite_range _)).compl, Set.indicator_of_notMem]
  · simp
  · simp

/-- Sample average estimator $\nu = \frac{1}{K}\sum_{k=1}^K s_k$ (Appendix A,
`main.tex:813`). -/
noncomputable def sampleMean (K : ℕ) (s : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, s k

/-- `sampleMean K` is measurable. -/
@[fun_prop]
theorem measurable_sampleMean (K : ℕ) : Measurable (sampleMean K) := by
  unfold sampleMean
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k)

/-- If every entry satisfies `|s k| ≤ C` (`0 ≤ C`), then `|sampleMean K s| ≤ C`. -/
theorem abs_sampleMean_le_of_forall_abs_le {K : ℕ} {s : Fin K → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hs : ∀ k : Fin K, |s k| ≤ C) :
    |sampleMean K s| ≤ C := by
  by_cases hK : K = 0
  · subst hK; simp [sampleMean, hC]
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    rw [sampleMean, abs_mul, abs_inv, abs_of_pos hKpos]
    calc
      (K : ℝ)⁻¹ * |∑ k : Fin K, s k| ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, |s k| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, C := by
        gcongr with k _
        exact hs k
      _ = C := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKpos.ne']

/-- Coordinate projections belong to `L^2(hadamardSampleMeasure K x)`. -/
theorem memLp_eval_hadamardSampleMeasure (K : ℕ) (x : ℝ) (k : Fin K) :
    MemLp (fun s : Fin K → ℝ ↦ s k) 2 (hadamardSampleMeasure K x) := by
  have hmp : MeasurePreserving (Function.eval k) (hadamardSampleMeasure K x)
      (hadamardMeasure x) :=
    MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ hadamardMeasure x) k
  exact (memLp_id_hadamardMeasure x).comp_measurePreserving hmp

/-- `sampleMean K` belongs to `L^2(hadamardSampleMeasure K x)`. -/
theorem memLp_sampleMean_hadamardSampleMeasure (K : ℕ) (x : ℝ) :
    MemLp (sampleMean K) 2 (hadamardSampleMeasure K x) := by
  have hsum : MemLp (fun s : Fin K → ℝ ↦ ∑ k : Fin K, s k) 2
      (hadamardSampleMeasure K x) :=
    MeasureTheory.memLp_finsetSum (s := Finset.univ)
      (fun k _ ↦ memLp_eval_hadamardSampleMeasure K x k)
  exact hsum.const_mul ((K : ℝ)⁻¹)

/-- **Expectation of the $K$-shot Hadamard test estimator** (Appendix A, Eq. `eq:ap_estimated`,
`main.tex:819`): $\mathrm{Ex}[\nu] = x$. -/
theorem hadamardSampleMean_expectation {K : ℕ} (hK : K ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ s, sampleMean K s ∂hadamardSampleMeasure K x = x := by
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun s : Fin K → ℝ ↦ s k) (hadamardSampleMeasure K x) := fun k _ ↦
    (memLp_eval_hadamardSampleMeasure K x k).integrable one_le_two
  have hcoord : ∀ k : Fin K,
      ∫ s : Fin K → ℝ, s k ∂hadamardSampleMeasure K x = x := fun k ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ hadamardMeasure x) k
    have hmap : Measure.map (fun s : Fin K → ℝ ↦ s k) (hadamardSampleMeasure K x) =
        hadamardMeasure x := hmp.map_eq
    have heq : ∫ s, s k ∂hadamardSampleMeasure K x = ∫ y, y ∂hadamardMeasure x := by
      have him := MeasureTheory.integral_map (μ := hadamardSampleMeasure K x)
        (φ := fun s : Fin K → ℝ ↦ s k) (f := id)
        (measurable_pi_apply k).aemeasurable measurable_id.aestronglyMeasurable
      rw [hmap] at him
      exact him.symm
    exact heq.trans (hadamardMeasure_expectation hx)
  simp only [sampleMean, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ hint, hcoord, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  field_simp [hK']

/-- **Variance of the $K$-shot Hadamard test estimator** (Appendix A, `main.tex:820`):
$\mathrm{Var}[\nu] = \frac{1}{K}(1 - x^2)$. -/
theorem hadamardSampleMean_variance {K : ℕ} (hK : K ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (sampleMean K) (hadamardSampleMeasure K x) =
      (1 - x ^ 2) / (K : ℝ) := by
  have hvar_sum :
      ProbabilityTheory.variance (fun s : Fin K → ℝ ↦ ∑ k : Fin K, s k)
        (hadamardSampleMeasure K x) = (K : ℝ) * (1 - x ^ 2) := by
    have h := ProbabilityTheory.variance_sum_pi
      (μ := fun _ : Fin K ↦ hadamardMeasure x)
      (X := fun _ : Fin K ↦ (id : ℝ → ℝ))
      (fun _ ↦ memLp_id_hadamardMeasure x)
    simp only [id_eq] at h
    have hfun : (∑ k : Fin K, fun s : Fin K → ℝ ↦ s k) =
        (fun s : Fin K → ℝ ↦ ∑ k : Fin K, s k) := by
      ext s
      simp
    rw [hadamardSampleMeasure, ← hfun, h]
    simp only [hadamardMeasure_variance_eq_one_sub_sq hx, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  change ProbabilityTheory.variance (fun s ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, s k)
    (hadamardSampleMeasure K x) = _
  rw [ProbabilityTheory.variance_const_mul, hvar_sum]
  field_simp [hK']

/-- Quantum specialization of Appendix A (`main.tex:819`): for unitary `U` and density matrix
`ρ`, the $K$-shot Hadamard test estimator is unbiased for `Re[Tr(U ρ)]`. -/
theorem hadamardSampleMean_expectation_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : K ≠ 0) {U ρ : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∫ s, sampleMean K s ∂hadamardSampleMeasure K (U * ρ).trace.re = (U * ρ).trace.re :=
  hadamardSampleMean_expectation hK (re_trace_unitary_mul_densityMatrix_mem_Icc hU hρ)

/-- Quantum specialization of Appendix A (`main.tex:820`): for unitary `U` and density matrix
`ρ`, $\mathrm{Var}[\nu] = \frac{1}{K}(1 - \mathrm{Re}[\mathrm{Tr}(U\rho)]^2)$. -/
theorem hadamardSampleMean_variance_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (hK : K ≠ 0) {U ρ : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ProbabilityTheory.variance (sampleMean K) (hadamardSampleMeasure K (U * ρ).trace.re) =
      (1 - (U * ρ).trace.re ^ 2) / (K : ℝ) :=
  hadamardSampleMean_variance hK (re_trace_unitary_mul_densityMatrix_mem_Icc hU hρ)

/-- Chebyshev concentration bound for the $K$-shot Hadamard test estimator (`main.tex:199, 220`):
$\Pr[|\nu - x| \ge \varepsilon] \le (1 - x^2) / (K \varepsilon^2)$. -/
theorem hadamardSampleMean_chebyshev {K : ℕ} (hK : K ≠ 0) {x ε : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hε : 0 < ε) :
    (hadamardSampleMeasure K x).real {s | ε ≤ |sampleMean K s - x|} ≤
      (1 - x ^ 2) / ((K : ℝ) * ε ^ 2) := by
  have hmem := memLp_sampleMean_hadamardSampleMeasure K x
  have hmean := hadamardSampleMean_expectation hK hx
  have hvar := hadamardSampleMean_variance hK hx
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hε
  rw [hmean, hvar] at hcheb
  have hEq : (1 - x ^ 2) / (K : ℝ) / ε ^ 2 = (1 - x ^ 2) / ((K : ℝ) * ε ^ 2) := by
    rw [div_div]
  rw [hEq] at hcheb
  have hnonneg : 0 ≤ (1 - x ^ 2) / ((K : ℝ) * ε ^ 2) := by
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    positivity
  calc
    (hadamardSampleMeasure K x).real {s | ε ≤ |sampleMean K s - x|}
        = ((hadamardSampleMeasure K x) {s | ε ≤ |sampleMean K s - x|}).toReal := rfl
    _ ≤ (ENNReal.ofReal ((1 - x ^ 2) / ((K : ℝ) * ε ^ 2))).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ = (1 - x ^ 2) / ((K : ℝ) * ε ^ 2) := ENNReal.toReal_ofReal hnonneg

/-! ### Bias–variance MSE decomposition -/

/-- **Bias–variance decomposition of Mean Squared Error** (Eqs. `eq:mse_tr`, `eq:mse_qmc`,
`main.tex:232, 359, 965`): for any square-integrable random variable `X` on a probability space
`(Ω, μ)` and any target real constant `c`,
$\mathrm{Ex}[(X - c)^2] = \mathrm{Var}[X] + (\mathrm{Ex}[X] - c)^2$. -/
theorem mse_eq_variance_add_bias_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂μ =
      ProbabilityTheory.variance X μ + (∫ ω, X ω ∂μ - c) ^ 2 := by
  have hX1 : Integrable X μ := hX.integrable one_le_two
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
  have hXc : Integrable (fun ω ↦ 2 * c * X ω) μ := hX1.const_mul (2 * c)
  have hc2 : Integrable (fun _ : Ω ↦ c ^ 2) μ := integrable_const (c ^ 2)
  have hexpand : (fun ω ↦ (X ω - c) ^ 2) = fun ω ↦ (X ω ^ 2 - 2 * c * X ω) + c ^ 2 := by
    ext ω; ring
  have h1 : ∫ ω, ((X ω ^ 2 - 2 * c * X ω) + c ^ 2) ∂μ =
      (∫ ω, (X ω ^ 2 - 2 * c * X ω) ∂μ) + ∫ _ : Ω, c ^ 2 ∂μ :=
    MeasureTheory.integral_add (hX2.sub hXc) hc2
  have h2 : ∫ ω, (X ω ^ 2 - 2 * c * X ω) ∂μ =
      (∫ ω, X ω ^ 2 ∂μ) - ∫ ω, 2 * c * X ω ∂μ :=
    MeasureTheory.integral_sub hX2 hXc
  rw [hexpand, h1, h2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const, probReal_univ, one_smul,
    ProbabilityTheory.variance_eq_sub hX]
  change (∫ ω, X ω ^ 2 ∂μ) - 2 * c * (∫ ω, X ω ∂μ) + c ^ 2 =
    ((∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2) + (∫ ω, X ω ∂μ - c) ^ 2
  ring

end Papers.arxiv_2509_14451
