module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21887.LqMoments

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Full-Tree Generation Differences and Within/Across-Generation $L^q$ Bounds

This module proves the generation-wise martingale-difference structure and von Bahr–Esseen $L^q$
bounds on the full infinite Ulam–Harris tree for Section 4 (Proof of Theorem 2.3, lines
1041–1088) of Kolesko, Meiners, and Tomic (`arXiv:2507.21887v1`):

1. **Full-tree generation differences and discrete CMJ filtration**:
   `nodeInnovationTerm`, `nermanGenerationDiff`, `nermanGenerationPartialSum`, and
   `discreteCmjFiltration`.
2. **Generation-level von Bahr–Esseen bounds**:
   `integral_nermanGenerationDiff_rpow_le` bounds $\mathbf{E}[|D_n(\lambda, t)_{r, j}|^q]$ by
   $4 C_\delta C_Y \sum_{i, l} ((\mathcal{L}\boldsymbol{\mu}(\vartheta))^n)_{i, l}$ via an
   incremental node filtration and Fatou exhaustion, and
   `isMartingaleDifference_nermanGenerationDiff` proves the martingale-difference property across
   generations with respect to `B.genFiltration`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Measure, Integration, and Norm Helpers -/

private lemma stronglyMeasurable_tsum_sub {Ω ι E : Type*} {m : MeasurableSpace Ω}
    [Countable ι] [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [IsCompletelyPseudoMetrizableSpace E] {f : ι → Ω → E}
    (hf : ∀ i : ι, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑' i : ι, f i ω) :=
  StronglyMeasurable.tsum hf

theorem memLp_of_lintegral_enorm_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {f : Ω → E} {q B : ℝ}
    (hq : 1 < q) (hB : 0 ≤ B) (hf : AEStronglyMeasurable f P)
    (hle : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal B) :
    MemLp f (ENNReal.ofReal q) P ∧ Integrable (fun ω ↦ ‖f ω‖ ^ q) P ∧
      Integrable f P ∧ ∫ ω, ‖f ω‖ ^ q ∂P ≤ B := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hsm_rpow : AEStronglyMeasurable (fun ω ↦ ‖f ω‖ ^ q) P :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq0.le).comp_aestronglyMeasurable hf
  have heq_enorm : ∀ ω, ‖‖f ω‖ ^ q‖ₑ = ‖f ω‖ₑ ^ q := fun ω ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
  have hint_q : Integrable (fun ω ↦ ‖f ω‖ ^ q) P := by
    refine ⟨hsm_rpow, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [heq_enorm]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hint_eq : ∫ ω, ‖f ω‖ ^ q ∂P = (∫⁻ ω, ‖f ω‖ₑ ^ q ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg (f ω)) q) hsm_rpow]
    congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
  have hint_le : ∫ ω, ‖f ω‖ ^ q ∂P ≤ B := by
    rw [hint_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hB)
  have hmem : MemLp f (ENNReal.ofReal q) P := by
    rw [← integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top]
    simpa [ENNReal.toReal_ofReal hq0.le] using hint_q
  have h1q : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq.le
  exact ⟨hmem, hint_q, hmem.integrable h1q, hint_le⟩

theorem memLp_ofReal_integrable_norm_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] {f : Ω → E} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal q) P) : Integrable (fun ω ↦ ‖f ω‖ ^ q) P := by
  have hiff := integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq.le] at hiff
  exact hiff.mpr hf

theorem eLpNorm_ofReal_eq_integral_rpow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] {f : Ω → E} {q : ℝ} (hq : 0 < q)
    (hf : MemLp f (ENNReal.ofReal q) P) :
    eLpNorm f (ENNReal.ofReal q) P = ENNReal.ofReal ((∫ ω, ‖f ω‖ ^ q ∂P) ^ (1 / q)) := by
  have hint_q := memLp_ofReal_integrable_norm_rpow hq hf
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ q ∂P = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ q ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_q
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ofReal_norm]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, hlint,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
      (by positivity)]

theorem rpow_finset_sum_le_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {q : ℝ} (hq : 0 < q) :
    (∑ i ∈ s, f i) ^ q ≤ (s.card : ℝ) ^ q * ∑ i ∈ s, (f i) ^ q := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hq.ne']
  · obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image f hs
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := sum_nonneg hf
    have hi₀_nn : 0 ≤ f i₀ := hf i₀ hi₀
    have hsum_le : ∑ i ∈ s, f i ≤ (s.card : ℝ) * f i₀ := by
      calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f i₀ := sum_le_sum fun i hi ↦ hmax i hi
        _ = (s.card : ℝ) * f i₀ := by simp
    have hrpow : (∑ i ∈ s, f i) ^ q ≤ ((s.card : ℝ) * f i₀) ^ q :=
      Real.rpow_le_rpow hsum_nn hsum_le hq.le
    rw [Real.mul_rpow (Nat.cast_nonneg _) hi₀_nn] at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun i ↦ f i ^ q) (fun i hi ↦ Real.rpow_nonneg (hf i hi) q) hi₀)
      (Real.rpow_nonneg (Nat.cast_nonneg _) q))

private lemma exists_norm_expMatrix_neg_le_of_le (k : ℕ) (lam : ℂ) (t : ℝ) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s → s ≤ max t 0 → ‖expMatrix k lam (-s)‖ ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_hsNorm_expMatrix_neg_rpow_le k lam one_pos one_pos
  refine ⟨C₀ * Real.exp (|lam.re - 1| * max t 0),
    mul_pos hC₀_pos (Real.exp_pos _), fun s hs0 hst ↦ ?_⟩
  have h1 : ‖expMatrix k lam (-s)‖ ≤ hsNorm (expMatrix k lam (-s)) := l2_opNorm_le_hsNorm _
  have h2 : hsNorm (expMatrix k lam (-s)) ≤ C₀ * Real.exp (-1 * (lam.re - 1) * s) := by
    simpa using hC₀ s hs0
  have hexp : -1 * (lam.re - 1) * s ≤ |lam.re - 1| * max t 0 := by
    have ha : -1 * (lam.re - 1) * s ≤ |lam.re - 1| * s := by
      calc -1 * (lam.re - 1) * s = -(lam.re - 1) * s := by ring
        _ ≤ |-(lam.re - 1)| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs0
        _ = |lam.re - 1| * s := by rw [abs_neg]
    exact ha.trans (mul_le_mul_of_nonneg_left hst (abs_nonneg _))
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hC₀_pos.le))

private lemma integral_tsum_of_summable_integral_norm {Ω ι E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [Countable ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ι → Ω → E} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ ω, ‖F i ω‖ ∂μ) :
    ∫ ω, (∑' i, F i ω) ∂μ = ∑' i, ∫ ω, F i ω ∂μ := by
  refine integral_tsum (fun i ↦ (hF_int i).aestronglyMeasurable) ?_
  have hterm (i : ι) : ∫⁻ ω, ‖F i ω‖ₑ ∂μ = ‖∫ ω, ‖F i ω‖ ∂μ‖ₑ := by
    simp only [eNorm_eq_nnNorm]
    rw [lintegral_coe_eq_integral _ (hF_int i).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun ω ↦ norm_nonneg (F i ω))]
    simp only [coe_nnNorm]
  simp_rw [hterm]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF_sum.abs

private lemma pow_matrix_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℝ} (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) (i j : m) : 0 ≤ (M ^ n) i j := by
  induction n generalizing i j with
  | zero => rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun l _ ↦ mul_nonneg (ih i l) (hM l j)

namespace MultitypeBranchingProcess

variable {p : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] (B : MultitypeBranchingProcess p Ω)

/-! ### 2. Full-Tree Generation Differences and Discrete Filtration -/

/-- Individual node innovation summand at horizon $t \in \mathbb{R}$ (`arXiv:2507.21887v1`,
Eq. (4.2), line 981):
$\mathbf{1}_{\{u \in \mathcal{T},\, S(u) \le t\}}
(\exp(\lambda, -S(u)) \otimes \mathsf{e}_{\tau(u)}) Y_u(\lambda)$. -/
def nodeInnovationTerm (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (u : List ℕ) (ω : Ω) : Matrix (Fin k) (Fin p) ℂ :=
  {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
    (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
      B.reprodY lam A u ω') ω

theorem nodeInnovationTerm_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (t : ℝ) (u : List ℕ) (ω : Ω) :
    B.nodeInnovationTerm lam A t u ω =
      {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}.indicator
        (fun ω' ↦ kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω') *
          B.reprodY lam A u ω') ω := by rfl

/-- Generation-$n$ innovation difference of the complex Nerman martingale in coordinate
$(r, j) \in \mathrm{Fin}\;k \times \mathrm{Fin}\;p$ on the full infinite tree
(`arXiv:2507.21887v1`, Section 4, Proof of Theorem 2.3, line 1059):
$D_n(\lambda, t)_{r, j} = \sum_{|u| = n} \mathbf{1}_{\{u \in \mathcal{T},\, S(u) \le t\}}
((\exp(\lambda, -S(u)) \otimes \mathsf{e}_{\tau(u)}) Y_u(\lambda))_{r, j}$. -/
def nermanGenerationDiff (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (r : Fin k) (j : Fin p) (t : ℝ) (n : ℕ) (ω : Ω) : ℂ :=
  ∑' u : {v : List ℕ // v.length = n}, B.nodeInnovationTerm lam A t u.1 ω r j

theorem nermanGenerationDiff_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (r : Fin k) (j : Fin p) (t : ℝ) (n : ℕ) (ω : Ω) :
    B.nermanGenerationDiff lam A r j t n ω =
      ∑' u : {v : List ℕ // v.length = n}, B.nodeInnovationTerm lam A t u.1 ω r j := by rfl

/-- Generation-$N$ innovation partial sum (`arXiv:2507.21887v1`, Section 4, line 1055):
$M_N(\lambda, t)_{r, j} = \sum_{n=0}^{N-1} D_n(\lambda, t)_{r, j}$. -/
def nermanGenerationPartialSum (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (r : Fin k) (j : Fin p) (t : ℝ) (N : ℕ) (ω : Ω) : ℂ :=
  ∑ n ∈ range N, B.nermanGenerationDiff lam A r j t n ω

theorem nermanGenerationPartialSum_def (lam : ℂ) {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ)
    (r : Fin k) (j : Fin p) (t : ℝ) (N : ℕ) (ω : Ω) :
    B.nermanGenerationPartialSum lam A r j t N ω =
      ∑ n ∈ range N, B.nermanGenerationDiff lam A r j t n ω := by rfl

/-- Discrete-time restriction $(\mathcal{F}_n)_{n \in \mathbb{N}}$ of the CMJ filtration
$(\mathcal{F}_t)_{t \ge 0}$. -/
def discreteCmjFiltration : Filtration ℕ mΩ where
  seq n := B.cmjFiltration (n : ℝ≥0)
  mono' _ _ hmn := B.cmjFiltration.mono (Nat.cast_le.mpr hmn)
  le' n := B.cmjFiltration.le (n : ℝ≥0)

@[simp]
theorem discreteCmjFiltration_apply (n : ℕ) :
    B.discreteCmjFiltration n = B.cmjFiltration (n : ℝ≥0) := by rfl

theorem stronglyMeasurable_nodeInnovationTerm_nodeSigma (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (u : List ℕ) :
    StronglyMeasurable[B.nodeSigma u] (B.nodeInnovationTerm lam A t u) := by
  let S : Set Ω := {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}
  have hS : MeasurableSet[B.nodeSigma u] S := by
    have hEqS : S = {ω' : Ω | B.birthTime u ω' < ⊤} ∩
        {ω' : Ω | B.birthTime u ω' ≤ ENNReal.ofReal t} := by
      ext ω; simp [S, mem_familyTree_iff]
    rw [hEqS]
    exact ((B.measurable_birthTime_nodeSigma u) measurableSet_Iio).inter
      ((B.measurable_birthTime_nodeSigma u) measurableSet_Iic)
  have hM : StronglyMeasurable[B.nodeSigma u] (fun ω ↦
      kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω)) :=
    B.stronglyMeasurable_kroneckerRow_expMatrix u k lam
      (B.measurable_birthTime_nodeSigma u) (B.measurable_nodeType_nodeSigma u)
  exact (stronglyMeasurable_matrix_mul hM
    (B.stronglyMeasurable_reprodY_nodeSigma lam A u)).indicator hS

theorem stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (u : List ℕ) (r : Fin k) (j : Fin p) :
    StronglyMeasurable[B.nodeSigma u] (fun ω ↦ B.nodeInnovationTerm lam A t u ω r j) :=
  (Continuous.matrix_elem continuous_id r j).comp_stronglyMeasurable
    (B.stronglyMeasurable_nodeInnovationTerm_nodeSigma lam A t u)

private lemma norm_nodeInnovationTerm_le (lam : ℂ) {k : ℕ}
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t C : ℝ) (hC_pos : 0 < C)
    (hC : ∀ s : ℝ, 0 ≤ s → s ≤ max t 0 → ‖expMatrix k lam (-s)‖ ≤ C)
    (u : List ℕ) (ω : Ω) :
    ‖B.nodeInnovationTerm lam A t u ω‖ ≤ C * ‖B.reprodY lam A u ω‖ := by
  let S : Set Ω := {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}
  by_cases h : ω ∈ S
  · rw [nodeInnovationTerm_def, Set.indicator_of_mem h]
    have hle_max : (B.birthTime u ω).toReal ≤ max t 0 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top h.2).trans ENNReal.toReal_ofReal'.le
    have hnorm : ‖kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal))
        (B.nodeType u ω)‖ ≤ C :=
      (norm_kroneckerRow_le _ _).trans (hC _ ENNReal.toReal_nonneg hle_max)
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  · rw [nodeInnovationTerm_def, Set.indicator_of_notMem h, norm_zero]
    exact mul_nonneg hC_pos.le (norm_nonneg _)

private lemma integrable_nodeInnovationTerm {P : Measure Ω}
    (hLaw : B.IsIIDBranchingLaw P) {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (u : List ℕ) :
    Integrable (B.nodeInnovationTerm lam A t u) P := by
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam t
  have hY_int := B.integrable_reprodY hLaw hlam A u
  have hX_sm : StronglyMeasurable (B.nodeInnovationTerm lam A t u) :=
    (B.stronglyMeasurable_nodeInnovationTerm_nodeSigma lam A t u).mono (B.nodeSigma_le u)
  exact (hY_int.norm.const_mul C).mono' hX_sm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ B.norm_nodeInnovationTerm_le lam A t C hC_pos hC u ω)

private lemma integrable_nodeInnovationTerm_apply {P : Measure Ω}
    (hLaw : B.IsIIDBranchingLaw P) {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    {k : ℕ} (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (u : List ℕ)
    (r : Fin k) (j : Fin p) :
    Integrable (fun ω ↦ B.nodeInnovationTerm lam A t u ω r j) P := by
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam t
  have hY_int := B.integrable_reprodY hLaw hlam A u
  have hX_sm : StronglyMeasurable (fun ω ↦ B.nodeInnovationTerm lam A t u ω r j) :=
    (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A t u r j).mono (B.nodeSigma_le u)
  exact (hY_int.norm.const_mul C).mono' hX_sm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ (Matrix.norm_apply_le_l2_opNorm _ r j).trans
      (B.norm_nodeInnovationTerm_le lam A t C hC_pos hC u ω))

private lemma integrable_nodeInnovationTerm_apply_rpow {P : Measure Ω} {k : ℕ}
    {lam : ℂ} {q : ℝ} (hLaw : B.IsIIDBranchingLaw P)
    (hA3 : B.HasFiniteLqOffspringMoment P k q lam.re)
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (u : List ℕ) (r : Fin k) (j : Fin p) :
    Integrable (fun ω ↦ ‖B.nodeInnovationTerm lam A t u ω r j‖ ^ q) P := by
  obtain ⟨hq₁, _, _⟩ := (B.hasFiniteLqOffspringMoment_def P k q lam.re).mp hA3
  have hq_pos : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨_, _, hint_Y, _, _⟩ := B.hasFiniteLqOffspringMoment_integrable_hsNorm_reprodY hLaw hA3 A u
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam t
  have hX_sm : StronglyMeasurable (fun ω ↦ B.nodeInnovationTerm lam A t u ω r j) :=
    (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A t u r j).mono (B.nodeSigma_le u)
  have hX_rpow_sm : StronglyMeasurable (fun ω ↦ ‖B.nodeInnovationTerm lam A t u ω r j‖ ^ q) :=
    (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_stronglyMeasurable hX_sm
  refine (hint_Y.const_mul (C ^ q)).mono' hX_rpow_sm.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q),
    ← Real.mul_rpow hC_pos.le (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((Matrix.norm_apply_le_l2_opNorm _ r j).trans
    (B.norm_nodeInnovationTerm_le lam A t C hC_pos hC u ω)) hq_pos.le

private lemma condExp_nodeInnovationTerm_eq_zero_of_reproSetSigma {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0)
    (t : ℝ) (u : List ℕ) {S : Set (List ℕ)} (huS : u ∉ S)
    (hpref : {w : List ℕ | w <+: u ∧ w ≠ u} ⊆ S)
    (r : Fin (resolventPoleOrder (B.laplaceMatrix P) lam)) (j : Fin p)
    (hint : Integrable (fun ω ↦ B.nodeInnovationTerm lam
      (resolventPoleMatrices (B.laplaceMatrix P) lam) t u ω r j) P) :
    P[fun ω ↦ (B.nodeInnovationTerm lam
        (resolventPoleMatrices (B.laplaceMatrix P) lam) t u ω r j).re |
      B.reproSetSigma S] =ᵐ[P] 0 ∧
    P[fun ω ↦ (B.nodeInnovationTerm lam
        (resolventPoleMatrices (B.laplaceMatrix P) lam) t u ω r j).im |
      B.reproSetSigma S] =ᵐ[P] 0 := by
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  let A := resolventPoleMatrices (B.laplaceMatrix P) lam
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hS_le : B.reproSetSigma S ≤ mΩ := B.reproSetSigma_le S
  have hpref_le : B.prefixNodeSigma u ≤ B.reproSetSigma S := by
    rw [B.prefixNodeSigma_def]
    exact B.reproSetSigma_mono hpref
  have hind : Indep (B.reproSetSigma S)
      (MeasurableSpace.comap (B.reproduction u) inferInstance) P :=
    B.indep_reproSetSigma_reproduction hLaw huS
  obtain ⟨C, _, hC⟩ := exists_norm_expMatrix_neg_le_of_le k lam t
  let T_u : Set Ω := {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t}
  have hT_u : MeasurableSet[B.reproSetSigma S] T_u := by
    have hEq : T_u = {ω' : Ω | B.birthTime u ω' < ⊤} ∩
        {ω' : Ω | B.birthTime u ω' ≤ ENNReal.ofReal t} := by
      ext ω; simp [T_u, mem_familyTree_iff]
    rw [hEq]
    have hbt : Measurable[B.reproSetSigma S] (B.birthTime u) :=
      (B.measurable_birthTime_prefixNodeSigma u).mono hpref_le le_rfl
    exact (hbt measurableSet_Iio).inter (hbt measurableSet_Iic)
  have hK_sm : StronglyMeasurable[B.reproSetSigma S] (fun ω ↦
      kroneckerRow (expMatrix k lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω)) :=
    B.stronglyMeasurable_kroneckerRow_expMatrix u k lam
      ((B.measurable_birthTime_prefixNodeSigma u).mono hpref_le le_rfl)
      ((B.measurable_nodeType_prefixNodeSigma u).mono hpref_le le_rfl)
  have hE0 : ∀ E : Set Ω, MeasurableSet[B.reproSetSigma S] E →
      ∫ ω in E, B.nodeInnovationTerm lam A t u ω r j ∂P = 0 := fun E hE ↦ by
    let M : Ω → Matrix (Fin k) (Fin k × Fin p) ℂ :=
      (E ∩ T_u).indicator fun ω' ↦
        kroneckerRow (expMatrix k lam (-(B.birthTime u ω').toReal)) (B.nodeType u ω')
    have hM_bdd : ∀ ω, ‖M ω‖ ≤ max C 0 := fun ω ↦ by
      dsimp [M]
      by_cases hω : ω ∈ E ∩ T_u
      · rw [Set.indicator_of_mem hω]
        have hle_max : (B.birthTime u ω).toReal ≤ max t 0 :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top hω.2.2).trans ENNReal.toReal_ofReal'.le
        exact ((norm_kroneckerRow_le _ _).trans
          (hC _ ENNReal.toReal_nonneg hle_max)).trans (le_max_left C 0)
      · rw [Set.indicator_of_notMem hω, norm_zero]; exact le_max_right C 0
    have hMY := B.integral_mul_reprodY_eq_zero_of_indep hLaw hA2 hlam hdet0 u hS_le hind
      (hK_sm.indicator (hE.inter hT_u)) hM_bdd
    have hEq : (fun ω ↦ M ω * B.reprodY lam A u ω) =
        E.indicator (B.nodeInnovationTerm lam A t u) := by
      ext ω r' j'
      by_cases hωE : ω ∈ E
      · by_cases hωT : ω ∈ T_u
        · have h1 : ω ∈ E ∩ T_u := ⟨hωE, hωT⟩
          dsimp [M]
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem hωE,
            nodeInnovationTerm_def, Set.indicator_of_mem hωT]
        · have h1 : ω ∉ E ∩ T_u := fun h ↦ hωT h.2
          dsimp [M]
          rw [Set.indicator_of_notMem h1, Matrix.zero_mul, Set.indicator_of_mem hωE,
            nodeInnovationTerm_def, Set.indicator_of_notMem hωT]
      · have h1 : ω ∉ E ∩ T_u := fun h ↦ hωE h.1
        dsimp [M]
        rw [Set.indicator_of_notMem h1, Matrix.zero_mul, Set.indicator_of_notMem hωE]
    dsimp only [M] at hMY
    rw [hEq] at hMY
    have hE_mΩ : MeasurableSet E := hS_le E hE
    have hsub_int : Integrable (E.indicator (B.nodeInnovationTerm lam A t u)) P := hMY.1
    have hind_eq : (E.indicator (fun ω ↦ B.nodeInnovationTerm lam A t u ω r j)) =
        fun ω ↦ E.indicator (B.nodeInnovationTerm lam A t u) ω r j := by
      ext ω; by_cases h : ω ∈ E <;> simp [h]
    rw [← integral_indicator hE_mΩ, hind_eq, ← integral_matrix_apply hsub_int r j, hMY.2,
      Matrix.zero_apply]
  refine ⟨?_, ?_⟩
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hS_le (Complex.reCLM.integrable_comp hint)
      (fun _ _ _ ↦ integrableOn_zero) (fun E hE _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero]
    have hcomm : ∫ ω in E, (B.nodeInnovationTerm lam A t u ω r j).re ∂P =
        (∫ ω in E, B.nodeInnovationTerm lam A t u ω r j ∂P).re := by
      simpa only [Complex.reCLM_apply] using
        Complex.reCLM.integral_comp_comm (hint.integrableOn (s := E))
    rw [hcomm, hE0 E hE, Complex.zero_re]
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hS_le (Complex.imCLM.integrable_comp hint)
      (fun _ _ _ ↦ integrableOn_zero) (fun E hE _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero]
    have hcomm : ∫ ω in E, (B.nodeInnovationTerm lam A t u ω r j).im ∂P =
        (∫ ω in E, B.nodeInnovationTerm lam A t u ω r j ∂P).im := by
      simpa only [Complex.imCLM_apply] using
        Complex.imCLM.integral_comp_comm (hint.integrableOn (s := E))
    rw [hcomm, hE0 E hE, Complex.zero_im]

private lemma integral_nodeInnovationTerm_rpow_le {P : Measure Ω} {k : ℕ}
    {lam : ℂ} {q δ : ℝ} (hLaw : B.IsIIDBranchingLaw P)
    (hA3 : B.HasFiniteLqOffspringMoment P k q lam.re) (hq_pos : 0 < q)
    (hϑ_pos : 0 < q * (lam.re - δ))
    (A : Fin k → Matrix (Fin p) (Fin p) ℂ) (t : ℝ) (u : List ℕ) (r : Fin k) (j : Fin p) :
    let ϑ := q * (lam.re - δ)
    let g := {ω' : Ω | u ∈ B.familyTree ω'}.indicator
      (fun ω' ↦ Real.exp (-ϑ * (B.birthTime u ω').toReal))
    let C_Y := ∫ ω, (hsNorm (B.reprodY lam A [] ω)) ^ q ∂P
    ∀ (C_bound : ℝ),
      (∀ (A' : Fin k → Matrix (Fin p) (Fin p) ℂ) (u' : List ℕ) (ω : Ω) (r' : Fin k) (j' : Fin p),
        ‖(kroneckerRow (expMatrix k lam (-(B.birthTime u' ω).toReal)) (B.nodeType u' ω) *
            B.reprodY lam A' u' ω) r' j'‖ ^ q ≤
          C_bound * Real.exp (-ϑ * (B.birthTime u' ω).toReal) *
            (hsNorm (B.reprodY lam A' u' ω)) ^ q) →
      0 ≤ C_bound →
      ∫ ω, ‖B.nodeInnovationTerm lam A t u ω r j‖ ^ q ∂P ≤ C_bound * C_Y * ∫ ω, g ω ∂P := by
  intro ϑ g C_Y C_bound hnode_le hCb
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨_, hint_Yu, _, _, hCY_eq⟩ :=
    B.hasFiniteLqOffspringMoment_integrable_hsNorm_reprodY hLaw hA3 A u
  have hg_meas : Measurable[B.prefixNodeSigma u] g := by
    have hfam : MeasurableSet[B.prefixNodeSigma u] {ω' : Ω | u ∈ B.familyTree ω'} := by
      rw [show {ω' : Ω | u ∈ B.familyTree ω'} = {ω' : Ω | B.birthTime u ω' < ⊤} by
        ext ω; exact B.mem_familyTree_iff]
      exact (B.measurable_birthTime_prefixNodeSigma u) measurableSet_Iio
    exact (Real.measurable_exp.comp (measurable_const.mul
      (ENNReal.measurable_toReal.comp (B.measurable_birthTime_prefixNodeSigma u)))).indicator hfam
  have hg_bdd : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1 := fun ω ↦ by
    dsimp only [g]
    by_cases h : u ∈ B.familyTree ω
    · have hmem : ω ∈ {ω' : Ω | u ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_mem hmem]
      refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hϑ_pos.le) ENNReal.toReal_nonneg
    · have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_notMem hnot]; exact ⟨le_rfl, zero_le_one⟩
  have hg_int : Integrable g P :=
    Integrable.of_bound (hg_meas.mono (B.prefixNodeSigma_le u) le_rfl).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hg_bdd ω).1]; exact (hg_bdd ω).2)
  let h_Y : Ω → ℝ := fun ω ↦ (hsNorm (B.reprodY lam A u ω)) ^ q
  have hh_meas : Measurable[MeasurableSpace.comap (B.reproduction u) inferInstance] h_Y :=
    (Continuous.rpow_const continuous_hsNorm (fun _ ↦ Or.inr hq_pos.le)).measurable.comp
      (B.stronglyMeasurable_reprodY_comap lam A u).measurable
  have hind : IndepFun g h_Y P := (IndepFun_iff_Indep _ _ P).mpr
    (indep_of_indep_of_le (B.indep_prefixNodeSigma_reproduction hLaw u)
      hg_meas.comap_le hh_meas.comap_le)
  have hint_X := B.integrable_nodeInnovationTerm_apply_rpow hLaw hA3 A t u r j
  have hmul_int : Integrable (fun ω ↦ C_bound * (g ω * h_Y ω)) P :=
    (IndepFun.integrable_mul hind hg_int hint_Yu).const_mul C_bound
  have hpt : ∀ ω, ‖B.nodeInnovationTerm lam A t u ω r j‖ ^ q ≤ C_bound * (g ω * h_Y ω) := fun ω ↦ by
    by_cases hmem : u ∈ B.familyTree ω ∧ B.birthTime u ω ≤ ENNReal.ofReal t
    · have h1 : ω ∈ {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} := hmem
      have h2 : ω ∈ {ω' : Ω | u ∈ B.familyTree ω'} := hmem.1
      rw [nodeInnovationTerm_def, Set.indicator_of_mem h1]
      dsimp [g, h_Y]
      rw [Set.indicator_of_mem h2, ← mul_assoc]
      exact hnode_le A u ω r j
    · have h1 : ω ∉ {ω' : Ω | u ∈ B.familyTree ω' ∧ B.birthTime u ω' ≤ ENNReal.ofReal t} := hmem
      rw [nodeInnovationTerm_def, Set.indicator_of_notMem h1, Matrix.zero_apply, norm_zero,
        Real.zero_rpow hq_pos.ne']
      exact mul_nonneg hCb (mul_nonneg (hg_bdd ω).1 (Real.rpow_nonneg (hsNorm_nonneg _) q))
  calc ∫ ω, ‖B.nodeInnovationTerm lam A t u ω r j‖ ^ q ∂P
      ≤ ∫ ω, C_bound * (g ω * h_Y ω) ∂P := integral_mono hint_X hmul_int hpt
    _ = C_bound * ∫ ω, g ω * h_Y ω ∂P := integral_const_mul _ _
    _ = C_bound * ((∫ ω, g ω ∂P) * ∫ ω, h_Y ω ∂P) := by
        rw [IndepFun.integral_fun_mul_eq_mul_integral hind hg_int.aestronglyMeasurable
          hint_Yu.aestronglyMeasurable]
    _ = C_bound * C_Y * ∫ ω, g ω ∂P := by rw [show ∫ ω, h_Y ω ∂P = C_Y from hCY_eq]; ring

/-! ### 3. Within-Generation and Across-Generation Bounds -/

private lemma integral_sum_finset_nodeInnovationTerm_rpow_le {P : Measure Ω} {α q : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0)
    (hA3 : B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) lam) q lam.re)
    (t : ℝ) (n : ℕ) (r : Fin (resolventPoleOrder (B.laplaceMatrix P) lam)) (j : Fin p)
    (F : Finset {v : List ℕ // v.length = n}) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    ∫ ω, ‖∑ u ∈ F, B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P ≤
      4 * ∑ u ∈ F, ∫ ω, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P := by
  intro A
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨hq₁, hq₂, _⟩ := (B.hasFiniteLqOffspringMoment_def P k q lam.re).mp hA3
  let e : Fin F.card ≃ F := F.equivFin.symm
  let S_F : ℕ → Set (List ℕ) := fun m ↦
    {w : List ℕ | w.length < n} ∪ {w : List ℕ | ∃ i : Fin F.card, (i : ℕ) < m ∧ (e i).1.1 = w}
  let 𝓕_F : Filtration ℕ mΩ :=
    { seq := fun m ↦ B.reproSetSigma (S_F m)
      mono' := fun _ _ hmn ↦ B.reproSetSigma_mono fun w hw ↦ hw.elim Or.inl
        fun ⟨i, hi, hw'⟩ ↦ Or.inr ⟨i, lt_of_lt_of_le hi hmn, hw'⟩
      le' := fun m ↦ B.reproSetSigma_le (S_F m) }
  let d_F : ℕ → Ω → ℂ := fun m ω ↦
    if h : m < F.card then B.nodeInnovationTerm lam A t (e ⟨m, h⟩).1.1 ω r j else 0
  have hd_int : ∀ m : ℕ, Integrable (d_F m) P := fun m ↦ by
    dsimp [d_F]; split_ifs
    · exact B.integrable_nodeInnovationTerm_apply hLaw hlam A t _ r j
    · exact integrable_zero _ _ _
  have hd_sm : ∀ m : ℕ, StronglyMeasurable[𝓕_F (m + 1)] (d_F m) := fun m ↦ by
    dsimp [d_F]; split_ifs with h
    · let u := (e ⟨m, h⟩).1.1
      have hsub : {w : List ℕ | w <+: u} ⊆ S_F (m + 1) := fun w hw ↦ by
        by_cases hwu : w = u
        · right; exact ⟨⟨m, h⟩, Nat.lt_succ_self m, hwu.symm⟩
        · left
          rcases hw with ⟨a, ha⟩
          have ha0 : a ≠ [] := fun ha' ↦ hwu (by simpa [ha'] using ha)
          have hlen_a : 0 < a.length := List.length_pos_iff.mpr ha0
          have hsum : w.length + a.length = u.length := by
            simpa [List.length_append] using congrArg List.length ha
          have hu_len : u.length = n := (e ⟨m, h⟩).1.2
          change w.length < n
          linarith
      refine (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A t u r j).mono ?_
      rw [B.nodeSigma_def]
      exact B.reproSetSigma_mono hsub
    · exact stronglyMeasurable_zero
  have hd_cond : ∀ m : ℕ,
      P[fun ω ↦ (d_F m ω).re | 𝓕_F m] =ᵐ[P] 0 ∧ P[fun ω ↦ (d_F m ω).im | 𝓕_F m] =ᵐ[P] 0 := by
    intro m
    by_cases h : m < F.card
    · let u := (e ⟨m, h⟩).1.1
      have huS : u ∉ S_F m := by
        rintro (hlt | ⟨i, hi, heq⟩)
        · exact hlt.ne (e ⟨m, h⟩).1.2
        · have hei : e i = e ⟨m, h⟩ := Subtype.ext (Subtype.ext heq)
          have him := congrArg Fin.val (e.injective hei)
          exact hi.ne him
      have hpref : {w : List ℕ | w <+: u ∧ w ≠ u} ⊆ S_F m := fun w ⟨hw, hne⟩ ↦ Or.inl <| by
        rcases hw with ⟨a, ha⟩
        have ha0 : a ≠ [] := fun ha' ↦ hne (by simpa [ha'] using ha)
        have hlen_a : 0 < a.length := List.length_pos_iff.mpr ha0
        have hsum : w.length + a.length = u.length := by
          simpa [List.length_append] using congrArg List.length ha
        have hu_len : u.length = n := (e ⟨m, h⟩).1.2
        change w.length < n
        linarith
      have hce := B.condExp_nodeInnovationTerm_eq_zero_of_reproSetSigma hLaw hA2 hlam hdet0 t u
        huS hpref r j (B.integrable_nodeInnovationTerm_apply hLaw hlam A t u r j)
      simpa [d_F, h, u] using hce
    · simp only [d_F, h, ↓reduceDIte, Complex.zero_re, Complex.zero_im]
      exact ⟨by rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero],
        by rw [show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]⟩
  have hre_md : IsMartingaleDifference (fun m ω ↦ (d_F m ω).re) 𝓕_F P :=
    isMartingaleDifference_iff.mpr
      ⟨fun m ↦ Complex.reCLM.continuous.comp_stronglyMeasurable (hd_sm m),
        fun m ↦ Complex.reCLM.integrable_comp (hd_int m), fun m ↦ (hd_cond m).1⟩
  have him_md : IsMartingaleDifference (fun m ω ↦ (d_F m ω).im) 𝓕_F P :=
    isMartingaleDifference_iff.mpr
      ⟨fun m ↦ Complex.imCLM.continuous.comp_stronglyMeasurable (hd_sm m),
        fun m ↦ Complex.imCLM.integrable_comp (hd_int m), fun m ↦ (hd_cond m).2⟩
  have hint_d : ∀ m < F.card, Integrable (fun ω ↦ ‖d_F m ω‖ ^ q) P := fun m hm ↦ by
    simpa [d_F, hm] using B.integrable_nodeInnovationTerm_apply_rpow hLaw hA3 A t _ r j
  have hvb := complex_vonBahrEsseen_martingaleDifference hre_md him_md hq₁ hq₂ hint_d
  have hL : ∀ ω, ∑ m ∈ range F.card, d_F m ω =
      ∑ u ∈ F, B.nodeInnovationTerm lam A t u.1 ω r j := fun ω ↦ by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : (∑ m : Fin F.card, d_F m.1 ω) =
        ∑ m : Fin F.card, B.nodeInnovationTerm lam A t (e m).1.1 ω r j :=
      sum_congr rfl fun m _ ↦ by dsimp [d_F]; simp [m.2]
    rw [h1, e.sum_comp (fun x : F ↦ B.nodeInnovationTerm lam A t x.1.1 ω r j)]
    exact F.sum_coe_sort fun u ↦ B.nodeInnovationTerm lam A t u.1 ω r j
  have hR : ∑ m ∈ range F.card, ∫ ω, ‖d_F m ω‖ ^ q ∂P =
      ∑ u ∈ F, ∫ ω, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : (∑ m : Fin F.card, ∫ ω, ‖d_F m.1 ω‖ ^ q ∂P) =
        ∑ m : Fin F.card, ∫ ω, ‖B.nodeInnovationTerm lam A t (e m).1.1 ω r j‖ ^ q ∂P :=
      sum_congr rfl fun m _ ↦ by dsimp [d_F]; simp [m.2]
    rw [h1, e.sum_comp (fun x : F ↦ ∫ ω, ‖B.nodeInnovationTerm lam A t x.1.1 ω r j‖ ^ q ∂P)]
    exact F.sum_coe_sort fun u ↦ ∫ ω, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P
  simpa only [hL, hR] using hvb

private lemma tsum_genSet_exp_indicator_integral_le {P : Measure Ω}
    (hLaw : B.IsIIDBranchingLaw P) {ϑ : ℝ} (hϑ_pos : 0 < ϑ)
    (hϑ_dom : (ϑ : ℂ) ∈ B.laplaceDomain P) (n : ℕ) :
    let g : List ℕ → Ω → ℝ := fun u ω ↦
      {ω' : Ω | u ∈ B.familyTree ω'}.indicator
        (fun ω' ↦ Real.exp (-ϑ * (B.birthTime u ω').toReal)) ω
    (Summable fun u : {v : List ℕ // v.length = n} ↦ ∫ ω, g u.1 ω ∂P) ∧
      ∑' u : {v : List ℕ // v.length = n}, ∫ ω, g u.1 ω ∂P ≤
        ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l := by
  intro g
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hg_nn : ∀ u ω, 0 ≤ g u ω := fun u ω ↦ by
    dsimp only [g]
    by_cases h : u ∈ B.familyTree ω
    · have hmem : ω ∈ {ω' : Ω | u ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_mem hmem]; exact (Real.exp_pos _).le
    · have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_notMem hnot]
  have hg_int : ∀ u : List ℕ, Integrable (g u) P := fun u ↦ by
    have hm : Measurable (g u) :=
      (Real.measurable_exp.comp (measurable_const.mul
        (ENNReal.measurable_toReal.comp (B.measurable_birthTime u)))).indicator
        (by
          rw [show {ω' : Ω | u ∈ B.familyTree ω'} = {ω' : Ω | B.birthTime u ω' < ⊤} by
            ext ω; exact B.mem_familyTree_iff]
          exact (B.measurable_birthTime u) measurableSet_Iio)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn u ω)]
    dsimp only [g]
    by_cases h : u ∈ B.familyTree ω
    · have hmem : ω ∈ {ω' : Ω | u ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_mem hmem, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hϑ_pos.le) ENNReal.toReal_nonneg
    · have hnot : ω ∉ {ω' : Ω | u ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_notMem hnot]; exact zero_le_one
  have hofReal : ∀ u : {v : List ℕ // v.length = n},
      ENNReal.ofReal (∫ ω, g u.1 ω ∂P) =
        ∫⁻ ω, {ω' : Ω | u.1 ∈ B.familyTree ω'}.indicator
          (fun ω' ↦ ENNReal.ofReal (Real.exp (-ϑ * (B.birthTime u.1 ω').toReal))) ω ∂P := by
    intro u
    rw [ofReal_integral_eq_lintegral_ofReal (hg_int u.1) (Eventually.of_forall (hg_nn u.1))]
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [g]
    by_cases h : u.1 ∈ B.familyTree ω
    · have hmem : ω ∈ {ω' : Ω | u.1 ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · have hnot : ω ∉ {ω' : Ω | u.1 ∈ B.familyTree ω'} := h
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, ENNReal.ofReal_zero]
  have htsum_eq := B.tsum_genSet_exp_le_sum hLaw hϑ_dom n
  have htsum_le :
      ∑' u : {v : List ℕ // v.length = n}, ENNReal.ofReal (∫ ω, g u.1 ω ∂P) ≤
        ENNReal.ofReal (∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l) := by
    simp_rw [hofReal, htsum_eq]
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sum_nonneg fun l _ ↦
      pow_matrix_nonneg (B.laplaceRealMatrix_nonneg P ϑ) n i l]
    refine sum_le_sum fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ ↦
      pow_matrix_nonneg (B.laplaceRealMatrix_nonneg P ϑ) n i l]
    calc P {ω | B.ancestorType ω = i} *
          ∑ l : Fin p, ENNReal.ofReal (((B.laplaceRealMatrix P ϑ) ^ n) i l)
        ≤ 1 * ∑ l : Fin p, ENNReal.ofReal (((B.laplaceRealMatrix P ϑ) ^ n) i l) :=
          mul_le_mul_of_nonneg_right prob_le_one bot_le
      _ = ∑ l : Fin p, ENNReal.ofReal (((B.laplaceRealMatrix P ϑ) ^ n) i l) := one_mul _
  have hne_top : (∑' u : {v : List ℕ // v.length = n}, ENNReal.ofReal (∫ ω, g u.1 ω ∂P)) ≠ ⊤ :=
    (htsum_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hsumm : Summable fun u : {v : List ℕ // v.length = n} ↦ ∫ ω, g u.1 ω ∂P := by
    simpa [ENNReal.toReal_ofReal (integral_nonneg (hg_nn _))] using ENNReal.summable_toReal hne_top
  refine ⟨hsumm, ?_⟩
  have htoReal_sum :
      (∑' u : {v : List ℕ // v.length = n}, ENNReal.ofReal (∫ ω, g u.1 ω ∂P)).toReal =
        ∑' u : {v : List ℕ // v.length = n}, ∫ ω, g u.1 ω ∂P := by
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun u ↦ ENNReal.toReal_ofReal (integral_nonneg (hg_nn u.1))
  rw [← htoReal_sum]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum_le).trans_eq
    (ENNReal.toReal_ofReal (sum_nonneg fun i _ ↦ sum_nonneg fun l _ ↦
      pow_matrix_nonneg (B.laplaceRealMatrix_nonneg P ϑ) n i l))

/-- **Generation-$n$ $L^q$ von Bahr–Esseen bound on the full tree** (`arXiv:2507.21887v1`,
Section 4, Proof of Theorem 2.3, lines 1066–1081):
for every $n \in \mathbb{N}$ and $t \ge 0$,
$\mathbf{E}[|D_n(\lambda, t)_{r, j}|^q] \le
4 C_\delta C_Y \sum_{i, l \in [p]} ((\mathcal{L}\boldsymbol{\mu}(\vartheta))^n)_{i, l}$. -/
theorem integral_nermanGenerationDiff_rpow_le {P : Measure Ω} {α q δ : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0)
    (hA3 : B.HasFiniteLqOffspringMoment P (resolventPoleOrder (B.laplaceMatrix P) lam) q lam.re)
    (_hδ_pos : 0 < δ) (hα_lt : α < q * (lam.re - δ))
    {C_δ : ℝ} (hCδ_pos : 0 < C_δ)
    (hnode_le : ∀ (A' : Fin (resolventPoleOrder (B.laplaceMatrix P) lam) →
        Matrix (Fin p) (Fin p) ℂ) (u : List ℕ) (ω : Ω)
        (r' : Fin (resolventPoleOrder (B.laplaceMatrix P) lam)) (j' : Fin p),
      ‖(kroneckerRow (expMatrix (resolventPoleOrder (B.laplaceMatrix P) lam)
          lam (-(B.birthTime u ω).toReal)) (B.nodeType u ω) *
          B.reprodY lam A' u ω) r' j'‖ ^ q ≤
        C_δ * Real.exp (-(q * (lam.re - δ)) * (B.birthTime u ω).toReal) *
          (hsNorm (B.reprodY lam A' u ω)) ^ q)
    (t : ℝ) (n : ℕ) (r : Fin (resolventPoleOrder (B.laplaceMatrix P) lam)) (j : Fin p) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    let C_Y := ∫ ω, (hsNorm (B.reprodY lam A [] ω)) ^ q ∂P
    let ϑ := q * (lam.re - δ)
    Integrable (fun ω ↦ ‖B.nermanGenerationDiff lam A r j t n ω‖ ^ q) P ∧
      ∫ ω, ‖B.nermanGenerationDiff lam A r j t n ω‖ ^ q ∂P ≤
        4 * C_δ * C_Y * ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l := by
  intro A C_Y ϑ
  let k := resolventPoleOrder (B.laplaceMatrix P) lam
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  obtain ⟨hq₁, _, _⟩ := (B.hasFiniteLqOffspringMoment_def P k q lam.re).mp hA3
  have hq_pos : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨hα_pos, hα_dom, _, _⟩ := (B.isMalthusianParameter_def P α).mp hA2
  have hϑ_pos : 0 < ϑ := hα_pos.trans hα_lt
  have hϑ_dom : (ϑ : ℂ) ∈ B.laplaceDomain P := B.laplaceDomain_upward hα_dom hα_lt.le
  have hCY_nn : 0 ≤ C_Y := integral_nonneg fun ω ↦ Real.rpow_nonneg (hsNorm_nonneg _) q
  have hmat_nn : 0 ≤ ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l :=
    sum_nonneg fun i _ ↦ sum_nonneg fun l _ ↦
      pow_matrix_nonneg (B.laplaceRealMatrix_nonneg P ϑ) n i l
  let B_n : ℝ := 4 * C_δ * C_Y * ∑ i : Fin p, ∑ l : Fin p, ((B.laplaceRealMatrix P ϑ) ^ n) i l
  have hBn_nn : 0 ≤ B_n :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCδ_pos.le) hCY_nn) hmat_nn
  let _ : Encodable {v : List ℕ // v.length = n} := Encodable.ofCountable _
  let F_M : ℕ → Finset {v : List ℕ // v.length = n} := fun M ↦
    (Finset.range M).biUnion fun m ↦ (Encodable.decode m).toFinset
  let g : List ℕ → Ω → ℝ := fun u ω ↦
    {ω' : Ω | u ∈ B.familyTree ω'}.indicator
      (fun ω' ↦ Real.exp (-ϑ * (B.birthTime u ω').toReal)) ω
  obtain ⟨hg_summ, hg_tsum_le⟩ := B.tsum_genSet_exp_indicator_integral_le hLaw hϑ_pos hϑ_dom n
  have hF_bound : ∀ M : ℕ,
      ∫⁻ ω, ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ₑ ^ q ∂P ≤
        ENNReal.ofReal B_n := fun M ↦ by
    have hsm_M : StronglyMeasurable
        (fun ω ↦ ∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j) :=
      Finset.stronglyMeasurable_fun_sum (F_M M) fun u _ ↦
        (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A t u.1 r j).mono
          (B.nodeSigma_le u.1)
    have hsm_rpow : AEStronglyMeasurable
        (fun ω ↦ ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q) P :=
      (continuous_norm.rpow_const fun _ ↦ Or.inr hq_pos.le).comp_aestronglyMeasurable
        hsm_M.aestronglyMeasurable
    have hint_rpow : Integrable
        (fun ω ↦ ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q) P := by
      have hterm_int : ∀ u : {v : List ℕ // v.length = n},
          Integrable (fun ω ↦ ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q) P :=
        fun u ↦ B.integrable_nodeInnovationTerm_apply_rpow hLaw hA3 A t u.1 r j
      refine ((integrable_finsetSum (F_M M) fun u _ ↦ hterm_int u).const_mul
          (((F_M M).card : ℝ) ^ q)).mono' hsm_rpow ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
      calc ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q
          ≤ (∑ u ∈ F_M M, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) hq_pos.le
        _ ≤ ((F_M M).card : ℝ) ^ q *
              ∑ u ∈ F_M M, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q :=
            rpow_finset_sum_le_real (F_M M) _ (fun _ _ ↦ norm_nonneg _) hq_pos
    have hlint_eq : ∫⁻ ω, ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ₑ ^ q ∂P =
        ENNReal.ofReal (∫ ω, ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_rpow
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    rw [hlint_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvb := B.integral_sum_finset_nodeInnovationTerm_rpow_le hLaw hA2 hlam hdet0 hA3 t n r j
      (F_M M)
    have hnode_int : ∀ u : {v : List ℕ // v.length = n},
        ∫ ω, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P ≤
          C_δ * C_Y * ∫ ω, g u.1 ω ∂P := fun u ↦
      B.integral_nodeInnovationTerm_rpow_le hLaw hA3 hq_pos hϑ_pos A t u.1 r j
        C_δ hnode_le hCδ_pos.le
    calc ∫ ω, ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P
        ≤ 4 * ∑ u ∈ F_M M, ∫ ω, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ^ q ∂P := hvb
      _ ≤ 4 * ∑ u ∈ F_M M, (C_δ * C_Y * ∫ ω, g u.1 ω ∂P) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ hnode_int u) (by norm_num)
      _ = 4 * C_δ * C_Y * ∑ u ∈ F_M M, ∫ ω, g u.1 ω ∂P := by rw [← mul_sum]; ring
      _ ≤ 4 * C_δ * C_Y * ∑' u : {v : List ℕ // v.length = n}, ∫ ω, g u.1 ω ∂P :=
          mul_le_mul_of_nonneg_left
            (hg_summ.sum_le_tsum (F_M M) fun u _ ↦ integral_nonneg fun ω ↦ by
              dsimp only [g]
              by_cases hmem : u.1 ∈ B.familyTree ω
              · have h1 : ω ∈ {ω' : Ω | u.1 ∈ B.familyTree ω'} := hmem
                rw [Set.indicator_of_mem h1]; exact (Real.exp_pos _).le
              · have h1 : ω ∉ {ω' : Ω | u.1 ∈ B.familyTree ω'} := hmem
                rw [Set.indicator_of_notMem h1]; exact le_rfl)
            (mul_nonneg (mul_nonneg (by norm_num) hCδ_pos.le) hCY_nn)
      _ ≤ B_n := mul_le_mul_of_nonneg_left hg_tsum_le
          (mul_nonneg (mul_nonneg (by norm_num) hCδ_pos.le) hCY_nn)
  have hae_ev : ∀ᵐ ω ∂P, ∀ᶠ M in atTop,
      ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ₑ ^ q =
        ‖B.nermanGenerationDiff lam A r j t n ω‖ₑ ^ q := by
    filter_upwards [B.ae_finite_birthTime_le hLaw hA2 t] with ω hfin
    let F_ω : Finset {v : List ℕ // v.length = n} :=
      hfin.toFinset.subtype fun v ↦ v.length = n
    refine eventually_atTop.mpr ⟨F_ω.sup Encodable.encode + 1, fun M hM ↦ ?_⟩
    have hsub_supp : ∀ u : {v : List ℕ // v.length = n},
        u ∉ F_M M → B.nodeInnovationTerm lam A t u.1 ω r j = 0 := fun u hu ↦ by
      have hu' : u ∉ F_ω := fun hu_in ↦ hu <| mem_biUnion.mpr
        ⟨Encodable.encode u, mem_range.mpr (Nat.lt_of_le_of_lt (le_sup hu_in) hM), by simp⟩
      have hnot : ω ∉ {ω' : Ω | u.1 ∈ B.familyTree ω' ∧ B.birthTime u.1 ω' ≤ ENNReal.ofReal t} :=
        fun hmem ↦ hu' ((mem_subtype).mpr (hfin.mem_toFinset.mpr hmem))
      rw [nodeInnovationTerm_def, Set.indicator_of_notMem hnot, Matrix.zero_apply]
    rw [nermanGenerationDiff_def, tsum_eq_sum hsub_supp]
  have hmeas_M : ∀ M : ℕ,
      AEMeasurable (fun ω ↦ ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ₑ ^ q) P :=
    fun M ↦
      ((Finset.stronglyMeasurable_fun_sum (F_M M) fun u _ ↦
        (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A t u.1 r j).mono
          (B.nodeSigma_le u.1)).aestronglyMeasurable.eNorm).pow_const q
  have hlim_eq : (fun ω ↦ ‖B.nermanGenerationDiff lam A r j t n ω‖ₑ ^ q) =ᵐ[P]
      fun ω ↦ Filter.liminf (fun M ↦ ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ₑ ^ q)
        atTop := by
    filter_upwards [hae_ev] with ω hω
    exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' (hω.mono fun _ h ↦ h.symm))).symm
  have hlint_le : ∫⁻ ω, ‖B.nermanGenerationDiff lam A r j t n ω‖ₑ ^ q ∂P ≤ ENNReal.ofReal B_n := by
    calc ∫⁻ ω, ‖B.nermanGenerationDiff lam A r j t n ω‖ₑ ^ q ∂P
        = ∫⁻ ω, Filter.liminf (fun M ↦
            ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ₑ ^ q) atTop ∂P :=
          lintegral_congr_ae hlim_eq
      _ ≤ Filter.liminf (fun M ↦
            ∫⁻ ω, ‖∑ u ∈ F_M M, B.nodeInnovationTerm lam A t u.1 ω r j‖ₑ ^ q ∂P) atTop :=
          lintegral_liminf_le' hmeas_M
      _ ≤ ENNReal.ofReal B_n := by
          rw [← Filter.liminf_const (f := (atTop : Filter ℕ)) (ENNReal.ofReal B_n)]
          exact Filter.liminf_le_liminf (Eventually.of_forall hF_bound)
  have hD_sm : StronglyMeasurable[B.genSigma (n + 1)] (B.nermanGenerationDiff lam A r j t n) :=
    stronglyMeasurable_tsum_sub fun u ↦
      (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A t u.1 r j).mono
        (B.nodeSigma_le_genSigma (by rw [u.2]; exact Nat.lt_succ_self n))
  obtain ⟨_, hint_q, _, hle⟩ := memLp_of_lintegral_enorm_le hq₁ hBn_nn
    ((hD_sm.mono (B.genSigma_le (n + 1))).aestronglyMeasurable) hlint_le
  exact ⟨hint_q, hle⟩

theorem isMartingaleDifference_nermanGenerationDiff {P : Measure Ω} {α : ℝ}
    (hLaw : B.IsIIDBranchingLaw P) (hA2 : B.IsMalthusianParameter P α)
    {lam : ℂ} (hlam : lam ∈ interior (B.laplaceDomain P))
    (hdet0 : (1 - B.laplaceMatrix P lam).det = 0)
    (t : ℝ) (r : Fin (resolventPoleOrder (B.laplaceMatrix P) lam)) (j : Fin p) :
    let A := resolventPoleMatrices (B.laplaceMatrix P) lam
    IsMartingaleDifference (fun n ω ↦ (B.nermanGenerationDiff lam A r j t n ω).re)
      B.genFiltration P ∧
    IsMartingaleDifference (fun n ω ↦ (B.nermanGenerationDiff lam A r j t n ω).im)
      B.genFiltration P := by
  intro A
  have instP : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hsm : ∀ n, StronglyMeasurable[B.genFiltration (n + 1)]
      (B.nermanGenerationDiff lam A r j t n) := fun n ↦ by
    rw [B.genFiltration_apply (n + 1)]
    exact stronglyMeasurable_tsum_sub fun u ↦
      (B.stronglyMeasurable_nodeInnovationTerm_apply_nodeSigma lam A t u.1 r j).mono
        (B.nodeSigma_le_genSigma (by rw [u.2]; exact Nat.lt_succ_self n))
  have hsumm_all : Summable fun u : List ℕ ↦
      ∫ ω, ‖B.nodeInnovationTerm lam A t u ω r j‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun u ↦ ?_) (B.summable_integral_norm_innovation_term hLaw hA2 hlam A t)
    exact integral_mono (B.integrable_nodeInnovationTerm_apply hLaw hlam A t u r j).norm
      (B.integrable_nodeInnovationTerm hLaw hlam A t u).norm
      fun ω ↦ Matrix.norm_apply_le_l2_opNorm _ r j
  have hsumm_gen : ∀ n : ℕ, Summable fun u : {v : List ℕ // v.length = n} ↦
      ∫ ω, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ∂P :=
    fun n ↦ hsumm_all.subtype fun v : List ℕ ↦ v.length = n
  have hint_gen : ∀ n : ℕ, Integrable (B.nermanGenerationDiff lam A r j t n) P := fun n ↦
    integrable_tsum_of_summable_integral_norm
      (fun u ↦ B.integrable_nodeInnovationTerm_apply hLaw hlam A t u.1 r j) (hsumm_gen n)
  have hE0 : ∀ (n : ℕ) (E : Set Ω), MeasurableSet[B.genFiltration n] E →
      ∫ ω in E, B.nermanGenerationDiff lam A r j t n ω ∂P = 0 := fun n E hE ↦ by
    have hE_mΩ : MeasurableSet E := B.genFiltration.le n E hE
    have hu_int : ∀ u : {v : List ℕ // v.length = n},
        Integrable (fun ω ↦ B.nodeInnovationTerm lam A t u.1 ω r j) P :=
      fun u ↦ B.integrable_nodeInnovationTerm_apply hLaw hlam A t u.1 r j
    have hsumm_E : Summable fun u : {v : List ℕ // v.length = n} ↦
        ∫ ω in E, ‖B.nodeInnovationTerm lam A t u.1 ω r j‖ ∂P :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun u ↦ integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (hu_int u).norm)
        (hsumm_gen n)
    have htsum_eq : ∫ ω in E, ∑' u : {v : List ℕ // v.length = n},
          B.nodeInnovationTerm lam A t u.1 ω r j ∂P =
        ∑' u : {v : List ℕ // v.length = n},
          ∫ ω in E, B.nodeInnovationTerm lam A t u.1 ω r j ∂P :=
      @integral_tsum_of_summable_integral_norm _ _ _ _ (P.restrict E) _ _ _ _
        (fun u ↦ (hu_int u).integrableOn) hsumm_E
    simp_rw [B.nermanGenerationDiff_def]
    rw [htsum_eq]
    have hterm0 : ∀ u : {v : List ℕ // v.length = n},
        ∫ ω in E, B.nodeInnovationTerm lam A t u.1 ω r j ∂P = 0 := fun u ↦ by
      have huS : u.1 ∉ {w : List ℕ | w.length < n} := fun hlt ↦ hlt.ne u.2
      have hpref : {w : List ℕ | w <+: u.1 ∧ w ≠ u.1} ⊆ {w : List ℕ | w.length < n} := by
        rintro w ⟨⟨a, ha⟩, hne⟩
        have ha0 : a ≠ [] := fun h ↦ hne (by simpa [h] using ha)
        have hlen_a : 0 < a.length := List.length_pos_iff.mpr ha0
        have hsum : w.length + a.length = u.1.length := by
          simpa [List.length_append] using congrArg List.length ha
        have hu_len : u.1.length = n := u.2
        change w.length < n
        linarith
      have hce := B.condExp_nodeInnovationTerm_eq_zero_of_reproSetSigma hLaw hA2 hlam hdet0 t u.1
        huS hpref r j (hu_int u)
      have hE' : MeasurableSet[B.reproSetSigma {w : List ℕ | w.length < n}] E := by
        rw [← B.genSigma_def, ← B.genFiltration_apply]; exact hE
      have hre0 : ∫ ω in E, (B.nodeInnovationTerm lam A t u.1 ω r j).re ∂P = 0 := by
        have hset := setIntegral_condExp (B.reproSetSigma_le {w : List ℕ | w.length < n})
          (Complex.reCLM.integrable_comp (hu_int u)) hE'
        dsimp only [Complex.reCLM_apply] at hset
        rw [← hset, setIntegral_congr_ae hE_mΩ (hce.1.mono fun _ h _ ↦ h)]
        simp
      have him0 : ∫ ω in E, (B.nodeInnovationTerm lam A t u.1 ω r j).im ∂P = 0 := by
        have hset := setIntegral_condExp (B.reproSetSigma_le {w : List ℕ | w.length < n})
          (Complex.imCLM.integrable_comp (hu_int u)) hE'
        dsimp only [Complex.imCLM_apply] at hset
        rw [← hset, setIntegral_congr_ae hE_mΩ (hce.2.mono fun _ h _ ↦ h)]
        simp
      have hre_comm : (∫ ω in E, B.nodeInnovationTerm lam A t u.1 ω r j ∂P).re =
          ∫ ω in E, (B.nodeInnovationTerm lam A t u.1 ω r j).re ∂P := by
        simpa only [Complex.reCLM_apply] using
          (Complex.reCLM.integral_comp_comm ((hu_int u).integrableOn (s := E))).symm
      have him_comm : (∫ ω in E, B.nodeInnovationTerm lam A t u.1 ω r j ∂P).im =
          ∫ ω in E, (B.nodeInnovationTerm lam A t u.1 ω r j).im ∂P := by
        simpa only [Complex.imCLM_apply] using
          (Complex.imCLM.integral_comp_comm ((hu_int u).integrableOn (s := E))).symm
      apply Complex.ext
      · rw [hre_comm, hre0, Complex.zero_re]
      · rw [him_comm, him0, Complex.zero_im]
    simp only [hterm0, tsum_zero]
  refine ⟨isMartingaleDifference_iff.mpr
      ⟨fun n ↦ Complex.reCLM.continuous.comp_stronglyMeasurable (hsm n),
        fun n ↦ Complex.reCLM.integrable_comp (hint_gen n), fun n ↦ ?_⟩,
    isMartingaleDifference_iff.mpr
      ⟨fun n ↦ Complex.imCLM.continuous.comp_stronglyMeasurable (hsm n),
        fun n ↦ Complex.imCLM.integrable_comp (hint_gen n), fun n ↦ ?_⟩⟩
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (B.genFiltration.le n)
      (Complex.reCLM.integrable_comp (hint_gen n)) (fun _ _ _ ↦ integrableOn_zero)
      (fun E hE _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero]
    have hcomm : ∫ ω in E, (B.nermanGenerationDiff lam A r j t n ω).re ∂P =
        (∫ ω in E, B.nermanGenerationDiff lam A r j t n ω ∂P).re := by
      simpa only [Complex.reCLM_apply] using
        Complex.reCLM.integral_comp_comm ((hint_gen n).integrableOn (s := E))
    rw [hcomm, hE0 n E hE, Complex.zero_re]
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (B.genFiltration.le n)
      (Complex.imCLM.integrable_comp (hint_gen n)) (fun _ _ _ ↦ integrableOn_zero)
      (fun E hE _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
    simp only [Pi.zero_apply, integral_zero]
    have hcomm : ∫ ω in E, (B.nermanGenerationDiff lam A r j t n ω).im ∂P =
        (∫ ω in E, B.nermanGenerationDiff lam A r j t n ω ∂P).im := by
      simpa only [Complex.imCLM_apply] using
        Complex.imCLM.integral_comp_comm ((hint_gen n).integrableOn (s := E))
    rw [hcomm, hE0 n E hE, Complex.zero_im]

end MultitypeBranchingProcess

end Papers.arxiv_2507_21887
