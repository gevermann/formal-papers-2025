module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08924.MixingCoefficients

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Trim
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Mixing Covariance Inequalities and Sub-Sigma-Algebra Dominance Bounds

Formalizes the $L^2$–$L^2$, $L^1$–$L^1$, and $L^1$–$L^\infty$ covariance bounds under $\rho$-,
$\psi$-, and $\varphi$-mixing together with the sub-$\sigma$-algebra comparison inequalities
$\rho(\mathcal{A}, \mathcal{B}) \le \psi(\mathcal{A}, \mathcal{B})$ and
$\rho(\mathcal{A}, \mathcal{B}) \le
2\,\varphi(\mathcal{A}, \mathcal{B})^{1/2}\varphi(\mathcal{B}, \mathcal{A})^{1/2} \le
2\,\varphi(\mathcal{A}, \mathcal{B})^{1/2}$ from Section 4.1 of Pathirana and Schenker
(`arXiv:2509.08924v1`).

## Main declarations

* `Papers.«arxiv-2509.08924».abs_covariance_le_rhoMixing_mul_sqrt_variance`,
  `abs_covariance_le_rhoMixing_mul_eLpNorm`: covariance bounds under $\rho$-mixing.
* `Papers.«arxiv-2509.08924».abs_covariance_le_psiMixing_toReal_mul_eLpNorm`,
  `ofReal_abs_covariance_le_psiMixing_mul_eLpNorm`: covariance bounds under $\psi$-mixing.
* `Papers.«arxiv-2509.08924».abs_covariance_le_two_mul_phiMixing_mul_eLpNorm`,
  `ofReal_abs_covariance_le_two_mul_phiMixing_mul_eLpNorm`: covariance bounds under
  $\varphi$-mixing.
* `Papers.«arxiv-2509.08924».ofReal_rhoMixing_le_psiMixing`,
  `rhoMixing_le_two_mul_phiMixing_rpow_mul_rpow`, `two_mul_phiMixing_rpow_mul_rpow_le`,
  `rhoMixing_le_two_mul_phiMixing_rpow`: comparison bounds between $\rho$-, $\psi$-, and
  $\varphi$-mixing.

## Source correspondence

Corresponds to `Sections/4_mixing.tex`, Subsection 4.1:
* `\label{lemma:covariance_bounds}`: `abs_covariance_le_rhoMixing_mul_sqrt_variance`,
  `abs_covariance_le_rhoMixing_mul_eLpNorm`, `abs_covariance_le_psiMixing_toReal_mul_eLpNorm`,
  `ofReal_abs_covariance_le_psiMixing_mul_eLpNorm`,
  `abs_covariance_le_two_mul_phiMixing_mul_eLpNorm`,
  `ofReal_abs_covariance_le_two_mul_phiMixing_mul_eLpNorm`.
* `\label{prop:rho_small_psi}`: `ofReal_rhoMixing_le_psiMixing`.
* `\label{prop:phi_small_psi}`: `rhoMixing_le_two_mul_phiMixing_rpow_mul_rpow`,
  `two_mul_phiMixing_rpow_mul_rpow_le`, `rhoMixing_le_two_mul_phiMixing_rpow`.

-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2509_08924

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma toReal_eLpNorm_one_eq_integral_abs {f : Ω → ℝ} (hf : Integrable f μ) :
    (eLpNorm f 1 μ).toReal = ∫ ω, |f ω| ∂μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
  simp only [Real.norm_eq_abs]

private lemma eLpNorm_two_toReal_eq_sqrt_integral_sq {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (eLpNorm X 2 μ).toReal = Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := by
  have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin : ∫⁻ ω, ‖X ω‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (ae_of_all μ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hX.aestronglyMeasurable, ENNReal.toReal_ofNat, hlin,
    ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow]

private lemma eLpNorm_two_sub_mean_eq_sqrt_variance [IsFiniteMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (eLpNorm (X - fun _ ↦ μ[X]) 2 μ).toReal = Real.sqrt Var[X; μ] := by
  rw [eLpNorm_two_toReal_eq_sqrt_integral_sq (hX.sub (memLp_const _)),
    ProbabilityTheory.variance_eq_integral hX.aemeasurable]; rfl

private lemma sqrt_variance_le_eLpNorm_two [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : MemLp X 2 μ) : Real.sqrt Var[X; μ] ≤ (eLpNorm X 2 μ).toReal := by
  rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hX]
  exact Real.sqrt_le_sqrt (ProbabilityTheory.variance_le_expectation_sq hX.aestronglyMeasurable)

private lemma abs_covariance_le_eLpNorm_two_mul [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ (eLpNorm X 2 μ).toReal * (eLpNorm Y 2 μ).toReal :=
  (ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hX hY).trans
    (mul_le_mul (sqrt_variance_le_eLpNorm_two hX) (sqrt_variance_le_eLpNorm_two hY)
      (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)


end Helpers

section CovarianceBounds

variable {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Standard-deviation form of the $\rho$-mixing covariance bound:
$|\mathrm{cov}(X, Y)| \le \rho(\mathcal{A}, \mathcal{B}) \sqrt{\mathrm{Var}(X)}
\sqrt{\mathrm{Var}(Y)}$. -/
theorem abs_covariance_le_rhoMixing_mul_sqrt_variance [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ rhoMixing mA mB μ * Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ] := by
  rw [abs_covariance_eq_abs_pearsonCorr_mul_sqrt_variance hX2 hY2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (abs_pearsonCorr_le_rhoMixing hX hY hX2 hY2)
      (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- $L^2$–$L^2$ covariance bound under $\rho$-mixing:
$|\mathrm{cov}(X, Y)| \le \rho(\mathcal{A}, \mathcal{B}) \|X\|_{L^2} \|Y\|_{L^2}$. -/
theorem abs_covariance_le_rhoMixing_mul_eLpNorm [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ rhoMixing mA mB μ * (eLpNorm X 2 μ).toReal * (eLpNorm Y 2 μ).toReal :=
  (abs_covariance_le_rhoMixing_mul_sqrt_variance hX hY hX2 hY2).trans <| by
    have hρ := rhoMixing_nonneg mA mB μ
    exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_variance_le_eLpNorm_two hX2) hρ)
      (sqrt_variance_le_eLpNorm_two hY2) (Real.sqrt_nonneg _)
      (mul_nonneg hρ ENNReal.toReal_nonneg)

private structure MeasurablePartition (m : MeasurableSpace Ω) where
  vals : Finset ℝ
  fiber : ℝ → Set Ω
  measurableSet_fiber : ∀ a, MeasurableSet[m] (fiber a)
  pairwiseDisjoint : Set.PairwiseDisjoint (vals : Set ℝ) fiber
  iUnion_eq_univ : (⋃ a ∈ vals, fiber a) = Set.univ

private noncomputable def MeasurablePartition.eval {m : MeasurableSpace Ω}
    (P : MeasurablePartition m) (ω : Ω) : ℝ :=
  ∑ a ∈ P.vals, a * (P.fiber a).indicator (fun _ ↦ (1 : ℝ)) ω

private lemma MeasurablePartition.comp_eval {m : MeasurableSpace Ω}
    (P : MeasurablePartition m) (F : ℝ → ℝ) (ω : Ω) :
    F (P.eval ω) = ∑ a ∈ P.vals, F a * (P.fiber a).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  have hmem : ω ∈ ⋃ a ∈ P.vals, P.fiber a := P.iUnion_eq_univ.symm ▸ Set.mem_univ ω
  obtain ⟨a₀, ha₀, hω₀⟩ : ∃ a ∈ P.vals, ω ∈ P.fiber a := by simpa using hmem
  have hnot : ∀ a ∈ P.vals, a ≠ a₀ → ω ∉ P.fiber a := fun a ha hne hω ↦
    Set.disjoint_left.mp (P.pairwiseDisjoint ha ha₀ hne) hω hω₀
  have heval : P.eval ω = a₀ := by
    rw [MeasurablePartition.eval, Finset.sum_eq_single a₀]
    · simp [hω₀]
    · intro a ha hne; simp [hnot a ha hne]
    · exact fun h ↦ absurd ha₀ h
  rw [heval, Finset.sum_eq_single a₀]
  · simp [hω₀]
  · intro a ha hne; simp [hnot a ha hne]
  · exact fun h ↦ absurd ha₀ h

private lemma MeasurablePartition.integral_comp [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (P : MeasurablePartition m) (F : ℝ → ℝ) :
    ∫ ω, F (P.eval ω) ∂μ = ∑ a ∈ P.vals, F a * μ.real (P.fiber a) := by
  have hfn : (fun ω ↦ F (P.eval ω)) =
      fun ω ↦ ∑ a ∈ P.vals, (P.fiber a).indicator (fun _ ↦ F a) ω := by
    ext ω; rw [P.comp_eval F ω]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hω : ω ∈ P.fiber a <;> simp [hω]
  rw [hfn, integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_indicator_const _ (hm _ (P.measurableSet_fiber a)), smul_eq_mul, mul_comm]
  · exact fun a _ ↦ (integrable_const _).indicator (hm _ (P.measurableSet_fiber a))

private lemma MeasurablePartition.memLp_eval [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) (P : MeasurablePartition m) (p : ℝ≥0∞) : MemLp P.eval p μ :=
  memLp_finsetSum P.vals fun a _ ↦
    (memLp_indicator_const p (hm _ (P.measurableSet_fiber a)).nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top μ _))).const_mul a

private lemma exists_partition_sub_eLpNorm_two_lt
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : StronglyMeasurable[m] X) (hX2 : MemLp X 2 μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MeasurablePartition m, (eLpNorm (X - P.eval) 2 μ).toReal < δ := by
  have hX_trim : MemLp X 2 (μ.trim hm) :=
    (eLpNorm_trim hm hX).trans_lt hX2.eLpNorm_lt_top
  obtain ⟨f, hf_lt, -⟩ :=
    @MemLp.exists_simpleFunc_eLpNorm_sub_lt Ω m 2 ℝ _ X (μ.trim hm) hX_trim
      ENNReal.ofNat_ne_top (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ).ne'
  let g : Ω → ℝ := @DFunLike.coe (@SimpleFunc Ω m ℝ) Ω (fun _ ↦ ℝ) _ f
  let P : MeasurablePartition m :=
    { vals := @SimpleFunc.range Ω ℝ m f
      fiber := fun a ↦ g ⁻¹' {a}
      measurableSet_fiber := fun a ↦ @SimpleFunc.measurableSet_fiber Ω ℝ m f a
      pairwiseDisjoint := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
      iUnion_eq_univ := Set.ext fun ω ↦ by
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
        exact ⟨g ω, @SimpleFunc.mem_range_self Ω ℝ m f ω, rfl⟩ }
  have hP_eq : P.eval = g := by
    ext ω; rw [MeasurablePartition.eval, Finset.sum_eq_single (g ω)]
    · have hmem : ω ∈ P.fiber (g ω) := rfl; simp [hmem]
    · intro a _ hne; have hnot : ω ∉ P.fiber a := fun h ↦ hne h.symm; simp [hnot]
    · exact fun h ↦ absurd (@SimpleFunc.mem_range_self Ω ℝ m f ω) h
  refine ⟨P, ?_⟩
  rw [hP_eq, ← eLpNorm_trim hm (hX.sub (@SimpleFunc.stronglyMeasurable Ω ℝ m _ f))]
  have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hf_lt
  rwa [ENNReal.toReal_ofReal hδ.le] at hlt

private lemma covariance_partition_eq_sum [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    (PA : MeasurablePartition mA) (PB : MeasurablePartition mB) :
    cov[PA.eval, PB.eval; μ] = ∑ a ∈ PA.vals, ∑ b ∈ PB.vals,
      a * b * (μ.real (PA.fiber a ∩ PB.fiber b) - μ.real (PA.fiber a) * μ.real (PB.fiber b)) := by
  unfold MeasurablePartition.eval
  rw [ProbabilityTheory.covariance_fun_sum_fun_sum']
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hA := hmA _ (PA.measurableSet_fiber a)
    have hB := hmB _ (PB.measurableSet_fiber b)
    have hf := memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ _))
    have hg := memLp_indicator_const 2 hB.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ _))
    have hmul : ((PA.fiber a).indicator (fun _ ↦ (1 : ℝ)) *
        (PB.fiber b).indicator (fun _ ↦ (1 : ℝ))) =
        (PA.fiber a ∩ PB.fiber b).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h1 : ω ∈ PA.fiber a <;> by_cases h2 : ω ∈ PB.fiber b <;> simp [h1, h2]
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      ProbabilityTheory.covariance_eq_sub hf hg, hmul,
      integral_indicator_const _ (hA.inter hB), integral_indicator_const _ hA,
      integral_indicator_const _ hB, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, mul_one, mul_assoc]
  · exact fun a _ ↦ (memLp_indicator_const 2
      (hmA _ (PA.measurableSet_fiber a)).nullMeasurableSet 1
      (Or.inr (measure_ne_top μ _))).const_mul a
  · exact fun b _ ↦ (memLp_indicator_const 2
      (hmB _ (PB.measurableSet_fiber b)).nullMeasurableSet 1
      (Or.inr (measure_ne_top μ _))).const_mul b

private lemma abs_covariance_partition_le_psiMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) (hfin : psiMixing mA mB μ ≠ ⊤)
    (PA : MeasurablePartition mA) (PB : MeasurablePartition mB) :
    |cov[PA.eval, PB.eval; μ]| ≤
      (psiMixing mA mB μ).toReal * (∫ ω, |PA.eval ω| ∂μ) * (∫ ω, |PB.eval ω| ∂μ) := by
  rw [covariance_partition_eq_sum hmA hmB PA PB, PA.integral_comp hmA abs, PB.integral_comp hmB abs]
  have hterm : ∀ a ∈ PA.vals, ∀ b ∈ PB.vals,
      |a * b * (μ.real (PA.fiber a ∩ PB.fiber b) - μ.real (PA.fiber a) * μ.real (PB.fiber b))| ≤
        ((psiMixing mA mB μ).toReal * (|a| * μ.real (PA.fiber a))) *
          (|b| * μ.real (PB.fiber b)) := by
    intro a _ b _
    have hpsi := ofReal_abs_measureReal_inter_sub_mul_le_psiMixing (μ := μ)
      (PA.measurableSet_fiber a) (PB.measurableSet_fiber b)
    have htop : psiMixing mA mB μ * μ (PA.fiber a) * μ (PB.fiber b) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hfin (measure_ne_top μ _)) (measure_ne_top μ _)
    have hreal := ENNReal.toReal_mono htop hpsi
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul] at hreal
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hreal (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq
      (by simp only [Measure.real]; ring)
  calc
    |∑ a ∈ PA.vals, ∑ b ∈ PB.vals, a * b *
        (μ.real (PA.fiber a ∩ PB.fiber b) - μ.real (PA.fiber a) * μ.real (PB.fiber b))|
        ≤ ∑ a ∈ PA.vals, ∑ b ∈ PB.vals, ((psiMixing mA mB μ).toReal *
            (|a| * μ.real (PA.fiber a))) * (|b| * μ.real (PB.fiber b)) :=
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
            (Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ hterm a ha b hb)
    _ = (psiMixing mA mB μ).toReal * (∑ a ∈ PA.vals, |a| * μ.real (PA.fiber a)) *
          (∑ b ∈ PB.vals, |b| * μ.real (PB.fiber b)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]

private lemma abs_covariance_sub_le [IsProbabilityMeasure μ] {X Y f g : Ω → ℝ}
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) (hf2 : MemLp f 2 μ) (hg2 : MemLp g 2 μ) :
    |cov[X, Y; μ] - cov[f, g; μ]| ≤
      (eLpNorm (X - f) 2 μ).toReal * (eLpNorm Y 2 μ).toReal +
        (eLpNorm f 2 μ).toReal * (eLpNorm (Y - g) 2 μ).toReal := by
  have hsplit : cov[X, Y; μ] - cov[f, g; μ] = cov[X - f, Y; μ] + cov[f, Y - g; μ] := by
    rw [ProbabilityTheory.covariance_sub_left hX2 hf2 hY2,
      ProbabilityTheory.covariance_sub_right hf2 hY2 hg2]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_covariance_le_eLpNorm_two_mul (hX2.sub hf2) hY2)
    (abs_covariance_le_eLpNorm_two_mul hf2 (hY2.sub hg2)))

private lemma eLpNorm_two_toReal_le_add {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm f 2 μ).toReal ≤ (eLpNorm g 2 μ).toReal + (eLpNorm (g - f) 2 μ).toReal := by
  have hsub : f = g - (g - f) := by ext ω; simp
  have hfin := ENNReal.add_ne_top.mpr ⟨hg.eLpNorm_ne_top, (hg.sub hf).eLpNorm_ne_top⟩
  calc (eLpNorm f 2 μ).toReal = (eLpNorm (g - (g - f)) 2 μ).toReal := by rw [← hsub]
    _ ≤ (eLpNorm g 2 μ + eLpNorm (g - f) 2 μ).toReal :=
        ENNReal.toReal_mono hfin (eLpNorm_sub_le (p := 2) (by norm_num))
    _ = (eLpNorm g 2 μ).toReal + (eLpNorm (g - f) 2 μ).toReal :=
        ENNReal.toReal_add hg.eLpNorm_ne_top (hg.sub hf).eLpNorm_ne_top

private lemma eLpNorm_one_toReal_le_add_two [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm f 1 μ).toReal ≤ (eLpNorm g 1 μ).toReal + (eLpNorm (g - f) 2 μ).toReal := by
  have hsub : f = g - (g - f) := by ext ω; simp
  have h12 : eLpNorm (g - f) 1 μ ≤ eLpNorm (g - f) 2 μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have hg1 := (hg.mono_exponent one_le_two).eLpNorm_ne_top
  have hgf1 := (h12.trans_lt (hg.sub hf).eLpNorm_lt_top).ne
  calc (eLpNorm f 1 μ).toReal = (eLpNorm (g - (g - f)) 1 μ).toReal := by rw [← hsub]
    _ ≤ (eLpNorm g 1 μ + eLpNorm (g - f) 1 μ).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg1, hgf1⟩) (eLpNorm_sub_le (p := 1) le_rfl)
    _ = (eLpNorm g 1 μ).toReal + (eLpNorm (g - f) 1 μ).toReal := ENNReal.toReal_add hg1 hgf1
    _ ≤ (eLpNorm g 1 μ).toReal + (eLpNorm (g - f) 2 μ).toReal :=
        add_le_add_right (ENNReal.toReal_mono (hg.sub hf).eLpNorm_ne_top h12) _

/-- Real-valued $L^1$–$L^1$ covariance bound under finite $\psi$-mixing: when
$\psi(\mathcal{A}, \mathcal{B}) < \infty$,
$|\mathrm{cov}(X, Y)| \le \psi(\mathcal{A}, \mathcal{B}) \|X\|_{L^1} \|Y\|_{L^1}$. -/
theorem abs_covariance_le_psiMixing_toReal_mul_eLpNorm [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) (hfin : psiMixing mA mB μ ≠ ⊤)
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤
      (psiMixing mA mB μ).toReal * (eLpNorm X 1 μ).toReal * (eLpNorm Y 1 μ).toReal := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ψ := (psiMixing mA mB μ).toReal
  set M := (eLpNorm X 2 μ).toReal + (eLpNorm Y 2 μ).toReal +
    (eLpNorm X 1 μ).toReal + (eLpNorm Y 1 μ).toReal + 1
  have hψ0 : 0 ≤ ψ := ENNReal.toReal_nonneg
  set δ := min 1 (ε / ((1 + ψ) * (2 * M + 1)))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨PA, hfδ⟩ := exists_partition_sub_eLpNorm_two_lt hmA hX hX2 hδpos
  obtain ⟨PB, hgδ⟩ := exists_partition_sub_eLpNorm_two_lt hmB hY hY2 hδpos
  have hf2 := PA.memLp_eval (μ := μ) hmA 2; have hg2 := PB.memLp_eval (μ := μ) hmB 2
  have hcov_diff := abs_covariance_sub_le hX2 hY2 hf2 hg2
  have hcov_fg := abs_covariance_partition_le_psiMixing hmA hmB hfin PA PB
  rw [← toReal_eLpNorm_one_eq_integral_abs (hf2.integrable one_le_two),
    ← toReal_eLpNorm_one_eq_integral_abs (hg2.integrable one_le_two)] at hcov_fg
  have hf2_le := (eLpNorm_two_toReal_le_add hf2 hX2).trans (add_le_add_right hfδ.le _)
  have hf1_le := (eLpNorm_one_toReal_le_add_two hf2 hX2).trans (add_le_add_right hfδ.le _)
  have hg1_le := (eLpNorm_one_toReal_le_add_two hg2 hY2).trans (add_le_add_right hgδ.le _)
  have htri : |cov[X, Y; μ]| ≤ |cov[PA.eval, PB.eval; μ]| +
      |cov[X, Y; μ] - cov[PA.eval, PB.eval; μ]| := by
    simpa only [add_sub_cancel] using
      abs_add_le (cov[PA.eval, PB.eval; μ]) (cov[X, Y; μ] - cov[PA.eval, PB.eval; μ])
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have h1 : δ * ((1 + ψ) * (2 * M + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hmul : (eLpNorm PA.eval 1 μ).toReal * (eLpNorm PB.eval 1 μ).toReal ≤
      ((eLpNorm X 1 μ).toReal + δ) * ((eLpNorm Y 1 μ).toReal + δ) :=
    mul_le_mul hf1_le hg1_le ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg hδpos.le)
  have hexp : ((eLpNorm X 1 μ).toReal + δ) * ((eLpNorm Y 1 μ).toReal + δ) ≤
      (eLpNorm X 1 μ).toReal * (eLpNorm Y 1 μ).toReal + δ * (2 * M) := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm X 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm Y 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm X 1 μ), ENNReal.toReal_nonneg (a := eLpNorm Y 1 μ)]
  have hstep1 : |cov[X, Y; μ] - cov[PA.eval, PB.eval; μ]| ≤ δ * (2 * M) := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm X 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm Y 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm X 1 μ), ENNReal.toReal_nonneg (a := eLpNorm Y 1 μ),
      ENNReal.toReal_nonneg (a := eLpNorm PA.eval 2 μ), hfδ, hgδ, hf2_le, hcov_diff]
  nlinarith [mul_le_mul_of_nonneg_left hmul hψ0, mul_le_mul_of_nonneg_left hexp hψ0, hcov_fg, h1]

/-- Extended-nonnegative $L^1$–$L^1$ covariance bound under $\psi$-mixing:
$|\mathrm{cov}(X, Y)| \le \psi(\mathcal{A}, \mathcal{B}) \|X\|_{L^1} \|Y\|_{L^1}$. -/
theorem ofReal_abs_covariance_le_psiMixing_mul_eLpNorm [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) :
    ENNReal.ofReal |cov[X, Y; μ]| ≤ psiMixing mA mB μ * eLpNorm X 1 μ * eLpNorm Y 1 μ := by
  by_cases hX0 : eLpNorm X 1 μ = 0
  · have hvar : Var[X; μ] = 0 := by
      rw [ProbabilityTheory.variance_congr ((eLpNorm_eq_zero_iff one_ne_zero).mp hX0)]; simp
    have hle := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hX2 hY2
    rw [hvar, Real.sqrt_zero, zero_mul] at hle; simp [abs_nonpos_iff.mp hle]
  by_cases hY0 : eLpNorm Y 1 μ = 0
  · have hvar : Var[Y; μ] = 0 := by
      rw [ProbabilityTheory.variance_congr ((eLpNorm_eq_zero_iff one_ne_zero).mp hY0)]; simp
    have hle := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hX2 hY2
    rw [hvar, Real.sqrt_zero, mul_zero] at hle; simp [abs_nonpos_iff.mp hle]
  by_cases hfin : psiMixing mA mB μ = ⊤
  · rw [hfin, ENNReal.top_mul hX0, ENNReal.top_mul hY0]; exact le_top
  · have hreal := abs_covariance_le_psiMixing_toReal_mul_eLpNorm hmA hmB hfin hX hY hX2 hY2
    have hX1 := (hX2.mono_exponent one_le_two).eLpNorm_ne_top
    have hY1 := (hY2.mono_exponent one_le_two).eLpNorm_ne_top
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin, ENNReal.ofReal_toReal hX1, ENNReal.ofReal_toReal hY1]

/-- Real-valued $L^1$–$L^\infty$ covariance bound under $\varphi$-mixing:
$|\mathrm{cov}(X, Y)| \le 2\,\varphi(\mathcal{A}, \mathcal{B}) \|X\|_{L^1} \|Y\|_{L^\infty}$. -/
theorem abs_covariance_le_two_mul_phiMixing_mul_eLpNorm [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX1 : Integrable X μ) (hY_top : MemLp Y ∞ μ) :
    |cov[X, Y; μ]| ≤
      2 * ProbabilityTheory.phiMixing mA mB μ * (eLpNorm X 1 μ).toReal *
        (eLpNorm Y ∞ μ).toReal := by
  have hbY : ∀ᵐ ω ∂μ, |Y ω| ≤ (eLpNorm Y ∞ μ).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup Y μ] with ω hω
    rw [← eLpNorm_exponent_top hY_top.aestronglyMeasurable] at hω
    simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.toReal_mono hY_top.eLpNorm_ne_top hω
  rw [toReal_eLpNorm_one_eq_integral_abs hX1]
  exact ProbabilityTheory.abs_covariance_le_two_mul_phiMixing hmA hmB hX hY hX1 hbY

/-- Extended-nonnegative $L^1$–$L^\infty$ covariance bound under $\varphi$-mixing for arbitrary
$X \in L^2(\mathcal{A})$ and $Y \in L^2(\mathcal{B})$, including $\|Y\|_{L^\infty} = \infty$. -/
theorem ofReal_abs_covariance_le_two_mul_phiMixing_mul_eLpNorm [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) :
    ENNReal.ofReal |cov[X, Y; μ]| ≤
      2 * ENNReal.ofReal (ProbabilityTheory.phiMixing mA mB μ) *
        eLpNorm X 1 μ * eLpNorm Y ∞ μ := by
  by_cases hφ0 : ProbabilityTheory.phiMixing mA mB μ = 0
  · have hindep := (ProbabilityTheory.phiMixing_eq_zero_iff_indep (mA := mA) (mB := mB)).mp hφ0
    have hindepXY : X ⟂ᵢ[μ] Y := by
      rw [ProbabilityTheory.IndepFun_iff_Indep]
      exact ProbabilityTheory.indep_of_indep_of_le hindep hX.measurable.comap_le
        hY.measurable.comap_le
    simp [hindepXY.covariance_eq_zero hX2 hY2]
  by_cases hX0 : eLpNorm X 1 μ = 0
  · have hvar : Var[X; μ] = 0 := by
      rw [ProbabilityTheory.variance_congr ((eLpNorm_eq_zero_iff one_ne_zero).mp hX0)]; simp
    have hle := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hX2 hY2
    rw [hvar, Real.sqrt_zero, zero_mul] at hle; simp [abs_nonpos_iff.mp hle]
  by_cases hYtop : eLpNorm Y ∞ μ = ⊤
  · have hφpos : ENNReal.ofReal (ProbabilityTheory.phiMixing mA mB μ) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact lt_of_le_of_ne (ProbabilityTheory.phiMixing_nonneg mA mB μ) (Ne.symm hφ0)
    rw [hYtop, ENNReal.mul_top (mul_ne_zero (mul_ne_zero two_ne_zero hφpos) hX0)]; exact le_top
  · have hY_mem : MemLp Y ∞ μ := lt_top_iff_ne_top.mpr hYtop
    have hreal := abs_covariance_le_two_mul_phiMixing_mul_eLpNorm hmA hmB hX hY
      (hX2.integrable one_le_two) hY_mem
    have hX1 := (hX2.mono_exponent one_le_two).eLpNorm_ne_top
    have hφ_nn := ProbabilityTheory.phiMixing_nonneg mA mB μ
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg zero_le_two hφ_nn) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (mul_nonneg zero_le_two hφ_nn), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hX1, ENNReal.ofReal_toReal hYtop]

end CovarianceBounds

section SubSigmaHierarchy

variable {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Maximal correlation is dominated by $\psi$-mixing:
$\rho(\mathcal{A}, \mathcal{B}) \le \psi(\mathcal{A}, \mathcal{B})$. -/
theorem ofReal_rhoMixing_le_psiMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    ENNReal.ofReal (rhoMixing mA mB μ) ≤ psiMixing mA mB μ := by
  by_cases htop : psiMixing mA mB μ = ⊤
  · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop, rhoMixing_le_iff]
  intro f g hf hg hf2 hg2
  by_cases h0 : Var[f; μ] = 0 ∨ Var[g; μ] = 0
  · rcases h0 with hf0 | hg0
    · simp [ProbabilityTheory.pearsonCorr_def, hf0]
    · simp [ProbabilityTheory.pearsonCorr_def, hg0]
  · push Not at h0
    set f' : Ω → ℝ := f - fun _ ↦ μ[f]; set g' : Ω → ℝ := g - fun _ ↦ μ[g]
    have hf'2 : MemLp f' 2 μ := hf2.sub (memLp_const _)
    have hg'2 : MemLp g' 2 μ := hg2.sub (memLp_const _)
    have hcov_eq : cov[f, g; μ] = cov[f', g'; μ] := by
      change cov[f, g; μ] = cov[fun ω ↦ f ω - μ[f], fun ω ↦ g ω - μ[g]; μ]
      rw [ProbabilityTheory.covariance_sub_const_left (hf2.integrable one_le_two),
        ProbabilityTheory.covariance_sub_const_right (hg2.integrable one_le_two)]
    have hcov_le := abs_covariance_le_psiMixing_toReal_mul_eLpNorm hmA hmB htop
      (hf.sub stronglyMeasurable_const) (hg.sub stronglyMeasurable_const) hf'2 hg'2
    have hf12 : (eLpNorm f' 1 μ).toReal ≤ Real.sqrt Var[f; μ] :=
      (ENNReal.toReal_mono hf'2.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)).trans_eq
        (eLpNorm_two_sub_mean_eq_sqrt_variance hf2)
    have hg12 : (eLpNorm g' 1 μ).toReal ≤ Real.sqrt Var[g; μ] :=
      (ENNReal.toReal_mono hg'2.eLpNorm_ne_top
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)).trans_eq
        (eLpNorm_two_sub_mean_eq_sqrt_variance hg2)
    have hdenom_pos : 0 < Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] :=
      mul_pos (Real.sqrt_pos.mpr
          (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) h0.1.symm))
        (Real.sqrt_pos.mpr
          (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) h0.2.symm))
    rw [ProbabilityTheory.pearsonCorr_def, abs_div, abs_of_nonneg hdenom_pos.le,
      div_le_iff₀ hdenom_pos, hcov_eq]
    have hψ0 : 0 ≤ (psiMixing mA mB μ).toReal := ENNReal.toReal_nonneg
    exact (hcov_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hf12 hψ0) hg12
      ENNReal.toReal_nonneg (mul_nonneg hψ0 (Real.sqrt_nonneg _)))).trans_eq (by ring)


private lemma sum_abs_discrepancy_right_le [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {A : Set Ω} (hA : MeasurableSet[mA] A) (PB : MeasurablePartition mB) :
    ∑ b ∈ PB.vals, |μ.real (A ∩ PB.fiber b) - μ.real A * μ.real (PB.fiber b)| ≤
      2 * ProbabilityTheory.phiMixing mA mB μ * μ.real A := by
  classical
  set d : ℝ → ℝ := fun b ↦ μ.real (A ∩ PB.fiber b) - μ.real A * μ.real (PB.fiber b)
  set Jpos := PB.vals.filter fun b ↦ 0 ≤ d b
  set Jneg := PB.vals.filter fun b ↦ ¬ (0 ≤ d b)
  have hdisj_inter : Set.PairwiseDisjoint (PB.vals : Set ℝ) (fun b ↦ A ∩ PB.fiber b) :=
    fun b₁ hb₁ b₂ hb₂ hne ↦
      (PB.pairwiseDisjoint hb₁ hb₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hsum_B : ∑ b ∈ PB.vals, μ.real (PB.fiber b) = 1 := by
    rw [← measureReal_biUnion_finset (μ := μ) PB.pairwiseDisjoint
      (fun b _ ↦ hmB _ (PB.measurableSet_fiber b)) (fun b _ ↦ measure_ne_top μ _),
      PB.iUnion_eq_univ, probReal_univ]
  have hsum_AB : ∑ b ∈ PB.vals, μ.real (A ∩ PB.fiber b) = μ.real A := by
    rw [← measureReal_biUnion_finset (μ := μ) hdisj_inter
      (fun b _ ↦ (hmA A hA).inter (hmB _ (PB.measurableSet_fiber b)))
      (fun b _ ↦ measure_ne_top μ _), ← Set.inter_iUnion₂, PB.iUnion_eq_univ, Set.inter_univ]
  have hsum_d : ∑ b ∈ PB.vals, d b = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_AB, hsum_B, mul_one, sub_self]
  have hsplit_d : ∑ b ∈ Jpos, d b + ∑ b ∈ Jneg, d b = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, hsum_d]
  have hsum_abs : ∑ b ∈ PB.vals, |d b| = 2 * ∑ b ∈ Jpos, d b := by
    rw [← Finset.sum_filter_add_sum_filter_not PB.vals (fun b ↦ 0 ≤ d b)]
    have h1 : ∑ b ∈ Jpos, |d b| = ∑ b ∈ Jpos, d b :=
      Finset.sum_congr rfl fun b hb ↦ abs_of_nonneg (Finset.mem_filter.mp hb).2
    have h2 : ∑ b ∈ Jneg, |d b| = -∑ b ∈ Jneg, d b := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b hb ↦ abs_of_neg (not_le.mp (Finset.mem_filter.mp hb).2)
    rw [h1, h2]; linarith
  set Bpos : Set Ω := ⋃ b ∈ Jpos, PB.fiber b
  have hBpos_mB : MeasurableSet[mB] Bpos :=
    Finset.measurableSet_biUnion Jpos fun b _ ↦ PB.measurableSet_fiber b
  have hJpos_sub : (Jpos : Set ℝ) ⊆ PB.vals := Finset.coe_subset.mpr (Finset.filter_subset _ _)
  have hBpos_meas : ∑ b ∈ Jpos, μ.real (PB.fiber b) = μ.real Bpos :=
    (measureReal_biUnion_finset (μ := μ) (PB.pairwiseDisjoint.subset hJpos_sub)
      (fun b _ ↦ hmB _ (PB.measurableSet_fiber b)) (fun b _ ↦ measure_ne_top μ _)).symm
  have hABpos_meas : ∑ b ∈ Jpos, μ.real (A ∩ PB.fiber b) = μ.real (A ∩ Bpos) := by
    rw [show A ∩ Bpos = ⋃ b ∈ Jpos, A ∩ PB.fiber b from Set.inter_iUnion₂ _ _]
    exact (measureReal_biUnion_finset (μ := μ) (hdisj_inter.subset hJpos_sub)
      (fun b _ ↦ (hmA A hA).inter (hmB _ (PB.measurableSet_fiber b)))
      (fun b _ ↦ measure_ne_top μ _)).symm
  have hsum_pos : ∑ b ∈ Jpos, d b = μ.real (A ∩ Bpos) - μ.real A * μ.real Bpos := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, hABpos_meas, hBpos_meas]
  rw [hsum_abs, hsum_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (ProbabilityTheory.mul_le_phiMixing_mul (μ := μ) hA hBpos_mB))
    zero_le_two

private lemma abs_covariance_partition_le_peligrad [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    (PA : MeasurablePartition mA) (PB : MeasurablePartition mB) :
    |cov[PA.eval, PB.eval; μ]| ≤
      2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) *
        (ProbabilityTheory.phiMixing mB mA μ) ^ (1 / 2 : ℝ) *
        (eLpNorm PA.eval 2 μ).toReal * (eLpNorm PB.eval 2 μ).toReal := by
  set d : ℝ × ℝ → ℝ := fun p ↦
    μ.real (PA.fiber p.1 ∩ PB.fiber p.2) - μ.real (PA.fiber p.1) * μ.real (PB.fiber p.2)
  have hcov : cov[PA.eval, PB.eval; μ] = ∑ p ∈ PA.vals ×ˢ PB.vals, p.1 * p.2 * d p := by
    rw [covariance_partition_eq_sum hmA hmB PA PB, Finset.sum_product]
  have hcs : ∑ p ∈ PA.vals ×ˢ PB.vals, |p.1 * p.2 * d p| ≤
      Real.sqrt (∑ p ∈ PA.vals ×ˢ PB.vals, p.1 ^ 2 * |d p|) *
        Real.sqrt (∑ p ∈ PA.vals ×ˢ PB.vals, p.2 ^ 2 * |d p|) := by
    have hfac : ∀ p : ℝ × ℝ,
        |p.1 * p.2 * d p| = (|p.1| * Real.sqrt |d p|) * (|p.2| * Real.sqrt |d p|) := fun p ↦ by
      calc |p.1 * p.2 * d p| = |p.1| * |p.2| * |d p| := by rw [abs_mul, abs_mul]
        _ = |p.1| * |p.2| * (Real.sqrt |d p| * Real.sqrt |d p|) := by
            rw [Real.mul_self_sqrt (abs_nonneg (d p))]
        _ = (|p.1| * Real.sqrt |d p|) * (|p.2| * Real.sqrt |d p|) := by ring
    simp_rw [hfac]
    refine (Real.sum_mul_le_sqrt_mul_sqrt (PA.vals ×ˢ PB.vals)
      (fun p ↦ |p.1| * Real.sqrt |d p|) (fun p ↦ |p.2| * Real.sqrt |d p|)).trans_eq ?_
    congr 2 <;> refine Finset.sum_congr rfl fun p _ ↦ by
      rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
  have hrow : ∑ p ∈ PA.vals ×ˢ PB.vals, p.1 ^ 2 * |d p| ≤
      2 * ProbabilityTheory.phiMixing mA mB μ * ∫ ω, (PA.eval ω) ^ 2 ∂μ := by
    rw [Finset.sum_product, PA.integral_comp hmA (fun x ↦ x ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simp only [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (sum_abs_discrepancy_right_le hmA hmB (PA.measurableSet_fiber a) PB) (sq_nonneg _)).trans_eq
      (by ring)
  have hcol : ∑ p ∈ PA.vals ×ˢ PB.vals, p.2 ^ 2 * |d p| ≤
      2 * ProbabilityTheory.phiMixing mB mA μ * ∫ ω, (PB.eval ω) ^ 2 ∂μ := by
    rw [Finset.sum_product_right, PB.integral_comp hmB (fun x ↦ x ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    simp only [← Finset.mul_sum]
    have hsymm : ∀ a : ℝ, |d (a, b)| =
        |μ.real (PB.fiber b ∩ PA.fiber a) - μ.real (PB.fiber b) * μ.real (PA.fiber a)| :=
      fun a ↦ by simp only [d, Set.inter_comm, mul_comm (μ.real (PA.fiber a))]
    simp_rw [hsymm]
    exact (mul_le_mul_of_nonneg_left
      (sum_abs_discrepancy_right_le hmB hmA (PB.measurableSet_fiber b) PA) (sq_nonneg _)).trans_eq
      (by ring)
  have hφAB := ProbabilityTheory.phiMixing_nonneg mA mB μ
  have hφBA := ProbabilityTheory.phiMixing_nonneg mB mA μ
  have hf2 := PA.memLp_eval (μ := μ) hmA 2; have hg2 := PB.memLp_eval (μ := μ) hmB 2
  calc |cov[PA.eval, PB.eval; μ]| ≤ ∑ p ∈ PA.vals ×ˢ PB.vals, |p.1 * p.2 * d p| := by
        rw [hcov]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.sqrt (2 * ProbabilityTheory.phiMixing mA mB μ * ∫ ω, (PA.eval ω) ^ 2 ∂μ) *
          Real.sqrt (2 * ProbabilityTheory.phiMixing mB mA μ * ∫ ω, (PB.eval ω) ^ 2 ∂μ) :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hrow) (Real.sqrt_le_sqrt hcol)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = 2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) *
          (ProbabilityTheory.phiMixing mB mA μ) ^ (1 / 2 : ℝ) *
          (eLpNorm PA.eval 2 μ).toReal * (eLpNorm PB.eval 2 μ).toReal := by
          rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hf2,
            eLpNorm_two_toReal_eq_sqrt_integral_sq hg2,
            Real.sqrt_mul (mul_nonneg zero_le_two hφAB),
            Real.sqrt_mul (mul_nonneg zero_le_two hφBA),
            Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
            Real.sqrt_eq_rpow (ProbabilityTheory.phiMixing mA mB μ),
            Real.sqrt_eq_rpow (ProbabilityTheory.phiMixing mB mA μ)]
          linear_combination (ProbabilityTheory.phiMixing mA mB μ ^ (1 / 2 : ℝ) *
            ProbabilityTheory.phiMixing mB mA μ ^ (1 / 2 : ℝ) *
            Real.sqrt (∫ ω, PA.eval ω ^ 2 ∂μ) * Real.sqrt (∫ ω, PB.eval ω ^ 2 ∂μ)) *
            Real.mul_self_sqrt zero_le_two

private lemma abs_covariance_le_peligrad [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ)
    {X Y : Ω → ℝ} (hX : StronglyMeasurable[mA] X) (hY : StronglyMeasurable[mB] Y)
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤
      2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) *
        (ProbabilityTheory.phiMixing mB mA μ) ^ (1 / 2 : ℝ) *
        (eLpNorm X 2 μ).toReal * (eLpNorm Y 2 μ).toReal := by
  set C := 2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) *
    (ProbabilityTheory.phiMixing mB mA μ) ^ (1 / 2 : ℝ)
  have hC0 : 0 ≤ C := by
    have h1 := ProbabilityTheory.phiMixing_nonneg mA mB μ
    have h2 := ProbabilityTheory.phiMixing_nonneg mB mA μ; positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set M := (eLpNorm X 2 μ).toReal + (eLpNorm Y 2 μ).toReal + 1
  set δ := min 1 (ε / ((1 + C) * (2 * M + 1)))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨PA, hfδ⟩ := exists_partition_sub_eLpNorm_two_lt hmA hX hX2 hδpos
  obtain ⟨PB, hgδ⟩ := exists_partition_sub_eLpNorm_two_lt hmB hY hY2 hδpos
  have hf2 := PA.memLp_eval (μ := μ) hmA 2; have hg2 := PB.memLp_eval (μ := μ) hmB 2
  have hcov_diff := abs_covariance_sub_le hX2 hY2 hf2 hg2
  have hcov_fg := abs_covariance_partition_le_peligrad (μ := μ) hmA hmB PA PB
  have hf2_le := (eLpNorm_two_toReal_le_add hf2 hX2).trans (add_le_add_right hfδ.le _)
  have hg2_le := (eLpNorm_two_toReal_le_add hg2 hY2).trans (add_le_add_right hgδ.le _)
  have htri : |cov[X, Y; μ]| ≤ |cov[PA.eval, PB.eval; μ]| +
      |cov[X, Y; μ] - cov[PA.eval, PB.eval; μ]| := by
    simpa only [add_sub_cancel] using
      abs_add_le (cov[PA.eval, PB.eval; μ]) (cov[X, Y; μ] - cov[PA.eval, PB.eval; μ])
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have h1 : δ * ((1 + C) * (2 * M + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hmul : (eLpNorm PA.eval 2 μ).toReal * (eLpNorm PB.eval 2 μ).toReal ≤
      ((eLpNorm X 2 μ).toReal + δ) * ((eLpNorm Y 2 μ).toReal + δ) :=
    mul_le_mul hf2_le hg2_le ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg hδpos.le)
  have hexp : ((eLpNorm X 2 μ).toReal + δ) * ((eLpNorm Y 2 μ).toReal + δ) ≤
      (eLpNorm X 2 μ).toReal * (eLpNorm Y 2 μ).toReal + δ * (2 * M) := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm X 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm Y 2 μ)]
  have hstep1 : |cov[X, Y; μ] - cov[PA.eval, PB.eval; μ]| ≤ δ * (2 * M) := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm X 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm Y 2 μ),
      ENNReal.toReal_nonneg (a := eLpNorm PA.eval 2 μ), hfδ, hgδ, hf2_le, hcov_diff]
  nlinarith [mul_le_mul_of_nonneg_left hmul hC0, mul_le_mul_of_nonneg_left hexp hC0, hcov_fg, h1]

/-- Peligrad's maximal-correlation bound in terms of symmetric $\varphi$-mixing coefficients:
$\rho(\mathcal{A}, \mathcal{B}) \le
2\,\varphi(\mathcal{A}, \mathcal{B})^{1/2}\varphi(\mathcal{B}, \mathcal{A})^{1/2}$. -/
theorem rhoMixing_le_two_mul_phiMixing_rpow_mul_rpow [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    rhoMixing mA mB μ ≤
      2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) *
        (ProbabilityTheory.phiMixing mB mA μ) ^ (1 / 2 : ℝ) := by
  rw [rhoMixing_le_iff]
  intro X Y hX hY hX2 hY2
  by_cases h0 : Var[X; μ] = 0 ∨ Var[Y; μ] = 0
  · have h1 := ProbabilityTheory.phiMixing_nonneg mA mB μ
    have h2 := ProbabilityTheory.phiMixing_nonneg mB mA μ
    rcases h0 with hX0 | hY0
    · rw [ProbabilityTheory.pearsonCorr_def, hX0, Real.sqrt_zero, zero_mul, div_zero, abs_zero]
      positivity
    · rw [ProbabilityTheory.pearsonCorr_def, hY0, Real.sqrt_zero, mul_zero, div_zero, abs_zero]
      positivity
  · push Not at h0
    set X' : Ω → ℝ := X - fun _ ↦ μ[X]; set Y' : Ω → ℝ := Y - fun _ ↦ μ[Y]
    have hX'2 : MemLp X' 2 μ := hX2.sub (memLp_const _)
    have hY'2 : MemLp Y' 2 μ := hY2.sub (memLp_const _)
    have hcov_eq : cov[X, Y; μ] = cov[X', Y'; μ] := by
      change cov[X, Y; μ] = cov[fun ω ↦ X ω - μ[X], fun ω ↦ Y ω - μ[Y]; μ]
      rw [ProbabilityTheory.covariance_sub_const_left (hX2.integrable one_le_two),
        ProbabilityTheory.covariance_sub_const_right (hY2.integrable one_le_two)]
    have hcov_le := abs_covariance_le_peligrad hmA hmB
      (hX.sub stronglyMeasurable_const) (hY.sub stronglyMeasurable_const) hX'2 hY'2
    rw [eLpNorm_two_sub_mean_eq_sqrt_variance hX2,
      eLpNorm_two_sub_mean_eq_sqrt_variance hY2] at hcov_le
    have hdenom_pos : 0 < Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ] :=
      mul_pos (Real.sqrt_pos.mpr
          (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) h0.1.symm))
        (Real.sqrt_pos.mpr
          (lt_of_le_of_ne (ProbabilityTheory.variance_nonneg _ _) h0.2.symm))
    rw [ProbabilityTheory.pearsonCorr_def, abs_div, abs_of_nonneg hdenom_pos.le,
      div_le_iff₀ hdenom_pos, hcov_eq]
    exact hcov_le.trans_eq (by ring)

/-- One-sided reduction
$2\,\varphi(\mathcal{A}, \mathcal{B})^{1/2}\varphi(\mathcal{B}, \mathcal{A})^{1/2} \le
2\,\varphi(\mathcal{A}, \mathcal{B})^{1/2}$ on a probability space. -/
theorem two_mul_phiMixing_rpow_mul_rpow_le (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) *
        (ProbabilityTheory.phiMixing mB mA μ) ^ (1 / 2 : ℝ) ≤
      2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) := by
  have h1 := ProbabilityTheory.phiMixing_nonneg mA mB μ
  have h2 := ProbabilityTheory.phiMixing_nonneg mB mA μ
  have h2le1 : (ProbabilityTheory.phiMixing mB mA μ) ^ (1 / 2 : ℝ) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow h2 (ProbabilityTheory.phiMixing_le_one mB mA μ) (by positivity)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h2le1
    (show 0 ≤ 2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) by positivity)

/-- One-sided Peligrad bound $\rho(\mathcal{A}, \mathcal{B}) \le
2\,\varphi(\mathcal{A}, \mathcal{B})^{1/2}$ on a probability space. -/
theorem rhoMixing_le_two_mul_phiMixing_rpow [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    rhoMixing mA mB μ ≤ 2 * (ProbabilityTheory.phiMixing mA mB μ) ^ (1 / 2 : ℝ) :=
  (rhoMixing_le_two_mul_phiMixing_rpow_mul_rpow hmA hmB).trans
    (two_mul_phiMixing_rpow_mul_rpow_le mA mB μ)


end SubSigmaHierarchy

end Papers.arxiv_2509_08924
