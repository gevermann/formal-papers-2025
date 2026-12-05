module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.PathPersistence.SplineBridge
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Papers.arxiv_2504_01360.DelayedAcceptance
public import Papers.arxiv_2504_01360.EllipticForward
public import Papers.arxiv_2504_01360.FractionalLaplacian
public import Papers.arxiv_2504_01360.PHRegularizer
public import Papers.arxiv_2504_01360.SqExpGaussian
public import Papers.arxiv_2504_01360.TVPrior
public import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuum Sampling, Hybrid PH-Gaussian Posteriors, and PDE Inversion (`arXiv:2504.01360`)

Formalization of continuum sampling operators on $H^1(a, b)$ and $L^2(a, b)$, general hybrid
posterior well-posedness and Delayed-Acceptance pCN invariance for the 1D and 2D Strategy II
PH-Gaussian hybrid priors (`\label{eqnph}`, `\label{eqn24}`), end-to-end PDE inverse potential
well-posedness and DA-pCN stationarity coupling `EllipticForward`, `SqExpGaussian`,
`FractionalLaplacian`, `PHRegularizer`, and `DelayedAcceptance`, and a concrete $(0, 1)$
continuum witness in Section 4 (`sn-article.tex`, lines
1161–1233) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.01360».intervalNodeEval`,
  `Papers.«arxiv-2504.01360».intervalNodeEval_def`,
  `Papers.«arxiv-2504.01360».intervalNodeEval_apply`,
  `Papers.«arxiv-2504.01360».norm_intervalNodeEval_le`.
* `Papers.«arxiv-2504.01360».intervalCellAverageL`,
  `Papers.«arxiv-2504.01360».intervalCellAverageL_apply`,
  `Papers.«arxiv-2504.01360».intervalCellAverageL_sum_indicatorConstLp`,
  `Papers.«arxiv-2504.01360».uniformCell`,
  `Papers.«arxiv-2504.01360».uniformCell_def`,
  `Papers.«arxiv-2504.01360».uniformCell_subset_Ioo`,
  `Papers.«arxiv-2504.01360».measurableSet_uniformCell`,
  `Papers.«arxiv-2504.01360».volume_uniformCell_pos`,
  `Papers.«arxiv-2504.01360».pairwiseDisjoint_uniformCell`,
  `Papers.«arxiv-2504.01360».intervalDomainLpEquiv`,
  `Papers.«arxiv-2504.01360».intervalDomainCellAverageL`,
  `Papers.«arxiv-2504.01360».intervalDomainCellAverageL_apply`.
* `Papers.«arxiv-2504.01360».hybridRegularized_wellPosed`,
  `Papers.«arxiv-2504.01360».hybridRegularized_daPcn_invariant`,
  `Papers.«arxiv-2504.01360».IsHybridWellPosed`,
  `Papers.«arxiv-2504.01360».IsDaPcnInvariant`,
  `Papers.«arxiv-2504.01360».ph1DStrategyTwo_wellPosed`,
  `Papers.«arxiv-2504.01360».ph1DStrategyTwo_daPcn_invariant`,
  `Papers.«arxiv-2504.01360».ph2DStrategyTwo_wellPosed`,
  `Papers.«arxiv-2504.01360».ph2DStrategyTwo_daPcn_invariant`.
* `Papers.«arxiv-2504.01360».ellipticPH1DStrategyTwo_wellPosed_and_daPcn_invariant`,
  `Papers.«arxiv-2504.01360».phPrior_unitInterval_L2_witness`.

## Source correspondence

* `sn-article.tex`, Section 4 (lines 1161–1233):
  `\label{eqnph}`, `\label{eqn24}`: `hybridRegularized_wellPosed`,
  `hybridRegularized_daPcn_invariant`, `ph1DStrategyTwo_wellPosed`,
  `ph1DStrategyTwo_daPcn_invariant`, `ph2DStrategyTwo_wellPosed`,
  `ph2DStrategyTwo_daPcn_invariant`,
  `ellipticPH1DStrategyTwo_wellPosed_and_daPcn_invariant`,
  `phPrior_unitInterval_L2_witness`.

## Source notes

* `sn-article.tex` lines 1222–1224 (`\label{eqnph}`) and lines 1226–1228 (`\label{eqn24}`) write
  $\mathrm{d}\mu_{\mathrm{post}} / \mathrm{d}\mu_0 = \exp(-\Phi - R)$ omitting the normalizing
  factor $1 / Z$ from `\label{eqn18}`; the `.rnDeriv μ₀` conclusions here supply
  `gibbsDensity μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_01360

open AlgebraicTopology Bornology Filter InformationTheory MeasureTheory ProbabilityTheory Set
open TopologicalSpace
open scoped ENNReal Matrix MatrixOrder NNReal Topology

/-! ### 1. Continuum Sampling Maps on $H^1(a, b)$ and $L^2(a, b)$ -/

section ContinuumSampling

local instance instFactTwoNeTopSampling : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

/-- Continuous linear node-evaluation sampling operator on $H^1(a, b)$. -/
def intervalNodeEval {a b : ℝ} (hab : a < b) {n : ℕ} (x : Fin (n + 1) → Set.Icc a b) :
    TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (ContinuousMap.evalCLM ℝ (x j)).comp (TauCeti.W1p.intervalRepresentativeL hab)

theorem intervalNodeEval_def {a b : ℝ} (hab : a < b) {n : ℕ} (x : Fin (n + 1) → Set.Icc a b) :
    intervalNodeEval hab x = ContinuousLinearMap.pi fun j ↦
      (ContinuousMap.evalCLM ℝ (x j)).comp (TauCeti.W1p.intervalRepresentativeL hab) := by rfl

-- Rewrite before simplification of the open-set coercion inside the Sobolev carrier.
@[simp↓, grind =]
theorem intervalNodeEval_apply {a b : ℝ} (hab : a < b) {n : ℕ} (x : Fin (n + 1) → Set.Icc a b)
    (u : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) (j : Fin (n + 1)) :
    intervalNodeEval hab x u j = TauCeti.W1p.intervalRepresentativeL hab u (x j) := by rfl

/-- Explicit Sobolev operator bound for `Papers.«arxiv-2504.01360».intervalNodeEval`. -/
theorem norm_intervalNodeEval_le {a b : ℝ} (hab : a < b) {n : ℕ} (x : Fin (n + 1) → Set.Icc a b)
    (u : TauCeti.W1p volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2) :
    ‖intervalNodeEval hab x u‖ ≤ TauCeti.sobolevIntervalConst (b - a) * ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg (TauCeti.sobolevIntervalConst_nonneg _)
    (norm_nonneg u))).mpr fun j ↦ by
      rw [intervalNodeEval_apply, Real.norm_eq_abs]
      exact TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hab u (x j)

private def intervalCellAverageₗ {a b : ℝ} {n : ℕ} (I : Fin (n + 1) → Set ℝ)
    (hI : ∀ j, I j ⊆ Set.Ioo a b) :
    Lp ℝ 2 (volume.restrict (Set.Ioo a b)) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun q j := (volume.real (I j))⁻¹ * ∫ t in I j, q t
  map_add' q₁ q₂ := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    ext j
    have hi₁ := ((Lp.memLp q₁).integrable one_le_two).mono_measure
      (Measure.restrict_mono (hI j) le_rfl)
    have hi₂ := ((Lp.memLp q₂).integrable one_le_two).mono_measure
      (Measure.restrict_mono (hI j) le_rfl)
    have hae : (⇑(q₁ + q₂)) =ᵐ[volume.restrict (I j)] fun t ↦ q₁ t + q₂ t :=
      ae_restrict_of_ae_restrict_of_subset (hI j) (Lp.coeFn_add q₁ q₂)
    rw [Pi.add_apply, integral_congr_ae hae, integral_add hi₁ hi₂, mul_add]
  map_smul' c q := by
    ext j
    have hae : (⇑(c • q)) =ᵐ[volume.restrict (I j)] fun t ↦ c * q t :=
      ae_restrict_of_ae_restrict_of_subset (hI j) (Lp.coeFn_smul c q)
    rw [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, integral_congr_ae hae,
      integral_const_mul]; ring

private lemma intervalCellAverageₗ_bound {a b : ℝ} {n : ℕ} (I : Fin (n + 1) → Set ℝ)
    (hI : ∀ j, I j ⊆ Set.Ioo a b) (q : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :
    ‖intervalCellAverageₗ I hI q‖ ≤
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦
        (Real.sqrt (volume.real (I j)))⁻¹) * ‖q‖ := by
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 1) ↦
    (Real.sqrt (volume.real (I j)))⁻¹
  have hC_nn : 0 ≤ C := le_trans (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Finset.le_sup' (fun j : Fin (n + 1) ↦ (Real.sqrt (volume.real (I j)))⁻¹) (Finset.mem_univ 0))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (norm_nonneg q))).mpr fun j ↦ ?_
  change |(volume.real (I j))⁻¹ * ∫ t in I j, q t| ≤ C * ‖q‖
  by_cases hvol0 : volume (I j) = 0
  · rw [Measure.restrict_eq_zero.mpr hvol0, integral_zero_measure, mul_zero, abs_zero]
    exact mul_nonneg hC_nn (norm_nonneg q)
  · have hvol_lt : volume (I j) < ⊤ := (measure_mono (hI j)).trans_lt
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hvol_pos : 0 < volume.real (I j) := ENNReal.toReal_pos hvol0 hvol_lt.ne
    have : IsFiniteMeasure (volume.restrict (I j)) := isFiniteMeasure_restrict.mpr hvol_lt.ne
    have hint := ((Lp.memLp q).mono_measure
      (Measure.restrict_mono (hI j) le_rfl)).integral_norm_le_mul_eLpNorm one_le_two
    rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      ← measureReal_def] at hint
    have heLp : (eLpNorm (⇑q) 2 (volume.restrict (I j))).toReal ≤ ‖q‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top q)
        (eLpNorm_mono_measure (⇑q) (Measure.restrict_mono (hI j) le_rfl))
    have hint' : |∫ t in I j, q t| ≤ Real.sqrt (volume.real (I j)) * ‖q‖ :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
        (hint.trans (mul_le_mul_of_nonneg_left heLp (Real.sqrt_nonneg _)))
    have hsqrt_id : (volume.real (I j))⁻¹ * Real.sqrt (volume.real (I j)) =
        (Real.sqrt (volume.real (I j)))⁻¹ := by
      have hs_ne : Real.sqrt (volume.real (I j)) ≠ 0 := (Real.sqrt_pos.mpr hvol_pos).ne'
      nth_rw 1 [← Real.mul_self_sqrt hvol_pos.le]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]
    have hC_j : (Real.sqrt (volume.real (I j)))⁻¹ ≤ C :=
      Finset.le_sup' (fun k : Fin (n + 1) ↦ (Real.sqrt (volume.real (I k)))⁻¹) (Finset.mem_univ j)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
    calc (volume.real (I j))⁻¹ * |∫ t in I j, q t|
        ≤ (volume.real (I j))⁻¹ * (Real.sqrt (volume.real (I j)) * ‖q‖) :=
          mul_le_mul_of_nonneg_left hint' (inv_nonneg.mpr hvol_pos.le)
      _ = (Real.sqrt (volume.real (I j)))⁻¹ * ‖q‖ := by rw [← mul_assoc, hsqrt_id]
      _ ≤ C * ‖q‖ := mul_le_mul_of_nonneg_right hC_j (norm_nonneg q)

/-- Continuous linear cell-average sampling operator on $L^2(a, b)$. -/
def intervalCellAverageL {a b : ℝ} {n : ℕ} (I : Fin (n + 1) → Set ℝ)
    (hI : ∀ j, I j ⊆ Set.Ioo a b) :
    Lp ℝ 2 (volume.restrict (Set.Ioo a b)) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (intervalCellAverageₗ I hI).mkContinuous _ (intervalCellAverageₗ_bound I hI)

@[simp, grind =]
theorem intervalCellAverageL_apply {a b : ℝ} {n : ℕ} (I : Fin (n + 1) → Set ℝ)
    (hI : ∀ j, I j ⊆ Set.Ioo a b) (q : Lp ℝ 2 (volume.restrict (Set.Ioo a b)))
    (j : Fin (n + 1)) :
    intervalCellAverageL I hI q j = (volume.real (I j))⁻¹ * ∫ t in I j, q t := by rfl

/-- Exact recovery of nodal values on piecewise-constant cell-indicator sums. -/
theorem intervalCellAverageL_sum_indicatorConstLp {a b : ℝ} {n : ℕ} (I : Fin (n + 1) → Set ℝ)
    (hI : ∀ j, I j ⊆ Set.Ioo a b) (hIm : ∀ j, MeasurableSet (I j))
    (hIdisj : Pairwise fun i j ↦ Disjoint (I i) (I j)) (hIpos : ∀ j, 0 < volume (I j))
    (hIfin : ∀ j, volume.restrict (Set.Ioo a b) (I j) ≠ ⊤ := fun j ↦
      ((Measure.restrict_le_self (I j)).trans_lt
        ((measure_mono (hI j)).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))).ne)
    (c : Fin (n + 1) → ℝ) :
    intervalCellAverageL I hI
        (∑ k : Fin (n + 1), c k • indicatorConstLp 2 (hIm k) (hIfin k) (1 : ℝ)) = c := by
  ext j; rw [map_sum, Finset.sum_apply]
  have hterm : ∀ k : Fin (n + 1),
      intervalCellAverageL I hI (c k • indicatorConstLp 2 (hIm k) (hIfin k) (1 : ℝ)) j =
        if k = j then c j else 0 := fun k ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, intervalCellAverageL_apply,
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (hI j) indicatorConstLp_coeFn)]
    by_cases hkj : k = j
    · subst hkj
      have hint : ∫ t in I k, (I k).indicator (fun _ ↦ (1 : ℝ)) t = volume.real (I k) := by
        rw [setIntegral_indicator (hIm k), inter_self, setIntegral_const, smul_eq_mul, mul_one]
      have hvol_pos : 0 < volume.real (I k) := ENNReal.toReal_pos (hIpos k).ne'
        ((measure_mono (hI k)).trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
      rw [hint, inv_mul_cancel₀ hvol_pos.ne', mul_one, ite_eq_left rfl]
    · have hint : ∫ t in I j, (I k).indicator (fun _ ↦ (1 : ℝ)) t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦
          indicator_of_notMem (Set.disjoint_right.mp (hIdisj hkj) ht) _
      rw [hint, mul_zero, mul_zero, ite_eq_right hkj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Uniform partition cells $I_j = (a + j h, a + (j + 1) h)$ of `(a, b)`. -/
def uniformCell (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) : Set ℝ :=
  Set.Ioo (a + (j : ℝ) * (b - a) / (n + 1 : ℝ)) (a + ((j : ℝ) + 1) * (b - a) / (n + 1 : ℝ))

theorem uniformCell_def (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    uniformCell a b n j =
      Set.Ioo (a + (j : ℝ) * (b - a) / (n + 1 : ℝ))
        (a + ((j : ℝ) + 1) * (b - a) / (n + 1 : ℝ)) := by
  rfl

/-- Each uniform cell lies inside `(a, b)` when `a ≤ b`. -/
theorem uniformCell_subset_Ioo {a b : ℝ} (hab : a ≤ b) (n : ℕ) (j : Fin (n + 1)) :
    uniformCell a b n j ⊆ Set.Ioo a b := fun _ ht ↦ by
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hj1 : ((j : ℝ) + 1) ≤ (n + 1 : ℝ) := by exact_mod_cast j.isLt
  have h1 : a ≤ a + (j : ℝ) * (b - a) / (n + 1 : ℝ) := by
    have : 0 ≤ (j : ℝ) * (b - a) / (n + 1 : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hab)) hn.le
    linarith
  have h2 : a + ((j : ℝ) + 1) * (b - a) / (n + 1 : ℝ) ≤ b := by
    have hmul : ((j : ℝ) + 1) * (b - a) / (n + 1 : ℝ) ≤ b - a := by
      rw [mul_comm ((j : ℝ) + 1), mul_div_assoc]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hab) ((div_le_one hn).mpr hj1)
    linarith
  exact ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩

theorem measurableSet_uniformCell (a b : ℝ) (n : ℕ) (j : Fin (n + 1)) :
    MeasurableSet (uniformCell a b n j) := measurableSet_Ioo

/-- Positive Lebesgue measure of `Papers.«arxiv-2504.01360».uniformCell a b n j` for `a < b`. -/
theorem volume_uniformCell_pos {a b : ℝ} (hab : a < b) (n : ℕ) (j : Fin (n + 1)) :
    0 < volume (uniformCell a b n j) := by
  rw [uniformCell, Real.volume_Ioo, ENNReal.ofReal_pos,
    show (a + ((j : ℝ) + 1) * (b - a) / (n + 1 : ℝ)) -
      (a + (j : ℝ) * (b - a) / (n + 1 : ℝ)) = (b - a) / (n + 1 : ℝ) by ring]
  exact div_pos (sub_pos.mpr hab) (by positivity)

/-- Pairwise disjointness of `Papers.«arxiv-2504.01360».uniformCell a b n` when `a ≤ b`. -/
theorem pairwiseDisjoint_uniformCell {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Pairwise fun i j ↦ Disjoint (uniformCell a b n i) (uniformCell a b n j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_iff]; rintro t ⟨hti, htj⟩
  have hij_r : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast (hlt : i.1 + 1 ≤ j.1)
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hle : a + ((i : ℝ) + 1) * (b - a) / (n + 1 : ℝ) ≤
      a + (j : ℝ) * (b - a) / (n + 1 : ℝ) := by gcongr
  linarith [hti.2, htj.1]

private def lineEquiv1D : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma lineEquiv1D_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv1D.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private lemma measurePreserving_lineEquiv1D_Ioo (a b : ℝ) :
    MeasurePreserving lineEquiv1D (volume.restrict (Set.Ioo a b))
      (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))) := by
  have hmp : MeasurePreserving lineEquiv1D volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hpre : lineEquiv1D ⁻¹' SetLike.coe (TauCeti.PDE.intervalDomain a b) = Set.Ioo a b := by
    ext t; have ht : lineEquiv1D t 0 = t := by
      rw [← lineEquiv1D_symm_apply, LinearIsometryEquiv.symm_apply_apply]
    simp [TauCeti.PDE.mem_intervalDomain, ht]
  have hres := hmp.restrict_preimage (TauCeti.PDE.intervalDomain a b).isOpen.measurableSet
  rwa [hpre] at hres

private lemma measurePreserving_lineEquiv1D_symm_Ioo (a b : ℝ) :
    MeasurePreserving lineEquiv1D.symm
      (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b)))
      (volume.restrict (Set.Ioo a b)) := by
  have hmp : MeasurePreserving lineEquiv1D.symm volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
  have hpre : lineEquiv1D.symm ⁻¹' Set.Ioo a b =
      SetLike.coe (TauCeti.PDE.intervalDomain a b) := by
    ext x; simp [TauCeti.PDE.mem_intervalDomain, lineEquiv1D_symm_apply]
  have hres := hmp.restrict_preimage (measurableSet_Ioo (a := a) (b := b))
  rwa [hpre] at hres

/-- Canonical linear isometric equivalence between $L^2(\mathrm{intervalDomain}\;a\;b)$ and
$L^2(a, b)$. -/
def intervalDomainLpEquiv (a b : ℝ) :
    Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo a b)) where
  toFun := Lp.compMeasurePreserving lineEquiv1D (measurePreserving_lineEquiv1D_Ioo a b)
  invFun := Lp.compMeasurePreserving lineEquiv1D.symm (measurePreserving_lineEquiv1D_symm_Ioo a b)
  left_inv q := Lp.ext <|
    (Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving lineEquiv1D (measurePreserving_lineEquiv1D_Ioo a b) q)
      (measurePreserving_lineEquiv1D_symm_Ioo a b)).trans <|
    ((measurePreserving_lineEquiv1D_symm_Ioo a b).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving q (measurePreserving_lineEquiv1D_Ioo a b))).trans
    (ae_of_all _ fun _ ↦ by simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply])
  right_inv q := Lp.ext <|
    (Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving lineEquiv1D.symm (measurePreserving_lineEquiv1D_symm_Ioo a b) q)
      (measurePreserving_lineEquiv1D_Ioo a b)).trans <|
    ((measurePreserving_lineEquiv1D_Ioo a b).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving q (measurePreserving_lineEquiv1D_symm_Ioo a b))).trans
    (ae_of_all _ fun _ ↦ by simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply])
  map_add' q₁ q₂ := map_add _ q₁ q₂
  map_smul' c q := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreserving (c • q) (measurePreserving_lineEquiv1D_Ioo a b),
      Lp.coeFn_smul c (Lp.compMeasurePreserving lineEquiv1D
        (measurePreserving_lineEquiv1D_Ioo a b) q),
      (measurePreserving_lineEquiv1D_Ioo a b).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c q),
      Lp.coeFn_compMeasurePreserving q (measurePreserving_lineEquiv1D_Ioo a b)] with t h1 h2 h3 h4
    change (Lp.compMeasurePreserving lineEquiv1D (measurePreserving_lineEquiv1D_Ioo a b) (c • q)) t
      = (c • Lp.compMeasurePreserving lineEquiv1D (measurePreserving_lineEquiv1D_Ioo a b) q) t
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      h4, Function.comp_apply]
  norm_map' q := Lp.norm_compMeasurePreserving q (measurePreserving_lineEquiv1D_Ioo a b)

/-- Pointwise almost-everywhere action of `(intervalDomainLpEquiv a b).symm`. -/
theorem intervalDomainLpEquiv_symm_coeFn (a b : ℝ)
    (u : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :
    ⇑((intervalDomainLpEquiv a b).symm u) =ᵐ[
      volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))]
      fun x ↦ u (x 0) :=
  (Lp.coeFn_compMeasurePreserving u (measurePreserving_lineEquiv1D_symm_Ioo a b)).trans
    (ae_of_all _ fun x ↦ by simp [Function.comp_apply, lineEquiv1D_symm_apply])

/-- Continuous linear cell-average sampling operator on $L^2(\mathrm{intervalDomain}\;a\;b)$. -/
def intervalDomainCellAverageL {a b : ℝ} {n : ℕ} (I : Fin (n + 1) → Set ℝ)
    (hI : ∀ j, I j ⊆ Set.Ioo a b) :
    Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b))) →L[ℝ]
      (Fin (n + 1) → ℝ) :=
  (intervalCellAverageL I hI).comp
    (intervalDomainLpEquiv a b).toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem intervalDomainCellAverageL_apply {a b : ℝ} {n : ℕ} (I : Fin (n + 1) → Set ℝ)
    (hI : ∀ j, I j ⊆ Set.Ioo a b)
    (q : Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain a b)))) :
    intervalDomainCellAverageL I hI q = intervalCellAverageL I hI (intervalDomainLpEquiv a b q) :=
  by rfl

end ContinuumSampling

/-! ### 2. Hybrid Posterior Well-Posedness and Delayed-Acceptance pCN Invariance -/

section HybridPosteriorWellPosedness

private lemma abs_mahalanobisMisfit_sub_data_le {E : Type*} {m : ℕ}
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef) {G : E → EuclideanSpace ℝ (Fin m)}
    {M r : ℝ} (hG_bdd : ∀ q : E, ‖G q‖ ≤ M)
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)} (hy₁ : ‖y₁‖ < r) (hy₂ : ‖y₂‖ < r) (q : E) :
    |mahalanobisMisfit S G y₁ q - mahalanobisMisfit S G y₂ q| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹)‖ ^ 2 * (M + r) * ‖y₁ - y₂‖ := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹)
  have hA_bd : ∀ y : EuclideanSpace ℝ (Fin m), ‖y‖ < r → ‖A (G q - y)‖ ≤ ‖A‖ * (M + r) :=
    fun y hy ↦ (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hG_bdd q) hy.le)) (norm_nonneg _))
  let B : ℝ := ‖A‖ * (M + r)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hA_bd y₁ hy₁)
  rw [mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt hS, mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt hS]
  change |(1 / 2 : ℝ) * ‖A (G q - y₁)‖ ^ 2 - (1 / 2 : ℝ) * ‖A (G q - y₂)‖ ^ 2| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
    show |‖A (G q - y₁)‖ ^ 2 - ‖A (G q - y₂)‖ ^ 2| =
        (‖A (G q - y₁)‖ + ‖A (G q - y₂)‖) * |‖A (G q - y₁)‖ - ‖A (G q - y₂)‖| by
      rw [← abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← abs_mul]; congr 1; ring]
  calc (1 / 2 : ℝ) * ((‖A (G q - y₁)‖ + ‖A (G q - y₂)‖) * |‖A (G q - y₁)‖ - ‖A (G q - y₂)‖|)
      ≤ (1 / 2 : ℝ) * ((2 * B) * ‖A (G q - y₁) - A (G q - y₂)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hA_bd y₁ hy₁, hA_bd y₂ hy₂])
          (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)) (by positivity)
    _ = B * ‖A (y₂ - y₁)‖ := by rw [← map_sub, sub_sub_sub_cancel_left]; ring
    _ ≤ B * (‖A‖ * ‖y₂ - y₁‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) hB
    _ = ‖A‖ ^ 2 * (M + r) * ‖y₁ - y₂‖ := by rw [norm_sub_rev]; dsimp [B]; ring

/-- **General well-posedness and Hellinger data-Lipschitz stability for bounded Borel-measurable
hybrid regularizers** (`\label{eqnph}`, `\label{eqn24}`). -/
theorem hybridRegularized_wellPosed {Z : Type*} [MeasurableSpace Z]
    {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    {R : Z → ℝ} (hR_meas : Measurable R) {C : ℝ} (hR_bdd : ∀ q, 0 ≤ R q ∧ R q ≤ C)
    {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {G : Z → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G)
    (hG_bdd : ∃ M : ℝ, ∀ q, ‖G q‖ ≤ M) :
    (∀ u_obs, gibbsPosterior (hybridPriorMeasure μ₀ R) (mahalanobisMisfit S G u_obs) =
      gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q)) ∧
    (∀ u_obs, IsProbabilityMeasure
      (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q))) ∧
    (∀ u_obs, (gibbsPosterior μ₀
        (fun q ↦ mahalanobisMisfit S G u_obs q + R q)).rnDeriv μ₀ =ᵐ[μ₀]
      fun q ↦ ENNReal.ofReal
        (gibbsDensity μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q) q)) ∧
    (∀ r > 0, ∃ L > 0, ∀ y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
      hellingerDist
        (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G y₁ q + R q))
        (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G y₂ q + R q)) ≤ L * ‖y₁ - y₂‖) := by
  obtain ⟨M, hM⟩ := hG_bdd; obtain ⟨q₀⟩ := nonempty_of_isProbabilityMeasure μ₀
  have hM_nn : 0 ≤ M := (norm_nonneg (G q₀)).trans (hM q₀)
  have hR_int : Integrable (fun q ↦ Real.exp (-R q)) μ₀ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hR_meas.neg.exp.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
        exact (hR_bdd q).1)
  have hΦ_m : ∀ y, Measurable (mahalanobisMisfit S G y) := measurable_mahalanobisMisfit S hG_meas
  have h_chain : ∀ u_obs, gibbsPosterior (hybridPriorMeasure μ₀ R) (mahalanobisMisfit S G u_obs) =
      gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q) := fun u_obs ↦
    gibbsPosterior_hybridPriorMeasure_of_integrable (hΦ_m u_obs) hR_meas hR_int
  have h_prob : ∀ u_obs, IsProbabilityMeasure
      (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q)) := fun u_obs ↦
    isProbabilityMeasure_gibbsPosterior (Integrable.mono' (integrable_const (1 : ℝ))
      ((hΦ_m u_obs).add hR_meas).neg.exp.aestronglyMeasurable (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff, neg_nonpos]
        exact add_nonneg (mahalanobisMisfit_nonneg hS G u_obs q) (hR_bdd q).1))
  refine ⟨h_chain, h_prob, fun u_obs ↦ by
      rw [← h_chain u_obs]
      exact rnDeriv_gibbsPosterior_hybrid μ₀ (hΦ_m u_obs) hR_meas (gibbsPartition_pos hR_int),
    fun r hr ↦ ?_⟩
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt S)⁻¹)
  let M₀ : ℝ := (1 / 2 : ℝ) * (‖A‖ * (M + r)) ^ 2 + C
  let K₂ : ℝ := ‖A‖ ^ 2 * (M + r)
  let L : ℝ := gibbsDataStabilityConst μ₀ Set.univ M₀ * max 1 K₂ + 1
  have hK_nn := gibbsDataStabilityConst_nonneg μ₀ Set.univ M₀
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂]; positivity
  refine ⟨L, by dsimp [L]; linarith [mul_nonneg hK_nn (le_trans zero_le_one (le_max_left 1 K₂))],
    fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  have hstab := (hellingerDist_gibbsPosterior_le_gibbsDataStabilityConst
    (π₀ := μ₀) (Φy := fun q ↦ mahalanobisMisfit S G y₁ q + R q)
    (Φy' := fun q ↦ mahalanobisMisfit S G y₂ q + R q)
    (M₂ := fun _ ↦ K₂) (B := Set.univ) (M₀ := M₀) (dY := ‖y₁ - y₂‖)
    MeasurableSet.univ (by simp) ((hΦ_m y₁).add hR_meas).aestronglyMeasurable
    ((hΦ_m y₂).add hR_meas).aestronglyMeasurable
    (ae_of_all _ fun q ↦ add_nonneg (mahalanobisMisfit_nonneg hS G y₁ q) (hR_bdd q).1)
    (ae_of_all _ fun q ↦ add_nonneg (mahalanobisMisfit_nonneg hS G y₂ q) (hR_bdd q).1)
    (fun q _ ↦ by
      have hbd : ‖A (G q - y₁)‖ ≤ ‖A‖ * (M + r) :=
        (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (hM q) hy₁.le)) (norm_nonneg _))
      have hsq : (1 / 2 : ℝ) * ‖A (G q - y₁)‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖A‖ * (M + r)) ^ 2 := by gcongr
      rw [mahalanobisMisfit_eq_norm_sq_inv_cfcSqrt hS]
      exact add_le_add (show (1 / 2 : ℝ) * ‖A (G q - y₁)‖ ^ 2 ≤ _ from hsq) (hR_bdd q).2)
    (norm_nonneg _) (integrable_const _)
    (ae_of_all _ fun q ↦ by
      rw [show (mahalanobisMisfit S G y₁ q + R q) - (mahalanobisMisfit S G y₂ q + R q) =
        mahalanobisMisfit S G y₁ q - mahalanobisMisfit S G y₂ q by ring]
      exact abs_mahalanobisMisfit_sub_data_le hS hM hy₁ hy₂ q)).1
  rw [show Real.sqrt (∫ _, K₂ ^ 2 ∂μ₀) = K₂ by simp [Real.sqrt_sq hK₂_nn]] at hstab
  exact hstab.trans (mul_le_mul_of_nonneg_right
    (by dsimp [L]; linarith [mul_le_mul_of_nonneg_left (le_max_right 1 K₂) hK_nn]) (norm_nonneg _))

/-- **Delayed-Acceptance pCN invariance** for any Borel-measurable hybrid regularizer `R`. -/
theorem hybridRegularized_daPcn_invariant {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {μ₀ : Measure Z} [IsGaussian μ₀] (hmean : ∫ q, q ∂μ₀ = 0)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {R : Z → ℝ} (hR_meas : Measurable R)
    {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) {G : Z → EuclideanSpace ℝ (Fin m)}
    (hG_meas : Measurable G) (u_obs : EuclideanSpace ℝ (Fin m)) (a : ℝ) :
    IsMarkovKernel (daPcnKernel μ₀ ρ (mahalanobisMisfit S G u_obs) R a) ∧
    (daPcnKernel μ₀ ρ (mahalanobisMisfit S G u_obs) R a).IsReversible
      (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q)) ∧
    (daPcnKernel μ₀ ρ (mahalanobisMisfit S G u_obs) R a).Invariant
      (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q)) := by
  have hΦ_m := measurable_mahalanobisMisfit S hG_meas u_obs
  exact ⟨isMarkovKernel_daPcnKernel μ₀ ρ hΦ_m hR_meas a,
    isReversible_daPcnKernel_gibbsPosterior hmean hρ hΦ_m hR_meas a,
    invariant_daPcnKernel_gibbsPosterior hmean hρ hΦ_m hR_meas a⟩

/-- Hybrid Bayes well-posedness bundle: posterior chaining, normalization, Radon–Nikodym
derivative, and local Hellinger data-Lipschitz stability. -/
@[expose] def IsHybridWellPosed {Z : Type*} [MeasurableSpace Z] (μ₀ : Measure Z) (R : Z → ℝ)
    {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (G : Z → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ u_obs, gibbsPosterior (hybridPriorMeasure μ₀ R) (mahalanobisMisfit S G u_obs) =
    gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q)) ∧
  (∀ u_obs, IsProbabilityMeasure
    (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q))) ∧
  (∀ u_obs, (gibbsPosterior μ₀
      (fun q ↦ mahalanobisMisfit S G u_obs q + R q)).rnDeriv μ₀ =ᵐ[μ₀]
    fun q ↦ ENNReal.ofReal
      (gibbsDensity μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q) q)) ∧
  (∀ r > 0, ∃ L > 0, ∀ y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
    hellingerDist
      (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G y₁ q + R q))
      (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G y₂ q + R q)) ≤ L * ‖y₁ - y₂‖)

/-- Delayed-Acceptance pCN transition kernel Markov, reversibility, and invariance bundle. -/
@[expose] def IsDaPcnInvariant {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z]
    (μ₀ : Measure Z) (ρ : ℝ) (R : Z → ℝ)
    {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) (G : Z → EuclideanSpace ℝ (Fin m))
    (u_obs : EuclideanSpace ℝ (Fin m)) (a : ℝ) : Prop :=
  IsMarkovKernel (daPcnKernel μ₀ ρ (mahalanobisMisfit S G u_obs) R a) ∧
  (daPcnKernel μ₀ ρ (mahalanobisMisfit S G u_obs) R a).IsReversible
    (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q)) ∧
  (daPcnKernel μ₀ ρ (mahalanobisMisfit S G u_obs) R a).Invariant
    (gibbsPosterior μ₀ (fun q ↦ mahalanobisMisfit S G u_obs q + R q))

/-- **Well-posedness and Hellinger data-Lipschitz stability for the 1D Strategy II PH-Gaussian
hybrid prior** (`\label{eqnph}`, `\label{eqn24}`). -/
theorem ph1DStrategyTwo_wellPosed {Z : Type*} [MeasurableSpace Z]
    {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    {n : ℕ} {lam θ β : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hβ : 0 < β)
    {samp : Z → (Fin (n + 1) → ℝ)} (hsamp : Measurable samp)
    {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {G : Z → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G)
    (hG_bdd : ∃ M : ℝ, ∀ q, ‖G q‖ ≤ M) :
    IsHybridWellPosed μ₀ (fun q ↦ ph1DPotentialStrategyTwo lam θ β (samp q)) S G :=
  hybridRegularized_wellPosed
    ((measurable_ph1DPotentialStrategyTwo n lam θ β).comp hsamp)
    (fun _ ↦ ⟨ph1DPotentialStrategyTwo_nonneg hlam hθ hβ.le _,
      ph1DPotentialStrategyTwo_le hlam hθ hβ _⟩)
    hS hG_meas hG_bdd

/-- **Delayed-Acceptance pCN invariance for the 1D Strategy II PH-Gaussian hybrid posterior**. -/
theorem ph1DStrategyTwo_daPcn_invariant {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {μ₀ : Measure Z} [IsGaussian μ₀] (hmean : ∫ q, q ∂μ₀ = 0)
    {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {n : ℕ} (lam θ β : ℝ) {samp : Z → (Fin (n + 1) → ℝ)} (hsamp : Measurable samp)
    {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) {G : Z → EuclideanSpace ℝ (Fin m)}
    (hG_meas : Measurable G) (u_obs : EuclideanSpace ℝ (Fin m)) (a : ℝ) :
    IsDaPcnInvariant μ₀ ρ (fun q ↦ ph1DPotentialStrategyTwo lam θ β (samp q)) S G u_obs a :=
  hybridRegularized_daPcn_invariant hmean hρ
    ((measurable_ph1DPotentialStrategyTwo n lam θ β).comp hsamp)
    S hG_meas u_obs a

/-- **Well-posedness and Hellinger data-Lipschitz stability for the 2D Strategy II PH-Gaussian
hybrid prior** (`\label{eqnph}`, `\label{eqn24}`). -/
theorem ph2DStrategyTwo_wellPosed {Z : Type*} [MeasurableSpace Z]
    {μ₀ : Measure Z} [IsProbabilityMeasure μ₀]
    {r c : ℕ} {lam θ β : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hβ : 0 < β)
    {samp : Z → Matrix (Fin (r + 1)) (Fin (c + 1)) ℝ} (hsamp : Measurable samp)
    {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {G : Z → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G)
    (hG_bdd : ∃ M : ℝ, ∀ q, ‖G q‖ ≤ M) :
    IsHybridWellPosed μ₀ (fun q ↦ ph2DPotentialStrategyTwo lam θ β (samp q)) S G :=
  hybridRegularized_wellPosed
    ((measurable_ph2DPotentialStrategyTwo r c lam θ β).comp hsamp)
    (fun _ ↦ ⟨ph2DPotentialStrategyTwo_nonneg hlam hθ hβ.le _,
      ph2DPotentialStrategyTwo_le hlam hθ hβ _⟩)
    hS hG_meas hG_bdd

/-- **Delayed-Acceptance pCN invariance for the 2D Strategy II PH-Gaussian hybrid posterior**. -/
theorem ph2DStrategyTwo_daPcn_invariant {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [SecondCountableTopology Z] [CompleteSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {μ₀ : Measure Z} [IsGaussian μ₀] (hmean : ∫ q, q ∂μ₀ = 0)
    {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {r c : ℕ} (lam θ β : ℝ) {samp : Z → Matrix (Fin (r + 1)) (Fin (c + 1)) ℝ}
    (hsamp : Measurable samp) {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ)
    {G : Z → EuclideanSpace ℝ (Fin m)} (hG_meas : Measurable G)
    (u_obs : EuclideanSpace ℝ (Fin m)) (a : ℝ) :
    IsDaPcnInvariant μ₀ ρ (fun q ↦ ph2DPotentialStrategyTwo lam θ β (samp q)) S G u_obs a :=
  hybridRegularized_daPcn_invariant hmean hρ
    ((measurable_ph2DPotentialStrategyTwo r c lam θ β).comp hsamp)
    S hG_meas u_obs a

end HybridPosteriorWellPosedness

/-! ### 3. End-to-End Elliptic PDE Bayesian Well-Posedness & $L^2(0, 1)$ Witness -/

section EndToEndPDEAndWitness

local instance instFactTwoNeTopWitness : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

private lemma ellipticPH1DStrategyTwo_core {d₀ k m : ℕ}
    (hd : d₀ + 1 < 4) {Ω : Opens (EuclideanSpace ℝ (Fin (d₀ + 1)))}
    {instM : MeasurableSpace (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))))}
    (hB : @BorelSpace (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))))
      _ instM)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1)))))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))))
    {x : Fin m → EuclideanSpace ℝ (Fin (d₀ + 1))}
    (hx : ∀ i, x i ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1)))))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {μ₀ : Measure (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))))}
    [IsGaussian μ₀] (hmean : ∫ q, q ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {lam θ β : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hβ : 0 < β)
    {samp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))) →
      (Fin (k + 1) → ℝ)} (hsamp : Measurable samp) (a : ℝ) :
    let G := ellipticPointwiseForward hΩ hc₀ hc f x
    let R : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))) → ℝ :=
      fun q ↦ ph1DPotentialStrategyTwo lam θ β (samp q)
    IsHybridWellPosed μ₀ R S G ∧ ∀ u_obs, IsDaPcnInvariant μ₀ ρ R S G u_obs a := by
  let _ : MeasurableSpace (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1)))))) :=
    instM
  have : BorelSpace (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1)))))) := hB
  let G := ellipticPointwiseForward hΩ hc₀ hc f x
  have hG_meas : Measurable G :=
    measurable_ellipticPointwiseForward hd hΩ hc₀ hc f hx continuous_id
  obtain ⟨M, _, hM⟩ := exists_norm_ellipticPointwiseForward_le hd hΩ hc₀ hc f hx
  exact ⟨ph1DStrategyTwo_wellPosed (μ₀ := μ₀) hlam hθ hβ hsamp hS hG_meas ⟨M, hM⟩,
    fun u_obs ↦ ph1DStrategyTwo_daPcn_invariant (μ₀ := μ₀) hmean hρ lam θ β hsamp S hG_meas
      u_obs a⟩

/-- **End-to-end 1D/2D elliptic PDE Bayesian well-posedness and DA-pCN stationarity** for
$-\Delta u + q u = f$ (`EllipticForward`) with Mahalanobis pointwise misfit (`S.PosDef`),
arbitrary centered Gaussian prior `μ₀` on $L^2(\Omega)$ (`sqExpGaussian`, `perSqExpGaussian`, or
`invNegLaplacianGaussian`), and Strategy II PH regularizer (`PHRegularizer`). -/
theorem ellipticPH1DStrategyTwo_wellPosed_and_daPcn_invariant {d₀ k m : ℕ}
    (hd : d₀ + 1 < 4) {Ω : Opens (EuclideanSpace ℝ (Fin (d₀ + 1)))}
    [MeasurableSpace (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))))]
    (hB : BorelSpace (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1)))))))
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1)))))
    {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))))
    {x : Fin m → EuclideanSpace ℝ (Fin (d₀ + 1))}
    (hx : ∀ i, x i ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1)))))
    {S : Matrix (Fin m) (Fin m) ℝ} (hS : S.PosDef)
    {μ₀ : Measure (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))))}
    [IsGaussian μ₀] (hmean : ∫ q, q ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {lam θ β : ℝ} (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hβ : 0 < β)
    {samp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))) →
      (Fin (k + 1) → ℝ)} (hsamp : Measurable samp) (a : ℝ) :
    let G := ellipticPointwiseForward hΩ hc₀ hc f x
    let R : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (d₀ + 1))))) → ℝ :=
      fun q ↦ ph1DPotentialStrategyTwo lam θ β (samp q)
    IsHybridWellPosed μ₀ R S G ∧ ∀ u_obs, IsDaPcnInvariant μ₀ ρ R S G u_obs a :=
  ellipticPH1DStrategyTwo_core hd hB hΩ hc₀ hc f hx hS hmean hρ hlam hθ hβ hsamp a

private lemma phPrior_unitInterval_core
    (instM : MeasurableSpace
      (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))))
    (hB : @BorelSpace
      (Lp ℝ 2 (volume.restrict (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1))))
      PseudoEMetricSpace.toUniformSpace.toTopologicalSpace instM) :
    let _ := instM
    let Ω := TauCeti.PDE.intervalDomain (0 : ℝ) 1
    let X := Lp ℝ 2 (volume.restrict (SetLike.coe Ω))
    let hbdd := TauCeti.PDE.isBounded_intervalDomain (a := (0 : ℝ)) (b := 1)
    let _ : IsFiniteMeasure (volume.restrict (SetLike.coe Ω)) :=
      isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
    let hne := TauCeti.PDE.nonempty_intervalDomain_iff.2 zero_lt_one
    let μ_per := perSqExpGaussian (instM := instM) (hB := hB) hbdd 1 1
    let μ_lap := invNegLaplacianGaussian (instM := instM) (hB := hB) hbdd hne (3 / 2)
    let f : X := Lp.const 2 _ 1
    let obs : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 3), WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 / 3)]
    let G := ellipticPointwiseForward hbdd (c₀ := 1 / 2) (c₁ := 3) (by norm_num) (by norm_num)
      f obs
    let S_dom := intervalDomainCellAverageL (uniformCell 0 1 3)
      (uniformCell_subset_Ioo zero_le_one 3)
    let R : X → ℝ :=
      fun q ↦ ph1DPotentialStrategyTwo 4 3 (1 / 1000) (S_dom q)
    let u_obs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 1 / 4]
    ∃ q_step : X,
      S_dom q_step = pathSampleSignal ∧
      ph1DPotential (fun _ _ ↦ 1) 4 (S_dom q_step) = 20 ∧
      ph1DPotential (fun _ _ ↦ 1) 4 pathMonotoneSampleSignal = 4 ∧
      (∀ q, 0 ≤ R q ∧ R q ≤ 192000) ∧ 0 < R q_step ∧
      (∀ μ ∈ ({μ_per, μ_lap} : Set (Measure X)),
        gibbsPosterior (hybridPriorMeasure μ R) (mahalanobisMisfit 1 G u_obs) =
          gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G u_obs q + R q) ∧
        IsProbabilityMeasure (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G u_obs q + R q)) ∧
        (∀ r > 0, ∃ L > 0, ∀ y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
          hellingerDist
            (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G y₁ q + R q))
            (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G y₂ q + R q)) ≤ L * ‖y₁ - y₂‖) ∧
        (∀ a : ℝ, (daPcnKernel μ (1 / 2) (mahalanobisMisfit 1 G u_obs) R a).Invariant
          (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G u_obs q + R q)))) := by
  dsimp only
  let Ω := TauCeti.PDE.intervalDomain (0 : ℝ) 1
  let X := Lp ℝ 2 (volume.restrict (SetLike.coe Ω))
  let hbdd := TauCeti.PDE.isBounded_intervalDomain (a := (0 : ℝ)) (b := 1)
  let _ : IsFiniteMeasure (volume.restrict (SetLike.coe Ω)) :=
    isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
  let hne := TauCeti.PDE.nonempty_intervalDomain_iff.2 zero_lt_one
  let μ_per := perSqExpGaussian (instM := instM) (hB := hB) hbdd 1 1
  let μ_lap := invNegLaplacianGaussian (instM := instM) (hB := hB) hbdd hne (3 / 2)
  let f : X := Lp.const 2 _ 1
  let obs : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 3), WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 / 3)]
  let G := ellipticPointwiseForward hbdd (c₀ := 1 / 2) (c₁ := 3) (by norm_num) (by norm_num)
    f obs
  let S_dom := intervalDomainCellAverageL (uniformCell 0 1 3)
    (uniformCell_subset_Ioo zero_le_one 3)
  let R : X → ℝ :=
    fun q ↦ ph1DPotentialStrategyTwo 4 3 (1 / 1000) (S_dom q)
  let u_obs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 1 / 4]
  have hIm := measurableSet_uniformCell 0 1 3
  have hIfin : ∀ j : Fin 4,
      volume.restrict (Set.Ioo (0 : ℝ) 1) (uniformCell 0 1 3 j) ≠ ⊤ := fun j ↦
    ((Measure.restrict_le_self (uniformCell 0 1 3 j)).trans_lt
      ((measure_mono (uniformCell_subset_Ioo zero_le_one 3 j)).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))).ne
  let q_Ioo : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ∑ k : Fin 4, pathSampleSignal k • indicatorConstLp 2 (hIm k) (hIfin k) (1 : ℝ)
  let q_step := (intervalDomainLpEquiv 0 1).symm q_Ioo
  have hS_step : S_dom q_step = pathSampleSignal := by
    rw [show S_dom q_step = intervalCellAverageL (uniformCell 0 1 3)
        (uniformCell_subset_Ioo zero_le_one 3)
        ((intervalDomainLpEquiv 0 1) ((intervalDomainLpEquiv 0 1).symm q_Ioo))
      from rfl, LinearIsometryEquiv.apply_symm_apply]
    exact intervalCellAverageL_sum_indicatorConstLp (uniformCell 0 1 3)
      (uniformCell_subset_Ioo zero_le_one 3) hIm
      (pairwiseDisjoint_uniformCell zero_le_one 3)
      (volume_uniformCell_pos zero_lt_one 3) hIfin pathSampleSignal
  have htv20 : ph1DPotential (fun _ _ ↦ 1) 4 (S_dom q_step) = 20 := by
    rw [hS_step, ph1DPotential_const_one_eq_mul_discreteTV,
      pathSampleSignal_invariants.2.2.2]; norm_num
  have htv4 : ph1DPotential (fun _ _ ↦ 1) 4 pathMonotoneSampleSignal = 4 := by
    rw [ph1DPotential_const_one_eq_mul_discreteTV, discreteTV_pathMonotoneSampleSignal]
    norm_num
  have hR_bdd : ∀ q, 0 ≤ R q ∧ R q ≤ 192000 := fun _ ↦
    ⟨ph1DPotentialStrategyTwo_nonneg (by norm_num) (by norm_num) (by norm_num) _,
      (ph1DPotentialStrategyTwo_le (n := 3) (lam := 4) (θ := 3)
        (β := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) _).trans_eq (by norm_num)⟩
  have hR_step_pos : 0 < R q_step := by
    dsimp only [R]; rw [hS_step, ph1DPotentialStrategyTwo_def, ph1DPotential_def, phAllPairs_def,
      pathPosPairs_pathSampleSignal, pathNegPairs_pathSampleSignal]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
    have hw_pos : ∀ p, 0 < phStrategyTwoWeight 3 (1 / 1000) pathSampleSignal p := fun p ↦
      phStrategyTwoWeight_pos (by norm_num) (by norm_num) _ p
    have hpos1 : 0 < phStrategyTwoWeight 3 (1 / 1000) pathSampleSignal (2, 1) *
        |pathSampleSignal 2 - pathSampleSignal 1| :=
      mul_pos (hw_pos _) (abs_pos.mpr (sub_ne_zero.mpr (by
        rw [pathSampleSignal_one, pathSampleSignal_two]; norm_num)))
    have hnn3 : 0 ≤ phStrategyTwoWeight 3 (1 / 1000) pathSampleSignal
        (globalMinVertex pathSampleSignal, globalMaxVertex pathSampleSignal) *
        |pathSampleSignal (globalMinVertex pathSampleSignal) -
          pathSampleSignal (globalMaxVertex pathSampleSignal)| :=
      mul_nonneg (hw_pos _).le (abs_nonneg _)
    linarith
  have hS_meas : Measurable S_dom := S_dom.continuous.measurable
  have hobs : ∀ i : Fin 2, obs i ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1))) := fun i ↦ by
    fin_cases i <;>
      exact TauCeti.PDE.mem_intervalDomain.2 (by simp [obs]; norm_num)
  refine ⟨q_step, hS_step, htv20, htv4, hR_bdd, hR_step_pos, fun μ hμ ↦ ?_⟩
  rcases hμ with rfl | rfl
  · have instG_per : IsGaussian μ_per := instIsGaussianPerSqExpGaussian hbdd 1 1
    have hres := ellipticPH1DStrategyTwo_wellPosed_and_daPcn_invariant (d₀ := 0) (by omega) hB
      hbdd (c₀ := 1 / 2) (c₁ := 3) (by norm_num) (by norm_num) f hobs Matrix.PosDef.one
      (μ₀ := μ_per) (integral_perSqExpGaussian hbdd 1 1) (ρ := 1 / 2) (by norm_num)
      (lam := 4) (θ := 3) (β := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) hS_meas 0
    dsimp only [IsHybridWellPosed] at hres
    rcases hres with ⟨⟨h1, h2, _, h4⟩, _⟩
    refine ⟨h1 u_obs, h2 u_obs, h4, fun a ↦ ?_⟩
    have ha := (ellipticPH1DStrategyTwo_wellPosed_and_daPcn_invariant (d₀ := 0) (by omega) hB
      hbdd (c₀ := 1 / 2) (c₁ := 3) (by norm_num) (by norm_num) f hobs Matrix.PosDef.one
      (μ₀ := μ_per) (integral_perSqExpGaussian hbdd 1 1) (ρ := 1 / 2) (by norm_num)
      (lam := 4) (θ := 3) (β := 1 / 1000) (by norm_num) (by norm_num) (by norm_num) hS_meas a).2
      u_obs
    dsimp only [IsDaPcnInvariant] at ha
    exact ha.2.2
  · have hres := ellipticPH1DStrategyTwo_wellPosed_and_daPcn_invariant (d₀ := 0) (by omega) hB
      hbdd (c₀ := 1 / 2) (c₁ := 3) (by norm_num) (by norm_num) f hobs Matrix.PosDef.one
      (μ₀ := μ_lap) (integral_invNegLaplacianGaussian hbdd hne (3 / 2)) (ρ := 1 / 2)
      (by norm_num) (lam := 4) (θ := 3) (β := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
      hS_meas 0
    dsimp only [IsHybridWellPosed] at hres
    rcases hres with ⟨⟨h1, h2, _, h4⟩, _⟩
    refine ⟨h1 u_obs, h2 u_obs, h4, fun a ↦ ?_⟩
    have ha := (ellipticPH1DStrategyTwo_wellPosed_and_daPcn_invariant (d₀ := 0) (by omega) hB
      hbdd (c₀ := 1 / 2) (c₁ := 3) (by norm_num) (by norm_num) f hobs Matrix.PosDef.one
      (μ₀ := μ_lap) (integral_invNegLaplacianGaussian hbdd hne (3 / 2)) (ρ := 1 / 2)
      (by norm_num) (lam := 4) (θ := 3) (β := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
      hS_meas a).2 u_obs
    dsimp only [IsDaPcnInvariant] at ha
    exact ha.2.2

/-- **Domain-authentic continuum witness on $L^2(0, 1)$** combining the 1D elliptic PDE
pointwise forward map `ellipticPointwiseForward`, `perSqExpGaussian` and
`invNegLaplacianGaussian`, 4-node cell-average sampling, Strategy II parameters `θ = 3`,
`β = 0.001`, `λ = 4`, benchmark signals `![0, 2, 1, 3]` vs `![1 / 2, 1, 3 / 2]`, and full
hybrid posterior well-posedness and DA-pCN stationarity. -/
theorem phPrior_unitInterval_L2_witness :
    let Ω := TauCeti.PDE.intervalDomain (0 : ℝ) 1
    let X := Lp ℝ 2 (volume.restrict (SetLike.coe Ω))
    let instM : MeasurableSpace X := borel _
    have hB : BorelSpace X := ⟨rfl⟩
    let hbdd := TauCeti.PDE.isBounded_intervalDomain (a := (0 : ℝ)) (b := 1)
    let _ : IsFiniteMeasure (volume.restrict (SetLike.coe Ω)) :=
      isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
    let hne := TauCeti.PDE.nonempty_intervalDomain_iff.2 zero_lt_one
    let μ_per := perSqExpGaussian (instM := instM) (hB := hB) hbdd 1 1
    let μ_lap := invNegLaplacianGaussian (instM := instM) (hB := hB) hbdd hne (3 / 2)
    let f : X := Lp.const 2 _ 1
    let obs : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / 3), WithLp.toLp 2 (fun _ : Fin 1 ↦ 2 / 3)]
    let G := ellipticPointwiseForward hbdd (c₀ := 1 / 2) (c₁ := 3) (by norm_num) (by norm_num)
      f obs
    let S_dom := intervalDomainCellAverageL (uniformCell 0 1 3)
      (uniformCell_subset_Ioo zero_le_one 3)
    let R : X → ℝ :=
      fun q ↦ ph1DPotentialStrategyTwo 4 3 (1 / 1000) (S_dom q)
    let u_obs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 1 / 4]
    ∃ q_step : X,
      S_dom q_step = pathSampleSignal ∧
      ph1DPotential (fun _ _ ↦ 1) 4 (S_dom q_step) = 20 ∧
      ph1DPotential (fun _ _ ↦ 1) 4 pathMonotoneSampleSignal = 4 ∧
      (∀ q, 0 ≤ R q ∧ R q ≤ 192000) ∧ 0 < R q_step ∧
      (∀ μ ∈ ({μ_per, μ_lap} : Set (Measure X)),
        gibbsPosterior (hybridPriorMeasure μ R) (mahalanobisMisfit 1 G u_obs) =
          gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G u_obs q + R q) ∧
        IsProbabilityMeasure (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G u_obs q + R q)) ∧
        (∀ r > 0, ∃ L > 0, ∀ y₁ y₂, ‖y₁‖ < r → ‖y₂‖ < r →
          hellingerDist
            (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G y₁ q + R q))
            (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G y₂ q + R q)) ≤ L * ‖y₁ - y₂‖) ∧
        (∀ a : ℝ, (daPcnKernel μ (1 / 2) (mahalanobisMisfit 1 G u_obs) R a).Invariant
          (gibbsPosterior μ (fun q ↦ mahalanobisMisfit 1 G u_obs q + R q)))) :=
  let _ : MeasurableSpace (Lp ℝ 2 (volume.restrict
    (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := borel _
  have : BorelSpace (Lp ℝ 2 (volume.restrict
    (SetLike.coe (TauCeti.PDE.intervalDomain (0 : ℝ) 1)))) := ⟨rfl⟩
  phPrior_unitInterval_core (borel _) ⟨rfl⟩

end EndToEndPDEAndWitness

end Papers.arxiv_2504_01360
