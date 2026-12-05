module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Papers.arxiv_2503_11099.ExtensionDistance
public import Papers.arxiv_2503_11099.GaussianQuadSolver
public import Papers.arxiv_2503_11099.GaussianTVBounds
public import Papers.arxiv_2503_11099.OneDimDiscretization
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Discretizing Diagonal Product Gaussian Distributions

Product discretization total variation error bound (`discretized_product_tv_error_bound`) and
full diagonal-to-discrete reduction (`diagGaussianReductionProg`) from Section 4 (`sec:alg`) of
`arXiv:2503.11099v1` (*Approximating the
Total Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming Feng, and Piyush
Srivastava).

## Main declarations

* `discretized_product_tv_error_bound`: `\label{lem:error}` relative error bound
  `|d_TV(∏ P̃_i, ∏ Q̃_i) - d_TV(N(μ, diag d), N(0, 1))| ≤ (ε / 3) * d_TV(N(μ, diag d), N(0, 1))`.
* `diagGaussianReductionProg`, `diagGaussianReductionProg_spec`,
  `diagGaussianReductionProg_spec_real`: complete deterministic `RealRAMProg` reduction from
  `(μ, d, ε)` (`1 ≤ n`, `ε > 0`, `∀ i, 0 < d i`, `0 < D`) to
  finite discrete product distributions `(P̃_i, Q̃_i)` over `Fin M`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 4 (`sec:alg`, lines 833–1001):
  * `\label{lem:error}` (lines 950–991): `discretized_product_tv_error_bound`.
  * `\label{lem:reduction}` (lines 833–849, 996–1001): `diagGaussianReductionProg`,
    `diagGaussianReductionProg_spec`, `diagGaussianReductionProg_spec_real`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real Matrix
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. Product Discretization Error (`lem:error`) and Diagonal Reduction (`lem:reduction`) -/

section DiagonalReduction

/-- Product discretization error bound (`\label{lem:error}`, `ms.tex:950–991`). -/
theorem discretized_product_tv_error_bound {n : ℕ} (μ : Fin n → ℝ) {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {M : ℕ} (Ptilde Qtilde : Fin n → Fin M → ℝ)
    (hPtilde : ∀ i, IsProbDist (Ptilde i)) (hQtilde : ∀ i, IsProbDist (Qtilde i)) :
    let Δ := diagMaxScale μ d
    ∀ (hΔ₀ : 0 < Δ),
      have hn : 1 ≤ n := by
        by_contra h0
        have hz : n = 0 := by omega
        subst hz
        simp [Δ] at hΔ₀
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      let γ := ε * Δ / (50 * n)
      let δ := ε / (50 * n)
      have hγ₀ : 0 < γ := by positivity
      have hγ₁ : γ < 1 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        have hΔ₁ : Δ ≤ 1 / 200 := diagMaxScale_le_one_div_200 μ d
        have : ε * Δ ≤ 1 := by nlinarith
        rw [div_lt_one (by positivity)]
        nlinarith
      have hδ₀ : 0 < δ := by positivity
      ∀ (eM : M = 2 * gdNumSteps γ δ + 1),
        (∀ i, probTVDist ((hPtilde i).toPMF.toMeasure)
          ((isProbDist_exactCoordP (μ i) ⟨d i, (hd i).le⟩ hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
            (Fin.cast eM.symm)) ≤ ε * Δ / (50 * n)) →
        (∀ i, probTVDist ((hQtilde i).toPMF.toMeasure)
          ((isProbDist_exactCoordQ (μ i) ⟨d i, (hd i).le⟩ hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
            (Fin.cast eM.symm)) ≤ ε * Δ / (50 * n)) →
      |probTVDist (Measure.pi fun i ↦ (hPtilde i).toPMF.toMeasure)
          (Measure.pi fun i ↦ (hQtilde i).toPMF.toMeasure) -
        probTVDist (multivariateGaussian (WithLp.toLp 2 μ) (Matrix.diagonal d))
          (multivariateGaussian 0 1)| ≤
        (ε / 3) * probTVDist (multivariateGaussian (WithLp.toLp 2 μ) (Matrix.diagonal d))
          (multivariateGaussian 0 1) := by
  intro Δ hΔ₀ hn hn_pos γ δ hγ₀ hγ₁ hδ₀ eM hP hQ
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let v : Fin n → ℝ≥0 := fun i ↦ ⟨d i, (hd i).le⟩
  have hv : ∀ i, v i ≠ 0 := fun i h ↦ (hd i).ne' (congrArg Subtype.val h)
  let P_ex : Fin n → Measure (Fin (2 * gdNumSteps γ δ + 1)) :=
    fun i ↦ (isProbDist_exactCoordP (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF.toMeasure
  let Q_ex : Fin n → Measure (Fin (2 * gdNumSteps γ δ + 1)) :=
    fun i ↦ (isProbDist_exactCoordQ (μ i) (v i) hγ₀ hγ₁ hδ₀).toPMF.toMeasure
  let P_m : Fin n → Measure (Fin M) := fun i ↦ (P_ex i).map (Fin.cast eM.symm)
  let Q_m : Fin n → Measure (Fin M) := fun i ↦ (Q_ex i).map (Fin.cast eM.symm)
  let P_t : Fin n → Measure (Fin M) := fun i ↦ (hPtilde i).toPMF.toMeasure
  let Q_t : Fin n → Measure (Fin M) := fun i ↦ (hQtilde i).toPMF.toMeasure
  have : ∀ i, IsProbabilityMeasure (P_m i) := fun i ↦
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have : ∀ i, IsProbabilityMeasure (Q_m i) := fun i ↦
    ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hDP : probTVDist (Measure.pi P_t) (Measure.pi P_m) ≤ ε * Δ / 50 := by
    refine (probTVDist_pi_le_sum P_t P_m).trans ?_
    calc ∑ i : Fin n, probTVDist (P_t i) (P_m i)
        ≤ ∑ _ : Fin n, (ε * Δ / (50 * n)) := Finset.sum_le_sum fun i _ ↦ hP i
      _ = (n : ℝ) * (ε * Δ / (50 * n)) := by simp [nsmul_eq_mul]
      _ = ε * Δ / 50 := by field_simp [hn_ne]
  have hDQ : probTVDist (Measure.pi Q_t) (Measure.pi Q_m) ≤ ε * Δ / 50 := by
    refine (probTVDist_pi_le_sum Q_t Q_m).trans ?_
    calc ∑ i : Fin n, probTVDist (Q_t i) (Q_m i)
        ≤ ∑ _ : Fin n, (ε * Δ / (50 * n)) := Finset.sum_le_sum fun i _ ↦ hQ i
      _ = (n : ℝ) * (ε * Δ / (50 * n)) := by simp [nsmul_eq_mul]
      _ = ε * Δ / 50 := by field_simp [hn_ne]
  have h_bd1 : |probTVDist (Measure.pi P_t) (Measure.pi Q_t) -
      probTVDist (Measure.pi P_m) (Measure.pi Q_m)| ≤ ε * Δ / 25 := by
    rw [abs_sub_le_iff]
    constructor
    · linarith [probTVDist_triangle (Measure.pi P_t) (Measure.pi P_m) (Measure.pi Q_t),
        probTVDist_triangle (Measure.pi P_m) (Measure.pi Q_m) (Measure.pi Q_t),
        probTVDist_comm (Measure.pi Q_m) (Measure.pi Q_t),
        probTVDist_comm (Measure.pi P_m) (Measure.pi Q_m)]
    · linarith [probTVDist_triangle (Measure.pi P_m) (Measure.pi P_t) (Measure.pi Q_m),
        probTVDist_triangle (Measure.pi P_t) (Measure.pi Q_t) (Measure.pi Q_m),
        probTVDist_comm (Measure.pi P_m) (Measure.pi P_t),
        probTVDist_comm (Measure.pi Q_t) (Measure.pi Q_m)]
  let eFin : Fin (2 * gdNumSteps γ δ + 1) ≃ᵐ Fin M :=
    { toEquiv := finCongr eM.symm
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  let ePi : (Fin n → Fin (2 * gdNumSteps γ δ + 1)) ≃ᵐ (Fin n → Fin M) :=
    MeasurableEquiv.piCongrRight fun _ ↦ eFin
  have h_mapP : (Measure.pi P_ex).map ePi = Measure.pi P_m := by
    have hpi_eq : (ePi : (Fin n → Fin (2 * gdNumSteps γ δ + 1)) → (Fin n → Fin M)) =
        fun x i ↦ Fin.cast eM.symm (x i) := rfl
    rw [hpi_eq]
    exact Measure.pi_map_pi fun _ ↦ (measurable_of_countable _).aemeasurable
  have h_mapQ : (Measure.pi Q_ex).map ePi = Measure.pi Q_m := by
    have hpi_eq : (ePi : (Fin n → Fin (2 * gdNumSteps γ δ + 1)) → (Fin n → Fin M)) =
        fun x i ↦ Fin.cast eM.symm (x i) := rfl
    rw [hpi_eq]
    exact Measure.pi_map_pi fun _ ↦ (measurable_of_countable _).aemeasurable
  have h_cast_eq : probTVDist (Measure.pi P_m) (Measure.pi Q_m) =
      probTVDist (Measure.pi P_ex) (Measure.pi Q_ex) := by
    rw [← h_mapP, ← h_mapQ]
    exact probTVDist_map_measurableEquiv (Measure.pi P_ex) (Measure.pi Q_ex) ePi
  let Q₀ : Measure ℝ := gaussianReal 0 1
  let R : Fin n → ℝ → ℝ := fun i ↦ ratio (gaussianReal (μ i) (v i)) Q₀
  let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ) (Matrix.diagonal d))
    (multivariateGaussian 0 1)
  have hD_eq : D = tvFunctional (Measure.pi fun _ : Fin n ↦ Q₀) (nFoldIndepProd R) := by
    dsimp only [D]
    rw [probTVDist_multivariateGaussian_diagonal_eq_pi (WithLp.toLp 2 μ) (fun i ↦ (hd i).le),
      probTVDist_pi_eq_tvFunctional_nFoldIndepProd]
    exact congrArg (tvFunctional _) (congrArg nFoldIndepProd (funext fun i ↦ by
      rw [show (WithLp.toLp 2 μ).ofLp i = μ i from rfl, Real.toNNReal_of_nonneg (hd i).le]; rfl))
  have hi_tv : ∀ i : Fin n, tvFunctional Q₀ (R i) ≤ D := fun i ↦ by
    rw [show tvFunctional Q₀ (R i) = probTVDist (gaussianReal (μ i) (v i)) Q₀ from
      (probTVDist_eq_tvFunctional_ratio _ _).symm]
    dsimp only [D]
    rw [probTVDist_multivariateGaussian_diagonal_eq_pi (WithLp.toLp 2 μ) (fun i ↦ (hd i).le)]
    have hP_eval : (Measure.pi fun j : Fin n ↦
        gaussianReal (μ j) (Real.toNNReal (d j))).map (Function.eval i) =
        gaussianReal (μ i) (v i) := by
      have h := (MeasureTheory.measurePreserving_eval
        (μ := fun j : Fin n ↦ gaussianReal (μ j) (Real.toNNReal (d j))) i).map_eq
      rwa [show Real.toNNReal (d i) = v i from Real.toNNReal_of_nonneg (hd i).le] at h
    have hQ_eval : (Measure.pi fun _ : Fin n ↦ Q₀).map (Function.eval i) = Q₀ :=
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n ↦ Q₀) i).map_eq
    rw [← hP_eval, ← hQ_eval]
    exact probTVDist_map_le _ _ (measurable_pi_apply i)
  have hsup_le : (⨆ i : Fin n, tvFunctional Q₀ (R i)) ≤ D := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact ciSup_le hi_tv
  have h_claim1 : |probTVDist (Measure.pi P_ex) (Measure.pi Q_ex) - D| ≤
      (ε / 50) * D + (ε / 50) * Δ := by
    dsimp only [R] at hD_eq hsup_le
    rw [tvFunctional_exactCoord_eq_gdDiscretize μ hv hγ₀ hγ₁ hδ₀, abs_sub_comm]
    have hext := abs_tvFunctional_nFoldIndepProd_gdDiscretize_le hγ₀ hγ₁ hδ₀
      (fun i ↦ isValidRatio_ratio (gaussianReal (μ i) (v i)) Q₀)
    rw [← hD_eq] at hext
    have h1 : (n : ℝ) * δ *
        (⨆ i : Fin n, tvFunctional Q₀ (ratio (gaussianReal (μ i) (v i)) Q₀)) ≤
        (ε / 50) * D := by
      rw [show (n : ℝ) * δ = ε / 50 from by dsimp [δ]; field_simp [hn_ne]]
      exact mul_le_mul_of_nonneg_left hsup_le (by positivity)
    have h2 : (n : ℝ) * γ = (ε / 50) * Δ := by dsimp [γ]; field_simp [hn_ne]
    exact hext.trans (by linarith)
  have hΔ_le_D : Δ ≤ D := (probTVDist_multivariateGaussian_diagonal_bounds (WithLp.toLp 2 μ) hd).1
  rw [h_cast_eq] at h_bd1
  have h_tot : |probTVDist (Measure.pi P_t) (Measure.pi Q_t) - D| ≤
      ε * Δ / 25 + ((ε / 50) * D + (ε / 50) * Δ) :=
    (abs_sub_le (probTVDist (Measure.pi P_t) (Measure.pi Q_t))
      (probTVDist (Measure.pi P_ex) (Measure.pi Q_ex)) D).trans (add_le_add h_bd1 h_claim1)
  exact h_tot.trans (by nlinarith [mul_le_mul_of_nonneg_left hΔ_le_D hε₀.le])

private def diagCoordScaleProg (μ_i d_i : ℝ) : RealRAMProg ℝ :=
  .op2 .sub d_i 1 fun d1 ↦ .op1 .abs d1 fun ad ↦ .op1 .abs μ_i fun am ↦
    .op2 .mul 40 am fun am40 ↦ .op2 .max ad am40 fun mx ↦
      .op2 .min 1 mx fun mn ↦ .op2 .mul (1 / 200) mn .pure

private lemma diagCoordScaleProg_spec (μ_i d_i : ℝ) :
    IsDetCost 7 (diagCoordScaleProg μ_i d_i) ∧
      (diagCoordScaleProg μ_i d_i).runDet = diagCoordScale μ_i d_i := by
  refine ⟨isDetCost_op2 .sub _ _ <| isDetCost_op1 .abs _ <| isDetCost_op1 .abs _ <|
    isDetCost_op2 .mul _ _ <| isDetCost_op2 .max _ _ <| isDetCost_op2 .min _ _ <|
    isDetCost_op2 .mul _ _ (isDetCost_pure _), ?_⟩
  dsimp only [diagCoordScaleProg]
  rw [rd_op2, evB_sub, rd_op1, evU_abs, rd_op1, evU_abs, rd_op2, evB_mul,
    rd_op2, evB_max, rd_op2, evB_min, rd_op2, evB_mul, RealRAMProg.runDet_pure,
    diagCoordScale_def]

private def finMaxProg : (n : ℕ) → (Fin n → RealRAMProg ℝ) → RealRAMProg ℝ
  | 0, _ => .pure 0
  | 1, f => f 0
  | n + 2, f => (f 0).bind fun x₀ ↦
      (finMaxProg (n + 1) (fun i ↦ f i.succ)).bind fun m ↦ .op2 .max x₀ m .pure

private lemma finMaxProg_spec : ∀ (n : ℕ) (f : Fin n → RealRAMProg ℝ) (C : ℕ)
    (_hf : ∀ i, IsDetCost C (f i)),
    IsDetCost (n * (C + 1)) (finMaxProg n f) ∧
      (finMaxProg n f).runDet =
        if h : (Finset.univ : Finset (Fin n)).Nonempty then
          Finset.univ.sup' h (fun i ↦ (f i).runDet)
        else 0
  | 0, _, _, _ => ⟨(isDetCost_pure _).mono (Nat.zero_le _), by
      simp [finMaxProg]⟩
  | 1, f, C, hf => ⟨(hf 0).mono (by omega), by
      have hne : (Finset.univ : Finset (Fin 1)).Nonempty := Finset.univ_nonempty
      dsimp only [finMaxProg]
      simp only [hne, ↓reduceDIte]
      exact le_antisymm
        (Finset.le_sup' (fun i : Fin 1 ↦ (f i).runDet) (Finset.mem_univ 0))
        (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; exact le_rfl)⟩
  | n + 2, f, C, hf => by
      obtain ⟨hc, hr⟩ := finMaxProg_spec (n + 1) (fun i ↦ f i.succ) C fun i ↦ hf i.succ
      have h0 := hf 0
      refine ⟨(h0.bind (hc.bind (isDetCost_op2 .max _ _ (isDetCost_pure _)))).mono
        (by nlinarith), ?_⟩
      have hne1 : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
      have hne2 : (Finset.univ : Finset (Fin (n + 2))).Nonempty := Finset.univ_nonempty
      dsimp only [finMaxProg]
      rw [RealRAMProg.runDet_bind h0.isDeterministic, RealRAMProg.runDet_bind hc.isDeterministic,
        rd_op2, evB_max, RealRAMProg.runDet_pure, hr]
      simp only [hne1, hne2, ↓reduceDIte]
      symm
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
      · refine Fin.cases (le_max_left _ _) (fun j ↦ ?_) i
        exact (Finset.le_sup' (fun k : Fin (n + 1) ↦ (f k.succ).runDet)
          (Finset.mem_univ j)).trans (le_max_right _ _)
      · exact Finset.le_sup' (fun i : Fin (n + 2) ↦ (f i).runDet) (Finset.mem_univ 0)
      · exact Finset.sup'_le _ _ fun j _ ↦
          Finset.le_sup' (fun i : Fin (n + 2) ↦ (f i).runDet) (Finset.mem_univ j.succ)

private def diagMaxScaleProg (n : ℕ) (μ d : Fin n → ℝ) : RealRAMProg ℝ :=
  finMaxProg n fun i ↦ diagCoordScaleProg (μ i) (d i)

private lemma diagMaxScaleProg_spec (n : ℕ) (μ d : Fin n → ℝ) :
    IsDetCost (8 * n) (diagMaxScaleProg n μ d) ∧
      (diagMaxScaleProg n μ d).runDet = diagMaxScale μ d := by
  obtain ⟨hc, hr⟩ := finMaxProg_spec n (fun i ↦ diagCoordScaleProg (μ i) (d i)) 7
    fun i ↦ (diagCoordScaleProg_spec (μ i) (d i)).1
  refine ⟨hc.mono (by omega), ?_⟩
  rw [diagMaxScaleProg, hr, diagMaxScale_def]
  split_ifs with hne
  · exact congrArg (Finset.univ.sup' hne) (funext fun i ↦ (diagCoordScaleProg_spec (μ i) (d i)).2)
  · rfl

/-- Deterministic `RealRAMProg` reduction transforming diagonal
positive-definite Gaussians `(N(μ, diag d), N(0, 1))` into `2 * n` discrete probability
distributions `(P̃_i, Q̃_i)` over `Fin M` satisfying
`|d_TV(∏ P̃_i, ∏ Q̃_i) - d_TV(N(μ, diag d), N(0, 1))| ≤ (ε / 3) * D`
in `O((n^2 / ε) * log^3(n / (ε * D)))` arithmetic operations. -/
def diagGaussianReductionProg {n : ℕ} (μ d : Fin n → ℝ) (ε : ℝ) :
    RealRAMProg (Σ M : ℕ, (Fin n → Fin M → ℝ) × (Fin n → Fin M → ℝ)) :=
  (diagMaxScaleProg n μ d).bind fun Δ ↦ .op2 .le Δ 0 fun cΔ ↦
    if cΔ = 1 then
      .pure ⟨1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩
    else
      (finTabProg n fun i ↦ oneDimDiscretizeProg n (μ i) (d i) ε Δ).map fun coords ↦
        if h0 : 0 < n then
          let M := (coords ⟨0, h0⟩).1
          ⟨M,
            fun i k ↦ if h : M = (coords i).1 then (coords i).2.1 (Fin.cast h k) else 0,
            fun i k ↦ if h : M = (coords i).1 then (coords i).2.2 (Fin.cast h k) else 0⟩
        else ⟨1, fun _ _ ↦ 1, fun _ _ ↦ 1⟩

private lemma log_20000_le_10 : Real.log 20000 ≤ 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 :=
    le_of_lt (lt_of_le_of_lt (by norm_num) Real.exp_one_gt_d9)
  have hpow : (20000 : ℝ) ≤ (27 / 10 : ℝ) ^ 10 := by norm_num
  have hexp10 : (Real.exp 1) ^ 10 = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
  exact hpow.trans ((pow_le_pow_left₀ (by norm_num) he 10).trans_eq hexp10)

private lemma oneDim_log_scale_bound {n : ℕ} (hn : 1 ≤ n) {ε' Δ D : ℝ}
    (hε'₀ : 0 < ε') (hε'₁ : ε' ≤ 1 / 2) (hΔ₀ : 0 < Δ) (hΔ_le_D : Δ ≤ D)
    (hD_le : D ≤ 10000 * (n : ℝ) * Δ) (hD_le1 : D ≤ 1) :
    Nat.ceil (Real.log (2 * (n : ℝ) / (ε' * Δ))) + 1 ≤
      2 * Nat.ceil (Real.log ((n : ℝ) / (ε' * D))) + 11 := by
  have hD₀ : 0 < D := lt_of_lt_of_le hΔ₀ hΔ_le_D
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hεD_le : ε' * D ≤ 1 / 2 := by nlinarith
  have hratio : 2 * (n : ℝ) / (ε' * Δ) ≤ 20000 * ((n : ℝ) / (ε' * D)) ^ 2 := by
    have h1 : 2 * (n : ℝ) / (ε' * Δ) = 2 * (D / Δ) * ((n : ℝ) / (ε' * D)) := by
      field_simp [(by positivity : (n : ℝ) ≠ 0), hε'₀.ne', hΔ₀.ne', hD₀.ne']
    have h2 : D / Δ ≤ 10000 * (n : ℝ) := by rw [div_le_iff₀ hΔ₀]; exact hD_le
    have hn_le_R : (n : ℝ) ≤ (n : ℝ) / (ε' * D) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc 2 * (n : ℝ) / (ε' * Δ) = 2 * (D / Δ) * ((n : ℝ) / (ε' * D)) := h1
      _ ≤ 2 * (10000 * (n : ℝ)) * ((n : ℝ) / (ε' * D)) := by gcongr
      _ ≤ 2 * (10000 * ((n : ℝ) / (ε' * D))) * ((n : ℝ) / (ε' * D)) := by gcongr
      _ = 20000 * ((n : ℝ) / (ε' * D)) ^ 2 := by ring
  have hlog : Real.log (2 * (n : ℝ) / (ε' * Δ)) ≤ 2 * Real.log ((n : ℝ) / (ε' * D)) + 10 := by
    have hle := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hle
    push_cast at hle
    linarith [log_20000_le_10]
  have hceil : Nat.ceil (Real.log (2 * (n : ℝ) / (ε' * Δ))) ≤
      2 * Nat.ceil (Real.log ((n : ℝ) / (ε' * D))) + 10 := by
    refine Nat.ceil_le.mpr ?_
    have hLc := Nat.le_ceil (Real.log ((n : ℝ) / (ε' * D)))
    push_cast
    linarith
  omega

private lemma isProbDist_finCast {M N : ℕ} (h : N = M) {p : Fin M → ℝ} (hp : IsProbDist p) :
    IsProbDist (fun k : Fin N ↦ p (Fin.cast h k)) := by
  subst h
  simpa using hp

private lemma probTVDist_fin_cast_eq {A B C : ℕ} (hAC : C = A) (hBC : C = B)
    {p : Fin A → ℝ} {q : Fin B → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hpC : IsProbDist (fun k : Fin C ↦ p (Fin.cast hAC k)))
    (hAB : A = B) :
    probTVDist (hpC.toPMF.toMeasure) ((hq.toPMF.toMeasure).map (Fin.cast hBC.symm)) =
      probTVDist (hp.toPMF.toMeasure) ((hq.toPMF.toMeasure).map (Fin.cast hAB.symm)) := by
  subst hAC
  subst hAB
  have hpmf : hpC.toPMF = hp.toPMF := PMF.ext fun _ ↦ rfl
  have heq_map :
      ((hq.toPMF.toMeasure).map (Fin.cast hBC.symm)) =
        ((hq.toPMF.toMeasure).map (Fin.cast rfl)) := rfl
  rw [hpmf, heq_map]

private lemma probTVDist_sigma_proj_eq
    (proj : ∀ S : Σ M : ℕ, (Fin M → ℝ) × (Fin M → ℝ), Fin S.1 → ℝ)
    {S₁ S₂ : Σ M : ℕ, (Fin M → ℝ) × (Fin M → ℝ)} (hS : S₁ = S₂)
    {M C : ℕ} (hM : M = S₁.1) (eC : M = C) (eS : S₂.1 = C)
    {Q : Fin C → ℝ} (hQ : IsProbDist Q)
    (hp₁ : IsProbDist (fun k : Fin M ↦ proj S₁ (Fin.cast hM k)))
    (hp₂ : IsProbDist (proj S₂)) :
    probTVDist (hp₁.toPMF.toMeasure) ((hQ.toPMF.toMeasure).map (Fin.cast eC.symm)) =
      probTVDist (hp₂.toPMF.toMeasure) ((hQ.toPMF.toMeasure).map (Fin.cast eS.symm)) := by
  subst hS
  subst hM
  have hpmf : hp₁.toPMF = hp₂.toPMF := PMF.ext fun _ ↦ rfl
  have heq : (hQ.toPMF.toMeasure).map (Fin.cast eC.symm) =
      (hQ.toPMF.toMeasure).map (Fin.cast eS.symm) := rfl
  rw [hpmf, heq]

private lemma sigma_proj_cast {n : ℕ}
    (S : Σ M : ℕ, (Fin n → Fin M → ℝ) × (Fin n → Fin M → ℝ))
    {M₀ : ℕ} {fP fQ : Fin n → Fin M₀ → ℝ} (hS : S = ⟨M₀, fP, fQ⟩)
    (eM : S.1 = M₀) (i : Fin n) (k : Fin S.1) :
    S.2.1 i k = fP i (Fin.cast eM k) ∧ S.2.2 i k = fQ i (Fin.cast eM k) := by
  subst hS; exact ⟨rfl, rfl⟩

/-- Complete Real-RAM specification of `diagGaussianReductionProg`. -/
theorem diagGaussianReductionProg_spec {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε₀ : 0 < ε) :
    let ε' := min ε (1 / 2)
    let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ) (Matrix.diagonal d))
      (multivariateGaussian 0 1)
    0 < D →
    let p := diagGaussianReductionProg μ d ε
    let L_D := Nat.ceil (Real.log ((n : ℝ) / (ε' * D))) + 1
    p.IsDeterministic ∧
    p.diagSizes = [] ∧
    p.arithCost ≤ 26630000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 ∧
    1 ≤ p.runDet.1 ∧
    p.runDet.1 ≤ 13310 * Nat.ceil ((n : ℝ) / ε') * L_D ∧
    ∃ (hp : ∀ i : Fin n, IsProbDist (p.runDet.2.1 i))
      (hq : ∀ i : Fin n, IsProbDist (p.runDet.2.2 i)),
      |probTVDist (Measure.pi fun i ↦ (hp i).toPMF.toMeasure)
          (Measure.pi fun i ↦ (hq i).toPMF.toMeasure) - D| ≤ (ε / 3) * D := by
  intro ε' D hD₀ p L_D
  obtain ⟨hc_Δ, hr_Δ⟩ := diagMaxScaleProg_spec n μ d
  set Δ := diagMaxScale μ d
  have hε'₀ : 0 < ε' := lt_min hε₀ (by norm_num)
  have hε'₁ : ε' ≤ 1 / 2 := min_le_right _ _
  have h_sand := probTVDist_multivariateGaussian_diagonal_bounds (WithLp.toLp 2 μ) hd
  have hΔ_le_D : Δ ≤ D := by simpa [Δ, D] using h_sand.1
  have hD_le_Δ : D ≤ 10000 * (n : ℝ) * Δ := by simpa [Δ, D] using h_sand.2
  have hn_ceil : 1 ≤ Nat.ceil ((n : ℝ) / ε') := Nat.ceil_pos.mpr (by positivity)
  have hLD_pos : 1 ≤ L_D := Nat.succ_le_succ (Nat.zero_le _)
  have hLD3 : 1 ≤ L_D ^ 3 := Nat.one_le_pow 3 L_D hLD_pos
  have hΔ_nonpos : ¬ Δ ≤ 0 := fun hΔ_le ↦
    not_le_of_gt hD₀ (hD_le_Δ.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ_le))
  have hΔ₀ : 0 < Δ := lt_of_not_ge hΔ_nonpos
  have hΔ₁ : Δ ≤ 1 / 200 := diagMaxScale_le_one_div_200 μ d
  have hD_le1 : D ≤ 1 := probTVDist_le_one _ _
  have hL_bd := oneDim_log_scale_bound hn hε'₀ hε'₁ hΔ₀ hΔ_le_D hD_le_Δ hD_le1
  set L_Δ := Nat.ceil (Real.log (2 * (n : ℝ) / (ε' * Δ))) + 1
  have hL_le : L_Δ ≤ 11 * L_D := by omega
  have hL_cube : L_Δ ^ 3 ≤ 1331 * L_D ^ 3 := by
    have h1 : L_Δ ^ 3 ≤ (11 * L_D) ^ 3 := Nat.pow_le_pow_left hL_le 3
    exact h1.trans_eq (by ring)
  set γ := ε' * Δ / (50 * n)
  set δ := ε' / (50 * n)
  set M_ex := 2 * gdNumSteps γ δ + 1
  have hcoord := fun i : Fin n ↦ oneDimDiscretizeProg_spec hn (μ i) (hd i) hε₀ hΔ₀ hΔ₁
  have hγ₀ : 0 < γ := (hcoord ⟨0, hn⟩).1
  have hγ₁ : γ < 1 := (hcoord ⟨0, hn⟩).2.1
  have hδ₀ : 0 < δ := (hcoord ⟨0, hn⟩).2.2.1
  set C_one := 20000000000 * Nat.ceil ((n : ℝ) / ε') * L_Δ ^ 3
  have htab := finTabProg_spec n (fun i ↦ oneDimDiscretizeProg n (μ i) (d i) ε Δ) C_one
    fun i ↦ isDetCost_mk (hcoord i).2.2.2.1 (hcoord i).2.2.2.2.1
      (hcoord i).2.2.2.2.2.2.2.2.1
  have hcost_tot : 8 * n + 1 + n * C_one ≤
      26630000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by
    have hNC : n * C_one ≤ 26620000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by
      calc n * C_one = 20000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_Δ ^ 3 := by
            dsimp [C_one]; ring
        _ ≤ 20000000000 * n * Nat.ceil ((n : ℝ) / ε') * (1331 * L_D ^ 3) := by
            exact Nat.mul_le_mul_left _ hL_cube
        _ = 26620000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by ring
    have h9n : 8 * n + 1 ≤ 9 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by
      calc 8 * n + 1 ≤ 9 * n := by omega
        _ = 9 * n * 1 * 1 := by ring
        _ ≤ 9 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by gcongr
    calc 8 * n + 1 + n * C_one
        ≤ 9 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 +
            26620000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by omega
      _ = 26620000000009 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by ring
      _ ≤ 26630000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3 := by gcongr; norm_num
  have hc_all : IsDetCost (26630000000000 * n * Nat.ceil ((n : ℝ) / ε') * L_D ^ 3) p := by
    dsimp only [p, diagGaussianReductionProg]
    refine (hc_Δ.bind (isDetCost_op2 .le _ 0 (isDetCost_ite (C := n * C_one) _
      (fun hbad ↦ False.elim (by simp [evB_le, hr_Δ, hΔ_nonpos] at hbad))
      fun _ ↦ by
        rw [hr_Δ]
        exact htab.1.map _))).mono (by omega)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
  let coords := (finTabProg (n' + 1) fun i ↦
    oneDimDiscretizeProg (n' + 1) (μ i) (d i) ε Δ).runDet
  have hcoords_i : ∀ i : Fin (n' + 1), coords i =
      (oneDimDiscretizeProg (n' + 1) (μ i) (d i) ε Δ).runDet :=
    fun i ↦ congrFun htab.2 i
  have h0_pos : 0 < n' + 1 := Nat.succ_pos n'
  have hrun_p : p.runDet =
      let M := (coords 0).1
      ⟨M,
        fun i k ↦ if h : M = (coords i).1 then (coords i).2.1 (Fin.cast h k) else 0,
        fun i k ↦ if h : M = (coords i).1 then (coords i).2.2 (Fin.cast h k) else 0⟩ := by
    dsimp only [p, diagGaussianReductionProg]
    rw [RealRAMProg.runDet_bind hc_Δ.isDeterministic, hr_Δ, rd_op2, evB_le]
    simp only [hΔ_nonpos, ↓reduceIte, zero_ne_one, runDet_map htab.1.isDeterministic,
      h0_pos, ↓reduceDIte]
    rfl
  have he_i : ∀ i : Fin (n' + 1), (coords i).1 = M_ex := fun i ↦ by
    rw [hcoords_i i]
    exact (hcoord i).2.2.2.2.2.1
  have heM : (coords 0).1 = M_ex := he_i 0
  have hM_ge : 1 ≤ p.runDet.1 := by rw [hrun_p, heM]; dsimp [M_ex]; omega
  have hM_le : p.runDet.1 ≤ 13310 * Nat.ceil (((n' + 1 : ℕ) : ℝ) / ε') * L_D := by
    have hM_c2 := (hcoord 0).2.2.2.2.2.2.2.1
    rw [← hcoords_i 0] at hM_c2
    have hM_eq : p.runDet.1 = (coords 0).1 := by rw [hrun_p]
    rw [hM_eq]
    calc (coords 0).1 ≤ 1210 * Nat.ceil (((n' + 1 : ℕ) : ℝ) / ε') * L_Δ := hM_c2
      _ ≤ 1210 * Nat.ceil (((n' + 1 : ℕ) : ℝ) / ε') * (11 * L_D) := Nat.mul_le_mul_left _ hL_le
      _ = 13310 * Nat.ceil (((n' + 1 : ℕ) : ℝ) / ε') * L_D := by ring
  have hM_eq_i : ∀ i : Fin (n' + 1), p.runDet.1 = (coords i).1 := fun i ↦ by
    rw [hrun_p, heM, he_i i]
  have hP_eq : ∀ i : Fin (n' + 1), p.runDet.2.1 i =
      fun k : Fin p.runDet.1 ↦ (coords i).2.1 (Fin.cast (hM_eq_i i) k) := fun i ↦
    funext fun k ↦ by
      have h1 := (sigma_proj_cast p.runDet hrun_p (congrArg Sigma.fst hrun_p) i k).1
      split_ifs at h1 with h
      · exact h1
      · exact False.elim (h (heM.trans (he_i i).symm))
  have hQ_eq : ∀ i : Fin (n' + 1), p.runDet.2.2 i =
      fun k : Fin p.runDet.1 ↦ (coords i).2.2 (Fin.cast (hM_eq_i i) k) := fun i ↦
    funext fun k ↦ by
      have h1 := (sigma_proj_cast p.runDet hrun_p (congrArg Sigma.fst hrun_p) i k).2
      split_ifs at h1 with h
      · exact h1
      · exact False.elim (h (heM.trans (he_i i).symm))
  have hp_raw : ∀ i : Fin (n' + 1), IsProbDist (coords i).2.1 := fun i ↦ by
    rw [hcoords_i i]; exact (hcoord i).2.2.2.2.2.2.2.2.2.1
  have hq_raw : ∀ i : Fin (n' + 1), IsProbDist (coords i).2.2 := fun i ↦ by
    rw [hcoords_i i]; exact (hcoord i).2.2.2.2.2.2.2.2.2.2.1
  have hp_dist : ∀ i : Fin (n' + 1), IsProbDist (p.runDet.2.1 i) := fun i ↦ by
    rw [hP_eq i]; exact isProbDist_finCast (hM_eq_i i) (hp_raw i)
  have hq_dist : ∀ i : Fin (n' + 1), IsProbDist (p.runDet.2.2 i) := fun i ↦ by
    rw [hQ_eq i]; exact isProbDist_finCast (hM_eq_i i) (hq_raw i)
  have eM_fin : p.runDet.1 = M_ex := by rw [hrun_p, heM]
  have hP_err : ∀ i : Fin (n' + 1), probTVDist ((hp_dist i).toPMF.toMeasure)
      ((isProbDist_exactCoordP (μ i) ⟨d i, (hd i).le⟩ hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
        (Fin.cast eM_fin.symm)) ≤ ε' * Δ / (50 * (n' + 1 : ℕ)) := fun i ↦ by
    have hp_cast : IsProbDist
        (fun k : Fin p.runDet.1 ↦ (coords i).2.1 (Fin.cast (hM_eq_i i) k)) :=
      isProbDist_finCast (hM_eq_i i) (hp_raw i)
    have hpmf : (hp_dist i).toPMF = hp_cast.toPMF := PMF.ext fun k ↦ by
      simp only [IsProbDist.toPMF_apply, hP_eq i]
    have hcoord_eq := probTVDist_sigma_proj_eq (fun S ↦ S.2.1) (hcoords_i i) (hM_eq_i i)
      eM_fin (hcoord i).2.2.2.2.2.1
      (isProbDist_exactCoordP (μ i) ⟨d i, (hd i).le⟩ hγ₀ hγ₁ hδ₀) hp_cast
      (hcoord i).2.2.2.2.2.2.2.2.2.1
    rw [hpmf, hcoord_eq]
    exact (hcoord i).2.2.2.2.2.2.2.2.2.2.2.1 (hcoord i).2.2.2.2.2.1
  have hQ_err : ∀ i : Fin (n' + 1), probTVDist ((hq_dist i).toPMF.toMeasure)
      ((isProbDist_exactCoordQ (μ i) ⟨d i, (hd i).le⟩ hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
        (Fin.cast eM_fin.symm)) ≤ ε' * Δ / (50 * (n' + 1 : ℕ)) := fun i ↦ by
    have hq_cast : IsProbDist
        (fun k : Fin p.runDet.1 ↦ (coords i).2.2 (Fin.cast (hM_eq_i i) k)) :=
      isProbDist_finCast (hM_eq_i i) (hq_raw i)
    have hpmf : (hq_dist i).toPMF = hq_cast.toPMF := PMF.ext fun k ↦ by
      simp only [IsProbDist.toPMF_apply, hQ_eq i]
    have hcoord_eq := probTVDist_sigma_proj_eq (fun S ↦ S.2.2) (hcoords_i i) (hM_eq_i i)
      eM_fin (hcoord i).2.2.2.2.2.1
      (isProbDist_exactCoordQ (μ i) ⟨d i, (hd i).le⟩ hγ₀ hγ₁ hδ₀) hq_cast
      (hcoord i).2.2.2.2.2.2.2.2.2.2.1
    rw [hpmf, hcoord_eq]
    exact (hcoord i).2.2.2.2.2.2.2.2.2.2.2.2 (hcoord i).2.2.2.2.2.1
  have htv_bd := discretized_product_tv_error_bound μ hd hε'₀ (hε'₁.trans_lt (by norm_num))
    p.runDet.2.1 p.runDet.2.2 hp_dist hq_dist hΔ₀ eM_fin hP_err hQ_err
  have hε'_le : (ε' / 3) * D ≤ (ε / 3) * D :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      (probTVDist_nonneg _ _)
  exact ⟨hc_all.isDeterministic, hc_all.diagSizes_eq, hc_all.arithCost_le,
    hM_ge, hM_le, hp_dist, hq_dist, htv_bd.trans hε'_le⟩

/-- Real-valued logarithmic bound corollary of `diagGaussianReductionProg_spec` when `0 < D` and
`0 < ε < 1`. -/
theorem diagGaussianReductionProg_spec_real {n : ℕ} (hn : 1 ≤ n) (μ : Fin n → ℝ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let D := probTVDist (multivariateGaussian (WithLp.toLp 2 μ) (Matrix.diagonal d))
      (multivariateGaussian 0 1)
    0 < D →
    let p := diagGaussianReductionProg μ d ε
    p.IsDeterministic ∧
    p.diagSizes = [] ∧
    (p.arithCost : ℝ) ≤ 10 ^ 16 * ((n : ℝ) ^ 2 / ε) *
      (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 ∧
    1 ≤ p.runDet.1 ∧
    (p.runDet.1 : ℝ) ≤ 200000 * ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D)) ∧
    ∃ (hp : ∀ i : Fin n, IsProbDist (p.runDet.2.1 i))
      (hq : ∀ i : Fin n, IsProbDist (p.runDet.2.2 i)),
      |probTVDist (Measure.pi fun i ↦ (hp i).toPMF.toMeasure)
          (Measure.pi fun i ↦ (hq i).toPMF.toMeasure) - D| ≤ (ε / 3) * D := by
  intro D hD₀ p
  obtain ⟨hdet, hdg, hac, hM1, hM_le, hp, hq, htv⟩ :=
    diagGaussianReductionProg_spec hn μ hd hε₀ hD₀
  let ε' := min ε (1 / 2)
  have hε'₀ : 0 < ε' := lt_min hε₀ (by norm_num)
  have hε'₁ : ε' ≤ 1 / 2 := min_le_right _ _
  have hε_half : ε / 2 ≤ ε' := le_min (by linarith) (by linarith)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hD_le1 : D ≤ 1 := probTVDist_le_one _ _
  have hQ_ge2 : 2 ≤ (n : ℝ) / ε' := by
    rw [le_div_iff₀ hε'₀]; nlinarith
  have hceil_eps : (Nat.ceil ((n : ℝ) / ε') : ℝ) ≤ 3 * ((n : ℝ) / ε) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / ε')).le
    have h2 : (n : ℝ) / ε' ≤ 2 * ((n : ℝ) / ε) := by
      rw [show 2 * ((n : ℝ) / ε) = (n : ℝ) / (ε / 2) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hε_half
    have h3 : (1 : ℝ) ≤ (n : ℝ) / ε := (one_le_div hε₀).mpr (by linarith)
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log (2 * (n : ℝ) / (ε * D)) := by
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have : (Real.exp (1 / 2)) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    have hR : 2 ≤ 2 * (n : ℝ) / (ε * D) := by
      rw [le_div_iff₀ (by positivity)]
      have : ε * D ≤ 1 := by nlinarith
      nlinarith
    exact ((Real.le_log_iff_exp_le (by norm_num)).mpr hexp).trans (Real.log_le_log (by norm_num) hR)
  have hLD_le : (Nat.ceil (Real.log ((n : ℝ) / (ε' * D))) + 1 : ℝ) ≤
      5 * Real.log (2 * (n : ℝ) / (ε * D)) := by
    have harg : (n : ℝ) / (ε' * D) ≤ 2 * (n : ℝ) / (ε * D) := by
      rw [show 2 * (n : ℝ) / (ε * D) = (n : ℝ) / ((ε / 2) * D) by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hε_half hD₀.le)
    have hlog_le : Real.log ((n : ℝ) / (ε' * D)) ≤ Real.log (2 * (n : ℝ) / (ε * D)) :=
      Real.log_le_log (by positivity) harg
    have hlog_pos : 0 ≤ Real.log ((n : ℝ) / (ε' * D)) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by nlinarith))
    have h1 := (Nat.ceil_lt_add_one hlog_pos).le
    linarith
  have hac_r : (p.arithCost : ℝ) ≤ 10 ^ 16 * ((n : ℝ) ^ 2 / ε) *
      (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 := by
    have hac' : (p.arithCost : ℝ) ≤ 26630000000000 * (n : ℝ) * ((Nat.ceil ((n : ℝ) / ε') : ℝ) *
        (Nat.ceil (Real.log ((n : ℝ) / (ε' * D))) + 1 : ℝ) ^ 3) := by
      rw [← mul_assoc]
      exact_mod_cast hac
    have hcube : (Nat.ceil (Real.log ((n : ℝ) / (ε' * D))) + 1 : ℝ) ^ 3 ≤
        125 * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 :=
      (pow_le_pow_left₀ (by positivity) hLD_le 3).trans_eq (by ring)
    have hprod := mul_le_mul hceil_eps hcube (by positivity) (by positivity)
    have hmain := hac'.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
    refine hmain.trans ?_
    have hpos_rhs : 0 ≤ ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 := by
      positivity
    calc 26630000000000 * (n : ℝ) * (3 * ((n : ℝ) / ε) *
          (125 * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3))
        = 9986250000000000 * (((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3) := by
          ring
      _ ≤ 10 ^ 16 * ((n : ℝ) ^ 2 / ε) * (Real.log (2 * (n : ℝ) / (ε * D))) ^ 3 := by
          nlinarith
  have hM_r : (p.runDet.1 : ℝ) ≤ 200000 * ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D)) := by
    have hM' : (p.runDet.1 : ℝ) ≤ 13310 * ((Nat.ceil ((n : ℝ) / ε') : ℝ) *
        (Nat.ceil (Real.log ((n : ℝ) / (ε' * D))) + 1 : ℝ)) := by
      rw [← mul_assoc]
      exact_mod_cast hM_le
    have hprod := mul_le_mul hceil_eps hLD_le (by positivity) (by positivity)
    refine (hM'.trans (mul_le_mul_of_nonneg_left hprod (by positivity))).trans ?_
    have hpos_rhs : 0 ≤ ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D)) := by positivity
    calc 13310 * (3 * ((n : ℝ) / ε) * (5 * Real.log (2 * (n : ℝ) / (ε * D))))
        = 199650 * (((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D))) := by ring
      _ ≤ 200000 * ((n : ℝ) / ε) * Real.log (2 * (n : ℝ) / (ε * D)) := by nlinarith
  exact ⟨hdet, hdg, hac_r, hM1, hM_r, hp, hq, htv⟩

end DiagonalReduction

end Papers.arxiv_2503_11099
