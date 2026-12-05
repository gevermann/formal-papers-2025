module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_08601.SAAConditions
public import TauCeti.Analysis.Normed.Module.CoveringNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Finite-Sample Covering Net and Uniform SAA Probability Bounds for FVI

Formalization of the finite-sample uniform SAA covering bound (`L2063–2068`) and covering-net
construction (`L1310–1313`) on `EuclideanSpace ℝ (Fin N)` for
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`), via
`TauCeti.exists_finset_isCover_of_subset_closedBall`, sub-Gaussian Hoeffding concentration, and
Cramér large-deviation bounds from `SAAConditions`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2512_08601

section ShapiroSAABound

private lemma measurable_of_finite_saa {S α : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace α] (f : S → α) : Measurable f :=
  fun A _ ↦ (Set.toFinite (f ⁻¹' A)).measurableSet

private lemma measurableSet_of_finite_pi_saa {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {n : ℕ} (A : Set (Fin n → S)) : MeasurableSet A := by
  have hsing : ∀ x : Fin n → S, MeasurableSet ({x} : Set (Fin n → S)) := fun x ↦ by
    rw [← Set.univ_pi_singleton]
    exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)
  rw [show A = ⋃ x ∈ (Set.toFinite A).toFinset, ({x} : Set (Fin n → S)) by ext x; simp]
  exact Finset.measurableSet_biUnion _ fun x _ ↦ hsing x

private lemma ereal_exp_neg_mul_top_saa {n : ℕ} (hn : 1 ≤ n) :
    EReal.exp (-(((n : ℝ) : EReal) * ((⊤ : ℝ≥0∞) : EReal))) = 0 := by
  rw [EReal.coe_ennreal_top, EReal.coe_mul_top_of_pos (Nat.cast_pos.mpr hn)]
  simp [EReal.exp_bot]

private lemma ereal_exp_neg_mul_eq_ofReal_saa {n : ℕ} (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    EReal.exp (-(((n : ℝ) : EReal) * (r : EReal))) =
      ENNReal.ofReal (Real.exp (-((n : ℝ) * r.toReal))) := by
  lift r to ℝ≥0 using hr with r0
  have heq : -(((n : ℝ) : EReal) * ((r0 : ℝ≥0∞) : EReal)) =
      (((-((n : ℝ) * (r0 : ℝ))) : ℝ) : EReal) := by norm_cast
  rw [heq, EReal.exp_coe, ENNReal.coe_toReal]

private lemma compl_prob_ge_one_sub_saa {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {A : Set α} (hA : MeasurableSet A) {c : ℝ≥0∞} (hbad : μ Aᶜ ≤ c) :
    1 - c ≤ μ A := by
  have hadd : μ A + μ Aᶜ = 1 := by rw [measure_add_measure_compl hA, measure_univ]
  exact tsub_le_iff_right.mpr (calc
    (1 : ℝ≥0∞) = μ A + μ Aᶜ := hadd.symm
    _ ≤ μ A + c := by gcongr)

/-- **Covering-net existence on `Θ ⊆ EuclideanSpace ℝ (Fin N)` (`L1310`, `L2067`)**:
via `TauCeti.exists_finset_isCover_of_subset_closedBall`, any `scheme.paramSet` admits a `δ'`-net
of size `≤ (1 + 2 D_Θ / δ') ^ N` (and `≤ (3 D_Θ / δ') ^ N` whenever `δ' ≤ D_Θ`). -/
theorem exists_covering_net_paramSet {S : Type*} {s_infty : S} {N K : ℕ}
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ Net : Finset (EuclideanSpace ℝ (Fin N)),
      (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet ∧
        Metric.IsCover (Real.toNNReal δ') scheme.paramSet Net ∧
        (Net.card : ℝ) ≤ (1 + 2 * Metric.diam scheme.paramSet / δ') ^ N ∧
        (δ' ≤ Metric.diam scheme.paramSet →
          (Net.card : ℝ) ≤ (3 * Metric.diam scheme.paramSet / δ') ^ N) := by
  obtain ⟨θ₀, hθ₀⟩ := scheme.paramSet_nonempty
  have hsub : scheme.paramSet ⊆
      Metric.closedBall θ₀ (Real.toNNReal (Metric.diam scheme.paramSet) : ℝ) := fun θ hθ ↦ by
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ Metric.diam_nonneg]
    exact Metric.dist_le_diam_of_mem scheme.isCompact_paramSet.isBounded hθ hθ₀
  have hδ'_ne : Real.toNNReal δ' ≠ 0 := by
    intro h0; have := congrArg NNReal.toReal h0
    rw [Real.coe_toNNReal δ' hδ'.le, NNReal.coe_zero] at this; linarith
  obtain ⟨Net, hNet_sub, hNet_cov, hNet_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall hδ'_ne hsub
  rw [finrank_euclideanSpace_fin, Real.coe_toNNReal _ Metric.diam_nonneg,
    Real.coe_toNNReal _ hδ'.le] at hNet_card
  refine ⟨Net, hNet_sub, hNet_cov, hNet_card, fun hle ↦ ?_⟩
  have h1 : 1 ≤ Metric.diam scheme.paramSet / δ' := (one_le_div hδ').mpr hle
  exact hNet_card.trans (pow_le_pow_left₀ (by positivity) (by
    linarith [show (3 * Metric.diam scheme.paramSet / δ' : ℝ) =
      Metric.diam scheme.paramSet / δ' + 2 * Metric.diam scheme.paramSet / δ' by ring]) N)

private lemma hasSubgaussianMGF_empCenteredDiff {S P : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [TopologicalSpace P] {s_infty : S} {K : ℕ}
    (scheme : ApproxScheme S s_infty P K) (σ : PMF S) (Vtarget : S → ℝ) (n : ℕ)
    (ω_t : ℝ) (θStar η : P)
    (hsg : HasSubgaussianMGF (shapiroCenteredDiff scheme σ Vtarget θStar η)
      (Real.toNNReal ω_t ^ 2) σ.toMeasure) :
    HasSubgaussianMGF
      (fun samples : Fin n → S ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, shapiroCenteredDiff scheme σ Vtarget θStar η (samples i))
      ((n : ℝ≥0)⁻¹ * Real.toNNReal ω_t ^ 2)
      (Measure.pi fun _ : Fin n ↦ σ.toMeasure) := by
  let μn : Measure (Fin n → S) := Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
  let Y : S → ℝ := shapiroCenteredDiff scheme σ Vtarget θStar η
  have hY_meas : Measurable Y := measurable_of_finite_saa Y
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      HasSubgaussianMGF (fun samples : Fin n → S ↦ Y (samples i))
        (Real.toNNReal ω_t ^ 2) μn := fun i _ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ σ.toMeasure) i
    have hsg' : HasSubgaussianMGF Y (Real.toNNReal ω_t ^ 2) (μn.map (Function.eval i)) := by
      rw [hmp.map_eq]; exact hsg
    exact HasSubgaussianMGF.of_map hmp.measurable.aemeasurable hsg'
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (iIndepFun_pi fun _ ↦ hY_meas.aemeasurable) hcoord
  have hvar : ∑ _i : Fin n, Real.toNNReal ω_t ^ 2 = (n : ℝ≥0) * Real.toNNReal ω_t ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hvar] at hsum
  have hconst := hsum.const_mul (n : ℝ)⁻¹
  have hpar : (⟨((n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * ((n : ℝ≥0) * Real.toNNReal ω_t ^ 2) : ℝ≥0) =
      (n : ℝ≥0)⁻¹ * Real.toNNReal ω_t ^ 2 := by
    apply NNReal.eq
    change ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (Real.toNNReal ω_t : ℝ) ^ 2) =
      (n : ℝ)⁻¹ * (Real.toNNReal ω_t : ℝ) ^ 2
    by_cases hn0 : (n : ℝ) = 0
    · simp [hn0]
    · field_simp [hn0]
  exact hpar ▸ hconst

private lemma net_exp_le_half_alpha {S : Type*} {s_infty : S} {N K : ℕ}
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K)
    {ω_t ε α κ_hat ν : ℝ} (hω_nn : 0 ≤ ω_t) (hε : 0 < ε) (hα : 0 < α) (hκ_hat : 0 < κ_hat)
    (hν : 0 ≤ ν) {Net : Finset (EuclideanSpace ℝ (Fin N))}
    (hNet_cov : Metric.IsCover (Real.toNNReal (ε / (16 * κ_hat))) scheme.paramSet Net)
    (hNet_card : (Net.card : ℝ) ≤ (ν * Metric.diam scheme.paramSet / (ε / (16 * κ_hat))) ^ N)
    {n : ℕ}
    (hn_hoeff : (32 * ω_t ^ 2 / ε ^ 2) *
      ((N : ℝ) * Real.log (16 * ν * Metric.diam scheme.paramSet * κ_hat / ε) +
        Real.log (2 / α)) ≤ (n : ℝ)) :
    ENNReal.ofReal (if ω_t = 0 then 0 else
        (Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) ≤
      ENNReal.ofReal (α / 2) := by
  by_cases hω0 : ω_t = 0
  · simp only [hω0, ↓reduceIte, ENNReal.ofReal_zero, zero_le]
  · simp only [hω0, ↓reduceIte]
    have hω_pos : 0 < ω_t := lt_of_le_of_ne hω_nn (Ne.symm hω0)
    have hcard_one : (1 : ℝ) ≤ (Net.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        (Finset.coe_nonempty.mp (hNet_cov.nonempty scheme.paramSet_nonempty))
    let x : ℝ := 16 * ν * Metric.diam scheme.paramSet * κ_hat / ε
    have hx_eq : ν * Metric.diam scheme.paramSet / (ε / (16 * κ_hat)) = x := by
      dsimp only [x]; field_simp [hε.ne', hκ_hat.ne']
    rw [hx_eq] at hNet_card
    have hcard_exp : (Net.card : ℝ) ≤ Real.exp ((N : ℝ) * Real.log x) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
        simpa only [pow_zero] using hNet_card
      · have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
        have hx_one : 1 ≤ x := by
          by_contra hx_lt; push Not at hx_lt
          have hpow : x ^ N < (1 : ℝ) ^ N := pow_lt_pow_left₀ hx_lt hx_nn (Nat.ne_of_gt hN_pos)
          have hone : (1 : ℝ) ^ N = 1 := one_pow N
          linarith
        calc
          (Net.card : ℝ) ≤ x ^ N := hNet_card
          _ = (Real.exp (Real.log x)) ^ N := by rw [Real.exp_log (zero_lt_one.trans_le hx_one)]
          _ = Real.exp ((N : ℝ) * Real.log x) := by rw [← Real.exp_nat_mul]
    have hmul_pos : 0 < ε ^ 2 / (32 * ω_t ^ 2) := by positivity
    have hlin : (N : ℝ) * Real.log x + Real.log (2 / α) ≤
        (n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left hn_hoeff hmul_pos.le
      have hcancel : (ε ^ 2 / (32 * ω_t ^ 2)) * ((32 * ω_t ^ 2 / ε ^ 2) *
          ((N : ℝ) * Real.log x + Real.log (2 / α))) =
          (N : ℝ) * Real.log x + Real.log (2 / α) := by field_simp [hε.ne', hω_pos.ne']
      rw [hcancel] at h1
      linarith [show (ε ^ 2 / (32 * ω_t ^ 2)) * (n : ℝ) = (n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2) by ring]
    exact ENNReal.ofReal_le_ofReal (calc
      (Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))
          ≤ Real.exp ((N : ℝ) * Real.log x) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2))) :=
            mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
      _ = Real.exp ((N : ℝ) * Real.log x - (n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)) := by
            rw [← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-Real.log (2 / α)) := Real.exp_le_exp.mpr (by linarith)
      _ = α / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hα), inv_div])

section SAAMainTheorems

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] {s_infty : S} {N K : ℕ}

/-- Core finite-sample covering + union + Cramér bound replacing the cited uniform SAA theorem
(`L2063–2068`) for any `δ' = ε / (16 * κ_hat)` net `Net`. -/
theorem shapiro_saa_prob_le_net_add_cramer [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K) (σ : PMF S) (Vtarget : S → ℝ)
    {κ_t : S → ℝ} (hκ_nn : ∀ s : S, 0 ≤ κ_t s)
    (hκ_lip : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet, ∀ s : S,
      |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤
        κ_t s * dist θ θ')
    {ω_t : ℝ} (hω_nn : 0 ≤ ω_t)
    (hsubG : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      HasSubgaussianMGF (shapiroCenteredDiff scheme σ Vtarget θ θ')
        (Real.toNNReal ω_t ^ 2) σ.toMeasure)
    {ε κ_hat : ℝ} (hε : 0 < ε) (hκ_gt : ∫ s, κ_t s ∂σ.toMeasure < κ_hat)
    {Net : Finset (EuclideanSpace ℝ (Fin N))}
    (hNet_sub : (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet)
    (hNet_cov : Metric.IsCover (Real.toNNReal (ε / (16 * κ_hat))) scheme.paramSet Net)
    {n : ℕ} (hn : 1 ≤ n)
    (θtilde : (Fin n → S) → EuclideanSpace ℝ (Fin N))
    (hθ_mem : ∀ samples : Fin n → S, θtilde samples ∈ scheme.paramSet)
    (hθ_min : ∀ samples : Fin n → S, ∀ θ ∈ scheme.paramSet,
      fviLossEmp scheme Vtarget samples (θtilde samples) ≤
        fviLossEmp scheme Vtarget samples θ + ε / 2) :
    Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ≤
      ENNReal.ofReal (if ω_t = 0 then 0 else
          (Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) +
        EReal.exp (-(((n : ℝ) : EReal) *
          (cramerRatePos κ_t σ.toMeasure κ_hat : EReal))) := by
  let μn : Measure (Fin n → S) := Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
  have hκ_hat_pos : 0 < κ_hat := (integral_nonneg hκ_nn).trans_lt hκ_gt
  let δ' : ℝ := ε / (16 * κ_hat)
  have hδ'_pos : 0 < δ' := div_pos hε (by positivity)
  obtain ⟨θStar, hθStar⟩ := fviOptSet_nonempty scheme σ Vtarget
  have hfStar := fviLossExp_eq_fviOptVal_of_mem_fviOptSet scheme σ Vtarget hθStar
  have hExp_lip : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      |fviLossExp scheme σ Vtarget θ - fviLossExp scheme σ Vtarget θ'| ≤
        (∫ s, κ_t s ∂σ.toMeasure) * dist θ θ' := fun θ hθ θ' hθ' ↦ by
    refine (abs_fviLossExp_sub_le_of_sample_le scheme σ Vtarget θ θ' _ fun s ↦
      hκ_lip θ hθ θ' hθ' s).trans_eq ?_
    rw [PMF.integral_eq_sum]; simp only [smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  let B_lip : Set (Fin n → S) :=
    {samples : Fin n → S | κ_hat ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, κ_t (samples i)}
  let Z : EuclideanSpace ℝ (Fin N) → (Fin n → S) → ℝ := fun η samples ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, shapiroCenteredDiff scheme σ Vtarget θStar η (samples i)
  let B_net : Set (Fin n → S) := ⋃ η ∈ Net, {samples : Fin n → S | ε / 4 ≤ Z η samples}
  have hcov_ball := hNet_cov.subset_iUnion_closedBall
  have hsub_events :
      {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ⊆ B_net ∪ B_lip := by
    intro samples hbad
    by_cases hlip : samples ∈ B_lip
    · exact Or.inr hlip
    · refine Or.inl ?_
      have hκ_emp_lt : (n : ℝ)⁻¹ * ∑ i : Fin n, κ_t (samples i) < κ_hat := lt_of_not_ge hlip
      have hinc := hcov_ball (hθ_mem samples)
      simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall, exists_prop] at hinc
      obtain ⟨η, hη_mem, hdist⟩ := hinc
      rw [Real.coe_toNNReal δ' hδ'_pos.le] at hdist
      have hη_param : η ∈ scheme.paramSet := hNet_sub (Finset.mem_coe.mpr hη_mem)
      have hnot_eps : fviOptVal scheme σ Vtarget + ε <
          fviLossExp scheme σ Vtarget (θtilde samples) := by
        rw [Set.mem_ofPred_eq, mem_fviEpsOptSet_iff] at hbad
        push Not at hbad; exact hbad (hθ_mem samples)
      have hEmp_lip : |fviLossEmp scheme Vtarget samples (θtilde samples) -
          fviLossEmp scheme Vtarget samples η| ≤ ε / 16 := by
        rw [fviLossEmp_apply, fviLossEmp_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        calc
          (n : ℝ)⁻¹ * |∑ i : Fin n, (fviLossSample scheme Vtarget (θtilde samples) (samples i) -
              fviLossSample scheme Vtarget η (samples i))|
              ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                  |fviLossSample scheme Vtarget (θtilde samples) (samples i) -
                    fviLossSample scheme Vtarget η (samples i)| :=
                mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, κ_t (samples i) * dist (θtilde samples) η :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
                  hκ_lip _ (hθ_mem samples) _ hη_param (samples i))
                  (inv_nonneg.mpr (Nat.cast_nonneg n))
          _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, κ_t (samples i)) * dist (θtilde samples) η := by
                rw [← Finset.sum_mul]; ring
          _ ≤ κ_hat * δ' := mul_le_mul hκ_emp_lt.le hdist dist_nonneg hκ_hat_pos.le
          _ = ε / 16 := by dsimp only [δ']; field_simp [hκ_hat_pos.ne']
      have hExp_diff : |fviLossExp scheme σ Vtarget (θtilde samples) -
          fviLossExp scheme σ Vtarget η| ≤ ε / 16 := calc
        |fviLossExp scheme σ Vtarget (θtilde samples) - fviLossExp scheme σ Vtarget η|
            ≤ (∫ s, κ_t s ∂σ.toMeasure) * dist (θtilde samples) η :=
              hExp_lip _ (hθ_mem samples) _ hη_param
        _ ≤ κ_hat * δ' := mul_le_mul hκ_gt.le hdist dist_nonneg hκ_hat_pos.le
        _ = ε / 16 := by dsimp only [δ']; field_simp [hκ_hat_pos.ne']
      have hEmp_min := hθ_min samples θStar hθStar.1
      have hZ_eq : Z η samples =
          (fviLossEmp scheme Vtarget samples θStar - fviLossExp scheme σ Vtarget θStar) -
            (fviLossEmp scheme Vtarget samples η - fviLossExp scheme σ Vtarget η) := by
        dsimp only [Z]; rw [fviLossEmp_apply, fviLossEmp_apply]
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsum_const : ∀ c : ℝ, (n : ℝ)⁻¹ * ∑ _i : Fin n, c = c := fun c ↦ by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn_ne, one_mul]
        calc
          (n : ℝ)⁻¹ * ∑ i : Fin n, shapiroCenteredDiff scheme σ Vtarget θStar η (samples i)
              = (n : ℝ)⁻¹ * ∑ i : Fin n,
                  ((fviLossSample scheme Vtarget θStar (samples i) -
                      fviLossExp scheme σ Vtarget θStar) -
                    (fviLossSample scheme Vtarget η (samples i) -
                      fviLossExp scheme σ Vtarget η)) := by simp only [shapiroCenteredDiff_apply]
          _ = ((n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget θStar (samples i) -
                  (n : ℝ)⁻¹ * ∑ _i : Fin n, fviLossExp scheme σ Vtarget θStar) -
                ((n : ℝ)⁻¹ * ∑ i : Fin n, fviLossSample scheme Vtarget η (samples i) -
                  (n : ℝ)⁻¹ * ∑ _i : Fin n, fviLossExp scheme σ Vtarget η) := by
                simp only [Finset.sum_sub_distrib, mul_sub]
          _ = _ := by rw [hsum_const, hsum_const]
      have ha1 := abs_le.mp hExp_diff; have ha2 := abs_le.mp hEmp_lip
      refine Set.mem_iUnion₂.mpr ⟨η, hη_mem, ?_⟩
      change ε / 4 ≤ Z η samples
      rw [hZ_eq, hfStar]; linarith
  have hnet_tail : ∀ η ∈ Net, μn {samples : Fin n → S | ε / 4 ≤ Z η samples} ≤
      ENNReal.ofReal (if ω_t = 0 then 0 else Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) := by
    intro η hη
    have hsg := hasSubgaussianMGF_empCenteredDiff scheme σ Vtarget n ω_t θStar η
      (hsubG θStar hθStar.1 η (hNet_sub (Finset.mem_coe.mpr hη)))
    by_cases hω0 : ω_t = 0
    · simp only [hω0, ↓reduceIte, ENNReal.ofReal_zero]
      have hc0 : ((n : ℝ≥0)⁻¹ * Real.toNNReal ω_t ^ 2 : ℝ≥0) = 0 := by simp [hω0]
      rw [hc0] at hsg
      exact (measure_mono_null (fun samples hs ↦ by
        change Z η samples ≠ 0; change ε / 4 ≤ Z η samples at hs; linarith)
        hsg.ae_eq_zero_of_hasSubgaussianMGF_zero).le
    · simp only [hω0, ↓reduceIte]
      have hω_pos : 0 < ω_t := lt_of_le_of_ne hω_nn (Ne.symm hω0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have htail := hsg.measure_ge_le (ε := ε / 4) (by positivity)
      have hvar_coe : (((n : ℝ≥0)⁻¹ * Real.toNNReal ω_t ^ 2 : ℝ≥0) : ℝ) = (n : ℝ)⁻¹ * ω_t ^ 2 := by
        simp [Real.coe_toNNReal ω_t hω_nn]
      have hexp_eq : -(ε / 4) ^ 2 / (2 * (((n : ℝ≥0)⁻¹ * Real.toNNReal ω_t ^ 2 : ℝ≥0) : ℝ)) =
          -((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)) := by
        rw [hvar_coe]
        field_simp [hn_pos.ne', hω_pos.ne']; ring
      rw [hexp_eq] at htail
      rw [← ENNReal.ofReal_toReal (measure_ne_top μn _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal htail
  have hB_net : μn B_net ≤ ENNReal.ofReal (if ω_t = 0 then 0 else
      (Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) := by
    refine ((measure_biUnion_finset_le Net _).trans (Finset.sum_le_sum hnet_tail)).trans_eq ?_
    by_cases hω0 : ω_t = 0
    · simp [hω0]
    · simp only [hω0, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ((measure_mono hsub_events).trans (measure_union_le B_net B_lip)).trans
    (add_le_add hB_net (prob_empiricalMean_ge_le_ereal_pi σ κ_t hn κ_hat))

/-- Unconditional `(Net.card : ℝ) * Real.exp (...)` form of
`shapiro_saa_prob_le_net_add_cramer`. -/
theorem shapiro_saa_prob_le_net_exp_add_cramer [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K) (σ : PMF S) (Vtarget : S → ℝ)
    {κ_t : S → ℝ} (hκ_nn : ∀ s : S, 0 ≤ κ_t s)
    (hκ_lip : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet, ∀ s : S,
      |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤
        κ_t s * dist θ θ')
    {ω_t : ℝ} (hω_nn : 0 ≤ ω_t)
    (hsubG : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      HasSubgaussianMGF (shapiroCenteredDiff scheme σ Vtarget θ θ')
        (Real.toNNReal ω_t ^ 2) σ.toMeasure)
    {ε κ_hat : ℝ} (hε : 0 < ε) (hκ_gt : ∫ s, κ_t s ∂σ.toMeasure < κ_hat)
    {Net : Finset (EuclideanSpace ℝ (Fin N))}
    (hNet_sub : (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet)
    (hNet_cov : Metric.IsCover (Real.toNNReal (ε / (16 * κ_hat))) scheme.paramSet Net)
    {n : ℕ} (hn : 1 ≤ n)
    (θtilde : (Fin n → S) → EuclideanSpace ℝ (Fin N))
    (hθ_mem : ∀ samples : Fin n → S, θtilde samples ∈ scheme.paramSet)
    (hθ_min : ∀ samples : Fin n → S, ∀ θ ∈ scheme.paramSet,
      fviLossEmp scheme Vtarget samples (θtilde samples) ≤
        fviLossEmp scheme Vtarget samples θ + ε / 2) :
    Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ≤
      ENNReal.ofReal ((Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) +
        EReal.exp (-(((n : ℝ) : EReal) *
          (cramerRatePos κ_t σ.toMeasure κ_hat : EReal))) := by
  refine (shapiro_saa_prob_le_net_add_cramer scheme σ Vtarget hκ_nn hκ_lip hω_nn hsubG
    hε hκ_gt hNet_sub hNet_cov hn θtilde hθ_mem hθ_min).trans ?_
  gcongr; by_cases hω0 : ω_t = 0
  · simp only [hω0, ↓reduceIte]; positivity
  · simp only [hω0, ↓reduceIte, le_rfl]

/-- **Finite-sample Shapiro uniform SAA bound (`L2063–2068`)** with general Cramér rate:
under `n ≥ max ((32 ω_t^2 / ε^2) (N log(16 ν D_Θ κ_hat / ε) + log(2/α)), β_t⁻¹ log(2/α))`,
any `(ε / 2)`-empirical minimizer `θtilde` lies outside `Θ_{t, ε}^*` with probability at most
`α`. -/
theorem shapiro_saa_prob_bound [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K) (σ : PMF S) (Vtarget : S → ℝ)
    {κ_t : S → ℝ} (hκ_nn : ∀ s : S, 0 ≤ κ_t s)
    (hκ_lip : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet, ∀ s : S,
      |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤
        κ_t s * dist θ θ')
    {ω_t : ℝ} (hω_nn : 0 ≤ ω_t)
    (hsubG : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      HasSubgaussianMGF (shapiroCenteredDiff scheme σ Vtarget θ θ')
        (Real.toNNReal ω_t ^ 2) σ.toMeasure)
    {ε α κ_hat ν : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hκ_gt : ∫ s, κ_t s ∂σ.toMeasure < κ_hat) (hν : 0 ≤ ν)
    {Net : Finset (EuclideanSpace ℝ (Fin N))}
    (hNet_sub : (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet)
    (hNet_cov : Metric.IsCover (Real.toNNReal (ε / (16 * κ_hat))) scheme.paramSet Net)
    (hNet_card : (Net.card : ℝ) ≤ (ν * Metric.diam scheme.paramSet / (ε / (16 * κ_hat))) ^ N)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hn_hoeff : (32 * ω_t ^ 2 / ε ^ 2) *
      ((N : ℝ) * Real.log (16 * ν * Metric.diam scheme.paramSet * κ_hat / ε) +
        Real.log (2 / α)) ≤ (n : ℝ))
    (hn_cramer : cramerRatePos κ_t σ.toMeasure κ_hat = ⊤ ∨
      (cramerRatePos κ_t σ.toMeasure κ_hat).toReal⁻¹ * Real.log (2 / α) ≤ (n : ℝ))
    (θtilde : (Fin n → S) → EuclideanSpace ℝ (Fin N))
    (hθ_mem : ∀ samples : Fin n → S, θtilde samples ∈ scheme.paramSet)
    (hθ_min : ∀ samples : Fin n → S, ∀ θ ∈ scheme.paramSet,
      fviLossEmp scheme Vtarget samples (θtilde samples) ≤
        fviLossEmp scheme Vtarget samples θ + ε / 2) :
    Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ≤
      ENNReal.ofReal α ∧
      1 - ENNReal.ofReal α ≤
        Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
          {samples : Fin n → S | θtilde samples ∈ fviEpsOptSet scheme σ Vtarget ε} := by
  let μn : Measure (Fin n → S) := Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
  have hκ_hat_pos : 0 < κ_hat := (integral_nonneg hκ_nn).trans_lt hκ_gt
  have hnet_half := net_exp_le_half_alpha scheme hω_nn hε hα hκ_hat_pos hν hNet_cov hNet_card
    hn_hoeff
  have hcramer_half :
      EReal.exp (-(((n : ℝ) : EReal) * (cramerRatePos κ_t σ.toMeasure κ_hat : EReal))) ≤
        ENNReal.ofReal (α / 2) := by
    by_cases htop : cramerRatePos κ_t σ.toMeasure κ_hat = ⊤
    · rw [htop, ereal_exp_neg_mul_top_saa hn1]; exact zero_le
    · have hle := hn_cramer.resolve_left htop
      have hβ_pos := ENNReal.toReal_pos (cramerRatePos_pos_of_integral_lt σ κ_t hκ_gt).ne' htop
      rw [ereal_exp_neg_mul_eq_ofReal_saa _ htop]
      have hmul := mul_le_mul_of_nonneg_left hle hβ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hβ_pos.ne', one_mul] at hmul
      exact ENNReal.ofReal_le_ofReal (calc
        Real.exp (-((n : ℝ) * (cramerRatePos κ_t σ.toMeasure κ_hat).toReal))
            ≤ Real.exp (-Real.log (2 / α)) := Real.exp_le_exp.mpr (by linarith)
        _ = α / 2 := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hα), inv_div])
  have hbad_le : μn {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ≤
      ENNReal.ofReal α := calc
    μn {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε}
        ≤ ENNReal.ofReal (if ω_t = 0 then 0 else
            (Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) +
            EReal.exp (-(((n : ℝ) : EReal) * (cramerRatePos κ_t σ.toMeasure κ_hat : EReal))) :=
          shapiro_saa_prob_le_net_add_cramer scheme σ Vtarget hκ_nn hκ_lip hω_nn hsubG
            hε hκ_gt hNet_sub hNet_cov hn1 θtilde hθ_mem hθ_min
    _ ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add hnet_half hcramer_half
    _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  exact ⟨hbad_le, compl_prob_ge_one_sub_saa μn (measurableSet_of_finite_pi_saa _) hbad_le⟩

/-- **Deterministic-`κ^*` specialization of `shapiro_saa_prob_bound` (`L1335–1338`, `L2061`,
`L2067`)**: when `κ_hat > κ_t^*` (every `κ_t s < κ_hat`), the Lipschitz event holds
deterministically (`P_bad_κ = 0`), yielding failure probability `≤ α / 2 ≤ α` at the single
sample bound `n ≥ (32 ω_t^2 / ε^2) (N log(16 ν D_Θ κ_hat / ε) + log(2 / α))`. -/
theorem shapiro_saa_prob_bound_of_sup_le [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K) (σ : PMF S) (Vtarget : S → ℝ)
    {κ_t : S → ℝ} (hκ_nn : ∀ s : S, 0 ≤ κ_t s)
    (hκ_lip : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet, ∀ s : S,
      |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤
        κ_t s * dist θ θ')
    {ω_t : ℝ} (hω_nn : 0 ≤ ω_t)
    (hsubG : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      HasSubgaussianMGF (shapiroCenteredDiff scheme σ Vtarget θ θ')
        (Real.toNNReal ω_t ^ 2) σ.toMeasure)
    {ε α κ_hat ν : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hκ_sup : ∀ s : S, κ_t s < κ_hat) (hν : 0 ≤ ν)
    {Net : Finset (EuclideanSpace ℝ (Fin N))}
    (hNet_sub : (Net : Set (EuclideanSpace ℝ (Fin N))) ⊆ scheme.paramSet)
    (hNet_cov : Metric.IsCover (Real.toNNReal (ε / (16 * κ_hat))) scheme.paramSet Net)
    (hNet_card : (Net.card : ℝ) ≤ (ν * Metric.diam scheme.paramSet / (ε / (16 * κ_hat))) ^ N)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hn_hoeff : (32 * ω_t ^ 2 / ε ^ 2) *
      ((N : ℝ) * Real.log (16 * ν * Metric.diam scheme.paramSet * κ_hat / ε) +
        Real.log (2 / α)) ≤ (n : ℝ))
    (θtilde : (Fin n → S) → EuclideanSpace ℝ (Fin N))
    (hθ_mem : ∀ samples : Fin n → S, θtilde samples ∈ scheme.paramSet)
    (hθ_min : ∀ samples : Fin n → S, ∀ θ ∈ scheme.paramSet,
      fviLossEmp scheme Vtarget samples (θtilde samples) ≤
        fviLossEmp scheme Vtarget samples θ + ε / 2) :
    Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ≤
      ENNReal.ofReal (α / 2) ∧
      1 - ENNReal.ofReal (α / 2) ≤
        Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
          {samples : Fin n → S | θtilde samples ∈ fviEpsOptSet scheme σ Vtarget ε} := by
  let μn : Measure (Fin n → S) := Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
  obtain ⟨s₀, hs₀⟩ := σ.support_nonempty
  have hκ_hat : 0 < κ_hat := (hκ_nn s₀).trans_lt (hκ_sup s₀)
  have hκ_int_lt : ∫ s, κ_t s ∂σ.toMeasure < κ_hat := by
    rw [PMF.integral_eq_sum]; simp only [smul_eq_mul]
    have hlt_sum : ∑ s : S, (σ s).toReal * κ_t s < ∑ s : S, (σ s).toReal * κ_hat :=
      Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_left (hκ_sup s).le ENNReal.toReal_nonneg)
        ⟨s₀, Finset.mem_univ s₀, mul_lt_mul_of_pos_left (hκ_sup s₀)
          (ENNReal.toReal_pos ((PMF.mem_support_iff σ s₀).mp hs₀) (PMF.apply_ne_top σ s₀))⟩
    simpa only [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul] using hlt_sum
  have hne_u : (Finset.univ : Finset S).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
  let κ_sup : ℝ := Finset.univ.sup' hne_u κ_t
  have hκ_sup_lt : κ_sup < κ_hat := by
    dsimp only [κ_sup]
    rw [Finset.sup'_lt_iff]
    exact fun s _ ↦ hκ_sup s
  have htop := cramerRatePos_eq_top_of_forall_le σ κ_t (κ_sup := κ_sup) (κ_hat := κ_hat)
    (fun s ↦ Finset.le_sup' κ_t (Finset.mem_univ s)) hκ_sup_lt
  have hnet_half := net_exp_le_half_alpha scheme hω_nn hε hα hκ_hat hν hNet_cov hNet_card hn_hoeff
  have hbad_le : μn {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ≤
      ENNReal.ofReal (α / 2) := calc
    μn {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε}
        ≤ ENNReal.ofReal (if ω_t = 0 then 0 else
            (Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) +
            EReal.exp (-(((n : ℝ) : EReal) * (cramerRatePos κ_t σ.toMeasure κ_hat : EReal))) :=
          shapiro_saa_prob_le_net_add_cramer scheme σ Vtarget hκ_nn hκ_lip hω_nn hsubG
            hε hκ_int_lt hNet_sub hNet_cov hn1 θtilde hθ_mem hθ_min
    _ = ENNReal.ofReal (if ω_t = 0 then 0 else
          (Net.card : ℝ) * Real.exp (-((n : ℝ) * ε ^ 2 / (32 * ω_t ^ 2)))) := by
        rw [htop, ereal_exp_neg_mul_top_saa hn1, add_zero]
    _ ≤ ENNReal.ofReal (α / 2) := hnet_half
  exact ⟨hbad_le, compl_prob_ge_one_sub_saa μn (measurableSet_of_finite_pi_saa _) hbad_le⟩

/-- **Canonical net-free `ν = 3` SAA bound (`L2063–2068`)**: constructs the `δ'`-covering net
internally via `exists_covering_net_paramSet` when `ε / (16 * κ_hat) ≤ Metric.diam Θ`. -/
theorem shapiro_saa_prob_bound_canonical [MeasurableSingletonClass S]
    (scheme : ApproxScheme S s_infty (EuclideanSpace ℝ (Fin N)) K) (σ : PMF S) (Vtarget : S → ℝ)
    {κ_t : S → ℝ} (hκ_nn : ∀ s : S, 0 ≤ κ_t s)
    (hκ_lip : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet, ∀ s : S,
      |fviLossSample scheme Vtarget θ s - fviLossSample scheme Vtarget θ' s| ≤
        κ_t s * dist θ θ')
    {ω_t : ℝ} (hω_nn : 0 ≤ ω_t)
    (hsubG : ∀ θ ∈ scheme.paramSet, ∀ θ' ∈ scheme.paramSet,
      HasSubgaussianMGF (shapiroCenteredDiff scheme σ Vtarget θ θ')
        (Real.toNNReal ω_t ^ 2) σ.toMeasure)
    {ε α κ_hat : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (hκ_gt : ∫ s, κ_t s ∂σ.toMeasure < κ_hat)
    (hδ'_le : ε / (16 * κ_hat) ≤ Metric.diam scheme.paramSet)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hn_hoeff : (32 * ω_t ^ 2 / ε ^ 2) *
      ((N : ℝ) * Real.log (16 * 3 * Metric.diam scheme.paramSet * κ_hat / ε) +
        Real.log (2 / α)) ≤ (n : ℝ))
    (hn_cramer : cramerRatePos κ_t σ.toMeasure κ_hat = ⊤ ∨
      (cramerRatePos κ_t σ.toMeasure κ_hat).toReal⁻¹ * Real.log (2 / α) ≤ (n : ℝ))
    (θtilde : (Fin n → S) → EuclideanSpace ℝ (Fin N))
    (hθ_mem : ∀ samples : Fin n → S, θtilde samples ∈ scheme.paramSet)
    (hθ_min : ∀ samples : Fin n → S, ∀ θ ∈ scheme.paramSet,
      fviLossEmp scheme Vtarget samples (θtilde samples) ≤
        fviLossEmp scheme Vtarget samples θ + ε / 2) :
    Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
        {samples : Fin n → S | θtilde samples ∉ fviEpsOptSet scheme σ Vtarget ε} ≤
      ENNReal.ofReal α ∧
      1 - ENNReal.ofReal α ≤
        Measure.pi (fun _ : Fin n ↦ σ.toMeasure)
          {samples : Fin n → S | θtilde samples ∈ fviEpsOptSet scheme σ Vtarget ε} := by
  have hκ_hat_pos : 0 < κ_hat := (integral_nonneg hκ_nn).trans_lt hκ_gt
  obtain ⟨Net, hNet_sub, hNet_cov, _, hNet_card⟩ :=
    exists_covering_net_paramSet scheme (div_pos hε (by positivity : 0 < 16 * κ_hat))
  exact shapiro_saa_prob_bound scheme σ Vtarget hκ_nn hκ_lip hω_nn hsubG hε hα hκ_gt
    (by norm_num : (0 : ℝ) ≤ 3) hNet_sub hNet_cov (hNet_card hδ'_le) hn1 hn_hoeff hn_cramer
    θtilde hθ_mem hθ_min

end SAAMainTheorems

end ShapiroSAABound

end Papers.arxiv_2512_08601
