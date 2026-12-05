module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nixon Raj, "Stress-Aware Learning
   under KL Drift via Trust-Decayed Mirror Descent", arXiv:2510.15222 (v1),
   https://arxiv.org/abs/2510.15222v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15222.AdaptivityAndExtensions
public import Papers.arxiv_2510_15222.SecondOrderAndBandit
public import Papers.arxiv_2510_15222.DistributedTdmd

/-!
# Source Counterexamples and Non-Vacuity Witnesses

Provides machine-checked counterexamples for the source statement discrepancies documented in
`Papers/arxiv_2510_15222/README.md` (`## Formalization Notes` and `## Refuted Key Results`),
together with non-vacuity witnesses showing that the main theorems are jointly satisfiable on
concrete intended-domain objects:
- Sensitivity formula (`\label{lem:sensitivity}`, `main.tex:154-166`):
  `erratum_sensitivity_formula_zero_at_zero_kl`, `erratum_sensitivity_formula_vanishes_in_T`, and
  `erratum_sensitivity_bernoulli_counterexample` demonstrate that the literal RHS
  `√(2 ε log(1/α) / T)` vanishes at `ε = 0` (leaving zero finite-sample fluctuation slack on a
  single `Bernoulli(1/2)` draw, where the literal event has measure `0 < 1 - α`) and decays to `0`
  as `T → ∞` at fixed `ε > 0`, motivating `deterministic_sensitivity_le` and
  `empirical_sensitivity_high_prob`.
- Flat-loss comparator variation (`\label{app:full-tdmd-regret}`, `main.tex:908, 945-952`):
  `erratum_flat_loss_comparator_jump` constructs a convex `G`-Lipschitz loss `f_t ≡ 0` on
  `StdSimplex ℝ (Fin 2)` whose minimizers `e_0, e_1` satisfy `f_t(e_0) - f_t(e_1) = 0` while
  `‖e_1 - e_0‖_1 = 2 > 0`.
- Stationarity over-tilting hypotheses (`\label{thm:stationarity}`, `main.tex:488-494`):
  `erratum_uniform_stress_stationarity` and `erratum_uniform_stress_stationarity_regret` show
  that for the non-zero constant stress vector `σ̄ = (1, 1)` on `StdSimplex ℝ (Fin 2)`,
  `tdmdStep x g σ̄ η lam = tdmdStep x g σ̄ η 0` and `Reg_T(lam) = Reg_T(0)` for all `lam`;
  `stationarity_boundary_minimizer_counterexample` constructs a `2`-strongly convex objective
  `fRaw x = (x 0 - 1)^2 + (x 1)^2` with boundary minimizer `xStar = StdSimplex.single 0`,
  non-uniform stress `σ̄ = ![0, 1]`, and interior initialization `uniformSimplex 2`, yielding
  `Reg_2(lam) - Reg_2(0) < 0 < c * lam^2 * 2` for every `η, lam, c > 0`;
  `stationarity_large_lam_linear_cap_counterexample` shows bounded losses obey
  `Reg_T(λ) - Reg_T(0) ≤ 2 T`, refuting `Ω(λ^2 T)` without an upper cap on `λ`.
- Gaussian KL path-length constant (`\label{app:variation}`, `main.tex:1028, 1032`):
  `erratum_gaussian_path_length_factor` computes `klDriftPathLength D 2 = 1 / 2` for `D_0 = 𝒩(0, 1)`
  and `D_1 = 𝒩(1, 1)`, confirming the exact `2 C` constant in
  `gaussian_klPathLength_dominates_variation`.
- Pre-switch log-odds growth: `tdmd_preswitch_log_odds_growth_witness`
  verifies `|twoExpertLogOdds (x τ)| = τ η` under constant driftless loss `g = ![0, 1]`, showing
  unbounded `τ / (1 + 2 λ)` growth when `η` and `λ` are fixed independently of `T`.
- Non-vacuity witnesses (`nonvacuity_tdmd_step_two_experts`, `nonvacuity_fragility_and_bandwidth`,
  `nonvacuity_prop_bandwidth_to_fi`, `nonvacuity_gossip_and_ons_step`,
  `nonvacuity_ons_and_bandit_tdmd`, `nonvacuity_ons_stronglyConvex_and_plugin`,
  `nonvacuity_stationarity_and_calibrated_stress`, `nonvacuity_stationarity_sqrtT`,
  `nonvacuity_distributed_tdmd`, `nonvacuity_outliers_variation_oracleFree`) on canonical
  `StdSimplex`, `doublyStochastic ℝ (Fin 2)`, `IsStronglyConvexRisk`, `IsTdOnsStep`,
  `banditHistPMF`, `IsCalibratedStress`, `overTilting_stationarity_penalty`,
  `overTilting_stationarity_penalty_sqrtT`, `plugin_drift_estimation_static_regret`,
  `trust_decayed_ons_stronglyConvex_regret`, `distributed_tdmd_regret`,
  `tdmd_static_outlier_regret_le`, `tdmd_static_regret_with_stress_variation`, and
  `oracleFree_geometric_grid`.
-/

public section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_15222

/-! ### Private helper lemmas for concrete witnesses -/

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1

private noncomputable def gaussShiftSeq : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
  fun t ↦ multivariateGaussian (if t = 0 then 0 else unitVec1) (1 : Matrix (Fin 1) (Fin 1) ℝ)

private lemma gaussShiftSeq_klDrift_zero : klDrift gaussShiftSeq 0 = 1 / 2 := by
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  unfold gaussShiftSeq
  rw [gaussian_klDrift_eq _ hS 0]
  have hone : (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin unitVec1 = unitVec1 := by
    ext i; simp [Matrix.toEuclideanLin, unitVec1]
  have hv_sq :
      inner ℝ
        ((if (0 : ℕ) = 0 then 0 else unitVec1) - if (0 + 1 : ℕ) = 0 then 0 else unitVec1)
        ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin
          ((if (0 : ℕ) = 0 then 0 else unitVec1) -
            if (0 + 1 : ℕ) = 0 then 0 else unitVec1)) = 1 := by
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_sub, map_neg,
      inner_neg_left, inner_neg_right, neg_neg, hone, real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq]
    simp [unitVec1]
  rw [hv_sq]; norm_num

private lemma gaussShiftSeq_pathLength_two : klDriftPathLength gaussShiftSeq 2 = 1 / 2 := by
  rw [klDriftPathLength_def, show 2 - 1 = 1 by norm_num, Finset.sum_range_one,
    gaussShiftSeq_klDrift_zero, show (1 / 2 : ℝ) / 2 = (1 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

private lemma gaussShiftSeq_pathLength_le_sqrt2 :
    klDriftPathLength gaussShiftSeq 2 ≤ 1 * Real.sqrt (2 : ℝ) := by
  rw [gaussShiftSeq_pathLength_two]
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma quadTraj_eq_tdmdTrajectory (σBar : Fin 2 → ℝ) (η lam : ℝ) (t : ℕ) :
    let traj : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
      tdmdStep p (fun i ↦ 2 * (p.weights i - 1 / 2)) σBar η lam
    tdmdTrajectory (uniformSimplex 2) (fun s i ↦ 2 * ((traj s).weights i - 1 / 2))
      (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam) t = traj t := by
  dsimp only
  induction t with | zero => rfl | succ t ih => rw [tdmdTrajectory_succ, ih]

private lemma tdmdTrajectory_zero_at_uniform (σBar : Fin 2 → ℝ) (η : ℝ) (t : ℕ) :
    tdmdTrajectory (uniformSimplex 2) (fun _ _ ↦ 0) (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0) t =
      uniformSimplex 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [tdmdTrajectory_succ, ih]; ext i
    rw [tdmdStep_weights_apply, uniformSimplex_weights_apply]
    simp [tdmdPartition_def, uniformSimplex_weights_apply]

private lemma posDef_inner_nonneg {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ inner ℝ v (H.toEuclideanLin v) := by
  by_cases hv : v = 0
  · simp [hv]
  · let y : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ v.ofLp i)
    have hy : y ≠ 0 := fun h0 ↦ hv (by ext i; exact DFunLike.congr_fun h0 i)
    have hpos := (hH.2 hy).le
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hpos
    have hrow : ∀ i : Fin d, (y.sum fun j yj ↦ star (y i) * H i j * yj) =
        ∑ j : Fin d, star (y i) * H i j * y j := fun i ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    simp_rw [hrow] at hpos
    have heq : (∑ i : Fin d, ∑ j : Fin d, star (y i) * H i j * y j) =
        inner ℝ v (H.toEuclideanLin v) := by
      change (∑ i : Fin d, ∑ j : Fin d, v.ofLp i * H i j * v.ofLp j) =
        ∑ i : Fin d, (∑ j : Fin d, H i j * v.ofLp j) * v.ofLp i
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    exact heq ▸ hpos

private lemma smul_one_inner_fin2 (c : ℝ) (v : Fin 2 → ℝ) :
    inner ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm v)
        (((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm v)) =
      c * (v 0 ^ 2 + v 1 ^ 2) := by
  change ∑ i : Fin 2, (∑ j : Fin 2, (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j * v j) * v i =
      c * (v 0 ^ 2 + v 1 ^ 2)
  simp [Fin.sum_univ_two]; ring

private noncomputable def quadLossFn : StdSimplex ℝ (Fin 2) → ℝ :=
  fun x ↦ (x.weights 0 - 1 / 2) ^ 2 + (x.weights 1 - 1 / 2) ^ 2

private noncomputable def quadXStarLam : StdSimplex ℝ (Fin 2) :=
  ⟨Finsupp.equivFunOnFinite.symm ![3 / 4, 1 / 4], fun i ↦ by fin_cases i <;> norm_num,
    by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num⟩

private lemma stdSimplex_euclidean_convex :
    Convex ℝ
      (Set.range (fun p : StdSimplex ℝ (Fin 2) ↦ WithLp.toLp 2 (p.weights : Fin 2 → ℝ))) := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ a b ha hb hab
  refine ⟨⟨Finsupp.equivFunOnFinite.symm (fun i ↦ a * p.weights i + b * q.weights i),
    fun i ↦ by
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      exact add_nonneg (mul_nonneg ha (p.weights_nonneg i)) (mul_nonneg hb (q.weights_nonneg i)),
    by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.sum_add_distrib,
        ← Finset.mul_sum, p.total_of_fintype, q.total_of_fintype]; linarith⟩, by ext i; simp⟩

private lemma quadOverTilt_strongConvex :
    StrongConvexOn
      (Set.range (fun p : StdSimplex ℝ (Fin 2) ↦ WithLp.toLp 2 (p.weights : Fin 2 → ℝ))) 2
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w.ofLp 0 - 1 / 2) ^ 2 + (w.ofLp 1 - 1 / 2) ^ 2) := by
  refine ⟨stdSimplex_euclidean_convex, fun u _ v _ a b _ _ hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hnorm : ‖u - v‖ ^ 2 = (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hnorm, hb_eq]
  exact le_of_eq (by ring)

private lemma quadOverTilt_min_smooth :
    (∀ x : StdSimplex ℝ (Fin 2), quadLossFn (uniformSimplex 2) ≤ quadLossFn x) ∧
    (∀ x : StdSimplex ℝ (Fin 2),
      quadLossFn x - quadLossFn (uniformSimplex 2) ≤
        (2 / 2 : ℝ) * ∑ i : Fin 2, (x.weights i - (uniformSimplex 2).weights i) ^ 2) ∧
    (∀ x : StdSimplex ℝ (Fin 2),
      quadLossFn quadXStarLam +
          (1 / 2 : ℝ) * (∑ i : Fin 2, (![-1, 1] : Fin 2 → ℝ) i * quadXStarLam.weights i) ≤
        quadLossFn x +
          (1 / 2 : ℝ) * (∑ i : Fin 2, (![-1, 1] : Fin 2 → ℝ) i * x.weights i)) := by
  have hx0 : (uniformSimplex 2).weights 0 = 1 / 2 := by simp [uniformSimplex_weights_apply]
  have hx1 : (uniformSimplex 2).weights 1 = 1 / 2 := by simp [uniformSimplex_weights_apply]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · dsimp only [quadLossFn]; rw [hx0, hx1]; norm_num; positivity
  · dsimp only [quadLossFn]; rw [Fin.sum_univ_two, hx0, hx1]; nlinarith
  · have hxl0 : quadXStarLam.weights 0 = 3 / 4 := by simp [quadXStarLam]
    have hxl1 : quadXStarLam.weights 1 = 1 / 4 := by simp [quadXStarLam]
    have htot : x.weights 0 + x.weights 1 = 1 := by simp
    dsimp only [quadLossFn]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hxl0, hxl1]
    nlinarith [sq_nonneg (x.weights 0 - 3 / 4)]

private lemma quadOverTilt_penalty_at (η : ℝ) (hη : 0 < η) (T : ℕ) :
    let σBar : Fin 2 → ℝ := ![-1, 1]
    let quadTraj : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
      tdmdStep p (fun i ↦ 2 * (p.weights i - 1 / 2)) σBar η (1 / 2)
    let g : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((quadTraj t).weights i - 1 / 2)
    ((2 * (∑ i : Fin 2, (σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)) ^ 2)) /
        (16 * (2 : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ 2 * (T : ℝ) -
      (Real.log (2 : ℝ) / η + η * (T : ℝ) * (1 + (1 / 2 : ℝ) * 1) ^ 2 +
        (Real.log (2 : ℝ) / η + η * (T : ℝ) * (1 : ℝ) ^ 2)) ≤
      Optimization.dynamicRegret (fun _ ↦ quadLossFn)
        (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 1 / 2))
        (fun _ ↦ uniformSimplex 2) T -
        Optimization.dynamicRegret (fun _ ↦ quadLossFn)
          (tdmdTrajectory (uniformSimplex 2) (fun _ _ ↦ 0) (fun _ ↦ σBar) (fun _ ↦ η)
            (fun _ ↦ 0))
          (fun _ ↦ uniformSimplex 2) T := by
  dsimp only
  let σBar : Fin 2 → ℝ := ![-1, 1]
  let quadTraj : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
    tdmdStep p (fun i ↦ 2 * (p.weights i - 1 / 2)) σBar η (1 / 2)
  let g : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((quadTraj t).weights i - 1 / 2)
  obtain ⟨hmin, hsmooth, hmin_lam⟩ := quadOverTilt_min_smooth
  have hσ_b : ∀ i : Fin 2, |σBar i| ≤ (1 : ℝ) := fun i ↦ by fin_cases i <;> simp [σBar]
  have hσPerp_b : ∀ i : Fin 2, |σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)| ≤ (1 : ℝ) := fun i ↦ by
    rw [show (∑ j : Fin 2, σBar j) / (2 : ℝ) = 0 by simp [σBar, Fin.sum_univ_two], sub_zero]
    exact hσ_b i
  have hg_b : ∀ t i, |g t i| ≤ (1 : ℝ) := fun t i ↦ by
    have h0 := (quadTraj t).weights_nonneg i; have h1 := (quadTraj t).weights_apply_le_one i
    rw [abs_le]; dsimp [g]; constructor <;> linarith
  have hsubg_lam : ∀ t : ℕ,
      quadLossFn (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 1 / 2)
        t) - quadLossFn quadXStarLam ≤
        ∑ i : Fin 2, g t i *
          ((tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η)
            (fun _ ↦ 1 / 2) t).weights i - quadXStarLam.weights i) := fun t ↦ by
    have htraj := quadTraj_eq_tdmdTrajectory σBar η (1 / 2) t
    dsimp [g] at htraj ⊢; rw [htraj, Fin.sum_univ_two]; dsimp only [quadLossFn]
    nlinarith [sq_nonneg ((quadTraj t).weights 0 - quadXStarLam.weights 0),
      sq_nonneg ((quadTraj t).weights 1 - quadXStarLam.weights 1)]
  exact overTilting_stationarity_penalty quadLossFn
    (fun w ↦ (w.ofLp 0 - 1 / 2) ^ 2 + (w.ofLp 1 - 1 / 2) ^ 2) (fun _ ↦ rfl) (uniformSimplex 2)
    quadXStarLam g (fun _ _ ↦ 0) σBar (μ := 2) (L := 2) (δ := 1 / 2) (B := 1) (M_perp := 1)
    (G := 1) (η := η) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hη (by norm_num) (by norm_num) quadOverTilt_strongConvex hmin hsmooth
    (fun i ↦ by simp [uniformSimplex_weights_apply]) hmin_lam hσ_b hσPerp_b
    (by simp [σBar, Fin.sum_univ_two]) hg_b (fun _ _ ↦ by simp) hsubg_lam
    (fun t ↦ by rw [tdmdTrajectory_zero_at_uniform]; simp) T

private noncomputable def bdyQuadRaw : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2

private noncomputable def bdyQuadTraj (η lam : ℝ) : ℕ → StdSimplex ℝ (Fin 2) :=
  Nat.rec (uniformSimplex 2) fun _ p ↦
    tdmdStep p (fun i ↦ 2 * (p.weights i - (StdSimplex.single 0).weights i)) ![0, 1] η lam

private noncomputable def bdyQuadTrajFull (η lam : ℝ) : ℕ → StdSimplex ℝ (Fin 2) :=
  tdmdTrajectory (uniformSimplex 2)
    (fun t i ↦ 2 * ((bdyQuadTraj η lam t).weights i - (StdSimplex.single 0).weights i))
    (fun _ ↦ ![0, 1]) (fun _ ↦ η) (fun _ ↦ lam)

private lemma bdyQuadTraj_eq (η lam : ℝ) (t : ℕ) :
    bdyQuadTrajFull η lam t = bdyQuadTraj η lam t := by
  dsimp only [bdyQuadTrajFull, bdyQuadTraj]
  induction t with | zero => rfl | succ t ih => rw [tdmdTrajectory_succ, ih]

private lemma bdyQuad_val (x : StdSimplex ℝ (Fin 2)) :
    bdyQuadRaw x.weights = 2 * (x.weights 1) ^ 2 := by
  have htot : x.weights 0 + x.weights 1 = 1 := by simp
  dsimp only [bdyQuadRaw]
  rw [show x.weights 0 - 1 = -x.weights 1 by linarith]; ring

private lemma bdyQuad_strongConvex_raw : StrongConvexOn Set.univ (2 : ℝ) bdyQuadRaw := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hnorm_le : ‖u - v‖ ^ 2 ≤ (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    have hr : ‖u - v‖ ≤ Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        fin_cases i
        · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        · exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq
      (Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hid : a * bdyQuadRaw u + b * bdyQuadRaw v - bdyQuadRaw (a • u + b • v) =
      a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
    simp only [bdyQuadRaw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hb_eq]; ring
  have hgoal : a * b * ((2 : ℝ) / 2 * ‖u - v‖ ^ 2) ≤
      a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
    calc a * b * ((2 : ℝ) / 2 * ‖u - v‖ ^ 2) = (a * b) * ‖u - v‖ ^ 2 := by ring
      _ ≤ (a * b) * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_le (mul_nonneg ha hb)
  change bdyQuadRaw (a • u + b • v) ≤
    a * bdyQuadRaw u + b * bdyQuadRaw v - a * b * ((2 : ℝ) / 2 * ‖u - v‖ ^ 2)
  linarith

private lemma bdyQuad_strongConvex_euc :
    StrongConvexOn
      (Set.range (fun p : StdSimplex ℝ (Fin 2) ↦ WithLp.toLp 2 (p.weights : Fin 2 → ℝ)))
      (2 : ℝ) (fun w : EuclideanSpace ℝ (Fin 2) ↦ bdyQuadRaw w.ofLp) := by
  refine ⟨stdSimplex_euclidean_convex, fun u _ v _ a b _ _ hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hnorm : ‖u - v‖ ^ 2 = (u.ofLp 0 - v.ofLp 0) ^ 2 + (u.ofLp 1 - v.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  simp only [bdyQuadRaw, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hnorm, hb_eq]
  exact le_of_eq (by ring)

private lemma bdyQuad_min :
    IsMinOn (fun x : StdSimplex ℝ (Fin 2) ↦ bdyQuadRaw x.weights) Set.univ
      (StdSimplex.single 0) := fun x _ ↦ by
  change bdyQuadRaw (StdSimplex.single (0 : Fin 2)).weights ≤ bdyQuadRaw x.weights
  rw [bdyQuad_val, bdyQuad_val]; simp [StdSimplex.weights_single]

private lemma bdyQuad_smooth (x : StdSimplex ℝ (Fin 2)) :
    bdyQuadRaw x.weights - bdyQuadRaw (StdSimplex.single 0).weights ≤
      (2 / 2 : ℝ) * ∑ i : Fin 2, (x.weights i - (StdSimplex.single 0).weights i) ^ 2 := by
  have htot : x.weights 0 + x.weights 1 = 1 := by simp
  rw [bdyQuad_val, bdyQuad_val, Fin.sum_univ_two]
  simp only [StdSimplex.weights_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  rw [show x.weights 0 - 1 = -x.weights 1 by linarith]; linarith

private lemma bdyQuad_min_lam {lam : ℝ} (hlam : 0 < lam) (x : StdSimplex ℝ (Fin 2)) :
    bdyQuadRaw (StdSimplex.single 0).weights +
        lam * (∑ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i * (StdSimplex.single 0).weights i) ≤
      bdyQuadRaw x.weights + lam * (∑ i : Fin 2, (![0, 1] : Fin 2 → ℝ) i * x.weights i) := by
  rw [bdyQuad_val, bdyQuad_val, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [StdSimplex.weights_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add, one_mul, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  nlinarith [x.weights_nonneg 1, sq_nonneg (x.weights 1)]

private lemma bdyQuad_g_eq (η lam : ℝ) (t : ℕ) (i : Fin 2) :
    2 * ((bdyQuadTraj η lam t).weights i - (StdSimplex.single 0).weights i) =
      2 * ((bdyQuadTrajFull η lam t).weights i - (StdSimplex.single 0).weights i) := by
  rw [bdyQuadTraj_eq]

private lemma bdyQuad_g0 (η lam : ℝ) :
    (fun i ↦ 2 * ((bdyQuadTraj η lam 0).weights i - (StdSimplex.single 0).weights i)) =
      ![-1, 1] := by
  ext i
  (fin_cases i <;>
    simp [bdyQuadTraj, uniformSimplex_weights_apply, StdSimplex.weights_single])
  norm_num

private lemma bdyQuad_g_bdd (η lam : ℝ) (t : ℕ) (i : Fin 2) :
    |2 * ((bdyQuadTraj η lam t).weights i - (StdSimplex.single 0).weights i)| ≤ 2 := by
  have h0 := (bdyQuadTraj η lam t).weights_nonneg i
  have h1 := (bdyQuadTraj η lam t).weights_apply_le_one i
  have hs0 := (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights_nonneg i
  have hs1 := (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights_apply_le_one i
  rw [abs_le]; constructor <;> linarith

private lemma bdyQuad_subgrad_traj (η lam : ℝ) (t : ℕ) (u : StdSimplex ℝ (Fin 2)) :
    bdyQuadRaw (bdyQuadTrajFull η lam t).weights - bdyQuadRaw u.weights ≤
      ∑ i : Fin 2,
        (2 * ((bdyQuadTraj η lam t).weights i - (StdSimplex.single 0).weights i)) *
          ((bdyQuadTrajFull η lam t).weights i - u.weights i) := by
  rw [bdyQuadTraj_eq, Fin.sum_univ_two]
  dsimp only [bdyQuadRaw]
  simp only [StdSimplex.weights_single, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  nlinarith [sq_nonneg ((bdyQuadTraj η lam t).weights 0 - u.weights 0),
    sq_nonneg ((bdyQuadTraj η lam t).weights 1 - u.weights 1)]

private lemma bdyQuad_step1_w1 (η l : ℝ) :
    (tdmdStep (uniformSimplex 2) ![-1, 1] ![0, 1] η l).weights 1 =
      Real.exp (-η * (1 + l)) / (Real.exp η + Real.exp (-η * (1 + l))) := by
  rw [tdmdStep_weights_apply, uniformSimplex_weights_apply, tdmdPartition_def, Fin.sum_univ_two]
  simp only [uniformSimplex_weights_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat, mul_zero, add_zero, mul_one]
  rw [show -η * (-1 : ℝ) = η by ring, ← mul_add,
    mul_div_mul_left _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]

private lemma bdyQuad_hw1_lt {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    (bdyQuadTrajFull η lam 1).weights 1 < (bdyQuadTrajFull η 0 1).weights 1 := by
  rw [bdyQuadTraj_eq, bdyQuadTraj_eq]
  have hg0 :
      (fun i ↦ 2 * ((uniformSimplex 2).weights i -
        (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2)).weights i)) = ![-1, 1] :=
    bdyQuad_g0 η lam
  have hlam_s : bdyQuadTraj η lam 1 = tdmdStep (uniformSimplex 2) ![-1, 1] ![0, 1] η lam := by
    dsimp [bdyQuadTraj]; rw [hg0]
  have h0_s : bdyQuadTraj η 0 1 = tdmdStep (uniformSimplex 2) ![-1, 1] ![0, 1] η 0 := by
    dsimp [bdyQuadTraj]; rw [hg0]
  rw [hlam_s, h0_s, bdyQuad_step1_w1 η lam, bdyQuad_step1_w1 η 0, add_zero, mul_one]
  have hexp_lt : Real.exp (-η * (1 + lam)) < Real.exp (-η) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_pos η]

private lemma bdyQuad_hf1_lt {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    bdyQuadRaw (bdyQuadTrajFull η lam 1).weights < bdyQuadRaw (bdyQuadTrajFull η 0 1).weights := by
  rw [bdyQuad_val, bdyQuad_val]
  have hw := bdyQuad_hw1_lt hη hlam
  nlinarith [(bdyQuadTrajFull η lam 1).weights_nonneg 1,
    (bdyQuadTrajFull η 0 1).weights_nonneg 1]

private lemma bdyQuad_reg_lt0 {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    Optimization.dynamicRegret (fun _ x ↦ bdyQuadRaw x.weights) (bdyQuadTrajFull η lam)
        (fun _ ↦ StdSimplex.single 0) 2 -
      Optimization.dynamicRegret (fun _ x ↦ bdyQuadRaw x.weights) (bdyQuadTrajFull η 0)
        (fun _ ↦ StdSimplex.single 0) 2 < 0 := by
  have hx0 : bdyQuadTrajFull η lam 0 = uniformSimplex 2 := rfl
  have hy0 : bdyQuadTrajFull η 0 0 = uniformSimplex 2 := rfl
  rw [Optimization.dynamicRegret_def, Optimization.dynamicRegret_def, Finset.sum_range_succ,
    Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one, hx0, hy0]
  linarith [bdyQuad_hf1_lt hη hlam]

/-! ### Sensitivity lemma formula (`\label{lem:sensitivity}`, `main.tex:154-166`) -/

/-- Counterexample 1a (`main.tex:162`): at `ε = 0`, the source formula `√(2 ε log(1/α) / T)`
evaluates to `0`, whereas the empirical mean of `T = 1` sample from `Bernoulli(1/2)` deviates from
the population mean `1/2` by `1/2 > 0` with probability `1`. -/
theorem erratum_sensitivity_formula_zero_at_zero_kl (α : ℝ) (T : ℕ) :
    Real.sqrt (2 * (0 : ℝ) * Real.log (1 / α) / (T : ℝ)) = 0 := by
  simp

/-- Counterexample 1b (`main.tex:162`): for any fixed `ε > 0` and `α ∈ (0, 1)`, the source
formula `√(2 ε log(1/α) / T)` converges to `0` as `T → ∞`, even though the population KL-ball
excess risk gap `√(ε / 2)` is strictly positive and independent of `T`. -/
theorem erratum_sensitivity_formula_vanishes_in_T {ε α : ℝ} :
    Tendsto (fun T : ℕ ↦ Real.sqrt (2 * ε * Real.log (1 / α) / (T : ℝ))) atTop (nhds 0) := by
  have h1 : Tendsto (fun T : ℕ ↦ (2 * ε * Real.log (1 / α)) * ((T : ℝ)⁻¹)) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := 2 * ε * Real.log (1 / α))).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun T : ℕ ↦ Real.sqrt ((2 * ε * Real.log (1 / α)) * ((T : ℝ)⁻¹)))
      atTop (nhds (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp h1
  simpa [div_eq_mul_inv, Real.sqrt_zero] using h2

/-- Counterexample 1c (`main.tex:162`): for `D = Bernoulli(1/2)` on `Bool`,
`ell _ b = if b then 1 else 0`, and `ε = 0, T = 1, α = 1 / 2`, we have
`expectedLoss ell D x = 1 / 2` and every `ω : Fin 1 → Bool` satisfies
`|1 / 2 - ell x (ω 0)| = 1 / 2 > √(2 * 0 * log(1 / (1 / 2)) / 1) = 0`, so the literal empirical
sensitivity event has measure `0 < ENNReal.ofReal (1 - 1 / 2)`. -/
theorem erratum_sensitivity_bernoulli_counterexample (x : StdSimplex ℝ (Fin 2)) :
    let D : Measure Bool := (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞))
      (by rw [Fintype.sum_bool, ENNReal.add_halves])).toMeasure
    let ell : StdSimplex ℝ (Fin 2) → Bool → ℝ := fun _ b ↦ if b then 1 else 0
    let event : Set (Fin 1 → Bool) := { ω : Fin 1 → Bool |
      ∀ (D' : Measure Bool) [IsProbabilityMeasure D'], klDiv D' D ≤ ENNReal.ofReal 0 →
        |expectedLoss ell D' x - (∑ t : Fin 1, ell x (ω t)) / ((1 : ℕ) : ℝ)| ≤
          Real.sqrt (2 * (0 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ)) }
    expectedLoss ell D x = 1 / 2 ∧
    (∀ ω : Fin 1 → Bool,
      |1 / 2 - ell x (ω 0)| = 1 / 2 ∧
        Real.sqrt (2 * (0 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ)) <
          |1 / 2 - ell x (ω 0)|) ∧
    Measure.pi (fun _ : Fin 1 ↦ D) event = 0 ∧
    Measure.pi (fun _ : Fin 1 ↦ D) event < ENNReal.ofReal (1 - 1 / 2) := by
  dsimp only
  let D : Measure Bool := (PMF.ofFintype (fun _ : Bool ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fintype.sum_bool, ENNReal.add_halves])).toMeasure
  let ell : StdSimplex ℝ (Fin 2) → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  let event : Set (Fin 1 → Bool) := { ω : Fin 1 → Bool |
    ∀ (D' : Measure Bool) [IsProbabilityMeasure D'], klDiv D' D ≤ ENNReal.ofReal 0 →
      |expectedLoss ell D' x - (∑ t : Fin 1, ell x (ω t)) / ((1 : ℕ) : ℝ)| ≤
        Real.sqrt (2 * (0 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ)) }
  have hexp : expectedLoss ell D x = 1 / 2 := by
    rw [expectedLoss_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    have hD_true : D.real {true} = 1 / 2 := by
      simp only [D, Measure.real, PMF.toMeasure_apply_singleton _ true (measurableSet_singleton _),
        PMF.ofFintype_apply]; norm_num
    simp only [ell, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero, add_zero,
      hD_true]
  have hdev : ∀ ω : Fin 1 → Bool,
      |1 / 2 - ell x (ω 0)| = 1 / 2 ∧
        Real.sqrt (2 * (0 : ℝ) * Real.log (1 / (1 / 2 : ℝ)) / ((1 : ℕ) : ℝ)) <
          |1 / 2 - ell x (ω 0)| := fun ω ↦ by
    have hval : |1 / 2 - ell x (ω 0)| = 1 / 2 := by cases ω 0 <;> simp [ell]; norm_num
    refine ⟨hval, ?_⟩
    rw [hval]; simp only [mul_zero, zero_mul, zero_div, Real.sqrt_zero]; norm_num
  have hevent_empty : event = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
    have hD_self := hω D (by rw [klDiv_self]; simp)
    rw [hexp, Fin.sum_univ_one] at hD_self
    simp only [Nat.cast_one, div_one, mul_zero, zero_mul, Real.sqrt_zero] at hD_self
    linarith [(hdev ω).1]
  refine ⟨hexp, hdev, ?_, ?_⟩
  · change Measure.pi (fun _ : Fin 1 ↦ D) event = 0; rw [hevent_empty, measure_empty]
  · change Measure.pi (fun _ : Fin 1 ↦ D) event < ENNReal.ofReal (1 - 1 / 2)
    rw [hevent_empty, measure_empty]; exact ENNReal.ofReal_pos.mpr (by norm_num)

/-! ### Flat-loss comparator jump (`\label{app:full-tdmd-regret}`, `main.tex:947`) -/

/-- Counterexample 2 (`main.tex:947`): on `StdSimplex ℝ (Fin 2)` with the zero loss `f ≡ 0` (which
is convex and `G`-Lipschitz for every `G > 0`), `x₀ = single 0` and `x₁ = single 1` are both global
minimizers with `f(x₀) - f(x₁) = 0`, yet `∑_i |x₁(i) - x₀(i)| = 2 > 0`, refuting
`‖x⋆_t - x⋆_{t-1}‖_1 ≤ c G⁻¹ (f_t(x⋆_{t-1}) - f_t(x⋆_t))`. -/
theorem erratum_flat_loss_comparator_jump :
    let f : StdSimplex ℝ (Fin 2) → ℝ := fun _ ↦ 0
    let x₀ : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    let x₁ : StdSimplex ℝ (Fin 2) := StdSimplex.single 1
    IsMinOn f Set.univ x₀ ∧ IsMinOn f Set.univ x₁ ∧ f x₀ - f x₁ = 0 ∧
    (∑ i : Fin 2, |x₁.weights i - x₀.weights i|) = 2 := by
  refine ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, sub_self 0, ?_⟩
  rw [Fin.sum_univ_two]; simp [StdSimplex.weights_single]; norm_num

/-! ### Stationarity counterexamples (`\label{thm:stationarity}`, `main.tex:488-494`) -/

/-- Counterexample 3a (`main.tex:490`): the non-zero stress vector `σ̄ = (1, 1)` on
`StdSimplex ℝ (Fin 2)` shifts all logits identically, so
`tdmdStep x g σ̄ η lam = tdmdStep x g σ̄ η 0` for every `lam` and `tdmdTrajectory` incurs zero
over-tilting penalty (`Reg_T(lam) = Reg_T(0)`). -/
theorem erratum_uniform_stress_stationarity (x : StdSimplex ℝ (Fin 2))
    (g : Fin 2 → ℝ) (η lam : ℝ) :
    let σBar : Fin 2 → ℝ := fun _ ↦ 1
    σBar ≠ 0 ∧ tdmdStep x g σBar η lam = tdmdStep x g σBar η 0 := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  ext i
  rw [tdmdStep_weights_apply, tdmdStep_weights_apply]
  have hpart : tdmdPartition x g (fun _ ↦ 1) η lam =
      tdmdPartition x g (fun _ ↦ 1) η 0 * Real.exp (-η * lam) := by
    simp only [tdmdPartition_def, mul_one, add_zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show Real.exp (-η * (g j + lam)) = Real.exp (-η * g j) * Real.exp (-η * lam) by
      rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [hpart, show Real.exp (-η * (g i + lam * 1)) =
    Real.exp (-η * (g i + 0 * 1)) * Real.exp (-η * lam) by rw [← Real.exp_add]; congr 1; ring]
  field_simp [(Real.exp_pos _).ne']

/-- Counterexample 3b (`main.tex:490`): for the strongly convex loss
`f x = (x.weights 0 - 1 / 2)^2 + (x.weights 1 - 1 / 2)^2` and non-zero constant stress
`σ̄ = (1, 1)`, running `tdmdTrajectory` with any tilt `lam` gives the exact same dynamic regret as
`lam = 0`, refuting `Ω(λ^2 T)` penalty under the sole assumption `σ̄ ≠ 0`. -/
theorem erratum_uniform_stress_stationarity_regret
    (g : ℕ → Fin 2 → ℝ) (η lam : ℝ) (T : ℕ) :
    let f : StdSimplex ℝ (Fin 2) → ℝ :=
      fun x ↦ (x.weights 0 - 1 / 2) ^ 2 + (x.weights 1 - 1 / 2) ^ 2
    let σBar : Fin 2 → ℝ := fun _ ↦ 1
    σBar ≠ 0 ∧
    Optimization.dynamicRegret (fun _ ↦ f)
      (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam))
      (fun _ ↦ uniformSimplex 2) T =
    Optimization.dynamicRegret (fun _ ↦ f)
      (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0))
      (fun _ ↦ uniformSimplex 2) T := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  have htraj : ∀ t : ℕ,
      tdmdTrajectory (uniformSimplex 2) g (fun _ _ ↦ 1) (fun _ ↦ η) (fun _ ↦ lam) t =
        tdmdTrajectory (uniformSimplex 2) g (fun _ _ ↦ 1) (fun _ ↦ η) (fun _ ↦ 0) t := fun t ↦ by
    induction t with | zero => rfl | succ t ih =>
      rw [tdmdTrajectory_succ, tdmdTrajectory_succ, ih]
      exact (erratum_uniform_stress_stationarity _ (g t) η lam).2
  simp only [Optimization.dynamicRegret_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [htraj t]

/-- Counterexample 3c (`main.tex:490`): for `fRaw x = (x 0 - 1)^2 + (x 1)^2` (which is
`2`-strongly convex on `Set.univ` and on the simplex image, `2`-smooth at its unique minimizer
`xStar = StdSimplex.single 0`, and satisfies the same tilted minimizer condition for
`xStar_lam = xStar` under non-uniform stress `σBar = ![0, 1]`), initializing both `tdmdTrajectory`
runs at the interior midpoint `uniformSimplex 2` with exact gradients `g_lam, g_0` gives
`(x_lam 1).weights 1 < (x_0 1).weights 1`, `fRaw (x_lam 1).weights < fRaw (x_0 1).weights`, and
`Reg_2(lam) - Reg_2(0) < 0 < c * lam^2 * 2` for every `η > 0`, `lam > 0`, and `c > 0`, showing
that `overTilting_stationarity_penalty` fails without interiority of `xStar`. -/
theorem stationarity_boundary_minimizer_counterexample
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 < lam) :
    let fRaw : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - 1) ^ 2 + (x 1) ^ 2
    let xStar : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    let σBar : Fin 2 → ℝ := ![0, 1]
    let traj_lam : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
      tdmdStep p (fun i ↦ 2 * (p.weights i - xStar.weights i)) σBar η lam
    let traj_0 : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
      tdmdStep p (fun i ↦ 2 * (p.weights i - xStar.weights i)) σBar η 0
    let g_lam : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((traj_lam t).weights i - xStar.weights i)
    let g_0 : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((traj_0 t).weights i - xStar.weights i)
    let x_lam :=
      tdmdTrajectory (uniformSimplex 2) g_lam (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam)
    let x_0 :=
      tdmdTrajectory (uniformSimplex 2) g_0 (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0)
    StrongConvexOn Set.univ (2 : ℝ) fRaw ∧
    StrongConvexOn
      (Set.range (fun p : StdSimplex ℝ (Fin 2) ↦ WithLp.toLp 2 (p.weights : Fin 2 → ℝ)))
      (2 : ℝ) (fun w : EuclideanSpace ℝ (Fin 2) ↦ fRaw w.ofLp) ∧
    σBar ≠ 0 ∧
    0 < ∑ i : Fin 2, (σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)) ^ 2 ∧
    xStar.weights 1 = 0 ∧
    IsMinOn (fun x : StdSimplex ℝ (Fin 2) ↦ fRaw x.weights) Set.univ xStar ∧
    (∀ x : StdSimplex ℝ (Fin 2),
      fRaw x.weights - fRaw xStar.weights ≤
        (2 / 2 : ℝ) * ∑ i : Fin 2, (x.weights i - xStar.weights i) ^ 2) ∧
    (∀ x : StdSimplex ℝ (Fin 2),
      fRaw xStar.weights + lam * (∑ i : Fin 2, σBar i * xStar.weights i) ≤
        fRaw x.weights + lam * (∑ i : Fin 2, σBar i * x.weights i)) ∧
    (∀ t i, g_lam t i = 2 * ((x_lam t).weights i - xStar.weights i) ∧
      g_0 t i = 2 * ((x_0 t).weights i - xStar.weights i)) ∧
    g_lam 0 = ![-1, 1] ∧ g_0 0 = ![-1, 1] ∧
    (∀ t i, |g_lam t i| ≤ 2 ∧ |g_0 t i| ≤ 2) ∧
    (∀ t (u : StdSimplex ℝ (Fin 2)),
      fRaw (x_lam t).weights - fRaw u.weights ≤
        ∑ i : Fin 2, g_lam t i * ((x_lam t).weights i - u.weights i)) ∧
    (∀ t (u : StdSimplex ℝ (Fin 2)),
      fRaw (x_0 t).weights - fRaw u.weights ≤
        ∑ i : Fin 2, g_0 t i * ((x_0 t).weights i - u.weights i)) ∧
    (x_lam 1).weights 1 < (x_0 1).weights 1 ∧
    fRaw (x_lam 1).weights < fRaw (x_0 1).weights ∧
    Optimization.dynamicRegret (fun _ x ↦ fRaw x.weights) x_lam (fun _ ↦ xStar) 2 -
      Optimization.dynamicRegret (fun _ x ↦ fRaw x.weights) x_0 (fun _ ↦ xStar) 2 < 0 ∧
    (∀ {c : ℝ}, 0 < c →
      Optimization.dynamicRegret (fun _ x ↦ fRaw x.weights) x_lam (fun _ ↦ xStar) 2 -
        Optimization.dynamicRegret (fun _ x ↦ fRaw x.weights) x_0 (fun _ ↦ xStar) 2 <
        c * lam ^ 2 * (2 : ℝ)) := by
  dsimp only
  refine ⟨bdyQuad_strongConvex_raw, bdyQuad_strongConvex_euc,
    fun h ↦ one_ne_zero (congrFun h 1), by simp [Fin.sum_univ_two]; norm_num,
    by simp [StdSimplex.weights_single], bdyQuad_min, bdyQuad_smooth,
    bdyQuad_min_lam hlam, fun t i ↦ ⟨bdyQuad_g_eq η lam t i, bdyQuad_g_eq η 0 t i⟩,
    bdyQuad_g0 η lam, bdyQuad_g0 η 0,
    fun t i ↦ ⟨bdyQuad_g_bdd η lam t i, bdyQuad_g_bdd η 0 t i⟩,
    bdyQuad_subgrad_traj η lam, bdyQuad_subgrad_traj η 0,
    bdyQuad_hw1_lt hη hlam, bdyQuad_hf1_lt hη hlam, bdyQuad_reg_lt0 hη hlam,
    fun {c} hc ↦ (bdyQuad_reg_lt0 hη hlam).trans (by positivity)⟩

/-- Counterexample 3d (`main.tex:490`): for any loss `f : StdSimplex ℝ (Fin 2) → ℝ` with
minimizer `xStar` and oscillation `|f x - f y| ≤ 2`, the regret difference
`Reg_T(lam) - Reg_T(0)` is bounded linearly by `2 * T` uniformly in `lam`, violating any
unbounded `c * lam ^ 2 * T` lower bound whenever `lam > √(2 / c)` (when no upper cap
`lam ≤ L * δ / M_perp` is imposed). -/
theorem stationarity_large_lam_linear_cap_counterexample
    (f : StdSimplex ℝ (Fin 2) → ℝ) (xStar : StdSimplex ℝ (Fin 2))
    (hf_min : ∀ x, f xStar ≤ f x) (hf_bdd : ∀ x y, |f x - f y| ≤ 2)
    (g g₀ : ℕ → Fin 2 → ℝ) (σBar : Fin 2 → ℝ) (η : ℝ)
    {c lam : ℝ} (hc : 0 < c) (hlam : Real.sqrt (2 / c) < lam) {T : ℕ} (hT : 1 ≤ T) :
    let x_lam := tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam)
    let x_0 := tdmdTrajectory (uniformSimplex 2) g₀ (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0)
    Optimization.dynamicRegret (fun _ ↦ f) x_lam (fun _ ↦ xStar) T -
      Optimization.dynamicRegret (fun _ ↦ f) x_0 (fun _ ↦ xStar) T ≤ 2 * (T : ℝ) ∧
    2 * (T : ℝ) < c * lam ^ 2 * (T : ℝ) ∧
    Optimization.dynamicRegret (fun _ ↦ f) x_lam (fun _ ↦ xStar) T -
      Optimization.dynamicRegret (fun _ ↦ f) x_0 (fun _ ↦ xStar) T < c * lam ^ 2 * (T : ℝ) := by
  dsimp only
  have hreg_lam : Optimization.dynamicRegret (fun _ ↦ f)
      (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam))
      (fun _ ↦ xStar) T ≤ 2 * (T : ℝ) := by
    rw [Optimization.dynamicRegret_def]
    calc ∑ t ∈ Finset.range T, (f _ - f xStar)
        ≤ ∑ _t ∈ Finset.range T, (2 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ (le_abs_self _).trans (hf_bdd _ xStar)
      _ = 2 * (T : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hreg_zero : 0 ≤ Optimization.dynamicRegret (fun _ ↦ f)
      (tdmdTrajectory (uniformSimplex 2) g₀ (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0))
      (fun _ ↦ xStar) T :=
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (hf_min _)
  have hdiff_le : Optimization.dynamicRegret (fun _ ↦ f)
      (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ lam))
      (fun _ ↦ xStar) T -
      Optimization.dynamicRegret (fun _ ↦ f)
        (tdmdTrajectory (uniformSimplex 2) g₀ (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0))
        (fun _ ↦ xStar) T ≤ 2 * (T : ℝ) := by linarith
  have hsq_gt : 2 / c < lam ^ 2 := by
    have hsqrt_nn : 0 ≤ Real.sqrt (2 / c) := Real.sqrt_nonneg _
    have hlt := sq_lt_sq' (by linarith) hlam
    rwa [Real.sq_sqrt (by positivity)] at hlt
  have hcoeff : 2 < c * lam ^ 2 := (div_lt_iff₀' hc).mp hsq_gt
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquad_gt : 2 * (T : ℝ) < c * lam ^ 2 * (T : ℝ) :=
    mul_lt_mul_of_pos_right hcoeff hT_pos
  exact ⟨hdiff_le, hquad_gt, hdiff_le.trans_lt hquad_gt⟩

/-! ### Gaussian KL path-length constant and pre-switch log-odds growth -/

/-- Counterexample 4 (`main.tex:1028`): for unit-variance 1D Gaussians `D_0 = 𝒩(0, 1)` and
`D_1 = 𝒩(1, 1)`, `klDrift D 0 = 1 / 2` and `klDriftPathLength D 2 = √((1 / 2) / 2) = 1 / 2`
(rather than `1 / √2`), confirming the exact `2 C` constant in
`gaussian_klPathLength_dominates_variation`. -/
theorem erratum_gaussian_path_length_factor :
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.equiv (Fin 1) ℝ |>.symm fun _ ↦ 1
    let μ : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then 0 else v
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    klDriftPathLength (fun t ↦ multivariateGaussian (μ t) S) 2 = 1 / 2 :=
  gaussShiftSeq_pathLength_two

/-- Pre-switch log-odds witness: starting at `uniformSimplex 2` under
constant loss `g = ![0, 1]` and zero stress `σ = ![0, 0]`, running `τ` steps of `tdmdTrajectory`
gives `twoExpertLogOdds (x τ) = -(τ * η)` (`|twoExpertLogOdds (x τ)| = τ * η`). For fixed
`(η, lam)` independent of `T`, taking `τ > 1 + 2 * lam` violates `L₀ ≤ η * (1 + 2 * lam)`, and
`|L₀| / (η * (1 + 2 * lam)) = τ / (1 + 2 * lam)` grows unboundedly with `τ`. -/
theorem tdmd_preswitch_log_odds_growth_witness
    {η lam : ℝ} (hη : 0 < η) (hlam : 0 ≤ lam) :
    let x := tdmdTrajectory (uniformSimplex 2) (fun _ ↦ ![0, 1]) (fun _ _ ↦ 0)
      (fun _ ↦ η) (fun _ ↦ 0)
    (∀ τ : ℕ, twoExpertLogOdds (x τ) = -((τ : ℝ) * η) ∧
      |twoExpertLogOdds (x τ)| = (τ : ℝ) * η) ∧
    (∀ τ : ℕ, 1 + 2 * lam < (τ : ℝ) → η * (1 + 2 * lam) < |twoExpertLogOdds (x τ)|) ∧
    (∀ τ : ℕ, |twoExpertLogOdds (x τ)| / (η * (1 + 2 * lam)) = (τ : ℝ) / (1 + 2 * lam)) ∧
    (∀ M : ℝ, ∃ τ : ℕ, M < |twoExpertLogOdds (x τ)| / (η * (1 + 2 * lam))) := by
  dsimp only
  have hlog : ∀ τ : ℕ,
      twoExpertLogOdds (tdmdTrajectory (uniformSimplex 2) (fun _ ↦ ![0, 1]) (fun _ _ ↦ 0)
        (fun _ ↦ η) (fun _ ↦ 0) τ) = -((τ : ℝ) * η) := fun τ ↦ by
    induction τ with
    | zero =>
      rw [tdmdTrajectory_zero, twoExpertLogOdds_def]
      simp [uniformSimplex_weights_apply]
    | succ τ ih =>
      rw [tdmdTrajectory_succ, tdmdStep_two_expert_log_odds
        (tdmdTrajectory_weights_pos (uniformSimplex_weights_pos 2) _ _ _ _ τ), ih]
      push_cast; simp only [sub_self, mul_zero, add_zero, zero_sub]; ring
  have habs : ∀ τ : ℕ,
      |twoExpertLogOdds (tdmdTrajectory (uniformSimplex 2) (fun _ ↦ ![0, 1]) (fun _ _ ↦ 0)
        (fun _ ↦ η) (fun _ ↦ 0) τ)| = (τ : ℝ) * η := fun τ ↦ by
    rw [hlog τ, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg τ) hη.le)]
  have hden_pos : 0 < 1 + 2 * lam := by linarith
  refine ⟨fun τ ↦ ⟨hlog τ, habs τ⟩, fun τ hτ ↦ ?_, fun τ ↦ ?_, fun M ↦ ?_⟩
  · rw [habs τ, mul_comm (τ : ℝ) η]
    exact mul_lt_mul_of_pos_left hτ hη
  · rw [habs τ, mul_comm (τ : ℝ) η, mul_div_mul_left _ _ hη.ne']
  · obtain ⟨τ, hτ⟩ := exists_nat_gt (M * (1 + 2 * lam))
    refine ⟨τ, ?_⟩
    rw [habs τ, mul_comm (τ : ℝ) η, mul_div_mul_left _ _ hη.ne', lt_div_iff₀ hden_pos]
    exact hτ

/-! ### Non-vacuity witnesses on concrete intended-domain objects -/

/-- Non-vacuity witness: concrete evaluation of `tdmdStep` and `existsUnique_tdmdStep_minimizer`
on `uniformSimplex 2` with linear loss `g = ![0, 1]`, stress `σ = ![-1, 1]`, `η = 1`, `lam = 1`,
verifying that `tdmdStep` strictly improves the expected loss under expert `0` and satisfies
unique variational optimality. -/
theorem nonvacuity_tdmd_step_two_experts :
    let x₀ : StdSimplex ℝ (Fin 2) := uniformSimplex 2
    let g : Fin 2 → ℝ := ![0, 1]
    let σ : Fin 2 → ℝ := ![-1, 1]
    let x₁ : StdSimplex ℝ (Fin 2) := tdmdStep x₀ g σ 1 1
    twoExpertLogOdds x₁ = -3 ∧ x₁.weights 1 < x₀.weights 1 ∧
    ∃! q : StdSimplex ℝ (Fin 2), IsMinOn (tiltedPosteriorObj x₀ g σ 1 1) Set.univ q := by
  have hlog : twoExpertLogOdds (tdmdStep (uniformSimplex 2) ![0, 1] ![-1, 1] 1 1) = -3 := by
    rw [tdmdStep_two_expert_log_odds (uniformSimplex_weights_pos 2)]
    simp [twoExpertLogOdds_def, uniformSimplex_weights_apply]; ring
  refine ⟨hlog, ?_, existsUnique_tdmdStep_minimizer (uniformSimplex_weights_pos 2) ![0, 1] ![-1, 1]
    zero_lt_one 1⟩
  rw [tdmdStep_weights_apply, uniformSimplex_weights_apply]
  simp only [Nat.cast_ofNat, tdmdPartition_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, uniformSimplex_weights_apply]
  have hexp_lt : Real.exp (-(1 * (1 + 1 * 1))) < Real.exp (-(1 * (0 + 1 * (-1)))) :=
    Real.exp_lt_exp.mpr (by norm_num)
  rw [div_lt_iff₀ (by positivity)]; ring_nf at hexp_lt ⊢
  linarith [Real.exp_pos (-(1 : ℝ)), Real.exp_pos (1 : ℝ)]

/-- Non-vacuity witness: concrete evaluation of `fragility` and `beliefBandwidth` on
`StdSimplex ℝ (Fin 2)` with `D = Measure.dirac 0` and loss `ell x z = x.weights 1`, verifying
`fragility ell Set.univ ε (StdSimplex.single 0) D = 0` for all `ε ≥ 0` and
`beliefBandwidth ell Set.univ (1 / 2) (StdSimplex.single 0) D = ⊤`. -/
theorem nonvacuity_fragility_and_bandwidth :
    let ell : StdSimplex ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ x.weights 1
    let D : Measure ℝ := Measure.dirac 0
    fragility ell Set.univ 1 (StdSimplex.single 0) D = 0 ∧
    beliefBandwidth ell Set.univ (1 / 2) (StdSimplex.single 0) D = ⊤ := by
  dsimp only
  let ell : StdSimplex ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ x.weights 1
  have hfrag_all : ∀ ε : ℝ,
      fragility ell Set.univ ε (StdSimplex.single 0) (Measure.dirac 0) = 0 := fun ε ↦ by
    have h_er_zero : ∀ (D' : Measure ℝ) [IsProbabilityMeasure D'],
        excessRisk ell Set.univ D' (StdSimplex.single 0) = 0 := fun D' _ ↦ by
      have hexp_eq : ∀ x : StdSimplex ℝ (Fin 2), expectedLoss ell D' x = x.weights 1 :=
        fun x ↦ by simp [ell, expectedLoss_def]
      have hinf_eq : sInf (expectedLoss ell D' '' Set.univ) = 0 := by
        refine le_antisymm
          (csInf_le ⟨0, fun _ ⟨u, _, h⟩ ↦ h ▸ (hexp_eq u).symm ▸ u.weights_nonneg 1⟩
            ⟨StdSimplex.single 0, Set.mem_univ _,
              by rw [hexp_eq]; simp [StdSimplex.weights_single]⟩)
          (le_csInf ⟨0, ⟨StdSimplex.single 0, Set.mem_univ _,
            by rw [hexp_eq]; simp [StdSimplex.weights_single]⟩⟩
            fun _ ⟨u, _, h⟩ ↦ h ▸ (hexp_eq u).symm ▸ u.weights_nonneg 1)
      change expectedLoss ell D' (StdSimplex.single 0) - sInf (expectedLoss ell D' '' Set.univ) = 0
      rw [hexp_eq, hinf_eq]; simp [StdSimplex.weights_single]
    refine le_antisymm
      (csSup_le ⟨0, Measure.dirac 0, inferInstance, by simp, (h_er_zero (Measure.dirac 0)).symm⟩
        fun r ⟨D', _, _, h⟩ ↦ h ▸ (h_er_zero D').le)
      (le_csSup ⟨0, fun r ⟨D', _, _, h⟩ ↦ h ▸ (h_er_zero D').le⟩
        ⟨Measure.dirac 0, inferInstance, by simp, (h_er_zero (Measure.dirac 0)).symm⟩)
  refine ⟨hfrag_all 1, ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_⟩
  simpa using ofReal_le_beliefBandwidth (ell := ell) (X := Set.univ) (δ := 1 / 2)
    (ε₀ := (r : ℝ)) (x := StdSimplex.single 0) (D := Measure.dirac 0)
    fun ε _ _ ↦ by rw [hfrag_all ε]; norm_num

/-- Non-vacuity witness: concrete joint instantiation of `IsStronglyConvexRisk` and
`fragilityIndex_ge_of_beliefBandwidth` on the `2`-simplex with
`T = 4`, `α = 2`, `δ = 1`, `μ = 1`, `ε_δ = 1`, `c = 1`, quadratic risk
`ell x _ = (1 / 2) * (max 0 (min 1 (x 0)) - 1 / 2)^2`, and midpoint learner `A _ _ =
  ![1 / 2, 1 / 2]`. -/
theorem nonvacuity_prop_bandwidth_to_fi :
    let X : Set (Fin 2 → ℝ) :=
      Set.range (fun p : StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))
    let ell : (Fin 2 → ℝ) → ℝ → ℝ :=
      fun x _ ↦ (1 / 2 : ℝ) * (max 0 (min 1 (x 0)) - 1 / 2) ^ 2
    let A : (ℕ → (Fin 2 → ℝ) → ℝ) → ℕ → (Fin 2 → ℝ) := fun _ _ ↦ ![1 / 2, 1 / 2]
    IsStronglyConvexRisk ell X 1 ∧
    (∀ (D : ℕ → Measure ℝ), (∀ t, IsProbabilityMeasure (D t)) →
      ∀ t < 4, ENNReal.ofReal 1 ≤
        beliefBandwidth ell X 1 (A (fun s ↦ expectedLoss ell (D s)) t) (D t)) ∧
    (1 : ℝ) ≤ 2 / Real.sqrt (4 : ℝ) ∧
    (∀ (D : ℕ → Measure ℝ) (_ : ∀ t, IsProbabilityMeasure (D t))
      (xStar : ℕ → Fin 2 → ℝ) (_ : ∀ t < 4, xStar t ∈ X)
      (_ : ∀ t < 4, IsMinOn (expectedLoss ell (D t)) X (xStar t)) (t : ℕ), t < 4 →
      dist (A (fun s ↦ expectedLoss ell (D s)) t) (xStar t) ^ 2 ≤ (2 / 1) * 1) ∧
    ENNReal.ofReal (1 * Real.sqrt (4 : ℝ)) ≤ fragilityIndex ell X A 2 4 := by
  dsimp only
  let X : Set (Fin 2 → ℝ) :=
    Set.range (fun p : StdSimplex ℝ (Fin 2) ↦ (p.weights : Fin 2 → ℝ))
  let ell : (Fin 2 → ℝ) → ℝ → ℝ :=
    fun x _ ↦ (1 / 2 : ℝ) * (max 0 (min 1 (x 0)) - 1 / 2) ^ 2
  let A : (ℕ → (Fin 2 → ℝ) → ℝ) → ℕ → (Fin 2 → ℝ) := fun _ _ ↦ ![1 / 2, 1 / 2]
  have hell_meas : ∀ x, Measurable (ell x) := fun _ ↦ measurable_const
  have hell_mem : ∀ x z, ell x z ∈ Icc (0 : ℝ) 1 := fun x _ ↦ by
    have h0 : 0 ≤ max (0 : ℝ) (min 1 (x 0)) := le_max_left _ _
    have h1 : max (0 : ℝ) (min 1 (x 0)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    dsimp [ell]
    constructor <;> nlinarith [sq_nonneg (max (0 : ℝ) (min 1 (x 0)) - 1 / 2)]
  have hmid_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ X := by
    refine ⟨uniformSimplex 2, ?_⟩
    ext i; fin_cases i <;> simp [uniformSimplex_weights_apply]
  have hX : X.Nonempty := ⟨![1 / 2, 1 / 2], hmid_mem⟩
  have hexp_val : ∀ (D' : Measure ℝ) [IsProbabilityMeasure D'] (x : Fin 2 → ℝ),
      expectedLoss ell D' x = (1 / 2 : ℝ) * (max 0 (min 1 (x 0)) - 1 / 2) ^ 2 := by
    intro D' _ x; simp [expectedLoss_def, ell]
  have hmem_X_eq : ∀ {x : Fin 2 → ℝ}, x ∈ X →
      0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 0 + x 1 = 1 ∧ max 0 (min 1 (x 0)) = x 0 := by
    rintro x ⟨p, rfl⟩
    refine ⟨p.weights_nonneg 0, p.weights_apply_le_one 0, by simp, ?_⟩
    rw [min_eq_right (p.weights_apply_le_one 0), max_eq_right (p.weights_nonneg 0)]
  have hsc : IsStronglyConvexRisk ell X 1 := by
    refine ⟨zero_lt_one, fun D' _ x xStar hx hxStar hmin ↦ ?_⟩
    obtain ⟨_, _, hsum_x, hcl_x⟩ := hmem_X_eq hx
    obtain ⟨_, _, hsum_s, hcl_s⟩ := hmem_X_eq hxStar
    have hmin_mid : expectedLoss ell D' xStar ≤ expectedLoss ell D' ![1 / 2, 1 / 2] :=
      hmin hmid_mem
    rw [hexp_val D' xStar, hexp_val D' (![1 / 2, 1 / 2]), hcl_s] at hmin_mid
    have hs0 : xStar 0 = 1 / 2 := by
      have hmid0 : max (0 : ℝ) (min 1 ((![1 / 2, 1 / 2] : Fin 2 → ℝ) 0)) = 1 / 2 := by norm_num
      rw [hmid0] at hmin_mid
      have hsq : (xStar 0 - 1 / 2) ^ 2 ≤ 0 := by linarith
      have hsq0 : xStar 0 - 1 / 2 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      linarith
    have hdist : dist x xStar ≤ |x 0 - xStar 0| :=
      (dist_pi_le_iff (abs_nonneg _)).mpr fun i ↦ by
        fin_cases i
        · exact le_rfl
        · change |x 1 - xStar 1| ≤ |x 0 - xStar 0|
          rw [show x 1 - xStar 1 = -(x 0 - xStar 0) by linarith, abs_neg]
    have hdist_sq : dist x xStar ^ 2 ≤ (x 0 - xStar 0) ^ 2 :=
      (pow_le_pow_left₀ dist_nonneg hdist 2).trans_eq (sq_abs _)
    rw [hexp_val D' x, hexp_val D' xStar, hcl_x, hcl_s, hs0]
    nlinarith
  have hbw : ∀ (D : ℕ → Measure ℝ), (∀ t, IsProbabilityMeasure (D t)) →
      ∀ t < 4, ENNReal.ofReal 1 ≤
        beliefBandwidth ell X 1 (A (fun s ↦ expectedLoss ell (D s)) t) (D t) := by
    intro D hD t _
    refine ofReal_le_beliefBandwidth fun ε _ _ ↦ ?_
    have h_er_zero : ∀ (D' : Measure ℝ) [IsProbabilityMeasure D'],
        excessRisk ell X D' (![1 / 2, 1 / 2]) = 0 := fun D' _ ↦ by
      have hexp_mid : expectedLoss ell D' (![1 / 2, 1 / 2]) = 0 := by
        rw [hexp_val D']; norm_num
      have hinf_eq : sInf (expectedLoss ell D' '' X) = 0 := by
        refine le_antisymm
          (csInf_le ⟨0, fun _ ⟨u, _, h⟩ ↦ h ▸ (hexp_val D' u).symm ▸ by positivity⟩
            ⟨![1 / 2, 1 / 2], hmid_mem, hexp_mid⟩)
          (le_csInf ⟨0, ⟨![1 / 2, 1 / 2], hmid_mem, hexp_mid⟩⟩
            fun _ ⟨u, _, h⟩ ↦ h ▸ (hexp_val D' u).symm ▸ by positivity)
      change expectedLoss ell D' (![1 / 2, 1 / 2]) - sInf (expectedLoss ell D' '' X) = 0
      rw [hexp_mid, hinf_eq, sub_zero]
    refine csSup_le ⟨0, D t, hD t, by simp, (h_er_zero (D t)).symm⟩ ?_
    rintro r ⟨D', hD', _, rfl⟩
    exact ((h_er_zero D').le).trans zero_le_one
  have hδ_le : (1 : ℝ) ≤ 2 / Real.sqrt (4 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  obtain ⟨hdist_res, hfi_res⟩ := fragilityIndex_ge_of_beliefBandwidth hell_meas hell_mem hX
    (T := 4) (by norm_num) (fun _ _ _ _ ↦ hmid_mem) hsc (α := 2) (δ := 1) (ε_δ := 1) (c := 1)
    zero_lt_one zero_le_one hbw hδ_le
  exact ⟨hsc, hbw, hδ_le, hdist_res, hfi_res⟩

/-- Non-vacuity witness: joint satisfiability of `W ∈ doublyStochastic ℝ (Fin 2)`,
`HasSpectralGap`, and `IsTdOnsStep` on concrete finite-dimensional objects (`2`-agent
complete-graph gossip matrix `W = !![1 / 2, 1 / 2; 1 / 2, 1 / 2]` with spectral gap `γ = 1`
and Euclidean ONS step). -/
theorem nonvacuity_gossip_and_ons_step :
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    W ∈ doublyStochastic ℝ (Fin 2) ∧ HasSpectralGap W 1 ∧
    IsTdOnsStep (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (uniformSimplex 2) (uniformSimplex 2) (fun _ ↦ 0) (fun _ ↦ 0) 1 0 := by
  refine ⟨mem_doublyStochastic.mpr ⟨?_, ?_, ?_⟩, ⟨zero_lt_one, le_rfl, ?_⟩, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  · ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct] <;> norm_num
  · intro v hv
    rw [Fin.sum_univ_two] at hv
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h0 : (1 / 2 : ℝ) * v 0 + (1 / 2 : ℝ) * v 1 = 0 := by linarith
    rw [h0]; norm_num
  · intro q
    simp only [zero_add, mul_zero, sub_self]
    have hz : (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ (0 : ℝ)) = 0 := by ext i; simp
    rw [hz, inner_zero_left]
    have hw := posDef_inner_nonneg (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ q.weights i - (uniformSimplex 2).weights i))
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add]
    exact mul_nonneg (by positivity) hw

/-- Non-vacuity witness: concrete joint instantiation of `trust_decayed_ons_regret` and
`bandit_tdmd_regret` on `d = 2, T = 2` with
non-zero Gaussian KL drift `D`, non-zero gradient `g = ![0, 1]`, non-zero asymmetric stress
`σ = ![-1, 1]`, `κ = 1`, `B = 1`, `PosDef` preconditioner `onsDesignMatrix 1 (1 / 2) g 0`, and
normalized `banditHistPMF`. -/
theorem nonvacuity_ons_and_bandit_tdmd :
    let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
    let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun _ x ↦ x.weights 1
    let g : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let σ : ℕ → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
    let x : ℕ → StdSimplex ℝ (Fin 2) := fun _ ↦ StdSimplex.single 0
    let xStar : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else 1 * Real.sqrt (klDrift D (s - 1))
    let γ : ℝ := 1 / 2
    let η_b : ℝ := Real.sqrt (Real.log (2 : ℝ) / ((2 : ℝ) * (2 : ℝ)))
    let P := banditHistPMF g σ (γ := γ) (by norm_num) (by norm_num) η_b lam
    let xb := banditAction g σ (γ := γ) (by norm_num) (by norm_num) η_b lam
    (onsDesignMatrix 1 (1 / 2) g 0).PosDef ∧
    (∀ t : ℕ, IsTdOnsStep (onsDesignMatrix 1 (1 / 2) g t) (x t) (x (t + 1)) (g t) (σ t) 1
      (lam t)) ∧
    Optimization.dynamicRegret f x (fun _ ↦ xStar) 2 ≤ 1 / 1 +
      ((2 : ℝ) / (1 / 2 : ℝ)) * Real.log (1 + (2 : ℝ) * 1 * (1 / 2) * 1 ^ 2 / ((2 : ℝ) * 1)) +
      (1 * (2 : ℝ) / 1) * 1 ^ 2 * 1 ^ 2 * (∑ t ∈ Finset.range (2 - 1), klDrift D t) +
      2 * 1 * 1 * (∑ t ∈ Finset.range (2 - 1), Real.sqrt (klDrift D t)) ∧
    (∑ ω : Fin 2 → Fin 2, (P 2 ω).toReal) = 1 ∧
    klDriftPathLength D 2 ≤ 1 * Real.sqrt (2 : ℝ) ∧
    (∑ t ∈ Finset.range 2, ∑ ω : Fin t → Fin 2, (P t ω).toReal *
        ∑ i : Fin 2, g t i * ((xb t ω).weights i - xStar.weights i)) ≤
      4 * (2 : ℝ) * Real.sqrt (2 : ℝ) +
        2 * 1 * 1 * (∑ t ∈ Finset.range (2 - 1), Real.sqrt (klDrift D t)) := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
  let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun _ x ↦ x.weights 1
  let g : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let σ : ℕ → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
  let x : ℕ → StdSimplex ℝ (Fin 2) := fun _ ↦ StdSimplex.single 0
  let xStar : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else 1 * Real.sqrt (klDrift D (s - 1))
  let γ : ℝ := 1 / 2
  let η_b : ℝ := Real.sqrt (Real.log (2 : ℝ) / ((2 : ℝ) * (2 : ℝ)))
  have hH0 : (onsDesignMatrix 1 (1 / 2) g 0).PosDef :=
    onsDesignMatrix_posDef zero_lt_one (by norm_num) g 0
  have hons : ∀ t : ℕ, IsTdOnsStep (onsDesignMatrix 1 (1 / 2) g t) (x t) (x (t + 1)) (g t) (σ t) 1
      (lam t) := fun t q ↦ by
    have hlam_nn : 0 ≤ lam t := by
      dsimp [lam]; split_ifs
      · exact le_rfl
      · exact mul_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hlin : (∑ i : Fin 2, (g t i + lam t * σ t i) * (x (t + 1)).weights i) ≤
        ∑ i : Fin 2, (g t i + lam t * σ t i) * q.weights i := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have htot : q.weights 0 + q.weights 1 = 1 := by simp
      simp only [x, StdSimplex.weights_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), g, σ,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      rw [show q.weights 0 = 1 - q.weights 1 by linarith]
      nlinarith [mul_nonneg hlam_nn (q.weights_nonneg 1), q.weights_nonneg 1]
    have hH_pos : (onsDesignMatrix 1 (1 / 2) g t).PosDef :=
      onsDesignMatrix_posDef zero_lt_one (by norm_num) g t
    have hq_nn := posDef_inner_nonneg hH_pos
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ q.weights i - (x t).weights i))
    have hz : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
        (fun i ↦ (x (t + 1)).weights i - (x t).weights i)) = 0 := by ext i; simp [x]
    have h0_in : inner ℝ ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i ↦ (x (t + 1)).weights i - (x t).weights i))
        ((onsDesignMatrix 1 (1 / 2) g t).toEuclideanLin ((EuclideanSpace.equiv (Fin 2) ℝ).symm
          (fun i ↦ (x (t + 1)).weights i - (x t).weights i))) = 0 := by rw [hz, inner_zero_left]
    rw [h0_in]; nlinarith
  have hσ_b : ∀ t i, |σ t i| ≤ (1 : ℝ) := fun _ i ↦ by fin_cases i <;> simp [σ]
  have hons_reg := trust_decayed_ons_regret (T := 2) (by norm_num) D f x xStar g σ
    (α := 1) (η := 1) (β := 1 / 2) (G_2 := 1) (B := 1) (κ := 1)
    zero_lt_one zero_lt_one (by norm_num) zero_le_one zero_le_one
    (fun _ _ ↦ by simp [g, Fin.sum_univ_two]) hσ_b (fun _ ↦ by simp [f, x, xStar, g])
    (fun t ↦ by rw [one_mul]; exact hons t)
  have hγ_rate : γ ≤ Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ) / (2 : ℝ)) := by
    have hexp_inv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp (by simpa using hexp_inv)
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 :=
      (Real.log_exp (1 / 2 : ℝ)).symm.le.trans (Real.log_le_log (Real.exp_pos _) hexp_le)
    rw [show (2 : ℝ) * Real.log (2 : ℝ) / (2 : ℝ) = Real.log 2 by ring,
      show γ = Real.sqrt ((1 / 2 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbandit_reg := bandit_tdmd_regret (d := 2) (by norm_num) (T := 2) (by norm_num)
    D g σ (fun _ i ↦ by fin_cases i <;> simp [g]) (B := 1) (κ := 1) (γ := γ)
    zero_le_one zero_le_one (by norm_num) le_rfl hγ_rate hσ_b xStar
  exact ⟨hH0, hons, hons_reg,
    sum_banditHistPMF_toReal_eq_one g σ (by norm_num) (by norm_num) η_b lam 2,
    gaussShiftSeq_pathLength_le_sqrt2, hbandit_reg⟩

/-- Non-vacuity witness: concrete joint instantiation of
`trust_decayed_ons_stronglyConvex_regret` (`T = 2`, quadratic `f_t(x) = (x_0 - 1/2)^2 +
(x_1 - 1/2)^2`, `μ = 1`, `x_0 = single 0`, `x_1 = uniformSimplex 2`) and
`plugin_drift_estimation_static_regret` (`d = 2, T = 2`, non-zero Gaussian KL drift `D` and
plug-in error `ξ`). -/
theorem nonvacuity_ons_stronglyConvex_and_plugin :
    let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
    let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ :=
      fun _ x ↦ (x.weights 0 - 1 / 2) ^ 2 + (x.weights 1 - 1 / 2) ^ 2
    let x : ℕ → StdSimplex ℝ (Fin 2) :=
      fun t ↦ if t = 0 then StdSimplex.single 0 else uniformSimplex 2
    let xStar : StdSimplex ℝ (Fin 2) := uniformSimplex 2
    let g : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((x t).weights i - 1 / 2)
    let σ : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let f_p : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun _ x ↦ x.weights 1
    let g_p : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
    let σ_p : ℕ → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
    let u : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    let epsHat : ℕ → ℝ := fun t ↦ if t = 0 then 1 / 4 else 0
    let ξ : ℕ → ℝ := fun t ↦ if t = 0 then 1 / 4 else 0
    (∀ t : ℕ, IsTdOnsStep ((1 + 1 * 1 * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (x t) (x (t + 1)) (g t) (σ t) 1 (if t = 0 then 0 else 1 * Real.sqrt (klDrift D (t - 1)))) ∧
    Optimization.dynamicRegret f x (fun _ ↦ xStar) 2 ≤
      1 / 1 + (2 ^ 2 / 1) * (1 + Real.log (2 : ℝ)) +
      ((2 : ℝ) / 1) * 1 ^ 2 * 1 ^ 2 * (∑ t ∈ Finset.range (2 - 1), klDrift D t) +
      2 * 1 * 1 * (∑ t ∈ Finset.range (2 - 1), Real.sqrt (klDrift D t)) ∧
    (∀ t : ℕ, |Real.sqrt (klDrift D t) - Real.sqrt (epsHat t)| ≤ ξ t) ∧
    Optimization.dynamicRegret f_p
      (tdmdTrajectory (uniformSimplex 2) g_p σ_p
        (fun _ ↦ 1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)))
        (fun s ↦ if s = 0 then 0 else 1 * Real.sqrt (epsHat (s - 1)))) (fun _ ↦ u) 2 ≤
      (1 / 1 + 1 * 1 ^ 2) * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ)) +
        2 * 1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)) * 1 ^ 2 * 1 ^ 2 *
          (∑ t ∈ Finset.range (2 - 1), klDrift D t) +
        2 * 1 * 1 * (∑ t ∈ Finset.range (2 - 1), Real.sqrt (klDrift D t)) +
        2 * 1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)) * 1 ^ 2 * 1 ^ 2 *
          (∑ t ∈ Finset.range (2 - 1), (ξ t) ^ 2) +
        2 * 1 * 1 * (∑ t ∈ Finset.range (2 - 1), ξ t) := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
  let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ :=
    fun _ x ↦ (x.weights 0 - 1 / 2) ^ 2 + (x.weights 1 - 1 / 2) ^ 2
  let x : ℕ → StdSimplex ℝ (Fin 2) :=
    fun t ↦ if t = 0 then StdSimplex.single 0 else uniformSimplex 2
  let xStar : StdSimplex ℝ (Fin 2) := uniformSimplex 2
  let g : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((x t).weights i - 1 / 2)
  let σ : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  let f_p : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun _ x ↦ x.weights 1
  let g_p : ℕ → Fin 2 → ℝ := fun _ ↦ ![0, 1]
  let σ_p : ℕ → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
  let u : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
  let epsHat : ℕ → ℝ := fun t ↦ if t = 0 then 1 / 4 else 0
  let ξ : ℕ → ℝ := fun t ↦ if t = 0 then 1 / 4 else 0
  have hons : ∀ t : ℕ,
      IsTdOnsStep ((1 + 1 * 1 * ((t : ℝ) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (x t) (x (t + 1)) (g t) (σ t) 1
        (if t = 0 then 0 else 1 * Real.sqrt (klDrift D (t - 1))) := fun t q ↦ by
    rw [smul_one_inner_fin2, smul_one_inner_fin2]
    have hq_tot : q.weights 0 + q.weights 1 = 1 := by simp
    rcases t with _ | t
    · simp only [x, ↓reduceIte, one_ne_zero, g, σ, Fin.sum_univ_two,
        uniformSimplex_weights_apply, StdSimplex.weights_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), Nat.cast_zero, zero_add,
        mul_one, zero_mul, add_zero]
      rw [show q.weights 0 = 1 - q.weights 1 by linarith]
      nlinarith [sq_nonneg (q.weights 1 - 1 / 2)]
    · have hne1 : t + 1 ≠ 0 := Nat.succ_ne_zero t
      have hne2 : t + 1 + 1 ≠ 0 := Nat.succ_ne_zero (t + 1)
      simp only [x, ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne2), g, σ, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, uniformSimplex_weights_apply,
        Nat.cast_ofNat, sub_self]
      have h_lin : 1 * ((2 * 0 + 1 * √(klDrift D (t + 1 - 1)) * 1) * (1 / 2) +
            (2 * 0 + 1 * √(klDrift D (t + 1 - 1)) * 1) * (1 / 2)) =
          1 * ((2 * 0 + 1 * √(klDrift D (t + 1 - 1)) * 1) * q.weights 0 +
            (2 * 0 + 1 * √(klDrift D (t + 1 - 1)) * 1) * q.weights 1) := by
        calc 1 * ((2 * 0 + 1 * √(klDrift D (t + 1 - 1)) * 1) * (1 / 2) +
              (2 * 0 + 1 * √(klDrift D (t + 1 - 1)) * 1) * (1 / 2))
            = √(klDrift D (t + 1 - 1)) := by ring
          _ = √(klDrift D (t + 1 - 1)) * (q.weights 0 + q.weights 1) := by rw [hq_tot, mul_one]
          _ = _ := by ring
      have h_quad_nn : 0 ≤ (1 / 2 : ℝ) * ((1 + 1 * 1 * (((t + 1 : ℕ) : ℝ) + 1)) *
          ((q.weights 0 - 1 / 2) ^ 2 + (q.weights 1 - 1 / 2) ^ 2)) := by positivity
      linarith [show (1 / 2 : ℝ) * ((1 + 1 * 1 * (((t + 1 : ℕ) : ℝ) + 1)) *
          ((1 / 2 - 1 / 2 : ℝ) ^ 2 + (1 / 2 - 1 / 2 : ℝ) ^ 2)) = 0 by ring]
  have hstrong : ∀ t : ℕ, f t (x t) - f t xStar ≤
      (∑ i : Fin 2, g t i * ((x t).weights i - xStar.weights i)) -
        (1 / 2 : ℝ) * ∑ i : Fin 2, ((x t).weights i - xStar.weights i) ^ 2 := fun t ↦ by
    dsimp [f, g, xStar]; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    nlinarith [sq_nonneg ((x t).weights 0 - (uniformSimplex 2).weights 0),
      sq_nonneg ((x t).weights 1 - (uniformSimplex 2).weights 1)]
  have hons_sc := trust_decayed_ons_stronglyConvex_regret (T := 2) (by norm_num) D f x xStar g σ
    (α := 1) (η := 1) (μ := 1) (G_2 := 2) (B := 1) (κ := 1)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num) zero_le_one zero_le_one
    (fun t _ ↦ by
      have h0 := (x t).weights_nonneg 0; have h1 := (x t).weights_apply_le_one 0
      have h2 := (x t).weights_nonneg 1; have h3 := (x t).weights_apply_le_one 1
      simp only [g, Fin.sum_univ_two]; nlinarith)
    (fun _ i ↦ by fin_cases i <;> simp [σ]) hstrong hons
  have hplugin_err : ∀ t : ℕ, |Real.sqrt (klDrift D t) - Real.sqrt (epsHat t)| ≤ ξ t := fun t ↦ by
    rcases t with _ | t
    · have hkd : klDrift D 0 = 1 / 2 := gaussShiftSeq_klDrift_zero
      have hsqrt_nn : 0 ≤ Real.sqrt (1 / 2 : ℝ) := Real.sqrt_nonneg _
      have hsqrt_sq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hsqrt_lb : 1 / 2 ≤ Real.sqrt (1 / 2 : ℝ) := by nlinarith
      have hsqrt_ub : Real.sqrt (1 / 2 : ℝ) ≤ 3 / 4 := by nlinarith
      have heps : Real.sqrt (epsHat 0) = 1 / 2 := by
        simp [epsHat, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq]
      rw [hkd, heps]; dsimp [ξ]; rw [abs_of_nonneg (by linarith)]; linarith
    · have hkd : klDrift D (t + 1) = 0 := by
        change klDrift gaussShiftSeq (t + 1) = 0
        simp [klDrift_def, gaussShiftSeq, klDiv_self]
      simp [hkd, epsHat, ξ]
  have hplugin_reg := plugin_drift_estimation_static_regret (d := 2) (by norm_num) (T := 2)
    (by norm_num) D epsHat ξ hplugin_err f_p g_p σ_p u (G := 1) (B := 1) (κ := 1) (c_η := 1)
    zero_le_one zero_le_one zero_lt_one
    (fun _ i ↦ by fin_cases i <;> simp [g_p]) (fun _ i ↦ by fin_cases i <;> simp [σ_p])
    (fun _ ↦ by simp [f_p, g_p, u, StdSimplex.weights_single])
  exact ⟨hons, hons_sc, hplugin_err, hplugin_reg⟩

/-- Non-vacuity witness: concrete non-degenerate instantiation of
`overTilting_stationarity_penalty` on
`f x = (x_0 - 1/2)^2 + (x_1 - 1/2)^2` with `μ = 2, L = 2`, `xStar = uniformSimplex 2`
(`δ = 1 / 2`), `σBar = ![-1, 1]`, `lam = 1 / 2`, tilted minimizer `xStar_lam = (3/4, 1/4)`, and
`IsCalibratedStress` with `a = 1, b = 1, B = 2` under drifting 1D
Gaussian distributions. -/
theorem nonvacuity_stationarity_and_calibrated_stress :
    let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
    let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let f : StdSimplex ℝ (Fin 2) → ℝ :=
      fun x ↦ (x.weights 0 - 1 / 2) ^ 2 + (x.weights 1 - 1 / 2) ^ 2
    let xStar : StdSimplex ℝ (Fin 2) := uniformSimplex 2
    let σBar : Fin 2 → ℝ := ![-1, 1]
    let quadTraj : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
      tdmdStep p (fun i ↦ 2 * (p.weights i - 1 / 2)) σBar (1 / 2) (1 / 2)
    let g : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((quadTraj t).weights i - 1 / 2)
    let g₀ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
    (∀ T : ℕ,
      ((2 * (∑ i : Fin 2, (σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)) ^ 2)) /
          (16 * (2 : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ 2 * (T : ℝ) -
        (Real.log (2 : ℝ) / (1 / 2 : ℝ) + (1 / 2 : ℝ) * (T : ℝ) * (1 + (1 / 2 : ℝ) * 1) ^ 2 +
          (Real.log (2 : ℝ) / (1 / 2 : ℝ) + (1 / 2 : ℝ) * (T : ℝ) * (1 : ℝ) ^ 2)) ≤
        Optimization.dynamicRegret (fun _ ↦ f)
          (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2))
          (fun _ ↦ xStar) T -
          Optimization.dynamicRegret (fun _ ↦ f)
            (tdmdTrajectory (uniformSimplex 2) g₀ (fun _ ↦ σBar) (fun _ ↦ 1 / 2) (fun _ ↦ 0))
            (fun _ ↦ xStar) T) ∧
    IsCalibratedStress D
      (fun t x ↦ if t = 0 then (1 / 4 : ℝ) * x.weights 0 else 0) (fun _ ↦ ![1, 2]) 1 1 2 := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
  let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  refine ⟨fun T ↦ quadOverTilt_penalty_at (1 / 2) (by norm_num) T, ?_⟩
  refine ⟨zero_le_one, zero_le_one, by norm_num, fun _ i ↦ by fin_cases i <;> norm_num, ?_⟩
  intro t x
  have hdot : ∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i * x.weights i =
      x.weights 0 + 2 * x.weights 1 := by simp [Fin.sum_univ_two]
  rcases t with _ | t <;> dsimp only
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero 0)),
      sub_zero, one_mul, hdot, abs_of_nonneg (mul_nonneg (by norm_num) (x.weights_nonneg 0))]
    linarith [x.weights_apply_le_one 0, x.weights_nonneg 0, x.weights_nonneg 1,
      (by simp : x.weights 0 + x.weights 1 = 1), Real.sqrt_nonneg (klDrift D 0 / 2)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero t)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero (t + 1))),
      sub_self, abs_zero, one_mul, hdot]
    linarith [x.weights_nonneg 0, x.weights_nonneg 1, (by simp : x.weights 0 + x.weights 1 = 1),
      Real.sqrt_nonneg (klDrift D (t + 1) / 2)]

/-- Non-vacuity witness: concrete large-horizon `hT_large` instantiation of
`overTilting_stationarity_penalty_sqrtT` with `T = 500000`, `c_η = 1`,
`μ = 2, L = 2, δ = 1 / 2, B = 1, M_perp = 1, G = 1, lam = 1 / 2`, `σBar = ![-1, 1]`, and
`f x = (x_0 - 1/2)^2 + (x_1 - 1/2)^2`. -/
theorem nonvacuity_stationarity_sqrtT :
    let f : StdSimplex ℝ (Fin 2) → ℝ :=
      fun x ↦ (x.weights 0 - 1 / 2) ^ 2 + (x.weights 1 - 1 / 2) ^ 2
    let xStar : StdSimplex ℝ (Fin 2) := uniformSimplex 2
    let σBar : Fin 2 → ℝ := ![-1, 1]
    let η : ℝ := 1 * Real.sqrt (Real.log (2 : ℝ) / (500000 : ℝ))
    let quadTraj : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
      tdmdStep p (fun i ↦ 2 * (p.weights i - 1 / 2)) σBar η (1 / 2)
    let g : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((quadTraj t).weights i - 1 / 2)
    let g₀ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
    (((2 * (∑ i : Fin 2, (σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)) ^ 2)) /
        (16 * (2 : ℝ) ^ 2)) / 2) * (1 / 2 : ℝ) ^ 2 * (500000 : ℝ) ≤
      Optimization.dynamicRegret (fun _ ↦ f)
        (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 1 / 2))
        (fun _ ↦ xStar) 500000 -
        Optimization.dynamicRegret (fun _ ↦ f)
          (tdmdTrajectory (uniformSimplex 2) g₀ (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 0))
          (fun _ ↦ xStar) 500000 := by
  dsimp only
  let σBar : Fin 2 → ℝ := ![-1, 1]
  let η : ℝ := 1 * Real.sqrt (Real.log (2 : ℝ) / (500000 : ℝ))
  let quadTraj : ℕ → StdSimplex ℝ (Fin 2) := Nat.rec (uniformSimplex 2) fun _ p ↦
    tdmdStep p (fun i ↦ 2 * (p.weights i - 1 / 2)) σBar η (1 / 2)
  let g : ℕ → Fin 2 → ℝ := fun t i ↦ 2 * ((quadTraj t).weights i - 1 / 2)
  obtain ⟨hmin, hsmooth, hmin_lam⟩ := quadOverTilt_min_smooth
  have hσ_b : ∀ i : Fin 2, |σBar i| ≤ (1 : ℝ) := fun i ↦ by fin_cases i <;> simp [σBar]
  have hσPerp_b : ∀ i : Fin 2, |σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)| ≤ (1 : ℝ) := fun i ↦ by
    rw [show (∑ j : Fin 2, σBar j) / (2 : ℝ) = 0 by simp [σBar, Fin.sum_univ_two], sub_zero]
    exact hσ_b i
  have hg_b : ∀ t i, |g t i| ≤ (1 : ℝ) := fun t i ↦ by
    have h0 := (quadTraj t).weights_nonneg i; have h1 := (quadTraj t).weights_apply_le_one i
    rw [abs_le]; dsimp [g]; constructor <;> linarith
  have hsubg_lam : ∀ t : ℕ,
      quadLossFn (tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η) (fun _ ↦ 1 / 2)
        t) - quadLossFn quadXStarLam ≤
        ∑ i : Fin 2, g t i *
          ((tdmdTrajectory (uniformSimplex 2) g (fun _ ↦ σBar) (fun _ ↦ η)
            (fun _ ↦ 1 / 2) t).weights i - quadXStarLam.weights i) := fun t ↦ by
    have htraj := quadTraj_eq_tdmdTrajectory σBar η (1 / 2) t
    dsimp [g] at htraj ⊢; rw [htraj, Fin.sum_univ_two]; dsimp only [quadLossFn]
    nlinarith [sq_nonneg ((quadTraj t).weights 0 - quadXStarLam.weights 0),
      sq_nonneg ((quadTraj t).weights 1 - quadXStarLam.weights 1)]
  have hT_large :
      (2 / 1 + 1 * ((1 + (1 / 2 : ℝ) * 1) ^ 2 + (1 : ℝ) ^ 2)) *
          Real.sqrt ((500000 : ℝ) * Real.log (2 : ℝ)) ≤
        (((2 * (∑ i : Fin 2, (σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)) ^ 2)) /
            (16 * (2 : ℝ) ^ 2)) / 2) * (1 / 2 : ℝ) ^ 2 * (500000 : ℝ) := by
    have hlog2 : Real.log (2 : ℝ) ≤ 1 :=
      (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hsqrt_log : Real.sqrt ((500000 : ℝ) * Real.log (2 : ℝ)) ≤ Real.sqrt (500000 : ℝ) :=
      Real.sqrt_le_sqrt (mul_le_of_le_one_right (by norm_num) hlog2)
    have h672 : (672 : ℝ) ≤ Real.sqrt (500000 : ℝ) := by
      rw [show (672 : ℝ) = Real.sqrt ((672 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsum_perp : ∑ i : Fin 2, (σBar i - (∑ j : Fin 2, σBar j) / (2 : ℝ)) ^ 2 = 2 := by
      simp [σBar, Fin.sum_univ_two]; norm_num
    have hsq_500k := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 500000)
    rw [hsum_perp]
    nlinarith
  exact overTilting_stationarity_penalty_sqrtT (by norm_num) quadLossFn
    (fun w ↦ (w.ofLp 0 - 1 / 2) ^ 2 + (w.ofLp 1 - 1 / 2) ^ 2) (fun _ ↦ rfl) (uniformSimplex 2)
    quadXStarLam g (fun _ _ ↦ 0) σBar (μ := 2) (L := 2) (δ := 1 / 2) (B := 1) (M_perp := 1)
    (G := 1) (c_η := 1) (lam := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one (by norm_num) (by norm_num) quadOverTilt_strongConvex hmin hsmooth
    (fun i ↦ by simp [uniformSimplex_weights_apply]) hmin_lam hσ_b hσPerp_b
    (by simp [σBar, Fin.sum_univ_two]) hg_b (fun _ _ ↦ by simp) hsubg_lam
    (fun t ↦ by rw [tdmdTrajectory_zero_at_uniform]; simp) hT_large

/-- Non-vacuity witness: concrete non-degenerate instantiation of `distributed_tdmd_regret` on a
`2`-agent complete-graph gossip network
`W = !![1 / 2, 1 / 2; 1 / 2, 1 / 2]` with spectral gap `γ = 1`, `d = 2` experts, `T = 2` rounds,
heterogeneous agent losses and stresses, and Gaussian KL drift `D`. -/
theorem nonvacuity_distributed_tdmd :
    let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
    let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
    let hW : W ∈ doublyStochastic ℝ (Fin 2) := (nonvacuity_gossip_and_ons_step).1
    let f : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) → ℝ :=
      fun i _ p ↦ if i = 0 then p.weights 1 else (1 / 2 : ℝ) * p.weights 1
    let g : Fin 2 → ℕ → Fin 2 → ℝ := fun i _ ↦ if i = 0 then ![0, 1] else ![0, 1 / 2]
    let σ : Fin 2 → ℕ → Fin 2 → ℝ := fun i _ ↦ if i = 0 then ![-1, 1] else ![1, -1]
    let traj : ℕ → Fin 2 → StdSimplex ℝ (Fin 2) :=
      Nat.rec (fun _ ↦ uniformSimplex 2) fun t prev i ↦
        gossipTdmdStep hW prev (fun j ↦ g j t) (fun j ↦ σ j t)
          (1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)))
          (if t = 0 then 0 else 1 * Real.sqrt (klDrift D (t - 1))) i
    let x : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) := fun i t ↦ traj t i
    let xStar : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    (1 / (2 : ℝ)) * (∑ i : Fin 2, Optimization.dynamicRegret (f i) (x i) (fun _ ↦ xStar) 2) ≤
      (((1 / 1 + 1 * 1 ^ 2) * Real.sqrt (Real.log (2 : ℝ)) +
          2 * 1 * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ)) * 1 ^ 2) / 1) * Real.sqrt (2 : ℝ) +
        1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)) * 1 ^ 2 * 1 ^ 2 *
          (∑ t ∈ Finset.range (2 - 1), klDrift D t) +
        (2 * Real.sqrt 2 * (1 + 1 * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ)) * 1 / 1) * 1 * 1) *
          klDriftPathLength D 2 := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
  let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let W : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  have hW : W ∈ doublyStochastic ℝ (Fin 2) := (nonvacuity_gossip_and_ons_step).1
  have hgap : HasSpectralGap W 1 := (nonvacuity_gossip_and_ons_step).2.1
  let f : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) → ℝ :=
    fun i _ p ↦ if i = 0 then p.weights 1 else (1 / 2 : ℝ) * p.weights 1
  let g : Fin 2 → ℕ → Fin 2 → ℝ := fun i _ ↦ if i = 0 then ![0, 1] else ![0, 1 / 2]
  let σ : Fin 2 → ℕ → Fin 2 → ℝ := fun i _ ↦ if i = 0 then ![-1, 1] else ![1, -1]
  let traj : ℕ → Fin 2 → StdSimplex ℝ (Fin 2) :=
    Nat.rec (fun _ ↦ uniformSimplex 2) fun t prev i ↦
      gossipTdmdStep hW prev (fun j ↦ g j t) (fun j ↦ σ j t)
        (1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)))
        (if t = 0 then 0 else 1 * Real.sqrt (klDrift D (t - 1))) i
  exact distributed_tdmd_regret (n := 2) (d := 2) (by norm_num) (by norm_num) (T := 2)
    (by norm_num) D hW hgap f g σ (fun i t ↦ traj t i) (StdSimplex.single 0) (G := 1) (B := 1)
    (κ := 1) (c_η := 1) zero_le_one zero_le_one zero_lt_one
    (fun i _ k ↦ by fin_cases i <;> fin_cases k <;> simp [g]; norm_num)
    (fun i _ k ↦ by fin_cases i <;> fin_cases k <;> simp [σ])
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun i t ↦ by fin_cases i <;> simp [f, g, Fin.sum_univ_two, StdSimplex.weights_single])

/-- Non-vacuity witness: joint unconditional instantiation of `tdmd_static_outlier_regret_le`
(`k = 1`), `tdmd_static_regret_with_stress_variation`, and `oracleFree_geometric_grid`
(`M = 2 ≤ 2^2`, `L_max = 1`) on `d = 2, T = 2` with non-zero Gaussian KL drift `D`, alternating
linear losses `g 0 = ![-1 / 2, 1 / 2]`, `g 1 = ![1 / 2, -1 / 2]`, non-constant stress
`σ 0 = ![-1 / 2, 1 / 2]`, `σ 1 = ![1 / 2, -1 / 2]`, and comparator `u = StdSimplex.single 0`. -/
theorem nonvacuity_outliers_variation_oracleFree :
    let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
    let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let g : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![-1 / 2, 1 / 2] else ![1 / 2, -1 / 2]
    let σ : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![-1 / 2, 1 / 2] else ![1 / 2, -1 / 2]
    let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun t x ↦ ∑ i : Fin 2, g t i * x.weights i
    let u : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
    let η : ℝ := 1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ))
    let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else 1 * Real.sqrt (klDrift D (s - 1))
    let x_traj := tdmdTrajectory (uniformSimplex 2) g σ (fun _ ↦ η) lam
    let x_grid : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) := fun j ↦
      if j = 0 then x_traj else tdmdTrajectory (uniformSimplex 2) g σ (fun _ ↦ η) (fun _ ↦ 0)
    0 < klDrift D 0 ∧
    0 < stressVariation σ 2 ∧
    (∀ t (x : StdSimplex ℝ (Fin 2)), |f t x| ≤ 1) ∧
    outlierRobustRegret 1 2 f x_traj (fun _ ↦ u) ≤
      (1 / 1 + 1 * 1 ^ 2) * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ)) +
        1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)) * 1 ^ 2 * 1 ^ 2 *
          (∑ t ∈ Finset.range (2 - 1), klDrift D t) +
        2 * 1 * 1 * (∑ t ∈ Finset.range (2 - 1), Real.sqrt (klDrift D t)) ∧
    Optimization.dynamicRegret f x_traj (fun _ ↦ u) 2 ≤
      (1 / 1 + 1 * 1 ^ 2 / 2) * Real.sqrt ((2 : ℝ) * Real.log (2 : ℝ)) +
        (1 / 2) * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)) * 1 ^ 2 * 1 ^ 2 *
          (∑ t ∈ Finset.range (2 - 1), klDrift D t) +
        (2 * 1 * 1 + 1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ)) * 1 * 1 * 1) *
          (∑ t ∈ Finset.range (2 - 1), Real.sqrt (klDrift D t)) +
        1 * Real.sqrt (Real.log (2 : ℝ)) * 1 * 1 * Real.sqrt (stressVariation σ 2) *
          Real.sqrt (∑ t ∈ Finset.range (2 - 1), klDrift D t) ∧
    (∑ t ∈ Finset.range 2, (hedgeMasterExpectedLoss f x_grid
        (Real.sqrt (Real.log (2 : ℝ) / ((2 : ℝ) * (1 : ℝ) ^ 2))) t - f t u)) ≤
      Optimization.dynamicRegret f (x_grid 0) (fun _ ↦ u) 2 +
        2 * 1 * Real.sqrt ((2 : ℝ) * (2 : ℝ) * Real.log (2 : ℝ)) := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ 1
  let D : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun t ↦ multivariateGaussian (if t = 0 then 0 else v) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let g : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![-1 / 2, 1 / 2] else ![1 / 2, -1 / 2]
  let σ : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![-1 / 2, 1 / 2] else ![1 / 2, -1 / 2]
  let f : ℕ → StdSimplex ℝ (Fin 2) → ℝ := fun t x ↦ ∑ i : Fin 2, g t i * x.weights i
  let u : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
  let η : ℝ := 1 * Real.sqrt (Real.log (2 : ℝ) / (2 : ℝ))
  let lam : ℕ → ℝ := fun s ↦ if s = 0 then 0 else 1 * Real.sqrt (klDrift D (s - 1))
  let x_traj := tdmdTrajectory (uniformSimplex 2) g σ (fun _ ↦ η) lam
  let x_grid : Fin 2 → ℕ → StdSimplex ℝ (Fin 2) := fun j ↦
    if j = 0 then x_traj else tdmdTrajectory (uniformSimplex 2) g σ (fun _ ↦ η) (fun _ ↦ 0)
  have hkl : 0 < klDrift D 0 := by
    have hval : klDrift D 0 = 1 / 2 := gaussShiftSeq_klDrift_zero
    linarith
  have hvar : 0 < stressVariation σ 2 := by
    change 0 < ∑ t ∈ Finset.range (2 - 1), ∑ i : Fin 2, (σ (t + 1) i - σ t i) ^ 2
    rw [show 2 - 1 = 1 by norm_num, Finset.sum_range_one, Fin.sum_univ_two]
    simp [σ]; norm_num
  have hg_bdd : ∀ t i, |g t i| ≤ (1 : ℝ) := fun t i ↦ by
    by_cases ht : t = 0 <;> fin_cases i <;> simp [g, ht] <;> norm_num
  have hσ_bdd : ∀ t i, |σ t i| ≤ (1 : ℝ) := fun t i ↦ by
    by_cases ht : t = 0 <;> fin_cases i <;> simp [σ, ht] <;> norm_num
  have hg_l2 : ∀ t : ℕ, ∑ i : Fin 2, (g t i) ^ 2 ≤ (1 : ℝ) ^ 2 := fun t ↦ by
    by_cases ht : t = 0 <;> simp [g, ht, Fin.sum_univ_two] <;> norm_num
  have hσ_l2 : ∀ t : ℕ, ∑ i : Fin 2, (σ t i) ^ 2 ≤ (1 : ℝ) ^ 2 := fun t ↦ by
    by_cases ht : t = 0 <;> simp [σ, ht, Fin.sum_univ_two] <;> norm_num
  have hf_bdd : ∀ t (x : StdSimplex ℝ (Fin 2)), |f t x| ≤ (1 : ℝ) := fun t x ↦ by
    dsimp [f]
    have h0 := x.weights_nonneg 0; have h1 := x.weights_nonneg 1
    have htot : x.weights 0 + x.weights 1 = 1 := by simp
    have hg0 : g t 0 = if t = 0 then -1 / 2 else 1 / 2 := by
      by_cases ht : t = 0 <;> simp [g, ht]
    have hg1 : g t 1 = if t = 0 then 1 / 2 else -1 / 2 := by
      by_cases ht : t = 0 <;> simp [g, ht]
    rw [Fin.sum_univ_two, hg0, hg1]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hsubgrad : ∀ t : ℕ, f t (x_traj t) - f t u ≤
      ∑ i : Fin 2, g t i * ((x_traj t).weights i - u.weights i) := fun t ↦ by
    dsimp [f]; rw [← Finset.sum_sub_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h_out := tdmd_static_outlier_regret_le (d := 2) (by norm_num) (k := 1) (T := 2)
    (by norm_num) D f g σ u (G := 1) (B := 1) (κ := 1) (c_η := 1) zero_le_one zero_le_one
    zero_lt_one hg_bdd hσ_bdd hsubgrad
  have h_var := tdmd_static_regret_with_stress_variation (d := 2) (by norm_num) (T := 2)
    (by norm_num) D f g σ u (G := 1) (B := 1) (κ := 1) (c_η := 1) zero_le_one zero_le_one
    zero_le_one zero_lt_one hg_l2 hσ_l2 hsubgrad
  have h_grid := oracleFree_geometric_grid (d := 2) (M := 2) (k := 2) (by norm_num) (T := 2)
    (by norm_num) (by norm_num : ((2 : ℕ) : ℝ) ≤ ((2 : ℕ) : ℝ) ^ 2) f x_grid (fun _ ↦ u)
    (L_max := 1) zero_lt_one (fun t j ↦ hf_bdd t (x_grid j t)) 0
  simp only [Nat.cast_ofNat] at h_grid
  exact ⟨hkl, hvar, hf_bdd, h_out, h_var, h_grid⟩

end Papers.arxiv_2510_15222
