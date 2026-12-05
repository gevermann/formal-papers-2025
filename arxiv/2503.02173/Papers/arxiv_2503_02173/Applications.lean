module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Benjamin Boucher, "From
   Data to Uncertainty Sets: a Machine Learning Approach", arXiv:2503.02173 (v1),
   https://arxiv.org/abs/2503.02173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02173.LossUncertainty
public import Papers.arxiv_2503_02173.GeneralGuarantees
public import Papers.arxiv_2503_02173.TailoredGuarantees
public import PaperLib.Probability.Control.Inventory.Newsvendor
public import PaperLib.Optimization.Conic.StandardQuadratic.Basic
public import PaperLib.Optimization.Combinatorial.ShortestPath

/-!
# Optimization Applications and Non-Degenerate Witnesses (Section 4)

Formalization of the three optimization formulations studied in Section 4
(`\label{sec:computational_experiments}`, `main.tex:586-856`) of Bertsimas and Boucher
(`arXiv:2503.02173v1`), together with non-degenerate domain witnesses for the main probabilistic
violation guarantees:

1. **Newsvendor Problem (`main.tex:598-627`)**: reduction of the discrete-scenario newsvendor cost
   $\sum_{j=1}^k p_j (c x + b [d_j - x]_+ + h [x - d_j]_+)$ to
   `ProbabilityTheory.newsvendorCost`, optimal order quantity via
   `ProbabilityTheory.newsvendorOptLevel`, the paper's parameter instantiation
   $(c, b, h) = (1, 6, 2)$ with critical fractile $5/8$, the one-hot cross-entropy reduction
   `crossEntropyLoss_single_one`, and finite-sample calibration over the one-hot (`Pi.single`) ML
   cross-entropy uncertainty set for general covariate-dependent decisions
   (`newsvendor_kl_robust_violation_guarantee`).
2. **Portfolio Optimization & Tailored Guarantee Witnesses (`main.tex:724-753`)**:
   simplex-constrained portfolio problem over `Optimization.piStdSimplex (Fin n)`, exact SOCP
   robust counterpart over `scaledEllipsoidSet`, a non-degenerate $n = 2$ heteroscedastic witness
   satisfying all hypotheses of `cond_violation_prob_le_exp` (`portfolio_cond_violation_witness`),
   and a genuinely non-constant covariate-dependent witness invoking both
   `strong_violation_guarantee_full` and `strong_violation_guarantee_lln`
   (`strong_violation_guarantee_covariate_witness`).
3. **Shortest Path on a $5 \times 5$ Grid (`main.tex:841-855`)**: directed east/south quiver on
   `Grid5Vertex` with exactly 40 directed edges, path-length invariant $8$ from NW to SE,
   automatic conservativity of arbitrary edge costs, and strong duality via
   `Quiver.IsConservativeWeight.shortest_path_strong_duality`.

## Axioms

All declarations in this file depend only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2503_02173

public section

open scoped MeasureTheory ProbabilityTheory ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set PaperLib

/-! ### Section 4.1: Newsvendor Problem (`main.tex:598-627`) -/

/-- Per-scenario newsvendor cost $c x + b [d - x]_+ + h [x - d]_+$ (`main.tex:607`). -/
@[expose] def newsvendorScenarioCost (c b h x d : ℝ) : ℝ :=
  c * x + b * max (d - x) 0 + h * max (x - d) 0

/-- Definitional unfolding of `newsvendorScenarioCost`. -/
theorem newsvendorScenarioCost_def (c b h x d : ℝ) :
    newsvendorScenarioCost c b h x d = c * x + b * max (d - x) 0 + h * max (x - d) 0 := rfl

/-- Exact reduction of `newsvendorScenarioCost c b h x d` to the standard underage/overage
newsvendor integrand `(h + c) * max (x - d) 0 + (b - c) * max (d - x) 0` shifted by `c * d`. -/
theorem newsvendorScenarioCost_eq_shift (c b h x d : ℝ) :
    newsvendorScenarioCost c b h x d =
      c * d + ((h + c) * max (x - d) 0 + (b - c) * max (d - x) 0) := by
  rw [newsvendorScenarioCost_def]
  rcases le_total x d with hxd | hdx
  · rw [max_eq_left (sub_nonneg.2 hxd), max_eq_right (sub_nonpos.2 hxd)]
    ring
  · rw [max_eq_right (sub_nonpos.2 hdx), max_eq_left (sub_nonneg.2 hdx)]
    ring

/-- Finite discrete demand measure $\sum_{j=1}^k p_j \delta_{d_j}$ on $\mathbb{R}$. -/
@[expose] noncomputable def discreteDemandMeasure {k : ℕ} (p d : Fin k → ℝ) : Measure ℝ :=
  ∑ j : Fin k, ENNReal.ofReal (p j) • Measure.dirac (d j)

private lemma measure_finset_dirac_apply {k : ℕ} (p d : Fin k → ℝ) (s : Finset (Fin k))
    (A : Set ℝ) :
    (∑ j ∈ s, ENNReal.ofReal (p j) • Measure.dirac (d j)) A =
      ∑ j ∈ s, ENNReal.ofReal (p j) * Measure.dirac (d j) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih]

/-- `discreteDemandMeasure p d` is a probability measure whenever `p` is a probability vector. -/
theorem isProbabilityMeasure_discreteDemandMeasure {k : ℕ} {p d : Fin k → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) :
    IsProbabilityMeasure (discreteDemandMeasure p d) := by
  refine ⟨?_⟩
  rw [discreteDemandMeasure, measure_finset_dirac_apply]
  simp only [Measure.dirac_apply_of_mem (mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp_nonneg j), hp_sum, ENNReal.ofReal_one]

private lemma integrable_finset_dirac {k : ℕ} (p d : Fin k → ℝ) (f : ℝ → ℝ)
    (s : Finset (Fin k)) :
    Integrable f (∑ j ∈ s, ENNReal.ofReal (p j) • Measure.dirac (d j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_finset_dirac {k : ℕ} (p d : Fin k → ℝ) (hp_nonneg : ∀ j, 0 ≤ p j)
    (f : ℝ → ℝ) (s : Finset (Fin k)) :
    ∫ x, f x ∂(∑ j ∈ s, ENNReal.ofReal (p j) • Measure.dirac (d j)) =
      ∑ j ∈ s, p j * f (d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (integrable_finset_dirac p d f s),
      integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (hp_nonneg a), ih]

/-- Integrability of `id` under `discreteDemandMeasure p d`. -/
theorem integrable_id_discreteDemandMeasure {k : ℕ} (p d : Fin k → ℝ) :
    Integrable id (discreteDemandMeasure p d) :=
  integrable_finset_dirac p d id Finset.univ

/-- Exact equivalence between the paper's discrete newsvendor objective (`main.tex:607`) and
`ProbabilityTheory.newsvendorCost` on `discreteDemandMeasure p d`. -/
theorem discreteNewsvendorObj_eq_newsvendorCost {k : ℕ} {p d : Fin k → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (c b h x : ℝ) :
    (∑ j : Fin k, p j * newsvendorScenarioCost c b h x (d j)) =
      c * (∑ j : Fin k, p j * d j) +
        ProbabilityTheory.newsvendorCost (discreteDemandMeasure p d) (b - c) (h + c) x := by
  rw [ProbabilityTheory.newsvendorCost_apply, discreteDemandMeasure,
    integral_finset_dirac p d hp_nonneg]
  simp only [newsvendorScenarioCost_eq_shift]
  calc ∑ j : Fin k, p j * (c * d j + ((h + c) * max (x - d j) 0 + (b - c) * max (d j - x) 0))
      = ∑ j : Fin k, (c * (p j * d j) +
          p j * ((h + c) * max (x - d j) 0 + (b - c) * max (d j - x) 0)) := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin k, c * (p j * d j)) +
          ∑ j : Fin k, p j * ((h + c) * max (x - d j) 0 + (b - c) * max (d j - x) 0) :=
        Finset.sum_add_distrib
    _ = c * (∑ j : Fin k, p j * d j) +
          ∑ j : Fin k, p j * ((h + c) * max (x - d j) 0 + (b - c) * max (d j - x) 0) := by
        rw [Finset.mul_sum]

/-- Critical fractile identity $(b - c) / ((b - c) + (h + c)) = (b - c) / (b + h)$ for
$0 < c < b$ and $0 \le h$ (`main.tex:610`). -/
theorem newsvendor_critical_fractile {c b h : ℝ} (hc : 0 < c) (hbc : c < b) (hh : 0 ≤ h) :
    0 < b - c ∧ 0 < h + c ∧ (b - c) / ((b - c) + (h + c)) = (b - c) / (b + h) := by
  refine ⟨sub_pos.2 hbc, by linarith, ?_⟩
  congr 1
  ring

/-- Global optimality of `ProbabilityTheory.newsvendorOptLevel` for the paper's discrete
newsvendor objective (`main.tex:607`). -/
theorem newsvendor_optLevel_minimizes {k : ℕ} {p d : Fin k → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1)
    {c b h : ℝ} (hc : 0 < c) (hbc : c < b) (hh : 0 ≤ h) :
    IsMinOn (fun x ↦ ∑ j : Fin k, p j * newsvendorScenarioCost c b h x (d j)) Set.univ
      (ProbabilityTheory.newsvendorOptLevel (discreteDemandMeasure p d) (b - c) (h + c)) := by
  have : IsProbabilityMeasure (discreteDemandMeasure p d) :=
    isProbabilityMeasure_discreteDemandMeasure (d := d) hp_nonneg hp_sum
  have hint := integrable_id_discreteDemandMeasure p d
  obtain ⟨hp_pos, hh_pos, _⟩ := newsvendor_critical_fractile hc hbc hh
  have hmin := ProbabilityTheory.isMinOn_newsvendorCost_newsvendorOptLevel hint hp_pos hh_pos
  intro x _
  have h1 := discreteNewsvendorObj_eq_newsvendorCost (d := d) hp_nonneg c b h
    (ProbabilityTheory.newsvendorOptLevel (discreteDemandMeasure p d) (b - c) (h + c))
  have h2 := discreteNewsvendorObj_eq_newsvendorCost (d := d) hp_nonneg c b h x
  have h3 : ProbabilityTheory.newsvendorCost (discreteDemandMeasure p d) (b - c) (h + c)
      (ProbabilityTheory.newsvendorOptLevel (discreteDemandMeasure p d) (b - c) (h + c)) ≤
      ProbabilityTheory.newsvendorCost (discreteDemandMeasure p d) (b - c) (h + c) x :=
    hmin (mem_univ x)
  simp only [mem_ofPred_eq]
  linarith

/-- Instantiation of the Section 4.1 newsvendor parameters $c = 1, b = 6, h = 2$ (`main.tex:618`),
giving underage cost $b - c = 5$, overage cost $h + c = 3$, and critical fractile $5/8$. -/
theorem newsvendor_paper_parameters :
    let c : ℝ := 1
    let b : ℝ := 6
    let h : ℝ := 2
    b - c = 5 ∧ h + c = 3 ∧ (b - c) / ((b - c) + (h + c)) = 5 / 8 := by
  norm_num

/-- For a one-hot class indicator `Pi.single y (1 : ℝ)`, cross-entropy loss reduces to
`-Real.log (ŷ y)`. -/
theorem crossEntropyLoss_single_one {k : ℕ} (y : Fin k) (ŷ : Fin k → ℝ) :
    crossEntropyLoss (Pi.single y (1 : ℝ)) ŷ = -Real.log (ŷ y) := by
  rw [crossEntropyLoss_def]
  simp [Pi.single_apply]

/-- Finite-sample out-of-sample guarantee for the ML cross-entropy newsvendor uncertainty set
(`main.tex:626`), combining `general_violation_guarantee` with one-hot `crossEntropyLoss` over
general measurable covariates `𝒳` and covariate-dependent decisions `x, t : 𝒳 → ℝ`. -/
theorem newsvendor_kl_robust_violation_guarantee {n k : ℕ}
    {𝒳 : Type*} [MeasurableSpace 𝒳]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X_cal : Fin n → Ω → 𝒳} {Y_cal : Fin n → Ω → Fin k}
    {X_test : Ω → 𝒳} {Y_test : Ω → Fin k}
    {f : 𝒳 → Fin k → ℝ} {d : Fin k → ℝ} {c b h : ℝ} {x t : 𝒳 → ℝ} {i₀ : Fin n}
    (h_iid : iIndepFun
      (Fin.cons (α := fun _ ↦ Ω → 𝒳 × Fin k)
        (fun ω ↦ (X_test ω, Y_test ω)) (fun i ω ↦ (X_cal i ω, Y_cal i ω))) P)
    (h_ident : ∀ i, IdentDistrib (fun ω ↦ (X_cal i ω, Y_cal i ω))
      (fun ω ↦ (X_test ω, Y_test ω)) P P)
    (hmeas_pair : ∀ i, Measurable (fun ω ↦ (X_cal i ω, Y_cal i ω)))
    (hmeas_test : Measurable (fun ω ↦ (X_test ω, Y_test ω)))
    (hmeas_loss : Measurable (fun p : 𝒳 × Fin k ↦
      crossEntropyLoss (Pi.single p.2 (1 : ℝ)) (f p.1)))
    (hrob : ∀ ω, (∀ y : Fin k,
      crossEntropyLoss (Pi.single y (1 : ℝ)) (f (X_test ω)) ≤
        TauCeti.orderStatistic i₀ (fun i ↦
          crossEntropyLoss (Pi.single (Y_cal i ω) (1 : ℝ)) (f (X_cal i ω))) →
        newsvendorScenarioCost c b h (x (X_test ω)) (d y) ≤ t (X_test ω))) :
    P.real {ω | t (X_test ω) < newsvendorScenarioCost c b h (x (X_test ω)) (d (Y_test ω))} ≤
      1 - ((i₀.val : ℝ) + 1) / ((n : ℝ) + 1) := by
  let lossFn : 𝒳 × Fin k → ℝ := fun p ↦ crossEntropyLoss (Pi.single p.2 (1 : ℝ)) (f p.1)
  let Z : Fin n → Ω → ℝ := fun i ω ↦ lossFn (X_cal i ω, Y_cal i ω)
  let Z_new : Ω → ℝ := fun ω ↦ lossFn (X_test ω, Y_test ω)
  have hZ_indep : iIndepFun (Fin.cons (α := fun _ ↦ Ω → ℝ) Z_new Z) P := by
    have hcomp := h_iid.comp (fun _ ↦ lossFn) (fun _ ↦ hmeas_loss)
    convert hcomp using 1
    ext j ω
    refine Fin.cases rfl (fun i ↦ rfl) j
  have hZ_map : ∀ i, P.map (Z i) = P.map Z_new := by
    intro i
    have h1 : Z i = lossFn ∘ (fun ω ↦ (X_cal i ω, Y_cal i ω)) := rfl
    have h2 : Z_new = lossFn ∘ (fun ω ↦ (X_test ω, Y_test ω)) := rfl
    rw [h1, h2, ← Measure.map_map hmeas_loss (hmeas_pair i),
      ← Measure.map_map hmeas_loss hmeas_test, (h_ident i).map_eq]
  have hsub :
      {ω | t (X_test ω) < newsvendorScenarioCost c b h (x (X_test ω)) (d (Y_test ω))} ⊆
        {ω | TauCeti.orderStatistic i₀ (fun i ↦ Z i ω) < Z_new ω} := by
    intro ω hω
    by_contra hle
    exact not_le_of_gt hω (hrob ω (Y_test ω) (not_lt.mp hle))
  exact (measureReal_mono hsub).trans
    (general_violation_guarantee hZ_indep (hmeas_loss.comp hmeas_test)
      (fun i ↦ hmeas_loss.comp (hmeas_pair i)) rfl hZ_map i₀)

/-! ### Section 4.2: Portfolio Optimization & Non-Degenerate Witness (`main.tex:724-753`) -/

/-- Epigraph constraint $g(r, (x, t)) = -r^\top x - t \le 0$ for the portfolio return maximization
problem $\min_{x \in \Delta_n} -r^\top x$ (`main.tex:731-736`). -/
@[expose] def portfolioEpigraphConstraint {n : ℕ} (r x : Fin n → ℝ) (t : ℝ) : ℝ :=
  -(r ⬝ᵥ x) - t

/-- Definitional unfolding of `portfolioEpigraphConstraint`. -/
theorem portfolioEpigraphConstraint_def {n : ℕ} (r x : Fin n → ℝ) (t : ℝ) :
    portfolioEpigraphConstraint r x t = -(r ⬝ᵥ x) - t := rfl

/-- For any fixed portfolio `x` and target level `t`, `r ↦ portfolioEpigraphConstraint r x t` is
concave on `Set.univ`. -/
theorem concaveOn_portfolioEpigraphConstraint {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    ConcaveOn ℝ Set.univ (fun r ↦ portfolioEpigraphConstraint r x t) := by
  refine ⟨convex_univ, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
  simp only [portfolioEpigraphConstraint_def, dotProduct, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hsum : ∑ i : Fin n, (a * r₁ i + b * r₂ i) * x i =
      a * (∑ i, r₁ i * x i) + b * (∑ i, r₂ i * x i) := by
    calc ∑ i : Fin n, (a * r₁ i + b * r₂ i) * x i
        = ∑ i : Fin n, (a * (r₁ i * x i) + b * (r₂ i * x i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, a * (r₁ i * x i)) + ∑ i, b * (r₂ i * x i) := Finset.sum_add_distrib
      _ = a * (∑ i, r₁ i * x i) + b * (∑ i, r₂ i * x i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  linear_combination -t * hab

/-- Exact second-order cone reformulation of the robust portfolio constraint over
`scaledEllipsoidSet rhat σhat ρ` (`main.tex:733, 752`). -/
theorem portfolio_robust_ellipsoid_iff {n : ℕ} (x : Fin n → ℝ)
    {rhat σhat : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    (∀ r ∈ scaledEllipsoidSet rhat σhat ρ, portfolioEpigraphConstraint r x t ≤ 0) ↔
      -(rhat ⬝ᵥ x) + ρ * Real.sqrt (∑ i, (σhat i * x i) ^ 2) ≤ t := by
  simp only [scaledEllipsoidSet_def, mem_image, mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, portfolioEpigraphConstraint_def, dotProduct]
  constructor
  · intro hrob
    set S := Real.sqrt (∑ i : Fin n, (σhat i * x i) ^ 2)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i : Fin n, (σhat i * x i) ^ 2)) with hS0 | hS_pos
    · have h0 := hrob 0 (by simp [sq_nonneg])
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_nonpos] at h0
      have hS_zero : S = 0 := hS0.symm
      rw [hS_zero, mul_zero, add_zero]
      exact h0
    · let ζ : Fin n → ℝ := fun i ↦ -(ρ / S) * (σhat i * x i)
      have hS_sq : S ^ 2 = ∑ i : Fin n, (σhat i * x i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hζ_mem : ∑ i, ζ i ^ 2 ≤ ρ ^ 2 := by
        dsimp only [ζ]
        refine le_of_eq (by
          calc ∑ i, (-(ρ / S) * (σhat i * x i)) ^ 2
              = (ρ / S) ^ 2 * ∑ i, (σhat i * x i) ^ 2 := by
                simp_rw [neg_mul, neg_sq, mul_pow]
                rw [← Finset.mul_sum]
            _ = (ρ / S) ^ 2 * S ^ 2 := by rw [hS_sq]
            _ = ρ ^ 2 := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hS_pos.ne')])
      have h := hrob ζ hζ_mem
      have hsum_id : ∑ i, (rhat i + σhat i * ζ i) * x i =
          (∑ i, rhat i * x i) - ρ * S := by
        have h1 : ∑ i, (rhat i + σhat i * ζ i) * x i =
            (∑ i, rhat i * x i) - (ρ / S) * ∑ i, (σhat i * x i) ^ 2 := by
          dsimp only [ζ]
          calc ∑ i, (rhat i + σhat i * (-(ρ / S) * (σhat i * x i))) * x i
              = ∑ i, (rhat i * x i - (ρ / S) * (σhat i * x i) ^ 2) :=
                Finset.sum_congr rfl fun i _ ↦ by ring
            _ = (∑ i, rhat i * x i) - ∑ i, (ρ / S) * (σhat i * x i) ^ 2 :=
                Finset.sum_sub_distrib (s := Finset.univ) _ _
            _ = (∑ i, rhat i * x i) - (ρ / S) * ∑ i, (σhat i * x i) ^ 2 := by
                rw [← Finset.mul_sum]
        rw [h1, ← hS_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hS_pos.ne']
      rw [hsum_id] at h
      linarith
  · intro hsoc ζ hζ
    have hsum_split : ∑ i, (rhat i + σhat i * ζ i) * x i =
        (∑ i, rhat i * x i) + ∑ i, ζ i * (σhat i * x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      ζ (fun i ↦ σhat i * x i)
    have hcs' := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hcs'
    have hζ_norm : Real.sqrt (∑ i, ζ i ^ 2) ≤ ρ := by
      calc Real.sqrt (∑ i, ζ i ^ 2) ≤ Real.sqrt (ρ ^ 2) := Real.sqrt_le_sqrt hζ
        _ = ρ := Real.sqrt_sq (le_of_lt hρ)
    have hinner : -(∑ i, ζ i * (σhat i * x i)) ≤ ρ * Real.sqrt (∑ i, (σhat i * x i) ^ 2) := by
      calc -(∑ i, ζ i * (σhat i * x i)) ≤ |∑ i, ζ i * (σhat i * x i)| := neg_le_abs _
        _ = Real.sqrt ((∑ i, ζ i * (σhat i * x i)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∑ i, ζ i ^ 2) * Real.sqrt (∑ i, (σhat i * x i) ^ 2) := hcs'
        _ ≤ ρ * Real.sqrt (∑ i, (σhat i * x i) ^ 2) :=
            mul_le_mul_of_nonneg_right hζ_norm (Real.sqrt_nonneg _)
    rw [hsum_split]
    linarith

/-- Non-degenerate intended-domain witness on `Optimization.piStdSimplex (Fin 2)` showing that
the hypotheses of `cond_violation_prob_le_exp` (`main.tex:502, 525`) hold jointly for a
two-asset portfolio with independent Rademacher sub-Gaussian returns, nonzero prediction bias,
and heteroscedastic variance predictions. -/
theorem portfolio_cond_violation_witness :
    let P : Measure (Bool × Bool) := boolUniformMeasure.prod boolUniformMeasure
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let Y : Fin 2 → Bool × Bool → ℝ :=
      ![fun p ↦ 1 + (if p.1 then (1 / 2 : ℝ) else -1 / 2),
        fun p ↦ 1 + (if p.2 then (1 / 4 : ℝ) else -1 / 4)]
    let ŷ : Fin 2 → ℝ := ![3 / 4, 3 / 4]
    let σhat : Fin 2 → ℝ := ![1, 1 / 2]
    let ρ : ℝ := 1
    let t : ℝ := 0
    x ∈ Optimization.piStdSimplex (Fin 2) ∧
      (∀ r ∈ scaledEllipsoidSet ŷ σhat ρ, portfolioEpigraphConstraint r x t ≤ 0) ∧
      P.real {p | 0 < portfolioEpigraphConstraint (fun i ↦ Y i p) x t} ≤
        Real.exp (-1 / 2 * ((ρ ^ 2 - ∑ i, ∫ p, ((Y i p - ŷ i) / σhat i) ^ 2 ∂P) /
          Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ ∫ p, ((Y i p - ŷ i) / σhat i) ^ 2 ∂P))) := by
  intro P x Y ŷ σhat ρ t
  let ybar : Fin 2 → ℝ := ![1, 1]
  let σ : Fin 2 → ℝ := ![1 / 2, 1 / 4]
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniform
  have hreal_univ : boolUniformMeasure.real {false, true} = 1 := by
    have hset : ({false, true} : Set Bool) = Set.univ := by
      ext b; cases b <;> simp
    rw [hset, probReal_univ]
  have hx_simplex : x ∈ Optimization.piStdSimplex (Fin 2) := by
    rw [Optimization.mem_piStdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x]
    · simp [x, Fin.sum_univ_two]; norm_num
  have hrob : ∀ r ∈ scaledEllipsoidSet ŷ σhat ρ, portfolioEpigraphConstraint r x t ≤ 0 := by
    rw [portfolio_robust_ellipsoid_iff x (by norm_num : (0 : ℝ) < 1)]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, x, ŷ, σhat,
      t]
    have hsqrt_le : Real.sqrt (((1 : ℝ) * (1 / 2)) ^ 2 + ((1 / 2 : ℝ) * (1 / 2)) ^ 2) ≤ 3 / 4 := by
      have hsq : ((1 : ℝ) * (1 / 2)) ^ 2 + ((1 / 2 : ℝ) * (1 / 2)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        norm_num
      calc Real.sqrt (((1 : ℝ) * (1 / 2)) ^ 2 + ((1 / 2 : ℝ) * (1 / 2)) ^ 2)
          ≤ Real.sqrt ((3 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 / 4 := Real.sqrt_sq (by norm_num)
    linarith
  have hindep : iIndepFun Y P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      let A : Set Bool := (fun b : Bool ↦ 1 + (if b then (1 / 2 : ℝ) else -1 / 2)) ⁻¹' (sets 0)
      let B : Set Bool := (fun b : Bool ↦ 1 + (if b then (1 / 4 : ℝ) else -1 / 4)) ⁻¹' (sets 1)
      have hpre0 : (Y 0) ⁻¹' (sets 0) = A ×ˢ Set.univ := by
        ext ⟨b₁, b₂⟩; simp [Y, A]
      have hpre1 : (Y 1) ⁻¹' (sets 1) = Set.univ ×ˢ B := by
        ext ⟨b₁, b₂⟩; simp [Y, B]
      have hinter : (⋂ i ∈ ({0, 1} : Finset (Fin 2)), (Y i) ⁻¹' (sets i)) = A ×ˢ B := by
        ext ⟨b₁, b₂⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, forall_eq_or_imp,
          forall_eq, hpre0, hpre1, Set.mem_prod, Set.mem_univ, and_true, true_and]
      rw [hinter, Finset.prod_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
        Finset.prod_singleton, hpre0, hpre1]
      dsimp only [P]
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
  have hsubG : ∀ i, ProbabilityTheory.HasSubgaussianMGF (fun p ↦ Y i p - ybar i)
      ⟨σ i ^ 2, sq_nonneg (σ i)⟩ P := by
    intro i
    fin_cases i
    · have hbound : ∀ᵐ p ∂P, (Y 0 p - ybar 0) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        Filter.Eventually.of_forall fun p ↦ by
          simp only [Y, ybar, Matrix.cons_val_zero, Set.mem_Icc]
          cases p.1 <;> simp <;> norm_num
      have hmean : P[fun p ↦ Y 0 p - ybar 0] = 0 := by
        simp only [Y, ybar, Matrix.cons_val_zero]
        rw [integral_prod _ (Integrable.of_finite)]
        simp [integral_boolUniform, hreal_univ]; norm_num
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (measurable_of_finite _).aemeasurable hbound hmean
      have hparam : (‖(1 / 2 : ℝ) - (-1 / 2)‖₊ / 2) ^ 2 = ⟨σ 0 ^ 2, sq_nonneg (σ 0)⟩ :=
        Subtype.ext (by simp [σ]; norm_num)
      exact hparam ▸ hsg
    · have hbound : ∀ᵐ p ∂P, (Y 1 p - ybar 1) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) :=
        Filter.Eventually.of_forall fun ⟨b₁, b₂⟩ ↦ by
          simp only [Y, ybar, Matrix.cons_val_one, Set.mem_Icc]
          cases b₂ <;> simp <;> norm_num
      have hmean : P[fun p ↦ Y 1 p - ybar 1] = 0 := by
        simp only [Y, ybar, Matrix.cons_val_one]
        rw [integral_prod _ (Integrable.of_finite)]
        simp [integral_boolUniform, hreal_univ]; norm_num
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (measurable_of_finite _).aemeasurable hbound hmean
      have hparam : (‖(1 / 4 : ℝ) - (-1 / 4)‖₊ / 2) ^ 2 = ⟨σ 1 ^ 2, sq_nonneg (σ 1)⟩ :=
        Subtype.ext (by simp [σ]; norm_num)
      exact hparam ▸ hsg
  have hybar : ∀ i, ybar i = ∫ p, Y i p ∂P := by
    intro i
    fin_cases i
    · simp only [Y, ybar]
      rw [integral_prod _ (Integrable.of_finite)]
      simp [integral_boolUniform]; norm_num
    · simp only [Y, ybar]
      rw [integral_prod _ (Integrable.of_finite)]
      simp [integral_boolUniform, hreal_univ]; norm_num
  have hvar : ∀ i, σ i ^ 2 ≤ ∫ p, (Y i p - ybar i) ^ 2 ∂P := by
    intro i
    fin_cases i
    · simp only [Y, ybar, σ]
      rw [integral_prod _ (Integrable.of_finite)]
      simp [integral_boolUniform, hreal_univ]; norm_num
    · simp only [Y, ybar, σ]
      rw [integral_prod _ (Integrable.of_finite)]
      simp [integral_boolUniform, hreal_univ]; norm_num
  have hL_pos : ∀ i, 0 < ∫ p, ((Y i p - ŷ i) / σhat i) ^ 2 ∂P := by
    intro i
    fin_cases i
    · simp only [Y, ŷ, σhat]
      rw [integral_prod _ (Integrable.of_finite)]
      simp [integral_boolUniform]; norm_num
    · simp only [Y, ŷ, σhat]
      rw [integral_prod _ (Integrable.of_finite)]
      simp [integral_boolUniform, hreal_univ]; norm_num
  have hL_sum : ∑ i, (∫ p, ((Y i p - ŷ i) / σhat i) ^ 2 ∂P) ≤ ρ ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [Y, ŷ, σhat, ρ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [integral_prod _ (Integrable.of_finite), integral_prod _ (Integrable.of_finite)]
    simp [integral_boolUniform, hreal_univ]; norm_num
  refine ⟨hx_simplex, hrob, ?_⟩
  exact cond_violation_prob_le_exp Finset.univ_nonempty
    (subset_univ _) (concaveOn_portfolioEpigraphConstraint x t)
    (interior_subset_intrinsicInterior (by simp)) (by norm_num)
    (fun i ↦ by fin_cases i <;> simp [σhat])
    (fun i ↦ by fin_cases i <;> simp [σ])
    hrob (Filter.Eventually.of_forall fun _ ↦ mem_univ _)
    hindep hsubG hybar hvar hL_pos hL_sum

private lemma iIndepFun_fin_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (f : Fin 1 → Ω → ℝ) : iIndepFun f μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h0 : (0 : Fin 1) ∈ S
  · have hS : S = {0} := by ext i; fin_cases i; simp [h0]
    subst hS; simp
  · have hS : S = ∅ := by ext i; fin_cases i; simp [h0]
    subst hS; simp

private lemma integral_dirac_prod_boolUniform (b₁ : Bool) (f : Bool × Bool → ℝ) :
    ∫ q, f q ∂((Measure.dirac b₁).prod boolUniformMeasure) =
      (1 / 2 : ℝ) * f (b₁, true) + (1 / 2 : ℝ) * f (b₁, false) := by
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniform
  rw [integral_prod _ Integrable.of_finite, integral_dirac, integral_boolUniform]

@[instance_reducible]
private def boolProdFstMS : MeasurableSpace (Bool × Bool) :=
  MeasurableSpace.comap Prod.fst inferInstance

private lemma boolProdFstMS_le : boolProdFstMS ≤ Prod.instMeasurableSpace :=
  measurable_fst.comap_le

private lemma condExp_boolProd_fst (f : Bool × Bool → ℝ) :
    let P : Measure (Bool × Bool) := boolUniformMeasure.prod boolUniformMeasure
    (P[f | boolProdFstMS]) =ᵐ[P] fun p ↦ ∫ b, f (p.1, b) ∂boolUniformMeasure := by
  intro P
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniform
  have : IsFiniteMeasure (P.trim boolProdFstMS_le) := isFiniteMeasure_trim boolProdFstMS_le
  let g : Bool × Bool → ℝ := fun p ↦ ∫ b, f (p.1, b) ∂boolUniformMeasure
  have hg_meas : Measurable[boolProdFstMS] g :=
    (measurable_of_finite (fun b₁ ↦ ∫ b₂, f (b₁, b₂) ∂boolUniformMeasure)).comp
      (comap_measurable Prod.fst)
  refine (ae_eq_condExp_of_forall_setIntegral_eq boolProdFstMS_le Integrable.of_finite
    (fun s _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
  rcases MeasurableSpace.measurableSet_comap.mp hs with ⟨A, _, rfl⟩
  rw [← integral_indicator MeasurableSet.of_discrete,
    ← integral_indicator MeasurableSet.of_discrete]
  dsimp only [P]
  rw [integral_prod _ Integrable.of_finite, integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b₁ ↦ ?_)
  by_cases hb₁ : b₁ ∈ A
  · simp only [Set.indicator_of_mem, Set.mem_preimage, hb₁, g]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  · simp [Set.indicator_of_notMem, hb₁]

local instance instIsProbabilityMeasureBoolUniform : IsProbabilityMeasure boolUniformMeasure :=
  isProbabilityMeasure_boolUniform

private lemma condExpKernel_boolProd_fst :
    let P : Measure (Bool × Bool) := boolUniformMeasure.prod boolUniformMeasure
    ∀ᵐ p ∂(P.trim boolProdFstMS_le),
      condExpKernel P boolProdFstMS p = (Measure.dirac p.1).prod boolUniformMeasure := by
  intro P
  have : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hsingle (q : Bool × Bool) : ∀ᵐ p ∂(P.trim boolProdFstMS_le),
      (condExpKernel P boolProdFstMS p).real {q} =
        ((Measure.dirac p.1).prod boolUniformMeasure).real {q} := by
    let f : Bool × Bool → ℝ := Set.indicator {q} 1
    have h1 := ProbabilityTheory.condExpKernel_ae_eq_trim_condExp (μ := P) boolProdFstMS_le
      (MeasurableSet.of_discrete : MeasurableSet ({q} : Set (Bool × Bool)))
    have h2 : (P[f | boolProdFstMS]) =ᵐ[P] fun p ↦ ∫ b, f (p.1, b) ∂boolUniformMeasure :=
      condExp_boolProd_fst f
    have hmeas_g : Measurable[boolProdFstMS]
        (fun p : Bool × Bool ↦ ∫ b, f (p.1, b) ∂boolUniformMeasure) :=
      (measurable_of_finite (fun b₁ ↦ ∫ b₂, f (b₁, b₂) ∂boolUniformMeasure)).comp
        (comap_measurable Prod.fst)
    have hmeas_neq : MeasurableSet[boolProdFstMS]
        {p | (P[f | boolProdFstMS]) p ≠ ∫ b, f (p.1, b) ∂boolUniformMeasure} :=
      (measurableSet_eq_fun
        (stronglyMeasurable_condExp (μ := P) (m := boolProdFstMS) (f := f)).measurable
        hmeas_g).compl
    have h2_trim : (P[f | boolProdFstMS]) =ᵐ[P.trim boolProdFstMS_le]
        fun p ↦ ∫ b, f (p.1, b) ∂boolUniformMeasure := by
      rw [Filter.EventuallyEq, ae_iff, trim_measurableSet_eq boolProdFstMS_le hmeas_neq]
      exact ae_iff.mp h2
    filter_upwards [h1, h2_trim] with p hp1 hp2
    have h3 : ((Measure.dirac p.1).prod boolUniformMeasure).real {q} =
        ∫ b, f (p.1, b) ∂boolUniformMeasure := by
      rw [← integral_indicator_one
        (MeasurableSet.of_discrete : MeasurableSet ({q} : Set (Bool × Bool))),
        integral_prod _ Integrable.of_finite, integral_dirac]
    exact (hp1.trans hp2).trans h3.symm
  filter_upwards [ae_all_iff.2 hsingle] with p hp
  refine Measure.ext_of_singleton fun q ↦ ?_
  have hreal := hp q
  simp only [Measure.real] at hreal
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

/-- Non-degenerate intended-domain witness for Theorem 3.2 (`strong_violation_guarantee_full` and
`strong_violation_guarantee_lln`, `main.tex:460-481`) with a genuinely non-constant
$\mathcal{F}_X$-measurable covariate-dependent decision $x : \mathrm{Bool} \times \mathrm{Bool}
\to \mathbb{R}$, nonzero prediction bias in both covariate regimes, heteroscedastic variance
predictions, strictly positive normalized squared error everywhere, and distinct conditional MSEs
($5/16$ and $13/16$, both $\le L = 1 \le \rho^2 = 4$). -/
theorem strong_violation_guarantee_covariate_witness :
    let P : Measure (Bool × Bool) := boolUniformMeasure.prod boolUniformMeasure
    let x : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else 2
    let Y : Bool × Bool → Fin 1 → ℝ := fun p _ ↦
      if p.1 then (1 + if p.2 then (1 / 2 : ℝ) else -1 / 2)
      else (2 + if p.2 then (1 / 4 : ℝ) else -1 / 4)
    let ŷ : Bool × Bool → Fin 1 → ℝ := fun p _ ↦ if p.1 then 3 / 4 else 13 / 8
    let σhat : Bool × Bool → Fin 1 → ℝ := fun p _ ↦ if p.1 then 1 else 1 / 2
    let g : (Fin 1 → ℝ) → ℝ → ℝ := fun u d ↦ u 0 - (d + 2)
    let ρ : ℝ := 2
    let L : ℝ := 1
    let t_m : Bool × Bool → ℝ := normalizedMaxSqError Finset.univ_nonempty Y ŷ σhat
    x (true, true) ≠ x (false, true) ∧
      (∀ p, ∀ y' ∈ scaledEllipsoidSet (ŷ p) (σhat p) ρ, g y' (x p) ≤ 0) ∧
      P.real {p | 0 < g (Y p) (x p)} ≤
        (∫ p, Real.exp (-1 / 2 * (ρ ^ 2 / t_m p - ((1 : ℕ) : ℝ))) ∂P) +
          Real.exp (((1 : ℕ) : ℝ) / 2) * jensenGap auxQ (fun p ↦ ρ ^ 2 / (2 * t_m p)) P ∧
      P.real {p | 0 < g (Y p) (x p)} ≤
        (∫ p, Real.exp (-1 / 2 * ((ρ ^ 2 - L) / t_m p)) ∂P) +
          jensenGap auxQ (fun p ↦ (ρ ^ 2 - L) / (2 * t_m p)) P := by
  intro P x Y ŷ σhat g ρ L t_m
  have : IsFiniteMeasure (P.trim boolProdFstMS_le) := isFiniteMeasure_trim boolProdFstMS_le
  let domA : ℝ → Set (Fin 1 → ℝ) := fun _ ↦ Set.univ
  let ybar : Bool × Bool → Fin 1 → ℝ := fun p _ ↦ if p.1 then 1 else 2
  let σ : Bool × Bool → Fin 1 → ℝ := fun p _ ↦ if p.1 then 1 / 2 else 1 / 4
  have hx_nonconst : x (true, true) ≠ x (false, true) := by
    simp [x]
  have hx_meas : Measurable[boolProdFstMS] x :=
    (measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 2)).comp
      (comap_measurable Prod.fst)
  have hŷ_meas : Measurable[boolProdFstMS] ŷ :=
    (measurable_of_finite (fun (b : Bool) (_ : Fin 1) ↦
      if b then (3 / 4 : ℝ) else 13 / 8)).comp (comap_measurable Prod.fst)
  have hσhat_meas : Measurable[boolProdFstMS] σhat :=
    (measurable_of_finite (fun (b : Bool) (_ : Fin 1) ↦
      if b then (1 : ℝ) else 1 / 2)).comp (comap_measurable Prod.fst)
  have hmeas_event : MeasurableSet {p | 0 < g (Y p) (x p)} := MeasurableSet.of_discrete
  have hdom_sub : ∀ᵐ p ∂(P.trim boolProdFstMS_le),
      scaledEllipsoidSet (ŷ p) (σhat p) ρ ⊆ domA (x p) :=
    Filter.Eventually.of_forall fun _ ↦ subset_univ _
  have hg : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ConcaveOn ℝ (domA (x p)) (fun u ↦ g u (x p)) :=
    Filter.Eventually.of_forall fun p ↦ ⟨convex_univ, fun u₁ _ u₂ _ a b _ _ hab ↦ by
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -(x p + 2) * hab⟩
  have hri : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ŷ p ∈ intrinsicInterior ℝ (domA (x p)) :=
    Filter.Eventually.of_forall fun _ ↦ interior_subset_intrinsicInterior (by simp [domA])
  have hσhat : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ∀ i, 0 < σhat p i :=
    Filter.Eventually.of_forall fun p _ ↦ by cases hp1 : p.1 <;> simp [σhat, hp1]
  have hσ : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ∀ i, 0 < σ p i :=
    Filter.Eventually.of_forall fun p _ ↦ by cases hp1 : p.1 <;> simp [σ, hp1]
  have hrob_all : ∀ p, ∀ y' ∈ scaledEllipsoidSet (ŷ p) (σhat p) ρ, g y' (x p) ≤ 0 := by
    rintro p _ ⟨ζ, hζ, rfl⟩
    simp only [mem_ofPred_eq, Fin.sum_univ_one] at hζ
    have hζ_le : ζ 0 ≤ 2 := by nlinarith
    cases hp : p.1
    · simp only [g, ŷ, σhat, x, hp, Bool.false_eq_true, ↓reduceIte]; linarith
    · simp only [g, ŷ, σhat, x, hp, ↓reduceIte]; linarith
  have hrob : ∀ᵐ p ∂(P.trim boolProdFstMS_le),
      ∀ y' ∈ scaledEllipsoidSet (ŷ p) (σhat p) ρ, g y' (x p) ≤ 0 :=
    Filter.Eventually.of_forall hrob_all
  have hy_dom : ∀ᵐ p ∂(P.trim boolProdFstMS_le),
      ∀ᵐ q ∂(condExpKernel P boolProdFstMS p), Y q ∈ domA (x p) :=
    Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ mem_univ _
  have hindep : ∀ᵐ p ∂(P.trim boolProdFstMS_le),
      iIndepFun (fun i q ↦ Y q i) (condExpKernel P boolProdFstMS p) :=
    Filter.Eventually.of_forall fun p ↦ iIndepFun_fin_one (fun i q ↦ Y q i)
  have hker := condExpKernel_boolProd_fst
  have hsubG : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ∀ i,
      ProbabilityTheory.HasSubgaussianMGF (fun q ↦ Y q i - ybar p i)
        ⟨σ p i ^ 2, sq_nonneg (σ p i)⟩ (condExpKernel P boolProdFstMS p) := by
    filter_upwards [hker] with p hp i
    rw [hp]
    have hmean : ∫ q, (Y q i - ybar p i) ∂((Measure.dirac p.1).prod boolUniformMeasure) = 0 := by
      rw [integral_dirac_prod_boolUniform]
      cases hp1 : p.1 <;> simp [Y, ybar, hp1] <;> norm_num
    cases hp1 : p.1
    · have hbound : ∀ᵐ q ∂((Measure.dirac p.1).prod boolUniformMeasure),
          (Y q i - ybar p i) ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4) := by
        have hfst : ∀ᵐ q ∂((Measure.dirac p.1).prod boolUniformMeasure), q.1 = false := by
          rw [ae_iff]
          have hsub : {q : Bool × Bool | ¬ q.1 = false} ⊆ ({true} : Set Bool) ×ˢ Set.univ := by
            rintro ⟨b₁, b₂⟩ hb
            cases b₁
            · exact absurd rfl hb
            · exact ⟨mem_singleton true, mem_univ b₂⟩
          refine measure_mono_null hsub ?_
          rw [Measure.prod_prod, Measure.dirac_apply' _ MeasurableSet.of_discrete, hp1]
          simp
        filter_upwards [hfst] with q hq
        simp only [Y, ybar, hp1, hq, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
        cases q.2 <;> simp <;> norm_num
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (measurable_of_finite _).aemeasurable hbound hmean
      have hparam : (‖(1 / 4 : ℝ) - (-1 / 4)‖₊ / 2) ^ 2 = ⟨σ p i ^ 2, sq_nonneg (σ p i)⟩ :=
        Subtype.ext (by simp [σ, hp1]; norm_num)
      rw [← hp1]
      exact hparam ▸ hsg
    · have hbound : ∀ᵐ q ∂((Measure.dirac p.1).prod boolUniformMeasure),
          (Y q i - ybar p i) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
        have hfst : ∀ᵐ q ∂((Measure.dirac p.1).prod boolUniformMeasure), q.1 = true := by
          rw [ae_iff]
          have hsub : {q : Bool × Bool | ¬ q.1 = true} ⊆ ({false} : Set Bool) ×ˢ Set.univ := by
            rintro ⟨b₁, b₂⟩ hb
            cases b₁
            · exact ⟨mem_singleton false, mem_univ b₂⟩
            · exact absurd rfl hb
          refine measure_mono_null hsub ?_
          rw [Measure.prod_prod, Measure.dirac_apply' _ MeasurableSet.of_discrete, hp1]
          simp
        filter_upwards [hfst] with q hq
        simp only [Y, ybar, hp1, hq, ↓reduceIte, Set.mem_Icc]
        cases q.2 <;> simp <;> norm_num
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        (measurable_of_finite _).aemeasurable hbound hmean
      have hparam : (‖(1 / 2 : ℝ) - (-1 / 2)‖₊ / 2) ^ 2 = ⟨σ p i ^ 2, sq_nonneg (σ p i)⟩ :=
        Subtype.ext (by simp [σ, hp1]; norm_num)
      rw [← hp1]
      exact hparam ▸ hsg
  have hybar : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ∀ i,
      ybar p i = ∫ q, Y q i ∂(condExpKernel P boolProdFstMS p) := by
    filter_upwards [hker] with p hp i
    rw [hp, integral_dirac_prod_boolUniform]
    cases hp1 : p.1 <;> simp [Y, ybar, hp1] <;> norm_num
  have hvar : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ∀ i,
      σ p i ^ 2 ≤ ∫ q, (Y q i - ybar p i) ^ 2 ∂(condExpKernel P boolProdFstMS p) := by
    filter_upwards [hker] with p hp i
    rw [hp, integral_dirac_prod_boolUniform]
    cases hp1 : p.1 <;> simp [Y, ybar, σ, hp1] <;> norm_num
  have hL_int : ∀ i, Integrable (fun q ↦ ((Y q i - ŷ q i) / σhat q i) ^ 2) P :=
    fun _ ↦ Integrable.of_finite
  have hL_pos : ∀ᵐ p ∂(P.trim boolProdFstMS_le), ∀ i,
      0 < ∫ q, ((Y q i - ŷ p i) / σhat p i) ^ 2 ∂(condExpKernel P boolProdFstMS p) := by
    filter_upwards [hker] with p hp i
    rw [hp, integral_dirac_prod_boolUniform]
    cases hp1 : p.1 <;> simp [Y, ŷ, σhat, hp1] <;> norm_num
  have ht_int : Integrable t_m P := Integrable.of_finite
  have ht_pos : ∀ᵐ q ∂P, 0 < t_m q :=
    Filter.Eventually.of_forall fun q ↦ by
      simp only [t_m, normalizedMaxSqError_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sup'_singleton]
      cases h1 : q.1 <;> cases h2 : q.2 <;> simp [Y, ŷ, σhat, h1, h2] <;> norm_num
  have ht_cond_pos : ∀ᵐ p ∂P, 0 < P[t_m | boolProdFstMS] p := by
    filter_upwards [condExp_boolProd_fst t_m] with p hp
    rw [hp, integral_boolUniform]
    simp only [t_m, normalizedMaxSqError_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sup'_singleton]
    cases p.1 <;> simp [Y, ŷ, σhat] <;> norm_num
  have hL_sum_le : ∀ᵐ p ∂P,
      ∑ i, (P[fun q ↦ ((Y q i - ŷ q i) / σhat q i) ^ 2 | boolProdFstMS]) p ≤ L := by
    filter_upwards [condExp_boolProd_fst (fun q ↦ ((Y q 0 - ŷ q 0) / σhat q 0) ^ 2)] with p hp
    rw [Fin.sum_univ_one, hp, integral_boolUniform]
    cases p.1 <;> simp [Y, ŷ, σhat, L] <;> norm_num
  refine ⟨hx_nonconst, hrob_all, ?_, ?_⟩
  · exact strong_violation_guarantee_full Finset.univ_nonempty boolProdFstMS_le x
      (by norm_num : (0 : ℝ) < ρ) hx_meas hŷ_meas hσhat_meas hmeas_event hdom_sub hg hri hσhat hσ
      hrob hy_dom hindep hsubG hybar hvar hL_int hL_pos ht_int ht_pos ht_cond_pos
  · exact strong_violation_guarantee_lln Finset.univ_nonempty boolProdFstMS_le x
      (by norm_num : (0 : ℝ) < ρ) (by norm_num : L ≤ ρ ^ 2) hx_meas hŷ_meas hσhat_meas
      hmeas_event hdom_sub hg hri hσhat hσ hrob hy_dom hindep hsubG hybar hvar hL_int hL_pos
      hL_sum_le ht_int ht_pos ht_cond_pos

/-! ### Section 4.3: Shortest Path on a $5 \times 5$ Grid Network (`main.tex:841-855`) -/

/-- Vertices of the $5 \times 5$ directed grid network (`main.tex:843`). -/
@[ext] structure Grid5Vertex where
  /-- Row index in `Fin 5`. -/
  row : Fin 5
  /-- Column index in `Fin 5`. -/
  col : Fin 5
  deriving DecidableEq, Fintype

/-- Northwest source vertex `(0, 0)` of the $5 \times 5$ grid (`main.tex:843`). -/
@[expose] def grid5NW : Grid5Vertex := ⟨0, 0⟩

/-- Southeast sink vertex `(4, 4)` of the $5 \times 5$ grid (`main.tex:843`). -/
@[expose] def grid5SE : Grid5Vertex := ⟨4, 4⟩

/-- Directed east and south edges of the $5 \times 5$ grid network (`main.tex:843`). -/
inductive Grid5Step : Grid5Vertex → Grid5Vertex → Type
  | east (r : Fin 5) (c : Fin 4) : Grid5Step ⟨r, c.castSucc⟩ ⟨r, c.succ⟩
  | south (r : Fin 4) (c : Fin 5) : Grid5Step ⟨r.castSucc, c⟩ ⟨r.succ, c⟩

/-- Quiver structure on `Grid5Vertex` with east and south moves. -/
instance instQuiverGrid5Vertex : Quiver Grid5Vertex where
  Hom := Grid5Step

/-- Equivalence between all directed edges in `Grid5Vertex` and
`(Fin 5 × Fin 4) ⊕ (Fin 4 × Fin 5)`. -/
def grid5EdgeEquiv :
    (Σ u v : Grid5Vertex, Grid5Step u v) ≃ (Fin 5 × Fin 4) ⊕ (Fin 4 × Fin 5) where
  toFun
    | ⟨_, _, .east r c⟩ => Sum.inl (r, c)
    | ⟨_, _, .south r c⟩ => Sum.inr (r, c)
  invFun
    | Sum.inl (r, c) => ⟨⟨r, c.castSucc⟩, ⟨r, c.succ⟩, .east r c⟩
    | Sum.inr (r, c) => ⟨⟨r.castSucc, c⟩, ⟨r.succ, c⟩, .south r c⟩
  left_inv := by
    rintro ⟨u, v, e⟩
    cases e <;> rfl
  right_inv := by
    rintro (⟨r, c⟩ | ⟨r, c⟩) <;> rfl

/-- `Fintype` instance on the sigma type of all directed grid edges. -/
instance instFintypeGrid5Sigma : Fintype (Σ u v : Grid5Vertex, Grid5Step u v) :=
  Fintype.ofEquiv _ grid5EdgeEquiv.symm

/-- `Fintype` instance on each hom-set `u ⟶ v` of `Grid5Vertex`. -/
noncomputable instance instFintypeGrid5Hom (u v : Grid5Vertex) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv {e : Σ a b : Grid5Vertex, Grid5Step a b // e.1 = u ∧ e.2.1 = v}
    { toFun := fun ⟨⟨_, _, e⟩, h1, h2⟩ ↦ h1 ▸ h2 ▸ e
      invFun := fun e ↦ ⟨⟨u, v, e⟩, rfl, rfl⟩
      left_inv := fun ⟨⟨_, _, _⟩, rfl, rfl⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact edge count of the $5 \times 5$ grid network (`main.tex:843`: *"Each 40 edges"*). -/
theorem grid5_edge_count :
    Fintype.card (Σ u v : Grid5Vertex, Grid5Step u v) = 40 := by
  rw [Fintype.card_congr grid5EdgeEquiv]
  decide

/-- Every directed step on `Grid5Vertex` increases the Manhattan coordinate sum `row + col`
by `1`. -/
theorem grid5_step_coord_sum {u v : Grid5Vertex} (e : u ⟶ v) :
    u.row.val + u.col.val + 1 = v.row.val + v.col.val := by
  rcases (e : Grid5Step u v) with ⟨r, c⟩ | ⟨r, c⟩
  · simp [Fin.val_castSucc, Fin.val_succ]; omega
  · simp [Fin.val_castSucc, Fin.val_succ]; omega

/-- Every directed path `p : Quiver.Path u v` on `Grid5Vertex` has exact length
`(v.row + v.col) - (u.row + u.col)`. -/
theorem grid5_path_length {u v : Grid5Vertex} (p : Quiver.Path u v) :
    p.length + u.row.val + u.col.val = v.row.val + v.col.val := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [Quiver.Path.length_cons]
    have hstep := grid5_step_coord_sum e
    omega

/-- Every NW-to-SE path in the $5 \times 5$ grid has length `8`. -/
theorem grid5_nw_se_path_length (p : Quiver.Path grid5NW grid5SE) :
    p.length = 8 := by
  have h := grid5_path_length p
  simpa [grid5NW, grid5SE] using h

/-- There exists a canonical directed path from `grid5NW` to `grid5SE` (4 east steps followed by
4 south steps). -/
def grid5CanonicalPath : Quiver.Path grid5NW grid5SE :=
  let pE : Quiver.Path grid5NW ⟨0, 4⟩ :=
    (((Quiver.Path.nil.cons (Grid5Step.east 0 0)).cons (Grid5Step.east 0 1)).cons
      (Grid5Step.east 0 2)).cons (Grid5Step.east 0 3)
  let pS : Quiver.Path ⟨0, 4⟩ grid5SE :=
    (((Quiver.Path.nil.cons (Grid5Step.south 0 4)).cons (Grid5Step.south 1 4)).cons
      (Grid5Step.south 2 4)).cons (Grid5Step.south 3 4)
  pE.comp pS

/-- Every closed path `p : Quiver.Path u u` in the $5 \times 5$ grid is trivial (`p = .nil`). -/
theorem grid5_closed_path_eq_nil {u : Grid5Vertex} (p : Quiver.Path u u) :
    p = Quiver.Path.nil := by
  have hlen : p.length = 0 := by
    have h := grid5_path_length p
    omega
  cases p with
  | nil => rfl
  | cons q e => simp at hlen

/-- Every edge cost assignment on `Grid5Vertex` is automatically conservative (`main.tex:843`). -/
theorem grid5_isConservativeWeight (c : ∀ {u v : Grid5Vertex}, (u ⟶ v) → ℝ) :
    Quiver.IsConservativeWeight c := by
  rw [Quiver.isConservativeWeight_iff]
  intro u p
  rw [grid5_closed_path_eq_nil p, Quiver.Path.addWeight_nil]

/-- Strong duality for shortest paths on the $5 \times 5$ grid network (`main.tex:843`), via
`Quiver.IsConservativeWeight.shortest_path_strong_duality`. -/
theorem grid5_shortest_path_duality (c : ∀ {u v : Grid5Vertex}, (u ⟶ v) → ℝ) :
    ∃ (p : Quiver.Path grid5NW grid5SE) (π : Grid5Vertex → ℝ),
      Quiver.IsFeasiblePotential c π ∧
      p.addWeight c = π grid5SE - π grid5NW ∧
      (∀ q : Quiver.Path grid5NW grid5SE, p.addWeight c ≤ q.addWeight c) := by
  obtain ⟨p, π, _, _, hfeas, heq, hleast, _⟩ :=
    (grid5_isConservativeWeight c).shortest_path_strong_duality ⟨grid5CanonicalPath⟩
  refine ⟨p, π, hfeas, heq, fun q ↦ ?_⟩
  exact hleast.2 ⟨q, rfl⟩

end

end Papers.arxiv_2503_02173
