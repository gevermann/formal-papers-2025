module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Minimax Estimation Problem for Periodically Correlated Stochastic Processes",
   arXiv:2510.14033, https://arxiv.org/abs/2510.14033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14033.FejerApproximation
public import Papers.arxiv_2510_14033.SpectralUpperBound
public import Papers.arxiv_2510_14033.WhiteNoiseWitness

/-!
# Minimax Linear Estimation for Periodically Correlated Stochastic Processes

This module formalizes the main minimax estimation theorems of Section 3 of Dubovets'ka and
Moklyachuk (`arXiv:2510.14033`, Theorems 3.1 and 3.2, equations `(9)`–`(14)`):

- **Theorem 3.1 (`thm3.1`, lines 185–201)**: `minimax_finFunctional_le`,
  `exists_least_favorable_fin`, and `minimax_finFunctional`, establishing the minimax value
  $P \cdot \nu_N^2 = P \cdot \|Q_N\|$ and the least favorable order-$N$ moving-average sequence
  in $\mathbf{Y}_R \subseteq \mathbf{Y}$.
- **Theorem 3.2 (`thm3.2`, lines 265–276)**: `minimax_infFunctional_le`,
  `exists_least_favorable_inf`, and `minimax_infFunctional`, establishing the infinite-horizon
  minimax value $P \cdot \nu^2 = P \cdot \|Q\|$ under condition `(5)` (`HasFiniteKernelEnergy a`)
  and the least favorable one-sided moving-average sequence in $\mathbf{Y}_R \subseteq \mathbf{Y}$.

## Source correspondence

Corresponds to `New-ArXiv-MinimaxEstimation.tex`
(`arXiv:2510.14033`), Section 3 (lines 185–294).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Real
open MeasureTheory Filter Topology

namespace Papers.arxiv_2510_14033

section MainMinimaxTheorems

private lemma inner_tsum_probL2 (x : ProbL2 whiteNoiseMeasure)
    {f : ℕ → ProbL2 whiteNoiseMeasure} (hf : Summable f) :
    ⟪x, ∑' n : ℕ, f n⟫_ℂ = ∑' n : ℕ, ⟪x, f n⟫_ℂ := by
  rw [← innerSL_apply_apply, ← ((innerSL ℂ x).hasSum hf.hasSum).tsum_eq]
  simp only [innerSL_apply_apply]

/-- Theorem 3.1 upper bound (equation `(11)`, LHS): for every $\varepsilon > 0$, there exists
a causal finite-lag linear estimator $\hat{A}_N \zeta \in H_\zeta(-1)$ achieving
$$\sup_{Z \in \mathbf{Y}} \Delta(Z, \hat{A}_N) \le P \cdot \|Q_N\| + P \cdot \varepsilon.$$ -/
theorem minimax_finFunctional_le {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T) (N : ℕ) (a : ℕ → SeqL2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : Fin M → SeqL2),
      (∀ Z : ℤ → PeriodL2 ℙ T, finCausalEst ℙ hT M c Z ∈ pastSeqSubspace ℙ T Z (-1)) ∧
      (∀ Z ∈ admissibleStationarySeqSet ℙ P T,
        mseFunctional ℙ (finFunctional ℙ hT N a Z) (finCausalEst ℙ hT M c Z) ≤
          P * (‖finKernelOp N a‖ + ε)) := by
  obtain ⟨M, c, hsup⟩ := exists_negTrigPoly_sup_norm_sq_le N a hε
  refine ⟨M, c, fun Z ↦ finCausalEst_mem_pastSeqSubspace ℙ hT M c Z, fun Z hZ ↦ ?_⟩
  exact spectral_mse_upper_bound ℙ hP hT hZ N M a c (by positivity) hsup

/-- Theorem 3.1 lower bound and least favorable sequence (equations `(9)`–`(10)`): there exists
a regular order-$N$ moving-average sequence $Z^* \in \mathbf{Y}_R \subseteq \mathbf{Y}$ such that
for every past-measurable linear estimator $Y \in H_{Z^*}(-1)$,
$$P \cdot \|Q_N\| \le \Delta(Z^*, Y).$$ -/
theorem exists_least_favorable_fin {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T) (N : ℕ) (a : ℕ → SeqL2) :
    ∃ (Z : ℤ → PeriodL2 whiteNoiseMeasure T),
      Z ∈ regularStationarySeqSet whiteNoiseMeasure P T ∧
      ∀ Y ∈ pastSeqSubspace whiteNoiseMeasure T Z (-1),
        P * ‖finKernelOp N a‖ ≤
          mseFunctional whiteNoiseMeasure (finFunctional whiteNoiseMeasure hT N a Z) Y := by
  obtain ⟨g_eig, hg_unit, hg_ev⟩ := exists_unit_eigenvector_finKernelOp N a
  let g : FinSpace N := ((Real.sqrt P : ℝ) : ℂ) • starFin g_eig
  let g_ext : ℕ → SeqL2 := fun p ↦ if h : p ≤ N then g.ofLp ⟨p, Nat.lt_succ_of_le h⟩ else 0
  have hg_summable : Summable (fun p : ℕ ↦ ‖g_ext p‖ ^ 2) := by
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun p hp ↦ ?_
    rw [Finset.mem_range] at hp
    have hnot : ¬ p ≤ N := by omega
    simp [g_ext, hnot]
  have hg_norm_sq : (∑' p : ℕ, ‖g_ext p‖ ^ 2) = P := by
    rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun p hp ↦ by
      rw [Finset.mem_range] at hp
      have hnot : ¬ p ≤ N := by omega
      simp [g_ext, hnot])]
    have hfin : (∑ p ∈ Finset.range (N + 1), ‖g_ext p‖ ^ 2) = ‖g‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range (fun p ↦ ‖g_ext p‖ ^ 2) (N + 1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : i.1 ≤ N := Nat.le_of_lt_succ i.2
      simp [g_ext, hle]
    rw [hfin]
    dsimp only [g]
    rw [norm_smul, norm_starFin, hg_unit, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg P), Real.sq_sqrt hP]
  let Z : ℤ → PeriodL2 whiteNoiseMeasure T := movingAvgSeq hT g_ext hg_summable
  refine ⟨Z, movingAvgSeq_mem_regularStationarySeqSet hT hg_summable hg_norm_sq.le, fun Y hY ↦ ?_⟩
  have htarget (s : ℕ) (hs : s ≤ N) :
      ⟪whiteNoiseVar (s : ℤ), finFunctional whiteNoiseMeasure hT N a Z⟫_ℂ =
        ∑ p : Fin (N + 1), if s ≤ p.1 then
          ⟪starSeq (a p.1), g.ofLp ⟨p.1 - s, by omega⟩⟫_ℂ else 0 := by
    rw [finFunctional_def, inner_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsum_p := summable_slicePairing_terms whiteNoiseMeasure hT (a p.1) (Z p.1)
    rw [slicePairing_def, inner_tsum_probL2 _ hsum_p]
    simp only [inner_smul_right]
    dsimp only [Z]
    simp_rw [pcComponentL2_movingAvgSeq]
    dsimp only [movingAvgComp_def]
    have hinner_n (n : ℕ) :
        ⟪whiteNoiseVar (s : ℤ),
          ∑' r : ℕ, (g_ext r n : ℂ) • whiteNoiseVar ((p.1 : ℤ) - (r : ℤ))⟫_ℂ =
        if s ≤ p.1 then (g_ext (p.1 - s) n : ℂ) else 0 := by
      have hsum_r := summable_movingAvgComp_terms hg_summable (p.1 : ℤ) n
      rw [inner_tsum_probL2 _ hsum_r]
      simp only [inner_smul_right, inner_whiteNoiseVar]
      by_cases hsp : s ≤ p.1
      · rw [ite_eq_left hsp, tsum_eq_single (p.1 - s)]
        · have heq : (s : ℤ) = (p.1 : ℤ) - ((p.1 - s : ℕ) : ℤ) := by omega
          rw [ite_eq_left heq, mul_one]
        · intro r hr
          have hne : (s : ℤ) ≠ (p.1 : ℤ) - (r : ℤ) := by omega
          rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hsp, tsum_eq_single 0]
        · have hne : (s : ℤ) ≠ (p.1 : ℤ) - ((0 : ℕ) : ℤ) := by omega
          rw [ite_eq_right hne, mul_zero]
        · intro r _
          have hne : (s : ℤ) ≠ (p.1 : ℤ) - (r : ℤ) := by omega
          rw [ite_eq_right hne, mul_zero]
    simp_rw [hinner_n]
    by_cases hsp : s ≤ p.1
    · simp only [hsp, ↓reduceIte]
      have hinner_l2 :
          ⟪starSeq (a p.1), g.ofLp ⟨p.1 - s, by omega⟩⟫_ℂ =
            ∑' n : ℕ, (a p.1 n) * (g.ofLp ⟨p.1 - s, by omega⟩ n) := by
        rw [lp.inner_eq_tsum]
        refine tsum_congr fun n ↦ ?_
        simp only [inner, starSeq_apply, star_star, mul_comm]
      rw [hinner_l2]
      refine tsum_congr fun n ↦ ?_
      have hle : p.1 - s ≤ N := by omega
      simp [g_ext, hle]
    · simp only [hsp, ↓reduceIte, mul_zero, tsum_zero]
  have hge := mse_movingAvgSeq_ge_fin hT N a g hg_summable
    (finFunctional whiteNoiseMeasure hT N a Z) htarget hY
  have hquad :
      (⟪finKernelOp N a (starFin g), starFin g⟫_ℂ).re = P * ‖finKernelOp N a‖ := by
    have hstar : starFin g = ((Real.sqrt P : ℝ) : ℂ) • g_eig := by
      apply PiLp.ext
      intro p
      apply lp.ext
      ext n
      simp only [g, starFin_apply, starSeq_apply, WithLp.ofLp_smul, Pi.smul_apply,
        lp.coeFn_smul, smul_eq_mul]
      rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    rw [hstar, map_smul, hg_ev, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hg_unit]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← mul_assoc, Real.mul_self_sqrt hP]
  rw [← hquad]
  exact hge

/-- Theorem 3.1 (`thm3.1`, lines 185–201): minimax optimality and saddle-point value
$P \cdot \nu_N^2 = P \cdot \|Q_N\|$ for the finite-horizon functional $A_N \zeta$. -/
theorem minimax_finFunctional {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T) (N : ℕ) (a : ℕ → SeqL2) :
    (∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (c : Fin M → SeqL2),
      ∀ Z ∈ admissibleStationarySeqSet whiteNoiseMeasure P T,
        mseFunctional whiteNoiseMeasure (finFunctional whiteNoiseMeasure hT N a Z)
          (finCausalEst whiteNoiseMeasure hT M c Z) ≤ P * ‖finKernelOp N a‖ + ε) ∧
    (∃ Z ∈ regularStationarySeqSet whiteNoiseMeasure P T,
      ∀ Y ∈ pastSeqSubspace whiteNoiseMeasure T Z (-1),
        P * ‖finKernelOp N a‖ ≤
          mseFunctional whiteNoiseMeasure (finFunctional whiteNoiseMeasure hT N a Z) Y) := by
  refine ⟨fun ε hε ↦ ?_, exists_least_favorable_fin hP hT N a⟩
  by_cases hP0 : P = 0
  · subst hP0
    obtain ⟨M, c, _, hbound⟩ := minimax_finFunctional_le whiteNoiseMeasure le_rfl hT N a zero_lt_one
    refine ⟨M, c, fun Z hZ ↦ ?_⟩
    have h0 := hbound Z hZ
    simp only [zero_mul] at h0 ⊢
    linarith
  · have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
    obtain ⟨M, c, _, hbound⟩ :=
      minimax_finFunctional_le whiteNoiseMeasure hP hT N a (div_pos hε hP_pos)
    refine ⟨M, c, fun Z hZ ↦ ?_⟩
    have h1 := hbound Z hZ
    have hmul : P * (ε / P) = ε := mul_div_cancel₀ ε hP0
    linarith

/-- Theorem 3.2 upper bound (equation `(13)`): under condition `(5)` (`HasFiniteKernelEnergy a`),
for every $\varepsilon > 0$ there exists a causal finite-lag linear estimator $\hat{A} \zeta$
achieving $\sup_{Z \in \mathbf{Y}} \Delta(Z, \hat{A}) \le P \cdot \|Q\| + \varepsilon$. -/
theorem minimax_infFunctional_le {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T) {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (c : Fin M → SeqL2),
      (∀ Z : ℤ → PeriodL2 ℙ T, finCausalEst ℙ hT M c Z ∈ pastSeqSubspace ℙ T Z (-1)) ∧
      (∀ Z ∈ admissibleStationarySeqSet ℙ P T,
        mseFunctional ℙ (infFunctional ℙ hT a Z) (finCausalEst ℙ hT M c Z) ≤
          P * ‖infKernelOp ha‖ + ε) := by
  by_cases hP0 : P = 0
  · subst hP0
    refine ⟨0, Fin.elim0, fun Z ↦ finCausalEst_mem_pastSeqSubspace ℙ hT 0 Fin.elim0 Z,
      fun Z hZ ↦ ?_⟩
    have hdiff := norm_infFunctional_sub_finFunctional_le ℙ hT ha hZ 0
    simp only [Real.sqrt_zero, mul_zero] at hdiff
    have hfin0 : ‖finFunctional ℙ hT 0 a Z‖ = 0 := by
      rw [finFunctional_def, Fin.sum_univ_one]
      have h1 := norm_slicePairing_le ℙ hT (a 0) (Z 0)
      have hZ0 : ‖Z 0‖ = 0 := sq_eq_zero_iff.mp (le_antisymm (hZ.2 0) (sq_nonneg _))
      rw [hZ0, mul_zero] at h1
      exact le_antisymm h1 (norm_nonneg _)
    have hinf0 : infFunctional ℙ hT a Z = 0 := by
      have hle : ‖infFunctional ℙ hT a Z‖ ≤ 0 := by
        calc
          ‖infFunctional ℙ hT a Z‖
            = ‖(infFunctional ℙ hT a Z - finFunctional ℙ hT 0 a Z) +
                finFunctional ℙ hT 0 a Z‖ := by congr 1; abel
          _ ≤ ‖infFunctional ℙ hT a Z - finFunctional ℙ hT 0 a Z‖ +
                ‖finFunctional ℙ hT 0 a Z‖ := norm_add_le _ _
          _ ≤ 0 + 0 := add_le_add hdiff hfin0.le
          _ = 0 := add_zero 0
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    simp [mseFunctional_def, finCausalEst_def, hinf0, hε.le]
  have hP_pos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
  let ε₁ : ℝ := min ε (2 * P)
  have hε₁_pos : 0 < ε₁ := lt_min hε (by positivity)
  have hε₁_le_ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁_le_2P : ε₁ ≤ 2 * P := min_le_right _ _
  let δ : ℝ := min 1 (ε / (4 * Real.sqrt (P * ‖infKernelOp ha‖ + P + 1) + 4))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hnorm_lim := Metric.tendsto_atTop.mp (tendsto_finKernelOp_norm ha)
    (ε₁ / (4 * P)) (div_pos hε₁_pos (by positivity))
  obtain ⟨N₁, hN₁⟩ := hnorm_lim
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' p : ℕ, ‖a (p + (N + 1))‖) atTop (nhds 0) := by
    have heq (N : ℕ) :
        (∑' p : ℕ, ‖a (p + (N + 1))‖) =
          (∑' p : ℕ, ‖a p‖) - ∑ i ∈ Finset.range (N + 1), ‖a i‖ := by
      linarith [ha.1.sum_add_tsum_nat_add (N + 1)]
    simp_rw [heq]
    have hpart : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1), ‖a i‖)
        atTop (nhds (∑' i : ℕ, ‖a i‖)) :=
      ha.1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := ∑' p : ℕ, ‖a p‖)).sub hpart
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htail_lim
    (δ / Real.sqrt P) (div_pos hδ_pos (Real.sqrt_pos.mpr hP_pos))
  let N : ℕ := max N₁ N₂
  obtain ⟨M, c, hmem, hfin_bound⟩ :=
    minimax_finFunctional_le ℙ hP hT N a (ε := ε₁ / (4 * P)) (div_pos hε₁_pos (by positivity))
  refine ⟨M, c, hmem, fun Z hZ ↦ ?_⟩
  have hQN_le : ‖finKernelOp N a‖ ≤ ‖infKernelOp ha‖ + ε₁ / (4 * P) := by
    have hdist := hN₁ N (le_max_left N₁ N₂)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  have hmul1 : P * (ε₁ / (4 * P)) = ε₁ / 4 := by field_simp [hP0]
  have hPQ : P * ‖finKernelOp N a‖ ≤ P * ‖infKernelOp ha‖ + ε₁ / 4 := by
    calc
      P * ‖finKernelOp N a‖ ≤ P * (‖infKernelOp ha‖ + ε₁ / (4 * P)) := by gcongr
      _ = P * ‖infKernelOp ha‖ + ε₁ / 4 := by rw [mul_add, hmul1]
  have hfin_Z1 :
      ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ ^ 2 ≤
        P * ‖infKernelOp ha‖ + ε₁ / 2 := by
    have h1 := hfin_bound Z hZ
    rw [mseFunctional_def, mul_add, hmul1] at h1
    linarith
  have hfin_Z :
      ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ ^ 2 ≤
        P * ‖infKernelOp ha‖ + ε / 2 := by
    linarith
  have htail_Z : ‖infFunctional ℙ hT a Z - finFunctional ℙ hT N a Z‖ ≤ δ := by
    have hdist := hN₂ N (le_max_right N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)] at hdist
    have h1 := norm_infFunctional_sub_finFunctional_le ℙ hT ha hZ N
    have h2 : (∑' p : ℕ, ‖a (p + (N + 1))‖) * Real.sqrt P ≤ δ :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hP_pos)).mp hdist.le
    exact h1.trans h2
  have hsqrt_bound :
      ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ ≤
        Real.sqrt (P * ‖infKernelOp ha‖ + P + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    linarith
  rw [mseFunctional_def]
  have htri :
      ‖infFunctional ℙ hT a Z - finCausalEst ℙ hT M c Z‖ ≤
        ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ + δ := by
    calc
      ‖infFunctional ℙ hT a Z - finCausalEst ℙ hT M c Z‖
        = ‖(finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z) +
            (infFunctional ℙ hT a Z - finFunctional ℙ hT N a Z)‖ := by
          congr 1; abel
      _ ≤ ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ +
            ‖infFunctional ℙ hT a Z - finFunctional ℙ hT N a Z‖ := norm_add_le _ _
      _ ≤ ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ + δ := by gcongr
  have hδ_le2 : δ ≤ ε / (4 * Real.sqrt (P * ‖infKernelOp ha‖ + P + 1) + 4) := min_le_right _ _
  have hδ_mul : δ * (4 * Real.sqrt (P * ‖infKernelOp ha‖ + P + 1) + 4) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp hδ_le2
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  calc
    ‖infFunctional ℙ hT a Z - finCausalEst ℙ hT M c Z‖ ^ 2
      ≤ (‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ + δ) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact htri)
    _ = ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ ^ 2 +
          δ * (2 * ‖finFunctional ℙ hT N a Z - finCausalEst ℙ hT M c Z‖ + δ) := by ring
    _ ≤ (P * ‖infKernelOp ha‖ + ε / 2) +
          δ * (2 * Real.sqrt (P * ‖infKernelOp ha‖ + P + 1) + 1) := by
        gcongr
    _ ≤ P * ‖infKernelOp ha‖ + ε := by
        nlinarith [hδ_pos, hδ_mul]

/-- Theorem 3.2 lower bound and least favorable sequence (equation `(14)`): there exists a
regular one-sided moving-average sequence $Z^* \in \mathbf{Y}_R \subseteq \mathbf{Y}$ such that
for every past-measurable linear estimator $Y \in H_{Z^*}(-1)$,
$$P \cdot \|Q\| \le \Delta(Z^*, Y).$$ -/
theorem exists_least_favorable_inf {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T)
    {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    ∃ (Z : ℤ → PeriodL2 whiteNoiseMeasure T),
      Z ∈ regularStationarySeqSet whiteNoiseMeasure P T ∧
      ∀ Y ∈ pastSeqSubspace whiteNoiseMeasure T Z (-1),
        P * ‖infKernelOp ha‖ ≤
          mseFunctional whiteNoiseMeasure (infFunctional whiteNoiseMeasure hT a Z) Y := by
  obtain ⟨g_eig, hg_unit, hg_ev⟩ := exists_unit_eigenvector_infKernelOp ha
  let g : StateSpace := ((Real.sqrt P : ℝ) : ℂ) • starState g_eig
  have hg_summable : Summable (fun p : ℕ ↦ ‖g p‖ ^ 2) := by
    refine ((lp.memℓp g).summable (by simp)).congr fun p ↦ ?_
    simp
  have hg_norm_sq : (∑' p : ℕ, ‖g p‖ ^ 2) = P := by
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by simp
    have hlp : (∑' p : ℕ, ‖g p‖ ^ 2) = ‖g‖ ^ 2 := by
      rw [← Real.rpow_two, h2, lp.norm_rpow_eq_tsum (by simp)]
      refine tsum_congr fun p ↦ ?_
      simp
    rw [hlp]
    dsimp only [g]
    rw [norm_smul, norm_starState, hg_unit, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg P), Real.sq_sqrt hP]
  let Z : ℤ → PeriodL2 whiteNoiseMeasure T := movingAvgSeq hT (fun p ↦ g p) hg_summable
  have hZ_mem := movingAvgSeq_mem_regularStationarySeqSet hT hg_summable hg_norm_sq.le
  refine ⟨Z, hZ_mem, fun Y hY ↦ ?_⟩
  have htarget (s : ℕ) :
      ⟪whiteNoiseVar (s : ℤ), infFunctional whiteNoiseMeasure hT a Z⟫_ℂ =
        ∑' p : ℕ, if s ≤ p then ⟪starSeq (a p), g (p - s)⟫_ℂ else 0 := by
    have hsum_inf := summable_infFunctional_terms whiteNoiseMeasure hT ha hZ_mem.1
    rw [infFunctional_def, inner_tsum_probL2 _ hsum_inf]
    refine tsum_congr fun p ↦ ?_
    have hsum_p := summable_slicePairing_terms whiteNoiseMeasure hT (a p) (Z p)
    rw [slicePairing_def, inner_tsum_probL2 _ hsum_p]
    simp only [inner_smul_right]
    dsimp only [Z]
    simp_rw [pcComponentL2_movingAvgSeq]
    dsimp only [movingAvgComp_def]
    have hinner_n (n : ℕ) :
        ⟪whiteNoiseVar (s : ℤ),
          ∑' r : ℕ, (g r n : ℂ) • whiteNoiseVar ((p : ℤ) - (r : ℤ))⟫_ℂ =
        if s ≤ p then (g (p - s) n : ℂ) else 0 := by
      have hsum_r := summable_movingAvgComp_terms hg_summable (p : ℤ) n
      rw [inner_tsum_probL2 _ hsum_r]
      simp only [inner_smul_right, inner_whiteNoiseVar]
      by_cases hsp : s ≤ p
      · rw [ite_eq_left hsp, tsum_eq_single (p - s)]
        · have heq : (s : ℤ) = (p : ℤ) - ((p - s : ℕ) : ℤ) := by omega
          rw [ite_eq_left heq, mul_one]
        · intro r hr
          have hne : (s : ℤ) ≠ (p : ℤ) - (r : ℤ) := by omega
          rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hsp, tsum_eq_single 0]
        · have hne : (s : ℤ) ≠ (p : ℤ) - ((0 : ℕ) : ℤ) := by omega
          rw [ite_eq_right hne, mul_zero]
        · intro r _
          have hne : (s : ℤ) ≠ (p : ℤ) - (r : ℤ) := by omega
          rw [ite_eq_right hne, mul_zero]
    simp_rw [hinner_n]
    by_cases hsp : s ≤ p
    · simp only [hsp, ↓reduceIte]
      have hinner_l2 :
          ⟪starSeq (a p), g (p - s)⟫_ℂ =
            ∑' n : ℕ, (a p n) * (g (p - s) n) := by
        rw [lp.inner_eq_tsum]
        refine tsum_congr fun n ↦ ?_
        simp only [inner, starSeq_apply, star_star, mul_comm]
      rw [hinner_l2]
    · simp only [hsp, ↓reduceIte, mul_zero, tsum_zero]
  have hge := mse_movingAvgSeq_ge_inf hT ha g hg_summable
    (infFunctional whiteNoiseMeasure hT a Z) htarget hY
  have hquad :
      (⟪infKernelOp ha (starState g), starState g⟫_ℂ).re = P * ‖infKernelOp ha‖ := by
    have hstar : starState g = ((Real.sqrt P : ℝ) : ℂ) • g_eig := by
      apply lp.ext
      ext p n
      simp only [g, starState_apply, starSeq_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal]
    rw [hstar, map_smul, hg_ev, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_self_eq_norm_sq_to_K, hg_unit]
    simp only [Complex.coe_algebraMap, Complex.ofReal_one, one_pow, mul_one,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← mul_assoc, Real.mul_self_sqrt hP]
  rw [← hquad]
  exact hge

/-- Theorem 3.2 (`thm3.2`, lines 265–276): minimax optimality and saddle-point value
$P \cdot \nu^2 = P \cdot \|Q\|$ for the infinite-horizon functional $A \zeta$. -/
theorem minimax_infFunctional {P T : ℝ} (hP : 0 ≤ P) (hT : 0 < T)
    {a : ℕ → SeqL2} (ha : HasFiniteKernelEnergy a) :
    (∀ ε : ℝ, 0 < ε → ∃ (M : ℕ) (c : Fin M → SeqL2),
      ∀ Z ∈ admissibleStationarySeqSet whiteNoiseMeasure P T,
        mseFunctional whiteNoiseMeasure (infFunctional whiteNoiseMeasure hT a Z)
          (finCausalEst whiteNoiseMeasure hT M c Z) ≤ P * ‖infKernelOp ha‖ + ε) ∧
    (∃ Z ∈ regularStationarySeqSet whiteNoiseMeasure P T,
      ∀ Y ∈ pastSeqSubspace whiteNoiseMeasure T Z (-1),
        P * ‖infKernelOp ha‖ ≤
          mseFunctional whiteNoiseMeasure (infFunctional whiteNoiseMeasure hT a Z) Y) :=
  ⟨fun _ hε ↦
    let ⟨M, c, _, hbound⟩ := minimax_infFunctional_le whiteNoiseMeasure hP hT ha hε
    ⟨M, c, hbound⟩,
   exists_least_favorable_inf hP hT ha⟩

end MainMinimaxTheorems

end Papers.arxiv_2510_14033
