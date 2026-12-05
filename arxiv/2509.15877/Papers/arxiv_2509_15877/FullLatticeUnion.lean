module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josef Dick, Friedrich Pillichshammer, "The
   star discrepancy of a union of randomly digitally shifted Korobov polynomial lattice point
   sets depends polynomially on the dimension", arXiv:2509.15877 (v2),
   https://arxiv.org/abs/2509.15877, DOI: https://doi.org/10.1016/j.jco.2026.102032. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_15877.CoarseGridBennett
public import Papers.arxiv_2509_15877.FullLatticeVariance

/-!
# Star Discrepancy of Full Korobov Polynomial Lattice Unions (`arXiv:2509.15877v2`)

High-probability star-discrepancy bounds under Walsh pair-correlation hypotheses and main
theorem for the union of all $2^m$ base-$2$ Korobov polynomial lattice point sets modulo an
irreducible polynomial $p \in \mathbb{Z}_2[x]$ of degree $m$, each shifted by an independent
uniform depth-$m$ digital shift, in `Papers.«arxiv-2509.15877»` (`Lat_Star_Dis_acc.tex`,
Section 1.2 `\label{thm2}` and Section 2.4 `\label{sec:main2}`).

## Main declarations

* Coarse-grid Walsh cancellation & general union bounds (`Section 2.4`, `\label{lem_Pgen}`):
  `dyadicClosedGrid_pred_subset`, `dyadicClosedGridCube_pred_subset`,
  `dyadicBoxWalshCoeff_eq_zero_of_coarse`, `lem_Pgen_of_coarse_walsh_bound`,
  `lem_Pgen_shiftTupleMeasure_of_coarse_walsh_bound`, `lem_Pgen_of_coarse_walsh_bound_explicit`,
  `lem_Pgen_shiftTupleMeasure_of_coarse_walsh_bound_explicit`, `lem_Pgen_of_walsh_bound`,
  `lem_Pgen_shiftTupleMeasure_of_walsh_bound`.
* Full Korobov family & multiset union (`Section 1.2`, `\label{defP2}`):
  `fullKorobovFamily`, `fullKorobovUnion`, `fullKorobovUnionMultiset`,
  `fullKorobovUnion_mem_dyadicGridCube`, `fullKorobovUnionMultiset_eq_map`,
  `card_fullKorobovUnionMultiset`.
* Dual-lattice root bound & counterexamples (`Section 2.4`, `\label{lem_Kp}`):
  `walshPairCorrelationSum_fullKorobovFamily_eq_card`, `lem_Kp_walshPairCorrelationSum_le_pred`,
  `lem_Kp_walshPairCorrelationSum_le`, `lem_Kp_zero_freq_counterexample`,
  `lem_Kp_high_freq_counterexample`.
* Main Theorem 1.3, decimal corollary, witness & shift existence (`Section 1.2`, `\label{thm2}`):
  `starDiscrepancy_fullKorobovUnion_prob_ge`, `starDiscrepancy_fullKorobovUnion_le_prob_ge`,
  `thm2_fullKorobovUnion`, `thm2_fullKorobovUnion_decimal`, `thm2_intended_domain_witness`,
  `exists_shifts_fullKorobovUnion_starDiscrepancy_le_of_delta`,
  `exists_shifts_fullKorobovUnion_starDiscrepancy_le`.

## Formalization notes

* Lemma 2.6 (`\label{lem_Pgen}`, `Lat_Star_Dis_acc.tex`, Section 2.4, `arXiv:2509.15877v2`): holds
  for $1 \le m, 1 \le s$ under $\{0, \dots, 2^{m-1}\}^s \setminus \{\bm{0}\}$
  (`lem_Pgen_of_coarse_walsh_bound`) via coarse-grid discretization at depth $m - 1$
  (`dyadicBoxWalshCoeff_eq_zero_of_coarse`); `lem_Pgen_of_walsh_bound` follows immediately.
* Lemma 2.7 (`\label{lem_Kp}`, `Lat_Star_Dis_acc.tex`, Section 2.4, `arXiv:2509.15877v2`): the
  display omits subscript $\bm{k}$ on $\mathrm{wal}$ and $\bm{k} \in \{0, \dots, 2^m - 1\}^s
  \setminus
  \{\bm{0}\}$; at $m = 2, s = 2, p(x) = x^2 + x + 1$, $\bm{k} = \bm{0}$
  (`lem_Kp_zero_freq_counterexample`) and $\bm{k} = (4, 0)$ (`lem_Kp_high_freq_counterexample`)
  both give $4 > 2 = s$.
-/

public section

namespace Papers.arxiv_2509_15877

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Polynomial Papers.arxiv_2509_15877

/-! ### 1. High-Probability Star-Discrepancy Bounds Under Coarse and Full Walsh Hypotheses -/

/-- Monotonicity of `dyadicClosedGrid` from depth $m - 1$ to depth $m$ for $m \ge 1$. -/
theorem dyadicClosedGrid_pred_subset {m : ℕ} (hm : 1 ≤ m) :
    dyadicClosedGrid (m - 1) ⊆ dyadicClosedGrid m := by
  intro x hx; rcases exists_nat_le_of_mem_dyadicClosedGrid.mp hx with ⟨u, hu, rfl⟩
  have hm_eq : m = (m - 1) + 1 := by omega
  refine exists_nat_le_of_mem_dyadicClosedGrid.mpr ⟨2 * u, by rw [hm_eq, pow_succ]; omega, ?_⟩
  nth_rw 2 [hm_eq]; rw [pow_succ]; push_cast; field_simp
/-- Monotonicity of `dyadicClosedGridCube` from depth $m - 1$ to depth $m$ for $m \ge 1$. -/
theorem dyadicClosedGridCube_pred_subset {m s : ℕ} (hm : 1 ≤ m) :
    dyadicClosedGridCube (m - 1) s ⊆ dyadicClosedGridCube m s := fun _ hb ↦
  mem_dyadicClosedGridCube_iff_forall.mpr fun j ↦
    dyadicClosedGrid_pred_subset hm (mem_dyadicClosedGridCube_iff_forall.mp hb j)

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ u : ℕ, ∑ w ∈ Finset.range (2 * u), f w = ∑ v ∈ Finset.range u, (f (2 * v) + f (2 * v + 1))
  | 0 => by simp
  | u + 1 => by
    rw [show 2 * (u + 1) = 2 * u + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f u, Finset.sum_range_succ, add_assoc]

/-- High-frequency cancellation of univariate dyadic box Walsh coefficients on coarse endpoints:
for $1 \le m$, $b \in \overline{\mathbb{Q}}_{2^{m-1}}$, and $2^{m-1} \le k < 2^m$, we have
`dyadicBoxWalshCoeff m k b = 0`. -/
theorem dyadicBoxWalshCoeff_eq_zero_of_coarse {m k : ℕ} (hm : 1 ≤ m)
    {b : ℝ} (hb : b ∈ dyadicClosedGrid (m - 1)) (hk_lo : 2 ^ (m - 1) ≤ k) (hk_hi : k < 2 ^ m) :
    dyadicBoxWalshCoeff m k b = 0 := by
  rcases exists_nat_le_of_mem_dyadicClosedGrid.mp hb with ⟨u, _, rfl⟩
  have hm_eq : m = (m - 1) + 1 := by omega
  have hpow_m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by nth_rw 1 [hm_eq]; rw [pow_succ]; ring
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hposm : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [dyadicBoxWalshCoeff_def, show Nat.floor ((u : ℝ) / (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ m) = 2 * u by
    rw [hpow_m, show (u : ℝ) / (2 : ℝ) ^ (m - 1) * (2 * (2 : ℝ) ^ (m - 1)) = ((2 * u : ℕ) : ℝ) by
      push_cast; field_simp [hpos1.ne'], Nat.floor_natCast], sum_range_two_mul]
  suffices hzero : ∀ v ∈ Finset.range u, dyadicWalsh k (((2 * v : ℕ) : ℝ) / (2 : ℝ) ^ m) +
      dyadicWalsh k (((2 * v + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) = 0 by
    rw [Finset.sum_eq_zero hzero, mul_zero]
  intro v _; apply Complex.ofReal_injective; push_cast; rw [coe_dyadicWalsh, coe_dyadicWalsh]
  let k' : ℕ := k - 2 ^ (m - 1)
  have hk_split : k = 1 * 2 ^ (m - 1) + k' := by omega
  have hk'_lt : k' < 2 ^ (m - 1) := by
    have : 2 ^ m = 2 * 2 ^ (m - 1) := by nth_rw 1 [hm_eq]; rw [pow_succ]; ring
    omega
  set x₀ : ℝ := (2 * (v : ℝ)) / (2 : ℝ) ^ m; set x₁ : ℝ := (2 * (v : ℝ) + 1) / (2 : ℝ) ^ m
  have hcell0_lo : (v : ℝ) / ((2 : ℕ) : ℝ) ^ (m - 1) ≤ x₀ :=
    le_of_eq (by dsimp only [x₀]; rw [Nat.cast_ofNat, hpow_m]; field_simp [hpos1.ne'])
  have hcell0_hi : x₀ < ((v + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (m - 1) := by
    dsimp only [x₀]; rw [Nat.cast_ofNat, hpow_m, div_lt_div_iff₀ (by positivity) hpos1]
    push_cast; nlinarith
  have hcell1_lo : (v : ℝ) / ((2 : ℕ) : ℝ) ^ (m - 1) ≤ x₁ := by
    dsimp only [x₁]; rw [Nat.cast_ofNat, hpow_m, div_le_div_iff₀ hpos1 (by positivity)]; nlinarith
  have hcell1_hi : x₁ < ((v + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (m - 1) := by
    dsimp only [x₁]; rw [Nat.cast_ofNat, hpow_m, div_lt_div_iff₀ (by positivity) hpos1]
    push_cast; nlinarith
  have hk'_eq : QMC.walsh 2 k' x₀ = QMC.walsh 2 k' x₁ := by
    rw [QMC.walsh_eq_on_cell (b := 2) (by norm_num) hk'_lt hcell0_lo hcell0_hi,
      QMC.walsh_eq_on_cell (b := 2) (by norm_num) hk'_lt hcell1_lo hcell1_hi]
  have hs0_lo : ((v * 2 + 0 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ ((m - 1) + 1) ≤ x₀ :=
    le_of_eq (by dsimp only [x₀]; rw [← hm_eq, Nat.cast_ofNat]; push_cast; ring)
  have hs0_hi : x₀ < ((v * 2 + 0 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ ((m - 1) + 1) := by
    dsimp only [x₀]; rw [← hm_eq, Nat.cast_ofNat, div_lt_div_iff₀ hposm hposm]; push_cast; nlinarith
  have hs1_lo : ((v * 2 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ ((m - 1) + 1) ≤ x₁ :=
    le_of_eq (by dsimp only [x₁]; rw [← hm_eq, Nat.cast_ofNat]; push_cast; ring)
  have hs1_hi : x₁ < ((v * 2 + 1 + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ ((m - 1) + 1) := by
    dsimp only [x₁]; rw [← hm_eq, Nat.cast_ofNat, div_lt_div_iff₀ hposm hposm]; push_cast; nlinarith
  have htop0 := QMC.walsh_single_digit_cell (b := 2) (κ := 1) (d := m - 1) (c := v) (r := 0)
    (by norm_num) (by norm_num) (by norm_num) hs0_lo hs0_hi
  have htop1 := QMC.walsh_single_digit_cell (b := 2) (κ := 1) (d := m - 1) (c := v) (r := 1)
    (by norm_num) (by norm_num) (by norm_num) hs1_lo hs1_hi
  have hroot_sum : (1 : ℂ) + QMC.walshRoot 2 = 0 := by
    have hs := QMC.sum_walshRoot_pow (b := 2) (m := 1) (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hs; simpa using hs
  rw [hk_split, QMC.walsh_mul_top_digit (by norm_num) hk'_lt x₀,
    QMC.walsh_mul_top_digit (by norm_num) hk'_lt x₁, htop0, htop1, hk'_eq]
  simp only [mul_zero, pow_zero, mul_one, pow_one, ← add_mul, hroot_sum, zero_mul]

private lemma integral_sq_shiftedDiscrepancySum_le_div_four_of_coarse
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ} (hm : 1 ≤ m)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB_coarse : ∀ k ∈ coarseNonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {b : Fin s → ℝ} (hb_coarse : b ∈ dyadicClosedGridCube (m - 1) s) :
    ∫ ω, (shiftedDiscrepancySum m P (fun r ↦ σ r ω)
      (NumberTheory.BracketingCover.anchoredBox b)) ^ 2 ∂μ ≤ B / 4 := by
  have hb : b ∈ dyadicClosedGridCube m s := dyadicClosedGridCube_pred_subset hm hb_coarse
  have hvanish : ∀ k ∈ nonzeroFreqCube m s, k ∉ nonzeroFreqCube (m - 1) s →
      dyadicBoxWalshCoeffMulti m k b = 0 := by
    intro k hk hnot; rcases mem_nonzeroFreqCube_iff.mp hk with ⟨hk_ne, hk_lt⟩
    rw [mem_nonzeroFreqCube_iff, not_and_or] at hnot; rcases hnot with hk0 | hge
    · exact absurd hk_ne hk0
    · push Not at hge; rcases hge with ⟨j₀, hj₀⟩; rw [dyadicBoxWalshCoeffMulti_def]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (dyadicBoxWalshCoeff_eq_zero_of_coarse hm
        (mem_dyadicClosedGridCube_iff_forall.mp hb_coarse j₀) hj₀ (hk_lt j₀))
  have hsub_pred : nonzeroFreqCube (m - 1) s ⊆ nonzeroFreqCube m s := fun k hk ↦ by
    rcases mem_nonzeroFreqCube_iff.mp hk with ⟨hk_ne, hk_lt⟩
    exact coarseNonzeroFreqCube_subset_nonzeroFreqCube hm
      (mem_coarseNonzeroFreqCube_iff.mpr ⟨hk_ne, fun j ↦ (hk_lt j).le⟩)
  rw [integral_sq_shiftedDiscrepancySum_eq hP hσ_meas hσ_unif h_indep hb,
    (Finset.sum_subset hsub_pred fun k hk hnot ↦ by
      rw [hvanish k hk hnot, zero_pow two_ne_zero, zero_mul]).symm]
  have hsq_restrict : ∑ k ∈ nonzeroFreqCube (m - 1) s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 =
      ∑ k ∈ nonzeroFreqCube m s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 :=
    Finset.sum_subset hsub_pred fun k hk hnot ↦ by rw [hvanish k hk hnot, zero_pow two_ne_zero]
  calc
    ∑ k ∈ nonzeroFreqCube (m - 1) s,
        (dyadicBoxWalshCoeffMulti m k b) ^ 2 * walshPairCorrelationSum m P k
      ≤ ∑ k ∈ nonzeroFreqCube (m - 1) s, (dyadicBoxWalshCoeffMulti m k b) ^ 2 * B := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rcases mem_nonzeroFreqCube_iff.mp hk with ⟨hk_ne, hk_lt⟩
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB_coarse k
          (mem_coarseNonzeroFreqCube_iff.mpr ⟨hk_ne, fun j ↦ (hk_lt j).le⟩))) (sq_nonneg _)
    _ = (∑ k ∈ nonzeroFreqCube (m - 1) s, (dyadicBoxWalshCoeffMulti m k b) ^ 2) * B :=
        (Finset.sum_mul _ _ B).symm
    _ = B * ((∏ j : Fin s, b j) * (1 - ∏ j : Fin s, b j)) := by
        rw [hsq_restrict, sum_nonzeroFreqCube_dyadicBoxWalshCoeffMulti_sq hb, mul_comm]
    _ ≤ B / 4 := by set u : ℝ := ∏ j : Fin s, b j; nlinarith [sq_nonneg (u - 1 / 2)]

/-- High-probability star-discrepancy bound for a union of $2^m$ independently digitally shifted
point sets $P_1, \dots, P_{2^m} \subseteq [0, 1)^s$ (`1 ≤ m`, `1 ≤ s`) under the coarse-frequency
Walsh pair-correlation hypothesis $\bm{k} \in \{0, \dots, 2^{m-1}\}^s \setminus \{\bm{0}\}$. -/
theorem lem_Pgen_of_coarse_walsh_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {B : ℝ} (hB_coarse : ∀ k ∈ coarseNonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      (∀ idx, shiftedPointSetUnion m P (fun r ↦ σ r ω) idx ∈ unitCube s) ∧
      NumberTheory.BracketingCover.starDiscrepancy
        (shiftedPointSetUnion m P (fun r ↦ σ r ω)) ≤
        bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m + (s : ℝ) / (2 : ℝ) ^ m} := by
  obtain ⟨k₀, hk₀⟩ := coarseNonzeroFreqCube_nonempty (m := m) hs
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB_coarse k₀ hk₀)
  let fX : (Fin s → ℝ) → Fin (2 ^ m) → Ω → ℝ := fun b r ω ↦
    signedLocalDiscrepancy (digitalShiftPointSet m (P r) (σ r ω))
      (NumberTheory.BracketingCover.anchoredBox b)
  have hX_indep : ∀ b : Fin s → ℝ, ProbabilityTheory.iIndepFun (fX b) μ := fun b ↦
    h_indep.comp (fun r u ↦ signedLocalDiscrepancy (digitalShiftPointSet m (P r) u)
      (NumberTheory.BracketingCover.anchoredBox b))
      (fun r ↦ measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m (P r) b)
  have hX_meas : ∀ b : Fin s → ℝ, ∀ r ∈ (Finset.univ : Finset (Fin (2 ^ m))),
      Measurable (fX b r) := fun b r _ ↦
    (measurable_signedLocalDiscrepancy_digitalShiftPointSet_anchoredBox m (P r) b).comp (hσ_meas r)
  rcases eq_or_lt_of_le hm with rfl | hm_gt1
  · have hB_full : ∀ k ∈ nonzeroFreqCube 1 s, |walshPairCorrelationSum 1 P k| ≤ B := by
      rwa [← coarseNonzeroFreqCube_one s]
    have hconc := measureReal_forall_abs_sum_le_bernsteinThreshold
      (dyadicClosedGridCube 1 s) (Nat.one_le_pow s _ (by positivity))
      (card_dyadicClosedGridCube 1 s).le Finset.univ hB0 hδ0 hδ1
      (fun b _ ↦ hX_indep b) (fun b _ ↦ hX_meas b)
      (fun b hb r _ ↦ integral_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero
        (hσ_meas r).aemeasurable (hσ_unif r) (hP r) hb)
      (fun b hb r _ ↦ Filter.Eventually.of_forall fun ω ↦
        abs_signedLocalDiscrepancy_anchoredBox_le_one _
          (mem_closedUnitCube_of_mem_dyadicClosedGridCube hb))
      (fun b hb ↦ by
        rw [sum_integral_sq_signedLocalDiscrepancy_eq_integral_sq_shiftedDiscrepancySum
          hP hσ_meas hσ_unif h_indep hb]
        have hle := integral_sq_shiftedDiscrepancySum_le le_rfl hs hP hσ_meas hσ_unif h_indep
          hB_full hb
        exact hle.1.trans hle.2)
    refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine ⟨fun idx ↦ shiftedPointSetUnion_mem_unitCube hP _ idx, ?_⟩
    refine (starDiscrepancy_shiftedPointSetUnion_le 1 P (fun r ↦ σ r ω)).trans ?_
    gcongr; rw [Finset.sup'_le_iff]; intro b hb
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ 1), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hω b hb) (by positivity)
  · have hm2 : 2 ≤ m := by omega
    rcases le_or_gt ((2 : ℝ) ^ m)
        (bernsteinThreshold ((2 ^ m + 1) ^ s) B δ + (s : ℝ)) with hge | hlt
    · have hone_le : 1 ≤ bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m +
          (s : ℝ) / (2 : ℝ) ^ m := by rw [← add_div, one_le_div (by positivity)]; exact hge
      have huniv_eq : {ω |
          (∀ idx, shiftedPointSetUnion m P (fun r ↦ σ r ω) idx ∈ unitCube s) ∧
          NumberTheory.BracketingCover.starDiscrepancy
            (shiftedPointSetUnion m P (fun r ↦ σ r ω)) ≤
            bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m + (s : ℝ) / (2 : ℝ) ^ m} =
          Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨fun idx ↦ shiftedPointSetUnion_mem_unitCube hP _ idx,
          (NumberTheory.BracketingCover.starDiscrepancy_le_one _).trans hone_le⟩
      rw [huniv_eq, probReal_univ]; exact hδ1.le
    · have hconc := measureReal_forall_abs_sum_le_bernsteinThreshold_sub_of_coarse
        (dyadicClosedGridCube (m - 1) s) hm2 hs (card_dyadicClosedGridCube (m - 1) s).le
        Finset.univ hB0 hδ0 hδ1 hlt (fun b _ ↦ hX_indep b) (fun b _ ↦ hX_meas b)
        (fun b hb r _ ↦ integral_signedLocalDiscrepancy_digitalShiftPointSet_eq_zero
          (hσ_meas r).aemeasurable (hσ_unif r) (hP r) (dyadicClosedGridCube_pred_subset hm hb))
        (fun b hb r _ ↦ Filter.Eventually.of_forall fun ω ↦
          abs_signedLocalDiscrepancy_anchoredBox_le_one _
            (mem_closedUnitCube_of_mem_dyadicClosedGridCube
              (dyadicClosedGridCube_pred_subset hm hb)))
        (fun b hb ↦ by
          rw [sum_integral_sq_signedLocalDiscrepancy_eq_integral_sq_shiftedDiscrepancySum
            hP hσ_meas hσ_unif h_indep (dyadicClosedGridCube_pred_subset hm hb)]
          exact integral_sq_shiftedDiscrepancySum_le_div_four_of_coarse
            hm hP hσ_meas hσ_unif h_indep hB0 hB_coarse hb)
      refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      refine ⟨fun idx ↦ shiftedPointSetUnion_mem_unitCube hP _ idx, ?_⟩
      have hsup_le : (dyadicClosedGridCube (m - 1) s).sup'
          (dyadicClosedGridCube_nonempty (m - 1) s)
          (fun b ↦ |signedLocalDiscrepancy (shiftedPointSetUnion m P (fun r ↦ σ r ω))
            (NumberTheory.BracketingCover.anchoredBox b)|) ≤
          (bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - (s : ℝ)) / (2 : ℝ) ^ m := by
        rw [Finset.sup'_le_iff]; intro b hb
        rw [signedLocalDiscrepancy_shiftedPointSetUnion, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ m), one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hω b hb) (by positivity)
      have hpow_m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        nth_rw 1 [hm_eq]; rw [pow_succ]; ring
      have hmesh_eq : (s : ℝ) / (2 : ℝ) ^ (m - 1) = (2 * (s : ℝ)) / (2 : ℝ) ^ m := by
        rw [hpow_m]; field_simp [show (2 : ℝ) ^ (m - 1) ≠ 0 by positivity]
      calc
        NumberTheory.BracketingCover.starDiscrepancy (shiftedPointSetUnion m P (fun r ↦ σ r ω))
          ≤ (dyadicClosedGridCube (m - 1) s).sup' (dyadicClosedGridCube_nonempty (m - 1) s)
              (fun b ↦ |signedLocalDiscrepancy (shiftedPointSetUnion m P (fun r ↦ σ r ω))
                (NumberTheory.BracketingCover.anchoredBox b)|) + (s : ℝ) / (2 : ℝ) ^ (m - 1) :=
            starDiscrepancy_le_sup_dyadicClosedGridCube_add (m := m - 1) _
        _ ≤ (bernsteinThreshold ((2 ^ m + 1) ^ s) B δ - (s : ℝ)) / (2 : ℝ) ^ m +
              (2 * (s : ℝ)) / (2 : ℝ) ^ m := by rw [← hmesh_eq]; gcongr
        _ = bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m + (s : ℝ) / (2 : ℝ) ^ m := by
            ring
/-- Specialization of `lem_Pgen_of_coarse_walsh_bound` to `shiftTupleMeasure m s`. -/
theorem lem_Pgen_shiftTupleMeasure_of_coarse_walsh_bound {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {B : ℝ} (hB_coarse : ∀ k ∈ coarseNonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (shiftTupleMeasure m s).real {σ |
      (∀ idx, shiftedPointSetUnion m P σ idx ∈ unitCube s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (shiftedPointSetUnion m P σ) ≤
        bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m + (s : ℝ) / (2 : ℝ) ^ m} :=
  lem_Pgen_of_coarse_walsh_bound hm hs hP hB_coarse (fun r ↦ measurable_pi_apply r)
    (map_eval_shiftTupleMeasure m s) (iIndepFun_eval_shiftTupleMeasure m s) hδ0 hδ1

/-- Explicit algebraic threshold form of `lem_Pgen_of_coarse_walsh_bound` with the quadratic root
unfolded directly into logarithms and square roots. -/
theorem lem_Pgen_of_coarse_walsh_bound_explicit
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {B : ℝ} (hB_coarse : ∀ k ∈ coarseNonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      (∀ idx, shiftedPointSetUnion m P (fun r ↦ σ r ω) idx ∈ unitCube s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (shiftedPointSetUnion m P (fun r ↦ σ r ω)) ≤
        (Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)) / (3 * (2 : ℝ) ^ m) *
          (1 + Real.sqrt (1 + 18 * B /
            (Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)))) +
          (s : ℝ) / (2 : ℝ) ^ m} := by
  have hrhs : bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m =
      (Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)) / (3 * (2 : ℝ) ^ m) *
        (1 + Real.sqrt (1 + 18 * B /
          (Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)))) := by
    rw [bernsteinThreshold_def]; ring
  simpa only [hrhs] using
    lem_Pgen_of_coarse_walsh_bound hm hs hP hB_coarse hσ_meas hσ_unif h_indep hδ0 hδ1
/-- Explicit algebraic threshold form of `lem_Pgen_shiftTupleMeasure_of_coarse_walsh_bound` on
`shiftTupleMeasure m s`. -/
theorem lem_Pgen_shiftTupleMeasure_of_coarse_walsh_bound_explicit {m s : ℕ} (hm : 1 ≤ m)
    (hs : 1 ≤ s) {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ}
    (hP : ∀ r n, P r n ∈ unitCube s)
    {B : ℝ} (hB_coarse : ∀ k ∈ coarseNonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (shiftTupleMeasure m s).real {σ |
      (∀ idx, shiftedPointSetUnion m P σ idx ∈ unitCube s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (shiftedPointSetUnion m P σ) ≤
        (Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)) / (3 * (2 : ℝ) ^ m) *
          (1 + Real.sqrt (1 + 18 * B /
            (Real.log (2 * (((2 ^ m + 1) ^ s : ℕ) : ℝ)) - Real.log (1 - δ)))) +
          (s : ℝ) / (2 : ℝ) ^ m} :=
  lem_Pgen_of_coarse_walsh_bound_explicit hm hs hP hB_coarse (fun r ↦ measurable_pi_apply r)
    (map_eval_shiftTupleMeasure m s) (iIndepFun_eval_shiftTupleMeasure m s) hδ0 hδ1

/-- High-probability star-discrepancy bound for a union of $2^m$ independently digitally shifted
point sets $P_1, \dots, P_{2^m} \subseteq [0, 1)^s$ (`1 ≤ m`, `1 ≤ s`) under the full-frequency
Walsh pair-correlation hypothesis $\bm{k} \in \{0, \dots, 2^m - 1\}^s \setminus \{\bm{0}\}$. -/
theorem lem_Pgen_of_walsh_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {B : ℝ} (hB_full : ∀ k ∈ nonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      (∀ idx, shiftedPointSetUnion m P (fun r ↦ σ r ω) idx ∈ unitCube s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (shiftedPointSetUnion m P (fun r ↦ σ r ω)) ≤
        bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m + (s : ℝ) / (2 : ℝ) ^ m} :=
  lem_Pgen_of_coarse_walsh_bound hm hs hP
    (fun k hk ↦ hB_full k (coarseNonzeroFreqCube_subset_nonzeroFreqCube hm hk))
    hσ_meas hσ_unif h_indep hδ0 hδ1
/-- Specialization of `lem_Pgen_of_walsh_bound` to `shiftTupleMeasure m s`. -/
theorem lem_Pgen_shiftTupleMeasure_of_walsh_bound {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    {P : Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ} (hP : ∀ r n, P r n ∈ unitCube s)
    {B : ℝ} (hB_full : ∀ k ∈ nonzeroFreqCube m s, |walshPairCorrelationSum m P k| ≤ B)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (shiftTupleMeasure m s).real {σ |
      (∀ idx, shiftedPointSetUnion m P σ idx ∈ unitCube s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (shiftedPointSetUnion m P σ) ≤
        bernsteinThreshold ((2 ^ m + 1) ^ s) B δ / (2 : ℝ) ^ m + (s : ℝ) / (2 : ℝ) ^ m} :=
  lem_Pgen_of_walsh_bound hm hs hP hB_full (fun r ↦ measurable_pi_apply r)
    (map_eval_shiftTupleMeasure m s) (iIndepFun_eval_shiftTupleMeasure m s) hδ0 hδ1

/-! ### 2. Full Korobov Lattice Union, Pair-Correlation Bound, Counterexamples, and Main Theorem -/

/-- Family $(P_p(0), P_p(1), \dots, P_p(2^m - 1))$ of all $2^m$ Korobov polynomial lattice point
sets modulo $p$, indexed via `QMC.natToPoly 2 m`. -/
noncomputable def fullKorobovFamily (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ} :
    Fin (2 ^ m) → Fin (2 ^ m) → Fin s → ℝ :=
  fun r ↦ korobovPointSet m p (QMC.natToPoly 2 m r.1)
theorem fullKorobovFamily_def (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ} :
    fullKorobovFamily m p (s := s) =
      fun r : Fin (2 ^ m) ↦ korobovPointSet m p (s := s) (QMC.natToPoly 2 m r.1) := by rfl
@[simp, grind =] theorem fullKorobovFamily_apply (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (r n : Fin (2 ^ m)) : fullKorobovFamily m p (s := s) r n =
      korobovPoint m p (s := s) (QMC.natToPoly 2 m r.1) n.1 := by
  rw [fullKorobovFamily_def]; exact korobovPointSet_apply m p (QMC.natToPoly 2 m r.1) n

/-- Indexed $2^{2m}$-point configuration representing the multiset union
$Q = \bigcup_{r=0}^{2^m - 1} (P_p(r) \oplus \bm{\sigma}_{r+1})$ of all $2^m$ digitally shifted
Korobov polynomial lattice point sets. -/
noncomputable def fullKorobovUnion (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) : Fin (2 ^ (2 * m)) → Fin s → ℝ :=
  shiftedPointSetUnion m (fullKorobovFamily m p) σ
theorem fullKorobovUnion_def (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) :
    fullKorobovUnion m p σ = shiftedPointSetUnion m (fullKorobovFamily m p) σ := by rfl
@[simp, grind =] theorem fullKorobovUnion_apply (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) (i : Fin (2 ^ (2 * m))) :
    fullKorobovUnion m p σ i = digitalShiftVec m
      (korobovPoint m p (QMC.natToPoly 2 m (i.1 / 2 ^ m)) (i.1 % 2 ^ m))
      (σ ⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩) := by
  rw [fullKorobovUnion_def, shiftedPointSetUnion_apply, fullKorobovFamily_apply]

private theorem korobovPoint_mem_dyadicGridCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (q : Polynomial (ZMod 2)) (n : ℕ) : korobovPoint m p (s := s) q n ∈ dyadicGridCube m s := by
  refine mem_dyadicGridCube_iff_forall.mpr fun j ↦ ?_
  rw [korobovPoint_apply, laurentTruncate_def]
  exact mem_dyadicGrid_of_sum_digits_lt fun r _ ↦ ZMod.val_lt _
/-- Every point of `fullKorobovFamily m p` lies in $\mathbb{Q}_{2^m}^s$. -/
theorem fullKorobovFamily_mem_dyadicGridCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (r n : Fin (2 ^ m)) : fullKorobovFamily m p (s := s) r n ∈ dyadicGridCube m s := by
  rw [fullKorobovFamily_apply]; exact korobovPoint_mem_dyadicGridCube m p _ _
/-- Every point of `fullKorobovUnion m p σ` lies in $\mathbb{Q}_{2^m}^s$. -/
theorem fullKorobovUnion_mem_dyadicGridCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) (idx : Fin (2 ^ (2 * m))) :
    fullKorobovUnion m p σ idx ∈ dyadicGridCube m s := by
  rw [fullKorobovUnion_def]
  exact shiftedPointSetUnion_mem_dyadicGridCube (fullKorobovFamily_mem_dyadicGridCube m p) σ idx
/-- Every point of `fullKorobovUnion m p σ` lies in $[0, 1)^s$. -/
theorem fullKorobovUnion_mem_unitCube (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) (idx : Fin (2 ^ (2 * m))) :
    fullKorobovUnion m p σ idx ∈ unitCube s :=
  mem_unitCube_of_mem_dyadicGridCube (fullKorobovUnion_mem_dyadicGridCube m p σ idx)

/-- Explicit `Multiset` union $\sum_{r=0}^{2^m - 1} (P_p(r) \oplus \bm{\sigma}_r)$ counting points
with multiplicity across all $2^m$ digitally shifted Korobov polynomial lattice point sets. -/
noncomputable def fullKorobovUnionMultiset (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) : Multiset (Fin s → ℝ) :=
  ∑ r : Fin (2 ^ m), (Finset.univ : Finset (Fin (2 ^ m))).val.map
    (digitalShiftPointSet m (korobovPointSet m p (QMC.natToPoly 2 m r.1)) (σ r))
theorem fullKorobovUnionMultiset_def (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) : fullKorobovUnionMultiset m p σ =
      ∑ r : Fin (2 ^ m), (Finset.univ : Finset (Fin (2 ^ m))).val.map
        (digitalShiftPointSet m (korobovPointSet m p (QMC.natToPoly 2 m r.1)) (σ r)) := by rfl

private lemma finset_val_map_eq_sum_singleton {ι α : Type*} (t : Finset ι) (f : ι → α) :
    t.val.map f = ∑ i ∈ t, ({f i} : Multiset α) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t' ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, ← Multiset.singleton_add,
      Finset.sum_insert ha, ih]

/-- `fullKorobovUnionMultiset m p σ` coincides as a `Multiset` with the multiset of values of
`fullKorobovUnion m p σ` over `Fin (2 ^ (2 * m))`. -/
theorem fullKorobovUnionMultiset_eq_map (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) : fullKorobovUnionMultiset m p σ =
      (Finset.univ : Finset (Fin (2 ^ (2 * m)))).val.map (fullKorobovUnion m p σ) := by
  let e : Fin (2 ^ m) × Fin (2 ^ m) ≃ Fin (2 ^ (2 * m)) :=
    { toFun := fun q ↦ ⟨q.1.1 * 2 ^ m + q.2.1, by
        have hr : q.1.1 + 1 ≤ 2 ^ m := q.1.2
        calc q.1.1 * 2 ^ m + q.2.1 < q.1.1 * 2 ^ m + 2 ^ m := Nat.add_lt_add_left q.2.2 _
          _ = (q.1.1 + 1) * 2 ^ m := by ring
          _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ hr
          _ = 2 ^ (2 * m) := by rw [two_mul, pow_add]⟩
      invFun := fun i ↦
        (⟨i.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact i.2)⟩,
          ⟨i.1 % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)
      left_inv := fun ⟨r, n⟩ ↦ by
        have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> dsimp only <;> rw [mul_comm r.1]
        · rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt n.2, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt n.2]
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only; rw [mul_comm _ (2 ^ m)]; exact Nat.div_add_mod _ _ }
  rw [fullKorobovUnionMultiset_def, finset_val_map_eq_sum_singleton, ← e.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [finset_val_map_eq_sum_singleton]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hinv := e.left_inv (r, n)
  have hr_eq : (⟨(e (r, n)).1 / 2 ^ m,
      Nat.div_lt_of_lt_mul (by rw [← pow_add, ← two_mul]; exact (e (r, n)).2)⟩ :
      Fin (2 ^ m)) = r := congrArg Prod.fst hinv
  have hdiv : (e (r, n)).1 / 2 ^ m = r.1 := congrArg Fin.val hr_eq
  have hmod : (e (r, n)).1 % 2 ^ m = n.1 := congrArg Fin.val (congrArg Prod.snd hinv)
  rw [fullKorobovUnion_apply, digitalShiftPointSet_apply, korobovPointSet_apply, hr_eq, hdiv, hmod]

/-- The multiset union $Q$ of all $2^m$ digitally shifted Korobov polynomial lattice point sets has
cardinality $2^{2m}$. -/
@[simp, grind =] theorem card_fullKorobovUnionMultiset (m : ℕ) (p : Polynomial (ZMod 2)) {s : ℕ}
    (σ : Fin (2 ^ m) → Fin s → ℝ) :
    Multiset.card (fullKorobovUnionMultiset m p σ) = 2 ^ (2 * m) := by
  rw [fullKorobovUnionMultiset_eq_map, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin]
/-- Every point belonging to `fullKorobovUnionMultiset m p σ` lies in $\mathbb{Q}_{2^m}^s$. -/
theorem mem_dyadicGridCube_of_mem_fullKorobovUnionMultiset {m s : ℕ}
    {p : Polynomial (ZMod 2)} {σ : Fin (2 ^ m) → Fin s → ℝ} {x : Fin s → ℝ}
    (hx : x ∈ fullKorobovUnionMultiset m p σ) : x ∈ dyadicGridCube m s := by
  rw [fullKorobovUnionMultiset_eq_map, Multiset.mem_map] at hx
  rcases hx with ⟨idx, _, rfl⟩; exact fullKorobovUnion_mem_dyadicGridCube m p σ idx

/-- Exact dual-lattice hit count formula for the Walsh pair-correlation sum of `fullKorobovFamily`:
for nonzero $p \in \mathbb{Z}_2[x]$ of degree $m$ and $\bm{k} \in \{0, \dots, 2^m - 1\}^s$,
`walshPairCorrelationSum m (fullKorobovFamily m p) k` equals the number of $q \in G_m$ such that
$p \mid \sum_{j=0}^{s-1} k_j(x) q(x)^j$. -/
theorem walshPairCorrelationSum_fullKorobovFamily_eq_card {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp : p ≠ 0) (hp_deg : p.natDegree = m)
    {k : Fin s → ℕ} (hk : k ∈ freqCube m s)
    [DecidablePred fun q : Polynomial (ZMod 2) ↦
      p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)] :
    walshPairCorrelationSum m (fullKorobovFamily m p (s := s)) k =
      (((polyModSet m).filter fun q ↦
        p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ)).card : ℝ) := by
  have hunit : ∀ r n, fullKorobovFamily m p (s := s) r n ∈ unitCube s :=
    fun r n ↦ mem_unitCube_of_mem_dyadicGridCube (fullKorobovFamily_mem_dyadicGridCube m p r n)
  rw [walshPairCorrelationSum_eq_sum_sq hunit hk]
  have hterm : ∀ q : Polynomial (ZMod 2),
      ((1 / (2 : ℝ) ^ m) * ∑ n : Fin (2 ^ m), dyadicWalshMulti k (korobovPointSet m p q n)) ^ 2 =
        if p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ) then (1 : ℝ) else 0 := by
    intro q
    have hsum_real : ∑ n : Fin (2 ^ m), dyadicWalshMulti k (korobovPointSet m p q n) =
        if p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ) then (2 : ℝ) ^ m else 0 := by
      apply Complex.ofReal_injective; rw [Complex.ofReal_sum]; simp_rw [coe_dyadicWalshMulti]
      rw [sum_walshMulti_korobovPointSet hp hp_deg q k]; split_ifs <;> simp
    rw [hsum_real]; split_ifs
    · rw [one_div_mul_cancel (by positivity), one_pow]
    · rw [mul_zero, zero_pow two_ne_zero]
  simp_rw [fullKorobovFamily_def, hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun r ↦ if p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * (QMC.natToPoly 2 m r) ^ (j : ℕ)
      then (1 : ℝ) else 0) (2 ^ m),
    ← sum_polyModSet_eq_sum_range m (fun q ↦
      if p ∣ ∑ j : Fin s, QMC.natToPoly 2 m (k j) * q ^ (j : ℕ) then (1 : ℝ) else 0),
    ← Finset.sum_filter]; simp

/-- Sharp root-count bound `|walshPairCorrelationSum m (fullKorobovFamily m p) k| ≤ s - 1`
for irreducible $p \in \mathbb{Z}_2[x]$ of degree $m$ and $\bm{k} \in \text{nonzeroFreqCube}(m,
  s)$. -/
theorem lem_Kp_walshPairCorrelationSum_le_pred {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {k : Fin s → ℕ} (hk : k ∈ nonzeroFreqCube m s) :
    |walshPairCorrelationSum m (fullKorobovFamily m p (s := s)) k| ≤ ((s - 1 : ℕ) : ℝ) := by
  classical
  rcases mem_nonzeroFreqCube_iff.mp hk with ⟨hk_ne, hk_lt⟩
  rw [walshPairCorrelationSum_fullKorobovFamily_eq_card hp_irr.ne_zero hp_deg
    (mem_freqCube_iff.mpr hk_lt), abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (card_korobov_dual_hits_le hp_irr hp_deg hk_lt hk_ne)
/-- Walsh pair-correlation bound `|walshPairCorrelationSum m (fullKorobovFamily m p) k| ≤ s` for
irreducible $p \in \mathbb{Z}_2[x]$ of degree $m$ and $\bm{k} \in \text{nonzeroFreqCube}(m, s)$. -/
theorem lem_Kp_walshPairCorrelationSum_le {m s : ℕ}
    {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {k : Fin s → ℕ} (hk : k ∈ nonzeroFreqCube m s) :
    |walshPairCorrelationSum m (fullKorobovFamily m p (s := s)) k| ≤ (s : ℝ) :=
  (lem_Kp_walshPairCorrelationSum_le_pred hp_irr hp_deg hk).trans
    (Nat.cast_le.mpr (Nat.sub_le s 1))

/-- Zero-frequency counterexample at $m = 2, s = 2, p(x) = x^2 + x + 1$ ($\bm{k} = \bm{0}$ gives
pair-correlation sum $4 > 2$). -/
theorem lem_Kp_zero_freq_counterexample :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∧
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 ∧
    |walshPairCorrelationSum 2
      (fullKorobovFamily 2 (Polynomial.X ^ 2 + Polynomial.X + 1) (s := 2)) 0| = 4 ∧
    (2 : ℝ) < |walshPairCorrelationSum 2
      (fullKorobovFamily 2 (Polynomial.X ^ 2 + Polynomial.X + 1) (s := 2)) 0| := by
  classical
  have hp_irr := irreducible_X_sq_add_X_add_one; have hp_deg := natDegree_X_sq_add_X_add_one
  have hval : |walshPairCorrelationSum 2
      (fullKorobovFamily 2 (Polynomial.X ^ 2 + Polynomial.X + 1) (s := 2)) 0| = 4 := by
    rw [walshPairCorrelationSum_fullKorobovFamily_eq_card hp_irr.ne_zero hp_deg
      (mem_freqCube_iff.mpr fun _ ↦ by norm_num)]
    have hzero_poly : QMC.natToPoly 2 2 0 = 0 := by simp
    rw [Finset.filter_true_of_mem fun _ _ ↦ by simp [hzero_poly], card_polyModSet]; norm_num
  exact ⟨hp_irr, hp_deg, hval, by rw [hval]; norm_num⟩

/-- High-frequency counterexample at $m = 2, s = 2, p(x) = x^2 + x + 1$ ($\bm{k} = (4, 0)$ gives
pair-correlation sum $4 > 2$). -/
theorem lem_Kp_high_freq_counterexample :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∧
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 ∧
    |walshPairCorrelationSum 2
      (fullKorobovFamily 2 (Polynomial.X ^ 2 + Polynomial.X + 1) (s := 2)) ![4, 0]| = 4 ∧
    (2 : ℝ) < |walshPairCorrelationSum 2
      (fullKorobovFamily 2 (Polynomial.X ^ 2 + Polynomial.X + 1) (s := 2)) ![4, 0]| := by
  set p0 : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  let P0 := fullKorobovFamily 2 p0 (s := 2)
  have hwal4 : ∀ u ∈ dyadicGrid 2, dyadicWalsh 4 u = 1 := fun u hu ↦ by
    rw [dyadicWalsh_def, Finset.sum_eq_zero fun j _ ↦ by
      rcases lt_or_ge j 2 with hj | hj
      · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [QMC.digit_def]
      · rw [realDigit_eq_zero_of_mem_dyadicGrid hu hj, mul_zero], pow_zero]
  have hval : |walshPairCorrelationSum 2 P0 ![4, 0]| = 4 := by
    rw [walshPairCorrelationSum_def]
    have h1 : ∀ r n n' : Fin (2 ^ 2),
        dyadicWalshMulti ![4, 0] (digitalShiftVec 2 (P0 r n) (P0 r n')) = 1 := fun r n n' ↦ by
      have hmem := digitalShiftVec_mem_dyadicGridCube
        (fullKorobovFamily_mem_dyadicGridCube 2 p0 (s := 2) r n) (P0 r n')
      rw [dyadicWalshMulti_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
        Finset.prod_pair (by decide)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        dyadicWalsh_zero, mul_one]
      exact hwal4 _ (mem_dyadicGridCube_iff_forall.mp hmem 0)
    simp_rw [h1]; norm_num
  exact ⟨irreducible_X_sq_add_X_add_one, natDegree_X_sq_add_X_add_one, hval, by rw [hval]; norm_num⟩

private lemma starDiscrepancy_eq_zero_of_dim_zero {N : ℕ} (hN : N ≠ 0) (Q : Fin N → Fin 0 → ℝ) :
    NumberTheory.BracketingCover.starDiscrepancy Q = 0 := by
  refine le_antisymm ((starDiscrepancy_le_sup_dyadicClosedGridCube_add (m := 0) Q).trans ?_)
    (NumberTheory.BracketingCover.starDiscrepancy_nonneg Q)
  simp only [Nat.cast_zero, zero_div, add_zero, Finset.sup'_le_iff]; intro b hb
  rw [signedLocalDiscrepancy_anchoredBox_eq_sum_walsh (m := 0) hN
    (fun _ ↦ mem_unitCube.mpr fun j ↦ Fin.elim0 j) hb,
    show nonzeroFreqCube 0 0 = ∅ by ext k; simp [Subsingleton.elim k 0], Finset.sum_empty, abs_zero]

/-- High-probability star-discrepancy bound for the full Korobov polynomial lattice union
$Q = \bigcup_{r=0}^{2^m - 1} (P_p(r) \oplus \bm{\sigma}_{r+1})$ over an arbitrary probability
space $(\Omega, \mu)$ carrying mutually independent shifts uniformly distributed on
$\mathbb{Q}_{2^m}^s$. -/
theorem starDiscrepancy_fullKorobovUnion_prob_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      (∀ idx, fullKorobovUnion m p (fun r ↦ σ r ω) idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy
        (fullKorobovUnion m p (fun r ↦ σ r ω)) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} := by
  have hm : 1 ≤ m := hp_deg ▸ natDegree_pos_of_irreducible hp_irr
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have ht_pos : 0 < bernsteinThreshold ((2 ^ m + 1) ^ 0) ((0 : ℕ) : ℝ) δ :=
      bernsteinThreshold_pos (by norm_num) (by norm_num) hδ0 hδ1
    have hbound_nonneg := (by positivity : (0 : ℝ) ≤
      bernsteinThreshold ((2 ^ m + 1) ^ 0) ((0 : ℕ) : ℝ) δ / (2 : ℝ) ^ m + ((0 : ℕ) : ℝ) /
        (2 : ℝ) ^ m).trans (bernsteinThreshold_div_add_le (s := 0) hm hδ0 hδ1)
    have huniv : {ω |
        (∀ idx, fullKorobovUnion m p (fun r ↦ σ r ω) idx ∈ dyadicGridCube m 0) ∧
        NumberTheory.BracketingCover.starDiscrepancy
          (fullKorobovUnion m p (fun r ↦ σ r ω)) ≤
          dickPillichshammerConst *
            (((0 : ℕ) : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
              Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨fullKorobovUnion_mem_dyadicGridCube m p _, ?_⟩
      rw [starDiscrepancy_eq_zero_of_dim_zero (Nat.two_pow_pos (2 * m)).ne']; exact hbound_nonneg
    rw [huniv, probReal_univ]; exact hδ1.le
  · have hunit : ∀ r n, fullKorobovFamily m p (s := s) r n ∈ unitCube s :=
      fun r n ↦ mem_unitCube_of_mem_dyadicGridCube (fullKorobovFamily_mem_dyadicGridCube m p r n)
    have hgen := lem_Pgen_of_walsh_bound hm hs_pos hunit
      (fun k hk ↦ lem_Kp_walshPairCorrelationSum_le hp_irr hp_deg hk)
      hσ_meas hσ_unif h_indep hδ0 hδ1
    refine hgen.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢; refine ⟨fullKorobovUnion_mem_dyadicGridCube m p _, ?_⟩
    rw [fullKorobovUnion_def]; exact hω.2.trans (bernsteinThreshold_div_add_le (s := s) hm hδ0 hδ1)

/-- Pure discrepancy companion to `starDiscrepancy_fullKorobovUnion_prob_ge`. -/
theorem starDiscrepancy_fullKorobovUnion_le_prob_ge
    {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {σ : Fin (2 ^ m) → Ω → Fin s → ℝ} {δ : ℝ} (hσ_meas : ∀ r, Measurable (σ r))
    (hσ_unif : ∀ r, MeasureTheory.Measure.map (σ r) μ =
      ProbabilityTheory.uniformOn (dyadicGridCube m s : Set (Fin s → ℝ)))
    (h_indep : ProbabilityTheory.iIndepFun σ μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ μ.real {ω |
      NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p (fun r ↦ σ r ω)) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} :=
  (starDiscrepancy_fullKorobovUnion_prob_ge hp_irr hp_deg hσ_meas hσ_unif h_indep hδ0 hδ1).trans
    (measureReal_mono fun _ hω ↦ hω.2)

/-- High-probability star-discrepancy bound for the full Korobov polynomial lattice union
$Q = \bigcup_{r=0}^{2^m - 1} (P_p(r) \oplus \bm{\sigma}_{r+1})$ on `shiftTupleMeasure m s`:
for any irreducible $p \in \mathbb{Z}_2[x]$ of degree $m$ and $\delta \in (0, 1)$, with
probability at least $\delta$, $Q \subseteq \mathbb{Q}_{2^m}^s$ satisfies
$D^*_N(Q) \le c \cdot (s (\log(2N) + 1) + \log 2 - \log(1 - \delta)) / N^{1/2}$ at $N = 2^{2m}$
and $c = \text{`dickPillichshammerConst`}$. -/
theorem thm2_fullKorobovUnion {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (shiftTupleMeasure m s).real {σ |
      (∀ idx, fullKorobovUnion m p σ idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p σ) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} :=
  starDiscrepancy_fullKorobovUnion_prob_ge hp_irr hp_deg (fun r ↦ measurable_pi_apply r)
    (map_eval_shiftTupleMeasure m s) (iIndepFun_eval_shiftTupleMeasure m s) hδ0 hδ1

/-- Certified decimal corollary of `thm2_fullKorobovUnion` with explicit leading constant `1.724`
(`1.723 < dickPillichshammerConst < 1.724`). -/
theorem thm2_fullKorobovUnion_decimal {m s : ℕ} {p : Polynomial (ZMod 2)}
    (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    δ ≤ (shiftTupleMeasure m s).real {σ |
      (∀ idx, fullKorobovUnion m p σ idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p σ) ≤
        (1.724 : ℝ) *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} := by
  refine (thm2_fullKorobovUnion hp_irr hp_deg hδ0 hδ1).trans (measureReal_mono fun σ hσ ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hσ ⊢; refine ⟨hσ.1, hσ.2.trans ?_⟩
  have h1 : (1 : ℝ) ≤ ((2 ^ (2 * m) : ℕ) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.one_le_pow _ _ (by norm_num))
  have hlog2N_pos : 0 < Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1δ_neg : Real.log (1 - δ) < 0 := Real.log_neg (by linarith) (by linarith)
  have hnum_nn : 0 ≤ (s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) +
      Real.log 2 - Real.log (1 - δ) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [dickPillichshammerConst_bounds.2]) hnum_nn)
    (by positivity)

/-- Non-degenerate intended-domain witness for `thm2_fullKorobovUnion` at $m = 2, s = 2$,
$p(x) = x^2 + x + 1 \in \mathbb{Z}_2[x]$, and $\delta = 1 / 2$. -/
theorem thm2_intended_domain_witness :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) ∧
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 ∧
    (1 / 2 : ℝ) ≤ (shiftTupleMeasure 2 2).real {σ |
      (∀ idx, fullKorobovUnion 2 (Polynomial.X ^ 2 + Polynomial.X + 1) σ idx ∈
        dyadicGridCube 2 2) ∧
      NumberTheory.BracketingCover.starDiscrepancy
        (fullKorobovUnion 2 (Polynomial.X ^ 2 + Polynomial.X + 1) σ) ≤
        dickPillichshammerConst *
          ((2 : ℝ) * (Real.log (2 * ((2 ^ (2 * 2) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - 1 / 2)) / ((2 ^ (2 * 2) : ℕ) : ℝ) ^ (1 / 2 : ℝ)} :=
  ⟨irreducible_X_sq_add_X_add_one, natDegree_X_sq_add_X_add_one,
    thm2_fullKorobovUnion irreducible_X_sq_add_X_add_one natDegree_X_sq_add_X_add_one
      (by norm_num) (by norm_num)⟩

/-- Finite-candidate shift existence at confidence $\delta \in (0, 1)$ in $\mathbb{Q}_{2^m}^s$. -/
theorem exists_shifts_fullKorobovUnion_starDiscrepancy_le_of_delta
    {m s : ℕ} {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ σ : Fin (2 ^ m) → Fin s → ℝ, (∀ r, σ r ∈ dyadicGridCube m s) ∧
      (∀ idx, fullKorobovUnion m p σ idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p σ) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
            Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  let E : Set (Fin (2 ^ m) → Fin s → ℝ) := {σ |
    (∀ idx, fullKorobovUnion m p σ idx ∈ dyadicGridCube m s) ∧
    NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p σ) ≤
      dickPillichshammerConst *
        ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 -
          Real.log (1 - δ)) / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)}
  let G : Set (Fin (2 ^ m) → Fin s → ℝ) := {σ | ∀ r, σ r ∈ dyadicGridCube m s}
  have hGc_eq : Gᶜ = ⋃ r : Fin (2 ^ m),
      (fun σ : Fin (2 ^ m) → Fin s → ℝ ↦ σ r) ⁻¹' (dyadicGridCube m s : Set (Fin s → ℝ))ᶜ := by
    ext σ; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
      Finset.mem_coe]; push Not; rfl
  have hGc_null : (shiftTupleMeasure m s) Gᶜ = 0 := by
    rw [hGc_eq]; refine measure_iUnion_null fun r ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply r) (dyadicGridCube m s).measurableSet.compl,
      map_eval_shiftTupleMeasure m s r, ProbabilityTheory.uniformOn,
      ProbabilityTheory.cond_apply (dyadicGridCube m s).measurableSet,
      Set.inter_compl_self, measure_empty, mul_zero]
  have hpos : 0 < (shiftTupleMeasure m s).real (E ∩ G) := by
    rw [measureReal_def, measure_inter_conull hGc_null, ← measureReal_def]
    exact hδ0.trans_le (thm2_fullKorobovUnion hp_irr hp_deg hδ0 hδ1)
  have hne : (E ∩ G).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measureReal_empty] at hpos; exact lt_irrefl 0 hpos
  rcases hne with ⟨σ, hE, hG⟩; exact ⟨σ, hG, hE.1, hE.2⟩

/-- Deterministic-polynomial finite-candidate shift existence in $\mathbb{Q}_{2^m}^s$ achieving
$D^*_N(Q) \le c \cdot (s (\log(2N) + 1) + \log 2) / N^{1/2}$ at $N = 2^{2m}$. -/
theorem exists_shifts_fullKorobovUnion_starDiscrepancy_le
    {m s : ℕ} {p : Polynomial (ZMod 2)} (hp_irr : Irreducible p) (hp_deg : p.natDegree = m) :
    ∃ σ : Fin (2 ^ m) → Fin s → ℝ, (∀ r, σ r ∈ dyadicGridCube m s) ∧
      (∀ idx, fullKorobovUnion m p σ idx ∈ dyadicGridCube m s) ∧
      NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p σ) ≤
        dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2) /
          ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
  let F : Finset (Fin (2 ^ m) → Fin s → ℝ) :=
    Fintype.piFinset fun _ : Fin (2 ^ m) ↦ dyadicGridCube m s
  have hF_ne : F.Nonempty := by
    obtain ⟨u, hu⟩ := dyadicGridCube_nonempty m s
    exact ⟨fun _ ↦ u, Fintype.mem_piFinset.mpr fun _ ↦ hu⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := Finset.exists_min_image F
    (fun σ ↦ NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p σ)) hF_ne
  refine ⟨σ₀, fun r ↦ Fintype.mem_piFinset.mp hσ₀_mem r,
    fullKorobovUnion_mem_dyadicGridCube m p σ₀, ?_⟩
  set B₀ : ℝ := dickPillichshammerConst *
    ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2) /
    ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  set D₀ : ℝ := NumberTheory.BracketingCover.starDiscrepancy (fullKorobovUnion m p σ₀)
  by_contra hgt; push Not at hgt
  have hc_pos : 0 < dickPillichshammerConst := zero_lt_one.trans one_lt_dickPillichshammerConst
  have hden_pos : 0 < ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by positivity
  set x : ℝ := (D₀ - B₀) * ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) / (2 * dickPillichshammerConst)
  have hx_pos : 0 < x := div_pos (mul_pos (sub_pos.mpr hgt) hden_pos) (by positivity)
  set δ : ℝ := 1 - Real.exp (-x)
  have hδ0 : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hδ1 : δ < 1 := by dsimp only [δ]; linarith [Real.exp_pos (-x)]
  obtain ⟨σ, hσ_grid, _, hσ_le⟩ :=
    exists_shifts_fullKorobovUnion_starDiscrepancy_le_of_delta hp_irr hp_deg hδ0 hδ1
  have hD_le : D₀ ≤ B₀ + dickPillichshammerConst * x / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
    have hlog : Real.log (1 - δ) = -x := by dsimp only [δ]; rw [sub_sub_cancel, Real.log_exp]
    have hstep := (hσ₀_min σ (Fintype.mem_piFinset.mpr hσ_grid)).trans hσ_le
    rw [hlog] at hstep
    calc D₀ ≤ dickPillichshammerConst *
          ((s : ℝ) * (Real.log (2 * ((2 ^ (2 * m) : ℕ) : ℝ)) + 1) + Real.log 2 - (-x)) /
          ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := hstep
      _ = B₀ + dickPillichshammerConst * x / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          dsimp only [B₀]; ring
  have hhalf : dickPillichshammerConst * x / ((2 ^ (2 * m) : ℕ) : ℝ) ^ (1 / 2 : ℝ) =
      (D₀ - B₀) / 2 := by dsimp only [x]; field_simp [hc_pos.ne', hden_pos.ne']
  linarith

end Papers.arxiv_2509_15877
