module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Jackson, "The Chromatic Tiling
   Theorem: Scaling Laws and the Separation Dimension of Fractal Partitions", arXiv:2501.00892,
   https://arxiv.org/abs/2501.00892. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00892.Defs

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# The Chromatic Tiling Theorem and Packing Degree Bounds

Formalization of the Chromatic Tiling Theorem, constant-dependence
analysis, and packing-plus-coloring proof from
Robin Jackson, *The Chromatic Tiling Theorem: Scaling Laws and the Separation Dimension of Fractal
Partitions* (`arXiv:2501.00892`), Sections 4–5.

Because interface balls around adjacent tiles can overlap at shared boundary vertices on general
geometrically regular partitions (documented in `Papers/arxiv_2501_00892/Errata.lean`), we prove
the sharp power-law bound under bounded pointwise overlap multiplicity $M$ of the separation-set
interface balls around each tile, specializing to $M = 1$ when the interface balls are pairwise
disjoint as assumed in the packing argument of Section 5. Both the general metric-space version
(with an explicit half-diameter covering number $N_{\mathrm{cov}}$) and the Euclidean $\mathbb{R}^n$
version (eliminating $N_{\mathrm{cov}}$ via the $5^n$ Euclidean covering bound) are established.

## Main declarations

- **Chromatic number degree bound**:
  `Papers.arxiv_2501_00892.colorable_add_one_of_degree_le`,
  `Papers.arxiv_2501_00892.chromaticNumber_le_add_one_of_degree_le`.
- **Scaling constants**:
  `Papers.arxiv_2501_00892.chromaticTilingConstant`,
  `Papers.arxiv_2501_00892.chromaticTilingConstant_def`,
  `Papers.arxiv_2501_00892.chromaticTilingConstant_pos`,
  `Papers.arxiv_2501_00892.one_le_chromaticTilingConstant`,
  `Papers.arxiv_2501_00892.chromaticTilingConstantEuclidean`,
  `Papers.arxiv_2501_00892.chromaticTilingConstantEuclidean_def`,
  `Papers.arxiv_2501_00892.chromaticTilingConstantEuclidean_pos`,
  `Papers.arxiv_2501_00892.one_le_chromaticTilingConstantEuclidean`.
- **General metric-space packing and chromatic tiling bounds**:
  `Papers.arxiv_2501_00892.degree_le_of_bounded_interfaceBalls`,
  `Papers.arxiv_2501_00892.chromaticNumber_le_of_bounded_interfaceBalls`,
  `Papers.arxiv_2501_00892.chromaticTilingTheorem_of_bounded_multiplicity`,
  `Papers.arxiv_2501_00892.chromaticTilingTheorem_of_disjoint_balls`.
- **Euclidean $\mathbb{R}^n$ packing and chromatic tiling theorems**:
  `Papers.arxiv_2501_00892.degree_le_of_bounded_interfaceBalls_euclidean`,
  `Papers.arxiv_2501_00892.chromaticNumber_le_of_bounded_interfaceBalls_euclidean`,
  `Papers.arxiv_2501_00892.chromaticTilingTheorem_euclidean_bounded`,
  `Papers.arxiv_2501_00892.chromaticTilingTheorem_euclidean_disjoint`,
  `Papers.arxiv_2501_00892.chromaticTilingTheorem_euclidean_exists_constant`.

## Source correspondence

- `Chromatic_Tiling_Theorem.tex`:
  Theorem 4.1 (`\label{thm:main_theorem}`, lines 195–200), Proposition 4.2
  (`\label{prop:constant_C}`, lines 202–205), and Section 5 Proof (`\label{sec:proof}`,
  lines 208–232).

## Formalization Notes

See `README.md#formalization-notes` (Erratum 2) for the overlap-multiplicity condition on
interface balls needed to prevent multiple neighbors from sharing the same separation-set ball.
-/

public section

namespace Papers.arxiv_2501_00892

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Greedy Degree Bound for Finite Simple Graphs -/

section GraphDegreeColoring

/-- Any finite simple graph `G` with maximum degree at most `D` is `(D + 1)`-colorable. -/
theorem colorable_add_one_of_degree_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v : V, {w : V | G.Adj v w}.ncard ≤ D) :
    G.Colorable (D + 1) := by
  have hsub : G.IsSubgraphDegenerate D :=
    SimpleGraph.isSubgraphDegenerate_iff.mpr fun S _ ⟨v, hv⟩ ↦ by
      refine ⟨v, hv, (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hdeg v)⟩
      exact fun _ hw ↦ hw.2
  exact hsub.colorable_of_finite

/-- Brooks-type degree bound $\chi(G) \le D + 1$ for any finite simple graph `G` of maximum
degree at most `D`. -/
theorem chromaticNumber_le_add_one_of_degree_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (D : ℕ)
    (hdeg : ∀ v : V, {w : V | G.Adj v w}.ncard ≤ D) :
    G.chromaticNumber ≤ (D + 1 : ℕ) :=
  (colorable_add_one_of_degree_le G D hdeg).chromaticNumber_le

end GraphDegreeColoring

/-! ### Scaling Constants -/

section ScalingConstants

/-- Explicit power-law prefactor
$C(C_{1,S}, C_{2,S}, c, d_{\mathrm{sep}}, M, N_{\mathrm{cov}}) > 0$
for the Chromatic Tiling Theorem on general metric spaces, depending only on the Ahlfors
regularity constants $(C_{1,S}, C_{2,S})$ of the separation set, the interface substantiality
factor $c$, the separation dimension $d_{\mathrm{sep}}$, the interface-ball overlap multiplicity
$M$, and the half-diameter covering number $N_{\mathrm{cov}}$ of $S(\mathcal{T})$, and
independent of $|\mathcal{T}|$, $r_{\min}$, and $r_{\max}$. -/
noncomputable def chromaticTilingConstant (C₁S C₂S c dSep : ℝ) (M Ncov : ℕ) : ℝ :=
  (M : ℝ) * max 1 (max C₂S ((Ncov : ℝ) * C₂S) * 2 ^ dSep / (C₁S * c ^ dSep)) + 1

/-- Definitional unfolding of `chromaticTilingConstant`. -/
theorem chromaticTilingConstant_def (C₁S C₂S c dSep : ℝ) (M Ncov : ℕ) :
    chromaticTilingConstant C₁S C₂S c dSep M Ncov =
      (M : ℝ) * max 1 (max C₂S ((Ncov : ℝ) * C₂S) * 2 ^ dSep / (C₁S * c ^ dSep)) + 1 := by rfl

/-- Lower bound $1 \le C$ for `chromaticTilingConstant`. -/
theorem one_le_chromaticTilingConstant (C₁S C₂S c dSep : ℝ) (M Ncov : ℕ) :
    1 ≤ chromaticTilingConstant C₁S C₂S c dSep M Ncov := by
  have h1 : 0 ≤ (M : ℝ) * max 1 (max C₂S ((Ncov : ℝ) * C₂S) * 2 ^ dSep / (C₁S * c ^ dSep)) :=
    mul_nonneg (Nat.cast_nonneg M) (zero_le_one.trans (le_max_left _ _))
  rw [chromaticTilingConstant_def]
  linarith

/-- Strict positivity $C > 0$ of `chromaticTilingConstant`. -/
theorem chromaticTilingConstant_pos (C₁S C₂S c dSep : ℝ) (M Ncov : ℕ) :
    0 < chromaticTilingConstant C₁S C₂S c dSep M Ncov :=
  zero_lt_one.trans_le (one_le_chromaticTilingConstant C₁S C₂S c dSep M Ncov)

/-- Explicit Euclidean power-law prefactor
$C_{\mathrm{Euc}}(n, C_{1,S}, C_{2,S}, c, d_{\mathrm{sep}}, M) > 0$
in $\mathbb{R}^n$, using the $5^n$ Euclidean half-diameter covering bound to eliminate
$N_{\mathrm{cov}}$. -/
noncomputable def chromaticTilingConstantEuclidean (n : ℕ) (C₁S C₂S c dSep : ℝ) (M : ℕ) : ℝ :=
  (M : ℝ) * max 1 ((5 : ℝ) ^ n * C₂S * 2 ^ dSep / (C₁S * c ^ dSep)) + 1

/-- Definitional unfolding of `chromaticTilingConstantEuclidean`. -/
theorem chromaticTilingConstantEuclidean_def (n : ℕ) (C₁S C₂S c dSep : ℝ) (M : ℕ) :
    chromaticTilingConstantEuclidean n C₁S C₂S c dSep M =
      (M : ℝ) * max 1 ((5 : ℝ) ^ n * C₂S * 2 ^ dSep / (C₁S * c ^ dSep)) + 1 := by rfl

/-- Lower bound $1 \le C_{\mathrm{Euc}}$ for `chromaticTilingConstantEuclidean`. -/
theorem one_le_chromaticTilingConstantEuclidean (n : ℕ) (C₁S C₂S c dSep : ℝ) (M : ℕ) :
    1 ≤ chromaticTilingConstantEuclidean n C₁S C₂S c dSep M := by
  have h1 : 0 ≤ (M : ℝ) * max 1 ((5 : ℝ) ^ n * C₂S * 2 ^ dSep / (C₁S * c ^ dSep)) :=
    mul_nonneg (Nat.cast_nonneg M) (zero_le_one.trans (le_max_left _ _))
  rw [chromaticTilingConstantEuclidean_def]
  linarith

/-- Strict positivity $C_{\mathrm{Euc}} > 0$ of `chromaticTilingConstantEuclidean`. -/
theorem chromaticTilingConstantEuclidean_pos (n : ℕ) (C₁S C₂S c dSep : ℝ) (M : ℕ) :
    0 < chromaticTilingConstantEuclidean n C₁S C₂S c dSep M :=
  zero_lt_one.trans_le (one_le_chromaticTilingConstantEuclidean n C₁S C₂S c dSep M)

end ScalingConstants

/-! ### Packing Measure Estimates and Degree Bounds -/

section PackingHelpers

private lemma sum_measure_le_mul_of_pointwise_le {X : Type*} [MeasurableSpace X]
    {ι : Type*} [Fintype ι] (μ : Measure X) {S : Set X}
    (hS_meas : MeasurableSet S)
    {B : ι → Set X} (hB_meas : ∀ i, MeasurableSet (B i)) (hB_sub : ∀ i, B i ⊆ S)
    {M : ℕ} (hmult : ∀ y ∈ S, {i : ι | y ∈ B i}.ncard ≤ M) :
    ∑ i : ι, μ (B i) ≤ (M : ℝ≥0∞) * μ S := by
  classical
  have hmeas_ind : ∀ i : ι, Measurable ((B i).indicator (1 : X → ℝ≥0∞)) := fun i ↦
    measurable_const.indicator (hB_meas i)
  have hterm : ∀ i : ι, μ (B i) = ∫⁻ y in S, (B i).indicator (1 : X → ℝ≥0∞) y ∂μ := fun i ↦ by
    rw [lintegral_indicator_one (hB_meas i), Measure.restrict_apply (hB_meas i),
      Set.inter_eq_left.mpr (hB_sub i)]
  simp_rw [hterm]
  rw [← lintegral_finsetSum Finset.univ fun i _ ↦ hmeas_ind i]
  calc ∫⁻ y in S, ∑ i : ι, (B i).indicator (1 : X → ℝ≥0∞) y ∂μ
      ≤ ∫⁻ _y in S, (M : ℝ≥0∞) ∂μ := by
        refine setLIntegral_mono' hS_meas fun y hy ↦ ?_
        have hsum : ∑ i : ι, (B i).indicator (1 : X → ℝ≥0∞) y =
            ((Finset.univ.filter fun i : ι ↦ y ∈ B i).card : ℝ≥0∞) := by
          simp [Set.indicator_apply, Finset.sum_boole]
        have hcard : (Finset.univ.filter fun i : ι ↦ y ∈ B i).card = {i : ι | y ∈ B i}.ncard := by
          rw [← Set.ncard_coe_finset]
          congr 1
          ext i
          simp
        rw [hsum, hcard]
        exact Nat.cast_le.mpr (hmult y hy)
    _ = (M : ℝ≥0∞) * μ S := by rw [setLIntegral_const, mul_comm]

private lemma degree_le_of_bounded_interfaceBalls_aux {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Set X} {T : Set (Set X)} [Finite T]
    {rMin rMax c dSep C₁S C₂S C_up : ℝ}
    (hT : IsTilePartition F T) (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hc : 0 < c)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    (hC_up_pos : 0 < C_up)
    (houter : ∀ y₀ ∈ separationSet F T, 0 < Metric.diam (separationSet F T) →
      ∀ R : ℝ, 0 < R →
        μH[dSep] (separationSet F T ∩ Metric.ball y₀ R) ≤ ENNReal.ofReal (C_up * R ^ dSep))
    (G : SimpleGraph T) {M : ℕ}
    (hball_outer : ∀ t ∈ T, ∃ x ∈ t, t ⊆ F ∩ Metric.ball x rMax)
    (hiface : ∀ u : T, ∃ z : {v : T // G.Adj u v} → X,
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set X) ∩ closure (e.1 : Set X)) ∧
      (∀ y ∈ separationSet F T,
        {e : {v : T // G.Adj u v} |
          y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M))
    (u : T) :
    ({v : T | G.Adj u v}.ncard : ℝ) ≤
      (M : ℝ) * max 1 (C_up * 2 ^ dSep / (C₁S * c ^ dSep)) * (rMax / rMin) ^ dSep := by
  classical
  let E := {v : T // G.Adj u v}
  have : Fintype E := Fintype.ofFinite E
  have hncard_E : {v : T | G.Adj u v}.ncard = Fintype.card E := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  rw [hncard_E]
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  have hratio_ge : 1 ≤ (rMax / rMin) ^ dSep :=
    Real.one_le_rpow ((one_le_div hrMin).mpr hrMinMax) hS.nonneg_dim
  have hK_ge : 1 ≤ max 1 (C_up * 2 ^ dSep / (C₁S * c ^ dSep)) := le_max_left _ _
  have hK_nn : 0 ≤ max 1 (C_up * 2 ^ dSep / (C₁S * c ^ dSep)) := zero_le_one.trans hK_ge
  by_cases hE_empty : IsEmpty E
  · have h0 : Fintype.card E = 0 := Fintype.card_eq_zero
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hK_nn) (zero_le_one.trans hratio_ge)
  · obtain ⟨e₀⟩ := not_isEmpty_iff.mp hE_empty
    obtain ⟨x_u, _, hxu_ball⟩ := hball_outer u.1 u.2
    obtain ⟨z, hz_mem, hz_sub, hz_mult⟩ := hiface u
    let S := separationSet F T
    let B : E → Set X := fun e ↦ S ∩ Metric.ball (z e) (c * rMin)
    have hcr_pos : 0 < c * rMin := mul_pos hc hrMin
    have hz_in_B : ∀ e : E, z e ∈ B e := fun e ↦ ⟨hz_mem e, Metric.mem_ball_self hcr_pos⟩
    rcases lt_or_ge (Metric.diam S) (c * rMin) with hdiam_lt | hdiam_ge
    · have hB_eq_S : ∀ e : E, B e = S := fun e ↦ by
        refine Subset.antisymm inter_subset_left fun y hy ↦ ⟨hy, Metric.mem_ball.mpr ?_⟩
        exact (Metric.dist_le_diam_of_mem hS.isCompact.isBounded hy (hz_mem e)).trans_lt hdiam_lt
      have hall_mem : {e : E | z e₀ ∈ B e} = Set.univ := by
        ext e
        simp only [mem_ofPred_eq, mem_univ, iff_true, hB_eq_S e]
        exact hz_mem e₀
      have hcard_le_M : Fintype.card E ≤ M := by
        have h1 := hz_mult (z e₀) (hz_mem e₀)
        change {e : E | z e₀ ∈ B e}.ncard ≤ M at h1
        rw [hall_mem, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
        exact h1
      have hcard_real : (Fintype.card E : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard_le_M
      calc (Fintype.card E : ℝ) ≤ (M : ℝ) := hcard_real
        _ = (M : ℝ) * 1 * 1 := by ring
        _ ≤ (M : ℝ) * max 1 (C_up * 2 ^ dSep / (C₁S * c ^ dSep)) * (rMax / rMin) ^ dSep :=
            mul_le_mul (mul_le_mul_of_nonneg_left hK_ge (Nat.cast_nonneg M)) hratio_ge
              zero_le_one (mul_nonneg (Nat.cast_nonneg M) hK_nn)
    · have hdiam_pos : 0 < Metric.diam S := hcr_pos.trans_le hdiam_ge
      have hB_in_u : ∀ e : E, B e ⊆ (u : Set X) := fun e y hy ↦ by
        have hcl := (hz_sub e hy).1
        rwa [(hT.isClosed u.2).closure_eq] at hcl
      have hB_dist_xu : ∀ e : E, ∀ y ∈ B e, dist y x_u < rMax := fun e y hy ↦
        Metric.mem_ball.mp (hxu_ball (hB_in_u e hy)).2
      let S_outer : Set X := S ∩ Metric.ball (z e₀) (2 * rMax)
      have hB_sub_outer : ∀ e : E, B e ⊆ S_outer := fun e y hy ↦ by
        refine ⟨hy.1, Metric.mem_ball.mpr ?_⟩
        have h1 : dist y x_u < rMax := hB_dist_xu e y hy
        have h2 : dist x_u (z e₀) < rMax := by
          rw [dist_comm]
          exact hB_dist_xu e₀ (z e₀) (hz_in_B e₀)
        linarith [dist_triangle y x_u (z e₀)]
      have hS_meas : MeasurableSet S_outer :=
        hS.isCompact.isClosed.measurableSet.inter measurableSet_ball
      have hB_meas : ∀ e : E, MeasurableSet (B e) := fun e ↦
        hS.isCompact.isClosed.measurableSet.inter measurableSet_ball
      have hsum_le : ∑ e : E, μH[dSep] (B e) ≤ (M : ℝ≥0∞) * μH[dSep] S_outer :=
        sum_measure_le_mul_of_pointwise_le μH[dSep] hS_meas hB_meas hB_sub_outer
          fun y hy ↦ hz_mult y hy.1
      have houter_le : μH[dSep] S_outer ≤ ENNReal.ofReal (C_up * (2 * rMax) ^ dSep) :=
        houter (z e₀) (hz_mem e₀) hdiam_pos (2 * rMax) (by positivity)
      have hlow_each : ∀ e : E, ENNReal.ofReal (C₁S * (c * rMin) ^ dSep) ≤ μH[dSep] (B e) :=
        fun e ↦ hS.le_hausdorffMeasure_inter_ball_of_le_diam (hz_mem e) hcr_pos hdiam_ge
      have hlow_sum : (Fintype.card E : ℝ≥0∞) * ENNReal.ofReal (C₁S * (c * rMin) ^ dSep) ≤
          ∑ e : E, μH[dSep] (B e) := by
        calc (Fintype.card E : ℝ≥0∞) * ENNReal.ofReal (C₁S * (c * rMin) ^ dSep)
            = ∑ _e : E, ENNReal.ofReal (C₁S * (c * rMin) ^ dSep) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ e : E, μH[dSep] (B e) := Finset.sum_le_sum fun e _ ↦ hlow_each e
      have hC₁ := hS.c₁_pos
      have hcomb_enn := hlow_sum.trans (hsum_le.trans (mul_le_mul_of_nonneg_left houter_le zero_le))
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcomb_enn
      have hden_pos : 0 < C₁S * (c * rMin) ^ dSep := by positivity
      have hdiv : (Fintype.card E : ℝ) ≤
          (M : ℝ) * (C_up * 2 ^ dSep / (C₁S * c ^ dSep)) * (rMax / rMin) ^ dSep := by
        have h1 : (Fintype.card E : ℝ) ≤
            (M : ℝ) * (C_up * (2 * rMax) ^ dSep) / (C₁S * (c * rMin) ^ dSep) :=
          (le_div_iff₀ hden_pos).mpr hcomb_enn
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (by positivity) hrMax.le, Real.mul_rpow hc.le hrMin.le,
          Real.div_rpow hrMax.le hrMin.le]
        have hrMin_pow : 0 < rMin ^ dSep := Real.rpow_pos_of_pos hrMin dSep
        have hc_pow : 0 < c ^ dSep := Real.rpow_pos_of_pos hc dSep
        field_simp [hC₁.ne', hrMin_pow.ne', hc_pow.ne']
      refine hdiv.trans ?_
      gcongr
      exact le_max_right _ _

private lemma chromaticNumber_le_of_degree_powerLaw {V : Type*} [Finite V]
    (G : SimpleGraph V) {rMin rMax dSep K : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hdSep : 0 ≤ dSep) (hK : 0 ≤ K)
    (hdeg : ∀ u : V, ({v : V | G.Adj u v}.ncard : ℝ) ≤ K * (rMax / rMin) ^ dSep) :
    G.chromaticNumber ≠ ⊤ ∧
      ((G.chromaticNumber.toNat : ℝ)) ≤ (K + 1) * (rMax / rMin) ^ dSep := by
  have hratio_ge : 1 ≤ (rMax / rMin) ^ dSep :=
    Real.one_le_rpow ((one_le_div hrMin).mpr hrMinMax) hdSep
  let Bnd : ℝ := K * (rMax / rMin) ^ dSep
  have hBnd_nn : 0 ≤ Bnd := mul_nonneg hK (zero_le_one.trans hratio_ge)
  let D : ℕ := ⌊Bnd⌋₊
  have hdeg_D : ∀ u : V, {v : V | G.Adj u v}.ncard ≤ D := fun u ↦ Nat.le_floor (hdeg u)
  have hchi_le : G.chromaticNumber ≤ (D + 1 : ℕ) :=
    chromaticNumber_le_add_one_of_degree_le G D hdeg_D
  have hchi_ne_top : G.chromaticNumber ≠ ⊤ :=
    (hchi_le.trans_lt (ENat.natCast_lt_top (D + 1))).ne
  refine ⟨hchi_ne_top, ?_⟩
  have htoNat : G.chromaticNumber.toNat ≤ D + 1 := by
    have hcast : ((G.chromaticNumber.toNat : ℕ) : ℕ∞) ≤ (D + 1 : ℕ) := by
      rwa [ENat.natCast_toNat hchi_ne_top]
    exact Nat.cast_le.mp hcast
  have hD_le : (D : ℝ) ≤ Bnd := Nat.floor_le hBnd_nn
  calc ((G.chromaticNumber.toNat : ℝ)) ≤ ((D + 1 : ℕ) : ℝ) := by exact_mod_cast htoNat
    _ = (D : ℝ) + 1 := by push_cast; ring
    _ ≤ Bnd + 1 := by linarith
    _ ≤ Bnd + (rMax / rMin) ^ dSep := by linarith
    _ = (K + 1) * (rMax / rMin) ^ dSep := by dsimp [Bnd]; ring

private lemma ncard_le_one_of_pairwise_disjoint {X ι : Type*} {B : ι → Set X}
    (hpw : Pairwise fun i j ↦ Disjoint (B i) (B j)) (y : X) :
    {i : ι | y ∈ B i}.ncard ≤ 1 := by
  have hsub : {i : ι | y ∈ B i}.Subsingleton := fun i hi j hj ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hpw hne) hi hj
  have : Finite {i : ι | y ∈ B i} := hsub.finite.to_subtype
  exact Set.ncard_le_one_iff_subsingleton.mpr hsub

end PackingHelpers

/-! ### General Metric-Space Packing and Chromatic Tiling Theorems -/

section MetricChromaticTiling

/-- Packing degree bound for any simple graph `G` on a finite tile partition `T` whose adjacencies
are witnessed by separation-set balls of radius `c * rMin` with pointwise overlap multiplicity at
most `M` on `separationSet F T`, using an explicit half-diameter cover of `separationSet F T` (see
`degree_le_of_bounded_interfaceBalls_euclidean` for the cover-free Euclidean version). -/
theorem degree_le_of_bounded_interfaceBalls {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {F : Set X} {T : Set (Set X)} [Finite T]
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hT : IsTilePartition F T) (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hc : 0 < c)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    {Ncov : ℕ} {zcov : Fin Ncov → X} (hzcov : ∀ i, zcov i ∈ separationSet F T)
    (hcov : separationSet F T ⊆
      ⋃ i : Fin Ncov, Metric.ball (zcov i) (Metric.diam (separationSet F T) / 2))
    (G : SimpleGraph T) {M : ℕ}
    (hball_outer : ∀ t ∈ T, ∃ x ∈ t, t ⊆ F ∩ Metric.ball x rMax)
    (hiface : ∀ u : T, ∃ z : {v : T // G.Adj u v} → X,
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set X) ∩ closure (e.1 : Set X)) ∧
      (∀ y ∈ separationSet F T,
        {e : {v : T // G.Adj u v} |
          y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M))
    (u : T) :
    ({v : T | G.Adj u v}.ncard : ℝ) ≤
      (M : ℝ) * max 1 (max C₂S ((Ncov : ℝ) * C₂S) * 2 ^ dSep /
        (C₁S * c ^ dSep)) * (rMax / rMin) ^ dSep :=
  degree_le_of_bounded_interfaceBalls_aux hT hrMin hrMinMax hc hS
    (lt_of_lt_of_le hS.c₂_pos (le_max_left _ _))
    (fun _ hy₀ hdiam _ hR ↦ hS.hausdorffMeasure_inter_ball_le_of_cover hdiam hzcov hcov hy₀ hR)
    G hball_outer hiface u

/-- General metric-space chromatic-number power-law bound for any simple graph `G` on a finite
tile partition `T` whose adjacencies are witnessed by separation-set balls of radius `c * rMin`
with pointwise overlap multiplicity at most `M` on `separationSet F T`. -/
theorem chromaticNumber_le_of_bounded_interfaceBalls {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {F : Set X} {T : Set (Set X)} [Finite T]
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hT : IsTilePartition F T) (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hc : 0 < c)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    {Ncov : ℕ} {zcov : Fin Ncov → X} (hzcov : ∀ i, zcov i ∈ separationSet F T)
    (hcov : separationSet F T ⊆
      ⋃ i : Fin Ncov, Metric.ball (zcov i) (Metric.diam (separationSet F T) / 2))
    (G : SimpleGraph T) {M : ℕ}
    (hball_outer : ∀ t ∈ T, ∃ x ∈ t, t ⊆ F ∩ Metric.ball x rMax)
    (hiface : ∀ u : T, ∃ z : {v : T // G.Adj u v} → X,
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set X) ∩ closure (e.1 : Set X)) ∧
      (∀ y ∈ separationSet F T,
        {e : {v : T // G.Adj u v} |
          y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M)) :
    G.chromaticNumber ≠ ⊤ ∧
      ((G.chromaticNumber.toNat : ℝ)) ≤
        chromaticTilingConstant C₁S C₂S c dSep M Ncov * (rMax / rMin) ^ dSep := by
  rw [chromaticTilingConstant_def]
  exact chromaticNumber_le_of_degree_powerLaw G hrMin hrMinMax hS.nonneg_dim
    (mul_nonneg (Nat.cast_nonneg M) (zero_le_one.trans (le_max_left _ _)))
    (degree_le_of_bounded_interfaceBalls hT hrMin hrMinMax hc hS hzcov hcov G hball_outer hiface)

/-- Metric-space Chromatic Tiling Theorem under bounded overlap multiplicity: for any compact set
$F \subseteq X$ and any geometrically regular partition $\mathcal{T}$ of $F$ with parameters
$(r_{\min}, r_{\max}, c, d_{\mathrm{sep}})$ whose separation set $S(\mathcal{T})$ is Hausdorff
Ahlfors $(d_{\mathrm{sep}}, C_{1,S}, C_{2,S})$-regular with half-diameter covering number
$N_{\mathrm{cov}}$ and whose interface balls around each tile have pointwise overlap multiplicity
at most $M$ on $S(\mathcal{T})$, the chromatic number $\chi(\mathcal{T})$ is finite and satisfies
$$\chi(\mathcal{T}) \le C \, \left(\frac{r_{\max}}{r_{\min}}\right)^{d_{\mathrm{sep}}},$$
with $C = \mathrm{chromaticTilingConstant}(C_{1,S}, C_{2,S}, c, d_{\mathrm{sep}}, M,
N_{\mathrm{cov}}) > 0$. -/
theorem chromaticTilingTheorem_of_bounded_multiplicity {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Set X} {T : Set (Set X)}
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hF : IsCompact F)
    (hGRP : IsGeomRegularPartitionWith F T rMin rMax c dSep)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    {Ncov : ℕ} {zcov : Fin Ncov → X} (hzcov : ∀ i, zcov i ∈ separationSet F T)
    (hcov : separationSet F T ⊆
      ⋃ i : Fin Ncov, Metric.ball (zcov i) (Metric.diam (separationSet F T) / 2))
    {M : ℕ}
    (hiface : ∀ u : T, ∃ z : {v : T // (partitionGraph F T rMin c).Adj u v} → X,
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set X) ∩ closure (e.1 : Set X)) ∧
      (∀ y ∈ separationSet F T,
        {e : {v : T // (partitionGraph F T rMin c).Adj u v} |
          y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M)) :
    partitionChromaticNumber F T rMin c ≠ ⊤ ∧
      (((partitionChromaticNumber F T rMin c).toNat : ℝ)) ≤
        chromaticTilingConstant C₁S C₂S c dSep M Ncov * (rMax / rMin) ^ dSep := by
  have : Finite T := (hGRP.finite_tiles hF).to_subtype
  rw [partitionChromaticNumber_def]
  exact chromaticNumber_le_of_bounded_interfaceBalls hGRP.isTilePartition hGRP.rMin_pos
    hGRP.rMin_le_rMax hGRP.c_pos hS hzcov hcov (partitionGraph F T rMin c)
    (fun t ht ↦ let ⟨x, hx, _, hsub⟩ := hGRP.exists_ball_subset_and_subset_ball ht; ⟨x, hx, hsub⟩)
    hiface

/-- Metric-space Chromatic Tiling Theorem for pairwise disjoint interface balls ($M = 1$): when
the separation-set interface balls $B_{t'} = S(\mathcal{T}) \cap B(z_{t'}, c \cdot r_{\min})$
around each tile $t \in \mathcal{T}$ are pairwise disjoint,
$$\chi(\mathcal{T}) \le C \, \left(\frac{r_{\max}}{r_{\min}}\right)^{d_{\mathrm{sep}}}$$
with $C = \mathrm{chromaticTilingConstant}(C_{1,S}, C_{2,S}, c, d_{\mathrm{sep}}, 1,
N_{\mathrm{cov}}) > 0$. -/
theorem chromaticTilingTheorem_of_disjoint_balls {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : Set X} {T : Set (Set X)}
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hF : IsCompact F)
    (hGRP : IsGeomRegularPartitionWith F T rMin rMax c dSep)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    {Ncov : ℕ} {zcov : Fin Ncov → X} (hzcov : ∀ i, zcov i ∈ separationSet F T)
    (hcov : separationSet F T ⊆
      ⋃ i : Fin Ncov, Metric.ball (zcov i) (Metric.diam (separationSet F T) / 2))
    (hdisj : ∀ u : T, ∃ z : {v : T // (partitionGraph F T rMin c).Adj u v} → X,
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set X) ∩ closure (e.1 : Set X)) ∧
      Pairwise fun e₁ e₂ ↦
        Disjoint (separationSet F T ∩ Metric.ball (z e₁) (c * rMin))
          (separationSet F T ∩ Metric.ball (z e₂) (c * rMin))) :
    partitionChromaticNumber F T rMin c ≠ ⊤ ∧
      (((partitionChromaticNumber F T rMin c).toNat : ℝ)) ≤
        chromaticTilingConstant C₁S C₂S c dSep 1 Ncov * (rMax / rMin) ^ dSep := by
  refine chromaticTilingTheorem_of_bounded_multiplicity hF hGRP hS hzcov hcov fun u ↦ ?_
  obtain ⟨z, hz_mem, hz_sub, hz_pw⟩ := hdisj u
  exact ⟨z, hz_mem, hz_sub, fun y _ ↦ ncard_le_one_of_pairwise_disjoint hz_pw y⟩

end MetricChromaticTiling

/-! ### Euclidean $\mathbb{R}^n$ Chromatic Tiling Theorems -/

section EuclideanChromaticTiling

/-- Euclidean packing degree bound in $\mathbb{R}^n$: eliminates the external covering parameters
using the $5^n$ Euclidean half-diameter covering bound. -/
theorem degree_le_of_bounded_interfaceBalls_euclidean {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {T : Set (Set (EuclideanSpace ℝ (Fin n)))} [Finite T]
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hT : IsTilePartition F T) (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hc : 0 < c)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    (G : SimpleGraph T) {M : ℕ}
    (hball_outer : ∀ t ∈ T, ∃ x ∈ t, t ⊆ F ∩ Metric.ball x rMax)
    (hiface : ∀ u : T, ∃ z : {v : T // G.Adj u v} → EuclideanSpace ℝ (Fin n),
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set (EuclideanSpace ℝ (Fin n))) ∩
          closure (e.1 : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ y ∈ separationSet F T,
        {e : {v : T // G.Adj u v} |
          y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M))
    (u : T) :
    ({v : T | G.Adj u v}.ncard : ℝ) ≤
      (M : ℝ) * max 1 ((5 : ℝ) ^ n * C₂S * 2 ^ dSep /
        (C₁S * c ^ dSep)) * (rMax / rMin) ^ dSep :=
  degree_le_of_bounded_interfaceBalls_aux hT hrMin hrMinMax hc hS
    (mul_pos (pow_pos (by norm_num) n) hS.c₂_pos)
    (fun _ hy₀ hdiam _ hR ↦ hS.hausdorffMeasure_inter_ball_le_euclidean hdiam hy₀ hR)
    G hball_outer hiface u

/-- Euclidean chromatic-number power-law bound for any simple graph `G` on a finite tile partition
`T` in $\mathbb{R}^n$ whose adjacencies are witnessed by separation-set interface balls of radius
`c * rMin` with pointwise overlap multiplicity at most `M`. -/
theorem chromaticNumber_le_of_bounded_interfaceBalls_euclidean {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {T : Set (Set (EuclideanSpace ℝ (Fin n)))} [Finite T]
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hT : IsTilePartition F T) (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hc : 0 < c)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    (G : SimpleGraph T) {M : ℕ}
    (hball_outer : ∀ t ∈ T, ∃ x ∈ t, t ⊆ F ∩ Metric.ball x rMax)
    (hiface : ∀ u : T, ∃ z : {v : T // G.Adj u v} → EuclideanSpace ℝ (Fin n),
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set (EuclideanSpace ℝ (Fin n))) ∩
          closure (e.1 : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ y ∈ separationSet F T,
        {e : {v : T // G.Adj u v} |
          y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M)) :
    G.chromaticNumber ≠ ⊤ ∧
      ((G.chromaticNumber.toNat : ℝ)) ≤
        chromaticTilingConstantEuclidean n C₁S C₂S c dSep M * (rMax / rMin) ^ dSep := by
  rw [chromaticTilingConstantEuclidean_def]
  exact chromaticNumber_le_of_degree_powerLaw G hrMin hrMinMax hS.nonneg_dim
    (mul_nonneg (Nat.cast_nonneg M) (zero_le_one.trans (le_max_left _ _)))
    (degree_le_of_bounded_interfaceBalls_euclidean hT hrMin hrMinMax hc hS G hball_outer hiface)

/-- Euclidean Chromatic Tiling Theorem under bounded overlap multiplicity: for any compact set
$F \subseteq \mathbb{R}^n$ and any geometrically regular partition $\mathcal{T}$ of $F$ with
parameters $(r_{\min}, r_{\max}, c, d_{\mathrm{sep}})$ whose separation set $S(\mathcal{T})$ is
Hausdorff Ahlfors $(d_{\mathrm{sep}}, C_{1,S}, C_{2,S})$-regular and whose interface balls around
each tile have pointwise overlap multiplicity at most $M$, the chromatic number
$\chi(\mathcal{T})$ is finite and satisfies
$$\chi(\mathcal{T}) \le C_{\mathrm{Euc}}(n, C_{1,S}, C_{2,S}, c, d_{\mathrm{sep}}, M) \,
\left(\frac{r_{\max}}{r_{\min}}\right)^{d_{\mathrm{sep}}}.$$ -/
theorem chromaticTilingTheorem_euclidean_bounded {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {T : Set (Set (EuclideanSpace ℝ (Fin n)))}
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hF : IsCompact F)
    (hGRP : IsGeomRegularPartitionWith F T rMin rMax c dSep)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    {M : ℕ}
    (hiface : ∀ u : T, ∃ z : {v : T // (partitionGraph F T rMin c).Adj u v} →
        EuclideanSpace ℝ (Fin n),
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set (EuclideanSpace ℝ (Fin n))) ∩
          closure (e.1 : Set (EuclideanSpace ℝ (Fin n)))) ∧
      (∀ y ∈ separationSet F T,
        {e : {v : T // (partitionGraph F T rMin c).Adj u v} |
          y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M)) :
    partitionChromaticNumber F T rMin c ≠ ⊤ ∧
      (((partitionChromaticNumber F T rMin c).toNat : ℝ)) ≤
        chromaticTilingConstantEuclidean n C₁S C₂S c dSep M * (rMax / rMin) ^ dSep := by
  have : Finite T := (hGRP.finite_tiles hF).to_subtype
  rw [partitionChromaticNumber_def]
  exact chromaticNumber_le_of_bounded_interfaceBalls_euclidean hGRP.isTilePartition hGRP.rMin_pos
    hGRP.rMin_le_rMax hGRP.c_pos hS (partitionGraph F T rMin c)
    (fun t ht ↦ let ⟨x, hx, _, hsub⟩ := hGRP.exists_ball_subset_and_subset_ball ht; ⟨x, hx, hsub⟩)
    hiface

/-- Euclidean Chromatic Tiling Theorem for pairwise disjoint interface balls ($M = 1$): when the
separation-set interface balls $B_{t'} = S(\mathcal{T}) \cap B(z_{t'}, c \cdot r_{\min})$ around
each tile $t \in \mathcal{T}$ in $\mathbb{R}^n$ are pairwise disjoint,
$$\chi(\mathcal{T}) \le C_{\mathrm{Euc}}(n, C_{1,S}, C_{2,S}, c, d_{\mathrm{sep}}, 1) \,
\left(\frac{r_{\max}}{r_{\min}}\right)^{d_{\mathrm{sep}}}.$$ -/
theorem chromaticTilingTheorem_euclidean_disjoint {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} {T : Set (Set (EuclideanSpace ℝ (Fin n)))}
    {rMin rMax c dSep C₁S C₂S : ℝ}
    (hF : IsCompact F)
    (hGRP : IsGeomRegularPartitionWith F T rMin rMax c dSep)
    (hS : IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T))
    (hdisj : ∀ u : T, ∃ z : {v : T // (partitionGraph F T rMin c).Adj u v} →
        EuclideanSpace ℝ (Fin n),
      (∀ e, z e ∈ separationSet F T) ∧
      (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
        closure (u : Set (EuclideanSpace ℝ (Fin n))) ∩
          closure (e.1 : Set (EuclideanSpace ℝ (Fin n)))) ∧
      Pairwise fun e₁ e₂ ↦
        Disjoint (separationSet F T ∩ Metric.ball (z e₁) (c * rMin))
          (separationSet F T ∩ Metric.ball (z e₂) (c * rMin))) :
    partitionChromaticNumber F T rMin c ≠ ⊤ ∧
      (((partitionChromaticNumber F T rMin c).toNat : ℝ)) ≤
        chromaticTilingConstantEuclidean n C₁S C₂S c dSep 1 * (rMax / rMin) ^ dSep := by
  refine chromaticTilingTheorem_euclidean_bounded hF hGRP hS fun u ↦ ?_
  obtain ⟨z, hz_mem, hz_sub, hz_pw⟩ := hdisj u
  exact ⟨z, hz_mem, hz_sub, fun y _ ↦ ncard_le_one_of_pairwise_disjoint hz_pw y⟩

/-- Existential Euclidean Chromatic Tiling Theorem with uniform constant dependence: for fixed
ambient dimension $n$, separation-set Ahlfors regularity constants $(C_{1,S}, C_{2,S})$, interface
substantiality factor $c$, separation dimension $d_{\mathrm{sep}}$, and overlap multiplicity $M$,
there exists a strictly positive constant $C > 0$ independent of $F$, $\mathcal{T}$,
$|\mathcal{T}|$, $r_{\min}$, and $r_{\max}$ such that every compact $F \subseteq \mathbb{R}^n$ and
every geometrically regular partition $\mathcal{T}$ of $F$ with those separation-set parameters and
interface-ball overlap multiplicity at most $M$ satisfies
$$\chi(\mathcal{T}) \le C \, \left(\frac{r_{\max}}{r_{\min}}\right)^{d_{\mathrm{sep}}}.$$ -/
theorem chromaticTilingTheorem_euclidean_exists_constant
    (n : ℕ) (C₁S C₂S c dSep : ℝ) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Set (EuclideanSpace ℝ (Fin n))) (T : Set (Set (EuclideanSpace ℝ (Fin n))))
        (rMin rMax : ℝ),
        IsCompact F →
        IsGeomRegularPartitionWith F T rMin rMax c dSep →
        IsHausdorffAhlforsRegularWith dSep C₁S C₂S (separationSet F T) →
        (∀ u : T, ∃ z : {v : T // (partitionGraph F T rMin c).Adj u v} →
            EuclideanSpace ℝ (Fin n),
          (∀ e, z e ∈ separationSet F T) ∧
          (∀ e, separationSet F T ∩ Metric.ball (z e) (c * rMin) ⊆
            closure (u : Set (EuclideanSpace ℝ (Fin n))) ∩
              closure (e.1 : Set (EuclideanSpace ℝ (Fin n)))) ∧
          (∀ y ∈ separationSet F T,
            {e : {v : T // (partitionGraph F T rMin c).Adj u v} |
              y ∈ separationSet F T ∩ Metric.ball (z e) (c * rMin)}.ncard ≤ M)) →
        partitionChromaticNumber F T rMin c ≠ ⊤ ∧
          (((partitionChromaticNumber F T rMin c).toNat : ℝ)) ≤ C * (rMax / rMin) ^ dSep :=
  ⟨chromaticTilingConstantEuclidean n C₁S C₂S c dSep M,
    chromaticTilingConstantEuclidean_pos n C₁S C₂S c dSep M,
    fun _ _ _ _ hF hGRP hS hiface ↦
      chromaticTilingTheorem_euclidean_bounded hF hGRP hS hiface⟩

end EuclideanChromaticTiling

end Papers.arxiv_2501_00892
