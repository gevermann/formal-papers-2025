module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Mosig, Andrea Agazzi, Dario Trevisan,
   "Quantitative convergence of trained single layer neural networks to Gaussian processes",
   arXiv:2509.24544 (v1), https://arxiv.org/abs/2509.24544. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import PaperLib.Probability.WassersteinCLT.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Kernel.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Product

/-!
# Properties of the $p$-Wasserstein Distance on Euclidean Spaces

This module formalizes the $p$-Wasserstein coupling, convolution, regular conditional
distribution, and Euclidean joint-law estimates used in `arXiv:2509.24544v1`, stated directly on
`TauCeti.wassersteinEDist` and `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `euclidPair`, `norm_euclidPair_sq`, `euclidPair_sub`, `isometry_euclidPair_right`,
  `measurableEmbedding_euclidPair_right`: $\ell^2$ joint vector `(x, z)` in
  `EuclideanSpace ℝ (Fin n ⊕ Fin m)` and isometric slice embeddings.
- `wasserstein_two_sq_map_le_integral`, `wasserstein_two_sq_triangle_le`,
  `wasserstein_rpow_dirac_right_eq_lintegral`, `wasserstein_rpow_dirac_right_eq_ofReal_integral`:
  squared $2$-Wasserstein coupling/triangle bridges and $p$-th power Dirac identity.
- `wass_prop_1_coupling_bound`, `wass_prop_1_coupling_bound_memLp`, `wass_prop_2_add_indep`,
  `wass_prop_2_add_indep_of_map_eq`, `wass_prop_3_convexity_condDistrib`,
  `wass_prop_4_joint_const_subadd`, `wass_prop_4_joint_const_le_two`,
  `wass_prop_4_joint_const_two_le`, `wass_prop_5_joint_two_le`, `wass_prop_5_joint_le_two`,
  `wass_prop_5_joint_one`: all five parts of Lemma B.1, plus
  counterexample witnesses `wass_prop_4_counterexample_gt_two`,
  `wass_prop_5_counterexample_exponent_two_mul`, and `wass_prop_5_counterexample_not_indep`.

## Source correspondence & errata

- `arXiv:2509.24544v1`, Definition 3.3, Theorem 3.4 (line 1949), Lemma B.1, Remark B.5 (line
  1463), Proposition B.7 (`\label{prop:trevisan}`,
  line 2294).
- **Source discrepancies in Lemma B.1** (lines 1388–1396, 2140–2163; Proposition B.7 uses only
  `wass_prop_4_joint_const_subadd`): (1) in Item 4, $\mathcal{W}_p^p((X,Z),(Y,\lambda)) \le
  \mathcal{W}_p^p(X,Y) + \mathcal{W}_p^p(Z,\lambda)$ holds for $1 \le p \le 2$, while $p \ge 2$
  carries factor $2^{p/2-1}$ (`wass_prop_4_counterexample_gt_two`); (2) in Item 4 (line 1389),
  $\mathcal{W}_p^p(Z,\lambda) = \int \|z-\lambda\|_2^p\,\mathrm{d}\mathbb{P}_Z$ has no outer $1/p$
  exponent; (3) in Item 5 (line 1392), homogeneity gives $\mathcal{W}_p^p$ rather than
  $\mathcal{W}_{2p}^{2p}$ (`wass_prop_5_counterexample_exponent_two_mul`); (4) Item 5 requires
  `IndepFun X Z P₁` and `IndepFun Y V P₂` (`wass_prop_5_counterexample_not_indep`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_24544

section EuclidPair

variable {n m : ℕ}

/-- Joint vector $(x, z)$ in `EuclideanSpace ℝ (Fin n ⊕ Fin m)` with the $\ell^2$ norm. -/
def euclidPair (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim x.ofLp z.ofLp)

theorem euclidPair_def (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    euclidPair x z = WithLp.toLp 2 (Sum.elim x.ofLp z.ofLp) := by rfl

@[simp] theorem euclidPair_ofLp_inl (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
    (i : Fin n) : (euclidPair x z).ofLp (Sum.inl i) = x.ofLp i := by rfl

@[simp] theorem euclidPair_ofLp_inr (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m))
    (j : Fin m) : (euclidPair x z).ofLp (Sum.inr j) = z.ofLp j := by rfl

@[simp] theorem euclidPair_zero :
    euclidPair (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  ext k; rcases k with i | j <;> rfl

@[simp] theorem euclidPair_add (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (z₁ z₂ : EuclideanSpace ℝ (Fin m)) :
    euclidPair x₁ z₁ + euclidPair x₂ z₂ = euclidPair (x₁ + x₂) (z₁ + z₂) := by
  ext k; rcases k with i | j <;> rfl

@[simp] theorem euclidPair_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (z₁ z₂ : EuclideanSpace ℝ (Fin m)) :
    euclidPair x₁ z₁ - euclidPair x₂ z₂ = euclidPair (x₁ - x₂) (z₁ - z₂) := by
  ext k; rcases k with i | j <;> rfl

/-- Squared Euclidean norm of `euclidPair x z` decomposes additively as `‖x‖ ^ 2 + ‖z‖ ^ 2`. -/
@[simp] theorem norm_euclidPair_sq (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin m)) :
    ‖euclidPair x z‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, euclidPair_ofLp_inl,
    euclidPair_ofLp_inr]

@[fun_prop] theorem continuous_euclidPair_uncurry (n m : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      euclidPair q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦ ?_)
  rcases k with i | j
  · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
  · exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

@[fun_prop] theorem measurable_euclidPair_uncurry (n m : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      euclidPair q.1 q.2) :=
  (continuous_euclidPair_uncurry n m).measurable

/-- Fixing the second component `c`, `y ↦ euclidPair y c` is an isometry. -/
theorem isometry_euclidPair_right (c : EuclideanSpace ℝ (Fin m)) :
    Isometry (fun y : EuclideanSpace ℝ (Fin n) ↦ euclidPair y c) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  have hsq : dist (euclidPair y₁ c) (euclidPair y₂ c) ^ 2 = dist y₁ y₂ ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, euclidPair_sub, sub_self, norm_euclidPair_sq, norm_zero]; ring
  nlinarith [sq_nonneg (dist (euclidPair y₁ c) (euclidPair y₂ c) - dist y₁ y₂),
    dist_nonneg (x := euclidPair y₁ c) (y := euclidPair y₂ c), dist_nonneg (x := y₁) (y := y₂)]

/-- Fixing the second component `c`, `y ↦ euclidPair y c` is a measurable embedding. -/
theorem measurableEmbedding_euclidPair_right (c : EuclideanSpace ℝ (Fin m)) :
    MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin n) ↦ euclidPair y c) :=
  (isometry_euclidPair_right c).isClosedEmbedding.measurableEmbedding

private theorem aestronglyMeasurable_euclidPair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X μ) (hZ : AEStronglyMeasurable Z μ) :
    AEStronglyMeasurable (fun ω ↦ euclidPair (X ω) (Z ω)) μ :=
  (continuous_euclidPair_uncurry n m).comp_aestronglyMeasurable (hX.prodMk hZ)

private theorem edist_euclidPair_rpow {p : ℝ} (hp : 0 ≤ p)
    (x y : EuclideanSpace ℝ (Fin n)) (z v : EuclideanSpace ℝ (Fin m)) :
    edist (euclidPair x z) (euclidPair y v) ^ p =
      (edist x y ^ (2 : ℝ) + edist z v ^ (2 : ℝ)) ^ (p / 2) := by
  have hnorm : ‖euclidPair x z - euclidPair y v‖ = (‖x - y‖ ^ 2 + ‖z - v‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← norm_euclidPair_sq (x - y) (z - v), ← euclidPair_sub,
      Real.sqrt_sq (norm_nonneg _)]
  rw [edist_dist, dist_eq_norm, hnorm, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * p = p / 2 by ring,
    ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), edist_dist, dist_eq_norm, edist_dist,
    dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two, Real.rpow_two]

end EuclidPair

section Bridges

private theorem isProbMap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  { measure_univ := by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ,
      measure_univ] }

private theorem isCoupling_map_prodMk {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [PseudoMetricSpace E] [BorelSpace E] {P : Measure Ω}
    {X Y : Ω → E} (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    TauCeti.IsCoupling (P.map fun ω ↦ (X ω, Y ω)) (P.map X) (P.map Y) :=
  ⟨by rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]; rfl,
   by rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)]; rfl⟩

private theorem edist_rpow_eq_ofReal_norm_sub_rpow {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp : 0 ≤ p) (x y : E) :
    edist x y ^ p = ENNReal.ofReal (‖x - y‖ ^ p) := by
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-- Squared $2$-Wasserstein coupling bound by `ENNReal.ofReal (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P)` for
$L^2(P; E)$ random variables. -/
theorem wasserstein_two_sq_map_le_integral {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {X Y : Ω → E} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    TauCeti.wassersteinEDist 2 (P.map X) (P.map Y) ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P) := by
  have hf : Measurable (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) := by fun_prop
  have hint : Integrable (fun ω ↦ ‖X ω - Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hX.aestronglyMeasurable.sub hY.aestronglyMeasurable)).1
      (hX.sub hY)
  refine (wassersteinEDist_two_sq_le_lintegral
    (isCoupling_map_prodMk hX.aestronglyMeasurable hY.aestronglyMeasurable)).trans_eq ?_
  rw [lintegral_map' hf.aemeasurable
      (hX.aestronglyMeasurable.aemeasurable.prodMk hY.aestronglyMeasurable.aemeasurable),
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]

/-- Squared $2$-Wasserstein triangle inequality via $(a + b)^2 \le 2 a^2 + 2 b^2$. -/
theorem wasserstein_two_sq_triangle_le {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    (μ ν ρ : Measure E) [IsFiniteMeasure ν] :
    TauCeti.wassersteinEDist 2 μ ρ ^ (2 : ℝ) ≤
      2 * TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) +
        2 * TauCeti.wassersteinEDist 2 ν ρ ^ (2 : ℝ) := by
  refine (ENNReal.rpow_le_rpow
    (TauCeti.wassersteinEDist_triangle measurable_edist one_le_two μ ν ρ) zero_le_two).trans ?_
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans_eq ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, mul_add]

/-- Exact $p$-th power $p$-Wasserstein distance from a probability measure `μ` to `Measure.dirac c`
as a Lebesgue integral ($p \ge 1$). -/
theorem wasserstein_rpow_dirac_right_eq_lintegral {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {p : ℝ} (hp : 1 ≤ p) (μ : Measure E) [IsProbabilityMeasure μ] (c : E) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac c) ^ p =
      ∫⁻ z, ENNReal.ofReal (‖z - c‖ ^ p) ∂μ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist (ENNReal.ofReal p) μ c]
  have hpow := TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal p) (μ := μ)
    (f := fun z : E ↦ edist z c) (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    (measurable_edist.comp (measurable_id.prodMk measurable_const)).aemeasurable
  rw [ENNReal.toReal_ofReal hp_pos.le] at hpow
  exact hpow.trans (lintegral_congr fun z ↦ edist_rpow_eq_ofReal_norm_sub_rpow hp_pos.le z c)

/-- Bochner-integral form of `wasserstein_rpow_dirac_right_eq_lintegral`. -/
theorem wasserstein_rpow_dirac_right_eq_ofReal_integral {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {p : ℝ} (hp : 1 ≤ p) (μ : Measure E) [IsProbabilityMeasure μ] (c : E)
    (hint : Integrable (fun z ↦ ‖z - c‖ ^ p) μ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) μ (Measure.dirac c) ^ p =
      ENNReal.ofReal (∫ z, ‖z - c‖ ^ p ∂μ) := by
  rw [wasserstein_rpow_dirac_right_eq_lintegral hp μ c,
    ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun z ↦ Real.rpow_nonneg (norm_nonneg _) p)]

end Bridges

section WassersteinProperties

variable {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {n m : ℕ}

/-- $p$-Wasserstein coupling upper bound via Lebesgue $L^p$ integral on `(Ω, P)` for $p \ge 1$. -/
theorem wass_prop_1_coupling_bound {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    {X Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : AEStronglyMeasurable X P) (hY : AEStronglyMeasurable Y P) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map X) (P.map Y) ≤
      (∫⁻ ω, ENNReal.ofReal (‖X ω - Y ω‖ ^ p) ∂P) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      edist z.1 z.2 ^ p) := ENNReal.continuous_rpow_const.measurable.comp measurable_edist
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (p := ENNReal.ofReal p)
    measurable_edist (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    (isCoupling_map_prodMk hX hY)
  rw [ENNReal.toReal_ofReal hp_pos.le,
    lintegral_map' hm.aemeasurable (hX.aemeasurable.prodMk hY.aemeasurable),
    lintegral_congr fun ω ↦ edist_rpow_eq_ofReal_norm_sub_rpow hp_pos.le (X ω) (Y ω)] at hle
  rw [show TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map X) (P.map Y) =
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map X) (P.map Y) ^ p) ^ (1 / p) by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]]
  exact ENNReal.rpow_le_rpow hle (by positivity)

/-- $p$-Wasserstein coupling upper bound in Bochner $L^p(P)$ form. -/
theorem wass_prop_1_coupling_bound_memLp {P : Measure Ω} {p : ℝ} (hp : 1 ≤ p)
    {X Y : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : MemLp X (ENNReal.ofReal p) P) (hY : MemLp Y (ENNReal.ofReal p) P) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map X) (P.map Y) ≤
      ENNReal.ofReal ((∫ ω, ‖X ω - Y ω‖ ^ p ∂P) ^ (1 / p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hrpow := (memLp_norm_rpow_iff
    (hX.aestronglyMeasurable.sub hY.aestronglyMeasurable) hp0 ENNReal.ofReal_ne_top).mpr
      (hX.sub hY)
  rw [ENNReal.div_self hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le,
    memLp_one_iff_integrable] at hrpow
  simp only [Pi.sub_apply] at hrpow
  refine (wass_prop_1_coupling_bound hp hX.aestronglyMeasurable hY.aestronglyMeasurable).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hrpow
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (by positivity)]

/-- Adding identically distributed independent summands `Z` and `Z'` contracts $\mathcal{W}_p$. -/
theorem wass_prop_2_add_indep_of_map_eq {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] (p : ℝ)
    {X Z : Ω₁ → EuclideanSpace ℝ (Fin n)} {Y Z' : Ω₂ → EuclideanSpace ℝ (Fin n)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (hY : AEStronglyMeasurable Y P₂) (hZ' : AEStronglyMeasurable Z' P₂)
    (hXZ : IndepFun X Z P₁) (hYZ' : IndepFun Y Z' P₂) (hZZ' : P₁.map Z = P₂.map Z') :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ X ω + Z ω) (P₂.map fun ω ↦ Y ω + Z' ω) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) (P₂.map Y) := by
  have _ : IsProbabilityMeasure (P₁.map Z) := isProbMap hZ.aemeasurable
  have h1 : P₁.map (fun ω ↦ X ω + Z ω) = (P₁.map X) ∗ (P₁.map Z) :=
    hXZ.map_add_eq_map_conv_map₀ hX.aemeasurable hZ.aemeasurable
  have h2 : P₂.map (fun ω ↦ Y ω + Z' ω) = (P₂.map Y) ∗ (P₁.map Z) :=
    (hYZ'.map_add_eq_map_conv_map₀ hY.aemeasurable hZ'.aemeasurable).trans (by rw [hZZ'])
  rw [h1, h2]
  exact TauCeti.wassersteinEDist_conv_right_le measurable_edist (P₁.map X) (P₂.map Y) (P₁.map Z)

/-- Adding an independent summand `Z` on `(Ω, P)` contracts $\mathcal{W}_p$. -/
theorem wass_prop_2_add_indep {P : Measure Ω} [IsProbabilityMeasure P] (p : ℝ)
    {X Y Z : Ω → EuclideanSpace ℝ (Fin n)} (hX : AEStronglyMeasurable X P)
    (hY : AEStronglyMeasurable Y P) (hZ : AEStronglyMeasurable Z P)
    (hXZ : IndepFun X Z P) (hYZ : IndepFun Y Z P) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P.map fun ω ↦ X ω + Z ω) (P.map fun ω ↦ Y ω + Z ω) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map X) (P.map Y) :=
  wass_prop_2_add_indep_of_map_eq p hX hZ hY hZ hXZ hYZ rfl

/-- Convexity of $\mathcal{W}_p^p$ along the regular conditional distribution
`condDistrib X Z P`. -/
theorem wass_prop_3_convexity_condDistrib {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 1 ≤ p) {X : Ω → EuclideanSpace ℝ (Fin n)} {Z : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P) (hZ : AEStronglyMeasurable Z P)
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (hmX : TauCeti.HasFiniteMoment (ENNReal.ofReal p) (P.map X))
    (hmν : TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (P.map X) ν ^ p ≤
      ∫⁻ z, TauCeti.wassersteinEDist (ENNReal.ofReal p) (condDistrib X Z P z) ν ^ p ∂(P.map Z) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set κ := condDistrib X Z P
  set η : Kernel Unit (EuclideanSpace ℝ (Fin n)) := Kernel.const Unit ν
  set μZ := P.map Z
  have _ : IsProbabilityMeasure μZ := isProbMap hZ.aemeasurable
  have hκ_comp : κ ∘ₘ μZ = P.map X := condDistrib_comp_map hZ.aemeasurable hX.aemeasurable
  have hη_comp : η ∘ₘ Measure.dirac () = ν := by simp [η]
  set f : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun z ↦ TauCeti.wassersteinEDist (ENNReal.ofReal p) (κ z) ν
  have hκ_prob : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦
      (⟨κ z, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :=
    κ.measurable.subtype_mk
  have hν_prob : Measurable (fun _ : EuclideanSpace ℝ (Fin m) ↦
      (⟨ν, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) := measurable_const
  have hf_meas : Measurable f :=
    (TauCeti.measurable_wassersteinEDist (ENNReal.ofReal p)).comp (hκ_prob.prodMk hν_prob)
  have hcomp_le := TauCeti.wassersteinEDist_comp_le_eLpNorm (ENNReal.one_le_ofReal.mpr hp)
    ENNReal.ofReal_ne_top (hκ_comp.symm ▸ hmX) (hη_comp.symm ▸ hmν)
    (TauCeti.isCoupling_prod μZ (Measure.dirac ()))
    (g := fun w : EuclideanSpace ℝ (Fin m) × Unit ↦ f w.1) (.of_forall fun _ ↦ by simp [f, η])
  rw [hκ_comp, hη_comp] at hcomp_le
  have hpow := TauCeti.eLpNorm_rpow_eq_lintegral (ENNReal.ofReal_pos.mpr hp_pos).ne'
    ENNReal.ofReal_ne_top (hf_meas.comp measurable_fst).aemeasurable
    (μ := μZ.prod (Measure.dirac ()))
  rw [ENNReal.toReal_ofReal hp_pos.le] at hpow
  have hmp : MeasurePreserving Prod.fst (μZ.prod (Measure.dirac ())) μZ :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  exact (ENNReal.rpow_le_rpow hcomp_le hp_pos.le).trans_eq
    (hpow.trans (hmp.lintegral_comp (ENNReal.continuous_rpow_const.measurable.comp hf_meas)))

/-- Subadditive joint-law bound ($p \ge 1$): $\mathcal{W}_p((X, Z), (Y, c)) \le
\mathcal{W}_p(X, Y) + \mathcal{W}_p(Z, \delta_c)$. -/
theorem wass_prop_4_joint_const_subadd {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {p : ℝ} (hp : 1 ≤ p) {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (μ_Y : Measure (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin m)) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) (μ_Y.map fun y ↦ euclidPair y c) ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) μ_Y +
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (Measure.dirac c) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have _ : IsProbabilityMeasure (P₁.map X) := isProbMap hX.aemeasurable
  have _ : IsProbabilityMeasure (P₁.map Z) := isProbMap hZ.aemeasurable
  let ν_mid := (P₁.map X).map (fun x ↦ euclidPair x c)
  have _ : IsProbabilityMeasure ν_mid :=
    isProbMap (measurableEmbedding_euclidPair_right c).measurable.aemeasurable
  have h1 : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) ν_mid ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (Measure.dirac c) := by
    rw [show ν_mid = P₁.map (fun ω ↦ euclidPair (X ω) c) from
      AEMeasurable.map_map_of_aemeasurable
        (measurableEmbedding_euclidPair_right c).measurable.aemeasurable hX.aemeasurable]
    have hXXc := isCoupling_map_prodMk (aestronglyMeasurable_euclidPair hX hZ)
      (aestronglyMeasurable_euclidPair hX (aestronglyMeasurable_const (b := c)))
    have hle := TauCeti.wassersteinEDist_rpow_le_lintegral (p := ENNReal.ofReal p)
      measurable_edist (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hXXc
    have hm_pair : Measurable
        (fun z : EuclideanSpace ℝ (Fin n ⊕ Fin m) × EuclideanSpace ℝ (Fin n ⊕ Fin m) ↦
          edist z.1 z.2 ^ p) :=
      ENNReal.continuous_rpow_const.measurable.comp measurable_edist
    rw [ENNReal.toReal_ofReal hp_pos.le] at hle
    have hle' := hle.trans_eq (lintegral_map' hm_pair.aemeasurable
      ((aestronglyMeasurable_euclidPair hX hZ).aemeasurable.prodMk
        (aestronglyMeasurable_euclidPair hX (aestronglyMeasurable_const (b := c))).aemeasurable))
    have hnorm : ∀ ω, edist (euclidPair (X ω) (Z ω)) (euclidPair (X ω) c) ^ p =
        ENNReal.ofReal (‖Z ω - c‖ ^ p) := fun ω ↦ by
      rw [edist_rpow_eq_ofReal_norm_sub_rpow hp_pos.le]
      have hsq : ‖euclidPair (X ω) (Z ω) - euclidPair (X ω) c‖ ^ 2 = ‖Z ω - c‖ ^ 2 := by
        rw [euclidPair_sub, sub_self, norm_euclidPair_sq, norm_zero]; ring
      have hn : ‖euclidPair (X ω) (Z ω) - euclidPair (X ω) c‖ = ‖Z ω - c‖ := by
        nlinarith [sq_nonneg (‖euclidPair (X ω) (Z ω) - euclidPair (X ω) c‖ - ‖Z ω - c‖),
          norm_nonneg (euclidPair (X ω) (Z ω) - euclidPair (X ω) c), norm_nonneg (Z ω - c)]
      rw [hn]
    have hle'' : TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω))
        (P₁.map fun ω ↦ euclidPair (X ω) c) ^ p ≤
        ∫⁻ ω, ENNReal.ofReal (‖Z ω - c‖ ^ p) ∂P₁ :=
      hle'.trans_eq (lintegral_congr hnorm)
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦ ENNReal.ofReal (‖z - c‖ ^ p)) := by
      fun_prop
    rw [← lintegral_map' hm.aemeasurable hZ.aemeasurable,
      ← wasserstein_rpow_dirac_right_eq_lintegral hp (P₁.map Z) c] at hle''
    exact (ENNReal.rpow_le_rpow_iff hp_pos).mp hle''
  refine (TauCeti.wassersteinEDist_triangle measurable_edist (ENNReal.one_le_ofReal.mpr hp)
    _ ν_mid _).trans ?_
  rw [TauCeti.wassersteinEDist_map_eq (measurableEmbedding_euclidPair_right c)
    (isometry_euclidPair_right c) (P₁.map X) μ_Y, add_comm]
  gcongr

private theorem wass_prop_4_rpow_le_mul {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {p : ℝ} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hC : ∀ a b : ℝ≥0∞, (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (p / 2) ≤ C * (a ^ p + b ^ p))
    {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (μ_Y : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ_Y]
    (c : EuclideanSpace ℝ (Fin m)) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) (μ_Y.map fun y ↦ euclidPair y c) ^ p ≤
      C * (TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) μ_Y ^ p +
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (Measure.dirac c) ^ p) := by
  let Triple := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have _ : IsProbabilityMeasure (P₁.map X) := isProbMap hX.aemeasurable
  have _ : IsProbabilityMeasure (P₁.map Z) := isProbMap hZ.aemeasurable
  set ρ_XZ := P₁.map (fun ω ↦ (X ω, Z ω))
  have _ : IsProbabilityMeasure ρ_XZ := isProbMap (hX.aemeasurable.prodMk hZ.aemeasurable)
  obtain ⟨π_XY, hπ_XY, hπ_val⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := ENNReal.ofReal p) hp0 ENNReal.ofReal_ne_top (P₁.map X) μ_Y
    ⟨(P₁.map X).prod μ_Y, TauCeti.isCoupling_prod _ μ_Y⟩
  have hfst_eq : π_XY.fst = ρ_XZ.fst := by
    rw [hπ_XY.fst_eq, Measure.fst, AEMeasurable.map_map_of_aemeasurable
      measurable_fst.aemeasurable (hX.aemeasurable.prodMk hZ.aemeasurable)]
    congr 1
  obtain ⟨γ, hγπ, hγρ⟩ := MeasureTheory.Measure.exists_glue_of_fst_eq (π := π_XY) (ρ := ρ_XZ)
    hfst_eq
  let Ψ : Triple → EuclideanSpace ℝ (Fin n ⊕ Fin m) × EuclideanSpace ℝ (Fin n ⊕ Fin m) :=
    fun u ↦ (euclidPair u.1 u.2.2, euclidPair u.2.1 c)
  have hΨ : Measurable Ψ := ((measurable_euclidPair_uncurry n m).comp
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk
    ((measurable_euclidPair_uncurry n m).comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_const))
  have hσ : TauCeti.IsCoupling (γ.map Ψ)
      (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) (μ_Y.map fun y ↦ euclidPair y c) := by
    refine ⟨?_, ?_⟩
    · have hc : Prod.fst ∘ Ψ =
          (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ euclidPair q.1 q.2) ∘
            Prod.map id Prod.snd := rfl
      rw [Measure.fst, Measure.map_map measurable_fst hΨ, hc, ← Measure.map_map
        (measurable_euclidPair_uncurry n m) (measurable_id.prodMap measurable_snd), hγρ,
        AEMeasurable.map_map_of_aemeasurable (measurable_euclidPair_uncurry n m).aemeasurable
          (hX.aemeasurable.prodMk hZ.aemeasurable)]
      congr 1
    · have hc : Prod.snd ∘ Ψ = ((fun y : EuclideanSpace ℝ (Fin n) ↦ euclidPair y c) ∘ Prod.snd) ∘
          Prod.map id Prod.fst := rfl
      rw [Measure.snd, Measure.map_map measurable_snd hΨ, hc, ← Measure.map_map
        ((measurableEmbedding_euclidPair_right c).measurable.comp measurable_snd)
        (measurable_id.prodMap measurable_fst), hγπ, ← Measure.map_map
        (measurableEmbedding_euclidPair_right c).measurable measurable_snd, ← Measure.snd,
        hπ_XY.snd_eq]
  have hle0 := TauCeti.wassersteinEDist_rpow_le_lintegral (p := ENNReal.ofReal p)
    measurable_edist hp0 ENNReal.ofReal_ne_top hσ
  rw [ENNReal.toReal_ofReal hp_pos.le] at hle0
  have hle : TauCeti.wassersteinEDist (ENNReal.ofReal p)
      (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) (μ_Y.map fun y ↦ euclidPair y c) ^ p ≤
      ∫⁻ u, (edist u.1 u.2.1 ^ (2 : ℝ) + edist u.2.2 c ^ (2 : ℝ)) ^ (p / 2) ∂γ :=
    (hle0.trans_eq (lintegral_map
      (ENNReal.continuous_rpow_const.measurable.comp measurable_edist) hΨ)).trans_eq
      (lintegral_congr fun u ↦ edist_euclidPair_rpow hp_pos.le u.1 u.2.1 u.2.2 c)
  have hm1 : Measurable (fun u : Triple ↦ edist u.1 u.2.1 ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (measurable_edist.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hm2 : Measurable (fun u : Triple ↦ edist u.2.2 c ^ p) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (measurable_edist.comp ((measurable_snd.comp measurable_snd).prodMk measurable_const))
  have hXY : ∫⁻ u, edist u.1 u.2.1 ^ p ∂γ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) μ_Y ^ p := by
    have hpow := TauCeti.eLpNorm_rpow_eq_lintegral (p := ENNReal.ofReal p) (μ := π_XY)
      hp0 ENNReal.ofReal_ne_top measurable_edist.aemeasurable
    rw [ENNReal.toReal_ofReal hp_pos.le, hπ_val] at hpow
    exact (lintegral_map (ENNReal.continuous_rpow_const.measurable.comp measurable_edist)
      (measurable_id.prodMap measurable_fst)).symm.trans (hγπ.symm ▸ hpow.symm)
  have hZc : ∫⁻ u, edist u.2.2 c ^ p ∂γ =
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (Measure.dirac c) ^ p := by
    have hz : γ.map (Prod.snd ∘ Prod.snd) = P₁.map Z := by
      have hc : (Prod.snd ∘ Prod.snd : Triple → EuclideanSpace ℝ (Fin m)) =
        Prod.snd ∘ Prod.map id Prod.snd := rfl
      rw [hc, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd), hγρ,
        AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
          (hX.aemeasurable.prodMk hZ.aemeasurable)]
      congr 1
    have hm : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦ edist z c ^ p) :=
      ENNReal.continuous_rpow_const.measurable.comp
        (measurable_edist.comp (measurable_id.prodMk measurable_const))
    have h1 : (∫⁻ u, edist u.2.2 c ^ p ∂γ) = ∫⁻ z, edist z c ^ p ∂(P₁.map Z) :=
      (lintegral_map hm (measurable_snd.comp measurable_snd)).symm.trans (by rw [hz])
    exact h1.trans ((lintegral_congr fun z ↦
      edist_rpow_eq_ofReal_norm_sub_rpow hp_pos.le z c).trans
        (wasserstein_rpow_dirac_right_eq_lintegral hp (P₁.map Z) c).symm)
  refine (hle.trans (lintegral_mono fun u ↦ hC _ _)).trans_eq ?_
  exact (lintegral_const_mul C (hm1.add hm2)).trans
    (congrArg (C * ·) ((lintegral_add_left hm1 _).trans (by rw [hXY, hZc])))

/-- Subquadratic joint-law bound against a Dirac constant ($1 \le p \le 2$):
$\mathcal{W}_p^p((X, Z), (Y, c)) \le \mathcal{W}_p^p(X, Y) + \mathcal{W}_p^p(Z, \delta_c)$. -/
theorem wass_prop_4_joint_const_le_two {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (μ_Y : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ_Y]
    (c : EuclideanSpace ℝ (Fin m)) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) (μ_Y.map fun y ↦ euclidPair y c) ^ p ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) μ_Y ^ p +
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (Measure.dirac c) ^ p := by
  simpa using wass_prop_4_rpow_le_mul hp1 (C := 1) (fun a b ↦ by
    rw [one_mul]
    refine (ENNReal.rpow_add_le_add_rpow (a ^ (2 : ℝ)) (b ^ (2 : ℝ)) (p := p / 2)
      (by linarith) (by linarith)).trans_eq ?_
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]) hX hZ μ_Y c

/-- Superquadratic joint-law bound against a Dirac constant ($p \ge 2$):
$\mathcal{W}_p^p((X, Z), (Y, c)) \le
2^{p/2 - 1}(\mathcal{W}_p^p(X, Y) + \mathcal{W}_p^p(Z, \delta_c))$. -/
theorem wass_prop_4_joint_const_two_le {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {p : ℝ} (hp2 : 2 ≤ p) {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (μ_Y : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ_Y]
    (c : EuclideanSpace ℝ (Fin m)) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) (μ_Y.map fun y ↦ euclidPair y c) ^ p ≤
      (2 : ℝ≥0∞) ^ (p / 2 - 1) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) μ_Y ^ p +
          TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (Measure.dirac c) ^ p) :=
  wass_prop_4_rpow_le_mul (by linarith) (fun a b ↦ by
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow (a ^ (2 : ℝ)) (b ^ (2 : ℝ))
      (p := p / 2) (by linarith)).trans_eq ?_
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]) hX hZ μ_Y c

private theorem map_toLp_prod_euclidPair {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (p' : ℝ≥0∞)
    {A : Ω' → EuclideanSpace ℝ (Fin n)} {B : Ω' → EuclideanSpace ℝ (Fin m)}
    (hA : AEStronglyMeasurable A P') (hB : AEStronglyMeasurable B P') (hAB : IndepFun A B P') :
    (((P'.map A).prod (P'.map B)).map (WithLp.toLp p')).map
        (fun q : WithLp p' (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
          euclidPair q.ofLp.1 q.ofLp.2) =
      P'.map (fun ω ↦ euclidPair (A ω) (B ω)) := by
  have hT : Measurable (fun q : WithLp p' (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      euclidPair q.ofLp.1 q.ofLp.2) :=
    (measurable_euclidPair_uncurry n m).comp (WithLp.measurable_ofLp p' _)
  have hc : (fun q : WithLp p' (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      euclidPair q.ofLp.1 q.ofLp.2) ∘ WithLp.toLp p' = fun q ↦ euclidPair q.1 q.2 := rfl
  rw [Measure.map_map hT (WithLp.measurable_toLp p' _), hc,
    ← hAB.map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable (measurable_euclidPair_uncurry n m).aemeasurable
      (hA.aemeasurable.prodMk hB.aemeasurable)]
  congr 1

private theorem wass_prop_5_core {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {p : ℝ} (hp1 : 1 ≤ p) (K : ℝ≥0)
    (hK : ∀ a b : ℝ≥0∞, (a ^ (2 : ℝ) + b ^ (2 : ℝ)) ^ (p / 2) ≤ (K : ℝ≥0∞) ^ p * (a ^ p + b ^ p))
    {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    {Y : Ω₂ → EuclideanSpace ℝ (Fin n)} {V : Ω₂ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (hY : AEStronglyMeasurable Y P₂) (hV : AEStronglyMeasurable V P₂)
    (hXZ : IndepFun X Z P₁) (hYV : IndepFun Y V P₂) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω))
        (P₂.map fun ω ↦ euclidPair (Y ω) (V ω)) ^ p ≤
      ((K : ℝ≥0∞) ^ p) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) (P₂.map Y) ^ p +
          TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (P₂.map V) ^ p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let p' := ENNReal.ofReal p
  let _ : Fact (1 ≤ p') := ⟨ENNReal.one_le_ofReal.mpr hp1⟩
  have hp'_pos : 0 < p'.toReal := by rw [ENNReal.toReal_ofReal hp_pos.le]; exact hp_pos
  have _ : IsProbabilityMeasure (P₁.map X) := isProbMap hX.aemeasurable
  have _ : IsProbabilityMeasure (P₁.map Z) := isProbMap hZ.aemeasurable
  have _ : IsProbabilityMeasure (P₂.map Y) := isProbMap hY.aemeasurable
  have _ : IsProbabilityMeasure (P₂.map V) := isProbMap hV.aemeasurable
  let T : WithLp p' (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) →
      EuclideanSpace ℝ (Fin n ⊕ Fin m) := fun q ↦ euclidPair q.ofLp.1 q.ofLp.2
  have hT : Measurable T :=
    (measurable_euclidPair_uncurry n m).comp (WithLp.measurable_ofLp p' _)
  have hLip : LipschitzWith K T := fun q₁ q₂ ↦ by
    refine (ENNReal.rpow_le_rpow_iff hp_pos).1 ?_
    rw [edist_euclidPair_rpow hp_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    refine (hK _ _).trans_eq ?_
    have htoLp := TauCeti.edist_toLp_rpow (p := p') hp'_pos q₁.ofLp q₂.ofLp
    rw [ENNReal.toReal_ofReal hp_pos.le, WithLp.toLp_ofLp, WithLp.toLp_ofLp] at htoLp
    rw [htoLp]
  let μ₁₂ := ((P₁.map X).prod (P₁.map Z)).map (WithLp.toLp p')
  let ν₁₂ := ((P₂.map Y).prod (P₂.map V)).map (WithLp.toLp p')
  have _ : IsProbabilityMeasure μ₁₂ := isProbMap (WithLp.measurable_toLp p' _).aemeasurable
  have _ : IsProbabilityMeasure ν₁₂ := isProbMap (WithLp.measurable_toLp p' _).aemeasurable
  rw [← map_toLp_prod_euclidPair p' hX hZ hXZ, ← map_toLp_prod_euclidPair p' hY hV hYV]
  have hmap := ENNReal.rpow_le_rpow
    (TauCeti.wassersteinEDist_map_le_mul (p := p') measurable_edist hT hLip μ₁₂ ν₁₂) hp_pos.le
  have hprod := TauCeti.wassersteinEDist_map_toLp_prod_rpow (p := p')
    (μ₁ := P₁.map X) (μ₂ := P₁.map Z) (ν₁ := P₂.map Y) (ν₂ := P₂.map V)
    ENNReal.ofReal_ne_top measurable_edist measurable_edist
  rw [ENNReal.toReal_ofReal hp_pos.le] at hprod
  exact hmap.trans_eq ((ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le).trans (by rw [hprod]))

/-- Independent joint-law bound ($p \ge 2$): $\mathcal{W}_p^p((X, Z), (Y, V)) \le 2^{p/2 - 1}
(\mathcal{W}_p^p(X, Y) + \mathcal{W}_p^p(Z, V))$. -/
theorem wass_prop_5_joint_two_le {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {p : ℝ} (hp2 : 2 ≤ p)
    {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    {Y : Ω₂ → EuclideanSpace ℝ (Fin n)} {V : Ω₂ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (hY : AEStronglyMeasurable Y P₂) (hV : AEStronglyMeasurable V P₂)
    (hXZ : IndepFun X Z P₁) (hYV : IndepFun Y V P₂) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω))
        (P₂.map fun ω ↦ euclidPair (Y ω) (V ω)) ^ p ≤
      (2 : ℝ≥0∞) ^ (p / 2 - 1) *
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) (P₂.map Y) ^ p +
          TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (P₂.map V) ^ p) := by
  let K : ℝ≥0 := (2 : ℝ≥0) ^ (1 / 2 - 1 / p)
  have hKp : ((K : ℝ≥0∞) ^ p) = (2 : ℝ≥0∞) ^ (p / 2 - 1) := by
    rw [ENNReal.coe_rpow_of_nonneg _ (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hp2)),
      ENNReal.coe_ofNat, ← ENNReal.rpow_mul, show (1 / 2 - 1 / p) * p = p / 2 - 1 by field_simp]
  refine hKp ▸ wass_prop_5_core (by linarith) K (fun a b ↦ ?_) hX hZ hY hV hXZ hYV
  rw [hKp]
  refine (ENNReal.rpow_add_le_mul_rpow_add_rpow (a ^ (2 : ℝ)) (b ^ (2 : ℝ))
    (p := p / 2) (by linarith)).trans_eq ?_
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]

/-- Independent joint-law bound ($1 \le p \le 2$): $\mathcal{W}_p^p((X, Z), (Y, V)) \le
\mathcal{W}_p^p(X, Y) + \mathcal{W}_p^p(Z, V)$. -/
theorem wass_prop_5_joint_le_two {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    {Y : Ω₂ → EuclideanSpace ℝ (Fin n)} {V : Ω₂ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (hY : AEStronglyMeasurable Y P₂) (hV : AEStronglyMeasurable V P₂)
    (hXZ : IndepFun X Z P₁) (hYV : IndepFun Y V P₂) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω))
        (P₂.map fun ω ↦ euclidPair (Y ω) (V ω)) ^ p ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map X) (P₂.map Y) ^ p +
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (P₁.map Z) (P₂.map V) ^ p := by
  simpa using wass_prop_5_core hp1 1 (fun a b ↦ by
    rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul]
    refine (ENNReal.rpow_add_le_add_rpow (a ^ (2 : ℝ)) (b ^ (2 : ℝ)) (p := p / 2)
      (by linarith) (by linarith)).trans_eq ?_
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring])
    hX hZ hY hV hXZ hYV

/-- Independent joint-law $1$-Wasserstein bound: $\mathcal{W}_1((X, Z), (Y, V)) \le
\mathcal{W}_1(X, Y) + \mathcal{W}_1(Z, V)$. -/
theorem wass_prop_5_joint_one {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : Ω₁ → EuclideanSpace ℝ (Fin n)} {Z : Ω₁ → EuclideanSpace ℝ (Fin m)}
    {Y : Ω₂ → EuclideanSpace ℝ (Fin n)} {V : Ω₂ → EuclideanSpace ℝ (Fin m)}
    (hX : AEStronglyMeasurable X P₁) (hZ : AEStronglyMeasurable Z P₁)
    (hY : AEStronglyMeasurable Y P₂) (hV : AEStronglyMeasurable V P₂)
    (hXZ : IndepFun X Z P₁) (hYV : IndepFun Y V P₂) :
    TauCeti.wassersteinEDist 1
        (P₁.map fun ω ↦ euclidPair (X ω) (Z ω))
        (P₂.map fun ω ↦ euclidPair (Y ω) (V ω)) ≤
      TauCeti.wassersteinEDist 1 (P₁.map X) (P₂.map Y) +
        TauCeti.wassersteinEDist 1 (P₁.map Z) (P₂.map V) := by
  simpa using wass_prop_5_joint_le_two (p := 1) le_rfl one_le_two hX hZ hY hV hXZ hYV

end WassersteinProperties

section Counterexamples

/-- At $p = 4 > 2$, deterministic vectors in `EuclideanSpace ℝ (Fin 1)` refute the unweighted
bound $\mathcal{W}_p^p((X, Z), (Y, c)) \le \mathcal{W}_p^p(X, Y) + \mathcal{W}_p^p(Z, \delta_c)$. -/
theorem wass_prop_4_counterexample_gt_two :
    ∃ (P₁ : Measure Unit) (_ : IsProbabilityMeasure P₁) (X Z : Unit → EuclideanSpace ℝ (Fin 1))
      (μ_Y : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure μ_Y)
      (c : EuclideanSpace ℝ (Fin 1)), Measurable X ∧ Measurable Z ∧
      ¬ (TauCeti.wassersteinEDist (ENNReal.ofReal 4)
            (P₁.map fun ω ↦ euclidPair (X ω) (Z ω)) (μ_Y.map fun y ↦ euclidPair y c) ^ (4 : ℝ) ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal 4) (P₁.map X) μ_Y ^ (4 : ℝ) +
            TauCeti.wassersteinEDist (ENNReal.ofReal 4)
              (P₁.map Z) (Measure.dirac c) ^ (4 : ℝ)) := by
  let e₁ : EuclideanSpace ℝ (Fin 1) := euclideanSpaceFinOneEquiv 1
  refine ⟨Measure.dirac (), inferInstance, fun _ ↦ e₁, fun _ ↦ e₁, Measure.dirac 0, inferInstance,
    0, measurable_const, measurable_const, ?_⟩
  have he₁ : ‖e₁‖ = 1 := by rw [euclideanSpaceFinOneEquiv.norm_map, norm_one]
  have hpair : ‖euclidPair e₁ e₁‖ ^ (4 : ℝ) = 4 := by
    rw [show (4 : ℝ) = (2 : ℕ) * (2 : ℕ) by norm_num, Real.rpow_mul (norm_nonneg _),
      Real.rpow_natCast, Real.rpow_natCast, norm_euclidPair_sq, he₁]; norm_num
  simp only [Measure.map_dirac' measurable_const,
    Measure.map_dirac' (measurableEmbedding_euclidPair_right 0).measurable, euclidPair_zero,
    TauCeti.wassersteinEDist_dirac_dirac (by norm_num : ENNReal.ofReal 4 ≠ 0)]
  rw [edist_rpow_eq_ofReal_norm_sub_rpow (by norm_num) (euclidPair e₁ e₁) 0,
    edist_rpow_eq_ofReal_norm_sub_rpow (by norm_num) e₁ 0, sub_zero, sub_zero, hpair, he₁]
  norm_num

/-- At $p = 2$, independent deterministic vectors in `EuclideanSpace ℝ (Fin 1)` of norm $1/2$
refute replacing $\mathcal{W}_p^p$ by $\mathcal{W}_{2p}^{2p}$ in `wass_prop_5_joint_two_le`. -/
theorem wass_prop_5_counterexample_exponent_two_mul :
    ∃ (P : Measure Unit) (_ : IsProbabilityMeasure P) (X Z : Unit → EuclideanSpace ℝ (Fin 1)),
      Measurable X ∧ Measurable Z ∧ IndepFun X Z P ∧ IndepFun Z Z P ∧
      ¬ (TauCeti.wassersteinEDist (ENNReal.ofReal 2)
            (P.map fun ω ↦ euclidPair (X ω) (Z ω))
            (P.map fun ω ↦ euclidPair (Z ω) (Z ω)) ^ (2 : ℝ) ≤
          (2 : ℝ≥0∞) ^ ((2 : ℝ) / 2 - 1) *
            (TauCeti.wassersteinEDist (ENNReal.ofReal 4) (P.map X) (P.map Z) ^ (4 : ℝ) +
              TauCeti.wassersteinEDist (ENNReal.ofReal 4) (P.map Z) (P.map Z) ^ (4 : ℝ))) := by
  let v : EuclideanSpace ℝ (Fin 1) := euclideanSpaceFinOneEquiv (1 / 2 : ℝ)
  refine ⟨Measure.dirac (), inferInstance, fun _ ↦ v, fun _ ↦ 0, measurable_const,
    measurable_const, indepFun_const_left _ _, indepFun_const_left _ _, ?_⟩
  have hv : ‖v‖ = 1 / 2 := by
    rw [euclideanSpaceFinOneEquiv.norm_map, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hsq : ‖euclidPair v (0 : EuclideanSpace ℝ (Fin 1))‖ ^ (2 : ℝ) = 1 / 4 := by
    rw [Real.rpow_two, norm_euclidPair_sq, hv, norm_zero]; norm_num
  simp only [Measure.map_dirac' measurable_const, euclidPair_zero,
    TauCeti.wassersteinEDist_dirac_dirac (by norm_num : ENNReal.ofReal 2 ≠ 0),
    TauCeti.wassersteinEDist_dirac_dirac (by norm_num : ENNReal.ofReal 4 ≠ 0), edist_self]
  rw [edist_rpow_eq_ofReal_norm_sub_rpow (by norm_num)
      (euclidPair v (0 : EuclideanSpace ℝ (Fin 1))) 0,
    edist_rpow_eq_ofReal_norm_sub_rpow (by norm_num) v 0, sub_zero, sub_zero, hsq, hv]
  norm_num

/-- Dependent Rademacher pairs $(X, X)$ and $(X, -X)$ on $(\mathbb{R}, \mathrm{rademacherLaw})$
satisfy $\mathcal{W}_1(X, Y) = \mathcal{W}_1(Z, V) = 0$ yet $\mathcal{W}_1((X, Z), (Y, V)) > 0$. -/
theorem wass_prop_5_counterexample_not_indep :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (X Z Y V : ℝ → EuclideanSpace ℝ (Fin 1)),
      Measurable X ∧ Measurable Z ∧ Measurable Y ∧ Measurable V ∧
      TauCeti.wassersteinEDist 1 (P.map X) (P.map Y) = 0 ∧
      TauCeti.wassersteinEDist 1 (P.map Z) (P.map V) = 0 ∧
      ¬ (TauCeti.wassersteinEDist 1
          (P.map fun ω ↦ euclidPair (X ω) (Z ω)) (P.map fun ω ↦ euclidPair (Y ω) (V ω)) ≤
        TauCeti.wassersteinEDist 1 (P.map X) (P.map Y) +
          TauCeti.wassersteinEDist 1 (P.map Z) (P.map V)) := by
  let X : ℝ → EuclideanSpace ℝ (Fin 1) := euclideanSpaceFinOneEquiv
  let V : ℝ → EuclideanSpace ℝ (Fin 1) := fun ω ↦ euclideanSpaceFinOneEquiv (-ω)
  have hX : Measurable X := euclideanSpaceFinOneEquiv.continuous.measurable
  have hV : Measurable V := hX.comp measurable_neg
  have hXV_law : rademacherLaw.map X = rademacherLaw.map V := by
    have hneg : rademacherLaw.map Neg.neg = rademacherLaw := by
      ext t ht
      rw [Measure.map_apply measurable_neg ht, rademacherLaw_def]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
        Measure.dirac_apply' _ ht, Measure.dirac_apply' _ (measurable_neg ht)]
      by_cases h1 : (1 : ℝ) ∈ t <;> by_cases hm1 : (-1 : ℝ) ∈ t <;>
        simp [h1, hm1, add_comm]
    rw [show V = X ∘ Neg.neg from rfl, ← Measure.map_map hX measurable_neg, hneg]
  refine ⟨rademacherLaw, inferInstance, X, X, X, V, hX, hX, hX, hV,
    TauCeti.wassersteinEDist_self 1 _, by rw [← hXV_law, TauCeti.wassersteinEDist_self], ?_⟩
  rw [TauCeti.wassersteinEDist_self, ← hXV_law, TauCeti.wassersteinEDist_self, add_zero,
    nonpos_iff_eq_zero]
  intro hzero
  have hXX : Measurable (fun ω : ℝ ↦ euclidPair (X ω) (X ω)) := by fun_prop
  have hXV : Measurable (fun ω : ℝ ↦ euclidPair (X ω) (V ω)) := by fun_prop
  have _ : IsProbabilityMeasure (rademacherLaw.map fun ω ↦ euclidPair (X ω) (X ω)) :=
    isProbMap hXX.aemeasurable
  have heq := TauCeti.eq_of_wassersteinEDist_eq_zero one_ne_zero _ _ hzero
  set S : Set (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) := {u | u.ofLp (Sum.inl 0) = u.ofLp (Sum.inr 0)}
  have hS : MeasurableSet S := measurableSet_eq_fun (PiLp.continuous_apply 2 _ _).measurable
    (PiLp.continuous_apply 2 _ _).measurable
  have hm1 : (rademacherLaw.map fun ω ↦ euclidPair (X ω) (X ω)) S = 1 := by
    rw [Measure.map_apply hXX hS, show (fun ω ↦ euclidPair (X ω) (X ω)) ⁻¹' S = Set.univ from
      Set.eq_univ_of_forall fun _ ↦ rfl, measure_univ]
  have hm2 : (rademacherLaw.map fun ω ↦ euclidPair (X ω) (V ω)) S = 0 := by
    have hpre : (fun ω : ℝ ↦ euclidPair (X ω) (V ω)) ⁻¹' S = {(0 : ℝ)} := by
      ext ω
      change (euclidPair (X ω) (V ω)).ofLp (Sum.inl 0) =
        (euclidPair (X ω) (V ω)).ofLp (Sum.inr 0) ↔ ω ∈ {(0 : ℝ)}
      simp only [euclidPair_ofLp_inl, euclidPair_ofLp_inr, X, V,
        euclideanSpaceFinOneEquiv_apply, Set.mem_singleton_iff]
      exact ⟨fun h : ω = -ω ↦ by linarith, fun h ↦ by simp [h]⟩
    rw [Measure.map_apply hXV hS, hpre, rademacherLaw_def]; simp [Set.mem_singleton_iff]
  rw [heq, hm2] at hm1
  exact zero_ne_one hm1

end Counterexamples

end Papers.arxiv_2509_24544
