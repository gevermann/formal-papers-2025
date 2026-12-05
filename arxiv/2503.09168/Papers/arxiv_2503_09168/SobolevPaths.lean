module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.ButtazzoLSC
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.Instances.ENNReal

/-!
# Section 3 (Part 2b, Sobolev Paths): Sobolev Path Space, $W^{1,q}$ Equivalence, and Semicontinuity

This module formalizes the Sobolev path space $W^{1,q}(I; \mathbb{R}^d)$, its bi-Lipschitz and
topological equivalence with the canonical $L^q(I; \mathbb{R}^d) \times L^q(I; \mathbb{R}^d)$
graph embedding, Theorem 3.4(ii), and Proposition 3.5
of Mauro Bonafini, Giulia Cavagnari, and Antonio Marigonda,
*"Optimal control for multiagent systems with simultaneous aggregation"* (`arXiv:2503.09168`).

## Main declarations

- `Papers.arxiv_2503_09168.SobolevPathSpace`: the Sobolev path space $W^{1,q}(I; \mathbb{R}^d)$.
- `Papers.arxiv_2503_09168.sobolevW1qDist`, `sobolevW1qDist_biLipschitz`,
  `SobolevPathSpace.w1qUniformEquiv`, `SobolevPathSpace.w1qHomeomorph`: explicit bi-Lipschitz
  equivalence and canonical $W^{1,q}(I; \mathbb{R}^d)$ topology on `SobolevPathSpace`.
- `Papers.arxiv_2503_09168.liftedButtazzoFunctional`, `thm_butlsc_ii`: Theorem 3.4(ii).
- `Papers.arxiv_2503_09168.isSeqLowerSemicontinuous_finalCost`,
  `isSeqLowerSemicontinuous_runningCost_sobolev`, `prop_lsc`: Proposition 3.5.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Bornology
open scoped ENNReal NNReal Topology

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PathProba (a b : ℝ) (d : ℕ) := ProbabilityMeasure (PathSpace a b d)
private noncomputable abbrev LpIcc (a b : ℝ) (d : ℕ) (q : ℝ≥0∞) :=
  Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b))

/-! ## Theorem 3.4(ii): Sobolev Path Space -/

/-- The Sobolev path space $W^{1,q}(I; \mathbb{R}^d)$, represented as pairs $(u, v)$ in
$\Gamma_I \times L^q(I; \mathbb{R}^d)$ such that $u$ is absolutely continuous on $I = [a, b]$ and
$v(t) = \dot{u}(t)$ for Lebesgue-a.e. $t \in I$, endowed with the subspace metric topology from
$\Gamma_I \times L^q(I; \mathbb{R}^d)$ and its Borel $\sigma$-algebra. -/
@[expose] def SobolevPathSpace (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) : Type :=
  {p : PathSpace a b d × Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)) //
    AbsolutelyContinuousOnInterval (extendCurve a b hab p.1) a b ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      ∀ ht : t ∈ Set.Icc a b, p.2 t = derivEval a b hab ⟨t, ht⟩ p.1}

noncomputable instance instMetricSpaceSobolevPathSpace (a b : ℝ) (hab : a ≤ b) (d : ℕ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : MetricSpace (SobolevPathSpace a b hab d q) := Subtype.metricSpace

noncomputable instance instMeasurableSpaceSobolevPathSpace (a b : ℝ) (hab : a ≤ b) (d : ℕ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : MeasurableSpace (SobolevPathSpace a b hab d q) :=
  borel (SobolevPathSpace a b hab d q)

instance instBorelSpaceSobolevPathSpace (a b : ℝ) (hab : a ≤ b) (d : ℕ)
    (q : ℝ≥0∞) [Fact (1 ≤ q)] : BorelSpace (SobolevPathSpace a b hab d q) := ⟨rfl⟩

namespace SobolevPathSpace

/-- Projection from $W^{1,q}(I; \mathbb{R}^d)$ to $\Gamma_I = C^0(I; \mathbb{R}^d)$. -/
def toPath (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) : PathSpace a b d := γ.1.1

@[simp] theorem toPath_apply (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) : toPath a b hab d q γ = γ.1.1 := by rfl

/-- Projection from $W^{1,q}(I; \mathbb{R}^d)$ to the weak derivative in $L^q(I; \mathbb{R}^d)$. -/
def derivLp (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) (γ : SobolevPathSpace a b hab d q) :
    Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)) := γ.1.2

@[simp] theorem derivLp_apply (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) : derivLp a b hab d q γ = γ.1.2 := by rfl

theorem ae_deriv_eq (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
      derivLp a b hab d q γ t = derivEval a b hab ⟨t, ht⟩ (toPath a b hab d q γ) := by
  exact γ.2.2

theorem continuous_toPath (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (toPath a b hab d q) := by exact continuous_fst.comp continuous_subtype_val

theorem continuous_derivLp (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (derivLp a b hab d q) := by exact continuous_snd.comp continuous_subtype_val

theorem secondCountableTopology (a b : ℝ) (hab : a ≤ b) (d : ℕ) {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) : SecondCountableTopology (SobolevPathSpace a b hab d q) := by
  let _ : Fact (q ≠ ⊤) := ⟨hq_top⟩; unfold SobolevPathSpace; infer_instance

/-- Push-forward of a probability measure on $W^{1,q}(I; \mathbb{R}^d)$ to
$\mathscr{P}(\Gamma_I)$. -/
noncomputable def toPathMeasure (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (η : ProbabilityMeasure (SobolevPathSpace a b hab d q)) :
    ProbabilityMeasure (PathSpace a b d) := η.map (toPath a b hab d q)

theorem toPathMeasure_def (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (η : ProbabilityMeasure (SobolevPathSpace a b hab d q)) :
    toPathMeasure a b hab d q η = η.map (toPath a b hab d q) := by rfl

@[simp] theorem toPathMeasure_toMeasure (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (η : ProbabilityMeasure (SobolevPathSpace a b hab d q)) :
    ((toPathMeasure a b hab d q η : ProbabilityMeasure (PathSpace a b d)) :
      Measure (PathSpace a b d)) =
    (η : Measure (SobolevPathSpace a b hab d q)).map (toPath a b hab d q) := by
  rw [toPathMeasure_def, ProbabilityMeasure.toMeasure_map]

theorem continuous_toPathMeasure (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Continuous (toPathMeasure a b hab d q) :=
  ProbabilityMeasure.continuous_map (continuous_toPath a b hab d q)

theorem memLp_extendCurve (a b : ℝ) (hab : a ≤ b) {d : ℕ} (q : ℝ≥0∞)
    (u : PathSpace a b d) :
    MemLp (extendCurve a b hab u) q (volume.restrict (Set.Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  refine MemLp.of_bound (continuous_extendCurve a b hab u).aestronglyMeasurable ‖u‖ ?_
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [extendCurve_def]; exact ContinuousMap.norm_coe_le_norm u _

/-- Canonical $L^q(I; \mathbb{R}^d)$ class associated to the continuous path component of
$\gamma \in W^{1,q}(I; \mathbb{R}^d)$. -/
noncomputable def toLp (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) :
    Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)) :=
  (memLp_extendCurve a b hab q (toPath a b hab d q γ)).toLp
    (extendCurve a b hab (toPath a b hab d q γ))

theorem toLp_def (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) :
    toLp a b hab d q γ =
      (memLp_extendCurve a b hab q (toPath a b hab d q γ)).toLp
        (extendCurve a b hab (toPath a b hab d q γ)) := by rfl

theorem toLp_ae_eq (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) :
    (toLp a b hab d q γ : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Set.Icc a b)]
      extendCurve a b hab (toPath a b hab d q γ) :=
  MemLp.coeFn_toLp _

/-- Canonical $L^q(I; \mathbb{R}^d) \times L^q(I; \mathbb{R}^d)$ embedding
$\gamma \mapsto (\gamma, \dot{\gamma})$ of $W^{1,q}(I; \mathbb{R}^d)$. -/
noncomputable def toLpProd (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) :
    Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)) ×
      Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)) :=
  (toLp a b hab d q γ, derivLp a b hab d q γ)

theorem toLpProd_def (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) :
    toLpProd a b hab d q γ = (toLp a b hab d q γ, derivLp a b hab d q γ) := by rfl

@[simp] theorem toLpProd_apply (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ : SobolevPathSpace a b hab d q) :
    toLpProd a b hab d q γ = (toLp a b hab d q γ, derivLp a b hab d q γ) := by rfl

end SobolevPathSpace

/-! ## $W^{1,q}$ Norm Equivalence and Canonical Topology -/

/-- The canonical $W^{1,q}(I; \mathbb{R}^d)$ distance
$\|\gamma_1 - \gamma_2\|_{L^q(I)} + \|\dot{\gamma}_1 - \dot{\gamma}_2\|_{L^q(I)}$ on
`SobolevPathSpace`. -/
noncomputable def sobolevW1qDist (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ₁ γ₂ : SobolevPathSpace a b hab d q) : ℝ :=
  dist (SobolevPathSpace.toLp a b hab d q γ₁) (SobolevPathSpace.toLp a b hab d q γ₂) +
    dist (SobolevPathSpace.derivLp a b hab d q γ₁) (SobolevPathSpace.derivLp a b hab d q γ₂)

theorem sobolevW1qDist_def (a b : ℝ) (hab : a ≤ b) (d : ℕ) (q : ℝ≥0∞)
    (γ₁ γ₂ : SobolevPathSpace a b hab d q) :
    sobolevW1qDist a b hab d q γ₁ γ₂ =
      dist (SobolevPathSpace.toLp a b hab d q γ₁) (SobolevPathSpace.toLp a b hab d q γ₂) +
        dist (SobolevPathSpace.derivLp a b hab d q γ₁)
          (SobolevPathSpace.derivLp a b hab d q γ₂) := by
  rfl

theorem sobolevW1qDist_nonneg {a b : ℝ} {hab : a ≤ b} {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (γ₁ γ₂ : SobolevPathSpace a b hab d q) : 0 ≤ sobolevW1qDist a b hab d q γ₁ γ₂ :=
  add_nonneg dist_nonneg dist_nonneg

/-- Lower bi-Lipschitz constant relating `dist` on `SobolevPathSpace` to `sobolevW1qDist`. -/
noncomputable def sobolevW1qLowerConst (a b : ℝ) (q : ℝ≥0∞) : ℝ :=
  (max 1 (max ((b - a)⁻¹ * (b - a) ^ (1 - 1 / q.toReal)) ((b - a) ^ (1 - 1 / q.toReal))))⁻¹

/-- Upper bi-Lipschitz constant relating `dist` on `SobolevPathSpace` to `sobolevW1qDist`. -/
noncomputable def sobolevW1qUpperConst (a b : ℝ) (q : ℝ≥0∞) : ℝ :=
  (b - a) ^ (1 / q.toReal) + 1

theorem sobolevW1qLowerConst_pos {a b : ℝ} (q : ℝ≥0∞) :
    0 < sobolevW1qLowerConst a b q := by
  dsimp only [sobolevW1qLowerConst]; positivity

theorem sobolevW1qUpperConst_pos {a b : ℝ} (hab : a < b) (q : ℝ≥0∞) :
    0 < sobolevW1qUpperConst a b q := by
  dsimp only [sobolevW1qUpperConst]; have hba : 0 < b - a := sub_pos.mpr hab; positivity

private theorem dist_toLp_le (a b : ℝ) (hab : a < b) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (γ₁ γ₂ : SobolevPathSpace a b hab.le d q) :
    dist (SobolevPathSpace.toLp a b hab.le d q γ₁) (SobolevPathSpace.toLp a b hab.le d q γ₂) ≤
      (b - a) ^ (1 / q.toReal) *
        dist (SobolevPathSpace.toPath a b hab.le d q γ₁)
          (SobolevPathSpace.toPath a b hab.le d q γ₂) := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  let u₁ := SobolevPathSpace.toPath a b hab.le d q γ₁
  let u₂ := SobolevPathSpace.toPath a b hab.le d q γ₂
  let f : ℝ → Euc d := extendCurve a b hab.le u₁ - extendCurve a b hab.le u₂
  have hf_meas : AEStronglyMeasurable f μ_I :=
    ((continuous_extendCurve a b hab.le u₁).sub
      (continuous_extendCurve a b hab.le u₂)).aestronglyMeasurable
  have hf_bd : ∀ᵐ t ∂μ_I, ‖f t‖ ≤ dist u₁ u₂ := Filter.Eventually.of_forall fun t ↦ by
    change ‖extendCurve a b hab.le u₁ t - extendCurve a b hab.le u₂ t‖ ≤ dist u₁ u₂
    rw [extendCurve_def, extendCurve_def, ← ContinuousMap.sub_apply, dist_eq_norm]
    exact ContinuousMap.norm_coe_le_norm (u₁ - u₂) _
  have h_eLp : eLpNorm f q μ_I ≤ μ_I Set.univ ^ q.toReal⁻¹ * ENNReal.ofReal (dist u₁ u₂) :=
    eLpNorm_le_of_ae_bound hf_meas hf_bd
  have h_eq : dist (SobolevPathSpace.toLp a b hab.le d q γ₁)
      (SobolevPathSpace.toLp a b hab.le d q γ₂) = (eLpNorm f q μ_I).toReal := by
    rw [dist_eq_norm, Lp.norm_def]; congr 1; apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_sub (SobolevPathSpace.toLp a b hab.le d q γ₁)
        (SobolevPathSpace.toLp a b hab.le d q γ₂),
      SobolevPathSpace.toLp_ae_eq a b hab.le d q γ₁,
      SobolevPathSpace.toLp_ae_eq a b hab.le d q γ₂] with t hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]; rfl
  have h_univ : μ_I Set.univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
  have h_ne_top : μ_I Set.univ ^ q.toReal⁻¹ * ENNReal.ofReal (dist u₁ u₂) ≠ ⊤ := by
    rw [h_univ]; exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  rw [h_eq]; refine (ENNReal.toReal_mono h_ne_top h_eLp).trans_eq ?_
  rw [h_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), one_div]

private theorem deriv_extendCurve_ae_eq_derivLp (a b : ℝ) (hab : a ≤ b) {d : ℕ} {q : ℝ≥0∞}
    (γ : SobolevPathSpace a b hab d q) :
    (fun t ↦ deriv (extendCurve a b hab (SobolevPathSpace.toPath a b hab d q γ)) t)
      =ᵐ[volume.restrict (Set.Icc a b)]
      (SobolevPathSpace.derivLp a b hab d q γ : ℝ → EuclideanSpace ℝ (Fin d)) := by
  have hae_oo : ∀ᵐ t ∂volume.restrict (Set.Icc a b), t ∈ Set.Ioo a b := by
    filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
      self_mem_ae_restrict measurableSet_Icc] with t ht hmem using ht.mpr hmem
  filter_upwards [hae_oo, SobolevPathSpace.ae_deriv_eq a b hab d q γ] with t ht_oo ht_eq
  have ht_cc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht_oo
  rw [ht_eq ht_cc, derivEval_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]

private theorem dist_toPath_le_sobolevW1qDist (a b : ℝ) (hab : a < b) {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (γ₁ γ₂ : SobolevPathSpace a b hab.le d q) :
    dist (SobolevPathSpace.toPath a b hab.le d q γ₁)
        (SobolevPathSpace.toPath a b hab.le d q γ₂) ≤
      max 1 (max ((b - a)⁻¹ * (b - a) ^ (1 - 1 / q.toReal)) ((b - a) ^ (1 - 1 / q.toReal))) *
        sobolevW1qDist a b hab.le d q γ₁ γ₂ := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  have : IsFiniteMeasure μ_I := isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let u₁ := SobolevPathSpace.toPath a b hab.le d q γ₁
  let u₂ := SobolevPathSpace.toPath a b hab.le d q γ₂
  let v₁ := SobolevPathSpace.derivLp a b hab.le d q γ₁
  let v₂ := SobolevPathSpace.derivLp a b hab.le d q γ₂
  let g : ℝ → Euc d := extendCurve a b hab.le u₁ - extendCurve a b hab.le u₂
  let h₁ := SobolevPathSpace.toLp a b hab.le d q γ₁ - SobolevPathSpace.toLp a b hab.le d q γ₂
  let h₂ := v₁ - v₂
  have hg_ac : AbsolutelyContinuousOnInterval g a b := γ₁.2.1.sub γ₂.2.1
  have hJ_bound : ∀ h : LpIcc a b d q,
      ∫ t in Set.Icc a b, ‖h t‖ ∂volume ≤ (b - a) ^ (1 - 1 / q.toReal) * ‖h‖ := fun h ↦ by
    have hm : AEStronglyMeasurable (fun t ↦ h t) μ_I := Lp.aestronglyMeasurable h
    have h1 : eLpNorm (fun t ↦ h t) 1 μ_I ≤
        eLpNorm (fun t ↦ h t) q μ_I * (μ_I Set.univ) ^ (1 - 1 / q.toReal) := by
      simpa [ENNReal.toReal_one] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := q) (μ := μ_I) Fact.out hm
    have h_univ : μ_I Set.univ = ENNReal.ofReal (b - a) := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
    have h_exp_nn : 0 ≤ 1 - 1 / q.toReal := by
      have h1q : (1 : ℝ) ≤ q.toReal := by
        simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
      exact sub_nonneg.mpr (div_le_one_of_le₀ h1q (by positivity))
    have h_fin : (μ_I Set.univ) ^ (1 - 1 / q.toReal) ≠ ⊤ := by
      rw [h_univ]; exact ENNReal.rpow_ne_top_of_nonneg h_exp_nn ENNReal.ofReal_ne_top
    rw [integral_norm_eq_lintegral_eNorm hm, ← eLpNorm_one_eq_lintegral_eNorm hm, Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top h) h_fin) h1).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, h_univ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), mul_comm]
  have hg_ae : g =ᵐ[μ_I] (h₁ : ℝ → Euc d) := by
    filter_upwards [Lp.coeFn_sub (SobolevPathSpace.toLp a b hab.le d q γ₁)
        (SobolevPathSpace.toLp a b hab.le d q γ₂),
      SobolevPathSpace.toLp_ae_eq a b hab.le d q γ₁,
      SobolevPathSpace.toLp_ae_eq a b hab.le d q γ₂] with t hsub hu1 hu2
    rw [hsub, Pi.sub_apply, hu1, hu2]; rfl
  have hderiv_ae : deriv g =ᵐ[μ_I] (h₂ : ℝ → Euc d) := by
    have hdiff₁ := (γ₁.2.1.boundedVariationOn).ae_differentiableAt_of_mem_uIcc
    have hdiff₂ := (γ₂.2.1.boundedVariationOn).ae_differentiableAt_of_mem_uIcc
    filter_upwards [ae_restrict_of_ae hdiff₁, ae_restrict_of_ae hdiff₂,
      self_mem_ae_restrict measurableSet_Icc,
      deriv_extendCurve_ae_eq_derivLp a b hab.le γ₁,
      deriv_extendCurve_ae_eq_derivLp a b hab.le γ₂,
      Lp.coeFn_sub v₁ v₂] with t hd1 hd2 ht_mem hdv1 hdv2 hsub
    have htu : t ∈ Set.uIcc a b := by rw [Set.uIcc_of_le hab.le]; exact ht_mem
    have h_sub_deriv : deriv g t =
        deriv (extendCurve a b hab.le u₁) t - deriv (extendCurve a b hab.le u₂) t :=
      deriv_sub (hd1 htu) (hd2 htu)
    rw [h_sub_deriv, hdv1, hdv2, hsub, Pi.sub_apply]
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_ptwise : ∀ t : Set.Icc a b, ‖(u₁ - u₂) t‖ ≤
      (b - a)⁻¹ * ((b - a) ^ (1 - 1 / q.toReal) * ‖h₁‖) +
        (b - a) ^ (1 - 1 / q.toReal) * ‖h₂‖ := fun t ↦ by
    have h_inc : ∀ s ∈ Set.Icc a b, ‖g t‖ ≤ ‖g s‖ + ∫ r in Set.Icc a b, ‖h₂ r‖ ∂volume := by
      intro s hs
      have hsub : Set.uIcc s (t : ℝ) ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab.le]; exact Set.uIcc_subset_Icc hs t.2
      have hFTC := (hg_ac.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
      have hint_h2 : Integrable (fun r ↦ ‖h₂ r‖) μ_I := ((Lp.memLp h₂).integrable Fact.out).norm
      have h_le_int : ‖g t - g s‖ ≤ ∫ r in Set.Icc a b, ‖h₂ r‖ ∂volume := by
        rw [← hFTC]
        calc
          ‖∫ r in s..(t : ℝ), deriv g r‖
            ≤ ∫ r in Set.Ioc (min s t) (max s t), ‖deriv g r‖ ∂volume := by
                rcases le_total s (t : ℝ) with hst | hts
                · rw [min_eq_left hst, max_eq_right hst, ← intervalIntegral.integral_of_le hst]
                  exact intervalIntegral.norm_integral_le_integral_norm hst
                · rw [min_eq_right hts, max_eq_left hts, intervalIntegral.integral_symm, norm_neg,
                    ← intervalIntegral.integral_of_le hts]
                  exact intervalIntegral.norm_integral_le_integral_norm hts
          _ ≤ ∫ r in Set.Icc a b, ‖deriv g r‖ ∂volume := by
                have hsub : Set.Ioc (min s ↑t) (max s ↑t) ⊆ Set.Icc a b := fun r hr ↦
                  ⟨(le_min hs.1 t.2.1).trans hr.1.le, hr.2.trans (max_le hs.2 t.2.2)⟩
                exact setIntegral_mono_set
                  (hint_h2.congr (hderiv_ae.symm.mono fun r hr ↦ by dsimp; rw [hr]))
                  (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
          _ = ∫ r in Set.Icc a b, ‖h₂ r‖ ∂volume :=
                integral_congr_ae (hderiv_ae.mono fun r hr ↦ by dsimp; rw [hr])
      calc
        ‖g t‖ = ‖g s + (g t - g s)‖ := by rw [add_sub_cancel]
        _ ≤ ‖g s‖ + ‖g t - g s‖ := norm_add_le _ _
        _ ≤ ‖g s‖ + ∫ r in Set.Icc a b, ‖h₂ r‖ ∂volume := add_le_add le_rfl h_le_int
    have hint_g_Icc : IntegrableOn (fun s ↦ ‖g s‖) (Set.Icc a b) volume :=
      (((continuous_extendCurve a b hab.le u₁).sub
        (continuous_extendCurve a b hab.le u₂)).norm.continuousOn).integrableOn_Icc
    let I₂ : ℝ := ∫ r in Set.Icc a b, ‖h₂ r‖ ∂volume
    have h_avg : (b - a) * ‖g t‖ ≤ (∫ s in Set.Icc a b, ‖g s‖ ∂volume) + (b - a) * I₂ := by
      have h1 : (b - a) * ‖g t‖ = ∫ _s in Set.Icc a b, ‖g t‖ ∂volume := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
      have h2 : ∫ _s in Set.Icc a b, ‖g t‖ ∂volume ≤ ∫ s in Set.Icc a b, (‖g s‖ + I₂) ∂volume :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (hint_g_Icc.add (integrableOn_const (by simp))) measurableSet_Icc h_inc
      have h3 : ∫ s in Set.Icc a b, (‖g s‖ + I₂) ∂volume =
          (∫ s in Set.Icc a b, ‖g s‖ ∂volume) + (b - a) * I₂ := by
        rw [integral_add hint_g_Icc (integrableOn_const (by simp)), setIntegral_const,
          Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
      exact h1.trans_le (h2.trans_eq h3)
    have hg_int_eq : ∫ s in Set.Icc a b, ‖g s‖ ∂volume = ∫ s in Set.Icc a b, ‖h₁ s‖ ∂volume :=
      integral_congr_ae (hg_ae.mono fun s hs ↦ by dsimp; rw [hs])
    have h_gt : ‖(u₁ - u₂) t‖ = ‖g t‖ := by
      change ‖u₁ t - u₂ t‖ = ‖extendCurve a b hab.le u₁ t - extendCurve a b hab.le u₂ t‖
      rw [extendCurve_coe, extendCurve_coe]
    rw [h_gt]
    have h_div : ‖g t‖ ≤ (b - a)⁻¹ * (∫ s in Set.Icc a b, ‖h₁ s‖ ∂volume) + I₂ := by
      rw [← hg_int_eq]
      calc
        ‖g t‖ = (b - a)⁻¹ * ((b - a) * ‖g t‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
        _ ≤ (b - a)⁻¹ * ((∫ s in Set.Icc a b, ‖g s‖ ∂volume) + (b - a) * I₂) :=
            mul_le_mul_of_nonneg_left h_avg (inv_nonneg.mpr hba.le)
        _ = (b - a)⁻¹ * (∫ s in Set.Icc a b, ‖g s‖ ∂volume) + I₂ := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
    exact h_div.trans (add_le_add (mul_le_mul_of_nonneg_left (hJ_bound h₁) (inv_nonneg.mpr hba.le))
      (hJ_bound h₂))
  let K : ℝ :=
    max 1 (max ((b - a)⁻¹ * (b - a) ^ (1 - 1 / q.toReal)) ((b - a) ^ (1 - 1 / q.toReal)))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [dist_eq_norm]
  refine ContinuousMap.norm_le _ (mul_nonneg hK_pos.le (sobolevW1qDist_nonneg γ₁ γ₂)) |>.mpr
    fun t ↦ ?_
  refine (h_ptwise t).trans ?_
  have hK₁ : (b - a)⁻¹ * (b - a) ^ (1 - 1 / q.toReal) ≤ K :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hK₂ : (b - a) ^ (1 - 1 / q.toReal) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  dsimp only [sobolevW1qDist]; rw [dist_eq_norm, dist_eq_norm]
  have heq₁ : ‖h₁‖ = ‖SobolevPathSpace.toLp a b hab.le d q γ₁ -
      SobolevPathSpace.toLp a b hab.le d q γ₂‖ := rfl
  have heq₂ : ‖h₂‖ = ‖v₁ - v₂‖ := rfl
  nlinarith [norm_nonneg h₁, norm_nonneg h₂]

/-- Explicit bi-Lipschitz equivalence between the ambient product metric on `SobolevPathSpace`
and the canonical $W^{1,q}(I; \mathbb{R}^d)$ distance `sobolevW1qDist` for $a < b$ and
$1 \le q < \infty$. -/
theorem sobolevW1qDist_biLipschitz {a b : ℝ} (hab : a < b) {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (γ₁ γ₂ : SobolevPathSpace a b hab.le d q) :
    sobolevW1qLowerConst a b q * dist γ₁ γ₂ ≤ sobolevW1qDist a b hab.le d q γ₁ γ₂ ∧
      sobolevW1qDist a b hab.le d q γ₁ γ₂ ≤ sobolevW1qUpperConst a b q * dist γ₁ γ₂ := by
  let K : ℝ :=
    max 1 (max ((b - a)⁻¹ * (b - a) ^ (1 - 1 / q.toReal)) ((b - a) ^ (1 - 1 / q.toReal)))
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h_dist_max : dist γ₁ γ₂ =
      max (dist (SobolevPathSpace.toPath a b hab.le d q γ₁)
          (SobolevPathSpace.toPath a b hab.le d q γ₂))
        (dist (SobolevPathSpace.derivLp a b hab.le d q γ₁)
          (SobolevPathSpace.derivLp a b hab.le d q γ₂)) := rfl
  constructor
  · have h1 : dist (SobolevPathSpace.toPath a b hab.le d q γ₁)
        (SobolevPathSpace.toPath a b hab.le d q γ₂) ≤
        K * sobolevW1qDist a b hab.le d q γ₁ γ₂ :=
      dist_toPath_le_sobolevW1qDist a b hab hq_top γ₁ γ₂
    have h2 : dist (SobolevPathSpace.derivLp a b hab.le d q γ₁)
        (SobolevPathSpace.derivLp a b hab.le d q γ₂) ≤
        K * sobolevW1qDist a b hab.le d q γ₁ γ₂ := by
      have h_le : dist (SobolevPathSpace.derivLp a b hab.le d q γ₁)
          (SobolevPathSpace.derivLp a b hab.le d q γ₂) ≤
          sobolevW1qDist a b hab.le d q γ₁ γ₂ := by
        rw [sobolevW1qDist_def]; exact le_add_of_nonneg_left dist_nonneg
      exact h_le.trans
        (le_mul_of_one_le_left (sobolevW1qDist_nonneg γ₁ γ₂) (le_max_left _ _))
    have h_max : dist γ₁ γ₂ ≤ K * sobolevW1qDist a b hab.le d q γ₁ γ₂ := by
      rw [h_dist_max]; exact max_le h1 h2
    dsimp only [sobolevW1qLowerConst]; change K⁻¹ * dist γ₁ γ₂ ≤ sobolevW1qDist a b hab.le d q γ₁ γ₂
    rw [inv_mul_le_iff₀ hK_pos]; exact h_max
  · have h1 : dist (SobolevPathSpace.toLp a b hab.le d q γ₁)
        (SobolevPathSpace.toLp a b hab.le d q γ₂) ≤
        (b - a) ^ (1 / q.toReal) * dist γ₁ γ₂ := by
      refine (dist_toLp_le a b hab γ₁ γ₂).trans ?_
      exact mul_le_mul_of_nonneg_left (by rw [h_dist_max]; exact le_max_left _ _) (by positivity)
    have h2 : dist (SobolevPathSpace.derivLp a b hab.le d q γ₁)
        (SobolevPathSpace.derivLp a b hab.le d q γ₂) ≤ 1 * dist γ₁ γ₂ := by
      rw [one_mul, h_dist_max]; exact le_max_right _ _
    rw [sobolevW1qDist_def]; dsimp only [sobolevW1qUpperConst]; linarith

/-- Recovery of absolute continuity and the a.e. weak-derivative identity from the integral
equation on rational subintervals of $[a, b]$ ($a < b$). -/
theorem sobolevPathSpace_of_forall_rat_integral_eq {a b : ℝ} (hab : a < b) {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (u : PathSpace a b d)
    (v : Lp (EuclideanSpace ℝ (Fin d)) q (volume.restrict (Set.Icc a b)))
    (hint : ∀ r₁ r₂ : ℚ, ∀ hr₁ : (r₁ : ℝ) ∈ Set.Icc a b, ∀ hr₂ : (r₂ : ℝ) ∈ Set.Icc a b,
      r₁ ≤ r₂ → u ⟨r₂, hr₂⟩ - u ⟨r₁, hr₁⟩ =
        ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), v t ∂volume.restrict (Set.Icc a b)) :
    AbsolutelyContinuousOnInterval (extendCurve a b hab.le u) a b ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
        v t = derivEval a b hab.le ⟨t, ht⟩ u := by
  let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
  have hv_int : Integrable v μ_I := (Lp.memLp v).integrable Fact.out
  have hv_interval : IntervalIntegrable v volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact IntegrableOn.mono_set hv_int Set.Ioc_subset_Icc_self
  let F : ℝ → Euc d := fun t ↦ u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ + ∫ r in a..t, v r
  have hF_cont : ContinuousOn F (Set.Icc a b) := by
    have h_prim : ContinuousOn (fun t ↦ ∫ r in a..t, v r) (Set.Icc a b) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
        (by rwa [Set.uIcc_of_le hab.le] : IntegrableOn v (Set.uIcc a b))
      rwa [Set.uIcc_of_le hab.le] at this
    exact continuousOn_const.add h_prim
  have h_dense : Set.Icc a b ⊆ closure (Set.Ioo a b ∩ Set.range ((↑) : ℚ → ℝ)) := by
    intro t ht; rw [Metric.mem_closure_iff]; intro ε hε
    let lo := max a (t - ε / 2); let hi := min b (t + ε / 2)
    have hlohi : lo < hi := by
      dsimp only [lo, hi]; rcases ht with ⟨hta, htb⟩
      exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hlohi
    refine ⟨(r : ℝ), ⟨⟨(le_max_left _ _).trans_lt hr_lo, hr_hi.trans_le (min_le_left _ _)⟩,
      ⟨r, rfl⟩⟩, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]
    have h1 := (le_max_right a (t - ε / 2)).trans_lt hr_lo
    have h2 := hr_hi.trans_le (min_le_right b (t + ε / 2))
    constructor <;> linarith
  obtain ⟨r₀, hr₀_a, hr₀_b⟩ := exists_rat_btwn hab
  have hr₀_mem : (r₀ : ℝ) ∈ Set.Icc a b := ⟨hr₀_a.le, hr₀_b.le⟩
  have h_eq_rat : ∀ r₁ r₂ : ℚ, ∀ hr₁ : (r₁ : ℝ) ∈ Set.Icc a b, ∀ hr₂ : (r₂ : ℝ) ∈ Set.Icc a b,
      r₁ ≤ r₂ → F (r₂ : ℝ) - F (r₁ : ℝ) = u ⟨r₂, hr₂⟩ - u ⟨r₁, hr₁⟩ := by
    intro r₁ r₂ hr₁ hr₂ hr₁₂
    have hi₁ : IntervalIntegrable v volume a (r₁ : ℝ) :=
      hv_interval.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le hab.le]; exact hr₁))
    have hi₂ : IntervalIntegrable v volume (r₁ : ℝ) (r₂ : ℝ) :=
      hv_interval.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab.le]; exact hr₁)
        (by rw [Set.uIcc_of_le hab.le]; exact hr₂))
    have h_add := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
    have h_sub_Icc : Set.Ioc (r₁ : ℝ) (r₂ : ℝ) ⊆ Set.Icc a b := fun t ht ↦
      ⟨hr₁.1.trans ht.1.le, ht.2.trans hr₂.2⟩
    have h_int_eq : ∫ t in (r₁ : ℝ)..(r₂ : ℝ), v t =
        ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), v t ∂μ_I := by
      rw [intervalIntegral.integral_of_le (Rat.cast_le.mpr hr₁₂)]; dsimp only [μ_I]
      rw [Measure.restrict_restrict_of_subset h_sub_Icc]
    dsimp only [F]; rw [← h_add, add_sub_add_left_eq_sub, add_sub_cancel_left, h_int_eq,
      hint r₁ r₂ hr₁ hr₂ hr₁₂]
  let c₀ : Euc d := u ⟨r₀, hr₀_mem⟩ - F (r₀ : ℝ)
  have h_eqOn_rat : ∀ r : ℚ, ∀ hr : (r : ℝ) ∈ Set.Ioo a b,
      F (r : ℝ) + c₀ = u ⟨r, Set.Ioo_subset_Icc_self hr⟩ := by
    intro r hr; have hr_mem : (r : ℝ) ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hr
    rcases le_total r₀ r with hle | hle
    · have h := h_eq_rat r₀ r hr₀_mem hr_mem hle; dsimp only [c₀]
      calc F (r : ℝ) + (u ⟨r₀, hr₀_mem⟩ - F (r₀ : ℝ))
          = (F (r : ℝ) - F (r₀ : ℝ)) + u ⟨r₀, hr₀_mem⟩ := by abel
        _ = (u ⟨r, hr_mem⟩ - u ⟨r₀, hr₀_mem⟩) + u ⟨r₀, hr₀_mem⟩ := by rw [h]
        _ = u ⟨r, hr_mem⟩ := sub_add_cancel _ _
    · have h := h_eq_rat r r₀ hr_mem hr₀_mem hle; dsimp only [c₀]
      calc F (r : ℝ) + (u ⟨r₀, hr₀_mem⟩ - F (r₀ : ℝ))
          = u ⟨r₀, hr₀_mem⟩ - (F (r₀ : ℝ) - F (r : ℝ)) := by abel
        _ = u ⟨r₀, hr₀_mem⟩ - (u ⟨r₀, hr₀_mem⟩ - u ⟨r, hr_mem⟩) := by rw [h]
        _ = u ⟨r, hr_mem⟩ := sub_sub_cancel _ _
  have h_eqOn : Set.EqOn (fun t ↦ F t + c₀) (extendCurve a b hab.le u) (Set.Icc a b) := by
    intro t ht
    have h_diff_cont : ContinuousOn (fun s ↦ F s + c₀ - extendCurve a b hab.le u s)
        (Set.Icc a b) :=
      (hF_cont.add continuousOn_const).sub (continuous_extendCurve a b hab.le u).continuousOn
    have h_cl := h_dense ht; rw [mem_closure_iff_seq_limit] at h_cl
    rcases h_cl with ⟨s_seq, hs_mem, hs_lim⟩
    have hs_tend : Tendsto (fun n ↦ F (s_seq n) + c₀ - extendCurve a b hab.le u (s_seq n)) atTop
        (𝓝 (F t + c₀ - extendCurve a b hab.le u t)) :=
      (h_diff_cont.continuousWithinAt ht).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
          (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hs_mem n).1))
    have h_zero_seq : (fun n ↦ F (s_seq n) + c₀ - extendCurve a b hab.le u (s_seq n)) =
        fun _ ↦ 0 := funext fun n ↦ by
      rcases hs_mem n with ⟨hs_oo, ⟨r, hr_eq⟩⟩
      rw [← hr_eq] at hs_oo ⊢
      rw [extendCurve_of_mem a b hab.le u (Set.Ioo_subset_Icc_self hs_oo),
        h_eqOn_rat r hs_oo, sub_self]
    rw [h_zero_seq] at hs_tend
    exact sub_eq_zero.mp (tendsto_nhds_unique hs_tend tendsto_const_nhds)
  have hFa : F a + c₀ = u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ := by
    simpa only [extendCurve_of_mem _ _ _ _ (Set.left_mem_Icc.mpr hab.le)] using
      h_eqOn (Set.left_mem_Icc.mpr hab.le)
  have hc₀_zero : c₀ = 0 := by
    have hFa' : F a = u ⟨a, Set.left_mem_Icc.mpr hab.le⟩ := by
      dsimp only [F]; rw [intervalIntegral.integral_same, add_zero]
    rw [hFa'] at hFa; exact add_left_cancel (hFa.trans (add_zero _).symm)
  have h_eqOn_F : Set.EqOn F (extendCurve a b hab.le u) (Set.Icc a b) := by
    intro t ht; simpa only [hc₀_zero, add_zero] using h_eqOn ht
  have hF_ac : AbsolutelyContinuousOnInterval F a b :=
    ((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hv_interval.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc)
  refine ⟨hF_ac.congr (fun t ht ↦ by rw [Set.uIcc_of_le hab.le] at ht; exact h_eqOn_F ht), ?_⟩
  have hae_oo : ∀ᵐ t ∂μ_I, t ∈ Set.Ioo a b := by
    filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
      self_mem_ae_restrict measurableSet_Icc] with t ht hmem using ht.mpr hmem
  filter_upwards [ae_restrict_of_ae hv_interval.ae_hasDerivAt_integral, hae_oo] with
      t ht_deriv ht_oo
  have ht_uIcc : t ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab.le]; exact Set.Ioo_subset_Icc_self ht_oo
  have h_hasDeriv_F : HasDerivAt F (v t) t := by
    simpa only [F, Pi.add_def, zero_add] using
      (hasDerivAt_const t (u ⟨a, Set.left_mem_Icc.mpr hab.le⟩)).add
        (ht_deriv ht_uIcc a Set.left_mem_uIcc)
  have h_hasWithin_u : HasDerivWithinAt (extendCurve a b hab.le u) (v t) (Set.Icc a b) t :=
    h_hasDeriv_F.hasDerivWithinAt.congr (fun s hs ↦ (h_eqOn_F hs).symm)
      (h_eqOn_F (Set.Ioo_subset_Icc_self ht_oo)).symm
  intro ht_cc
  exact (derivEval_eq_of_hasDerivWithinAt hab ⟨t, ht_cc⟩ u h_hasWithin_u).symm

private theorem dist_le_const_mul_toLpProd {a b : ℝ} (hab : a < b) {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) (γ₁ γ₂ : SobolevPathSpace a b hab.le d q) :
    dist γ₁ γ₂ ≤ (sobolevW1qLowerConst a b q)⁻¹ *
      (2 * dist (SobolevPathSpace.toLpProd a b hab.le d q γ₁)
        (SobolevPathSpace.toLpProd a b hab.le d q γ₂)) := by
  have hbi := (sobolevW1qDist_biLipschitz hab hq_top γ₁ γ₂).1
  have hlow_pos := sobolevW1qLowerConst_pos (a := a) (b := b) q
  have h_sum : sobolevW1qDist a b hab.le d q γ₁ γ₂ ≤
      2 * dist (SobolevPathSpace.toLpProd a b hab.le d q γ₁)
        (SobolevPathSpace.toLpProd a b hab.le d q γ₂) := by
    rw [sobolevW1qDist_def, SobolevPathSpace.toLpProd_apply, SobolevPathSpace.toLpProd_apply]
    have h_fst : dist (SobolevPathSpace.toLp a b hab.le d q γ₁)
        (SobolevPathSpace.toLp a b hab.le d q γ₂) ≤
        dist (SobolevPathSpace.toLp a b hab.le d q γ₁, SobolevPathSpace.derivLp a b hab.le d q γ₁)
          (SobolevPathSpace.toLp a b hab.le d q γ₂,
            SobolevPathSpace.derivLp a b hab.le d q γ₂) := le_max_left _ _
    have h_snd : dist (SobolevPathSpace.derivLp a b hab.le d q γ₁)
        (SobolevPathSpace.derivLp a b hab.le d q γ₂) ≤
        dist (SobolevPathSpace.toLp a b hab.le d q γ₁, SobolevPathSpace.derivLp a b hab.le d q γ₁)
          (SobolevPathSpace.toLp a b hab.le d q γ₂,
            SobolevPathSpace.derivLp a b hab.le d q γ₂) := le_max_right _ _
    linarith
  calc
    dist γ₁ γ₂ = (sobolevW1qLowerConst a b q)⁻¹ * (sobolevW1qLowerConst a b q * dist γ₁ γ₂) := by
        rw [← mul_assoc, inv_mul_cancel₀ hlow_pos.ne', one_mul]
    _ ≤ (sobolevW1qLowerConst a b q)⁻¹ * sobolevW1qDist a b hab.le d q γ₁ γ₂ :=
        mul_le_mul_of_nonneg_left hbi (inv_pos.mpr hlow_pos).le
    _ ≤ (sobolevW1qLowerConst a b q)⁻¹ *
          (2 * dist (SobolevPathSpace.toLpProd a b hab.le d q γ₁)
            (SobolevPathSpace.toLpProd a b hab.le d q γ₂)) :=
        mul_le_mul_of_nonneg_left h_sum (inv_pos.mpr hlow_pos).le

/-- Completeness of `SobolevPathSpace` when $a < b$ and $1 \le q < \infty$. -/
theorem isClosed_range_toLpProd {a b : ℝ} (hab : a < b) {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    IsClosed (Set.range (SobolevPathSpace.toLpProd a b hab.le d q)) := by
  refine IsSeqClosed.isClosed fun p_seq p_lim hp_mem hp_tendsto ↦ ?_
  choose γ_seq hγ_seq using hp_mem
  have hp_cauchy : CauchySeq (fun n ↦ SobolevPathSpace.toLpProd a b hab.le d q (γ_seq n)) := by
    simp_rw [hγ_seq]; exact hp_tendsto.cauchySeq
  have hγ_cauchy : CauchySeq γ_seq := by
    rw [Metric.cauchySeq_iff] at hp_cauchy ⊢; intro ε hε
    let K := (sobolevW1qLowerConst a b q)⁻¹ * 2
    have hK : 0 < K := mul_pos (inv_pos.mpr (sobolevW1qLowerConst_pos q)) two_pos
    obtain ⟨N, hN⟩ := hp_cauchy (ε / K) (div_pos hε hK)
    refine ⟨N, fun m hm n hn ↦
      (dist_le_const_mul_toLpProd hab hq_top (γ_seq m) (γ_seq n)).trans_lt ?_⟩
    have := hN m hm n hn
    calc
      (sobolevW1qLowerConst a b q)⁻¹ *
          (2 * dist (SobolevPathSpace.toLpProd a b hab.le d q (γ_seq m))
            (SobolevPathSpace.toLpProd a b hab.le d q (γ_seq n)))
        = K * dist (SobolevPathSpace.toLpProd a b hab.le d q (γ_seq m))
            (SobolevPathSpace.toLpProd a b hab.le d q (γ_seq n)) := by ring
      _ < K * (ε / K) := mul_lt_mul_of_pos_left this hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hu_lip : LipschitzWith 1 (SobolevPathSpace.toPath a b hab.le d q) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [NNReal.coe_one, one_mul]; exact le_max_left _ _
  have hv_lip : LipschitzWith 1 (SobolevPathSpace.derivLp a b hab.le d q) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by rw [NNReal.coe_one, one_mul]; exact le_max_right _ _
  have hu_cauchy : CauchySeq (fun n ↦ SobolevPathSpace.toPath a b hab.le d q (γ_seq n)) :=
    hu_lip.uniformContinuous.comp_cauchySeq hγ_cauchy
  have hv_cauchy : CauchySeq (fun n ↦ SobolevPathSpace.derivLp a b hab.le d q (γ_seq n)) :=
    hv_lip.uniformContinuous.comp_cauchySeq hγ_cauchy
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hv_tend : Tendsto (fun n ↦ SobolevPathSpace.derivLp a b hab.le d q (γ_seq n))
      atTop (𝓝 p_lim.2) := by
    simpa only [Function.comp_def, ← hγ_seq, SobolevPathSpace.toLpProd_apply] using
      (continuous_snd.tendsto p_lim).comp hp_tendsto
  have hint_u : ∀ r₁ r₂ : ℚ, ∀ hr₁ : (r₁ : ℝ) ∈ Set.Icc a b, ∀ hr₂ : (r₂ : ℝ) ∈ Set.Icc a b,
      r₁ ≤ r₂ → u ⟨r₂, hr₂⟩ - u ⟨r₁, hr₁⟩ =
        ∫ t in Set.Ioc (r₁ : ℝ) (r₂ : ℝ), p_lim.2 t ∂volume.restrict (Set.Icc a b) := by
    intro r₁ r₂ hr₁ hr₂ hr₁₂
    let μ_I : Measure ℝ := volume.restrict (Set.Icc a b)
    let S : Set ℝ := Set.Ioc (r₁ : ℝ) (r₂ : ℝ)
    have h_lhs : Tendsto (fun n ↦ (SobolevPathSpace.toPath a b hab.le d q (γ_seq n)) ⟨r₂, hr₂⟩ -
        (SobolevPathSpace.toPath a b hab.le d q (γ_seq n)) ⟨r₁, hr₁⟩)
        atTop (𝓝 (u ⟨r₂, hr₂⟩ - u ⟨r₁, hr₁⟩)) := by
      simpa only [Function.comp_def, evalMap_apply] using
        ((continuous_evalMap a b d ⟨r₂, hr₂⟩).tendsto u |>.comp hu_tend).sub
          ((continuous_evalMap a b d ⟨r₁, hr₁⟩).tendsto u |>.comp hu_tend)
    have h_rhs : Tendsto (fun n ↦ ∫ t in S,
        (SobolevPathSpace.derivLp a b hab.le d q (γ_seq n)) t ∂μ_I)
        atTop (𝓝 (∫ t in S, p_lim.2 t ∂μ_I)) := by
      let Φ := Set.setIntegralLp (𝕜 := ℝ) (F := Euc d) (μ := μ_I) (p := q) S
        (measure_lt_top μ_I S)
      simpa only [Function.comp_def, Φ, Set.setIntegralLp_apply] using
        (Φ.continuous.tendsto p_lim.2).comp hv_tend
    have h_eq_n : ∀ n, (SobolevPathSpace.toPath a b hab.le d q (γ_seq n)) ⟨r₂, hr₂⟩ -
        (SobolevPathSpace.toPath a b hab.le d q (γ_seq n)) ⟨r₁, hr₁⟩ =
        ∫ t in S, (SobolevPathSpace.derivLp a b hab.le d q (γ_seq n)) t ∂μ_I := fun n ↦ by
      have hsub : Set.uIcc (r₁ : ℝ) (r₂ : ℝ) ⊆ Set.uIcc a b := by
        rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le (Rat.cast_le.mpr hr₁₂)]
        exact Set.Icc_subset_Icc hr₁.1 hr₂.2
      have hFTC := ((γ_seq n).2.1.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
      change ∫ t in (r₁ : ℝ)..(r₂ : ℝ),
          deriv (extendCurve a b hab.le (SobolevPathSpace.toPath a b hab.le d q (γ_seq n))) t =
          extendCurve a b hab.le (SobolevPathSpace.toPath a b hab.le d q (γ_seq n)) (r₂ : ℝ) -
          extendCurve a b hab.le (SobolevPathSpace.toPath a b hab.le d q (γ_seq n)) (r₁ : ℝ)
        at hFTC
      rw [extendCurve_of_mem a b hab.le _ hr₂, extendCurve_of_mem a b hab.le _ hr₁] at hFTC
      rw [← hFTC, intervalIntegral.integral_of_le (Rat.cast_le.mpr hr₁₂)]
      have h_sub_Icc : S ⊆ Set.Icc a b := fun t ht ↦ ⟨hr₁.1.trans ht.1.le, ht.2.trans hr₂.2⟩
      dsimp only [μ_I]; rw [Measure.restrict_restrict_of_subset h_sub_Icc]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset h_sub_Icc
        (deriv_extendCurve_ae_eq_derivLp a b hab.le (γ_seq n)))
    simp_rw [h_eq_n] at h_lhs
    exact tendsto_nhds_unique h_lhs h_rhs
  obtain ⟨hu_ac, hv_ae⟩ := sobolevPathSpace_of_forall_rat_integral_eq hab u p_lim.2 hint_u
  let γ : SobolevPathSpace a b hab.le d q := ⟨(u, p_lim.2), hu_ac, hv_ae⟩
  refine ⟨γ, ?_⟩
  have hγ_tend : Tendsto γ_seq atTop (𝓝 γ) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_tend ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hv_tend ε hε
    exact ⟨max N₁ N₂, fun n hn ↦
      max_lt (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ n ((le_max_right _ _).trans hn))⟩
  have h_cont_toLp : Continuous (SobolevPathSpace.toLp a b hab.le d q) := by
    rw [Metric.continuous_iff]; intro x ε hε
    have hC_pos : (0 : ℝ) < (b - a) ^ (1 / q.toReal) + 1 := by
      have hba : 0 < b - a := sub_pos.mpr hab; positivity
    refine ⟨ε / ((b - a) ^ (1 / q.toReal) + 1), div_pos hε hC_pos, fun y hy ↦ ?_⟩
    have h1 := dist_toLp_le a b hab y x
    have h2 : dist (SobolevPathSpace.toPath a b hab.le d q y)
        (SobolevPathSpace.toPath a b hab.le d q x) ≤ dist y x := le_max_left _ _
    have h3 : (b - a) ^ (1 / q.toReal) * dist y x < ε :=
      calc
        (b - a) ^ (1 / q.toReal) * dist y x ≤ ((b - a) ^ (1 / q.toReal) + 1) * dist y x :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
        _ < ((b - a) ^ (1 / q.toReal) + 1) * (ε / ((b - a) ^ (1 / q.toReal) + 1)) :=
            mul_lt_mul_of_pos_left hy hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    exact h1.trans_lt ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_lt h3)
  have h_prod_cont : Continuous (SobolevPathSpace.toLpProd a b hab.le d q) :=
    h_cont_toLp.prodMk (SobolevPathSpace.continuous_derivLp a b hab.le d q)
  exact tendsto_nhds_unique (by
    simpa only [Function.comp_def, hγ_seq] using (h_prod_cont.tendsto γ).comp hγ_tend) hp_tendsto

namespace SobolevPathSpace

/-- Explicit uniform equivalence between `SobolevPathSpace` and the closed graph subspace of
$L^q(I; \mathbb{R}^d) \times L^q(I; \mathbb{R}^d)$ via $\gamma \mapsto (\gamma, \dot{\gamma})$
for $a < b$ and $1 \le q < \infty$. -/
noncomputable def w1qUniformEquiv (a b : ℝ) (hab : a < b) (d : ℕ) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    SobolevPathSpace a b hab.le d q ≃ᵤ Set.range (toLpProd a b hab.le d q) := by
  have h_inj : Function.Injective (toLpProd a b hab.le d q) := fun γ₁ γ₂ h ↦ by
    have h_dist_zero : dist (toLpProd a b hab.le d q γ₁) (toLpProd a b hab.le d q γ₂) = 0 := by
      rw [h, dist_self]
    have h_zero : dist γ₁ γ₂ ≤ 0 := by
      refine (dist_le_const_mul_toLpProd hab hq_top γ₁ γ₂).trans ?_
      rw [h_dist_zero]; norm_num
    exact dist_eq_zero.mp (le_antisymm h_zero dist_nonneg)
  let e : SobolevPathSpace a b hab.le d q ≃ Set.range (toLpProd a b hab.le d q) :=
    Equiv.ofInjective (toLpProd a b hab.le d q) h_inj
  have h_lip_to : LipschitzWith (sobolevW1qUpperConst a b q).toNNReal e := by
    refine LipschitzWith.of_dist_le_mul fun γ₁ γ₂ ↦ ?_
    rw [Real.coe_toNNReal _ (sobolevW1qUpperConst_pos hab q).le]
    change dist (toLpProd a b hab.le d q γ₁) (toLpProd a b hab.le d q γ₂) ≤
      sobolevW1qUpperConst a b q * dist γ₁ γ₂
    have h_max : dist (toLpProd a b hab.le d q γ₁) (toLpProd a b hab.le d q γ₂) ≤
        sobolevW1qDist a b hab.le d q γ₁ γ₂ := by
      rw [sobolevW1qDist_def, toLpProd_apply, toLpProd_apply]
      exact max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
    exact h_max.trans (sobolevW1qDist_biLipschitz hab hq_top γ₁ γ₂).2
  have h_lip_inv : LipschitzWith (2 * (sobolevW1qLowerConst a b q)⁻¹).toNNReal e.symm := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.coe_toNNReal _ (by have := sobolevW1qLowerConst_pos (a := a) (b := b) q; positivity)]
    obtain ⟨γ₁, rfl⟩ := e.surjective y₁; obtain ⟨γ₂, rfl⟩ := e.surjective y₂
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    change dist γ₁ γ₂ ≤ 2 * (sobolevW1qLowerConst a b q)⁻¹ *
      dist (toLpProd a b hab.le d q γ₁) (toLpProd a b hab.le d q γ₂)
    exact (dist_le_const_mul_toLpProd hab hq_top γ₁ γ₂).trans_eq (by ring)
  exact ⟨e, h_lip_to.uniformContinuous, h_lip_inv.uniformContinuous⟩

/-- Canonical homeomorphism showing `SobolevPathSpace` carries the $W^{1,q}(I; \mathbb{R}^d)$
subspace topology inside $L^q(I; \mathbb{R}^d) \times L^q(I; \mathbb{R}^d)$ for $a < b$ and
$1 \le q < \infty$. -/
noncomputable def w1qHomeomorph (a b : ℝ) (hab : a < b) (d : ℕ) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] (hq_top : q ≠ ⊤) :
    SobolevPathSpace a b hab.le d q ≃ₜ Set.range (toLpProd a b hab.le d q) :=
  (w1qUniformEquiv a b hab d q hq_top).toHomeomorph

end SobolevPathSpace

/-! ## Theorem 3.4(ii) and Proposition 3.5 -/

/-- The lifted integral functional on $\mathscr{P}(W^{1,q}(I; \mathbb{R}^d))$ of Theorem 3.4(ii). -/
noncomputable def liftedButtazzoFunctional (a b : ℝ) (hab : a ≤ b) {d : ℕ} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (η : ProbabilityMeasure (SobolevPathSpace a b hab d q)) : ℝ≥0∞ :=
  let η_path := SobolevPathSpace.toPathMeasure a b hab d q η
  ∫⁻ γ : SobolevPathSpace a b hab d q, (∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
    f ⟨t, ht⟩ η_path (SobolevPathSpace.toPath a b hab d q γ ⟨t, ht⟩)
      (derivEval a b hab ⟨t, ht⟩ (SobolevPathSpace.toPath a b hab d q γ))
      (multiplicity a b ⟨t, ht⟩ (SobolevPathSpace.toPath a b hab d q γ ⟨t, ht⟩) η_path) else 0)
    ∂(η : Measure (SobolevPathSpace a b hab d q))

theorem liftedButtazzoFunctional_def (a b : ℝ) (hab : a ≤ b) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (η : ProbabilityMeasure (SobolevPathSpace a b hab d q)) :
    liftedButtazzoFunctional a b hab f η =
      let η_path := SobolevPathSpace.toPathMeasure a b hab d q η
      ∫⁻ γ : SobolevPathSpace a b hab d q, (∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
        f ⟨t, ht⟩ η_path (SobolevPathSpace.toPath a b hab d q γ ⟨t, ht⟩)
          (derivEval a b hab ⟨t, ht⟩ (SobolevPathSpace.toPath a b hab d q γ))
          (multiplicity a b ⟨t, ht⟩ (SobolevPathSpace.toPath a b hab d q γ ⟨t, ht⟩) η_path) else 0)
        ∂(η : Measure (SobolevPathSpace a b hab d q)) := by rfl

/-- Representation of the lifted functional of Theorem 3.4(ii) (`\label{thm:butlsc}`, line 299)
in terms of $K(\gamma, \dot{\gamma}, \boldsymbol{\eta})$. -/
theorem liftedButtazzoFunctional_eq_lintegral_buttazzoFunctional
    (a b : ℝ) (hab : a ≤ b) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (η : ProbabilityMeasure (SobolevPathSpace a b hab d q)) :
    liftedButtazzoFunctional a b hab f η = ∫⁻ γ : SobolevPathSpace a b hab d q,
      buttazzoFunctional a b f (SobolevPathSpace.toPath a b hab d q γ)
        (SobolevPathSpace.derivLp a b hab d q γ) (SobolevPathSpace.toPathMeasure a b hab d q η)
      ∂(η : Measure (SobolevPathSpace a b hab d q)) := by
  rw [liftedButtazzoFunctional_def]; refine lintegral_congr fun γ ↦ ?_
  rw [buttazzoFunctional_def]; refine lintegral_congr_ae ?_
  filter_upwards [SobolevPathSpace.ae_deriv_eq a b hab d q γ] with t ht
  by_cases hmem : t ∈ Set.Icc a b
  · have h := ht hmem
    simp only [SobolevPathSpace.derivLp_apply, SobolevPathSpace.toPath_apply] at h; simp [hmem, h]
  · simp [hmem]

/-- **Theorem 3.4(ii)**:
Sequential lower semicontinuity of the lifted integral functional on
$\mathscr{P}(W^{1,q}(I; \mathbb{R}^d))$. -/
theorem thm_butlsc_ii (a b : ℝ) (hab : a ≤ b) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f : Set.Icc a b → ProbabilityMeasure (PathSpace a b d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ≥0∞)
    (hf_meas : ∀ η : ProbabilityMeasure (PathSpace a b d),
      Measurable (fun p : Set.Icc a b × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 η p.2.1 p.2.2.1 p.2.2.2))
    (hf_lsc : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
      ∀ ⦃yz : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
        ⦃η : ProbabilityMeasure (PathSpace a b d)⦄ ⦃s : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ ⦃yz_seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)⦄
          ⦃η_seq : ℕ → ProbabilityMeasure (PathSpace a b d)⦄ ⦃s_seq : ℕ → ℝ⦄,
          (∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1) →
          Tendsto yz_seq atTop (𝓝 yz) → Tendsto η_seq atTop (𝓝 η) → Tendsto s_seq atTop (𝓝 s) →
          f ⟨t, ht⟩ η yz.1 yz.2 s ≤
            liminf (fun n ↦ f ⟨t, ht⟩ (η_seq n) (yz_seq n).1 (yz_seq n).2 (s_seq n)) atTop)
    (hf_conv : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
      ∀ (η : ProbabilityMeasure (PathSpace a b d)) (y : EuclideanSpace ℝ (Fin d)),
        ∀ s ∈ Set.Icc (0 : ℝ) 1, IsConvexENNReal (fun z ↦ f ⟨t, ht⟩ η y z s))
    (hf_anti : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ht : t ∈ Set.Icc a b,
      ∀ (y z : EuclideanSpace ℝ (Fin d)) (η : ProbabilityMeasure (PathSpace a b d)),
        AntitoneOn (fun s ↦ f ⟨t, ht⟩ η y z s) (Set.Icc (0 : ℝ) 1)) :
    IsSeqLowerSemicontinuous (liftedButtazzoFunctional a b hab (d := d) (q := q) f) := by
  rw [isSeqLowerSemicontinuous_iff]; intro η η_seq hη
  let H : SobolevPathSpace a b hab d q × PathProba a b d → ℝ≥0∞ := fun p ↦
    buttazzoFunctional a b f (SobolevPathSpace.toPath a b hab d q p.1)
      (SobolevPathSpace.derivLp a b hab d q p.1) p.2
  have hH_lsc : IsSeqLowerSemicontinuous H := by
    rw [isSeqLowerSemicontinuous_iff]; rintro ⟨γ, ν⟩ p_seq hp
    rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at hp
    have hu := (SobolevPathSpace.continuous_toPath a b hab d q).tendsto γ |>.comp hp.1
    have hv_str := (SobolevPathSpace.continuous_derivLp a b hab d q).tendsto γ |>.comp hp.1
    have hv_wk : Tendsto (fun n ↦ toWeakSpace ℝ (LpIcc a b d q)
        (SobolevPathSpace.derivLp a b hab d q (p_seq n).1)) atTop
        (𝓝 (toWeakSpace ℝ (LpIcc a b d q) (SobolevPathSpace.derivLp a b hab d q γ))) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun φ ↦
        (φ.continuous.tendsto _).comp hv_str
    exact thm_butlsc_i a b hab f hf_meas hf_lsc hf_conv hf_anti hu hv_wk hp.2
  have h_path := (SobolevPathSpace.continuous_toPathMeasure a b hab d q).tendsto η |>.comp hη
  simp_rw [liftedButtazzoFunctional_eq_lintegral_buttazzoFunctional]
  exact cor_lscabs H hH_lsc η_seq η
    (fun n ↦ SobolevPathSpace.toPathMeasure a b hab d q (η_seq n))
    (SobolevPathSpace.toPathMeasure a b hab d q η) (hη.prodMk_nhds h_path)

private theorem ennreal_eq_iSup_lt (a : ℝ≥0∞) : a = ⨆ (a' : ℝ≥0∞) (_ : a' < a), a' :=
  le_antisymm (le_of_forall_lt_imp_le_of_dense fun a' ha' ↦ le_iSup₂_of_le a' ha' le_rfl)
    (iSup₂_le fun _ ha' ↦ ha'.le)

private theorem ennreal_mul_le_liminf_mul {a b : ℝ≥0∞} {u v : ℕ → ℝ≥0∞}
    (ha : a ≤ liminf u atTop) (hb : b ≤ liminf v atTop) :
    a * b ≤ liminf (fun n ↦ u n * v n) atTop := by
  rw [ennreal_eq_iSup_lt a, ennreal_eq_iSup_lt b]; simp_rw [ENNReal.iSup_mul, ENNReal.mul_iSup]
  refine iSup₂_le fun a' ha' ↦ iSup₂_le fun b' hb' ↦ le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_lt_liminf (ha'.trans_le ha) (by isBoundedDefault),
    eventually_lt_of_lt_liminf (hb'.trans_le hb) (by isBoundedDefault)] with n hun hvn
    using mul_le_mul' hun.le hvn.le

private theorem le_liminf_of_lowerSemicontinuousOn_Icc {ψ : ℝ → ℝ≥0∞}
    (hψ : LowerSemicontinuousOn ψ (Set.Icc 0 1)) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {s_seq : ℕ → ℝ} (hs_seq : ∀ n, s_seq n ∈ Set.Icc (0 : ℝ) 1)
    (h_lim : Tendsto s_seq atTop (𝓝 s)) : ψ s ≤ liminf (fun n ↦ ψ (s_seq n)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  have h_within : Tendsto s_seq atTop (𝓝[Set.Icc 0 1] s) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s_seq h_lim
      (Filter.Eventually.of_forall hs_seq)
  filter_upwards [h_within.eventually (hψ s hs c hc)] with n hn using hn.le

/-- Sequential lower semicontinuity of the final cost functional $\mathscr{G}_\phi$
of Definition 2.3 on $\mathscr{P}(\Gamma_I)$. -/
theorem isSeqLowerSemicontinuous_finalCost (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (phi : ℝ → ℝ≥0∞) (hphi : IsAdmissibleWeight phi)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hG : IsAdmissibleFinalCost d G) : IsSeqLowerSemicontinuous (finalCost a b hab phi G) := by
  rw [isSeqLowerSemicontinuous_iff]; intro η η_seq hη
  let tb : Set.Icc a b := ⟨b, Set.right_mem_Icc.mpr hab⟩
  have h_inner_lsc : IsSeqLowerSemicontinuous (fun p : Euc d × PathProba a b d ↦
      phi (multiplicity a b tb p.1 p.2) * G (p.1, evalPushforward a b tb p.2)) := by
    refine isSeqLowerSemicontinuous_multiplicity_comp a b tb
      (fun q ↦ phi q.2.2 * G (q.1, evalPushforward a b tb q.2.1))
      (fun y ν s hs y_seq ν_seq s_seq hs_seq hy hν hs_lim ↦ ?_)
      (fun y ν s₁ hs₁ s₂ hs₂ hle ↦ mul_le_mul' (hphi.antitone_on hs₁ hs₂ hle) le_rfl)
    have h_eb : Tendsto (fun n ↦ evalPushforward a b tb (ν_seq n)) atTop
        (𝓝 (evalPushforward a b tb ν)) := by
      simpa only [Function.comp_def, evalPushforward_def] using
        (ProbabilityMeasure.continuous_map (continuous_evalMap a b d tb)).tendsto ν |>.comp hν
    exact ennreal_mul_le_liminf_mul
      (le_liminf_of_lowerSemicontinuousOn_Icc hphi.lsc_on hs hs_seq hs_lim)
      (isSeqLowerSemicontinuous_iff.mp hG.seq_lsc (hy.prodMk_nhds h_eb))
  let H : PathSpace a b d × PathProba a b d → ℝ≥0∞ :=
    fun p ↦ phi (multiplicity a b tb (p.1 tb) p.2) * G (p.1 tb, evalPushforward a b tb p.2)
  have hH_lsc : IsSeqLowerSemicontinuous H := by
    rw [isSeqLowerSemicontinuous_iff]; rintro ⟨γ, ν⟩ p_seq hp
    rw [nhds_prod_eq, Filter.tendsto_prod_iff'] at hp
    have hγ_tb : Tendsto (fun n ↦ (p_seq n).1 tb) atTop (𝓝 (γ tb)) := by
      simpa only [Function.comp_def, evalMap_apply] using
        ((continuous_evalMap a b d tb).tendsto γ).comp hp.1
    exact isSeqLowerSemicontinuous_iff.mp h_inner_lsc (hγ_tb.prodMk_nhds hp.2)
  simp_rw [finalCost_def]; exact cor_lscabs H hH_lsc η_seq η η_seq η (hη.prodMk_nhds hη)

/-- Borel measurability of the running-cost path integrand on $\Gamma_I$ for any admissible weight
$\psi$, admissible running Lagrangian $L$, and reference plan $\boldsymbol{\eta}$. -/
theorem measurable_runningCost_integrand (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    (ψ : ℝ → ℝ≥0∞) (hψ : IsAdmissibleWeight ψ)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hL : IsAdmissibleRunningCost a b d L) (η_path : ProbabilityMeasure (PathSpace a b d)) :
    Measurable (fun u : PathSpace a b d ↦ ∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
      ψ (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η_path) *
        L ⟨t, ht⟩ (u ⟨t, ht⟩) (derivEval a b hab ⟨t, ht⟩ u)
          (evalPushforward a b ⟨t, ht⟩ η_path) else 0) := by
  let proj01 : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  have hproj01_eq : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → (proj01 s : ℝ) = s := fun hs ↦
    congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hs)
  have hψ_proj_lsc : LowerSemicontinuous (fun r : ℝ ↦ ψ (proj01 r)) := fun r c hc ↦
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_subtype_val.comp continuous_projIcc).tendsto r)
      (Filter.Eventually.of_forall fun x ↦ (proj01 x).2)).eventually
      (hψ.lsc_on (proj01 r) (proj01 r).2 c hc)
  have hψ_proj_meas : Measurable (fun r : ℝ ↦ ψ (proj01 r)) := hψ_proj_lsc.measurable
  let g : PathSpace a b d × ℝ → ℝ≥0∞ := fun p ↦
    let s : Set.Icc a b := Set.projIcc a b hab p.2
    ψ (proj01 (multiplicity a b s (p.1 s) η_path)) *
      L s (p.1 s) (deriv (extendCurve a b hab p.1) p.2) (evalPushforward a b s η_path)
  have h_s : Measurable (fun p : PathSpace a b d × ℝ ↦ Set.projIcc a b hab p.2) :=
    (continuous_projIcc : Continuous (Set.projIcc a b hab)).measurable.comp measurable_snd
  have h_eval_p : Continuous (fun p : PathSpace a b d × ℝ ↦ p.1 (Set.projIcc a b hab p.2)) :=
    continuous_eval.comp (continuous_fst.prodMk
      ((continuous_projIcc : Continuous (Set.projIcc a b hab)).comp continuous_snd))
  have h_eval : Continuous (Function.uncurry (extendCurve a b hab (d := d))) := by
    have h_eq_ext : Function.uncurry (extendCurve a b hab (d := d)) =
        fun p : PathSpace a b d × ℝ ↦ p.1 (Set.projIcc a b hab p.2) := by
      funext ⟨u, t⟩; exact extendCurve_def a b hab u t
    rwa [h_eq_ext]
  have h_deriv : Measurable (fun p : PathSpace a b d × ℝ ↦
      deriv (extendCurve a b hab p.1) p.2) := measurable_deriv_with_param h_eval
  have h_ep_meas : Measurable (fun t : Set.Icc a b ↦ evalPushforward a b t η_path) :=
    (continuous_evalPushforward_time a b η_path).measurable_probabilityMeasure
  have hg_meas : Measurable g :=
    (hψ_proj_meas.comp ((measurable_multiplicity_joint a b η_path).comp
      (measurable_fst.prodMk h_s))).mul
      (hL.measurable.comp (h_s.prodMk (h_eval_p.measurable.prodMk
        (h_deriv.prodMk (h_ep_meas.comp h_s)))))
  let g_open : PathSpace a b d × ℝ → ℝ≥0∞ :=
    {p : PathSpace a b d × ℝ | p.2 ∈ Set.Ioo a b}.indicator g
  have hg_open_meas : Measurable g_open :=
    hg_meas.indicator (measurableSet_Ioo.preimage measurable_snd)
  have hΦ_eq : (fun u : PathSpace a b d ↦ ∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
      ψ (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η_path) *
        L ⟨t, ht⟩ (u ⟨t, ht⟩) (derivEval a b hab ⟨t, ht⟩ u)
          (evalPushforward a b ⟨t, ht⟩ η_path) else 0) =
      fun u ↦ ∫⁻ t in Set.Icc a b, g_open (u, t) := by
    funext u; refine lintegral_congr_ae ?_
    have h_ab_zero : volume ({a, b} : Set ℝ) = 0 := by
      rw [Set.insert_eq]
      exact nonpos_iff_eq_zero.mp ((measure_union_le {a} {b}).trans (by simp))
    have h_null : (volume.restrict (Set.Icc a b)) ({a, b} : Set ℝ) = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans h_ab_zero.le)
    filter_upwards [compl_mem_ae_iff.mpr h_null] with t ht_ne
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht_ne
    split_ifs with ht
    · have ht_oo : t ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm ht_ne.1), lt_of_le_of_ne ht.2 ht_ne.2⟩
      have hp_mem : (u, t) ∈ {p : PathSpace a b d × ℝ | p.2 ∈ Set.Ioo a b} := ht_oo
      change _ = ({p : PathSpace a b d × ℝ | p.2 ∈ Set.Ioo a b}.indicator g) (u, t)
      rw [Set.indicator_of_mem hp_mem]; dsimp only [g]
      rw [Set.projIcc_of_mem hab ht,
        hproj01_eq (multiplicity_mem_Icc a b ⟨t, ht⟩ (u ⟨t, ht⟩) η_path),
        derivEval_eq_derivWithin, derivWithin_of_mem_nhds (Icc_mem_nhds ht_oo.1 ht_oo.2)]
    · have ht_not_oo : (u, t) ∉ {p : PathSpace a b d × ℝ | p.2 ∈ Set.Ioo a b} :=
        fun h ↦ ht (Set.Ioo_subset_Icc_self h)
      change _ = ({p : PathSpace a b d × ℝ | p.2 ∈ Set.Ioo a b}.indicator g) (u, t)
      rw [Set.indicator_of_notMem ht_not_oo]
  rw [hΦ_eq]; exact hg_open_meas.lintegral_prod_right'

/-- Sequential lower semicontinuity of the running cost functional $\mathscr{L}_\psi$
of Definition 2.3 on $\mathscr{P}(W^{1,q}(I; \mathbb{R}^d))$. -/
theorem isSeqLowerSemicontinuous_runningCost_sobolev (a b : ℝ) (hab : a ≤ b) {d : ℕ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ψ : ℝ → ℝ≥0∞) (hψ : IsAdmissibleWeight ψ)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hL : IsAdmissibleRunningCost a b d L) :
    IsSeqLowerSemicontinuous (fun η : ProbabilityMeasure (SobolevPathSpace a b hab d q) ↦
      runningCost a b hab ψ L (SobolevPathSpace.toPathMeasure a b hab d q η)) := by
  let proj01 : ℝ → Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one
  have hproj01_eq : ∀ {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 → (proj01 s : ℝ) = s := fun hs ↦
    congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hs)
  let f : Set.Icc a b → PathProba a b d → Euc d → Euc d → ℝ → ℝ≥0∞ :=
    fun t ν x z s ↦ ψ (proj01 s) * L t x z (evalPushforward a b t ν)
  have hψ_proj_lsc : LowerSemicontinuous (fun r : ℝ ↦ ψ (proj01 r)) := fun r c hc ↦
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_subtype_val.comp continuous_projIcc).tendsto r)
      (Filter.Eventually.of_forall fun x ↦ (proj01 x).2)).eventually
      (hψ.lsc_on (proj01 r) (proj01 r).2 c hc)
  have hψ_proj_meas : Measurable (fun r : ℝ ↦ ψ (proj01 r)) := hψ_proj_lsc.measurable
  have h_eq : (fun η : ProbabilityMeasure (SobolevPathSpace a b hab d q) ↦
      runningCost a b hab ψ L (SobolevPathSpace.toPathMeasure a b hab d q η)) =
      liftedButtazzoFunctional a b hab (d := d) (q := q) f := by
    funext η; let η_path := SobolevPathSpace.toPathMeasure a b hab d q η
    have hΦ_meas := measurable_runningCost_integrand a b hab ψ hψ L hL η_path
    rw [runningCost_def, SobolevPathSpace.toPathMeasure_toMeasure]
    change (∫⁻ u, (∫⁻ t in Set.Icc a b, if ht : t ∈ Set.Icc a b then
      ψ (multiplicity a b ⟨t, ht⟩ (u ⟨t, ht⟩) η_path) *
        L ⟨t, ht⟩ (u ⟨t, ht⟩) (derivEval a b hab ⟨t, ht⟩ u)
          (evalPushforward a b ⟨t, ht⟩ η_path) else 0)
      ∂(η : Measure _).map (SobolevPathSpace.toPath a b hab d q)) = _
    rw [lintegral_map hΦ_meas (SobolevPathSpace.continuous_toPath a b hab d q).measurable,
      liftedButtazzoFunctional_def]
    refine lintegral_congr fun γ ↦ lintegral_congr fun t ↦ ?_
    split_ifs with ht
    · dsimp only [f]; rw [hproj01_eq (multiplicity_mem_Icc a b ⟨t, ht⟩ _ η_path)]
    · rfl
  rw [h_eq]; refine thm_butlsc_ii a b hab f
    (fun ν ↦ (hψ_proj_meas.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul
      (hL.measurable.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          ((continuous_evalPushforward_time a b ν).measurable_probabilityMeasure.comp
            measurable_fst)))))) ?_ ?_ ?_
  · filter_upwards [hL.ae_seq_lsc] with t ht_lsc ht yz ν s hs yz_seq ν_seq s_seq hs_seq
      hyz hν hs_lim
    dsimp only [f]; rw [hproj01_eq hs]
    have h_proj_seq : ∀ n, (proj01 (s_seq n) : ℝ) = s_seq n := fun n ↦ hproj01_eq (hs_seq n)
    simp_rw [h_proj_seq]
    have h_et : Tendsto (fun n ↦ evalPushforward a b ⟨t, ht⟩ (ν_seq n)) atTop
        (𝓝 (evalPushforward a b ⟨t, ht⟩ ν)) := by
      simpa only [Function.comp_def, evalPushforward_def] using
        (ProbabilityMeasure.continuous_map (continuous_evalMap a b d ⟨t, ht⟩)).tendsto ν |>.comp hν
    have hy := (continuous_fst.tendsto yz).comp hyz; have hz := (continuous_snd.tendsto yz).comp hyz
    exact ennreal_mul_le_liminf_mul
      (le_liminf_of_lowerSemicontinuousOn_Icc hψ.lsc_on hs hs_seq hs_lim)
      (isSeqLowerSemicontinuous_iff.mp (ht_lsc ht) (hy.prodMk_nhds (hz.prodMk_nhds h_et)))
  · refine Filter.Eventually.of_forall fun t ht ν y s _ ↦ ?_
    rw [isConvexENNReal_iff]; intro z₁ z₂ c₁ c₂ hc₁ hc₂ hc; dsimp only [f]
    refine (mul_le_mul' le_rfl (isConvexENNReal_iff.mp (hL.convex_velocity ⟨t, ht⟩ y _)
      z₁ z₂ c₁ c₂ hc₁ hc₂ hc)).trans_eq (by ring)
  · refine Filter.Eventually.of_forall fun t ht y z ν s₁ hs₁ s₂ hs₂ hle ↦ ?_
    dsimp only [f]; rw [hproj01_eq hs₁, hproj01_eq hs₂]
    exact mul_le_mul' (hψ.antitone_on hs₁ hs₂ hle) le_rfl

/-- **Proposition 3.5**:
Sequential lower semicontinuity of the total cost functional $\mathscr{E}_{\psi,\phi}$ on
$\mathscr{P}(W^{1,q}(I; \mathbb{R}^d))$. -/
theorem prop_lsc (a b : ℝ) (hab : a ≤ b) {d : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (ψ phi : ℝ → ℝ≥0∞) (hψ : IsAdmissibleWeight ψ) (hphi : IsAdmissibleWeight phi)
    (L : Set.Icc a b → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞) (hL : IsAdmissibleRunningCost a b d L)
    (G : EuclideanSpace ℝ (Fin d) × ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞)
    (hG : IsAdmissibleFinalCost d G) :
    IsSeqLowerSemicontinuous (fun η : ProbabilityMeasure (SobolevPathSpace a b hab d q) ↦
      totalCost a b hab ψ phi L G (SobolevPathSpace.toPathMeasure a b hab d q η)) := by
  rw [isSeqLowerSemicontinuous_iff]; intro η η_seq hη; simp_rw [totalCost_def]
  have h_run := isSeqLowerSemicontinuous_iff.mp
    (isSeqLowerSemicontinuous_runningCost_sobolev a b hab ψ hψ L hL) hη
  have h_path := (SobolevPathSpace.continuous_toPathMeasure a b hab d q).tendsto η |>.comp hη
  have h_fin := isSeqLowerSemicontinuous_iff.mp
    (isSeqLowerSemicontinuous_finalCost a b hab phi hphi G hG) h_path
  exact (add_le_add h_run h_fin).trans (ENNReal.le_liminf_add _ _)

end Papers.arxiv_2503_09168

end
