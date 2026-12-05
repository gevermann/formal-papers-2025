module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen, "Probabilistic Dual Frames
   and Minimization of Dual Frame Potentials", arXiv:2502.17760,
   https://arxiv.org/abs/2502.17760, DOI: https://doi.org/10.1007/s00041-025-10227-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17760.Defs
public import Papers.arxiv_2502_17760.DualFrames
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One- and Two-Point Examples, Hyperplane Wasserstein Identity, and Non-Vacuity

This module formalizes the one- and two-point real-line dual frame potential minimization
examples, the hyperplane orthogonal-projection $p$-Wasserstein identity and its resulting
Wasserstein formulations of probabilistic $p$-(dual) frame potentials on the unit sphere, and
a two-dimensional non-vacuity witness for Dongwei Chen, *Probabilistic Dual Frames and
Minimization of Dual Frame Potentials* (`arXiv:2502.17760`), proved under standard Lean axioms.

## Main declarations

- `isTightProbFrame_dirac_real`, `canonicalDualProbFrame_dirac_real`,
  `integrable_id_of_hasFiniteMoment_two_real`, `isProbDualFrame_dirac_real_iff`,
  `example_3_1_potentialENN_ge`, `example_3_1_potentialENN_eq_iff`, `example_3_1_essSup_ge`,
  `example_3_1_essSup_eq_iff`, `example_3_1_potential_ge`, `example_3_1_potential_eq_iff`:
  characterization of probabilistic dual frames and dual frame potential minimization for a
  single-point Dirac measure $\delta_z$ ($z \neq 0$) on $\mathbb{R}$.
- `twoPointMeasure`, `twoPointMeasure_def`, `isTightProbFrame_twoPointMeasure`,
  `canonicalDualProbFrame_twoPointMeasure`, `example_3_2_potentialENN_ge`,
  `example_3_2_potentialENN_eq_iff`, `example_3_2_essSup_ge`, `example_3_2_essSup_eq_iff`,
  `example_3_2_potential_ge`, `example_3_2_potential_eq_iff`:
  dual frame potential minimization for the symmetric two-point measure
  $w\delta_z + (1 - w)\delta_{-z}$ ($0 < w < 1$, $z \neq 0$) on $\mathbb{R}$.
- `wassersteinEDist_rpow_hyperplaneProj_eq_lintegral`,
  `integrable_abs_inner_rpow_of_hasFiniteMoment`,
  `wassersteinEDist_rpow_hyperplaneProj_toReal_eq_integral`,
  `probDualFramePotentialENN_eq_lintegral_wassersteinEDist_rpow`,
  `integrable_integral_abs_inner_rpow_of_sphere`,
  `integrable_wassersteinEDist_rpow_hyperplaneProj_of_sphere`,
  `probDualFramePotential_rpow_eq_integral_wassersteinEDist_rpow`,
  `probFramePotential_rpow_eq_integral_wassersteinEDist_rpow`:
  $p$-Wasserstein identity for hyperplane projection pushforwards and spherical frame potentials.
- `exists_nonTight_probFrame_and_nonCanonical_pushforwardDual_fin2`:
  non-vacuity witness on $\mathbb{R}^2$ exhibiting a non-tight probabilistic frame with distinct
  optimal bounds and a non-canonical pushforward dual frame.

## Source correspondence

- Example 3.1 (`OneSupport`, `JFAA_25034FIN.tex:710-738`, `arXiv:2502.17760`):
  `isTightProbFrame_dirac_real`, `canonicalDualProbFrame_dirac_real`,
  `isProbDualFrame_dirac_real_iff`, `example_3_1_potentialENN_ge`,
  `example_3_1_potentialENN_eq_iff`, `example_3_1_essSup_ge`, `example_3_1_essSup_eq_iff`,
  `example_3_1_potential_ge`, `example_3_1_potential_eq_iff`.
- Example 3.2 (`JFAA_25034FIN.tex:740-762`, `arXiv:2502.17760`):
  `twoPointMeasure`, `isTightProbFrame_twoPointMeasure`, `canonicalDualProbFrame_twoPointMeasure`,
  `example_3_2_potentialENN_ge`, `example_3_2_potentialENN_eq_iff`, `example_3_2_essSup_ge`,
  `example_3_2_essSup_eq_iff`, `example_3_2_potential_ge`, `example_3_2_potential_eq_iff`.
- Proposition 4.1 (`Was_Hyperplane_Frame`, `JFAA_25034FIN.tex:766-769`, `arXiv:2502.17760`):
  `wassersteinEDist_rpow_hyperplaneProj_eq_lintegral`,
  `wassersteinEDist_rpow_hyperplaneProj_toReal_eq_integral`.
- Section 4 unit-sphere Wasserstein representations (`JFAA_25034FIN.tex:772-783`,
  `arXiv:2502.17760`): `probDualFramePotentialENN_eq_lintegral_wassersteinEDist_rpow`,
  `probDualFramePotential_rpow_eq_integral_wassersteinEDist_rpow`,
  `probFramePotential_rpow_eq_integral_wassersteinEDist_rpow`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17760

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

section ExampleOneSupport

/-- Any coupling of a Dirac measure $\delta_x$ and a probability measure $\nu$ on $\mathbb{R}$
equals the product measure $\delta_x \otimes \nu$. -/
private theorem isCoupling_dirac_eq_prod {x : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {γ : Measure (ℝ × ℝ)} (hγ : TauCeti.IsCoupling γ (Measure.dirac x) ν) :
    γ = (Measure.dirac x).prod ν :=
  hγ.eq_map_prodMk.trans (TauCeti.isCoupling_prod (Measure.dirac x) ν).eq_map_prodMk.symm

/-- A probability measure $\nu$ on $\mathbb{R}$ concentrated a.e. at a point $c$ equals
$\delta_c$. -/
private theorem eq_dirac_of_ae_eq {c : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : ∀ᵐ y ∂ν, y = c) : ν = Measure.dirac c := by
  have hcompl : ν {y : ℝ | y ≠ c} = 0 := ae_iff.mp h
  ext s hs
  by_cases hcs : c ∈ s
  · rw [Measure.dirac_apply' c hs, Set.indicator_of_mem hcs, Pi.one_apply]
    have hsub : sᶜ ⊆ {y : ℝ | y ≠ c} := fun y hy hyc ↦ hy (hyc.symm ▸ hcs)
    have hsc : ν sᶜ = 0 := measure_mono_null hsub hcompl
    have hunion : ν s + ν sᶜ = ν Set.univ := by
      rw [← measure_union disjoint_compl_right hs.compl, Set.union_compl_self]
    rw [hsc, add_zero, measure_univ] at hunion
    exact hunion
  · rw [Measure.dirac_apply' c hs, Set.indicator_of_notMem hcs]
    have hsub : s ⊆ {y : ℝ | y ≠ c} := fun y hy hyc ↦ hcs (hyc ▸ hy)
    exact measure_mono_null hsub hcompl

/-- The product measure $\delta_z \otimes \nu$ concentrates on $q.1 \cdot q.2 = 1$ a.e. if and
only if $\nu = \delta_{z^{-1}}$. -/
private theorem ae_inner_eq_one_dirac_prod_iff {z : ℝ} (hz : z ≠ 0) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] :
    (∀ᵐ q ∂((Measure.dirac z).prod ν), ⟪q.1, q.2⟫_ℝ = 1) ↔ ν = Measure.dirac z⁻¹ := by
  have hprod : (Measure.dirac z).prod ν = ν.map (Prod.mk z) :=
    (TauCeti.isCoupling_prod (Measure.dirac z) ν).eq_map_prodMk
  have hset : MeasurableSet {q : ℝ × ℝ | ⟪q.1, q.2⟫_ℝ = 1} :=
    (isClosed_eq (continuous_inner.comp (continuous_fst.prodMk continuous_snd))
      continuous_const).measurableSet
  rw [hprod, ae_map_iff measurable_prodMk_left.aemeasurable hset]
  constructor
  · intro hae
    refine eq_dirac_of_ae_eq ?_
    filter_upwards [hae] with y hy
    have hmul : y * z = 1 := by simpa [RCLike.inner_apply] using hy
    exact eq_inv_of_mul_eq_one_left hmul
  · rintro rfl
    rw [ae_iff]
    simp [RCLike.inner_apply, inv_mul_cancel₀ hz]

/-- Every Dirac measure $\delta_z$ with $z \neq 0$ on $\mathbb{R}$ is a tight probabilistic frame
with frame bound $z^2$. -/
theorem isTightProbFrame_dirac_real {z : ℝ} (hz : z ≠ 0) :
    IsTightProbFrame (z ^ 2) (Measure.dirac z) := by
  rw [isTightProbFrame_iff]
  refine ⟨Measure.dirac.isProbabilityMeasure, TauCeti.hasFiniteMoment_dirac 2 z,
    sq_pos_of_ne_zero hz, fun x ↦ ?_⟩
  rw [integral_dirac]
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  ring

/-- The canonical probabilistic dual frame of $\delta_z$ ($z \neq 0$) on $\mathbb{R}$ is
$\delta_{z^{-1}}$. -/
theorem canonicalDualProbFrame_dirac_real {z : ℝ} (hz : z ≠ 0) :
    canonicalDualProbFrame (Measure.dirac z) = Measure.dirac z⁻¹ := by
  have hmeas : Measurable (⇑((z ^ 2)⁻¹ • (1 : ℝ →L[ℝ] ℝ))) :=
    ((z ^ 2)⁻¹ • (1 : ℝ →L[ℝ] ℝ)).continuous.measurable
  rw [canonicalDualProbFrame_def,
    canonicalDualOp_eq_smul_one_of_isTight (isTightProbFrame_dirac_real hz),
    Measure.map_dirac' hmeas]
  congr 1
  simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
  field_simp [hz]

/-- Every finite measure on $\mathbb{R}$ with finite second moment has an integrable first
moment. -/
theorem integrable_id_of_hasFiniteMoment_two_real {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) :
    Integrable (fun y : ℝ ↦ y) ν := by
  have hsq : Integrable (fun y : ℝ ↦ ‖y‖ ^ 2) ν := integrable_norm_sq_of_hasFiniteMoment hν
  refine (hsq.add (integrable_const 1)).mono' continuous_id.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖y‖ - 1 / 2)]

/-- A measure $\nu$ on $\mathbb{R}$ is a probabilistic dual frame of $\delta_z$ ($z \neq 0$) if
and only if $\nu$ is a probability measure with finite second moment and mean $z^{-1}$. -/
theorem isProbDualFrame_dirac_real_iff {z : ℝ} (hz : z ≠ 0) {ν : Measure ℝ} :
    IsProbDualFrame (Measure.dirac z) ν ↔
      IsProbabilityMeasure ν ∧ TauCeti.HasFiniteMoment 2 ν ∧ ∫ y, y ∂ν = z⁻¹ := by
  have htight := isTightProbFrame_dirac_real hz
  have hμ_mom : TauCeti.HasFiniteMoment 2 (Measure.dirac z) := htight.hasFiniteMoment
  rw [isProbDualFrame_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    have hν_prob : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
    have hν_mom : TauCeti.HasFiniteMoment 2 ν := hγ.hasFiniteMoment_right
    have hγ_eq : γ = (Measure.dirac z).prod ν := isCoupling_dirac_eq_prod hγ.isCoupling
    have htr := integral_inner_eq_finrank hγ
    rw [Module.finrank_self, Nat.cast_one, hγ_eq] at htr
    have hint := integrable_inner_of_isCoupling hμ_mom hν_mom
      (TauCeti.isCoupling_prod (Measure.dirac z) ν)
    rw [integral_prod _ hint, integral_dirac] at htr
    have hmul : z * ∫ y, y ∂ν = 1 := by
      rw [← integral_const_mul]
      simpa [RCLike.inner_apply, mul_comm] using htr
    refine ⟨hν_prob, hν_mom, eq_inv_of_mul_eq_one_right hmul⟩
  · rintro ⟨hν_prob, hν_mom, hmean⟩
    have hγ : TauCeti.IsCoupling ((Measure.dirac z).prod ν) (Measure.dirac z) ν :=
      TauCeti.isCoupling_prod (Measure.dirac z) ν
    refine ⟨(Measure.dirac z).prod ν, ?_⟩
    rw [isProbDualFrameWrt_iff]
    refine ⟨htight.isProbFrame, hν_prob, hν_mom, hγ, ?_⟩
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℝ
    intro g
    rw [one_apply_eq_self, inner_crossFrameOp_right hμ_mom hν_mom hγ g f,
      integral_prod _ (integrable_inner_mul_inner_of_isCoupling hμ_mom hν_mom hγ f g),
      integral_dirac]
    have hpull : ∫ y : ℝ, ⟪z, g⟫_ℝ * ⟪y, f⟫_ℝ ∂ν = (g * z * f) * ∫ y : ℝ, y ∂ν := by
      have heq : (fun y : ℝ ↦ ⟪z, g⟫_ℝ * ⟪y, f⟫_ℝ) = fun y : ℝ ↦ (g * z * f) * y := by
        ext y
        simp only [RCLike.inner_apply, conj_trivial]
        ring
      rw [heq, integral_const_mul]
    rw [hpull, hmean]
    simp only [RCLike.inner_apply, conj_trivial]
    field_simp [hz]

/-- Helper upgrading `IsProbDualFrame (Measure.dirac z) ν` to `IsProbDualFrameWrt` with the
product coupling. -/
private theorem isProbDualFrameWrt_dirac_prod {z : ℝ} {ν : Measure ℝ}
    (hν : IsProbDualFrame (Measure.dirac z) ν) :
    IsProbDualFrameWrt (Measure.dirac z) ν ((Measure.dirac z).prod ν) := by
  rcases (isProbDualFrame_iff _ _).mp hν with ⟨γ, hγ⟩
  have : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  rwa [isCoupling_dirac_eq_prod hγ.isCoupling] at hγ

/-- For any probabilistic dual frame $\nu$ of $\delta_z$ on $\mathbb{R}$ and any
$p \ge 1$, the extended-nonnegative probabilistic $p$-dual frame potential is at least $1$. -/
theorem example_3_1_potentialENN_ge {z p : ℝ} (hp : 1 ≤ p) {ν : Measure ℝ}
    (hν : IsProbDualFrame (Measure.dirac z) ν) :
    1 ≤ probDualFramePotentialENN p (Measure.dirac z) ν := by
  have hprod := isProbDualFrameWrt_dirac_prod hν
  have hle := lintegral_abs_inner_rpow_ge hprod hp
  rw [Module.finrank_self, Nat.cast_one, Real.one_rpow, ENNReal.ofReal_one] at hle
  rwa [probDualFramePotentialENN_def]

/-- For $p > 1$ and any probabilistic dual frame $\nu$ of $\delta_z$ ($z \neq 0$) on $\mathbb{R}$,
the extended-nonnegative probabilistic $p$-dual frame potential equals $1$ if and only if $\nu$
is the canonical dual frame $\delta_{z^{-1}}$. -/
theorem example_3_1_potentialENN_eq_iff {z p : ℝ} (hz : z ≠ 0) (hp : 1 < p) {ν : Measure ℝ}
    (hν : IsProbDualFrame (Measure.dirac z) ν) :
    probDualFramePotentialENN p (Measure.dirac z) ν = 1 ↔
      ν = canonicalDualProbFrame (Measure.dirac z) := by
  have hprod := isProbDualFrameWrt_dirac_prod hν
  have : IsProbabilityMeasure ν := hprod.isProbabilityMeasure_right
  rw [probDualFramePotentialENN_def, canonicalDualProbFrame_dirac_real hz]
  have hiff := lintegral_abs_inner_rpow_eq_iff hprod hp
  rw [Module.finrank_self, Nat.cast_one, Real.one_rpow, ENNReal.ofReal_one] at hiff
  exact hiff.trans (ae_inner_eq_one_dirac_prod_iff hz)

/-- For any probabilistic dual frame $\nu$ of $\delta_z$ on $\mathbb{R}$ and any
$p \ge 1$, the $(\delta_z \otimes \nu)$-essential supremum of $\lvert xy \rvert^p$ is at
least $1$. -/
theorem example_3_1_essSup_ge {z p : ℝ} (hp : 1 ≤ p) {ν : Measure ℝ}
    (hν : IsProbDualFrame (Measure.dirac z) ν) :
    1 ≤ essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ p)) ((Measure.dirac z).prod ν) := by
  have hprod := isProbDualFrameWrt_dirac_prod hν
  have hfun : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ p)) =
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ p) := by
    ext q
    simp [RCLike.inner_apply, mul_comm]
  rw [hfun]
  exact (example_3_1_potentialENN_ge hp hν).trans
    (by rw [probDualFramePotentialENN_def]; exact essSup_abs_inner_rpow_ge hprod p)

/-- For $p > 1$ and any probabilistic dual frame $\nu$ of $\delta_z$ ($z \neq 0$) on $\mathbb{R}$,
the $(\delta_z \otimes \nu)$-essential supremum of $\lvert xy \rvert^p$ equals $1$ if and only
if $\nu$ is the canonical dual frame $\delta_{z^{-1}}$. -/
theorem example_3_1_essSup_eq_iff {z p : ℝ} (hz : z ≠ 0) (hp : 1 < p) {ν : Measure ℝ}
    (hν : IsProbDualFrame (Measure.dirac z) ν) :
    essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ p)) ((Measure.dirac z).prod ν) = 1 ↔
      ν = canonicalDualProbFrame (Measure.dirac z) := by
  have hprod := isProbDualFrameWrt_dirac_prod hν
  have : IsProbabilityMeasure ν := hprod.isProbabilityMeasure_right
  have hfun : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ p)) =
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ p) := by
    ext q
    simp [RCLike.inner_apply, mul_comm]
  rw [hfun, canonicalDualProbFrame_dirac_real hz]
  have hiff := essSup_abs_inner_rpow_eq_iff hprod hp
  rw [Module.finrank_self, Nat.cast_one, Real.one_rpow, ENNReal.ofReal_one] at hiff
  exact hiff.trans (ae_inner_eq_one_dirac_prod_iff hz)

/-- Bochner-integral lower bound for the probabilistic $p$-dual frame potential of $\delta_z$
on $\mathbb{R}$ when $p \ge 1$ and the integrand is integrable. -/
theorem example_3_1_potential_ge {z p : ℝ} (hp : 1 ≤ p) {ν : Measure ℝ}
    (hν : IsProbDualFrame (Measure.dirac z) ν)
    (hint : Integrable (fun q : ℝ × ℝ ↦ |q.1 * q.2| ^ p) ((Measure.dirac z).prod ν)) :
    1 ≤ ∫ q, |q.1 * q.2| ^ p ∂((Measure.dirac z).prod ν) := by
  have hprod := isProbDualFrameWrt_dirac_prod hν
  have hfun : (fun q : ℝ × ℝ ↦ |q.1 * q.2| ^ p) = fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ p := by
    ext q
    simp [RCLike.inner_apply, mul_comm]
  rw [hfun] at hint ⊢
  have hle := integral_abs_inner_rpow_ge hprod hp hint
  simpa using hle

/-- Bochner-integral equality characterization for the probabilistic $p$-dual frame potential of
$\delta_z$ ($z \neq 0$) on $\mathbb{R}$ when $p > 1$ and the integrand is integrable. -/
theorem example_3_1_potential_eq_iff {z p : ℝ} (hz : z ≠ 0) (hp : 1 < p) {ν : Measure ℝ}
    (hν : IsProbDualFrame (Measure.dirac z) ν)
    (hint : Integrable (fun q : ℝ × ℝ ↦ |q.1 * q.2| ^ p) ((Measure.dirac z).prod ν)) :
    ∫ q, |q.1 * q.2| ^ p ∂((Measure.dirac z).prod ν) = 1 ↔
      ν = canonicalDualProbFrame (Measure.dirac z) := by
  have hprod := isProbDualFrameWrt_dirac_prod hν
  have : IsProbabilityMeasure ν := hprod.isProbabilityMeasure_right
  have hfun : (fun q : ℝ × ℝ ↦ |q.1 * q.2| ^ p) = fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ p := by
    ext q
    simp [RCLike.inner_apply, mul_comm]
  rw [hfun] at hint ⊢
  rw [canonicalDualProbFrame_dirac_real hz]
  have hiff := integral_abs_inner_rpow_eq_iff hprod hp hint
  rw [Module.finrank_self, Nat.cast_one, Real.one_rpow] at hiff
  exact hiff.trans (ae_inner_eq_one_dirac_prod_iff hz)

end ExampleOneSupport

section ExampleTwoPoint

/-- The symmetric two-point measure $w \delta_z + (1 - w) \delta_{-z}$ on $\mathbb{R}$. -/
def twoPointMeasure (w z : ℝ) : Measure ℝ :=
  ENNReal.ofReal w • Measure.dirac z + ENNReal.ofReal (1 - w) • Measure.dirac (-z)

/-- Definitional equation for `twoPointMeasure`. -/
theorem twoPointMeasure_def (w z : ℝ) :
    twoPointMeasure w z =
      ENNReal.ofReal w • Measure.dirac z + ENNReal.ofReal (1 - w) • Measure.dirac (-z) := by
  rfl

/-- `twoPointMeasure w z` is a probability measure whenever $0 < w < 1$. -/
private theorem isProbabilityMeasure_twoPointMeasure {w z : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    IsProbabilityMeasure (twoPointMeasure w z) := by
  constructor
  rw [twoPointMeasure_def]
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hw0.le (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- `twoPointMeasure w z` has finite second moment. -/
private theorem hasFiniteMoment_twoPointMeasure (w z : ℝ) :
    TauCeti.HasFiniteMoment 2 (twoPointMeasure w z) := by
  rw [twoPointMeasure_def]
  have : IsFiniteMeasure (ENNReal.ofReal (1 - w) • Measure.dirac (-z)) := ⟨by simp⟩
  exact ((TauCeti.hasFiniteMoment_dirac 2 z).smul_measure (by simp)).add_measure
    ((TauCeti.hasFiniteMoment_dirac 2 (-z)).smul_measure (by simp))

/-- Integration against `twoPointMeasure w z` for $0 < w < 1$. -/
private theorem integral_twoPointMeasure {w z : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoPointMeasure w z) = w * f z + (1 - w) * f (-z) := by
  rw [twoPointMeasure_def]
  have h1 : Integrable f (ENNReal.ofReal w • Measure.dirac z) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable f (ENNReal.ofReal (1 - w) • Measure.dirac (-z)) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw0.le,
    ENNReal.toReal_ofReal (by linarith)]
  simp [smul_eq_mul]

/-- The symmetric two-point measure $w\delta_z + (1 - w)\delta_{-z}$ concentrates on
$\lvert x \rvert = \lvert z \rvert$. -/
private theorem ae_abs_eq_twoPointMeasure (w z : ℝ) :
    ∀ᵐ x ∂(twoPointMeasure w z), |x| = |z| := by
  rw [ae_iff, twoPointMeasure_def]
  simp

/-- The symmetric two-point measure $w\delta_z + (1 - w)\delta_{-z}$ ($0 < w < 1$, $z \neq 0$)
is a tight probabilistic frame on $\mathbb{R}$ with frame bound $z^2$. -/
theorem isTightProbFrame_twoPointMeasure {w z : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hz : z ≠ 0) :
    IsTightProbFrame (z ^ 2) (twoPointMeasure w z) := by
  rw [isTightProbFrame_iff]
  refine ⟨isProbabilityMeasure_twoPointMeasure hw0 hw1, hasFiniteMoment_twoPointMeasure w z,
    sq_pos_of_ne_zero hz, fun x ↦ ?_⟩
  rw [integral_twoPointMeasure hw0 hw1]
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
  ring

/-- The canonical probabilistic dual frame of $w\delta_z + (1 - w)\delta_{-z}$ ($0 < w < 1$,
$z \neq 0$) is $w\delta_{z^{-1}} + (1 - w)\delta_{-z^{-1}}$. -/
theorem canonicalDualProbFrame_twoPointMeasure {w z : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hz : z ≠ 0) :
    canonicalDualProbFrame (twoPointMeasure w z) = twoPointMeasure w z⁻¹ := by
  have htight := isTightProbFrame_twoPointMeasure hw0 hw1 hz
  have hmeas : Measurable (⇑((z ^ 2)⁻¹ • (1 : ℝ →L[ℝ] ℝ))) :=
    ((z ^ 2)⁻¹ • (1 : ℝ →L[ℝ] ℝ)).continuous.measurable
  rw [canonicalDualProbFrame_def, canonicalDualOp_eq_smul_one_of_isTight htight,
    twoPointMeasure_def, twoPointMeasure_def, Measure.map_add _ _ hmeas, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac' hmeas, Measure.map_dirac' hmeas]
  · have hz1 : ((z ^ 2)⁻¹ • (1 : ℝ →L[ℝ] ℝ)) z = z⁻¹ := by
      simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
      field_simp [hz]
    have hz2 : ((z ^ 2)⁻¹ • (1 : ℝ →L[ℝ] ℝ)) (-z) = -z⁻¹ := by
      simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
      field_simp [hz]
    rw [hz1, hz2]
  · exact hmeas.aemeasurable
  · exact hmeas.aemeasurable

/-- Scalar tangent-line lower bound $1 + p(t - 1) \le t^p$ for $p \ge 1$ and $t \ge 0$. -/
private theorem one_add_mul_sub_one_le_rpow {p t : ℝ} (hp : 1 ≤ p) (ht : 0 ≤ t) :
    1 + p * (t - 1) ≤ t ^ p := by
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le ht with rfl | htpos
  · rw [Real.zero_rpow hp0.ne']
    linarith
  · have hw1 : 0 ≤ (1 : ℝ) / p := by positivity
    have hw2 : 0 ≤ 1 - (1 : ℝ) / p := by rw [sub_nonneg, div_le_one hp0]; exact hp
    have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg htpos.le p) zero_le_one (by ring)
    rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul htpos.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one] at ham
    have hmul := mul_le_mul_of_nonneg_left ham hp0.le
    have hlhs : p * ((1 : ℝ) / p * t ^ p + (1 - (1 : ℝ) / p)) = t ^ p + (p - 1) := by
      field_simp [hp0.ne']
    linarith

/-- For the symmetric two-point frame $\mu = w\delta_z + (1 - w)\delta_{-z}$ and any
probabilistic dual frame $\nu$, we have $\mathrm{PDFP}_\mu(\nu) \ge 1$, with equality only when
$\nu = (S_\mu^{-1})_\# \mu$. -/
private theorem twoPointMeasure_potential_two_ge_and_eq {w z : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hz : z ≠ 0) {ν : Measure ℝ} (hν : IsProbDualFrame (twoPointMeasure w z) ν) :
    1 ≤ probDualFramePotential (twoPointMeasure w z) ν ∧
      (probDualFramePotential (twoPointMeasure w z) ν = 1 →
        ν = canonicalDualProbFrame (twoPointMeasure w z)) := by
  rcases (isProbDualFrame_iff _ _).mp hν with ⟨γ, hγ⟩
  have htight := isTightProbFrame_twoPointMeasure hw0 hw1 hz
  have hμ_prob : IsProbabilityMeasure (twoPointMeasure w z) := htight.isProbabilityMeasure
  have hμ_mom : TauCeti.HasFiniteMoment 2 (twoPointMeasure w z) := htight.hasFiniteMoment
  have hν_prob : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := hγ.hasFiniteMoment_right
  have hγ_prob : IsProbabilityMeasure γ := hγ.isCoupling.isProbabilityMeasure
  have hS : probFrameOp (twoPointMeasure w z) = z ^ 2 • (1 : ℝ →L[ℝ] ℝ) :=
    (isTightProbFrame_iff_probFrameOp_eq_smul_one.mp htight).2.2.2
  have hpdfp : probDualFramePotential (twoPointMeasure w z) ν = z ^ 2 * secondMoment ν := by
    rw [probDualFramePotential_eq_integral_inner_probFrameOp hμ_mom, hS, secondMoment_def]
    have heq : (fun y : ℝ ↦ ⟪y, (z ^ 2 • (1 : ℝ →L[ℝ] ℝ)) y⟫_ℝ) =
        fun y : ℝ ↦ z ^ 2 * ‖y‖ ^ 2 := by
      ext y
      simp only [smul_apply, one_apply_eq_self, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [heq, integral_const_mul]
  have hq1_int : Integrable (fun q : ℝ × ℝ ↦ q.1 ^ 2) γ := by
    have h1 := hγ.isCoupling.integrable_comp_fst (integrable_norm_sq_of_hasFiniteMoment hμ_mom)
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hq2_int : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2) γ := by
    have h2 := hγ.isCoupling.integrable_comp_snd (integrable_norm_sq_of_hasFiniteMoment hν_mom)
    simpa [Real.norm_eq_abs, sq_abs] using h2
  have hq12_int : Integrable (fun q : ℝ × ℝ ↦ q.1 * q.2) γ := by
    have h12 := integrable_inner_of_isCoupling hμ_mom hν_mom hγ.isCoupling
    refine h12.congr (ae_of_all _ fun q ↦ ?_)
    simp [RCLike.inner_apply, mul_comm]
  have hq1_val : ∫ q : ℝ × ℝ, q.1 ^ 2 ∂γ = z ^ 2 := by
    have h1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂γ = ∫ x : ℝ, x ^ 2 ∂(twoPointMeasure w z) :=
      hγ.isCoupling.integral_comp_fst
        (f := fun x : ℝ ↦ x ^ 2) (continuous_id.pow 2).aestronglyMeasurable
    rw [h1, integral_twoPointMeasure hw0 hw1]
    ring
  have hq2_val : ∫ q : ℝ × ℝ, q.2 ^ 2 ∂γ = secondMoment ν := by
    have h2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂γ = ∫ y : ℝ, y ^ 2 ∂ν :=
      hγ.isCoupling.integral_comp_snd
        (f := fun y : ℝ ↦ y ^ 2) (continuous_id.pow 2).aestronglyMeasurable
    rw [h2, secondMoment_def]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs])
  have hq12_val : ∫ q : ℝ × ℝ, q.1 * q.2 ∂γ = 1 := by
    have htr := integral_inner_eq_finrank hγ
    rw [Module.finrank_self, Nat.cast_one] at htr
    rw [← htr]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by simp [RCLike.inner_apply, mul_comm])
  set c : ℝ := (z ^ 2)⁻¹
  have hdiff_eq : (fun q : ℝ × ℝ ↦ (q.2 - c * q.1) ^ 2) =
      fun q : ℝ × ℝ ↦ q.2 ^ 2 - 2 * c * (q.1 * q.2) + c ^ 2 * q.1 ^ 2 := by
    ext q; ring
  have h12_mul : Integrable (fun q : ℝ × ℝ ↦ 2 * c * (q.1 * q.2)) γ :=
    hq12_int.const_mul (2 * c)
  have hsub_int : Integrable (fun q : ℝ × ℝ ↦ q.2 ^ 2 - 2 * c * (q.1 * q.2)) γ :=
    hq2_int.sub h12_mul
  have h1_mul : Integrable (fun q : ℝ × ℝ ↦ c ^ 2 * q.1 ^ 2) γ :=
    hq1_int.const_mul (c ^ 2)
  have hdiff_int : Integrable (fun q : ℝ × ℝ ↦ (q.2 - c * q.1) ^ 2) γ := by
    rw [hdiff_eq]
    exact hsub_int.add h1_mul
  have hdiff_val : ∫ q : ℝ × ℝ, (q.2 - c * q.1) ^ 2 ∂γ = secondMoment ν - c := by
    rw [hdiff_eq, integral_add hsub_int h1_mul, integral_sub hq2_int h12_mul,
      integral_const_mul, integral_const_mul, hq2_val, hq12_val, hq1_val]
    have hcz : c ^ 2 * z ^ 2 = c := by
      dsimp only [c]
      field_simp [hz]
    linarith
  have hnn : 0 ≤ secondMoment ν - c := by
    rw [← hdiff_val]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hge : 1 ≤ probDualFramePotential (twoPointMeasure w z) ν := by
    rw [hpdfp]
    have hcz : z ^ 2 * c = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hz)
    have hmul := mul_le_mul_of_nonneg_left hnn (sq_nonneg z)
    linarith
  refine ⟨hge, fun heq ↦ ?_⟩
  have hzero : ∫ q : ℝ × ℝ, (q.2 - c * q.1) ^ 2 ∂γ = 0 := by
    rw [hdiff_val]
    have hcz : z ^ 2 * c = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hz)
    have hsm : secondMoment ν = c := by
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
      rw [hpdfp] at heq
      exact mul_left_cancel₀ hz2 (heq.trans hcz.symm)
    linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun q : ℝ × ℝ ↦ sq_nonneg (q.2 - c * q.1)) hdiff_int).mp hzero
  have hae_eq : ∀ᵐ q ∂γ, q.2 = canonicalDualOp (twoPointMeasure w z) q.1 := by
    filter_upwards [hae0] with q hq
    dsimp only [Pi.zero_apply] at hq
    have hsub0 : q.2 - c * q.1 = 0 := sq_eq_zero_iff.mp hq
    rw [canonicalDualOp_eq_smul_one_of_isTight htight]
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
    linarith
  have hT_meas : AEMeasurable (canonicalDualOp (twoPointMeasure w z)) γ.fst :=
    (canonicalDualOp (twoPointMeasure w z)).continuous.measurable.aemeasurable
  have hgraph : γ = TauCeti.graphPlan (canonicalDualOp (twoPointMeasure w z)) γ.fst :=
    TauCeti.eq_graphPlan_of_ae_snd_eq hT_meas hae_eq
  rw [hγ.isCoupling.fst_eq] at hgraph
  have hsnd := congrArg Measure.snd hgraph
  have hcan_meas : AEMeasurable (canonicalDualOp (twoPointMeasure w z)) (twoPointMeasure w z) :=
    (canonicalDualOp (twoPointMeasure w z)).continuous.measurable.aemeasurable
  rw [hγ.isCoupling.snd_eq, TauCeti.snd_graphPlan hcan_meas, ← canonicalDualProbFrame_def] at hsnd
  exact hsnd

/-- On the product of `twoPointMeasure w z` and its canonical dual, $\lvert xy \rvert = 1$
almost everywhere. -/
private theorem ae_abs_mul_eq_one_twoPointMeasure_prod {w z : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    (hz : z ≠ 0) :
    ∀ᵐ q ∂((twoPointMeasure w z).prod (canonicalDualProbFrame (twoPointMeasure w z))),
      |q.1 * q.2| = 1 := by
  rw [canonicalDualProbFrame_twoPointMeasure hw0 hw1 hz]
  have : IsProbabilityMeasure (twoPointMeasure w z) := isProbabilityMeasure_twoPointMeasure hw0 hw1
  have : IsProbabilityMeasure (twoPointMeasure w z⁻¹) :=
    isProbabilityMeasure_twoPointMeasure hw0 hw1
  have hprod := TauCeti.isCoupling_prod (twoPointMeasure w z) (twoPointMeasure w z⁻¹)
  have h1 : ∀ᵐ q ∂((twoPointMeasure w z).prod (twoPointMeasure w z⁻¹)), |q.1| = |z| :=
    hprod.measurePreserving_fst.quasiMeasurePreserving.ae (ae_abs_eq_twoPointMeasure w z)
  have h2 : ∀ᵐ q ∂((twoPointMeasure w z).prod (twoPointMeasure w z⁻¹)), |q.2| = |z⁻¹| :=
    hprod.measurePreserving_snd.quasiMeasurePreserving.ae (ae_abs_eq_twoPointMeasure w z⁻¹)
  filter_upwards [h1, h2] with q hq1 hq2
  rw [abs_mul, hq1, hq2, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hz)]

/-- For any $p \ge 1$ and any probabilistic dual frame $\nu$ of $w\delta_z + (1 - w)\delta_{-z}$
($0 < w < 1$, $z \neq 0$) on $\mathbb{R}$, the extended-nonnegative probabilistic $2p$-dual frame
potential is at least $1$. -/
theorem example_3_2_potentialENN_ge {w z p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hz : z ≠ 0)
    (hp : 1 ≤ p) {ν : Measure ℝ} (hν : IsProbDualFrame (twoPointMeasure w z) ν) :
    1 ≤ probDualFramePotentialENN (2 * p) (twoPointMeasure w z) ν := by
  rcases (isProbDualFrame_iff _ _).mp hν with ⟨γ, hγ⟩
  have hμ_prob : IsProbabilityMeasure (twoPointMeasure w z) :=
    isProbabilityMeasure_twoPointMeasure hw0 hw1
  have hμ_mom : TauCeti.HasFiniteMoment 2 (twoPointMeasure w z) :=
    hasFiniteMoment_twoPointMeasure w z
  have hν_prob : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := hγ.hasFiniteMoment_right
  rw [probDualFramePotentialENN_def]
  by_cases htop :
      ∫⁻ q, ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ (2 * p)) ∂((twoPointMeasure w z).prod ν) = ⊤
  · rw [htop]; exact le_top
  · have hcont : Continuous (fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ (2 * p)) :=
      (continuous_abs.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_snd))).rpow_const fun _ ↦ Or.inr (by linarith)
    have hfin : HasFiniteIntegral (fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ (2 * p))
        ((twoPointMeasure w z).prod ν) := by
      rw [hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      exact lt_top_iff_ne_top.mpr htop
    have hint : Integrable (fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ (2 * p))
        ((twoPointMeasure w z).prod ν) := ⟨hcont.aestronglyMeasurable, hfin⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_sq := integrable_inner_sq_prod hμ_mom hν_mom
    have hint_sub : Integrable (fun q : ℝ × ℝ ↦ p * (⟪q.1, q.2⟫_ℝ ^ 2 - 1))
        ((twoPointMeasure w z).prod ν) :=
      (hint_sq.sub (integrable_const 1)).const_mul p
    have hint_lin : Integrable (fun q : ℝ × ℝ ↦ 1 + p * (⟪q.1, q.2⟫_ℝ ^ 2 - 1))
        ((twoPointMeasure w z).prod ν) :=
      (integrable_const 1).add hint_sub
    have hle := integral_mono hint_lin hint fun q ↦ by
      have hrw : (⟪q.1, q.2⟫_ℝ ^ 2) ^ p = |⟪q.1, q.2⟫_ℝ| ^ (2 * p) := by
        rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      rw [← hrw]
      exact one_add_mul_sub_one_le_rpow hp (sq_nonneg _)
    rw [integral_add (integrable_const 1) hint_sub,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hint_sq (integrable_const 1), integral_const, probReal_univ, one_smul,
      ← probDualFramePotential_eq_integral_prod hμ_mom hν_mom] at hle
    have h2ge := (twoPointMeasure_potential_two_ge_and_eq hw0 hw1 hz hν).1
    nlinarith

/-- For any $p \ge 1$ and any probabilistic dual frame $\nu$ of $w\delta_z + (1 - w)\delta_{-z}$
($0 < w < 1$, $z \neq 0$) on $\mathbb{R}$, the extended-nonnegative probabilistic $2p$-dual frame
potential equals $1$ if and only if $\nu$ is the canonical dual frame
$w\delta_{z^{-1}} + (1 - w)\delta_{-z^{-1}}$. -/
theorem example_3_2_potentialENN_eq_iff {w z p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hz : z ≠ 0)
    (hp : 1 ≤ p) {ν : Measure ℝ} (hν : IsProbDualFrame (twoPointMeasure w z) ν) :
    probDualFramePotentialENN (2 * p) (twoPointMeasure w z) ν = 1 ↔
      ν = canonicalDualProbFrame (twoPointMeasure w z) := by
  rcases (isProbDualFrame_iff _ _).mp hν with ⟨γ, hγ⟩
  have hμ_prob : IsProbabilityMeasure (twoPointMeasure w z) :=
    isProbabilityMeasure_twoPointMeasure hw0 hw1
  have hμ_mom : TauCeti.HasFiniteMoment 2 (twoPointMeasure w z) :=
    hasFiniteMoment_twoPointMeasure w z
  have hν_prob : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hν_mom : TauCeti.HasFiniteMoment 2 ν := hγ.hasFiniteMoment_right
  constructor
  · intro heq
    rw [probDualFramePotentialENN_def] at heq
    have hcont : Continuous (fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ (2 * p)) :=
      (continuous_abs.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_snd))).rpow_const fun _ ↦ Or.inr (by linarith)
    have hfin : HasFiniteIntegral (fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ (2 * p))
        ((twoPointMeasure w z).prod ν) := by
      rw [hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), heq]
      exact ENNReal.one_lt_top
    have hint : Integrable (fun q : ℝ × ℝ ↦ |⟪q.1, q.2⟫_ℝ| ^ (2 * p))
        ((twoPointMeasure w z).prod ν) := ⟨hcont.aestronglyMeasurable, hfin⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_one] at heq
    have hreal : ∫ q, |⟪q.1, q.2⟫_ℝ| ^ (2 * p) ∂((twoPointMeasure w z).prod ν) = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) zero_le_one).mp heq
    have hint_sq := integrable_inner_sq_prod hμ_mom hν_mom
    have hint_sub : Integrable (fun q : ℝ × ℝ ↦ p * (⟪q.1, q.2⟫_ℝ ^ 2 - 1))
        ((twoPointMeasure w z).prod ν) :=
      (hint_sq.sub (integrable_const 1)).const_mul p
    have hint_lin : Integrable (fun q : ℝ × ℝ ↦ 1 + p * (⟪q.1, q.2⟫_ℝ ^ 2 - 1))
        ((twoPointMeasure w z).prod ν) :=
      (integrable_const 1).add hint_sub
    have hle := integral_mono hint_lin hint fun q ↦ by
      have hrw : (⟪q.1, q.2⟫_ℝ ^ 2) ^ p = |⟪q.1, q.2⟫_ℝ| ^ (2 * p) := by
        rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
      rw [← hrw]
      exact one_add_mul_sub_one_le_rpow hp (sq_nonneg _)
    rw [integral_add (integrable_const 1) hint_sub,
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sub hint_sq (integrable_const 1), integral_const, probReal_univ, one_smul,
      ← probDualFramePotential_eq_integral_prod hμ_mom hν_mom, hreal] at hle
    have h2 := twoPointMeasure_potential_two_ge_and_eq hw0 hw1 hz hν
    have hpdfp1 : probDualFramePotential (twoPointMeasure w z) ν = 1 := by nlinarith
    exact h2.2 hpdfp1
  · intro hcan
    rw [hcan, probDualFramePotentialENN_def]
    have hae := ae_abs_mul_eq_one_twoPointMeasure_prod hw0 hw1 hz
    have hcongr :
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ (2 * p))) =ᵐ[(twoPointMeasure w z).prod
          (canonicalDualProbFrame (twoPointMeasure w z))] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hae] with q hq
      have hin : |⟪q.1, q.2⟫_ℝ| = 1 := by simpa [RCLike.inner_apply, mul_comm] using hq
      rw [hin, Real.one_rpow, ENNReal.ofReal_one]
    have : IsProbabilityMeasure (canonicalDualProbFrame (twoPointMeasure w z)) := by
      rw [canonicalDualProbFrame_twoPointMeasure hw0 hw1 hz]
      exact isProbabilityMeasure_twoPointMeasure hw0 hw1
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

/-- For any $p \ge 1$ and any probabilistic dual frame $\nu$ of $w\delta_z + (1 - w)\delta_{-z}$
($0 < w < 1$, $z \neq 0$) on $\mathbb{R}$, the $(\mu \otimes \nu)$-essential supremum of
$\lvert xy \rvert^{2p}$ is at least $1$. -/
theorem example_3_2_essSup_ge {w z p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hz : z ≠ 0)
    (hp : 1 ≤ p) {ν : Measure ℝ} (hν : IsProbDualFrame (twoPointMeasure w z) ν) :
    1 ≤ essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)))
      ((twoPointMeasure w z).prod ν) := by
  rcases (isProbDualFrame_iff _ _).mp hν with ⟨γ, hγ⟩
  have hμ_prob : IsProbabilityMeasure (twoPointMeasure w z) :=
    isProbabilityMeasure_twoPointMeasure hw0 hw1
  have hν_prob : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  have hge := example_3_2_potentialENN_ge hw0 hw1 hz hp hν
  rw [probDualFramePotentialENN_def] at hge
  have hfun : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ (2 * p))) =
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)) := by
    ext q
    simp [RCLike.inner_apply, mul_comm]
  rw [hfun] at hge
  calc
    (1 : ℝ≥0∞) ≤ ∫⁻ q, ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)) ∂((twoPointMeasure w z).prod ν) :=
      hge
    _ ≤ ∫⁻ _ : ℝ × ℝ, essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)))
          ((twoPointMeasure w z).prod ν) ∂((twoPointMeasure w z).prod ν) :=
      lintegral_mono_ae (ENNReal.ae_le_essSup _)
    _ = essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)))
          ((twoPointMeasure w z).prod ν) := by
      rw [lintegral_const, measure_univ, mul_one]

/-- For any $p \ge 1$ and any probabilistic dual frame $\nu$ of $w\delta_z + (1 - w)\delta_{-z}$
($0 < w < 1$, $z \neq 0$) on $\mathbb{R}$, the $(\mu \otimes \nu)$-essential supremum of
$\lvert xy \rvert^{2p}$ equals $1$ if and only if $\nu$ is the canonical dual frame. -/
theorem example_3_2_essSup_eq_iff {w z p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hz : z ≠ 0)
    (hp : 1 ≤ p) {ν : Measure ℝ} (hν : IsProbDualFrame (twoPointMeasure w z) ν) :
    essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)))
        ((twoPointMeasure w z).prod ν) = 1 ↔
      ν = canonicalDualProbFrame (twoPointMeasure w z) := by
  rcases (isProbDualFrame_iff _ _).mp hν with ⟨γ, hγ⟩
  have hμ_prob : IsProbabilityMeasure (twoPointMeasure w z) :=
    isProbabilityMeasure_twoPointMeasure hw0 hw1
  have hν_prob : IsProbabilityMeasure ν := hγ.isProbabilityMeasure_right
  constructor
  · intro heq
    have hge := example_3_2_potentialENN_ge hw0 hw1 hz hp hν
    have hfun : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ (2 * p))) =
        fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)) := by
      ext q
      simp [RCLike.inner_apply, mul_comm]
    have hle : probDualFramePotentialENN (2 * p) (twoPointMeasure w z) ν ≤ 1 := by
      rw [probDualFramePotentialENN_def, hfun, ← heq]
      calc
        ∫⁻ q, ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)) ∂((twoPointMeasure w z).prod ν)
            ≤ ∫⁻ _ : ℝ × ℝ, essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)))
                ((twoPointMeasure w z).prod ν) ∂((twoPointMeasure w z).prod ν) :=
          lintegral_mono_ae (ENNReal.ae_le_essSup _)
        _ = essSup (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)))
              ((twoPointMeasure w z).prod ν) := by
          rw [lintegral_const, measure_univ, mul_one]
    exact (example_3_2_potentialENN_eq_iff hw0 hw1 hz hp hν).mp (le_antisymm hle hge)
  · intro hcan
    rw [hcan]
    have hae := ae_abs_mul_eq_one_twoPointMeasure_prod hw0 hw1 hz
    have hcongr :
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p))) =ᵐ[(twoPointMeasure w z).prod
          (canonicalDualProbFrame (twoPointMeasure w z))] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hae] with q hq
      rw [hq, Real.one_rpow, ENNReal.ofReal_one]
    have : IsProbabilityMeasure (canonicalDualProbFrame (twoPointMeasure w z)) := by
      rw [canonicalDualProbFrame_twoPointMeasure hw0 hw1 hz]
      exact isProbabilityMeasure_twoPointMeasure hw0 hw1
    rw [essSup_congr_ae hcongr, essSup_const']

/-- Bochner-integral lower bound for the probabilistic $2p$-dual frame potential of
$w\delta_z + (1 - w)\delta_{-z}$ ($0 < w < 1$, $z \neq 0$) when $p \ge 1$ and the integrand is
integrable. -/
theorem example_3_2_potential_ge {w z p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hz : z ≠ 0)
    (hp : 1 ≤ p) {ν : Measure ℝ} (hν : IsProbDualFrame (twoPointMeasure w z) ν)
    (hint : Integrable (fun q : ℝ × ℝ ↦ |q.1 * q.2| ^ (2 * p)) ((twoPointMeasure w z).prod ν)) :
    1 ≤ ∫ q, |q.1 * q.2| ^ (2 * p) ∂((twoPointMeasure w z).prod ν) := by
  have hge := example_3_2_potentialENN_ge hw0 hw1 hz hp hν
  have hfun : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ (2 * p))) =
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)) := by
    ext q
    simp [RCLike.inner_apply, mul_comm]
  rw [probDualFramePotentialENN_def, hfun, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_one] at hge
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).mp hge

/-- Bochner-integral equality characterization for the probabilistic $2p$-dual frame potential of
$w\delta_z + (1 - w)\delta_{-z}$ ($0 < w < 1$, $z \neq 0$) when $p \ge 1$ and the integrand is
integrable. -/
theorem example_3_2_potential_eq_iff {w z p : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (hz : z ≠ 0)
    (hp : 1 ≤ p) {ν : Measure ℝ} (hν : IsProbDualFrame (twoPointMeasure w z) ν)
    (hint : Integrable (fun q : ℝ × ℝ ↦ |q.1 * q.2| ^ (2 * p)) ((twoPointMeasure w z).prod ν)) :
    ∫ q, |q.1 * q.2| ^ (2 * p) ∂((twoPointMeasure w z).prod ν) = 1 ↔
      ν = canonicalDualProbFrame (twoPointMeasure w z) := by
  have hfun : (fun q : ℝ × ℝ ↦ ENNReal.ofReal (|⟪q.1, q.2⟫_ℝ| ^ (2 * p))) =
      fun q : ℝ × ℝ ↦ ENNReal.ofReal (|q.1 * q.2| ^ (2 * p)) := by
    ext q
    simp [RCLike.inner_apply, mul_comm]
  have heq_enn : probDualFramePotentialENN (2 * p) (twoPointMeasure w z) ν =
      ENNReal.ofReal (∫ q, |q.1 * q.2| ^ (2 * p) ∂((twoPointMeasure w z).prod ν)) := by
    rw [probDualFramePotentialENN_def, hfun, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  rw [← example_3_2_potentialENN_eq_iff hw0 hw1 hz hp hν, heq_enn, ← ENNReal.ofReal_one,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      zero_le_one]

end ExampleTwoPoint

section WassersteinHyperplane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Extended-nonnegative $p$-Wasserstein identity for orthogonal projection onto the hyperplane
$x^\perp$ of a unit vector $x$: $W_p^p(\mu, (\pi_{x^\perp})_\# \mu) =
\int_E \lvert \langle x, y \rangle \rvert^p \, d\mu(y)$. -/
theorem wassersteinEDist_rpow_hyperplaneProj_eq_lintegral {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (μ : Measure E) {x : E} (hx : ‖x‖ = 1) :
    TauCeti.wassersteinEDist p μ (μ.map (hyperplaneProj x)) ^ p.toReal =
      ∫⁻ y, ENNReal.ofReal (|⟪x, y⟫_ℝ| ^ p.toReal) ∂μ := by
  apply le_antisymm
  · have hT : AEMeasurable (hyperplaneProj x) μ :=
      (hyperplaneProj x).continuous.measurable.aemeasurable
    have hγ := TauCeti.isCoupling_graphPlan_map hT
    calc
      TauCeti.wassersteinEDist p μ (μ.map (hyperplaneProj x)) ^ p.toReal
          ≤ ∫⁻ q, edist q.1 q.2 ^ p.toReal ∂(TauCeti.graphPlan (hyperplaneProj x) μ) :=
        TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp hγ
      _ = ∫⁻ y, edist y (hyperplaneProj x y) ^ p.toReal ∂μ :=
        TauCeti.lintegral_graphPlan hT (measurable_edist.pow_const p.toReal).aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (|⟪x, y⟫_ℝ| ^ p.toReal) ∂μ := by
        refine lintegral_congr fun y ↦ ?_
        rw [edist_dist, dist_eq_norm, norm_sub_hyperplaneProj_of_norm_eq_one hx,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) ENNReal.toReal_nonneg]
  · rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp,
      TauCeti.transportCost_def]
    refine le_iInf₂ fun γ hγ ↦ ?_
    have hS_meas : MeasurableSet {z : E | ⟪x, z⟫_ℝ = 0} :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    have hae_map : ∀ᵐ z ∂(μ.map (hyperplaneProj x)), ⟪x, z⟫_ℝ = 0 := by
      rw [ae_iff]
      change (μ.map (hyperplaneProj x)) {z : E | ⟪x, z⟫_ℝ = 0}ᶜ = 0
      rw [Measure.map_apply (hyperplaneProj x).continuous.measurable hS_meas.compl]
      have hempty : (hyperplaneProj x) ⁻¹' {z : E | ⟪x, z⟫_ℝ = 0}ᶜ = ∅ := by
        ext y
        simp [inner_hyperplaneProj_eq_zero]
      rw [hempty, measure_empty]
    have hae_γ : ∀ᵐ q ∂γ, ⟪x, q.2⟫_ℝ = 0 :=
      hγ.measurePreserving_snd.quasiMeasurePreserving.ae hae_map
    have hmeas_lhs : AEMeasurable (fun y : E ↦ ENNReal.ofReal (|⟪x, y⟫_ℝ| ^ p.toReal)) μ :=
      ((continuous_abs.comp (continuous_const.inner continuous_id)).rpow_const
        fun _ ↦ Or.inr ENNReal.toReal_nonneg).measurable.ennreal_ofReal.aemeasurable
    calc
      ∫⁻ y, ENNReal.ofReal (|⟪x, y⟫_ℝ| ^ p.toReal) ∂μ
          = ∫⁻ q, ENNReal.ofReal (|⟪x, q.1⟫_ℝ| ^ p.toReal) ∂γ :=
        (hγ.lintegral_comp_fst hmeas_lhs).symm
      _ ≤ ∫⁻ q, edist q.1 q.2 ^ p.toReal ∂γ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae_γ] with q hq
        have hcs : |⟪x, q.1⟫_ℝ| ≤ dist q.1 q.2 := by
          have hsub : ⟪x, q.1⟫_ℝ = ⟪x, q.1 - q.2⟫_ℝ := by
            rw [inner_sub_right, hq, sub_zero]
          rw [hsub, dist_eq_norm]
          calc
            |⟪x, q.1 - q.2⟫_ℝ| ≤ ‖x‖ * ‖q.1 - q.2‖ := abs_real_inner_le_norm x (q.1 - q.2)
            _ = ‖q.1 - q.2‖ := by rw [hx, one_mul]
        rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (abs_nonneg _) hcs ENNReal.toReal_nonneg)

/-- Integrability of `y ↦ |⟪x, y⟫_ℝ| ^ p.toReal` for any unit vector $x$ under finite $p$-th
moment ($1 \le p < \infty$). -/
theorem integrable_abs_inner_rpow_of_hasFiniteMoment {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ) {x : E}
    (hx : ‖x‖ = 1) :
    Integrable (fun y : E ↦ |⟪x, y⟫_ℝ| ^ p.toReal) μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hint_norm : Integrable (fun y : E ↦ ‖y‖ ^ p.toReal) μ :=
    hμ.memLp_id.integrable_norm_rpow hp0 hp
  have hcont : Continuous (fun y : E ↦ |⟪x, y⟫_ℝ| ^ p.toReal) :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).rpow_const
      fun _ ↦ Or.inr ENNReal.toReal_nonneg
  refine hint_norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hcs : |⟪x, y⟫_ℝ| ≤ ‖y‖ := by
    simpa [hx] using abs_real_inner_le_norm x y
  exact Real.rpow_le_rpow (abs_nonneg _) hcs ENNReal.toReal_nonneg

/-- Real-valued $p$-Wasserstein identity for orthogonal projection onto the hyperplane $x^\perp$
of a unit vector $x$ under finite $p$-th moment with $1 \le p < \infty$. -/
theorem wassersteinEDist_rpow_hyperplaneProj_toReal_eq_integral {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {μ : Measure E} [IsFiniteMeasure μ] (hμ : TauCeti.HasFiniteMoment p μ)
    {x : E} (hx : ‖x‖ = 1) :
    (TauCeti.wassersteinEDist p μ (μ.map (hyperplaneProj x)) ^ p.toReal).toReal =
      ∫ y, |⟪x, y⟫_ℝ| ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hint := integrable_abs_inner_rpow_of_hasFiniteMoment hp1 hp hμ hx
  rw [wassersteinEDist_rpow_hyperplaneProj_eq_lintegral hp0 hp μ hx,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

/-- Extended-nonnegative Wasserstein representation of the probabilistic $p$-dual frame potential
when $\mu$ is supported on the unit sphere $\mathbb{S}^{n-1}$. -/
theorem probDualFramePotentialENN_eq_lintegral_wassersteinEDist_rpow {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {μ ν : Measure E} [IsProbabilityMeasure ν]
    (hμ_sphere : ∀ᵐ x ∂μ, ‖x‖ = 1) :
    probDualFramePotentialENN p.toReal μ ν =
      ∫⁻ x, TauCeti.wassersteinEDist p ν (ν.map (hyperplaneProj x)) ^ p.toReal ∂μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rw [probDualFramePotentialENN_def]
  have hmeas : Measurable (fun z : E × E ↦ ENNReal.ofReal (|⟪z.1, z.2⟫_ℝ| ^ p.toReal)) :=
    ((continuous_abs.comp (continuous_inner.comp
      (continuous_fst.prodMk continuous_snd))).rpow_const
      fun _ ↦ Or.inr ENNReal.toReal_nonneg).measurable.ennreal_ofReal
  rw [lintegral_prod _ hmeas.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ_sphere] with x hx
  exact (wassersteinEDist_rpow_hyperplaneProj_eq_lintegral hp0 hp ν hx).symm

/-- Integrability of the outer integral `x ↦ ∫ y, |⟪x, y⟫_ℝ| ^ p.toReal ∂ν` for a finite measure
$\mu$ supported on the unit sphere and a finite measure $\nu$ with finite $p$-th moment. -/
theorem integrable_integral_abs_inner_rpow_of_sphere {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν : TauCeti.HasFiniteMoment p ν)
    (hμ_sphere : ∀ᵐ x ∂μ, ‖x‖ = 1) :
    Integrable (fun x : E ↦ ∫ y, |⟪x, y⟫_ℝ| ^ p.toReal ∂ν) μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hμ_mom : TauCeti.HasFiniteMoment p μ := by
    refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E)
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)) ?_
    filter_upwards [hμ_sphere] with x hx
    simp [Metric.mem_closedBall, dist_zero_right, hx]
  have hμ_norm : Integrable (fun x : E ↦ ‖x‖ ^ p.toReal) μ :=
    hμ_mom.memLp_id.integrable_norm_rpow hp0 hp
  have hν_norm : Integrable (fun y : E ↦ ‖y‖ ^ p.toReal) ν :=
    hν.memLp_id.integrable_norm_rpow hp0 hp
  have hprod : Integrable (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p.toReal) (μ.prod ν) := by
    have hcont : Continuous (fun z : E × E ↦ |⟪z.1, z.2⟫_ℝ| ^ p.toReal) :=
      (continuous_abs.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_snd))).rpow_const fun _ ↦ Or.inr ENNReal.toReal_nonneg
    refine (hμ_norm.mul_prod hν_norm).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.mul_rpow (norm_nonneg z.1) (norm_nonneg z.2)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm z.1 z.2) ENNReal.toReal_nonneg
  exact hprod.integral_prod_left

/-- Integrability of `x ↦ (W_p^p(ν, (π_{x^⊥})_# ν)).toReal` for a finite measure $\mu$ supported
on the unit sphere and a finite measure $\nu$ with finite $p$-th moment. -/
theorem integrable_wassersteinEDist_rpow_hyperplaneProj_of_sphere {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment p ν) (hμ_sphere : ∀ᵐ x ∂μ, ‖x‖ = 1) :
    Integrable
      (fun x : E ↦ (TauCeti.wassersteinEDist p ν (ν.map (hyperplaneProj x)) ^ p.toReal).toReal)
      μ := by
  refine (integrable_integral_abs_inner_rpow_of_sphere hp1 hp hν hμ_sphere).congr ?_
  filter_upwards [hμ_sphere] with x hx
  exact (wassersteinEDist_rpow_hyperplaneProj_toReal_eq_integral hp1 hp hν hx).symm

/-- Bochner-integral Wasserstein representation of the probabilistic $p$-dual frame potential
when $\mu$ is supported on the unit sphere and $\nu$ has finite $p$-th moment. -/
theorem probDualFramePotential_rpow_eq_integral_wassersteinEDist_rpow {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment p ν) (hμ_sphere : ∀ᵐ x ∂μ, ‖x‖ = 1) :
    ∫ x, ∫ y, |⟪x, y⟫_ℝ| ^ p.toReal ∂ν ∂μ =
      ∫ x, (TauCeti.wassersteinEDist p ν (ν.map (hyperplaneProj x)) ^ p.toReal).toReal ∂μ := by
  have hint1 := integrable_integral_abs_inner_rpow_of_sphere hp1 hp hν hμ_sphere
  have hint2 := integrable_wassersteinEDist_rpow_hyperplaneProj_of_sphere hp1 hp hν hμ_sphere
  rw [← sub_eq_zero, ← integral_sub hint1 hint2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hμ_sphere] with x hx
  simp [wassersteinEDist_rpow_hyperplaneProj_toReal_eq_integral hp1 hp hν hx]

/-- Bochner-integral Wasserstein representation of the probabilistic $p$-frame potential for a
probability measure $\mu$ supported on the unit sphere. -/
theorem probFramePotential_rpow_eq_integral_wassersteinEDist_rpow {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hp : p ≠ ∞) {μ : Measure E} [IsProbabilityMeasure μ] (hμ_sphere : ∀ᵐ x ∂μ, ‖x‖ = 1) :
    ∫ x, ∫ y, |⟪x, y⟫_ℝ| ^ p.toReal ∂μ ∂μ =
      ∫ x, (TauCeti.wassersteinEDist p μ (μ.map (hyperplaneProj x)) ^ p.toReal).toReal ∂μ := by
  have hμ_mom : TauCeti.HasFiniteMoment p μ := by
    refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : E)
      (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)) ?_
    filter_upwards [hμ_sphere] with x hx
    simp [Metric.mem_closedBall, dist_zero_right, hx]
  exact probDualFramePotential_rpow_eq_integral_wassersteinEDist_rpow hp1 hp hμ_mom hμ_sphere

end WassersteinHyperplane

section NonVacuity

/-- Non-vacuity witness on the two-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`:
there exists a non-tight probabilistic frame $\mu$ with distinct optimal frame bounds
$0 < A < B$ and a pushforward-type probabilistic dual frame $T_\# \mu$ distinct from the
canonical dual frame $(S_\mu^{-1})_\# \mu$. -/
theorem exists_nonTight_probFrame_and_nonCanonical_pushforwardDual_fin2 :
    let E := EuclideanSpace ℝ (Fin 2)
    2 ≤ Module.finrank ℝ E ∧
      ∃ (A B : ℝ) (μ : Measure E) (T : E → E),
        0 < A ∧ A < B ∧
        HasProbFrameBounds A B μ ∧
        IsOptimalProbFrameBounds A B μ ∧
        (¬ ∃ C : ℝ, IsTightProbFrame C μ) ∧
        IsPushforwardProbDualFrame μ T ∧
        IsProbDualFrame μ (μ.map T) ∧
        μ.map T ≠ canonicalDualProbFrame μ := by
  intro E
  refine ⟨by simp [E], (2 : ℝ) / 3, (4 : ℝ) / 3, ?_⟩
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let v : Fin 3 → E := ![e₀, -e₀, (2 : ℝ) • e₁]
  let μ : Measure E := uniformProbMeasure v
  let T : E → E := fun x ↦
    if x = e₀ then (3 : ℝ) • e₀
    else if x = (2 : ℝ) • e₁ then ((3 : ℝ) / 2) • e₁
    else 0
  have he0_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he0_1 : e₀.ofLp 1 = 0 := by simp [e₀]
  have he1_0 : e₁.ofLp 0 = 0 := by simp [e₁]
  have he1_1 : e₁.ofLp 1 = 1 := by simp [e₁]
  have he0_ne_neg : -e₀ ≠ e₀ := by
    intro h
    have h0 := congrArg (fun x : E ↦ x.ofLp 0) h
    rw [PiLp.neg_apply, he0_0] at h0
    linarith
  have he1_ne_e0 : (2 : ℝ) • e₁ ≠ e₀ := by
    intro h
    have h0 := congrArg (fun x : E ↦ x.ofLp 0) h
    rw [PiLp.smul_apply, smul_eq_mul, he1_0, he0_0] at h0
    norm_num at h0
  have hneg_ne_e1 : -e₀ ≠ (2 : ℝ) • e₁ := by
    intro h
    have h0 := congrArg (fun x : E ↦ x.ofLp 0) h
    rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, he0_0, he1_0] at h0
    norm_num at h0
  have hnorm_sq : ∀ x : E, ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have he0_norm : ‖e₀‖ = 1 := by
    have hsq := hnorm_sq e₀
    rw [he0_0, he0_1] at hsq
    nlinarith [norm_nonneg e₀]
  have he1_norm : ‖e₁‖ = 1 := by
    have hsq := hnorm_sq e₁
    rw [he1_0, he1_1] at hsq
    nlinarith [norm_nonneg e₁]
  have hinner_e0 : ∀ x : E, ⟪x, e₀⟫_ℝ = x.ofLp 0 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, he0_0, he0_1]
  have hinner_e1 : ∀ x : E, ⟪x, e₁⟫_ℝ = x.ofLp 1 := fun x ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [RCLike.inner_apply, he1_0, he1_1]
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformProbMeasure v
  have hμ_mom : TauCeti.HasFiniteMoment 2 μ := by
    dsimp only [μ]
    rw [uniformProbMeasure_def]
    exact hasFiniteMoment_finiteProbMeasure 2 v _
  have hint_μ : ∀ x : E,
      ∫ y, ⟪x, y⟫_ℝ ^ 2 ∂μ = (2 : ℝ) / 3 * x.ofLp 0 ^ 2 + (4 : ℝ) / 3 * x.ofLp 1 ^ 2 := by
    intro x
    rw [integral_uniformProbMeasure, Fintype.card_fin, Fin.sum_univ_three]
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [inner_neg_right, inner_smul_right, hinner_e0, hinner_e1, smul_eq_mul]
    ring
  have hbounds : HasProbFrameBounds ((2 : ℝ) / 3) ((4 : ℝ) / 3) μ := by
    rw [hasProbFrameBounds_iff]
    refine ⟨hμ_prob, hμ_mom, by norm_num, by norm_num, fun x ↦ ?_⟩
    rw [hint_μ x, hnorm_sq x]
    constructor <;> nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hopt : IsOptimalProbFrameBounds ((2 : ℝ) / 3) ((4 : ℝ) / 3) μ := by
    rw [isOptimalProbFrameBounds_iff]
    refine ⟨hbounds, fun A' B' hAB' ↦ ?_⟩
    have h0 := hAB'.lower_bound e₀
    have h1 := hAB'.upper_bound e₁
    rw [hint_μ e₀, he0_norm, he0_0, he0_1] at h0
    rw [hint_μ e₁, he1_norm, he1_0, he1_1] at h1
    constructor <;> linarith
  have hnot_tight : ¬ ∃ C : ℝ, IsTightProbFrame C μ := by
    rw [isOptimalProbFrameBounds_tight_iff_eq hopt]
    norm_num
  have hT_meas : Measurable T :=
    Measurable.ite (measurableSet_singleton e₀) measurable_const
      (Measurable.ite (measurableSet_singleton ((2 : ℝ) • e₁)) measurable_const measurable_const)
  have hT_map : μ.map T = uniformProbMeasure (T ∘ v) :=
    map_uniformProbMeasure v hT_meas
  have hT_mom : TauCeti.HasFiniteMoment 2 (μ.map T) := by
    rw [hT_map, uniformProbMeasure_def]
    exact hasFiniteMoment_finiteProbMeasure 2 (T ∘ v) _
  have hTv0 : T (v 0) = (3 : ℝ) • e₀ := by
    simp [v, T]
  have hTv1 : T (v 1) = 0 := by
    simp [v, T, he0_ne_neg, hneg_ne_e1]
  have hTv2 : T (v 2) = ((3 : ℝ) / 2) • e₁ := by
    simp [v, T, he1_ne_e0]
  have hpush : IsPushforwardProbDualFrame μ T := by
    rw [isPushforwardProbDualFrame_iff]
    refine ⟨hbounds.isProbFrame, hT_meas, hT_mom, ?_⟩
    rw [integral_uniformProbMeasure, Fintype.card_fin, Fin.sum_univ_three]
    rw [hTv0, hTv1, hTv2]
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ext f i
    have h1 : ⟪e₀, f⟫_ℝ = f.ofLp 0 := by rw [real_inner_comm, hinner_e0]
    have h2 : ⟪e₁, f⟫_ℝ = f.ofLp 1 := by rw [real_inner_comm, hinner_e1]
    simp only [smul_apply, add_apply, crossRankOneOp_apply, one_apply_eq_self, inner_zero_left,
      zero_smul, add_zero, inner_smul_left, RCLike.conj_to_real, h1, h2]
    match i with
    | 0 => simp [E, he0_0, he1_0]
    | 1 =>
      simp [E, he0_1, he1_1]
      ring
  have hne_can : μ.map T ≠ canonicalDualProbFrame μ := by
    intro heq
    have h0 := congrArg (fun ρ : Measure E ↦ ρ ({0} : Set E)) heq
    have hcan0 : canonicalDualProbFrame μ ({0} : Set E) = 0 := by
      rw [canonicalDualProbFrame_def,
        Measure.map_apply (canonicalDualOp μ).continuous.measurable (measurableSet_singleton 0)]
      have hpre : (canonicalDualOp μ) ⁻¹' ({0} : Set E) = {0} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hx
          have hinv := probFrameOp_canonicalDualOp_apply hbounds.isProbFrame x
          rw [hx, map_zero] at hinv
          exact hinv.symm
        · rintro rfl; exact map_zero _
      rw [hpre]
      have hv0 : v 0 ≠ 0 := by
        intro h
        have := congrArg (fun y : E ↦ y.ofLp 0) h
        simp [v, he0_0] at this
      have hv1 : v 1 ≠ 0 := by
        intro h
        have := congrArg (fun y : E ↦ y.ofLp 0) h
        rw [show (v 1).ofLp 0 = (-e₀).ofLp 0 from rfl, PiLp.neg_apply, he0_0] at this
        simp at this
      have hv2 : v 2 ≠ 0 := by
        intro h
        have := congrArg (fun y : E ↦ y.ofLp 1) h
        rw [show (v 2).ofLp 1 = ((2 : ℝ) • e₁).ofLp 1 from rfl, PiLp.smul_apply, smul_eq_mul,
          he1_1] at this
        simp at this
      dsimp only [μ]
      rw [uniformProbMeasure_def, finiteProbMeasure_apply _ _ (measurableSet_singleton 0)]
      rw [Fin.sum_univ_three]
      simp [hv0, hv1, hv2]
    have hmap0 : (μ.map T) ({0} : Set E) ≠ 0 := by
      rw [hT_map, uniformProbMeasure_def, finiteProbMeasure_apply _ _ (measurableSet_singleton 0)]
      rw [Fin.sum_univ_three]
      simp only [Function.comp_apply, hTv1, Set.indicator_of_mem (Set.mem_singleton (0 : E)),
        Fintype.card_fin, Nat.cast_ofNat, Pi.one_apply, mul_one]
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((3 : ℝ)⁻¹) :=
        ENNReal.ofReal_pos.mpr (by norm_num)
      have hle1 : ENNReal.ofReal ((3 : ℝ)⁻¹) ≤
          ENNReal.ofReal ((3 : ℝ)⁻¹) * ({0} : Set E).indicator 1 (T (v 0)) +
            ENNReal.ofReal ((3 : ℝ)⁻¹) := le_add_self
      have hle2 : ENNReal.ofReal ((3 : ℝ)⁻¹) ≤
          ENNReal.ofReal ((3 : ℝ)⁻¹) * ({0} : Set E).indicator 1 (T (v 0)) +
            ENNReal.ofReal ((3 : ℝ)⁻¹) +
            ENNReal.ofReal ((3 : ℝ)⁻¹) * ({0} : Set E).indicator 1 (T (v 2)) :=
        hle1.trans le_self_add
      exact ne_of_gt (lt_of_lt_of_le hpos hle2)
    exact hmap0 (h0.trans hcan0)
  exact ⟨μ, T, by norm_num, by norm_num, hbounds, hopt, hnot_tight, hpush,
    hpush.isProbDualFrame, hne_can⟩

end NonVacuity

end Papers.arxiv_2502_17760
