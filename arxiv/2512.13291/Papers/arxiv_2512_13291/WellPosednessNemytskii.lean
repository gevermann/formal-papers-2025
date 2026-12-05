module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Junquera, "A non-local quenching
   system with coupled and uncoupled singular absorption terms", arXiv:2512.13291,
   https://arxiv.org/abs/2512.13291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13291.Solutions
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Smooth Nemytskii Power Operators and Banach ODE Vector Field

Fréchet differentiability and real-analytic ($C^\omega$) regularity of real-power Nemytskii
operators on the positive cone of $C(\overline{\Omega}, \mathbb{R})$, smoothness and local
Lipschitz bounds on positive boxes for the Banach-space vector field of system (1.1), and
equivalence between pointwise classical solutions and Banach-space ODE trajectories.

## Main declarations

* `Papers.arxiv_2512_13291.posContinuousCone`, `Papers.arxiv_2512_13291.posPairCone`:
  open cones of strictly positive functions and pairs in $C(\overline{\Omega}, \mathbb{R})$.
* `Papers.arxiv_2512_13291.rpowC`, `Papers.arxiv_2512_13291.hasFDerivAt_rpowC`,
  `Papers.arxiv_2512_13291.contDiffOn_rpowC`: real-power Nemytskii operator $f \mapsto f^r$
  and its Fréchet and real-analytic calculus on `posContinuousCone Ω`.
* `Papers.arxiv_2512_13291.afjSystemField`, `Papers.arxiv_2512_13291.contDiffOn_afjSystemField`:
  Banach-space right-hand side of system (1.1) and its regularity on `posPairCone Ω`.
* `Papers.arxiv_2512_13291.isClassicalSolution_of_hasDerivWithinAt_timeInterval`,
  `Papers.arxiv_2512_13291.hasDerivWithinAt_of_isClassicalSolution`: equivalence between
  Banach-space ODE trajectories on $[0, T)$ and pointwise classical solutions
  (`IsClassicalSolution`).
* `Papers.arxiv_2512_13291.posBox`, `Papers.arxiv_2512_13291.norm_afjSystemField_le_on_posBox`,
  `Papers.arxiv_2512_13291.lipschitzOnWith_afjSystemField_posBox`,
  `Papers.arxiv_2512_13291.locallyLipschitzOn_afjSystemField`: uniform norm and Lipschitz
  bounds on closed positive boxes $[m, M]^2 \subset C(\overline{\Omega}, \mathbb{R})^2$ and
  local Lipschitz continuity on `posPairCone Ω`.

## Source correspondence

* `quenching_system_with_extra_terms_251021.tex` (arXiv:2512.13291):
  Section 1 (system (1.1), Definition 1.1, and local well-posedness in $C(\overline{\Omega})$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2512_13291

/-! ### Positive Cones in $C(\overline{\Omega}, \mathbb{R})$ -/

section PositiveCones

/-- The open cone of strictly positive continuous functions on $\overline{\Omega}$. -/
@[expose] def posContinuousCone {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    Set C(closure Ω, ℝ) :=
  {f | ∀ x : closure Ω, 0 < f x}

theorem posContinuousCone_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    posContinuousCone Ω = {f | ∀ x : closure Ω, 0 < f x} := rfl

@[simp, grind =]
theorem mem_posContinuousCone_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f : C(closure Ω, ℝ)} :
    f ∈ posContinuousCone Ω ↔ ∀ x : closure Ω, 0 < f x := Iff.rfl

theorem isOpen_posContinuousCone {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : IsOpen (posContinuousCone Ω) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rw [Metric.isOpen_iff]
  intro f hf
  refine ⟨spatialMin f, spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded f hf, fun g hg x ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hg
  have hle : f x - g x ≤ ‖g - f‖ := by
    rw [norm_sub_rev]
    simpa [ContinuousMap.sub_apply] using ContinuousMap.apply_le_norm (f - g) x
  linarith [spatialMin_le hΩ.isBounded f x]

/-- The open cone of componentwise strictly positive pairs in
$C(\overline{\Omega}, \mathbb{R}) \times C(\overline{\Omega}, \mathbb{R})$. -/
@[expose] def posPairCone {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    Set (C(closure Ω, ℝ) × C(closure Ω, ℝ)) :=
  {w | ∀ x : closure Ω, 0 < w.1 x ∧ 0 < w.2 x}

theorem posPairCone_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) :
    posPairCone Ω = {w | ∀ x : closure Ω, 0 < w.1 x ∧ 0 < w.2 x} := rfl

@[simp, grind =]
theorem mem_posPairCone_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {w : C(closure Ω, ℝ) × C(closure Ω, ℝ)} :
    w ∈ posPairCone Ω ↔ ∀ x : closure Ω, 0 < w.1 x ∧ 0 < w.2 x := Iff.rfl

theorem isOpen_posPairCone {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) : IsOpen (posPairCone Ω) := by
  have heq : posPairCone Ω = posContinuousCone Ω ×ˢ posContinuousCone Ω := by
    ext w
    simp [forall_and]
  rw [heq]
  exact (isOpen_posContinuousCone hΩ).prod (isOpen_posContinuousCone hΩ)

end PositiveCones

/-! ### Real-Power Nemytskii Operators on `posContinuousCone` -/

section PowerNemytskii

/-- Pointwise real-power Nemytskii operator $f \mapsto f^r$ on $C(\overline{\Omega}, \mathbb{R})$,
extended by $0$ outside `posContinuousCone Ω`. -/
def rpowC {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (r : ℝ)
    (f : C(closure Ω, ℝ)) : C(closure Ω, ℝ) := by
  classical
  exact if h : ∀ x : closure Ω, 0 < f x then
    ⟨fun x ↦ (f x) ^ r,
      Continuous.rpow f.continuous continuous_const fun x ↦ Or.inl (h x).ne'⟩
  else 0

@[simp]
theorem rpowC_apply {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (r : ℝ)
    {f : C(closure Ω, ℝ)} (hf : f ∈ posContinuousCone Ω) (x : closure Ω) :
    rpowC r f x = (f x) ^ r := by
  classical
  have h : ∀ y : closure Ω, 0 < f y := hf
  simp [rpowC, h]

private theorem rpow_sub_linear_bound {m M r a b ε : ℝ} (hm : 0 < m)
    (ha : a ∈ Set.Icc m M) (hb : b ∈ Set.Icc m M)
    (hderiv : ∀ ξ ∈ Set.uIcc a b, |r * ξ ^ (r - 1) - r * a ^ (r - 1)| ≤ ε) :
    |b ^ r - a ^ r - r * a ^ (r - 1) * (b - a)| ≤ ε * |b - a| := by
  have hsub : Set.uIcc a b ⊆ Set.Icc m M := Set.uIcc_subset_Icc ha hb
  have hhas : ∀ ξ ∈ Set.uIcc a b,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ r - (r * a ^ (r - 1)) * t)
        (r * ξ ^ (r - 1) - r * a ^ (r - 1)) (Set.uIcc a b) ξ := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hm (hsub hξ).1
    have hd1 := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hξ_pos.ne')).hasDerivWithinAt
      (s := Set.uIcc a b)
    have hd2 : HasDerivWithinAt (fun t : ℝ ↦ (r * a ^ (r - 1)) * t)
        (r * a ^ (r - 1)) (Set.uIcc a b) ξ := by
      simpa [mul_one] using
        ((hasDerivAt_id ξ).const_mul (r * a ^ (r - 1))).hasDerivWithinAt (s := Set.uIcc a b)
    exact hd1.sub hd2
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f := fun t : ℝ ↦ t ^ r - (r * a ^ (r - 1)) * t)
    (f' := fun ξ ↦ r * ξ ^ (r - 1) - r * a ^ (r - 1))
    hhas (fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hderiv ξ hξ)
    (convex_uIcc a b) Set.left_mem_uIcc Set.right_mem_uIcc
  have hring : (b ^ r - r * a ^ (r - 1) * b) - (a ^ r - r * a ^ (r - 1) * a) =
      b ^ r - a ^ r - r * a ^ (r - 1) * (b - a) := by ring
  simpa [Real.norm_eq_abs, hring] using hmvt

/-- Fréchet derivative of $f \mapsto f^r$ at $f_0 \in \mathrm{posContinuousCone}(\Omega)$ is
multiplication by $r f_0^{r-1}$. -/
theorem hasFDerivAt_rpowC {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (r : ℝ) {f₀ : C(closure Ω, ℝ)}
    (hf₀ : f₀ ∈ posContinuousCone Ω) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    HasFDerivAt (rpowC r)
      (ContinuousLinearMap.mul ℝ C(closure Ω, ℝ) (r • rpowC (r - 1) f₀)) f₀ := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hm₀ : 0 < spatialMin f₀ := spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded f₀ hf₀
  let m : ℝ := spatialMin f₀ / 2
  let M : ℝ := ‖f₀‖ + spatialMin f₀ / 2
  have hm : 0 < m := half_pos hm₀
  have hcont_g : ContinuousOn (fun t : ℝ ↦ r * t ^ (r - 1)) (Set.Icc m M) :=
    continuousOn_const.mul (ContinuousOn.rpow continuousOn_id continuousOn_const
      fun t ht ↦ Or.inl (lt_of_lt_of_le hm ht.1).ne')
  obtain ⟨δ₁, hδ₁, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont_g) ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min m δ₁, lt_min hm hδ₁, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have habs_le : ∀ (u : C(closure Ω, ℝ)) (x : closure Ω), |u x| ≤ ‖u‖ := by
    intro u x
    rw [abs_le]
    refine ⟨?_, ContinuousMap.apply_le_norm u x⟩
    have hneg := ContinuousMap.apply_le_norm (-u) x
    rw [ContinuousMap.neg_apply, norm_neg] at hneg
    linarith
  have hf₀_mem : ∀ x : closure Ω, f₀ x ∈ Set.Icc m M := by
    intro x
    have hlo : spatialMin f₀ ≤ f₀ x := spatialMin_le hΩ.isBounded f₀ x
    have hhi : f₀ x ≤ ‖f₀‖ := ContinuousMap.apply_le_norm f₀ x
    dsimp only [m, M]
    exact ⟨by linarith, by linarith⟩
  have hf_mem : ∀ x : closure Ω, f₀ x + h x ∈ Set.Icc m M := by
    intro x
    have hhx : |h x| < m := (habs_le h x).trans_lt (hh.trans_le (min_le_left _ _))
    rw [abs_lt] at hhx
    have hlo : spatialMin f₀ ≤ f₀ x := spatialMin_le hΩ.isBounded f₀ x
    have hhi : f₀ x ≤ ‖f₀‖ := ContinuousMap.apply_le_norm f₀ x
    dsimp only [m, M] at hhx ⊢
    exact ⟨by linarith, by linarith⟩
  have hf_pos : f₀ + h ∈ posContinuousCone Ω := fun x ↦ lt_of_lt_of_le hm (hf_mem x).1
  rw [ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))]
  intro x
  have hpt := rpow_sub_linear_bound hm (hf₀_mem x) (hf_mem x) (ε := ε) fun ξ hξ ↦ by
    have hξ_Icc : ξ ∈ Set.Icc m M := Set.uIcc_subset_Icc (hf₀_mem x) (hf_mem x) hξ
    have hdist : dist ξ (f₀ x) < δ₁ := by
      rw [Real.dist_eq]
      have hξ_sub : |ξ - f₀ x| ≤ |(f₀ x + h x) - f₀ x| := by
        rcases le_total (f₀ x) (f₀ x + h x) with hle | hle
        · rw [Set.uIcc_of_le hle] at hξ
          rw [abs_of_nonneg (sub_nonneg.mpr hξ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hξ.2]
        · rw [Set.uIcc_of_ge hle] at hξ
          rw [abs_of_nonpos (sub_nonpos.mpr hξ.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hξ.1]
      have hsimpl : |(f₀ x + h x) - f₀ x| = |h x| := by ring_nf
      rw [hsimpl] at hξ_sub
      exact (hξ_sub.trans (habs_le h x)).trans_lt (hh.trans_le (min_le_right _ _))
    simpa [Real.dist_eq] using (hunif ξ hξ_Icc (f₀ x) (hf₀_mem x) hdist).le
  have hmul_apply :
      (ContinuousLinearMap.mul ℝ C(closure Ω, ℝ) (r • rpowC (r - 1) f₀) h) x =
        r * (f₀ x) ^ (r - 1) * h x := by
    simp [ContinuousLinearMap.mul_apply', rpowC_apply _ hf₀ x, mul_assoc]
  rw [add_sub_cancel_left] at hpt
  simpa [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    rpowC_apply _ hf_pos x, rpowC_apply _ hf₀ x, hmul_apply, mul_assoc] using
    hpt.trans (mul_le_mul_of_nonneg_left (habs_le h x) hε.le)

private theorem hasFPowerSeriesOnBall_one_add_rpowC {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)] (r : ℝ) :
    HasFPowerSeriesOnBall (fun u : C(closure Ω, ℝ) ↦ rpowC r (1 + u))
      (binomialSeries C(closure Ω, ℝ) r) 0 1 := by
  let A := C(closure Ω, ℝ)
  have hrad : (1 : ℝ≥0∞) ≤ (binomialSeries A r).radius := by
    refine (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := r)).r_le.trans ?_
    refine FormalMultilinearSeries.radius_le_of_le fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      by_cases hA : Nontrivial A
      · simp [binomialSeries, FormalMultilinearSeries.ofScalars]
      · rw [not_nontrivial_iff_subsingleton] at hA
        have hsub0 : ContinuousMultilinearMap.mkPiAlgebraFin ℝ 0 A = 0 := by
          ext m x
          exact congrFun (congrArg DFunLike.coe (@Subsingleton.elim A hA _ _)) x
        simp [binomialSeries, FormalMultilinearSeries.ofScalars, hsub0]
    · have h1 :=
        FormalMultilinearSeries.ofScalars_norm_le A (Ring.choose r ·) n (Nat.pos_of_ne_zero hn)
      have h2 := FormalMultilinearSeries.ofScalars_norm ℝ (Ring.choose r ·) n
      simpa [binomialSeries, h2] using h1
  have hps :=
    ((binomialSeries A r).hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  refine hps.congr fun {u} hu ↦ ?_
  have hu_lt : ‖u‖ < 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hu
    exact hu
  have hux_ball : ∀ x : closure Ω, u x ∈ Metric.eball (0 : ℝ) 1 := by
    intro x
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    refine ⟨?_, (ContinuousMap.apply_le_norm u x).trans_lt hu_lt⟩
    have hneg := ContinuousMap.apply_le_norm (-u) x
    rw [ContinuousMap.neg_apply, norm_neg] at hneg
    linarith
  have hu_pos : 1 + u ∈ posContinuousCone Ω := by
    intro x
    have hux := hux_ball x
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      at hux
    change 0 < 1 + u x
    linarith [hux.1]
  ext x
  have hsum1 := hps.hasSum hu
  have hsum1_x := hsum1.map (ContinuousMap.evalCLM ℝ x) (ContinuousMap.evalCLM ℝ x).continuous
  have hsum2 := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := r).hasSum (hux_ball x)
  simp only [zero_add, Function.comp_def, binomialSeries,
    FormalMultilinearSeries.ofScalars_apply_eq] at hsum1_x hsum2
  rw [rpowC_apply r hu_pos x]
  exact hsum1_x.unique hsum2

private theorem analyticOnNhd_rpowC {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (r : ℝ) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    AnalyticOnNhd ℝ (rpowC r) (posContinuousCone Ω) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let A := C(closure Ω, ℝ)
  dsimp only
  intro f₀ hf₀
  have hm₀ : 0 < spatialMin f₀ := spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded f₀ hf₀
  let inv_f₀ : A := rpowC (-1) f₀
  let pow_f₀ : A := rpowC r f₀
  let L_inv : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A inv_f₀
  let L_pow : A →L[ℝ] A := ContinuousLinearMap.mul ℝ A pow_f₀
  have han0 : AnalyticAt ℝ (fun u : A ↦ rpowC r (1 + u)) (L_inv (f₀ - f₀)) := by
    rw [sub_self, map_zero]
    exact (hasFPowerSeriesOnBall_one_add_rpowC r).analyticAt
  have han_sub : AnalyticAt ℝ (fun f : A ↦ f - f₀) f₀ := analyticAt_id.sub analyticAt_const
  have han1 : AnalyticAt ℝ (fun f : A ↦ L_inv (f - f₀)) f₀ :=
    AnalyticAt.comp (g := ⇑L_inv) (f := fun f : A ↦ f - f₀) (x := f₀)
      (L_inv.analyticAt (x := f₀ - f₀)) han_sub
  have han2 : AnalyticAt ℝ (fun f : A ↦ rpowC r (1 + L_inv (f - f₀))) f₀ :=
    AnalyticAt.comp (g := fun u : A ↦ rpowC r (1 + u))
      (f := fun f : A ↦ L_inv (f - f₀)) (x := f₀) han0 han1
  have han_comp : AnalyticAt ℝ (fun f : A ↦ L_pow (rpowC r (1 + L_inv (f - f₀)))) f₀ :=
    AnalyticAt.comp (g := ⇑L_pow)
      (f := fun f : A ↦ rpowC r (1 + L_inv (f - f₀))) (x := f₀)
      (L_pow.analyticAt (x := rpowC r (1 + L_inv (f₀ - f₀)))) han2
  refine han_comp.congr ?_
  filter_upwards [Metric.ball_mem_nhds f₀ hm₀] with f hf
  rw [Metric.mem_ball, dist_eq_norm] at hf
  have hf_pos : f ∈ posContinuousCone Ω := by
    intro x
    have hneg := ContinuousMap.apply_le_norm (f₀ - f) x
    rw [ContinuousMap.sub_apply, norm_sub_rev] at hneg
    linarith [spatialMin_le hΩ.isBounded f₀ x]
  have hu_eq : ∀ x : closure Ω, (1 + L_inv (f - f₀)) x = (f₀ x)⁻¹ * f x := by
    intro x
    have hf₀_ne : f₀ x ≠ 0 := (hf₀ x).ne'
    change 1 + (rpowC (-1) f₀ x) * (f x - f₀ x) = (f₀ x)⁻¹ * f x
    rw [rpowC_apply (-1) hf₀ x, Real.rpow_neg_one]
    field_simp
    ring
  have hu_pos : 1 + L_inv (f - f₀) ∈ posContinuousCone Ω := by
    intro x
    rw [hu_eq x]
    exact mul_pos (inv_pos.mpr (hf₀ x)) (hf_pos x)
  ext x
  change (rpowC r f₀ x) * (rpowC r (1 + L_inv (f - f₀)) x) = rpowC r f x
  rw [rpowC_apply r hf₀ x, rpowC_apply r hu_pos x, rpowC_apply r hf_pos x, hu_eq x,
    ← Real.mul_rpow (hf₀ x).le (mul_nonneg (inv_nonneg.mpr (hf₀ x).le) (hf_pos x).le)]
  congr 1
  exact mul_inv_cancel_left₀ (hf₀ x).ne' (f x)

/-- Real-analytic ($C^\omega$, `ContDiffOn ℝ ⊤`) regularity of $f \mapsto f^r$ on
`posContinuousCone Ω` for every $r \in \mathbb{R}$. -/
theorem contDiffOn_rpowC {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (r : ℝ) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ContDiffOn ℝ ⊤ (rpowC r) (posContinuousCone Ω) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  exact (analyticOnNhd_rpowC hΩ r).contDiffOn_of_completeSpace

end PowerNemytskii

/-! ### Banach-Space Vector Field of System (1.1) and Solution Equivalence -/

section SystemField

/-- Banach-space right-hand side of system (1.1) on
$C(\overline{\Omega}, \mathbb{R}) \times C(\overline{\Omega}, \mathbb{R})$. -/
def afjSystemField {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (hΩ_bdd : Bornology.IsBounded Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) (lam mu p q alpha beta : ℝ) :
    C(closure Ω, ℝ) × C(closure Ω, ℝ) → C(closure Ω, ℝ) × C(closure Ω, ℝ) :=
  fun w ↦
    let L_op := kernelOp Ω hΩ_bdd J hJ_cont - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)
    (L_op (w.1 - 1) - (lam • (rpowC (-p) w.2 * rpowC (-alpha) w.1)),
     L_op (w.2 - 1) - (mu • (rpowC (-q) w.1 * rpowC (-beta) w.2)))

theorem afjSystemField_apply {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (lam mu p q alpha beta : ℝ) {w : C(closure Ω, ℝ) × C(closure Ω, ℝ)}
    (hw : w ∈ posPairCone Ω) (x : closure Ω) :
    (afjSystemField Ω hΩ_bdd J hJ.continuous lam mu p q alpha beta w).1 x =
      nonlocalDiff Ω J w.1 x - lam * (w.2 x) ^ (-p) * (w.1 x) ^ (-alpha) ∧
    (afjSystemField Ω hΩ_bdd J hJ.continuous lam mu p q alpha beta w).2 x =
      nonlocalDiff Ω J w.2 x - mu * (w.1 x) ^ (-q) * (w.2 x) ^ (-beta) := by
  have hw1 : w.1 ∈ posContinuousCone Ω := fun y ↦ (hw y).1
  have hw2 : w.2 ∈ posContinuousCone Ω := fun y ↦ (hw y).2
  constructor
  · dsimp [afjSystemField]
    rw [rpowC_apply (-p) hw2 x, rpowC_apply (-alpha) hw1 x]
    change (kernelOp Ω hΩ_bdd J hJ.continuous (w.1 - 1)) x - (w.1 - 1) x -
        lam * (w.2 x ^ (-p) * w.1 x ^ (-alpha)) =
      nonlocalDiff Ω J w.1 x - lam * w.2 x ^ (-p) * w.1 x ^ (-alpha)
    rw [← nonlocalDiff_eq_kernelOp_sub hΩ_bdd hΩ_meas hJ w.1 x, mul_assoc]
  · dsimp [afjSystemField]
    rw [rpowC_apply (-q) hw1 x, rpowC_apply (-beta) hw2 x]
    change (kernelOp Ω hΩ_bdd J hJ.continuous (w.2 - 1)) x - (w.2 - 1) x -
        mu * (w.1 x ^ (-q) * w.2 x ^ (-beta)) =
      nonlocalDiff Ω J w.2 x - mu * w.1 x ^ (-q) * w.2 x ^ (-beta)
    rw [← nonlocalDiff_eq_kernelOp_sub hΩ_bdd hΩ_meas hJ w.2 x, mul_assoc]

private theorem analyticOnNhd_afjSystemField {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (hJ_cont : Continuous J)
    (lam mu p q alpha beta : ℝ) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    AnalyticOnNhd ℝ
      (afjSystemField Ω hΩ.isBounded J hJ_cont lam mu p q alpha beta)
      (posPairCone Ω) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let L_op := kernelOp Ω hΩ.isBounded J hJ_cont - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)
  have h1 : AnalyticOnNhd ℝ
      (fun w : C(closure Ω, ℝ) × C(closure Ω, ℝ) ↦
        L_op (w.1 - 1) - (lam • (rpowC (-p) w.2 * rpowC (-alpha) w.1)))
      (posPairCone Ω) := by
    refine ((L_op.analyticOnNhd Set.univ).comp (analyticOnNhd_fst.sub analyticOnNhd_const)
      fun _ _ ↦ Set.mem_univ _).sub ?_
    exact (analyticOnNhd_const (v := lam)).smul
      (((analyticOnNhd_rpowC hΩ (-p)).comp (analyticOnNhd_snd (t := posPairCone Ω))
          fun _ hw x ↦ (hw x).2).mul
        ((analyticOnNhd_rpowC hΩ (-alpha)).comp (analyticOnNhd_fst (t := posPairCone Ω))
          fun _ hw x ↦ (hw x).1))
  have h2 : AnalyticOnNhd ℝ
      (fun w : C(closure Ω, ℝ) × C(closure Ω, ℝ) ↦
        L_op (w.2 - 1) - (mu • (rpowC (-q) w.1 * rpowC (-beta) w.2)))
      (posPairCone Ω) := by
    refine ((L_op.analyticOnNhd Set.univ).comp (analyticOnNhd_snd.sub analyticOnNhd_const)
      fun _ _ ↦ Set.mem_univ _).sub ?_
    exact (analyticOnNhd_const (v := mu)).smul
      (((analyticOnNhd_rpowC hΩ (-q)).comp (analyticOnNhd_fst (t := posPairCone Ω))
          fun _ hw x ↦ (hw x).1).mul
        ((analyticOnNhd_rpowC hΩ (-beta)).comp (analyticOnNhd_snd (t := posPairCone Ω))
          fun _ hw x ↦ (hw x).2))
  exact h1.prod h2

/-- Real-analytic ($C^\omega$, `ContDiffOn ℝ ⊤`) regularity of `afjSystemField` on
`posPairCone Ω`. -/
theorem contDiffOn_afjSystemField {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) (lam mu p q alpha beta : ℝ) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ContDiffOn ℝ ⊤
      (afjSystemField Ω hΩ.isBounded J hJ_cont lam mu p q alpha beta)
      (posPairCone Ω) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  exact
    (analyticOnNhd_afjSystemField hΩ J hJ_cont lam mu p q alpha beta).contDiffOn_of_completeSpace

/-- $C^1$ regularity of `afjSystemField` on `posPairCone Ω`. -/
theorem contDiffOn_one_afjSystemField {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsNonlocalDomain Ω) (J : EuclideanSpace ℝ (Fin N) → ℝ)
    (hJ_cont : Continuous J) (lam mu p q alpha beta : ℝ) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ContDiffOn ℝ 1
      (afjSystemField Ω hΩ.isBounded J hJ_cont lam mu p q alpha beta)
      (posPairCone Ω) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  exact (contDiffOn_afjSystemField hΩ J hJ_cont lam mu p q alpha beta).of_le le_top

private def evalFstCLM {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (x : closure Ω) :
    C(closure Ω, ℝ) × C(closure Ω, ℝ) →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp
    (ContinuousLinearMap.fst ℝ C(closure Ω, ℝ) C(closure Ω, ℝ))

private def evalSndCLM {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (x : closure Ω) :
    C(closure Ω, ℝ) × C(closure Ω, ℝ) →L[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).comp
    (ContinuousLinearMap.snd ℝ C(closure Ω, ℝ) C(closure Ω, ℝ))

/-- Any Banach-space trajectory of `afjSystemField` on $[0, T)$ is $C^\infty$ on $[0, T)$ and
yields a classical solution of system (1.1). -/
theorem isClassicalSolution_of_hasDerivWithinAt_timeInterval {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    (lam mu p q alpha beta : ℝ)
    {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ} (hT : 0 < T)
    {γ : ℝ → C(closure Ω, ℝ) × C(closure Ω, ℝ)} (hγ0 : γ 0 = (u₀, v₀))
    (hγ : ∀ t ∈ timeInterval T,
      let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
      γ t ∈ posPairCone Ω ∧
        HasDerivWithinAt γ
          (afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta (γ t))
          (timeInterval T) t) :
    IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T
      (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  have hsmooth : ContDiffOn ℝ ∞ γ (timeInterval T) := by
    intro t ht
    have ht' := mem_timeInterval_iff.mp ht
    have hb_exists : ∃ b : ℝ, t < b ∧ (b : WithTop ℝ) < T := by
      cases T with
      | top => exact ⟨t + 1, lt_add_one t, WithTop.coe_lt_top _⟩
      | coe T_fin =>
        have ht_lt : t < T_fin := WithTop.coe_lt_coe.mp ht'.2
        exact ⟨(t + T_fin) / 2, by linarith, WithTop.coe_lt_coe.mpr (by linarith)⟩
    obtain ⟨b, htb, hbT⟩ := hb_exists
    have hsub : Set.Icc 0 b ⊆ timeInterval T := fun _ hs ↦
      mem_timeInterval_iff.mpr ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) hbT⟩
    have hf_smooth :
        ContDiffOn ℝ (⊤ : ℕ∞)
          (Function.uncurry fun (_ : ℝ)
              (w : C(closure Ω, ℝ) × C(closure Ω, ℝ)) ↦
            afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta w)
          (Set.Icc 0 b ×ˢ posPairCone Ω) :=
      ((contDiffOn_afjSystemField hΩ J hJ.continuous lam mu p q alpha beta).of_le
        le_top).comp contDiffOn_snd (fun _ h ↦ h.2)
    have hIcc : ContDiffOn ℝ (⊤ : ℕ∞) γ (Set.Icc 0 b) :=
      ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt hf_smooth
        (fun s hs ↦ (hγ s (hsub hs)).2.mono hsub)
        (fun s hs ↦ (hγ s (hsub hs)).1)
    have hmem_nhds : Set.Icc 0 b ∈ 𝓝[timeInterval T] t :=
      mem_of_superset (inter_mem_nhdsWithin (timeInterval T) (Iio_mem_nhds htb))
        fun _ hs ↦ ⟨(mem_timeInterval_iff.mp hs.1).1, hs.2.le⟩
    exact (hIcc t ⟨ht'.1, htb.le⟩).mono_of_mem_nhdsWithin hmem_nhds
  refine (isClassicalSolution_iff ..).mpr ?_
  refine ⟨hT, hsmooth, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0,
    fun t ht x ↦ (hγ t ht).1 x, fun t ht x ↦ ?_⟩
  have hγt := hγ t ht
  have hEq := afjSystemField_apply hΩ.isBounded hΩ.measurableSet hJ lam mu p q alpha beta hγt.1 x
  have hd1 := (evalFstCLM x).hasFDerivAt.comp_hasDerivWithinAt t hγt.2
  have hd2 := (evalSndCLM x).hasFDerivAt.comp_hasDerivWithinAt t hγt.2
  simp only [evalFstCLM, evalSndCLM, Function.comp_def, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousMap.evalCLM_apply] at hd1 hd2
  rw [hEq.1] at hd1
  rw [hEq.2] at hd2
  exact ⟨hd1, hd2⟩

/-- Every classical solution of system (1.1) satisfies the Banach-space ODE for
`afjSystemField` along `[0, T)`. -/
theorem hasDerivWithinAt_of_isClassicalSolution {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    {J : EuclideanSpace ℝ (Fin N) → ℝ} (hJ : IsNonlocalKernel J)
    {lam mu p q alpha beta : ℝ} {u₀ v₀ : C(closure Ω, ℝ)} {T : WithTop ℝ}
    {u v : ℝ → C(closure Ω, ℝ)}
    (hsol : IsClassicalSolution Ω hΩ.isBounded J lam mu p q alpha beta u₀ v₀ T u v) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ∀ t ∈ timeInterval T,
      (u t, v t) ∈ posPairCone Ω ∧
        HasDerivWithinAt (fun s ↦ (u s, v s))
          (afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta (u t, v t))
          (timeInterval T) t := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  dsimp only
  let γ : ℝ → C(closure Ω, ℝ) × C(closure Ω, ℝ) := fun s ↦ (u s, v s)
  have hsol' := (isClassicalSolution_iff ..).mp hsol
  have hdiff : DifferentiableOn ℝ γ (timeInterval T) :=
    (hsol'.2.1.of_le (WithTop.coe_le_coe.mpr le_top)).differentiableOn_one
  intro t ht
  have hw : (u t, v t) ∈ posPairCone Ω := fun x ↦ ⟨hsol.u_pos ht x, hsol.v_pos ht x⟩
  refine ⟨hw, ?_⟩
  have hd : HasDerivWithinAt γ (derivWithin γ (timeInterval T) t) (timeInterval T) t :=
    (hdiff t ht).hasDerivWithinAt
  have huniq := (uniqueDiffOn_timeInterval hsol.pos_time) t ht
  have hEq := afjSystemField_apply hΩ.isBounded hΩ.measurableSet hJ lam mu p q alpha beta hw
  have h1 : (derivWithin γ (timeInterval T) t).1 =
      (afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta (u t, v t)).1 := by
    ext x
    have hpt1 : HasDerivWithinAt (fun s ↦ u s x)
        ((derivWithin γ (timeInterval T) t).1 x) (timeInterval T) t :=
      (evalFstCLM x).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hpt2 : HasDerivWithinAt (fun s ↦ u s x)
        ((afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta (u t, v t)).1 x)
        (timeInterval T) t := by
      rw [(hEq x).1]
      exact hsol.hasDerivWithinAt_u ht x
    exact (hpt1.derivWithin huniq).symm.trans (hpt2.derivWithin huniq)
  have h2 : (derivWithin γ (timeInterval T) t).2 =
      (afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta (u t, v t)).2 := by
    ext x
    have hpt1 : HasDerivWithinAt (fun s ↦ v s x)
        ((derivWithin γ (timeInterval T) t).2 x) (timeInterval T) t :=
      (evalSndCLM x).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hpt2 : HasDerivWithinAt (fun s ↦ v s x)
        ((afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta (u t, v t)).2 x)
        (timeInterval T) t := by
      rw [(hEq x).2]
      exact hsol.hasDerivWithinAt_v ht x
    exact (hpt1.derivWithin huniq).symm.trans (hpt2.derivWithin huniq)
  have hd_eq : derivWithin γ (timeInterval T) t =
      afjSystemField Ω hΩ.isBounded J hJ.continuous lam mu p q alpha beta (u t, v t) :=
    Prod.ext h1 h2
  rwa [hd_eq] at hd

end SystemField

/-! ### Uniform Norm and Local Lipschitz Bounds on Positive Boxes -/

section PositiveBoxBounds

/-- Closed positive box $[m, M]^2$ in
$C(\overline{\Omega}, \mathbb{R}) \times C(\overline{\Omega}, \mathbb{R})$. -/
@[expose] def posBox {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (m M : ℝ) :
    Set (C(closure Ω, ℝ) × C(closure Ω, ℝ)) :=
  {w | ∀ x : closure Ω, m ≤ w.1 x ∧ w.1 x ≤ M ∧ m ≤ w.2 x ∧ w.2 x ≤ M}

theorem posBox_def {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (m M : ℝ) :
    posBox Ω m M = {w | ∀ x : closure Ω, m ≤ w.1 x ∧ w.1 x ≤ M ∧ m ≤ w.2 x ∧ w.2 x ≤ M} := rfl

@[simp, grind =]
theorem mem_posBox_iff {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {m M : ℝ}
    {w : C(closure Ω, ℝ) × C(closure Ω, ℝ)} :
    w ∈ posBox Ω m M ↔ ∀ x : closure Ω, m ≤ w.1 x ∧ w.1 x ≤ M ∧ m ≤ w.2 x ∧ w.2 x ≤ M := Iff.rfl

theorem isClosed_posBox {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (m M : ℝ) :
    IsClosed (posBox Ω m M) := by
  have heq : posBox Ω m M =
      ⋂ x : closure Ω,
        ({w : C(closure Ω, ℝ) × C(closure Ω, ℝ) | m ≤ w.1 x} ∩
         {w : C(closure Ω, ℝ) × C(closure Ω, ℝ) | w.1 x ≤ M} ∩
         {w : C(closure Ω, ℝ) × C(closure Ω, ℝ) | m ≤ w.2 x} ∩
         {w : C(closure Ω, ℝ) × C(closure Ω, ℝ) | w.2 x ≤ M}) := by
    ext w
    simp [and_assoc]
  rw [heq]
  refine isClosed_iInter fun x ↦ ?_
  have hc1 : Continuous (fun w : C(closure Ω, ℝ) × C(closure Ω, ℝ) ↦ w.1 x) :=
    (ContinuousMap.evalCLM ℝ x).continuous.comp continuous_fst
  have hc2 : Continuous (fun w : C(closure Ω, ℝ) × C(closure Ω, ℝ) ↦ w.2 x) :=
    (ContinuousMap.evalCLM ℝ x).continuous.comp continuous_snd
  exact (((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_const)).inter
    (isClosed_le continuous_const hc2)).inter (isClosed_le hc2 continuous_const)

theorem posBox_subset_posPairCone {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {m M : ℝ} (hm : 0 < m) :
    posBox Ω m M ⊆ posPairCone Ω := fun _ hw x ↦
  ⟨lt_of_lt_of_le hm (hw x).1, lt_of_lt_of_le hm (hw x).2.2.1⟩

private def boxRpowBound (m M r : ℝ) : ℝ := max (m ^ r) (M ^ r)

private theorem boxRpowBound_nonneg {m M : ℝ} (hm : 0 < m) (r : ℝ) :
    0 ≤ boxRpowBound m M r :=
  (Real.rpow_nonneg hm.le r).trans (le_max_left _ _)

private theorem rpow_le_boxRpowBound {m M r t : ℝ} (hm : 0 < m)
    (ht : t ∈ Set.Icc m M) :
    t ^ r ≤ boxRpowBound m M r := by
  rcases le_total 0 r with hr | hr
  · exact (Real.rpow_le_rpow (hm.le.trans ht.1) ht.2 hr).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hm ht.1 hr).trans (le_max_left _ _)

private theorem norm_rpowC_le_on_box {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)] {m M r : ℝ} (hm : 0 < m)
    {f : C(closure Ω, ℝ)} (hf : ∀ x : closure Ω, f x ∈ Set.Icc m M) :
    ‖rpowC r f‖ ≤ boxRpowBound m M r := by
  have hf_pos : f ∈ posContinuousCone Ω := fun x ↦ lt_of_lt_of_le hm (hf x).1
  rw [ContinuousMap.norm_le _ (boxRpowBound_nonneg hm r)]
  intro x
  rw [Real.norm_eq_abs, rpowC_apply r hf_pos x,
    abs_of_nonneg (Real.rpow_nonneg (hm.le.trans (hf x).1) r)]
  exact rpow_le_boxRpowBound hm (hf x)

private theorem norm_rpowC_sub_le_on_box {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)] {m M r : ℝ} (hm : 0 < m)
    {f g : C(closure Ω, ℝ)}
    (hf : ∀ x : closure Ω, f x ∈ Set.Icc m M)
    (hg : ∀ x : closure Ω, g x ∈ Set.Icc m M) :
    ‖rpowC r f - rpowC r g‖ ≤ (|r| * boxRpowBound m M (r - 1)) * ‖f - g‖ := by
  have hconst_nonneg : 0 ≤ |r| * boxRpowBound m M (r - 1) :=
    mul_nonneg (abs_nonneg r) (boxRpowBound_nonneg hm (r - 1))
  have hf_pos : f ∈ posContinuousCone Ω := fun x ↦ lt_of_lt_of_le hm (hf x).1
  have hg_pos : g ∈ posContinuousCone Ω := fun x ↦ lt_of_lt_of_le hm (hg x).1
  rw [ContinuousMap.norm_le _ (mul_nonneg hconst_nonneg (norm_nonneg _))]
  intro x
  have hsub : Set.uIcc (g x) (f x) ⊆ Set.Icc m M := Set.uIcc_subset_Icc (hg x) (hf x)
  have hhas : ∀ ξ ∈ Set.uIcc (g x) (f x),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ r) (r * ξ ^ (r - 1)) (Set.uIcc (g x) (f x)) ξ := by
    intro ξ hξ
    have hξ_pos : 0 < ξ := lt_of_lt_of_le hm (hsub hξ).1
    exact (Real.hasDerivAt_rpow_const (p := r) (Or.inl hξ_pos.ne')).hasDerivWithinAt
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f := fun t : ℝ ↦ t ^ r) (f' := fun ξ ↦ r * ξ ^ (r - 1)) hhas
    (fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hm.le.trans (hsub hξ).1) (r - 1))]
      exact mul_le_mul_of_nonneg_left (rpow_le_boxRpowBound hm (hsub hξ)) (abs_nonneg r))
    (convex_uIcc (g x) (f x)) Set.left_mem_uIcc Set.right_mem_uIcc
  have hfgx : |f x - g x| ≤ ‖f - g‖ := by
    rw [abs_le]
    refine ⟨?_, by simpa [ContinuousMap.sub_apply] using ContinuousMap.apply_le_norm (f - g) x⟩
    have hneg := ContinuousMap.apply_le_norm (g - f) x
    rw [ContinuousMap.sub_apply, norm_sub_rev] at hneg
    linarith
  simpa [Real.norm_eq_abs, ContinuousMap.sub_apply, rpowC_apply r hf_pos x,
    rpowC_apply r hg_pos x] using hmvt.trans (mul_le_mul_of_nonneg_left hfgx hconst_nonneg)

private theorem norm_component_le_on_box {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)] (L_op : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))
    {c r₁ r₂ m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    {f g : C(closure Ω, ℝ)}
    (hf : ∀ x : closure Ω, f x ∈ Set.Icc m M)
    (hg : ∀ x : closure Ω, g x ∈ Set.Icc m M) :
    ‖L_op (f - 1) - c • (rpowC r₁ g * rpowC r₂ f)‖ ≤
      ‖L_op‖ * (M + 1) + |c| * boxRpowBound m M r₁ * boxRpowBound m M r₂ := by
  have hf_norm : ‖f‖ ≤ M := by
    rw [ContinuousMap.norm_le _ (hm.le.trans hmM)]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hm.le.trans (hf x).1)]
    exact (hf x).2
  have h1_le : ‖(1 : C(closure Ω, ℝ))‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    simp
  have hsub1 : ‖f - 1‖ ≤ M + 1 := (norm_sub_le _ _).trans (add_le_add hf_norm h1_le)
  calc ‖L_op (f - 1) - c • (rpowC r₁ g * rpowC r₂ f)‖
      ≤ ‖L_op (f - 1)‖ + ‖c • (rpowC r₁ g * rpowC r₂ f)‖ := norm_sub_le _ _
    _ ≤ ‖L_op‖ * ‖f - 1‖ + |c| * (‖rpowC r₁ g‖ * ‖rpowC r₂ f‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (L_op.le_opNorm _)
        (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg c))
    _ ≤ ‖L_op‖ * (M + 1) + |c| * (boxRpowBound m M r₁ * boxRpowBound m M r₂) :=
      add_le_add (mul_le_mul_of_nonneg_left hsub1 (norm_nonneg _))
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_rpowC_le_on_box hm hg) (norm_rpowC_le_on_box hm hf)
            (norm_nonneg _) (boxRpowBound_nonneg hm r₁))
          (abs_nonneg c))
    _ = ‖L_op‖ * (M + 1) + |c| * boxRpowBound m M r₁ * boxRpowBound m M r₂ := by ring

private theorem norm_component_sub_le_on_box {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)] (L_op : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))
    {c r₁ r₂ m M d : ℝ} (hm : 0 < m)
    {f₁ f₂ g₁ g₂ : C(closure Ω, ℝ)}
    (hf₁ : ∀ x : closure Ω, f₁ x ∈ Set.Icc m M)
    (hf₂ : ∀ x : closure Ω, f₂ x ∈ Set.Icc m M)
    (hg₁ : ∀ x : closure Ω, g₁ x ∈ Set.Icc m M)
    (hg₂ : ∀ x : closure Ω, g₂ x ∈ Set.Icc m M)
    (hdf : ‖f₁ - f₂‖ ≤ d) (hdg : ‖g₁ - g₂‖ ≤ d) :
    ‖(L_op (f₁ - 1) - c • (rpowC r₁ g₁ * rpowC r₂ f₁)) -
     (L_op (f₂ - 1) - c • (rpowC r₁ g₂ * rpowC r₂ f₂))‖ ≤
      (‖L_op‖ + |c| *
        ((|r₁| * boxRpowBound m M (r₁ - 1)) * boxRpowBound m M r₂ +
         boxRpowBound m M r₁ * (|r₂| * boxRpowBound m M (r₂ - 1)))) * d := by
  have hd_nonneg : 0 ≤ d := (norm_nonneg _).trans hdf
  have hlin : L_op (f₁ - 1) - L_op (f₂ - 1) = L_op (f₁ - f₂) := by
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hsub_eq :
      (L_op (f₁ - 1) - c • (rpowC r₁ g₁ * rpowC r₂ f₁)) -
      (L_op (f₂ - 1) - c • (rpowC r₁ g₂ * rpowC r₂ f₂)) =
      L_op (f₁ - f₂) -
        c • ((rpowC r₁ g₁ - rpowC r₁ g₂) * rpowC r₂ f₁ +
          rpowC r₁ g₂ * (rpowC r₂ f₁ - rpowC r₂ f₂)) := by
    have hmul_split : rpowC r₁ g₁ * rpowC r₂ f₁ - rpowC r₁ g₂ * rpowC r₂ f₂ =
        (rpowC r₁ g₁ - rpowC r₁ g₂) * rpowC r₂ f₁ +
          rpowC r₁ g₂ * (rpowC r₂ f₁ - rpowC r₂ f₂) := by ring
    have hsmul_split :
        c • (rpowC r₁ g₁ * rpowC r₂ f₁) - c • (rpowC r₁ g₂ * rpowC r₂ f₂) =
        c • ((rpowC r₁ g₁ - rpowC r₁ g₂) * rpowC r₂ f₁ +
          rpowC r₁ g₂ * (rpowC r₂ f₁ - rpowC r₂ f₂)) := by
      rw [← smul_sub, hmul_split]
    rw [← hlin, ← hsmul_split]
    abel
  have hterm1 : ‖(rpowC r₁ g₁ - rpowC r₁ g₂) * rpowC r₂ f₁‖ ≤
      (|r₁| * boxRpowBound m M (r₁ - 1)) * boxRpowBound m M r₂ * d := by
    have hL1 : 0 ≤ |r₁| * boxRpowBound m M (r₁ - 1) :=
      mul_nonneg (abs_nonneg _) (boxRpowBound_nonneg hm _)
    calc ‖(rpowC r₁ g₁ - rpowC r₁ g₂) * rpowC r₂ f₁‖
        ≤ ‖rpowC r₁ g₁ - rpowC r₁ g₂‖ * ‖rpowC r₂ f₁‖ := norm_mul_le _ _
      _ ≤ ((|r₁| * boxRpowBound m M (r₁ - 1)) * d) * boxRpowBound m M r₂ :=
        mul_le_mul ((norm_rpowC_sub_le_on_box hm hg₁ hg₂).trans (mul_le_mul_of_nonneg_left hdg hL1))
          (norm_rpowC_le_on_box hm hf₁) (norm_nonneg _) (mul_nonneg hL1 hd_nonneg)
      _ = (|r₁| * boxRpowBound m M (r₁ - 1)) * boxRpowBound m M r₂ * d := by ring
  have hterm2 : ‖rpowC r₁ g₂ * (rpowC r₂ f₁ - rpowC r₂ f₂)‖ ≤
      boxRpowBound m M r₁ * (|r₂| * boxRpowBound m M (r₂ - 1)) * d := by
    have hL2 : 0 ≤ |r₂| * boxRpowBound m M (r₂ - 1) :=
      mul_nonneg (abs_nonneg _) (boxRpowBound_nonneg hm _)
    calc ‖rpowC r₁ g₂ * (rpowC r₂ f₁ - rpowC r₂ f₂)‖
        ≤ ‖rpowC r₁ g₂‖ * ‖rpowC r₂ f₁ - rpowC r₂ f₂‖ := norm_mul_le _ _
      _ ≤ boxRpowBound m M r₁ * ((|r₂| * boxRpowBound m M (r₂ - 1)) * d) :=
        mul_le_mul (norm_rpowC_le_on_box hm hg₂)
          ((norm_rpowC_sub_le_on_box hm hf₁ hf₂).trans (mul_le_mul_of_nonneg_left hdf hL2))
          (norm_nonneg _) (boxRpowBound_nonneg hm _)
      _ = boxRpowBound m M r₁ * (|r₂| * boxRpowBound m M (r₂ - 1)) * d := by ring
  rw [hsub_eq]
  calc ‖L_op (f₁ - f₂) -
        c • ((rpowC r₁ g₁ - rpowC r₁ g₂) * rpowC r₂ f₁ +
          rpowC r₁ g₂ * (rpowC r₂ f₁ - rpowC r₂ f₂))‖
      ≤ ‖L_op (f₁ - f₂)‖ +
          |c| * ‖(rpowC r₁ g₁ - rpowC r₁ g₂) * rpowC r₂ f₁ +
            rpowC r₁ g₂ * (rpowC r₂ f₁ - rpowC r₂ f₂)‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]
        exact norm_sub_le _ _
    _ ≤ ‖L_op‖ * d +
          |c| * ((|r₁| * boxRpowBound m M (r₁ - 1)) * boxRpowBound m M r₂ * d +
            boxRpowBound m M r₁ * (|r₂| * boxRpowBound m M (r₂ - 1)) * d) :=
        add_le_add ((L_op.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdf (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
            (abs_nonneg c))
    _ = (‖L_op‖ + |c| *
          ((|r₁| * boxRpowBound m M (r₁ - 1)) * boxRpowBound m M r₂ +
           boxRpowBound m M r₁ * (|r₂| * boxRpowBound m M (r₂ - 1)))) * d := by ring

/-- Uniform norm bound for `afjSystemField` on any closed positive box `[m, M]^2`. -/
theorem norm_afjSystemField_le_on_posBox {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ_bdd : Bornology.IsBounded Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (hJ_cont : Continuous J)
    (lam mu p q alpha beta m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    let : CompactSpace (closure Ω) :=
      isCompact_iff_compactSpace.mp
        (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
    ∀ w ∈ posBox Ω m M,
      ‖afjSystemField Ω hΩ_bdd J hJ_cont lam mu p q alpha beta w‖ ≤
        max
          (‖kernelOp Ω hΩ_bdd J hJ_cont - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)‖ *
              (M + 1) +
            |lam| * max (m ^ (-p)) (M ^ (-p)) * max (m ^ (-alpha)) (M ^ (-alpha)))
          (‖kernelOp Ω hΩ_bdd J hJ_cont - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)‖ *
              (M + 1) +
            |mu| * max (m ^ (-q)) (M ^ (-q)) * max (m ^ (-beta)) (M ^ (-beta))) := by
  let : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure)
  let L_op := kernelOp Ω hΩ_bdd J hJ_cont - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)
  dsimp only
  intro w hw
  have hw1 : ∀ x : closure Ω, w.1 x ∈ Set.Icc m M := fun x ↦ ⟨(hw x).1, (hw x).2.1⟩
  have hw2 : ∀ x : closure Ω, w.2 x ∈ Set.Icc m M := fun x ↦ ⟨(hw x).2.2.1, (hw x).2.2.2⟩
  rw [Prod.norm_def]
  exact max_le_max
    (norm_component_le_on_box L_op hm hmM hw1 hw2)
    (norm_component_le_on_box L_op hm hmM hw2 hw1)

/-- Local Lipschitz continuity of `afjSystemField` on any closed positive box `[m, M]^2`. -/
theorem lipschitzOnWith_afjSystemField_posBox {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (hJ_cont : Continuous J)
    (lam mu p q alpha beta m M : ℝ) (hm : 0 < m) (_hmM : m ≤ M) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    ∃ K : ℝ≥0,
      LipschitzOnWith K
        (afjSystemField Ω hΩ.isBounded J hJ_cont lam mu p q alpha beta)
        (posBox Ω m M) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  let L_op := kernelOp Ω hΩ.isBounded J hJ_cont - ContinuousLinearMap.id ℝ C(closure Ω, ℝ)
  let C₁ : ℝ := ‖L_op‖ + |lam| *
    ((|-p| * boxRpowBound m M (-p - 1)) * boxRpowBound m M (-alpha) +
     boxRpowBound m M (-p) * (|-alpha| * boxRpowBound m M (-alpha - 1)))
  let C₂ : ℝ := ‖L_op‖ + |mu| *
    ((|-q| * boxRpowBound m M (-q - 1)) * boxRpowBound m M (-beta) +
     boxRpowBound m M (-q) * (|-beta| * boxRpowBound m M (-beta - 1)))
  have hC₁ : 0 ≤ C₁ := by
    dsimp [C₁]
    have := boxRpowBound_nonneg (M := M) hm (-p - 1)
    have := boxRpowBound_nonneg (M := M) hm (-alpha)
    have := boxRpowBound_nonneg (M := M) hm (-p)
    have := boxRpowBound_nonneg (M := M) hm (-alpha - 1)
    positivity
  let K : ℝ≥0 := ⟨max C₁ C₂, le_max_of_le_left hC₁⟩
  refine ⟨K, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro w₁ hw₁ w₂ hw₂
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
  have hw₁_1 : ∀ x, w₁.1 x ∈ Set.Icc m M := fun x ↦ ⟨(hw₁ x).1, (hw₁ x).2.1⟩
  have hw₁_2 : ∀ x, w₁.2 x ∈ Set.Icc m M := fun x ↦ ⟨(hw₁ x).2.2.1, (hw₁ x).2.2.2⟩
  have hw₂_1 : ∀ x, w₂.1 x ∈ Set.Icc m M := fun x ↦ ⟨(hw₂ x).1, (hw₂ x).2.1⟩
  have hw₂_2 : ∀ x, w₂.2 x ∈ Set.Icc m M := fun x ↦ ⟨(hw₂ x).2.2.1, (hw₂ x).2.2.2⟩
  have hnn : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
  change max _ _ ≤ max C₁ C₂ * ‖w₁ - w₂‖
  exact max_le
    ((norm_component_sub_le_on_box L_op hm hw₁_1 hw₂_1 hw₁_2 hw₂_2 (le_max_left _ _)
      (le_max_right _ _)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnn))
    ((norm_component_sub_le_on_box L_op hm hw₁_2 hw₂_2 hw₁_1 hw₂_1 (le_max_right _ _)
      (le_max_left _ _)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn))

/-- Local Lipschitz continuity of `afjSystemField` on `posPairCone Ω`. -/
theorem locallyLipschitzOn_afjSystemField {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsNonlocalDomain Ω)
    (J : EuclideanSpace ℝ (Fin N) → ℝ) (hJ_cont : Continuous J)
    (lam mu p q alpha beta : ℝ) :
    let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
    LocallyLipschitzOn (posPairCone Ω)
      (afjSystemField Ω hΩ.isBounded J hJ_cont lam mu p q alpha beta) := by
  let : CompactSpace (closure Ω) := hΩ.compactSpace_closure
  dsimp only
  intro w₀ hw₀
  have hm₁ : 0 < spatialMin w₀.1 :=
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded w₀.1 fun x ↦ (hw₀ x).1
  have hm₂ : 0 < spatialMin w₀.2 :=
    spatialMin_pos_of_pos hΩ.nonempty hΩ.isBounded w₀.2 fun x ↦ (hw₀ x).2
  let m₀ : ℝ := min (spatialMin w₀.1) (spatialMin w₀.2)
  have hm₀ : 0 < m₀ := lt_min hm₁ hm₂
  let M₀ : ℝ := max ‖w₀.1‖ ‖w₀.2‖
  have hm₀M₀ : m₀ / 2 ≤ M₀ + 1 := by
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty_closure
    have h1 : m₀ ≤ spatialMin w₀.1 := min_le_left _ _
    have h2 : spatialMin w₀.1 ≤ w₀.1 ⟨x₀, hx₀⟩ := spatialMin_le hΩ.isBounded w₀.1 ⟨x₀, hx₀⟩
    have h3 : w₀.1 ⟨x₀, hx₀⟩ ≤ ‖w₀.1‖ := ContinuousMap.apply_le_norm w₀.1 ⟨x₀, hx₀⟩
    have h4 : ‖w₀.1‖ ≤ M₀ := le_max_left _ _
    linarith
  let r : ℝ := min (m₀ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hm₀) zero_lt_one
  have hsub : Metric.closedBall w₀ r ⊆ posBox Ω (m₀ / 2) (M₀ + 1) := by
    intro w hw x
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def] at hw
    have habs : ∀ (f : C(closure Ω, ℝ)) (y : closure Ω), |f y| ≤ ‖f‖ := by
      intro f y
      rw [abs_le]
      refine ⟨?_, ContinuousMap.apply_le_norm f y⟩
      have hneg := ContinuousMap.apply_le_norm (-f) y
      rw [ContinuousMap.neg_apply, norm_neg] at hneg
      linarith
    have h1 : |w.1 x - w₀.1 x| ≤ r := by
      simpa [ContinuousMap.sub_apply] using
        (habs (w.1 - w₀.1) x).trans ((le_max_left _ _).trans hw)
    have h2 : |w.2 x - w₀.2 x| ≤ r := by
      simpa [ContinuousMap.sub_apply] using
        (habs (w.2 - w₀.2) x).trans ((le_max_right _ _).trans hw)
    rw [abs_le] at h1 h2
    have hw₀1_lo : m₀ ≤ w₀.1 x :=
      (min_le_left _ _).trans (spatialMin_le hΩ.isBounded w₀.1 x)
    have hw₀1_hi : w₀.1 x ≤ M₀ :=
      (ContinuousMap.apply_le_norm w₀.1 x).trans (le_max_left _ _)
    have hw₀2_lo : m₀ ≤ w₀.2 x :=
      (min_le_right _ _).trans (spatialMin_le hΩ.isBounded w₀.2 x)
    have hw₀2_hi : w₀.2 x ≤ M₀ :=
      (ContinuousMap.apply_le_norm w₀.2 x).trans (le_max_right _ _)
    have hr1 : r ≤ m₀ / 2 := min_le_left _ _
    have hr2 : r ≤ 1 := min_le_right _ _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := lipschitzOnWith_afjSystemField_posBox hΩ J hJ_cont lam mu p q alpha beta
    (m₀ / 2) (M₀ + 1) (half_pos hm₀) hm₀M₀
  exact ⟨K, Metric.closedBall w₀ r, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds w₀ hr_pos),
    hK.mono hsub⟩

end PositiveBoxBounds

end Papers.arxiv_2512_13291
