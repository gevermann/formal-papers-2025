/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268,
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17268.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Dynamical System Models, Graphons, and Non-Vacuity Witnesses (Section 5)

This module formalizes the six graphon families (Section 5.2) and six dynamical system models
(Section 5.1) studied in *Dimensional reduction of dynamical systems on graphons*
(`arXiv:2503.17268v2`), together with almost-everywhere continuity, positive total mass, exact
weighted degree formulas, global Lipschitz bounds, and joint non-vacuity witnesses for the
standing assumptions (see `ModelsInvariance.lean` for bounded-domain Lipschitz and positive
invariance of all six models matching v2 Remark 5).

## Main declarations

- **Graphons (Section 5.2)**: `erGraphon`, `ringGraphon`, `smallWorldGraphon`, `powerLawGraphon`,
  `modularGraphon`, `bipartiteGraphon`, with `IsGraphonAEContinuous` and positive integral proofs.
- **Power-law weighted degree and cutoff note**: `graphonWeightedDegree_powerLawGraphon`,
  `powerLawWeightedDegreeFormula_counterexample`.
- **Dynamical system models (Section 5.1)**: `sisSelf`, `sisCoupling`, `doubleWellSelf`,
  `doubleWellCoupling`, `geneRegSelf`, `geneRegCoupling`, `glvSelf`, `glvCoupling`,
  `mutualisticSelf`, `mutualisticCoupling`, `wilsonCowanSelf`, `wilsonCowanCoupling`.
- **Lipschitz, spectral, and joint non-vacuity witnesses**: `isSelfLipschitz_sisSelf`,
  `isCouplingLipschitz_doubleWellCoupling`, `isSelfLipschitz_wilsonCowanSelf`,
  `isCouplingLipschitz_wilsonCowanCoupling`, `isGraphonEigenpair_erGraphon`,
  `witness_standing_hypotheses`, `witness_standing_hypotheses_er`,
  `witness_standing_hypotheses_powerLaw`.

## Source correspondence

- `arXiv_v2.tex` (`arXiv:2503.17268v2`):
  - Section 5.1: SIS (`\eqref{eq_21}`), coupled double-well (`\eqref{eq_22}`), gene-regulatory
    (`\eqref{eq_25}`), GLV (`\eqref{eq_51}`), mutualistic (`\eqref{eq_27}`), and Wilson-Cowan
    (`\eqref{eq_29}`).
  - Section 5.2: Erdős-Rényi, ring (`\eqref{eq_1**}`), small-world, power-law
    (`\eqref{eq:deg_distribution}`), modular, and bipartite graphons.

## Formalization notes

- For the power-law graphon $W(y, y') = \min\{C (y y')^\nu, 1\}$ with $0 < C < 1$ and $\nu < 0$,
  the weighted degree formula `\eqref{eq:deg_distribution}` is valid only for $y \ge C^{-1/\nu}$;
  for $y \le C^{-1/\nu}$ the exact weighted degree is $s(y) = 1$, witnessed by
  `powerLawWeightedDegreeFormula_counterexample`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.DenseGraphLimits
open scoped unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Measure-Zero Helpers for Almost-Everywhere Graphon Continuity -/

private lemma volume_subsingleton_unitInterval {s : Set I} (hs : s.Subsingleton) :
    (volume : Measure I) s = 0 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact measure_empty
  · exact measure_singleton x

private lemma measure_prod_fst_eq_null (c : ℝ) :
    ((volume : Measure I).prod (volume : Measure I)) {p : I × I | (p.1 : ℝ) = c} = 0 := by
  have hsub : {p : I × I | (p.1 : ℝ) = c} = {y : I | (y : ℝ) = c} ×ˢ Set.univ := by
    ext p
    simp
  rw [hsub, Measure.prod_prod]
  have hs : ({y : I | (y : ℝ) = c} : Set I).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
    Subtype.ext (hy₁.trans hy₂.symm)
  rw [volume_subsingleton_unitInterval hs, zero_mul]

private lemma measure_prod_snd_eq_null (c : ℝ) :
    ((volume : Measure I).prod (volume : Measure I)) {p : I × I | (p.2 : ℝ) = c} = 0 := by
  have hsub : {p : I × I | (p.2 : ℝ) = c} = Set.univ ×ˢ {y : I | (y : ℝ) = c} := by
    ext p
    simp
  rw [hsub, Measure.prod_prod]
  have hs : ({y : I | (y : ℝ) = c} : Set I).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦
    Subtype.ext (hy₁.trans hy₂.symm)
  rw [volume_subsingleton_unitInterval hs, mul_zero]

private lemma measure_prod_sub_eq_null (c : ℝ) :
    ((volume : Measure I).prod (volume : Measure I))
      {p : I × I | (p.1 : ℝ) - (p.2 : ℝ) = c} = 0 := by
  let s : Set (I × I) := {p : I × I | (p.1 : ℝ) - (p.2 : ℝ) = c}
  have hs_closed : IsClosed s :=
    isClosed_eq ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  rw [Measure.measure_prod_null hs_closed.measurableSet]
  refine Filter.Eventually.of_forall fun y ↦ ?_
  have hs_sub : (Prod.mk y ⁻¹' s).Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, s] at hy₁ hy₂
    exact Subtype.ext (by linarith)
  exact volume_subsingleton_unitInterval hs_sub

private lemma isGraphonAEContinuous_of_ne_line (W : Graphon I (volume : Measure I)) (γ : ℝ)
    (hcont : ∀ p : I × I, (p.1 : ℝ) ≠ γ → (p.2 : ℝ) ≠ γ →
      ContinuousAt (fun q : I × I ↦ W q.1 q.2) p) :
    IsGraphonAEContinuous W := by
  rw [isGraphonAEContinuous_iff, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_)
    (measure_union_null (measure_prod_fst_eq_null γ) (measure_prod_snd_eq_null γ))
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  exact hp (hcont p hnot.1 hnot.2)

private lemma setIntegral_rect_pos_le_graphon (W : Graphon I (volume : Measure I))
    {s t : Set I} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {c : ℝ} (hc : 0 < c) (hW : ∀ p ∈ s ×ˢ t, W p.1 p.2 = c)
    (hvs : 0 < (volume : Measure I).real s) (hvt : 0 < (volume : Measure I).real t) :
    0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) := by
  have hint : Integrable (fun p : I × I ↦ W p.1 p.2) (volume.prod volume) :=
    W.toSymmKernel.integrable_uncurry
  have hle : ∫ p in s ×ˢ t, W p.1 p.2 ∂(volume.prod volume) ≤
      ∫ p : I × I, W p.1 p.2 ∂(volume.prod volume) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun p ↦ W.nonneg p.1 p.2)
  have hrect : ∫ p in s ×ˢ t, W p.1 p.2 ∂(volume.prod volume) =
      (volume : Measure I).real s * (volume : Measure I).real t * c := by
    rw [setIntegral_congr_fun (hs.prod ht) hW, setIntegral_const, smul_eq_mul, measureReal_def,
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  rw [hrect] at hle
  exact lt_of_lt_of_le (mul_pos (mul_pos hvs hvt) hc) hle

/-! ### 2. Section 5.2 Graphon Families -/

section Graphons

/-- The Erdős-Rényi constant graphon $W(y, y') = p$ on $I^2$. -/
def erGraphon (p : I) : Graphon I (volume : Measure I) :=
  Graphon.const volume p

theorem erGraphon_def (p : I) : erGraphon p = Graphon.const volume p := by
  rw [erGraphon]

@[simp, grind =]
theorem erGraphon_apply (p : I) (y y' : I) : erGraphon p y y' = (p : ℝ) := by
  rw [erGraphon_def, Graphon.const_apply]

/-- The Erdős-Rényi graphon is continuous everywhere and hence a.e. continuous. -/
theorem isGraphonAEContinuous_erGraphon (p : I) : IsGraphonAEContinuous (erGraphon p) := by
  rw [isGraphonAEContinuous_iff]
  refine Filter.Eventually.of_forall fun q ↦ ?_
  simp only [erGraphon_apply]
  exact continuousAt_const

/-- The total integral of `erGraphon p` over $I^2$ equals $p$. -/
theorem integral_erGraphon (p : I) :
    ∫ q : I × I, erGraphon p q.1 q.2 ∂((volume : Measure I).prod (volume : Measure I)) =
      (p : ℝ) := by
  simp only [erGraphon_apply, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul]

/-- Positivity of the total integral of `erGraphon p` when $0 < p$. -/
theorem integral_erGraphon_pos {p : I} (hp : 0 < (p : ℝ)) :
    0 < ∫ q : I × I, erGraphon p q.1 q.2 ∂((volume : Measure I).prod (volume : Measure I)) := by
  rw [integral_erGraphon]
  exact hp

/-- The ring graphon $W_q(y, y') = \mathbf{1}_{\min\{|y - y'|, 1 - |y - y'|\} \le q}$ on $I^2$. -/
def ringGraphon (q : ℝ) : Graphon I (volume : Measure I) where
  toFun y y' := if min |(y : ℝ) - (y' : ℝ)| (1 - |(y : ℝ) - (y' : ℝ)|) ≤ q then 1 else 0
  symm' y y' := by simp only [abs_sub_comm]
  meas' := by
    have hd : Measurable fun p : I × I ↦
        min |(p.1 : ℝ) - (p.2 : ℝ)| (1 - |(p.1 : ℝ) - (p.2 : ℝ)|) :=
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).abs.min
        (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).abs) |>.measurable
    exact Measurable.ite (measurableSet_le hd measurable_const) measurable_const measurable_const
  bdd' := ⟨1, fun y y' ↦ by split_ifs <;> norm_num⟩
  mem01' y y' := by split_ifs <;> simp

@[simp, grind =]
theorem ringGraphon_apply (q : ℝ) (y y' : I) :
    ringGraphon q y y' =
      if min |(y : ℝ) - (y' : ℝ)| (1 - |(y : ℝ) - (y' : ℝ)|) ≤ q then 1 else 0 := by
  rw [ringGraphon]
  rfl

theorem ringGraphon_def (q : ℝ) :
    (ringGraphon q : I → I → ℝ) = fun (y y' : I) ↦
      if min |(y : ℝ) - (y' : ℝ)| (1 - |(y : ℝ) - (y' : ℝ)|) ≤ q then 1 else 0 := by
  funext y y'
  rw [ringGraphon_apply]

/-- The ring graphon is almost everywhere continuous on $I^2$, since its discontinuity set is
contained in four boundary segments of product measure zero. -/
theorem isGraphonAEContinuous_ringGraphon (q : ℝ) :
    IsGraphonAEContinuous (ringGraphon q) := by
  let d : I × I → ℝ := fun p ↦ min |(p.1 : ℝ) - (p.2 : ℝ)| (1 - |(p.1 : ℝ) - (p.2 : ℝ)|)
  have hd_cont : Continuous d :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).abs.min
      (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).abs)
  let bad : Set (I × I) :=
    {p : I × I | (p.1 : ℝ) - (p.2 : ℝ) = q} ∪
      {p : I × I | (p.1 : ℝ) - (p.2 : ℝ) = -q} ∪
      {p : I × I | (p.1 : ℝ) - (p.2 : ℝ) = 1 - q} ∪
      {p : I × I | (p.1 : ℝ) - (p.2 : ℝ) = -(1 - q)}
  have hbad_null : ((volume : Measure I).prod (volume : Measure I)) bad = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_prod_sub_eq_null q) (measure_prod_sub_eq_null (-q)))
      (measure_prod_sub_eq_null (1 - q))) (measure_prod_sub_eq_null (-(1 - q)))
  rw [isGraphonAEContinuous_iff, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hbad_null
  by_contra hp_not
  have hne : d p ≠ q := by
    intro heq
    apply hp_not
    dsimp only [d] at heq
    rcases min_cases |(p.1 : ℝ) - (p.2 : ℝ)| (1 - |(p.1 : ℝ) - (p.2 : ℝ)|) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have habs : |(p.1 : ℝ) - (p.2 : ℝ)| = q := hmin.symm.trans heq
      rcases abs_eq (by linarith [abs_nonneg ((p.1 : ℝ) - (p.2 : ℝ))] : 0 ≤ q) |>.mp habs with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
    · have habs : |(p.1 : ℝ) - (p.2 : ℝ)| = 1 - q := by linarith
      rcases abs_eq (by linarith [abs_nonneg ((p.1 : ℝ) - (p.2 : ℝ))] : 0 ≤ 1 - q) |>.mp habs with
        h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  rcases hne.lt_or_gt with hlt | hgt
  · have hopen : IsOpen {r : I × I | d r < q} := isOpen_lt hd_cont continuous_const
    have hev : (fun r : I × I ↦ ringGraphon q r.1 r.2) =ᶠ[nhds p] fun _ ↦ 1 := by
      filter_upwards [hopen.mem_nhds hlt] with r hr
      simp only [ringGraphon_apply]
      split_ifs with h
      · rfl
      · exact (h hr.le).elim
    exact hp ((continuousAt_const (y := (1 : ℝ))).congr_of_eventuallyEq hev)
  · have hopen : IsOpen {r : I × I | q < d r} := isOpen_lt continuous_const hd_cont
    have hev : (fun r : I × I ↦ ringGraphon q r.1 r.2) =ᶠ[nhds p] fun _ ↦ 0 := by
      filter_upwards [hopen.mem_nhds hgt] with r hr
      simp only [ringGraphon_apply]
      split_ifs with h
      · exact (not_le_of_gt hr h).elim
      · rfl
    exact hp ((continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hev)

/-- Positivity of the total integral of `ringGraphon q` when $0 < q$. -/
theorem integral_ringGraphon_pos {q : ℝ} (hq : 0 < q) :
    0 < ∫ p : I × I, ringGraphon q p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) := by
  let δ : ℝ := min q 1 / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    linarith [min_le_right q 1]
  have hδq : δ ≤ q := by
    dsimp only [δ]
    linarith [min_le_left q 1]
  let b : I := ⟨δ, hδ0.le, hδ1⟩
  let s : Set I := Iio b
  have hvs : 0 < (volume : Measure I).real s := by
    dsimp only [s]
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal hδ0.le]
    exact hδ0
  refine setIntegral_rect_pos_le_graphon (ringGraphon q) measurableSet_Iio measurableSet_Iio
    one_pos (fun p hp ↦ ?_) hvs hvs
  simp only [Set.mem_prod, Set.mem_Iio, ← Subtype.coe_lt_coe] at hp
  have habs : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ δ :=
    abs_sub_le_iff.mpr ⟨by linarith [p.2.2.1], by linarith [p.1.2.1]⟩
  have hle : min |(p.1 : ℝ) - (p.2 : ℝ)| (1 - |(p.1 : ℝ) - (p.2 : ℝ)|) ≤ q :=
    (min_le_left _ _).trans (habs.trans hδq)
  simp [ringGraphon_apply, hle]

/-- The small-world graphon $W(y, y') = (1 - p) W_q(y, y') + p (1 - W_q(y, y'))$ for
$0 \le p \le 1$. -/
def smallWorldGraphon (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ) :
    Graphon I (volume : Measure I) where
  toFun y y' := (1 - p) * ringGraphon q y y' + p * (1 - ringGraphon q y y')
  symm' y y' := by simp only [(ringGraphon q).symm]
  meas' := by
    have hW : Measurable fun r : I × I ↦ ringGraphon q r.1 r.2 := (ringGraphon q).measurable
    exact (measurable_const.mul hW).add (measurable_const.mul (measurable_const.sub hW))
  bdd' := ⟨1, fun y y' ↦ by
    have h0 := (ringGraphon q).nonneg y y'
    have h1 := (ringGraphon q).le_one y y'
    rw [abs_le]
    constructor <;> nlinarith⟩
  mem01' y y' := by
    have h0 := (ringGraphon q).nonneg y y'
    have h1 := (ringGraphon q).le_one y y'
    constructor <;> nlinarith

@[simp, grind =]
theorem smallWorldGraphon_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ) (y y' : I) :
    smallWorldGraphon p hp0 hp1 q y y' =
      (1 - p) * ringGraphon q y y' + p * (1 - ringGraphon q y y') := by
  rw [smallWorldGraphon]
  rfl

theorem smallWorldGraphon_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ) :
    (smallWorldGraphon p hp0 hp1 q : I → I → ℝ) = fun y y' ↦
      (1 - p) * ringGraphon q y y' + p * (1 - ringGraphon q y y') := by
  funext y y'
  rw [smallWorldGraphon_apply]

/-- At $p = 0$, the small-world graphon reduces to `ringGraphon q`. -/
theorem smallWorldGraphon_zero (q : ℝ) :
    smallWorldGraphon 0 le_rfl zero_le_one q = ringGraphon q := by
  ext y y'
  simp

/-- At $p = 1 / 2$, the small-world graphon reduces to the constant Erdős-Rényi graphon with
density $1 / 2$. -/
theorem smallWorldGraphon_half (q : ℝ) :
    smallWorldGraphon (1 / 2) (by norm_num) (by norm_num) q =
      erGraphon ⟨1 / 2, by norm_num, by norm_num⟩ := by
  ext y y'
  simp only [smallWorldGraphon_apply, erGraphon_apply]
  ring

/-- The small-world graphon is almost everywhere continuous on $I^2$. -/
theorem isGraphonAEContinuous_smallWorldGraphon (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (q : ℝ) :
    IsGraphonAEContinuous (smallWorldGraphon p hp0 hp1 q) := by
  rw [isGraphonAEContinuous_iff]
  filter_upwards [(isGraphonAEContinuous_iff (ringGraphon q)).mp
    (isGraphonAEContinuous_ringGraphon q)] with r hr
  have h1 : ContinuousAt (fun s : I × I ↦ (1 - p) * ringGraphon q s.1 s.2) r :=
    continuousAt_const.mul hr
  have h2 : ContinuousAt (fun s : I × I ↦ p * (1 - ringGraphon q s.1 s.2)) r :=
    continuousAt_const.mul (continuousAt_const.sub hr)
  simp only [smallWorldGraphon_apply]
  exact Filter.Tendsto.add h1 h2

/-- Positivity of the total integral of `smallWorldGraphon` when $0 \le p < 1$ and either
$0 < q$ or $0 < p$ (note that at the endpoint $p = 1$ with $q \ge 1/2$, the graphon vanishes
identically). -/
theorem integral_smallWorldGraphon_pos {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_lt : p < 1)
    (hpq : 0 < q ∨ 0 < p) :
    0 < ∫ r : I × I, smallWorldGraphon p hp0 hp1 q r.1 r.2
      ∂((volume : Measure I).prod (volume : Measure I)) := by
  rcases hpq with hq | hp
  · have hmono : ∫ r : I × I, (1 - p) * ringGraphon q r.1 r.2 ∂(volume.prod volume) ≤
        ∫ r : I × I, smallWorldGraphon p hp0 hp1 q r.1 r.2 ∂(volume.prod volume) := by
      refine integral_mono ((ringGraphon q).toSymmKernel.integrable_uncurry.const_mul (1 - p))
        (smallWorldGraphon p hp0 hp1 q).toSymmKernel.integrable_uncurry fun r ↦ ?_
      simp only [smallWorldGraphon_apply]
      nlinarith [(ringGraphon q).le_one r.1 r.2]
    rw [integral_const_mul] at hmono
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hp_lt) (integral_ringGraphon_pos hq)) hmono
  · let m : ℝ := min p (1 - p)
    have hm : 0 < m := lt_min hp (sub_pos.mpr hp_lt)
    have hle : ∫ _ : I × I, m ∂(volume.prod volume) ≤
        ∫ r : I × I, smallWorldGraphon p hp0 hp1 q r.1 r.2 ∂(volume.prod volume) := by
      refine integral_mono (integrable_const m)
        (smallWorldGraphon p hp0 hp1 q).toSymmKernel.integrable_uncurry fun r ↦ ?_
      simp only [smallWorldGraphon_apply, ringGraphon_apply]
      split_ifs <;> simp only [mul_one, mul_zero, sub_zero, sub_self, add_zero, zero_add]
      · exact min_le_right p (1 - p)
      · exact min_le_left p (1 - p)
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_mul] at hle
    exact lt_of_lt_of_le hm hle

/-- The power-law graphon $W(y, y') = \min\{C (y y')^\nu, 1\}$ for $0 < C < 1$ and $\nu < 0$,
extended continuously by $1$ on the boundary $y = 0$ or $y' = 0$. -/
def powerLawGraphon (C ν : ℝ) (_hC0 : 0 < C) (_hC1 : C < 1) (_hν : ν < 0) :
    Graphon I (volume : Measure I) where
  toFun y y' :=
    if (y : ℝ) = 0 ∨ (y' : ℝ) = 0 then 1 else min (C * ((y : ℝ) * (y' : ℝ)) ^ ν) 1
  symm' y y' := by
    by_cases hy : (y : ℝ) = 0 <;> by_cases hy' : (y' : ℝ) = 0 <;> simp [hy, hy', mul_comm]
  meas' := by
    have hm1 : MeasurableSet {p : I × I | (p.1 : ℝ) = 0 ∨ (p.2 : ℝ) = 0} :=
      ((measurable_subtype_coe.comp measurable_fst) (measurableSet_singleton 0)).union
        ((measurable_subtype_coe.comp measurable_snd) (measurableSet_singleton 0))
    have hm2 : Measurable fun p : I × I ↦ min (C * ((p.1 : ℝ) * (p.2 : ℝ)) ^ ν) 1 :=
      (measurable_const.mul (((measurable_subtype_coe.comp measurable_fst).mul
        (measurable_subtype_coe.comp measurable_snd)).pow_const ν)).min measurable_const
    exact Measurable.ite hm1 measurable_const hm2
  bdd' := ⟨1, fun y y' ↦ by
    split_ifs with h
    · norm_num
    · push Not at h
      have hpos : 0 ≤ C * ((y : ℝ) * (y' : ℝ)) ^ ν :=
        mul_nonneg _hC0.le (Real.rpow_nonneg (mul_nonneg y.2.1 y'.2.1) _)
      rw [abs_of_nonneg (le_min hpos zero_le_one)]
      exact min_le_right _ _⟩
  mem01' y y' := by
    split_ifs with h
    · exact ⟨zero_le_one, le_rfl⟩
    · have hpos : 0 ≤ C * ((y : ℝ) * (y' : ℝ)) ^ ν :=
        mul_nonneg _hC0.le (Real.rpow_nonneg (mul_nonneg y.2.1 y'.2.1) _)
      exact ⟨le_min hpos zero_le_one, min_le_right _ _⟩

@[simp, grind =]
theorem powerLawGraphon_apply (C ν : ℝ) (hC0 : 0 < C) (hC1 : C < 1) (hν : ν < 0) (y y' : I) :
    powerLawGraphon C ν hC0 hC1 hν y y' =
      if (y : ℝ) = 0 ∨ (y' : ℝ) = 0 then 1 else min (C * ((y : ℝ) * (y' : ℝ)) ^ ν) 1 := by
  rw [powerLawGraphon]
  rfl

theorem powerLawGraphon_def (C ν : ℝ) (hC0 : 0 < C) (hC1 : C < 1) (hν : ν < 0) :
    (powerLawGraphon C ν hC0 hC1 hν : I → I → ℝ) = fun (y y' : I) ↦
      if (y : ℝ) = 0 ∨ (y' : ℝ) = 0 then 1 else min (C * ((y : ℝ) * (y' : ℝ)) ^ ν) 1 := by
  funext y y'
  rw [powerLawGraphon_apply]

/-- Evaluation of `powerLawGraphon` on the interior $(0, 1]^2$. -/
theorem powerLawGraphon_apply_pos {C ν : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hν : ν < 0)
    {y y' : I} (hy : 0 < (y : ℝ)) (hy' : 0 < (y' : ℝ)) :
    powerLawGraphon C ν hC0 hC1 hν y y' = min (C * ((y : ℝ) * (y' : ℝ)) ^ ν) 1 := by
  simp [hy.ne', hy'.ne']

/-- Pointwise lower bound $C \le W(y, y')$ for the power-law graphon. -/
theorem le_powerLawGraphon {C ν : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hν : ν < 0) (y y' : I) :
    C ≤ powerLawGraphon C ν hC0 hC1 hν y y' := by
  rw [powerLawGraphon_apply]
  split_ifs with h
  · exact hC1.le
  · push Not at h
    have hy : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm h.1)
    have hy' : 0 < (y' : ℝ) := lt_of_le_of_ne y'.2.1 (Ne.symm h.2)
    have hprod_pos : 0 < (y : ℝ) * (y' : ℝ) := mul_pos hy hy'
    have hprod_le : (y : ℝ) * (y' : ℝ) ≤ 1 := by nlinarith [y.2.1, y.2.2, y'.2.1, y'.2.2]
    have hrpow : 1 ≤ ((y : ℝ) * (y' : ℝ)) ^ ν := by
      simpa using Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le hν.le
    exact le_min (by nlinarith) hC1.le

/-- The power-law graphon is continuous on $(0, 1]^2$ and hence a.e. continuous on $I^2$. -/
theorem isGraphonAEContinuous_powerLawGraphon (C ν : ℝ) (hC0 : 0 < C) (hC1 : C < 1)
    (hν : ν < 0) : IsGraphonAEContinuous (powerLawGraphon C ν hC0 hC1 hν) := by
  refine isGraphonAEContinuous_of_ne_line _ 0 fun p hp1 hp2 ↦ ?_
  have h1 : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hp1)
  have h2 : 0 < (p.2 : ℝ) := lt_of_le_of_ne p.2.2.1 (Ne.symm hp2)
  have hopen : IsOpen {q : I × I | 0 < (q.1 : ℝ) ∧ 0 < (q.2 : ℝ)} :=
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
  have hev : (fun q : I × I ↦ powerLawGraphon C ν hC0 hC1 hν q.1 q.2) =ᶠ[nhds p]
      fun q : I × I ↦ min (C * ((q.1 : ℝ) * (q.2 : ℝ)) ^ ν) 1 := by
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
    exact powerLawGraphon_apply_pos hC0 hC1 hν hq.1 hq.2
  have hmul : ContinuousAt (fun q : I × I ↦ (q.1 : ℝ) * (q.2 : ℝ)) p :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hrpow : ContinuousAt (fun q : I × I ↦ ((q.1 : ℝ) * (q.2 : ℝ)) ^ ν) p :=
    ContinuousAt.comp (g := fun x : ℝ ↦ x ^ ν)
      (Real.continuousAt_rpow_const ((p.1 : ℝ) * (p.2 : ℝ)) ν (Or.inl (mul_ne_zero hp1 hp2)))
      hmul
  have hcont : ContinuousAt (fun q : I × I ↦ min (C * ((q.1 : ℝ) * (q.2 : ℝ)) ^ ν) 1) p :=
    (continuousAt_const.mul hrpow).min continuousAt_const
  exact hcont.congr_of_eventuallyEq hev

/-- Positivity of the total integral of `powerLawGraphon`. -/
theorem integral_powerLawGraphon_pos {C ν : ℝ} (hC0 : 0 < C) (hC1 : C < 1) (hν : ν < 0) :
    0 < ∫ p : I × I, powerLawGraphon C ν hC0 hC1 hν p.1 p.2
      ∂((volume : Measure I).prod (volume : Measure I)) := by
  have hle : ∫ _ : I × I, C ∂(volume.prod volume) ≤
      ∫ p : I × I, powerLawGraphon C ν hC0 hC1 hν p.1 p.2 ∂(volume.prod volume) :=
    integral_mono (integrable_const C)
      (powerLawGraphon C ν hC0 hC1 hν).toSymmKernel.integrable_uncurry
      fun p ↦ le_powerLawGraphon hC0 hC1 hν p.1 p.2
  rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul] at hle
  exact lt_of_lt_of_le hC0 hle

/-- Exact piecewise formula for the weighted degree `graphonWeightedDegree` of the power-law
graphon when $0 < C < 1$ and $-1 < \nu < 0$:
- for $y \le C^{-1/\nu}$, $s(y) = 1$;
- for $C^{-1/\nu} \le y$, $s(y) = \frac{C^{-1/\nu} y^{-1} \nu + C y^\nu}{1 + \nu}$. -/
theorem graphonWeightedDegree_powerLawGraphon {C ν : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hν0 : -1 < ν) (hν1 : ν < 0) (y : I) :
    ((y : ℝ) ≤ C ^ (-1 / ν) →
      graphonWeightedDegree (powerLawGraphon C ν hC0 hC1 hν1) y = 1) ∧
    (C ^ (-1 / ν) ≤ (y : ℝ) →
      graphonWeightedDegree (powerLawGraphon C ν hC0 hC1 hν1) y =
        (C ^ (-1 / ν) * (y : ℝ)⁻¹ * ν + C * (y : ℝ) ^ ν) / (1 + ν)) := by
  let W := powerLawGraphon C ν hC0 hC1 hν1
  have hcutoff_pos : 0 < C ^ (-1 / ν) := Real.rpow_pos_of_pos hC0 (-1 / ν)
  have hcutoff_pow : (C ^ (-1 / ν)) ^ ν = C⁻¹ := by
    rw [← Real.rpow_mul hC0.le, show (-1 / ν) * ν = -1 by field_simp [hν1.ne], Real.rpow_neg_one]
  constructor
  · intro hy_le
    have hconst : ∀ y' : I, W y y' = 1 := fun y' ↦ by
      dsimp only [W]
      rw [powerLawGraphon_apply]
      split_ifs with h
      · rfl
      · push Not at h
        have hy : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1 (Ne.symm h.1)
        have hy' : 0 < (y' : ℝ) := lt_of_le_of_ne y'.2.1 (Ne.symm h.2)
        have hprod_pos : 0 < (y : ℝ) * (y' : ℝ) := mul_pos hy hy'
        have hprod_le : (y : ℝ) * (y' : ℝ) ≤ C ^ (-1 / ν) :=
          (mul_le_of_le_one_right hy.le y'.2.2).trans hy_le
        have hrpow : C⁻¹ ≤ ((y : ℝ) * (y' : ℝ)) ^ ν := by
          rw [← hcutoff_pow]
          exact Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le hν1.le
        exact min_eq_right (by nlinarith [mul_inv_cancel₀ hC0.ne'])
    rw [graphonWeightedDegree_def]
    simp only [show (fun y' : I ↦ powerLawGraphon C ν hC0 hC1 hν1 y y') = fun _ ↦ (1 : ℝ) from
      funext hconst, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  · intro hy_ge
    have hy0 : 0 < (y : ℝ) := lt_of_lt_of_le hcutoff_pos hy_ge
    let a : ℝ := C ^ (-1 / ν) * (y : ℝ)⁻¹
    have ha0 : 0 < a := mul_pos hcutoff_pos (inv_pos.mpr hy0)
    have ha1 : a ≤ 1 := by
      dsimp only [a]
      calc C ^ (-1 / ν) * (y : ℝ)⁻¹ ≤ (y : ℝ) * (y : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hy_ge (inv_nonneg.mpr hy0.le)
        _ = 1 := mul_inv_cancel₀ hy0.ne'
    let g : ℝ → ℝ := fun t ↦ if t ≤ a then 1 else C * (y : ℝ) ^ ν * t ^ ν
    have hg_eq : ∀ y' : I, W y y' = g (y' : ℝ) := fun y' ↦ by
      by_cases hy'0 : (y' : ℝ) = 0
      · dsimp only [W, g]
        rw [powerLawGraphon_apply]
        simp [hy'0, ha0.le]
      · have hy' : 0 < (y' : ℝ) := lt_of_le_of_ne y'.2.1 (Ne.symm hy'0)
        dsimp only [W, g]
        rw [powerLawGraphon_apply_pos hC0 hC1 hν1 hy0 hy']
        split_ifs with hta
        · have hprod_pos : 0 < (y : ℝ) * (y' : ℝ) := mul_pos hy0 hy'
          have hprod_le : (y : ℝ) * (y' : ℝ) ≤ C ^ (-1 / ν) := by
            calc (y : ℝ) * (y' : ℝ) ≤ (y : ℝ) * a := mul_le_mul_of_nonneg_left hta hy0.le
              _ = C ^ (-1 / ν) := by dsimp only [a]; field_simp
          have hrpow : C⁻¹ ≤ ((y : ℝ) * (y' : ℝ)) ^ ν := by
            rw [← hcutoff_pow]
            exact Real.rpow_le_rpow_of_nonpos hprod_pos hprod_le hν1.le
          exact min_eq_right (by nlinarith [mul_inv_cancel₀ hC0.ne'])
        · have hta' : a < (y' : ℝ) := lt_of_not_ge hta
          have hprod_gt : C ^ (-1 / ν) < (y : ℝ) * (y' : ℝ) := by
            calc C ^ (-1 / ν) = (y : ℝ) * a := by dsimp only [a]; field_simp
              _ < (y : ℝ) * (y' : ℝ) := mul_lt_mul_of_pos_left hta' hy0
          have hrpow : ((y : ℝ) * (y' : ℝ)) ^ ν < C⁻¹ := by
            rw [← hcutoff_pow]
            exact Real.rpow_lt_rpow_of_neg hcutoff_pos hprod_gt hν1
          have hlt1 : C * ((y : ℝ) * (y' : ℝ)) ^ ν < 1 := by
            calc C * ((y : ℝ) * (y' : ℝ)) ^ ν < C * C⁻¹ := mul_lt_mul_of_pos_left hrpow hC0
              _ = 1 := mul_inv_cancel₀ hC0.ne'
          rw [min_eq_left hlt1.le, Real.mul_rpow hy0.le hy'.le, mul_assoc]
    have hdeg_int : graphonWeightedDegree W y = ∫ t in (0 : ℝ)..1, g t := by
      rw [graphonWeightedDegree_def]
      calc ∫ y' : I, W y y' = ∫ y' : I, g (y' : ℝ) :=
            integral_congr_ae (Filter.Eventually.of_forall hg_eq)
        _ = ∫ t in (0 : ℝ)..1, g t := (TauCeti.intervalIntegral_eq_integral_unitInterval g).symm
    have hint1 : IntervalIntegrable g volume 0 a := by
      have hc : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 a :=
        intervalIntegrable_const
      refine hc.congr fun t ht ↦ ?_
      rw [uIoc_of_le ha0.le] at ht
      dsimp only [g]
      split_ifs with h
      · rfl
      · exact (h ht.2).elim
    have hint2 : IntervalIntegrable g volume a 1 := by
      refine ((intervalIntegral.intervalIntegrable_rpow' hν0).const_mul
        (C * (y : ℝ) ^ ν)).congr fun t ht ↦ ?_
      rw [uIoc_of_le ha1] at ht
      dsimp only [g]
      split_ifs with h
      · exact (not_le_of_gt ht.1 h).elim
      · rfl
    have hsplit : ∫ t in (0 : ℝ)..1, g t =
        (∫ t in (0 : ℝ)..a, g t) + ∫ t in a..1, g t :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hI1 : ∫ t in (0 : ℝ)..a, g t = a := by
      have hcon : ∫ t in (0 : ℝ)..a, g t = ∫ _ in (0 : ℝ)..a, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le ha0.le] at ht
        dsimp only [g]
        split_ifs with h
        · rfl
        · exact (h ht.2).elim
      rw [hcon, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hI2 : ∫ t in a..1, g t =
        C * (y : ℝ) ^ ν * ((1 - a ^ (ν + 1)) / (ν + 1)) := by
      have hcon : ∫ t in a..1, g t = ∫ t in a..1, C * (y : ℝ) ^ ν * t ^ ν := by
        rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ha1]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        dsimp only [g]
        split_ifs with h
        · exact (not_le_of_gt ht.1 h).elim
        · rfl
      rw [hcon, intervalIntegral.integral_const_mul, integral_rpow (Or.inl hν0), Real.one_rpow]
    have ha_pow : C * (y : ℝ) ^ ν * a ^ (ν + 1) = a := by
      have h1 : a ^ (ν + 1) = (C ^ (-1 / ν)) ^ (ν + 1) * ((y : ℝ)⁻¹) ^ (ν + 1) :=
        Real.mul_rpow hcutoff_pos.le (inv_nonneg.mpr hy0.le)
      have h2 : (C ^ (-1 / ν)) ^ (ν + 1) = C⁻¹ * C ^ (-1 / ν) := by
        rw [← Real.rpow_mul hC0.le,
          show (-1 / ν) * (ν + 1) = -1 + (-1 / ν) by field_simp [hν1.ne]; ring,
          Real.rpow_add hC0, Real.rpow_neg_one]
      have h3 : ((y : ℝ)⁻¹) ^ (ν + 1) = ((y : ℝ) ^ ν)⁻¹ * (y : ℝ)⁻¹ := by
        rw [Real.inv_rpow hy0.le, Real.rpow_add hy0, Real.rpow_one, mul_inv]
      rw [h1, h2, h3]
      have hy_rpow_ne : (y : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hy0 ν).ne'
      dsimp only [a]
      field_simp [hC0.ne', hy_rpow_ne, hy0.ne']
    have hnu1 : ν + 1 ≠ 0 := by linarith
    rw [hdeg_int, hsplit, hI1, hI2]
    calc a + C * (y : ℝ) ^ ν * ((1 - a ^ (ν + 1)) / (ν + 1))
        = a + (C * (y : ℝ) ^ ν - C * (y : ℝ) ^ ν * a ^ (ν + 1)) / (ν + 1) := by ring
      _ = a + (C * (y : ℝ) ^ ν - a) / (ν + 1) := by rw [ha_pow]
      _ = (a * ν + C * (y : ℝ) ^ ν) / (1 + ν) := by
          have hnu1' : 1 + ν ≠ 0 := by linarith
          field_simp [hnu1, hnu1']
          ring

/-- Counterexample showing that the power-law weighted degree formula
`\eqref{eq:deg_distribution}` fails below the cutoff $y = C^{-1/\nu}$: for $C = 1/2$, $\nu = -1/5$,
and $y = 1/1024 \le 1/32 = C^{-1/\nu}$, the actual weighted degree is $1$ whereas the printed
formula evaluates to $-11/2 \ne 1$. -/
theorem powerLawWeightedDegreeFormula_counterexample :
    let C : ℝ := 1 / 2
    let ν : ℝ := -1 / 5
    let y : I := ⟨1 / 1024, by norm_num, by norm_num⟩
    have hC0 : 0 < C := by norm_num
    have hC1 : C < 1 := by norm_num
    have hν1 : ν < 0 := by norm_num
    graphonWeightedDegree (powerLawGraphon C ν hC0 hC1 hν1) y = 1 ∧
      (C ^ (-1 / ν) * (y : ℝ)⁻¹ * ν + C * (y : ℝ) ^ ν) / (1 + ν) = -11 / 2 ∧
      (C ^ (-1 / ν) * (y : ℝ)⁻¹ * ν + C * (y : ℝ) ^ ν) / (1 + ν) ≠
        graphonWeightedDegree (powerLawGraphon C ν hC0 hC1 hν1) y := by
  intro C ν y hC0 hC1 hν1
  have hν0 : -1 < ν := by norm_num
  have hcut : C ^ (-1 / ν) = 1 / 32 := by
    have hexp : -1 / ν = (5 : ℕ) := by norm_num [ν]
    rw [hexp, Real.rpow_natCast]
    norm_num [C]
  have hy_pow : (y : ℝ) ^ ν = 4 := by
    have hy_eq : (y : ℝ) = (4 : ℝ) ^ (-5 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num [y]
    rw [hy_eq, ← Real.rpow_mul (by norm_num)]
    norm_num [ν]
  have hdeg : graphonWeightedDegree (powerLawGraphon C ν hC0 hC1 hν1) y = 1 :=
    (graphonWeightedDegree_powerLawGraphon hC0 hC1 hν0 hν1 y).1 (by rw [hcut]; norm_num [y])
  have hval : (C ^ (-1 / ν) * (y : ℝ)⁻¹ * ν + C * (y : ℝ) ^ ν) / (1 + ν) = -11 / 2 := by
    rw [hcut, hy_pow]
    norm_num [C, ν, y]
  refine ⟨hdeg, hval, ?_⟩
  rw [hdeg, hval]
  norm_num

/-- The two-community modular graphon taking value $p_{\mathrm{in}}$ on $[0, \gamma)^2 \cup
[\gamma, 1]^2$ and $p_{\mathrm{out}}$ on the off-diagonal blocks. -/
def modularGraphon (γ : ℝ) (pIn pOut : I) : Graphon I (volume : Measure I) where
  toFun y y' :=
    if ((y : ℝ) < γ ∧ (y' : ℝ) < γ) ∨ (γ ≤ (y : ℝ) ∧ γ ≤ (y' : ℝ)) then (pIn : ℝ)
    else (pOut : ℝ)
  symm' y y' := by simp only [and_comm]
  meas' := by
    have h1 : MeasurableSet {p : I × I | (p.1 : ℝ) < γ} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
    have h2 : MeasurableSet {p : I × I | (p.2 : ℝ) < γ} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const
    have h3 : MeasurableSet {p : I × I | γ ≤ (p.1 : ℝ)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    have h4 : MeasurableSet {p : I × I | γ ≤ (p.2 : ℝ)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd)
    exact Measurable.ite ((h1.inter h2).union (h3.inter h4)) measurable_const measurable_const
  bdd' := ⟨1, fun y y' ↦ by
    split_ifs
    · rw [abs_of_nonneg pIn.2.1]; exact pIn.2.2
    · rw [abs_of_nonneg pOut.2.1]; exact pOut.2.2⟩
  mem01' y y' := by split_ifs <;> [exact pIn.2; exact pOut.2]

@[simp, grind =]
theorem modularGraphon_apply (γ : ℝ) (pIn pOut : I) (y y' : I) :
    modularGraphon γ pIn pOut y y' =
      if ((y : ℝ) < γ ∧ (y' : ℝ) < γ) ∨ (γ ≤ (y : ℝ) ∧ γ ≤ (y' : ℝ)) then (pIn : ℝ)
      else (pOut : ℝ) := by
  rw [modularGraphon]
  rfl

theorem modularGraphon_def (γ : ℝ) (pIn pOut : I) :
    (modularGraphon γ pIn pOut : I → I → ℝ) = fun (y y' : I) ↦
      if ((y : ℝ) < γ ∧ (y' : ℝ) < γ) ∨ (γ ≤ (y : ℝ) ∧ γ ≤ (y' : ℝ)) then (pIn : ℝ)
      else (pOut : ℝ) := by
  funext y y'
  rw [modularGraphon_apply]

/-- The modular graphon is continuous on the four open quadrants off $\{y = \gamma\} \cup
\{y' = \gamma\}$ and hence a.e. continuous on $I^2$. -/
theorem isGraphonAEContinuous_modularGraphon (γ : ℝ) (pIn pOut : I) :
    IsGraphonAEContinuous (modularGraphon γ pIn pOut) := by
  refine isGraphonAEContinuous_of_ne_line _ γ fun p hp1 hp2 ↦ ?_
  rcases hp1.lt_or_gt with h1 | h1 <;> rcases hp2.lt_or_gt with h2 | h2
  · have hopen : IsOpen {q : I × I | (q.1 : ℝ) < γ ∧ (q.2 : ℝ) < γ} :=
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine (continuousAt_const (y := (pIn : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
    simp [hq.1, hq.2]
  · have hopen : IsOpen {q : I × I | (q.1 : ℝ) < γ ∧ γ < (q.2 : ℝ)} :=
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    refine (continuousAt_const (y := (pOut : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
    simp [not_lt_of_gt hq.2, not_le_of_gt hq.1]
  · have hopen : IsOpen {q : I × I | γ < (q.1 : ℝ) ∧ (q.2 : ℝ) < γ} :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine (continuousAt_const (y := (pOut : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
    simp [not_lt_of_gt hq.1, not_le_of_gt hq.2]
  · have hopen : IsOpen {q : I × I | γ < (q.1 : ℝ) ∧ γ < (q.2 : ℝ)} :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    refine (continuousAt_const (y := (pIn : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
    simp [hq.1.le, hq.2.le]

/-- Positivity of the total integral of `modularGraphon` when $\gamma \in (0, 1)$ and at least one
block density is positive. -/
theorem integral_modularGraphon_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {pIn pOut : I}
    (hp : 0 < (pIn : ℝ) ∨ 0 < (pOut : ℝ)) :
    0 < ∫ p : I × I, modularGraphon γ pIn pOut p.1 p.2
      ∂((volume : Measure I).prod (volume : Measure I)) := by
  let b : I := ⟨γ, hγ0.le, hγ1.le⟩
  let s : Set I := Iio b
  let t : Set I := Ici b
  have hvs : 0 < (volume : Measure I).real s := by
    dsimp only [s]
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal hγ0.le]
    exact hγ0
  have hvt : 0 < (volume : Measure I).real t := by
    dsimp only [t]
    rw [measureReal_def, unitInterval.volume_Ici, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le)]
    exact sub_pos.mpr hγ1
  rcases hp with hIn | hOut
  · refine setIntegral_rect_pos_le_graphon (modularGraphon γ pIn pOut) measurableSet_Iio
      measurableSet_Iio hIn (fun p hp ↦ ?_) hvs hvs
    simp only [Set.mem_prod, Set.mem_Iio, ← Subtype.coe_lt_coe] at hp
    have h1 : (p.1 : ℝ) < γ := hp.1
    have h2 : (p.2 : ℝ) < γ := hp.2
    simp [h1, h2]
  · refine setIntegral_rect_pos_le_graphon (modularGraphon γ pIn pOut) measurableSet_Iio
      measurableSet_Ici hOut (fun p hp ↦ ?_) hvs hvt
    simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Ici, ← Subtype.coe_lt_coe,
      ← Subtype.coe_le_coe] at hp
    have h1 : (p.1 : ℝ) < γ := hp.1
    have h2 : γ ≤ (p.2 : ℝ) := hp.2
    simp [not_lt_of_ge h2, not_le_of_gt h1]

/-- The bipartite graphon taking value $p$ when one coordinate lies in $[0, \gamma)$ and the other
lies in $[\gamma, 1]$, and $0$ on the diagonal blocks. -/
def bipartiteGraphon (γ : ℝ) (p : I) : Graphon I (volume : Measure I) where
  toFun y y' :=
    if ((y : ℝ) < γ ∧ γ ≤ (y' : ℝ)) ∨ ((y' : ℝ) < γ ∧ γ ≤ (y : ℝ)) then (p : ℝ) else 0
  symm' y y' := by simp only [or_comm]
  meas' := by
    have h1 : MeasurableSet {q : I × I | (q.1 : ℝ) < γ} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
    have h2 : MeasurableSet {q : I × I | γ ≤ (q.2 : ℝ)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd)
    have h3 : MeasurableSet {q : I × I | (q.2 : ℝ) < γ} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const
    have h4 : MeasurableSet {q : I × I | γ ≤ (q.1 : ℝ)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    exact Measurable.ite ((h1.inter h2).union (h3.inter h4)) measurable_const measurable_const
  bdd' := ⟨1, fun y y' ↦ by
    split_ifs
    · rw [abs_of_nonneg p.2.1]; exact p.2.2
    · norm_num⟩
  mem01' y y' := by split_ifs <;> [exact p.2; exact ⟨le_rfl, zero_le_one⟩]

@[simp, grind =]
theorem bipartiteGraphon_apply (γ : ℝ) (p : I) (y y' : I) :
    bipartiteGraphon γ p y y' =
      if ((y : ℝ) < γ ∧ γ ≤ (y' : ℝ)) ∨ ((y' : ℝ) < γ ∧ γ ≤ (y : ℝ)) then (p : ℝ) else 0 := by
  rw [bipartiteGraphon]
  rfl

theorem bipartiteGraphon_def (γ : ℝ) (p : I) :
    (bipartiteGraphon γ p : I → I → ℝ) = fun (y y' : I) ↦
      if ((y : ℝ) < γ ∧ γ ≤ (y' : ℝ)) ∨ ((y' : ℝ) < γ ∧ γ ≤ (y : ℝ)) then (p : ℝ) else 0 := by
  funext y y'
  rw [bipartiteGraphon_apply]

/-- The bipartite graphon is a.e. continuous on $I^2$. -/
theorem isGraphonAEContinuous_bipartiteGraphon (γ : ℝ) (p : I) :
    IsGraphonAEContinuous (bipartiteGraphon γ p) := by
  refine isGraphonAEContinuous_of_ne_line _ γ fun q hq1 hq2 ↦ ?_
  rcases hq1.lt_or_gt with h1 | h1 <;> rcases hq2.lt_or_gt with h2 | h2
  · have hopen : IsOpen {r : I × I | (r.1 : ℝ) < γ ∧ (r.2 : ℝ) < γ} :=
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with r hr
    simp [not_le_of_gt hr.1, not_le_of_gt hr.2]
  · have hopen : IsOpen {r : I × I | (r.1 : ℝ) < γ ∧ γ < (r.2 : ℝ)} :=
      (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    refine (continuousAt_const (y := (p : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with r hr
    simp [hr.1, hr.2.le]
  · have hopen : IsOpen {r : I × I | γ < (r.1 : ℝ) ∧ (r.2 : ℝ) < γ} :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine (continuousAt_const (y := (p : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with r hr
    simp [hr.2, hr.1.le]
  · have hopen : IsOpen {r : I × I | γ < (r.1 : ℝ) ∧ γ < (r.2 : ℝ)} :=
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with r hr
    simp [not_lt_of_gt hr.1, not_lt_of_gt hr.2]

/-- Positivity of the total integral of `bipartiteGraphon` when $\gamma \in (0, 1)$ and $0 < p$. -/
theorem integral_bipartiteGraphon_pos {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {p : I}
    (hp : 0 < (p : ℝ)) :
    0 < ∫ q : I × I, bipartiteGraphon γ p q.1 q.2
      ∂((volume : Measure I).prod (volume : Measure I)) := by
  let b : I := ⟨γ, hγ0.le, hγ1.le⟩
  let s : Set I := Iio b
  let t : Set I := Ici b
  have hvs : 0 < (volume : Measure I).real s := by
    dsimp only [s]
    rw [measureReal_def, unitInterval.volume_Iio, ENNReal.toReal_ofReal hγ0.le]
    exact hγ0
  have hvt : 0 < (volume : Measure I).real t := by
    dsimp only [t]
    rw [measureReal_def, unitInterval.volume_Ici, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ1.le)]
    exact sub_pos.mpr hγ1
  refine setIntegral_rect_pos_le_graphon (bipartiteGraphon γ p) measurableSet_Iio measurableSet_Ici
    hp (fun q hq ↦ ?_) hvs hvt
  simp only [Set.mem_prod, Set.mem_Iio, Set.mem_Ici, ← Subtype.coe_lt_coe,
    ← Subtype.coe_le_coe] at hq
  have h1 : (q.1 : ℝ) < γ := hq.1
  have h2 : γ ≤ (q.2 : ℝ) := hq.2
  simp [h1, h2]

end Graphons

/-! ### 3. Section 5.1 Dynamical System Models -/

section DynamicalModels

/-- Self-dynamics for the SIS epidemic model `\eqref{eq_21}`: $f(x) = -\mu x$. -/
def sisSelf (μ x : ℝ) : ℝ := -μ * x

theorem sisSelf_def (μ : ℝ) : sisSelf μ = fun x ↦ -μ * x := by
  funext x
  rw [sisSelf]

@[simp, grind =]
theorem sisSelf_apply (μ x : ℝ) : sisSelf μ x = -μ * x := by
  rw [sisSelf]

/-- Coupling function for the SIS epidemic model `\eqref{eq_21}`: $G(x, x') = D (1 - x) x'$. -/
def sisCoupling (D x x' : ℝ) : ℝ := D * (1 - x) * x'

theorem sisCoupling_def (D : ℝ) : sisCoupling D = fun x x' ↦ D * (1 - x) * x' := by
  funext x x'
  rw [sisCoupling]

@[simp, grind =]
theorem sisCoupling_apply (D x x' : ℝ) : sisCoupling D x x' = D * (1 - x) * x' := by
  rw [sisCoupling]

/-- Self-dynamics for the coupled double-well model `\eqref{eq_22}`:
$f(x) = -(x - r_1)(x - r_2)(x - r_3)$. -/
def doubleWellSelf (r₁ r₂ r₃ x : ℝ) : ℝ := -(x - r₁) * (x - r₂) * (x - r₃)

theorem doubleWellSelf_def (r₁ r₂ r₃ : ℝ) :
    doubleWellSelf r₁ r₂ r₃ = fun x ↦ -(x - r₁) * (x - r₂) * (x - r₃) := by
  funext x
  rw [doubleWellSelf]

@[simp, grind =]
theorem doubleWellSelf_apply (r₁ r₂ r₃ x : ℝ) :
    doubleWellSelf r₁ r₂ r₃ x = -(x - r₁) * (x - r₂) * (x - r₃) := by
  rw [doubleWellSelf]

/-- Coupling function for the coupled double-well model `\eqref{eq_22}`: $G(x, x') = D x'$. -/
def doubleWellCoupling (D _x x' : ℝ) : ℝ := D * x'

theorem doubleWellCoupling_def (D : ℝ) : doubleWellCoupling D = fun _x x' ↦ D * x' := by
  funext x x'
  rw [doubleWellCoupling]

@[simp, grind =]
theorem doubleWellCoupling_apply (D x x' : ℝ) : doubleWellCoupling D x x' = D * x' := by
  rw [doubleWellCoupling]

/-- Self-dynamics for the gene-regulatory model `\eqref{eq_25}` with $f = 1$: $f(x) = -B x$. -/
def geneRegSelf (B x : ℝ) : ℝ := -B * x

theorem geneRegSelf_def (B : ℝ) : geneRegSelf B = fun x ↦ -B * x := by
  funext x
  rw [geneRegSelf]

@[simp, grind =]
theorem geneRegSelf_apply (B x : ℝ) : geneRegSelf B x = -B * x := by
  rw [geneRegSelf]

/-- Coupling function for the gene-regulatory model `\eqref{eq_25}` with $h = 2$:
$G(x, x') = \frac{D x^2}{1 + (x')^2}$. -/
def geneRegCoupling (D x x' : ℝ) : ℝ := D * x ^ 2 / (1 + x' ^ 2)

theorem geneRegCoupling_def (D : ℝ) :
    geneRegCoupling D = fun x x' ↦ D * x ^ 2 / (1 + x' ^ 2) := by
  funext x x'
  rw [geneRegCoupling]

@[simp, grind =]
theorem geneRegCoupling_apply (D x x' : ℝ) :
    geneRegCoupling D x x' = D * x ^ 2 / (1 + x' ^ 2) := by
  rw [geneRegCoupling]

/-- Self-dynamics for the generalized Lotka-Volterra model `\eqref{eq_51}`:
$f(x) = \tilde{\alpha} x - c x^2$. -/
def glvSelf (αTilde c x : ℝ) : ℝ := αTilde * x - c * x ^ 2

theorem glvSelf_def (αTilde c : ℝ) : glvSelf αTilde c = fun x ↦ αTilde * x - c * x ^ 2 := by
  funext x
  rw [glvSelf]

@[simp, grind =]
theorem glvSelf_apply (αTilde c x : ℝ) : glvSelf αTilde c x = αTilde * x - c * x ^ 2 := by
  rw [glvSelf]

/-- Coupling function for the generalized Lotka-Volterra model `\eqref{eq_51}`:
$G(x, x') = D x x'$. -/
def glvCoupling (D x x' : ℝ) : ℝ := D * x * x'

theorem glvCoupling_def (D : ℝ) : glvCoupling D = fun x x' ↦ D * x * x' := by
  funext x x'
  rw [glvCoupling]

@[simp, grind =]
theorem glvCoupling_apply (D x x' : ℝ) : glvCoupling D x x' = D * x * x' := by
  rw [glvCoupling]

/-- Self-dynamics for the mutualistic ecological model `\eqref{eq_27}`:
$f(x) = B + x (1 - x / K) (x / \tilde{C} - 1)$. -/
def mutualisticSelf (B K cTilde x : ℝ) : ℝ := B + x * (1 - x / K) * (x / cTilde - 1)

theorem mutualisticSelf_def (B K cTilde : ℝ) :
    mutualisticSelf B K cTilde = fun x ↦ B + x * (1 - x / K) * (x / cTilde - 1) := by
  funext x
  rw [mutualisticSelf]

@[simp, grind =]
theorem mutualisticSelf_apply (B K cTilde x : ℝ) :
    mutualisticSelf B K cTilde x = B + x * (1 - x / K) * (x / cTilde - 1) := by
  rw [mutualisticSelf]

/-- Coupling function for the mutualistic ecological model `\eqref{eq_27}`:
$G(x, x') = \frac{D x x'}{\tilde{D} + E x + H x'}$. -/
def mutualisticCoupling (D dTilde E H x x' : ℝ) : ℝ :=
  D * x * x' / (dTilde + E * x + H * x')

theorem mutualisticCoupling_def (D dTilde E H : ℝ) :
    mutualisticCoupling D dTilde E H = fun x x' ↦ D * x * x' / (dTilde + E * x + H * x') := by
  funext x x'
  rw [mutualisticCoupling]

@[simp, grind =]
theorem mutualisticCoupling_apply (D dTilde E H x x' : ℝ) :
    mutualisticCoupling D dTilde E H x x' = D * x * x' / (dTilde + E * x + H * x') := by
  rw [mutualisticCoupling]

/-- Self-dynamics for the Wilson-Cowan neural model `\eqref{eq_29}`: $f(x) = -x$. -/
def wilsonCowanSelf (x : ℝ) : ℝ := -x

theorem wilsonCowanSelf_def : wilsonCowanSelf = fun x ↦ -x := by
  funext x
  rw [wilsonCowanSelf]

@[simp, grind =]
theorem wilsonCowanSelf_apply (x : ℝ) : wilsonCowanSelf x = -x := by
  rw [wilsonCowanSelf]

/-- Coupling function for the Wilson-Cowan neural model `\eqref{eq_29}`:
$G(x, x') = \frac{D}{1 + \exp(\mu - \delta x')}$. -/
def wilsonCowanCoupling (D μ δ _x x' : ℝ) : ℝ := D / (1 + Real.exp (μ - δ * x'))

theorem wilsonCowanCoupling_def (D μ δ : ℝ) :
    wilsonCowanCoupling D μ δ = fun _x x' ↦ D / (1 + Real.exp (μ - δ * x')) := by
  funext x x'
  rw [wilsonCowanCoupling]

@[simp, grind =]
theorem wilsonCowanCoupling_apply (D μ δ x x' : ℝ) :
    wilsonCowanCoupling D μ δ x x' = D / (1 + Real.exp (μ - δ * x')) := by
  rw [wilsonCowanCoupling]

/-! ### 4. Global Lipschitz, Spectral, and Joint Non-Vacuity Theorems -/

/-- `sisSelf μ` satisfies `IsSelfLipschitz` with constant `|μ|`. -/
theorem isSelfLipschitz_sisSelf (μ : ℝ) : IsSelfLipschitz (sisSelf μ) |μ| := by
  rw [isSelfLipschitz_iff]
  intro x x'
  simp only [sisSelf_apply]
  rw [show -μ * x - -μ * x' = (-μ) * (x - x') by ring, abs_mul, abs_neg]

/-- `geneRegSelf B` satisfies `IsSelfLipschitz` with constant `|B|`. -/
theorem isSelfLipschitz_geneRegSelf (B : ℝ) : IsSelfLipschitz (geneRegSelf B) |B| := by
  simpa only [geneRegSelf_def, sisSelf_def] using isSelfLipschitz_sisSelf B

/-- `doubleWellCoupling D` satisfies `IsCouplingLipschitz` with constant `|D|`. -/
theorem isCouplingLipschitz_doubleWellCoupling (D : ℝ) :
    IsCouplingLipschitz (doubleWellCoupling D) |D| := by
  rw [isCouplingLipschitz_iff]
  intro x₁ y₁ x₂ y₂
  simp only [doubleWellCoupling_apply]
  rw [show D * y₁ - D * y₂ = D * (y₁ - y₂) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg D)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- `wilsonCowanSelf` satisfies `IsSelfLipschitz` with constant `1`. -/
theorem isSelfLipschitz_wilsonCowanSelf : IsSelfLipschitz wilsonCowanSelf 1 := by
  rw [isSelfLipschitz_iff]
  intro x x'
  simp only [wilsonCowanSelf_apply]
  rw [show -x - -x' = -(x - x') by ring, abs_neg, one_mul]

/-- `wilsonCowanCoupling D μ δ` satisfies `IsCouplingLipschitz` with sharp constant
`|D| * |δ| / 4`. -/
theorem isCouplingLipschitz_wilsonCowanCoupling (D μ δ : ℝ) :
    IsCouplingLipschitz (wilsonCowanCoupling D μ δ) (|D| * |δ| / 4) := by
  let φ : ℝ → ℝ := fun t ↦ D / (1 + Real.exp (μ - δ * t))
  have hderiv : ∀ t : ℝ,
      HasDerivAt φ (D * δ * Real.exp (μ - δ * t) / (1 + Real.exp (μ - δ * t)) ^ 2) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ μ - δ * s) (-δ) t := by
      have h := ((hasDerivAt_id' t).const_mul δ).const_sub μ
      convert h using 1
      ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ - δ * s))
        (Real.exp (μ - δ * t) * (-δ)) t := hlin.exp
    have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (μ - δ * s))
        (Real.exp (μ - δ * t) * (-δ)) t := by
      simpa using hexp.const_add (1 : ℝ)
    have hne : 1 + Real.exp (μ - δ * t) ≠ 0 := by positivity
    have hq := (hasDerivAt_const t D).fun_div hden hne
    convert hq using 1
    ring
  have hdiff : Differentiable ℝ φ := fun t ↦ (hderiv t).differentiableAt
  let L : NNReal := ⟨|D| * |δ| / 4, by positivity⟩
  have hbound : ∀ t : ℝ, ‖deriv φ t‖₊ ≤ L := fun t ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv t).deriv]
    dsimp only [L]
    let e : ℝ := Real.exp (μ - δ * t)
    have he0 : 0 < e := Real.exp_pos _
    have hden0 : 0 < (1 + e) ^ 2 := by positivity
    have hnorm : ‖D * δ * e / (1 + e) ^ 2‖ = |D| * |δ| * (e / (1 + e) ^ 2) := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos he0, abs_of_pos hden0]
      ring
    have hq4 : e / (1 + e) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden0 (by norm_num)]
      nlinarith [sq_nonneg (1 - e)]
    rw [hnorm]
    calc |D| * |δ| * (e / (1 + e) ^ 2)
        ≤ |D| * |δ| * (1 / 4) := mul_le_mul_of_nonneg_left hq4 (by positivity)
      _ = |D| * |δ| / 4 := by ring
  have hLip : LipschitzWith L φ := lipschitzWith_of_nnNorm_deriv_le hdiff hbound
  rw [isCouplingLipschitz_iff]
  intro x₁ y₁ x₂ y₂
  simp only [wilsonCowanCoupling_apply]
  have h1 : |φ y₁ - φ y₂| ≤ (|D| * |δ| / 4) * |y₁ - y₂| := by
    have hd := hLip.dist_le_mul y₁ y₂
    rw [Real.dist_eq, Real.dist_eq] at hd
    exact hd
  have h2 : |y₁ - y₂| ≤ Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- The constant function `fun _ ↦ 1` with eigenvalue `(p : ℝ)` is a normalized graphon
eigenpair of `erGraphon p`. -/
theorem isGraphonEigenpair_erGraphon (p : I) :
    IsGraphonEigenpair (erGraphon p) (p : ℝ) (fun _ ↦ 1) := by
  rw [isGraphonEigenpair_iff]
  refine ⟨integrable_const 1, by simp, Filter.Eventually.of_forall fun y' ↦ ?_⟩
  simp only [erGraphon_apply, mul_one, integral_const, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul]

/-- Joint non-vacuity witness for all standing assumptions (`IsSelfLipschitz`,
`IsCouplingLipschitz`, `IsGraphonAEContinuous`, and `0 < ∫ W`) using the Wilson-Cowan model and
the modular graphon at the paper's numerical parameters. -/
theorem witness_standing_hypotheses :
    IsSelfLipschitz wilsonCowanSelf 1 ∧
      IsCouplingLipschitz (wilsonCowanCoupling 1 3 1) (1 / 4) ∧
      IsGraphonAEContinuous
        (modularGraphon (1 / 3) ⟨1 / 5, by norm_num, by norm_num⟩
          ⟨1 / 100, by norm_num, by norm_num⟩) ∧
      0 < ∫ p : I × I,
        modularGraphon (1 / 3) ⟨1 / 5, by norm_num, by norm_num⟩
          ⟨1 / 100, by norm_num, by norm_num⟩ p.1 p.2
        ∂((volume : Measure I).prod (volume : Measure I)) := by
  have hG : IsCouplingLipschitz (wilsonCowanCoupling 1 3 1) (1 / 4) := by
    simpa [abs_one, mul_one] using isCouplingLipschitz_wilsonCowanCoupling 1 3 1
  exact ⟨isSelfLipschitz_wilsonCowanSelf, hG,
    isGraphonAEContinuous_modularGraphon _ _ _,
    integral_modularGraphon_pos (by norm_num) (by norm_num) (Or.inl (by norm_num))⟩

/-- Joint non-vacuity witness for the standing assumptions using the Wilson-Cowan model and the
Erdős-Rényi graphon with $p = 1 / 10$. -/
theorem witness_standing_hypotheses_er :
    IsSelfLipschitz wilsonCowanSelf 1 ∧
      IsCouplingLipschitz (wilsonCowanCoupling 1 3 1) (1 / 4) ∧
      IsGraphonAEContinuous (erGraphon ⟨1 / 10, by norm_num, by norm_num⟩) ∧
      0 < ∫ p : I × I, erGraphon ⟨1 / 10, by norm_num, by norm_num⟩ p.1 p.2
        ∂((volume : Measure I).prod (volume : Measure I)) := by
  have hG : IsCouplingLipschitz (wilsonCowanCoupling 1 3 1) (1 / 4) := by
    simpa [abs_one, mul_one] using isCouplingLipschitz_wilsonCowanCoupling 1 3 1
  exact ⟨isSelfLipschitz_wilsonCowanSelf, hG,
    isGraphonAEContinuous_erGraphon _,
    integral_erGraphon_pos (by norm_num)⟩

/-- Joint non-vacuity witness for the standing assumptions using the Wilson-Cowan model and the
power-law graphon with $C = 1 / 2$ and $\nu = -1 / 5$. -/
theorem witness_standing_hypotheses_powerLaw :
    IsSelfLipschitz wilsonCowanSelf 1 ∧
      IsCouplingLipschitz (wilsonCowanCoupling 1 3 1) (1 / 4) ∧
      IsGraphonAEContinuous
        (powerLawGraphon (1 / 2) (-1 / 5) (by norm_num) (by norm_num) (by norm_num)) ∧
      0 < ∫ p : I × I,
        powerLawGraphon (1 / 2) (-1 / 5) (by norm_num) (by norm_num) (by norm_num) p.1 p.2
        ∂((volume : Measure I).prod (volume : Measure I)) := by
  have hG : IsCouplingLipschitz (wilsonCowanCoupling 1 3 1) (1 / 4) := by
    simpa [abs_one, mul_one] using isCouplingLipschitz_wilsonCowanCoupling 1 3 1
  exact ⟨isSelfLipschitz_wilsonCowanSelf, hG,
    isGraphonAEContinuous_powerLawGraphon _ _ _ _ _,
    integral_powerLawGraphon_pos (by norm_num) (by norm_num) (by norm_num)⟩

end DynamicalModels

end Papers.arxiv_2503_17268
