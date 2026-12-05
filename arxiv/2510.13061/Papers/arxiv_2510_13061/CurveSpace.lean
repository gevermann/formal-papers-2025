module

/- Source paper attribution (adapted work):
   Adapted from: Maria Girardi and Ralph Howard,
   "Continuous nowhere differentiable multivariate functions", arXiv:2510.13061,
   https://arxiv.org/abs/2510.13061.
   Copyright © 2025 Maria Girardi and Ralph Howard, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Holder.CompactInterval
public import Papers.arxiv_2510_13061.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Compact Margin Subsets and Test Curve Classes

Compact interior margin subsets `K_n` of a bounded open Euclidean domain `U`, the canonical Banach
space `Analysis.IntervalCkSpace 1 a b E` (`C^1([a, b]; E)`), and closedness and compactness of
the `C^{1,\gamma}` test curve classes `\mathcal{C}_n^\gamma(U)` via
`Analysis.IntervalCkHolderSpace` for Maria Girardi and Ralph Howard, *Continuous nowhere
differentiable multivariate functions* (`arXiv:2510.13061`).

All declarations in this module live in `namespace Papers.arxiv_2510_13061` and are proved
using only standard Lean axioms.

## Main declarations

- **Compact margin subsets**:
  `Papers.arxiv_2510_13061.compactMarginSet`,
  `Papers.arxiv_2510_13061.compactMarginSet_def`,
  `Papers.arxiv_2510_13061.mem_compactMarginSet_iff`,
  `Papers.arxiv_2510_13061.compactMarginSet_subset`,
  `Papers.arxiv_2510_13061.compactMarginSet_mono`,
  `Papers.arxiv_2510_13061.isClosed_compactMarginSet`,
  `Papers.arxiv_2510_13061.isCompact_compactMarginSet`,
  `Papers.arxiv_2510_13061.exists_nat_mapsTo_compactMarginSet`.
- **Derivative bridge for `Analysis.IntervalCkSpace 1`**:
  `Papers.arxiv_2510_13061.derivContinuousMap_one_eq_derivWithin`.
- **Test curve class `\mathcal{C}_n^\gamma(U)`, closedness, and compactness**:
  `Papers.arxiv_2510_13061.testCurveClass`,
  `Papers.arxiv_2510_13061.testCurveClass_def`,
  `Papers.arxiv_2510_13061.mem_testCurveClass_iff`,
  `Papers.arxiv_2510_13061.mapsTo_compactMarginSet_extendIcc_of_mem_testCurveClass`,
  `Papers.arxiv_2510_13061.mapsTo_extendIcc_of_mem_testCurveClass`,
  `Papers.arxiv_2510_13061.isTestCurveWithOn_extendIcc_of_mem_testCurveClass`,
  `Papers.arxiv_2510_13061.ofIsTestCurveWithOn_mem_testCurveClass`,
  `Papers.arxiv_2510_13061.isClosed_testCurveClass`,
  `Papers.arxiv_2510_13061.isCompact_testCurveClass`.

## Source correspondence

- Section 3 (`section:PfMainThm`), compact margin subsets `K_n` and distance of a compact curve
  image to `∂U`: `compactMarginSet`, `isClosed_compactMarginSet`, `isCompact_compactMarginSet`,
  `exists_nat_mapsTo_compactMarginSet`.
- Section 3, Definition (`def:Cn`): `testCurveClass`.
- Section 3, Lemma (`lem:C_nc_cpt`): `isClosed_testCurveClass`, `isCompact_testCurveClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_13061

open Filter Set Topology
open scoped ENNReal NNReal

section CompactMargin

variable {d : ℕ}

/-- The interior margin subset `K_n` of `U ⊆ EuclideanSpace ℝ (Fin d)` consisting of points in
`U` at distance at least `1 / n` from `frontier U`. -/
@[expose] def compactMarginSet {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u ∈ U | ∀ x ∈ frontier U, 1 / (n : ℝ) ≤ ‖u - x‖}

/-- Definitional unfolding of `compactMarginSet`. -/
theorem compactMarginSet_def (U : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    compactMarginSet U n = {u ∈ U | ∀ x ∈ frontier U, 1 / (n : ℝ) ≤ ‖u - x‖} := rfl

/-- Characterization of membership in `compactMarginSet`. -/
@[simp, grind =]
theorem mem_compactMarginSet_iff {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ compactMarginSet U n ↔ u ∈ U ∧ ∀ x ∈ frontier U, 1 / (n : ℝ) ≤ ‖u - x‖ :=
  Iff.rfl

/-- Every compact margin subset `compactMarginSet U n` is contained in `U`. -/
theorem compactMarginSet_subset (U : Set (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    compactMarginSet U n ⊆ U :=
  fun _ hu ↦ hu.1

/-- For positive indices `0 < m ≤ n`, `compactMarginSet U m ⊆ compactMarginSet U n`. -/
theorem compactMarginSet_mono {U : Set (EuclideanSpace ℝ (Fin d))} {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    compactMarginSet U m ⊆ compactMarginSet U n := by
  intro u hu
  refine ⟨hu.1, fun x hx ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hle : (1 : ℝ) / n ≤ 1 / m := one_div_le_one_div_of_le hm_pos (Nat.cast_le.2 hmn)
  exact hle.trans (hu.2 x hx)

/-- For an open set `U` and `0 < n`, `compactMarginSet U n` is closed. -/
theorem isClosed_compactMarginSet {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) {n : ℕ} (hn : 0 < n) :
    IsClosed (compactMarginSet U n) := by
  have heq : compactMarginSet U n =
      closure U ∩ ⋂ x ∈ frontier U, {u : EuclideanSpace ℝ (Fin d) | 1 / (n : ℝ) ≤ ‖u - x‖} := by
    ext u
    simp only [mem_compactMarginSet_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨huU, hdist⟩
      exact ⟨subset_closure huU, hdist⟩
    · rintro ⟨hucl, hdist⟩
      refine ⟨?_, hdist⟩
      by_contra huU
      have hfr : u ∈ frontier U := by
        rw [hU.frontier_eq]
        exact ⟨hucl, huU⟩
      have hle := hdist u hfr
      rw [sub_self, norm_zero] at hle
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.2 (Nat.cast_pos.2 hn)
      exact not_lt_of_ge hle hpos
  rw [heq]
  refine isClosed_closure.inter (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_)
  exact isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)

/-- For a bounded open set `U` and `0 < n`, `compactMarginSet U n` is compact. -/
theorem isCompact_compactMarginSet {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) {n : ℕ} (hn : 0 < n) :
    IsCompact (compactMarginSet U n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_compactMarginSet hU hn)
    (hUbdd.subset (compactMarginSet_subset U n))

/-- A continuous curve mapping a nonempty compact interval `[a, b]` into a bounded open set `U`
maps into `compactMarginSet U n` for all sufficiently large positive `n`. -/
theorem exists_nat_mapsTo_compactMarginSet {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) {a b : ℝ} (hab : a ≤ b)
    {c : ℝ → EuclideanSpace ℝ (Fin d)} (hc : ContinuousOn c (Icc a b))
    (hmaps : MapsTo c (Icc a b) U) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, MapsTo c (Icc a b) (compactMarginSet U n) := by
  by_cases hfr : (frontier U).Nonempty
  · have hne_im : (c '' Icc a b).Nonempty := ⟨c a, a, left_mem_Icc.2 hab, rfl⟩
    have hcomp_im : IsCompact (c '' Icc a b) :=
      (isCompact_Icc : IsCompact (Icc a b)).image_of_continuousOn hc
    have hcomp_fr : IsCompact (frontier U) :=
      hUbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    have hcont_dist : ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ dist p.1 p.2)
        ((c '' Icc a b) ×ˢ frontier U) :=
      (continuous_fst.dist continuous_snd).continuousOn
    obtain ⟨p₀, ⟨hp₀_im, hp₀_fr⟩, hmin⟩ :=
      (hcomp_im.prod hcomp_fr).exists_isMinOn (hne_im.prod hfr) hcont_dist
    have hp₀_U : p₀.1 ∈ U := hmaps.image_subset hp₀_im
    have hp₀_not_U : p₀.2 ∉ U := fun hxU ↦
      Set.eq_empty_iff_forall_notMem.1 hU.inter_frontier_eq p₀.2 ⟨hxU, hp₀_fr⟩
    have hne : p₀.1 ≠ p₀.2 := fun heq ↦ hp₀_not_U (heq ▸ hp₀_U)
    have hpos : 0 < dist p₀.1 p₀.2 := dist_pos.2 hne
    obtain ⟨N, hN_le⟩ := exists_nat_gt (1 / dist p₀.1 p₀.2)
    have hN_pos : 0 < N := by
      by_contra hN0
      have hNzero : N = 0 := Nat.eq_zero_of_not_pos hN0
      rw [hNzero, Nat.cast_zero] at hN_le
      exact not_lt_of_ge (one_div_nonneg.2 hpos.le) hN_le
    refine ⟨N, hN_pos, fun n hn s hs ↦ ⟨hmaps hs, fun x hx ↦ ?_⟩⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (lt_of_lt_of_le hN_pos hn)
    have h1 : 1 / (n : ℝ) ≤ dist p₀.1 p₀.2 := by
      have hle' : 1 / dist p₀.1 p₀.2 ≤ (n : ℝ) := hN_le.le.trans (Nat.cast_le.2 hn)
      exact (one_div_le hn_pos hpos).2 hle'
    have h2 : dist p₀.1 p₀.2 ≤ ‖c s - x‖ := by
      have hmin' : dist p₀.1 p₀.2 ≤ dist (c s) x :=
        isMinOn_iff.1 hmin (c s, x) ⟨mem_image_of_mem c hs, hx⟩
      simpa only [dist_eq_norm] using hmin'
    exact h1.trans h2
  · refine ⟨1, Nat.one_pos, fun n _ s hs ↦ ⟨hmaps hs, fun x hx ↦ ?_⟩⟩
    exact False.elim (hfr ⟨x, hx⟩)

end CompactMargin

section IntervalCkBridge

/-- For `a < b`, the first derivative field `c.derivContinuousMap 1` of
`c : Analysis.IntervalCkSpace 1 a b E` equals `derivWithin` of the zero-extension
`Analysis.extendIcc a b c.toContinuousMap` on `Icc a b`. -/
theorem derivContinuousMap_one_eq_derivWithin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b) (c : Analysis.IntervalCkSpace 1 a b E)
    (s : Icc a b) :
    c.derivContinuousMap 1 s =
      derivWithin (Analysis.extendIcc a b c.toContinuousMap) (Icc a b) s := by
  have hc_eq : Analysis.IntervalCkSpace.ofContDiffOn
      (Analysis.extendIcc a b c.toContinuousMap) c.contDiffOn = c := by
    ext x
    simp [Analysis.IntervalCkSpace.ofContDiffOn_apply]
  rw [← hc_eq,
    Analysis.IntervalCkSpace.derivContinuousMap_ofContDiffOn_apply hab _ c.contDiffOn 1 s,
    Fin.val_one, iteratedDerivWithin_one, hc_eq]

end IntervalCkBridge

section TestCurveClass

/-- The class `\mathcal{C}_n^\gamma(U)` of `C^1` unit-speed curves `c : [-1/n, 1/n] → K_n` whose
derivatives are `γ`-Hölder with constant `n`. -/
@[expose] noncomputable def testCurveClass {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (γ : ℝ) (n : ℕ) (_hn : 0 < n) :
    Set (Analysis.IntervalCkSpace 1 (-(1 / (n : ℝ))) (1 / (n : ℝ))
      (EuclideanSpace ℝ (Fin d))) :=
  {c | (∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)), ‖c.derivContinuousMap 1 s‖ = 1) ∧
    (∀ s₁ s₂ : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
      ‖c.derivContinuousMap 1 s₂ - c.derivContinuousMap 1 s₁‖ ≤
        (n : ℝ) * |(s₂ : ℝ) - (s₁ : ℝ)| ^ γ) ∧
    (∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)), c s ∈ compactMarginSet U n)}

/-- Definitional unfolding of `testCurveClass`. -/
theorem testCurveClass_def {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ) (n : ℕ)
    (hn : 0 < n) :
    testCurveClass U γ n hn =
      {c | (∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)), ‖c.derivContinuousMap 1 s‖ = 1) ∧
        (∀ s₁ s₂ : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
          ‖c.derivContinuousMap 1 s₂ - c.derivContinuousMap 1 s₁‖ ≤
            (n : ℝ) * |(s₂ : ℝ) - (s₁ : ℝ)| ^ γ) ∧
        (∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)), c s ∈ compactMarginSet U n)} := rfl

/-- Characterization of membership in `testCurveClass`. -/
@[simp, grind =]
theorem mem_testCurveClass_iff {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ} {n : ℕ}
    {hn : 0 < n}
    {c : Analysis.IntervalCkSpace 1 (-(1 / (n : ℝ))) (1 / (n : ℝ))
      (EuclideanSpace ℝ (Fin d))} :
    c ∈ testCurveClass U γ n hn ↔
      (∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)), ‖c.derivContinuousMap 1 s‖ = 1) ∧
        (∀ s₁ s₂ : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
          ‖c.derivContinuousMap 1 s₂ - c.derivContinuousMap 1 s₁‖ ≤
            (n : ℝ) * |(s₂ : ℝ) - (s₁ : ℝ)| ^ γ) ∧
        (∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)), c s ∈ compactMarginSet U n) :=
  Iff.rfl

/-- For `c ∈ testCurveClass U γ n hn`, its zero extension maps `[-1/n, 1/n]` into
`compactMarginSet U n`. -/
theorem mapsTo_compactMarginSet_extendIcc_of_mem_testCurveClass {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ} {n : ℕ} {hn : 0 < n}
    {c : Analysis.IntervalCkSpace 1 (-(1 / (n : ℝ))) (1 / (n : ℝ))
      (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ testCurveClass U γ n hn) :
    MapsTo (Analysis.extendIcc (-(1 / (n : ℝ))) (1 / (n : ℝ)) c.toContinuousMap)
      (Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) (compactMarginSet U n) := by
  intro s hs
  rw [Analysis.extendIcc_of_mem _ hs]
  exact (mem_testCurveClass_iff.1 hc).2.2 ⟨s, hs⟩

/-- For `c ∈ testCurveClass U γ n hn`, its zero extension maps `[-1/n, 1/n]` into `U`. -/
theorem mapsTo_extendIcc_of_mem_testCurveClass {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ} {n : ℕ} {hn : 0 < n}
    {c : Analysis.IntervalCkSpace 1 (-(1 / (n : ℝ))) (1 / (n : ℝ))
      (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ testCurveClass U γ n hn) :
    MapsTo (Analysis.extendIcc (-(1 / (n : ℝ))) (1 / (n : ℝ)) c.toContinuousMap)
      (Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) U :=
  (mapsTo_compactMarginSet_extendIcc_of_mem_testCurveClass hc).mono_right
    (compactMarginSet_subset U n)

/-- For `γ ∈ (0, 1]` and `c ∈ testCurveClass U γ n hn`, its zero extension is a `C^{1,γ}` test
curve on `[-1/n, 1/n]`. -/
theorem isTestCurveWithOn_extendIcc_of_mem_testCurveClass {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ} (hγ : γ ∈ Ioc 0 1) {n : ℕ} {hn : 0 < n}
    {c : Analysis.IntervalCkSpace 1 (-(1 / (n : ℝ))) (1 / (n : ℝ))
      (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ testCurveClass U γ n hn) :
    IsTestCurveWithOn γ (-(1 / (n : ℝ))) (1 / (n : ℝ))
      (Analysis.extendIcc (-(1 / (n : ℝ))) (1 / (n : ℝ)) c.toContinuousMap) := by
  have hab : -(1 / (n : ℝ)) < 1 / (n : ℝ) :=
    neg_lt_self (one_div_pos.2 (Nat.cast_pos.2 hn))
  have hc_mem := mem_testCurveClass_iff.1 hc
  refine isTestCurveWithOn_iff.2
    ⟨hγ, isUnitSpeedC1CurveOn_iff.2 ⟨hab, c.contDiffOn, fun s hs ↦ ?_⟩,
      n, Nat.cast_nonneg n, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · rw [← derivContinuousMap_one_eq_derivWithin hab c ⟨s, hs⟩]
    exact hc_mem.1 ⟨s, hs⟩
  · rw [← derivContinuousMap_one_eq_derivWithin hab c ⟨s₁, hs₁⟩,
      ← derivContinuousMap_one_eq_derivWithin hab c ⟨s₂, hs₂⟩]
    exact hc_mem.2.1 ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩

/-- A `C^{1,γ}` test curve on `[-1/n, 1/n]` mapping into `compactMarginSet U n` whose derivative
has `γ`-Hölder constant at most `n` defines an element of `testCurveClass U γ n hn`. -/
theorem ofIsTestCurveWithOn_mem_testCurveClass {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {γ : ℝ} {n : ℕ} (hn : 0 < n)
    {c : ℝ → EuclideanSpace ℝ (Fin d)}
    (hc : IsTestCurveWithOn γ (-(1 / (n : ℝ))) (1 / (n : ℝ)) c)
    (hholder : ∀ s₁ ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
      ∀ s₂ ∈ Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
        ‖derivWithin c (Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) s₂ -
          derivWithin c (Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) s₁‖ ≤
            (n : ℝ) * |s₂ - s₁| ^ γ)
    (hK : MapsTo c (Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) (compactMarginSet U n)) :
    Analysis.IntervalCkSpace.ofContDiffOn c hc.isUnitSpeedC1CurveOn.contDiffOn ∈
      testCurveClass U γ n hn := by
  have hab : -(1 / (n : ℝ)) < 1 / (n : ℝ) := hc.isUnitSpeedC1CurveOn.lt
  have hcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) c
      (Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) := by
    simpa only [Nat.cast_one] using hc.isUnitSpeedC1CurveOn.contDiffOn
  have hderiv : ∀ s : Icc (-(1 / (n : ℝ))) (1 / (n : ℝ)),
      (Analysis.IntervalCkSpace.ofContDiffOn (k := 1) c hcd).derivContinuousMap 1 s =
        derivWithin c (Icc (-(1 / (n : ℝ))) (1 / (n : ℝ))) s := by
    intro s
    rw [Analysis.IntervalCkSpace.derivContinuousMap_ofContDiffOn_apply (k := 1) hab c hcd 1 s,
      Fin.val_one]
    exact congr_fun iteratedDerivWithin_one (s : ℝ)
  refine mem_testCurveClass_iff.2 ⟨fun s ↦ ?_, fun s₁ s₂ ↦ ?_, fun s ↦ ?_⟩
  · rw [hderiv s]
    exact hc.isUnitSpeedC1CurveOn.norm_derivWithin_eq_one s.2
  · rw [hderiv s₁, hderiv s₂]
    exact hholder s₁ s₁.2 s₂ s₂.2
  · exact hK s.2

/-- For an open set `U`, `γ : ℝ`, and `0 < n`, `testCurveClass U γ n hn` is closed in
`Analysis.IntervalCkSpace 1 (-1/n) (1/n)`. -/
theorem isClosed_testCurveClass {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (γ : ℝ) {n : ℕ} (hn : 0 < n) :
    IsClosed (testCurveClass U γ n hn) := by
  let a : ℝ := -(1 / (n : ℝ))
  let b : ℝ := 1 / (n : ℝ)
  let E := EuclideanSpace ℝ (Fin d)
  have hderiv_cont : ∀ s : Icc a b,
      Continuous (fun c : Analysis.IntervalCkSpace 1 a b E ↦ c.derivContinuousMap 1 s) :=
    fun s ↦ (continuous_eval_const s).comp
      (Analysis.IntervalCkSpace.derivContinuousMapL (k := 1) (a := a) (b := b)
        (F := E) 1).continuous
  have hC_eq : testCurveClass U γ n hn =
      (⋂ s : Icc a b, {c | ‖c.derivContinuousMap 1 s‖ = 1}) ∩
        (⋂ s₁ : Icc a b, ⋂ s₂ : Icc a b,
          {c | ‖c.derivContinuousMap 1 s₂ - c.derivContinuousMap 1 s₁‖ ≤
            (n : ℝ) * |(s₂ : ℝ) - (s₁ : ℝ)| ^ γ}) ∩
        (⋂ s : Icc a b, {c | Analysis.IntervalCkSpace.evalCLM s c ∈ compactMarginSet U n}) := by
    ext c
    simp only [a, b, mem_testCurveClass_iff, mem_inter_iff, mem_iInter, Set.mem_ofPred_eq,
      Analysis.IntervalCkSpace.evalCLM_apply, and_assoc]
  rw [hC_eq]
  refine ((isClosed_iInter fun s ↦ isClosed_eq (hderiv_cont s).norm continuous_const).inter
    (isClosed_iInter fun s₁ ↦ isClosed_iInter fun s₂ ↦ isClosed_le
      ((hderiv_cont s₂).sub (hderiv_cont s₁)).norm continuous_const)).inter ?_
  exact isClosed_iInter fun s ↦
    (isClosed_compactMarginSet hU hn).preimage (Analysis.IntervalCkSpace.evalCLM s).continuous

/-- For a bounded open set `U`, `0 < γ`, and `0 < n`, the test curve class
`testCurveClass U γ n hn` is compact in `Analysis.IntervalCkSpace 1 (-1/n) (1/n)`. -/
theorem isCompact_testCurveClass {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUbdd : Bornology.IsBounded U) {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n) :
    IsCompact (testCurveClass U γ n hn) := by
  let a : ℝ := -(1 / (n : ℝ))
  let b : ℝ := 1 / (n : ℝ)
  let E := EuclideanSpace ℝ (Fin d)
  let κ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hκ : 0 < κ := hγ
  obtain ⟨R, hR⟩ := hUbdd.subset_closedBall (0 : E)
  let B₀ : ℝ := max R 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right R 0
  have hu_norm : ∀ u ∈ U, ‖u‖ ≤ B₀ := fun u hu ↦
    (mem_closedBall_zero_iff.1 (hR hu)).trans (le_max_left R 0)
  let B : ℝ := B₀ + 1 + n
  have hsub : testCurveClass U γ n hn ⊆
      (fun f : Analysis.IntervalCkHolderSpace 1 κ a b E ↦ f.toIntervalCk) ''
        Metric.closedBall 0 B := by
    intro c hc
    have hc_mem := mem_testCurveClass_iff.1 hc
    let C : ℝ≥0 := ⟨n, Nat.cast_nonneg n⟩
    have hholder : HolderWith C κ (c.derivContinuousMap (Fin.last 1)) := by
      intro s₁ s₂
      rw [edist_dist, edist_dist, dist_comm, dist_eq_norm, Subtype.dist_eq, Real.dist_eq,
        abs_sub_comm, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) κ.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hc_mem.2.1 s₁ s₂)
    let f : Analysis.IntervalCkHolderSpace 1 κ a b E := ⟨c, hholder.memHolder⟩
    refine ⟨f, mem_closedBall_zero_iff.2 ?_, rfl⟩
    rw [Analysis.IntervalCkHolderSpace.norm_eq, Fin.sum_univ_two,
      Analysis.IntervalCkSpace.derivContinuousMap_zero]
    have h0_le : ‖c.toContinuousMap‖ ≤ B₀ :=
      (ContinuousMap.norm_le _ hB₀_nonneg).2 fun s ↦
        hu_norm (c s) (compactMarginSet_subset U n (hc_mem.2.2 s))
    have h1_le : ‖c.derivContinuousMap 1‖ ≤ 1 :=
      (ContinuousMap.norm_le _ zero_le_one).2 fun s ↦ (hc_mem.1 s).le
    have hnn_le : (nnHolderNorm κ (c.derivContinuousMap (Fin.last 1)) : ℝ) ≤ n :=
      hholder.nnholderNorm_le
    dsimp only [f, B]
    linarith
  exact (Analysis.IntervalCkHolderSpace.isCompact_image_closedBall hκ B).of_isClosed_subset
    (isClosed_testCurveClass hU γ hn) hsub

end TestCurveClass

end Papers.arxiv_2510_13061
