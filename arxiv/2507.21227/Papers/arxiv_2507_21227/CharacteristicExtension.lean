module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.CharacteristicRegularityC2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2507_21227.EnergyTethered

/-!
# Domain Uniqueness, Raw Contraction Continuation, and Solution Gluing

Domain uniqueness on `[0, min T₁ T₂) × [0, 1]`, contraction fixed-point continuation for
`C^1 × C^0 × C^0` Dirichlet slices via `charOpRaw`, and `C^1` / `C^2` time-gluing across `[0, τ₀]`
and `[τ₀, τ₁]`, supporting Appendix B (`\label{GWPBA}`) of Simão Correia, José Natário, and
Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».eqOn_of_isSolutionIBVP`,
  `Papers.«arxiv-2507.21227».eqOn_of_isSolutionIBVP2`: uniqueness on `stripDomain (min T₁ T₂)`.
- `Papers.«arxiv-2507.21227».rawBallRadius`,
  `Papers.«arxiv-2507.21227».rawContraction_exists_c1`: local `charOpRaw` Dirichlet contraction
  and `C^1` upgrade from a `C^1 × C^0 × C^0` compatible triple.
- `Papers.«arxiv-2507.21227».glueTime`: piecewise-in-time patching of two solutions at `τ₀`.
- `Papers.«arxiv-2507.21227».glue_char_c1`, `Papers.«arxiv-2507.21227».glue_c2_pde`: `C^1`
  characteristic and `C^2` classical PDE gluing on `compactStrip 0 τ₁`.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`, lines 851–1044): uniqueness by subinterval
  splitting and iterative time extension for `\eqref{IBVP}` and `\eqref{IBVP2}`.

## Formalization notes

Time gluing and regularity here support both `C^1` characteristic Dirichlet solutions and
`C^2` solutions under corner compatibility; see `MaximalSolution.lean` and
`README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

/-! ### 1. Subinterval Restriction and Global Uniqueness on `[0, min T₁ T₂)` -/

/-- Restrict `SatisfiesCharacteristicWaveOn` from `J₂` to a compact subinterval `Set.Icc a b ⊆ J₂`.
Works for all `a ≤ b` (including `a = b`). -/
theorem SatisfiesCharacteristicWaveOn.mono_Icc {J₂ : Set ℝ} (hJ₂ : UniqueDiffOn ℝ J₂)
    {K u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J₂ ×ˢ rodInterval))
    (hw : SatisfiesCharacteristicWaveOn J₂ K u) {a b : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ J₂) :
    SatisfiesCharacteristicWaveOn (Set.Icc a b) K u := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · refine ⟨fun s₁ s₂ _ _ hs₁ hs₂ _ _ ↦ ?_, fun s₁ s₂ _ _ hs₁ hs₂ _ _ ↦ ?_⟩
    · have heq : s₁ = s₂ := by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
      subst heq; simp
    · have heq : s₁ = s₂ := by linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
      subst heq; simp
  · have hJ₁ := uniqueDiffOn_Icc hlt
    refine ⟨fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ ?_, fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ ?_⟩
    · rw [nullPlusOn_mono hJ₁ hJ₂ hsub hu ⟨hs₂, hy₂⟩,
        nullPlusOn_mono hJ₁ hJ₂ hsub hu ⟨hs₁, hy₁⟩]
      exact hw.nullPlus_along_minus hs (hsub hs₁) (hsub hs₂) hy₁ hy₂
    · rw [nullMinusOn_mono hJ₁ hJ₂ hsub hu ⟨hs₂, hy₂⟩,
        nullMinusOn_mono hJ₁ hJ₂ hsub hu ⟨hs₁, hy₁⟩]
      exact hw.nullMinus_along_plus hs (hsub hs₁) (hsub hs₂) hy₁ hy₂

private theorem partialLambda_init_zero {u : ℝ × ℝ → ℝ}
    (hinit : ∀ y ∈ rodInterval, u (0, y) = 0) {y : ℝ} (hy : y ∈ rodInterval) :
    partialLambda u (0, y) = 0 := by
  rw [partialLambda_def]
  exact ((hasDerivWithinAt_const y rodInterval (0 : ℝ)).congr hinit
    (hinit y hy)).derivWithin (uniqueDiffOn_rodInterval y hy)

private theorem compatibleInitTriple_of_char (bc : BdryCondition) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval))
    (hbd : match bc with
      | .dirichlet => ∀ r ∈ J, u (r, 0) = 0 ∧ u (r, 1) = 0
      | .robin σ => ∀ r ∈ J,
          partialLambda u (r, 0) = σ * Real.sinh (u (r, 0)) ∧
            partialLambda u (r, 1) = -σ * Real.sinh (u (r, 1)))
    {a : ℝ} (ha : a ∈ J) :
    CompatibleInitTriple bc (fun y ↦ u (a, y)) (fun y ↦ nullPlusOn J u (a, y))
      (fun y ↦ nullMinusOn J u (a, y)) := by
  refine ⟨hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ha, hy⟩,
    (continuousOn_nullPlusOn hJ hu).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨ha, hy⟩,
    (continuousOn_nullMinusOn hJ hu).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hy ↦ ⟨ha, hy⟩, ?_⟩
  cases bc with
  | dirichlet =>
      have h00 := (hbd a ha).1; have h01 := (hbd a ha).2
      have ht0 : partialTauOn J u (a, 0) = 0 := by
        rw [partialTauOn_def]
        exact ((hasDerivWithinAt_const a J (0 : ℝ)).congr (fun s hs ↦ (hbd s hs).1)
          h00).derivWithin (hJ a ha)
      have ht1 : partialTauOn J u (a, 1) = 0 := by
        rw [partialTauOn_def]
        exact ((hasDerivWithinAt_const a J (0 : ℝ)).congr (fun s hs ↦ (hbd s hs).2)
          h01).derivWithin (hJ a ha)
      refine ⟨h00, h01, ?_, ?_⟩
      · rw [add_nullPlusOn_nullMinusOn, ht0, mul_zero]
      · rw [add_nullPlusOn_nullMinusOn, ht1, mul_zero]
  | robin σ =>
      rw [sub_nullPlusOn_nullMinusOn, (hbd a ha).1]
      exact ⟨by ring, by linarith [sub_nullPlusOn_nullMinusOn J u (a, 1), (hbd a ha).2]⟩

private theorem mkFix_slice_of_charWave (bc : BdryCondition) {K : ℝ × ℝ → ℝ}
    {τ a b : ℝ} (hτ : 0 < τ) (h0a : 0 ≤ a) (hab : a ≤ b) (hbτ : b ≤ τ) (hs : b - a < 1 / 2)
    (hKc : ContinuousOn K (compactStrip a b)) {T' : ℝ≥0∞} (hT' : 0 < T') (u' : ℝ × ℝ → ℝ)
    (hu' : ContDiffOn ℝ 1 u' (stripDomain T')) (hc' : ContDiffOn ℝ 1 u' (compactStrip 0 τ))
    (hw' : SatisfiesCharacteristicWaveOn (timeInterval T') K u')
    (hbd' : match bc with
      | .dirichlet => ∀ r ∈ timeInterval T', u' (r, 0) = 0 ∧ u' (r, 1) = 0
      | .robin σ => ∀ r ∈ timeInterval T',
          partialLambda u' (r, 0) = σ * Real.sinh (u' (r, 0)) ∧
            partialLambda u' (r, 1) = -σ * Real.sinh (u' (r, 1)))
    (hsubτ : Set.Icc 0 τ ⊆ timeInterval T') :
    let z' : LocalCharSpace 0 τ := mkCharTuple
      ⟨fun q ↦ u' q.1, hc'.continuousOn.domRestrict⟩
      ⟨fun q ↦ nullPlusOn (Set.Icc 0 τ) u' q.1,
        (continuousOn_nullPlusOn_compactStrip hτ hc').domRestrict⟩
      ⟨fun q ↦ nullMinusOn (Set.Icc 0 τ) u' q.1,
        (continuousOn_nullMinusOn_compactStrip hτ hc').domRestrict⟩
    ∃ htri : CompatibleInitTriple bc (sliceFn hτ.le (z' 0) a)
        (sliceFn hτ.le (z' 1) a) (sliceFn hτ.le (z' 2) a),
      IsFixedPt (charOpRaw bc htri hab hs hKc) (restrictCharSpace h0a hbτ z') := by
  intro z'
  have hJτ := uniqueDiffOn_Icc hτ; have hJT' := uniqueDiffOn_timeInterval hT'
  have hu'_p : ContDiffOn ℝ 1 u' (timeInterval T' ×ˢ rodInterval) := by rwa [← stripDomain_def]
  have hc_p : ContDiffOn ℝ 1 u' (Set.Icc 0 τ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have ha_pair : 0 ≤ a ∧ a ≤ τ := ⟨h0a, hab.trans hbτ⟩
  have htri0 := compatibleInitTriple_of_char bc hJτ hc_p (by
    cases bc with
    | dirichlet => exact fun r hr ↦ hbd' r (hsubτ hr)
    | robin σ => exact fun r hr ↦ hbd' r (hsubτ hr)) (Set.mem_Icc.mpr ha_pair)
  have hslice_eq : ∀ (i : Fin 3) {y : ℝ} (hy : y ∈ rodInterval),
      sliceFn hτ.le (z' i) a y = z' i ⟨(a, y), mem_compactStrip_iff.mpr ⟨ha_pair, hy⟩⟩ :=
    fun i y hy ↦ by
      rw [sliceFn_def, stripExt_eq_apply hτ.le _ (mem_compactStrip_iff.mpr ⟨ha_pair, hy⟩)]
  have hslice0 : ∀ {y : ℝ} (hy : y ∈ rodInterval), sliceFn hτ.le (z' 0) a y = u' (a, y) :=
    fun hy ↦ by rw [hslice_eq 0 hy]; dsimp [z']; rw [mkCharTuple_zero]; rfl
  have hslice1 : ∀ {y : ℝ} (hy : y ∈ rodInterval),
      sliceFn hτ.le (z' 1) a y = nullPlusOn (Set.Icc 0 τ) u' (a, y) :=
    fun hy ↦ by rw [hslice_eq 1 hy]; dsimp [z']; rw [mkCharTuple_one]; rfl
  have hslice2 : ∀ {y : ℝ} (hy : y ∈ rodInterval),
      sliceFn hτ.le (z' 2) a y = nullMinusOn (Set.Icc 0 τ) u' (a, y) :=
    fun hy ↦ by rw [hslice_eq 2 hy]; dsimp [z']; rw [mkCharTuple_two]; rfl
  have htri : CompatibleInitTriple bc (sliceFn hτ.le (z' 0) a)
      (sliceFn hτ.le (z' 1) a) (sliceFn hτ.le (z' 2) a) := by
    refine ⟨continuousOn_sliceFn _ _ _, continuousOn_sliceFn _ _ _,
      continuousOn_sliceFn _ _ _, ?_⟩
    rw [hslice0 zero_mem_rodInterval, hslice0 one_mem_rodInterval,
      hslice1 zero_mem_rodInterval, hslice1 one_mem_rodInterval,
      hslice2 zero_mem_rodInterval, hslice2 one_mem_rodInterval]
    exact htri0.bdry
  refine ⟨htri, ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · ext i q
    have hqm := (mem_compactStrip_iff.mp q.2).2
    have hqa : q.1.1 = a := le_antisymm (mem_compactStrip_iff.mp q.2).1.2
      (mem_compactStrip_iff.mp q.2).1.1
    have hq0 : q.1 ∈ compactStrip 0 τ :=
      mem_compactStrip_iff.mpr ⟨⟨h0a.trans (mem_compactStrip_iff.mp q.2).1.1,
        (mem_compactStrip_iff.mp q.2).1.2.trans hbτ⟩, hqm⟩
    have hq_eq : (⟨(a, q.1.2), mem_compactStrip_iff.mpr ⟨ha_pair, hqm⟩⟩ : compactStrip 0 τ) =
        ⟨q.1, hq0⟩ := by ext <;> [exact hqa.symm; rfl]
    fin_cases i <;> dsimp
    · rw [charOpRaw_apply_u, hqa, intervalIntegral.integral_same, mul_zero, add_zero,
        restrictCharSpace_apply, hslice_eq 0 hqm, hq_eq]
    · rw [charOpRaw_apply_v_le _ _ _ _ _ _ (by linarith [hqa, (mem_rodInterval_iff.mp hqm).2]),
        hqa, intervalIntegral.integral_same, sub_zero, add_sub_cancel_right,
        restrictCharSpace_apply, hslice_eq 1 hqm, hq_eq]
    · rw [charOpRaw_apply_w_le _ _ _ _ _ _ (by linarith [hqa, (mem_rodInterval_iff.mp hqm).1]),
        hqa, intervalIntegral.integral_same, sub_zero, sub_add_cancel,
        restrictCharSpace_apply, hslice_eq 2 hqm, hq_eq]
  · have hsub_ab : Set.Icc a b ⊆ Set.Icc 0 τ := Set.Icc_subset_Icc h0a hbτ
    have hJab := uniqueDiffOn_Icc hlt
    have hc_ab : ContDiffOn ℝ 1 u' (compactStrip a b) := hc'.mono (compactStrip_subset h0a hbτ)
    have hc_ab_p : ContDiffOn ℝ 1 u' (Set.Icc a b ×ˢ rodInterval) := by rwa [← compactStrip_def]
    have hw_ab : SatisfiesCharacteristicWaveOn (Set.Icc a b) K u' :=
      hw'.mono_Icc hJT' hu'_p hlt.le (hsub_ab.trans hsubτ)
    have hfix := isFixedPt_charOpRaw_of_characteristicWave bc hlt hs hKc hc_ab hw_ab (by
        cases bc with
        | dirichlet => exact fun r hr ↦ hbd' r (hsubτ (hsub_ab hr))
        | robin σ => exact fun r hr ↦ hbd' r (hsubτ (hsub_ab hr))) htri
      (fun y hy ↦ (hslice0 hy).symm)
      (fun y hy ↦ by
        rw [hslice1 hy]
        exact nullPlusOn_mono hJab hJτ hsub_ab hc_p (p := (a, y)) ⟨⟨le_rfl, hlt.le⟩, hy⟩)
      (fun y hy ↦ by
        rw [hslice2 hy]
        exact nullMinusOn_mono hJab hJτ hsub_ab hc_p (p := (a, y)) ⟨⟨le_rfl, hlt.le⟩, hy⟩)
    have heq_r : restrictCharSpace h0a hbτ z' =
        mkCharTuple ⟨fun q ↦ u' q.1, hc_ab.continuousOn.domRestrict⟩
          ⟨fun q ↦ nullPlusOn (Set.Icc a b) u' q.1,
            (continuousOn_nullPlusOn_compactStrip hlt hc_ab).domRestrict⟩
          ⟨fun q ↦ nullMinusOn (Set.Icc a b) u' q.1,
            (continuousOn_nullMinusOn_compactStrip hlt hc_ab).domRestrict⟩ := by
      ext i q; have hqm := mem_compactStrip_iff.mp q.2
      have hqτ : q.1 ∈ Set.Icc a b ×ˢ rodInterval := ⟨Set.mem_Icc.mpr hqm.1, hqm.2⟩
      fin_cases i
      · change (restrictCharSpace h0a hbτ z' 0) q = _
        rw [restrictCharSpace_apply]; dsimp [z']; rw [mkCharTuple_zero, mkCharTuple_zero]; rfl
      · change (restrictCharSpace h0a hbτ z' 1) q = _
        rw [restrictCharSpace_apply]; dsimp [z']; rw [mkCharTuple_one, mkCharTuple_one]
        exact (nullPlusOn_mono hJab hJτ hsub_ab hc_p hqτ).symm
      · change (restrictCharSpace h0a hbτ z' 2) q = _
        rw [restrictCharSpace_apply]; dsimp [z']; rw [mkCharTuple_two, mkCharTuple_two]
        exact (nullMinusOn_mono hJab hJτ hsub_ab hc_p hqτ).symm
    rwa [heq_r]

private theorem eqOn_of_charWave_zero_init (bc : BdryCondition) {K u₁ u₂ : ℝ × ℝ → ℝ}
    {T₁ T₂ : ℝ≥0∞} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hK : ContinuousOn K (stripDomain (min T₁ T₂)))
    (hu₁ : ContDiffOn ℝ 1 u₁ (stripDomain T₁)) (hu₂ : ContDiffOn ℝ 1 u₂ (stripDomain T₂))
    (hw₁ : SatisfiesCharacteristicWaveOn (timeInterval T₁) K u₁)
    (hw₂ : SatisfiesCharacteristicWaveOn (timeInterval T₂) K u₂)
    (hi₁ : ∀ y ∈ rodInterval, u₁ (0, y) = 0) (hi₂ : ∀ y ∈ rodInterval, u₂ (0, y) = 0)
    (ht₁ : ∀ y ∈ rodInterval, partialTauOn (timeInterval T₁) u₁ (0, y) = 0)
    (ht₂ : ∀ y ∈ rodInterval, partialTauOn (timeInterval T₂) u₂ (0, y) = 0)
    (hbd₁ : match bc with
      | .dirichlet => ∀ τ ∈ timeInterval T₁, u₁ (τ, 0) = 0 ∧ u₁ (τ, 1) = 0
      | .robin σ => ∀ τ ∈ timeInterval T₁,
          partialLambda u₁ (τ, 0) = σ * Real.sinh (u₁ (τ, 0)) ∧
            partialLambda u₁ (τ, 1) = -σ * Real.sinh (u₁ (τ, 1)))
    (hbd₂ : match bc with
      | .dirichlet => ∀ τ ∈ timeInterval T₂, u₂ (τ, 0) = 0 ∧ u₂ (τ, 1) = 0
      | .robin σ => ∀ τ ∈ timeInterval T₂,
          partialLambda u₂ (τ, 0) = σ * Real.sinh (u₂ (τ, 0)) ∧
            partialLambda u₂ (τ, 1) = -σ * Real.sinh (u₂ (τ, 1))) :
    Set.EqOn u₁ u₂ (stripDomain (min T₁ T₂)) := by
  rintro ⟨τ, y⟩ hp; rw [mem_stripDomain_iff] at hp; dsimp only at hp
  rcases eq_or_lt_of_le (mem_timeInterval_iff.mp hp.1).1 with hτ0 | hτ_pos
  · have hτ0' : τ = 0 := hτ0.symm
    rw [hτ0', hi₁ y hp.2, hi₂ y hp.2]
  · have hsub₁ : Set.Icc 0 τ ⊆ timeInterval T₁ :=
      Icc_subset_timeInterval (timeInterval_mono (min_le_left _ _) hp.1)
    have hsub₂ : Set.Icc 0 τ ⊆ timeInterval T₂ :=
      Icc_subset_timeInterval (timeInterval_mono (min_le_right _ _) hp.1)
    have hsubm : Set.Icc 0 τ ⊆ timeInterval (min T₁ T₂) := Icc_subset_timeInterval hp.1
    have hJ : UniqueDiffOn ℝ (Set.Icc 0 τ) := uniqueDiffOn_Icc hτ_pos
    have hu₁' : ContDiffOn ℝ 1 u₁ (timeInterval T₁ ×ˢ rodInterval) := by rwa [← stripDomain_def]
    have hu₂' : ContDiffOn ℝ 1 u₂ (timeInterval T₂ ×ˢ rodInterval) := by rwa [← stripDomain_def]
    have hc₁ : ContDiffOn ℝ 1 u₁ (compactStrip 0 τ) := by
      rw [compactStrip_def]; exact hu₁'.mono (Set.prod_mono hsub₁ Subset.rfl)
    have hc₂ : ContDiffOn ℝ 1 u₂ (compactStrip 0 τ) := by
      rw [compactStrip_def]; exact hu₂'.mono (Set.prod_mono hsub₂ Subset.rfl)
    have hKc : ContinuousOn K (compactStrip 0 τ) := by
      rw [compactStrip_def]; rw [stripDomain_def] at hK
      exact hK.mono (Set.prod_mono hsubm Subset.rfl)
    let z₁ : LocalCharSpace 0 τ := mkCharTuple ⟨fun q ↦ u₁ q.1, hc₁.continuousOn.domRestrict⟩
      ⟨fun q ↦ nullPlusOn (Set.Icc 0 τ) u₁ q.1,
        (continuousOn_nullPlusOn_compactStrip hτ_pos hc₁).domRestrict⟩
      ⟨fun q ↦ nullMinusOn (Set.Icc 0 τ) u₁ q.1,
        (continuousOn_nullMinusOn_compactStrip hτ_pos hc₁).domRestrict⟩
    let z₂ : LocalCharSpace 0 τ := mkCharTuple ⟨fun q ↦ u₂ q.1, hc₂.continuousOn.domRestrict⟩
      ⟨fun q ↦ nullPlusOn (Set.Icc 0 τ) u₂ q.1,
        (continuousOn_nullPlusOn_compactStrip hτ_pos hc₂).domRestrict⟩
      ⟨fun q ↦ nullMinusOn (Set.Icc 0 τ) u₂ q.1,
        (continuousOn_nullMinusOn_compactStrip hτ_pos hc₂).domRestrict⟩
    have hz_eq : z₁ = z₂ := by
      refine eq_of_subinterval_charFixedPt bc hτ_pos.le hKc ?_ ?_
      · intro i y' hy'
        have hm0 : (0, y') ∈ Set.Icc 0 τ ×ˢ rodInterval := ⟨⟨le_rfl, hτ_pos.le⟩, hy'⟩
        have hnp₁ : nullPlusOn (Set.Icc 0 τ) u₁ (0, y') = 0 := by
          rw [nullPlusOn_mono hJ (uniqueDiffOn_timeInterval hT₁) hsub₁ hu₁' hm0,
            nullPlusOn_def, ht₁ y' hy', partialLambda_init_zero hi₁ hy', add_zero]
        have hnp₂ : nullPlusOn (Set.Icc 0 τ) u₂ (0, y') = 0 := by
          rw [nullPlusOn_mono hJ (uniqueDiffOn_timeInterval hT₂) hsub₂ hu₂' hm0,
            nullPlusOn_def, ht₂ y' hy', partialLambda_init_zero hi₂ hy', add_zero]
        have hnm₁ : nullMinusOn (Set.Icc 0 τ) u₁ (0, y') = 0 := by
          rw [nullMinusOn_mono hJ (uniqueDiffOn_timeInterval hT₁) hsub₁ hu₁' hm0,
            nullMinusOn_def, ht₁ y' hy', partialLambda_init_zero hi₁ hy', sub_zero]
        have hnm₂ : nullMinusOn (Set.Icc 0 τ) u₂ (0, y') = 0 := by
          rw [nullMinusOn_mono hJ (uniqueDiffOn_timeInterval hT₂) hsub₂ hu₂' hm0,
            nullMinusOn_def, ht₂ y' hy', partialLambda_init_zero hi₂ hy', sub_zero]
        fin_cases i
        · dsimp [z₁, z₂]; rw [mkCharTuple_zero, mkCharTuple_zero]
          change u₁ (0, y') = u₂ (0, y'); rw [hi₁ y' hy', hi₂ y' hy']
        · dsimp [z₁, z₂]; rw [mkCharTuple_one, mkCharTuple_one]
          change nullPlusOn (Set.Icc 0 τ) u₁ (0, y') = nullPlusOn (Set.Icc 0 τ) u₂ (0, y')
          rw [hnp₁, hnp₂]
        · dsimp [z₁, z₂]; rw [mkCharTuple_two, mkCharTuple_two]
          change nullMinusOn (Set.Icc 0 τ) u₁ (0, y') = nullMinusOn (Set.Icc 0 τ) u₂ (0, y')
          rw [hnm₁, hnm₂]
      · intro a b h0a hab hbτ hs
        obtain ⟨htri₁, hfix₁⟩ := mkFix_slice_of_charWave bc hτ_pos h0a hab hbτ hs
          (hKc.mono (compactStrip_subset h0a hbτ)) hT₁ u₁ hu₁ hc₁ hw₁
          (by cases bc <;> exact hbd₁) hsub₁
        obtain ⟨htri₂, hfix₂⟩ := mkFix_slice_of_charWave bc hτ_pos h0a hab hbτ hs
          (hKc.mono (compactStrip_subset h0a hbτ)) hT₂ u₂ hu₂ hc₂ hw₂
          (by cases bc <;> exact hbd₂) hsub₂
        exact ⟨htri₁, htri₂, hfix₁, hfix₂⟩
    have hp_m : (τ, y) ∈ compactStrip 0 τ := mem_compactStrip_iff.mpr ⟨⟨hτ_pos.le, le_rfl⟩, hp.2⟩
    have hz0 := congrArg (fun φ : LocalCharSpace 0 τ ↦ φ 0 ⟨(τ, y), hp_m⟩) hz_eq
    dsimp [z₁, z₂] at hz0; rwa [mkCharTuple_zero, mkCharTuple_zero] at hz0

/-- Uniqueness of solutions to the free-endpoint rod IBVP (`\label{IBVP}`) on the overlap
`[0, min T₁ T₂) × [0, 1]`. -/
theorem eqOn_of_isSolutionIBVP {K u₁ u₂ : ℝ × ℝ → ℝ} {T₁ T₂ : ℝ≥0∞}
    (hK : ContinuousOn K (stripDomain (min T₁ T₂)))
    (hu₁ : IsSolutionIBVP K T₁ u₁) (hu₂ : IsSolutionIBVP K T₂ u₂) :
    Set.EqOn u₁ u₂ (stripDomain (min T₁ T₂)) :=
  eqOn_of_charWave_zero_init .dirichlet hu₁.pos_T hu₂.pos_T hK hu₁.contDiffOn hu₂.contDiffOn
    hu₁.wave hu₂.wave hu₁.init_pos hu₂.init_pos hu₁.init_vel hu₂.init_vel
    (fun τ hτ ↦ ⟨hu₁.bdry_left τ hτ, hu₁.bdry_right τ hτ⟩)
    (fun τ hτ ↦ ⟨hu₂.bdry_left τ hτ, hu₂.bdry_right τ hτ⟩)

private theorem partialTauSqOn_mono {J₁ J₂ : Set ℝ} (hJ₁ : UniqueDiffOn ℝ J₁)
    (hJ₂ : UniqueDiffOn ℝ J₂) (hsub : J₁ ⊆ J₂) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (J₂ ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ J₁ ×ˢ rodInterval) :
    partialTauSqOn J₁ u p = partialTauSqOn J₂ u p := by
  have hu1 : ContDiffOn ℝ 1 u (J₂ ×ˢ rodInterval) := hu.of_le one_le_two
  have hdf1 : ContDiffOn ℝ 1 (fderivWithin ℝ u (J₂ ×ˢ rodInterval)) (J₂ ×ˢ rodInterval) :=
    hu.fderivWithin (hJ₂.prod uniqueDiffOn_rodInterval) (m := 1) (by norm_num)
  have ht2 : ContDiffOn ℝ 1 (partialTauOn J₂ u) (J₂ ×ˢ rodInterval) :=
    (hdf1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun _ hq ↦ partialTauOn_eq_fderivWithin hJ₂ hu1 hq
  have heq : partialTauOn J₁ (partialTauOn J₁ u) p = partialTauOn J₁ (partialTauOn J₂ u) p := by
    rw [partialTauOn_def, partialTauOn_def]
    exact derivWithin_congr (fun τ hτ ↦ partialTauOn_mono hJ₁ hJ₂ hsub hu1 ⟨hτ, hp.2⟩)
      (partialTauOn_mono hJ₁ hJ₂ hsub hu1 hp)
  rw [partialTauSqOn_def, partialTauSqOn_def, heq]
  exact partialTauOn_mono hJ₁ hJ₂ hsub ht2 hp

/-- Uniqueness of solutions to the tethered galaxy IBVP (`\label{IBVP2}`) on the overlap
`[0, min T₁ T₂) × [0, 1]`. -/
theorem eqOn_of_isSolutionIBVP2 {σ : ℝ} {K u₁ u₂ : ℝ × ℝ → ℝ} {T₁ T₂ : ℝ≥0∞}
    (hK : ContinuousOn K (stripDomain (min T₁ T₂)))
    (hu₁ : IsSolutionIBVP2 σ K T₁ u₁) (hu₂ : IsSolutionIBVP2 σ K T₂ u₂) :
    Set.EqOn u₁ u₂ (stripDomain (min T₁ T₂)) := by
  let T := min T₁ T₂
  have hT : 0 < T := lt_min hu₁.pos_T hu₂.pos_T
  have hJ := uniqueDiffOn_timeInterval hT
  have hsub1 : timeInterval T ⊆ timeInterval T₁ := timeInterval_mono (min_le_left _ _)
  have hsub2 : timeInterval T ⊆ timeInterval T₂ := timeInterval_mono (min_le_right _ _)
  have hKp : ContinuousOn K (timeInterval T ×ˢ rodInterval) := by rwa [← stripDomain_def]
  have hu1_2 : ContDiffOn ℝ 2 u₁ (timeInterval T₁ ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu₁.contDiffOn
  have hu2_2 : ContDiffOn ℝ 2 u₂ (timeInterval T₂ ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu₂.contDiffOn
  have h1c : ContDiffOn ℝ 2 u₁ (timeInterval T ×ˢ rodInterval) :=
    hu1_2.mono (Set.prod_mono hsub1 Subset.rfl)
  have h2c : ContDiffOn ℝ 2 u₂ (timeInterval T ×ˢ rodInterval) :=
    hu2_2.mono (Set.prod_mono hsub2 Subset.rfl)
  have hw1 : SatisfiesCharacteristicWaveOn (timeInterval T) K u₁ :=
    SatisfiesWavePDEOn.satisfiesCharacteristicWaveOn (convex_timeInterval T)
      (interior_timeInterval_nonempty hT) hKp h1c ((satisfiesWavePDEOn_def _ _ _).mpr fun p hp ↦ by
        rw [partialTauSqOn_mono hJ (uniqueDiffOn_timeInterval hu₁.pos_T) hsub1 hu1_2 hp]
        exact (satisfiesWavePDEOn_def _ _ _).mp hu₁.pde p ⟨hsub1 hp.1, hp.2⟩)
  have hw2 : SatisfiesCharacteristicWaveOn (timeInterval T) K u₂ :=
    SatisfiesWavePDEOn.satisfiesCharacteristicWaveOn (convex_timeInterval T)
      (interior_timeInterval_nonempty hT) hKp h2c ((satisfiesWavePDEOn_def _ _ _).mpr fun p hp ↦ by
        rw [partialTauSqOn_mono hJ (uniqueDiffOn_timeInterval hu₂.pos_T) hsub2 hu2_2 hp]
        exact (satisfiesWavePDEOn_def _ _ _).mp hu₂.pde p ⟨hsub2 hp.1, hp.2⟩)
  have hu1_p : ContDiffOn ℝ 1 u₁ (timeInterval T₁ ×ˢ rodInterval) := hu1_2.of_le one_le_two
  have hu2_p : ContDiffOn ℝ 1 u₂ (timeInterval T₂ ×ˢ rodInterval) := hu2_2.of_le one_le_two
  have h0m : (0 : ℝ) ∈ timeInterval T := zero_mem_timeInterval_iff.mpr hT
  have hres := eqOn_of_charWave_zero_init (.robin σ) hT hT (by rwa [min_self])
    (hu₁.contDiffOn.mono (stripDomain_mono (min_le_left _ _)) |>.of_le one_le_two)
    (hu₂.contDiffOn.mono (stripDomain_mono (min_le_right _ _)) |>.of_le one_le_two)
    hw1 hw2 hu₁.init_pos hu₂.init_pos
    (fun y hy ↦ by
      rw [partialTauOn_mono hJ (uniqueDiffOn_timeInterval hu₁.pos_T) hsub1 hu1_p ⟨h0m, hy⟩]
      exact hu₁.init_vel y hy)
    (fun y hy ↦ by
      rw [partialTauOn_mono hJ (uniqueDiffOn_timeInterval hu₂.pos_T) hsub2 hu2_p ⟨h0m, hy⟩]
      exact hu₂.init_vel y hy)
    (fun τ hτ ↦ ⟨hu₁.bdry_left τ (hsub1 hτ), hu₁.bdry_right τ (hsub1 hτ)⟩)
    (fun τ hτ ↦ ⟨hu₂.bdry_left τ (hsub2 hτ), hu₂.bdry_right τ (hsub2 hτ)⟩)
  rwa [min_self] at hres

/-! ### 2. Raw Dirichlet Contraction Continuation and `C^1` Upgrade -/

/-- Radius `R = ‖u₀‖ + 2 max(‖v₀‖, ‖w₀‖) + 1` for raw `charOpRaw` contraction on `C^1 × C^0 × C^0`
Dirichlet slices. -/
def rawBallRadius (u₀ v₀ w₀ : ℝ → ℝ) : ℝ :=
  rodSupNorm u₀ + 2 * max (rodSupNorm v₀) (rodSupNorm w₀) + 1

theorem rawBallRadius_def (u₀ v₀ w₀ : ℝ → ℝ) :
    rawBallRadius u₀ v₀ w₀ = rodSupNorm u₀ + 2 * max (rodSupNorm v₀) (rodSupNorm w₀) + 1 := by rfl

theorem one_le_rawBallRadius (u₀ v₀ w₀ : ℝ → ℝ) : 1 ≤ rawBallRadius u₀ v₀ w₀ := by
  have := rodSupNorm_nonneg u₀; have := rodSupNorm_nonneg v₀; have := rodSupNorm_nonneg w₀
  rw [rawBallRadius_def]; nlinarith [le_max_left (rodSupNorm v₀) (rodSupNorm w₀)]

private theorem raw_mapsTo_closedBall {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple .dirichlet u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hst : (rawBallRadius u₀ v₀ w₀ +
      4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀)) * (τ₁ - τ₀) ≤ 1) :
    MapsTo (charOpRaw .dirichlet hinit hτ hsmall hK)
      (Metric.closedBall 0 (rawBallRadius u₀ v₀ w₀))
      (Metric.closedBall 0 (rawBallRadius u₀ v₀ w₀)) := by
  intro z hz; set R := rawBallRadius u₀ v₀ w₀; set B := max (rodSupNorm v₀) (rodSupNorm w₀)
  have hR0 : 0 ≤ R := by linarith [one_le_rawBallRadius u₀ v₀ w₀]
  have hΔ : 0 ≤ τ₁ - τ₀ := sub_nonneg.mpr hτ
  have hB0 : 0 ≤ B := le_trans (rodSupNorm_nonneg v₀) (le_max_left _ _)
  have hz_le : ‖z 0‖ + ‖z 1‖ + ‖z 2‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hz0 : ‖z 0‖ ≤ R := by linarith [norm_nonneg (z 1), norm_nonneg (z 2)]
  have hz12 : ‖z 1‖ + ‖z 2‖ ≤ R := by linarith [norm_nonneg (z 0)]
  have hC : 0 ≤ stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) :=
    mul_nonneg (stripSupNorm_nonneg τ₀ τ₁ K) (Real.exp_pos _).le
  set CΔ := stripSupNorm τ₀ τ₁ K * Real.exp (2 * R) * (τ₁ - τ₀)
  have hu_le : ‖charOpRaw .dirichlet hinit hτ hsmall hK z 0‖ ≤ rodSupNorm u₀ + R * (τ₁ - τ₀) := by
    rw [ContinuousMap.norm_le _ (add_nonneg (rodSupNorm_nonneg u₀) (mul_nonneg hR0 hΔ))]
    intro p; rw [Real.norm_eq_abs, charOpRaw_apply_u]
    have hpm := mem_compactStrip_iff.mp p.2
    exact (abs_add_le _ _).trans (add_le_add (abs_le_rodSupNorm hinit.cont_u hpm.2)
      (abs_half_integral_le le_rfl hpm.1.1 hpm.1.2 hR0 hτ hz12 p.1.2))
  have hvw_branch : ∀ {vw₀ : ℝ → ℝ} (hvw₀ : ContinuousOn vw₀ rodInterval)
      (hvwB : rodSupNorm vw₀ ≤ B) {y₁ b₁ a₂ b₂ : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ},
      y₁ ∈ rodInterval → τ₀ ≤ b₁ → b₁ ≤ τ₁ → τ₀ ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ τ₁ →
      |-(vw₀ y₁ - ∫ s in τ₀..b₁, K (stripClamp τ₀ τ₁ hτ (γ₁ s)).1 *
            Real.exp (-2 * stripExt hτ (z 0) (γ₁ s))) -
          ∫ s in a₂..b₂, K (stripClamp τ₀ τ₁ hτ (γ₂ s)).1 *
            Real.exp (-2 * stripExt hτ (z 0) (γ₂ s))| ≤ B + 2 * CΔ := by
    intro vw₀ hvw₀ hvwB y₁ b₁ a₂ b₂ γ₁ γ₂ hy₁ hb1a hb1b ha2 hab2 hb2
    have h1 := abs_integral_le_const_mul le_rfl hb1a hb1b hC fun s _ ↦
      abs_kernExt_le hτ hK hz0 (γ₁ s)
    have h2 := abs_integral_le_const_mul ha2 hab2 hb2 hC fun s _ ↦
      abs_kernExt_le hτ hK hz0 (γ₂ s)
    simp only [kernExt_def] at h1 h2
    have h0 := (abs_le_rodSupNorm hvw₀ hy₁).trans hvwB
    have hsub1 := (abs_sub _ _).trans (add_le_add h0 h1)
    rw [← abs_neg] at hsub1
    linarith [(abs_sub _ _).trans (add_le_add hsub1 h2)]
  have hv_le : ‖charOpRaw .dirichlet hinit hτ hsmall hK z 1‖ ≤ B + 2 * CΔ := by
    rw [ContinuousMap.norm_le _ (add_nonneg hB0 (mul_nonneg zero_le_two (mul_nonneg hC hΔ)))]
    intro p; rw [Real.norm_eq_abs]
    have hτp := (mem_compactStrip_iff.mp p.2).1
    have hlam := mem_rodInterval_iff.mp (mem_compactStrip_iff.mp p.2).2
    by_cases hle : p.1.1 + p.1.2 ≤ 1 + τ₀
    · rw [charOpRaw_apply_v_le _ _ _ _ _ z hle]
      have h1 := abs_integral_le_const_mul le_rfl hτp.1 hτp.2 hC fun s _ ↦
        abs_kernExt_le hτ hK hz0 (s, p.1.2 + p.1.1 - s)
      simp only [kernExt_def] at h1
      have h0 := (abs_le_rodSupNorm hinit.cont_v (mem_rodInterval_plus_init p.2 hle)).trans
        (le_max_left (rodSupNorm v₀) (rodSupNorm w₀))
      have hC0 : 0 ≤ CΔ := mul_nonneg hC hΔ
      linarith [(abs_sub _ _).trans (add_le_add h0 h1)]
    · have hge : 1 + τ₀ ≤ p.1.1 + p.1.2 := le_of_not_ge hle
      rw [charOpRaw_apply_v_ge _ _ _ _ _ z hge, bdryTerm_dirichlet,
        wRight_eq_of_ge _ _ hτ hsmall _ hge]
      exact hvw_branch hinit.cont_w (le_max_right _ _)
        (mem_rodInterval_wRight p.2 hge hsmall) (by linarith [hge])
        (by linarith [hτp.2, hlam.2]) (by linarith [hge]) (by linarith [hlam.2]) hτp.2
  have hw_le : ‖charOpRaw .dirichlet hinit hτ hsmall hK z 2‖ ≤ B + 2 * CΔ := by
    rw [ContinuousMap.norm_le _ (add_nonneg hB0 (mul_nonneg zero_le_two (mul_nonneg hC hΔ)))]
    intro p; rw [Real.norm_eq_abs]
    have hτp := (mem_compactStrip_iff.mp p.2).1
    have hlam := mem_rodInterval_iff.mp (mem_compactStrip_iff.mp p.2).2
    by_cases hle : p.1.1 - p.1.2 ≤ τ₀
    · rw [charOpRaw_apply_w_le _ _ _ _ _ z hle]
      have h1 := abs_integral_le_const_mul le_rfl hτp.1 hτp.2 hC fun s _ ↦
        abs_kernExt_le hτ hK hz0 (s, p.1.2 - p.1.1 + s)
      simp only [kernExt_def] at h1
      have h0 := (abs_le_rodSupNorm hinit.cont_w (mem_rodInterval_minus_init p.2 hle)).trans
        (le_max_right (rodSupNorm v₀) (rodSupNorm w₀))
      have hC0 : 0 ≤ CΔ := mul_nonneg hC hΔ
      linarith [(abs_sub _ _).trans (add_le_add h0 h1)]
    · have hge : τ₀ ≤ p.1.1 - p.1.2 := le_of_not_ge hle
      rw [charOpRaw_apply_w_ge _ _ _ _ _ z hge, bdryTerm_dirichlet,
        vLeft_eq_of_ge _ _ hτ hsmall _ hge]
      exact hvw_branch hinit.cont_v (le_max_left _ _)
        (mem_rodInterval_vLeft p.2 hge hsmall) hge
        (by linarith [hτp.2, hlam.1]) hge (by linarith [hlam.1]) hτp.2
  rw [Metric.mem_closedBall, dist_zero_right, norm_localCharSpace]
  have hsum := add_le_add (add_le_add hu_le hv_le) hw_le
  have hR_eq : (rodSupNorm u₀ + R * (τ₁ - τ₀)) + (B + 2 * CΔ) + (B + 2 * CΔ) =
      (R - 1) + (R + 4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * R)) * (τ₁ - τ₀) := by
    simp only [CΔ, R, rawBallRadius_def, B]; ring
  linarith

private theorem raw_contractingWith {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple .dirichlet u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ ≤ τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hst : (rawBallRadius u₀ v₀ w₀ +
      4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀)) * (τ₁ - τ₀) ≤ 1)
    (hm : contractionConst .dirichlet K (rawBallRadius u₀ v₀ w₀) τ₀ τ₁ * (τ₁ - τ₀) < 1) :
    ContractingWith ⟨contractionConst .dirichlet K (rawBallRadius u₀ v₀ w₀) τ₀ τ₁ * (τ₁ - τ₀),
        mul_nonneg (contractionConst_pos _ _ _ _ _).le (sub_nonneg.mpr hτ)⟩
      ((raw_mapsTo_closedBall hinit hτ hsmall hK hst).restrict
        (charOpRaw .dirichlet hinit hτ hsmall hK) _ _) := by
  have hR_le : rawBallRadius u₀ v₀ w₀ * (τ₁ - τ₀) ≤ 1 := by
    have : 0 ≤ 4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀) * (τ₁ - τ₀) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (stripSupNorm_nonneg τ₀ τ₁ K))
        (Real.exp_pos _).le) (sub_nonneg.mpr hτ)
    linarith [show (rawBallRadius u₀ v₀ w₀ +
        4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀)) * (τ₁ - τ₀) =
      rawBallRadius u₀ v₀ w₀ * (τ₁ - τ₀) +
        4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀) * (τ₁ - τ₀) by ring]
  have hR0 : rodSupNorm u₀ + rawBallRadius u₀ v₀ w₀ * (τ₁ - τ₀) ≤ rawBallRadius u₀ v₀ w₀ := by
    have hle : rodSupNorm u₀ + rawBallRadius u₀ v₀ w₀ * (τ₁ - τ₀) ≤ rodSupNorm u₀ + 1 := by
      linarith
    have hmax : 0 ≤ max (rodSupNorm v₀) (rodSupNorm w₀) :=
      (rodSupNorm_nonneg v₀).trans (le_max_left (rodSupNorm v₀) (rodSupNorm w₀))
    rw [rawBallRadius_def] at hle ⊢; linarith
  have hlip : LipschitzOnWith
      ⟨contractionConst .dirichlet K (rawBallRadius u₀ v₀ w₀) τ₀ τ₁ * (τ₁ - τ₀),
        mul_nonneg (contractionConst_pos _ _ _ _ _).le (sub_nonneg.mpr hτ)⟩
      (charOpRaw .dirichlet hinit hτ hsmall hK) (Metric.closedBall 0 (rawBallRadius u₀ v₀ w₀)) :=
    LipschitzOnWith.of_dist_le_mul fun _ hz₁ _ hz₂ ↦
      dist_charOpRaw_le_aux .dirichlet hinit hτ hsmall hK hR0 le_rfl hz₁ hz₂
  exact ⟨hm, lipschitzOnWith_iff_restrict.mp hlip⟩

private theorem v_along_minus_raw {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple .dirichlet u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOpRaw .dirichlet hinit hτ.le hsmall hK) z)
    {s₁ s₂ ξ : ℝ} (hs : s₁ ≤ s₂) (hs₁ : s₁ ∈ Set.Icc τ₀ τ₁) (hs₂ : s₂ ∈ Set.Icc τ₀ τ₁)
    (hy₁ : ξ - s₁ ∈ rodInterval) (hy₂ : ξ - s₂ ∈ rodInterval) :
    stripExt hτ.le (z 1) (s₂, ξ - s₂) - stripExt hτ.le (z 1) (s₁, ξ - s₁) =
      -∫ s in s₁..s₂, K (s, ξ - s) * Real.exp (-2 * stripExt hτ.le (z 0) (s, ξ - s)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ kernExt K hτ.le (z 0) (s, ξ - s)) volume a b :=
    fun a b ↦ ((continuous_kernExt hτ.le hK (z 0)).comp
      (continuous_id.prodMk (continuous_const.sub continuous_id))).intervalIntegrable a b
  have hkern :
      ∫ s in s₁..s₂, K (s, ξ - s) * Real.exp (-2 * stripExt hτ.le (z 0) (s, ξ - s)) =
        ∫ s in s₁..s₂, kernExt K hτ.le (z 0) (s, ξ - s) :=
    intervalIntegral.integral_congr fun s hsm ↦ by
      have hsI := Set.mem_Icc.mp (Set.uIcc_of_le hs ▸ hsm)
      have hm : (s, ξ - s) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr
        ⟨⟨hs₁.1.trans hsI.1, hsI.2.trans hs₂.2⟩,
         mem_rodInterval_iff.mpr ⟨by linarith [(mem_rodInterval_iff.mp hy₂).1, hsI.2],
           by linarith [(mem_rodInterval_iff.mp hy₁).2, hsI.1]⟩⟩
      rw [kernExt_def, stripClamp_coe_eq_self hτ.le hm]
  rw [hkern]
  have hzpt : ∀ {s : ℝ} (hsm : s ∈ Set.Icc τ₀ τ₁) (hym : ξ - s ∈ rodInterval),
      stripExt hτ.le (z 1) (s, ξ - s) = charOpRaw .dirichlet hinit hτ.le hsmall hK z 1
        ⟨(s, ξ - s), mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hsm, hym⟩⟩ := fun {s} hsm hym ↦ by
    let p : compactStrip τ₀ τ₁ := ⟨(s, ξ - s), mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hsm, hym⟩⟩
    rw [stripExt_eq_apply hτ.le _ p.2]; exact congrArg (fun φ ↦ φ 1 p) hz.eq.symm
  have hz₁ := hzpt hs₁ hy₁; have hz₂ := hzpt hs₂ hy₂
  by_cases hξ : ξ ≤ 1 + τ₀
  · rw [charOpRaw_apply_v_le _ _ _ _ _ z (by dsimp; linarith)] at hz₁ hz₂
    simp only [← kernExt_def] at hz₁ hz₂; simp_rw [sub_add_cancel] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint τ₀ s₁) (hint s₁ s₂)]
  · push Not at hξ
    rw [charOpRaw_apply_v_ge _ _ _ _ _ z (by dsimp; linarith)] at hz₁ hz₂
    simp only [uRight_def, wRight_def, ← kernExt_def,
      show s₁ + (ξ - s₁) - 1 = ξ - 1 by ring, show s₂ + (ξ - s₂) - 1 = ξ - 1 by ring,
      show 2 - s₁ - (ξ - s₁) = 2 - ξ by ring, show 2 - s₂ - (ξ - s₂) = 2 - ξ by ring] at hz₁ hz₂
    simp_rw [sub_add_cancel] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint (ξ - 1) s₁) (hint s₁ s₂)]

private theorem w_along_plus_raw {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple .dirichlet u₀ v₀ w₀) {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2) (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    {z : LocalCharSpace τ₀ τ₁} (hz : IsFixedPt (charOpRaw .dirichlet hinit hτ.le hsmall hK) z)
    {s₁ s₂ η : ℝ} (hs : s₁ ≤ s₂) (hs₁ : s₁ ∈ Set.Icc τ₀ τ₁) (hs₂ : s₂ ∈ Set.Icc τ₀ τ₁)
    (hy₁ : η + s₁ ∈ rodInterval) (hy₂ : η + s₂ ∈ rodInterval) :
    stripExt hτ.le (z 2) (s₂, η + s₂) - stripExt hτ.le (z 2) (s₁, η + s₁) =
      -∫ s in s₁..s₂, K (s, η + s) * Real.exp (-2 * stripExt hτ.le (z 0) (s, η + s)) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ kernExt K hτ.le (z 0) (s, η + s)) volume a b :=
    fun a b ↦ ((continuous_kernExt hτ.le hK (z 0)).comp
      (continuous_id.prodMk (continuous_const.add continuous_id))).intervalIntegrable a b
  have hkern :
      ∫ s in s₁..s₂, K (s, η + s) * Real.exp (-2 * stripExt hτ.le (z 0) (s, η + s)) =
        ∫ s in s₁..s₂, kernExt K hτ.le (z 0) (s, η + s) :=
    intervalIntegral.integral_congr fun s hsm ↦ by
      have hsI := Set.mem_Icc.mp (Set.uIcc_of_le hs ▸ hsm)
      have hm : (s, η + s) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr
        ⟨⟨hs₁.1.trans hsI.1, hsI.2.trans hs₂.2⟩,
         mem_rodInterval_iff.mpr ⟨by linarith [(mem_rodInterval_iff.mp hy₁).1, hsI.1],
           by linarith [(mem_rodInterval_iff.mp hy₂).2, hsI.2]⟩⟩
      rw [kernExt_def, stripClamp_coe_eq_self hτ.le hm]
  rw [hkern]
  have hzpt : ∀ {s : ℝ} (hsm : s ∈ Set.Icc τ₀ τ₁) (hym : η + s ∈ rodInterval),
      stripExt hτ.le (z 2) (s, η + s) = charOpRaw .dirichlet hinit hτ.le hsmall hK z 2
        ⟨(s, η + s), mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hsm, hym⟩⟩ := fun {s} hsm hym ↦ by
    let p : compactStrip τ₀ τ₁ := ⟨(s, η + s), mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hsm, hym⟩⟩
    rw [stripExt_eq_apply hτ.le _ p.2]; exact congrArg (fun φ ↦ φ 2 p) hz.eq.symm
  have hz₁ := hzpt hs₁ hy₁; have hz₂ := hzpt hs₂ hy₂
  by_cases hη : -η ≤ τ₀
  · rw [charOpRaw_apply_w_le _ _ _ _ _ z (by dsimp; linarith)] at hz₁ hz₂
    simp only [← kernExt_def] at hz₁ hz₂; simp_rw [add_sub_cancel_right] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint τ₀ s₁) (hint s₁ s₂)]
  · push Not at hη
    rw [charOpRaw_apply_w_ge _ _ _ _ _ z (by dsimp; linarith)] at hz₁ hz₂
    simp only [uLeft_def, vLeft_def, ← kernExt_def,
      show s₁ - (η + s₁) = -η by ring, show s₂ - (η + s₂) = -η by ring] at hz₁ hz₂
    simp_rw [add_sub_cancel_right] at hz₁ hz₂
    linarith [intervalIntegral.integral_add_adjacent_intervals (hint (-η) s₁) (hint s₁ s₂)]

/-- Local Dirichlet contraction continuation from any `C^1 × C^0 × C^0` compatible initial
triple `(u₀, v₀, w₀)` satisfying `2 u₀' = v₀ - w₀` on `[0, 1]`. -/
theorem rawContraction_exists_c1 {u₀ v₀ w₀ : ℝ → ℝ}
    (hinit : CompatibleInitTriple .dirichlet u₀ v₀ w₀) (hu₀_c1 : ContDiffOn ℝ 1 u₀ rodInterval)
    (hderiv : ∀ y ∈ rodInterval, 2 * derivWithin u₀ rodInterval y = v₀ y - w₀ y)
    {K : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (hτ : τ₀ < τ₁) (hsmall : τ₁ - τ₀ < 1 / 2)
    (hK : ContinuousOn K (compactStrip τ₀ τ₁))
    (hst : (rawBallRadius u₀ v₀ w₀ +
      4 * stripSupNorm τ₀ τ₁ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀)) * (τ₁ - τ₀) ≤ 1)
    (hm : contractionConst .dirichlet K (rawBallRadius u₀ v₀ w₀) τ₀ τ₁ * (τ₁ - τ₀) < 1) :
    ∃ u : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 u (compactStrip τ₀ τ₁) ∧
      SatisfiesCharacteristicWaveOn (Set.Icc τ₀ τ₁) K u ∧
      (∀ y ∈ rodInterval, u (τ₀, y) = u₀ y ∧
        partialTauOn (Set.Icc τ₀ τ₁) u (τ₀, y) = (1 / 2) * (v₀ y + w₀ y)) ∧
      (∀ τ ∈ Set.Icc τ₀ τ₁, u (τ, 0) = 0 ∧ u (τ, 1) = 0) := by
  let z := (raw_contractingWith hinit hτ.le hsmall hK hst hm).efixedPoint'
    (charOpRaw .dirichlet hinit hτ.le hsmall hK) isComplete_closedBall_localCharSpace
    (raw_mapsTo_closedBall hinit hτ.le hsmall hK hst) 0
    (Metric.mem_closedBall_self (by linarith [one_le_rawBallRadius u₀ v₀ w₀])) (edist_ne_top _ _)
  have hz : IsFixedPt (charOpRaw .dirichlet hinit hτ.le hsmall hK) z :=
    ContractingWith.efixedPoint_isFixedPt' isComplete_closedBall_localCharSpace
      (raw_mapsTo_closedBall hinit hτ.le hsmall hK hst)
      (raw_contractingWith hinit hτ.le hsmall hK hst hm)
      (Metric.mem_closedBall_self (by linarith [one_le_rawBallRadius u₀ v₀ w₀])) (edist_ne_top _ _)
  let u : ℝ × ℝ → ℝ := stripExt hτ.le (z 0)
  let v : ℝ × ℝ → ℝ := stripExt hτ.le (z 1)
  let w : ℝ × ℝ → ℝ := stripExt hτ.le (z 2)
  have hvw0 : ∀ {y : ℝ}, y ∈ rodInterval → v (τ₀, y) = v₀ y ∧ w (τ₀, y) = w₀ y := fun {y} hy ↦ by
    have hym := mem_rodInterval_iff.mp hy
    let p₀ : compactStrip τ₀ τ₁ := ⟨(τ₀, y), mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ.le⟩, hy⟩⟩
    have hzpt (i : Fin 3) : stripExt hτ.le (z i) p₀.1 =
        charOpRaw .dirichlet hinit hτ.le hsmall hK z i p₀ := by
      rw [stripExt_eq_apply hτ.le _ p₀.2]; exact congrArg (fun φ ↦ φ i p₀) hz.eq.symm
    have hz1 := hzpt 1; have hz2 := hzpt 2
    rw [charOpRaw_apply_v_le _ _ _ _ _ z (p := p₀) (by dsimp [p₀]; linarith [hym.2])] at hz1
    rw [charOpRaw_apply_w_le _ _ _ _ _ z (p := p₀) (by dsimp [p₀]; linarith [hym.1])] at hz2
    simp only [p₀, intervalIntegral.integral_same, sub_zero, add_sub_cancel_right,
      sub_add_cancel] at hz1 hz2
    exact ⟨hz1, hz2⟩
  have hpot : ∀ {τ a b : ℝ}, τ ∈ Set.Icc τ₀ τ₁ → 0 ≤ a → a ≤ b → b ≤ 1 →
      u (τ, b) - u (τ, a) = (1 / 2) * ∫ y in a..b, (v (τ, y) - w (τ, y)) := by
    intro τ a b hτmem ha hab hb
    have hsub_rod : Set.Icc a b ⊆ rodInterval := by
      rw [rodInterval_def]; exact Set.Icc_subset_Icc ha hb
    have hsub_rect : Set.Icc τ₀ τ ×ˢ Set.Icc a b ⊆ compactStrip τ₀ τ₁ := fun ⟨s, y⟩ ⟨hs, hy⟩ ↦
      mem_compactStrip_iff.mpr ⟨⟨hs.1, hs.2.trans hτmem.2⟩, hsub_rod hy⟩
    have hrect := rect_potential_sub_eq_of_char hτmem.1 hab
      ((hK.mul (Real.continuous_exp.comp_continuousOn
        ((continuous_stripExt hτ.le (z 0)).continuousOn.const_smul (-2 : ℝ)))).mono hsub_rect)
      ((continuous_stripExt hτ.le (z 1)).continuousOn.mono hsub_rect)
      ((continuous_stripExt hτ.le (z 2)).continuousOn.mono hsub_rect)
      (fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ v_along_minus_raw hinit hτ hsmall hK hz hs
        ⟨hs₁.1, hs₁.2.trans hτmem.2⟩ ⟨hs₂.1, hs₂.2.trans hτmem.2⟩ (hsub_rod hy₁) (hsub_rod hy₂))
      (fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ w_along_plus_raw hinit hτ hsmall hK hz hs
        ⟨hs₁.1, hs₁.2.trans hτmem.2⟩ ⟨hs₂.1, hs₂.2.trans hτmem.2⟩ (hsub_rod hy₁) (hsub_rod hy₂))
    have hdu₀ : ContinuousOn (derivWithin u₀ rodInterval) rodInterval :=
      hu₀_c1.continuousOn_derivWithin uniqueDiffOn_rodInterval le_rfl
    have hftc : ∫ y in a..b, derivWithin u₀ rodInterval y = u₀ b - u₀ a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (hu₀_c1.continuousOn.mono hsub_rod) (fun y hy ↦ ?_) (ii_Icc hab (hdu₀.mono hsub_rod))
      have hy_r := hsub_rod ⟨hy.1.le, hy.2.le⟩
      have hd := (hu₀_c1.differentiableOn one_ne_zero y hy_r).hasDerivWithinAt
      rw [← hd.derivWithin (uniqueDiffOn_rodInterval y hy_r)]
      exact hd.hasDerivAt (rodInterval_def ▸ Icc_mem_nhds (by linarith [hy.1]) (by linarith [hy.2]))
    have hinit_int : ∫ y in a..b, (v (τ₀, y) - w (τ₀, y)) = 2 * (u₀ b - u₀ a) := by
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y hy ↦ by
        have hyr := hsub_rod (Set.uIcc_of_le hab ▸ hy)
        rw [(hvw0 hyr).1, (hvw0 hyr).2, hderiv y hyr]
    have hu_at {y : ℝ} (hy : y ∈ rodInterval) :
        u (τ, y) = u₀ y + (1 / 2) * ∫ s in τ₀..τ, (v (s, y) + w (s, y)) := by
      have hp : (τ, y) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hτmem, hy⟩
      rw [show u (τ, y) = z 0 ⟨(τ, y), hp⟩ from stripExt_eq_apply hτ.le _ hp,
        congrArg (fun φ ↦ φ 0 ⟨(τ, y), hp⟩) hz.eq.symm, charOpRaw_apply_u]
    linarith [hu_at (hsub_rod ⟨le_rfl, hab⟩), hu_at (hsub_rod ⟨hab, le_rfl⟩)]
  let ut : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (v p + w p)
  let ul : ℝ × ℝ → ℝ := fun p ↦ (1 / 2) * (v p - w p)
  have hut_c : Continuous ut :=
    continuous_const.mul ((continuous_stripExt hτ.le (z 1)).add (continuous_stripExt hτ.le (z 2)))
  have hul_c : Continuous ul :=
    continuous_const.mul ((continuous_stripExt hτ.le (z 1)).sub (continuous_stripExt hτ.le (z 2)))
  obtain ⟨hu_c1, hut_eq, hul_eq⟩ := contDiffOn_one_compactStrip_of_partials hτ
      hut_c.continuousOn hul_c.continuousOn
      (fun p hp ↦ by
        have hp_m := mem_compactStrip_iff.mp hp
        have hφ_c : Continuous (fun s ↦ ut (s, p.2)) :=
          hut_c.comp (continuous_id.prodMk continuous_const)
        have hu_eq : ∀ τ ∈ Set.Icc τ₀ τ₁, u (τ, p.2) = u₀ p.2 + ∫ s in τ₀..τ, ut (s, p.2) :=
          fun τ hτm ↦ by
            have hτp : (τ, p.2) ∈ compactStrip τ₀ τ₁ :=
              mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hτm, hp_m.2⟩
            rw [show u (τ, p.2) = z 0 ⟨(τ, p.2), hτp⟩ from stripExt_eq_apply hτ.le _ hτp,
              congrArg (fun ψ ↦ ψ 0 ⟨(τ, p.2), hτp⟩) hz.eq.symm, charOpRaw_apply_u]
            dsimp only [ut, v, w]; rw [intervalIntegral.integral_const_mul]
        exact ((intervalIntegral.integral_hasDerivAt_right (hφ_c.intervalIntegrable τ₀ p.1)
          (hφ_c.stronglyMeasurableAtFilter _ _) hφ_c.continuousAt).const_add
          (u₀ p.2)).hasDerivWithinAt.congr hu_eq (hu_eq p.1 (Set.mem_Icc.mpr hp_m.1)))
      (fun p hp ↦ by
        have hp_m := mem_compactStrip_iff.mp hp
        have hψ_c : Continuous (fun y ↦ ul (p.1, y)) :=
          hul_c.comp (continuous_const.prodMk continuous_id)
        have hu_eq : ∀ y ∈ rodInterval,
            u (p.1, y) = u (p.1, 0) + ∫ r in (0 : ℝ)..y, ul (p.1, r) := fun y hy ↦ by
          have hym := mem_rodInterval_iff.mp hy
          dsimp only [ul]; rw [intervalIntegral.integral_const_mul]
          linarith [hpot (Set.mem_Icc.mpr hp_m.1) le_rfl hym.1 hym.2]
        exact ((intervalIntegral.integral_hasDerivAt_right (hψ_c.intervalIntegrable 0 p.2)
          (hψ_c.stronglyMeasurableAtFilter _ _) hψ_c.continuousAt).const_add
          (u (p.1, 0))).hasDerivWithinAt.congr hu_eq (hu_eq p.2 hp_m.2))
  have hnp : ∀ p ∈ compactStrip τ₀ τ₁, nullPlusOn (Set.Icc τ₀ τ₁) u p = v p := fun p hp ↦ by
    rw [nullPlusOn_def, hut_eq p hp, hul_eq p hp]; dsimp [ut, ul]; ring
  have hnm : ∀ p ∈ compactStrip τ₀ τ₁, nullMinusOn (Set.Icc τ₀ τ₁) u p = w p := fun p hp ↦ by
    rw [nullMinusOn_def, hut_eq p hp, hul_eq p hp]; dsimp [ut, ul]; ring
  refine ⟨u, hu_c1, ⟨?_, ?_⟩, fun y hy ↦ ?_, fun τ hτm ↦ ?_⟩
  · intro s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂
    rw [hnp _ (mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hs₂, hy₂⟩),
      hnp _ (mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hs₁, hy₁⟩)]
    exact v_along_minus_raw hinit hτ hsmall hK hz hs hs₁ hs₂ hy₁ hy₂
  · intro s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂
    rw [hnm _ (mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hs₂, hy₂⟩),
      hnm _ (mem_compactStrip_iff.mpr ⟨Set.mem_Icc.mp hs₁, hy₁⟩)]
    exact w_along_plus_raw hinit hτ hsmall hK hz hs hs₁ hs₂ hy₁ hy₂
  · have hp₀ : (τ₀, y) ∈ compactStrip τ₀ τ₁ := mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ.le⟩, hy⟩
    refine ⟨?_, ?_⟩
    · rw [show u (τ₀, y) = z 0 ⟨(τ₀, y), hp₀⟩ from stripExt_eq_apply hτ.le _ hp₀,
        congrArg (fun ψ ↦ ψ 0 ⟨(τ₀, y), hp₀⟩) hz.eq.symm, charOpRaw_apply_u]; simp
    · rw [hut_eq _ hp₀]; dsimp [ut]; rw [(hvw0 hy).1, (hvw0 hy).2]
  · have htr := (compatibleInitTriple_slice_of_isFixedPt .dirichlet hinit hτ.le hsmall hK hz
      hτm.1 hτm.2).bdry
    simp only [sliceFn_def] at htr; exact ⟨htr.1, htr.2.1⟩

/-! ### 3. Time Gluing Across `[0, τ₀]` and `[τ₀, τ₁]` -/

/-- Piecewise-in-time patching of `f₁` (for `τ ≤ τ₀`) and `f₂` (for `τ > τ₀`). -/
def glueTime (τ₀ : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ τ₀ then f₁ p else f₂ p

@[simp] theorem glueTime_left {τ₀ : ℝ} (f₁ f₂ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 ≤ τ₀) :
    glueTime τ₀ f₁ f₂ p = f₁ p := by simp [glueTime, hp]

theorem glueTime_right {τ₀ : ℝ} (f₁ f₂ : ℝ × ℝ → ℝ)
    (hmatch : ∀ y ∈ rodInterval, f₁ (τ₀, y) = f₂ (τ₀, y)) {p : ℝ × ℝ}
    (hpτ : τ₀ ≤ p.1) (hpy : p.2 ∈ rodInterval) :
    glueTime τ₀ f₁ f₂ p = f₂ p := by
  rcases eq_or_lt_of_le hpτ with h | h
  · simp only [glueTime, h.symm, le_rfl, ↓reduceIte]
    have hpt : p = (τ₀, p.2) := by ext <;> [exact h.symm; rfl]
    rw [hpt]; exact hmatch p.2 hpy
  · simp [glueTime, not_le.mpr h]

theorem glueTime_continuousOn {τ₀ τ₁ : ℝ} (f₁ f₂ : ℝ × ℝ → ℝ)
    (h1 : ContinuousOn f₁ (compactStrip 0 τ₀)) (h2 : ContinuousOn f₂ (compactStrip τ₀ τ₁))
    (hmatch : ∀ y ∈ rodInterval, f₁ (τ₀, y) = f₂ (τ₀, y)) :
    ContinuousOn (glueTime τ₀ f₁ f₂) (compactStrip 0 τ₁) := by
  by_cases h01 : 0 ≤ τ₀ ∧ τ₀ ≤ τ₁
  · have hcov : compactStrip 0 τ₁ = compactStrip 0 τ₀ ∪ compactStrip τ₀ τ₁ := by
      rw [compactStrip_def, compactStrip_def, compactStrip_def, ← Set.union_prod,
        Set.Icc_union_Icc_eq_Icc h01.1 h01.2]
    rw [hcov]
    refine ContinuousOn.union_of_isClosed
      (h1.congr fun p hp ↦ glueTime_left f₁ f₂ (mem_compactStrip_iff.mp hp).1.2)
      (h2.congr fun p hp ↦
        glueTime_right f₁ f₂ hmatch (mem_compactStrip_iff.mp hp).1.1 (mem_compactStrip_iff.mp hp).2)
      (isCompact_compactStrip 0 τ₀).isClosed (isCompact_compactStrip τ₀ τ₁).isClosed
  · rcases le_or_gt τ₀ 0 with h | h
    · have hsub : compactStrip 0 τ₁ ⊆ compactStrip τ₀ τ₁ := fun _ hp ↦
        mem_compactStrip_iff.mpr ⟨⟨h.trans (mem_compactStrip_iff.mp hp).1.1,
          (mem_compactStrip_iff.mp hp).1.2⟩, (mem_compactStrip_iff.mp hp).2⟩
      exact (h2.mono hsub).congr fun p hp ↦ glueTime_right f₁ f₂ hmatch
        (h.trans (mem_compactStrip_iff.mp hp).1.1) (mem_compactStrip_iff.mp hp).2
    · have hlt : τ₁ < τ₀ := by by_contra hle; exact h01 ⟨h.le, le_of_not_gt hle⟩
      have hsub : compactStrip 0 τ₁ ⊆ compactStrip 0 τ₀ := fun _ hp ↦
        mem_compactStrip_iff.mpr ⟨⟨(mem_compactStrip_iff.mp hp).1.1,
          (mem_compactStrip_iff.mp hp).1.2.trans hlt.le⟩, (mem_compactStrip_iff.mp hp).2⟩
      exact (h1.mono hsub).congr fun p hp ↦
        glueTime_left f₁ f₂ ((mem_compactStrip_iff.mp hp).1.2.trans hlt.le)

private theorem glue_c1_partials {τ₀ τ₁ : ℝ} (h0τ₀ : 0 < τ₀) (hτ₀τ₁ : τ₀ < τ₁)
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContDiffOn ℝ 1 u₁ (compactStrip 0 τ₀)) (hu₂ : ContDiffOn ℝ 1 u₂ (compactStrip τ₀ τ₁))
    (hmatch_u : ∀ y ∈ rodInterval, u₁ (τ₀, y) = u₂ (τ₀, y))
    (hmatch_ut : ∀ y ∈ rodInterval,
      partialTauOn (Set.Icc 0 τ₀) u₁ (τ₀, y) = partialTauOn (Set.Icc τ₀ τ₁) u₂ (τ₀, y)) :
    let u := glueTime τ₀ u₁ u₂
    ContDiffOn ℝ 1 u (compactStrip 0 τ₁) ∧
      (∀ p ∈ compactStrip 0 τ₁,
        partialTauOn (Set.Icc 0 τ₁) u p =
          glueTime τ₀ (partialTauOn (Set.Icc 0 τ₀) u₁) (partialTauOn (Set.Icc τ₀ τ₁) u₂) p) ∧
      (∀ p ∈ compactStrip 0 τ₁,
        partialLambda u p = glueTime τ₀ (partialLambda u₁) (partialLambda u₂) p) := by
  intro u
  have hu₁' : ContDiffOn ℝ 1 u₁ (Set.Icc 0 τ₀ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hu₂' : ContDiffOn ℝ 1 u₂ (Set.Icc τ₀ τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hJ₁ := uniqueDiffOn_Icc h0τ₀; have hJ₂ := uniqueDiffOn_Icc hτ₀τ₁
  have hut₁_c : ContinuousOn (partialTauOn (Set.Icc 0 τ₀) u₁) (compactStrip 0 τ₀) := by
    rw [compactStrip_def]; exact continuousOn_partialTauOn hJ₁ hu₁'
  have hut₂_c : ContinuousOn (partialTauOn (Set.Icc τ₀ τ₁) u₂) (compactStrip τ₀ τ₁) := by
    rw [compactStrip_def]; exact continuousOn_partialTauOn hJ₂ hu₂'
  have hul₁_c : ContinuousOn (partialLambda u₁) (compactStrip 0 τ₀) := by
    rw [compactStrip_def]; exact continuousOn_partialLambda hJ₁ hu₁'
  have hul₂_c : ContinuousOn (partialLambda u₂) (compactStrip τ₀ τ₁) := by
    rw [compactStrip_def]; exact continuousOn_partialLambda hJ₂ hu₂'
  have hmatch_ul : ∀ y ∈ rodInterval, partialLambda u₁ (τ₀, y) = partialLambda u₂ (τ₀, y) :=
    fun y hy ↦ by
      rw [partialLambda_def, partialLambda_def]
      exact derivWithin_congr (fun z hz ↦ hmatch_u z hz) (hmatch_u y hy)
  let ut := glueTime τ₀ (partialTauOn (Set.Icc 0 τ₀) u₁) (partialTauOn (Set.Icc τ₀ τ₁) u₂)
  let ul := glueTime τ₀ (partialLambda u₁) (partialLambda u₂)
  have hut_c : ContinuousOn ut (compactStrip 0 τ₁) :=
    glueTime_continuousOn _ _ hut₁_c hut₂_c hmatch_ut
  have hul_c : ContinuousOn ul (compactStrip 0 τ₁) :=
    glueTime_continuousOn _ _ hul₁_c hul₂_c hmatch_ul
  refine contDiffOn_one_compactStrip_of_partials (h0τ₀.trans hτ₀τ₁) hut_c hul_c ?_ ?_
  · intro p hp; have hpm := mem_compactStrip_iff.mp hp
    have hpw := hasDerivWithinAt_piecewise_Icc (φ := fun τ ↦ u (τ, p.2))
      ⟨h0τ₀.le, hτ₀τ₁.le⟩ hpm.1 (d₁ := partialTauOn (Set.Icc 0 τ₀) u₁ p)
      (d₂ := partialTauOn (Set.Icc τ₀ τ₁) u₂ p)
      (fun hp1 ↦ (hasDerivWithinAt_partialTauOn hJ₁ hu₁' ⟨⟨hpm.1.1, hp1⟩, hpm.2⟩).congr
        (fun τ hτ ↦ glueTime_left _ _ hτ.2) (glueTime_left _ _ hp1))
      (fun hp1 ↦ (hasDerivWithinAt_partialTauOn hJ₂ hu₂' ⟨⟨hp1, hpm.1.2⟩, hpm.2⟩).congr
        (fun τ hτ ↦ glueTime_right _ _ hmatch_u hτ.1 hpm.2) (glueTime_right _ _ hmatch_u hp1 hpm.2))
      fun heq ↦ by
        have hpeq : p = (τ₀, p.2) := by ext <;> [exact heq; rfl]
        rw [hpeq]; exact hmatch_ut p.2 hpm.2
    exact hpw.congr_deriv (by
      by_cases hle : p.1 ≤ τ₀
      · simp [glueTime, hle]
      · simp [glueTime, hle])
  · intro p hp; have hpm := mem_compactStrip_iff.mp hp
    by_cases hle : p.1 ≤ τ₀
    · rw [glueTime_left _ _ hle]
      exact (hasDerivWithinAt_partialLambda hu₁' ⟨⟨hpm.1.1, hle⟩, hpm.2⟩).congr
        (fun y _ ↦ glueTime_left _ _ hle) (glueTime_left _ _ hle)
    · have hp1 : τ₀ ≤ p.1 := (not_le.mp hle).le
      rw [glueTime_right _ _ hmatch_ul hp1 hpm.2]
      exact (hasDerivWithinAt_partialLambda hu₂' ⟨⟨hp1, hpm.1.2⟩, hpm.2⟩).congr
        (fun y hy ↦ glueTime_right _ _ hmatch_u hp1 hy)
        (glueTime_right _ _ hmatch_u hp1 hpm.2)

/-- Glues two `C^1` characteristic wave solutions across `τ₀ ∈ (0, τ₁)` into a `C^1`
characteristic wave solution on `compactStrip 0 τ₁`. -/
theorem glue_char_c1 {K u₁ u₂ : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (h0τ₀ : 0 < τ₀) (hτ₀τ₁ : τ₀ < τ₁)
    (hK : ContinuousOn K (compactStrip 0 τ₁))
    (hu₁ : ContDiffOn ℝ 1 u₁ (compactStrip 0 τ₀)) (hu₂ : ContDiffOn ℝ 1 u₂ (compactStrip τ₀ τ₁))
    (hw₁ : SatisfiesCharacteristicWaveOn (Set.Icc 0 τ₀) K u₁)
    (hw₂ : SatisfiesCharacteristicWaveOn (Set.Icc τ₀ τ₁) K u₂)
    (hmatch_u : ∀ y ∈ rodInterval, u₁ (τ₀, y) = u₂ (τ₀, y))
    (hmatch_ut : ∀ y ∈ rodInterval,
      partialTauOn (Set.Icc 0 τ₀) u₁ (τ₀, y) = partialTauOn (Set.Icc τ₀ τ₁) u₂ (τ₀, y)) :
    let u := glueTime τ₀ u₁ u₂
    ContDiffOn ℝ 1 u (compactStrip 0 τ₁) ∧
      SatisfiesCharacteristicWaveOn (Set.Icc 0 τ₁) K u ∧
      (∀ p ∈ compactStrip 0 τ₀,
        partialTauOn (Set.Icc 0 τ₁) u p = partialTauOn (Set.Icc 0 τ₀) u₁ p ∧
          partialLambda u p = partialLambda u₁ p) ∧
      (∀ p ∈ compactStrip τ₀ τ₁,
        partialTauOn (Set.Icc 0 τ₁) u p = partialTauOn (Set.Icc τ₀ τ₁) u₂ p ∧
          partialLambda u p = partialLambda u₂ p) := by
  intro u
  obtain ⟨hu_c1, hut_eq, hul_eq⟩ := glue_c1_partials h0τ₀ hτ₀τ₁ hu₁ hu₂ hmatch_u hmatch_ut
  have hmatch_ul : ∀ y ∈ rodInterval, partialLambda u₁ (τ₀, y) = partialLambda u₂ (τ₀, y) :=
    fun y hy ↦ by
      rw [partialLambda_def, partialLambda_def]
      exact derivWithin_congr (fun z hz ↦ hmatch_u z hz) (hmatch_u y hy)
  have hnp_l : ∀ p ∈ compactStrip 0 τ₀,
      nullPlusOn (Set.Icc 0 τ₁) u p = nullPlusOn (Set.Icc 0 τ₀) u₁ p := fun p hp ↦ by
    have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨hpm.1.1, hpm.1.2.trans hτ₀τ₁.le⟩, hpm.2⟩
    rw [nullPlusOn_def, nullPlusOn_def, hut_eq p hp1, hul_eq p hp1,
      glueTime_left _ _ hpm.1.2, glueTime_left _ _ hpm.1.2]
  have hnp_r : ∀ p ∈ compactStrip τ₀ τ₁,
      nullPlusOn (Set.Icc 0 τ₁) u p = nullPlusOn (Set.Icc τ₀ τ₁) u₂ p := fun p hp ↦ by
    have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le.trans hpm.1.1, hpm.1.2⟩, hpm.2⟩
    rw [nullPlusOn_def, nullPlusOn_def, hut_eq p hp1, hul_eq p hp1,
      glueTime_right _ _ hmatch_ut hpm.1.1 hpm.2, glueTime_right _ _ hmatch_ul hpm.1.1 hpm.2]
  have hnm_l : ∀ p ∈ compactStrip 0 τ₀,
      nullMinusOn (Set.Icc 0 τ₁) u p = nullMinusOn (Set.Icc 0 τ₀) u₁ p := fun p hp ↦ by
    have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨hpm.1.1, hpm.1.2.trans hτ₀τ₁.le⟩, hpm.2⟩
    rw [nullMinusOn_def, nullMinusOn_def, hut_eq p hp1, hul_eq p hp1,
      glueTime_left _ _ hpm.1.2, glueTime_left _ _ hpm.1.2]
  have hnm_r : ∀ p ∈ compactStrip τ₀ τ₁,
      nullMinusOn (Set.Icc 0 τ₁) u p = nullMinusOn (Set.Icc τ₀ τ₁) u₂ p := fun p hp ↦ by
    have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le.trans hpm.1.1, hpm.1.2⟩, hpm.2⟩
    rw [nullMinusOn_def, nullMinusOn_def, hut_eq p hp1, hul_eq p hp1,
      glueTime_right _ _ hmatch_ut hpm.1.1 hpm.2, glueTime_right _ _ hmatch_ul hpm.1.1 hpm.2]
  have hF_c : ContinuousOn (fun p ↦ K p * Real.exp (-2 * u p)) (compactStrip 0 τ₁) :=
    hK.mul (Real.continuous_exp.comp_continuousOn (hu_c1.continuousOn.const_smul (-2 : ℝ)))
  refine ⟨hu_c1, ⟨?_, ?_⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · intro s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂
    by_cases h2 : s₂ ≤ τ₀
    · rw [hnp_l _ (mem_compactStrip_iff.mpr ⟨⟨hs₂.1, h2⟩, hy₂⟩),
        hnp_l _ (mem_compactStrip_iff.mpr ⟨⟨hs₁.1, hs.trans h2⟩, hy₁⟩),
        hw₁.nullPlus_along_minus hs ⟨hs₁.1, hs.trans h2⟩ ⟨hs₂.1, h2⟩ hy₁ hy₂]
      congr 1; refine intervalIntegral.integral_congr fun s hsm ↦ ?_
      have hsI := Set.uIcc_of_le hs ▸ hsm
      rw [show u (s, ξ - s) = u₁ (s, ξ - s) from glueTime_left _ _ (hsI.2.trans h2)]
    · by_cases h1 : τ₀ ≤ s₁
      · rw [hnp_r _ (mem_compactStrip_iff.mpr ⟨⟨h1.trans hs, hs₂.2⟩, hy₂⟩),
          hnp_r _ (mem_compactStrip_iff.mpr ⟨⟨h1, hs₁.2⟩, hy₁⟩),
          hw₂.nullPlus_along_minus hs ⟨h1, hs₁.2⟩ ⟨h1.trans hs, hs₂.2⟩ hy₁ hy₂]
        congr 1; refine intervalIntegral.integral_congr fun s hsm ↦ ?_
        have hsI := Set.uIcc_of_le hs ▸ hsm
        have hym : ξ - s ∈ rodInterval := mem_rodInterval_iff.mpr
          ⟨by linarith [(mem_rodInterval_iff.mp hy₂).1, hsI.2],
           by linarith [(mem_rodInterval_iff.mp hy₁).2, hsI.1]⟩
        rw [show u (s, ξ - s) = u₂ (s, ξ - s) from
          glueTime_right _ _ hmatch_u (h1.trans hsI.1) hym]
      · push Not at h1 h2
        have hy0 : ξ - τ₀ ∈ rodInterval := mem_rodInterval_iff.mpr
          ⟨by linarith [(mem_rodInterval_iff.mp hy₂).1, h2],
           by linarith [(mem_rodInterval_iff.mp hy₁).2, h1]⟩
        have hw_l := hw₁.nullPlus_along_minus h1.le ⟨hs₁.1, h1.le⟩ ⟨h0τ₀.le, le_rfl⟩ hy₁ hy0
        have hw_r := hw₂.nullPlus_along_minus h2.le ⟨le_rfl, hτ₀τ₁.le⟩ ⟨h2.le, hs₂.2⟩ hy0 hy₂
        have h_eq0 : nullPlusOn (Set.Icc 0 τ₀) u₁ (τ₀, ξ - τ₀) =
            nullPlusOn (Set.Icc τ₀ τ₁) u₂ (τ₀, ξ - τ₀) := by
          rw [← hnp_l _ (mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy0⟩),
            hnp_r _ (mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ₀τ₁.le⟩, hy0⟩)]
        have hi_sub {a b : ℝ} (hab : a ≤ b) (ha : s₁ ≤ a) (hb : b ≤ s₂) :
            IntervalIntegrable (fun s ↦ K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s)))
              volume a b := by
          have hmaps : MapsTo (fun s ↦ (s, ξ - s)) (Set.Icc a b) (compactStrip 0 τ₁) :=
            fun s hsI ↦ mem_compactStrip_iff.mpr ⟨⟨hs₁.1.trans (ha.trans hsI.1),
              (hsI.2.trans hb).trans hs₂.2⟩, mem_rodInterval_iff.mpr
              ⟨by linarith [(mem_rodInterval_iff.mp hy₂).1, hsI.2.trans hb],
               by linarith [(mem_rodInterval_iff.mp hy₁).2, ha.trans hsI.1]⟩⟩
          exact ((hF_c.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id))
            hmaps).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
        have hi_l : ∫ s in s₁..τ₀, K (s, ξ - s) * Real.exp (-2 * u₁ (s, ξ - s)) =
            ∫ s in s₁..τ₀, K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s)) :=
          intervalIntegral.integral_congr fun s hsm ↦ by
            rw [show u (s, ξ - s) = u₁ (s, ξ - s) from
              glueTime_left _ _ (Set.uIcc_of_le h1.le ▸ hsm).2]
        have hi_r : ∫ s in τ₀..s₂, K (s, ξ - s) * Real.exp (-2 * u₂ (s, ξ - s)) =
            ∫ s in τ₀..s₂, K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s)) :=
          intervalIntegral.integral_congr fun s hsm ↦ by
            have hsI := Set.uIcc_of_le h2.le ▸ hsm
            have hym : ξ - s ∈ rodInterval := mem_rodInterval_iff.mpr
              ⟨by linarith [(mem_rodInterval_iff.mp hy₂).1, hsI.2],
               by linarith [(mem_rodInterval_iff.mp hy₁).2, h1.le.trans hsI.1]⟩
            rw [show u (s, ξ - s) = u₂ (s, ξ - s) from
              glueTime_right _ _ hmatch_u hsI.1 hym]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hi_sub h1.le le_rfl h2.le) (hi_sub h2.le h1.le le_rfl)
        rw [hnp_r _ (mem_compactStrip_iff.mpr ⟨⟨h2.le, hs₂.2⟩, hy₂⟩),
          hnp_l _ (mem_compactStrip_iff.mpr ⟨⟨hs₁.1, h1.le⟩, hy₁⟩)]
        linarith
  · intro s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂
    by_cases h2 : s₂ ≤ τ₀
    · rw [hnm_l _ (mem_compactStrip_iff.mpr ⟨⟨hs₂.1, h2⟩, hy₂⟩),
        hnm_l _ (mem_compactStrip_iff.mpr ⟨⟨hs₁.1, hs.trans h2⟩, hy₁⟩),
        hw₁.nullMinus_along_plus hs ⟨hs₁.1, hs.trans h2⟩ ⟨hs₂.1, h2⟩ hy₁ hy₂]
      congr 1; refine intervalIntegral.integral_congr fun s hsm ↦ ?_
      have hsI := Set.uIcc_of_le hs ▸ hsm
      rw [show u (s, η + s) = u₁ (s, η + s) from glueTime_left _ _ (hsI.2.trans h2)]
    · by_cases h1 : τ₀ ≤ s₁
      · rw [hnm_r _ (mem_compactStrip_iff.mpr ⟨⟨h1.trans hs, hs₂.2⟩, hy₂⟩),
          hnm_r _ (mem_compactStrip_iff.mpr ⟨⟨h1, hs₁.2⟩, hy₁⟩),
          hw₂.nullMinus_along_plus hs ⟨h1, hs₁.2⟩ ⟨h1.trans hs, hs₂.2⟩ hy₁ hy₂]
        congr 1; refine intervalIntegral.integral_congr fun s hsm ↦ ?_
        have hsI := Set.uIcc_of_le hs ▸ hsm
        have hym : η + s ∈ rodInterval := mem_rodInterval_iff.mpr
          ⟨by linarith [(mem_rodInterval_iff.mp hy₁).1, hsI.1],
           by linarith [(mem_rodInterval_iff.mp hy₂).2, hsI.2]⟩
        rw [show u (s, η + s) = u₂ (s, η + s) from
          glueTime_right _ _ hmatch_u (h1.trans hsI.1) hym]
      · push Not at h1 h2
        have hy0 : η + τ₀ ∈ rodInterval := mem_rodInterval_iff.mpr
          ⟨by linarith [(mem_rodInterval_iff.mp hy₁).1, h1],
           by linarith [(mem_rodInterval_iff.mp hy₂).2, h2]⟩
        have hw_l := hw₁.nullMinus_along_plus h1.le ⟨hs₁.1, h1.le⟩ ⟨h0τ₀.le, le_rfl⟩ hy₁ hy0
        have hw_r := hw₂.nullMinus_along_plus h2.le ⟨le_rfl, hτ₀τ₁.le⟩ ⟨h2.le, hs₂.2⟩ hy0 hy₂
        have h_eq0 : nullMinusOn (Set.Icc 0 τ₀) u₁ (τ₀, η + τ₀) =
            nullMinusOn (Set.Icc τ₀ τ₁) u₂ (τ₀, η + τ₀) := by
          rw [← hnm_l _ (mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy0⟩),
            hnm_r _ (mem_compactStrip_iff.mpr ⟨⟨le_rfl, hτ₀τ₁.le⟩, hy0⟩)]
        have hi_sub {a b : ℝ} (hab : a ≤ b) (ha : s₁ ≤ a) (hb : b ≤ s₂) :
            IntervalIntegrable (fun s ↦ K (s, η + s) * Real.exp (-2 * u (s, η + s)))
              volume a b := by
          have hmaps : MapsTo (fun s ↦ (s, η + s)) (Set.Icc a b) (compactStrip 0 τ₁) :=
            fun s hsI ↦ mem_compactStrip_iff.mpr ⟨⟨hs₁.1.trans (ha.trans hsI.1),
              (hsI.2.trans hb).trans hs₂.2⟩, mem_rodInterval_iff.mpr
              ⟨by linarith [(mem_rodInterval_iff.mp hy₁).1, ha.trans hsI.1],
               by linarith [(mem_rodInterval_iff.mp hy₂).2, hsI.2.trans hb]⟩⟩
          exact ((hF_c.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id))
            hmaps).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
        have hi_l : ∫ s in s₁..τ₀, K (s, η + s) * Real.exp (-2 * u₁ (s, η + s)) =
            ∫ s in s₁..τ₀, K (s, η + s) * Real.exp (-2 * u (s, η + s)) :=
          intervalIntegral.integral_congr fun s hsm ↦ by
            rw [show u (s, η + s) = u₁ (s, η + s) from
              glueTime_left _ _ (Set.uIcc_of_le h1.le ▸ hsm).2]
        have hi_r : ∫ s in τ₀..s₂, K (s, η + s) * Real.exp (-2 * u₂ (s, η + s)) =
            ∫ s in τ₀..s₂, K (s, η + s) * Real.exp (-2 * u (s, η + s)) :=
          intervalIntegral.integral_congr fun s hsm ↦ by
            have hsI := Set.uIcc_of_le h2.le ▸ hsm
            have hym : η + s ∈ rodInterval := mem_rodInterval_iff.mpr
              ⟨by linarith [(mem_rodInterval_iff.mp hy₁).1, h1.le.trans hsI.1],
               by linarith [(mem_rodInterval_iff.mp hy₂).2, hsI.2]⟩
            rw [show u (s, η + s) = u₂ (s, η + s) from
              glueTime_right _ _ hmatch_u hsI.1 hym]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hi_sub h1.le le_rfl h2.le) (hi_sub h2.le h1.le le_rfl)
        rw [hnm_r _ (mem_compactStrip_iff.mpr ⟨⟨h2.le, hs₂.2⟩, hy₂⟩),
          hnm_l _ (mem_compactStrip_iff.mpr ⟨⟨hs₁.1, h1.le⟩, hy₁⟩)]
        linarith
  · have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨hpm.1.1, hpm.1.2.trans hτ₀τ₁.le⟩, hpm.2⟩
    exact ⟨by rw [hut_eq p hp1, glueTime_left _ _ hpm.1.2],
      by rw [hul_eq p hp1, glueTime_left _ _ hpm.1.2]⟩
  · have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le.trans hpm.1.1, hpm.1.2⟩, hpm.2⟩
    exact ⟨by rw [hut_eq p hp1, glueTime_right _ _ hmatch_ut hpm.1.1 hpm.2],
      by rw [hul_eq p hp1, glueTime_right _ _ hmatch_ul hpm.1.1 hpm.2]⟩

private theorem contDiffOn_partials_of_c2 {a b : ℝ} (hab : a < b) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (compactStrip a b)) :
    ContDiffOn ℝ 1 (partialTauOn (Set.Icc a b) u) (compactStrip a b) ∧
      ContDiffOn ℝ 1 (partialLambda u) (compactStrip a b) := by
  have hJ := uniqueDiffOn_Icc hab
  have hu2p : ContDiffOn ℝ 2 u (Set.Icc a b ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hu1 : ContDiffOn ℝ 1 u (Set.Icc a b ×ˢ rodInterval) := hu2p.of_le one_le_two
  have hdf1 : ContDiffOn ℝ 1 (fderivWithin ℝ u (Set.Icc a b ×ˢ rodInterval))
      (Set.Icc a b ×ˢ rodInterval) :=
    hu2p.fderivWithin (hJ.prod uniqueDiffOn_rodInterval) (m := 1) (by norm_num)
  rw [compactStrip_def]
  exact ⟨(hdf1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun p hp ↦ partialTauOn_eq_fderivWithin hJ hu1 hp,
    (hdf1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
      fun p hp ↦ partialLambda_eq_fderivWithin hu1 hp⟩

/-- Glues two `C^2` classical solutions of `-ü + u'' = K e^{-2u}` across `τ₀ ∈ (0, τ₁)` into
a `C^2` classical solution on `compactStrip 0 τ₁`. -/
theorem glue_c2_pde {K u₁ u₂ : ℝ × ℝ → ℝ} {τ₀ τ₁ : ℝ} (h0τ₀ : 0 < τ₀) (hτ₀τ₁ : τ₀ < τ₁)
    (hu₁ : ContDiffOn ℝ 2 u₁ (compactStrip 0 τ₀)) (hu₂ : ContDiffOn ℝ 2 u₂ (compactStrip τ₀ τ₁))
    (hpde₁ : SatisfiesWavePDEOn (Set.Icc 0 τ₀) K u₁)
    (hpde₂ : SatisfiesWavePDEOn (Set.Icc τ₀ τ₁) K u₂)
    (hmatch_u : ∀ y ∈ rodInterval, u₁ (τ₀, y) = u₂ (τ₀, y))
    (hmatch_ut : ∀ y ∈ rodInterval,
      partialTauOn (Set.Icc 0 τ₀) u₁ (τ₀, y) = partialTauOn (Set.Icc τ₀ τ₁) u₂ (τ₀, y)) :
    let u := glueTime τ₀ u₁ u₂
    ContDiffOn ℝ 2 u (compactStrip 0 τ₁) ∧
      SatisfiesWavePDEOn (Set.Icc 0 τ₁) K u ∧
      (∀ p ∈ compactStrip 0 τ₀,
        partialTauOn (Set.Icc 0 τ₁) u p = partialTauOn (Set.Icc 0 τ₀) u₁ p ∧
          partialLambda u p = partialLambda u₁ p) ∧
      (∀ p ∈ compactStrip τ₀ τ₁,
        partialTauOn (Set.Icc 0 τ₁) u p = partialTauOn (Set.Icc τ₀ τ₁) u₂ p ∧
          partialLambda u p = partialLambda u₂ p) := by
  intro u
  have h0τ₁ : 0 < τ₁ := h0τ₀.trans hτ₀τ₁
  have hmatch_ul : ∀ y ∈ rodInterval, partialLambda u₁ (τ₀, y) = partialLambda u₂ (τ₀, y) :=
    fun y hy ↦ by
      rw [partialLambda_def, partialLambda_def]
      exact derivWithin_congr (fun z hz ↦ hmatch_u z hz) (hmatch_u y hy)
  have hmatch_ull : ∀ y ∈ rodInterval,
      partialLambda (partialLambda u₁) (τ₀, y) =
        partialLambda (partialLambda u₂) (τ₀, y) := fun y hy ↦ by
    rw [partialLambda_def, partialLambda_def]
    exact derivWithin_congr (fun z hz ↦ hmatch_ul z hz) (hmatch_ul y hy)
  have hmatch_utt : ∀ y ∈ rodInterval,
      partialTauOn (Set.Icc 0 τ₀) (partialTauOn (Set.Icc 0 τ₀) u₁) (τ₀, y) =
        partialTauOn (Set.Icc τ₀ τ₁) (partialTauOn (Set.Icc τ₀ τ₁) u₂) (τ₀, y) :=
    fun y hy ↦ by
      have hp1 := (satisfiesWavePDEOn_def _ _ _).mp hpde₁ (τ₀, y) ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩
      have hp2 := (satisfiesWavePDEOn_def _ _ _).mp hpde₂ (τ₀, y) ⟨⟨le_rfl, hτ₀τ₁.le⟩, hy⟩
      rw [partialTauSqOn_def, partialLambdaSq_def] at hp1 hp2
      rw [hmatch_u y hy, hmatch_ull y hy] at hp1
      linarith
  have hmatch_ult : ∀ y ∈ rodInterval,
      partialTauOn (Set.Icc 0 τ₀) (partialLambda u₁) (τ₀, y) =
        partialTauOn (Set.Icc τ₀ τ₁) (partialLambda u₂) (τ₀, y) := fun y hy ↦ by
    have hu₁p : ContDiffOn ℝ 2 u₁ (Set.Icc 0 τ₀ ×ˢ rodInterval) := by rwa [← compactStrip_def]
    have hu₂p : ContDiffOn ℝ 2 u₂ (Set.Icc τ₀ τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
    have hI₁ : (interior (Set.Icc 0 τ₀)).Nonempty := by
      rw [interior_Icc]; exact ⟨τ₀ / 2, by linarith, by linarith⟩
    have hI₂ : (interior (Set.Icc τ₀ τ₁)).Nonempty := by
      rw [interior_Icc]; exact ⟨(τ₀ + τ₁) / 2, by linarith, by linarith⟩
    rw [← mixed_partial_eq (convex_Icc 0 τ₀) hI₁ hu₁p ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩,
      ← mixed_partial_eq (convex_Icc τ₀ τ₁) hI₂ hu₂p ⟨⟨le_rfl, hτ₀τ₁.le⟩, hy⟩,
      partialLambda_def, partialLambda_def]
    exact derivWithin_congr (fun z hz ↦ hmatch_ut z hz) (hmatch_ut y hy)
  obtain ⟨hu_c1, hut_eq, hul_eq⟩ :=
    glue_c1_partials h0τ₀ hτ₀τ₁ (hu₁.of_le one_le_two) (hu₂.of_le one_le_two) hmatch_u hmatch_ut
  obtain ⟨hut_c1_raw, hutt_eq, _⟩ := glue_c1_partials h0τ₀ hτ₀τ₁
    (contDiffOn_partials_of_c2 h0τ₀ hu₁).1 (contDiffOn_partials_of_c2 hτ₀τ₁ hu₂).1
    hmatch_ut hmatch_utt
  obtain ⟨hul_c1_raw, _, hull_eq⟩ := glue_c1_partials h0τ₀ hτ₀τ₁
    (contDiffOn_partials_of_c2 h0τ₀ hu₁).2 (contDiffOn_partials_of_c2 hτ₀τ₁ hu₂).2
    hmatch_ul hmatch_ult
  let ut := glueTime τ₀ (partialTauOn (Set.Icc 0 τ₀) u₁) (partialTauOn (Set.Icc τ₀ τ₁) u₂)
  let ul := glueTime τ₀ (partialLambda u₁) (partialLambda u₂)
  have hut_c1 : ContDiffOn ℝ 1 ut (compactStrip 0 τ₁) := hut_c1_raw
  have hul_c1 : ContDiffOn ℝ 1 ul (compactStrip 0 τ₁) := hul_c1_raw
  have hu_c2 : ContDiffOn ℝ 2 u (compactStrip 0 τ₁) := by
    let S := compactStrip 0 τ₁
    let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
      ut p • ContinuousLinearMap.fst ℝ ℝ ℝ + ul p • ContinuousLinearMap.snd ℝ ℝ ℝ
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_compactStrip h0τ₁)]
    refine ⟨fun h ↦ by simp at h, L,
      (hut_c1.smul contDiffOn_const).add (hul_c1.smul contDiffOn_const), fun p hp ↦ ?_⟩
    have hLeq : fderivWithin ℝ u S p = L p := by
      apply ContinuousLinearMap.ext; intro d
      have hu1p : ContDiffOn ℝ 1 u (Set.Icc 0 τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
      rw [show S = Set.Icc 0 τ₁ ×ˢ rodInterval from compactStrip_def 0 τ₁,
        fderivWithin_apply_eq_partials (uniqueDiffOn_Icc h0τ₁) hu1p (compactStrip_def 0 τ₁ ▸ hp) d,
        hut_eq p hp, hul_eq p hp]
      dsimp [L, ut, ul]; simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
    rw [← hLeq]; exact (hu_c1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  refine ⟨hu_c2, (satisfiesWavePDEOn_def (Set.Icc 0 τ₁) K u).mpr fun p hp ↦ ?_,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hpc : p ∈ compactStrip 0 τ₁ := mem_compactStrip_iff.mpr hp
    have hutt : partialTauSqOn (Set.Icc 0 τ₁) u p = partialTauOn (Set.Icc 0 τ₁) ut p := by
      rw [partialTauSqOn_def, partialTauOn_def, partialTauOn_def]
      exact derivWithin_congr (fun s hs ↦ hut_eq (s, p.2) (mem_compactStrip_iff.mpr ⟨hs, hp.2⟩))
        (hut_eq p hpc)
    have hull : partialLambdaSq u p = partialLambda ul p := by
      rw [partialLambdaSq_def, partialLambda_def, partialLambda_def]
      exact derivWithin_congr (fun y hy ↦ hul_eq (p.1, y) (mem_compactStrip_iff.mpr ⟨hp.1, hy⟩))
        (hul_eq p hpc)
    rw [hutt, hull, hutt_eq p hpc, hull_eq p hpc]
    by_cases hle : p.1 ≤ τ₀
    · rw [glueTime_left _ _ hle, glueTime_left _ _ hle,
        show u p = u₁ p from glueTime_left _ _ hle]
      have h1 := (satisfiesWavePDEOn_def _ _ _).mp hpde₁ p ⟨⟨hp.1.1, hle⟩, hp.2⟩
      rwa [partialTauSqOn_def, partialLambdaSq_def] at h1
    · have hge : τ₀ ≤ p.1 := (not_le.mp hle).le
      rw [glueTime_right _ _ hmatch_utt hge hp.2, glueTime_right _ _ hmatch_ull hge hp.2,
        show u p = u₂ p from glueTime_right _ _ hmatch_u hge hp.2]
      have h2 := (satisfiesWavePDEOn_def _ _ _).mp hpde₂ p ⟨⟨hge, hp.1.2⟩, hp.2⟩
      rwa [partialTauSqOn_def, partialLambdaSq_def] at h2
  · have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨hpm.1.1, hpm.1.2.trans hτ₀τ₁.le⟩, hpm.2⟩
    exact ⟨by rw [hut_eq p hp1, glueTime_left _ _ hpm.1.2],
      by rw [hul_eq p hp1, glueTime_left _ _ hpm.1.2]⟩
  · have hpm := mem_compactStrip_iff.mp hp
    have hp1 : p ∈ compactStrip 0 τ₁ :=
      mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le.trans hpm.1.1, hpm.1.2⟩, hpm.2⟩
    exact ⟨by rw [hut_eq p hp1, glueTime_right _ _ hmatch_ut hpm.1.1 hpm.2],
      by rw [hul_eq p hp1, glueTime_right _ _ hmatch_ul hpm.1.1 hpm.2]⟩

end Papers.arxiv_2507_21227
