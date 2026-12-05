module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina Nizhnik, "Deterministic diffusion in
   dynamical systems with a tiled phase space", arXiv:2501.00182,
   https://arxiv.org/abs/2501.00182v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00182.TriangleTiling
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Triangle Tiling Measure, Null Boundaries, and Single-Tile Dilation Pushforward

This module establishes openness and measurability of triangle interiors and tiles, zero-measure
boundaries, single-tile area `√3`, piecewise-constant scalar density measurability, and general
`Λ ≠ 0` uniform measure pushforward on each triangle `triTile idx` (Section 3, lines 160–177 of
`arXiv:2501.00182v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `isOpen_triInterior`, `measurableSet_triInterior`, `measurableSet_triTile`,
  `volume_triTile_diff_triInterior`, `measurable_locateTri`, `measurable_triMap`,
  `measurable_dilateFrom`, `volume_triTile`, `restrict_triTile_eq_restrict_triInterior`:
  Openness/measurability of tiles and `triMap Λ`, zero-measure boundaries, and area `√3` per tile.
* `dilateFrom_inv_comp`, `dilateFrom_comp_inv`, `volume_map_dilate`,
  `map_restrict_dilateFrom_tile`, `map_restrict_triMap_tile`: General `Λ ≠ 0` uniform-density
  pushforward on each triangle `triTile idx`: `Measure.map` transforms uniform density on
  `triTile idx` into uniform density `1 / Λ^2` on the `Λ`-dilated open triangle
  `triMap Λ '' triInterior idx` with the same center `triCenter idx`.
* `triScalarDensity`, `triScalarDensity_def`, `measurable_triScalarDensity`: Piecewise-constant
  scalar tile density `x ↦ α (locateTri x)`.

See `TriangleStrip.lean` for strip coordinates and exact `|4 + 3m|^2` preimage finsets, and
`TriangleModThree.lean` for whole-plane `Measure.map (triMap (4 + 3m))` invariance.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_00182

open MeasureTheory
open scoped BigOperators

/-! ### 1. Null Boundaries, Measurability, and Tile Area -/

private lemma volume_prod_line_zero (a b c : ℝ) (hb : b ≠ 0 ∨ a ≠ 0) :
    volume {x : ℝ × ℝ | a * x.1 + b * x.2 = c} = 0 := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rw [hprod]
  have hmeas_line : MeasurableSet {x : ℝ × ℝ | a * x.1 + b * x.2 = c} :=
    measurableSet_eq_fun
      ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))
      measurable_const
  rcases hb with hb | ha
  · rw [Measure.prod_apply hmeas_line]
    have hzero : ∀ x₁ : ℝ, volume {a₁ : ℝ | a * x₁ + b * a₁ = c} = 0 := fun x₁ ↦ by
      have hset : {a₁ : ℝ | a * x₁ + b * a₁ = c} = {(c - a * x₁) / b} := by
        ext x₂
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [hb]; linarith
        · intro h; rw [h]; field_simp [hb]; ring
      rw [hset, Real.volume_singleton]
    have hfun : (fun x₁ : ℝ ↦ volume {a₁ : ℝ | a * x₁ + b * a₁ = c}) = fun _ ↦ 0 :=
      funext hzero
    change ∫⁻ x₁ : ℝ, (fun x₁ : ℝ ↦ volume {a₁ : ℝ | a * x₁ + b * a₁ = c}) x₁ ∂volume = 0
    rw [hfun, lintegral_zero]
  · rw [Measure.prod_apply_symm hmeas_line]
    have hzero : ∀ x₂ : ℝ, volume {a₁ : ℝ | a * a₁ + b * x₂ = c} = 0 := fun x₂ ↦ by
      have hset : {a₁ : ℝ | a * a₁ + b * x₂ = c} = {(c - b * x₂) / a} := by
        ext x₁
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h; field_simp [ha]; linarith
        · intro h; rw [h]; field_simp [ha]; ring
      rw [hset, Real.volume_singleton]
    have hfun : (fun x₂ : ℝ ↦ volume {a₁ : ℝ | a * a₁ + b * x₂ = c}) = fun _ ↦ 0 :=
      funext hzero
    change ∫⁻ x₂ : ℝ, (fun x₂ : ℝ ↦ volume {a₁ : ℝ | a * a₁ + b * x₂ = c}) x₂ ∂volume = 0
    rw [hfun, lintegral_zero]

theorem isOpen_triInterior (idx : TriIndex) : IsOpen (triInterior idx) := by
  rcases idx with ⟨k, p, q⟩
  cases k
  · have hset : triInterior (.up, p, q) =
        {x : ℝ × ℝ | -triThirdHeight < x.2 - (triCenter (.up, p, q)).2} ∩
        ({x : ℝ × ℝ | (x.2 - (triCenter (.up, p, q)).2) -
            3 * triThirdHeight * (x.1 - (triCenter (.up, p, q)).1) < 2 * triThirdHeight} ∩
         {x : ℝ × ℝ | (x.2 - (triCenter (.up, p, q)).2) +
            3 * triThirdHeight * (x.1 - (triCenter (.up, p, q)).1) < 2 * triThirdHeight}) := by
      ext x; exact mem_triInterior_up p q x
    rw [hset]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_lt continuous_const (continuous_snd.sub continuous_const)
    · exact isOpen_lt ((continuous_snd.sub continuous_const).sub
        (continuous_const.mul (continuous_fst.sub continuous_const))) continuous_const
    · exact isOpen_lt ((continuous_snd.sub continuous_const).add
        (continuous_const.mul (continuous_fst.sub continuous_const))) continuous_const
  · have hset : triInterior (.down, p, q) =
        {x : ℝ × ℝ | x.2 - (triCenter (.down, p, q)).2 < triThirdHeight} ∩
        ({x : ℝ × ℝ | -2 * triThirdHeight < (x.2 - (triCenter (.down, p, q)).2) +
            3 * triThirdHeight * (x.1 - (triCenter (.down, p, q)).1)} ∩
         {x : ℝ × ℝ | -2 * triThirdHeight < (x.2 - (triCenter (.down, p, q)).2) -
            3 * triThirdHeight * (x.1 - (triCenter (.down, p, q)).1)}) := by
      ext x; exact mem_triInterior_down p q x
    rw [hset]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_lt (continuous_snd.sub continuous_const) continuous_const
    · exact isOpen_lt continuous_const ((continuous_snd.sub continuous_const).add
        (continuous_const.mul (continuous_fst.sub continuous_const)))
    · exact isOpen_lt continuous_const ((continuous_snd.sub continuous_const).sub
        (continuous_const.mul (continuous_fst.sub continuous_const)))

theorem measurableSet_triInterior (idx : TriIndex) : MeasurableSet (triInterior idx) :=
  (isOpen_triInterior idx).measurableSet

theorem measurableSet_triTile (idx : TriIndex) : MeasurableSet (triTile idx) := by
  rcases idx with ⟨k, p, q⟩
  cases k
  · set c := triCenter (.up, p, q)
    have hset : triTile (.up, p, q) =
        {x : ℝ × ℝ | -triThirdHeight ≤ x.2 - c.2} ∩
        ({x : ℝ × ℝ | (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) ≤ 2 * triThirdHeight} ∩
         ({x : ℝ × ℝ | (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) ≤ 2 * triThirdHeight} ∩
          ({x : ℝ × ℝ | (x.1 - c.1, x.2 - c.2) = (-1, -triThirdHeight)}ᶜ ∩
           {x : ℝ × ℝ | (x.1 - c.1, x.2 - c.2) = (1, -triThirdHeight)}ᶜ))) := by
      ext x; exact mem_triTile_up p q x
    rw [hset]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_
      (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)))
    · exact measurableSet_le measurable_const (measurable_snd.sub measurable_const)
    · exact measurableSet_le ((measurable_snd.sub measurable_const).sub
        (measurable_const.mul (measurable_fst.sub measurable_const))) measurable_const
    · exact measurableSet_le ((measurable_snd.sub measurable_const).add
        (measurable_const.mul (measurable_fst.sub measurable_const))) measurable_const
    · exact (measurableSet_eq_fun ((measurable_fst.sub measurable_const).prodMk
        (measurable_snd.sub measurable_const)) measurable_const).compl
    · exact (measurableSet_eq_fun ((measurable_fst.sub measurable_const).prodMk
        (measurable_snd.sub measurable_const)) measurable_const).compl
  · rw [mem_triTile_down_eq_interior]
    exact measurableSet_triInterior (.down, p, q)

theorem volume_triTile_diff_triInterior (idx : TriIndex) :
    volume (triTile idx \ triInterior idx) = 0 := by
  rcases idx with ⟨k, p, q⟩
  cases k
  · set c := triCenter (.up, p, q)
    have hsub : triTile (.up, p, q) \ triInterior (.up, p, q) ⊆
        {x : ℝ × ℝ | (0 : ℝ) * x.1 + 1 * x.2 = c.2 - triThirdHeight} ∪
        ({x : ℝ × ℝ | (-3 * triThirdHeight) * x.1 + 1 * x.2 =
          2 * triThirdHeight + c.2 - 3 * triThirdHeight * c.1} ∪
         {x : ℝ × ℝ | (3 * triThirdHeight) * x.1 + 1 * x.2 =
          2 * triThirdHeight + c.2 + 3 * triThirdHeight * c.1}) := by
      intro x ⟨hx_t, hx_i⟩
      rw [mem_triTile_up] at hx_t
      rw [mem_triInterior_up] at hx_i
      rcases hx_t with ⟨h1, h2, h3, _, _⟩
      by_cases h1' : -triThirdHeight < x.2 - c.2
      · by_cases h2' : (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight
        · by_cases h3' : (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight
          · exact False.elim (hx_i ⟨h1', h2', h3'⟩)
          · right; right; simp only [Set.mem_ofPred_eq]; linarith
        · right; left; simp only [Set.mem_ofPred_eq]; linarith
      · left; simp only [Set.mem_ofPred_eq]; linarith
    refine measure_mono_null hsub ?_
    have hz1 := volume_prod_line_zero 0 1 (c.2 - triThirdHeight) (Or.inl one_ne_zero)
    have hz2 := volume_prod_line_zero (-3 * triThirdHeight) 1
      (2 * triThirdHeight + c.2 - 3 * triThirdHeight * c.1) (Or.inl one_ne_zero)
    have hz3 := volume_prod_line_zero (3 * triThirdHeight) 1
      (2 * triThirdHeight + c.2 + 3 * triThirdHeight * c.1) (Or.inl one_ne_zero)
    exact measure_union_null hz1 (measure_union_null hz2 hz3)
  · have hdiff : triTile (.down, p, q) \ triInterior (.down, p, q) = ∅ := by
      rw [mem_triTile_down_eq_interior, sdiff_self]; rfl
    rw [hdiff, measure_empty]

theorem measurable_locateTri :
    @Measurable (ℝ × ℝ) TriIndex _ ⊤ locateTri := by
  classical
  intro s _
  have hpre : locateTri ⁻¹' s =
      (⋃ p : ℤ, ⋃ q : ℤ, if (.up, p, q) ∈ s then triTile (.up, p, q) else ∅) ∪
      (⋃ p : ℤ, ⋃ q : ℤ, if (.down, p, q) ∈ s then triTile (.down, p, q) else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
    constructor
    · intro hx
      rcases hloc : locateTri x with ⟨k, p, q⟩
      cases k
      · left; exact ⟨p, q, by simp [← hloc, hx, mem_triTile_locateTri x]⟩
      · right; exact ⟨p, q, by simp [← hloc, hx, mem_triTile_locateTri x]⟩
    · rintro (⟨p, q, hx⟩ | ⟨p, q, hx⟩)
      · by_cases hidx : (.up, p, q) ∈ s
        · simp only [hidx, ↓reduceIte] at hx; rwa [← eq_locateTri_of_mem_triTile hx]
        · simp [hidx] at hx
      · by_cases hidx : (.down, p, q) ∈ s
        · simp only [hidx, ↓reduceIte] at hx; rwa [← eq_locateTri_of_mem_triTile hx]
        · simp [hidx] at hx
  rw [hpre]
  refine MeasurableSet.union
    (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ ?_)
    (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ ?_)
  · by_cases hidx : (.up, p, q) ∈ s
    · simp [hidx, measurableSet_triTile]
    · simp [hidx]
  · by_cases hidx : (.down, p, q) ∈ s
    · simp [hidx, measurableSet_triTile]
    · simp [hidx]

@[fun_prop]
theorem measurable_triMap (Λ : ℝ) : Measurable (triMap Λ) := by
  classical
  have hc : Measurable tileCenter2D := by
    intro s _
    have hpre : tileCenter2D ⁻¹' s =
        (⋃ p : ℤ, ⋃ q : ℤ,
          if triCenter (.up, p, q) ∈ s then triTile (.up, p, q) else ∅) ∪
        (⋃ p : ℤ, ⋃ q : ℤ,
          if triCenter (.down, p, q) ∈ s then triTile (.down, p, q) else ∅) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, tileCenter2D_def]
      constructor
      · intro hx
        rcases hloc : locateTri x with ⟨k, p, q⟩
        cases k
        · left; exact ⟨p, q, by simp [← hloc, hx, mem_triTile_locateTri x]⟩
        · right; exact ⟨p, q, by simp [← hloc, hx, mem_triTile_locateTri x]⟩
      · rintro (⟨p, q, hx⟩ | ⟨p, q, hx⟩)
        · split_ifs at hx with hidx
          · rwa [← eq_locateTri_of_mem_triTile hx]
          · simp at hx
        · split_ifs at hx with hidx
          · rwa [← eq_locateTri_of_mem_triTile hx]
          · simp at hx
    rw [hpre]
    refine MeasurableSet.union
      (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ ?_)
      (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ ?_)
    · split_ifs
      · exact measurableSet_triTile _
      · exact MeasurableSet.empty
    · split_ifs
      · exact measurableSet_triTile _
      · exact MeasurableSet.empty
  have hmap : triMap Λ = fun x ↦
      ((tileCenter2D x).1 + Λ * (x.1 - (tileCenter2D x).1),
       (tileCenter2D x).2 + Λ * (x.2 - (tileCenter2D x).2)) := by
    ext x <;> rw [triMap_def, dilateFrom_def]
  rw [hmap]
  have hm1 : Measurable fun x : ℝ × ℝ ↦ (tileCenter2D x).1 + Λ * (x.1 - (tileCenter2D x).1) :=
    (measurable_fst.comp hc).add
      (measurable_const.mul (measurable_fst.sub (measurable_fst.comp hc)))
  have hm2 : Measurable fun x : ℝ × ℝ ↦ (tileCenter2D x).2 + Λ * (x.2 - (tileCenter2D x).2) :=
    (measurable_snd.comp hc).add
      (measurable_const.mul (measurable_snd.sub (measurable_snd.comp hc)))
  exact hm1.prodMk hm2

theorem measurable_dilateFrom (c : ℝ × ℝ) (Λ : ℝ) : Measurable (dilateFrom c Λ) := by
  have heq : dilateFrom c Λ = fun x : ℝ × ℝ ↦
      (c.1 + Λ * (x.1 - c.1), c.2 + Λ * (x.2 - c.2)) := by
    ext x <;> rw [dilateFrom_def]
  rw [heq]
  exact (measurable_const.add (measurable_const.mul (measurable_fst.sub measurable_const))).prodMk
    (measurable_const.add (measurable_const.mul (measurable_snd.sub measurable_const)))

/-- Area of every unit grid triangle (`side = 2`, `height = √3`) equals `√3`. -/
theorem volume_triTile (idx : TriIndex) : volume (triTile idx) = ENNReal.ofReal triHeight := by
  have hh_pos : 0 < triThirdHeight := triThirdHeight_pos
  have hh_ne : triThirdHeight ≠ 0 := triThirdHeight_ne_zero
  have hdiff := volume_triTile_diff_triInterior idx
  have heq : volume (triTile idx) = volume (triInterior idx) := by
    have hsplit : triTile idx = triInterior idx ∪ (triTile idx \ triInterior idx) := by
      ext x; constructor
      · intro hx; by_cases hi : x ∈ triInterior idx
        · exact Or.inl hi
        · exact Or.inr ⟨hx, hi⟩
      · rintro (hx | hx)
        · exact triInterior_subset_triTile idx hx
        · exact hx.1
    have hle : volume (triTile idx) ≤ volume (triInterior idx) := by
      calc volume (triTile idx) = volume (triInterior idx ∪ (triTile idx \ triInterior idx)) := by
            rw [← hsplit]
        _ ≤ volume (triInterior idx) + volume (triTile idx \ triInterior idx) :=
            measure_union_le _ _
        _ = volume (triInterior idx) := by rw [hdiff, add_zero]
    exact le_antisymm hle (measure_mono (triInterior_subset_triTile idx))
  rw [heq]
  set c := triCenter idx
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rcases idx with ⟨k, p, q⟩
  have h_up_eval : ∀ c0 : ℝ × ℝ,
      volume {x : ℝ × ℝ | -triThirdHeight < x.2 - c0.2 ∧
        (x.2 - c0.2) - 3 * triThirdHeight * (x.1 - c0.1) < 2 * triThirdHeight ∧
        (x.2 - c0.2) + 3 * triThirdHeight * (x.1 - c0.1) < 2 * triThirdHeight} =
        ENNReal.ofReal triHeight := by
    intro c0
    have hset : {x : ℝ × ℝ | -triThirdHeight < x.2 - c0.2 ∧
          (x.2 - c0.2) - 3 * triThirdHeight * (x.1 - c0.1) < 2 * triThirdHeight ∧
          (x.2 - c0.2) + 3 * triThirdHeight * (x.1 - c0.1) < 2 * triThirdHeight} =
        {x : ℝ × ℝ | x.2 ∈ Set.Ioo (c0.2 - triThirdHeight) (c0.2 + 2 * triThirdHeight) ∧
          x.1 ∈ Set.Ioo (c0.1 - (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))
            (c0.1 + (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
      have h3h : 0 < 3 * triThirdHeight := by positivity
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hy_lt : x.2 < c0.2 + 2 * triThirdHeight := by linarith
        refine ⟨⟨by linarith, hy_lt⟩, ?_, ?_⟩
        · rw [sub_lt_comm, lt_div_iff₀ h3h]; linarith
        · rw [← sub_lt_iff_lt_add', lt_div_iff₀ h3h]; linarith
      · rintro ⟨⟨hy1, hy2⟩, hx1, hx2⟩
        rw [sub_lt_comm, lt_div_iff₀ h3h] at hx1
        rw [← sub_lt_iff_lt_add', lt_div_iff₀ h3h] at hx2
        exact ⟨by linarith, by linarith, by linarith⟩
    have hmeas_box : MeasurableSet
        {x : ℝ × ℝ | x.2 ∈ Set.Ioo (c0.2 - triThirdHeight) (c0.2 + 2 * triThirdHeight) ∧
          x.1 ∈ Set.Ioo (c0.1 - (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))
            (c0.1 + (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))} := by
      have hsplit_box :
          {x : ℝ × ℝ | x.2 ∈ Set.Ioo (c0.2 - triThirdHeight) (c0.2 + 2 * triThirdHeight) ∧
            x.1 ∈ Set.Ioo (c0.1 - (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))
              (c0.1 + (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))} =
          (Prod.snd ⁻¹' Set.Ioo (c0.2 - triThirdHeight) (c0.2 + 2 * triThirdHeight)) ∩
          ({x : ℝ × ℝ | c0.1 - (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight) < x.1} ∩
           {x : ℝ × ℝ | x.1 < c0.1 +
              (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight)}) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo,
          and_assoc]
      rw [hsplit_box]
      refine MeasurableSet.inter (measurableSet_Ioo.preimage measurable_snd) ?_
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_lt
          (measurable_const.sub ((measurable_const.sub measurable_snd).div_const _))
          measurable_fst
      · exact measurableSet_lt measurable_fst
          (measurable_const.add ((measurable_const.sub measurable_snd).div_const _))
    rw [hset, hprod, Measure.prod_apply hmeas_box]
    have hslice : ∀ x₁ : ℝ, volume (Prod.mk x₁ ⁻¹'
        {x : ℝ × ℝ | x.2 ∈ Set.Ioo (c0.2 - triThirdHeight) (c0.2 + 2 * triThirdHeight) ∧
          x.1 ∈ Set.Ioo (c0.1 - (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))
            (c0.1 + (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))}) =
        if |x₁ - c0.1| < 1 then ENNReal.ofReal (3 * triThirdHeight * (1 - |x₁ - c0.1|)) else 0 := by
      intro x₁
      have hpre : Prod.mk x₁ ⁻¹'
          {x : ℝ × ℝ | x.2 ∈ Set.Ioo (c0.2 - triThirdHeight) (c0.2 + 2 * triThirdHeight) ∧
            x.1 ∈ Set.Ioo (c0.1 - (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))
              (c0.1 + (c0.2 + 2 * triThirdHeight - x.2) / (3 * triThirdHeight))} =
          Set.Ioo (c0.2 - triThirdHeight)
            (c0.2 + 2 * triThirdHeight - 3 * triThirdHeight * |x₁ - c0.1|) := by
        ext x₂; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo]
        have h3h : 0 < 3 * triThirdHeight := by positivity
        constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩
          rw [sub_lt_comm, lt_div_iff₀ h3h] at h3
          rw [← sub_lt_iff_lt_add', lt_div_iff₀ h3h] at h4
          refine ⟨h1, ?_⟩
          rcases abs_cases (x₁ - c0.1) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> linarith
        · rintro ⟨h1, h2⟩
          have habs1 : x₁ - c0.1 ≤ |x₁ - c0.1| := le_abs_self _
          have habs2 : -(x₁ - c0.1) ≤ |x₁ - c0.1| := neg_le_abs _
          have hnn : 0 ≤ 3 * triThirdHeight * |x₁ - c0.1| := by positivity
          refine ⟨⟨h1, by linarith⟩, ?_, ?_⟩
          · rw [sub_lt_comm, lt_div_iff₀ h3h]; nlinarith [habs2]
          · rw [← sub_lt_iff_lt_add', lt_div_iff₀ h3h]; nlinarith [habs1]
      rw [hpre, Real.volume_Ioo]
      split_ifs with hlt
      · congr 1; ring
      · have hle : (c0.2 + 2 * triThirdHeight - 3 * triThirdHeight * |x₁ - c0.1|) -
            (c0.2 - triThirdHeight) ≤ 0 := by
          have : 1 ≤ |x₁ - c0.1| := not_lt.mp hlt
          nlinarith
        rw [ENNReal.ofReal_eq_zero.mpr hle]
    rw [lintegral_congr hslice]
    have hinter_eq : (∫⁻ x₁ : ℝ, if |x₁ - c0.1| < 1 then
        ENNReal.ofReal (3 * triThirdHeight * (1 - |x₁ - c0.1|)) else 0 ∂volume) =
        ∫⁻ t : ℝ,
          if |t| < 1 then ENNReal.ofReal (3 * triThirdHeight * (1 - |t|)) else 0 ∂volume := by
      let g : ℝ → ENNReal := fun t ↦
        if |t| < 1 then ENNReal.ofReal (3 * triThirdHeight * (1 - |t|)) else 0
      have hg_meas : Measurable g :=
        Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (measurable_const.sub continuous_abs.measurable)))
          measurable_const
      have hmap : Measure.map (fun x₁ : ℝ ↦ x₁ - c0.1) volume = volume := by
        simpa [sub_eq_add_neg] using map_add_right_eq_self (volume : Measure ℝ) (-c0.1)
      change ∫⁻ x₁ : ℝ, g (x₁ - c0.1) ∂volume = ∫⁻ t : ℝ, g t ∂volume
      conv_rhs => rw [← hmap, lintegral_map hg_meas (measurable_sub_const c0.1)]
    rw [hinter_eq]
    have hsplit_t : (fun t : ℝ ↦
        if |t| < 1 then ENNReal.ofReal (3 * triThirdHeight * (1 - |t|)) else 0) =
        (Set.Ioo (-1 : ℝ) 1).indicator
          (fun t ↦ ENNReal.ofReal (3 * triThirdHeight * (1 - |t|))) := by
      ext t; by_cases ht : |t| < 1
      · have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp ht
        simp [Set.indicator_of_mem ht', ht]
      · have ht' : t ∉ Set.Ioo (-1 : ℝ) 1 := fun h ↦ ht (abs_lt.mpr h)
        simp [Set.indicator_of_notMem ht', ht]
    rw [hsplit_t, lintegral_indicator measurableSet_Ioo]
    have hint : IntegrableOn (fun t : ℝ ↦ 3 * triThirdHeight * (1 - |t|)) (Set.Ioo (-1) 1) :=
      ((continuous_const.mul
        (continuous_const.sub continuous_abs)).continuousOn).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (-1 : ℝ) 1)),
        0 ≤ 3 * triThirdHeight * (1 - |t|) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (abs_lt.mpr ht).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hae]
    congr 1
    rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hint_iv1 : IntervalIntegrable (fun t : ℝ ↦ 3 * triThirdHeight * (1 - |t|))
        volume (-1) 0 :=
      (continuous_const.mul (continuous_const.sub continuous_abs)).intervalIntegrable (-1) 0
    have hint_iv2 : IntervalIntegrable (fun t : ℝ ↦ 3 * triThirdHeight * (1 - |t|))
        volume 0 1 :=
      (continuous_const.mul (continuous_const.sub continuous_abs)).intervalIntegrable 0 1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_iv1 hint_iv2]
    have hL : ∫ t in (-1 : ℝ)..0, 3 * triThirdHeight * (1 - |t|) =
        ∫ t in (-1 : ℝ)..0, 3 * triThirdHeight * (1 + t) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0), Set.mem_Ioc] at ht
      rw [abs_of_nonpos ht.2]; ring
    have hR : ∫ t in (0 : ℝ)..1, 3 * triThirdHeight * (1 - |t|) =
        ∫ t in (0 : ℝ)..1, 3 * triThirdHeight * (1 - t) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1), Set.mem_Ioc] at ht
      rw [abs_of_nonneg ht.1.le]
    rw [hL, hR, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hadd1 : ∫ t in (-1 : ℝ)..0, (1 : ℝ) + t =
        (∫ _ in (-1 : ℝ)..0, (1 : ℝ)) + ∫ t in (-1 : ℝ)..0, t :=
      intervalIntegral.integral_add (intervalIntegrable_const (μ := volume))
        (continuous_id.intervalIntegrable (-1) 0)
    have hsub1 : ∫ t in (0 : ℝ)..1, (1 : ℝ) - t =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := volume))
        (continuous_id.intervalIntegrable 0 1)
    rw [hadd1, hsub1, intervalIntegral.integral_const, intervalIntegral.integral_const,
      integral_id, integral_id]
    norm_num
    linarith [three_mul_triThirdHeight]
  cases k
  · have hset : triInterior (.up, p, q) =
        {x : ℝ × ℝ | -triThirdHeight < x.2 - c.2 ∧
          (x.2 - c.2) - 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight ∧
          (x.2 - c.2) + 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight} := by
      ext x; exact mem_triInterior_up p q x
    rw [hset]
    exact h_up_eval c
  · have hmeas_neg : Measurable (fun x : ℝ × ℝ ↦ (x.1, -x.2)) :=
      measurable_fst.prodMk measurable_snd.neg
    have hmap_neg : Measure.map (fun x : ℝ × ℝ ↦ (x.1, -x.2)) volume = volume := by
      change Measure.map (Prod.map id Neg.neg) volume = volume
      rw [hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ)
        measurable_id measurable_neg,
        show (Neg.neg : ℝ → ℝ) = ((-1 : ℝ) * ·) from funext fun t ↦ by ring,
        Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)]
      simp
    have hpre_eq : (fun x : ℝ × ℝ ↦ (x.1, -x.2)) ⁻¹' triInterior (.down, p, q) =
        {x : ℝ × ℝ | -triThirdHeight < x.2 - (-c.2) ∧
          (x.2 - (-c.2)) - 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight ∧
          (x.2 - (-c.2)) + 3 * triThirdHeight * (x.1 - c.1) < 2 * triThirdHeight} := by
      ext x
      change (x.1, -x.2) ∈ triInterior (.down, p, q) ↔ _
      rw [mem_triInterior_down]
      dsimp only [c]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
    rw [← hmap_neg, Measure.map_apply hmeas_neg (measurableSet_triInterior (.down, p, q)),
      hpre_eq]
    exact h_up_eval (c.1, -c.2)

/-! ### 2. General Dilation Pushforward and Single-Tile Uniform Measure -/

/-- Pushing planar Lebesgue measure forward by a centered dilation `dilateFrom c Λ` (`Λ ≠ 0`)
rescales `volume` by `1 / Λ ^ 2`. -/
theorem volume_map_dilate (c : ℝ × ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    Measure.map (dilateFrom c Λ) volume = ENNReal.ofReal (1 / Λ ^ 2) • volume := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have haff : ∀ c₀ : ℝ,
      Measure.map (fun t : ℝ ↦ c₀ + Λ * (t - c₀)) volume =
        ENNReal.ofReal (1 / |Λ|) • volume := fun c₀ ↦ by
    have hfun : (fun t : ℝ ↦ c₀ + Λ * (t - c₀)) =
        (fun u : ℝ ↦ u + (1 - Λ) * c₀) ∘ (fun t : ℝ ↦ Λ * t) := by
      ext t; dsimp; ring
    have hmm : Measure.map ((fun u : ℝ ↦ u + (1 - Λ) * c₀) ∘ (fun t : ℝ ↦ Λ * t)) volume =
        Measure.map (fun u : ℝ ↦ u + (1 - Λ) * c₀) (Measure.map (fun t : ℝ ↦ Λ * t) volume) := by
      rw [Measure.map_map (measurable_add_const _) (measurable_const_mul Λ)]
    rw [hfun, hmm, Real.map_volume_mul_left hΛ, Measure.map_smul, map_add_right_eq_self]
    · congr 1; rw [abs_inv, one_div]
    · exact (measurable_add_const _).aemeasurable
  have hpmap : dilateFrom c Λ =
      Prod.map (fun t : ℝ ↦ c.1 + Λ * (t - c.1)) (fun t : ℝ ↦ c.2 + Λ * (t - c.2)) := by
    ext x <;> rw [dilateFrom_def] <;> rfl
  have hm1 : Measurable (fun t : ℝ ↦ c.1 + Λ * (t - c.1)) :=
    measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
  have hm2 : Measurable (fun t : ℝ ↦ c.2 + Λ * (t - c.2)) :=
    measurable_const.add (measurable_const.mul (measurable_id.sub measurable_const))
  rw [hpmap, hprod, ← Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ) hm1 hm2,
    haff c.1, haff c.2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_div_mul_one_div, abs_mul_abs_self, sq]

theorem dilateFrom_inv_comp (c : ℝ × ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) (x : ℝ × ℝ) :
    dilateFrom c Λ⁻¹ (dilateFrom c Λ x) = x := by
  ext <;> rw [dilateFrom_def, dilateFrom_def] <;> field_simp [hΛ] <;> ring

theorem dilateFrom_comp_inv (c : ℝ × ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) (y : ℝ × ℝ) :
    dilateFrom c Λ (dilateFrom c Λ⁻¹ y) = y := by
  ext <;> rw [dilateFrom_def, dilateFrom_def] <;> field_simp [hΛ] <;> ring

theorem restrict_triTile_eq_restrict_triInterior (idx : TriIndex) :
    volume.restrict (triTile idx) = volume.restrict (triInterior idx) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hsplit :
      s ∩ triTile idx = (s ∩ triInterior idx) ∪ (s ∩ (triTile idx \ triInterior idx)) := by
    ext x; constructor
    · rintro ⟨hxs, hxt⟩; by_cases hi : x ∈ triInterior idx
      · exact Or.inl ⟨hxs, hi⟩
      · exact Or.inr ⟨hxs, hxt, hi⟩
    · rintro (⟨hxs, hi⟩ | ⟨hxs, hxt, _⟩)
      · exact ⟨hxs, triInterior_subset_triTile idx hi⟩
      · exact ⟨hxs, hxt⟩
  have hnull : volume (s ∩ (triTile idx \ triInterior idx)) = 0 :=
    measure_mono_null Set.inter_subset_right (volume_triTile_diff_triInterior idx)
  have hle : volume (s ∩ triTile idx) ≤ volume (s ∩ triInterior idx) := by
    calc volume (s ∩ triTile idx)
        = volume ((s ∩ triInterior idx) ∪ (s ∩ (triTile idx \ triInterior idx))) := by
          rw [← hsplit]
      _ ≤ volume (s ∩ triInterior idx) + volume (s ∩ (triTile idx \ triInterior idx)) :=
          measure_union_le _ _
      _ = volume (s ∩ triInterior idx) := by rw [hnull, add_zero]
  exact le_antisymm hle
    (measure_mono (Set.inter_subset_inter_right s (triInterior_subset_triTile idx)))

private lemma map_restrict_dilateFrom (c : ℝ × ℝ) {Λ : ℝ} (hΛ : Λ ≠ 0) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) :
    Measure.map (dilateFrom c Λ) (volume.restrict A) =
      ENNReal.ofReal (1 / Λ ^ 2) • volume.restrict (dilateFrom c Λ '' A) := by
  have himg_pre : dilateFrom c Λ '' A = dilateFrom c Λ⁻¹ ⁻¹' A := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa [dilateFrom_inv_comp c hΛ x] using hx
    · intro hy; exact ⟨dilateFrom c Λ⁻¹ y, hy, dilateFrom_comp_inv c hΛ y⟩
  have himg_meas : MeasurableSet (dilateFrom c Λ '' A) := by
    rw [himg_pre]; exact measurable_dilateFrom c Λ⁻¹ hA
  ext s hs
  have hpre_inter :
      dilateFrom c Λ ⁻¹' (s ∩ (dilateFrom c Λ '' A)) = (dilateFrom c Λ ⁻¹' s) ∩ A := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨hxs, x', hx', heq⟩
      have hx_eq : x' = x := by
        simpa [dilateFrom_inv_comp c hΛ x', dilateFrom_inv_comp c hΛ x] using
          congrArg (dilateFrom c Λ⁻¹) heq
      exact ⟨hxs, hx_eq ▸ hx'⟩
    · rintro ⟨hxs, hx⟩; exact ⟨hxs, x, hx, rfl⟩
  rw [Measure.map_apply (measurable_dilateFrom c Λ) hs,
    Measure.restrict_apply (measurable_dilateFrom c Λ hs),
    smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    ← hpre_inter, ← Measure.map_apply (measurable_dilateFrom c Λ) (hs.inter himg_meas),
    volume_map_dilate c hΛ, smul_apply, smul_eq_mul]

/-- Pushing the uniform measure on `triTile idx` forward by `dilateFrom (triCenter idx) Λ`
produces the uniform density `1 / Λ ^ 2` on the dilated triangle `dilateFrom (triCenter idx) Λ ''
triInterior idx`. -/
theorem map_restrict_dilateFrom_tile (idx : TriIndex) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    Measure.map (dilateFrom (triCenter idx) Λ) (volume.restrict (triTile idx)) =
      ENNReal.ofReal (1 / Λ ^ 2) •
        volume.restrict (dilateFrom (triCenter idx) Λ '' triInterior idx) := by
  rw [restrict_triTile_eq_restrict_triInterior idx]
  exact map_restrict_dilateFrom (triCenter idx) hΛ (measurableSet_triInterior idx)

/-- Pushing the uniform measure on a single triangle `triTile idx` forward under `triMap Λ`
(`Λ ≠ 0`) produces the uniform measure with density `1 / Λ ^ 2` on the `Λ`-dilated open triangle
`triMap Λ '' triInterior idx` with the same center `triCenter idx` (and equal total mass `√3`). -/
theorem map_restrict_triMap_tile (idx : TriIndex) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    Measure.map (triMap Λ) (volume.restrict (triTile idx)) =
      ENNReal.ofReal (1 / Λ ^ 2) • volume.restrict (triMap Λ '' triInterior idx) := by
  have himg : triMap Λ '' triInterior idx =
      dilateFrom (triCenter idx) Λ '' triInterior idx := by
    ext y; constructor <;> rintro ⟨x, hx, rfl⟩
    · exact ⟨x, hx, (triMap_eq_on_triInterior Λ idx hx).symm⟩
    · exact ⟨x, hx, triMap_eq_on_triInterior Λ idx hx⟩
  have hae : triMap Λ =ᵐ[volume.restrict (triInterior idx)] dilateFrom (triCenter idx) Λ := by
    filter_upwards [ae_restrict_mem (measurableSet_triInterior idx)] with x hx
    exact triMap_eq_on_triInterior Λ idx hx
  rw [restrict_triTile_eq_restrict_triInterior idx, Measure.map_congr hae, himg]
  exact map_restrict_dilateFrom (triCenter idx) hΛ (measurableSet_triInterior idx)

/-! ### 3. Scalar Piecewise-Constant Tile Density -/

/-- Scalar piecewise-constant tile density `x ↦ α (locateTri x)` on the equilateral triangle
tiling. -/
noncomputable def triScalarDensity (α : TriIndex → ℝ) (x : ℝ × ℝ) : ℝ :=
  α (locateTri x)

theorem triScalarDensity_def (α : TriIndex → ℝ) (x : ℝ × ℝ) :
    triScalarDensity α x = α (locateTri x) := by
  dsimp [triScalarDensity]

theorem measurable_triScalarDensity (α : TriIndex → ℝ) :
    Measurable (triScalarDensity α) := by
  classical
  intro s _
  have hpre : triScalarDensity α ⁻¹' s =
      (⋃ p : ℤ, ⋃ q : ℤ,
        if α (.up, p, q) ∈ s then triTile (.up, p, q) else ∅) ∪
      (⋃ p : ℤ, ⋃ q : ℤ,
        if α (.down, p, q) ∈ s then triTile (.down, p, q) else ∅) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, triScalarDensity]
    constructor
    · intro hx
      rcases hloc : locateTri x with ⟨k, p, q⟩
      cases k
      · left; exact ⟨p, q, by simp [← hloc, hx, mem_triTile_locateTri x]⟩
      · right; exact ⟨p, q, by simp [← hloc, hx, mem_triTile_locateTri x]⟩
    · rintro (⟨p, q, hx⟩ | ⟨p, q, hx⟩)
      · split_ifs at hx with hidx
        · rwa [← eq_locateTri_of_mem_triTile hx]
        · simp at hx
      · split_ifs at hx with hidx
        · rwa [← eq_locateTri_of_mem_triTile hx]
        · simp at hx
  rw [hpre]
  refine MeasurableSet.union
    (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ ?_)
    (MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun q ↦ ?_)
  · split_ifs
    · exact measurableSet_triTile _
    · exact MeasurableSet.empty
  · split_ifs
    · exact measurableSet_triTile _
    · exact MeasurableSet.empty

end Papers.arxiv_2501_00182

end
