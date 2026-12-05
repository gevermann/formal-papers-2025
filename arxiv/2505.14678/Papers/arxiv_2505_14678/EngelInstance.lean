module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14678.EngelMetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Scoped `CarnotGroup` Instance and Horizontal Differential on `EngelGroup`

This module verifies that the Carnot--Carathéodory distance `engelCCDist` generates the Euclidean
product topology on `EngelGroup`, proves bi-invariance of Lebesgue measure under the Engel group
law, and instantiates `MetricSpace EngelGroup`, `SmoothHomogeneousGroup EngelGroup`, and
`CarnotGroup EngelGroup` (scoped to `Papers.«arxiv-2505.14678»`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.14678».engelCoordsHomeomorph`: global coordinate homeomorphism
  `EngelGroup ≃ₜ (Fin 4 → ℝ)`.
* `Papers.«arxiv-2505.14678».instMetricSpaceEngelGroup`, `dist_engelGroup_eq`,
  `instMeasurableSpaceEngelGroup`, `instBorelSpaceEngelGroup`: scoped Carnot--Carathéodory
  metric and Borel measurable structures on `EngelGroup`.
* `Papers.«arxiv-2505.14678».instSmoothHomogeneousGroupEngelGroup`,
  `instCarnotGroupEngelGroup`, `engel_horizontalEmbed_eq_secondExp`,
  `engel_leftTransDiff_apply`, `homDim_engelGroup`: scoped `CarnotGroup` structure on
  `EngelGroup` of step `3`, horizontal rank `2`, and homogeneous dimension `7`.

## Source correspondence

* `main.tex` (`arXiv:2505.14678v1`):
  * Definition 2.12 (`\label{Engeldef}`): `instSmoothHomogeneousGroupEngelGroup`,
    `instCarnotGroupEngelGroup`, `homDim_engelGroup`.
  * Equation (2.3) (`\label{engelhorizontalvectors}`): `engel_leftTransDiff_apply`.

-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology commutatorElement

namespace Papers.arxiv_2505_14678

/-- Coordinate homeomorphism `EngelGroup ≃ₜ (Fin 4 → ℝ)` sending `g ↦ ![g.a, g.b, g.c, g.d]`. -/
def engelCoordsHomeomorph : EngelGroup ≃ₜ (Fin 4 → ℝ) :=
  EngelGroup.homeomorphEuclidean.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).toHomeomorph

@[simp, grind =]
theorem engelCoordsHomeomorph_apply (g : EngelGroup) :
    engelCoordsHomeomorph g = engelCoords g := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem engelCoordsHomeomorph_symm_apply (u : Fin 4 → ℝ) :
    engelCoordsHomeomorph.symm u = ⟨u 0, u 1, u 2, u 3⟩ := rfl

private theorem continuous_engelCoord (i : Fin 4) :
    Continuous (fun g : EngelGroup ↦ engelCoordsHomeomorph g i) :=
  (continuous_apply i).comp engelCoordsHomeomorph.continuous

private theorem continuous_engelUpperBoundFun : Continuous engelUpperBoundFun := by
  have ha : Continuous (fun g : EngelGroup ↦ g.a) := continuous_engelCoord 0
  have hb : Continuous (fun g : EngelGroup ↦ g.b) := continuous_engelCoord 1
  have hc : Continuous (fun g : EngelGroup ↦ g.c) := continuous_engelCoord 2
  have hd : Continuous (fun g : EngelGroup ↦ g.d) := continuous_engelCoord 3
  have h1 : Continuous (fun g : EngelGroup ↦ g.c - g.a * g.b) := hc.sub (ha.mul hb)
  have hst_term : Continuous (fun g : EngelGroup ↦
      (√|g.c - g.a * g.b|) ^ 2 *
        (if 0 ≤ g.c - g.a * g.b then √|g.c - g.a * g.b| else -√|g.c - g.a * g.b|)) := by
    have hrew : (fun g : EngelGroup ↦ (√|g.c - g.a * g.b|) ^ 2 *
          (if 0 ≤ g.c - g.a * g.b then √|g.c - g.a * g.b| else -√|g.c - g.a * g.b|)) =
        fun g ↦ (g.c - g.a * g.b) * √|g.c - g.a * g.b| := by
      ext g
      rw [Real.sq_sqrt (abs_nonneg _)]
      split_ifs with hc0
      · rw [abs_of_nonneg hc0]
      · push Not at hc0; rw [abs_of_neg hc0, mul_neg, neg_mul, neg_neg]
    rw [hrew]
    exact h1.mul (Real.continuous_sqrt.comp (continuous_abs.comp h1))
  have hd1 : Continuous (fun g : EngelGroup ↦
      (1 / 2 : ℝ) * g.a ^ 2 * g.b +
        (1 / 2 : ℝ) * ((√|g.c - g.a * g.b|) ^ 2 *
          (if 0 ≤ g.c - g.a * g.b then √|g.c - g.a * g.b| else -√|g.c - g.a * g.b|)) +
        g.a * (g.c - g.a * g.b)) :=
    (((continuous_const.mul (ha.pow 2)).mul hb).add (continuous_const.mul hst_term)).add (ha.mul h1)
  have hd'' : Continuous (fun g : EngelGroup ↦ |g.d -
      ((1 / 2 : ℝ) * g.a ^ 2 * g.b +
        (1 / 2 : ℝ) * ((√|g.c - g.a * g.b|) ^ 2 *
          (if 0 ≤ g.c - g.a * g.b then √|g.c - g.a * g.b| else -√|g.c - g.a * g.b|)) +
        g.a * (g.c - g.a * g.b))| ^ (1 / 3 : ℝ)) :=
    (continuous_abs.comp (hd.sub hd1)).rpow_const fun _ ↦ Or.inr (by positivity)
  have heq : engelUpperBoundFun = fun g : EngelGroup ↦
      |g.a| + |g.b| + 4 * √|g.c - g.a * g.b| + 10 * |g.d -
        ((1 / 2 : ℝ) * g.a ^ 2 * g.b +
          (1 / 2 : ℝ) * ((√|g.c - g.a * g.b|) ^ 2 *
            (if 0 ≤ g.c - g.a * g.b then √|g.c - g.a * g.b| else -√|g.c - g.a * g.b|)) +
          g.a * (g.c - g.a * g.b))| ^ (1 / 3 : ℝ) := by
    ext g; rw [engelUpperBoundFun_def]; dsimp only; ring_nf
  rw [heq]
  exact (((continuous_abs.comp ha).add (continuous_abs.comp hb)).add
    (continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.comp h1)))).add
    (continuous_const.mul hd'')

private theorem engelUpperBoundFun_one : engelUpperBoundFun 1 = 0 := by
  rw [engelUpperBoundFun_def]; simp

/-- `engelCCDist` induces the product topology on `EngelGroup`. -/
theorem engelCCDist_isOpen_iff (s : Set EngelGroup) :
    IsOpen s ↔ ∀ x ∈ s, ∃ δ > 0, ∀ y, engelCCDist x y < δ → y ∈ s := by
  constructor
  · intro hs x hx
    rw [engelCoordsHomeomorph.isOpen_image.symm] at hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs (engelCoordsHomeomorph x)
      (mem_image_of_mem _ hx)
    let M : ℝ := 1 + |x.a| + (1 / 2 : ℝ) * x.a ^ 2
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min 1 (ε / M)
    refine ⟨δ, lt_min zero_lt_one (div_pos hε hM_pos), fun y hxy ↦ ?_⟩
    have hy_im : engelCoordsHomeomorph y ∈ engelCoordsHomeomorph '' s := by
      refine hball ?_
      let u := x⁻¹ * y
      have hy_eq : y = x * u := (mul_inv_cancel_left x y).symm
      let L := engelCCDist 1 u
      have hL_lt : L < δ := by
        dsimp [L, u]; rwa [← engelCCDist_mul_left x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left]
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hL0 : 0 ≤ L := engelCCDist_nonneg 1 u
      have hL1 : L ≤ 1 := hL_lt.le.trans hδ1
      obtain ⟨hu_ab, hu_c, hu_d⟩ := engel_box_le_ccDist u
      have hua : |u.a| ≤ L := by
        calc |u.a| = √(u.a ^ 2) := (Real.sqrt_sq_eq_abs u.a).symm
          _ ≤ √(u.a ^ 2 + u.b ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.b])
          _ ≤ L := hu_ab
      have hub : |u.b| ≤ L := by
        calc |u.b| = √(u.b ^ 2) := (Real.sqrt_sq_eq_abs u.b).symm
          _ ≤ √(u.a ^ 2 + u.b ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u.a])
          _ ≤ L := hu_ab
      have huc : |u.c| ≤ L := hu_c.trans (by nlinarith)
      have hud : |u.d| ≤ L := hu_d.trans (by nlinarith)
      rw [mem_ball, engelCoordsHomeomorph_apply, engelCoordsHomeomorph_apply, dist_pi_lt_iff hε]
      intro i
      rw [hy_eq, Real.dist_eq]
      have hbound_lt : M * L < ε := by
        have := mul_lt_mul_of_pos_left (hL_lt.trans_le (min_le_right 1 (ε / M))) hM_pos
        rwa [mul_div_cancel₀ ε hM_pos.ne'] at this
      have hL_le_ML : L ≤ M * L := by
        have hM1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg x.a, sq_nonneg x.a]
        nlinarith [hL0]
      fin_cases i
      · change |x.a + u.a - x.a| < ε
        rw [add_sub_cancel_left]; exact (hua.trans hL_le_ML).trans_lt hbound_lt
      · change |x.b + u.b - x.b| < ε
        rw [add_sub_cancel_left]; exact (hub.trans hL_le_ML).trans_lt hbound_lt
      · change |x.c + u.c + x.a * u.b - x.c| < ε
        rw [show x.c + u.c + x.a * u.b - x.c = u.c + x.a * u.b by ring]
        calc |u.c + x.a * u.b|
          _ ≤ |u.c| + |x.a| * |u.b| := (abs_add_le _ _).trans (by rw [abs_mul])
          _ ≤ L + |x.a| * L := add_le_add huc (mul_le_mul_of_nonneg_left hub (abs_nonneg _))
          _ ≤ M * L := by dsimp [M]; nlinarith [sq_nonneg x.a]
          _ < ε := hbound_lt
      · change |x.d + u.d + x.a * u.c + (1 / 2 : ℝ) * x.a ^ 2 * u.b - x.d| < ε
        rw [show x.d + u.d + x.a * u.c + (1 / 2 : ℝ) * x.a ^ 2 * u.b - x.d =
              u.d + x.a * u.c + (1 / 2 : ℝ) * x.a ^ 2 * u.b by ring]
        have htri := (abs_add_le (u.d + x.a * u.c) ((1 / 2 : ℝ) * x.a ^ 2 * u.b)).trans
          (add_le_add_left (abs_add_le u.d (x.a * u.c)) _)
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * x.a ^ 2)]
          at htri
        calc |u.d + x.a * u.c + (1 / 2 : ℝ) * x.a ^ 2 * u.b|
          _ ≤ L + |x.a| * L + (1 / 2 : ℝ) * x.a ^ 2 * L :=
              htri.trans (add_le_add (add_le_add hud (mul_le_mul_of_nonneg_left huc (abs_nonneg _)))
                (mul_le_mul_of_nonneg_left hub (by positivity)))
          _ = M * L := by dsimp [M]; ring
          _ < ε := hbound_lt
    obtain ⟨y', hy's, hy'eq⟩ := hy_im
    exact engelCoordsHomeomorph.injective hy'eq ▸ hy's
  · intro hopen
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨δ, hδ, hsub⟩ := hopen x hx
    have hf_cont : Continuous (fun y : EngelGroup ↦ engelUpperBoundFun (x⁻¹ * y)) :=
      continuous_engelUpperBoundFun.comp (continuous_const.mul continuous_id)
    have hfx : engelUpperBoundFun (x⁻¹ * x) = 0 := by simp [engelUpperBoundFun_one]
    have hnhds : {y : EngelGroup | engelUpperBoundFun (x⁻¹ * y) < δ} ∈ 𝓝 x :=
      (isOpen_lt hf_cont continuous_const).mem_nhds (by dsimp; rw [hfx]; exact hδ)
    refine mem_of_superset hnhds fun y hy ↦ hsub y ?_
    obtain ⟨γ, hγ, h0, h1, hL⟩ := exists_engelHorizontalCurve_from_one_le (x⁻¹ * y)
    have hcc : engelCCDist x y ≤ engelHorLength γ 0 1 := by
      rw [← engelCCDist_mul_left x⁻¹ x y, inv_mul_cancel]
      exact engelCCDist_le_horLength hγ h0 h1
    exact (hcc.trans hL).trans_lt hy

/-- Scoped Carnot--Carathéodory `MetricSpace` instance on `EngelGroup` whose underlying topology is
definitionally `EngelGroup.instTopologicalSpace`. -/
scoped instance instMetricSpaceEngelGroup : MetricSpace EngelGroup :=
  MetricSpace.ofDistTopology engelCCDist engelCCDist_self engelCCDist_comm engelCCDist_triangle
    engelCCDist_isOpen_iff fun _ _ h ↦ eq_of_engelCCDist_eq_zero h

/-- Distance formula `dist x y = engelCCDist x y` on `EngelGroup`. -/
theorem dist_engelGroup_eq (x y : EngelGroup) : dist x y = engelCCDist x y := rfl

/-- Scoped Borel `MeasurableSpace` instance on `EngelGroup`. -/
scoped instance instMeasurableSpaceEngelGroup : MeasurableSpace EngelGroup := borel EngelGroup

/-- Scoped `BorelSpace` instance on `EngelGroup`. -/
scoped instance instBorelSpaceEngelGroup : BorelSpace EngelGroup := ⟨rfl⟩

private def snocCoordMap {k : ℕ} (F₀ : (Fin k → ℝ) → (Fin k → ℝ)) (φ : (Fin k → ℝ) → ℝ) :
    (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
  let ek := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  ek.symm ∘ Prod.swap ∘ (fun p : (Fin k → ℝ) × ℝ ↦ (F₀ p.1, p.2 + φ p.1)) ∘ Prod.swap ∘ ek

private theorem snocCoordMap_castSucc {k : ℕ} (F₀ : (Fin k → ℝ) → (Fin k → ℝ))
    (φ : (Fin k → ℝ) → ℝ) (u : Fin (k + 1) → ℝ) (j : Fin k) :
    snocCoordMap F₀ φ u j.castSucc = F₀ (fun i : Fin k ↦ u i.castSucc) j := by
  dsimp [snocCoordMap]
  simp only [MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_last, Fin.snocEquiv_apply, Fin.snocEquiv_symm_apply,
    Fin.snoc_castSucc, Fin.init_def]

private theorem snocCoordMap_last {k : ℕ} (F₀ : (Fin k → ℝ) → (Fin k → ℝ))
    (φ : (Fin k → ℝ) → ℝ) (u : Fin (k + 1) → ℝ) :
    snocCoordMap F₀ φ u (Fin.last k) = u (Fin.last k) + φ (fun i : Fin k ↦ u i.castSucc) := by
  dsimp [snocCoordMap]
  simp only [MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_last, Fin.snocEquiv_apply, Fin.snocEquiv_symm_apply,
    Fin.snoc_last, Fin.init_def]

private theorem measurePreserving_snocCoordMap {k : ℕ}
    {F₀ : (Fin k → ℝ) → (Fin k → ℝ)} {φ : (Fin k → ℝ) → ℝ}
    (hF₀ : MeasurePreserving F₀ volume volume) (hφ : Continuous φ) :
    MeasurePreserving (snocCoordMap F₀ φ) volume volume := by
  have hskew : MeasurePreserving (fun p : (Fin k → ℝ) × ℝ ↦ (F₀ p.1, p.2 + φ p.1))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.skew_product (μc := volume) (μd := volume) (g := fun v t ↦ t + φ v)
      hF₀ (continuous_snd.add (hφ.comp continuous_fst)).measurable
      (Eventually.of_forall fun v ↦ (measurePreserving_add_right volume (φ v)).map_eq)
  have hek := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)
  have hskew' : MeasurePreserving (fun p : (Fin k → ℝ) × ℝ ↦ (F₀ p.1, p.2 + φ p.1))
      volume volume := by simpa only [Measure.volume_eq_prod] using hskew
  exact hek.symm.comp (Measure.measurePreserving_swap.comp
    (hskew'.comp (Measure.measurePreserving_swap.comp hek)))

private theorem measurePreserving_triangular4 (c₀ c₁ : ℝ)
    (φ₂ : (Fin 2 → ℝ) → ℝ) (φ₃ : (Fin 3 → ℝ) → ℝ)
    (hφ₂ : Continuous φ₂) (hφ₃ : Continuous φ₃) :
    MeasurePreserving (fun u : Fin 4 → ℝ ↦
        ![u 0 + c₀, u 1 + c₁, u 2 + φ₂ ![u 0, u 1], u 3 + φ₃ ![u 0, u 1, u 2]])
      volume volume := by
  let F₁ := snocCoordMap (id : (Fin 0 → ℝ) → (Fin 0 → ℝ)) (fun _ ↦ c₀)
  let F₂ := snocCoordMap F₁ (fun _ ↦ c₁)
  let F₃ := snocCoordMap F₂ φ₂
  let F₄ := snocCoordMap F₃ φ₃
  have hmp : MeasurePreserving F₄ volume volume :=
    measurePreserving_snocCoordMap (measurePreserving_snocCoordMap
      (measurePreserving_snocCoordMap (measurePreserving_snocCoordMap
        (MeasurePreserving.id volume) continuous_const) continuous_const) hφ₂) hφ₃
  have heq : (fun u : Fin 4 → ℝ ↦
        ![u 0 + c₀, u 1 + c₁, u 2 + φ₂ ![u 0, u 1], u 3 + φ₃ ![u 0, u 1, u 2]]) = F₄ := by
    ext u i
    fin_cases i
    · change u 0 + c₀ =
        snocCoordMap F₃ φ₃ u (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 0))))
      dsimp only [F₃, F₂, F₁]
      rw [snocCoordMap_castSucc, snocCoordMap_castSucc, snocCoordMap_castSucc, snocCoordMap_last]
      rfl
    · change u 1 + c₁ = snocCoordMap F₃ φ₃ u (Fin.castSucc (Fin.castSucc (Fin.last 1)))
      dsimp only [F₃, F₂, F₁]
      rw [snocCoordMap_castSucc, snocCoordMap_castSucc, snocCoordMap_last]
      rfl
    · change u 2 + φ₂ ![u 0, u 1] = snocCoordMap F₃ φ₃ u (Fin.castSucc (Fin.last 2))
      dsimp only [F₃, F₂]
      rw [snocCoordMap_castSucc, snocCoordMap_last]
      congr 2; ext j; fin_cases j <;> rfl
    · change u 3 + φ₃ ![u 0, u 1, u 2] = snocCoordMap F₃ φ₃ u (Fin.last 3)
      dsimp only [F₃]
      rw [snocCoordMap_last]
      congr 2; ext j; fin_cases j <;> rfl
  rwa [heq]

/-- Scoped `SmoothHomogeneousGroup` instance on `EngelGroup` with coordinates
`![g.a, g.b, g.c, g.d]` and anisotropic dilation weights `![1, 1, 2, 3]`. -/
scoped instance instSmoothHomogeneousGroupEngelGroup : SmoothHomogeneousGroup EngelGroup where
  dim := 4
  coords := engelCoordsHomeomorph
  coords_one := engelCoords_one
  weights := ![1, 1, 2, 3]
  weights_pos i := by fin_cases i <;> norm_num
  dilation_mul_raw {r} _ x y := by
    ext
    · simp ; ring
    · simp ; ring
    · simp ; ring
    · simp [show (r : ℝ) ^ (3 : ℝ) = r ^ 3 by exact_mod_cast Real.rpow_natCast r 3] ; ring
  isLeftInvariant_haarMeasure := by
    refine ⟨fun g ↦ ?_⟩
    let F : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u ↦
      ![u 0 + g.a, u 1 + g.b, u 2 + (g.c + g.a * u 1),
        u 3 + (g.d + g.a * u 2 + (1 / 2 : ℝ) * g.a ^ 2 * u 1)]
    have hF : MeasurePreserving F volume volume :=
      measurePreserving_triangular4 g.a g.b
        (fun v ↦ g.c + g.a * v 1)
        (fun v ↦ g.d + g.a * v 2 + (1 / 2 : ℝ) * g.a ^ 2 * v 1)
        (continuous_const.add (continuous_const.mul (continuous_apply 1)))
        ((continuous_const.add (continuous_const.mul (continuous_apply 2))).add
          (continuous_const.mul (continuous_apply 1)))
    have hconj : (fun x : EngelGroup ↦ g * x) ∘ engelCoordsHomeomorph.symm =
        engelCoordsHomeomorph.symm ∘ F := by
      ext u <;> simp [F] <;> ring
    rw [Measure.map_map (continuous_const_mul g).measurable
        engelCoordsHomeomorph.symm.continuous.measurable, hconj,
      ← Measure.map_map engelCoordsHomeomorph.symm.continuous.measurable hF.measurable, hF.map_eq]
  isRightInvariant_haarMeasure := by
    refine ⟨fun g ↦ ?_⟩
    let F : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun u ↦
      ![u 0 + g.a, u 1 + g.b, u 2 + (g.c + u 0 * g.b),
        u 3 + (g.d + u 0 * g.c + (1 / 2 : ℝ) * (u 0) ^ 2 * g.b)]
    have hF : MeasurePreserving F volume volume :=
      measurePreserving_triangular4 g.a g.b
        (fun v ↦ g.c + v 0 * g.b)
        (fun v ↦ g.d + v 0 * g.c + (1 / 2 : ℝ) * (v 0) ^ 2 * g.b)
        (continuous_const.add ((continuous_apply 0).mul continuous_const))
        ((continuous_const.add ((continuous_apply 0).mul continuous_const)).add
          ((continuous_const.mul ((continuous_apply 0).pow 2)).mul continuous_const))
    have hconj : (fun x : EngelGroup ↦ x * g) ∘ engelCoordsHomeomorph.symm =
        engelCoordsHomeomorph.symm ∘ F := by
      ext u <;> simp [F] <;> ring
    rw [Measure.map_map (continuous_mul_const g).measurable
        engelCoordsHomeomorph.symm.continuous.measurable, hconj,
      ← Measure.map_map engelCoordsHomeomorph.symm.continuous.measurable hF.measurable, hF.map_eq]
  contDiff_mul_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hfst (k : Fin 4) : ContDiff ℝ ⊤ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.1 k) :=
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).comp contDiff_fst
    have hsnd (k : Fin 4) : ContDiff ℝ ⊤ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.2 k) :=
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).comp contDiff_snd
    fin_cases i
    · exact (hfst 0).add (hsnd 0)
    · exact (hfst 1).add (hsnd 1)
    · exact ((hfst 2).add (hsnd 2)).add ((hfst 0).mul (hsnd 1))
    · exact (((hfst 3).add (hsnd 3)).add ((hfst 0).mul (hsnd 2))).add
        ((contDiff_const.mul ((hfst 0).pow 2)).mul (hsnd 1))
  contDiff_inv_coords := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hap (k : Fin 4) : ContDiff ℝ ⊤ (fun u : Fin 4 → ℝ ↦ u k) :=
      contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k
    fin_cases i
    · exact (hap 0).neg
    · exact (hap 1).neg
    · exact (hap 2).neg.add ((hap 0).mul (hap 1))
    · exact ((hap 3).neg.add ((hap 0).mul (hap 2))).sub
        ((contDiff_const.mul ((hap 0).pow 2)).mul (hap 1))

@[simp, grind =]
theorem homogeneousGroup_dilation_engel_eq {r : ℝ} (hr : 0 ≤ r) (g : EngelGroup) :
    HomogeneousGroup.dilation r g = engelDilation r g := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · ext
    · change (HomogeneousGroup.coords (HomogeneousGroup.dilation r g)) 0 = r * g.a
      rw [HomogeneousGroup.coords_dilation]; change r ^ (1 : ℝ) * g.a = _; rw [Real.rpow_one]
    · change (HomogeneousGroup.coords (HomogeneousGroup.dilation r g)) 1 = r * g.b
      rw [HomogeneousGroup.coords_dilation]; change r ^ (1 : ℝ) * g.b = _; rw [Real.rpow_one]
    · change (HomogeneousGroup.coords (HomogeneousGroup.dilation r g)) 2 = r ^ 2 * g.c
      rw [HomogeneousGroup.coords_dilation]; change r ^ (2 : ℝ) * g.c = _; rw [Real.rpow_two]
    · change (HomogeneousGroup.coords (HomogeneousGroup.dilation r g)) 3 = r ^ 3 * g.d
      rw [HomogeneousGroup.coords_dilation]; change r ^ (3 : ℝ) * g.d = _
      rw [show (r : ℝ) ^ (3 : ℝ) = r ^ 3 by exact_mod_cast Real.rpow_natCast r 3]

/-- Scoped `CarnotGroup` instance on `EngelGroup` with step `3`, horizontal dimension `2`,
abelianization projection `g ↦ ![g.a, g.b]`, and exponential horizontal ray embedding
`v ↦ ⟨v 0, v 1, (1 / 2) * v 0 * v 1, (1 / 6) * (v 0) ^ 2 * v 1⟩`. -/
scoped instance instCarnotGroupEngelGroup : CarnotGroup EngelGroup where
  step := 3
  step_pos := by omega
  horDim := 2
  horDim_pos := by omega
  weights_mem_Icc i := by
    fin_cases i
    · exact ⟨1, le_rfl, by omega, by change (1 : ℝ) = ((1 : ℕ) : ℝ); norm_num⟩
    · exact ⟨1, le_rfl, by omega, by change (1 : ℝ) = ((1 : ℕ) : ℝ); norm_num⟩
    · exact ⟨2, by omega, by omega, by change (2 : ℝ) = ((2 : ℕ) : ℝ); norm_num⟩
    · exact ⟨3, by omega, le_rfl, by change (3 : ℝ) = ((3 : ℕ) : ℝ); norm_num⟩
  dist_mul_left g x y := engelCCDist_mul_left g x y
  dist_dilation {r} hr x y := by
    rw [homogeneousGroup_dilation_engel_eq hr, homogeneousGroup_dilation_engel_eq hr]
    exact engelCCDist_dilation hr x y
  piOne g := WithLp.toLp 2 ![g.a, g.b]
  piOne_mul x y := by ext i; fin_cases i <;> simp
  piOne_dilation {r} hr g := by
    rw [homogeneousGroup_dilation_engel_eq hr]
    ext i; fin_cases i <;> simp
  lipschitzWith_piOne := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq : ‖(WithLp.toLp 2 ![x.a, x.b] : EuclideanSpace ℝ (Fin 2)) -
        WithLp.toLp 2 ![y.a, y.b]‖ = √((y⁻¹ * x).a ^ 2 + (y⁻¹ * x).b ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, sub_eq_add_neg, add_comm]
    rw [hsq, dist_engelGroup_eq, engelCCDist_comm]
    rw [show engelCCDist y x = engelCCDist 1 (y⁻¹ * x) by
      rw [← engelCCDist_mul_left y 1 (y⁻¹ * x), mul_one, mul_inv_cancel_left]]
    exact (engel_box_le_ccDist (y⁻¹ * x)).1
  horizontalEmbed v := ⟨v 0, v 1, (1 / 2 : ℝ) * v 0 * v 1, (1 / 6 : ℝ) * (v 0) ^ 2 * v 1⟩
  piOne_horizontalEmbed v := by ext i; fin_cases i <;> simp
  horizontalEmbed_smul {r} hr v := by
    rw [homogeneousGroup_dilation_engel_eq hr]
    ext <;> simp <;> ring
  horizontalEmbed_neg v := by ext <;> simp <;> ring
  horizontalEmbed_add_smul a b v := by ext <;> simp <;> ring
  ker_piOne_le_commutator {g} hg := by
    have ha0 : g.a = 0 := by have := congrFun (congrArg WithLp.ofLp hg) 0; simpa using this
    have hb0 : g.b = 0 := by have := congrFun (congrArg WithLp.ofLp hg) 1; simpa using this
    let u₁ : EngelGroup := ⁅(⟨1, 0, 0, 0⟩ : EngelGroup), ⟨0, g.c, 0, 0⟩⁆
    let w : ℝ := g.d - (1 / 2 : ℝ) * g.c
    let c₂ : EngelGroup := ⁅(⟨1, 0, 0, 0⟩ : EngelGroup), ⟨0, w, 0, 0⟩⁆
    let u₂ : EngelGroup := ⁅(⟨1, 0, 0, 0⟩ : EngelGroup), c₂⁆
    have hu₁_mem : u₁ ∈ commutator EngelGroup :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hu₂_mem : u₂ ∈ commutator EngelGroup :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hprod : u₁ * u₂ = g := by
      dsimp only [u₁, u₂, c₂, w]
      simp only [commutatorElement_def]
      ext <;> simp [ha0, hb0] ; ring
    rw [← hprod]
    exact Subgroup.mul_mem _ hu₁_mem hu₂_mem
  dist_one_horizontalEmbed v := by
    change engelCCDist 1 ⟨v 0, v 1, (1 / 2 : ℝ) * v 0 * v 1, (1 / 6 : ℝ) * (v 0) ^ 2 * v 1⟩ = ‖v‖
    have hnorm : √((v 0) ^ 2 + (v 1) ^ 2) = ‖v‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    apply le_antisymm
    · let γ : ℝ → EngelGroup := fun t ↦
        ⟨t * v 0, t * v 1, (1 / 2 : ℝ) * t ^ 2 * v 0 * v 1,
          (1 / 6 : ℝ) * t ^ 3 * (v 0) ^ 2 * v 1⟩
      have hda : ∀ t, HasDerivAt (fun s ↦ (γ s).a) (v 0) t :=
        fun t ↦ by simpa using (hasDerivAt_id t).mul_const (v 0)
      have hdb : ∀ t, HasDerivAt (fun s ↦ (γ s).b) (v 1) t :=
        fun t ↦ by simpa using (hasDerivAt_id t).mul_const (v 1)
      have hdc : ∀ t, HasDerivAt (fun s ↦ (γ s).c) ((γ t).a * v 1) t := fun t ↦ by
        have h := (((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul_const (v 0)).mul_const (v 1)
        exact h.congr_deriv (by dsimp [γ]; ring)
      have hdd : ∀ t, HasDerivAt (fun s ↦ (γ s).d) ((1 / 2 : ℝ) * (γ t).a ^ 2 * v 1) t :=
        fun t ↦ by
          have h := (((hasDerivAt_pow 3 t).const_mul (1 / 6 : ℝ)).mul_const ((v 0) ^ 2)).mul_const
            (v 1)
          exact h.congr_deriv (by dsimp [γ]; ring)
      have hhor : IsEngelHorizontalCurve γ 0 1 := isEngelHorizontalCurve_of_hasDerivAt zero_le_one
        continuous_const continuous_const hda hdb hdc hdd
      have hlen : engelHorLength γ 0 1 = ‖v‖ := by
        rw [engelHorLength_def]
        have hsp : (fun t ↦ √((deriv (fun s ↦ (γ s).a) t) ^ 2 +
              (deriv (fun s ↦ (γ s).b) t) ^ 2)) = fun _ ↦ ‖v‖ := by
          ext t; rw [(hda t).deriv, (hdb t).deriv, hnorm]
        rw [hsp, setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one,
          one_smul]
      exact (engelCCDist_le_horLength hhor (by ext <;> simp [γ])
        (by ext <;> simp [γ])).trans hlen.le
    · rw [← hnorm]
      exact (engel_box_le_ccDist
        ⟨v 0, v 1, (1 / 2 : ℝ) * v 0 * v 1, (1 / 6 : ℝ) * (v 0) ^ 2 * v 1⟩).1
  contDiff_coords_horizontalEmbed := by
    refine contDiff_pi.mpr fun i ↦ ?_
    have hproj (k : Fin 2) : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) k).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).contDiff
    fin_cases i
    · exact hproj 0
    · exact hproj 1
    · exact (contDiff_const.mul (hproj 0)).mul (hproj 1)
    · exact (contDiff_const.mul ((hproj 0).pow 2)).mul (hproj 1)

/-- Compatibility between `CarnotGroup.horizontalEmbed` on `EngelGroup` and `exp(v₀ X₁ + v₁ X₂)` in
second exponential coordinates. -/
@[simp, grind =]
theorem engel_horizontalEmbed_eq_secondExp (v : EuclideanSpace ℝ (Fin 2)) :
    CarnotGroup.horizontalEmbed (G := EngelGroup) v =
      engelSecondExpMulEquiv.symm
        (TauCeti.NilpotentBCHGroup.exp (v 0 • engelX1 + v 1 • engelX2)) := by
  rw [engelSecondExp_symm_exp_horizontal]; rfl

/-- Explicit coordinate formula for `CarnotGroup.leftTransDiff` on `EngelGroup`, matching the
horizontal frame `v₀ X₁(g) + v₁ X₂(g) = (v₀, v₁, g.a * v₁, (1 / 2) * g.a² * v₁)`. -/
@[simp, grind =]
theorem engel_leftTransDiff_apply (g : EngelGroup) (v : EuclideanSpace ℝ (Fin 2)) :
    CarnotGroup.leftTransDiff (G := EngelGroup) (HomogeneousGroup.coords g) v =
      ![v 0, v 1, g.a * v 1, (1 / 2 : ℝ) * g.a ^ 2 * v 1] := by
  have h1 := CarnotGroup.hasDerivAt_coords_mul_horizontalEmbed (G := EngelGroup) g v
  have h2 : HasDerivAt
      (fun τ : ℝ ↦ HomogeneousGroup.coords (g * CarnotGroup.horizontalEmbed (τ • v)))
      ![v 0, v 1, g.a * v 1, (1 / 2 : ℝ) * g.a ^ 2 * v 1] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · change HasDerivAt (fun τ : ℝ ↦ g.a + τ * v 0) (v 0) 0
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add g.a
    · change HasDerivAt (fun τ : ℝ ↦ g.b + τ * v 1) (v 1) 0
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add g.b
    · change HasDerivAt (fun τ : ℝ ↦ g.c + (1 / 2 : ℝ) * (τ * v 0) * (τ * v 1) +
          g.a * (τ * v 1)) (g.a * v 1) 0
      have hq : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (v 0 * v 1) * τ ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * (v 0 * v 1))
      have hl : HasDerivAt (fun τ : ℝ ↦ (g.a * v 1) * τ) (g.a * v 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (g.a * v 1)
      exact (((hq.const_add g.c).add hl).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by dsimp; ring)).congr_deriv (by ring)
    · change HasDerivAt (fun τ : ℝ ↦ g.d + (1 / 6 : ℝ) * (τ * v 0) ^ 2 * (τ * v 1) +
          g.a * ((1 / 2 : ℝ) * (τ * v 0) * (τ * v 1)) +
          (1 / 2 : ℝ) * g.a ^ 2 * (τ * v 1)) ((1 / 2 : ℝ) * g.a ^ 2 * v 1) 0
      have hc3 : HasDerivAt (fun τ : ℝ ↦ (1 / 6 : ℝ) * ((v 0) ^ 2 * v 1) * τ ^ 3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).const_mul ((1 / 6 : ℝ) * ((v 0) ^ 2 * v 1))
      have hc2 : HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (g.a * v 0 * v 1) * τ ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * (g.a * v 0 * v 1))
      have hl : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * g.a ^ 2 * v 1) * τ)
          ((1 / 2 : ℝ) * g.a ^ 2 * v 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((1 / 2 : ℝ) * g.a ^ 2 * v 1)
      exact ((((hc3.const_add g.d).add hc2).add hl).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by dsimp; ring)).congr_deriv (by ring)
  exact h1.unique h2

/-- Analytic homogeneous dimension `HomogeneousGroup.homDim EngelGroup = 7`. -/
@[simp, grind =]
theorem homDim_engelGroup : HomogeneousGroup.homDim EngelGroup = 7 := by
  rw [HomogeneousGroup.homDim_def]
  change ∑ i : Fin 4, (![1, 1, 2, 3] : Fin 4 → ℝ) i = 7
  rw [Fin.sum_univ_four]
  norm_num

end Papers.arxiv_2505_14678
