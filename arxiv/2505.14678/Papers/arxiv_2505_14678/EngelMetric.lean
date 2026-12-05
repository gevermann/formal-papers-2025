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

public import Papers.arxiv_2505_14678.EngelCarnot

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carnot--Carathéodory Geodesic Metric on the Engel Group

This module constructs the genuine Carnot--Carathéodory geodesic distance `engelCCDist` on
`EngelGroup` as the infimum of horizontal lengths of absolutely continuous horizontal curves,
proves Chow--Rashevskii horizontal reachability (`exists_engelHorizontalCurve_from_one`), derives
anisotropic Ball--Box coordinate bounds (`engel_box_le_horLength`, `engel_box_le_ccDist`), and
verifies left-invariance, nonnegativity, symmetry, the triangle inequality, dilation scaling, and
separation of points for `engelCCDist` under standard Lean axioms. Topological compatibility and
the scoped `MetricSpace`, `SmoothHomogeneousGroup`, and `CarnotGroup` instances on `EngelGroup`
are established in `Papers.«arxiv-2505.14678».EngelInstance`.

## Main declarations

* `Papers.«arxiv-2505.14678».engelHorLength`, `engelCCDist`: horizontal length functional and
  Carnot--Carathéodory distance on `EngelGroup`.
* `Papers.«arxiv-2505.14678».isEngelHorizontalCurve_mul_left`, `engelDilation`,
  `isEngelHorizontalCurve_dilation`, `engelHorLength_dilation`: left-invariance and anisotropic
  dilation equivariance of horizontal curves and lengths.
* `Papers.«arxiv-2505.14678».engelUpperBoundFun`, `exists_engelHorizontalCurve_from_one_le`,
  `exists_engelHorizontalCurve_from_one`, `engelCCDist_le_horLength`: explicit horizontal
  reachability from `1` with continuous Carnot gauge upper bound.
* `Papers.«arxiv-2505.14678».engel_box_le_horLength`, `engel_box_le_ccDist`: anisotropic
  Ball--Box coordinate lower bounds.
* `Papers.«arxiv-2505.14678».engelCCDist_mul_left`, `engelCCDist_nonneg`, `engelCCDist_self`,
  `engelCCDist_comm`, `engelCCDist_triangle`, `engelCCDist_dilation`,
  `eq_of_engelCCDist_eq_zero`: Carnot--Carathéodory metric axioms and homogeneity.

## Source correspondence

* `main.tex` (`arXiv:2505.14678v1`):
  * Definitions 2.5–2.7 & 2.12 (`\label{Engeldef}`): `engelHorLength`, `engelCCDist`,
    `exists_engelHorizontalCurve_from_one`, `engel_box_le_ccDist`, `engelCCDist_dilation`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Manifold NNReal Topology commutatorElement

namespace Papers.arxiv_2505_14678

/-! ### 1. Horizontal Length, Left-Invariance, and Anisotropic Dilations -/

/-- Horizontal length functional $\int_a^b \sqrt{\dot{\gamma}_1(t)^2 + \dot{\gamma}_2(t)^2}\,dt$
of a curve in `EngelGroup`. -/
def engelHorLength (γ : ℝ → EngelGroup) (a b : ℝ) : ℝ :=
  ∫ t in Set.Icc a b, √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2)

theorem engelHorLength_def (γ : ℝ → EngelGroup) (a b : ℝ) :
    engelHorLength γ a b =
      ∫ t in Set.Icc a b,
        √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2) := rfl

/-- Nonnegativity of `engelHorLength`. -/
theorem engelHorLength_nonneg (γ : ℝ → EngelGroup) (a b : ℝ) : 0 ≤ engelHorLength γ a b :=
  integral_nonneg fun _ ↦ Real.sqrt_nonneg _

private def engelLengthSet (x y : EngelGroup) : Set ℝ :=
  { L : ℝ | ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = x ∧ γ 1 = y ∧ L = engelHorLength γ 0 1 }

/-- The **Carnot--Carathéodory distance** on `EngelGroup`: infimum of horizontal lengths over all
absolutely continuous horizontal curves on `[0, 1]` joining `x` to `y`. -/
def engelCCDist (x y : EngelGroup) : ℝ :=
  sInf { L : ℝ | ∃ γ : ℝ → EngelGroup,
    IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = x ∧ γ 1 = y ∧ L = engelHorLength γ 0 1 }

theorem engelCCDist_def (x y : EngelGroup) :
    engelCCDist x y = sInf { L : ℝ | ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = x ∧ γ 1 = y ∧ L = engelHorLength γ 0 1 } := rfl

private theorem bddBelow_engelLengthSet (x y : EngelGroup) : BddBelow (engelLengthSet x y) :=
  ⟨0, by rintro _ ⟨γ, _, _, _, rfl⟩; exact engelHorLength_nonneg γ 0 1⟩

private theorem integrableOn_engelHorSpeed {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b) :
    IntegrableOn (fun t ↦ √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2))
      (Icc a b) volume := by
  obtain ⟨hab, hAC, -⟩ := hγ
  have ha : IntegrableOn (deriv (fun s ↦ (γ s).a)) (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (ac_apply_of_ac hAC 0).intervalIntegrable_deriv
  have hb : IntegrableOn (deriv (fun s ↦ (γ s).b)) (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (ac_apply_of_ac hAC 1).intervalIntegrable_deriv
  have hcont : Continuous (fun p : ℝ × ℝ ↦ √(p.1 ^ 2 + p.2 ^ 2)) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun t ↦ √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2))
      (volume.restrict (Icc a b)) :=
    hcont.comp_aestronglyMeasurable (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)
  refine (ha.norm.add hb.norm).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (deriv (fun s ↦ (γ s).a) t), abs_nonneg (deriv (fun s ↦ (γ s).b) t),
    sq_abs (deriv (fun s ↦ (γ s).a) t), sq_abs (deriv (fun s ↦ (γ s).b) t)]

private theorem ac_of_hasDerivAt_continuous {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hc : Continuous f') :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hc.continuousOn
  let K : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hlip : LipschitzOnWith K f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; exact (hM t ht).trans (le_max_left M 0)
  exact hlip.absolutelyContinuousOnInterval

theorem isEngelHorizontalCurve_of_hasDerivAt {γ : ℝ → EngelGroup} {u₁ u₂ : ℝ → ℝ}
    {a b : ℝ} (hab : a ≤ b) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hda : ∀ t, HasDerivAt (fun s ↦ (γ s).a) (u₁ t) t)
    (hdb : ∀ t, HasDerivAt (fun s ↦ (γ s).b) (u₂ t) t)
    (hdc : ∀ t, HasDerivAt (fun s ↦ (γ s).c) ((γ t).a * u₂ t) t)
    (hdd : ∀ t, HasDerivAt (fun s ↦ (γ s).d) ((1 / 2 : ℝ) * (γ t).a ^ 2 * u₂ t) t) :
    IsEngelHorizontalCurve γ a b := by
  have hca : Continuous (fun s ↦ (γ s).a) :=
    Differentiable.continuous fun t ↦ (hda t).differentiableAt
  rw [isEngelHorizontalCurve_iff hab]
  refine ⟨ac_pi_iff.mpr fun i ↦ ?_, Eventually.of_forall fun t ↦ ?_⟩
  · fin_cases i
    · exact ac_of_hasDerivAt_continuous hab hda hu₁
    · exact ac_of_hasDerivAt_continuous hab hdb hu₂
    · exact ac_of_hasDerivAt_continuous hab hdc (hca.mul hu₂)
    · exact ac_of_hasDerivAt_continuous hab hdd ((continuous_const.mul (hca.pow 2)).mul hu₂)
  · rw [(hdb t).deriv, (hdc t).deriv, (hdd t).deriv]
    exact ⟨rfl, rfl⟩

/-- Left translation preserves Engel horizontal curves. -/
theorem isEngelHorizontalCurve_mul_left (g : EngelGroup) {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b) :
    IsEngelHorizontalCurve (fun t ↦ g * γ t) a b := by
  have hab : a ≤ b := hγ.1
  obtain ⟨hAC, hae⟩ := (isEngelHorizontalCurve_iff hab).mp hγ
  have h0 := ac_apply_of_ac hAC 0
  have h1 := ac_apply_of_ac hAC 1
  have h2 := ac_apply_of_ac hAC 2
  have h3 := ac_apply_of_ac hAC 3
  have hc_const (r : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ r) a b :=
    (LipschitzWith.const r).lipschitzOnWith.absolutelyContinuousOnInterval
  rw [isEngelHorizontalCurve_iff hab]
  refine ⟨ac_pi_iff.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact (hc_const g.a).add h0
    · exact (hc_const g.b).add h1
    · exact ((hc_const g.c).add h2).add (h1.const_mul g.a)
    · exact (((hc_const g.d).add h3).add (h2.const_mul g.a)).add
        (h1.const_mul ((1 / 2 : ℝ) * g.a ^ 2))
  · have hdiff : ∀ᵐ t ∂(volume.restrict (Icc a b)),
        ∀ i : Fin 4, DifferentiableAt ℝ (fun s ↦ (engelCoords ∘ γ) s i) t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [eventually_all.mpr fun i ↦ (ac_apply_of_ac hAC i).ae_differentiableAt]
        with t ht hmem i
      exact ht i (Icc_subset_uIcc hmem)
    filter_upwards [hae, hdiff] with t ⟨hc', hd'⟩ hdt
    have hdb : DifferentiableAt ℝ (fun s ↦ (γ s).b) t := hdt 1
    have hdc : DifferentiableAt ℝ (fun s ↦ (γ s).c) t := hdt 2
    have hdd : DifferentiableAt ℝ (fun s ↦ (γ s).d) t := hdt 3
    have hmul_b : deriv (fun s ↦ (g * γ s).b) t = deriv (fun s ↦ (γ s).b) t :=
      deriv_const_add g.b
    have hmul_c : deriv (fun s ↦ (g * γ s).c) t =
        deriv (fun s ↦ (γ s).c) t + g.a * deriv (fun s ↦ (γ s).b) t := by
      change deriv (fun s ↦ g.c + (γ s).c + g.a * (γ s).b) t = _
      exact ((hdc.hasDerivAt.const_add g.c).add (hdb.hasDerivAt.const_mul g.a)).deriv
    have hmul_d : deriv (fun s ↦ (g * γ s).d) t =
        deriv (fun s ↦ (γ s).d) t + g.a * deriv (fun s ↦ (γ s).c) t +
          (1 / 2 : ℝ) * g.a ^ 2 * deriv (fun s ↦ (γ s).b) t := by
      change deriv (fun s ↦ g.d + (γ s).d + g.a * (γ s).c + (1 / 2 : ℝ) * g.a ^ 2 * (γ s).b) t = _
      exact (((hdd.hasDerivAt.const_add g.d).add (hdc.hasDerivAt.const_mul g.a)).add
        (hdb.hasDerivAt.const_mul ((1 / 2 : ℝ) * g.a ^ 2))).deriv
    rw [hmul_b, hmul_c, hmul_d, hc', hd']
    change _ ∧ _ = (1 / 2 : ℝ) * (g.a + (γ t).a) ^ 2 * deriv (fun s ↦ (γ s).b) t
    exact ⟨by change _ = (g.a + (γ t).a) * _; ring, by ring⟩

/-- Left translation preserves `engelHorLength`. -/
@[simp]
theorem engelHorLength_mul_left (g : EngelGroup) (γ : ℝ → EngelGroup) (a b : ℝ) :
    engelHorLength (fun t ↦ g * γ t) a b = engelHorLength γ a b := by
  simp only [engelHorLength_def, EngelGroup.mul_a, EngelGroup.mul_b]
  congr 1; ext t
  rw [deriv_const_add g.a, deriv_const_add g.b]

/-- Anisotropic Carnot dilation $\delta_r(a, b, c, d) = (r a, r b, r^2 c, r^3 d)$. -/
def engelDilation (r : ℝ) (g : EngelGroup) : EngelGroup :=
  ⟨r * g.a, r * g.b, r ^ 2 * g.c, r ^ 3 * g.d⟩

@[simp, grind =] theorem engelDilation_a (r : ℝ) (g : EngelGroup) :
    (engelDilation r g).a = r * g.a := rfl
@[simp, grind =] theorem engelDilation_b (r : ℝ) (g : EngelGroup) :
    (engelDilation r g).b = r * g.b := rfl
@[simp, grind =] theorem engelDilation_c (r : ℝ) (g : EngelGroup) :
    (engelDilation r g).c = r ^ 2 * g.c := rfl
@[simp, grind =] theorem engelDilation_d (r : ℝ) (g : EngelGroup) :
    (engelDilation r g).d = r ^ 3 * g.d := rfl

@[simp, grind =] theorem engelDilation_zero (g : EngelGroup) : engelDilation 0 g = 1 := by
  ext <;> simp

@[simp, grind =] theorem engelDilation_one (g : EngelGroup) : engelDilation 1 g = g := by
  ext <;> simp

@[simp, grind =] theorem engelDilation_apply_one (r : ℝ) : engelDilation r 1 = 1 := by
  ext <;> simp

/-- `engelDilation r` is a group endomorphism of `EngelGroup` for every `r : ℝ`. -/
theorem engelDilation_mul (r : ℝ) (x y : EngelGroup) :
    engelDilation r (x * y) = engelDilation r x * engelDilation r y := by
  ext <;> simp <;> ring

/-- Composition law `engelDilation r (engelDilation s x) = engelDilation (r * s) x`. -/
theorem engelDilation_dilation (r s : ℝ) (x : EngelGroup) :
    engelDilation r (engelDilation s x) = engelDilation (r * s) x := by
  ext <;> simp <;> ring

/-- Anisotropic dilation preserves Engel horizontal curves. -/
theorem isEngelHorizontalCurve_dilation (r : ℝ) {γ : ℝ → EngelGroup} {a b : ℝ}
    (hγ : IsEngelHorizontalCurve γ a b) :
    IsEngelHorizontalCurve (fun t ↦ engelDilation r (γ t)) a b := by
  have hab : a ≤ b := hγ.1
  obtain ⟨hAC, hae⟩ := (isEngelHorizontalCurve_iff hab).mp hγ
  rw [isEngelHorizontalCurve_iff hab]
  refine ⟨ac_pi_iff.mpr fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact (ac_apply_of_ac hAC 0).const_mul r
    · exact (ac_apply_of_ac hAC 1).const_mul r
    · exact (ac_apply_of_ac hAC 2).const_mul (r ^ 2)
    · exact (ac_apply_of_ac hAC 3).const_mul (r ^ 3)
  · filter_upwards [hae] with t ⟨hc', hd'⟩
    simp only [engelDilation_a, engelDilation_b, engelDilation_c, engelDilation_d,
      deriv_const_mul_field]
    rw [hc', hd']
    exact ⟨by ring, by ring⟩

/-- Nonnegative dilation scales `engelHorLength` by `r`. -/
theorem engelHorLength_dilation {r : ℝ} (hr : 0 ≤ r) (γ : ℝ → EngelGroup) (a b : ℝ) :
    engelHorLength (fun t ↦ engelDilation r (γ t)) a b = r * engelHorLength γ a b := by
  simp only [engelHorLength_def, engelDilation_a, engelDilation_b, deriv_const_mul_field]
  have hfun : (fun t ↦ √((r * deriv (fun s ↦ (γ s).a) t) ^ 2 +
        (r * deriv (fun s ↦ (γ s).b) t) ^ 2)) =
      fun t ↦ r * √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2) := by
    ext t
    rw [show (r * deriv (fun s ↦ (γ s).a) t) ^ 2 + (r * deriv (fun s ↦ (γ s).b) t) ^ 2 =
          r ^ 2 * ((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  rw [hfun, integral_const_mul]

/-! ### 2. Reversal, Concatenation, and Explicit Reachability -/

private theorem deriv_comp_affine (f : ℝ → ℝ) (m d t : ℝ) :
    deriv (fun x ↦ f (m * x + d)) t = m * deriv f (m * t + d) := by
  by_cases hm : m = 0
  · simp [hm]
  · by_cases hf : DifferentiableAt ℝ f (m * t + d)
    · have hlin : HasDerivAt (fun x : ℝ ↦ m * x + d) m t := by
        simpa using ((hasDerivAt_id t).const_mul m).add_const d
      have hcomp : HasDerivAt (fun x : ℝ ↦ f (m * x + d)) (deriv f (m * t + d) * m) t :=
        hf.hasDerivAt.comp t hlin
      rw [hcomp.deriv, mul_comm]
    · have hg : ¬ DifferentiableAt ℝ (fun x ↦ f (m * x + d)) t := fun h ↦ hf <| by
        have hinv : DifferentiableAt ℝ (fun y : ℝ ↦ m⁻¹ * (y - d)) (m * t + d) :=
          ((differentiableAt_id.sub_const d).const_mul m⁻¹)
        have hpt : m⁻¹ * (m * t + d - d) = t := by field_simp; ring
        have hcomp := DifferentiableAt.comp (m * t + d) (hpt ▸ h) hinv
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        dsimp; congr 1; field_simp; ring
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, mul_zero]

private theorem mem_uIcc_affine_of_mem {a b m d x : ℝ} (hx : x ∈ uIcc a b) :
    m * x + d ∈ uIcc (m * a + d) (m * b + d) := by
  rw [mem_uIcc] at hx ⊢
  rcases le_total m 0 with hm | hm
  · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
  · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩

private theorem ac_comp_affine {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {a b : ℝ}
    (m d : ℝ) (hf : AbsolutelyContinuousOnInterval f (m * a + d) (m * b + d)) :
    AbsolutelyContinuousOnInterval (fun t ↦ f (m * t + d)) a b := by
  by_cases hm : m = 0
  · subst hm
    simpa using (LipschitzWith.const (f d)).lipschitzOnWith.absolutelyContinuousOnInterval
  · rw [absolutelyContinuousOnInterval_iff] at hf ⊢
    intro ε hε
    obtain ⟨δ₀, hδ₀, hB⟩ := hf ε hε
    have hm_pos : 0 < |m| := abs_pos.mpr hm
    refine ⟨δ₀ / |m|, div_pos hδ₀ hm_pos, fun ⟨n, I⟩ hdisj hsum ↦ ?_⟩
    let φ : ℝ → ℝ := fun t ↦ m * t + d
    let E' : ℕ × (ℕ → ℝ × ℝ) := (n, fun i ↦ (φ (I i).1, φ (I i).2))
    have hE'_disj : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (φ a) (φ b) := by
      refine ⟨fun i hi ↦ ⟨mem_uIcc_affine_of_mem (hdisj.1 i hi).1,
        mem_uIcc_affine_of_mem (hdisj.1 i hi).2⟩, ?_⟩
      intro i hi j hj hij
      rw [Function.onFun, Set.disjoint_left]
      intro y hyi hyj
      have hsep := Set.disjoint_left.mp (hdisj.2 hi hj hij)
      change y ∈ Ioc (min (φ (I i).1) (φ (I i).2)) (max (φ (I i).1) (φ (I i).2)) at hyi
      change y ∈ Ioc (min (φ (I j).1) (φ (I j).2)) (max (φ (I j).1) (φ (I j).2)) at hyj
      rw [mem_Ioc] at hyi hyj
      let z : ℝ := (max (min (φ (I i).1) (φ (I i).2)) (min (φ (I j).1) (φ (I j).2)) + y) / 2
      have hzi_lt : min (φ (I i).1) (φ (I i).2) < z := by
        have := hyi.1; have := hyj.1; dsimp [z]
        linarith [le_max_left (min (φ (I i).1) (φ (I i).2)) (min (φ (I j).1) (φ (I j).2))]
      have hzi_gt : z < max (φ (I i).1) (φ (I i).2) := by
        have hlt : max (min (φ (I i).1) (φ (I i).2)) (min (φ (I j).1) (φ (I j).2)) < y :=
          max_lt hyi.1 hyj.1
        dsimp [z]; linarith [hyi.2]
      have hzj_lt : min (φ (I j).1) (φ (I j).2) < z := by
        have := hyi.1; have := hyj.1; dsimp [z]
        linarith [le_max_right (min (φ (I i).1) (φ (I i).2)) (min (φ (I j).1) (φ (I j).2))]
      have hzj_gt : z < max (φ (I j).1) (φ (I j).2) := by
        have hlt : max (min (φ (I i).1) (φ (I i).2)) (min (φ (I j).1) (φ (I j).2)) < y :=
          max_lt hyi.1 hyj.1
        dsimp [z]; linarith [hyj.2]
      let t := m⁻¹ * (z - d)
      have hzt : φ t = z := by dsimp [φ, t]; field_simp; ring
      have hmem_of : ∀ {p q : ℝ}, min (φ p) (φ q) < φ t → φ t < max (φ p) (φ q) →
          t ∈ uIoc p q := fun {p q} hlt hgt ↦ by
        rw [Set.uIoc, mem_Ioc]
        rcases le_total (φ p) (φ q) with hpq | hqp
        · rw [min_eq_left hpq] at hlt; rw [max_eq_right hpq] at hgt
          rcases lt_or_gt_of_ne hm with hneg | hpos
          · dsimp [φ] at hlt hgt
            have hp : t < p := by nlinarith
            have hq : q < t := by nlinarith
            exact ⟨by rw [min_eq_right (hq.le.trans hp.le)]; exact hq,
              by rw [max_eq_left (hq.le.trans hp.le)]; exact hp.le⟩
          · dsimp [φ] at hlt hgt
            have hp : p < t := by nlinarith
            have hq : t < q := by nlinarith
            exact ⟨by rw [min_eq_left (hp.le.trans hq.le)]; exact hp,
              by rw [max_eq_right (hp.le.trans hq.le)]; exact hq.le⟩
        · rw [min_eq_right hqp] at hlt; rw [max_eq_left hqp] at hgt
          rcases lt_or_gt_of_ne hm with hneg | hpos
          · dsimp [φ] at hlt hgt
            have hq : t < q := by nlinarith
            have hp : p < t := by nlinarith
            exact ⟨by rw [min_eq_left (hp.le.trans hq.le)]; exact hp,
              by rw [max_eq_right (hp.le.trans hq.le)]; exact hq.le⟩
          · dsimp [φ] at hlt hgt
            have hq : q < t := by nlinarith
            have hp : t < p := by nlinarith
            exact ⟨by rw [min_eq_right (hq.le.trans hp.le)]; exact hq,
              by rw [max_eq_left (hq.le.trans hp.le)]; exact hp.le⟩
      exact hsep (hmem_of (hzt ▸ hzi_lt) (hzt ▸ hzi_gt))
        (hmem_of (hzt ▸ hzj_lt) (hzt ▸ hzj_gt))
    have hE'_len : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ₀ := by
      have hdist : ∀ i ∈ Finset.range n,
          dist (φ (I i).1) (φ (I i).2) = |m| * dist (I i).1 (I i).2 := fun i _ ↦ by
        simp only [φ, Real.dist_eq]
        rw [show m * (I i).1 + d - (m * (I i).2 + d) = m * ((I i).1 - (I i).2) by ring, abs_mul]
      rw [Finset.sum_congr rfl hdist, ← Finset.mul_sum]
      exact (lt_div_iff₀' hm_pos).mp hsum
    exact hB E' hE'_disj hE'_len

private theorem ae_comp_affine {P : ℝ → Prop} {m q : ℝ} (hm : m ≠ 0)
    (hP : ∀ᵐ y ∂volume, P y) : ∀ᵐ x ∂volume, P (m * x + q) := by
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ m * x + q) volume volume :=
    (measurePreserving_add_right volume q).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hm)
  exact hqmp.ae hP

private theorem isEngelHorizontalCurve_rev {γ : ℝ → EngelGroup}
    (hγ : IsEngelHorizontalCurve γ 0 1) :
    IsEngelHorizontalCurve (fun t ↦ γ (1 - t)) 0 1 := by
  obtain ⟨hAC, hae⟩ := (isEngelHorizontalCurve_iff zero_le_one).mp hγ
  rw [isEngelHorizontalCurve_iff zero_le_one]
  have hAC' : AbsolutelyContinuousOnInterval (fun t ↦ (engelCoords ∘ γ) ((-1 : ℝ) * t + 1)) 0 1 :=
    ac_comp_affine (-1) 1 (by simpa using hAC.symm)
  refine ⟨hAC'.congr fun t _ ↦ by dsimp; ring_nf, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc] at hae ⊢
  filter_upwards [ae_comp_affine (m := -1) (q := 1) (by norm_num) hae] with t ht hmem
  have hmem' : (-1 : ℝ) * t + 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  obtain ⟨hc', hd'⟩ := ht hmem'
  have hrew : ∀ f : EngelGroup → ℝ,
      (fun s ↦ f (γ (1 - s))) = fun s ↦ f (γ ((-1 : ℝ) * s + 1)) :=
    fun f ↦ funext fun s ↦ by ring_nf
  have h1t : (-1 : ℝ) * t + 1 = 1 - t := by ring
  rw [h1t] at hc' hd'
  rw [hrew EngelGroup.c, hrew EngelGroup.d, hrew EngelGroup.b,
    deriv_comp_affine (fun s ↦ (γ s).c), deriv_comp_affine (fun s ↦ (γ s).d),
    deriv_comp_affine (fun s ↦ (γ s).b), h1t, hc', hd']
  exact ⟨by ring, by ring⟩

private theorem engelHorLength_rev (γ : ℝ → EngelGroup) :
    engelHorLength (fun t ↦ γ (1 - t)) 0 1 = engelHorLength γ 0 1 := by
  rw [engelHorLength_def, engelHorLength_def, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hspeed : (fun t ↦ √((deriv (fun s ↦ (γ (1 - s)).a) t) ^ 2 +
        (deriv (fun s ↦ (γ (1 - s)).b) t) ^ 2)) =
      fun t ↦ √((deriv (fun s ↦ (γ s).a) (1 - t)) ^ 2 +
        (deriv (fun s ↦ (γ s).b) (1 - t)) ^ 2) := by
    ext t
    have ha : (fun s ↦ (γ (1 - s)).a) = fun s ↦ (γ ((-1 : ℝ) * s + 1)).a :=
      funext fun s ↦ by ring_nf
    have hb : (fun s ↦ (γ (1 - s)).b) = fun s ↦ (γ ((-1 : ℝ) * s + 1)).b :=
      funext fun s ↦ by ring_nf
    rw [ha, hb, deriv_comp_affine (fun s ↦ (γ s).a), deriv_comp_affine (fun s ↦ (γ s).b),
      show (-1 : ℝ) * t + 1 = 1 - t by ring]
    ring_nf
  rw [hspeed]
  exact (intervalIntegral.integral_comp_sub_left
    (fun t ↦ √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2)) 1).trans
    (by simp)

private theorem ac_piecewise_half {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 (1 / 2))
    (hg : AbsolutelyContinuousOnInterval g (1 / 2) 1)
    (hfg : f (1 / 2) = g (1 / 2)) :
    AbsolutelyContinuousOnInterval (fun t ↦ if t ≤ 1 / 2 then f t else g t) 0 1 := by
  let w : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then deriv f s else deriv g s
  have hw_eq1 : EqOn w (deriv f) (uIoc 0 (1 / 2)) := by
    rw [uIoc_of_le (by norm_num)]
    intro s hs; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hs.2)
  have hw_eq2 : EqOn w (deriv g) (uIoc (1 / 2) 1) := by
    rw [uIoc_of_le (by norm_num)]
    intro s hs; exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hs.1 h)
  have hw1 : IntervalIntegrable w volume 0 (1 / 2) :=
    hf.intervalIntegrable_deriv.congr hw_eq1.symm
  have hw2 : IntervalIntegrable w volume (1 / 2) 1 :=
    hg.intervalIntegrable_deriv.congr hw_eq2.symm
  have hw : IntervalIntegrable w volume 0 1 := hw1.trans hw2
  have hac_int : AbsolutelyContinuousOnInterval (fun x ↦ f 0 + ∫ s in 0..x, w s) 0 1 :=
    ((LipschitzWith.const (f 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hw.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  refine hac_int.congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  dsimp only
  split_ifs with hle
  · have hsub : uIoc 0 x ⊆ uIoc 0 (1 / 2) := by
      rw [uIoc_of_le hx.1, uIoc_of_le (by norm_num)]
      exact Ioc_subset_Ioc_right hle
    have hint : ∫ s in 0..x, w s = ∫ s in 0..x, deriv f s :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hw_eq1 (hsub hs))
    have hsub_icc : uIcc 0 x ⊆ uIcc 0 (1 / 2) := by
      rw [uIcc_of_le hx.1, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_right hle
    have hftc := (hf.mono hsub_icc).integral_deriv_eq_sub
    linarith
  · push Not at hle
    have hsub_icc : uIcc (1 / 2) x ⊆ uIcc (1 / 2) 1 := by
      rw [uIcc_of_le hle.le, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc_right hx.2
    have hw_sub2 : IntervalIntegrable w volume (1 / 2) x := hw2.mono_set hsub_icc
    rw [← intervalIntegral.integral_add_adjacent_intervals hw1 hw_sub2]
    have hi1 : ∫ s in 0..(1 / 2 : ℝ), w s = f (1 / 2) - f 0 :=
      (intervalIntegral.integral_congr_ae (ae_of_all _ hw_eq1)).trans hf.integral_deriv_eq_sub
    have hsub2 : uIoc (1 / 2) x ⊆ uIoc (1 / 2) 1 := by
      rw [uIoc_of_le hle.le, uIoc_of_le (by norm_num)]
      exact Ioc_subset_Ioc_right hx.2
    have hi2 : ∫ s in (1 / 2 : ℝ)..x, w s = g x - g (1 / 2) :=
      (intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hw_eq2 (hsub2 hs))).trans
        (hg.mono hsub_icc).integral_deriv_eq_sub
    linarith

private def engelConcat (γ₁ γ₂ : ℝ → EngelGroup) (t : ℝ) : EngelGroup :=
  if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)

private theorem isEngelHorizontalCurve_concat {γ₁ γ₂ : ℝ → EngelGroup}
    (hγ₁ : IsEngelHorizontalCurve γ₁ 0 1) (hγ₂ : IsEngelHorizontalCurve γ₂ 0 1)
    (hjoin : γ₁ 1 = γ₂ 0) :
    IsEngelHorizontalCurve (engelConcat γ₁ γ₂) 0 1 ∧
      engelHorLength (engelConcat γ₁ γ₂) 0 1 =
        engelHorLength γ₁ 0 1 + engelHorLength γ₂ 0 1 := by
  obtain ⟨hAC₁, hae₁⟩ := (isEngelHorizontalCurve_iff zero_le_one).mp hγ₁
  obtain ⟨hAC₂, hae₂⟩ := (isEngelHorizontalCurve_iff zero_le_one).mp hγ₂
  have hAC_left : ∀ i : Fin 4,
      AbsolutelyContinuousOnInterval (fun t ↦ (engelCoords (γ₁ (2 * t))) i) 0 (1 / 2) :=
    fun i ↦ by
      have h := ac_comp_affine 2 0 (a := 0) (b := 1 / 2)
        (by norm_num; exact ac_apply_of_ac hAC₁ i)
      simpa using h
  have hAC_right : ∀ i : Fin 4,
      AbsolutelyContinuousOnInterval (fun t ↦ (engelCoords (γ₂ (2 * t - 1))) i) (1 / 2) 1 :=
    fun i ↦ by
      have h := ac_comp_affine 2 (-1) (a := 1 / 2) (b := 1)
        (by norm_num; exact ac_apply_of_ac hAC₂ i)
      simpa [sub_eq_add_neg] using h
  have hAC_cat : AbsolutelyContinuousOnInterval (engelCoords ∘ engelConcat γ₁ γ₂) 0 1 := by
    refine ac_pi_iff.mpr fun i ↦ ?_
    have hpiece := ac_piecewise_half (hAC_left i) (hAC_right i)
      (by simp [hjoin])
    exact hpiece.congr fun t _ ↦ by dsimp [engelConcat]; split_ifs <;> rfl
  have hderiv_lt : ∀ f : EngelGroup → ℝ, ∀ {t : ℝ}, t < 1 / 2 →
      deriv (fun s ↦ f (engelConcat γ₁ γ₂ s)) t = 2 * deriv (fun s ↦ f (γ₁ s)) (2 * t) :=
    fun f {t} ht ↦ by
      have heq : EqOn (fun s ↦ f (engelConcat γ₁ γ₂ s)) (fun s ↦ f (γ₁ (2 * s + 0)))
          (Iio (1 / 2)) := fun s hs ↦ by
        change f (if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) = f (γ₁ (2 * s + 0))
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs.le), add_zero]
      rw [heq.deriv isOpen_Iio ht, deriv_comp_affine (fun s ↦ f (γ₁ s)) 2 0 t, add_zero]
  have hderiv_gt : ∀ f : EngelGroup → ℝ, ∀ {t : ℝ}, 1 / 2 < t →
      deriv (fun s ↦ f (engelConcat γ₁ γ₂ s)) t = 2 * deriv (fun s ↦ f (γ₂ s)) (2 * t - 1) :=
    fun f {t} ht ↦ by
      have heq : EqOn (fun s ↦ f (engelConcat γ₁ γ₂ s)) (fun s ↦ f (γ₂ (2 * s + -1)))
          (Ioi (1 / 2)) := fun s hs ↦ by
        change f (if s ≤ 1 / 2 then γ₁ (2 * s) else γ₂ (2 * s - 1)) = f (γ₂ (2 * s + -1))
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hs h), sub_eq_add_neg]
      rw [heq.deriv isOpen_Ioi ht, deriv_comp_affine (fun s ↦ f (γ₂ s)) 2 (-1) t, sub_eq_add_neg]
  have hae_ne : ∀ᵐ t ∂volume, t ≠ (1 / 2 : ℝ) := by
    rw [ae_iff]; simp [Set.ofPred_eq_eq_singleton]
  have hhor : IsEngelHorizontalCurve (engelConcat γ₁ γ₂) 0 1 := by
    rw [isEngelHorizontalCurve_iff zero_le_one]
    refine ⟨hAC_cat, ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hae₁ hae₂ ⊢
    filter_upwards [hae_ne, ae_comp_affine (m := 2) (q := 0) (by norm_num) hae₁,
      ae_comp_affine (m := 2) (q := -1) (by norm_num) hae₂] with t hne h1 h2 hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hc1, hd1⟩ := h1 ⟨by linarith [hmem.1], by linarith⟩
      simp only [add_zero] at hc1 hd1
      rw [hderiv_lt EngelGroup.c hlt, hderiv_lt EngelGroup.d hlt, hderiv_lt EngelGroup.b hlt]
      have ha_eq : (engelConcat γ₁ γ₂ t).a = (γ₁ (2 * t)).a := by
        dsimp [engelConcat]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt.le)]
      rw [ha_eq, hc1, hd1]
      exact ⟨by ring, by ring⟩
    · obtain ⟨hc2, hd2⟩ := h2 ⟨by linarith, by linarith [hmem.2]⟩
      simp only [← sub_eq_add_neg] at hc2 hd2
      rw [hderiv_gt EngelGroup.c hgt, hderiv_gt EngelGroup.d hgt, hderiv_gt EngelGroup.b hgt]
      have ha_eq : (engelConcat γ₁ γ₂ t).a = (γ₂ (2 * t - 1)).a := by
        dsimp [engelConcat]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hgt h)]
      rw [ha_eq, hc2, hd2]
      exact ⟨by ring, by ring⟩
  refine ⟨hhor, ?_⟩
  let sp := fun γ : ℝ → EngelGroup ↦ fun t : ℝ ↦
    √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2)
  have hint_cat : IntervalIntegrable (sp (engelConcat γ₁ γ₂)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (integrableOn_engelHorSpeed hhor)
  have hsub_l : uIcc (0 : ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right (by norm_num)
  have hsub_r : uIcc (1 / 2 : ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left (by norm_num)
  have hint_l : IntervalIntegrable (sp (engelConcat γ₁ γ₂)) volume 0 (1 / 2) :=
    hint_cat.mono_set hsub_l
  have hint_r : IntervalIntegrable (sp (engelConcat γ₁ γ₂)) volume (1 / 2) 1 :=
    hint_cat.mono_set hsub_r
  rw [engelHorLength_def, engelHorLength_def, engelHorLength_def,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ t in 0..1, sp (engelConcat γ₁ γ₂) t = (∫ t in 0..1, sp γ₁ t) + ∫ t in 0..1, sp γ₂ t
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
  have hl_eq : ∫ t in 0..(1 / 2 : ℝ), sp (engelConcat γ₁ γ₂) t = ∫ t in 0..1, sp γ₁ t := by
    have hcongr : ∫ t in 0..(1 / 2 : ℝ), sp (engelConcat γ₁ γ₂) t =
        ∫ t in 0..(1 / 2 : ℝ), 2 * sp γ₁ (2 * t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne] with t hne ht
      rw [uIoc_of_le (by norm_num)] at ht
      have hlt : t < 1 / 2 := lt_of_le_of_ne ht.2 hne
      dsimp only [sp]
      rw [hderiv_lt EngelGroup.a hlt, hderiv_lt EngelGroup.b hlt,
        show (2 * deriv (fun s ↦ (γ₁ s).a) (2 * t)) ^ 2 +
            (2 * deriv (fun s ↦ (γ₁ s).b) (2 * t)) ^ 2 =
          (2 : ℝ) ^ 2 * ((deriv (fun s ↦ (γ₁ s).a) (2 * t)) ^ 2 +
            (deriv (fun s ↦ (γ₁ s).b) (2 * t)) ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (sp γ₁) two_ne_zero]
    norm_num; ring
  have hr_eq : ∫ t in (1 / 2 : ℝ)..1, sp (engelConcat γ₁ γ₂) t = ∫ t in 0..1, sp γ₂ t := by
    have hcongr : ∫ t in (1 / 2 : ℝ)..1, sp (engelConcat γ₁ γ₂) t =
        ∫ t in (1 / 2 : ℝ)..1, 2 * sp γ₂ (2 * t - 1) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
      rw [uIoc_of_le (by norm_num)] at ht
      dsimp only [sp]
      rw [hderiv_gt EngelGroup.a ht.1, hderiv_gt EngelGroup.b ht.1,
        show (2 * deriv (fun s ↦ (γ₂ s).a) (2 * t - 1)) ^ 2 +
            (2 * deriv (fun s ↦ (γ₂ s).b) (2 * t - 1)) ^ 2 =
          (2 : ℝ) ^ 2 * ((deriv (fun s ↦ (γ₂ s).a) (2 * t - 1)) ^ 2 +
            (deriv (fun s ↦ (γ₂ s).b) (2 * t - 1)) ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub (sp γ₂) two_ne_zero 1]
    norm_num; ring
  rw [hl_eq, hr_eq]

private theorem exists_engelHorizontalCurve_mul {g₁ g₂ : EngelGroup} {B₁ B₂ : ℝ}
    (h₁ : ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = g₁ ∧ engelHorLength γ 0 1 ≤ B₁)
    (h₂ : ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = g₂ ∧ engelHorLength γ 0 1 ≤ B₂) :
    ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = g₁ * g₂ ∧ engelHorLength γ 0 1 ≤ B₁ + B₂ := by
  obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁1, hL₁⟩ := h₁
  obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂1, hL₂⟩ := h₂
  let γ₂' : ℝ → EngelGroup := fun t ↦ g₁ * γ₂ t
  have hγ₂'_hor : IsEngelHorizontalCurve γ₂' 0 1 := isEngelHorizontalCurve_mul_left g₁ hγ₂
  have hjoin : γ₁ 1 = γ₂' 0 := by simp [γ₂', hγ₁1, hγ₂0]
  obtain ⟨hcat, hlen⟩ := isEngelHorizontalCurve_concat hγ₁ hγ₂'_hor hjoin
  refine ⟨engelConcat γ₁ γ₂', hcat, ?_, ?_, ?_⟩
  · dsimp [engelConcat]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by norm_num)), mul_zero,
      hγ₁0]
  · dsimp [engelConcat]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith)]; norm_num
    simp [γ₂', hγ₂1]
  · rw [hlen, engelHorLength_mul_left]; linarith

private theorem exists_engelHorizontalCurve_inv {g : EngelGroup} {B : ℝ}
    (hg : ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = g ∧ engelHorLength γ 0 1 ≤ B) :
    ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = g⁻¹ ∧ engelHorLength γ 0 1 ≤ B := by
  obtain ⟨γ, hγ, h0, h1, hL⟩ := hg
  refine ⟨fun t ↦ g⁻¹ * γ (1 - t), isEngelHorizontalCurve_mul_left g⁻¹
    (isEngelHorizontalCurve_rev hγ), by simp [h1], by simp [h0], ?_⟩
  rw [engelHorLength_mul_left, engelHorLength_rev]; exact hL

private theorem exists_engelHorizontalCurve_step1 (s : ℝ) :
    ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = ⟨s, 0, 0, 0⟩ ∧
        engelHorLength γ 0 1 ≤ |s| := by
  let γ : ℝ → EngelGroup := fun t ↦ ⟨t * s, 0, 0, 0⟩
  have hda : ∀ t, HasDerivAt (fun τ ↦ (γ τ).a) s t :=
    fun t ↦ by simpa using (hasDerivAt_id t).mul_const s
  have hdb : ∀ t, HasDerivAt (fun τ ↦ (γ τ).b) 0 t := fun t ↦ hasDerivAt_const t 0
  have hhor : IsEngelHorizontalCurve γ 0 1 := isEngelHorizontalCurve_of_hasDerivAt zero_le_one
    continuous_const continuous_const hda hdb
    (fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ))
    (fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ))
  refine ⟨γ, hhor, by ext <;> simp [γ], by ext <;> simp [γ], ?_⟩
  have hlen : engelHorLength γ 0 1 = |s| := by
    rw [engelHorLength_def]
    have hsp : (fun t ↦ √((deriv (fun τ ↦ (γ τ).a) t) ^ 2 + (deriv (fun τ ↦ (γ τ).b) t) ^ 2)) =
        fun _ ↦ |s| := by
      ext t; rw [(hda t).deriv, (hdb t).deriv]; simp [Real.sqrt_sq_eq_abs]
    rw [hsp, setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul]
  exact hlen.le

private theorem exists_engelHorizontalCurve_step2 (s : ℝ) :
    ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = ⟨0, s, 0, 0⟩ ∧
        engelHorLength γ 0 1 ≤ |s| := by
  let γ : ℝ → EngelGroup := fun t ↦ ⟨0, t * s, 0, 0⟩
  have hda : ∀ t, HasDerivAt (fun τ ↦ (γ τ).a) 0 t := fun t ↦ hasDerivAt_const t 0
  have hdb : ∀ t, HasDerivAt (fun τ ↦ (γ τ).b) s t :=
    fun t ↦ by simpa using (hasDerivAt_id t).mul_const s
  have hhor : IsEngelHorizontalCurve γ 0 1 := isEngelHorizontalCurve_of_hasDerivAt zero_le_one
    continuous_const continuous_const hda hdb
    (fun t ↦ by simpa [γ] using hasDerivAt_const t (0 : ℝ))
    (fun t ↦ by simpa [γ] using hasDerivAt_const t (0 : ℝ))
  refine ⟨γ, hhor, by ext <;> simp [γ], by ext <;> simp [γ], ?_⟩
  have hlen : engelHorLength γ 0 1 = |s| := by
    rw [engelHorLength_def]
    have hsp : (fun t ↦ √((deriv (fun τ ↦ (γ τ).a) t) ^ 2 + (deriv (fun τ ↦ (γ τ).b) t) ^ 2)) =
        fun _ ↦ |s| := by
      ext t; rw [(hda t).deriv, (hdb t).deriv]; simp [Real.sqrt_sq_eq_abs]
    rw [hsp, setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul]
  exact hlen.le

private theorem exists_engelHorizontalCurve_comm12 (s t : ℝ) :
    ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧
        γ 1 = ⟨0, 0, s * t, (1 / 2 : ℝ) * s ^ 2 * t⟩ ∧
        engelHorLength γ 0 1 ≤ 2 * (|s| + |t|) := by
  have hprod := exists_engelHorizontalCurve_mul
    (exists_engelHorizontalCurve_mul (exists_engelHorizontalCurve_step1 s)
      (exists_engelHorizontalCurve_step2 t))
    (exists_engelHorizontalCurve_mul (exists_engelHorizontalCurve_step1 (-s))
      (exists_engelHorizontalCurve_step2 (-t)))
  obtain ⟨γ, hγ, h0, h1, hL⟩ := hprod
  have heq : (⟨s, 0, 0, 0⟩ : EngelGroup) * ⟨0, t, 0, 0⟩ *
      (⟨-s, 0, 0, 0⟩ * ⟨0, -t, 0, 0⟩) = ⟨0, 0, s * t, (1 / 2 : ℝ) * s ^ 2 * t⟩ := by
    ext <;> simp; ring
  refine ⟨γ, hγ, h0, h1.trans heq, ?_⟩
  rw [abs_neg, abs_neg] at hL
  linarith

private theorem exists_engelHorizontalCurve_comm112 (u s t : ℝ) :
    ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = ⟨0, 0, 0, u * s * t⟩ ∧
        engelHorLength γ 0 1 ≤ 2 * |u| + 4 * (|s| + |t|) := by
  have hc := exists_engelHorizontalCurve_comm12 s t
  have hprod := exists_engelHorizontalCurve_mul
    (exists_engelHorizontalCurve_mul (exists_engelHorizontalCurve_step1 u) hc)
    (exists_engelHorizontalCurve_mul (exists_engelHorizontalCurve_step1 (-u))
      (exists_engelHorizontalCurve_inv hc))
  obtain ⟨γ, hγ, h0, h1, hL⟩ := hprod
  have heq : (⟨u, 0, 0, 0⟩ : EngelGroup) * ⟨0, 0, s * t, (1 / 2 : ℝ) * s ^ 2 * t⟩ *
      (⟨-u, 0, 0, 0⟩ * (⟨0, 0, s * t, (1 / 2 : ℝ) * s ^ 2 * t⟩)⁻¹) =
      ⟨0, 0, 0, u * s * t⟩ := by
    ext <;> simp; ring
  refine ⟨γ, hγ, h0, h1.trans heq, ?_⟩
  rw [abs_neg] at hL
  linarith

/-- Explicit continuous Carnot upper-bound gauge on `EngelGroup` vanishing at `1`. -/
def engelUpperBoundFun (g : EngelGroup) : ℝ :=
  let c' := g.c - g.a * g.b
  let s := √|c'|
  let t := if 0 ≤ c' then √|c'| else -√|c'|
  let d₁ := (1 / 2 : ℝ) * g.a ^ 2 * g.b + (1 / 2 : ℝ) * s ^ 2 * t + g.a * c'
  let d'' := g.d - d₁
  |g.a| + |g.b| + 4 * √|c'| + 10 * |d''| ^ (1 / 3 : ℝ)

theorem engelUpperBoundFun_def (g : EngelGroup) :
    engelUpperBoundFun g =
      let c' := g.c - g.a * g.b
      let s := √|c'|
      let t := if 0 ≤ c' then √|c'| else -√|c'|
      let d₁ := (1 / 2 : ℝ) * g.a ^ 2 * g.b + (1 / 2 : ℝ) * s ^ 2 * t + g.a * c'
      let d'' := g.d - d₁
      |g.a| + |g.b| + 4 * √|c'| + 10 * |d''| ^ (1 / 3 : ℝ) := rfl

/-- Every `g : EngelGroup` is reached from `1` by a horizontal curve of length at most
`engelUpperBoundFun g`. -/
theorem exists_engelHorizontalCurve_from_one_le (g : EngelGroup) :
    ∃ γ : ℝ → EngelGroup,
      IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = g ∧
        engelHorLength γ 0 1 ≤ engelUpperBoundFun g := by
  let c' := g.c - g.a * g.b
  let s := √|c'|
  let t := if 0 ≤ c' then √|c'| else -√|c'|
  have hst : s * t = c' := by
    dsimp [s, t]
    split_ifs with hc0
    · rw [← sq, Real.sq_sqrt (abs_nonneg c'), abs_of_nonneg hc0]
    · push Not at hc0
      rw [mul_neg, ← sq, Real.sq_sqrt (abs_nonneg c'), abs_of_neg hc0, neg_neg]
  have habs_t : |t| = √|c'| := by
    dsimp [t]; split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  let d₁ := (1 / 2 : ℝ) * g.a ^ 2 * g.b + (1 / 2 : ℝ) * s ^ 2 * t + g.a * c'
  let d'' := g.d - d₁
  let r := |d''| ^ (1 / 3 : ℝ)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (abs_nonneg d'') _
  have hr3 : r ^ 3 = |d''| := by
    dsimp [r]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (abs_nonneg d'')]
    norm_num
  let u := if 0 ≤ d'' then r else -r
  have hur : u * r * r = d'' := by
    dsimp [u]
    split_ifs with hd0
    · rw [show r * r * r = r ^ 3 by ring, hr3, abs_of_nonneg hd0]
    · push Not at hd0
      rw [show -r * r * r = -(r ^ 3) by ring, hr3, abs_of_neg hd0, neg_neg]
  have habs_u : |u| = r := by dsimp [u]; split_ifs <;> simp [abs_of_nonneg hr_nonneg]
  have h12 := exists_engelHorizontalCurve_mul
    (exists_engelHorizontalCurve_step1 g.a) (exists_engelHorizontalCurve_step2 g.b)
  have h123 := exists_engelHorizontalCurve_mul h12 (exists_engelHorizontalCurve_comm12 s t)
  have hfull := exists_engelHorizontalCurve_mul h123
    (exists_engelHorizontalCurve_comm112 u r r)
  obtain ⟨γ, hγ, h0, h1, hL⟩ := hfull
  have htarget : (⟨g.a, 0, 0, 0⟩ : EngelGroup) * ⟨0, g.b, 0, 0⟩ *
      ⟨0, 0, s * t, (1 / 2 : ℝ) * s ^ 2 * t⟩ * ⟨0, 0, 0, u * r * r⟩ = g := by
    rw [hst, hur]
    ext <;> simp [c', d'', d₁]
  refine ⟨γ, hγ, h0, h1.trans htarget, ?_⟩
  have habs_s : |s| = √|c'| := abs_of_nonneg (Real.sqrt_nonneg _)
  have habs_r : |r| = r := abs_of_nonneg hr_nonneg
  rw [habs_s, habs_t, habs_u, habs_r] at hL
  dsimp only [engelUpperBoundFun, c', s, t, d₁, d'']
  change engelHorLength γ 0 1 ≤ |g.a| + |g.b| + 4 * √|c'| + 10 * r
  linarith

/-- **Chow--Rashevskii horizontal reachability** on `EngelGroup`: every `g : EngelGroup` can be
joined from `1` on `[0, 1]` by an explicit absolutely continuous horizontal curve. -/
theorem exists_engelHorizontalCurve_from_one (g : EngelGroup) :
    ∃ γ : ℝ → EngelGroup, IsEngelHorizontalCurve γ 0 1 ∧ γ 0 = 1 ∧ γ 1 = g := by
  obtain ⟨γ, hγ, h0, h1, -⟩ := exists_engelHorizontalCurve_from_one_le g
  exact ⟨γ, hγ, h0, h1⟩

private theorem nonempty_engelLengthSet (x y : EngelGroup) : (engelLengthSet x y).Nonempty := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_engelHorizontalCurve_from_one (x⁻¹ * y)
  exact ⟨engelHorLength (fun t ↦ x * γ t) 0 1, fun t ↦ x * γ t,
    isEngelHorizontalCurve_mul_left x hγ, by simp [h0], by simp [h1], rfl⟩

/-- Any horizontal curve joining `x` to `y` on `[0, 1]` upper-bounds `engelCCDist x y`. -/
theorem engelCCDist_le_horLength {γ : ℝ → EngelGroup}
    (hγ : IsEngelHorizontalCurve γ 0 1) {x y : EngelGroup} (h0 : γ 0 = x) (h1 : γ 1 = y) :
    engelCCDist x y ≤ engelHorLength γ 0 1 :=
  csInf_le (bddBelow_engelLengthSet x y) ⟨γ, hγ, h0, h1, rfl⟩

/-! ### 3. Ball--Box Coordinate Bounds and Carnot--Carathéodory Metric Axioms -/

/-- **Anisotropic lower bound** along any horizontal curve from `1` to `g = γ 1` on `[0, 1]`:
`√(g.a² + g.b²) ≤ L`, `|g.c| ≤ L²`, and `|g.d| ≤ (1 / 2) L³`, where `L = engelHorLength γ 0 1`. -/
theorem engel_box_le_horLength {γ : ℝ → EngelGroup}
    (hγ : IsEngelHorizontalCurve γ 0 1) (h0 : γ 0 = 1) :
    let g := γ 1
    let L := engelHorLength γ 0 1
    √(g.a ^ 2 + g.b ^ 2) ≤ L ∧ |g.c| ≤ L ^ 2 ∧ |g.d| ≤ (1 / 2 : ℝ) * L ^ 3 := by
  intro g L
  obtain ⟨hAC, hae⟩ := (isEngelHorizontalCurve_iff zero_le_one).mp hγ
  have hAC_a := ac_apply_of_ac hAC 0
  have hAC_b := ac_apply_of_ac hAC 1
  have hAC_c := ac_apply_of_ac hAC 2
  have hAC_d := ac_apply_of_ac hAC 3
  let sp : ℝ → ℝ := fun t ↦
    √((deriv (fun s ↦ (γ s).a) t) ^ 2 + (deriv (fun s ↦ (γ s).b) t) ^ 2)
  have hsp_int : IntegrableOn sp (Icc 0 1) volume := integrableOn_engelHorSpeed hγ
  have habs_a_le_sp : ∀ t, |deriv (fun s ↦ (γ s).a) t| ≤ sp t := fun t ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv (fun s ↦ (γ s).b) t)])
  have habs_b_le_sp : ∀ t, |deriv (fun s ↦ (γ s).b) t| ≤ sp t := fun t ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv (fun s ↦ (γ s).a) t)])
  have ha_le_L : ∀ x ∈ Icc (0 : ℝ) 1, |(γ x).a| ≤ L := fun x hx ↦ by
    have hsub_icc : uIcc 0 x ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hx.2
    have hftc := (hAC_a.mono hsub_icc).integral_deriv_eq_sub
    change ∫ s in 0..x, deriv (fun τ ↦ (γ τ).a) s = (γ x).a - (γ 0).a at hftc
    rw [h0, EngelGroup.one_a, sub_zero, intervalIntegral.integral_of_le hx.1] at hftc
    have hint_sub : IntegrableOn (deriv (fun τ ↦ (γ τ).a)) (Ioc 0 x) volume :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
        hAC_a.intervalIntegrable_deriv).mono_set (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc_right hx.2))
    calc |(γ x).a|
      _ = |∫ s in Ioc 0 x, deriv (fun τ ↦ (γ τ).a) s| := by rw [hftc]
      _ ≤ ∫ s in Ioc 0 x, |deriv (fun τ ↦ (γ τ).a) s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioc 0 x, sp s :=
          integral_mono_ae hint_sub.abs (hsp_int.mono_set (Ioc_subset_Icc_self.trans
            (Icc_subset_Icc_right hx.2))) (ae_of_all _ habs_a_le_sp)
      _ ≤ ∫ s in Icc 0 1, sp s :=
          setIntegral_mono_set hsp_int (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
            (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)))
      _ = L := rfl
  have h1 : √(g.a ^ 2 + g.b ^ 2) ≤ L := by
    let r := √(g.a ^ 2 + g.b ^ 2)
    by_cases hr : r = 0
    · change r ≤ L; rw [hr]; exact engelHorLength_nonneg γ 0 1
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      let u₀ := g.a / r; let u₁ := g.b / r
      have hu_norm : u₀ ^ 2 + u₁ ^ 2 = 1 := by
        dsimp [u₀, u₁, r]
        rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity),
          div_self (ne_of_gt (Real.sqrt_pos.mp hr_pos))]
      let φ : ℝ → ℝ := fun s ↦ u₀ * (γ s).a + u₁ * (γ s).b
      have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 :=
        (hAC_a.const_mul u₀).add (hAC_b.const_mul u₁)
      have hφ_ftc := hφ_ac.integral_deriv_eq_sub
      have hφ0 : φ 0 = 0 := by simp [φ, h0]
      have hφ1 : φ 1 = r := by
        dsimp [φ, u₀, u₁, g, r]
        field_simp [hr]
        rw [div_eq_iff hr, ← sq, Real.sq_sqrt (by positivity)]
      rw [hφ0, hφ1, sub_zero, intervalIntegral.integral_of_le zero_le_one,
        ← integral_Icc_eq_integral_Ioc] at hφ_ftc
      have hae_φ : ∀ᵐ t ∂(volume.restrict (Icc 0 1)), deriv φ t ≤ sp t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hAC_a.ae_differentiableAt, hAC_b.ae_differentiableAt] with t hda hdb ht
        have huIcc : t ∈ uIcc 0 1 := Icc_subset_uIcc ht
        have hdφ : deriv φ t =
            u₀ * deriv (fun s ↦ (γ s).a) t + u₁ * deriv (fun s ↦ (γ s).b) t :=
          (((hda huIcc).hasDerivAt.const_mul u₀).add ((hdb huIcc).hasDerivAt.const_mul u₁)).deriv
        rw [hdφ]
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (u₀ * deriv (fun s ↦ (γ s).b) t - u₁ * deriv (fun s ↦ (γ s).a) t),
          hu_norm]
      have hφ'_int : IntegrableOn (deriv φ) (Icc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
          hφ_ac.intervalIntegrable_deriv
      change r ≤ L
      rw [← hφ_ftc]
      exact integral_mono_ae hφ'_int hsp_int hae_φ
  have h2 : |g.c| ≤ L ^ 2 := by
    have hftc := hAC_c.integral_deriv_eq_sub
    change ∫ t in 0..1, deriv (fun s ↦ (γ s).c) t = g.c - (γ 0).c at hftc
    rw [h0, EngelGroup.one_c, sub_zero, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at hftc
    have hc'_int : IntegrableOn (deriv (fun s ↦ (γ s).c)) (Icc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hAC_c.intervalIntegrable_deriv
    have hae_c : ∀ᵐ t ∂(volume.restrict (Icc 0 1)),
        |deriv (fun s ↦ (γ s).c) t| ≤ L * sp t := by
      filter_upwards [hae, self_mem_ae_restrict measurableSet_Icc] with t ⟨hc', _⟩ ht
      rw [hc', abs_mul]
      exact mul_le_mul (ha_le_L t ht) (habs_b_le_sp t) (abs_nonneg _)
        (engelHorLength_nonneg γ 0 1)
    calc |g.c|
      _ = |∫ t in Icc 0 1, deriv (fun s ↦ (γ s).c) t| := by rw [hftc]
      _ ≤ ∫ t in Icc 0 1, |deriv (fun s ↦ (γ s).c) t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Icc 0 1, L * sp t := integral_mono_ae hc'_int.abs (hsp_int.const_mul L) hae_c
      _ = L ^ 2 := by rw [integral_const_mul, sq]; rfl
  have h3 : |g.d| ≤ (1 / 2 : ℝ) * L ^ 3 := by
    have hftc := hAC_d.integral_deriv_eq_sub
    change ∫ t in 0..1, deriv (fun s ↦ (γ s).d) t = g.d - (γ 0).d at hftc
    rw [h0, EngelGroup.one_d, sub_zero, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc] at hftc
    have hd'_int : IntegrableOn (deriv (fun s ↦ (γ s).d)) (Icc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hAC_d.intervalIntegrable_deriv
    have hae_d : ∀ᵐ t ∂(volume.restrict (Icc 0 1)),
        |deriv (fun s ↦ (γ s).d) t| ≤ ((1 / 2 : ℝ) * L ^ 2) * sp t := by
      filter_upwards [hae, self_mem_ae_restrict measurableSet_Icc] with t ⟨_, hd'⟩ ht
      rw [hd', abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg _)]
      have hsq : (γ t).a ^ 2 ≤ L ^ 2 := by
        rw [← sq_abs ((γ t).a)]
        exact pow_le_pow_left₀ (abs_nonneg _) (ha_le_L t ht) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) (habs_b_le_sp t)
        (abs_nonneg _) (by positivity)
    calc |g.d|
      _ = |∫ t in Icc 0 1, deriv (fun s ↦ (γ s).d) t| := by rw [hftc]
      _ ≤ ∫ t in Icc 0 1, |deriv (fun s ↦ (γ s).d) t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Icc 0 1, ((1 / 2 : ℝ) * L ^ 2) * sp t :=
          integral_mono_ae hd'_int.abs (hsp_int.const_mul _) hae_d
      _ = (1 / 2 : ℝ) * L ^ 3 := by rw [integral_const_mul]; change (1 / 2) * L ^ 2 * L = _; ring
  exact ⟨h1, h2, h3⟩

/-- Anisotropic coordinate lower bounds in terms of `engelCCDist 1 g`. -/
theorem engel_box_le_ccDist (g : EngelGroup) :
    √(g.a ^ 2 + g.b ^ 2) ≤ engelCCDist 1 g ∧
      |g.c| ≤ engelCCDist 1 g ^ 2 ∧
      |g.d| ≤ (1 / 2 : ℝ) * engelCCDist 1 g ^ 3 := by
  have hne := nonempty_engelLengthSet 1 g
  have h1 : √(g.a ^ 2 + g.b ^ 2) ≤ engelCCDist 1 g :=
    le_csInf hne fun L ⟨γ, hγ, h0, h1', hL⟩ ↦ hL ▸ h1' ▸ (engel_box_le_horLength hγ h0).1
  have h2_sqrt : √|g.c| ≤ engelCCDist 1 g :=
    le_csInf hne fun L ⟨γ, hγ, h0, h1', hL⟩ ↦ by
      have hc := h1' ▸ (engel_box_le_horLength hγ h0).2.1
      rw [hL]
      exact Real.sqrt_le_iff.mpr ⟨engelHorLength_nonneg γ 0 1, hc⟩
  have h2 : |g.c| ≤ engelCCDist 1 g ^ 2 := by
    rw [← Real.sq_sqrt (abs_nonneg g.c)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2_sqrt 2
  have h3_cbrt : (2 * |g.d|) ^ (1 / 3 : ℝ) ≤ engelCCDist 1 g :=
    le_csInf hne fun L ⟨γ, hγ, h0, h1', hL⟩ ↦ by
      have hd := h1' ▸ (engel_box_le_horLength hγ h0).2.2
      have hL0 := engelHorLength_nonneg γ 0 1
      rw [hL]
      calc (2 * |g.d|) ^ (1 / 3 : ℝ)
        _ ≤ (engelHorLength γ 0 1 ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
        _ = engelHorLength γ 0 1 := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hL0]; norm_num
  have h3 : |g.d| ≤ (1 / 2 : ℝ) * engelCCDist 1 g ^ 3 := by
    have hnn : 0 ≤ engelCCDist 1 g := (Real.sqrt_nonneg _).trans h1
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) h3_cbrt 3
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    linarith
  exact ⟨h1, h2, h3⟩

/-- Left-invariance of `engelCCDist`. -/
theorem engelCCDist_mul_left (g x y : EngelGroup) :
    engelCCDist (g * x) (g * y) = engelCCDist x y := by
  have hset : engelLengthSet (g * x) (g * y) = engelLengthSet x y := by
    ext L; constructor
    · rintro ⟨γ, hγ, h0, h1, rfl⟩
      refine ⟨fun t ↦ g⁻¹ * γ t, isEngelHorizontalCurve_mul_left g⁻¹ hγ,
        by simp [h0], by simp [h1], ?_⟩
      rw [engelHorLength_mul_left]
    · rintro ⟨γ, hγ, h0, h1, rfl⟩
      refine ⟨fun t ↦ g * γ t, isEngelHorizontalCurve_mul_left g hγ,
        by simp [h0], by simp [h1], ?_⟩
      rw [engelHorLength_mul_left]
  exact congrArg sInf hset

/-- Nonnegativity of `engelCCDist`. -/
theorem engelCCDist_nonneg (x y : EngelGroup) : 0 ≤ engelCCDist x y :=
  le_csInf (nonempty_engelLengthSet x y) fun _ ⟨γ, _, _, _, hL⟩ ↦ hL ▸ engelHorLength_nonneg γ 0 1

/-- Self-distance vanishes: `engelCCDist x x = 0`. -/
@[simp, grind =]
theorem engelCCDist_self (x : EngelGroup) : engelCCDist x x = 0 := by
  refine le_antisymm ?_ (engelCCDist_nonneg x x)
  have h0 : (0 : ℝ) ∈ engelLengthSet x x := by
    let γ : ℝ → EngelGroup := fun _ ↦ x
    have hhor : IsEngelHorizontalCurve γ 0 1 := isEngelHorizontalCurve_of_hasDerivAt zero_le_one
      continuous_const continuous_const
      (fun t ↦ hasDerivAt_const t x.a) (fun t ↦ hasDerivAt_const t x.b)
      (fun t ↦ by simpa using hasDerivAt_const t x.c)
      (fun t ↦ by simpa using hasDerivAt_const t x.d)
    refine ⟨γ, hhor, rfl, rfl, ?_⟩
    simp [engelHorLength_def, γ]
  exact csInf_le (bddBelow_engelLengthSet x x) h0

/-- Symmetry of `engelCCDist`. -/
theorem engelCCDist_comm (x y : EngelGroup) : engelCCDist x y = engelCCDist y x := by
  have hset : engelLengthSet x y = engelLengthSet y x := by
    ext L; constructor <;> (
      rintro ⟨γ, hγ, h0, h1, rfl⟩
      exact ⟨fun t ↦ γ (1 - t), isEngelHorizontalCurve_rev hγ,
        by simpa using h1, by simpa using h0, (engelHorLength_rev γ).symm⟩)
  exact congrArg sInf hset

/-- Triangle inequality for `engelCCDist`. -/
theorem engelCCDist_triangle (x y z : EngelGroup) :
    engelCCDist x z ≤ engelCCDist x y + engelCCDist y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨L₁, ⟨γ₁, hγ₁, hγ₁0, hγ₁1, rfl⟩, hlt₁⟩ :=
    exists_lt_of_csInf_lt (nonempty_engelLengthSet x y) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨L₂, ⟨γ₂, hγ₂, hγ₂0, hγ₂1, rfl⟩, hlt₂⟩ :=
    exists_lt_of_csInf_lt (nonempty_engelLengthSet y z) (lt_add_of_pos_right _ (half_pos hε))
  obtain ⟨hcat, hlen⟩ := isEngelHorizontalCurve_concat hγ₁ hγ₂ (hγ₁1.trans hγ₂0.symm)
  have hmem : engelHorLength (engelConcat γ₁ γ₂) 0 1 ∈ engelLengthSet x z := by
    refine ⟨engelConcat γ₁ γ₂, hcat, ?_, ?_, rfl⟩
    · dsimp [engelConcat]
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by norm_num)), mul_zero, hγ₁0]
    · dsimp [engelConcat]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith)]; norm_num; exact hγ₂1
  have hle := csInf_le (bddBelow_engelLengthSet x z) hmem
  rw [hlen] at hle
  change engelCCDist x z ≤ engelCCDist x y + engelCCDist y z + ε
  change engelHorLength γ₁ 0 1 < engelCCDist x y + ε / 2 at hlt₁
  change engelHorLength γ₂ 0 1 < engelCCDist y z + ε / 2 at hlt₂
  change engelCCDist x z ≤ engelHorLength γ₁ 0 1 + engelHorLength γ₂ 0 1 at hle
  linarith

/-- Nonnegative dilation homogeneity of `engelCCDist`. -/
theorem engelCCDist_dilation {r : ℝ} (hr : 0 ≤ r) (x y : EngelGroup) :
    engelCCDist (engelDilation r x) (engelDilation r y) = r * engelCCDist x y := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨L, ⟨γ, hγ, h0, h1, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (nonempty_engelLengthSet x y)
          (lt_add_of_pos_right _ (div_pos hε hpos))
      have hmem : engelHorLength (fun t ↦ engelDilation r (γ t)) 0 1 ∈
          engelLengthSet (engelDilation r x) (engelDilation r y) :=
        ⟨fun t ↦ engelDilation r (γ t), isEngelHorizontalCurve_dilation r hγ,
          h0 ▸ rfl, h1 ▸ rfl, rfl⟩
      have hle := csInf_le (bddBelow_engelLengthSet _ _) hmem
      rw [engelHorLength_dilation hpos.le] at hle
      have hmul := mul_lt_mul_of_pos_left hlt hpos
      rw [mul_add, mul_div_cancel₀ ε hpos.ne'] at hmul
      change engelCCDist (engelDilation r x) (engelDilation r y) ≤ r * engelCCDist x y + ε
      change engelHorLength γ 0 1 < engelCCDist x y + ε / r at hlt
      change r * engelHorLength γ 0 1 < r * engelCCDist x y + ε at hmul
      change engelCCDist (engelDilation r x) (engelDilation r y) ≤ r * engelHorLength γ 0 1 at hle
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨L, ⟨γ, hγ, h0, h1, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (nonempty_engelLengthSet (engelDilation r x) (engelDilation r y))
          (lt_add_of_pos_right _ hε)
      have hmem : engelHorLength (fun t ↦ engelDilation r⁻¹ (γ t)) 0 1 ∈ engelLengthSet x y := by
        refine ⟨fun t ↦ engelDilation r⁻¹ (γ t), isEngelHorizontalCurve_dilation r⁻¹ hγ, ?_, ?_,
          rfl⟩
        · dsimp only; rw [h0, engelDilation_dilation, inv_mul_cancel₀ hpos.ne', engelDilation_one]
        · dsimp only; rw [h1, engelDilation_dilation, inv_mul_cancel₀ hpos.ne', engelDilation_one]
      have hle := csInf_le (bddBelow_engelLengthSet x y) hmem
      rw [engelHorLength_dilation (inv_pos.mpr hpos).le] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      change r * engelCCDist x y ≤ engelCCDist (engelDilation r x) (engelDilation r y) + ε
      change engelHorLength γ 0 1 < engelCCDist (engelDilation r x) (engelDilation r y) + ε at hlt
      change r * engelCCDist x y ≤ engelHorLength γ 0 1 at hmul
      linarith

/-- Separation of points by `engelCCDist`. -/
theorem eq_of_engelCCDist_eq_zero {x y : EngelGroup} (h : engelCCDist x y = 0) : x = y := by
  have h1 : engelCCDist 1 (x⁻¹ * y) = 0 := by
    rw [← engelCCDist_mul_left x 1 (x⁻¹ * y), mul_one, mul_inv_cancel_left, h]
  obtain ⟨hab, hc, hd⟩ := engel_box_le_ccDist (x⁻¹ * y)
  rw [h1] at hab hc hd
  have hsq0 : (x⁻¹ * y).a ^ 2 + (x⁻¹ * y).b ^ 2 ≤ 0 :=
    (Real.sqrt_le_iff.mp hab).2.trans (by norm_num)
  have ha0 : (x⁻¹ * y).a = 0 := by nlinarith [sq_nonneg (x⁻¹ * y).a, sq_nonneg (x⁻¹ * y).b]
  have hb0 : (x⁻¹ * y).b = 0 := by nlinarith [sq_nonneg (x⁻¹ * y).a, sq_nonneg (x⁻¹ * y).b]
  have hc0 : (x⁻¹ * y).c = 0 := abs_nonpos_iff.mp (by simpa using hc)
  have hd0 : (x⁻¹ * y).d = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (x⁻¹ * y).d])
  have hone : x⁻¹ * y = 1 := by ext <;> simp [ha0, hb0, hc0, hd0]
  exact (eq_inv_mul_iff_mul_eq.mp hone.symm ▸ mul_one x).symm

end Papers.arxiv_2505_14678
