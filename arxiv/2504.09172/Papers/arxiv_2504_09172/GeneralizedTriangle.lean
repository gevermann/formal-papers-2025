module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwen Xiong, Xu Xu, "Generalized circle
   patterns on surfaces with cusps", arXiv:2504.09172 (v1), https://arxiv.org/abs/2504.09172.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Papers.arxiv_2504_09172.CuspCircleTriangle
public import Papers.arxiv_2504_09172.Defs
public import Papers.arxiv_2504_09172.HorocycleTriangle

/-!
# Generalized Hyperbolic Triangles of All Nine Types `(ε, ε, δ)`

Unified single-triangle hyperbolic trigonometry, generalized conformal coordinate diffeomorphisms,
admissible domains, cosine and sine laws, and hyper-ideal domain witnesses for all nine generalized
hyperbolic triangle types `(ε, ε, δ) ∈ {-1, 0, 1}³` of Guo–Luo and Xiong–Xu.

## Main declarations

- `GeneralizedCirclePattern.genUInterval`, `GeneralizedCirclePattern.genUOfRadius`,
  `GeneralizedCirclePattern.genRadiusOfU`, `GeneralizedCirclePattern.genUVecOfRadius`,
  `GeneralizedCirclePattern.genRadiusVecOfU`: conformal coordinate intervals and smooth mutual
  inverses between `radiusInterval (ε * δ)` and `genUInterval (ε * δ)` with derivative bridge to
  `genRadiusFlowFactor`.
- `GeneralizedCirclePattern.arccoth`: inverse hyperbolic cotangent on `(1, +∞)` for hyper-ideal
  generalized angles (`ε = -1`).
- `GeneralizedCirclePattern.genTriAdmissibleU`, `GeneralizedCirclePattern.genTriAdmissibleR`,
  `GeneralizedCirclePattern.genTriCoshLenU`, `GeneralizedCirclePattern.genTriCoshLen`,
  `GeneralizedCirclePattern.genTriLen`, `GeneralizedCirclePattern.genTriBetaLeftU`,
  `GeneralizedCirclePattern.genTriBetaRightU`, `GeneralizedCirclePattern.genTriBetaLeft`,
  `GeneralizedCirclePattern.genTriBetaRight`: unified admissible domains, openness, convexity,
  edge lengths, generalized angles, and cosine/sine laws for all nine types `(ε, ε, δ)`.
- `GeneralizedCirclePattern.zero_zero_notMem_genTriAdmissibleR_neg_one_zero_one`,
  `GeneralizedCirclePattern.two_two_mem_genTriAdmissibleR_neg_one_zero_one`: compiling hyper-ideal
  (`ε = -1`) counterexample and witness showing `genTriAdmissibleR (-1) 0 1` is a proper nonempty
  subset of `radiusInterval 0 ×ˢ radiusInterval 0`.

## Source correspondence

Corresponds to `20250412.tex`, Section 1 (lines 95–155,
`\label{Thm: GL}`), together with Sections 2 and 4 compatibility for `(1, 1, 0)` and `(0, 0, δ)`.
-/

@[expose] public section

namespace Papers.arxiv_2504_09172

namespace GeneralizedCirclePattern

open Filter Set
open scoped Topology

noncomputable section

/-! ### 1. Generalized Conformal Coordinate Diffeomorphisms -/

/-- Open conformal-coordinate interval for `μ = ε * δ`: `(-π / 2, 0)` when `μ = -1`, `(-∞, 0)`
otherwise. -/
def genUInterval (μ : ℤ) : Set ℝ :=
  if μ = -1 then Set.Ioo (-(Real.pi / 2)) 0 else Set.Iio 0

theorem genUInterval_def (μ : ℤ) :
    genUInterval μ = if μ = -1 then Set.Ioo (-(Real.pi / 2)) 0 else Set.Iio 0 := rfl
@[simp, grind =] theorem genUInterval_neg_one : genUInterval (-1) = Set.Ioo (-(Real.pi / 2)) 0 := by
  simp [genUInterval_def]
@[simp, grind =] theorem genUInterval_zero : genUInterval 0 = Set.Iio 0 := rfl
@[simp, grind =] theorem genUInterval_one : genUInterval 1 = Set.Iio 0 := rfl

/-- For `μ ≠ -1`, `genUInterval μ` equals `(-∞, 0)`. -/
theorem genUInterval_of_ne_neg_one {μ : ℤ} (hμ : μ ≠ -1) : genUInterval μ = Set.Iio 0 := by
  simp [genUInterval_def, hμ]

@[grind =]
theorem mem_genUInterval_iff {μ : ℤ} {u : ℝ} :
    u ∈ genUInterval μ ↔ u < 0 ∧ (μ = -1 → -(Real.pi / 2) < u) := by
  rw [genUInterval_def]; split_ifs with hμ <;> simp [hμ, and_comm]

/-- Every coordinate in `genUInterval μ` is strictly negative. -/
theorem neg_of_mem_genUInterval {μ : ℤ} {u : ℝ} (hu : u ∈ genUInterval μ) : u < 0 :=
  (mem_genUInterval_iff.mp hu).1

/-- `genUInterval μ` is open in `ℝ`. -/
theorem isOpen_genUInterval (μ : ℤ) : IsOpen (genUInterval μ) := by
  rw [genUInterval_def]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_Iio]

/-- `genUInterval μ` is convex in `ℝ`. -/
theorem convex_genUInterval (μ : ℤ) : Convex ℝ (genUInterval μ) := by
  rw [genUInterval_def]; split_ifs <;> [exact convex_Ioo _ _; exact convex_Iio _]

/-- Generalized conformal coordinate `u` as a function of `r ∈ radiusInterval μ`. -/
def genUOfRadius (μ : ℤ) (r : ℝ) : ℝ :=
  if μ = 0 then uOfRadius r
  else if μ = -1 then -2 * Real.arctan (Real.exp (-r))
  else Real.log ((Real.exp r - 1) / (Real.exp r + 1))
theorem genUOfRadius_def (μ : ℤ) (r : ℝ) :
    genUOfRadius μ r =
      if μ = 0 then uOfRadius r
      else if μ = -1 then -2 * Real.arctan (Real.exp (-r))
      else Real.log ((Real.exp r - 1) / (Real.exp r + 1)) := rfl
@[simp, grind =] theorem genUOfRadius_zero (r : ℝ) : genUOfRadius 0 r = uOfRadius r := rfl
@[simp, grind =] theorem genUOfRadius_neg_one (r : ℝ) :
    genUOfRadius (-1) r = -2 * Real.arctan (Real.exp (-r)) := by simp [genUOfRadius_def]
@[simp, grind =] theorem genUOfRadius_one (r : ℝ) :
    genUOfRadius 1 r = Real.log ((Real.exp r - 1) / (Real.exp r + 1)) := rfl

/-- Explicit logarithmic formula for `genUOfRadius μ r` when `μ ∉ {0, -1}`. -/
theorem genUOfRadius_of_ne {μ : ℤ} (h0 : μ ≠ 0) (h1 : μ ≠ -1) (r : ℝ) :
    genUOfRadius μ r = Real.log ((Real.exp r - 1) / (Real.exp r + 1)) := by
  simp [genUOfRadius_def, h0, h1]

/-- Compatibility identity `genUOfRadius 1 r = log (tanh (r / 2))`. -/
theorem genUOfRadius_one_eq_log_tanh (r : ℝ) :
    genUOfRadius 1 r = Real.log (Real.tanh (r / 2)) := by
  rw [genUOfRadius_one, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  congr 1
  have hexp : Real.exp r = Real.exp (r / 2) * Real.exp (r / 2) := by rw [← Real.exp_add]; ring_nf
  have := (Real.exp_pos (r / 2)).ne'
  have : Real.exp r + 1 ≠ 0 := by positivity
  have : (Real.exp (r / 2) + (Real.exp (r / 2))⁻¹) / 2 ≠ 0 := by positivity
  rw [Real.exp_neg (r / 2), hexp]; field_simp

/-- Inverse generalized radius `r` as a function of `u ∈ genUInterval μ`. -/
def genRadiusOfU (μ : ℤ) (u : ℝ) : ℝ :=
  if μ = 0 then radiusOfU u
  else if μ = -1 then -Real.log (Real.tan (-u / 2))
  else Real.log ((1 + Real.exp u) / (1 - Real.exp u))
theorem genRadiusOfU_def (μ : ℤ) (u : ℝ) :
    genRadiusOfU μ u =
      if μ = 0 then radiusOfU u
      else if μ = -1 then -Real.log (Real.tan (-u / 2))
      else Real.log ((1 + Real.exp u) / (1 - Real.exp u)) := rfl
@[simp, grind =] theorem genRadiusOfU_zero (u : ℝ) : genRadiusOfU 0 u = radiusOfU u := rfl
@[simp, grind =] theorem genRadiusOfU_neg_one (u : ℝ) :
    genRadiusOfU (-1) u = -Real.log (Real.tan (-u / 2)) := by simp [genRadiusOfU_def]
@[simp, grind =] theorem genRadiusOfU_one (u : ℝ) :
    genRadiusOfU 1 u = Real.log ((1 + Real.exp u) / (1 - Real.exp u)) := rfl

/-- Explicit logarithmic formula for `genRadiusOfU μ u` when `μ ∉ {0, -1}`. -/
theorem genRadiusOfU_of_ne {μ : ℤ} (h0 : μ ≠ 0) (h1 : μ ≠ -1) (u : ℝ) :
    genRadiusOfU μ u = Real.log ((1 + Real.exp u) / (1 - Real.exp u)) := by
  simp [genRadiusOfU_def, h0, h1]

/-- `genUOfRadius μ` maps `radiusInterval μ` into `genUInterval μ`. -/
theorem genUOfRadius_mem_genUInterval {μ : ℤ} {r : ℝ} (hr : r ∈ radiusInterval μ) :
    genUOfRadius μ r ∈ genUInterval μ := by
  by_cases h0 : μ = 0
  · subst h0; rw [genUOfRadius_zero, genUInterval_zero]; exact uOfRadius_neg r
  · by_cases h1 : μ = -1
    · subst h1; rw [radiusInterval_neg_one, mem_Ioi] at hr
      rw [genUOfRadius_neg_one, genUInterval_neg_one, mem_Ioo]
      have hatan_pos := Real.arctan_pos.mpr (Real.exp_pos (-r))
      have hatan_lt : Real.arctan (Real.exp (-r)) < Real.pi / 4 := by
        rw [← Real.arctan_one]
        exact Real.arctan_strictMono (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
      constructor <;> linarith
    · rw [radiusInterval_of_ne_zero h0, mem_Ioi] at hr
      rw [genUOfRadius_of_ne h0 h1, genUInterval_of_ne_neg_one h1, mem_Iio]
      have hgt := Real.one_lt_exp_iff.mpr hr
      exact Real.log_neg (div_pos (by linarith) (by positivity))
        ((div_lt_one (by positivity)).mpr (by linarith))

private lemma tan_half_mem_Ioo_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    Real.tan (-u / 2) ∈ Set.Ioo 0 1 := by
  have hlt2 : -u / 2 < Real.pi / 2 := by linarith [hu.1, Real.pi_pos]
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hu.2]) hlt2, ?_⟩
  rw [← Real.tan_pi_div_four]
  exact Real.strictMonoOn_tan ⟨by linarith [hu.2, Real.pi_pos], hlt2⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hu.1])

/-- `genRadiusOfU μ` maps `genUInterval μ` into `radiusInterval μ`. -/
theorem genRadiusOfU_mem_radiusInterval {μ : ℤ} {u : ℝ} (hu : u ∈ genUInterval μ) :
    genRadiusOfU μ u ∈ radiusInterval μ := by
  by_cases h0 : μ = 0
  · subst h0; simp
  · by_cases h1 : μ = -1
    · subst h1; rw [genUInterval_neg_one] at hu
      rw [genRadiusOfU_neg_one, radiusInterval_neg_one, mem_Ioi, Left.neg_pos_iff]
      exact Real.log_neg (tan_half_mem_Ioo_of_mem_Ioo hu).1 (tan_half_mem_Ioo_of_mem_Ioo hu).2
    · rw [genUInterval_of_ne_neg_one h1, mem_Iio] at hu
      rw [genRadiusOfU_of_ne h0 h1, radiusInterval_of_ne_zero h0, mem_Ioi]
      exact Real.log_pos ((one_lt_div (by linarith [Real.exp_lt_one_iff.mpr hu])).mpr
        (by linarith [Real.exp_pos u]))

@[simp, grind =]
theorem genRadiusOfU_genUOfRadius {μ : ℤ} {r : ℝ} (hr : r ∈ radiusInterval μ) :
    genRadiusOfU μ (genUOfRadius μ r) = r := by
  by_cases h0 : μ = 0
  · subst h0; rw [genUOfRadius_zero, genRadiusOfU_zero, radiusOfU_uOfRadius]
  · by_cases h1 : μ = -1
    · subst h1
      rw [genUOfRadius_neg_one, genRadiusOfU_neg_one,
        show -(-2 * Real.arctan (Real.exp (-r))) / 2 = Real.arctan (Real.exp (-r)) by ring,
        Real.tan_arctan, Real.log_exp, neg_neg]
    · rw [radiusInterval_of_ne_zero h0, mem_Ioi] at hr
      rw [genUOfRadius_of_ne h0 h1, genRadiusOfU_of_ne h0 h1]
      have hgt := Real.one_lt_exp_iff.mpr hr
      rw [Real.exp_log (div_pos (by linarith) (by positivity))]
      have : Real.exp r + 1 ≠ 0 := by positivity
      rw [show (1 + (Real.exp r - 1) / (Real.exp r + 1)) /
          (1 - (Real.exp r - 1) / (Real.exp r + 1)) = Real.exp r by field_simp; ring,
        Real.log_exp]

@[simp, grind =]
theorem genUOfRadius_genRadiusOfU {μ : ℤ} {u : ℝ} (hu : u ∈ genUInterval μ) :
    genUOfRadius μ (genRadiusOfU μ u) = u := by
  by_cases h0 : μ = 0
  · subst h0; rw [genUInterval_zero] at hu
    rw [genRadiusOfU_zero, genUOfRadius_zero, uOfRadius_radiusOfU hu]
  · by_cases h1 : μ = -1
    · subst h1; rw [genUInterval_neg_one] at hu
      rw [genRadiusOfU_neg_one, genUOfRadius_neg_one, neg_neg,
        Real.exp_log (tan_half_mem_Ioo_of_mem_Ioo hu).1,
        Real.arctan_tan (by linarith [hu.2, Real.pi_pos]) (by linarith [hu.1, Real.pi_pos])]
      ring
    · rw [genUInterval_of_ne_neg_one h1, mem_Iio] at hu
      rw [genRadiusOfU_of_ne h0 h1, genUOfRadius_of_ne h0 h1]
      have hexp_lt := Real.exp_lt_one_iff.mpr hu
      rw [Real.exp_log (div_pos (by positivity) (by linarith))]
      have : 1 - Real.exp u ≠ 0 := by linarith
      rw [show ((1 + Real.exp u) / (1 - Real.exp u) - 1) /
          ((1 + Real.exp u) / (1 - Real.exp u) + 1) = Real.exp u by field_simp; ring,
        Real.log_exp]

/-- Strict positivity of `genRadiusFlowFactor ε δ r` on `radiusInterval (ε * δ)`. -/
theorem genRadiusFlowFactor_pos {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {r : ℝ} (hr : r ∈ radiusInterval (ε * δ)) :
    0 < genRadiusFlowFactor ε δ r := by
  have hμ_cases : ε * δ = 1 ∨ ε * δ = -1 ∨ ε * δ = 0 := by
    rcases hε with rfl | rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> decide
  rw [show genRadiusFlowFactor ε δ r =
      (1 / 2 : ℝ) * Real.exp r - (1 / 2 : ℝ) * ((ε * δ : ℤ) : ℝ) * Real.exp (-r) by
    rw [genRadiusFlowFactor_def, Int.cast_mul]; ring]
  rcases hμ_cases with hμ | hμ | hμ
  · rw [hμ] at hr ⊢; rw [radiusInterval_one, mem_Ioi] at hr
    push_cast; linarith [Real.exp_lt_exp.mpr (by linarith : -r < r)]
  · rw [hμ]; push_cast; linarith [Real.exp_pos r, Real.exp_pos (-r)]
  · rw [hμ]; push_cast; linarith [Real.exp_pos r]

/-- Derivative of `genUOfRadius (ε * δ)` on `radiusInterval (ε * δ)`. -/
theorem hasDerivAt_genUOfRadius {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {r : ℝ} (hr : r ∈ radiusInterval (ε * δ)) :
    HasDerivAt (genUOfRadius (ε * δ)) (genRadiusFlowFactor ε δ r)⁻¹ r := by
  have hμ_cases : ε * δ = 1 ∨ ε * δ = -1 ∨ ε * δ = 0 := by
    rcases hε with rfl | rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> decide
  rw [show genRadiusFlowFactor ε δ r =
      (1 / 2 : ℝ) * Real.exp r - (1 / 2 : ℝ) * ((ε * δ : ℤ) : ℝ) * Real.exp (-r) by
    rw [genRadiusFlowFactor_def, Int.cast_mul]; ring]
  rcases hμ_cases with hμ | hμ | hμ
  · rw [hμ] at hr ⊢; rw [radiusInterval_one, mem_Ioi] at hr
    have hgt := Real.one_lt_exp_iff.mpr hr
    have hd_sub := ((Real.hasDerivAt_exp r).sub_const 1).log (by linarith)
    have hd_add := ((Real.hasDerivAt_exp r).add_const 1).log (by positivity)
    have hev : genUOfRadius 1 =ᶠ[𝓝 r]
        fun x ↦ Real.log (Real.exp x - 1) - Real.log (Real.exp x + 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with x (hx : 0 < x)
      rw [genUOfRadius_one, Real.log_div (by linarith [Real.one_lt_exp_iff.mpr hx]) (by positivity)]
    refine ((hd_sub.sub hd_add).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.exp_neg]
    have h1 : Real.exp r ≠ 0 := (Real.exp_pos r).ne'
    have h2 : Real.exp r - 1 ≠ 0 := by linarith
    have h3 : Real.exp r + 1 ≠ 0 := by positivity
    have h4 : Real.exp r ^ 2 - 1 ≠ 0 := by nlinarith
    push_cast; field_simp; ring
  · rw [hμ]
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-r)) r :=
      ((Real.hasDerivAt_exp (-r)).comp r (hasDerivAt_neg r)).congr_deriv (by ring)
    have hd_atan := ((Real.hasDerivAt_arctan (Real.exp (-r))).comp r hd_exp).const_mul (-2)
    refine (hd_atan.congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [genUOfRadius_neg_one])).congr_deriv ?_
    rw [Real.exp_neg]; have := (Real.exp_pos r).ne'; push_cast; norm_num; field_simp
  · rw [hμ]
    refine ((hasDerivAt_uOfRadius r).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by rw [genUOfRadius_zero])).congr_deriv ?_
    rw [Real.exp_neg]; have := (Real.exp_pos r).ne'; push_cast; field_simp; ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genUOfRadius μ` on `radiusInterval μ`. -/
theorem contDiffOn_genUOfRadius (μ : ℤ) :
    ContDiffOn ℝ ⊤ (genUOfRadius μ) (radiusInterval μ) := by
  by_cases h0 : μ = 0
  · subst h0; exact contDiff_uOfRadius.contDiffOn.congr fun r _ ↦ genUOfRadius_zero r
  · by_cases h1 : μ = -1
    · subst h1
      exact (contDiff_const.mul (Real.contDiff_arctan.comp
        (Real.contDiff_exp.comp contDiff_neg))).contDiffOn.congr fun r _ ↦ genUOfRadius_neg_one r
    · rw [radiusInterval_of_ne_zero h0]
      have hq : ContDiffOn ℝ ⊤ (fun r : ℝ ↦ (Real.exp r - 1) / (Real.exp r + 1)) (Set.Ioi 0) :=
        (Real.contDiff_exp.contDiffOn.sub contDiffOn_const).div
          (Real.contDiff_exp.contDiffOn.add contDiffOn_const) fun _ _ ↦ by positivity
      exact (hq.log fun r (hr : 0 < r) ↦ div_ne_zero
        (by linarith [Real.one_lt_exp_iff.mpr hr]) (by positivity)).congr
        fun r _ ↦ genUOfRadius_of_ne h0 h1 r

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genRadiusOfU μ` on `genUInterval μ`. -/
theorem contDiffOn_genRadiusOfU (μ : ℤ) :
    ContDiffOn ℝ ⊤ (genRadiusOfU μ) (genUInterval μ) := by
  by_cases h0 : μ = 0
  · subst h0; rw [genUInterval_zero]; exact contDiffOn_radiusOfU.congr fun u _ ↦ genRadiusOfU_zero u
  · by_cases h1 : μ = -1
    · subst h1; rw [genUInterval_neg_one]
      have hlin : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ -u / 2) (Set.Ioo (-(Real.pi / 2)) 0) :=
        contDiff_neg.contDiffOn.div_const 2
      have htan : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ Real.tan (-u / 2)) (Set.Ioo (-(Real.pi / 2)) 0) :=
        (Real.contDiff_sin.contDiffOn.comp hlin (mapsTo_univ _ _)).div
          (Real.contDiff_cos.contDiffOn.comp hlin (mapsTo_univ _ _))
          (fun u hu ↦ (Real.cos_pos_of_mem_Ioo
            ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩).ne') |>.congr
            fun u _ ↦ Real.tan_eq_sin_div_cos (-u / 2)
      exact (htan.log fun u hu ↦ (tan_half_mem_Ioo_of_mem_Ioo hu).1.ne').neg.congr
        fun u _ ↦ genRadiusOfU_neg_one u
    · rw [genUInterval_of_ne_neg_one h1]
      have hq : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ (1 + Real.exp u) / (1 - Real.exp u)) (Set.Iio 0) :=
        (contDiffOn_const.add Real.contDiff_exp.contDiffOn).div
          (contDiffOn_const.sub Real.contDiff_exp.contDiffOn) fun u (hu : u < 0) ↦
            by linarith [Real.exp_lt_one_iff.mpr hu]
      exact (hq.log fun u (hu : u < 0) ↦ div_ne_zero (by positivity)
        (by linarith [Real.exp_lt_one_iff.mpr hu])).congr fun u _ ↦ genRadiusOfU_of_ne h0 h1 u

/-- Derivative of `genRadiusOfU (ε * δ)` on `genUInterval (ε * δ)` in terms of
`genRadiusFlowFactor`. -/
theorem hasDerivAt_genRadiusOfU {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {u : ℝ} (hu : u ∈ genUInterval (ε * δ)) :
    HasDerivAt (genRadiusOfU (ε * δ)) (genRadiusFlowFactor ε δ (genRadiusOfU (ε * δ) u)) u := by
  set r := genRadiusOfU (ε * δ) u
  have hr := genRadiusOfU_mem_radiusInterval hu
  have hopen := isOpen_genUInterval (ε * δ)
  have hdiff : DifferentiableAt ℝ (genRadiusOfU (ε * δ)) u :=
    ((contDiffOn_genRadiusOfU (ε * δ)).contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hcomp : HasDerivAt (genUOfRadius (ε * δ) ∘ genRadiusOfU (ε * δ)) 1 u :=
    (hasDerivAt_id u).congr_of_eventuallyEq (by
      filter_upwards [hopen.mem_nhds hu] with x hx; exact genUOfRadius_genRadiusOfU hx)
  have heq := ((hasDerivAt_genUOfRadius hε hδ hr).comp u hdiff.hasDerivAt).unique hcomp
  have hpos := genRadiusFlowFactor_pos hε hδ hr
  have hderiv_eq : deriv (genRadiusOfU (ε * δ)) u = genRadiusFlowFactor ε δ r := by
    field_simp [hpos.ne'] at heq; linarith
  exact hderiv_eq ▸ hdiff.hasDerivAt

/-- Vectorized generalized conformal coordinate map `r ↦ (f ↦ genUOfRadius μ (r f))`. -/
def genUVecOfRadius {F : Type*} (μ : ℤ) (r : F → ℝ) : F → ℝ := fun f ↦ genUOfRadius μ (r f)
theorem genUVecOfRadius_def {F : Type*} (μ : ℤ) (r : F → ℝ) :
    genUVecOfRadius μ r = fun f ↦ genUOfRadius μ (r f) := rfl
@[simp, grind =] theorem genUVecOfRadius_apply {F : Type*} (μ : ℤ) (r : F → ℝ) (f : F) :
    genUVecOfRadius μ r f = genUOfRadius μ (r f) := rfl
@[simp, grind =] theorem genUVecOfRadius_zero {F : Type*} (r : F → ℝ) :
    genUVecOfRadius 0 r = uVecOfRadius r := by ext f; simp [uVecOfRadius_apply]

/-- Vectorized inverse generalized radius map `u ↦ (f ↦ genRadiusOfU μ (u f))`. -/
def genRadiusVecOfU {F : Type*} (μ : ℤ) (u : F → ℝ) : F → ℝ := fun f ↦ genRadiusOfU μ (u f)
theorem genRadiusVecOfU_def {F : Type*} (μ : ℤ) (u : F → ℝ) :
    genRadiusVecOfU μ u = fun f ↦ genRadiusOfU μ (u f) := rfl
@[simp, grind =] theorem genRadiusVecOfU_apply {F : Type*} (μ : ℤ) (u : F → ℝ) (f : F) :
    genRadiusVecOfU μ u f = genRadiusOfU μ (u f) := rfl
@[simp, grind =] theorem genRadiusVecOfU_zero {F : Type*} (u : F → ℝ) :
    genRadiusVecOfU 0 u = radiusVecOfU u := by ext f; simp [radiusVecOfU_apply]
@[simp, grind =] theorem genRadiusVecOfU_genUVecOfRadius {F : Type*} {μ : ℤ} {r : F → ℝ}
    (hr : ∀ f, r f ∈ radiusInterval μ) : genRadiusVecOfU μ (genUVecOfRadius μ r) = r := by
  ext f; exact genRadiusOfU_genUOfRadius (hr f)
@[simp, grind =] theorem genUVecOfRadius_genRadiusVecOfU {F : Type*} {μ : ℤ} {u : F → ℝ}
    (hu : ∀ f, u f ∈ genUInterval μ) : genUVecOfRadius μ (genRadiusVecOfU μ u) = u := by
  ext f; exact genUOfRadius_genRadiusOfU (hu f)

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genUVecOfRadius μ` on `radiusInterval μ ^ F`. -/
theorem contDiffOn_genUVecOfRadius {F : Type*} [Fintype F] (μ : ℤ) :
    ContDiffOn ℝ ⊤ (genUVecOfRadius (F := F) μ) {r : F → ℝ | ∀ f, r f ∈ radiusInterval μ} := by
  rw [contDiffOn_pi]; intro f
  exact (contDiffOn_genUOfRadius μ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).contDiff.contDiffOn fun r hr ↦ hr f

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `genRadiusVecOfU μ` on `genUInterval μ ^ F`. -/
theorem contDiffOn_genRadiusVecOfU {F : Type*} [Fintype F] (μ : ℤ) :
    ContDiffOn ℝ ⊤ (genRadiusVecOfU (F := F) μ) {u : F → ℝ | ∀ f, u f ∈ genUInterval μ} := by
  rw [contDiffOn_pi]; intro f
  exact (contDiffOn_genRadiusOfU μ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F ↦ ℝ) f).contDiff.contDiffOn fun u hu ↦ hu f

/-- Hyperbolic sine of `genRadiusOfU 1 u`: `sinh (genRadiusOfU 1 u) = -1 / sinh u` for `u < 0`. -/
theorem sinh_genRadiusOfU_one {u : ℝ} (hu : u < 0) :
    Real.sinh (genRadiusOfU 1 u) = -1 / Real.sinh u := by
  have hexp_lt := Real.exp_lt_one_iff.mpr hu; have hexp_pos := Real.exp_pos u
  rw [Real.sinh_eq (genRadiusOfU 1 u), Real.sinh_eq u, genRadiusOfU_one, Real.exp_neg,
    Real.exp_log (div_pos (by positivity) (by linarith)), Real.exp_neg]
  have : 1 - Real.exp u ≠ 0 := by linarith
  have : 1 + Real.exp u ≠ 0 := by positivity
  have := hexp_pos.ne'; have : Real.exp u ^ 2 - 1 ≠ 0 := by nlinarith
  field

/-- Hyperbolic cosine of `genRadiusOfU 1 u`: `cosh (genRadiusOfU 1 u) = -cosh u / sinh u` for
`u < 0`. -/
theorem cosh_genRadiusOfU_one {u : ℝ} (hu : u < 0) :
    Real.cosh (genRadiusOfU 1 u) = -Real.cosh u / Real.sinh u := by
  have hexp_lt := Real.exp_lt_one_iff.mpr hu; have hexp_pos := Real.exp_pos u
  rw [Real.cosh_eq (genRadiusOfU 1 u), Real.cosh_eq u, Real.sinh_eq u, genRadiusOfU_one,
    Real.exp_neg, Real.exp_log (div_pos (by positivity) (by linarith)), Real.exp_neg]
  have : 1 - Real.exp u ≠ 0 := by linarith
  have : 1 + Real.exp u ≠ 0 := by positivity
  have := hexp_pos.ne'; have : Real.exp u ^ 2 - 1 ≠ 0 := by nlinarith
  field

/-- Hyperbolic sine of `genRadiusOfU (-1) u`: `sinh (genRadiusOfU (-1) u) = -cos u / sin u` for
`u ∈ (-π / 2, 0)`. -/
theorem sinh_genRadiusOfU_neg_one {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    Real.sinh (genRadiusOfU (-1) u) = -Real.cos u / Real.sin u := by
  have htan := tan_half_mem_Ioo_of_mem_Ioo hu
  rw [Real.sinh_eq, genRadiusOfU_neg_one, neg_neg, Real.exp_log htan.1, Real.exp_neg,
    Real.exp_log htan.1]
  have ha1 : 0 < -u / 2 := by linarith [hu.2]
  have ha2 : -u / 2 < Real.pi := by linarith [hu.1, Real.pi_pos]
  have ha_mem : -u / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩
  have hsin_a := (Real.sin_pos_of_pos_of_lt_pi ha1 ha2).ne'
  have hcos_a := (Real.cos_pos_of_mem_Ioo ha_mem).ne'
  have hcos_u : Real.cos u = Real.cos (-u / 2) ^ 2 - Real.sin (-u / 2) ^ 2 := by
    conv_lhs => rw [← Real.cos_neg u, show -u = 2 * (-u / 2) by ring]
    exact Real.cos_two_mul' (-u / 2)
  have hsin_u : Real.sin u = -(2 * Real.sin (-u / 2) * Real.cos (-u / 2)) := by
    calc Real.sin u = -Real.sin (-u) := by rw [Real.sin_neg, neg_neg]
      _ = -Real.sin (2 * (-u / 2)) := by congr 2; ring
      _ = -(2 * Real.sin (-u / 2) * Real.cos (-u / 2)) := by rw [Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos, hcos_u, hsin_u]; field

/-- Hyperbolic cosine of `genRadiusOfU (-1) u`: `cosh (genRadiusOfU (-1) u) = -1 / sin u` for
`u ∈ (-π / 2, 0)`. -/
theorem cosh_genRadiusOfU_neg_one {u : ℝ} (hu : u ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    Real.cosh (genRadiusOfU (-1) u) = -1 / Real.sin u := by
  have htan := tan_half_mem_Ioo_of_mem_Ioo hu
  rw [Real.cosh_eq, genRadiusOfU_neg_one, neg_neg, Real.exp_log htan.1, Real.exp_neg,
    Real.exp_log htan.1]
  have ha1 : 0 < -u / 2 := by linarith [hu.2]
  have ha2 : -u / 2 < Real.pi := by linarith [hu.1, Real.pi_pos]
  have ha_mem : -u / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩
  have hsin_a := (Real.sin_pos_of_pos_of_lt_pi ha1 ha2).ne'
  have hcos_a := (Real.cos_pos_of_mem_Ioo ha_mem).ne'
  have hsin_u : Real.sin u = -(2 * Real.sin (-u / 2) * Real.cos (-u / 2)) := by
    calc Real.sin u = -Real.sin (-u) := by rw [Real.sin_neg, neg_neg]
      _ = -Real.sin (2 * (-u / 2)) := by congr 2; ring
      _ = -(2 * Real.sin (-u / 2) * Real.cos (-u / 2)) := by rw [Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos, hsin_u,
    show ((Real.sin (-u / 2) / Real.cos (-u / 2))⁻¹ + Real.sin (-u / 2) / Real.cos (-u / 2)) / 2 =
      (Real.sin (-u / 2) ^ 2 + Real.cos (-u / 2) ^ 2) /
        (2 * Real.sin (-u / 2) * Real.cos (-u / 2)) by field,
    Real.sin_sq_add_cos_sq]
  field

/-! ### 2. Inverse Hyperbolic Cotangent for Hyper-Ideal Generalized Angles -/

/-- Inverse hyperbolic cotangent `arccoth x = artanh x⁻¹` for `x > 1`. -/
def arccoth (x : ℝ) : ℝ := Real.artanh x⁻¹
theorem arccoth_def (x : ℝ) : arccoth x = Real.artanh x⁻¹ := rfl

/-- Logarithmic formula `arccoth x = (1 / 2) * log ((x + 1) / (x - 1))` for `x > 1`. -/
theorem arccoth_eq_half_log {x : ℝ} (hx : 1 < x) :
    arccoth x = (1 / 2 : ℝ) * Real.log ((x + 1) / (x - 1)) := by
  have hinv_pos := inv_pos.mpr (zero_lt_one.trans hx)
  have hinv_lt := inv_lt_one_of_one_lt₀ hx
  rw [arccoth_def, Real.artanh_eq_half_log ⟨by linarith, hinv_lt.le⟩]
  congr 2
  have h1 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : 1 - x⁻¹ ≠ 0 := by linarith
  field_simp

/-- Strict positivity of `arccoth x` for `x > 1`. -/
theorem arccoth_pos {x : ℝ} (hx : 1 < x) : 0 < arccoth x :=
  Real.artanh_pos ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩

@[simp, grind =]
theorem sinh_arccoth {x : ℝ} (hx : 1 < x) :
    Real.sinh (arccoth x) = 1 / Real.sqrt (x ^ 2 - 1) := by
  have hx_pos := zero_lt_one.trans hx; have hsq_pos : 0 < x ^ 2 - 1 := by nlinarith
  rw [arccoth_def, Real.sinh_artanh ⟨by linarith [inv_pos.mpr hx_pos], inv_lt_one_of_one_lt₀ hx⟩,
    show 1 - (x⁻¹) ^ 2 = (x ^ 2 - 1) / x ^ 2 by have := hx_pos.ne'; field_simp,
    Real.sqrt_div hsq_pos.le, Real.sqrt_sq hx_pos.le]
  have := hx_pos.ne'; have := (Real.sqrt_pos.mpr hsq_pos).ne'; field_simp

@[simp, grind =]
theorem cosh_arccoth {x : ℝ} (hx : 1 < x) :
    Real.cosh (arccoth x) = x / Real.sqrt (x ^ 2 - 1) := by
  have hx_pos := zero_lt_one.trans hx; have hsq_pos : 0 < x ^ 2 - 1 := by nlinarith
  rw [arccoth_def, Real.cosh_artanh ⟨by linarith [inv_pos.mpr hx_pos], inv_lt_one_of_one_lt₀ hx⟩,
    show 1 - (x⁻¹) ^ 2 = (x ^ 2 - 1) / x ^ 2 by have := hx_pos.ne'; field_simp,
    Real.sqrt_div hsq_pos.le, Real.sqrt_sq hx_pos.le]
  have := hx_pos.ne'; have := (Real.sqrt_pos.mpr hsq_pos).ne'; field_simp

@[grind =]
theorem coth_arccoth {x : ℝ} (hx : 1 < x) :
    Real.cosh (arccoth x) / Real.sinh (arccoth x) = x := by
  rw [cosh_arccoth hx, sinh_arccoth hx]
  have := (Real.sqrt_pos.mpr (by nlinarith : 0 < x ^ 2 - 1)).ne'; field_simp

@[simp, grind =]
theorem arccoth_coth {β : ℝ} (hβ : 0 < β) :
    arccoth (Real.cosh β / Real.sinh β) = β := by
  have hsinh := (Real.sinh_pos_iff.mpr hβ).ne'
  rw [arccoth_def, show (Real.cosh β / Real.sinh β)⁻¹ = Real.tanh β by
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hsinh, (Real.cosh_pos β).ne'], Real.artanh_tanh]

/-- Derivative of `arccoth`: `d/dx (arccoth x) = -1 / (x ^ 2 - 1)` for `x > 1`. -/
theorem hasDerivAt_arccoth {x : ℝ} (hx : 1 < x) :
    HasDerivAt arccoth (-(1 / (x ^ 2 - 1))) x := by
  have hd := ((((hasDerivAt_id x).add_const 1).log (by linarith : x + 1 ≠ 0)).sub
    (((hasDerivAt_id x).sub_const 1).log (by linarith : x - 1 ≠ 0))).const_mul (1 / 2 : ℝ)
  have hev : arccoth =ᶠ[𝓝 x] fun t ↦ (1 / 2 : ℝ) * (Real.log (t + 1) - Real.log (t - 1)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t (ht : 1 < t)
    rw [arccoth_eq_half_log ht, Real.log_div (by linarith) (by linarith)]
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [id]
  have h1 : x + 1 ≠ 0 := by linarith
  have h2 : x - 1 ≠ 0 := by linarith
  have h3 : x ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp; ring

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `arccoth` on `(1, +∞)`. -/
theorem contDiffOn_arccoth : ContDiffOn ℝ ⊤ arccoth (Set.Ioi 1) := by
  have hdiv : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (x + 1) / (x - 1)) (Set.Ioi 1) :=
    (contDiffOn_id.add contDiffOn_const).div (contDiffOn_id.sub contDiffOn_const)
      fun _ (hx : 1 < _) ↦ by linarith
  exact (contDiffOn_const.mul (hdiv.log fun _ (hx : 1 < _) ↦
    div_ne_zero (by linarith) (by linarith))).congr fun _ hx ↦ arccoth_eq_half_log hx

/-! ### 3. Unified Admissible Domains, Edge Lengths, and Generalized Angles -/

/-- Auxiliary vertex cosine/hyperbolic-cosine: `cos u` for `μ = -1`, `cosh u` otherwise. -/
def genVertexC (μ : ℤ) (u : ℝ) : ℝ := if μ = -1 then Real.cos u else Real.cosh u
theorem genVertexC_def (μ : ℤ) (u : ℝ) :
    genVertexC μ u = if μ = -1 then Real.cos u else Real.cosh u := rfl
@[simp, grind =] theorem genVertexC_neg_one (u : ℝ) : genVertexC (-1) u = Real.cos u := by
  simp [genVertexC_def]
@[simp, grind =] theorem genVertexC_one (u : ℝ) : genVertexC 1 u = Real.cosh u := rfl

/-- Auxiliary vertex sine/hyperbolic-sine: `sin u` for `μ = -1`, `sinh u` otherwise. -/
def genVertexS (μ : ℤ) (u : ℝ) : ℝ := if μ = -1 then Real.sin u else Real.sinh u
theorem genVertexS_def (μ : ℤ) (u : ℝ) :
    genVertexS μ u = if μ = -1 then Real.sin u else Real.sinh u := rfl
@[simp, grind =] theorem genVertexS_neg_one (u : ℝ) : genVertexS (-1) u = Real.sin u := by
  simp [genVertexS_def]
@[simp, grind =] theorem genVertexS_one (u : ℝ) : genVertexS 1 u = Real.sinh u := rfl

/-- Auxiliary angle cosine/hyperbolic-cosine: `cos θ` for `δ = 1`, `cosh θ` otherwise. -/
def genAngleC (δ : ℤ) (θ : ℝ) : ℝ := if δ = 1 then Real.cos θ else Real.cosh θ
theorem genAngleC_def (δ : ℤ) (θ : ℝ) :
    genAngleC δ θ = if δ = 1 then Real.cos θ else Real.cosh θ := rfl
@[simp, grind =] theorem genAngleC_one (θ : ℝ) : genAngleC 1 θ = Real.cos θ := rfl
@[simp, grind =] theorem genAngleC_neg_one (θ : ℝ) : genAngleC (-1) θ = Real.cosh θ := rfl

/-- Auxiliary angle sine/hyperbolic-sine: `sin θ` for `δ = 1`, `sinh θ` otherwise. -/
def genAngleS (δ : ℤ) (θ : ℝ) : ℝ := if δ = 1 then Real.sin θ else Real.sinh θ
theorem genAngleS_def (δ : ℤ) (θ : ℝ) :
    genAngleS δ θ = if δ = 1 then Real.sin θ else Real.sinh θ := rfl
@[simp, grind =] theorem genAngleS_one (θ : ℝ) : genAngleS 1 θ = Real.sin θ := rfl
@[simp, grind =] theorem genAngleS_neg_one (θ : ℝ) : genAngleS (-1) θ = Real.sinh θ := rfl

/-- Strict negativity of `genVertexS μ u` for `u ∈ genUInterval μ`. -/
theorem genVertexS_neg {μ : ℤ} {u : ℝ} (hu : u ∈ genUInterval μ) : genVertexS μ u < 0 := by
  by_cases hμ : μ = -1
  · subst hμ; rw [genUInterval_neg_one] at hu; rw [genVertexS_neg_one]
    have hpos := Real.sin_pos_of_pos_of_lt_pi (x := -u)
      (by linarith [hu.2]) (by linarith [hu.1, Real.pi_pos])
    rw [Real.sin_neg] at hpos; linarith
  · rw [genUInterval_of_ne_neg_one hμ, mem_Iio] at hu
    simp [genVertexS_def, hμ, Real.sinh_neg_iff.mpr hu]

/-- Strict positivity of `genVertexC μ u` for `u ∈ genUInterval μ`. -/
theorem genVertexC_pos {μ : ℤ} {u : ℝ} (hu : u ∈ genUInterval μ) : 0 < genVertexC μ u := by
  by_cases hμ : μ = -1
  · subst hμ; rw [genUInterval_neg_one] at hu; rw [genVertexC_neg_one]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2, Real.pi_pos]⟩
  · simp [genVertexC_def, hμ, Real.cosh_pos u]

/-- Strict positivity of `genAngleS δ θ` for `θ ∈ angleInterval δ`. -/
theorem genAngleS_pos {δ : ℤ} {θ : ℝ} (hθ : θ ∈ angleInterval δ) : 0 < genAngleS δ θ := by
  by_cases hδ : δ = 1
  · subst hδ; rw [angleInterval_one] at hθ; rw [genAngleS_one]
    exact Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  · rw [angleInterval_of_ne_one hδ, mem_Ioi] at hθ
    simp [genAngleS_def, hδ, Real.sinh_pos_iff.mpr hθ]

/-- Generalized Pythagorean identity `genVertexC μ u ^ 2 - μ * genVertexS μ u ^ 2 = 1` for
`μ ∈ {1, -1}`. -/
theorem genVertex_pyth {μ : ℤ} (hμ : μ = 1 ∨ μ = -1) (u : ℝ) :
    genVertexC μ u ^ 2 - (μ : ℝ) * genVertexS μ u ^ 2 = 1 := by
  rcases hμ with rfl | rfl
  · simp [Real.cosh_sq_sub_sinh_sq]
  · simp [genVertexC_neg_one, genVertexS_neg_one]

/-- Generalized Pythagorean identity `genAngleC δ θ ^ 2 + δ * genAngleS δ θ ^ 2 = 1` for
`δ ∈ {1, -1}`. -/
theorem genAngle_pyth {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) (θ : ℝ) :
    genAngleC δ θ ^ 2 + (δ : ℝ) * genAngleS δ θ ^ 2 = 1 := by
  rcases hδ with rfl | rfl
  · simp [genAngleC_one, genAngleS_one]
  · simp [genAngleC_neg_one, genAngleS_neg_one]; linarith [Real.cosh_sq_sub_sinh_sq θ]

/-- Derivative of `genVertexC μ` for `μ ∈ {1, -1}`. -/
theorem hasDerivAt_genVertexC {μ : ℤ} (hμ : μ = 1 ∨ μ = -1) (u : ℝ) :
    HasDerivAt (genVertexC μ) ((μ : ℝ) * genVertexS μ u) u := by
  rcases hμ with rfl | rfl
  · exact (Real.hasDerivAt_cosh u).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [genVertexC_def]) |>.congr_deriv (by simp)
  · exact (Real.hasDerivAt_cos u).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [genVertexC_def]) |>.congr_deriv (by simp)

/-- Derivative of `genVertexS μ`. -/
theorem hasDerivAt_genVertexS (μ : ℤ) (u : ℝ) :
    HasDerivAt (genVertexS μ) (genVertexC μ u) u := by
  by_cases hμ : μ = -1
  · subst hμ; exact (Real.hasDerivAt_sin u).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [genVertexS_def])
  · exact (Real.hasDerivAt_sinh u).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [genVertexS_def, hμ]) |>.congr_deriv
      (by simp [genVertexC_def, hμ])

/-- Smoothness (`ContDiff ℝ ⊤`) of `genVertexC μ`. -/
theorem contDiff_genVertexC (μ : ℤ) : ContDiff ℝ ⊤ (genVertexC μ) := by
  rw [show genVertexC μ = if μ = -1 then Real.cos else Real.cosh by
    ext x; rw [genVertexC_def]; split_ifs <;> rfl]
  split_ifs <;> [exact Real.contDiff_cos; exact Real.contDiff_cosh]

/-- Smoothness (`ContDiff ℝ ⊤`) of `genVertexS μ`. -/
theorem contDiff_genVertexS (μ : ℤ) : ContDiff ℝ ⊤ (genVertexS μ) := by
  rw [show genVertexS μ = if μ = -1 then Real.sin else Real.sinh by
    ext x; rw [genVertexS_def]; split_ifs <;> rfl]
  split_ifs <;> [exact Real.contDiff_sin; exact Real.contDiff_sinh]

/-- Admissible conformal-coordinate domain `Ω_u(ε, δ, θ) ⊆ ℝ × ℝ`. -/
def genTriAdmissibleU (ε δ : ℤ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ genUInterval (ε * δ) ∧ p.2 ∈ genUInterval (ε * δ) ∧
    (ε = -1 → (if δ = 0 then -2 * θ else -θ) < p.1 + p.2)}
theorem genTriAdmissibleU_def (ε δ : ℤ) (θ : ℝ) :
    genTriAdmissibleU ε δ θ =
      {p : ℝ × ℝ | p.1 ∈ genUInterval (ε * δ) ∧ p.2 ∈ genUInterval (ε * δ) ∧
        (ε = -1 → (if δ = 0 then -2 * θ else -θ) < p.1 + p.2)} := rfl

@[grind =]
theorem mem_genTriAdmissibleU_iff {ε δ : ℤ} {θ : ℝ} {p : ℝ × ℝ} :
    p ∈ genTriAdmissibleU ε δ θ ↔
      p.1 ∈ genUInterval (ε * δ) ∧ p.2 ∈ genUInterval (ε * δ) ∧
        (ε = -1 → (if δ = 0 then -2 * θ else -θ) < p.1 + p.2) := Iff.rfl

/-- For `ε ≠ -1`, `genTriAdmissibleU ε δ θ` equals the full square `genUInterval (ε * δ) ×ˢ
genUInterval (ε * δ)`. -/
theorem genTriAdmissibleU_of_ne_neg_one {ε : ℤ} (hε : ε ≠ -1) (δ : ℤ) (θ : ℝ) :
    genTriAdmissibleU ε δ θ = genUInterval (ε * δ) ×ˢ genUInterval (ε * δ) := by
  ext ⟨u₁, u₂⟩; simp [genTriAdmissibleU_def, hε]

/-- Symmetry of `genTriAdmissibleU` under coordinate swap `(u₁, u₂) ↦ (u₂, u₁)`. -/
theorem swap_mem_genTriAdmissibleU {ε δ : ℤ} {θ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ genTriAdmissibleU ε δ θ) : (p.2, p.1) ∈ genTriAdmissibleU ε δ θ :=
  ⟨hp.2.1, hp.1, fun hε ↦ by linarith [hp.2.2 hε]⟩

/-- `genTriAdmissibleU ε δ θ` is open in `ℝ × ℝ`. -/
theorem isOpen_genTriAdmissibleU (ε δ : ℤ) (θ : ℝ) :
    IsOpen (genTriAdmissibleU ε δ θ) := by
  have hprod := (isOpen_genUInterval (ε * δ)).prod (isOpen_genUInterval (ε * δ))
  by_cases hε : ε = -1
  · subst hε
    have heq : genTriAdmissibleU (-1) δ θ =
        (genUInterval ((-1 : ℤ) * δ) ×ˢ genUInterval ((-1 : ℤ) * δ)) ∩
          {p : ℝ × ℝ | (if δ = 0 then -2 * θ else -θ) < p.1 + p.2} := by
      ext ⟨u₁, u₂⟩; simp [genTriAdmissibleU_def, and_assoc]
    rw [heq]; exact hprod.inter (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
  · rw [genTriAdmissibleU_of_ne_neg_one hε]; exact hprod

/-- `genTriAdmissibleU ε δ θ` is convex in `ℝ × ℝ`. -/
theorem convex_genTriAdmissibleU (ε δ : ℤ) (θ : ℝ) :
    Convex ℝ (genTriAdmissibleU ε δ θ) := by
  by_cases hε : ε = -1
  · subst hε; intro p hp q hq a b ha hb hab
    refine ⟨(convex_genUInterval _) hp.1 hq.1 ha hb hab,
      (convex_genUInterval _) hp.2.1 hq.2.1 ha hb hab, fun _ ↦ ?_⟩
    have hp3 := hp.2.2 rfl; have hq3 := hq.2.2 rfl
    set c := if δ = 0 then -2 * θ else -θ
    calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      _ < a * (p.1 + p.2) + b * (q.1 + q.2) := by
          rcases eq_or_lt_of_le ha with rfl | ha'
          · simp only [zero_add] at hab; subst hab; simp [hq3]
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp3 ha')
              (mul_le_mul_of_nonneg_left hq3.le hb)
      _ = (a • p + b • q).1 + (a • p + b • q).2 := by simp [Prod.smul_fst, Prod.smul_snd]; ring
  · rw [genTriAdmissibleU_of_ne_neg_one hε]
    exact (convex_genUInterval (ε * δ)).prod (convex_genUInterval (ε * δ))

/-- Canonical symmetric base coordinate `u₀(θ) = -min (1 / 2) (θ / 4)` inside
`genTriAdmissibleU ε δ θ`. -/
def genTriBaseCoord (θ : ℝ) : ℝ := -min (1 / 2) (θ / 4)
theorem genTriBaseCoord_def (θ : ℝ) : genTriBaseCoord θ = -min (1 / 2) (θ / 4) := rfl

/-- For `θ > 0`, the diagonal base point `(genTriBaseCoord θ, genTriBaseCoord θ)` lies in
`genTriAdmissibleU ε δ θ`. -/
theorem genTriBasePoint_mem_admissibleU (ε δ : ℤ) {θ : ℝ} (hθ : 0 < θ) :
    (genTriBaseCoord θ, genTriBaseCoord θ) ∈ genTriAdmissibleU ε δ θ := by
  have hm_pos : 0 < min (1 / 2) (θ / 4) := lt_min (by positivity) (by linarith)
  have hm_le1 : min (1 / 2) (θ / 4) ≤ 1 / 2 := min_le_left _ _
  have hm_leθ : min (1 / 2) (θ / 4) ≤ θ / 4 := min_le_right _ _
  have hu_mem : genTriBaseCoord θ ∈ genUInterval (ε * δ) := by
    rw [mem_genUInterval_iff, genTriBaseCoord_def]
    exact ⟨by linarith, fun _ ↦ by linarith [Real.two_le_pi]⟩
  exact ⟨hu_mem, hu_mem, fun _ ↦ by rw [genTriBaseCoord_def]; split_ifs <;> linarith⟩

/-- Nonemptiness of `genTriAdmissibleU ε δ θ` for `θ > 0`. -/
theorem nonempty_genTriAdmissibleU (ε δ : ℤ) {θ : ℝ} (hθ : 0 < θ) :
    (genTriAdmissibleU ε δ θ).Nonempty :=
  ⟨(genTriBaseCoord θ, genTriBaseCoord θ), genTriBasePoint_mem_admissibleU ε δ hθ⟩

/-- Hyperbolic cosine of the opposite edge length `l₁₂` in conformal coordinates `(u₁, u₂)`. -/
def genTriCoshLenU (ε δ : ℤ) (θ u₁ u₂ : ℝ) : ℝ :=
  if δ = 0 then (4 * θ ^ 2 + (ε : ℝ) * (u₁ ^ 2 + u₂ ^ 2)) / (2 * u₁ * u₂)
  else (δ : ℝ) * (genVertexC (ε * δ) u₁ * genVertexC (ε * δ) u₂ - genAngleC δ θ) /
    (genVertexS (ε * δ) u₁ * genVertexS (ε * δ) u₂)
theorem genTriCoshLenU_def (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriCoshLenU ε δ θ u₁ u₂ =
      if δ = 0 then (4 * θ ^ 2 + (ε : ℝ) * (u₁ ^ 2 + u₂ ^ 2)) / (2 * u₁ * u₂)
      else (δ : ℝ) * (genVertexC (ε * δ) u₁ * genVertexC (ε * δ) u₂ - genAngleC δ θ) /
        (genVertexS (ε * δ) u₁ * genVertexS (ε * δ) u₂) := rfl

/-- Symmetry of `genTriCoshLenU` under swapping conformal coordinates `(u₁, u₂)`. -/
theorem genTriCoshLenU_symm (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriCoshLenU ε δ θ u₂ u₁ = genTriCoshLenU ε δ θ u₁ u₂ := by
  rw [genTriCoshLenU_def, genTriCoshLenU_def]; split_ifs <;> ring

@[simp, grind =] theorem genTriCoshLenU_one_zero (θ u₁ u₂ : ℝ) :
    genTriCoshLenU 1 0 θ u₁ u₂ = cuspTriCoshLenU θ u₁ u₂ := by
  rw [genTriCoshLenU_def, cuspTriCoshLenU_def]; simp only [↓reduceIte, Int.cast_one, one_mul]
  by_cases h1 : u₁ = 0
  · subst h1; simp
  · by_cases h2 : u₂ = 0
    · subst h2; simp
    · field_simp; ring

/-- Hyperbolic cosine of the opposite edge length `l₁₂` in generalized radius coordinates. -/
def genTriCoshLen (ε δ : ℤ) (θ r₁ r₂ : ℝ) : ℝ :=
  if δ = 0 then (θ ^ 2 / 2) * Real.exp (r₁ + r₂) + (ε : ℝ) * Real.cosh (r₁ - r₂)
  else if δ = 1 then
    if ε = 1 then Real.cosh r₁ * Real.cosh r₂ - Real.sinh r₁ * Real.sinh r₂ * Real.cos θ
    else Real.sinh r₁ * Real.sinh r₂ - Real.cosh r₁ * Real.cosh r₂ * Real.cos θ
  else
    if ε = 1 then Real.cosh r₁ * Real.cosh r₂ * Real.cosh θ - Real.sinh r₁ * Real.sinh r₂
    else Real.sinh r₁ * Real.sinh r₂ * Real.cosh θ - Real.cosh r₁ * Real.cosh r₂
theorem genTriCoshLen_def (ε δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriCoshLen ε δ θ r₁ r₂ =
      if δ = 0 then (θ ^ 2 / 2) * Real.exp (r₁ + r₂) + (ε : ℝ) * Real.cosh (r₁ - r₂)
      else if δ = 1 then
        if ε = 1 then Real.cosh r₁ * Real.cosh r₂ - Real.sinh r₁ * Real.sinh r₂ * Real.cos θ
        else Real.sinh r₁ * Real.sinh r₂ - Real.cosh r₁ * Real.cosh r₂ * Real.cos θ
      else
        if ε = 1 then Real.cosh r₁ * Real.cosh r₂ * Real.cosh θ - Real.sinh r₁ * Real.sinh r₂
        else Real.sinh r₁ * Real.sinh r₂ * Real.cosh θ - Real.cosh r₁ * Real.cosh r₂ := rfl

/-- Symmetry of `genTriCoshLen` under swapping generalized radii `(r₁, r₂)`. -/
theorem genTriCoshLen_symm (ε δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriCoshLen ε δ θ r₂ r₁ = genTriCoshLen ε δ θ r₁ r₂ := by
  rw [genTriCoshLen_def, genTriCoshLen_def]
  by_cases hδ0 : δ = 0
  · subst hδ0; simp only [↓reduceIte, add_comm r₂ r₁,
      show Real.cosh (r₂ - r₁) = Real.cosh (r₁ - r₂) by rw [← Real.cosh_neg]; congr 1; ring]
  · simp only [hδ0, ↓reduceIte]; split_ifs <;> ring

@[simp, grind =] theorem genTriCoshLen_one_zero (θ r₁ r₂ : ℝ) :
    genTriCoshLen 1 0 θ r₁ r₂ = cuspTriCoshLen θ r₁ r₂ := by
  rw [genTriCoshLen_def, cuspTriCoshLen_def]; simp
@[simp, grind =] theorem genTriCoshLen_one_neg_one (θ r₁ r₂ : ℝ) :
    genTriCoshLen 1 (-1) θ r₁ r₂ = hyperIdealTriCoshLen θ r₁ r₂ := by
  rw [genTriCoshLen_def, hyperIdealTriCoshLen_def]; simp

/-- Opposite generalized edge length `l₁₂` in generalized radius coordinates `(r₁, r₂)`. -/
def genTriLen (ε δ : ℤ) (θ r₁ r₂ : ℝ) : ℝ :=
  if ε = 0 then horoTriLen δ θ r₁ r₂ else Real.arcosh (genTriCoshLen ε δ θ r₁ r₂)
theorem genTriLen_def (ε δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriLen ε δ θ r₁ r₂ =
      if ε = 0 then horoTriLen δ θ r₁ r₂ else Real.arcosh (genTriCoshLen ε δ θ r₁ r₂) := rfl
@[simp, grind =] theorem genTriLen_zero (δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriLen 0 δ θ r₁ r₂ = horoTriLen δ θ r₁ r₂ := rfl
@[simp, grind =] theorem genTriLen_one_zero (θ r₁ r₂ : ℝ) :
    genTriLen 1 0 θ r₁ r₂ = cuspTriLen θ r₁ r₂ := by
  rw [genTriLen_def, cuspTriLen_def, genTriCoshLen_one_zero]; simp
@[simp, grind =] theorem genTriLen_one_neg_one (θ r₁ r₂ : ℝ) :
    genTriLen 1 (-1) θ r₁ r₂ = hyperIdealTriLen θ r₁ r₂ := by
  rw [genTriLen_def, hyperIdealTriLen_def, genTriCoshLen_one_neg_one]; simp

/-- Admissible generalized-radius domain `Ω_r(ε, δ, θ) ⊆ ℝ × ℝ`. -/
def genTriAdmissibleR (ε δ : ℤ) (θ : ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q.1 ∈ radiusInterval (ε * δ) ∧ q.2 ∈ radiusInterval (ε * δ) ∧
    (ε = -1 → 1 < genTriCoshLen (-1) δ θ q.1 q.2)}
theorem genTriAdmissibleR_def (ε δ : ℤ) (θ : ℝ) :
    genTriAdmissibleR ε δ θ =
      {q : ℝ × ℝ | q.1 ∈ radiusInterval (ε * δ) ∧ q.2 ∈ radiusInterval (ε * δ) ∧
        (ε = -1 → 1 < genTriCoshLen (-1) δ θ q.1 q.2)} := rfl

@[grind =]
theorem mem_genTriAdmissibleR_iff {ε δ : ℤ} {θ : ℝ} {q : ℝ × ℝ} :
    q ∈ genTriAdmissibleR ε δ θ ↔
      q.1 ∈ radiusInterval (ε * δ) ∧ q.2 ∈ radiusInterval (ε * δ) ∧
        (ε = -1 → 1 < genTriCoshLen (-1) δ θ q.1 q.2) := Iff.rfl

/-- For `ε ≠ -1`, `genTriAdmissibleR ε δ θ` equals the full square `radiusInterval (ε * δ) ×ˢ
radiusInterval (ε * δ)`. -/
theorem genTriAdmissibleR_of_ne_neg_one {ε : ℤ} (hε : ε ≠ -1) (δ : ℤ) (θ : ℝ) :
    genTriAdmissibleR ε δ θ = radiusInterval (ε * δ) ×ˢ radiusInterval (ε * δ) := by
  ext ⟨r₁, r₂⟩; simp [genTriAdmissibleR_def, hε]

/-- `genTriAdmissibleR ε δ θ` is open in `ℝ × ℝ`. -/
theorem isOpen_genTriAdmissibleR (ε δ : ℤ) (θ : ℝ) :
    IsOpen (genTriAdmissibleR ε δ θ) := by
  have hprod := (isOpen_radiusInterval (ε * δ)).prod (isOpen_radiusInterval (ε * δ))
  by_cases hε : ε = -1
  · subst hε
    have heq : genTriAdmissibleR (-1) δ θ =
        (radiusInterval ((-1 : ℤ) * δ) ×ˢ radiusInterval ((-1 : ℤ) * δ)) ∩
          {q : ℝ × ℝ | 1 < genTriCoshLen (-1) δ θ q.1 q.2} := by
      ext ⟨r₁, r₂⟩; simp [genTriAdmissibleR_def, and_assoc]
    rw [heq]
    have hcont : Continuous (fun q : ℝ × ℝ ↦ genTriCoshLen (-1) δ θ q.1 q.2) := by
      simp only [genTriCoshLen_def]; split_ifs <;> fun_prop
    exact hprod.inter (isOpen_lt continuous_const hcont)
  · rw [genTriAdmissibleR_of_ne_neg_one hε]; exact hprod

/-- Exact coordinate bridge: `genTriCoshLen` in `r`-coordinates equals `genTriCoshLenU` in
`u`-coordinates for all six `ε ∈ {-1, 1}`, `δ ∈ {-1, 0, 1}` types. -/
theorem genTriCoshLen_genRadiusOfU {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) (θ : ℝ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ genUInterval (ε * δ)) (hu₂ : u₂ ∈ genUInterval (ε * δ)) :
    genTriCoshLen ε δ θ (genRadiusOfU (ε * δ) u₁) (genRadiusOfU (ε * δ) u₂) =
      genTriCoshLenU ε δ θ u₁ u₂ := by
  rcases hδ with rfl | rfl | rfl
  · rcases hε with rfl | rfl
    · have hs1 := (genVertexS_neg hu₁).ne; have hs2 := (genVertexS_neg hu₂).ne
      simp only [Int.reduceNeg, one_mul, genUInterval_neg_one, genVertexS_neg_one]
        at hu₁ hu₂ hs1 hs2 ⊢
      rw [genTriCoshLen_def, genTriCoshLenU_def]
      simp only [Int.reduceNeg, one_mul, ↓reduceIte, show (-1 : ℤ) ≠ 0 by decide,
        show (-1 : ℤ) ≠ 1 by decide, cosh_genRadiusOfU_neg_one hu₁, cosh_genRadiusOfU_neg_one hu₂,
        sinh_genRadiusOfU_neg_one hu₁, sinh_genRadiusOfU_neg_one hu₂,
        genVertexC_neg_one, genVertexS_neg_one, genAngleC_neg_one]; push_cast; field
    · simp only [Int.reduceNeg, Int.reduceMul, genUInterval_one, mem_Iio] at hu₁ hu₂ ⊢
      have hs1 := (Real.sinh_neg_iff.mpr hu₁).ne; have hs2 := (Real.sinh_neg_iff.mpr hu₂).ne
      rw [genTriCoshLen_def, genTriCoshLenU_def]
      simp only [Int.reduceNeg, Int.reduceMul, ↓reduceIte, show (-1 : ℤ) ≠ 0 by decide,
        show (-1 : ℤ) ≠ 1 by decide, cosh_genRadiusOfU_one hu₁, cosh_genRadiusOfU_one hu₂,
        sinh_genRadiusOfU_one hu₁, sinh_genRadiusOfU_one hu₂,
        genVertexC_one, genVertexS_one, genAngleC_neg_one]; push_cast; field
  · simp only [mul_zero, genUInterval_zero, mem_Iio] at hu₁ hu₂ ⊢
    have := hu₁.ne; have := hu₂.ne
    have hexp1 : Real.exp (radiusOfU u₁) = -2 / u₁ := by
      rw [radiusOfU_def, Real.exp_neg, Real.exp_log (by linarith : 0 < -u₁ / 2)]; field
    have hexp2 : Real.exp (radiusOfU u₂) = -2 / u₂ := by
      rw [radiusOfU_def, Real.exp_neg, Real.exp_log (by linarith : 0 < -u₂ / 2)]; field
    rw [genTriCoshLen_def, genTriCoshLenU_def]; simp only [↓reduceIte, genRadiusOfU_zero]
    rw [Real.exp_add, Real.cosh_eq,
      show radiusOfU u₁ - radiusOfU u₂ = radiusOfU u₁ + -radiusOfU u₂ by ring,
      show -(radiusOfU u₁ + -radiusOfU u₂) = -radiusOfU u₁ + radiusOfU u₂ by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_neg, hexp1, hexp2]
    rcases hε with rfl | rfl <;> push_cast <;> field
  · rcases hε with rfl | rfl
    · simp only [one_mul, genUInterval_one, mem_Iio] at hu₁ hu₂ ⊢
      have hs1 := (Real.sinh_neg_iff.mpr hu₁).ne; have hs2 := (Real.sinh_neg_iff.mpr hu₂).ne
      rw [genTriCoshLen_def, genTriCoshLenU_def]
      simp only [one_mul, ↓reduceIte, one_ne_zero, cosh_genRadiusOfU_one hu₁,
        cosh_genRadiusOfU_one hu₂, sinh_genRadiusOfU_one hu₁, sinh_genRadiusOfU_one hu₂,
        genVertexC_one, genVertexS_one, genAngleC_one]; push_cast; field
    · have hs1 := (genVertexS_neg hu₁).ne; have hs2 := (genVertexS_neg hu₂).ne
      simp only [Int.reduceNeg, mul_one, genUInterval_neg_one, genVertexS_neg_one]
        at hu₁ hu₂ hs1 hs2 ⊢
      rw [genTriCoshLen_def, genTriCoshLenU_def]
      simp only [Int.reduceNeg, mul_one, ↓reduceIte, one_ne_zero, show (-1 : ℤ) ≠ 1 by decide,
        cosh_genRadiusOfU_neg_one hu₁, cosh_genRadiusOfU_neg_one hu₂,
        sinh_genRadiusOfU_neg_one hu₁, sinh_genRadiusOfU_neg_one hu₂,
        genVertexC_neg_one, genVertexS_neg_one, genAngleC_one]; push_cast; field

/-- Coordinate bridge expressing `genTriCoshLen` via `genTriCoshLenU` and `genUOfRadius`. -/
theorem genTriCoshLenU_genUOfRadius {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) (θ : ℝ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ radiusInterval (ε * δ)) (hr₂ : r₂ ∈ radiusInterval (ε * δ)) :
    genTriCoshLenU ε δ θ (genUOfRadius (ε * δ) r₁) (genUOfRadius (ε * δ) r₂) =
      genTriCoshLen ε δ θ r₁ r₂ := by
  rw [← genTriCoshLen_genRadiusOfU hε hδ θ
    (genUOfRadius_mem_genUInterval hr₁) (genUOfRadius_mem_genUInterval hr₂),
    genRadiusOfU_genUOfRadius hr₁, genRadiusOfU_genUOfRadius hr₂]

private lemma cosh_lt_cosh_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.cosh a < Real.cosh b ↔ a < b := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
  have hea := Real.one_le_exp ha; have heb := Real.one_le_exp hb
  have ha_ne : Real.exp a ≠ 0 := by positivity
  have hb_ne : Real.exp b ≠ 0 := by positivity
  have hpos_ab : 0 < Real.exp a * Real.exp b := by positivity
  constructor
  · intro h; by_contra hba
    have hexp := Real.exp_le_exp.mpr (not_lt.mp hba)
    have hprod := one_le_mul_of_one_le_of_one_le hea heb
    have hle : (Real.exp b + (Real.exp b)⁻¹) / 2 ≤ (Real.exp a + (Real.exp a)⁻¹) / 2 := by
      rw [div_le_div_iff_of_pos_right two_pos, ← sub_nonneg,
        show Real.exp a + (Real.exp a)⁻¹ - (Real.exp b + (Real.exp b)⁻¹) =
          (Real.exp a - Real.exp b) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b)
          by field]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos_ab.le
    linarith
  · intro hab
    have hexp := Real.exp_lt_exp.mpr hab
    rw [div_lt_div_iff_of_pos_right two_pos, ← sub_pos,
      show Real.exp b + (Real.exp b)⁻¹ - (Real.exp a + (Real.exp a)⁻¹) =
        (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) / (Real.exp a * Real.exp b)
        by field]
    exact div_pos (mul_pos (by linarith) (by nlinarith)) hpos_ab

/-- Geometric characterization of `genTriAdmissibleU` via `1 < genTriCoshLenU`. -/
theorem mem_genTriAdmissibleU_iff_one_lt_coshLenU {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ genUInterval (ε * δ)) (hu₂ : u₂ ∈ genUInterval (ε * δ)) :
    (u₁, u₂) ∈ genTriAdmissibleU ε δ θ ↔ 1 < genTriCoshLenU ε δ θ u₁ u₂ := by
  have hθ_pos := pos_of_mem_angleInterval hθ
  rw [mem_genTriAdmissibleU_iff]; simp only [hu₁, hu₂, true_and]
  rcases hδ with rfl | rfl | rfl
  · have hden := mul_pos_of_neg_of_neg (genVertexS_neg hu₁) (genVertexS_neg hu₂)
    rw [genTriCoshLenU_def]
    simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.cast_neg, Int.cast_one,
      genAngleC_neg_one, one_lt_div hden]
    rcases hε with rfl | rfl
    · simp only [show (1 : ℤ) ≠ -1 by decide, IsEmpty.forall_iff, true_iff, Int.reduceNeg,
        one_mul, genVertexC_neg_one, genVertexS_neg_one]
      have hcosh_gt : 1 < Real.cosh θ := by
        rw [← Real.cosh_zero]; exact (cosh_lt_cosh_iff_of_nonneg le_rfl hθ_pos.le).mpr hθ_pos
      linarith [Real.cos_sub u₁ u₂, Real.cos_le_one (u₁ - u₂)]
    · simp only [forall_const, Int.reduceNeg, Int.reduceMul, genVertexC_one, genVertexS_one]
      simp only [Int.reduceNeg, Int.reduceMul, genUInterval_one, mem_Iio] at hu₁ hu₂
      have hcosh_add : Real.cosh (-(u₁ + u₂)) =
          Real.cosh u₁ * Real.cosh u₂ + Real.sinh u₁ * Real.sinh u₂ := by
        rw [Real.cosh_neg, Real.cosh_add]
      calc -θ < u₁ + u₂ ↔ -(u₁ + u₂) < θ := by constructor <;> intro h <;> linarith
        _ ↔ Real.cosh (-(u₁ + u₂)) < Real.cosh θ :=
            (cosh_lt_cosh_iff_of_nonneg (by linarith) hθ_pos.le).symm
        _ ↔ Real.sinh u₁ * Real.sinh u₂ < -1 * (Real.cosh u₁ * Real.cosh u₂ - Real.cosh θ) := by
            constructor <;> intro h <;> linarith [hcosh_add]
  · simp only [mul_zero, genUInterval_zero, mem_Iio] at hu₁ hu₂
    have hden : 0 < 2 * u₁ * u₂ := by nlinarith
    rw [genTriCoshLenU_def]; simp only [↓reduceIte, one_lt_div hden]
    rcases hε with rfl | rfl
    · simp only [show (1 : ℤ) ≠ -1 by decide, IsEmpty.forall_iff, true_iff, Int.cast_one]
      linarith [show 0 < 4 * θ ^ 2 + (u₁ - u₂) ^ 2 by positivity]
    · simp only [forall_const, Int.reduceNeg, Int.cast_neg, Int.cast_one]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [show 0 < 2 * θ - u₁ - u₂ by linarith]⟩
  · rw [angleInterval_one, mem_Ioo] at hθ
    have hden := mul_pos_of_neg_of_neg (genVertexS_neg hu₁) (genVertexS_neg hu₂)
    rw [genTriCoshLenU_def]
    simp only [one_ne_zero, ↓reduceIte, Int.cast_one, one_mul, genAngleC_one, one_lt_div hden]
    rcases hε with rfl | rfl
    · simp only [show (1 : ℤ) ≠ -1 by decide, IsEmpty.forall_iff, true_iff, one_mul,
        genVertexC_one, genVertexS_one]
      have hcos_lt : Real.cos θ < 1 := by
        rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      linarith [Real.cosh_sub u₁ u₂, Real.one_le_cosh (u₁ - u₂)]
    · simp only [forall_const, Int.reduceNeg, mul_one, genVertexC_neg_one, genVertexS_neg_one]
      simp only [Int.reduceNeg, mul_one, genUInterval_neg_one, mem_Ioo] at hu₁ hu₂
      have hcos_add : Real.cos (-(u₁ + u₂)) =
          Real.cos u₁ * Real.cos u₂ - Real.sin u₁ * Real.sin u₂ := by
        rw [Real.cos_neg, Real.cos_add]
      calc -θ < u₁ + u₂ ↔ -(u₁ + u₂) < θ := by constructor <;> intro h <;> linarith
        _ ↔ Real.cos θ < Real.cos (-(u₁ + u₂)) :=
            (Real.strictAntiOn_cos.lt_iff_gt ⟨hθ.1.le, hθ.2.le⟩
              ⟨by linarith [hu₁.2, hu₂.2], by linarith [hu₁.1, hu₂.1]⟩).symm
        _ ↔ Real.sin u₁ * Real.sin u₂ < Real.cos u₁ * Real.cos u₂ - Real.cos θ := by
            constructor <;> intro h <;> linarith [hcos_add]

/-- Every admissible pair `p ∈ genTriAdmissibleU ε δ θ` (`ε ∈ {-1, 1}`) satisfies
`1 < genTriCoshLenU ε δ θ p.1 p.2`. -/
theorem one_lt_genTriCoshLenU_of_mem_admissibleU {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    1 < genTriCoshLenU ε δ θ p.1 p.2 :=
  (mem_genTriAdmissibleU_iff_one_lt_coshLenU hε hδ hθ hp.1 hp.2.1).mp hp

/-- Diffeomorphic correspondence between `genTriAdmissibleR` and `genTriAdmissibleU`. -/
theorem mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU {ε δ : ℤ}
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ radiusInterval (ε * δ)) (hr₂ : r₂ ∈ radiusInterval (ε * δ)) :
    (r₁, r₂) ∈ genTriAdmissibleR ε δ θ ↔
      (genUOfRadius (ε * δ) r₁, genUOfRadius (ε * δ) r₂) ∈ genTriAdmissibleU ε δ θ := by
  have hu₁ := genUOfRadius_mem_genUInterval hr₁; have hu₂ := genUOfRadius_mem_genUInterval hr₂
  by_cases hε : ε = -1
  · subst hε
    rw [mem_genTriAdmissibleU_iff_one_lt_coshLenU (Or.inr rfl) hδ hθ hu₁ hu₂,
      genTriCoshLenU_genUOfRadius (Or.inr rfl) hδ θ hr₁ hr₂, mem_genTriAdmissibleR_iff]
    exact ⟨fun h ↦ h.2.2 rfl, fun h ↦ ⟨hr₁, hr₂, fun _ ↦ h⟩⟩
  · rw [genTriAdmissibleR_of_ne_neg_one hε, genTriAdmissibleU_of_ne_neg_one hε]
    simp [hr₁, hr₂, hu₁, hu₂]

/-- Every admissible pair `q ∈ genTriAdmissibleR ε δ θ` (`ε ∈ {-1, 1}`) satisfies
`1 < genTriCoshLen ε δ θ q.1 q.2`. -/
theorem one_lt_genTriCoshLen_of_mem_admissibleR {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {q : ℝ × ℝ} (hq : q ∈ genTriAdmissibleR ε δ θ) :
    1 < genTriCoshLen ε δ θ q.1 q.2 := by
  rw [← genTriCoshLenU_genUOfRadius hε hδ θ hq.1 hq.2.1]
  exact one_lt_genTriCoshLenU_of_mem_admissibleU hε hδ hθ
    (p := (genUOfRadius (ε * δ) q.1, genUOfRadius (ε * δ) q.2))
    ((mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU hδ hθ hq.1 hq.2.1).mp hq)

/-- Strict positivity of `genTriLen` on `genTriAdmissibleR` for `ε ∈ {-1, 1}`. -/
theorem genTriLen_pos_of_mem_admissibleR {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {q : ℝ × ℝ} (hq : q ∈ genTriAdmissibleR ε δ θ) :
    0 < genTriLen ε δ θ q.1 q.2 := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  simp only [genTriLen_def, hε0, ↓reduceIte]
  exact Real.arcosh_pos (one_lt_genTriCoshLen_of_mem_admissibleR hε hδ hθ hq)

/-- Hyperbolic cosine law `cosh (genTriLen ε δ θ q.1 q.2) = genTriCoshLen ε δ θ q.1 q.2` on
`genTriAdmissibleR` for `ε ∈ {-1, 1}`. -/
theorem cosh_genTriLen_of_mem_admissibleR {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {q : ℝ × ℝ} (hq : q ∈ genTriAdmissibleR ε δ θ) :
    Real.cosh (genTriLen ε δ θ q.1 q.2) = genTriCoshLen ε δ θ q.1 q.2 := by
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  simp only [genTriLen_def, hε0, ↓reduceIte]
  exact Real.cosh_arcosh (one_lt_genTriCoshLen_of_mem_admissibleR hε hδ hθ hq).le

/-- Cotangent (`ε = 1`) or hyperbolic cotangent (`ε = -1`) of `β₁` in conformal coordinates. -/
def genTriCotOrCothLeftU (ε δ : ℤ) (θ u₁ u₂ : ℝ) : ℝ :=
  if δ = 0 then (-4 * θ ^ 2 + (ε : ℝ) * (u₁ ^ 2 - u₂ ^ 2)) / (4 * θ * u₁)
  else (δ : ℝ) * (genVertexC (ε * δ) u₁ * genAngleC δ θ - genVertexC (ε * δ) u₂) /
    (genVertexS (ε * δ) u₁ * genAngleS δ θ)

theorem genTriCotOrCothLeftU_def (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriCotOrCothLeftU ε δ θ u₁ u₂ =
      if δ = 0 then (-4 * θ ^ 2 + (ε : ℝ) * (u₁ ^ 2 - u₂ ^ 2)) / (4 * θ * u₁)
      else (δ : ℝ) * (genVertexC (ε * δ) u₁ * genAngleC δ θ - genVertexC (ε * δ) u₂) /
        (genVertexS (ε * δ) u₁ * genAngleS δ θ) := rfl

@[simp, grind =] theorem genTriCotOrCothLeftU_one_zero (θ u₁ u₂ : ℝ) :
    genTriCotOrCothLeftU 1 0 θ u₁ u₂ = cuspTriCotLeftU θ u₁ u₂ := by
  rw [genTriCotOrCothLeftU_def, cuspTriCotLeftU_def]; simp; ring

/-- Master Pythagorean identity unifying `1 + ε q(u₁, u₂)²` across `ε ∈ {-1, 1}` and
`δ ∈ {-1, 0, 1}`. -/
theorem one_add_eps_mul_genTriCotOrCothLeftU_sq {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ∈ genUInterval (ε * δ)) (hu₂ : u₂ ∈ genUInterval (ε * δ)) :
    1 + (ε : ℝ) * genTriCotOrCothLeftU ε δ θ u₁ u₂ ^ 2 =
      if δ = 0 then (ε : ℝ) * (genTriCoshLenU ε 0 θ u₁ u₂ ^ 2 - 1) * u₂ ^ 2 / (4 * θ ^ 2)
      else (ε : ℝ) * (genTriCoshLenU ε δ θ u₁ u₂ ^ 2 - 1) * genVertexS (ε * δ) u₂ ^ 2 /
        genAngleS δ θ ^ 2 := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    have := (pos_of_mem_angleInterval hθ).ne'
    have := (neg_of_mem_genUInterval hu₁).ne; have := (neg_of_mem_genUInterval hu₂).ne
    simp only [↓reduceIte, genTriCotOrCothLeftU_def, genTriCoshLenU_def]; field_simp
    rcases hε with rfl | rfl <;> push_cast <;> ring
  · simp only [hδ0, ↓reduceIte, genTriCotOrCothLeftU_def, genTriCoshLenU_def]
    have hδ_pm : δ = 1 ∨ δ = -1 := by
      rcases hδ with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact False.elim (hδ0 rfl)
      · exact Or.inl rfl
    have hμ_pm : ε * δ = 1 ∨ ε * δ = -1 := by
      rcases hε with rfl | rfl <;> rcases hδ_pm with rfl | rfl <;> decide
    have := (genVertexS_neg hu₁).ne; have := (genVertexS_neg hu₂).ne; have := (genAngleS_pos hθ).ne'
    have hpyth1 := genVertex_pyth hμ_pm u₁; have hpyth2 := genVertex_pyth hμ_pm u₂
    have hpytha := genAngle_pyth hδ_pm θ
    rw [Int.cast_mul] at hpyth1 hpyth2; field_simp
    rcases hε with rfl | rfl <;> rcases hδ_pm with rfl | rfl <;>
      push_cast at hpyth1 hpyth2 hpytha ⊢ <;>
      nlinarith [sq_nonneg (genVertexC 1 u₁), sq_nonneg (genVertexC (-1) u₁)]

/-- For `ε = -1` and `p ∈ genTriAdmissibleU (-1) δ θ`, `genTriCotOrCothLeftU > 1`. -/
theorem one_lt_genTriCotOrCothLeftU_neg_one {δ : ℤ} (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : ℝ} (hθ : θ ∈ angleInterval δ) {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU (-1) δ θ) :
    1 < genTriCotOrCothLeftU (-1) δ θ p.1 p.2 := by
  have hc_gt := one_lt_genTriCoshLenU_of_mem_admissibleU (Or.inr rfl) hδ hθ hp
  have hc_sq : 0 < genTriCoshLenU (-1) δ θ p.1 p.2 ^ 2 - 1 := by nlinarith
  have hpyth := one_add_eps_mul_genTriCotOrCothLeftU_sq (Or.inr rfl) hδ hθ hp.1 hp.2.1
  have hsq_gt : 1 < genTriCotOrCothLeftU (-1) δ θ p.1 p.2 ^ 2 := by
    by_cases hδ0 : δ = 0
    · subst hδ0; simp only [↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hpyth
      have hθ_pos := pos_of_mem_angleInterval hθ
      have hprod_pos := mul_pos hc_sq (sq_pos_of_neg (neg_of_mem_genUInterval hp.2.1))
      linarith [div_neg_of_neg_of_pos
        (by linarith : (-1 : ℝ) * (genTriCoshLenU (-1) 0 θ p.1 p.2 ^ 2 - 1) * p.2 ^ 2 < 0)
        (by positivity : 0 < 4 * θ ^ 2)]
    · simp only [hδ0, ↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one] at hpyth
      have hprod_pos := mul_pos hc_sq (sq_pos_of_neg (genVertexS_neg hp.2.1))
      linarith [div_neg_of_neg_of_pos
        (by linarith : (-1 : ℝ) * (genTriCoshLenU (-1) δ θ p.1 p.2 ^ 2 - 1) *
          genVertexS ((-1 : ℤ) * δ) p.2 ^ 2 < 0) (sq_pos_of_pos (genAngleS_pos hθ))]
  have hq_pos : 0 < genTriCotOrCothLeftU (-1) δ θ p.1 p.2 := by
    have hadm := hp.2.2 rfl
    rcases hδ with rfl | rfl | rfl
    · simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte] at hadm
      have hθ_pos := pos_of_mem_angleInterval hθ
      have hu1 := neg_of_mem_genUInterval hp.1; have hu2 := neg_of_mem_genUInterval hp.2.1
      rw [genTriCotOrCothLeftU_def]
      simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.reduceNeg, Int.reduceMul,
        genVertexC_one, genVertexS_one, genAngleC_neg_one, genAngleS_neg_one]
      have hlt_cosh : Real.cosh p.2 < Real.cosh (θ + p.1) := by
        rw [← Real.cosh_neg p.2]
        exact (cosh_lt_cosh_iff_of_nonneg (by linarith) (by linarith)).mpr (by linarith)
      have hcosh_add : Real.cosh (θ + p.1) < Real.cosh p.1 * Real.cosh θ := by
        rw [Real.cosh_add]
        linarith [mul_neg_of_pos_of_neg (Real.sinh_pos_iff.mpr hθ_pos) (Real.sinh_neg_iff.mpr hu1)]
      exact div_pos_of_neg_of_neg (by push_cast; linarith)
        (mul_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr hu1) (Real.sinh_pos_iff.mpr hθ_pos))
    · simp only [↓reduceIte] at hadm
      have hθ_pos := pos_of_mem_angleInterval hθ
      have hu1 := neg_of_mem_genUInterval hp.1; have hu2 := neg_of_mem_genUInterval hp.2.1
      rw [genTriCotOrCothLeftU_def]
      simp only [↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one]
      exact div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
    · simp only [one_ne_zero, ↓reduceIte] at hadm
      have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := by rwa [angleInterval_one] at hθ
      have hu1_mem : p.1 ∈ genUInterval (-1) := hp.1
      have hu2_mem : p.2 ∈ genUInterval (-1) := hp.2.1
      have hu1 : p.1 ∈ Set.Ioo (-(Real.pi / 2)) 0 := by rwa [genUInterval_neg_one] at hu1_mem
      have hu2 : p.2 ∈ Set.Ioo (-(Real.pi / 2)) 0 := by rwa [genUInterval_neg_one] at hu2_mem
      rw [genTriCotOrCothLeftU_def]
      simp only [one_ne_zero, ↓reduceIte, Int.reduceNeg, mul_one, Int.cast_one,
        genVertexC_neg_one, genVertexS_neg_one, genAngleC_one, genAngleS_one]
      have hsin1_neg : Real.sin p.1 < 0 := by simpa using genVertexS_neg hu1_mem
      have hsinθ_pos := Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2
      have hcos_lt : Real.cos (θ + p.1) < Real.cos p.2 := by
        rw [← Real.cos_neg p.2]
        exact Real.strictAntiOn_cos ⟨by linarith [hu2.2], by linarith [hu2.1, Real.pi_pos]⟩
          ⟨by linarith [hu2.2], by linarith [hθ_Ioo.2, hu1.2]⟩ (by linarith)
      have hcos_add : Real.cos p.1 * Real.cos θ < Real.cos (θ + p.1) := by
        rw [Real.cos_add]; linarith [mul_neg_of_neg_of_pos hsin1_neg hsinθ_pos]
      exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos hsin1_neg hsinθ_pos)
  nlinarith

/-- Left generalized inner angle `β₁` in conformal coordinates `(u₁, u₂)`. -/
def genTriBetaLeftU (ε δ : ℤ) (θ u₁ u₂ : ℝ) : ℝ :=
  if ε = 0 then horoTriBetaLeftU δ θ u₁
  else if ε = 1 then arccot (genTriCotOrCothLeftU 1 δ θ u₁ u₂)
  else arccoth (genTriCotOrCothLeftU ε δ θ u₁ u₂)

theorem genTriBetaLeftU_def (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriBetaLeftU ε δ θ u₁ u₂ =
      if ε = 0 then horoTriBetaLeftU δ θ u₁
      else if ε = 1 then arccot (genTriCotOrCothLeftU 1 δ θ u₁ u₂)
      else arccoth (genTriCotOrCothLeftU ε δ θ u₁ u₂) := rfl

/-- Right generalized inner angle `β₂` in conformal coordinates `(u₁, u₂)`. -/
def genTriBetaRightU (ε δ : ℤ) (θ u₁ u₂ : ℝ) : ℝ := genTriBetaLeftU ε δ θ u₂ u₁

theorem genTriBetaRightU_def (ε δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriBetaRightU ε δ θ u₁ u₂ = genTriBetaLeftU ε δ θ u₂ u₁ := rfl

/-- Left generalized inner angle `β₁` in generalized radius coordinates `(r₁, r₂)`. -/
def genTriBetaLeft (ε δ : ℤ) (θ r₁ r₂ : ℝ) : ℝ :=
  genTriBetaLeftU ε δ θ (genUOfRadius (ε * δ) r₁) (genUOfRadius (ε * δ) r₂)
theorem genTriBetaLeft_def (ε δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriBetaLeft ε δ θ r₁ r₂ =
      genTriBetaLeftU ε δ θ (genUOfRadius (ε * δ) r₁) (genUOfRadius (ε * δ) r₂) := rfl

/-- Right generalized inner angle `β₂` in generalized radius coordinates `(r₁, r₂)`. -/
def genTriBetaRight (ε δ : ℤ) (θ r₁ r₂ : ℝ) : ℝ := genTriBetaLeft ε δ θ r₂ r₁
theorem genTriBetaRight_def (ε δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriBetaRight ε δ θ r₁ r₂ = genTriBetaLeft ε δ θ r₂ r₁ := rfl

/-- Coordinate bridge expressing `genTriBetaRight` via `genTriBetaRightU` and `genUOfRadius`. -/
theorem genTriBetaRight_eq_rightU (ε δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriBetaRight ε δ θ r₁ r₂ =
      genTriBetaRightU ε δ θ (genUOfRadius (ε * δ) r₁) (genUOfRadius (ε * δ) r₂) := rfl

@[simp, grind =] theorem genTriBetaLeftU_zero (δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriBetaLeftU 0 δ θ u₁ u₂ = horoTriBetaLeftU δ θ u₁ := rfl
@[simp, grind =] theorem genTriBetaRightU_zero (δ : ℤ) (θ u₁ u₂ : ℝ) :
    genTriBetaRightU 0 δ θ u₁ u₂ = horoTriBetaRightU δ θ u₂ := by
  simp [genTriBetaRightU_def, horoTriBetaRightU_eq_leftU]
@[simp, grind =] theorem genTriBetaLeft_zero (δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriBetaLeft 0 δ θ r₁ r₂ = horoTriBetaLeft δ θ r₁ := by
  rw [genTriBetaLeft_def, genTriBetaLeftU_zero, zero_mul, genUOfRadius_zero, uOfRadius_def,
    horoTriBetaLeft_def]
@[simp, grind =] theorem genTriBetaRight_zero (δ : ℤ) (θ r₁ r₂ : ℝ) :
    genTriBetaRight 0 δ θ r₁ r₂ = horoTriBetaRight δ θ r₂ := by
  rw [genTriBetaRight_def, genTriBetaLeft_zero, horoTriBetaRight_def, horoTriBetaLeft_def,
    horoTriBetaRightU_eq_leftU]
@[simp, grind =] theorem genTriBetaLeftU_one_zero (θ u₁ u₂ : ℝ) :
    genTriBetaLeftU 1 0 θ u₁ u₂ = cuspTriBetaLeftU θ u₁ u₂ := by
  rw [genTriBetaLeftU_def, arccot_def, genTriCotOrCothLeftU_one_zero, cuspTriBetaLeftU_def,
    cuspTriCotLeftU_def]; simp
@[simp, grind =] theorem genTriBetaRightU_one_zero (θ u₁ u₂ : ℝ) :
    genTriBetaRightU 1 0 θ u₁ u₂ = cuspTriBetaRightU θ u₁ u₂ :=
  genTriBetaLeftU_one_zero θ u₂ u₁
@[simp, grind =] theorem genTriBetaLeft_one_zero (θ r₁ r₂ : ℝ) :
    genTriBetaLeft 1 0 θ r₁ r₂ = cuspTriBetaLeft θ r₁ r₂ := by
  rw [genTriBetaLeft_def, genTriBetaLeftU_one_zero, mul_zero, genUOfRadius_zero,
    genUOfRadius_zero, uOfRadius_def, uOfRadius_def, cuspTriBetaLeft_def]
@[simp, grind =] theorem genTriBetaRight_one_zero (θ r₁ r₂ : ℝ) :
    genTriBetaRight 1 0 θ r₁ r₂ = cuspTriBetaRight θ r₁ r₂ :=
  genTriBetaLeft_one_zero θ r₂ r₁

/-- Uniform angle-range membership: `genTriBetaLeftU ε δ θ p.1 p.2 ∈ angleInterval ε`. -/
theorem genTriBetaLeftU_mem_angleInterval {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    genTriBetaLeftU ε δ θ p.1 p.2 ∈ angleInterval ε := by
  rcases hε with rfl | rfl | rfl
  · rw [genTriBetaLeftU_def, angleInterval_neg_one, mem_Ioi]
    simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    exact arccoth_pos (one_lt_genTriCotOrCothLeftU_neg_one hδ hθ hp)
  · rw [genTriBetaLeftU_zero, angleInterval_zero, mem_Ioi]
    have hθ_ite : if δ = 1 then θ ∈ Set.Ioo 0 Real.pi else 0 < θ := by
      by_cases h1 : δ = 1 <;> simpa [angleInterval_def, h1] using hθ
    exact horoTriBetaLeftU_pos hθ_ite (neg_of_mem_genUInterval hp.1)
  · rw [genTriBetaLeftU_def, angleInterval_one]
    simp only [one_ne_zero, ↓reduceIte]; exact mem_Ioo_arccot _

/-- Uniform angle-range membership: `genTriBetaRightU ε δ θ p.1 p.2 ∈ angleInterval ε`. -/
theorem genTriBetaRightU_mem_angleInterval {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    genTriBetaRightU ε δ θ p.1 p.2 ∈ angleInterval ε :=
  genTriBetaLeftU_mem_angleInterval hε hδ hθ (p := (p.2, p.1)) (swap_mem_genTriAdmissibleU hp)

/-- Uniform angle-range membership: `genTriBetaLeft ε δ θ q.1 q.2 ∈ angleInterval ε`. -/
theorem genTriBetaLeft_mem_angleInterval {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {q : ℝ × ℝ} (hq : q ∈ genTriAdmissibleR ε δ θ) :
    genTriBetaLeft ε δ θ q.1 q.2 ∈ angleInterval ε :=
  genTriBetaLeftU_mem_angleInterval hε hδ hθ
    (p := (genUOfRadius (ε * δ) q.1, genUOfRadius (ε * δ) q.2))
    ((mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU hδ hθ hq.1 hq.2.1).mp hq)

/-- Uniform angle-range membership: `genTriBetaRight ε δ θ q.1 q.2 ∈ angleInterval ε`. -/
theorem genTriBetaRight_mem_angleInterval {ε δ : ℤ} (hε : ε = -1 ∨ ε = 0 ∨ ε = 1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {q : ℝ × ℝ} (hq : q ∈ genTriAdmissibleR ε δ θ) :
    genTriBetaRight ε δ θ q.1 q.2 ∈ angleInterval ε :=
  genTriBetaRightU_mem_angleInterval hε hδ hθ
    (p := (genUOfRadius (ε * δ) q.1, genUOfRadius (ε * δ) q.2))
    ((mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU hδ hθ hq.1 hq.2.1).mp hq)

@[simp, grind =] theorem cot_genTriBetaLeftU_one (δ : ℤ) (θ u₁ u₂ : ℝ) :
    Real.cot (genTriBetaLeftU 1 δ θ u₁ u₂) = genTriCotOrCothLeftU 1 δ θ u₁ u₂ := by
  rw [genTriBetaLeftU_def]; simp [cot_arccot]

@[simp, grind =] theorem coth_genTriBetaLeftU_neg_one {δ : ℤ} (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : ℝ} (hθ : θ ∈ angleInterval δ) {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU (-1) δ θ) :
    Real.cosh (genTriBetaLeftU (-1) δ θ p.1 p.2) /
      Real.sinh (genTriBetaLeftU (-1) δ θ p.1 p.2) =
      genTriCotOrCothLeftU (-1) δ θ p.1 p.2 := by
  rw [genTriBetaLeftU_def]
  simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
  exact coth_arccoth (one_lt_genTriCotOrCothLeftU_neg_one hδ hθ hp)

/-- Compatibility of `genTriBetaLeft 1 (-1)` with `hyperIdealTriBetaLeft` for `θ, r₁, r₂ > 0`. -/
theorem genTriBetaLeft_one_neg_one {θ r₁ r₂ : ℝ} (hθ : 0 < θ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    genTriBetaLeft 1 (-1) θ r₁ r₂ = hyperIdealTriBetaLeft θ r₁ r₂ := by
  have hr₁_mem : r₁ ∈ radiusInterval (-1) := by rwa [radiusInterval_neg_one]
  have hr₂_mem : r₂ ∈ radiusInterval (-1) := by rwa [radiusInterval_neg_one]
  let u₁ := genUOfRadius (-1) r₁; let u₂ := genUOfRadius (-1) r₂
  have hu₁_eq : genUOfRadius (-1) r₁ = u₁ := rfl; have hu₂_eq : genUOfRadius (-1) r₂ = u₂ := rfl
  have hu₁_mem : u₁ ∈ genUInterval (1 * (-1)) := by
    rw [one_mul]; exact genUOfRadius_mem_genUInterval hr₁_mem
  have hu₂_mem : u₂ ∈ genUInterval (1 * (-1)) := by
    rw [one_mul]; exact genUOfRadius_mem_genUInterval hr₂_mem
  have hu₁ : u₁ ∈ Set.Ioo (-(Real.pi / 2)) 0 := by simpa [one_mul] using hu₁_mem
  have hu₂ : u₂ ∈ Set.Ioo (-(Real.pi / 2)) 0 := by simpa [one_mul] using hu₂_mem
  have hθ_mem : θ ∈ angleInterval (-1) := by rwa [angleInterval_neg_one]
  have hadm_u : (u₁, u₂) ∈ genTriAdmissibleU 1 (-1) θ := ⟨hu₁_mem, hu₂_mem, fun h ↦ by cases h⟩
  have hβ1_Ioo : genTriBetaLeft 1 (-1) θ r₁ r₂ ∈ Set.Ioo 0 Real.pi := by
    rw [genTriBetaLeft_def, show (1 : ℤ) * (-1) = -1 by decide, genTriBetaLeftU_def]
    simp only [one_ne_zero, ↓reduceIte]; exact mem_Ioo_arccot _
  have hβ2_Ioo := hyperIdealTriBetaLeft_mem_Ioo hθ r₁ r₂
  refine Real.strictAntiOn_cos.injOn ⟨hβ1_Ioo.1.le, hβ1_Ioo.2.le⟩ ⟨hβ2_Ioo.1.le, hβ2_Ioo.2.le⟩ ?_
  have hr₁_1 : r₁ ∈ radiusInterval (1 * (-1)) := by rwa [one_mul]
  have hr₂_1 : r₂ ∈ radiusInterval (1 * (-1)) := by rwa [one_mul]
  rw [cos_hyperIdealTriBetaLeft hθ, hyperIdealTriCosLeft_def, ← genTriCoshLen_one_neg_one,
    ← genTriCoshLenU_genUOfRadius (Or.inl rfl) (Or.inl rfl) θ hr₁_1 hr₂_1]
  simp only [one_mul, hu₁_eq, hu₂_eq]
  have hr₁_eq := (genRadiusOfU_genUOfRadius hr₁_mem).symm
  have hr₂_eq := (genRadiusOfU_genUOfRadius hr₂_mem).symm
  have hpyth := one_add_eps_mul_genTriCotOrCothLeftU_sq (Or.inl rfl) (Or.inl rfl)
    hθ_mem hu₁_mem hu₂_mem
  simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.cast_one, one_mul, Int.reduceNeg,
    genVertexS_neg_one, genAngleS_neg_one] at hpyth
  have hc_gt := one_lt_genTriCoshLenU_of_mem_admissibleU (Or.inl rfl) (Or.inl rfl) hθ_mem hadm_u
  have hc_sq : 0 < genTriCoshLenU 1 (-1) θ u₁ u₂ ^ 2 - 1 := by nlinarith
  have hs1_neg : Real.sin u₁ < 0 := by simpa [one_mul] using genVertexS_neg hu₁_mem
  have hs2_neg : Real.sin u₂ < 0 := by simpa [one_mul] using genVertexS_neg hu₂_mem
  have hsinh_pos := Real.sinh_pos_iff.mpr hθ
  have hsqrt_eq : Real.sqrt (1 + genTriCotOrCothLeftU 1 (-1) θ u₁ u₂ ^ 2) =
      Real.sqrt (genTriCoshLenU 1 (-1) θ u₁ u₂ ^ 2 - 1) * (-Real.sin u₂) / Real.sinh θ := by
    rw [hpyth, Real.sqrt_div (mul_nonneg hc_sq.le (sq_nonneg _)), Real.sqrt_mul hc_sq.le,
      Real.sqrt_sq_eq_abs, Real.sqrt_sq hsinh_pos.le, abs_of_neg hs2_neg]
  rw [genTriBetaLeft_def, show (1 : ℤ) * (-1) = -1 by decide, hu₁_eq, hu₂_eq, genTriBetaLeftU_def]
  simp only [one_ne_zero, ↓reduceIte]
  rw [cos_arccot, hsqrt_eq, genTriCotOrCothLeftU_def]
  simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Int.reduceNeg, one_mul, Int.cast_neg,
    Int.cast_one, genVertexC_neg_one, genVertexS_neg_one, genAngleC_neg_one, genAngleS_neg_one]
  rw [hr₁_eq, hr₂_eq, sinh_genRadiusOfU_neg_one hu₁, sinh_genRadiusOfU_neg_one hu₂,
    cosh_genRadiusOfU_neg_one hu₁, cosh_genRadiusOfU_neg_one hu₂]
  have := (Real.sqrt_pos.mpr hc_sq).ne'; have := hs1_neg.ne; have := hs2_neg.ne
  have := hsinh_pos.ne'; field

/-- Compatibility of `genTriBetaRight 1 (-1)` with `hyperIdealTriBetaRight` for `θ, r₁, r₂ > 0`. -/
theorem genTriBetaRight_one_neg_one {θ r₁ r₂ : ℝ} (hθ : 0 < θ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    genTriBetaRight 1 (-1) θ r₁ r₂ = hyperIdealTriBetaRight θ r₁ r₂ :=
  genTriBetaLeft_one_neg_one hθ hr₂ hr₁

/-- Unified sine/hyperbolic-sine law in conformal coordinates across `ε ∈ {-1, 1}`,
`δ ∈ {-1, 0, 1}`. -/
theorem genTri_sine_hyperbolicSine_u {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1) {θ : ℝ} (hθ : θ ∈ angleInterval δ)
    {p : ℝ × ℝ} (hp : p ∈ genTriAdmissibleU ε δ θ) :
    (if ε = 1 then Real.sin (genTriBetaLeftU 1 δ θ p.1 p.2)
      else Real.sinh (genTriBetaLeftU (-1) δ θ p.1 p.2)) =
      if δ = 0 then 2 * θ / ((-p.2) * Real.sqrt (genTriCoshLenU ε 0 θ p.1 p.2 ^ 2 - 1))
      else genAngleS δ θ /
        ((-genVertexS (ε * δ) p.2) * Real.sqrt (genTriCoshLenU ε δ θ p.1 p.2 ^ 2 - 1)) := by
  have hc_gt := one_lt_genTriCoshLenU_of_mem_admissibleU hε hδ hθ hp
  have hc_sq : 0 < genTriCoshLenU ε δ θ p.1 p.2 ^ 2 - 1 := by nlinarith
  have hpyth := one_add_eps_mul_genTriCotOrCothLeftU_sq hε hδ hθ hp.1 hp.2.1
  have hθ_pos := pos_of_mem_angleInterval hθ
  rcases hε with rfl | rfl
  · simp only [↓reduceIte, Int.cast_one, one_mul] at hpyth ⊢
    rw [genTriBetaLeftU_def]; simp only [one_ne_zero, ↓reduceIte]; rw [sin_arccot]
    by_cases hδ0 : δ = 0
    · subst hδ0; simp only [↓reduceIte] at hpyth hc_sq ⊢
      have hu2_neg := neg_of_mem_genUInterval hp.2.1
      rw [hpyth, show (4 * θ ^ 2 : ℝ) = (2 * θ) ^ 2 by ring,
        Real.sqrt_div (mul_nonneg hc_sq.le (sq_nonneg _)), Real.sqrt_mul hc_sq.le,
        Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity), abs_of_neg hu2_neg]
      have := (Real.sqrt_pos.mpr hc_sq).ne'; have := hu2_neg.ne; have := hθ_pos.ne'; field
    · simp only [hδ0, ↓reduceIte] at hpyth ⊢
      have hp2_mem : p.2 ∈ genUInterval δ := by simpa only [one_mul] using hp.2.1
      have hs2_neg := genVertexS_neg hp2_mem; have hsa_pos := genAngleS_pos hθ
      rw [hpyth, Real.sqrt_div (mul_nonneg hc_sq.le (sq_nonneg _)), Real.sqrt_mul hc_sq.le,
        Real.sqrt_sq_eq_abs, Real.sqrt_sq hsa_pos.le, abs_of_neg hs2_neg]
      have := (Real.sqrt_pos.mpr hc_sq).ne'; have := hs2_neg.ne; have := hsa_pos.ne'; field
  · simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, Int.reduceNeg, Int.cast_neg,
      Int.cast_one] at hpyth ⊢
    rw [genTriBetaLeftU_def]
    simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
    rw [sinh_arccoth (one_lt_genTriCotOrCothLeftU_neg_one hδ hθ hp)]
    by_cases hδ0 : δ = 0
    · subst hδ0; simp only [↓reduceIte] at hpyth hc_sq ⊢
      have hu2_neg := neg_of_mem_genUInterval hp.2.1
      have hrad : genTriCotOrCothLeftU (-1) 0 θ p.1 p.2 ^ 2 - 1 =
          (genTriCoshLenU (-1) 0 θ p.1 p.2 ^ 2 - 1) * p.2 ^ 2 / (2 * θ) ^ 2 := by
        rw [show (2 * θ) ^ 2 = 4 * θ ^ 2 by ring]; linear_combination -hpyth
      rw [hrad, Real.sqrt_div (mul_nonneg hc_sq.le (sq_nonneg _)), Real.sqrt_mul hc_sq.le,
        Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity), abs_of_neg hu2_neg]
      have := (Real.sqrt_pos.mpr hc_sq).ne'; have := hu2_neg.ne; have := hθ_pos.ne'; field
    · simp only [hδ0, ↓reduceIte] at hpyth ⊢
      have hs2_neg := genVertexS_neg hp.2.1; have hsa_pos := genAngleS_pos hθ
      have hrad : genTriCotOrCothLeftU (-1) δ θ p.1 p.2 ^ 2 - 1 =
          (genTriCoshLenU (-1) δ θ p.1 p.2 ^ 2 - 1) *
            genVertexS ((-1 : ℤ) * δ) p.2 ^ 2 / genAngleS δ θ ^ 2 := by linear_combination -hpyth
      rw [hrad, Real.sqrt_div (mul_nonneg hc_sq.le (sq_nonneg _)), Real.sqrt_mul hc_sq.le,
        Real.sqrt_sq_eq_abs, Real.sqrt_sq hsa_pos.le, abs_of_neg hs2_neg]
      have := (Real.sqrt_pos.mpr hc_sq).ne'; have := hs2_neg.ne; have := hsa_pos.ne'; field

/-- Unified hyperbolic sine law in `r`-coordinates across all six `ε ∈ {-1, 1}`, `δ ∈ {-1, 0, 1}`
types. -/
theorem genTri_sine_law {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = -1 ∨ δ = 0 ∨ δ = 1)
    {θ : ℝ} (hθ : θ ∈ angleInterval δ) {q : ℝ × ℝ} (hq : q ∈ genTriAdmissibleR ε δ θ) :
    (if ε = 1 then Real.sin (genTriBetaLeft 1 δ θ q.1 q.2)
      else Real.sinh (genTriBetaLeft (-1) δ θ q.1 q.2)) *
      Real.sinh (genTriLen ε δ θ q.1 q.2) =
      if δ = 0 then θ * Real.exp q.2
      else if ε * δ = 1 then genAngleS δ θ * Real.sinh q.2
      else genAngleS δ θ * Real.cosh q.2 := by
  have hr₁ : q.1 ∈ radiusInterval (ε * δ) := hq.1
  have hr₂ : q.2 ∈ radiusInterval (ε * δ) := hq.2.1
  have hadm_u := (mem_genTriAdmissibleR_iff_mem_genTriAdmissibleU hδ hθ hr₁ hr₂).mp hq
  have hsin := genTri_sine_hyperbolicSine_u hε hδ hθ
    (p := (genUOfRadius (ε * δ) q.1, genUOfRadius (ε * δ) q.2)) hadm_u
  have hc_gt := one_lt_genTriCoshLen_of_mem_admissibleR hε hδ hθ hq
  have hc_sq : 0 < genTriCoshLen ε δ θ q.1 q.2 ^ 2 - 1 := by nlinarith
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have hsinh_l : Real.sinh (genTriLen ε δ θ q.1 q.2) =
      Real.sqrt (genTriCoshLen ε δ θ q.1 q.2 ^ 2 - 1) := by
    simp only [genTriLen_def, hε0, ↓reduceIte]; rw [Real.sinh_arcosh hc_gt.le]
  have hsq_ne := (Real.sqrt_pos.mpr hc_sq).ne'
  have hc_eq := genTriCoshLenU_genUOfRadius hε hδ θ hr₁ hr₂
  rw [hsinh_l, show (if ε = 1 then Real.sin (genTriBetaLeft 1 δ θ q.1 q.2)
      else Real.sinh (genTriBetaLeft (-1) δ θ q.1 q.2)) =
      (if ε = 1 then Real.sin (genTriBetaLeftU 1 δ θ
          (genUOfRadius (ε * δ) q.1) (genUOfRadius (ε * δ) q.2))
        else Real.sinh (genTriBetaLeftU (-1) δ θ
          (genUOfRadius (ε * δ) q.1) (genUOfRadius (ε * δ) q.2))) by
      rcases hε with rfl | rfl <;> rfl, hsin]
  by_cases hδ0 : δ = 0
  · subst hδ0; simp only [↓reduceIte] at hc_eq hsq_ne ⊢
    rw [hc_eq]; simp only [mul_zero, genUOfRadius_zero, exp_eq_neg_two_div_uOfRadius q.2]
    have := uOfRadius_ne_zero q.2; field
  · simp only [hδ0, ↓reduceIte, hc_eq]
    have hμ_pm : ε * δ = 1 ∨ ε * δ = -1 := by
      rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl | rfl <;> simp_all
    rcases hμ_pm with hμ | hμ
    · simp only [hμ, ↓reduceIte, genVertexS_one]
      have hr₂_1 : q.2 ∈ radiusInterval 1 := hμ ▸ hr₂
      have hu₂_neg := neg_of_mem_genUInterval (genUOfRadius_mem_genUInterval hr₂_1)
      have hsinh_r₂ : Real.sinh q.2 = -1 / Real.sinh (genUOfRadius 1 q.2) := by
        conv_lhs => rw [← genRadiusOfU_genUOfRadius hr₂_1]
        exact sinh_genRadiusOfU_one hu₂_neg
      rw [hsinh_r₂]; have := (Real.sinh_neg_iff.mpr hu₂_neg).ne; field
    · simp only [hμ, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, genVertexS_neg_one]
      have hr₂_m1 : q.2 ∈ radiusInterval (-1) := hμ ▸ hr₂
      have hu₂_mem := genUOfRadius_mem_genUInterval hr₂_m1
      have hu₂_m1 : genUOfRadius (-1) q.2 ∈ Set.Ioo (-(Real.pi / 2)) 0 := by
        rwa [genUInterval_neg_one] at hu₂_mem
      have hcosh_r₂ : Real.cosh q.2 = -1 / Real.sin (genUOfRadius (-1) q.2) := by
        conv_lhs => rw [← genRadiusOfU_genUOfRadius hr₂_m1]
        exact cosh_genRadiusOfU_neg_one hu₂_m1
      rw [hcosh_r₂]
      have hs_neg : Real.sin (genUOfRadius (-1) q.2) < 0 := by simpa using genVertexS_neg hu₂_mem
      have := hs_neg.ne; field

/-! ### 4. Hyper-Ideal Domain Counterexamples and Witnesses -/

/-- Ambient-product witness: `(0, 0)` lies in `radiusInterval ((-1) * 0) ×ˢ radiusInterval 0`. -/
theorem zero_zero_mem_prod_radiusInterval_neg_one_zero :
    ((0 : ℝ), (0 : ℝ)) ∈ radiusInterval ((-1 : ℤ) * 0) ×ˢ radiusInterval ((-1 : ℤ) * 0) := by
  simp

/-- Compiling counterexample for hyper-ideal (`ε = -1`) triangles: for `δ = 0` and
`θ = 1 ∈ angleInterval 0`, `(0, 0) ∈ J_0²` has `genTriCoshLen (-1) 0 1 0 0 = -1/2 ≤ 1`, hence fails
to lie in `genTriAdmissibleR (-1) 0 1`. -/
theorem zero_zero_notMem_genTriAdmissibleR_neg_one_zero_one :
    ((0 : ℝ), (0 : ℝ)) ∉ genTriAdmissibleR (-1) 0 1 := by
  rw [mem_genTriAdmissibleR_iff]; intro h
  have hlt := h.2.2 rfl
  rw [genTriCoshLen_def] at hlt
  norm_num at hlt

/-- Positive witness for hyper-ideal (`ε = -1`) triangles: `(2, 2) ∈ genTriAdmissibleR (-1) 0 1`. -/
theorem two_two_mem_genTriAdmissibleR_neg_one_zero_one :
    ((2 : ℝ), (2 : ℝ)) ∈ genTriAdmissibleR (-1) 0 1 := by
  rw [mem_genTriAdmissibleR_iff]
  refine ⟨by simp, by simp, fun _ ↦ ?_⟩
  rw [genTriCoshLen_def]
  simp only [↓reduceIte, Int.reduceNeg, Int.cast_neg, Int.cast_one, sub_self, Real.cosh_zero]
  have hexp : (4 : ℝ) < Real.exp 4 := by
    have h1 := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0); linarith
  norm_num; linarith

end

end GeneralizedCirclePattern

end Papers.arxiv_2504_09172
