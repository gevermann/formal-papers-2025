module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenneth Stephenson, "A discrete Schwarzian
   derivative via circle packing", arXiv:2503.06334, https://arxiv.org/abs/2503.06334. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_06334.ClassicalSchwarzian
public import Papers.arxiv_2503_06334.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Appendix Computations: Normalized Layouts, Uniform Petals, and Chain Rules

Formalization of Appendix A (§A.1–§A.3) of Kenneth Stephenson's "A discrete Schwarzian derivative
via circle packing" (`arXiv:2503.06334`): intrinsic/discrete Schwarzian chain rules (`E:ssigs`,
`E:SSigma`), normalized flower discs and tangency/disjointness API, exact layout formulas for
Situations 1–4 and half-plane steps (`E:S1`, `E:S2`, `E:S3`, `E:R3`, `E:S4`, `F:hp`), and uniform
petal configurations (`E:alpha`). Verified under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2503_06334

open Complex Matrix OnePoint Set SphericalPacking
open scoped MatrixGroups Pointwise

/-! ### Part 1: Appendix §A.3 — Special Computations (`E:ssigs`, `E:SSigma`) -/

/-- If `m ∈ SL(2, ℂ)` maps `basePatch.faceF` to `P.faceF` with `P.tangPt ≠ ∞`, then
`m 1 0 + m 1 1 ≠ 0`. -/
theorem sl_denom_one_ne_zero {P : GeometricPatch} (ht : P.tangPt ≠ ∞) {m : SL(2, ℂ)}
    (hm : (m : PSL(2, ℂ)) • basePatch.faceF = P.faceF) : m 1 0 + m 1 1 ≠ 0 := by
  have hne : (m : PSL(2, ℂ)) • ((1 : ℂ) : OnePoint ℂ) ≠ ∞ :=
    (by simpa [TangentTriple.t01_psl_smul, basePatch_tangPt] using
      congr_arg TangentTriple.t01 hm : _ = P.tangPt) ▸ ht
  rw [OnePoint.pslMk_smul] at hne
  simpa [Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using
    mt OnePoint.smul_some_eq_infty_iff.mpr hne

/-- Appendix §A.3 (`E:ssigs`, denominator form). -/
theorem intrinsicSchwarzian_eq_add_discreteSchwarzian_div (P P' : GeometricPatch)
    (ht : P.tangPt ≠ ∞) (m : SL(2, ℂ)) (hm : (m : PSL(2, ℂ)) • basePatch.faceF = P.faceF) :
    (P'.intrinsicSchwarzian : ℂ) =
      (P.intrinsicSchwarzian : ℂ) + discreteSchwarzian P P' ht / (m 1 0 + m 1 1) ^ 2 := by
  have hdenom := sl_denom_one_ne_zero ht hm
  have hcoord : tangCoord P ht = (m 0 0 * 1 + m 0 1) / (m 1 0 * 1 + m 1 1) := by
    rw [tangCoord_eq_iff, ← show (m : PSL(2, ℂ)) • ((1 : ℂ) : OnePoint ℂ) = P.tangPt by
      simpa [TangentTriple.t01_psl_smul, basePatch_tangPt] using congr_arg TangentTriple.t01 hm,
      OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hdenom]
  have hmul : edgeMobius basePatch P' =
      edgeMobius basePatch P * ((m : PSL(2, ℂ))⁻¹ * edgeMobius P P' * (m : PSL(2, ℂ))) := by
    simp only [edgeMobius_def, ← TangentTriple.faceMap_eq_iff.mpr hm]
    rw [← TangentTriple.faceMap_trans basePatch.faceF P.faceF P'.faceF,
      ← TangentTriple.faceMap_trans basePatch.faceG P.faceG P'.faceG, _root_.mul_inv_rev]; group
  rw [P'.edgeMobius_basePatch, P.edgeMobius_basePatch, intrinsicPSL_def, intrinsicPSL_def,
    edgeMobius_eq_parabolicAt P P' ht, hcoord,
    sl_inv_mul_parabolicAt_mul_sl m (by simpa using hdenom), ← parabolicAt_add] at hmul
  simpa using parabolicAt_injective 1 hmul

/-- Appendix §A.3 (`E:ssigs`, derivative form). -/
theorem intrinsicSchwarzian_eq_add_discreteSchwarzian_mul_deriv (P P' : GeometricPatch)
    (ht : P.tangPt ≠ ∞) (m : SL(2, ℂ)) (hm : (m : PSL(2, ℂ)) • basePatch.faceF = P.faceF) :
    (P'.intrinsicSchwarzian : ℂ) =
      (P.intrinsicSchwarzian : ℂ) + discreteSchwarzian P P' ht *
        deriv (fun w ↦ (m 0 0 * w + m 0 1) / (m 1 0 * w + m 1 1)) 1 := by
  rw [deriv_mobius_map (by simpa using sl_denom_one_ne_zero ht hm), m.fin_two_mul_sub_mul_eq_one,
    mul_one, mul_one_div, intrinsicSchwarzian_eq_add_discreteSchwarzian_div P P' ht m hm]

/-- Side note following (`E:ssigs`): `discreteSchwarzian P P' ht * m'(1)` is real. -/
theorem im_discreteSchwarzian_mul_deriv_eq_zero (P P' : GeometricPatch)
    (ht : P.tangPt ≠ ∞) (m : SL(2, ℂ)) (hm : (m : PSL(2, ℂ)) • basePatch.faceF = P.faceF) :
    (discreteSchwarzian P P' ht *
      deriv (fun w ↦ (m 0 0 * w + m 0 1) / (m 1 0 * w + m 1 1)) 1).im = 0 := by
  have h := intrinsicSchwarzian_eq_add_discreteSchwarzian_mul_deriv P P' ht m hm
  rw [show discreteSchwarzian P P' ht *
      deriv (fun w ↦ (m 0 0 * w + m 0 1) / (m 1 0 * w + m 1 1)) 1 =
      ((P'.intrinsicSchwarzian - P.intrinsicSchwarzian : ℝ) : ℂ) by
    push_cast; linear_combination -h, Complex.ofReal_im]

/-- Appendix §A.3 (`E:SSigma`): pre-composition chain rule for the discrete Schwarzian. -/
theorem discreteSchwarzian_precomp_deriv (m : SL(2, ℂ)) (P'' P' : GeometricPatch)
    (ht'' : P''.tangPt ≠ ∞) (hdenom : m 1 0 * tangCoord P'' ht'' + m 1 1 ≠ 0) :
    let ht : ((m : PSL(2, ℂ)) • P'').tangPt ≠ ∞ := by
      rw [GeometricPatch.tangPt_smul, ← coe_tangCoord P'' ht'', OnePoint.pslMk_smul]
      exact mt OnePoint.smul_some_eq_infty_iff.mp hdenom
    discreteSchwarzian P'' P' ht'' = discreteSchwarzian ((m : PSL(2, ℂ)) • P'') P' ht *
      deriv (fun w ↦ (m 0 0 * w + m 0 1) / (m 1 0 * w + m 1 1)) (tangCoord P'' ht'') := by
  intro ht
  rw [discreteSchwarzian_precomp m P'' P' ht'' hdenom, deriv_mobius_map hdenom,
    m.fin_two_mul_sub_mul_eq_one, mul_one_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 hdenom)]

/-! ### Part 2: Normalized Flower Discs and Tangency/Disjointness API -/

/-- Normalized central disc `C`: the upper half-plane `{z : ℂ | 0 < z.im}`. -/
def normCenter : GeneralizedDisc := GeneralizedDisc.upperHalfPlane
/-- Horizontal lower half-plane `{z : ℂ | z.im < d}`. -/
def normLowerHalf (d : ℝ) : GeneralizedDisc := GeneralizedDisc.lowerHalfPlaneAt d
/-- Normalized initial half-plane petal `c_0 = {z : ℂ | z.im < -2}`. -/
def normC0 : GeneralizedDisc := GeneralizedDisc.lowerHalfPlaneAt (-2)
/-- Normalized Euclidean petal disc of radius `r > 0` tangent to `ℝ` at `t` from below. -/
def normPetal (t r : ℝ) (hr : 0 < r) : GeneralizedDisc :=
  GeneralizedDisc.ofBall ((t : ℂ) - (r : ℂ) * Complex.I) r hr
/-- Normalized unit petal `c_1` tangent to `ℝ` at `0` and to `normC0` at `-2 i`. -/
def normC1 : GeneralizedDisc := normPetal 0 1 zero_lt_one
theorem normCenter_def : normCenter = GeneralizedDisc.upperHalfPlane := by rfl
theorem normLowerHalf_def (d : ℝ) : normLowerHalf d = GeneralizedDisc.lowerHalfPlaneAt d := by rfl
theorem normC0_def : normC0 = GeneralizedDisc.lowerHalfPlaneAt (-2) := by rfl
theorem normC0_eq_normLowerHalf : normC0 = normLowerHalf (-2) := by rfl
theorem normPetal_def (t r : ℝ) (hr : 0 < r) :
    normPetal t r hr = GeneralizedDisc.ofBall ((t : ℂ) - (r : ℂ) * Complex.I) r hr := by rfl
theorem normC1_def : normC1 = normPetal 0 1 zero_lt_one := by rfl
theorem normLowerHalf_injective : Function.Injective normLowerHalf := fun _ _ h ↦ by
  have hg := congr_arg GeneralizedDisc.gamma h
  simp only [normLowerHalf_def, GeneralizedDisc.gamma_lowerHalfPlaneAt] at hg; linarith
theorem normPetal_eq_iff {t₁ t₂ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    normPetal t₁ r₁ hr₁ = normPetal t₂ r₂ hr₂ ↔ t₁ = t₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ht, hr⟩ ↦ by subst ht; subst hr; rfl⟩
  have hα := congr_arg GeneralizedDisc.alpha h
  simp only [normPetal_def, GeneralizedDisc.alpha_ofBall, one_div, _root_.inv_inj] at hα; subst hα
  have hre := congr_arg (Complex.re ∘ GeneralizedDisc.beta) h
  simp only [Function.comp_apply, normPetal_def, GeneralizedDisc.beta_ofBall, Complex.div_ofReal_re,
    Complex.neg_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, mul_one, sub_zero] at hre
  exact ⟨by field_simp [hr₁.ne'] at hre; linarith, rfl⟩
theorem normCenter_areTangent_normLowerHalf (d : ℝ) (hd : d < 0) :
    normCenter.AreTangent (normLowerHalf d) := by
  rw [normCenter_def, normLowerHalf_def, GeneralizedDisc.areTangent_def]
  refine ⟨fun h ↦ ?_, Set.disjoint_left.mpr fun p h1 h2 ↦ ?_, ⟨∞, by simp, by simp⟩⟩
  · have hg := congr_arg GeneralizedDisc.gamma h
    simp only [GeneralizedDisc.gamma_upperHalfPlane, GeneralizedDisc.gamma_compl,
      GeneralizedDisc.gamma_lowerHalfPlaneAt] at hg; linarith
  · cases p with
    | infty => simp [GeneralizedDisc.infty_mem_openDisc] at h1
    | coe z =>
      rw [GeneralizedDisc.coe_mem_openDisc_upperHalfPlane] at h1
      rw [GeneralizedDisc.coe_mem_openDisc_lowerHalfPlaneAt] at h2; linarith
@[simp] theorem tangencyPoint_normCenter_normLowerHalf (d : ℝ) (hd : d < 0) :
    GeneralizedDisc.tangencyPoint (normCenter_areTangent_normLowerHalf d hd) = ∞ :=
  GeneralizedDisc.tangencyPoint_eq_of_mem _ (by simp [normCenter_def])
    (by simp [normLowerHalf_def])
theorem normCenter_areTangent_normC0 : normCenter.AreTangent normC0 :=
  normCenter_areTangent_normLowerHalf (-2) (by norm_num)
@[simp] theorem tangencyPoint_normCenter_normC0 :
    GeneralizedDisc.tangencyPoint normCenter_areTangent_normC0 = ∞ :=
  tangencyPoint_normCenter_normLowerHalf (-2) (by norm_num)
theorem normCenter_areTangent_normPetal (t : ℝ) {r : ℝ} (hr : 0 < r) :
    normCenter.AreTangent (normPetal t r hr) := by
  rw [normCenter_def, normPetal_def, GeneralizedDisc.areTangent_upperHalfPlane_ofBall_iff]; simp
@[simp] theorem tangencyPoint_normCenter_normPetal (t : ℝ) {r : ℝ} (hr : 0 < r) :
    GeneralizedDisc.tangencyPoint (normCenter_areTangent_normPetal t hr) =
      ((t : ℂ) : OnePoint ℂ) := by
  simpa [normCenter_def, normPetal_def] using GeneralizedDisc.tangencyPoint_upperHalfPlane_ofBall
    (c := (t : ℂ) - (r : ℂ) * Complex.I) hr (normCenter_areTangent_normPetal t hr)
theorem normLowerHalf_areTangent_normPetal_iff (d t : ℝ) {r : ℝ} (hr : 0 < r) :
    (normLowerHalf d).AreTangent (normPetal t r hr) ↔ d = -2 * r := by
  rw [normLowerHalf_def, normPetal_def, GeneralizedDisc.areTangent_lowerHalfPlaneAt_ofBall_iff,
    show ((t : ℂ) - (r : ℂ) * Complex.I).im = -r by simp]; constructor <;> intro h <;> linarith
@[simp] theorem tangencyPoint_normLowerHalf_normPetal (d t : ℝ) {r : ℝ} (hr : 0 < r)
    (h : (normLowerHalf d).AreTangent (normPetal t r hr)) :
    GeneralizedDisc.tangencyPoint h = (((t : ℂ) + (d : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
  simpa [normLowerHalf_def, normPetal_def] using
    GeneralizedDisc.tangencyPoint_lowerHalfPlaneAt_ofBall d
      (c := (t : ℂ) - (r : ℂ) * Complex.I) hr h
theorem normC0_areTangent_normPetal_iff (t : ℝ) {r : ℝ} (hr : 0 < r) :
    normC0.AreTangent (normPetal t r hr) ↔ r = 1 := by
  rw [normC0_eq_normLowerHalf, normLowerHalf_areTangent_normPetal_iff]
  constructor <;> intro h <;> linarith
theorem normC0_areTangent_normC1 : normC0.AreTangent normC1 :=
  (normC0_areTangent_normPetal_iff 0 zero_lt_one).mpr rfl
@[simp] theorem tangencyPoint_normC0_normC1 :
    GeneralizedDisc.tangencyPoint normC0_areTangent_normC1 =
      ((-2 * Complex.I : ℂ) : OnePoint ℂ) := by simp [normC0_eq_normLowerHalf, normC1_def]
theorem normLowerHalf_disjoint_normPetal_iff (d t : ℝ) {r : ℝ} (hr : 0 < r) (hd : d ≤ 0) :
    Disjoint (normLowerHalf d).openDisc (normPetal t r hr).openDisc ↔ 2 * r ≤ -d := by
  refine ⟨fun hdisj ↦ by_contra fun hlt ↦ ?_, fun hle ↦ Set.disjoint_left.mpr fun p h1 h2 ↦ ?_⟩
  · push Not at hlt; set y : ℝ := (d - 2 * r) / 2; set z : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
    refine Set.disjoint_left.mp hdisj
      ((GeneralizedDisc.coe_mem_openDisc_lowerHalfPlaneAt d z).mpr (by simp [z, y]; linarith)) ?_
    rw [normPetal_def, GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball, dist_eq_norm,
      show z - ((t : ℂ) - (r : ℂ) * Complex.I) = ((y + r : ℝ) : ℂ) * Complex.I by
        dsimp [z]; push_cast; ring, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by dsimp [y]; linarith)]; dsimp [y]; linarith
  · cases p with
    | infty => exact GeneralizedDisc.infty_notMem_openDisc_ofBall _ _ _ h2
    | coe z =>
      rw [normLowerHalf_def, GeneralizedDisc.coe_mem_openDisc_lowerHalfPlaneAt] at h1
      rw [normPetal_def, GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball,
        dist_eq_norm] at h2
      have him := le_trans (neg_le_abs _)
        (Complex.abs_im_le_norm (z - ((t : ℂ) - (r : ℂ) * Complex.I))); simp at him; linarith
theorem normC0_disjoint_normPetal_iff (t : ℝ) {r : ℝ} (hr : 0 < r) :
    Disjoint normC0.openDisc (normPetal t r hr).openDisc ↔ r ≤ 1 := by
  rw [normC0_eq_normLowerHalf, normLowerHalf_disjoint_normPetal_iff (-2) t hr (by norm_num)]
  constructor <;> intro h <;> linarith
private lemma normSq_normPetal_sub (t₁ t₂ r₁ r₂ : ℝ) :
    Complex.normSq (((t₁ : ℂ) - (r₁ : ℂ) * Complex.I) - ((t₂ : ℂ) - (r₂ : ℂ) * Complex.I)) =
      (t₂ - t₁) ^ 2 + (r₁ - r₂) ^ 2 := by simp [Complex.normSq_apply]; ring
theorem normPetal_areTangent_iff (t₁ t₂ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (normPetal t₁ r₁ hr₁).AreTangent (normPetal t₂ r₂ hr₂) ↔ (t₂ - t₁) ^ 2 = 4 * r₁ * r₂ := by
  rw [normPetal_def, normPetal_def, GeneralizedDisc.areTangent_ofBall_iff,
    ← sq_eq_sq₀ dist_nonneg (by positivity), dist_eq_norm, ← Complex.normSq_eq_norm_sq,
    normSq_normPetal_sub]; constructor <;> intro h <;> linarith
theorem normPetal_disjoint_iff (t₁ t₂ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Disjoint (normPetal t₁ r₁ hr₁).openDisc (normPetal t₂ r₂ hr₂).openDisc ↔
      4 * r₁ * r₂ ≤ (t₂ - t₁) ^ 2 := by
  set c₁ : ℂ := (t₁ : ℂ) - (r₁ : ℂ) * Complex.I; set c₂ : ℂ := (t₂ : ℂ) - (r₂ : ℂ) * Complex.I
  rw [← show r₁ + r₂ ≤ dist c₁ c₂ ↔ 4 * r₁ * r₂ ≤ (t₂ - t₁) ^ 2 by
    rw [← sq_le_sq₀ (by positivity) dist_nonneg, dist_eq_norm, ← Complex.normSq_eq_norm_sq,
      normSq_normPetal_sub]; constructor <;> intro h <;> linarith]
  refine ⟨fun hdisj ↦ by_contra fun hlt ↦ ?_, fun hle ↦ Set.disjoint_left.mpr fun p h1 h2 ↦ ?_⟩
  · push Not at hlt; have hsum : 0 < r₁ + r₂ := by positivity
    have hsumC : (r₁ : ℂ) + (r₂ : ℂ) ≠ 0 := by exact_mod_cast hsum.ne'
    set w : ℂ := ((r₂ / (r₁ + r₂) : ℝ) : ℂ) * c₁ + ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * c₂
    refine Set.disjoint_left.mp hdisj ((GeneralizedDisc.coe_mem_openDisc_ofBall c₁ r₁ hr₁ w).mpr ?_)
      ((GeneralizedDisc.coe_mem_openDisc_ofBall c₂ r₂ hr₂ w).mpr ?_)
    · rw [Metric.mem_ball, dist_eq_norm, show w - c₁ = ((r₁ / (r₁ + r₂) : ℝ) : ℂ) * (c₂ - c₁) by
          dsimp [w]; push_cast; field_simp [hsumC]; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm, dist_comm, div_mul_eq_mul_div,
        div_lt_iff₀ hsum]; nlinarith
    · rw [Metric.mem_ball, dist_eq_norm, show w - c₂ = ((r₂ / (r₁ + r₂) : ℝ) : ℂ) * (c₁ - c₂) by
          dsimp [w]; push_cast; field_simp [hsumC]; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), ← dist_eq_norm, div_mul_eq_mul_div,
        div_lt_iff₀ hsum]; nlinarith
  · cases p with
    | infty => exact GeneralizedDisc.infty_notMem_openDisc_ofBall _ _ _ h1
    | coe z =>
      rw [normPetal_def, GeneralizedDisc.coe_mem_openDisc_ofBall, Metric.mem_ball] at h1 h2
      linarith [dist_triangle_left c₁ c₂ z]
theorem normPetal_areTangent_two_eq {t₁ t₂ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (h : (normPetal t₁ r₁ hr₁).AreTangent (normPetal t₂ r₂ hr₂)) :
    t₂ = t₁ + 2 * Real.sqrt (r₁ * r₂) ∨ t₂ = t₁ - 2 * Real.sqrt (r₁ * r₂) := by
  have hsq : (t₂ - t₁) ^ 2 = (2 * Real.sqrt (r₁ * r₂)) ^ 2 := by
    rw [(normPetal_areTangent_iff t₁ t₂ hr₁ hr₂).mp h, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> [left; right] <;> linarith

/-- Every generalized disc externally tangent to `normCenter` at a finite point is `normPetal t r`.
-/
theorem normPetal_eq_of_areTangent_normCenter {D : GeneralizedDisc}
    (h : normCenter.AreTangent D) (ht : GeneralizedDisc.tangencyPoint h ≠ ∞) :
    ∃ t r : ℝ, ∃ hr : 0 < r, D = normPetal t r hr := by
  have hα_nn : 0 ≤ D.alpha := by
    by_contra hlt; push Not at hlt; set c : ℂ := -D.beta / D.alpha; set R : ℝ := -1 / D.alpha
    have hR : 0 < R := div_pos_of_neg_of_neg neg_one_lt_zero hlt
    set z : ℂ := c + ((R + |c.im| + 1 : ℝ) : ℂ) * Complex.I
    refine Set.disjoint_left.mp h.disjoint ((GeneralizedDisc.coe_mem_openDisc_upperHalfPlane z).mpr
      (by simp [z]; linarith [neg_abs_le c.im])) ?_
    rw [GeneralizedDisc.eq_compl_ofBall_of_alpha_neg hlt, GeneralizedDisc.openDisc_compl,
      Set.mem_compl_iff, GeneralizedDisc.coe_mem_closedDisc_ofBall, Metric.mem_closedBall, not_le,
      dist_eq_norm, show z - c = ((R + |c.im| + 1 : ℝ) : ℂ) * Complex.I by dsimp [z]; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith [abs_nonneg c.im]
  have hα_pos : 0 < D.alpha := lt_of_le_of_ne hα_nn <| Ne.symm fun h0 ↦ ht <|
    GeneralizedDisc.tangencyPoint_eq_of_mem h (by simp [normCenter_def])
      ((GeneralizedDisc.infty_mem_boundaryCircle D).mpr h0)
  set c : ℂ := -D.beta / D.alpha; set r : ℝ := 1 / D.alpha
  have hr : 0 < r := one_div_pos.mpr hα_pos
  have hD : D = GeneralizedDisc.ofBall c r hr := GeneralizedDisc.eq_ofBall_of_alpha_pos hα_pos
  have him : c.im = -r := (GeneralizedDisc.areTangent_upperHalfPlane_ofBall_iff c hr).mp (hD ▸ h)
  refine ⟨c.re, r, hr, hD.trans ?_⟩
  rw [normPetal_def]; congr 1; exact Complex.ext (by simp) (by simp [him])

/-- Every generalized disc externally tangent to `normCenter` at `∞` is `normLowerHalf d` for a
unique `d < 0`. -/
theorem normLowerHalf_eq_of_areTangent_normCenter {D : GeneralizedDisc}
    (h : normCenter.AreTangent D) (ht : GeneralizedDisc.tangencyPoint h = ∞) :
    ∃! d : ℝ, d < 0 ∧ D = normLowerHalf d := by
  have hα : D.alpha = 0 := (GeneralizedDisc.infty_mem_boundaryCircle D).mp <|
    ht ▸ GeneralizedDisc.tangencyPoint_mem_right h
  have hb_im : D.beta.im = 1 := by
    simpa [normCenter_def, GeneralizedDisc.inversiveProd_upperHalfPlane_left] using
      h.inversiveProd_eq_one
  have hb : D.beta = Complex.I := Complex.ext (by
    have hns := GeneralizedDisc.normSq_beta_eq_one_of_alpha_eq_zero hα
    rw [Complex.normSq_apply, hb_im] at hns; simp; nlinarith) (by simp [hb_im])
  have hg_pos : 0 < D.gamma := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine Set.disjoint_left.mp h.disjoint ((GeneralizedDisc.coe_mem_openDisc_upperHalfPlane
        (((-D.gamma / 4 : ℝ) : ℂ) * Complex.I)).mpr (by simp; linarith)) ?_
      rw [GeneralizedDisc.coe_mem_openDisc_of_alpha_eq_zero hα, hb]
      simp [RCLike.star_def, Complex.mul_re]; linarith
    · exact h.ne_compl (by ext <;> simp [normCenter_def, hα, hb, heq])
  refine ⟨-D.gamma / 2, ⟨by linarith, by ext <;> simp [normLowerHalf_def, hα, hb]; ring⟩,
    fun d' ⟨_, hd'⟩ ↦ ?_⟩
  have hg := congr_arg GeneralizedDisc.gamma hd'; simp [normLowerHalf_def] at hg; linarith

/-! ### Part 3: Appendix §A.1 — Layout Computations (Situations 1–4 & Half-Plane Step) -/

private lemma tangentTriple_eq_of_tangencyPoints {T₁ T₂ : TangentTriple}
    (h01 : T₁.t01 = T₂.t01) (h12 : T₁.t12 = T₂.t12) (h20 : T₁.t20 = T₂.t20) : T₁ = T₂ := by
  set m := TangentTriple.faceMap T₁ T₂
  set g := TangentTriple.faceMap TangentTriple.canonicalTriple T₁
  have hg := TangentTriple.faceMap_smul TangentTriple.canonicalTriple T₁
  have hg12 : g • ((0 : ℂ) : OnePoint ℂ) = T₁.t12 := by
    simpa [TangentTriple.t12_psl_smul, g] using congr_arg TangentTriple.t12 hg
  have hg20 : g • ((1 : ℂ) : OnePoint ℂ) = T₁.t20 := by
    simpa [TangentTriple.t20_psl_smul, g] using congr_arg TangentTriple.t20 hg
  have hg01 : g • (∞ : OnePoint ℂ) = T₁.t01 := by
    simpa [TangentTriple.t01_psl_smul, g] using congr_arg TangentTriple.t01 hg
  have hm_conj : g⁻¹ * m * g = 1 :=
    (OnePoint.existsUnique_psl_smul_zero_one_infty_eq (K := ℂ) (x := ((0 : ℂ) : OnePoint ℂ))
      (y := ((1 : ℂ) : OnePoint ℂ)) (z := (∞ : OnePoint ℂ)) (by simp) (by simp) (by simp)).unique
      ⟨by rw [mul_smul, mul_smul, hg12, ← TangentTriple.t12_psl_smul, TangentTriple.faceMap_smul,
          ← h12, ← hg12, inv_smul_smul],
       by rw [mul_smul, mul_smul, hg20, ← TangentTriple.t20_psl_smul, TangentTriple.faceMap_smul,
          ← h20, ← hg20, inv_smul_smul],
       by rw [mul_smul, mul_smul, hg01, ← TangentTriple.t01_psl_smul, TangentTriple.faceMap_smul,
          ← h01, ← hg01, inv_smul_smul]⟩ ⟨one_smul _ _, one_smul _ _, one_smul _ _⟩
  rw [← TangentTriple.faceMap_smul T₁ T₂, show TangentTriple.faceMap T₁ T₂ = 1 from by
    calc m = g * (g⁻¹ * m * g) * g⁻¹ := by group
      _ = 1 := by rw [hm_conj]; group, one_smul]

private lemma exists_psl_eq_gl_smul (g : GL (Fin 2) ℂ) :
    ∃ m : PSL(2, ℂ), (∀ D : GeneralizedDisc, m • D = g • D) ∧
      (∀ T : TangentTriple, m • T = g • T) ∧ (∀ p : OnePoint ℂ, m • p = g • p) := by
  obtain ⟨s, u, hsu⟩ := Matrix.GeneralLinearGroup.exists_toGL_mul_scalar_eq g
  have hsc (p : OnePoint ℂ) : Matrix.GeneralLinearGroup.scalar (Fin 2) u • p = p := by
    cases p with
    | infty => rw [OnePoint.smul_infty_eq_ite]; simp [Matrix.GeneralLinearGroup.scalar]
    | coe z => rw [OnePoint.smul_some_eq_ite]; simp [Matrix.GeneralLinearGroup.scalar]
  exact ⟨(s : PSL(2, ℂ)),
    fun D ↦ by rw [GeneralizedDisc.pslMk_smul, ← hsu, mul_smul, GeneralizedDisc.scalar_smul],
    fun T ↦ by rw [TangentTriple.pslMk_smul, ← hsu, mul_smul, TangentTriple.scalar_smul],
    fun p ↦ by rw [OnePoint.pslMk_smul, ← hsu, mul_smul, hsc]⟩

private lemma mk''_smul_some {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M.det) {z : ℂ}
    (hd : M 1 0 * z + M 1 1 ≠ 0) : Matrix.GeneralLinearGroup.mk'' M hM • (z : OnePoint ℂ) =
      (((M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hd
private lemma mk''_smul_some_infty {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M.det) {z : ℂ}
    (hd : M 1 0 * z + M 1 1 = 0) : Matrix.GeneralLinearGroup.mk'' M hM • (z : OnePoint ℂ) = ∞ := by
  rw [OnePoint.smul_some_eq_ite]; exact ite_eq_left_iff.mpr fun h ↦ absurd hd h
private lemma sl_smul_some (m : SL(2, ℂ)) {z : ℂ} (hd : m 1 0 * z + m 1 1 ≠ 0) :
    (m : PSL(2, ℂ)) • (z : OnePoint ℂ) =
      (((m 0 0 * z + m 0 1) / (m 1 0 * z + m 1 1) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hd
private lemma sl_smul_some_infty (m : SL(2, ℂ)) {z : ℂ} (hd : m 1 0 * z + m 1 1 = 0) :
    (m : PSL(2, ℂ)) • (z : OnePoint ℂ) = ∞ := by
  rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hd h
private lemma tangencyPoint_eq_of_smul {D₁ D₂ E₁ E₂ : GeneralizedDisc} (m : PSL(2, ℂ))
    (h₁ : m • D₁ = E₁) (h₂ : m • D₂ = E₂) (hE : E₁.AreTangent E₂) (hD : D₁.AreTangent D₂) :
    GeneralizedDisc.tangencyPoint hE = m • GeneralizedDisc.tangencyPoint hD := by
  subst h₁; subst h₂; exact GeneralizedDisc.tangencyPoint_psl_smul m hE
private lemma eq_normPetal_of_tangencyPoint {D : GeneralizedDisc} (hC : normCenter.AreTangent D)
    {t r : ℝ} (hr : 0 < r) (ht : GeneralizedDisc.tangencyPoint hC = ((t : ℂ) : OnePoint ℂ))
    (hr' : ∀ t' r' (hr' : 0 < r'), D = normPetal t' r' hr' → t' = t → r' = r) :
    D = normPetal t r hr := by
  obtain ⟨t', r', hpos, rfl⟩ := normPetal_eq_of_areTangent_normCenter hC (by rw [ht]; simp)
  have ht' : t' = t := Complex.ofReal_injective (OnePoint.coe_injective
    ((tangencyPoint_normCenter_normPetal t' hpos).symm.trans ht))
  obtain rfl : r' = r := hr' t' r' hpos rfl ht'; subst ht'; rfl
private lemma patch_tangVB {T : TangentTriple} {D : GeneralizedDisc} (h : T.d0 = D) (s : ℝ) :
    D.AreTangent (patchOfFaceAndSchwarzian T s).cb :=
  (((GeometricPatch.faceF_d0 _).symm.trans
    (congr_arg TangentTriple.d0 (patchOfFaceAndSchwarzian_faceF T s))).trans h) ▸
    (patchOfFaceAndSchwarzian T s).tangVB
private lemma patch_tangBC {T : TangentTriple} {D : GeneralizedDisc} (h : T.d1 = D) (s : ℝ) :
    D.AreTangent (patchOfFaceAndSchwarzian T s).cb :=
  (((GeometricPatch.faceF_d1 _).symm.trans
    (congr_arg TangentTriple.d1 (patchOfFaceAndSchwarzian_faceF T s))).trans h) ▸
    (patchOfFaceAndSchwarzian T s).tangBC.symm

/-- Situation 1 initial face `⟨normCenter, normC0, normC1⟩`. -/
def sit1Face : TangentTriple :=
  ⟨normCenter, normC0, normC1, normCenter_areTangent_normC0, normC0_areTangent_normC1,
    (normCenter_areTangent_normPetal 0 zero_lt_one).symm⟩
@[simp] theorem sit1Face_d0 : sit1Face.d0 = normCenter := by rfl
@[simp] theorem sit1Face_d1 : sit1Face.d1 = normC0 := by rfl
@[simp] theorem sit1Face_d2 : sit1Face.d2 = normC1 := by rfl
@[simp] theorem sit1Face_t01 : sit1Face.t01 = ∞ := by
  rw [TangentTriple.t01_def]; exact tangencyPoint_normCenter_normC0
@[simp] theorem sit1Face_t12 : sit1Face.t12 = ((-2 * Complex.I : ℂ) : OnePoint ℂ) := by
  rw [TangentTriple.t12_def]; exact tangencyPoint_normC0_normC1
@[simp] theorem sit1Face_t20 : sit1Face.t20 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [TangentTriple.t20_def]
  exact (GeneralizedDisc.tangencyPoint_comm _).trans
    (tangencyPoint_normCenter_normPetal 0 zero_lt_one)

/-- Appendix §A.1 Situation 1 (`E:S1`). -/
theorem sit1_patchOfFaceAndSchwarzian_cb (s : ℝ) :
    (patchOfFaceAndSchwarzian sit1Face s).cb =
      normPetal (2 * Real.sqrt 3 * (1 - s)) 1 zero_lt_one := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 * Complex.I, -(Real.sqrt 3 : ℂ) + Complex.I],
    ![-1 / 2 + (Real.sqrt 3 / 2 : ℂ) * Complex.I, 1 / 2 - (Real.sqrt 3 / 2 : ℂ) * Complex.I]]
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]; intro h0; have him := congr_arg Complex.im h0
    simp [M, Matrix.det_fin_two] at him; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hr : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hgl : Matrix.GeneralLinearGroup.mk'' M hM • basePatch.faceF = sit1Face := by
    apply tangentTriple_eq_of_tangencyPoints
    · rw [TangentTriple.t01_smul, basePatch.faceF_t01, basePatch_tangPt, sit1Face_t01]
      exact mk''_smul_some_infty hM (by simp [M]; ring)
    · rw [TangentTriple.t12_smul, basePatch_faceF_t12, sit1Face_t12]
      have hd : M 1 0 * (-1 / 2 + (Real.sqrt 3 : ℂ) / 2 * Complex.I) + M 1 1 =
          -(Real.sqrt 3 : ℂ) * Complex.I := by simp [M]; ring_nf; rw [Complex.I_sq, h3]; ring
      rw [mk''_smul_some hM (by rw [hd]; simp [hr])]; congr 1
      rw [hd, div_eq_iff (by simp [hr])]; simp [M]; ring_nf; rw [Complex.I_sq]; ring
    · rw [TangentTriple.t20_smul, basePatch_faceF_t20, sit1Face_t20]
      have hd : M 1 0 * (-1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) + M 1 1 ≠ 0 := fun h0 ↦ by
        have hre := congr_arg Complex.re h0
        simp [M] at hre; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [mk''_smul_some hM hd]; congr 1
      rw [show M 0 0 * (-1 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) + M 0 1 = 0 by
        simp [M]; ring_nf; rw [Complex.I_sq]; ring, zero_div]
  obtain ⟨m, hmD, hmT, hmp⟩ := exists_psl_eq_gl_smul (Matrix.GeneralLinearGroup.mk'' M hM)
  have hcb_eq : (m * intrinsicPSL (-s)) • baseCb = (patchOfFaceAndSchwarzian sit1Face s).cb := by
    simp [patchOfFaceAndSchwarzian_cb, TangentTriple.faceMap_eq_iff.mpr ((hmT _).trans hgl)]
  have hcv_eq : (m * intrinsicPSL (-s)) • baseCv = normCenter := by
    rw [mul_smul, intrinsicPSL_smul_baseCv, hmD]
    simpa [TangentTriple.d0_smul] using congr_arg TangentTriple.d0 hgl
  refine eq_normPetal_of_tangencyPoint (patch_tangVB sit1Face_d0 s) zero_lt_one ?_
    (fun t' r' hr' hD _ ↦
      (normC0_areTangent_normPetal_iff t' hr').mp (hD ▸ patch_tangBC sit1Face_d1 s))
  rw [tangencyPoint_eq_of_smul (m * intrinsicPSL (-s)) hcv_eq hcb_eq _ baseCv_areTangent_baseCb,
    show GeneralizedDisc.tangencyPoint baseCv_areTangent_baseCb =
      ((5 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I : ℂ) : OnePoint ℂ) by
      simpa [TangentTriple.t12_def, GeometricPatch.faceG_def] using basePatch_faceG_t12,
    mul_smul, hmp, intrinsicPSL_def, parabolicAt_def, OnePoint.pslMk_smul, ← mul_smul]
  set N := M * (parabolicMat 1 ((-s : ℝ) : ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
  have hN : IsUnit N.det := by
    rw [Matrix.det_mul, (parabolicMat 1 ((-s : ℝ) : ℂ)).det_coe, mul_one]; exact hM
  rw [show Matrix.GeneralLinearGroup.mk'' M hM *
      ((parabolicMat 1 ((-s : ℝ) : ℂ) : SL(2, ℂ)) : GL (Fin 2) ℂ) =
      Matrix.GeneralLinearGroup.mk'' N hN from Units.ext rfl]
  have hd : N 1 0 * (5 / 2 - (Real.sqrt 3 : ℂ) / 2 * Complex.I) + N 1 1 =
      (Real.sqrt 3 : ℂ) * Complex.I := by
    simp only [N, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, parabolicMat_zero_zero, parabolicMat_zero_one, parabolicMat_one_zero,
      parabolicMat_one_one]; ring_nf; rw [Complex.I_sq, h3]; ring
  rw [mk''_smul_some hN (by rw [hd]; simp [hr])]; congr 1; rw [hd, div_eq_iff (by simp [hr])]
  simp only [N, M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, parabolicMat_zero_zero, parabolicMat_zero_one, parabolicMat_one_zero,
    parabolicMat_one_one]; push_cast; ring_nf; simp only [Complex.I_sq, h3]; ring

/-- Inverse Situation 1 formula (`E:S1`). -/
theorem sit1_intrinsicSchwarzian {P : GeometricPatch} {t : ℝ}
    (hF : P.faceF = sit1Face) (hcb : P.cb = normPetal t 1 zero_lt_one) :
    P.intrinsicSchwarzian = 1 - t / (2 * Real.sqrt 3) := by
  have hP := congr_arg GeometricPatch.cb (eq_patchOfFaceAndSchwarzian P)
  rw [hF, sit1_patchOfFaceAndSchwarzian_cb, hcb, normPetal_eq_iff] at hP
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]; linarith [hP.1]

private lemma cb_tangency_of_gl_sit1 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : IsUnit M.det)
    {T : TangentTriple} (hg : Matrix.GeneralLinearGroup.mk'' M hM • sit1Face = T)
    (hd1 : T.d1 = normCenter) (s : ℝ) :
    GeneralizedDisc.tangencyPoint (patch_tangBC hd1 s) =
      Matrix.GeneralLinearGroup.mk'' M hM •
        (((2 * Real.sqrt 3 * (1 - s) : ℝ) + ((-2 : ℝ) : ℂ) * Complex.I : ℂ) : OnePoint ℂ) := by
  obtain ⟨m, _, hmT, hmp⟩ := exists_psl_eq_gl_smul (Matrix.GeneralLinearGroup.mk'' M hM)
  have hmF : m • sit1Face = T := (hmT _).trans hg
  have hP : m • normPetal (2 * Real.sqrt 3 * (1 - s)) 1 zero_lt_one =
      (patchOfFaceAndSchwarzian T s).cb := by
    have h := congr_arg GeometricPatch.cb (patchOfFaceAndSchwarzian_smul m sit1Face s)
    rw [hmF, GeometricPatch.cb_smul, sit1_patchOfFaceAndSchwarzian_cb] at h; exact h.symm
  have h0 : m • normLowerHalf (-2) = normCenter := by
    simpa [normC0_eq_normLowerHalf, hd1] using congr_arg TangentTriple.d1 hmF
  have ht0 : (normLowerHalf (-2)).AreTangent
      (normPetal (2 * Real.sqrt 3 * (1 - s)) 1 zero_lt_one) :=
    (normLowerHalf_areTangent_normPetal_iff (-2) _ zero_lt_one).mpr (by ring)
  rw [tangencyPoint_eq_of_smul m h0 hP _ ht0, hmp,
    tangencyPoint_normLowerHalf_normPetal (-2) _ _ ht0]

/-- Half-plane layout face (`F:hp`): `⟨normLowerHalf (-2 * r), normCenter, normPetal t r hr⟩`. -/
def halfPlaneFace (t r : ℝ) (hr : 0 < r) : TangentTriple :=
  ⟨normLowerHalf (-2 * r), normCenter, normPetal t r hr,
    (normCenter_areTangent_normLowerHalf (-2 * r) (by linarith)).symm,
    normCenter_areTangent_normPetal t hr,
    ((normLowerHalf_areTangent_normPetal_iff (-2 * r) t hr).mpr rfl).symm⟩
@[simp] theorem halfPlaneFace_d0 (t r : ℝ) (hr : 0 < r) :
    (halfPlaneFace t r hr).d0 = normLowerHalf (-2 * r) := by rfl
@[simp] theorem halfPlaneFace_d1 (t r : ℝ) (hr : 0 < r) :
    (halfPlaneFace t r hr).d1 = normCenter := by rfl
@[simp] theorem halfPlaneFace_d2 (t r : ℝ) (hr : 0 < r) :
    (halfPlaneFace t r hr).d2 = normPetal t r hr := by rfl

/-- Appendix §A.1 half-plane step (`F:hp`). -/
theorem halfPlaneFace_patchOfFaceAndSchwarzian_cb (t r s : ℝ) (hr : 0 < r) :
    (patchOfFaceAndSchwarzian (halfPlaneFace t r hr) s).cb =
      normPetal (t - 2 * Real.sqrt 3 * (1 - s) * r) r hr := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![-(r : ℂ), (t : ℂ) - 2 * (r : ℂ) * Complex.I], ![0, 1]]
  have hM : IsUnit M.det := by rw [isUnit_iff_ne_zero]; simp [M, Matrix.det_fin_two, hr.ne']
  have hg : Matrix.GeneralLinearGroup.mk'' M hM • sit1Face = halfPlaneFace t r hr := by
    apply tangentTriple_eq_of_tangencyPoints
    · rw [TangentTriple.t01_smul, sit1Face_t01, OnePoint.smul_infty_eq_ite, TangentTriple.t01_def]
      dsimp only [halfPlaneFace]
      rw [GeneralizedDisc.tangencyPoint_comm (normCenter_areTangent_normLowerHalf (-2 * r)
        (by linarith)), tangencyPoint_normCenter_normLowerHalf (-2 * r) (by linarith)]; simp [M]
    · rw [TangentTriple.t12_smul, sit1Face_t12, TangentTriple.t12_def]; dsimp only [halfPlaneFace]
      rw [tangencyPoint_normCenter_normPetal, mk''_smul_some hM (by simp [M])]
      congr 1; simp [M]; ring
    · rw [TangentTriple.t20_smul, sit1Face_t20, TangentTriple.t20_def]; dsimp only [halfPlaneFace]
      rw [GeneralizedDisc.tangencyPoint_comm
          ((normLowerHalf_areTangent_normPetal_iff (-2 * r) t hr).mpr rfl),
        tangencyPoint_normLowerHalf_normPetal, mk''_smul_some hM (by simp [M])]
      congr 1; simp [M]; ring
  refine eq_normPetal_of_tangencyPoint (patch_tangBC (halfPlaneFace_d1 t r hr) s) hr ?_
    fun t' r' hr' hD _ ↦ by
      have h := (normLowerHalf_areTangent_normPetal_iff (-2 * r) t' hr').mp
        (hD ▸ patch_tangVB (halfPlaneFace_d0 t r hr) s); linarith
  rw [cb_tangency_of_gl_sit1 hM hg (halfPlaneFace_d1 t r hr) s, mk''_smul_some hM (by simp [M])]
  congr 1; simp [M]; ring

/-- Situation 2 initial face `⟨normC1, normCenter, normC0⟩`. -/
def sit2Face : TangentTriple :=
  ⟨normC1, normCenter, normC0, (normCenter_areTangent_normPetal 0 zero_lt_one).symm,
    normCenter_areTangent_normC0, normC0_areTangent_normC1⟩
@[simp] theorem sit2Face_d0 : sit2Face.d0 = normC1 := by rfl
@[simp] theorem sit2Face_d1 : sit2Face.d1 = normCenter := by rfl
@[simp] theorem sit2Face_d2 : sit2Face.d2 = normC0 := by rfl
@[simp] theorem sit2Face_t01 : sit2Face.t01 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [TangentTriple.t01_def]
  exact (GeneralizedDisc.tangencyPoint_comm _).trans
    (tangencyPoint_normCenter_normPetal 0 zero_lt_one)
@[simp] theorem sit2Face_t12 : sit2Face.t12 = ∞ := by
  rw [TangentTriple.t12_def]; exact tangencyPoint_normCenter_normC0
@[simp] theorem sit2Face_t20 : sit2Face.t20 = ((-2 * Complex.I : ℂ) : OnePoint ℂ) := by
  rw [TangentTriple.t20_def]; exact tangencyPoint_normC0_normC1

private def sit1ToSit2Mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 4], ![1, 2 * Complex.I]]
private lemma isUnit_det_sit1ToSit2Mat : IsUnit sit1ToSit2Mat.det := by
  rw [isUnit_iff_ne_zero]; simp [sit1ToSit2Mat, Matrix.det_fin_two]
private lemma sit1ToSit2GL_smul :
    Matrix.GeneralLinearGroup.mk'' sit1ToSit2Mat isUnit_det_sit1ToSit2Mat • sit1Face =
      sit2Face := by
  apply tangentTriple_eq_of_tangencyPoints
  · rw [TangentTriple.t01_smul, sit1Face_t01, sit2Face_t01, OnePoint.smul_infty_eq_ite]
    simp [sit1ToSit2Mat]
  · rw [TangentTriple.t12_smul, sit1Face_t12, sit2Face_t12]
    exact mk''_smul_some_infty isUnit_det_sit1ToSit2Mat (by simp [sit1ToSit2Mat])
  · rw [TangentTriple.t20_smul, sit1Face_t20, sit2Face_t20,
      mk''_smul_some isUnit_det_sit1ToSit2Mat (by simp [sit1ToSit2Mat])]
    congr 1; rw [div_eq_iff (by simp [sit1ToSit2Mat])]; simp [sit1ToSit2Mat]; ring_nf
    rw [Complex.I_sq]; ring

/-- Appendix §A.1 Situation 2 (`E:S2`): target petal `c_2` for `sit2Face` when `1 - s ≠ 0`. -/
theorem sit2_patchOfFaceAndSchwarzian_cb {s : ℝ} (hu : 1 - s ≠ 0) :
    (patchOfFaceAndSchwarzian sit2Face s).cb =
      normPetal (2 / (Real.sqrt 3 * (1 - s))) (1 / (3 * (1 - s) ^ 2)) (by positivity) := by
  refine eq_normPetal_of_tangencyPoint (patch_tangBC sit2Face_d1 s) (by positivity) ?_
    fun t' r' hr' hD ht' ↦ ?_
  · rw [cb_tangency_of_gl_sit1 isUnit_det_sit1ToSit2Mat sit1ToSit2GL_smul sit2Face_d1 s]
    have hd : sit1ToSit2Mat 1 0 * ((2 * Real.sqrt 3 * (1 - s) : ℝ) + ((-2 : ℝ) : ℂ) * Complex.I) +
        sit1ToSit2Mat 1 1 = ((2 * Real.sqrt 3 * (1 - s) : ℝ) : ℂ) := by simp [sit1ToSit2Mat]
    have hne : ((2 * Real.sqrt 3 * (1 - s) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hu)
    rw [mk''_smul_some isUnit_det_sit1ToSit2Mat (by rw [hd]; exact hne)]; congr 1
    rw [hd, div_eq_iff hne]; simp [sit1ToSit2Mat]
    have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have huC : (1 : ℂ) - (s : ℂ) ≠ 0 := by exact_mod_cast hu
    field_simp [h3, huC]; ring
  · have ht1 : (normPetal 0 1 zero_lt_one).AreTangent (normPetal t' r' hr') := by
      have h := patch_tangVB sit2Face_d0 s; rwa [normC1_def, hD] at h
    have ht1' := (normPetal_areTangent_iff 0 t' zero_lt_one hr').mp ht1; rw [sub_zero, ht'] at ht1'
    have hne : Real.sqrt 3 * (1 - s) ≠ 0 := mul_ne_zero (by positivity) hu
    field_simp [hne, hu] at ht1' ⊢; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Degenerate Situation 2 case `s = 1`: target circle collapses onto `normC0`. -/
theorem sit2_patchOfFaceAndSchwarzian_cb_one :
    (patchOfFaceAndSchwarzian sit2Face 1).cb = normC0 := by
  obtain ⟨m, _, hmT, _⟩ :=
    exists_psl_eq_gl_smul (Matrix.GeneralLinearGroup.mk'' sit1ToSit2Mat isUnit_det_sit1ToSit2Mat)
  have hg : m • sit1Face = sit2Face := (hmT _).trans sit1ToSit2GL_smul
  have h := congr_arg GeometricPatch.cb (patchOfFaceAndSchwarzian_smul m sit1Face 1)
  rw [hg, GeometricPatch.cb_smul, sit1_patchOfFaceAndSchwarzian_cb,
    show normPetal (2 * Real.sqrt 3 * (1 - (1 : ℝ))) 1 zero_lt_one = sit1Face.d2 by
      simp [sit1Face_d2, normC1_def]] at h
  have hd2 := congr_arg TangentTriple.d2 hg; rw [TangentTriple.d2_psl_smul, sit2Face_d2] at hd2
  exact h.trans hd2

/-- Inverse Situation 2 formula (`E:S2`). -/
theorem sit2_intrinsicSchwarzian {P : GeometricPatch} {t r : ℝ} (hr : 0 < r)
    (hF : P.faceF = sit2Face) (hcb : P.cb = normPetal t r hr) :
    1 - P.intrinsicSchwarzian = 2 / (Real.sqrt 3 * t) ∧ r = t ^ 2 / 4 := by
  have ht_sq : t ^ 2 = 4 * r := by
    have ht1 : normC1.AreTangent (normPetal t r hr) := by
      have := P.tangVB; rwa [← P.faceF_d0, hF, sit2Face_d0, hcb] at this
    simpa [normC1_def] using (normPetal_areTangent_iff 0 t zero_lt_one hr).mp ht1
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0] at ht_sq; linarith
  have hP := congr_arg GeometricPatch.cb (eq_patchOfFaceAndSchwarzian P)
  have hu_ne : 1 - P.intrinsicSchwarzian ≠ 0 := fun h0 ↦ by
    rw [hF, show P.intrinsicSchwarzian = 1 by linarith, sit2_patchOfFaceAndSchwarzian_cb_one,
      hcb] at hP
    have hα := congr_arg GeneralizedDisc.alpha hP
    rw [normC0_def, GeneralizedDisc.alpha_lowerHalfPlaneAt, normPetal_def,
      GeneralizedDisc.alpha_ofBall] at hα; exact (one_div_pos.mpr hr).ne' hα
  rw [hF, sit2_patchOfFaceAndSchwarzian_cb hu_ne, hcb, normPetal_eq_iff] at hP
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨?_, by linarith⟩; have h1 := hP.1; field_simp [h3, hu_ne, ht_ne] at h1 ⊢; linarith

/-- Unified Situation 3 (`σ = 1`) and Situation 4 (`σ = -1`) initial face. -/
def sit34Face (t₀ r R : ℝ) (hr : 0 < r) (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1) : TangentTriple :=
  ⟨normPetal t₀ R hR, normCenter, normPetal (t₀ - 2 * σ * Real.sqrt (r * R)) r hr,
    (normCenter_areTangent_normPetal t₀ hR).symm, normCenter_areTangent_normPetal _ hr,
    (normPetal_areTangent_iff _ t₀ hr hR).mpr (by
      have hsq := Real.sq_sqrt (mul_nonneg hr.le hR.le); ring_nf; rw [hσ, hsq]; ring)⟩
@[simp] theorem sit34Face_d0 (t₀ r R : ℝ) (hr : 0 < r) (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (sit34Face t₀ r R hr hR σ hσ).d0 = normPetal t₀ R hR := by rfl
@[simp] theorem sit34Face_d1 (t₀ r R : ℝ) (hr : 0 < r) (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (sit34Face t₀ r R hr hR σ hσ).d1 = normCenter := by rfl
@[simp] theorem sit34Face_d2 (t₀ r R : ℝ) (hr : 0 < r) (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (sit34Face t₀ r R hr hR σ hσ).d2 = normPetal (t₀ - 2 * σ * Real.sqrt (r * R)) r hr := by rfl

/-- Explicit `SL(2, ℂ)` transformation sending `sit34Face t₀ r R hr hR σ hσ` to `sit2Face`. -/
def sit34ToSit2SL (t₀ r R : ℝ) (hr : 0 < r) (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1) : SL(2, ℂ) :=
  ⟨Matrix.of ![![((σ / Real.sqrt R : ℝ) : ℂ), ((-(σ * t₀ / Real.sqrt R) : ℝ) : ℂ)],
      ![((1 / (2 * Real.sqrt r) : ℝ) : ℂ), ((σ * Real.sqrt R - t₀ / (2 * Real.sqrt r) : ℝ) : ℂ)]],
    by
      have hsr : Real.sqrt r ≠ 0 := by positivity
      have hsR : Real.sqrt R ≠ 0 := by positivity
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_cast; field_simp [hsr, hsR]; linear_combination 2 * Real.sqrt R * Real.sqrt r * hσ⟩

theorem sit34ToSit2SL_smul (t₀ r R : ℝ) (hr : 0 < r) (hR : 0 < R) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (sit34ToSit2SL t₀ r R hr hR σ hσ : PSL(2, ℂ)) • sit34Face t₀ r R hr hR σ hσ = sit2Face := by
  set m := sit34ToSit2SL t₀ r R hr hR σ hσ
  have hm00 : m 0 0 = ((σ / Real.sqrt R : ℝ) : ℂ) := rfl
  have hm01 : m 0 1 = ((-(σ * t₀ / Real.sqrt R) : ℝ) : ℂ) := rfl
  have hm10 : m 1 0 = ((1 / (2 * Real.sqrt r) : ℝ) : ℂ) := rfl
  have hm11 : m 1 1 = ((σ * Real.sqrt R - t₀ / (2 * Real.sqrt r) : ℝ) : ℂ) := rfl
  have hsr : Real.sqrt r ≠ 0 := by positivity
  have hsR : Real.sqrt R ≠ 0 := by positivity
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
  have hmul := Real.sqrt_mul hr.le R
  apply tangentTriple_eq_of_tangencyPoints
  · rw [TangentTriple.t01_psl_smul, sit2Face_t01, TangentTriple.t01_def]; dsimp only [sit34Face]
    rw [GeneralizedDisc.tangencyPoint_comm (normCenter_areTangent_normPetal t₀ hR),
      tangencyPoint_normCenter_normPetal]
    have hden : m 1 0 * (t₀ : ℂ) + m 1 1 = ((σ * Real.sqrt R : ℝ) : ℂ) := by
      rw [hm10, hm11]; push_cast; ring
    rw [sl_smul_some m (by rw [hden]; exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hσ_ne hsR))]
    congr 1; rw [show m 0 0 * (t₀ : ℂ) + m 0 1 = 0 by rw [hm00, hm01]; push_cast; ring, zero_div]
  · rw [TangentTriple.t12_psl_smul, sit2Face_t12, TangentTriple.t12_def]; dsimp only [sit34Face]
    rw [tangencyPoint_normCenter_normPetal]
    exact sl_smul_some_infty m (by rw [hm10, hm11, hmul]; norm_cast; field_simp [hsr]; ring)
  · rw [TangentTriple.t20_psl_smul, sit2Face_t20]
    set p : ℂ := ((R / (r + R) : ℝ) : ℂ) * (((t₀ - 2 * σ * Real.sqrt (r * R) : ℝ) : ℂ) -
        (r : ℂ) * Complex.I) + ((r / (r + R) : ℝ) : ℂ) * ((t₀ : ℂ) - (R : ℂ) * Complex.I)
    rw [show (sit34Face t₀ r R hr hR σ hσ).t20 = (p : OnePoint ℂ) by
      rw [TangentTriple.t20_def]; exact GeneralizedDisc.tangencyPoint_ofBall_ofBall hr hR _]
    have hsum : r + R ≠ 0 := by positivity
    have hq : p - (t₀ : ℂ) = (((-(2 * R * σ * Real.sqrt r * Real.sqrt R / (r + R)) : ℝ) : ℂ) +
        ((-(2 * r * R / (r + R)) : ℝ) : ℂ) * Complex.I) := by
      have hsumC : (r : ℂ) + (R : ℂ) ≠ 0 := by exact_mod_cast hsum
      dsimp [p]; rw [hmul]; push_cast; field_simp [hsumC]; ring
    have hnum : m 0 0 * p + m 0 1 = ((σ / Real.sqrt R : ℝ) : ℂ) * (p - (t₀ : ℂ)) := by
      rw [hm00, hm01]; push_cast; ring
    have hden : m 1 0 * p + m 1 1 =
        ((1 / (2 * Real.sqrt r) : ℝ) : ℂ) * (p - (t₀ : ℂ)) + ((σ * Real.sqrt R : ℝ) : ℂ) := by
      rw [hm10, hm11]; push_cast; ring
    have hden_ne : m 1 0 * p + m 1 1 ≠ 0 := fun h0 ↦ by
      have him := congr_arg Complex.im h0; rw [hden, hq] at him
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, Complex.zero_im] at him
      have : (0 : ℝ) < r * R / ((r + R) * Real.sqrt r) := by positivity
      have : -(r * R / ((r + R) * Real.sqrt r)) = 0 := by field_simp [hsum, hsr] at him ⊢; linarith
      linarith
    rw [sl_smul_some m hden_ne]; congr 1; rw [div_eq_iff hden_ne, hnum, hden, hq]
    have hr2 := Real.sq_sqrt hr.le; have hR2 := Real.sq_sqrt hR.le
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, zero_mul, sub_zero, zero_sub,
        add_zero, zero_add] <;>
      · rcases sq_eq_one_iff.mp hσ with rfl | rfl <;>
          field_simp [hsum, hsr, hsR] <;> ring_nf <;> simp only [hr2, hR2] <;> ring

private lemma sit34_cb_tangencyPoint (t₀ r R s : ℝ) (hr : 0 < r) (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) :
    GeneralizedDisc.tangencyPoint (patch_tangBC (sit34Face_d1 t₀ r R hr hR σ hσ) s) =
      if Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r) = 0 then ∞
      else ((t₀ + 2 * R / (Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r)) : ℝ) : ℂ) := by
  set m := sit34ToSit2SL t₀ r R hr hR σ hσ
  set K : Matrix (Fin 2) (Fin 2) ℂ := ((m⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) * sit1ToSit2Mat
  have hK : IsUnit K.det := by
    rw [Matrix.det_mul, (m⁻¹ : SL(2, ℂ)).det_coe, one_mul]; exact isUnit_det_sit1ToSit2Mat
  have hKF : Matrix.GeneralLinearGroup.mk'' K hK • sit1Face = sit34Face t₀ r R hr hR σ hσ := by
    rw [show Matrix.GeneralLinearGroup.mk'' K hK =
        ((m⁻¹ : SL(2, ℂ)) : GL (Fin 2) ℂ) *
          Matrix.GeneralLinearGroup.mk'' sit1ToSit2Mat isUnit_det_sit1ToSit2Mat from Units.ext rfl,
      mul_smul, sit1ToSit2GL_smul, ← TangentTriple.pslMk_smul, QuotientGroup.mk_inv,
      ← sit34ToSit2SL_smul t₀ r R hr hR σ hσ, inv_smul_smul]
  rw [cb_tangency_of_gl_sit1 hK hKF (sit34Face_d1 t₀ r R hr hR σ hσ) s]
  set z : ℂ := ((2 * Real.sqrt 3 * (1 - s) : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I
  have hsr : Real.sqrt r ≠ 0 := by positivity
  have hsR : Real.sqrt R ≠ 0 := by positivity
  have hσ_ne : σ ≠ 0 := fun h0 ↦ by simp [h0] at hσ
  have hK_eq : K = Matrix.adjugate (m : Matrix (Fin 2) (Fin 2) ℂ) * sit1ToSit2Mat := by
    dsimp only [K]; rw [Matrix.SpecialLinearGroup.coe_inv]
  have hden : K 1 0 * z + K 1 1 =
      (((2 * σ / Real.sqrt R) * (Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r)) : ℝ) : ℂ) := by
    rw [hK_eq, Matrix.adjugate_fin_two]
    simp only [z, sit1ToSit2Mat, Matrix.mul_apply, Fin.sum_univ_two, m, sit34ToSit2SL,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sqrt_div hR.le]
    have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    push_cast; field_simp [hsr, hsR]; linear_combination 4 * (Real.sqrt R : ℂ) * hσC
  have hnum : K 0 0 * z + K 0 1 =
      (t₀ : ℂ) * (K 1 0 * z + K 1 1) + ((4 * σ * Real.sqrt R : ℝ) : ℂ) := by
    rw [hK_eq, Matrix.adjugate_fin_two]
    simp only [z, sit1ToSit2Mat, Matrix.mul_apply, Fin.sum_univ_two, m, sit34ToSit2SL,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast; field_simp [hsr, hsR]; ring
  split_ifs with hd
  · exact mk''_smul_some_infty hK (by rw [hden, hd, mul_zero, Complex.ofReal_zero])
  · have hdC : K 1 0 * z + K 1 1 ≠ 0 := by
      rw [hden]
      exact Complex.ofReal_ne_zero.mpr
        (mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hσ_ne) hsR) hd)
    rw [mk''_smul_some hK hdC]; congr 1
    rw [hnum, add_div, mul_div_cancel_right₀ _ hdC, hden, ← Complex.ofReal_div,
      ← Complex.ofReal_add]; congr 2
    field_simp [hsR, hσ_ne, hd]; rw [Real.sq_sqrt hR.le]; ring

/-- Appendix §A.1 Situations 3 and 4 (`E:S3` for `σ = 1`, `E:S4` for `σ = -1`). -/
theorem sit34_patchOfFaceAndSchwarzian_cb_ball (t₀ r R s : ℝ) (hr : 0 < r) (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (hd : Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r) ≠ 0) :
    (patchOfFaceAndSchwarzian (sit34Face t₀ r R hr hR σ hσ) s).cb =
      normPetal (t₀ + 2 * R / (Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r)))
        (1 / (Real.sqrt 3 * (1 - s) / Real.sqrt R - σ / Real.sqrt r) ^ 2)
        (by
          have hne : Real.sqrt 3 * (1 - s) / Real.sqrt R - σ / Real.sqrt r ≠ 0 := fun h0 ↦ hd <| by
            have hsr : Real.sqrt r ≠ 0 := by positivity
            have hsR : Real.sqrt R ≠ 0 := by positivity
            rw [Real.sqrt_div hR.le]; field_simp [hsr, hsR] at h0 ⊢; linarith
          positivity) := by
  refine eq_normPetal_of_tangencyPoint (patch_tangBC (sit34Face_d1 t₀ r R hr hR σ hσ) s) _
    (by simpa [hd] using sit34_cb_tangencyPoint t₀ r R s hr hR σ hσ) fun t' ρ hρ hD ht' ↦ ?_
  have htang := (normPetal_areTangent_iff t₀ t' hR hρ).mp
    (hD ▸ patch_tangVB (sit34Face_d0 t₀ r R hr hR σ hσ) s)
  rw [ht', add_sub_cancel_left] at htang
  have hsr : Real.sqrt r ≠ 0 := by positivity
  have hsR : Real.sqrt R ≠ 0 := by positivity
  rw [Real.sqrt_div hR.le] at hd htang
  have hne : Real.sqrt 3 * (1 - s) / Real.sqrt R - σ / Real.sqrt r ≠ 0 := fun h0 ↦ hd <| by
    field_simp [hsr, hsR] at h0 ⊢; linarith
  field_simp [hsr, hsR, hd, hne, hR.ne'] at htang ⊢; ring_nf at htang ⊢
  rw [Real.sq_sqrt hR.le] at htang ⊢; linarith

/-- Appendix §A.1 half-plane creation (`F:hp`). -/
theorem sit34_patchOfFaceAndSchwarzian_cb_halfPlane (t₀ r R s : ℝ) (hr : 0 < r) (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (hd : Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r) = 0) :
    (patchOfFaceAndSchwarzian (sit34Face t₀ r R hr hR σ hσ) s).cb = normLowerHalf (-2 * R) := by
  have htp : GeneralizedDisc.tangencyPoint (patch_tangBC (sit34Face_d1 t₀ r R hr hR σ hσ) s) = ∞ :=
    by simpa [hd] using sit34_cb_tangencyPoint t₀ r R s hr hR σ hσ
  obtain ⟨d, ⟨_, hPcb⟩, _⟩ := normLowerHalf_eq_of_areTangent_normCenter _ htp
  rw [hPcb, (normLowerHalf_areTangent_normPetal_iff d t₀ hR).mp
    (hPcb ▸ (patch_tangVB (sit34Face_d0 t₀ r R hr hR σ hσ) s).symm)]

/-- Unified inverse formula for Situations 3 and 4 (`E:R3`, `E:rur`, and Situation 4 closure). -/
theorem sit34_intrinsicSchwarzian {P : GeometricPatch} {t₀ r R ρ σ τ : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hρ : 0 < ρ) (hσ : σ ^ 2 = 1) (hτ : τ ^ 2 = 1)
    (hF : P.faceF = sit34Face t₀ r R hr hR σ hσ)
    (hcb : P.cb = normPetal (t₀ + 2 * τ * Real.sqrt (R * ρ)) ρ hρ) :
    1 - P.intrinsicSchwarzian =
      (τ * Real.sqrt (R / ρ) + σ * Real.sqrt (R / r)) / Real.sqrt 3 := by
  set s := P.intrinsicSchwarzian
  have hP := congr_arg GeometricPatch.cb (eq_patchOfFaceAndSchwarzian P); rw [hF] at hP
  have hd : Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r) ≠ 0 := fun h0 ↦ by
    rw [sit34_patchOfFaceAndSchwarzian_cb_halfPlane t₀ r R s hr hR σ hσ h0, hcb] at hP
    have hα := congr_arg GeneralizedDisc.alpha hP
    rw [normLowerHalf_def, GeneralizedDisc.alpha_lowerHalfPlaneAt, normPetal_def,
      GeneralizedDisc.alpha_ofBall] at hα; exact (one_div_pos.mpr hρ).ne' hα
  rw [sit34_patchOfFaceAndSchwarzian_cb_ball t₀ r R s hr hR σ hσ hd, hcb, normPetal_eq_iff] at hP
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsρ : Real.sqrt ρ ≠ 0 := by positivity
  have hsR : Real.sqrt R ≠ 0 := by positivity
  have h1 : τ * (Real.sqrt R * Real.sqrt ρ) =
      R / (Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r)) := by
    have h := add_left_cancel hP.1; rw [Real.sqrt_mul hR.le ρ] at h; linear_combination h / 2
  have ht2 : Real.sqrt R * (Real.sqrt ρ * (Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r))) =
      Real.sqrt R * (τ * Real.sqrt R) := by
    have hmul := congr_arg (τ * ·) ((eq_div_iff hd).mp h1)
    linear_combination hmul - Real.sqrt R * Real.sqrt ρ *
      (Real.sqrt 3 * (1 - s) - σ * Real.sqrt (R / r)) * hτ - τ * Real.sq_sqrt hR.le
  have ht3 := mul_left_cancel₀ hsR ht2
  rw [Real.sqrt_div hR.le ρ]; field_simp [h3, hsρ]; linarith

/-- Appendix §A.1 reverse computation (`E:R3`). -/
theorem sit3_reverse_u {P : GeometricPatch} {t₀ r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hF : P.faceF = sit34Face t₀ r R hr hR 1 (by norm_num))
    (hcb : P.cb = normPetal (t₀ + 2 * Real.sqrt R) 1 zero_lt_one) :
    1 - P.intrinsicSchwarzian = (Real.sqrt R + Real.sqrt (R / r)) / Real.sqrt 3 := by
  simpa using sit34_intrinsicSchwarzian hr hR zero_lt_one (σ := 1) (τ := 1) (by norm_num)
    (by norm_num) hF (by simpa using hcb)

/-! ### Part 4: Appendix §A.2 — Uniform Petals (`E:alpha`, `E:S4`) -/

/-- Closed-form intrinsic schwarzian for uniform petals of half-angle `α`: `1 - 2 cos α / √3`. -/
def uniformSchwarzianAngle (α : ℝ) : ℝ := 1 - 2 * Real.cos α / Real.sqrt 3
/-- Closed-form intrinsic schwarzian `s_n = 1 - 2 cos (π / n) / √3` for a uniform `n`-flower. -/
def uniformSchwarzian (n : ℕ) : ℝ := uniformSchwarzianAngle (Real.pi / n)
/-- Common Euclidean radius `sin α / (1 - sin α)` of uniform petals around the unit disc. -/
def uniformPetalRadius (α : ℝ) : ℝ := Real.sin α / (1 - Real.sin α)
theorem uniformSchwarzianAngle_def (α : ℝ) :
    uniformSchwarzianAngle α = 1 - 2 * Real.cos α / Real.sqrt 3 := by rfl
theorem uniformSchwarzian_def (n : ℕ) :
    uniformSchwarzian n = uniformSchwarzianAngle (Real.pi / n) := by rfl
theorem uniformPetalRadius_def (α : ℝ) :
    uniformPetalRadius α = Real.sin α / (1 - Real.sin α) := by rfl
theorem uniformPetalRadius_pos {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2) :
    0 < uniformPetalRadius α := by
  rw [uniformPetalRadius_def]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos]))
    (sub_pos.mpr (by simpa using Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hα))

private lemma uniform_petal_dist_center {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    dist (0 : ℂ) (((1 + uniformPetalRadius α : ℝ) : ℂ) *
      (((σ * Real.sin (2 * α) : ℝ) : ℂ) - ((Real.cos (2 * α) : ℝ) : ℂ) * Complex.I)) =
      1 + uniformPetalRadius α := by
  have hr := uniformPetalRadius_pos hα0 hα
  rw [dist_zero_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub,
        add_zero]; nlinarith [hσ, Real.sin_sq_add_cos_sq (2 * α)]), mul_one]

private lemma uniform_petal_dist_c0 {α : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    {σ : ℝ} (hσ : σ ^ 2 = 1) :
    dist (-((1 + uniformPetalRadius α : ℝ) : ℂ) * Complex.I)
      (((1 + uniformPetalRadius α : ℝ) : ℂ) *
        (((σ * Real.sin (2 * α) : ℝ) : ℂ) - ((Real.cos (2 * α) : ℝ) : ℂ) * Complex.I)) =
      uniformPetalRadius α + uniformPetalRadius α := by
  set r := uniformPetalRadius α; have hr : 0 < r := uniformPetalRadius_pos hα0 hα
  have hsin1 : Real.sin α < 1 := by
    simpa using Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hα
  have h1r : (1 + r) * Real.sin α = r := by
    dsimp [r]; rw [uniformPetalRadius_def]; field_simp [(sub_pos.mpr hsin1).ne']; ring
  refine (sq_eq_sq₀ dist_nonneg (by linarith)).mp ?_
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq,
    show -((1 + r : ℝ) : ℂ) * Complex.I - ((1 + r : ℝ) : ℂ) *
        (((σ * Real.sin (2 * α) : ℝ) : ℂ) - ((Real.cos (2 * α) : ℝ) : ℂ) * Complex.I) =
      ((1 + r : ℝ) : ℂ) *
        ((-(σ * Real.sin (2 * α)) : ℝ) + ((Real.cos (2 * α) - 1 : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.normSq_mul, Complex.normSq_ofReal,
    show Complex.normSq (((-(σ * Real.sin (2 * α)) : ℝ) : ℂ) +
        ((Real.cos (2 * α) - 1 : ℝ) : ℂ) * Complex.I) = 4 * Real.sin α ^ 2 by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add,
        add_zero]
      nlinarith [hσ, Real.sin_sq_add_cos_sq (2 * α), Real.cos_two_mul α, Real.sin_sq_add_cos_sq α]]
  nlinarith [h1r]

/-- Uniform petal patch `{C, c₀ | c₁, c_{n-1}}` (`F:unif_sch`) for half-angle `α ∈ (0, π / 2)`. -/
def uniformPetalPatch (α : ℝ) (hα0 : 0 < α) (hα : α < Real.pi / 2) : GeometricPatch :=
  let r := uniformPetalRadius α; let hr := uniformPetalRadius_pos hα0 hα
  { cv := GeneralizedDisc.ofBall 0 1 zero_lt_one
    cw := GeneralizedDisc.ofBall (-((1 + r : ℝ) : ℂ) * Complex.I) r hr
    ca := GeneralizedDisc.ofBall
      (((1 + r : ℝ) : ℂ) * ((Real.sin (2 * α) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I)) r hr
    cb := GeneralizedDisc.ofBall
      (((1 + r : ℝ) : ℂ) * (-(Real.sin (2 * α) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I)) r hr
    tangVW := (GeneralizedDisc.areTangent_ofBall_iff zero_lt_one hr).mpr (by
      rw [dist_zero_left, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)])
    tangWA := (GeneralizedDisc.areTangent_ofBall_iff hr hr).mpr (by
      simpa [r] using uniform_petal_dist_c0 hα0 hα (σ := 1) (by norm_num))
    tangAV := ((GeneralizedDisc.areTangent_ofBall_iff zero_lt_one hr).mpr (by
      simpa [r] using uniform_petal_dist_center hα0 hα (σ := 1) (by norm_num))).symm
    tangVB := (GeneralizedDisc.areTangent_ofBall_iff zero_lt_one hr).mpr (by
      simpa [r, neg_mul, one_mul] using uniform_petal_dist_center hα0 hα (σ := -1) (by norm_num))
    tangBC := ((GeneralizedDisc.areTangent_ofBall_iff hr hr).mpr (by
      simpa [r, neg_mul, one_mul] using
        uniform_petal_dist_c0 hα0 hα (σ := -1) (by norm_num))).symm }
@[simp] theorem uniformPetalPatch_cv (α : ℝ) (hα0 : 0 < α) (hα : α < Real.pi / 2) :
    (uniformPetalPatch α hα0 hα).cv = GeneralizedDisc.ofBall 0 1 zero_lt_one := by rfl

/-- Appendix §A.2 (`E:alpha`): intrinsic schwarzian of the uniform petal patch. -/
theorem uniformPetalPatch_intrinsicSchwarzian (α : ℝ) (hα0 : 0 < α) (hα : α < Real.pi / 2) :
    (uniformPetalPatch α hα0 hα).intrinsicSchwarzian = uniformSchwarzianAngle α := by
  set r := uniformPetalRadius α; have hr : 0 < r := uniformPetalRadius_pos hα0 hα
  have hsin0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hcos0 : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα⟩
  have hsin1 : Real.sin α < 1 := by
    simpa using Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hα
  have hsc := Real.sin_sq_add_cos_sq α; have h2s := Real.sin_two_mul α
  have h2c := Real.cos_two_mul α
  have hr_eq : r = Real.sin α / (1 - Real.sin α) := uniformPetalRadius_def α
  generalize hsα : Real.sin α = sα at hsin0 hsin1 hsc h2s hr_eq
  generalize hcα : Real.cos α = cα at hcos0 hsc h2s h2c
  have h1ms : (1 : ℂ) - (sα : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hsin1).ne'
  have h1r_ne : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + r ≠ 0)
  have h1r : (1 : ℂ) + (r : ℂ) = 1 / ((1 : ℂ) - (sα : ℂ)) := by
    rw [hr_eq]; push_cast; field_simp [h1ms]; ring
  set u : ℂ := (cα : ℂ) + (sα : ℂ) * Complex.I; set v : ℂ := (cα : ℂ) - (sα : ℂ) * Complex.I
  have huv : u * v = 1 := by apply Complex.ext <;> simp [u, v] <;> nlinarith [hsc]
  have hξ_eq : (Real.sin (2 * α) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I =
      -Complex.I * u ^ 2 := by rw [h2s, h2c]; apply Complex.ext <;> simp [u, sq] <;> nlinarith [hsc]
  have hζ_eq : -(Real.sin (2 * α) : ℂ) - (Real.cos (2 * α) : ℂ) * Complex.I =
      -Complex.I * v ^ 2 := by rw [h2s, h2c]; apply Complex.ext <;> simp [v, sq] <;> nlinarith [hsc]
  let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 * v, 2 * Complex.I * u], ![1, Complex.I]]
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]; intro h0; have hre := congr_arg Complex.re h0
    simp [M, Matrix.det_fin_two, u, v] at hre; linarith
  obtain ⟨m, _, hmT, hmp⟩ := exists_psl_eq_gl_smul (Matrix.GeneralLinearGroup.mk'' M hM)
  set P := uniformPetalPatch α hα0 hα
  have hP_t01 : P.faceF.t01 = ((-Complex.I : ℂ) : OnePoint ℂ) := by
    rw [TangentTriple.t01_def, GeometricPatch.faceF_def]
    refine (GeneralizedDisc.tangencyPoint_ofBall_ofBall zero_lt_one hr _).trans ?_
    congr 1; push_cast; field_simp [h1r_ne]; ring
  have hP_t20 : P.faceF.t20 = ((-Complex.I * u ^ 2 : ℂ) : OnePoint ℂ) := by
    rw [TangentTriple.t20_def, GeometricPatch.faceF_def]
    refine (GeneralizedDisc.tangencyPoint_ofBall_ofBall hr zero_lt_one _).trans ?_
    congr 1; rw [hξ_eq]; push_cast
    rw [show (uniformPetalRadius α : ℂ) = (r : ℂ) from rfl]
    field_simp [h1r_ne, show (r : ℂ) + 1 ≠ 0 by rw [add_comm]; exact h1r_ne]; ring
  have hP_t12 : P.faceF.t12 = ((-Complex.I * ((cα : ℂ) / (1 - (sα : ℂ))) * u : ℂ) :
      OnePoint ℂ) := by
    rw [TangentTriple.t12_def, GeometricPatch.faceF_def]
    refine (GeneralizedDisc.tangencyPoint_ofBall_ofBall hr hr _).trans ?_
    congr 1; have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [hξ_eq]; push_cast; rw [h1r]; field_simp [hrC, h1ms]
    apply Complex.ext <;> simp [u, sq] <;> nlinarith [hsc]
  have hP_cb_tp : GeneralizedDisc.tangencyPoint P.tangVB =
      ((-Complex.I * v ^ 2 : ℂ) : OnePoint ℂ) := by
    refine (GeneralizedDisc.tangencyPoint_ofBall_ofBall zero_lt_one hr _).trans ?_
    congr 1; rw [hζ_eq]; push_cast; field_simp [h1r_ne]; ring
  have hm_face : m • P.faceF = sit1Face := by
    rw [hmT]; apply tangentTriple_eq_of_tangencyPoints
    · rw [TangentTriple.t01_smul, hP_t01, sit1Face_t01]; exact mk''_smul_some_infty hM (by simp [M])
    · rw [TangentTriple.t12_smul, hP_t12, sit1Face_t12]
      set p : ℂ := -Complex.I * ((cα : ℂ) / (1 - (sα : ℂ))) * u
      have hden_ne : M 1 0 * p + M 1 1 ≠ 0 := fun h0 ↦ by
        have hre := congr_arg Complex.re (show (1 - (sα : ℂ)) * (M 1 0 * p + M 1 1) = 0 by
          rw [h0, mul_zero])
        rw [show (1 - (sα : ℂ)) * (M 1 0 * p + M 1 1) =
            -Complex.I * (cα : ℂ) * u + (1 - (sα : ℂ)) * Complex.I by
          simp only [M, p, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
          field_simp [h1ms]] at hre
        have hcs : cα = 0 ∨ sα = 0 := by simpa [u] using hre
        rcases hcs with h | h <;> linarith
      rw [mk''_smul_some hM hden_ne]; congr 1; rw [div_eq_iff hden_ne]
      simp only [M, p, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [h1ms]; apply Complex.ext <;> simp [u, v] <;> nlinarith [hsc]
    · rw [TangentTriple.t20_smul, hP_t20, sit1Face_t20]
      have hden_ne : M 1 0 * (-Complex.I * u ^ 2) + M 1 1 ≠ 0 := fun h0 ↦ by
        have hre := congr_arg Complex.re h0; rw [← hξ_eq, h2s, h2c] at hre
        have hcs : sα = 0 ∨ cα = 0 := by simpa [M, sq] using hre
        rcases hcs with h | h <;> linarith
      rw [mk''_smul_some hM hden_ne]; congr 1
      rw [show M 0 0 * (-Complex.I * u ^ 2) + M 0 1 = 0 by
        simp [M]; linear_combination -2 * Complex.I * u * huv, zero_div]
  have hmP_F : (m • P).faceF = sit1Face := by rw [GeometricPatch.faceF_smul, hm_face]
  have hmP_cv : m • P.cv = normCenter := by simpa using congr_arg TangentTriple.d0 hmP_F
  have hmP_cw : m • P.cw = normC0 := by simpa using congr_arg TangentTriple.d1 hmP_F
  have hcb_eq : (m • P).cb = normPetal (4 * cα) 1 zero_lt_one := by
    refine eq_normPetal_of_tangencyPoint (hmP_cv ▸ (m • P).tangVB) zero_lt_one ?_
      (fun t' r' hr' hD _ ↦
        (normC0_areTangent_normPetal_iff t' hr').mp (hD ▸ (hmP_cw ▸ (m • P).tangBC.symm)))
    rw [tangencyPoint_eq_of_smul m hmP_cv rfl _ P.tangVB, hP_cb_tp, hmp]
    have hden_ne : M 1 0 * (-Complex.I * v ^ 2) + M 1 1 ≠ 0 := fun h0 ↦ by
      have hre := congr_arg Complex.re h0; rw [← hζ_eq, h2s, h2c] at hre
      have hcs : sα = 0 ∨ cα = 0 := by simpa [M, sq] using hre
      rcases hcs with h | h <;> linarith
    rw [mk''_smul_some hM hden_ne]; congr 1; rw [div_eq_iff hden_ne,
      show ((4 * cα : ℝ) : ℂ) = 2 * (u + v) by simp [u, v]; ring]
    simp only [M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * Complex.I * v * huv
  rw [← GeometricPatch.intrinsicSchwarzian_smul m P, sit1_intrinsicSchwarzian hmP_F hcb_eq,
    uniformSchwarzianAngle_def, hcα]; ring

/-- Uniform 3-flower intrinsic schwarzian `s_3 = 1 - 1 / √3`. -/
theorem uniformSchwarzian_three : uniformSchwarzian 3 = 1 - 1 / Real.sqrt 3 := by
  rw [uniformSchwarzian_def, uniformSchwarzianAngle_def, Nat.cast_ofNat, Real.cos_pi_div_three]
  ring
/-- Uniform 4-flower intrinsic schwarzian `s_4 = 1 - √(2 / 3)`. -/
theorem uniformSchwarzian_four : uniformSchwarzian 4 = 1 - Real.sqrt (2 / 3) := by
  rw [uniformSchwarzian_def, uniformSchwarzianAngle_def, Nat.cast_ofNat, Real.cos_pi_div_four,
    Real.sqrt_div (by norm_num)]; ring
/-- Uniform 6-flower (regular hexagonal) intrinsic schwarzian `s_6 = 0`. -/
theorem uniformSchwarzian_six : uniformSchwarzian 6 = 0 := by
  rw [uniformSchwarzian_def, uniformSchwarzianAngle_def, Nat.cast_ofNat, Real.cos_pi_div_six]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]; ring

end Papers.arxiv_2503_06334
