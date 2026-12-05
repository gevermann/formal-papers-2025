module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Atamas, Sergey Dashkovskiy, Vitalii
   Slynko, "Integral gains for non-autonomous Wazewski systems", arXiv:2503.09471,
   https://arxiv.org/abs/2503.09471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_09471/README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hilbert-Space Proper Cones, Moreau Nonflatness, and Product Cones

Formalizes the cone-theoretic preliminaries of Atamas, Dashkovskiy, and Slynko
(`arXiv:2503.09471v1`, Section II, `main.tex` lines 169–185) directly on canonical
`ProperCone ℝ H` (`Mathlib.Analysis.Convex.Cone.Basic`), `ProperCone.innerDual`
(`Mathlib.Analysis.Convex.Cone.InnerDual`), and `ProperCone.{IsSalient,IsSolid,IsSelfDual,prodLp}`
(`PaperLib.Optimization.Conic.ProperCone`):
* Closure of `ProperCone ℝ H` under interval and improper ray Bochner integrals
  (`intervalIntegral_mem_properCone`, `setIntegral_Ioi_mem_properCone`).
* Generating (`IsGeneratingProperCone`), nonflat (`IsNonflatCone`), and normal
  (`IsNormalProperCone`) cone predicates with nonflatness of solid cones, Andô–Krein–Šmulian
  nonflatness of generating salient cones in complete spaces, Moreau orthogonal decomposition
  for self-dual cones (`a_K = 1`), normality with constant `1` of self-dual cones, and
  normality and salience of `ProperCone.innerDual (K : Set H)`.
* Product generation (`IsGeneratingProperCone.prodLp`) and properties of `ProperCone.positive ℝ ℝ`.

## Main declarations

* `Papers.arxiv_2503_09471.intervalIntegral_mem_properCone`,
  `Papers.arxiv_2503_09471.setIntegral_Ioi_mem_properCone`.
* `Papers.arxiv_2503_09471.IsGeneratingProperCone`,
  `Papers.arxiv_2503_09471.IsNonflatCone`, `Papers.arxiv_2503_09471.IsNormalProperCone`.
* `Papers.arxiv_2503_09471.moreau_decomp_of_isSelfDual`,
  `Papers.arxiv_2503_09471.isNonflatCone_one_of_isSelfDual`,
  `Papers.arxiv_2503_09471.isGeneratingProperCone_of_isSelfDual`,
  `Papers.arxiv_2503_09471.isNormalProperCone_one_of_isSelfDual`,
  `Papers.arxiv_2503_09471.exists_isNonflatCone_of_isGenerating`,
  `Papers.arxiv_2503_09471.exists_isNormalProperCone_innerDual_of_isGenerating`.

## Source correspondence

* `main.tex` lines 169–177 (`\eqref{nonflat}`): `IsGeneratingProperCone`, `IsNonflatCone`,
  `IsNormalProperCone`, `moreau_decomp_of_isSelfDual`, `isNonflatCone_one_of_isSelfDual`,
  `exists_isNonflatCone_of_isGenerating`, `exists_isNormalProperCone_innerDual_of_isGenerating`.
* `main.tex` lines 177–195: `IsGeneratingProperCone.prodLp`, `isSelfDual_positive_real`,
  and `ProperCone.secondOrderCone` (via `PaperLib.Optimization.Conic.SecondOrderCone`).

## Formalization Notes

None for the cone-theoretic preliminaries in this file.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2503_09471

section ProperConeIntegrals

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Interval integrals over `a..b` (`a ≤ b`) of functions taking a.e. values in a proper cone
`K` belong to `K`. -/
theorem intervalIntegral_mem_properCone {K : ProperCone ℝ H} {f : ℝ → H}
    {a b : ℝ} (hab : a ≤ b) (hf : IntegrableOn f (Ioc a b) volume)
    (hfK : ∀ᵐ s ∂volume.restrict (Ioc a b), f s ∈ K) :
    (∫ s in a..b, f s) ∈ K := by
  rw [intervalIntegral.integral_of_le hab]
  by_cases hH : CompleteSpace H
  · rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp
    · have h0 : volume (Ioc a b) ≠ 0 := by
        rw [Real.volume_Ioc, ne_eq, ENNReal.ofReal_eq_zero]
        linarith
      have hfin : volume (Ioc a b) ≠ ∞ := by simp [Real.volume_Ioc]
      have havg : (⨍ s in Ioc a b, f s) ∈ K :=
        K.convex.set_average_mem K.isClosed h0 hfin hfK hf
      have hscale := K.smul_mem havg (sub_nonneg.mpr hab)
      rwa [setAverage_eq, Real.volume_real_Ioc_of_le hab,
        smul_inv_smul₀ (sub_pos.mpr hab_lt).ne'] at hscale
  · simp [integral_of_not_completeSpace hH]

/-- Improper ray integrals over `Ioi t` of functions taking a.e. values in a proper cone `K`
belong to `K`. -/
theorem setIntegral_Ioi_mem_properCone {K : ProperCone ℝ H} {f : ℝ → H} {t : ℝ}
    (hf : IntegrableOn f (Ioi t) volume) (hfK : ∀ᵐ s ∂volume.restrict (Ioi t), f s ∈ K) :
    (∫ s in Ioi t, f s) ∈ K := by
  refine K.isClosed.mem_of_tendsto (intervalIntegral_tendsto_integral_Ioi t hf tendsto_id) ?_
  filter_upwards [eventually_ge_atTop t] with b htb
  exact intervalIntegral_mem_properCone htb (hf.mono_set Ioc_subset_Ioi_self)
    (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hfK)

end ProperConeIntegrals

section GeneratingNonflatNormal

section Predicates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A proper cone `K` in `H` is *generating* if every `x : H` decomposes as `x = x⁺ - x⁻`
with `x⁺, x⁻ ∈ K`. -/
@[expose] def IsGeneratingProperCone (K : ProperCone ℝ H) : Prop :=
  ∀ x : H, ∃ xPos ∈ K, ∃ xNeg ∈ K, x = xPos - xNeg

theorem isGeneratingProperCone_def (K : ProperCone ℝ H) :
    IsGeneratingProperCone K = (∀ x : H, ∃ xPos ∈ K, ∃ xNeg ∈ K, x = xPos - xNeg) := rfl

@[simp, grind =]
theorem isGeneratingProperCone_iff (K : ProperCone ℝ H) :
    IsGeneratingProperCone K ↔ ∀ x : H, ∃ xPos ∈ K, ∃ xNeg ∈ K, x = xPos - xNeg := Iff.rfl

/-- A proper cone `K` in `H` is *nonflat* with constant `aK > 0` if every `x : H` admits a
decomposition `x = x⁺ - x⁻` with `x⁺, x⁻ ∈ K`, `‖x⁺‖ ≤ aK * ‖x‖`, and `‖x⁻‖ ≤ aK * ‖x‖`. -/
@[expose] def IsNonflatCone (K : ProperCone ℝ H) (aK : ℝ) : Prop :=
  0 < aK ∧ ∀ x : H, ∃ xPos ∈ K, ∃ xNeg ∈ K,
    x = xPos - xNeg ∧ ‖xPos‖ ≤ aK * ‖x‖ ∧ ‖xNeg‖ ≤ aK * ‖x‖

theorem isNonflatCone_def (K : ProperCone ℝ H) (aK : ℝ) :
    IsNonflatCone K aK =
      (0 < aK ∧ ∀ x : H, ∃ xPos ∈ K, ∃ xNeg ∈ K,
        x = xPos - xNeg ∧ ‖xPos‖ ≤ aK * ‖x‖ ∧ ‖xNeg‖ ≤ aK * ‖x‖) := rfl

@[simp, grind =]
theorem isNonflatCone_iff (K : ProperCone ℝ H) (aK : ℝ) :
    IsNonflatCone K aK ↔
      0 < aK ∧ ∀ x : H, ∃ xPos ∈ K, ∃ xNeg ∈ K,
        x = xPos - xNeg ∧ ‖xPos‖ ≤ aK * ‖x‖ ∧ ‖xNeg‖ ≤ aK * ‖x‖ := Iff.rfl

theorem IsNonflatCone.pos {K : ProperCone ℝ H} {aK : ℝ} (hK : IsNonflatCone K aK) : 0 < aK :=
  hK.1

theorem IsNonflatCone.isGeneratingProperCone {K : ProperCone ℝ H} {aK : ℝ}
    (hK : IsNonflatCone K aK) : IsGeneratingProperCone K := fun x ↦
  let ⟨xp, hxp, xn, hxn, h, _⟩ := hK.2 x; ⟨xp, hxp, xn, hxn, h⟩

/-- A proper cone `K` in `H` is *normal* with constant `bK > 0` if `x ∈ K` and `y - x ∈ K`
imply `‖x‖ ≤ bK * ‖y‖`. -/
@[expose] def IsNormalProperCone (K : ProperCone ℝ H) (bK : ℝ) : Prop :=
  0 < bK ∧ ∀ x y : H, x ∈ K → y - x ∈ K → ‖x‖ ≤ bK * ‖y‖

theorem isNormalProperCone_def (K : ProperCone ℝ H) (bK : ℝ) :
    IsNormalProperCone K bK = (0 < bK ∧ ∀ x y : H, x ∈ K → y - x ∈ K → ‖x‖ ≤ bK * ‖y‖) := rfl

@[simp, grind =]
theorem isNormalProperCone_iff (K : ProperCone ℝ H) (bK : ℝ) :
    IsNormalProperCone K bK ↔ 0 < bK ∧ ∀ x y : H, x ∈ K → y - x ∈ K → ‖x‖ ≤ bK * ‖y‖ := Iff.rfl

theorem IsNormalProperCone.pos {K : ProperCone ℝ H} {bK : ℝ} (hK : IsNormalProperCone K bK) :
    0 < bK := hK.1

theorem IsNormalProperCone.norm_le {K : ProperCone ℝ H} {bK : ℝ} (hK : IsNormalProperCone K bK)
    {x y : H} (hx : x ∈ K) (hyx : y - x ∈ K) : ‖x‖ ≤ bK * ‖y‖ := hK.2 x y hx hyx

end Predicates

section SolidAndGeneratingNormed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Every solid proper cone is explicitly nonflat (without requiring completeness of `H`). -/
theorem exists_isNonflatCone_of_isSolid {K : ProperCone ℝ H} (hK : K.IsSolid) :
    ∃ aK : ℝ, IsNonflatCone K aK := by
  obtain ⟨u, hu⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have huK : u ∈ K := interior_subset hu
  refine ⟨2 * ‖u‖ / r + 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    exact ⟨0, K.zero_mem, 0, K.zero_mem, by simp, by simp, by simp⟩
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let s : ℝ := 2 * ‖x‖ / r
    have hs_pos : 0 < s := by positivity
    have hy_mem : u + s⁻¹ • x ∈ K := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hs_pos.le)]
      have hEq : s⁻¹ * ‖x‖ = r / 2 := by dsimp [s]; field_simp
      linarith
    refine ⟨s • (u + s⁻¹ • x), K.smul_mem hy_mem hs_pos.le,
      s • u, K.smul_mem huK hs_pos.le, ?_, ?_, ?_⟩
    · rw [smul_add, smul_inv_smul₀ hs_pos.ne', add_sub_cancel_left]
    · rw [smul_add, smul_inv_smul₀ hs_pos.ne']
      calc ‖s • u + x‖ ≤ ‖s • u‖ + ‖x‖ := norm_add_le _ _
        _ = s * ‖u‖ + ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ = (2 * ‖u‖ / r + 1) * ‖x‖ := by dsimp [s]; ring
    · rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖u‖ = (2 * ‖u‖ / r) * ‖x‖ := by dsimp [s]; ring
        _ ≤ (2 * ‖u‖ / r + 1) * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) hx_pos.le

/-- Every solid proper cone is generating. -/
theorem isGeneratingProperCone_of_isSolid {K : ProperCone ℝ H} (hK : K.IsSolid) :
    IsGeneratingProperCone K := fun x ↦
  let ⟨u, hu, w, hw, hz⟩ := hK.exists_mem_interior_sub_mem x
  ⟨u, interior_subset hu, w, hw, hz⟩

/-- In a complete real normed space, every generating salient proper cone is nonflat (via
Andô–Krein–Šmulian). -/
theorem exists_isNonflatCone_of_isGenerating [CompleteSpace H] {K : ProperCone ℝ H}
    (hsal : K.IsSalient) (hgen : IsGeneratingProperCone K) :
    ∃ aK : ℝ, IsNonflatCone K aK := by
  let po : PartialOrder H :=
    { le := fun x y ↦ y - x ∈ K
      le_refl := fun x ↦ by simp
      le_trans := fun x y z hxy hyz ↦ by
        simpa [sub_add_sub_cancel] using K.add_mem hyz hxy
      le_antisymm := fun x y hxy hyx ↦ by
        have h0 := hsal hxy (by simpa using hyx)
        exact (sub_eq_zero.mp h0).symm }
  let oam : @IsOrderedAddMonoid H _ po.toPreorder :=
    let _ := po
    { add_le_add_left := fun a b (hab : b - a ∈ K) c ↦ by
        change b + c - (a + c) ∈ K
        rwa [add_sub_add_right_eq_sub] }
  let psm : @PosSMulMono ℝ H _ _ po.toPreorder _ :=
    { smul_le_smul_of_nonneg_left := fun c hc b₁ b₂ (hb : b₂ - b₁ ∈ K) ↦ by
        change c • b₂ - c • b₁ ∈ K
        rw [← smul_sub]
        exact K.smul_mem hb hc }
  have hclosed : IsClosed {x : H | @LE.le H po.toLE 0 x} := by
    have heq : {x : H | @LE.le H po.toLE 0 x} = K := by
      ext x; change x - 0 ∈ K ↔ x ∈ K; rw [sub_zero]
    rw [heq]
    exact K.isClosed
  have hgen' : @IsGeneratingCone H _ po.toPreorder := fun x ↦ by
    obtain ⟨xp, hxp, xn, hxn, rfl⟩ := hgen x
    refine ⟨xp, xn, ?_, ?_, rfl⟩
    · change xp - 0 ∈ K; rwa [sub_zero]
    · change xn - 0 ∈ K; rwa [sub_zero]
  obtain ⟨c, hc, hdecomp⟩ :=
    @exists_decomp_norm_le_of_isGeneratingCone H _ _ _ po.toPreorder oam psm hclosed hgen'
  refine ⟨c, hc, fun x ↦ ?_⟩
  obtain ⟨xp, xn, hxp, hxn, rfl, hnorm⟩ := hdecomp x
  have hxp' : xp ∈ K := by change xp - 0 ∈ K at hxp; rwa [sub_zero] at hxp
  have hxn' : xn ∈ K := by change xn - 0 ∈ K at hxn; rwa [sub_zero] at hxn
  exact ⟨xp, hxp', xn, hxn', rfl, by linarith [norm_nonneg xn], by linarith [norm_nonneg xp]⟩

end SolidAndGeneratingNormed

section SelfDualAndInnerDual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Moreau's orthogonal cone decomposition**: in a complete real Hilbert space, every self-dual
proper cone yields an orthogonal decomposition `x = x⁺ - x⁻` (`x⁺, x⁻ ∈ K`, `⟪x⁺, x⁻⟫_ℝ = 0`,
`‖x‖² = ‖x⁺‖² + ‖x⁻‖²`). -/
theorem moreau_decomp_of_isSelfDual [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : K.IsSelfDual) (x : H) :
    ∃ xPos ∈ K, ∃ xNeg ∈ K, x = xPos - xNeg ∧ ⟪xPos, xNeg⟫_ℝ = 0 ∧
      ‖x‖ ^ 2 = ‖xPos‖ ^ 2 + ‖xNeg‖ ^ 2 := by
  let xPos : H := K.proj x
  let xNeg : H := (ProperCone.innerDual (K : Set H)).proj (-x)
  have hxPos : xPos ∈ K := K.proj_mem x
  have hxNeg : xNeg ∈ K :=
    hK.innerDual_eq ▸ (ProperCone.innerDual (K : Set H)).proj_mem (-x)
  have hpol : -xNeg = K.polar.proj x := (K.polar_proj_eq_neg_innerDual_proj_neg x).symm
  have hdecomp : x = xPos - xNeg := by
    rw [sub_eq_add_neg, hpol]
    exact (K.add_polar_proj_eq_self x).symm
  have horth : ⟪xPos, xNeg⟫_ℝ = 0 := by
    have h0 := K.inner_proj_polar_proj x
    rw [← hpol, inner_neg_right, neg_eq_zero] at h0
    exact h0
  have hsq : ‖x‖ ^ 2 = ‖xPos‖ ^ 2 + ‖xNeg‖ ^ 2 := by
    have hs := K.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq x
    simpa [← hpol, norm_neg] using hs
  exact ⟨xPos, hxPos, xNeg, hxNeg, hdecomp, horth, hsq⟩

/-- In a complete real Hilbert space, every self-dual proper cone is nonflat with constant `1`. -/
theorem isNonflatCone_one_of_isSelfDual [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : K.IsSelfDual) : IsNonflatCone K 1 := by
  refine ⟨zero_lt_one, fun x ↦ ?_⟩
  obtain ⟨xp, hxp, xn, hxn, hdec, _, hsq⟩ := moreau_decomp_of_isSelfDual hK x
  have hp_le : ‖xp‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg xp), ← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖xn‖])
  have hn_le : ‖xn‖ ≤ 1 * ‖x‖ := by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg xn), ← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖xp‖])
  exact ⟨xp, hxp, xn, hxn, hdec, hp_le, hn_le⟩

/-- In a complete real Hilbert space, every self-dual proper cone is generating. -/
theorem isGeneratingProperCone_of_isSelfDual [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : K.IsSelfDual) : IsGeneratingProperCone K :=
  (isNonflatCone_one_of_isSelfDual hK).isGeneratingProperCone

/-- In a complete real Hilbert space, every self-dual proper cone is normal with constant `1`. -/
theorem isNormalProperCone_one_of_isSelfDual [CompleteSpace H] {K : ProperCone ℝ H}
    (hK : K.IsSelfDual) : IsNormalProperCone K 1 := by
  refine ⟨zero_lt_one, fun x y hx hyx ↦ ?_⟩
  rw [one_mul]
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hinn : 0 ≤ ⟪x, y - x⟫_ℝ := hK.mem_iff_forall_inner_nonneg.mp hx (y - x) hyx
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at hinn
    have hle : ‖x‖ * ‖x‖ ≤ ‖x‖ * ‖y‖ := by
      calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
        _ ≤ ⟪x, y⟫_ℝ := by linarith
        _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    exact le_of_mul_le_mul_left hle hpos

/-- If `K` is nonflat with constant `aK`, then `ProperCone.innerDual (K : Set H)` is normal with
constant `aK`. -/
theorem isNormalProperCone_innerDual_of_isNonflat [CompleteSpace H] {K : ProperCone ℝ H}
    {aK : ℝ} (hK : IsNonflatCone K aK) :
    IsNormalProperCone (ProperCone.innerDual (K : Set H)) aK := by
  refine ⟨hK.pos, fun y z hy hzy ↦ ?_⟩
  by_cases hy0 : y = 0
  · simp only [hy0, norm_zero]
    exact mul_nonneg hK.pos.le (norm_nonneg z)
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    obtain ⟨yp, hyp, yn, hyn, hydecomp, hyp_norm, _⟩ := hK.2 y
    have h1 : 0 ≤ ⟪yp, z - y⟫_ℝ := (ProperCone.mem_innerDual.mp hzy) hyp
    have h2 : 0 ≤ ⟪yn, y⟫_ℝ := (ProperCone.mem_innerDual.mp hy) hyn
    rw [inner_sub_right] at h1
    have hsq : ‖y‖ * ‖y‖ ≤ aK * ‖z‖ * ‖y‖ := by
      calc ‖y‖ * ‖y‖ = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_mul_norm y).symm
        _ = ⟪yp - yn, y⟫_ℝ := by rw [← hydecomp]
        _ = ⟪yp, y⟫_ℝ - ⟪yn, y⟫_ℝ := inner_sub_left _ _ _
        _ ≤ ⟪yp, y⟫_ℝ := by linarith
        _ ≤ ⟪yp, z⟫_ℝ := by linarith
        _ ≤ ‖yp‖ * ‖z‖ := real_inner_le_norm yp z
        _ ≤ (aK * ‖y‖) * ‖z‖ := mul_le_mul_of_nonneg_right hyp_norm (norm_nonneg z)
        _ = aK * ‖z‖ * ‖y‖ := by ring
    exact le_of_mul_le_mul_right hsq hy_pos

/-- In a complete real Hilbert space, the inner dual cone of any generating salient proper cone
is normal. -/
theorem exists_isNormalProperCone_innerDual_of_isGenerating [CompleteSpace H]
    {K : ProperCone ℝ H} (hsal : K.IsSalient) (hgen : IsGeneratingProperCone K) :
    ∃ bK : ℝ, IsNormalProperCone (ProperCone.innerDual (K : Set H)) bK := by
  obtain ⟨aK, haK⟩ := exists_isNonflatCone_of_isGenerating hsal hgen
  exact ⟨aK, isNormalProperCone_innerDual_of_isNonflat haK⟩

/-- The inner dual cone of any generating proper cone is salient. -/
theorem isSalient_innerDual_of_isGenerating [CompleteSpace H] {K : ProperCone ℝ H}
    (hgen : IsGeneratingProperCone K) :
    (ProperCone.innerDual (K : Set H)).IsSalient := by
  intro y hy hny
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
  obtain ⟨yp, hyp, yn, hyn, hydecomp⟩ := hgen y
  have h1 : 0 ≤ ⟪yp, -y⟫_ℝ := (ProperCone.mem_innerDual.mp hny) hyp
  have h2 : 0 ≤ ⟪yn, y⟫_ℝ := (ProperCone.mem_innerDual.mp hy) hyn
  rw [inner_neg_right] at h1
  have hle : ⟪y, y⟫_ℝ ≤ 0 := by
    calc ⟪y, y⟫_ℝ = ⟪yp - yn, y⟫_ℝ := by rw [← hydecomp]
      _ = ⟪yp, y⟫_ℝ - ⟪yn, y⟫_ℝ := inner_sub_left _ _ _
      _ ≤ 0 := by linarith
  exact le_antisymm hle (by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)

end SelfDualAndInnerDual

end GeneratingNonflatNormal

section ConcreteAndProductCones

/-- Product of two generating proper cones `K₁ ⊆ H₁` and `K₂ ⊆ H₂` in `WithLp 2 (H₁ × H₂)` is
generating. -/
theorem IsGeneratingProperCone.prodLp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {K₁ : ProperCone ℝ H₁} {K₂ : ProperCone ℝ H₂}
    (hK₁ : IsGeneratingProperCone K₁) (hK₂ : IsGeneratingProperCone K₂) :
    IsGeneratingProperCone (K₁.prodLp K₂) := fun x ↦ by
  obtain ⟨p₁, hp₁, n₁, hn₁, h₁⟩ := hK₁ (WithLp.ofLp x).1
  obtain ⟨p₂, hp₂, n₂, hn₂, h₂⟩ := hK₂ (WithLp.ofLp x).2
  refine ⟨WithLp.toLp 2 (p₁, p₂), ⟨hp₁, hp₂⟩, WithLp.toLp 2 (n₁, n₂), ⟨hn₁, hn₂⟩, ?_⟩
  exact WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

/-- The nonnegative ray `ProperCone.positive ℝ ℝ` is salient. -/
theorem isSalient_positive_real : (ProperCone.positive ℝ ℝ).IsSalient := by
  intro x hx hnx
  rw [ProperCone.mem_positive] at hx hnx
  linarith

/-- The nonnegative ray `ProperCone.positive ℝ ℝ` is solid. -/
theorem isSolid_positive_real : (ProperCone.positive ℝ ℝ).IsSolid := by
  rw [ProperCone.isSolid_iff]
  refine ⟨(1 : ℝ), mem_interior.mpr ⟨Ioi 0, fun _ h ↦ le_of_lt h, isOpen_Ioi, zero_lt_one⟩⟩

/-- The nonnegative ray `ProperCone.positive ℝ ℝ` is self-dual. -/
theorem isSelfDual_positive_real : (ProperCone.positive ℝ ℝ).IsSelfDual := by
  ext y
  rw [ProperCone.mem_innerDual, ProperCone.mem_positive]
  refine ⟨fun h ↦ ?_, fun hy x hx ↦ ?_⟩
  · simpa using h (by simp : (1 : ℝ) ∈ (ProperCone.positive ℝ ℝ : Set ℝ))
  · simp only [SetLike.mem_coe, ProperCone.mem_positive] at hx
    simpa [real_inner_smul_left, mul_comm] using mul_nonneg hx hy

/-- The nonnegative ray `ProperCone.positive ℝ ℝ` is generating. -/
theorem isGeneratingProperCone_positive_real :
    IsGeneratingProperCone (ProperCone.positive ℝ ℝ) :=
  isGeneratingProperCone_of_isSelfDual isSelfDual_positive_real

end ConcreteAndProductCones

end Papers.arxiv_2503_09471
