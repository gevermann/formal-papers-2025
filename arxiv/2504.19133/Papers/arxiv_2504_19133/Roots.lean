module

/- Source paper attribution (adapted work):
   Adapted from Vasudevarao Allu, Raju Biswas, Rajib Mandal (https://arxiv.org/abs/2504.19133);
   copyright (c) 2025 the author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv-2504.19133/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Critical Radii and Rational Majorants for Multiple-Schwarz Bohr Inequalities

Standard Lean axioms real-analytic root and majorant theory on `[0, 1)` for `arXiv:2504.19133`
(*The Bohr's Phenomenon involving multiple Schwarz functions*, V. Allu, R. Biswas, R. Mandal).

## Main declarations

- **Algebraic majorant monotonicity**: `quad_majorant_mono`, `monotoneOn_quad_majorant`,
  `sq_quad_majorant_mono`, `monotoneOn_sq_quad_majorant`, `moebius_real_nonneg`,
  `moebius_real_le_one`, `moebius_real_mono`, `monotoneOn_moebius_real`.
- **Critical radii, auxiliary roots, and weights**:
  - `sumPowRoot`: unique root in `(0, 1)` of `r ^ k + r ^ m - 1 = 0`.
  - `bohrAuxRootOne`, `refinedBohrEq`, `refinedBohrRadius`: `r_{m,p}` and `R_{m,p,k}`.
  - `bohrAuxRootTwo`, `refinedBohrSqEq`, `refinedBohrSqRadius`: `r_{2,m,p}` and `R_{2,m,p,k}`.
  - `areaBohrRadius`, `areaBohrWeight`: `r_k = 3 ^ (-1 / k)` and `R_m(r)` with closed forms.
  - `improvedBohrEq`, `improvedBohrRadius`: sharp improved Bohr radius `R_{3,m,k}`.
  - `improvedRogosinskiSum`, `improvedRogosinskiEq`, `improvedRogosinskiRadius`: `R_{4,m,k}`.
  - `bohrRogosinskiCoeffRadius`, `tendsto_improvedRogosinskiRadius_atTop_m`,
    `tendsto_improvedRogosinskiRadius_one_atTop_m`,
    `not_tendsto_improvedRogosinskiRadius_one_half_of_two_le`,
    `tendsto_bohrRogosinskiCoeffRadius_atTop`, `tendsto_improvedRogosinskiRadius_prod_atTop`:
    Remark 3.5 asymptotics and `N ≥ 2` limit disproof.
  - `improvedBohrSqEq`, `improvedBohrSqRadius`: sharp squared improved Bohr radius `R_{5,m,k}`.

## Source correspondence

Corresponds to `P10_Allu-Biswas-Mandal.tex`:
- `\label{Th1}`, `\label{f2}`, `\label{tab1}` -> `bohrAuxRootOne`, `refinedBohrEq`,
  `refinedBohrRadius`.
- `\label{Th2}`, `\label{f5}`, `\label{tab2}` -> `bohrAuxRootTwo`, `refinedBohrSqEq`,
  `refinedBohrSqRadius`.
- `\label{Th6}`, `\label{tab3}` -> `areaBohrRadius`, `areaBohrWeight`.
- `\label{Th3}`, `\label{f7}` -> `improvedBohrEq`, `improvedBohrRadius`.
- `\label{Th5}`, `\label{f8}` -> `improvedRogosinskiSum`, `improvedRogosinskiEq`,
  `improvedRogosinskiRadius`, `bohrRogosinskiCoeffRadius`.
- `\label{Th4}`, `\label{tab4}` -> `improvedBohrSqEq`, `improvedBohrSqRadius`.
-/

@[expose] public section

namespace Papers.arxiv_2504_19133

/-! ### 1. Algebraic majorant monotonicity and root-extraction infrastructure -/
/-- For `0 ≤ α ≤ 1 / 2`, `t + α * (1 - t ^ 2)` is monotone for `t₁ ≤ t₂ ≤ 1`. -/
theorem quad_majorant_mono {α t₁ t₂ : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2)
    (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) : t₁ + α * (1 - t₁ ^ 2) ≤ t₂ + α * (1 - t₂ ^ 2) := by
  have hmul : α * (t₁ + t₂) ≤ 1 := by
    calc α * (t₁ + t₂) ≤ α * 2 := mul_le_mul_of_nonneg_left (by linarith) hα₀
      _ ≤ 1 := by linarith
  have hfac : 0 ≤ (t₂ - t₁) * (1 - α * (t₁ + t₂)) := mul_nonneg (sub_nonneg.mpr ht) (by linarith)
  nlinarith
/-- For `0 ≤ α ≤ 1 / 2`, `t ↦ t + α * (1 - t ^ 2)` is monotone on `[0, 1]`. -/
theorem monotoneOn_quad_majorant {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 2) :
    MonotoneOn (fun t : ℝ ↦ t + α * (1 - t ^ 2)) (Set.Icc 0 1) :=
  fun _ _ _ ht₂ ht ↦ quad_majorant_mono hα₀ hα ht ht₂.2
/-- For `α ≤ 1`, `t ↦ t ^ 2 + α * (1 - t ^ 2)` is monotone on `[0, ∞)`. -/
theorem sq_quad_majorant_mono {α t₁ t₂ : ℝ} (hα : α ≤ 1) (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t₂) :
    t₁ ^ 2 + α * (1 - t₁ ^ 2) ≤ t₂ ^ 2 + α * (1 - t₂ ^ 2) := by
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := sq_le_sq' (by linarith) ht
  nlinarith
/-- For `α ≤ 1`, `t ↦ t ^ 2 + α * (1 - t ^ 2)` is monotone on `[0, 1]`. -/
theorem monotoneOn_sq_quad_majorant {α : ℝ} (hα : α ≤ 1) :
    MonotoneOn (fun t : ℝ ↦ t ^ 2 + α * (1 - t ^ 2)) (Set.Icc 0 1) :=
  fun _ ht₁ _ _ ht ↦ sq_quad_majorant_mono hα ht₁.1 ht
/-- For `0 ≤ a` and `0 ≤ x`, `(a + x) / (1 + a * x)` is nonnegative. -/
theorem moebius_real_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ (a + x) / (1 + a * x) :=
  div_nonneg (by linarith) (by positivity)
/-- For `0 ≤ a ≤ 1` and `0 ≤ x ≤ 1`, `(a + x) / (1 + a * x) ≤ 1`. -/
theorem moebius_real_le_one {a x : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    (a + x) / (1 + a * x) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have hfac : 0 ≤ (1 - a) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  nlinarith
/-- For `0 ≤ a ≤ 1`, `x ↦ (a + x) / (1 + a * x)` is monotone on `[0, ∞)`. -/
theorem moebius_real_mono {a x₁ x₂ : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) : (a + x₁) / (1 + a * x₁) ≤ (a + x₂) / (1 + a * x₂) := by
  have hd₁ : 0 < 1 + a * x₁ := by positivity
  have hd₂ : 0 < 1 + a * x₂ := by nlinarith
  rw [div_le_div_iff₀ hd₁ hd₂]
  have hfac : 0 ≤ (1 - a ^ 2) * (x₂ - x₁) := mul_nonneg (by nlinarith) (sub_nonneg.mpr hx)
  nlinarith
/-- For `0 ≤ a ≤ 1`, `x ↦ (a + x) / (1 + a * x)` is monotone on `Set.Ici 0`. -/
theorem monotoneOn_moebius_real {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    MonotoneOn (fun x : ℝ ↦ (a + x) / (1 + a * x)) (Set.Ici 0) :=
  fun _ hx₁ _ _ hx ↦ moebius_real_mono ha₀ ha₁ hx₁ hx

private lemma existsUnique_Ioo_of_strictMonoOn {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hcont : ContinuousOn f (Set.Icc 0 b)) (hmono : StrictMonoOn f (Set.Icc 0 b))
    (hf0 : f 0 < 0) (hfb : 0 < f b) : ∃! r : ℝ, r ∈ Set.Ioo 0 b ∧ f r = 0 := by
  obtain ⟨r, hr_Icc, hfr⟩ := intermediate_value_Icc hb.le hcont ⟨hf0.le, hfb.le⟩
  have hr0 : 0 < r := lt_of_le_of_ne hr_Icc.1 (by rintro rfl; exact hf0.ne hfr)
  have hrb : r < b := lt_of_le_of_ne hr_Icc.2 (by rintro rfl; exact hfb.ne' hfr)
  exact ⟨r, ⟨⟨hr0, hrb⟩, hfr⟩, fun y ⟨hy_Ioo, hfy⟩ ↦
    hmono.injOn ⟨hy_Ioo.1.le, hy_Ioo.2.le⟩ hr_Icc (hfy.trans hfr.symm)⟩

private structure IsMonoRootOn (f : ℝ → ℝ) (b : ℝ) : Prop where
  hb_pos : 0 < b
  hb_le_one : b ≤ 1
  cont : ContinuousOn f (Set.Icc 0 b)
  mono : StrictMonoOn f (Set.Icc 0 b)
  f_zero_lt : f 0 < 0
  f_b_pos : 0 < f b
  pos_above : ∀ r ∈ Set.Ico b 1, 0 < f r

private lemma IsMonoRootOn.sInf_prop {f : ℝ → ℝ} {b : ℝ} (d : IsMonoRootOn f b) :
    sInf {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0} ∈ Set.Ioo 0 b ∧
      f (sInf {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0}) = 0 ∧
      {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0} = {sInf {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0}} := by
  obtain ⟨r₀, ⟨hr₀_Ioo, hfr₀⟩, huniq⟩ :=
    existsUnique_Ioo_of_strictMonoOn d.hb_pos d.cont d.mono d.f_zero_lt d.f_b_pos
  have hset : {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0} = {r₀} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hr0, hr1, hfr⟩ ↦ huniq r ⟨⟨hr0, ?_⟩, hfr⟩, ?_⟩
    · by_contra hge; exact (d.pos_above r ⟨le_of_not_gt hge, hr1⟩).ne' hfr
    · rintro rfl; exact ⟨hr₀_Ioo.1, hr₀_Ioo.2.trans_le d.hb_le_one, hfr₀⟩
  rw [hset, csInf_singleton]; exact ⟨hr₀_Ioo, hfr₀, rfl⟩

private lemma IsMonoRootOn.mem_Ioo_one {f : ℝ → ℝ} {b : ℝ} (d : IsMonoRootOn f b) :
    sInf {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0} ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨d.sInf_prop.1.1, d.sInf_prop.1.2.trans_le d.hb_le_one⟩

private lemma IsMonoRootOn.isLeast {f : ℝ → ℝ} {b : ℝ} (d : IsMonoRootOn f b) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0} (sInf {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0}) := by
  set r₀ := sInf {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0}
  have hset : {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0} = {r₀} := d.sInf_prop.2.2
  change IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0} r₀; rw [hset]; exact isLeast_singleton

private lemma IsMonoRootOn.existsUnique_Ioo_one {f : ℝ → ℝ} {b : ℝ} (d : IsMonoRootOn f b) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ f r = 0 := by
  refine ⟨sInf {r : ℝ | 0 < r ∧ r < 1 ∧ f r = 0}, ⟨d.mem_Ioo_one, d.sInf_prop.2.1⟩,
    fun r ⟨hr, hfr⟩ ↦ ?_⟩
  have hmem : r ∈ {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0} := ⟨hr.1, hr.2, hfr⟩
  rw [d.sInf_prop.2.2] at hmem; exact hmem

private lemma IsMonoRootOn.eq_of_mem_Ioo_one {f : ℝ → ℝ} {b r : ℝ} (d : IsMonoRootOn f b)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hfr : f r = 0) :
    sInf {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0} = r :=
  d.existsUnique_Ioo_one.unique ⟨d.mem_Ioo_one, d.sInf_prop.2.1⟩ ⟨hr, hfr⟩

private lemma IsMonoRootOn.lt_zero {f : ℝ → ℝ} {b r : ℝ} (d : IsMonoRootOn f b)
    (hr₀ : 0 ≤ r) (hr : r < sInf {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0}) : f r < 0 := by
  have hR := d.sInf_prop.1
  calc f r < f (sInf {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0}) :=
        d.mono ⟨hr₀, (hr.trans hR.2).le⟩ ⟨hR.1.le, hR.2.le⟩ hr
    _ = 0 := d.sInf_prop.2.1

private lemma IsMonoRootOn.le_zero {f : ℝ → ℝ} {b r : ℝ} (d : IsMonoRootOn f b)
    (hr : r ∈ Set.Icc 0 (sInf {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0})) : f r ≤ 0 := by
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · exact d.sInf_prop.2.1.le
  · exact (d.lt_zero hr.1 hlt).le

private lemma IsMonoRootOn.pos_of_gt {f : ℝ → ℝ} {b r : ℝ} (d : IsMonoRootOn f b)
    (hr : r ∈ Set.Ioo (sInf {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0}) 1) : 0 < f r := by
  have hR := d.sInf_prop.1
  by_cases hrb : r ≤ b
  · calc 0 = f (sInf {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0}) := d.sInf_prop.2.1.symm
      _ < f r := d.mono ⟨hR.1.le, hR.2.le⟩ ⟨(hR.1.trans hr.1).le, hrb⟩ hr.1
  · exact d.pos_above r ⟨le_of_not_ge hrb, hr.2⟩

private lemma strictMonoOn_pow_pos {k : ℕ} (hk : 1 ≤ k) :
    StrictMonoOn (fun r : ℝ ↦ r ^ k) (Set.Ici 0) :=
  fun _ hr₁ _ _ hlt ↦ pow_lt_pow_left₀ hlt hr₁ (by omega)

private lemma pow_lt_one_of_mem_Ico {k : ℕ} {r : ℝ} (hk : 1 ≤ k) (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    r ^ k < 1 := pow_lt_one₀ hr.1 hr.2 (by omega)

private lemma strictMonoOn_neg_div_of_nonpos {u v : ℝ → ℝ} {b : ℝ}
    (hu : StrictMonoOn u (Set.Icc 0 b)) (hub : u b ≤ 0)
    (hv_pos : ∀ r ∈ Set.Icc 0 b, 0 < v r) (hv_mono : MonotoneOn v (Set.Icc 0 b)) :
    StrictMonoOn (fun r ↦ u r / v r) (Set.Icc 0 b) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hu12 := hu hr₁ hr₂ hlt
  have hu2 : u r₂ ≤ 0 := (hu.monotoneOn hr₂ ⟨hr₂.1.trans hr₂.2, le_rfl⟩ hr₂.2).trans hub
  have hv1 := hv_pos r₁ hr₁; have hv2 := hv_pos r₂ hr₂; have hv12 := hv_mono hr₁ hr₂ hlt.le
  rw [div_lt_div_iff₀ hv1 hv2]; nlinarith

private lemma strictMonoOn_nonneg_div_pos {u v : ℝ → ℝ} {s : Set ℝ}
    (hu_nonneg : ∀ r ∈ s, 0 ≤ u r) (hu : StrictMonoOn u s)
    (hv_pos : ∀ r ∈ s, 0 < v r) (hv_anti : AntitoneOn v s) :
    StrictMonoOn (fun r ↦ u r / v r) s := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hu1 := hu_nonneg r₁ hr₁; have hu12 := hu hr₁ hr₂ hlt
  have hv1 := hv_pos r₁ hr₁; have hv2 := hv_pos r₂ hr₂; have hv21 := hv_anti hr₁ hr₂ hlt.le
  rw [div_lt_div_iff₀ hv1 hv2]; nlinarith

private lemma strictAntiOn_mul_of_pos_nonneg {u v : ℝ → ℝ} {b : ℝ}
    (hu_pos : ∀ r ∈ Set.Icc 0 b, 0 < u r) (hu : StrictAntiOn u (Set.Icc 0 b))
    (hv_nonneg : ∀ r ∈ Set.Icc 0 b, 0 ≤ v r) (hv : StrictAntiOn v (Set.Icc 0 b)) :
    StrictAntiOn (fun r ↦ u r * v r) (Set.Icc 0 b) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hu2 := hu_pos r₂ hr₂; have hu21 := hu hr₁ hr₂ hlt
  have hv2 := hv_nonneg r₂ hr₂; have hv21 := hv hr₁ hr₂ hlt; nlinarith

private lemma twoPowMinusOne_data {a b : ℕ} {c : ℝ} (hc : 0 < c) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsMonoRootOn (fun r : ℝ ↦ r ^ a + c * r ^ b - 1) 1 where
  hb_pos := zero_lt_one; hb_le_one := le_rfl; cont := by fun_prop
  mono := fun _ hr₁ _ hr₂ hlt ↦ by
    have h1 := strictMonoOn_pow_pos ha hr₁.1 hr₂.1 hlt
    have h2 := mul_lt_mul_of_pos_left (strictMonoOn_pow_pos hb hr₁.1 hr₂.1 hlt) hc; linarith
  f_zero_lt := by simp [zero_pow (by omega : a ≠ 0), zero_pow (by omega : b ≠ 0)]
  f_b_pos := by simpa using hc
  pos_above := by simp

private lemma negDivAddPosDiv_data {f u v w : ℝ → ℝ} {b : ℝ} {k : ℕ}
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hk : 1 ≤ k)
    (hrew : ∀ r, 0 ≤ r → f r = u r / v r + w r / (1 - r ^ k))
    (hf0 : f 0 < 0) (huc : ContinuousOn u (Set.Icc 0 b)) (hum : StrictMonoOn u (Set.Icc 0 b))
    (hub : u b = 0) (hu_above : ∀ r ∈ Set.Ico b 1, 0 ≤ u r)
    (hvc : ContinuousOn v (Set.Icc 0 b)) (hv_pos : ∀ r ∈ Set.Ico 0 1, 0 < v r)
    (hvm : MonotoneOn v (Set.Icc 0 b))
    (hwc : ContinuousOn w (Set.Icc 0 b)) (hw_nonneg : ∀ r ∈ Set.Icc 0 b, 0 ≤ w r)
    (hwm : StrictMonoOn w (Set.Icc 0 b)) (hw_above : ∀ r ∈ Set.Ico b 1, 0 < w r) :
    IsMonoRootOn f b where
  hb_pos := hb.1; hb_le_one := hb.2.le; f_zero_lt := hf0
  cont := by
    have heq : Set.EqOn f (fun r ↦ u r / v r + w r / (1 - r ^ k)) (Set.Icc 0 b) :=
      fun r hr ↦ hrew r hr.1
    refine ContinuousOn.congr
      ((huc.div hvc fun r hr ↦ (hv_pos r ⟨hr.1, hr.2.trans_lt hb.2⟩).ne').add
        (hwc.div (by fun_prop) fun r hr ↦
          (sub_pos.mpr (pow_lt_one_of_mem_Ico hk ⟨hr.1, hr.2.trans_lt hb.2⟩)).ne')) heq
  mono := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    rw [hrew r₁ hr₁.1, hrew r₂ hr₂.1]
    have h1 := strictMonoOn_neg_div_of_nonpos hum hub.le
      (fun r hr ↦ hv_pos r ⟨hr.1, hr.2.trans_lt hb.2⟩) hvm hr₁ hr₂ hlt
    have h2 := strictMonoOn_nonneg_div_pos hw_nonneg hwm
      (fun r hr ↦ sub_pos.mpr (pow_lt_one_of_mem_Ico hk ⟨hr.1, hr.2.trans_lt hb.2⟩))
      (fun a ha c hc hac ↦ by linarith [(strictMonoOn_pow_pos hk).monotoneOn ha.1 hc.1 hac])
      hr₁ hr₂ hlt
    dsimp only at h1 h2; linarith
  f_b_pos := by
    rw [hrew b hb.1.le, hub, zero_div, zero_add]
    exact div_pos (hw_above b ⟨le_rfl, hb.2⟩)
      (sub_pos.mpr (pow_lt_one_of_mem_Ico hk ⟨hb.1.le, hb.2⟩))
  pos_above := fun r hr ↦ by
    have hr0 := hb.1.le.trans hr.1; rw [hrew r hr0]
    exact add_pos_of_nonneg_of_pos
      (div_nonneg (hu_above r hr) (hv_pos r ⟨hr0, hr.2⟩).le)
      (div_pos (hw_above r hr) (sub_pos.mpr (pow_lt_one_of_mem_Ico hk ⟨hr0, hr.2⟩)))

/-! ### 2. `sumPowRoot`: unique root of `r ^ k + r ^ m - 1 = 0` -/

/-- The unique root in `(0, 1)` of `r ^ k + r ^ m - 1 = 0` for `1 ≤ m, 1 ≤ k`. -/
noncomputable def sumPowRoot (m k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ r ^ k + r ^ m - 1 = 0}
theorem sumPowRoot_def (m k : ℕ) :
    sumPowRoot m k = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ r ^ k + r ^ m - 1 = 0} := rfl

private lemma sumPowRoot_data {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsMonoRootOn (fun r : ℝ ↦ r ^ k + r ^ m - 1) 1 := by
  simpa only [one_mul] using twoPowMinusOne_data one_pos hk hm
/-- For `1 ≤ m` and `1 ≤ k`, `sumPowRoot m k` lies in `(0, 1)`. -/
theorem sumPowRoot_mem_Ioo {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    sumPowRoot m k ∈ Set.Ioo (0 : ℝ) 1 := (sumPowRoot_data hm hk).mem_Ioo_one
/-- For `1 ≤ m` and `1 ≤ k`, `(sumPowRoot m k) ^ k + (sumPowRoot m k) ^ m - 1 = 0`. -/
theorem sumPowRoot_eq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (sumPowRoot m k) ^ k + (sumPowRoot m k) ^ m - 1 = 0 := (sumPowRoot_data hm hk).sInf_prop.2.1
/-- Unique root in `(0, 1)` of `r ^ k + r ^ m - 1 = 0`. -/
theorem existsUnique_sumPowRoot {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ r ^ k + r ^ m - 1 = 0 :=
  (sumPowRoot_data hm hk).existsUnique_Ioo_one
/-- `sumPowRoot m k` is the smallest root in `(0, 1)` of `r ^ k + r ^ m - 1 = 0`. -/
theorem isLeast_sumPowRoot {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ r ^ k + r ^ m - 1 = 0} (sumPowRoot m k) :=
  (sumPowRoot_data hm hk).isLeast
/-- For `0 ≤ r < sumPowRoot m k`, `r ^ k + r ^ m - 1 < 0`. -/
theorem sumPowRoot_lt_zero_of_lt {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr₀ : 0 ≤ r) (hr : r < sumPowRoot m k) : r ^ k + r ^ m - 1 < 0 :=
  (sumPowRoot_data hm hk).lt_zero hr₀ hr
/-- On `[0, sumPowRoot m k]`, `r ^ k + r ^ m - 1 ≤ 0`. -/
theorem sumPowRoot_le_zero_of_le {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r ∈ Set.Icc 0 (sumPowRoot m k)) : r ^ k + r ^ m - 1 ≤ 0 :=
  (sumPowRoot_data hm hk).le_zero hr
/-- For `sumPowRoot m k < r`, `0 < r ^ k + r ^ m - 1`. -/
theorem sumPowRoot_pos_of_gt {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : sumPowRoot m k < r) : 0 < r ^ k + r ^ m - 1 := by
  have hR0 : 0 ≤ sumPowRoot m k := (sumPowRoot_mem_Ioo hm hk).1.le
  linarith [strictMonoOn_pow_pos hk hR0 (hR0.trans hr.le) hr,
    strictMonoOn_pow_pos hm hR0 (hR0.trans hr.le) hr, sumPowRoot_eq_zero hm hk]
/-- On `[0, 1)`, `0 < 1 - r ^ k - r ^ m` holds iff `r < sumPowRoot m k`. -/
theorem one_sub_pow_sub_pow_pos_iff {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) : 0 < 1 - r ^ k - r ^ m ↔ r < sumPowRoot m k := by
  refine ⟨fun hpos ↦ ?_, fun hlt ↦ by linarith [sumPowRoot_lt_zero_of_lt hm hk hr.1 hlt]⟩
  by_contra hge; rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
  · linarith [sumPowRoot_eq_zero hm hk]
  · linarith [sumPowRoot_pos_of_gt hm hk hgt]
@[simp]
theorem sumPowRoot_one_one : sumPowRoot 1 1 = 1 / 2 :=
  (sumPowRoot_data le_rfl le_rfl).eq_of_mem_Ioo_one (by norm_num) (by norm_num)

/-! ### 3. `bohrAuxRootOne` and `refinedBohrRadius` -/

/-- The unique root `r_{m,p} ∈ (0, 1)` of `r ^ (2 * m) + 2 * r ^ p - 1 = 0`. -/
noncomputable def bohrAuxRootOne (m p : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ r ^ (2 * m) + 2 * r ^ p - 1 = 0}
theorem bohrAuxRootOne_def (m p : ℕ) :
    bohrAuxRootOne m p = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ r ^ (2 * m) + 2 * r ^ p - 1 = 0} := rfl

private lemma bohrAuxRootOne_data {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    IsMonoRootOn (fun r : ℝ ↦ r ^ (2 * m) + 2 * r ^ p - 1) 1 :=
  twoPowMinusOne_data two_pos (by omega) hp
/-- For `1 ≤ m` and `1 ≤ p`, `bohrAuxRootOne m p` lies in `(0, 1)`. -/
theorem bohrAuxRootOne_mem_Ioo {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrAuxRootOne m p ∈ Set.Ioo (0 : ℝ) 1 := (bohrAuxRootOne_data hm hp).mem_Ioo_one
/-- `(bohrAuxRootOne m p) ^ (2 * m) + 2 * (bohrAuxRootOne m p) ^ p - 1 = 0`. -/
theorem bohrAuxRootOne_eq_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    (bohrAuxRootOne m p) ^ (2 * m) + 2 * (bohrAuxRootOne m p) ^ p - 1 = 0 :=
  (bohrAuxRootOne_data hm hp).sInf_prop.2.1
/-- Unique root in `(0, 1)` of `r ^ (2 * m) + 2 * r ^ p - 1 = 0`. -/
theorem existsUnique_bohrAuxRootOne {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ r ^ (2 * m) + 2 * r ^ p - 1 = 0 :=
  (bohrAuxRootOne_data hm hp).existsUnique_Ioo_one
/-- `bohrAuxRootOne m p` is the smallest root in `(0, 1)` of `r ^ (2 * m) + 2 * r ^ p - 1 = 0`. -/
theorem isLeast_bohrAuxRootOne {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ r ^ (2 * m) + 2 * r ^ p - 1 = 0} (bohrAuxRootOne m p) :=
  (bohrAuxRootOne_data hm hp).isLeast
/-- For `0 ≤ r < bohrAuxRootOne m p`, `r ^ (2 * m) + 2 * r ^ p - 1 < 0`. -/
theorem bohrAuxRootOne_lt_zero_of_lt {m p : ℕ} {r : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hr₀ : 0 ≤ r) (hr : r < bohrAuxRootOne m p) : r ^ (2 * m) + 2 * r ^ p - 1 < 0 :=
  (bohrAuxRootOne_data hm hp).lt_zero hr₀ hr
/-- On `[0, bohrAuxRootOne m p]`, `r ^ (2 * m) + 2 * r ^ p - 1 ≤ 0`. -/
theorem bohrAuxRootOne_le_zero_of_le {m p : ℕ} {r : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hr : r ∈ Set.Icc 0 (bohrAuxRootOne m p)) : r ^ (2 * m) + 2 * r ^ p - 1 ≤ 0 :=
  (bohrAuxRootOne_data hm hp).le_zero hr
/-- For `bohrAuxRootOne m p < r`, `0 < r ^ (2 * m) + 2 * r ^ p - 1`. -/
theorem bohrAuxRootOne_pos_of_gt {m p : ℕ} {r : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hr : bohrAuxRootOne m p < r) : 0 < r ^ (2 * m) + 2 * r ^ p - 1 := by
  have hR0 : 0 ≤ bohrAuxRootOne m p := (bohrAuxRootOne_mem_Ioo hm hp).1.le
  linarith [strictMonoOn_pow_pos (by omega : 1 ≤ 2 * m) hR0 (hR0.trans hr.le) hr,
    strictMonoOn_pow_pos hp hR0 (hR0.trans hr.le) hr, bohrAuxRootOne_eq_zero hm hp]
/-- On `[0, bohrAuxRootOne m p]`, `r ^ p / (1 - r ^ (2 * m)) ≤ 1 / 2`. -/
theorem pow_div_one_sub_pow_le_one_half {m p : ℕ} {r : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hr : r ∈ Set.Icc 0 (bohrAuxRootOne m p)) : r ^ p / (1 - r ^ (2 * m)) ≤ 1 / 2 := by
  have hr1 := hr.2.trans_lt (bohrAuxRootOne_mem_Ioo hm hp).2
  have hden : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) ⟨hr.1, hr1⟩)
  rw [div_le_iff₀ hden]; linarith [bohrAuxRootOne_le_zero_of_le hm hp hr]
@[simp]
theorem bohrAuxRootOne_one_one : bohrAuxRootOne 1 1 = Real.sqrt 2 - 1 := by
  apply (bohrAuxRootOne_data le_rfl le_rfl).eq_of_mem_Ioo_one
  · have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Nat.mul_one, pow_one]; nlinarith
/-- Defining function `2 * r ^ p / (1 + r ^ m) + 2 * r ^ (2 * k) * (1 + r ^ m) / (1 - r ^ k) -
(1 - r ^ m)` for the refined Bohr radius `R_{m,p,k}`. -/
noncomputable def refinedBohrEq (m p k : ℕ) (r : ℝ) : ℝ :=
  2 * r ^ p / (1 + r ^ m) + 2 * r ^ (2 * k) * (1 + r ^ m) / (1 - r ^ k) - (1 - r ^ m)
theorem refinedBohrEq_def (m p k : ℕ) (r : ℝ) :
    refinedBohrEq m p k r =
      2 * r ^ p / (1 + r ^ m) + 2 * r ^ (2 * k) * (1 + r ^ m) / (1 - r ^ k) - (1 - r ^ m) := rfl
@[simp]
theorem refinedBohrEq_zero {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrEq m p k 0 = -1 := by
  simp [refinedBohrEq, zero_pow (by omega : m ≠ 0), zero_pow (by omega : p ≠ 0),
    zero_pow (by omega : k ≠ 0), zero_pow (by omega : 2 * k ≠ 0)]

/-- Sharp refined Bohr radius `R_{m,p,k} ∈ (0, 1)` solving `refinedBohrEq m p k r = 0`. -/
noncomputable def refinedBohrRadius (m p k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ refinedBohrEq m p k r = 0}
theorem refinedBohrRadius_def (m p k : ℕ) :
    refinedBohrRadius m p k = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ refinedBohrEq m p k r = 0} := rfl

private lemma refinedBohrEq_rw {m p k : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    refinedBohrEq m p k r = (r ^ (2 * m) + 2 * r ^ p - 1) / (1 + r ^ m) +
      2 * r ^ (2 * k) * (1 + r ^ m) / (1 - r ^ k) := by
  have hpos : (1 + r ^ m : ℝ) ≠ 0 := by positivity
  rw [refinedBohrEq]; field_simp [hpos]; ring

private lemma refinedBohrRadius_data {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    IsMonoRootOn (refinedBohrEq m p k) (bohrAuxRootOne m p) := by
  have hb := bohrAuxRootOne_mem_Ioo hm hp
  refine negDivAddPosDiv_data hb hk (fun _ hr ↦ refinedBohrEq_rw hr)
    (by rw [refinedBohrEq_zero hm hp hk]; norm_num) (by fun_prop)
    ((bohrAuxRootOne_data hm hp).mono.mono fun _ hx ↦ ⟨hx.1, hx.2.trans hb.2.le⟩)
    (bohrAuxRootOne_eq_zero hm hp)
    (fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · exact (bohrAuxRootOne_eq_zero hm hp).ge
      · exact (bohrAuxRootOne_pos_of_gt hm hp hgt).le)
    (by fun_prop) (fun r hr ↦ by have := pow_nonneg hr.1 m; linarith)
    (fun a ha c hc hac ↦ by linarith [(strictMonoOn_pow_pos hm).monotoneOn ha.1 hc.1 hac])
    (by fun_prop)
    (fun r hr ↦ by have := pow_nonneg hr.1 (2 * k); have := pow_nonneg hr.1 m; positivity)
    (fun a ha c hc hac ↦ by
      have hpow2k := strictMonoOn_pow_pos (by omega : 1 ≤ 2 * k) ha.1 hc.1 hac
      have hpowm := (strictMonoOn_pow_pos hm).monotoneOn ha.1 hc.1 hac.le
      have ha2k := pow_nonneg ha.1 (2 * k); have ham := pow_nonneg ha.1 m; nlinarith)
    (fun r hr ↦ by
      have hr0 := hb.1.le.trans hr.1; have hrp := hb.1.trans_le hr.1
      have := pow_nonneg hr0 m; positivity)
/-- For `1 ≤ m`, `1 ≤ p`, `1 ≤ k`, `refinedBohrRadius m p k` lies in `(0, 1)`. -/
theorem refinedBohrRadius_mem_Ioo {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrRadius m p k ∈ Set.Ioo (0 : ℝ) 1 := (refinedBohrRadius_data hm hp hk).mem_Ioo_one
/-- `refinedBohrRadius m p k < bohrAuxRootOne m p` for `1 ≤ m`, `1 ≤ p`, `1 ≤ k`. -/
theorem refinedBohrRadius_lt_bohrAuxRootOne {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrRadius m p k < bohrAuxRootOne m p := (refinedBohrRadius_data hm hp hk).sInf_prop.1.2
/-- `refinedBohrRadius m p k ≤ bohrAuxRootOne m p` for `1 ≤ m`, `1 ≤ p`, `1 ≤ k`. -/
theorem refinedBohrRadius_le_bohrAuxRootOne {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrRadius m p k ≤ bohrAuxRootOne m p :=
  (refinedBohrRadius_lt_bohrAuxRootOne hm hp hk).le
/-- `refinedBohrEq m p k (refinedBohrRadius m p k) = 0`. -/
theorem refinedBohrEq_refinedBohrRadius {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrEq m p k (refinedBohrRadius m p k) = 0 :=
  (refinedBohrRadius_data hm hp hk).sInf_prop.2.1
/-- Unique root in `(0, 1)` of `refinedBohrEq m p k r = 0`. -/
theorem existsUnique_refinedBohrRadius {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ refinedBohrEq m p k r = 0 :=
  (refinedBohrRadius_data hm hp hk).existsUnique_Ioo_one
/-- `refinedBohrRadius m p k` is the smallest root in `(0, 1)` of `refinedBohrEq m p k r = 0`. -/
theorem isLeast_refinedBohrRadius {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ refinedBohrEq m p k r = 0} (refinedBohrRadius m p k) :=
  (refinedBohrRadius_data hm hp hk).isLeast
/-- For `0 ≤ r < refinedBohrRadius m p k`, `refinedBohrEq m p k r < 0`. -/
theorem refinedBohrEq_lt_zero_of_lt {m p k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) (hr₀ : 0 ≤ r) (hr : r < refinedBohrRadius m p k) :
    refinedBohrEq m p k r < 0 := (refinedBohrRadius_data hm hp hk).lt_zero hr₀ hr
/-- On `[0, refinedBohrRadius m p k]`, `refinedBohrEq m p k r ≤ 0`. -/
theorem refinedBohrEq_nonpos_of_le {m p k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) (hr : r ∈ Set.Icc 0 (refinedBohrRadius m p k)) :
    refinedBohrEq m p k r ≤ 0 := (refinedBohrRadius_data hm hp hk).le_zero hr
/-- On `(refinedBohrRadius m p k, 1)`, `0 < refinedBohrEq m p k r`. -/
theorem refinedBohrEq_pos_of_gt {m p k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) (hr : r ∈ Set.Ioo (refinedBohrRadius m p k) 1) :
    0 < refinedBohrEq m p k r := (refinedBohrRadius_data hm hp hk).pos_of_gt hr
/-- Algebraic factorization `(1 - r ^ 2) * refinedBohrEq 1 1 1 r =
(r ^ 2 + 1) * (2 * r ^ 2 + 3 * r - 1)` for `r ≠ 1` and `r ≠ -1`. -/
theorem one_sub_sq_mul_refinedBohrEq_one_one_one {r : ℝ} (hr1 : r ≠ 1) (hr_neg1 : r ≠ -1) :
    (1 - r ^ 2) * refinedBohrEq 1 1 1 r = (r ^ 2 + 1) * (2 * r ^ 2 + 3 * r - 1) := by
  have h1 : 1 + r ≠ 0 := by intro h; exact hr_neg1 (by linarith)
  have h2 := sub_ne_zero.mpr hr1.symm
  rw [refinedBohrEq]; simp only [pow_one]; field_simp [h1, h2]; ring
@[simp]
theorem refinedBohrRadius_one_one_one : refinedBohrRadius 1 1 1 = (Real.sqrt 17 - 3) / 4 := by
  have h4 : (4 : ℝ) < Real.sqrt 17 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h5 : Real.sqrt 17 < 5 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  apply (refinedBohrRadius_data le_rfl le_rfl le_rfl).eq_of_mem_Ioo_one
  · exact ⟨by linarith, by linarith⟩
  · set r : ℝ := (Real.sqrt 17 - 3) / 4
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    have h1mr2 : 1 - r ^ 2 ≠ 0 := by dsimp [r]; nlinarith
    have hfac := one_sub_sq_mul_refinedBohrEq_one_one_one (r := r) hr_lt1.ne
      (by dsimp [r]; linarith)
    have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hquad : 2 * r ^ 2 + 3 * r - 1 = 0 := by dsimp [r]; nlinarith
    rw [hquad, mul_zero] at hfac; exact (mul_eq_zero.mp hfac).resolve_left h1mr2

/-! ### 4. `bohrAuxRootTwo` and `refinedBohrSqRadius` -/

/-- The unique root `r_{2,m,p} ∈ (0, 1)` of `1 - r ^ (2 * m) - r ^ p = 0`. -/
noncomputable def bohrAuxRootTwo (m p : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ 1 - r ^ (2 * m) - r ^ p = 0}
theorem bohrAuxRootTwo_def (m p : ℕ) :
    bohrAuxRootTwo m p = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ 1 - r ^ (2 * m) - r ^ p = 0} := rfl

private lemma bohrAuxRootTwo_eq_sumPowRoot (m p : ℕ) :
    bohrAuxRootTwo m p = sumPowRoot (2 * m) p := by
  rw [bohrAuxRootTwo_def, sumPowRoot_def]; congr 1; ext r; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩⟩
/-- For `1 ≤ m` and `1 ≤ p`, `bohrAuxRootTwo m p` lies in `(0, 1)`. -/
theorem bohrAuxRootTwo_mem_Ioo {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    bohrAuxRootTwo m p ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [bohrAuxRootTwo_eq_sumPowRoot]; exact sumPowRoot_mem_Ioo (by omega) hp
/-- `1 - (bohrAuxRootTwo m p) ^ (2 * m) - (bohrAuxRootTwo m p) ^ p = 0`. -/
theorem bohrAuxRootTwo_eq_zero {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    1 - (bohrAuxRootTwo m p) ^ (2 * m) - (bohrAuxRootTwo m p) ^ p = 0 := by
  rw [bohrAuxRootTwo_eq_sumPowRoot]
  linarith [sumPowRoot_eq_zero (m := 2 * m) (k := p) (by omega) hp]
/-- Unique root in `(0, 1)` of `1 - r ^ (2 * m) - r ^ p = 0`. -/
theorem existsUnique_bohrAuxRootTwo {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ 1 - r ^ (2 * m) - r ^ p = 0 := by
  obtain ⟨r₀, ⟨hr₀, h0⟩, huniq⟩ := existsUnique_sumPowRoot (m := 2 * m) (k := p) (by omega) hp
  exact ⟨r₀, ⟨hr₀, by linarith⟩, fun r ⟨hr, h⟩ ↦ huniq r ⟨hr, by linarith⟩⟩
/-- `bohrAuxRootTwo m p` is the smallest root in `(0, 1)` of `1 - r ^ (2 * m) - r ^ p = 0`. -/
theorem isLeast_bohrAuxRootTwo {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ 1 - r ^ (2 * m) - r ^ p = 0} (bohrAuxRootTwo m p) := by
  have hset : {r : ℝ | 0 < r ∧ r < 1 ∧ 1 - r ^ (2 * m) - r ^ p = 0} =
      {r : ℝ | 0 < r ∧ r < 1 ∧ r ^ p + r ^ (2 * m) - 1 = 0} := by
    ext r; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, by linarith⟩⟩
  rw [hset, bohrAuxRootTwo_eq_sumPowRoot]; exact isLeast_sumPowRoot (by omega) hp
/-- For `0 ≤ r < bohrAuxRootTwo m p`, `r ^ (2 * m) + r ^ p - 1 < 0`. -/
theorem bohrAuxRootTwo_lt_zero_of_lt {m p : ℕ} {r : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hr₀ : 0 ≤ r) (hr : r < bohrAuxRootTwo m p) : r ^ (2 * m) + r ^ p - 1 < 0 := by
  rw [bohrAuxRootTwo_eq_sumPowRoot] at hr
  linarith [sumPowRoot_lt_zero_of_lt (m := 2 * m) (k := p) (by omega) hp hr₀ hr]
/-- For `bohrAuxRootTwo m p < r`, `0 < r ^ (2 * m) + r ^ p - 1`. -/
theorem bohrAuxRootTwo_pos_of_gt {m p : ℕ} {r : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hr : bohrAuxRootTwo m p < r) : 0 < r ^ (2 * m) + r ^ p - 1 := by
  rw [bohrAuxRootTwo_eq_sumPowRoot] at hr
  linarith [sumPowRoot_pos_of_gt (m := 2 * m) (k := p) (by omega) hp hr]
/-- On `[0, bohrAuxRootTwo m p]`, `r ^ p / (1 - r ^ (2 * m)) ≤ 1`. -/
theorem pow_div_one_sub_pow_le_one {m p : ℕ} {r : ℝ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hr : r ∈ Set.Icc 0 (bohrAuxRootTwo m p)) : r ^ p / (1 - r ^ (2 * m)) ≤ 1 := by
  have hr1 := hr.2.trans_lt (bohrAuxRootTwo_mem_Ioo hm hp).2
  have hden : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) ⟨hr.1, hr1⟩)
  rw [div_le_one hden, bohrAuxRootTwo_eq_sumPowRoot] at *
  linarith [sumPowRoot_le_zero_of_le (m := 2 * m) (k := p) (by omega) hp hr]
@[simp]
theorem bohrAuxRootTwo_one_one : bohrAuxRootTwo 1 1 = (Real.sqrt 5 - 1) / 2 := by
  rw [bohrAuxRootTwo_eq_sumPowRoot]
  apply (sumPowRoot_data (by omega) le_rfl).eq_of_mem_Ioo_one
  · have h2 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h3 : Real.sqrt 5 < 3 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    exact ⟨by linarith, by linarith⟩
  · have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    simp only [Nat.mul_one, pow_one]; nlinarith
/-- Defining function `r ^ (2 * k) / (1 - r ^ k) - (1 - r ^ (2 * m) - r ^ p) / (1 + r ^ m) ^ 2`
for the squared refined Bohr radius `R_{2,m,p,k}`. -/
noncomputable def refinedBohrSqEq (m p k : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * k) / (1 - r ^ k) - (1 - r ^ (2 * m) - r ^ p) / (1 + r ^ m) ^ 2
theorem refinedBohrSqEq_def (m p k : ℕ) (r : ℝ) :
    refinedBohrSqEq m p k r =
      r ^ (2 * k) / (1 - r ^ k) - (1 - r ^ (2 * m) - r ^ p) / (1 + r ^ m) ^ 2 := rfl
@[simp]
theorem refinedBohrSqEq_zero {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrSqEq m p k 0 = -1 := by
  simp [refinedBohrSqEq, zero_pow (by omega : m ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
    zero_pow (by omega : p ≠ 0), zero_pow (by omega : k ≠ 0), zero_pow (by omega : 2 * k ≠ 0)]
/-- Sharp squared refined Bohr radius `R_{2,m,p,k} ∈ (0, 1)` solving
`refinedBohrSqEq m p k r = 0`. -/
noncomputable def refinedBohrSqRadius (m p k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ refinedBohrSqEq m p k r = 0}
theorem refinedBohrSqRadius_def (m p k : ℕ) :
    refinedBohrSqRadius m p k = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ refinedBohrSqEq m p k r = 0} := rfl

private lemma refinedBohrSqRadius_data {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    IsMonoRootOn (refinedBohrSqEq m p k) (bohrAuxRootTwo m p) := by
  have hb := bohrAuxRootTwo_mem_Ioo hm hp
  refine negDivAddPosDiv_data (u := fun r ↦ r ^ (2 * m) + r ^ p - 1)
    (v := fun r ↦ (1 + r ^ m) ^ 2) (w := fun r ↦ r ^ (2 * k)) hb hk
    (fun r _ ↦ by rw [refinedBohrSqEq]; ring)
    (by rw [refinedBohrSqEq_zero hm hp hk]; norm_num) (by fun_prop)
    (fun a ha c hc hac ↦ by
      linarith [strictMonoOn_pow_pos (by omega : 1 ≤ 2 * m) ha.1 hc.1 hac,
        strictMonoOn_pow_pos hp ha.1 hc.1 hac])
    (by linarith [bohrAuxRootTwo_eq_zero hm hp])
    (fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · linarith [bohrAuxRootTwo_eq_zero hm hp]
      · exact (bohrAuxRootTwo_pos_of_gt hm hp hgt).le)
    (by fun_prop) (fun r hr ↦ by have := pow_nonneg hr.1 m; positivity)
    (fun a ha c hc hac ↦ by
      have hle := (strictMonoOn_pow_pos hm).monotoneOn ha.1 hc.1 hac
      have ha0 := pow_nonneg ha.1 m; nlinarith)
    (by fun_prop) (fun r hr ↦ pow_nonneg hr.1 (2 * k))
    (fun a ha c hc hac ↦ strictMonoOn_pow_pos (by omega : 1 ≤ 2 * k) ha.1 hc.1 hac)
    (fun r hr ↦ pow_pos (hb.1.trans_le hr.1) (2 * k))
/-- For `1 ≤ m`, `1 ≤ p`, `1 ≤ k`, `refinedBohrSqRadius m p k` lies in `(0, 1)`. -/
theorem refinedBohrSqRadius_mem_Ioo {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrSqRadius m p k ∈ Set.Ioo (0 : ℝ) 1 := (refinedBohrSqRadius_data hm hp hk).mem_Ioo_one
/-- `refinedBohrSqRadius m p k ∈ (0, bohrAuxRootTwo m p)` for `1 ≤ m`, `1 ≤ p`, `1 ≤ k`. -/
theorem refinedBohrSqRadius_mem_Ioo_bohrAuxRootTwo {m p k : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrSqRadius m p k ∈ Set.Ioo 0 (bohrAuxRootTwo m p) :=
  (refinedBohrSqRadius_data hm hp hk).sInf_prop.1
/-- `refinedBohrSqRadius m p k < bohrAuxRootTwo m p` for `1 ≤ m`, `1 ≤ p`, `1 ≤ k`. -/
theorem refinedBohrSqRadius_lt_bohrAuxRootTwo {m p k : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) : refinedBohrSqRadius m p k < bohrAuxRootTwo m p :=
  (refinedBohrSqRadius_mem_Ioo_bohrAuxRootTwo hm hp hk).2
/-- `refinedBohrSqEq m p k (refinedBohrSqRadius m p k) = 0`. -/
theorem refinedBohrSqEq_refinedBohrSqRadius {m p k : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    refinedBohrSqEq m p k (refinedBohrSqRadius m p k) = 0 :=
  (refinedBohrSqRadius_data hm hp hk).sInf_prop.2.1
/-- Unique root in `(0, 1)` of `refinedBohrSqEq m p k r = 0`. -/
theorem existsUnique_refinedBohrSqRadius {m p k : ℕ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ refinedBohrSqEq m p k r = 0 :=
  (refinedBohrSqRadius_data hm hp hk).existsUnique_Ioo_one
/-- `refinedBohrSqRadius m p k` is the smallest root in `(0, 1)` of
`refinedBohrSqEq m p k r = 0`. -/
theorem isLeast_refinedBohrSqRadius {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ refinedBohrSqEq m p k r = 0} (refinedBohrSqRadius m p k) :=
  (refinedBohrSqRadius_data hm hp hk).isLeast
/-- For `0 ≤ r < refinedBohrSqRadius m p k`, `refinedBohrSqEq m p k r < 0`. -/
theorem refinedBohrSqEq_lt_zero_of_lt {m p k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) (hr₀ : 0 ≤ r) (hr : r < refinedBohrSqRadius m p k) :
    refinedBohrSqEq m p k r < 0 := (refinedBohrSqRadius_data hm hp hk).lt_zero hr₀ hr
/-- On `[0, refinedBohrSqRadius m p k]`, `refinedBohrSqEq m p k r ≤ 0`. -/
theorem refinedBohrSqEq_nonpos_of_le {m p k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) (hr : r ∈ Set.Icc 0 (refinedBohrSqRadius m p k)) :
    refinedBohrSqEq m p k r ≤ 0 := (refinedBohrSqRadius_data hm hp hk).le_zero hr
/-- On `(refinedBohrSqRadius m p k, 1)`, `0 < refinedBohrSqEq m p k r`. -/
theorem refinedBohrSqEq_pos_of_gt {m p k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hp : 1 ≤ p) (hk : 1 ≤ k) (hr : r ∈ Set.Ioo (refinedBohrSqRadius m p k) 1) :
    0 < refinedBohrSqEq m p k r := (refinedBohrSqRadius_data hm hp hk).pos_of_gt hr

private lemma mul_refinedBohrSqEq_one_one_one {r : ℝ} (hr1 : r ≠ 1) (hr_neg1 : r ≠ -1) :
    (1 - r) * (1 + r) ^ 2 * refinedBohrSqEq 1 1 1 r =
      -(1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4) := by
  have h1 := sub_ne_zero.mpr hr1.symm
  have h2 : 1 + r ≠ 0 := by intro h; exact hr_neg1 (by linarith)
  rw [refinedBohrSqEq]; simp only [pow_one, Nat.mul_one]; field_simp [h1, h2]; ring
/-- On `(0, 1)`, `1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0` holds iff
`r = refinedBohrSqRadius 1 1 1`. -/
theorem refinedBohrSqRadius_one_one_one_poly_iff_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0 ↔ r = refinedBohrSqRadius 1 1 1 := by
  have hfac := mul_refinedBohrSqEq_one_one_one (r := r) hr.2.ne (by linarith [hr.1])
  have h1r := sub_pos.mpr hr.2; have h1pr : 0 < 1 + r := by linarith [hr.1]
  have hden : (1 - r) * (1 + r) ^ 2 ≠ 0 := by positivity
  refine ⟨fun hp ↦ ?_, ?_⟩
  · have h0 : refinedBohrSqEq 1 1 1 r = 0 := by
      rw [hp, neg_zero] at hfac; exact (mul_eq_zero.mp hfac).resolve_left hden
    exact ((refinedBohrSqRadius_data le_rfl le_rfl le_rfl).eq_of_mem_Ioo_one hr h0).symm
  · rintro rfl; rw [refinedBohrSqEq_refinedBohrSqRadius le_rfl le_rfl le_rfl, mul_zero] at hfac
    linarith
/-- On `(0, ∞)`, `1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0` holds iff
`r = refinedBohrSqRadius 1 1 1`. -/
theorem refinedBohrSqRadius_one_one_one_poly_iff_Ioi {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0 ↔ r = refinedBohrSqRadius 1 1 1 := by
  by_cases hr1 : r < 1
  · exact refinedBohrSqRadius_one_one_one_poly_iff_Ioo ⟨hr, hr1⟩
  · have hge : 1 ≤ r := le_of_not_gt hr1
    have hneg : 1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 < 0 := by
      have h2 : 1 ≤ r ^ 2 := by nlinarith
      have h3 : 1 ≤ r ^ 3 := by nlinarith
      have h4 : 1 ≤ r ^ 4 := by nlinarith
      linarith
    have hR := (refinedBohrSqRadius_mem_Ioo le_rfl le_rfl le_rfl).2
    exact ⟨fun h ↦ absurd h hneg.ne, fun h ↦ absurd h (by linarith)⟩
/-- `refinedBohrSqRadius 1 1 1` is the unique positive root of
`1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0`. -/
theorem existsUnique_pos_refinedBohrSqRadius_one_one_one_poly :
    ∃! r : ℝ, r ∈ Set.Ioi (0 : ℝ) ∧ 1 - 2 * r - r ^ 2 - r ^ 3 - r ^ 4 = 0 := by
  have hR := refinedBohrSqRadius_mem_Ioo le_rfl le_rfl le_rfl
  exact ⟨refinedBohrSqRadius 1 1 1,
    ⟨hR.1, (refinedBohrSqRadius_one_one_one_poly_iff_Ioo hR).mpr rfl⟩,
    fun r ⟨hr, hp⟩ ↦ (refinedBohrSqRadius_one_one_one_poly_iff_Ioi hr).mp hp⟩

/-! ### 5. `areaBohrRadius` and `areaBohrWeight` -/

/-- Explicit radius `r_k := 3 ^ (-1 / k)` solving `3 * r ^ k - 1 = 0` on `(0, 1)`. -/
noncomputable def areaBohrRadius (k : ℕ) : ℝ := (3 : ℝ) ^ (-(1 / (k : ℝ)))
theorem areaBohrRadius_def (k : ℕ) : areaBohrRadius k = (3 : ℝ) ^ (-(1 / (k : ℝ))) := rfl

/-- Area weight `R_m(r) := (1 - r ^ (2 * m)) ^ 2 / (8 * r ^ (2 * m))`. -/
noncomputable def areaBohrWeight (m : ℕ) (r : ℝ) : ℝ :=
  (1 - r ^ (2 * m)) ^ 2 / (8 * r ^ (2 * m))
theorem areaBohrWeight_def (m : ℕ) (r : ℝ) :
    areaBohrWeight m r = (1 - r ^ (2 * m)) ^ 2 / (8 * r ^ (2 * m)) := rfl
/-- For `1 ≤ k`, `areaBohrRadius k` lies in `(0, 1)`. -/
theorem areaBohrRadius_mem_Ioo {k : ℕ} (hk : 1 ≤ k) : areaBohrRadius k ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [areaBohrRadius_def]; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (div_pos one_pos hk_pos))⟩
/-- For `1 ≤ k`, `(areaBohrRadius k) ^ k = 1 / 3`. -/
theorem areaBohrRadius_pow {k : ℕ} (hk : 1 ≤ k) : (areaBohrRadius k) ^ k = 1 / 3 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [areaBohrRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hexp : -(1 / (k : ℝ)) * (k : ℝ) = -1 := by field_simp [hk_ne]
  rw [hexp, Real.rpow_neg_one]; norm_num
/-- For `1 ≤ k`, `3 * (areaBohrRadius k) ^ k - 1 = 0`. -/
theorem areaBohrRadius_eq_zero {k : ℕ} (hk : 1 ≤ k) : 3 * (areaBohrRadius k) ^ k - 1 = 0 := by
  rw [areaBohrRadius_pow hk]; norm_num
/-- For `1 ≤ k`, `areaBohrRadius k` is the unique root in `(0, ∞)` of `3 * r ^ k - 1 = 0`. -/
theorem existsUnique_areaBohrRadius_Ioi {k : ℕ} (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioi (0 : ℝ) ∧ 3 * r ^ k - 1 = 0 := by
  refine ⟨areaBohrRadius k, ⟨(areaBohrRadius_mem_Ioo hk).1, areaBohrRadius_eq_zero hk⟩,
    fun r ⟨hr, h0⟩ ↦ ?_⟩
  have hmono : StrictMonoOn (fun x : ℝ ↦ 3 * x ^ k - 1) (Set.Ici 0) :=
    fun a ha c hc hac ↦ by linarith [strictMonoOn_pow_pos hk ha hc hac]
  exact hmono.injOn hr.le (areaBohrRadius_mem_Ioo hk).1.le
    (h0.trans (areaBohrRadius_eq_zero hk).symm)
/-- For `1 ≤ k`, `areaBohrRadius k` is the unique root in `(0, 1)` of `3 * r ^ k - 1 = 0`. -/
theorem existsUnique_areaBohrRadius_Ioo {k : ℕ} (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ 3 * r ^ k - 1 = 0 :=
  ⟨areaBohrRadius k, ⟨areaBohrRadius_mem_Ioo hk, areaBohrRadius_eq_zero hk⟩, fun _ ⟨hr, h0⟩ ↦
    (existsUnique_areaBohrRadius_Ioi hk).unique ⟨hr.1, h0⟩
      ⟨(areaBohrRadius_mem_Ioo hk).1, areaBohrRadius_eq_zero hk⟩⟩
/-- `areaBohrRadius k` is the smallest root in `(0, 1)` of `3 * r ^ k - 1 = 0`. -/
theorem isLeast_areaBohrRadius {k : ℕ} (hk : 1 ≤ k) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ 3 * r ^ k - 1 = 0} (areaBohrRadius k) :=
  ⟨⟨(areaBohrRadius_mem_Ioo hk).1, (areaBohrRadius_mem_Ioo hk).2, areaBohrRadius_eq_zero hk⟩,
    fun _ ⟨hr0, hr1, h0⟩ ↦ le_of_eq ((existsUnique_areaBohrRadius_Ioo hk).unique
      ⟨areaBohrRadius_mem_Ioo hk, areaBohrRadius_eq_zero hk⟩ ⟨⟨hr0, hr1⟩, h0⟩)⟩
/-- For `0 ≤ r < areaBohrRadius k`, `3 * r ^ k - 1 < 0`. -/
theorem three_mul_pow_sub_one_lt_zero_of_lt {k : ℕ} {r : ℝ} (hk : 1 ≤ k)
    (hr₀ : 0 ≤ r) (hr : r < areaBohrRadius k) : 3 * r ^ k - 1 < 0 := by
  linarith [strictMonoOn_pow_pos hk hr₀ (areaBohrRadius_mem_Ioo hk).1.le hr,
    areaBohrRadius_eq_zero hk]
/-- On `[0, areaBohrRadius k]`, `3 * r ^ k ≤ 1`. -/
theorem three_mul_pow_le_one_of_le {k : ℕ} {r : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Set.Icc 0 (areaBohrRadius k)) : 3 * r ^ k ≤ 1 := by
  have hle := (strictMonoOn_pow_pos hk).monotoneOn hr.1 (areaBohrRadius_mem_Ioo hk).1.le hr.2
  linarith [areaBohrRadius_eq_zero hk]
/-- On `(areaBohrRadius k, ∞)`, `1 < 3 * r ^ k`. -/
theorem one_lt_three_mul_pow_of_gt {k : ℕ} {r : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Set.Ioi (areaBohrRadius k)) : 1 < 3 * r ^ k := by
  have hR0 := (areaBohrRadius_mem_Ioo hk).1.le
  linarith [strictMonoOn_pow_pos hk hR0 (hR0.trans hr.le) hr, areaBohrRadius_eq_zero hk]
/-- On `(areaBohrRadius k, 1)`, `0 < 3 * r ^ k - 1`. -/
theorem three_mul_pow_sub_one_pos_of_gt {k : ℕ} {r : ℝ} (hk : 1 ≤ k)
    (hr : r ∈ Set.Ioo (areaBohrRadius k) 1) : 0 < 3 * r ^ k - 1 := by
  linarith [one_lt_three_mul_pow_of_gt hk hr.1]
@[simp]
theorem areaBohrRadius_one : areaBohrRadius 1 = 1 / 3 := by
  simpa using areaBohrRadius_pow (k := 1) le_rfl
@[simp]
theorem areaBohrRadius_two : areaBohrRadius 2 = 1 / Real.sqrt 3 := by
  rw [areaBohrRadius_def, Nat.cast_ofNat, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
@[simp]
theorem areaBohrRadius_three : areaBohrRadius 3 = 1 / (3 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [areaBohrRadius_def, Nat.cast_ofNat, Real.rpow_neg (by norm_num), one_div, one_div]
/-- For every `1 ≤ k`, `areaBohrWeight k (areaBohrRadius k) = 8 / 9`. -/
theorem areaBohrWeight_self {k : ℕ} (hk : 1 ≤ k) : areaBohrWeight k (areaBohrRadius k) = 8 / 9 := by
  rw [areaBohrWeight_def, mul_comm 2 k, pow_mul, areaBohrRadius_pow hk]; norm_num
/-- Closed-form area weight `areaBohrWeight 2 (areaBohrRadius 1) = 800 / 81`. -/
theorem areaBohrWeight_two_areaBohrRadius_one :
    areaBohrWeight 2 (areaBohrRadius 1) = 800 / 81 := by
  rw [areaBohrRadius_one, areaBohrWeight_def]; norm_num
/-- Closed-form area weight `areaBohrWeight 1 (areaBohrRadius 2) = 1 / 6`. -/
theorem areaBohrWeight_one_areaBohrRadius_two : areaBohrWeight 1 (areaBohrRadius 2) = 1 / 6 := by
  rw [areaBohrWeight_def, Nat.mul_one, areaBohrRadius_pow (by omega : 1 ≤ 2)]; norm_num
/-- Closed-form area weight `areaBohrWeight 2 (areaBohrRadius 2) = 8 / 9`. -/
theorem areaBohrWeight_two_areaBohrRadius_two : areaBohrWeight 2 (areaBohrRadius 2) = 8 / 9 :=
  areaBohrWeight_self (by omega)
/-- Closed-form area weight `areaBohrWeight 1 (areaBohrRadius 3) =
(3 - 3 ^ (1 / 3)) ^ 2 / (24 * 3 ^ (1 / 3))`. -/
theorem areaBohrWeight_one_areaBohrRadius_three :
    areaBohrWeight 1 (areaBohrRadius 3) =
      (3 - (3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 / (24 * (3 : ℝ) ^ ((1 : ℝ) / 3)) := by
  set c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [areaBohrRadius_three, areaBohrWeight_def]
  change (1 - (1 / c) ^ (2 * 1)) ^ 2 / (8 * (1 / c) ^ (2 * 1)) = (3 - c) ^ 2 / (24 * c)
  have hc_ne := hc_pos.ne'; simp only [one_div, inv_pow]; field_simp [hc_ne]
  calc (c ^ (2 * 1) - 1) ^ 2 * c * 24 = 8 * (3 * c ^ 2 * c ^ 3 - 6 * c ^ 3 + 3 * c) := by ring
    _ = 8 * (9 * c ^ 2 - 18 + 3 * c) := by rw [hc3]; ring
    _ = c ^ (2 * 1) * 8 * (3 - c) ^ 2 := by
      have hsub : c ^ (2 * 1) * 8 * (3 - c) ^ 2 = 8 * (9 * c ^ 2 - 6 * c ^ 3 + c * c ^ 3) := by
        ring
      rw [hsub, hc3]; ring
/-- Closed-form area weight `areaBohrWeight 2 (areaBohrRadius 3) =
(9 - 3 ^ (2 / 3)) ^ 2 / (72 * 3 ^ (2 / 3))`. -/
theorem areaBohrWeight_two_areaBohrRadius_three :
    areaBohrWeight 2 (areaBohrRadius 3) =
      (9 - (3 : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (72 * (3 : ℝ) ^ ((2 : ℝ) / 3)) := by
  set c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc2 : (3 : ℝ) ^ ((2 : ℝ) / 3) = c ^ 2 := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [areaBohrRadius_three, hc2, areaBohrWeight_def]
  change (1 - (1 / c) ^ (2 * 2)) ^ 2 / (8 * (1 / c) ^ (2 * 2)) = (9 - c ^ 2) ^ 2 / (72 * c ^ 2)
  have hc_ne := hc_pos.ne'; simp only [one_div, inv_pow]; field_simp [hc_ne]
  have hc6 : c ^ 6 = 9 := by calc c ^ 6 = (c ^ 3) ^ 2 := by ring
    _ = 9 := by rw [hc3]; norm_num
  calc (c ^ (2 * 2) - 1) ^ 2 * c ^ 2 * 72
      = 8 * (9 * c ^ 4 * c ^ 6 - 18 * c ^ 6 + 9 * c ^ 2) := by ring
    _ = 8 * (81 * c ^ 4 - 162 + 9 * c ^ 2) := by rw [hc6]; ring
    _ = c ^ (2 * 2) * 8 * (9 - c ^ 2) ^ 2 := by
      have hsub : c ^ (2 * 2) * 8 * (9 - c ^ 2) ^ 2 =
          8 * (81 * c ^ 4 - 18 * c ^ 6 + c ^ 2 * c ^ 6) := by ring
      rw [hsub, hc6]; ring

/-! ### 6. `improvedBohrRadius` and `improvedBohrSqRadius` -/
/-- Defining function `2 * r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m)` for
`R_{3,m,k}`. -/
noncomputable def improvedBohrEq (m k : ℕ) (r : ℝ) : ℝ :=
  2 * r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m)
theorem improvedBohrEq_def (m k : ℕ) (r : ℝ) :
    improvedBohrEq m k r = 2 * r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m) := rfl
@[simp]
theorem improvedBohrEq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : improvedBohrEq m k 0 = -1 := by
  simp [improvedBohrEq, zero_pow (by omega : 2 * k ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
    zero_pow (by omega : k ≠ 0), zero_pow (by omega : m ≠ 0)]

/-- Sharp improved Bohr radius `R_{3,m,k} ∈ (0, 1)` solving `improvedBohrEq m k r = 0`. -/
noncomputable def improvedBohrRadius (m k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ improvedBohrEq m k r = 0}
theorem improvedBohrRadius_def (m k : ℕ) :
    improvedBohrRadius m k = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ improvedBohrEq m k r = 0} := rfl

private lemma improvedBohr_mono_aux {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    StrictAntiOn (fun r : ℝ ↦ (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m))
      (Set.Icc 0 (sumPowRoot m k)) := by
  have hb := sumPowRoot_mem_Ioo hm hk
  exact strictAntiOn_mul_of_pos_nonneg
    (fun r hr ↦ sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) ⟨hr.1, hr.2.trans_lt hb.2⟩))
    (fun a ha c hc hac ↦ by linarith [strictMonoOn_pow_pos (by omega : 1 ≤ 2 * m) ha.1 hc.1 hac])
    (fun r hr ↦ by linarith [sumPowRoot_le_zero_of_le hm hk hr])
    (fun a ha c hc hac ↦ by
      linarith [strictMonoOn_pow_pos hk ha.1 hc.1 hac, strictMonoOn_pow_pos hm ha.1 hc.1 hac])

private lemma improvedBohr_pos_above_aux {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r ∈ Set.Ico (sumPowRoot m k) 1) : (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m) ≤ 0 := by
  have hr0 := (sumPowRoot_mem_Ioo hm hk).1.le.trans hr.1
  have h1 : 0 ≤ 1 - r ^ (2 * m) := sub_nonneg.mpr (pow_lt_one_of_mem_Ico (by omega) ⟨hr0, hr.2⟩).le
  have h2 : 1 - r ^ k - r ^ m ≤ 0 := by
    rcases eq_or_lt_of_le hr.1 with rfl | hgt
    · linarith [sumPowRoot_eq_zero hm hk]
    · linarith [sumPowRoot_pos_of_gt hm hk hgt]
  exact mul_nonpos_of_nonneg_of_nonpos h1 h2

private lemma improvedBohrGen_data {m k : ℕ} {c : ℝ} (hc : 0 < c) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsMonoRootOn (fun r : ℝ ↦ c * r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m))
      (sumPowRoot m k) := by
  have hb := sumPowRoot_mem_Ioo hm hk
  refine { hb_pos := hb.1, hb_le_one := hb.2.le, cont := by fun_prop
           mono := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
             have h1 := improvedBohr_mono_aux hm hk hr₁ hr₂ hlt
             have h2 := mul_lt_mul_of_pos_left (strictMonoOn_pow_pos (by omega : 1 ≤ 2 * k)
               hr₁.1 hr₂.1 hlt) hc
             dsimp only; linarith
           f_zero_lt := by simp [zero_pow (by omega : 2 * k ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
             zero_pow (by omega : k ≠ 0), zero_pow (by omega : m ≠ 0)]
           f_b_pos := by
             have hsum : 1 - (sumPowRoot m k) ^ k - (sumPowRoot m k) ^ m = 0 := by
               linarith [sumPowRoot_eq_zero hm hk]
             rw [hsum, mul_zero, sub_zero]; exact mul_pos hc (pow_pos hb.1 _)
           pos_above := fun r hr ↦ by
             have hprod := improvedBohr_pos_above_aux hm hk hr
             have hpos := mul_pos hc (pow_pos (hb.1.trans_le hr.1) (2 * k))
             linarith }

private lemma improvedBohrRadius_data {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsMonoRootOn (improvedBohrEq m k) (sumPowRoot m k) :=
  improvedBohrGen_data two_pos hm hk

/-- For `1 ≤ m` and `1 ≤ k`, `improvedBohrRadius m k` lies in `(0, 1)`. -/
theorem improvedBohrRadius_mem_Ioo {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrRadius m k ∈ Set.Ioo (0 : ℝ) 1 := (improvedBohrRadius_data hm hk).mem_Ioo_one
/-- For `1 ≤ m` and `1 ≤ k`, `improvedBohrRadius m k < sumPowRoot m k`. -/
theorem improvedBohrRadius_lt_sumPowRoot {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrRadius m k < sumPowRoot m k := (improvedBohrRadius_data hm hk).sInf_prop.1.2
/-- For `1 ≤ m` and `1 ≤ k`, `improvedBohrEq m k (improvedBohrRadius m k) = 0`. -/
theorem improvedBohrEq_improvedBohrRadius {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrEq m k (improvedBohrRadius m k) = 0 := (improvedBohrRadius_data hm hk).sInf_prop.2.1
/-- Unique root in `(0, 1)` of `improvedBohrEq m k r = 0`. -/
theorem existsUnique_improvedBohrRadius {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ improvedBohrEq m k r = 0 :=
  (improvedBohrRadius_data hm hk).existsUnique_Ioo_one
/-- `improvedBohrRadius m k` is the smallest root in `(0, 1)` of `improvedBohrEq m k r = 0`. -/
theorem isLeast_improvedBohrRadius {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ improvedBohrEq m k r = 0} (improvedBohrRadius m k) :=
  (improvedBohrRadius_data hm hk).isLeast
/-- For `0 ≤ r < improvedBohrRadius m k`, `improvedBohrEq m k r < 0`. -/
theorem improvedBohrEq_lt_zero_of_lt {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr₀ : 0 ≤ r) (hr : r < improvedBohrRadius m k) : improvedBohrEq m k r < 0 :=
  (improvedBohrRadius_data hm hk).lt_zero hr₀ hr
/-- On `[0, improvedBohrRadius m k]`, `improvedBohrEq m k r ≤ 0`. -/
theorem improvedBohrEq_nonpos_of_le {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r ∈ Set.Icc 0 (improvedBohrRadius m k)) : improvedBohrEq m k r ≤ 0 :=
  (improvedBohrRadius_data hm hk).le_zero hr
/-- On `(improvedBohrRadius m k, 1)`, `0 < improvedBohrEq m k r`. -/
theorem improvedBohrEq_pos_of_gt {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r ∈ Set.Ioo (improvedBohrRadius m k) 1) : 0 < improvedBohrEq m k r :=
  (improvedBohrRadius_data hm hk).pos_of_gt hr

/-- Defining function `r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m)` for `R_{5,m,k}`. -/
noncomputable def improvedBohrSqEq (m k : ℕ) (r : ℝ) : ℝ :=
  r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m)
theorem improvedBohrSqEq_def (m k : ℕ) (r : ℝ) :
    improvedBohrSqEq m k r = r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m) := rfl
@[simp]
theorem improvedBohrSqEq_zero {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrSqEq m k 0 = -1 := by
  simp [improvedBohrSqEq, zero_pow (by omega : 2 * k ≠ 0), zero_pow (by omega : 2 * m ≠ 0),
    zero_pow (by omega : k ≠ 0), zero_pow (by omega : m ≠ 0)]
/-- Sharp squared improved Bohr radius `R_{5,m,k} ∈ (0, 1)` solving `improvedBohrSqEq m k r = 0`. -/
noncomputable def improvedBohrSqRadius (m k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ improvedBohrSqEq m k r = 0}
theorem improvedBohrSqRadius_def (m k : ℕ) :
    improvedBohrSqRadius m k = sInf {r : ℝ | 0 < r ∧ r < 1 ∧ improvedBohrSqEq m k r = 0} := rfl

private lemma improvedBohrSqRadius_data {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsMonoRootOn (improvedBohrSqEq m k) (sumPowRoot m k) := by
  have hfun : improvedBohrSqEq m k =
      fun r : ℝ ↦ 1 * r ^ (2 * k) - (1 - r ^ (2 * m)) * (1 - r ^ k - r ^ m) := by
    ext r; rw [improvedBohrSqEq, one_mul]
  rw [hfun]; exact improvedBohrGen_data one_pos hm hk
/-- For `1 ≤ m` and `1 ≤ k`, `improvedBohrSqRadius m k` lies in `(0, 1)`. -/
theorem improvedBohrSqRadius_mem_Ioo {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrSqRadius m k ∈ Set.Ioo (0 : ℝ) 1 := (improvedBohrSqRadius_data hm hk).mem_Ioo_one
/-- For `1 ≤ m` and `1 ≤ k`, `improvedBohrSqRadius m k < sumPowRoot m k`. -/
theorem improvedBohrSqRadius_lt_sumPowRoot {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrSqRadius m k < sumPowRoot m k := (improvedBohrSqRadius_data hm hk).sInf_prop.1.2
/-- For `1 ≤ m` and `1 ≤ k`, `improvedBohrSqEq m k (improvedBohrSqRadius m k) = 0`. -/
theorem improvedBohrSqEq_improvedBohrSqRadius {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrSqEq m k (improvedBohrSqRadius m k) = 0 :=
  (improvedBohrSqRadius_data hm hk).sInf_prop.2.1
/-- For `1 ≤ m` and `1 ≤ k`, `improvedBohrRadius m k < improvedBohrSqRadius m k`. -/
theorem improvedBohrRadius_lt_improvedBohrSqRadius {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedBohrRadius m k < improvedBohrSqRadius m k := by
  have hR5 := improvedBohrSqRadius_mem_Ioo hm hk
  have h5 := improvedBohrSqEq_improvedBohrSqRadius hm hk
  have h3_pos : 0 < improvedBohrEq m k (improvedBohrSqRadius m k) := by
    have hpow := pow_pos hR5.1 (2 * k)
    rw [improvedBohrEq_def]; rw [improvedBohrSqEq_def] at h5; linarith
  by_contra hle; rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hlt
  · rw [heq, improvedBohrEq_improvedBohrRadius hm hk] at h3_pos; exact h3_pos.false
  · linarith [improvedBohrEq_lt_zero_of_lt hm hk hR5.1.le hlt]
/-- Unique root in `(0, 1)` of `improvedBohrSqEq m k r = 0`. -/
theorem existsUnique_improvedBohrSqRadius {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ improvedBohrSqEq m k r = 0 :=
  (improvedBohrSqRadius_data hm hk).existsUnique_Ioo_one
/-- `improvedBohrSqRadius m k` is the smallest root in `(0, 1)` of `improvedBohrSqEq m k r = 0`. -/
theorem isLeast_improvedBohrSqRadius {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ improvedBohrSqEq m k r = 0} (improvedBohrSqRadius m k) :=
  (improvedBohrSqRadius_data hm hk).isLeast
/-- For `0 ≤ r < improvedBohrSqRadius m k`, `improvedBohrSqEq m k r < 0`. -/
theorem improvedBohrSqEq_lt_zero_of_lt {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr₀ : 0 ≤ r) (hr : r < improvedBohrSqRadius m k) : improvedBohrSqEq m k r < 0 :=
  (improvedBohrSqRadius_data hm hk).lt_zero hr₀ hr
/-- On `[0, improvedBohrSqRadius m k]`, `improvedBohrSqEq m k r ≤ 0`. -/
theorem improvedBohrSqEq_nonpos_of_le {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r ∈ Set.Icc 0 (improvedBohrSqRadius m k)) : improvedBohrSqEq m k r ≤ 0 :=
  (improvedBohrSqRadius_data hm hk).le_zero hr
/-- On `(improvedBohrSqRadius m k, 1)`, `0 < improvedBohrSqEq m k r`. -/
theorem improvedBohrSqEq_pos_of_gt {m k : ℕ} {r : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hr : r ∈ Set.Ioo (improvedBohrSqRadius m k) 1) : 0 < improvedBohrSqEq m k r :=
  (improvedBohrSqRadius_data hm hk).pos_of_gt hr

/-! ### 7. `improvedRogosinskiRadius` -/
/-- Singularity-free Rogosinski weight sum
`∑ n ∈ Finset.Icc 1 N, r ^ (k * n) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)))`. -/
noncomputable def improvedRogosinskiSum (N m k : ℕ) (r : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, r ^ (k * n) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)))
theorem improvedRogosinskiSum_def (N m k : ℕ) (r : ℝ) :
    improvedRogosinskiSum N m k r =
      ∑ n ∈ Finset.Icc 1 N, r ^ (k * n) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m))) := rfl
/-- Literal defining function for `R_{4,m,k}`:
`(2 * r ^ k * (1 - r ^ m) ^ N - 2 * r ^ (k * (N + 1))) /
((1 - r ^ m) ^ (N - 1) * (1 - r ^ k - r ^ m) * (1 + r ^ m)) - (1 - r ^ m)`. -/
noncomputable def improvedRogosinskiEq (N m k : ℕ) (r : ℝ) : ℝ :=
  (2 * r ^ k * (1 - r ^ m) ^ N - 2 * r ^ (k * (N + 1))) /
      ((1 - r ^ m) ^ (N - 1) * (1 - r ^ k - r ^ m) * (1 + r ^ m)) -
    (1 - r ^ m)
theorem improvedRogosinskiEq_def (N m k : ℕ) (r : ℝ) :
    improvedRogosinskiEq N m k r =
      (2 * r ^ k * (1 - r ^ m) ^ N - 2 * r ^ (k * (N + 1))) /
          ((1 - r ^ m) ^ (N - 1) * (1 - r ^ k - r ^ m) * (1 + r ^ m)) -
        (1 - r ^ m) := rfl
@[simp]
theorem improvedRogosinskiSum_zero {N m k : ℕ} (hk : 1 ≤ k) :
    improvedRogosinskiSum N m k 0 = 0 := by
  rw [improvedRogosinskiSum_def]
  exact Finset.sum_eq_zero fun n hn ↦ by
    have hn1 := (Finset.mem_Icc.mp hn).1
    rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), zero_div]
@[simp]
theorem improvedRogosinskiEq_zero {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedRogosinskiEq N m k 0 = -1 := by
  have hk0 : k ≠ 0 := by omega
  have hm0 : m ≠ 0 := by omega
  have hkN := Nat.mul_ne_zero hk0 (Nat.succ_ne_zero N)
  simp [improvedRogosinskiEq, zero_pow hk0, zero_pow hm0, zero_pow hkN]

private lemma finset_Icc_one_eq_map_range (N : ℕ) :
    Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨h1, hN⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨i, hi, heq⟩ ↦ by omega⟩

private lemma improvedRogosinskiSum_eq_geom {N m k : ℕ} {r : ℝ}
    (hm : 1 ≤ m) (hr : r ∈ Set.Ico (0 : ℝ) 1) (hsep : 1 - r ^ k - r ^ m ≠ 0) :
    improvedRogosinskiSum N m k r =
      (r ^ k * (1 - r ^ m) ^ N - r ^ (k * (N + 1))) /
        ((1 - r ^ m) ^ N * (1 + r ^ m) * (1 - r ^ k - r ^ m)) := by
  have hr_m := sub_pos.mpr (pow_lt_one_of_mem_Ico hm hr)
  have h1pm : 0 < 1 + r ^ m := by have := pow_nonneg hr.1 m; linarith
  have hq_ne1 : r ^ k / (1 - r ^ m) ≠ 1 := fun heq ↦
    hsep (by linarith [(div_eq_one_iff_eq hr_m.ne').mp heq])
  have h1mm2 : 1 - r ^ (2 * m) = (1 - r ^ m) * (1 + r ^ m) := by
    have : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [this]; ring
  have hsum_shift : improvedRogosinskiSum N m k r =
      (r ^ k / ((1 - r ^ m) * (1 + r ^ m))) *
        ∑ i ∈ Finset.range N, (r ^ k / (1 - r ^ m)) ^ i := by
    rw [improvedRogosinskiSum_def, finset_Icc_one_eq_map_range, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one, div_pow, h1mm2]
    have hpow_k : r ^ (k * i.succ) = r ^ k * (r ^ k) ^ i := by
      calc r ^ (k * i.succ) = r ^ (k * i + k) := by rw [Nat.succ_eq_add_one, mul_add, mul_one]
        _ = r ^ (k * i) * r ^ k := pow_add r (k * i) k
        _ = r ^ k * (r ^ k) ^ i := by rw [pow_mul, mul_comm]
    have := mul_ne_zero hr_m.ne' h1pm.ne'; have := pow_ne_zero i hr_m.ne'
    rw [hpow_k]; field_simp
  rw [hsum_shift, geom_sum_eq hq_ne1]
  have hq_sub : r ^ k / (1 - r ^ m) - 1 = -(1 - r ^ k - r ^ m) / (1 - r ^ m) := by
    field_simp [hr_m.ne']; ring
  have hpowk : (r ^ k) ^ N * r ^ k = r ^ (k * (N + 1)) := by
    rw [mul_add, mul_one, pow_add, pow_mul, mul_comm]
  rw [hq_sub, div_pow]; have hpow_ne := pow_ne_zero N hr_m.ne'
  field_simp [hr_m.ne', h1pm.ne', hsep, hpow_ne]; rw [← hpowk]; ring
/-- Bridge identity between `improvedRogosinskiEq` and `improvedRogosinskiSum` away from
`1 - r ^ k - r ^ m = 0`. -/
theorem improvedRogosinskiEq_eq_mul_sum {N m k : ℕ} {r : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) (hsep : 1 - r ^ k - r ^ m ≠ 0) :
    improvedRogosinskiEq N m k r = (1 - r ^ m) * (2 * improvedRogosinskiSum N m k r - 1) := by
  rw [improvedRogosinskiSum_eq_geom hm hr hsep, improvedRogosinskiEq_def]
  have hr_m := sub_pos.mpr (pow_lt_one_of_mem_Ico hm hr)
  have h1pm : 0 < 1 + r ^ m := by have := pow_nonneg hr.1 m; linarith
  have hNpow : (1 - r ^ m) ^ N = (1 - r ^ m) ^ (N - 1) * (1 - r ^ m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
  have hNm1 := pow_ne_zero (N - 1) hr_m.ne'; have hN0 := pow_ne_zero N hr_m.ne'
  rw [hNpow]; field_simp [hr_m.ne', h1pm.ne', hsep, hNm1, hN0]
/-- At `r = sumPowRoot m k`, `improvedRogosinskiEq N m k r = -(1 - r ^ m) ≠ 0`. -/
theorem improvedRogosinskiEq_at_sumPowRoot {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedRogosinskiEq N m k (sumPowRoot m k) = -(1 - (sumPowRoot m k) ^ m) := by
  have hsum : 1 - (sumPowRoot m k) ^ k - (sumPowRoot m k) ^ m = 0 := by
    linarith [sumPowRoot_eq_zero hm hk]
  simp [improvedRogosinskiEq_def, hsum]
/-- At `r = sumPowRoot m k`, `improvedRogosinskiSum N m k r = N / (1 + r ^ m) > 1 / 2`. -/
theorem improvedRogosinskiSum_at_sumPowRoot {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedRogosinskiSum N m k (sumPowRoot m k) = (N : ℝ) / (1 + (sumPowRoot m k) ^ m) ∧
      1 / 2 < improvedRogosinskiSum N m k (sumPowRoot m k) := by
  set b := sumPowRoot m k; have hb := sumPowRoot_mem_Ioo hm hk
  have hb_eq : b ^ k = 1 - b ^ m := by linarith [sumPowRoot_eq_zero hm hk]
  have hb_m_lt := pow_lt_one_of_mem_Ico hm ⟨hb.1.le, hb.2⟩
  have hb_m_pos := pow_pos hb.1 m; have h1mm := (sub_pos.mpr hb_m_lt).ne'
  have h1mm2 : 1 - b ^ (2 * m) = (1 - b ^ m) * (1 + b ^ m) := by
    have : b ^ (2 * m) = (b ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    rw [this]; ring
  have hsum : improvedRogosinskiSum N m k b = (N : ℝ) / (1 + b ^ m) := by
    rw [improvedRogosinskiSum_def]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        b ^ (k * n) / ((1 - b ^ m) ^ (n - 1) * (1 - b ^ (2 * m))) = 1 / (1 + b ^ m) := by
      intro n hn; have hn1 := (Finset.mem_Icc.mp hn).1
      rw [pow_mul, hb_eq, h1mm2]
      have hpow : (1 - b ^ m) ^ n = (1 - b ^ m) ^ (n - 1) * (1 - b ^ m) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ]
      rw [hpow]; have hne1 := pow_ne_zero (n - 1) h1mm; have hne2 : 1 + b ^ m ≠ 0 := by linarith
      have hnum : (1 - b ^ m) ^ (n - 1) * (1 - b ^ m) /
          ((1 - b ^ m) ^ (n - 1) * ((1 - b ^ m) * (1 + b ^ m))) = 1 / (1 + b ^ m) := by
        rw [div_eq_div_iff (mul_ne_zero hne1 (mul_ne_zero h1mm hne2)) hne2]; ring
      exact hnum
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]; ring
  refine ⟨hsum, ?_⟩
  rw [hsum, lt_div_iff₀ (by linarith)]; have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN; nlinarith
/-- `improvedRogosinskiSum N m k` is strictly monotone on `[0, 1)`. -/
theorem strictMonoOn_improvedRogosinskiSum {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    StrictMonoOn (improvedRogosinskiSum N m k) (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt; rw [improvedRogosinskiSum_def, improvedRogosinskiSum_def]
  have hNmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  refine Finset.sum_lt_sum (fun n hn ↦ ?_) ⟨1, hNmem, ?_⟩
  · have hn1 := (Finset.mem_Icc.mp hn).1; have hkn : 1 ≤ k * n := Nat.mul_pos hk hn1
    have hu1 := pow_nonneg hr₁.1 (k * n); have hu12 := strictMonoOn_pow_pos hkn hr₁.1 hr₂.1 hlt
    have hv1 : 0 < (1 - r₁ ^ m) ^ (n - 1) * (1 - r₁ ^ (2 * m)) :=
      mul_pos (pow_pos (sub_pos.mpr (pow_lt_one_of_mem_Ico hm hr₁)) _)
        (sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) hr₁))
    have hv2 : 0 < (1 - r₂ ^ m) ^ (n - 1) * (1 - r₂ ^ (2 * m)) :=
      mul_pos (pow_pos (sub_pos.mpr (pow_lt_one_of_mem_Ico hm hr₂)) _)
        (sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) hr₂))
    have hv21 : (1 - r₂ ^ m) ^ (n - 1) * (1 - r₂ ^ (2 * m)) ≤
        (1 - r₁ ^ m) ^ (n - 1) * (1 - r₁ ^ (2 * m)) := by
      have hm1 : 1 - r₂ ^ m ≤ 1 - r₁ ^ m := by
        linarith [(strictMonoOn_pow_pos hm).monotoneOn hr₁.1 hr₂.1 hlt.le]
      have hm2 : 1 - r₂ ^ (2 * m) ≤ 1 - r₁ ^ (2 * m) := by
        linarith [(strictMonoOn_pow_pos (by omega : 1 ≤ 2 * m)).monotoneOn hr₁.1 hr₂.1 hlt.le]
      exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr (pow_lt_one_of_mem_Ico hm hr₂).le) hm1 _)
        hm2 (sub_nonneg.mpr (pow_lt_one_of_mem_Ico (by omega) hr₂).le)
        (pow_nonneg (sub_nonneg.mpr (pow_lt_one_of_mem_Ico hm hr₁).le) _)
    rw [div_le_div_iff₀ hv1 hv2]; nlinarith
  · simp only [Nat.mul_one, Nat.sub_self, pow_zero, one_mul]
    exact strictMonoOn_nonneg_div_pos (u := fun r ↦ r ^ k) (v := fun r ↦ 1 - r ^ (2 * m))
      (s := Set.Ico 0 1) (fun r hr ↦ pow_nonneg hr.1 k)
      ((strictMonoOn_pow_pos hk).mono fun _ hr ↦ hr.1)
      (fun r hr ↦ sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) hr))
      (fun a ha c hc hac ↦ by
        linarith [(strictMonoOn_pow_pos (by omega : 1 ≤ 2 * m)).monotoneOn ha.1 hc.1 hac])
      hr₁ hr₂ hlt
/-- Sharp improved Rogosinski radius `R_{4,m,k} ∈ (0, 1)` solving
`improvedRogosinskiSum N m k r = 1 / 2` (and `improvedRogosinskiEq N m k r = 0`). -/
noncomputable def improvedRogosinskiRadius (N m k : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ improvedRogosinskiSum N m k r - 1 / 2 = 0}
theorem improvedRogosinskiRadius_def (N m k : ℕ) :
    improvedRogosinskiRadius N m k =
      sInf {r : ℝ | 0 < r ∧ r < 1 ∧ improvedRogosinskiSum N m k r - 1 / 2 = 0} := rfl

private lemma continuousOn_improvedRogosinskiSum {N m k : ℕ} (hm : 1 ≤ m) :
    ContinuousOn (improvedRogosinskiSum N m k) (Set.Ico 0 1) := by
  rw [show improvedRogosinskiSum N m k = fun r ↦
      ∑ n ∈ Finset.Icc 1 N, r ^ (k * n) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m))) by rfl]
  refine continuousOn_finsetSum _ fun n _ ↦ ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro r hr
  exact (mul_pos (pow_pos (sub_pos.mpr (pow_lt_one_of_mem_Ico hm hr)) _)
    (sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) hr))).ne'

private lemma improvedRogosinskiRadius_data {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsMonoRootOn (fun r ↦ improvedRogosinskiSum N m k r - 1 / 2) (sumPowRoot m k) := by
  have hb := sumPowRoot_mem_Ioo hm hk
  have hsub : Set.Icc 0 (sumPowRoot m k) ⊆ Set.Ico 0 1 := fun _ hr ↦ ⟨hr.1, hr.2.trans_lt hb.2⟩
  have hmono := strictMonoOn_improvedRogosinskiSum (N := N) (m := m) (k := k) hN hm hk
  refine { hb_pos := hb.1, hb_le_one := hb.2.le
           cont := ((continuousOn_improvedRogosinskiSum hm).mono hsub).sub continuousOn_const
           mono := fun _ ha _ hc hac ↦ by linarith [hmono (hsub ha) (hsub hc) hac]
           f_zero_lt := by rw [improvedRogosinskiSum_zero hk]; norm_num
           f_b_pos := by linarith [(improvedRogosinskiSum_at_sumPowRoot (N := N) hN hm hk).2]
           pos_above := fun r hr ↦ by
             have hle := hmono.monotoneOn ⟨hb.1.le, hb.2⟩ ⟨hb.1.le.trans hr.1, hr.2⟩ hr.1
             linarith [(improvedRogosinskiSum_at_sumPowRoot (N := N) hN hm hk).2] }
/-- For `1 ≤ N`, `1 ≤ m`, `1 ≤ k`, `improvedRogosinskiRadius N m k` lies in `(0, 1)`. -/
theorem improvedRogosinskiRadius_mem_Ioo {N m k : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedRogosinskiRadius N m k ∈ Set.Ioo (0 : ℝ) 1 :=
  (improvedRogosinskiRadius_data hN hm hk).mem_Ioo_one
/-- For `1 ≤ N`, `1 ≤ m`, `1 ≤ k`, `improvedRogosinskiRadius N m k < sumPowRoot m k`. -/
theorem improvedRogosinskiRadius_lt_sumPowRoot {N m k : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedRogosinskiRadius N m k < sumPowRoot m k :=
  (improvedRogosinskiRadius_data hN hm hk).sInf_prop.1.2
/-- `improvedRogosinskiSum N m k (improvedRogosinskiRadius N m k) = 1 / 2`. -/
theorem improvedRogosinskiSum_improvedRogosinskiRadius {N m k : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedRogosinskiSum N m k (improvedRogosinskiRadius N m k) = 1 / 2 :=
  sub_eq_zero.mp (improvedRogosinskiRadius_data hN hm hk).sInf_prop.2.1
/-- `improvedRogosinskiEq N m k (improvedRogosinskiRadius N m k) = 0`. -/
theorem improvedRogosinskiEq_improvedRogosinskiRadius {N m k : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    improvedRogosinskiEq N m k (improvedRogosinskiRadius N m k) = 0 := by
  have hR := improvedRogosinskiRadius_mem_Ioo hN hm hk
  have hR_lt := improvedRogosinskiRadius_lt_sumPowRoot hN hm hk
  have hsep : 1 - (improvedRogosinskiRadius N m k) ^ k - (improvedRogosinskiRadius N m k) ^ m ≠ 0 :=
    ((one_sub_pow_sub_pow_pos_iff hm hk ⟨hR.1.le, hR.2⟩).mpr hR_lt).ne'
  rw [improvedRogosinskiEq_eq_mul_sum hN hm ⟨hR.1.le, hR.2⟩ hsep,
    improvedRogosinskiSum_improvedRogosinskiRadius hN hm hk]; ring
/-- Unique root in `(0, 1)` of `improvedRogosinskiEq N m k r = 0`. -/
theorem existsUnique_improvedRogosinskiRadius {N m k : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ improvedRogosinskiEq N m k r = 0 := by
  refine ⟨improvedRogosinskiRadius N m k,
    ⟨improvedRogosinskiRadius_mem_Ioo hN hm hk,
      improvedRogosinskiEq_improvedRogosinskiRadius hN hm hk⟩, fun r ⟨hr, h0⟩ ↦ ?_⟩
  have hsep : 1 - r ^ k - r ^ m ≠ 0 := by
    intro heq
    have heq_b : r = sumPowRoot m k := (existsUnique_sumPowRoot hm hk).unique ⟨hr, by linarith⟩
      ⟨sumPowRoot_mem_Ioo hm hk, sumPowRoot_eq_zero hm hk⟩
    subst heq_b; rw [improvedRogosinskiEq_at_sumPowRoot hm hk] at h0
    have hm_lt := pow_lt_one_of_mem_Ico hm ⟨hr.1.le, hr.2⟩; linarith
  rw [improvedRogosinskiEq_eq_mul_sum hN hm ⟨hr.1.le, hr.2⟩ hsep] at h0
  have h1mm := (sub_pos.mpr (pow_lt_one_of_mem_Ico hm ⟨hr.1.le, hr.2⟩)).ne'
  have hsum : improvedRogosinskiSum N m k r - 1 / 2 = 0 := by
    have hmul := (mul_eq_zero.mp h0).resolve_left h1mm; linarith
  exact (improvedRogosinskiRadius_data hN hm hk).existsUnique_Ioo_one.unique ⟨hr, hsum⟩
    ⟨improvedRogosinskiRadius_mem_Ioo hN hm hk,
      (improvedRogosinskiRadius_data hN hm hk).sInf_prop.2.1⟩
/-- `improvedRogosinskiRadius N m k` is the smallest root in `(0, 1)` of
`improvedRogosinskiEq N m k r = 0`. -/
theorem isLeast_improvedRogosinskiRadius {N m k : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    IsLeast {r : ℝ | 0 < r ∧ r < 1 ∧ improvedRogosinskiEq N m k r = 0}
      (improvedRogosinskiRadius N m k) :=
  ⟨⟨(improvedRogosinskiRadius_mem_Ioo hN hm hk).1, (improvedRogosinskiRadius_mem_Ioo hN hm hk).2,
      improvedRogosinskiEq_improvedRogosinskiRadius hN hm hk⟩,
    fun _ ⟨hr0, hr1, h0⟩ ↦ le_of_eq ((existsUnique_improvedRogosinskiRadius hN hm hk).unique
      ⟨improvedRogosinskiRadius_mem_Ioo hN hm hk,
        improvedRogosinskiEq_improvedRogosinskiRadius hN hm hk⟩ ⟨⟨hr0, hr1⟩, h0⟩)⟩
/-- On `[0, improvedRogosinskiRadius N m k]`, `improvedRogosinskiSum N m k r ≤ 1 / 2`. -/
theorem improvedRogosinskiSum_le_one_half_of_le {N m k : ℕ} {r : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : r ∈ Set.Icc 0 (improvedRogosinskiRadius N m k)) :
    improvedRogosinskiSum N m k r ≤ 1 / 2 :=
  sub_nonpos.mp ((improvedRogosinskiRadius_data hN hm hk).le_zero hr)
/-- On `(improvedRogosinskiRadius N m k, 1)`, `1 / 2 < improvedRogosinskiSum N m k r`. -/
theorem one_half_lt_improvedRogosinskiSum_of_gt {N m k : ℕ} {r : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : r ∈ Set.Ioo (improvedRogosinskiRadius N m k) 1) :
    1 / 2 < improvedRogosinskiSum N m k r :=
  sub_pos.mp ((improvedRogosinskiRadius_data hN hm hk).pos_of_gt hr)
/-- On `(improvedRogosinskiRadius N m k, 1) \ {sumPowRoot m k}`,
`0 < improvedRogosinskiEq N m k r`. -/
theorem improvedRogosinskiEq_pos_of_gt {N m k : ℕ} {r : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : r ∈ Set.Ioo (improvedRogosinskiRadius N m k) 1)
    (hne : r ≠ sumPowRoot m k) : 0 < improvedRogosinskiEq N m k r := by
  have hr0 := (improvedRogosinskiRadius_mem_Ioo hN hm hk).1.le.trans hr.1.le
  have hr_pos := (improvedRogosinskiRadius_mem_Ioo hN hm hk).1.trans hr.1
  have hsep : 1 - r ^ k - r ^ m ≠ 0 := fun h ↦ hne <|
    (existsUnique_sumPowRoot hm hk).unique ⟨⟨hr_pos, hr.2⟩, by linarith⟩
      ⟨sumPowRoot_mem_Ioo hm hk, sumPowRoot_eq_zero hm hk⟩
  rw [improvedRogosinskiEq_eq_mul_sum hN hm ⟨hr0, hr.2⟩ hsep]
  have h1mm := sub_pos.mpr (pow_lt_one_of_mem_Ico hm ⟨hr0, hr.2⟩)
  have hlt := one_half_lt_improvedRogosinskiSum_of_gt hN hm hk hr; exact mul_pos h1mm (by linarith)

/-! ### 8. Remark 3.5 asymptotics (`bohrRogosinskiCoeffRadius`) and errata disproofs -/
/-- Exact asymptotic limit `bohrRogosinskiCoeffRadius N` of `improvedRogosinskiRadius N m 1` as
`m → ∞`: unique root in `(0, 1)` of `∑ n ∈ Finset.Icc 1 N, r ^ n = 1 / 2`. -/
noncomputable def bohrRogosinskiCoeffRadius (N : ℕ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ r < 1 ∧ (∑ n ∈ Finset.Icc 1 N, r ^ n) - 1 / 2 = 0}
theorem bohrRogosinskiCoeffRadius_def (N : ℕ) :
    bohrRogosinskiCoeffRadius N =
      sInf {r : ℝ | 0 < r ∧ r < 1 ∧ (∑ n ∈ Finset.Icc 1 N, r ^ n) - 1 / 2 = 0} := rfl

private lemma coeffSum_eq_poly {N : ℕ} {r : ℝ} (hr : r ≠ 1) :
    (∑ n ∈ Finset.Icc 1 N, r ^ n) - 1 / 2 = (3 * r - 2 * r ^ (N + 1) - 1) / (2 * (1 - r)) := by
  have hmul : ∑ n ∈ Finset.Icc 1 N, r ^ n = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [finset_Icc_one_eq_map_range, Finset.sum_map, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, pow_succ']
  rw [hmul, geom_sum_eq hr]
  have h1mr := sub_ne_zero.mpr hr.symm; have hrm1 := sub_ne_zero.mpr hr
  field_simp [h1mr, hrm1]; rw [pow_succ']; ring

private lemma bohrRogosinskiCoeffRadius_data {N : ℕ} (hN : 1 ≤ N) :
    IsMonoRootOn (fun r : ℝ ↦ (∑ n ∈ Finset.Icc 1 N, r ^ n) - 1 / 2) (3 / 4 : ℝ) := by
  refine { hb_pos := by norm_num, hb_le_one := by norm_num
           cont := (continuous_finsetSum _ fun _ _ ↦ by fun_prop).continuousOn.sub
             continuousOn_const
           mono := fun a ha _ _ hac ↦ by
             have hNmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
             have hsum := Finset.sum_lt_sum (f := fun n ↦ a ^ n)
               (fun n _ ↦ pow_le_pow_left₀ ha.1 hac.le n) ⟨1, hNmem, by simpa using hac⟩
             linarith
           f_zero_lt := by
             have : ∑ n ∈ Finset.Icc 1 N, (0 : ℝ) ^ n = 0 := Finset.sum_eq_zero fun n hn ↦
               zero_pow (by have := (Finset.mem_Icc.mp hn).1; omega)
             rw [this]; norm_num
           f_b_pos := by
             have hNmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
             have hle := Finset.single_le_sum (f := fun n ↦ (3 / 4 : ℝ) ^ n)
               (fun _ _ ↦ by positivity) hNmem
             norm_num at hle ⊢; linarith
           pos_above := fun r hr ↦ by
             have hr0 : 0 ≤ r := by linarith [hr.1]
             have hNmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
             have hle := Finset.single_le_sum (f := fun n ↦ r ^ n) (fun _ _ ↦ pow_nonneg hr0 _)
               hNmem
             simp only [pow_one] at hle; linarith [hr.1] }
/-- For `1 ≤ N`, `bohrRogosinskiCoeffRadius N` lies in `(0, 1)`. -/
theorem bohrRogosinskiCoeffRadius_mem_Ioo {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiCoeffRadius N ∈ Set.Ioo (0 : ℝ) 1 :=
  (bohrRogosinskiCoeffRadius_data hN).mem_Ioo_one
/-- For `1 ≤ N`, `∑ n ∈ Finset.Icc 1 N, (bohrRogosinskiCoeffRadius N) ^ n = 1 / 2`. -/
theorem coeffSum_bohrRogosinskiCoeffRadius {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (bohrRogosinskiCoeffRadius N) ^ n = 1 / 2 :=
  sub_eq_zero.mp (bohrRogosinskiCoeffRadius_data hN).sInf_prop.2.1
/-- For `1 ≤ N`, `3 * r - 2 * r ^ (N + 1) - 1 = 0` at `r = bohrRogosinskiCoeffRadius N`. -/
theorem bohrRogosinskiCoeffRadius_poly_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    3 * bohrRogosinskiCoeffRadius N - 2 * (bohrRogosinskiCoeffRadius N) ^ (N + 1) - 1 = 0 := by
  have hR := bohrRogosinskiCoeffRadius_mem_Ioo hN
  have hid := coeffSum_eq_poly (N := N) hR.2.ne
  rw [coeffSum_bohrRogosinskiCoeffRadius hN, sub_self] at hid
  have hden : 2 * (1 - bohrRogosinskiCoeffRadius N) ≠ 0 := by linarith [hR.2]
  exact (div_eq_zero_iff.mp hid.symm).resolve_right hden
/-- Unique root in `(0, 1)` of `∑ n ∈ Finset.Icc 1 N, r ^ n = 1 / 2`. -/
theorem existsUnique_bohrRogosinskiCoeffRadius {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ ∑ n ∈ Finset.Icc 1 N, r ^ n = 1 / 2 :=
  ⟨bohrRogosinskiCoeffRadius N,
    ⟨bohrRogosinskiCoeffRadius_mem_Ioo hN, coeffSum_bohrRogosinskiCoeffRadius hN⟩,
    fun _ ⟨hr, hs⟩ ↦ (bohrRogosinskiCoeffRadius_data hN).existsUnique_Ioo_one.unique
      ⟨hr, by linarith⟩
      ⟨bohrRogosinskiCoeffRadius_mem_Ioo hN, (bohrRogosinskiCoeffRadius_data hN).sInf_prop.2.1⟩⟩
@[simp]
theorem bohrRogosinskiCoeffRadius_one : bohrRogosinskiCoeffRadius 1 = 1 / 2 :=
  (bohrRogosinskiCoeffRadius_data le_rfl).eq_of_mem_Ioo_one (by norm_num) (by norm_num)
@[simp]
theorem bohrRogosinskiCoeffRadius_two : bohrRogosinskiCoeffRadius 2 = (Real.sqrt 3 - 1) / 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply (bohrRogosinskiCoeffRadius_data (by omega : 1 ≤ 2)).eq_of_mem_Ioo_one
  · exact ⟨by linarith, by linarith⟩
  · have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]; nlinarith
/-- For every `1 ≤ N`, `1 / 3 < bohrRogosinskiCoeffRadius N ≤ 1 / 2`. -/
theorem one_third_lt_bohrRogosinskiCoeffRadius_le_one_half {N : ℕ} (hN : 1 ≤ N) :
    (1 / 3 : ℝ) < bohrRogosinskiCoeffRadius N ∧ bohrRogosinskiCoeffRadius N ≤ 1 / 2 := by
  have hR := bohrRogosinskiCoeffRadius_mem_Ioo hN
  have hpoly := bohrRogosinskiCoeffRadius_poly_eq_zero hN
  have hpow_pos := pow_pos hR.1 (N + 1)
  have hNmem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hle := Finset.single_le_sum (f := fun n ↦ (bohrRogosinskiCoeffRadius N) ^ n)
    (fun _ _ ↦ pow_nonneg hR.1.le _) hNmem
  rw [coeffSum_bohrRogosinskiCoeffRadius hN, pow_one] at hle; exact ⟨by linarith, hle⟩
/-- For every `2 ≤ N`, `bohrRogosinskiCoeffRadius N ∈ Set.Ioo (1 / 3) (1 / 2)`. -/
theorem bohrRogosinskiCoeffRadius_mem_Ioo_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    bohrRogosinskiCoeffRadius N ∈ Set.Ioo (1 / 3 : ℝ) (1 / 2) := by
  have hbd := one_third_lt_bohrRogosinskiCoeffRadius_le_one_half (by omega : 1 ≤ N)
  refine ⟨hbd.1, lt_of_le_of_ne hbd.2 fun heq ↦ ?_⟩
  have hsum := coeffSum_bohrRogosinskiCoeffRadius (by omega : 1 ≤ N); rw [heq] at hsum
  have hIcc : Finset.Icc 1 N = {1} ∪ Finset.Icc 2 N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  have h1not : 1 ∉ Finset.Icc 2 N := by simp
  have h2mem : 2 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [hIcc, Finset.sum_union (Finset.disjoint_singleton_left.mpr h1not), Finset.sum_singleton]
    at hsum
  have hge := Finset.single_le_sum (f := fun n ↦ (1 / 2 : ℝ) ^ n) (fun _ _ ↦ by positivity) h2mem
  norm_num at hge; linarith

private lemma coeffSum_le_improvedRogosinskiSum {N m : ℕ} {r : ℝ} (hm : 1 ≤ m)
    (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ∑ n ∈ Finset.Icc 1 N, r ^ n ≤ improvedRogosinskiSum N m 1 r := by
  rw [improvedRogosinskiSum_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hr_m : 0 < 1 - r ^ m := sub_pos.mpr (pow_lt_one_of_mem_Ico hm hr)
  have hr_2m : 0 < 1 - r ^ (2 * m) := sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) hr)
  have hden_pos : 0 < (1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)) := mul_pos (pow_pos hr_m _) hr_2m
  have hden_le : (1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)) ≤ 1 := by
    have h1 : (1 - r ^ m) ^ (n - 1) ≤ 1 :=
      pow_le_one₀ hr_m.le (by have := pow_nonneg hr.1 m; linarith)
    have h2 : 1 - r ^ (2 * m) ≤ 1 := by have := pow_nonneg hr.1 (2 * m); linarith
    exact le_trans (mul_le_of_le_one_left hr_2m.le h1) h2
  rw [one_mul, le_div_iff₀ hden_pos]; exact mul_le_of_le_one_right (pow_nonneg hr.1 n) hden_le
/-- For `1 ≤ N` and `1 ≤ m`, `improvedRogosinskiRadius N m 1 ≤ bohrRogosinskiCoeffRadius N`. -/
theorem improvedRogosinskiRadius_le_bohrRogosinskiCoeffRadius {N m : ℕ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) :
    improvedRogosinskiRadius N m 1 ≤ bohrRogosinskiCoeffRadius N := by
  have hc := bohrRogosinskiCoeffRadius_mem_Ioo hN
  by_contra hlt; push Not at hlt
  have hlt' : bohrRogosinskiCoeffRadius N < improvedRogosinskiRadius N m 1 := hlt
  have h1 := coeffSum_le_improvedRogosinskiSum (N := N) (m := m) hm ⟨hc.1.le, hc.2⟩
  rw [coeffSum_bohrRogosinskiCoeffRadius hN] at h1
  have hmono := strictMonoOn_improvedRogosinskiSum (N := N) (m := m) (k := 1) hN hm le_rfl
    ⟨hc.1.le, hc.2⟩ ⟨(improvedRogosinskiRadius_mem_Ioo hN hm le_rfl).1.le,
      (improvedRogosinskiRadius_mem_Ioo hN hm le_rfl).2⟩ hlt'
  rw [improvedRogosinskiSum_improvedRogosinskiRadius hN hm le_rfl] at hmono
  linarith

private lemma tendsto_improvedRogosinskiSum_at_point {N : ℕ} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun m : ℕ ↦ improvedRogosinskiSum N m 1 r) Filter.atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, r ^ n)) := by
  unfold improvedRogosinskiSum; refine tendsto_finsetSum _ fun n _ ↦ ?_
  have hpow : Filter.Tendsto (fun m : ℕ ↦ r ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
  have hpow2 : Filter.Tendsto (fun m : ℕ ↦ r ^ (2 * m)) Filter.atTop (nhds 0) := by
    have : (fun m : ℕ ↦ r ^ (2 * m)) = (fun m : ℕ ↦ (r ^ 2) ^ m) := by
      ext m; rw [← pow_mul, mul_comm]
    rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) (by nlinarith [hr.1, hr.2])
  have hden : Filter.Tendsto (fun m : ℕ ↦ (1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m)))
      Filter.atTop (nhds ((1 - 0) ^ (n - 1) * (1 - 0))) :=
    ((tendsto_const_nhds.sub hpow).pow (n - 1)).mul (tendsto_const_nhds.sub hpow2)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ r ^ (1 * n) / ((1 - r ^ m) ^ (n - 1) * (1 - r ^ (2 * m))))
      Filter.atTop (nhds (r ^ (1 * n) / ((1 - 0) ^ (n - 1) * (1 - 0)))) :=
    Filter.Tendsto.div tendsto_const_nhds hden (by simp)
  simpa using hlim
/-- Sharp `m → ∞` limit of `improvedRogosinskiRadius N m 1`: for every `1 ≤ N`,
`improvedRogosinskiRadius N m 1 → bohrRogosinskiCoeffRadius N` as `m → ∞`. -/
theorem tendsto_improvedRogosinskiRadius_atTop_m {N : ℕ} (hN : 1 ≤ N) :
    Filter.Tendsto (fun m : ℕ ↦ improvedRogosinskiRadius N m 1) Filter.atTop
      (nhds (bohrRogosinskiCoeffRadius N)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; set c := bohrRogosinskiCoeffRadius N
  have hc := bohrRogosinskiCoeffRadius_mem_Ioo hN; set a := max (0 : ℝ) (c - ε / 2)
  have ha_lt : a < c := max_lt hc.1 (by linarith); have ha_nonneg : 0 ≤ a := le_max_left _ _
  have ha_lt1 : a < 1 := ha_lt.trans hc.2
  have hfa : ∑ n ∈ Finset.Icc 1 N, a ^ n < 1 / 2 :=
    sub_neg.mp ((bohrRogosinskiCoeffRadius_data hN).lt_zero ha_nonneg ha_lt)
  have hlim : Filter.Tendsto (fun m : ℕ ↦ improvedRogosinskiSum N m 1 a) Filter.atTop
      (nhds (∑ n ∈ Finset.Icc 1 N, a ^ n)) := by
    rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
    · rw [← ha0]
      have h0sum : ∑ n ∈ Finset.Icc 1 N, (0 : ℝ) ^ n = 0 :=
        Finset.sum_eq_zero fun n hn ↦ zero_pow (by have := (Finset.mem_Icc.mp hn).1; omega)
      rw [h0sum]
      exact tendsto_atTop_of_eventually_const (i₀ := 1) fun _ _ ↦ improvedRogosinskiSum_zero le_rfl
    · exact tendsto_improvedRogosinskiSum_at_point ⟨ha_pos, ha_lt1⟩
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hfa))
  refine ⟨max M 1, fun m hm ↦ ?_⟩
  have hm1 := le_trans (le_max_right M 1) hm; have hmM := le_trans (le_max_left M 1) hm
  have hsum_a := hM m hmM
  have ha_lt_R : a < improvedRogosinskiRadius N m 1 := by
    by_contra hle
    rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hgt
    · rw [← heq, improvedRogosinskiSum_improvedRogosinskiRadius hN hm1 le_rfl] at hsum_a
      exact lt_irrefl _ hsum_a
    · have h12 := one_half_lt_improvedRogosinskiSum_of_gt hN hm1 le_rfl ⟨hgt, ha_lt1⟩; linarith
  have hR_le := improvedRogosinskiRadius_le_bohrRogosinskiCoeffRadius hN hm1
  have hca : c - ε / 2 ≤ a := le_max_right _ _
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
/-- For `N = 1`, `improvedRogosinskiRadius 1 m 1 → 1 / 2` as `m → ∞`. -/
theorem tendsto_improvedRogosinskiRadius_one_atTop_m :
    Filter.Tendsto (fun m : ℕ ↦ improvedRogosinskiRadius 1 m 1) Filter.atTop (nhds (1 / 2)) := by
  simpa only [bohrRogosinskiCoeffRadius_one] using
    tendsto_improvedRogosinskiRadius_atTop_m (N := 1) le_rfl
/-- For every `2 ≤ N`, `improvedRogosinskiRadius N m 1` does not converge to `1 / 2` as
`m → ∞`. -/
theorem not_tendsto_improvedRogosinskiRadius_one_half_of_two_le {N : ℕ} (hN : 2 ≤ N) :
    ¬ Filter.Tendsto (fun m : ℕ ↦ improvedRogosinskiRadius N m 1) Filter.atTop (nhds (1 / 2)) := by
  intro hlim
  have heq := tendsto_nhds_unique (tendsto_improvedRogosinskiRadius_atTop_m (by omega : 1 ≤ N)) hlim
  linarith [(bohrRogosinskiCoeffRadius_mem_Ioo_of_two_le hN).2]
/-- As `N → ∞`, the critical radius `bohrRogosinskiCoeffRadius N` converges to the classical Bohr
radius `1 / 3`. -/
theorem tendsto_bohrRogosinskiCoeffRadius_atTop :
    Filter.Tendsto bohrRogosinskiCoeffRadius Filter.atTop (nhds (1 / 3)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpow : Filter.Tendsto (fun N : ℕ ↦ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (N + 1))
      Filter.atTop (nhds (2 / 3 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul _
  rw [mul_zero] at hpow
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 := le_trans (le_max_right N₀ 1) hN; have hNN₀ := le_trans (le_max_left N₀ 1) hN
  have hbd := one_third_lt_bohrRogosinskiCoeffRadius_le_one_half hN1
  have hpoly := bohrRogosinskiCoeffRadius_poly_eq_zero hN1
  have hpow_le : (bohrRogosinskiCoeffRadius N) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (N + 1) :=
    pow_le_pow_left₀ (by linarith [hbd.1]) hbd.2 (N + 1)
  have hdiff : bohrRogosinskiCoeffRadius N - 1 / 3 ≤ 2 / 3 * (1 / 2 : ℝ) ^ (N + 1) := by linarith
  have hlt := hN₀ N hNN₀; rw [Real.dist_eq, abs_lt]; constructor <;> linarith
private lemma improvedRogosinskiSum_le_geom_bound {N m : ℕ} {r₀ : ℝ}
    (hm : 1 ≤ m) (hr₀_ge0 : 0 ≤ r₀) (hr₀_lt1 : r₀ < 1) (hq_lt1 : r₀ / (1 - r₀ ^ m) < 1) :
    improvedRogosinskiSum N m 1 r₀ ≤ r₀ / ((1 - r₀ ^ (2 * m)) * (1 - r₀ / (1 - r₀ ^ m))) := by
  have hr₀_m_pos : 0 < 1 - r₀ ^ m := sub_pos.mpr (pow_lt_one_of_mem_Ico hm ⟨hr₀_ge0, hr₀_lt1⟩)
  have hr₀_2m_pos : 0 < 1 - r₀ ^ (2 * m) :=
    sub_pos.mpr (pow_lt_one_of_mem_Ico (by omega) ⟨hr₀_ge0, hr₀_lt1⟩)
  have hq_nonneg := div_nonneg hr₀_ge0 hr₀_m_pos.le
  have hrewrite : improvedRogosinskiSum N m 1 r₀ =
      (r₀ / (1 - r₀ ^ (2 * m))) * ∑ i ∈ Finset.range N, (r₀ / (1 - r₀ ^ m)) ^ i := by
    rw [improvedRogosinskiSum_def, finset_Icc_one_eq_map_range, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one, one_mul, Nat.add_sub_cancel,
      pow_succ', div_pow]
    have := hr₀_m_pos.ne'; have := hr₀_2m_pos.ne'; have := pow_ne_zero i hr₀_m_pos.ne'
    field_simp
  have hgeom : ∑ i ∈ Finset.range N, (r₀ / (1 - r₀ ^ m)) ^ i ≤ (1 - r₀ / (1 - r₀ ^ m))⁻¹ := by
    set q := r₀ / (1 - r₀ ^ m); rw [geom_sum_eq hq_lt1.ne]
    have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt1; have hpow_nonneg := pow_nonneg hq_nonneg N
    have hsub_neg : q - 1 ≠ 0 := by linarith
    have hid : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
      field_simp [hsub_neg, h1mq.ne']; ring
    rw [hid, inv_eq_one_div, div_le_div_iff_of_pos_right h1mq]; linarith
  have hprod_eq : r₀ / (1 - r₀ ^ (2 * m)) * (1 - r₀ / (1 - r₀ ^ m))⁻¹ =
      r₀ / ((1 - r₀ ^ (2 * m)) * (1 - r₀ / (1 - r₀ ^ m))) := by
    have : 1 - r₀ / (1 - r₀ ^ m) ≠ 0 := (sub_pos.mpr hq_lt1).ne'
    field_simp [hr₀_2m_pos.ne', this]
  calc improvedRogosinskiSum N m 1 r₀
      ≤ (r₀ / (1 - r₀ ^ (2 * m))) * (1 - r₀ / (1 - r₀ ^ m))⁻¹ := by
        rw [hrewrite]; exact mul_le_mul_of_nonneg_left hgeom (div_nonneg hr₀_ge0 hr₀_2m_pos.le)
    _ = r₀ / ((1 - r₀ ^ (2 * m)) * (1 - r₀ / (1 - r₀ ^ m))) := hprod_eq

/-- Joint asymptotic limit: `(N, m) ↦ improvedRogosinskiRadius N m 1` converges to `1 / 3`
along `Filter.atTop ×ˢ Filter.atTop`. -/
theorem tendsto_improvedRogosinskiRadius_prod_atTop :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ improvedRogosinskiRadius p.1 p.2 1)
      (Filter.atTop ×ˢ Filter.atTop) (nhds (1 / 3)) := by
  rw [Filter.prod_atTop_atTop_eq, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp tendsto_bohrRogosinskiCoeffRadius_atTop) (ε / 2)
    (by positivity)
  set r₀ := max (1 / 3 - ε / 2 : ℝ) 0; have hr₀_ge0 : 0 ≤ r₀ := le_max_right _ _
  have hr₀_lt : r₀ < 1 / 3 := max_lt (by linarith) (by norm_num)
  have hden_pos : 0 < 1 - r₀ := by linarith
  have hsum_r₀ : r₀ / (1 - r₀) < 1 / 2 := by rw [div_lt_iff₀ hden_pos]; linarith
  have hpowm : Filter.Tendsto (fun m : ℕ ↦ r₀ ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_ge0 (by linarith)
  have hpow2 : Filter.Tendsto (fun m : ℕ ↦ r₀ ^ (2 * m)) Filter.atTop (nhds 0) := by
    have : (fun m : ℕ ↦ r₀ ^ (2 * m)) = (fun m : ℕ ↦ (r₀ ^ 2) ^ m) := by
      ext m; rw [← pow_mul, mul_comm]
    rw [this]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r₀) (by nlinarith)
  have hdiv_lim : Filter.Tendsto
      (fun m : ℕ ↦ r₀ / ((1 - r₀ ^ (2 * m)) * (1 - r₀ / (1 - r₀ ^ m)))) Filter.atTop
      (nhds (r₀ / ((1 - 0) * (1 - r₀ / (1 - 0))))) :=
    Filter.Tendsto.div tendsto_const_nhds ((tendsto_const_nhds.sub hpow2).mul
      (tendsto_const_nhds.sub (Filter.Tendsto.div tendsto_const_nhds
        (tendsto_const_nhds.sub hpowm) (by norm_num)))) (by simp [hden_pos.ne'])
  have hdiv_lim' : Filter.Tendsto
      (fun m : ℕ ↦ r₀ / ((1 - r₀ ^ (2 * m)) * (1 - r₀ / (1 - r₀ ^ m)))) Filter.atTop
      (nhds (r₀ / (1 - r₀))) := by simpa using hdiv_lim
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (hdiv_lim'.eventually (gt_mem_nhds hsum_r₀))
  have hpow_m_small : Filter.Tendsto (fun m : ℕ ↦ r₀ / (1 - r₀ ^ m)) Filter.atTop (nhds r₀) := by
    have h : Filter.Tendsto (fun m : ℕ ↦ r₀ / (1 - r₀ ^ m)) Filter.atTop (nhds (r₀ / (1 - 0))) :=
      Filter.Tendsto.div tendsto_const_nhds (tendsto_const_nhds.sub hpowm) (by norm_num)
    simpa using h
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (hpow_m_small.eventually (gt_mem_nhds (by linarith : r₀ < 1 / 2)))
  refine ⟨(max N₀ 1, max (max M₀ M₁) 1), fun ⟨N, m⟩ hNm ↦ ?_⟩
  have hN1 := le_trans (le_max_right N₀ 1) hNm.1; have hNN₀ := le_trans (le_max_left N₀ 1) hNm.1
  have hm1 := le_trans (le_max_right (max M₀ M₁) 1) hNm.2
  have hmM₀ := le_trans (le_trans (le_max_left M₀ M₁) (le_max_left _ 1)) hNm.2
  have hmM₁ := le_trans (le_trans (le_max_right M₀ M₁) (le_max_left _ 1)) hNm.2
  have hR_le_c := improvedRogosinskiRadius_le_bohrRogosinskiCoeffRadius hN1 hm1
  have hc_dist := hN₀ N hNN₀; rw [Real.dist_eq, abs_lt] at hc_dist
  have hsum_bd : improvedRogosinskiSum N m 1 r₀ < 1 / 2 :=
    (improvedRogosinskiSum_le_geom_bound hm1 hr₀_ge0 (by linarith)
      (by linarith [hM₁ m hmM₁])).trans_lt (hM₀ m hmM₀)
  have hr₀_lt_R : r₀ < improvedRogosinskiRadius N m 1 := by
    by_contra hle; rcases eq_or_lt_of_le (le_of_not_gt hle) with heq | hgt
    · rw [← heq, improvedRogosinskiSum_improvedRogosinskiRadius hN1 hm1 le_rfl] at hsum_bd
      exact lt_irrefl _ hsum_bd
    · have h12 := one_half_lt_improvedRogosinskiSum_of_gt hN1 hm1 le_rfl ⟨hgt, by linarith⟩
      linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by have := le_max_left (1 / 3 - ε / 2 : ℝ) 0; linarith, by linarith⟩

end Papers.arxiv_2504_19133
