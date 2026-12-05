module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibshankar Dey, Sanjay Mehrotra, Anirudh
   Subramanyam, "On Solving Chance-Constrained Models with Gaussian Mixture Distribution",
   arXiv:2511.16960, https://arxiv.org/abs/2511.16960v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16960.PwlApprox

import PaperLib.Probability.GaussianTail.NormalCdfCurvature
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Inner Piecewise Linear Approximation `\underline{\Phi}`

This module formalizes the inner piecewise linear approximation `\underline{\Phi}` from
Section 3.2 of Dey, Mehrotra, and Subramanyam,
*On Solving Chance-Constrained Models with Gaussian Mixture Distribution* (`arXiv:2511.16960v1`).

## Main declarations

- `Papers.arxiv_2511_16960.innerSlopeRight`, `Papers.arxiv_2511_16960.innerInterceptRight`,
  `Papers.arxiv_2511_16960.innerSlopeLeft`, `Papers.arxiv_2511_16960.innerInterceptLeft`:
  secant and tangent line parameters for `\underline{\Phi}` (with `h_i` evaluated at
  `\check{z}_{-i}`).
- `Papers.arxiv_2511_16960.underPhi`, `Papers.arxiv_2511_16960.underPhi_le_cdf`,
  `Papers.arxiv_2511_16960.zero_le_underPhi`,
  `Papers.arxiv_2511_16960.underPhi_eq_secant_on`,
  `Papers.arxiv_2511_16960.monotone_underPhi`,
  `Papers.arxiv_2511_16960.continuous_underPhi`: inner PWL approximation `\underline{\Phi}` and
  its analytic properties.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- Inner PWL `\label{def:def_phi_pwl_inner}` (L786–L805).

## Formalization Notes

- Section 3.2 (L803) writes `h_i := \phi(\check{z}_i)` instead of `\phi(\check{z}_{-i})`;
  `innerSlopeLeft` and `innerInterceptLeft` evaluate at `B.zNeg i = \check{z}_{-i}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_16960

/-! ### Private Convexity / Continuity Helpers for `\underline{\Phi}` -/

private lemma tangent_le_cdf_of_nonpos {x₀ x : ℝ} (hx₀ : x₀ ≤ 0) (hx : x ≤ 0) :
    cdf (gaussianReal 0 1) x₀ + gaussianPDFReal 0 1 x₀ * (x - x₀) ≤
      cdf (gaussianReal 0 1) x := by
  have h := sub_tangent_le_of_convexOn (min_le_of_left_le hx₀)
    ⟨convex_Icc (min x₀ x) 0, fun u hu v hv ↦ convexOn_cdf_gaussianReal_zero_one.2 hu.2 hv.2⟩
    (fun z _ ↦
      (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).contDiffAt)
    (fun z _ ↦ by
      rw [iteratedDeriv_two_cdf_gaussianReal_zero_one]; exact abs_normalCdfSecondDeriv_le z)
    ⟨min_le_left x₀ x, hx₀⟩ ⟨min_le_right x₀ x, hx⟩
  rw [deriv_cdf_gaussianReal_zero_one] at h; linarith [h.1]

private lemma convexOn_le_secant_Icc {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {a b z : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hz : z ∈ Set.Icc a b) :
    f z ≤ f a + (f b - f a) / (b - a) * (z - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc := hf.2 ha hb (sub_nonneg.mpr ((div_le_one hba).mpr (sub_le_sub_right hz.2 a)))
    (div_nonneg (sub_nonneg.mpr hz.1) hba.le) (sub_add_cancel 1 ((z - a) / (b - a)))
  rw [show (1 - (z - a) / (b - a)) • a + ((z - a) / (b - a)) • b = z by
    simp only [smul_eq_mul]; field_simp [hba.ne']; ring] at hc
  refine hc.trans_eq ?_; simp only [smul_eq_mul]; field_simp [hba.ne']; ring

private lemma convexOn_secant_le_of_le {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {a b z : ℝ} (hz : z ∈ s) (hb : b ∈ s) (hza : z ≤ a) (hab : a < b) :
    f a + (f b - f a) / (b - a) * (z - a) ≤ f z := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbz : 0 < b - z := by linarith
  have hc := hf.2 hz hb (sub_nonneg.mpr ((div_le_one hbz).mpr (by linarith)))
    (div_nonneg (sub_nonneg.mpr hza) hbz.le) (sub_add_cancel 1 ((a - z) / (b - z)))
  rw [show (1 - (a - z) / (b - z)) • z + ((a - z) / (b - z)) • b = a by
    simp only [smul_eq_mul]; field_simp [hbz.ne']; ring] at hc
  have hm := mul_le_mul_of_nonneg_right hc hbz.le
  simp only [smul_eq_mul] at hm
  rw [show ((1 - (a - z) / (b - z)) * f z + (a - z) / (b - z) * f b) * (b - z) =
    (b - a) * f z + (a - z) * f b by field_simp [hbz.ne']; ring] at hm
  have h2 : (f a + (f b - f a) / (b - a) * (z - a)) * (b - a) =
    (b - z) * f a - (a - z) * f b := by field_simp [hba.ne']; ring
  exact le_of_mul_le_mul_right (by linarith) hba

private lemma convexOn_secant_le_of_ge {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f)
    {a b z : ℝ} (ha : a ∈ s) (hz : z ∈ s) (hab : a < b) (hbz : b ≤ z) :
    f a + (f b - f a) / (b - a) * (z - a) ≤ f z := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hza : 0 < z - a := by linarith
  have hc := hf.2 ha hz (sub_nonneg.mpr ((div_le_one hza).mpr (by linarith)))
    (div_nonneg hba.le hza.le) (sub_add_cancel 1 ((b - a) / (z - a)))
  rw [show (1 - (b - a) / (z - a)) • a + ((b - a) / (z - a)) • z = b by
    simp only [smul_eq_mul]; field_simp [hza.ne']; ring] at hc
  have hm := mul_le_mul_of_nonneg_right hc hza.le
  simp only [smul_eq_mul] at hm
  rw [show ((1 - (b - a) / (z - a)) * f a + (b - a) / (z - a) * f z) * (z - a) =
    (z - b) * f a + (b - a) * f z by field_simp [hza.ne']; ring] at hm
  have h2 : (f a + (f b - f a) / (b - a) * (z - a)) * (b - a) =
    (z - a) * f b - (z - b) * f a := by field_simp [hba.ne']; ring
  exact le_of_mul_le_mul_right (by linarith) hba

private lemma concaveOn_secant_le_Icc {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {a b z : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hz : z ∈ Set.Icc a b) :
    f a + (f b - f a) / (b - a) * (z - a) ≤ f z := by
  have h := convexOn_le_secant_Icc hf.neg ha hb hab hz
  have : -f a + (-f b - -f a) / (b - a) * (z - a) = -(f a + (f b - f a) / (b - a) * (z - a)) := by
    ring
  simp only [Pi.neg_apply] at h; linarith

private lemma concaveOn_le_secant_of_le {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {a b z : ℝ} (hz : z ∈ s) (hb : b ∈ s) (hza : z ≤ a) (hab : a < b) :
    f z ≤ f a + (f b - f a) / (b - a) * (z - a) := by
  have h := convexOn_secant_le_of_le hf.neg hz hb hza hab
  have : -f a + (-f b - -f a) / (b - a) * (z - a) = -(f a + (f b - f a) / (b - a) * (z - a)) := by
    ring
  simp only [Pi.neg_apply] at h; linarith

private lemma concaveOn_le_secant_of_ge {f : ℝ → ℝ} {s : Set ℝ} (hf : ConcaveOn ℝ s f)
    {a b z : ℝ} (ha : a ∈ s) (hz : z ∈ s) (hab : a < b) (hbz : b ≤ z) :
    f z ≤ f a + (f b - f a) / (b - a) * (z - a) := by
  have h := convexOn_secant_le_of_ge hf.neg ha hz hab hbz
  have : -f a + (-f b - -f a) / (b - a) * (z - a) = -(f a + (f b - f a) / (b - a) * (z - a)) := by
    ring
  simp only [Pi.neg_apply] at h; linarith

private lemma affine_le_on_Icc {m₁ c₁ m₂ c₂ a b z : ℝ} (hz : z ∈ Set.Icc a b)
    (ha : m₁ * a + c₁ ≤ m₂ * a + c₂) (hb : m₁ * b + c₁ ≤ m₂ * b + c₂) :
    m₁ * z + c₁ ≤ m₂ * z + c₂ := by
  rcases eq_or_lt_of_le (hz.1.trans hz.2) with rfl | hab
  · simpa [le_antisymm hz.2 hz.1] using ha
  · have hc := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hz.2))
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz.1))
    rw [show (b - z) * (m₁ * a + c₁) + (z - a) * (m₁ * b + c₁) = (b - a) * (m₁ * z + c₁) by ring,
      show (b - z) * (m₂ * a + c₂) + (z - a) * (m₂ * b + c₂) =
        (b - a) * (m₂ * z + c₂) by ring] at hc
    exact le_of_mul_le_mul_left hc (sub_pos.mpr hab)

private lemma gaussianPDFReal_zero_one_antitoneOn :
    AntitoneOn (gaussianPDFReal 0 1) (Set.Ici (0 : ℝ)) := by
  intro u (hu : 0 ≤ u) v (hv : 0 ≤ v) huv
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma continuous_finset_sup' {α : Type*} {s : Finset α}
    (hs : s.Nonempty) (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.sup' hs (fun a ↦ f a x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hne : s.Nonempty
    · simp_rw [Finset.sup'_insert hne]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hne fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma continuous_finset_inf' {α : Type*} {s : Finset α}
    (hs : s.Nonempty) (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s _ ih =>
    by_cases hne : s.Nonempty
    · simp_rw [Finset.inf'_insert hne]
      exact (hf a (Finset.mem_insert_self a s)).min
        (ih hne fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa using hf a (Finset.mem_insert_self a ∅)

private lemma monotone_finset_sup'_affine {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {m c : α → ℝ} (hm : ∀ a ∈ s, 0 ≤ m a) :
    Monotone (fun z ↦ s.sup' hs fun a ↦ m a * z + c a) := fun _ _ hxy ↦
  Finset.sup'_le _ _ fun a ha ↦ (by gcongr; exact hm a ha : m a * _ + c a ≤ _).trans
    (Finset.le_sup' (fun j ↦ m j * _ + c j) ha)

private lemma monotone_finset_inf'_affine {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {m c : α → ℝ} (hm : ∀ a ∈ s, 0 ≤ m a) :
    Monotone (fun z ↦ s.inf' hs fun a ↦ m a * z + c a) := fun _ _ hxy ↦
  Finset.le_inf' _ _ fun a ha ↦ (Finset.inf'_le (fun j ↦ m j * _ + c j) ha).trans
    (by gcongr; exact hm a ha)

private lemma monotone_if_nonneg {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (h0 : f 0 = g 0) : Monotone (fun z ↦ if 0 ≤ z then g z else f z) := fun _ _ hxy ↦ by
  dsimp only
  split_ifs with hx hy hy
  · exact hg hxy
  · exact absurd (hx.trans hxy) hy
  · exact (hf (lt_of_not_ge hx).le).trans (h0.trans_le (hg hy))
  · exact hf hxy

private lemma continuous_if_nonneg {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) : Continuous (fun z ↦ if 0 ≤ z then g z else f z) :=
  Continuous.if_le hg hf continuous_const continuous_id fun a ha ↦ by subst ha; exact h0.symm

/-! ### 1. Inner Piecewise Linear Approximation `\underline{\Phi}` -/

/-- Secant slope `g_{i+1} = (\Phi(\check{z}_{i+1}) - \Phi(\check{z}_i)) /`
`(\check{z}_{i+1} - \check{z}_i)` on the nonnegative half-line (`i : Fin R`). -/
def innerSlopeRight {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) : ℝ :=
  (cdf (gaussianReal 0 1) (B.zPos i.succ) - cdf (gaussianReal 0 1) (B.zPos i.castSucc)) /
    (B.zPos i.succ - B.zPos i.castSucc)

theorem innerSlopeRight_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) :
    innerSlopeRight B i =
      (cdf (gaussianReal 0 1) (B.zPos i.succ) - cdf (gaussianReal 0 1) (B.zPos i.castSucc)) /
        (B.zPos i.succ - B.zPos i.castSucc) := by rfl

theorem innerSlopeRight_pos {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) :
    0 < innerSlopeRight B i :=
  have hlt := B.zPos_castSucc_lt_succ i
  div_pos (sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hlt))
    (sub_pos.mpr hlt)

/-- Secant intercept `g_{i+1}^0 = \Phi(\check{z}_i) - g_{i+1} \check{z}_i` for `i : Fin R`. -/
def innerInterceptRight {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) : ℝ :=
  cdf (gaussianReal 0 1) (B.zPos i.castSucc) - innerSlopeRight B i * B.zPos i.castSucc

theorem innerInterceptRight_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) :
    innerInterceptRight B i =
      cdf (gaussianReal 0 1) (B.zPos i.castSucc) -
        innerSlopeRight B i * B.zPos i.castSucc := by rfl

private lemma innerRight_line_eq {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) (z : ℝ) :
    innerSlopeRight B i * z + innerInterceptRight B i =
      cdf (gaussianReal 0 1) (B.zPos i.castSucc) +
        (cdf (gaussianReal 0 1) (B.zPos i.succ) - cdf (gaussianReal 0 1) (B.zPos i.castSucc)) /
          (B.zPos i.succ - B.zPos i.castSucc) * (z - B.zPos i.castSucc) := by
  rw [innerInterceptRight_def, innerSlopeRight_def]; ring

private lemma innerRight_line_at_castSucc {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) :
    innerSlopeRight B i * B.zPos i.castSucc + innerInterceptRight B i =
      cdf (gaussianReal 0 1) (B.zPos i.castSucc) := by
  rw [innerRight_line_eq, sub_self, mul_zero, add_zero]

private lemma innerRight_line_at_succ {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) :
    innerSlopeRight B i * B.zPos i.succ + innerInterceptRight B i =
      cdf (gaussianReal 0 1) (B.zPos i.succ) := by
  have hne : B.zPos i.succ - B.zPos i.castSucc ≠ 0 :=
    (sub_pos.mpr (B.zPos_castSucc_lt_succ i)).ne'
  rw [innerRight_line_eq, div_mul_cancel₀ _ hne]; ring

/-- Tangent slope `h_i = \phi(\check{z}_{-i})` on the nonpositive half-line (`i : Fin (L + 1)`,
repairing the paper's typo `\phi(\check{z}_i)` at L803). -/
def innerSlopeLeft {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (L + 1)) : ℝ :=
  gaussianPDFReal 0 1 (B.zNeg i)

theorem innerSlopeLeft_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (L + 1)) :
    innerSlopeLeft B i = gaussianPDFReal 0 1 (B.zNeg i) := by rfl

theorem innerSlopeLeft_pos {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (L + 1)) :
    0 < innerSlopeLeft B i :=
  gaussianPDFReal_pos 0 1 (B.zNeg i) one_ne_zero

/-- Tangent intercept `h_i^0 = \Phi(\check{z}_{-i}) - \phi(\check{z}_{-i}) \check{z}_{-i}` for
`i : Fin (L + 1)` (repairing the paper's typo `\check{z}_i` at L803). -/
def innerInterceptLeft {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (L + 1)) : ℝ :=
  cdf (gaussianReal 0 1) (B.zNeg i) - innerSlopeLeft B i * B.zNeg i

theorem innerInterceptLeft_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (L + 1)) :
    innerInterceptLeft B i =
      cdf (gaussianReal 0 1) (B.zNeg i) - innerSlopeLeft B i * B.zNeg i := by rfl

/-- Piecewise linear inner approximation `\underline{\Phi}(z; \check{z})` of the standard normal
CDF `\Phi` (`\label{def:def_phi_pwl_inner}`, L788–L797). -/
def underPhi {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : ℝ :=
  if 0 ≤ z then
    min (cdf (gaussianReal 0 1) (B.zPos (Fin.last R)))
      (Finset.univ.inf' ⟨⟨0, B.hR⟩, Finset.mem_univ _⟩
        (fun i : Fin R ↦ innerSlopeRight B i * z + innerInterceptRight B i))
  else
    max 0 (Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (L + 1) ↦ innerSlopeLeft B i * z + innerInterceptLeft B i))

theorem underPhi_def {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) :
    underPhi B z =
      if 0 ≤ z then
        min (cdf (gaussianReal 0 1) (B.zPos (Fin.last R)))
          (Finset.univ.inf' ⟨⟨0, B.hR⟩, Finset.mem_univ _⟩
            (fun i : Fin R ↦ innerSlopeRight B i * z + innerInterceptRight B i))
      else
        max 0 (Finset.univ.sup' Finset.univ_nonempty
          (fun i : Fin (L + 1) ↦ innerSlopeLeft B i * z + innerInterceptLeft B i)) := by rfl

private noncomputable def underPhiRight {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : ℝ :=
  min (cdf (gaussianReal 0 1) (B.zPos (Fin.last R)))
    (Finset.univ.inf' ⟨⟨0, B.hR⟩, Finset.mem_univ _⟩
      (fun i : Fin R ↦ innerSlopeRight B i * z + innerInterceptRight B i))

private noncomputable def underPhiLeft {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin (L + 1) ↦ innerSlopeLeft B i * z + innerInterceptLeft B i))

private lemma underPhiRight_zero {L R : ℕ} (B : ValidBreakpoints L R) :
    underPhiRight B 0 = 1 / 2 := by
  let i0 : Fin R := ⟨0, B.hR⟩
  have h0 : B.zPos i0.castSucc = 0 := by simpa [i0] using B.zPos_zero
  have hinf : Finset.univ.inf' ⟨i0, Finset.mem_univ _⟩
      (fun i : Fin R ↦ innerSlopeRight B i * 0 + innerInterceptRight B i) = 1 / 2 := by
    refine le_antisymm ((Finset.inf'_le (fun i : Fin R ↦
        innerSlopeRight B i * 0 + innerInterceptRight B i) (Finset.mem_univ i0)).trans_eq ?_)
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · rw [← h0, innerRight_line_at_castSucc, h0,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    · rw [innerRight_line_eq, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
      exact concaveOn_le_secant_of_le concaveOn_cdf_gaussianReal_zero_one
        le_rfl (B.zPos_nonneg i.succ) (B.zPos_nonneg i.castSucc) (B.zPos_castSucc_lt_succ i)
  have hhalf_le : 1 / 2 ≤ cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      B.zPos_last_pos.le
  rw [underPhiRight, hinf, min_eq_right hhalf_le]

private lemma underPhiLeft_zero {L R : ℕ} (B : ValidBreakpoints L R) :
    underPhiLeft B 0 = 1 / 2 := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (L + 1) ↦ innerSlopeLeft B i * 0 + innerInterceptLeft B i) = 1 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      ((Finset.le_sup' (fun i : Fin (L + 1) ↦
        innerSlopeLeft B i * 0 + innerInterceptLeft B i) (Finset.mem_univ 0)).trans_eq'
        (by simp [innerInterceptLeft_def, B.zNeg_zero, TauCeti.Probability.cdf_gaussianReal_self]))
    have htan := tangent_le_cdf_of_nonpos (B.zNeg_nonpos i) le_rfl
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at htan
    rw [innerInterceptLeft_def, innerSlopeLeft_def]; linarith
  rw [underPhiLeft, hsup]; norm_num

@[simp]
theorem underPhi_zero {L R : ℕ} (B : ValidBreakpoints L R) : underPhi B 0 = 1 / 2 := by
  rw [underPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact underPhiRight_zero B

theorem underPhi_le_cdf {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) :
    underPhi B z ≤ cdf (gaussianReal 0 1) z := by
  rw [underPhi_def]
  split_ifs with hz
  · by_cases hlast : B.zPos (Fin.last R) ≤ z
    · exact (min_le_left _ _).trans
        ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hlast)
    · obtain ⟨i, hi⟩ := B.exists_zPos_Icc hz (lt_of_not_ge hlast).le
      refine (min_le_right _ _).trans ((Finset.inf'_le (fun j : Fin R ↦
        innerSlopeRight B j * z + innerInterceptRight B j) (Finset.mem_univ i)).trans ?_)
      rw [innerRight_line_eq]
      exact concaveOn_secant_le_Icc concaveOn_cdf_gaussianReal_zero_one
        (B.zPos_nonneg i.castSucc) (B.zPos_nonneg i.succ) (B.zPos_castSucc_lt_succ i) hi
  · refine max_le (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le
        (Finset.sup'_le _ _ fun i _ ↦ ?_)
    have htan := tangent_le_cdf_of_nonpos (B.zNeg_nonpos i) (lt_of_not_ge hz).le
    rw [innerInterceptLeft_def, innerSlopeLeft_def]; linarith

theorem zero_le_underPhi {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : 0 ≤ underPhi B z := by
  rw [underPhi_def]
  split_ifs with hz
  · refine le_min (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le
        (Finset.le_inf' _ _ fun i _ ↦ ?_)
    have h1 : cdf (gaussianReal 0 1) 0 ≤ innerSlopeRight B i * 0 + innerInterceptRight B i := by
      rw [innerRight_line_eq]
      exact concaveOn_le_secant_of_le concaveOn_cdf_gaussianReal_zero_one
        le_rfl (B.zPos_nonneg i.succ) (B.zPos_nonneg i.castSucc) (B.zPos_castSucc_lt_succ i)
    have h2 : innerSlopeRight B i * 0 + innerInterceptRight B i ≤
        innerSlopeRight B i * z + innerInterceptRight B i := by
      gcongr; exact (innerSlopeRight_pos B i).le
    exact (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 0).le.trans (h1.trans h2)
  · exact le_max_left _ _

theorem underPhi_le_one {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : underPhi B z ≤ 1 :=
  (underPhi_le_cdf B z).trans (cdf_le_one _ _)

theorem underPhi_le_cdf_zPos_last {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) :
    underPhi B z ≤ cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) := by
  by_cases hz : 0 ≤ z
  · rw [underPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hz h]; exact min_le_left _ _
  · exact (underPhi_le_cdf B z).trans
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
        ((lt_of_not_ge hz).le.trans B.zPos_last_pos.le))

theorem underPhi_eq_cdf_zPos_last_of_ge {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz : B.zPos (Fin.last R) ≤ z) :
    underPhi B z = cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) := by
  rw [underPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd (B.zPos_last_pos.le.trans hz) h]
  refine min_eq_left (Finset.le_inf' _ _ fun i _ ↦ ?_)
  have h1 : cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤
      innerSlopeRight B i * B.zPos (Fin.last R) + innerInterceptRight B i := by
    rw [innerRight_line_eq]
    exact concaveOn_le_secant_of_ge concaveOn_cdf_gaussianReal_zero_one
      (B.zPos_nonneg i.castSucc) B.zPos_last_pos.le (B.zPos_castSucc_lt_succ i)
      (B.zPos_le_zPos_last i.succ)
  have h2 : innerSlopeRight B i * B.zPos (Fin.last R) + innerInterceptRight B i ≤
      innerSlopeRight B i * z + innerInterceptRight B i := by
    gcongr; exact (innerSlopeRight_pos B i).le
  exact h1.trans h2

theorem underPhi_eq_secant_of_Icc {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz : z ∈ Set.Icc 0 (B.zPos (Fin.last R))) :
    underPhi B z = Finset.univ.inf' ⟨⟨0, B.hR⟩, Finset.mem_univ _⟩
      (fun i : Fin R ↦ innerSlopeRight B i * z + innerInterceptRight B i) := by
  rw [underPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hz.1 h]
  refine min_eq_right ?_
  obtain ⟨i, hi⟩ := B.exists_zPos_Icc hz.1 hz.2
  refine (Finset.inf'_le (fun j : Fin R ↦
    innerSlopeRight B j * z + innerInterceptRight B j) (Finset.mem_univ i)).trans ?_
  rw [innerRight_line_eq]
  exact (concaveOn_secant_le_Icc concaveOn_cdf_gaussianReal_zero_one
    (B.zPos_nonneg i.castSucc) (B.zPos_nonneg i.succ) (B.zPos_castSucc_lt_succ i) hi).trans
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hz.2)

theorem underPhi_eq_secant_on {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) {z : ℝ}
    (hz : z ∈ Set.Icc (B.zPos i.castSucc) (B.zPos i.succ)) :
    underPhi B z = innerSlopeRight B i * z + innerInterceptRight B i := by
  have hz_mem : z ∈ Set.Icc 0 (B.zPos (Fin.last R)) :=
    ⟨(B.zPos_nonneg i.castSucc).trans hz.1, hz.2.trans (B.zPos_le_zPos_last i.succ)⟩
  rw [underPhi_eq_secant_of_Icc B hz_mem]
  refine le_antisymm (Finset.inf'_le (fun j : Fin R ↦
    innerSlopeRight B j * z + innerInterceptRight B j) (Finset.mem_univ i))
    (Finset.le_inf' _ _ fun j _ ↦ ?_)
  have hj_end : ∀ w : Fin (R + 1),
      cdf (gaussianReal 0 1) (B.zPos w) ≤
        innerSlopeRight B j * B.zPos w + innerInterceptRight B j := fun w ↦ by
    rw [innerRight_line_eq]
    rcases le_or_gt w j.castSucc with hw_le | hw_gt
    · exact concaveOn_le_secant_of_le concaveOn_cdf_gaussianReal_zero_one
        (B.zPos_nonneg w) (B.zPos_nonneg j.succ) (B.strictMono_zPos.monotone hw_le)
        (B.zPos_castSucc_lt_succ j)
    · exact concaveOn_le_secant_of_ge concaveOn_cdf_gaussianReal_zero_one
        (B.zPos_nonneg j.castSucc) (B.zPos_nonneg w) (B.zPos_castSucc_lt_succ j)
        (B.strictMono_zPos.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hw_gt)))
  exact affine_le_on_Icc hz ((innerRight_line_at_castSucc B i).symm ▸ hj_end i.castSucc)
    ((innerRight_line_at_succ B i).symm ▸ hj_end i.succ)

theorem underPhi_eq_max_zero_tangent_last_of_le {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz : z ≤ B.zNeg (Fin.last L)) :
    underPhi B z =
      max 0 (innerSlopeLeft B (Fin.last L) * z + innerInterceptLeft B (Fin.last L)) := by
  rw [underPhi_def, ite_eq_right_iff.mpr fun h ↦
    absurd h (not_le.mpr (hz.trans_lt B.zNeg_last_neg))]
  congr 1
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.le_sup' (fun i : Fin (L + 1) ↦
    innerSlopeLeft B i * z + innerInterceptLeft B i) (Finset.mem_univ (Fin.last L)))
  have htan := tangent_le_cdf_of_nonpos (B.zNeg_nonpos i) B.zNeg_last_neg.le
  have hslope : innerSlopeLeft B (Fin.last L) ≤ innerSlopeLeft B i := by
    rw [innerSlopeLeft_def, innerSlopeLeft_def,
      ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 (B.zNeg (Fin.last L)),
      ← TauCeti.Probability.gaussianPDFReal_zero_neg 1 (B.zNeg i)]
    exact gaussianPDFReal_zero_one_antitoneOn (neg_nonneg.mpr (B.zNeg_nonpos i))
      (neg_nonneg.mpr B.zNeg_last_neg.le) (neg_le_neg (B.zNeg_last_le_zNeg i))
  have hmul : innerSlopeLeft B i * (z - B.zNeg (Fin.last L)) ≤
      innerSlopeLeft B (Fin.last L) * (z - B.zNeg (Fin.last L)) :=
    mul_le_mul_of_nonpos_right hslope (sub_nonpos.mpr hz)
  rw [innerInterceptLeft_def, innerInterceptLeft_def, innerSlopeLeft_def] at *; linarith

theorem underPhi_eq_sup_tangent_of_Icc {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz : z ∈ Set.Icc (B.zNeg (Fin.last L)) 0) :
    underPhi B z = Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (L + 1) ↦ innerSlopeLeft B i * z + innerInterceptLeft B i) := by
  rcases eq_or_lt_of_le hz.2 with rfl | hz_neg
  · have hleft := underPhiLeft_zero B
    have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (L + 1) ↦ innerSlopeLeft B i * 0 + innerInterceptLeft B i) :=
      (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero 0).le.trans (le_trans
        (by simp [innerInterceptLeft_def, B.zNeg_zero]) (Finset.le_sup' (fun i : Fin (L + 1) ↦
          innerSlopeLeft B i * 0 + innerInterceptLeft B i) (Finset.mem_univ 0)))
    rw [underPhiLeft, max_eq_right hsup] at hleft; rw [underPhi_zero, hleft]
  · rw [underPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz_neg)]
    refine max_eq_right (le_trans ?_ (Finset.le_sup' (fun i : Fin (L + 1) ↦
      innerSlopeLeft B i * z + innerInterceptLeft B i) (Finset.mem_univ (Fin.last L))))
    have hmul : 0 ≤ innerSlopeLeft B (Fin.last L) * (z - B.zNeg (Fin.last L)) :=
      mul_nonneg (innerSlopeLeft_pos B (Fin.last L)).le (sub_nonneg.mpr hz.1)
    rw [innerInterceptLeft_def]
    linarith [(TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (B.zNeg (Fin.last L))).le]

theorem monotone_underPhi {L R : ℕ} (B : ValidBreakpoints L R) : Monotone (underPhi B) :=
  monotone_if_nonneg
    (fun _ _ hxy ↦ max_le_max le_rfl
      (monotone_finset_sup'_affine _ (fun i _ ↦ (innerSlopeLeft_pos B i).le) hxy))
    (fun _ _ hxy ↦ min_le_min le_rfl
      (monotone_finset_inf'_affine _ (fun i _ ↦ (innerSlopeRight_pos B i).le) hxy))
    ((underPhiLeft_zero B).trans (underPhiRight_zero B).symm)

theorem continuous_underPhi {L R : ℕ} (B : ValidBreakpoints L R) : Continuous (underPhi B) :=
  continuous_if_nonneg
    (continuous_const.max (continuous_finset_sup' _ _ fun _ _ ↦ by fun_prop))
    (continuous_const.min (continuous_finset_inf' _ _ fun _ _ ↦ by fun_prop))
    ((underPhiLeft_zero B).trans (underPhiRight_zero B).symm)

end Papers.arxiv_2511_16960
