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

public import Papers.arxiv_2511_16960.Defs

import PaperLib.Probability.GaussianTail.NormalCdfCurvature
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Valid Breakpoint Arrays and Outer Piecewise Linear Approximation `\bar{\Phi}`

This module formalizes the valid breakpoint arrays and the outer piecewise linear approximation
`\bar{\Phi}` from Section 3.1 of Dey, Mehrotra, and Subramanyam,
*On Solving Chance-Constrained Models with Gaussian Mixture Distribution* (`arXiv:2511.16960v1`).

## Main declarations

- `Papers.arxiv_2511_16960.ValidBreakpoints`: ordered breakpoint arrays around `0` with
  `L > 0` negative nodes and `R > 0` positive nodes.
- `Papers.arxiv_2511_16960.outerSlopeRight`, `Papers.arxiv_2511_16960.outerInterceptRight`,
  `Papers.arxiv_2511_16960.outerSlopeLeft`, `Papers.arxiv_2511_16960.outerInterceptLeft`:
  tangent and secant line parameters for `\bar{\Phi}`.
- `Papers.arxiv_2511_16960.barPhi`, `Papers.arxiv_2511_16960.cdf_le_barPhi`,
  `Papers.arxiv_2511_16960.barPhi_le_one`, `Papers.arxiv_2511_16960.barPhi_at_zPos_last_lt_one`,
  `Papers.arxiv_2511_16960.barPhi_eq_one_of_ge`, `Papers.arxiv_2511_16960.monotone_barPhi`,
  `Papers.arxiv_2511_16960.continuous_barPhi`: outer PWL approximation `\bar{\Phi}` and its
  analytic properties.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2511.16960v1`):
- Breakpoint array `\label{eqn:ValidArrayBreakPoints}` (L577–L582).
- Outer PWL `\label{def:def_phi_pwl_outer}` (L585–L604, Figure `PWLA.png`).

## Formalization Notes

- Remark L603 (`INFORMS-IJOC-Template.tex:603`) claims `\bar{\Phi}(z; \check{z}) = 1` for all
  `z ≥ \check{z}_R`, whereas at `z = \check{z}_R` one has `\bar{\Phi}(\check{z}_R; \check{z}) =`
  `\Phi(\check{z}_R) < 1` (`barPhi_at_zPos_last_lt_one`); it equals `1` once
  `z ≥ \check{z}_R + (1 - \Phi(\check{z}_R)) / \phi(\check{z}_R)` (`barPhi_eq_one_of_ge`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_16960

/-! ### 1. Valid Breakpoint Arrays -/

/-- Valid breakpoint array `(z_{-L}, …, z_{-1}, z_0 = 0, z_1, …, z_R)` of
`\label{eqn:ValidArrayBreakPoints}` (L577–L582), where `zNeg i = \check{z}_{-i}` is strictly
decreasing from `0` and `zPos i = \check{z}_i` is strictly increasing from `0`. -/
@[ext]
structure ValidBreakpoints (L R : ℕ) where
  /-- Strictly positive count `L > 0` of negative breakpoints. -/
  hL : 0 < L
  /-- Strictly positive count `R > 0` of positive breakpoints. -/
  hR : 0 < R
  /-- Nonpositive breakpoints `zNeg i = \check{z}_{-i}` for `i ∈ {0, …, L}`. -/
  zNeg : Fin (L + 1) → ℝ
  /-- Nonnegative breakpoints `zPos i = \check{z}_i` for `i ∈ {0, …, R}`. -/
  zPos : Fin (R + 1) → ℝ
  /-- Origin normalization `\check{z}_0 = 0` on the negative side. -/
  zNeg_zero : zNeg 0 = 0
  /-- Origin normalization `\check{z}_0 = 0` on the positive side. -/
  zPos_zero : zPos 0 = 0
  /-- Strict ordering `… < \check{z}_{-2} < \check{z}_{-1} < \check{z}_0 = 0`. -/
  strictAnti_zNeg : StrictAnti zNeg
  /-- Strict ordering `0 = \check{z}_0 < \check{z}_1 < \check{z}_2 < …`. -/
  strictMono_zPos : StrictMono zPos

private lemma exists_strictMono_Icc {n : ℕ} (hn : 0 < n) {f : Fin (n + 1) → ℝ}
    (hf : StrictMono f) {z : ℝ} (hz0 : f 0 ≤ z) (hzn : z ≤ f (Fin.last n)) :
    ∃ i : Fin n, z ∈ Set.Icc (f i.castSucc) (f i.succ) := by
  classical
  let S := Finset.univ.filter fun j : Fin (n + 1) ↦ f j ≤ z
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hz0⟩⟩
  let j₀ := S.max' hS
  have hj₀ : f j₀ ≤ z := (Finset.mem_filter.mp (S.max'_mem hS)).2
  by_cases hlast : j₀ = Fin.last n
  · let iL : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
    have hsucc : iL.succ = Fin.last n := Fin.ext (by simp [iL]; omega)
    exact ⟨iL, (hf.monotone (Fin.le_last iL.castSucc)).trans (hlast ▸ hj₀), hsucc ▸ hzn⟩
  · have hj_lt : j₀.1 < n := lt_of_le_of_ne (Fin.is_le j₀) fun h ↦ hlast (Fin.ext h)
    let i : Fin n := ⟨j₀.1, hj_lt⟩
    have hcast : i.castSucc = j₀ := Fin.ext rfl
    have hlt : j₀ < i.succ := by rw [← hcast]; exact i.castSucc_lt_succ
    have hnot : i.succ ∉ S := fun hm ↦ absurd (S.le_max' i.succ hm) (not_le_of_gt hlt)
    exact ⟨i, hcast ▸ hj₀, (by simpa [S] using hnot : z < f i.succ).le⟩

namespace ValidBreakpoints

theorem zNeg_nonpos {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (L + 1)) : B.zNeg i ≤ 0 :=
  B.zNeg_zero ▸ B.strictAnti_zNeg.antitone (Fin.zero_le i)

theorem zNeg_neg {L R : ℕ} (B : ValidBreakpoints L R) {i : Fin (L + 1)} (hi : i ≠ 0) :
    B.zNeg i < 0 :=
  B.zNeg_zero ▸ B.strictAnti_zNeg (Fin.pos_iff_ne_zero.mpr hi)

theorem zNeg_last_neg {L R : ℕ} (B : ValidBreakpoints L R) : B.zNeg (Fin.last L) < 0 :=
  B.zNeg_neg (Fin.ext_iff.not.mpr (by simp [B.hL.ne']))

theorem zPos_nonneg {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (R + 1)) : 0 ≤ B.zPos i :=
  B.zPos_zero ▸ B.strictMono_zPos.monotone (Fin.zero_le i)

theorem zPos_pos {L R : ℕ} (B : ValidBreakpoints L R) {i : Fin (R + 1)} (hi : i ≠ 0) :
    0 < B.zPos i :=
  B.zPos_zero ▸ B.strictMono_zPos (Fin.pos_iff_ne_zero.mpr hi)

theorem zPos_last_pos {L R : ℕ} (B : ValidBreakpoints L R) : 0 < B.zPos (Fin.last R) :=
  B.zPos_pos (Fin.ext_iff.not.mpr (by simp [B.hR.ne']))

theorem zNeg_le_zPos {L R : ℕ} (B : ValidBreakpoints L R)
    (i : Fin (L + 1)) (j : Fin (R + 1)) : B.zNeg i ≤ B.zPos j :=
  (B.zNeg_nonpos i).trans (B.zPos_nonneg j)

theorem zNeg_lt_zPos {L R : ℕ} (B : ValidBreakpoints L R)
    {i : Fin (L + 1)} {j : Fin (R + 1)} (hij : i ≠ 0 ∨ j ≠ 0) : B.zNeg i < B.zPos j :=
  hij.elim (fun hi ↦ (B.zNeg_neg hi).trans_le (B.zPos_nonneg j))
    fun hj ↦ (B.zNeg_nonpos i).trans_lt (B.zPos_pos hj)

theorem zNeg_last_lt_zPos_last {L R : ℕ} (B : ValidBreakpoints L R) :
    B.zNeg (Fin.last L) < B.zPos (Fin.last R) :=
  B.zNeg_last_neg.trans B.zPos_last_pos

theorem zNeg_last_le_zNeg {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (L + 1)) :
    B.zNeg (Fin.last L) ≤ B.zNeg i :=
  B.strictAnti_zNeg.antitone (Fin.le_last i)

theorem zPos_le_zPos_last {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (R + 1)) :
    B.zPos i ≤ B.zPos (Fin.last R) :=
  B.strictMono_zPos.monotone (Fin.le_last i)

theorem zNeg_succ_lt_castSucc {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) :
    B.zNeg i.succ < B.zNeg i.castSucc :=
  B.strictAnti_zNeg i.castSucc_lt_succ

theorem zPos_castSucc_lt_succ {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin R) :
    B.zPos i.castSucc < B.zPos i.succ :=
  B.strictMono_zPos i.castSucc_lt_succ

theorem exists_zNeg_Icc {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz1 : B.zNeg (Fin.last L) ≤ z) (hz2 : z ≤ 0) :
    ∃ i : Fin L, z ∈ Set.Icc (B.zNeg i.succ) (B.zNeg i.castSucc) := by
  obtain ⟨i, h1, h2⟩ := exists_strictMono_Icc B.hL (fun _ _ h ↦ neg_lt_neg (B.strictAnti_zNeg h))
    (by rw [B.zNeg_zero, neg_zero]; exact neg_nonneg.mpr hz2) (neg_le_neg hz1)
  exact ⟨i, by linarith, by linarith⟩

theorem exists_zPos_Icc {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz1 : 0 ≤ z) (hz2 : z ≤ B.zPos (Fin.last R)) :
    ∃ i : Fin R, z ∈ Set.Icc (B.zPos i.castSucc) (B.zPos i.succ) :=
  exists_strictMono_Icc B.hR B.strictMono_zPos (B.zPos_zero ▸ hz1) hz2

end ValidBreakpoints

/-! ### Private Convexity / Continuity Helpers for `\bar{\Phi}` -/

private lemma cdf_le_tangent_of_nonneg {x₀ x : ℝ} (hx₀ : 0 ≤ x₀) (hx : 0 ≤ x) :
    cdf (gaussianReal 0 1) x ≤
      cdf (gaussianReal 0 1) x₀ + gaussianPDFReal 0 1 x₀ * (x - x₀) := by
  have h := tangent_sub_le_of_concaveOn (le_max_of_le_left hx₀)
    ⟨convex_Icc 0 (max x₀ x), fun u hu v hv ↦ concaveOn_cdf_gaussianReal_zero_one.2 hu.1 hv.1⟩
    (fun z _ ↦
      (TauCeti.Probability.contDiff_cdf_gaussianReal 0 (n := 2) one_ne_zero).contDiffAt)
    (fun z _ ↦ by
      rw [iteratedDeriv_two_cdf_gaussianReal_zero_one]; exact abs_normalCdfSecondDeriv_le z)
    ⟨hx₀, le_max_left x₀ x⟩ ⟨hx, le_max_right x₀ x⟩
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

/-! ### 2. Outer Piecewise Linear Approximation `\bar{\Phi}` -/

/-- Tangent slope `g_i = \phi(\check{z}_i)` on the nonnegative half-line (`i : Fin (R + 1)`). -/
def outerSlopeRight {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (R + 1)) : ℝ :=
  gaussianPDFReal 0 1 (B.zPos i)

theorem outerSlopeRight_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (R + 1)) :
    outerSlopeRight B i = gaussianPDFReal 0 1 (B.zPos i) := by rfl

theorem outerSlopeRight_pos {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (R + 1)) :
    0 < outerSlopeRight B i :=
  gaussianPDFReal_pos 0 1 (B.zPos i) one_ne_zero

/-- Tangent intercept `g_i^0 = \Phi(\check{z}_i) - \phi(\check{z}_i) \check{z}_i` for
`i : Fin (R + 1)`. -/
def outerInterceptRight {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (R + 1)) : ℝ :=
  cdf (gaussianReal 0 1) (B.zPos i) - outerSlopeRight B i * B.zPos i

theorem outerInterceptRight_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin (R + 1)) :
    outerInterceptRight B i =
      cdf (gaussianReal 0 1) (B.zPos i) - outerSlopeRight B i * B.zPos i := by rfl

/-- Secant slope `h_{i+1} = (\Phi(\check{z}_{-i}) - \Phi(\check{z}_{-(i+1)})) /`
`(\check{z}_{-i} - \check{z}_{-(i+1)})` on the nonpositive half-line (`i : Fin L`). -/
def outerSlopeLeft {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) : ℝ :=
  (cdf (gaussianReal 0 1) (B.zNeg i.castSucc) - cdf (gaussianReal 0 1) (B.zNeg i.succ)) /
    (B.zNeg i.castSucc - B.zNeg i.succ)

theorem outerSlopeLeft_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) :
    outerSlopeLeft B i =
      (cdf (gaussianReal 0 1) (B.zNeg i.castSucc) - cdf (gaussianReal 0 1) (B.zNeg i.succ)) /
        (B.zNeg i.castSucc - B.zNeg i.succ) := by rfl

theorem outerSlopeLeft_pos {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) :
    0 < outerSlopeLeft B i :=
  have hlt := B.zNeg_succ_lt_castSucc i
  div_pos (sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hlt))
    (sub_pos.mpr hlt)

/-- Secant intercept `h_{i+1}^0 = \Phi(\check{z}_{-(i+1)}) - h_{i+1} \check{z}_{-(i+1)}` for
`i : Fin L`. -/
def outerInterceptLeft {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) : ℝ :=
  cdf (gaussianReal 0 1) (B.zNeg i.succ) - outerSlopeLeft B i * B.zNeg i.succ

theorem outerInterceptLeft_def {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) :
    outerInterceptLeft B i =
      cdf (gaussianReal 0 1) (B.zNeg i.succ) - outerSlopeLeft B i * B.zNeg i.succ := by rfl

private lemma outerLeft_line_eq {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) (z : ℝ) :
    outerSlopeLeft B i * z + outerInterceptLeft B i =
      cdf (gaussianReal 0 1) (B.zNeg i.succ) +
        (cdf (gaussianReal 0 1) (B.zNeg i.castSucc) - cdf (gaussianReal 0 1) (B.zNeg i.succ)) /
          (B.zNeg i.castSucc - B.zNeg i.succ) * (z - B.zNeg i.succ) := by
  rw [outerInterceptLeft_def, outerSlopeLeft_def]; ring

private lemma outerLeft_line_at_succ {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) :
    outerSlopeLeft B i * B.zNeg i.succ + outerInterceptLeft B i =
      cdf (gaussianReal 0 1) (B.zNeg i.succ) := by
  rw [outerLeft_line_eq, sub_self, mul_zero, add_zero]

private lemma outerLeft_line_at_castSucc {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) :
    outerSlopeLeft B i * B.zNeg i.castSucc + outerInterceptLeft B i =
      cdf (gaussianReal 0 1) (B.zNeg i.castSucc) := by
  have hne : B.zNeg i.castSucc - B.zNeg i.succ ≠ 0 :=
    (sub_pos.mpr (B.zNeg_succ_lt_castSucc i)).ne'
  rw [outerLeft_line_eq, div_mul_cancel₀ _ hne]; ring

/-- Piecewise linear outer approximation `\bar{\Phi}(z; \check{z})` of the standard normal CDF
`\Phi` (`\label{def:def_phi_pwl_outer}`, L593–L601). -/
def barPhi {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : ℝ :=
  if 0 ≤ z then
    min 1 (Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (R + 1) ↦ outerSlopeRight B i * z + outerInterceptRight B i))
  else
    max (cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)))
      (Finset.univ.sup' ⟨⟨0, B.hL⟩, Finset.mem_univ _⟩
        (fun i : Fin L ↦ outerSlopeLeft B i * z + outerInterceptLeft B i))

theorem barPhi_def {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) :
    barPhi B z =
      if 0 ≤ z then
        min 1 (Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (R + 1) ↦ outerSlopeRight B i * z + outerInterceptRight B i))
      else
        max (cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)))
          (Finset.univ.sup' ⟨⟨0, B.hL⟩, Finset.mem_univ _⟩
            (fun i : Fin L ↦ outerSlopeLeft B i * z + outerInterceptLeft B i)) := by rfl

private noncomputable def barPhiLeft {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : ℝ :=
  max (cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)))
    (Finset.univ.sup' ⟨⟨0, B.hL⟩, Finset.mem_univ _⟩
      (fun i : Fin L ↦ outerSlopeLeft B i * z + outerInterceptLeft B i))

private noncomputable def barPhiRight {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : ℝ :=
  min 1 (Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin (R + 1) ↦ outerSlopeRight B i * z + outerInterceptRight B i))

private lemma barPhiLeft_eq_secant_on {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) {z : ℝ}
    (hz : z ∈ Set.Icc (B.zNeg i.succ) (B.zNeg i.castSucc)) :
    barPhiLeft B z = outerSlopeLeft B i * z + outerInterceptLeft B i := by
  have hcdf_le : cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) ≤
      outerSlopeLeft B i * z + outerInterceptLeft B i := by
    have h1 := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (B.zNeg_last_le_zNeg i.succ)
    have h2 : outerSlopeLeft B i * B.zNeg i.succ + outerInterceptLeft B i ≤
        outerSlopeLeft B i * z + outerInterceptLeft B i := by
      gcongr
      · exact (outerSlopeLeft_pos B i).le
      · exact hz.1
    rw [outerLeft_line_at_succ] at h2; exact h1.trans h2
  have hsup_eq : Finset.univ.sup' ⟨⟨0, B.hL⟩, Finset.mem_univ _⟩
      (fun j : Fin L ↦ outerSlopeLeft B j * z + outerInterceptLeft B j) =
      outerSlopeLeft B i * z + outerInterceptLeft B i := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (Finset.le_sup'
      (fun j : Fin L ↦ outerSlopeLeft B j * z + outerInterceptLeft B j) (Finset.mem_univ i))
    have hj_end : ∀ w : Fin (L + 1),
        outerSlopeLeft B j * B.zNeg w + outerInterceptLeft B j ≤
          cdf (gaussianReal 0 1) (B.zNeg w) := fun w ↦ by
      rw [outerLeft_line_eq]
      rcases le_or_gt w j.castSucc with hw_le | hw_gt
      · exact convexOn_secant_le_of_ge convexOn_cdf_gaussianReal_zero_one
          (B.zNeg_nonpos j.succ) (B.zNeg_nonpos w) (B.zNeg_succ_lt_castSucc j)
          (B.strictAnti_zNeg.antitone hw_le)
      · exact convexOn_secant_le_of_le convexOn_cdf_gaussianReal_zero_one
          (B.zNeg_nonpos w) (B.zNeg_nonpos j.castSucc)
          (B.strictAnti_zNeg.antitone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hw_gt)))
          (B.zNeg_succ_lt_castSucc j)
    exact affine_le_on_Icc hz ((outerLeft_line_at_succ B i).symm ▸ hj_end i.succ)
      ((outerLeft_line_at_castSucc B i).symm ▸ hj_end i.castSucc)
  rw [barPhiLeft, hsup_eq, max_eq_right hcdf_le]

private lemma barPhiLeft_zero {L R : ℕ} (B : ValidBreakpoints L R) : barPhiLeft B 0 = 1 / 2 := by
  let i0 : Fin L := ⟨0, B.hL⟩
  have hcast : B.zNeg i0.castSucc = 0 := by simpa [i0] using B.zNeg_zero
  rw [barPhiLeft_eq_secant_on B i0 ⟨B.zNeg_nonpos i0.succ, hcast.ge⟩, ← hcast,
    outerLeft_line_at_castSucc, hcast, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]

private lemma barPhiRight_zero {L R : ℕ} (B : ValidBreakpoints L R) :
    barPhiRight B 0 = 1 / 2 := by
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (R + 1) ↦ outerSlopeRight B i * 0 + outerInterceptRight B i) = 1 / 2 := by
    refine le_antisymm ((Finset.inf'_le (fun i : Fin (R + 1) ↦
        outerSlopeRight B i * 0 + outerInterceptRight B i) (Finset.mem_univ 0)).trans_eq
      (by simp [outerInterceptRight_def, B.zPos_zero, TauCeti.Probability.cdf_gaussianReal_self]))
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    have htan := cdf_le_tangent_of_nonneg (B.zPos_nonneg i) le_rfl
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at htan
    rw [outerInterceptRight_def, outerSlopeRight_def]; linarith
  rw [barPhiRight, hinf]; norm_num

@[simp]
theorem barPhi_zero {L R : ℕ} (B : ValidBreakpoints L R) : barPhi B 0 = 1 / 2 := by
  rw [barPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact barPhiRight_zero B

theorem barPhi_le_one {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : barPhi B z ≤ 1 := by
  rw [barPhi_def]
  split_ifs with hz
  · exact min_le_left _ _
  · refine max_le (cdf_le_one _ _) (Finset.sup'_le _ _ fun i _ ↦ ?_)
    have h1 : outerSlopeLeft B i * z + outerInterceptLeft B i ≤
        outerSlopeLeft B i * 0 + outerInterceptLeft B i := by
      gcongr
      · exact (outerSlopeLeft_pos B i).le
      · exact le_of_not_ge hz
    have h2 : outerSlopeLeft B i * 0 + outerInterceptLeft B i ≤ cdf (gaussianReal 0 1) 0 := by
      rw [outerLeft_line_eq]
      exact convexOn_secant_le_of_ge convexOn_cdf_gaussianReal_zero_one
        (B.zNeg_nonpos i.succ) le_rfl (B.zNeg_succ_lt_castSucc i) (B.zNeg_nonpos i.castSucc)
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h2; linarith

theorem cdf_le_barPhi {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) :
    cdf (gaussianReal 0 1) z ≤ barPhi B z := by
  rw [barPhi_def]
  split_ifs with hz
  · refine le_min (cdf_le_one _ _) (Finset.le_inf' _ _ fun i _ ↦ ?_)
    have htan := cdf_le_tangent_of_nonneg (B.zPos_nonneg i) hz
    rw [outerInterceptRight_def, outerSlopeRight_def]; linarith
  · by_cases hlast : z ≤ B.zNeg (Fin.last L)
    · exact ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hlast).trans
        (le_max_left _ _)
    · obtain ⟨i, hi⟩ := B.exists_zNeg_Icc (lt_of_not_ge hlast).le (lt_of_not_ge hz).le
      refine le_trans ?_ ((Finset.le_sup' (fun j : Fin L ↦
        outerSlopeLeft B j * z + outerInterceptLeft B j) (Finset.mem_univ i)).trans
        (le_max_right _ _))
      rw [outerLeft_line_eq]
      exact convexOn_le_secant_Icc convexOn_cdf_gaussianReal_zero_one
        (B.zNeg_nonpos i.succ) (B.zNeg_nonpos i.castSucc) (B.zNeg_succ_lt_castSucc i) hi

theorem zero_lt_barPhi {L R : ℕ} (B : ValidBreakpoints L R) (z : ℝ) : 0 < barPhi B z :=
  (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).trans_le (cdf_le_barPhi B z)

theorem barPhi_eq_cdf_zNeg_last_of_le {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz : z ≤ B.zNeg (Fin.last L)) :
    barPhi B z = cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) := by
  rw [barPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (hz.trans_lt B.zNeg_last_neg))]
  refine max_eq_left (Finset.sup'_le _ _ fun i _ ↦ ?_)
  have h1 : outerSlopeLeft B i * z + outerInterceptLeft B i ≤
      outerSlopeLeft B i * B.zNeg (Fin.last L) + outerInterceptLeft B i := by
    gcongr; exact (outerSlopeLeft_pos B i).le
  have h2 : outerSlopeLeft B i * B.zNeg (Fin.last L) + outerInterceptLeft B i ≤
      cdf (gaussianReal 0 1) (B.zNeg (Fin.last L)) := by
    rw [outerLeft_line_eq]
    exact convexOn_secant_le_of_le convexOn_cdf_gaussianReal_zero_one
      (B.zNeg_nonpos (Fin.last L)) (B.zNeg_nonpos i.castSucc)
      (B.zNeg_last_le_zNeg i.succ) (B.zNeg_succ_lt_castSucc i)
  exact h1.trans h2

theorem barPhi_at_zPos_last {L R : ℕ} (B : ValidBreakpoints L R) :
    barPhi B (B.zPos (Fin.last R)) = cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) := by
  refine le_antisymm ?_ (cdf_le_barPhi B (B.zPos (Fin.last R)))
  rw [barPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd B.zPos_last_pos.le h]
  refine (min_le_right _ _).trans ((Finset.inf'_le (fun i : Fin (R + 1) ↦
    outerSlopeRight B i * B.zPos (Fin.last R) + outerInterceptRight B i)
    (Finset.mem_univ (Fin.last R))).trans_eq (by simp [outerInterceptRight_def]))

theorem barPhi_at_zPos_last_lt_one {L R : ℕ} (B : ValidBreakpoints L R) :
    barPhi B (B.zPos (Fin.last R)) < 1 := by
  rw [barPhi_at_zPos_last]; exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _

theorem barPhi_eq_one_of_ge {L R : ℕ} (B : ValidBreakpoints L R) {z : ℝ}
    (hz : B.zPos (Fin.last R) +
      (1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R))) /
        gaussianPDFReal 0 1 (B.zPos (Fin.last R)) ≤ z) :
    barPhi B z = 1 := by
  have hφR_pos : 0 < gaussianPDFReal 0 1 (B.zPos (Fin.last R)) :=
    gaussianPDFReal_pos 0 1 _ one_ne_zero
  have hzR_le : B.zPos (Fin.last R) ≤ z := le_trans (le_add_of_nonneg_right
    (div_nonneg (sub_nonneg.mpr (cdf_le_one _ _)) hφR_pos.le)) hz
  rw [barPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd (B.zPos_last_pos.le.trans hzR_le) h]
  refine min_eq_left (Finset.le_inf' _ _ fun i _ ↦ ?_)
  have hmul : 1 - cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤
      gaussianPDFReal 0 1 (B.zPos (Fin.last R)) * (z - B.zPos (Fin.last R)) := by
    rw [← div_le_iff₀' hφR_pos]; linarith
  have htanR : 1 ≤ outerSlopeRight B (Fin.last R) * z + outerInterceptRight B (Fin.last R) := by
    rw [outerInterceptRight_def, outerSlopeRight_def]; linarith
  have hRi_at_zR : cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) ≤
      outerSlopeRight B i * B.zPos (Fin.last R) + outerInterceptRight B i := by
    have h := cdf_le_tangent_of_nonneg (B.zPos_nonneg i) B.zPos_last_pos.le
    rw [outerInterceptRight_def, outerSlopeRight_def]; linarith
  have hslope : outerSlopeRight B (Fin.last R) ≤ outerSlopeRight B i :=
    gaussianPDFReal_zero_one_antitoneOn (B.zPos_nonneg i) B.zPos_last_pos.le
      (B.zPos_le_zPos_last i)
  have hdiff : outerSlopeRight B (Fin.last R) * (z - B.zPos (Fin.last R)) ≤
      outerSlopeRight B i * (z - B.zPos (Fin.last R)) :=
    mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hzR_le)
  have hlast_eq : outerSlopeRight B (Fin.last R) * B.zPos (Fin.last R) +
      outerInterceptRight B (Fin.last R) = cdf (gaussianReal 0 1) (B.zPos (Fin.last R)) := by
    simp [outerInterceptRight_def]
  linarith

theorem barPhi_eq_secant_on {L R : ℕ} (B : ValidBreakpoints L R) (i : Fin L) {z : ℝ}
    (hz : z ∈ Set.Icc (B.zNeg i.succ) (B.zNeg i.castSucc)) :
    barPhi B z = outerSlopeLeft B i * z + outerInterceptLeft B i := by
  rcases eq_or_lt_of_le (hz.2.trans (B.zNeg_nonpos i.castSucc)) with rfl | hz_neg
  · have hleft := barPhiLeft_eq_secant_on B i hz
    rw [barPhiLeft_zero] at hleft; rw [barPhi_zero, ← hleft]
  · rw [barPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz_neg)]
    exact barPhiLeft_eq_secant_on B i hz

theorem monotone_barPhi {L R : ℕ} (B : ValidBreakpoints L R) : Monotone (barPhi B) :=
  monotone_if_nonneg
    (fun _ _ hxy ↦ max_le_max le_rfl
      (monotone_finset_sup'_affine _ (fun i _ ↦ (outerSlopeLeft_pos B i).le) hxy))
    (fun _ _ hxy ↦ min_le_min le_rfl
      (monotone_finset_inf'_affine _ (fun i _ ↦ (outerSlopeRight_pos B i).le) hxy))
    ((barPhiLeft_zero B).trans (barPhiRight_zero B).symm)

theorem continuous_barPhi {L R : ℕ} (B : ValidBreakpoints L R) : Continuous (barPhi B) :=
  continuous_if_nonneg
    (continuous_const.max (continuous_finset_sup' _ _ fun _ _ ↦ by fun_prop))
    (continuous_const.min (continuous_finset_inf' _ _ fun _ _ ↦ by fun_prop))
    ((barPhiLeft_zero B).trans (barPhiRight_zero B).symm)

end Papers.arxiv_2511_16960
