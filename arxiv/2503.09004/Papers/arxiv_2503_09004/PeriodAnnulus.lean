module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.System
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Period Annulus Parameterization of System `(1.6)`

This module establishes the geometry of the period annulus
`Γ_h = {(x, y) : x < 0, H(x, y) = h}` for `h > 0` around the isochronous center `(-1, 0)` of
system `(1.6)` in Jihua Yang and Qipeng Zhang (`arXiv:2503.09004`):

1. **Interval endpoints `u(h)` and `1 / u(h)`** and the inverse energy map
   `h(u) = (1 - u²)² / (16 u²)`, proving `StrictAntiOn uOfH (Ioi 0)`, `StrictAntiOn hOfU (Ioo 0 1)`,
   and the quartic radicand factorization `-t⁴ + (16h + 2) t² - 1 = (t² - u²)(u⁻² - t²)`.
2. **Weighted polar parameterization `(polarRadius θ h, polarPoint θ h)`** solving
   `H(-1 + 2 r cos θ, r sin θ) = h`, proving `firstIntegralH (polarPoint θ h) = h`, boundary
   endpoints at `θ = 0, π`, symmetry `θ ↦ 2π - θ`, `2π`-periodicity, and unique parametrization
   on `[0, 2π)`.

## Main declarations

* `uOfH`, `hOfU`, `radicand`, `polarRadius`, `polarPoint`
* `uOfH_eq_sub`, `hOfU_uOfH`, `uOfH_hOfU`, `strictAntiOn_hOfU`, `strictAntiOn_uOfH`,
  `hasDerivAt_uOfH`
* `firstIntegralH_polarPoint`, `exists_unique_polarPoint_of_firstIntegralH`

## Source correspondence

* `main.tex`: Sections 1–2 (`Γ_h`, `u`, `h`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Real Set
open scoped Topology

namespace Papers.arxiv_2503_09004

section PeriodAnnulus

/-- The inner `x`-endpoint magnitude `u(h) = √(8h + 1 - 4√(4h² + h)) ∈ (0, 1)` of `Γ_h`. -/
def uOfH (h : ℝ) : ℝ :=
  Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h))

lemma uOfH_def (h : ℝ) :
    uOfH h = Real.sqrt (8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h)) := by
  rw [uOfH]

/-- The energy parameter `h(u) = (1 - u²)² / (16 u²)` as a function of `u ∈ (0, 1)`. -/
def hOfU (u : ℝ) : ℝ :=
  (1 - u ^ 2) ^ 2 / (16 * u ^ 2)

lemma hOfU_def (u : ℝ) : hOfU u = (1 - u ^ 2) ^ 2 / (16 * u ^ 2) := by
  rw [hOfU]

/-- Quartic radicand `-t⁴ + (16h + 2)t² - 1` defining the upper branch of `Γ_h` (`t = -x`). -/
def radicand (h t : ℝ) : ℝ :=
  -t ^ 4 + (16 * h + 2) * t ^ 2 - 1

lemma radicand_def (h t : ℝ) : radicand h t = -t ^ 4 + (16 * h + 2) * t ^ 2 - 1 := by
  rw [radicand]

/-- Closed-form identity `u(h) = √(4h + 1) - 2√h` for `0 ≤ h`. -/
lemma uOfH_eq_sub {h : ℝ} (hh : 0 ≤ h) :
    uOfH h = Real.sqrt (4 * h + 1) - 2 * Real.sqrt h := by
  have hnn : 0 ≤ Real.sqrt (4 * h + 1) - 2 * Real.sqrt h := by
    rw [sub_nonneg]
    have hle : (2 * Real.sqrt h) ^ 2 ≤ (Real.sqrt (4 * h + 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hh, Real.sq_sqrt (by linarith)]; linarith
    exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hle
  rw [uOfH_def, eq_comm, ← Real.sqrt_sq hnn]
  congr 1
  have h1 : Real.sqrt (4 * h + 1) ^ 2 = 4 * h + 1 := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh
  have h3 : Real.sqrt (4 * h + 1) * Real.sqrt h = Real.sqrt (4 * h ^ 2 + h) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  calc
    (Real.sqrt (4 * h + 1) - 2 * Real.sqrt h) ^ 2
        = Real.sqrt (4 * h + 1) ^ 2 + 4 * Real.sqrt h ^ 2 -
            4 * (Real.sqrt (4 * h + 1) * Real.sqrt h) := by ring
    _ = 8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h) := by rw [h1, h2, h3]; ring

lemma uOfH_pos {h : ℝ} (hh : 0 < h) : 0 < uOfH h := by
  rw [uOfH_eq_sub hh.le, sub_pos]
  have hsq : (2 * Real.sqrt h) ^ 2 < (Real.sqrt (4 * h + 1)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (by linarith)]; linarith
  exact (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp hsq

lemma uOfH_lt_one {h : ℝ} (hh : 0 < h) : uOfH h < 1 := by
  rw [uOfH_eq_sub hh.le, sub_lt_iff_lt_add]
  have hsq : (Real.sqrt (4 * h + 1)) ^ 2 < (1 + 2 * Real.sqrt h) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_pow_two, one_pow, mul_pow, Real.sq_sqrt hh.le]
    linarith [Real.sqrt_pos.mpr hh]
  exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq

lemma inv_uOfH_eq_add {h : ℝ} (hh : 0 ≤ h) :
    (uOfH h)⁻¹ = Real.sqrt (4 * h + 1) + 2 * Real.sqrt h := by
  have hprod : (Real.sqrt (4 * h + 1) - 2 * Real.sqrt h) *
      (Real.sqrt (4 * h + 1) + 2 * Real.sqrt h) = 1 := by
    have h1 : Real.sqrt (4 * h + 1) ^ 2 = 4 * h + 1 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh
    linear_combination h1 - 4 * h2
  rw [uOfH_eq_sub hh]
  exact inv_eq_of_mul_eq_one_right hprod

lemma inv_uOfH_eq_sqrt {h : ℝ} (hh : 0 ≤ h) :
    (uOfH h)⁻¹ = Real.sqrt (8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h)) := by
  rw [inv_uOfH_eq_add hh, eq_comm]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (4 * h + 1) + 2 * Real.sqrt h)]
  congr 1
  have h1 : Real.sqrt (4 * h + 1) ^ 2 = 4 * h + 1 := Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh
  have h3 : Real.sqrt (4 * h + 1) * Real.sqrt h = Real.sqrt (4 * h ^ 2 + h) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have hexp : (Real.sqrt (4 * h + 1) + 2 * Real.sqrt h) ^ 2 =
      8 * h + 1 + 4 * Real.sqrt (4 * h ^ 2 + h) := by
    linear_combination h1 + 4 * h2 + 4 * h3
  exact hexp.symm

lemma hOfU_uOfH {h : ℝ} (hh : 0 < h) : hOfU (uOfH h) = h := by
  have hu_pos := uOfH_pos hh
  have hinv := inv_uOfH_eq_add hh.le
  have hsub := uOfH_eq_sub hh.le
  have hdiff : (uOfH h)⁻¹ - uOfH h = 4 * Real.sqrt h := by linarith
  have hsq : ((uOfH h)⁻¹ - uOfH h) ^ 2 = 16 * h := by
    rw [hdiff, mul_pow, Real.sq_sqrt hh.le]; ring
  rw [hOfU_def]
  have heq : 1 - uOfH h ^ 2 = uOfH h * ((uOfH h)⁻¹ - uOfH h) := by
    calc 1 - uOfH h ^ 2 = uOfH h * (uOfH h)⁻¹ - uOfH h * uOfH h := by
          rw [mul_inv_cancel₀ hu_pos.ne']; ring
      _ = uOfH h * ((uOfH h)⁻¹ - uOfH h) := by ring
  rw [heq, mul_pow, hsq]
  field_simp [hu_pos.ne']

lemma uOfH_hOfU {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : uOfH (hOfU u) = u := by
  have hh0 : 0 ≤ hOfU u := by rw [hOfU_def]; positivity
  rw [uOfH_eq_sub hh0, hOfU_def]
  have h4h1 : 4 * ((1 - u ^ 2) ^ 2 / (16 * u ^ 2)) + 1 = ((1 + u ^ 2) / (2 * u)) ^ 2 := by
    field_simp [hu0.ne']; ring
  have hh_eq : (1 - u ^ 2) ^ 2 / (16 * u ^ 2) = ((1 - u ^ 2) / (4 * u)) ^ 2 := by
    field_simp [hu0.ne']; ring
  have hsub_nn : 0 ≤ (1 - u ^ 2) / (4 * u) := div_nonneg (by nlinarith) (by positivity)
  rw [h4h1, Real.sqrt_sq (by positivity), hh_eq, Real.sqrt_sq hsub_nn]
  field_simp [hu0.ne']; ring

lemma sixteen_mul_add_two_eq {h : ℝ} (hh : 0 < h) :
    16 * h + 2 = (uOfH h ^ 4 + 1) / uOfH h ^ 2 := by
  have hu := uOfH_pos hh
  have h1 : (1 - uOfH h ^ 2) ^ 2 / (16 * uOfH h ^ 2) = h := by
    simpa [hOfU_def] using hOfU_uOfH hh
  field_simp [hu.ne'] at h1 ⊢
  linarith

lemma eight_mul_sqrt_eq {h : ℝ} (hh : 0 < h) :
    8 * Real.sqrt (4 * h ^ 2 + h) = (1 - uOfH h ^ 4) / uOfH h ^ 2 := by
  have hu := uOfH_pos hh
  have h41 : Real.sqrt (4 * h + 1) ^ 2 = 4 * h + 1 := Real.sq_sqrt (by linarith)
  have hh2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hprod : Real.sqrt (4 * h + 1) * Real.sqrt h = Real.sqrt (4 * h ^ 2 + h) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have hpos1 : uOfH h ^ 2 = 8 * h + 1 - 4 * Real.sqrt (4 * h ^ 2 + h) := by
    rw [uOfH_eq_sub hh.le]
    linear_combination h41 + 4 * hh2 - 4 * hprod
  have h16 := sixteen_mul_add_two_eq hh
  rw [eq_div_iff (pow_ne_zero 2 hu.ne')] at h16 ⊢
  calc
    8 * Real.sqrt (4 * h ^ 2 + h) * uOfH h ^ 2
        = 2 * uOfH h ^ 2 * (4 * Real.sqrt (4 * h ^ 2 + h)) := by ring
    _ = 2 * uOfH h ^ 2 * (8 * h + 1 - uOfH h ^ 2) := by rw [hpos1]; ring
    _ = (16 * h + 2) * uOfH h ^ 2 - 2 * uOfH h ^ 4 := by ring
    _ = (uOfH h ^ 4 + 1) - 2 * uOfH h ^ 4 := by rw [h16]
    _ = 1 - uOfH h ^ 4 := by ring

lemma radicand_eq_factor {h : ℝ} (hh : 0 < h) (t : ℝ) :
    radicand h t = (t ^ 2 - uOfH h ^ 2) * ((uOfH h)⁻¹ ^ 2 - t ^ 2) := by
  rw [radicand_def, sixteen_mul_add_two_eq hh]
  have hu := uOfH_pos hh
  field_simp [hu.ne']; ring

lemma radicand_nonneg_on {h t : ℝ} (hh : 0 < h) (ht : t ∈ Icc (uOfH h) (uOfH h)⁻¹) :
    0 ≤ radicand h t := by
  rw [radicand_eq_factor hh t]
  have hu := uOfH_pos hh
  have ht_pos : 0 < t := hu.trans_le ht.1
  have h1 : 0 ≤ t ^ 2 - uOfH h ^ 2 := by nlinarith [ht.1]
  have h2 : 0 ≤ (uOfH h)⁻¹ ^ 2 - t ^ 2 := by nlinarith [ht.2, inv_pos.mpr hu]
  exact mul_nonneg h1 h2

lemma radicand_pos_on {h t : ℝ} (hh : 0 < h) (ht : t ∈ Ioo (uOfH h) (uOfH h)⁻¹) :
    0 < radicand h t := by
  rw [radicand_eq_factor hh t]
  have hu := uOfH_pos hh
  have ht_pos : 0 < t := hu.trans ht.1
  have h1 : 0 < t ^ 2 - uOfH h ^ 2 := by nlinarith [ht.1]
  have h2 : 0 < (uOfH h)⁻¹ ^ 2 - t ^ 2 := by nlinarith [ht.2, inv_pos.mpr hu]
  exact mul_pos h1 h2

/-- `hOfU` is strictly antitone on `(0, 1)`. -/
lemma strictAntiOn_hOfU : StrictAntiOn hOfU (Ioo 0 1) := by
  intro u hu v hv huv
  rw [hOfU_def, hOfU_def]
  have hdiff : (1 - u ^ 2) ^ 2 / (16 * u ^ 2) - (1 - v ^ 2) ^ 2 / (16 * v ^ 2) =
      (v ^ 2 - u ^ 2) * (1 - u ^ 2 * v ^ 2) / (16 * u ^ 2 * v ^ 2) := by
    field_simp [hu.1.ne', hv.1.ne']; ring
  rw [← sub_pos, hdiff]
  have h1 : 0 < v ^ 2 - u ^ 2 := by nlinarith [hu.1, hv.1]
  have huv_lt1 : u * v < 1 := by nlinarith [hu.1, hu.2, hv.1, hv.2]
  have huv_pos : 0 < u * v := mul_pos hu.1 hv.1
  have h2 : 0 < 1 - u ^ 2 * v ^ 2 := by nlinarith
  have hden : 0 < 16 * u ^ 2 * v ^ 2 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hu.1.ne')) (sq_pos_of_ne_zero hv.1.ne')
  exact div_pos (mul_pos h1 h2) hden

/-- `uOfH` is strictly antitone on `(0, ∞)`. -/
lemma strictAntiOn_uOfH : StrictAntiOn uOfH (Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  by_contra hle
  have hle' : uOfH h₁ ≤ uOfH h₂ := not_lt.mp hle
  rcases eq_or_lt_of_le hle' with heq | hgt
  · have := congrArg hOfU heq
    rw [hOfU_uOfH hh₁, hOfU_uOfH hh₂] at this
    linarith
  · have hcontra := strictAntiOn_hOfU ⟨uOfH_pos hh₁, uOfH_lt_one hh₁⟩
      ⟨uOfH_pos hh₂, uOfH_lt_one hh₂⟩ hgt
    rw [hOfU_uOfH hh₁, hOfU_uOfH hh₂] at hcontra
    linarith

lemma hasDerivAt_uOfH {h : ℝ} (hh : 0 < h) :
    HasDerivAt uOfH (-uOfH h / Real.sqrt (4 * h ^ 2 + h)) h := by
  have h4h1 : 0 < 4 * h + 1 := by linarith
  have h1 : HasDerivAt (fun s ↦ Real.sqrt (4 * s + 1)) (4 / (2 * Real.sqrt (4 * h + 1))) h := by
    have hd : HasDerivAt (fun s ↦ 4 * s + 1) 4 h := by
      simpa using ((hasDerivAt_id' h).const_mul 4).add_const 1
    exact hd.sqrt h4h1.ne'
  have h2 : HasDerivAt (fun s ↦ 2 * Real.sqrt s) (2 * (1 / (2 * Real.sqrt h))) h :=
    (Real.hasDerivAt_sqrt hh.ne').const_mul 2
  have hsub := h1.sub h2
  have hev : (fun s ↦ Real.sqrt (4 * s + 1) - 2 * Real.sqrt s) =ᶠ[𝓝 h] uOfH := by
    filter_upwards [Ioi_mem_nhds hh] with s hs
    exact (uOfH_eq_sub hs.le).symm
  refine (hsub.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hprod : Real.sqrt (4 * h + 1) * Real.sqrt h = Real.sqrt (4 * h ^ 2 + h) := by
    rw [← Real.sqrt_mul (by linarith)]; congr 1; ring
  have hne1 : Real.sqrt (4 * h + 1) ≠ 0 := (Real.sqrt_pos.mpr h4h1).ne'
  have hne2 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  rw [uOfH_eq_sub hh.le, ← hprod]
  field_simp [hne1, hne2]; ring

/-- Weighted polar radius `r(θ, h)` of the level set `H(-1 + 2 r cos θ, r sin θ) = h` for
`h > 0`, solving `r(1 - r cos θ)/(1 - 2r cos θ) = √h` with strictly positive denominator. -/
def polarRadius (θ h : ℝ) : ℝ :=
  2 * Real.sqrt h /
    (2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2))

lemma polarRadius_def (θ h : ℝ) :
    polarRadius θ h =
      2 * Real.sqrt h /
        (2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) := by
  rw [polarRadius]

/-- Weighted polar point `(-1 + 2 r(θ, h) cos θ, r(θ, h) sin θ)` on `Γ_h`. -/
def polarPoint (θ h : ℝ) : ℝ × ℝ :=
  (-1 + 2 * polarRadius θ h * Real.cos θ, polarRadius θ h * Real.sin θ)

lemma polarPoint_def (θ h : ℝ) :
    polarPoint θ h =
      (-1 + 2 * polarRadius θ h * Real.cos θ, polarRadius θ h * Real.sin θ) := by
  rw [polarPoint]

lemma polarDenom_pos {θ h : ℝ} (hh : 0 < h) :
    0 < 2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
  have h1 : |2 * Real.sqrt h * Real.cos θ| < Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
    have hsq : |2 * Real.sqrt h * Real.cos θ| ^ 2 <
        (Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (by positivity)]
      linarith
    exact (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  linarith [neg_abs_le (2 * Real.sqrt h * Real.cos θ)]

lemma polarRadius_pos {θ h : ℝ} (hh : 0 < h) : 0 < polarRadius θ h := by
  rw [polarRadius_def]
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hh)) (polarDenom_pos hh)

lemma polarPoint_fst_neg {θ h : ℝ} (hh : 0 < h) : (polarPoint θ h).1 < 0 := by
  rw [polarPoint_def, polarRadius_def]
  have hd := polarDenom_pos (θ := θ) hh
  have hr : 4 * Real.sqrt h * Real.cos θ <
      2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
    have h1 : |2 * Real.sqrt h * Real.cos θ| < Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
      have hsq : |2 * Real.sqrt h * Real.cos θ| ^ 2 <
          (Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)) ^ 2 := by
        rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hh.le, Real.sq_sqrt (by positivity)]
        linarith
      exact (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    linarith [le_abs_self (2 * Real.sqrt h * Real.cos θ)]
  dsimp only
  set D := 2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)
  have heq : -1 + 2 * (2 * Real.sqrt h / D) * Real.cos θ =
      (4 * Real.sqrt h * Real.cos θ - D) / D := by
    field_simp [hd.ne']; ring
  rw [heq]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hr) hd

lemma polarPoint_ne_center {θ h : ℝ} (hh : 0 < h) : polarPoint θ h ≠ (-1, 0) := by
  intro heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  rw [polarPoint_def] at h1 h2
  dsimp only at h1 h2
  have hr := polarRadius_pos (θ := θ) hh
  have hcos : Real.cos θ = 0 := by
    have hmul : 2 * polarRadius θ h * Real.cos θ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hsin : Real.sin θ = 0 := (mul_eq_zero.mp h2).resolve_left hr.ne'
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma polarDenom_quad_eq {s c h D : ℝ} (hh : 0 ≤ h) (hs2 : s ^ 2 = h)
    (hD_eq : D = 2 * s * c + 1 + Real.sqrt (1 + 4 * h * c ^ 2)) :
    D ^ 2 - 2 * (2 * s * c + 1) * D + 4 * c * s = 0 := by
  have hrad2 : Real.sqrt (1 + 4 * h * c ^ 2) ^ 2 = 1 + 4 * h * c ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hD_quad : (D - (2 * s * c + 1)) ^ 2 = 1 + 4 * h * c ^ 2 := by
    rw [show D - (2 * s * c + 1) = Real.sqrt (1 + 4 * h * c ^ 2) by linarith]
    exact hrad2
  linear_combination hD_quad - (4 * c ^ 2) * hs2

private lemma polarRadius_quad {θ h : ℝ} (hh : 0 < h) :
    Real.cos θ * (polarRadius θ h) ^ 2 -
      (2 * Real.cos θ * Real.sqrt h + 1) * polarRadius θ h + Real.sqrt h = 0 := by
  set D := 2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)
  have hD : 0 < D := polarDenom_pos hh
  have hD_rel := polarDenom_quad_eq hh.le (Real.sq_sqrt hh.le)
    (show D = 2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) from rfl)
  rw [polarRadius_def]
  change Real.cos θ * (2 * Real.sqrt h / D) ^ 2 -
      (2 * Real.cos θ * Real.sqrt h + 1) * (2 * Real.sqrt h / D) + Real.sqrt h = 0
  field_simp [hD.ne']
  linear_combination Real.sqrt h * hD_rel

/-- Every point on the polar curve lies on the level set `H(x, y) = h`. -/
theorem firstIntegralH_polarPoint {θ h : ℝ} (hh : 0 < h) :
    firstIntegralH (polarPoint θ h).1 (polarPoint θ h).2 = h := by
  set r := polarRadius θ h
  set c := Real.cos θ
  set s := Real.sqrt h
  have hs2 : s ^ 2 = h := Real.sq_sqrt hh.le
  have hquad : c * r ^ 2 - (2 * c * s + 1) * r + s = 0 := polarRadius_quad hh
  have hrel : r * (1 - c * r) = s * (1 - 2 * c * r) := by linarith
  have hx_ne : (polarPoint θ h).1 ≠ 0 := (polarPoint_fst_neg hh).ne
  rw [firstIntegralH_eq_div hx_ne, polarPoint_def]
  have hsum : ((-1 + 2 * r * c + 1) ^ 2 + 4 * (r * Real.sin θ) ^ 2) = 4 * r ^ 2 := by
    calc
      (-1 + 2 * r * c + 1) ^ 2 + 4 * (r * Real.sin θ) ^ 2
          = 4 * r ^ 2 * (Real.sin θ ^ 2 + c ^ 2) := by ring
      _ = 4 * r ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
  have hnum_eq :
      (-1 + 2 * r * c - 1) ^ 2 * ((-1 + 2 * r * c + 1) ^ 2 + 4 * (r * Real.sin θ) ^ 2) =
        16 * r ^ 2 * (1 - c * r) ^ 2 := by
    rw [hsum]; ring
  have hden_eq : 16 * (-1 + 2 * r * c) ^ 2 = 16 * (1 - 2 * c * r) ^ 2 := by ring
  dsimp only
  rw [hnum_eq, hden_eq]
  have hden_pos : 0 < 1 - 2 * c * r := by
    have := polarPoint_fst_neg (θ := θ) hh
    rw [polarPoint_def] at this; dsimp only at this; linarith
  have hrel2 : (r * (1 - c * r)) ^ 2 = h * (1 - 2 * c * r) ^ 2 := by
    rw [hrel, mul_pow, hs2]
  rw [div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hden_pos.ne'))]
  linear_combination 16 * hrel2

/-- Exact polar endpoints at `θ = 0` (`(-u(h), 0)`) and `θ = π` (`(-1/u(h), 0)`). -/
lemma polarPoint_zero {h : ℝ} (hh : 0 < h) : polarPoint 0 h = (-uOfH h, 0) := by
  rw [polarPoint_def, Real.cos_zero, Real.sin_zero, mul_zero, polarRadius_def, Real.cos_zero,
    one_pow, mul_one, mul_one, mul_one]
  refine Prod.ext ?_ rfl
  have hd : 0 < 2 * Real.sqrt h + 1 + Real.sqrt (1 + 4 * h) := by positivity
  have hu : uOfH h = Real.sqrt (1 + 4 * h) - 2 * Real.sqrt h := by
    rw [uOfH_eq_sub hh.le, add_comm]
  rw [hu]
  have hsq : Real.sqrt (1 + 4 * h) ^ 2 = 1 + 4 * h := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  field_simp [hd.ne']
  linear_combination hsq - 4 * hs2

lemma polarPoint_pi {h : ℝ} (hh : 0 < h) : polarPoint π h = (-(uOfH h)⁻¹, 0) := by
  rw [polarPoint_def, Real.cos_pi, Real.sin_pi, mul_zero, polarRadius_def, Real.cos_pi,
    neg_one_sq, mul_one, mul_neg_one, mul_neg_one]
  refine Prod.ext ?_ rfl
  have h4 : (1 : ℝ) + 4 * h = 4 * h + 1 := by ring
  dsimp only
  rw [h4]
  set D := -(2 * Real.sqrt h) + 1 + Real.sqrt (4 * h + 1)
  have hd : 0 < D := by
    have h0 := polarDenom_pos (θ := π) hh
    rw [Real.cos_pi, neg_one_sq, mul_one, mul_neg_one, h4] at h0
    simpa [D] using h0
  rw [inv_uOfH_eq_add hh.le]
  have hsq : Real.sqrt (4 * h + 1) ^ 2 = 4 * h + 1 := Real.sq_sqrt (by linarith)
  have hs2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  change -1 + -(2 * (2 * Real.sqrt h / D)) = -(Real.sqrt (4 * h + 1) + 2 * Real.sqrt h)
  field_simp [hd.ne']
  linear_combination hsq - 4 * hs2

lemma polarPoint_two_pi_sub (θ h : ℝ) :
    polarPoint (2 * π - θ) h = ((polarPoint θ h).1, -(polarPoint θ h).2) := by
  simp only [polarPoint_def, polarRadius_def, Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg]

lemma polarPoint_periodic (h : ℝ) : Function.Periodic (polarPoint · h) (2 * π) := fun θ ↦ by
  simp only [polarPoint_def, polarRadius_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma polarRadius_sign_identity {θ h : ℝ} (hh : 0 < h) :
    2 * Real.cos θ * polarRadius θ h - (2 * Real.cos θ * Real.sqrt h + 1) =
      -Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
  set D := 2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)
  have hD_pos : 0 < D := polarDenom_pos hh
  have hrad2 : Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) ^ 2 = 1 + 4 * h * Real.cos θ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  rw [polarRadius_def]
  change 2 * Real.cos θ * (2 * Real.sqrt h / D) - (2 * Real.cos θ * Real.sqrt h + 1) =
    -Real.sqrt (1 + 4 * h * Real.cos θ ^ 2)
  field_simp [hD_pos.ne']
  have hrad_comm : 1 + Real.cos θ ^ 2 * 4 * h = 1 + 4 * h * Real.cos θ ^ 2 := by ring
  rw [hrad_comm]
  have hD_eq : D = 2 * Real.sqrt h * Real.cos θ + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := rfl
  linear_combination (2 * Real.sqrt h * Real.cos θ + 1) * hD_eq +
    Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) * hD_eq + hrad2 - (4 * Real.cos θ ^ 2) * hs2

/-- Every point `(x, y)` in `{x < 0}` with `H(x, y) = h > 0` lies on the polar parameterization
at a unique angle `θ ∈ [0, 2π)`. -/
theorem exists_unique_polarPoint_of_firstIntegralH {x y h : ℝ} (hh : 0 < h) (hx : x < 0)
    (hH : firstIntegralH x y = h) :
    ∃! θ ∈ Ico 0 (2 * π), polarPoint θ h = (x, y) := by
  set X : ℝ := (x + 1) / 2
  set r0 : ℝ := Real.sqrt (X ^ 2 + y ^ 2)
  have hxy_ne : (x, y) ≠ (-1, 0) := by
    intro heq
    have hx1 : x = -1 := congrArg Prod.fst heq
    have hy0 : y = 0 := congrArg Prod.snd heq
    rw [hx1, hy0, firstIntegralH_center] at hH
    linarith
  have hr0_pos : 0 < r0 := by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle
    have hX0 : X = 0 := by
      have : X ^ 2 ≤ 0 := by linarith [sq_nonneg y]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have hy0 : y = 0 := by
      have : y ^ 2 ≤ 0 := by linarith [sq_nonneg X]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    have hx_eq : x = -1 := by dsimp only [X] at hX0; linarith
    exact hxy_ne (Prod.ext hx_eq hy0)
  have hc_le : |X / r0| ≤ 1 := by
    rw [abs_div, abs_of_pos hr0_pos, div_le_one hr0_pos]
    calc |X| = Real.sqrt (X ^ 2) := (Real.sqrt_sq_eq_abs X).symm
      _ ≤ Real.sqrt (X ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hcs_sq : (X / r0) ^ 2 + (y / r0) ^ 2 = 1 := by
    have hr0_sq : r0 ^ 2 = X ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hr0_pos.ne']; linarith
  have hex : ∃ θ ∈ Ico 0 (2 * π), Real.cos θ = X / r0 ∧ Real.sin θ = y / r0 := by
    by_cases hy0 : 0 ≤ y
    · refine ⟨Real.arccos (X / r0), ⟨Real.arccos_nonneg _,
          (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩,
        Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2, ?_⟩
      rw [Real.sin_arccos]
      have hsq : Real.sqrt (1 - (X / r0) ^ 2) ^ 2 = (y / r0) ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith [sq_nonneg (y / r0)])]; linarith
      exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hy0 hr0_pos.le)).mp hsq
    · have hy_neg : y < 0 := not_le.mp hy0
      set α := Real.arccos (X / r0)
      have hα0 : 0 < α := by
        refine Real.arccos_pos.mpr ?_
        by_contra hge
        have h1 : X / r0 = 1 := le_antisymm (abs_le.mp hc_le).2 (not_lt.mp hge)
        rw [h1, one_pow] at hcs_sq
        have hyz : y / r0 = 0 := sq_eq_zero_iff.mp (by linarith)
        exact hy_neg.ne ((div_eq_zero_iff.mp hyz).resolve_right hr0_pos.ne')
      have hα_lt_pi : α < π := by
        refine Real.arccos_lt_pi.mpr ?_
        by_contra hle
        have hm1 : X / r0 = -1 := le_antisymm (not_lt.mp hle) (abs_le.mp hc_le).1
        rw [hm1, neg_one_sq] at hcs_sq
        have hyz : y / r0 = 0 := sq_eq_zero_iff.mp (by linarith)
        exact hy_neg.ne ((div_eq_zero_iff.mp hyz).resolve_right hr0_pos.ne')
      refine ⟨2 * π - α, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_, ?_⟩
      · rw [Real.cos_two_pi_sub, Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2]
      · rw [Real.sin_two_pi_sub, Real.sin_arccos]
        have hsq : Real.sqrt (1 - (X / r0) ^ 2) ^ 2 = (-(y / r0)) ^ 2 := by
          rw [Real.sq_sqrt (by nlinarith [sq_nonneg (y / r0)])]; linarith
        have hpos_neg : 0 ≤ -(y / r0) :=
          neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hy_neg.le hr0_pos.le)
        have hsq_eq := (sq_eq_sq₀ (Real.sqrt_nonneg _) hpos_neg).mp hsq
        linarith
  obtain ⟨θ, hθ_mem, hθ_cos, hθ_sin⟩ := hex
  have hr_eq : polarRadius θ h = r0 := by
    have hH' := firstIntegralH_eq_div hx.ne y
    rw [hH] at hH'
    have hsum : (x + 1) ^ 2 + 4 * y ^ 2 = 4 * r0 ^ 2 := by
      have : r0 ^ 2 = X ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
      dsimp only [X] at this; linarith
    have hx_sub : x - 1 = 2 * (r0 * Real.cos θ - 1) := by
      rw [hθ_cos]; dsimp only [X]; field_simp [hr0_pos.ne']; ring
    have hx_eq : x = -(1 - 2 * r0 * Real.cos θ) := by
      rw [hθ_cos]; dsimp only [X]; field_simp [hr0_pos.ne']; ring
    have hden_pos : 0 < 1 - 2 * r0 * Real.cos θ := by linarith
    have hr1 : 1 - r0 * Real.cos θ > 0 := by linarith
    have hquad_pos : (r0 * (1 - r0 * Real.cos θ) / (1 - 2 * r0 * Real.cos θ)) ^ 2 = h := by
      have hnum : (x - 1) ^ 2 * ((x + 1) ^ 2 + 4 * y ^ 2) =
          16 * r0 ^ 2 * (1 - r0 * Real.cos θ) ^ 2 := by
        rw [hsum, hx_sub]; ring
      have hden : 16 * x ^ 2 = 16 * (1 - 2 * r0 * Real.cos θ) ^ 2 := by
        rw [hx_eq]; ring
      have hh' : h = (r0 * (1 - r0 * Real.cos θ) / (1 - 2 * r0 * Real.cos θ)) ^ 2 := by
        rw [hH', hnum, hden]; field_simp [hden_pos.ne']
      exact hh'.symm
    have hsq_r : r0 * (1 - r0 * Real.cos θ) / (1 - 2 * r0 * Real.cos θ) = Real.sqrt h :=
      (sq_eq_sq₀ (div_nonneg (mul_nonneg hr0_pos.le hr1.le) hden_pos.le)
        (Real.sqrt_nonneg _)).mp (by rw [hquad_pos, Real.sq_sqrt hh.le])
    have hquad_r0 : Real.cos θ * r0 ^ 2 - (2 * Real.cos θ * Real.sqrt h + 1) * r0 +
        Real.sqrt h = 0 := by
      rw [div_eq_iff hden_pos.ne'] at hsq_r; linarith
    have hquad_rp := polarRadius_quad (θ := θ) hh
    have hdiff : (r0 - polarRadius θ h) * (Real.cos θ * (r0 + polarRadius θ h) -
        (2 * Real.cos θ * Real.sqrt h + 1)) = 0 := by
      linear_combination hquad_r0 - hquad_rp
    rcases mul_eq_zero.mp hdiff with hzero | hother
    · linarith
    · exfalso
      have hcomp_rp := polarRadius_sign_identity (θ := θ) hh
      have hpos_r0 : 2 * Real.cos θ * r0 - (2 * Real.cos θ * Real.sqrt h + 1) =
          Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
        linarith
      have hrad_pos : 0 < Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have h2rc : 2 * Real.cos θ * r0 < 1 := by linarith
      rcases le_or_gt 0 (Real.cos θ) with hc0 | hc0
      · have : 0 ≤ 2 * Real.cos θ * Real.sqrt h := by positivity
        linarith
      · have : 2 * Real.cos θ * r0 < 0 := by nlinarith
        have : 2 * Real.cos θ * r0 =
            2 * Real.cos θ * Real.sqrt h + 1 + Real.sqrt (1 + 4 * h * Real.cos θ ^ 2) := by
          linarith
        nlinarith [mul_neg_of_neg_of_pos hc0 (Real.sqrt_pos.mpr hh)]
  refine ⟨θ, ⟨hθ_mem, ?_⟩, fun θ' ⟨hθ'_mem, hθ'_pt⟩ ↦ ?_⟩
  · rw [polarPoint_def, hr_eq, hθ_cos, hθ_sin]
    exact Prod.ext (by dsimp only [X]; field_simp [hr0_pos.ne']; ring)
      (by field_simp [hr0_pos.ne'])
  · have hpts : polarPoint θ' h = polarPoint θ h := by
      rw [hθ'_pt, polarPoint_def, hr_eq, hθ_cos, hθ_sin]
      exact Prod.ext (by dsimp only [X]; field_simp [hr0_pos.ne']; ring)
        (by field_simp [hr0_pos.ne'])
    have hcos_eq : Real.cos θ' = Real.cos θ := by
      have h1 := congrArg Prod.fst hpts
      have h2 := congrArg Prod.snd hpts
      rw [polarPoint_def, polarPoint_def] at h1 h2
      dsimp only at h1 h2
      have hrp := polarRadius_pos (θ := θ) hh
      have hrp' := polarRadius_pos (θ := θ') hh
      have hrc : polarRadius θ' h * Real.cos θ' = polarRadius θ h * Real.cos θ := by linarith
      have hrs : polarRadius θ' h * Real.sin θ' = polarRadius θ h * Real.sin θ := h2
      have hsq : (polarRadius θ' h) ^ 2 = (polarRadius θ h) ^ 2 := by
        calc
          (polarRadius θ' h) ^ 2
              = (polarRadius θ' h * Real.cos θ') ^ 2 + (polarRadius θ' h * Real.sin θ') ^ 2 := by
                  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
          _ = (polarRadius θ h * Real.cos θ) ^ 2 + (polarRadius θ h * Real.sin θ) ^ 2 := by
                  rw [hrc, hrs]
          _ = (polarRadius θ h) ^ 2 := by
                  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      have hr_eq' : polarRadius θ' h = polarRadius θ h :=
        (sq_eq_sq₀ hrp'.le hrp.le).mp hsq
      rw [hr_eq'] at hrc
      exact mul_left_cancel₀ hrp.ne' hrc
    have hsin_eq : Real.sin θ' = Real.sin θ := by
      have h2 := congrArg Prod.snd hpts
      rw [polarPoint_def, polarPoint_def] at h2
      dsimp only at h2
      have hrp := polarRadius_pos (θ := θ) hh
      have hr_eq' : polarRadius θ' h = polarRadius θ h := by
        rw [polarRadius_def, polarRadius_def, hcos_eq]
      rw [hr_eq'] at h2
      exact mul_left_cancel₀ hrp.ne' h2
    rcases le_or_gt θ π with hθ_le | hθ_gt
    · have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 hθ_le
      have hθ'_le : θ' ≤ π := by
        by_contra hgt
        have hgt' : π < θ' := not_le.mp hgt
        have hsin_neg : Real.sin θ' < 0 := by
          have hp : Real.sin (θ' - π) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ'_mem.2])
          have hsub : Real.sin θ' = -Real.sin (θ' - π) := by simp [Real.sin_sub_pi]
          linarith
        linarith
      calc θ' = Real.arccos (Real.cos θ') := (Real.arccos_cos hθ'_mem.1 hθ'_le).symm
        _ = Real.arccos (Real.cos θ) := by rw [hcos_eq]
        _ = θ := Real.arccos_cos hθ_mem.1 hθ_le
    · have hsin_neg : Real.sin θ < 0 := by
        have hp : Real.sin (θ - π) > 0 :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hθ_mem.2])
        have hsub : Real.sin θ = -Real.sin (θ - π) := by simp [Real.sin_sub_pi]
        linarith
      have hθ'_gt : π < θ' := by
        by_contra hle
        have hsin_nn : 0 ≤ Real.sin θ' :=
          Real.sin_nonneg_of_nonneg_of_le_pi hθ'_mem.1 (not_lt.mp hle)
        linarith
      have h1 : Real.arccos (Real.cos (2 * π - θ')) = 2 * π - θ' :=
        Real.arccos_cos (by linarith [hθ'_mem.2]) (by linarith)
      have h2 : Real.arccos (Real.cos (2 * π - θ)) = 2 * π - θ :=
        Real.arccos_cos (by linarith [hθ_mem.2]) (by linarith)
      have hcos2 : Real.cos (2 * π - θ') = Real.cos (2 * π - θ) := by
        simp [Real.cos_two_pi_sub, hcos_eq]
      linarith [h1, h2, congrArg Real.arccos hcos2]

end PeriodAnnulus

end Papers.arxiv_2503_09004
