module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas, Monika Pandey,
"The Complex-Step Integral Transform", arXiv:2512.09459 (v1), https://arxiv.org/abs/2512.09459.
Original paper copyright (c) 2025 Rafael Abreu, Stephanie Durand, Jochen Kamm, Christine Thomas,
Monika Pandey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Complex-Step Integral Transform: Core Definitions and Domains

This module introduces the complex rectangular and segment domains and the integral-transform
operators of Section 2 of Abreu, Durand, Kamm, Thomas, and Pandey,
*The Complex-Step Integral Transform* (`arXiv:2512.09459v1`), together with the analyticity and
holomorphic derivative helpers used in the existence, error-bound, and invariance theorems.

## Main declarations

* **Domains**:
  - `Papers.arxiv_2512_09459.csitRect`, `Papers.arxiv_2512_09459.csitRect_eq_image`:
    symmetric upper rectangle
    $\Omega_{H,Z}(x) = \{ x + \eta + i\tau : -H \le \eta \le H,\; 0 \le \tau \le Z \}$.
  - `Papers.arxiv_2512_09459.csitOneSidedRect`,
    `Papers.arxiv_2512_09459.csitOneSidedRect_eq_image`: one-sided upper rectangle
    $\{ x + \eta + i\tau : 0 \le \eta \le H,\; 0 \le \tau \le Z \}$.
  - `Papers.arxiv_2512_09459.csitSingleSeg`, `Papers.arxiv_2512_09459.csitSingleSeg_eq_image`,
    `Papers.arxiv_2512_09459.csitSingleSeg_subset_csitRect`: vertical segment
    $\{ x + i\tau : 0 \le \tau \le Z \}$.
  - `Papers.arxiv_2512_09459.csitSymRect`,
    `Papers.arxiv_2512_09459.csitRect_subset_csitSymRect`,
    `Papers.arxiv_2512_09459.conj_mem_csitSymRect_iff`,
    `Papers.arxiv_2512_09459.csitSymRect_eq_image`: conjugate-symmetric rectangle
    $\{ x + \eta + i\tau : -H \le \eta \le H,\; -Z \le \tau \le Z \}$.
* **CSIT operators**:
  - `Papers.arxiv_2512_09459.csitTrunc`, `Papers.arxiv_2512_09459.csit`: truncated and limiting
    symmetric Complex-Step Integral Transform.
  - `Papers.arxiv_2512_09459.csitSingleTrunc`, `Papers.arxiv_2512_09459.csitSingle`:
    single-step ($H = 0$) CSIT.
  - `Papers.arxiv_2512_09459.csitOneSidedTrunc`, `Papers.arxiv_2512_09459.csitOneSided`:
    one-sided ($\eta \in [0, H]$) CSIT.
  - `Papers.arxiv_2512_09459.csitComplexTrunc`, `Papers.arxiv_2512_09459.csitComplex`:
    $\mathbb{C}$-linear Schwarz-symmetric extension.
* **Analyticity and holomorphic derivative helpers**:
  - `Papers.arxiv_2512_09459.exists_isOpen_differentiableOn_of_analyticOnNhd`,
    `Papers.arxiv_2512_09459.analyticOnNhd_of_differentiable`: bridges between `AnalyticOnNhd`,
    `DifferentiableOn` on an open neighborhood, and global `Differentiable`.
  - `Papers.arxiv_2512_09459.hasDerivAt_comp_add_mul_I`,
    `Papers.arxiv_2512_09459.hasDerivAt_comp_sub_mul_I`,
    `Papers.arxiv_2512_09459.hasDerivAt_comp_ofReal`,
    `Papers.arxiv_2512_09459.differentiableOn_iteratedDeriv_of_isOpen`,
    `Papers.arxiv_2512_09459.hasDerivAt_im_vertical`,
    `Papers.arxiv_2512_09459.hasDerivAt_re_vertical`,
    `Papers.arxiv_2512_09459.im_iteratedDeriv_ofReal_eq_zero`,
    `Papers.arxiv_2512_09459.im_iteratedDeriv_eq_zero_of_eventuallyEq`.

## Source correspondence

* `CSHT_V0.tex` (`arXiv:2512.09459v1`):
  - Definition 2.1: `Papers.arxiv_2512_09459.csitRect`,
    `Papers.arxiv_2512_09459.csitTrunc`, `Papers.arxiv_2512_09459.csit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_09459

open Filter MeasureTheory Set Topology intervalIntegral
open scoped Real ComplexConjugate

/-! ### Domains and CSIT definitions -/

/-- The upper complex rectangle
$\Omega_{H,Z}(x) = \{ x + \eta + i\tau : -H \le \eta \le H,\; 0 \le \tau \le Z \}$. -/
def csitRect (x H Z : ℝ) : Set ℂ :=
  {z : ℂ | x - H ≤ z.re ∧ z.re ≤ x + H ∧ 0 ≤ z.im ∧ z.im ≤ Z}

/-- Definitional unfolding of `csitRect`. -/
theorem csitRect_def (x H Z : ℝ) :
    csitRect x H Z = {z : ℂ | x - H ≤ z.re ∧ z.re ≤ x + H ∧ 0 ≤ z.im ∧ z.im ≤ Z} :=
  by rfl

/-- Membership characterization for `csitRect`. -/
@[simp, grind =]
theorem mem_csitRect_iff {x H Z : ℝ} {z : ℂ} :
    z ∈ csitRect x H Z ↔ x - H ≤ z.re ∧ z.re ≤ x + H ∧ 0 ≤ z.im ∧ z.im ≤ Z :=
  by rfl

/-- A complex shift `x + η + i * τ` with `η ∈ [-H, H]` and `τ ∈ [0, Z]` lies in `csitRect`. -/
theorem add_add_mul_I_mem_csitRect {x H Z η τ : ℝ} (hη : η ∈ Icc (-H) H) (hτ : τ ∈ Icc 0 Z) :
    ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ csitRect x H Z := by
  simp only [mem_csitRect_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  exact ⟨by linarith [hη.1], by linarith [hη.2], hτ.1, hτ.2⟩

/-- Image characterization of `csitRect x H Z` as `{x + η + i τ : η ∈ [-H, H], τ ∈ [0, Z]}` for
all `x H Z : ℝ`. -/
theorem csitRect_eq_image (x H Z : ℝ) :
    csitRect x H Z =
      (fun p : ℝ × ℝ ↦ ((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Icc (-H) H ×ˢ Icc 0 Z) := by
  ext z
  constructor
  · intro hz
    rw [mem_csitRect_iff] at hz
    refine ⟨(z.re - x, z.im), ⟨⟨by linarith [hz.1], by linarith [hz.2.1]⟩, hz.2.2.1, hz.2.2.2⟩,
      ?_⟩
    apply Complex.ext <;> simp
  · rintro ⟨⟨η, τ⟩, ⟨hη, hτ⟩, rfl⟩
    exact add_add_mul_I_mem_csitRect hη hτ

/-- The one-sided upper complex rectangle
$\{ x + \eta + i\tau : 0 \le \eta \le H,\; 0 \le \tau \le Z \}$. -/
def csitOneSidedRect (x H Z : ℝ) : Set ℂ :=
  {z : ℂ | x ≤ z.re ∧ z.re ≤ x + H ∧ 0 ≤ z.im ∧ z.im ≤ Z}

/-- Definitional unfolding of `csitOneSidedRect`. -/
theorem csitOneSidedRect_def (x H Z : ℝ) :
    csitOneSidedRect x H Z = {z : ℂ | x ≤ z.re ∧ z.re ≤ x + H ∧ 0 ≤ z.im ∧ z.im ≤ Z} :=
  by rfl

/-- Membership characterization for `csitOneSidedRect`. -/
@[simp, grind =]
theorem mem_csitOneSidedRect_iff {x H Z : ℝ} {z : ℂ} :
    z ∈ csitOneSidedRect x H Z ↔ x ≤ z.re ∧ z.re ≤ x + H ∧ 0 ≤ z.im ∧ z.im ≤ Z :=
  by rfl

/-- A complex shift `x + η + i * τ` with `η ∈ [0, H]` and `τ ∈ [0, Z]` lies in
`csitOneSidedRect`. -/
theorem add_add_mul_I_mem_csitOneSidedRect {x H Z η τ : ℝ} (hη : η ∈ Icc 0 H)
    (hτ : τ ∈ Icc 0 Z) :
    ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ csitOneSidedRect x H Z := by
  simp only [mem_csitOneSidedRect_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  exact ⟨by linarith [hη.1], by linarith [hη.2], hτ.1, hτ.2⟩

/-- Image characterization of `csitOneSidedRect x H Z` as
`{x + η + i τ : η ∈ [0, H], τ ∈ [0, Z]}` for all `x H Z : ℝ`. -/
theorem csitOneSidedRect_eq_image (x H Z : ℝ) :
    csitOneSidedRect x H Z =
      (fun p : ℝ × ℝ ↦ ((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Icc 0 H ×ˢ Icc 0 Z) := by
  ext z
  constructor
  · intro hz
    rw [mem_csitOneSidedRect_iff] at hz
    refine ⟨(z.re - x, z.im), ⟨⟨by linarith [hz.1], by linarith [hz.2.1]⟩, hz.2.2.1, hz.2.2.2⟩,
      ?_⟩
    apply Complex.ext <;> simp
  · rintro ⟨⟨η, τ⟩, ⟨hη, hτ⟩, rfl⟩
    exact add_add_mul_I_mem_csitOneSidedRect hη hτ

/-- The vertical complex segment $\{ x + i\tau : 0 \le \tau \le Z \}$. -/
def csitSingleSeg (x Z : ℝ) : Set ℂ :=
  {z : ℂ | z.re = x ∧ 0 ≤ z.im ∧ z.im ≤ Z}

/-- Definitional unfolding of `csitSingleSeg`. -/
theorem csitSingleSeg_def (x Z : ℝ) :
    csitSingleSeg x Z = {z : ℂ | z.re = x ∧ 0 ≤ z.im ∧ z.im ≤ Z} :=
  by rfl

/-- Membership characterization for `csitSingleSeg`. -/
@[simp, grind =]
theorem mem_csitSingleSeg_iff {x Z : ℝ} {z : ℂ} :
    z ∈ csitSingleSeg x Z ↔ z.re = x ∧ 0 ≤ z.im ∧ z.im ≤ Z :=
  by rfl

/-- A complex shift `x + i * τ` with `τ ∈ [0, Z]` lies in `csitSingleSeg x Z`. -/
theorem add_mul_I_mem_csitSingleSeg {x Z τ : ℝ} (hτ : τ ∈ Icc 0 Z) :
    (x : ℂ) + (τ : ℂ) * Complex.I ∈ csitSingleSeg x Z := by
  simp only [mem_csitSingleSeg_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
    Complex.add_im, Complex.mul_im, zero_add]
  exact ⟨trivial, hτ.1, hτ.2⟩

/-- Image characterization of `csitSingleSeg x Z` as `{x + i τ : τ ∈ [0, Z]}` for all
`x Z : ℝ`. -/
theorem csitSingleSeg_eq_image (x Z : ℝ) :
    csitSingleSeg x Z = (fun τ : ℝ ↦ (x : ℂ) + (τ : ℂ) * Complex.I) '' Icc 0 Z := by
  ext z
  constructor
  · intro hz
    rw [mem_csitSingleSeg_iff] at hz
    refine ⟨z.im, ⟨hz.2.1, hz.2.2⟩, ?_⟩
    apply Complex.ext <;> simp [hz.1]
  · rintro ⟨τ, hτ, rfl⟩
    exact add_mul_I_mem_csitSingleSeg hτ

/-- For `0 ≤ H`, the vertical segment `csitSingleSeg x Z` is contained in `csitRect x H Z`. -/
theorem csitSingleSeg_subset_csitRect {x H Z : ℝ} (hH : 0 ≤ H) :
    csitSingleSeg x Z ⊆ csitRect x H Z := by
  intro z hz
  rw [mem_csitSingleSeg_iff] at hz
  rw [mem_csitRect_iff]
  exact ⟨by linarith [hz.1], by linarith [hz.1], hz.2.1, hz.2.2⟩

/-- The conjugate-symmetric rectangle
$\{ x + \eta + i\tau : -H \le \eta \le H,\; -Z \le \tau \le Z \}$. -/
def csitSymRect (x H Z : ℝ) : Set ℂ :=
  {z : ℂ | x - H ≤ z.re ∧ z.re ≤ x + H ∧ -Z ≤ z.im ∧ z.im ≤ Z}

/-- Definitional unfolding of `csitSymRect`. -/
theorem csitSymRect_def (x H Z : ℝ) :
    csitSymRect x H Z = {z : ℂ | x - H ≤ z.re ∧ z.re ≤ x + H ∧ -Z ≤ z.im ∧ z.im ≤ Z} :=
  by rfl

/-- Membership characterization for `csitSymRect`. -/
@[simp, grind =]
theorem mem_csitSymRect_iff {x H Z : ℝ} {z : ℂ} :
    z ∈ csitSymRect x H Z ↔ x - H ≤ z.re ∧ z.re ≤ x + H ∧ -Z ≤ z.im ∧ z.im ≤ Z :=
  by rfl

/-- A complex shift `x + η + i * τ` with `η ∈ [-H, H]` and `τ ∈ [-Z, Z]` lies in
`csitSymRect`. -/
theorem add_add_mul_I_mem_csitSymRect {x H Z η τ : ℝ} (hη : η ∈ Icc (-H) H) (hτ : τ ∈ Icc (-Z) Z) :
    ((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I ∈ csitSymRect x H Z := by
  simp only [mem_csitSymRect_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  exact ⟨by linarith [hη.1], by linarith [hη.2], hτ.1, hτ.2⟩

/-- A conjugate complex shift `x + η - i * τ` with `η ∈ [-H, H]` and `τ ∈ [-Z, Z]` lies in
`csitSymRect`. -/
theorem add_sub_mul_I_mem_csitSymRect {x H Z η τ : ℝ} (hη : η ∈ Icc (-H) H) (hτ : τ ∈ Icc (-Z) Z) :
    ((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I ∈ csitSymRect x H Z := by
  simp only [mem_csitSymRect_iff, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
    zero_sub]
  exact ⟨by linarith [hη.1], by linarith [hη.2], by linarith [hτ.2], by linarith [hτ.1]⟩

/-- For `0 ≤ Z`, the upper rectangle `csitRect x H Z` is contained in `csitSymRect x H Z`. -/
theorem csitRect_subset_csitSymRect {x H Z : ℝ} (hZ : 0 ≤ Z) :
    csitRect x H Z ⊆ csitSymRect x H Z := by
  intro z hz
  rw [mem_csitRect_iff] at hz
  rw [mem_csitSymRect_iff]
  exact ⟨hz.1, hz.2.1, by linarith [hz.2.2.1], hz.2.2.2⟩

/-- Complex conjugation preserves membership in `csitSymRect x H Z`. -/
@[grind =]
theorem conj_mem_csitSymRect_iff {x H Z : ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ csitSymRect x H Z ↔ z ∈ csitSymRect x H Z := by
  simp only [mem_csitSymRect_iff, Complex.conj_re, Complex.conj_im]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1, h2, by linarith, by linarith⟩

/-- Image characterization of `csitSymRect x H Z` as
`{x + η + i τ : η ∈ [-H, H], τ ∈ [-Z, Z]}` for all `x H Z : ℝ`. -/
theorem csitSymRect_eq_image (x H Z : ℝ) :
    csitSymRect x H Z =
      (fun p : ℝ × ℝ ↦ ((x + p.1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Icc (-H) H ×ˢ Icc (-Z) Z) := by
  ext z
  constructor
  · intro hz
    rw [mem_csitSymRect_iff] at hz
    refine ⟨(z.re - x, z.im), ⟨⟨by linarith [hz.1], by linarith [hz.2.1]⟩, hz.2.2.1, hz.2.2.2⟩,
      ?_⟩
    apply Complex.ext <;> simp
  · rintro ⟨⟨η, τ⟩, ⟨hη, hτ⟩, rfl⟩
    exact add_add_mul_I_mem_csitSymRect hη hτ

/-- Truncated symmetric Complex-Step Integral Transform at cutoff `ε`:
`(1 / (2 * H * Z)) * ∫ η in (-H)..H, ∫ τ in ε..Z, (f (x + η + i * τ)).im / τ`. -/
noncomputable def csitTrunc (H Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) : ℝ :=
  (1 / (2 * H * Z)) *
    ∫ η in (-H)..H, ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ

/-- Definitional unfolding of `csitTrunc`. -/
theorem csitTrunc_def (H Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) :
    csitTrunc H Z f x ε =
      (1 / (2 * H * Z)) *
        ∫ η in (-H)..H, ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
  by rfl

/-- The symmetric Complex-Step Integral Transform (CSIT):
the right-hand limit as `ε → 0⁺` of `csitTrunc H Z f x ε`. -/
noncomputable def csit (H Z : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (csitTrunc H Z f x)

/-- Definitional unfolding of `csit`. -/
theorem csit_def (H Z : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    csit H Z f x = limUnder (𝓝[>] (0 : ℝ)) (csitTrunc H Z f x) :=
  by rfl

/-- Truncated single-step (`H = 0`) CSIT at cutoff `ε`:
`(1 / Z) * ∫ τ in ε..Z, (f (x + i * τ)).im / τ`. -/
noncomputable def csitSingleTrunc (Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) : ℝ :=
  (1 / Z) * ∫ τ in ε..Z, (f ((x : ℂ) + (τ : ℂ) * Complex.I)).im / τ

/-- Definitional unfolding of `csitSingleTrunc`. -/
theorem csitSingleTrunc_def (Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) :
    csitSingleTrunc Z f x ε =
      (1 / Z) * ∫ τ in ε..Z, (f ((x : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
  by rfl

/-- Single-step (`H = 0`) CSIT:
the right-hand limit as `ε → 0⁺` of `csitSingleTrunc Z f x ε`. -/
noncomputable def csitSingle (Z : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (csitSingleTrunc Z f x)

/-- Definitional unfolding of `csitSingle`. -/
theorem csitSingle_def (Z : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    csitSingle Z f x = limUnder (𝓝[>] (0 : ℝ)) (csitSingleTrunc Z f x) :=
  by rfl

/-- Truncated one-sided (`η ∈ [0, H]`) CSIT at cutoff `ε`:
`(1 / (H * Z)) * ∫ η in 0..H, ∫ τ in ε..Z, (f (x + η + i * τ)).im / τ`. -/
noncomputable def csitOneSidedTrunc (H Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) : ℝ :=
  (1 / (H * Z)) *
    ∫ η in (0 : ℝ)..H, ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ

/-- Definitional unfolding of `csitOneSidedTrunc`. -/
theorem csitOneSidedTrunc_def (H Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) :
    csitOneSidedTrunc H Z f x ε =
      (1 / (H * Z)) *
        ∫ η in (0 : ℝ)..H, ∫ τ in ε..Z, (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I)).im / τ :=
  by rfl

/-- One-sided (`η ∈ [0, H]`) CSIT:
the right-hand limit as `ε → 0⁺` of `csitOneSidedTrunc H Z f x ε`. -/
noncomputable def csitOneSided (H Z : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (csitOneSidedTrunc H Z f x)

/-- Definitional unfolding of `csitOneSided`. -/
theorem csitOneSided_def (H Z : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    csitOneSided H Z f x = limUnder (𝓝[>] (0 : ℝ)) (csitOneSidedTrunc H Z f x) :=
  by rfl

/-- Truncated $\mathbb{C}$-linear Schwarz-symmetric CSIT at cutoff `ε`:
`(1 / (2 * H * Z)) * ∫ η in (-H)..H, ∫ τ in ε..Z, (f(x+η+iτ) - f(x+η-iτ)) / (2 i τ)`.
Agrees with `csitTrunc` when `f` satisfies Schwarz reflection on `csitRect x H Z` and extends
$\mathbb{C}$-linearly to complex-valued functions. -/
noncomputable def csitComplexTrunc (H Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) : ℂ :=
  ((1 / (2 * H * Z) : ℝ) : ℂ) *
    ∫ η in (-H)..H, ∫ τ in ε..Z,
      (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
        f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ))

/-- Definitional unfolding of `csitComplexTrunc`. -/
theorem csitComplexTrunc_def (H Z : ℝ) (f : ℂ → ℂ) (x ε : ℝ) :
    csitComplexTrunc H Z f x ε =
      ((1 / (2 * H * Z) : ℝ) : ℂ) *
        ∫ η in (-H)..H, ∫ τ in ε..Z,
          (f (((x + η : ℝ) : ℂ) + (τ : ℂ) * Complex.I) -
            f (((x + η : ℝ) : ℂ) - (τ : ℂ) * Complex.I)) / (2 * Complex.I * (τ : ℂ)) :=
  by rfl

/-- $\mathbb{C}$-linear Schwarz-symmetric Complex-Step Integral Transform:
the right-hand limit as `ε → 0⁺` of `csitComplexTrunc H Z f x ε`. -/
noncomputable def csitComplex (H Z : ℝ) (f : ℂ → ℂ) (x : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (csitComplexTrunc H Z f x)

/-- Definitional unfolding of `csitComplex`. -/
theorem csitComplex_def (H Z : ℝ) (f : ℂ → ℂ) (x : ℝ) :
    csitComplex H Z f x = limUnder (𝓝[>] (0 : ℝ)) (csitComplexTrunc H Z f x) :=
  by rfl

/-! ### Analyticity and holomorphic derivative helpers -/

/-- If `f : ℂ → ℂ` is analytic in a neighborhood of every point of `s`, then `f` is
complex-differentiable on an open set `U` containing `s`. -/
theorem exists_isOpen_differentiableOn_of_analyticOnNhd {f : ℂ → ℂ} {s : Set ℂ}
    (hf : AnalyticOnNhd ℂ f s) :
    ∃ U : Set ℂ, IsOpen U ∧ s ⊆ U ∧ DifferentiableOn ℂ f U :=
  ⟨{z : ℂ | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, hf,
    fun _ hz ↦ hz.differentiableAt.differentiableWithinAt⟩

/-- An entire function `f : ℂ → ℂ` is analytic in a neighborhood of every point of any set `s`. -/
theorem analyticOnNhd_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (s : Set ℂ) :
    AnalyticOnNhd ℂ f s :=
  (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).mono (subset_univ s)

/-- Derivative along a vertical line `t ↦ f (u + i * t)` for `f` complex-differentiable on an
open set `U` containing `u + i * τ`. -/
theorem hasDerivAt_comp_add_mul_I {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {u τ : ℝ}
    (hmem : ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ f ((u : ℂ) + (t : ℂ) * Complex.I))
      (Complex.I * deriv f ((u : ℂ) + (τ : ℂ) * Complex.I)) τ := by
  have hd_f : HasDerivAt f (deriv f ((u : ℂ) + (τ : ℂ) * Complex.I))
      ((u : ℂ) + (τ : ℂ) * Complex.I) :=
    (hf.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
  have hd_line : HasDerivAt (fun t : ℝ ↦ (u : ℂ) + (t : ℂ) * Complex.I) Complex.I τ := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const Complex.I
    simpa using h.const_add (u : ℂ)
  exact ((hd_f.scomp τ hd_line).congr_deriv (by rw [smul_eq_mul, mul_comm]))

/-- Derivative along a downward vertical line `t ↦ f (u - i * t)` for `f`
complex-differentiable on an open set `U` containing `u - i * τ`. -/
theorem hasDerivAt_comp_sub_mul_I {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {u τ : ℝ}
    (hmem : ((u : ℂ) - (τ : ℂ) * Complex.I) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ f ((u : ℂ) - (t : ℂ) * Complex.I))
      (-Complex.I * deriv f ((u : ℂ) - (τ : ℂ) * Complex.I)) τ := by
  have hd_f : HasDerivAt f (deriv f ((u : ℂ) - (τ : ℂ) * Complex.I))
      ((u : ℂ) - (τ : ℂ) * Complex.I) :=
    (hf.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
  have hd_line : HasDerivAt (fun t : ℝ ↦ (u : ℂ) - (t : ℂ) * Complex.I) (-Complex.I) τ := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := τ)).mul_const Complex.I
    simpa using h.const_sub (u : ℂ)
  exact (hd_f.scomp τ hd_line).congr_deriv (by rw [smul_eq_mul, mul_comm])

/-- Derivative along the real axis `t ↦ f (t : ℂ)` for `f` complex-differentiable on an open set
`U` containing `(u : ℂ)`. -/
theorem hasDerivAt_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {u : ℝ} (hmem : (u : ℂ) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ f (t : ℂ)) (deriv f (u : ℂ)) u := by
  have hd_f : HasDerivAt f (deriv f (u : ℂ)) (u : ℂ) :=
    (hf.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
  exact hd_f.comp_ofReal

/-- Every iterated complex derivative of a function complex-differentiable on an open set `U` is
complex-differentiable on `U`. -/
theorem differentiableOn_iteratedDeriv_of_isOpen {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

/-- Vertical derivative of `(f (u + i * t)).im` equals `(deriv f (u + i * t)).re` when `f` is
complex-differentiable on an open set `U` containing `u + i * τ`. -/
theorem hasDerivAt_im_vertical {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {u τ : ℝ}
    (hmem : ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ (f ((u : ℂ) + (t : ℂ) * Complex.I)).im)
      (deriv f ((u : ℂ) + (τ : ℂ) * Complex.I)).re τ := by
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_comp_add_mul_I hU hf hmem)
  change HasDerivAt (fun t : ℝ ↦ (f ((u : ℂ) + (t : ℂ) * Complex.I)).im)
    (Complex.I * deriv f ((u : ℂ) + (τ : ℂ) * Complex.I)).im τ at hd
  simpa using hd

/-- Vertical derivative of `(f (u + i * t)).re` equals `-(deriv f (u + i * t)).im` when `f` is
complex-differentiable on an open set `U` containing `u + i * τ`. -/
theorem hasDerivAt_re_vertical {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {u τ : ℝ}
    (hmem : ((u : ℂ) + (τ : ℂ) * Complex.I) ∈ U) :
    HasDerivAt (fun t : ℝ ↦ (f ((u : ℂ) + (t : ℂ) * Complex.I)).re)
      (-(deriv f ((u : ℂ) + (τ : ℂ) * Complex.I)).im) τ := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_comp_add_mul_I hU hf hmem)
  change HasDerivAt (fun t : ℝ ↦ (f ((u : ℂ) + (t : ℂ) * Complex.I)).re)
    (Complex.I * deriv f ((u : ℂ) + (τ : ℂ) * Complex.I)).re τ at hd
  simpa using hd

/-- If `f` is complex-differentiable on an open set `U` containing `[a, b]` (`a < b`) and
real-valued on `[a, b]`, then every iterated derivative `iteratedDeriv n f` is real-valued on
`[a, b]`. -/
theorem im_iteratedDeriv_ofReal_eq_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) {a b : ℝ} (hab : a < b)
    (hsub : ∀ t ∈ Icc a b, (t : ℂ) ∈ U)
    (hreal : ∀ t ∈ Icc a b, (f (t : ℂ)).im = 0) :
    ∀ n : ℕ, ∀ t ∈ Icc a b, (iteratedDeriv n f (t : ℂ)).im = 0 := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simpa using hreal t ht
  | succ n ih =>
    have hf_n : DifferentiableOn ℂ (iteratedDeriv n f) U :=
      differentiableOn_iteratedDeriv_of_isOpen hU hf n
    have hcont : ContinuousOn (fun t : ℝ ↦ (iteratedDeriv (n + 1) f (t : ℂ)).im) (Icc a b) := by
      have hfn1 := differentiableOn_iteratedDeriv_of_isOpen hU hf (n + 1)
      have hcomp : ContinuousOn (fun t : ℝ ↦ iteratedDeriv (n + 1) f (t : ℂ)) (Icc a b) :=
        hfn1.continuousOn.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ hsub t ht
      exact Complex.continuous_im.comp_continuousOn hcomp
    have hIoo : ∀ t ∈ Ioo a b, (iteratedDeriv (n + 1) f (t : ℂ)).im = 0 := by
      intro t ht
      have hderiv : HasDerivAt (fun s : ℝ ↦ (iteratedDeriv n f (s : ℂ)).im)
          (iteratedDeriv (n + 1) f (t : ℂ)).im t := by
        rw [iteratedDeriv_succ]
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_comp_ofReal hU hf_n (hsub t ⟨ht.1.le, ht.2.le⟩))
      have hev : (fun s : ℝ ↦ (iteratedDeriv n f (s : ℂ)).im) =ᶠ[𝓝 t] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact ih s ⟨hs.1.le, hs.2.le⟩
      rw [← hderiv.deriv, hev.deriv_eq]
      simp
    intro t ht
    have hmem_cl : t ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact ht
    have hclosed : IsClosed {s ∈ Icc a b | (iteratedDeriv (n + 1) f (s : ℂ)).im = 0} := by
      have heq : {s ∈ Icc a b | (iteratedDeriv (n + 1) f (s : ℂ)).im = 0} =
          Icc a b ∩ (fun s : ℝ ↦ (iteratedDeriv (n + 1) f (s : ℂ)).im) ⁻¹' {0} := rfl
      rw [heq]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub_cl : closure (Ioo a b) ⊆
        {s ∈ Icc a b | (iteratedDeriv (n + 1) f (s : ℂ)).im = 0} :=
      closure_minimal (fun s hs ↦ ⟨⟨hs.1.le, hs.2.le⟩, hIoo s hs⟩) hclosed
    exact (hsub_cl hmem_cl).2

/-- If `f` is complex-differentiable on an open set `U` containing `(x : ℂ)` and real-valued on a
real neighborhood of `x`, then `(iteratedDeriv n f (x : ℂ)).im = 0` for all `n : ℕ`. -/
theorem im_iteratedDeriv_eq_zero_of_eventuallyEq {f : ℂ → ℂ} {U : Set ℂ} {x : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hx : (x : ℂ) ∈ U)
    (hreal : ∀ᶠ y : ℝ in 𝓝 x, (f (y : ℂ)).im = 0) (n : ℕ) :
    (iteratedDeriv n f (x : ℂ)).im = 0 := by
  have hnhds : ((fun y : ℝ ↦ (y : ℂ)) ⁻¹' U ∩ {y : ℝ | (f (y : ℂ)).im = 0}) ∈ 𝓝 x :=
    Filter.inter_mem ((hU.preimage Complex.continuous_ofReal).mem_nhds hx) hreal
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hmem : ∀ t ∈ Icc (x - δ / 2) (x + δ / 2), t ∈ Metric.ball x δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact im_iteratedDeriv_ofReal_eq_zero hU hf (by linarith : x - δ / 2 < x + δ / 2)
    (fun t ht ↦ (hball (hmem t ht)).1) (fun t ht ↦ (hball (hmem t ht)).2) n x
    ⟨by linarith, by linarith⟩

end Papers.arxiv_2512_09459
