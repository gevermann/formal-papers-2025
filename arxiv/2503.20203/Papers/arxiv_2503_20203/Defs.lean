module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik J. Gustafson, Henry Lamm, Diyi Liu,
   Edison M. Murairi, Shuchen Zhu, "Synthesis of Single Qutrit Circuits from Clifford+R",
   arXiv:2503.20203, https://arxiv.org/abs/2503.20203, DOI: https://doi.org/10.1103/98q1-3yv8.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Single-Qutrit Clifford+R Synthesis (`arXiv:2503.20203`)

This module defines the canonical algebraic, matrix, and geometric objects used throughout the
formalization of E. J. Gustafson, H. Lamm, D. Liu, E. M. Murairi, and S. Zhu, *Synthesis of
Single Qutrit Circuits from Clifford+R* (`arXiv:2503.20203`):

- The ring of Eisenstein integers `EisensteinInt := QuadraticAlgebra ℤ (-1) (-1)` (`main.tex:203`),
  the prime element `chiEis = 1 + 2ω = √(-3)`, and its localization
  `EisensteinLoc := Localization.Away chiEis` (`main.tex:203`), together with injective
  star-preserving embeddings into `ℂ` and the smallest denominator exponent `sde` (`main.tex:579`).
- The Frobenius norm `frobeniusNorm` on complex matrices (bridged to Mathlib's
  `Matrix.frobeniusNormedAddCommGroup`) (`main.tex:234`).
- The qutrit gates `qutritH`, `qutritS`, `qutritR`, `qutritX`, `qutritX01`, `qutritX12`,
  `qutritD`, `qutritRZ01`, `csumGate`, and `householderMatrix` (`main.tex:142, 174-188, 226, 429`),
  the generated Clifford+R group `cliffordRGroup`, and the matrix group `unitaryEisensteinLoc`
  representing `U(3, ℛ_{3,χ})` (`main.tex:207`).
- The search parameters, Eisenstein lattices `eisLatticeL1` and `eisLatticeL2`, 2D search region
  `searchRegion2D`, and 4D hyperspherical cap `searchCap4D` (`main.tex:258-308, 481-495`).
-/

public section

namespace Papers.arxiv_2503_20203

open scoped ComplexOrder Matrix QuadraticAlgebra

/-! ### 1. Eisenstein Integers and Complex Embedding -/

/-- The ring of Eisenstein integers `ℛ₃ = ℤ[ω]` where `ω² + ω + 1 = 0`, realized via Mathlib's
`QuadraticAlgebra ℤ (-1) (-1)` (`main.tex:203`). -/
public abbrev EisensteinInt : Type := QuadraticAlgebra ℤ (-1) (-1)

/-- The primitive third root of unity `ω` in `EisensteinInt` (`main.tex:203`). -/
def omegaEis : EisensteinInt := QuadraticAlgebra.omega

/-- The ramified prime element `χ = 1 + 2ω` in `EisensteinInt`, satisfying `χ² = -3`
(`main.tex:203`). -/
def chiEis : EisensteinInt := ⟨1, 2⟩

/-- The complex third root of unity `ω = -1/2 + (√3/2)i = e^{2πi/3}` (`main.tex:133, 203`). -/
noncomputable def omegaC : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The complex element `χ = i√3 = 1 + 2ω` (`main.tex:203`). -/
noncomputable def chiC : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

@[simp] theorem omegaEis_re : omegaEis.re = 0 := by rfl
@[simp] theorem omegaEis_im : omegaEis.im = 1 := by rfl
@[simp] theorem chiEis_re : chiEis.re = 1 := by rfl
@[simp] theorem chiEis_im : chiEis.im = 2 := by rfl
theorem omegaEis_eq_mk : omegaEis = ⟨0, 1⟩ := by rfl
theorem chiEis_eq_mk : chiEis = ⟨1, 2⟩ := by rfl

@[simp] theorem omegaC_re : omegaC.re = -1 / 2 := by rfl
@[simp] theorem omegaC_im : omegaC.im = Real.sqrt 3 / 2 := by rfl

@[simp] theorem chiC_re : chiC.re = 0 := by simp [chiC]
@[simp] theorem chiC_im : chiC.im = Real.sqrt 3 := by simp [chiC]

/-- The algebraic identity `ω² = -1 - ω` in `EisensteinInt`. -/
theorem omegaEis_sq : omegaEis ^ 2 = -1 - omegaEis := by
  ext <;> simp [omegaEis, sq]

/-- The algebraic identity `ω³ = 1` in `EisensteinInt`. -/
theorem omegaEis_cube : omegaEis ^ 3 = 1 := by
  ext <;> simp [omegaEis, pow_succ]

/-- The algebraic identity `χ = 1 + 2ω` in `EisensteinInt`. -/
theorem chiEis_eq : chiEis = 1 + 2 * omegaEis := by
  ext <;> simp [chiEis, omegaEis]

/-- The algebraic identity `χ² = -3` in `EisensteinInt` (`main.tex:203`). -/
theorem chiEis_sq : chiEis ^ 2 = (-3 : EisensteinInt) := by
  ext <;> simp [chiEis, sq]

/-- `χ ≠ 0` in `EisensteinInt`. -/
theorem chiEis_ne_zero : chiEis ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.re h
  simp [chiEis] at this

/-- The conjugate of `χ` in `EisensteinInt` is `-χ`. -/
@[simp] theorem star_chiEis : star chiEis = -chiEis := by
  ext <;> simp [chiEis, QuadraticAlgebra.star_mk]

/-- The Eisenstein norm of `a + bω` is `a² - ab + b²`. -/
theorem eisenstein_norm_eq (x : EisensteinInt) :
    x.norm = x.re ^ 2 - x.re * x.im + x.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

/-- The Eisenstein norm of `χ` is `3`. -/
@[simp] theorem norm_chiEis : chiEis.norm = 3 := by
  rw [eisenstein_norm_eq]; norm_num

/-- The Eisenstein norm is always nonnegative. -/
theorem eisenstein_norm_nonneg (x : EisensteinInt) : 0 ≤ x.norm := by
  rw [eisenstein_norm_eq]
  nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]

/-- An Eisenstein integer has norm `0` iff it is `0`. -/
theorem eisenstein_norm_eq_zero_iff (x : EisensteinInt) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro h
    rw [eisenstein_norm_eq] at h
    have h4 : (2 * x.re - x.im) ^ 2 + 3 * x.im ^ 2 = 0 := by linarith
    have him : x.im = 0 := by nlinarith [sq_nonneg (2 * x.re - x.im), sq_nonneg x.im]
    have hre : x.re = 0 := by nlinarith
    ext <;> assumption
  · rintro rfl; simp

/-- `EisensteinInt` is an integral domain. -/
theorem eisenstein_mul_eq_zero_iff {x y : EisensteinInt} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  rw [← eisenstein_norm_eq_zero_iff, map_mul, mul_eq_zero,
    eisenstein_norm_eq_zero_iff, eisenstein_norm_eq_zero_iff]

/-- The complex identity `ω² + ω + 1 = 0`. -/
theorem omegaC_sq_add_omegaC_add_one : omegaC ^ 2 + omegaC + 1 = 0 := by
  apply Complex.ext
  · simp [sq, omegaC]; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [sq, omegaC]; ring

/-- The complex identity `ω² = -1 - ω`. -/
theorem omegaC_sq : omegaC ^ 2 = -1 - omegaC := by
  linear_combination omegaC_sq_add_omegaC_add_one

/-- The complex identity `ω³ = 1`. -/
theorem omegaC_cube : omegaC ^ 3 = 1 := by
  calc omegaC ^ 3 = omegaC * omegaC ^ 2 := by ring
    _ = omegaC * (-1 - omegaC) := by rw [omegaC_sq]
    _ = -(omegaC ^ 2 + omegaC) := by ring
    _ = 1 := by linear_combination -omegaC_sq_add_omegaC_add_one

/-- Complex conjugation of `ω` equals `ω²`. -/
theorem star_omegaC : star omegaC = omegaC ^ 2 := by
  rw [omegaC_sq]
  apply Complex.ext <;> simp [omegaC]; ring

/-- Exponential form `ω = e^{2πi/3}` (`main.tex:133, 203`). -/
theorem omegaC_eq_exp : omegaC = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = (((2 * Real.pi / 3 : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin]
  apply Complex.ext <;> simp [omegaC]

/-- The squared modulus of `ω` is `1`. -/
@[simp] theorem normSq_omegaC : Complex.normSq omegaC = 1 := by
  rw [Complex.normSq_apply]
  simp [omegaC]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The modulus of `ω` is `1`. -/
@[simp] theorem norm_omegaC : ‖omegaC‖ = 1 := by
  rw [Complex.norm_def, normSq_omegaC, Real.sqrt_one]

/-- `χ = 1 + 2ω` in `ℂ` (`main.tex:203`). -/
theorem chiC_eq_one_add_two_mul_omegaC : chiC = 1 + 2 * omegaC := by
  apply Complex.ext
  · simp [chiC, omegaC]; ring
  · simp [chiC, omegaC]; ring

/-- `χ² = -3` in `ℂ` (`main.tex:203`). -/
theorem chiC_sq : chiC ^ 2 = (-3 : ℂ) := by
  rw [chiC, mul_pow, Complex.I_sq]
  have h : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = (3 : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [h]; ring

/-- `χ ≠ 0` in `ℂ`. -/
theorem chiC_ne_zero : chiC ≠ 0 := by
  intro h
  have := congrArg (· ^ 2) h
  rw [chiC_sq, zero_pow (by norm_num)] at this
  norm_num at this

/-- Complex conjugation of `χ` is `-χ`. -/
@[simp] theorem star_chiC : star chiC = -chiC := by
  apply Complex.ext <;> simp [chiC]

/-- The squared modulus of `χ` is `3`. -/
@[simp] theorem normSq_chiC : Complex.normSq chiC = 3 := by
  rw [Complex.normSq_apply]
  simp [chiC]

/-- The modulus of `χ` is `√3`. -/
@[simp] theorem norm_chiC : ‖chiC‖ = Real.sqrt 3 := by
  rw [Complex.norm_def, normSq_chiC]

/-- Canonical ring homomorphism `ℛ₃ →+* ℂ` sending `a + bω ↦ a + b e^{2πi/3}` (`main.tex:203`). -/
noncomputable def eisToComplex : EisensteinInt →+* ℂ where
  toFun x := (x.re : ℂ) + (x.im : ℂ) * omegaC
  map_one' := by simp
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Int.cast_add, Int.cast_mul,
      Int.cast_neg, Int.cast_one]
    linear_combination -(x.im : ℂ) * (y.im : ℂ) * omegaC_sq_add_omegaC_add_one
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]; ring

@[simp] theorem eisToComplex_mk (a b : ℤ) :
    eisToComplex ⟨a, b⟩ = (a : ℂ) + (b : ℂ) * omegaC := by rfl

@[simp] theorem eisToComplex_omegaEis : eisToComplex omegaEis = omegaC := by
  change ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * omegaC = omegaC
  simp

@[simp] theorem eisToComplex_chiEis : eisToComplex chiEis = chiC := by
  rw [chiEis_eq, map_add, map_one, map_mul, map_ofNat, eisToComplex_omegaEis,
    chiC_eq_one_add_two_mul_omegaC]

theorem eisToComplex_re (x : EisensteinInt) :
    (eisToComplex x).re = (x.re : ℝ) - (x.im : ℝ) / 2 := by
  simp [eisToComplex, omegaC]; ring

theorem eisToComplex_im (x : EisensteinInt) :
    (eisToComplex x).im = (x.im : ℝ) * Real.sqrt 3 / 2 := by
  simp [eisToComplex, omegaC]; ring

/-- The embedding `eisToComplex : ℛ₃ →+* ℂ` is injective. -/
theorem eisToComplex_injective : Function.Injective eisToComplex := by
  intro x y h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [eisToComplex_im, eisToComplex_im] at him
  rw [eisToComplex_re, eisToComplex_re] at hre
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hyim : (x.im : ℝ) = (y.im : ℝ) := by
    have : ((x.im : ℝ) - (y.im : ℝ)) * (Real.sqrt 3 / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · exfalso; exact hsqrt (by linarith)
  have hyre : (x.re : ℝ) = (y.re : ℝ) := by linarith
  exact QuadraticAlgebra.ext (Int.cast_injective hyre) (Int.cast_injective hyim)

/-- `eisToComplex` commutes with star (complex conjugation). -/
@[simp] theorem eisToComplex_star (x : EisensteinInt) :
    eisToComplex (star x) = star (eisToComplex x) := by
  apply Complex.ext
  · simp [eisToComplex_re]; ring
  · simp [eisToComplex_im]; ring

/-- Complex squared modulus of `eisToComplex x` equals the integer Eisenstein norm `x.norm`. -/
theorem normSq_eisToComplex (x : EisensteinInt) :
    Complex.normSq (eisToComplex x) = (x.norm : ℝ) := by
  rw [Complex.normSq_apply, eisToComplex_re, eisToComplex_im, eisenstein_norm_eq]
  push_cast
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Squared complex norm `‖eisToComplex x‖ ^ 2 = x.norm`. -/
theorem norm_eisToComplex_sq (x : EisensteinInt) :
    ‖eisToComplex x‖ ^ 2 = (x.norm : ℝ) := by
  rw [Complex.sq_norm, normSq_eisToComplex]

/-! ### 2. Localization `ℛ_{3,χ}` and Smallest Denominator Exponent (`sde`) -/

/-- The localized Eisenstein ring `ℛ_{3,χ} = ℛ₃[1/χ]` (`main.tex:203`), realized via Mathlib's
`Localization.Away chiEis`. -/
public abbrev EisensteinLoc : Type := Localization.Away chiEis

/-- Canonical ring homomorphism `ℛ_{3,χ} →+* ℂ` extending `eisToComplex` (`main.tex:203`). -/
noncomputable def locToComplex : EisensteinLoc →+* ℂ :=
  IsLocalization.Away.lift chiEis
    (g := eisToComplex)
    (isUnit_iff_ne_zero.mpr (by rw [eisToComplex_chiEis]; exact chiC_ne_zero))

@[simp] theorem locToComplex_algebraMap (x : EisensteinInt) :
    locToComplex (algebraMap EisensteinInt EisensteinLoc x) = eisToComplex x :=
  IsLocalization.Away.lift_eq _ _ x

/-- Membership predicate `z ∈ ℛ_{3,χ}` in `ℂ` (`main.tex:203`). -/
def IsInEisensteinLoc (z : ℂ) : Prop := z ∈ Set.range locToComplex

/-- Characterization of `IsInEisensteinLoc z` as `z = a / χ^f` with `a ∈ ℛ₃`, `f ∈ ℕ`
(`main.tex:203`). -/
theorem isInEisensteinLoc_iff_exists_div_pow (z : ℂ) :
    IsInEisensteinLoc z ↔ ∃ (a : EisensteinInt) (f : ℕ), z = eisToComplex a / chiC ^ f := by
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers chiEis) w
    obtain ⟨f, hf⟩ := s.2
    refine ⟨a, f, ?_⟩
    have hmap := congrArg locToComplex hs
    rw [map_mul, locToComplex_algebraMap, locToComplex_algebraMap] at hmap
    have hsf : eisToComplex s.1 = chiC ^ f := by
      rw [← hf, map_pow, eisToComplex_chiEis]
    rw [hsf] at hmap
    exact eq_div_of_mul_eq (pow_ne_zero f chiC_ne_zero) hmap
  · rintro ⟨a, f, rfl⟩
    let sf : Submonoid.powers chiEis := ⟨chiEis ^ f, f, rfl⟩
    refine ⟨IsLocalization.mk' EisensteinLoc a sf, ?_⟩
    have hmul : IsLocalization.mk' EisensteinLoc a sf *
        algebraMap EisensteinInt EisensteinLoc sf.1 =
        algebraMap EisensteinInt EisensteinLoc a := by
      rw [mul_comm]
      exact IsLocalization.mk'_spec' EisensteinLoc a sf
    have hmap := congrArg locToComplex hmul
    rw [map_mul, locToComplex_algebraMap, locToComplex_algebraMap] at hmap
    have hsf : eisToComplex sf.1 = chiC ^ f := by
      change eisToComplex (chiEis ^ f) = chiC ^ f
      rw [map_pow, eisToComplex_chiEis]
    rw [hsf] at hmap
    exact eq_div_of_mul_eq (pow_ne_zero f chiC_ne_zero) hmap

/-- Equivalent form: `z ∈ ℛ_{3,χ}` iff `∃ f, z * χ^f ∈ range eisToComplex`. -/
theorem isInEisensteinLoc_iff_exists_mul_pow (z : ℂ) :
    IsInEisensteinLoc z ↔ ∃ f : ℕ, z * chiC ^ f ∈ Set.range eisToComplex := by
  rw [isInEisensteinLoc_iff_exists_div_pow]
  constructor
  · rintro ⟨a, f, rfl⟩
    exact ⟨f, a, by rw [div_mul_cancel₀ _ (pow_ne_zero f chiC_ne_zero)]⟩
  · rintro ⟨f, a, ha⟩
    exact ⟨a, f, eq_div_of_mul_eq (pow_ne_zero f chiC_ne_zero) ha.symm⟩

/-- `locToComplex` is injective. -/
theorem locToComplex_injective : Function.Injective locToComplex := by
  intro x y hxy
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers chiEis) x
  obtain ⟨⟨b, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers chiEis) y
  have h1 : eisToComplex (a * t.1) = eisToComplex (b * s.1) := by
    have hx := congrArg locToComplex hs
    have hy := congrArg locToComplex ht
    simp only [map_mul, locToComplex_algebraMap] at hx hy ⊢
    rw [← hx, ← hy, hxy]; ring
  have h2 : a * t.1 = b * s.1 := eisToComplex_injective h1
  have hst : (algebraMap EisensteinInt EisensteinLoc) (s.1 * t.1) * x =
      (algebraMap EisensteinInt EisensteinLoc) (s.1 * t.1) * y := by
    calc (algebraMap EisensteinInt EisensteinLoc) (s.1 * t.1) * x
        = (x * algebraMap EisensteinInt EisensteinLoc s.1) *
            algebraMap EisensteinInt EisensteinLoc t.1 := by rw [map_mul]; ring
      _ = algebraMap EisensteinInt EisensteinLoc (a * t.1) := by rw [hs, map_mul]
      _ = algebraMap EisensteinInt EisensteinLoc (b * s.1) := by rw [h2]
      _ = (y * algebraMap EisensteinInt EisensteinLoc t.1) *
            algebraMap EisensteinInt EisensteinLoc s.1 := by rw [ht, map_mul]
      _ = (algebraMap EisensteinInt EisensteinLoc) (s.1 * t.1) * y := by rw [map_mul]; ring
  have hunit : IsUnit (algebraMap EisensteinInt EisensteinLoc (s.1 * t.1)) :=
    IsLocalization.map_units EisensteinLoc ⟨s.1 * t.1, Submonoid.mul_mem _ s.2 t.2⟩
  exact hunit.mul_left_cancel hst

@[simp] theorem isInEisensteinLoc_zero : IsInEisensteinLoc 0 := ⟨0, map_zero _⟩
@[simp] theorem isInEisensteinLoc_one : IsInEisensteinLoc 1 := ⟨1, map_one _⟩

theorem isInEisensteinLoc_eisToComplex (a : EisensteinInt) :
    IsInEisensteinLoc (eisToComplex a) :=
  ⟨algebraMap EisensteinInt EisensteinLoc a, locToComplex_algebraMap a⟩

theorem isInEisensteinLoc_div_chiC_pow (a : EisensteinInt) (f : ℕ) :
    IsInEisensteinLoc (eisToComplex a / chiC ^ f) :=
  (isInEisensteinLoc_iff_exists_div_pow _).mpr ⟨a, f, rfl⟩

theorem isInEisensteinLoc_add {z w : ℂ} (hz : IsInEisensteinLoc z) (hw : IsInEisensteinLoc w) :
    IsInEisensteinLoc (z + w) := by
  rcases hz with ⟨x, rfl⟩; rcases hw with ⟨y, rfl⟩; exact ⟨x + y, map_add _ _ _⟩

theorem isInEisensteinLoc_neg {z : ℂ} (hz : IsInEisensteinLoc z) :
    IsInEisensteinLoc (-z) := by
  rcases hz with ⟨x, rfl⟩; exact ⟨-x, map_neg _ _⟩

theorem isInEisensteinLoc_sub {z w : ℂ} (hz : IsInEisensteinLoc z) (hw : IsInEisensteinLoc w) :
    IsInEisensteinLoc (z - w) := by
  rcases hz with ⟨x, rfl⟩; rcases hw with ⟨y, rfl⟩; exact ⟨x - y, map_sub _ _ _⟩

theorem isInEisensteinLoc_mul {z w : ℂ} (hz : IsInEisensteinLoc z) (hw : IsInEisensteinLoc w) :
    IsInEisensteinLoc (z * w) := by
  rcases hz with ⟨x, rfl⟩; rcases hw with ⟨y, rfl⟩; exact ⟨x * y, map_mul _ _ _⟩

theorem isInEisensteinLoc_star {z : ℂ} (hz : IsInEisensteinLoc z) :
    IsInEisensteinLoc (star z) := by
  rw [isInEisensteinLoc_iff_exists_div_pow] at hz ⊢
  rcases hz with ⟨a, f, rfl⟩
  refine ⟨(-1 : EisensteinInt) ^ f * star a, f, ?_⟩
  rw [star_div₀, ← eisToComplex_star, star_pow, star_chiC, neg_pow, map_mul, map_pow, map_neg,
    map_one]
  have h1 : ((-1 : ℂ) ^ f) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hne : ((-1 : ℂ) ^ f) ≠ 0 := pow_ne_zero f (by norm_num)
  have hcf : chiC ^ f ≠ 0 := pow_ne_zero f chiC_ne_zero
  field_simp [hne, hcf]
  rw [h1, mul_one]

/-- Finite sums of elements in `ℛ_{3,χ}` lie in `ℛ_{3,χ}`. -/
theorem isInEisensteinLoc_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ)
    (hg : ∀ i ∈ s, IsInEisensteinLoc (g i)) : IsInEisensteinLoc (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact isInEisensteinLoc_add (hg a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The smallest denominator exponent `sde(z)` of `z ∈ ℛ_{3,χ}`: the smallest `f : ℕ` such that
`z * χ^f ∈ ℛ₃` (`main.tex:579`). Returns `0` outside `ℛ_{3,χ}`. -/
noncomputable def sde (z : ℂ) : ℕ := by
  classical
  exact if h : IsInEisensteinLoc z then
    Nat.find ((isInEisensteinLoc_iff_exists_mul_pow z).mp h)
  else 0

/-- For `z ∈ ℛ_{3,χ}`, `z * χ^(sde z)` is an Eisenstein integer (`main.tex:579`). -/
theorem sde_spec {z : ℂ} (hz : IsInEisensteinLoc z) :
    z * chiC ^ sde z ∈ Set.range eisToComplex := by
  classical
  simp only [sde, hz, ↓reduceDIte]
  exact Nat.find_spec ((isInEisensteinLoc_iff_exists_mul_pow z).mp hz)

/-- Minimality of `sde`: if `z * χ^f ∈ ℛ₃`, then `sde z ≤ f` (`main.tex:579`). -/
theorem sde_le_of_mul_chiC_pow_mem {z : ℂ} {f : ℕ}
    (h : z * chiC ^ f ∈ Set.range eisToComplex) : sde z ≤ f := by
  classical
  have hz : IsInEisensteinLoc z := (isInEisensteinLoc_iff_exists_mul_pow z).mpr ⟨f, h⟩
  simp only [sde, hz, ↓reduceDIte]
  exact Nat.find_min' _ h

/-- Minimality strict form: if `k < sde z`, then `z * χ^k ∉ ℛ₃`. -/
theorem not_mul_chiC_pow_mem_of_lt_sde {z : ℂ} {k : ℕ}
    (hk : k < sde z) : z * chiC ^ k ∉ Set.range eisToComplex := by
  intro hmem
  exact absurd (sde_le_of_mul_chiC_pow_mem hmem) (not_le.mpr hk)

/-- `sde z = 0` iff `z ∈ ℛ₃` (for `z ∈ ℛ_{3,χ}`). -/
theorem sde_eq_zero_iff {z : ℂ} (hz : IsInEisensteinLoc z) :
    sde z = 0 ↔ z ∈ Set.range eisToComplex := by
  constructor
  · intro h0
    have := sde_spec hz
    rwa [h0, pow_zero, mul_one] at this
  · intro hmem
    exact Nat.eq_zero_of_le_zero (sde_le_of_mul_chiC_pow_mem (f := 0) (by simpa using hmem))

@[simp] theorem sde_eisToComplex (a : EisensteinInt) : sde (eisToComplex a) = 0 :=
  (sde_eq_zero_iff (isInEisensteinLoc_eisToComplex a)).mpr ⟨a, rfl⟩

@[simp] theorem sde_zero : sde 0 = 0 := by
  simpa using sde_eisToComplex 0

@[simp] theorem sde_one : sde 1 = 0 := by
  simpa using sde_eisToComplex 1

/-- For `z = a / χ^f`, `sde z ≤ f`. -/
theorem sde_div_chiC_pow_le (a : EisensteinInt) (f : ℕ) :
    sde (eisToComplex a / chiC ^ f) ≤ f :=
  sde_le_of_mul_chiC_pow_mem ⟨a, by rw [div_mul_cancel₀ _ (pow_ne_zero f chiC_ne_zero)]⟩

/-- If `a` is not divisible by `χ` in `ℛ₃`, then `sde (a / χ^f) = f`. -/
theorem sde_div_chiC_pow_eq {a : EisensteinInt} {f : ℕ} (hndvd : ¬ chiEis ∣ a) :
    sde (eisToComplex a / chiC ^ f) = f := by
  apply le_antisymm (sde_div_chiC_pow_le a f)
  by_contra hlt
  push Not at hlt
  have hmem := sde_spec (isInEisensteinLoc_div_chiC_pow a f)
  rcases hmem with ⟨b, hb⟩
  set k := sde (eisToComplex a / chiC ^ f)
  have hsub : f = (f - k) + k := (Nat.sub_add_cancel (le_of_lt hlt)).symm
  have hpos : 1 ≤ f - k := Nat.sub_pos_of_lt hlt
  have heq : eisToComplex a = eisToComplex (b * chiEis ^ (f - k)) := by
    rw [map_mul, map_pow, eisToComplex_chiEis, hb]
    have hne : chiC ^ f ≠ 0 := pow_ne_zero f chiC_ne_zero
    calc eisToComplex a = (eisToComplex a / chiC ^ f) * chiC ^ f := by
          rw [div_mul_cancel₀ _ hne]
      _ = (eisToComplex a / chiC ^ f) * (chiC ^ (f - k) * chiC ^ k) := by
          rw [← pow_add, ← hsub]
      _ = (eisToComplex a / chiC ^ f) * chiC ^ k * chiC ^ (f - k) := by ring
  have ha : a = b * chiEis ^ (f - k) := eisToComplex_injective heq
  apply hndvd
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
  refine ⟨b * chiEis ^ m, ?_⟩
  rw [ha, hm, pow_succ]; ring

/-- `sde (z + w) ≤ max (sde z) (sde w)` for `z, w ∈ ℛ_{3,χ}`. -/
theorem sde_add_le_max {z w : ℂ} (hz : IsInEisensteinLoc z) (hw : IsInEisensteinLoc w) :
    sde (z + w) ≤ max (sde z) (sde w) := by
  obtain ⟨a, ha⟩ := sde_spec hz
  obtain ⟨b, hb⟩ := sde_spec hw
  set m := max (sde z) (sde w)
  have hzm : sde z ≤ m := le_max_left _ _
  have hwm : sde w ≤ m := le_max_right _ _
  apply sde_le_of_mul_chiC_pow_mem
  refine ⟨a * chiEis ^ (m - sde z) + b * chiEis ^ (m - sde w), ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, eisToComplex_chiEis, ha, hb, add_mul]
  congr 1
  · rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hzm]
  · rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hwm]

/-- `sde (z * w) ≤ sde z + sde w` for `z, w ∈ ℛ_{3,χ}`. -/
theorem sde_mul_le_add {z w : ℂ} (hz : IsInEisensteinLoc z) (hw : IsInEisensteinLoc w) :
    sde (z * w) ≤ sde z + sde w := by
  obtain ⟨a, ha⟩ := sde_spec hz
  obtain ⟨b, hb⟩ := sde_spec hw
  apply sde_le_of_mul_chiC_pow_mem
  refine ⟨a * b, ?_⟩
  rw [map_mul, ha, hb, pow_add]; ring

/-- `sde` of a finite sum is at most a uniform bound `B`. -/
theorem sde_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) (B : ℕ)
    (hg : ∀ i ∈ s, IsInEisensteinLoc (g i)) (hB : ∀ i ∈ s, sde (g i) ≤ B) :
    sde (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hgt : IsInEisensteinLoc (∑ i ∈ t, g i) :=
      isInEisensteinLoc_sum t g (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
    have h1 := sde_add_le_max (hg a (Finset.mem_insert_self a t)) hgt
    exact le_trans h1 (max_le (hB a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hB i (Finset.mem_insert_of_mem hi))))

/-- `sde (star z) = sde z` for `z ∈ ℛ_{3,χ}`. -/
theorem sde_star {z : ℂ} (hz : IsInEisensteinLoc z) : sde (star z) = sde z := by
  have hle : ∀ {w : ℂ}, IsInEisensteinLoc w → sde (star w) ≤ sde w := by
    intro w hw
    obtain ⟨a, ha⟩ := sde_spec hw
    apply sde_le_of_mul_chiC_pow_mem
    refine ⟨(-1 : EisensteinInt) ^ sde w * star a, ?_⟩
    have h1 : ((-1 : ℂ) ^ sde w) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [map_mul, map_pow, map_neg, map_one, eisToComplex_star, ha, star_mul', star_pow, star_chiC,
      neg_pow chiC]
    calc (-1 : ℂ) ^ sde w * (star w * ((-1) ^ sde w * chiC ^ sde w))
        = ((-1 : ℂ) ^ sde w) ^ 2 * (star w * chiC ^ sde w) := by ring
      _ = star w * chiC ^ sde w := by rw [h1, one_mul]
  exact le_antisymm (hle hz) (by simpa using hle (isInEisensteinLoc_star hz))

/-! ### 3. Frobenius Norm on Complex Matrices -/

/-- The Frobenius norm `‖A‖_F = √(∑ i j, ‖A i j‖²)` of a complex matrix (`main.tex:234`). -/
noncomputable def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)

/-- Nonnegativity of `frobeniusNorm`. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A :=
  Real.sqrt_nonneg _

/-- Squared Frobenius norm `‖A‖_F² = ∑ i j, ‖A i j‖²` (`main.tex:234`). -/
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact agreement between `frobeniusNorm` and Mathlib's `Matrix.frobeniusNormedAddCommGroup`
norm (`main.tex:234`). -/
theorem frobeniusNorm_eq_mathlib_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) :
    frobeniusNorm A = @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm A := by
  let _ : NormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusNormedAddCommGroup
  rw [Matrix.frobenius_norm_def, frobeniusNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two]

/-- Trace characterization `‖A‖_F² = Re(tr(Aᴴ A))` (`main.tex:234`). -/
theorem frobeniusNorm_sq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = ((Aᴴ * A).trace).re := by
  rw [frobeniusNorm_sq, Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  have h : (starRingEnd ℂ (A i j) * A i j).re = Complex.normSq (A i j) := by
    rw [mul_comm, Complex.mul_conj]
    simp
  rw [h, Complex.sq_norm]

/-- `frobeniusNorm Aᴴ = frobeniusNorm A`. -/
theorem frobeniusNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm Aᴴ = frobeniusNorm A := by
  rw [frobeniusNorm, frobeniusNorm, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.conjTranspose_apply]

/-- Unitary left-invariance of `frobeniusNorm`: `‖U * A‖_F = ‖A‖_F` for `U ∈ U(m)`. -/
theorem frobeniusNorm_mul_left_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    frobeniusNorm (U * A) = frobeniusNorm A := by
  have hsq : frobeniusNorm (U * A) ^ 2 = frobeniusNorm A ^ 2 := by
    rw [frobeniusNorm_sq_eq_trace_re, frobeniusNorm_sq_eq_trace_re, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
  nlinarith [frobeniusNorm_nonneg (U * A), frobeniusNorm_nonneg A]

/-- Unitary right-invariance of `frobeniusNorm`: `‖A * U‖_F = ‖A‖_F` for `U ∈ U(n)`. -/
theorem frobeniusNorm_mul_right_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix m n ℂ) :
    frobeniusNorm (A * U) = frobeniusNorm A := by
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  rw [← frobeniusNorm_conjTranspose (A * U), Matrix.conjTranspose_mul,
    frobeniusNorm_mul_left_unitary hU', frobeniusNorm_conjTranspose]

/-- `frobeniusNorm A = 0 ↔ A = 0`. -/
theorem frobeniusNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 = 0 := by
      rw [← frobeniusNorm_sq, h]; norm_num
    ext i j
    have hi : ∑ j' : n, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsq i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl; simp [frobeniusNorm]

/-! ### 4. Qutrit Gates, Clifford+R Group, and `U(3, ℛ_{3,χ})` -/

/-- The qutrit Hadamard gate `H = (1/(i√3)) [1,1,1; 1,ω,ω²; 1,ω²,ω]` (`main.tex:174-178`). -/
noncomputable def qutritH : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ omegaC ^ (i.val * j.val) / chiC

/-- The qutrit phase gate `S = Diag(1, ω, 1)` (`main.tex:179`). -/
noncomputable def qutritS : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i ↦ if i = 1 then omegaC else 1

/-- The metaplectic non-Clifford gate `R = Diag(1, 1, -1)` (`main.tex:134, 179`). -/
def qutritR : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i ↦ if i = 2 then (-1 : ℂ) else 1

/-- The cyclic shift gate `X` sending `|0⟩ ↦ |1⟩ ↦ |2⟩ ↦ |0⟩` (`main.tex:183-187`). -/
def qutritX : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then (1 : ℂ) else 0

/-- The `(0, 1)` swap matrix `X_{(0,1)}` (`main.tex:191, 435`). -/
def qutritX01 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (1 : ℂ) else 0

/-- The `(1, 2)` swap matrix `X_{(1,2)}` (`main.tex:192`). -/
def qutritX12 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℂ) else 0

/-- The diagonal Clifford phase gate `D(a, b, c) = diag(ωᵃ, ωᵇ, ωᶜ)` (`main.tex:187`). -/
noncomputable def qutritD (a b c : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i ↦
    if i = 0 then omegaC ^ a.val else if i = 1 then omegaC ^ b.val else omegaC ^ c.val

/-- The target diagonal two-level rotation `R^Z_{(0,1)}(θ) = Diag(e^{-iθ/2}, e^{iθ/2}, 1)`
(`main.tex:226`). -/
noncomputable def qutritRZ01 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal fun i ↦
    if i = 0 then Complex.exp (-(θ / 2 : ℝ) * Complex.I)
    else if i = 1 then Complex.exp ((θ / 2 : ℝ) * Complex.I)
    else 1

/-- The two-qutrit entangling `CSum` gate `CSum |i⟩|j⟩ = |i⟩|i + j mod 3⟩` (`main.tex:142`). -/
def csumGate : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = q.1 + q.2 then (1 : ℂ) else 0

/-- The Householder reflection matrix `R_u = I - 2 u uᴴ` associated to `u ∈ ℂ³`
(`main.tex:429`). -/
def householderMatrix (u : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 : ℂ) • Matrix.vecMulVec u (star u)

/-- The target unit vector `u(θ) = (1/√2)(e^{iθ/2}, -1, 0)^T` for Householder synthesis of
`R^Z_{(0,1)}(θ)` (`main.tex:438`). -/
noncomputable def householderTargetVec (θ : ℝ) : Fin 3 → ℂ := fun i ↦
  match i with
  | ⟨0, _⟩ => Complex.exp ((θ / 2 : ℝ) * Complex.I) / (Real.sqrt 2 : ℂ)
  | ⟨1, _⟩ => -(1 : ℂ) / (Real.sqrt 2 : ℂ)
  | ⟨2, _⟩ => 0

@[simp] theorem qutritH_apply (i j : Fin 3) :
    qutritH i j = omegaC ^ (i.val * j.val) / chiC := by rfl

@[simp] theorem qutritS_apply (i j : Fin 3) :
    qutritS i j = if i = j then (if i = 1 then omegaC else 1) else 0 := by
  simp [qutritS, Matrix.diagonal_apply]

@[simp] theorem qutritR_apply (i j : Fin 3) :
    qutritR i j = if i = j then (if i = 2 then (-1 : ℂ) else 1) else 0 := by
  simp [qutritR, Matrix.diagonal_apply]

@[simp] theorem qutritX_apply (i j : Fin 3) :
    qutritX i j =
      if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) then (1 : ℂ) else 0 := by rfl

@[simp] theorem qutritX01_apply (i j : Fin 3) :
    qutritX01 i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 2) then (1 : ℂ) else 0 := by rfl

@[simp] theorem qutritX12_apply (i j : Fin 3) :
    qutritX12 i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℂ) else 0 := by rfl

@[simp] theorem qutritD_apply (a b c : Fin 3) (i j : Fin 3) :
    qutritD a b c i j =
      if i = j then
        if i = 0 then omegaC ^ a.val else if i = 1 then omegaC ^ b.val else omegaC ^ c.val
      else 0 := by
  simp [qutritD, Matrix.diagonal_apply]

@[simp] theorem qutritRZ01_apply (θ : ℝ) (i j : Fin 3) :
    qutritRZ01 θ i j =
      if i = j then
        if i = 0 then Complex.exp (-(θ / 2 : ℝ) * Complex.I)
        else if i = 1 then Complex.exp ((θ / 2 : ℝ) * Complex.I)
        else 1
      else 0 := by
  simp [qutritRZ01, Matrix.diagonal_apply]

@[simp] theorem csumGate_apply (p q : Fin 3 × Fin 3) :
    csumGate p q = if p.1 = q.1 ∧ p.2 = q.1 + q.2 then (1 : ℂ) else 0 := by rfl

@[simp] theorem householderMatrix_apply (u : Fin 3 → ℂ) (i j : Fin 3) :
    householderMatrix u i j = (if i = j then 1 else 0) - 2 * u i * star (u j) := by
  simp [householderMatrix, Matrix.one_apply, Matrix.vecMulVec_apply, mul_assoc]

@[simp] theorem householderTargetVec_zero (θ : ℝ) :
    householderTargetVec θ 0 = Complex.exp ((θ / 2 : ℝ) * Complex.I) / (Real.sqrt 2 : ℂ) := by rfl

@[simp] theorem householderTargetVec_one (θ : ℝ) :
    householderTargetVec θ 1 = -(1 : ℂ) / (Real.sqrt 2 : ℂ) := by rfl

@[simp] theorem householderTargetVec_two (θ : ℝ) :
    householderTargetVec θ 2 = 0 := by rfl

/-- Powers of `ω` depend only on the exponent modulo `3`. -/
theorem omegaC_pow_mod_three (n : ℕ) : omegaC ^ n = omegaC ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omegaC_cube, one_pow, one_mul]

/-- `qutritH` is unitary (`main.tex:174`). -/
theorem qutritH_mem_unitaryGroup : qutritH ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritH_apply, Matrix.one_apply, star_div₀, star_pow,
    star_omegaC, star_chiC]
  have hne : chiC ≠ 0 := chiC_ne_zero
  have hsq : chiC ^ 2 = -3 := chiC_sq
  have hw := omegaC_sq_add_omegaC_add_one
  have hw3 : omegaC ^ 3 = 1 := omegaC_cube
  have hw4 : omegaC ^ 4 = omegaC := by rw [omegaC_pow_mod_three]; simp
  have hw5 : omegaC ^ 5 = omegaC ^ 2 := by rw [omegaC_pow_mod_three]
  have hw6 : omegaC ^ 6 = 1 := by rw [omegaC_pow_mod_three]; simp
  have hw8 : omegaC ^ 8 = omegaC ^ 2 := by rw [omegaC_pow_mod_three]
  have hw10 : omegaC ^ 10 = omegaC := by rw [omegaC_pow_mod_three]; simp
  have hw12 : omegaC ^ 12 = 1 := by rw [omegaC_pow_mod_three]; simp
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      mul_zero, zero_mul, mul_one, one_mul, pow_zero, pow_one, ↓reduceIte, Fin.reduceEq] <;>
    field_simp [hne] <;>
    ring_nf <;>
    (try simp only [hw3, hw4, hw5, hw6, hw8, hw10, hw12]) <;>
    first
    | linear_combination -hsq
    | linear_combination -hw

/-- `qutritS` is unitary (`main.tex:179`). -/
theorem qutritS_mem_unitaryGroup : qutritS ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritS_apply, Matrix.one_apply]
  have hws : (starRingEnd ℂ) omegaC * omegaC = 1 := by
    rw [← Complex.star_def, star_omegaC, ← pow_succ, omegaC_cube]
  fin_cases i <;> fin_cases j <;> simp [hws]

/-- `qutritR` is unitary (`main.tex:179`). -/
theorem qutritR_mem_unitaryGroup : qutritR ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, qutritR_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- `qutritH` as an element of `Matrix.unitaryGroup (Fin 3) ℂ`. -/
noncomputable def qutritHUnitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨qutritH, qutritH_mem_unitaryGroup⟩

/-- `qutritS` as an element of `Matrix.unitaryGroup (Fin 3) ℂ`. -/
noncomputable def qutritSUnitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨qutritS, qutritS_mem_unitaryGroup⟩

/-- `qutritR` as an element of `Matrix.unitaryGroup (Fin 3) ℂ`. -/
def qutritRUnitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨qutritR, qutritR_mem_unitaryGroup⟩

@[simp] theorem qutritHUnitary_coe : qutritHUnitary.1 = qutritH := by rfl
@[simp] theorem qutritSUnitary_coe : qutritSUnitary.1 = qutritS := by rfl
@[simp] theorem qutritRUnitary_coe : qutritRUnitary.1 = qutritR := by rfl

theorem qutritS_eq_diagonal :
    qutritS = Matrix.diagonal (fun i : Fin 3 ↦ if i = 1 then omegaC else 1) := by rfl

theorem qutritR_eq_diagonal :
    qutritR = Matrix.diagonal (fun i : Fin 3 ↦ if i = 2 then (-1 : ℂ) else 1) := by rfl

theorem qutritD_eq_diagonal (a b c : Fin 3) :
    qutritD a b c = Matrix.diagonal (fun i : Fin 3 ↦
      if i = 0 then omegaC ^ a.val else if i = 1 then omegaC ^ b.val else omegaC ^ c.val) := by rfl

/-- The single-qutrit Clifford+R group `(C + R)₃ = ⟨H, S, R⟩ ≤ U(3)` (`main.tex:171-180`). -/
noncomputable def cliffordRGroup : Subgroup (Matrix.unitaryGroup (Fin 3) ℂ) :=
  Subgroup.closure {qutritHUnitary, qutritSUnitary, qutritRUnitary}

theorem cliffordRGroup_eq_closure :
    cliffordRGroup = Subgroup.closure {qutritHUnitary, qutritSUnitary, qutritRUnitary} := by rfl

/-- The unitary group over the localized Eisenstein ring `U(3, ℛ_{3,χ}) ≤ U(3)`
(`main.tex:207`). -/
def unitaryEisensteinLoc : Subgroup (Matrix.unitaryGroup (Fin 3) ℂ) where
  carrier := {U | ∀ i j, IsInEisensteinLoc (U.1 i j)}
  mul_mem' {U V} hU hV i j := by
    change IsInEisensteinLoc ((U.1 * V.1) i j)
    rw [Matrix.mul_apply]
    exact isInEisensteinLoc_sum _ _ fun k _ ↦ isInEisensteinLoc_mul (hU i k) (hV k j)
  one_mem' i j := by
    change IsInEisensteinLoc ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j)
    rw [Matrix.one_apply]
    split_ifs <;> simp
  inv_mem' {U} hU i j := by
    change IsInEisensteinLoc ((star U.1) i j)
    exact isInEisensteinLoc_star (hU j i)

/-- Membership criterion for `unitaryEisensteinLoc`. -/
theorem mem_unitaryEisensteinLoc_iff (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    U ∈ unitaryEisensteinLoc ↔ ∀ i j, IsInEisensteinLoc (U.1 i j) :=
  Iff.rfl

/-! ### 5. Search Parameters, Eisenstein Lattices, and Search Regions -/

/-- The threshold `η(ε) = 1 - ε²/2` (`main.tex:258`). -/
noncomputable def eta (ε : ℝ) : ℝ := 1 - ε ^ 2 / 2

/-- The ceiling-half exponent `⌈f/2⌉ = (f + 1) / 2` (`main.tex:262`). -/
def ceilHalf (f : ℕ) : ℕ := (f + 1) / 2

/-- The parity residue `f̄ = f mod 2` (`main.tex:264`). -/
def modTwo (f : ℕ) : ℕ := f % 2

/-- The variable-change factor `Γ(f) = (-1)^⌈f/2⌉ χ^(f mod 2)` in `ℛ₃` (`main.tex:269, 368`). -/
def gammaFactor (f : ℕ) : EisensteinInt :=
  (-1 : EisensteinInt) ^ ceilHalf f * chiEis ^ modTwo f

/-- The inner hyperplane distance `r₁(f, ε) = 3^⌈f/2⌉ η(ε)` (`main.tex:302`). -/
noncomputable def radiusR1 (f : ℕ) (ε : ℝ) : ℝ := (3 : ℝ) ^ ceilHalf f * eta ε

/-- The outer ball radius `r₂(f) = 3^⌈f/2⌉` (`main.tex:302`). -/
noncomputable def radiusR2 (f : ℕ) : ℝ := (3 : ℝ) ^ ceilHalf f

theorem eta_eq (ε : ℝ) : eta ε = 1 - ε ^ 2 / 2 := by rfl
theorem ceilHalf_eq (f : ℕ) : ceilHalf f = (f + 1) / 2 := by rfl
theorem modTwo_eq (f : ℕ) : modTwo f = f % 2 := by rfl
theorem gammaFactor_eq (f : ℕ) :
    gammaFactor f = (-1 : EisensteinInt) ^ ceilHalf f * chiEis ^ modTwo f := by rfl
theorem radiusR1_eq (f : ℕ) (ε : ℝ) : radiusR1 f ε = (3 : ℝ) ^ ceilHalf f * eta ε := by rfl
theorem radiusR2_eq (f : ℕ) : radiusR2 f = (3 : ℝ) ^ ceilHalf f := by rfl

/-- Fundamental exponent identity `2 ⌈f/2⌉ - (f mod 2) = f` (`main.tex:759`). -/
theorem two_mul_ceilHalf_sub_modTwo (f : ℕ) : 2 * ceilHalf f - modTwo f = f := by
  simp only [ceilHalf, modTwo]; omega

/-- Equivalent additive form `2 ⌈f/2⌉ = f + (f mod 2)`. -/
theorem two_mul_ceilHalf_eq (f : ℕ) : 2 * ceilHalf f = f + modTwo f := by
  simp only [ceilHalf, modTwo]; omega

/-- Positivity of `radiusR2 f`. -/
theorem radiusR2_pos (f : ℕ) : 0 < radiusR2 f := by
  unfold radiusR2; positivity

/-- The lattice basis matrix `B₁ = [[1, -1/2], [0, √3/2]]` for `ℒ₁ ⊂ ℝ²` (`main.tex:293`). -/
noncomputable def eisBasisB1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => -(1 / 2)
    | ⟨1, _⟩, ⟨0, _⟩ => 0
    | ⟨1, _⟩, ⟨1, _⟩ => Real.sqrt 3 / 2

/-- Entry formula for the 2D Eisenstein lattice basis matrix `B₁`. -/
@[simp] theorem eisBasisB1_apply (i j : Fin 2) :
    eisBasisB1 i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => -(1 / 2)
      | ⟨1, _⟩, ⟨0, _⟩ => 0
      | ⟨1, _⟩, ⟨1, _⟩ => Real.sqrt 3 / 2 := by rfl

/-- Embedding of an Eisenstein integer `x₁ + x₂ω` into `ℝ²` as `(x₁ - x₂/2, (√3/2) x₂)^T`
(`main.tex:285`). -/
noncomputable def eisToR2 (x : EisensteinInt) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | ⟨0, _⟩ => (x.re : ℝ) - (x.im : ℝ) / 2
    | ⟨1, _⟩ => (x.im : ℝ) * Real.sqrt 3 / 2

@[simp] theorem eisToR2_zero (x : EisensteinInt) :
    eisToR2 x 0 = (x.re : ℝ) - (x.im : ℝ) / 2 := by rfl

@[simp] theorem eisToR2_one (x : EisensteinInt) :
    eisToR2 x 1 = (x.im : ℝ) * Real.sqrt 3 / 2 := by rfl

/-- The 2D Eisenstein lattice `ℒ₁ = { B₁ x | x ∈ ℤ² } ⊂ ℝ²` (`main.tex:288`). -/
noncomputable def eisLatticeL1 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range fun j : Fin 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ eisBasisB1 i j))

/-- Definitional expansion of `eisLatticeL1` as a `ℤ`-span of the columns of `B₁`. -/
theorem eisLatticeL1_eq :
    eisLatticeL1 =
      Submodule.span ℤ
        (Set.range fun j : Fin 2 ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ eisBasisB1 i j)) := by rfl

/-- The 2D circular-segment search region
`{ y ∈ ℝ² | y₀ cos α + y₁ sin α ≥ r₁ ∧ ‖y‖² ≤ r₂² }` (`main.tex:307`). -/
def searchRegion2D (α r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | y 0 * Real.cos α + y 1 * Real.sin α ≥ r₁ ∧ (y 0) ^ 2 + (y 1) ^ 2 ≤ r₂ ^ 2}

theorem mem_searchRegion2D_iff {α r₁ r₂ : ℝ} {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ searchRegion2D α r₁ r₂ ↔
      y 0 * Real.cos α + y 1 * Real.sin α ≥ r₁ ∧ (y 0) ^ 2 + (y 1) ^ 2 ≤ r₂ ^ 2 :=
  Iff.rfl

/-- The 4D lattice basis matrix `B₂ = B₁ ⊕ B₁` for `ℒ₂ ⊂ ℝ⁴` (`main.tex:486`). -/
noncomputable def eisBasisB2 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => -(1 / 2)
    | ⟨1, _⟩, ⟨1, _⟩ => Real.sqrt 3 / 2
    | ⟨2, _⟩, ⟨2, _⟩ => 1
    | ⟨2, _⟩, ⟨3, _⟩ => -(1 / 2)
    | ⟨3, _⟩, ⟨3, _⟩ => Real.sqrt 3 / 2
    | _, _ => 0

/-- Entry formula for the 4D Eisenstein lattice basis matrix `B₂ = B₁ ⊕ B₁`. -/
@[simp] theorem eisBasisB2_apply (i j : Fin 4) :
    eisBasisB2 i j =
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨1, _⟩ => -(1 / 2)
      | ⟨1, _⟩, ⟨1, _⟩ => Real.sqrt 3 / 2
      | ⟨2, _⟩, ⟨2, _⟩ => 1
      | ⟨2, _⟩, ⟨3, _⟩ => -(1 / 2)
      | ⟨3, _⟩, ⟨3, _⟩ => Real.sqrt 3 / 2
      | _, _ => 0 := by rfl

/-- Embedding of a pair `(v₁, v₂)` of Eisenstein integers into `ℝ⁴` (`main.tex:481`). -/
noncomputable def eisPairToR4 (v₁ v₂ : EisensteinInt) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | ⟨0, _⟩ => (v₁.re : ℝ) - (v₁.im : ℝ) / 2
    | ⟨1, _⟩ => (v₁.im : ℝ) * Real.sqrt 3 / 2
    | ⟨2, _⟩ => (v₂.re : ℝ) - (v₂.im : ℝ) / 2
    | ⟨3, _⟩ => (v₂.im : ℝ) * Real.sqrt 3 / 2

@[simp] theorem eisPairToR4_zero (v₁ v₂ : EisensteinInt) :
    eisPairToR4 v₁ v₂ 0 = (v₁.re : ℝ) - (v₁.im : ℝ) / 2 := by rfl

@[simp] theorem eisPairToR4_one (v₁ v₂ : EisensteinInt) :
    eisPairToR4 v₁ v₂ 1 = (v₁.im : ℝ) * Real.sqrt 3 / 2 := by rfl

@[simp] theorem eisPairToR4_two (v₁ v₂ : EisensteinInt) :
    eisPairToR4 v₁ v₂ 2 = (v₂.re : ℝ) - (v₂.im : ℝ) / 2 := by rfl

@[simp] theorem eisPairToR4_three (v₁ v₂ : EisensteinInt) :
    eisPairToR4 v₁ v₂ 3 = (v₂.im : ℝ) * Real.sqrt 3 / 2 := by rfl

/-- The 4D Eisenstein lattice `ℒ₂ = { B₂ x | x ∈ ℤ⁴ } ⊂ ℝ⁴` (`main.tex:484`). -/
noncomputable def eisLatticeL2 : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) :=
  Submodule.span ℤ (Set.range fun j : Fin 4 ↦ WithLp.toLp 2 (fun i : Fin 4 ↦ eisBasisB2 i j))

/-- Definitional expansion of `eisLatticeL2` as a `ℤ`-span of the columns of `B₂`. -/
theorem eisLatticeL2_eq :
    eisLatticeL2 =
      Submodule.span ℤ
        (Set.range fun j : Fin 4 ↦ WithLp.toLp 2 (fun i : Fin 4 ↦ eisBasisB2 i j)) := by rfl

/-- The real 4-vector `u(θ) = (1/√2)(cos(θ/2), sin(θ/2), -1, 0)^T` (`main.tex:331, 510`). -/
noncomputable def householderTargetVecR4 (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i ↦
    match i with
    | ⟨0, _⟩ => Real.cos (θ / 2) / Real.sqrt 2
    | ⟨1, _⟩ => Real.sin (θ / 2) / Real.sqrt 2
    | ⟨2, _⟩ => -1 / Real.sqrt 2
    | ⟨3, _⟩ => 0

@[simp] theorem householderTargetVecR4_zero (θ : ℝ) :
    householderTargetVecR4 θ 0 = Real.cos (θ / 2) / Real.sqrt 2 := by rfl

@[simp] theorem householderTargetVecR4_one (θ : ℝ) :
    householderTargetVecR4 θ 1 = Real.sin (θ / 2) / Real.sqrt 2 := by rfl

@[simp] theorem householderTargetVecR4_two (θ : ℝ) :
    householderTargetVecR4 θ 2 = -1 / Real.sqrt 2 := by rfl

@[simp] theorem householderTargetVecR4_three (θ : ℝ) :
    householderTargetVecR4 θ 3 = 0 := by rfl

/-- The 4D hyperspherical cap `𝒟(u, f, ε) = { y ∈ ℝ⁴ | ⟨u, y⟩ ≥ r₁ ∧ ‖y‖² ≤ r₂² }`
(`main.tex:491-495`). -/
def searchCap4D (u : EuclideanSpace ℝ (Fin 4)) (f : ℕ) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | ∑ i : Fin 4, u i * y i ≥ radiusR1 f ε ∧ ∑ i : Fin 4, (y i) ^ 2 ≤ radiusR2 f ^ 2}

theorem mem_searchCap4D_iff {u : EuclideanSpace ℝ (Fin 4)} {f : ℕ} {ε : ℝ}
    {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ searchCap4D u f ε ↔
      ∑ i : Fin 4, u i * y i ≥ radiusR1 f ε ∧ ∑ i : Fin 4, (y i) ^ 2 ≤ radiusR2 f ^ 2 :=
  Iff.rfl

/-- Predicate stating that `(v₁, v₂, v₃) / χ^f` is a unit Eisenstein vector (`main.tex:433`). -/
def IsUnitEisensteinVec (f : ℕ) (v₁ v₂ v₃ : EisensteinInt) : Prop :=
  v₁.norm + v₂.norm + v₃.norm = (3 : ℤ) ^ f

theorem isUnitEisensteinVec_iff (f : ℕ) (v₁ v₂ v₃ : EisensteinInt) :
    IsUnitEisensteinVec f v₁ v₂ v₃ ↔ v₁.norm + v₂.norm + v₃.norm = (3 : ℤ) ^ f :=
  Iff.rfl

/-- The complex 3-vector `(v₁, v₂, v₃)^T / χ^f` associated to Eisenstein integers `v₁, v₂, v₃`
(`main.tex:433`). -/
noncomputable def eisensteinVecToComplex (f : ℕ) (v₁ v₂ v₃ : EisensteinInt) : Fin 3 → ℂ := fun i ↦
  match i with
  | ⟨0, _⟩ => eisToComplex v₁ / chiC ^ f
  | ⟨1, _⟩ => eisToComplex v₂ / chiC ^ f
  | ⟨2, _⟩ => eisToComplex v₃ / chiC ^ f

@[simp] theorem eisensteinVecToComplex_zero (f : ℕ) (v₁ v₂ v₃ : EisensteinInt) :
    eisensteinVecToComplex f v₁ v₂ v₃ 0 = eisToComplex v₁ / chiC ^ f := by rfl

@[simp] theorem eisensteinVecToComplex_one (f : ℕ) (v₁ v₂ v₃ : EisensteinInt) :
    eisensteinVecToComplex f v₁ v₂ v₃ 1 = eisToComplex v₂ / chiC ^ f := by rfl

@[simp] theorem eisensteinVecToComplex_two (f : ℕ) (v₁ v₂ v₃ : EisensteinInt) :
    eisensteinVecToComplex f v₁ v₂ v₃ 2 = eisToComplex v₃ / chiC ^ f := by rfl

end Papers.arxiv_2503_20203
