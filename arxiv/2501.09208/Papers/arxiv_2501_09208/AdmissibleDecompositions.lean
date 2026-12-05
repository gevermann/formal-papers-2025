module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, "Refined
   enumeration of two-rowed set-valued standard tableaux via two-coloured Motzkin paths",
   arXiv:2501.09208v2, https://arxiv.org/abs/2501.09208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09208.MotzkinWords
public import Papers.arxiv_2501_09208.WalkGeneratingFunctions
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Admissible Motzkin Words: Weight Algebra and Combinatorial Decompositions

This file supplies the `WeightPoly` / `WeightField` denominator non-vanishing helpers, unit
power-series inverses, block-sequence decompositions (`IsUpUmberBlock`, `IsDownDenimBlock`),
the combinatorial decomposition of `admissibleMotzkinGF 0 t`,
and algebraic bridge identities for `Papers.arxiv_2501_09208.AdmissibleGeneratingFunctions`.

## Main declarations

* `Papers.arxiv_2501_09208.WeightPoly`, `Papers.arxiv_2501_09208.WeightField`: polynomial
  weight ring `ℚ[x, y, α]` and its fraction field.
* `Papers.arxiv_2501_09208.admissibleMotzkinGF_zero_coeff_eq_sum`: finite-truncation
  generating-function decomposition of `admissibleMotzkinGF 0 t`.
* Cross-module Laurent/geometric helpers: `coeff_coe_nat`, `coeff_coe_neg_eq_zero`,
  `coeff_coe_X_pow_mul_eq_zero`, and `geom_sum_one_sub_mul_eq`.

## Source correspondence

In `main.tex` (`arXiv:2501.09208v2`), Section 3, proofs of
Propositions 9 and 10.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2501_09208

open HahnSeries PowerSeries
open scoped LaurentSeries PowerSeries

/-! ### Formal weight polynomial ring `ℚ[x, y, α]` and denominator non-vanishing helpers -/

/-- Three-variable polynomial ring `ℚ[x, y, α]` for symbolic weights `(x, y, α)`. -/
abbrev WeightPoly : Type := MvPolynomial (Fin 3) ℚ

/-- Fraction field `ℚ(x, y, α)` of `WeightPoly`. -/
abbrev WeightField : Type := FractionRing WeightPoly

/-- Polynomial indeterminate `x` in `WeightPoly`. -/
@[expose] noncomputable def wx : WeightPoly := MvPolynomial.X 0
/-- Polynomial indeterminate `y` in `WeightPoly`. -/
@[expose] noncomputable def wy : WeightPoly := MvPolynomial.X 1
/-- Polynomial indeterminate `α` in `WeightPoly`. -/
@[expose] noncomputable def wα : WeightPoly := MvPolynomial.X 2

/-- Embedded indeterminate `x` in `WeightField`. -/
@[expose] noncomputable def kx : WeightField := algebraMap WeightPoly WeightField wx
/-- Embedded indeterminate `y` in `WeightField`. -/
@[expose] noncomputable def ky : WeightField := algebraMap WeightPoly WeightField wy
/-- Embedded indeterminate `α` in `WeightField`. -/
@[expose] noncomputable def kα : WeightField := algebraMap WeightPoly WeightField wα

private theorem wx_ne_zero : wx ≠ 0 := MvPolynomial.X_ne_zero 0
private theorem wy_ne_zero : wy ≠ 0 := MvPolynomial.X_ne_zero 1
private theorem wα_ne_zero : wα ≠ 0 := MvPolynomial.X_ne_zero 2

theorem kx_ne_zero : kx ≠ 0 := by
  rw [kx, ← map_zero (algebraMap WeightPoly WeightField)]
  exact (IsFractionRing.injective WeightPoly WeightField).ne wx_ne_zero

theorem ky_ne_zero : ky ≠ 0 := by
  rw [ky, ← map_zero (algebraMap WeightPoly WeightField)]
  exact (IsFractionRing.injective WeightPoly WeightField).ne wy_ne_zero

theorem kα_ne_zero : kα ≠ 0 := by
  rw [kα, ← map_zero (algebraMap WeightPoly WeightField)]
  exact (IsFractionRing.injective WeightPoly WeightField).ne wα_ne_zero

private theorem one_add_single_mul_powerSeries_ne_zero {K : Type*} [Field K] (f : K⟦X⟧) :
    (1 + single 1 (1 : K) * (f : K⸨X⸩) : K⸨X⸩) ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_one, ↓reduceIte, HahnSeries.coeff_single_mul,
    one_mul, PowerSeries.coeff_coe, show (0 : ℤ) - 1 < 0 by omega, ↓reduceIte,
    add_zero, HahnSeries.coeff_zero] at hc
  exact one_ne_zero hc

/-- `1 - c z ≠ 0` in `K⸨X⸩` for all `c : K`. -/
theorem one_sub_C_mul_single_ne_zero {K : Type*} [Field K] (c : K) :
    (1 - HahnSeries.C c * single 1 1 : K⸨X⸩) ≠ 0 := by
  have h : (1 - HahnSeries.C c * single 1 1 : K⸨X⸩) =
      1 + single 1 1 * ((-PowerSeries.C c : K⟦X⟧) : K⸨X⸩) := by
    simp only [PowerSeries.coe_neg, PowerSeries.coe_C]; ring
  rw [h]; exact one_add_single_mul_powerSeries_ne_zero _

/-- `1 + c z M(z) ≠ 0` in `K⸨X⸩` for all `c x y α : K`. -/
theorem one_add_C_mul_single_mul_motzkinGF_ne_zero {K : Type*} [Field K] (c x y α : K) :
    (1 + HahnSeries.C c * single 1 1 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) ≠ 0 := by
  have h : (1 + HahnSeries.C c * single 1 1 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) =
      1 + single 1 1 * ((PowerSeries.C c * motzkinGF x y α : K⟦X⟧) : K⸨X⸩) := by
    rw [PowerSeries.coe_mul, HahnSeries.ofPowerSeries_C]; ring
  rw [h]; exact one_add_single_mul_powerSeries_ne_zero _

/-- `1 - c z^2 M(z)^2 ≠ 0` in `K⸨X⸩` for all `c x y α : K`. -/
theorem one_sub_C_mul_single_sq_mul_motzkinGF_sq_ne_zero {K : Type*} [Field K] (c x y α : K) :
    (1 - HahnSeries.C c * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2 : K⸨X⸩) ≠ 0 := by
  have h : (1 - HahnSeries.C c * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2 : K⸨X⸩) =
      1 + single 1 1 *
        ((-(PowerSeries.C c * PowerSeries.X * motzkinGF x y α ^ 2) : K⟦X⟧) : K⸨X⸩) := by
    simp only [PowerSeries.coe_neg, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C]; ring
  rw [h]; exact one_add_single_mul_powerSeries_ne_zero _

/-- `1 - c z - d z^2 M(z) ≠ 0` in `K⸨X⸩` for all `c d x y α : K`. -/
theorem one_sub_C_mul_single_sub_C_mul_single_sq_mul_motzkinGF_ne_zero {K : Type*} [Field K]
    (c d x y α : K) :
    (1 - HahnSeries.C c * single 1 1 -
      HahnSeries.C d * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) ≠ 0 := by
  have h : (1 - HahnSeries.C c * single 1 1 -
      HahnSeries.C d * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) =
      1 + single 1 1 *
        ((-(PowerSeries.C c + PowerSeries.C d * PowerSeries.X * motzkinGF x y α) : K⟦X⟧) :
          K⸨X⸩) := by
    simp only [PowerSeries.coe_neg, PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C]; ring
  rw [h]; exact one_add_single_mul_powerSeries_ne_zero _

/-- `c + α z M(z) ≠ 0` in `K⸨X⸩` whenever `c ≠ 0 ∨ α ≠ 0`. -/
theorem C_add_C_mul_single_mul_motzkinGF_ne_zero {K : Type*} [Field K] {c x y α : K}
    (hcα : c ≠ 0 ∨ α ≠ 0) :
    (HahnSeries.C c + HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) ≠ 0 := by
  intro h0
  rcases hcα with hc | hα
  · have h := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    exact hc (by simpa [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe] using h)
  · have h := congrArg (fun s : K⸨X⸩ ↦ s.coeff 1) h0
    exact hα (by simpa [HahnSeries.coeff_single_mul, PowerSeries.coeff_coe] using h)

/-- `1 + (x + y) z + α z^2 ≠ 0` in `K⸨X⸩` for all `x y α : K`. -/
theorem motzkinDenom_coe_ne_zero {K : Type*} [Field K] (x y α : K) :
    (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) ≠ 0 := by
  have h : (1 + HahnSeries.C (x + y) * single 1 1 + HahnSeries.C α * single 1 1 ^ 2 : K⸨X⸩) =
      1 + single 1 1 *
        ((PowerSeries.C (x + y) + PowerSeries.C α * PowerSeries.X : K⟦X⟧) : K⸨X⸩) := by
    simp only [PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_X,
      HahnSeries.ofPowerSeries_C]; ring
  rw [h]; exact one_add_single_mul_powerSeries_ne_zero _

theorem kx_add_kα_motzkinGF_ne_zero :
    (HahnSeries.C kx + HahnSeries.C kα * single 1 1 * (motzkinGF kx ky kα : WeightField⸨X⸩) :
      WeightField⸨X⸩) ≠ 0 :=
  C_add_C_mul_single_mul_motzkinGF_ne_zero (Or.inl kx_ne_zero)

theorem ky_add_kα_motzkinGF_ne_zero :
    (HahnSeries.C ky + HahnSeries.C kα * single 1 1 * (motzkinGF kx ky kα : WeightField⸨X⸩) :
      WeightField⸨X⸩) ≠ 0 :=
  C_add_C_mul_single_mul_motzkinGF_ne_zero (Or.inl ky_ne_zero)

theorem coeff_admissibleMotzkinGF_weightField (f t n : ℕ) :
    algebraMap WeightPoly WeightField ((admissibleMotzkinGF f t wx wy wα).coeff n) =
      ((admissibleMotzkinGF f t kx ky kα : WeightField⸨X⸩)).coeff n := by
  rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast,
    ← PowerSeries.coeff_map (algebraMap WeightPoly WeightField), map_admissibleMotzkinGF]
  rfl

/-! ### Unit power-series inverses and coefficient truncation helpers -/

private theorem isUnit_one_sub_C_mul_X {R : Type*} [CommRing R] (c : R) :
    IsUnit (1 - PowerSeries.C c * PowerSeries.X) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Power series `1 / (1 - c z)` in `R⟦X⟧`. -/
noncomputable def invOneSubCX {R : Type*} [CommRing R] (c : R) : R⟦X⟧ :=
  ((isUnit_one_sub_C_mul_X c).unit⁻¹ : R⟦X⟧ˣ).val

theorem invOneSubCX_mul {R : Type*} [CommRing R] (c : R) :
    invOneSubCX c * (1 - PowerSeries.C c * PowerSeries.X) = 1 := by
  have hs := (isUnit_one_sub_C_mul_X c).unit_spec
  change ((isUnit_one_sub_C_mul_X c).unit⁻¹ : R⟦X⟧ˣ).val *
      (1 - PowerSeries.C c * PowerSeries.X) = 1
  conv_lhs => rhs; rw [← hs]
  exact Units.inv_mul _

theorem invOneSubCX_coe {K : Type*} [Field K] (c : K) :
    (invOneSubCX c : K⸨X⸩) = 1 / (1 - HahnSeries.C c * single 1 1) := by
  refine eq_div_of_mul_eq (one_sub_C_mul_single_ne_zero c) ?_
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (invOneSubCX_mul c)
  simpa [HahnSeries.ofPowerSeries_C] using h

private theorem isUnit_one_add_C_mul_X_mul_M {R : Type*} [CommRing R] (c x y α : R) :
    IsUnit (1 + PowerSeries.C c * PowerSeries.X * motzkinGF x y α) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private theorem isUnit_one_sub_Q {R : Type*} [CommRing R] (x y α : R) :
    IsUnit (1 - PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Power series `1 / (1 + c z M(z))` in `R⟦X⟧`. -/
noncomputable def invOneAddCXM {R : Type*} [CommRing R] (c x y α : R) : R⟦X⟧ :=
  ((isUnit_one_add_C_mul_X_mul_M c x y α).unit⁻¹ : R⟦X⟧ˣ).val

theorem invOneAddCXM_mul {R : Type*} [CommRing R] (c x y α : R) :
    invOneAddCXM c x y α * (1 + PowerSeries.C c * PowerSeries.X * motzkinGF x y α) = 1 := by
  have hs := (isUnit_one_add_C_mul_X_mul_M c x y α).unit_spec
  change ((isUnit_one_add_C_mul_X_mul_M c x y α).unit⁻¹ : R⟦X⟧ˣ).val *
      (1 + PowerSeries.C c * PowerSeries.X * motzkinGF x y α) = 1
  conv_lhs => rhs; rw [← hs]
  exact Units.inv_mul _

theorem invOneAddCXM_coe {K : Type*} [Field K] (c x y α : K) :
    (invOneAddCXM c x y α : K⸨X⸩) =
      1 / (1 + HahnSeries.C c * single 1 1 * (motzkinGF x y α : K⸨X⸩)) := by
  refine eq_div_of_mul_eq (one_add_C_mul_single_mul_motzkinGF_ne_zero c x y α) ?_
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (invOneAddCXM_mul c x y α)
  simpa [HahnSeries.ofPowerSeries_C] using h

/-- Power series `1 / (1 - α z^2 M(z)^2)` in `R⟦X⟧`. -/
noncomputable def invOneSubQ {R : Type*} [CommRing R] (x y α : R) : R⟦X⟧ :=
  ((isUnit_one_sub_Q x y α).unit⁻¹ : R⟦X⟧ˣ).val

theorem invOneSubQ_mul {R : Type*} [CommRing R] (x y α : R) :
    invOneSubQ x y α * (1 - PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) = 1 := by
  have hs := (isUnit_one_sub_Q x y α).unit_spec
  change ((isUnit_one_sub_Q x y α).unit⁻¹ : R⟦X⟧ˣ).val *
      (1 - PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α ^ 2) = 1
  conv_lhs => rhs; rw [← hs]
  exact Units.inv_mul _

theorem invOneSubQ_coe {K : Type*} [Field K] (x y α : K) :
    (invOneSubQ x y α : K⸨X⸩) =
      1 / (1 - HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) ^ 2) := by
  refine eq_div_of_mul_eq (one_sub_C_mul_single_sq_mul_motzkinGF_sq_ne_zero α x y α) ?_
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (invOneSubQ_mul x y α)
  simpa [HahnSeries.ofPowerSeries_C] using h

private theorem coeff_X_pow_mul_eq_zero {R : Type*} [CommRing R] {k n : ℕ} (hk : n < k) (F : R⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X ^ k * F) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul']; simp [Nat.not_le.mpr hk]

theorem coeff_eq_of_sub_eq_X_pow_mul {R : Type*} [CommRing R] {A B F : R⟦X⟧} {n k : ℕ}
    (hk : n < k) (h : A - B = PowerSeries.X ^ k * F) :
    PowerSeries.coeff n A = PowerSeries.coeff n B := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [map_sub, coeff_X_pow_mul_eq_zero hk] at hc
  exact sub_eq_zero.mp hc

theorem coeff_coe_nat {K : Type*} [Field K] (F : K⟦X⟧) (n : ℕ) :
    (F : K⸨X⸩).coeff (n : ℤ) = F.coeff n := by
  rw [PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast]

theorem coeff_coe_neg_eq_zero {K : Type*} [Field K] {F : K⟦X⟧} {m : ℤ} (hm : m < 0) :
    (F : K⸨X⸩).coeff m = 0 := by
  rw [PowerSeries.coeff_coe, ite_eq_left hm]

theorem coeff_coe_X_pow_mul_eq_zero {K : Type*} [Field K] {k n : ℕ} (hk : n < k) (F : K⟦X⟧) :
    ((PowerSeries.X ^ k * F : K⟦X⟧) : K⸨X⸩).coeff (n : ℤ) = 0 := by
  rw [coeff_coe_nat, coeff_X_pow_mul_eq_zero hk]

/-! ### Block decompositions and admissible path combinatorics -/

/-- A single up-step followed by zero or more umber horizontal steps (`u h_u^*`). -/
def IsUpUmberBlock (w : List MotzkinLetter) : Prop :=
  ∃ k, w = .up :: List.replicate k .umber

/-- A single down-step followed by zero or more denim horizontal steps (`d h_d^*`). -/
def IsDownDenimBlock (w : List MotzkinLetter) : Prop :=
  ∃ k, w = .down :: List.replicate k .denim

/-- Concatenation of `m` blocks satisfying predicate `P`. -/
def IsSeqOfBlocks (P : List MotzkinLetter → Prop) : ℕ → List MotzkinLetter → Prop
  | 0, w => w = []
  | m + 1, w => ∃ b r, w = b ++ r ∧ P b ∧ IsSeqOfBlocks P m r

private theorem wordDelta_replicate_eq_zero (a : MotzkinLetter) (ha : a.delta = 0) (m : ℕ) :
    wordDelta (List.replicate m a) = 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, wordDelta_cons, ha, zero_add, ih]

private theorem isUpUmberBlock_height {w : List MotzkinLetter} (h : IsUpUmberBlock w) (f : ℤ) :
    wordHeight f w = f + 1 := by
  rcases h with ⟨k, rfl⟩
  rw [wordHeight_cons, MotzkinLetter.delta_up, wordHeight_def,
    wordDelta_replicate_eq_zero .umber MotzkinLetter.delta_umber k, add_zero]

private theorem isUpUmberBlock_noDown {w : List MotzkinLetter} (h : IsUpUmberBlock w) :
    .down ∉ w := by
  rcases h with ⟨k, rfl⟩; simp [List.mem_replicate]

private theorem isUpUmberBlock_noDenim {w : List MotzkinLetter} (h : IsUpUmberBlock w) :
    .denim ∉ w := by
  rcases h with ⟨k, rfl⟩; simp [List.mem_replicate]

private theorem isUpUmberBlock_prefix_pos {w p : List MotzkinLetter} (h : IsUpUmberBlock w)
    (hp : p <+: w) (hpne : p ≠ []) {f : ℤ} (hf : 0 ≤ f) : 0 < wordHeight f p := by
  rcases h with ⟨k, rfl⟩
  cases p with
  | nil => exact absurd rfl hpne
  | cons a q =>
    obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hp
    obtain ⟨r, hr⟩ := hq
    have hsub : q.length ≤ k := by
      have := congrArg List.length hr; simp only [List.length_append, List.length_replicate] at this
      omega
    have hq_eq : q = List.replicate q.length .umber := by
      have htk := congrArg (List.take q.length) hr
      rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_replicate,
        Nat.min_eq_left hsub] at htk
      exact htk
    have hh := isUpUmberBlock_height ⟨q.length, by rw [← hq_eq]⟩ f
    omega

private theorem isDownDenimBlock_height {w : List MotzkinLetter} (h : IsDownDenimBlock w) (f : ℤ) :
    wordHeight f w = f - 1 := by
  rcases h with ⟨k, rfl⟩
  rw [wordHeight_cons, MotzkinLetter.delta_down, wordHeight_def,
    wordDelta_replicate_eq_zero .denim MotzkinLetter.delta_denim k, add_zero, sub_eq_add_neg]

private theorem isDownDenimBlock_noUp {w : List MotzkinLetter} (h : IsDownDenimBlock w) :
    .up ∉ w := by
  rcases h with ⟨k, rfl⟩; simp [List.mem_replicate]

private theorem isDownDenimBlock_noUmber {w : List MotzkinLetter} (h : IsDownDenimBlock w) :
    .umber ∉ w := by
  rcases h with ⟨k, rfl⟩; simp [List.mem_replicate]

private theorem isDownDenimBlock_prefix_ge {w p : List MotzkinLetter} (h : IsDownDenimBlock w)
    (hp : p <+: w) {f : ℤ} : f - 1 ≤ wordHeight f p := by
  rcases h with ⟨k, rfl⟩
  cases p with
  | nil => simp
  | cons a q =>
    obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hp
    obtain ⟨r, hr⟩ := hq
    have hsub : q.length ≤ k := by
      have := congrArg List.length hr; simp only [List.length_append, List.length_replicate] at this
      omega
    have hq_eq : q = List.replicate q.length .denim := by
      have htk := congrArg (List.take q.length) hr
      rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_replicate,
        Nat.min_eq_left hsub] at htk
      exact htk
    have hh := isDownDenimBlock_height ⟨q.length, by rw [← hq_eq]⟩ f
    omega

theorem isUpUmberSeq_noDown {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock m w) : .down ∉ w := by
  induction m generalizing w with
  | zero => obtain rfl : w = [] := h; simp
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    simp [isUpUmberBlock_noDown hb, ih hr]

theorem isUpUmberSeq_noDenim {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock m w) : .denim ∉ w := by
  induction m generalizing w with
  | zero => obtain rfl : w = [] := h; simp
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    simp [isUpUmberBlock_noDenim hb, ih hr]

theorem isUpUmberSeq_mem_up {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock (m + 1) w) : .up ∈ w := by
  rcases h with ⟨b, r, rfl, ⟨k, rfl⟩, _⟩; simp

theorem isDownDenimSeq_noUp {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock m w) : .up ∉ w := by
  induction m generalizing w with
  | zero => obtain rfl : w = [] := h; simp
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    simp [isDownDenimBlock_noUp hb, ih hr]

theorem isDownDenimSeq_noUmber {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock m w) : .umber ∉ w := by
  induction m generalizing w with
  | zero => obtain rfl : w = [] := h; simp
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    simp [isDownDenimBlock_noUmber hb, ih hr]

theorem isDownDenimSeq_mem_down {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock (m + 1) w) : .down ∈ w := by
  rcases h with ⟨b, r, rfl, ⟨k, rfl⟩, _⟩; simp

theorem isUpUmberSeq_len {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock m w) : m ≤ w.length := by
  induction m generalizing w with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rcases h with ⟨b, r, rfl, ⟨k, rfl⟩, hr⟩
    have := ih hr; simp; omega

theorem isDownDenimSeq_len {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock m w) : m ≤ w.length := by
  induction m generalizing w with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rcases h with ⟨b, r, rfl, ⟨k, rfl⟩, hr⟩
    have := ih hr; simp; omega

theorem isUpUmberSeq_height {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock m w) (f : ℤ) :
    wordHeight f w = f + m := by
  induction m generalizing w f with
  | zero => obtain rfl : w = [] := h; simp
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    rw [wordHeight_append, isUpUmberBlock_height hb, ih hr]; push_cast; ring

theorem isDownDenimSeq_height {m : ℕ} {w : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock m w) (f : ℤ) :
    wordHeight f w = f - m := by
  induction m generalizing w f with
  | zero => obtain rfl : w = [] := h; simp
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    rw [wordHeight_append, isDownDenimBlock_height hb, ih hr]; push_cast; ring

theorem isUpUmberSeq_prefix_pos {m : ℕ} {w p : List MotzkinLetter}
    (h : IsSeqOfBlocks IsUpUmberBlock m w) (hp : p <+: w) (hpne : p ≠ [])
    {f : ℤ} (hf : 0 ≤ f) : 0 < wordHeight f p := by
  induction m generalizing w p f with
  | zero =>
    obtain rfl : w = [] := h
    exact absurd (List.prefix_nil.mp hp) hpne
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    rcases prefix_append_cases hp with hpb | ⟨q, hqr, rfl⟩
    · exact isUpUmberBlock_prefix_pos hb hpb hpne hf
    · rw [wordHeight_append, isUpUmberBlock_height hb]
      by_cases hq0 : q = []
      · subst hq0; simp; omega
      · exact ih hr hqr hq0 (by omega)

theorem isDownDenimSeq_prefix_ge {m : ℕ} {w p : List MotzkinLetter}
    (h : IsSeqOfBlocks IsDownDenimBlock m w) (hp : p <+: w) {f : ℤ} :
    f - m ≤ wordHeight f p := by
  induction m generalizing w p f with
  | zero =>
    obtain rfl : w = [] := h
    obtain rfl : p = [] := List.prefix_nil.mp hp
    simp
  | succ m ih =>
    rcases h with ⟨b, r, rfl, hb, hr⟩
    rcases prefix_append_cases hp with hpb | ⟨q, hqr, rfl⟩
    · have := isDownDenimBlock_prefix_ge hb hpb (f := f); omega
    · rw [wordHeight_append, isDownDenimBlock_height hb]
      have := ih hr hqr (f := f - 1); omega

theorem isUpUmberSeq_iff_only_up_umber {w : List MotzkinLetter} :
    (∃ m, IsSeqOfBlocks IsUpUmberBlock m w) ↔
      (w = [] ∨ w.head? = some .up) ∧ .down ∉ w ∧ .denim ∉ w := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => obtain rfl : w = [] := hm; simp
    | succ m =>
      have hnd := isUpUmberSeq_noDown hm
      have hne := isUpUmberSeq_noDenim hm
      rcases hm with ⟨b, r, rfl, ⟨k, rfl⟩, _⟩
      exact ⟨Or.inr rfl, hnd, hne⟩
  · rintro ⟨hh, hnd, hne⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      cases w with
      | nil => exact ⟨0, rfl⟩
      | cons a u =>
        have ha : a = .up := by simpa using hh
        subst ha
        have ⟨k, r, hr⟩ : ∃ k r, u = List.replicate k .umber ++ r ∧
            (r = [] ∨ r.head? = some .up) := by
          clear ih hh hn
          induction u with
          | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
          | cons b u' ihu =>
            have hb_nd : b ≠ .down := fun h ↦ hnd (by simp [h])
            have hb_ne : b ≠ .denim := fun h ↦ hne (by simp [h])
            cases b with
            | up => exact ⟨0, .up :: u', rfl, Or.inr rfl⟩
            | down => exact absurd rfl hb_nd
            | denim => exact absurd rfl hb_ne
            | umber =>
              have hnd' : .down ∉ .up :: u' := fun h ↦ by
                simp only [List.mem_cons] at h
                rcases h with h | h
                · cases h
                · exact hnd (by simp [h])
              have hne' : .denim ∉ .up :: u' := fun h ↦ by
                simp only [List.mem_cons] at h
                rcases h with h | h
                · cases h
                · exact hne (by simp [h])
              obtain ⟨k, r, hu', hr⟩ := ihu hnd' hne'
              exact ⟨k + 1, r, by rw [List.replicate_succ, List.cons_append, hu'], hr⟩
        have hr_nd : .down ∉ r := fun h ↦ hnd (by simp [hr.1, h])
        have hr_ne : .denim ∉ r := fun h ↦ hne (by simp [hr.1, h])
        have hr_len : r.length < n := by
          have hlen := congrArg List.length hr.1
          simp only [List.length_append, List.length_replicate] at hlen
          simp only [List.length_cons] at hn; omega
        obtain ⟨m, hm⟩ := ih r.length hr_len hr.2 hr_nd hr_ne rfl
        exact ⟨m + 1, .up :: List.replicate k .umber, r, by simp [hr.1], ⟨k, rfl⟩, hm⟩

theorem isDownDenimSeq_iff_only_down_denim {w : List MotzkinLetter} :
    (∃ m, IsSeqOfBlocks IsDownDenimBlock m w) ↔
      (w = [] ∨ w.head? = some .down) ∧ .up ∉ w ∧ .umber ∉ w := by
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => obtain rfl : w = [] := hm; simp
    | succ m =>
      have hnu := isDownDenimSeq_noUp hm
      have hnm := isDownDenimSeq_noUmber hm
      rcases hm with ⟨b, r, rfl, ⟨k, rfl⟩, _⟩
      exact ⟨Or.inr rfl, hnu, hnm⟩
  · rintro ⟨hh, hnu, hnm⟩
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
      cases w with
      | nil => exact ⟨0, rfl⟩
      | cons a u =>
        have ha : a = .down := by simpa using hh
        subst ha
        have ⟨k, r, hr⟩ : ∃ k r, u = List.replicate k .denim ++ r ∧
            (r = [] ∨ r.head? = some .down) := by
          clear ih hh hn
          induction u with
          | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
          | cons b u' ihu =>
            have hb_nu : b ≠ .up := fun h ↦ hnu (by simp [h])
            have hb_nm : b ≠ .umber := fun h ↦ hnm (by simp [h])
            cases b with
            | down => exact ⟨0, .down :: u', rfl, Or.inr rfl⟩
            | up => exact absurd rfl hb_nu
            | umber => exact absurd rfl hb_nm
            | denim =>
              have hnu' : .up ∉ .down :: u' := fun h ↦ by
                simp only [List.mem_cons] at h
                rcases h with h | h
                · cases h
                · exact hnu (by simp [h])
              have hnm' : .umber ∉ .down :: u' := fun h ↦ by
                simp only [List.mem_cons] at h
                rcases h with h | h
                · cases h
                · exact hnm (by simp [h])
              obtain ⟨k, r, hu', hr⟩ := ihu hnu' hnm'
              exact ⟨k + 1, r, by rw [List.replicate_succ, List.cons_append, hu'], hr⟩
        have hr_nu : .up ∉ r := fun h ↦ hnu (by simp [hr.1, h])
        have hr_nm : .umber ∉ r := fun h ↦ hnm (by simp [hr.1, h])
        have hr_len : r.length < n := by
          have hlen := congrArg List.length hr.1
          simp only [List.length_append, List.length_replicate] at hlen
          simp only [List.length_cons] at hn; omega
        obtain ⟨m, hm⟩ := ih r.length hr_len hr.2 hr_nu hr_nm rfl
        exact ⟨m + 1, .down :: List.replicate k .denim, r, by simp [hr.1], ⟨k, rfl⟩, hm⟩

private theorem isUpUmberBlock_split_unique {w₁ w₂ u₁ u₂ : List MotzkinLetter}
    (h₁ : IsUpUmberBlock w₁) (h₂ : IsUpUmberBlock w₂)
    (hu₁ : u₁ = [] ∨ ∃ a v, u₁ = a :: v ∧ a ≠ .umber)
    (hu₂ : u₂ = [] ∨ ∃ a v, u₂ = a :: v ∧ a ≠ .umber)
    (heq : w₁ ++ u₁ = w₂ ++ u₂) :
    w₁ = w₂ ∧ u₁ = u₂ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  have hlen : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hget := congrArg (fun l : List MotzkinLetter ↦ l[k₁ + 1]?) heq
      have hu1_0 :
          ((MotzkinLetter.up :: List.replicate k₁ MotzkinLetter.umber) ++ u₁)[k₁ + 1]? =
            u₁[0]? := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      have hw2_0 :
          ((MotzkinLetter.up :: List.replicate k₂ MotzkinLetter.umber) ++ u₂)[k₁ + 1]? =
            some .umber := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, ite_eq_left hlt]
      rw [hu1_0, hw2_0] at hget
      rcases hu₁ with rfl | ⟨a, v, rfl, ha⟩
      · simp at hget
      · exact ha (by simpa using hget)
    · have hget := congrArg (fun l : List MotzkinLetter ↦ l[k₂ + 1]?) heq
      have hu2_0 :
          ((MotzkinLetter.up :: List.replicate k₂ MotzkinLetter.umber) ++ u₂)[k₂ + 1]? =
            u₂[0]? := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      have hw1_0 :
          ((MotzkinLetter.up :: List.replicate k₁ MotzkinLetter.umber) ++ u₁)[k₂ + 1]? =
            some .umber := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, ite_eq_left hlt]
      rw [hu2_0, hw1_0] at hget
      rcases hu₂ with rfl | ⟨a, v, rfl, ha⟩
      · simp at hget
      · exact ha (by simpa using hget.symm)
  subst hlen; exact ⟨rfl, List.append_cancel_left heq⟩

private theorem isDownDenimBlock_split_unique {w₁ w₂ u₁ u₂ : List MotzkinLetter}
    (h₁ : IsDownDenimBlock w₁) (h₂ : IsDownDenimBlock w₂)
    (hu₁ : u₁ = [] ∨ ∃ a v, u₁ = a :: v ∧ a ≠ .denim)
    (hu₂ : u₂ = [] ∨ ∃ a v, u₂ = a :: v ∧ a ≠ .denim)
    (heq : w₁ ++ u₁ = w₂ ++ u₂) :
    w₁ = w₂ ∧ u₁ = u₂ := by
  rcases h₁ with ⟨k₁, rfl⟩
  rcases h₂ with ⟨k₂, rfl⟩
  have hlen : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hget := congrArg (fun l : List MotzkinLetter ↦ l[k₁ + 1]?) heq
      have hu1_0 :
          ((MotzkinLetter.down :: List.replicate k₁ MotzkinLetter.denim) ++ u₁)[k₁ + 1]? =
            u₁[0]? := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      have hw2_0 :
          ((MotzkinLetter.down :: List.replicate k₂ MotzkinLetter.denim) ++ u₂)[k₁ + 1]? =
            some .denim := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, ite_eq_left hlt]
      rw [hu1_0, hw2_0] at hget
      rcases hu₁ with rfl | ⟨a, v, rfl, ha⟩
      · simp at hget
      · exact ha (by simpa using hget)
    · have hget := congrArg (fun l : List MotzkinLetter ↦ l[k₂ + 1]?) heq
      have hu2_0 :
          ((MotzkinLetter.down :: List.replicate k₂ MotzkinLetter.denim) ++ u₂)[k₂ + 1]? =
            u₂[0]? := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      have hw1_0 :
          ((MotzkinLetter.down :: List.replicate k₁ MotzkinLetter.denim) ++ u₁)[k₂ + 1]? =
            some .denim := by
        rw [List.cons_append, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, ite_eq_left hlt]
      rw [hu2_0, hw1_0] at hget
      rcases hu₂ with rfl | ⟨a, v, rfl, ha⟩
      · simp at hget
      · exact ha (by simpa using hget.symm)
  subst hlen; exact ⟨rfl, List.append_cancel_left heq⟩

theorem isUpUmberSeq_split_unique {m₁ m₂ : ℕ} {w₁ w₂ u₁ u₂ : List MotzkinLetter}
    (hm : m₁ = m₂)
    (h₁ : IsSeqOfBlocks IsUpUmberBlock m₁ w₁) (h₂ : IsSeqOfBlocks IsUpUmberBlock m₂ w₂)
    (hu₁ : u₁ = [] ∨ ∃ a v, u₁ = a :: v ∧ a ≠ .up ∧ a ≠ .umber)
    (hu₂ : u₂ = [] ∨ ∃ a v, u₂ = a :: v ∧ a ≠ .up ∧ a ≠ .umber)
    (heq : w₁ ++ u₁ = w₂ ++ u₂) :
    w₁ = w₂ ∧ u₁ = u₂ := by
  subst hm
  induction m₁ generalizing w₁ w₂ with
  | zero =>
    obtain rfl : w₁ = [] := h₁
    obtain rfl : w₂ = [] := h₂
    exact ⟨rfl, heq⟩
  | succ m ih =>
    rcases h₁ with ⟨b₁, r₁, rfl, hb₁, hr₁⟩
    rcases h₂ with ⟨b₂, r₂, rfl, hb₂, hr₂⟩
    have hhead : ∀ {m} {r u : List MotzkinLetter}, IsSeqOfBlocks IsUpUmberBlock m r →
        (u = [] ∨ ∃ a v, u = a :: v ∧ a ≠ .up ∧ a ≠ .umber) →
        r ++ u = [] ∨ ∃ a v, r ++ u = a :: v ∧ a ≠ .umber := by
      intro m r u hr hu
      cases m with
      | zero =>
        obtain rfl : r = [] := hr
        rcases hu with rfl | ⟨a, v, rfl, _, ha2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, v, rfl, ha2⟩
      | succ m' =>
        rcases hr with ⟨b, r', rfl, ⟨k, rfl⟩, _⟩
        exact Or.inr ⟨.up, _, rfl, by decide⟩
    rw [List.append_assoc, List.append_assoc] at heq
    obtain ⟨hb_eq, heq'⟩ :=
      isUpUmberBlock_split_unique hb₁ hb₂ (hhead hr₁ hu₁) (hhead hr₂ hu₂) heq
    obtain ⟨hr_eq, hu_eq⟩ := ih hr₁ heq' hr₂
    exact ⟨by rw [hb_eq, hr_eq], hu_eq⟩

theorem isDownDenimSeq_split_unique {m₁ m₂ : ℕ} {w₁ w₂ u₁ u₂ : List MotzkinLetter}
    (hm : m₁ = m₂)
    (h₁ : IsSeqOfBlocks IsDownDenimBlock m₁ w₁) (h₂ : IsSeqOfBlocks IsDownDenimBlock m₂ w₂)
    (hu₁ : u₁ = [] ∨ ∃ a v, u₁ = a :: v ∧ a ≠ .down ∧ a ≠ .denim)
    (hu₂ : u₂ = [] ∨ ∃ a v, u₂ = a :: v ∧ a ≠ .down ∧ a ≠ .denim)
    (heq : w₁ ++ u₁ = w₂ ++ u₂) :
    w₁ = w₂ ∧ u₁ = u₂ := by
  subst hm
  induction m₁ generalizing w₁ w₂ with
  | zero =>
    obtain rfl : w₁ = [] := h₁
    obtain rfl : w₂ = [] := h₂
    exact ⟨rfl, heq⟩
  | succ m ih =>
    rcases h₁ with ⟨b₁, r₁, rfl, hb₁, hr₁⟩
    rcases h₂ with ⟨b₂, r₂, rfl, hb₂, hr₂⟩
    have hhead : ∀ {m} {r u : List MotzkinLetter}, IsSeqOfBlocks IsDownDenimBlock m r →
        (u = [] ∨ ∃ a v, u = a :: v ∧ a ≠ .down ∧ a ≠ .denim) →
        r ++ u = [] ∨ ∃ a v, r ++ u = a :: v ∧ a ≠ .denim := by
      intro m r u hr hu
      cases m with
      | zero =>
        obtain rfl : r = [] := hr
        rcases hu with rfl | ⟨a, v, rfl, _, ha2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, v, rfl, ha2⟩
      | succ m' =>
        rcases hr with ⟨b, r', rfl, ⟨k, rfl⟩, _⟩
        exact Or.inr ⟨.down, _, rfl, by decide⟩
    rw [List.append_assoc, List.append_assoc] at heq
    obtain ⟨hb_eq, heq'⟩ :=
      isDownDenimBlock_split_unique hb₁ hb₂ (hhead hr₁ hu₁) (hhead hr₂ hu₂) heq
    obtain ⟨hr_eq, hu_eq⟩ := ih hr₁ heq' hr₂
    exact ⟨by rw [hb_eq, hr_eq], hu_eq⟩

private theorem wordGF_upUmberBlock {R : Type*} [CommRing R] (x y α : R) :
    wordGF IsUpUmberBlock x y α = PowerSeries.X * invOneSubCX x := by
  have hiff : ∀ w, IsUpUmberBlock w ↔
      ∃ u, w = .up :: u ∧ ∃ k, u = List.replicate k .umber := by
    intro w; constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl, k, rfl⟩
    · rintro ⟨u, rfl, k, rfl⟩; exact ⟨k, rfl⟩
  have hmul := wordGF_eq_C_mul_X_mul .up hiff x y α
  simp only [MotzkinLetter.weight_up, map_one, one_mul] at hmul
  rw [hmul]; congr 1
  have hrec : wordGF (fun w ↦ ∃ k, w = List.replicate k .umber) x y α *
      (1 - PowerSeries.C x * PowerSeries.X) = 1 := by
    have hs := wordGF_split_head (fun w ↦ ∃ k, w = List.replicate k .umber) x y α
    have h0 : (∃ k, ([] : List MotzkinLetter) = List.replicate k .umber) := ⟨0, rfl⟩
    have hup : wordGF (fun w ↦ ∃ k, .up :: w = List.replicate k .umber) x y α = 0 :=
      wordGF_eq_zero_of_false
        (fun w ⟨k, hk⟩ ↦ by cases k <;> simp [List.replicate_succ] at hk) x y α
    have hdown : wordGF (fun w ↦ ∃ k, .down :: w = List.replicate k .umber) x y α = 0 :=
      wordGF_eq_zero_of_false
        (fun w ⟨k, hk⟩ ↦ by cases k <;> simp [List.replicate_succ] at hk) x y α
    have hden : wordGF (fun w ↦ ∃ k, .denim :: w = List.replicate k .umber) x y α = 0 :=
      wordGF_eq_zero_of_false
        (fun w ⟨k, hk⟩ ↦ by cases k <;> simp [List.replicate_succ] at hk) x y α
    have humb : wordGF (fun w ↦ ∃ k, .umber :: w = List.replicate k .umber) x y α =
        wordGF (fun w ↦ ∃ k, w = List.replicate k .umber) x y α :=
      wordGF_congr (fun w ↦ ⟨fun ⟨k, hk⟩ ↦ by
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [List.replicate_succ] at hk; exact (List.cons.inj hk).2⟩,
        fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [List.replicate_succ, hk]⟩⟩) x y α
    simp only [h0, ↓reduceIte] at hs
    rw [hup, hdown, hden, humb] at hs
    linear_combination hs
  calc wordGF (fun w ↦ ∃ k, w = List.replicate k .umber) x y α
      = wordGF (fun w ↦ ∃ k, w = List.replicate k .umber) x y α *
          ((1 - PowerSeries.C x * PowerSeries.X) * invOneSubCX x) := by
        rw [mul_comm (1 - _), invOneSubCX_mul, mul_one]
    _ = (wordGF (fun w ↦ ∃ k, w = List.replicate k .umber) x y α *
          (1 - PowerSeries.C x * PowerSeries.X)) * invOneSubCX x := by ring
    _ = invOneSubCX x := by rw [hrec, one_mul]

private theorem wordGF_downDenimBlock {R : Type*} [CommRing R] (x y α : R) :
    wordGF IsDownDenimBlock x y α = PowerSeries.C α * PowerSeries.X * invOneSubCX y := by
  have hiff : ∀ w, IsDownDenimBlock w ↔
      ∃ u, w = .down :: u ∧ ∃ k, u = List.replicate k .denim := by
    intro w; constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, rfl, k, rfl⟩
    · rintro ⟨u, rfl, k, rfl⟩; exact ⟨k, rfl⟩
  have hmul := wordGF_eq_C_mul_X_mul .down hiff x y α
  simp only [MotzkinLetter.weight_down] at hmul
  rw [hmul]; congr 1
  have hrec : wordGF (fun w ↦ ∃ k, w = List.replicate k .denim) x y α *
      (1 - PowerSeries.C y * PowerSeries.X) = 1 := by
    have hs := wordGF_split_head (fun w ↦ ∃ k, w = List.replicate k .denim) x y α
    have h0 : (∃ k, ([] : List MotzkinLetter) = List.replicate k .denim) := ⟨0, rfl⟩
    have hup : wordGF (fun w ↦ ∃ k, .up :: w = List.replicate k .denim) x y α = 0 :=
      wordGF_eq_zero_of_false
        (fun w ⟨k, hk⟩ ↦ by cases k <;> simp [List.replicate_succ] at hk) x y α
    have hdown : wordGF (fun w ↦ ∃ k, .down :: w = List.replicate k .denim) x y α = 0 :=
      wordGF_eq_zero_of_false
        (fun w ⟨k, hk⟩ ↦ by cases k <;> simp [List.replicate_succ] at hk) x y α
    have humb : wordGF (fun w ↦ ∃ k, .umber :: w = List.replicate k .denim) x y α = 0 :=
      wordGF_eq_zero_of_false
        (fun w ⟨k, hk⟩ ↦ by cases k <;> simp [List.replicate_succ] at hk) x y α
    have hden : wordGF (fun w ↦ ∃ k, .denim :: w = List.replicate k .denim) x y α =
        wordGF (fun w ↦ ∃ k, w = List.replicate k .denim) x y α :=
      wordGF_congr (fun w ↦ ⟨fun ⟨k, hk⟩ ↦ by
        cases k with
        | zero => simp at hk
        | succ k => exact ⟨k, by rw [List.replicate_succ] at hk; exact (List.cons.inj hk).2⟩,
        fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [List.replicate_succ, hk]⟩⟩) x y α
    simp only [h0, ↓reduceIte] at hs
    rw [hup, hdown, humb, hden] at hs
    linear_combination hs
  calc wordGF (fun w ↦ ∃ k, w = List.replicate k .denim) x y α
      = wordGF (fun w ↦ ∃ k, w = List.replicate k .denim) x y α *
          ((1 - PowerSeries.C y * PowerSeries.X) * invOneSubCX y) := by
        rw [mul_comm (1 - _), invOneSubCX_mul, mul_one]
    _ = (wordGF (fun w ↦ ∃ k, w = List.replicate k .denim) x y α *
          (1 - PowerSeries.C y * PowerSeries.X)) * invOneSubCX y := by ring
    _ = invOneSubCX y := by rw [hrec, one_mul]

theorem wordGF_upUmberSeq {R : Type*} [CommRing R] (m : ℕ) (x y α : R) :
    wordGF (IsSeqOfBlocks IsUpUmberBlock m) x y α = (PowerSeries.X * invOneSubCX x) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]; exact wordGF_eq_one_of_iff_nil (fun _ ↦ Iff.rfl) x y α
  | succ m ih =>
    have hmul : wordGF (IsSeqOfBlocks IsUpUmberBlock (m + 1)) x y α =
        wordGF IsUpUmberBlock x y α * wordGF (IsSeqOfBlocks IsUpUmberBlock m) x y α := by
      refine wordGF_eq_mul_of_unique (fun _ ↦ Iff.rfl)
        (fun w₁ r₁ u₁ r₂ hb₁ hr₁ hb₂ hr₂ heq ↦ ?_) x y α
      have hhd : ∀ {k} {r : List MotzkinLetter}, IsSeqOfBlocks IsUpUmberBlock k r →
          r = [] ∨ ∃ a v, r = a :: v ∧ a ≠ .umber := by
        intro k r hr
        cases k with
        | zero => obtain rfl : r = [] := hr; exact Or.inl rfl
        | succ k' =>
          rcases hr with ⟨b, r', rfl, ⟨j, rfl⟩, _⟩
          exact Or.inr ⟨.up, _, rfl, by decide⟩
      exact isUpUmberBlock_split_unique hb₁ hb₂ (hhd hr₁) (hhd hr₂) heq
    rw [hmul, wordGF_upUmberBlock, ih, pow_succ']

theorem wordGF_downDenimSeq {R : Type*} [CommRing R] (m : ℕ) (x y α : R) :
    wordGF (IsSeqOfBlocks IsDownDenimBlock m) x y α =
      (PowerSeries.C α * PowerSeries.X * invOneSubCX y) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero]; exact wordGF_eq_one_of_iff_nil (fun _ ↦ Iff.rfl) x y α
  | succ m ih =>
    have hmul : wordGF (IsSeqOfBlocks IsDownDenimBlock (m + 1)) x y α =
        wordGF IsDownDenimBlock x y α * wordGF (IsSeqOfBlocks IsDownDenimBlock m) x y α := by
      refine wordGF_eq_mul_of_unique (fun _ ↦ Iff.rfl)
        (fun w₁ r₁ u₁ r₂ hb₁ hr₁ hb₂ hr₂ heq ↦ ?_) x y α
      have hhd : ∀ {k} {r : List MotzkinLetter}, IsSeqOfBlocks IsDownDenimBlock k r →
          r = [] ∨ ∃ a v, r = a :: v ∧ a ≠ .denim := by
        intro k r hr
        cases k with
        | zero => obtain rfl : r = [] := hr; exact Or.inl rfl
        | succ k' =>
          rcases hr with ⟨b, r', rfl, ⟨j, rfl⟩, _⟩
          exact Or.inr ⟨.down, _, rfl, by decide⟩
      exact isDownDenimBlock_split_unique hb₁ hb₂ (hhd hr₁) (hhd hr₂) heq
    rw [hmul, wordGF_downDenimBlock, ih, pow_succ']

private theorem isAdmissible_zero_iff (t : ℕ) (w : List MotzkinLetter) :
    IsAdmissibleMotzkinWord 0 t w ↔
      IsSeqOfBlocks IsUpUmberBlock t w ∨
        ∃ s w₁ w₂, w = w₁ ++ .down :: w₂ ∧
          IsSeqOfBlocks IsUpUmberBlock (s + 1) w₁ ∧
          IsNoUmberZeroMotzkinWord s t w₂ := by
  constructor
  · intro hw
    by_cases hd : .down ∈ w
    · obtain ⟨w₁, w₂, rfl, h1_nd⟩ :
          ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧ .down ∉ w₁ := by
        clear hw
        induction w with
        | nil => simp at hd
        | cons a u ih =>
          by_cases ha : a = .down
          · subst ha; exact ⟨[], u, rfl, by simp⟩
          · obtain ⟨w₁, w₂, hu, h1⟩ := ih (by
              simp only [List.mem_cons] at hd
              exact hd.resolve_left (Ne.symm ha))
            exact ⟨a :: w₁, w₂, by simp [hu], by simp [Ne.symm ha, h1]⟩
      have h1_ne : .denim ∉ w₁ := fun hmem ↦ by
        obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
        have hp_w : (p ++ .denim :: q) ++ .down :: w₂ = p ++ .denim :: (q ++ .down :: w₂) := by
          simp [List.append_assoc]
        have hdn := hw.2.2 p (q ++ .down :: w₂) hp_w
        exact h1_nd (by simp [hdn])
      have h1_head : w₁ = [] ∨ w₁.head? = some .up := by
        cases w₁ with
        | nil => exact Or.inl rfl
        | cons a u =>
          have ha_nd : a ≠ .down := fun h ↦ h1_nd (by simp [h])
          have ha_ne : a ≠ .denim := fun h ↦ h1_ne (by simp [h])
          cases a with
          | up => exact Or.inr rfl
          | down => exact absurd rfl ha_nd
          | denim => exact absurd rfl ha_ne
          | umber =>
            have hum := hw.2.1 [] (u ++ .down :: w₂) (by simp)
            simp at hum
      obtain ⟨m, hm⟩ := isUpUmberSeq_iff_only_up_umber.mpr ⟨h1_head, h1_nd, h1_ne⟩
      cases m with
      | zero =>
        obtain rfl : w₁ = [] := hm
        have h0 := hw.1.1 [.down] ⟨w₂, by simp⟩
        simp [wordHeight_cons, wordHeight_nil] at h0
      | succ s =>
        have hmid : wordHeight (0 : ℤ) (w₁ ++ [.down]) = s := by
          rw [wordHeight_append, isUpUmberSeq_height hm, wordHeight_cons, wordHeight_nil]
          simp
        refine Or.inr ⟨s, w₁, w₂, rfl, hm, ⟨fun p ⟨r, hr⟩ ↦ ?_, ?_⟩, fun p q hpq ↦ ?_⟩
        · have hpre := hw.1.1 (w₁ ++ .down :: p) ⟨r, by rw [← hr]; simp [List.append_assoc]⟩
          simp only [Nat.cast_zero] at hpre
          rwa [show w₁ ++ .down :: p = (w₁ ++ [.down]) ++ p by simp, wordHeight_append, hmid]
            at hpre
        · have h2 := hw.1.2
          simp only [Nat.cast_zero] at h2
          rwa [show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp, wordHeight_append, hmid]
            at h2
        · have hpre := (hw.2.1 (w₁ ++ .down :: p) q (by rw [hpq]; simp [List.append_assoc])).1
          simp only [Nat.cast_zero] at hpre
          rwa [show w₁ ++ .down :: p = (w₁ ++ [.down]) ++ p by simp, wordHeight_append, hmid]
            at hpre
    · have hnd : .down ∉ w := hd
      have hne : .denim ∉ w := fun hmem ↦ by
        obtain ⟨p, q, rfl⟩ := List.mem_iff_append.mp hmem
        exact hnd (by simp [hw.2.2 p q rfl])
      have hhd : w = [] ∨ w.head? = some .up := by
        cases w with
        | nil => exact Or.inl rfl
        | cons a u =>
          have ha_nd : a ≠ .down := fun h ↦ hnd (by simp [h])
          have ha_ne : a ≠ .denim := fun h ↦ hne (by simp [h])
          cases a with
          | up => exact Or.inr rfl
          | down => exact absurd rfl ha_nd
          | denim => exact absurd rfl ha_ne
          | umber =>
            have hum := hw.2.1 [] u (by simp)
            simp at hum
      obtain ⟨m, hm⟩ := isUpUmberSeq_iff_only_up_umber.mpr ⟨hhd, hnd, hne⟩
      have hlen : (m : ℤ) = t := by
        have h2 := hw.1.2
        rw [isUpUmberSeq_height hm] at h2
        simpa using h2
      obtain rfl : m = t := by omega
      exact Or.inl hm
  · rintro (hm | ⟨s, w₁, w₂, rfl, h1, h2⟩)
    · refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
      · by_cases hp0 : p = []
        · subst hp0; simp
        · exact le_of_lt (isUpUmberSeq_prefix_pos hm hp hp0 (le_refl 0))
      · rw [isUpUmberSeq_height hm]; simp
      · refine ⟨?_, ?_⟩
        · by_cases hp0 : p = []
          · subst hp0; exfalso
            have := isUpUmberSeq_iff_only_up_umber.mp ⟨t, hm⟩
            rcases this.1 with hnil | hhd
            · rw [hnil] at hpq; cases hpq
            · simp only [List.nil_append] at hpq; rw [hpq] at hhd; simp at hhd
          · exact ne_of_gt (isUpUmberSeq_prefix_pos hm ⟨.umber :: q, hpq.symm⟩ hp0 (le_refl 0))
        · by_contra hup
          have hpre : p <+: w := ⟨.umber :: q, hpq.symm⟩
          have hno_up : ∀ {k} {u p : List MotzkinLetter}, IsSeqOfBlocks IsUpUmberBlock k u →
              p <+: u → .up ∉ p → p = [] := by
            intro k u p hk hp hnu
            induction k generalizing u p with
            | zero => obtain rfl : u = [] := hk; exact List.prefix_nil.mp hp
            | succ k ih =>
              rcases hk with ⟨b, r, rfl, ⟨j, rfl⟩, hr⟩
              cases p with
              | nil => rfl
              | cons a p' =>
                rcases hp with ⟨s, hs⟩
                simp only [List.cons_append] at hs
                exact absurd (List.cons.inj hs).1.symm (by intro h; subst h; exact hnu (by simp))
          have hp0 := hno_up hm hpre hup
          subst hp0
          have := isUpUmberSeq_iff_only_up_umber.mp ⟨t, hm⟩
          rcases this.1 with hnil | hhd
          · rw [hnil] at hpq; cases hpq
          · simp only [List.nil_append] at hpq; rw [hpq] at hhd; simp at hhd
      · exact absurd (by rw [hpq]; simp) (isUpUmberSeq_noDenim hm)
    · have hmid : wordHeight (0 : ℤ) (w₁ ++ [.down]) = s := by
        rw [wordHeight_append, isUpUmberSeq_height h1, wordHeight_cons, wordHeight_nil]
        simp
      refine ⟨⟨fun p hp ↦ ?_, ?_⟩, fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
      · rcases prefix_append_cases hp with hp1 | ⟨r, hr, rfl⟩
        · by_cases hp0 : p = []
          · subst hp0; simp
          · exact le_of_lt (isUpUmberSeq_prefix_pos h1 hp1 hp0 (le_refl 0))
        · cases r with
          | nil => rw [List.append_nil, isUpUmberSeq_height h1]; simp; omega
          | cons a q =>
            obtain ⟨rfl, hq⟩ := List.cons_prefix_cons.mp hr
            simp only [Nat.cast_zero]
            rw [show w₁ ++ .down :: q = (w₁ ++ [.down]) ++ q by simp, wordHeight_append, hmid]
            exact h2.1.1 q hq
      · simp only [Nat.cast_zero]
        rw [show w₁ ++ .down :: w₂ = (w₁ ++ [.down]) ++ w₂ by simp, wordHeight_append, hmid]
        exact h2.1.2
      · have hpre_p : p <+: w₁ ++ .down :: w₂ := ⟨.umber :: q, hpq.symm⟩
        rcases prefix_append_cases hpre_p with hp1 | ⟨r, hr, rfl⟩
        · by_cases hp0 : p = []
          · subst hp0; exfalso
            rcases h1 with ⟨b, r', hb_eq, ⟨k, rfl⟩, _⟩
            simp only [hb_eq, List.cons_append, List.nil_append] at hpq
            cases hpq
          · refine ⟨ne_of_gt (isUpUmberSeq_prefix_pos h1 hp1 hp0 (le_refl 0)), ?_⟩
            by_contra hup
            rcases h1 with ⟨b, r', hb_eq, ⟨k, rfl⟩, _⟩
            cases p with
            | nil => exact absurd rfl hp0
            | cons a p' =>
              rcases hp1 with ⟨u, hu⟩
              rw [hb_eq, List.cons_append] at hu
              exact absurd (List.cons.inj hu).1.symm (by intro h; subst h; exact hup (by simp))
        · cases r with
          | nil =>
            exfalso
            simp only [List.append_nil] at hpq
            have hcons := List.append_cancel_left hpq
            cases hcons
          | cons a r' =>
            obtain ⟨rfl, hr'⟩ := List.cons_prefix_cons.mp hr
            simp only [Nat.cast_zero]
            rw [show w₁ ++ .down :: r' = (w₁ ++ [.down]) ++ r' by simp, wordHeight_append, hmid]
            have hpq' : w₂ = r' ++ .umber :: q := by
              have h1' : w₁ ++ (.down :: w₂) = w₁ ++ (.down :: (r' ++ .umber :: q)) := by
                simpa [List.append_assoc] using hpq
              exact (List.cons.inj (List.append_cancel_left h1')).2
            refine ⟨h2.2 r' q hpq', ?_⟩
            simp [isUpUmberSeq_mem_up h1]
      · have hpre_p : p <+: w₁ ++ .down :: w₂ := ⟨.denim :: q, hpq.symm⟩
        rcases prefix_append_cases hpre_p with hp1 | ⟨r, hr, rfl⟩
        · exfalso
          obtain ⟨u, hu⟩ := hp1
          have hne_u : u ≠ [] := by
            intro h0; subst h0
            rw [List.append_nil] at hu; subst hu
            cases List.append_cancel_left hpq
          have hlt : p.length < w₁.length := by
            have := congrArg List.length hu
            have hpos := List.length_pos_of_ne_nil hne_u
            rw [List.length_append] at this; omega
          have hget := congrArg (fun l : List MotzkinLetter ↦ l[p.length]?) hpq
          rw [List.getElem?_append_left hlt, List.getElem?_append_right le_rfl,
            Nat.sub_self, List.getElem?_cons_zero] at hget
          exact isUpUmberSeq_noDenim h1 (List.mem_of_getElem? hget)
        · cases r with
          | nil =>
            exfalso
            simp only [List.append_nil] at hpq
            cases List.append_cancel_left hpq
          | cons a r' =>
            obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hr
            simp

theorem admissibleMotzkinGF_zero_coeff_eq_sum {R : Type*} [CommRing R] (t : ℕ) (x y α : R)
    (n : ℕ) :
    PowerSeries.coeff n (admissibleMotzkinGF 0 t x y α) =
      PowerSeries.coeff n ((PowerSeries.X * invOneSubCX x) ^ t +
        ∑ s ∈ Finset.range (n + 1),
          (PowerSeries.X * invOneSubCX x) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
            motzkinNoUmberZeroWalkGF s t x y α) := by
  rw [admissibleMotzkinGF_eq_wordGF]
  let Q : ℕ → List MotzkinLetter → Prop
    | 0, w => IsSeqOfBlocks IsUpUmberBlock t w
    | s + 1, w => ∃ w₁ w₂, w = w₁ ++ .down :: w₂ ∧
        IsSeqOfBlocks IsUpUmberBlock (s + 1) w₁ ∧ IsNoUmberZeroMotzkinWord s t w₂
  have hQ_iff : ∀ w, IsAdmissibleMotzkinWord 0 t w ↔ ∃ m, Q m w := fun w ↦ by
    rw [isAdmissible_zero_iff]
    constructor
    · rintro (h | ⟨s, w₁, w₂, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨s + 1, w₁, w₂, h⟩
    · rintro ⟨m, hm⟩
      cases m with
      | zero => exact Or.inl hm
      | succ s => exact Or.inr ⟨s, hm⟩
  have hQ_disj : ∀ i j : ℕ, i ≠ j → ∀ w, Q i w → ¬Q j w := by
    intro i j hij w hi hj
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ s =>
        rcases hj with ⟨w₁, w₂, rfl, _, _⟩
        exact isUpUmberSeq_noDown hi (by simp)
    | succ s =>
      cases j with
      | zero =>
        rcases hi with ⟨w₁, w₂, rfl, _, _⟩
        exact isUpUmberSeq_noDown hj (by simp)
      | succ s' =>
        rcases hi with ⟨w₁, w₂, heq₁, h1₁, _⟩
        rcases hj with ⟨u₁, u₂, heq₂, h1₂, _⟩
        have hnd₁ := isUpUmberSeq_noDown h1₁
        have hnd₂ := isUpUmberSeq_noDown h1₂
        have hlen₁ : w₁.length = u₁.length := by
          have heq := heq₁.symm.trans heq₂
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hget := congrArg (fun l : List MotzkinLetter ↦ l[w₁.length]?) heq
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
              List.getElem?_append_left hlt] at hget
            exact hnd₂ (List.mem_of_getElem? hget.symm)
          · have hget := congrArg (fun l : List MotzkinLetter ↦ l[u₁.length]?) heq
            rw [List.getElem?_append_left hlt, List.getElem?_append_right le_rfl,
              Nat.sub_self, List.getElem?_cons_zero] at hget
            exact hnd₁ (List.mem_of_getElem? hget)
        have hw1_eq : w₁ = u₁ := by
          have htk := congrArg (List.take w₁.length) (heq₁.symm.trans heq₂)
          rwa [List.take_append_of_le_length le_rfl, List.take_length, hlen₁,
            List.take_append_of_le_length le_rfl, List.take_length] at htk
        subst hw1_eq
        have hht₁ := isUpUmberSeq_height h1₁ 0
        have hht₂ := isUpUmberSeq_height h1₂ 0
        have hs_eq : s = s' := by omega
        exact hij (by omega)
  have hQ_len : ∀ m w, Q m w → m ≤ w.length := by
    intro m w hm
    cases m with
    | zero => exact Nat.zero_le _
    | succ s =>
      rcases hm with ⟨w₁, w₂, rfl, h1, _⟩
      have := isUpUmberSeq_len h1; simp; omega
  have hQ0 : wordGF (Q 0) x y α = (PowerSeries.X * invOneSubCX x) ^ t :=
    wordGF_upUmberSeq t x y α
  have hQs : ∀ s, wordGF (Q (s + 1)) x y α =
      (PowerSeries.X * invOneSubCX x) ^ (s + 1) * (PowerSeries.C α * PowerSeries.X) *
        motzkinNoUmberZeroWalkGF s t x y α := by
    intro s
    let P_down :=
      fun w : List MotzkinLetter ↦ ∃ w₂, w = .down :: w₂ ∧ IsNoUmberZeroMotzkinWord s t w₂
    have hmul : wordGF (Q (s + 1)) x y α =
        wordGF (IsSeqOfBlocks IsUpUmberBlock (s + 1)) x y α * wordGF P_down x y α := by
      refine wordGF_eq_mul_of_unique (fun w ↦ ?_) (fun w₁ r₁ u₁ r₂ h1 hr1 h2 hr2 heq ↦ ?_) x y α
      · constructor
        · rintro ⟨w₁, w₂, rfl, h1, h2⟩; exact ⟨w₁, .down :: w₂, rfl, h1, w₂, rfl, h2⟩
        · rintro ⟨w₁, _, rfl, h1, w₂, rfl, h2⟩; exact ⟨w₁, w₂, rfl, h1, h2⟩
      · rcases hr1 with ⟨w₂, rfl, _⟩; rcases hr2 with ⟨u₂, rfl, _⟩
        exact isUpUmberSeq_split_unique rfl h1 h2
          (Or.inr ⟨.down, w₂, rfl, by decide, by decide⟩)
          (Or.inr ⟨.down, u₂, rfl, by decide, by decide⟩) heq
    have hdown : wordGF P_down x y α =
        PowerSeries.C α * PowerSeries.X * motzkinNoUmberZeroWalkGF s t x y α := by
      have h1 := wordGF_eq_C_mul_X_mul .down (fun _ ↦ Iff.rfl) x y α
        (P := P_down) (Q := IsNoUmberZeroMotzkinWord s t)
      rw [MotzkinLetter.weight_down, ← motzkinNoUmberZeroWalkGF_def] at h1
      exact h1
    rw [hmul, hdown, wordGF_upUmberSeq]; ring
  rw [wordGF_coeff_eq_sum_range hQ_iff hQ_disj hQ_len x y α n,
    Finset.sum_range_succ', hQ0]
  simp only [map_add, map_sum, hQs]
  rw [add_comm]
  congr 1
  rw [Finset.sum_range_succ]
  have hlast : PowerSeries.coeff n
      ((PowerSeries.X * invOneSubCX x) ^ (n + 1) * (PowerSeries.C α * PowerSeries.X) *
        motzkinNoUmberZeroWalkGF n t x y α) = 0 := by
    rw [mul_pow, show PowerSeries.X ^ (n + 1) * invOneSubCX x ^ (n + 1) *
        (PowerSeries.C α * PowerSeries.X) * motzkinNoUmberZeroWalkGF n t x y α =
        PowerSeries.X ^ (n + 1) * (invOneSubCX x ^ (n + 1) *
          (PowerSeries.C α * PowerSeries.X) * motzkinNoUmberZeroWalkGF n t x y α) by ring]
    exact coeff_X_pow_mul_eq_zero (by omega) _
  rw [hlast, add_zero]

/-! ### Algebraic bridge identities for Propositions 9 and 10 -/

theorem U0_mul_one_add_yU {R : Type*} [CommRing R] (x y α : R) :
    (PowerSeries.X * invOneSubCX x) *
      (1 + PowerSeries.C y * PowerSeries.X * motzkinGF x y α) =
      (PowerSeries.X * motzkinGF x y α) *
        (1 - PowerSeries.X * invOneSubCX x *
          (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
  have hM := motzkinGF_sub_x_rel x y α
  have hinv := invOneSubCX_mul x
  calc (PowerSeries.X * invOneSubCX x) *
        (1 + PowerSeries.C y * PowerSeries.X * motzkinGF x y α)
      = (PowerSeries.X * invOneSubCX x) *
          (motzkinGF x y α * (1 - PowerSeries.C x * PowerSeries.X -
            PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α)) := by rw [← hM]
    _ = PowerSeries.X * motzkinGF x y α *
          (invOneSubCX x * (1 - PowerSeries.C x * PowerSeries.X) -
            invOneSubCX x * PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α) := by ring
    _ = (PowerSeries.X * motzkinGF x y α) *
          (1 - PowerSeries.X * invOneSubCX x *
            (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
        rw [hinv]; ring

theorem V0_mul_one_add_xU {R : Type*} [CommRing R] (x y α : R) :
    (PowerSeries.X * invOneSubCX y) *
      (1 + PowerSeries.C x * PowerSeries.X * motzkinGF x y α) =
      (PowerSeries.X * motzkinGF x y α) *
        (1 - PowerSeries.X * invOneSubCX y *
          (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
  have hM := motzkinGF_sub_y_rel x y α
  have hinv := invOneSubCX_mul y
  calc (PowerSeries.X * invOneSubCX y) *
        (1 + PowerSeries.C x * PowerSeries.X * motzkinGF x y α)
      = (PowerSeries.X * invOneSubCX y) *
          (motzkinGF x y α * (1 - PowerSeries.C y * PowerSeries.X -
            PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α)) := by rw [← hM]
    _ = PowerSeries.X * motzkinGF x y α *
          (invOneSubCX y * (1 - PowerSeries.C y * PowerSeries.X) -
            invOneSubCX y * PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α) := by ring
    _ = (PowerSeries.X * motzkinGF x y α) *
          (1 - PowerSeries.X * invOneSubCX y *
            (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
        rw [hinv]; ring

theorem U_sub_U0_eq {R : Type*} [CommRing R] (x y α : R) :
    PowerSeries.X * motzkinGF x y α - PowerSeries.X * invOneSubCX x =
      (PowerSeries.X * invOneSubCX x) * (PowerSeries.X * motzkinGF x y α) *
        (PowerSeries.C y + PowerSeries.C α * PowerSeries.X * motzkinGF x y α) := by
  have hM := one_sub_one_sub_x_mul_motzkinGF x y α
  have hinv := invOneSubCX_mul x
  have h1 : PowerSeries.X * motzkinGF x y α * (1 - PowerSeries.C x * PowerSeries.X) -
      PowerSeries.X =
      PowerSeries.X * (PowerSeries.X * motzkinGF x y α *
        (PowerSeries.C y + PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
    linear_combination -PowerSeries.X * hM
  calc PowerSeries.X * motzkinGF x y α - PowerSeries.X * invOneSubCX x
      = (PowerSeries.X * motzkinGF x y α * (1 - PowerSeries.C x * PowerSeries.X) -
          PowerSeries.X) * invOneSubCX x := by
        calc PowerSeries.X * motzkinGF x y α - PowerSeries.X * invOneSubCX x
            = PowerSeries.X * motzkinGF x y α *
                ((1 - PowerSeries.C x * PowerSeries.X) * invOneSubCX x) -
                PowerSeries.X * invOneSubCX x := by
              rw [mul_comm (1 - _), invOneSubCX_mul, mul_one]
          _ = _ := by ring
    _ = _ := by rw [h1]; ring

theorem U_sub_V0_eq {R : Type*} [CommRing R] (x y α : R) :
    PowerSeries.X * motzkinGF x y α - PowerSeries.X * invOneSubCX y =
      (PowerSeries.X * invOneSubCX y) * (PowerSeries.X * motzkinGF x y α) *
        (PowerSeries.C x + PowerSeries.C α * PowerSeries.X * motzkinGF x y α) := by
  have hM : 1 - (1 - PowerSeries.C y * PowerSeries.X) * motzkinGF x y α =
      -(PowerSeries.X * motzkinGF x y α *
        (PowerSeries.C x + PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
    have h := motzkinGF_eq x y α; rw [map_add] at h; linear_combination -h
  have hinv := invOneSubCX_mul y
  have h1 : PowerSeries.X * motzkinGF x y α * (1 - PowerSeries.C y * PowerSeries.X) -
      PowerSeries.X =
      PowerSeries.X * (PowerSeries.X * motzkinGF x y α *
        (PowerSeries.C x + PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) := by
    linear_combination -PowerSeries.X * hM
  calc PowerSeries.X * motzkinGF x y α - PowerSeries.X * invOneSubCX y
      = (PowerSeries.X * motzkinGF x y α * (1 - PowerSeries.C y * PowerSeries.X) -
          PowerSeries.X) * invOneSubCX y := by
        calc PowerSeries.X * motzkinGF x y α - PowerSeries.X * invOneSubCX y
            = PowerSeries.X * motzkinGF x y α *
                ((1 - PowerSeries.C y * PowerSeries.X) * invOneSubCX y) -
                PowerSeries.X * invOneSubCX y := by
              rw [mul_comm (1 - _), invOneSubCX_mul, mul_one]
          _ = _ := by ring
    _ = _ := by rw [h1]; ring

theorem motzkinGF_eq_M0_mul_one_add_xU {R : Type*} [CommRing R] (x y α : R) :
    motzkinGF x y α =
      motzkinNoUmberZeroGF x y α * (1 + PowerSeries.C x * PowerSeries.X * motzkinGF x y α) := by
  have h1 := motzkinGF_sub_y_rel x y α
  have h2 := motzkinNoUmberZeroGF_mul_eq_one x y α
  calc motzkinGF x y α
      = motzkinGF x y α * (motzkinNoUmberZeroGF x y α *
          (1 - PowerSeries.C y * PowerSeries.X -
            PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α)) := by rw [h2, mul_one]
    _ = motzkinNoUmberZeroGF x y α *
          (motzkinGF x y α * (1 - PowerSeries.C y * PowerSeries.X -
            PowerSeries.C α * PowerSeries.X ^ 2 * motzkinGF x y α)) := by ring
    _ = motzkinNoUmberZeroGF x y α * (1 + PowerSeries.C x * PowerSeries.X * motzkinGF x y α) := by
        rw [h1]

theorem geom_sum_sub_mul_eq {A : Type*} [CommRing A] (a b : A) (m : ℕ) :
    (∑ k ∈ Finset.range m, a ^ k * b ^ (m - 1 - k)) * (b - a) = b ^ m - a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ]
      have hsplit : ∑ k ∈ Finset.range (m' + 1), a ^ k * b ^ (m' + 1 + 1 - 1 - k) =
          b * ∑ k ∈ Finset.range (m' + 1), a ^ k * b ^ (m' + 1 - 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have heq : m' + 1 + 1 - 1 - k = (m' + 1 - 1 - k) + 1 := by omega
        rw [heq, pow_succ']; ring
      rw [hsplit, Nat.add_sub_cancel, show m' + 1 + 1 - 1 - (m' + 1) = 0 by omega,
        pow_zero, mul_one, add_mul]
      calc b * (∑ k ∈ Finset.range (m' + 1), a ^ k * b ^ (m' + 1 - 1 - k)) * (b - a) +
            a ^ (m' + 1) * (b - a)
          = b * ((∑ k ∈ Finset.range (m' + 1), a ^ k * b ^ (m' + 1 - 1 - k)) * (b - a)) +
              a ^ (m' + 1) * (b - a) := by ring
        _ = b * (b ^ (m' + 1) - a ^ (m' + 1)) + a ^ (m' + 1) * (b - a) := by rw [ih]
        _ = b ^ (m' + 2) - a ^ (m' + 2) := by ring

theorem geom_sum_one_sub_mul_eq {A : Type*} [CommRing A] (q : A) (m : ℕ) :
    (∑ k ∈ Finset.range m, q ^ k) * (1 - q) = 1 - q ^ m := by
  simpa using geom_sum_sub_mul_eq q 1 m

theorem geom_sum_U0_V_coe {K : Type*} [Field K] (x y α : K) (m : ℕ) :
    (((∑ k ∈ Finset.range m,
        ((PowerSeries.X * invOneSubCX x : K⟦X⟧) *
          (PowerSeries.C α * PowerSeries.X * motzkinGF x y α)) ^ k) : K⟦X⟧) : K⸨X⸩) =
      (1 - ((single 1 1 / (1 - HahnSeries.C x * single 1 1)) *
        (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) ^ m) /
        (1 - (single 1 1 / (1 - HahnSeries.C x * single 1 1)) *
          (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
  let U0 : K⟦X⟧ := PowerSeries.X * invOneSubCX x
  let V : K⟦X⟧ := PowerSeries.C α * PowerSeries.X * motzkinGF x y α
  have hps := geom_sum_one_sub_mul_eq (U0 * V) m
  have hcoe := congrArg (HahnSeries.ofPowerSeries ℤ K) hps
  have hU0 : (U0 : K⸨X⸩) = single 1 1 / (1 - HahnSeries.C x * single 1 1) := by
    simp [U0, invOneSubCX_coe, div_eq_mul_inv]
  have hV : (V : K⸨X⸩) = HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩) := by
    simp [V, HahnSeries.ofPowerSeries_C]
  have hden_ne : (1 - (U0 : K⸨X⸩) * (V : K⸨X⸩)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun s : K⸨X⸩ ↦ s.coeff 0) h0
    have hUV : ((U0 * V : K⟦X⟧) : K⸨X⸩) = (U0 : K⸨X⸩) * (V : K⸨X⸩) := by simp
    rw [← hUV, HahnSeries.coeff_sub, HahnSeries.coeff_one, ite_eq_left rfl,
      ← Nat.cast_zero (R := ℤ), coeff_coe_nat ((U0 * V : K⟦X⟧)) 0,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      show PowerSeries.constantCoeff U0 = 0 by simp [U0], zero_mul, sub_zero,
      HahnSeries.coeff_zero] at hc
    exact one_ne_zero hc
  simp only [map_mul, map_sub, map_one, map_pow] at hcoe
  rw [← hU0, ← hV]
  exact eq_div_of_mul_eq hden_ne hcoe

theorem one_sub_UV_coe_inv {K : Type*} [Field K] (x y α : K) :
    (single 1 (1 : K) / (1 - HahnSeries.C x * single 1 1)) /
      (1 - (single 1 1 / (1 - HahnSeries.C x * single 1 1)) *
        (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) =
      (single 1 1 * (motzkinGF x y α : K⸨X⸩)) /
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) := by
  have hps := congrArg (HahnSeries.ofPowerSeries ℤ K) (U0_mul_one_add_yU x y α)
  simp only [map_mul, map_add, map_sub, map_one, PowerSeries.coe_X,
    HahnSeries.ofPowerSeries_C, invOneSubCX_coe] at hps
  have hden1 : (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) ≠ 0 :=
    one_add_C_mul_single_mul_motzkinGF_ne_zero y x y α
  have hden2 : (1 - (single 1 (1 : K) / (1 - HahnSeries.C x * single 1 1)) *
      (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) : K⸨X⸩) ≠ 0 := by
    intro h0
    have hm := congrArg (· * (1 - HahnSeries.C x * single 1 1)) h0
    have hmul : (1 - (single 1 (1 : K) / (1 - HahnSeries.C x * single 1 1)) *
        (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
        (1 - HahnSeries.C x * single 1 1) =
        1 - HahnSeries.C x * single 1 1 -
          HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) := by
      have hne := one_sub_C_mul_single_ne_zero (K := K) x
      rw [sub_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne]; ring
    rw [hmul, zero_mul] at hm
    exact one_sub_C_mul_single_sub_C_mul_single_sq_mul_motzkinGF_ne_zero x α x y α hm
  rw [div_eq_div_iff hden2 hden1]
  have hps' : (single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1))) *
        (1 + HahnSeries.C y * single 1 1 * (motzkinGF x y α : K⸨X⸩)) =
      (single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 - (single 1 1 * (1 / (1 - HahnSeries.C x * single 1 1))) *
          (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
    simpa only [mul_assoc] using hps
  rw [mul_div_assoc', mul_one] at hps'
  exact hps'

theorem one_sub_VV_coe_inv {K : Type*} [Field K] (x y α : K) :
    (single 1 (1 : K) / (1 - HahnSeries.C y * single 1 1)) /
      (1 - (single 1 1 / (1 - HahnSeries.C y * single 1 1)) *
        (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) =
      (single 1 1 * (motzkinGF x y α : K⸨X⸩)) /
        (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) := by
  have hps := congrArg (HahnSeries.ofPowerSeries ℤ K) (V0_mul_one_add_xU x y α)
  simp only [map_mul, map_add, map_sub, map_one, PowerSeries.coe_X,
    HahnSeries.ofPowerSeries_C, invOneSubCX_coe] at hps
  have hden1 : (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩) : K⸨X⸩) ≠ 0 :=
    one_add_C_mul_single_mul_motzkinGF_ne_zero x x y α
  have hden2 : (1 - (single 1 (1 : K) / (1 - HahnSeries.C y * single 1 1)) *
      (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩)) : K⸨X⸩) ≠ 0 := by
    intro h0
    have hm := congrArg (· * (1 - HahnSeries.C y * single 1 1)) h0
    have hmul : (1 - (single 1 (1 : K) / (1 - HahnSeries.C y * single 1 1)) *
        (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) *
        (1 - HahnSeries.C y * single 1 1) =
        1 - HahnSeries.C y * single 1 1 -
          HahnSeries.C α * single 1 1 ^ 2 * (motzkinGF x y α : K⸨X⸩) := by
      have hne := one_sub_C_mul_single_ne_zero (K := K) y
      rw [sub_mul, one_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hne]; ring
    rw [hmul, zero_mul] at hm
    exact one_sub_C_mul_single_sub_C_mul_single_sq_mul_motzkinGF_ne_zero y α x y α hm
  rw [div_eq_div_iff hden2 hden1]
  have hps' : (single 1 1 * (1 / (1 - HahnSeries.C y * single 1 1))) *
        (1 + HahnSeries.C x * single 1 1 * (motzkinGF x y α : K⸨X⸩)) =
      (single 1 1 * (motzkinGF x y α : K⸨X⸩)) *
        (1 - (single 1 1 * (1 / (1 - HahnSeries.C y * single 1 1))) *
          (HahnSeries.C α * single 1 1 * (motzkinGF x y α : K⸨X⸩))) := by
    simpa only [mul_assoc] using hps
  rw [mul_div_assoc', mul_one] at hps'
  exact hps'

end Papers.arxiv_2501_09208
