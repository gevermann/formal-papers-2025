module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hala King, Victor Pambuccian, "Generalized
   Schatunowsky theorem in a weak arithmetic", arXiv:2506.08256,
   https://arxiv.org/abs/2506.08256. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2506_08256.NatPrimeGap
public import Papers.arxiv_2506_08256.OsadaLemma

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Countermodel `𝒞(ℚ_ℤ[X])` and Refutation of `A16` and `A17`

This module defines the first countermodel of Section 5 of `arXiv:2506.08256`: the positive cone
`𝒞(ℚ_ℤ[X])` of the ring `ℚ_ℤ[X]` of rational polynomials with integer constant term, ordered by
leading coefficient.

We prove:
* `𝒞(ℚ_ℤ[X]) ⊨ PA⁻` and `𝒞(ℚ_ℤ[X]) ⊨ A20`.
* Exact characterization of standard and nonstandard `π₂`-primes in `𝒞(ℚ_ℤ[X])`.
* `¬(𝒞(ℚ_ℤ[X]) ⊨ A16)` (witnessed by the prime `X + 1`) and `¬(𝒞(ℚ_ℤ[X]) ⊨ A17)` (witnessed by
  the prime `X - 1`).
* **Formalization Note counterexample**: `𝒞(ℚ_ℤ[X]) ⊨ ax16Literal`, showing that omitting the
  inner parentheses in `A16` makes the displayed formula trivially valid even where `A16` fails.

The prime-density proof (`𝒞(ℚ_ℤ[X]) ⊨ A19`) and resulting independence theorems live in
`Papers.arxiv_2506_08256.RatIntConstDensity`.

## Main definitions

* `Papers.arxiv_2506_08256.PosConeRatIntConstPoly`: the positive cone `𝒞(ℚ_ℤ[X])`.

## Main results

* `Papers.arxiv_2506_08256.PosConeRatIntConstPoly.models_paMinus`: `𝒞(ℚ_ℤ[X]) ⊨ PA⁻`.
* `Papers.arxiv_2506_08256.PosConeRatIntConstPoly.models_ax20`: `𝒞(ℚ_ℤ[X]) ⊨ A20`.
* `Papers.arxiv_2506_08256.PosConeRatIntConstPoly.not_models_ax16`: `¬(𝒞(ℚ_ℤ[X]) ⊨ A16)`.
* `Papers.arxiv_2506_08256.PosConeRatIntConstPoly.not_models_ax17`: `¬(𝒞(ℚ_ℤ[X]) ⊨ A17)`.
-/

public section

namespace Papers.arxiv_2506_08256

open FirstOrder FirstOrder.Language Polynomial

/-- The positive cone `𝒞(ℚ_ℤ[X])` of rational polynomials with integer constant term, ordered
by leading coefficient (Section 5 of `arXiv:2506.08256`). -/
@[ext]
structure PosConeRatIntConstPoly where
  /-- The underlying polynomial in `ℚ[X]`. -/
  val : ℚ[X]
  /-- The constant term lies in `ℤ`. -/
  coeff_zero_int : ∃ z : ℤ, val.coeff 0 = (z : ℚ)
  /-- Nonnegativity in the leading-coefficient ordering. -/
  nonneg : val = 0 ∨ 0 < val.leadingCoeff

namespace PosConeRatIntConstPoly

noncomputable instance instZero : Zero PosConeRatIntConstPoly :=
  ⟨⟨0, ⟨0, by simp⟩, Or.inl rfl⟩⟩

noncomputable instance instOne : One PosConeRatIntConstPoly :=
  ⟨⟨1, ⟨1, by simp⟩, Or.inr (by simp)⟩⟩

noncomputable instance instAdd : Add PosConeRatIntConstPoly where
  add f g :=
    { val := f.val + g.val
      coeff_zero_int := by
        obtain ⟨zf, hzf⟩ := f.coeff_zero_int
        obtain ⟨zg, hzg⟩ := g.coeff_zero_int
        exact ⟨zf + zg, by simp [hzf, hzg]⟩
      nonneg := by
        rcases f.nonneg with hf0 | hfpos
        · rw [hf0, zero_add]; exact g.nonneg
        · rcases g.nonneg with hg0 | hgpos
          · rw [hg0, add_zero]; exact Or.inr hfpos
          · exact Or.inr (polyPos_add hfpos hgpos) }

noncomputable instance instMul : Mul PosConeRatIntConstPoly where
  mul f g :=
    { val := f.val * g.val
      coeff_zero_int := by
        obtain ⟨zf, hzf⟩ := f.coeff_zero_int
        obtain ⟨zg, hzg⟩ := g.coeff_zero_int
        exact ⟨zf * zg, by simp [mul_coeff_zero, hzf, hzg]⟩
      nonneg := by
        rcases f.nonneg with hf0 | hfpos
        · rw [hf0, zero_mul]; exact Or.inl rfl
        · rcases g.nonneg with hg0 | hgpos
          · rw [hg0, mul_zero]; exact Or.inl rfl
          · exact Or.inr (polyPos_mul hfpos hgpos) }

instance instLT : LT PosConeRatIntConstPoly where
  lt f g := 0 < (g.val - f.val).leadingCoeff

instance instNonempty : Nonempty PosConeRatIntConstPoly := ⟨0⟩

@[simp] theorem zero_val : (0 : PosConeRatIntConstPoly).val = 0 := by rfl
@[simp] theorem one_val : (1 : PosConeRatIntConstPoly).val = 1 := by rfl
@[simp] theorem add_val (f g : PosConeRatIntConstPoly) : (f + g).val = f.val + g.val := by rfl
@[simp] theorem mul_val (f g : PosConeRatIntConstPoly) : (f * g).val = f.val * g.val := by rfl
@[simp] theorem lt_iff (f g : PosConeRatIntConstPoly) : f < g ↔ 0 < (g.val - f.val).leadingCoeff :=
  by rfl

/-- Canonical `arithmeticLang.Structure` on `𝒞(ℚ_ℤ[X])`. -/
noncomputable instance instArithStructure : arithmeticLang.Structure PosConeRatIntConstPoly :=
  arithStructureOf PosConeRatIntConstPoly

/-- `𝒞(ℚ_ℤ[X])` is a model of `PA⁻` (Section 5). -/
theorem models_paMinus : PosConeRatIntConstPoly ⊨ paMinus := by
  refine models_paMinus_of_axioms ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y z
    exact PosConeRatIntConstPoly.ext (by simp only [aAdd_arithStructureOf, add_val, add_assoc])
  · intro x y
    exact PosConeRatIntConstPoly.ext (by simp only [aAdd_arithStructureOf, add_val, add_comm])
  · intro x y z
    exact PosConeRatIntConstPoly.ext (by simp only [aMul_arithStructureOf, mul_val, mul_assoc])
  · intro x y
    exact PosConeRatIntConstPoly.ext (by simp only [aMul_arithStructureOf, mul_val, mul_comm])
  · intro x y z
    exact PosConeRatIntConstPoly.ext
      (by simp only [aAdd_arithStructureOf, aMul_arithStructureOf, add_val, mul_val, mul_add])
  · intro x
    constructor
    · exact PosConeRatIntConstPoly.ext
        (by simp only [aAdd_arithStructureOf, aZero_arithStructureOf, add_val, zero_val, add_zero])
    · exact PosConeRatIntConstPoly.ext
        (by simp only [aMul_arithStructureOf, aZero_arithStructureOf, mul_val, zero_val, mul_zero])
  · intro x
    exact PosConeRatIntConstPoly.ext
      (by simp only [aMul_arithStructureOf, aOne_arithStructureOf, mul_val, one_val, mul_one])
  · intro x y z ⟨hxy, hyz⟩
    simp only [aLT_arithStructureOf, lt_iff] at hxy hyz ⊢
    have heq : z.val - x.val = (z.val - y.val) + (y.val - x.val) := by ring
    rw [heq]
    exact polyPos_add hyz hxy
  · intro x
    simp only [aLT_arithStructureOf, lt_iff, sub_self, leadingCoeff_zero, lt_irrefl,
      not_false_eq_true]
  · intro x y
    simp only [aLT_arithStructureOf, lt_iff]
    by_cases h : y.val - x.val = 0
    · exact Or.inr (Or.inl (PosConeRatIntConstPoly.ext (sub_eq_zero.1 h).symm))
    · have hne : (y.val - x.val).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 h
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · right; right
        have heq : x.val - y.val = -(y.val - x.val) := by ring
        rw [heq]
        exact polyPos_neg_of_neg hneg
      · exact Or.inl hpos
  · intro x y z hxy
    simp only [aLT_arithStructureOf, aAdd_arithStructureOf, lt_iff, add_val] at hxy ⊢
    have heq : y.val + z.val - (x.val + z.val) = y.val - x.val := by ring
    rwa [heq]
  · intro x y z ⟨hz, hxy⟩
    simp only [aLT_arithStructureOf, aZero_arithStructureOf, aMul_arithStructureOf, lt_iff,
      zero_val, sub_zero, mul_val] at hz hxy ⊢
    have heq : y.val * z.val - x.val * z.val = (y.val - x.val) * z.val := by ring
    rw [heq]
    exact polyPos_mul hxy hz
  · intro x y
    classical
    by_cases hxy : aLT x y
    · simp only [aLT_arithStructureOf, lt_iff] at hxy
      obtain ⟨zx, hzx⟩ := x.coeff_zero_int
      obtain ⟨zy, hzy⟩ := y.coeff_zero_int
      refine ⟨⟨y.val - x.val, ⟨zy - zx, by simp [hzx, hzy]⟩, Or.inr hxy⟩, fun _ ↦ ?_⟩
      apply PosConeRatIntConstPoly.ext
      simp only [aAdd_arithStructureOf, add_val]
      ring
    · exact ⟨0, fun h ↦ False.elim (hxy h)⟩
  · intro x
    simp only [aLT_arithStructureOf, aZero_arithStructureOf, aOne_arithStructureOf, lt_iff,
      zero_val, one_val, sub_zero, leadingCoeff_one, zero_lt_one, true_and]
    intro hx
    by_cases hdeg : 0 < x.val.natDegree
    · left
      have h1deg : (1 : ℚ[X]).natDegree < x.val.natDegree := by simpa using hdeg
      exact polyPos_sub_of_natDegree_lt h1deg hx
    · have hd0 : x.val.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
      have hxeq : x.val = C (x.val.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      obtain ⟨z, hz⟩ := x.coeff_zero_int
      have hzpos : 0 < z := by
        have hlc : x.val.leadingCoeff = (z : ℚ) := by rw [hxeq, leadingCoeff_C, hz]
        rw [hlc] at hx
        exact_mod_cast hx
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hzpos) with hzgt | hzeq
      · left
        have heq : x.val - 1 = C ((z : ℚ) - 1) := by rw [hxeq, hz, map_sub, map_one]
        rw [heq, leadingCoeff_C]
        have : (1 : ℚ) < (z : ℚ) := by exact_mod_cast hzgt
        linarith
      · right
        apply PosConeRatIntConstPoly.ext
        have hz1 : z = 1 := by omega
        rw [hxeq, hz, hz1, Int.cast_one, map_one, one_val]
  · intro x
    simp only [aLT_arithStructureOf, aZero_arithStructureOf, lt_iff, zero_val, sub_zero]
    rcases x.nonneg with h0 | hpos
    · exact Or.inr (PosConeRatIntConstPoly.ext h0)
    · exact Or.inl hpos

/-- Numerals in `𝒞(ℚ_ℤ[X])` are constant polynomials `C (n : ℚ)`. -/
@[simp]
theorem aNum_val (n : ℕ) : (aNum (M := PosConeRatIntConstPoly) n).val = C (n : ℚ) := by
  match n with
  | 0 => simp [aNum_zero]
  | 1 => simp [aNum_one]
  | k + 2 =>
    rw [aNum_add_two, aAdd_arithStructureOf, add_val, aNum_val (k + 1), aOne_arithStructureOf,
      one_val]
    have : C ((k + 2 : ℕ) : ℚ) = C ((k + 1 : ℕ) : ℚ) + 1 := by
      rw [show (k + 2 : ℕ) = (k + 1) + 1 by rfl]
      push_cast; rw [map_add, C.map_one]
    exact this.symm

/-- Standard primes `p : ℕ` satisfy `π₂(p̄)` in `𝒞(ℚ_ℤ[X])`. -/
theorem aPi2_aNum_of_prime {p : ℕ} (hp : Nat.Prime p) :
    aPi2 (aNum (M := PosConeRatIntConstPoly) p) := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  rw [aPi2_iff]
  intro a b c
  have h1p : aLT (aOne : PosConeRatIntConstPoly) (aNum p) := by
    rw [← aNum_one]
    exact pa_aNum_strictMono hp.one_lt
  by_cases heq : aMul (aNum p) c = aMul a b
  · have hval : C (p : ℚ) * c.val = a.val * b.val := by
      have h := congrArg PosConeRatIntConstPoly.val heq
      simpa only [aMul_arithStructureOf, mul_val, aNum_val] using h
    obtain ⟨za, hza⟩ := a.coeff_zero_int
    obtain ⟨zb, hzb⟩ := b.coeff_zero_int
    obtain ⟨zc, hzc⟩ := c.coeff_zero_int
    have hcoeff : (p : ℤ) * zc = za * zb := by
      have h0 := congrArg (fun f : ℚ[X] ↦ f.coeff 0) hval
      simp only [mul_coeff_zero, coeff_C_zero, hza, hzb, hzc] at h0
      exact_mod_cast h0
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have hdvd : (p : ℤ) ∣ za * zb := ⟨zc, hcoeff.symm⟩
    have hpq_pos : (0 : ℚ) < (p : ℚ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.pos)
    rcases hpZ.dvd_or_dvd hdvd with ⟨k, hka⟩ | ⟨k, hkb⟩
    · refine ⟨⟨C (p : ℚ)⁻¹ * a.val, ⟨k, ?_⟩, ?_⟩, h1p, fun _ ↦ Or.inl ?_⟩
      · simp only [mul_coeff_zero, coeff_C_zero, hza, hka, Int.cast_mul, Int.cast_natCast]
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp [hp0]
      · rcases a.nonneg with ha0 | hapos
        · rw [ha0, mul_zero]; exact Or.inl rfl
        · exact Or.inr (polyPos_mul (by rwa [leadingCoeff_C]) hapos)
      · ext
        simp only [aMul_arithStructureOf, mul_val, aNum_val, ← mul_assoc, ← map_mul]
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        simp [hp0]
    · refine ⟨⟨C (p : ℚ)⁻¹ * b.val, ⟨k, ?_⟩, ?_⟩, h1p, fun _ ↦ Or.inr ?_⟩
      · simp only [mul_coeff_zero, coeff_C_zero, hzb, hkb, Int.cast_mul, Int.cast_natCast]
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp [hp0]
      · rcases b.nonneg with hb0 | hbpos
        · rw [hb0, mul_zero]; exact Or.inl rfl
        · exact Or.inr (polyPos_mul (by rwa [leadingCoeff_C]) hbpos)
      · ext
        simp only [aMul_arithStructureOf, mul_val, aNum_val, ← mul_assoc, ← map_mul]
        have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
        simp [hp0]
  · exact ⟨0, h1p, fun h ↦ False.elim (heq h)⟩

/-- Helper to rescale a nonzero rational polynomial with nonzero constant term so that it lies in
`𝒞(ℚ_ℤ[X])` with constant term `±1`. -/
private theorem exists_rescale_unit_const {g : ℚ[X]} (hg0 : g ≠ 0) (hc0 : g.coeff 0 ≠ 0) :
    ∃ c : ℚ, c ≠ 0 ∧ 0 < (C c * g).leadingCoeff ∧
      ((C c * g).coeff 0 = 1 ∨ (C c * g).coeff 0 = -1) := by
  have hlc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
  have habs_pos : 0 < |g.coeff 0| := abs_pos.2 hc0
  have hinv_pos : 0 < |g.coeff 0|⁻¹ := inv_pos.2 habs_pos
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · refine ⟨-|g.coeff 0|⁻¹, neg_ne_zero.2 hinv_pos.ne', ?_, ?_⟩
    · rw [leadingCoeff_mul, leadingCoeff_C]
      exact mul_pos_of_neg_of_neg (neg_lt_zero.2 hinv_pos) hneg
    · rw [mul_coeff_zero, coeff_C_zero]
      rcases lt_or_gt_of_ne hc0 with hcneg | hcpos
      · left
        rw [abs_of_neg hcneg]
        field_simp [hc0]
      · right
        rw [abs_of_pos hcpos]
        field_simp [hc0]
  · refine ⟨|g.coeff 0|⁻¹, hinv_pos.ne', ?_, ?_⟩
    · rw [leadingCoeff_mul, leadingCoeff_C]
      exact mul_pos hinv_pos hpos
    · rw [mul_coeff_zero, coeff_C_zero]
      rcases lt_or_gt_of_ne hc0 with hcneg | hcpos
      · right
        rw [abs_of_neg hcneg]
        field_simp [hc0]
      · left
        rw [abs_of_pos hcpos]
        field_simp [hc0]

/-- Characterization of nonstandard `π₂`-primes in `𝒞(ℚ_ℤ[X])`: a polynomial of degree `≥ 1` in
`𝒞(ℚ_ℤ[X])` is prime iff its constant term is `±1` and it is irreducible in `ℚ[X]`. -/
theorem aPi2_of_natDegree_pos_iff {f : PosConeRatIntConstPoly} (hdeg : 1 ≤ f.val.natDegree) :
    aPi2 f ↔ (f.val.coeff 0 = 1 ∨ f.val.coeff 0 = -1) ∧ Irreducible f.val := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  have hf_ne0 : f.val ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hf_pos : 0 < f.val.leadingCoeff := f.nonneg.resolve_left hf_ne0
  constructor
  · intro hpi
    have hpi1 : aPi1 f := pa_pi1_of_pi2 hpi
    -- Step 1: Constant term must be ±1, else a prime divisor of f(0) (or 2 if f(0) = 0) divides f.
    have hpm1 : f.val.coeff 0 = 1 ∨ f.val.coeff 0 = -1 := by
      obtain ⟨z, hz⟩ := f.coeff_zero_int
      by_contra hnot
      push Not at hnot
      have hdiv : ∃ p : ℕ, 2 ≤ p ∧ (p : ℤ) ∣ z := by
        by_cases hz0 : z = 0
        · exact ⟨2, le_rfl, hz0 ▸ dvd_zero _⟩
        · have habs : 2 ≤ z.natAbs := by
            have h1 : z ≠ 1 := fun h ↦ hnot.1 (by rw [hz, h, Int.cast_one])
            have hm1 : z ≠ -1 := fun h ↦ hnot.2 (by rw [hz, h, Int.cast_neg, Int.cast_one])
            omega
          refine ⟨z.natAbs.minFac, (Nat.minFac_prime (by omega)).two_le, ?_⟩
          exact Int.natCast_dvd.2 (Nat.minFac_dvd z.natAbs)
      obtain ⟨p, hp2, ⟨k, hzk⟩⟩ := hdiv
      have hp_pos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
      let a : PosConeRatIntConstPoly :=
        ⟨C (p : ℚ), ⟨(p : ℤ), by simp⟩, Or.inr (by rw [leadingCoeff_C]; exact hp_pos)⟩
      let b : PosConeRatIntConstPoly :=
        ⟨C (p : ℚ)⁻¹ * f.val,
          ⟨k, by
            simp only [mul_coeff_zero, coeff_C_zero, hz, hzk, Int.cast_mul, Int.cast_natCast]
            field_simp [hp_pos.ne']⟩,
          Or.inr (polyPos_mul (by rw [leadingCoeff_C]; exact inv_pos.2 hp_pos) hf_pos)⟩
      have hfab : f = aMul a b := by
        ext
        simp only [aMul_arithStructureOf, mul_val, a, b, ← mul_assoc, ← map_mul]
        simp [hp_pos.ne']
      rcases (aPi1_iff.1 hpi1 a b).2 hfab with ha1 | hb1
      · have hval := congrArg PosConeRatIntConstPoly.val ha1
        simp only [a, aOne_arithStructureOf, one_val] at hval
        have h0 := congrArg (fun g : ℚ[X] ↦ g.coeff 0) hval
        simp only [coeff_C_zero, coeff_one, ↓reduceIte] at h0
        have : p = 1 := by exact_mod_cast h0
        omega
      · have hval := congrArg PosConeRatIntConstPoly.val hb1
        simp only [b, aOne_arithStructureOf, one_val] at hval
        have hdeg_b : (C (p : ℚ)⁻¹ * f.val).natDegree = f.val.natDegree := by
          rw [natDegree_C_mul (inv_ne_zero hp_pos.ne')]
        rw [hval, natDegree_one] at hdeg_b
        omega
    -- Step 2: Irreducibility in ℚ[X].
    refine ⟨hpm1, ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩⟩
    · have h0 := natDegree_eq_zero_of_isUnit hu
      omega
    · have hg0 : g ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hgh, h0, zero_mul])
      have hh0 : h ≠ 0 := fun h0 ↦ hf_ne0 (by rw [hgh, h0, mul_zero])
      have hf0_ne : f.val.coeff 0 ≠ 0 := by rcases hpm1 with h1 | h1 <;> norm_num [h1]
      have hmul0 : g.coeff 0 * h.coeff 0 = f.val.coeff 0 := by
        rw [← mul_coeff_zero, ← hgh]
      have hg0c : g.coeff 0 ≠ 0 := fun hc ↦ hf0_ne (by rw [← hmul0, hc, zero_mul])
      obtain ⟨c, hc0, hlc_g', hc0_g'⟩ := exists_rescale_unit_const hg0 hg0c
      let g' : ℚ[X] := C c * g
      let h' : ℚ[X] := C c⁻¹ * h
      have hg'h' : g' * h' = f.val := by
        dsimp [g', h']
        calc
          C c * g * (C c⁻¹ * h) = (C c * C c⁻¹) * (g * h) := by ring
          _ = C (c * c⁻¹) * f.val := by rw [← map_mul, ← hgh]
          _ = f.val := by simp [hc0]
      have hlc_h' : 0 < h'.leadingCoeff := by
        have hmul_lc : g'.leadingCoeff * h'.leadingCoeff = f.val.leadingCoeff := by
          rw [← leadingCoeff_mul, hg'h']
        nlinarith
      have hc0_h' : ∃ z : ℤ, h'.coeff 0 = (z : ℚ) := by
        have hprod0 : g'.coeff 0 * h'.coeff 0 = f.val.coeff 0 := by
          rw [← mul_coeff_zero, hg'h']
        rcases hc0_g' with hg1 | hgm1
        · rw [hg1, one_mul] at hprod0
          rcases hpm1 with hf1 | hfm1
          · exact ⟨1, by rw [hprod0, hf1]; norm_num⟩
          · exact ⟨-1, by rw [hprod0, hfm1]; norm_num⟩
        · rw [hgm1, neg_one_mul] at hprod0
          rcases hpm1 with hf1 | hfm1
          · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one]; linarith⟩
          · exact ⟨1, by rw [Int.cast_one]; linarith⟩
      let a : PosConeRatIntConstPoly :=
        ⟨g', by
          rcases hc0_g' with h1 | h1
          · exact ⟨1, by rw [Int.cast_one]; exact h1⟩
          · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one]; exact h1⟩, Or.inr hlc_g'⟩
      let b : PosConeRatIntConstPoly := ⟨h', hc0_h', Or.inr hlc_h'⟩
      have hfab : f = aMul a b :=
        PosConeRatIntConstPoly.ext (by simpa only [aMul_arithStructureOf, mul_val] using hg'h'.symm)
      rcases (aPi1_iff.1 hpi1 a b).2 hfab with ha1 | hb1
      · left
        have hval : C c * g = 1 := by
          simpa only [a, aOne_arithStructureOf, one_val] using
            congrArg PosConeRatIntConstPoly.val ha1
        have hgeq : g = C c⁻¹ := by
          calc
            g = C c⁻¹ * (C c * g) := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one,
              one_mul]
            _ = C c⁻¹ := by rw [hval, mul_one]
        rw [hgeq]
        exact isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero hc0))
      · right
        have hval : C c⁻¹ * h = 1 := by
          simpa only [b, aOne_arithStructureOf, one_val] using
            congrArg PosConeRatIntConstPoly.val hb1
        have hheq : h = C c := by
          calc
            h = C c * (C c⁻¹ * h) := by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one,
              one_mul]
            _ = C c := by rw [hval, mul_one]
        rw [hheq]
        exact isUnit_C.2 (isUnit_iff_ne_zero.2 hc0)
  · rintro ⟨hpm1, hirr⟩
    have h1f : aLT (aOne : PosConeRatIntConstPoly) f := by
      simp only [aLT_arithStructureOf, aOne_arithStructureOf, lt_iff, one_val]
      have h1deg : (1 : ℚ[X]).natDegree < f.val.natDegree := by rw [natDegree_one]; omega
      exact polyPos_sub_of_natDegree_lt h1deg hf_pos
    rw [aPi2_iff]
    intro a b c
    by_cases heq : aMul f c = aMul a b
    · have hval : f.val * c.val = a.val * b.val := by
        simpa only [aMul_arithStructureOf, mul_val] using congrArg PosConeRatIntConstPoly.val heq
      have hprime : Prime f.val := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
      have hdvd : f.val ∣ a.val * b.val := ⟨c.val, hval.symm⟩
      have hmk : ∀ (u : PosConeRatIntConstPoly) (d : ℚ[X]), u.val = f.val * d →
          ∃ d' : PosConeRatIntConstPoly, aMul f d' = u := by
        intro u d hud
        have hd_int : ∃ z : ℤ, d.coeff 0 = (z : ℚ) := by
          obtain ⟨zu, hzu⟩ := u.coeff_zero_int
          have h0 : u.val.coeff 0 = f.val.coeff 0 * d.coeff 0 := by rw [hud, mul_coeff_zero]
          rcases hpm1 with h1 | hm1
          · exact ⟨zu, by rw [h1, one_mul] at h0; rw [← h0, hzu]⟩
          · exact ⟨-zu, by rw [hm1, neg_one_mul] at h0; rw [Int.cast_neg, ← hzu, h0, neg_neg]⟩
        have hd_nn : d = 0 ∨ 0 < d.leadingCoeff := by
          by_cases hd0 : d = 0
          · exact Or.inl hd0
          · right
            have hu0 : u.val ≠ 0 := by rw [hud]; exact mul_ne_zero hf_ne0 hd0
            have hupos : 0 < u.val.leadingCoeff := u.nonneg.resolve_left hu0
            rw [hud, leadingCoeff_mul] at hupos
            nlinarith
        exact ⟨⟨d, hd_int, hd_nn⟩, PosConeRatIntConstPoly.ext
          (by simpa only [aMul_arithStructureOf, mul_val] using hud.symm)⟩
      rcases hprime.dvd_or_dvd hdvd with ⟨d, hda⟩ | ⟨d, hdb⟩
      · obtain ⟨d', hd'⟩ := hmk a d hda
        exact ⟨d', h1f, fun _ ↦ Or.inl hd'⟩
      · obtain ⟨d', hd'⟩ := hmk b d hdb
        exact ⟨d', h1f, fun _ ↦ Or.inr hd'⟩
    · exact ⟨0, h1f, fun h ↦ False.elim (heq h)⟩

/-- `𝒞(ℚ_ℤ[X])` satisfies Axiom `A20` (every element `> 1` has a prime divisor; Section 5). -/
theorem models_ax20 : PosConeRatIntConstPoly ⊨ ax20 := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  rw [realize_ax20]
  intro f
  by_cases h1f : aLT (aOne : PosConeRatIntConstPoly) f
  · obtain ⟨z, hz⟩ := f.coeff_zero_int
    have hf0 : f.val ≠ 0 := fun h ↦ by
      have : aLT (aOne : PosConeRatIntConstPoly) aZero := by
        have hfzero : f = aZero :=
          PosConeRatIntConstPoly.ext (by rw [h, aZero_arithStructureOf, zero_val])
        rwa [hfzero] at h1f
      exact pa_lt_asymm pa_zero_lt_one this
    have hf_pos : 0 < f.val.leadingCoeff := f.nonneg.resolve_left hf0
    by_cases hz0 : z = 0
    · refine ⟨aNum 2, fun _ ↦ ⟨aPi2_aNum_of_prime (by decide), aDvd_iff.2 ?_⟩⟩
      refine ⟨⟨C (2 : ℚ)⁻¹ * f.val, ⟨0, by simp [hz, hz0]⟩,
        Or.inr (polyPos_mul (by rw [leadingCoeff_C]; norm_num) hf_pos)⟩, ?_⟩
      apply PosConeRatIntConstPoly.ext
      simp only [aMul_arithStructureOf, mul_val, aNum_val, ← mul_assoc, ← map_mul]
      norm_num
    · by_cases hpm1 : z = 1 ∨ z = -1
      · -- Constant term is ±1 and f > 1, so deg f ≥ 1; factor f in the UFD ℚ[X].
        have hdeg : 1 ≤ f.val.natDegree := by
          by_contra hlt
          have hd0 : f.val.natDegree = 0 := by omega
          have hfeq : f.val = C (z : ℚ) := by rw [eq_C_of_natDegree_eq_zero hd0, hz]
          have h1f' : 0 < (f.val - 1).leadingCoeff := by
            have := (lt_iff _ _).1 ((aLT_arithStructureOf _ _).1 h1f)
            simpa only [aOne_arithStructureOf, one_val] using this
          have hsub : f.val - 1 = C ((z : ℚ) - 1) := by rw [hfeq, map_sub, map_one]
          rw [hsub, leadingCoeff_C] at h1f'
          rcases hpm1 with rfl | rfl <;> norm_num at h1f'
        have hnu : ¬IsUnit f.val := fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega
        obtain ⟨g, hgirr, ⟨h, hgh⟩⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
        have hg0 : g ≠ 0 := hgirr.ne_zero
        have hf0c : f.val.coeff 0 ≠ 0 := by
          rw [hz]; rcases hpm1 with rfl | rfl <;> norm_num
        have hg0c : g.coeff 0 ≠ 0 := fun hc ↦ hf0c (by rw [hgh, mul_coeff_zero, hc, zero_mul])
        obtain ⟨c, hc0, hlc_g', hc0_g'⟩ := exists_rescale_unit_const hg0 hg0c
        let g' : ℚ[X] := C c * g
        let h' : ℚ[X] := C c⁻¹ * h
        have hg'h' : g' * h' = f.val := by
          dsimp [g', h']
          calc
            C c * g * (C c⁻¹ * h) = (C c * C c⁻¹) * (g * h) := by ring
            _ = C (c * c⁻¹) * f.val := by rw [← map_mul, ← hgh]
            _ = f.val := by simp [hc0]
        have hg'_irr : Irreducible g' := by
          have hu : IsUnit (C c) := isUnit_C.2 (isUnit_iff_ne_zero.2 hc0)
          exact (Associated.irreducible_iff ⟨hu.unit, mul_comm _ _⟩).1 hgirr
        have hg'_deg : 1 ≤ g'.natDegree := by
          by_contra hlt
          have hd0 : g'.natDegree = 0 := by omega
          have hg'eq : g' = C (g'.coeff 0) := eq_C_of_natDegree_eq_zero hd0
          have hg'u : IsUnit g' := by
            rw [hg'eq]
            apply isUnit_C.2
            rcases hc0_g' with h | h <;> rw [h] <;> simp
          exact hg'_irr.not_isUnit hg'u
        have hlc_h' : 0 < h'.leadingCoeff := by
          have hmul : g'.leadingCoeff * h'.leadingCoeff = f.val.leadingCoeff := by
            rw [← leadingCoeff_mul, hg'h']
          nlinarith
        have hc0_h' : ∃ w : ℤ, h'.coeff 0 = (w : ℚ) := by
          have hprod : g'.coeff 0 * h'.coeff 0 = f.val.coeff 0 := by rw [← mul_coeff_zero, hg'h']
          rcases hc0_g' with h1 | hm1
          · rw [h1, one_mul] at hprod; exact ⟨z, by rw [hprod, hz]⟩
          · rw [hm1, neg_one_mul] at hprod
            exact ⟨-z, by rw [Int.cast_neg, ← hz]; linarith⟩
        let p : PosConeRatIntConstPoly :=
          ⟨g', by
            rcases hc0_g' with h1 | h1
            · exact ⟨1, by rw [Int.cast_one]; exact h1⟩
            · exact ⟨-1, by rw [Int.cast_neg, Int.cast_one]; exact h1⟩, Or.inr hlc_g'⟩
        refine ⟨p, fun _ ↦ ⟨(aPi2_of_natDegree_pos_iff hg'_deg).2 ⟨hc0_g', hg'_irr⟩,
          aDvd_iff.2 ⟨⟨h', hc0_h', Or.inr hlc_h'⟩,
            PosConeRatIntConstPoly.ext
              (by simpa only [aMul_arithStructureOf, mul_val] using hg'h')⟩⟩⟩
      · -- |z| ≥ 2, so minFac |z| is a standard prime dividing f.
        have habs : 2 ≤ z.natAbs := by omega
        let p : ℕ := z.natAbs.minFac
        have hp : Nat.Prime p := Nat.minFac_prime (by omega)
        have hpdvd : (p : ℤ) ∣ z := Int.natCast_dvd.2 (Nat.minFac_dvd z.natAbs)
        obtain ⟨k, hzk⟩ := hpdvd
        have hp_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
        refine ⟨aNum p, fun _ ↦ ⟨aPi2_aNum_of_prime hp, aDvd_iff.2 ?_⟩⟩
        refine ⟨⟨C (p : ℚ)⁻¹ * f.val,
          ⟨k, by
            simp only [mul_coeff_zero, coeff_C_zero, hz, hzk, Int.cast_mul, Int.cast_natCast]
            field_simp [hp_pos.ne']⟩,
          Or.inr (polyPos_mul (by rw [leadingCoeff_C]; exact inv_pos.2 hp_pos) hf_pos)⟩, ?_⟩
        ext
        simp only [aMul_arithStructureOf, mul_val, aNum_val, ← mul_assoc, ← map_mul]
        simp [hp_pos.ne']
  · exact ⟨0, fun h ↦ False.elim (h1f h)⟩

/-- Linear prime `r X + 1` in `𝒞(ℚ_ℤ[X])` for any positive rational `r`. -/
noncomputable def linearPrime (r : ℚ) (hr : 0 < r) : PosConeRatIntConstPoly :=
  ⟨C r * X + 1, ⟨1, by simp⟩,
    Or.inr (by
      have hdeg : (1 : ℚ[X]).degree < (C r * X).degree := by
        rw [degree_one, degree_C_mul_X hr.ne']; exact WithBot.coe_lt_coe.2 zero_lt_one
      rw [add_comm, leadingCoeff_add_of_degree_lt hdeg, leadingCoeff_C_mul_X]
      exact hr)⟩

/-- Underlying polynomial of `linearPrime r hr`. -/
@[simp]
theorem linearPrime_val (r : ℚ) (hr : 0 < r) : (linearPrime r hr).val = C r * X + 1 := by rfl

/-- `linearPrime r hr` has `natDegree = 1`. -/
theorem linearPrime_natDegree (r : ℚ) (hr : 0 < r) : (linearPrime r hr).val.natDegree = 1 := by
  have hdeg1 : (linearPrime r hr).val.degree = 1 := by
    rw [linearPrime_val]
    have hlt : (1 : ℚ[X]).degree < (C r * X).degree := by
      rw [degree_one, degree_C_mul_X hr.ne']; exact WithBot.coe_lt_coe.2 zero_lt_one
    rw [add_comm, degree_add_eq_right_of_degree_lt hlt, degree_C_mul_X hr.ne']
  exact natDegree_eq_of_degree_eq_some hdeg1

/-- `linearPrime r hr` is a `π₂`-prime in `𝒞(ℚ_ℤ[X])`. -/
theorem linearPrime_aPi2 {r : ℚ} (hr : 0 < r) : aPi2 (linearPrime r hr) := by
  have hdeg1 : (linearPrime r hr).val.degree = 1 := by
    rw [linearPrime_val]
    have hlt : (1 : ℚ[X]).degree < (C r * X).degree := by
      rw [degree_one, degree_C_mul_X hr.ne']; exact WithBot.coe_lt_coe.2 zero_lt_one
    rw [add_comm, degree_add_eq_right_of_degree_lt hlt, degree_C_mul_X hr.ne']
  have hndeg : (linearPrime r hr).val.natDegree = 1 := linearPrime_natDegree r hr
  exact (aPi2_of_natDegree_pos_iff (by omega)).2
    ⟨Or.inl (by simp [linearPrime_val]), irreducible_of_degree_eq_one hdeg1⟩

/-- `X + 1` has no successor prime in `𝒞(ℚ_ℤ[X])`, so `¬(𝒞(ℚ_ℤ[X]) ⊨ A16)` (Section 5). -/
theorem not_models_ax16 : ¬(PosConeRatIntConstPoly ⊨ ax16) := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  rw [realize_ax16]
  intro h
  let p : PosConeRatIntConstPoly := linearPrime 1 zero_lt_one
  have hp : aPi2 p := linearPrime_aPi2 zero_lt_one
  obtain ⟨q, hq⟩ := h p
  have hq0 := hq 0 hp
  have hpq : aLT p q := hq0.1
  have hq_pi : aPi2 q := hq0.2.1
  have hp1 : p.val.natDegree = 1 := linearPrime_natDegree 1 zero_lt_one
  have hq_deg : 1 ≤ q.val.natDegree := by
    by_contra hlt
    have hd0 : q.val.natDegree = 0 := by omega
    have hlt' : q.val.natDegree < p.val.natDegree := by omega
    have hqp : aLT q p := (aLT_arithStructureOf _ _).2
      (polyPos_sub_of_natDegree_lt hlt' (p.nonneg.resolve_left (fun h0 ↦ by simp [h0] at hp1)))
    exact pa_lt_asymm hpq hqp
  -- Split on whether deg q ≥ 2 or deg q = 1.
  by_cases hdeg2 : 2 ≤ q.val.natDegree
  · let u : PosConeRatIntConstPoly := linearPrime 2 (by norm_num)
    have hu_pi : aPi2 u := linearPrime_aPi2 (by norm_num)
    have hpu : aLT p u := by
      simp only [aLT_arithStructureOf, lt_iff, p, u, linearPrime_val]
      have hsub : (C (2 : ℚ) * X + 1) - (C (1 : ℚ) * X + 1) = X := by
        simp only [map_one, one_mul]
        have : C (2 : ℚ) * X - X = (C (2 : ℚ) - 1) * X := by ring
        calc
          C (2 : ℚ) * X + 1 - (X + 1) = C (2 : ℚ) * X - X := by ring
          _ = (C (2 : ℚ) - 1) * X := this
          _ = X := by rw [← map_one C, ← map_sub]; norm_num
      rw [hsub, leadingCoeff_X]
      exact zero_lt_one
    have huq : aLT u q := by
      have hu1 : u.val.natDegree = 1 := linearPrime_natDegree 2 (by norm_num)
      have hqu_deg : u.val.natDegree < q.val.natDegree := by omega
      exact (aLT_arithStructureOf _ _).2 (polyPos_sub_of_natDegree_lt hqu_deg
        (q.nonneg.resolve_left (fun h0 ↦ by simp [h0] at hdeg2)))
    exact pa_not_lt_of_le ((hq u hp).2.2 ⟨hu_pi, hpu⟩) huq
  · have hdeg1 : q.val.natDegree = 1 := by omega
    have hq_pm1 : q.val.coeff 0 = 1 ∨ q.val.coeff 0 = -1 :=
      (aPi2_of_natDegree_pos_iff hq_deg).1 hq_pi |>.1
    have hq_eq : q.val = C (q.val.coeff 1) * X + C (q.val.coeff 0) :=
      eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have h1_lt_c1 : (1 : ℚ) < q.val.coeff 1 := by
      have hpq' : 0 < (q.val - (C (1 : ℚ) * X + 1)).leadingCoeff := by
        simpa only [aLT_arithStructureOf, lt_iff, p, linearPrime_val] using hpq
      have hsub : q.val - (C (1 : ℚ) * X + 1) =
          C (q.val.coeff 1 - 1) * X + C (q.val.coeff 0 - 1) := by
        conv_lhs => rw [hq_eq]
        rw [map_sub, map_sub, C.map_one]; ring
      rw [hsub] at hpq'
      by_cases hc : q.val.coeff 1 - 1 = 0
      · rw [hc, map_zero, zero_mul, zero_add, leadingCoeff_C] at hpq'
        rcases hq_pm1 with h1 | hm1 <;> linarith
      · have hlt : (C (q.val.coeff 0 - 1)).degree < (C (q.val.coeff 1 - 1) * X).degree := by
          rw [degree_C_mul_X hc]
          exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
        rw [add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X] at hpq'
        linarith
    let r : ℚ := (1 + q.val.coeff 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let u : PosConeRatIntConstPoly := linearPrime r hr_pos
    have hu_pi : aPi2 u := linearPrime_aPi2 hr_pos
    have hpu : aLT p u := by
      simp only [aLT_arithStructureOf, lt_iff, p, u, linearPrime_val]
      have hsub : (C r * X + 1) - (C (1 : ℚ) * X + 1) = C (r - 1) * X := by
        rw [map_sub]; ring
      rw [hsub, leadingCoeff_C_mul_X]
      dsimp [r]; linarith
    have huq : aLT u q := by
      simp only [aLT_arithStructureOf, lt_iff, u, linearPrime_val]
      have hsub : q.val - (C r * X + 1) = C (q.val.coeff 1 - r) * X + C (q.val.coeff 0 - 1) := by
        conv_lhs => rw [hq_eq]
        rw [map_sub, map_sub, C.map_one]; ring
      have hne : q.val.coeff 1 - r ≠ 0 := by dsimp [r]; linarith
      have hlt : (C (q.val.coeff 0 - 1)).degree < (C (q.val.coeff 1 - r) * X).degree := by
        rw [degree_C_mul_X hne]
        exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
      rw [hsub, add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X]
      dsimp [r]; linarith
    exact pa_not_lt_of_le ((hq u hp).2.2 ⟨hu_pi, hpu⟩) huq

/-- `X - 1` has no predecessor prime in `𝒞(ℚ_ℤ[X])`, so `¬(𝒞(ℚ_ℤ[X]) ⊨ A17)` (Section 5). -/
theorem not_models_ax17 : ¬(PosConeRatIntConstPoly ⊨ ax17) := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  rw [realize_ax17]
  intro h
  let p : PosConeRatIntConstPoly :=
    ⟨X - 1, ⟨-1, by simp⟩,
      Or.inr (by
        have hlt : (1 : ℚ[X]).natDegree < (X : ℚ[X]).natDegree := by simp
        exact polyPos_sub_of_natDegree_lt hlt (by simp))⟩
  have hp_deg1 : p.val.degree = 1 := by
    dsimp [p]; exact degree_X_sub_C 1
  have hp_ndeg : p.val.natDegree = 1 := natDegree_eq_of_degree_eq_some hp_deg1
  have hp_pi : aPi2 p :=
    (aPi2_of_natDegree_pos_iff (by omega)).2
      ⟨Or.inr (by simp [p]), irreducible_of_degree_eq_one hp_deg1⟩
  have h2p : aLT (aNum 2) p := by
    simp only [aLT_arithStructureOf, lt_iff, aNum_val]
    have hlt : (C ((2 : ℕ) : ℚ)).natDegree < p.val.natDegree := by
      rw [natDegree_C, hp_ndeg]; omega
    exact polyPos_sub_of_natDegree_lt hlt (p.nonneg.resolve_left (fun h0 ↦ by simp [h0] at hp_ndeg))
  obtain ⟨q, hq⟩ := h p
  have hq0 := hq 0 ⟨h2p, hp_pi⟩
  have hqp : aLT q p := hq0.1
  have hq_pi : aPi2 q := hq0.2.1
  have hq_le1 : q.val.natDegree ≤ 1 := by
    by_contra hgt
    have hlt : p.val.natDegree < q.val.natDegree := by omega
    have hpq : aLT p q := (aLT_arithStructureOf _ _).2
      (polyPos_sub_of_natDegree_lt hlt (q.nonneg.resolve_left (fun h0 ↦ by simp [h0] at hgt)))
    exact pa_lt_asymm hqp hpq
  by_cases hd0 : q.val.natDegree = 0
  · let u : PosConeRatIntConstPoly := linearPrime (1 / 2) (by norm_num)
    have hu_pi : aPi2 u := linearPrime_aPi2 (by norm_num)
    have hqu : aLT q u := by
      have hu1 : u.val.natDegree = 1 := linearPrime_natDegree (1 / 2) (by norm_num)
      exact (aLT_arithStructureOf _ _).2 (polyPos_sub_of_natDegree_lt (by omega)
        (u.nonneg.resolve_left (fun h0 ↦ by simp [h0] at hu1)))
    have hup : aLT u p := by
      simp only [aLT_arithStructureOf, lt_iff, u, p, linearPrime_val]
      have hsub : (X - 1) - (C (1 / 2 : ℚ) * X + 1) = C (1 / 2 : ℚ) * X + C (-2 : ℚ) := by
        have h12 : (C (1 / 2 : ℚ) : ℚ[X]) + C (1 / 2 : ℚ) = 1 := by rw [← map_add]; norm_num
        have hm2 : C (-2 : ℚ) = -(1 + 1 : ℚ[X]) := by
          rw [show (-2 : ℚ) = -(1 + 1) by norm_num, map_neg, map_add, map_one]
        rw [hm2]
        have hx : (X : ℚ[X]) = (C (1 / 2 : ℚ) + C (1 / 2 : ℚ)) * X := by rw [h12, one_mul]
        calc
          X - 1 - (C (1 / 2 : ℚ) * X + 1)
            = (C (1 / 2 : ℚ) + C (1 / 2 : ℚ)) * X - 1 - (C (1 / 2 : ℚ) * X + 1) := by rw [← hx]
          _ = C (1 / 2 : ℚ) * X + -(1 + 1) := by ring
      have hlt : (C (-2 : ℚ)).degree < (C (1 / 2 : ℚ) * X).degree := by
        rw [degree_C_mul_X (by norm_num)]
        exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
      rw [hsub, add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X]
      norm_num
    exact pa_not_lt_of_le ((hq u ⟨h2p, hp_pi⟩).2.2 ⟨hu_pi, hup⟩) hqu
  · have hdeg1 : q.val.natDegree = 1 := by omega
    have hq_pm1 : q.val.coeff 0 = 1 ∨ q.val.coeff 0 = -1 :=
      (aPi2_of_natDegree_pos_iff (by omega)).1 hq_pi |>.1
    have hq_eq : q.val = C (q.val.coeff 1) * X + C (q.val.coeff 0) :=
      eq_X_add_C_of_natDegree_le_one (le_of_eq hdeg1)
    have hc1_pos : 0 < q.val.coeff 1 := by
      have hlc : q.val.leadingCoeff = q.val.coeff 1 := by rw [leadingCoeff, hdeg1]
      rw [← hlc]
      exact q.nonneg.resolve_left (fun h0 ↦ by simp [h0] at hdeg1)
    have hc1_lt_1 : q.val.coeff 1 < 1 := by
      have hqp' : 0 < ((X - 1) - q.val).leadingCoeff := by
        simpa only [aLT_arithStructureOf, lt_iff, p] using hqp
      have hsub : (X - 1) - q.val = C (1 - q.val.coeff 1) * X + C (-1 - q.val.coeff 0) := by
        conv_lhs => rw [hq_eq]
        rw [map_sub, map_sub, map_neg, C.map_one]; ring
      rw [hsub] at hqp'
      by_cases hc : 1 - q.val.coeff 1 = 0
      · rw [hc, map_zero, zero_mul, zero_add, leadingCoeff_C] at hqp'
        rcases hq_pm1 with h1 | hm1 <;> linarith
      · have hlt : (C (-1 - q.val.coeff 0)).degree < (C (1 - q.val.coeff 1) * X).degree := by
          rw [degree_C_mul_X hc]
          exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
        rw [add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X] at hqp'
        linarith
    let r : ℚ := (q.val.coeff 1 + 1) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    let u : PosConeRatIntConstPoly := linearPrime r hr_pos
    have hu_pi : aPi2 u := linearPrime_aPi2 hr_pos
    have hqu : aLT q u := by
      simp only [aLT_arithStructureOf, lt_iff, u, linearPrime_val]
      have hsub : (C r * X + 1) - q.val = C (r - q.val.coeff 1) * X + C (1 - q.val.coeff 0) := by
        conv_lhs => rw [hq_eq]
        rw [map_sub, map_sub, C.map_one]; ring
      have hne : r - q.val.coeff 1 ≠ 0 := by dsimp [r]; linarith
      have hlt : (C (1 - q.val.coeff 0)).degree < (C (r - q.val.coeff 1) * X).degree := by
        rw [degree_C_mul_X hne]
        exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
      rw [hsub, add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X]
      dsimp [r]; linarith
    have hup : aLT u p := by
      simp only [aLT_arithStructureOf, lt_iff, u, p, linearPrime_val]
      have hsub : (X - 1) - (C r * X + 1) = C (1 - r) * X + C (-2 : ℚ) := by
        have hm2 : C (-2 : ℚ) = -(1 + 1 : ℚ[X]) := by
          rw [show (-2 : ℚ) = -(1 + 1) by norm_num, map_neg, map_add, map_one]
        rw [map_sub, map_one, hm2]; ring
      have hne : 1 - r ≠ 0 := by dsimp [r]; linarith
      have hlt : (C (-2 : ℚ)).degree < (C (1 - r) * X).degree := by
        rw [degree_C_mul_X hne]
        exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 zero_lt_one)
      rw [hsub, add_comm, leadingCoeff_add_of_degree_lt hlt, leadingCoeff_C_mul_X]
      dsimp [r]; linarith
    exact pa_not_lt_of_le ((hq u ⟨h2p, hp_pi⟩).2.2 ⟨hu_pi, hup⟩) hqu

/-- **Formalization Note counterexample (`A16` without inner parentheses)**:
Omitting the inner parentheses in `A16` (line 71 of `paper.md`) makes the displayed formula hold
trivially in `𝒞(ℚ_ℤ[X])` by choosing `q = 0` (contradicting the intended independence of `A16`). -/
theorem models_ax16Literal : PosConeRatIntConstPoly ⊨ ax16Literal := by
  have : PosConeRatIntConstPoly ⊨ paMinus := models_paMinus
  rw [realize_ax16Literal]
  intro p
  refine ⟨aZero, fun u _ ⟨hp0, _⟩ ↦ ?_⟩
  exact False.elim (pa_not_lt_of_le (pa_zero_le p) hp0)

end PosConeRatIntConstPoly

end Papers.arxiv_2506_08256
