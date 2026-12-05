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

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Countermodel `𝒞(ℤ[X])`, Independence of `A18`, and Theorem 6.1

This module formalizes the `𝒞(ℤ[X])` results of Sections 2, 5, and 6 of `arXiv:2506.08256`,
building on `lemma_5_1` from `Papers.arxiv_2506_08256.OsadaLemma`:

* **The model `𝒞(ℤ[X])` (`PosConeIntPoly`)**: the positive cone of `ℤ[X]` ordered by leading
  coefficient. We prove:
  - `𝒞(ℤ[X]) ⊨ PA⁻` and the Section 2 remark that `X + 1, …, X + n` contains no even or odd
    element.
  - `𝒞(ℤ[X]) ⊨ A16`, `A17`, `A19`, `A20`, `A21` (using `lemma_5_1` for `A16`–`A17`), and
    `¬(𝒞(ℤ[X]) ⊨ A18)` (witnessed by `n = X`).
  - **Section 5 independence result (`independence_ax18`)**:
    `PA⁻, A16, A17, A19, A20, A21 ⊭ A18`.
* **Theorem 6.1 (`theorem_6_1`)**: `𝒞(ℤ[X]) ⊨ GSˢ`.
* **Section 6 independence corollary (`independence_ax18_from_gsStrong`)**:
  `PA⁻, GSˢ ⊭ A18`.
* **Formalization Note witnesses**: `¬(𝒞(ℤ[X]) ⊨ ax21LiteralPrenexU)` (hoisted `∀ u` in `A21`
  fails at `p = 2, q = X + 1, u = 0`) and the consecutive prime triple `(X - 1, X, X + 1)`
  showing `S(p) < S(S(p)) - 1` fails in `𝒞(ℤ[X])` while `(S(S(p)) + 1) S(p) < S(S(p))²` still
  holds.

## Main definitions

* `Papers.arxiv_2506_08256.PosConeIntPoly`: the positive cone `𝒞(ℤ[X])`.

## Main results

* `Papers.arxiv_2506_08256.independence_ax18`:
  `¬(paMinus ∪ {ax16, ax17, ax19, ax20, ax21} ⊨ᵇ ax18)`.
* `Papers.arxiv_2506_08256.theorem_6_1`: `PosConeIntPoly ⊨ gsStrong`.
* `Papers.arxiv_2506_08256.independence_ax18_from_gsStrong`: `¬(paMinus ∪ {gsStrong} ⊨ᵇ ax18)`.
-/

public section

namespace Papers.arxiv_2506_08256

open FirstOrder FirstOrder.Language Polynomial

/-- The positive cone `𝒞(ℤ[X])` of integer polynomials ordered by leading coefficient
(Sections 2, 5, and 6 of `arXiv:2506.08256`). -/
@[ext]
structure PosConeIntPoly where
  /-- The underlying polynomial in `ℤ[X]`. -/
  val : ℤ[X]
  /-- Nonnegativity in the leading-coefficient ordering. -/
  nonneg : val = 0 ∨ 0 < val.leadingCoeff

namespace PosConeIntPoly

noncomputable instance instZero : Zero PosConeIntPoly := ⟨⟨0, Or.inl rfl⟩⟩

noncomputable instance instOne : One PosConeIntPoly := ⟨⟨1, Or.inr (by simp)⟩⟩

noncomputable instance instAdd : Add PosConeIntPoly where
  add f g :=
    { val := f.val + g.val
      nonneg := by
        rcases f.nonneg with hf0 | hfpos
        · rw [hf0, zero_add]; exact g.nonneg
        · rcases g.nonneg with hg0 | hgpos
          · rw [hg0, add_zero]; exact Or.inr hfpos
          · exact Or.inr (polyPos_add hfpos hgpos) }

noncomputable instance instMul : Mul PosConeIntPoly where
  mul f g :=
    { val := f.val * g.val
      nonneg := by
        rcases f.nonneg with hf0 | hfpos
        · rw [hf0, zero_mul]; exact Or.inl rfl
        · rcases g.nonneg with hg0 | hgpos
          · rw [hg0, mul_zero]; exact Or.inl rfl
          · exact Or.inr (polyPos_mul hfpos hgpos) }

instance instLT : LT PosConeIntPoly where
  lt f g := 0 < (g.val - f.val).leadingCoeff

instance instNonempty : Nonempty PosConeIntPoly := ⟨0⟩

@[simp] theorem zero_val : (0 : PosConeIntPoly).val = 0 := by rfl
@[simp] theorem one_val : (1 : PosConeIntPoly).val = 1 := by rfl
@[simp] theorem add_val (f g : PosConeIntPoly) : (f + g).val = f.val + g.val := by rfl
@[simp] theorem mul_val (f g : PosConeIntPoly) : (f * g).val = f.val * g.val := by rfl
@[simp] theorem lt_iff (f g : PosConeIntPoly) : f < g ↔ 0 < (g.val - f.val).leadingCoeff := by rfl

/-- Canonical `arithmeticLang.Structure` on `𝒞(ℤ[X])`. -/
noncomputable instance instArithStructure : arithmeticLang.Structure PosConeIntPoly :=
  arithStructureOf PosConeIntPoly

/-- `𝒞(ℤ[X])` is a model of `PA⁻` (Sections 2 and 5). -/
theorem models_paMinus : PosConeIntPoly ⊨ paMinus := by
  refine models_paMinus_of_axioms ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x y z
    exact PosConeIntPoly.ext (by simp only [aAdd_arithStructureOf, add_val, add_assoc])
  · intro x y
    exact PosConeIntPoly.ext (by simp only [aAdd_arithStructureOf, add_val, add_comm])
  · intro x y z
    exact PosConeIntPoly.ext (by simp only [aMul_arithStructureOf, mul_val, mul_assoc])
  · intro x y
    exact PosConeIntPoly.ext (by simp only [aMul_arithStructureOf, mul_val, mul_comm])
  · intro x y z
    exact PosConeIntPoly.ext
      (by simp only [aAdd_arithStructureOf, aMul_arithStructureOf, add_val, mul_val, mul_add])
  · intro x
    constructor
    · exact PosConeIntPoly.ext
        (by simp only [aAdd_arithStructureOf, aZero_arithStructureOf, add_val, zero_val, add_zero])
    · exact PosConeIntPoly.ext
        (by simp only [aMul_arithStructureOf, aZero_arithStructureOf, mul_val, zero_val, mul_zero])
  · intro x
    exact PosConeIntPoly.ext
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
    · exact Or.inr (Or.inl (PosConeIntPoly.ext (sub_eq_zero.1 h).symm))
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
      refine ⟨⟨y.val - x.val, Or.inr hxy⟩, fun _ ↦ ?_⟩
      apply PosConeIntPoly.ext
      simp only [aAdd_arithStructureOf, add_val]
      ring
    · exact ⟨0, fun h ↦ False.elim (hxy h)⟩
  · intro x
    simp only [aLT_arithStructureOf, aZero_arithStructureOf, aOne_arithStructureOf, lt_iff,
      zero_val, one_val, sub_zero, leadingCoeff_one, zero_lt_one, true_and]
    intro hx
    by_cases hdeg : 0 < x.val.natDegree
    · left
      have h1deg : (1 : ℤ[X]).natDegree < x.val.natDegree := by simpa using hdeg
      exact polyPos_sub_of_natDegree_lt h1deg hx
    · have hd0 : x.val.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
      have hxeq : x.val = C (x.val.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hxpos : 0 < x.val.coeff 0 := by rwa [hxeq, leadingCoeff_C] at hx
      rcases lt_or_eq_of_le (Int.add_one_le_of_lt hxpos) with hgt | heq
      · left
        have hsub : x.val - 1 = C (x.val.coeff 0 - 1) := by rw [map_sub, map_one, ← hxeq]
        rw [hsub, leadingCoeff_C]
        omega
      · right
        apply PosConeIntPoly.ext
        have hc1 : x.val.coeff 0 = 1 := by omega
        rw [hxeq, hc1, map_one, one_val]
  · intro x
    simp only [aLT_arithStructureOf, aZero_arithStructureOf, lt_iff, zero_val, sub_zero]
    rcases x.nonneg with h0 | hpos
    · exact Or.inr (PosConeIntPoly.ext h0)
    · exact Or.inl hpos

/-- Numerals in `𝒞(ℤ[X])` are constant polynomials `C (n : ℤ)`. -/
@[simp]
theorem aNum_val (n : ℕ) : (aNum (M := PosConeIntPoly) n).val = C (n : ℤ) := by
  match n with
  | 0 => simp [aNum_zero]
  | 1 => simp [aNum_one]
  | k + 2 =>
    rw [aNum_add_two, aAdd_arithStructureOf, add_val, aNum_val (k + 1), aOne_arithStructureOf,
      one_val]
    have : C ((k + 2 : ℕ) : ℤ) = C ((k + 1 : ℕ) : ℤ) + 1 := by
      rw [show (k + 2 : ℕ) = (k + 1) + 1 by rfl]
      push_cast; rw [map_add, C.map_one]
    exact this.symm

/-- **Section 2 remark**: For any `n : ℕ`, the consecutive elements `X + 1, …, X + n` in
`𝒞(ℤ[X])` contain neither an even element (`2 · m`) nor an odd element (`2 · m + 1`). -/
theorem section2_no_even_or_odd_seq (n : ℕ) :
    ∃ start : PosConeIntPoly, ∀ k < n,
      (¬∃ m : PosConeIntPoly, start + aNum k = aNum 2 * m) ∧
      (¬∃ m : PosConeIntPoly, start + aNum k = aNum 2 * m + 1) := by
  let start : PosConeIntPoly :=
    ⟨X + 1, Or.inr (by
      have h1 : (1 : ℤ[X]).degree < (X : ℤ[X]).degree := by simp
      rw [add_comm, leadingCoeff_add_of_degree_lt h1, leadingCoeff_X]
      exact zero_lt_one)⟩
  refine ⟨start, fun k _ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    have h1 := congrArg (fun f : PosConeIntPoly ↦ f.val.coeff 1) hm
    simp only [add_val, mul_val, aNum_val, start, coeff_add, coeff_X, coeff_one, coeff_C,
      coeff_C_mul, Nat.cast_ofNat, one_ne_zero, ↓reduceIte] at h1
    omega
  · rintro ⟨m, hm⟩
    have h1 := congrArg (fun f : PosConeIntPoly ↦ f.val.coeff 1) hm
    simp only [add_val, mul_val, aNum_val, one_val, start, coeff_add, coeff_X, coeff_one, coeff_C,
      coeff_C_mul, Nat.cast_ofNat, one_ne_zero, ↓reduceIte] at h1
    omega

/-- Exact characterization of `π₂`-primes in `𝒞(ℤ[X])`: an element `f ∈ 𝒞(ℤ[X])` satisfies
`π₂(f)` iff `f.val` is irreducible in `ℤ[X]`. -/
theorem aPi2_iff_irreducible {f : PosConeIntPoly} : aPi2 f ↔ Irreducible f.val := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  constructor
  · intro hpi
    have hpi1 : aPi1 f := pa_pi1_of_pi2 hpi
    have h1f : aLT (aOne : PosConeIntPoly) f := pa_one_lt_of_pi2 hpi
    have hf0 : f.val ≠ 0 := by
      intro h0
      have h : f = aZero := PosConeIntPoly.ext (by rw [h0, aZero_arithStructureOf, zero_val])
      rw [h] at h1f
      exact pa_lt_asymm pa_zero_lt_one h1f
    have hf_pos : 0 < f.val.leadingCoeff := f.nonneg.resolve_left hf0
    refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
    · have hdeg0 : f.val.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hfeq : f.val = C (f.val.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0_u : IsUnit (f.val.coeff 0) := isUnit_C.1 (hfeq ▸ hu)
      have hc0_pos : 0 < f.val.coeff 0 := by rwa [hfeq, leadingCoeff_C] at hf_pos
      rcases Int.isUnit_iff.1 hc0_u with h1 | hm1
      · have hfeq1 : f = aOne :=
          PosConeIntPoly.ext (by rw [hfeq, h1, map_one, aOne_arithStructureOf, one_val])
        exact pa_ne_of_lt h1f hfeq1.symm
      · omega
    · have hg0 : g ≠ 0 := fun h0 ↦ hf0 (by rw [hgh, h0, zero_mul])
      have hh0 : h ≠ 0 := fun h0 ↦ hf0 (by rw [hgh, h0, mul_zero])
      have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
      rcases lt_or_gt_of_ne hglc with hgneg | hgpos
      · have hg'_pos : 0 < (-g).leadingCoeff := polyPos_neg_of_neg hgneg
        have hh'_pos : 0 < (-h).leadingCoeff := by
          have hmul : (-g).leadingCoeff * (-h).leadingCoeff = f.val.leadingCoeff := by
            rw [← leadingCoeff_mul, neg_mul_neg, ← hgh]
          nlinarith
        let a : PosConeIntPoly := ⟨-g, Or.inr hg'_pos⟩
        let b : PosConeIntPoly := ⟨-h, Or.inr hh'_pos⟩
        have hfab : f = aMul a b :=
          PosConeIntPoly.ext (by simp [a, b, hgh, aMul_arithStructureOf])
        rcases (aPi1_iff.1 hpi1 a b).2 hfab with ha1 | hb1
        · left
          have hgeq : g = -1 := by
            have := congrArg PosConeIntPoly.val ha1
            simp only [a, aOne_arithStructureOf, one_val] at this
            exact neg_eq_iff_eq_neg.1 this
          rw [hgeq]; exact isUnit_one.neg
        · right
          have hheq : h = -1 := by
            have := congrArg PosConeIntPoly.val hb1
            simp only [b, aOne_arithStructureOf, one_val] at this
            exact neg_eq_iff_eq_neg.1 this
          rw [hheq]; exact isUnit_one.neg
      · have hhpos : 0 < h.leadingCoeff := by
          have hmul : g.leadingCoeff * h.leadingCoeff = f.val.leadingCoeff := by
            rw [← leadingCoeff_mul, ← hgh]
          nlinarith
        let a : PosConeIntPoly := ⟨g, Or.inr hgpos⟩
        let b : PosConeIntPoly := ⟨h, Or.inr hhpos⟩
        have hfab : f = aMul a b :=
          PosConeIntPoly.ext (by simpa only [aMul_arithStructureOf, mul_val] using hgh)
        rcases (aPi1_iff.1 hpi1 a b).2 hfab with ha1 | hb1
        · left
          have hgeq : g = 1 := by
            simpa only [a, aOne_arithStructureOf, one_val] using congrArg PosConeIntPoly.val ha1
          rw [hgeq]; exact isUnit_one
        · right
          have hheq : h = 1 := by
            simpa only [b, aOne_arithStructureOf, one_val] using congrArg PosConeIntPoly.val hb1
          rw [hheq]; exact isUnit_one
  · intro hirr
    have hf0 : f.val ≠ 0 := hirr.ne_zero
    have hf_pos : 0 < f.val.leadingCoeff := f.nonneg.resolve_left hf0
    have hf_ne1 : f ≠ aOne := by
      intro h1
      have hv : f.val = 1 := by
        simpa only [aOne_arithStructureOf, one_val] using congrArg PosConeIntPoly.val h1
      exact hirr.not_isUnit (hv ▸ isUnit_one)
    have h1f : aLT (aOne : PosConeIntPoly) f := by
      have hfpos_lt : aLT aZero f := by
        simp only [aLT_arithStructureOf, aZero_arithStructureOf, lt_iff, zero_val, sub_zero]
        exact hf_pos
      exact (aLE_iff.1 (pa_one_le_of_pos hfpos_lt)).resolve_right hf_ne1.symm
    have hprime : Prime f.val := UniqueFactorizationMonoid.irreducible_iff_prime.1 hirr
    rw [aPi2_iff]
    intro a b c
    by_cases heq : aMul f c = aMul a b
    · have hval : f.val * c.val = a.val * b.val := by
        simpa only [aMul_arithStructureOf, mul_val] using congrArg PosConeIntPoly.val heq
      have hdvd : f.val ∣ a.val * b.val := ⟨c.val, hval.symm⟩
      have hmk : ∀ (u : PosConeIntPoly) (d : ℤ[X]), u.val = f.val * d →
          ∃ d' : PosConeIntPoly, aMul f d' = u := by
        intro u d hud
        have hd_nn : d = 0 ∨ 0 < d.leadingCoeff := by
          by_cases hd0 : d = 0
          · exact Or.inl hd0
          · right
            have hu0 : u.val ≠ 0 := by rw [hud]; exact mul_ne_zero hf0 hd0
            have hupos : 0 < u.val.leadingCoeff := u.nonneg.resolve_left hu0
            rw [hud, leadingCoeff_mul] at hupos
            nlinarith
        exact ⟨⟨d, hd_nn⟩,
          PosConeIntPoly.ext (by simpa only [aMul_arithStructureOf, mul_val] using hud.symm)⟩
      rcases hprime.dvd_or_dvd hdvd with ⟨d, hda⟩ | ⟨d, hdb⟩
      · obtain ⟨d', hd'⟩ := hmk a d hda
        exact ⟨d', h1f, fun _ ↦ Or.inl hd'⟩
      · obtain ⟨d', hd'⟩ := hmk b d hdb
        exact ⟨d', h1f, fun _ ↦ Or.inr hd'⟩
    · exact ⟨0, h1f, fun h ↦ False.elim (heq h)⟩

/-- Helper: adding a constant `C c` to a polynomial of degree `≥ 1` preserves degree and
leading coefficient. -/
private theorem add_C_deg_lc {f : ℤ[X]} (hdeg : 1 ≤ f.natDegree) (c : ℤ) :
    (f + C c).natDegree = f.natDegree ∧ (f + C c).leadingCoeff = f.leadingCoeff := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hlt : (C c).degree < f.degree := by
    rw [degree_eq_natDegree hf0]
    exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.2 (show 0 < f.natDegree by omega))
  refine ⟨?_, ?_⟩
  · have hd := degree_add_eq_left_of_degree_lt hlt
    rw [degree_eq_natDegree hf0] at hd
    exact natDegree_eq_of_degree_eq_some hd
  · exact leadingCoeff_add_of_degree_lt' hlt

/-- Helper: if `f` has degree `≥ 1` and `g ≤ u ≤ h` where `g.val = f.val + C c₁` and
`h.val = f.val + C c₂`, then `u.val = f.val + C c` for some `c ∈ [c₁, c₂]`. -/
private theorem eq_add_C_of_between_const_shifts {f u : PosConeIntPoly} {c₁ c₂ : ℤ}
    (h1 : 0 < (u.val - (f.val + C c₁)).leadingCoeff ∨ u.val = f.val + C c₁)
    (h2 : 0 < ((f.val + C c₂) - u.val).leadingCoeff ∨ u.val = f.val + C c₂) :
    ∃ c : ℤ, c₁ ≤ c ∧ c ≤ c₂ ∧ u.val = f.val + C c := by
  have hdiff_deg : (u.val - f.val).natDegree = 0 := by
    by_contra hne0
    have hpos_deg : 1 ≤ (u.val - f.val).natDegree := by omega
    have hne : u.val - f.val ≠ 0 := fun h ↦ by simp [h] at hpos_deg
    have hlc_ne : (u.val - f.val).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hne
    rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
    · rcases h1 with h1pos | h1eq
      · have heq : u.val - (f.val + C c₁) = (u.val - f.val) + C (-c₁) := by rw [map_neg]; ring
        rw [heq, (add_C_deg_lc hpos_deg (-c₁)).2] at h1pos
        linarith
      · have : u.val - f.val = C c₁ := by rw [h1eq]; ring
        rw [this, natDegree_C] at hpos_deg; omega
    · rcases h2 with h2pos | h2eq
      · have heq : f.val + C c₂ - u.val = -(u.val - f.val) + C c₂ := by ring
        have hnd : (-(u.val - f.val)).natDegree = (u.val - f.val).natDegree := natDegree_neg _
        rw [heq, (add_C_deg_lc (by omega) c₂).2, leadingCoeff_neg] at h2pos
        linarith
      · have : u.val - f.val = C c₂ := by rw [h2eq]; ring
        rw [this, natDegree_C] at hpos_deg; omega
  let c : ℤ := (u.val - f.val).coeff 0
  have hueq : u.val = f.val + C c := eq_add_of_sub_eq' (eq_C_of_natDegree_eq_zero hdiff_deg)
  refine ⟨c, ?_, ?_, hueq⟩
  · rcases h1 with h1pos | h1eq
    · have heq : u.val - (f.val + C c₁) = C (c - c₁) := by rw [hueq, map_sub]; ring
      rw [heq, leadingCoeff_C] at h1pos; omega
    · have heq : C c = C c₁ := add_left_cancel (hueq.symm.trans h1eq)
      have := C_injective heq; omega
  · rcases h2 with h2pos | h2eq
    · have heq : f.val + C c₂ - u.val = C (c₂ - c) := by rw [hueq, map_sub]; ring
      rw [heq, leadingCoeff_C] at h2pos; omega
    · have heq : C c = C c₂ := add_left_cancel (hueq.symm.trans h2eq)
      have := C_injective heq; omega

/-- Every nonstandard prime `f` in `𝒞(ℤ[X])` has a successor prime of the form `f + C c` (`c > 0`)
and a predecessor prime of the form `f - C c` (`c > 0`) (Section 5, via Lemma 5.1). -/
theorem exists_const_shift_succ_and_pred {f : PosConeIntPoly} (hf : aPi2 f)
    (hdeg : 1 ≤ f.val.natDegree) :
    (∃ c : ℤ, 0 < c ∧
      ∃ q : PosConeIntPoly, q.val = f.val + C c ∧ aConsecPrime f q) ∧
    (∃ c : ℤ, 0 < c ∧
      ∃ q : PosConeIntPoly, q.val = f.val - C c ∧ aConsecPrime q f) := by
  classical
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  have hf_ne0 : f.val ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hf_pos : 0 < f.val.leadingCoeff := f.nonneg.resolve_left hf_ne0
  let B : ℕ := (∑ i ∈ Finset.range (f.val.natDegree + 1), |f.val.coeff i|).toNat + 1
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (B + 1)
  have hsum_lt : (∑ i ∈ Finset.range (f.val.natDegree + 1), |f.val.coeff i|) < (p : ℤ) := by
    dsimp [B] at hp_ge
    have hnn : 0 ≤ ∑ i ∈ Finset.range (f.val.natDegree + 1), |f.val.coeff i| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    omega
  have hc0_abs_lt : |f.val.coeff 0| < (p : ℤ) := by
    have hle : |f.val.coeff 0| ≤ ∑ i ∈ Finset.range (f.val.natDegree + 1), |f.val.coeff i| :=
      Finset.single_le_sum (f := fun i ↦ |f.val.coeff i|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    omega
  have hhi_sum_lt : (∑ i ∈ Finset.Icc 1 f.val.natDegree, |f.val.coeff i|) < (p : ℤ) := by
    have hsub : Finset.Icc 1 f.val.natDegree ⊆ Finset.range (f.val.natDegree + 1) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact Finset.mem_range.2 (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ |f.val.coeff i|) hsub
      (fun _ _ _ ↦ abs_nonneg _)
    omega
  -- Construct irreducible upper shift h_val = f - a₀ + p and lower shift g_val = f - a₀ - p.
  let shiftPoly (c : ℤ) : ℤ[X] := f.val + C c
  have hshift_irr : ∀ s : ℤ, (s = (p : ℤ) ∨ s = -(p : ℤ)) →
      Irreducible (shiftPoly (s - f.val.coeff 0)) := by
    intro s hs
    have hdl := add_C_deg_lc hdeg (s - f.val.coeff 0)
    refine lemma_5_1 hp_prime ?_ ?_
    · simp only [shiftPoly, coeff_add, coeff_C_zero]
      rcases hs with rfl | rfl <;> [left; right] <;> ring
    · rw [hdl.1]
      have hcongr : ∑ i ∈ Finset.Icc 1 f.val.natDegree, |(shiftPoly (s - f.val.coeff 0)).coeff i| =
          ∑ i ∈ Finset.Icc 1 f.val.natDegree, |f.val.coeff i| := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        simp only [shiftPoly, coeff_add, coeff_C, show i ≠ 0 by omega, ↓reduceIte, add_zero]
      rwa [hcongr]
  have hshift_pos : ∀ c : ℤ, 0 < (shiftPoly c).leadingCoeff := fun c ↦ by
    rw [(add_C_deg_lc hdeg c).2]; exact hf_pos
  have hc_hi_pos : 0 < (p : ℤ) - f.val.coeff 0 := by linarith [(abs_lt.1 hc0_abs_lt).2]
  have hc_lo_neg : -(p : ℤ) - f.val.coeff 0 < 0 := by linarith [(abs_lt.1 hc0_abs_lt).1]
  constructor
  · -- Existence of successor prime: minimum c ∈ (0, p - a₀] with shiftPoly c irreducible.
    let S : Finset ℤ :=
      (Finset.Ioc 0 ((p : ℤ) - f.val.coeff 0)).filter (fun c ↦ Irreducible (shiftPoly c))
    have hS : S.Nonempty := ⟨(p : ℤ) - f.val.coeff 0,
      Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hc_hi_pos, le_rfl⟩, hshift_irr _ (Or.inl rfl)⟩⟩
    let c₀ : ℤ := S.min' hS
    have hc₀_mem := Finset.mem_filter.1 (Finset.min'_mem S hS)
    have hc₀_pos : 0 < c₀ := (Finset.mem_Ioc.1 hc₀_mem.1).1
    have hc₀_le : c₀ ≤ (p : ℤ) - f.val.coeff 0 := (Finset.mem_Ioc.1 hc₀_mem.1).2
    let q : PosConeIntPoly := ⟨shiftPoly c₀, Or.inr (hshift_pos c₀)⟩
    refine ⟨c₀, hc₀_pos, q, rfl, aConsecPrime.mk hf (aPi2_iff_irreducible.2 hc₀_mem.2) ?_ ?_⟩
    · simp only [aLT_arithStructureOf, lt_iff, q, shiftPoly, add_sub_cancel_left, leadingCoeff_C]
      exact hc₀_pos
    · intro u hfu hu
      apply pa_le_of_not_lt
      intro huq
      have hfu' : 0 < (u.val - (f.val + C 0)).leadingCoeff := by
        simpa only [aLT_arithStructureOf, lt_iff, map_zero, add_zero] using hfu
      have huq' : 0 < (f.val + C c₀ - u.val).leadingCoeff :=
        (lt_iff _ _).1 ((aLT_arithStructureOf _ _).1 huq)
      obtain ⟨c, hc0_le_c, hc_le_c0, hueq⟩ :=
        eq_add_C_of_between_const_shifts (Or.inl hfu') (Or.inl huq')
      have hc_pos : 0 < c := by
        by_contra hle0
        have hc0 : c = 0 := by omega
        rw [hc0, map_zero, add_zero] at hueq
        exact pa_ne_of_lt hfu (PosConeIntPoly.ext hueq).symm
      have hc_lt : c < c₀ := by
        by_contra hge
        have heq : c = c₀ := by omega
        rw [heq] at hueq
        exact pa_ne_of_lt huq (PosConeIntPoly.ext hueq)
      have hc_in : c ∈ S := Finset.mem_filter.2
        ⟨Finset.mem_Ioc.2 ⟨hc_pos, le_trans hc_le_c0 hc₀_le⟩,
          by dsimp [shiftPoly]; rw [← hueq]; exact aPi2_iff_irreducible.1 hu⟩
      exact not_lt_of_ge (Finset.min'_le S c hc_in) hc_lt
  · -- Existence of predecessor prime: maximum c ∈ [-p - a₀, 0) with shiftPoly c irreducible.
    let S : Finset ℤ :=
      (Finset.Ico (-(p : ℤ) - f.val.coeff 0) 0).filter (fun c ↦ Irreducible (shiftPoly c))
    have hS : S.Nonempty := ⟨-(p : ℤ) - f.val.coeff 0,
      Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, hc_lo_neg⟩, hshift_irr _ (Or.inr rfl)⟩⟩
    let c₀ : ℤ := S.max' hS
    have hc₀_mem := Finset.mem_filter.1 (Finset.max'_mem S hS)
    have hc₀_ge : -(p : ℤ) - f.val.coeff 0 ≤ c₀ := (Finset.mem_Ico.1 hc₀_mem.1).1
    have hc₀_neg : c₀ < 0 := (Finset.mem_Ico.1 hc₀_mem.1).2
    let q : PosConeIntPoly := ⟨shiftPoly c₀, Or.inr (hshift_pos c₀)⟩
    refine ⟨-c₀, neg_pos.2 hc₀_neg, q, by simp [q, shiftPoly, sub_eq_add_neg],
      aConsecPrime.mk (aPi2_iff_irreducible.2 hc₀_mem.2) hf ?_ ?_⟩
    · simp only [aLT_arithStructureOf, lt_iff, q, shiftPoly]
      have hsub : f.val - (f.val + C c₀) = C (-c₀) := by rw [map_neg]; ring
      rw [hsub, leadingCoeff_C]
      omega
    · intro u hqu hu
      apply pa_le_of_not_lt
      intro huf
      have hqu0 : 0 < (u.val - q.val).leadingCoeff :=
        (lt_iff q u).1 ((aLT_arithStructureOf q u).1 hqu)
      have hqu' : 0 < (u.val - (f.val + C c₀)).leadingCoeff := hqu0
      have huf' : 0 < (f.val + C 0 - u.val).leadingCoeff := by
        simpa only [aLT_arithStructureOf, lt_iff, map_zero, add_zero] using huf
      obtain ⟨c, hc_ge, hc_le0, hueq⟩ :=
        eq_add_C_of_between_const_shifts (Or.inl hqu') (Or.inl huf')
      have hc_neg : c < 0 := by
        by_contra hge0
        have hc0 : c = 0 := by omega
        rw [hc0, map_zero, add_zero] at hueq
        exact pa_ne_of_lt huf (PosConeIntPoly.ext hueq)
      have hc_gt : c₀ < c := by
        by_contra hle
        have heq : c = c₀ := by omega
        rw [heq] at hueq
        exact pa_ne_of_lt hqu (PosConeIntPoly.ext hueq).symm
      have hc_in : c ∈ S := Finset.mem_filter.2
        ⟨Finset.mem_Ico.2 ⟨le_trans hc₀_ge hc_ge, hc_neg⟩,
          by dsimp [shiftPoly]; rw [← hueq]; exact aPi2_iff_irreducible.1 hu⟩
      exact not_lt_of_ge (Finset.le_max' S c hc_in) hc_gt

/-- Helper: every element of `𝒞(ℤ[X])` with `natDegree = 0` is a standard numeral `aNum k`. -/
private theorem exists_aNum_of_natDegree_eq_zero {f : PosConeIntPoly} (hdeg : f.val.natDegree = 0) :
    ∃ k : ℕ, f = aNum k := by
  have hfeq : f.val = C (f.val.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  have hnn : 0 ≤ f.val.coeff 0 := by
    rcases f.nonneg with h0 | hpos
    · simp [h0]
    · rw [hfeq, leadingCoeff_C] at hpos; exact hpos.le
  refine ⟨(f.val.coeff 0).toNat, PosConeIntPoly.ext ?_⟩
  conv_lhs => rw [hfeq]
  rw [aNum_val]
  congr 1
  exact (Int.toNat_of_nonneg hnn).symm

/-- Standard primes `p : ℕ` satisfy `π₂(p̄)` in `𝒞(ℤ[X])`. -/
theorem aPi2_aNum_iff {k : ℕ} : aPi2 (aNum (M := PosConeIntPoly) k) ↔ Nat.Prime k := by
  rw [aPi2_iff_irreducible, aNum_val]
  constructor
  · intro hirr
    have : PosConeIntPoly ⊨ paMinus := models_paMinus
    by_contra hnp
    exact pa_not_pi2_aNum_of_not_prime hnp (aPi2_iff_irreducible.2 (by rwa [aNum_val]))
  · intro hk
    exact lemma_5_1 (f := C (k : ℤ)) hk (Or.inl (by simp)) (by simp [hk.pos])

/-- `𝒞(ℤ[X])` satisfies Axiom `A16` (Section 5). -/
theorem models_ax16 : PosConeIntPoly ⊨ ax16 := by
  classical
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_ax16]
  intro f
  by_cases hf : aPi2 f
  · by_cases hdeg : 1 ≤ f.val.natDegree
    · obtain ⟨⟨_, _, q, _, hfq⟩, _⟩ := exists_const_shift_succ_and_pred hf hdeg
      exact ⟨q, fun u _ ↦ ⟨hfq.lt, hfq.right_pi2, fun ⟨hu, hfu⟩ ↦ hfq.le_of_lt_pi2 hfu hu⟩⟩
    · obtain ⟨k, rfl⟩ := exists_aNum_of_natDegree_eq_zero (f := f) (by omega)
      obtain ⟨q, hq⟩ := realize_ax16.1 nat_models_ax16 k
      have hkP : Nat.Prime k := aPi2_aNum_iff.1 hf
      have hq_spec := hq 0 (nat_aPi2_iff.2 hkP)
      have hqP : Nat.Prime q := nat_aPi2_iff.1 hq_spec.2.1
      refine ⟨aNum q, fun u _ ↦ ⟨pa_aNum_strictMono ((aLT_arithStructureOf _ _).1 hq_spec.1),
        aPi2_aNum_iff.2 hqP, fun ⟨hu, hku⟩ ↦ ?_⟩⟩
      apply pa_le_of_not_lt
      intro huq
      obtain ⟨j, hjq, rfl⟩ := pa_lt_aNum_iff.1 huq
      have hkj : k < j := pa_aNum_lt_iff.1 hku
      have hqj : q ≤ j := nat_aLE_iff.1 ((hq j (nat_aPi2_iff.2 hkP)).2.2
        ⟨nat_aPi2_iff.2 (aPi2_aNum_iff.1 hu), (aLT_arithStructureOf _ _).2 hkj⟩)
      omega
  · exact ⟨0, fun _ hf' ↦ False.elim (hf hf')⟩

/-- `𝒞(ℤ[X])` satisfies Axiom `A17` (Section 5). -/
theorem models_ax17 : PosConeIntPoly ⊨ ax17 := by
  classical
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_ax17]
  intro f
  by_cases hf : aLT (aNum 2) f ∧ aPi2 f
  · by_cases hdeg : 1 ≤ f.val.natDegree
    · obtain ⟨_, ⟨_, _, q, _, hqf⟩⟩ := exists_const_shift_succ_and_pred hf.2 hdeg
      refine ⟨q, fun u _ ↦ ⟨hqf.lt, hqf.left_pi2, fun ⟨hu, huf⟩ ↦ ?_⟩⟩
      exact pa_le_of_consecPrime_of_lt hqf hu huf
    · obtain ⟨k, rfl⟩ := exists_aNum_of_natDegree_eq_zero (f := f) (by omega)
      obtain ⟨q, hq⟩ := realize_ax17.1 nat_models_ax17 k
      have hk2 : 2 < k := pa_aNum_lt_iff.1 hf.1
      have hk2' : aLT (M := ℕ) (aNum 2) k := by
        simpa only [aLT_arithStructureOf, nat_aNum] using hk2
      have hkP : Nat.Prime k := aPi2_aNum_iff.1 hf.2
      have hq_spec := hq 0 ⟨hk2', nat_aPi2_iff.2 hkP⟩
      have hqP : Nat.Prime q := nat_aPi2_iff.1 hq_spec.2.1
      refine ⟨aNum q, fun u _ ↦ ⟨pa_aNum_strictMono ((aLT_arithStructureOf _ _).1 hq_spec.1),
        aPi2_aNum_iff.2 hqP, fun ⟨hu, huk⟩ ↦ ?_⟩⟩
      obtain ⟨j, hjk, rfl⟩ := pa_lt_aNum_iff.1 huk
      have hjq : j ≤ q := nat_aLE_iff.1 ((hq j ⟨hk2', nat_aPi2_iff.2 hkP⟩).2.2
        ⟨nat_aPi2_iff.2 (aPi2_aNum_iff.1 hu), (aLT_arithStructureOf _ _).2 hjk⟩)
      exact pa_aNum_le_iff.2 hjq
  · exact ⟨0, fun _ hf' ↦ False.elim (hf hf')⟩

/-- Consecutive primes in `𝒞(ℤ[X])` with the upper prime nonstandard differ by a positive
integer constant, hence share degree and leading coefficient. -/
theorem consecPrime_nonstandard_shift {a b : PosConeIntPoly} (hab : aConsecPrime a b)
    (hbdeg : 1 ≤ b.val.natDegree) :
    ∃ c : ℤ, 0 < c ∧ b.val = a.val + C c ∧
      a.val.natDegree = b.val.natDegree ∧ a.val.leadingCoeff = b.val.leadingCoeff := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  obtain ⟨_, ⟨c, hcpos, q, hqval, hqb⟩⟩ := exists_const_shift_succ_and_pred hab.right_pi2 hbdeg
  have haq : a = q := by
    apply pa_le_antisymm
    · exact pa_le_of_consecPrime_of_lt hqb hab.left_pi2 hab.lt
    · exact pa_le_of_consecPrime_of_lt hab hqb.left_pi2 hqb.lt
  rw [haq]
  have hb_eq : b.val = q.val + C c := by rw [hqval]; ring
  have hqdeg : 1 ≤ q.val.natDegree := by
    have hdl := add_C_deg_lc hbdeg (-c)
    have hq_eq : q.val = b.val + C (-c) := by rw [hqval, map_neg]; ring
    rw [hq_eq, hdl.1]; exact hbdeg
  have hdl := add_C_deg_lc hqdeg c
  exact ⟨c, hcpos, hb_eq, (hb_eq ▸ hdl.1).symm, (hb_eq ▸ hdl.2).symm⟩

/-- `𝒞(ℤ[X])` satisfies Axiom `A19` (Section 5). -/
theorem models_ax19 : PosConeIntPoly ⊨ ax19 := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_ax19]
  intro r p q ⟨hq17, hrp, hpq⟩
  by_cases hqdeg : 1 ≤ q.val.natDegree
  · obtain ⟨_, _, _, hpq_deg, hpq_lc⟩ := consecPrime_nonstandard_shift hpq hqdeg
    have hpdeg : 1 ≤ p.val.natDegree := by omega
    obtain ⟨_, _, _, hrp_deg, hrp_lc⟩ := consecPrime_nonstandard_shift hrp hpdeg
    have hq0 : q.val ≠ 0 := fun h ↦ by simp [h] at hqdeg
    have hp0 : p.val ≠ 0 := fun h ↦ by simp [h] at hpdeg
    have hr0 : r.val ≠ 0 := fun h ↦ by
      have : r.val.natDegree = p.val.natDegree := hrp_deg
      simp [h] at this; omega
    have hq_pos : 0 < q.val.leadingCoeff := q.nonneg.resolve_left hq0
    have h2_ne0 : (C (2 : ℤ) : ℤ[X]) ≠ 0 := by simp
    have hdeg_lhs : (q.val * q.val).natDegree = 2 * q.val.natDegree := by
      rw [natDegree_mul hq0 hq0]; omega
    have hdeg_rhs : ((C (2 : ℤ) * p.val) * r.val).natDegree = 2 * q.val.natDegree := by
      rw [natDegree_mul (mul_ne_zero h2_ne0 hp0) hr0, natDegree_C_mul (by decide : (2 : ℤ) ≠ 0)]
      omega
    have hlc_lhs : (q.val * q.val).leadingCoeff = q.val.leadingCoeff ^ 2 := by
      rw [leadingCoeff_mul, sq]
    have hlc_rhs : ((C (2 : ℤ) * p.val) * r.val).leadingCoeff = 2 * q.val.leadingCoeff ^ 2 := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hpq_lc, hrp_lc, hpq_lc]
      ring
    simp only [aLT_arithStructureOf, aMul_arithStructureOf, aNum_val, mul_val, lt_iff,
      Nat.cast_ofNat]
    exact polyPos_sub_of_natDegree_eq (by omega) (by rw [hlc_lhs, hlc_rhs]; nlinarith)
  · obtain ⟨qn, rfl⟩ := exists_aNum_of_natDegree_eq_zero (f := q) (by omega)
    obtain ⟨pn, hpn_lt, rfl⟩ := pa_lt_aNum_iff.1 hpq.lt
    obtain ⟨rn, hrn_lt, rfl⟩ := pa_lt_aNum_iff.1 hrp.lt
    have hq17_n : 17 < qn := pa_aNum_lt_iff.1 hq17
    have hr_prime : Nat.Prime rn := aPi2_aNum_iff.1 hrp.left_pi2
    have hp_prime : Nat.Prime pn := aPi2_aNum_iff.1 hrp.right_pi2
    have hq_prime : Nat.Prime qn := aPi2_aNum_iff.1 hpq.right_pi2
    have hmid1 : ∀ u, rn < u → Nat.Prime u → pn ≤ u := fun u hu hup ↦
      pa_aNum_le_iff.1 (hrp.le_of_lt_pi2 (pa_aNum_strictMono hu) (aPi2_aNum_iff.2 hup))
    have hmid2 : ∀ u, pn < u → Nat.Prime u → qn ≤ u := fun u hu hup ↦
      pa_aNum_le_iff.1 (hpq.le_of_lt_pi2 (pa_aNum_strictMono hu) (aPi2_aNum_iff.2 hup))
    have hlt := nat_ax19 hq17_n hr_prime hp_prime hq_prime hrn_lt hpn_lt hmid1 hmid2
    rw [← pa_aNum_mul, ← pa_aNum_mul, ← pa_aNum_mul]
    exact pa_aNum_strictMono hlt

/-- `𝒞(ℤ[X])` satisfies Axiom `A20` (Section 5). -/
theorem models_ax20 : PosConeIntPoly ⊨ ax20 := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_ax20]
  intro f
  by_cases h1f : aLT (aOne : PosConeIntPoly) f
  · have hf0 : f.val ≠ 0 := by
      intro h0
      have hfz : f = aZero := PosConeIntPoly.ext (by rw [h0, aZero_arithStructureOf, zero_val])
      rw [hfz] at h1f
      exact pa_lt_asymm pa_zero_lt_one h1f
    have hf_pos : 0 < f.val.leadingCoeff := f.nonneg.resolve_left hf0
    have hnu : ¬IsUnit f.val := by
      intro hu
      have hd0 : f.val.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      have hfeq : f.val = C (f.val.coeff 0) := eq_C_of_natDegree_eq_zero hd0
      have hc0_u : IsUnit (f.val.coeff 0) := isUnit_C.1 (hfeq ▸ hu)
      have hc0_pos : 0 < f.val.coeff 0 := by rwa [hfeq, leadingCoeff_C] at hf_pos
      rcases Int.isUnit_iff.1 hc0_u with h1 | hm1
      · exact pa_ne_of_lt h1f
          (PosConeIntPoly.ext (by rw [hfeq, h1, map_one, aOne_arithStructureOf, one_val])).symm
      · omega
    obtain ⟨g, hgirr, ⟨h, hgh⟩⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
    have hg0 : g ≠ 0 := hgirr.ne_zero
    have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hg0
    rcases lt_or_gt_of_ne hglc with hgneg | hgpos
    · have hg'_pos : 0 < (-g).leadingCoeff := polyPos_neg_of_neg hgneg
      have hh'_pos : 0 < (-h).leadingCoeff := by
        have hmul : (-g).leadingCoeff * (-h).leadingCoeff = f.val.leadingCoeff := by
          rw [← leadingCoeff_mul, neg_mul_neg, ← hgh]
        nlinarith
      refine ⟨⟨-g, Or.inr hg'_pos⟩, fun _ ↦
        ⟨aPi2_iff_irreducible.2 (Associated.irreducible ⟨-1, by simp⟩ hgirr),
          aDvd_iff.2 ⟨⟨-h, Or.inr hh'_pos⟩,
            PosConeIntPoly.ext (by simp [aMul_arithStructureOf, hgh])⟩⟩⟩
    · have hhpos : 0 < h.leadingCoeff := by
        have hmul : g.leadingCoeff * h.leadingCoeff = f.val.leadingCoeff := by
          rw [← leadingCoeff_mul, ← hgh]
        nlinarith
      refine ⟨⟨g, Or.inr hgpos⟩, fun _ ↦
        ⟨aPi2_iff_irreducible.2 hgirr,
          aDvd_iff.2 ⟨⟨h, Or.inr hhpos⟩,
            PosConeIntPoly.ext (by simpa only [aMul_arithStructureOf, mul_val] using hgh.symm)⟩⟩⟩
  · exact ⟨0, fun h ↦ False.elim (h1f h)⟩

/-- `𝒞(ℤ[X])` satisfies Axiom `A21` (Sections 5 and 6). -/
theorem models_ax21 : PosConeIntPoly ⊨ ax21 := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_ax21]
  intro p q
  by_cases hcp : aConsecPrime p q
  · by_cases hqdeg : 1 ≤ q.val.natDegree
    · obtain ⟨c, hcpos, hqval, hpq_deg, _⟩ := consecPrime_nonstandard_shift hcp hqdeg
      have hpdeg : 1 ≤ p.val.natDegree := by omega
      have hp_pos : 0 < p.val.leadingCoeff := p.nonneg.resolve_left (fun h ↦ by simp [h] at hpdeg)
      let k : PosConeIntPoly :=
        ⟨p.val + C (2 * c), Or.inr (by rw [(add_C_deg_lc hpdeg _).2]; exact hp_pos)⟩
      refine ⟨k, fun _ ↦ ⟨?_, ?_⟩⟩
      · simp only [aLT_arithStructureOf, aMul_arithStructureOf, mul_val, lt_iff, k]
        have hsub : q.val * q.val - (p.val + C (2 * c)) * p.val = C (c * c) := by
          rw [hqval, map_mul, map_ofNat, map_mul]
          ring
        rw [hsub, leadingCoeff_C]
        nlinarith
      · simp only [aLT_arithStructureOf, aMul_arithStructureOf, aAdd_arithStructureOf,
          aOne_arithStructureOf, mul_val, add_val, one_val, lt_iff, k]
        have hsub : (p.val + C (2 * c) + 1) * p.val - q.val * q.val = p.val - C (c * c) := by
          rw [hqval, map_mul, map_ofNat, map_mul]
          ring
        rw [hsub]
        exact polyPos_sub_of_natDegree_lt (by rw [natDegree_C]; exact hpdeg) hp_pos
    · obtain ⟨qn, rfl⟩ := exists_aNum_of_natDegree_eq_zero (f := q) (by omega)
      obtain ⟨pn, hlt, rfl⟩ := pa_lt_aNum_iff.1 hcp.lt
      have hpP : Nat.Prime pn := aPi2_aNum_iff.1 hcp.left_pi2
      have hqP : Nat.Prime qn := aPi2_aNum_iff.1 hcp.right_pi2
      have hcp_nat : aConsecPrime pn qn := nat_aConsecPrime_iff.2
        ⟨hpP, hqP, hlt, fun u hu hup ↦
          pa_aNum_le_iff.1 (hcp.le_of_lt_pi2 (pa_aNum_strictMono hu) (aPi2_aNum_iff.2 hup))⟩
      obtain ⟨kn, hkn⟩ := realize_ax21.1 nat_models_ax21 pn qn
      obtain ⟨h1, h2⟩ := hkn hcp_nat
      simp only [aLT_arithStructureOf, aMul_arithStructureOf, aAdd_arithStructureOf,
        aOne_arithStructureOf] at h1 h2
      refine ⟨aNum kn, fun _ ↦ ⟨?_, ?_⟩⟩
      · rw [← pa_aNum_mul, ← pa_aNum_mul]; exact pa_aNum_strictMono h1
      · rw [← aNum_one, ← pa_aNum_add, ← pa_aNum_mul, ← pa_aNum_mul]; exact pa_aNum_strictMono h2
  · exact ⟨0, fun h ↦ False.elim (hcp h)⟩

/-- `𝒞(ℤ[X])` does not satisfy Axiom `A18` (witnessed by `n = X`; Section 5). -/
theorem not_models_ax18 : ¬(PosConeIntPoly ⊨ ax18) := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_ax18]
  intro h
  let n : PosConeIntPoly := ⟨X, Or.inr (by simp)⟩
  have h4n : aLT (aNum 4) n := by
    simp only [aLT_arithStructureOf, lt_iff, aNum_val, n]
    exact polyPos_sub_of_natDegree_lt (by simp) (by simp)
  obtain ⟨p, hp⟩ := h n
  have ⟨hp_pi, hp2_lt, hmax⟩ := hp 0 h4n
  -- Any p with p² < X must have natDegree = 0 (else deg(p²) ≥ 2 > 1 = deg X).
  have hp_deg0 : p.val.natDegree = 0 := by
    by_contra hne0
    have hp0 : p.val ≠ 0 := fun h0 ↦ by simp [h0] at hne0
    have hsq_deg : 2 ≤ (p.val * p.val).natDegree := by rw [natDegree_mul hp0 hp0]; omega
    have hsq_pos : 0 < (p.val * p.val).leadingCoeff :=
      polyPos_mul (p.nonneg.resolve_left hp0) (p.nonneg.resolve_left hp0)
    have hlt_rev : aLT n (aMul p p) := by
      simp only [aLT_arithStructureOf, aMul_arithStructureOf, mul_val, lt_iff, n]
      exact polyPos_sub_of_natDegree_lt (by simp; omega) hsq_pos
    exact pa_lt_asymm hp2_lt hlt_rev
  obtain ⟨k, rfl⟩ := exists_aNum_of_natDegree_eq_zero hp_deg0
  obtain ⟨q, hqk, hq_prime⟩ := Nat.exists_infinite_primes (k + 1)
  have hlt_kq : aLT (aNum (M := PosConeIntPoly) k) (aNum q) := pa_aNum_strictMono (by omega)
  have hq_pi : aPi2 (aNum (M := PosConeIntPoly) q) := aPi2_aNum_iff.2 hq_prime
  have hn_le_q2 : aLE n (aMul (aNum q) (aNum q)) := (hp (aNum q) h4n).2.2 ⟨hlt_kq, hq_pi⟩
  have hq2_lt_n : aLT (aMul (aNum (M := PosConeIntPoly) q) (aNum q)) n := by
    rw [← pa_aNum_mul]
    simp only [aLT_arithStructureOf, lt_iff, aNum_val, n]
    exact polyPos_sub_of_natDegree_lt (by rw [natDegree_C, natDegree_X]; decide) (by simp)
  exact pa_not_lt_of_le hn_le_q2 hq2_lt_n

/-- Helper: product of `N` pairwise distinct primes dividing `m` divides `m` in `𝒞(ℤ[X])`. -/
private theorem prod_primes_dvd_of_strictMono {s : ℕ → PosConeIntPoly} {m : PosConeIntPoly}
    (hpi : ∀ j, aPi2 (s j))
    (hmono : ∀ i j, i < j → aLT (s i) (s j))
    (hdvd : ∀ j, 1 ≤ j → aDvd (s j) m) :
    ∀ N : ℕ, ∃ P : PosConeIntPoly,
      P.val = ∏ j ∈ Finset.Icc 1 N, (s j).val ∧ aDvd P m ∧
      (∀ j, 1 ≤ j → j ≤ N → aDvd (s j) P) := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  intro N
  induction N with
  | zero =>
    refine ⟨aOne, by simp [aOne_arithStructureOf], aDvd_iff.2 ⟨m, pa_one_mul m⟩,
      fun j h1 h0 ↦ by omega⟩
  | succ N ih =>
    obtain ⟨P, hPval, hPdvd, hprev⟩ := ih
    obtain ⟨c, hPc⟩ := aDvd_iff.1 hPdvd
    have hs_dvd : aDvd (s (N + 1)) (aMul P c) := hPc.symm ▸ hdvd (N + 1) (by omega)
    have hP_not_dvd : ¬aDvd (s (N + 1)) P := by
      intro hdiv
      obtain ⟨d, hd⟩ := aDvd_iff.1 hdiv
      have hval : (s (N + 1)).val * d.val = ∏ j ∈ Finset.Icc 1 N, (s j).val := by
        rw [← hPval]
        simpa only [aMul_arithStructureOf, mul_val] using congrArg PosConeIntPoly.val hd
      have hpr : Prime (s (N + 1)).val :=
        UniqueFactorizationMonoid.irreducible_iff_prime.1 (aPi2_iff_irreducible.1 (hpi (N + 1)))
      have hdvd_prod : (s (N + 1)).val ∣ ∏ j ∈ Finset.Icc 1 N, (s j).val := ⟨d.val, hval.symm⟩
      obtain ⟨j, hj_mem, hj_dvd⟩ := (Prime.dvd_finsetProd_iff hpr _).1 hdvd_prod
      rw [Finset.mem_Icc] at hj_mem
      have hne : s (N + 1) ≠ s j := (pa_ne_of_lt (hmono j (N + 1) (by omega))).symm
      have hj_irr : Irreducible (s j).val := aPi2_iff_irreducible.1 (hpi j)
      obtain ⟨t, ht⟩ := hj_dvd
      have hut : IsUnit t := (hj_irr.isUnit_or_isUnit ht).resolve_left hpr.not_isUnit
      have hu_deg : t.natDegree = 0 := natDegree_eq_zero_of_isUnit hut
      have hu_eq : t = C (t.coeff 0) := eq_C_of_natDegree_eq_zero hu_deg
      have hu_c0 : IsUnit (t.coeff 0) := isUnit_C.1 (hu_eq ▸ hut)
      have hsj_pos : 0 < (s j).val.leadingCoeff :=
        (s j).nonneg.resolve_left hj_irr.ne_zero
      have hsn_pos : 0 < (s (N + 1)).val.leadingCoeff :=
        (s (N + 1)).nonneg.resolve_left hpr.ne_zero
      rcases Int.isUnit_iff.1 hu_c0 with h1 | hm1
      · rw [hu_eq, h1, map_one, mul_one] at ht
        exact hne (PosConeIntPoly.ext ht.symm)
      · rw [hu_eq, hm1, map_neg, map_one, mul_neg_one] at ht
        have hlc := congrArg Polynomial.leadingCoeff ht
        rw [leadingCoeff_neg] at hlc
        linarith
    have hs_dvd_c : aDvd (s (N + 1)) c :=
      (pa_pi2_dvd_mul (hpi (N + 1)) hs_dvd).resolve_left hP_not_dvd
    obtain ⟨e, he⟩ := aDvd_iff.1 hs_dvd_c
    refine ⟨aMul P (s (N + 1)), ?_, aDvd_iff.2 ⟨e, ?_⟩, fun j h1 hle ↦ ?_⟩
    · simp only [aMul_arithStructureOf, mul_val, hPval]
      rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]
    · calc
        aMul (aMul P (s (N + 1))) e = aMul P (aMul (s (N + 1)) e) := pa_mul_assoc P (s (N + 1)) e
        _ = aMul P c := by rw [he]
        _ = m := hPc
    · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact aDvd_iff.2 ⟨P, pa_mul_comm _ _⟩
      · exact pa_dvd_trans (hprev j h1 (by omega)) (aDvd_iff.2 ⟨s (N + 1), rfl⟩)

/-- **Theorem 6.1 (Section 6)**: `GSˢ` holds in `𝒞(ℤ[X])`. -/
theorem theorem_6_1 : PosConeIntPoly ⊨ gsStrong := by
  classical
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_gsStrong]
  intro p
  by_cases hp : aPi2 p
  · by_cases hpdeg : 1 ≤ p.val.natDegree
    · -- Case 1: p is nonstandard (deg p = n ≥ 1).
      set n : ℕ := p.val.natDegree
      obtain ⟨⟨c₁, _, p₁, hp1_val, h1⟩, _⟩ := exists_const_shift_succ_and_pred hp hpdeg
      have hp1_deg : p₁.val.natDegree = n := by
        rw [hp1_val, (add_C_deg_lc hpdeg c₁).1]
      have hp1_lc : p₁.val.leadingCoeff = p.val.leadingCoeff := by
        rw [hp1_val, (add_C_deg_lc hpdeg c₁).2]
      obtain ⟨⟨c₂, _, p₂, hp2_val, h2⟩, _⟩ :=
        exists_const_shift_succ_and_pred h1.right_pi2 (by omega)
      have hp2_deg : p₂.val.natDegree = n := by
        rw [hp2_val, (add_C_deg_lc (by omega) c₂).1, hp1_deg]
      have hp2_lc : p₂.val.leadingCoeff = p.val.leadingCoeff := by
        rw [hp2_val, (add_C_deg_lc (by omega) c₂).2, hp1_lc]
      obtain ⟨k, hk_spec⟩ := realize_ax21.1 models_ax21 p₁ p₂
      obtain ⟨hk1, hk2⟩ := hk_spec h2
      refine ⟨aMul k p₁, fun _ ↦ ⟨pa_isPGood_of_mul_lt_succ2_sq models_ax20 h1 h2 hk1,
        fun m hmn ↦ ?_⟩⟩
      by_contra hgood
      have h2p1p2_le : aLE (aMul (aMul (aNum 2) p₁) p₂) m :=
        pa_two_mul_le_of_gt_kp_of_not_witness h1 h2 hk2 hmn hgood
      have hp0 : p.val ≠ 0 := fun h0 ↦ by
        have : n = 0 := by dsimp [n]; rw [h0, natDegree_zero]
        omega
      have hp1_ne0 : p₁.val ≠ 0 := fun h0 ↦ by simp [h0] at hp1_deg; omega
      have hp2_ne0 : p₂.val ≠ 0 := fun h0 ↦ by simp [h0] at hp2_deg; omega
      have h2_ne0 : (C (2 : ℤ) : ℤ[X]) ≠ 0 := by simp
      have hp_pos : 0 < p.val.leadingCoeff := p.nonneg.resolve_left hp0
      have h2p1p2_deg : (aMul (aMul (aNum 2) p₁) p₂).val.natDegree = 2 * n := by
        simp only [aMul_arithStructureOf, mul_val, aNum_val, Nat.cast_ofNat]
        rw [natDegree_mul (mul_ne_zero h2_ne0 hp1_ne0) hp2_ne0,
          natDegree_C_mul (by decide : (2 : ℤ) ≠ 0), hp1_deg, hp2_deg]
        omega
      have h2p1p2_lc :
          (aMul (aMul (aNum 2) p₁) p₂).val.leadingCoeff = 2 * p.val.leadingCoeff ^ 2 := by
        simp only [aMul_arithStructureOf, mul_val, aNum_val, Nat.cast_ofNat]
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, hp1_lc, hp2_lc]
        ring
      have h2p1p2_pos : 0 < (aMul (aMul (aNum 2) p₁) p₂).val.leadingCoeff := by
        rw [h2p1p2_lc]; positivity
      have hm_deg_ge : 2 * n ≤ m.val.natDegree := by
        by_contra hlt
        have hlt_rev : aLT m (aMul (aMul (aNum 2) p₁) p₂) :=
          (aLT_arithStructureOf _ _).2 (polyPos_sub_of_natDegree_lt (by omega) h2p1p2_pos)
        exact pa_not_lt_of_le h2p1p2_le hlt_rev
      have hm_ne0 : m.val ≠ 0 := fun h0 ↦ by simp [h0] at hm_deg_ge; omega
      -- Subcase 1a: deg m = 2 * n.
      by_cases hm_eq : m.val.natDegree = 2 * n
      · have hm_lc_ge : 2 * p.val.leadingCoeff ^ 2 ≤ m.val.leadingCoeff := by
          rcases aLE_iff.1 h2p1p2_le with hlt | heq
          · by_contra hlt'
            have hlt_rev : aLT m (aMul (aMul (aNum 2) p₁) p₂) := by
              simp only [aLT_arithStructureOf, lt_iff]
              exact polyPos_sub_of_natDegree_eq (by omega) (by rw [h2p1p2_lc]; linarith)
            exact pa_lt_asymm hlt hlt_rev
          · rw [← heq, h2p1p2_lc]
        obtain ⟨⟨c₃, _, p₃, hp3_val, h3⟩, _⟩ :=
          exists_const_shift_succ_and_pred h2.right_pi2 (by omega)
        have hp3_deg : p₃.val.natDegree = n := by
          rw [hp3_val, (add_C_deg_lc (by omega) c₃).1, hp2_deg]
        have hp3_lc : p₃.val.leadingCoeff = p.val.leadingCoeff := by
          rw [hp3_val, (add_C_deg_lc (by omega) c₃).2, hp2_lc]
        have hp3_ne0 : p₃.val ≠ 0 := fun h0 ↦ by simp [h0] at hp3_deg; omega
        have hsq_lt : ∀ x : PosConeIntPoly, x.val.natDegree = n →
            x.val.leadingCoeff = p.val.leadingCoeff → aLT (aMul x x) m := by
          intro x hxdeg hxlc
          have hx0 : x.val ≠ 0 := fun h0 ↦ by simp [h0] at hxdeg; omega
          simp only [aLT_arithStructureOf, aMul_arithStructureOf, mul_val, lt_iff]
          refine polyPos_sub_of_natDegree_eq ?_ ?_
          · rw [natDegree_mul hx0 hx0, hxdeg, hm_eq]; omega
          · rw [leadingCoeff_mul, hxlc]; nlinarith
        have hd1 : aDvd p₁ m := by
          by_contra hnd; exact hgood (pa_notPGoodWitness_of_sq h1.right_pi2 h1.lt
            (hsq_lt p₁ hp1_deg hp1_lc) hnd)
        have hd2 : aDvd p₂ m := by
          by_contra hnd; exact hgood (pa_notPGoodWitness_of_sq h2.right_pi2
            (pa_lt_trans h1.lt h2.lt) (hsq_lt p₂ hp2_deg hp2_lc) hnd)
        have hd3 : aDvd p₃ m := by
          by_contra hnd; exact hgood (pa_notPGoodWitness_of_sq h3.right_pi2
            (pa_lt_trans (pa_lt_trans h1.lt h2.lt) h3.lt) (hsq_lt p₃ hp3_deg hp3_lc) hnd)
        have hprod_dvd := pa_mul3_dvd_of_pi2_distinct h1.right_pi2 h2.right_pi2 h3.right_pi2
          (pa_ne_of_lt h2.lt) (pa_ne_of_lt (pa_lt_trans h2.lt h3.lt)) (pa_ne_of_lt h3.lt)
          hd1 hd2 hd3
        obtain ⟨e, he⟩ := aDvd_iff.1 hprod_dvd
        have he_val : ((p₁.val * p₂.val) * p₃.val) * e.val = m.val := by
          simpa only [aMul_arithStructureOf, mul_val] using congrArg PosConeIntPoly.val he
        have he0 : e.val ≠ 0 := fun h0 ↦ hm_ne0 (by rw [← he_val, h0, mul_zero])
        have hdeg_le : ((p₁.val * p₂.val) * p₃.val).natDegree ≤ m.val.natDegree := by
          rw [← he_val, natDegree_mul (mul_ne_zero (mul_ne_zero hp1_ne0 hp2_ne0) hp3_ne0) he0]
          omega
        have h3n : ((p₁.val * p₂.val) * p₃.val).natDegree = 3 * n := by
          rw [natDegree_mul (mul_ne_zero hp1_ne0 hp2_ne0) hp3_ne0,
            natDegree_mul hp1_ne0 hp2_ne0, hp1_deg, hp2_deg, hp3_deg]
          omega
        omega
      -- Subcase 1b: deg m ≥ 2 * n + 1. Build infinite chain s_k = S^k(p) of degree-n primes.
      · have hm_deg_gt : 2 * n < m.val.natDegree := by omega
        -- Build recursive chain of successor primes starting at p.
        let nextPrime : {x : PosConeIntPoly // aPi2 x ∧ x.val.natDegree = n} →
            {x : PosConeIntPoly // aPi2 x ∧ x.val.natDegree = n} := fun ⟨x, hxpi, hxdeg⟩ ↦
          let h := exists_const_shift_succ_and_pred hxpi (by omega)
          let c := h.1.choose
          let hc := h.1.choose_spec
          let q := hc.2.choose
          let hq := hc.2.choose_spec
          ⟨q, hq.2.right_pi2, by rw [hq.1, (add_C_deg_lc (by omega) c).1, hxdeg]⟩
        let chain : ℕ → {x : PosConeIntPoly // aPi2 x ∧ x.val.natDegree = n} :=
          Nat.rec ⟨p, hp, rfl⟩ fun _ cur ↦ nextPrime cur
        let s : ℕ → PosConeIntPoly := fun j ↦ (chain j).1
        have hs_pi : ∀ j, aPi2 (s j) := fun j ↦ (chain j).2.1
        have hs_deg : ∀ j, (s j).val.natDegree = n := fun j ↦ (chain j).2.2
        have hs_step : ∀ j, aLT (s j) (s (j + 1)) := by
          intro j
          dsimp [s, chain, nextPrime]
          set cur := chain j
          set h := exists_const_shift_succ_and_pred cur.2.1 (by have := cur.2.2; omega)
          exact h.1.choose_spec.2.choose_spec.2.lt
        have hs_mono : ∀ i j, i < j → aLT (s i) (s j) := by
          intro i j hij
          induction hij with
          | refl => exact hs_step i
          | @step k _ ih => exact pa_lt_trans ih (hs_step k)
        have hs_dvd : ∀ j, 1 ≤ j → aDvd (s j) m := by
          intro j hj
          by_contra hnd
          have hp_lt_sj : aLT p (s j) := hs_mono 0 j (by omega)
          have hsj0 : (s j).val ≠ 0 := fun h0 ↦ by have := hs_deg j; simp [h0] at this; omega
          have hsq_lt : aLT (aMul (s j) (s j)) m := by
            simp only [aLT_arithStructureOf, aMul_arithStructureOf, mul_val, lt_iff]
            refine polyPos_sub_of_natDegree_lt ?_ (m.nonneg.resolve_left hm_ne0)
            rw [natDegree_mul hsj0 hsj0, hs_deg j]
            omega
          exact hgood (pa_notPGoodWitness_of_sq (hs_pi j) hp_lt_sj hsq_lt hnd)
        obtain ⟨P, hPval, hPdvd, _⟩ :=
          prod_primes_dvd_of_strictMono hs_pi hs_mono hs_dvd (m.val.natDegree + 1)
        obtain ⟨e, he⟩ := aDvd_iff.1 hPdvd
        have he_val : P.val * e.val = m.val := by
          simpa only [aMul_arithStructureOf, mul_val] using congrArg PosConeIntPoly.val he
        have hP0 : P.val ≠ 0 := fun h0 ↦ hm_ne0 (by rw [← he_val, h0, zero_mul])
        have he0 : e.val ≠ 0 := fun h0 ↦ hm_ne0 (by rw [← he_val, h0, mul_zero])
        have hP_deg : P.val.natDegree = (m.val.natDegree + 1) * n := by
          rw [hPval, natDegree_prod _ _ (fun j _ ↦ fun h0 ↦ by
            have := hs_deg j; simp [h0] at this; omega)]
          simp only [hs_deg, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
        have hdeg_le : P.val.natDegree ≤ m.val.natDegree := by
          rw [← he_val, natDegree_mul hP0 he0]; omega
        nlinarith
    · -- Case 2: p is a standard prime (deg p = 0).
      obtain ⟨k, rfl⟩ := exists_aNum_of_natDegree_eq_zero (f := p) (by omega)
      have hkP : Nat.Prime k := aPi2_aNum_iff.1 hp
      obtain ⟨N, hN⟩ := realize_gsStrong.1 nat_models_gsStrong k
      obtain ⟨hN_good, hN_max⟩ := hN (nat_aPi2_iff.2 hkP)
      refine ⟨aNum N, fun _ ↦ ⟨?_, fun m hm ↦ ?_⟩⟩
      · -- aNum N is k-good in 𝒞(ℤ[X]) because all t < aNum N are standard numerals.
        rw [aIsPGood_iff]
        intro t ⟨h1t, htN, htcop, hsmall⟩
        obtain ⟨j, hjN, rfl⟩ := pa_lt_aNum_iff.1 htN
        have h1j : 1 < j := by
          rw [← aNum_one] at h1t
          exact pa_aNum_lt_iff.1 h1t
        have hNpos : 0 < N := by omega
        have hjcop : aCoprime (M := ℕ) j N := by
          rw [aCoprime_iff]
          intro d ⟨hdj, hdN⟩
          have hd_pos : aDvd (aNum (M := PosConeIntPoly) d) (aNum j) :=
            (pa_aNum_dvd_aNum_iff (by omega)).2 (nat_aDvd_iff.1 hdj)
          have hd_N : aDvd (aNum (M := PosConeIntPoly) d) (aNum N) :=
            (pa_aNum_dvd_aNum_iff hNpos).2 (nat_aDvd_iff.1 hdN)
          have hd1 : aNum (M := PosConeIntPoly) d = aOne :=
            aCoprime_iff.1 htcop (aNum d) ⟨hd_pos, hd_N⟩
          rw [← aNum_one] at hd1
          rw [aOne_arithStructureOf]
          exact pa_aNum_inj hd1
        have hjsmall : ∀ v : ℕ, aLE (M := ℕ) v k ∧ aPi2 (M := ℕ) v → aCoprime (M := ℕ) v j := by
          intro v ⟨hvk, hv⟩
          have hvcop := hsmall (aNum v)
            ⟨pa_aNum_le_iff.2 (nat_aLE_iff.1 hvk), aPi2_aNum_iff.2 (nat_aPi2_iff.1 hv)⟩
          rw [aCoprime_iff]
          intro d ⟨hdv, hdj⟩
          have hvpos : 0 < v := (nat_aPi2_iff.1 hv).pos
          have hd1 : aNum (M := PosConeIntPoly) d = aOne :=
            aCoprime_iff.1 hvcop (aNum d)
              ⟨(pa_aNum_dvd_aNum_iff hvpos).2 (nat_aDvd_iff.1 hdv),
               (pa_aNum_dvd_aNum_iff (by omega)).2 (nat_aDvd_iff.1 hdj)⟩
          rw [← aNum_one] at hd1
          rw [aOne_arithStructureOf]
          exact pa_aNum_inj hd1
        have h1j' : aLT (M := ℕ) aOne j := by
          simpa only [aLT_arithStructureOf, aOne_arithStructureOf] using h1j
        exact aPi2_aNum_iff.2 (nat_aPi2_iff.1
          (aIsPGood_iff.1 hN_good j ⟨h1j', (aLT_arithStructureOf _ _).2 hjN, hjcop, hjsmall⟩))
      · -- No m > aNum N is k-good: split on whether m is standard or nonstandard.
        by_cases hmdeg : 1 ≤ m.val.natDegree
        · -- Nonstandard m: pick a standard prime s > max k m.leadingCoeff.natAbs.
          have hm0 : m.val ≠ 0 := fun h0 ↦ by simp [h0] at hmdeg
          have hm_pos : 0 < m.val.leadingCoeff := m.nonneg.resolve_left hm0
          obtain ⟨s, hs_ge, hs_prime⟩ :=
            Nat.exists_infinite_primes (max k m.val.leadingCoeff.natAbs + 1)
          have hks : aLT (aNum (M := PosConeIntPoly) k) (aNum s) :=
            pa_aNum_strictMono (by omega)
          have hsq_lt : aLT (aMul (aNum (M := PosConeIntPoly) s) (aNum s)) m := by
            rw [← pa_aNum_mul]
            simp only [aLT_arithStructureOf, lt_iff, aNum_val]
            exact polyPos_sub_of_natDegree_lt (by rw [natDegree_C]; exact hmdeg) hm_pos
          have hndvd : ¬aDvd (aNum (M := PosConeIntPoly) s) m := by
            intro hdvd
            obtain ⟨d, hd⟩ := aDvd_iff.1 hdvd
            have hval : C (s : ℤ) * d.val = m.val := by
              have h := congrArg PosConeIntPoly.val hd
              simpa only [aMul_arithStructureOf, mul_val, aNum_val] using h
            have hlc : (s : ℤ) * d.val.leadingCoeff = m.val.leadingCoeff := by
              rw [← leadingCoeff_C (s : ℤ), ← leadingCoeff_mul, hval]
            have hsdvd : (s : ℤ) ∣ m.val.leadingCoeff := ⟨d.val.leadingCoeff, hlc.symm⟩
            have hs_le : (s : ℤ) ≤ m.val.leadingCoeff := Int.le_of_dvd hm_pos hsdvd
            omega
          exact pa_notPGoodWitness_of_sq (aPi2_aNum_iff.2 hs_prime) hks hsq_lt hndvd
        · -- Standard m = aNum mn with N < mn: lift the witness from ℕ.
          obtain ⟨mn, rfl⟩ := exists_aNum_of_natDegree_eq_zero (f := m) (by omega)
          have hN_lt_mn : N < mn := pa_aNum_lt_iff.1 hm
          obtain ⟨q, hqm, hqlt, h1q, hqsmall, hqnpi⟩ :=
            aNotPGoodWitness_iff.1 (hN_max mn ((aLT_arithStructureOf _ _).2 hN_lt_mn))
          have hqlt' : q < mn := (aLT_arithStructureOf _ _).1 hqlt
          have h1q' : 1 < q := by simpa only [aLT_arithStructureOf, aOne_arithStructureOf] using h1q
          rw [aNotPGoodWitness_iff]
          refine ⟨aNum q, ?_, pa_aNum_strictMono hqlt',
            by rw [← aNum_one]; exact pa_aNum_strictMono h1q',
            ?_, fun h ↦ hqnpi (nat_aPi2_iff.2 (aPi2_aNum_iff.1 h))⟩
          · rw [aCoprime_iff]
            intro d ⟨hdq, hdm⟩
            have hqpos : aLT (aZero : PosConeIntPoly) (aNum q) := by
              rw [← aNum_zero]; exact pa_aNum_strictMono (by omega)
            obtain ⟨dn, _, rfl⟩ := pa_le_aNum_iff.1 (pa_dvd_le hqpos hdq)
            have hdn1 : dn = 1 := by
              simpa only [aOne_arithStructureOf] using aCoprime_iff.1 hqm dn
                ⟨nat_aDvd_iff.2 ((pa_aNum_dvd_aNum_iff (by omega)).1 hdq),
                 nat_aDvd_iff.2 ((pa_aNum_dvd_aNum_iff (by omega)).1 hdm)⟩
            rw [hdn1, aNum_one]
          · intro u ⟨huk, hu⟩
            obtain ⟨un, hunk, rfl⟩ := pa_le_aNum_iff.1 huk
            have huP : Nat.Prime un := aPi2_aNum_iff.1 hu
            have hcop_nat := hqsmall un ⟨nat_aLE_iff.2 hunk, nat_aPi2_iff.2 huP⟩
            rw [aCoprime_iff]
            intro d ⟨hdu, hdq⟩
            have hupos : aLT (aZero : PosConeIntPoly) (aNum un) := by
              rw [← aNum_zero]; exact pa_aNum_strictMono huP.pos
            obtain ⟨dn, _, rfl⟩ := pa_le_aNum_iff.1 (pa_dvd_le hupos hdu)
            have hdn1 : dn = 1 := by
              simpa only [aOne_arithStructureOf] using aCoprime_iff.1 hcop_nat dn
                ⟨nat_aDvd_iff.2 ((pa_aNum_dvd_aNum_iff huP.pos).1 hdu),
                 nat_aDvd_iff.2 ((pa_aNum_dvd_aNum_iff (by omega)).1 hdq)⟩
            rw [hdn1, aNum_one]
  · exact ⟨0, fun hp' ↦ False.elim (hp hp')⟩

/-- **Formalization Note counterexample (`A21` with hoisted prenex `∀ u`)**:
Hoisting `∀ u` outside `A21` (line 126 of `paper.md`) is refuted in `𝒞(ℤ[X])` at
`p = 2, q = X + 1, u = 0`, since no `k ∈ 𝒞(ℤ[X])` satisfies `2 k < (X + 1)² < 2 (k + 1)`. -/
theorem not_models_ax21LiteralPrenexU : ¬(PosConeIntPoly ⊨ ax21LiteralPrenexU) := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  rw [realize_ax21LiteralPrenexU]
  intro h
  let q : PosConeIntPoly := ⟨X + 1, Or.inr (by
    have h1 : (1 : ℤ[X]).degree < (X : ℤ[X]).degree := by simp
    rw [add_comm, leadingCoeff_add_of_degree_lt h1, leadingCoeff_X]; exact zero_lt_one)⟩
  have hq_deg : q.val.natDegree = 1 := by
    dsimp [q]
    have h1 : (1 : ℤ[X]).degree < (X : ℤ[X]).degree := by simp
    exact natDegree_eq_of_degree_eq_some
      (by rw [add_comm, degree_add_eq_right_of_degree_lt h1]; simp)
  have hq_irr : Irreducible q.val := by
    have hmon : q.val.Monic := by
      dsimp [q]
      have h1 : (1 : ℤ[X]).degree < (X : ℤ[X]).degree := by simp
      rw [Monic, add_comm, leadingCoeff_add_of_degree_lt h1, leadingCoeff_X]
    exact hmon.irreducible_of_degree_eq_one (by
      rw [degree_eq_natDegree hmon.ne_zero, hq_deg]; rfl)
  have h2q : aConsecPrimeAt (aNum 2) q aZero := by
    rw [aConsecPrimeAt_iff]
    refine ⟨aPi2_aNum_iff.2 (by decide), aPi2_iff_irreducible.2 hq_irr, ?_, ?_⟩
    · simp only [aLT_arithStructureOf, lt_iff, aNum_val]
      exact polyPos_sub_of_natDegree_lt (by rw [natDegree_C, hq_deg]; omega)
        (q.nonneg.resolve_left hq_irr.ne_zero)
    · rintro ⟨h20, _⟩
      exact False.elim (pa_not_lt_of_le (pa_zero_le (aNum 2)) h20)
  obtain ⟨k, hk⟩ := h (aNum 2) q aZero
  obtain ⟨h1, h2⟩ := hk h2q
  -- Compare degree-2 coefficients of 2k < (X+1)² < 2(k+1): impossible since 2k has even X²-coeff!
  have hq2_eq : q.val * q.val = X ^ 2 + 2 * X + 1 := by dsimp [q]; ring
  have hq2_deg : (q.val * q.val).natDegree = 2 := by
    rw [natDegree_mul hq_irr.ne_zero hq_irr.ne_zero, hq_deg]
  have hq2_c2 : (q.val * q.val).coeff 2 = 1 := by
    rw [hq2_eq, coeff_add, coeff_add, coeff_X_pow, coeff_one]
    have hx2 : (2 * X : ℤ[X]).coeff 2 = 0 := by
      rw [show (2 * X : ℤ[X]) = C 2 * X by simp, coeff_C_mul_X]; simp
    simp [hx2]
  have hk_deg_le : k.val.natDegree ≤ 2 := by
    by_contra hgt
    have hk0 : k.val ≠ 0 := fun h0 ↦ by simp [h0] at hgt
    have hk_pos : 0 < k.val.leadingCoeff := k.nonneg.resolve_left hk0
    have h2k_deg : (k.val * C 2).natDegree = k.val.natDegree := by
      rw [mul_comm, natDegree_C_mul (by decide : (2 : ℤ) ≠ 0)]
    have h2k_pos : 0 < (k.val * C 2).leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C]; linarith
    have hrev : aLT (aMul q q) (aMul k (aNum 2)) := by
      simp only [aLT_arithStructureOf, aMul_arithStructureOf, mul_val, aNum_val, lt_iff,
        Nat.cast_ofNat]
      exact polyPos_sub_of_natDegree_lt (by omega) h2k_pos
    exact pa_lt_asymm h1 hrev
  have hk_c2_nn : 0 ≤ k.val.coeff 2 := by
    rcases k.nonneg with h0 | hpos
    · simp [h0]
    · by_cases hd2 : k.val.natDegree = 2
      · rw [leadingCoeff, hd2] at hpos; linarith
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  by_cases hkc2 : k.val.coeff 2 = 0
  · -- Then deg((k+1)*2) ≤ 1 < 2 = deg(q²), contradicting q² < (k+1)*2!
    have hd1 : ((k.val + 1) * C 2).natDegree < (q.val * q.val).natDegree := by
      have hk1_le : (k.val + 1).natDegree ≤ 1 := by
        refine natDegree_le_iff_coeff_eq_zero.2 fun i hi ↦ ?_
        rw [coeff_add, coeff_one]
        have hi0 : i ≠ 0 := by omega
        simp only [hi0, ↓reduceIte, add_zero]
        by_cases hi2 : i = 2
        · rw [hi2, hkc2]
        · exact coeff_eq_zero_of_natDegree_lt (by omega)
      have hmul_le : ((k.val + 1) * C 2).natDegree ≤ 1 := by
        calc
          ((k.val + 1) * C 2).natDegree ≤ (k.val + 1).natDegree + (C (2 : ℤ)).natDegree :=
            natDegree_mul_le
          _ ≤ 1 + 0 := by rw [natDegree_C]; omega
          _ = 1 := rfl
      omega
    have hrev : aLT (aMul (aAdd k aOne) (aNum 2)) (aMul q q) := by
      simp only [aLT_arithStructureOf, aMul_arithStructureOf, aAdd_arithStructureOf,
        aOne_arithStructureOf, mul_val, add_val, one_val, aNum_val, lt_iff, Nat.cast_ofNat]
      exact polyPos_sub_of_natDegree_lt hd1 (polyPos_mul (q.nonneg.resolve_left hq_irr.ne_zero)
        (q.nonneg.resolve_left hq_irr.ne_zero))
    exact pa_lt_asymm h2 hrev
  · -- Then k.coeff 2 ≥ 1, so (k * 2).coeff 2 = 2 * k.coeff 2 ≥ 2 > 1 = (q²).coeff 2, so q² < 2k!
    have hkc2_pos : 1 ≤ k.val.coeff 2 := by omega
    have hk_deg2 : k.val.natDegree = 2 :=
      le_antisymm hk_deg_le (le_natDegree_of_ne_zero (by omega))
    have h2k_deg : (k.val * C 2).natDegree = 2 := by
      rw [mul_comm, natDegree_C_mul (by decide : (2 : ℤ) ≠ 0), hk_deg2]
    have h2k_lc : (k.val * C 2).leadingCoeff = k.val.coeff 2 * 2 := by
      rw [leadingCoeff, h2k_deg, mul_comm, coeff_C_mul]; ring
    have hq2_lc : (q.val * q.val).leadingCoeff = 1 := by
      rw [leadingCoeff, hq2_deg, hq2_c2]
    have hrev : aLT (aMul q q) (aMul k (aNum 2)) := by
      simp only [aLT_arithStructureOf, aMul_arithStructureOf, mul_val, aNum_val, lt_iff,
        Nat.cast_ofNat]
      exact polyPos_sub_of_natDegree_eq (by omega) (by rw [hq2_lc, h2k_lc]; omega)
    exact pa_lt_asymm h1 hrev

/-- **Formalization Note witness (Section 4, proof of Theorem 4.2, line 133)**:
In `𝒞(ℤ[X])`, the elements `X - 1`, `X`, `X + 1` are consecutive primes, so `S(p) < S(S(p)) - 1`
fails at `p = X - 1` (since `S(p) = X` and `S(S(p)) = X + 1`), yet `(S(S(p)) + 1) · S(p) < S(S(p))²`
still holds unconditionally by `pa_add_one_mul_lt_sq`. -/
theorem witness_consec_primes_step_one :
    ∃ p p₁ p₂ : PosConeIntPoly,
      aConsecPrime p p₁ ∧ aConsecPrime p₁ p₂ ∧ aAdd p₁ aOne = p₂ ∧
        aLT (aMul (aAdd p₂ aOne) p₁) (aMul p₂ p₂) := by
  have : PosConeIntPoly ⊨ paMinus := models_paMinus
  let p : PosConeIntPoly := ⟨X - 1, Or.inr (polyPos_sub_of_natDegree_lt (by simp) (by simp))⟩
  let p₁ : PosConeIntPoly := ⟨X, Or.inr (by simp)⟩
  let p₂ : PosConeIntPoly := ⟨X + 1, Or.inr (by
    have h1 : (1 : ℤ[X]).degree < (X : ℤ[X]).degree := by simp
    rw [add_comm, leadingCoeff_add_of_degree_lt h1, leadingCoeff_X]; exact zero_lt_one)⟩
  have hp_irr : Irreducible p.val := by
    have hm : p.val.Monic := monic_X_sub_C 1
    exact hm.irreducible_of_degree_eq_one (degree_X_sub_C 1)
  have hp1_irr : Irreducible p₁.val := irreducible_X
  have hp2_irr : Irreducible p₂.val := by
    have hm : p₂.val.Monic := monic_X_add_C 1
    exact hm.irreducible_of_degree_eq_one (degree_X_add_C 1)
  have hstep1 : aAdd p aOne = p₁ := PosConeIntPoly.ext (by simp [p, p₁])
  have hstep2 : aAdd p₁ aOne = p₂ := PosConeIntPoly.ext (by simp [p₁, p₂])
  have hlt1 : aLT p p₁ := pa_lt_of_add_one_le (hstep1 ▸ pa_le_refl p₁)
  have hlt2 : aLT p₁ p₂ := pa_lt_of_add_one_le (hstep2 ▸ pa_le_refl p₂)
  have hc1 : aConsecPrime p p₁ := aConsecPrime.mk (aPi2_iff_irreducible.2 hp_irr)
    (aPi2_iff_irreducible.2 hp1_irr) hlt1 fun u hpu _ ↦ by
      rw [← hstep1]; exact pa_add_one_le_of_lt hpu
  have hc2 : aConsecPrime p₁ p₂ := aConsecPrime.mk (aPi2_iff_irreducible.2 hp1_irr)
    (aPi2_iff_irreducible.2 hp2_irr) hlt2 fun u hp1u _ ↦ by
      rw [← hstep2]; exact pa_add_one_le_of_lt hp1u
  exact ⟨p, p₁, p₂, hc1, hc2, hstep2, pa_add_one_mul_lt_sq hlt2⟩

end PosConeIntPoly

/-- **Section 5 independence result**: `PA⁻, A16, A17, A19, A20, A21 ⊭ A18`
(witnessed by `𝒞(ℤ[X])`). -/
theorem independence_ax18 : ¬((paMinus ∪ {ax16, ax17, ax19, ax20, ax21}) ⊨ᵇ ax18) := by
  intro h
  have hM : PosConeIntPoly ⊨ (paMinus ∪ {ax16, ax17, ax19, ax20, ax21}) := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with hpa | hrest
    · exact PosConeIntPoly.models_paMinus.realize_of_mem φ hpa
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrest
      rcases hrest with rfl | rfl | rfl | rfl | rfl
      · exact PosConeIntPoly.models_ax16
      · exact PosConeIntPoly.models_ax17
      · exact PosConeIntPoly.models_ax19
      · exact PosConeIntPoly.models_ax20
      · exact PosConeIntPoly.models_ax21
  exact PosConeIntPoly.not_models_ax18 (h.realize_sentence PosConeIntPoly)

/-- **Theorem 6.1 (Section 6)**: `𝒞(ℤ[X]) ⊨ GSˢ`. -/
theorem theorem_6_1 : PosConeIntPoly ⊨ gsStrong := PosConeIntPoly.theorem_6_1

/-- **Section 6 independence corollary**: `PA⁻, GSˢ ⊭ A18` (witnessed by `𝒞(ℤ[X])`). -/
theorem independence_ax18_from_gsStrong : ¬((paMinus ∪ {gsStrong}) ⊨ᵇ ax18) := by
  intro h
  have hM : PosConeIntPoly ⊨ (paMinus ∪ {gsStrong}) := by
    rw [Theory.model_iff]
    intro φ hφ
    rcases hφ with hpa | hrest
    · exact PosConeIntPoly.models_paMinus.realize_of_mem φ hpa
    · rw [Set.mem_singleton_iff] at hrest
      rw [hrest]
      exact theorem_6_1
  exact PosConeIntPoly.not_models_ax18 (h.realize_sentence PosConeIntPoly)

end Papers.arxiv_2506_08256
