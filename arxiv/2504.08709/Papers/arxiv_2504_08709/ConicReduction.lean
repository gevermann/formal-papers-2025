module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Leite, António Machiavelo, "On
   the Cycle Structure of the Metacommutation Map", arXiv:2504.08709 (v1),
   https://arxiv.org/abs/2504.08709v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08709.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.NumberTheory.ClassFieldHecke.HurwitzPrimeShell
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Projective Conic Reduction of Metacommutation

This module establishes the modulo-`p` reduction `HurwitzQuaternion →+* ℍ[ZMod p]` for an odd
prime `p`, the canonical bijections `HurwitzPrimeClass p ≃ NontrivialLeftIdeal p` and
`NontrivialLeftIdeal p ≃ ProjectiveConic p` (`Π_p ≃ ℐ_p ≃ C_p`), the `3 × 3` conjugation matrix
`φ_{ξ,p}`, its characteristic polynomial `(X - 1) f_{ξ,p}(X)`, and equivariance intertwining
`τ_{ξ,p}` with the projective action of `φ_{ξ,p}` on `C_p` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_08709.modPRingHom`, `Papers.arxiv_2504_08709.NontrivialLeftIdeal`,
  `Papers.arxiv_2504_08709.hurwitzPrimeClassEquivLeftIdeal`,
  `Papers.arxiv_2504_08709.IsOnConic`, `Papers.arxiv_2504_08709.ProjectiveConic`,
  `Papers.arxiv_2504_08709.hurwitzPrimeClassEquivConic`: reduction `HurwitzQuaternion →+*
  ℍ[ZMod p]` for odd prime `p` and canonical bijections `Π_p ≃ ℐ_p ≃ C_p`.
* `Papers.arxiv_2504_08709.phiMatrix`, `Papers.arxiv_2504_08709.charQuadPoly`,
  `Papers.arxiv_2504_08709.charpoly_phiMatrix`, `Papers.arxiv_2504_08709.phiConicPerm`,
  `Papers.arxiv_2504_08709.hurwitzPrimeClassEquivConic_metacommutationPerm`: the `3 × 3` matrix
  `φ_{ξ,p}` of pure-quaternion conjugation, its characteristic polynomial `(X - 1) f_{ξ,p}(X)`,
  the induced permutation on `C_p`, and equivariance with `τ_{ξ,p}`.

## Source correspondence

* Section 1 (`MetaCycleStructure_08042025.tex`, lines 164–233): reduction `ℋ_p ≃ ℍ(𝔽_p)`,
  nontrivial left ideals `ℐ_p`, projective conic `C_p`, conjugation matrix `φ_{ξ,p}`,
  characteristic polynomial `(x - 1) f_{ξ,p}(x)`, and equivariance between `τ_{ξ,p}` and the
  projective action of `φ_{ξ,p}` on `C_p`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix
open Polynomial

namespace Papers.arxiv_2504_08709

private lemma zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

private lemma zmod_prime_ne_zero {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hpq : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
  exact hpq ((Nat.dvd_prime hq).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one)

/-- Canonical modulo-`p` reduction ring homomorphism `HurwitzQuaternion →+* ℍ[ZMod p]` for an odd
prime `p`, sending `a + b i + c j + d ρ` to `(a + d/2) + (b + d/2) i + (c + d/2) j + (d/2) k`. -/
def modPRingHom (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : HurwitzQuaternion →+* ℍ[ZMod p] where
  toFun x := ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    have h2 := zmod_two_ne_zero hp2
    ext <;> simp <;> field_simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    have h2 := zmod_two_ne_zero hp2
    ext <;> simp <;> field_simp <;> ring

/-- Defining formula for `modPRingHom`. -/
theorem modPRingHom_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    modPRingHom p hp2 x = ⟨x.a + x.d / 2, x.b + x.d / 2, x.c + x.d / 2, x.d / 2⟩ := rfl

/-- Real coordinate of `modPRingHom p hp2 x`. -/
@[simp, grind =] theorem re_modPRingHom (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : (modPRingHom p hp2 x).re = x.a + x.d / 2 := rfl

/-- `i`-coordinate of `modPRingHom p hp2 x`. -/
@[simp, grind =] theorem imI_modPRingHom (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : (modPRingHom p hp2 x).imI = x.b + x.d / 2 := rfl

/-- `j`-coordinate of `modPRingHom p hp2 x`. -/
@[simp, grind =] theorem imJ_modPRingHom (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : (modPRingHom p hp2 x).imJ = x.c + x.d / 2 := rfl

/-- `k`-coordinate of `modPRingHom p hp2 x`. -/
@[simp, grind =] theorem imK_modPRingHom (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) : (modPRingHom p hp2 x).imK = x.d / 2 := rfl

/-- Compatibility of `modPRingHom` with `lipschitzToHurwitz`. -/
@[simp, grind =] theorem modPRingHom_lipschitzToHurwitz (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (q : ℍ[ℤ]) :
    modPRingHom p hp2 (lipschitzToHurwitz q) = ⟨q.re, q.imI, q.imJ, q.imK⟩ := by
  have h2 := zmod_two_ne_zero hp2
  ext <;> simp <;> field_simp <;> ring

private def zmodLift (p : ℕ) (q : ℍ[ZMod p]) : HurwitzQuaternion :=
  ⟨(q.re - q.imK).val, (q.imI - q.imK).val, (q.imJ - q.imK).val, (2 * q.imK).val⟩

private lemma modPRingHom_zmodLift {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (q : ℍ[ZMod p]) :
    modPRingHom p hp2 (zmodLift p q) = q := by
  have h2 := zmod_two_ne_zero hp2
  ext <;> simp [zmodLift] <;> field_simp <;> ring

/-- The reduction homomorphism `modPRingHom p hp2 : HurwitzQuaternion →+* ℍ[ZMod p]` is
surjective. -/
theorem modPRingHom_surjective (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Surjective (modPRingHom p hp2) :=
  fun q ↦ ⟨zmodLift p q, modPRingHom_zmodLift hp2 q⟩

/-- `modPRingHom` commutes with quaternion conjugation `star`. -/
@[simp, grind =] theorem modPRingHom_star (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) :
    modPRingHom p hp2 (star x) = star (modPRingHom p hp2 x) := by
  have h2 := zmod_two_ne_zero hp2
  ext <;> simp <;> field_simp <;> ring

/-- `modPRingHom` sends the integer reduced norm `x.normSq` to `(modPRingHom p hp2 x).normSq`. -/
@[simp, grind =] theorem normSq_modPRingHom (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (x : HurwitzQuaternion) :
    (modPRingHom p hp2 x).normSq = (x.normSq : ZMod p) := by
  have h2 := zmod_two_ne_zero hp2
  rw [Quaternion.normSq_def', HurwitzQuaternion.normSq_def]
  simp only [re_modPRingHom, imI_modPRingHom, imJ_modPRingHom, imK_modPRingHom]
  push_cast; field_simp; ring

/-- Twice the real coordinate of `modPRingHom p hp2 x` equals `(tr x : ZMod p)`. -/
theorem two_mul_re_modPRingHom (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    2 * (modPRingHom p hp2 x).re = (tr x : ZMod p) := by
  have h2 := zmod_two_ne_zero hp2
  simp only [re_modPRingHom, tr_def]
  push_cast
  field_simp

/-- Kernel characterization: `modPRingHom p hp2 x = 0` if and only if `p` divides `x` in
`HurwitzQuaternion`. -/
theorem modPRingHom_eq_zero_iff (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : HurwitzQuaternion) :
    modPRingHom p hp2 x = 0 ↔ ((p : ℤ) : HurwitzQuaternion) ∣ x := by
  have h2 := zmod_two_ne_zero hp2
  rw [Quaternion.ext_iff, dvd_of_intCast_iff_coord]
  simp only [re_modPRingHom, imI_modPRingHom, imJ_modPRingHom, imK_modPRingHom,
    Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨ha, hb, hc, hd⟩
    have hd0 : (x.d : ZMod p) = 0 := (div_eq_zero_iff.mp hd).resolve_right h2
    rw [hd0, zero_div, add_zero] at ha hb hc
    exact ⟨ha, hb, hc, hd0⟩
  · rintro ⟨ha, hb, hc, hd⟩
    simp [ha, hb, hc, hd]

/-- An element `ξ : HurwitzQuaternion` is congruent to a rational integer modulo an odd prime `p`
if and only if all three imaginary coordinates of `modPRingHom p hp2 ξ` vanish. -/
theorem congruentToIntMod_iff_modPRingHom_im (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ξ : HurwitzQuaternion) :
    CongruentToIntMod p ξ ↔
      (modPRingHom p hp2 ξ).imI = 0 ∧
      (modPRingHom p hp2 ξ).imJ = 0 ∧
      (modPRingHom p hp2 ξ).imK = 0 := by
  simp only [congruentToIntMod_def, ← modPRingHom_eq_zero_iff p hp2, map_sub, map_intCast,
    sub_eq_zero, Quaternion.ext_iff, Quaternion.re_intCast, Quaternion.imI_intCast,
    Quaternion.imJ_intCast, Quaternion.imK_intCast]
  constructor
  · rintro ⟨n, _, hi, hj, hk⟩; exact ⟨hi, hj, hk⟩
  · rintro ⟨hi, hj, hk⟩; exact ⟨(modPRingHom p hp2 ξ).re.val, by simp, hi, hj, hk⟩

/-- An element `ξ : HurwitzQuaternion` is pure modulo an odd prime `p` (`p ∣ tr ξ`) if and only if
the real part `(modPRingHom p hp2 ξ).re` vanishes. -/
theorem isPureMod_iff_re_modPRingHom_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ξ : HurwitzQuaternion) :
    IsPureMod p ξ ↔ (modPRingHom p hp2 ξ).re = 0 := by
  have h2 := zmod_two_ne_zero hp2
  rw [isPureMod_def, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← two_mul_re_modPRingHom p hp2 ξ,
    mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left h2, Or.inr⟩

/-- The type `ℐ_p` of nontrivial proper left ideals of `ℍ[ZMod p]`. -/
def NontrivialLeftIdeal (p : ℕ) [Fact p.Prime] : Type :=
  {I : Submodule ℍ[ZMod p] ℍ[ZMod p] // I ≠ ⊥ ∧ I ≠ ⊤}

/-- Coercion from `NontrivialLeftIdeal p` to `Submodule ℍ[ZMod p] ℍ[ZMod p]`. -/
instance instCoeNontrivialLeftIdeal (p : ℕ) [Fact p.Prime] :
    CoeOut (NontrivialLeftIdeal p) (Submodule ℍ[ZMod p] ℍ[ZMod p]) :=
  ⟨Subtype.val⟩

/-- Extensionality for `NontrivialLeftIdeal p`. -/
@[ext] theorem NontrivialLeftIdeal.ext {p : ℕ} [Fact p.Prime] {I₁ I₂ : NontrivialLeftIdeal p}
    (h : (I₁ : Submodule ℍ[ZMod p] ℍ[ZMod p]) = (I₂ : Submodule ℍ[ZMod p] ℍ[ZMod p])) :
    I₁ = I₂ :=
  Subtype.ext h

private lemma normSq_eq_zero_of_mem_ne_top {p : ℕ} [Fact p.Prime]
    {I : Submodule ℍ[ZMod p] ℍ[ZMod p]} (htop : I ≠ ⊤) {z : ℍ[ZMod p]} (hz : z ∈ I) :
    z.normSq = 0 := by
  by_contra h0
  apply htop
  rw [Submodule.eq_top_iff']
  intro r
  have hid : ((z.normSq⁻¹ • star z) * z : ℍ[ZMod p]) = 1 := by
    rw [Algebra.smul_mul_assoc, Quaternion.star_mul_self, ← Quaternion.coe_smul, smul_eq_mul,
      inv_mul_cancel₀ h0, Quaternion.coe_one]
  have hmem1 : (1 : ℍ[ZMod p]) ∈ I := by
    simpa [smul_eq_mul, hid] using I.smul_mem (z.normSq⁻¹ • star z) hz
  simpa using I.smul_mem r hmem1

private lemma mul_star_eq_zero_of_mem_ne_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {I : Submodule ℍ[ZMod p] ℍ[ZMod p]} (htop : I ≠ ⊤) {z q : ℍ[ZMod p]}
    (hz : z ∈ I) (hq : q ∈ I) : z * star q = 0 := by
  have h2 := zmod_two_ne_zero hp2
  have hre : ∀ w : ℍ[ZMod p], (w * (z * star q)).re = 0 := by
    intro w
    have hwz : w * z ∈ I := I.smul_mem w hz
    have hsum := normSq_eq_zero_of_mem_ne_top htop (I.add_mem hwz hq)
    rw [Quaternion.normSq_add, normSq_eq_zero_of_mem_ne_top htop hwz,
      normSq_eq_zero_of_mem_ne_top htop hq, zero_add, zero_add, mul_assoc, mul_eq_zero] at hsum
    exact hsum.resolve_left h2
  have h1 := hre 1
  have hi := hre ⟨0, 1, 0, 0⟩
  have hj := hre ⟨0, 0, 1, 0⟩
  have hk := hre ⟨0, 0, 0, 1⟩
  simp only [one_mul, Quaternion.re_mul] at h1 hi hj hk
  ext
  · simpa using h1
  · simp only [Quaternion.imI_zero]; linear_combination -hi
  · simp only [Quaternion.imJ_zero]; linear_combination -hj
  · simp only [Quaternion.imK_zero]; linear_combination -hk

private lemma mul_eq_of_anticomm_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {z t b : ℍ[ZMod p]} {c : ZMod p} (hc : c ≠ 0) (hzt : z * t = 0)
    (hb : t * b + b * t = ((-2 * c : ZMod p) : ℍ[ZMod p])) :
    ((-2 * c)⁻¹ • (z * b)) * t = z := by
  have h2 := zmod_two_ne_zero hp2
  have hmul : (z * b) * t = (-2 * c) • z := by
    calc (z * b) * t = z * (t * b + b * t) := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hzt, zero_mul, zero_add]
      _ = z * ((-2 * c : ZMod p) : ℍ[ZMod p]) := by rw [hb]
      _ = ((-2 * c : ZMod p) : ℍ[ZMod p]) * z := (Quaternion.coe_commutes _ z).symm
      _ = (-2 * c) • z := Quaternion.coe_mul_eq_smul _ z
  rw [Algebra.smul_mul_assoc, hmul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (neg_ne_zero.mpr h2) hc), one_smul]

private lemma eq_span_of_pure_mem_ne_top {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {I : Submodule ℍ[ZMod p] ℍ[ZMod p]} (htop : I ≠ ⊤) {t : ℍ[ZMod p]}
    (ht_mem : t ∈ I) (ht_ne : t ≠ 0) (ht_re : t.re = 0) :
    I = Submodule.span ℍ[ZMod p] {t} := by
  refine le_antisymm (fun z hz ↦ ?_) ((Submodule.span_singleton_le_iff_mem t I).mpr ht_mem)
  rw [Submodule.mem_span_singleton]
  have hzt : z * t = 0 := by
    have h := mul_star_eq_zero_of_mem_ne_top hp2 htop hz ht_mem
    have hst : star t = -t := by ext <;> simp [ht_re]
    simpa [hst] using h
  have hcoord : t.imI ≠ 0 ∨ t.imJ ≠ 0 ∨ t.imK ≠ 0 := by
    by_contra hall; push Not at hall
    exact ht_ne (by ext <;> simp [ht_re, hall.1, hall.2.1, hall.2.2])
  rcases hcoord with hi | hj | hk
  · refine ⟨(-2 * t.imI)⁻¹ • (z * ⟨0, 1, 0, 0⟩), mul_eq_of_anticomm_zero hp2 hi hzt ?_⟩
    (ext <;> simp [ht_re]); ring
  · refine ⟨(-2 * t.imJ)⁻¹ • (z * ⟨0, 0, 1, 0⟩), mul_eq_of_anticomm_zero hp2 hj hzt ?_⟩
    (ext <;> simp [ht_re]); ring
  · refine ⟨(-2 * t.imK)⁻¹ • (z * ⟨0, 0, 0, 1⟩), mul_eq_of_anticomm_zero hp2 hk hzt ?_⟩
    (ext <;> simp [ht_re]); ring

/-- Every nontrivial proper left ideal `I` of `ℍ[ZMod p]` (for an odd prime `p`) is generated as a
left ideal by a nonzero pure imaginary quaternion `t` of reduced norm `0`. -/
lemma exists_pure_generator {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (I : NontrivialLeftIdeal p) :
    ∃ t : ℍ[ZMod p], t ∈ (I : Submodule ℍ[ZMod p] ℍ[ZMod p]) ∧ t ≠ 0 ∧ t.re = 0 ∧
      t.normSq = 0 ∧ (I : Submodule ℍ[ZMod p] ℍ[ZMod p]) = Submodule.span ℍ[ZMod p] {t} := by
  have h2 := zmod_two_ne_zero hp2
  obtain ⟨q, hq_mem, hq_ne⟩ := (I : Submodule ℍ[ZMod p] ℍ[ZMod p]).ne_bot_iff.mp I.2.1
  have hq_norm := normSq_eq_zero_of_mem_ne_top I.2.2 hq_mem
  suffices ∃ t : ℍ[ZMod p], t ∈ (I : Submodule ℍ[ZMod p] ℍ[ZMod p]) ∧ t ≠ 0 ∧ t.re = 0 by
    obtain ⟨t, ht_mem, ht_ne, ht_re⟩ := this
    exact ⟨t, ht_mem, ht_ne, ht_re, normSq_eq_zero_of_mem_ne_top I.2.2 ht_mem,
      eq_span_of_pure_mem_ne_top hp2 I.2.2 ht_mem ht_ne ht_re⟩
  by_cases hre : q.re = 0
  · exact ⟨q, hq_mem, hq_ne, hre⟩
  · let t₁ : ℍ[ZMod p] := ⟨q.imI, q.re, 0, 0⟩ * q
    let t₂ : ℍ[ZMod p] := ⟨q.imJ, 0, q.re, 0⟩ * q
    let t₃ : ℍ[ZMod p] := ⟨q.imK, 0, 0, q.re⟩ * q
    have hsum : t₁.imI + t₂.imJ + t₃.imK = 2 * q.re ^ 2 + q.normSq := by
      rw [Quaternion.normSq_def']; simp [t₁, t₂, t₃]; ring
    rw [hq_norm, add_zero] at hsum
    have hne_sum : t₁.imI + t₂.imJ + t₃.imK ≠ 0 := by
      rw [hsum]; exact mul_ne_zero h2 (pow_ne_zero 2 hre)
    have hnotall : t₁ ≠ 0 ∨ t₂ ≠ 0 ∨ t₃ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne_sum (by simp [hall.1, hall.2.1, hall.2.2])
    rcases hnotall with h1 | h2' | h3
    · exact ⟨t₁, I.1.smul_mem _ hq_mem, h1, by simp [t₁]; ring⟩
    · exact ⟨t₂, I.1.smul_mem _ hq_mem, h2', by simp [t₂]; ring⟩
    · exact ⟨t₃, I.1.smul_mem _ hq_mem, h3, by simp [t₃]; ring⟩

private lemma pure_mem_eq_smul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {I : Submodule ℍ[ZMod p] ℍ[ZMod p]} (htop : I ≠ ⊤) {t t' : ℍ[ZMod p]}
    (ht_mem : t ∈ I) (ht_ne : t ≠ 0) (ht_re : t.re = 0)
    (ht'_mem : t' ∈ I) (ht'_re : t'.re = 0) :
    ∃ a : ZMod p, a • t = t' := by
  have hprod : t' * t = 0 := by
    have h := mul_star_eq_zero_of_mem_ne_top hp2 htop ht'_mem ht_mem
    have hst : star t = -t := by ext <;> simp [ht_re]
    simpa [hst] using h
  have hi := congrArg QuaternionAlgebra.imI hprod
  have hj := congrArg QuaternionAlgebra.imJ hprod
  have hk := congrArg QuaternionAlgebra.imK hprod
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, ht_re, ht'_re,
    Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, zero_mul, mul_zero,
    zero_add, add_zero, zero_sub] at hi hj hk
  have hcoord : t.imI ≠ 0 ∨ t.imJ ≠ 0 ∨ t.imK ≠ 0 := by
    by_contra hall; push Not at hall
    exact ht_ne (by ext <;> simp [ht_re, hall.1, hall.2.1, hall.2.2])
  rcases hcoord with h1 | h2 | h3
  · refine ⟨t'.imI / t.imI, ?_⟩
    ext <;> simp [ht_re, ht'_re] <;> field_simp
    · linear_combination hk
    · linear_combination -hj
  · refine ⟨t'.imJ / t.imJ, ?_⟩
    ext <;> simp [ht_re, ht'_re] <;> field_simp
    · linear_combination -hk
    · linear_combination hi
  · refine ⟨t'.imK / t.imK, ?_⟩
    ext <;> simp [ht_re, ht'_re] <;> field_simp
    · linear_combination hj
    · linear_combination -hi

/-- Send `π : HurwitzPrimeAbove p` to the nontrivial left ideal `ℍ[ZMod p] ∙ modPRingHom p hp2 π`
of `ℍ[ZMod p]`. -/
def primeAboveToLeftIdeal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (π : HurwitzPrimeAbove p) : NontrivialLeftIdeal p :=
  ⟨Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π}, by
    have hp : p.Prime := Fact.out
    have hx_ne : modPRingHom p hp2 π ≠ 0 := by
      intro h0
      obtain ⟨β, hβ⟩ := (modPRingHom_eq_zero_iff p hp2 π).mp h0
      have hnorm := congrArg HurwitzQuaternion.normSq hβ
      rw [π.property, HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_intCast] at hnorm
      have hp_ge2 : (2 : ℤ) ≤ p := Int.ofNat_le.mpr hp.two_le
      have hβ_nn := HurwitzQuaternion.normSq_nonneg β
      by_cases hβ0 : β.normSq = 0
      · rw [hβ0, mul_zero] at hnorm; omega
      · have : 1 ≤ β.normSq := by omega
        nlinarith
    have hx_norm : (modPRingHom p hp2 π).normSq = 0 := by
      rw [normSq_modPRingHom, π.property, Int.cast_natCast, ZMod.natCast_self]
    refine ⟨fun hbot ↦ hx_ne ?_, fun htop ↦ ?_⟩
    · exact (Submodule.mem_bot ℍ[ZMod p]).mp (hbot ▸ Submodule.mem_span_singleton_self _)
    · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top :
        (1 : ℍ[ZMod p]) ∈ _)
      have hn : (1 : ℍ[ZMod p]).normSq = (r * modPRingHom p hp2 π).normSq :=
        congrArg Quaternion.normSq hr.symm
      rw [map_one, map_mul, hx_norm, mul_zero] at hn; exact one_ne_zero hn⟩

/-- Map sending a left-associate prime class `⟦π⟧ : HurwitzPrimeClass p` to the nontrivial left
ideal `ℍ[ZMod p] ∙ modPRingHom p hp2 π`. -/
def hurwitzPrimeClassToLeftIdeal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzPrimeClass p → NontrivialLeftIdeal p :=
  Quotient.lift (primeAboveToLeftIdeal hp2) (by
    rintro π₁ π₂ ⟨u, hu, hu_eq⟩
    ext x
    simp only [primeAboveToLeftIdeal, Submodule.mem_span_singleton]
    have hu_mod : IsUnit (modPRingHom p hp2 u) := hu.map (modPRingHom p hp2)
    obtain ⟨v, hv⟩ := hu_mod
    have hx₂ : modPRingHom p hp2 (π₂ : HurwitzQuaternion) =
        ↑v * modPRingHom p hp2 (π₁ : HurwitzQuaternion) := by rw [hu_eq, map_mul, hv]
    rw [hx₂]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨r * ↑v⁻¹, by
      calc (r * ↑v⁻¹) * (↑v * modPRingHom p hp2 π₁)
          = r * ((↑v⁻¹ * ↑v) * modPRingHom p hp2 π₁) := by simp only [mul_assoc]
        _ = x := by rw [v.inv_mul, one_mul]; exact hr⟩,
      fun ⟨r, hr⟩ ↦ ⟨r * ↑v, by
        change (r * ↑v) * modPRingHom p hp2 π₁ = x; rw [mul_assoc]; exact hr⟩⟩)

/-- Canonical bijection `Π_p ≃ ℐ_p` between left-associate Hurwitz prime classes above an odd
prime `p` and nontrivial proper left ideals of `ℍ[ZMod p]`, sending `⟦π⟧` to
`ℍ[ZMod p] ∙ modPRingHom p hp2 π`. -/
noncomputable def hurwitzPrimeClassEquivLeftIdeal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzPrimeClass p ≃ NontrivialLeftIdeal p :=
  Equiv.ofBijective (hurwitzPrimeClassToLeftIdeal hp2) ⟨by
    intro c₁ c₂ h
    refine Quotient.inductionOn₂ c₁ c₂ (fun π₁ π₂ h ↦ ?_) h
    have hp : p.Prime := Fact.out
    have hmem : modPRingHom p hp2 π₂ ∈
        Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π₁} := by
      have heq := congrArg Subtype.val h
      change modPRingHom p hp2 π₂ ∈ (hurwitzPrimeClassToLeftIdeal hp2 ⟦π₁⟧ :
        Submodule ℍ[ZMod p] ℍ[ZMod p])
      rw [heq]; exact Submodule.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    have hprod0 : modPRingHom p hp2 ((π₂ : HurwitzQuaternion) * star (π₁ : HurwitzQuaternion)) =
        0 := by
      rw [map_mul, modPRingHom_star, ← hr]
      change (r * modPRingHom p hp2 π₁) * star (modPRingHom p hp2 π₁) = 0
      rw [mul_assoc, Quaternion.self_mul_star, normSq_modPRingHom, π₁.property,
        Int.cast_natCast, ZMod.natCast_self, Quaternion.coe_zero, mul_zero]
    obtain ⟨u, hu⟩ := (modPRingHom_eq_zero_iff p hp2 _).mp hprod0
    have hu1 : u.normSq = 1 := by
      have hn := congrArg HurwitzQuaternion.normSq hu
      rw [HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_star, π₂.property, π₁.property,
        HurwitzQuaternion.normSq_mul, HurwitzQuaternion.normSq_intCast] at hn
      have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos; nlinarith
    rw [HurwitzPrimeClass.mk_eq_mk_iff]
    refine ⟨u, (HurwitzQuaternion.isUnit_iff_normSq_eq_one u).mpr hu1, ?_⟩
    have hmul : ((p : ℤ) : HurwitzQuaternion) * (π₂ : HurwitzQuaternion) =
        ((p : ℤ) : HurwitzQuaternion) * (u * (π₁ : HurwitzQuaternion)) := by
      calc ((p : ℤ) : HurwitzQuaternion) * (π₂ : HurwitzQuaternion)
          = (π₂ : HurwitzQuaternion) * (star (π₁ : HurwitzQuaternion) * π₁) := by
              rw [HurwitzQuaternion.star_mul_self, π₁.property, intCast_mul_comm]
        _ = ((π₂ : HurwitzQuaternion) * star (π₁ : HurwitzQuaternion)) * π₁ :=
              (mul_assoc _ _ _).symm
        _ = ((p : ℤ) : HurwitzQuaternion) * (u * π₁) := by rw [hu, mul_assoc]
    exact TauCeti.GaussThreeSquares.mul_left_cancel_hurwitz
      (TauCeti.GaussThreeSquares.intCast_ne_zero (Int.natCast_ne_zero.mpr hp.ne_zero)) hmul,
    by
      intro I
      have hp : p.Prime := Fact.out
      obtain ⟨t, ht_mem, ht_ne, ht_re, ht_norm, hI_eq⟩ := exists_pure_generator hp2 I
      set v := zmodLift p t
      have hv_mod : modPRingHom p hp2 v = t := modPRingHom_zmodLift hp2 t
      have hv_ndvd : ¬ (((p : ℤ) : HurwitzQuaternion) ∣ v) := by
        rw [← modPRingHom_eq_zero_iff p hp2, hv_mod]; exact ht_ne
      have hv_dvd : (p : ℤ) ∣ v.normSq := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← normSq_modPRingHom p hp2, hv_mod, ht_norm]
      obtain ⟨v', d, hd_eq, hv_fact, _⟩ := exists_right_factor_of_prime_dvd_normSq hp hv_dvd hv_ndvd
      let π : HurwitzPrimeAbove p := ⟨d, hd_eq⟩
      refine ⟨⟦π⟧, NontrivialLeftIdeal.ext ?_⟩
      change (primeAboveToLeftIdeal hp2 π : Submodule ℍ[ZMod p] ℍ[ZMod p]) =
        (I : Submodule ℍ[ZMod p] ℍ[ZMod p])
      have ht_in : t ∈ (primeAboveToLeftIdeal hp2 π : Submodule ℍ[ZMod p] ℍ[ZMod p]) := by
        change t ∈ Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π}
        rw [Submodule.mem_span_singleton]; refine ⟨modPRingHom p hp2 v', ?_⟩
        change modPRingHom p hp2 v' * modPRingHom p hp2 d = t
        rw [← map_mul, ← hv_fact, hv_mod]
      exact (eq_span_of_pure_mem_ne_top hp2 (primeAboveToLeftIdeal hp2 π).2.2
        ht_in ht_ne ht_re).trans hI_eq.symm⟩

/-- Action of `hurwitzPrimeClassEquivLeftIdeal` on a class representative `⟦π⟧`. -/
@[simp, grind =] theorem coe_hurwitzPrimeClassEquivLeftIdeal_mk {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (π : HurwitzPrimeAbove p) :
    ((hurwitzPrimeClassEquivLeftIdeal hp2 ⟦π⟧ : NontrivialLeftIdeal p) :
      Submodule ℍ[ZMod p] ℍ[ZMod p]) =
      Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π} := rfl

/-- Predicate on `Projectivization (ZMod p) (Fin 3 → ZMod p)` cutting out the smooth projective
conic `x^2 + y^2 + z^2 = 0`. -/
def IsOnConic {p : ℕ} [Fact p.Prime] (c : Projectivization (ZMod p) (Fin 3 → ZMod p)) : Prop :=
  Projectivization.lift
    (fun v : {v : Fin 3 → ZMod p // v ≠ 0} ↦ v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 0)
    (fun a b t h ↦ by
      have ht : t ≠ 0 := fun ht0 ↦ a.2 (by simp [h, ht0])
      have hcalc : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 =
          t ^ 2 * (b.1 0 ^ 2 + b.1 1 ^ 2 + b.1 2 ^ 2) := by
        have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
        simp only [Pi.smul_apply, smul_eq_mul] at h0 h1 h2
        rw [h0, h1, h2]; ring
      exact propext ⟨fun ha ↦ (mul_eq_zero.mp (hcalc ▸ ha)).resolve_left (pow_ne_zero 2 ht),
        fun hb ↦ by rw [hcalc, hb, mul_zero]⟩) c

/-- Evaluation of `IsOnConic` on `Projectivization.mk (ZMod p) v hv`. -/
@[simp, grind =] theorem isOnConic_mk {p : ℕ} [Fact p.Prime] {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    IsOnConic (Projectivization.mk (ZMod p) v hv) ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := Iff.rfl

/-- Decidability of `IsOnConic`. -/
instance instDecidablePredIsOnConic {p : ℕ} [Fact p.Prime] :
    DecidablePred (IsOnConic (p := p)) :=
  fun c ↦ Quotient.recOnSubsingleton' c fun v ↦
    inferInstanceAs (Decidable (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 0))

/-- The projective conic `C_p = {[x : y : z] ∈ ℙ^2(𝔽_p) | x^2 + y^2 + z^2 = 0}`. -/
def ProjectiveConic (p : ℕ) [Fact p.Prime] : Type :=
  {c : Projectivization (ZMod p) (Fin 3 → ZMod p) // IsOnConic c}

/-- Coercion from `ProjectiveConic p` to `Projectivization (ZMod p) (Fin 3 → ZMod p)`. -/
instance instCoeProjectiveConic (p : ℕ) [Fact p.Prime] :
    CoeOut (ProjectiveConic p) (Projectivization (ZMod p) (Fin 3 → ZMod p)) :=
  ⟨Subtype.val⟩

/-- Extensionality for `ProjectiveConic p`. -/
@[ext] theorem ProjectiveConic.ext {p : ℕ} [Fact p.Prime] {c₁ c₂ : ProjectiveConic p}
    (h : (c₁ : Projectivization (ZMod p) (Fin 3 → ZMod p)) =
      (c₂ : Projectivization (ZMod p) (Fin 3 → ZMod p))) : c₁ = c₂ :=
  Subtype.ext h

private lemma projSetoid_r_iff {p : ℕ} [Fact p.Prime]
    (u v : {w : Fin 3 → ZMod p // w ≠ 0}) :
    (projectivizationSetoid (ZMod p) (Fin 3 → ZMod p)).r u v ↔
      ∃ a : ZMod p, a ≠ 0 ∧ a • v.1 = u.1 := by
  change (∃ a : (ZMod p)ˣ, a • v.1 = u.1) ↔ _
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, a.ne_zero, ha⟩, fun ⟨a, ha0, ha⟩ ↦ ⟨Units.mk0 a ha0, ha⟩⟩

/-- Decidable equality on `ProjectiveConic p`. -/
instance instDecidableEqProjectiveConic (p : ℕ) [Fact p.Prime] :
    DecidableEq (ProjectiveConic p) :=
  let _ : DecidableRel (projectivizationSetoid (ZMod p) (Fin 3 → ZMod p)).r :=
    fun u v ↦ decidable_of_iff (∃ a : ZMod p, a ≠ 0 ∧ a • v.1 = u.1)
      (by exact (projSetoid_r_iff u v).symm)
  let _ : DecidableEq (Projectivization (ZMod p) (Fin 3 → ZMod p)) := Quotient.decidableEq
  inferInstanceAs
    (DecidableEq {c : Projectivization (ZMod p) (Fin 3 → ZMod p) // IsOnConic c})

/-- Finite-type structure on `ProjectiveConic p`. -/
instance instFintypeProjectiveConic (p : ℕ) [Fact p.Prime] : Fintype (ProjectiveConic p) :=
  let _ : DecidableRel (projectivizationSetoid (ZMod p) (Fin 3 → ZMod p)).r :=
    fun u v ↦ decidable_of_iff (∃ a : ZMod p, a ≠ 0 ∧ a • v.1 = u.1)
      (by exact (projSetoid_r_iff u v).symm)
  let _ : Fintype (Projectivization (ZMod p) (Fin 3 → ZMod p)) := Quotient.fintype _
  Subtype.fintype IsOnConic

/-- Embed a 3-vector `v : Fin 3 → ZMod p` as the pure imaginary quaternion `⟨0, v 0, v 1, v 2⟩`. -/
def pureVecToQuat {p : ℕ} (v : Fin 3 → ZMod p) : ℍ[ZMod p] := ⟨0, v 0, v 1, v 2⟩

/-- Extract the 3 imaginary coordinates `![t.imI, t.imJ, t.imK]` of `t : ℍ[ZMod p]`. -/
def pureQuatToVec {p : ℕ} (t : ℍ[ZMod p]) : Fin 3 → ZMod p := ![t.imI, t.imJ, t.imK]

private lemma pureVecToQuat_ne_zero {p : ℕ} {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    pureVecToQuat v ≠ 0 := by
  intro h0; apply hv; ext i; fin_cases i
  · exact congrArg QuaternionAlgebra.imI h0
  · exact congrArg QuaternionAlgebra.imJ h0
  · exact congrArg QuaternionAlgebra.imK h0

private lemma pureVecToQuat_ideal_nontrivial {p : ℕ} [Fact p.Prime] {v : Fin 3 → ZMod p}
    (hv : v ≠ 0) (hc : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0) :
    Submodule.span ℍ[ZMod p] {pureVecToQuat v} ≠ ⊥ ∧
      Submodule.span ℍ[ZMod p] {pureVecToQuat v} ≠ ⊤ := by
  have ht_ne : pureVecToQuat v ≠ 0 := pureVecToQuat_ne_zero hv
  have ht_norm : (pureVecToQuat v).normSq = 0 := by
    rw [Quaternion.normSq_def']; simpa [pureVecToQuat] using hc
  refine ⟨fun hbot ↦ ht_ne ((Submodule.mem_bot ℍ[ZMod p]).mp
    (hbot ▸ Submodule.mem_span_singleton_self _)), fun htop ↦ ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (htop ▸ Submodule.mem_top :
    (1 : ℍ[ZMod p]) ∈ _)
  have hn : (1 : ℍ[ZMod p]).normSq = (r * pureVecToQuat v).normSq :=
    congrArg Quaternion.normSq hr.symm
  rw [map_one, map_mul, ht_norm, mul_zero] at hn; exact one_ne_zero hn

private lemma span_pureVec_eq_of_smul {p : ℕ} [Fact p.Prime]
    (a b : {v : Fin 3 → ZMod p // v ≠ 0}) (r : ZMod p) (h : r • b.1 = a.1) :
    Submodule.span ℍ[ZMod p] {pureVecToQuat a.1} =
      Submodule.span ℍ[ZMod p] {pureVecToQuat b.1} := by
  have hr0 : r ≠ 0 := fun h0 ↦ a.2 (by simp [← h, h0])
  have hsmul : pureVecToQuat a.1 = r • pureVecToQuat b.1 := by
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    ext <;> simp [pureVecToQuat, ← h0, ← h1, ← h2]
  rw [hsmul]; ext x; simp only [Submodule.mem_span_singleton]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨r • q, by
    change (r • q) * pureVecToQuat b.1 = x
    rw [Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm]; exact hq⟩,
    fun ⟨q, hq⟩ ↦ ⟨r⁻¹ • q, by
      change (r⁻¹ • q) * (r • pureVecToQuat b.1) = x
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hr0, one_smul]; exact hq⟩⟩

/-- Canonical bijection `ℐ_p ≃ C_p` sending a nontrivial left ideal `I` of `ℍ[ZMod p]` to the
projective coordinates of its unique trace-zero line. -/
noncomputable def nontrivialLeftIdealEquivConic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    NontrivialLeftIdeal p ≃ ProjectiveConic p where
  toFun I :=
    let t := (exists_pure_generator hp2 I).choose
    have ht := (exists_pure_generator hp2 I).choose_spec
    have hv_ne : pureQuatToVec t ≠ 0 := fun h0 ↦ ht.2.1 (by
      ext <;> [exact ht.2.2.1; exact congrFun h0 0; exact congrFun h0 1; exact congrFun h0 2])
    ⟨Projectivization.mk (ZMod p) (pureQuatToVec t) hv_ne, by
      rw [isOnConic_mk]; have hn := ht.2.2.2.1
      rw [Quaternion.normSq_def', ht.2.2.1] at hn; simpa [pureQuatToVec] using hn⟩
  invFun c :=
    ⟨Projectivization.lift
      (fun v : {v : Fin 3 → ZMod p // v ≠ 0} ↦ Submodule.span ℍ[ZMod p] {pureVecToQuat v.1})
      (fun a b r hr ↦ by exact span_pureVec_eq_of_smul a b r hr.symm) c.1, by
      rcases c with ⟨c₀, hc₀⟩
      induction c₀ using Projectivization.ind with
      | h v hv =>
        simp only [Projectivization.lift_mk]
        exact pureVecToQuat_ideal_nontrivial hv ((isOnConic_mk hv).mp hc₀)⟩
  left_inv I := by
    ext x; set t := (exists_pure_generator hp2 I).choose
    obtain ⟨_, _, ht_re, _, hI_eq⟩ := (exists_pure_generator hp2 I).choose_spec
    have hpt : pureVecToQuat (pureQuatToVec t) = t := by
      ext
      · exact ht_re.symm
      · rfl
      · rfl
      · rfl
    change x ∈ Submodule.span ℍ[ZMod p] {pureVecToQuat (pureQuatToVec t)} ↔ x ∈ I.1
    rw [hpt, ← hI_eq]
  right_inv c := by
    rcases c with ⟨c₀, hc₀⟩
    induction c₀ using Projectivization.ind with
    | h v hv =>
      apply ProjectiveConic.ext
      set I₀ : NontrivialLeftIdeal p :=
        ⟨Submodule.span ℍ[ZMod p] {pureVecToQuat v},
          pureVecToQuat_ideal_nontrivial hv ((isOnConic_mk hv).mp hc₀)⟩
      set t := (exists_pure_generator hp2 I₀).choose
      obtain ⟨ht_mem, ht_ne, ht_re, _, _⟩ := (exists_pure_generator hp2 I₀).choose_spec
      have hv_mem : pureVecToQuat v ∈ (I₀ : Submodule ℍ[ZMod p] ℍ[ZMod p]) :=
        Submodule.mem_span_singleton_self _
      obtain ⟨a, ha⟩ := pure_mem_eq_smul hp2 I₀.2.2 ht_mem ht_ne ht_re hv_mem rfl
      have ha0 : a ≠ 0 := fun h0 ↦
        pureVecToQuat_ne_zero hv (by simpa [h0] using ha.symm)
      change Projectivization.mk (ZMod p) (pureQuatToVec t) _ =
        Projectivization.mk (ZMod p) v hv
      symm
      refine Quotient.sound ⟨Units.mk0 a ha0, ?_⟩
      ext i; fin_cases i
      · simpa [pureQuatToVec, pureVecToQuat] using congrArg QuaternionAlgebra.imI ha
      · simpa [pureQuatToVec, pureVecToQuat] using congrArg QuaternionAlgebra.imJ ha
      · simpa [pureQuatToVec, pureVecToQuat] using congrArg QuaternionAlgebra.imK ha

/-- Canonical bijection `Π_p ≃ C_p` between left-associate Hurwitz prime classes above an odd
prime `p` and the projective conic `x^2 + y^2 + z^2 = 0` in `ℙ^2(𝔽_p)`, sending `⟦π⟧` to the
unique trace-zero line inside `ℍ[ZMod p] ∙ modPRingHom p hp2 π`. -/
noncomputable def hurwitzPrimeClassEquivConic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    HurwitzPrimeClass p ≃ ProjectiveConic p :=
  (hurwitzPrimeClassEquivLeftIdeal hp2).trans (nontrivialLeftIdealEquivConic hp2)

/-- Characterization of `hurwitzPrimeClassEquivConic`: `hurwitzPrimeClassEquivConic hp2 ⟦π⟧`
equals a conic point `⟨Projectivization.mk (ZMod p) v hv, hc⟩` if and only if the pure quaternion
`⟨0, v 0, v 1, v 2⟩` lies in `ℍ[ZMod p] ∙ modPRingHom p hp2 π`. -/
theorem hurwitzPrimeClassEquivConic_mk_eq_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (π : HurwitzPrimeAbove p) {v : Fin 3 → ZMod p} (hv : v ≠ 0)
    (hc : IsOnConic (Projectivization.mk (ZMod p) v hv)) :
    hurwitzPrimeClassEquivConic hp2 ⟦π⟧ = ⟨Projectivization.mk (ZMod p) v hv, hc⟩ ↔
      (⟨0, v 0, v 1, v 2⟩ : ℍ[ZMod p]) ∈
        Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π} := by
  have heq : (hurwitzPrimeClassEquivConic hp2 ⟦π⟧ =
      (⟨Projectivization.mk (ZMod p) v hv, hc⟩ : ProjectiveConic p)) ↔
      hurwitzPrimeClassEquivLeftIdeal hp2 ⟦π⟧ =
        (nontrivialLeftIdealEquivConic hp2).symm
          (⟨Projectivization.mk (ZMod p) v hv, hc⟩ : ProjectiveConic p) := by
    rw [hurwitzPrimeClassEquivConic, Equiv.trans_apply]
    exact (Equiv.eq_symm_apply _).symm
  rw [heq, NontrivialLeftIdeal.ext_iff]
  change Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π} =
    Submodule.span ℍ[ZMod p] {pureVecToQuat v} ↔
    pureVecToQuat v ∈ Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π}
  have hv_ne : pureVecToQuat v ≠ 0 := pureVecToQuat_ne_zero hv
  refine ⟨fun h ↦ h ▸ Submodule.mem_span_singleton_self _, fun hmem ↦ ?_⟩
  exact eq_span_of_pure_mem_ne_top hp2 (primeAboveToLeftIdeal hp2 π).2.2 hmem hv_ne rfl

/-- The projective conic `ProjectiveConic p` over `ZMod p` for an odd prime `p` has cardinality
`p + 1`. -/
theorem card_projectiveConic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Fintype.card (ProjectiveConic p) = p + 1 := by
  rw [← Fintype.card_congr (hurwitzPrimeClassEquivConic hp2),
    card_hurwitzPrimeClass_of_odd_prime Fact.out hp2]

/-- The `3 × 3` matrix `φ_{ξ,p}` over `ZMod p` representing conjugation `(ξ_p)⁻¹ t ξ_p` on pure
imaginary quaternions in `ℍ[ZMod p]` when `ξ` has reduced norm `q`. -/
def phiMatrix (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (ξ : HurwitzQuaternion) :
    Matrix (Fin 3) (Fin 3) (ZMod p) :=
  let ξp := modPRingHom p hp2 ξ
  let a := ξp.re; let b := ξp.imI; let c := ξp.imJ; let d := ξp.imK
  (q : ZMod p)⁻¹ • Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
    | 0, 1 => 2 * a * d + 2 * b * c
    | 0, 2 => -2 * a * c + 2 * b * d
    | 1, 0 => -2 * a * d + 2 * b * c
    | 1, 1 => a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2
    | 1, 2 => 2 * a * b + 2 * c * d
    | 2, 0 => 2 * a * c + 2 * b * d
    | 2, 1 => -2 * a * b + 2 * c * d
    | 2, 2 => a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2

/-- The `(i, j)` entry of `phiMatrix p q hp2 ξ`. -/
@[simp, grind =] theorem phiMatrix_apply (p q : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ξ : HurwitzQuaternion) (i j : Fin 3) :
    phiMatrix p q hp2 ξ i j =
      let ξp := modPRingHom p hp2 ξ
      let a := ξp.re; let b := ξp.imI; let c := ξp.imJ; let d := ξp.imK
      (q : ZMod p)⁻¹ *
        match i, j with
        | 0, 0 => a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2
        | 0, 1 => 2 * a * d + 2 * b * c
        | 0, 2 => -2 * a * c + 2 * b * d
        | 1, 0 => -2 * a * d + 2 * b * c
        | 1, 1 => a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2
        | 1, 2 => 2 * a * b + 2 * c * d
        | 2, 0 => 2 * a * c + 2 * b * d
        | 2, 1 => -2 * a * b + 2 * c * d
        | 2, 2 => a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2 := rfl

/-- The quadratic factor `f_{ξ,p}(X) = X^2 + (2 - Tr(ξ)^2 / q) X + 1` of the characteristic
polynomial of `phiMatrix p q hp2 ξ`. -/
noncomputable def charQuadPoly (p q : ℕ) (ξ : HurwitzQuaternion) : Polynomial (ZMod p) :=
  Polynomial.X ^ 2 +
    Polynomial.C (2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹) * Polynomial.X + 1

/-- Defining formula for `charQuadPoly`. -/
theorem charQuadPoly_def (p q : ℕ) (ξ : HurwitzQuaternion) :
    charQuadPoly p q ξ =
      Polynomial.X ^ 2 +
        Polynomial.C (2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * (q : ZMod p)⁻¹) * Polynomial.X + 1 := rfl

/-- Pure-quaternion conjugation identity: `(q : ZMod p)⁻¹ • (star ξ_p * ⟨0, v_0, v_1, v_2⟩ * ξ_p)`
is pure imaginary with coordinates `phiMatrix p q hp2 ξ *ᵥ v`. -/
theorem pure_conj_eq_phiMatrix_mulVec {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ξ : HurwitzQuaternion) (v : Fin 3 → ZMod p) :
    (q : ZMod p)⁻¹ •
        (star (modPRingHom p hp2 ξ) * ⟨0, v 0, v 1, v 2⟩ * modPRingHom p hp2 ξ) =
      ⟨0, (phiMatrix p q hp2 ξ *ᵥ v) 0, (phiMatrix p q hp2 ξ *ᵥ v) 1,
        (phiMatrix p q hp2 ξ *ᵥ v) 2⟩ := by
  ext <;>
    simp [-mul_eq_zero, -inv_eq_zero, phiMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;>
    ring

/-- Intertwining identity `ξ_p * ⟨0, (φ_{ξ,p} v)_0, ...⟩ = ⟨0, v_0, v_1, v_2⟩ * ξ_p` when `ξ` has
prime reduced norm `q ≠ p`. -/
theorem modPRingHom_mul_phiMatrix_mulVec {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) {ξ : HurwitzQuaternion} (hξ : ξ.normSq = (q : ℤ)) (v : Fin 3 → ZMod p) :
    modPRingHom p hp2 ξ *
        ⟨0, (phiMatrix p q hp2 ξ *ᵥ v) 0, (phiMatrix p q hp2 ξ *ᵥ v) 1,
          (phiMatrix p q hp2 ξ *ᵥ v) 2⟩ =
      ⟨0, v 0, v 1, v 2⟩ * modPRingHom p hp2 ξ := by
  have hq0 := zmod_prime_ne_zero (p := p) hq hpq
  rw [← pure_conj_eq_phiMatrix_mulVec hp2 ξ v, Algebra.mul_smul_comm, ← mul_assoc, ← mul_assoc,
    Quaternion.self_mul_star, normSq_modPRingHom, hξ, Int.cast_natCast,
    Quaternion.coe_mul_eq_smul, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hq0, one_smul]

/-- When `ξ` is congruent to a rational integer modulo `p` and `ξ.normSq = q` (`p ≠ q`),
`phiMatrix p q hp2 ξ` is the `3 × 3` identity matrix. -/
theorem phiMatrix_eq_one_of_congruentToIntMod {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) {ξ : HurwitzQuaternion} (hξ : ξ.normSq = (q : ℤ))
    (hcong : CongruentToIntMod p ξ) :
    phiMatrix p q hp2 ξ = 1 := by
  have hq0 := zmod_prime_ne_zero (p := p) hq hpq
  obtain ⟨hi, hj, hk⟩ := (congruentToIntMod_iff_modPRingHom_im p hp2 ξ).mp hcong
  have hnorm : (modPRingHom p hp2 ξ).re ^ 2 = (q : ZMod p) := by
    have hn := normSq_modPRingHom p hp2 ξ
    rw [Quaternion.normSq_def', hi, hj, hk, hξ] at hn
    simpa using hn
  have hre : ((ξ.a : ZMod p) + (ξ.d : ZMod p) / 2) ^ 2 = (q : ZMod p) := hnorm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phiMatrix_apply, hi, hj, hk, hre, inv_mul_cancel₀ hq0]

/-- The characteristic polynomial of `phiMatrix p q hp2 ξ` equals `(X - 1) * charQuadPoly p q ξ`
whenever `p ≠ 2` and `q ≠ p` are primes and `ξ.normSq = q`. -/
theorem charpoly_phiMatrix {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) :
    (phiMatrix p q hp2 ξ).charpoly = (Polynomial.X - 1) * charQuadPoly p q ξ := by
  have hq0 := zmod_prime_ne_zero (p := p) hq hpq
  set ξp := modPRingHom p hp2 ξ
  set a := ξp.re; set b := ξp.imI; set c := ξp.imJ; set d := ξp.imK
  set s : ZMod p := (q : ZMod p)
  have hs_norm : s = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    have hn := (normSq_modPRingHom p hp2 ξ).symm
    rw [hξ, Int.cast_natCast, Quaternion.normSq_def'] at hn
    exact hn
  have htr : ((tr ξ : ℤ) : ZMod p) = 2 * a := (two_mul_re_modPRingHom p hp2 ξ).symm
  let A : Matrix (Fin 3) (Fin 3) (ZMod p)[X] := C s • Matrix.charmatrix (phiMatrix p q hp2 ξ)
  have hAdet : A.det = C s ^ 3 * (phiMatrix p q hp2 ξ).charpoly := by
    rw [Matrix.charpoly, Matrix.det_smul, Fintype.card_fin]
  have hdiag : ∀ i : Fin 3,
      A i i = C s * X - C (s * phiMatrix p q hp2 ξ i i) := fun i ↦ by
    simp only [A, Matrix.smul_apply, Matrix.charmatrix_apply_eq, smul_eq_mul, mul_sub, C_mul]
  have hoff : ∀ i j : Fin 3, i ≠ j →
      A i j = -C (s * phiMatrix p q hp2 ξ i j) := fun i j hij ↦ by
    simp only [A, Matrix.smul_apply, Matrix.charmatrix_apply_ne _ _ _ hij, smul_eq_mul,
      mul_neg, C_mul]
  have hA00 : A 0 0 = C s * X - C (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) := by
    rw [hdiag 0]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA01 : A 0 1 = -C (2 * a * d + 2 * b * c) := by
    rw [hoff 0 1 (by decide)]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA02 : A 0 2 = -C (-2 * a * c + 2 * b * d) := by
    rw [hoff 0 2 (by decide)]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA10 : A 1 0 = -C (-2 * a * d + 2 * b * c) := by
    rw [hoff 1 0 (by decide)]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA11 : A 1 1 = C s * X - C (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) := by
    rw [hdiag 1]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA12 : A 1 2 = -C (2 * a * b + 2 * c * d) := by
    rw [hoff 1 2 (by decide)]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA20 : A 2 0 = -C (2 * a * c + 2 * b * d) := by
    rw [hoff 2 0 (by decide)]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA21 : A 2 1 = -C (-2 * a * b + 2 * c * d) := by
    rw [hoff 2 1 (by decide)]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hA22 : A 2 2 = C s * X - C (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) := by
    rw [hdiag 2]; simp [phiMatrix_apply, s, a, b, c, d, ξp, mul_inv_cancel_left₀ hq0]
  have hrhs : C s ^ 3 * ((X - 1) * charQuadPoly p q ξ) =
      (C s * X - C s) *
        (C s ^ 2 * X ^ 2 + C (2 * s ^ 2 - s * ((tr ξ : ℤ) : ZMod p) ^ 2) * X + C s ^ 2) := by
    have hmid : C s ^ 2 * C (2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * s⁻¹) =
        C (2 * s ^ 2 - s * ((tr ξ : ℤ) : ZMod p) ^ 2) := by
      rw [← C_pow, ← C_mul]; congr 1; field_simp
    calc C s ^ 3 * ((X - 1) * charQuadPoly p q ξ)
        = (C s * (X - 1)) * (C s ^ 2 * charQuadPoly p q ξ) := by ring
      _ = (C s * X - C s) *
            (C s ^ 2 * X ^ 2 + (C s ^ 2 * C (2 - ((tr ξ : ℤ) : ZMod p) ^ 2 * s⁻¹)) * X +
              C s ^ 2) := by rw [charQuadPoly_def]; ring
      _ = _ := by rw [hmid]
  apply mul_left_cancel₀ (pow_ne_zero 3 (C_ne_zero.mpr hq0))
  rw [← hAdet, hrhs, Matrix.det_fin_three, hA00, hA01, hA02, hA10, hA11, hA12, hA20, hA21, hA22,
    htr, hs_norm]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

/-- Multiplicative inverse identity `phiMatrix p q hp2 ξ * phiMatrix p q hp2 (star ξ) = 1`. -/
theorem phiMatrix_mul_star {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q)
    {ξ : HurwitzQuaternion} (hξ : ξ.normSq = (q : ℤ)) :
    phiMatrix p q hp2 ξ * phiMatrix p q hp2 (star ξ) = 1 := by
  have hq0 := zmod_prime_ne_zero (p := p) hq hpq
  have hm : ∀ v : Fin 3 → ZMod p,
      (phiMatrix p q hp2 ξ * phiMatrix p q hp2 (star ξ)) *ᵥ v = v := by
    intro v
    rw [← Matrix.mulVec_mulVec]
    set w := phiMatrix p q hp2 (star ξ) *ᵥ v
    have h1 := pure_conj_eq_phiMatrix_mulVec (q := q) hp2 (star ξ) v
    rw [modPRingHom_star, star_star] at h1
    have h2 := pure_conj_eq_phiMatrix_mulVec (q := q) hp2 ξ w
    rw [← h1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← mul_assoc, ← mul_assoc,
      Quaternion.star_mul_self, mul_assoc _ _ (modPRingHom p hp2 ξ), Quaternion.star_mul_self,
      normSq_modPRingHom, hξ, Int.cast_natCast, Quaternion.coe_mul_eq_smul, smul_mul_assoc,
      ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, smul_smul, smul_smul, smul_smul]
      at h2
    have hunit : (q : ZMod p)⁻¹ * (q : ZMod p)⁻¹ * (q : ZMod p) * (q : ZMod p) = 1 := by
      field_simp
    rw [hunit, one_smul] at h2
    ext i; fin_cases i
    · exact (congrArg QuaternionAlgebra.imI h2).symm
    · exact (congrArg QuaternionAlgebra.imJ h2).symm
    · exact (congrArg QuaternionAlgebra.imK h2).symm
  ext i j
  have h := congrFun (hm (Pi.single j 1)) i
  rw [Matrix.mulVec_single] at h
  simp only [op_smul_eq_smul, one_smul, Pi.single_apply] at h
  rw [Matrix.one_apply]
  exact h

/-- `phiMatrix` preserves the ternary sum-of-three-squares quadratic form
`v_0^2 + v_1^2 + v_2^2`. -/
theorem sum_sq_phiMatrix_mulVec {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) {ξ : HurwitzQuaternion} (hξ : ξ.normSq = (q : ℤ)) (v : Fin 3 → ZMod p) :
    (phiMatrix p q hp2 ξ *ᵥ v) 0 ^ 2 + (phiMatrix p q hp2 ξ *ᵥ v) 1 ^ 2 +
        (phiMatrix p q hp2 ξ *ᵥ v) 2 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have hq0 := zmod_prime_ne_zero (p := p) hq hpq
  have h := congrArg Quaternion.normSq (pure_conj_eq_phiMatrix_mulVec (q := q) hp2 ξ v).symm
  rw [Quaternion.normSq_smul, map_mul, map_mul, Quaternion.normSq_star, normSq_modPRingHom,
    hξ, Int.cast_natCast] at h
  simp only [Quaternion.normSq_def', zero_pow (by decide : 2 ≠ 0), zero_add] at h
  calc (phiMatrix p q hp2 ξ *ᵥ v) 0 ^ 2 + (phiMatrix p q hp2 ξ *ᵥ v) 1 ^ 2 +
          (phiMatrix p q hp2 ξ *ᵥ v) 2 ^ 2
      = (q : ZMod p)⁻¹ ^ 2 * ((q : ZMod p) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (q : ZMod p)) := h
    _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by field_simp

/-- Injectivity of the linear map `Matrix.mulVecLin (phiMatrix p q hp2 ξ)` on `(ZMod p)^3`. -/
lemma mulVecLin_phiMatrix_injective {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) {ξ : HurwitzQuaternion} (hξ : ξ.normSq = (q : ℤ)) :
    Function.Injective (Matrix.mulVecLin (phiMatrix p q hp2 ξ)) := by
  intro u v h
  have hstar : phiMatrix p q hp2 (star ξ) * phiMatrix p q hp2 ξ = 1 := by
    simpa only [star_star] using
      phiMatrix_mul_star hp2 hq hpq (ξ := star ξ) (by simpa using hξ)
  calc u = (phiMatrix p q hp2 (star ξ) * phiMatrix p q hp2 ξ) *ᵥ u := by
          rw [hstar, Matrix.one_mulVec]
    _ = phiMatrix p q hp2 (star ξ) *ᵥ (phiMatrix p q hp2 ξ *ᵥ u) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = phiMatrix p q hp2 (star ξ) *ᵥ (phiMatrix p q hp2 ξ *ᵥ v) := by
          simpa only [Matrix.mulVecLin_apply] using congrArg (phiMatrix p q hp2 (star ξ) *ᵥ ·) h
    _ = v := by rw [Matrix.mulVec_mulVec, hstar, Matrix.one_mulVec]

/-- Invariance of `IsOnConic` under the projective action of `phiMatrix p q hp2 ξ`. -/
lemma isOnConic_map_phiMatrix {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (c : ProjectiveConic p) :
    IsOnConic (Projectivization.map (Matrix.mulVecLin (phiMatrix p q hp2 ξ))
      (mulVecLin_phiMatrix_injective hp2 hq hpq hξ) c.1) := by
  rcases c with ⟨c₀, hc₀⟩
  induction c₀ using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, isOnConic_mk]
    rw [isOnConic_mk] at hc₀
    simpa only [Matrix.mulVecLin_apply, sum_sq_phiMatrix_mulVec hp2 hq hpq hξ v] using hc₀

/-- The projective permutation `Equiv.Perm (ProjectiveConic p)` induced by the orthogonal matrix
`phiMatrix p q hp2 ξ` on the projective conic `C_p`. -/
def phiConicPerm {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime) (hpq : p ≠ q)
    (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) : Equiv.Perm (ProjectiveConic p) where
  toFun c :=
    ⟨Projectivization.map (Matrix.mulVecLin (phiMatrix p q hp2 ξ))
      (mulVecLin_phiMatrix_injective hp2 hq hpq hξ) c.1,
      isOnConic_map_phiMatrix hp2 hq hpq ξ hξ c⟩
  invFun c :=
    ⟨Projectivization.map (Matrix.mulVecLin (phiMatrix p q hp2 (star ξ)))
      (mulVecLin_phiMatrix_injective hp2 hq hpq (ξ := star ξ) (by simpa using hξ)) c.1,
      isOnConic_map_phiMatrix hp2 hq hpq (star ξ) (by simpa using hξ) c⟩
  left_inv c := by
    rcases c with ⟨c₀, hc₀⟩
    induction c₀ using Projectivization.ind with
    | h v hv =>
      apply ProjectiveConic.ext
      dsimp only
      rw [Projectivization.map_mk, Projectivization.map_mk]
      have hstar : phiMatrix p q hp2 (star ξ) * phiMatrix p q hp2 ξ = 1 := by
        simpa only [star_star] using
          phiMatrix_mul_star hp2 hq hpq (ξ := star ξ) (by simpa using hξ)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hstar, Matrix.one_mulVec]
  right_inv c := by
    rcases c with ⟨c₀, hc₀⟩
    induction c₀ using Projectivization.ind with
    | h v hv =>
      apply ProjectiveConic.ext
      dsimp only
      rw [Projectivization.map_mk, Projectivization.map_mk]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        phiMatrix_mul_star hp2 hq hpq hξ, Matrix.one_mulVec]

/-- Action of `phiConicPerm` on a conic point `⟨Projectivization.mk (ZMod p) v hv, hc⟩`. -/
@[simp, grind =] theorem coe_phiConicPerm_mk {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : q.Prime)
    (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ)) {v : Fin 3 → ZMod p}
    (hv : v ≠ 0) (hc : IsOnConic (Projectivization.mk (ZMod p) v hv)) :
    (phiConicPerm hp2 hq hpq ξ hξ ⟨Projectivization.mk (ZMod p) v hv, hc⟩ :
        Projectivization (ZMod p) (Fin 3 → ZMod p)) =
      Projectivization.mk (ZMod p) (phiMatrix p q hp2 ξ *ᵥ v)
        (by
          have hinj := mulVecLin_phiMatrix_injective hp2 hq hpq hξ
          intro h0; exact hv (hinj (by simpa using h0))) :=
  Projectivization.map_mk (Matrix.mulVecLin (phiMatrix p q hp2 ξ))
    (mulVecLin_phiMatrix_injective hp2 hq hpq hξ) v hv

/-- Equivariance of `hurwitzPrimeClassEquivConic` intertwining the metacommutation permutation
`τ_{ξ,p}` on `HurwitzPrimeClass p` with the projective linear action `phiConicPerm` of `φ_{ξ,p}` on
`ProjectiveConic p`. -/
theorem hurwitzPrimeClassEquivConic_metacommutationPerm {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq : q.Prime) (hpq : p ≠ q) (ξ : HurwitzQuaternion) (hξ : ξ.normSq = (q : ℤ))
    (c : HurwitzPrimeClass p) :
    hurwitzPrimeClassEquivConic hp2 (metacommutationPerm Fact.out hq hpq ξ hξ c) =
      phiConicPerm hp2 hq hpq ξ hξ (hurwitzPrimeClassEquivConic hp2 c) := by
  refine Quotient.inductionOn c fun π ↦ ?_
  have hp : p.Prime := Fact.out
  obtain ⟨ξ', π', _, hfact, _⟩ := exists_metacommutation_factorization hp hq hpq π hξ
  have hmeta : metacommutationPerm hp hq hpq ξ hξ ⟦π⟧ = ⟦π'⟧ :=
    (metacommutationPerm_mk_eq_mk_iff' hp hq hpq ξ hξ π π').mpr ⟨ξ', hfact⟩
  rw [hmeta]
  rcases hpt : hurwitzPrimeClassEquivConic hp2 ⟦π⟧ with ⟨c₀, hc₀⟩
  induction c₀ using Projectivization.ind with
  | h v hv =>
    have hv_mem : (⟨0, v 0, v 1, v 2⟩ : ℍ[ZMod p]) ∈
        Submodule.span ℍ[ZMod p] {modPRingHom p hp2 π} :=
      (hurwitzPrimeClassEquivConic_mk_eq_iff hp2 π hv hc₀).mp hpt
    obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp hv_mem
    have hw' : w * modPRingHom p hp2 π = ⟨0, v 0, v 1, v 2⟩ := hw
    set v' := phiMatrix p q hp2 ξ *ᵥ v
    have hv'_ne : v' ≠ 0 := fun h0 ↦
      hv (mulVecLin_phiMatrix_injective hp2 hq hpq hξ (by simpa [v'] using h0))
    have hc' : IsOnConic (Projectivization.mk (ZMod p) v' hv'_ne) := by
      rw [isOnConic_mk]; rw [isOnConic_mk] at hc₀
      simpa only [v', sum_sq_phiMatrix_mulVec hp2 hq hpq hξ v] using hc₀
    have hphi : phiConicPerm hp2 hq hpq ξ hξ ⟨Projectivization.mk (ZMod p) v hv, hc₀⟩ =
        ⟨Projectivization.mk (ZMod p) v' hv'_ne, hc'⟩ := by
      apply ProjectiveConic.ext
      rw [coe_phiConicPerm_mk]
    rw [hphi, hurwitzPrimeClassEquivConic_mk_eq_iff hp2 π' hv'_ne hc',
      Submodule.mem_span_singleton]
    refine ⟨(q : ZMod p)⁻¹ • (star (modPRingHom p hp2 ξ) * w * modPRingHom p hp2 ξ'), ?_⟩
    change ((q : ZMod p)⁻¹ • (star (modPRingHom p hp2 ξ) * w * modPRingHom p hp2 ξ')) *
      modPRingHom p hp2 π' = ⟨0, v' 0, v' 1, v' 2⟩
    have hmod_fact : modPRingHom p hp2 π * modPRingHom p hp2 ξ =
        modPRingHom p hp2 ξ' * modPRingHom p hp2 π' := by
      rw [← map_mul, ← map_mul, hfact]
    rw [Algebra.smul_mul_assoc, mul_assoc _ (modPRingHom p hp2 ξ'), ← hmod_fact,
      ← mul_assoc (star (modPRingHom p hp2 ξ) * w), mul_assoc (star (modPRingHom p hp2 ξ)), hw',
      pure_conj_eq_phiMatrix_mulVec hp2 ξ v]

end Papers.arxiv_2504_08709
