module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Octic Hilbert 2-class fields of Q(sqrt(2p))" ("Octic Hilbert 2-class fields
of real quadratic fields with discriminant 8p"), arXiv:2510.10295 (v1),
https://arxiv.org/abs/2510.10295. Original paper copyright (c) 2025 Franz Lemmermeyer, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2510_10295.OcticTower
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Squarefree
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# Cyclic Octic Galois Structure and Relative Degrees for $\mathbb{Q}(\sqrt{2p})$

This module proves splitting-field normality over $\mathbb{Q}$, exact absolute and relative degrees
($[K_8 : K] = 2$, $[K_8 : k_{\mathrm{gen}}] = 4$, $[K_8 : k] = 8$, $[K_8 : \mathbb{Q}] = 16$), and
cyclic Galois group equivalences $\mathrm{Gal}(K_8 / k_{\mathrm{gen}}) \simeq C_4$ and
$\mathrm{Gal}(K_8 / k) \simeq C_8$ for the octic radical extension
$K_8 = k_{\mathrm{gen}}(\sqrt{\mu_0 \varepsilon})$ constructed in
`Papers.«arxiv-2510.10295».OcticTower`.

## Main declarations

* `octicDefiningPoly`, `octic_cocycle_sq_eq`,
  `isGalois_octicField_over_rat`: degree-$16$ defining polynomial over $\mathbb{Q}$,
  cocycle square relation, and Galois normality of $K_8 / \mathbb{Q}$.
* `finrank_octicField`, `relative_finranks_octicField`: exact
  absolute and relative degrees of $K_8$.
* `galoisGroupOcticFieldOverGenusField2pEquiv`,
  `galoisGroupOcticFieldOverBaseFieldEquiv`: cyclic Galois group equivalences
  $\mathrm{Gal}(K_8 / k_{\mathrm{gen}}) \simeq C_4$ and $\mathrm{Gal}(K_8 / k) \simeq C_8$.

## Source correspondence

* `Hcf-2p.tex`, Section 2 (L290–298 and L467–476: cyclic quartic
  Galois structure over $k_{\mathrm{gen}}$ and cyclic octic Galois structure over $k$).
-/

public section

namespace Papers.arxiv_2510_10295

open IntermediateField Polynomial NumberField IsDedekindDomain
open scoped NumberField


/-! ### Part 5: Splitting polynomial over `ℚ`, normality, degrees, and `Gal(K_8 / k) ≃ C_8` -/

/-- The degree-8 monic polynomial over $\mathbb{Q}$ whose roots are the eight conjugates
$\pm \sqrt{\mu_1}, \pm \sqrt{\mu_2}, \pm \sqrt{\mu_3}, \pm \sqrt{\mu_4}$ of $\sqrt{\mu}$:
with $V = 2 e r s + f (r^2 + 2 s^2)$,
$P(X) = X^8 - 8\,\mathrm{sgn}\,u X^6 + (14 u^2 - 8\,\mathrm{sgn}\,V) X^4
  - 8 u (\mathrm{sgn}\,u^2 - V) X^2 + p (r^2 - 2 s^2)^2$. -/
noncomputable def octicDefiningPoly (p : ℕ) (e f u r s sgn : ℤ) : ℚ[X] :=
  let V : ℤ := 2 * e * r * s + f * (r ^ 2 + 2 * s ^ 2)
  X ^ 8 - C ((8 * sgn * u : ℤ) : ℚ) * X ^ 6 +
    C ((14 * u ^ 2 - 8 * sgn * V : ℤ) : ℚ) * X ^ 4 -
    C ((8 * u * (sgn * u ^ 2 - V) : ℤ) : ℚ) * X ^ 2 +
    C (((p : ℤ) * (r ^ 2 - 2 * s ^ 2) ^ 2 : ℤ) : ℚ)

theorem octicDefiningPoly_def (p : ℕ) (e f u r s sgn : ℤ) :
    octicDefiningPoly p e f u r s sgn =
      let V : ℤ := 2 * e * r * s + f * (r ^ 2 + 2 * s ^ 2)
      X ^ 8 - C ((8 * sgn * u : ℤ) : ℚ) * X ^ 6 +
        C ((14 * u ^ 2 - 8 * sgn * V : ℤ) : ℚ) * X ^ 4 -
        C ((8 * u * (sgn * u ^ 2 - V) : ℤ) : ℚ) * X ^ 2 +
        C (((p : ℤ) * (r ^ 2 - 2 * s ^ 2) ^ 2 : ℤ) : ℚ) := by rfl

private lemma octicDefiningPoly_map_C {p : ℕ} (hp : p.Prime) {e f u r s sgn : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let z1 := cSqrtReal (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2))
    let z2 := cSqrtReal (octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2))
    let z3 := cSqrtReal (octicRawReal3 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2))
    let z4 := cSqrtReal (octicRawReal4 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2))
    (octicDefiningPoly p e f u r s sgn).map (algebraMap ℚ ℂ) =
      (X - C z1) * (X + C z1) * (X - C z2) * (X + C z2) *
        (X - C z3) * (X + C z3) * (X - C z4) * (X + C z4) := by
  intro z1 z2 z3 z4
  obtain ⟨ha_pos, hap_pos, hmul_a⟩ := alphaReal_pos_of_pos hp hef he_pos
  have h2R : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨hn1, hn2⟩ := eqC4_norm_identities hc4
  set m1 : ℝ := octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)
  set m2 : ℝ := octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)
  set m3 : ℝ := octicRawReal3 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)
  set m4 : ℝ := octicRawReal4 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)
  have hz1 : z1 ^ 2 = (m1 : ℂ) := cSqrtReal_sq m1
  have hz2 : z2 ^ 2 = (m2 : ℂ) := cSqrtReal_sq m2
  have hz3 : z3 ^ 2 = (m3 : ℂ) := cSqrtReal_sq m3
  have hz4 : z4 ^ 2 = (m4 : ℂ) := cSqrtReal_sq m4
  set V : ℤ := 2 * e * r * s + f * (r ^ 2 + 2 * s ^ 2)
  have hsgn2 : (sgn : ℝ) ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hc4R : (u : ℝ) ^ 2 = (e : ℝ) * (r : ℝ) ^ 2 + 4 * (f : ℝ) * (r : ℝ) * (s : ℝ) +
      2 * (e : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hc4
  have hVR : (V : ℝ) = 2 * (e : ℝ) * (r : ℝ) * (s : ℝ) +
      (f : ℝ) * ((r : ℝ) ^ 2 + 2 * (s : ℝ) ^ 2) := by push_cast [V]; ring
  have hs13 : m1 + m3 = 4 * (sgn : ℝ) * (u : ℝ) + 2 * (u : ℝ) * Real.sqrt 2 := by
    dsimp [m1, m3]; rw [octicRawReal1_def, octicRawReal3_def]
    linear_combination 2 * (sgn : ℝ) * (u : ℝ) * h2R
  have hs24 : m2 + m4 = 4 * (sgn : ℝ) * (u : ℝ) - 2 * (u : ℝ) * Real.sqrt 2 := by
    dsimp [m2, m4]; rw [octicRawReal2_def, octicRawReal4_def]
    linear_combination 2 * (sgn : ℝ) * (u : ℝ) * h2R
  have hp13 : m1 * m3 =
      (3 * (u : ℝ) ^ 2 - 4 * (sgn : ℝ) * (V : ℝ)) +
        (2 * (sgn : ℝ) * (u : ℝ) ^ 2 - 3 * (V : ℝ)) * Real.sqrt 2 := by
    have hraw13 : octicRawReal1 e f u r s * octicRawReal3 e f u r s =
        (u : ℝ) ^ 2 - (V : ℝ) * Real.sqrt 2 := by
      rw [octicRawReal1_def, octicRawReal3_def]
      calc ((u : ℝ) * Real.sqrt 2 + ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f)) *
            ((u : ℝ) * Real.sqrt 2 - ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f))
          = ((u : ℝ) * Real.sqrt 2) ^ 2 -
              ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 * (Real.sqrt (alphaReal e f)) ^ 2 := by ring
        _ = ((u : ℝ) * Real.sqrt 2) ^ 2 -
              alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 := by
            rw [Real.sq_sqrt ha_pos.le]; ring
        _ = alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 := hn1
        _ = (u : ℝ) ^ 2 - (V : ℝ) * Real.sqrt 2 := by
            rw [alphaConjReal_def, hVR]
            linear_combination -hc4R +
              ((e : ℝ) * (s : ℝ) ^ 2 + 2 * (f : ℝ) * (r : ℝ) * (s : ℝ) -
                (f : ℝ) * (s : ℝ) ^ 2 * Real.sqrt 2) * h2R
    dsimp [m1, m3]
    calc (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)) *
          (octicRawReal3 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2))
        = (octicRawReal1 e f u r s * octicRawReal3 e f u r s) *
            (1 + (sgn : ℝ) * Real.sqrt 2) ^ 2 := by ring
      _ = ((u : ℝ) ^ 2 - (V : ℝ) * Real.sqrt 2) * (3 + 2 * (sgn : ℝ) * Real.sqrt 2) := by
          rw [hraw13]; congr 1; linear_combination (sgn : ℝ) ^ 2 * h2R + 2 * hsgn2
      _ = _ := by linear_combination -2 * (sgn : ℝ) * (V : ℝ) * h2R
  have hp24 : m2 * m4 =
      (3 * (u : ℝ) ^ 2 - 4 * (sgn : ℝ) * (V : ℝ)) -
        (2 * (sgn : ℝ) * (u : ℝ) ^ 2 - 3 * (V : ℝ)) * Real.sqrt 2 := by
    have hraw24 : octicRawReal2 e f u r s * octicRawReal4 e f u r s =
        (u : ℝ) ^ 2 + (V : ℝ) * Real.sqrt 2 := by
      rw [octicRawReal2_def, octicRawReal4_def]
      calc (-(u : ℝ) * Real.sqrt 2 +
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f)) *
            (-(u : ℝ) * Real.sqrt 2 -
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f))
          = (-(u : ℝ) * Real.sqrt 2) ^ 2 -
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 * (Real.sqrt (alphaConjReal e f)) ^ 2 := by
            ring
        _ = (-(u : ℝ) * Real.sqrt 2) ^ 2 -
              alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 := by
            rw [Real.sq_sqrt hap_pos.le]; ring
        _ = alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 := hn2
        _ = (u : ℝ) ^ 2 + (V : ℝ) * Real.sqrt 2 := by
            rw [alphaReal_def, hVR]
            linear_combination -hc4R +
              ((e : ℝ) * (s : ℝ) ^ 2 + 2 * (f : ℝ) * (r : ℝ) * (s : ℝ) +
                (f : ℝ) * (s : ℝ) ^ 2 * Real.sqrt 2) * h2R
    dsimp [m2, m4]
    calc (octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)) *
          (octicRawReal4 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2))
        = (octicRawReal2 e f u r s * octicRawReal4 e f u r s) *
            (1 - (sgn : ℝ) * Real.sqrt 2) ^ 2 := by ring
      _ = ((u : ℝ) ^ 2 + (V : ℝ) * Real.sqrt 2) * (3 - 2 * (sgn : ℝ) * Real.sqrt 2) := by
          rw [hraw24]; congr 1; linear_combination (sgn : ℝ) ^ 2 * h2R + 2 * hsgn2
      _ = _ := by linear_combination -2 * (sgn : ℝ) * (V : ℝ) * h2R
  have he1 : m1 + m2 + m3 + m4 = 8 * (sgn : ℝ) * (u : ℝ) := by linear_combination hs13 + hs24
  have he2 : m1 * m2 + m1 * m3 + m1 * m4 + m2 * m3 + m2 * m4 + m3 * m4 =
      14 * (u : ℝ) ^ 2 - 8 * (sgn : ℝ) * (V : ℝ) := by
    calc m1 * m2 + m1 * m3 + m1 * m4 + m2 * m3 + m2 * m4 + m3 * m4
        = (m1 * m3 + m2 * m4) + (m1 + m3) * (m2 + m4) := by ring
      _ = _ := by
          rw [hp13, hp24, hs13, hs24]
          linear_combination -4 * (u : ℝ) ^ 2 * h2R + 16 * (u : ℝ) ^ 2 * hsgn2
  have he3 : m1 * m2 * m3 + m1 * m2 * m4 + m1 * m3 * m4 + m2 * m3 * m4 =
      8 * (u : ℝ) * ((sgn : ℝ) * (u : ℝ) ^ 2 - (V : ℝ)) := by
    calc m1 * m2 * m3 + m1 * m2 * m4 + m1 * m3 * m4 + m2 * m3 * m4
        = (m1 * m3) * (m2 + m4) + (m2 * m4) * (m1 + m3) := by ring
      _ = _ := by
          rw [hp13, hp24, hs13, hs24]
          rcases hsgn with rfl | rfl
          · push_cast; linear_combination -4 * (u : ℝ) * (2 * (u : ℝ) ^ 2 - 3 * (V : ℝ)) * h2R
          · push_cast; linear_combination -4 * (u : ℝ) * (-2 * (u : ℝ) ^ 2 - 3 * (V : ℝ)) * h2R
  have he4 : m1 * m2 * m3 * m4 = (p : ℝ) * ((r : ℝ) ^ 2 - 2 * (s : ℝ) ^ 2) ^ 2 := by
    have hprod_uV : (u : ℝ) ^ 4 - 2 * (V : ℝ) ^ 2 =
        (p : ℝ) * ((r : ℝ) ^ 2 - 2 * (s : ℝ) ^ 2) ^ 2 := by
      have hefR : (p : ℝ) = (e : ℝ) ^ 2 - 2 * (f : ℝ) ^ 2 := by exact_mod_cast hef
      rw [hefR, hVR]
      linear_combination ((u : ℝ) ^ 2 + (e : ℝ) * (r : ℝ) ^ 2 + 4 * (f : ℝ) * (r : ℝ) * (s : ℝ) +
        2 * (e : ℝ) * (s : ℝ) ^ 2) * hc4R
    calc m1 * m2 * m3 * m4 = (m1 * m3) * (m2 * m4) := by ring
      _ = (u : ℝ) ^ 4 - 2 * (V : ℝ) ^ 2 := by
          rw [hp13, hp24]
          linear_combination -(2 * (sgn : ℝ) * (u : ℝ) ^ 2 - 3 * (V : ℝ)) ^ 2 * h2R +
            (-8 * (u : ℝ) ^ 4 + 16 * (V : ℝ) ^ 2) * hsgn2
      _ = _ := hprod_uV
  have hfact : (X - C z1) * (X + C z1) * (X - C z2) * (X + C z2) *
        (X - C z3) * (X + C z3) * (X - C z4) * (X + C z4) =
      X ^ 8 - C (z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2) * X ^ 6 +
        C (z1 ^ 2 * z2 ^ 2 + z1 ^ 2 * z3 ^ 2 + z1 ^ 2 * z4 ^ 2 +
          z2 ^ 2 * z3 ^ 2 + z2 ^ 2 * z4 ^ 2 + z3 ^ 2 * z4 ^ 2) * X ^ 4 -
        C (z1 ^ 2 * z2 ^ 2 * z3 ^ 2 + z1 ^ 2 * z2 ^ 2 * z4 ^ 2 +
          z1 ^ 2 * z3 ^ 2 * z4 ^ 2 + z2 ^ 2 * z3 ^ 2 * z4 ^ 2) * X ^ 2 +
        C (z1 ^ 2 * z2 ^ 2 * z3 ^ 2 * z4 ^ 2) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hfact, hz1, hz2, hz3, hz4, octicDefiningPoly_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, eq_ratCast]
  have hc1 : (m1 : ℂ) + (m2 : ℂ) + (m3 : ℂ) + (m4 : ℂ) = (((8 * sgn * u : ℤ) : ℚ) : ℂ) := by
    exact_mod_cast he1
  have hc2 : (m1 : ℂ) * (m2 : ℂ) + (m1 : ℂ) * (m3 : ℂ) + (m1 : ℂ) * (m4 : ℂ) +
      (m2 : ℂ) * (m3 : ℂ) + (m2 : ℂ) * (m4 : ℂ) + (m3 : ℂ) * (m4 : ℂ) =
      (((14 * u ^ 2 - 8 * sgn * V : ℤ) : ℚ) : ℂ) := by
    exact_mod_cast he2
  have hc3 : (m1 : ℂ) * (m2 : ℂ) * (m3 : ℂ) + (m1 : ℂ) * (m2 : ℂ) * (m4 : ℂ) +
      (m1 : ℂ) * (m3 : ℂ) * (m4 : ℂ) + (m2 : ℂ) * (m3 : ℂ) * (m4 : ℂ) =
      (((8 * u * (sgn * u ^ 2 - V) : ℤ) : ℚ) : ℂ) := by
    exact_mod_cast he3
  have hc4' : (m1 : ℂ) * (m2 : ℂ) * (m3 : ℂ) * (m4 : ℂ) =
      ((((p : ℤ) * (r ^ 2 - 2 * s ^ 2) ^ 2 : ℤ) : ℚ) : ℂ) := by
    exact_mod_cast he4
  rw [hc1, hc2, hc3, hc4']

/-- Key cocycle square identity in $K$: for $W = u + ((r + s\sqrt{2})\sqrt{\alpha} -
(r - s\sqrt{2})\sqrt{\alpha'}) / \sqrt{2}$, we have $W^2 = \mu_1 \mu_2$, proving that all eight
roots of `octicDefiningPoly` lie in $K_8 = K(\sqrt{\mu_1})$. -/
theorem octic_cocycle_sq_eq {p : ℕ} (hp : p.Prime) {e f u r s sgn : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let B : ℂ := (r : ℂ) + (s : ℂ) * sqrtTwoC
    let C0 : ℂ := (r : ℂ) - (s : ℂ) * sqrtTwoC
    let W : ℂ := (u : ℂ) + (B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) / sqrtTwoC
    W ^ 2 = ((octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) *
      ((octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) ∧
    W * ((u : ℂ) - (B * sqrtAlphaC e f + C0 * sqrtAlphaConjC e f) / sqrtTwoC) =
      -(sqrtAlphaConjC e f * C0 * (1 + (sgn : ℂ) * sqrtTwoC) *
        ((octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ)) := by
  intro B C0 W
  obtain ⟨ha_pos, hap_pos, hmul_a⟩ := alphaReal_pos_of_pos hp hef he_pos
  have hm1C : ((octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) =
      ((u : ℂ) * sqrtTwoC + B * sqrtAlphaC e f) * (1 + (sgn : ℂ) * sqrtTwoC) := by
    dsimp [B]; rw [octicRawReal1_def, sqrtAlphaC_def, cSqrtReal_of_nonneg ha_pos.le, sqrtTwoC_def]
    push_cast; rfl
  have hm2C : ((octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) =
      (-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) * (1 - (sgn : ℂ) * sqrtTwoC) := by
    dsimp [C0]; rw [octicRawReal2_def, sqrtAlphaConjC_def, cSqrtReal_of_nonneg hap_pos.le,
      sqrtTwoC_def]
    push_cast; rfl
  have hprod_aa : sqrtAlphaC e f * sqrtAlphaConjC e f = sqrtPrimeC p := by
    rw [sqrtAlphaC_def, sqrtAlphaConjC_def, cSqrtReal_of_nonneg ha_pos.le,
      cSqrtReal_of_nonneg hap_pos.le, sqrtPrimeC_def, ← Complex.ofReal_mul,
      ← Real.sqrt_mul ha_pos.le, hmul_a]
  have hc4C : (u : ℂ) ^ 2 = (e : ℂ) * (r : ℂ) ^ 2 + 4 * (f : ℂ) * (r : ℂ) * (s : ℂ) +
      2 * (e : ℂ) * (s : ℂ) ^ 2 := by exact_mod_cast hc4
  have hw2_ne : sqrtTwoC ≠ 0 := sqrtTwoC_ne_zero
  have heps_prod : (1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC) = -1 := by
    rcases hsgn with rfl | rfl <;> linear_combination -sqrtTwoC_sq
  rw [hm1C, hm2C]
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hw2_ne)
    have hW2 : sqrtTwoC ^ 2 * W ^ 2 =
        (u * sqrtTwoC + B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) ^ 2 := by
      dsimp [W]; field_simp; ring
    rw [hW2]
    calc (u * sqrtTwoC + B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) ^ 2
        = u ^ 2 * sqrtTwoC ^ 2 + B ^ 2 * (sqrtAlphaC e f) ^ 2 + C0 ^ 2 * (sqrtAlphaConjC e f) ^ 2 +
            2 * u * sqrtTwoC * (B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) -
            2 * B * C0 * (sqrtAlphaC e f * sqrtAlphaConjC e f) := by ring
      _ = 2 * (u ^ 2 * 2 - u * sqrtTwoC * (C0 * sqrtAlphaConjC e f - B * sqrtAlphaC e f) -
            B * C0 * sqrtPrimeC p) := by
          rw [sqrtTwoC_sq, sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq, hprod_aa]
          dsimp [B, C0]
          linear_combination -2 * hc4C +
            (2 * e * s ^ 2 + 4 * f * r * s) * sqrtTwoC_sq
      _ = sqrtTwoC ^ 2 * (((u * sqrtTwoC + B * sqrtAlphaC e f) * (1 + (sgn : ℂ) * sqrtTwoC)) *
            ((-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) * (1 - (sgn : ℂ) * sqrtTwoC))) := by
          have hmul_eps : ((u * sqrtTwoC + B * sqrtAlphaC e f) * (1 + (sgn : ℂ) * sqrtTwoC)) *
              ((-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) * (1 - (sgn : ℂ) * sqrtTwoC)) =
              -(u * sqrtTwoC + B * sqrtAlphaC e f) *
                (-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) := by
            calc ((u * sqrtTwoC + B * sqrtAlphaC e f) * (1 + (sgn : ℂ) * sqrtTwoC)) *
                  ((-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) * (1 - (sgn : ℂ) * sqrtTwoC))
                = (u * sqrtTwoC + B * sqrtAlphaC e f) *
                    (-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) *
                    ((1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC)) := by ring
              _ = _ := by rw [heps_prod]; ring
          rw [hmul_eps]
          have hprod_expand : -(u * sqrtTwoC + B * sqrtAlphaC e f) *
              (-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) =
              u ^ 2 * sqrtTwoC ^ 2 - u * sqrtTwoC * (C0 * sqrtAlphaConjC e f - B * sqrtAlphaC e f) -
                B * C0 * (sqrtAlphaC e f * sqrtAlphaConjC e f) := by ring
          rw [hprod_expand, sqrtTwoC_sq, hprod_aa]
  · apply mul_left_cancel₀ (pow_ne_zero 2 hw2_ne)
    have hWW : sqrtTwoC ^ 2 *
        (W * ((u : ℂ) - (B * sqrtAlphaC e f + C0 * sqrtAlphaConjC e f) / sqrtTwoC)) =
        (u * sqrtTwoC + B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) *
          (u * sqrtTwoC - B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) := by
      dsimp [W]; field_simp; ring
    rw [hWW]
    have hnormC : u ^ 2 * sqrtTwoC ^ 2 - B ^ 2 * (sqrtAlphaC e f) ^ 2 =
        C0 ^ 2 * (sqrtAlphaConjC e f) ^ 2 := by
      rw [sqrtTwoC_sq, sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]
      dsimp [B, C0]
      linear_combination 2 * hc4C - (2 * e * s ^ 2 + 4 * f * r * s) * sqrtTwoC_sq
    calc (u * sqrtTwoC + B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) *
            (u * sqrtTwoC - B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f)
        = (u ^ 2 * sqrtTwoC ^ 2 - B ^ 2 * (sqrtAlphaC e f) ^ 2) +
            C0 ^ 2 * (sqrtAlphaConjC e f) ^ 2 -
            2 * u * sqrtTwoC * C0 * sqrtAlphaConjC e f := by ring
      _ = 2 * sqrtAlphaConjC e f * C0 * (-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) := by
          rw [hnormC]; ring
      _ = sqrtTwoC ^ 2 * (-(sqrtAlphaConjC e f * C0 * (1 + (sgn : ℂ) * sqrtTwoC) *
            ((-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) * (1 - (sgn : ℂ) * sqrtTwoC)))) := by
          have h1 : (1 + (sgn : ℂ) * sqrtTwoC) *
              ((-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) * (1 - (sgn : ℂ) * sqrtTwoC)) =
              -(-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) := by
            calc (1 + (sgn : ℂ) * sqrtTwoC) *
                  ((-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) * (1 - (sgn : ℂ) * sqrtTwoC))
                = (-(u : ℂ) * sqrtTwoC + C0 * sqrtAlphaConjC e f) *
                    ((1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC)) := by ring
              _ = _ := by rw [heps_prod]; ring
          rw [mul_assoc (sqrtAlphaConjC e f * C0), h1, sqrtTwoC_sq]; ring

/-- Nonzero check on the four octic roots $z_1, z_2, z_3, z_4$. -/
theorem octic_roots_ne_zero {p : ℕ} (hp : p.Prime) {e f u r s sgn : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    cSqrtReal (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)) ≠ 0 ∧
    cSqrtReal (octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)) ≠ 0 ∧
    cSqrtReal (octicRawReal3 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)) ≠ 0 ∧
    cSqrtReal (octicRawReal4 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)) ≠ 0 := by
  obtain ⟨hr1, hr3, hr2, hr4⟩ := octicSignature_ppmm hp hef he_pos hu_pos hc4
  have heps_ne : (1 : ℝ) + (sgn : ℝ) * Real.sqrt 2 ≠ 0 ∧
      (1 : ℝ) - (sgn : ℝ) * Real.sqrt 2 ≠ 0 := by
    have hprod : (1 + (sgn : ℝ) * Real.sqrt 2) * (1 - (sgn : ℝ) * Real.sqrt 2) = -1 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rcases hsgn with rfl | rfl <;> linear_combination -h2
    exact ⟨fun h0 => by rw [h0, zero_mul] at hprod; norm_num at hprod,
      fun h0 => by rw [h0, mul_zero] at hprod; norm_num at hprod⟩
  have hcSqrt_ne : ∀ {x : ℝ}, x ≠ 0 → cSqrtReal x ≠ 0 := fun {x} hx h0 => by
    have hsq := congrArg (· ^ 2) h0
    rw [cSqrtReal_sq, zero_pow two_ne_zero, Complex.ofReal_eq_zero] at hsq
    exact hx hsq
  exact ⟨hcSqrt_ne (mul_ne_zero hr1.ne' heps_ne.1),
    hcSqrt_ne (mul_ne_zero hr2.ne heps_ne.2),
    hcSqrt_ne (mul_ne_zero hr3.ne' heps_ne.1),
    hcSqrt_ne (mul_ne_zero hr4.ne heps_ne.2)⟩

/-- All four conjugate octic square roots $z_1, z_2, z_3, z_4$ lie in
`octicField p e f u r s sgn`. -/
theorem octic_roots_mem_octicField {p : ℕ} (hp : p.Prime) {e f u r s sgn : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    cSqrtReal (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)) ∈
      octicField p e f u r s sgn ∧
    cSqrtReal (octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)) ∈
      octicField p e f u r s sgn ∧
    cSqrtReal (octicRawReal3 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2)) ∈
      octicField p e f u r s sgn ∧
    cSqrtReal (octicRawReal4 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2)) ∈
      octicField p e f u r s sgn := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  set K8 := octicField p e f u r s sgn
  have hKM : quarticClassField p e f ≤ K8 := quarticClassField_le_octicField hf u r s sgn
  set z1 := cSqrtReal (octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2))
  set z2 := cSqrtReal (octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2))
  set z3 := cSqrtReal (octicRawReal3 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2))
  set z4 := cSqrtReal (octicRawReal4 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2))
  obtain ⟨hz1_ne, hz2_ne, _, _⟩ := octic_roots_ne_zero hp hef he_pos hu_pos hc4 hsgn
  have hz1_mem : z1 ∈ K8 := by
    dsimp [z1, K8]; rw [← octicRadicandReal1_def, ← sqrtOcticC_def, octicField_def]
    exact subset_adjoin ℚ _ (by simp)
  have hw2_mem : sqrtTwoC ∈ K8 := hKM (sqrtTwoC_mem_quarticClassField p hf)
  have hsqa_mem : sqrtAlphaC e f ∈ K8 := by
    change sqrtAlphaC e f ∈ octicField p e f u r s sgn
    rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
  have hsqap_mem : sqrtAlphaConjC e f ∈ K8 := hKM (sqrtAlphaConjC_mem_quarticClassField hef hf)
  set B : ℂ := (r : ℂ) + (s : ℂ) * sqrtTwoC
  set C0 : ℂ := (r : ℂ) - (s : ℂ) * sqrtTwoC
  have hB_mem : B ∈ K8 := add_mem (K8.intCast_mem r) (mul_mem (K8.intCast_mem s) hw2_mem)
  have hC0_mem : C0 ∈ K8 := sub_mem (K8.intCast_mem r) (mul_mem (K8.intCast_mem s) hw2_mem)
  set W : ℂ := (u : ℂ) + (B * sqrtAlphaC e f - C0 * sqrtAlphaConjC e f) / sqrtTwoC
  have hW_mem : W ∈ K8 := add_mem (K8.intCast_mem u)
    (div_mem (sub_mem (mul_mem hB_mem hsqa_mem) (mul_mem hC0_mem hsqap_mem)) hw2_mem)
  obtain ⟨hW_sq, _⟩ := octic_cocycle_sq_eq hp hef he_pos hc4 hsgn
  have hz12_sq : (z1 * z2) ^ 2 = W ^ 2 := by
    rw [mul_pow, cSqrtReal_sq, cSqrtReal_sq, hW_sq]
  have hz2_mem : z2 ∈ K8 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz12_sq with h12 | h12
    · have hdiv := div_mem hW_mem hz1_mem
      rwa [← h12, mul_div_cancel_left₀ _ hz1_ne] at hdiv
    · have hdiv := div_mem (neg_mem hW_mem) hz1_mem
      have hmul : -W / z1 = z2 := by
        have hW' : -W = z1 * z2 := by linear_combination -h12
        rw [hW']; exact mul_div_cancel_left₀ z2 hz1_ne
      rwa [hmul] at hdiv
  obtain ⟨hn1, hn2⟩ := eqC4_norm_identities hc4
  obtain ⟨ha_pos, hap_pos, _⟩ := alphaReal_pos_of_pos hp hef he_pos
  have hz13_sq : (z1 * z3) ^ 2 = (sqrtAlphaConjC e f * C0 * (1 + (sgn : ℂ) * sqrtTwoC)) ^ 2 := by
    rw [mul_pow, cSqrtReal_sq, cSqrtReal_sq]
    have hraw : octicRawReal1 e f u r s * octicRawReal3 e f u r s =
        alphaConjReal e f * ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [octicRawReal1_def, octicRawReal3_def]
      calc ((u : ℝ) * Real.sqrt 2 + ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f)) *
            ((u : ℝ) * Real.sqrt 2 - ((r : ℝ) + (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaReal e f))
          = ((u : ℝ) * Real.sqrt 2) ^ 2 -
              ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 * (Real.sqrt (alphaReal e f)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt ha_pos.le, ← mul_comm (alphaReal e f)]; exact hn1
    have hlhs : ((octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) *
        ((octicRawReal3 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) =
        (((octicRawReal1 e f u r s * octicRawReal3 e f u r s) *
          (1 + (sgn : ℝ) * Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hlhs, hraw]
    rw [mul_pow, mul_pow, sqrtAlphaConjC_sq, alphaConjC_def]
    dsimp [C0]; rw [sqrtTwoC_def]; push_cast; ring
  have hV13_mem : sqrtAlphaConjC e f * C0 * (1 + (sgn : ℂ) * sqrtTwoC) ∈ K8 :=
    mul_mem (mul_mem hsqap_mem hC0_mem) (add_mem K8.one_mem (mul_mem (K8.intCast_mem sgn) hw2_mem))
  have hz3_mem : z3 ∈ K8 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz13_sq with h13 | h13
    · have hdiv := div_mem hV13_mem hz1_mem
      rwa [← h13, mul_div_cancel_left₀ _ hz1_ne] at hdiv
    · have hdiv := div_mem (neg_mem hV13_mem) hz1_mem
      have hmul : -(sqrtAlphaConjC e f * C0 * (1 + (sgn : ℂ) * sqrtTwoC)) / z1 = z3 := by
        have hV' : -(sqrtAlphaConjC e f * C0 * (1 + (sgn : ℂ) * sqrtTwoC)) = z1 * z3 := by
          linear_combination -h13
        rw [hV']; exact mul_div_cancel_left₀ z3 hz1_ne
      rwa [hmul] at hdiv
  have hz24_sq : (z2 * z4) ^ 2 = (sqrtAlphaC e f * B * (1 - (sgn : ℂ) * sqrtTwoC)) ^ 2 := by
    rw [mul_pow, cSqrtReal_sq, cSqrtReal_sq]
    have hraw : octicRawReal2 e f u r s * octicRawReal4 e f u r s =
        alphaReal e f * ((r : ℝ) + (s : ℝ) * Real.sqrt 2) ^ 2 := by
      rw [octicRawReal2_def, octicRawReal4_def]
      calc (-(u : ℝ) * Real.sqrt 2 +
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f)) *
            (-(u : ℝ) * Real.sqrt 2 -
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) * Real.sqrt (alphaConjReal e f))
          = (-(u : ℝ) * Real.sqrt 2) ^ 2 -
              ((r : ℝ) - (s : ℝ) * Real.sqrt 2) ^ 2 * (Real.sqrt (alphaConjReal e f)) ^ 2 := by
            ring
        _ = _ := by rw [Real.sq_sqrt hap_pos.le, ← mul_comm (alphaConjReal e f)]; exact hn2
    have hlhs : ((octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) *
        ((octicRawReal4 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) =
        (((octicRawReal2 e f u r s * octicRawReal4 e f u r s) *
          (1 - (sgn : ℝ) * Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hlhs, hraw]
    rw [mul_pow, mul_pow, sqrtAlphaC_sq, alphaC_def]
    dsimp [B]; rw [sqrtTwoC_def]; push_cast; ring
  have hV24_mem : sqrtAlphaC e f * B * (1 - (sgn : ℂ) * sqrtTwoC) ∈ K8 :=
    mul_mem (mul_mem hsqa_mem hB_mem) (sub_mem K8.one_mem (mul_mem (K8.intCast_mem sgn) hw2_mem))
  have hz4_mem : z4 ∈ K8 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz24_sq with h24 | h24
    · have hdiv := div_mem hV24_mem hz2_mem
      rwa [← h24, mul_div_cancel_left₀ _ hz2_ne] at hdiv
    · have hdiv := div_mem (neg_mem hV24_mem) hz2_mem
      have hmul : -(sqrtAlphaC e f * B * (1 - (sgn : ℂ) * sqrtTwoC)) / z2 = z4 := by
        have hV' : -(sqrtAlphaC e f * B * (1 - (sgn : ℂ) * sqrtTwoC)) = z2 * z4 := by
          linear_combination -h24
        rw [hV']; exact mul_div_cancel_left₀ z4 hz2_ne
      rwa [hmul] at hdiv
  exact ⟨hz1_mem, hz2_mem, hz3_mem, hz4_mem⟩

/-- **Normality over $\mathbb{Q}$**: `octicField p e f u r s sgn` is Galois over $\mathbb{Q}$ as
the splitting field of $(X^2 - 2)(X^2 - p) P_{\mathrm{octic}}(X)$. -/
theorem isGalois_octicField_over_rat {p : ℕ} (hp : p.Prime) {e f u r s sgn : ℤ}
    (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    IsGalois ℚ (octicField p e f u r s sgn) := by
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra h; push Not at h; obtain ⟨rfl, rfl⟩ := h
    have : u ^ 2 = 0 := by simpa using hc4
    nlinarith
  set K8 := octicField p e f u r s sgn
  let Ptot : ℚ[X] := (X ^ 2 - C 2) * (X ^ 2 - C (p : ℚ)) * octicDefiningPoly p e f u r s sgn
  obtain ⟨hz1_mem, hz2_mem, hz3_mem, hz4_mem⟩ :=
    octic_roots_mem_octicField hp hef he_pos hu_pos hc4 hsgn
  have hw2_mem : sqrtTwoC ∈ K8 := by
    change sqrtTwoC ∈ octicField p e f u r s sgn
    rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
  have hsqp_mem : sqrtPrimeC p ∈ K8 := by
    change sqrtPrimeC p ∈ octicField p e f u r s sgn
    rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)
  set z1K : K8 := ⟨_, hz1_mem⟩
  set z2K : K8 := ⟨_, hz2_mem⟩
  set z3K : K8 := ⟨_, hz3_mem⟩
  set z4K : K8 := ⟨_, hz4_mem⟩
  set w2K : K8 := ⟨sqrtTwoC, hw2_mem⟩
  set sqpK : K8 := ⟨sqrtPrimeC p, hsqp_mem⟩
  have hmap_K8 : Ptot.map (algebraMap ℚ K8) =
      (X - C w2K) * (X + C w2K) * (X - C sqpK) * (X + C sqpK) *
      ((X - C z1K) * (X + C z1K) * (X - C z2K) * (X + C z2K) *
        (X - C z3K) * (X + C z3K) * (X - C z4K) * (X + C z4K)) := by
    apply Polynomial.map_injective K8.val.toRingHom K8.val.injective
    rw [Polynomial.map_map]
    have hcomp : K8.val.toRingHom.comp (algebraMap ℚ K8) = algebraMap ℚ ℂ := by ext; simp
    rw [hcomp]
    dsimp [Ptot]
    rw [Polynomial.map_mul, Polynomial.map_mul, octicDefiningPoly_map_C hp hef he_pos hc4 hsgn]
    have hf2 : (X ^ 2 - C (2 : ℚ)).map (algebraMap ℚ ℂ) = (X - C sqrtTwoC) * (X + C sqrtTwoC) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        eq_ratCast]
      calc (X : ℂ[X]) ^ 2 - C ((2 : ℚ) : ℂ) = X ^ 2 - C (sqrtTwoC ^ 2) := by
            rw [sqrtTwoC_sq]; norm_num
        _ = (X - C sqrtTwoC) * (X + C sqrtTwoC) := by rw [C_pow]; ring
    have hfp : (X ^ 2 - C (p : ℚ)).map (algebraMap ℚ ℂ) =
        (X - C (sqrtPrimeC p)) * (X + C (sqrtPrimeC p)) := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
        eq_ratCast]
      calc (X : ℂ[X]) ^ 2 - C ((p : ℚ) : ℂ) = X ^ 2 - C ((sqrtPrimeC p) ^ 2) := by
            rw [sqrtPrimeC_sq]; push_cast; rfl
        _ = (X - C (sqrtPrimeC p)) * (X + C (sqrtPrimeC p)) := by rw [C_pow]; ring
    rw [hf2, hfp]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    dsimp [w2K, sqpK, z1K, z2K, z3K, z4K]
    change _ = (X - C sqrtTwoC) * (X + C sqrtTwoC) * (X - C (sqrtPrimeC p)) *
      (X + C (sqrtPrimeC p)) *
      ((X - C _) * (X + C _) * (X - C _) * (X + C _) *
        (X - C _) * (X + C _) * (X - C _) * (X + C _))
    ring
  have hsplits : (Ptot.map (algebraMap ℚ K8)).Splits := by
    rw [hmap_K8]
    refine Splits.mul ?_ ?_
    · exact Splits.mul (Splits.mul (Splits.mul (Splits.X_sub_C _) (Splits.X_add_C _))
        (Splits.X_sub_C _)) (Splits.X_add_C _)
    · exact Splits.mul (Splits.mul (Splits.mul (Splits.mul (Splits.mul (Splits.mul
        (Splits.mul (Splits.X_sub_C _) (Splits.X_add_C _)) (Splits.X_sub_C _))
        (Splits.X_add_C _)) (Splits.X_sub_C _)) (Splits.X_add_C _)) (Splits.X_sub_C _))
        (Splits.X_add_C _)
  have hmon_Ptot : Ptot.Monic := by
    have hm1 : ((X : ℚ[X]) ^ 2 - C 2).Monic := by monicity!
    have hm2 : ((X : ℚ[X]) ^ 2 - C (p : ℚ)).Monic := by monicity!
    have hm3 : (octicDefiningPoly p e f u r s sgn).Monic := by
      rw [octicDefiningPoly_def]; dsimp; monicity!
    exact (hm1.mul hm2).mul hm3
  have hadj_top : Algebra.adjoin ℚ (Ptot.rootSet K8) = ⊤ := by
    have hw2_root : w2K ∈ Ptot.rootSet K8 := by
      rw [hmon_Ptot.mem_rootSet, ← eval_map_algebraMap, hmap_K8]; simp
    have hsqp_root : sqpK ∈ Ptot.rootSet K8 := by
      rw [hmon_Ptot.mem_rootSet, ← eval_map_algebraMap, hmap_K8]; simp
    have hz1_root : z1K ∈ Ptot.rootSet K8 := by
      rw [hmon_Ptot.mem_rootSet, ← eval_map_algebraMap, hmap_K8]; simp
    have htop_IF : IntermediateField.adjoin ℚ ({w2K, sqpK, z1K} : Set K8) = ⊤ := by
      apply eq_top_iff.mpr; intro y _
      have hyC : y.1 ∈ IntermediateField.adjoin ℚ
          {sqrtTwoC, sqrtPrimeC p, sqrtOcticC e f u r s sgn} := by
        rw [← octicField_eq_adjoin_genus hp hef he_pos hrs hsgn]; exact y.2
      have hmap : (IntermediateField.adjoin ℚ ({w2K, sqpK, z1K} : Set K8)).map K8.val =
          IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtOcticC e f u r s sgn} := by
        rw [IntermediateField.adjoin_map]; congr 1; ext w
        simp [w2K, sqpK, z1K, sqrtOcticC_def, octicRadicandReal1_def]
      have hyM : y.1 ∈ (IntermediateField.adjoin ℚ ({w2K, sqpK, z1K} : Set K8)).map K8.val :=
        hmap.symm ▸ hyC
      rw [IntermediateField.mem_map] at hyM
      obtain ⟨w, hw, hwy⟩ := hyM
      exact (Subtype.ext hwy : w = y) ▸ hw
    have _ : FiniteDimensional ℚ K8 := by
      have hint : ∀ x ∈ ({w2K, sqpK, z1K} : Set K8), IsIntegral ℚ x := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨Ptot, hmon_Ptot, (hmon_Ptot.mem_rootSet).mp hw2_root⟩
        · exact ⟨Ptot, hmon_Ptot, (hmon_Ptot.mem_rootSet).mp hsqp_root⟩
        · exact ⟨Ptot, hmon_Ptot, (hmon_Ptot.mem_rootSet).mp hz1_root⟩
      have hfin_adj : FiniteDimensional ℚ
          (IntermediateField.adjoin ℚ ({w2K, sqpK, z1K} : Set K8)) :=
        IntermediateField.finiteDimensional_adjoin hint
      rw [htop_IF] at hfin_adj
      exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
    have hle_IF : IntermediateField.adjoin ℚ ({w2K, sqpK, z1K} : Set K8) ≤
        IntermediateField.adjoin ℚ (Ptot.rootSet K8) :=
      IntermediateField.adjoin.mono ℚ _ _ (by
        rintro x (rfl | rfl | rfl)
        · exact hw2_root
        · exact hsqp_root
        · exact hz1_root)
    rw [htop_IF, top_le_iff] at hle_IF
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
      (fun x _ => Algebra.IsAlgebraic.isAlgebraic x), hle_IF]
    rfl
  have _ : Polynomial.IsSplittingField ℚ K8 Ptot := ⟨hsplits, hadj_top⟩
  have _ : Normal ℚ K8 := Normal.of_isSplittingField Ptot
  exact IsGalois.mk

/-- Pure Galois proof that $\mu = \mu_0 (1 \pm \sqrt{2})$ is not a square in $K = k(\sqrt{\alpha})$:
if $z^2 = \mu$ in $K$, then $(z \cdot \sigma^2(z))^2 = \mu \cdot \sigma^2(\mu) =
(\sqrt{\alpha'} (r - s\sqrt{2})(1 \pm \sqrt{2}))^2$, forcing $z \cdot \sigma^2(z)$ to be both fixed
and negated by the order-2 element $\sigma^2 \in \mathrm{Gal}(K / k_{\mathrm{gen}})$. -/
theorem sqrtOcticC_notMem_quarticClassField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) (hrs : r ≠ 0 ∨ s ≠ 0) :
    sqrtOcticC e f u r s sgn ∉ quarticClassField p e f := by
  intro hmem
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  let K := quarticClassField p e f
  obtain ⟨σ, hord_σ, _, hσ_sq2, _, hσ_z1, hσ_z2⟩ :=
    exists_c4_generator_quarticClassField hp hp2 hef he_pos.le
  let w2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
  let z1K : K := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let z2K : K := ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf⟩
  let yK : K := ⟨sqrtOcticC e f u r s sgn, hmem⟩
  have hσ2_w2 : (σ ^ 2) w2K = w2K := by
    have h1' : σ w2K = -w2K := Subtype.ext hσ_sq2
    rw [sq, AlgEquiv.mul_apply, h1', map_neg, h1', neg_neg]
  have hσ2_z1 : (σ ^ 2) z1K = -z1K := by
    have h1 : σ z1K = z2K := Subtype.ext hσ_z1
    have h2 : σ z2K = -z1K := Subtype.ext hσ_z2
    rw [sq, AlgEquiv.mul_apply, h1, h2]
  have hσ2_z2 : (σ ^ 2) z2K = -z2K := by
    have h1 : σ z1K = z2K := Subtype.ext hσ_z1
    have h2 : σ z2K = -z1K := Subtype.ext hσ_z2
    rw [sq, AlgEquiv.mul_apply, h2, map_neg, h1]
  have hy_sq : yK ^ 2 =
      ((u : K) * w2K + ((r : K) + (s : K) * w2K) * z1K) * (1 + (sgn : K) * w2K) := by
    apply Subtype.ext
    change (sqrtOcticC e f u r s sgn) ^ 2 = _
    rw [sqrtOcticC_sq, octicRadicandC_eq he_pos hp hef]; rfl
  have hσ2_ysq : ((σ ^ 2) yK) ^ 2 =
      ((u : K) * w2K - ((r : K) + (s : K) * w2K) * z1K) * (1 + (sgn : K) * w2K) := by
    rw [← map_pow, hy_sq]
    simp only [map_mul, map_add, map_one, map_intCast, hσ2_w2, hσ2_z1]
    ring
  let V13 : K := z2K * ((r : K) - (s : K) * w2K) * (1 + (sgn : K) * w2K)
  have hprod_sq : (yK * (σ ^ 2) yK) ^ 2 = V13 ^ 2 := by
    rw [mul_pow, hy_sq, hσ2_ysq]
    apply Subtype.ext
    change (((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
        (1 + (sgn : ℂ) * sqrtTwoC)) *
      (((u : ℂ) * sqrtTwoC - ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
        (1 + (sgn : ℂ) * sqrtTwoC)) =
      (sqrtAlphaConjC e f * ((r : ℂ) - (s : ℂ) * sqrtTwoC) * (1 + (sgn : ℂ) * sqrtTwoC)) ^ 2
    have hc4C : (u : ℂ) ^ 2 = (e : ℂ) * (r : ℂ) ^ 2 + 4 * (f : ℂ) * (r : ℂ) * (s : ℂ) +
        2 * (e : ℂ) * (s : ℂ) ^ 2 := by exact_mod_cast hc4
    have hnorm : ((u : ℂ) * sqrtTwoC) ^ 2 -
        ((r : ℂ) + (s : ℂ) * sqrtTwoC) ^ 2 * (sqrtAlphaC e f) ^ 2 =
        (sqrtAlphaConjC e f) ^ 2 * ((r : ℂ) - (s : ℂ) * sqrtTwoC) ^ 2 := by
      rw [sqrtAlphaC_sq, sqrtAlphaConjC_sq, alphaC_eq, alphaConjC_eq]
      linear_combination 2 * hc4C + (u : ℂ) ^ 2 * sqrtTwoC_sq -
        (2 * (e : ℂ) * (s : ℂ) ^ 2 + 4 * (f : ℂ) * (r : ℂ) * (s : ℂ)) * sqrtTwoC_sq
    calc (((u : ℂ) * sqrtTwoC + ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
            (1 + (sgn : ℂ) * sqrtTwoC)) *
          (((u : ℂ) * sqrtTwoC - ((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f) *
            (1 + (sgn : ℂ) * sqrtTwoC))
        = (((u : ℂ) * sqrtTwoC) ^ 2 -
            ((r : ℂ) + (s : ℂ) * sqrtTwoC) ^ 2 * (sqrtAlphaC e f) ^ 2) *
            (1 + (sgn : ℂ) * sqrtTwoC) ^ 2 := by ring
      _ = _ := by rw [hnorm]; ring
  have hσ2_prod_fix : (σ ^ 2) (yK * (σ ^ 2) yK) = yK * (σ ^ 2) yK := by
    have hσ4 : (σ ^ 2) ((σ ^ 2) yK) = yK := by
      have h4 : (σ ^ 2) * (σ ^ 2) = σ ^ 4 := by group
      have hord4 : σ ^ 4 = 1 := hord_σ ▸ pow_orderOf_eq_one σ
      rw [← AlgEquiv.mul_apply, h4, hord4, AlgEquiv.one_apply]
    rw [map_mul, hσ4, mul_comm]
  have hσ2_V13 : (σ ^ 2) V13 = -V13 := by
    dsimp [V13]
    simp only [map_mul, map_sub, map_add, map_one, map_intCast, hσ2_z2, hσ2_w2]
    ring
  have hV13_ne : V13 ≠ 0 := by
    intro h0
    have h0C : sqrtAlphaConjC e f * ((r : ℂ) - (s : ℂ) * sqrtTwoC) *
        (1 + (sgn : ℂ) * sqrtTwoC) = 0 := congrArg Subtype.val h0
    rcases mul_eq_zero.mp h0C with h12 | heps0
    · rcases mul_eq_zero.mp h12 with hap0 | hC0
      · have hsq0 := congrArg (· ^ 2) hap0
        rw [sqrtAlphaConjC_sq, zero_pow two_ne_zero, alphaConjC_def, Complex.ofReal_eq_zero] at hsq0
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have hefR : (p : ℝ) = (e : ℝ) ^ 2 - 2 * (f : ℝ) ^ 2 := by exact_mod_cast hef
        have h2R : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hmul_a : alphaReal e f * alphaConjReal e f = p := by
          rw [alphaReal_def, alphaConjReal_def]; linear_combination -hefR - (f : ℝ) ^ 2 * h2R
        rw [hsq0, mul_zero] at hmul_a; linarith
      · rw [sqrtTwoC_def] at hC0
        have hcast : (r : ℂ) - (s : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) =
            (((r : ℝ) - (s : ℝ) * Real.sqrt 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, Complex.ofReal_eq_zero] at hC0
        exact irrational_quadratic_ne_zero (r := r) (s := -s) (by omega) (by push_cast; linarith)
    · have hprod : (1 + (sgn : ℂ) * sqrtTwoC) * (1 - (sgn : ℂ) * sqrtTwoC) = -1 := by
        rcases hsgn with rfl | rfl <;> linear_combination -sqrtTwoC_sq
      rw [heps0, zero_mul] at hprod; norm_num at hprod
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hEq | hEq
  · rw [hEq, hσ2_V13] at hσ2_prod_fix
    exact hV13_ne (Subtype.ext (by
      have hC := congrArg Subtype.val hσ2_prod_fix
      change -(V13 : ℂ) = (V13 : ℂ) at hC
      change (V13 : ℂ) = 0; linear_combination -hC / 2))
  · rw [hEq, map_neg, hσ2_V13, neg_neg] at hσ2_prod_fix
    exact hV13_ne (Subtype.ext (by
      have hC := congrArg Subtype.val hσ2_prod_fix
      change (V13 : ℂ) = -(V13 : ℂ) at hC
      change (V13 : ℂ) = 0; linear_combination hC / 2))

private lemma finrank_mul_finrank_extendScalars' {F E : IntermediateField ℚ ℂ} (h : F ≤ E) :
    Module.finrank ℚ F * Module.finrank F (IntermediateField.extendScalars h) =
      Module.finrank ℚ E := by
  let _ : Algebra ↥F ↥E := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ ↥F ↥E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let eFE : ↥E ≃ₐ[↥F] ↥(IntermediateField.extendScalars h) :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  rw [← eFE.toLinearEquiv.finrank_eq, Module.finrank_mul_finrank ℚ ↥F ↥E]

/-- **Exact degree $[K_8 : \mathbb{Q}] = 16$** for any nontrivial $C_4$ solution $u > 0$. -/
theorem finrank_octicField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Module.finrank ℚ (octicField p e f u r s sgn) = 16 := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra h; push Not at h; obtain ⟨rfl, rfl⟩ := h
    have : u ^ 2 = 0 := by simpa using hc4
    nlinarith
  let K := quarticClassField p e f
  have heq : octicField p e f u r s sgn =
      K ⊔ IntermediateField.adjoin ℚ {sqrtOcticC e f u r s sgn} := by
    change octicField p e f u r s sgn =
      quarticClassField p e f ⊔ IntermediateField.adjoin ℚ {sqrtOcticC e f u r s sgn}
    rw [octicField_def, quarticClassField_eq_adjoin_genus p hf, ← IntermediateField.adjoin_union]
    congr 1; ext x; simp; tauto
  have hx2 : (sqrtOcticC e f u r s sgn) ^ 2 ∈ K := by
    rw [sqrtOcticC_sq, octicRadicandC_eq he_pos hp hef]
    have hw2 : sqrtTwoC ∈ K := sqrtTwoC_mem_quarticClassField p hf
    have hsqa : sqrtAlphaC e f ∈ K := by
      change sqrtAlphaC e f ∈ quarticClassField p e f
      rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)
    exact mul_mem
      (add_mem (mul_mem (K.intCast_mem u) hw2)
        (mul_mem (add_mem (K.intCast_mem r) (mul_mem (K.intCast_mem s) hw2)) hsqa))
      (add_mem K.one_mem (mul_mem (K.intCast_mem sgn) hw2))
  have hxnot : sqrtOcticC e f u r s sgn ∉ K :=
    sqrtOcticC_notMem_quarticClassField hp hp2 hef he_pos hc4 hsgn hrs
  rw [heq, K.finrank_sup_adjoin_simple_eq_mul_two hx2 hxnot, finrank_quarticClassField hp hp2 hef]

/-- `octicField` is a `NumberField` for any odd prime $p = e^2 - 2f^2$ with $e > 0, u > 0$. -/
theorem numberField_octicField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    NumberField (octicField p e f u r s sgn) where
  to_finiteDimensional := .of_finrank_pos
    (by rw [finrank_octicField hp hp2 hef he_pos hu_pos hc4 hsgn]; decide)

/-- Relative degrees $[K_8 : K] = 2$, $[K_8 : k_{\mathrm{gen}}] = 4$, and $[K_8 : k] = 8$. -/
theorem relative_finranks_octicField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Module.finrank (quarticClassField p e f)
      (IntermediateField.extendScalars
        (quarticClassField_le_octicField (p := p) (e := e) (f := f)
          (f_ne_zero_of_pell hp hef) u r s sgn)) = 2 ∧
    Module.finrank (genusField2p p)
      (IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)) = 4 ∧
    Module.finrank (baseField p)
      (IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)) = 8 := by
  have h16 := finrank_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  have htK := finrank_mul_finrank_extendScalars'
    (quarticClassField_le_octicField (p := p) (e := e) (f := f)
      (f_ne_zero_of_pell hp hef) u r s sgn)
  have htG := finrank_mul_finrank_extendScalars' (genusField2p_le_octicField p e f u r s sgn)
  have htB := finrank_mul_finrank_extendScalars' (baseField_le_octicField p e f u r s sgn)
  rw [finrank_quarticClassField hp hp2 hef, h16] at htK
  rw [finrank_genusField2p hp hp2, h16] at htG
  rw [finrank_baseField hp hp2, h16] at htB
  exact ⟨by omega, by omega, by omega⟩

/-- Key order-8 lift lemma: the order-4 automorphism $\sigma$ of $K / k$ lifts to an order-8
automorphism $\rho$ of $K_8 / \mathbb{Q}$ fixing $k = \mathbb{Q}(\sqrt{2p})$, whose square $\rho^2$
has order 4 and fixes $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p})$. -/
private lemma exists_c8_generator_octicField {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ ρ : octicField p e f u r s sgn ≃ₐ[ℚ] octicField p e f u r s sgn,
      orderOf ρ = 8 ∧
      orderOf (ρ ^ 2) = 4 ∧
      (∀ x : baseField p,
        ρ ⟨x.1, baseField_le_octicField p e f u r s sgn x.2⟩ =
          ⟨x.1, baseField_le_octicField p e f u r s sgn x.2⟩) ∧
      (∀ x : genusField2p p,
        (ρ ^ 2) ⟨x.1, genusField2p_le_octicField p e f u r s sgn x.2⟩ =
          ⟨x.1, genusField2p_le_octicField p e f u r s sgn x.2⟩) := by
  have hf : f ≠ 0 := f_ne_zero_of_pell hp hef
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra h; push Not at h; obtain ⟨rfl, rfl⟩ := h
    have : u ^ 2 = 0 := by simpa using hc4
    nlinarith
  set K := quarticClassField p e f
  set K8 := octicField p e f u r s sgn
  have hKM : K ≤ K8 := quarticClassField_le_octicField hf u r s sgn
  have _ : NumberField K8 := numberField_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  have _ : IsGalois ℚ K8 := isGalois_octicField_over_rat hp hef he_pos hu_pos hc4 hsgn
  let _ : Algebra K K8 := (IntermediateField.inclusion hKM).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ K K8 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨σ, hord_σ, hfix_base, hσ_sq2, hσ_sqp, hσ_z1, hσ_z2⟩ :=
    exists_c4_generator_quarticClassField hp hp2 hef he_pos.le
  let ρ : K8 ≃ₐ[ℚ] K8 := σ.liftNormal K8
  have hρ_comm : ∀ x : K, ρ ⟨x.1, hKM x.2⟩ = ⟨(σ x).1, hKM (σ x).2⟩ :=
    fun x => σ.liftNormal_commutes K8 x
  let w2K : K := ⟨sqrtTwoC, sqrtTwoC_mem_quarticClassField p hf⟩
  let sqpK : K := ⟨sqrtPrimeC p, sqrtPrimeC_mem_quarticClassField p hf⟩
  let z1K : K := ⟨sqrtAlphaC e f, by
    change sqrtAlphaC e f ∈ quarticClassField p e f
    rw [quarticClassField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  let z2K : K := ⟨sqrtAlphaConjC e f, sqrtAlphaConjC_mem_quarticClassField hef hf⟩
  let w28 : K8 := ⟨sqrtTwoC, hKM w2K.2⟩
  let sqp8 : K8 := ⟨sqrtPrimeC p, hKM sqpK.2⟩
  let sqa8 : K8 := ⟨sqrtAlphaC e f, hKM z1K.2⟩
  let sqap8 : K8 := ⟨sqrtAlphaConjC e f, hKM z2K.2⟩
  let z8 : K8 := ⟨sqrtOcticC e f u r s sgn, by
    change sqrtOcticC e f u r s sgn ∈ octicField p e f u r s sgn
    rw [octicField_def]; exact subset_adjoin ℚ _ (by simp)⟩
  have hρ_w2 : ρ w28 = -w28 := by
    rw [show w28 = ⟨w2K.1, hKM w2K.2⟩ from rfl, hρ_comm]; exact Subtype.ext hσ_sq2
  have hρ_sqp : ρ sqp8 = -sqp8 := by
    rw [show sqp8 = ⟨sqpK.1, hKM sqpK.2⟩ from rfl, hρ_comm]; exact Subtype.ext hσ_sqp
  have hρ_sqa : ρ sqa8 = sqap8 := by
    rw [show sqa8 = ⟨z1K.1, hKM z1K.2⟩ from rfl, hρ_comm]; exact Subtype.ext hσ_z1
  have hρ_sqap : ρ sqap8 = -sqa8 := by
    rw [show sqap8 = ⟨z2K.1, hKM z2K.2⟩ from rfl, hρ_comm]; exact Subtype.ext hσ_z2
  obtain ⟨hz1_ne, _, _, _⟩ := octic_roots_ne_zero hp hef he_pos hu_pos hc4 hsgn
  have hz8_ne : z8 ≠ 0 := fun h0 => by
    have h0C : sqrtOcticC e f u r s sgn = 0 := congrArg Subtype.val h0
    rw [sqrtOcticC_def, octicRadicandReal1_def] at h0C
    exact hz1_ne h0C
  have hw28_ne : w28 ≠ 0 := fun h0 => sqrtTwoC_ne_zero (congrArg Subtype.val h0)
  let B8 : K8 := (r : K8) + (s : K8) * w28
  let C8 : K8 := (r : K8) - (s : K8) * w28
  let W8 : K8 := (u : K8) + (B8 * sqa8 - C8 * sqap8) / w28
  have hρ_B8 : ρ B8 = C8 := by dsimp [B8, C8]; simp [hρ_w2]; ring
  have hρ_C8 : ρ C8 = B8 := by dsimp [B8, C8]; simp [hρ_w2]
  have hρ_W8 : ρ W8 = (u : K8) - (B8 * sqa8 + C8 * sqap8) / w28 := by
    dsimp [W8]
    simp only [map_add, map_sub, map_mul, map_div₀, map_intCast, hρ_B8, hρ_C8, hρ_sqa, hρ_sqap,
      hρ_w2]
    field_simp [hw28_ne]; ring
  obtain ⟨hW_sqC, hWW_C⟩ := octic_cocycle_sq_eq hp hef he_pos hc4 hsgn
  have hz8_sq : z8 ^ 2 = ((u : K8) * w28 + B8 * sqa8) * (1 + (sgn : K8) * w28) := by
    apply Subtype.ext
    change (sqrtOcticC e f u r s sgn) ^ 2 = _
    rw [sqrtOcticC_sq, octicRadicandC_eq he_pos hp hef]; rfl
  have hρz8_sq : (ρ z8) ^ 2 = (-(u : K8) * w28 + C8 * sqap8) * (1 - (sgn : K8) * w28) := by
    rw [← map_pow, hz8_sq]
    simp only [map_mul, map_add, map_one, map_intCast, hρ_w2, hρ_B8, hρ_sqa]
    ring
  obtain ⟨_, hap_pos, _⟩ := alphaReal_pos_of_pos hp hef he_pos
  have hm2C : ((octicRawReal2 e f u r s * (1 - (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) =
      (-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
        (1 - (sgn : ℂ) * sqrtTwoC) := by
    rw [octicRawReal2_def, sqrtAlphaConjC_def, cSqrtReal_of_nonneg hap_pos.le, sqrtTwoC_def]
    push_cast; rfl
  have hW8_sq : W8 ^ 2 = z8 ^ 2 * (ρ z8) ^ 2 := by
    apply Subtype.ext
    change ((u : ℂ) + (((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f -
        ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) / sqrtTwoC) ^ 2 = _
    rw [hW_sqC, hm2C]
    change _ = (z8 : ℂ) ^ 2 * (ρ z8 : ℂ) ^ 2
    have hz8C : (z8 : ℂ) ^ 2 =
        ((octicRawReal1 e f u r s * (1 + (sgn : ℝ) * Real.sqrt 2) : ℝ) : ℂ) := by
      change (sqrtOcticC e f u r s sgn) ^ 2 = _
      rw [sqrtOcticC_sq, octicRadicandC_def, octicRadicandReal1_def]
    have hρz8C : (ρ z8 : ℂ) ^ 2 =
        (-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
          (1 - (sgn : ℂ) * sqrtTwoC) := congrArg Subtype.val hρz8_sq
    rw [hz8C, hρz8C]
  have hρz8_ne : ρ z8 ≠ 0 := (map_ne_zero ρ).mpr hz8_ne
  have hW8_ne : W8 ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hW8_sq
    exact mul_ne_zero (pow_ne_zero 2 hz8_ne) (pow_ne_zero 2 hρz8_ne) hW8_sq.symm
  have hWW8 : W8 * ρ W8 = -(sqap8 * C8 * (1 + (sgn : K8) * w28) * (ρ z8) ^ 2) := by
    apply Subtype.ext
    rw [hρ_W8]
    change ((u : ℂ) + (((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f -
        ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) / sqrtTwoC) *
      ((u : ℂ) - (((r : ℂ) + (s : ℂ) * sqrtTwoC) * sqrtAlphaC e f +
        ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) / sqrtTwoC) = _
    rw [hWW_C, hm2C]
    have hρz8C : (ρ z8 : ℂ) ^ 2 =
        (-(u : ℂ) * sqrtTwoC + ((r : ℂ) - (s : ℂ) * sqrtTwoC) * sqrtAlphaConjC e f) *
          (1 - (sgn : ℂ) * sqrtTwoC) := congrArg Subtype.val hρz8_sq
    change _ = -(sqrtAlphaConjC e f * ((r : ℂ) - (s : ℂ) * sqrtTwoC) *
      (1 + (sgn : ℂ) * sqrtTwoC) * (ρ z8 : ℂ) ^ 2)
    rw [hρz8C]
  let V13_8 : K8 := sqap8 * C8 * (1 + (sgn : K8) * w28)
  have hρ2_z8 : (ρ ^ 2) z8 = -V13_8 / z8 := by
    have hsq_eq : (z8 * ρ z8) ^ 2 = W8 ^ 2 := by rw [mul_pow, hW8_sq]
    have hrel : ρ W8 / W8 = -V13_8 / z8 ^ 2 := by
      apply mul_left_cancel₀ (mul_ne_zero hW8_ne (pow_ne_zero 2 hz8_ne))
      have hl : W8 * z8 ^ 2 * (ρ W8 / W8) = z8 ^ 2 * ρ W8 := by field_simp [hW8_ne]
      have hr : W8 * z8 ^ 2 * (-V13_8 / z8 ^ 2) = -(W8 * V13_8) := by field_simp [hz8_ne]
      rw [hl, hr]
      apply mul_left_cancel₀ (pow_ne_zero 2 hρz8_ne)
      have hWW8' : W8 * ρ W8 = -(V13_8 * (ρ z8) ^ 2) := hWW8
      linear_combination -(ρ W8) * hW8_sq + W8 * hWW8'
    rw [sq, AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h1
    · have hρ1 : ρ z8 = W8 / z8 := by rw [← h1, mul_div_cancel_left₀ _ hz8_ne]
      rw [hρ1, map_div₀, hρ1]
      calc ρ W8 / (W8 / z8) = (ρ W8 / W8) * z8 := by field_simp [hW8_ne, hz8_ne]
        _ = (-V13_8 / z8 ^ 2) * z8 := by rw [hrel]
        _ = -V13_8 / z8 := by field_simp [hz8_ne]
    · have hρ1 : ρ z8 = -W8 / z8 := by
        have hW' : -W8 = z8 * ρ z8 := by linear_combination -h1
        rw [hW']; exact (mul_div_cancel_left₀ (ρ z8) hz8_ne).symm
      rw [hρ1, map_div₀, map_neg, hρ1]
      calc -ρ W8 / (-W8 / z8) = (ρ W8 / W8) * z8 := by field_simp [hW8_ne, hz8_ne]
        _ = (-V13_8 / z8 ^ 2) * z8 := by rw [hrel]
        _ = -V13_8 / z8 := by field_simp [hz8_ne]
  have hρ2_w2 : (ρ ^ 2) w28 = w28 := by rw [sq, AlgEquiv.mul_apply, hρ_w2, map_neg, hρ_w2, neg_neg]
  have hρ2_sqp : (ρ ^ 2) sqp8 = sqp8 := by
    rw [sq, AlgEquiv.mul_apply, hρ_sqp, map_neg, hρ_sqp, neg_neg]
  have hρ2_sqap : (ρ ^ 2) sqap8 = -sqap8 := by
    rw [sq, AlgEquiv.mul_apply, hρ_sqap, map_neg, hρ_sqa]
  have hρ2_V13 : (ρ ^ 2) V13_8 = -V13_8 := by
    dsimp [V13_8, C8]
    simp only [map_mul, map_sub, map_add, map_one, map_intCast, hρ2_sqap, hρ2_w2]
    ring
  have hV13_ne : V13_8 ≠ 0 := by
    intro h0
    have h0' := congrArg (· * (ρ z8) ^ 2) h0
    rw [zero_mul, ← neg_eq_zero, ← hWW8] at h0'
    have hρW_ne : ρ W8 ≠ 0 := (map_ne_zero ρ).mpr hW8_ne
    exact mul_ne_zero hW8_ne hρW_ne h0'
  have hρ4_z8 : (ρ ^ 4) z8 = -z8 := by
    have h4 : ρ ^ 4 = (ρ ^ 2) * (ρ ^ 2) := by group
    rw [h4, AlgEquiv.mul_apply, hρ2_z8, map_div₀, map_neg, hρ2_V13, neg_neg, hρ2_z8]
    field_simp [hz8_ne, hV13_ne]
  have hK8_gen : IntermediateField.adjoin ℚ ({w28, sqp8, z8} : Set K8) = ⊤ := by
    apply eq_top_iff.mpr; intro y _
    have hyC : y.1 ∈ IntermediateField.adjoin ℚ
        {sqrtTwoC, sqrtPrimeC p, sqrtOcticC e f u r s sgn} := by
      rw [← octicField_eq_adjoin_genus hp hef he_pos hrs hsgn]; exact y.2
    have hmap : (IntermediateField.adjoin ℚ ({w28, sqp8, z8} : Set K8)).map K8.val =
        IntermediateField.adjoin ℚ {sqrtTwoC, sqrtPrimeC p, sqrtOcticC e f u r s sgn} := by
      rw [IntermediateField.adjoin_map]; congr 1; ext w; simp [w28, sqp8, z8]
    have hyM : y.1 ∈ (IntermediateField.adjoin ℚ ({w28, sqp8, z8} : Set K8)).map K8.val :=
      hmap.symm ▸ hyC
    rw [IntermediateField.mem_map] at hyM
    obtain ⟨w, hw, hwy⟩ := hyM
    exact (Subtype.ext hwy : w = y) ▸ hw
  have hρ4_w2 : (ρ ^ 4) w28 = w28 := by
    have h4 : ρ ^ 4 = (ρ ^ 2) * (ρ ^ 2) := by group
    rw [h4, AlgEquiv.mul_apply, hρ2_w2, hρ2_w2]
  have hρ4_sqp : (ρ ^ 4) sqp8 = sqp8 := by
    have h4 : ρ ^ 4 = (ρ ^ 2) * (ρ ^ 2) := by group
    rw [h4, AlgEquiv.mul_apply, hρ2_sqp, hρ2_sqp]
  have hρ8 : ρ ^ 8 = 1 := by
    have h8 : ρ ^ 8 = (ρ ^ 4) * (ρ ^ 4) := by group
    refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top hK8_gen ?_
    rintro x (rfl | rfl | rfl)
    · rw [h8, AlgEquiv.mul_apply, hρ4_w2, hρ4_w2]
    · rw [h8, AlgEquiv.mul_apply, hρ4_sqp, hρ4_sqp]
    · rw [h8, AlgEquiv.mul_apply, hρ4_z8, map_neg, hρ4_z8, neg_neg]
  have hρ4_ne1 : ρ ^ 4 ≠ 1 := fun h1 => by
    have hz := congrArg (fun φ => φ z8) h1
    rw [hρ4_z8, AlgEquiv.one_apply] at hz
    have hzC : -(z8 : ℂ) = (z8 : ℂ) := congrArg Subtype.val hz
    exact hz8_ne (Subtype.ext (by change (z8 : ℂ) = 0; linear_combination -hzC / 2))
  have hord_ρ8 : orderOf ρ = 8 := by
    refine orderOf_eq_of_pow_and_pow_div_prime hρ8 ?_
    intro q hq hqdvd
    have hq2 : q = 2 := by
      have hle : q ≤ 8 := Nat.le_of_dvd (by decide) hqdvd
      have hge := hq.two_le
      interval_cases q
      · rfl
      · exfalso; norm_num at hqdvd
      · exfalso; exact (by decide : ¬ Nat.Prime 4) hq
      · exfalso; norm_num at hqdvd
      · exfalso; exact (by decide : ¬ Nat.Prime 6) hq
      · exfalso; norm_num at hqdvd
      · exfalso; exact (by decide : ¬ Nat.Prime 8) hq
    subst hq2; norm_num; exact hρ4_ne1
  have hord_ρ2 : orderOf (ρ ^ 2) = 4 := by
    rw [orderOf_pow ρ, hord_ρ8]; rfl
  have hfix_k : ∀ x : baseField p,
      ρ ⟨x.1, baseField_le_octicField p e f u r s sgn x.2⟩ =
        ⟨x.1, baseField_le_octicField p e f u r s sgn x.2⟩ := by
    intro x
    let xK : K := ⟨x.1, baseField_le_quarticClassField p e f x.2⟩
    have hx8 : (⟨x.1, baseField_le_octicField p e f u r s sgn x.2⟩ : K8) = ⟨xK.1, hKM xK.2⟩ := rfl
    rw [hx8, hρ_comm, hfix_base x]
  have hfix_gen : ∀ x : genusField2p p,
      (ρ ^ 2) ⟨x.1, genusField2p_le_octicField p e f u r s sgn x.2⟩ =
        ⟨x.1, genusField2p_le_octicField p e f u r s sgn x.2⟩ := by
    let Gfix : IntermediateField ℚ ℂ :=
      (IntermediateField.fixedField (Subgroup.zpowers (ρ ^ 2))).map K8.val
    have hgen_le : genusField2p p ≤ Gfix := by
      rw [genusField2p_def, adjoin_le_iff]
      rintro w (rfl | rfl)
      · rw [SetLike.mem_coe, IntermediateField.mem_map]
        refine ⟨w28, ?_, rfl⟩
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hpow : ∀ n : ℕ, ((ρ ^ 2) ^ n) w28 = w28 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hρ2_w2]
        cases m with
        | ofNat n => exact hpow n
        | negSucc n =>
          rw [zpow_negSucc]
          exact (AlgEquiv.symm_apply_eq ((ρ ^ 2) ^ (n + 1))).mpr (hpow (n + 1)).symm
      · rw [SetLike.mem_coe, IntermediateField.mem_map]
        refine ⟨sqp8, ?_, rfl⟩
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg; obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hpow : ∀ n : ℕ, ((ρ ^ 2) ^ n) sqp8 = sqp8 := fun n => by
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hρ2_sqp]
        cases m with
        | ofNat n => exact hpow n
        | negSucc n =>
          rw [zpow_negSucc]
          exact (AlgEquiv.symm_apply_eq ((ρ ^ 2) ^ (n + 1))).mpr (hpow (n + 1)).symm
    intro x
    have hxG : x.1 ∈ Gfix := hgen_le x.2
    rw [IntermediateField.mem_map] at hxG
    obtain ⟨w, hw, hwx⟩ := hxG
    rw [IntermediateField.mem_fixedField_iff] at hw
    have hweq : w = ⟨x.1, genusField2p_le_octicField p e f u r s sgn x.2⟩ := Subtype.ext hwx
    rw [← hweq]; exact hw (ρ ^ 2) (Subgroup.mem_zpowers _)
  exact ⟨ρ, hord_ρ8, hord_ρ2, hfix_k, hfix_gen⟩

/-- **Cyclic quartic Galois group over $k_{\mathrm{gen}}$**: $\mathrm{Gal}(K_8 / k_{\mathrm{gen}})
\simeq C_4$ (`Multiplicative (ZMod 4)`). -/
theorem nonempty_galoisGroup_octicField_over_genusField2p_equiv
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let E := IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
    IsGalois (genusField2p p) E ∧
      IsCyclic (E ≃ₐ[genusField2p p] E) ∧
      Nonempty ((E ≃ₐ[genusField2p p] E) ≃* Multiplicative (ZMod 4)) := by
  intro E
  have hrel := relative_finranks_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  have hfin4 : Module.finrank (genusField2p p) E = 4 := hrel.2.1
  have _ : IsGalois ℚ (octicField p e f u r s sgn) :=
    isGalois_octicField_over_rat hp hef he_pos hu_pos hc4 hsgn
  have _ : FiniteDimensional ℚ (octicField p e f u r s sgn) :=
    .of_finrank_pos (by rw [finrank_octicField hp hp2 hef he_pos hu_pos hc4 hsgn]; decide)
  have _ : FiniteDimensional (genusField2p p) E :=
    .of_finrank_pos (by rw [hfin4]; decide)
  have hgalE : IsGalois (genusField2p p) E := by
    let K8 := octicField p e f u r s sgn
    let _ : Algebra ↥(genusField2p p) ↥K8 :=
      (IntermediateField.inclusion (genusField2p_le_octicField p e f u r s sgn)).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ ↥(genusField2p p) ↥K8 := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : IsGalois ↥(genusField2p p) ↥K8 :=
      IsGalois.tower_top_of_isGalois ℚ ↥(genusField2p p) ↥K8
    let eEK : ↥K8 ≃ₐ[↥(genusField2p p)] ↥E :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact eEK.transfer_galois.mp inferInstance
  have hcard4 : Nat.card (E ≃ₐ[genusField2p p] E) = 4 := by
    rw [IsGalois.card_aut_eq_finrank, hfin4]
  obtain ⟨ρ, _, hord_ρ2, _, hfix_gen⟩ :=
    exists_c8_generator_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  let τ : E ≃ₐ[genusField2p p] E :=
    { toFun := fun x => ⟨((ρ ^ 2) ⟨x.1, x.2⟩).1, ((ρ ^ 2) ⟨x.1, x.2⟩).2⟩
      invFun := fun x => ⟨((ρ ^ 2).symm ⟨x.1, x.2⟩).1, ((ρ ^ 2).symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val ((ρ ^ 2).symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg Subtype.val ((ρ ^ 2).apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y =>
        Subtype.ext (congrArg Subtype.val ((ρ ^ 2).map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y =>
        Subtype.ext (congrArg Subtype.val ((ρ ^ 2).map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun b => Subtype.ext (by
        have hb := congrArg Subtype.val (hfix_gen b)
        exact hb) }
  let res : (E ≃ₐ[genusField2p p] E) →*
      (octicField p e f u r s sgn ≃ₐ[ℚ] octicField p e f u r s sgn) :=
    { toFun := fun g =>
        { toFun := fun x => ⟨(g ⟨x.1, x.2⟩).1, (g ⟨x.1, x.2⟩).2⟩
          invFun := fun x => ⟨(g.symm ⟨x.1, x.2⟩).1, (g.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x => Subtype.ext (congrArg Subtype.val (g.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x => Subtype.ext (congrArg Subtype.val (g.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y =>
            Subtype.ext (congrArg Subtype.val (g.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y =>
            Subtype.ext (congrArg Subtype.val (g.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun q => Subtype.ext (congrArg Subtype.val
            (g.commutes (algebraMap ℚ (genusField2p p) q))) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  have hres_inj : Function.Injective res := fun g1 g2 h => by
    ext x; exact congrArg Subtype.val (AlgEquiv.congr_fun h ⟨x.1, x.2⟩)
  have hres_τ : res τ = ρ ^ 2 := by ext x; rfl
  have hord_τ : orderOf τ = 4 := by
    rw [← orderOf_injective res hres_inj τ, hres_τ, hord_ρ2]
  have hgenE : Subgroup.zpowers τ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_τ, hcard4])
  have hgen_mem : ∀ x, x ∈ Subgroup.zpowers τ := fun x => hgenE ▸ Subgroup.mem_top x
  exact ⟨hgalE, ⟨⟨τ, hgen_mem⟩⟩, ⟨(zmodMulEquivOfGenerator hgen_mem hcard4).symm⟩⟩

/-- Explicit `MulEquiv` $\mathrm{Gal}(K_8 / k_{\mathrm{gen}}) \simeq*
\mathrm{Multiplicative}\ (\mathrm{ZMod}\ 4)$. -/
noncomputable def galoisGroupOcticFieldOverGenusField2pEquiv
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let E := IntermediateField.extendScalars (genusField2p_le_octicField p e f u r s sgn)
    (E ≃ₐ[genusField2p p] E) ≃* Multiplicative (ZMod 4) :=
  Classical.choice
    (nonempty_galoisGroup_octicField_over_genusField2p_equiv hp hp2 hef he_pos hu_pos hc4 hsgn).2.2

/-- **Cyclic octic Galois group over $k = \mathbb{Q}(\sqrt{2p})$**:
$\mathrm{Gal}(K_8 / k) \simeq C_8$ (`Multiplicative (ZMod 8)`). -/
theorem nonempty_galoisGroup_octicField_over_baseField_equiv
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let E := IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)
    IsGalois (baseField p) E ∧
      IsCyclic (E ≃ₐ[baseField p] E) ∧
      Nonempty ((E ≃ₐ[baseField p] E) ≃* Multiplicative (ZMod 8)) := by
  intro E
  have hrel := relative_finranks_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  have hfin8 : Module.finrank (baseField p) E = 8 := hrel.2.2
  have _ : IsGalois ℚ (octicField p e f u r s sgn) :=
    isGalois_octicField_over_rat hp hef he_pos hu_pos hc4 hsgn
  have _ : FiniteDimensional ℚ (octicField p e f u r s sgn) :=
    .of_finrank_pos (by rw [finrank_octicField hp hp2 hef he_pos hu_pos hc4 hsgn]; decide)
  have _ : FiniteDimensional (baseField p) E :=
    .of_finrank_pos (by rw [hfin8]; decide)
  have hgalE : IsGalois (baseField p) E := by
    let K8 := octicField p e f u r s sgn
    let _ : Algebra ↥(baseField p) ↥K8 :=
      (IntermediateField.inclusion (baseField_le_octicField p e f u r s sgn)).toRingHom.toAlgebra
    have _ : IsScalarTower ℚ ↥(baseField p) ↥K8 := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have _ : IsGalois ↥(baseField p) ↥K8 := IsGalois.tower_top_of_isGalois ℚ ↥(baseField p) ↥K8
    let eEK : ↥K8 ≃ₐ[↥(baseField p)] ↥E :=
      { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
    exact eEK.transfer_galois.mp inferInstance
  have hcard8 : Nat.card (E ≃ₐ[baseField p] E) = 8 := by
    rw [IsGalois.card_aut_eq_finrank, hfin8]
  obtain ⟨ρ, hord_ρ8, _, hfix_k, _⟩ :=
    exists_c8_generator_octicField hp hp2 hef he_pos hu_pos hc4 hsgn
  let τ : E ≃ₐ[baseField p] E :=
    { toFun := fun x => ⟨(ρ ⟨x.1, x.2⟩).1, (ρ ⟨x.1, x.2⟩).2⟩
      invFun := fun x => ⟨(ρ.symm ⟨x.1, x.2⟩).1, (ρ.symm ⟨x.1, x.2⟩).2⟩
      left_inv := fun x => Subtype.ext (congrArg Subtype.val (ρ.symm_apply_apply ⟨x.1, x.2⟩))
      right_inv := fun x => Subtype.ext (congrArg Subtype.val (ρ.apply_symm_apply ⟨x.1, x.2⟩))
      map_mul' := fun x y => Subtype.ext (congrArg Subtype.val (ρ.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      map_add' := fun x y => Subtype.ext (congrArg Subtype.val (ρ.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
      commutes' := fun b => Subtype.ext (by
        have hb := congrArg Subtype.val (hfix_k b)
        exact hb) }
  let res : (E ≃ₐ[baseField p] E) →*
      (octicField p e f u r s sgn ≃ₐ[ℚ] octicField p e f u r s sgn) :=
    { toFun := fun g =>
        { toFun := fun x => ⟨(g ⟨x.1, x.2⟩).1, (g ⟨x.1, x.2⟩).2⟩
          invFun := fun x => ⟨(g.symm ⟨x.1, x.2⟩).1, (g.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x => Subtype.ext (congrArg Subtype.val (g.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x => Subtype.ext (congrArg Subtype.val (g.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y =>
            Subtype.ext (congrArg Subtype.val (g.map_mul ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y =>
            Subtype.ext (congrArg Subtype.val (g.map_add ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun q => Subtype.ext (congrArg Subtype.val
            (g.commutes (algebraMap ℚ (baseField p) q))) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  have hres_inj : Function.Injective res := fun g1 g2 h => by
    ext x; exact congrArg Subtype.val (AlgEquiv.congr_fun h ⟨x.1, x.2⟩)
  have hres_τ : res τ = ρ := by ext x; rfl
  have hord_τ : orderOf τ = 8 := by
    rw [← orderOf_injective res hres_inj τ, hres_τ, hord_ρ8]
  have hgenE : Subgroup.zpowers τ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_τ, hcard8])
  have hgen_mem : ∀ x, x ∈ Subgroup.zpowers τ := fun x => hgenE ▸ Subgroup.mem_top x
  exact ⟨hgalE, ⟨⟨τ, hgen_mem⟩⟩, ⟨(zmodMulEquivOfGenerator hgen_mem hcard8).symm⟩⟩

/-- Explicit `MulEquiv`
$\mathrm{Gal}(K_8 / k) \simeq* \mathrm{Multiplicative}\ (\mathrm{ZMod}\ 8)$. -/
noncomputable def galoisGroupOcticFieldOverBaseFieldEquiv
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {e f u r s sgn : ℤ} (hef : (p : ℤ) = e ^ 2 - 2 * f ^ 2) (he_pos : 0 < e) (hu_pos : 0 < u)
    (hc4 : u ^ 2 = e * r ^ 2 + 4 * f * r * s + 2 * e * s ^ 2)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    let E := IntermediateField.extendScalars (baseField_le_octicField p e f u r s sgn)
    (E ≃ₐ[baseField p] E) ≃* Multiplicative (ZMod 8) :=
  Classical.choice
    (nonempty_galoisGroup_octicField_over_baseField_equiv hp hp2 hef he_pos hu_pos hc4 hsgn).2.2

end Papers.arxiv_2510_10295

end
