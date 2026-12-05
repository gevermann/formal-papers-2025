module

/- Source paper attribution (adapted work):
   Authors: Bernhard Heim and Johann Stumpenhusen.
   Title: "On the Detection of Non-Roots of D'Arcais Polynomials", arXiv:2511.16276 (v1),
   https://arxiv.org/abs/2511.16276 (DOI: https://doi.org/10.1007/s40993-026-00705-6).
   Copyright © 2025 Bernhard Heim and Johann Stumpenhusen, retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties per Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source preprint. No endorsement by the original authors is implied. -/

public import Papers.arxiv_2511_16276.DArcaisPolynomials

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Papers.arxiv_2511_16276.DedekindKummerSuborders

/-!
# Detection of Non-Roots of Classical D'Arcais Polynomials in the Gaussian Integers

Formalization of Theorem 1.4, the Remark and Figure 1 near the origin, and the modulo-$3$ and
modulo-$7$ factorization proofs for classical D'Arcais polynomials $P_n^\sigma(X)$ (represented
via the canonical `PaperLib` carrier `Polynomial.dArcais ℚ n` from
`PaperLib.Combinatorics.Enumerative.DArcais`) evaluated at Gaussian integers
$a i + b \in \mathbb{Z}[i]$ (`arXiv:2511.16276v1`, §1.3 and §3.2) inside
`Papers.«arxiv-2511.16276»`.

## Main declarations

- `Papers.«arxiv-2511.16276».irreducible_map_zmod_three_mul_I_add`,
  `Papers.«arxiv-2511.16276».not_splits_map_zmod_three_mul_I_add`,
  `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_not_three_dvd`.
- `Papers.«arxiv-2511.16276».irreducible_map_zmod_seven_mul_I_add`,
  `Papers.«arxiv-2511.16276».splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_of_le_four`,
  `Papers.«arxiv-2511.16276».map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven`,
  `Papers.«arxiv-2511.16276».splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven`,
  `Papers.«arxiv-2511.16276».map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six`,
  `Papers.«arxiv-2511.16276».not_dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six`,
  `Papers.«arxiv-2511.16276».map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_five`,
  `Papers.«arxiv-2511.16276».dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_mul_seven_add_five_iff`.
- `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five`,
  `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five`.
- `Papers.«arxiv-2511.16276».dArcais_three_mul_add_one_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_three_mul_sub_one_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_three_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_neg_three_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_ofReal_pos_ne_zero`,
  `Papers.«arxiv-2511.16276».eval_dArcais_zero_zero`,
  `Papers.«arxiv-2511.16276».eval_dArcais_zero_of_pos`,
  `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_natAbs_Icc`,
  `Papers.«arxiv-2511.16276».eval_dArcais_three_neg_one`,
  `Papers.«arxiv-2511.16276».eval_dArcais_three_neg_eight`.
- `Papers.«arxiv-2511.16276».witness_mod_seven_ne_five_three_one_six`,
  `Papers.«arxiv-2511.16276».witness_subcase_one_two_zero_five`,
  `Papers.«arxiv-2511.16276».witness_subcase_one_only_one_zero_five`,
  `Papers.«arxiv-2511.16276».witness_subcase_two_only_three_zero_five`,
  `Papers.«arxiv-2511.16276».witness_subcase_three_only_six_one_five`.

## Source correspondence

- `arXiv:2511.16276v1`, §1.3, Theorem 1.4 (`\label{thm:NonRootsOnImaginaryAxisWithSigma}`,
  `paper.tex:142--154`):
  `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five`,
  `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five`, together with
  non-vacuity and subcase-independence witnesses
  `Papers.«arxiv-2511.16276».witness_mod_seven_ne_five_three_one_six`,
  `Papers.«arxiv-2511.16276».witness_subcase_one_two_zero_five`,
  `Papers.«arxiv-2511.16276».witness_subcase_one_only_one_zero_five`,
  `Papers.«arxiv-2511.16276».witness_subcase_two_only_three_zero_five`,
  `Papers.«arxiv-2511.16276».witness_subcase_three_only_six_one_five`.
- `arXiv:2511.16276v1`, §1.3, Remark and Figure 1 (`\label{Gausspic}`, `paper.tex:156--264`):
  `Papers.«arxiv-2511.16276».dArcais_three_mul_add_one_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_three_mul_sub_one_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_three_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_neg_three_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_ofReal_pos_ne_zero`,
  `Papers.«arxiv-2511.16276».eval_dArcais_zero_zero`,
  `Papers.«arxiv-2511.16276».eval_dArcais_zero_of_pos`,
  `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_natAbs_Icc`.
- `arXiv:2511.16276v1`, §3.2, Proof of Theorem 1.4 (`paper.tex:501--518`):
  `Papers.«arxiv-2511.16276».irreducible_map_zmod_three_mul_I_add`,
  `Papers.«arxiv-2511.16276».not_splits_map_zmod_three_mul_I_add`,
  `Papers.«arxiv-2511.16276».dArcais_mul_I_add_ne_zero_of_not_three_dvd`,
  `Papers.«arxiv-2511.16276».irreducible_map_zmod_seven_mul_I_add`,
  `Papers.«arxiv-2511.16276».splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_of_le_four`,
  `Papers.«arxiv-2511.16276».map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven`,
  `Papers.«arxiv-2511.16276».splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven`,
  `Papers.«arxiv-2511.16276».map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six`,
  `Papers.«arxiv-2511.16276».not_dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six`,
  `Papers.«arxiv-2511.16276».map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_five`,
  `Papers.«arxiv-2511.16276».dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_mul_seven_add_five_iff`.

## Formalization notes

- **Section 1.3, Remark after Theorem 1.4 (`arXiv:2511.16276v1`, `paper.tex:157`)**: The prose
  writes $P_n^\sigma(3k \pm 1) \neq 0$ for $k \in \mathbb{Z}$, omitting the imaginary unit $i$
  depicted on the vertical axis $i\mathbb{Z}$ in Figure 1 (`paper.tex:195--200`). On the real axis,
  $P_3^\sigma(-1) = 0$ at $k = 0$ (`Papers.«arxiv-2511.16276».eval_dArcais_three_neg_one`) and
  $P_3^\sigma(-8) = 0$ at $k = -3$ (`Papers.«arxiv-2511.16276».eval_dArcais_three_neg_eight`). The
  intended imaginary-axis non-vanishing $P_n^\sigma((3k \pm 1)i) \neq 0$ holds unconditionally for
  all $k \in \mathbb{Z}$ and $n \in \mathbb{N}$
  (`Papers.«arxiv-2511.16276».dArcais_three_mul_add_one_I_ne_zero`,
  `Papers.«arxiv-2511.16276».dArcais_three_mul_sub_one_I_ne_zero`).
-/

public section

namespace Papers.arxiv_2511_16276

open Polynomial
open scoped Papers.arxiv_2511_16276

/-! ### Modulo-3 and Modulo-7 Irreducibility of Minimal Polynomials of $a i + b$ -/

private lemma monic_irreducible_degree_shifted_sq_add_sq {p : ℕ} [Fact p.Prime]
    (hno : ∀ x : ZMod p, x ^ 2 + 1 ≠ 0) {u v : ZMod p} (hu : u ≠ 0) :
    ((X - C v) ^ 2 + C (u ^ 2)).Monic ∧ Irreducible ((X - C v) ^ 2 + C (u ^ 2)) ∧
      ((X - C v) ^ 2 + C (u ^ 2)).degree = 2 := by
  set q : (ZMod p)[X] := (X - C v) ^ 2 + C (u ^ 2)
  have hq_exp : q = X ^ 2 - C (2 * v) * X + C (v ^ 2 + u ^ 2) := by
    dsimp only [q]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hmonic : q.Monic := hq_exp ▸ (isMonicOfDegree_sub_add_two (2 * v) (v ^ 2 + u ^ 2)).monic
  have hndeg : q.natDegree = 2 :=
    hq_exp ▸ (isMonicOfDegree_sub_add_two (2 * v) (v ^ 2 + u ^ 2)).natDegree_eq
  have hdeg : q.degree = 2 := by rw [degree_eq_natDegree hmonic.ne_zero, hndeg]; rfl
  refine ⟨hmonic, irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_, hdeg⟩
  · rw [hndeg, Finset.mem_Icc]; lia
  · dsimp only [q] at hx
    rw [IsRoot.def, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_C] at hx
    refine hno ((x - v) / u) ?_
    rw [div_pow, div_add_one (pow_ne_zero 2 hu), hx, zero_div]

private lemma map_zmod_minpoly_int_mul_I_add {p : ℕ} {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) (b : ℤ) :
    (minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod p)) =
      (X - C (b : ZMod p)) ^ 2 + C ((a : ZMod p) ^ 2) := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ dvd_zero (p : ℤ))
  simp [minpoly_int_mul_I_add ha0 b]

private lemma not_dvd_of_irreducible_degree_two_of_splits {p : ℕ} [Fact p.Prime]
    {q f : (ZMod p)[X]} (hq_irr : Irreducible q) (hq_deg : q.degree = 2) (hf0 : f ≠ 0)
    (hf_sp : f.Splits) : ¬ q ∣ f := by
  intro hdvd
  have hndeg1 : q.natDegree = 1 :=
    (hf_sp.of_dvd hf0 hdvd).natDegree_eq_one_of_irreducible hq_irr
  rw [degree_eq_natDegree hq_irr.ne_zero, hndeg1] at hq_deg
  exact absurd hq_deg (by decide)

/-- When $3 \nmid a$, the reduction modulo $3$ of $\mathrm{minpoly}_{\mathbb{Z}}(a i + b)$ is monic
and irreducible of degree $2$ over $\mathbb{F}_3$. -/
theorem irreducible_map_zmod_three_mul_I_add {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (b : ℤ) :
    ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 3))).Monic ∧
      Irreducible
        ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 3))) ∧
      ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 3))).degree = 2 := by
  have hno : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha3 : (a : ZMod 3) ≠ 0 := fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp h0)
  rw [map_zmod_minpoly_int_mul_I_add ha b]
  exact monic_irreducible_degree_shifted_sq_add_sq hno ha3

/-- When $3 \nmid a$, the reduction modulo $3$ of $\mathrm{minpoly}_{\mathbb{Z}}(a i + b)$ does not
split into linear factors over $\mathbb{F}_3$. -/
theorem not_splits_map_zmod_three_mul_I_add {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a) (b : ℤ) :
    ¬ ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 3))).Splits := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨_, hirr, hdeg⟩ := irreducible_map_zmod_three_mul_I_add ha b
  exact fun hsp ↦ not_dvd_of_irreducible_degree_two_of_splits hirr hdeg hirr.ne_zero hsp dvd_rfl

/-- Modulo-$3$ non-vanishing criterion: if $3 \nmid a$, then $P_n^\sigma(a i + b) \neq 0$ for all
$b \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem dArcais_mul_I_add_ne_zero_of_not_three_dvd {a : ℤ} (ha : ¬ (3 : ℤ) ∣ a)
    (b : ℤ) (n : ℕ) :
    Polynomial.aeval ((a : ℂ) * Complex.I + (b : ℂ)) (Polynomial.dArcais ℚ n) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro h0
  rw [← dArcaisPoly_sigmaOneZ_eq_dArcais] at h0
  have hint : IsIntegral ℤ ((a : ℂ) * Complex.I + (b : ℂ)) :=
    isIntegral_of_aeval_dArcaisPoly_eq_zero sigmaOneZ_one h0
  have hdvd :
      ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 3))) ∣
        (scaledDArcaisPoly sigmaOneZ n).map (Int.castRingHom (ZMod 3)) :=
    Polynomial.map_dvd (Int.castRingHom (ZMod 3))
      (minpoly_int_dvd_scaledDArcaisPoly_of_aeval_eq_zero hint h0)
  have hsp : ((scaledDArcaisPoly sigmaOneZ n).map (Int.castRingHom (ZMod 3))).Splits :=
    splits_map_scaledDArcaisPoly_three sigmaOneZ_one
      (Or.inr (by rw [sigmaOneZ_three]; decide)) n
  have hnz : (scaledDArcaisPoly sigmaOneZ n).map (Int.castRingHom (ZMod 3)) ≠ 0 :=
    ((monic_scaledDArcaisPoly sigmaOneZ_one n).map (Int.castRingHom (ZMod 3))).ne_zero
  obtain ⟨_, hirr, hdeg⟩ := irreducible_map_zmod_three_mul_I_add ha b
  exact not_dvd_of_irreducible_degree_two_of_splits hirr hdeg hnz hsp hdvd

/-- When $7 \nmid a$, the reduction modulo $7$ of $\mathrm{minpoly}_{\mathbb{Z}}(a i + b)$ is monic
and irreducible of degree $2$ over $\mathbb{F}_7$. -/
theorem irreducible_map_zmod_seven_mul_I_add {a : ℤ} (ha : ¬ (7 : ℤ) ∣ a) (b : ℤ) :
    ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 7))).Monic ∧
      Irreducible
        ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 7))) ∧
      ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 7))).degree = 2 := by
  have hno : ∀ x : ZMod 7, x ^ 2 + 1 ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ha7 : (a : ZMod 7) ≠ 0 := fun h0 ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp h0)
  rw [map_zmod_minpoly_int_mul_I_add ha b]
  exact monic_irreducible_degree_shifted_sq_add_sq hno ha7

/-! ### Modulo-7 Factorizations and Divisibility of $A_n^\sigma(X)$ -/

/-- For $0 \le r \le 4$, $A_r^\sigma(X) \pmod 7$ splits into linear factors over $\mathbb{F}_7$. -/
theorem splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_of_le_four {r : ℕ} (hr : r ≤ 4) :
    ((scaledDArcaisPoly sigmaOneZ r).map (Int.castRingHom (ZMod 7))).Splits := by
  interval_cases r
  · rw [scaledDArcaisPoly_sigmaOneZ_zero, Polynomial.map_one]
    exact Splits.one
  · rw [scaledDArcaisPoly_sigmaOneZ_one, Polynomial.map_X]
    exact Splits.X
  · rw [scaledDArcaisPoly_sigmaOneZ_two, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    exact Splits.X.mul (Splits.X_add_C _)
  · rw [scaledDArcaisPoly_sigmaOneZ_three]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ← C_1]
    exact (Splits.X.mul (Splits.X_add_C _)).mul (Splits.X_add_C _)
  · rw [scaledDArcaisPoly_sigmaOneZ_four]
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ← C_1]
    exact ((Splits.X.mul (Splits.X_add_C _)).mul (Splits.X_add_C _)).mul (Splits.X_add_C _)

/-- Modulo $7$, $A_7^\sigma(X) \equiv X (X^6 - 1) \pmod 7$. -/
theorem map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven :
    (scaledDArcaisPoly sigmaOneZ 7).map (Int.castRingHom (ZMod 7)) = X * (X ^ 6 - 1) := by
  rw [map_scaledDArcaisPoly_prime sigmaOneZ_one (by decide : Nat.Prime 7), sigmaOneZ_seven]
  simp only [Nat.reduceSub, show ((8 : ℤ) : ZMod 7) = 1 by decide, C_1]

/-- Modulo $7$, $A_7^\sigma(X) \pmod 7$ splits into linear factors over $\mathbb{F}_7$. -/
theorem splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven :
    ((scaledDArcaisPoly sigmaOneZ 7).map (Int.castRingHom (ZMod 7))).Splits := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (splits_map_scaledDArcaisPoly_prime_iff sigmaOneZ_one (p := 7)).mpr
    (Or.inr (sigmaOneZ_prime_modEq_one (by decide : Nat.Prime 7)))

/-- Modulo $7$, $A_6^\sigma(X) \equiv X (X + 3) (X + 1) (X^3 - X^2 - X + 4) \pmod 7$. -/
theorem map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six :
    (scaledDArcaisPoly sigmaOneZ 6).map (Int.castRingHom (ZMod 7)) =
      X * (X + 3) * (X + 1) * (X ^ 3 - X ^ 2 - X + 4) := by
  have h10 : (10 : ZMod 7) = 3 := by decide
  have h34 : (34 : ZMod 7) = -1 := by decide
  have h181 : (181 : ZMod 7) = -1 := by decide
  have h144 : (144 : ZMod 7) = 4 := by decide
  rw [scaledDArcaisPoly_sigmaOneZ_six]
  simp only [C_ofNat, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  simp only [← C_ofNat (R := ZMod 7), h10, h34, h181, h144, map_neg, C_1]
  simp only [C_ofNat]; ring

/-- No monic irreducible polynomial of degree $2$ in $\mathbb{F}_7[X]$ divides
$A_6^\sigma(X) \pmod 7$. -/
theorem not_dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six {q : (ZMod 7)[X]}
    (hq_monic : q.Monic) (hq_irr : Irreducible q) (hq_deg : q.degree = 2) :
    ¬ q ∣ (scaledDArcaisPoly sigmaOneZ 6).map (Int.castRingHom (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six]
  intro hdvd
  rcases hq_irr.prime.dvd_mul.mp hdvd with hlin | hcUb
  · have hsp : ((X * (X + 3) * (X + 1) : (ZMod 7)[X])).Splits := by
      simp only [← C_ofNat, ← C_1]
      exact (Splits.X.mul (Splits.X_add_C _)).mul (Splits.X_add_C _)
    have hnz : (X * (X + 3) * (X + 1) : (ZMod 7)[X]) ≠ 0 := by
      have hmon : (X * (X + 3) * (X + 1) : (ZMod 7)[X]).Monic := by monicity!
      exact hmon.ne_zero
    exact not_dvd_of_irreducible_degree_two_of_splits hq_irr hq_deg hnz hsp hlin
  · have hmon6 : (X ^ 3 - X ^ 2 - X + 4 : (ZMod 7)[X]).Monic := by monicity!
    have hq_eq : q = X ^ 3 - X ^ 2 - X + 4 :=
      eq_of_monic_of_associated hq_monic hmon6
        (hq_irr.associated_of_dvd irreducible_zmod_seven_h6 hcUb)
    have hnd6 : (X ^ 3 - X ^ 2 - X + 4 : (ZMod 7)[X]).natDegree = 3 := by compute_degree!
    rw [hq_eq, degree_eq_natDegree hmon6.ne_zero, hnd6] at hq_deg
    exact absurd hq_deg (by decide)

/-- Modulo $7$, $A_5^\sigma(X) \equiv X (X + 6) (X + 3) (X^2 + 1) \pmod 7$. -/
theorem map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_five :
    (scaledDArcaisPoly sigmaOneZ 5).map (Int.castRingHom (ZMod 7)) =
      X * (X + 6) * (X + 3) * (X ^ 2 + 1) := by
  rw [scaledDArcaisPoly_sigmaOneZ_five]
  simp only [C_ofNat, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat]
  simp only [← C_ofNat (R := ZMod 7), show (21 : ZMod 7) = 0 from rfl,
    show (8 : ZMod 7) = 1 from rfl, C_0, zero_mul, add_zero, C_1]

/-- Exact divisibility criterion modulo $7$ for $n = 7\ell + 5$: when $7 \nmid a$, the monic
irreducible quadratic $(X - b)^2 + a^2 \in \mathbb{F}_7[X]$ divides
$A_{7\ell + 5}^\sigma(X) \pmod 7$ if and only if $7 \mid b$ and $a \equiv \pm 1 \pmod 7$. -/
theorem dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_mul_seven_add_five_iff {a : ℤ}
    (ha : ¬ (7 : ℤ) ∣ a) (b : ℤ) (ℓ : ℕ) :
    (X - C (b : ZMod 7)) ^ 2 + C ((a : ZMod 7) ^ 2) ∣
        (scaledDArcaisPoly sigmaOneZ (ℓ * 7 + 5)).map (Int.castRingHom (ZMod 7)) ↔
      (7 : ℤ) ∣ b ∧ (a ≡ 1 [ZMOD 7] ∨ a ≡ -1 [ZMOD 7]) := by
  have h20 : (2 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  set q : (ZMod 7)[X] := (X - C (b : ZMod 7)) ^ 2 + C ((a : ZMod 7) ^ 2)
  have hq_min : (minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 7)) = q :=
    map_zmod_minpoly_int_mul_I_add ha b
  obtain ⟨hq_monic, hq_irr, hq_deg⟩ :=
    hq_min ▸ irreducible_map_zmod_seven_mul_I_add ha b
  rw [map_scaledDArcaisPoly_mul_add sigmaOneZ_one (by decide : Nat.Prime 7) ℓ 5,
    map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_five]
  constructor
  · intro hdvd
    have hdvd_h5 : q ∣ (X ^ 2 + 1 : (ZMod 7)[X]) := by
      rcases hq_irr.prime.dvd_mul.mp hdvd with hdvd5 | hdvd7_pow
      · rcases hq_irr.prime.dvd_mul.mp hdvd5 with hlin | hh5
        · have hsp : ((X * (X + 6) * (X + 3) : (ZMod 7)[X])).Splits := by
            simp only [← C_ofNat]
            exact (Splits.X.mul (Splits.X_add_C _)).mul (Splits.X_add_C _)
          have hnz : (X * (X + 6) * (X + 3) : (ZMod 7)[X]) ≠ 0 := by
            have hmon : (X * (X + 6) * (X + 3) : (ZMod 7)[X]).Monic := by monicity!
            exact hmon.ne_zero
          exact False.elim (not_dvd_of_irreducible_degree_two_of_splits hq_irr hq_deg hnz hsp hlin)
        · exact hh5
      · have hdvd7 : q ∣ (scaledDArcaisPoly sigmaOneZ 7).map (Int.castRingHom (ZMod 7)) :=
          hq_irr.prime.dvd_of_dvd_pow hdvd7_pow
        have hnz7 : (scaledDArcaisPoly sigmaOneZ 7).map (Int.castRingHom (ZMod 7)) ≠ 0 :=
          ((monic_scaledDArcaisPoly sigmaOneZ_one 7).map (Int.castRingHom (ZMod 7))).ne_zero
        exact False.elim (not_dvd_of_irreducible_degree_two_of_splits hq_irr hq_deg hnz7
          splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven hdvd7)
    have hmon5 : (X ^ 2 + 1 : (ZMod 7)[X]).Monic := by monicity!
    have hq_eq : q = X ^ 2 + 1 :=
      eq_of_monic_of_associated hq_monic hmon5
        (hq_irr.associated_of_dvd irreducible_zmod_seven_h5 hdvd_h5)
    have hev0 : (b : ZMod 7) ^ 2 + (a : ZMod 7) ^ 2 = 1 := by
      simpa [q] using congrArg (eval 0) hq_eq
    have hev1 : (1 - (b : ZMod 7)) ^ 2 + (a : ZMod 7) ^ 2 = 2 := by
      simpa [q, one_add_one_eq_two] using congrArg (eval 1) hq_eq
    have h2b : (2 : ZMod 7) * (b : ZMod 7) = 0 := by linear_combination hev0 - hev1
    have hb0 : (b : ZMod 7) = 0 := (mul_eq_zero.mp h2b).resolve_left h20
    have hc0 : (a : ZMod 7) ^ 2 = 1 := by linear_combination hev0 - (b : ZMod 7) * hb0
    refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp hb0, ?_⟩
    rcases sq_eq_one_iff.mp hc0 with ha1 | ha_neg1
    · exact Or.inl ((ZMod.intCast_eq_intCast_iff a 1 7).mp (by simpa using ha1))
    · exact Or.inr ((ZMod.intCast_eq_intCast_iff a (-1) 7).mp (by simpa using ha_neg1))
  · rintro ⟨hb7, ha_mod⟩
    have hb0 : (b : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mpr hb7
    have ha_sq : (a : ZMod 7) ^ 2 = 1 := by
      rcases ha_mod with ha1 | ha_neg1
      · have h1 : (a : ZMod 7) = 1 := by
          simpa using (ZMod.intCast_eq_intCast_iff a 1 7).mpr ha1
        rw [h1, one_pow]
      · have h1 : (a : ZMod 7) = -1 := by
          simpa using (ZMod.intCast_eq_intCast_iff a (-1) 7).mpr ha_neg1
        rw [h1, neg_one_sq]
    have hq_eq : q = X ^ 2 + 1 := by
      dsimp only [q]
      rw [hb0, ha_sq, C_0, sub_zero, C_1]
    rw [hq_eq]
    exact (dvd_mul_left (X ^ 2 + 1) (X * (X + 6) * (X + 3))).trans (dvd_mul_right _ _)

/-! ### Non-Roots of $P_n^\sigma(X)$ in $\mathbb{Z}[i]$ -/

/-- Theorem 1.4(1): for $a, b \in \mathbb{Z}$ and $n \in \mathbb{N}$, if $n \not\equiv 5 \pmod 7$
and $21 \nmid a$, then $P_n^\sigma(a i + b) \neq 0$. -/
theorem dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five {a b : ℤ} {n : ℕ}
    (hn : ¬ n ≡ 5 [MOD 7]) (ha : ¬ (21 : ℤ) ∣ a) :
    Polynomial.aeval ((a : ℂ) * Complex.I + (b : ℂ)) (Polynomial.dArcais ℚ n) ≠ 0 := by
  by_cases h3 : (3 : ℤ) ∣ a
  · have : Fact (Nat.Prime 7) := ⟨by decide⟩
    have ha7 : ¬ (7 : ℤ) ∣ a := fun h7 ↦ ha <| by
      have hcop : IsCoprime (3 : ℤ) 7 := by decide
      simpa using hcop.mul_dvd h3 h7
    intro h0
    rw [← dArcaisPoly_sigmaOneZ_eq_dArcais] at h0
    have hint : IsIntegral ℤ ((a : ℂ) * Complex.I + (b : ℂ)) :=
      isIntegral_of_aeval_dArcaisPoly_eq_zero sigmaOneZ_one h0
    obtain ⟨hq_monic, hq_irr, hq_deg⟩ := irreducible_map_zmod_seven_mul_I_add ha7 b
    have hdvd :
        ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 7))) ∣
          (scaledDArcaisPoly sigmaOneZ n).map (Int.castRingHom (ZMod 7)) :=
      Polynomial.map_dvd (Int.castRingHom (ZMod 7))
        (minpoly_int_dvd_scaledDArcaisPoly_of_aeval_eq_zero hint h0)
    rw [show n = n / 7 * 7 + n % 7 by rw [mul_comm, Nat.div_add_mod],
      map_scaledDArcaisPoly_mul_add sigmaOneZ_one (by decide : Nat.Prime 7) (n / 7) (n % 7)] at hdvd
    rcases hq_irr.prime.dvd_mul.mp hdvd with hdvd_rem | hdvd7_pow
    · have hmod_ne5 : n % 7 ≠ 5 := fun h5 ↦ hn (by change n % 7 = 5 % 7; rw [h5])
      have hmod_lt : n % 7 < 7 := Nat.mod_lt n (by decide)
      rcases (show n % 7 ≤ 4 ∨ n % 7 = 6 by lia) with hle4 | heq6
      · have hnz : (scaledDArcaisPoly sigmaOneZ (n % 7)).map (Int.castRingHom (ZMod 7)) ≠ 0 :=
          ((monic_scaledDArcaisPoly sigmaOneZ_one (n % 7)).map (Int.castRingHom (ZMod 7))).ne_zero
        exact not_dvd_of_irreducible_degree_two_of_splits hq_irr hq_deg hnz
          (splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_of_le_four hle4) hdvd_rem
      · rw [heq6] at hdvd_rem
        exact not_dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_six hq_monic hq_irr hq_deg hdvd_rem
    · have hdvd7 :
          ((minpoly ℤ ((a : ℂ) * Complex.I + (b : ℂ))).map (Int.castRingHom (ZMod 7))) ∣
            (scaledDArcaisPoly sigmaOneZ 7).map (Int.castRingHom (ZMod 7)) :=
        hq_irr.prime.dvd_of_dvd_pow hdvd7_pow
      have hnz7 : (scaledDArcaisPoly sigmaOneZ 7).map (Int.castRingHom (ZMod 7)) ≠ 0 :=
        ((monic_scaledDArcaisPoly sigmaOneZ_one 7).map (Int.castRingHom (ZMod 7))).ne_zero
      exact not_dvd_of_irreducible_degree_two_of_splits hq_irr hq_deg hnz7
        splits_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_seven hdvd7
  · exact dArcais_mul_I_add_ne_zero_of_not_three_dvd h3 b n

/-- Theorem 1.4(2): for $a, b \in \mathbb{Z}$ and $n \in \mathbb{N}$ with $n \equiv 5 \pmod 7$,
if either (i) $3 \nmid a$, or (ii) $a \not\equiv 0, \pm 1 \pmod 7$, or
(iii) $7 \nmid a$ and $7 \nmid b$, then $P_n^\sigma(a i + b) \neq 0$. -/
theorem dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five {a b : ℤ} {n : ℕ}
    (hn : n ≡ 5 [MOD 7])
    (hab : ¬ (3 : ℤ) ∣ a ∨
      (¬ a ≡ 0 [ZMOD 7] ∧ ¬ a ≡ 1 [ZMOD 7] ∧ ¬ a ≡ -1 [ZMOD 7]) ∨
      (¬ (7 : ℤ) ∣ a ∧ ¬ (7 : ℤ) ∣ b)) :
    Polynomial.aeval ((a : ℂ) * Complex.I + (b : ℂ)) (Polynomial.dArcais ℚ n) ≠ 0 := by
  rcases hab with h3 | h_rest
  · exact dArcais_mul_I_add_ne_zero_of_not_three_dvd h3 b n
  · have hn_eq : n = n / 7 * 7 + 5 := by
      calc
        n = 7 * (n / 7) + n % 7 := (Nat.div_add_mod n 7).symm
        _ = n / 7 * 7 + 5 := by rw [mul_comm, hn]
    have h7_not : ¬ (7 : ℤ) ∣ a ∧ ¬ ((7 : ℤ) ∣ b ∧ (a ≡ 1 [ZMOD 7] ∨ a ≡ -1 [ZMOD 7])) := by
      rcases h_rest with ⟨ha0, ha1, ha_neg1⟩ | ⟨ha7, hb7⟩
      · refine ⟨fun h7 ↦ ha0 (Int.modEq_zero_iff_dvd.mpr h7), fun ⟨_, hpm⟩ ↦ ?_⟩
        exact hpm.elim ha1 ha_neg1
      · exact ⟨ha7, fun ⟨hb, _⟩ ↦ hb7 hb⟩
    intro h0
    rw [← dArcaisPoly_sigmaOneZ_eq_dArcais] at h0
    have hint : IsIntegral ℤ ((a : ℂ) * Complex.I + (b : ℂ)) :=
      isIntegral_of_aeval_dArcaisPoly_eq_zero sigmaOneZ_one h0
    have hdvd :
        (X - C (b : ZMod 7)) ^ 2 + C ((a : ZMod 7) ^ 2) ∣
          (scaledDArcaisPoly sigmaOneZ (n / 7 * 7 + 5)).map (Int.castRingHom (ZMod 7)) := by
      rw [← map_zmod_minpoly_int_mul_I_add h7_not.1 b, ← hn_eq]
      exact Polynomial.map_dvd (Int.castRingHom (ZMod 7))
        (minpoly_int_dvd_scaledDArcaisPoly_of_aeval_eq_zero hint h0)
    exact h7_not.2
      ((dvd_map_zmod_seven_scaledDArcaisPoly_sigmaOneZ_mul_seven_add_five_iff h7_not.1 b
        (n / 7)).mp hdvd)

/-! ### Imaginary-Axis Non-Roots, Real-Axis Counterexamples, and Bounded-Ordinate Strip -/

/-- Non-vanishing $P_n^\sigma((3k + 1)i) \neq 0$ along the imaginary axis for all $k \in \mathbb{Z}$
and $n \in \mathbb{N}$. -/
theorem dArcais_three_mul_add_one_I_ne_zero (k : ℤ) (n : ℕ) :
    Polynomial.aeval (((3 * k + 1 : ℤ) : ℂ) * Complex.I) (Polynomial.dArcais ℚ n) ≠ 0 := by
  have hndvd : ¬ (3 : ℤ) ∣ 3 * k + 1 := by lia
  simpa using dArcais_mul_I_add_ne_zero_of_not_three_dvd hndvd 0 n

/-- Non-vanishing $P_n^\sigma((3k - 1)i) \neq 0$ along the imaginary axis for all $k \in \mathbb{Z}$
and $n \in \mathbb{N}$. -/
theorem dArcais_three_mul_sub_one_I_ne_zero (k : ℤ) (n : ℕ) :
    Polynomial.aeval (((3 * k - 1 : ℤ) : ℂ) * Complex.I) (Polynomial.dArcais ℚ n) ≠ 0 := by
  have hndvd : ¬ (3 : ℤ) ∣ 3 * k - 1 := by lia
  simpa using dArcais_mul_I_add_ne_zero_of_not_three_dvd hndvd 0 n

/-- Non-vanishing $P_n^\sigma(3 i) \neq 0$ for every $n \in \mathbb{N}$. -/
theorem dArcais_three_I_ne_zero (n : ℕ) :
    Polynomial.aeval ((3 : ℂ) * Complex.I) (Polynomial.dArcais ℚ n) ≠ 0 := by
  by_cases hn : n ≡ 5 [MOD 7]
  · simpa using dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five (a := 3) (b := 0) hn
      (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))
  · simpa using dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five (a := 3) (b := 0) hn
      (by decide)

/-- Non-vanishing $P_n^\sigma(-3 i) \neq 0$ for every $n \in \mathbb{N}$. -/
theorem dArcais_neg_three_I_ne_zero (n : ℕ) :
    Polynomial.aeval ((-3 : ℂ) * Complex.I) (Polynomial.dArcais ℚ n) ≠ 0 := by
  by_cases hn : n ≡ 5 [MOD 7]
  · simpa using dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five (a := -3) (b := 0) hn
      (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))
  · simpa using dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five (a := -3) (b := 0) hn
      (by decide)

/-- Positive real half-line non-vanishing: for every real $x > 0$ and $n \in \mathbb{N}$,
$P_n^\sigma(x) \neq 0$. -/
theorem dArcais_ofReal_pos_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Polynomial.aeval (x : ℂ) (Polynomial.dArcais ℚ n) ≠ 0 := by
  rw [← dArcaisPoly_sigmaOneZ_eq_dArcais]
  rcases n with _ | n
  · rw [dArcaisPoly_zero, map_one]
    exact one_ne_zero
  · have hcast : (x : ℂ) = IsScalarTower.toAlgHom ℚ ℝ ℂ x := rfl
    rw [hcast, aeval_algHom_apply]
    refine Complex.ofReal_ne_zero.mpr (ne_of_gt ?_)
    rw [← mul_X_reducedDArcaisPoly_of_pos (g := sigmaOneZ) (Nat.succ_pos n), map_mul, aeval_X]
    exact mul_pos hx (aeval_reducedDArcaisPoly_sigmaOneZ_pos (Nat.succ_pos n) hx.le)

/-- Origin evaluation for $n = 0$: $P_0^\sigma(0) = 1$, so $(0, 0)$ is a non-root when
$n = 0$. -/
theorem eval_dArcais_zero_zero :
    (Polynomial.dArcais ℚ 0).eval 0 = 1 := by
  rw [Polynomial.dArcais_zero, eval_one]

/-- Origin evaluation for $n \ge 1$: $P_n^\sigma(0) = 0$, so $(0, 0)$ is a root for every
$n \ge 1$. -/
theorem eval_dArcais_zero_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.dArcais ℚ n).eval 0 = 0 := by
  rw [Polynomial.eval_zero_dArcais, ite_eq_right (by lia)]

/-- Non-vanishing across the horizontal strip of non-real Gaussian integers with bounded imaginary
part: for every $a \in \mathbb{Z}$ with $1 \le |a| \le 5$, all $b \in \mathbb{Z}$, and all
$n \in \mathbb{N}$, $P_n^\sigma(a i + b) \neq 0$. -/
theorem dArcais_mul_I_add_ne_zero_of_natAbs_Icc {a : ℤ} (ha1 : 1 ≤ a.natAbs)
    (ha5 : a.natAbs ≤ 5) (b : ℤ) (n : ℕ) :
    Polynomial.aeval ((a : ℂ) * Complex.I + (b : ℂ)) (Polynomial.dArcais ℚ n) ≠ 0 := by
  by_cases h3 : (3 : ℤ) ∣ a
  · have h3_nat : 3 ∣ a.natAbs := Int.natAbs_dvd_natAbs.mpr h3
    have habs3 : a.natAbs = 3 := by lia
    rcases Int.natAbs_eq_iff.mp habs3 with rfl | rfl
    · by_cases hn : n ≡ 5 [MOD 7]
      · exact dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five hn
          (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))
      · exact dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five hn (by decide)
    · by_cases hn : n ≡ 5 [MOD 7]
      · exact dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five hn
          (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))
      · exact dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five hn (by decide)
  · exact dArcais_mul_I_add_ne_zero_of_not_three_dvd h3 b n

/-- Negative real integer root $P_3^\sigma(-1) = 0$ at $-1 = 3 \cdot 0 - 1$. -/
theorem eval_dArcais_three_neg_one :
    (Polynomial.dArcais ℚ 3).eval (-1) = 0 := by
  rw [← dArcaisPoly_sigmaOneZ_eq_dArcais, dArcaisPoly_def, scaledDArcaisPoly_sigmaOneZ_three]
  simp only [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one, eq_intCast, eval_mul, eval_add, eval_X, eval_C, eval_one]
  norm_num

/-- Negative real integer root $P_3^\sigma(-8) = 0$ at $-8 = 3 \cdot (-3) + 1$. -/
theorem eval_dArcais_three_neg_eight :
    (Polynomial.dArcais ℚ 3).eval (-8) = 0 := by
  rw [← dArcaisPoly_sigmaOneZ_eq_dArcais, dArcaisPoly_def, scaledDArcaisPoly_sigmaOneZ_three]
  simp only [smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_one, eq_intCast, eval_mul, eval_add, eval_X, eval_C, eval_one]
  norm_num

/-! ### Non-Vacuity and Subcase-Independence Witnesses -/

/-- Non-real Gaussian integer witness $(a, b, n) = (3, 1, 6)$ with $3 \mid a$:
$3 i + 1 \notin \mathbb{R}$, $6 \not\equiv 5 \pmod 7$, $21 \nmid 3$, and
$P_6^\sigma(3 i + 1) \neq 0$. -/
theorem witness_mod_seven_ne_five_three_one_six :
    (((3 : ℤ) : ℂ) * Complex.I + ((1 : ℤ) : ℂ)).im ≠ 0 ∧
      ¬ (6 : ℕ) ≡ 5 [MOD 7] ∧
      (3 : ℤ) ∣ 3 ∧
      ¬ (21 : ℤ) ∣ 3 ∧
      Polynomial.aeval (((3 : ℤ) : ℂ) * Complex.I + ((1 : ℤ) : ℂ))
        (Polynomial.dArcais ℚ 6) ≠ 0 := by
  refine ⟨by norm_num, by decide, dvd_rfl, by decide, ?_⟩
  exact dArcais_mul_I_add_ne_zero_of_mod_seven_ne_five (by decide) (by decide)

/-- Witness $(a, b, n) = (2, 0, 5)$ separating condition $3 \nmid a$ from condition
$(7 \nmid a \wedge 7 \nmid b)$ when $n \equiv 5 \pmod 7$: $2 i \notin \mathbb{R}$,
$3 \nmid 2$ holds while $7 \mid 0$, and $P_5^\sigma(2 i) \neq 0$. -/
theorem witness_subcase_one_two_zero_five :
    (((2 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ)).im ≠ 0 ∧
      (5 : ℕ) ≡ 5 [MOD 7] ∧
      ¬ (3 : ℤ) ∣ 2 ∧
      ¬ (¬ (7 : ℤ) ∣ (2 : ℤ) ∧ ¬ (7 : ℤ) ∣ (0 : ℤ)) ∧
      Polynomial.aeval (((2 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ))
        (Polynomial.dArcais ℚ 5) ≠ 0 := by
  refine ⟨by norm_num, rfl, by decide, by decide, ?_⟩
  exact dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five rfl (Or.inl (by decide))

/-- Witness $(a, b, n) = (1, 0, 5)$ satisfying $3 \nmid a$ while failing both
$a \not\equiv 0, \pm 1 \pmod 7$ and $(7 \nmid a \wedge 7 \nmid b)$. -/
theorem witness_subcase_one_only_one_zero_five :
    (((1 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ)).im ≠ 0 ∧
      (5 : ℕ) ≡ 5 [MOD 7] ∧
      ¬ (3 : ℤ) ∣ 1 ∧
      ¬ (¬ (1 : ℤ) ≡ 0 [ZMOD 7] ∧ ¬ (1 : ℤ) ≡ 1 [ZMOD 7] ∧ ¬ (1 : ℤ) ≡ -1 [ZMOD 7]) ∧
      ¬ (¬ (7 : ℤ) ∣ (1 : ℤ) ∧ ¬ (7 : ℤ) ∣ (0 : ℤ)) ∧
      Polynomial.aeval (((1 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ))
        (Polynomial.dArcais ℚ 5) ≠ 0 := by
  refine ⟨by norm_num, rfl, by decide, by decide, by decide, ?_⟩
  exact dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five rfl (Or.inl (by decide))

/-- Witness $(a, b, n) = (3, 0, 5)$ satisfying $a \not\equiv 0, \pm 1 \pmod 7$ while failing both
$3 \nmid a$ and $(7 \nmid a \wedge 7 \nmid b)$. -/
theorem witness_subcase_two_only_three_zero_five :
    (((3 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ)).im ≠ 0 ∧
      (5 : ℕ) ≡ 5 [MOD 7] ∧
      (¬ (3 : ℤ) ≡ 0 [ZMOD 7] ∧ ¬ (3 : ℤ) ≡ 1 [ZMOD 7] ∧ ¬ (3 : ℤ) ≡ -1 [ZMOD 7]) ∧
      ¬ ¬ (3 : ℤ) ∣ 3 ∧
      ¬ (¬ (7 : ℤ) ∣ (3 : ℤ) ∧ ¬ (7 : ℤ) ∣ (0 : ℤ)) ∧
      Polynomial.aeval (((3 : ℤ) : ℂ) * Complex.I + ((0 : ℤ) : ℂ))
        (Polynomial.dArcais ℚ 5) ≠ 0 := by
  refine ⟨by norm_num, rfl, ⟨by decide, by decide, by decide⟩, by decide, by decide, ?_⟩
  exact dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five rfl
    (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))

/-- Witness $(a, b, n) = (6, 1, 5)$ satisfying $(7 \nmid a \wedge 7 \nmid b)$ while failing both
$3 \nmid a$ and $a \not\equiv 0, \pm 1 \pmod 7$. -/
theorem witness_subcase_three_only_six_one_five :
    (((6 : ℤ) : ℂ) * Complex.I + ((1 : ℤ) : ℂ)).im ≠ 0 ∧
      (5 : ℕ) ≡ 5 [MOD 7] ∧
      (¬ (7 : ℤ) ∣ (6 : ℤ) ∧ ¬ (7 : ℤ) ∣ (1 : ℤ)) ∧
      ¬ ¬ (3 : ℤ) ∣ 6 ∧
      ¬ (¬ (6 : ℤ) ≡ 0 [ZMOD 7] ∧ ¬ (6 : ℤ) ≡ 1 [ZMOD 7] ∧ ¬ (6 : ℤ) ≡ -1 [ZMOD 7]) ∧
      Polynomial.aeval (((6 : ℤ) : ℂ) * Complex.I + ((1 : ℤ) : ℂ))
        (Polynomial.dArcais ℚ 5) ≠ 0 := by
  refine ⟨by norm_num, rfl, ⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  exact dArcais_mul_I_add_ne_zero_of_mod_seven_eq_five rfl
    (Or.inr (Or.inr ⟨by decide, by decide⟩))

end Papers.arxiv_2511_16276
