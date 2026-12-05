module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_14359.MainTheorem

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots

/-!
# Sharpness Counterexample for Multiplicity Sum $2n + 3$

This module formalizes the sharpness counterexample (`\eqref{avel}`) of Hakopian and Khachatryan
(*On the extension of a class of Hermite multivariate interpolation problems*, `arXiv:2509.14359`):
for every $n \ge 3$, the bivariate $(\le)$-scheme
$\mathcal{N} = \{n - 1, 1, \ldots, 1; n\}^2$ ($n + 4$ simple points) satisfies
$\sum_{i=1}^{n+5} n_i = 2n + 3$. Placing $x^{(1)}, \ldots, x^{(n+3)}$ on an irreducible conic
$\beta$ and $x^{(1)}, x^{(n+4)}, x^{(n+5)}$ on a line $\alpha$ meeting $\beta$ only at $x^{(1)}$
yields an injective configuration with $\alpha^{\#}_{\mathcal{N}, \mathcal{X}} = n + 1$ and
$\beta^{\#}_{\mathcal{N}, \mathcal{X}} = 2n + 1$ that satisfies both the $l/(n+1)$-condition and
the $c/(2n+1)$-condition while failing $n$-solvability.

## Main declarations

* `Papers.arxiv_2509_14359.sharpnessMult`: multiplicity tuple for the sharpness counterexample
  scheme $\{n - 1, 1, \ldots, 1; n\}^2$ (`\eqref{avel}`).
* `Papers.arxiv_2509_14359.sharpnessMult_zero`,
  `Papers.arxiv_2509_14359.sharpnessMult_succ`: evaluation lemmas for `sharpnessMult`.
* `Papers.arxiv_2509_14359.exists_not_isNSolvable_of_sum_eq_two_mul_add_three`:
  the sharpness counterexample (`\eqref{avel}`) for $\sum n_i = 2n + 3$, $n \ge 3$.

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\eqref{avel}` (Counterexample, lines 685–706) —
    `Papers.arxiv_2509_14359.sharpnessMult`,
    `Papers.arxiv_2509_14359.exists_not_isNSolvable_of_sum_eq_two_mul_add_three`

## Formalization notes

The counterexample is realized concretely over any field of characteristic zero using the
irreducible parabola $\beta(x, y) = y - x^2$ and the line $\alpha(x, y) = x$, with
$x^{(1)} = (0, 0)$, $x^{(i+1)} = (i, i^2)$ for $1 \le i \le n + 2$, and
$x^{(n+4)} = (0, 1)$, $x^{(n+5)} = (0, 2)$. All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section Counterexample2n3

/-- Multiplicity tuple for the sharpness counterexample scheme
$\mathcal{N} = \{n - 1, 1, \ldots, 1; n\}^2$ (`\eqref{avel}`) with $n + 4$ simple points. -/
def sharpnessMult (n : ℕ) (i : Fin (n + 5)) : ℕ :=
  Fin.cases (n - 1) (fun _ ↦ 1) i

/-- The leading multiplicity of `sharpnessMult n` is `n - 1`. -/
@[simp] theorem sharpnessMult_zero (n : ℕ) : sharpnessMult n 0 = n - 1 := rfl

/-- Every non-leading multiplicity of `sharpnessMult n` is `1`. -/
@[simp] theorem sharpnessMult_succ (n : ℕ) (j : Fin (n + 4)) :
    sharpnessMult n j.succ = 1 := rfl

private lemma sharpnessMult_of_pos (n k : ℕ) (hk : 1 ≤ k) (hkn : k < n + 5) :
    sharpnessMult n ⟨k, hkn⟩ = 1 := by
  cases k with
  | zero => omega
  | succ k' => rfl

private def counterexamplePts (n : ℕ) (K : Type*) [Semiring K] (i : Fin (n + 5)) : Fin 2 → K :=
  if i.1 = 0 then
    ![0, 0]
  else if i.1 ≤ n + 2 then
    ![(i.1 : K), ((i.1 : K)) ^ 2]
  else if i.1 = n + 3 then
    ![0, 1]
  else
    ![0, 2]

private lemma counterexamplePts_zero (n : ℕ) (K : Type*) [Semiring K] :
    counterexamplePts n K 0 = ![0, 0] := by
  simp [counterexamplePts]

private lemma counterexamplePts_parabola {n : ℕ} {K : Type*} [Semiring K] (i : Fin (n + 5))
    (h0 : i.1 ≠ 0) (h1 : i.1 ≤ n + 2) :
    counterexamplePts n K i = ![(i.1 : K), ((i.1 : K)) ^ 2] := by
  simp [counterexamplePts, h0, h1]

private lemma counterexamplePts_line1 (n : ℕ) (K : Type*) [Semiring K] :
    counterexamplePts n K ⟨n + 3, by omega⟩ = ![0, 1] := by
  simp [counterexamplePts]

private lemma counterexamplePts_line2 (n : ℕ) (K : Type*) [Semiring K] :
    counterexamplePts n K ⟨n + 4, by omega⟩ = ![0, 2] := by
  simp [counterexamplePts]

private lemma counterexamplePts_injective (n : ℕ) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (counterexamplePts n K) := by
  intro a b hab
  have ha0 : (counterexamplePts n K a) 0 = (counterexamplePts n K b) 0 := congrFun hab 0
  have ha1 : (counterexamplePts n K a) 1 = (counterexamplePts n K b) 1 := congrFun hab 1
  by_cases ha_par : a.1 ≠ 0 ∧ a.1 ≤ n + 2
  · rw [counterexamplePts_parabola a ha_par.1 ha_par.2, Matrix.cons_val_zero] at ha0
    by_cases hb_par : b.1 ≠ 0 ∧ b.1 ≤ n + 2
    · rw [counterexamplePts_parabola b hb_par.1 hb_par.2, Matrix.cons_val_zero] at ha0
      exact Fin.ext (Nat.cast_injective ha0)
    · exfalso
      have hb0 : (counterexamplePts n K b) 0 = 0 := by
        simp only [counterexamplePts]; split_ifs <;> simp_all
      rw [hb0] at ha0
      exact ha_par.1 (Nat.cast_eq_zero.mp ha0)
  · have ha_x0 : (counterexamplePts n K a) 0 = 0 := by
      simp only [counterexamplePts]; split_ifs <;> simp_all
    by_cases hb_par : b.1 ≠ 0 ∧ b.1 ≤ n + 2
    · exfalso
      rw [ha_x0, counterexamplePts_parabola b hb_par.1 hb_par.2, Matrix.cons_val_zero] at ha0
      exact hb_par.1 (Nat.cast_eq_zero.mp ha0.symm)
    · have ha_cases : a.1 = 0 ∨ a.1 = n + 3 ∨ a.1 = n + 4 := by omega
      have hb_cases : b.1 = 0 ∨ b.1 = n + 3 ∨ b.1 = n + 4 := by omega
      rcases ha_cases with ha' | ha' | ha' <;> rcases hb_cases with hb' | hb' | hb'
      · exact Fin.ext (ha'.trans hb'.symm)
      · have h1 : a = 0 := Fin.ext ha'; have h2 : b = ⟨n + 3, by omega⟩ := Fin.ext hb'
        rw [h1, h2, counterexamplePts_zero, counterexamplePts_line1] at ha1; simp at ha1
      · have h1 : a = 0 := Fin.ext ha'; have h2 : b = ⟨n + 4, by omega⟩ := Fin.ext hb'
        rw [h1, h2, counterexamplePts_zero, counterexamplePts_line2] at ha1; simp at ha1
      · have h1 : a = ⟨n + 3, by omega⟩ := Fin.ext ha'; have h2 : b = 0 := Fin.ext hb'
        rw [h1, h2, counterexamplePts_line1, counterexamplePts_zero] at ha1; simp at ha1
      · exact Fin.ext (ha'.trans hb'.symm)
      · have h1 : a = ⟨n + 3, by omega⟩ := Fin.ext ha'
        have h2 : b = ⟨n + 4, by omega⟩ := Fin.ext hb'
        rw [h1, h2, counterexamplePts_line1, counterexamplePts_line2] at ha1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at ha1; norm_num at ha1
      · have h1 : a = ⟨n + 4, by omega⟩ := Fin.ext ha'; have h2 : b = 0 := Fin.ext hb'
        rw [h1, h2, counterexamplePts_line2, counterexamplePts_zero] at ha1; simp at ha1
      · have h1 : a = ⟨n + 4, by omega⟩ := Fin.ext ha'
        have h2 : b = ⟨n + 3, by omega⟩ := Fin.ext hb'
        rw [h1, h2, counterexamplePts_line2, counterexamplePts_line1] at ha1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at ha1; norm_num at ha1
      · exact Fin.ext (ha'.trans hb'.symm)

private noncomputable def parabolaPoly (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  (X 1 : MvPolynomial (Fin 2) K) - X 0 ^ 2

private lemma parabolaPoly_totalDegree (K : Type*) [Field K] :
    (parabolaPoly K).totalDegree = 2 := by
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree = 1 := totalDegree_X 1
  have h2 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ 2).totalDegree = 2 := by
    rw [sq, totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 0), totalDegree_X]
  have hne01 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have hmem02 : Finsupp.single (0 : Fin 2) 2 ∈ (parabolaPoly K).support := by
    rw [mem_support_iff, parabolaPoly, coeff_sub, coeff_X, coeff_X_pow]
    simp [hne01.symm]
  have hge2 : 2 ≤ (parabolaPoly K).totalDegree := by
    have h := le_totalDegree hmem02
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at h
    simpa using h
  have hle2 : (parabolaPoly K).totalDegree ≤ 2 := by
    rw [parabolaPoly]
    exact le_trans (totalDegree_sub _ _) (max_le (by rw [h1]; omega) (by rw [h2]))
  omega

private lemma eval_parabolaPoly_eq_zero_iff {K : Type*} [CommRing K] (p : Fin 2 → K) :
    eval p (parabolaPoly K) = 0 ↔ p 1 = p 0 ^ 2 := by
  simp [parabolaPoly, sub_eq_zero]

private lemma linePoly_zero_totalDegree (K : Type*) [Field K] :
    (X (0 : Fin 2) : MvPolynomial (Fin 2) K).totalDegree = 1 :=
  totalDegree_X 0

private lemma eval_linePoly_zero_eq_zero_iff {K : Type*} [CommSemiring K] (p : Fin 2 → K) :
    eval p (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 ↔ p 0 = 0 := by
  simp

private lemma counterexample_on_linePoly_iff {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (i : Fin (n + 5)) :
    eval (counterexamplePts n K i) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 ↔
      i.1 = 0 ∨ i.1 = n + 3 ∨ i.1 = n + 4 := by
  rw [eval_linePoly_zero_eq_zero_iff]
  by_cases hi : i.1 ≠ 0 ∧ i.1 ≤ n + 2
  · rw [counterexamplePts_parabola i hi.1 hi.2, Matrix.cons_val_zero]
    exact ⟨fun h ↦ absurd (Nat.cast_eq_zero.mp h) hi.1, fun h ↦ by omega⟩
  · have hcases : i.1 = 0 ∨ i.1 = n + 3 ∨ i.1 = n + 4 := by omega
    have hx0 : (counterexamplePts n K i) 0 = 0 := by
      simp only [counterexamplePts]; split_ifs <;> simp_all
    exact iff_of_true hx0 hcases

private lemma counterexample_on_parabola_iff {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (i : Fin (n + 5)) :
    eval (counterexamplePts n K i) (parabolaPoly K) = 0 ↔ i.1 ≤ n + 2 := by
  rw [eval_parabolaPoly_eq_zero_iff]
  by_cases h0 : i.1 = 0
  · have hi0 : i = 0 := Fin.ext h0
    subst hi0; rw [counterexamplePts_zero]; simp
  · by_cases h1 : i.1 ≤ n + 2
    · rw [counterexamplePts_parabola i h0 h1]; simp [h1]
    · have hcases : i.1 = n + 3 ∨ i.1 = n + 4 := by omega
      rcases hcases with h3 | h4
      · have hi3 : i = ⟨n + 3, by omega⟩ := Fin.ext h3
        rw [hi3, counterexamplePts_line1]; simp
      · have hi4 : i = ⟨n + 4, by omega⟩ := Fin.ext h4
        rw [hi4, counterexamplePts_line2]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        norm_num

private lemma bivariate_linear_decomp_ex {K : Type*} [Field K]
    (α : MvPolynomial (Fin 2) K) (hα : α.totalDegree = 1) :
    α = C (α.coeff (Finsupp.single 0 1)) * X 0 +
      C (α.coeff (Finsupp.single 1 1)) * X 1 + C (α.coeff 0) := by
  ext μ
  have hadd (p q : MvPolynomial (Fin 2) K) : (p + q).coeff μ = p.coeff μ + q.coeff μ :=
    map_add (lcoeff K μ) p q
  rw [hadd, hadd, coeff_C, ← smul_eq_C_mul, ← smul_eq_C_mul, coeff_smul, coeff_smul, coeff_X,
    coeff_X, smul_eq_mul, smul_eq_mul]
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  · by_cases hμs0 : μ = Finsupp.single 0 1
    · subst hμs0
      have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
        (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have hne1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [hne0, hne1]
    · by_cases hμs1 : μ = Finsupp.single 1 1
      · subst hμs1
        have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [hne0, hne1]
      · have hnot : μ ∉ α.support := by
          intro hmem
          have hd := (le_totalDegree hmem).trans_eq hα
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
          rcases hm0 : μ 0 with _ | _ | _
          · rcases hm1 : μ 1 with _ | _ | _
            · exact hμ0 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · exact hμs1 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · omega
          · rcases hm1 : μ 1 with _ | _
            · exact hμs0 (by ext i; fin_cases i <;> simp [hm0, hm1])
            · omega
          · omega
        rw [notMem_support_iff.mp hnot]
        simp [Ne.symm hμ0, Ne.symm hμs0, Ne.symm hμs1]

private lemma parabolaPoly_irreducible (K : Type*) [Field K] :
    Irreducible (parabolaPoly K) := by
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have hmul : (u : MvPolynomial (Fin 2) K) * (↑u⁻¹ : MvPolynomial (Fin 2) K) = 1 :=
      Units.mul_inv u
    have hne1 : (u : MvPolynomial (Fin 2) K) ≠ 0 := Units.ne_zero u
    have hne2 : (↑u⁻¹ : MvPolynomial (Fin 2) K) ≠ 0 := Units.ne_zero u⁻¹
    have hd := totalDegree_mul_of_isDomain hne1 hne2
    rw [hmul, totalDegree_one, hu_eq, parabolaPoly_totalDegree K] at hd
    omega
  · intro p q hpq
    have hne : parabolaPoly K ≠ 0 := by
      intro h0
      have hd := parabolaPoly_totalDegree K
      rw [h0, totalDegree_zero] at hd
      omega
    have hp0 : p ≠ 0 := fun h ↦ hne (by rw [hpq, h, zero_mul])
    have hq0 : q ≠ 0 := fun h ↦ hne (by rw [hpq, h, mul_zero])
    have hdeg : p.totalDegree + q.totalDegree = 2 := by
      rw [← totalDegree_mul_of_isDomain hp0 hq0, ← hpq, parabolaPoly_totalDegree K]
    rcases hp_d : p.totalDegree with _ | d
    · left
      have hpC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hp_d
      have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hpC, h, map_zero])
      rw [hpC]
      exact RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0)
    · rcases hq_d : q.totalDegree with _ | e
      · right
        have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hq_d
        have hc0 : q.coeff 0 ≠ 0 := fun h ↦ hq0 (by rw [hqC, h, map_zero])
        rw [hqC]
        exact RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0)
      · exfalso
        have hp1 : p.totalDegree = 1 := by omega
        have hq1 : q.totalDegree = 1 := by omega
        let a₀ := p.coeff (Finsupp.single 0 1)
        let a₁ := p.coeff (Finsupp.single 1 1)
        let c := p.coeff 0
        let b₀ := q.coeff (Finsupp.single 0 1)
        let b₁ := q.coeff (Finsupp.single 1 1)
        let d' := q.coeff 0
        have hp_eq : p = C a₀ * X 0 + C a₁ * X 1 + C c := bivariate_linear_decomp_ex p hp1
        have hq_eq : q = C b₀ * X 0 + C b₁ * X 1 + C d' := bivariate_linear_decomp_ex q hq1
        have hexp : p * q =
            C (a₀ * b₀) * (X (0 : Fin 2) ^ 2 * X 1 ^ 0) +
            C (a₀ * b₁ + a₁ * b₀) * (X (0 : Fin 2) ^ 1 * X 1 ^ 1) +
            C (a₁ * b₁) * (X (0 : Fin 2) ^ 0 * X 1 ^ 2) +
            C (a₀ * d' + c * b₀) * (X (0 : Fin 2) ^ 1 * X 1 ^ 0) +
            C (a₁ * d' + c * b₁) * (X (0 : Fin 2) ^ 0 * X 1 ^ 1) +
            C (c * d') * (X (0 : Fin 2) ^ 0 * X 1 ^ 0) := by
          rw [hp_eq, hq_eq]
          simp only [map_add, map_mul, pow_zero, pow_one, mul_one, one_mul]
          ring
        have hpar : parabolaPoly K =
            C (1 : K) * (X (0 : Fin 2) ^ 0 * X 1 ^ 1) -
            C (1 : K) * (X (0 : Fin 2) ^ 2 * X 1 ^ 0) := by
          rw [parabolaPoly]; simp
        have hcoef (μ : Fin 2 →₀ ℕ) (r : K) (u v : ℕ) :
            (C r * (X (0 : Fin 2) ^ u * X 1 ^ v)).coeff μ =
              if μ 0 = u ∧ μ 1 = v then r else 0 := by
          rw [← smul_eq_C_mul, coeff_smul, smul_eq_mul, X_pow_eq_monomial, X_pow_eq_monomial,
            monomial_mul_monomial, one_mul, coeff_monomial]
          have hiff : Finsupp.single (0 : Fin 2) u + Finsupp.single 1 v = μ ↔
              μ 0 = u ∧ μ 1 = v := by
            constructor
            · rintro rfl; simp
            · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> simp [h0, h1]
          simp [hiff]
        have hcoeff_uv (u v : ℕ) := by
          have hadd (f g : MvPolynomial (Fin 2) K) (μ : Fin 2 →₀ ℕ) :
              (f + g).coeff μ = f.coeff μ + g.coeff μ := map_add (lcoeff K μ) f g
          have h := congrArg (fun f : MvPolynomial (Fin 2) K ↦
            f.coeff (Finsupp.single (0 : Fin 2) u + Finsupp.single 1 v))
            (hexp.symm.trans (hpq.symm.trans hpar))
          simp only [hadd, coeff_sub, hcoef, Finsupp.add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero, zero_add] at h
          exact h
        have h_20 : a₀ * b₀ = -1 := by simpa using hcoeff_uv 2 0
        have h_02 : a₁ = 0 ∨ b₁ = 0 := by simpa using hcoeff_uv 0 2
        have h_11 : a₀ * b₁ + a₁ * b₀ = 0 := by simpa using hcoeff_uv 1 1
        have h_01 : a₁ * d' + c * b₁ = 1 := by simpa using hcoeff_uv 0 1
        have ha₀ : a₀ ≠ 0 :=
          fun h ↦ by rw [h, zero_mul] at h_20; exact one_ne_zero (neg_eq_zero.mp h_20.symm)
        have hb₀ : b₀ ≠ 0 :=
          fun h ↦ by rw [h, mul_zero] at h_20; exact one_ne_zero (neg_eq_zero.mp h_20.symm)
        have hab₁ : a₁ = 0 ∧ b₁ = 0 := by
          rcases h_02 with ha₁ | hb₁
          · rw [ha₁, zero_mul, add_zero] at h_11
            exact ⟨ha₁, (mul_eq_zero.mp h_11).resolve_left ha₀⟩
          · rw [hb₁, mul_zero, zero_add] at h_11
            exact ⟨(mul_eq_zero.mp h_11).resolve_right hb₀, hb₁⟩
        rw [hab₁.1, hab₁.2, zero_mul, mul_zero, add_zero] at h_01
        exact zero_ne_one h_01

private lemma eval_line_parabola_eq_zero_iff {K : Type*} [Field K]
    (α : MvPolynomial (Fin 2) K) (hα : α.totalDegree = 1) (t : K) :
    eval ![t, t ^ 2] α = 0 ↔
      Polynomial.eval t
        (Polynomial.C (α.coeff 0) + Polynomial.C (α.coeff (Finsupp.single 0 1)) * Polynomial.X +
          Polynomial.C (α.coeff (Finsupp.single 1 1)) * Polynomial.X ^ 2) = 0 := by
  conv_lhs => rw [bivariate_linear_decomp_ex α hα]
  simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_pow]
  ring_nf

private lemma card_line_on_parabola_le_two {n : ℕ} {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] (α : MvPolynomial (Fin 2) K) (hα : α.totalDegree = 1) :
    (Finset.univ.filter fun i : Fin (n + 5) ↦
      i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) α = 0).card ≤ 2 := by
  classical
  let a₀ : K := α.coeff (Finsupp.single 0 1)
  let a₁ : K := α.coeff (Finsupp.single 1 1)
  let c : K := α.coeff 0
  let P : Polynomial K :=
    Polynomial.C c + Polynomial.C a₀ * Polynomial.X + Polynomial.C a₁ * Polynomial.X ^ 2
  have hne_coeff : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
    by_contra h
    push Not at h
    have hαC : α = C c := by
      have hlin := bivariate_linear_decomp_ex α hα
      change α = C a₀ * X 0 + C a₁ * X 1 + C c at hlin
      rw [h.1, h.2] at hlin; simpa using hlin
    rw [hαC, totalDegree_C] at hα; exact zero_ne_one hα
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hc1 := congrArg (fun q : Polynomial K ↦ q.coeff 1) hP0
    have hc2 := congrArg (fun q : Polynomial K ↦ q.coeff 2) hP0
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow, Polynomial.coeff_zero] at hc1 hc2
    norm_num at hc1 hc2
    rcases hne_coeff with ha0 | ha1
    · exact ha0 hc1
    · exact ha1 hc2
  have hP_deg : P.natDegree ≤ 2 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  let S := Finset.univ.filter fun i : Fin (n + 5) ↦
    i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) α = 0
  have hmap_sub : S.image (fun i : Fin (n + 5) ↦ (i.1 : K)) ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hi_le, hi_ev⟩ := (Finset.mem_filter.mp hi).2
    have hpt : counterexamplePts n K i = ![(i.1 : K), ((i.1 : K)) ^ 2] := by
      by_cases hi0 : i.1 = 0
      · have : i = 0 := Fin.ext hi0; subst this; rw [counterexamplePts_zero]; simp
      · exact counterexamplePts_parabola i hi0 hi_le
    rw [hpt, eval_line_parabola_eq_zero_iff α hα] at hi_ev
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hi_ev)
  have hinj_on : Set.InjOn (fun i : Fin (n + 5) ↦ (i.1 : K)) (S : Set (Fin (n + 5))) :=
    fun a _ b _ h ↦ Fin.ext (Nat.cast_injective h)
  calc
    S.card = (S.image (fun i : Fin (n + 5) ↦ (i.1 : K))).card :=
      (Finset.card_image_of_injOn hinj_on).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hmap_sub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 := hP_deg

private lemma counterexample_curveCount_line {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K]
    [CharZero K] :
    curveCount (sharpnessMult n) (counterexamplePts n K) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
      n + 1 := by
  classical
  rw [curveCount_def]
  have hsum_eq :
      (∑ i : Fin (n + 5), if eval (counterexamplePts n K i)
        (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 then sharpnessMult n i else 0) =
      ∑ i : Fin (n + 5),
        if i.1 = 0 ∨ i.1 = n + 3 ∨ i.1 = n + 4 then sharpnessMult n i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff := counterexample_on_linePoly_iff (n := n) (K := K) i
    by_cases hi : i.1 = 0 ∨ i.1 = n + 3 ∨ i.1 = n + 4
    · simp only [hiff.mpr hi, hi, ite_true]
    · simp only [mt hiff.mp hi, hi, ite_false]
  rw [hsum_eq, ← Finset.sum_filter]
  have hset : (Finset.univ.filter fun i : Fin (n + 5) ↦
      i.1 = 0 ∨ i.1 = n + 3 ∨ i.1 = n + 4) =
      {0, ⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
  rw [hset]
  have hne03 : (0 : Fin (n + 5)) ≠ ⟨n + 3, by omega⟩ := by simp [Fin.ext_iff]
  have hne04 : (0 : Fin (n + 5)) ≠ ⟨n + 4, by omega⟩ := by simp [Fin.ext_iff]
  have hne34 : (⟨n + 3, by omega⟩ : Fin (n + 5)) ≠ ⟨n + 4, by omega⟩ := by simp [Fin.ext_iff]
  rw [Finset.sum_insert (by simp [hne03, hne04]), Finset.sum_insert (by simp [hne34]),
    Finset.sum_singleton]
  rw [sharpnessMult_zero, sharpnessMult_of_pos n (n + 3) (by omega) (by omega),
    sharpnessMult_of_pos n (n + 4) (by omega) (by omega)]
  omega

private lemma counterexample_curveCount_parabola {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K]
    [CharZero K] :
    curveCount (sharpnessMult n) (counterexamplePts n K) (parabolaPoly K) = 2 * n + 1 := by
  classical
  rw [curveCount_def]
  have hsum_eq :
      (∑ i : Fin (n + 5), if eval (counterexamplePts n K i) (parabolaPoly K) = 0 then
        sharpnessMult n i else 0) =
      ∑ i : Fin (n + 5), if i.1 ≤ n + 2 then sharpnessMult n i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiff := counterexample_on_parabola_iff (n := n) (K := K) i
    by_cases hi : i.1 ≤ n + 2
    · simp [hiff.mpr hi, hi]
    · simp [mt hiff.mp hi, hi]
  let f : Fin (n + 2) → Fin (n + 5) := fun j ↦ ⟨j.1 + 1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp [f] at hv; exact Fin.ext (by omega)
  have hset : (Finset.univ.filter fun i : Fin (n + 5) ↦ i.1 ≤ n + 2) =
      insert 0 (Finset.univ.image f) := by
    ext i
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Fin.ext_iff, Fin.val_zero]
    constructor
    · intro hi
      by_cases hi0 : i.1 = 0
      · exact Or.inl hi0
      · right; exact ⟨⟨i.1 - 1, by omega⟩, by simp; omega⟩
    · rintro (hi0 | ⟨j, hj⟩) <;> omega
  have h0_not : (0 : Fin (n + 5)) ∉ Finset.univ.image f := by
    intro h; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val hj; dsimp [f] at this; omega
  rw [hsum_eq, ← Finset.sum_filter, hset, Finset.sum_insert h0_not, Finset.sum_image hf_inj.injOn]
  have hrest : ∑ j : Fin (n + 2), sharpnessMult n (f j) = n + 2 := by
    have hterm (j : Fin (n + 2)) : sharpnessMult n (f j) = 1 :=
      sharpnessMult_of_pos n (j.1 + 1) (by omega) (by omega)
    simp [hterm]
  rw [sharpnessMult_zero, hrest]; omega

private lemma counterexample_satisfiesLineCond {n : ℕ} (hn : 3 ≤ n) (K : Type*) [Field K]
    [CharZero K] :
    SatisfiesLineCond 2 n (sharpnessMult n) (counterexamplePts n K) := by
  classical
  rw [satisfiesLineCond_two_iff]
  intro α hα
  rw [curveCount_def]
  have hpar2 := card_line_on_parabola_le_two (n := n) α hα
  by_cases h0 : eval (counterexamplePts n K 0) α = 0
  · by_cases hline_extra :
        eval (counterexamplePts n K ⟨n + 3, by omega⟩) α = 0 ∨
        eval (counterexamplePts n K ⟨n + 4, by omega⟩) α = 0
    · have ha_c : α.coeff 0 = 0 := by
        have h0' := h0; rw [counterexamplePts_zero] at h0'
        have h1 := (eval_line_parabola_eq_zero_iff α hα 0).mp (by simpa using h0')
        simpa using h1
      have ha_a1 : α.coeff (Finsupp.single 1 1) = 0 := by
        have hlin := bivariate_linear_decomp_ex α hα; rw [ha_c] at hlin
        rcases hline_extra with h3 | h4
        · rw [counterexamplePts_line1, hlin] at h3; simpa using h3
        · rw [counterexamplePts_line2, hlin] at h4; simpa using h4
      have ha_a0 : α.coeff (Finsupp.single 0 1) ≠ 0 := by
        intro ha0
        have hlin := bivariate_linear_decomp_ex α hα; rw [ha_c, ha_a1, ha0] at hlin
        have hα0 : α = 0 := by simpa using hlin
        rw [hα0, totalDegree_zero] at hα; exact zero_ne_one hα
      have hon_line (i : Fin (n + 5)) :
          eval (counterexamplePts n K i) α = 0 ↔
            eval (counterexamplePts n K i) (X (0 : Fin 2) : MvPolynomial (Fin 2) K) = 0 := by
        have hlin := bivariate_linear_decomp_ex α hα; rw [ha_c, ha_a1] at hlin
        have hlin' : α = C (α.coeff (Finsupp.single 0 1)) * X 0 := by simpa using hlin
        rw [hlin', map_mul, eval_C, mul_eq_zero, or_iff_right ha_a0]
      have hcnt :
          (∑ i : Fin (n + 5), if eval (counterexamplePts n K i) α = 0 then sharpnessMult n i
            else 0) =
          curveCount (sharpnessMult n) (counterexamplePts n K)
            (X (0 : Fin 2) : MvPolynomial (Fin 2) K) := by
        rw [curveCount_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hon_line i]
      rw [hcnt, counterexample_curveCount_line (by omega) K]
    · push Not at hline_extra
      let S := Finset.univ.filter fun i : Fin (n + 5) ↦
        i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) α = 0
      have h0_mem : (0 : Fin (n + 5)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, h0⟩
      have hS_erase : (S.erase 0).card ≤ 1 := by
        have h1 := Finset.card_erase_of_mem h0_mem
        have h2 : S.card ≤ 2 := hpar2
        omega
      have hsum_le :
          (∑ i : Fin (n + 5), if eval (counterexamplePts n K i) α = 0 then sharpnessMult n i
            else 0) ≤
          sharpnessMult n 0 + (S.erase 0).card := by
        rw [← Finset.sum_filter]
        have hsub : (Finset.univ.filter fun i : Fin (n + 5) ↦
            eval (counterexamplePts n K i) α = 0) ⊆ S := by
          intro i hi
          have hev := (Finset.mem_filter.mp hi).2
          have hi_le : i.1 ≤ n + 2 := by
            by_contra hgt
            have hcases : i.1 = n + 3 ∨ i.1 = n + 4 := by omega
            rcases hcases with h3 | h4
            · exact hline_extra.1 ((show i = ⟨n + 3, by omega⟩ from Fin.ext h3) ▸ hev)
            · exact hline_extra.2 ((show i = ⟨n + 4, by omega⟩ from Fin.ext h4) ▸ hev)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_le, hev⟩
        calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 5) ↦
              eval (counterexamplePts n K i) α = 0), sharpnessMult n i
              ≤ ∑ i ∈ S, sharpnessMult n i := Finset.sum_le_sum_of_subset hsub
          _ = sharpnessMult n 0 + ∑ i ∈ S.erase 0, sharpnessMult n i :=
                (Finset.add_sum_erase S (sharpnessMult n) h0_mem).symm
          _ ≤ sharpnessMult n 0 + ∑ _ ∈ S.erase 0, 1 := by
                refine Nat.add_le_add_left (Finset.sum_le_sum fun i hi ↦ ?_) _
                have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
                cases i using Fin.cases with
                | zero => exact absurd rfl hne
                | succ j => rw [sharpnessMult_succ]
          _ = sharpnessMult n 0 + (S.erase 0).card := by simp
      rw [sharpnessMult_zero] at hsum_le; omega
  · let T := Finset.univ.filter fun i : Fin (n + 5) ↦ eval (counterexamplePts n K i) α = 0
    have hT_sub : T ⊆ (Finset.univ.filter fun i : Fin (n + 5) ↦
        i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) α = 0) ∪
        {⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩} := by
      intro i hi
      have hev := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      by_cases hi_le : i.1 ≤ n + 2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_le, hev⟩)
      · right
        have hcases : i.1 = n + 3 ∨ i.1 = n + 4 := by omega
        rcases hcases with h3 | h4
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h3))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h4))
    have hT_card : T.card ≤ 4 := by
      calc
        T.card ≤ ((Finset.univ.filter fun i : Fin (n + 5) ↦
            i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) α = 0) ∪
            {⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩}).card := Finset.card_le_card hT_sub
        _ ≤ (Finset.univ.filter fun i : Fin (n + 5) ↦
            i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) α = 0).card +
            ({⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩} : Finset (Fin (n + 5))).card :=
          Finset.card_union_le _ _
        _ ≤ 2 + 2 := Nat.add_le_add hpar2 (Finset.card_le_two)
        _ = 4 := rfl
    calc
      (∑ i : Fin (n + 5), if eval (counterexamplePts n K i) α = 0 then sharpnessMult n i
          else 0)
          = ∑ i ∈ T, sharpnessMult n i := (Finset.sum_filter _ _).symm
      _ ≤ ∑ _ ∈ T, 1 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne : i ≠ 0 := fun h ↦ h0 (h ▸ (Finset.mem_filter.mp hi).2)
          cases i using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j => rw [sharpnessMult_succ]
      _ = T.card := by simp
      _ ≤ 4 := hT_card
      _ ≤ n + 1 := by omega

private lemma card_conic_on_parabola_le_four_or_eq {n : ℕ} {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] (β : MvPolynomial (Fin 2) K) (hβ : β.totalDegree = 2) :
    (Finset.univ.filter fun i : Fin (n + 5) ↦
      i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0).card ≤ 4 ∨
      ∀ p : Fin 2 → K, eval p β = 0 ↔ eval p (parabolaPoly K) = 0 := by
  classical
  let P : Polynomial K :=
    ∑ d ∈ Finset.range 5, Polynomial.C
      (∑ μ ∈ β.support.filter (fun μ : Fin 2 →₀ ℕ ↦ μ 0 + 2 * μ 1 = d), β.coeff μ) *
      Polynomial.X ^ d
  have hP_eval (t : K) : Polynomial.eval t P = eval ![t, t ^ 2] β := by
    rw [← Polynomial.coe_evalRingHom t]
    dsimp only [P]
    rw [map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, eval_eq]
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := fun μ : Fin 2 →₀ ℕ ↦ μ 0 + 2 * μ 1)
      (t := Finset.range 5) (fun μ hμ ↦ ?_) _)
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      have hd : μ 0 + 2 * μ 1 = d := (Finset.mem_filter.mp hμ).2
      have hprod : (∏ i ∈ μ.support, (![t, t ^ 2] : Fin 2 → K) i ^ μ i) =
          ∏ i : Fin 2, (![t, t ^ 2] : Fin 2 → K) i ^ μ i :=
        Finsupp.prod_fintype μ (fun i a ↦ (![t, t ^ 2] : Fin 2 → K) i ^ a) (fun _ ↦ pow_zero _)
      rw [hprod, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← hd, pow_add, pow_mul]
    · have hdeg := (le_totalDegree hμ).trans_eq hβ
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
      rw [Finset.mem_range]; omega
  by_cases hP0 : P = 0
  · right
    let c0 : K := β.coeff 0
    let a0 : K := β.coeff (Finsupp.single 0 1)
    let a1 : K := β.coeff (Finsupp.single 1 1)
    let b00 : K := β.coeff (Finsupp.single 0 2)
    let b01 : K := β.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
    let b11 : K := β.coeff (Finsupp.single 1 2)
    have hcoeff_poly (d : ℕ) (hd : d < 5) :
        ∑ μ ∈ β.support.filter (fun μ : Fin 2 →₀ ℕ ↦ μ 0 + 2 * μ 1 = d), β.coeff μ = 0 := by
      have h := congrArg (Polynomial.lcoeff K d) hP0
      dsimp only [P] at h
      rw [map_sum, map_zero] at h
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at h
      rw [Finset.sum_eq_single d] at h
      · simpa using h
      · intro b _ hbd
        rw [ite_eq_right]
        intro h'
        exact absurd h'.symm hbd
      · intro hd_not
        exact absurd (Finset.mem_range.mpr hd) hd_not
    have hsingle (d : ℕ) (hd : d < 5) (ν : Fin 2 →₀ ℕ) (hνd : ν 0 + 2 * ν 1 = d)
        (huniq : ∀ μ ∈ β.support, μ 0 + 2 * μ 1 = d → μ = ν) : β.coeff ν = 0 := by
      have hc := hcoeff_poly d hd
      by_cases hmem : ν ∈ β.support
      · have heq : (β.support.filter fun μ : Fin 2 →₀ ℕ ↦ μ 0 + 2 * μ 1 = d) = {ν} :=
          Finset.Subset.antisymm
            (fun μ hμ ↦ Finset.mem_singleton.mpr
              (huniq μ (Finset.mem_filter.mp hμ).1 (Finset.mem_filter.mp hμ).2))
            (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hmem, hνd⟩))
        rw [heq, Finset.sum_singleton] at hc
        exact hc
      · exact notMem_support_iff.mp hmem
    have h0_eq : c0 = 0 := hsingle 0 (by omega) 0 (by simp) fun μ _ h ↦ by
      ext i; fin_cases i <;> simp <;> omega
    have h1_eq : a0 = 0 := hsingle 1 (by omega) (Finsupp.single 0 1) (by simp) fun μ _ h ↦ by
      ext i; fin_cases i <;> simp <;> omega
    have h3_eq : b01 = 0 := hsingle 3 (by omega) (Finsupp.single 0 1 + Finsupp.single 1 1)
      (by simp) fun μ hμ h ↦ by
        have hdeg := (le_totalDegree hμ).trans_eq hβ
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
        ext i; fin_cases i <;> simp <;> omega
    have h4_eq : b11 = 0 := hsingle 4 (by omega) (Finsupp.single 1 2) (by simp) fun μ hμ h ↦ by
      have hdeg := (le_totalDegree hμ).trans_eq hβ
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg
      ext i; fin_cases i <;> simp <;> omega
    have h2_eq : b00 + a1 = 0 := by
      have h2_sum : (∑ μ ∈ β.support.filter (fun μ : Fin 2 →₀ ℕ ↦ μ 0 + 2 * μ 1 = 2),
          β.coeff μ) = b00 + a1 := by
        have hsub : (β.support.filter fun μ : Fin 2 →₀ ℕ ↦ μ 0 + 2 * μ 1 = 2) ⊆
            {Finsupp.single 0 2, Finsupp.single 1 1} := by
          intro μ hμ
          have hd := (Finset.mem_filter.mp hμ).2
          rw [Finset.mem_insert, Finset.mem_singleton]
          rcases hm0 : μ 0 with _ | _ | _
          · right; ext i; fin_cases i <;> simp <;> omega
          · omega
          · left; ext i; fin_cases i <;> simp <;> omega
        have hne_pair : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        calc
          ∑ μ ∈ β.support.filter (fun μ : Fin 2 →₀ ℕ ↦ μ 0 + 2 * μ 1 = 2), β.coeff μ
              = ∑ μ ∈ ({Finsupp.single 0 2, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)),
                  β.coeff μ := by
                refine Finset.sum_subset hsub fun μ hmem_pair hnot ↦ ?_
                have : μ ∉ β.support := fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hm, by
                  rcases Finset.mem_insert.mp hmem_pair with rfl | h'
                  · simp
                  · rw [Finset.mem_singleton.mp h']; simp⟩)
                exact notMem_support_iff.mp this
          _ = b00 + a1 := by rw [Finset.sum_pair hne_pair]
      rw [← h2_sum]
      exact hcoeff_poly 2 (by omega)
    have hβ_eq : β = C a1 * parabolaPoly K := by
      ext μ
      rw [parabolaPoly, mul_sub, ← smul_eq_C_mul, ← smul_eq_C_mul, coeff_sub, coeff_smul,
        coeff_smul, coeff_X (R := K), coeff_X_pow (R := K), smul_eq_mul, smul_eq_mul]
      by_cases hμs1 : μ = Finsupp.single 1 1
      · subst hμs1
        have hne : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [a1, hne]
      · by_cases hμs02 : μ = Finsupp.single 0 2
        · subst hμs02
          have hne : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := fun h ↦ by
            have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
          simp only [hne, ↓reduceIte, mul_zero, mul_one, zero_sub]
          exact eq_neg_of_add_eq_zero_left h2_eq
        · have hnot : μ ∉ β.support := by
            intro hmem
            have hd := (le_totalDegree hmem).trans_eq hβ
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
            rcases hm0 : μ 0 with _ | _ | k0
            · rcases hm1 : μ 1 with _ | _ | k1
              · have hμ0 : μ = 0 := by ext i; fin_cases i <;> simp [hm0, hm1]
                subst hμ0; exact notMem_support_iff.mpr h0_eq hmem
              · exact hμs1 (by ext i; fin_cases i <;> simp [hm0, hm1])
              · have hk1 : k1 = 0 := by omega
                subst hk1
                have hμ12 : μ = Finsupp.single 1 2 := by ext i; fin_cases i <;> simp [hm0, hm1]
                subst hμ12; exact notMem_support_iff.mpr h4_eq hmem
            · rcases hm1 : μ 1 with _ | k1
              · have hμ10 : μ = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [hm0, hm1]
                subst hμ10; exact notMem_support_iff.mpr h1_eq hmem
              · have hk1 : k1 = 0 := by omega
                subst hk1
                have hμ11 : μ = Finsupp.single 0 1 + Finsupp.single 1 1 := by
                  ext i; fin_cases i <;> simp [hm0, hm1]
                subst hμ11; exact notMem_support_iff.mpr h3_eq hmem
            · have hk0 : k0 = 0 := by omega
              have hm1_0 : μ 1 = 0 := by omega
              subst hk0
              exact hμs02 (by ext i; fin_cases i <;> simp [hm0, hm1_0])
          rw [notMem_support_iff.mp hnot]
          simp [Ne.symm hμs1, Ne.symm hμs02]
    have ha1_ne : a1 ≠ 0 := by
      intro ha10
      rw [hβ_eq, ha10, map_zero, zero_mul, totalDegree_zero] at hβ
      exact absurd hβ (by decide)
    intro p
    rw [hβ_eq, map_mul, eval_C, mul_eq_zero, or_iff_right_iff_imp]
    intro h; exact absurd h ha1_ne
  · left
    have hP_deg : P.natDegree ≤ 4 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
      rw [Finset.mem_range] at hd
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; omega)
    let S := Finset.univ.filter fun i : Fin (n + 5) ↦
      i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0
    have hmap_sub : S.image (fun i : Fin (n + 5) ↦ (i.1 : K)) ⊆ P.roots.toFinset := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hi_le, hi_ev⟩ := (Finset.mem_filter.mp hi).2
      have hpt : counterexamplePts n K i = ![(i.1 : K), ((i.1 : K)) ^ 2] := by
        by_cases hi0 : i.1 = 0
        · have : i = 0 := Fin.ext hi0; subst this; rw [counterexamplePts_zero]; simp
        · exact counterexamplePts_parabola i hi0 hi_le
      rw [hpt, ← hP_eval] at hi_ev
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hi_ev)
    have hinj_on : Set.InjOn (fun i : Fin (n + 5) ↦ (i.1 : K)) (S : Set (Fin (n + 5))) :=
      fun a _ b _ h ↦ Fin.ext (Nat.cast_injective h)
    calc
      S.card = (S.image (fun i : Fin (n + 5) ↦ (i.1 : K))).card :=
        (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hmap_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ 4 := hP_deg

private lemma counterexample_satisfiesConicCond {n : ℕ} (hn : 3 ≤ n) (K : Type*) [Field K]
    [CharZero K] :
    SatisfiesConicCond 2 n (sharpnessMult n) (counterexamplePts n K) := by
  classical
  rw [satisfiesConicCond_two_iff]
  intro β hβ
  rw [curveCount_def]
  rcases card_conic_on_parabola_le_four_or_eq (n := n) β hβ with hle4 | heq_par
  · let T := Finset.univ.filter fun i : Fin (n + 5) ↦ eval (counterexamplePts n K i) β = 0
    have hT_sub : T ⊆ (Finset.univ.filter fun i : Fin (n + 5) ↦
        i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0) ∪
        {⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩} := by
      intro i hi
      have hev := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      by_cases hi_le : i.1 ≤ n + 2
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_le, hev⟩)
      · right
        have hcases : i.1 = n + 3 ∨ i.1 = n + 4 := by omega
        rcases hcases with h3 | h4
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h3))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h4))
    by_cases h0 : (0 : Fin (n + 5)) ∈ T
    · have h0_mem_S : (0 : Fin (n + 5)) ∈ (Finset.univ.filter fun i : Fin (n + 5) ↦
          i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, (Finset.mem_filter.mp h0).2⟩
      have hT_erase_sub : T.erase 0 ⊆ ((Finset.univ.filter fun i : Fin (n + 5) ↦
          i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0).erase 0) ∪
          {⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩} := by
        intro i hi
        obtain ⟨hne, hiT⟩ := Finset.mem_erase.mp hi
        rcases Finset.mem_union.mp (hT_sub hiT) with hS | hL
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, hS⟩))
        · exact Finset.mem_union.mpr (Or.inr hL)
      have hS_erase_card : ((Finset.univ.filter fun i : Fin (n + 5) ↦
          i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0).erase 0).card ≤ 3 := by
        have := Finset.card_erase_of_mem h0_mem_S; omega
      have hT_erase_card : (T.erase 0).card ≤ 5 := by
        calc
          (T.erase 0).card ≤ (((Finset.univ.filter fun i : Fin (n + 5) ↦
              i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0).erase 0) ∪
              {⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩}).card := Finset.card_le_card hT_erase_sub
          _ ≤ ((Finset.univ.filter fun i : Fin (n + 5) ↦
              i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0).erase 0).card +
              ({⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩} : Finset (Fin (n + 5))).card :=
            Finset.card_union_le _ _
          _ ≤ 3 + 2 := Nat.add_le_add hS_erase_card Finset.card_le_two
          _ = 5 := rfl
      rw [← Finset.sum_filter, ← Finset.add_sum_erase T (sharpnessMult n) h0]
      have hrest : ∑ i ∈ T.erase 0, sharpnessMult n i ≤ (T.erase 0).card := by
        calc
          ∑ i ∈ T.erase 0, sharpnessMult n i ≤ ∑ _ ∈ T.erase 0, 1 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hne := (Finset.mem_erase.mp hi).1
            cases i using Fin.cases with
            | zero => exact absurd rfl hne
            | succ j => rw [sharpnessMult_succ]
          _ = (T.erase 0).card := by simp
      rw [sharpnessMult_zero]; omega
    · have hT_card : T.card ≤ 6 := by
        calc
          T.card ≤ ((Finset.univ.filter fun i : Fin (n + 5) ↦
              i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0) ∪
              {⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩}).card := Finset.card_le_card hT_sub
          _ ≤ (Finset.univ.filter fun i : Fin (n + 5) ↦
              i.1 ≤ n + 2 ∧ eval (counterexamplePts n K i) β = 0).card +
              ({⟨n + 3, by omega⟩, ⟨n + 4, by omega⟩} : Finset (Fin (n + 5))).card :=
            Finset.card_union_le _ _
          _ ≤ 4 + 2 := Nat.add_le_add hle4 Finset.card_le_two
          _ = 6 := rfl
      rw [← Finset.sum_filter]
      calc
        ∑ i ∈ T, sharpnessMult n i ≤ ∑ _ ∈ T, 1 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
          cases i using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j => rw [sharpnessMult_succ]
        _ = T.card := by simp
        _ ≤ 6 := hT_card
        _ ≤ 2 * n + 1 := by omega
  · have hcnt :
        (∑ i : Fin (n + 5), if eval (counterexamplePts n K i) β = 0 then sharpnessMult n i
          else 0) =
        curveCount (sharpnessMult n) (counterexamplePts n K) (parabolaPoly K) := by
      rw [curveCount_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [heq_par (counterexamplePts n K i)]
    rw [hcnt, counterexample_curveCount_parabola (by omega) K]

/-- **Sharpness counterexample (`\eqref{avel}`)**: for every $n \ge 3$, the explicit bivariate
$(\le)$-scheme $\mathcal{N} = \{n - 1, 1, \ldots, 1; n\}^2$ (`sharpnessMult n`, $n + 4$ simple
points) satisfies $\sum_{i=1}^{n+5} n_i = 2n + 3$, and there exist an injective point
configuration $\mathcal{X}$, a line $\alpha$ with $\alpha^{\#}_{\mathcal{N}, \mathcal{X}} = n + 1$,
and an irreducible conic $\beta$ with $\beta^{\#}_{\mathcal{N}, \mathcal{X}} = 2n + 1$ satisfying
both the $l/(n + 1)$-condition and the $c/(2n + 1)$-condition while failing $n$-solvability. -/
theorem exists_not_isNSolvable_of_sum_eq_two_mul_add_three {n : ℕ} (hn : 3 ≤ n) (K : Type*)
    [Field K] [CharZero K] :
    let m : Fin (n + 5) → ℕ := sharpnessMult n
    (∀ i, 1 ≤ m i) ∧ Antitone m ∧ schemeCard 2 m ≤ (n + 2).choose 2 ∧
    (∑ i, m i) = 2 * n + 3 ∧
    ∃ (x : Fin (n + 5) → (Fin 2 → K)) (α β : MvPolynomial (Fin 2) K),
      Function.Injective x ∧
      α.totalDegree = 1 ∧ curveCount m x α = n + 1 ∧
      β.totalDegree = 2 ∧ Irreducible β ∧ curveCount m x β = 2 * n + 1 ∧
      SatisfiesLineCond 2 n m x ∧ SatisfiesConicCond 2 n m x ∧ ¬ IsNSolvable 2 n m x := by
  classical
  dsimp only
  let m : Fin (n + 5) → ℕ := sharpnessMult n
  let x : Fin (n + 5) → (Fin 2 → K) := counterexamplePts n K
  let α : MvPolynomial (Fin 2) K := X 0
  let β : MvPolynomial (Fin 2) K := parabolaPoly K
  have hm_pos : ∀ i, 1 ≤ m i := fun i ↦ by
    cases i using Fin.cases with
    | zero => dsimp only [m]; rw [sharpnessMult_zero]; omega
    | succ j => dsimp only [m]; rw [sharpnessMult_succ]
  have hm_anti : Antitone m := fun a b hab ↦ by
    cases a using Fin.cases with
    | zero => cases b using Fin.cases with
      | zero => exact le_rfl
      | succ j => dsimp only [m]; rw [sharpnessMult_zero, sharpnessMult_succ]; omega
    | succ j => cases b using Fin.cases with
      | zero => exact absurd hab (by simp)
      | succ j' => dsimp only [m]; rw [sharpnessMult_succ, sharpnessMult_succ]
  have hx : Function.Injective x := counterexamplePts_injective n K
  have hsum : ∑ i : Fin (n + 5), m i = 2 * n + 3 := by
    dsimp only [m]; rw [Fin.sum_univ_succ, sharpnessMult_zero]
    have hrest : ∑ j : Fin (n + 4), sharpnessMult n j.succ = n + 4 := by
      simp [sharpnessMult_succ]
    rw [hrest]; omega
  have hcard : schemeCard 2 m ≤ (n + 2).choose 2 := by
    dsimp only [m]; rw [schemeCard_def, Fin.sum_univ_succ, sharpnessMult_zero]
    have hrest : ∑ j : Fin (n + 4), pointParamCount 2 (sharpnessMult n j.succ) = n + 4 := by
      simp [sharpnessMult_succ]
    rw [hrest, pointParamCount_two, ← tri_eq_choose]
    have htri_n1 : tri (n + 1) = tri n + (n + 1) := tri_succ n
    have hn1 : (n - 1) + 1 = n := by omega
    have h2 : tri ((n - 1) + 1) = tri (n - 1) + ((n - 1) + 1) := tri_succ (n - 1)
    rw [hn1] at h2; omega
  have hα : α.totalDegree = 1 := linePoly_zero_totalDegree K
  have hcnt_α : curveCount m x α = n + 1 := counterexample_curveCount_line (by omega) K
  have hβ : β.totalDegree = 2 := parabolaPoly_totalDegree K
  have hβ_irr : Irreducible β := parabolaPoly_irreducible K
  have hcnt_β : curveCount m x β = 2 * n + 1 := counterexample_curveCount_parabola (by omega) K
  refine ⟨hm_pos, hm_anti, hcard, hsum, x, α, β, hx, hα, hcnt_α, hβ, hβ_irr, hcnt_β,
    counterexample_satisfiesLineCond hn K, counterexample_satisfiesConicCond hn K, ?_⟩
  intro hsol
  have hsol0 : IsNSolvable 2 (n - 1) (fun i ↦ m i - curveDelta x α i) x :=
    (isNSolvable_iff_sub_lineDelta m x hx hcard α hα hcnt_α).mp hsol
  have hconic0 : SatisfiesConicCond 2 (n - 1) (fun i ↦ m i - curveDelta x α i) x :=
    satisfiesConicCond_of_isNSolvable (fun i ↦ m i - curveDelta x α i) x hx hsol0
  rw [satisfiesConicCond_two_iff] at hconic0
  have hbeta_le := hconic0 β hβ
  rw [curveCount_def] at hbeta_le
  have hsum_beta :
      (∑ i : Fin (n + 5),
        if eval (x i) β = 0 then (m i - curveDelta x α i) else 0) =
      ∑ i : Fin (n + 5), if i.1 ≤ n + 2 then (m i - curveDelta x α i) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [x, β]
    have hiff := counterexample_on_parabola_iff (n := n) (K := K) i
    by_cases hi : i.1 ≤ n + 2
    · simp [hiff.mpr hi, hi]
    · simp [mt hiff.mp hi, hi]
  let f : Fin (n + 2) → Fin (n + 5) := fun j ↦ ⟨j.1 + 1, by omega⟩
  have hf_inj : Function.Injective f := fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp [f] at hv; exact Fin.ext (by omega)
  have hset : (Finset.univ.filter fun i : Fin (n + 5) ↦ i.1 ≤ n + 2) =
      insert 0 (Finset.univ.image f) := by
    ext i
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Fin.ext_iff, Fin.val_zero]
    constructor
    · intro hi
      by_cases hi0 : i.1 = 0
      · exact Or.inl hi0
      · right; exact ⟨⟨i.1 - 1, by omega⟩, by simp; omega⟩
    · rintro (hi0 | ⟨j, hj⟩) <;> omega
  have h0_not : (0 : Fin (n + 5)) ∉ Finset.univ.image f := by
    intro h; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val hj; dsimp [f] at this; omega
  rw [hsum_beta, ← Finset.sum_filter, hset, Finset.sum_insert h0_not,
    Finset.sum_image hf_inj.injOn] at hbeta_le
  have hd0 : curveDelta x α 0 = 1 :=
    (curveDelta_eq_one_iff).mpr ((counterexample_on_linePoly_iff 0).mpr (Or.inl rfl))
  have hrest : ∑ j : Fin (n + 2), (m (f j) - curveDelta x α (f j)) = n + 2 := by
    have hterm (j : Fin (n + 2)) : m (f j) - curveDelta x α (f j) = 1 := by
      have hdj : curveDelta x α (f j) = 0 := by
        rw [curveDelta_eq_zero_iff]
        intro h
        have := (counterexample_on_linePoly_iff (f j)).mp h
        dsimp [f] at this; omega
      dsimp only [m, f]
      rw [hdj, sharpnessMult_of_pos n (j.1 + 1) (by omega) (by omega)]
    simp [hterm]
  dsimp only [m] at hbeta_le
  rw [sharpnessMult_zero, hd0, hrest] at hbeta_le
  omega

end Counterexample2n3

end Papers.arxiv_2509_14359
