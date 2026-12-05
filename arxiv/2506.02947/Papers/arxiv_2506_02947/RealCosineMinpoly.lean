module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Emmrich and Stefan Kunis, "Real and
   finite field versions of Chebotarev's theorem", arXiv:2506.02947 (version dated 2025-09-30),
   https://arxiv.org/abs/2506.02947. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02947.RealCyclotomicGalois
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Chebyshev.Taylor

/-!
# Chebyshev Representation and Evaluation of the Real Cyclotomic Minimal Polynomial

Continuation of the Section 3 minimal-polynomial development from Tarek Emmrich and Stefan Kunis,
*Real and finite field versions of Chebotarev's theorem* (`arXiv:2506.02947`, version dated
`2025-09-30`, Section 3):

1. **Chebyshev representation of conjugates in $\mathbb{Q}[X]/P(X)$**: expressing the Galois
   conjugates $2\cos(2\pi j/p)$ ($1 \le j \le (p-1)/2$) in $\mathbb{Q}[X]/P(X)$ via the rescaled
   Chebyshev polynomials $\varphi_j(X) = C_j(X)$, together with the fixed point $\varphi_j(2) = 2$.
2. **Chebyshev factorization and evaluation at $2$**: $C_p(X) - 2 = P(X)^2 (X - 2)$, yielding
   $P(2) = p$ for every odd prime $p \ne 2$, as well as the Vieta–Fibonacci formula
   $P = S_{(p-1)/2} + S_{(p-3)/2}$ and the explicit binomial-sum formula.
3. **Witnesses**: explicit evaluations for $p = 3$, $p = 5$, and the $p = 2$ discrepancy witness
   $P_2(2) = 4 \ne 2$.

## Main declarations

- `Papers.arxiv_2506_02947.cosinePhi`,
  `Papers.arxiv_2506_02947.cosinePhi_def`,
  `Papers.arxiv_2506_02947.cosinePhi_one`,
  `Papers.arxiv_2506_02947.cosinePhi_two`,
  `Papers.arxiv_2506_02947.cosinePhi_add_three`,
  `Papers.arxiv_2506_02947.map_cosinePhi`,
  `Papers.arxiv_2506_02947.eval_two_cosinePhi`,
  `Papers.arxiv_2506_02947.aeval_cosinePhi_realCyclotomicGen`,
  `Papers.arxiv_2506_02947.isRoot_adjoinRoot_cosinePhi`,
  `Papers.arxiv_2506_02947.injOn_adjoinRoot_cosinePhi`,
  `Papers.arxiv_2506_02947.roots_map_adjoinRoot_realCyclotomicMinpoly`.
- `Papers.arxiv_2506_02947.two_mul_chebyshevT_half_sub_one_eq`,
  `Papers.arxiv_2506_02947.chebyshevC_sub_two_eq_minpoly_sq_mul`,
  `Papers.arxiv_2506_02947.eval_two_realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.eval_two_minpoly_int_realCyclotomicGen`,
  `Papers.arxiv_2506_02947.realCyclotomicMinpoly_eq_S_add_S`,
  `Papers.arxiv_2506_02947.chebyshevS_eq_sum_choose`,
  `Papers.arxiv_2506_02947.realCyclotomicMinpoly_eq_sum_choose`.
- `Papers.arxiv_2506_02947.realCyclotomicMinpoly_three`,
  `Papers.arxiv_2506_02947.eval_two_realCyclotomicMinpoly_three`,
  `Papers.arxiv_2506_02947.realCyclotomicMinpoly_five`,
  `Papers.arxiv_2506_02947.eval_two_realCyclotomicMinpoly_five`,
  `Papers.arxiv_2506_02947.cyclotomicField_five_strict_tower`,
  `Papers.arxiv_2506_02947.cyclotomicField_five_strict_tower_witness`,
  `Papers.arxiv_2506_02947.realCyclotomicMinpoly_two`,
  `Papers.arxiv_2506_02947.eval_two_minpoly_two_ne_two`.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`\label{sect:real}`,
`lines 374–437`):
- Explicit Vieta–Fibonacci and binomial-sum formulas (`lines 375–377`):
  `Papers.arxiv_2506_02947.realCyclotomicMinpoly_eq_S_add_S`,
  `Papers.arxiv_2506_02947.realCyclotomicMinpoly_eq_sum_choose`.
- Lemma `\label{Galoisgroupcosine}` (`lines 383–410`):
  `Papers.arxiv_2506_02947.cosinePhi`,
  `Papers.arxiv_2506_02947.cosinePhi_one`,
  `Papers.arxiv_2506_02947.cosinePhi_two`,
  `Papers.arxiv_2506_02947.cosinePhi_add_three`,
  `Papers.arxiv_2506_02947.eval_two_cosinePhi`,
  `Papers.arxiv_2506_02947.aeval_cosinePhi_realCyclotomicGen`,
  `Papers.arxiv_2506_02947.isRoot_adjoinRoot_cosinePhi`,
  `Papers.arxiv_2506_02947.injOn_adjoinRoot_cosinePhi`,
  `Papers.arxiv_2506_02947.roots_map_adjoinRoot_realCyclotomicMinpoly`.
- Lemma `\label{evaluationCosineMinPoly}` (`lines 414–437`):
  `Papers.arxiv_2506_02947.two_mul_chebyshevT_half_sub_one_eq`,
  `Papers.arxiv_2506_02947.chebyshevC_sub_two_eq_minpoly_sq_mul`,
  `Papers.arxiv_2506_02947.eval_two_realCyclotomicMinpoly`,
  `Papers.arxiv_2506_02947.eval_two_minpoly_int_realCyclotomicGen`.

## Formalization Notes

Lemma `\label{evaluationCosineMinPoly}` (`lines 414–416`) omits the hypothesis `p ≠ 2`; at
`p = 2`, the minimal polynomial of `2 * Real.cos (2 * Real.pi / 2) = -2` is `X + 2` and
evaluates at `2` to `4 ≠ 2` (see `Papers.arxiv_2506_02947.eval_two_minpoly_two_ne_two`).
-/

public section

namespace Papers.arxiv_2506_02947

open Polynomial IntermediateField IsCyclotomicExtension.Rat
open scoped NumberField

section GaloisGroupCosine

/-- The polynomials $\varphi_j(X) = C_j(X) \in R[X]$ expressing the Galois conjugates
$2\cos(2\pi j/p)$ as polynomials in $2\cos(2\pi/p)$ over any commutative ring $R$. -/
noncomputable def cosinePhi (R : Type*) [CommRing R] (j : ℕ) : R[X] :=
  Polynomial.Chebyshev.C R j

/-- Definitional unfolding of `Papers.arxiv_2506_02947.cosinePhi`. -/
theorem cosinePhi_def (R : Type*) [CommRing R] (j : ℕ) :
    cosinePhi R j = Polynomial.Chebyshev.C R j :=
  (rfl)

/-- $\varphi_0(X) = 2$. -/
@[simp, grind =]
theorem cosinePhi_zero (R : Type*) [CommRing R] :
    cosinePhi R 0 = 2 := by
  rw [cosinePhi_def]
  exact Polynomial.Chebyshev.C_zero R

/-- $\varphi_1(X) = X$. -/
@[simp, grind =]
theorem cosinePhi_one (R : Type*) [CommRing R] :
    cosinePhi R 1 = Polynomial.X := by
  rw [cosinePhi_def]
  exact Polynomial.Chebyshev.C_one R

/-- $\varphi_2(X) = X^2 - 2$. -/
theorem cosinePhi_two (R : Type*) [CommRing R] :
    cosinePhi R 2 = Polynomial.X ^ 2 - 2 := by
  rw [cosinePhi_def]
  exact Polynomial.Chebyshev.C_two R

/-- Two-step Chebyshev recurrence $\varphi_{j+2}(X) = X\varphi_{j+1}(X) - \varphi_j(X)$. -/
theorem cosinePhi_add_two (R : Type*) [CommRing R] (j : ℕ) :
    cosinePhi R (j + 2) = Polynomial.X * cosinePhi R (j + 1) - cosinePhi R j := by
  simp only [cosinePhi_def, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  exact Polynomial.Chebyshev.C_add_two R j

/-- Recurrence $\varphi_{j+3}(X) = X\varphi_{j+2}(X) - \varphi_{j+1}(X)$. -/
theorem cosinePhi_add_three (R : Type*) [CommRing R] (j : ℕ) :
    cosinePhi R (j + 3) = Polynomial.X * cosinePhi R (j + 2) - cosinePhi R (j + 1) := by
  simpa [add_assoc] using cosinePhi_add_two R (j + 1)

/-- `cosinePhi` commutes with polynomial coefficient ring homomorphisms. -/
@[simp, grind =]
theorem map_cosinePhi {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : ℕ) :
    (cosinePhi R j).map f = cosinePhi S j := by
  rw [cosinePhi_def, cosinePhi_def]
  exact Polynomial.Chebyshev.map_C f j

/-- Every polynomial $\varphi_j(X)$ fixes $2$, i.e., $\varphi_j(2) = 2$. -/
@[simp, grind =]
theorem eval_two_cosinePhi (R : Type*) [CommRing R] (j : ℕ) :
    (cosinePhi R j).eval 2 = 2 := by
  rw [cosinePhi_def]
  exact Polynomial.Chebyshev.C_eval_two R j

/-- Evaluating $\varphi_j(X)$ at $2\cos(2\pi/p)$ produces $2\cos(2\pi j/p)$. -/
theorem aeval_cosinePhi_realCyclotomicGen (p j : ℕ) :
    Polynomial.aeval (realCyclotomicGen p) (cosinePhi ℚ j) =
      2 * Real.cos (2 * j * Real.pi / p) := by
  rw [cosinePhi_def, Polynomial.Chebyshev.aeval_C, realCyclotomicGen_def,
    Polynomial.Chebyshev.C_two_mul_real_cos]
  congr 2
  push_cast
  ring

/-- In the quotient field $\mathbb{Q}[X]/P(X)$ (`AdjoinRoot (realCyclotomicMinpoly p)`), each
class $\varphi_j(X) \bmod P(X)$ for $j \in \{1, \dots, (p-1)/2\}$ is a root of $P$. -/
theorem isRoot_adjoinRoot_cosinePhi {p : ℕ} (hp : p.Prime) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 ((p - 1) / 2)) :
    ((realCyclotomicMinpoly p).map (algebraMap ℚ (AdjoinRoot (realCyclotomicMinpoly p)))).IsRoot
      (AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j)) := by
  have : Fact (Irreducible (realCyclotomicMinpoly p)) := ⟨irreducible_realCyclotomicMinpoly p⟩
  let ev : AdjoinRoot (realCyclotomicMinpoly p) →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom (realCyclotomicMinpoly p) (Algebra.ofId ℚ ℝ)
      (realCyclotomicGen p) (by
        simpa [← Polynomial.aeval_def] using aeval_realCyclotomicMinpoly p)
  have hev : ev (AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j)) =
      2 * Real.cos (2 * j * Real.pi / p) := by
    change AdjoinRoot.liftAlgHom (realCyclotomicMinpoly p) (Algebra.ofId ℚ ℝ)
      (realCyclotomicGen p) _ (AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j)) = _
    rw [AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId, ← Polynomial.aeval_def]
    exact aeval_cosinePhi_realCyclotomicGen p j
  rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  apply RingHom.injective ev.toRingHom
  change ev (Polynomial.aeval (AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j))
    (realCyclotomicMinpoly p)) = ev 0
  have h1 := Polynomial.aeval_algHom_apply ev
    (AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j)) (realCyclotomicMinpoly p)
  rw [← h1, hev, map_zero, Polynomial.aeval_def, ← Polynomial.eval_map]
  exact (isRoot_realCyclotomicMinpoly_two_mul_cos hp hj).eq_zero

/-- The classes $\varphi_j(X) \bmod P(X)$ for $j \in \{1, \dots, (p - 1)/2\}$ are pairwise distinct
in $\mathbb{Q}[X]/P(X)$. -/
theorem injOn_adjoinRoot_cosinePhi {p : ℕ} :
    Set.InjOn (fun j : ℕ ↦ AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j))
      (Finset.Icc 1 ((p - 1) / 2)) := by
  let ev : AdjoinRoot (realCyclotomicMinpoly p) →ₐ[ℚ] ℝ :=
    AdjoinRoot.liftAlgHom (realCyclotomicMinpoly p) (Algebra.ofId ℚ ℝ)
      (realCyclotomicGen p) (by
        simpa [← Polynomial.aeval_def] using aeval_realCyclotomicMinpoly p)
  intro i hi j hj hij
  have hev := congrArg ev hij
  dsimp only [ev] at hev
  rw [AdjoinRoot.liftAlgHom_mk, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId,
    ← Polynomial.aeval_def, ← Polynomial.aeval_def] at hev
  change Polynomial.aeval (realCyclotomicGen p) (cosinePhi ℚ i) =
      Polynomial.aeval (realCyclotomicGen p) (cosinePhi ℚ j) at hev
  rw [aeval_cosinePhi_realCyclotomicGen, aeval_cosinePhi_realCyclotomicGen] at hev
  exact (strictAntiOn_two_mul_cos_Icc p).injOn hi hj hev

/-- Typeclass instance witnessing irreducibility of `realCyclotomicMinpoly p` over $\mathbb{Q}$. -/
scoped instance instFactIrreducibleRealCyclotomicMinpoly (p : ℕ) :
    Fact (Irreducible (realCyclotomicMinpoly p)) :=
  ⟨irreducible_realCyclotomicMinpoly p⟩

/-- Over $\mathbb{Q}[X]/P(X)$, for an odd prime $p \ne 2$, the roots of $P(X)$ are precisely the
$(p - 1)/2$ distinct classes $\varphi_j(X) \bmod P(X)$ for $j \in \{1, \dots, (p - 1)/2\}$. -/
theorem roots_map_adjoinRoot_realCyclotomicMinpoly {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((realCyclotomicMinpoly p).map (algebraMap ℚ (AdjoinRoot (realCyclotomicMinpoly p)))).roots =
      ((Finset.Icc 1 ((p - 1) / 2)).image
        (fun j : ℕ ↦ AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j))).val := by
  let K := AdjoinRoot (realCyclotomicMinpoly p)
  let S : Finset K := (Finset.Icc 1 ((p - 1) / 2)).image
    (fun j : ℕ ↦ AdjoinRoot.mk (realCyclotomicMinpoly p) (cosinePhi ℚ j))
  have hcard : S.card = (p - 1) / 2 := by
    rw [Finset.card_image_of_injOn injOn_adjoinRoot_cosinePhi]
    simp
  have hmonic : ((realCyclotomicMinpoly p).map (algebraMap ℚ K)).Monic :=
    (monic_realCyclotomicMinpoly p).map _
  have hdeg : ((realCyclotomicMinpoly p).map (algebraMap ℚ K)).degree = ((p - 1) / 2 : ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero,
      (monic_realCyclotomicMinpoly p).natDegree_map, natDegree_realCyclotomicMinpoly hp hp2]
  exact Polynomial.roots_eq_of_degree_eq_card (p := (realCyclotomicMinpoly p).map (algebraMap ℚ K))
    (S := S) (fun x hx ↦ by
      rw [Finset.mem_image] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      exact (isRoot_adjoinRoot_cosinePhi hp hj).eq_zero)
    (by rw [hcard, hdeg])

end GaloisGroupCosine

section EvaluationAtTwo

private theorem monic_and_degree_chebyshevC (R : Type*) [CommRing R] [Nontrivial R] :
    ∀ n : ℕ, (Polynomial.Chebyshev.C R ((n + 1 : ℕ) : ℤ)).Monic ∧
      (Polynomial.Chebyshev.C R ((n + 1 : ℕ) : ℤ)).degree = ((n + 1 : ℕ) : WithBot ℕ)
  | 0 => by
    simp only [zero_add, Nat.cast_one, Polynomial.Chebyshev.C_one]
    exact ⟨Polynomial.monic_X, Polynomial.degree_X⟩
  | 1 => by
    have hC2 : Polynomial.Chebyshev.C R ((1 + 1 : ℕ) : ℤ) = Polynomial.X ^ 2 - 2 := by
      rw [show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num, Polynomial.Chebyshev.C_two]
    rw [hC2, ← map_ofNat Polynomial.C 2]
    have hdeg_lt : (Polynomial.C 2 : R[X]).degree < (Polynomial.X ^ 2 : R[X]).degree :=
      lt_of_le_of_lt Polynomial.degree_C_le (by rw [Polynomial.degree_X_pow]; norm_num)
    exact ⟨(Polynomial.monic_X_pow 2).sub_of_left hdeg_lt,
      (Polynomial.degree_sub_eq_left_of_degree_lt hdeg_lt).trans (Polynomial.degree_X_pow 2)⟩
  | n + 2 => by
    have ih1 := monic_and_degree_chebyshevC R n
    have ih2 := monic_and_degree_chebyshevC R (n + 1)
    have hrec : Polynomial.Chebyshev.C R ((n + 2 + 1 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.C R ((n + 1 + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.C R ((n + 1 : ℕ) : ℤ) := by
      rw [show ((n + 2 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.C_add_two]
      push_cast
      ring_nf
    rw [hrec]
    have hleft_monic :
        (Polynomial.X * Polynomial.Chebyshev.C R ((n + 1 + 1 : ℕ) : ℤ)).Monic :=
      Polynomial.monic_X.mul ih2.1
    have hleft_deg :
        (Polynomial.X * Polynomial.Chebyshev.C R ((n + 1 + 1 : ℕ) : ℤ)).degree =
          ((n + 2 + 1 : ℕ) : WithBot ℕ) := by
      rw [mul_comm Polynomial.X _, Polynomial.degree_mul_X, ih2.2]
      norm_cast
    have hlt :
        (Polynomial.Chebyshev.C R ((n + 1 : ℕ) : ℤ)).degree <
          (Polynomial.X * Polynomial.Chebyshev.C R ((n + 1 + 1 : ℕ) : ℤ)).degree := by
      rw [ih1.2, hleft_deg]
      norm_cast
      omega
    exact ⟨hleft_monic.sub_of_left hlt,
      (Polynomial.degree_sub_eq_left_of_degree_lt hlt).trans hleft_deg⟩

private theorem monic_and_degree_chebyshevS (R : Type*) [CommRing R] [Nontrivial R] :
    ∀ n : ℕ, (Polynomial.Chebyshev.S R (n : ℤ)).Monic ∧
      (Polynomial.Chebyshev.S R (n : ℤ)).degree = (n : WithBot ℕ)
  | 0 => by
    simp only [Nat.cast_zero, Polynomial.Chebyshev.S_zero]
    exact ⟨Polynomial.monic_one, Polynomial.degree_one⟩
  | 1 => by
    simp only [Nat.cast_one, Polynomial.Chebyshev.S_one]
    exact ⟨Polynomial.monic_X, Polynomial.degree_X⟩
  | n + 2 => by
    have ih1 := monic_and_degree_chebyshevS R n
    have ih2 := monic_and_degree_chebyshevS R (n + 1)
    have hrec : Polynomial.Chebyshev.S R ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.S R (n : ℤ) := by
      simp [Nat.cast_add]
    rw [hrec]
    have hleft_monic : (Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ)).Monic :=
      Polynomial.monic_X.mul ih2.1
    have hleft_deg :
        (Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ)).degree =
          ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [mul_comm Polynomial.X _, Polynomial.degree_mul_X, ih2.2]
      norm_cast
    have hlt :
        (Polynomial.Chebyshev.S R (n : ℤ)).degree <
          (Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ)).degree := by
      rw [ih1.2, hleft_deg]
      norm_cast
      omega
    exact ⟨hleft_monic.sub_of_left hlt,
      (Polynomial.degree_sub_eq_left_of_degree_lt hlt).trans hleft_deg⟩

private lemma sq_X_sub_C_dvd_of_isRoot {F : Type*} [Field F] {f : F[X]} {a : F}
    (hf : f.IsRoot a) (hdf : f.derivative.IsRoot a) :
    (Polynomial.X - Polynomial.C a) ^ 2 ∣ f := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hf
  have hq : q.IsRoot a := by
    have hd := congrArg (Polynomial.eval a)
      (Polynomial.derivative_mul (f := Polynomial.X - Polynomial.C a) (g := q))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
      add_zero] at hd
    rw [hdf.eq_zero] at hd
    exact hd.symm
  obtain ⟨s, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hq
  exact ⟨s, by ring⟩

private lemma eq_of_monic_of_dvd_of_natDegree_eq {R : Type*} [CommRing R] [IsDomain R]
    {f g : R[X]} (hf : f.Monic) (hg : g.Monic) (hdvd : g ∣ f)
    (hdeg : f.natDegree = g.natDegree) :
    f = g := by
  obtain ⟨h, rfl⟩ := hdvd
  have hh_ne : h ≠ 0 := fun hh ↦ by simp [hh] at hf
  have hmul := Polynomial.natDegree_mul hg.ne_zero hh_ne
  rw [hdeg] at hmul
  have hh_deg : h.natDegree = 0 := by omega
  have hh_monic : h.Monic := by
    rw [Polynomial.Monic, ← Polynomial.leadingCoeff_monic_mul hg]
    exact hf
  rw [Polynomial.eq_C_of_natDegree_eq_zero hh_deg] at hh_monic ⊢
  rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at hh_monic
  rw [hh_monic, map_one, mul_one]

/-- For an odd prime $p \ne 2$, $C_p(X) - 2 = P(X)^2 (X - 2)$ in $\mathbb{Q}[X]$. -/
theorem chebyshevC_sub_two_eq_minpoly_sq_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Polynomial.Chebyshev.C ℚ p - 2 =
      (realCyclotomicMinpoly p) ^ 2 * (Polynomial.X - 2) := by
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [Polynomial.map_sub, Polynomial.map_ofNat, Polynomial.Chebyshev.map_C, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
  let F : ℝ[X] := Polynomial.Chebyshev.C ℝ p - 2
  let Pℝ : ℝ[X] := (realCyclotomicMinpoly p).map (algebraMap ℚ ℝ)
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hCp := monic_and_degree_chebyshevC ℝ (p - 1)
  have hCp_nat : p - 1 + 1 = p := Nat.sub_add_cancel hp1
  rw [hCp_nat] at hCp
  have h2C : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  have hF_deg_lt : (2 : ℝ[X]).degree < (Polynomial.Chebyshev.C ℝ p).degree := by
    rw [hCp.2, h2C]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hp.pos)
  have hF_monic : F.Monic := hCp.1.sub_of_left hF_deg_lt
  have hF_deg : F.degree = (p : WithBot ℕ) :=
    (Polynomial.degree_sub_eq_left_of_degree_lt hF_deg_lt).trans hCp.2
  have hF_natDeg : F.natDegree = p := Polynomial.natDegree_eq_of_degree_eq_some hF_deg
  let S : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)
  let r : ℕ → ℝ := fun j ↦ 2 * Real.cos (2 * j * Real.pi / p)
  have hP_prod : Pℝ = ∏ j ∈ S, (Polynomial.X - Polynomial.C (r j)) :=
    map_realCyclotomicMinpoly_eq_prod hp hp2
  have hP_monic : Pℝ.Monic := (monic_realCyclotomicMinpoly p).map _
  have hX2_monic : (Polynomial.X - 2 : ℝ[X]).Monic := by
    rw [h2C]
    exact Polynomial.monic_X_sub_C (2 : ℝ)
  have hG_monic : (Pℝ ^ 2 * (Polynomial.X - 2)).Monic := (hP_monic.pow 2).mul hX2_monic
  have hG_natDeg : (Pℝ ^ 2 * (Polynomial.X - 2)).natDegree = p := by
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 hP_monic.ne_zero) hX2_monic.ne_zero,
      Polynomial.natDegree_pow, (monic_realCyclotomicMinpoly p).natDegree_map,
      natDegree_realCyclotomicMinpoly hp hp2, h2C, Polynomial.natDegree_X_sub_C]
    rcases hp.eq_two_or_odd'.resolve_left hp2 with ⟨k, rfl⟩
    omega
  have hdvd_X2 : Polynomial.X - 2 ∣ F := by
    rw [h2C, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    dsimp [F]
    rw [Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.Chebyshev.C_eval_two, sub_self]
  have hdvd_sq : ∀ j ∈ S, (Polynomial.X - Polynomial.C (r j)) ^ 2 ∣ F := by
    intro j hj
    refine sq_X_sub_C_dvd_of_isRoot ?_ ?_
    · rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_ofNat]
      change (Polynomial.Chebyshev.C ℝ p).eval (2 * Real.cos (2 * j * Real.pi / p)) - 2 = 0
      rw [Polynomial.Chebyshev.C_two_mul_real_cos]
      have hmul : ((p : ℤ) : ℝ) * (2 * j * Real.pi / p) = (j : ℕ) * (2 * Real.pi) := by
        have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        push_cast
        field_simp
      rw [hmul, Real.cos_nat_mul_two_pi]
      ring
    · rw [Polynomial.IsRoot.def]
      have hC_eq : Polynomial.Chebyshev.C ℝ p =
          2 * (Polynomial.Chebyshev.T ℝ p).comp (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := by
        simpa [one_div] using Polynomial.Chebyshev.C_eq_two_mul_T_comp_half_mul_X ℝ p
      have hderiv : F.derivative =
          (Polynomial.Chebyshev.T ℝ p).derivative.comp
            (Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := by
        dsimp [F]
        rw [Polynomial.derivative_sub, Polynomial.derivative_ofNat, sub_zero, hC_eq,
          Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
          Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
          zero_mul, zero_add, Polynomial.derivative_X, mul_one, ← mul_assoc,
          ← map_ofNat Polynomial.C 2, ← Polynomial.C_mul]
        norm_num
      rw [hderiv, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.Chebyshev.T_derivative_eq_U, Polynomial.eval_mul,
        Polynomial.eval_intCast]
      have hhalf : (1 / 2 : ℝ) * r j = Real.cos (2 * j * Real.pi / p) := by
        dsimp [r]
        ring
      rw [hhalf]
      suffices (Polynomial.Chebyshev.U ℝ (p - 1 : ℤ)).eval (Real.cos (2 * j * Real.pi / p)) = 0 by
        simp [this]
      have hj_mem := Finset.mem_Icc.mp hj
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hθ0 : 0 < 2 * (j : ℝ) * Real.pi / p := by
        have hj1 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
        positivity
      have hθpi : 2 * (j : ℝ) * Real.pi / p < Real.pi := by
        have h2j : (2 * j : ℝ) < p := by exact_mod_cast (by omega : 2 * j < p)
        calc 2 * (j : ℝ) * Real.pi / p = (2 * j : ℝ) / p * Real.pi := by ring
          _ < 1 * Real.pi := by gcongr; exact (div_lt_one hp_pos).mpr h2j
          _ = Real.pi := one_mul _
      have hsin_pos : 0 < Real.sin (2 * j * Real.pi / p) :=
        Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
      have hU := Polynomial.Chebyshev.U_real_cos (2 * j * Real.pi / p) ((p : ℤ) - 1)
      have hsin0 : Real.sin ((((p : ℤ) - 1 : ℤ) + 1 : ℤ) * (2 * j * Real.pi / p)) = 0 := by
        have hmul : ((((p : ℤ) - 1 : ℤ) + 1 : ℤ) : ℝ) * (2 * j * Real.pi / p) =
            ((2 * j : ℕ) : ℝ) * Real.pi := by
          push_cast
          have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
          field_simp
          ring
        rw [hmul, Real.sin_nat_mul_pi]
      push_cast at hU hsin0
      rw [hsin0] at hU
      exact (mul_eq_zero.mp hU).resolve_right hsin_pos.ne'
  have hcop : ∀ a b : ℝ, a ≠ b → IsCoprime (Polynomial.X - Polynomial.C a)
      (Polynomial.X - Polynomial.C b) := by
    intro a b hab
    refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
          -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      _ = Polynomial.C (b - a)⁻¹ * (Polynomial.C b - Polynomial.C a) := by ring
      _ = Polynomial.C ((b - a)⁻¹ * (b - a)) := by
        rw [← Polynomial.C_sub, ← Polynomial.C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hba, Polynomial.C_1]
  have hdvd_Psq : Pℝ ^ 2 ∣ F := by
    dsimp only [Pℝ] at *
    rw [hP_prod, ← Finset.prod_pow]
    refine Finset.prod_dvd_of_coprime ?_ hdvd_sq
    intro i hi j hj hij
    have hr_ne : r i ≠ r j := fun h ↦ hij ((strictAntiOn_two_mul_cos_Icc p).injOn hi hj h)
    exact (hcop (r i) (r j) hr_ne).pow
  have hcop_P2 : IsCoprime (Pℝ ^ 2) (Polynomial.X - 2) := by
    rw [hP_prod, ← Finset.prod_pow, h2C]
    refine IsCoprime.prod_left fun j hj ↦ ?_
    have hr_lt : r j < 2 := (two_mul_cos_mem_Ioo hj).2
    exact (hcop (r j) 2 hr_lt.ne).pow_left
  have hdvd_G : Pℝ ^ 2 * (Polynomial.X - 2) ∣ F := hcop_P2.mul_dvd hdvd_Psq hdvd_X2
  exact eq_of_monic_of_dvd_of_natDegree_eq hF_monic hG_monic hdvd_G
    (hF_natDeg.trans hG_natDeg.symm)

/-- For an odd prime $p \ne 2$, $2(T_p(X/2) - 1) = P(X)^2 (X - 2)$ in $\mathbb{Q}[X]$. -/
theorem two_mul_chebyshevT_half_sub_one_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 * ((Polynomial.Chebyshev.T ℚ p).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) - 1) =
      (realCyclotomicMinpoly p) ^ 2 * (Polynomial.X - 2) := by
  have hC : Polynomial.Chebyshev.C ℚ p =
      2 * (Polynomial.Chebyshev.T ℚ p).comp (Polynomial.C (1 / 2 : ℚ) * Polynomial.X) := by
    simpa [one_div] using Polynomial.Chebyshev.C_eq_two_mul_T_comp_half_mul_X ℚ p
  rw [← chebyshevC_sub_two_eq_minpoly_sq_mul hp hp2, hC]
  ring

/-- For an odd prime $p \ne 2$, $P(2)^2 = p^2$. -/
theorem eval_two_realCyclotomicMinpoly_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((realCyclotomicMinpoly p).eval 2) ^ 2 = (p : ℚ) ^ 2 := by
  obtain ⟨r, hr⟩ := Polynomial.Chebyshev.exists_C_sub_two_eq (R := ℚ) p
  have h2 : Polynomial.C (2 : ℚ) = (2 : ℚ[X]) := map_ofNat Polynomial.C 2
  rw [h2, chebyshevC_sub_two_eq_minpoly_sq_mul hp hp2] at hr
  have hfac :
      ((realCyclotomicMinpoly p) ^ 2 -
        (Polynomial.C ((p : ℚ) ^ 2) +
          Polynomial.C ((p : ℚ) ^ 2 * ((p : ℚ) ^ 2 - 1) / 12) * (Polynomial.X - 2) +
          (Polynomial.X - 2) ^ 2 * r)) * (Polynomial.X - 2) = 0 := by
    push_cast at hr
    linear_combination hr
  have hX2 : (Polynomial.X - 2 : ℚ[X]) ≠ 0 := by
    rw [← h2]
    exact Polynomial.X_sub_C_ne_zero (2 : ℚ)
  have hsq : (realCyclotomicMinpoly p) ^ 2 =
      Polynomial.C ((p : ℚ) ^ 2) +
        Polynomial.C ((p : ℚ) ^ 2 * ((p : ℚ) ^ 2 - 1) / 12) * (Polynomial.X - 2) +
        (Polynomial.X - 2) ^ 2 * r :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hX2)
  have heval := congrArg (Polynomial.eval 2) hsq
  simpa using heval

/-- For an odd prime $p \ne 2$, the minimal polynomial $P(X)$ of $2\cos(2\pi/p)$ evaluates at $2$
to $P(2) = p$. -/
theorem eval_two_realCyclotomicMinpoly {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (realCyclotomicMinpoly p).eval 2 = (p : ℚ) := by
  have hsq := eval_two_realCyclotomicMinpoly_sq hp hp2
  have hposR : (0 : ℝ) < (((realCyclotomicMinpoly p).eval 2 : ℚ) : ℝ) := by
    have hmap : (((realCyclotomicMinpoly p).eval 2 : ℚ) : ℝ) =
        ((realCyclotomicMinpoly p).map (algebraMap ℚ ℝ)).eval 2 := by
      have h1 := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (R := ℚ) (A := ℝ)
        (2 : ℚ) (realCyclotomicMinpoly p)
      rw [map_ofNat] at h1
      rw [Polynomial.eval_map_algebraMap, h1]
      rfl
    rw [hmap, map_realCyclotomicMinpoly_eq_prod hp hp2, Polynomial.eval_prod]
    refine Finset.prod_pos fun j hj ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_pos]
    exact (two_mul_cos_mem_Ioo hj).2
  have hpos : 0 < (realCyclotomicMinpoly p).eval 2 := by exact_mod_cast hposR
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
    linarith

/-- For an odd prime $p \ne 2$, the integral minimal polynomial of $2\cos(2\pi/p)$ evaluates at
$2$ to $p$. -/
theorem eval_two_minpoly_int_realCyclotomicGen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (minpoly ℤ (realCyclotomicGen p)).eval 2 = (p : ℤ) := by
  apply Int.cast_injective (α := ℚ)
  have hmap : (((minpoly ℤ (realCyclotomicGen p)).eval 2 : ℤ) : ℚ) =
      ((minpoly ℤ (realCyclotomicGen p)).map (algebraMap ℤ ℚ)).eval 2 := by
    have h1 := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (R := ℤ) (A := ℚ)
      (2 : ℤ) (minpoly ℤ (realCyclotomicGen p))
    rw [map_ofNat] at h1
    rw [Polynomial.eval_map_algebraMap, h1]
    rfl
  rw [hmap, map_minpoly_int_realCyclotomicGen]
  simpa using eval_two_realCyclotomicMinpoly hp hp2

/-- Explicit Vieta–Fibonacci formula for an odd prime $p \ne 2$:
$P(X) = S_{(p-1)/2}(X) + S_{(p-3)/2}(X)$. -/
theorem realCyclotomicMinpoly_eq_S_add_S {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    realCyclotomicMinpoly p =
      Polynomial.Chebyshev.S ℚ ((p - 1) / 2 : ℕ) +
        Polynomial.Chebyshev.S ℚ ((p - 3) / 2 : ℕ) := by
  rcases hp.eq_two_or_odd'.resolve_left hp2 with ⟨n, rfl⟩
  have hn1 : 1 ≤ n := by have := hp.two_le; omega
  have h1 : (2 * n + 1 - 1) / 2 = n := by omega
  have h2 : (2 * n + 1 - 3) / 2 = n - 1 := by omega
  rw [h1, h2]
  let Q : ℚ[X] := Polynomial.Chebyshev.S ℚ n + Polynomial.Chebyshev.S ℚ (n - 1 : ℕ)
  have hSn := monic_and_degree_chebyshevS ℚ n
  have hSn1 := monic_and_degree_chebyshevS ℚ (n - 1)
  have hlt : (Polynomial.Chebyshev.S ℚ ((n - 1 : ℕ) : ℤ)).degree <
      (Polynomial.Chebyshev.S ℚ (n : ℤ)).degree := by
    rw [hSn.2, hSn1.2]
    norm_cast
    omega
  have hQ_monic : Q.Monic := hSn.1.add_of_left hlt
  have hQ_deg : Q.degree = (n : WithBot ℕ) :=
    (Polynomial.degree_add_eq_left_of_degree_lt hlt).trans hSn.2
  have hQ_natDeg : Q.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hQ_deg
  have hQ_aeval : Polynomial.aeval (realCyclotomicGen (2 * n + 1)) Q = 0 := by
    let θ : ℝ := 2 * Real.pi / ((2 * n + 1 : ℕ) : ℝ)
    have hp_pos : (0 : ℝ) < (2 * n + 1 : ℕ) := by positivity
    have hθ0 : 0 < θ := by positivity
    have hθpi : θ < Real.pi := by
      have h2lt : (2 : ℝ) < (2 * n + 1 : ℕ) := by exact_mod_cast (by omega : 2 < 2 * n + 1)
      calc θ = 2 / ((2 * n + 1 : ℕ) : ℝ) * Real.pi := by ring
        _ < 1 * Real.pi := by gcongr; exact (div_lt_one hp_pos).mpr h2lt
        _ = Real.pi := one_mul _
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi
    have hmul0 : (Q.map (algebraMap ℚ ℝ)).eval (2 * Real.cos θ) * Real.sin θ = 0 := by
      rw [Polynomial.map_add, Polynomial.Chebyshev.map_S, Polynomial.Chebyshev.map_S,
        Polynomial.eval_add, add_mul, Polynomial.Chebyshev.S_two_mul_real_cos,
        Polynomial.Chebyshev.S_two_mul_real_cos]
      have harg : (((n : ℤ) + 1 : ℤ) : ℝ) * θ =
          2 * Real.pi - ((((n - 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) * θ := by
        dsimp [θ]
        push_cast [Nat.cast_sub hn1]
        have hnz : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      push_cast at harg ⊢
      rw [harg, Real.sin_two_pi_sub, neg_add_cancel]
    have heval0 : (Q.map (algebraMap ℚ ℝ)).eval (2 * Real.cos θ) = 0 :=
      (mul_eq_zero.mp hmul0).resolve_right hsin_pos.ne'
    simpa [Polynomial.eval_map_algebraMap, realCyclotomicGen_def, θ] using heval0
  have hdvd : realCyclotomicMinpoly (2 * n + 1) ∣ Q := by
    rw [realCyclotomicMinpoly_def]
    exact minpoly.dvd ℚ (realCyclotomicGen (2 * n + 1)) hQ_aeval
  symm
  refine eq_of_monic_of_dvd_of_natDegree_eq hQ_monic (monic_realCyclotomicMinpoly _) hdvd ?_
  rw [hQ_natDeg, natDegree_realCyclotomicMinpoly hp hp2, h1]

/-- Integral Vieta–Fibonacci formula for an odd prime $p \ne 2$:
$\mathrm{minpoly}_{\mathbb{Z}}(2\cos(2\pi/p)) = S_{(p-1)/2} + S_{(p-3)/2}$. -/
theorem minpoly_int_realCyclotomicGen_eq_S_add_S {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    minpoly ℤ (realCyclotomicGen p) =
      Polynomial.Chebyshev.S ℤ ((p - 1) / 2 : ℕ) +
        Polynomial.Chebyshev.S ℤ ((p - 3) / 2 : ℕ) := by
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  rw [map_minpoly_int_realCyclotomicGen, realCyclotomicMinpoly_eq_S_add_S hp hp2,
    Polynomial.map_add, Polynomial.Chebyshev.map_S, Polynomial.Chebyshev.map_S]

private lemma chebyshevS_sum_coeff (R : Type*) [CommRing R] (n m : ℕ) :
    (∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : R) ^ k * ((n - k).choose k : R)) * Polynomial.X ^ (n - 2 * k)).coeff
        m =
      if m ≤ n ∧ Even (n - m) then
        (-1 : R) ^ ((n - m) / 2) * (((n + m) / 2).choose ((n - m) / 2) : R)
      else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · obtain ⟨hmn, hev⟩ := h
    obtain ⟨k, hk⟩ := hev
    have hk_eq : n - m = 2 * k := by omega
    have hk_lt : k ∈ Finset.range (n / 2 + 1) := by
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_eq_single k]
    · have hsub : m = n - 2 * k := by omega
      have hdiv : (n - m) / 2 = k := by omega
      have hnk : n - k = (n + m) / 2 := by omega
      simp only [eq_true hsub, ↓reduceIte, hdiv, hnk]
    · intro b hb _
      rw [Finset.mem_range] at hb
      have hne : m ≠ n - 2 * b := by omega
      simp only [eq_false hne, ↓reduceIte]
    · intro hk_not
      exact absurd hk_lt hk_not
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hne : m ≠ n - 2 * k := by
      intro heq
      exact h ⟨by omega, ⟨k, by omega⟩⟩
    simp only [eq_false hne, ↓reduceIte]

/-- Explicit binomial-sum expansion of the Chebyshev polynomial $S_n(X)$:
$S_n(X) = \sum_{0 \le k \le n/2} (-1)^k \binom{n - k}{k} X^{n - 2k}$. -/
theorem chebyshevS_eq_sum_choose (R : Type*) [CommRing R] :
    ∀ n : ℕ, Polynomial.Chebyshev.S R (n : ℤ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C ((-1 : R) ^ k * ((n - k).choose k : R)) * Polynomial.X ^ (n - 2 * k)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih1 := chebyshevS_eq_sum_choose R (n + 1)
    have ih0 := chebyshevS_eq_sum_choose R n
    have hrec : Polynomial.Chebyshev.S R ((n + 2 : ℕ) : ℤ) =
        Polynomial.X * Polynomial.Chebyshev.S R ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.S R (n : ℤ) := by
      simp [Nat.cast_add]
    rw [hrec, ih1, ih0]
    ext m
    rw [Polynomial.coeff_sub]
    cases m with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, chebyshevS_sum_coeff, chebyshevS_sum_coeff]
      simp only [Nat.zero_le, Nat.sub_zero, Nat.add_zero, true_and]
      by_cases hn : Even n
      · have hn2 : Even (n + 2) := hn.add even_two
        simp only [eq_true hn2, eq_true hn, ↓reduceIte]
        have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
        obtain ⟨j, hj⟩ := hn
        have hj' : n / 2 = j := by omega
        rw [hdiv, hj', Nat.choose_self, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
          zero_sub, pow_succ, mul_neg_one]
      · have hn2 : ¬ Even (n + 2) := fun h ↦ hn ((Nat.even_add.mp h).mpr even_two)
        simp only [eq_false hn2, eq_false hn, ↓reduceIte, sub_self]
    | succ m =>
      rw [Polynomial.coeff_X_mul, chebyshevS_sum_coeff, chebyshevS_sum_coeff,
        chebyshevS_sum_coeff]
      by_cases h1 : m ≤ n + 1 ∧ Even (n + 1 - m)
      · have h2 : m + 1 ≤ n + 2 ∧ Even (n + 2 - (m + 1)) :=
          ⟨by omega, by simpa [Nat.succ_sub_succ] using h1.2⟩
        simp only [eq_true h2, eq_true h1, ↓reduceIte]
        by_cases h0 : m + 1 ≤ n
        · have h0' : m + 1 ≤ n ∧ Even (n - (m + 1)) := by
            refine ⟨h0, ?_⟩
            have heq : n + 1 - m = n - (m + 1) + 2 := by omega
            rw [heq] at h1
            exact (Nat.even_add.mp h1.2).mpr even_two
          simp only [eq_true h0', ↓reduceIte]
          have hd1 : (n + 2 - (m + 1)) / 2 = (n - (m + 1)) / 2 + 1 := by omega
          have hd2 : (n + 1 - m) / 2 = (n - (m + 1)) / 2 + 1 := by omega
          have hs1 : (n + 2 + (m + 1)) / 2 = (n + 1 + m) / 2 + 1 := by omega
          have hs2 : (n + (m + 1)) / 2 = (n + 1 + m) / 2 := by omega
          rw [hd1, hd2, hs1, hs2, Nat.choose_succ_succ]
          push_cast
          ring
        · have h0' : ¬ (m + 1 ≤ n ∧ Even (n - (m + 1))) := fun h ↦ h0 h.1
          simp only [eq_false h0', ↓reduceIte]
          have hmn : m = n + 1 ∨ m = n := by omega
          rcases hmn with rfl | rfl
          · have h2a : n + 2 - (n + 1 + 1) = 0 := by omega
            have h1a : n + 1 - (n + 1) = 0 := by omega
            have h2b : (n + 2 + (n + 1 + 1)) / 2 = n + 2 := by omega
            have h1b : (n + 1 + (n + 1)) / 2 = n + 1 := by omega
            rw [h2a, h1a, h2b, h1b]
            simp
          · have h2a : (m + 2 - (m + 1)) / 2 = 0 := by omega
            have h1a : (m + 1 - m) / 2 = 0 := by omega
            have h2b : (m + 2 + (m + 1)) / 2 = m + 1 := by omega
            have h1b : (m + 1 + m) / 2 = m := by omega
            rw [h2a, h1a, h2b, h1b]
            simp
      · have h2 : ¬ (m + 1 ≤ n + 2 ∧ Even (n + 2 - (m + 1))) := fun h ↦
          h1 ⟨by omega, by simpa [Nat.succ_sub_succ] using h.2⟩
        have h0 : ¬ (m + 1 ≤ n ∧ Even (n - (m + 1))) := by
          intro h
          apply h1
          refine ⟨by omega, ?_⟩
          have heq : n + 1 - m = n - (m + 1) + 2 := by omega
          rw [heq]
          exact h.2.add even_two
        simp only [eq_false h2, eq_false h1, eq_false h0, ↓reduceIte, sub_zero]

/-- Explicit binomial-sum formula of Cihlář–Fuka–Kuřil for `realCyclotomicMinpoly p` ($p \ne 2$):
with $n = (p - 1)/2$,
$P(X) = \sum_{0 \le k \le n/2} (-1)^k \binom{n-k}{k} X^{n-2k} +
\sum_{0 \le k < n/2} (-1)^k \binom{n-k-1}{k} X^{n-2k-1}$. -/
theorem realCyclotomicMinpoly_eq_sum_choose {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    let n : ℕ := (p - 1) / 2
    realCyclotomicMinpoly p =
      (∑ k ∈ Finset.range (n / 2 + 1),
          Polynomial.C ((-1 : ℚ) ^ k * ((n - k).choose k : ℚ)) * Polynomial.X ^ (n - 2 * k)) +
        ∑ k ∈ Finset.range ((n + 1) / 2),
          Polynomial.C ((-1 : ℚ) ^ k * ((n - k - 1).choose k : ℚ)) *
            Polynomial.X ^ (n - 2 * k - 1) := by
  intro n
  have hn1 : 1 ≤ n := by
    have := hp.two_le
    rcases hp.eq_two_or_odd'.resolve_left hp2 with ⟨m, rfl⟩
    dsimp [n]
    omega
  have hn_sub : (p - 3) / 2 = n - 1 := by
    rcases hp.eq_two_or_odd'.resolve_left hp2 with ⟨m, rfl⟩
    dsimp [n]
    omega
  have hhalf : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
  rw [realCyclotomicMinpoly_eq_S_add_S hp hp2, hn_sub, chebyshevS_eq_sum_choose ℚ n,
    chebyshevS_eq_sum_choose ℚ (n - 1), hhalf]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : n - 1 - k = n - k - 1 := by omega
  have h2 : n - 1 - 2 * k = n - 2 * k - 1 := by omega
  rw [h1, h2]

end EvaluationAtTwo

section Witnesses

/-- Witness ($p = 3$): the minimal polynomial of $2\cos(2\pi/3) = -1$ is $X + 1$. -/
theorem realCyclotomicMinpoly_three :
    realCyclotomicMinpoly 3 = Polynomial.X + 1 := by
  rw [realCyclotomicMinpoly_eq_S_add_S (by decide) (by decide)]
  simp

/-- Witness ($p = 3$): $P_3(2) = 3$. -/
theorem eval_two_realCyclotomicMinpoly_three :
    (realCyclotomicMinpoly 3).eval 2 = 3 := by
  rw [realCyclotomicMinpoly_three]
  norm_num

/-- Witness ($p = 5$): the minimal polynomial of $2\cos(2\pi/5)$ is $X^2 + X - 1$. -/
theorem realCyclotomicMinpoly_five :
    realCyclotomicMinpoly 5 = Polynomial.X ^ 2 + Polynomial.X - 1 := by
  rw [realCyclotomicMinpoly_eq_S_add_S (by decide) (by decide)]
  norm_num only
  rw [Polynomial.Chebyshev.S_two, Polynomial.Chebyshev.S_one]
  ring

/-- Witness ($p = 5$): $P_5(2) = 5$. -/
theorem eval_two_realCyclotomicMinpoly_five :
    (realCyclotomicMinpoly 5).eval 2 = 5 := by
  rw [realCyclotomicMinpoly_five]
  norm_num

/-- Non-vacuity witness ($p = 5$): the strict tower
$\mathbb{Q} \subsetneq \mathrm{Fix}(H) \subsetneq K$ holds for any $5$-th cyclotomic extension
$K/\mathbb{Q}$, with quadratic real subfield and cyclic quotient Galois group of order $2$. -/
theorem cyclotomicField_five_strict_tower (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {5} ℚ K] :
    (⊥ : IntermediateField ℚ K) < realCyclotomicSubfield 5 K ∧
      realCyclotomicSubfield 5 K < ⊤ ∧
      Module.finrank ℚ (realCyclotomicSubfield 5 K) = 2 ∧
      Nat.card Gal(realCyclotomicSubfield 5 K / ℚ) = 2 := by
  have hp : Nat.Prime 5 := by decide
  refine ⟨bot_lt_realCyclotomicSubfield hp (by decide) K,
    realCyclotomicSubfield_lt_top (by decide) K,
    finrank_realCyclotomicSubfield hp (by decide) K,
    card_gal_realCyclotomicSubfield hp (by decide) K⟩

/-- Inhabited non-vacuity witness ($p = 5$): `CyclotomicField 5 ℚ` realizes the strict tower
$\mathbb{Q} \subsetneq \mathrm{Fix}(H) \subsetneq \mathbb{Q}(\omega_5)$. -/
theorem cyclotomicField_five_strict_tower_witness :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCyclotomicExtension {5} ℚ K),
      (⊥ : IntermediateField ℚ K) < realCyclotomicSubfield 5 K ∧
        realCyclotomicSubfield 5 K < ⊤ ∧
        Module.finrank ℚ (realCyclotomicSubfield 5 K) = 2 ∧
        Nat.card Gal(realCyclotomicSubfield 5 K / ℚ) = 2 := by
  have : NeZero (5 : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  exact ⟨CyclotomicField 5 ℚ, inferInstance, inferInstance, inferInstance,
    cyclotomicField_five_strict_tower (CyclotomicField 5 ℚ)⟩

/-- Sharpness witness ($p = 2$): $2\cos(2\pi/2) = -2$. -/
theorem realCyclotomicGen_two : realCyclotomicGen 2 = -2 := by
  rw [realCyclotomicGen_def]
  norm_num

/-- Sharpness witness ($p = 2$): the minimal polynomial of $2\cos(2\pi/2) = -2$ is $X + 2$. -/
theorem realCyclotomicMinpoly_two :
    realCyclotomicMinpoly 2 = Polynomial.X + 2 := by
  rw [realCyclotomicMinpoly_def, realCyclotomicGen_two]
  have hX2 : (Polynomial.X + 2 : ℚ[X]) = Polynomial.X - Polynomial.C (-2) := by
    rw [Polynomial.C_neg, sub_neg_eq_add, map_ofNat]
  have hirr : Irreducible (Polynomial.X + 2 : ℚ[X]) := by
    rw [hX2]
    exact Polynomial.irreducible_X_sub_C (-2 : ℚ)
  have hmon : (Polynomial.X + 2 : ℚ[X]).Monic := by
    rw [hX2]
    exact Polynomial.monic_X_sub_C (-2 : ℚ)
  have heval : Polynomial.aeval (-2 : ℝ) (Polynomial.X + 2 : ℚ[X]) = 0 := by
    simp only [map_add, Polynomial.aeval_X, map_ofNat]
    norm_num
  exact (minpoly.eq_of_irreducible_of_monic hirr heval hmon).symm

/-- Sharpness witness ($p = 2$): for $p = 2$, the minimal polynomial $X + 2$ of $2\cos(2\pi/2)$
evaluates at $2$ to $4 \ne 2$, showing why oddness ($p \ne 2$) is essential. -/
theorem eval_two_minpoly_two_ne_two :
    (minpoly ℚ (2 * Real.cos (2 * Real.pi / (2 : ℕ)))).eval 2 = 4 ∧
      (minpoly ℚ (2 * Real.cos (2 * Real.pi / (2 : ℕ)))).eval 2 ≠ 2 := by
  have h : minpoly ℚ (2 * Real.cos (2 * Real.pi / (2 : ℕ))) = Polynomial.X + 2 := by
    simpa [realCyclotomicMinpoly_def, realCyclotomicGen_def] using realCyclotomicMinpoly_two
  rw [h]
  norm_num

end Witnesses

end Papers.arxiv_2506_02947
