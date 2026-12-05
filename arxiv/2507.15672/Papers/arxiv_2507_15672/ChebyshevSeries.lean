module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import Papers.arxiv_2507_15672.TrigonometricHermitePade

import PaperLib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Chebyshev Series, Even Laurent Transfer, and Toeplitz–Hankel Decomposition (Section 3.1)

Foundation for Section 3.1 of Starovoitov, Kruglikov, and Osnach (`arXiv:2507.15672`):
`ChebSeries`, `toTrigSeries`, `chebMulCoeff`, `chebToEvenLaurent`, `evenLaurentToCheb`, Problem
`A^{ch}` (`IsChebHermitePadeApprox`, Eq. (34), Definition 10), existence, `mVec = 0`
uniqueness, and `rank trigHMatrix = rank chebHMatrix + rank chebOddMatrix`.
-/

public section

open scoped Matrix Polynomial LaurentPolynomial BigOperators ComplexConjugate

namespace Papers.arxiv_2507_15672

open PowerSeries (multiIndexOrder hermiteNumDeg hermiteRowEquiv)
open Polynomial.Chebyshev (chebyshevReprCoeff)

section ChebSeriesDefs

/-- A formal Chebyshev series `a0 / 2 + ∑_{l=1}^∞ a l * T_l(x)` with real coefficients. -/
@[ext] structure ChebSeries where
  /-- Twice the constant term (`a_0` in `a_0 / 2`). -/
  a0 : ℝ
  /-- Chebyshev coefficients `a_l` (`l ≥ 1`). -/
  a : ℕ → ℝ

namespace ChebSeries

/-- The `l`-th term of a Chebyshev series `f` evaluated at `x : ℝ`. -/
noncomputable def term (f : ChebSeries) (x : ℝ) (l : ℕ) : ℝ :=
  if l = 0 then f.a0 / 2 else f.a l * (Polynomial.Chebyshev.T ℝ (l : ℤ)).eval x

theorem term_def (f : ChebSeries) (x : ℝ) (l : ℕ) : f.term x l =
    if l = 0 then f.a0 / 2 else f.a l * (Polynomial.Chebyshev.T ℝ (l : ℤ)).eval x := by rfl
@[simp] theorem term_zero (f : ChebSeries) (x : ℝ) : f.term x 0 = f.a0 / 2 := by simp [term]
@[simp] theorem term_succ (f : ChebSeries) (x : ℝ) (l : ℕ) : f.term x (l + 1) =
    f.a (l + 1) * (Polynomial.Chebyshev.T ℝ ((l + 1 : ℕ) : ℤ)).eval x := by simp [term]

/-- Pointwise convergence on `[-1, 1]` of `f` to `fn : ℝ → ℝ`. -/
def ConvergesTo (f : ChebSeries) (fn : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasSum (f.term x) (fn x)

theorem convergesTo_def (f : ChebSeries) (fn : ℝ → ℝ) :
    f.ConvergesTo fn = ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasSum (f.term x) (fn x) := by rfl
@[simp] theorem convergesTo_iff (f : ChebSeries) (fn : ℝ → ℝ) :
    f.ConvergesTo fn ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, HasSum (f.term x) (fn x) := by rfl

/-- Symmetrized half-coefficient `h_p` (`a_0 / 2` for `p = 0`, `a_{|p|} / 2` for `p ≠ 0`). -/
noncomputable def hcoeff (f : ChebSeries) (p : ℤ) : ℝ :=
  if p = 0 then f.a0 / 2 else f.a p.natAbs / 2

theorem hcoeff_def (f : ChebSeries) (p : ℤ) :
    f.hcoeff p = if p = 0 then f.a0 / 2 else f.a p.natAbs / 2 := by rfl
@[simp] theorem hcoeff_zero (f : ChebSeries) : f.hcoeff 0 = f.a0 / 2 := by simp [hcoeff]
@[simp] theorem hcoeff_ofNat_pos (f : ChebSeries) {l : ℕ} (hl : 0 < l) :
    f.hcoeff (l : ℤ) = f.a l / 2 := by simp [hcoeff, hl.ne']
@[simp] theorem hcoeff_neg (f : ChebSeries) (p : ℤ) : f.hcoeff (-p) = f.hcoeff p := by
  by_cases hp : p = 0 <;> simp [hcoeff, hp, Int.natAbs_neg]

/-- Pure-cosine trigonometric series `\tilde{f}^t(θ) = f(\cos θ)` associated with `f`. -/
def toTrigSeries (f : ChebSeries) : TrigSeries := ⟨f.a0, f.a, fun _ ↦ 0⟩

theorem toTrigSeries_def (f : ChebSeries) : f.toTrigSeries = ⟨f.a0, f.a, fun _ ↦ 0⟩ := by rfl
@[simp] theorem toTrigSeries_a0 (f : ChebSeries) : f.toTrigSeries.a0 = f.a0 := by rfl
@[simp] theorem toTrigSeries_a (f : ChebSeries) : f.toTrigSeries.a = f.a := by rfl
@[simp] theorem toTrigSeries_b (f : ChebSeries) : f.toTrigSeries.b = fun _ ↦ 0 := by rfl

@[simp] theorem fourierCoeff_toTrigSeries (f : ChebSeries) (p : ℤ) :
    f.toTrigSeries.fourierCoeff p = (f.hcoeff p : ℂ) := by
  rw [TrigSeries.fourierCoeff_def, hcoeff_def]
  rcases Int.lt_trichotomy p 0 with hp | rfl | hp
  · simp [hp.ne, not_lt.mpr hp.le]
  · simp
  · simp [hp.ne', hp, show p.toNat = p.natAbs by omega]

theorem term_toTrigSeries (f : ChebSeries) (θ : ℝ) (l : ℕ) :
    f.toTrigSeries.term θ l = f.term (Real.cos θ) l := by
  rw [TrigSeries.term_def, term_def]; split_ifs <;> simp [Polynomial.Chebyshev.T_real_cos]

theorem toTrigSeries_convergesTo {f : ChebSeries} {fn : ℝ → ℝ} (h : f.ConvergesTo fn) :
    f.toTrigSeries.ConvergesTo (fun θ ↦ fn (Real.cos θ)) := by
  rw [TrigSeries.convergesTo_iff]
  exact fun θ ↦ (h (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).congr_fun
    (f.term_toTrigSeries θ)

theorem summable_term_of_abs_summable (f : ChebSeries) (habs : Summable (fun l : ℕ ↦ |f.a l|))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : Summable (f.term x) := by
  let g : ℕ → ℝ := fun l ↦ if l = 0 then |f.a0| / 2 else |f.a l|
  have hg : Summable g :=
    (summable_nat_add_iff 1).mp <| ((summable_nat_add_iff 1).mpr habs).congr fun l ↦ by simp [g]
  refine Summable.of_norm_bounded hg fun l ↦ ?_
  rw [term_def, Real.norm_eq_abs]; split_ifs with hl0
  · simp [g, hl0, abs_div]
  · simp only [g, hl0, ite_false, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_eval_chebyshevT_le l hx)

theorem convergesTo_of_abs_summable (f : ChebSeries) (habs : Summable (fun l : ℕ ↦ |f.a l|)) :
    f.ConvergesTo (fun x ↦ ∑' l : ℕ, f.term x l) := fun _ hx ↦
  (f.summable_term_of_abs_summable habs hx).hasSum

end ChebSeries

end ChebSeriesDefs

section ChebBasisAndEvenLaurent

private lemma natAbs_le_of_abs_le {p : ℤ} {m : ℕ} (hp : |p| ≤ (m : ℤ)) : p.natAbs ≤ m := by
  rw [abs_le] at hp; rcases Int.natAbs_eq p with h | h <;> omega

private lemma exp_add_exp_neg_eq_two_mul_cos (z : ℂ) :
    Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I)) = 2 * Complex.cos z := by
  rw [Complex.exp_mul_I, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring

private lemma sum_Icc_symm_eq (m : ℕ) (g : ℤ → ℂ) : ∑ p ∈ Finset.Icc (-(m : ℤ)) m, g p =
    g 0 + ∑ l ∈ Finset.Icc 1 m, (g (l : ℤ) + g (-(l : ℤ))) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) = insert ((k + 1 : ℕ) : ℤ)
        (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, h2,
      Finset.sum_insert (by simp)]; ring

private lemma sum_Icc_one_eq_Fin (m : ℕ) (g : ℕ → ℂ) :
    ∑ l ∈ Finset.Icc 1 m, g l = ∑ p : Fin m, g (p.1 + 1) :=
  (Finset.sum_bij (fun (p : Fin m) _ ↦ p.1 + 1)
    (fun p _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun r hr ↦ ⟨⟨r - 1, by rw [Finset.mem_Icc] at hr; omega⟩,
      Finset.mem_univ _, by rw [Finset.mem_Icc] at hr; dsimp; omega⟩) (fun _ _ ↦ rfl)).symm

private lemma trigMulCoeff_neg_of_even {L : ℂ[T;T⁻¹]} {m : ℕ} (hdeg : TrigDegLE L m)
    (heL : ∀ p : ℤ, L.coeff (-p) = L.coeff p) {c : ℤ → ℂ} (hec : ∀ p : ℤ, c (-p) = c p)
    (l : ℤ) : trigMulCoeff L c (-l) = trigMulCoeff L c l := by
  rw [trigMulCoeff_eq_sum_Icc hdeg, trigMulCoeff_eq_sum_Icc hdeg]
  refine Finset.sum_bij (fun p _ ↦ -p) (fun p hp ↦ by rw [Finset.mem_Icc] at hp ⊢; omega)
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun q hq ↦ ⟨-q, by rw [Finset.mem_Icc] at hq ⊢; omega, neg_neg q⟩) fun p _ ↦ ?_
  rw [heL p, show l - -p = -(-l - p) by ring, hec (-l - p)]

private lemma chebyshevReprCoeff_C_mul (m : ℕ) (μ : ℂ) {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) (hμQ : Polynomial.C μ * Q ∈ Polynomial.degreeLE ℂ m)
    (p : Fin (m + 1)) : chebyshevReprCoeff m (Polynomial.C μ * Q) hμQ p =
      μ * chebyshevReprCoeff m Q hQ p := by
  have hsmul : Polynomial.C μ * Q = μ • Q := (Polynomial.smul_eq_C_mul (a := μ) (p := Q)).symm
  simpa [hsmul] using Polynomial.Chebyshev.chebyshevReprCoeff_smul m μ hQ (hsmul ▸ hμQ) p

/-- The `l`-th Chebyshev basis coordinate of `P ∈ Polynomial.degreeLE ℂ d`, extended by `0`. -/
noncomputable def chebPolyCoeff (d : ℕ) (P : ℂ[X]) (hP : P ∈ Polynomial.degreeLE ℂ d)
    (l : ℕ) : ℂ :=
  if hl : l ≤ d then chebyshevReprCoeff d P hP ⟨l, Nat.lt_succ_of_le hl⟩ else 0

theorem chebPolyCoeff_def (d : ℕ) (P : ℂ[X]) (hP : P ∈ Polynomial.degreeLE ℂ d) (l : ℕ) :
    chebPolyCoeff d P hP l =
      if hl : l ≤ d then chebyshevReprCoeff d P hP ⟨l, Nat.lt_succ_of_le hl⟩ else 0 := by rfl
@[simp] theorem chebPolyCoeff_of_le (d : ℕ) (P : ℂ[X]) (hP : P ∈ Polynomial.degreeLE ℂ d)
    {l : ℕ} (hl : l ≤ d) : chebPolyCoeff d P hP l =
      chebyshevReprCoeff d P hP ⟨l, Nat.lt_succ_of_le hl⟩ := by simp [chebPolyCoeff, hl]
@[simp] theorem chebPolyCoeff_of_lt (d : ℕ) (P : ℂ[X]) (hP : P ∈ Polynomial.degreeLE ℂ d)
    {l : ℕ} (hl : d < l) : chebPolyCoeff d P hP l = 0 := by simp [chebPolyCoeff, not_le.mpr hl]
@[simp] theorem chebPolyCoeff_zero (d : ℕ) (h0 : (0 : ℂ[X]) ∈ Polynomial.degreeLE ℂ d) (l : ℕ) :
    chebPolyCoeff d (0 : ℂ[X]) h0 l = 0 := by by_cases hl : l ≤ d <;> simp [chebPolyCoeff, hl]
@[simp] theorem chebPolyCoeff_add (d : ℕ) {P Q : ℂ[X]} (hP : P ∈ Polynomial.degreeLE ℂ d)
    (hQ : Q ∈ Polynomial.degreeLE ℂ d) (hPQ : P + Q ∈ Polynomial.degreeLE ℂ d) (l : ℕ) :
    chebPolyCoeff d (P + Q) hPQ l = chebPolyCoeff d P hP l + chebPolyCoeff d Q hQ l := by
  by_cases hl : l ≤ d <;>
    simp [chebPolyCoeff, hl, Polynomial.Chebyshev.chebyshevReprCoeff_add d hP hQ hPQ]
@[simp] theorem chebPolyCoeff_C_mul (d : ℕ) (μ : ℂ) {P : ℂ[X]}
    (hP : P ∈ Polynomial.degreeLE ℂ d) (hμP : Polynomial.C μ * P ∈ Polynomial.degreeLE ℂ d)
    (l : ℕ) : chebPolyCoeff d (Polynomial.C μ * P) hμP l = μ * chebPolyCoeff d P hP l := by
  by_cases hl : l ≤ d <;> simp [chebPolyCoeff, hl, chebyshevReprCoeff_C_mul d μ hP hμP]

/-- Formal Chebyshev coefficient of `T_l` in the product `Q * f`. -/
noncomputable def chebMulCoeff (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) : ℂ :=
  let u := chebyshevReprCoeff m Q hQ
  if l = 0 then ∑ p : Fin (m + 1), u p * (f.hcoeff (p.1 : ℤ) : ℂ)
  else 2 * (f.hcoeff (l : ℤ) : ℂ) * u 0 + ∑ p : Fin m, u p.succ *
    ((f.hcoeff ((l : ℤ) - (p.1 + 1 : ℤ)) : ℂ) + (f.hcoeff ((l : ℤ) + (p.1 + 1 : ℤ)) : ℂ))

theorem chebMulCoeff_def (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) : chebMulCoeff m Q hQ f l =
      let u := chebyshevReprCoeff m Q hQ
      if l = 0 then ∑ p : Fin (m + 1), u p * (f.hcoeff (p.1 : ℤ) : ℂ)
      else 2 * (f.hcoeff (l : ℤ) : ℂ) * u 0 + ∑ p : Fin m, u p.succ *
        ((f.hcoeff ((l : ℤ) - (p.1 + 1 : ℤ)) : ℂ) +
          (f.hcoeff ((l : ℤ) + (p.1 + 1 : ℤ)) : ℂ)) := by rfl

theorem chebMulCoeff_pos (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) {l : ℕ} (hl : 0 < l) : chebMulCoeff m Q hQ f l = ∑ p : Fin (m + 1),
      chebyshevReprCoeff m Q hQ p *
        ((f.hcoeff ((l : ℤ) - (p.1 : ℤ)) : ℂ) + (f.hcoeff ((l : ℤ) + (p.1 : ℤ)) : ℂ)) := by
  simp only [chebMulCoeff_def, hl.ne', ↓reduceIte, Fin.sum_univ_succ, Fin.val_zero,
    Int.ofNat_zero, sub_zero, add_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring

@[simp] theorem chebMulCoeff_zero (m : ℕ) (h0 : (0 : ℂ[X]) ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) : chebMulCoeff m (0 : ℂ[X]) h0 f l = 0 := by
  by_cases hl : l = 0 <;> simp [chebMulCoeff_def, hl]

@[simp] theorem chebMulCoeff_add (m : ℕ) {P Q : ℂ[X]} (hP : P ∈ Polynomial.degreeLE ℂ m)
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) (hPQ : P + Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) :
    chebMulCoeff m (P + Q) hPQ f l = chebMulCoeff m P hP f l + chebMulCoeff m Q hQ f l := by
  by_cases hl : l = 0 <;> simp only [chebMulCoeff_def, hl, ↓reduceIte,
    Polynomial.Chebyshev.chebyshevReprCoeff_add m hP hQ hPQ, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem chebMulCoeff_C_mul (m : ℕ) (μ : ℂ) {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) (hμQ : Polynomial.C μ * Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) :
    chebMulCoeff m (Polynomial.C μ * Q) hμQ f l = μ * chebMulCoeff m Q hQ f l := by
  have hc := chebyshevReprCoeff_C_mul m μ hQ hμQ
  by_cases hl : l = 0 <;> simp only [chebMulCoeff_def, hl, ↓reduceIte, mul_add, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [hc p, mul_assoc]
  · rw [hc 0]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [hc p.succ]; ring

/-- Even Laurent polynomial `ℂ[T;T⁻¹]` associated with `Q ∈ Polynomial.degreeLE ℂ m`. -/
noncomputable def chebToEvenLaurent (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m) :
    ℂ[T;T⁻¹] :=
  laurentOfFun m fun p ↦ if p = 0 then chebyshevReprCoeff m Q hQ 0
    else if hp : p.natAbs ≤ m then chebyshevReprCoeff m Q hQ ⟨p.natAbs, Nat.lt_succ_of_le hp⟩ / 2
    else 0

theorem chebToEvenLaurent_def (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m) :
    chebToEvenLaurent m Q hQ = laurentOfFun m fun p ↦
      if p = 0 then chebyshevReprCoeff m Q hQ 0
      else if hp : p.natAbs ≤ m then chebyshevReprCoeff m Q hQ ⟨p.natAbs, Nat.lt_succ_of_le hp⟩ / 2
      else 0 := by rfl

/-- Chebyshev polynomial `ℂ[X]` extracted from the even part of `L : ℂ[T;T⁻¹]` up to `m`. -/
noncomputable def evenLaurentToCheb (m : ℕ) (L : ℂ[T;T⁻¹]) : ℂ[X] :=
  ∑ p : Fin (m + 1), Polynomial.C (if p.1 = 0 then L.coeff 0 else 2 * L.coeff (p.1 : ℤ)) *
    Polynomial.Chebyshev.T ℂ (p.1 : ℤ)

theorem evenLaurentToCheb_def (m : ℕ) (L : ℂ[T;T⁻¹]) : evenLaurentToCheb m L = ∑ p : Fin (m + 1),
    Polynomial.C (if p.1 = 0 then L.coeff 0 else 2 * L.coeff (p.1 : ℤ)) *
      Polynomial.Chebyshev.T ℂ (p.1 : ℤ) := by rfl

theorem trigDegLE_chebToEvenLaurent (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m) :
    TrigDegLE (chebToEvenLaurent m Q hQ) m := trigDegLE_laurentOfFun m _

@[simp] theorem coeff_chebToEvenLaurent_zero (m : ℕ) (Q : ℂ[X])
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) :
    (chebToEvenLaurent m Q hQ).coeff 0 = chebyshevReprCoeff m Q hQ 0 := by
  rw [chebToEvenLaurent_def, coeff_laurentOfFun m _ (by simp)]; simp

@[simp] theorem coeff_chebToEvenLaurent_neg (m : ℕ) (Q : ℂ[X])
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) (p : ℤ) :
    (chebToEvenLaurent m Q hQ).coeff (-p) = (chebToEvenLaurent m Q hQ).coeff p := by
  by_cases hp : |p| ≤ (m : ℤ)
  · rw [chebToEvenLaurent_def, coeff_laurentOfFun m _ (by simpa [abs_neg] using hp),
      coeff_laurentOfFun m _ hp]
    by_cases hp0 : p = 0 <;> simp [hp0, Int.natAbs_neg]
  · have hlt : (m : ℤ) < |p| := not_le.mp hp
    rw [(trigDegLE_iff _ _).mp (trigDegLE_chebToEvenLaurent m Q hQ) (-p) (by simpa [abs_neg]),
      (trigDegLE_iff _ _).mp (trigDegLE_chebToEvenLaurent m Q hQ) p hlt]

theorem coeff_chebToEvenLaurent_of_ne_zero (m : ℕ) (Q : ℂ[X])
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) {p : ℤ} (hp0 : p ≠ 0) (hp : p.natAbs ≤ m) :
    (chebToEvenLaurent m Q hQ).coeff p =
      chebyshevReprCoeff m Q hQ ⟨p.natAbs, Nat.lt_succ_of_le hp⟩ / 2 := by
  have hle : |p| ≤ (m : ℤ) := by rw [abs_le]; rcases Int.natAbs_eq p with h | h <;> omega
  rw [chebToEvenLaurent_def, coeff_laurentOfFun m _ hle]; simp [hp0, hp]

private lemma coeff_chebToEvenLaurent_succ (m : ℕ) (Q : ℂ[X])
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) (p : Fin m) :
    (chebToEvenLaurent m Q hQ).coeff ((p.1 + 1 : ℕ) : ℤ) =
      chebyshevReprCoeff m Q hQ p.succ / 2 := by
  have hnat : ((p.1 + 1 : ℕ) : ℤ).natAbs = p.1 + 1 := Int.natAbs_natCast _
  have hle : ((p.1 + 1 : ℕ) : ℤ).natAbs ≤ m := hnat ▸ p.2
  have hfin : (⟨((p.1 + 1 : ℕ) : ℤ).natAbs, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)) =
      p.succ := Fin.ext (by dsimp only; rw [hnat]; rfl)
  rw [coeff_chebToEvenLaurent_of_ne_zero m Q hQ (by positivity) hle, hfin]

theorem evenLaurentToCheb_mem_degreeLE (m : ℕ) (L : ℂ[T;T⁻¹]) :
    evenLaurentToCheb m L ∈ Polynomial.degreeLE ℂ m := Submodule.sum_mem _ fun p _ ↦ by
  rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _
    (Polynomial.Chebyshev.T_mem_degreeLE (Nat.lt_succ_iff.mp p.2))

@[simp] theorem evenLaurentToCheb_chebToEvenLaurent (m : ℕ) (Q : ℂ[X])
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) : evenLaurentToCheb m (chebToEvenLaurent m Q hQ) = Q := by
  rw [evenLaurentToCheb_def]
  conv_rhs => rw [Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hQ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 2
  by_cases hp0 : p.1 = 0
  · have hpz : p = 0 := Fin.ext hp0; simp [hpz]
  · have hle : (p.1 : ℤ).natAbs ≤ m := by simpa using Nat.lt_succ_iff.mp p.2
    simp only [hp0, ↓reduceIte]
    rw [coeff_chebToEvenLaurent_of_ne_zero m Q hQ (by omega) hle,
      show (⟨(p.1 : ℤ).natAbs, Nat.lt_succ_of_le hle⟩ : Fin (m + 1)) = p from Fin.ext (by simp)]
    ring

theorem chebToEvenLaurent_evenLaurentToCheb (m : ℕ) {L : ℂ[T;T⁻¹]} (hdeg : TrigDegLE L m)
    (heven : ∀ p : ℤ, L.coeff (-p) = L.coeff p) :
    chebToEvenLaurent m (evenLaurentToCheb m L) (evenLaurentToCheb_mem_degreeLE m L) = L := by
  refine eq_of_trigDegLE_of_coeff_eq (trigDegLE_chebToEvenLaurent m _ _) hdeg fun p hp ↦ ?_
  have hc := Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum
    (evenLaurentToCheb_mem_degreeLE m L)
    (fun q : Fin (m + 1) ↦ if q.1 = 0 then L.coeff 0 else 2 * L.coeff (q.1 : ℤ)) rfl
  by_cases hp0 : p = 0
  · subst hp0; rw [coeff_chebToEvenLaurent_zero, hc 0]; simp
  · have hnat := natAbs_le_of_abs_le hp
    rw [coeff_chebToEvenLaurent_of_ne_zero m _ _ hp0 hnat, hc ⟨p.natAbs, Nat.lt_succ_of_le hnat⟩]
    simp only [Int.natAbs_ne_zero.mpr hp0, ↓reduceIte, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
    rcases Int.natAbs_eq p with h | h <;> [rw [← h]; conv_rhs => rw [h, heven (p.natAbs : ℤ)]]

theorem chebPolyCoeff_evenLaurentToCheb (m : ℕ) (L : ℂ[T;T⁻¹]) (l : ℕ) :
    chebPolyCoeff m (evenLaurentToCheb m L) (evenLaurentToCheb_mem_degreeLE m L) l =
      if l = 0 then L.coeff 0 else if l ≤ m then 2 * L.coeff (l : ℤ) else 0 := by
  by_cases hl : l ≤ m
  · have hc := Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum
      (evenLaurentToCheb_mem_degreeLE m L)
      (fun q : Fin (m + 1) ↦ if q.1 = 0 then L.coeff 0 else 2 * L.coeff (q.1 : ℤ)) rfl
      ⟨l, Nat.lt_succ_of_le hl⟩
    rw [chebPolyCoeff_of_le m _ _ hl, hc]; by_cases hl0 : l = 0 <;> simp [hl0, hl]
  · rw [chebPolyCoeff_of_lt m _ _ (not_le.mp hl)]; simp [show l ≠ 0 by omega, hl]

@[simp] theorem chebToEvenLaurent_C_mul (m : ℕ) (μ : ℂ) {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) (hμQ : Polynomial.C μ * Q ∈ Polynomial.degreeLE ℂ m) :
    chebToEvenLaurent m (Polynomial.C μ * Q) hμQ =
      LaurentPolynomial.C μ * chebToEvenLaurent m Q hQ := by
  refine eq_of_trigDegLE_of_coeff_eq (trigDegLE_chebToEvenLaurent m _ _)
    (trigDegLE_C_mul μ (trigDegLE_chebToEvenLaurent m Q hQ)) fun p hp ↦ ?_
  have hc := chebyshevReprCoeff_C_mul m μ hQ hμQ; rw [LaurentPolynomial.coeff_C_mul]
  by_cases hp0 : p = 0
  · subst hp0; rw [coeff_chebToEvenLaurent_zero, coeff_chebToEvenLaurent_zero, hc 0]
  · have hnat := natAbs_le_of_abs_le hp
    rw [coeff_chebToEvenLaurent_of_ne_zero m _ _ hp0 hnat,
      coeff_chebToEvenLaurent_of_ne_zero m _ _ hp0 hnat, hc ⟨p.natAbs, Nat.lt_succ_of_le hnat⟩]
    ring

@[simp] theorem evenLaurentToCheb_C_mul (m : ℕ) (μ : ℂ) (L : ℂ[T;T⁻¹]) :
    evenLaurentToCheb m (LaurentPolynomial.C μ * L) = Polynomial.C μ * evenLaurentToCheb m L := by
  rw [evenLaurentToCheb_def, evenLaurentToCheb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← mul_assoc, ← map_mul]; congr 2
  by_cases hp0 : p.1 = 0 <;> simp [hp0, LaurentPolynomial.coeff_C_mul, mul_left_comm]

/-- Trigonometric evaluation of `chebToEvenLaurent m Q hQ` equals `Q.eval (Real.cos θ)`. -/
theorem evalTrig_chebToEvenLaurent (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m)
    (θ : ℝ) : evalTrig (chebToEvenLaurent m Q hQ) θ = Q.eval (Real.cos θ : ℂ) := by
  rw [evalTrig_eq_sum_Icc (trigDegLE_chebToEvenLaurent m Q hQ), sum_Icc_symm_eq,
    coeff_chebToEvenLaurent_zero]
  have hQeq := congrArg (Polynomial.evalRingHom (Real.cos θ : ℂ))
    (Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hQ)
  rw [map_sum, Fin.sum_univ_succ] at hQeq
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Fin.val_zero,
    Int.ofNat_zero, Polynomial.Chebyshev.T_zero, mul_one, Fin.val_succ, Int.cast_zero, zero_mul,
    Complex.exp_zero] at hQeq ⊢
  rw [hQeq, sum_Icc_one_eq_Fin]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcos : (Polynomial.Chebyshev.T ℂ ((p.1 : ℤ) + 1)).eval (Real.cos θ : ℂ) =
      Complex.cos (((p.1 : ℤ) + 1 : ℂ) * (θ : ℂ)) := by
    rw [Complex.ofReal_cos]; simp [Polynomial.Chebyshev.T_complex_cos (θ : ℂ) ((p.1 : ℤ) + 1)]
  rw [coeff_chebToEvenLaurent_neg, coeff_chebToEvenLaurent_succ,
    show ((p.1 + 1 : ℕ) : ℤ) = (p.1 : ℤ) + 1 by push_cast; rfl, hcos,
    show (((p.1 : ℤ) + 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
      (((p.1 : ℤ) + 1 : ℂ) * (θ : ℂ)) * Complex.I by push_cast; ring,
    show (-((p.1 : ℤ) + 1) : ℤ) * (θ : ℂ) * Complex.I =
      -(((p.1 : ℤ) + 1 : ℂ) * (θ : ℂ)) * Complex.I by push_cast; ring,
    ← mul_add, neg_mul, exp_add_exp_neg_eq_two_mul_cos]
  ring

/-- Exact correspondence between `chebMulCoeff` and `trigMulCoeff` via `chebToEvenLaurent`. -/
theorem chebMulCoeff_eq_trigMulCoeff (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) : chebMulCoeff m Q hQ f l =
      if l = 0 then trigMulCoeff (chebToEvenLaurent m Q hQ) f.toTrigSeries.fourierCoeff 0
      else 2 * trigMulCoeff (chebToEvenLaurent m Q hQ) f.toTrigSeries.fourierCoeff (l : ℤ) := by
  have hL : trigMulCoeff (chebToEvenLaurent m Q hQ) f.toTrigSeries.fourierCoeff (l : ℤ) =
      chebyshevReprCoeff m Q hQ 0 * (f.hcoeff (l : ℤ) : ℂ) +
        ∑ p : Fin m, (chebyshevReprCoeff m Q hQ p.succ / 2) *
          ((f.hcoeff ((l : ℤ) - (p.1 + 1 : ℤ)) : ℂ) +
            (f.hcoeff ((l : ℤ) + (p.1 + 1 : ℤ)) : ℂ)) := by
    rw [trigMulCoeff_eq_sum_Icc (trigDegLE_chebToEvenLaurent m Q hQ), sum_Icc_symm_eq,
      coeff_chebToEvenLaurent_zero, f.fourierCoeff_toTrigSeries, sub_zero, sum_Icc_one_eq_Fin]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_chebToEvenLaurent_neg, coeff_chebToEvenLaurent_succ,
      show ((p.1 + 1 : ℕ) : ℤ) = (p.1 : ℤ) + 1 by push_cast; rfl,
      f.fourierCoeff_toTrigSeries, f.fourierCoeff_toTrigSeries, sub_neg_eq_add]; ring
  by_cases hl : l = 0
  · subst hl; simp only [chebMulCoeff_def, ↓reduceIte, Nat.cast_zero, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hL ⊢
    rw [hL]; congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
      rw [show (0 : ℤ) - (p.1 + 1 : ℤ) = -((p.1 : ℤ) + 1) by ring, f.hcoeff_neg, zero_add]; ring
  · simp only [hl, ↓reduceIte, hL, chebMulCoeff_def, mul_add, Finset.mul_sum]; congr 1
    · ring
    · exact Finset.sum_congr rfl fun p _ ↦ by ring

private lemma trigDegLE_mul {P Q : ℂ[T;T⁻¹]} {m d : ℕ}
    (hP : TrigDegLE P m) (hQ : TrigDegLE Q d) : TrigDegLE (P * Q) (m + d) := by
  rw [trigDegLE_iff]; intro l hl; rw [← trigMulCoeff_laurent, trigMulCoeff_eq_sum_Icc hP]
  refine Finset.sum_eq_zero fun p hp ↦ ?_; have := Finset.mem_Icc.mp hp
  have hlt : (d : ℤ) < |l - p| := by
    rcases lt_abs.mp hl with h | h <;> rw [lt_abs] <;> [left; right] <;> omega
  rw [(trigDegLE_iff _ _).mp hQ (l - p) hlt, mul_zero]

private lemma poly_eq_of_eval_Icc {A B : ℂ[X]}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, A.eval (x : ℂ) = B.eval (x : ℂ)) : A = B :=
  Polynomial.eq_of_infinite_eval_eq A B (((Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image
    fun _ _ _ _ heq ↦ Complex.ofReal_injective heq).mono
    fun _ hmem ↦ by rcases hmem with ⟨x, hx, rfl⟩; exact h x hx)

/-- Polynomial multiplication agreement: when `f` has degree `≤ d`, `chebMulCoeff m Q hQ f l`
matches the Chebyshev coordinates of `Q * fPoly`. -/
theorem chebMulCoeff_poly (m d : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (hf : ∀ l : ℕ, d < l → f.a l = 0) :
    let fPoly : ℂ[X] := ∑ l : Fin (d + 1),
      Polynomial.C (if l.1 = 0 then (f.a0 / 2 : ℂ) else (f.a l.1 : ℂ)) *
        Polynomial.Chebyshev.T ℂ (l.1 : ℤ)
    ∃ hProd : Q * fPoly ∈ Polynomial.degreeLE ℂ (m + d),
      ∀ l : ℕ, chebMulCoeff m Q hQ f l = chebPolyCoeff (m + d) (Q * fPoly) hProd l := by
  intro fPoly
  have hfPoly : fPoly ∈ Polynomial.degreeLE ℂ d := Submodule.sum_mem _ fun l _ ↦ by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Polynomial.Chebyshev.T_mem_degreeLE (Nat.lt_succ_iff.mp l.2))
  have hProd : Q * fPoly ∈ Polynomial.degreeLE ℂ (m + d) := Polynomial.mem_degreeLE.mpr <|
    (Polynomial.degree_mul_le Q fPoly).trans
      (add_le_add (Polynomial.mem_degreeLE.mp hQ) (Polynomial.mem_degreeLE.mp hfPoly))
  refine ⟨hProd, fun l ↦ ?_⟩
  let LQ := chebToEvenLaurent m Q hQ; let Lf := chebToEvenLaurent d fPoly hfPoly
  have hLf : ∀ p : ℤ, Lf.coeff p = f.toTrigSeries.fourierCoeff p := fun p ↦ by
    have hc := Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum hfPoly
      (fun q : Fin (d + 1) ↦ if q.1 = 0 then (f.a0 / 2 : ℂ) else (f.a q.1 : ℂ)) rfl
    rw [f.fourierCoeff_toTrigSeries]
    by_cases hp : |p| ≤ (d : ℤ)
    · by_cases hp0 : p = 0
      · subst hp0; simp [Lf, hc 0]
      · rw [coeff_chebToEvenLaurent_of_ne_zero d fPoly hfPoly hp0 (natAbs_le_of_abs_le hp), hc,
          ChebSeries.hcoeff_def]; simp [hp0, (Int.natAbs_pos.mpr hp0).ne']
    · have hlt : (d : ℤ) < |p| := not_le.mp hp
      have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlt; omega
      have hgt : d < p.natAbs := by rw [lt_abs] at hlt; rcases Int.natAbs_eq p with h | h <;> omega
      rw [(trigDegLE_iff _ _).mp (trigDegLE_chebToEvenLaurent d fPoly hfPoly) p hlt,
        ChebSeries.hcoeff_def]; simp [hp0, hf p.natAbs hgt]
  have hProd_eq : Q * fPoly = evenLaurentToCheb (m + d) (LQ * Lf) := poly_eq_of_eval_Icc fun x hx ↦
    by
    let θ := Real.arccos x; have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hdeg := trigDegLE_mul (trigDegLE_chebToEvenLaurent m Q hQ)
      (trigDegLE_chebToEvenLaurent d fPoly hfPoly)
    have hev : ∀ p : ℤ, (LQ * Lf).coeff (-p) = (LQ * Lf).coeff p := fun p ↦ by
      rw [← trigMulCoeff_laurent, ← trigMulCoeff_laurent]
      exact trigMulCoeff_neg_of_even (trigDegLE_chebToEvenLaurent m Q hQ)
        (coeff_chebToEvenLaurent_neg m Q hQ) (coeff_chebToEvenLaurent_neg d fPoly hfPoly) p
    calc (Q * fPoly).eval (x : ℂ) = evalTrig (LQ * Lf) θ := by
          rw [← hcos, Polynomial.eval_mul, ← evalTrig_chebToEvenLaurent,
            ← evalTrig_chebToEvenLaurent, evalTrig_mul]
      _ = (evenLaurentToCheb (m + d) (LQ * Lf)).eval (x : ℂ) := by
          rw [← hcos, ← evalTrig_chebToEvenLaurent (m + d) _ (evenLaurentToCheb_mem_degreeLE _ _),
            chebToEvenLaurent_evenLaurentToCheb (m + d) hdeg hev]
  have hmul : trigMulCoeff LQ f.toTrigSeries.fourierCoeff (l : ℤ) = (LQ * Lf).coeff (l : ℤ) := by
    rw [← trigMulCoeff_laurent, trigMulCoeff_def, trigMulCoeff_def]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hLf]
  rw [show chebPolyCoeff (m + d) (Q * fPoly) hProd l = chebPolyCoeff (m + d)
      (evenLaurentToCheb (m + d) (LQ * Lf)) (evenLaurentToCheb_mem_degreeLE _ _) l by congr 1,
    chebPolyCoeff_evenLaurentToCheb, chebMulCoeff_eq_trigMulCoeff]
  by_cases hl0 : l = 0
  · subst hl0; simpa using hmul
  · by_cases hle : l ≤ m + d
    · simp only [hl0, ↓reduceIte, hle]; exact congrArg (2 * ·) hmul
    · have hz := (trigDegLE_iff _ _).mp (trigDegLE_mul (trigDegLE_chebToEvenLaurent m Q hQ)
        (trigDegLE_chebToEvenLaurent d fPoly hfPoly)) (l : ℤ)
        (by rw [abs_of_nonneg (by positivity)]; omega)
      simp only [hl0, ↓reduceIte, hle]; rw [hmul, hz, mul_zero]

/-- Analytic `HasSum` agreement on `[-1, 1]` for convergent Chebyshev series with
`Summable |a_l|`. -/
theorem hasSum_chebMulCoeff (m : ℕ) (Q : ℂ[X]) (hQ : Q ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) {fn : ℝ → ℝ} (hconv : f.ConvergesTo fn)
    (habs : Summable (fun l : ℕ ↦ |f.a l|)) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun l : ℕ ↦ chebMulCoeff m Q hQ f l *
        (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ))
      (Q.eval (x : ℂ) * (fn x : ℂ)) := by
  let θ := Real.arccos x; have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  let g : ℤ → ℂ := fun l ↦ trigMulCoeff (chebToEvenLaurent m Q hQ) f.toTrigSeries.fourierCoeff l *
    Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I)
  have htrig : HasSum g (Q.eval (x : ℂ) * (fn x : ℂ)) := by
    have h := hasSum_trigMulCoeff_of_convergesTo (chebToEvenLaurent m Q hQ) f.toTrigSeries
      (f.toTrigSeries_convergesTo hconv) (by simpa using habs) θ
    rwa [evalTrig_chebToEvenLaurent, hcos] at h
  have heven : ∀ l : ℕ,
      trigMulCoeff (chebToEvenLaurent m Q hQ) f.toTrigSeries.fourierCoeff (-((l : ℕ) : ℤ)) =
        trigMulCoeff (chebToEvenLaurent m Q hQ) f.toTrigSeries.fourierCoeff (l : ℤ) := fun l ↦
    trigMulCoeff_neg_of_even (trigDegLE_chebToEvenLaurent m Q hQ)
      (coeff_chebToEvenLaurent_neg m Q hQ) (fun p ↦ by simp [f.fourierCoeff_toTrigSeries]) (l : ℤ)
  have hterm : ∀ l : ℕ, g ((l + 1 : ℕ) : ℤ) + g (-((l + 1 : ℕ) : ℤ)) =
      chebMulCoeff m Q hQ f (l + 1) *
        (Polynomial.Chebyshev.T ℂ ((l + 1 : ℕ) : ℤ)).eval (x : ℂ) := fun l ↦ by
    have hcos_eq : (Polynomial.Chebyshev.T ℂ ((l + 1 : ℕ) : ℤ)).eval (x : ℂ) =
        Complex.cos (((l + 1 : ℕ) : ℂ) * (θ : ℂ)) := by
      rw [← hcos, Complex.ofReal_cos]; simp [Polynomial.Chebyshev.T_complex_cos (θ : ℂ)]
    dsimp only [g]; rw [heven (l + 1), chebMulCoeff_eq_trigMulCoeff]
    simp only [Nat.succ_ne_zero, ↓reduceIte, hcos_eq, Int.cast_neg, Int.cast_natCast]
    rw [show (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
        (((l + 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I from rfl,
      show -((l + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I =
        -(((l + 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I by ring,
      ← mul_add, neg_mul, exp_add_exp_neg_eq_two_mul_cos]; ring
  have ⟨hp, hn⟩ := summable_int_iff_summable_nat_and_neg.mp htrig.summable
  have hsumm : Summable (fun l : ℕ ↦ chebMulCoeff m Q hQ f l *
      (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ)) :=
    (summable_nat_add_iff 1).mp <| ((summable_nat_add_iff 1).mpr (hp.add hn)).congr hterm
  have hIcc_tend : Filter.Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N)
      Filter.atTop Filter.atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs,
    fun N hN a ha ↦ Finset.mem_Icc.mpr (by have := Finset.le_sup (f := Int.natAbs) ha; omega)⟩
  have heq : ∀ N : ℕ, (∑ l ∈ Finset.range (N + 1), chebMulCoeff m Q hQ f l *
      (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ)) =
      ∑ l ∈ Finset.Icc (-(N : ℤ)) N, g l := fun N ↦ by
    rw [sum_Icc_symm_eq, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N),
      show Finset.Ico 1 (N + 1) = Finset.Icc 1 N from rfl,
      show chebMulCoeff m Q hQ f 0 * (Polynomial.Chebyshev.T ℂ ((0 : ℕ) : ℤ)).eval (x : ℂ) =
        g 0 by simp [g, chebMulCoeff_eq_trigMulCoeff]]
    congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl; obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    exact (hterm k).symm
  have ht1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr hsumm.hasSum.tendsto_sum_nat
  exact (tendsto_nhds_unique (ht1.congr heq) (htrig.comp hIcc_tend)) ▸ hsumm.hasSum

end ChebBasisAndEvenLaurent

section ChebHermitePadeProblem

/-- Problem `A^{ch}` (Eq. (34)): `Q ≠ 0`, `deg Q ≤ m`, `deg (P j) ≤ n_j`, and
`(Q * f_j - P_j)` vanishes in Chebyshev coordinates `0 ≤ l ≤ n + m`. -/
def IsChebHermitePadeApprox {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[X]) (Q : ℂ[X]) : Prop :=
  Q ≠ 0 ∧ ∃ (hQ : Q ∈ Polynomial.degreeLE ℂ (multiIndexOrder mVec))
      (hP : ∀ j : Fin k, P j ∈ Polynomial.degreeLE ℂ (hermiteNumDeg n mVec j)),
      ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
        chebMulCoeff (multiIndexOrder mVec) Q hQ (f j) l -
          chebPolyCoeff (hermiteNumDeg n mVec j) (P j) (hP j) l = 0

theorem isChebHermitePadeApprox_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[X]) (Q : ℂ[X]) : IsChebHermitePadeApprox f n mVec P Q =
      (Q ≠ 0 ∧ ∃ (hQ : Q ∈ Polynomial.degreeLE ℂ (multiIndexOrder mVec))
        (hP : ∀ j : Fin k, P j ∈ Polynomial.degreeLE ℂ (hermiteNumDeg n mVec j)),
        ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
          chebMulCoeff (multiIndexOrder mVec) Q hQ (f j) l -
            chebPolyCoeff (hermiteNumDeg n mVec j) (P j) (hP j) l = 0) := by rfl

@[simp] theorem isChebHermitePadeApprox_iff {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (P : Fin k → ℂ[X]) (Q : ℂ[X]) : IsChebHermitePadeApprox f n mVec P Q ↔
      Q ≠ 0 ∧ ∃ (hQ : Q ∈ Polynomial.degreeLE ℂ (multiIndexOrder mVec))
        (hP : ∀ j : Fin k, P j ∈ Polynomial.degreeLE ℂ (hermiteNumDeg n mVec j)),
        ∀ j : Fin k, ∀ l ≤ n + multiIndexOrder mVec,
          chebMulCoeff (multiIndexOrder mVec) Q hQ (f j) l -
            chebPolyCoeff (hermiteNumDeg n mVec j) (P j) (hP j) l = 0 := by rfl

theorem IsChebHermitePadeApprox.smul {k : ℕ} {f : Fin k → ChebSeries} {n : ℕ} {mVec : Fin k → ℕ}
    {P : Fin k → ℂ[X]} {Q : ℂ[X]} (h : IsChebHermitePadeApprox f n mVec P Q)
    {μ : ℂ} (hμ : μ ≠ 0) :
    IsChebHermitePadeApprox f n mVec (fun j ↦ Polynomial.C μ * P j) (Polynomial.C μ * Q) := by
  rcases h with ⟨hQ0, hQ, hP, hvan⟩
  have hμQ : Polynomial.C μ * Q ∈ Polynomial.degreeLE ℂ (multiIndexOrder mVec) := by
    rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ hQ
  have hμP : ∀ j, Polynomial.C μ * P j ∈ Polynomial.degreeLE ℂ (hermiteNumDeg n mVec j) :=
    fun j ↦ by rw [← Polynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ (hP j)
  refine ⟨mul_ne_zero (Polynomial.C_ne_zero.mpr hμ) hQ0, hμQ, hμP, fun j l hl ↦ ?_⟩
  rw [chebMulCoeff_C_mul _ μ hQ hμQ, chebPolyCoeff_C_mul _ μ (hP j) (hμP j), ← mul_sub,
    hvan j l hl, mul_zero]

/-- Uniqueness up to a nonzero scalar factor (Definition 10) for Problem `A^{ch}`. -/
def HasUniqueChebHermitePade {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) : Prop :=
  ∃ (Q : ℂ[X]) (P : Fin k → ℂ[X]), IsChebHermitePadeApprox f n mVec P Q ∧
    ∀ (Q' : ℂ[X]) (P' : Fin k → ℂ[X]), IsChebHermitePadeApprox f n mVec P' Q' →
      ∃ μ : ℂ, μ ≠ 0 ∧ Q' = Polynomial.C μ * Q ∧ ∀ j : Fin k, P' j = Polynomial.C μ * P j

theorem hasUniqueChebHermitePade_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    HasUniqueChebHermitePade f n mVec =
      (∃ (Q : ℂ[X]) (P : Fin k → ℂ[X]), IsChebHermitePadeApprox f n mVec P Q ∧
        ∀ (Q' : ℂ[X]) (P' : Fin k → ℂ[X]), IsChebHermitePadeApprox f n mVec P' Q' →
          ∃ μ : ℂ, μ ≠ 0 ∧ Q' = Polynomial.C μ * Q ∧
            ∀ j : Fin k, P' j = Polynomial.C μ * P j) := by rfl

@[simp] theorem hasUniqueChebHermitePade_iff {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) : HasUniqueChebHermitePade f n mVec ↔
      ∃ (Q : ℂ[X]) (P : Fin k → ℂ[X]), IsChebHermitePadeApprox f n mVec P Q ∧
        ∀ (Q' : ℂ[X]) (P' : Fin k → ℂ[X]), IsChebHermitePadeApprox f n mVec P' Q' →
          ∃ μ : ℂ, μ ≠ 0 ∧ Q' = Polynomial.C μ * Q ∧
            ∀ j : Fin k, P' j = Polynomial.C μ * P j := by rfl

/-- Linear Hermite–Chebyshev rational approximant `π^{ch}_j(x) = P_j(x) / Q(x)`. -/
noncomputable def chebHermitePadeRatio {k : ℕ} (P : Fin k → ℂ[X]) (Q : ℂ[X])
    (j : Fin k) (x : ℂ) : ℂ := (P j).eval x / Q.eval x

theorem chebHermitePadeRatio_def {k : ℕ} (P : Fin k → ℂ[X]) (Q : ℂ[X]) (j : Fin k) (x : ℂ) :
    chebHermitePadeRatio P Q j x = (P j).eval x / Q.eval x := by rfl

theorem chebHermitePadeRatio_smul {k : ℕ} (P : Fin k → ℂ[X]) (Q : ℂ[X])
    {μ : ℂ} (hμ : μ ≠ 0) (j : Fin k) (x : ℂ) :
    chebHermitePadeRatio (fun i ↦ Polynomial.C μ * P i) (Polynomial.C μ * Q) j x =
      chebHermitePadeRatio P Q j x := by simp [chebHermitePadeRatio, mul_div_mul_left _ _ hμ]

theorem chebHermitePadeRatio_unique {k : ℕ} {f : Fin k → ChebSeries} {n : ℕ} {mVec : Fin k → ℕ}
    (huniq : HasUniqueChebHermitePade f n mVec) {P₁ P₂ : Fin k → ℂ[X]} {Q₁ Q₂ : ℂ[X]}
    (h₁ : IsChebHermitePadeApprox f n mVec P₁ Q₁)
    (h₂ : IsChebHermitePadeApprox f n mVec P₂ Q₂) (j : Fin k) (x : ℂ) :
    chebHermitePadeRatio P₁ Q₁ j x = chebHermitePadeRatio P₂ Q₂ j x := by
  rcases huniq with ⟨Q₀, P₀, _, hAll⟩
  rcases hAll Q₁ P₁ h₁ with ⟨μ₁, hμ₁, rfl, hP₁⟩; rcases hAll Q₂ P₂ h₂ with ⟨μ₂, hμ₂, rfl, hP₂⟩
  rw [show P₁ = fun i ↦ Polynomial.C μ₁ * P₀ i from funext hP₁,
    show P₂ = fun i ↦ Polynomial.C μ₂ * P₀ i from funext hP₂,
    chebHermitePadeRatio_smul P₀ Q₀ hμ₁, chebHermitePadeRatio_smul P₀ Q₀ hμ₂]

/-- Every solution to Problem `A^{ch}` transfers via `chebToEvenLaurent` to Problem `A^t`. -/
theorem isTrigHermitePadeApprox_chebToEvenLaurent {k : ℕ} {f : Fin k → ChebSeries} {n : ℕ}
    {mVec : Fin k → ℕ} {P : Fin k → ℂ[X]} {Q : ℂ[X]}
    (h : IsChebHermitePadeApprox f n mVec P Q) :
    ∃ (hQ : Q ∈ Polynomial.degreeLE ℂ (multiIndexOrder mVec))
      (hP : ∀ j : Fin k, P j ∈ Polynomial.degreeLE ℂ (hermiteNumDeg n mVec j)),
      IsTrigHermitePadeApprox (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec
        (fun j ↦ chebToEvenLaurent (hermiteNumDeg n mVec j) (P j) (hP j))
        (chebToEvenLaurent (multiIndexOrder mVec) Q hQ) := by
  rcases h with ⟨hQ0, hQ, hP, hvan⟩; refine ⟨hQ, hP, ?_⟩; rw [isTrigHermitePadeApprox_iff]
  refine ⟨fun hL0 ↦ hQ0 ?_, trigDegLE_chebToEvenLaurent _ Q hQ,
    fun j ↦ trigDegLE_chebToEvenLaurent _ (P j) (hP j), fun j l hl ↦ ?_⟩
  · rw [← evenLaurentToCheb_chebToEvenLaurent _ Q hQ, hL0, evenLaurentToCheb_def]; simp
  · have hvan_l := hvan j l.natAbs (natAbs_le_of_abs_le hl)
    have heven_mul : trigMulCoeff (chebToEvenLaurent _ Q hQ) (f j).toTrigSeries.fourierCoeff l =
        trigMulCoeff (chebToEvenLaurent _ Q hQ) (f j).toTrigSeries.fourierCoeff
          (l.natAbs : ℤ) := by
      rcases Int.natAbs_eq l with hl' | hl'
      · conv_lhs => rw [hl']
      · conv_lhs => rw [hl']
        exact trigMulCoeff_neg_of_even (trigDegLE_chebToEvenLaurent _ Q hQ)
          (coeff_chebToEvenLaurent_neg _ Q hQ) (fun p ↦ by simp [(f j).fourierCoeff_toTrigSeries]) _
    have heven_P : (chebToEvenLaurent _ (P j) (hP j)).coeff l =
        (chebToEvenLaurent _ (P j) (hP j)).coeff (l.natAbs : ℤ) := by
      rcases Int.natAbs_eq l with hl' | hl'
      · conv_lhs => rw [hl']
      · conv_lhs => rw [hl', coeff_chebToEvenLaurent_neg]
    rw [heven_mul, heven_P]
    by_cases hl0 : l.natAbs = 0
    · rw [hl0, Int.ofNat_zero, coeff_chebToEvenLaurent_zero]
      simpa [chebMulCoeff_eq_trigMulCoeff, hl0] using hvan_l
    · have hmul : chebMulCoeff _ Q hQ (f j) l.natAbs = 2 * trigMulCoeff
          (chebToEvenLaurent _ Q hQ) (f j).toTrigSeries.fourierCoeff (l.natAbs : ℤ) := by
        simpa [hl0] using chebMulCoeff_eq_trigMulCoeff _ Q hQ (f j) l.natAbs
      refine (mul_eq_zero.mp ?_).resolve_left (two_ne_zero' ℂ); rw [mul_sub, ← hmul]
      by_cases hnj : l.natAbs ≤ hermiteNumDeg n mVec j
      · have hnat : (l.natAbs : ℤ).natAbs = l.natAbs := Int.natAbs_natCast l.natAbs
        have hnj' : (l.natAbs : ℤ).natAbs ≤ hermiteNumDeg n mVec j := hnat ▸ hnj
        have hfin : (⟨(l.natAbs : ℤ).natAbs, Nat.lt_succ_of_le hnj'⟩ :
            Fin (hermiteNumDeg n mVec j + 1)) = ⟨l.natAbs, Nat.lt_succ_of_le hnj⟩ := Fin.ext hnat
        rw [coeff_chebToEvenLaurent_of_ne_zero _ (P j) (hP j) (p := (l.natAbs : ℤ))
            (Int.ofNat_ne_zero.mpr hl0) hnj', mul_div_cancel₀ _ (two_ne_zero' ℂ), hfin,
          ← chebPolyCoeff_of_le _ _ _ hnj]; exact hvan_l
      · have hgt : (hermiteNumDeg n mVec j : ℤ) < |(l.natAbs : ℤ)| := by
          rw [abs_of_nonneg (by positivity)]; omega
        rw [(trigDegLE_iff _ _).mp (trigDegLE_chebToEvenLaurent _ (P j) (hP j)) _ hgt, mul_zero]
        rwa [chebPolyCoeff_of_lt _ _ _ (not_le.mp hnj)] at hvan_l

/-- Any even solution `(LP, LQ)` to Problem `A^t` transfers via `evenLaurentToCheb` to `A^{ch}`. -/
theorem isChebHermitePadeApprox_evenLaurentToCheb {k : ℕ} {f : Fin k → ChebSeries} {n : ℕ}
    {mVec : Fin k → ℕ} {LP : Fin k → ℂ[T;T⁻¹]} {LQ : ℂ[T;T⁻¹]}
    (h : IsTrigHermitePadeApprox (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec LP LQ)
    (heven : ∀ p : ℤ, LQ.coeff (-p) = LQ.coeff p) :
    IsChebHermitePadeApprox f n mVec
      (fun j ↦ evenLaurentToCheb (hermiteNumDeg n mVec j) (LP j))
      (evenLaurentToCheb (multiIndexOrder mVec) LQ) := by
  rw [isTrigHermitePadeApprox_iff] at h; rcases h with ⟨hLQ0, hLQdeg, hLPdeg, hvan⟩
  have hQmem := evenLaurentToCheb_mem_degreeLE (multiIndexOrder mVec) LQ
  have hback := chebToEvenLaurent_evenLaurentToCheb (multiIndexOrder mVec) hLQdeg heven
  refine ⟨fun hQ0 ↦ hLQ0 ?_, hQmem, fun j ↦ evenLaurentToCheb_mem_degreeLE _ (LP j),
    fun j l hl ↦ ?_⟩
  · have hC0 : Polynomial.C (0 : ℂ) * evenLaurentToCheb (multiIndexOrder mVec) LQ =
        evenLaurentToCheb (multiIndexOrder mVec) LQ := by rw [hQ0, map_zero, zero_mul]
    have hZ : chebToEvenLaurent _ (Polynomial.C 0 * evenLaurentToCheb _ LQ)
        (hC0.symm ▸ hQmem) = chebToEvenLaurent _ (evenLaurentToCheb _ LQ) hQmem := by congr 1
    rw [chebToEvenLaurent_C_mul _ 0 hQmem (hC0.symm ▸ hQmem), hback, map_zero, zero_mul] at hZ
    exact hZ.symm
  · rw [chebMulCoeff_eq_trigMulCoeff, hback, chebPolyCoeff_evenLaurentToCheb]
    by_cases hl0 : l = 0
    · subst hl0; simpa using hvan j 0 (by positivity)
    · have hlZ : |(l : ℤ)| ≤ (n + multiIndexOrder mVec : ℤ) := by
        rw [abs_of_nonneg (by positivity)]; omega
      have h0 := sub_eq_zero.mp (hvan j (l : ℤ) hlZ)
      by_cases hnj : l ≤ hermiteNumDeg n mVec j
      · simp [hl0, hnj, h0]
      · have hgt : (hermiteNumDeg n mVec j : ℤ) < |(l : ℤ)| := by
          rw [abs_of_nonneg (by positivity)]; omega
        rw [(trigDegLE_iff _ _).mp (hLPdeg j) (l : ℤ) hgt] at h0; simp [hl0, hnj, h0]

end ChebHermitePadeProblem

section ChebMatricesAndRank

/-- The `m × (m + 1)` Chebyshev Toeplitz-plus-Hankel matrix `H^{ch}_{n,\vec{m}}`. -/
noncomputable def chebHMatrix {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    Matrix (Fin (multiIndexOrder mVec)) (Fin (multiIndexOrder mVec + 1)) ℂ :=
  fun i q ↦ let idx := (hermiteRowEquiv mVec).symm i
    let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
    if q.1 = 0 then (2 : ℂ) * ((f idx.1).hcoeff l : ℂ)
    else ((f idx.1).hcoeff (l - (q.1 : ℤ)) : ℂ) + ((f idx.1).hcoeff (l + (q.1 : ℤ)) : ℂ)

theorem chebHMatrix_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebHMatrix f n mVec = fun i q ↦ let idx := (hermiteRowEquiv mVec).symm i
      let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
      if q.1 = 0 then (2 : ℂ) * ((f idx.1).hcoeff l : ℂ)
      else ((f idx.1).hcoeff (l - (q.1 : ℤ)) : ℂ) +
        ((f idx.1).hcoeff (l + (q.1 : ℤ)) : ℂ) := by rfl

@[simp] theorem chebHMatrix_apply {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (i : Fin (multiIndexOrder mVec)) (q : Fin (multiIndexOrder mVec + 1)) :
    chebHMatrix f n mVec i q = let idx := (hermiteRowEquiv mVec).symm i
      let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
      if q.1 = 0 then (2 : ℂ) * ((f idx.1).hcoeff l : ℂ)
      else ((f idx.1).hcoeff (l - (q.1 : ℤ)) : ℂ) +
        ((f idx.1).hcoeff (l + (q.1 : ℤ)) : ℂ) := by rfl

theorem chebHMatrix_apply_eq_add {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (i : Fin (multiIndexOrder mVec)) (q : Fin (multiIndexOrder mVec + 1)) :
    chebHMatrix f n mVec i q = let idx := (hermiteRowEquiv mVec).symm i
      let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
      ((f idx.1).hcoeff (l - (q.1 : ℤ)) : ℂ) + ((f idx.1).hcoeff (l + (q.1 : ℤ)) : ℂ) := by
  rw [chebHMatrix_apply]; dsimp only; split_ifs with hq0 <;> [simp [hq0, two_mul]; rfl]

theorem chebHMatrix_conj {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (i : Fin (multiIndexOrder mVec)) (q : Fin (multiIndexOrder mVec + 1)) :
    starRingEnd ℂ (chebHMatrix f n mVec i q) = chebHMatrix f n mVec i q := by
  rw [chebHMatrix_apply_eq_add]; simp

/-- The `m × m` odd Toeplitz-minus-Hankel matrix `H^{odd}_{n,\vec{m}}`. -/
noncomputable def chebOddMatrix {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    Matrix (Fin (multiIndexOrder mVec)) (Fin (multiIndexOrder mVec)) ℂ :=
  fun i q ↦ let idx := (hermiteRowEquiv mVec).symm i
    let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
    ((f idx.1).hcoeff (l - (q.1 + 1 : ℤ)) : ℂ) - ((f idx.1).hcoeff (l + (q.1 + 1 : ℤ)) : ℂ)

theorem chebOddMatrix_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebOddMatrix f n mVec = fun i q ↦ let idx := (hermiteRowEquiv mVec).symm i
      let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
      ((f idx.1).hcoeff (l - (q.1 + 1 : ℤ)) : ℂ) -
        ((f idx.1).hcoeff (l + (q.1 + 1 : ℤ)) : ℂ) := by rfl

@[simp] theorem chebOddMatrix_apply {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (i q : Fin (multiIndexOrder mVec)) : chebOddMatrix f n mVec i q =
      let idx := (hermiteRowEquiv mVec).symm i
      let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
      ((f idx.1).hcoeff (l - (q.1 + 1 : ℤ)) : ℂ) -
        ((f idx.1).hcoeff (l + (q.1 + 1 : ℤ)) : ℂ) := by rfl

/-- Reconstruct `Q ∈ Polynomial.degreeLE ℂ m` from a Chebyshev coordinate vector `u`. -/
noncomputable def chebOfCoordVec (m : ℕ) (u : Fin (m + 1) → ℂ) : ℂ[X] :=
  ∑ p : Fin (m + 1), Polynomial.C (u p) * Polynomial.Chebyshev.T ℂ (p.1 : ℤ)

theorem chebOfCoordVec_def (m : ℕ) (u : Fin (m + 1) → ℂ) : chebOfCoordVec m u =
    ∑ p : Fin (m + 1), Polynomial.C (u p) * Polynomial.Chebyshev.T ℂ (p.1 : ℤ) := by rfl

theorem chebOfCoordVec_mem_degreeLE (m : ℕ) (u : Fin (m + 1) → ℂ) :
    chebOfCoordVec m u ∈ Polynomial.degreeLE ℂ m := Submodule.sum_mem _ fun p _ ↦ by
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Polynomial.Chebyshev.T_mem_degreeLE (Nat.lt_succ_iff.mp p.2))

@[simp] theorem chebyshevReprCoeff_chebOfCoordVec (m : ℕ) (u : Fin (m + 1) → ℂ)
    (p : Fin (m + 1)) : chebyshevReprCoeff m (chebOfCoordVec m u)
      (chebOfCoordVec_mem_degreeLE m u) p = u p :=
  Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum _ u rfl p

@[simp] theorem chebOfCoordVec_eq_zero_iff (m : ℕ) (u : Fin (m + 1) → ℂ) :
    chebOfCoordVec m u = 0 ↔ u = 0 :=
  ⟨fun h0 ↦ funext fun p ↦ by
    rw [← chebyshevReprCoeff_chebOfCoordVec m u p]
    exact Polynomial.Chebyshev.chebyshevReprCoeff_eq_of_eq_sum (chebOfCoordVec_mem_degreeLE m u)
      (fun _ ↦ 0) (by simpa using h0) p, fun h0 ↦ by simp [h0, chebOfCoordVec]⟩

theorem chebOfCoordVec_C_mul (m : ℕ) (μ : ℂ) (u : Fin (m + 1) → ℂ) :
    chebOfCoordVec m (fun p ↦ μ * u p) = Polynomial.C μ * chebOfCoordVec m u := by
  simp only [chebOfCoordVec_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [map_mul, mul_assoc]

/-- Kernel characterization for `chebHMatrix`. -/
theorem mem_ker_chebHMatrix_iff {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (u : Fin (multiIndexOrder mVec + 1) → ℂ) :
    u ∈ LinearMap.ker (chebHMatrix f n mVec).mulVecLin ↔
      ∀ j : Fin k, ∀ l : ℕ, hermiteNumDeg n mVec j < l → l ≤ n + multiIndexOrder mVec →
        chebMulCoeff (multiIndexOrder mVec) (chebOfCoordVec (multiIndexOrder mVec) u)
          (chebOfCoordVec_mem_degreeLE _ u) (f j) l = 0 := by
  have hQ := chebOfCoordVec_mem_degreeLE (multiIndexOrder mVec) u
  have hrow : ∀ (j : Fin k) (r : Fin (mVec j)), chebMulCoeff (multiIndexOrder mVec)
        (chebOfCoordVec (multiIndexOrder mVec) u) hQ (f j) (hermiteNumDeg n mVec j + 1 + r.1) =
      ((chebHMatrix f n mVec).mulVec u) (hermiteRowEquiv mVec ⟨j, r⟩) := fun j r ↦ by
    rw [chebMulCoeff_pos _ _ hQ (f j) (by omega), Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [chebyshevReprCoeff_chebOfCoordVec, chebHMatrix_apply_eq_add,
      (hermiteRowEquiv mVec).symm_apply_apply]; push_cast; ring
  have hnj : ∀ j : Fin k, hermiteNumDeg n mVec j + mVec j = n + multiIndexOrder mVec := fun j ↦ by
    rw [PowerSeries.hermiteNumDeg_def, PowerSeries.multiIndexOrder_def]
    have := Finset.single_le_sum (f := mVec) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
  rw [LinearMap.mem_ker, funext_iff]; constructor
  · intro hu j l hlt hle; have := hnj j
    let r : Fin (mVec j) := ⟨l - hermiteNumDeg n mVec j - 1, by omega⟩
    rw [show l = hermiteNumDeg n mVec j + 1 + r.1 by dsimp [r]; omega, hrow j r]; exact hu _
  · intro hvan i; obtain ⟨⟨j, r⟩, rfl⟩ := (hermiteRowEquiv mVec).surjective i
    have := hnj j; have := r.2; exact (hrow j r).symm.trans (hvan j _ (by omega) (by omega))

/-- Construct a solution `(P, Q)` to Problem `A^{ch}` from any nonzero kernel vector of
`chebHMatrix`. -/
theorem isChebHermitePadeApprox_of_mem_ker {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (u : Fin (multiIndexOrder mVec + 1) → ℂ)
    (hu0 : u ≠ 0) (huker : u ∈ LinearMap.ker (chebHMatrix f n mVec).mulVecLin) :
    let m := multiIndexOrder mVec; let Q := chebOfCoordVec m u
    let hQ := chebOfCoordVec_mem_degreeLE m u
    IsChebHermitePadeApprox f n mVec (fun j ↦ chebOfCoordVec (hermiteNumDeg n mVec j)
      fun l ↦ chebMulCoeff m Q hQ (f j) l.1) Q := by
  intro m Q hQ
  refine ⟨fun hQ0 ↦ hu0 ((chebOfCoordVec_eq_zero_iff m u).mp hQ0), hQ,
    fun j ↦ chebOfCoordVec_mem_degreeLE _ _, fun j l hl ↦ ?_⟩
  by_cases hlj : l ≤ hermiteNumDeg n mVec j
  · rw [chebPolyCoeff_of_le _ _ _ hlj, chebyshevReprCoeff_chebOfCoordVec]; exact sub_self _
  · rw [chebPolyCoeff_of_lt _ _ _ (not_le.mp hlj), sub_zero]
    exact (mem_ker_chebHMatrix_iff f n mVec u).mp huker j l (not_le.mp hlj) hl

/-- Unconditional existence of a nontrivial solution to Problem `A^{ch}` for every `(n, mVec)`. -/
theorem exists_isChebHermitePadeApprox {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) :
    ∃ (P : Fin k → ℂ[X]) (Q : ℂ[X]), IsChebHermitePadeApprox f n mVec P Q := by
  let L := (chebHMatrix f n mVec).mulVecLin
  have hker_ne : L.ker ≠ ⊥ := fun hbot ↦ by
    have hbal := L.finrank_range_add_finrank_ker
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
    have hle : Module.finrank ℂ (LinearMap.range L) ≤ multiIndexOrder mVec :=
      (chebHMatrix f n mVec).rank_le_height
    omega
  obtain ⟨u, huker, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨_, _, isChebHermitePadeApprox_of_mem_ker f n mVec u hu0 huker⟩

private lemma chebMulCoeff_congr_Q (m : ℕ) {Q₁ Q₂ : ℂ[X]} (h : Q₁ = Q₂)
    (h₁ : Q₁ ∈ Polynomial.degreeLE ℂ m) (h₂ : Q₂ ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) : chebMulCoeff m Q₁ h₁ f l = chebMulCoeff m Q₂ h₂ f l := by
  subst h; rfl

/-- When `mVec = 0`, Problem `A^{ch}` always has a unique solution up to a nonzero scalar. -/
theorem hasUniqueChebHermitePade_zero {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) :
    HasUniqueChebHermitePade f n (0 : Fin k → ℕ) := by
  have hm0 : multiIndexOrder (0 : Fin k → ℕ) = (0 : ℕ) := by
    rw [PowerSeries.multiIndexOrder_def]; exact Finset.sum_eq_zero fun _ _ ↦ rfl
  have hnj : ∀ j : Fin k, hermiteNumDeg n (0 : Fin k → ℕ) j = n := fun j ↦ by
    simp [PowerSeries.hermiteNumDeg_def, hm0]
  have hQ₀mem : (1 : ℂ[X]) ∈ Polynomial.degreeLE ℂ (multiIndexOrder (0 : Fin k → ℕ)) :=
    hm0 ▸ by simpa using Polynomial.Chebyshev.T_mem_degreeLE (R := ℂ) (le_refl 0)
  let P₀ : Fin k → ℂ[X] := fun j ↦ chebOfCoordVec (hermiteNumDeg n 0 j)
    fun l ↦ chebMulCoeff (multiIndexOrder (0 : Fin k → ℕ)) 1 hQ₀mem (f j) l.1
  have hP₀mem := fun j ↦ chebOfCoordVec_mem_degreeLE (hermiteNumDeg n 0 j)
    (fun l ↦ chebMulCoeff (multiIndexOrder (0 : Fin k → ℕ)) 1 hQ₀mem (f j) l.1)
  have hsol : IsChebHermitePadeApprox f n 0 P₀ 1 := by
    refine ⟨one_ne_zero, hQ₀mem, hP₀mem, fun j l hl ↦ ?_⟩
    rw [hm0, add_zero] at hl; rw [chebPolyCoeff_of_le _ _ _ (by rw [hnj j]; exact hl)]
    dsimp only [P₀]; rw [chebyshevReprCoeff_chebOfCoordVec]; simp
  rw [hasUniqueChebHermitePade_iff]; refine ⟨1, P₀, hsol, fun Q' P' hPQ' ↦ ?_⟩
  rcases hPQ' with ⟨hQ'0, hQ'mem, hP'mem, hvan'⟩
  have hQ'mem0 : Q' ∈ Polynomial.degreeLE ℂ (0 : ℕ) := hm0 ▸ hQ'mem
  let μ := chebyshevReprCoeff (0 : ℕ) Q' hQ'mem0 0
  have hQ'eq : Q' = Polynomial.C μ * 1 := by
    have hsum := Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hQ'mem0
    rw [Finset.sum_eq_single (0 : Fin 1) (fun i _ hi ↦ absurd (Fin.eq_zero i) hi)
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
    simpa [μ] using hsum
  refine ⟨μ, fun h0 ↦ hQ'0 (by rw [hQ'eq, h0, map_zero, zero_mul]), hQ'eq, fun j ↦ ?_⟩
  rw [Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T (hP'mem j)]
  conv_rhs => dsimp only [P₀]; rw [Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T (hP₀mem j)]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, ← map_mul]; congr 2
  have hl' : l.1 ≤ n + multiIndexOrder (0 : Fin k → ℕ) := by have := l.2; have := hnj j; omega
  have h1 := sub_eq_zero.mp (hvan' j l.1 hl'); have h2 := sub_eq_zero.mp (hsol.2.2.2 j l.1 hl')
  rw [chebPolyCoeff_of_le _ _ _ (Nat.lt_succ_iff.mp l.2)] at h1 h2
  have hμmem : Polynomial.C μ * 1 ∈ Polynomial.degreeLE ℂ (multiIndexOrder (0 : Fin k → ℕ)) :=
    hQ'eq ▸ hQ'mem
  rw [← h1, ← h2, chebMulCoeff_congr_Q _ hQ'eq hQ'mem hμmem, chebMulCoeff_C_mul _ μ hQ₀mem hμmem]

private def chebColEquiv (m : ℕ) : Unit ⊕ (Fin m ⊕ Fin m) ≃ Fin (2 * m + 1) where
  toFun := Sum.elim (fun _ ↦ ⟨m, by omega⟩)
    (Sum.elim (fun q ↦ ⟨m + q.1 + 1, by omega⟩) (fun q ↦ ⟨m - 1 - q.1, by omega⟩))
  invFun c := if h : c.1 = m then Sum.inl ()
    else if hlt : m < c.1 then Sum.inr (Sum.inl ⟨c.1 - m - 1, by have := c.2; omega⟩)
    else Sum.inr (Sum.inr ⟨m - 1 - c.1, by omega⟩)
  left_inv := by
    rintro (⟨⟩ | (q | q))
    · simp
    · dsimp; split_ifs <;> first | (exfalso; omega) |
        exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by dsimp; omega)))
    · have := q.2; dsimp; split_ifs <;> first | (exfalso; omega) |
        exact congrArg Sum.inr (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
  right_inv c := by have := c.2; dsimp; split_ifs <;> ext <;> dsimp <;> omega

/-- Even/odd block-diagonal rank decomposition of `trigHMatrix` for cosine series `toTrigSeries`:
`rank (trigHMatrix c n mVec) = rank (chebHMatrix f n mVec) + rank (chebOddMatrix f n mVec)`. -/
theorem rank_trigHMatrix_eq_rank_chebHMatrix_add_rank_chebOddMatrix {k : ℕ}
    (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    (trigHMatrix (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).rank =
      (chebHMatrix f n mVec).rank + (chebOddMatrix f n mVec).rank := by
  set m := multiIndexOrder mVec
  let Ht := trigHMatrix (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec
  let He := chebHMatrix f n mVec; let Ho := chebOddMatrix f n mVec; let eCol := chebColEquiv m
  let v0 (v : Fin (2 * m + 1) → ℂ) := v (eCol (Sum.inl ()))
  let vp (v : Fin (2 * m + 1) → ℂ) (q : Fin m) := v (eCol (Sum.inr (Sum.inl q)))
  let vn (v : Fin (2 * m + 1) → ℂ) (q : Fin m) := v (eCol (Sum.inr (Sum.inr q)))
  let raw : (Fin (m + 1) → ℂ) × (Fin m → ℂ) → Unit ⊕ (Fin m ⊕ Fin m) → ℂ
    | p, Sum.inl _ => p.1 0
    | p, Sum.inr (Sum.inl q) => (p.1 q.succ + p.2 q) / 2
    | p, Sum.inr (Sum.inr q) => (p.1 q.succ - p.2 q) / 2
  let eqEO : (Fin (2 * m + 1) → ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) × (Fin m → ℂ) :=
    { toFun := fun v ↦ (Fin.cases (v0 v) (fun q ↦ vp v q + vn v q), fun q ↦ vp v q - vn v q)
      invFun := fun p c ↦ raw p (eCol.symm c)
      map_add' := fun a b ↦ by
        ext p; · induction p using Fin.cases <;> simp [v0, vp, vn]; ring
        · simp [vp, vn]; ring
      map_smul' := fun μ a ↦ by
        ext p; · induction p using Fin.cases <;> simp [v0, vp, vn]; ring
        · simp [vp, vn]; ring
      left_inv := fun v ↦ funext fun c ↦ by
        dsimp; conv_rhs => rw [← eCol.apply_symm_apply c]
        rcases eCol.symm c with (⟨⟩ | (q | q)) <;> simp [raw, v0, vp, vn]
      right_inv := fun ⟨u, w⟩ ↦ by
        ext q; · induction q using Fin.cases <;> simp [v0, vp, vn, raw]; ring
        · simp [vp, vn, raw]; ring }
  have hrow_rel : ∀ (v : Fin (2 * m + 1) → ℂ) (i : Fin m),
      let idx := (hermiteRowEquiv mVec).symm i
      (Ht *ᵥ v) ((trigRowEquiv mVec).symm (true, idx)) +
        (Ht *ᵥ v) ((trigRowEquiv mVec).symm (false, idx)) = (He *ᵥ (eqEO v).1) i ∧
      (Ht *ᵥ v) ((trigRowEquiv mVec).symm (true, idx)) -
        (Ht *ᵥ v) ((trigRowEquiv mVec).symm (false, idx)) = (Ho *ᵥ (eqEO v).2) i := fun v i ↦ by
    set idx := (hermiteRowEquiv mVec).symm i
    set l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
    have hsum : ∀ g : Fin (2 * m + 1) → ℂ, ∑ col : Fin (2 * m + 1), g col =
        g (eCol (Sum.inl ())) + ∑ q : Fin m, (g (eCol (Sum.inr (Sum.inl q))) +
          g (eCol (Sum.inr (Sum.inr q)))) := fun g ↦ by
      rw [← eCol.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
        Finset.sum_add_distrib]
    have hmid : trigColExp m (eCol (Sum.inl ())) = 0 := by simp [eCol, chebColEquiv, trigColExp_def]
    have hpos : ∀ q : Fin m, trigColExp m (eCol (Sum.inr (Sum.inl q))) = (q.1 + 1 : ℤ) :=
      fun q ↦ by simp [eCol, chebColEquiv, trigColExp_def]; omega
    have hneg : ∀ q : Fin m, trigColExp m (eCol (Sum.inr (Sum.inr q))) = -(q.1 + 1 : ℤ) :=
      fun q ↦ by have := q.2; simp [eCol, chebColEquiv, trigColExp_def]; omega
    have hrP : ∀ col, Ht ((trigRowEquiv mVec).symm (true, idx)) col =
        ((f idx.1).hcoeff (l - trigColExp m col) : ℂ) := fun col ↦ by
      simp [Ht, trigHMatrix_apply, (trigRowEquiv mVec).apply_symm_apply, trigRowShift_def, l, m]
    have hrN : ∀ col, Ht ((trigRowEquiv mVec).symm (false, idx)) col =
        ((f idx.1).hcoeff (l + trigColExp m col) : ℂ) := fun col ↦ by
      simp only [Ht, trigHMatrix_apply, (trigRowEquiv mVec).apply_symm_apply, trigRowShift_def,
        Bool.false_eq_true, ↓reduceIte, ChebSeries.fourierCoeff_toTrigSeries, m]
      rw [show -l - trigColExp m col = -(l + trigColExp m col) by ring, (f idx.1).hcoeff_neg]
    simp only [Matrix.mulVec, dotProduct, hrP, hrN]; rw [hsum, hsum, Fin.sum_univ_succ]
    simp_rw [hmid, hpos, hneg, sub_zero, add_zero, sub_neg_eq_add, ← sub_eq_add_neg]; constructor
    · simp only [He, chebHMatrix_apply, idx, l, eqEO, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.val_zero, ↓reduceIte, Fin.cases_zero, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, Fin.cases_succ, Nat.cast_add, Nat.cast_one]
      rw [show ∀ A B D : ℂ, (A + B) + (A + D) = 2 * A + (B + D) from fun _ _ _ ↦ by ring,
        ← Finset.sum_add_distrib]
      congr 1; · ring
      · exact Finset.sum_congr rfl fun q _ ↦ by dsimp [vp, vn]; ring
    · simp only [Ho, chebOddMatrix_apply, idx, l, eqEO, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [show ∀ A B D : ℂ, (A + B) - (A + D) = B - D from fun _ _ _ ↦ by ring,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by dsimp [vp, vn]; ring
  have hker_mem : ∀ v : Fin (2 * m + 1) → ℂ, v ∈ LinearMap.ker Ht.mulVecLin ↔
      (eqEO v).1 ∈ LinearMap.ker He.mulVecLin ∧ (eqEO v).2 ∈ LinearMap.ker Ho.mulVecLin :=
    fun v ↦ by
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Pi.zero_apply]; constructor
    · intro hv; constructor <;> intro i
      · have ⟨h1, _⟩ := hrow_rel v i; rw [hv _, hv _, add_zero] at h1; exact h1.symm
      · have ⟨_, h2⟩ := hrow_rel v i; rw [hv _, hv _, sub_zero] at h2; exact h2.symm
    · rintro ⟨hu, hw⟩ r; rcases hrb : trigRowEquiv mVec r with ⟨b, idx⟩
      let i := hermiteRowEquiv mVec idx
      have hr' : r = (trigRowEquiv mVec).symm (b, idx) := (trigRowEquiv mVec).eq_symm_apply.mpr hrb
      have ⟨h1, h2⟩ := hrow_rel v i
      rw [(hermiteRowEquiv mVec).symm_apply_apply idx] at h1 h2; rw [hu i] at h1; rw [hw i] at h2
      have h2' : (Ht *ᵥ v) ((trigRowEquiv mVec).symm (true, idx)) =
          (Ht *ᵥ v) ((trigRowEquiv mVec).symm (false, idx)) := sub_eq_zero.mp h2
      rw [h2'] at h1
      have hxN : (Ht *ᵥ v) ((trigRowEquiv mVec).symm (false, idx)) = 0 :=
        mul_left_cancel₀ (two_ne_zero' ℂ) (by rw [mul_zero, two_mul]; exact h1)
      cases b <;> [exact hr' ▸ hxN; exact hr' ▸ (h2'.trans hxN)]
  let eKer : LinearMap.ker Ht.mulVecLin ≃ₗ[ℂ]
      (LinearMap.ker He.mulVecLin) × (LinearMap.ker Ho.mulVecLin) :=
    { toFun := fun v ↦ ⟨⟨(eqEO v.1).1, ((hker_mem v.1).mp v.2).1⟩,
        ⟨(eqEO v.1).2, ((hker_mem v.1).mp v.2).2⟩⟩
      invFun := fun p ↦ ⟨eqEO.symm (p.1.1, p.2.1), (hker_mem _).mpr
        (by rw [eqEO.apply_symm_apply]; exact ⟨p.1.2, p.2.2⟩)⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun v ↦ Subtype.ext (eqEO.symm_apply_apply v.1)
      right_inv := fun ⟨⟨u, _⟩, ⟨w, _⟩⟩ ↦ by
        have h := eqEO.apply_symm_apply (u, w)
        ext x <;> [exact congrFun (congrArg Prod.fst h) x; exact congrFun (congrArg Prod.snd h) x] }
  have hk := eKer.finrank_eq; rw [Module.finrank_prod] at hk
  have ht := Ht.mulVecLin.finrank_range_add_finrank_ker
  have he := He.mulVecLin.finrank_range_add_finrank_ker
  have ho := Ho.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at ht he ho
  change Module.finrank ℂ (LinearMap.range Ht.mulVecLin) =
    Module.finrank ℂ (LinearMap.range He.mulVecLin) +
    Module.finrank ℂ (LinearMap.range Ho.mulVecLin)
  omega

/-- Equivalence characterizing weak normality of `toTrigSeries` via `chebHMatrix` and
`chebOddMatrix`. -/
theorem isWeaklyNormal_toTrigSeries_iff {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) :
    IsWeaklyNormal (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec ↔
      mVec ≠ 0 ∧ (chebHMatrix f n mVec).rank = multiIndexOrder mVec ∧
        (chebOddMatrix f n mVec).det ≠ 0 := by
  rw [isWeaklyNormal_iff, rank_trigHMatrix_eq_rank_chebHMatrix_add_rank_chebOddMatrix]
  have h1 := (chebHMatrix f n mVec).rank_le_height
  have h2 := (chebOddMatrix f n mVec).rank_le_height
  have hdet : (chebOddMatrix f n mVec).det ≠ 0 ↔
      (chebOddMatrix f n mVec).rank = multiIndexOrder mVec := by
    rw [ne_eq, Matrix.det_eq_zero_iff_rank_lt_card, Fintype.card_fin, not_lt]
    exact ⟨fun h ↦ le_antisymm h2 h, fun h ↦ h.ge⟩
  rw [hdet]; exact and_congr_right fun _ ↦ by omega

end ChebMatricesAndRank

end Papers.arxiv_2507_15672
