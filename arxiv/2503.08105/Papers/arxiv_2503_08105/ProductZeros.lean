module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayantu Guteta Fite, Hunduma Legesse Geleta,
   "Boundary values and zeros of Harmonic Product of Complex-valued Harmonic Functions in a
   simply connected bounded Domain", arXiv:2503.08105, https://arxiv.org/abs/2503.08105.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08105.HarmonicProducts
public import Papers.arxiv_2503_08105.Wilmshurst

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Degrees and Zeros of Harmonic Polynomial Products for `arXiv:2503.08105`

This module formalizes under standard Lean axioms the polynomial product degree and zero-bound
results of Section 3.3 of Ayantu Guteta Fite and Hunduma Legesse Geleta, *Boundary values and
zeros of Harmonic Product of Complex-valued Harmonic Functions in a simply connected bounded
Domain* (`arXiv:2503.08105v1`), including counterexamples to the unadjusted literal statement of
Theorem 3.4, the sharp repaired harmonic-product degree-$2n$ and $2n^2$-zero theorem in both
analytic-dominant and co-analytic-dominant regimes, pointwise additivity of harmonic vanishing order
and the product multiplicity-counted bound, and an explicit $n = 2$ sharpness and joint non-vacuity
witness attaining $2n^2 = 8$ zeros.

## Main declarations

* `Papers.«arxiv-2503.08105».counterexample_thm34_holomorphic_degree`,
  `Papers.«arxiv-2503.08105».counterexample_thm34_holomorphic_zeros`,
  `Papers.«arxiv-2503.08105».counterexample_thm34_equal_degree_infinite_zeros`:
  counterexamples exhibiting why both strict component non-constancy (`0 < deg g`) and strict
  degree dominance (`deg g < deg h` or `deg h < deg g`) are needed for Theorem 3.4.
* `Papers.«arxiv-2503.08105».partner_holomorphic_degree_eq`,
  `Papers.«arxiv-2503.08105».partner_antiholomorphic_degree_lt`,
  `Papers.«arxiv-2503.08105».partner_product_holomorphic_degree_eq`,
  `Papers.«arxiv-2503.08105».partner_product_antiholomorphic_degree_lt`,
  `Papers.«arxiv-2503.08105».partner_harmonicPoly_degree_and_ncard_zeros_le`,
  `Papers.«arxiv-2503.08105».partner_harmonicPoly_sum_zeroOrder_le`,
  `Papers.«arxiv-2503.08105».partner_product_harmonicPolyZeroOrder_eq_add`,
  `Papers.«arxiv-2503.08105».partner_product_sum_zeroOrder_le`:
  degree preservation, $2n^2$ zero bound, pointwise vanishing-order additivity, and product
  multiplicity-counted zero bound for explicit harmonic product partners
  $F = \alpha(h - \overline{g}) + \beta$ ($\alpha \neq 0$) when $\deg h = n$ and $\deg g < n$.
* `Papers.«arxiv-2503.08105».harmonicPoly_mul_degree_and_ncard_zeros_le`,
  `Papers.«arxiv-2503.08105».harmonicPolyDegree_eq_two_mul_of_evalHarmonicPoly_eq_mul`,
  `Papers.«arxiv-2503.08105».harmonicPoly_mul_partner_degrees`,
  `Papers.«arxiv-2503.08105».harmonicPoly_mul_sum_zeroOrder_le`,
  `Papers.«arxiv-2503.08105».harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le`,
  `Papers.«arxiv-2503.08105».harmonicPoly_mul_degree_and_ncard_zeros_le_right`,
  `Papers.«arxiv-2503.08105».harmonicPolyDegree_eq_two_mul_of_evalHarmonicPoly_eq_mul_right`,
  `Papers.«arxiv-2503.08105».harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le_right`:
  intrinsic sharp repaired Theorem 3.4 combining `HarmonicProducts` and `Wilmshurst` to classify
  $F$ as $\alpha(h - \overline{g}) + \beta$ ($\alpha \neq 0$), prove decomposition-independent
  harmonic degree $2n$, prove pointwise additivity of `harmonicPolyZeroOrder`, and bound the
  product's zero set and multiplicity sum by $2n^2$ in both regimes.
* `Papers.«arxiv-2503.08105».thm34_sharp_deg_two_eight_zeros`:
  explicit $n = 2$ sharpness and joint non-vacuity witness
  $(z^2 + \overline{z})(z^2 - \overline{z} - \frac{11}{100})$ satisfying every hypothesis of
  `harmonicPoly_mul_degree_and_ncard_zeros_le` and attaining $2n^2 = 8$ distinct zeros in
  $\mathbb{C}$.

## Source correspondence

* Section 3.3, Maximum Number of Zeros of the Product (`First_article_tex-Ayantu.tex`,
  lines 307–318): Theorem 3.4 and its multiplicity proof.
-/

public section

namespace Papers.arxiv_2503_08105

open Complex InnerProductSpace Polynomial Set
open scoped ComplexConjugate

/-! ### Section 1: Counterexamples to the unadjusted literal hypotheses -/

/-- Counterexample showing that if `f` is holomorphic (`g = 0`) of degree `1`, then a non-constant
holomorphic partner `F` of degree `2` makes `f * F` a non-constant harmonic polynomial whose
harmonic degree is `3 ≠ 2 * 1` in every polynomial representation `(P, Q)`. -/
theorem counterexample_thm34_holomorphic_degree :
    let h : Polynomial ℂ := Polynomial.X
    let g : Polynomial ℂ := 0
    let H : Polynomial ℂ := Polynomial.X ^ 2
    let G : Polynomial ℂ := 0
    harmonicPolyDegree h g = (1 : WithBot ℕ) ∧
      harmonicPolyDegree H G = (2 : WithBot ℕ) ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly h g z = c) ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c) ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z = c) ∧
      InnerProductSpace.HarmonicOnNhd (evalHarmonicPoly h g) Set.univ ∧
      InnerProductSpace.HarmonicOnNhd (evalHarmonicPoly H G) Set.univ ∧
      (∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z =
        evalHarmonicPoly (Polynomial.X ^ 3) 0 z) ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ ∧
      ∀ P Q : Polynomial ℂ,
        (∀ z : ℂ, evalHarmonicPoly P Q z = evalHarmonicPoly h g z * evalHarmonicPoly H G z) →
        harmonicPolyDegree P Q = (3 : WithBot ℕ) ∧
          harmonicPolyDegree P Q ≠ ((2 * 1 : ℕ) : WithBot ℕ) := by
  dsimp only
  have hprod_eq : ∀ z : ℂ,
      evalHarmonicPoly Polynomial.X 0 z * evalHarmonicPoly (Polynomial.X ^ 2) 0 z =
        evalHarmonicPoly (Polynomial.X ^ 3) 0 z := by
    intro z
    simp only [evalHarmonicPoly_apply, Polynomial.eval_X, Polynomial.eval_zero, map_zero,
      add_zero, Polynomial.eval_pow]
    ring
  have hprod_harm : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly Polynomial.X 0 z * evalHarmonicPoly (Polynomial.X ^ 2) 0 z)
      Set.univ := by
    have hfun : (fun z ↦ evalHarmonicPoly Polynomial.X 0 z *
        evalHarmonicPoly (Polynomial.X ^ 2) 0 z) =
        evalHarmonicPoly (Polynomial.X ^ 3) 0 := funext hprod_eq
    rw [hfun]
    exact harmonicOnNhd_evalHarmonicPoly (Polynomial.X ^ 3) 0 Set.univ
  have hf_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly Polynomial.X 0 z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp only [evalHarmonicPoly_apply, Polynomial.eval_X, Polynomial.eval_zero, map_zero,
      add_zero] at h0 h1
    exact one_ne_zero (h1.trans h0.symm)
  have hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly (Polynomial.X ^ 2) 0 z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp only [evalHarmonicPoly_apply, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero, map_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_pow] at h0 h1
    exact one_ne_zero (h1.trans h0.symm)
  have hprod_nc : ¬ ∃ c : ℂ, ∀ z : ℂ,
      evalHarmonicPoly Polynomial.X 0 z * evalHarmonicPoly (Polynomial.X ^ 2) 0 z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [hprod_eq] at h0 h1
    simp only [evalHarmonicPoly_apply, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_zero, map_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, one_pow] at h0 h1
    exact one_ne_zero (h1.trans h0.symm)
  refine ⟨?_, ?_, hf_nc, hF_nc, hprod_nc,
    harmonicOnNhd_evalHarmonicPoly Polynomial.X 0 Set.univ,
    harmonicOnNhd_evalHarmonicPoly (Polynomial.X ^ 2) 0 Set.univ,
    hprod_eq, hprod_harm, ?_⟩
  · rw [harmonicPolyDegree_apply]
    simp
  · rw [harmonicPolyDegree_apply]
    simp
  · intro P Q hPQ
    have hdeg3 : harmonicPolyDegree (Polynomial.X ^ 3) 0 = (3 : WithBot ℕ) := by
      rw [harmonicPolyDegree_apply]
      simp
    have hpos : (0 : WithBot ℕ) < harmonicPolyDegree (Polynomial.X ^ 3) 0 := by
      rw [hdeg3]
      decide
    have heval : ∀ z : ℂ, evalHarmonicPoly (Polynomial.X ^ 3) 0 z = evalHarmonicPoly P Q z :=
      fun z ↦ (hprod_eq z).symm.trans (hPQ z).symm
    have hdeg_eq := (harmonicPolyDegree_eq_of_evalHarmonicPoly_eq hpos heval).2
    have hdegPQ : harmonicPolyDegree P Q = (3 : WithBot ℕ) := hdeg_eq.symm.trans hdeg3
    refine ⟨hdegPQ, ?_⟩
    rw [hdegPQ]
    decide

/-- Counterexample showing that if `f` is holomorphic (`g = 0`) of degree `1`, a non-constant
holomorphic partner `F` can yield a non-constant harmonic product `f * F` with `4 > 2 * 1 ^ 2`
zeros in `ℂ`. -/
theorem counterexample_thm34_holomorphic_zeros :
    let h : Polynomial ℂ := Polynomial.X
    let g : Polynomial ℂ := 0
    let H : Polynomial ℂ := (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3)
    let G : Polynomial ℂ := 0
    harmonicPolyDegree h g = (1 : WithBot ℕ) ∧
      InnerProductSpace.HarmonicOnNhd (evalHarmonicPoly h g) Set.univ ∧
      InnerProductSpace.HarmonicOnNhd (evalHarmonicPoly H G) Set.univ ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c) ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard = 4 ∧
      2 * 1 ^ 2 < {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard := by
  dsimp only
  let H : Polynomial ℂ := (Polynomial.X - 1) * (Polynomial.X - 2) * (Polynomial.X - 3)
  have hprod_eq : (fun z : ℂ ↦ evalHarmonicPoly Polynomial.X 0 z * evalHarmonicPoly H 0 z) =
      evalHarmonicPoly (Polynomial.X * H) 0 := by
    ext z
    simp only [evalHarmonicPoly_apply, Polynomial.eval_zero, map_zero, add_zero,
      Polynomial.eval_mul]
  have hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H 0 z = c := by
    rintro ⟨c, hc⟩
    have h1 := hc 1
    have h0 := hc 0
    simp only [H, evalHarmonicPoly_apply, Polynomial.eval_zero, map_zero, add_zero,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat] at h1 h0
    norm_num at h1 h0
    have heq : (0 : ℂ) = -6 := h1.trans h0.symm
    norm_num at heq
  have hzeros : {z : ℂ | evalHarmonicPoly Polynomial.X 0 z * evalHarmonicPoly H 0 z = 0} =
      ({(0 : ℂ), 1, 2, 3} : Set ℂ) := by
    ext z
    simp only [Set.mem_ofPred_eq, H, evalHarmonicPoly_apply, Polynomial.eval_zero, map_zero,
      add_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat, Set.mem_insert_iff, Set.mem_singleton_iff, mul_eq_zero, sub_eq_zero]
    tauto
  have hcard :
      {z : ℂ | evalHarmonicPoly Polynomial.X 0 z * evalHarmonicPoly H 0 z = 0}.ncard = 4 := by
    rw [hzeros, Set.ncard_insert_of_notMem (by norm_num),
      Set.ncard_insert_of_notMem (by norm_num), Set.ncard_pair (by norm_num)]
  refine ⟨?_, harmonicOnNhd_evalHarmonicPoly Polynomial.X 0 Set.univ,
    harmonicOnNhd_evalHarmonicPoly H 0 Set.univ, ?_, hF_nc, hcard, ?_⟩
  · rw [harmonicPolyDegree_apply]
    simp
  · rw [hprod_eq]
    exact harmonicOnNhd_evalHarmonicPoly (Polynomial.X * H) 0 Set.univ
  · rw [hcard]
    norm_num

/-- Counterexample showing that when `h` and `g` have equal degree (`n = 1`), two non-constant
degree-`1` harmonic polynomials `f(z) = z + conj z` and `F(z) = z - conj z` can have a
non-constant degree-`2` harmonic product `f(z) * F(z) = z ^ 2 - (conj z) ^ 2` whose zero set is
infinite (containing both the real and imaginary axes), refuting any `2 * n ^ 2` zero bound in the
equal-degree case. -/
theorem counterexample_thm34_equal_degree_infinite_zeros :
    let h : Polynomial ℂ := Polynomial.X
    let g : Polynomial ℂ := Polynomial.X
    let H : Polynomial ℂ := Polynomial.X
    let G : Polynomial ℂ := -Polynomial.X
    harmonicPolyDegree h g = (1 : WithBot ℕ) ∧
      harmonicPolyDegree H G = (1 : WithBot ℕ) ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly h g z = c) ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c) ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z = c) ∧
      (∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z =
        evalHarmonicPoly (Polynomial.X ^ 2) (-Polynomial.X ^ 2) z) ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ ∧
      harmonicPolyDegree (Polynomial.X ^ 2) (-Polynomial.X ^ 2) = (2 : WithBot ℕ) ∧
      (∀ x : ℝ, evalHarmonicPoly h g (x : ℂ) * evalHarmonicPoly H G (x : ℂ) = 0) ∧
      (∀ y : ℝ, evalHarmonicPoly h g ((y : ℂ) * Complex.I) *
        evalHarmonicPoly H G ((y : ℂ) * Complex.I) = 0) ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.Infinite := by
  dsimp only
  have hprod_eq : ∀ z : ℂ,
      evalHarmonicPoly Polynomial.X Polynomial.X z *
        evalHarmonicPoly Polynomial.X (-Polynomial.X) z =
        evalHarmonicPoly (Polynomial.X ^ 2) (-Polynomial.X ^ 2) z := by
    intro z
    simp only [evalHarmonicPoly_apply, Polynomial.eval_X, Polynomial.eval_neg,
      Polynomial.eval_pow, map_neg, map_pow]
    ring
  have hprod_harm : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly Polynomial.X Polynomial.X z *
        evalHarmonicPoly Polynomial.X (-Polynomial.X) z) Set.univ := by
    have hfun : (fun z ↦ evalHarmonicPoly Polynomial.X Polynomial.X z *
        evalHarmonicPoly Polynomial.X (-Polynomial.X) z) =
        evalHarmonicPoly (Polynomial.X ^ 2) (-Polynomial.X ^ 2) := funext hprod_eq
    rw [hfun]
    exact harmonicOnNhd_evalHarmonicPoly (Polynomial.X ^ 2) (-Polynomial.X ^ 2) Set.univ
  have hf_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly Polynomial.X Polynomial.X z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    simp only [evalHarmonicPoly_apply, Polynomial.eval_X, map_zero, add_zero, map_one] at h0 h1
    have h2 : (2 : ℂ) = 0 := by linear_combination h1 - h0
    norm_num at h2
  have hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly Polynomial.X (-Polynomial.X) z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have hI := hc Complex.I
    simp only [evalHarmonicPoly_apply, Polynomial.eval_X, Polynomial.eval_neg, map_neg,
      map_zero, neg_zero, add_zero, conj_I] at h0 hI
    have h2I : 2 * Complex.I = 0 := by linear_combination hI - h0
    have him := congrArg Complex.im h2I
    simp at him
  have hprod_nc : ¬ ∃ c : ℂ, ∀ z : ℂ,
      evalHarmonicPoly Polynomial.X Polynomial.X z *
        evalHarmonicPoly Polynomial.X (-Polynomial.X) z = c := by
    rintro ⟨c, hc⟩
    have him0 := congrArg Complex.im (hc 0)
    have him1I := congrArg Complex.im (hc (1 + Complex.I))
    simp only [evalHarmonicPoly_apply, Polynomial.eval_X, Polynomial.eval_neg, map_zero, add_zero,
      zero_mul, Complex.zero_im, map_add, map_one, conj_I] at him0 him1I
    norm_num [sq] at him1I
    linarith
  have hreal_zero : ∀ x : ℝ, evalHarmonicPoly Polynomial.X Polynomial.X (x : ℂ) *
      evalHarmonicPoly Polynomial.X (-Polynomial.X) (x : ℂ) = 0 := by
    intro x
    simp only [evalHarmonicPoly_apply, Polynomial.eval_neg, Polynomial.eval_X, map_neg,
      conj_ofReal, add_neg_cancel, mul_zero]
  have himag_zero : ∀ y : ℝ, evalHarmonicPoly Polynomial.X Polynomial.X ((y : ℂ) * Complex.I) *
      evalHarmonicPoly Polynomial.X (-Polynomial.X) ((y : ℂ) * Complex.I) = 0 := by
    intro y
    simp only [evalHarmonicPoly_apply, Polynomial.eval_X, map_mul, conj_ofReal, conj_I]
    ring
  have hinf : {z : ℂ | evalHarmonicPoly Polynomial.X Polynomial.X z *
      evalHarmonicPoly Polynomial.X (-Polynomial.X) z = 0}.Infinite := by
    have hsub : Set.range ((↑) : ℝ → ℂ) ⊆ {z : ℂ |
        evalHarmonicPoly Polynomial.X Polynomial.X z *
          evalHarmonicPoly Polynomial.X (-Polynomial.X) z = 0} := by
      rintro z ⟨x, rfl⟩
      exact hreal_zero x
    exact (Set.infinite_range_of_injective Complex.ofReal_injective).mono hsub
  refine ⟨?_, ?_, hf_nc, hF_nc, hprod_nc, hprod_eq, hprod_harm, ?_, hreal_zero, himag_zero, hinf⟩
  · rw [harmonicPolyDegree_apply]
    simp
  · rw [harmonicPolyDegree_apply]
    simp
  · rw [harmonicPolyDegree_apply]
    simp

/-! ### Section 2: Degree calculations and explicit partner theorems -/

private lemma not_exists_eqOn_const_eval_of_degree_pos {p : Polynomial ℂ}
    (hp : (0 : WithBot ℕ) < p.degree) :
    ¬ ∃ c : ℂ, Set.EqOn (fun z ↦ p.eval z) (fun _ ↦ c) Set.univ := by
  rintro ⟨c, hc⟩
  have hp_eq : p = Polynomial.C c := by
    refine Polynomial.funext fun z ↦ ?_
    exact (hc (Set.mem_univ z)).trans Polynomial.eval_C.symm
  have hle : p.degree ≤ 0 := hp_eq ▸ Polynomial.degree_C_le
  exact not_lt_of_ge hle hp

/-- Degree of the holomorphic component `C α * h + C β` of a harmonic partner when `h.degree = n`,
`1 ≤ n`, and `α ≠ 0`. -/
theorem partner_holomorphic_degree_eq {h : Polynomial ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hh : h.degree = (n : WithBot ℕ)) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    (Polynomial.C α * h + Polynomial.C β).degree = (n : WithBot ℕ) := by
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero] at hh
    exact WithBot.bot_ne_coe hh
  have hmul : (Polynomial.C α * h).degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_mul, Polynomial.degree_C hα, hh, zero_add]
  have hlt : (Polynomial.C β).degree < (Polynomial.C α * h).degree := by
    rw [hmul]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hn)
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hmul]

/-- Strict degree bound for the co-analytic component `-C (conj α) * g` of a harmonic partner
when `g.degree < n`. -/
theorem partner_antiholomorphic_degree_lt {g : Polynomial ℂ} {n : ℕ}
    (hmn : g.degree < (n : WithBot ℕ)) (α : ℂ) :
    (-Polynomial.C (starRingEnd ℂ α) * g).degree < (n : WithBot ℕ) := by
  have hc_le : (-Polynomial.C (starRingEnd ℂ α)).degree ≤ 0 := by
    rw [← map_neg]
    exact Polynomial.degree_C_le
  have hle : (-Polynomial.C (starRingEnd ℂ α) * g).degree ≤ g.degree := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    exact (add_le_add hc_le le_rfl).trans_eq (zero_add g.degree)
  exact hle.trans_lt hmn

/-- Degree of the holomorphic component `C α * h ^ 2 + C β * h` of a harmonic product when
`h.degree = n`, `1 ≤ n`, and `α ≠ 0`. -/
theorem partner_product_holomorphic_degree_eq {h : Polynomial ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hh : h.degree = (n : WithBot ℕ)) {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    (Polynomial.C α * h ^ 2 + Polynomial.C β * h).degree = ((2 * n : ℕ) : WithBot ℕ) := by
  have hsq : (h ^ 2).degree = ((2 * n : ℕ) : WithBot ℕ) := by
    rw [sq, Polynomial.degree_mul, hh]
    exact_mod_cast (two_mul n).symm
  have hlead : (Polynomial.C α * h ^ 2).degree = ((2 * n : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, Polynomial.degree_C hα, hsq, zero_add]
  have htail : (Polynomial.C β * h).degree ≤ (n : WithBot ℕ) := by
    refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [hh]
    exact (add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add _)
  have hlt : (Polynomial.C β * h).degree < (Polynomial.C α * h ^ 2).degree := by
    rw [hlead]
    exact lt_of_le_of_lt htail (by exact_mod_cast (by omega : n < 2 * n))
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hlead]

/-- Strict degree bound for the co-analytic component `-C (conj α) * g ^ 2 + C (conj β) * g` of
a harmonic product when `g.degree < n`. -/
theorem partner_product_antiholomorphic_degree_lt {g : Polynomial ℂ} {n : ℕ}
    (hmn : g.degree < (n : WithBot ℕ)) (α β : ℂ) :
    (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g).degree <
      ((2 * n : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne g 0 with rfl | hg_ne
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Polynomial.degree_zero]
    exact lt_of_lt_of_le (by decide : (⊥ : WithBot ℕ) < 0) (Nat.cast_nonneg (2 * n))
  · let m : ℕ := g.natDegree
    have hg_deg : g.degree = (m : WithBot ℕ) := Polynomial.degree_eq_natDegree hg_ne
    have hmn_nat : m < n := by
      rw [hg_deg] at hmn
      exact_mod_cast hmn
    have hdeg1 : (-Polynomial.C (starRingEnd ℂ α) * g ^ 2).degree ≤ ((2 * m : ℕ) : WithBot ℕ) := by
      have hc : (-Polynomial.C (starRingEnd ℂ α)).degree ≤ 0 := by
        rw [← map_neg]
        exact Polynomial.degree_C_le
      have hsq : (g ^ 2).degree ≤ ((2 * m : ℕ) : WithBot ℕ) := by
        rw [sq]
        refine (Polynomial.degree_mul_le _ _).trans ?_
        rw [hg_deg]
        exact_mod_cast (two_mul m).symm.le
      refine (Polynomial.degree_mul_le _ _).trans ?_
      exact (add_le_add hc hsq).trans_eq (zero_add _)
    have hdeg2 : (Polynomial.C (starRingEnd ℂ β) * g).degree ≤ (m : WithBot ℕ) := by
      refine (Polynomial.degree_mul_le _ _).trans ?_
      rw [hg_deg]
      exact (add_le_add Polynomial.degree_C_le le_rfl).trans_eq (zero_add _)
    have hmax : max ((-Polynomial.C (starRingEnd ℂ α) * g ^ 2).degree)
        ((Polynomial.C (starRingEnd ℂ β) * g).degree) < ((2 * n : ℕ) : WithBot ℕ) := by
      refine max_lt (hdeg1.trans_lt (by exact_mod_cast (by omega : 2 * m < 2 * n)))
        (hdeg2.trans_lt (by exact_mod_cast (by omega : m < 2 * n)))
    exact (Polynomial.degree_add_le _ _).trans_lt hmax

private lemma evalHarmonicPoly_mul_partner (h g : Polynomial ℂ) (α β z : ℂ) :
    evalHarmonicPoly h g z *
        evalHarmonicPoly (Polynomial.C α * h + Polynomial.C β)
          (-Polynomial.C (starRingEnd ℂ α) * g) z =
      evalHarmonicPoly (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
        (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) z := by
  simp only [evalHarmonicPoly_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
    Polynomial.eval_C, Polynomial.eval_pow, map_add, map_mul, map_neg, map_pow, conj_conj]
  ring

/-- Explicit partner form of the harmonic product degree and zero bound: for `1 ≤ n`,
`h.degree = n`, `g.degree < n` (allowing `g = 0` or constant `g`), `α ≠ 0`, and `β : ℂ`, setting
`H = C α * h + C β` and `G = -C (conj α) * g` gives a degree-`n` harmonic partner `H + conj G`
whose product with `h + conj g` is a harmonic polynomial of degree `2 * n` with finitely many zeros
of cardinality at most `2 * n ^ 2`. -/
theorem partner_harmonicPoly_degree_and_ncard_zeros_le {h g : Polynomial ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ))
    {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    let H : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
    let G : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
    let P : Polynomial ℂ := Polynomial.C α * h ^ 2 + Polynomial.C β * h
    let Q : Polynomial ℂ :=
      -Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g
    harmonicPolyDegree H G = (n : WithBot ℕ) ∧
      (∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z = evalHarmonicPoly P Q z) ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ ∧
      harmonicPolyDegree P Q = ((2 * n : ℕ) : WithBot ℕ) ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.Finite ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard ≤ 2 * n ^ 2 := by
  dsimp only
  let H : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
  let G : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
  let P : Polynomial ℂ := Polynomial.C α * h ^ 2 + Polynomial.C β * h
  let Q : Polynomial ℂ :=
    -Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g
  have hH_deg : H.degree = (n : WithBot ℕ) := partner_holomorphic_degree_eq hn hh hα β
  have hG_lt : G.degree < (n : WithBot ℕ) := partner_antiholomorphic_degree_lt hmn α
  have hdeg_HG : harmonicPolyDegree H G = (n : WithBot ℕ) := by
    rw [harmonicPolyDegree_apply, hH_deg, max_eq_left hG_lt.le]
  have hP_deg : P.degree = ((2 * n : ℕ) : WithBot ℕ) :=
    partner_product_holomorphic_degree_eq hn hh hα β
  have hQ_lt : Q.degree < ((2 * n : ℕ) : WithBot ℕ) :=
    partner_product_antiholomorphic_degree_lt hmn α β
  have hdeg_PQ : harmonicPolyDegree P Q = ((2 * n : ℕ) : WithBot ℕ) := by
    rw [harmonicPolyDegree_apply, hP_deg, max_eq_left hQ_lt.le]
  have hmul : ∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z = evalHarmonicPoly P Q z :=
    evalHarmonicPoly_mul_partner h g α β
  have hharm : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ := by
    have hfun : (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) =
        evalHarmonicPoly P Q := funext hmul
    rw [hfun]
    exact harmonicOnNhd_evalHarmonicPoly P Q Set.univ
  have hunion : {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0} =
      {z : ℂ | evalHarmonicPoly h g z = 0} ∪ {z : ℂ | evalHarmonicPoly H G z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, mul_eq_zero]
  have hfin1 : {z : ℂ | evalHarmonicPoly h g z = 0}.Finite := wilmshurst_zeros_finite hh hmn
  have hfin2 : {z : ℂ | evalHarmonicPoly H G z = 0}.Finite := wilmshurst_zeros_finite hH_deg hG_lt
  have hfin : {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.Finite := by
    rw [hunion]
    exact hfin1.union hfin2
  have hcard1 : {z : ℂ | evalHarmonicPoly h g z = 0}.ncard ≤ n ^ 2 :=
    wilmshurst_ncard_zeros_le hh hmn
  have hcard2 : {z : ℂ | evalHarmonicPoly H G z = 0}.ncard ≤ n ^ 2 :=
    wilmshurst_ncard_zeros_le hH_deg hG_lt
  have hcard : {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard ≤ 2 * n ^ 2 := by
    rw [hunion]
    exact (Set.ncard_union_le _ _).trans (by omega)
  exact ⟨hdeg_HG, hmul, hharm, hdeg_PQ, hfin, hcard⟩

/-- Multiplicity-counted harmonic product zero bound in the explicit partner form: for `1 ≤ n`,
`h.degree = n`, `g.degree < n`, `α ≠ 0`, and `β : ℂ`, the sum of `harmonicPolyZeroOrder` over all
zeros of `h + conj g` plus the sum of `harmonicPolyZeroOrder` over all zeros of its partner
`H + conj G` (`H = C α * h + C β`, `G = -C (conj α) * g`) is at most `2 * n ^ 2`. -/
theorem partner_harmonicPoly_sum_zeroOrder_le {h g : Polynomial ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ))
    {α : ℂ} (hα : α ≠ 0) (β : ℂ) :
    let H : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
    let G : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
    (∑ z ∈ (wilmshurst_zeros_finite hh hmn).toFinset, harmonicPolyZeroOrder h g z) +
      (∑ z ∈ (wilmshurst_zeros_finite (partner_holomorphic_degree_eq hn hh hα β)
        (partner_antiholomorphic_degree_lt hmn α)).toFinset,
        harmonicPolyZeroOrder H G z) ≤ 2 * n ^ 2 := by
  dsimp only
  have h1 := wilmshurst_sum_zeroOrder_le hh hmn
  have h2 := wilmshurst_sum_zeroOrder_le (partner_holomorphic_degree_eq hn hh hα β)
    (partner_antiholomorphic_degree_lt hmn α)
  omega

private lemma harmonicPolyZeroOrder_of_degree_le_zero {p q : Polynomial ℂ}
    (hq : q.degree ≤ 0) (z₀ : ℂ) :
    harmonicPolyZeroOrder p q z₀ =
      (p + Polynomial.C (starRingEnd ℂ (q.eval 0))).rootMultiplicity z₀ := by
  by_cases hz₀ : evalHarmonicPoly p q z₀ = 0
  · rw [harmonicPolyZeroOrder_def, ite_eq_left hz₀, ite_eq_left hq]
  · rw [harmonicPolyZeroOrder_eq_zero_of_ne_zero hz₀]
    symm
    refine Polynomial.rootMultiplicity_eq_zero fun hroot ↦ hz₀ ?_
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_degree_le_zero hq
    rw [Polynomial.IsRoot.def, hqC, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_C] at hroot
    rwa [evalHarmonicPoly_apply, hqC, Polynomial.eval_C]

private lemma harmonicPolyZeroOrder_of_degree_pos {p q : Polynomial ℂ}
    (hp : (0 : WithBot ℕ) < p.degree) (hq : (0 : WithBot ℕ) < q.degree)
    {z₀ : ℂ} (hz₀ : evalHarmonicPoly p q z₀ = 0) :
    harmonicPolyZeroOrder p q z₀ =
      min ((p - Polynomial.C (p.eval z₀)).rootMultiplicity z₀)
        ((q - Polynomial.C (q.eval z₀)).rootMultiplicity z₀) := by
  rw [harmonicPolyZeroOrder_def, ite_eq_left hz₀, ite_eq_right (not_le_of_gt hq),
    ite_eq_right (not_le_of_gt hp)]

private lemma rootMultiplicity_C_mul {c : ℂ} (hc : c ≠ 0) (p : Polynomial ℂ) (z₀ : ℂ) :
    (Polynomial.C c * p).rootMultiplicity z₀ = p.rootMultiplicity z₀ := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hmul_ne : Polynomial.C c * p ≠ 0 := mul_ne_zero (mt Polynomial.C_eq_zero.mp hc) hp
    rw [Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_C, zero_add]

private lemma rootMultiplicity_quad_sub_eval {p : Polynomial ℂ}
    (hp : (0 : WithBot ℕ) < p.degree) {a b : ℂ} (ha : a ≠ 0) (z₀ : ℂ) :
    ((Polynomial.C a * p ^ 2 + Polynomial.C b * p) -
      Polynomial.C ((Polynomial.C a * p ^ 2 + Polynomial.C b * p).eval z₀)).rootMultiplicity z₀ =
      if 2 * a * p.eval z₀ + b = 0 then
        2 * (p - Polynomial.C (p.eval z₀)).rootMultiplicity z₀
      else
        (p - Polynomial.C (p.eval z₀)).rootMultiplicity z₀ := by
  let Δp : Polynomial ℂ := p - Polynomial.C (p.eval z₀)
  have hΔp_ne : Δp ≠ 0 := fun h0 ↦
    not_lt_of_ge ((sub_eq_zero.mp h0) ▸ Polynomial.degree_C_le) hp
  have hfac : (Polynomial.C a * p ^ 2 + Polynomial.C b * p) -
      Polynomial.C ((Polynomial.C a * p ^ 2 + Polynomial.C b * p).eval z₀) =
      Δp * (Polynomial.C (2 * a * p.eval z₀ + b) + Polynomial.C a * Δp) := by
    simp only [Δp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hfac]
  by_cases hc : 2 * a * p.eval z₀ + b = 0
  · rw [ite_eq_left hc, hc, map_zero, zero_add]
    have hrew : Δp * (Polynomial.C a * Δp) = Polynomial.C a * (Δp * Δp) := by ring
    rw [hrew, rootMultiplicity_C_mul ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hΔp_ne hΔp_ne), two_mul]
  · rw [ite_eq_right hc]
    let S : Polynomial ℂ := Polynomial.C (2 * a * p.eval z₀ + b) + Polynomial.C a * Δp
    have hS_eval : S.eval z₀ = 2 * a * p.eval z₀ + b := by simp [S, Δp]
    have hS_ne : S ≠ 0 := fun h0 ↦ hc (by rw [← hS_eval, h0, Polynomial.eval_zero])
    have hS_rm : S.rootMultiplicity z₀ = 0 :=
      Polynomial.rootMultiplicity_eq_zero fun hroot ↦ hc (hS_eval ▸ hroot)
    change (Δp * S).rootMultiplicity z₀ = Δp.rootMultiplicity z₀
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hΔp_ne hS_ne), hS_rm, add_zero]

/-- Pointwise additivity of harmonic vanishing order for an explicit harmonic product partner: for
`1 ≤ n`, `h.degree = n`, any `g : Polynomial ℂ`, `α ≠ 0`, `β : ℂ`, and every `z₀ : ℂ`, the harmonic
zero order of `(C α * h ^ 2 + C β * h) + conj (-C (conj α) * g ^ 2 + C (conj β) * g)` at `z₀`
equals the sum of the harmonic zero orders of `h + conj g` and its partner
`(C α * h + C β) + conj (-C (conj α) * g)` at `z₀`. -/
theorem partner_product_harmonicPolyZeroOrder_eq_add {h g : Polynomial ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hh : h.degree = (n : WithBot ℕ))
    {α β : ℂ} (hα : α ≠ 0) (z₀ : ℂ) :
    harmonicPolyZeroOrder
        (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
        (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) z₀ =
      harmonicPolyZeroOrder h g z₀ +
        harmonicPolyZeroOrder (Polynomial.C α * h + Polynomial.C β)
          (-Polynomial.C (starRingEnd ℂ α) * g) z₀ := by
  let H : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
  let G : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
  let P₀ : Polynomial ℂ := Polynomial.C α * h ^ 2 + Polynomial.C β * h
  let Q₀ : Polynomial ℂ :=
    -Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g
  have hh_pos : (0 : WithBot ℕ) < h.degree := by
    rw [hh]
    exact_mod_cast (by omega : 0 < n)
  have hH_deg : H.degree = (n : WithBot ℕ) := partner_holomorphic_degree_eq hn hh hα β
  have hH_pos : (0 : WithBot ℕ) < H.degree := by
    rw [hH_deg]
    exact_mod_cast (by omega : 0 < n)
  by_cases hg0 : g.degree ≤ 0
  · have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_degree_le_zero hg0
    have hG0 : G.degree ≤ 0 := by
      dsimp only [G]
      rw [hgC, ← map_neg, ← map_mul]
      exact Polynomial.degree_C_le
    have hQ₀0 : Q₀.degree ≤ 0 := by
      dsimp only [Q₀]
      rw [hgC, ← map_neg, ← map_pow, ← map_mul, ← map_mul, ← map_add]
      exact Polynomial.degree_C_le
    rw [harmonicPolyZeroOrder_of_degree_le_zero hQ₀0,
      harmonicPolyZeroOrder_of_degree_le_zero hg0,
      harmonicPolyZeroOrder_of_degree_le_zero hG0]
    have hfac : P₀ + Polynomial.C (starRingEnd ℂ (Q₀.eval 0)) =
        (h + Polynomial.C (starRingEnd ℂ (g.eval 0))) *
          (H + Polynomial.C (starRingEnd ℂ (G.eval 0))) := by
      simp only [P₀, Q₀, H, G, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_pow, Polynomial.eval_C, map_add, map_mul, map_neg, map_pow, conj_conj]
      ring
    have hf₁_ne : h + Polynomial.C (starRingEnd ℂ (g.eval 0)) ≠ 0 := fun h0 ↦ by
      have hdeg := Polynomial.degree_add_C hh_pos (a := starRingEnd ℂ (g.eval 0))
      rw [h0, Polynomial.degree_zero] at hdeg
      exact not_lt_of_ge bot_le (hdeg ▸ hh_pos)
    have hf₂_ne : H + Polynomial.C (starRingEnd ℂ (G.eval 0)) ≠ 0 := fun h0 ↦ by
      have hdeg := Polynomial.degree_add_C hH_pos (a := starRingEnd ℂ (G.eval 0))
      rw [h0, Polynomial.degree_zero] at hdeg
      exact not_lt_of_ge bot_le (hdeg ▸ hH_pos)
    rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hf₁_ne hf₂_ne)]
  · push Not at hg0
    have hmul : evalHarmonicPoly h g z₀ * evalHarmonicPoly H G z₀ = evalHarmonicPoly P₀ Q₀ z₀ :=
      evalHarmonicPoly_mul_partner h g α β z₀
    by_cases hPQ0 : evalHarmonicPoly P₀ Q₀ z₀ = 0
    · have hα_conj_ne : -starRingEnd ℂ α ≠ 0 :=
        neg_ne_zero.mpr ((map_ne_zero (starRingEnd ℂ)).mpr hα)
      have hG_pos : (0 : WithBot ℕ) < G.degree := by
        have hG_eq : G = Polynomial.C (-starRingEnd ℂ α) * g := by simp [G]
        rw [hG_eq, Polynomial.degree_mul, Polynomial.degree_C hα_conj_ne, zero_add]
        exact hg0
      have hP₀_pos : (0 : WithBot ℕ) < P₀.degree := by
        rw [partner_product_holomorphic_degree_eq hn hh hα β]
        exact_mod_cast (by omega : 0 < 2 * n)
      have hQ_eq : Q₀ = Polynomial.C (-starRingEnd ℂ α) * g ^ 2 +
          Polynomial.C (starRingEnd ℂ β) * g := by simp [Q₀]
      have hQ₀_pos : (0 : WithBot ℕ) < Q₀.degree := by
        have hg_ne : g ≠ 0 := Polynomial.ne_zero_of_degree_gt hg0
        let m : ℕ := g.natDegree
        have hg_deg : g.degree = (m : WithBot ℕ) := Polynomial.degree_eq_natDegree hg_ne
        have hm_pos : 1 ≤ m := by rw [hg_deg] at hg0; exact_mod_cast hg0
        rw [hQ_eq, partner_product_holomorphic_degree_eq hm_pos hg_deg hα_conj_ne (starRingEnd ℂ β)]
        exact_mod_cast (by omega : 0 < 2 * m)
      let p : ℕ := (h - Polynomial.C (h.eval z₀)).rootMultiplicity z₀
      let q : ℕ := (g - Polynomial.C (g.eval z₀)).rootMultiplicity z₀
      let u : ℂ := evalHarmonicPoly h g z₀
      let v : ℂ := evalHarmonicPoly H G z₀
      have hP_rm : (P₀ - Polynomial.C (P₀.eval z₀)).rootMultiplicity z₀ =
          if 2 * α * h.eval z₀ + β = 0 then 2 * p else p :=
        rootMultiplicity_quad_sub_eval hh_pos hα z₀
      have hQ_rm : (Q₀ - Polynomial.C (Q₀.eval z₀)).rootMultiplicity z₀ =
          if 2 * (-starRingEnd ℂ α) * g.eval z₀ + starRingEnd ℂ β = 0 then 2 * q else q := by
        rw [hQ_eq]
        exact rootMultiplicity_quad_sub_eval hg0 hα_conj_ne z₀
      have hHG_rm : v = 0 → harmonicPolyZeroOrder H G z₀ = min p q := fun hv0 ↦ by
        rw [harmonicPolyZeroOrder_of_degree_pos hH_pos hG_pos hv0]
        have hH_sub : H - Polynomial.C (H.eval z₀) =
            Polynomial.C α * (h - Polynomial.C (h.eval z₀)) := by
          simp only [H, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, map_add,
            map_mul]
          ring
        have hG_sub : G - Polynomial.C (G.eval z₀) =
            Polynomial.C (-starRingEnd ℂ α) * (g - Polynomial.C (g.eval z₀)) := by
          simp only [G, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, map_mul,
            map_neg]
          ring
        rw [hH_sub, hG_sub, rootMultiplicity_C_mul hα, rootMultiplicity_C_mul hα_conj_ne]
      have hc₁ : 2 * α * h.eval z₀ + β = α * u + v := by
        simp only [u, v, H, G, evalHarmonicPoly_apply, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C, map_mul, map_neg, conj_conj]
        ring
      have hc₂ : 2 * (-starRingEnd ℂ α) * g.eval z₀ + starRingEnd ℂ β =
          starRingEnd ℂ (v - α * u) := by
        simp only [u, v, H, G, evalHarmonicPoly_apply, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_neg, Polynomial.eval_C, map_add, map_sub, map_mul, map_neg, conj_conj]
        ring
      change harmonicPolyZeroOrder P₀ Q₀ z₀ =
        harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀
      rw [harmonicPolyZeroOrder_of_degree_pos hP₀_pos hQ₀_pos hPQ0, hP_rm, hQ_rm, hc₁, hc₂]
      by_cases hu0 : u = 0
      · by_cases hv0 : v = 0
        · have hc₁0 : α * u + v = 0 := by simp [hu0, hv0]
          have hc₂0 : starRingEnd ℂ (v - α * u) = 0 := by simp [hu0, hv0]
          rw [ite_eq_left hc₁0, ite_eq_left hc₂0,
            harmonicPolyZeroOrder_of_degree_pos hh_pos hg0 hu0, hHG_rm hv0]
          change min (2 * p) (2 * q) = min p q + min p q
          omega
        · have hc₁_ne : α * u + v ≠ 0 := by simpa [hu0] using hv0
          have hc₂_ne : starRingEnd ℂ (v - α * u) ≠ 0 := by
            simpa [hu0] using (map_ne_zero (starRingEnd ℂ)).mpr hv0
          rw [ite_eq_right hc₁_ne, ite_eq_right hc₂_ne,
            harmonicPolyZeroOrder_of_degree_pos hh_pos hg0 hu0,
            harmonicPolyZeroOrder_eq_zero_of_ne_zero hv0, add_zero]
      · have hv0 : v = 0 := (mul_eq_zero.mp (hmul.trans hPQ0)).resolve_left hu0
        have hc₁_ne : α * u + v ≠ 0 := by simpa [hv0] using mul_ne_zero hα hu0
        have hc₂_ne : starRingEnd ℂ (v - α * u) ≠ 0 := by
          simpa [hv0] using (map_ne_zero (starRingEnd ℂ)).mpr (mul_ne_zero hα hu0)
        rw [ite_eq_right hc₁_ne, ite_eq_right hc₂_ne,
          harmonicPolyZeroOrder_eq_zero_of_ne_zero hu0, hHG_rm hv0, zero_add]
    · have hu_ne : evalHarmonicPoly h g z₀ ≠ 0 := fun hu0 ↦
        hPQ0 (by rw [← hmul, hu0, zero_mul])
      have hv_ne : evalHarmonicPoly H G z₀ ≠ 0 := fun hv0 ↦
        hPQ0 (by rw [← hmul, hv0, mul_zero])
      rw [harmonicPolyZeroOrder_eq_zero_of_ne_zero hPQ0,
        harmonicPolyZeroOrder_eq_zero_of_ne_zero hu_ne,
        harmonicPolyZeroOrder_eq_zero_of_ne_zero hv_ne, add_zero]

private lemma sum_zeroOrder_eq_add_of_eval_eq_mul {h g H G P Q : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ))
    (hH : H.degree = (n : WithBot ℕ)) (hG : G.degree < (n : WithBot ℕ))
    (heval : ∀ z : ℂ, evalHarmonicPoly P Q z = evalHarmonicPoly h g z * evalHarmonicPoly H G z)
    (hadd : ∀ z₀ : ℂ,
      harmonicPolyZeroOrder P Q z₀ = harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀)
    (hfin : {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite) :
    (∑ z ∈ hfin.toFinset, harmonicPolyZeroOrder P Q z) =
      (∑ z ∈ (wilmshurst_zeros_finite hh hmn).toFinset, harmonicPolyZeroOrder h g z) +
        (∑ z ∈ (wilmshurst_zeros_finite hH hG).toFinset, harmonicPolyZeroOrder H G z) := by
  let Z := hfin.toFinset
  let Z₁ := (wilmshurst_zeros_finite hh hmn).toFinset
  let Z₂ := (wilmshurst_zeros_finite hH hG).toFinset
  have hsub₁ : Z₁ ⊆ Z := fun z hz ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, heval z]
    exact mul_eq_zero_of_left ((Set.Finite.mem_toFinset _).mp hz) _
  have hsub₂ : Z₂ ⊆ Z := fun z hz ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, heval z]
    exact mul_eq_zero_of_right _ ((Set.Finite.mem_toFinset _).mp hz)
  have hsum₁ : (∑ z ∈ Z, harmonicPolyZeroOrder h g z) =
      ∑ z ∈ Z₁, harmonicPolyZeroOrder h g z :=
    (Finset.sum_subset hsub₁ fun z _ hz₁ ↦
      harmonicPolyZeroOrder_eq_zero_of_ne_zero fun hz0 ↦
        hz₁ ((Set.Finite.mem_toFinset _).mpr hz0)).symm
  have hsum₂ : (∑ z ∈ Z, harmonicPolyZeroOrder H G z) =
      ∑ z ∈ Z₂, harmonicPolyZeroOrder H G z :=
    (Finset.sum_subset hsub₂ fun z _ hz₂ ↦
      harmonicPolyZeroOrder_eq_zero_of_ne_zero fun hz0 ↦
        hz₂ ((Set.Finite.mem_toFinset _).mpr hz0)).symm
  calc
    (∑ z ∈ Z, harmonicPolyZeroOrder P Q z) =
        ∑ z ∈ Z, (harmonicPolyZeroOrder h g z + harmonicPolyZeroOrder H G z) :=
      Finset.sum_congr rfl fun z _ ↦ hadd z
    _ = (∑ z ∈ Z, harmonicPolyZeroOrder h g z) +
          (∑ z ∈ Z, harmonicPolyZeroOrder H G z) := Finset.sum_add_distrib
    _ = (∑ z ∈ Z₁, harmonicPolyZeroOrder h g z) +
          (∑ z ∈ Z₂, harmonicPolyZeroOrder H G z) := by rw [hsum₁, hsum₂]

/-- Decomposition-invariant product multiplicity bound for explicit harmonic partners: for `1 ≤ n`,
`h.degree = n`, `g.degree < n`, `α ≠ 0`, `β : ℂ`, and any polynomial pair `(P, Q)` representing the
product `(h + conj g) * ((C α * h + C β) + conj (-C (conj α) * g))` everywhere on `ℂ`, the product
zero set `{z : ℂ | evalHarmonicPoly P Q z = 0}` is finite, `harmonicPolyZeroOrder P Q z₀` equals
the sum of the factors' harmonic zero orders at every `z₀ : ℂ`, and the sum of
`harmonicPolyZeroOrder P Q z` over all zeros of `evalHarmonicPoly P Q` is at most `2 * n ^ 2`. -/
theorem partner_product_sum_zeroOrder_le {h g P Q : Polynomial ℂ} {n : ℕ}
    (hn : 1 ≤ n) (hh : h.degree = (n : WithBot ℕ)) (hmn : g.degree < (n : WithBot ℕ))
    {α β : ℂ} (hα : α ≠ 0)
    (heval : ∀ z : ℂ, evalHarmonicPoly P Q z =
      evalHarmonicPoly h g z *
        evalHarmonicPoly (Polynomial.C α * h + Polynomial.C β)
          (-Polynomial.C (starRingEnd ℂ α) * g) z) :
    let H : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
    let G : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
    {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite ∧
      (∀ z₀ : ℂ,
        harmonicPolyZeroOrder P Q z₀ =
          harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀) ∧
      ∀ hfin : {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite,
        (∑ z ∈ hfin.toFinset, harmonicPolyZeroOrder P Q z) ≤ 2 * n ^ 2 := by
  dsimp only
  let H : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
  let G : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
  let P₀ : Polynomial ℂ := Polynomial.C α * h ^ 2 + Polynomial.C β * h
  let Q₀ : Polynomial ℂ :=
    -Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g
  have hPQ₀ : ∀ z : ℂ, evalHarmonicPoly P Q z = evalHarmonicPoly P₀ Q₀ z := fun z ↦
    (heval z).trans (evalHarmonicPoly_mul_partner h g α β z)
  have hadd : ∀ z₀ : ℂ,
      harmonicPolyZeroOrder P Q z₀ =
        harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀ := fun z₀ ↦
    (harmonicPolyZeroOrder_eq_of_evalHarmonicPoly_eq hPQ₀ z₀).trans
      (partner_product_harmonicPolyZeroOrder_eq_add hn hh hα z₀)
  have hset_eq : {z : ℂ | evalHarmonicPoly P Q z = 0} =
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, heval z]
    rfl
  have hfin_PQ : {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite := by
    rw [hset_eq]
    exact (partner_harmonicPoly_degree_and_ncard_zeros_le hn hh hmn hα β).2.2.2.2.1
  refine ⟨hfin_PQ, hadd, fun hfin ↦ ?_⟩
  rw [sum_zeroOrder_eq_add_of_eval_eq_mul hh hmn (partner_holomorphic_degree_eq hn hh hα β)
    (partner_antiholomorphic_degree_lt hmn α) heval hadd hfin]
  exact partner_harmonicPoly_sum_zeroOrder_le hn hh hmn hα β

/-! ### Section 3: Intrinsic sharp classification, degree `2n`, and `2n ^ 2` zero bound -/

/-- Intrinsic sharp harmonic polynomial product theorem (analytic-dominant regime): if `h, g, H, G`
are complex polynomials with `h.degree = n`, `0 < g.degree < n`, `F = H + conj G` non-constant,
and `f * F` harmonic on `Set.univ` (where `f = h + conj g`), then there exist `α ≠ 0` and `β : ℂ`
such that `F = α * (h - conj g) + β`, `f * F` represents the harmonic polynomial
`(C α * h ^ 2 + C β * h) + conj (-C (conj α) * g ^ 2 + C (conj β) * g)` of exact harmonic degree
`2 * n`, and `{z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}` is finite of
cardinality at most `2 * n ^ 2`. -/
theorem harmonicPoly_mul_degree_and_ncard_zeros_le {h g H G : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg_pos : (0 : WithBot ℕ) < g.degree)
    (hmn : g.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ) :
    (∃ α β : ℂ, α ≠ 0 ∧
      (∀ z : ℂ, evalHarmonicPoly H G z = α * (h.eval z - starRingEnd ℂ (g.eval z)) + β) ∧
      (∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z =
        evalHarmonicPoly (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
          (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) z) ∧
      harmonicPolyDegree (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
        (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) =
          ((2 * n : ℕ) : WithBot ℕ)) ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.Finite ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard ≤ 2 * n ^ 2 := by
  have hh_pos : (0 : WithBot ℕ) < h.degree := by
    rw [hh]
    exact hg_pos.trans hmn
  have hn_pos : 1 ≤ n := by
    have h0 : (0 : WithBot ℕ) < (n : WithBot ℕ) := hg_pos.trans hmn
    exact Nat.succ_le_of_lt (by exact_mod_cast h0)
  have hprod_decomp : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ (h.eval z + starRingEnd ℂ (g.eval z)) *
        (H.eval z + starRingEnd ℂ (G.eval z))) Set.univ := fun z hz ↦ by
    have heq : (fun w ↦ (h.eval w + starRingEnd ℂ (g.eval w)) *
          (H.eval w + starRingEnd ℂ (G.eval w))) =
        fun w ↦ evalHarmonicPoly h g w * evalHarmonicPoly H G w := by
      ext w
      simp [evalHarmonicPoly_apply]
    rw [heq]
    exact hprod z hz
  obtain ⟨α, β, hF_eq⟩ := (harmonicOnNhd_mul_add_conj_nonconst_iff isOpen_univ isConnected_univ
    (analyticOnNhd_eval h Set.univ) (analyticOnNhd_eval g Set.univ)
    (analyticOnNhd_eval H Set.univ) (analyticOnNhd_eval G Set.univ)
    (not_exists_eqOn_const_eval_of_degree_pos hh_pos)
    (not_exists_eqOn_const_eval_of_degree_pos hg_pos)).mp hprod_decomp
  have hF_eval : ∀ z : ℂ,
      evalHarmonicPoly H G z = α * (h.eval z - starRingEnd ℂ (g.eval z)) + β := fun z ↦ by
    rw [evalHarmonicPoly_apply]
    exact hF_eq z (Set.mem_univ z)
  have hα_ne : α ≠ 0 := by
    intro hα0
    refine hF_nc ⟨β, fun z ↦ ?_⟩
    rw [hF_eval z, hα0, zero_mul, zero_add]
  let H' : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
  let G' : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
  have hFG' : ∀ z : ℂ, evalHarmonicPoly H G z = evalHarmonicPoly H' G' z := by
    intro z
    rw [hF_eval z, evalHarmonicPoly_apply]
    simp only [H', G', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, map_mul, map_neg, conj_conj]
    ring
  obtain ⟨_, hmul', _, hdeg_PQ, hfin', hcard'⟩ :=
    partner_harmonicPoly_degree_and_ncard_zeros_le hn_pos hh hmn hα_ne β
  have hmul : ∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z =
      evalHarmonicPoly (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
        (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) z := by
    intro z
    rw [hFG' z]
    exact hmul' z
  have hset_eq : {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0} =
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H' G' z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, hFG' z]
  refine ⟨⟨α, β, hα_ne, hF_eval, hmul, hdeg_PQ⟩, ?_, ?_⟩
  · rwa [hset_eq]
  · rwa [hset_eq]

/-- Decomposition-independence of the harmonic product degree: under the hypotheses of
`harmonicPoly_mul_degree_and_ncard_zeros_le`, every polynomial pair `(P, Q)` representing `f * F`
everywhere on `ℂ` has `harmonicPolyDegree P Q = 2 * n`. -/
theorem harmonicPolyDegree_eq_two_mul_of_evalHarmonicPoly_eq_mul
    {h g H G P Q : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg_pos : (0 : WithBot ℕ) < g.degree)
    (hmn : g.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ)
    (heval : ∀ z : ℂ, evalHarmonicPoly P Q z = evalHarmonicPoly h g z * evalHarmonicPoly H G z) :
    harmonicPolyDegree P Q = ((2 * n : ℕ) : WithBot ℕ) := by
  obtain ⟨⟨α, β, _, _, hmul, hdeg⟩, _, _⟩ :=
    harmonicPoly_mul_degree_and_ncard_zeros_le hh hg_pos hmn hF_nc hprod
  let P₀ : Polynomial ℂ := Polynomial.C α * h ^ 2 + Polynomial.C β * h
  let Q₀ : Polynomial ℂ :=
    -Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g
  have hn_pos : 0 < n := by
    have h0 : (0 : WithBot ℕ) < (n : WithBot ℕ) := hg_pos.trans hmn
    exact_mod_cast h0
  have hpos : (0 : WithBot ℕ) < harmonicPolyDegree P₀ Q₀ := by
    rw [hdeg]
    exact_mod_cast (by omega : 0 < 2 * n)
  have heq : ∀ z : ℂ, evalHarmonicPoly P₀ Q₀ z = evalHarmonicPoly P Q z :=
    fun z ↦ (hmul z).symm.trans (heval z).symm
  exact (harmonicPolyDegree_eq_of_evalHarmonicPoly_eq hpos heq).2.symm.trans hdeg

/-- Under the hypotheses of `harmonicPoly_mul_degree_and_ncard_zeros_le`, the partner's original
polynomial decomposition `(H, G)` also satisfies `H.degree = n` and `G.degree < n`. -/
theorem harmonicPoly_mul_partner_degrees {h g H G : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg_pos : (0 : WithBot ℕ) < g.degree)
    (hmn : g.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ) :
    H.degree = (n : WithBot ℕ) ∧ G.degree < (n : WithBot ℕ) := by
  obtain ⟨⟨α, β, hα_ne, hF_eval, _, _⟩, _, _⟩ :=
    harmonicPoly_mul_degree_and_ncard_zeros_le hh hg_pos hmn hF_nc hprod
  have hn_pos : 1 ≤ n :=
    Nat.succ_le_of_lt (by exact_mod_cast (hg_pos.trans hmn))
  let H' : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
  let G' : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
  have hFG' : ∀ z : ℂ, evalHarmonicPoly H G z = evalHarmonicPoly H' G' z := fun z ↦ by
    rw [hF_eval z, evalHarmonicPoly_apply]
    simp only [H', G', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, map_mul, map_neg, conj_conj]
    ring
  obtain ⟨c, hH_eq, hG_eq⟩ := exists_eq_add_C_of_evalHarmonicPoly_eq hFG'
  have hH_deg : H.degree = (n : WithBot ℕ) := by
    have hH'_deg : H'.degree = (n : WithBot ℕ) := partner_holomorphic_degree_eq hn_pos hh hα_ne β
    have hc_lt : (Polynomial.C c).degree < H'.degree := by
      rw [hH'_deg]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hn_pos)
    rw [hH_eq, Polynomial.degree_add_eq_left_of_degree_lt hc_lt, hH'_deg]
  have hG_deg : G.degree < (n : WithBot ℕ) := by
    have hG'_lt : G'.degree < (n : WithBot ℕ) := partner_antiholomorphic_degree_lt hmn α
    have hsub : G = G' + -Polynomial.C (starRingEnd ℂ c) := by
      rw [hG_eq, sub_eq_add_neg]
    have hc_le : (-Polynomial.C (starRingEnd ℂ c)).degree ≤ 0 := by
      rw [← map_neg]
      exact Polynomial.degree_C_le
    have hzero_lt : (0 : WithBot ℕ) < (n : WithBot ℕ) := hg_pos.trans hmn
    rw [hsub]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt hG'_lt (hc_le.trans_lt hzero_lt))
  exact ⟨hH_deg, hG_deg⟩

/-- Multiplicity-counted harmonic product zero bound under the intrinsic hypotheses of
`harmonicPoly_mul_degree_and_ncard_zeros_le`. -/
theorem harmonicPoly_mul_sum_zeroOrder_le {h g H G : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg_pos : (0 : WithBot ℕ) < g.degree)
    (hmn : g.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ) :
    (∑ z ∈ (wilmshurst_zeros_finite hh hmn).toFinset, harmonicPolyZeroOrder h g z) +
      (∑ z ∈ (wilmshurst_zeros_finite
        (harmonicPoly_mul_partner_degrees hh hg_pos hmn hF_nc hprod).1
        (harmonicPoly_mul_partner_degrees hh hg_pos hmn hF_nc hprod).2).toFinset,
        harmonicPolyZeroOrder H G z) ≤ 2 * n ^ 2 := by
  have h1 := wilmshurst_sum_zeroOrder_le hh hmn
  have h2 := wilmshurst_sum_zeroOrder_le
    (harmonicPoly_mul_partner_degrees hh hg_pos hmn hF_nc hprod).1
    (harmonicPoly_mul_partner_degrees hh hg_pos hmn hF_nc hprod).2
  omega

/-- Intrinsic pointwise vanishing-order additivity and product multiplicity bound (analytic-dominant
regime): under the hypotheses of `harmonicPoly_mul_degree_and_ncard_zeros_le`, for every polynomial
pair `(P, Q)` representing `(h + conj g) * (H + conj G)` everywhere on `ℂ`, the product zero set
`{z : ℂ | evalHarmonicPoly P Q z = 0}` is finite, `harmonicPolyZeroOrder P Q z₀` equals
`harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀` at every `z₀ : ℂ`, and the sum of
`harmonicPolyZeroOrder P Q z` over all zeros of the product is at most `2 * n ^ 2`. -/
theorem harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le
    {h g H G P Q : Polynomial ℂ} {n : ℕ}
    (hh : h.degree = (n : WithBot ℕ)) (hg_pos : (0 : WithBot ℕ) < g.degree)
    (hmn : g.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ)
    (heval : ∀ z : ℂ, evalHarmonicPoly P Q z = evalHarmonicPoly h g z * evalHarmonicPoly H G z) :
    {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite ∧
      (∀ z₀ : ℂ,
        harmonicPolyZeroOrder P Q z₀ =
          harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀) ∧
      (∑ z ∈ (harmonicPoly_mul_degree_and_ncard_zeros_le hh hg_pos hmn hF_nc hprod).2.1.toFinset,
        harmonicPolyZeroOrder P Q z) ≤ 2 * n ^ 2 ∧
      ∀ hfin : {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite,
        (∑ z ∈ hfin.toFinset, harmonicPolyZeroOrder P Q z) ≤ 2 * n ^ 2 := by
  have hn_pos : 1 ≤ n :=
    Nat.succ_le_of_lt (by exact_mod_cast (hg_pos.trans hmn))
  obtain ⟨⟨α, β, hα_ne, hF_eval, _, _⟩, _, _⟩ :=
    harmonicPoly_mul_degree_and_ncard_zeros_le hh hg_pos hmn hF_nc hprod
  let H' : Polynomial ℂ := Polynomial.C α * h + Polynomial.C β
  let G' : Polynomial ℂ := -Polynomial.C (starRingEnd ℂ α) * g
  have hFG' : ∀ z : ℂ, evalHarmonicPoly H G z = evalHarmonicPoly H' G' z := fun z ↦ by
    rw [hF_eval z, evalHarmonicPoly_apply]
    simp only [H', G', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_C, map_mul, map_neg, conj_conj]
    ring
  have heval' : ∀ z : ℂ, evalHarmonicPoly P Q z =
      evalHarmonicPoly h g z * evalHarmonicPoly H' G' z := fun z ↦ by
    rw [heval z, hFG' z]
  obtain ⟨hfin_PQ, hadd', hsum⟩ :=
    partner_product_sum_zeroOrder_le hn_pos hh hmn hα_ne heval'
  have hadd : ∀ z₀ : ℂ,
      harmonicPolyZeroOrder P Q z₀ =
        harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀ := fun z₀ ↦ by
    rw [hadd' z₀, harmonicPolyZeroOrder_eq_of_evalHarmonicPoly_eq hFG' z₀]
  have hfinset_eq :
      (harmonicPoly_mul_degree_and_ncard_zeros_le hh hg_pos hmn hF_nc hprod).2.1.toFinset =
        hfin_PQ.toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, heval z]
  refine ⟨hfin_PQ, hadd, ?_, hsum⟩
  rw [hfinset_eq]
  exact hsum hfin_PQ

/-- Symmetric co-analytic dominant harmonic polynomial product theorem: when `g.degree = n`,
`0 < h.degree < n`, `F = H + conj G` is non-constant, and `f * F` is harmonic on `Set.univ`,
`F` takes the partner form `α * (h - conj g) + β` (`α ≠ 0`), `f * F` has harmonic degree `2 * n`,
and its zero set is finite of cardinality at most `2 * n ^ 2`. -/
theorem harmonicPoly_mul_degree_and_ncard_zeros_le_right {h g H G : Polynomial ℂ} {n : ℕ}
    (hg : g.degree = (n : WithBot ℕ)) (hh_pos : (0 : WithBot ℕ) < h.degree)
    (hmn : h.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ) :
    (∃ α β : ℂ, α ≠ 0 ∧
      (∀ z : ℂ, evalHarmonicPoly H G z = α * (h.eval z - starRingEnd ℂ (g.eval z)) + β) ∧
      (∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z =
        evalHarmonicPoly (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
          (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) z) ∧
      harmonicPolyDegree (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
        (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) =
          ((2 * n : ℕ) : WithBot ℕ)) ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.Finite ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard ≤ 2 * n ^ 2 := by
  have hF_nc_conj : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly G H z = c := by
    rintro ⟨c, hc⟩
    refine hF_nc ⟨starRingEnd ℂ c, fun z ↦ ?_⟩
    rw [← conj_conj (evalHarmonicPoly H G z), conj_evalHarmonicPoly, hc z]
  have hprod_conj : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly g h z * evalHarmonicPoly G H z) Set.univ := by
    have hcomp : (fun z ↦ evalHarmonicPoly g h z * evalHarmonicPoly G H z) =
        Complex.conjCLE.toContinuousLinearMap ∘
          (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) := by
      ext z
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        map_mul, conj_evalHarmonicPoly]
    rw [hcomp]
    exact hprod.comp_CLM Complex.conjCLE.toContinuousLinearMap
  obtain ⟨⟨α₀, β₀, hα₀_ne, hF_eq₀, _, hdeg₀⟩, hfin₀, hcard₀⟩ :=
    harmonicPoly_mul_degree_and_ncard_zeros_le hg hh_pos hmn hF_nc_conj hprod_conj
  let α : ℂ := -starRingEnd ℂ α₀
  let β : ℂ := starRingEnd ℂ β₀
  have hα_ne : α ≠ 0 := by
    dsimp only [α]
    rw [neg_ne_zero, map_ne_zero]
    exact hα₀_ne
  have hF_eval : ∀ z : ℂ,
      evalHarmonicPoly H G z = α * (h.eval z - starRingEnd ℂ (g.eval z)) + β := fun z ↦ by
    have hconj := congrArg (starRingEnd ℂ) (hF_eq₀ z)
    rw [conj_evalHarmonicPoly] at hconj
    simp only [map_add, map_mul, map_sub, conj_conj] at hconj
    dsimp only [α, β]
    linear_combination hconj
  have hmul : ∀ z : ℂ, evalHarmonicPoly h g z * evalHarmonicPoly H G z =
      evalHarmonicPoly (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
        (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) z := by
    intro z
    rw [evalHarmonicPoly_apply, hF_eval z, evalHarmonicPoly_apply]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_pow, map_add, map_mul, map_neg, map_pow, conj_conj]
    ring
  have hdeg_PQ : harmonicPolyDegree (Polynomial.C α * h ^ 2 + Polynomial.C β * h)
      (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g) =
        ((2 * n : ℕ) : WithBot ℕ) := by
    have hn_pos : 1 ≤ n :=
      Nat.succ_le_of_lt (by exact_mod_cast (hh_pos.trans hmn))
    have hQ_deg : (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 +
        Polynomial.C (starRingEnd ℂ β) * g).degree = ((2 * n : ℕ) : WithBot ℕ) := by
      have hrewrite : (-Polynomial.C (starRingEnd ℂ α) * g ^ 2 +
          Polynomial.C (starRingEnd ℂ β) * g) =
          Polynomial.C α₀ * g ^ 2 + Polynomial.C β₀ * g := by
        have h1 : -starRingEnd ℂ α = α₀ := by
          dsimp only [α]
          rw [map_neg, conj_conj, neg_neg]
        have h2 : starRingEnd ℂ β = β₀ := by
          dsimp only [β]
          exact conj_conj β₀
        rw [← map_neg, h1, h2]
      rw [hrewrite]
      exact partner_product_holomorphic_degree_eq hn_pos hg hα₀_ne β₀
    have hP_lt : (Polynomial.C α * h ^ 2 + Polynomial.C β * h).degree <
        ((2 * n : ℕ) : WithBot ℕ) := by
      have hrewrite : Polynomial.C α * h ^ 2 + Polynomial.C β * h =
          -Polynomial.C (starRingEnd ℂ α₀) * h ^ 2 + Polynomial.C (starRingEnd ℂ β₀) * h := by
        dsimp only [α, β]
        rw [map_neg]
      rw [hrewrite]
      exact partner_product_antiholomorphic_degree_lt hmn α₀ β₀
    rw [harmonicPolyDegree_apply, hQ_deg, max_eq_right hP_lt.le]
  have hset_eq : {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0} =
      {z : ℂ | evalHarmonicPoly g h z * evalHarmonicPoly G H z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have hconj := congrArg (starRingEnd ℂ) hz
      rwa [map_mul, conj_evalHarmonicPoly, conj_evalHarmonicPoly, map_zero] at hconj
    · intro hz
      have hconj := congrArg (starRingEnd ℂ) hz
      rwa [map_mul, conj_evalHarmonicPoly, conj_evalHarmonicPoly, map_zero] at hconj
  refine ⟨⟨α, β, hα_ne, hF_eval, hmul, hdeg_PQ⟩, ?_, ?_⟩
  · rwa [hset_eq]
  · rwa [hset_eq]

/-- Symmetric decomposition-independence corollary for the co-analytic dominant regime: every
polynomial pair `(P, Q)` representing `f * F` everywhere on `ℂ` has
`harmonicPolyDegree P Q = 2 * n`. -/
theorem harmonicPolyDegree_eq_two_mul_of_evalHarmonicPoly_eq_mul_right
    {h g H G P Q : Polynomial ℂ} {n : ℕ}
    (hg : g.degree = (n : WithBot ℕ)) (hh_pos : (0 : WithBot ℕ) < h.degree)
    (hmn : h.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ)
    (heval : ∀ z : ℂ, evalHarmonicPoly P Q z = evalHarmonicPoly h g z * evalHarmonicPoly H G z) :
    harmonicPolyDegree P Q = ((2 * n : ℕ) : WithBot ℕ) := by
  obtain ⟨⟨α, β, _, _, hmul, hdeg⟩, _, _⟩ :=
    harmonicPoly_mul_degree_and_ncard_zeros_le_right hg hh_pos hmn hF_nc hprod
  let P₀ : Polynomial ℂ := Polynomial.C α * h ^ 2 + Polynomial.C β * h
  let Q₀ : Polynomial ℂ :=
    -Polynomial.C (starRingEnd ℂ α) * g ^ 2 + Polynomial.C (starRingEnd ℂ β) * g
  have hn_pos : 0 < n := by
    have h0 : (0 : WithBot ℕ) < (n : WithBot ℕ) := hh_pos.trans hmn
    exact_mod_cast h0
  have hpos : (0 : WithBot ℕ) < harmonicPolyDegree P₀ Q₀ := by
    rw [hdeg]
    exact_mod_cast (by omega : 0 < 2 * n)
  have heq : ∀ z : ℂ, evalHarmonicPoly P₀ Q₀ z = evalHarmonicPoly P Q z :=
    fun z ↦ (hmul z).symm.trans (heval z).symm
  exact (harmonicPolyDegree_eq_of_evalHarmonicPoly_eq hpos heq).2.symm.trans hdeg

/-- Symmetric pointwise vanishing-order additivity and product multiplicity bound (co-analytic
dominant regime): when `g.degree = n`, `0 < h.degree < n`, `F = H + conj G` is non-constant, and
`f * F` is harmonic on `Set.univ`, every polynomial pair `(P, Q)` representing `f * F` everywhere
on `ℂ` has finite zero set, satisfies `harmonicPolyZeroOrder P Q z₀ = harmonicPolyZeroOrder h g z₀
+ harmonicPolyZeroOrder H G z₀` for all `z₀ : ℂ`, and has multiplicity sum at most `2 * n ^ 2`. -/
theorem harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le_right
    {h g H G P Q : Polynomial ℂ} {n : ℕ}
    (hg : g.degree = (n : WithBot ℕ)) (hh_pos : (0 : WithBot ℕ) < h.degree)
    (hmn : h.degree < (n : WithBot ℕ))
    (hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c)
    (hprod : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ)
    (heval : ∀ z : ℂ, evalHarmonicPoly P Q z = evalHarmonicPoly h g z * evalHarmonicPoly H G z) :
    {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite ∧
      (∀ z₀ : ℂ,
        harmonicPolyZeroOrder P Q z₀ =
          harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀) ∧
      (∑ z ∈
          (harmonicPoly_mul_degree_and_ncard_zeros_le_right hg hh_pos hmn hF_nc hprod).2.1.toFinset,
        harmonicPolyZeroOrder P Q z) ≤ 2 * n ^ 2 ∧
      ∀ hfin : {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite,
        (∑ z ∈ hfin.toFinset, harmonicPolyZeroOrder P Q z) ≤ 2 * n ^ 2 := by
  have hF_nc_conj : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly G H z = c := fun ⟨c, hc⟩ ↦
    hF_nc ⟨starRingEnd ℂ c, fun z ↦ by
      rw [← conj_conj (evalHarmonicPoly H G z), conj_evalHarmonicPoly, hc z]⟩
  have hprod_conj : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly g h z * evalHarmonicPoly G H z) Set.univ := by
    have hcomp : (fun z ↦ evalHarmonicPoly g h z * evalHarmonicPoly G H z) =
        Complex.conjCLE.toContinuousLinearMap ∘
          (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) := by
      ext z
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        map_mul, conj_evalHarmonicPoly]
    rw [hcomp]
    exact hprod.comp_CLM Complex.conjCLE.toContinuousLinearMap
  have heval_conj : ∀ z : ℂ,
      evalHarmonicPoly Q P z = evalHarmonicPoly g h z * evalHarmonicPoly G H z := fun z ↦ by
    have hconj := congrArg (starRingEnd ℂ) (heval z)
    rwa [map_mul, conj_evalHarmonicPoly, conj_evalHarmonicPoly, conj_evalHarmonicPoly] at hconj
  obtain ⟨hfin_QP, hadd_QP, _, hsum_QP⟩ :=
    harmonicPoly_mul_product_zeroOrder_eq_add_and_sum_le hg hh_pos hmn hF_nc_conj hprod_conj
      heval_conj
  have hset_eq : {z : ℂ | evalHarmonicPoly P Q z = 0} = {z : ℂ | evalHarmonicPoly Q P z = 0} := by
    ext z
    simp only [Set.mem_ofPred_eq, ← conj_evalHarmonicPoly P Q z, map_eq_zero]
  have hfin_PQ : {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite := hset_eq ▸ hfin_QP
  have hadd : ∀ z₀ : ℂ,
      harmonicPolyZeroOrder P Q z₀ =
        harmonicPolyZeroOrder h g z₀ + harmonicPolyZeroOrder H G z₀ := fun z₀ ↦ by
    simpa only [harmonicPolyZeroOrder_swap] using hadd_QP z₀
  have hsum : ∀ hfin : {z : ℂ | evalHarmonicPoly P Q z = 0}.Finite,
      (∑ z ∈ hfin.toFinset, harmonicPolyZeroOrder P Q z) ≤ 2 * n ^ 2 := fun hfin ↦ by
    have hfinset : hfin.toFinset = hfin_QP.toFinset := by
      ext z
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← conj_evalHarmonicPoly P Q z,
        map_eq_zero]
    rw [hfinset]
    simp_rw [← harmonicPolyZeroOrder_swap P Q]
    exact hsum_QP hfin_QP
  have hfinset_right :
      (harmonicPoly_mul_degree_and_ncard_zeros_le_right hg hh_pos hmn hF_nc hprod).2.1.toFinset =
        hfin_PQ.toFinset := by
    ext z
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, heval z]
  refine ⟨hfin_PQ, hadd, ?_, hsum⟩
  rw [hfinset_right]
  exact hsum hfin_PQ

/-! ### Section 4: Sharpness and joint non-vacuity witness (`n = 2`, `2 * n ^ 2 = 8` zeros) -/

/-- Joint intended-domain non-vacuity and exact sharpness witness for
`harmonicPoly_mul_degree_and_ncard_zeros_le` at `n = 2`: with `h = X ^ 2`, `g = X`,
`H = X ^ 2 - C (11 / 100)`, and `G = -X` (partner `F(z) = z ^ 2 - conj z - 11 / 100`,
`α = 1`, `β = -11 / 100`), all hypotheses of `harmonicPoly_mul_degree_and_ncard_zeros_le` hold
simultaneously and the harmonic product `(z ^ 2 + conj z) * (z ^ 2 - conj z - 11 / 100)` attains
all `2 * 2 ^ 2 = 8` distinct zeros in `ℂ`. -/
theorem thm34_sharp_deg_two_eight_zeros :
    let h : Polynomial ℂ := Polynomial.X ^ 2
    let g : Polynomial ℂ := Polynomial.X
    let H : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (11 / 100 : ℂ)
    let G : Polynomial ℂ := -Polynomial.X
    h.degree = (2 : WithBot ℕ) ∧
      (0 : WithBot ℕ) < g.degree ∧
      g.degree < (2 : WithBot ℕ) ∧
      (¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c) ∧
      InnerProductSpace.HarmonicOnNhd
        (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ ∧
      {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard = 8 := by
  dsimp only
  let h : Polynomial ℂ := Polynomial.X ^ 2
  let g : Polynomial ℂ := Polynomial.X
  let H : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (11 / 100 : ℂ)
  let G : Polynomial ℂ := -Polynomial.X
  have hh_deg : h.degree = (2 : WithBot ℕ) := by simp [h]
  have hg_pos : (0 : WithBot ℕ) < g.degree := by simp [g]
  have hg_lt : g.degree < (2 : WithBot ℕ) := by simp [g]
  have hF_nc : ¬ ∃ c : ℂ, ∀ z : ℂ, evalHarmonicPoly H G z = c := by
    rintro ⟨c, hc⟩
    have h0 := hc 0
    have h2 := hc 2
    simp only [H, G, evalHarmonicPoly_apply, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, map_neg, map_zero, neg_zero,
      add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub,
      map_ofNat] at h0 h2
    have hdiff : (2 : ℂ) = 0 := by linear_combination h2 - h0
    norm_num at hdiff
  have hprod_eq : (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) =
      evalHarmonicPoly
        (Polynomial.X ^ 4 - Polynomial.C (11 / 100 : ℂ) * Polynomial.X ^ 2)
        (-Polynomial.X ^ 2 - Polynomial.C (11 / 100 : ℂ) * Polynomial.X) := by
    ext z
    simp only [h, g, H, G, evalHarmonicPoly_apply, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_mul, map_sub,
      map_neg, map_mul, map_pow, map_div₀, map_ofNat]
    ring
  have hprod_harm : InnerProductSpace.HarmonicOnNhd
      (fun z ↦ evalHarmonicPoly h g z * evalHarmonicPoly H G z) Set.univ := by
    rw [hprod_eq]
    exact harmonicOnNhd_evalHarmonicPoly _ _ Set.univ
  let r₃ : ℝ := Real.sqrt 3
  have hr₃_sq : r₃ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr₃_pos : 0 < r₃ := Real.sqrt_pos.mpr (by norm_num)
  let a₀ : ℂ := 0
  let a₁ : ℂ := -1
  let a₂ : ℂ := ⟨1 / 2, r₃ / 2⟩
  let a₃ : ℂ := ⟨1 / 2, -(r₃ / 2)⟩
  let S₁ : Set ℂ := {a₀, a₁, a₂, a₃}
  have hS₁_eq : {z : ℂ | evalHarmonicPoly h g z = 0} = S₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, h, g, evalHarmonicPoly_apply, Polynomial.eval_pow,
      Polynomial.eval_X, S₁, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at hre him
      have him_fac : z.im * (2 * z.re - 1) = 0 := by linarith
      rcases mul_eq_zero.mp him_fac with him0 | hre_eq
      · rw [him0] at hre
        have hre_fac : z.re * (z.re + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hre_fac with hre0 | hre_neg1
        · left
          exact Complex.ext hre0 him0
        · right; left
          have hre_val : z.re = a₁.re := by simp [a₁]; linarith
          have him_val : z.im = a₁.im := by simp [a₁, him0]
          exact Complex.ext hre_val him_val
      · have hre_val : z.re = 1 / 2 := by linarith
        rw [hre_val] at hre
        have him_sq : z.im ^ 2 = (r₃ / 2) ^ 2 := by
          have : (r₃ / 2) ^ 2 = 3 / 4 := by
            rw [div_pow, hr₃_sq]
            norm_num
          linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_pos | him_neg
        · right; right; left
          exact Complex.ext hre_val him_pos
        · right; right; right
          exact Complex.ext hre_val him_neg
    · rintro (rfl | rfl | rfl | rfl)
      · simp [a₀]
      · simp only [a₁, map_neg, map_one]
        norm_num
      · apply Complex.ext
        · simp [a₂, sq]
          nlinarith [hr₃_sq]
        · simp [a₂, sq]
          ring
      · apply Complex.ext
        · simp [a₃, sq]
          nlinarith [hr₃_sq]
        · simp [a₃, sq]
          ring
  have hS₁_card : S₁.ncard = 4 := by
    have ha01 : a₀ ≠ a₁ := fun q ↦ by have := congrArg Complex.re q; norm_num [a₀, a₁] at this
    have ha02 : a₀ ≠ a₂ := fun q ↦ by have := congrArg Complex.re q; norm_num [a₀, a₂] at this
    have ha03 : a₀ ≠ a₃ := fun q ↦ by have := congrArg Complex.re q; norm_num [a₀, a₃] at this
    have ha12 : a₁ ≠ a₂ := fun q ↦ by have := congrArg Complex.re q; norm_num [a₁, a₂] at this
    have ha13 : a₁ ≠ a₃ := fun q ↦ by have := congrArg Complex.re q; norm_num [a₁, a₃] at this
    have ha23 : a₂ ≠ a₃ := fun q ↦ by
      have := congrArg Complex.im q
      simp [a₂, a₃] at this
      linarith
    dsimp only [S₁]
    rw [Set.ncard_insert_of_notMem (by simp [ha01, ha02, ha03]),
      Set.ncard_insert_of_notMem (by simp [ha12, ha13]),
      Set.ncard_pair ha23]
  let b₀ : ℂ := 11 / 10
  let b₁ : ℂ := -1 / 10
  let b₂ : ℂ := ⟨-1 / 2, 4 / 5⟩
  let b₃ : ℂ := ⟨-1 / 2, -(4 / 5)⟩
  let S₂ : Set ℂ := {b₀, b₁, b₂, b₃}
  have hS₂_eq : {z : ℂ | evalHarmonicPoly H G z = 0} = S₂ := by
    ext z
    simp only [Set.mem_ofPred_eq, H, G, evalHarmonicPoly_apply, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_neg, map_neg,
      S₂, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      have h11re : ((11 / 100 : ℂ)).re = 11 / 100 := by norm_num
      have h11im : ((11 / 100 : ℂ)).im = 0 := by norm_num
      simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.add_im, Complex.sub_im,
        Complex.mul_im, Complex.neg_im, Complex.zero_im, h11re, h11im] at hre him
      have him_fac : z.im * (2 * z.re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp him_fac with him0 | hre_eq
      · rw [him0] at hre
        have hre_fac : (z.re - 11 / 10) * (z.re + 1 / 10) = 0 := by linarith
        rcases mul_eq_zero.mp hre_fac with hre_b0 | hre_b1
        · left
          have hre_val : z.re = b₀.re := by simp [b₀]; linarith
          have him_val : z.im = b₀.im := by simp [b₀, him0]
          exact Complex.ext hre_val him_val
        · right; left
          have hre_val : z.re = b₁.re := by simp [b₁]; linarith
          have him_val : z.im = b₁.im := by simp [b₁, him0]
          exact Complex.ext hre_val him_val
      · have hre_val : z.re = -1 / 2 := by linarith
        rw [hre_val] at hre
        have him_sq : z.im ^ 2 = (4 / 5) ^ 2 := by linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_pos | him_neg
        · right; right; left
          exact Complex.ext hre_val him_pos
        · right; right; right
          exact Complex.ext hre_val him_neg
    · rintro (rfl | rfl | rfl | rfl)
      · simp [b₀, map_div₀, map_ofNat]
        norm_num
      · simp [b₁, map_div₀, map_neg, map_one, map_ofNat]
        norm_num
      · apply Complex.ext <;> simp [b₂, sq] <;> norm_num
      · apply Complex.ext <;> simp [b₃, sq] <;> norm_num
  have hS₂_card : S₂.ncard = 4 := by
    have hb01 : b₀ ≠ b₁ := fun q ↦ by have := congrArg Complex.re q; norm_num [b₀, b₁] at this
    have hb02 : b₀ ≠ b₂ := fun q ↦ by have := congrArg Complex.re q; norm_num [b₀, b₂] at this
    have hb03 : b₀ ≠ b₃ := fun q ↦ by have := congrArg Complex.re q; norm_num [b₀, b₃] at this
    have hb12 : b₁ ≠ b₂ := fun q ↦ by have := congrArg Complex.re q; norm_num [b₁, b₂] at this
    have hb13 : b₁ ≠ b₃ := fun q ↦ by have := congrArg Complex.re q; norm_num [b₁, b₃] at this
    have hb23 : b₂ ≠ b₃ := fun q ↦ by
      have := congrArg Complex.im q
      norm_num [b₂, b₃] at this
    dsimp only [S₂]
    rw [Set.ncard_insert_of_notMem (by simp [hb01, hb02, hb03]),
      Set.ncard_insert_of_notMem (by simp [hb12, hb13]),
      Set.ncard_pair hb23]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have hre₁ : z.re = 0 ∨ z.re = -1 ∨ z.re = 1 / 2 := by
      simp only [S₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz₁
      rcases hz₁ with rfl | rfl | rfl | rfl <;> simp [a₀, a₁, a₂, a₃]
    have hre₂ : z.re = 11 / 10 ∨ z.re = -1 / 10 ∨ z.re = -1 / 2 := by
      simp only [S₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hz₂
      rcases hz₂ with rfl | rfl | rfl | rfl <;> simp [b₀, b₁, b₂, b₃]
    rcases hre₁ with h1 | h1 | h1 <;> rcases hre₂ with h2 | h2 | h2 <;> linarith
  have hS₁_fin : S₁.Finite := by
    dsimp only [S₁]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  have hS₂_fin : S₂.Finite := by
    dsimp only [S₂]
    exact Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
  have hzeros : {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0} = S₁ ∪ S₂ := by
    rw [← hS₁_eq, ← hS₂_eq]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, mul_eq_zero]
  have hcard : {z : ℂ | evalHarmonicPoly h g z * evalHarmonicPoly H G z = 0}.ncard = 8 := by
    rw [hzeros, Set.ncard_union_eq hdisj hS₁_fin hS₂_fin, hS₁_card, hS₂_card]
  exact ⟨hh_deg, hg_pos, hg_lt, hF_nc, hprod_harm, hcard⟩

end Papers.arxiv_2503_08105
