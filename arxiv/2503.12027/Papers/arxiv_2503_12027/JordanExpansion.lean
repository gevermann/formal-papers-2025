module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, K Vishnu Namboothiri, "Two
   identities involving Cohen-Ramanujan expansions", arXiv:2503.12027,
   https://arxiv.org/abs/2503.12027. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.EulerProduct.MoebiusFactor
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Cohen–Ramanujan and $k$-Vector Expansions for Jordan's Totient Function

This module formalizes the trigonometric sums, totient identities, divisor and Riemann zeta bounds,
and infinite Cohen–Ramanujan expansions from Section 1 and the first part of Section 2 of Arya
Chandran and K. Vishnu Namboothiri, *Two identities involving Cohen-Ramanujan expansions*
(`arXiv:2503.12027`, under standard Lean axioms):

1. **Cohen's $k$-vector trigonometric sum**: defines `cohenVectorSum` ($c^k(n, r)$) over coprime
   $k$-tuples in $(\mathbb{Z}/r\mathbb{Z})^k$, establishes its fiberwise divisor-sum orthogonality
   (`sum_divisors_cohenVectorSum`), and deduces by Möbius inversion the exact bridge identity
   $c^s(n, r) = c_r^s(n^s)$ (`cohenVectorSum_eq_cohenRamanujanSum_pow`).
2. **Jordan totient product formula, Cohen totient, and zeta/divisor bounds**: proves the prime
   factorization formula $J_k(n) = n^k \prod_{p \mid n} (1 - p^{-k})$ over $\mathbb{R}$ and
   $\mathbb{C}$ (`jordanTotient_eq_pow_mul_prod_primeFactors_real`,
   `jordanTotient_eq_pow_mul_prod_primeFactors_complex`), defines `cohenTotient` ($\varphi_k(r)$)
   and proves $\varphi_1 = \varphi$ and $\varphi_k(r) = J_k(r)$ (`cohenTotient_eq_jordanTotient`),
   establishes the divisor-count bounds $\sigma_0(n) \le n$ (`sigma_zero_le_self`) and
   $\sigma_0(n) \le 2\sqrt{n}$ (`sigma_zero_le_two_mul_sqrt`), and proves the reciprocal Jordan
   totient bound $J_m(r)^{-1} \le \zeta(m) / r^m$ (`inv_jordanTotient_le_zeta_div_pow`,
   `norm_inv_jordanTotient_le_zeta_div_pow`, `norm_moebius_div_jordanTotient_mul_zeta_le`).
3. **$s$-Power totient density and Cohen–Ramanujan expansions**: defines `powerTotientDensity`
   ($\prod_{p^s \mid n} (1 - p^{-k})$), evaluates the general absolutely convergent Möbius–Euler
   series $\sum_{q=1}^\infty \frac{\mu(q)}{J_{s+k}(q)} c_q^s(n)$ for arbitrary $n \ge 1$
   (`powerTotientDensity_mul_zeta_eq_tsum`, `powerTotientDensity_eq_tsum`), specializes at $n^s$ to
   obtain the Cohen–Ramanujan expansion of $J_k(n) / n^k$ (`jordanTotient_div_pow_mul_zeta_eq_tsum`,
   `hasSum_cohenRamanujan_jordanTotient`), deduces Sivaramakrishnan's $s$-vector expansion
   (`jordanTotient_div_pow_mul_zeta_eq_tsum_cohenVectorSum`, `hasSum_cohenVectorSum_jordanTotient`),
   and proves Ramanujan's classical expansion (`ramanujan_jordanTotient_expansion`).

## Main declarations

- `Papers.arxiv_2503_12027.cohenVectorSum`,
  `Papers.arxiv_2503_12027.sum_divisors_cohenVectorSum`,
  `Papers.arxiv_2503_12027.cohenVectorSum_eq_cohenRamanujanSum_pow`
- `Papers.arxiv_2503_12027.jordanTotient_eq_pow_mul_prod_primeFactors_real`,
  `Papers.arxiv_2503_12027.jordanTotient_eq_pow_mul_prod_primeFactors_complex`
- `Papers.arxiv_2503_12027.cohenTotient`,
  `Papers.arxiv_2503_12027.cohenTotient_eq_kleeTotient_pow`,
  `Papers.arxiv_2503_12027.cohenTotient_one_left`,
  `Papers.arxiv_2503_12027.cohenTotient_eq_jordanTotient`
- `Papers.arxiv_2503_12027.sigma_zero_le_self`,
  `Papers.arxiv_2503_12027.sigma_zero_le_two_mul_sqrt`,
  `Papers.arxiv_2503_12027.inv_jordanTotient_le_zeta_div_pow`,
  `Papers.arxiv_2503_12027.norm_inv_jordanTotient_le_zeta_div_pow`,
  `Papers.arxiv_2503_12027.norm_moebius_div_jordanTotient_mul_zeta_le`
- `Papers.arxiv_2503_12027.powerTotientDensity`,
  `Papers.arxiv_2503_12027.summable_norm_moebius_div_jordanTotient_mul_cohenRamanujanSum`,
  `Papers.arxiv_2503_12027.powerTotientDensity_mul_zeta_eq_tsum`,
  `Papers.arxiv_2503_12027.powerTotientDensity_eq_tsum`,
  `Papers.arxiv_2503_12027.hasSum_powerTotientDensity`
- `Papers.arxiv_2503_12027.jordanTotient_div_pow_mul_zeta_eq_tsum`,
  `Papers.arxiv_2503_12027.hasSum_cohenRamanujan_jordanTotient`,
  `Papers.arxiv_2503_12027.jordanTotient_div_pow_mul_zeta_eq_tsum_cohenVectorSum`,
  `Papers.arxiv_2503_12027.hasSum_cohenVectorSum_jordanTotient`,
  `Papers.arxiv_2503_12027.ramanujan_jordanTotient_expansion`,
  `Papers.arxiv_2503_12027.ramanujan_identity_s_ne_k_counterexample`

## Source correspondence

- `2025-11-15-asymptotic-two-identities.tex`:
  - Eq. (2) (`\label{cohen-sum2}`, lines 89–92): `cohenVectorSum`, `sum_divisors_cohenVectorSum`,
    `cohenVectorSum_eq_cohenRamanujanSum_pow`.
  - Eq. (3) (`\label{eq:j_k_prod_formula}`, lines 92–97):
    `jordanTotient_eq_pow_mul_prod_primeFactors_real`,
    `jordanTotient_eq_pow_mul_prod_primeFactors_complex`.
  - Cohen totient $\varphi_k(r)$ (lines 98–99): `cohenTotient`, `cohenTotient_eq_kleeTotient_pow`,
    `cohenTotient_one_left`, `cohenTotient_eq_jordanTotient`.
  - Eq. (4) (lines 100–105): `ramanujan_jordanTotient_expansion`,
    `ramanujan_jordanTotient_expansion_int`, `ramanujan_identity_s_ne_k_counterexample`.
  - Eq. (5) (`\label{Jordan_sum}`, lines 105–109):
    `jordanTotient_div_pow_mul_zeta_eq_tsum_cohenVectorSum`, `hasSum_cohenVectorSum_jordanTotient`.
  - Theorem 1.1 (`\label{Coh-sum-J_k}`, lines 110–115, proof lines 137–195):
    `powerTotientDensity_mul_zeta_eq_tsum`, `jordanTotient_div_pow_mul_zeta_eq_tsum`,
    `hasSum_cohenRamanujan_jordanTotient`.
  - Divisor and reciprocal Jordan totient bounds (lines 200, 218): `sigma_zero_le_self`,
    `inv_jordanTotient_le_zeta_div_pow`, `norm_inv_jordanTotient_le_zeta_div_pow`,
    `norm_moebius_div_jordanTotient_mul_zeta_le`.

## Formalization Notes

- In displayed Equation (4) (`2025-11-15-asymptotic-two-identities.tex`, line 103), Ramanujan's
  series is printed with denominator $J_{s+1}(r)$ for an unbound variable $s$, whereas the left-hand
  side $\frac{J_k(n)}{n^k}\zeta(k+1)$ depends on $k$. Replacing $J_{s+1}(r)$ by $J_{k+1}(r)$ gives
  Ramanujan's identity (`ramanujan_jordanTotient_expansion`), while for $s \neq k$ (for instance
  $k = 1, s = 2, n = 1$) the two sides equal $\zeta(2)$ and $\zeta(3)$ respectively and are unequal
  (`ramanujan_identity_s_ne_k_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2503_12027

open PaperLib
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

/-! ### 1. Cohen's $k$-Vector Trigonometric Sum -/

/-- Cohen's $k$-vector trigonometric sum $c^k(n, r)$ of dimension $k$, modulus $r$, and integer
argument $n$: returns $0$ when $k = 0$ or $r = 0$, and otherwise sums
$\exp(2 \pi i n (x_1 + \dots + x_k) / r)$ over all $x \in (\mathbb{Z}/r\mathbb{Z})^k$ whose
canonical representatives together with $r$ have greatest common divisor $1$. -/
noncomputable def cohenVectorSum (k r : ℕ) (n : ℤ) : ℂ :=
  if h : k = 0 ∨ r = 0 then 0
  else
    let _ : NeZero r := ⟨by omega⟩
    ∑ x ∈ ArithmeticFunction.jordanTotientFinset k r,
      CircleMethod.stdExp ((n : ℝ) * (∑ i : Fin k, ((x i).val : ℝ)) / (r : ℝ))

/-- Definitional expansion of `cohenVectorSum`. -/
theorem cohenVectorSum_def (k r : ℕ) (n : ℤ) :
    cohenVectorSum k r n =
      if h : k = 0 ∨ r = 0 then 0
      else
        let _ : NeZero r := ⟨by omega⟩
        ∑ x ∈ ArithmeticFunction.jordanTotientFinset k r,
          CircleMethod.stdExp ((n : ℝ) * (∑ i : Fin k, ((x i).val : ℝ)) / (r : ℝ)) :=
  rfl

/-- At dimension $k = 0$, `cohenVectorSum` vanishes identically. -/
@[simp]
theorem cohenVectorSum_zero_left (r : ℕ) (n : ℤ) : cohenVectorSum 0 r n = 0 := by
  rw [cohenVectorSum_def, dite_eq_left (Or.inl rfl)]

/-- At modulus $r = 0$, `cohenVectorSum` vanishes identically. -/
@[simp]
theorem cohenVectorSum_zero_middle (k : ℕ) (n : ℤ) : cohenVectorSum k 0 n = 0 := by
  rw [cohenVectorSum_def, dite_eq_left (Or.inr rfl)]

/-- At modulus $r = 1$ and dimension $1 \le k$, `cohenVectorSum` equals $1$. -/
@[simp]
theorem cohenVectorSum_one_middle {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    cohenVectorSum k 1 n = 1 := by
  have h0 : ¬ (k = 0 ∨ 1 = 0) := by omega
  rw [cohenVectorSum_def, dite_eq_right h0]
  dsimp only []
  have hterm : ∀ x ∈ ArithmeticFunction.jordanTotientFinset k 1,
      CircleMethod.stdExp ((n : ℝ) * (∑ i : Fin k, ((x i).val : ℝ)) / ((1 : ℕ) : ℝ)) = 1 := by
    intro x _
    have hval : ∀ i : Fin k, (x i).val = 0 := fun i ↦ Nat.lt_one_iff.mp (ZMod.val_lt (x i))
    simp [hval]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    ArithmeticFunction.card_jordanTotientFinset_one, one_smul]

private lemma stdExp_sum_eq_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, CircleMethod.stdExp_add, ih, Finset.prod_insert ha]

private lemma sum_zmod_stdExp_eq {r : ℕ} [NeZero r] (n : ℤ) :
    ∑ a : ZMod r, CircleMethod.stdExp ((n : ℝ) * (a.val : ℝ) / (r : ℝ)) =
      if (r : ℤ) ∣ n then (r : ℂ) else 0 := by
  have hr_pos : 0 < r := NeZero.pos r
  have hr_real : (r : ℝ) ≠ 0 := by positivity
  set ω : ℂ := CircleMethod.stdExp ((n : ℝ) / (r : ℝ))
  have hpow : ∀ m : ℕ, CircleMethod.stdExp ((n : ℝ) * (m : ℝ) / (r : ℝ)) = ω ^ m := fun m ↦ by
    rw [show (n : ℝ) * (m : ℝ) / (r : ℝ) = (m : ℝ) * ((n : ℝ) / (r : ℝ)) by ring]
    exact CircleMethod.stdExp_nat_mul m _
  have hbij : ∑ a : ZMod r, CircleMethod.stdExp ((n : ℝ) * (a.val : ℝ) / (r : ℝ)) =
      ∑ m ∈ Finset.range r, ω ^ m := by
    refine Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr (ZMod.val_lt a))
      (fun a₁ _ a₂ _ h ↦ ZMod.val_injective r h)
      (fun m hm ↦ ⟨(m : ZMod r), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
      (fun a _ ↦ hpow a.val)
  have hωr : ω ^ r = 1 := by
    rw [← hpow r, mul_div_cancel_right₀ _ hr_real]
    exact CircleMethod.stdExp_intCast n
  have hiff : ω = 1 ↔ (r : ℤ) ∣ n := by
    rw [show ω = CircleMethod.stdExp ((n : ℝ) / (r : ℝ)) from rfl,
      CircleMethod.stdExp_div_eq_stdAddChar (q := r) n,
      ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := r)),
      ZMod.injective_stdAddChar.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [hbij]
  by_cases hdvd : (r : ℤ) ∣ n
  · rw [ite_eq_left hdvd]; simp [hiff.mpr hdvd]
  · rw [ite_eq_right hdvd]
    have hgeom := geom_sum_mul ω r
    rw [hωr, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (mt hiff.mp hdvd))

private lemma sum_pi_zmod_stdExp_eq {k r : ℕ} (hk : 1 ≤ k) [NeZero r] (n : ℤ) :
    ∑ x : Fin k → ZMod r,
        CircleMethod.stdExp ((n : ℝ) * (∑ i : Fin k, ((x i).val : ℝ)) / (r : ℝ)) =
      if (r : ℤ) ∣ n then ((r ^ k : ℕ) : ℂ) else 0 := by
  have hfac : ∀ x : Fin k → ZMod r,
      CircleMethod.stdExp ((n : ℝ) * (∑ i : Fin k, ((x i).val : ℝ)) / (r : ℝ)) =
        ∏ i : Fin k, CircleMethod.stdExp ((n : ℝ) * ((x i).val : ℝ) / (r : ℝ)) := fun x ↦ by
    rw [Finset.mul_sum, Finset.sum_div, stdExp_sum_eq_prod]
  simp_rw [hfac, ← Fintype.prod_sum (fun (_ : Fin k) (a : ZMod r) ↦
    CircleMethod.stdExp ((n : ℝ) * (a.val : ℝ) / (r : ℝ)))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_zmod_stdExp_eq]
  split_ifs
  · rw [Nat.cast_pow]
  · exact zero_pow (by omega)

/-- Fiberwise divisor-sum identity for `cohenVectorSum`: for $1 \le k$, $1 \le r$, and
$n \in \mathbb{Z}$, summing $c^k(n, d)$ over positive divisors $d \mid r$ yields $r^k$ when
$r \mid n$ and $0$ otherwise. -/
theorem sum_divisors_cohenVectorSum {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (n : ℤ) :
    ∑ d ∈ r.divisors, cohenVectorSum k d n =
      if (r : ℤ) ∣ n then ((r ^ k : ℕ) : ℂ) else 0 := by
  have hr0 : r ≠ 0 := by omega
  let _ : NeZero r := ⟨hr0⟩
  rw [← sum_pi_zmod_stdExp_eq hk (r := r) n,
    ← Nat.sum_div_divisors r (fun d ↦ cohenVectorSum k d n)]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin k → ZMod r))) (t := r.divisors)
    (g := ArithmeticFunction.jordanTupleGcd)
    (f := fun x : Fin k → ZMod r ↦
      CircleMethod.stdExp ((n : ℝ) * (∑ i : Fin k, ((x i).val : ℝ)) / (r : ℝ)))
    (fun x _ ↦ Nat.mem_divisors.mpr
      ⟨by rw [ArithmeticFunction.jordanTupleGcd_eq_finset_gcd]; exact Nat.gcd_dvd_right _ _, hr0⟩)
  rw [← hpart]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hg_dvd : g ∣ r := Nat.dvd_of_mem_divisors hg
  have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
  have hrg_pos : 0 < r / g := Nat.div_pos (Nat.le_of_dvd hr hg_dvd) hg_pos
  have hr_eq : g * (r / g) = r := Nat.mul_div_cancel' hg_dvd
  have hnot0 : ¬ (k = 0 ∨ r / g = 0) := by omega
  let _ : NeZero (r / g) := ⟨hrg_pos.ne'⟩
  rw [cohenVectorSum_def, dite_eq_right hnot0]
  dsimp only []
  have hlt_mul : ∀ (y : Fin k → ZMod (r / g)) (i : Fin k), g * (y i).val < r := fun y i ↦ by
    calc g * (y i).val < g * (r / g) := (Nat.mul_lt_mul_left hg_pos).mpr (ZMod.val_lt (y i))
    _ = r := hr_eq
  refine Finset.sum_bij (fun (y : Fin k → ZMod (r / g)) _ i ↦ ((g * (y i).val : ℕ) : ZMod r))
    ?_ ?_ ?_ ?_
  · intro y hy
    rw [ArithmeticFunction.mem_jordanTotientFinset_iff] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      ArithmeticFunction.jordanTupleGcd (fun i ↦ ((g * (y i).val : ℕ) : ZMod r))
        = (Finset.univ.gcd fun i ↦ g * (y i).val).gcd (g * (r / g)) := by
          rw [ArithmeticFunction.jordanTupleGcd_eq_finset_gcd, hr_eq]
          congr 1
          exact Finset.gcd_congr rfl fun i _ ↦ ZMod.val_natCast_of_lt (hlt_mul y i)
      _ = g * (Finset.univ.gcd fun i ↦ (y i).val).gcd (r / g) := by
          rw [Finset.gcd_mul_left, normalize_eq, Nat.gcd_mul_left]
      _ = g := by rw [← ArithmeticFunction.jordanTupleGcd_eq_finset_gcd, hy, mul_one]
  · intro y₁ _ y₂ _ heq
    funext i
    have hi := congrArg ZMod.val (congrFun heq i)
    rw [ZMod.val_natCast_of_lt (hlt_mul y₁ i), ZMod.val_natCast_of_lt (hlt_mul y₂ i)] at hi
    rw [← ZMod.natCast_zmod_val (y₁ i), ← ZMod.natCast_zmod_val (y₂ i),
      Nat.eq_of_mul_eq_mul_left hg_pos hi]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hdiv_i : ∀ i, g ∣ (x i).val := fun i ↦ by
      rw [← hx, ArithmeticFunction.jordanTupleGcd_eq_finset_gcd]
      exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ i))
    have hlt : ∀ i, (x i).val / g < r / g := fun i ↦ by
      obtain ⟨q, hq⟩ := hdiv_i i
      have hlt_x := ZMod.val_lt (x i)
      rw [hq, Nat.mul_div_right _ hg_pos]
      rw [hq, ← hr_eq] at hlt_x
      exact (Nat.mul_lt_mul_left hg_pos).mp hlt_x
    let y : Fin k → ZMod (r / g) := fun i ↦ (((x i).val / g : ℕ) : ZMod (r / g))
    have hy_val : ∀ i, (y i).val = (x i).val / g := fun i ↦ ZMod.val_natCast_of_lt (hlt i)
    refine ⟨y, ?_, ?_⟩
    · rw [ArithmeticFunction.mem_jordanTotientFinset_iff]
      have hmul : g * ArithmeticFunction.jordanTupleGcd y = g := by
        calc
          g * ArithmeticFunction.jordanTupleGcd y
            = (g * Finset.univ.gcd fun i ↦ (y i).val).gcd (g * (r / g)) := by
              rw [ArithmeticFunction.jordanTupleGcd_eq_finset_gcd, Nat.gcd_mul_left]
          _ = (Finset.univ.gcd fun i ↦ g * ((x i).val / g)).gcd r := by
              have hfgcd : g * (Finset.univ.gcd fun i ↦ (y i).val) =
                  Finset.univ.gcd fun i ↦ g * ((x i).val / g) := by
                rw [Finset.gcd_mul_left, normalize_eq]
                exact congrArg _ (Finset.gcd_congr rfl fun i _ ↦ hy_val i)
              rw [hfgcd, hr_eq]
          _ = ArithmeticFunction.jordanTupleGcd x := by
              rw [ArithmeticFunction.jordanTupleGcd_eq_finset_gcd]
              exact congrArg (·.gcd r)
                (Finset.gcd_congr rfl fun i _ ↦ Nat.mul_div_cancel' (hdiv_i i))
          _ = g := hx
      exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
    · funext i
      rw [hy_val i, Nat.mul_div_cancel' (hdiv_i i), ZMod.natCast_zmod_val]
  · intro y _
    have hsum_eq : (∑ i : Fin k, ((((g * (y i).val : ℕ) : ZMod r).val : ℕ) : ℝ)) =
        (g : ℝ) * ∑ i : Fin k, ((y i).val : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ZMod.val_natCast_of_lt (hlt_mul y i), Nat.cast_mul]
    have hg_real : (g : ℝ) ≠ 0 := by positivity
    have hr_cast : (r : ℝ) = (g : ℝ) * ((r / g : ℕ) : ℝ) := by exact_mod_cast hr_eq.symm
    congr 1
    rw [hsum_eq, hr_cast]
    field_simp

/-- Exact identity between Cohen's $s$-vector trigonometric sum and the Cohen–Ramanujan sum at
$n^s$: for all $s, r \in \mathbb{N}$ and $n \in \mathbb{Z}$, $c^s(n, r) = c_r^s(n^s)$. -/
theorem cohenVectorSum_eq_cohenRamanujanSum_pow (s r : ℕ) (n : ℤ) :
    cohenVectorSum s r n = Complex.cohenRamanujanSum s r (n ^ s) := by
  by_cases h0 : s = 0 ∨ r = 0
  · rcases h0 with rfl | rfl <;> simp
  · have hs : 1 ≤ s := by omega
    have hr : 1 ≤ r := by omega
    have hdvd_iff : ∀ k : ℕ, (k : ℤ) ∣ n ↔ ((k ^ s : ℕ) : ℤ) ∣ n ^ s := fun k ↦ by
      rw [Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_pow, Nat.pow_dvd_pow_iff (by omega)]
    have hsum1 : ∀ k : ℕ, 1 ≤ k →
        ∑ d ∈ k.divisors, cohenVectorSum s d n =
          if ((k ^ s : ℕ) : ℤ) ∣ n ^ s then ((k ^ s : ℕ) : ℂ) else 0 := by
      intro k hk
      rw [sum_divisors_cohenVectorSum hs hk n]
      by_cases hk_dvd : (k : ℤ) ∣ n
      · rw [ite_eq_left hk_dvd, ite_eq_left ((hdvd_iff k).mp hk_dvd)]
      · rw [ite_eq_right hk_dvd, ite_eq_right (mt (hdvd_iff k).mpr hk_dvd)]
    have hinv1 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum1) r hr
    have hinv2 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp
      (fun k hk ↦ Complex.sum_divisors_cohenRamanujanSum hs hk (n ^ s))) r hr
    exact hinv1.symm.trans hinv2

/-! ### 2. Jordan Totient Product Formula, Cohen Totient, and Divisor/Zeta Bounds -/

/-- Prime-factor product formula for Jordan's totient over $\mathbb{R}$: for $1 \le k$ and
$1 \le n$, $J_k(n) = n^k \prod_{p \mid n} (1 - 1 / p^k)$. -/
theorem jordanTotient_eq_pow_mul_prod_primeFactors_real {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (ArithmeticFunction.jordanTotient k n : ℝ) =
      (n : ℝ) ^ k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ k) := by
  have hn0 : n ≠ 0 := by omega
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ ↦ Nat.cast_pow p _
  rw [(ArithmeticFunction.isMultiplicative_jordanTotient k).multiplicative_factorization _ hn0,
    Finsupp.prod, Nat.support_factorization, Nat.cast_prod, hn_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_pos : 0 < p := hp_prime.pos
  have hv_ne : n.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp)
  have hv_pos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero hv_ne
  have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp_prime.one_lt (by omega)
  have hp_real : (p : ℝ) ^ k ≠ 0 := by positivity
  rw [ArithmeticFunction.jordanTotient_apply_prime_pow hp_prime hv_ne, Nat.cast_mul,
    Nat.cast_sub hpk_gt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_one, ← pow_mul,
    mul_comm (n.factorization p) k]
  have hexp : k * n.factorization p = k * (n.factorization p - 1) + k := by
    rw [← mul_add_one, Nat.sub_add_cancel hv_pos]
  rw [hexp, pow_add, mul_assoc]
  congr 1; field_simp

/-- Prime-factor product formula for Jordan's totient over $\mathbb{C}$: for $1 \le k$ and
$1 \le n$, $J_k(n) = n^k \prod_{p \mid n} (1 - 1 / p^k)$. -/
theorem jordanTotient_eq_pow_mul_prod_primeFactors_complex {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (ArithmeticFunction.jordanTotient k n : ℂ) =
      (n : ℂ) ^ k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℂ) ^ k) := by
  have h := congrArg Complex.ofReal (jordanTotient_eq_pow_mul_prod_primeFactors_real hk hn)
  simpa only [Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div] using h

/-- Cohen's totient function $\varphi_k(r)$: returns $0$ when $k = 0$ or $r = 0$, and otherwise
counts integers $a \in \{1, \dots, r^k\}$ satisfying $(a, r^k)_k = 1$. -/
def cohenTotient (k r : ℕ) : ℕ :=
  if k = 0 ∨ r = 0 then 0
  else ((Finset.Icc 1 (r ^ k)).filter (Nat.genGcd k · (r ^ k) = 1)).card

/-- Definitional expansion of `cohenTotient`. -/
theorem cohenTotient_def (k r : ℕ) :
    cohenTotient k r =
      if k = 0 ∨ r = 0 then 0
      else ((Finset.Icc 1 (r ^ k)).filter (Nat.genGcd k · (r ^ k) = 1)).card :=
  rfl

/-- At $k = 0$, `cohenTotient` vanishes identically. -/
@[simp]
theorem cohenTotient_zero_left (r : ℕ) : cohenTotient 0 r = 0 := by
  rw [cohenTotient_def, ite_eq_left (Or.inl rfl)]

/-- At $r = 0$, `cohenTotient` vanishes identically. -/
@[simp]
theorem cohenTotient_zero_right (k : ℕ) : cohenTotient k 0 = 0 := by
  rw [cohenTotient_def, ite_eq_left (Or.inr rfl)]

/-- Identification of `cohenTotient k r` with Klee's totient evaluated at $r^k$. -/
theorem cohenTotient_eq_kleeTotient_pow (k r : ℕ) :
    cohenTotient k r = ArithmeticFunction.kleeTotient k (r ^ k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · rcases eq_or_ne r 0 with rfl | hr0
    · simp [Nat.zero_pow (Nat.pos_of_ne_zero hk0)]
    · rw [cohenTotient_def, ite_eq_right (by omega), ArithmeticFunction.kleeTotient_apply,
        ite_eq_right hk0]

/-- At order $k = 1$, `cohenTotient 1 r` coincides with Euler's totient `r.totient`. -/
theorem cohenTotient_one_left (r : ℕ) : cohenTotient 1 r = r.totient := by
  rw [cohenTotient_eq_kleeTotient_pow, pow_one, ArithmeticFunction.kleeTotient_one_left,
    ArithmeticFunction.totient_apply]

/-- For $1 \le k$ and any $r \in \mathbb{N}$, Cohen's totient $\varphi_k(r)$ equals Jordan's
totient $J_k(r)$. -/
theorem cohenTotient_eq_jordanTotient {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    cohenTotient k r = ArithmeticFunction.jordanTotient k r := by
  rw [cohenTotient_eq_kleeTotient_pow, ArithmeticFunction.kleeTotient_pow_eq_jordanTotient hk]

/-- Elementary linear bound on the divisor-counting function: $\sigma_0(n) \le n$ for all
$n \in \mathbb{N}$. -/
theorem sigma_zero_le_self (n : ℕ) : σ 0 n ≤ n := by
  rw [ArithmeticFunction.sigma_zero_apply]
  exact Nat.card_divisors_le_self n

/-- Divisor-pairing square-root bound in $\mathbb{N}$: $\sigma_0(n) \le 2 \lfloor\sqrt{n}\rfloor$
for all $n \in \mathbb{N}$. -/
theorem sigma_zero_le_two_mul_natSqrt (n : ℕ) : σ 0 n ≤ 2 * Nat.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [ArithmeticFunction.sigma_zero_apply,
      ← Finset.card_filter_add_card_filter_not (fun d ↦ d ≤ Nat.sqrt n), two_mul]
    refine Nat.add_le_add ?_ ?_
    · calc
        (n.divisors.filter (fun d ↦ d ≤ Nat.sqrt n)).card
          ≤ (Finset.Icc 1 (Nat.sqrt n)).card := Finset.card_le_card fun d hd ↦ by
            simp only [Finset.mem_filter] at hd
            exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
        _ = Nat.sqrt n := by simp
    · calc
        (n.divisors.filter (fun d ↦ ¬ d ≤ Nat.sqrt n)).card
          ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
            refine Finset.card_le_card_of_injOn (fun d ↦ n / d) ?_ ?_
            · intro d hd
              simp only [Finset.mem_coe, Finset.mem_filter] at hd
              have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd.1
              have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
              have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd
              refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, ?_⟩)
              by_contra hgt
              have hd_gt : Nat.sqrt n + 1 ≤ d := Nat.succ_le_of_lt (Nat.not_le.mp hd.2)
              have hq_gt : Nat.sqrt n + 1 ≤ n / d := Nat.succ_le_of_lt (Nat.not_le.mp hgt)
              have hmul : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ n :=
                (Nat.mul_le_mul hd_gt hq_gt).trans_eq (Nat.mul_div_cancel' hd_dvd)
              exact absurd (Nat.lt_succ_sqrt' n) (not_lt_of_ge (by simpa [sq] using hmul))
            · intro d₁ hd₁ d₂ hd₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
              dsimp only at heq
              rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors hd₁.1) hn0, heq,
                Nat.div_div_self (Nat.dvd_of_mem_divisors hd₂.1) hn0]
        _ = Nat.sqrt n := by simp

/-- Real square-root bound on the divisor-counting function: $\sigma_0(n) \le 2 \sqrt{n}$ for all
$n \in \mathbb{N}$. -/
theorem sigma_zero_le_two_mul_sqrt (n : ℕ) : (σ 0 n : ℝ) ≤ 2 * Real.sqrt n := by
  have hnat : (σ 0 n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast sigma_zero_le_two_mul_natSqrt n
  have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' n
  linarith

private lemma riemannZeta_nat_eq_ofReal_tsum {m : ℕ} (hm : 2 ≤ m) :
    riemannZeta (m : ℂ) = ((∑' n : ℕ, 1 / (n : ℝ) ^ m : ℝ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < m), Complex.ofReal_tsum]
  exact tsum_congr fun n ↦ by simp

private lemma riemannZeta_nat_re_eq_tsum {m : ℕ} (hm : 2 ≤ m) :
    (riemannZeta (m : ℂ)).re = ∑' n : ℕ, 1 / (n : ℝ) ^ m := by
  rw [riemannZeta_nat_eq_ofReal_tsum hm, Complex.ofReal_re]

private lemma one_le_riemannZeta_nat_re {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ (riemannZeta (m : ℂ)).re := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ m) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < m)
  rw [riemannZeta_nat_re_eq_tsum hm]
  calc
    (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) ^ m := by simp
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ m := Summable.le_tsum hsum 1 (fun _ _ ↦ by positivity)

private lemma norm_riemannZeta_nat_eq_re {m : ℕ} (hm : 2 ≤ m) :
    ‖riemannZeta (m : ℂ)‖ = (riemannZeta (m : ℂ)).re := by
  have hpos : 0 ≤ (riemannZeta (m : ℂ)).re :=
    le_trans zero_le_one (one_le_riemannZeta_nat_re hm)
  conv_lhs => rw [riemannZeta_nat_eq_ofReal_tsum hm]
  rw [Complex.norm_real, Real.norm_eq_abs, ← riemannZeta_nat_re_eq_tsum hm, abs_of_nonneg hpos]

/-- Reciprocal Jordan totient bound over $\mathbb{R}$: for $2 \le m$ and $1 \le r$,
$J_m(r)^{-1} \le \mathrm{Re}\,\zeta(m) / r^m$. -/
theorem inv_jordanTotient_le_zeta_div_pow {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    (ArithmeticFunction.jordanTotient m r : ℝ)⁻¹ ≤ (riemannZeta (m : ℂ)).re / (r : ℝ) ^ m := by
  let f : ℕ → ℝ := fun n ↦ 1 / (n : ℝ) ^ m
  have hf_sum : Summable f := by
    simpa only [f, one_div] using Real.summable_nat_pow_inv.mpr (by omega : 1 < m)
  have hf_norm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    hf_sum.congr fun n ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hf_mul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := fun _ ↦ by
    dsimp only [f]; rw [Nat.cast_mul, mul_pow, one_div_mul_one_div]
  have hep := (EulerProduct.hasSum_primeSupportSet_of_summable (f := f) (by simp [f]) hf_mul
    hf_norm (F := r.primeFactors) (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)).tsum_eq
  have hgeom : ∀ p ∈ r.primeFactors, (∑' k : ℕ, f (p ^ k)) = (1 - 1 / (p : ℝ) ^ m)⁻¹ := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_pos : 0 < p := hp_prime.pos
    have hlt : 1 / (p : ℝ) ^ m < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast one_lt_pow₀ hp_prime.one_lt (by omega : m ≠ 0)
    have hcongr : (fun k : ℕ ↦ f (p ^ k)) = fun k : ℕ ↦ (1 / (p : ℝ) ^ m) ^ k := by
      ext k
      dsimp only [f]
      rw [Nat.cast_pow, ← pow_mul, mul_comm k m, pow_mul, one_div_pow]
    rw [hcongr, tsum_geometric_of_lt_one (by positivity) hlt]
  have hprod_le : (∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ) ^ m)⁻¹) ≤
      (riemannZeta (m : ℂ)).re := by
    rw [← Finset.prod_congr rfl hgeom, ← hep, riemannZeta_nat_re_eq_tsum hm]
    exact Summable.tsum_subtype_le f (Nat.primeSupportSet (r.primeFactors : Set ℕ))
      (fun a ↦ by dsimp only [f]; positivity) hf_sum
  rw [jordanTotient_eq_pow_mul_prod_primeFactors_real (by omega) hr, mul_inv,
    ← Finset.prod_inv_distrib, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hprod_le (by positivity)

/-- Complex-norm reciprocal Jordan totient bound: for $2 \le m$ and $1 \le r$,
$\lVert (J_m(r) : \mathbb{C})^{-1} \rVert \le \lVert \zeta(m) \rVert / r^m$. -/
theorem norm_inv_jordanTotient_le_zeta_div_pow {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    ‖((ArithmeticFunction.jordanTotient m r : ℂ))⁻¹‖ ≤ ‖riemannZeta (m : ℂ)‖ / (r : ℝ) ^ m := by
  rw [norm_inv, Complex.norm_natCast, norm_riemannZeta_nat_eq_re hm]
  exact inv_jordanTotient_le_zeta_div_pow hm hr

/-- Cancellation bound for the normalized Jordan–Ramanujan Fourier coefficient: for $2 \le m$ and
any $r \in \mathbb{N}$,
$\lVert \mu(r) / (J_m(r)\,\zeta(m)) \rVert \le \mathbf{1}_{r \neq 0} / r^m$. -/
theorem norm_moebius_div_jordanTotient_mul_zeta_le {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
    ‖(μ r : ℂ) / ((ArithmeticFunction.jordanTotient m r : ℂ) * riemannZeta (m : ℂ))‖ ≤
      if r = 0 then 0 else 1 / (r : ℝ) ^ m := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · rw [ite_eq_right hr0]
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hμ : ‖(μ r : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      rcases ArithmeticFunction.moebius_eq_or r with h | h | h <;> simp [h]
    have hζ_pos : 0 < ‖riemannZeta (m : ℂ)‖ := by
      rw [norm_riemannZeta_nat_eq_re hm]
      exact lt_of_lt_of_le zero_lt_one (one_le_riemannZeta_nat_re hm)
    rw [norm_div, norm_mul, div_mul_eq_div_div]
    calc
      ‖(μ r : ℂ)‖ / ‖(ArithmeticFunction.jordanTotient m r : ℂ)‖ / ‖riemannZeta (m : ℂ)‖
        ≤ 1 / ‖(ArithmeticFunction.jordanTotient m r : ℂ)‖ / ‖riemannZeta (m : ℂ)‖ := by gcongr
      _ = ‖((ArithmeticFunction.jordanTotient m r : ℂ))⁻¹‖ / ‖riemannZeta (m : ℂ)‖ := by
          rw [one_div, norm_inv]
      _ ≤ (‖riemannZeta (m : ℂ)‖ / (r : ℝ) ^ m) / ‖riemannZeta (m : ℂ)‖ := by
          gcongr; exact norm_inv_jordanTotient_le_zeta_div_pow hm hr1
      _ = 1 / (r : ℝ) ^ m := by
          have hζ_ne : ‖riemannZeta (m : ℂ)‖ ≠ 0 := hζ_pos.ne'
          field_simp

/-! ### 3. $s$-Power Totient Density and Cohen–Ramanujan Expansions -/

/-- The $s$-power totient density of order $(s, k)$ at $n$: vanishes if $s = 0$, $k = 0$, or
$n = 0$, and otherwise equals $\prod_{p \text{ prime},\, p^s \mid n} (1 - 1 / p^k)$. -/
noncomputable def powerTotientDensity (s k n : ℕ) : ℝ :=
  if s = 0 ∨ k = 0 ∨ n = 0 then 0
  else ∏ p ∈ n.primeFactors.filter (fun p ↦ p ^ s ∣ n), (1 - 1 / (p : ℝ) ^ k)

/-- Definitional expansion of `powerTotientDensity`. -/
theorem powerTotientDensity_def (s k n : ℕ) :
    powerTotientDensity s k n =
      if s = 0 ∨ k = 0 ∨ n = 0 then 0
      else ∏ p ∈ n.primeFactors.filter (fun p ↦ p ^ s ∣ n), (1 - 1 / (p : ℝ) ^ k) :=
  rfl

/-- At $s = 0$, `powerTotientDensity` vanishes identically. -/
@[simp]
theorem powerTotientDensity_zero_left (k n : ℕ) : powerTotientDensity 0 k n = 0 := by
  rw [powerTotientDensity_def, ite_eq_left (Or.inl rfl)]

/-- At $k = 0$, `powerTotientDensity` vanishes identically. -/
@[simp]
theorem powerTotientDensity_zero_middle (s n : ℕ) : powerTotientDensity s 0 n = 0 := by
  rw [powerTotientDensity_def, ite_eq_left (Or.inr (Or.inl rfl))]

/-- At $n = 0$, `powerTotientDensity` vanishes identically. -/
@[simp]
theorem powerTotientDensity_zero_right (s k : ℕ) : powerTotientDensity s k 0 = 0 := by
  rw [powerTotientDensity_def, ite_eq_left (Or.inr (Or.inr rfl))]

/-- Nonnegativity of `powerTotientDensity` for all $s, k, n \in \mathbb{N}$. -/
theorem powerTotientDensity_nonneg (s k n : ℕ) : 0 ≤ powerTotientDensity s k n := by
  rw [powerTotientDensity_def]
  split_ifs
  · exact le_rfl
  · refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_pos : 0 < p := hp_prime.pos
    have hpk : (1 : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k p hp_pos
    have hdiv : 1 / (p : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr hpk
    linarith

/-- Strict positivity of `powerTotientDensity` for $1 \le s$, $1 \le k$, and $1 \le n$. -/
theorem powerTotientDensity_pos {s k n : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    0 < powerTotientDensity s k n := by
  rw [powerTotientDensity_def, ite_eq_right (by omega)]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hp_pos : 0 < p := hp_prime.pos
  have hpk : (1 : ℝ) < (p : ℝ) ^ k := by
    exact_mod_cast one_lt_pow₀ hp_prime.one_lt (by omega : k ≠ 0)
  have hdiv : 1 / (p : ℝ) ^ k < 1 := (div_lt_one (by positivity)).mpr hpk
  linarith

/-- Upper bound `powerTotientDensity s k n ≤ 1` for all $s, k, n \in \mathbb{N}$. -/
theorem powerTotientDensity_le_one (s k n : ℕ) : powerTotientDensity s k n ≤ 1 := by
  rw [powerTotientDensity_def]
  split_ifs
  · exact zero_le_one
  · refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_pos : 0 < p := hp_prime.pos
      have hpk : (1 : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k p hp_pos
      have hdiv : 1 / (p : ℝ) ^ k ≤ 1 := (div_le_one (by positivity)).mpr hpk
      linarith
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_pos : 0 < p := hp_prime.pos
      have hdiv : 0 ≤ 1 / (p : ℝ) ^ k := by positivity
      linarith

/-- On $s$-th powers $n^s$ ($1 \le s, k, n$), `powerTotientDensity s k (n ^ s)` equals the
Jordan totient density $J_k(n) / n^k$. -/
theorem powerTotientDensity_pow_eq_jordanTotient_div {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    powerTotientDensity s k (n ^ s) = (ArithmeticFunction.jordanTotient k n : ℝ) / (n : ℝ) ^ k := by
  have hns_pos : 1 ≤ n ^ s := Nat.one_le_pow s n hn
  have hfilt : (n ^ s).primeFactors.filter (fun p ↦ p ^ s ∣ n ^ s) = n.primeFactors := by
    rw [Nat.primeFactors_pow n (by omega)]
    exact Finset.filter_true_of_mem fun p hp ↦
      pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) s
  have hn_pow_ne : (n : ℝ) ^ k ≠ 0 := by positivity
  rw [powerTotientDensity_def, ite_eq_right (by omega), hfilt,
    jordanTotient_eq_pow_mul_prod_primeFactors_real hk hn, mul_div_cancel_left₀ _ hn_pow_ne]

/-- At $s = 1$, `powerTotientDensity 1 k n` coincides with $J_k(n) / n^k$. -/
theorem powerTotientDensity_one_left {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    powerTotientDensity 1 k n = (ArithmeticFunction.jordanTotient k n : ℝ) / (n : ℝ) ^ k := by
  simpa only [pow_one] using powerTotientDensity_pow_eq_jordanTotient_div le_rfl hk hn

private lemma kleeTotient_prime_pow_real {s p e : ℕ} (hs : 1 ≤ s) (hp : p.Prime) (he : 1 ≤ e) :
    (ArithmeticFunction.kleeTotient s (p ^ e) : ℝ) =
      ((p ^ e : ℕ) : ℝ) * if p ^ s ∣ p ^ e then (1 - 1 / (p : ℝ) ^ s) else 1 := by
  have hp_pos : 0 < p := hp.pos
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp_pos
  have hsum := ArithmeticFunction.kleeTotient_eq_sum_moebius_int hs hpe_pos
  have hdvd_iff : p ^ s ∣ p ^ e ↔ s ≤ e :=
    (hp.pow_dvd_iff_le_factorization (pow_ne_zero e hp.ne_zero)).trans (by simp [hp])
  by_cases hse : s ≤ e
  · have hdvd : p ^ s ∣ p ^ e := hdvd_iff.mpr hse
    rw [ite_eq_left hdvd]
    have hsub : (p ^ e).divisors.filter (fun d ↦ d ^ s ∣ p ^ e) =
        ((Finset.range (e + 1)).filter (fun j ↦ j * s ≤ e)).map
          ⟨(p ^ ·), Nat.pow_right_injective hp.one_lt⟩ := by
      ext d
      simp only [Finset.mem_filter, Nat.divisors_prime_pow hp, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨j, hj, rfl⟩, hjd⟩
        rw [← pow_mul] at hjd
        exact ⟨j, ⟨hj, (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hjd⟩, rfl⟩
      · rintro ⟨j, ⟨hj, hjs⟩, rfl⟩
        exact ⟨⟨j, hj, rfl⟩, by rw [← pow_mul]; exact pow_dvd_pow p hjs⟩
    rw [hsub, Finset.sum_map] at hsum
    simp only [Function.Embedding.coeFn_mk] at hsum
    have hpair : ∑ j ∈ (Finset.range (e + 1)).filter (fun j ↦ j * s ≤ e),
        μ (p ^ j) * ((p ^ e / (p ^ j) ^ s : ℕ) : ℤ) =
          ((p ^ e : ℕ) : ℤ) - ((p ^ (e - s) : ℕ) : ℤ) := by
      have h0 : (0 : ℕ) ∈ (Finset.range (e + 1)).filter (fun j ↦ j * s ≤ e) := by simp
      have h1 : (1 : ℕ) ∈ (Finset.range (e + 1)).filter (fun j ↦ j * s ≤ e) := by simp; omega
      rw [← Finset.sum_erase_add _ _ h0, ← Finset.sum_erase_add _ _
        (Finset.mem_erase.mpr ⟨by decide, h1⟩)]
      have hrest :
          ∑ x ∈ (((Finset.range (e + 1)).filter (fun j ↦ j * s ≤ e)).erase 0).erase 1,
            μ (p ^ x) * ((p ^ e / (p ^ x) ^ s : ℕ) : ℤ) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        rw [ArithmeticFunction.moebius_apply_prime_pow hp hj0, ite_eq_right hj1, zero_mul]
      rw [hrest, zero_add, pow_one, ArithmeticFunction.moebius_apply_prime hp, pow_zero,
        ArithmeticFunction.moebius_apply_one, one_pow, Nat.div_one, Nat.pow_div hse hp_pos]
      ring
    rw [hpair] at hsum
    have hcast : (ArithmeticFunction.kleeTotient s (p ^ e) : ℝ) =
        ((p ^ e : ℕ) : ℝ) - ((p ^ (e - s) : ℕ) : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) hsum
    have hps_ne : (p : ℝ) ^ s ≠ 0 := by positivity
    have hexp : ((p ^ e : ℕ) : ℝ) = ((p ^ (e - s) : ℕ) : ℝ) * (p : ℝ) ^ s := by
      rw [Nat.cast_pow, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hse]
    rw [hcast, hexp]
    field_simp
  · have hndvd : ¬ p ^ s ∣ p ^ e := mt hdvd_iff.mp hse
    rw [ite_eq_right hndvd, mul_one]
    have hfilt : (p ^ e).divisors.filter (fun d ↦ d ^ s ∣ p ^ e) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.divisors_prime_pow hp, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hjd⟩
        rcases eq_or_ne j 0 with rfl | hj0
        · exact pow_zero p
        · exfalso
          rw [← pow_mul] at hjd
          have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hjd
          have hge : s ≤ j * s := Nat.le_mul_of_pos_left s (Nat.pos_of_ne_zero hj0)
          omega
      · rintro rfl
        exact ⟨⟨0, by omega, pow_zero p⟩, by simp⟩
    rw [hfilt, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, one_pow, Nat.div_one,
      one_mul] at hsum
    exact_mod_cast hsum

/-- At $k = s$, `powerTotientDensity s s n` coincides with Klee's totient density
$\Phi_s(n) / n$ for $1 \le s$ and $1 \le n$. -/
theorem powerTotientDensity_self_eq_kleeTotient_div {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    powerTotientDensity s s n = (ArithmeticFunction.kleeTotient s n : ℝ) / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hn_real : (n : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hn_real, powerTotientDensity_def, ite_eq_right (by omega)]
  have hn_prod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p ^ (n.factorization p) : ℕ) : ℝ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
  rw [(ArithmeticFunction.isMultiplicative_kleeTotient hs).multiplicative_factorization _ hn0,
    Finsupp.prod, Nat.support_factorization, Nat.cast_prod, Finset.prod_filter,
    hn_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv_pos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hdvd_eq : p ^ s ∣ n ↔ p ^ s ∣ p ^ (n.factorization p) := by
    rw [hp_prime.pow_dvd_iff_le_factorization hn0,
      hp_prime.pow_dvd_iff_le_factorization (pow_ne_zero _ hp_prime.ne_zero)]
    simp [hp_prime]
  rw [kleeTotient_prime_pow_real hs hp_prime hv_pos, mul_comm]
  congr 1
  by_cases hps : p ^ s ∣ n
  · rw [ite_eq_left hps, ite_eq_left (hdvd_eq.mp hps)]
  · rw [ite_eq_right hps, ite_eq_right (mt hdvd_eq.mpr hps)]

/-- Absolute summability of the Möbius–Jordan–Cohen–Ramanujan series
$\sum_{q=1}^\infty \frac{\mu(q)}{J_{s+k}(q)} c_q^s(n)$ for all positive integers $s, k, n \ge 1$. -/
theorem summable_norm_moebius_div_jordanTotient_mul_cohenRamanujanSum {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun q : ℕ ↦
      ‖((μ q : ℂ) / (ArithmeticFunction.jordanTotient (s + k) q : ℂ)) *
        Complex.cohenRamanujanSum s q (n : ℤ)‖) := by
  have hm : 2 ≤ s + k := by omega
  let C : ℝ := 2 * (n : ℝ) * ‖riemannZeta ((s + k : ℕ) : ℂ)‖
  have hbase : Summable (fun q : ℕ ↦ C * (1 / (q : ℝ) ^ (3 / 2 : ℝ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hbase
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [C, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hμ : ‖(μ q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      rcases ArithmeticFunction.moebius_eq_or q with h | h | h <;> simp [h]
    have hJ : ‖((ArithmeticFunction.jordanTotient (s + k) q : ℂ))⁻¹‖ ≤
        ‖riemannZeta ((s + k : ℕ) : ℂ)‖ / (q : ℝ) ^ 2 := by
      refine (norm_inv_jordanTotient_le_zeta_div_pow hm hq1).trans ?_
      gcongr
      exact_mod_cast hq1
    have hc : ‖Complex.cohenRamanujanSum s q (n : ℤ)‖ ≤ (n : ℝ) * (2 * (q : ℝ) ^ (1 / 2 : ℝ)) := by
      have hn_int : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
      have h1 := Complex.norm_cohenRamanujanSum_le_natAbs_mul_sigma_zero s q hn_int
      rw [Int.natAbs_natCast] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
      rw [← Real.sqrt_eq_rpow]
      exact sigma_zero_le_two_mul_sqrt q
    have hrpow : (q : ℝ) ^ (1 / 2 : ℝ) / (q : ℝ) ^ 2 = 1 / (q : ℝ) ^ (3 / 2 : ℝ) := by
      have hq_pos : 0 < (q : ℝ) := by positivity
      have hmul : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (3 / 2 : ℝ) = (q : ℝ) ^ 2 := by
        rw [← Real.rpow_add hq_pos, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
      rw [div_eq_div_iff (by positivity) (by positivity), one_mul, hmul]
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    calc
      (‖(μ q : ℂ)‖ * ‖((ArithmeticFunction.jordanTotient (s + k) q : ℂ))⁻¹‖) *
          ‖Complex.cohenRamanujanSum s q (n : ℤ)‖
        ≤ (1 * (‖riemannZeta ((s + k : ℕ) : ℂ)‖ / (q : ℝ) ^ 2)) *
            ((n : ℝ) * (2 * (q : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
      _ = C * ((q : ℝ) ^ (1 / 2 : ℝ) / (q : ℝ) ^ 2) := by dsimp only [C]; ring
      _ = C * (1 / (q : ℝ) ^ (3 / 2 : ℝ)) := by rw [hrpow]

private lemma prime_eulerFactor_cohenRamanujan {s k n : ℕ} (hk : 1 ≤ k) (p : Nat.Primes) :
    1 - Complex.cohenRamanujanSum s (p : ℕ) (n : ℤ) /
        (ArithmeticFunction.jordanTotient (s + k) (p : ℕ) : ℂ) =
      (if (p : ℕ) ^ s ∣ n then (1 - 1 / (p : ℂ) ^ k) else 1) *
        (1 - (p : ℂ) ^ (-((s : ℂ) + (k : ℂ))))⁻¹ := by
  have hp : (p : ℕ).Prime := p.2
  have hpsk_gt : 1 < (p : ℕ) ^ (s + k) := one_lt_pow₀ hp.one_lt (by omega)
  have hp_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpk_ne : ((p : ℕ) : ℂ) ^ k ≠ 0 := pow_ne_zero k hp_ne
  have hpsk_ne : ((p : ℕ) : ℂ) ^ (s + k) ≠ 0 := pow_ne_zero (s + k) hp_ne
  have hsub_ne : ((p : ℕ) : ℂ) ^ (s + k) - 1 ≠ 0 := by
    intro h0
    have hnat : (p : ℕ) ^ (s + k) = 1 := by exact_mod_cast sub_eq_zero.mp h0
    omega
  have hJ : (ArithmeticFunction.jordanTotient (s + k) (p : ℕ) : ℂ) =
      ((p : ℕ) : ℂ) ^ (s + k) - 1 := by
    rw [ArithmeticFunction.jordanTotient_apply_prime hp, Nat.cast_sub hpsk_gt.le,
      Nat.cast_pow, Nat.cast_one]
  have hcpow : ((p : ℕ) : ℂ) ^ (-((s : ℂ) + (k : ℂ))) = 1 / ((p : ℕ) : ℂ) ^ (s + k) := by
    rw [← Nat.cast_add, Complex.cpow_neg, Complex.cpow_natCast, one_div]
  have hdvd_iff : (((p : ℕ) ^ s : ℕ) : ℤ) ∣ (n : ℤ) ↔ (p : ℕ) ^ s ∣ n := Int.natCast_dvd_natCast
  rw [Complex.cohenRamanujanSum_prime hp (n : ℤ), hJ, hcpow]
  by_cases hdvd : (p : ℕ) ^ s ∣ n
  · rw [ite_eq_left (hdvd_iff.mpr hdvd), ite_eq_left hdvd, Nat.cast_pow, pow_add]
    have hps_ne : ((p : ℕ) : ℂ) ^ s ≠ 0 := pow_ne_zero s hp_ne
    have hpsk_ne' : ((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ k ≠ 0 := mul_ne_zero hps_ne hpk_ne
    have hsub_ne' : ((p : ℕ) : ℂ) ^ s * ((p : ℕ) : ℂ) ^ k - 1 ≠ 0 := by rwa [← pow_add]
    field_simp; ring
  · rw [ite_eq_right (mt hdvd_iff.mp hdvd), ite_eq_right hdvd, one_mul]
    field_simp; ring

/-- Exact Euler-product evaluation of the Cohen–Ramanujan series at an arbitrary positive integer
$n$: for $1 \le s, k, n$,
$\sum_{q=1}^\infty \frac{\mu(q)}{J_{s+k}(q)} c_q^s(n)
  = \zeta(s + k) \prod_{p^s \mid n} (1 - p^{-k})$. -/
theorem powerTotientDensity_mul_zeta_eq_tsum {s k n : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (powerTotientDensity s k n : ℂ) * riemannZeta ((s : ℂ) + (k : ℂ)) =
      ∑' q : ℕ, ((μ q : ℂ) / (ArithmeticFunction.jordanTotient (s + k) q : ℂ)) *
        Complex.cohenRamanujanSum s q (n : ℤ) := by
  let G : ℕ → ℂ := fun q ↦
    Complex.cohenRamanujanSum s q (n : ℤ) / (ArithmeticFunction.jordanTotient (s + k) q : ℂ)
  have hrew : ∀ q : ℕ,
      ((μ q : ℂ) / (ArithmeticFunction.jordanTotient (s + k) q : ℂ)) *
        Complex.cohenRamanujanSum s q (n : ℤ) = G q * (μ q : ℂ) := fun _ ↦ by
    dsimp only [G]; ring
  simp_rw [hrew]
  have hG₁ : G 1 = 1 := by simp [G, Complex.cohenRamanujanSum_one_middle hs]
  have hGmul : ∀ {a b : ℕ}, 0 < a → 0 < b → a.Coprime b → G (a * b) = G a * G b := by
    intro a b _ _ hab
    dsimp only [G]
    rw [Complex.cohenRamanujanSum_mul_of_coprime hab,
      (ArithmeticFunction.isMultiplicative_jordanTotient (s + k)).map_mul_of_coprime hab,
      Nat.cast_mul, div_mul_div_comm]
  have hsum : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖) :=
    (summable_norm_moebius_div_jordanTotient_mul_cohenRamanujanSum hs hk hn).congr fun q ↦ by
      rw [hrew]
  rw [EulerProduct.tsum_mul_moebius_eq_tprod hG₁ hGmul hsum]
  let h : Nat.Primes → ℂ := fun p ↦ if (p : ℕ) ^ s ∣ n then (1 - 1 / (p : ℂ) ^ k) else 1
  let S := n.primeFactors.filter (fun p ↦ p ^ s ∣ n)
  let F : Finset Nat.Primes := S.attach.map
    ⟨fun p ↦ (⟨p.1, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp p.2).1⟩ : Nat.Primes),
      fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq)⟩
  have hh_supp : ∀ p : Nat.Primes, p ∉ F → h p = 1 := by
    intro p hpF
    refine ite_eq_right fun hdvd ↦ hpF ?_
    have hmem : (p : ℕ) ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨p.2, (dvd_pow_self (p : ℕ) (by omega)).trans hdvd, by omega⟩, hdvd⟩
    exact Finset.mem_map.mpr ⟨⟨p.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  have hh_fin : Function.mulSupport h ⊆ (F : Set Nat.Primes) :=
    Function.mulSupport_subset_iff'.mpr hh_supp
  have hh_prod : HasProd h (powerTotientDensity s k n : ℂ) := by
    have hmult : Multipliable h :=
      multipliable_of_hasFiniteMulSupport (F.finite_toSet.subset hh_fin)
    have htprod : ∏' p : Nat.Primes, h p = (powerTotientDensity s k n : ℂ) := by
      rw [tprod_eq_prod hh_supp, powerTotientDensity_def, ite_eq_right (by omega),
        Complex.ofReal_prod]
      refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) (fun p hp ↦ ?_)
        (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · rcases Finset.mem_map.mp hp with ⟨q, _, hqp⟩
        exact (congrArg Subtype.val hqp) ▸ q.2
      · exact ⟨⟨p, Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩,
          Finset.mem_map.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩, rfl⟩
      · rcases Finset.mem_map.mp hp with ⟨q, _, hqp⟩
        have hp_S : (p : ℕ) ∈ S := (congrArg Subtype.val hqp) ▸ q.2
        dsimp only [h]
        rw [ite_eq_left (Finset.mem_filter.mp hp_S).2]
        simp
    exact htprod ▸ hmult.hasProd
  have hre : 1 < ((s : ℂ) + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hζ_prod := riemannZeta_eulerProduct_hasProd hre
  have hmul_prod := (hh_prod.mul hζ_prod).congr_fun fun p ↦
    prime_eulerFactor_cohenRamanujan (s := s) (n := n) hk p
  exact hmul_prod.tprod_eq.symm

/-- `HasSum` form of `powerTotientDensity_mul_zeta_eq_tsum`. -/
theorem hasSum_powerTotientDensity_mul_zeta {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun q : ℕ ↦
      ((μ q : ℂ) / (ArithmeticFunction.jordanTotient (s + k) q : ℂ)) *
        Complex.cohenRamanujanSum s q (n : ℤ))
      ((powerTotientDensity s k n : ℂ) * riemannZeta ((s : ℂ) + (k : ℂ))) := by
  rw [powerTotientDensity_mul_zeta_eq_tsum hs hk hn]
  exact (summable_norm_moebius_div_jordanTotient_mul_cohenRamanujanSum hs hk hn).of_norm.hasSum

/-- Absolute summability of the normalized Cohen–Ramanujan expansion of `powerTotientDensity`. -/
theorem summable_norm_moebius_div_jordanTotient_mul_zeta_mul_cohenRamanujanSum {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun q : ℕ ↦
      ‖((μ q : ℂ) /
          ((ArithmeticFunction.jordanTotient (s + k) q : ℂ) *
            riemannZeta ((s : ℂ) + (k : ℂ)))) *
        Complex.cohenRamanujanSum s q (n : ℤ)‖) := by
  have h := (summable_norm_moebius_div_jordanTotient_mul_cohenRamanujanSum hs hk hn).mul_left
    ‖(riemannZeta ((s : ℂ) + (k : ℂ)))⁻¹‖
  refine h.congr fun q ↦ ?_
  rw [← norm_mul]
  congr 1
  ring

/-- Normalized `HasSum` Cohen–Ramanujan expansion of `powerTotientDensity s k n` for
$1 \le s, k, n$. -/
theorem hasSum_powerTotientDensity {s k n : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun q : ℕ ↦
      ((μ q : ℂ) /
        ((ArithmeticFunction.jordanTotient (s + k) q : ℂ) *
          riemannZeta ((s : ℂ) + (k : ℂ)))) *
        Complex.cohenRamanujanSum s q (n : ℤ))
      (powerTotientDensity s k n : ℂ) := by
  have hre : 1 < ((s : ℂ) + (k : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hζ_ne : riemannZeta ((s : ℂ) + (k : ℂ)) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have hmul := (hasSum_powerTotientDensity_mul_zeta hs hk hn).mul_right
    (riemannZeta ((s : ℂ) + (k : ℂ)))⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hζ_ne, mul_one] at hmul
  exact hmul.congr_fun fun _ ↦ by ring

/-- Normalized `tsum` Cohen–Ramanujan expansion of `powerTotientDensity s k n` for
$1 \le s, k, n$. -/
theorem powerTotientDensity_eq_tsum {s k n : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (powerTotientDensity s k n : ℂ) =
      ∑' q : ℕ, ((μ q : ℂ) /
        ((ArithmeticFunction.jordanTotient (s + k) q : ℂ) *
          riemannZeta ((s : ℂ) + (k : ℂ)))) *
        Complex.cohenRamanujanSum s q (n : ℤ) :=
  (hasSum_powerTotientDensity hs hk hn).tsum_eq.symm

/-- Cohen–Ramanujan series expansion for Jordan's totient function: for positive integers
$s, k, n \ge 1$,
$\frac{J_k(n)}{n^k}\,\zeta(s + k) = \sum_{q=1}^\infty \frac{\mu(q)}{J_{s+k}(q)}\,c_q^s(n^s)$. -/
theorem jordanTotient_div_pow_mul_zeta_eq_tsum {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((ArithmeticFunction.jordanTotient k n : ℂ) / (n : ℂ) ^ k) *
        riemannZeta ((s : ℂ) + (k : ℂ)) =
      ∑' q : ℕ, ((μ q : ℂ) / (ArithmeticFunction.jordanTotient (s + k) q : ℂ)) *
        Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ) := by
  have h := powerTotientDensity_mul_zeta_eq_tsum hs hk (Nat.one_le_pow s n hn)
  rw [powerTotientDensity_pow_eq_jordanTotient_div hs hk hn] at h
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow] using h

/-- `HasSum` form of the Cohen–Ramanujan series expansion for Jordan's totient function. -/
theorem hasSum_cohenRamanujan_jordanTotient {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun q : ℕ ↦
      ((μ q : ℂ) / (ArithmeticFunction.jordanTotient (s + k) q : ℂ)) *
        Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ))
      (((ArithmeticFunction.jordanTotient k n : ℂ) / (n : ℂ) ^ k) *
        riemannZeta ((s : ℂ) + (k : ℂ))) := by
  have h := hasSum_powerTotientDensity_mul_zeta hs hk (Nat.one_le_pow s n hn)
  rw [powerTotientDensity_pow_eq_jordanTotient_div hs hk hn] at h
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow] using h

/-- Normalized `HasSum` Cohen–Ramanujan expansion of $J_k(n) / n^k$ at argument $n^s$. -/
theorem hasSum_cohenRamanujan_jordanTotient_div_zeta {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun q : ℕ ↦
      ((μ q : ℂ) /
        ((ArithmeticFunction.jordanTotient (s + k) q : ℂ) *
          riemannZeta ((s : ℂ) + (k : ℂ)))) *
        Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ))
      ((ArithmeticFunction.jordanTotient k n : ℂ) / (n : ℂ) ^ k) := by
  have h := hasSum_powerTotientDensity hs hk (Nat.one_le_pow s n hn)
  rw [powerTotientDensity_pow_eq_jordanTotient_div hs hk hn] at h
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow] using h

/-- Sivaramakrishnan's $s$-vector trigonometric expansion for Jordan's totient function: for
positive integers $s, k, n \ge 1$,
$\frac{J_k(n)}{n^k}\,\zeta(s + k) = \sum_{r=1}^\infty \frac{\mu(r)}{J_{s+k}(r)}\,c^s(n, r)$. -/
theorem jordanTotient_div_pow_mul_zeta_eq_tsum_cohenVectorSum {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((ArithmeticFunction.jordanTotient k n : ℂ) / (n : ℂ) ^ k) *
        riemannZeta ((s : ℂ) + (k : ℂ)) =
      ∑' r : ℕ, ((μ r : ℂ) / (ArithmeticFunction.jordanTotient (s + k) r : ℂ)) *
        cohenVectorSum s r (n : ℤ) := by
  rw [jordanTotient_div_pow_mul_zeta_eq_tsum hs hk hn]
  refine tsum_congr fun r ↦ ?_
  rw [cohenVectorSum_eq_cohenRamanujanSum_pow, Nat.cast_pow]

/-- `HasSum` form of Sivaramakrishnan's $s$-vector expansion for Jordan's totient function. -/
theorem hasSum_cohenVectorSum_jordanTotient {s k n : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun r : ℕ ↦
      ((μ r : ℂ) / (ArithmeticFunction.jordanTotient (s + k) r : ℂ)) *
        cohenVectorSum s r (n : ℤ))
      (((ArithmeticFunction.jordanTotient k n : ℂ) / (n : ℂ) ^ k) *
        riemannZeta ((s : ℂ) + (k : ℂ))) := by
  refine (hasSum_cohenRamanujan_jordanTotient hs hk hn).congr_fun fun r ↦ ?_
  rw [cohenVectorSum_eq_cohenRamanujanSum_pow, Nat.cast_pow]

/-- Integer-valued Ramanujan-sum formulation of Ramanujan's expansion over all $r \in \mathbb{N}$:
for $1 \le k$ and $1 \le n$,
$\frac{J_k(n)}{n^k}\,\zeta(k + 1)
  = \sum_{r=0}^\infty \frac{\mu(r)}{J_{k+1}(r)}\,c_r^{\mathbb{Z}}(n)$. -/
theorem ramanujan_jordanTotient_expansion_int {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((ArithmeticFunction.jordanTotient k n : ℂ) / (n : ℂ) ^ k) *
        riemannZeta ((k : ℂ) + 1) =
      ∑' r : ℕ, ((μ r : ℂ) / (ArithmeticFunction.jordanTotient (k + 1) r : ℂ)) *
        (ZMod.intRamanujanSum r (n : ℤ) : ℂ) := by
  have h1 := jordanTotient_div_pow_mul_zeta_eq_tsum (s := 1) le_rfl hk hn
  rw [show (k : ℂ) + 1 = ((1 : ℕ) : ℂ) + (k : ℂ) by simp [add_comm], h1, pow_one,
    show k + 1 = 1 + k by omega]
  exact tsum_congr fun r ↦ by rw [Complex.cohenRamanujanSum_one_order_int]

/-- Ramanujan's classical series expansion for Jordan's totient function over $\mathbb{N}_+$: for
$1 \le k$ and $1 \le n$,
$\frac{J_k(n)}{n^k}\,\zeta(k + 1) = \sum_{r=1}^\infty \frac{\mu(r)}{J_{k+1}(r)}\,c_r(n)$. -/
theorem ramanujan_jordanTotient_expansion {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((ArithmeticFunction.jordanTotient k n : ℂ) / (n : ℂ) ^ k) *
        riemannZeta ((k : ℂ) + 1) =
      ∑' r : ℕ+, ((μ (r : ℕ) : ℂ) / (ArithmeticFunction.jordanTotient (k + 1) (r : ℕ) : ℂ)) *
        ZMod.ramanujanSum (r : ℕ) (n : ZMod (r : ℕ)) := by
  rw [ramanujan_jordanTotient_expansion_int hk hn]
  have hsum : Summable (fun r : ℕ ↦
      ((μ r : ℂ) / (ArithmeticFunction.jordanTotient (k + 1) r : ℂ)) *
        (ZMod.intRamanujanSum r (n : ℤ) : ℂ)) := by
    refine (summable_norm_moebius_div_jordanTotient_mul_cohenRamanujanSum (s := 1)
      le_rfl hk hn).of_norm.congr fun r ↦ ?_
    rw [show 1 + k = k + 1 by omega, Complex.cohenRamanujanSum_one_order_int]
  simp_rw [ZMod.ramanujanSum_natCast_eq_intRamanujanSum]
  rw [hsum.tsum_eq_zero_add, ZMod.intRamanujanSum_zero_left, Int.cast_zero, mul_zero, zero_add,
    ← tsum_pnat_eq_tsum_succ (f := fun r : ℕ ↦
      ((μ r : ℂ) / (ArithmeticFunction.jordanTotient (k + 1) r : ℂ)) *
        (ZMod.intRamanujanSum r (n : ℤ) : ℂ))]

private lemma riemannZeta_two_ne_riemannZeta_three :
    riemannZeta 2 ≠ riemannZeta 3 := by
  intro heq
  have hre : (riemannZeta ((2 : ℕ) : ℂ)).re = (riemannZeta ((3 : ℕ) : ℂ)).re := by
    simpa using congrArg Complex.re heq
  rw [riemannZeta_nat_re_eq_tsum (by decide : 2 ≤ 2),
    riemannZeta_nat_re_eq_tsum (by decide : 2 ≤ 3)] at hre
  have hsum2 : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 2) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have hsum3 : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ 3) := by
    simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)
  have hle : ∀ m : ℕ, 1 / (m : ℝ) ^ 3 ≤ 1 / (m : ℝ) ^ 2 := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      gcongr; norm_num
  have hlt : 1 / ((2 : ℕ) : ℝ) ^ 3 < 1 / ((2 : ℕ) : ℝ) ^ 2 := by norm_num
  linarith [hsum3.tsum_lt_tsum hle hlt hsum2]

/-- Discrepancy witness for mismatched index $s \neq k$ in Ramanujan's expansion: at $k = 1$,
$s = 2$, and $n = 1$, $\frac{J_1(1)}{1^1}\zeta(1 + 1) = \zeta(2)$ whereas
$\sum_{r=1}^\infty \frac{\mu(r)}{J_{2+1}(r)} c_r(1) = \zeta(3)$, so equality fails. -/
theorem ramanujan_identity_s_ne_k_counterexample :
    ((ArithmeticFunction.jordanTotient 1 1 : ℂ) / (1 : ℂ) ^ 1) *
        riemannZeta ((1 : ℂ) + 1) ≠
      ∑' r : ℕ+, ((μ (r : ℕ) : ℂ) / (ArithmeticFunction.jordanTotient (2 + 1) (r : ℕ) : ℂ)) *
        ZMod.ramanujanSum (r : ℕ) (1 : ZMod (r : ℕ)) := by
  have hrhs := ramanujan_jordanTotient_expansion (k := 2) (n := 1) (by decide) le_rfl
  simp only [ArithmeticFunction.jordanTotient_one, Nat.cast_one, one_pow, div_one, one_mul]
    at hrhs ⊢
  rw [← hrhs]; norm_num; exact riemannZeta_two_ne_riemannZeta_three

/-- Integer-Ramanujan-sum counterpart of `ramanujan_identity_s_ne_k_counterexample` over
$r \in \mathbb{N}$. -/
theorem ramanujan_identity_s_ne_k_counterexample_int :
    ((ArithmeticFunction.jordanTotient 1 1 : ℂ) / (1 : ℂ) ^ 1) *
        riemannZeta ((1 : ℂ) + 1) ≠
      ∑' r : ℕ, ((μ r : ℂ) / (ArithmeticFunction.jordanTotient (2 + 1) r : ℂ)) *
        (ZMod.intRamanujanSum r 1 : ℂ) := by
  have hrhs := ramanujan_jordanTotient_expansion_int (k := 2) (n := 1) (by decide) le_rfl
  simp only [ArithmeticFunction.jordanTotient_one, Nat.cast_one, one_pow, div_one, one_mul,
    Nat.cast_ofNat] at hrhs ⊢
  rw [← hrhs]; norm_num; exact riemannZeta_two_ne_riemannZeta_three

end Papers.arxiv_2503_12027
