module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Chnaras, Noah Kupinsky, "The
   Structure and Degrees of Polynomials Computing Square Roots $\mod p$", arXiv:2511.22881,
   https://arxiv.org/abs/2511.22881. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2511_22881.Defs
public import Papers.arxiv_2511_22881.FourierInterpolation
import Mathlib.Algebra.Group.AddChar
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Solutions to Signed Half Sums and Top-Degree Square-Root Polynomials

This module formalizes exact character-sum counting of signed half-sum vanishing sets, top-degree
square-root polynomial counts, and exact coefficient-vanishing probabilities and non-independence
modulo an odd prime $p$, following Chnaras and Kupinsky (`arXiv:2511.22881v1`), proved under
standard Lean axioms.

## Main declarations

- `prod_primitiveRoot_add_inv_eq_legendreSym`, `prod_exp_two_pi_I_div_add_inv_eq_legendreSym`,
  `prod_stdAddChar_add_neg_eq_legendreSym`: cyclotomic cosine product identity
  $\prod_{k=1}^{(p-1)/2} (\zeta_p^k + \zeta_p^{-k}) = \bigl(\frac{2}{p}\bigr)$ for any primitive
  $p$-th root of unity $\zeta_p \in \mathbb{C}$ and for $\zeta_p = e^{2\pi i / p}$.
- `card_signedHalfSumZeroSet_eq_sum_stdAddChar`, `sum_units_prod_stdAddChar_eq_intCast`: additive
  character expansion of $|V_{d,\ell}|$ via `ZMod.stdAddChar` without coprimality on $\ell$, and
  integrality of the character-product sum over $\mathbb{F}_p^\times$.
- `prod_stdAddChar_units_mul_zpow_eq`, `card_signedHalfSumZeroSet_eq_prod_primitiveRoot`,
  `card_signedHalfSumZeroSet_of_coprime`, `card_signedHalfSumZeroSet_of_coprime_rat`: exact count
  $|V_{r,\ell}| = \frac{1}{p}\bigl(2^r + (p - 1)\bigl(\frac{2}{p}\bigr)\bigr)$ whenever
  $\gcd(\ell, p - 1) = 1$.
- `card_reducedSquareRootPolys_coeff_eq_zero_eq_card_signedHalfSumZeroSet`,
  `card_reducedSquareRootPolys_coeff_eq_zero`, `card_reducedSquareRootPolys_coeff_eq_zero_rat`,
  `prob_coeff_eq_zero_sub_inv_eq`, `prob_coeff_eq_zero_sub_inv_le`: exact count and asymptotic
  probability $|\mathbb{P}(c_k = 0) - 1/p| \le 2^{-r}$ for $\gcd(1 - 2k, p - 1) = 1$.
- `not_independent_coeff_eq_zero_p11`: non-independence of $\{c_0 = 0\}$ and $\{c_1 = 0\}$ on
  `reducedSquareRootPolys 11`.
- `gcd_four_sub_prime_sub_one_eq`, `gcd_four_sub_prime_sub_one`,
  `card_reducedSquareRootPolys_natDegree_eq_sub_one_int`,
  `card_reducedSquareRootPolys_natDegree_eq_sub_one`: exact count of reduced square-root polynomials
  of top degree $r - 1$ when $p - 1 = 2^s q$ and $3 \nmid q$.
- `counterexample_intro_corollary_top_degree_p5`: disproof at $p = 5$ of the unsubtracted top-degree
  count formula, which counts $\{f : c_{r-1} = 0\}$ rather than $\{f : \deg f = r - 1\}$.

## Source correspondence

- `main.tex:102–114` (`main th: counting solutions`, asymptotic probability, Corollary 1.5)
- `main.tex:1394–1473` (`th: V_l count`, `eq: V_l count`)
- `main.tex:1475–1484` (`lem:prod-zeta-2`)
- `main.tex:1486–1506` (Remark 6.3, general $\ell$ without coprimality)
- `main.tex:1510–1527` (Corollary 6.4, count of $\deg f = r - 1$ when $3 \nmid q$)
- `main.tex:1534–1566` (Conjecture 6.5 and Remark 6.6(1)–(2))

## Formalization Notes

- In Section 1.2, Corollary 1.5 (`main.tex:109–113`) omits the $2^r - \cdots$ complementation
  present in Corollary 6.4 (`main.tex:1510–1516`), displaying $\frac{1}{p}(2^r + (p - 1)(2/p))$
  (the count of $\{f \in \mathcal{F}_{\mathrm{red}} : c_{r-1} = 0\}$) in place of
  $2^r - \frac{1}{p}(2^r + (p - 1)(2/p))$ (witnessed at $p = 5$ in
  `counterexample_intro_corollary_top_degree_p5`; see also `main.tex:1525`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_22881

open Polynomial Finset

/-! ### Cyclotomic cosine product and the Legendre symbol $\bigl(\frac{2}{p}\bigr)$ -/

/-- Parity identity matching $(-1)^{r - \lfloor r / 2 \rfloor}$ for $r = \frac{p - 1}{2}$ with the
second supplementary law $\bigl(\frac{2}{p}\bigr) = \chi_8(p)$ for any odd prime $p$. -/
theorem neg_one_pow_half_sub_quarter_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (-1 : ℤ) ^ ((p - 1) / 2 - (p - 1) / 2 / 2) = legendreSym p 2 := by
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight]
  have hp2 : ¬ p % 2 = 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2]
  by_cases h8 : p % 8 = 1 ∨ p % 8 = 7
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h8 h]
    exact Even.neg_one_pow (Nat.even_iff.mpr (by omega))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h8]
    exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))

/-- For any odd prime $p$ and any primitive $p$-th root of unity $\zeta_p \in \mathbb{C}$,
$\prod_{k=1}^{(p - 1)/2} (\zeta_p^k + \zeta_p^{-k}) = \bigl(\frac{2}{p}\bigr)$. -/
theorem prod_primitiveRoot_add_inv_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ζp : ℂ} (hζ : IsPrimitiveRoot ζp p) :
    ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (ζp ^ k + (ζp ^ k)⁻¹) = (legendreSym p 2 : ℂ) := by
  set r := (p - 1) / 2
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have hζ0 : ζp ≠ 0 := hζ.ne_zero hp_prime.ne_zero
  have hsub_ne : ∀ k ∈ Finset.Icc 1 r, ζp ^ k - (ζp ^ k)⁻¹ ≠ 0 := fun k hk h0 ↦ by
    rw [Finset.mem_Icc] at hk
    have h2k : ζp ^ (2 * k) = 1 := by
      calc ζp ^ (2 * k) = ζp ^ k * ζp ^ k := by rw [two_mul, pow_add]
        _ = (ζp ^ k)⁻¹ * ζp ^ k := by rw [← sub_eq_zero.mp h0]
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero k hζ0)
    exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega) h2k
  have hprod_ne : (∏ k ∈ Finset.Icc 1 r, (ζp ^ k - (ζp ^ k)⁻¹)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hsub_ne
  have hmul_sq : ∀ k : ℕ,
      (ζp ^ k + (ζp ^ k)⁻¹) * (ζp ^ k - (ζp ^ k)⁻¹) = ζp ^ (2 * k) - (ζp ^ (2 * k))⁻¹ :=
    fun k ↦ by
      calc (ζp ^ k + (ζp ^ k)⁻¹) * (ζp ^ k - (ζp ^ k)⁻¹)
          = (ζp ^ k) ^ 2 - ((ζp ^ k)⁻¹) ^ 2 := by ring
        _ = ζp ^ (2 * k) - (ζp ^ (2 * k))⁻¹ := by rw [inv_pow, ← pow_mul, mul_comm k 2]
  let g : ℕ → ℕ := fun k ↦ if 2 * k ≤ r then 2 * k else p - 2 * k
  have hg_mem : ∀ k ∈ Finset.Icc 1 r, g k ∈ Finset.Icc 1 r := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk ⊢; dsimp [g]; split_ifs <;> omega
  have hg_inj : Set.InjOn g (Finset.Icc 1 r) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp [g] at heq; split_ifs at heq <;> omega
  have hg_img : (Finset.Icc 1 r).image g = Finset.Icc 1 r :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hg_mem)
      (by rw [Finset.card_image_of_injOn hg_inj])
  have hg_sign : ∀ k ∈ Finset.Icc 1 r,
      ζp ^ (2 * k) - (ζp ^ (2 * k))⁻¹ =
        (if 2 * k ≤ r then (1 : ℂ) else -1) * (ζp ^ (g k) - (ζp ^ (g k))⁻¹) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; dsimp [g]; split_ifs with hle
    · simp
    · have hmul1 : ζp ^ (p - 2 * k) * ζp ^ (2 * k) = 1 := by
        rw [← pow_add, show p - 2 * k + 2 * k = p by omega, hζ.pow_eq_one]
      rw [eq_inv_of_mul_eq_one_left hmul1, inv_inv]; ring
  have hg_prod : (∏ k ∈ Finset.Icc 1 r, (ζp ^ g k - (ζp ^ g k)⁻¹)) =
      ∏ k ∈ Finset.Icc 1 r, (ζp ^ k - (ζp ^ k)⁻¹) := by
    rw [← Finset.prod_image (f := fun j ↦ ζp ^ j - (ζp ^ j)⁻¹) hg_inj, hg_img]
  have hprod_eq : (∏ k ∈ Finset.Icc 1 r, (ζp ^ k + (ζp ^ k)⁻¹)) *
      (∏ k ∈ Finset.Icc 1 r, (ζp ^ k - (ζp ^ k)⁻¹)) =
      (∏ k ∈ Finset.Icc 1 r, (if 2 * k ≤ r then (1 : ℂ) else -1)) *
        (∏ k ∈ Finset.Icc 1 r, (ζp ^ k - (ζp ^ k)⁻¹)) := by
    rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ ↦ hmul_sq k,
      Finset.prod_congr rfl hg_sign, Finset.prod_mul_distrib, hg_prod]
  have hsign_prod :
      ∏ k ∈ Finset.Icc 1 r, (if 2 * k ≤ r then (1 : ℂ) else -1) = (-1 : ℂ) ^ (r - r / 2) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hfilt : (Finset.Icc 1 r).filter (fun x ↦ ¬ 2 * x ≤ r) = Finset.Icc (r / 2 + 1) r := by
      ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc, show r + 1 - (r / 2 + 1) = r - r / 2 by omega]
  rw [mul_right_cancel₀ hprod_ne hprod_eq, hsign_prod]
  exact_mod_cast neg_one_pow_half_sub_quarter_eq_legendreSym hp

/-- Cyclotomic cosine product specialized to the canonical primitive $p$-th root of unity
$\zeta_p = e^{2\pi i / p}$. -/
theorem prod_exp_two_pi_I_div_add_inv_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∏ k ∈ Finset.Icc 1 ((p - 1) / 2),
      (Complex.exp (2 * Real.pi * Complex.I / p) ^ k +
        (Complex.exp (2 * Real.pi * Complex.I / p) ^ k)⁻¹) =
      (legendreSym p 2 : ℂ) :=
  prod_primitiveRoot_add_inv_eq_legendreSym hp
    (Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero)

private lemma stdAddChar_eq_pow_val {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar x = ZMod.stdAddChar (1 : ZMod p) ^ x.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← nsmul_one x.val]
  exact AddChar.map_nsmul_eq_pow ZMod.stdAddChar x.val 1

private lemma isPrimitiveRoot_stdAddChar_one {p : ℕ} [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
  have h1 : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    simpa using (ZMod.stdAddChar_coe (N := p) 1)
  rw [h1]
  exact Complex.isPrimitiveRoot_exp p (Fact.out : p.Prime).ne_zero

/-- Additive-character form of the cyclotomic cosine product: for any odd prime $p$,
$\prod_{k=1}^{(p - 1)/2} (\chi(k) + \chi(-k)) = \bigl(\frac{2}{p}\bigr)$ where
$\chi = \mathrm{ZMod.stdAddChar}$. -/
theorem prod_stdAddChar_add_neg_eq_legendreSym {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∏ k ∈ Finset.Icc 1 ((p - 1) / 2),
      (ZMod.stdAddChar (k : ZMod p) + ZMod.stdAddChar (-(k : ZMod p))) =
      (legendreSym p 2 : ℂ) := by
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcongr : ∀ k ∈ Finset.Icc 1 ((p - 1) / 2),
      ZMod.stdAddChar (k : ZMod p) + ZMod.stdAddChar (-(k : ZMod p)) =
        ZMod.stdAddChar (1 : ZMod p) ^ k + (ZMod.stdAddChar (1 : ZMod p) ^ k)⁻¹ := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    rw [AddChar.map_neg_eq_inv, stdAddChar_eq_pow_val, ZMod.val_natCast_of_lt (by omega)]
  rw [Finset.prod_congr rfl hcongr]
  exact prod_primitiveRoot_add_inv_eq_legendreSym hp isPrimitiveRoot_stdAddChar_one

/-! ### Discrete Fourier expansion of $|V_{d,\ell}|$ -/

/-- Additive character orthogonality on `ZMod p`: $\sum_{t \in \mathbb{F}_p} \chi(t x)$ equals $p$
if $x = 0$ and $0$ otherwise. -/
theorem sum_stdAddChar_mul_eq_ite {p : ℕ} [NeZero p] (x : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (t * x) = if x = 0 then (p : ℂ) else 0 := by
  classical
  let ψ : AddChar (ZMod p) ℂ :=
    { toFun := fun t ↦ ZMod.stdAddChar (t * x)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun a b ↦ by rw [add_mul, AddChar.map_add_eq_mul] }
  have hsum : (∑ t : ZMod p, ZMod.stdAddChar (t * x)) = ∑ t : ZMod p, ψ t := rfl
  rw [hsum, AddChar.sum_eq_ite, ZMod.card]
  have hψ0 : ψ = 0 ↔ x = 0 := by
    constructor
    · intro h0
      have h1 : ψ 1 = (0 : AddChar (ZMod p) ℂ) 1 := congrArg (· 1) h0
      simp only [ψ, AddChar.coe_mk, one_mul, AddChar.zero_apply] at h1
      rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one] at h1
      exact ZMod.injective_stdAddChar h1
    · rintro rfl; ext t; simp [ψ]
  by_cases hx : x = 0
  · subst hx; simp [hψ0.mpr rfl]
  · simp [mt hψ0.mp hx, hx]

private lemma card_int_units : Fintype.card ℤˣ = 2 := by decide

private lemma univ_int_units : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide

private lemma card_signVec (d : ℕ) : Fintype.card (SignVec d) = 2 ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, card_int_units]

/-- Product-of-sums factorization over `SignVec d = (Fin d → ℤˣ)`:
$\sum_{\varepsilon \in \{\pm 1\}^d} \prod_{n < d} g_n(\varepsilon_n) =
\prod_{n < d} (g_n(1) + g_n(-1))$. -/
theorem sum_signVec_prod {R : Type*} [CommSemiring R] (d : ℕ) (g : Fin d → ℤˣ → R) :
    (∑ ε : SignVec d, ∏ n : Fin d, g n (ε n)) = ∏ n : Fin d, (g n 1 + g n (-1)) := by
  induction d with
  | zero => simp [Finset.univ_unique]
  | succ d ih =>
    let e : (ℤˣ × SignVec d) ≃ SignVec (d + 1) := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℤˣ)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ u : ℤˣ,
        (∑ ε : SignVec d, ∏ n : Fin (d + 1), g n (e (u, ε) n)) =
          g 0 u * ∏ i : Fin d, (g i.succ 1 + g i.succ (-1)) := fun u ↦ by
      calc (∑ ε : SignVec d, ∏ n : Fin (d + 1), g n (e (u, ε) n))
          = ∑ ε : SignVec d, g 0 u * ∏ i : Fin d, g i.succ (ε i) :=
            Finset.sum_congr rfl fun ε _ ↦ by rw [Fin.prod_univ_succ]; simp [e]
        _ = g 0 u * ∑ ε : SignVec d, ∏ i : Fin d, g i.succ (ε i) := (Finset.mul_sum ..).symm
        _ = g 0 u * ∏ i : Fin d, (g i.succ 1 + g i.succ (-1)) := by rw [ih (fun i ↦ g i.succ)]
    simp_rw [hinner]
    rw [univ_int_units, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1), ← add_mul,
      Fin.prod_univ_succ]

private lemma addChar_map_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (χ : AddChar A M) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

/-- Independent-sign factorization of additive character sums:
$\sum_{\varepsilon \in E_d} \chi\bigl(\sum_{n=0}^{d-1} \varepsilon_n a_n\bigr) =
\prod_{n=0}^{d-1} (\chi(a_n) + \chi(-a_n))$. -/
theorem sum_signVec_stdAddChar_eq_prod {p d : ℕ} [NeZero p] (a : Fin d → ZMod p) :
    (∑ ε : SignVec d, ZMod.stdAddChar (∑ n : Fin d, signCast (ε n) * a n)) =
      ∏ n : Fin d, (ZMod.stdAddChar (a n) + ZMod.stdAddChar (-a n)) := by
  calc (∑ ε : SignVec d, ZMod.stdAddChar (∑ n : Fin d, signCast (ε n) * a n))
      = ∑ ε : SignVec d, ∏ n : Fin d, ZMod.stdAddChar (signCast (ε n) * a n) :=
        Finset.sum_congr rfl fun ε _ ↦ addChar_map_sum ZMod.stdAddChar Finset.univ _
    _ = ∏ n : Fin d, (ZMod.stdAddChar (signCast (1 : ℤˣ) * a n) +
          ZMod.stdAddChar (signCast (-1 : ℤˣ) * a n)) :=
        sum_signVec_prod d (fun n u ↦ ZMod.stdAddChar (signCast u * a n))
    _ = ∏ n : Fin d, (ZMod.stdAddChar (a n) + ZMod.stdAddChar (-a n)) := by simp

private lemma sum_zmod_eq_zero_add_sum_units {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommMonoid M] (g : ZMod p → M) :
    (∑ t : ZMod p, g t) = g 0 + ∑ u : (ZMod p)ˣ, g (u : ZMod p) := by
  classical
  let emb : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, Units.val_injective⟩
  have huniv : (Finset.univ : Finset (ZMod p)) =
      insert 0 ((Finset.univ : Finset (ZMod p)ˣ).map emb) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, emb,
      Function.Embedding.coeFn_mk, true_and, true_iff]
    exact if hx : x = 0 then Or.inl hx else Or.inr ⟨Units.mk0 x hx, rfl⟩
  have hnotMem : (0 : ZMod p) ∉ (Finset.univ : Finset (ZMod p)ˣ).map emb := by
    simp [emb, Units.ne_zero]
  rw [huniv, Finset.sum_insert hnotMem, Finset.sum_map]; rfl

/-- Discrete Fourier expansion of $|V_{d,\ell}^{(\xi)}|$: for any prime $p$, dimension $d$, unit
$\xi \in \mathbb{F}_p^\times$, and integer $\ell$ (without any coprimality assumption on $\ell$),
$|V_{d,\ell}^{(\xi)}| = \frac{1}{p}\bigl(2^d + \sum_{t \in \mathbb{F}_p^\times}
\prod_{n=0}^{d-1} (\chi(t \xi^{n\ell}) + \chi(-t \xi^{n\ell}))\bigr)$. -/
theorem card_signedHalfSumZeroSet_eq_sum_stdAddChar {p : ℕ} [Fact p.Prime] (d : ℕ)
    (ξ : (ZMod p)ˣ) (ℓ : ℤ) :
    (#(signedHalfSumZeroSet d ξ ℓ) : ℂ) =
      (p : ℂ)⁻¹ * ((2 : ℂ) ^ d + ∑ t : (ZMod p)ˣ, ∏ n : Fin d,
        (ZMod.stdAddChar ((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p)) +
          ZMod.stdAddChar
            (-((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p))))) := by
  classical
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hind : ∀ ε : SignVec d, (if signedHalfSum ξ ℓ ε = 0 then (1 : ℂ) else 0) =
      (p : ℂ)⁻¹ * ∑ t : ZMod p, ZMod.stdAddChar (t * signedHalfSum ξ ℓ ε) := fun ε ↦ by
    rw [sum_stdAddChar_mul_eq_ite]; split_ifs <;> simp [hp_ne]
  have hset : signedHalfSumZeroSet d ξ ℓ =
      Finset.univ.filter (fun ε ↦ signedHalfSum ξ ℓ ε = 0) := by
    ext ε; simp [mem_signedHalfSumZeroSet]
  have hcard : (#(signedHalfSumZeroSet d ξ ℓ) : ℂ) =
      ∑ ε : SignVec d, if signedHalfSum ξ ℓ ε = 0 then (1 : ℂ) else 0 := by
    rw [hset, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ε _ ↦ by split_ifs <;> simp
  rw [hcard, Finset.sum_congr rfl fun ε _ ↦ hind ε, ← Finset.mul_sum]; congr 1
  have hsplit : ∀ ε : SignVec d,
      (∑ t : ZMod p, ZMod.stdAddChar (t * signedHalfSum ξ ℓ ε)) =
        1 + ∑ t : (ZMod p)ˣ, ZMod.stdAddChar ((t : ZMod p) * signedHalfSum ξ ℓ ε) := fun ε ↦ by
    rw [sum_zmod_eq_zero_add_sum_units, zero_mul, AddChar.map_zero_eq_one]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_signVec, nsmul_one,
    Nat.cast_pow, Nat.cast_ofNat, Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hlin : ∀ ε : SignVec d, (t : ZMod p) * signedHalfSum ξ ℓ ε =
      ∑ n : Fin d,
        signCast (ε n) * ((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p)) :=
    fun ε ↦ by
      rw [signedHalfSum_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hlin]; exact sum_signVec_stdAddChar_eq_prod _

/-- For any prime $p$, dimension $d$, unit $\xi \in \mathbb{F}_p^\times$, and integer $\ell$ (even
when $\gcd(\ell, p - 1) \ne 1$), the character-product sum over $t \in \mathbb{F}_p^\times$ equals
the integer $p |V_{d,\ell}^{(\xi)}| - 2^d$. -/
theorem sum_units_prod_stdAddChar_eq_intCast {p : ℕ} [Fact p.Prime] (d : ℕ)
    (ξ : (ZMod p)ˣ) (ℓ : ℤ) :
    (∑ t : (ZMod p)ˣ, ∏ n : Fin d,
      (ZMod.stdAddChar ((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p)) +
        ZMod.stdAddChar (-((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p))))) =
      (((p : ℤ) * (#(signedHalfSumZeroSet d ξ ℓ) : ℤ) - (2 : ℤ) ^ d : ℤ) : ℂ) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmul : (p : ℂ) * (#(signedHalfSumZeroSet d ξ ℓ) : ℂ) =
      (2 : ℂ) ^ d + ∑ t : (ZMod p)ˣ, ∏ n : Fin d,
        (ZMod.stdAddChar ((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p)) +
          ZMod.stdAddChar
            (-((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p)))) := by
    rw [card_signedHalfSumZeroSet_eq_sum_stdAddChar d ξ ℓ, mul_inv_cancel_left₀ hp_ne]
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat]
  linear_combination -hmul

/-! ### Exact count of solutions when $\gcd(\ell, p - 1) = 1$ -/

/-- For an odd prime $p$, any integer $\ell$ with $\gcd(\ell, p - 1) = 1$ is odd. -/
theorem odd_of_gcd_sub_one_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ℓ : ℤ}
    (hℓ : Int.gcd ℓ (p - 1) = 1) : Odd ℓ := by
  have hodd_p : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hℓ
  by_contra hnot_odd
  obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.mp hnot_odd
  rw [show (p : ℤ) - 1 = 2 * (((p - 1) / 2 : ℕ) : ℤ) by omega] at hab
  have hdvd2 : (2 : ℤ) ∣ a * (k + k) + b * (2 * (((p - 1) / 2 : ℕ) : ℤ)) :=
    ⟨a * k + b * ((p - 1) / 2 : ℕ), by ring⟩
  rw [hab] at hdvd2; norm_num at hdvd2

/-- Pair-bijection identity: when $\xi \in \mathbb{F}_p^\times$ is a primitive $(p - 1)$-st root of
unity and $\gcd(\ell, p - 1) = 1$, for each $t \in \mathbb{F}_p^\times$ the unordered pairs
$\{\pm t \xi^{n\ell}\}$ ($0 \le n < \frac{p - 1}{2}$) exhaust the distinct pairs $\{\pm k\}$
($1 \le k \le \frac{p - 1}{2}$), so the inner product is independent of $t$. -/
theorem prod_stdAddChar_units_mul_zpow_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ξ : (ZMod p)ˣ} (hξ : IsPrimitiveRoot (ξ : ZMod p) (p - 1))
    {ℓ : ℤ} (hℓ : Int.gcd ℓ (p - 1) = 1) (t : (ZMod p)ˣ) :
    (∏ n : Fin ((p - 1) / 2),
      (ZMod.stdAddChar ((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p)) +
        ZMod.stdAddChar (-((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p))))) =
      ∏ k ∈ Finset.Icc 1 ((p - 1) / 2),
        (ZMod.stdAddChar (k : ZMod p) + ZMod.stdAddChar (-(k : ZMod p))) := by
  set r := (p - 1) / 2
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have hξ_u : IsPrimitiveRoot ξ (p - 1) := IsPrimitiveRoot.coe_units_iff.mp hξ
  let u : Fin r → (ZMod p)ˣ := fun n ↦ t * ξ ^ ((n : ℕ) * ℓ : ℤ)
  let f : Fin r → ℕ := fun n ↦ min (u n : ZMod p).val (p - (u n : ZMod p).val)
  have hu_pos : ∀ n : Fin r, 1 ≤ (u n : ZMod p).val ∧ (u n : ZMod p).val < p := fun n ↦
    ⟨by have hne : (u n : ZMod p).val ≠ 0 :=
          fun h0 ↦ Units.ne_zero (u n) ((ZMod.val_eq_zero _).mp h0); omega,
      (u n : ZMod p).val_lt⟩
  have hf_mem : ∀ n : Fin r, f n ∈ Finset.Icc 1 r := fun n ↦ by
    have ⟨h1, hlt⟩ := hu_pos n; rw [Finset.mem_Icc]; dsimp [f]; omega
  have hf_term : ∀ n : Fin r,
      ZMod.stdAddChar ((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p)) +
          ZMod.stdAddChar (-((t : ZMod p) * ((ξ ^ ((n : ℕ) * ℓ : ℤ) : (ZMod p)ˣ) : ZMod p))) =
        ZMod.stdAddChar (f n : ZMod p) + ZMod.stdAddChar (-(f n : ZMod p)) := fun n ↦ by
    change ZMod.stdAddChar (u n : ZMod p) + ZMod.stdAddChar (-(u n : ZMod p)) = _; dsimp [f]
    by_cases hle : (u n : ZMod p).val ≤ p - (u n : ZMod p).val
    · rw [Nat.min_eq_left hle, ZMod.natCast_zmod_val]
    · rw [Nat.min_eq_right (le_of_not_ge hle), Nat.cast_sub (le_of_lt (hu_pos n).2),
        ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, neg_neg, add_comm]
  have hf_inj : Function.Injective f := fun n m hnm ↦ by
    have ⟨hn1, hn_lt⟩ := hu_pos n; have ⟨hm1, hm_lt⟩ := hu_pos m; dsimp [f] at hnm
    have hu_sq : (u n) ^ 2 = (u m) ^ 2 := by
      apply Units.ext; push_cast
      rcases (by omega : (u n : ZMod p).val = (u m : ZMod p).val ∨
          (u n : ZMod p).val + (u m : ZMod p).val = p) with heq | hsum
      · rw [ZMod.val_injective p heq]
      · have hneg : (u n : ZMod p) = -(u m : ZMod p) := eq_neg_of_add_eq_zero_left <| by
          rw [← ZMod.natCast_zmod_val (u n : ZMod p), ← ZMod.natCast_zmod_val (u m : ZMod p),
            ← Nat.cast_add, hsum, ZMod.natCast_self]
        rw [hneg, neg_sq]
    have hsq_eq : (ξ ^ ((n : ℕ) * ℓ : ℤ)) ^ 2 = (ξ ^ ((m : ℕ) * ℓ : ℤ)) ^ 2 :=
      mul_left_cancel (a := t ^ 2) (by simpa [u, mul_pow] using hu_sq)
    have hξ_pow : ξ ^ ((2 * ((n : ℕ) - (m : ℕ)) : ℤ) * ℓ) = 1 := by
      calc ξ ^ ((2 * ((n : ℕ) - (m : ℕ)) : ℤ) * ℓ)
          = ξ ^ (2 * ((n : ℕ) * ℓ : ℤ) - 2 * ((m : ℕ) * ℓ : ℤ)) := by congr 1; ring
        _ = ξ ^ (2 * ((n : ℕ) * ℓ : ℤ)) * (ξ ^ (2 * ((m : ℕ) * ℓ : ℤ)))⁻¹ := zpow_sub ..
        _ = (ξ ^ ((n : ℕ) * ℓ : ℤ)) ^ 2 * ((ξ ^ ((m : ℕ) * ℓ : ℤ)) ^ 2)⁻¹ := by
            simp [mul_comm (2 : ℤ), zpow_mul]
        _ = 1 := by rw [hsq_eq, mul_inv_cancel]
    have hcop : IsCoprime ℓ ((p - 1 : ℕ) : ℤ) := by
      rwa [Int.isCoprime_iff_gcd_eq_one, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]
    obtain ⟨c, hc⟩ := hcop.symm.dvd_of_dvd_mul_right ((hξ_u.zpow_eq_one_iff_dvd _).mp hξ_pow)
    have hn_r : (n : ℕ) < r := n.isLt; have hm_r : (m : ℕ) < r := m.isLt
    rw [show ((p - 1 : ℕ) : ℤ) = 2 * (r : ℤ) by omega] at hc
    exact Fin.ext (by rcases lt_trichotomy c 0 with _ | rfl | _ <;> [nlinarith; omega; nlinarith])
  have himg : (Finset.univ : Finset (Fin r)).image f = Finset.Icc 1 r :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun n _ ↦ hf_mem n)
      (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
        Nat.card_Icc]; omega)
  rw [Finset.prod_congr rfl fun n _ ↦ hf_term n, ← himg,
    Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h)]

/-- For any odd prime $p$, primitive $(p - 1)$-st root of unity $\xi \in \mathbb{F}_p^\times$,
integer $\ell$ with $\gcd(\ell, p - 1) = 1$, and primitive $p$-th root of unity
$\zeta_p \in \mathbb{C}$, $|V_{(p - 1)/2, \ell}^{(\xi)}| = \frac{1}{p}\bigl(2^{(p - 1)/2} +
(p - 1)\prod_{k=1}^{(p - 1)/2} (\zeta_p^k + \zeta_p^{-k})\bigr)$. -/
theorem card_signedHalfSumZeroSet_eq_prod_primitiveRoot {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ξ : (ZMod p)ˣ} (hξ : IsPrimitiveRoot (ξ : ZMod p) (p - 1))
    {ℓ : ℤ} (hℓ : Int.gcd ℓ (p - 1) = 1) {ζp : ℂ} (hζ : IsPrimitiveRoot ζp p) :
    (#(signedHalfSumZeroSet ((p - 1) / 2) ξ ℓ) : ℂ) =
      (p : ℂ)⁻¹ * ((2 : ℂ) ^ ((p - 1) / 2) +
        ((p : ℂ) - 1) * ∏ k ∈ Finset.Icc 1 ((p - 1) / 2), (ζp ^ k + (ζp ^ k)⁻¹)) := by
  have hp_prime : p.Prime := Fact.out; have hp_ge : 2 ≤ p := hp_prime.two_le
  rw [card_signedHalfSumZeroSet_eq_sum_stdAddChar,
    Finset.sum_congr rfl fun t _ ↦ prod_stdAddChar_units_mul_zpow_eq hp hξ hℓ t,
    Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime,
    nsmul_eq_mul, prod_stdAddChar_add_neg_eq_legendreSym hp,
    prod_primitiveRoot_add_inv_eq_legendreSym hp hζ, Nat.cast_sub (by omega), Nat.cast_one]

/-- Integer form of the signed half-sum solution count: for any odd prime $p$, primitive
$(p - 1)$-st root of unity $\xi \in \mathbb{F}_p^\times$, and $\ell \in \mathbb{Z}$ with
$\gcd(\ell, p - 1) = 1$,
$p \cdot |V_{(p - 1)/2, \ell}^{(\xi)}| = 2^{(p - 1)/2} + (p - 1)\bigl(\frac{2}{p}\bigr)$. -/
theorem card_signedHalfSumZeroSet_of_coprime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ξ : (ZMod p)ˣ} (hξ : IsPrimitiveRoot (ξ : ZMod p) (p - 1))
    {ℓ : ℤ} (hℓ : Int.gcd ℓ (p - 1) = 1) :
    (p : ℤ) * (#(signedHalfSumZeroSet ((p - 1) / 2) ξ ℓ) : ℤ) =
      (2 : ℤ) ^ ((p - 1) / 2) + ((p : ℤ) - 1) * legendreSym p 2 := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hc :=
    card_signedHalfSumZeroSet_eq_prod_primitiveRoot hp hξ hℓ isPrimitiveRoot_stdAddChar_one
  rw [prod_primitiveRoot_add_inv_eq_legendreSym hp isPrimitiveRoot_stdAddChar_one] at hc
  have hmul : (p : ℂ) * (#(signedHalfSumZeroSet ((p - 1) / 2) ξ ℓ) : ℂ) =
      (2 : ℂ) ^ ((p - 1) / 2) + ((p : ℂ) - 1) * (legendreSym p 2 : ℂ) := by
    rw [hc, mul_inv_cancel_left₀ hp_ne]
  exact_mod_cast hmul

/-- Rational form of the signed half-sum solution count: for $\gcd(\ell, p - 1) = 1$,
$|V_{(p - 1)/2, \ell}^{(\xi)}| =
\frac{1}{p}\bigl(2^{(p - 1)/2} + (p - 1)\bigl(\frac{2}{p}\bigr)\bigr)$. -/
theorem card_signedHalfSumZeroSet_of_coprime_rat {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {ξ : (ZMod p)ˣ} (hξ : IsPrimitiveRoot (ξ : ZMod p) (p - 1))
    {ℓ : ℤ} (hℓ : Int.gcd ℓ (p - 1) = 1) :
    (#(signedHalfSumZeroSet ((p - 1) / 2) ξ ℓ) : ℚ) =
      ((2 : ℚ) ^ ((p - 1) / 2) + ((p : ℚ) - 1) * (legendreSym p 2 : ℚ)) / p := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), mul_comm]
  exact_mod_cast card_signedHalfSumZeroSet_of_coprime hp hξ hℓ

/-! ### Vanishing of individual coefficients, asymptotic probability, and top-degree count -/

/-- Exact correspondence between reduced square-root polynomials with vanishing $k$-th coefficient
($0 \le k < \frac{p - 1}{2}$) and the signed half-sum zero set $V_{(p - 1)/2, 1 - 2k}^{(\xi)}$. -/
theorem card_reducedSquareRootPolys_coeff_eq_zero_eq_card_signedHalfSumZeroSet
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {ξ : (ZMod p)ˣ}
    (hξ : IsPrimitiveRoot (ξ : ZMod p) (p - 1)) {k : ℕ} (hk : k < (p - 1) / 2) :
    #((reducedSquareRootPolys p).filter fun f ↦ f.coeff k = 0) =
      #(signedHalfSumZeroSet ((p - 1) / 2) ξ (1 - 2 * (k : ℤ))) := by
  classical
  set r := (p - 1) / 2
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le; have hr_pos : 0 < r := by omega
  have hζ : IsPrimitiveRoot ((ξ : ZMod p) ^ 2) r := hξ.pow (by omega) (by omega)
  have hr_inv_ne : ((r : ZMod p))⁻¹ ≠ 0 :=
    inv_ne_zero (natCast_ne_zero_of_isPrimitiveRoot hr_pos hζ)
  have himg : ((signedHalfSumZeroSet r ξ (1 - 2 * (k : ℤ))).image
      (fourierSquareRootPoly (ξ : ZMod p))) =
      (reducedSquareRootPolys p).filter (fun f ↦ f.coeff k = 0) := by
    ext f
    simp only [Finset.mem_image, mem_signedHalfSumZeroSet, Finset.mem_filter,
      mem_reducedSquareRootPolys hp]
    refine ⟨?_, ?_⟩
    · rintro ⟨ε, hε, rfl⟩
      refine ⟨⟨?_, natDegree_fourierSquareRootPoly_lt hr_pos hζ ε⟩, ?_⟩
      · rw [computesSquareRoots_def, ← subgroupNodes_eq_quadraticResidues hp hζ]
        exact computesSquareRootsOn_fourierSquareRootPoly hζ ε
      · rw [coeff_fourierSquareRootPoly_units hr_pos hζ ε hk, hε, mul_zero]
    · rintro ⟨⟨hf, hdeg⟩, hcoeff⟩
      rw [computesSquareRoots_def, ← subgroupNodes_eq_quadraticResidues hp hζ] at hf
      obtain ⟨ε, rfl, -⟩ := eq_fourierSquareRootPoly_of_eval hp hr_pos hζ hf hdeg
      rw [coeff_fourierSquareRootPoly_units hr_pos hζ ε hk, mul_eq_zero] at hcoeff
      exact ⟨ε, hcoeff.resolve_left hr_inv_ne, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (fourierSquareRootPoly_injective hp hζ)]

/-- Integer count of reduced square-root polynomials with $c_k = 0$: for
$0 \le k < \frac{p - 1}{2}$ with $\gcd(1 - 2k, p - 1) = 1$,
$p \cdot \#\{f \in \mathcal{F}_{\mathrm{red}} : c_k = 0\} =
2^{(p - 1)/2} + (p - 1)\bigl(\frac{2}{p}\bigr)$. -/
theorem card_reducedSquareRootPolys_coeff_eq_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {k : ℕ} (hk : k < (p - 1) / 2) (hcop : Int.gcd (1 - 2 * (k : ℤ)) (p - 1) = 1) :
    (p : ℤ) * (#((reducedSquareRootPolys p).filter fun f ↦ f.coeff k = 0) : ℤ) =
      (2 : ℤ) ^ ((p - 1) / 2) + ((p : ℤ) - 1) * legendreSym p 2 := by
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨γ, hγ⟩ := exists_primitiveRoot_sub_one p
  have hξ : IsPrimitiveRoot (((hγ.isUnit (by omega)).unit : (ZMod p)ˣ) : ZMod p) (p - 1) := by
    rwa [(hγ.isUnit (by omega)).unit_spec]
  rw [card_reducedSquareRootPolys_coeff_eq_zero_eq_card_signedHalfSumZeroSet hp hξ hk]
  exact card_signedHalfSumZeroSet_of_coprime hp hξ hcop

/-- Rational count of reduced square-root polynomials with $c_k = 0$ when
$\gcd(1 - 2k, p - 1) = 1$. -/
theorem card_reducedSquareRootPolys_coeff_eq_zero_rat {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {k : ℕ} (hk : k < (p - 1) / 2) (hcop : Int.gcd (1 - 2 * (k : ℤ)) (p - 1) = 1) :
    (#((reducedSquareRootPolys p).filter fun f ↦ f.coeff k = 0) : ℚ) =
      ((2 : ℚ) ^ ((p - 1) / 2) + ((p : ℚ) - 1) * (legendreSym p 2 : ℚ)) / p := by
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), mul_comm]
  exact_mod_cast card_reducedSquareRootPolys_coeff_eq_zero hp hk hcop

/-- Exact deviation of $\mathbb{P}_{f \in \mathcal{F}_{\mathrm{red}}}(c_k = 0)$ from $\frac{1}{p}$
for $0 \le k < \frac{p - 1}{2}$ with $\gcd(1 - 2k, p - 1) = 1$. -/
theorem prob_coeff_eq_zero_sub_inv_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {k : ℕ} (hk : k < (p - 1) / 2) (hcop : Int.gcd (1 - 2 * (k : ℤ)) (p - 1) = 1) :
    ((#((reducedSquareRootPolys p).filter fun f ↦ f.coeff k = 0) : ℝ) /
        (2 : ℝ) ^ ((p - 1) / 2)) - (p : ℝ)⁻¹ =
      (((p : ℝ) - 1) * (legendreSym p 2 : ℝ)) / ((p : ℝ) * (2 : ℝ) ^ ((p - 1) / 2)) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h2_ne : (2 : ℝ) ^ ((p - 1) / 2) ≠ 0 := by positivity
  have hcard : (#((reducedSquareRootPolys p).filter fun f ↦ f.coeff k = 0) : ℝ) =
      ((2 : ℝ) ^ ((p - 1) / 2) + ((p : ℝ) - 1) * (legendreSym p 2 : ℝ)) / p := by
    exact_mod_cast card_reducedSquareRootPolys_coeff_eq_zero_rat hp hk hcop
  rw [hcard]; field_simp; ring

/-- Uniform probability bound for $0 \le k < \frac{p - 1}{2}$ with $\gcd(1 - 2k, p - 1) = 1$:
$|\mathbb{P}(c_k = 0) - \frac{1}{p}| \le 2^{-(p - 1)/2}$. -/
theorem prob_coeff_eq_zero_sub_inv_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {k : ℕ} (hk : k < (p - 1) / 2) (hcop : Int.gcd (1 - 2 * (k : ℤ)) (p - 1) = 1) :
    |((#((reducedSquareRootPolys p).filter fun f ↦ f.coeff k = 0) : ℝ) /
        (2 : ℝ) ^ ((p - 1) / 2)) - (p : ℝ)⁻¹| ≤
      (2 : ℝ) ^ (-(((p - 1) / 2 : ℕ) : ℝ)) := by
  set r := (p - 1) / 2
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have habs_leg : |(legendreSym p 2 : ℝ)| = 1 := by
    rw [legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : ¬ p % 2 = 0)]
    split_ifs <;> norm_num
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp1_nonneg : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  rw [prob_coeff_eq_zero_sub_inv_eq hp hk hcop, abs_div, abs_mul, habs_leg, mul_one,
    abs_of_nonneg hp1_nonneg, abs_of_pos (mul_pos hp_pos h2_pos),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  exact (by gcongr; linarith : ((p : ℝ) - 1) / ((p : ℝ) * (2 : ℝ) ^ r) ≤
    (p : ℝ) / ((p : ℝ) * (2 : ℝ) ^ r)).trans_eq (by field_simp)

local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- At $p = 11$ ($r = 5$), the coefficient-vanishing events
$\{f \in \mathcal{F}_{\mathrm{red}} : c_0 = 0\}$ and
$\{f \in \mathcal{F}_{\mathrm{red}} : c_1 = 0\}$ are not independent under the uniform distribution
on `reducedSquareRootPolys 11`. -/
theorem not_independent_coeff_eq_zero_p11 :
    ((#((reducedSquareRootPolys 11).filter fun f ↦ f.coeff 0 = 0 ∧ f.coeff 1 = 0) : ℚ) /
        #(reducedSquareRootPolys 11)) ≠
      ((#((reducedSquareRootPolys 11).filter fun f ↦ f.coeff 0 = 0) : ℚ) /
          #(reducedSquareRootPolys 11)) *
        ((#((reducedSquareRootPolys 11).filter fun f ↦ f.coeff 1 = 0) : ℚ) /
          #(reducedSquareRootPolys 11)) := by
  have hp11 : (11 : ℕ) ≠ 2 := by decide
  have hcard : #(reducedSquareRootPolys 11) = 32 := by simp [hp11]
  have hleg : legendreSym 11 2 = -1 := by
    rw [legendreSym.at_two hp11, ZMod.χ₈_nat_eq_if_mod_eight]; decide
  have hc0 : (#((reducedSquareRootPolys 11).filter fun f ↦ f.coeff 0 = 0) : ℚ) = 2 := by
    rw [card_reducedSquareRootPolys_coeff_eq_zero_rat hp11 (by decide) (by decide), hleg]
    norm_num
  have hc1 : (#((reducedSquareRootPolys 11).filter fun f ↦ f.coeff 1 = 0) : ℚ) = 2 := by
    rw [card_reducedSquareRootPolys_coeff_eq_zero_rat hp11 (by decide) (by decide), hleg]
    norm_num
  rw [hcard, hc0, hc1]; push_cast
  intro heq
  set m : ℕ := #((reducedSquareRootPolys 11).filter fun f ↦ f.coeff 0 = 0 ∧ f.coeff 1 = 0)
  have hm_nat : m * 8 = 1 := by exact_mod_cast (by linarith : (m : ℚ) * 8 = 1)
  omega

/-- For a prime $p$ with $p - 1 = 2^s q$, $\gcd(4 - p, p - 1) = \gcd(q, 3)$. -/
theorem gcd_four_sub_prime_sub_one_eq {p s q : ℕ} [Fact p.Prime] (hp_eq : p - 1 = 2 ^ s * q) :
    Int.gcd (4 - (p : ℤ)) (p - 1) = Nat.gcd q 3 := by
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  apply Nat.dvd_antisymm
  · have hdvd1 : (Int.gcd (4 - (p : ℤ)) (p - 1) : ℤ) ∣ 4 - (p : ℤ) := Int.gcd_dvd_left ..
    have hdvd2 : (Int.gcd (4 - (p : ℤ)) (p - 1) : ℤ) ∣ (p : ℤ) - 1 := Int.gcd_dvd_right ..
    have hdvd3_nat : Int.gcd (4 - (p : ℤ)) (p - 1) ∣ 3 := Int.ofNat_dvd.mp <| by
      simpa [show (4 - (p : ℤ)) + ((p : ℤ) - 1) = 3 by ring] using dvd_add hdvd1 hdvd2
    have hdvd_p1 : Int.gcd (4 - (p : ℤ)) (p - 1) ∣ 2 ^ s * q := by
      rw [← hp_eq, ← Int.ofNat_dvd, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]; exact hdvd2
    have hcop2 : Nat.Coprime (Int.gcd (4 - (p : ℤ)) (p - 1)) (2 ^ s) :=
      (Nat.Coprime.pow_right s (by decide : Nat.Coprime 3 2)).coprime_dvd_left hdvd3_nat
    exact Nat.dvd_gcd (hcop2.dvd_of_dvd_mul_left hdvd_p1) hdvd3_nat
  · have hd_q : (Nat.gcd q 3 : ℤ) ∣ (p : ℤ) - 1 := by
      rw [show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by omega, hp_eq]
      exact Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_left q 3) (2 ^ s))
    have hd_sub : (Nat.gcd q 3 : ℤ) ∣ 4 - (p : ℤ) := by
      simpa [show (3 : ℤ) - ((p : ℤ) - 1) = 4 - (p : ℤ) by ring] using
        dvd_sub (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right q 3)) hd_q
    exact Int.dvd_gcd hd_sub hd_q

/-- When $p - 1 = 2^s q$ and $3 \nmid q$, $\gcd(4 - p, p - 1) = 1$. -/
theorem gcd_four_sub_prime_sub_one {p s q : ℕ} [Fact p.Prime]
    (hp_eq : p - 1 = 2 ^ s * q) (hq3 : ¬ 3 ∣ q) :
    Int.gcd (4 - (p : ℤ)) (p - 1) = 1 := by
  rw [gcd_four_sub_prime_sub_one_eq hp_eq]
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (Nat.gcd_dvd_right q 3) with h1 | h3
  · exact h1
  · exact absurd (h3 ▸ Nat.gcd_dvd_left q 3) hq3

/-- For any odd prime $p$ and any $f \in \mathrm{reducedSquareRootPolys}\ p$, $f$ has top degree
$\frac{p - 1}{2} - 1$ if and only if its $(\frac{p - 1}{2} - 1)$-st coefficient is nonzero. -/
theorem natDegree_eq_half_sub_one_iff_coeff_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {f : (ZMod p)[X]} (hf : f ∈ reducedSquareRootPolys p) :
    f.natDegree = (p - 1) / 2 - 1 ↔ f.coeff ((p - 1) / 2 - 1) ≠ 0 := by
  obtain ⟨hf_sqrt, hdeg_lt⟩ := (mem_reducedSquareRootPolys hp).mp hf
  refine ⟨fun hdeg ↦ hdeg ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_computesSquareRoots hf_sqrt),
    fun hcoeff ↦ ?_⟩
  have hle := le_natDegree_of_ne_zero hcoeff; omega

/-- Integer count of top-degree reduced square-root polynomials: when $p - 1 = 2^s q$ with
$3 \nmid q$,
$p \cdot \#\{f \in \mathcal{F}_{\mathrm{red}} : \deg f = \frac{p - 1}{2} - 1\} =
(p - 1)\bigl(2^{(p - 1)/2} - \bigl(\frac{2}{p}\bigr)\bigr)$. -/
theorem card_reducedSquareRootPolys_natDegree_eq_sub_one_int {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hp_eq : p - 1 = 2 ^ s * q) (hq3 : ¬ 3 ∣ q) :
    (p : ℤ) * (#((reducedSquareRootPolys p).filter fun f ↦ f.natDegree = (p - 1) / 2 - 1) : ℤ) =
      ((p : ℤ) - 1) * ((2 : ℤ) ^ ((p - 1) / 2) - legendreSym p 2) := by
  classical
  set r := (p - 1) / 2
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have hfilt_eq : ((reducedSquareRootPolys p).filter fun f ↦ f.natDegree = r - 1) =
      (reducedSquareRootPolys p).filter (fun f ↦ ¬ f.coeff (r - 1) = 0) :=
    Finset.filter_congr fun f hf ↦ natDegree_eq_half_sub_one_iff_coeff_ne_zero hp hf
  have hpart : #((reducedSquareRootPolys p).filter fun f ↦ f.coeff (r - 1) = 0) +
      #((reducedSquareRootPolys p).filter fun f ↦ ¬ f.coeff (r - 1) = 0) = 2 ^ r := by
    rw [Finset.card_filter_add_card_filter_not, card_reducedSquareRootPolys hp]
  have hpart_int : (#((reducedSquareRootPolys p).filter fun f ↦ f.coeff (r - 1) = 0) : ℤ) +
      (#((reducedSquareRootPolys p).filter fun f ↦ f.natDegree = r - 1) : ℤ) = (2 : ℤ) ^ r := by
    rw [hfilt_eq]; exact_mod_cast hpart
  have hcop : Int.gcd (1 - 2 * ((r - 1 : ℕ) : ℤ)) (p - 1) = 1 := by
    rw [show (1 - 2 * ((r - 1 : ℕ) : ℤ)) = 4 - (p : ℤ) by omega]
    exact gcd_four_sub_prime_sub_one hp_eq hq3
  have hc0 := card_reducedSquareRootPolys_coeff_eq_zero hp (by omega : r - 1 < r) hcop
  linear_combination (p : ℤ) * hpart_int - hc0

/-- Rational count of top-degree reduced square-root polynomials: when $p - 1 = 2^s q$ with
$3 \nmid q$,
$\#\{f \in \mathcal{F}_{\mathrm{red}} : \deg f = \frac{p - 1}{2} - 1\} =
2^{(p - 1)/2} - \frac{1}{p}\bigl(2^{(p - 1)/2} + (p - 1)\bigl(\frac{2}{p}\bigr)\bigr)$. -/
theorem card_reducedSquareRootPolys_natDegree_eq_sub_one {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hp_eq : p - 1 = 2 ^ s * q) (hq3 : ¬ 3 ∣ q) :
    (#((reducedSquareRootPolys p).filter fun f ↦ f.natDegree = (p - 1) / 2 - 1) : ℚ) =
      (2 : ℚ) ^ ((p - 1) / 2) -
        ((2 : ℚ) ^ ((p - 1) / 2) + ((p : ℚ) - 1) * (legendreSym p 2 : ℚ)) / p := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hint : (p : ℚ) *
      (#((reducedSquareRootPolys p).filter fun f ↦ f.natDegree = (p - 1) / 2 - 1) : ℚ) =
      ((p : ℚ) - 1) * ((2 : ℚ) ^ ((p - 1) / 2) - (legendreSym p 2 : ℚ)) := by
    exact_mod_cast card_reducedSquareRootPolys_natDegree_eq_sub_one_int hp hp_eq hq3
  field_simp; linear_combination hint

local instance instFactPrime5Count : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- At $p = 5$ ($5 - 1 = 2^2 \cdot 1$, $q = 1$ odd, $3 \nmid 1$, $r = 2$), all $4$ canonical
square-root polynomials in `reducedSquareRootPolys 5` have degree $r - 1 = 1$, whereas
$\frac{1}{5}\bigl(2^2 + (5 - 1)\bigl(\frac{2}{5}\bigr)\bigr) = 0$ counts the complementary subset
$\{f : c_1 = 0\}$. -/
theorem counterexample_intro_corollary_top_degree_p5 :
    5 - 1 = 2 ^ 2 * 1 ∧ Odd 1 ∧ ¬ (3 ∣ 1) ∧
      #((reducedSquareRootPolys 5).filter fun f ↦ f.natDegree = (5 - 1) / 2 - 1) = 4 ∧
      ((2 : ℚ) ^ ((5 - 1) / 2) + ((5 : ℚ) - 1) * (legendreSym 5 2 : ℚ)) / 5 = 0 ∧
      (#((reducedSquareRootPolys 5).filter fun f ↦ f.natDegree = (5 - 1) / 2 - 1) : ℚ) ≠
        ((2 : ℚ) ^ ((5 - 1) / 2) + ((5 : ℚ) - 1) * (legendreSym 5 2 : ℚ)) / 5 := by
  have hp5 : (5 : ℕ) ≠ 2 := by decide
  have hleg : legendreSym 5 2 = -1 := by
    rw [legendreSym.at_two hp5, ZMod.χ₈_nat_eq_if_mod_eight]; decide
  have hdeg_rat :
      (#((reducedSquareRootPolys 5).filter fun f ↦ f.natDegree = (5 - 1) / 2 - 1) : ℚ) = 4 := by
    rw [card_reducedSquareRootPolys_natDegree_eq_sub_one (s := 2) (q := 1) hp5
      (by decide) (by decide), hleg]; norm_num
  have hunsub : ((2 : ℚ) ^ ((5 - 1) / 2) + ((5 : ℚ) - 1) * (legendreSym 5 2 : ℚ)) / 5 = 0 := by
    rw [hleg]; norm_num
  refine ⟨by decide, by decide, by decide, by exact_mod_cast hdeg_rat, hunsub, ?_⟩
  rw [hdeg_rat, hunsub]; norm_num

end Papers.arxiv_2511_22881
