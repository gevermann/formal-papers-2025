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

public import Papers.arxiv_2511_22881.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_22881.MonomialSquare

/-!
# Tonelli–Shanks Polynomials and Coset Square-Root Interpolants

This module formalizes coset square-root gluing, minimal-degree coset monomials, and degree and
monomial-sparsity properties of Tonelli–Shanks polynomials, following Chnaras and Kupinsky
(`arXiv:2511.22881v1`), proved under standard Lean axioms.

## Main declarations

- `cosetSquares_disjoint`, `biUnion_cosetSquares`, `card_cosetSquares`,
  `vanishingPoly_cosetSquares`: partition of $S$ into the $2^{s - 1}$ cosets
  $S_i = \{a \in S : a^q = \zeta^i\}$ of size $q$ and their vanishing polynomials $X^q - \zeta^i$.
- `eval_gluingBasis_self`, `eval_gluingBasis_of_ne`, `eval_gluingBasis`,
  `computesSquareRoots_gluingPoly`: Lagrange-type coset gluing across $S = \bigsqcup_i S_i$.
- `exists_unique_primitiveRoot_pow_odd`, `isPrimitiveRoot_and_sq_of_pow_odd_eq`,
  `cosetSquares_eq_image_mul`, `cosetSquareRootPolysEquiv`: multiplicative coset translation
  $S_i = \xi^i S_0$ and the explicit bijection $\mathcal{F}_{S_0} \simeq \mathcal{F}_{S_i}$.
- `computesSquareRootsOn_minimalCosetPoly`, `natDegree_minimalCosetPoly`,
  `minimalCosetPoly_natDegree_le_of_natDegree_pos`, `minimalCosetPoly_natDegree_le_of_three_le`,
  `eq_pm_minimalCosetPoly_of_five_le`: minimal-degree coset square-root monomials
  $f_k(X) = \tau^{-k} X^{(q + 1)/2}$ and uniqueness up to sign for $q \ge 5$.
- `computesSquareRoots_pow_add_one_div_four`, `natDegree_ge_add_one_div_four_of_seven_le`,
  `eq_pm_pow_add_one_div_four_of_eleven_le`: specialization to $p \equiv 3 \pmod 4$.
- `computesSquareRoots_tonelliShanksPoly`, `tonelliShanksPoly_injective`,
  `card_tonelliShanksPolys`, `natDegree_tonelliShanksPoly_le`,
  `coeff_tonelliShanksPoly_eq_zero_of_forall_ne`, `coeff_tonelliShanksPoly_max_natDegree`,
  `natDegree_tonelliShanksPoly_ones`, `majority_tonelliShanksPolys_max_natDegree`: cardinality,
  degree bound, arithmetic-progression monomial support, non-cancellation for the all-ones sign
  choice, and strict majority attaining maximum degree $(p - 1)/2 - (q - 1)/2$.

## Source correspondence

- `main.tex:85–87` (`main th: TS polys`)
- `main.tex:275–306` (`eq: gluing Si`)
- `main.tex:310–325` (`lem: bijection of S_i and F_i`)
- `main.tex:329–413` (`th: minimal f_k that compute S_k`)
- `main.tex:418–424` (`cor: min deg f for 3 mod 4`)
- `main.tex:426–488` (`def: TS pol`, `cor: deg f_TS`, Remark 3.6)

## Formalization Notes

- When $q = 1$ ($p - 1 = 2^s$), $|S_k| = 1$, and on $S_0 = \{1\}$ the constant polynomial
  $f(X) = 1$ satisfies $f(1)^2 = 1$ with $\deg f = 0 < 1 = \frac{q + 1}{2}$ (witnessed at $p = 3$
  in `counterexample_minimalCosetPoly_q_eq_one_p3` and `counterexample_three_mod_four_p3`, and at
  $p = 5 \equiv 1 \pmod 4$ in `counterexample_minimalCosetPoly_q_eq_one_p5`). The lower bound
  $\deg f \ge \frac{q + 1}{2}$ holds for every nonconstant $f \in \mathcal{F}_{S_k}$ for all odd
  $q \ge 1$ (`minimalCosetPoly_natDegree_le_of_natDegree_pos`) and unconditionally for all odd
  $q \ge 3$ (`minimalCosetPoly_natDegree_le_of_three_le`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_22881

open Polynomial Finset FiniteField

/-! ### Internal helpers -/

private lemma two_pow_eq_two_mul {s : ℕ} (hs : 1 ≤ s) : 2 ^ s = 2 * 2 ^ (s - 1) := by
  rcases s with _ | s; · omega
  simp [pow_succ']

private lemma one_le_of_prime_sub_one_eq {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) : 1 ≤ s := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  rcases s with _ | s; · obtain ⟨m, rfl⟩ := hq_odd; simp only [pow_zero, one_mul] at hp_eq; omega
  omega

private lemma half_sub_one_eq {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) : (p - 1) / 2 = 2 ^ (s - 1) * q := by
  rw [two_pow_eq_two_mul (one_le_of_prime_sub_one_eq hp hq_odd hp_eq), mul_assoc] at hp_eq
  omega

private lemma two_ne_zero_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp_ge := (Fact.out : p.Prime).two_le
  have hcast : ((2 : ℕ) : ZMod p) ≠ 0 := fun h ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
  exact_mod_cast hcast

private lemma card_int_units : Fintype.card ℤˣ = 2 := by
  have e : ℤˣ ≃ Bool :=
    ⟨fun u ↦ u == 1, fun b ↦ if b then 1 else -1,
      fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide,
      fun b ↦ by cases b <;> decide⟩
  simpa only [Fintype.card_bool] using Fintype.card_congr e

private lemma eval_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (g : ι → R[X]) (a : R) :
    (∑ i ∈ s, g i).eval a = ∑ i ∈ s, (g i).eval a := by
  simp [← coe_evalRingHom, map_sum]

private lemma coeff_sum_eq {R ι : Type*} [Semiring R] (s : Finset ι) (g : ι → R[X]) (m : ℕ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  simpa only [lcoeff_apply] using map_sum (lcoeff R m) g s

private lemma prod_inv_eq {F ι : Type*} [Field F] (s : Finset ι) (f : ι → F) :
    (∏ i ∈ s, (f i)⁻¹) = (∏ i ∈ s, f i)⁻¹ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_inv]

private lemma ne_zero_of_pow_pos_eq_one {R : Type*} [Semiring R] [Nontrivial R] {x : R} {n : ℕ}
    (hn : 0 < n) (hx : x ^ n = 1) : x ≠ 0 := by
  rintro rfl; rw [zero_pow hn.ne'] at hx; exact zero_ne_one hx

/-! ### Coset partition $S = \bigsqcup_{i < 2^{s - 1}} S_i$ and vanishing polynomials -/

/-- Distinct coset indices $i \ne j$ below $2^{s - 1}$ yield disjoint subsets $S_i$ and $S_j$. -/
theorem cosetSquares_disjoint {p s q : ℕ} [Fact p.Prime] {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {i j : ℕ}
    (hi : i < 2 ^ (s - 1)) (hj : j < 2 ^ (s - 1)) (hij : i ≠ j) :
    Disjoint (cosetSquares p q ζ i) (cosetSquares p q ζ j) := by
  rw [Finset.disjoint_left]
  intro a hai haj
  have hpow : ζ ^ i = ζ ^ j := (mem_cosetSquares.mp hai).2.symm.trans (mem_cosetSquares.mp haj).2
  exact hij (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hi))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hpow)

/-- The subsets $S_i = \{a \in S : a^q = \zeta^i\}$ ($0 \le i < 2^{s - 1}$) cover all nonzero
squares modulo $p$. -/
theorem biUnion_cosetSquares {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) :
    (Finset.range (2 ^ (s - 1))).biUnion (cosetSquares p q ζ) = quadraticResidues (ZMod p) := by
  have hr := half_sub_one_eq hp hq_odd hp_eq
  ext a; rw [Finset.mem_biUnion]
  refine ⟨fun ⟨_, _, ha⟩ ↦ (mem_cosetSquares.mp ha).1, fun ha ↦ ?_⟩
  have ha_pow : (a ^ q) ^ (2 ^ (s - 1)) = 1 := by
    rw [← pow_mul, mul_comm, ← hr]; exact (mem_quadraticResidues_zmod_iff_pow_eq_one hp).mp ha
  have : NeZero (2 ^ (s - 1)) := ⟨by positivity⟩
  obtain ⟨i, hi, hi_eq⟩ := hζ.eq_pow_of_pow_eq_one ha_pow
  exact ⟨i, Finset.mem_range.mpr hi, mem_cosetSquares.mpr ⟨ha, hi_eq.symm⟩⟩

private lemma card_cosetSquares_le {p q : ℕ} [Fact p.Prime] (hq_pos : 0 < q) (ζ : ZMod p)
    (i : ℕ) : #(cosetSquares p q ζ i) ≤ q := by
  let Q : (ZMod p)[X] := X ^ q - C (ζ ^ i)
  have hQ_ne : Q ≠ 0 := (monic_X_pow_sub_C (ζ ^ i) hq_pos.ne').ne_zero
  calc #(cosetSquares p q ζ i)
      ≤ Q.roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup _) |>.mpr
        fun a ha ↦ by
          have haq := (mem_cosetSquares.mp (Finset.mem_def.mpr ha)).2
          rw [mem_roots hQ_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_C, haq, sub_self])
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = q := natDegree_X_pow_sub_C (ζ ^ i)

/-- Each coset $S_i$ ($0 \le i < 2^{s - 1}$) has cardinality $q$. -/
theorem card_cosetSquares {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    {i : ℕ} (hi : i < 2 ^ (s - 1)) :
    #(cosetSquares p q ζ i) = q := by
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hdisj : (Finset.range (2 ^ (s - 1)) : Set ℕ).PairwiseDisjoint (cosetSquares p q ζ) :=
    fun x hx y hy hxy ↦ cosetSquares_disjoint hζ (Finset.mem_range.mp hx)
      (Finset.mem_range.mp hy) hxy
  have hsum : ∑ j ∈ Finset.range (2 ^ (s - 1)), #(cosetSquares p q ζ j) =
      ∑ _j ∈ Finset.range (2 ^ (s - 1)), q := by
    rw [← Finset.card_biUnion hdisj, biUnion_cosetSquares hp hq_odd hp_eq hζ,
      card_quadraticResidues_zmod hp, hr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦ card_cosetSquares_le hq_odd.pos ζ j).mp
    hsum i (Finset.mem_range.mpr hi)

/-- For each $0 \le k < 2^{s - 1}$, the vanishing polynomial on $S_k$ is $X^q - \zeta^k$. -/
theorem vanishingPoly_cosetSquares {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1)))
    {k : ℕ} (hk : k < 2 ^ (s - 1)) :
    ∏ a ∈ cosetSquares p q ζ k, (X - C a) = X ^ q - C (ζ ^ k) := by
  classical
  let P : (ZMod p)[X] := ∏ a ∈ cosetSquares p q ζ k, (X - C a)
  let Q : (ZMod p)[X] := X ^ q - C (ζ ^ k)
  have hcard := card_cosetSquares hp hq_odd hp_eq hζ hk
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_monic : Q.Monic := monic_X_pow_sub_C (ζ ^ k) hq_odd.pos.ne'
  have hP_deg : P.natDegree = q := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _,
      Finset.sum_congr rfl fun a _ ↦ natDegree_X_sub_C a, Finset.sum_const, hcard, smul_eq_mul,
      mul_one]
  have hQ_deg : Q.natDegree = q := natDegree_X_pow_sub_C (ζ ^ k)
  by_contra hPQ_ne
  have hPQ : P - Q ≠ 0 := sub_ne_zero.mpr hPQ_ne
  have hdeg_lt : (P - Q).natDegree < q := by
    refine lt_of_le_of_ne ((natDegree_sub_le P Q).trans_eq (by simp [hP_deg, hQ_deg]))
      fun heq ↦ ?_
    have hc : (P - Q).coeff q = 0 := by
      rw [coeff_sub, ← hP_deg, hP_monic.coeff_natDegree, hP_deg, ← hQ_deg,
        hQ_monic.coeff_natDegree, sub_self]
    exact leadingCoeff_ne_zero.mpr hPQ (by rw [leadingCoeff, heq, hc])
  have hcard_le : q ≤ (P - Q).natDegree := by
    calc q = #(cosetSquares p q ζ k) := hcard.symm
      _ ≤ (P - Q).roots.card := Multiset.card_le_card (Multiset.le_iff_subset (Finset.nodup _)
          |>.mpr fun a ha ↦ by
            have hm : a ∈ cosetSquares p q ζ k := Finset.mem_def.mpr ha
            rw [mem_roots hPQ, IsRoot, eval_sub]
            have h1 : P.eval a = 0 := by
              simp only [P, eval_prod, eval_sub, eval_X, eval_C]
              exact Finset.prod_eq_zero hm (sub_self a)
            have h2 : Q.eval a = 0 := by simp [Q, (mem_cosetSquares.mp hm).2]
            rw [h1, h2, sub_self])
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

/-! ### Gluing polynomials across cosets -/

/-- Evaluating the $k$-th gluing basis polynomial at any $a \in S_k$ yields $1$. -/
theorem eval_gluingBasis_self {p d q : ℕ} [Fact p.Prime] {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ d) {k : ℕ} (hk : k < d) {a : ZMod p}
    (ha : a ∈ cosetSquares p q ζ k) :
    (gluingBasis d q ζ k).eval a = 1 := by
  rw [gluingBasis_def, eval_prod]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  rw [Finset.mem_erase, Finset.mem_range] at hi
  have hsub_ne : ζ ^ k - ζ ^ i ≠ 0 := sub_ne_zero.mpr fun hpow ↦
    hi.1.symm (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr hk))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hi.2)) hpow)
  simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, (mem_cosetSquares.mp ha).2]
  exact inv_mul_cancel₀ hsub_ne

/-- Evaluating the $k$-th gluing basis polynomial at any $a \in S_i$ with $k \ne i < d$ yields
$0$. -/
theorem eval_gluingBasis_of_ne {p d q : ℕ} [Fact p.Prime] {ζ : ZMod p} {k i : ℕ}
    (hi : i < d) (hki : k ≠ i) {a : ZMod p} (ha : a ∈ cosetSquares p q ζ i) :
    (gluingBasis d q ζ k).eval a = 0 := by
  rw [gluingBasis_def, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_range.mpr hi⟩) ?_
  simp [(mem_cosetSquares.mp ha).2]

/-- Kronecker-delta evaluation of `gluingBasis` on the cosets $S_i$ ($0 \le i, k < d$). -/
theorem eval_gluingBasis {p d q : ℕ} [Fact p.Prime] {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ d) {k i : ℕ} (hk : k < d) (hi : i < d) {a : ZMod p}
    (ha : a ∈ cosetSquares p q ζ i) :
    (gluingBasis d q ζ k).eval a = if k = i then 1 else 0 := by
  split_ifs with hki
  · subst hki; exact eval_gluingBasis_self hζ hk ha
  · exact eval_gluingBasis_of_ne hi hki ha

/-- If each $f_k$ ($0 \le k < 2^{s - 1}$) computes square roots on $S_k$, then the glued
polynomial $\sum_{k < 2^{s - 1}} f_k \cdot E_k$ computes square roots on all of $S$. -/
theorem computesSquareRoots_gluingPoly {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {f : ℕ → (ZMod p)[X]}
    (hf : ∀ k < 2 ^ (s - 1), ComputesSquareRootsOn (cosetSquares p q ζ k) (f k)) :
    ComputesSquareRoots (gluingPoly (2 ^ (s - 1)) q ζ f) := by
  rw [computesSquareRoots_iff]
  intro a ha
  rw [← biUnion_cosetSquares hp hq_odd hp_eq hζ, Finset.mem_biUnion] at ha
  obtain ⟨i, hi_mem, hai⟩ := ha
  have hi : i < 2 ^ (s - 1) := Finset.mem_range.mp hi_mem
  have heval : (gluingPoly (2 ^ (s - 1)) q ζ f).eval a = (f i).eval a := by
    rw [gluingPoly_def, eval_sum_eq, Finset.sum_eq_single i]
    · rw [eval_mul, eval_gluingBasis_self hζ hi hai, mul_one]
    · intro k _ hki; rw [eval_mul, eval_gluingBasis_of_ne hi hki hai, mul_zero]
    · intro hnot; exact absurd hi_mem hnot
  rw [heval]
  exact computesSquareRootsOn_iff.mp (hf i hi) a hai

/-! ### Multiplicative coset symmetry and $\mathcal{F}_{S_0} \simeq \mathcal{F}_{S_i}$ -/

/-- For odd $q$ and a primitive $2^{s - 1}$-st root of unity $\zeta$, there exists a unique
$2^{s - 1}$-st root of unity $\xi$ satisfying $\xi^q = \zeta$. -/
theorem exists_unique_primitiveRoot_pow_odd {p s q : ℕ} (hq_odd : Odd q)
    {ζ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) :
    ∃! ξ : ZMod p, ξ ^ (2 ^ (s - 1)) = 1 ∧ ξ ^ q = ζ := by
  let d := 2 ^ (s - 1)
  have hd_pos : 0 < d := by positivity
  have hcop : Nat.Coprime q d := hq_odd.coprime_two_right.pow_right (s - 1)
  have hbez := Nat.gcd_eq_gcd_ab q d
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  let u : ℕ := (q.gcdA d % (d : ℤ)).toNat
  have hu_cast : (u : ℤ) = q.gcdA d % (d : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hdvd_int : (d : ℤ) ∣ (q : ℤ) * (u : ℤ) - 1 := by
    refine ⟨-(q : ℤ) * (q.gcdA d / (d : ℤ)) - q.gcdB d, ?_⟩
    have hdiv := Int.mul_ediv_add_emod (q.gcdA d) (d : ℤ)
    linear_combination -hbez + (q : ℤ) * hdiv + (q : ℤ) * hu_cast
  rcases eq_or_ne u 0 with hu0 | hu_pos
  · have hd1 : 2 ^ (s - 1) = 1 := by
      rw [hu0] at hdvd_int
      simp only [Nat.cast_zero, mul_zero, zero_sub, dvd_neg] at hdvd_int
      have := Int.le_of_dvd one_pos hdvd_int; omega
    have hζ1 : ζ = 1 := IsPrimitiveRoot.one_right_iff.mp (hd1 ▸ hζ)
    exact ⟨1, ⟨one_pow d, by rw [one_pow, hζ1]⟩, fun ξ' ⟨hξ'd, _⟩ ↦ by simpa [hd1] using hξ'd⟩
  · have hqu_ge : 1 ≤ q * u := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hq_odd.pos.ne' hu_pos)
    obtain ⟨m, hm⟩ : d ∣ q * u - 1 := by
      rw [← Int.natCast_dvd_natCast]; simpa [Nat.cast_sub hqu_ge] using hdvd_int
    have hqu_eq : q * u = d * m + 1 := by omega
    refine ⟨ζ ^ u, ⟨by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow], ?_⟩, ?_⟩
    · rw [← pow_mul, mul_comm u q, hqu_eq, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
        pow_one]
    · rintro ξ' ⟨hξ'd, hξ'q⟩
      calc ξ' = (ξ' ^ d) ^ m * ξ' ^ 1 := by rw [hξ'd, one_pow, one_mul, pow_one]
        _ = ξ' ^ (q * u) := by rw [← pow_mul, ← pow_add, hqu_eq]
        _ = ζ ^ u := by rw [pow_mul, hξ'q]

/-- The unique $2^{s - 1}$-st root of unity $\xi$ with $\xi^q = \zeta$ is a primitive
$2^{s - 1}$-st root of unity, lies in $S$, and admits a square root $\eta \in \mu_{2^s}$. -/
theorem isPrimitiveRoot_and_sq_of_pow_odd_eq {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) :
    IsPrimitiveRoot ξ (2 ^ (s - 1)) ∧ ξ ∈ quadraticResidues (ZMod p) ∧
      ∃ η : ZMod p, η ^ 2 = ξ ∧ η ^ (2 ^ s) = 1 := by
  have hs := one_le_of_prime_sub_one_eq hp hq_odd hp_eq
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hprim : IsPrimitiveRoot ξ (2 ^ (s - 1)) :=
    ⟨hξ1, fun l hl ↦ hζ.dvd_of_pow_eq_one l
      (by rw [← hξq, ← pow_mul, mul_comm, pow_mul, hl, one_pow])⟩
  have hmem : ξ ∈ quadraticResidues (ZMod p) := by
    rw [mem_quadraticResidues_zmod_iff_pow_eq_one hp, hr, pow_mul, hξ1, one_pow]
  obtain ⟨η, hη_mul⟩ := (mem_quadraticResidues_iff.mp hmem).2
  have hη_sq : η ^ 2 = ξ := by rw [sq, ← hη_mul]
  exact ⟨hprim, hmem, η, hη_sq, by rw [two_pow_eq_two_mul hs, pow_mul, hη_sq, hξ1]⟩

/-- Each coset $S_i$ is the multiplicative translate $\xi^i S_0$ of $S_0$ when
$\xi^{2^{s - 1}} = 1$ and $\xi^q = \zeta$. -/
theorem cosetSquares_eq_image_mul {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ : ZMod p} (hξ1 : ξ ^ (2 ^ (s - 1)) = 1)
    (hξq : ξ ^ q = ζ) (i : ℕ) :
    cosetSquares p q ζ i = (cosetSquares p q ζ 0).image (fun a ↦ ξ ^ i * a) := by
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hξ_ne : ξ ≠ 0 := ne_zero_of_pow_pos_eq_one (by positivity) hξ1
  have hζ_ne : ζ ≠ 0 := by rintro rfl; exact pow_ne_zero q hξ_ne hξq
  have hξ_pow_r : ξ ^ ((p - 1) / 2) = 1 := by rw [hr, pow_mul, hξ1, one_pow]
  ext a; rw [mem_cosetSquares, Finset.mem_image]
  constructor
  · rintro ⟨ha, haq⟩
    refine ⟨ξ⁻¹ ^ i * a, ?_, by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ_ne, one_pow,
        one_mul]⟩
    rw [mem_cosetSquares, mem_quadraticResidues_zmod_iff_pow_eq_one hp, pow_zero]
    refine ⟨?_, ?_⟩
    · rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, inv_pow, hξ_pow_r, inv_one, one_pow, one_mul]
      exact (mem_quadraticResidues_zmod_iff_pow_eq_one hp).mp ha
    · rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, inv_pow, hξq, inv_pow, haq,
        inv_mul_cancel₀ (pow_ne_zero i hζ_ne)]
  · rintro ⟨a₀, ha₀, rfl⟩
    rw [mem_cosetSquares] at ha₀
    refine ⟨?_, by rw [mul_pow, ← pow_mul, mul_comm i, pow_mul, hξq, ha₀.2, pow_zero, mul_one]⟩
    rw [mem_quadraticResidues_zmod_iff_pow_eq_one hp, mul_pow, ← pow_mul, mul_comm i, pow_mul,
      hξ_pow_r, one_pow, one_mul]
    exact (mem_quadraticResidues_zmod_iff_pow_eq_one hp).mp ha₀.1

private lemma comp_scale_cancel {R : Type*} [CommRing R] (f : R[X]) {c c' d d' : R}
    (hc : c' * c = 1) (hd : d * d' = 1) :
    C c' * (C c * f.comp (C d * X)).comp (C d' * X) = f := by
  rw [mul_comp, C_comp, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc (C d), ← C_mul, hd,
    C_1, one_mul, comp_X, ← mul_assoc, ← C_mul, hc, C_1, one_mul]

/-- Explicit bijection $\mathcal{F}_{S_0} \simeq \mathcal{F}_{S_i}$ sending
$f_0(X) \mapsto \eta^i f_0(\xi^{-i} X)$ when $\eta^2 = \xi$, $\xi^{2^{s - 1}} = 1$, and
$\xi^q = \zeta$. -/
noncomputable def cosetSquareRootPolysEquiv {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ η : ZMod p} (hη : η ^ 2 = ξ)
    (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) (i : ℕ) :
    squareRootPolysOn (cosetSquares p q ζ 0) ≃ squareRootPolysOn (cosetSquares p q ζ i) where
  toFun f₀ :=
    ⟨C (η ^ i) * (f₀ : (ZMod p)[X]).comp (C (ξ⁻¹ ^ i) * X), by
      have hξ_ne : ξ ≠ 0 := ne_zero_of_pow_pos_eq_one (by positivity) hξ1
      rw [mem_squareRootPolysOn, computesSquareRootsOn_iff]
      intro a ha
      rw [cosetSquares_eq_image_mul hp hq_odd hp_eq hξ1 hξq i, Finset.mem_image] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      have hc : ξ⁻¹ ^ i * (ξ ^ i * a₀) = a₀ := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hξ_ne, one_pow, one_mul]
      simp only [eval_mul, eval_C, eval_comp, eval_X, hc]
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, hη,
        computesSquareRootsOn_iff.mp (mem_squareRootPolysOn.mp f₀.2) a₀ ha₀]⟩
  invFun fᵢ :=
    ⟨C (η⁻¹ ^ i) * (fᵢ : (ZMod p)[X]).comp (C (ξ ^ i) * X), by
      have hξ_ne : ξ ≠ 0 := ne_zero_of_pow_pos_eq_one (by positivity) hξ1
      rw [mem_squareRootPolysOn, computesSquareRootsOn_iff]
      intro a₀ ha₀
      have ha : ξ ^ i * a₀ ∈ cosetSquares p q ζ i := by
        rw [cosetSquares_eq_image_mul hp hq_odd hp_eq hξ1 hξq i]
        exact Finset.mem_image_of_mem _ ha₀
      simp only [eval_mul, eval_C, eval_comp, eval_X]
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, inv_pow, hη, inv_pow,
        computesSquareRootsOn_iff.mp (mem_squareRootPolysOn.mp fᵢ.2) _ ha, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero i hξ_ne), one_mul]⟩
  left_inv f₀ := by
    have hξ_ne : ξ ≠ 0 := ne_zero_of_pow_pos_eq_one (by positivity) hξ1
    have hη_ne : η ≠ 0 := by rintro rfl; exact hξ_ne (by simpa using hη.symm)
    ext : 1
    exact comp_scale_cancel (f₀ : (ZMod p)[X])
      (by rw [← mul_pow, inv_mul_cancel₀ hη_ne, one_pow])
      (by rw [← mul_pow, inv_mul_cancel₀ hξ_ne, one_pow])
  right_inv fᵢ := by
    have hξ_ne : ξ ≠ 0 := ne_zero_of_pow_pos_eq_one (by positivity) hξ1
    have hη_ne : η ≠ 0 := by rintro rfl; exact hξ_ne (by simpa using hη.symm)
    ext : 1
    exact comp_scale_cancel (fᵢ : (ZMod p)[X])
      (by rw [← mul_pow, mul_inv_cancel₀ hη_ne, one_pow])
      (by rw [← mul_pow, mul_inv_cancel₀ hξ_ne, one_pow])

@[simp]
theorem cosetSquareRootPolysEquiv_apply {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ η : ZMod p} (hη : η ^ 2 = ξ)
    (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) (i : ℕ)
    (f₀ : squareRootPolysOn (cosetSquares p q ζ 0)) :
    (cosetSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq i f₀ : (ZMod p)[X]) =
      C (η ^ i) * (f₀ : (ZMod p)[X]).comp (C (ξ⁻¹ ^ i) * X) := by
  rfl

@[simp]
theorem cosetSquareRootPolysEquiv_symm_apply {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ ξ η : ZMod p} (hη : η ^ 2 = ξ)
    (hξ1 : ξ ^ (2 ^ (s - 1)) = 1) (hξq : ξ ^ q = ζ) (i : ℕ)
    (fᵢ : squareRootPolysOn (cosetSquares p q ζ i)) :
    ((cosetSquareRootPolysEquiv hp hq_odd hp_eq hη hξ1 hξq i).symm fᵢ : (ZMod p)[X]) =
      C (η⁻¹ ^ i) * (fᵢ : (ZMod p)[X]).comp (C (ξ ^ i) * X) := by
  rfl

/-! ### Minimal-degree coset polynomials and uniqueness up to sign -/

/-- For any $\tau \ne 0$ in `ZMod p`, `minimalCosetPoly q τ k` has degree $(q + 1)/2$. -/
@[simp]
theorem natDegree_minimalCosetPoly {p : ℕ} [Fact p.Prime] (q : ℕ) {τ : ZMod p}
    (hτ_ne : τ ≠ 0) (k : ℕ) :
    (minimalCosetPoly q τ k).natDegree = (q + 1) / 2 := by
  rw [minimalCosetPoly_def]
  exact natDegree_C_mul_X_pow ((q + 1) / 2) (τ⁻¹ ^ k) (pow_ne_zero k (inv_ne_zero hτ_ne))

/-- For odd $q$ and $\tau^2 = \zeta$, the monomial $f_k(X) = \tau^{-k} X^{(q + 1)/2}$ computes
square roots on the coset $S_k$. -/
theorem computesSquareRootsOn_minimalCosetPoly {p : ℕ} [Fact p.Prime] {q : ℕ}
    (hq_odd : Odd q) {ζ τ : ZMod p} (hτ : τ ^ 2 = ζ) (k : ℕ) :
    ComputesSquareRootsOn (cosetSquares p q ζ k) (minimalCosetPoly q τ k) := by
  rw [computesSquareRootsOn_iff]
  intro a ha
  rw [mem_cosetSquares] at ha
  have ha_ne : a ≠ 0 := (mem_quadraticResidues_iff.mp ha.1).1
  rw [minimalCosetPoly_def, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
  have h2q : 2 * ((q + 1) / 2) = q + 1 := by obtain ⟨m, rfl⟩ := hq_odd; omega
  rw [← pow_mul a, mul_comm ((q + 1) / 2) 2, h2q, pow_add, pow_one, ha.2]
  rcases eq_or_ne k 0 with rfl | hk_ne; · simp
  have hζ_ne : ζ ≠ 0 := by rintro rfl; rw [zero_pow hk_ne] at ha; exact pow_ne_zero q ha_ne ha.2
  rw [← pow_mul, mul_comm k 2, pow_mul, inv_pow, hτ, inv_pow, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k hζ_ne), one_mul]

/-- Every nonconstant polynomial $f \in \mathcal{F}_{S_k}$ ($0 \le k < 2^{s - 1}$) has degree at
least $(q + 1)/2$. -/
theorem minimalCosetPoly_natDegree_le_of_natDegree_pos {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k : ℕ} (hk : k < 2 ^ (s - 1)) {f : (ZMod p)[X]}
    (hf : ComputesSquareRootsOn (cosetSquares p q ζ k) f) (hf_pos : 0 < f.natDegree) :
    (q + 1) / 2 ≤ f.natDegree := by
  have hdvd : (X ^ q - C (ζ ^ k)) ∣ (f ^ 2 - X) := by
    rw [← vanishingPoly_cosetSquares hp hq_odd hp_eq hζ hk]; exact prod_X_sub_C_dvd_sq_sub_X hf
  have hf_ne : f ≠ 0 := by rintro rfl; simp at hf_pos
  have hsq_deg : (f ^ 2).natDegree = 2 * f.natDegree := by
    rw [sq, natDegree_mul hf_ne hf_ne]; omega
  have hsub_deg : (f ^ 2 - X).natDegree = 2 * f.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, hsq_deg]; omega), hsq_deg]
  have hsub_ne : f ^ 2 - X ≠ 0 := by rintro h0; rw [h0, natDegree_zero] at hsub_deg; omega
  have hle := natDegree_le_of_dvd hdvd hsub_ne
  rw [natDegree_X_pow_sub_C, hsub_deg] at hle
  obtain ⟨m, rfl⟩ := hq_odd; omega

/-- When $q \ge 3$, every polynomial $f \in \mathcal{F}_{S_k}$ ($0 \le k < 2^{s - 1}$) has degree
at least $(q + 1)/2$. -/
theorem minimalCosetPoly_natDegree_le_of_three_le {p s q : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hq_odd : Odd q) (hq3 : 3 ≤ q) (hp_eq : p - 1 = 2 ^ s * q) {ζ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) {k : ℕ} (hk : k < 2 ^ (s - 1)) {f : (ZMod p)[X]}
    (hf : ComputesSquareRootsOn (cosetSquares p q ζ k) f) :
    (q + 1) / 2 ≤ f.natDegree := by
  refine minimalCosetPoly_natDegree_le_of_natDegree_pos hp hq_odd hp_eq hζ hk hf ?_
  by_contra hf0
  obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (show f.natDegree = 0 by omega)
  have hcard : 1 < #(cosetSquares p q ζ k) := by
    rw [card_cosetSquares hp hq_odd hp_eq hζ hk]; omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
  have ha_eq := computesSquareRootsOn_iff.mp hf a ha
  have hb_eq := computesSquareRootsOn_iff.mp hf b hb
  simp only [eval_C] at ha_eq hb_eq
  exact hab (ha_eq.symm.trans hb_eq)

/-- Counterexample at $q = 1, p = 3, s = 1, \zeta = 1, \tau = 1, k = 0$: all standing hypotheses
hold, yet the constant polynomial $f(X) = 1$ computes square roots on $S_0 = \{1\}$ with
$\deg f = 0 < 1 = (1 + 1)/2$. -/
theorem counterexample_minimalCosetPoly_q_eq_one_p3 :
    Nat.Prime 3 ∧ 3 ≠ 2 ∧ Odd 1 ∧ 3 - 1 = 2 ^ 1 * 1 ∧
      IsPrimitiveRoot (1 : ZMod 3) (2 ^ (1 - 1)) ∧ (1 : ZMod 3) ^ 2 = 1 ∧ 0 < 2 ^ (1 - 1) ∧
      ComputesSquareRootsOn (cosetSquares 3 1 (1 : ZMod 3) 0) 1 ∧
      (1 : (ZMod 3)[X]).natDegree < (1 + 1) / 2 := by
  refine ⟨by decide, by decide, odd_one, by decide, by simp, one_pow 2, by decide, ?_, by simp⟩
  rw [computesSquareRootsOn_iff]
  intro a ha; simpa using (mem_cosetSquares.mp ha).2.symm

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Counterexample at $q = 1, p = 5 \equiv 1 \pmod 4, s = 2, \zeta = 4, \tau = 2, k = 0$: all
standing hypotheses hold, yet the constant polynomial $f(X) = 1$ computes square roots on
$S_0 = \{1\}$ with $\deg f = 0 < 1 = (1 + 1)/2$. -/
theorem counterexample_minimalCosetPoly_q_eq_one_p5 :
    Nat.Prime 5 ∧ 5 ≠ 2 ∧ Odd 1 ∧ 5 - 1 = 2 ^ 2 * 1 ∧
      IsPrimitiveRoot (4 : ZMod 5) (2 ^ (2 - 1)) ∧ (2 : ZMod 5) ^ 2 = 4 ∧ 0 < 2 ^ (2 - 1) ∧
      ComputesSquareRootsOn (cosetSquares 5 1 (4 : ZMod 5) 0) 1 ∧
      (1 : (ZMod 5)[X]).natDegree < (1 + 1) / 2 := by
  have hprim : IsPrimitiveRoot (4 : ZMod 5) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hpow : (4 : ZMod 5) ^ l = (4 : ZMod 5) ^ (l % 2) := by
      conv_lhs => rw [← Nat.div_add_mod l 2]
      rw [pow_add, pow_mul, show (4 : ZMod 5) ^ 2 = 1 by decide, one_pow, one_mul]
    rw [hpow, show l % 2 = 1 by omega, pow_one] at hl
    exact (by decide : (4 : ZMod 5) ≠ 1) hl
  refine ⟨by decide, by decide, odd_one, by decide, hprim, by decide, by decide, ?_, by simp⟩
  rw [computesSquareRootsOn_iff]
  intro a ha; simpa using (mem_cosetSquares.mp ha).2.symm

/-- When $q \ge 5$, the minimal-degree polynomial $f_k(X) = \tau^{-k} X^{(q + 1)/2}$ on $S_k$ is
unique up to sign among polynomials in $\mathcal{F}_{S_k}$ of degree $(q + 1)/2$. -/
theorem eq_pm_minimalCosetPoly_of_five_le {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hq5 : 5 ≤ q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ) {k : ℕ} (hk : k < 2 ^ (s - 1))
    {f : (ZMod p)[X]} (hf : ComputesSquareRootsOn (cosetSquares p q ζ k) f)
    (hdeg : f.natDegree = (q + 1) / 2) :
    ∃ u : ℤˣ, f = C (signCast u) * minimalCosetPoly q τ k := by
  have hs := one_le_of_prime_sub_one_eq hp hq_odd hp_eq
  let n := (q + 1) / 2
  have h2n : 2 * n = q + 1 := by obtain ⟨m, rfl⟩ := hq_odd; omega
  have h2n_lt_p : 2 * n < p := by
    have h2s : 2 ≤ 2 ^ s := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hs)
    have h2q : 2 * q ≤ p - 1 := hp_eq ▸ Nat.mul_le_mul_right q h2s
    omega
  obtain ⟨A, hA_eq⟩ : (X ^ q - C (ζ ^ k)) ∣ (f ^ 2 - X) := by
    rw [← vanishingPoly_cosetSquares hp hq_odd hp_eq hζ hk]; exact prod_X_sub_C_dvd_sq_sub_X hf
  have hf_ne : f ≠ 0 := by rintro rfl; simp only [natDegree_zero] at hdeg; omega
  have hsq_deg : (f ^ 2).natDegree = q + 1 := by rw [sq, natDegree_mul hf_ne hf_ne, hdeg]; omega
  have hsub_deg : (f ^ 2 - X).natDegree = q + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, hsq_deg]; omega), hsq_deg]
  have hQ_ne : (X ^ q - C (ζ ^ k) : (ZMod p)[X]) ≠ 0 :=
    (monic_X_pow_sub_C (ζ ^ k) (by omega)).ne_zero
  have hA_ne : A ≠ 0 := by
    rintro rfl; rw [mul_zero] at hA_eq; rw [hA_eq] at hsub_deg; simp at hsub_deg
  have hA_deg : A.natDegree = 1 := by
    have hm := congrArg natDegree hA_eq
    rw [hsub_deg, natDegree_mul hQ_ne hA_ne, natDegree_X_pow_sub_C] at hm; omega
  have hA_lin : A = C (A.coeff 1) * X + C (A.coeff 0) := by
    ext i; rcases i with _ | _ | i; · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let α : ZMod p := A.coeff 1
  let β : ZMod p := A.coeff 0
  have hf_sq : f ^ 2 = C (-β * ζ ^ k) + C (1 - α * ζ ^ k) * X + C β * X ^ (2 * n - 1) +
      C α * X ^ (2 * n) := by
    rw [show 2 * n - 1 = q by omega, h2n,
      show f ^ 2 = (X ^ q - C (ζ ^ k)) * (C α * X + C β) + X by
        rw [← hA_lin, ← hA_eq, sub_add_cancel],
      pow_add X q 1, pow_one, C_mul, C_neg, C_sub, C_1, C_mul]
    ring
  obtain ⟨c, m, hcm⟩ := exists_monomial_of_sq_eq_four_monomials (by omega : 2 < n) h2n_lt_p hf_sq
  have hc_ne : c ≠ 0 := by rintro rfl; simp only [C_0, zero_mul] at hcm; exact hf_ne hcm
  have hm_eq : m = n := by
    have hd := congrArg natDegree hcm
    rw [hdeg, natDegree_C_mul_X_pow m c hc_ne] at hd; exact hd.symm
  subst hm_eq
  obtain ⟨a, ha⟩ : (cosetSquares p q ζ k).Nonempty :=
    Finset.card_pos.mp (by rw [card_cosetSquares hp hq_odd hp_eq hζ hk]; omega)
  have ha_mem := mem_cosetSquares.mp ha
  have ha_ne : a ≠ 0 := (mem_quadraticResidues_iff.mp ha_mem.1).1
  have hfa := computesSquareRootsOn_iff.mp hf a ha
  rw [hcm, eval_mul, eval_C, eval_pow, eval_X, mul_pow, ← pow_mul, mul_comm n 2, h2n,
    pow_add, pow_one, ha_mem.2] at hfa
  have hc2_mul : c ^ 2 * ζ ^ k = 1 :=
    mul_right_cancel₀ ha_ne (by calc c ^ 2 * ζ ^ k * a = c ^ 2 * (ζ ^ k * a) := by ring
      _ = 1 * a := by rw [hfa, one_mul])
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have hc2_eq : c ^ 2 = (τ⁻¹ ^ k) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero k hζ_ne)
    rw [hc2_mul, ← pow_mul, mul_comm k 2, pow_mul, inv_pow, hτ, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero k hζ_ne)]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2_eq with hc_pos | hc_neg
  · exact ⟨1, by rw [hcm, hc_pos, minimalCosetPoly_def, signCast_one, C_1, one_mul]⟩
  · refine ⟨-1, ?_⟩
    rw [hcm, hc_neg, minimalCosetPoly_def, signCast_neg_one, C_neg, C_neg, C_1]
    ring

/-! ### Specialization to $p \equiv 3 \pmod 4$ -/

private lemma cosetSquares_zero_of_three_mod_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    cosetSquares p ((p - 1) / 2) (1 : ZMod p) 0 = quadraticResidues (ZMod p) := by
  have hζ : IsPrimitiveRoot (1 : ZMod p) (2 ^ (1 - 1)) := by simp
  simpa using biUnion_cosetSquares (by omega : p ≠ 2) (Nat.odd_iff.mpr (by omega))
    (by omega : p - 1 = 2 ^ 1 * ((p - 1) / 2)) hζ

/-- When $p \equiv 3 \pmod 4$, the monomial $X^{(p + 1)/4}$ computes square roots on $S$. -/
theorem computesSquareRoots_pow_add_one_div_four {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    ComputesSquareRoots (X ^ ((p + 1) / 4) : (ZMod p)[X]) := by
  have h := computesSquareRootsOn_minimalCosetPoly (p := p)
    (Nat.odd_iff.mpr (by omega) : Odd ((p - 1) / 2)) (one_pow 2) 0
  rw [cosetSquares_zero_of_three_mod_four hp4, minimalCosetPoly_def,
    show ((p - 1) / 2 + 1) / 2 = (p + 1) / 4 by omega] at h
  simpa [computesSquareRoots_def] using h

/-- When $p \equiv 3 \pmod 4$, every nonconstant square-root polynomial $f \in \mathcal{F}$ has
degree at least $(p + 1)/4$. -/
theorem natDegree_ge_add_one_div_four_of_natDegree_pos {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) {f : (ZMod p)[X]} (hf : ComputesSquareRoots f)
    (hf_pos : 0 < f.natDegree) :
    (p + 1) / 4 ≤ f.natDegree := by
  have hζ : IsPrimitiveRoot (1 : ZMod p) (2 ^ (1 - 1)) := by simp
  have hf_c : ComputesSquareRootsOn (cosetSquares p ((p - 1) / 2) 1 0) f := by
    rwa [cosetSquares_zero_of_three_mod_four hp4, ← computesSquareRoots_def]
  have hle := minimalCosetPoly_natDegree_le_of_natDegree_pos (by omega)
    (Nat.odd_iff.mpr (by omega)) (by omega : p - 1 = 2 ^ 1 * ((p - 1) / 2)) hζ (by decide)
    hf_c hf_pos
  omega

/-- When $p \equiv 3 \pmod 4$ and $p \ge 7$, every polynomial $f \in \mathcal{F}$ has degree at
least $(p + 1)/4$. -/
theorem natDegree_ge_add_one_div_four_of_seven_le {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hp7 : 7 ≤ p) {f : (ZMod p)[X]} (hf : ComputesSquareRoots f) :
    (p + 1) / 4 ≤ f.natDegree := by
  have hζ : IsPrimitiveRoot (1 : ZMod p) (2 ^ (1 - 1)) := by simp
  have hf_c : ComputesSquareRootsOn (cosetSquares p ((p - 1) / 2) 1 0) f := by
    rwa [cosetSquares_zero_of_three_mod_four hp4, ← computesSquareRoots_def]
  have hle := minimalCosetPoly_natDegree_le_of_three_le (by omega)
    (Nat.odd_iff.mpr (by omega)) (by omega) (by omega : p - 1 = 2 ^ 1 * ((p - 1) / 2)) hζ
    (by decide) hf_c
  omega

/-- Counterexample at $p = 3 \equiv 3 \pmod 4$: the constant polynomial $f(X) = 1$ computes square
roots on $S = \{1\}$ with $\deg f = 0 < 1 = (3 + 1)/4$. -/
theorem counterexample_three_mod_four_p3 :
    Nat.Prime 3 ∧ 3 % 4 = 3 ∧ ComputesSquareRoots (1 : (ZMod 3)[X]) ∧
      (1 : (ZMod 3)[X]).natDegree < (3 + 1) / 4 := by
  refine ⟨by decide, by decide, ?_, by simp⟩
  rw [computesSquareRoots_iff]
  intro a ha
  rw [mem_quadraticResidues_zmod_iff_pow_eq_one (by decide : 3 ≠ 2)] at ha
  simpa using ha.symm

/-- When $p \equiv 3 \pmod 4$ and $p \ge 11$, any $f \in \mathcal{F}$ of minimal degree
$(p + 1)/4$ equals $\pm X^{(p + 1)/4}$. -/
theorem eq_pm_pow_add_one_div_four_of_eleven_le {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hp11 : 11 ≤ p) {f : (ZMod p)[X]} (hf : ComputesSquareRoots f)
    (hdeg : f.natDegree = (p + 1) / 4) :
    ∃ u : ℤˣ, f = C (signCast u) * X ^ ((p + 1) / 4) := by
  have hζ : IsPrimitiveRoot (1 : ZMod p) (2 ^ (1 - 1)) := by simp
  have hf_c : ComputesSquareRootsOn (cosetSquares p ((p - 1) / 2) 1 0) f := by
    rwa [cosetSquares_zero_of_three_mod_four hp4, ← computesSquareRoots_def]
  obtain ⟨u, hu⟩ := eq_pm_minimalCosetPoly_of_five_le (by omega) (Nat.odd_iff.mpr (by omega))
    (by omega) (by omega : p - 1 = 2 ^ 1 * ((p - 1) / 2)) hζ (one_pow 2) (by decide) hf_c
    (by omega)
  exact ⟨u, by simpa [minimalCosetPoly_def, show ((p - 1) / 2 + 1) / 2 = (p + 1) / 4 by omega]
    using hu⟩

/-! ### Tonelli–Shanks polynomials: cardinality, degree bound, and leading coefficient -/

/-- Evaluation of `tonelliShanksPoly s q τ h` on the $k$-th coset $S_k$. -/
theorem eval_tonelliShanksPoly_of_mem_cosetSquares {p s q : ℕ} [Fact p.Prime]
    {ζ τ : ZMod p} (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ)
    (h : SignVec (2 ^ (s - 1))) (k : Fin (2 ^ (s - 1))) {a : ZMod p}
    (ha : a ∈ cosetSquares p q ζ k) :
    (tonelliShanksPoly s q τ h).eval a = signCast (h k) * (minimalCosetPoly q τ k).eval a := by
  rw [tonelliShanksPoly_def, hτ, eval_sum_eq, Finset.sum_eq_single k]
  · rw [eval_mul, eval_mul, eval_C, eval_gluingBasis_self hζ k.isLt ha, mul_one]
  · intro j _ hjk
    rw [eval_mul, eval_gluingBasis_of_ne k.isLt (fun hv ↦ hjk (Fin.ext hv)) ha, mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- Every Tonelli–Shanks polynomial computes square roots on $S$. -/
theorem computesSquareRoots_tonelliShanksPoly {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ)
    (h : SignVec (2 ^ (s - 1))) :
    ComputesSquareRoots (tonelliShanksPoly s q τ h) := by
  rw [computesSquareRoots_iff]
  intro a ha
  rw [← biUnion_cosetSquares hp hq_odd hp_eq hζ, Finset.mem_biUnion] at ha
  obtain ⟨k, hk_mem, hak⟩ := ha
  rw [eval_tonelliShanksPoly_of_mem_cosetSquares hζ hτ h ⟨k, Finset.mem_range.mp hk_mem⟩ hak,
    mul_pow, signCast_sq, one_mul]
  exact computesSquareRootsOn_iff.mp (computesSquareRootsOn_minimalCosetPoly hq_odd hτ k) a hak

/-- Distinct sign vectors $h \in E_{2^{s - 1}}$ produce distinct Tonelli–Shanks polynomials. -/
theorem tonelliShanksPoly_injective {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ) :
    Function.Injective (tonelliShanksPoly s q τ) := by
  intro h₁ h₂ heq
  funext k
  obtain ⟨a, ha⟩ : (cosetSquares p q ζ k).Nonempty :=
    Finset.card_pos.mp (by rw [card_cosetSquares hp hq_odd hp_eq hζ k.isLt]; exact hq_odd.pos)
  have heval := congrArg (fun P : (ZMod p)[X] ↦ P.eval a) heq
  rw [eval_tonelliShanksPoly_of_mem_cosetSquares hζ hτ h₁ k ha,
    eval_tonelliShanksPoly_of_mem_cosetSquares hζ hτ h₂ k ha] at heval
  have hfk_sq := computesSquareRootsOn_iff.mp
    (computesSquareRootsOn_minimalCosetPoly hq_odd hτ k) a ha
  have ha_ne : a ≠ 0 := (mem_quadraticResidues_iff.mp (mem_cosetSquares.mp ha).1).1
  have hfk_ne : (minimalCosetPoly q τ k).eval a ≠ 0 := by
    rintro h0; rw [h0, zero_pow (by decide)] at hfk_sq; exact ha_ne hfk_sq.symm
  exact signCast_injective (two_ne_zero_of_ne_two hp) (mul_right_cancel₀ hfk_ne heval)

/-- There are $2^{2^{s - 1}}$ distinct Tonelli–Shanks polynomials for a fixed choice of $\tau$. -/
theorem card_tonelliShanksPolys {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ) :
    #(tonelliShanksPolys p s q τ) = 2 ^ (2 ^ (s - 1)) := by
  classical
  have himg : tonelliShanksPolys p s q τ =
      (Finset.univ : Finset (SignVec (2 ^ (s - 1)))).image (tonelliShanksPoly s q τ) := by
    ext f; simp
  rw [himg, Finset.card_image_of_injective _ (tonelliShanksPoly_injective hp hq_odd hp_eq hζ hτ),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_int_units]

/-- Equivalent form $(p - 1)/2 - (q - 1)/2 = (q(2^s - 1) + 1)/2$ for the Tonelli–Shanks degree
bound. -/
theorem sub_div_two_eq_odd_mul_sub_one_div_two {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) :
    (p - 1) / 2 - (q - 1) / 2 = (q * (2 ^ s - 1) + 1) / 2 := by
  have hs := one_le_of_prime_sub_one_eq hp hq_odd hp_eq
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hpow := two_pow_eq_two_mul hs
  obtain ⟨m, rfl⟩ := hq_odd
  have hd1 := Nat.one_le_two_pow (n := s - 1)
  have hmul : (2 * m + 1) * (2 * 2 ^ (s - 1) - 1) + 1 =
      2 * (2 ^ (s - 1) * (2 * m + 1) - m) := by
    zify [show 1 ≤ 2 * 2 ^ (s - 1) by omega,
      show m ≤ 2 ^ (s - 1) * (2 * m + 1) by nlinarith]
    ring
  rw [hr, hpow, hmul]; omega

/-- Equivalent form $(p - 1)/2 - (q - 1)/2 = ((2^s - 1)p + 1)/2^{s + 1}$ for the Tonelli–Shanks
degree bound. -/
theorem sub_div_two_eq_mul_add_one_div_two_pow {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) :
    (p - 1) / 2 - (q - 1) / 2 = ((2 ^ s - 1) * p + 1) / 2 ^ (s + 1) := by
  have hs := one_le_of_prime_sub_one_eq hp hq_odd hp_eq
  have hr := half_sub_one_eq hp hq_odd hp_eq
  have hp_ge := (Fact.out : p.Prime).two_le
  have hpow1 := two_pow_eq_two_mul hs
  have hpow2 : 2 ^ (s + 1) = 4 * 2 ^ (s - 1) := by rw [pow_succ, hpow1]; ring
  obtain ⟨m, rfl⟩ := hq_odd
  have hp_val : p = 2 * (2 ^ (s - 1) * (2 * m + 1)) + 1 := by
    rw [hpow1, mul_assoc] at hp_eq; omega
  have hd1 := Nat.one_le_two_pow (n := s - 1)
  have hexact : (2 * 2 ^ (s - 1) - 1) * p + 1 =
      (4 * 2 ^ (s - 1)) * (2 ^ (s - 1) * (2 * m + 1) - m) := by
    rw [hp_val]
    zify [show 1 ≤ 2 * 2 ^ (s - 1) by omega,
      show m ≤ 2 ^ (s - 1) * (2 * m + 1) by nlinarith]
    ring
  rw [hr, hpow1, hpow2, hexact, show (2 * m + 1 - 1) / 2 = m by omega,
    Nat.mul_div_right _ (by positivity)]

private lemma sum_deg_eq_sub_div_two {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hq_odd : Odd q)
    (hp_eq : p - 1 = 2 ^ s * q) :
    (2 ^ (s - 1) - 1) * q + (q + 1) / 2 = (p - 1) / 2 - (q - 1) / 2 := by
  have hr := half_sub_one_eq hp hq_odd hp_eq
  obtain ⟨m, rfl⟩ := hq_odd
  have h1 := Nat.sub_one_mul (2 ^ (s - 1)) (2 * m + 1)
  have h2 : 2 * m + 1 ≤ 2 ^ (s - 1) * (2 * m + 1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

private lemma gluingBasis_eq_C_mul_prod {p : ℕ} (d q : ℕ) (ζ : ZMod p) (k : ℕ) :
    gluingBasis d q ζ k =
      C (∏ i ∈ (Finset.range d).erase k, (ζ ^ k - ζ ^ i)⁻¹) *
        ∏ i ∈ (Finset.range d).erase k, (X ^ q - C (ζ ^ i)) := by
  rw [gluingBasis_def, Finset.prod_mul_distrib, ← map_prod]

private lemma monic_and_natDegree_prod_erase {p d q k : ℕ} [Fact p.Prime] (hq_pos : 0 < q)
    (hk : k < d) (ζ : ZMod p) :
    (∏ i ∈ (Finset.range d).erase k, (X ^ q - C (ζ ^ i))).Monic ∧
      (∏ i ∈ (Finset.range d).erase k, (X ^ q - C (ζ ^ i))).natDegree = (d - 1) * q := by
  refine ⟨monic_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ hq_pos.ne', ?_⟩
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ hq_pos.ne',
    Finset.sum_congr rfl fun i _ ↦ natDegree_X_pow_sub_C (ζ ^ i), Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hk), Finset.card_range, smul_eq_mul]

private lemma prod_sub_pow_primitiveRoot_erase {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    {d k : ℕ} (hζ : IsPrimitiveRoot ζ d) (hk : k < d) :
    ∏ i ∈ (Finset.range d).erase k, (ζ ^ k - ζ ^ i) = (d : R) * (ζ ^ k) ^ (d - 1) := by
  have hd_pos : 0 < d := by omega
  let P : R[X] := ∏ i ∈ (Finset.range d).erase k, (X - C (ζ ^ i))
  let G : R[X] := ∑ j ∈ Finset.range d, X ^ j * C (ζ ^ k) ^ (d - 1 - j)
  have hmul_P : (X - C (ζ ^ k)) * P = X ^ d - 1 := by
    rw [Finset.mul_prod_erase (Finset.range d) (fun i ↦ X - C (ζ ^ i)) (Finset.mem_range.mpr hk)]
    exact prod_X_sub_C_pow_primitiveRoot hd_pos hζ
  have hmul_G : (X - C (ζ ^ k)) * G = X ^ d - 1 := by
    have haux : ∀ m : ℕ, ∀ y : R,
        (X - C y) * (∑ j ∈ Finset.range m, X ^ j * C y ^ (m - 1 - j)) = X ^ m - C (y ^ m) := by
      intro m y; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        simp only [Nat.add_sub_cancel]
        have hsum_eq : ∑ x ∈ Finset.range m, X ^ x * C y ^ (m - x) =
            C y * ∑ x ∈ Finset.range m, X ^ x * C y ^ (m - 1 - x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [show m - x = (m - 1 - x) + 1 by rw [Finset.mem_range] at hx; omega, pow_succ]; ring
        rw [hsum_eq, ← mul_assoc, mul_comm (X - C y) (C y), mul_assoc, ih, Nat.sub_self, pow_zero,
          mul_one, pow_succ y m, C_mul]; ring
    have h := haux d (ζ ^ k)
    rwa [← pow_mul, mul_comm k d, pow_mul, hζ.pow_eq_one, one_pow, C_1] at h
  have hPG : P = G := mul_left_cancel₀ (X_sub_C_ne_zero (ζ ^ k)) (hmul_P.trans hmul_G.symm)
  have heval := congrArg (fun Q : R[X] ↦ Q.eval (ζ ^ k)) hPG
  simp only [P, G, eval_prod, eval_sub, eval_X, eval_C, eval_sum_eq] at heval
  rw [heval, Finset.sum_congr rfl fun j hj ↦ by
    simp only [eval_mul, eval_pow, eval_X, eval_C]
    rw [← pow_add, show j + (d - 1 - j) = d - 1 by rw [Finset.mem_range] at hj; omega],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Every Tonelli–Shanks polynomial has degree at most $(p - 1)/2 - (q - 1)/2$. -/
theorem natDegree_tonelliShanksPoly_le {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) (τ : ZMod p)
    (h : SignVec (2 ^ (s - 1))) :
    (tonelliShanksPoly s q τ h).natDegree ≤ (p - 1) / 2 - (q - 1) / 2 := by
  rw [← sum_deg_eq_sub_div_two hp hq_odd hp_eq, tonelliShanksPoly_def]
  refine (natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨by positivity, fun k _ ↦ ?_⟩
  dsimp only [Function.comp_apply]
  rw [minimalCosetPoly_def, gluingBasis_eq_C_mul_prod]
  obtain ⟨hPm, hPd⟩ := monic_and_natDegree_prod_erase hq_odd.pos k.isLt (τ ^ 2)
  have hrew : C (signCast (h k)) * (C (τ⁻¹ ^ (k : ℕ)) * X ^ ((q + 1) / 2)) *
      (C (∏ i ∈ (Finset.range (2 ^ (s - 1))).erase (k : ℕ), ((τ ^ 2) ^ (k : ℕ) - (τ ^ 2) ^ i)⁻¹) *
        ∏ i ∈ (Finset.range (2 ^ (s - 1))).erase (k : ℕ), (X ^ q - C ((τ ^ 2) ^ i))) =
      C (signCast (h k) * τ⁻¹ ^ (k : ℕ) *
        ∏ i ∈ (Finset.range (2 ^ (s - 1))).erase (k : ℕ), ((τ ^ 2) ^ (k : ℕ) - (τ ^ 2) ^ i)⁻¹) *
        (X ^ ((q + 1) / 2) *
          ∏ i ∈ (Finset.range (2 ^ (s - 1))).erase (k : ℕ), (X ^ q - C ((τ ^ 2) ^ i))) := by
    simp only [C_mul]; ring
  rw [hrew]
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hPm.ne_zero, natDegree_X_pow, hPd]; omega

/-- Nonzero monomials of any Tonelli–Shanks polynomial occur only in degrees of the arithmetic
progression $(p - 1)/2 - (q - 1)/2 - n q$ ($0 \le n < 2^{s - 1}$). -/
theorem coeff_tonelliShanksPoly_eq_zero_of_forall_ne {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) (τ : ZMod p)
    (h : SignVec (2 ^ (s - 1))) {m : ℕ}
    (hm : ∀ n < 2 ^ (s - 1), m ≠ (p - 1) / 2 - (q - 1) / 2 - n * q) :
    (tonelliShanksPoly s q τ h).coeff m = 0 := by
  have hmax := sum_deg_eq_sub_div_two hp hq_odd hp_eq
  rw [tonelliShanksPoly_def, coeff_sum_eq]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [minimalCosetPoly_def, gluingBasis_eq_C_mul_prod]
  let d := 2 ^ (s - 1)
  have hd_pos : 0 < d := by positivity
  let Q : (ZMod p)[X] := ∏ i ∈ (Finset.range d).erase (k : ℕ), (X - C ((τ ^ 2) ^ i))
  have hQ_deg : Q.natDegree = d - 1 := by
    simpa using (monic_and_natDegree_prod_erase Nat.one_pos k.isLt (τ ^ 2)).2
  have hQ_sum : Q = ∑ j ∈ Finset.range d, C (Q.coeff j) * X ^ j := by
    ext r; rw [coeff_sum_eq]
    by_cases hr : r < d
    · rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr; simp [coeff_C_mul, coeff_X_pow, hbr.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [coeff_C_mul, coeff_X_pow, show r ≠ b by rw [Finset.mem_range] at hb; omega]]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hprod_expand : (∏ i ∈ (Finset.range d).erase (k : ℕ), (X ^ q - C ((τ ^ 2) ^ i))) =
      ∑ j ∈ Finset.range d, C (Q.coeff j) * X ^ (j * q) := by
    have hc : (∏ i ∈ (Finset.range d).erase (k : ℕ), (X ^ q - C ((τ ^ 2) ^ i))) =
        Q.comp (X ^ q) := by simp only [Q, Polynomial.prod_comp, sub_comp, X_comp, C_comp]
    rw [hc]; conv_lhs => rw [hQ_sum]
    rw [Polynomial.sum_comp]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul,
      mul_comm q j]
  have hrew : C (signCast (h k)) * (C (τ⁻¹ ^ (k : ℕ)) * X ^ ((q + 1) / 2)) *
      (C (∏ i ∈ (Finset.range d).erase (k : ℕ), ((τ ^ 2) ^ (k : ℕ) - (τ ^ 2) ^ i)⁻¹) *
        ∏ i ∈ (Finset.range d).erase (k : ℕ), (X ^ q - C ((τ ^ 2) ^ i))) =
      C (signCast (h k) * τ⁻¹ ^ (k : ℕ) *
        ∏ i ∈ (Finset.range d).erase (k : ℕ), ((τ ^ 2) ^ (k : ℕ) - (τ ^ 2) ^ i)⁻¹) *
        (X ^ ((q + 1) / 2) * ∑ j ∈ Finset.range d, C (Q.coeff j) * X ^ (j * q)) := by
    rw [hprod_expand]; simp only [C_mul]; ring
  rw [hrew, coeff_C_mul, Finset.mul_sum, coeff_sum_eq, Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero]
  rw [Finset.mem_range] at hj
  rw [show X ^ ((q + 1) / 2) * (C (Q.coeff j) * X ^ (j * q)) =
      C (Q.coeff j) * X ^ (j * q + (q + 1) / 2) by
        rw [← mul_assoc, mul_comm (X ^ ((q + 1) / 2)), mul_assoc, ← pow_add, add_comm],
    coeff_C_mul, coeff_X_pow]
  have hne : m ≠ j * q + (q + 1) / 2 := by
    change (d - 1) * q + (q + 1) / 2 = _ at hmax
    have hs1 : (d - 1) * q - (d - 1 - j) * q = j * q := by
      rw [← Nat.sub_mul, show d - 1 - (d - 1 - j) = j by omega]
    have hle : (d - 1 - j) * q ≤ (d - 1) * q := Nat.mul_le_mul_right q (by omega)
    have hval : j * q + (q + 1) / 2 = (p - 1) / 2 - (q - 1) / 2 - (d - 1 - j) * q := by omega
    rw [hval]; exact hm (d - 1 - j) (by omega)
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, mul_zero]

/-- Every Tonelli–Shanks polynomial has degree of the form $(p - 1)/2 - (q - 1)/2 - n q$ for some
$0 \le n < 2^{s - 1}$. -/
theorem exists_natDegree_tonelliShanksPoly_eq {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ)
    (h : SignVec (2 ^ (s - 1))) :
    ∃ n < 2 ^ (s - 1),
      (tonelliShanksPoly s q τ h).natDegree = (p - 1) / 2 - (q - 1) / 2 - n * q := by
  by_contra hall
  push Not at hall
  have hne := ne_zero_of_computesSquareRoots
    (computesSquareRoots_tonelliShanksPoly hp hq_odd hp_eq hζ hτ h)
  exact leadingCoeff_ne_zero.mpr hne
    (coeff_tonelliShanksPoly_eq_zero_of_forall_ne hp hq_odd hp_eq τ h hall)

/-- Explicit formula for the degree-$((p - 1)/2 - (q - 1)/2)$ coefficient of
`tonelliShanksPoly s q τ h`. -/
theorem coeff_tonelliShanksPoly_max_natDegree {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ)
    (h : SignVec (2 ^ (s - 1))) :
    (tonelliShanksPoly s q τ h).coeff ((p - 1) / 2 - (q - 1) / 2) =
      ((2 ^ (s - 1) : ℕ) : ZMod p)⁻¹ *
        ∑ k : Fin (2 ^ (s - 1)), signCast (h k) * τ ^ (k : ℕ) := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have hτ_ne : τ ≠ 0 := by rintro rfl; exact hζ_ne (by simpa using hτ.symm)
  rw [← sum_deg_eq_sub_div_two hp hq_odd hp_eq, tonelliShanksPoly_def, coeff_sum_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [minimalCosetPoly_def, gluingBasis_eq_C_mul_prod, hτ]
  obtain ⟨hPm, hPd⟩ := monic_and_natDegree_prod_erase hq_odd.pos k.isLt ζ
  let P : (ZMod p)[X] := ∏ i ∈ (Finset.range (2 ^ (s - 1))).erase (k : ℕ), (X ^ q - C (ζ ^ i))
  have hXP_coeff : (X ^ ((q + 1) / 2) * P).coeff ((2 ^ (s - 1) - 1) * q + (q + 1) / 2) = 1 := by
    have hm : (X ^ ((q + 1) / 2) * P).Monic := (monic_X_pow _).mul hPm
    have hd : (X ^ ((q + 1) / 2) * P).natDegree = (2 ^ (s - 1) - 1) * q + (q + 1) / 2 := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hPm.ne_zero, natDegree_X_pow, hPd, add_comm]
    rw [← hd]; exact hm.coeff_natDegree
  have hrew : C (signCast (h k)) * (C (τ⁻¹ ^ (k : ℕ)) * X ^ ((q + 1) / 2)) *
      (C (∏ i ∈ (Finset.range (2 ^ (s - 1))).erase (k : ℕ), (ζ ^ (k : ℕ) - ζ ^ i)⁻¹) * P) =
      C (signCast (h k) * τ⁻¹ ^ (k : ℕ) *
        ∏ i ∈ (Finset.range (2 ^ (s - 1))).erase (k : ℕ), (ζ ^ (k : ℕ) - ζ ^ i)⁻¹) *
        (X ^ ((q + 1) / 2) * P) := by simp only [C_mul]; ring
  rw [hrew, coeff_C_mul, hXP_coeff, mul_one, prod_inv_eq,
    prod_sub_pow_primitiveRoot_erase hζ k.isLt]
  have hpow_inv : (ζ ^ (k : ℕ)) ^ (2 ^ (s - 1) - 1) = (ζ ^ (k : ℕ))⁻¹ := by
    apply mul_right_cancel₀ (pow_ne_zero (k : ℕ) hζ_ne)
    rw [inv_mul_cancel₀ (pow_ne_zero (k : ℕ) hζ_ne), ← pow_succ,
      show 2 ^ (s - 1) - 1 + 1 = 2 ^ (s - 1) by have := k.isLt; omega, ← pow_mul,
      mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  rw [hpow_inv, mul_inv, inv_inv, ← hτ, ← pow_mul, mul_comm 2 (k : ℕ), pow_mul]
  calc signCast (h k) * τ⁻¹ ^ (k : ℕ) * (((2 ^ (s - 1) : ℕ) : ZMod p)⁻¹ * (τ ^ (k : ℕ)) ^ 2)
      = ((2 ^ (s - 1) : ℕ) : ZMod p)⁻¹ *
          (signCast (h k) * (τ⁻¹ ^ (k : ℕ) * τ ^ (k : ℕ)) * τ ^ (k : ℕ)) := by ring
    _ = ((2 ^ (s - 1) : ℕ) : ZMod p)⁻¹ * (signCast (h k) * τ ^ (k : ℕ)) := by
        rw [← mul_pow, inv_mul_cancel₀ hτ_ne, one_pow, mul_one]

private lemma sum_pow_tau_ne_zero_and_sub_two_ne_zero {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ) :
    (∑ k : Fin (2 ^ (s - 1)), τ ^ (k : ℕ)) ≠ 0 ∧
      (∑ k : Fin (2 ^ (s - 1)), τ ^ (k : ℕ)) - 2 ≠ 0 := by
  have hs := one_le_of_prime_sub_one_eq hp hq_odd hp_eq
  have h2_ne := two_ne_zero_of_ne_two hp
  rw [Fin.sum_univ_eq_sum_range (τ ^ ·) (2 ^ (s - 1))]
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton]
    exact ⟨one_ne_zero,
      by rw [show (1 : ZMod p) - 2 = -1 by ring]; exact neg_ne_zero.mpr one_ne_zero⟩
  · let m := 2 ^ (s - 2)
    have hm_pos : 0 < m := by positivity
    have hd_eq : 2 ^ (s - 1) = 2 * m := by
      rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
    have hζm_sq : (ζ ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m 2, ← hd_eq, hζ.pow_eq_one]
    have hζm_ne : ζ ^ m ≠ 1 := fun h1 ↦ by
      have hle := Nat.le_of_dvd hm_pos (hζ.dvd_of_pow_eq_one m h1); omega
    have hτd : τ ^ (2 ^ (s - 1)) = -1 := by
      rw [hd_eq, pow_mul, hτ, (sq_eq_one_iff.mp hζm_sq).resolve_left hζm_ne]
    have hgeom : (∑ k ∈ Finset.range (2 ^ (s - 1)), τ ^ k) * (τ - 1) = -2 := by
      rw [geom_sum_mul, hτd]; ring
    refine ⟨fun h0 ↦ neg_ne_zero.mpr h2_ne (by rw [h0, zero_mul] at hgeom; exact hgeom.symm),
      fun h0 ↦ ?_⟩
    have hm := congrArg (· * (τ - 1)) h0
    simp only [sub_mul, zero_mul, hgeom] at hm
    have hτ_ne : τ ≠ 0 := by rintro rfl; exact hζ.ne_zero (by positivity) (by simpa using hτ.symm)
    exact mul_ne_zero h2_ne hτ_ne (by linear_combination -hm)

/-- For the all-ones sign vector $h = (1, \dots, 1)$, there is no leading-term cancellation and
`tonelliShanksPoly s q τ (fun _ ↦ 1)` attains maximum degree $(p - 1)/2 - (q - 1)/2$. -/
theorem natDegree_tonelliShanksPoly_ones {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ) :
    (tonelliShanksPoly s q τ (fun _ ↦ 1)).natDegree = (p - 1) / 2 - (q - 1) / 2 := by
  refine le_antisymm (natDegree_tonelliShanksPoly_le hp hq_odd hp_eq τ _)
    (le_natDegree_of_ne_zero ?_)
  rw [coeff_tonelliShanksPoly_max_natDegree hp hq_odd hp_eq hζ hτ]
  simp only [signCast_one, one_mul]
  have hd_ne : ((2 ^ (s - 1) : ℕ) : ZMod p) ≠ 0 := by
    push_cast; exact pow_ne_zero (s - 1) (two_ne_zero_of_ne_two hp)
  exact mul_ne_zero (inv_ne_zero hd_ne)
    (sum_pow_tau_ne_zero_and_sub_two_ne_zero hp hq_odd hp_eq hζ hτ).1

/-- Strictly more than half of all Tonelli–Shanks polynomials attain the maximum degree
$(p - 1)/2 - (q - 1)/2$. -/
theorem majority_tonelliShanksPolys_max_natDegree {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) {ζ τ : ZMod p}
    (hζ : IsPrimitiveRoot ζ (2 ^ (s - 1))) (hτ : τ ^ 2 = ζ) :
    2 ^ (2 ^ (s - 1)) / 2 <
      #((tonelliShanksPolys p s q τ).filter
        fun f ↦ f.natDegree = (p - 1) / 2 - (q - 1) / 2) := by
  classical
  let d := 2 ^ (s - 1)
  let M := (p - 1) / 2 - (q - 1) / 2
  have hinj := tonelliShanksPoly_injective hp hq_odd hp_eq hζ hτ
  have himg : tonelliShanksPolys p s q τ =
      (Finset.univ : Finset (SignVec d)).image (tonelliShanksPoly s q τ) := by ext f; simp [d]
  rw [himg, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  let L : SignVec d → ZMod p := fun h ↦ ∑ k : Fin d, signCast (h k) * τ ^ (k : ℕ)
  have hd_ne : ((2 ^ (s - 1) : ℕ) : ZMod p) ≠ 0 := by
    push_cast; exact pow_ne_zero (s - 1) (two_ne_zero_of_ne_two hp)
  have hdeg_iff : ∀ h : SignVec d, (tonelliShanksPoly s q τ h).natDegree = M ↔ L h ≠ 0 := by
    intro h; refine ⟨fun hdeg hL0 ↦ ?_, fun hL_ne ↦ ?_⟩
    · have hc0 : (tonelliShanksPoly s q τ h).coeff M = 0 := by
        rw [coeff_tonelliShanksPoly_max_natDegree hp hq_odd hp_eq hζ hτ h]
        exact mul_eq_zero_of_right _ hL0
      have hne0 := ne_zero_of_computesSquareRoots
        (computesSquareRoots_tonelliShanksPoly hp hq_odd hp_eq hζ hτ h)
      exact leadingCoeff_ne_zero.mpr hne0 (by rw [leadingCoeff, hdeg, hc0])
    · refine le_antisymm (natDegree_tonelliShanksPoly_le hp hq_odd hp_eq τ h)
        (le_natDegree_of_ne_zero ?_)
      rw [coeff_tonelliShanksPoly_max_natDegree hp hq_odd hp_eq hζ hτ h]
      exact mul_ne_zero (inv_ne_zero hd_ne) hL_ne
  let Z : Finset (SignVec d) := Finset.univ.filter fun h ↦ L h = 0
  let G : Finset (SignVec d) := Finset.univ.filter fun h ↦ ¬L h = 0
  have hG_eq : (Finset.univ.filter fun h ↦ (tonelliShanksPoly s q τ h).natDegree = M) = G := by
    ext h; simp [G, hdeg_iff h]
  rw [hG_eq]
  have hZG_card : #Z + #G = 2 ^ d := by
    have hu := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (SignVec d)))
      (fun h ↦ L h = 0)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_int_units] at hu
    exact hu
  let i0 : Fin d := ⟨0, by positivity⟩
  let σ₀ : SignVec d → SignVec d := fun h ↦ Function.update h i0 (-h i0)
  have hσ_inv : ∀ h : SignVec d, σ₀ (σ₀ h) = h := fun h ↦ by
    ext k; by_cases hk : k = i0 <;> simp [σ₀, hk]
  have hσ_inj : Function.Injective σ₀ := Function.LeftInverse.injective hσ_inv
  have hL_flip : ∀ h : SignVec d, L (σ₀ h) = L h - 2 * signCast (h i0) := fun h ↦ by
    have hdiff : L (σ₀ h) - L h = -2 * signCast (h i0) := by
      simp only [L, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i0]
      · simp only [σ₀, Function.update_self, signCast_neg, i0, pow_zero, mul_one]; ring
      · intro k _ hk; simp [σ₀, hk]
      · intro hnot; exact absurd (Finset.mem_univ i0) hnot
    linear_combination hdiff
  have hdisj : Disjoint Z (Z.image σ₀) := by
    rw [Finset.disjoint_left]
    intro h hhZ hhimg
    obtain ⟨h', hh'Z, rfl⟩ := Finset.mem_image.mp hhimg
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hhZ hh'Z
    rw [hL_flip h', hh'Z, zero_sub] at hhZ
    have hunit_ne : (signCast (h' i0) : ZMod p) ≠ 0 := by
      rcases signCast_eq_one_or_neg_one (R := ZMod p) (h' i0) with h1 | hm1
      · rw [h1]; exact one_ne_zero
      · rw [hm1]; exact neg_ne_zero.mpr one_ne_zero
    exact mul_ne_zero (two_ne_zero_of_ne_two hp) hunit_ne (neg_eq_zero.mp hhZ)
  let h₀ : SignVec d := fun _ ↦ 1
  obtain ⟨hones1, hones2⟩ := sum_pow_tau_ne_zero_and_sub_two_ne_zero hp hq_odd hp_eq hζ hτ
  have hh₀_not_Z : h₀ ∉ Z := by
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, L, h₀, signCast_one, one_mul]
    exact hones1
  have hh₀_not_img : h₀ ∉ Z.image σ₀ := by
    rw [Finset.mem_image]; rintro ⟨h', hh'Z, heq⟩
    have hh'_eq : h' = σ₀ h₀ := by rw [← heq, hσ_inv]
    subst hh'_eq
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hh'Z
    rw [hL_flip h₀] at hh'Z
    simp only [L, h₀, signCast_one, one_mul, mul_one] at hh'Z
    exact hones2 hh'Z
  have hcard_bound := Finset.card_le_card (Finset.subset_univ (insert h₀ (Z ∪ Z.image σ₀)))
  rw [Finset.card_insert_of_notMem (Finset.notMem_union.mpr ⟨hh₀_not_Z, hh₀_not_img⟩),
    Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hσ_inj,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_int_units] at hcard_bound
  have hpow_even : 2 ^ d = 2 * 2 ^ (d - 1) := two_pow_eq_two_mul Nat.one_le_two_pow
  change 2 ^ d / 2 < #G
  rw [hpow_even] at hZG_card hcard_bound ⊢
  omega

/-- For every odd prime $p$ with $p - 1 = 2^s q$ ($q$ odd), there exists a square-root polynomial
$f \in \mathcal{F}$ of degree at most $(p - 1)/2 - (q - 1)/2$. -/
theorem exists_computesSquareRoots_natDegree_le {p s q : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hq_odd : Odd q) (hp_eq : p - 1 = 2 ^ s * q) :
    ∃ f : (ZMod p)[X], ComputesSquareRoots f ∧ f.natDegree ≤ (p - 1) / 2 - (q - 1) / 2 := by
  have hs := one_le_of_prime_sub_one_eq hp hq_odd hp_eq
  have hp_gt1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨γ, hγ⟩ := exists_primitiveRoot_sub_one p
  have hτ_prim : IsPrimitiveRoot (γ ^ q) (2 ^ s) :=
    hγ.pow hp_gt1 (by rw [hp_eq, mul_comm])
  have hζ_prim : IsPrimitiveRoot ((γ ^ q) ^ 2) (2 ^ (s - 1)) :=
    hτ_prim.pow (by positivity) (two_pow_eq_two_mul hs)
  exact ⟨tonelliShanksPoly s q (γ ^ q) (fun _ ↦ 1),
    computesSquareRoots_tonelliShanksPoly hp hq_odd hp_eq hζ_prim rfl (fun _ ↦ 1),
    natDegree_tonelliShanksPoly_le hp hq_odd hp_eq (γ ^ q) (fun _ ↦ 1)⟩

/-- When $p \equiv 5 \pmod 8$, there exists a Tonelli–Shanks polynomial computing square roots on
$S$ of degree $(3p + 1)/8$. -/
theorem exists_computesSquareRoots_natDegree_eq_of_five_mod_eight {p : ℕ} [Fact p.Prime]
    (hp8 : p % 8 = 5) :
    ∃ f : (ZMod p)[X], ComputesSquareRoots f ∧ f.natDegree = (3 * p + 1) / 8 := by
  let q := (p - 1) / 4
  have hp2 : p ≠ 2 := by omega
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hp_eq : p - 1 = 2 ^ 2 * q := by omega
  obtain ⟨γ, hγ⟩ := exists_primitiveRoot_sub_one p
  have hτ_prim : IsPrimitiveRoot (γ ^ q) (2 ^ 2) :=
    hγ.pow (by omega) (by rw [hp_eq, mul_comm])
  have hζ_prim : IsPrimitiveRoot ((γ ^ q) ^ 2) (2 ^ (2 - 1)) :=
    hτ_prim.pow (by decide) rfl
  refine ⟨tonelliShanksPoly 2 q (γ ^ q) (fun _ ↦ 1),
    computesSquareRoots_tonelliShanksPoly hp2 hq_odd hp_eq hζ_prim rfl (fun _ ↦ 1), ?_⟩
  rw [natDegree_tonelliShanksPoly_ones hp2 hq_odd hp_eq hζ_prim rfl]
  omega

end Papers.arxiv_2511_22881
