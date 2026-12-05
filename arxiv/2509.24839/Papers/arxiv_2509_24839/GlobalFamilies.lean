module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Björn Kriepke, Gohar Kyureghyan,
   "There are siblings of χ which are permutations for n even", arXiv:2509.24839 (v1),
   https://arxiv.org/abs/2509.24839. Original paper copyright (c) 2025 Björn Kriepke and
   Gohar Kyureghyan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24839.XiDetermination

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part III): Multiple-Length Bijectivity, Corollary 3, Additive Families, and Example 2

Formalizes the remainder of Section 3 of Kriepke and Kyureghyan (`arXiv:2509.24839v1`):

- **Divisor-free multiple lifting & Corollary 3 (`cor:n_reducesto_m`)**:
  - `bijective_evalGammas_of_not_dvd`, `bijective_evalGammas_mul_of_not_dvd`: if $nv$ is not
    divisible by $2\mathrm{ord}(g_i)$ for any irreducible factor $g_i$ of $F$, then
    `evalGammas (n * v) F` is a permutation on $\mathbb{F}_2^{nv}$.
  - `bijective_evalGammas_two_pow_mul_iff`: for $n = 2^s m$ ($s \ge 2$, $m$ odd), $f \in G$ is a
    permutation on $\mathbb{F}_2^n$ if and only if it is a permutation on $\mathbb{F}_2^{2m}$.
- **Additive perturbations of permutations**:
  - `bijective_add_mul_X_mul_X_pow_add_one`: adding any multiple $G(X) X (X^m + 1)$ to a
    polynomial $F$ coprime with $X(X^m + 1)$ ($m$ odd) yields a permutation on
    $\mathbb{F}_2^{2^s m}$ for every $s \ge 0$ (and $\mathbb{F}_2^{2^s n}$ when $n = 2^r m$).
- **Example 2**:
  - `tau`, `tauPrime`: $\tau = \gamma_0 + \gamma_2 + \gamma_6$ has algebraic degree $4$ and
    $\xi(\tau) = \{14\}$; for every $G \in \mathbb{F}_2[X]$, $H(X) = 1 + X + X^3 + G(X) X
    (X^{11} + 1)$ yields a permutation on $\mathbb{F}_2^{2^s \cdot 11}$ for all $s \ge 1$
    (`bijective_tau_add_mul_two_pow_mul_11`); in particular $\tau' = \gamma_0 + \gamma_6 +
    \gamma_{24}$ is a permutation on $\mathbb{F}_2^{2^s \cdot 11}$ distinct from $\tau$, with
    algebraic degree $12$ for $s = 1$ and $13$ for $s \ge 2$.

## Main declarations

- `Papers.«arxiv-2509.24839».bijective_evalGammas_mul_of_not_dvd`: partial converse to Lemma 7.
- `Papers.«arxiv-2509.24839».bijective_evalGammas_two_pow_mul_iff`: Corollary 3.
- `Papers.«arxiv-2509.24839».bijective_add_mul_X_mul_X_pow_add_one`: general additive perturbation
  construction.
- `Papers.«arxiv-2509.24839».tau`, `Papers.«arxiv-2509.24839».tauPrime`,
  `Papers.«arxiv-2509.24839».bijective_tau_add_mul_two_pow_mul_11`: Example 2.

## Source correspondence

- `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`): Section 3
  (partial converse of Lemma 7, Corollary 3, additive perturbations, and Example 2).
-/

@[expose] public section

namespace Papers.arxiv_2509_24839

open BooleanFunction Polynomial

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private lemma poly_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]

/-! ### Partial Converse of Lemma 7 and Corollary 3 -/

section MultipleLiftingAndCorollary3

/-- Exact divisibility characterization of bijectivity: for $F \in \mathbb{F}_2[X]$ with
$F(0) = 1$ and $m \ge 1$, `evalGammas m F` is a permutation on $\mathbb{F}_2^m$ if and only if
no $2\mathrm{ord}(g)$ divides $m$ for any irreducible factor $g$ of $F$. -/
theorem bijective_evalGammas_iff_not_dvd {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1)
    {m : ℕ} (hm : 0 < m) :
    Function.Bijective (evalGammas m F) ↔
      ∀ g ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset, ¬ (2 * polyOrder g ∣ m) := by
  have h := (not_bijective_evalGammas_iff hF0 hm).not
  push Not at h
  exact h

/-- Partial converse to the divisor-closure criterion: for $F \in \mathbb{F}_2[X]$ with
$F(0) = 1$ and $n, v \ge 1$, `evalGammas (n * v) F` is a permutation on $\mathbb{F}_2^{nv}$ if
and only if `evalGammas n F` is a permutation on $\mathbb{F}_2^n$ and $2\mathrm{ord}(g) \nmid nv$
for every irreducible factor $g$ of $F$. -/
theorem bijective_evalGammas_mul_iff {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1)
    {n v : ℕ} (hn : 0 < n) (hv : 0 < v) :
    Function.Bijective (evalGammas (n * v) F) ↔
      Function.Bijective (evalGammas n F) ∧
        ∀ g ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset,
          ¬ (2 * polyOrder g ∣ n * v) := by
  have hnv : 0 < n * v := Nat.mul_pos hn hv
  refine ⟨fun h ↦ ⟨bijective_evalGammas_of_dvd hn hnv (dvd_mul_right n v) h,
    (bijective_evalGammas_iff_not_dvd hF0 hnv).mp h⟩,
    fun h ↦ (bijective_evalGammas_iff_not_dvd hF0 hnv).mpr h.2⟩

/-- Direct sufficiency form of the multiple-lifting criterion: if $n, v \ge 1$ and $nv$ is not
divisible by $2\mathrm{ord}(g)$ for any irreducible factor $g$ of $F$, then `evalGammas (n * v) F`
is a permutation on $\mathbb{F}_2^{nv}$. -/
theorem bijective_evalGammas_mul_of_not_dvd {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1)
    {n v : ℕ} (hn : 0 < n) (hv : 0 < v)
    (hndvd : ∀ g ∈ (UniqueFactorizationMonoid.normalizedFactors F).toFinset,
      ¬ (2 * polyOrder g ∣ n * v)) :
    Function.Bijective (evalGammas (n * v) F) :=
  (bijective_evalGammas_iff_not_dvd hF0 (Nat.mul_pos hn hv)).mpr hndvd

/-- Let $n = 2^s \cdot m$ with $s \ge 2$ and $m \ge 1$ odd.
Then $f = \psi([F]) \in G$ is a permutation on $\mathbb{F}_2^n$ if and only if it is a
permutation on $\mathbb{F}_2^{2m}$. -/
theorem bijective_evalGammas_two_pow_mul_iff {F : (ZMod 2)[X]} (hF0 : F.eval 0 = 1)
    {s m : ℕ} (hs : 2 ≤ s) (hm : Odd m) :
    Function.Bijective (evalGammas (2 ^ s * m) F) ↔
      Function.Bijective (evalGammas (2 * m) F) := by
  have h1 := bijective_evalGammas_iff_gcd_odd (by omega : 1 ≤ s) hm hF0
  have h2 := bijective_evalGammas_iff_gcd_odd (le_rfl : 1 ≤ 1) hm hF0
  rw [pow_one] at h2
  exact h1.trans h2.symm

end MultipleLiftingAndCorollary3

/-! ### Additive Perturbations and Example 2 (`τ` and `τ'`) -/

section AdditivePerturbationsAndExample2

private lemma one_add_pow_two_pow (P : (ZMod 2)[X]) (k : ℕ) :
    (1 + P) ^ (2 ^ k) = 1 + P ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (1 + P) ^ (2 ^ (k + 1)) = ((1 + P) ^ (2 ^ k)) ^ 2 := by rw [pow_succ, pow_mul]
      _ = (1 + P ^ (2 ^ k)) ^ 2 := by rw [ih]
      _ = 1 + (P ^ (2 ^ k) + P ^ (2 ^ k)) + P ^ (2 ^ (k + 1)) := by
        rw [Nat.pow_succ, pow_mul]
        ring
      _ = 1 + P ^ (2 ^ (k + 1)) := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- **Additive Manipulation Theorem** (Section 3): if $F \in \mathbb{F}_2[X]$ is coprime with
$X(X^m + 1)$ ($m \ge 1$ odd), then for every $G \in \mathbb{F}_2[X]$ the perturbed polynomial
$H(X) = F(X) + G(X) X (X^m + 1)$ also has $H(0) = 1$ and is coprime with $X(X^m + 1)$, hence
defines a permutation `evalGammas (2 ^ s * m) H` on $\mathbb{F}_2^{2^s m}$ for every $s \ge 0$. -/
theorem bijective_add_mul_X_mul_X_pow_add_one {F G : (ZMod 2)[X]} {m : ℕ} (hm : Odd m)
    (hcop : IsCoprime F (X * (X ^ m + 1))) (s : ℕ) :
    let H : (ZMod 2)[X] := F + G * X * (X ^ m + 1)
    H.eval 0 = 1 ∧
      IsCoprime H (X * (X ^ m + 1)) ∧
      Function.Bijective (evalGammas (2 ^ s * m) H) := by
  intro H
  have hF_X : IsCoprime F X := (IsCoprime.mul_right_iff.mp hcop).1
  have hF_m : IsCoprime F (X ^ m + 1) := (IsCoprime.mul_right_iff.mp hcop).2
  have hF0 : F.eval 0 = 1 := by
    rcases zmod2_eq_zero_or_one (F.eval 0) with h0 | h1
    · exfalso
      have hXdvd : X ∣ F := by
        have := dvd_iff_isRoot.mpr h0
        simpa using this
      have hunit := hF_X.isUnit_of_dvd' hXdvd dvd_rfl
      have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
      simp at hdeg
    · exact h1
  have hH0 : H.eval 0 = 1 := by
    simp [H, hF0]
  have hH_cop : IsCoprime H (X * (X ^ m + 1)) := by
    rcases hcop with ⟨A, B, hAB⟩
    refine ⟨A, B - A * G, ?_⟩
    calc A * (F + G * X * (X ^ m + 1)) + (B - A * G) * (X * (X ^ m + 1))
        = A * F + B * (X * (X ^ m + 1)) := by ring
      _ = 1 := hAB
  refine ⟨hH0, hH_cop, ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [pow_zero, one_mul]
    exact bijective_evalGammas_of_odd hm hH0
  · have hmpos : 0 < m := by obtain ⟨k, rfl⟩ := hm; omega
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    have heven : Even (2 ^ (k + 1) * m) := by
      rw [pow_succ', mul_assoc]
      exact ⟨2 ^ k * m, by ring⟩
    have hn0 : 0 < 2 ^ (k + 1) * m := by positivity
    have hH_m : IsCoprime H (1 + X ^ m) := by
      rw [add_comm]
      exact (IsCoprime.mul_right_iff.mp hH_cop).2
    have hhalf_pow : (1 + X ^ (2 ^ (k + 1) * m / 2) : (ZMod 2)[X]) = (1 + X ^ m) ^ (2 ^ k) := by
      have hpow_eq : 2 ^ (k + 1) * m / 2 = m * 2 ^ k := by
        rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide : 0 < 2), mul_comm]
      rw [one_add_pow_two_pow, ← pow_mul, hpow_eq]
    have hcop_half : IsCoprime H (1 + X ^ (2 ^ (k + 1) * m / 2)) := by
      rw [hhalf_pow]
      exact hH_m.pow_right
    have hmod_eq : (X ^ (2 ^ (k + 1) * m) + X ^ (2 ^ (k + 1) * m / 2) : (ZMod 2)[X]) =
        X ^ (2 ^ (k + 1) * m / 2) * (1 + X ^ (2 ^ (k + 1) * m / 2)) := by
      have hn_half : 2 ^ (k + 1) * m / 2 + 2 ^ (k + 1) * m / 2 = 2 ^ (k + 1) * m := by
        obtain ⟨j, hj⟩ := heven
        omega
      calc X ^ (2 ^ (k + 1) * m) + X ^ (2 ^ (k + 1) * m / 2)
          = X ^ (2 ^ (k + 1) * m / 2 + 2 ^ (k + 1) * m / 2) +
              X ^ (2 ^ (k + 1) * m / 2) := by rw [hn_half]
        _ = X ^ (2 ^ (k + 1) * m / 2) * X ^ (2 ^ (k + 1) * m / 2) +
              X ^ (2 ^ (k + 1) * m / 2) * 1 := by rw [pow_add, mul_one]
        _ = X ^ (2 ^ (k + 1) * m / 2) * (1 + X ^ (2 ^ (k + 1) * m / 2)) := by ring
    have hunit : IsUnit (rQuotMk (2 ^ (k + 1) * m) H) := by
      rw [rQuotMk_def, isUnit_quotMk_iff_isCoprime, hmod_eq]
      exact (isCoprime_X_of_eval_zero_eq_one hH0).pow_right.mul_right hcop_half
    exact (bijective_evalGammas_iff_isUnit heven hn0 hH0).mpr hunit

/-- DRY degree helper for a sum of three distinct $\gamma_{2k}$ terms when $n$ is even. -/
lemma vecAlgebraicDegree_gamma_triple_of_even {n : ℕ} (hn : Even n) (hn0 : 0 < n)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a < n) (hb : b < n) (hc : c < n) :
    vecAlgebraicDegree (gamma n (2 * a) + gamma n (2 * b) + gamma n (2 * c)) =
      max (max (min a (n / 2) + 1) (min b (n / 2) + 1)) (min c (n / 2) + 1) := by
  let ka : Fin n := ⟨a, ha⟩
  let kb : Fin n := ⟨b, hb⟩
  let kc : Fin n := ⟨c, hc⟩
  have hne_ab : ka ≠ kb := fun h ↦ hab (congrArg Fin.val h)
  have hne_ac : ka ≠ kc := fun h ↦ hac (congrArg Fin.val h)
  have hne_bc : kb ≠ kc := fun h ↦ hbc (congrArg Fin.val h)
  let coeff : Fin n → ZMod 2 := fun k ↦
    (if k = ka then 1 else 0) + (if k = kb then 1 else 0) + (if k = kc then 1 else 0)
  have hsum : gamma n (2 * a) + gamma n (2 * b) + gamma n (2 * c) =
      ∑ k : Fin n, coeff k • gamma n (2 * k.val) := by
    simp only [coeff, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hcoeff0 : coeff ≠ 0 := fun h ↦ by
    have : coeff ka = 0 := congrFun h ka
    simp [coeff, hne_ab, hne_ac] at this
  rw [hsum, vecAlgebraicDegree_sum_gamma_of_even hn hn0 coeff hcoeff0]
  have hfilt : (Finset.univ.filter fun k : Fin n ↦ coeff k ≠ 0) = {ka, kb, kc} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, coeff]
    by_cases hka : k = ka
    · subst hka; simp [hne_ab, hne_ac]
    · by_cases hkb : k = kb
      · subst hkb; simp [hne_ab.symm, hne_bc]
      · by_cases hkc : k = kc
        · subst hkc; simp [hne_ac.symm, hne_bc.symm]
        · simp [hka, hkb, hkc]
  rw [hfilt]
  simp only [Finset.sup_insert, Finset.sup_singleton, ka, kb, kc]
  change max (min a (n / 2) + 1) (max (min b (n / 2) + 1) (min c (n / 2) + 1)) = _
  omega

/-- DRY degree helper for a sum of three distinct $\gamma_{2k}$ terms when $n$ is odd. -/
lemma vecAlgebraicDegree_gamma_triple_of_odd {n : ℕ} (hn : Odd n)
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a < (n + 1) / 2) (hb : b < (n + 1) / 2) (hc : c < (n + 1) / 2) :
    vecAlgebraicDegree (gamma n (2 * a) + gamma n (2 * b) + gamma n (2 * c)) =
      max (max (a + 1) (b + 1)) (c + 1) := by
  let ka : Fin ((n + 1) / 2) := ⟨a, ha⟩
  let kb : Fin ((n + 1) / 2) := ⟨b, hb⟩
  let kc : Fin ((n + 1) / 2) := ⟨c, hc⟩
  have hne_ab : ka ≠ kb := fun h ↦ hab (congrArg Fin.val h)
  have hne_ac : ka ≠ kc := fun h ↦ hac (congrArg Fin.val h)
  have hne_bc : kb ≠ kc := fun h ↦ hbc (congrArg Fin.val h)
  let coeff : Fin ((n + 1) / 2) → ZMod 2 := fun k ↦
    (if k = ka then 1 else 0) + (if k = kb then 1 else 0) + (if k = kc then 1 else 0)
  have hsum : gamma n (2 * a) + gamma n (2 * b) + gamma n (2 * c) =
      ∑ k : Fin ((n + 1) / 2), coeff k • gamma n (2 * k.val) := by
    simp only [coeff, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  have hcoeff0 : coeff ≠ 0 := fun h ↦ by
    have : coeff ka = 0 := congrFun h ka
    simp [coeff, hne_ab, hne_ac] at this
  rw [hsum, vecAlgebraicDegree_sum_gamma_of_odd hn coeff hcoeff0]
  have hfilt : (Finset.univ.filter fun k : Fin ((n + 1) / 2) ↦ coeff k ≠ 0) = {ka, kb, kc} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, coeff]
    by_cases hka : k = ka
    · subst hka; simp [hne_ab, hne_ac]
    · by_cases hkb : k = kb
      · subst hkb; simp [hne_ab.symm, hne_bc]
      · by_cases hkc : k = kc
        · subst hkc; simp [hne_ac.symm, hne_bc.symm]
        · simp [hka, hkb, hkc]
  rw [hfilt]
  simp only [Finset.sup_insert, Finset.sup_singleton, ka, kb, kc]
  change max (a + 1) (max (b + 1) (c + 1)) = _
  omega

/-- The shift-invariant function $\tau = \gamma_0 + \gamma_2 + \gamma_6 = \psi([1 + X + X^3])$
from Example 2. -/
def tau (n : ℕ) : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
  gamma n 0 + gamma n 2 + gamma n 6

/-- Definitional unfolding of `tau`. -/
lemma tau_def (n : ℕ) : tau n = gamma n 0 + gamma n 2 + gamma n 6 := rfl

/-- Polynomial representation $\tau = \psi([1 + X + X^3])$. -/
theorem tau_eq_evalGammas (n : ℕ) : tau n = evalGammas n (1 + X + X ^ 3) := by
  rw [tau_def, map_add, map_add, evalGammas_one, evalGammas_X, evalGammas_X_pow]

private lemma poly_1_X_X3_natDegree : (1 + X + X ^ 3 : (ZMod 2)[X]).natDegree = 3 := by
  have h1X : (1 + X : (ZMod 2)[X]).natDegree ≤ 1 := (natDegree_add_le 1 X).trans (by simp)
  have hlt : (1 + X : (ZMod 2)[X]).natDegree < (X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_X_pow]

/-- The perturbed shift-invariant function $\tau' = \gamma_0 + \gamma_6 + \gamma_{24} =
\psi([1 + X^3 + X^{12}])$ from Example 2 (taking $G(X) = 1$). -/
def tauPrime (n : ℕ) : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
  gamma n 0 + gamma n 6 + gamma n 24

/-- Definitional unfolding of `tauPrime`. -/
lemma tauPrime_def (n : ℕ) : tauPrime n = gamma n 0 + gamma n 6 + gamma n 24 := rfl

/-- Polynomial representation $\tau' = \psi([1 + X^3 + X^{12}])$. -/
theorem tauPrime_eq_evalGammas (n : ℕ) : tauPrime n = evalGammas n (1 + X ^ 3 + X ^ 12) := by
  rw [tauPrime_def, map_add, map_add, evalGammas_one, evalGammas_X_pow, evalGammas_X_pow]

/-- Polynomial identity $1 + X + X^3 + X(X^{11} + 1) = 1 + X^3 + X^{12}$ in $\mathbb{F}_2[X]$. -/
theorem example2_perturbation_identity :
    (1 + X + X ^ 3 + X * (X ^ 11 + 1) : (ZMod 2)[X]) = 1 + X ^ 3 + X ^ 12 := by
  apply sub_eq_zero.mp
  calc (1 + X + X ^ 3 + X * (X ^ 11 + 1) : (ZMod 2)[X]) - (1 + X ^ 3 + X ^ 12)
      = 2 * X := by ring
    _ = 0 := by rw [poly_two_eq_zero, zero_mul]

/-- $1 + X + X^3$ is irreducible over $\mathbb{F}_2$. -/
theorem irreducible_one_add_X_add_X_cube :
    Irreducible (1 + X + X ^ 3 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x ↦ ?_
  · rw [poly_1_X_X3_natDegree]
    decide
  · simp only [IsRoot, eval_add, eval_one, eval_pow, eval_X]
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

/-- The multiplicative order of $1 + X + X^3$ in $\mathbb{F}_2[X]$ is $7$. -/
theorem polyOrder_one_add_X_add_X_cube :
    polyOrder (1 + X + X ^ 3 : (ZMod 2)[X]) = 7 := by
  have hF0 : (1 + X + X ^ 3 : (ZMod 2)[X]).eval 0 = 1 := by simp
  have hdvd_sub := polyOrder_dvd_two_pow_sub_one_of_irreducible
    irreducible_one_add_X_add_X_cube hF0
  rw [poly_1_X_X3_natDegree] at hdvd_sub
  have h7 : 2 ^ 3 - 1 = 7 := by decide
  rw [h7] at hdvd_sub
  rcases Nat.dvd_prime (by decide : Nat.Prime 7) |>.mp hdvd_sub with h1 | h7'
  · exfalso
    have hdvd1 := polyOrder_dvd_X_pow_add_one hF0
    rw [h1, pow_one] at hdvd1
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd1 (fun h ↦ by
      have := congrArg (fun p : (ZMod 2)[X] ↦ p.eval 0) h
      simp at this)
    rw [poly_1_X_X3_natDegree] at hdeg
    have hX1 : (X + C 1 : (ZMod 2)[X]).natDegree = 1 := natDegree_X_add_C 1
    simp only [map_one] at hX1
    omega
  · exact h7'

/-- $\xi(\tau) = \{14\}$. -/
theorem xiMinSet_tau : xiMinSet tau = {14} := by
  have htau : tau = fun n ↦ evalGammas n ((1 + X + X ^ 3) ^ 1) := by
    ext n x i
    rw [pow_one, ← tau_eq_evalGammas]
  rw [htau, xiMinSet_evalGammas_of_irreducible_pow irreducible_one_add_X_add_X_cube
    (by simp) le_rfl, polyOrder_one_add_X_add_X_cube]

/-- For $n \ge 1$, $\tau$ is a permutation on $\mathbb{F}_2^n$ if and only if
$14 \nmid n$. -/
theorem bijective_tau_iff {n : ℕ} (hn : 0 < n) :
    Function.Bijective (tau n) ↔ ¬ (14 ∣ n) := by
  have hgen : IsGenSetForNonInv tau {14} := by
    have hclosed : ∀ d m, 0 < d → d ∣ m → d ∉ invSet tau → m ∉ invSet tau := by
      intro d m hd hdm hdnot ⟨hmpos, hmbij⟩
      refine hdnot ⟨hd, ?_⟩
      rw [tau_eq_evalGammas] at hmbij ⊢
      exact bijective_evalGammas_of_dvd hd hmpos hdm hmbij
    have hg := isGenSetForNonInv_xiMinSet_of_closed tau hclosed
    rwa [xiMinSet_tau] at hg
  have h := hgen.2 n hn
  simp only [mem_invSet_iff, hn, true_and, Set.mem_singleton_iff, exists_eq_left] at h
  tauto

/-- $\tau$ is a permutation on $\mathbb{F}_2^{2^s \cdot 11}$ for every $s \ge 0$
(in particular $n = 22$ and all $s \ge 1$). -/
theorem bijective_tau_two_pow_mul_11 (s : ℕ) :
    Function.Bijective (tau (2 ^ s * 11)) := by
  rw [bijective_tau_iff (by positivity)]
  intro hdvd
  have h7 : 7 ∣ 2 ^ s * 11 := dvd_trans (by decide : 7 ∣ 14) hdvd
  rcases (by decide : Nat.Prime 7).dvd_mul.mp h7 with h2 | h11
  · have h2' := (by decide : Nat.Prime 7).dvd_of_dvd_pow h2
    revert h2'; decide
  · revert h11; decide

/-- For any polynomial $G \in \mathbb{F}_2[X]$, the
perturbed map $\psi([1 + X + X^3 + G(X) X (X^{11} + 1)])$ is a permutation on
$\mathbb{F}_2^{2^s \cdot 11}$ for every $s \ge 0$ (and in particular every $s \ge 1$). -/
theorem bijective_tau_add_mul_two_pow_mul_11 (G : (ZMod 2)[X]) (s : ℕ) :
    Function.Bijective (evalGammas (2 ^ s * 11) (1 + X + X ^ 3 + G * X * (X ^ 11 + 1))) := by
  have htau22 := bijective_tau_two_pow_mul_11 1
  have hF0 : (1 + X + X ^ 3 : (ZMod 2)[X]).eval 0 = 1 := by simp
  rw [tau_eq_evalGammas, bijective_evalGammas_iff_gcd_odd le_rfl (by decide : Odd 11) hF0] at htau22
  have hcop_m : IsCoprime (1 + X + X ^ 3 : (ZMod 2)[X]) (X ^ 11 + 1) := by
    rw [add_comm (X ^ 11 : (ZMod 2)[X]) 1]
    exact (isCoprime_zmod2_poly_iff_gcd_eq_one _ _).mpr htau22
  have hcop : IsCoprime (1 + X + X ^ 3 : (ZMod 2)[X]) (X * (X ^ 11 + 1)) :=
    (isCoprime_X_of_eval_zero_eq_one hF0).mul_right hcop_m
  exact (bijective_add_mul_X_mul_X_pow_add_one (by decide : Odd 11) hcop s).2.2

/-- $\tau' = \gamma_0 + \gamma_6 + \gamma_{24}$ (the case $G = 1$) is a permutation on
$\mathbb{F}_2^{2^s \cdot 11}$ for every $s \ge 0$. -/
theorem bijective_tauPrime_two_pow_mul_11 (s : ℕ) :
    Function.Bijective (tauPrime (2 ^ s * 11)) := by
  rw [tauPrime_eq_evalGammas, ← example2_perturbation_identity, ← mul_one (X * (X ^ 11 + 1))]
  have h := bijective_tau_add_mul_two_pow_mul_11 1 s
  simpa [mul_assoc] using h

/-- For even $n \ge 6$, $\tau$ has algebraic degree $4$. -/
theorem vecAlgebraicDegree_tau_of_even {n : ℕ} (hn : Even n) (hn6 : 6 ≤ n) :
    vecAlgebraicDegree (tau n) = 4 := by
  have h := vecAlgebraicDegree_gamma_triple_of_even hn (by omega)
    (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 3) (by decide : (1 : ℕ) ≠ 3)
    (by omega) (by omega) (by omega)
  change vecAlgebraicDegree (gamma n 0 + gamma n 2 + gamma n 6) = 4
  rw [h]
  omega

/-- For all $n \ge 6$, $\tau$ has algebraic degree $4$. -/
theorem vecAlgebraicDegree_tau {n : ℕ} (hn6 : 6 ≤ n) :
    vecAlgebraicDegree (tau n) = 4 := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact vecAlgebraicDegree_tau_of_even heven hn6
  · obtain ⟨k, rfl⟩ := hodd
    have h := vecAlgebraicDegree_gamma_triple_of_odd ⟨k, rfl⟩
      (by decide : (0 : ℕ) ≠ 1) (by decide : (0 : ℕ) ≠ 3) (by decide : (1 : ℕ) ≠ 3)
      (by omega) (by omega) (by omega)
    change vecAlgebraicDegree (gamma (2 * k + 1) 0 + gamma (2 * k + 1) 2 +
      gamma (2 * k + 1) 6) = 4
    rw [h]
    omega

/-- For even $n \ge 22$, $\tau'$ has algebraic degree $\min(12, n / 2) + 1$. -/
theorem vecAlgebraicDegree_tauPrime_of_even {n : ℕ} (hn : Even n) (hn22 : 22 ≤ n) :
    vecAlgebraicDegree (tauPrime n) = min 12 (n / 2) + 1 := by
  have h := vecAlgebraicDegree_gamma_triple_of_even hn (by omega)
    (by decide : (0 : ℕ) ≠ 3) (by decide : (0 : ℕ) ≠ 12) (by decide : (3 : ℕ) ≠ 12)
    (by omega) (by omega) (by omega)
  change vecAlgebraicDegree (gamma n 0 + gamma n 6 + gamma n 24) = min 12 (n / 2) + 1
  rw [h]
  omega

/-- At $n = 2 \cdot 11 = 22$ ($s = 1$), $\tau'$ has algebraic degree $12$. -/
theorem vecAlgebraicDegree_tauPrime_22 :
    vecAlgebraicDegree (tauPrime (2 ^ 1 * 11)) = 12 := by
  rw [vecAlgebraicDegree_tauPrime_of_even ⟨11, by ring⟩ (by decide)]
  decide

/-- For $n = 2^s \cdot 11$ with $s \ge 2$, $\tau'$ has algebraic degree $13$. -/
theorem vecAlgebraicDegree_tauPrime_two_pow_mul_11 {s : ℕ} (hs : 2 ≤ s) :
    vecAlgebraicDegree (tauPrime (2 ^ s * 11)) = 13 := by
  have heven : Even (2 ^ s * 11) := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [pow_succ', mul_assoc]
    exact ⟨2 ^ k * 11, by ring⟩
  have h4 : 4 ≤ 2 ^ s := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
  rw [vecAlgebraicDegree_tauPrime_of_even heven (by omega)]
  have hdiv : 22 ≤ (2 ^ s * 11) / 2 := by omega
  omega

/-- For even $n \ge 22$, $\tau'$ differs from $\tau$. -/
theorem tauPrime_ne_tau_of_even {n : ℕ} (hn : Even n) (hn22 : 22 ≤ n) :
    tauPrime n ≠ tau n := by
  intro h
  have h1 := vecAlgebraicDegree_tau_of_even hn (by omega)
  have h2 := vecAlgebraicDegree_tauPrime_of_even hn hn22
  rw [h, h1] at h2
  omega

/-- For every $s \ge 1$, $\tau'$ differs from $\tau$ on
$\mathbb{F}_2^{2^s \cdot 11}$. -/
theorem tauPrime_ne_tau_two_pow_mul_11 {s : ℕ} (hs : 1 ≤ s) :
    tauPrime (2 ^ s * 11) ≠ tau (2 ^ s * 11) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have heven : Even (2 ^ (k + 1) * 11) := by
    rw [pow_succ', mul_assoc]
    exact ⟨2 ^ k * 11, by ring⟩
  have h2pow : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
  exact tauPrime_ne_tau_of_even heven (by omega)

/-- Intended-domain non-degenerate multi-element antichain witness for Theorem 3 and Remark 1:
for $F = (1 + X + X^2)(1 + X + X^3)$, $F(0) = 1$, $\{6, 14\}$ is a divisibility antichain of
even integers with odd halves, and $\xi(\psi([F])) = \{6, 14\}$. -/
theorem xiMinSet_antichain_witness_six_fourteen :
    let F : (ZMod 2)[X] := (1 + X + X ^ 2) * (1 + X + X ^ 3)
    F.eval 0 = 1 ∧
    IsDivAntichain ({6, 14} : Set ℕ) ∧
    xiMinSet (fun n ↦ evalGammas n F) = ({6, 14} : Set ℕ) := by
  intro F
  let g1 : (ZMod 2)[X] := 1 + X + X ^ 2
  let g2 : (ZMod 2)[X] := 1 + X + X ^ 3
  have hF0 : F.eval 0 = 1 := by simp [F]
  have hanti : IsDivAntichain ({6, 14} : Set ℕ) := fun a ha b hb hab ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | (revert hab; decide)
  have hFne : F ≠ 0 := fun h ↦ by have := congrArg (eval 0) h; simp [F] at this
  have eq_assoc : ∀ {a b : (ZMod 2)[X]}, Associated a b → a = b := by
    rintro a b ⟨v, rfl⟩
    obtain ⟨r, hr, hr_eq⟩ := Polynomial.isUnit_iff.mp v.isUnit
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simp at hr
    · rw [← hr_eq, map_one, mul_one]
  have hirr1 : Irreducible g1 := irreducible_one_add_X_add_X_sq
  have hirr2 : Irreducible g2 := irreducible_one_add_X_add_X_cube
  have hfac : (UniqueFactorizationMonoid.normalizedFactors F).toFinset = {g1, g2} := by
    ext g
    simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hgM
      have hgirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor g hgM
      rcases hgirr.prime.dvd_mul.mp
        (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hgM) with h1 | h2
      · exact Or.inl (eq_assoc (hgirr.associated_of_dvd hirr1 h1))
      · exact Or.inr (eq_assoc (hgirr.associated_of_dvd hirr2 h2))
    · rintro (rfl | rfl)
      · obtain ⟨u, huM, hu⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
          hFne hirr1 ⟨g2, rfl⟩
        rwa [← eq_assoc hu] at huM
      · obtain ⟨u, huM, hu⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
          hFne hirr2 ⟨g1, mul_comm g1 g2⟩
        rwa [← eq_assoc hu] at huM
  have himg : (((UniqueFactorizationMonoid.normalizedFactors F).toFinset.image
      fun g ↦ 2 * polyOrder g : Finset ℕ) : Set ℕ) = {6, 14} := by
    rw [hfac]
    simp [g1, g2, polyOrder_one_add_X_add_X_sq, polyOrder_one_add_X_add_X_cube]
  refine ⟨hF0, hanti, ?_⟩
  exact (xiMinSet_evalGammas_eq_of_antichain hF0 (by rw [himg]; exact hanti)).trans himg

end AdditivePerturbationsAndExample2

end Papers.arxiv_2509_24839
