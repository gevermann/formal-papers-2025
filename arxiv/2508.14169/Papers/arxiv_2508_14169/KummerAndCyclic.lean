module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Margolis, Taro Sakurai, "Where
   isomorphisms of group algebras fail to lift", arXiv:2508.14169,
   https://arxiv.org/abs/2508.14169v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Order.SupIndep
public import Papers.arxiv_2508_14169.Defs
public import Papers.arxiv_2508_14169.RelAugmentation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Kummer Valuations and Relative Augmentation Filtrations for Cyclic $2$-Groups

This module formalizes the $1$-indexed lower central series containment in dimension subgroups,
$p$-adic valuations of prime-power binomial coefficients, $2$-power binomial identities in group
algebras over commutative rings $S$ satisfying $4S = 0$, the exact $S$-module direct-sum
decomposition of every power $\Delta(SC_{2^n} : \mathfrak{n})^k$ for the presented cyclic group
$C_{2^n} = \langle u \mid u^{2^n} = 1 \rangle$, and the explicit filtration and successive
$(S/\mathfrak{n})$-module quotients for $C_4$, all proved under standard Lean axioms.

## Main declarations

* **Dimension subgroups & Kummer valuations**: `lowerCentral_le_dimSubgroup`,
  `single_sub_one_mem_augIdeal_pow_of_mem_lowerCentral`,
  `single_sub_one_mem_relAugIdeal_pow_of_mem_lowerCentral`, `padicValNat_choose_prime_pow`,
  `kummerBinomial_source_counterexample`, `kummerBinomial_source_disproof_of_three_le`.
* **Characteristic-$4$ $2$-power identities**: `two_mul_eq_neg_two_mul_of_four_eq_zero`,
  `add_pow_two_pow_of_four_eq_zero_ring`, `add_pow_two_pow_of_four_eq_zero`,
  `single_sub_one_pow_two_pow_of_four_eq_zero`, `single_sub_one_sq_of_sq_eq_one_of_four_eq_zero`.
* **Cyclic $2$-group relative augmentation powers & $C_4$ filtration**: `cyclicPowUAlg`,
  `cyclicPowBasis`, `cyclicPowUAlg_pow_two_pow`, `cyclicPowCoeffIdeal`, `cyclicPowSummand`,
  `iSupIndep_cyclicPowSummand`, `mem_relAugIdeal_pow_presentedCyclicPow_iff`,
  `relAugIdeal_pow_presentedCyclicPow_eq_sup`, `disjoint_relAugIdeal_pow_presentedCyclicPow_halves`,
  `example_c4_theta_three_disproof_without_two_mem`, `relAugIdeal_pow_presentedCyclic_zero`..`five`,
  `idealSubquot`, `relAugIdeal_stepQuot_presentedCyclic_zero_equiv`..`four_equiv`.

## Source correspondence

* `mod4.tex` (`arXiv:2508.14169v1`):
  * `\label{lem:DimensionSubgroupsAndGamma}` (lines 403–424): `lowerCentral_le_dimSubgroup`.
  * `\label{lem:KummerBinomial}` (lines 428–464): `padicValNat_choose_prime_pow`,
    `kummerBinomial_source_counterexample`, `kummerBinomial_source_disproof_of_three_le`.
  * `\label{lem:KummerMod4}` (lines 466–489): `add_pow_two_pow_of_four_eq_zero`,
    `single_sub_one_pow_two_pow_of_four_eq_zero`.
  * `\label{lem:cyclic}` (lines 491–570): `cyclicPowBasis`,
    `mem_relAugIdeal_pow_presentedCyclicPow_iff`, `relAugIdeal_pow_presentedCyclicPow_eq_sup`,
    `iSupIndep_cyclicPowSummand`, `disjoint_relAugIdeal_pow_presentedCyclicPow_halves`.
  * Example on $C_4$ (lines 573–603): `example_c4_theta_three_disproof_without_two_mem`,
    `relAugIdeal_pow_presentedCyclic_zero`..`five`,
    `relAugIdeal_stepQuot_presentedCyclic_zero_equiv`..`four_equiv`.

## Formalization Notes

1. In `\label{lem:KummerBinomial}` (`mod4.tex` lines 428–464), the displayed formula reads
   $\nu(\binom{p^n}{i}) = (p - 1)(n - \nu(i))$, omitting division by $p - 1$ when applying Kummer's
   digit-sum theorem. For every odd prime $p \ge 3$, $n \ge 1$, and $0 < i < p^n$ this fails
   (`kummerBinomial_source_counterexample`, `kummerBinomial_source_disproof_of_three_le`); the
   repaired identity is $\nu(\binom{p^n}{i}) = n - \nu(i)$ (`padicValNat_choose_prime_pow`), which
   coincides with the printed expression at $p = 2$.
2. In the $C_4$ example (`mod4.tex` lines 573–603), line 581 assumes $4S = 0$ without requiring
   $2 \in \mathfrak{n}$, whereas lines 589–590 and 599–600 simplify $\mathfrak{n} + 2S$ to
   $\mathfrak{n}$ in the $U^2$-summand of $\Theta^3$, the $U^3$-summand of $\Theta^4$, and the
   corresponding successive quotients. Without $2 \in \mathfrak{n}$ this fails for
   $S = \mathbb{Z}/4\mathbb{Z}$ and $\mathfrak{n} = 0$
   (`example_c4_theta_three_disproof_without_two_mem`), while under $2 \in \mathfrak{n}$ all
   displayed formulas hold verbatim.
-/

public section

namespace Papers.arxiv_2508_14169

/-! ### 1. Lower Central Series and Dimension Subgroups -/

section DimensionSubgroupsBridge

private lemma ideal_pow_mono_local {A : Type*} [Semiring A] {I J : Ideal A} (h : I ≤ J) :
    ∀ k : ℕ, I ^ k ≤ J ^ k
  | 0 => le_rfl
  | k + 1 => Submodule.mul_le.mpr fun _ ha _ hb ↦
      Submodule.mul_mem_mul (ideal_pow_mono_local h k ha) (h hb)

private lemma ideal_pow_antitone_local {A : Type*} [Semiring A] (I : Ideal A) :
    Antitone fun k : ℕ ↦ I ^ k :=
  antitone_nat_of_succ_le fun k ↦ by
    cases k with
    | zero => rw [Submodule.pow_zero, Ideal.one_eq_top]; exact le_top
    | succ m => rw [I.pow_succ' m.succ_ne_zero]; exact Submodule.smul_le_right

private lemma map_mem_pow_local {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    {I : Ideal A} {J : Ideal B} (hIJ : ∀ x ∈ I, φ x ∈ J) :
    ∀ (k : ℕ) {x : A}, x ∈ I ^ k → φ x ∈ J ^ k
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, _, hx => Submodule.mul_induction_on hx
      (fun a ha b hb ↦ by
        rw [map_mul, Submodule.pow_succ]
        exact Submodule.mul_mem_mul (map_mem_pow_local φ hIJ k ha) (hIJ b hb))
      (fun _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)

/-- For any commutative ring $S$, group $G$, and integer $n \ge 1$, the $n$-th term $\gamma_n(G)$
of the $1$-indexed lower central series is contained in the $n$-th dimension subgroup
$D_{n,S}(G)$. -/
theorem lowerCentral_le_dimSubgroup {S G : Type*} [CommRing S] [Group G] {n : ℕ} (hn : 1 ≤ n) :
    lowerCentral G n ≤ dimSubgroup n S G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [lowerCentral_succ]; simpa using lowerCentralSeries_le_dimSubgroup (S := S) (G := G) hn

/-- If $g \in \gamma_n(G)$ with $n \ge 1$, then $g - 1 \in \Delta(SG)^n$. -/
theorem single_sub_one_mem_augIdeal_pow_of_mem_lowerCentral {S G : Type*} [CommRing S] [Group G]
    {n : ℕ} (hn : 1 ≤ n) {g : G} (hg : g ∈ lowerCentral G n) :
    MonoidAlgebra.single g (1 : S) - 1 ∈ augIdeal S G ^ n :=
  mem_dimSubgroup_iff.mp (lowerCentral_le_dimSubgroup (S := S) hn hg)

/-- If $g \in \gamma_n(G)$ with $n \ge 1$, then $g - 1 \in \Delta(SG : \mathfrak{n})^n$ for every
ideal $\mathfrak{n} \subseteq S$. -/
theorem single_sub_one_mem_relAugIdeal_pow_of_mem_lowerCentral {S G : Type*} [CommRing S] [Group G]
    (𝔫 : Ideal S) {n : ℕ} (hn : 1 ≤ n) {g : G} (hg : g ∈ lowerCentral G n) :
    MonoidAlgebra.single g (1 : S) - 1 ∈ relAugIdeal G 𝔫 ^ n :=
  ideal_pow_mono_local (augIdeal_le_relAugIdeal G 𝔫) n
    (single_sub_one_mem_augIdeal_pow_of_mem_lowerCentral hn hg)

end DimensionSubgroupsBridge

/-! ### 2. $p$-adic Valuation of Prime-Power Binomial Coefficients -/

section KummerBinomial

/-- Exact $p$-adic valuation of $\binom{p^n}{i}$ for prime $p$, $n > 0$, and $0 < i < p^n$:
$\nu_p(\binom{p^n}{i}) = n - \nu_p(i)$. -/
theorem padicValNat_choose_prime_pow {p n i : ℕ} (hp : p.Prime) (hn : 0 < n) (hi_pos : 0 < i)
    (hi_lt : i < p ^ n) : padicValNat p ((p ^ n).choose i) = n - padicValNat p i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_eq_factorization hp,
    Nat.multiplicity_eq_factorization hp]
  exact Nat.factorization_choose_prime_pow hp hi_lt.le hi_pos.ne'

/-- Concrete counterexample $(p, n, i) = (3, 1, 1)$ showing that $\nu_p(\binom{p^n}{i})$ is not
equal to $(p - 1)(n - \nu_p(i))$ for odd primes $p$. -/
theorem kummerBinomial_source_counterexample :
    Nat.Prime 3 ∧ 0 < 1 ∧ 0 < 1 ∧ 1 < 3 ^ 1 ∧
      padicValNat 3 ((3 ^ 1).choose 1) ≠ (3 - 1) * (1 - padicValNat 3 1) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hval := padicValNat_choose_prime_pow (p := 3) (n := 1) (i := 1)
    (by decide) (by decide) (by decide) (by decide)
  have h1 : padicValNat 3 1 = 0 := by simp [Nat.padicValNat_def]
  omega

/-- For every prime $p \ge 3$, $n > 0$, and $0 < i < p^n$, the $p$-adic valuation
$\nu_p(\binom{p^n}{i})$ strictly disagrees with $(p - 1)(n - \nu_p(i))$. -/
theorem kummerBinomial_source_disproof_of_three_le {p n i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn : 0 < n) (hi_pos : 0 < i) (hi_lt : i < p ^ n) :
    padicValNat p ((p ^ n).choose i) ≠ (p - 1) * (n - padicValNat p i) := by
  rw [padicValNat_choose_prime_pow hp hn hi_pos hi_lt]
  have hdvd : p ^ padicValNat p i ∣ i := by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p i
  have hval_lt : padicValNat p i < n :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt (Nat.le_of_dvd hi_pos hdvd) hi_lt)
  have := Nat.sub_pos_of_lt hval_lt
  have := Nat.mul_le_mul_right (n - padicValNat p i) (by omega : 2 ≤ p - 1)
  omega

end KummerBinomial

/-! ### 3. Characteristic-$4$ $2$-Power Binomial Identities -/

section KummerMod4

/-- For a commutative ring $S$, the annihilator condition $4s = 0$ for all $s \in S$ is equivalent
to $(4 : S) = 0$. -/
theorem forall_four_nsmul_eq_zero_iff {S : Type*} [CommRing S] :
    (∀ s : S, 4 • s = 0) ↔ (4 : S) = 0 :=
  ⟨fun h ↦ by simpa using h 1, fun h4 s ↦ by rw [nsmul_eq_mul, Nat.cast_ofNat, h4, zero_mul]⟩

/-- In any ring $R$ with $(4 : R) = 0$, doubling coincides with negated doubling: $2x = -(2x)$. -/
theorem two_mul_eq_neg_two_mul_of_four_eq_zero {R : Type*} [Ring R] (h4 : (4 : R) = 0) (x : R) :
    2 * x = -(2 * x) :=
  eq_neg_of_add_eq_zero_left <| by
    calc 2 * x + 2 * x = (2 + 2 : R) * x := (add_mul (2 : R) 2 x).symm
      _ = (4 : R) * x := by norm_num
      _ = 0 := by rw [h4, zero_mul]

/-- Over a commutative ring $S$ with $(4 : S) = 0$, $2 \cdot x = -(2 \cdot x)$ in any $S$-algebra
$A$. -/
theorem two_mul_eq_neg_two_mul_algebra_of_four_eq_zero {S A : Type*} [CommRing S] [Ring A]
    [Algebra S A] (h4 : (4 : S) = 0) (x : A) : 2 * x = -(2 * x) :=
  two_mul_eq_neg_two_mul_of_four_eq_zero
    (by simpa only [map_ofNat, map_zero] using congrArg (algebraMap S A) h4) x

private lemma four_dvd_choose_two_pow {n i : ℕ} (hn : 1 ≤ n) (hi_pos : 0 < i)
    (hi_lt : i < 2 ^ n) (hi_mid : i ≠ 2 ^ (n - 1)) : 4 ∣ (2 ^ n).choose i := by
  have hval := padicValNat_choose_prime_pow Nat.prime_two hn hi_pos hi_lt
  have hdvd_choose : 2 ^ padicValNat 2 ((2 ^ n).choose i) ∣ (2 ^ n).choose i := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 ((2 ^ n).choose i)
  suffices h2 : 2 ≤ padicValNat 2 ((2 ^ n).choose i) from
    dvd_trans (by simpa using Nat.pow_dvd_pow 2 h2) hdvd_choose
  rw [hval]; by_contra hlt; push Not at hlt
  have hdvd_i : 2 ^ padicValNat 2 i ∣ i := by
    rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 i
  have hpow_lt : 2 ^ padicValNat 2 i < 2 ^ n := lt_of_le_of_lt (Nat.le_of_dvd hi_pos hdvd_i) hi_lt
  have hvi_lt : padicValNat 2 i < n := (Nat.pow_lt_pow_iff_right (by decide)).mp hpow_lt
  have hvi_eq : padicValNat 2 i = n - 1 := by omega
  rw [hvi_eq] at hdvd_i; obtain ⟨q, rfl⟩ := hdvd_i
  have h2n : 2 ^ n = 2 ^ (n - 1) * 2 := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  have hq_pos : 0 < q := Nat.pos_of_mul_pos_left hi_pos
  have hq_lt : q < 2 := by
    rw [h2n] at hi_lt; exact (Nat.mul_lt_mul_left (pow_pos (by decide) (n - 1))).mp hi_lt
  have hq1 : q = 1 := by omega
  exact hi_mid (by simp [hq1])

private lemma choose_two_pow_mid_mod_four {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ n).choose (2 ^ (n - 1)) % 4 = 2 := by
  have hmid_lt : 2 ^ (n - 1) < 2 ^ n := (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
  have hmid_pos : 0 < 2 ^ (n - 1) := pow_pos (by decide) (n - 1)
  have hval := padicValNat_choose_prime_pow Nat.prime_two hn hmid_pos hmid_lt
  have hvi : padicValNat 2 (2 ^ (n - 1)) = n - 1 := by
    rw [Nat.padicValNat_def]; exact multiplicity_base_pow (by decide) (n - 1)
  have hvc : padicValNat 2 ((2 ^ n).choose (2 ^ (n - 1))) = 1 := by rw [hval, hvi]; omega
  have hc_pos : 0 < (2 ^ n).choose (2 ^ (n - 1)) := Nat.choose_pos hmid_lt.le
  have h2_dvd : 2 ∣ (2 ^ n).choose (2 ^ (n - 1)) := by
    have hd := pow_multiplicity_dvd 2 ((2 ^ n).choose (2 ^ (n - 1)))
    rwa [← Nat.padicValNat_def, hvc, pow_one] at hd
  have h4_ndvd : ¬ (4 ∣ (2 ^ n).choose (2 ^ (n - 1))) := fun h4d ↦ by
    have hle := (Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := 2)
      (by decide) hc_pos.ne').mp (by simpa using h4d)
    rw [← Nat.padicValNat_def, hvc] at hle; omega
  obtain ⟨k, hk⟩ := h2_dvd; omega

/-- General ring form of the characteristic-$4$ $2$-power binomial formula: if $(4 : R) = 0$,
$x, y \in R$ commute, and $n \ge 1$, then
$(x + y)^{2^n} = x^{2^n} + y^{2^n} + 2 x^{2^{n - 1}} y^{2^{n - 1}}$. -/
theorem add_pow_two_pow_of_four_eq_zero_ring {R : Type*} [Ring R] (h4 : (4 : R) = 0) {x y : R}
    (hcomm : Commute x y) {n : ℕ} (hn : 1 ≤ n) :
    (x + y) ^ (2 ^ n) =
      x ^ (2 ^ n) + y ^ (2 ^ n) + 2 * (x ^ (2 ^ (n - 1)) * y ^ (2 ^ (n - 1))) := by
  rw [hcomm.add_pow, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
  have hrange : Finset.range (2 ^ n) = insert 0 (Finset.Ioo 0 (2 ^ n)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    have := pow_pos (by decide : 0 < 2) n; omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  have hmid_pos : 0 < 2 ^ (n - 1) := pow_pos (by decide) (n - 1)
  have hmid_mem : 2 ^ (n - 1) ∈ Finset.Ioo 0 (2 ^ n) :=
    Finset.mem_Ioo.mpr ⟨hmid_pos, (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)⟩
  rw [← Finset.insert_erase hmid_mem, Finset.sum_insert (Finset.notMem_erase _ _)]
  have herase_zero : ∑ i ∈ (Finset.Ioo 0 (2 ^ n)).erase (2 ^ (n - 1)),
      x ^ i * y ^ (2 ^ n - i) * ((2 ^ n).choose i : R) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi_ne : i ≠ 2 ^ (n - 1) := (Finset.mem_erase.mp hi).1
      have hi_ioo := Finset.mem_Ioo.mp (Finset.mem_erase.mp hi).2
      obtain ⟨q, hq⟩ := four_dvd_choose_two_pow hn hi_ioo.1 hi_ioo.2 hi_ne
      rw [hq, Nat.cast_mul, Nat.cast_ofNat, h4, zero_mul, mul_zero]
  rw [herase_zero, add_zero]
  have hsub_mid : 2 ^ n - 2 ^ (n - 1) = 2 ^ (n - 1) := Nat.sub_eq_of_eq_add (by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_two])
  have hchoose_cast : (((2 ^ n).choose (2 ^ (n - 1)) : ℕ) : R) = 2 := by
    have hdiv := (Nat.mod_add_div ((2 ^ n).choose (2 ^ (n - 1))) 4).symm
    rw [choose_two_pow_mid_mod_four hn] at hdiv
    calc (((2 ^ n).choose (2 ^ (n - 1)) : ℕ) : R)
        = ((2 + 4 * ((2 ^ n).choose (2 ^ (n - 1)) / 4) : ℕ) : R) := by rw [← hdiv]
      _ = 2 + (4 : R) * (((2 ^ n).choose (2 ^ (n - 1)) / 4 : ℕ) : R) := by push_cast; rfl
      _ = 2 := by rw [h4, zero_mul, add_zero]
  have hcomm_mid : x ^ (2 ^ (n - 1)) * y ^ (2 ^ (n - 1)) * (2 : R) =
      2 * (x ^ (2 ^ (n - 1)) * y ^ (2 ^ (n - 1))) := by rw [mul_two, two_mul]
  rw [hsub_mid, hchoose_cast, hcomm_mid]; abel

/-- If $S$ is a commutative ring with $(4 : S) = 0$, $G$ is a group, $A, B \in SG$ commute, and
$n \ge 1$, then $(A + B)^{2^n} = A^{2^n} + B^{2^n} + 2 A^{2^{n - 1}} B^{2^{n - 1}}$. -/
theorem add_pow_two_pow_of_four_eq_zero {S G : Type*} [CommRing S] [Group G] (h4 : (4 : S) = 0)
    {A B : MonoidAlgebra S G} (hcomm : Commute A B) {n : ℕ} (hn : 1 ≤ n) :
    (A + B) ^ (2 ^ n) =
      A ^ (2 ^ n) + B ^ (2 ^ n) + 2 * (A ^ (2 ^ (n - 1)) * B ^ (2 ^ (n - 1))) := by
  have h4SG : (4 : MonoidAlgebra S G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap S (MonoidAlgebra S G)) h4
  exact add_pow_two_pow_of_four_eq_zero_ring h4SG hcomm hn

/-- For any commutative ring $S$ with $(4 : S) = 0$, group $G$, element $g \in G$, and integer
$n \ge 1$, we have $(g - 1)^{2^n} = (g^{2^n} - 1) + 2(g^{2^{n - 1}} - 1)$ in $SG$. -/
theorem single_sub_one_pow_two_pow_of_four_eq_zero {S G : Type*} [CommRing S] [Group G]
    (h4 : (4 : S) = 0) (g : G) {n : ℕ} (hn : 1 ≤ n) :
    (MonoidAlgebra.single g (1 : S) - 1) ^ (2 ^ n) =
      (MonoidAlgebra.single (g ^ (2 ^ n)) (1 : S) - 1) +
        2 * (MonoidAlgebra.single (g ^ (2 ^ (n - 1))) (1 : S) - 1) := by
  have h4SG : (4 : MonoidAlgebra S G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap S (MonoidAlgebra S G)) h4
  have hcomm : Commute (MonoidAlgebra.single g (1 : S)) (-1 : MonoidAlgebra S G) :=
    (Commute.one_right _).neg_right
  rw [sub_eq_add_neg (MonoidAlgebra.single g (1 : S)) 1,
    add_pow_two_pow_of_four_eq_zero h4 hcomm hn]
  have hsingle_pow : ∀ k : ℕ,
      (MonoidAlgebra.single g (1 : S)) ^ k = MonoidAlgebra.single (g ^ k) (1 : S) := fun k ↦ by
    rw [MonoidAlgebra.single_pow, one_pow]
  have h2n_even : (-1 : MonoidAlgebra S G) ^ (2 ^ n) = 1 :=
    ((Nat.even_pow' (Nat.one_le_iff_ne_zero.mp hn)).mpr even_two).neg_one_pow
  rw [hsingle_pow, hsingle_pow, h2n_even]
  have h4_1 : -(2 : MonoidAlgebra S G) = 2 := by
    simpa using (two_mul_eq_neg_two_mul_of_four_eq_zero h4SG 1).symm
  have hident : ∀ x y : MonoidAlgebra S G, x + 1 + 2 * y = (x - 1) + 2 * (y - 1) := fun x y ↦ by
    rw [mul_sub, mul_one]
    have h1 : (1 : MonoidAlgebra S G) = -1 + 2 := by
      calc (1 : MonoidAlgebra S G) = -1 + (1 + 1) := by abel
        _ = -1 + 2 := by rw [one_add_one_eq_two]
    calc x + 1 + 2 * y = (x - 1) + 2 * y + 2 := by rw [sub_eq_add_neg]; nth_rw 1 [h1]; abel
      _ = (x - 1) + (2 * y - 2) := by rw [sub_eq_add_neg (2 * y) 2, h4_1, add_assoc]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.sub_self, pow_zero, pow_one, mul_neg, mul_one]
    rw [(two_mul_eq_neg_two_mul_of_four_eq_zero h4SG _).symm]
    exact hident (MonoidAlgebra.single (g ^ 2) (1 : S)) (MonoidAlgebra.single g (1 : S))
  · rw [((Nat.even_pow' (by omega)).mpr even_two).neg_one_pow, mul_one]
    exact hident _ _

/-- If $(4 : S) = 0$ and $g^2 = 1$ in $G$, then $(g - 1)^2 = 2(g - 1)$ in $SG$. -/
theorem single_sub_one_sq_of_sq_eq_one_of_four_eq_zero {S G : Type*} [CommRing S] [Group G]
    (h4 : (4 : S) = 0) {g : G} (hg : g ^ 2 = 1) :
    (MonoidAlgebra.single g (1 : S) - 1) ^ 2 = 2 * (MonoidAlgebra.single g (1 : S) - 1) := by
  simpa [hg, MonoidAlgebra.one_def] using
    single_sub_one_pow_two_pow_of_four_eq_zero h4 g (n := 1) le_rfl

end KummerMod4

/-! ### 4. Basis and Relative Augmentation Powers for $C_{2^n}$ -/

section CyclicPow

/-- The augmentation generator $U = u - 1 \in S[C_{2^n}]$ for the presented cyclic group
$C_{2^n} = \langle u \mid u^{2^n} = 1 \rangle$. -/
noncomputable def cyclicPowUAlg (S : Type*) [CommRing S] (n : ℕ) :
    MonoidAlgebra S (PresentedCyclicPow n) :=
  MonoidAlgebra.single (cyclicPowU n) 1 - 1

/-- Definitional unfolding of `cyclicPowUAlg`. -/
theorem cyclicPowUAlg_def (S : Type*) [CommRing S] (n : ℕ) :
    cyclicPowUAlg S n = MonoidAlgebra.single (cyclicPowU n) 1 - 1 := by rfl

/-- `cyclicPowUAlg S n` belongs to the augmentation ideal $\Delta(SC_{2^n})$. -/
theorem cyclicPowUAlg_mem_augIdeal (S : Type*) [CommRing S] (n : ℕ) :
    cyclicPowUAlg S n ∈ augIdeal S (PresentedCyclicPow n) :=
  single_sub_one_mem_augIdeal (cyclicPowU n)

/-- `cyclicPowUAlg S n` belongs to $\Delta(SC_{2^n} : \mathfrak{n})$ for every ideal
$\mathfrak{n} \subseteq S$. -/
theorem cyclicPowUAlg_mem_relAugIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n : ℕ) :
    cyclicPowUAlg S n ∈ relAugIdeal (PresentedCyclicPow n) 𝔫 :=
  augIdeal_le_relAugIdeal (PresentedCyclicPow n) 𝔫 (cyclicPowUAlg_mem_augIdeal S n)

/-- Explicit bijection `Fin (2 ^ n) ≃ PresentedCyclicPow n` sending $j \mapsto u^j$. -/
def finEquivPresentedCyclicPow (n : ℕ) : Fin (2 ^ n) ≃ PresentedCyclicPow n where
  toFun j := cyclicPowU n ^ (j : ℕ)
  invFun g :=
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    ⟨(presentedCyclicPowEquiv n g).toAdd.val, ZMod.val_lt _⟩
  left_inv j := by
    have : NeZero (2 ^ n) := ⟨pow_ne_zero n (by decide)⟩
    ext; simp only [map_pow, presentedCyclicPowEquiv_cyclicPowU, ← ofAdd_nsmul, toAdd_ofAdd,
      nsmul_eq_mul, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  right_inv g := (presentedCyclicPowEquiv n).left_inv g

private lemma cyclicPowU_pow_inj {n : ℕ} {i j : Fin (2 ^ n)}
    (h : cyclicPowU n ^ (i : ℕ) = cyclicPowU n ^ (j : ℕ)) : i = j :=
  (finEquivPresentedCyclicPow n).injective h

private lemma coeff_finset_sum {S G ι : Type*} [CommRing S] (s : Finset ι)
    (f : ι → MonoidAlgebra S G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma coeff_smul_eq {S G : Type*} [CommRing S] (c : S)
    (x : MonoidAlgebra S G) (g : G) : (c • x).coeff g = c * x.coeff g := rfl

private lemma cyclicPowUAlg_pow_eq_sum (S : Type*) [CommRing S] (n m : ℕ) :
    cyclicPowUAlg S n ^ m =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : S) ^ (m - r) * (m.choose r : S)) •
          MonoidAlgebra.single (cyclicPowU n ^ r) (1 : S) := by
  rw [cyclicPowUAlg_def, sub_eq_add_neg,
    ((Commute.one_right (MonoidAlgebra.single (cyclicPowU n) (1 : S))).neg_right).add_pow]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (MonoidAlgebra.single (cyclicPowU n) (1 : S)) ^ r =
      MonoidAlgebra.single (cyclicPowU n ^ r) (1 : S) := by rw [MonoidAlgebra.single_pow, one_pow]
  have h2 : (-1 : MonoidAlgebra S (PresentedCyclicPow n)) ^ (m - r) =
      MonoidAlgebra.single 1 ((-1 : S) ^ (m - r)) := by
    change (-MonoidAlgebra.single (1 : PresentedCyclicPow n) (1 : S)) ^ (m - r) = _
    rw [(MonoidAlgebra.single_neg 1 (1 : S)).symm, MonoidAlgebra.single_pow, one_pow]
  rw [h1, h2, MonoidAlgebra.single_mul_single, mul_one, one_mul, Algebra.smul_def]
  have hcast : ((m.choose r : ℕ) : MonoidAlgebra S (PresentedCyclicPow n)) =
      MonoidAlgebra.single 1 (m.choose r : S) := rfl
  change MonoidAlgebra.single (cyclicPowU n ^ r) ((-1 : S) ^ (m - r)) *
      ((m.choose r : ℕ) : MonoidAlgebra S (PresentedCyclicPow n)) =
    MonoidAlgebra.single 1 ((-1 : S) ^ (m - r) * (m.choose r : S)) *
      MonoidAlgebra.single (cyclicPowU n ^ r) 1
  rw [hcast, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, one_mul,
    mul_one]

private lemma coeff_cyclicPowUAlg_pow_of_lt (S : Type*) [CommRing S] {n m k : ℕ}
    (hmk : m < k) (hk : k < 2 ^ n) :
    (cyclicPowUAlg S n ^ m).coeff (cyclicPowU n ^ k) = 0 := by
  classical
  rw [cyclicPowUAlg_pow_eq_sum, coeff_finset_sum]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_range] at hr
  have hne : cyclicPowU n ^ r ≠ cyclicPowU n ^ k := fun heq ↦ by
    have : r = k := congrArg Fin.val (cyclicPowU_pow_inj (i := ⟨r, by omega⟩) (j := ⟨k, hk⟩) heq)
    omega
  rw [coeff_smul_eq, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact False.elim (hne h)
  · exact mul_zero _

private lemma coeff_cyclicPowUAlg_pow_self (S : Type*) [CommRing S] {n m : ℕ} (hm : m < 2 ^ n) :
    (cyclicPowUAlg S n ^ m).coeff (cyclicPowU n ^ m) = 1 := by
  classical
  rw [cyclicPowUAlg_pow_eq_sum, Finset.sum_range_succ, MonoidAlgebra.coeff_add,
    Finsupp.add_apply, coeff_finset_sum]
  have hlow : ∑ r ∈ Finset.range m,
      (((-1 : S) ^ (m - r) * (m.choose r : S)) •
        MonoidAlgebra.single (cyclicPowU n ^ r) (1 : S)).coeff (cyclicPowU n ^ m) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr
      have hne : cyclicPowU n ^ r ≠ cyclicPowU n ^ m := fun heq ↦ by
        have : r = m := congrArg Fin.val
          (cyclicPowU_pow_inj (i := ⟨r, by omega⟩) (j := ⟨m, hm⟩) heq)
        omega
      rw [coeff_smul_eq, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · exact False.elim (hne h)
      · exact mul_zero _
  rw [hlow, zero_add, coeff_smul_eq, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]; simp

/-- The $S$-basis $(1, U, U^2, \dots, U^{2^n - 1})$ of $S[C_{2^n}]$ where
$U = u - 1 \in S[C_{2^n}]$. -/
noncomputable def cyclicPowBasis (S : Type*) [CommRing S] (n : ℕ) :
    Module.Basis (Fin (2 ^ n)) S (MonoidAlgebra S (PresentedCyclicPow n)) :=
  Module.Basis.mk
    (v := fun i : Fin (2 ^ n) ↦ cyclicPowUAlg S n ^ (i : ℕ))
    (by
      rw [Fintype.linearIndependent_iff]; intro c hc
      suffices hall : ∀ d : ℕ, ∀ m : ℕ, (hm : m < 2 ^ n) → 2 ^ n - 1 - m = d → c ⟨m, hm⟩ = 0 from
        fun i ↦ hall (2 ^ n - 1 - i) i i.isLt rfl
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro m hm hd
        have hcoeff := congrArg (fun z : MonoidAlgebra S (PresentedCyclicPow n) ↦
          z.coeff (cyclicPowU n ^ m)) hc
        have hzero : (0 : MonoidAlgebra S (PresentedCyclicPow n)).coeff (cyclicPowU n ^ m) = 0 :=
          rfl
        rw [coeff_finset_sum, hzero, Finset.sum_eq_single ⟨m, hm⟩] at hcoeff
        · rwa [coeff_smul_eq, coeff_cyclicPowUAlg_pow_self S hm, mul_one] at hcoeff
        · intro i _ hne; rw [coeff_smul_eq]
          rcases lt_or_gt_of_ne (fun he : (i : ℕ) = m ↦ hne (Fin.ext he)) with hlt | hgt
          · rw [coeff_cyclicPowUAlg_pow_of_lt S hlt hm, mul_zero]
          · rw [ih (2 ^ n - 1 - i) (by omega) i i.isLt rfl, zero_mul]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _)))
    (by
      intro x _; rw [← MonoidAlgebra.sum_coeff_single x]
      refine sum_mem fun g _ ↦ ?_
      obtain ⟨j, hj⟩ := (finEquivPresentedCyclicPow n).surjective g; rw [← hj]
      have hsmul : MonoidAlgebra.single (finEquivPresentedCyclicPow n j)
          (x.coeff (finEquivPresentedCyclicPow n j)) =
          x.coeff (finEquivPresentedCyclicPow n j) •
            MonoidAlgebra.single (cyclicPowU n ^ (j : ℕ)) (1 : S) := by
        change MonoidAlgebra.single (cyclicPowU n ^ (j : ℕ)) _ = _
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsmul]; refine Submodule.smul_mem _ _ ?_
      suffices hspan : ∀ m : ℕ, m < 2 ^ n → MonoidAlgebra.single (cyclicPowU n ^ m) (1 : S) ∈
          Submodule.span S (Set.range fun i : Fin (2 ^ n) ↦ cyclicPowUAlg S n ^ (i : ℕ)) from
        hspan j j.isLt
      intro m; induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        have hmem_pow : cyclicPowUAlg S n ^ m ∈
            Submodule.span S (Set.range fun i : Fin (2 ^ n) ↦ cyclicPowUAlg S n ^ (i : ℕ)) :=
          Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
        have hexp := cyclicPowUAlg_pow_eq_sum S n m
        rw [Finset.sum_range_succ] at hexp
        simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
          one_smul] at hexp
        have hlow_mem : ∑ r ∈ Finset.range m,
            ((-1 : S) ^ (m - r) * (m.choose r : S)) •
              MonoidAlgebra.single (cyclicPowU n ^ r) (1 : S) ∈
            Submodule.span S (Set.range fun i : Fin (2 ^ n) ↦ cyclicPowUAlg S n ^ (i : ℕ)) :=
          sum_mem fun r hr ↦ Submodule.smul_mem _ _
            (ih r (Finset.mem_range.mp hr) ((Finset.mem_range.mp hr).trans hm))
        have hsub : MonoidAlgebra.single (cyclicPowU n ^ m) (1 : S) = cyclicPowUAlg S n ^ m -
            ∑ r ∈ Finset.range m, ((-1 : S) ^ (m - r) * (m.choose r : S)) •
              MonoidAlgebra.single (cyclicPowU n ^ r) (1 : S) := by rw [hexp]; abel
        rw [hsub]; exact sub_mem hmem_pow hlow_mem)

@[simp, grind =]
theorem cyclicPowBasis_apply (S : Type*) [CommRing S] (n : ℕ) (i : Fin (2 ^ n)) :
    cyclicPowBasis S n i = cyclicPowUAlg S n ^ (i : ℕ) := by
  simp [cyclicPowBasis]

@[simp, grind =]
theorem cyclicPowBasis_repr_pow (S : Type*) [CommRing S] (n : ℕ) (i j : Fin (2 ^ n)) :
    (cyclicPowBasis S n).repr (cyclicPowUAlg S n ^ (i : ℕ)) j = if i = j then 1 else 0 := by
  rw [← cyclicPowBasis_apply S n i, Module.Basis.repr_self, Finsupp.single_apply]

/-- Key $2$-power relation $U^{2^n} = 2 U^{2^{n - 1}}$ in $S[C_{2^n}]$ when $(4 : S) = 0$ and
$n \ge 1$. -/
theorem cyclicPowUAlg_pow_two_pow {S : Type*} [CommRing S] (h4 : (4 : S) = 0) {n : ℕ}
    (hn : 1 ≤ n) : cyclicPowUAlg S n ^ (2 ^ n) = 2 * cyclicPowUAlg S n ^ (2 ^ (n - 1)) := by
  have h4SG : (4 : MonoidAlgebra S (PresentedCyclicPow n)) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap S (MonoidAlgebra S (PresentedCyclicPow n))) h4
  rw [cyclicPowUAlg_def, single_sub_one_pow_two_pow_of_four_eq_zero h4 (cyclicPowU n) hn,
    cyclicPowU_pow, ← MonoidAlgebra.one_def, sub_self, zero_add]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [single_sub_one_pow_two_pow_of_four_eq_zero h4 (cyclicPowU n) (n := n - 1) (by omega),
      mul_add, ← mul_assoc]
    have h22 : (2 : MonoidAlgebra S (PresentedCyclicPow n)) * 2 = 0 := by
      calc (2 : MonoidAlgebra S (PresentedCyclicPow n)) * 2 = 4 := by norm_num
        _ = 0 := h4SG
    rw [h22, zero_mul, add_zero]

/-- Coordinates of any element $x \in S[C_{2^n}]$ at index $0$ in `cyclicPowBasis` equal the
augmentation $\varepsilon(x)$. -/
theorem cyclicPowBasis_repr_zero_eq_augmentation {S : Type*} [CommRing S] (n : ℕ)
    (x : MonoidAlgebra S (PresentedCyclicPow n)) :
    (cyclicPowBasis S n).repr x ⟨0, pow_pos (by decide) n⟩ =
      MonoidAlgebra.augmentation S (PresentedCyclicPow n) x := by
  conv_rhs => rw [← (cyclicPowBasis S n).sum_repr x]
  rw [map_sum, Finset.sum_eq_single ⟨0, pow_pos (by decide) n⟩]
  · rw [cyclicPowBasis_apply, pow_zero, Algebra.smul_def, map_mul, map_one, mul_one]
    change _ = MonoidAlgebra.augmentation S (PresentedCyclicPow n)
      (MonoidAlgebra.single 1 _)
    rw [MonoidAlgebra.augmentation_single, Algebra.algebraMap_self, RingHom.id_apply]
  · intro i _ hne
    have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    rw [cyclicPowBasis_apply, Algebra.smul_def, map_mul, map_pow,
      mem_augIdeal_iff.mp (cyclicPowUAlg_mem_augIdeal S n), zero_pow hi_pos.ne', mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Coefficient ideal of $U^i$ in $\Delta(SC_{2^n} : \mathfrak{n})^k$ for $0 \le i < 2^n$:
$\mathfrak{n}^{k - i}$ for $i < 2^{n - 1}$, and
$\mathfrak{n}^{k - i} + 2\mathfrak{n}^{k - i - 2^{n - 1}}$ for $2^{n - 1} \le i < 2^n$. -/
def cyclicPowCoeffIdeal {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k i : ℕ) : Ideal S :=
  if i < 2 ^ (n - 1) then idealZPow 𝔫 ((k : ℤ) - (i : ℤ))
  else idealZPow 𝔫 ((k : ℤ) - (i : ℤ)) ⊔
    Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ))

/-- Definitional unfolding of `cyclicPowCoeffIdeal`. -/
theorem cyclicPowCoeffIdeal_def {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k i : ℕ) :
    cyclicPowCoeffIdeal 𝔫 n k i =
      if i < 2 ^ (n - 1) then idealZPow 𝔫 ((k : ℤ) - (i : ℤ))
      else idealZPow 𝔫 ((k : ℤ) - (i : ℤ)) ⊔
        Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ)) := by rfl

@[simp, grind =]
theorem cyclicPowCoeffIdeal_of_lt {S : Type*} [CommRing S] (𝔫 : Ideal S) {n k i : ℕ}
    (hi : i < 2 ^ (n - 1)) :
    cyclicPowCoeffIdeal 𝔫 n k i = idealZPow 𝔫 ((k : ℤ) - (i : ℤ)) := by
  rw [cyclicPowCoeffIdeal_def]; split_ifs; rfl

@[simp, grind =]
theorem cyclicPowCoeffIdeal_of_le {S : Type*} [CommRing S] (𝔫 : Ideal S) {n k i : ℕ}
    (hi : 2 ^ (n - 1) ≤ i) :
    cyclicPowCoeffIdeal 𝔫 n k i =
      idealZPow 𝔫 ((k : ℤ) - (i : ℤ)) ⊔
        Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ)) := by
  rw [cyclicPowCoeffIdeal_def]; split_ifs with hlt
  · omega
  · rfl

@[simp]
theorem cyclicPowCoeffIdeal_zero {S : Type*} [CommRing S] (𝔫 : Ideal S) (n i : ℕ) :
    cyclicPowCoeffIdeal 𝔫 n 0 i = ⊤ := by
  rw [cyclicPowCoeffIdeal_def]
  have hle : ((0 : ℕ) : ℤ) - (i : ℤ) ≤ 0 := by omega
  split_ifs
  · exact idealZPow_of_nonpos 𝔫 hle
  · rw [idealZPow_of_nonpos 𝔫 hle, top_sup_eq]

/-- Antitonicity of `cyclicPowCoeffIdeal` in the filtration degree $k$. -/
theorem cyclicPowCoeffIdeal_antitone {S : Type*} [CommRing S] (𝔫 : Ideal S) (n i : ℕ) :
    Antitone fun k ↦ cyclicPowCoeffIdeal 𝔫 n k i := fun k₁ k₂ hk ↦ by
  dsimp only; rw [cyclicPowCoeffIdeal_def, cyclicPowCoeffIdeal_def]; split_ifs
  · exact idealZPow_antitone 𝔫 (by omega)
  · exact sup_le_sup (idealZPow_antitone 𝔫 (by omega))
      (Submodule.mul_le.mpr fun _ ha _ hb ↦
        Submodule.mul_mem_mul ha (idealZPow_antitone 𝔫 (by omega) hb))

/-- The $i$-th direct summand of $\Delta(SC_{2^n} : \mathfrak{n})^k$ spanned by $U^i$ with
coefficients in `cyclicPowCoeffIdeal 𝔫 n k i`. -/
noncomputable def cyclicPowSummand {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k : ℕ)
    (i : Fin (2 ^ n)) : Submodule S (MonoidAlgebra S (PresentedCyclicPow n)) :=
  Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S n ^ (i : ℕ)))
    (cyclicPowCoeffIdeal 𝔫 n k i)

/-- Definitional unfolding of `cyclicPowSummand`. -/
theorem cyclicPowSummand_def {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k : ℕ)
    (i : Fin (2 ^ n)) : cyclicPowSummand 𝔫 n k i =
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S n ^ (i : ℕ)))
        (cyclicPowCoeffIdeal 𝔫 n k i) := by rfl

/-- Mutual independence of the $2^n$ summands `cyclicPowSummand 𝔫 n k i` as $S$-submodules of
$S[C_{2^n}]$. -/
theorem iSupIndep_cyclicPowSummand {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k : ℕ) :
    iSupIndep (cyclicPowSummand 𝔫 n k) := by
  refine (cyclicPowBasis S n).linearIndependent.iSupIndep_span_singleton.mono fun i ↦ ?_
  rintro _ ⟨s, _, rfl⟩; dsimp only; rw [cyclicPowBasis_apply, Submodule.mem_span_singleton]
  exact ⟨s, rfl⟩

private lemma mem_iSup_cyclicPowSummand_iff {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k : ℕ)
    (x : MonoidAlgebra S (PresentedCyclicPow n)) :
    x ∈ (⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n k i) ↔
      ∀ i : Fin (2 ^ n), (cyclicPowBasis S n).repr x i ∈ cyclicPowCoeffIdeal 𝔫 n k i := by
  constructor
  · intro hx; induction hx using Submodule.iSup_induction' with
    | mem i y hy =>
      rcases hy with ⟨c, hc, rfl⟩; intro j
      change (cyclicPowBasis S n).repr (c • cyclicPowUAlg S n ^ (i : ℕ)) j ∈ _
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, cyclicPowBasis_repr_pow, smul_eq_mul]
      split_ifs with hij
      · subst hij; rwa [mul_one]
      · rw [mul_zero]; exact zero_mem _
    | zero => intro j; simp
    | add y z _ _ ihy ihz => intro j; rw [map_add, Finsupp.add_apply]; exact add_mem (ihy j) (ihz j)
  · intro hcoord; rw [← (cyclicPowBasis S n).sum_repr x]
    exact sum_mem fun i _ ↦
      Submodule.mem_iSup_of_mem i ⟨(cyclicPowBasis S n).repr x i, hcoord i, by simp⟩

private lemma idealZPow_smul_pow_mem_relAugIdeal_pow {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (n k m : ℕ) {c : S} (hc : c ∈ idealZPow 𝔫 ((k : ℤ) - (m : ℤ))) :
    c • (cyclicPowUAlg S n ^ m) ∈ relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k := by
  have hum : cyclicPowUAlg S n ^ m ∈ relAugIdeal (PresentedCyclicPow n) 𝔫 ^ m :=
    Ideal.pow_mem_pow (cyclicPowUAlg_mem_relAugIdeal 𝔫 n) m
  by_cases hkm : k ≤ m
  · rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (ideal_pow_antitone_local _ hkm hum)
  · push Not at hkm
    have hc' : c ∈ 𝔫 ^ (k - m) := by
      rwa [show ((k : ℤ) - (m : ℤ)) = ((k - m : ℕ) : ℤ) by omega, idealZPow_natCast] at hc
    have halg : algebraMap S (MonoidAlgebra S (PresentedCyclicPow n)) c ∈
        relAugIdeal (PresentedCyclicPow n) 𝔫 ^ (k - m) :=
      map_mem_pow_local (algebraMap S _) (fun _ ht ↦ algebraMap_mem_relAugIdeal ht) (k - m) hc'
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa [Algebra.smul_def] using halg
    · rw [Algebra.smul_def, show k = (k - m) + m by omega,
        (relAugIdeal (PresentedCyclicPow n) 𝔫).pow_add hm0]
      exact Submodule.mul_mem_mul halg hum

private lemma span_two_mul_le_iff {S : Type*} [CommRing S] {I J : Ideal S} :
    Ideal.span {(2 : S)} * I ≤ J ↔ ∀ x ∈ I, 2 * x ∈ J := by
  rw [Submodule.mul_le]
  refine ⟨fun h x hx ↦ h 2 (Ideal.subset_span rfl) x hx, fun h a ha x hx ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
  rw [mul_comm (2 : S) r, mul_assoc]; exact J.mul_mem_left r (h x hx)

private lemma xi_smul_mem_succ {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k : ℕ) {s : S}
    (hs : s ∈ 𝔫) {a : MonoidAlgebra S (PresentedCyclicPow n)}
    (ha : a ∈ ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n k i) :
    s • a ∈ ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n (k + 1) i := by
  rw [mem_iSup_cyclicPowSummand_iff] at ha ⊢; intro i
  rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hs1 : s ∈ idealZPow 𝔫 (1 : ℕ) := by rw [idealZPow_natCast, pow_one]; exact hs
  have hci := ha i; rw [cyclicPowCoeffIdeal_def] at hci ⊢
  split_ifs at hci ⊢ with hi
  · simpa [show (1 : ℤ) + ((k : ℤ) - (i : ℤ)) = ((k + 1 : ℕ) : ℤ) - (i : ℤ) by omega] using
      mul_le_idealZPow 𝔫 1 ((k : ℤ) - (i : ℤ)) (Submodule.mul_mem_mul hs1 hci)
  · rcases Submodule.mem_sup.mp hci with ⟨α, hα, β, hβ, heq_c⟩
    rw [← heq_c, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · simpa [show (1 : ℤ) + ((k : ℤ) - (i : ℤ)) = ((k + 1 : ℕ) : ℤ) - (i : ℤ) by omega] using
        mul_le_idealZPow 𝔫 1 ((k : ℤ) - (i : ℤ)) (Submodule.mul_mem_mul hs1 hα)
    · refine Submodule.mul_induction_on hβ (fun t ht ξ hξ ↦ ?_)
        (fun x y hx hy ↦ by rw [mul_add]; exact add_mem hx hy)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ht
      have hsξ : s * (r * ξ) ∈ idealZPow 𝔫 (((k + 1 : ℕ) : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ)) := by
        simpa [show (1 : ℤ) + ((k : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ)) =
          ((k + 1 : ℕ) : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ) by omega] using
          mul_le_idealZPow 𝔫 1 ((k : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ))
            (Submodule.mul_mem_mul hs1 (Ideal.mul_mem_left _ r hξ))
      rw [show s * (2 * r * ξ) = (2 : S) * (s * (r * ξ)) by ring]
      exact Submodule.mul_mem_mul (Ideal.subset_span rfl) hsξ

private lemma xi_mul_u_mem_succ {S : Type*} [CommRing S] (𝔫 : Ideal S) (h4 : (4 : S) = 0)
    {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {a : MonoidAlgebra S (PresentedCyclicPow n)}
    (ha : a ∈ ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n k i) :
    a * cyclicPowUAlg S n ∈ ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n (k + 1) i := by
  induction ha using Submodule.iSup_induction' with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | mem i y hy =>
    rcases hy with ⟨c, hc, rfl⟩
    change (c • cyclicPowUAlg S n ^ (i : ℕ)) * cyclicPowUAlg S n ∈ _
    rw [smul_mul_assoc, ← pow_succ]
    by_cases htop : (i : ℕ) + 1 < 2 ^ n
    · refine Submodule.mem_iSup_of_mem ⟨(i : ℕ) + 1, htop⟩ ⟨c, ?_, rfl⟩
      have hshift : ((k + 1 : ℕ) : ℤ) - (((i : ℕ) + 1 : ℕ) : ℤ) = (k : ℤ) - (i : ℤ) := by omega
      by_cases hi1 : (i : ℕ) + 1 < 2 ^ (n - 1)
      · rw [cyclicPowCoeffIdeal_of_lt 𝔫 (by omega : (i : ℕ) < 2 ^ (n - 1))] at hc
        change c ∈ cyclicPowCoeffIdeal 𝔫 n (k + 1) ((i : ℕ) + 1)
        rwa [cyclicPowCoeffIdeal_of_lt 𝔫 hi1, hshift]
      · push Not at hi1
        change c ∈ cyclicPowCoeffIdeal 𝔫 n (k + 1) ((i : ℕ) + 1)
        rw [cyclicPowCoeffIdeal_of_le 𝔫 hi1, hshift]
        by_cases hi0 : (i : ℕ) < 2 ^ (n - 1)
        · rw [cyclicPowCoeffIdeal_of_lt 𝔫 hi0] at hc; exact Submodule.mem_sup_left hc
        · rwa [cyclicPowCoeffIdeal_of_le 𝔫 (not_lt.mp hi0)] at hc
    · have hi_eq : (i : ℕ) + 1 = 2 ^ n := by have := i.isLt; omega
      have h2n_split : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_two]
      have hmid_pos : 0 < 2 ^ (n - 1) := pow_pos (by decide) (n - 1)
      have hi_ge : 2 ^ (n - 1) ≤ (i : ℕ) := by omega
      rw [hi_eq, cyclicPowUAlg_pow_two_pow h4 hn]
      have hsmul2 : c • ((2 : MonoidAlgebra S (PresentedCyclicPow n)) *
          cyclicPowUAlg S n ^ (2 ^ (n - 1))) =
          (2 * c) • cyclicPowUAlg S n ^ (2 ^ (n - 1)) := by
        have h2s : (2 : MonoidAlgebra S (PresentedCyclicPow n)) *
            cyclicPowUAlg S n ^ (2 ^ (n - 1)) = (2 : S) • cyclicPowUAlg S n ^ (2 ^ (n - 1)) := by
          rw [Algebra.smul_def, map_ofNat]
        rw [h2s, ← mul_smul, mul_comm]
      rw [hsmul2]
      refine Submodule.mem_iSup_of_mem ⟨2 ^ (n - 1), by omega⟩ ⟨2 * c, ?_, rfl⟩
      change 2 * c ∈ cyclicPowCoeffIdeal 𝔫 n (k + 1) (2 ^ (n - 1))
      rw [cyclicPowCoeffIdeal_of_le 𝔫 le_rfl]
      rw [cyclicPowCoeffIdeal_of_le 𝔫 hi_ge] at hc
      rcases Submodule.mem_sup.mp hc with ⟨α, hα, β, hβ, heq_c⟩
      rw [← heq_c, mul_add]
      refine add_mem (Submodule.mem_sup_right ?_) ?_
      · have hexp : (k : ℤ) - (i : ℤ) =
            ((k + 1 : ℕ) : ℤ) - ((2 ^ (n - 1) : ℕ) : ℤ) - (2 ^ (n - 1) : ℤ) := by
          have hi_z : ((i : ℕ) : ℤ) + 1 = ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hi_eq
          have h2n_z : ((2 ^ n : ℕ) : ℤ) = ((2 ^ (n - 1) : ℕ) : ℤ) + (2 : ℤ) ^ (n - 1) := by
            rw [h2n_split, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
          push_cast; omega
        rw [← hexp]; exact Submodule.mul_mem_mul (Ideal.subset_span rfl) hα
      · have hzero : 2 * β = 0 := Submodule.mul_induction_on hβ
          (fun t ht ξ _ ↦ by
            obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ht
            calc 2 * (2 * r * ξ) = (4 : S) * (r * ξ) := by ring
              _ = 0 := by rw [h4, zero_mul])
          (fun x y hx hy ↦ by rw [mul_add, hx, hy, add_zero])
        rw [hzero]; exact zero_mem _

private lemma xi_mul_pow_u_mem {S : Type*} [CommRing S] (𝔫 : Ideal S) (h4 : (4 : S) = 0)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∀ (r : ℕ) {z : MonoidAlgebra S (PresentedCyclicPow n)},
      z ∈ (⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n m i) →
        z * cyclicPowUAlg S n ^ r ∈ ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n m i
  | 0, _, hz => by simpa using hz
  | r + 1, z, hz => by
    rw [pow_succ', ← mul_assoc]
    have hmono : (⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n (m + 1) i) ≤
        ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n m i :=
      iSup_mono fun i ↦ Submodule.map_mono (cyclicPowCoeffIdeal_antitone 𝔫 n i (Nat.le_succ m))
    exact xi_mul_pow_u_mem 𝔫 h4 hn m r (hmono (xi_mul_u_mem_succ 𝔫 h4 hn m hz))

/-- Coordinate characterization of $\Delta(SC_{2^n} : \mathfrak{n})^k$ in the basis
$(1, U, U^2, \dots, U^{2^n - 1})$ when $(4 : S) = 0$ and $n \ge 1$. -/
theorem mem_relAugIdeal_pow_presentedCyclicPow_iff {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    (x : MonoidAlgebra S (PresentedCyclicPow n)) :
    x ∈ relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k ↔
      ∀ i : Fin (2 ^ n), (cyclicPowBasis S n).repr x i ∈ cyclicPowCoeffIdeal 𝔫 n k i := by
  rw [← mem_iSup_cyclicPowSummand_iff]
  suffices heq : (relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k).restrictScalars S =
      ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n k i from Iff.of_eq (congrArg (x ∈ ·) heq)
  apply le_antisymm
  · induction k with
    | zero =>
      intro y _; rw [mem_iSup_cyclicPowSummand_iff]; intro i
      rw [cyclicPowCoeffIdeal_zero]; exact Submodule.mem_top
    | succ k ih =>
      intro y hy; rw [Submodule.restrictScalars_mem, Submodule.pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun a ha b hb ↦ ?_) (fun _ _ hu hv ↦ add_mem hu hv)
      rw [← (cyclicPowBasis S n).sum_repr b, Finset.mul_sum]
      refine sum_mem fun i _ ↦ ?_
      rw [cyclicPowBasis_apply, mul_smul_comm]
      by_cases hi0 : (i : ℕ) = 0
      · have hfin0 : i = ⟨0, pow_pos (by decide) n⟩ := Fin.ext hi0
        subst hfin0; simp only [pow_zero, mul_one]
        have hc0 : (cyclicPowBasis S n).repr b ⟨0, pow_pos (by decide) n⟩ ∈ 𝔫 := by
          rw [cyclicPowBasis_repr_zero_eq_augmentation]; exact mem_relAugIdeal_iff.mp hb
        exact xi_smul_mem_succ 𝔫 n k hc0 (ih ha)
      · refine Submodule.smul_mem _ _ ?_
        have := Nat.pos_of_ne_zero hi0
        rw [show (i : ℕ) = 1 + ((i : ℕ) - 1) by omega, pow_add, pow_one, ← mul_assoc]
        exact xi_mul_pow_u_mem 𝔫 h4 hn (k + 1) ((i : ℕ) - 1) (xi_mul_u_mem_succ 𝔫 h4 hn k (ih ha))
  · refine iSup_le fun i ↦ ?_
    rintro _ ⟨c, hc, rfl⟩
    change c • cyclicPowUAlg S n ^ (i : ℕ) ∈ relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k
    rw [cyclicPowCoeffIdeal_def] at hc; split_ifs at hc with hi
    · exact idealZPow_smul_pow_mem_relAugIdeal_pow 𝔫 n k i hc
    · push Not at hi; rcases Submodule.mem_sup.mp hc with ⟨α, hα, β, hβ, rfl⟩
      rw [add_smul]; refine add_mem (idealZPow_smul_pow_mem_relAugIdeal_pow 𝔫 n k i hα) ?_
      refine Submodule.mul_induction_on hβ (fun t ht ξ hξ ↦ ?_)
        (fun x y hx hy ↦ by rw [add_smul]; exact add_mem hx hy)
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ht
      have h2u : (2 : S) • cyclicPowUAlg S n ^ (i : ℕ) =
          cyclicPowUAlg S n ^ ((i : ℕ) + 2 ^ (n - 1)) := by
        have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_two]
        rw [show (i : ℕ) + 2 ^ (n - 1) = 2 ^ n + ((i : ℕ) - 2 ^ (n - 1)) by omega, pow_add,
          cyclicPowUAlg_pow_two_pow h4 hn, mul_assoc, ← pow_add, Nat.add_sub_of_le hi,
          Algebra.smul_def, map_ofNat]
      rw [show (2 * r * ξ) • cyclicPowUAlg S n ^ (i : ℕ) =
          (r * ξ) • ((2 : S) • cyclicPowUAlg S n ^ (i : ℕ)) by rw [← mul_smul]; congr 1; ring, h2u]
      refine idealZPow_smul_pow_mem_relAugIdeal_pow 𝔫 n k ((i : ℕ) + 2 ^ (n - 1)) ?_
      have hexp : (k : ℤ) - (((i : ℕ) + 2 ^ (n - 1) : ℕ) : ℤ) =
          (k : ℤ) - (i : ℤ) - (2 ^ (n - 1) : ℤ) := by push_cast; ring
      rw [hexp]; exact Ideal.mul_mem_left _ r hξ

/-- Submodule decomposition $\Delta(SC_{2^n} : \mathfrak{n})^k = \bigoplus_{i < 2^n}
\mathrm{cyclicPowSummand}(\mathfrak{n}, n, k, i)$. -/
theorem relAugIdeal_pow_presentedCyclicPow_eq_iSup {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k).restrictScalars S =
      ⨆ i : Fin (2 ^ n), cyclicPowSummand 𝔫 n k i := by
  ext x; rw [Submodule.restrictScalars_mem, mem_relAugIdeal_pow_presentedCyclicPow_iff 𝔫 h4 hn k x,
    mem_iSup_cyclicPowSummand_iff]

/-- Exact two-block direct-sum decomposition of $\Delta(SC_{2^n} : \mathfrak{n})^k$ into the lower
half $0 \le i < 2^{n - 1}$ and the upper half $2^{n - 1} \le i < 2^n$. -/
theorem relAugIdeal_pow_presentedCyclicPow_eq_sup {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k).restrictScalars S =
      (⨆ (i : Fin (2 ^ n)) (_ : (i : ℕ) < 2 ^ (n - 1)),
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S n ^ (i : ℕ)))
          (idealZPow 𝔫 ((k : ℤ) - (i : ℕ)))) ⊔
      (⨆ (i : Fin (2 ^ n)) (_ : 2 ^ (n - 1) ≤ (i : ℕ)),
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S n ^ (i : ℕ)))
          (idealZPow 𝔫 ((k : ℤ) - (i : ℕ)) ⊔
            Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - (i : ℕ) - (2 ^ (n - 1) : ℤ)))) := by
  rw [relAugIdeal_pow_presentedCyclicPow_eq_iSup 𝔫 h4 hn k]; apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    by_cases hi : (i : ℕ) < 2 ^ (n - 1)
    · refine le_sup_of_le_left (le_iSup₂_of_le i hi ?_)
      rw [cyclicPowSummand_def, cyclicPowCoeffIdeal_of_lt 𝔫 hi]
    · refine le_sup_of_le_right (le_iSup₂_of_le i (not_lt.mp hi) ?_)
      rw [cyclicPowSummand_def, cyclicPowCoeffIdeal_of_le 𝔫 (not_lt.mp hi)]
  · refine sup_le (iSup₂_le fun i hi ↦ le_iSup_of_le i ?_)
      (iSup₂_le fun i hi ↦ le_iSup_of_le i ?_)
    · rw [cyclicPowSummand_def, cyclicPowCoeffIdeal_of_lt 𝔫 hi]
    · rw [cyclicPowSummand_def, cyclicPowCoeffIdeal_of_le 𝔫 hi]

private lemma repr_eq_zero_of_mem_biSup {S : Type*} [CommRing S] {n : ℕ}
    (P : Fin (2 ^ n) → Prop) (F : Fin (2 ^ n) → Ideal S)
    {z : MonoidAlgebra S (PresentedCyclicPow n)}
    (hz : z ∈ ⨆ (i : Fin (2 ^ n)) (_ : P i),
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S n ^ (i : ℕ))) (F i))
    {j : Fin (2 ^ n)} (hj : ¬ P j) : (cyclicPowBasis S n).repr z j = 0 := by
  induction hz using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, Finsupp.add_apply, hu, hv, add_zero]
  | mem i y hy =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, Finsupp.add_apply, hu, hv, add_zero]
    | mem hi w hw =>
      rcases hw with ⟨c, _, rfl⟩
      change (cyclicPowBasis S n).repr (c • cyclicPowUAlg S n ^ (i : ℕ)) j = 0
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, cyclicPowBasis_repr_pow, smul_eq_mul]
      split_ifs with h
      · exact False.elim (hj (h ▸ hi))
      · exact mul_zero c

/-- Disjointness of the lower-half ($i < 2^{n - 1}$) and upper-half ($2^{n - 1} \le i < 2^n$)
summands in `relAugIdeal_pow_presentedCyclicPow_eq_sup`. -/
theorem disjoint_relAugIdeal_pow_presentedCyclicPow_halves {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (n k : ℕ) :
    Disjoint
      (⨆ (i : Fin (2 ^ n)) (_ : (i : ℕ) < 2 ^ (n - 1)),
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S n ^ (i : ℕ)))
          (idealZPow 𝔫 ((k : ℤ) - (i : ℕ))))
      (⨆ (i : Fin (2 ^ n)) (_ : 2 ^ (n - 1) ≤ (i : ℕ)),
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S n ^ (i : ℕ)))
          (idealZPow 𝔫 ((k : ℤ) - (i : ℕ)) ⊔
            Ideal.span {(2 : S)} * idealZPow 𝔫 ((k : ℤ) - (i : ℕ) - (2 ^ (n - 1) : ℤ)))) := by
  rw [Submodule.disjoint_def]; intro x hx_lt hx_ge
  apply (cyclicPowBasis S n).repr.injective; ext j; simp only [map_zero, Finsupp.zero_apply]
  by_cases hj : (j : ℕ) < 2 ^ (n - 1)
  · exact repr_eq_zero_of_mem_biSup (fun i ↦ 2 ^ (n - 1) ≤ (i : ℕ)) _ hx_ge (not_le.mpr hj)
  · exact repr_eq_zero_of_mem_biSup (fun i ↦ (i : ℕ) < 2 ^ (n - 1)) _ hx_lt hj

/-- Explicit criterion for $U^{2^n} \notin \Delta(SC_{2^n} : \mathfrak{n})^{1 + 2^n}$ when
$(4 : S) = 0$, $n \ge 2$, $2 \in \mathfrak{n}$, and $2 \notin \mathfrak{n}^2$. -/
theorem cyclicPowUAlg_pow_two_pow_notMem_relAugIdeal_pow {S : Type*} [CommRing S] {𝔫 : Ideal S}
    (h4 : (4 : S) = 0) (h2_mem : (2 : S) ∈ 𝔫) (h2_sq : (2 : S) ∉ 𝔫 ^ 2) {n : ℕ} (hn2 : 2 ≤ n) :
    cyclicPowUAlg S n ^ (2 ^ n) ∉ relAugIdeal (PresentedCyclicPow n) 𝔫 ^ (1 + 2 ^ n) := by
  intro hmem; have hn1 : 1 ≤ n := by omega
  rw [mem_relAugIdeal_pow_presentedCyclicPow_iff 𝔫 h4 hn1 (1 + 2 ^ n)] at hmem
  let imid : Fin (2 ^ n) := ⟨2 ^ (n - 1), (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)⟩
  have hcoord := hmem imid; rw [cyclicPowUAlg_pow_two_pow h4 hn1] at hcoord
  have h2smul : (2 : MonoidAlgebra S (PresentedCyclicPow n)) *
      cyclicPowUAlg S n ^ (2 ^ (n - 1)) = (2 : S) • cyclicPowUAlg S n ^ (imid : ℕ) := by
    rw [Algebra.smul_def, map_ofNat]
  have hrepr2 : (cyclicPowBasis S n).repr ((2 : S) • cyclicPowUAlg S n ^ (imid : ℕ)) imid = 2 := by
    rw [LinearEquiv.map_smul, Finsupp.smul_apply, cyclicPowBasis_repr_pow, smul_eq_mul]; simp
  rw [h2smul, hrepr2,
    cyclicPowCoeffIdeal_of_le 𝔫 (show 2 ^ (n - 1) ≤ (imid : ℕ) from le_rfl)] at hcoord
  have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ, mul_two]
  have h2pow_ge : 2 ≤ 2 ^ (n - 1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n - 1)
  have hexp2 : ((1 + 2 ^ n : ℕ) : ℤ) - (imid : ℕ) - (2 ^ (n - 1) : ℤ) = ((1 : ℕ) : ℤ) := by
    change ((1 + 2 ^ n : ℕ) : ℤ) - ((2 ^ (n - 1) : ℕ) : ℤ) - (2 ^ (n - 1) : ℤ) = 1
    rw [h2n]; push_cast; ring
  have hexp1 : ((1 + 2 ^ n : ℕ) : ℤ) - (imid : ℕ) = ((1 + 2 ^ (n - 1) : ℕ) : ℤ) := by
    change ((1 + 2 ^ n : ℕ) : ℤ) - ((2 ^ (n - 1) : ℕ) : ℤ) = ((1 + 2 ^ (n - 1) : ℕ) : ℤ)
    rw [h2n]; push_cast; ring
  rw [hexp2, hexp1, idealZPow_natCast, idealZPow_natCast, pow_one] at hcoord
  refine h2_sq (sup_le (Ideal.pow_le_pow_right (by omega)) (span_two_mul_le_iff.mpr ?_) hcoord)
  intro x hx; rw [sq]; exact Submodule.mul_mem_mul h2_mem hx

end CyclicPow

/-! ### 5. Explicit Filtration and Successive Quotients for $C_4$ -/

section ExampleC4

/-- Disproof on $S = \mathbb{Z}/4\mathbb{Z}$, $\mathfrak{n} = 0$ showing that without the
assumption $2 \in \mathfrak{n}$, the element $2 U^2$ belongs to
$\Delta(SC_4 : \mathfrak{n})^3$ while its $U^2$-coordinate $2$ does not belong to $\mathfrak{n}$. -/
theorem example_c4_theta_three_disproof_without_two_mem :
    (4 : ZMod 4) = 0 ∧
      2 * (cyclicPowUAlg (ZMod 4) 2) ^ 2 ∈
        relAugIdeal PresentedCyclic (⊥ : Ideal (ZMod 4)) ^ 3 ∧
      (cyclicPowBasis (ZMod 4) 2).repr
        (2 * (cyclicPowUAlg (ZMod 4) 2) ^ 2) ⟨2, by decide⟩ ∉ (⊥ : Ideal (ZMod 4)) := by
  refine ⟨by decide, ?_, ?_⟩
  · have hpow4 : (cyclicPowUAlg (ZMod 4) 2) ^ 4 = 2 * (cyclicPowUAlg (ZMod 4) 2) ^ 2 :=
      cyclicPowUAlg_pow_two_pow (S := ZMod 4) (by decide) (n := 2) (by decide)
    rw [← hpow4]
    exact ideal_pow_antitone_local (relAugIdeal PresentedCyclic (⊥ : Ideal (ZMod 4)))
      (by decide : 3 ≤ 4)
      (Ideal.pow_mem_pow (cyclicPowUAlg_mem_relAugIdeal (⊥ : Ideal (ZMod 4)) 2) 4)
  · have h2smul : (2 : MonoidAlgebra (ZMod 4) PresentedCyclic) *
        (cyclicPowUAlg (ZMod 4) 2) ^ 2 =
        (2 : ZMod 4) • (cyclicPowUAlg (ZMod 4) 2) ^ ((⟨2, by decide⟩ : Fin 4) : ℕ) := by
      rw [Algebra.smul_def, map_ofNat]
    rw [h2smul, LinearEquiv.map_smul, Finsupp.smul_apply, cyclicPowBasis_repr_pow,
      smul_eq_mul, Submodule.mem_bot]
    decide

private lemma iSup_fin_two_sq {M : Type*} [CompleteLattice M] (f : Fin (2 ^ 2) → M) :
    (⨆ i : Fin (2 ^ 2), f i) = f 0 ⊔ f 1 ⊔ f 2 ⊔ f 3 := by
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    fin_cases i
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_left)
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
    · exact le_sup_of_le_left le_sup_right
    · exact le_sup_right
  · exact sup_le (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2)) (le_iSup f 3)

private lemma sup_span_two_eq_of_mem {S : Type*} [CommRing S] {𝔫 : Ideal S} (h2 : (2 : S) ∈ 𝔫) :
    𝔫 ⊔ Ideal.span {(2 : S)} = 𝔫 :=
  sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem 𝔫).mpr h2)

private lemma coeff2_eval {S : Type*} [CommRing S] (𝔫 : Ideal S) :
    (∀ i : Fin (2 ^ 2), cyclicPowCoeffIdeal 𝔫 2 0 i = ⊤) ∧
    cyclicPowCoeffIdeal 𝔫 2 1 (0 : Fin (2 ^ 2)) = 𝔫 ∧
    cyclicPowCoeffIdeal 𝔫 2 1 (1 : Fin (2 ^ 2)) = ⊤ ∧
    cyclicPowCoeffIdeal 𝔫 2 1 (2 : Fin (2 ^ 2)) = ⊤ ∧
    cyclicPowCoeffIdeal 𝔫 2 1 (3 : Fin (2 ^ 2)) = ⊤ ∧
    cyclicPowCoeffIdeal 𝔫 2 2 (0 : Fin (2 ^ 2)) = 𝔫 ^ 2 ∧
    cyclicPowCoeffIdeal 𝔫 2 2 (1 : Fin (2 ^ 2)) = 𝔫 ∧
    cyclicPowCoeffIdeal 𝔫 2 2 (2 : Fin (2 ^ 2)) = ⊤ ∧
    cyclicPowCoeffIdeal 𝔫 2 2 (3 : Fin (2 ^ 2)) = ⊤ ∧
    cyclicPowCoeffIdeal 𝔫 2 3 (0 : Fin (2 ^ 2)) = 𝔫 ^ 3 ∧
    cyclicPowCoeffIdeal 𝔫 2 3 (1 : Fin (2 ^ 2)) = 𝔫 ^ 2 ∧
    cyclicPowCoeffIdeal 𝔫 2 3 (2 : Fin (2 ^ 2)) = 𝔫 ⊔ Ideal.span {(2 : S)} ∧
    cyclicPowCoeffIdeal 𝔫 2 3 (3 : Fin (2 ^ 2)) = ⊤ ∧
    cyclicPowCoeffIdeal 𝔫 2 4 (0 : Fin (2 ^ 2)) = 𝔫 ^ 4 ∧
    cyclicPowCoeffIdeal 𝔫 2 4 (1 : Fin (2 ^ 2)) = 𝔫 ^ 3 ∧
    cyclicPowCoeffIdeal 𝔫 2 4 (2 : Fin (2 ^ 2)) = 𝔫 ^ 2 ⊔ Ideal.span {(2 : S)} ∧
    cyclicPowCoeffIdeal 𝔫 2 4 (3 : Fin (2 ^ 2)) = 𝔫 ⊔ Ideal.span {(2 : S)} ∧
    cyclicPowCoeffIdeal 𝔫 2 5 (0 : Fin (2 ^ 2)) = 𝔫 ^ 5 ∧
    cyclicPowCoeffIdeal 𝔫 2 5 (1 : Fin (2 ^ 2)) = 𝔫 ^ 4 ∧
    cyclicPowCoeffIdeal 𝔫 2 5 (2 : Fin (2 ^ 2)) = 𝔫 ^ 3 ⊔ Ideal.span {(2 : S)} * 𝔫 ∧
    cyclicPowCoeffIdeal 𝔫 2 5 (3 : Fin (2 ^ 2)) = 𝔫 ^ 2 ⊔ Ideal.span {(2 : S)} := by
  refine ⟨fun i ↦ cyclicPowCoeffIdeal_zero 𝔫 2 i, ?_⟩
  simp only [show ((0 : Fin (2 ^ 2)) : ℕ) = 0 from rfl, show ((1 : Fin (2 ^ 2)) : ℕ) = 1 from rfl,
    show ((2 : Fin (2 ^ 2)) : ℕ) = 2 from rfl, show ((3 : Fin (2 ^ 2)) : ℕ) = 3 from rfl,
    cyclicPowCoeffIdeal_def, idealZPow_def]
  norm_num [pow_one, show Ideal.span {(2 : S)} * (⊤ : Ideal S) = Ideal.span {(2 : S)} by
    rw [← Ideal.one_eq_top, mul_one]]

/-- Explicit decomposition $\Theta^0 = S \oplus SU \oplus SU^2 \oplus SU^3$ in $SC_4$ for
$(4 : S) = 0$. -/
theorem relAugIdeal_pow_presentedCyclic_zero {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) :
    (relAugIdeal PresentedCyclic 𝔫 ^ 0).restrictScalars S =
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 0)) ⊤ ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 1)) ⊤ ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 2)) ⊤ ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 3)) ⊤ := by
  rw [relAugIdeal_pow_presentedCyclicPow_eq_iSup 𝔫 h4 (by decide : 1 ≤ 2) 0, iSup_fin_two_sq]
  simp [cyclicPowSummand_def]

/-- Explicit decomposition $\Theta^1 = \mathfrak{n} \oplus SU \oplus SU^2 \oplus SU^3$ in $SC_4$
for $(4 : S) = 0$. -/
theorem relAugIdeal_pow_presentedCyclic_one {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) :
    (relAugIdeal PresentedCyclic 𝔫 ^ 1).restrictScalars S =
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 0)) 𝔫 ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 1)) ⊤ ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 2)) ⊤ ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 3)) ⊤ := by
  obtain ⟨_, h10, h11, h12, h13, _⟩ := coeff2_eval 𝔫
  rw [relAugIdeal_pow_presentedCyclicPow_eq_iSup 𝔫 h4 (by decide : 1 ≤ 2) 1, iSup_fin_two_sq]
  simp only [cyclicPowSummand_def, h10, h11, h12, h13]; rfl

/-- Explicit decomposition $\Theta^2 = \mathfrak{n}^2 \oplus \mathfrak{n}U \oplus SU^2 \oplus SU^3$
in $SC_4$ for $(4 : S) = 0$. -/
theorem relAugIdeal_pow_presentedCyclic_two {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) :
    (relAugIdeal PresentedCyclic 𝔫 ^ 2).restrictScalars S =
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 0)) (𝔫 ^ 2) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 1)) 𝔫 ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 2)) ⊤ ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 3)) ⊤ := by
  obtain ⟨_, _, _, _, _, h20, h21, h22, h23, _⟩ := coeff2_eval 𝔫
  rw [relAugIdeal_pow_presentedCyclicPow_eq_iSup 𝔫 h4 (by decide : 1 ≤ 2) 2, iSup_fin_two_sq]
  simp only [cyclicPowSummand_def, h20, h21, h22, h23]; rfl

/-- Explicit decomposition
$\Theta^3 = \mathfrak{n}^3 \oplus \mathfrak{n}^2 U \oplus \mathfrak{n}U^2 \oplus SU^3$ in $SC_4$
when $(4 : S) = 0$ and $2 \in \mathfrak{n}$. -/
theorem relAugIdeal_pow_presentedCyclic_three {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) (h2 : (2 : S) ∈ 𝔫) :
    (relAugIdeal PresentedCyclic 𝔫 ^ 3).restrictScalars S =
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 0)) (𝔫 ^ 3) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 1)) (𝔫 ^ 2) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 2)) 𝔫 ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 3)) ⊤ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h30, h31, h32, h33, _⟩ := coeff2_eval 𝔫
  rw [relAugIdeal_pow_presentedCyclicPow_eq_iSup 𝔫 h4 (by decide : 1 ≤ 2) 3, iSup_fin_two_sq]
  simp only [cyclicPowSummand_def, h30, h31, h32, h33, sup_span_two_eq_of_mem h2]; rfl

/-- Explicit decomposition
$\Theta^4 = \mathfrak{n}^4 \oplus \mathfrak{n}^3 U \oplus (\mathfrak{n}^2 + 2S)U^2 \oplus
\mathfrak{n}U^3$ in $SC_4$ when $(4 : S) = 0$ and $2 \in \mathfrak{n}$. -/
theorem relAugIdeal_pow_presentedCyclic_four {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) (h2 : (2 : S) ∈ 𝔫) :
    (relAugIdeal PresentedCyclic 𝔫 ^ 4).restrictScalars S =
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 0)) (𝔫 ^ 4) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 1)) (𝔫 ^ 3) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 2))
          (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 3)) 𝔫 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h40, h41, h42, h43, _⟩ := coeff2_eval 𝔫
  rw [relAugIdeal_pow_presentedCyclicPow_eq_iSup 𝔫 h4 (by decide : 1 ≤ 2) 4, iSup_fin_two_sq]
  simp only [cyclicPowSummand_def, h40, h41, h42, h43, sup_span_two_eq_of_mem h2]; rfl

/-- Explicit decomposition
$\Theta^5 = \mathfrak{n}^5 \oplus \mathfrak{n}^4 U \oplus (\mathfrak{n}^3 + 2\mathfrak{n})U^2
\oplus (\mathfrak{n}^2 + 2S)U^3$ in $SC_4$ for $(4 : S) = 0$. -/
theorem relAugIdeal_pow_presentedCyclic_five {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (h4 : (4 : S) = 0) :
    (relAugIdeal PresentedCyclic 𝔫 ^ 5).restrictScalars S =
      Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 0)) (𝔫 ^ 5) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 1)) (𝔫 ^ 4) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 2))
          (𝔫 ^ 3 ⊔ Ideal.span {(2 : S)} * 𝔫) ⊔
        Submodule.map (LinearMap.toSpanSingleton S _ (cyclicPowUAlg S 2 ^ 3))
          (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h50, h51, h52, h53⟩ := coeff2_eval 𝔫
  rw [relAugIdeal_pow_presentedCyclicPow_eq_iSup 𝔫 h4 (by decide : 1 ≤ 2) 5, iSup_fin_two_sq]
  simp only [cyclicPowSummand_def, h50, h51, h52, h53]; rfl

/-- Subquotient $I / (I \cap J)$ of two ideals $I, J \subseteq S$. -/
@[expose]
def idealSubquot {S : Type*} [CommRing S] (I J : Ideal S) : Type _ :=
  I ⧸ Submodule.comap I.subtype J

/-- Additive commutative group structure on `idealSubquot I J`. -/
noncomputable instance instAddCommGroupIdealSubquot {S : Type*} [CommRing S] (I J : Ideal S) :
    AddCommGroup (idealSubquot I J) :=
  Submodule.Quotient.addCommGroup _

/-- Underlying $S$-module structure on `idealSubquot I J`. -/
noncomputable instance instModuleSIdealSubquot {S : Type*} [CommRing S] (I J : Ideal S) :
    Module S (idealSubquot I J) :=
  Submodule.Quotient.module _

private noncomputable def mkIdealSubquot {S : Type*} [CommRing S] (I J : Ideal S) :
    I →ₗ[S] idealSubquot I J :=
  Submodule.mkQ (Submodule.comap I.subtype J)

/-- Canonical $(S/\mathfrak{n})$-module structure on $I / (I \cap J)$ whenever
$\mathfrak{n} \cdot I \le J$. -/
@[instance_reducible]
noncomputable def moduleQuotientIdealSubquot {S : Type*} [CommRing S] {𝔫 I J : Ideal S}
    (h : 𝔫 * I ≤ J) : Module (S ⧸ 𝔫) (idealSubquot I J) :=
  let hann : ∀ s ∈ 𝔫, ∀ q : idealSubquot I J, s • q = 0 := fun s hs q ↦ by
    obtain ⟨x, rfl⟩ : ∃ x, mkIdealSubquot I J x = q := Submodule.mkQ_surjective _ q
    rw [← LinearMap.map_smul]
    change Submodule.Quotient.mk (s • x) = (0 : I ⧸ Submodule.comap I.subtype J)
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
      SetLike.val_smul, smul_eq_mul]
    exact h (Submodule.mul_mem_mul hs x.2)
  { smul := fun q x ↦ Quotient.liftOn' q (fun s ↦ s • x) fun s₁ s₂ hs ↦ by
      have hsub : s₁ - s₂ ∈ 𝔫 := Ideal.Quotient.eq.mp (Quotient.eq'.mpr hs)
      exact eq_of_sub_eq_zero (by rw [← sub_smul]; exact hann (s₁ - s₂) hsub x)
    one_smul := fun q ↦ one_smul S q
    mul_smul := fun q₁ q₂ x ↦ Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ mul_smul s₁ s₂ x
    smul_zero := fun q ↦ Quotient.inductionOn' q fun s ↦ smul_zero s
    smul_add := fun q x y ↦ Quotient.inductionOn' q fun s ↦ smul_add s x y
    add_smul := fun q₁ q₂ x ↦ Quotient.inductionOn₂' q₁ q₂ fun s₁ s₂ ↦ add_smul s₁ s₂ x
    zero_smul := fun x ↦ zero_smul S x }

/-- Canonical $(S/\mathfrak{n})$-module structure on $\mathfrak{n}/(\mathfrak{n}^2 + 2S)$. -/
noncomputable instance instModuleQuotientModSqSupTwo {S : Type*} [CommRing S] (𝔫 : Ideal S) :
    Module (S ⧸ 𝔫) (idealSubquot 𝔫 (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)})) :=
  moduleQuotientIdealSubquot (by rw [← sq]; exact le_sup_left)

/-- Canonical $(S/\mathfrak{n})$-module structure on
$(\mathfrak{n}^2 + 2S)/(\mathfrak{n}^3 + 2\mathfrak{n})$. -/
noncomputable instance instModuleQuotientSqSupTwoModCube {S : Type*} [CommRing S] (𝔫 : Ideal S) :
    Module (S ⧸ 𝔫)
      (idealSubquot (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) (𝔫 ^ 3 ⊔ Ideal.span {(2 : S)} * 𝔫)) :=
  moduleQuotientIdealSubquot (by rw [Ideal.mul_sup, ← pow_succ', mul_comm 𝔫 (Ideal.span {(2 : S)})])

/-- The $i$-th coordinate subquotient module of $\Theta^k / \Theta^{k + 1}$ on $C_{2^n}$. -/
@[expose]
def cyclicPowStepCoord {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k : ℕ) (i : Fin (2 ^ n)) :
    Type _ :=
  idealSubquot (cyclicPowCoeffIdeal 𝔫 n k i) (cyclicPowCoeffIdeal 𝔫 n (k + 1) i)

/-- Additive commutative group structure on `cyclicPowStepCoord 𝔫 n k i`. -/
noncomputable instance instAddCommGroupCyclicPowStepCoord {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (n k : ℕ) (i : Fin (2 ^ n)) : AddCommGroup (cyclicPowStepCoord 𝔫 n k i) :=
  Submodule.Quotient.addCommGroup _

/-- Underlying $S$-module structure on `cyclicPowStepCoord 𝔫 n k i`. -/
noncomputable instance instModuleSCyclicPowStepCoord {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (n k : ℕ) (i : Fin (2 ^ n)) : Module S (cyclicPowStepCoord 𝔫 n k i) :=
  Submodule.Quotient.module _

/-- Multiplication containment $\mathfrak{n} \cdot I_{k,i} \le I_{k+1,i}$ for
`cyclicPowCoeffIdeal`. -/
theorem mul_cyclicPowCoeffIdeal_le_succ {S : Type*} [CommRing S] (𝔫 : Ideal S) (n k : ℕ)
    (i : Fin (2 ^ n)) :
    𝔫 * cyclicPowCoeffIdeal 𝔫 n k i ≤ cyclicPowCoeffIdeal 𝔫 n (k + 1) i := by
  rw [Submodule.mul_le]; intro s hs c hc
  have ha : c • cyclicPowUAlg S n ^ (i : ℕ) ∈ ⨆ j : Fin (2 ^ n), cyclicPowSummand 𝔫 n k j :=
    Submodule.mem_iSup_of_mem i ⟨c, hc, rfl⟩
  have hsa := (mem_iSup_cyclicPowSummand_iff 𝔫 n (k + 1) _).mp (xi_smul_mem_succ 𝔫 n k hs ha) i
  rw [← mul_smul, LinearEquiv.map_smul, Finsupp.smul_apply, cyclicPowBasis_repr_pow] at hsa
  simpa using hsa

/-- $(S/\mathfrak{n})$-module structure on `cyclicPowStepCoord 𝔫 n k i`. -/
noncomputable instance instModuleQuotientCyclicPowStepCoord {S : Type*} [CommRing S] (𝔫 : Ideal S)
    (n k : ℕ) (i : Fin (2 ^ n)) : Module (S ⧸ 𝔫) (cyclicPowStepCoord 𝔫 n k i) :=
  moduleQuotientIdealSubquot (mul_cyclicPowCoeffIdeal_le_succ 𝔫 n k i)

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]

/-- Coordinate $(S/\mathfrak{n})$-linear isomorphism for $\Theta^k / \Theta^{k + 1}$ on
$C_{2^n}$ when $(4 : S) = 0$ and $n \ge 1$. -/
noncomputable def relAugIdeal_stepQuot_presentedCyclicPow_equiv {S : Type*} [CommRing S]
    (𝔫 : Ideal S) (h4 : (4 : S) = 0) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    idealStepQuot (S := S) (relAugIdeal (PresentedCyclicPow n) 𝔫) k ≃ₗ[S ⧸ 𝔫]
      (∀ i : Fin (2 ^ n), cyclicPowStepCoord 𝔫 n k i) := by
  let raw : (relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k).restrictScalars S →ₗ[S]
      (∀ i : Fin (2 ^ n), cyclicPowStepCoord 𝔫 n k i) :=
    { toFun := fun x i ↦ Submodule.mkQ
        (Submodule.comap (cyclicPowCoeffIdeal 𝔫 n k i).subtype
          (cyclicPowCoeffIdeal 𝔫 n (k + 1) i))
        ⟨(cyclicPowBasis S n).repr x.1 i,
          (mem_relAugIdeal_pow_presentedCyclicPow_iff 𝔫 h4 hn k x.1).mp x.2 i⟩
      map_add' := fun x y ↦ by
        ext i; refine Eq.trans ?_ (map_add (Submodule.mkQ (Submodule.comap
          (cyclicPowCoeffIdeal 𝔫 n k i).subtype (cyclicPowCoeffIdeal 𝔫 n (k + 1) i))) _ _)
        congr 1; apply Subtype.ext; simp
      map_smul' := fun s x ↦ by
        ext i; refine Eq.trans ?_ (LinearMap.map_smul (Submodule.mkQ (Submodule.comap
          (cyclicPowCoeffIdeal 𝔫 n k i).subtype (cyclicPowCoeffIdeal 𝔫 n (k + 1) i))) s _)
        congr 1; apply Subtype.ext; simp [smul_eq_mul] }
  have hker : (((relAugIdeal (PresentedCyclicPow n) 𝔫 ^ (k + 1)).restrictScalars S).comap
      ((relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k).restrictScalars S).subtype) ≤
      LinearMap.ker raw := fun x hx ↦ by
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem] at hx; rw [LinearMap.mem_ker]; ext i
    exact (Submodule.Quotient.mk_eq_zero _).mpr <| Submodule.mem_comap.mpr <|
      (mem_relAugIdeal_pow_presentedCyclicPow_iff 𝔫 h4 hn (k + 1) x.1).mp hx i
  let q := Submodule.liftQ _ raw hker
  let fwd : idealStepQuot (S := S) (relAugIdeal (PresentedCyclicPow n) 𝔫) k →ₗ[S ⧸ 𝔫]
      (∀ i : Fin (2 ^ n), cyclicPowStepCoord 𝔫 n k i) :=
    { toFun := q
      map_add' := q.map_add
      map_smul' := fun r x ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r; ext i
        change q (Ideal.Quotient.mk 𝔫 s • x) i = s • q x i
        rw [quotient_mk_smul_relAugIdeal_stepQuot]; exact congrFun (q.map_smul s x) i }
  refine LinearEquiv.ofBijective fwd ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro z hz
    obtain ⟨x, rfl⟩ := mkIdealStepQuot_surjective (S := S)
      (relAugIdeal (PresentedCyclicPow n) 𝔫) k z
    rw [LinearMap.mem_ker] at hz
    rw [Submodule.mem_bot, mkIdealStepQuot_eq_zero_iff,
      mem_relAugIdeal_pow_presentedCyclicPow_iff 𝔫 h4 hn (k + 1)]
    intro i; exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (congrFun hz i))
  · intro f; choose c hc using fun i ↦ Submodule.Quotient.mk_surjective _ (f i)
    let y : MonoidAlgebra S (PresentedCyclicPow n) :=
      ∑ i : Fin (2 ^ n), (c i : S) • cyclicPowUAlg S n ^ (i : ℕ)
    have hy_repr : ∀ j : Fin (2 ^ n), (cyclicPowBasis S n).repr y j = (c j : S) := fun j ↦ by
      dsimp [y]; rw [map_sum, finsupp_sum_apply, Finset.sum_eq_single j]
      · rw [LinearEquiv.map_smul, Finsupp.smul_apply, cyclicPowBasis_repr_pow, smul_eq_mul]; simp
      · intro i _ hne
        rw [LinearEquiv.map_smul, Finsupp.smul_apply, cyclicPowBasis_repr_pow, smul_eq_mul]
        split_ifs with h
        · exact False.elim (hne h)
        · exact mul_zero _
      · intro h; exact False.elim (h (Finset.mem_univ j))
    have hy_mem : y ∈ (relAugIdeal (PresentedCyclicPow n) 𝔫 ^ k).restrictScalars S := by
      rw [Submodule.restrictScalars_mem, mem_relAugIdeal_pow_presentedCyclicPow_iff 𝔫 h4 hn k]
      intro j; rw [hy_repr j]; exact (c j).2
    refine ⟨mkIdealStepQuot (S := S) (relAugIdeal (PresentedCyclicPow n) 𝔫) k ⟨y, hy_mem⟩, ?_⟩
    ext j; change (Submodule.Quotient.mk ⟨(cyclicPowBasis S n).repr y j, _⟩ :
      cyclicPowStepCoord 𝔫 n k j) = f j
    rw [← hc j]; congr 1; apply Subtype.ext; exact hy_repr j

private noncomputable def coordEquivUnit {S : Type*} [CommRing S] {𝔫 : Ideal S} {n k : ℕ}
    {i : Fin (2 ^ n)} (hle : cyclicPowCoeffIdeal 𝔫 n k i ≤ cyclicPowCoeffIdeal 𝔫 n (k + 1) i) :
    cyclicPowStepCoord 𝔫 n k i ≃ₗ[S ⧸ 𝔫] Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr (hle x.2))).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def coordEquivQuot {S : Type*} [CommRing S] {𝔫 : Ideal S} {n k : ℕ}
    {i : Fin (2 ^ n)} (hI : cyclicPowCoeffIdeal 𝔫 n k i = ⊤)
    (hJ : cyclicPowCoeffIdeal 𝔫 n (k + 1) i = 𝔫) :
    cyclicPowStepCoord 𝔫 n k i ≃ₗ[S ⧸ 𝔫] (S ⧸ 𝔫) := by
  let f : cyclicPowCoeffIdeal 𝔫 n k i →ₗ[S] (S ⧸ 𝔫) :=
    (Submodule.mkQ 𝔫).comp (Submodule.subtype _)
  have hf : Submodule.comap (cyclicPowCoeffIdeal 𝔫 n k i).subtype
      (cyclicPowCoeffIdeal 𝔫 n (k + 1) i) ≤ LinearMap.ker f := fun x hx ↦ by
    rw [Submodule.mem_comap, hJ] at hx; exact (Submodule.Quotient.mk_eq_zero 𝔫).mpr hx
  let g := Submodule.liftQ _ f hf
  refine LinearEquiv.ofBijective
    { toFun := fun (q : cyclicPowStepCoord 𝔫 n k i) ↦ g q
      map_add' := g.map_add
      map_smul' := fun r q ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r; exact g.map_smul s q }
    ⟨fun x y hxy ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr; rw [Submodule.mem_comap, hJ]
        exact Ideal.Quotient.eq.mp hxy,
      fun q ↦ by
        obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective 𝔫 q
        exact ⟨Submodule.Quotient.mk ⟨s, hI.symm ▸ Submodule.mem_top⟩, rfl⟩⟩

private noncomputable def coordEquivIdealStepQuot {S : Type*} [CommRing S] {𝔫 : Ideal S} {n k r : ℕ}
    {i : Fin (2 ^ n)} (hI : cyclicPowCoeffIdeal 𝔫 n k i = 𝔫 ^ r)
    (hJ : cyclicPowCoeffIdeal 𝔫 n (k + 1) i = 𝔫 ^ (r + 1)) :
    cyclicPowStepCoord 𝔫 n k i ≃ₗ[S ⧸ 𝔫] idealStepQuot (S := S) 𝔫 r := by
  let f : cyclicPowCoeffIdeal 𝔫 n k i →ₗ[S] idealStepQuot (S := S) 𝔫 r :=
    { toFun := fun x ↦ mkIdealStepQuot (S := S) 𝔫 r
        ⟨x.1, (Submodule.restrictScalars_mem S _ _).mpr (hI ▸ x.2)⟩
      map_add' := fun a b ↦ by
        change mkIdealStepQuot (S := S) 𝔫 r
            ((⟨a.1, (Submodule.restrictScalars_mem S _ _).mpr (hI ▸ a.2)⟩ :
                (𝔫 ^ r).restrictScalars S) +
              ⟨b.1, (Submodule.restrictScalars_mem S _ _).mpr (hI ▸ b.2)⟩) =
          mkIdealStepQuot (S := S) 𝔫 r _ + mkIdealStepQuot (S := S) 𝔫 r _
        exact map_add (mkIdealStepQuot (S := S) 𝔫 r) _ _
      map_smul' := fun s a ↦ by
        change mkIdealStepQuot (S := S) 𝔫 r
            (s • (⟨a.1, (Submodule.restrictScalars_mem S _ _).mpr (hI ▸ a.2)⟩ :
              (𝔫 ^ r).restrictScalars S)) = s • mkIdealStepQuot (S := S) 𝔫 r _
        exact LinearMap.map_smul (mkIdealStepQuot (S := S) 𝔫 r) s _ }
  have hf : Submodule.comap (cyclicPowCoeffIdeal 𝔫 n k i).subtype
      (cyclicPowCoeffIdeal 𝔫 n (k + 1) i) ≤ LinearMap.ker f := fun x hx ↦ by
    rw [Submodule.mem_comap, hJ] at hx; exact (mkIdealStepQuot_eq_zero_iff (S := S) 𝔫 r _).mpr hx
  let g := Submodule.liftQ _ f hf
  refine LinearEquiv.ofBijective
    { toFun := fun (q : cyclicPowStepCoord 𝔫 n k i) ↦ g q
      map_add' := g.map_add
      map_smul' := fun c q ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c
        change g (s • q) = Ideal.Quotient.mk 𝔫 s • g q
        rw [quotient_mk_smul_ideal_stepQuot]; exact g.map_smul s q }
    ⟨fun x y hxy ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr; rw [Submodule.mem_comap, hJ]
        have h0 : f a - f b = 0 := sub_eq_zero.mpr hxy; rw [← map_sub] at h0
        exact (mkIdealStepQuot_eq_zero_iff (S := S) 𝔫 r _).mp h0,
      fun q ↦ by
        obtain ⟨x, rfl⟩ := mkIdealStepQuot_surjective (S := S) 𝔫 r q
        exact ⟨Submodule.Quotient.mk ⟨x.1, hI.symm ▸ x.2⟩, rfl⟩⟩

private noncomputable def coordEquivSubquot {S : Type*} [CommRing S] {𝔫 I J : Ideal S}
    (hIJ : 𝔫 * I ≤ J) {n k : ℕ} {i : Fin (2 ^ n)}
    (hI : cyclicPowCoeffIdeal 𝔫 n k i = I) (hJ : cyclicPowCoeffIdeal 𝔫 n (k + 1) i = J) :
    @LinearEquiv (S ⧸ 𝔫) (S ⧸ 𝔫) _ _ (RingHom.id (S ⧸ 𝔫)) (RingHom.id (S ⧸ 𝔫)) _ _
      (cyclicPowStepCoord 𝔫 n k i) (idealSubquot I J)
      inferInstance inferInstance inferInstance (moduleQuotientIdealSubquot hIJ) := by
  let _ : Module (S ⧸ 𝔫) (idealSubquot I J) := moduleQuotientIdealSubquot hIJ
  let f : cyclicPowCoeffIdeal 𝔫 n k i →ₗ[S] idealSubquot I J :=
    { toFun := fun x ↦ Submodule.Quotient.mk ⟨x.1, hI ▸ x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Submodule.comap (cyclicPowCoeffIdeal 𝔫 n k i).subtype
      (cyclicPowCoeffIdeal 𝔫 n (k + 1) i) ≤ LinearMap.ker f := fun x hx ↦ by
    rw [Submodule.mem_comap, hJ] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr hx)
  let g := Submodule.liftQ _ f hf
  exact LinearEquiv.ofBijective
    { toFun := fun (q : cyclicPowStepCoord 𝔫 n k i) ↦ g q
      map_add' := g.map_add
      map_smul' := fun c q ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective c; exact g.map_smul s q }
    ⟨fun x y hxy ↦ by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr; rw [Submodule.mem_comap, hJ]
        have hg : (Submodule.Quotient.mk ⟨a.1, hI ▸ a.2⟩ : idealSubquot I J) =
            Submodule.Quotient.mk ⟨b.1, hI ▸ b.2⟩ := hxy
        exact Submodule.mem_comap.mp ((Submodule.Quotient.eq (Submodule.comap I.subtype J)).mp hg),
      fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨Submodule.Quotient.mk ⟨x.1, hI.symm ▸ x.2⟩, rfl⟩⟩

private def piFinTwoSqLinearEquiv (R : Type*) [Semiring R] (M : Fin (2 ^ 2) → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (∀ i : Fin (2 ^ 2), M i) ≃ₗ[R] (M 0 × M 1 × M 2 × M 3) where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun p i := match i with
    | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2.1 | ⟨3, _⟩ => p.2.2.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b, c, d⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dropUnitRight (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    (M × Unit) ≃ₗ[R] M where
  toFun p := p.1
  invFun m := (m, ())
  left_inv p := by rcases p with ⟨m, ⟨⟩⟩; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit $(S/\mathfrak{n})$-linear equivalence $\Theta^0 / \Theta^1 \simeq_{\mathrm{lin}}
S/\mathfrak{n}$ for $C_4$ when $(4 : S) = 0$. -/
noncomputable def relAugIdeal_stepQuot_presentedCyclic_zero_equiv {S : Type*} [CommRing S]
    (𝔫 : Ideal S) (h4 : (4 : S) = 0) :
    idealStepQuot (S := S) (relAugIdeal PresentedCyclic 𝔫) 0 ≃ₗ[S ⧸ 𝔫] (S ⧸ 𝔫) := by
  obtain ⟨h0, h10, h11, h12, h13, _⟩ := coeff2_eval 𝔫
  have e4 := (relAugIdeal_stepQuot_presentedCyclicPow_equiv 𝔫 h4 (by decide : 1 ≤ 2) 0).trans
    (piFinTwoSqLinearEquiv (S ⧸ 𝔫) _)
  exact e4.trans <|
    ((coordEquivQuot (h0 0) h10).prodCongr
      ((coordEquivUnit (i := (1 : Fin (2 ^ 2))) (k := 0) (by rw [h0 1, h11])).prodCongr
        (((coordEquivUnit (i := (2 : Fin (2 ^ 2))) (k := 0) (by rw [h0 2, h12])).prodCongr
          (coordEquivUnit (i := (3 : Fin (2 ^ 2))) (k := 0) (by rw [h0 3, h13]))).trans
            (dropUnitRight _ _)) |>.trans (dropUnitRight _ _))).trans (dropUnitRight _ _)

/-- Explicit $(S/\mathfrak{n})$-linear equivalence
$\Theta^1 / \Theta^2 \simeq_{\mathrm{lin}} \mathfrak{n}/\mathfrak{n}^2 \times S/\mathfrak{n}$ for
$C_4$ when $(4 : S) = 0$. -/
noncomputable def relAugIdeal_stepQuot_presentedCyclic_one_equiv {S : Type*} [CommRing S]
    (𝔫 : Ideal S) (h4 : (4 : S) = 0) :
    idealStepQuot (S := S) (relAugIdeal PresentedCyclic 𝔫) 1 ≃ₗ[S ⧸ 𝔫]
      (idealStepQuot (S := S) 𝔫 1 × (S ⧸ 𝔫)) := by
  obtain ⟨_, h10, h11, h12, h13, h20, h21, h22, h23, _⟩ := coeff2_eval 𝔫
  have e4 := (relAugIdeal_stepQuot_presentedCyclicPow_equiv 𝔫 h4 (by decide : 1 ≤ 2) 1).trans
    (piFinTwoSqLinearEquiv (S ⧸ 𝔫) _)
  exact e4.trans <| (coordEquivIdealStepQuot (r := 1) (by rw [pow_one]; exact h10) h20).prodCongr <|
    ((coordEquivQuot h11 h21).prodCongr
      (((coordEquivUnit (i := (2 : Fin (2 ^ 2))) (k := 1) (by rw [h12, h22])).prodCongr
        (coordEquivUnit (i := (3 : Fin (2 ^ 2))) (k := 1) (by rw [h13, h23]))).trans
          (dropUnitRight _ _))).trans (dropUnitRight _ _)

/-- Explicit $(S/\mathfrak{n})$-linear equivalence
$\Theta^2 / \Theta^3 \simeq_{\mathrm{lin}} \mathfrak{n}^2/\mathfrak{n}^3 \times
\mathfrak{n}/\mathfrak{n}^2 \times S/\mathfrak{n}$ for $C_4$ when $(4 : S) = 0$ and
$2 \in \mathfrak{n}$. -/
noncomputable def relAugIdeal_stepQuot_presentedCyclic_two_equiv {S : Type*} [CommRing S]
    (𝔫 : Ideal S) (h4 : (4 : S) = 0) (h2 : (2 : S) ∈ 𝔫) :
    idealStepQuot (S := S) (relAugIdeal PresentedCyclic 𝔫) 2 ≃ₗ[S ⧸ 𝔫]
      (idealStepQuot (S := S) 𝔫 2 × idealStepQuot (S := S) 𝔫 1 × (S ⧸ 𝔫)) := by
  obtain ⟨_, _, _, _, _, h20, h21, h22, h23, h30, h31, h32, h33, _⟩ := coeff2_eval 𝔫
  have e4 := (relAugIdeal_stepQuot_presentedCyclicPow_equiv 𝔫 h4 (by decide : 1 ≤ 2) 2).trans
    (piFinTwoSqLinearEquiv (S ⧸ 𝔫) _)
  exact e4.trans <| (coordEquivIdealStepQuot (r := 2) h20 h30).prodCongr <|
    (coordEquivIdealStepQuot (r := 1) (by rw [pow_one]; exact h21) h31).prodCongr <|
      ((coordEquivQuot h22 (h32.trans (sup_span_two_eq_of_mem h2))).prodCongr
        (coordEquivUnit (i := (3 : Fin (2 ^ 2))) (k := 2) (by rw [h23, h33]))).trans
          (dropUnitRight _ _)

/-- Explicit $(S/\mathfrak{n})$-linear equivalence
$\Theta^3 / \Theta^4 \simeq_{\mathrm{lin}} \mathfrak{n}^3/\mathfrak{n}^4 \times
\mathfrak{n}^2/\mathfrak{n}^3 \times \mathfrak{n}/(\mathfrak{n}^2 + 2S) \times S/\mathfrak{n}$ for
$C_4$ when $(4 : S) = 0$ and $2 \in \mathfrak{n}$. -/
noncomputable def relAugIdeal_stepQuot_presentedCyclic_three_equiv {S : Type*} [CommRing S]
    (𝔫 : Ideal S) (h4 : (4 : S) = 0) (h2 : (2 : S) ∈ 𝔫) :
    idealStepQuot (S := S) (relAugIdeal PresentedCyclic 𝔫) 3 ≃ₗ[S ⧸ 𝔫]
      (idealStepQuot (S := S) 𝔫 3 × idealStepQuot (S := S) 𝔫 2 ×
        idealSubquot 𝔫 (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) × (S ⧸ 𝔫)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h30, h31, h32, h33, h40, h41, h42, h43, _⟩ := coeff2_eval 𝔫
  have e4 := (relAugIdeal_stepQuot_presentedCyclicPow_equiv 𝔫 h4 (by decide : 1 ≤ 2) 3).trans
    (piFinTwoSqLinearEquiv (S ⧸ 𝔫) _)
  have e2 : cyclicPowStepCoord 𝔫 2 3 2 ≃ₗ[S ⧸ 𝔫]
      idealSubquot 𝔫 (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) :=
    coordEquivSubquot (by rw [← sq]; exact le_sup_left)
      (h32.trans (sup_span_two_eq_of_mem h2)) h42
  exact e4.trans ((coordEquivIdealStepQuot (r := 3) h30 h40).prodCongr
    ((coordEquivIdealStepQuot (r := 2) h31 h41).prodCongr
      (e2.prodCongr (coordEquivQuot h33 (h43.trans (sup_span_two_eq_of_mem h2))))))

/-- Explicit $(S/\mathfrak{n})$-linear equivalence
$\Theta^4 / \Theta^5 \simeq_{\mathrm{lin}} \mathfrak{n}^4/\mathfrak{n}^5 \times
\mathfrak{n}^3/\mathfrak{n}^4 \times (\mathfrak{n}^2 + 2S)/(\mathfrak{n}^3 + 2\mathfrak{n}) \times
\mathfrak{n}/(\mathfrak{n}^2 + 2S)$ for $C_4$ when $(4 : S) = 0$ and $2 \in \mathfrak{n}$. -/
noncomputable def relAugIdeal_stepQuot_presentedCyclic_four_equiv {S : Type*} [CommRing S]
    (𝔫 : Ideal S) (h4 : (4 : S) = 0) (h2 : (2 : S) ∈ 𝔫) :
    idealStepQuot (S := S) (relAugIdeal PresentedCyclic 𝔫) 4 ≃ₗ[S ⧸ 𝔫]
      (idealStepQuot (S := S) 𝔫 4 × idealStepQuot (S := S) 𝔫 3 ×
        idealSubquot (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) (𝔫 ^ 3 ⊔ Ideal.span {(2 : S)} * 𝔫) ×
        idealSubquot 𝔫 (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)})) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h40, h41, h42, h43, h50, h51, h52, h53⟩ :=
    coeff2_eval 𝔫
  have e4 := (relAugIdeal_stepQuot_presentedCyclicPow_equiv 𝔫 h4 (by decide : 1 ≤ 2) 4).trans
    (piFinTwoSqLinearEquiv (S ⧸ 𝔫) _)
  have e2 : cyclicPowStepCoord 𝔫 2 4 2 ≃ₗ[S ⧸ 𝔫]
      idealSubquot (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) (𝔫 ^ 3 ⊔ Ideal.span {(2 : S)} * 𝔫) :=
    coordEquivSubquot
      (by rw [Ideal.mul_sup, ← pow_succ', mul_comm 𝔫 (Ideal.span {(2 : S)})]) h42 h52
  have e3 : cyclicPowStepCoord 𝔫 2 4 3 ≃ₗ[S ⧸ 𝔫]
      idealSubquot 𝔫 (𝔫 ^ 2 ⊔ Ideal.span {(2 : S)}) :=
    coordEquivSubquot (by rw [← sq]; exact le_sup_left)
      (h43.trans (sup_span_two_eq_of_mem h2)) h53
  exact e4.trans ((coordEquivIdealStepQuot (r := 4) h40 h50).prodCongr
    ((coordEquivIdealStepQuot (r := 3) h41 h51).prodCongr (e2.prodCongr e3)))

end ExampleC4

end Papers.arxiv_2508_14169
