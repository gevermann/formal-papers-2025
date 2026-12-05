module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizar El Idrissi, Hicham Zoubeir,
   "Probability measure annihilating all finite-dimensional subspaces", arXiv:2512.21664v4,
   https://arxiv.org/abs/2512.21664. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.NumberTheory.Bertrand
import Mathlib.Topology.Order.Basic

/-!
# Prime-Indexed Product Families on `(0, 1)`

Formalizes the prime-indexed sequences `e_j(t)` and `f_j(t)`, the almost-disjoint sets
`N_t = { f_j(t) | j ≥ 1 }`, the countable discontinuity locus `S = { p^(-1/i) }`, fiber intervals,
continuity on `(0, 1) \ S`, Borel measurability, and boundary stabilization limits from Section 2
and Appendix A of `arXiv:2512.21664v4`.

## Main declarations

- `nextPrime`: smallest prime strictly larger than a given natural number.
- `primeFactorSeq`: sequence `e_j(t)` of largest primes `≤ t^(-j)` (defaulting to `2`).
- `primeProdSeq`: cumulative prime product `f_j(t) = ∏_{i=1}^j e_i(t)`.
- `primeProdSet`: range `N_t = { f_j(t) | j ≥ 1 } ⊆ ℕ`.
- `discontinuitySet`: countable set `S = { p^(-1/i) | p prime, i ≥ 1 } ⊆ (0, 1)`.
- `primeFactorSeq_eq_of_primeProdSeq_eq`: equality of indices and factors from
  `f_u(t) = f_v(t')` on `(0, 1)`.
- `primeProdSet_infinite`, `primeProdSet_inter_finite`, `injOn_primeProdSet`: infinite,
  almost-disjoint, and injectivity properties of `N_t`.
- `measurable_primeFactorSeq`, `measurable_primeProdSeq`: Borel measurability on `ℝ`.
- `isAlmostDisjointFamily_primeProdSet`: `Topology.IsAlmostDisjointFamily` for `{ N_t }`.
- `tendsto_primeFactorSeq_nhdsGT_zero`, `tendsto_primeProdSeq_nhdsGT_zero`,
  `tendsto_primeFactorSeq_atTop`, `tendsto_primeProdSeq_atTop`,
  `tendsto_primeFactorSeq_of_inv_pow_atTop`, `tendsto_primeProdSeq_of_inv_pow_atTop`:
  divergence to `+∞`.
- `continuousAt_primeFactorSeq`, `continuousAt_primeProdSeq`: continuity on `(0, 1) \ S`.
- `eventuallyEq_primeFactorSeq_at_half`, `eventuallyEq_primeProdSeq_at_half`:
  stabilization at `1 / 2`.

## Source correspondence

- `article.tex:146-187` (Section 2: `e_j`, `f_j`, `N_t`, `S`, fibers, continuity).
- `article.tex:209-231` (Appendix A: one-sided limits of `f_u(t)` at `0^+`, `1^-`, `(t^*)^-`,
  `(t^*)^+`).

## Formalization notes

- `primeProdSet_inter_finite` proves finiteness of `N_t ∩ N_{t'}` elementarily via Bertrand's
  postulate (`nextPrime_le_two_mul`) rather than Baker-Harman-Pintz (`article.tex:165-175`),
  keeping the proof under standard Lean axioms without megatheorem axioms.
- At `article.tex:182-184` (`p = 2`), the fiber in `(0, 1)` is `Ioo (3^(-1/i)) 1`, not
  `Ioc (3^(-1/i)) (2^(-1/i))`; the `v4` addition `2_{succ} := ∞` still produces `(0, 2^(-1/i)]`
  instead of `(3^(-1/i), 1)`.
- At `article.tex:185` (`t* ∈ (0, 1) \ S`, `p = e_i(t*) > 2`), the fiber in `(0, 1)` remains
  `Ioc ((nextPrime p)^(-1/i)) (p^(-1/i))`; the open-interval equality holds on `(0, 1) \ S`.
- At `article.tex:229`, `f_u(t*)^- < f_u(t*)` fails at `t* = 1 / 2 ∈ S`.
-/

namespace Papers.arxiv_2512_21664

open Filter MeasureTheory Set Topology

public section

/-- The smallest prime number strictly greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

/-- `nextPrime p` is always prime. -/
theorem nextPrime_prime (p : ℕ) : Nat.Prime (nextPrime p) :=
  (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).2

/-- `nextPrime p` is strictly greater than `p`. -/
theorem lt_nextPrime (p : ℕ) : p < nextPrime p :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (p + 1))).1

/-- Any prime strictly greater than `p` is at least `nextPrime p`. -/
theorem nextPrime_le_of_prime_of_lt {p q : ℕ} (hq : Nat.Prime q) (hpq : p < q) :
    nextPrime p ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨Nat.succ_le_of_lt hpq, hq⟩

/-- Bertrand's postulate bound: `nextPrime p ≤ 2 * p` for every nonzero `p`. -/
theorem nextPrime_le_two_mul {p : ℕ} (hp : p ≠ 0) : nextPrime p ≤ 2 * p := by
  rcases Nat.exists_prime_lt_and_le_two_mul p hp with ⟨q, hq, hpq, hq2p⟩
  exact (nextPrime_le_of_prime_of_lt hq hpq).trans hq2p

@[simp]
theorem nextPrime_two : nextPrime 2 = 3 := by
  apply le_antisymm
  · exact nextPrime_le_of_prime_of_lt Nat.prime_three (by decide)
  · exact Nat.succ_le_of_lt (lt_nextPrime 2)

/-- For `j ≥ 1` and `t ∈ ℝ`, `primeFactorSeq j t` is the largest prime `≤ t^(-j)` when
`2 ≤ t^(-j)`, and `2` otherwise (also defaulting to `2` when `j = 0`). -/
noncomputable def primeFactorSeq (j : ℕ) (t : ℝ) : ℕ :=
  if 1 ≤ j ∧ 2 ≤ (t ^ j)⁻¹ then Nat.findGreatest Nat.Prime ⌊(t ^ j)⁻¹⌋₊ else 2

@[simp]
theorem primeFactorSeq_zero (t : ℝ) : primeFactorSeq 0 t = 2 := by
  simp [primeFactorSeq]

theorem primeFactorSeq_of_lt_two {j : ℕ} {t : ℝ} (ht : (t ^ j)⁻¹ < 2) :
    primeFactorSeq j t = 2 := by
  simp [primeFactorSeq, not_le.mpr ht]

theorem primeFactorSeq_of_two_le {j : ℕ} {t : ℝ} (hj : 1 ≤ j) (ht : 2 ≤ (t ^ j)⁻¹) :
    primeFactorSeq j t = Nat.findGreatest Nat.Prime ⌊(t ^ j)⁻¹⌋₊ := by
  simp [primeFactorSeq, hj, ht]

/-- Every value `primeFactorSeq j t` is a prime number. -/
theorem primeFactorSeq_prime (j : ℕ) (t : ℝ) : Nat.Prime (primeFactorSeq j t) := by
  unfold primeFactorSeq
  split_ifs with h
  · have hfloor : 2 ≤ ⌊(t ^ j)⁻¹⌋₊ := Nat.le_floor h.2
    exact Nat.findGreatest_spec hfloor Nat.prime_two
  · exact Nat.prime_two

/-- Every value `primeFactorSeq j t` is at least `2`. -/
theorem two_le_primeFactorSeq (j : ℕ) (t : ℝ) : 2 ≤ primeFactorSeq j t :=
  (primeFactorSeq_prime j t).two_le

/-- When `1 ≤ j` and `2 ≤ t^(-j)`, `primeFactorSeq j t ≤ t^(-j)`. -/
theorem primeFactorSeq_le_inv_pow {j : ℕ} {t : ℝ} (hj : 1 ≤ j) (ht : 2 ≤ (t ^ j)⁻¹) :
    (primeFactorSeq j t : ℝ) ≤ (t ^ j)⁻¹ := by
  rw [primeFactorSeq_of_two_le hj ht]
  have h1 : (Nat.findGreatest Nat.Prime ⌊(t ^ j)⁻¹⌋₊ : ℝ) ≤ (⌊(t ^ j)⁻¹⌋₊ : ℝ) :=
    Nat.cast_le.mpr (Nat.findGreatest_le _)
  have h2 : (⌊(t ^ j)⁻¹⌋₊ : ℝ) ≤ (t ^ j)⁻¹ := Nat.floor_le (by linarith)
  exact h1.trans h2

/-- Any prime `p ≤ t^(-j)` satisfies `p ≤ primeFactorSeq j t` for `1 ≤ j`. -/
theorem le_primeFactorSeq {j p : ℕ} {t : ℝ} (hj : 1 ≤ j) (hp : Nat.Prime p)
    (hpt : (p : ℝ) ≤ (t ^ j)⁻¹) : p ≤ primeFactorSeq j t := by
  have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le
  have ht2 : 2 ≤ (t ^ j)⁻¹ := hp2.trans hpt
  rw [primeFactorSeq_of_two_le hj ht2]
  exact Nat.le_findGreatest (Nat.le_floor hpt) hp

/-- For `1 ≤ j`, `t^(-j) < nextPrime (primeFactorSeq j t)`. -/
theorem inv_pow_lt_nextPrime_primeFactorSeq {j : ℕ} {t : ℝ} (hj : 1 ≤ j) :
    (t ^ j)⁻¹ < (nextPrime (primeFactorSeq j t) : ℝ) := by
  by_contra! hle
  have hle' := le_primeFactorSeq hj (nextPrime_prime (primeFactorSeq j t)) hle
  exact Nat.not_lt_of_ge hle' (lt_nextPrime _)

/-- For `t ∈ (0, 1)`, `j ↦ primeFactorSeq j t` is nondecreasing on `j ≥ 1`. -/
theorem primeFactorSeq_mono_index {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hj : j₁ ≤ j₂) : primeFactorSeq j₁ t ≤ primeFactorSeq j₂ t := by
  by_cases ht2 : 2 ≤ (t ^ j₁)⁻¹
  · have hpow : t ^ j₂ ≤ t ^ j₁ := pow_le_pow_of_le_one ht0.le ht1.le hj
    have hinv : (t ^ j₁)⁻¹ ≤ (t ^ j₂)⁻¹ :=
      inv_anti₀ (pow_pos ht0 j₂) hpow
    exact le_primeFactorSeq (hj₁.trans hj) (primeFactorSeq_prime j₁ t)
      ((primeFactorSeq_le_inv_pow hj₁ ht2).trans hinv)
  · push Not at ht2
    rw [primeFactorSeq_of_lt_two ht2]
    exact two_le_primeFactorSeq j₂ t

/-- For `0 < t₁ ≤ t₂` and `1 ≤ j`, `primeFactorSeq j t₂ ≤ primeFactorSeq j t₁`. -/
theorem primeFactorSeq_anti_param {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) {j : ℕ}
    (hj : 1 ≤ j) : primeFactorSeq j t₂ ≤ primeFactorSeq j t₁ := by
  by_cases h2 : 2 ≤ (t₂ ^ j)⁻¹
  · have hpow : t₁ ^ j ≤ t₂ ^ j := pow_le_pow_left₀ ht₁.le ht j
    have hinv : (t₂ ^ j)⁻¹ ≤ (t₁ ^ j)⁻¹ :=
      inv_anti₀ (pow_pos ht₁ j) hpow
    exact le_primeFactorSeq hj (primeFactorSeq_prime j t₂)
      ((primeFactorSeq_le_inv_pow hj h2).trans hinv)
  · push Not at h2
    rw [primeFactorSeq_of_lt_two h2]
    exact two_le_primeFactorSeq j t₁

/-- Cumulative product `f_j(t) = ∏_{i=1}^j e_i(t)`. -/
noncomputable def primeProdSeq (j : ℕ) (t : ℝ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 j, primeFactorSeq i t

@[simp]
theorem primeProdSeq_zero (t : ℝ) : primeProdSeq 0 t = 1 := by
  simp [primeProdSeq]

theorem primeProdSeq_succ (j : ℕ) (t : ℝ) :
    primeProdSeq (j + 1) t = primeProdSeq j t * primeFactorSeq (j + 1) t := by
  unfold primeProdSeq
  rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le j))]

theorem primeProdSeq_pos (j : ℕ) (t : ℝ) : 0 < primeProdSeq j t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [primeProdSeq_succ]
    exact Nat.mul_pos ih (primeFactorSeq_prime (j + 1) t).pos

/-- `2 ^ j ≤ primeProdSeq j t` for all `j` and `t`. -/
theorem two_pow_le_primeProdSeq (j : ℕ) (t : ℝ) : 2 ^ j ≤ primeProdSeq j t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [primeProdSeq_succ, pow_succ]
    exact Nat.mul_le_mul ih (two_le_primeFactorSeq (j + 1) t)

/-- `j ↦ primeProdSeq j t` is strictly increasing for all `t`. -/
theorem primeProdSeq_strictMono (t : ℝ) : StrictMono (fun j ↦ primeProdSeq j t) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [primeProdSeq_succ]
  exact lt_mul_of_one_lt_right (primeProdSeq_pos j t)
    (lt_of_lt_of_le (by decide : 1 < 2) (two_le_primeFactorSeq (j + 1) t))

/-- For `0 < t₁ ≤ t₂`, `primeProdSeq j t₂ ≤ primeProdSeq j t₁`. -/
theorem primeProdSeq_anti_param {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht : t₁ ≤ t₂) (j : ℕ) :
    primeProdSeq j t₂ ≤ primeProdSeq j t₁ := by
  unfold primeProdSeq
  exact Finset.prod_le_prod fun i hi ↦
    primeFactorSeq_anti_param ht₁ ht (Finset.mem_Icc.mp hi).1

/-- The set `N_t = { f_j(t) | j ≥ 1 } ⊆ ℕ`. -/
def primeProdSet (t : ℝ) : Set ℕ :=
  { m | ∃ j ≥ 1, primeProdSeq j t = m }

@[simp]
theorem mem_primeProdSet_iff {t : ℝ} {m : ℕ} :
    m ∈ primeProdSet t ↔ ∃ j ≥ 1, primeProdSeq j t = m :=
  Iff.rfl

theorem primeProdSeq_mem_primeProdSet {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    primeProdSeq j t ∈ primeProdSet t :=
  ⟨j, hj, rfl⟩

/-- Every element of `N_t` is at least `2`. -/
theorem two_le_of_mem_primeProdSet {t : ℝ} {m : ℕ} (hm : m ∈ primeProdSet t) : 2 ≤ m := by
  rcases hm with ⟨j, hj, rfl⟩
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    _ ≤ primeProdSeq j t := two_pow_le_primeProdSeq j t

/-- `N_t` is infinite for every `t : ℝ`. -/
theorem primeProdSet_infinite (t : ℝ) : (primeProdSet t).Infinite := by
  have hinj : Function.Injective (fun n : ℕ ↦ primeProdSeq (n + 1) t) := fun a b hab ↦
    Nat.succ.inj ((primeProdSeq_strictMono t).injective hab)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩

/-- The prime-factorization length of `primeProdSeq j t` is `j`. -/
theorem length_primeFactorsList_primeProdSeq (j : ℕ) (t : ℝ) :
    (primeProdSeq j t).primeFactorsList.length = j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [primeProdSeq_succ]
    have hp := primeFactorSeq_prime (j + 1) t
    have hperm := Nat.perm_primeFactorsList_mul (primeProdSeq_pos j t).ne' hp.ne_zero
    rw [hperm.length_eq, List.length_append, ih, Nat.primeFactorsList_prime hp,
      List.length_singleton]

/-- If `primeProdSeq u t = primeProdSeq v t'`, then `u = v` by unique prime factorization. -/
theorem primeProdSeq_eq_imp_index_eq {u v : ℕ} {t t' : ℝ}
    (h : primeProdSeq u t = primeProdSeq v t') : u = v := by
  rw [← length_primeFactorsList_primeProdSeq u t, h, length_primeFactorsList_primeProdSeq v t']

/-- If `primeProdSeq u t = primeProdSeq v t'` with `t, t' ∈ (0, 1)`, then `u = v` and
`primeFactorSeq i t = primeFactorSeq i t'` for all `1 ≤ i ≤ u`. -/
theorem primeFactorSeq_eq_of_primeProdSeq_eq {u v : ℕ} {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (h : primeProdSeq u t = primeProdSeq v t') :
    u = v ∧ ∀ i : ℕ, 1 ≤ i → i ≤ u → primeFactorSeq i t = primeFactorSeq i t' := by
  have huv : u = v := primeProdSeq_eq_imp_index_eq h
  subst huv
  refine ⟨rfl, fun i hi1 hiu ↦ ?_⟩
  have hprod : ∀ s : ℝ, (List.ofFn (fun k : Fin u ↦ primeFactorSeq (k.1 + 1) s)).prod =
      primeProdSeq u s := by
    intro s
    rw [List.prod_ofFn, Fin.prod_univ_eq_prod_range (fun n : ℕ ↦ primeFactorSeq (n + 1) s) u]
    suffices hgen :
        ∀ n : ℕ, ∏ k ∈ Finset.range n, primeFactorSeq (k + 1) s = primeProdSeq n s from
      hgen u
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, primeProdSeq_succ]
  have hprime : ∀ (s : ℝ) (p : ℕ),
      p ∈ List.ofFn (fun k : Fin u ↦ primeFactorSeq (k.1 + 1) s) → Nat.Prime p := by
    intro s p hp
    rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact primeFactorSeq_prime (k.1 + 1) s
  have hsorted : ∀ {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      (List.ofFn (fun k : Fin u ↦ primeFactorSeq (k.1 + 1) s)).SortedLE := by
    intro s hs
    exact List.Pairwise.sortedLE (List.pairwise_ofFn.mpr fun a b hab ↦
      primeFactorSeq_mono_index hs.1 hs.2 (Nat.le_add_left 1 a.1)
        (Nat.add_le_add_right hab.le 1))
  have hperm1 := Nat.primeFactorsList_unique (hprod t) (hprime t)
  have hperm2 := Nat.primeFactorsList_unique ((hprod t').trans h.symm) (hprime t')
  have heq_list : List.ofFn (fun k : Fin u ↦ primeFactorSeq (k.1 + 1) t) =
      List.ofFn (fun k : Fin u ↦ primeFactorSeq (k.1 + 1) t') :=
    (hperm1.trans hperm2.symm).eq_of_sortedLE (hsorted ht) (hsorted ht')
  have hfn : primeFactorSeq (i - 1 + 1) t = primeFactorSeq (i - 1 + 1) t' :=
    congrFun (List.ofFn_inj.mp heq_list) ⟨i - 1, by omega⟩
  rwa [Nat.sub_add_cancel hi1] at hfn

private lemma primeProdSet_inter_finite_of_lt {t t' : ℝ} (ht0 : 0 < t) (htt' : t < t')
    (ht'1 : t' < 1) : (primeProdSet t ∩ primeProdSet t').Finite := by
  have hr : 1 < t' / t := (one_lt_div ht0).mpr htt'
  obtain ⟨V₁, hV₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop 2)
  have hinv_tendsto : Tendsto (fun v : ℕ ↦ (t' ^ v)⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_pow_atTop_nhds_zero_of_lt_one (ht0.trans htt').le ht'1)
        (Eventually.of_forall fun v ↦ pow_pos (ht0.trans htt') v))
  obtain ⟨V₂, hV₂⟩ := Filter.eventually_atTop.mp (hinv_tendsto.eventually_ge_atTop 2)
  let V := max V₁ V₂ + 1
  refine ((Finset.Icc 1 V).image (fun v ↦ primeProdSeq v t')).finite_toSet.subset ?_
  rintro m ⟨⟨u, hu, rfl⟩, ⟨v, _, hmv⟩⟩
  have huv : u = v := primeProdSeq_eq_imp_index_eq hmv.symm
  subst huv
  rw [Finset.coe_image, Set.mem_image]
  refine ⟨u, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hu, ?_⟩), hmv⟩
  by_contra! hgt
  have hVu : V ≤ u := hgt.le
  have hv₁ : V₁ ≤ u := (le_max_left V₁ V₂).trans ((Nat.le_add_right _ 1).trans hVu)
  have hv₂ : V₂ ≤ u := (le_max_right V₁ V₂).trans ((Nat.le_add_right _ 1).trans hVu)
  have h2lt : (2 : ℝ) < (t' / t) ^ u := hV₁ u hv₁
  have h2le : (2 : ℝ) ≤ (t' ^ u)⁻¹ := hV₂ u hv₂
  set p := primeFactorSeq u t'
  have hp_prime : Nat.Prime p := primeFactorSeq_prime u t'
  have hp_le : (p : ℝ) ≤ (t' ^ u)⁻¹ := primeFactorSeq_le_inv_pow hu h2le
  have hnext_le : (nextPrime p : ℝ) ≤ (2 * p : ℕ) :=
    Nat.cast_le.mpr (nextPrime_le_two_mul hp_prime.ne_zero)
  have ht'_pos : 0 < t' := ht0.trans htt'
  have hnext_lt_inv : (nextPrime p : ℝ) < (t ^ u)⁻¹ := by
    have hmul : (2 : ℝ) * (t' ^ u)⁻¹ < (t' / t) ^ u * (t' ^ u)⁻¹ :=
      mul_lt_mul_of_pos_right h2lt (inv_pos.mpr (pow_pos ht'_pos u))
    have hpow_eq : (t' / t) ^ u * (t' ^ u)⁻¹ = (t ^ u)⁻¹ := by
      rw [div_pow]
      field_simp [ht'_pos.ne', ht0.ne']
    calc
      (nextPrime p : ℝ) ≤ (2 * p : ℕ) := hnext_le
      _ = 2 * (p : ℝ) := by push_cast; ring
      _ ≤ 2 * (t' ^ u)⁻¹ := by linarith
      _ < (t' / t) ^ u * (t' ^ u)⁻¹ := hmul
      _ = (t ^ u)⁻¹ := hpow_eq
  have he_gt : primeFactorSeq u t' < primeFactorSeq u t :=
    lt_of_lt_of_le (lt_nextPrime p)
      (le_primeFactorSeq hu (nextPrime_prime p) hnext_lt_inv.le)
  have hf_lt : primeProdSeq u t' < primeProdSeq u t := by
    obtain ⟨k, rfl⟩ : ∃ k, u = k + 1 := ⟨u - 1, (Nat.sub_add_cancel hu).symm⟩
    rw [primeProdSeq_succ, primeProdSeq_succ]
    exact Nat.mul_lt_mul_of_le_of_lt' (primeProdSeq_anti_param ht0 htt'.le k) he_gt
      (primeProdSeq_pos k t')
  exact hf_lt.ne hmv

/-- For any two distinct `t, t' ∈ (0, 1)`, `N_t ∩ N_{t'}` is finite. -/
theorem primeProdSet_inter_finite {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (hne : t ≠ t') :
    (primeProdSet t ∩ primeProdSet t').Finite := by
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · exact primeProdSet_inter_finite_of_lt ht.1 hlt ht'.2
  · exact (hne rfl).elim
  · rw [Set.inter_comm]
    exact primeProdSet_inter_finite_of_lt ht'.1 hgt ht.2

/-- The family `t ↦ N_t` is injective on `(0, 1)`. -/
theorem injOn_primeProdSet : Set.InjOn primeProdSet (Ioo (0 : ℝ) 1) := by
  intro t ht t' ht' heq
  by_contra hne
  have hfin := primeProdSet_inter_finite ht ht' hne
  rw [heq, Set.inter_self] at hfin
  exact primeProdSet_infinite t' hfin

/-- The countable set `S = { p^(-1/i) | p prime, i ≥ 1 } ⊆ (0, 1)` of jump points. -/
def discontinuitySet : Set ℝ :=
  { t | ∃ p i : ℕ, Nat.Prime p ∧ 1 ≤ i ∧ t = (p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) }

theorem mem_discontinuitySet_iff {t : ℝ} :
    t ∈ discontinuitySet ↔
      ∃ p i : ℕ, Nat.Prime p ∧ 1 ≤ i ∧ t = (p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) :=
  Iff.rfl

/-- Every point of `discontinuitySet` lies in `(0, 1)`. -/
theorem discontinuitySet_subset_Ioo : discontinuitySet ⊆ Ioo (0 : ℝ) 1 := by
  rintro t ⟨p, i, hp, hi, rfl⟩
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hp1) _, ?_⟩
  rw [neg_div, Real.rpow_neg (zero_le_one.trans hp1.le)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 (one_div_pos.mpr hi0))

/-- `discontinuitySet` is countable. -/
theorem countable_discontinuitySet : discontinuitySet.Countable := by
  have hsub : discontinuitySet ⊆
      Set.range (fun q : ℕ × ℕ ↦ (q.1 : ℝ) ^ (-(1 : ℝ) / (q.2 : ℝ))) := by
    rintro t ⟨p, i, _, _, rfl⟩
    exact ⟨⟨p, i⟩, rfl⟩
  exact (Set.countable_range _).mono hsub

private lemma pow_le_iff_rpow_le {t c : ℝ} {i : ℕ} (ht0 : 0 < t) (hc0 : 0 < c) (hi : 1 ≤ i) :
    t ^ i ≤ c ↔ t ≤ c ^ ((1 : ℝ) / (i : ℝ)) := by
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  constructor
  · intro h
    have h1 := Real.rpow_le_rpow (pow_nonneg ht0.le i) h (one_div_nonneg.mpr hi0.le)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, mul_one_div_cancel hi0.ne',
      Real.rpow_one] at h1
    exact h1
  · intro h
    have h1 := Real.rpow_le_rpow ht0.le h hi0.le
    rw [← Real.rpow_mul hc0.le, one_div_mul_cancel hi0.ne', Real.rpow_one,
      Real.rpow_natCast] at h1
    exact h1

private lemma inv_rpow_eq_rpow_neg {x : ℝ} (hx : 0 ≤ x) {i : ℕ} :
    (x⁻¹) ^ ((1 : ℝ) / (i : ℝ)) = x ^ (-(1 : ℝ) / (i : ℝ)) := by
  rw [Real.inv_rpow hx, ← Real.rpow_neg hx, neg_div]

/-- For an odd prime `p > 2` and `i ≥ 1`, the fiber of `{p}` in `(0, 1)` under `primeFactorSeq i`
is the half-open interval `((nextPrime p)^(-1/i), p^(-1/i)]`. -/
theorem preimage_primeFactorSeq_odd_prime {p i : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hi : 1 ≤ i) :
    Ioo (0 : ℝ) 1 ∩ (primeFactorSeq i) ⁻¹' {p} =
      Ioc ((nextPrime p : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) ((p : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hnext_pos : (0 : ℝ) < nextPrime p := Nat.cast_pos.mpr (nextPrime_prime p).pos
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  ext t
  simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_singleton_iff, mem_Ioc]
  constructor
  · rintro ⟨⟨ht0, _⟩, hpeq⟩
    have h2 : 2 ≤ (t ^ i)⁻¹ := by
      by_contra! hlt
      rw [primeFactorSeq_of_lt_two hlt] at hpeq
      omega
    have hle1 : (p : ℝ) ≤ (t ^ i)⁻¹ := by
      rw [← hpeq]
      exact primeFactorSeq_le_inv_pow hi h2
    have hlt1 : (t ^ i)⁻¹ < (nextPrime p : ℝ) := by
      rw [← hpeq]
      exact inv_pow_lt_nextPrime_primeFactorSeq hi
    have hpow_le : t ^ i ≤ (p : ℝ)⁻¹ := (le_inv_comm₀ hp_pos (pow_pos ht0 i)).mp hle1
    have hpow_gt : (nextPrime p : ℝ)⁻¹ < t ^ i := (inv_lt_comm₀ (pow_pos ht0 i) hnext_pos).mp hlt1
    rw [pow_le_iff_rpow_le ht0 (inv_pos.mpr hp_pos) hi, inv_rpow_eq_rpow_neg hp_pos.le] at hpow_le
    have hgt' : (nextPrime p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) < t := by
      have h1 := Real.rpow_lt_rpow (inv_nonneg.mpr hnext_pos.le) hpow_gt (one_div_pos.mpr hi0)
      rw [inv_rpow_eq_rpow_neg hnext_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
        mul_one_div_cancel hi0.ne', Real.rpow_one] at h1
      exact h1
    exact ⟨hgt', hpow_le⟩
  · rintro ⟨hgt, hle⟩
    have hnext_rpow_pos : 0 < (nextPrime p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) :=
      Real.rpow_pos_of_pos hnext_pos _
    have ht0 : 0 < t := hnext_rpow_pos.trans hgt
    have hp_lt1 : (p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg hp_pos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt)
        (one_div_pos.mpr hi0))
    have ht1 : t < 1 := hle.trans_lt hp_lt1
    have hle' : t ≤ ((p : ℝ)⁻¹) ^ ((1 : ℝ) / (i : ℝ)) := by rwa [inv_rpow_eq_rpow_neg hp_pos.le]
    have hpow_le : t ^ i ≤ (p : ℝ)⁻¹ := (pow_le_iff_rpow_le ht0 (inv_pos.mpr hp_pos) hi).mpr hle'
    have hgt' : ((nextPrime p : ℝ)⁻¹) ^ ((1 : ℝ) / (i : ℝ)) < t := by
      rwa [inv_rpow_eq_rpow_neg hnext_pos.le]
    have hpow_gt : (nextPrime p : ℝ)⁻¹ < t ^ i := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (inv_nonneg.mpr hnext_pos.le) _) hgt' hi0
      rw [← Real.rpow_mul (inv_nonneg.mpr hnext_pos.le), one_div_mul_cancel hi0.ne',
        Real.rpow_one, Real.rpow_natCast] at h1
      exact h1
    have hple : (p : ℝ) ≤ (t ^ i)⁻¹ := (le_inv_comm₀ (pow_pos ht0 i) hp_pos).mp hpow_le
    have hlt_next : (t ^ i)⁻¹ < (nextPrime p : ℝ) :=
      (inv_lt_comm₀ hnext_pos (pow_pos ht0 i)).mp hpow_gt
    have hp_le_e : p ≤ primeFactorSeq i t := le_primeFactorSeq hi hp hple
    have he_lt_next : primeFactorSeq i t < nextPrime p := by
      have h2 : 2 ≤ (t ^ i)⁻¹ := (Nat.cast_le.mpr hp.two_le).trans hple
      exact Nat.cast_lt.mp ((primeFactorSeq_le_inv_pow hi h2).trans_lt hlt_next)
    refine ⟨⟨ht0, ht1⟩, le_antisymm ?_ hp_le_e⟩
    by_contra! hlt
    exact Nat.not_lt_of_ge (nextPrime_le_of_prime_of_lt (primeFactorSeq_prime i t) hlt) he_lt_next

/-- For `p = 2` and `i ≥ 1`, the fiber of `{2}` in `(0, 1)` under `primeFactorSeq i`
is the open interval `(3^(-1/i), 1)`. -/
theorem preimage_primeFactorSeq_two {i : ℕ} (hi : 1 ≤ i) :
    Ioo (0 : ℝ) 1 ∩ (primeFactorSeq i) ⁻¹' {2} =
      Ioo ((3 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) 1 := by
  have h3_pos : (0 : ℝ) < 3 := by norm_num
  have hi0 : (0 : ℝ) < i := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  ext t
  simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, he2⟩
    refine ⟨?_, ht1⟩
    have hlt3 : (t ^ i)⁻¹ < 3 := by
      have h := inv_pow_lt_nextPrime_primeFactorSeq hi (t := t)
      rw [he2, nextPrime_two] at h
      exact_mod_cast h
    have hpow_gt : (3 : ℝ)⁻¹ < t ^ i := (inv_lt_comm₀ (pow_pos ht0 i) h3_pos).mp hlt3
    have h1 := Real.rpow_lt_rpow (inv_nonneg.mpr h3_pos.le) hpow_gt (one_div_pos.mpr hi0)
    rw [inv_rpow_eq_rpow_neg h3_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le,
      mul_one_div_cancel hi0.ne', Real.rpow_one] at h1
    exact h1
  · rintro ⟨hgt, ht1⟩
    have ht0 : 0 < t := (Real.rpow_pos_of_pos h3_pos _).trans hgt
    have hgt' : ((3 : ℝ)⁻¹) ^ ((1 : ℝ) / (i : ℝ)) < t := by
      rwa [inv_rpow_eq_rpow_neg h3_pos.le]
    have hpow_gt : (3 : ℝ)⁻¹ < t ^ i := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg (inv_nonneg.mpr h3_pos.le) _) hgt' hi0
      rw [← Real.rpow_mul (inv_nonneg.mpr h3_pos.le), one_div_mul_cancel hi0.ne',
        Real.rpow_one, Real.rpow_natCast] at h1
      exact h1
    have hlt3 : (t ^ i)⁻¹ < 3 := (inv_lt_comm₀ h3_pos (pow_pos ht0 i)).mp hpow_gt
    refine ⟨⟨ht0, ht1⟩, le_antisymm ?_ (two_le_primeFactorSeq i t)⟩
    by_cases h2 : 2 ≤ (t ^ i)⁻¹
    · have he_lt3 : (primeFactorSeq i t : ℝ) < 3 :=
        (primeFactorSeq_le_inv_pow hi h2).trans_lt hlt3
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp he_lt3)
    · push Not at h2
      rw [primeFactorSeq_of_lt_two h2]

/-- At any point `t* ∈ (0, 1) \ S`, each `primeFactorSeq i` is locally constant. -/
theorem eventuallyEq_primeFactorSeq_of_notMem_discontinuitySet {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) (i : ℕ) :
    primeFactorSeq i =ᶠ[𝓝 t] fun _ ↦ primeFactorSeq i t := by
  by_cases hi : i = 0
  · subst hi
    exact Eventually.of_forall fun s ↦ by simp
  · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    set p := primeFactorSeq i t
    have hp : Nat.Prime p := primeFactorSeq_prime i t
    by_cases hp2 : p = 2
    · have hmem : t ∈ Ioo ((3 : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) 1 := by
        rw [← preimage_primeFactorSeq_two hi1]
        exact ⟨ht.1, hp2⟩
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
      rw [← preimage_primeFactorSeq_two hi1] at hs
      exact hs.2.trans hp2.symm
    · have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hmem : t ∈ Ioc ((nextPrime p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
          ((p : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) := by
        rw [← preimage_primeFactorSeq_odd_prime hp hp_gt2 hi1]
        exact ⟨ht.1, rfl⟩
      have hne_right : t ≠ (p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) := fun heq ↦
        ht.2 ⟨p, i, hp, hi1, heq⟩
      have hmem_open : t ∈ Ioo ((nextPrime p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
          ((p : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 hne_right⟩
      filter_upwards [isOpen_Ioo.mem_nhds hmem_open] with s hs
      have hs' : s ∈ Ioc ((nextPrime p : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
          ((p : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) := ⟨hs.1, hs.2.le⟩
      rw [← preimage_primeFactorSeq_odd_prime hp hp_gt2 hi1] at hs'
      exact hs'.2

/-- At any point `t* ∈ (0, 1) \ S`, each `primeProdSeq u` is locally constant. -/
theorem eventuallyEq_primeProdSeq_of_notMem_discontinuitySet {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) (u : ℕ) :
    primeProdSeq u =ᶠ[𝓝 t] fun _ ↦ primeProdSeq u t := by
  have hall : ∀ᶠ s in 𝓝 t, ∀ i ∈ Finset.Icc 1 u,
      primeFactorSeq i s = primeFactorSeq i t :=
    (eventually_all_finset (Finset.Icc 1 u)).mpr fun i _ ↦
      eventuallyEq_primeFactorSeq_of_notMem_discontinuitySet ht i
  filter_upwards [hall] with s hs
  exact Finset.prod_congr rfl hs

/-- Each `primeFactorSeq i : ℝ → ℕ` is Borel measurable. -/
theorem measurable_primeFactorSeq (i : ℕ) : Measurable (primeFactorSeq i) := by
  have hinv : Measurable (fun t : ℝ ↦ (t ^ i)⁻¹) := (measurable_id.pow_const i).inv
  have hset : MeasurableSet {t : ℝ | 1 ≤ i ∧ 2 ≤ (t ^ i)⁻¹} := by
    by_cases hi : 1 ≤ i
    · simp only [hi, true_and]
      exact measurableSet_Ici.preimage hinv
    · simp [hi]
  have hfloor : Measurable (fun t : ℝ ↦ ⌊(t ^ i)⁻¹⌋₊) :=
    (Monotone.measurable (fun _ _ h ↦ Nat.floor_le_floor h)).comp hinv
  have hfind : Measurable (fun t : ℝ ↦ Nat.findGreatest Nat.Prime ⌊(t ^ i)⁻¹⌋₊) :=
    (measurable_of_countable _).comp hfloor
  exact Measurable.ite hset hfind measurable_const

/-- Each `primeProdSeq j : ℝ → ℕ` is Borel measurable. -/
theorem measurable_primeProdSeq (j : ℕ) : Measurable (primeProdSeq j) :=
  Finset.measurable_prod (Finset.Icc 1 j) fun i _ ↦ measurable_primeFactorSeq i

/-- `primeProdSeq 1 t` diverges to `+∞` as `t → 0⁺`. -/
theorem tendsto_primeProdSeq_one_nhdsGT_zero :
    Tendsto (primeProdSeq 1) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hp_pos)] with t ht
  have hle : (p : ℝ) ≤ (t ^ 1)⁻¹ := by
    rw [pow_one]
    exact (le_inv_comm₀ ht.1 hp_pos).mp ht.2.le
  have hple : p ≤ primeFactorSeq 1 t := le_primeFactorSeq le_rfl hp hle
  have heq : primeProdSeq 1 t = primeFactorSeq 1 t := by
    rw [← zero_add 1, primeProdSeq_succ, primeProdSeq_zero, one_mul]
  rw [heq]
  exact (le_max_left N 2).trans (hpN.trans hple)

/-- For every `u ≥ 1`, `primeProdSeq u t = 2 ^ u` for `t` sufficiently close to `1⁻`. -/
theorem eventuallyEq_primeProdSeq_nhdsLT_one {u : ℕ} (hu : 1 ≤ u) :
    ∀ᶠ t in nhdsWithin 1 (Iio 1), primeProdSeq u t = 2 ^ u := by
  have hu0 : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hu)
  set a : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (u : ℝ))
  have ha_lt1 : a < 1 := by
    dsimp [a]
    rw [neg_div, Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (one_div_pos.mpr hu0))
  filter_upwards [Ioo_mem_nhdsLT ha_lt1] with t ht
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ht0 : 0 < t := ha_pos.trans ht.1
  have htu_gt : (2 : ℝ)⁻¹ < t ^ u := by
    have h1 := Real.rpow_lt_rpow ha_pos.le ht.1 hu0
    have hexp : -(1 : ℝ) / (u : ℝ) * (u : ℝ) = -1 := by field_simp [hu0.ne']
    dsimp [a] at h1
    rw [← Real.rpow_mul (by norm_num), hexp, Real.rpow_neg_one, Real.rpow_natCast] at h1
    exact h1
  have hfactor2 : ∀ i ∈ Finset.Icc 1 u, primeFactorSeq i t = 2 := by
    intro i hi
    have hiu : i ≤ u := (Finset.mem_Icc.mp hi).2
    have hti_gt : (2 : ℝ)⁻¹ < t ^ i := htu_gt.trans_le (pow_le_pow_of_le_one ht0.le ht.2.le hiu)
    have hinv_lt : (t ^ i)⁻¹ < 2 := by
      have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2⁻¹) hti_gt
      simpa using h
    exact primeFactorSeq_of_lt_two hinv_lt
  unfold primeProdSeq
  rw [Finset.prod_congr rfl hfactor2, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- For every `t* ∈ (0, 1)` and `u : ℕ`, `primeProdSeq u` is left-continuous at `t*`. -/
theorem eventuallyEq_primeProdSeq_nhdsLE {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℕ) :
    ∀ᶠ s in nhdsWithin t (Iic t), primeProdSeq u s = primeProdSeq u t := by
  have hall : ∀ᶠ s in nhdsWithin t (Iic t), ∀ i ∈ Finset.Icc 1 u,
      primeFactorSeq i s = primeFactorSeq i t := by
    refine (eventually_all_finset (Finset.Icc 1 u)).mpr fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    set p := primeFactorSeq i t
    have hlt_next : (t ^ i)⁻¹ < (nextPrime p : ℝ) :=
      inv_pow_lt_nextPrime_primeFactorSeq hi1
    have hnext_pos : (0 : ℝ) < nextPrime p := Nat.cast_pos.mpr (nextPrime_prime p).pos
    have hpow_gt : (nextPrime p : ℝ)⁻¹ < t ^ i :=
      (inv_lt_comm₀ (pow_pos ht.1 i) hnext_pos).mp hlt_next
    have hcont : ContinuousAt (fun s : ℝ ↦ s ^ i) t := (continuous_pow i).continuousAt
    have hopen : ∀ᶠ s in 𝓝 t, (nextPrime p : ℝ)⁻¹ < s ^ i :=
      hcont.eventually (lt_mem_nhds hpow_gt)
    have hpos : ∀ᶠ s in 𝓝 t, 0 < s := lt_mem_nhds ht.1
    have hnhds : ∀ᶠ s in nhdsWithin t (Iic t),
        (nextPrime p : ℝ)⁻¹ < s ^ i ∧ 0 < s ∧ s ≤ t := by
      filter_upwards [nhdsWithin_le_nhds hopen, nhdsWithin_le_nhds hpos,
        self_mem_nhdsWithin] with s h1 h2 h3
      exact ⟨h1, h2, h3⟩
    filter_upwards [hnhds] with s ⟨hpow_s, hs0, hst⟩
    have hge : p ≤ primeFactorSeq i s := primeFactorSeq_anti_param hs0 hst hi1
    have hlt : primeFactorSeq i s < nextPrime p := by
      by_cases h2 : 2 ≤ (s ^ i)⁻¹
      · have hinv_s : (s ^ i)⁻¹ < (nextPrime p : ℝ) :=
          (inv_lt_comm₀ hnext_pos (pow_pos hs0 i)).mp hpow_s
        exact Nat.cast_lt.mp ((primeFactorSeq_le_inv_pow hi1 h2).trans_lt hinv_s)
      · push Not at h2
        rw [primeFactorSeq_of_lt_two h2]
        exact lt_of_le_of_lt (two_le_primeFactorSeq i t) (lt_nextPrime p)
    exact le_antisymm (by
      by_contra! hgt
      exact Nat.not_lt_of_ge (nextPrime_le_of_prime_of_lt (primeFactorSeq_prime i s) hgt) hlt) hge
  filter_upwards [hall] with s hs
  exact Finset.prod_congr rfl hs

/-- For every `t* ∈ (0, 1)` and `u : ℕ`, `primeProdSeq u s` stabilizes to a constant `≥ 2 ^ u`
as `s → (t*)^+`. -/
theorem exists_rightLimit_primeProdSeq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (u : ℕ) :
    ∃ c : ℕ, 2 ^ u ≤ c ∧ ∀ᶠ s in nhdsWithin t (Ioi t), primeProdSeq u s = c := by
  let S₀ : Set ℕ := (fun s ↦ primeProdSeq u s) '' Ioo t 1
  have hne : S₀.Nonempty := ⟨primeProdSeq u ((t + 1) / 2), ⟨(t + 1) / 2,
    ⟨by linarith [ht.2], by linarith [ht.2]⟩, rfl⟩⟩
  have hbdd : BddAbove S₀ := by
    refine ⟨primeProdSeq u t, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact primeProdSeq_anti_param ht.1 hs.1.le u
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := Nat.sSup_mem hne hbdd
  refine ⟨sSup S₀, ?_, ?_⟩
  · rw [← ht₀_eq]
    exact two_pow_le_primeProdSeq u t₀
  · filter_upwards [Ioo_mem_nhdsGT ht₀_mem.1] with s hs
    have hs_mem : s ∈ Ioo t 1 := ⟨hs.1, hs.2.trans ht₀_mem.2⟩
    apply le_antisymm
    · exact le_csSup hbdd ⟨s, hs_mem, rfl⟩
    · rw [← ht₀_eq]
      exact primeProdSeq_anti_param (ht.1.trans hs.1) hs.2.le u

/-- The family `{ N_t | t ∈ (0, 1) }` is an almost-disjoint family of subsets of `ℕ`. -/
theorem isAlmostDisjointFamily_primeProdSet :
    Topology.IsAlmostDisjointFamily (primeProdSet '' Ioo (0 : ℝ) 1) := by
  rw [Topology.isAlmostDisjointFamily_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    exact primeProdSet_infinite t
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ hne
    exact primeProdSet_inter_finite ht ht' (fun h ↦ hne (congrArg primeProdSet h))

/-- For every `j ≥ 1`, `primeFactorSeq j t` diverges to `+∞` as `t → 0⁺`. -/
theorem tendsto_primeFactorSeq_nhdsGT_zero {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (primeFactorSeq j) (nhdsWithin 0 (Ioi 0)) atTop := by
  refine tendsto_atTop.mpr fun N ↦ ?_
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  filter_upwards [Ioo_mem_nhdsGT (lt_min one_pos (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)))]
    with t ht
  have htj : t ^ j ≤ (p : ℝ)⁻¹ :=
    ((pow_le_pow_of_le_one ht.1.le (ht.2.trans_le (min_le_left _ _)).le hj).trans_eq
      (pow_one t)).trans (ht.2.trans_le (min_le_right _ _)).le
  exact (le_max_left N 2).trans (hpN.trans (le_primeFactorSeq hj hp
    ((le_inv_comm₀ (pow_pos ht.1 j) (Nat.cast_pos.mpr hp.pos)).mp htj)))

/-- For every `j ≥ 1`, `primeProdSeq j t` diverges to `+∞` as `t → 0⁺`. -/
theorem tendsto_primeProdSeq_nhdsGT_zero {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (primeProdSeq j) (nhdsWithin 0 (Ioi 0)) atTop := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  exact tendsto_atTop_mono (fun t ↦ (primeProdSeq_succ k t) ▸
    Nat.le_mul_of_pos_left _ (primeProdSeq_pos k t)) (tendsto_primeFactorSeq_nhdsGT_zero hj)

/-- For every `t ∈ (0, 1)`, `j ↦ primeFactorSeq j t` diverges to `+∞` as `j → ∞`. -/
theorem tendsto_primeFactorSeq_atTop {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun j ↦ primeFactorSeq j t) atTop atTop := by
  refine tendsto_atTop.mpr fun N ↦ ?_
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 2)
  filter_upwards [eventually_ge_atTop 1, (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le
    ht.2).eventually (gt_mem_nhds (inv_pos.mpr (Nat.cast_pos.mpr hp.pos)))] with j hj htj
  exact (le_max_left N 2).trans (hpN.trans (le_primeFactorSeq hj hp
    ((le_inv_comm₀ (pow_pos ht.1 j) (Nat.cast_pos.mpr hp.pos)).mp htj.le)))

/-- For every `t : ℝ`, `j ↦ primeProdSeq j t` diverges to `+∞` as `j → ∞`. -/
theorem tendsto_primeProdSeq_atTop (t : ℝ) :
    Tendsto (fun j ↦ primeProdSeq j t) atTop atTop :=
  tendsto_atTop_mono (fun j ↦ Nat.lt_two_pow_self.le.trans (two_pow_le_primeProdSeq j t))
    tendsto_id

/-- `primeFactorSeq j t` diverges to `+∞` as `t^(-j) → +∞` uniformly over `j ≥ 1`. -/
theorem tendsto_primeFactorSeq_of_inv_pow_atTop (N : ℕ) :
    ∃ M : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ t : ℝ, M ≤ (t ^ j)⁻¹ → N ≤ primeFactorSeq j t := by
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  exact ⟨(p : ℝ), fun _ hj _ ht ↦ hpN.trans (le_primeFactorSeq hj hp ht)⟩

/-- `primeProdSeq j t` diverges to `+∞` as `t^(-j) → +∞` uniformly over `j ≥ 1`. -/
theorem tendsto_primeProdSeq_of_inv_pow_atTop (N : ℕ) :
    ∃ M : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ t : ℝ, M ≤ (t ^ j)⁻¹ → N ≤ primeProdSeq j t := by
  obtain ⟨M, hM⟩ := tendsto_primeFactorSeq_of_inv_pow_atTop N
  refine ⟨M, fun j hj t ht ↦ (hM j hj t ht).trans ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  rw [primeProdSeq_succ]
  exact Nat.le_mul_of_pos_left _ (primeProdSeq_pos k t)

/-- Restricted to `(0, 1) \ S`, the fiber of `{e_i(t)}` for `i ≥ 1` and `2 < e_i(t)` equals
the intersection of `(0, 1) \ S` with `((nextPrime (e_i(t)))^(-1/i), (e_i(t))^(-1/i))`. -/
theorem sdiff_discontinuitySet_inter_preimage_primeFactorSeq_of_two_lt {t : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hp2 : 2 < primeFactorSeq i t) :
    (Ioo (0 : ℝ) 1 \ discontinuitySet) ∩ (primeFactorSeq i) ⁻¹' {primeFactorSeq i t} =
      (Ioo (0 : ℝ) 1 \ discontinuitySet) ∩
        Ioo ((nextPrime (primeFactorSeq i t) : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
          ((primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) := by
  have hpre := preimage_primeFactorSeq_odd_prime (primeFactorSeq_prime i t) hp2 hi
  ext s
  refine ⟨fun ⟨hs, h3⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, h3⟩ ↦ ⟨hs, ?_⟩⟩
  · have h : s ∈ Ioc ((nextPrime (primeFactorSeq i t) : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
        ((primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) := by rw [← hpre]; exact ⟨hs.1, h3⟩
    exact ⟨h.1, lt_of_le_of_ne h.2 fun heq ↦ hs.2 ⟨_, i, primeFactorSeq_prime i t, hi, heq⟩⟩
  · have h : s ∈ Ioo (0 : ℝ) 1 ∩ (primeFactorSeq i) ⁻¹' {primeFactorSeq i t} := by
      rw [hpre]; exact ⟨h3.1, h3.2.le⟩
    exact h.2

/-- For `t* ∈ (0, 1) \ S` and `i ≥ 1` with `2 < e_i(t*)`, `t*` lies in the open interval
`((nextPrime (e_i(t*)))^(-1/i), (e_i(t*))^(-1/i))`, which is contained in the fiber of
`{e_i(t*)}` in `(0, 1)`. -/
theorem mem_Ioo_primeFactorSeq_of_notMem_discontinuitySet_of_two_lt {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) {i : ℕ} (hi : 1 ≤ i)
    (hp2 : 2 < primeFactorSeq i t) :
    t ∈ Ioo ((nextPrime (primeFactorSeq i t) : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
        ((primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) ∧
      Ioo ((nextPrime (primeFactorSeq i t) : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
          ((primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) ⊆
        Ioo (0 : ℝ) 1 ∩ (primeFactorSeq i) ⁻¹' {primeFactorSeq i t} := by
  have h : t ∈ (Ioo (0 : ℝ) 1 \ discontinuitySet) ∩
      (primeFactorSeq i) ⁻¹' {primeFactorSeq i t} := ⟨ht, rfl⟩
  rw [sdiff_discontinuitySet_inter_preimage_primeFactorSeq_of_two_lt hi hp2] at h
  exact ⟨h.2, fun _ hs ↦ by
    rw [preimage_primeFactorSeq_odd_prime (primeFactorSeq_prime i t) hp2 hi]
    exact ⟨hs.1, hs.2.le⟩⟩

/-- For `i ≥ 1` and `2 < e_i(t)`, the fiber `(0, 1) ∩ e_i⁻¹({e_i(t)})` never equals the open
interval `((nextPrime (e_i(t)))^(-1/i), (e_i(t))^(-1/i))` as it contains `(e_i(t))^(-1/i)`. -/
theorem not_preimage_primeFactorSeq_eq_Ioo_of_two_lt {t : ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hp2 : 2 < primeFactorSeq i t) :
    Ioo (0 : ℝ) 1 ∩ (primeFactorSeq i) ⁻¹' {primeFactorSeq i t} ≠
      Ioo ((nextPrime (primeFactorSeq i t) : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
        ((primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) := by
  intro heq
  have hp := primeFactorSeq_prime i t
  have hp_pos : (0 : ℝ) < primeFactorSeq i t := Nat.cast_pos.mpr hp.pos
  have hlt : (nextPrime (primeFactorSeq i t) : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) <
      (primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg hp_pos.le]
    exact inv_strictAnti₀ (by positivity) (Real.rpow_lt_rpow hp_pos.le
      (Nat.cast_lt.mpr (lt_nextPrime _)) (by positivity))
  have hmem : (primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ)) ∈
      Ioo ((nextPrime (primeFactorSeq i t) : ℝ) ^ (-(1 : ℝ) / (i : ℝ)))
        ((primeFactorSeq i t : ℝ) ^ (-(1 : ℝ) / (i : ℝ))) := by
    rw [← heq, preimage_primeFactorSeq_odd_prime hp hp2 hi]; exact ⟨hlt, le_rfl⟩
  exact lt_irrefl _ hmem.2

/-- Counterexample at `t* = 2 / 7 ∈ (0, 1) \ S`, `i = 1`: `e_1(2 / 7) = 3 > 2`, yet
`(0, 1) ∩ e_1⁻¹({3}) = (1 / 5, 1 / 3] ≠ (1 / 5, 1 / 3)`. -/
theorem counterexample_preimage_primeFactorSeq_notMem_discontinuitySet :
    (2 / 7 : ℝ) ∈ Ioo (0 : ℝ) 1 \ discontinuitySet ∧
      2 < primeFactorSeq 1 (2 / 7 : ℝ) ∧
      Ioo (0 : ℝ) 1 ∩ (primeFactorSeq 1) ⁻¹' {primeFactorSeq 1 (2 / 7 : ℝ)} ≠
        Ioo ((nextPrime (primeFactorSeq 1 (2 / 7 : ℝ)) : ℝ) ^ (-(1 : ℝ) / (1 : ℝ)))
          ((primeFactorSeq 1 (2 / 7 : ℝ) : ℝ) ^ (-(1 : ℝ) / (1 : ℝ))) := by
  have hnotS : (2 / 7 : ℝ) ∉ discontinuitySet := by
    rintro ⟨p, j, hp, hj, heq⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hrpow : ((2 / 7 : ℝ) ^ j) = (p : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, heq, ← Real.rpow_mul hp_pos.le, neg_div, neg_mul,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj)),
        Real.rpow_neg_one]
    have hmul : p * 2 ^ j = 7 ^ j := by exact_mod_cast
      (by rw [div_pow] at hrpow; field_simp at hrpow; linarith : (p : ℝ) * 2 ^ j = 7 ^ j)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two
      ⟨p * 2 ^ k, by rw [← hmul, pow_succ']; ring⟩) (by decide)
  have h3 : 2 < primeFactorSeq 1 (2 / 7 : ℝ) :=
    lt_of_lt_of_le (by decide) (le_primeFactorSeq le_rfl Nat.prime_three (by norm_num))
  refine ⟨⟨⟨by norm_num, by norm_num⟩, hnotS⟩, h3, ?_⟩
  simpa using not_preimage_primeFactorSeq_eq_Ioo_of_two_lt (i := 1) le_rfl h3

/-- For every `t* ∈ (0, 1) \ S` and `i : ℕ`, `s ↦ (primeFactorSeq i s : ℝ)` is continuous
at `t*`. -/
theorem continuousAt_primeFactorSeq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) (i : ℕ) :
    ContinuousAt (fun s : ℝ ↦ (primeFactorSeq i s : ℝ)) t :=
  (continuousAt_const (y := (primeFactorSeq i t : ℝ))).congr
    ((eventuallyEq_primeFactorSeq_of_notMem_discontinuitySet ht i).symm.mono
      fun _ hs ↦ congrArg Nat.cast hs)

/-- For every `t* ∈ (0, 1) \ S` and `u : ℕ`, `s ↦ (primeProdSeq u s : ℝ)` is continuous
at `t*`. -/
theorem continuousAt_primeProdSeq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1 \ discontinuitySet) (u : ℕ) :
    ContinuousAt (fun s : ℝ ↦ (primeProdSeq u s : ℝ)) t :=
  (continuousAt_const (y := (primeProdSeq u t : ℝ))).congr
    ((eventuallyEq_primeProdSeq_of_notMem_discontinuitySet ht u).symm.mono
      fun _ hs ↦ congrArg Nat.cast hs)

/-- Every `primeFactorSeq u` is locally constant in a full neighborhood of `t* = 1 / 2 ∈ S`. -/
theorem eventuallyEq_primeFactorSeq_at_half (u : ℕ) :
    ∀ᶠ s in 𝓝 (1 / 2 : ℝ), primeFactorSeq u s = primeFactorSeq u (1 / 2) := by
  rcases u with _ | _ | u
  · exact Eventually.of_forall fun _ ↦ rfl
  · have hpre1 : Ioo (0 : ℝ) 1 ∩ (primeFactorSeq 1) ⁻¹' {2} = Ioo ((3 : ℝ) ^ (-1 : ℝ)) 1 := by
      simpa using preimage_primeFactorSeq_two (i := 1) le_rfl
    have hmem : (1 / 2 : ℝ) ∈ Ioo ((3 : ℝ) ^ (-1 : ℝ)) 1 := by norm_num
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    exact (hpre1 ▸ hs).2.trans (hpre1 ▸ hmem).2.symm
  · have hu1 : 1 ≤ u + 2 := by omega
    set p := primeFactorSeq (u + 2) (1 / 2 : ℝ)
    have hp : Nat.Prime p := primeFactorSeq_prime (u + 2) (1 / 2 : ℝ)
    have hinv : (((1 / 2 : ℝ) ^ (u + 2))⁻¹) = ((2 ^ (u + 2) : ℕ) : ℝ) := by
      rw [one_div, inv_pow, inv_inv]; norm_cast
    have hlt : p < 2 ^ (u + 2) := lt_of_le_of_ne
      (by exact_mod_cast hinv ▸ primeFactorSeq_le_inv_pow hu1 (by rw [hinv]; exact_mod_cast
        (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hu1; omega : 2 ≤ 2 ^ (u + 2))))
      (fun heq ↦ by
        rcases (heq ▸ hp).eq_one_or_self_of_dvd 2 ⟨2 ^ (u + 1), by rw [← pow_succ']⟩ with _ | _
        · omega
        · have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ u + 2); omega)
    filter_upwards [((continuous_pow (u + 2)).continuousAt.inv₀ (by positivity)).eventually
      (isOpen_Ioo.mem_nhds ⟨hinv ▸ Nat.cast_lt.mpr hlt,
        inv_pow_lt_nextPrime_primeFactorSeq hu1⟩)] with s ⟨hps, hsnext⟩
    exact le_antisymm (not_lt.mp fun hgt ↦ Nat.not_lt_of_ge
      (nextPrime_le_of_prime_of_lt (primeFactorSeq_prime _ s) hgt) (Nat.cast_lt.mp
        ((primeFactorSeq_le_inv_pow hu1 ((Nat.cast_le.mpr hp.two_le).trans hps.le)).trans_lt
          hsnext))) (le_primeFactorSeq hu1 hp hps.le)

/-- Every `primeProdSeq u` is locally constant in a full neighborhood of `t* = 1 / 2 ∈ S`. -/
theorem eventuallyEq_primeProdSeq_at_half (u : ℕ) :
    ∀ᶠ s in 𝓝 (1 / 2 : ℝ), primeProdSeq u s = primeProdSeq u (1 / 2) :=
  ((eventually_all_finset (Finset.Icc 1 u)).mpr fun i _ ↦
    eventuallyEq_primeFactorSeq_at_half i).mono fun _ hs ↦ Finset.prod_congr rfl hs

end

end Papers.arxiv_2512_21664
