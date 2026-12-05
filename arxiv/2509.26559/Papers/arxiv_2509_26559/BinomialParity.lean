module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sriram, A. David Christopher,
   "Congruences Relating Regular Partition Functions, a Genearalised Tau Function and Partition
   Function Weighted Composition Sums", arXiv:2509.26559, https://arxiv.org/abs/2509.26559.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26559.Defs

import Mathlib.Data.Nat.Choose.Lucas

/-!
# Binomial Partition Sum Representations and Parity Congruences

This module formalizes Section 3 (introductory results) and Subsection 3.1 of S. Sriram and
A. David Christopher, *Congruences Relating Regular Partition Functions, a Genearalised Tau
Function and Partition Function Weighted Composition Sums* (`arXiv:2509.26559`), proved under
standard Lean axioms:

1. **Binomial-coefficient partition sums for $\tau_k(n + 1)$ and $\tau_{-k}(n + 1)$**:
   exact representations of $\tau_k(n + 1)$ ($k \ge 0$) and $\tau_{-k}(n + 1)$ ($k \ge 1$) as
   sums over integer partitions of $n$ weighted by binomial coefficients in the part frequencies.
2. **General modulo-$2$ reduction**: congruence of $\tau_k(n + 1)$ modulo $2$ with the
   frequency-restricted partition count $F_A(n)$ for $A = \{1 \le a \le k : \binom{k}{a} \equiv 1
   \pmod 2\}$.
3. **Parity of $R_4(n)$ and Ewell's characterization of odd $\tau(n)$**: the convolution identity
   $d_3(n) = \sum_{s=0}^{\lfloor n/2 \rfloor} q(n - 2s) q(s)$, the distinct-part parity
   $q(s) \equiv \omega(s) \pmod 2$, David Christopher's identity
   $\sum_{s=0}^{\lfloor n/2 \rfloor} q(n - 2s) \omega(s) = \mathbf{1}_{n = m(m+1)/2}$,
   the parity theorem for $R_4(n)$, Ewell's characterization
   `Odd (ModularForm.ramanujanTau n) ↔ ∃ m, n = (2 * m + 1) ^ 2`, and Glaisher's frequency
   equivalence $R_{t+1}(n) = F_{[1,t]}(n)$.
4. **Further parity congruences**: $\tau_{2k}(2n) \equiv 0 \pmod 2$ for all $k \in \mathbb{Z}$,
   $\tau_{14}(2n + 1) \equiv R_8(n) \pmod 2$,
   $\tau_6(2n + 1) \equiv \mathbf{1}_{n = m(m+1)/2} \pmod 2$, Glaisher's binomial parity
   reduction, and $R_{2^s}(n) \equiv \tau_{2^s - 1}(n + 1) \pmod 2$ for $s \ge 1$.

## Main declarations

- `Papers.«arxiv-2509.26559».tauGen_natCast_succ_eq_sum_partition`,
  `Papers.«arxiv-2509.26559».tauGen_neg_natCast_succ_eq_sum_partition`: binomial-coefficient
  partition sum representations of $\tau_k(n + 1)$ and $\tau_{-k}(n + 1)$.
- `Papers.«arxiv-2509.26559».tauGen_natCast_succ_modEq_freqRestrictedCount_two`: general parity
  criterion $\tau_k(n + 1) \equiv F_A(n) \pmod 2$.
- `Papers.«arxiv-2509.26559».card_countRestricted_four_eq_sum_distinct`,
  `Papers.«arxiv-2509.26559».distinctPartitionCount_modEq_eulerOmega_two`,
  `Papers.«arxiv-2509.26559».sum_distinctPartitionCount_mul_eulerOmega`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_four_mod_two`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_four_modEq_two`,
  `Papers.«arxiv-2509.26559».odd_ramanujanTau_iff_exists_odd_sq`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_succ_eq_freqRestrictedCount`:
  parity of $R_4(n)$, Ewell's odd-square characterization of $\tau(n)$, and frequency restriction
  equivalence.
- `Papers.«arxiv-2509.26559».tauGen_two_mul_two_mul_modEq_zero`,
  `Papers.«arxiv-2509.26559».tauGen_fourteen_two_mul_add_one_modEq_two`,
  `Papers.«arxiv-2509.26559».tauGen_six_two_mul_add_one_modEq_two`,
  `Papers.«arxiv-2509.26559».choose_mod_two_eq`,
  `Papers.«arxiv-2509.26559».choose_two_pow_sub_one_mod_two`,
  `Papers.«arxiv-2509.26559».regularPartitionCount_two_pow_modEq_tauGen`:
  parity of $\tau_{2k}(2n)$, $\tau_{14}(2n + 1)$, $\tau_6(2n + 1)$, Glaisher's binomial parity,
  and $R_{2^s}(n) \equiv \tau_{2^s - 1}(n + 1) \pmod 2$.

## Source correspondence

Source file: `manuscript-new.tex`, Section 3 intro and
Subsection 3.1 (lines 220–421):

- Theorem 3.3 (`\label{binomial-representation}`, Eqs. `\eqref{positive}` and
  `\eqref{negative}`, lines 236–263):
  `tauGen_natCast_succ_eq_sum_partition`, `tauGen_neg_natCast_succ_eq_sum_partition`.
- Theorem 3.5 (`\label{parity-gen}`, lines 269–278):
  `tauGen_natCast_succ_modEq_freqRestrictedCount_two`.
- Theorem 3.6 (`\label{parityoftau}`, lines 279–332) and Eqs. `\eqref{secondline}`, `\eqref{d3}`,
  `\eqref{d3mod2}`, `\eqref{d3final}`:
  `choose_twentyFour_mod_two_eq_one_iff`, `ramanujanTau_succ_modEq_freqRestrictedCount_two`,
  `freqRestrictedCount_eight_sixteen_twentyFour_eq_zero_of_not_dvd`,
  `freqRestrictedCount_eight_sixteen_twentyFour_mul`,
  `regularPartitionSeries_four_eq_distinct_mul_expand_two`,
  `card_countRestricted_four_eq_sum_distinct`, `distinctPartitionCount_modEq_eulerOmega_two`,
  `card_countRestricted_four_modEq_sum_distinct_eulerOmega`,
  `sum_distinctPartitionCount_mul_eulerOmega`, `regularPartitionCount_four_mod_two`,
  `regularPartitionCount_four_modEq_two`.
- Remark 3.7 (lines 333–335): `odd_ramanujanTau_iff_exists_odd_sq`.
- Remark 3.8 (lines 336–343): `regularPartitionCount_succ_eq_freqRestrictedCount`.
- Remark 3.9 (lines 344–358): `powerSeries_sq_map_zmod_two`, `tauGen_two_mul_two_mul_modEq_zero`.
- Theorem 3.10 (parts (a) and (b), lines 359–387):
  `tauGen_fourteen_two_mul_add_one_modEq_two`, `tauGen_six_two_mul_add_one_modEq_two`.
- Theorem 3.11 and Eq. `\eqref{glaisher}` (lines 388–421):
  `choose_mod_two_eq`, `choose_two_pow_sub_one_mod_two`, `regularPartitionSeries_two_pow_zmod`,
  `regularPartitionCount_two_pow_modEq_tauGen`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2509_26559

/-! ### 1. Binomial-Coefficient Partition Sum Representations -/

private lemma hasProd_pow_of_hasProd {α M : Type*} [CommMonoid M] [TopologicalSpace M]
    [ContinuousMul M] {g : α → M} {a : M} (k : ℕ) (hg : HasProd g a) :
    HasProd (fun i ↦ g i ^ k) (a ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero] using (hasProd_one : HasProd (fun _ : α ↦ (1 : M)) 1)
  | succ k ih =>
    simpa only [pow_succ] using ih.mul hg

private lemma hockeyStick_choose (c m : ℕ) :
    ∑ j ∈ Finset.range (c + 1), Nat.choose (j + m) m = Nat.choose (c + m + 1) (m + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih, show c + 1 + m = c + m + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (c + m + 1) m).symm

private lemma onesSeries_pow_succ_eq (m : ℕ) :
    (PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ)) ^ (m + 1) =
      PowerSeries.mk fun c : ℕ ↦ (Nat.choose (c + m) m : ℤ) := by
  induction m with
  | zero =>
    ext c
    simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext c
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk]
    simp_rw [PowerSeries.coeff_mk, mul_one]
    rw [← Nat.cast_sum, hockeyStick_choose, show c + m + 1 = c + (m + 1) by omega]

private lemma hasSum_expand_X_pow_geom (i : ℕ) :
    HasSum (fun j : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j))
      (PowerSeries.expand (i + 1) (Nat.succ_ne_zero i) (PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ))) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [PowerSeries.coeff_expand]
  by_cases hd : i + 1 ∣ d
  · obtain ⟨q, hq⟩ := hd
    have hdiv : i + 1 ∣ d := ⟨q, hq⟩
    simp only [hdiv, ↓reduceIte, PowerSeries.coeff_mk]
    refine (hasSum_single q fun b hb ↦ ?_).trans ?_
    · rw [PowerSeries.coeff_X_pow]
      have hne : d ≠ (i + 1) * b := by
        intro heq
        apply hb
        exact Nat.mul_left_cancel (Nat.succ_pos i) (hq.symm.trans heq).symm
      simp [hne]
    · simp [hq]
  · simp only [hd, ↓reduceIte]
    have hzero : (fun j : ℕ ↦ ((PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j)).coeff d) = fun _ ↦ 0 := by
      funext j
      rw [PowerSeries.coeff_X_pow]
      have hne : d ≠ (i + 1) * j := fun heq ↦ hd ⟨j, heq⟩
      simp [hne]
    rw [hzero]
    exact hasSum_zero

private lemma hasSum_expand_choose (i m : ℕ) :
    HasSum
      (fun c : ℕ ↦ (Nat.choose (c + m) m : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * c))
      (PowerSeries.expand (i + 1) (Nat.succ_ne_zero i)
        (PowerSeries.mk fun c : ℕ ↦ (Nat.choose (c + m) m : ℤ))) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [PowerSeries.coeff_expand]
  by_cases hd : i + 1 ∣ d
  · obtain ⟨q, hq⟩ := hd
    have hdiv : i + 1 ∣ d := ⟨q, hq⟩
    simp only [hdiv, ↓reduceIte, PowerSeries.coeff_mk]
    have hqeq : d / (i + 1) = q := by
      rw [hq, Nat.mul_div_right q (Nat.succ_pos i)]
    rw [hqeq]
    refine (hasSum_single q fun b hb ↦ ?_).trans ?_
    · rw [map_zsmul, PowerSeries.coeff_X_pow]
      have hne : d ≠ (i + 1) * b := by
        intro heq
        apply hb
        exact Nat.mul_left_cancel (Nat.succ_pos i) (hq.symm.trans heq).symm
      simp [hne]
    · simp [hq]
  · simp only [hd, ↓reduceIte]
    have hzero :
        (fun c : ℕ ↦
          ((Nat.choose (c + m) m : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * c)).coeff d) =
          fun _ ↦ 0 := by
      funext c
      rw [map_zsmul, PowerSeries.coeff_X_pow]
      have hne : d ≠ (i + 1) * c := fun heq ↦ hd ⟨c, heq⟩
      simp [hne]
    rw [hzero]
    exact hasSum_zero

/-- Binomial-coefficient partition sum representation of $\tau_k(n + 1)$ for $k \in \mathbb{N}$:
$\tau_k(n + 1) = \sum_{n = a_1^{f_1}\cdots a_r^{f_r},\, f_i \le k}
(-1)^{f_1 + \cdots + f_r} \binom{k}{f_1} \cdots \binom{k}{f_r}$. -/
theorem tauGen_natCast_succ_eq_sum_partition (k n : ℕ) :
    tauGen (k : ℤ) (n + 1) =
      ∑ p ∈ Finset.univ.filter (fun p : n.Partition ↦ ∀ a ∈ p.parts, p.parts.count a ≤ k),
        (-1 : ℤ) ^ p.parts.card *
          ∏ a ∈ p.parts.toFinset, (Nat.choose k (p.parts.count a) : ℤ) := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  let f : ℕ → ℕ → ℤ := fun _ c ↦ (-1 : ℤ) ^ c * (Nat.choose k c : ℤ)
  have hgen : Nat.Partition.genFun f = (PowerSeries.pentagonalSeries ℤ) ^ k := by
    have hfac : ∀ i : ℕ,
        1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) =
          (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ k := by
      intro i
      have htsum :
          ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) =
            ∑ j ∈ Finset.range k,
              f (i + 1) (j + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        refine tsum_eq_sum fun j hj ↦ ?_
        rw [Finset.mem_range, not_lt] at hj
        have hch : Nat.choose k (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [f, hch]
      rw [htsum]
      have h0 :
          (1 : ℤ⟦X⟧) = f (i + 1) 0 • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * 0) := by
        simp [f, mul_zero]
      conv_lhs =>
        lhs
        rw [h0]
      rw [add_comm, ← Finset.sum_range_succ'
        (fun c ↦ f (i + 1) c • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * c)) k]
      rw [sub_eq_add_neg, add_comm 1, add_pow]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [zsmul_eq_mul, one_pow, mul_one, neg_pow, pow_mul]
      simp only [f]
      push_cast
      ring
    have hp1 : HasProd (fun i ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ k)
        (Nat.Partition.genFun f) := by
      rw [show (fun i : ℕ ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ k) =
          fun i ↦ 1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1))
        from funext fun i ↦ (hfac i).symm]
      exact Nat.Partition.hasProd_genFun f
    have hp2 : HasProd (fun i ↦ (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (i + 1)) ^ k)
        ((PowerSeries.pentagonalSeries ℤ) ^ k) :=
      hasProd_pow_of_hasProd k (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ)
    exact hp1.unique hp2
  rw [tauGen_succ, tauGenUnitSeries_natCast, ← hgen, Nat.Partition.coeff_genFun]
  have hprod_eq : ∀ p : n.Partition,
      p.parts.toFinsupp.prod f =
        (-1 : ℤ) ^ p.parts.card * ∏ a ∈ p.parts.toFinset, (Nat.choose k (p.parts.count a) : ℤ) := by
    intro p
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    have hcongr :
        (∏ a ∈ p.parts.toFinset, f a (p.parts.toFinsupp a)) =
          ∏ a ∈ p.parts.toFinset, (-1 : ℤ) ^ (p.parts.count a) *
            (Nat.choose k (p.parts.count a) : ℤ) :=
      Finset.prod_congr rfl fun a _ ↦ rfl
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Multiset.toFinset_sum_count_eq]
  simp_rw [hprod_eq]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hp ↦ ?_
  rw [Finset.mem_filter, not_and] at hp
  have hnot := hp (Finset.mem_univ p)
  push Not at hnot
  obtain ⟨a, ha, hlt⟩ := hnot
  have ha_fin : a ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr ha
  have hzero : (Nat.choose k (p.parts.count a) : ℤ) = 0 := by
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  rw [Finset.prod_eq_zero ha_fin hzero, mul_zero]

/-- Binomial-coefficient partition sum representation of $\tau_{-k}(n + 1)$ for $k \ge 1$:
$\tau_{-k}(n + 1) = \sum_{n = a_1^{f_1}\cdots a_r^{f_r}}
\binom{f_1 + k - 1}{k - 1} \cdots \binom{f_r + k - 1}{k - 1}$. -/
theorem tauGen_neg_natCast_succ_eq_sum_partition {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    tauGen (-(k : ℤ)) (n + 1) =
      ∑ p : n.Partition,
        ∏ a ∈ p.parts.toFinset, (Nat.choose (p.parts.count a + k - 1) (k - 1) : ℤ) := by
  rcases k with _ | m
  · omega
  · let _ : TopologicalSpace ℤ := ⊥
    have _ : DiscreteTopology ℤ := ⟨rfl⟩
    let f : ℕ → ℕ → ℤ := fun _ c ↦ (Nat.choose (c + m) m : ℤ)
    have hgen : Nat.Partition.genFun f = (Nat.Partition.partitionSeries ℤ) ^ (m + 1) := by
      have hfac : ∀ i : ℕ,
          (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j)) ^ (m + 1) =
            1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)) := by
        intro i
        have hgeom :
            ∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j) =
              PowerSeries.expand (i + 1) (Nat.succ_ne_zero i)
                (PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ)) :=
          (hasSum_expand_X_pow_geom i).tsum_eq
        have hpow :
            (PowerSeries.expand (i + 1) (Nat.succ_ne_zero i)
                (PowerSeries.mk fun _ : ℕ ↦ (1 : ℤ))) ^ (m + 1) =
              PowerSeries.expand (i + 1) (Nat.succ_ne_zero i)
                (PowerSeries.mk fun c : ℕ ↦ (Nat.choose (c + m) m : ℤ)) := by
          rw [← map_pow, onesSeries_pow_succ_eq]
        have hch :
            PowerSeries.expand (i + 1) (Nat.succ_ne_zero i)
                (PowerSeries.mk fun c : ℕ ↦ (Nat.choose (c + m) m : ℤ)) =
              ∑' c : ℕ, (Nat.choose (c + m) m : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * c) :=
          (hasSum_expand_choose i m).tsum_eq.symm
        rw [hgeom, hpow, hch, (hasSum_expand_choose i m).summable.tsum_eq_zero_add]
        simp [f]
      have hp1 : HasProd
          (fun i ↦ 1 + ∑' j : ℕ, f (i + 1) (j + 1) • (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * (j + 1)))
          (Nat.Partition.genFun f) :=
        Nat.Partition.hasProd_genFun f
      have hp2 : HasProd
          (fun i ↦ (∑' j : ℕ, (PowerSeries.X : ℤ⟦X⟧) ^ ((i + 1) * j)) ^ (m + 1))
          ((Nat.Partition.partitionSeries ℤ) ^ (m + 1)) :=
        hasProd_pow_of_hasProd (m + 1) (Nat.Partition.hasProd_partitionSeries ℤ)
      simp_rw [hfac] at hp2
      exact hp1.unique hp2
    rw [tauGen_neg_natCast_succ, ← hgen, Nat.Partition.coeff_genFun]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [f]

/-! ### 2. General Modulo-$2$ Criterion -/

/-- For every $k, n \in \mathbb{N}$, $\tau_k(n + 1)$ is congruent modulo $2$ to the number of
partitions of $n$ whose part frequencies all belong to
$\{1 \le a \le k \mid \binom{k}{a} \equiv 1 \pmod 2\}$. -/
theorem tauGen_natCast_succ_modEq_freqRestrictedCount_two (k n : ℕ) :
    tauGen (k : ℤ) (n + 1) ≡
      (freqRestrictedCount {a : ℕ | 1 ≤ a ∧ a ≤ k ∧ Nat.choose k a % 2 = 1} n : ℤ) [ZMOD 2] := by
  classical
  let A : Set ℕ := {a : ℕ | 1 ≤ a ∧ a ≤ k ∧ Nat.choose k a % 2 = 1}
  change tauGen (k : ℤ) (n + 1) ≡ (freqRestrictedCount A n : ℤ) [ZMOD ((2 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, tauGen_natCast_succ_eq_sum_partition,
    freqRestrictedCount_eq_card_filter, Int.cast_natCast]
  push_cast
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have hterm : ∀ p ∈ Finset.univ.filter
      (fun p : n.Partition ↦ ∀ a ∈ p.parts, p.parts.count a ≤ k),
      (-1 : ZMod 2) ^ p.parts.card *
        ∏ a ∈ p.parts.toFinset, ((Nat.choose k (p.parts.count a) : ℕ) : ZMod 2) =
        if ∀ a ∈ p.parts, p.parts.count a ∈ A then (1 : ZMod 2) else 0 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [hneg, one_pow, one_mul]
    by_cases hA : ∀ a ∈ p.parts, p.parts.count a ∈ A
    · rw [ite_eq_left hA]
      refine Finset.prod_eq_one fun a ha ↦ ?_
      have hap : a ∈ p.parts := Multiset.mem_toFinset.mp ha
      have hmod : Nat.choose k (p.parts.count a) % 2 = 1 := (hA a hap).2.2
      have hodd : Odd (Nat.choose k (p.parts.count a)) := Nat.odd_iff.mpr hmod
      exact hodd.natCast_zmod_two
    · rw [ite_eq_right hA]
      push Not at hA
      obtain ⟨a, hap, haA⟩ := hA
      have hle : p.parts.count a ≤ k := hp.2 a hap
      have hpos : 1 ≤ p.parts.count a := Multiset.one_le_count_iff_mem.mpr hap
      have hmod0 : Nat.choose k (p.parts.count a) % 2 = 0 := by
        have hne1 : Nat.choose k (p.parts.count a) % 2 ≠ 1 :=
          fun h ↦ haA ⟨hpos, hle, h⟩
        rcases Nat.mod_two_eq_zero_or_one (Nat.choose k (p.parts.count a)) with h0 | h1
        · exact h0
        · exact absurd h1 hne1
      have heven : Even (Nat.choose k (p.parts.count a)) := Nat.even_iff.mpr hmod0
      exact Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hap) heven.natCast_zmod_two
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hflt :
      (Finset.univ.filter (fun p : n.Partition ↦ ∀ a ∈ p.parts, p.parts.count a ≤ k)).filter
          (fun p : n.Partition ↦ ∀ a ∈ p.parts, p.parts.count a ∈ A) =
        Finset.univ.filter (fun p : n.Partition ↦ ∀ a ∈ p.parts, p.parts.count a ∈ A) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro h a ha
    exact (h a ha).2.1
  rw [hflt]

/-! ### 3. Frequency-Scaling Helpers, Parity of $R_4(n)$, and Ewell's Odd-Square Theorem -/

private lemma coeff_expand_two_mul {R : Type*} [CommRing R] (f g : R⟦X⟧) (n : ℕ) :
    (PowerSeries.expand 2 (by decide) f * g).coeff n =
      ∑ s ∈ Finset.range (n / 2 + 1), f.coeff s * g.coeff (n - 2 * s) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine (Finset.sum_of_injOn (fun s : ℕ ↦ 2 * s)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega) ?_ ?_ ?_).symm
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_range] at hs ⊢
    omega
  · intro i hi hnot
    simp only [Finset.mem_range] at hi
    have hnd : ¬ 2 ∣ i := by
      rintro ⟨s, rfl⟩
      exact hnot ⟨s, by simp only [Finset.mem_coe, Finset.mem_range]; omega, rfl⟩
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ hnd, zero_mul]
  · intro s _
    rw [PowerSeries.coeff_expand_mul]

private lemma multiset_toFinset_sum_count_mul (s : Multiset ℕ) :
    ∑ a ∈ s.toFinset, s.count a * a = s.sum := by
  let S : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.sum, map_zero' := Multiset.sum_zero, map_add' := Multiset.sum_add }
  have h := congrArg S (Multiset.toFinset_sum_count_nsmul_eq s)
  rw [map_sum] at h
  simpa [S, Multiset.sum_nsmul, smul_eq_mul] using h

private lemma freqRestrictedCount_eq_zero_of_forall_dvd {B : Set ℕ} {c n : ℕ}
    (hB : ∀ x ∈ B, c ∣ x) (hn : ¬ c ∣ n) : freqRestrictedCount B n = 0 := by
  classical
  rw [freqRestrictedCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  apply hn
  rw [← p.parts_sum, ← multiset_toFinset_sum_count_mul p.parts]
  refine Finset.dvd_sum fun a ha ↦ ?_
  exact dvd_mul_of_dvd_left (hB _ (hp a (Multiset.mem_toFinset.mp ha))) a

private lemma freqRestrictedCount_image_mul (c : ℕ) (hc : 0 < c) (A : Set ℕ) (m : ℕ) :
    freqRestrictedCount ((c * ·) '' A) (c * m) = freqRestrictedCount A m := by
  classical
  rw [freqRestrictedCount_eq_card_filter, freqRestrictedCount_eq_card_filter]
  refine Finset.card_bij
    (fun (p : (c * m).Partition) (hp : p ∈ Finset.univ.filter
        (fun p : (c * m).Partition ↦ ∀ a ∈ p.parts, p.parts.count a ∈ (c * ·) '' A)) ↦
      Nat.Partition.mk
        (p.parts.toFinsupp.mapRange (· / c) (Nat.zero_div c)).toMultiset
        (fun {a} ha ↦ by
          rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff, Finsupp.mapRange_apply,
            Multiset.toFinsupp_apply] at ha
          have hap : a ∈ p.parts := by
            by_contra hnot
            apply ha
            simp [Multiset.count_eq_zero.mpr hnot]
          exact p.parts_pos hap)
        (by
          rw [Finset.mem_filter] at hp
          apply Nat.mul_left_cancel hc
          calc c * (p.parts.toFinsupp.mapRange (· / c) (Nat.zero_div c)).toMultiset.sum
            _ = (c • (p.parts.toFinsupp.mapRange (· / c) (Nat.zero_div c)).toMultiset).sum := by
                rw [Multiset.sum_nsmul, smul_eq_mul]
            _ = p.parts.sum := by
                congr 1
                ext a
                rw [Multiset.count_nsmul, Finsupp.count_toMultiset, Finsupp.mapRange_apply,
                  Multiset.toFinsupp_apply]
                by_cases hap : a ∈ p.parts
                · obtain ⟨d, _, hd⟩ := hp.2 a hap
                  rw [← hd, Nat.mul_div_right d hc]
                · simp [Multiset.count_eq_zero.mpr hap]
            _ = c * m := p.parts_sum))
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun q hq ↦ ?_)
  · rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
    rw [Finsupp.mem_toMultiset, Finsupp.mem_support_iff, Finsupp.mapRange_apply,
      Multiset.toFinsupp_apply] at ha
    have hap : a ∈ p.parts := by
      by_contra hnot
      apply ha
      simp [Multiset.count_eq_zero.mpr hnot]
    rw [Finsupp.count_toMultiset, Finsupp.mapRange_apply, Multiset.toFinsupp_apply]
    obtain ⟨d, hdA, hd⟩ := hp.2 a hap
    rwa [← hd, Nat.mul_div_right d hc]
  · rw [Finset.mem_filter] at hp₁ hp₂
    ext a
    have ha := congrArg (fun r : m.Partition ↦ r.parts.count a) heq
    dsimp only at ha
    rw [Finsupp.count_toMultiset, Finsupp.count_toMultiset, Finsupp.mapRange_apply,
      Finsupp.mapRange_apply, Multiset.toFinsupp_apply, Multiset.toFinsupp_apply] at ha
    have hdvd₁ : c ∣ p₁.parts.count a := by
      by_cases h1 : a ∈ p₁.parts
      · obtain ⟨d, _, hd⟩ := hp₁.2 a h1
        exact ⟨d, hd.symm⟩
      · simp [Multiset.count_eq_zero.mpr h1]
    have hdvd₂ : c ∣ p₂.parts.count a := by
      by_cases h2 : a ∈ p₂.parts
      · obtain ⟨d, _, hd⟩ := hp₂.2 a h2
        exact ⟨d, hd.symm⟩
      · simp [Multiset.count_eq_zero.mpr h2]
    rw [← Nat.mul_div_cancel' hdvd₁, ← Nat.mul_div_cancel' hdvd₂, ha]
  · rw [Finset.mem_filter] at hq
    refine ⟨Nat.Partition.mk (c • q.parts)
      (fun {a} ha ↦ q.parts_pos (Multiset.mem_of_mem_nsmul ha))
      (by rw [Multiset.sum_nsmul, smul_eq_mul, q.parts_sum]), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun a ha ↦ ?_⟩
      rw [Multiset.count_nsmul]
      exact ⟨q.parts.count a, hq.2 a (Multiset.mem_of_mem_nsmul ha), rfl⟩
    · ext a
      dsimp only
      rw [Finsupp.count_toMultiset, Finsupp.mapRange_apply, Multiset.toFinsupp_apply,
        Multiset.count_nsmul, Nat.mul_div_right _ hc]

/-- Binomial parity criterion for $\binom{24}{k}$: for $1 \le k$,
$\binom{24}{k}$ is odd if and only if $k \in \{8, 16, 24\}$. -/
theorem choose_twentyFour_mod_two_eq_one_iff {k : ℕ} (hk1 : 1 ≤ k) :
    Nat.choose 24 k % 2 = 1 ↔ k ∈ ({8, 16, 24} : Finset ℕ) := by
  rcases le_or_gt k 24 with hk24 | hk24
  · interval_cases k <;> decide
  · simp only [Nat.choose_eq_zero_of_lt hk24, Nat.zero_mod, Finset.mem_insert,
      Finset.mem_singleton]
    omega

/-- Modulo-$2$ reduction of Ramanujan's $\tau(n + 1)$ to the frequency-restricted partition count
$F_{\{8, 16, 24\}}(n)$. -/
theorem ramanujanTau_succ_modEq_freqRestrictedCount_two (n : ℕ) :
    ModularForm.ramanujanTau (n + 1) ≡ (freqRestrictedCount {8, 16, 24} n : ℤ) [ZMOD 2] := by
  rw [← tauGen_twentyFour (n + 1)]
  have h := tauGen_natCast_succ_modEq_freqRestrictedCount_two 24 n
  have hset : {a : ℕ | 1 ≤ a ∧ a ≤ 24 ∧ Nat.choose 24 a % 2 = 1} = ({8, 16, 24} : Set ℕ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha1, _, ha_mod⟩
      have hmem : a ∈ ({8, 16, 24} : Finset ℕ) :=
        (choose_twentyFour_mod_two_eq_one_iff ha1).mp ha_mod
      simpa using hmem
    · rintro (rfl | rfl | rfl) <;> decide
  rw [hset] at h
  exact h

/-- Whenever $8 \nmid n$, $F_{\{8, 16, 24\}}(n) = 0$. -/
theorem freqRestrictedCount_eight_sixteen_twentyFour_eq_zero_of_not_dvd {n : ℕ} (hn : ¬ 8 ∣ n) :
    freqRestrictedCount {8, 16, 24} n = 0 := by
  refine freqRestrictedCount_eq_zero_of_forall_dvd (c := 8) (fun x hx ↦ ?_) hn
  rcases hx with rfl | rfl | rfl <;> decide

/-- Scaling bijection $F_{\{8, 16, 24\}}(8m) = R_4(m)$ for all $m \in \mathbb{N}$. -/
theorem freqRestrictedCount_eight_sixteen_twentyFour_mul (m : ℕ) :
    freqRestrictedCount {8, 16, 24} (8 * m) = Nat.Partition.regularPartitionCount 4 m := by
  have hset : ({8, 16, 24} : Set ℕ) = (8 * ·) '' Set.Icc 1 3 := by
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Icc]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
    · rintro ⟨d, ⟨hd1, hd3⟩, rfl⟩
      interval_cases d <;> simp
  rw [hset, freqRestrictedCount_image_mul 8 (by decide),
    freqRestrictedCount_Icc_eq_card_countRestricted,
    regularPartitionCount_eq_card_countRestricted (by decide)]

/-- Generating series identity for $4$-regular partitions in $\mathbb{Z}\llbracket X \rrbracket$:
$\sum_{n=0}^{\infty} R_4(n) X^n = \bigl(\sum_{n=0}^{\infty} q(n) X^n\bigr)
\bigl(\sum_{n=0}^{\infty} q(n) X^{2n}\bigr)$. -/
theorem regularPartitionSeries_four_eq_distinct_mul_expand_two :
    Nat.Partition.regularPartitionSeries ℤ 4 =
      Nat.Partition.distinctsSeries ℤ *
        PowerSeries.expand 2 (by decide) (Nat.Partition.distinctsSeries ℤ) := by
  refine (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel ?_
  calc Nat.Partition.regularPartitionSeries ℤ 4 * PowerSeries.pentagonalSeries ℤ
    _ = PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries ℤ) :=
        Nat.Partition.regularPartitionSeries_mul_pentagonalSeries ℤ (by decide)
    _ = PowerSeries.expand 2 (by decide)
          (PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ)) := by
        rw [show PowerSeries.expand 4 (by decide) (PowerSeries.pentagonalSeries ℤ) =
            PowerSeries.expand (2 * 2) (by decide) (PowerSeries.pentagonalSeries ℤ) from rfl,
          PowerSeries.expand_mul]
    _ = PowerSeries.expand 2 (by decide)
          (Nat.Partition.distinctsSeries ℤ * PowerSeries.pentagonalSeries ℤ) := by
        rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries ℤ]
    _ = PowerSeries.expand 2 (by decide) (Nat.Partition.distinctsSeries ℤ) *
          (Nat.Partition.distinctsSeries ℤ * PowerSeries.pentagonalSeries ℤ) := by
        rw [map_mul, Nat.Partition.distinctsSeries_mul_pentagonalSeries ℤ]
    _ = Nat.Partition.distinctsSeries ℤ *
          PowerSeries.expand 2 (by decide) (Nat.Partition.distinctsSeries ℤ) *
          PowerSeries.pentagonalSeries ℤ := by
        ring

/-- Convolution identity for $4$-regular (or frequency-$\le 3$) partitions in terms of distinct
partition counts $q(n)$:
$d_3(n) = \sum_{s=0}^{\lfloor n/2 \rfloor} q(n - 2s) q(s)$. -/
theorem card_countRestricted_four_eq_sum_distinct (n : ℕ) :
    (Nat.Partition.countRestricted n 4).card =
      ∑ s ∈ Finset.range (n / 2 + 1),
        (Nat.Partition.distincts (n - 2 * s)).card * (Nat.Partition.distincts s).card := by
  apply Nat.cast_injective (R := ℤ)
  rw [← regularPartitionCount_eq_card_countRestricted (by decide),
    ← Nat.Partition.coeff_regularPartitionSeries ℤ 4 n,
    regularPartitionSeries_four_eq_distinct_mul_expand_two,
    mul_comm, coeff_expand_two_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Nat.Partition.coeff_distinctsSeries, Nat.Partition.coeff_distinctsSeries,
    Nat.cast_mul, mul_comm]

/-- Modulo-$2$ parity equivalence between distinct-part partition numbers $q(s)$ and Euler's
pentagonal coefficients $\omega(s)$: $q(s) \equiv \omega(s) \pmod 2$. -/
theorem distinctPartitionCount_modEq_eulerOmega_two (s : ℕ) :
    ((Nat.Partition.distincts s).card : ℤ) ≡ eulerOmega s [ZMOD 2] := by
  have hseries :
      Nat.Partition.distinctsSeries (ZMod 2) = PowerSeries.pentagonalSeries (ZMod 2) := by
    refine (PowerSeries.isUnit_pentagonalSeries (ZMod 2)).mul_right_cancel ?_
    rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries (ZMod 2),
      ← PowerSeries.pentagonalSeries_pow_prime_zmod Nat.prime_two, sq]
  change ((Nat.Partition.distincts s).card : ℤ) ≡ eulerOmega s [ZMOD ((2 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast,
    ← Nat.Partition.coeff_distinctsSeries (ZMod 2) s, hseries, eulerOmega_def]
  have hmap := congrArg (PowerSeries.coeff s)
    (PowerSeries.map_pentagonalSeries (Int.castRingHom (ZMod 2)))
  simpa only [PowerSeries.coeff_map, eq_intCast] using hmap.symm

/-- Modulo-$2$ convolution congruence for $d_3(n)$:
$d_3(n) \equiv \sum_{s=0}^{\lfloor n/2 \rfloor} q(n - 2s) \omega(s) \pmod 2$. -/
theorem card_countRestricted_four_modEq_sum_distinct_eulerOmega (n : ℕ) :
    ((Nat.Partition.countRestricted n 4).card : ℤ) ≡
      ∑ s ∈ Finset.range (n / 2 + 1),
        ((Nat.Partition.distincts (n - 2 * s)).card : ℤ) * eulerOmega s [ZMOD 2] := by
  change ((Nat.Partition.countRestricted n 4).card : ℤ) ≡ _ [ZMOD ((2 : ℕ) : ℤ)]
  rw [card_countRestricted_four_eq_sum_distinct, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs := (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (distinctPartitionCount_modEq_eulerOmega_two s)
  rw [Int.cast_natCast] at hs
  rw [hs]

section TriangularParity

attribute [local instance 10] Classical.propDecidable

/-- Triangular-number indicator identity for the convolution of $q$ and $\omega$:
$\sum_{s=0}^{\lfloor n/2 \rfloor} q(n - 2s) \omega(s) = 1$ if $n = m(m + 1)/2$ for some
$m \in \mathbb{N}$ and $0$ otherwise. -/
theorem sum_distinctPartitionCount_mul_eulerOmega (n : ℕ) :
    ∑ s ∈ Finset.range (n / 2 + 1),
        ((Nat.Partition.distincts (n - 2 * s)).card : ℤ) * eulerOmega s =
      if ∃ m : ℕ, n = m * (m + 1) / 2 then 1 else 0 := by
  have hseries :
      PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) *
          Nat.Partition.distinctsSeries ℤ =
        PowerSeries.ramanujanPsi ℤ := by
    refine (PowerSeries.isUnit_pentagonalSeries ℤ).mul_right_cancel ?_
    rw [mul_assoc, Nat.Partition.distinctsSeries_mul_pentagonalSeries ℤ,
      mul_comm (PowerSeries.ramanujanPsi ℤ), PowerSeries.pentagonalSeries_mul_ramanujanPsi, sq]
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [coeff_expand_two_mul] at hcoeff
  have hcongr :
      (∑ s ∈ Finset.range (n / 2 + 1),
          ((Nat.Partition.distincts (n - 2 * s)).card : ℤ) * eulerOmega s) =
        ∑ s ∈ Finset.range (n / 2 + 1),
          (PowerSeries.pentagonalSeries ℤ).coeff s *
            (Nat.Partition.distinctsSeries ℤ).coeff (n - 2 * s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.Partition.coeff_distinctsSeries, eulerOmega_def, mul_comm]
  rw [hcongr, hcoeff]
  by_cases htri : ∃ m : ℕ, n = m * (m + 1) / 2
  · rw [ite_eq_left htri]
    obtain ⟨m, rfl⟩ := htri
    exact PowerSeries.coeff_ramanujanPsi_tri ℤ m
  · rw [ite_eq_right htri]
    push Not at htri
    exact PowerSeries.coeff_ramanujanPsi_eq_zero ℤ fun k hk ↦ htri k hk.symm

/-- Parity characterization of the $4$-regular partition function $R_4(n)$:
$R_4(n) \bmod 2$ equals $1$ if $n$ is a triangular number $m(m + 1)/2$ and $0$ otherwise. -/
theorem regularPartitionCount_four_mod_two (n : ℕ) :
    Nat.Partition.regularPartitionCount 4 n % 2 =
      if ∃ m : ℕ, n = m * (m + 1) / 2 then 1 else 0 := by
  have hmod :
      ((Nat.Partition.regularPartitionCount 4 n : ℤ)) ≡
        (if ∃ m : ℕ, n = m * (m + 1) / 2 then (1 : ℤ) else 0) [ZMOD 2] := by
    rw [regularPartitionCount_eq_card_countRestricted (by decide),
      ← sum_distinctPartitionCount_mul_eulerOmega n]
    exact card_countRestricted_four_modEq_sum_distinct_eulerOmega n
  have hnat : Nat.Partition.regularPartitionCount 4 n ≡
      (if ∃ m : ℕ, n = m * (m + 1) / 2 then 1 else 0) [MOD 2] := by
    rw [← Int.natCast_modEq_iff]
    split_ifs at hmod ⊢
    · exact hmod
    · exact hmod
  rw [Nat.ModEq] at hnat
  split_ifs at hnat ⊢ <;> omega

/-- Congruence form of the parity characterization of $R_4(n)$:
$R_4(n) \equiv \mathbf{1}_{n = m(m + 1)/2} \pmod 2$. -/
theorem regularPartitionCount_four_modEq_two (n : ℕ) :
    Nat.Partition.regularPartitionCount 4 n ≡
      (if ∃ m : ℕ, n = m * (m + 1) / 2 then 1 else 0) [MOD 2] := by
  rw [Nat.ModEq, regularPartitionCount_four_mod_two]
  split_ifs <;> decide

end TriangularParity

/-- Ewell's parity characterization of Ramanujan's tau function:
$\tau(n)$ is odd if and only if $n$ is an odd square $(2m + 1)^2$. -/
theorem odd_ramanujanTau_iff_exists_odd_sq (n : ℕ) :
    Odd (ModularForm.ramanujanTau n) ↔ ∃ m : ℕ, n = (2 * m + 1) ^ 2 := by
  classical
  rcases n with _ | k
  · simp only [ModularForm.ramanujanTau_zero, Int.not_odd_zero, false_iff, not_exists]
    intro m hm
    have hpos : 0 < (2 * m + 1) ^ 2 := by positivity
    omega
  · rw [← ZMod.intCast_eq_one_iff_odd]
    have hcongr :=
      (ZMod.intCast_eq_intCast_iff _ _ 2).mpr (ramanujanTau_succ_modEq_freqRestrictedCount_two k)
    rw [Int.cast_natCast] at hcongr
    rw [hcongr]
    by_cases h8 : 8 ∣ k
    · obtain ⟨q, rfl⟩ := h8
      rw [freqRestrictedCount_eight_sixteen_twentyFour_mul, ZMod.natCast_eq_one_iff_odd,
        Nat.odd_iff, regularPartitionCount_four_mod_two]
      have htri_iff : (∃ m : ℕ, q = m * (m + 1) / 2) ↔ ∃ m : ℕ, 8 * q + 1 = (2 * m + 1) ^ 2 := by
        refine exists_congr fun m ↦ ?_
        have h2 : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
        have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2
        constructor <;> intro h <;> nlinarith
      simpa using htri_iff
    · rw [freqRestrictedCount_eight_sixteen_twentyFour_eq_zero_of_not_dvd h8, Nat.cast_zero]
      constructor
      · intro h0
        norm_num at h0
      · rintro ⟨m, hm⟩
        exfalso
        apply h8
        have h2 : 2 ∣ m * (m + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self m)
        have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' h2
        refine ⟨m * (m + 1) / 2, ?_⟩
        nlinarith

/-- Glaisher's frequency-restriction equivalence for $(t + 1)$-regular partitions:
$R_{t + 1}(n) = F_{[1, t]}(n)$ for all $t, n \in \mathbb{N}$. -/
theorem regularPartitionCount_succ_eq_freqRestrictedCount (t n : ℕ) :
    Nat.Partition.regularPartitionCount (t + 1) n = freqRestrictedCount (Set.Icc 1 t) n := by
  rw [regularPartitionCount_eq_card_countRestricted (Nat.succ_pos t),
    freqRestrictedCount_Icc_eq_card_countRestricted]

/-! ### 4. Parity of $\tau_{2k}(2n)$, $\tau_{14}(2n+1)$, $\tau_6(2n+1)$, and $R_{2^s}(n)$ -/

/-- Over $\mathbb{Z}/2\mathbb{Z}$, squaring a formal power series $f \in \mathbb{Z}\llbracket X
\rrbracket$ agrees with substituting $X^2$: $f(X)^2 \equiv f(X^2) \pmod 2$. -/
theorem powerSeries_sq_map_zmod_two (f : ℤ⟦X⟧) :
    (f ^ 2).map (Int.castRingHom (ZMod 2)) =
      (PowerSeries.expand 2 (by decide) f).map (Int.castRingHom (ZMod 2)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [map_pow, PowerSeries.map_expand]
  simpa [ZMod.card 2] using
    (FiniteField.PowerSeries.expand_card (K := ZMod 2)
      (f.map (Int.castRingHom (ZMod 2)))).symm

/-- Parity vanishing at even arguments for even-index generalized tau functions:
$\tau_{2k}(2n) \equiv 0 \pmod 2$ for every $k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem tauGen_two_mul_two_mul_modEq_zero (k : ℤ) (n : ℕ) :
    tauGen (2 * k) (2 * n) ≡ 0 [ZMOD 2] := by
  rcases n with _ | m
  · simp [Int.ModEq.refl]
  · change tauGen (2 * k) (2 * (m + 1)) ≡ 0 [ZMOD ((2 : ℕ) : ℤ)]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, tauGen_succ,
      show (2 : ℤ) * k = k + k from two_mul k, tauGenUnitSeries_add, ← sq,
      ← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
    have hcoeff := congrArg (PowerSeries.coeff (2 * m + 1))
      (powerSeries_sq_map_zmod_two (tauGenUnitSeries k))
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _
      (by omega), map_zero] at hcoeff
    simpa only [eq_intCast] using hcoeff

/-- In $(\mathbb{Z}/2\mathbb{Z})\llbracket X \rrbracket$, the $2^s$-regular partition generating
series equals $\bigl(\prod_{m=1}^{\infty} (1 - X^m)\bigr)^{2^s - 1}$ for every $s \ge 1$. -/
theorem regularPartitionSeries_two_pow_zmod {s : ℕ} (hs : 1 ≤ s) :
    Nat.Partition.regularPartitionSeries (ZMod 2) (2 ^ s) =
      (PowerSeries.pentagonalSeries (ZMod 2)) ^ (2 ^ s - 1) := by
  refine (PowerSeries.isUnit_pentagonalSeries (ZMod 2)).mul_right_cancel ?_
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  rw [Nat.Partition.regularPartitionSeries_mul_pentagonalSeries (ZMod 2)
    (pow_ne_zero s (by decide))]
  change PowerSeries.expand (2 ^ s) (pow_ne_zero s (Fact.out : Nat.Prime 2).ne_zero)
    (PowerSeries.pentagonalSeries (ZMod 2)) = _
  rw [← pentagonalSeries_pow_prime_pow_zmod 2 s hs, ← pow_succ, Nat.sub_add_cancel hpow]

/-- Parity congruence for $\tau_{14}(2n + 1)$:
$\tau_{14}(2n + 1) \equiv R_8(n) \pmod 2$ for every $n \in \mathbb{N}$. -/
theorem tauGen_fourteen_two_mul_add_one_modEq_two (n : ℕ) :
    tauGen 14 (2 * n + 1) ≡ (Nat.Partition.regularPartitionCount 8 n : ℤ) [ZMOD 2] := by
  change tauGen 14 (2 * n + 1) ≡
    (Nat.Partition.regularPartitionCount 8 n : ℤ) [ZMOD ((2 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, tauGen_succ,
    show (14 : ℤ) = ((14 : ℕ) : ℤ) from rfl, tauGenUnitSeries_natCast,
    show (14 : ℕ) = 7 * 2 by norm_num, pow_mul]
  have h7 : (PowerSeries.pentagonalSeries (ZMod 2)) ^ 7 =
      Nat.Partition.regularPartitionSeries (ZMod 2) 8 :=
    (regularPartitionSeries_two_pow_zmod (s := 3) (by decide)).symm
  have hmap : ((PowerSeries.pentagonalSeries ℤ ^ 7) ^ 2).map (Int.castRingHom (ZMod 2)) =
      PowerSeries.expand 2 (by decide) (Nat.Partition.regularPartitionSeries (ZMod 2) 8) := by
    rw [powerSeries_sq_map_zmod_two, PowerSeries.map_expand, map_pow,
      PowerSeries.map_pentagonalSeries, h7]
  have hcoeff := congrArg (PowerSeries.coeff (2 * n)) hmap
  rw [PowerSeries.coeff_map, eq_intCast] at hcoeff
  rw [hcoeff, PowerSeries.coeff_expand_mul, Nat.Partition.coeff_regularPartitionSeries]

section TriangularParitySix

attribute [local instance 10] Classical.propDecidable

/-- Parity characterization of $\tau_6(2n + 1)$:
$\tau_6(2n + 1) \equiv 1 \pmod 2$ if $n$ is a triangular number $m(m + 1)/2$ and $0 \pmod 2$
otherwise. -/
theorem tauGen_six_two_mul_add_one_modEq_two (n : ℕ) :
    tauGen 6 (2 * n + 1) ≡ (if ∃ m : ℕ, n = m * (m + 1) / 2 then 1 else 0) [ZMOD 2] := by
  have hreg :
      tauGen 6 (2 * n + 1) ≡ (Nat.Partition.regularPartitionCount 4 n : ℤ) [ZMOD 2] := by
    change tauGen 6 (2 * n + 1) ≡
      (Nat.Partition.regularPartitionCount 4 n : ℤ) [ZMOD ((2 : ℕ) : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, tauGen_succ,
      show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, tauGenUnitSeries_natCast,
      show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]
    have h3 : (PowerSeries.pentagonalSeries (ZMod 2)) ^ 3 =
        Nat.Partition.regularPartitionSeries (ZMod 2) 4 :=
      (regularPartitionSeries_two_pow_zmod (s := 2) (by decide)).symm
    have hmap : ((PowerSeries.pentagonalSeries ℤ ^ 3) ^ 2).map (Int.castRingHom (ZMod 2)) =
        PowerSeries.expand 2 (by decide) (Nat.Partition.regularPartitionSeries (ZMod 2) 4) := by
      rw [powerSeries_sq_map_zmod_two, PowerSeries.map_expand, map_pow,
        PowerSeries.map_pentagonalSeries, h3]
    have hcoeff := congrArg (PowerSeries.coeff (2 * n)) hmap
    rw [PowerSeries.coeff_map, eq_intCast] at hcoeff
    rw [hcoeff, PowerSeries.coeff_expand_mul, Nat.Partition.coeff_regularPartitionSeries]
  refine hreg.trans ?_
  have h4 := regularPartitionCount_four_modEq_two n
  rw [← Int.natCast_modEq_iff] at h4
  split_ifs at h4 ⊢ <;> simpa using h4

end TriangularParitySix

/-- Glaisher's binomial parity identity:
$\binom{n}{k} \bmod 2$ vanishes if $n$ is even and $k$ is odd, and equals
$\binom{\lfloor n/2 \rfloor}{\lfloor k/2 \rfloor} \bmod 2$ otherwise. -/
theorem choose_mod_two_eq (n k : ℕ) :
    Nat.choose n k % 2 =
      if Even n ∧ Odd k then 0 else Nat.choose (n / 2) (k / 2) % 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlucas : Nat.choose n k % 2 =
      (Nat.choose (n % 2) (k % 2) * Nat.choose (n / 2) (k / 2)) % 2 :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [hlucas]
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd k with hk | hk
  · have hcond : ¬ (Even n ∧ Odd k) := fun h ↦ (Nat.not_odd_iff_even.mpr hk) h.2
    rw [ite_eq_right hcond, Nat.even_iff.mp hn, Nat.even_iff.mp hk, Nat.choose_self, one_mul]
  · have hcond : Even n ∧ Odd k := ⟨hn, hk⟩
    rw [ite_eq_left hcond, Nat.even_iff.mp hn, Nat.odd_iff.mp hk, Nat.choose_zero_succ, zero_mul,
      Nat.zero_mod]
  · have hcond : ¬ (Even n ∧ Odd k) := fun h ↦ (Nat.not_even_iff_odd.mpr hn) h.1
    rw [ite_eq_right hcond, Nat.odd_iff.mp hn, Nat.even_iff.mp hk, Nat.choose_zero_right, one_mul]
  · have hcond : ¬ (Even n ∧ Odd k) := fun h ↦ (Nat.not_even_iff_odd.mpr hn) h.1
    rw [ite_eq_right hcond, Nat.odd_iff.mp hn, Nat.odd_iff.mp hk, Nat.choose_self, one_mul]

/-- For every $s \ge 1$ and $0 \le k \le 2^s - 1$, $\binom{2^s - 1}{k}$ is odd. -/
theorem choose_two_pow_sub_one_mod_two {s : ℕ} (hs : 1 ≤ s) {k : ℕ} (hk : k ≤ 2 ^ s - 1) :
    Nat.choose (2 ^ s - 1) k % 2 = 1 := by
  induction s, hs using Nat.le_induction generalizing k with
  | base =>
    have hk' : k ≤ 1 := by simpa using hk
    interval_cases k <;> decide
  | succ s _ ih =>
    have h2 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    have hodd : ¬ Even (2 ^ (s + 1) - 1) := by
      rw [Nat.not_even_iff_odd, pow_succ']
      exact ⟨2 ^ s - 1, by omega⟩
    have hdiv : (2 ^ (s + 1) - 1) / 2 = 2 ^ s - 1 := by
      rw [pow_succ']
      omega
    rw [choose_mod_two_eq, ite_eq_right (fun h ↦ hodd h.1), hdiv]
    refine ih ?_
    rw [pow_succ'] at hk
    omega

/-- Modulo-$2$ congruence relating $2^s$-regular partition counts and $\tau_{2^s - 1}$:
$R_{2^s}(n) \equiv \tau_{2^s - 1}(n + 1) \pmod 2$ for every $s \ge 1$ and $n \in \mathbb{N}$. -/
theorem regularPartitionCount_two_pow_modEq_tauGen {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    (Nat.Partition.regularPartitionCount (2 ^ s) n : ℤ) ≡
      tauGen ((2 : ℤ) ^ s - 1) (n + 1) [ZMOD 2] := by
  have hpow : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hsub : (2 : ℤ) ^ s - 1 = ((2 ^ s - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hpow]
    push_cast
    rfl
  rw [hsub]
  have htau := tauGen_natCast_succ_modEq_freqRestrictedCount_two (2 ^ s - 1) n
  have hset :
      {a : ℕ | 1 ≤ a ∧ a ≤ 2 ^ s - 1 ∧ Nat.choose (2 ^ s - 1) a % 2 = 1} =
        Set.Icc 1 (2 ^ s - 1) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, choose_two_pow_sub_one_mod_two hs h.2⟩⟩
  rw [hset, ← regularPartitionCount_succ_eq_freqRestrictedCount, Nat.sub_add_cancel hpow] at htau
  exact htau.symm

end Papers.arxiv_2509_26559
