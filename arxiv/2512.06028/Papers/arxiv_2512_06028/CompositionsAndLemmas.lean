module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamyar Sepehri Pirayvatloo, Kazem Haghnejad
   Azar, "The Relationship Between Euler Numbers and Bernoulli Numbers with Ordered Partitions",
   arXiv:2512.06028 (v1), https://arxiv.org/abs/2512.06028. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2512_06028.Defs

import Mathlib.Analysis.PSeriesComplex
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Background Identities, Composition Recurrences, and Intermediate Lemmas

This module formalizes the classical background formulas of Section 2 and the intermediate
combinatorial and recursive identities of Section 3 of `arXiv:2512.06028v1`, formalized under
standard Lean axioms.

## Main declarations

- `faulhaber_sum_pow`: Faulhaber's formula expressing `∑_{k = 1}^{n - 1} k^r` via Bernoulli
  numbers and factorials.
- `generalizedHarmonic_eq_riemannZeta_sub`: representation of the generalized harmonic sum
  `H_m^s = ∑_{k = 1}^m k^{-s}` as `ζ(s) - ∑_{n = 0}^∞ (n + m + 1)^{-s}` for `1 < Re(s)`.
- `bernoulliAuxCoeff_eq_rec`, `bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec`,
  `eulerAuxCoeff_eq_rec`, `eulerAuxCoeff_eq_eulerAuxCoeffRec`: equivalence between the ordered
  partition sums `K_b(n)`, `K_e(n)` and their recursive definitions.
- `SatisfiesTripleRules`, `triple_rules_prefix_and_sum`, `composition_satisfiesTripleRules`:
  the triple-rule index correspondence for iterated Hurwitz-zeta expansion chains.
- `expansionCoeff_rec_step`, `expansionCoeff_add_two`: recursive decomposition of `g(m₀ + n, m₀)`
  and explicit two-step expansion `g(m₀ + 2, m₀) = j(m₀, 1) j(m₀ + 1, 1) + j(m₀, 2)`.
- `transitionKernel_eq_factorial`, `compositionChainWeight_eq`, `expansionCoeff_eq`,
  `bernoulliAuxCoeff_three`: closed-form factorial evaluation of `j(a, b)`, `T_λ(m₀)`,
  `g(n + m₀, m₀)`, and the value `K_b(3) = -31 / 15120`.
- `gammaExpansionCoeff_eq_bernoulliAuxCoeff`, `gammaExpansionCoeff_eq_neg_natBeta_mul`,
  `gammaExpansionCoeff_rec`: relationships linking `a_n` to `K_b(n)`, `g(n + m₀, m₀)`, and the
  binomial recurrence for `a_n`.

## Source correspondence

- Section 2.2 (Bernoulli numbers): `faulhaber_sum_pow`.
- Section 2.5 (Hurwitz zeta function): `generalizedHarmonic_eq_riemannZeta_sub`.
- Section 3, Eqs. (13)–(14) & Section 3.4, Eqs. (36)–(37): `bernoulliAuxCoeff_eq_rec`,
  `bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec`, `eulerAuxCoeff_eq_rec`,
  `eulerAuxCoeff_eq_eulerAuxCoeffRec`.
- Section 3.2 (Result, Eqs. (17)–(20)): `expansionCoeff_rec_step` and `expansionCoeff_add_two`
  formalize the combinatorial recurrence and two-step expansion for `g(m₀ + n, m₀)`; the analytic
  Hurwitz-zeta infinite series in Eqs. (19)–(20) is omitted because it diverges for every finite
  `x` due to factorial growth of `g(z + m₀, m₀)` (see `Papers/arxiv_2512_06028/README.md`).
- Section 3.2 (Lemma 1): `SatisfiesTripleRules`, `triple_rules_prefix_and_sum`,
  `composition_satisfiesTripleRules`.
- Section 3.2 (Lemma 2, Eq. (22)): `transitionKernel_eq_factorial`, `compositionChainWeight_eq`,
  `expansionCoeff_eq`, `bernoulliAuxCoeff_three`.
- Section 3.2 (Lemma 4, Eq. (27)) & Section 3.3 (Eq. (32)):
  `gammaExpansionCoeff_eq_bernoulliAuxCoeff`, `gammaExpansionCoeff_eq_neg_natBeta_mul`.
- Section 3.2 (Lemma 5, Eq. (29)): `gammaExpansionCoeff_rec`.
-/

public section

namespace Papers.arxiv_2512_06028

/-! ### Section 2: Classical Background Identities -/

/-- Faulhaber's power-sum formula expressing `∑_{k = 1}^{n - 1} k^r` for `1 ≤ r` in terms of
Bernoulli numbers and factorials. -/
theorem faulhaber_sum_pow (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ r) =
      ∑ k ∈ Finset.range (r + 1),
        bernoulli k * (r.factorial : ℚ) * (n : ℚ) ^ (r - k + 1) /
          ((k.factorial : ℚ) * ((r - k + 1).factorial : ℚ)) := by
  have hsum_eq : (∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ r) = ∑ k ∈ Finset.range n, (k : ℚ) ^ r := by
    cases n with
    | zero => simp
    | succ m =>
      have hr0 : r ≠ 0 := by omega
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow hr0, add_zero]
      have hmap : Finset.Ico 1 (m + 1) = (Finset.range m).map (addLeftEmbedding 1) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · rintro ⟨hx1, hxm⟩
          exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨y, hym, rfl⟩
          omega
      rw [hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [Nat.add_comm]
  rw [hsum_eq, sum_range_pow]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hk_le' : k ≤ r + 1 := by omega
  have hsub : r + 1 - k = r - k + 1 := by omega
  have hchoose : ((r + 1).choose k : ℚ) =
      ((r + 1).factorial : ℚ) / ((k.factorial : ℚ) * ((r - k + 1).factorial : ℚ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hk_le',
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hk_le') (by positivity),
      Nat.cast_mul, hsub]
  have hfact_succ : ((r + 1).factorial : ℚ) = (r + 1 : ℚ) * (r.factorial : ℚ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hr1_ne : (r + 1 : ℚ) ≠ 0 := by positivity
  have hk_ne : (k.factorial : ℚ) ≠ 0 := by positivity
  have hrk_ne : ((r - k + 1).factorial : ℚ) ≠ 0 := by positivity
  rw [hchoose, hsub, hfact_succ]
  field_simp

/-- Representation of the generalized harmonic sum `H_m^s = ∑_{k = 1}^m k^{-s}` as the difference
between the Riemann zeta function `ζ(s)` and the shifted Hurwitz zeta series
`∑_{n = 0}^∞ (n + m + 1)^{-s}` for `1 < Re(s)`. -/
theorem generalizedHarmonic_eq_riemannZeta_sub (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (∑ k ∈ Finset.Icc 1 m, (1 : ℂ) / (k : ℂ) ^ s) =
      riemannZeta s - ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + m + 1) ^ s := by
  have hsumm0 : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ s) := by
    rwa [Complex.summable_one_div_nat_cpow]
  have hsumm : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsumm0
  have hsplit := hsumm.sum_add_tsum_nat_add m
  rw [← zeta_eq_tsum_one_div_nat_add_one_cpow hs] at hsplit
  have hfin : (∑ i ∈ Finset.range m, (1 : ℂ) / ((i : ℂ) + 1) ^ s) =
      ∑ k ∈ Finset.Icc 1 m, (1 : ℂ) / (k : ℂ) ^ s := by
    have hmap : Finset.Icc 1 m = (Finset.range m).map (addLeftEmbedding 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      constructor
      · rintro ⟨hx1, hxm⟩
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hym, rfl⟩
        omega
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.add_comm]
  have htail : (∑' i : ℕ, (1 : ℂ) / (((i + m : ℕ) : ℂ) + 1) ^ s) =
      ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + m + 1) ^ s := by
    refine tsum_congr fun i ↦ ?_
    simp [Nat.cast_add, add_assoc]
  rw [hfin, htail] at hsplit
  exact eq_sub_of_add_eq hsplit

/-! ### Section 3: Composition Splitting and Auxiliary Recurrences -/

private def appendLastBlock (n : ℕ) (k : Fin (n + 1)) (c : Composition (n - k.1)) :
    Composition (n + 1) :=
  (c.append (Composition.single (k.1 + 1) k.1.succ_pos)).cast (by omega)

private def splitLastBlock (n : ℕ) (c : Composition (n + 1)) :
    Σ k : Fin (n + 1), Composition (n - k.1) :=
  have hne : c.blocks ≠ [] := by
    intro h
    have hsum := c.blocks_sum
    simp [h] at hsum
  have hb_pos : 0 < c.blocks.getLast hne := c.blocks_pos (List.getLast_mem hne)
  have hblocks_eq : c.blocks.dropLast ++ [c.blocks.getLast hne] = c.blocks :=
    List.dropLast_append_getLast hne
  have hsum_split : c.blocks.dropLast.sum + c.blocks.getLast hne = n + 1 := by
    have h := congrArg List.sum hblocks_eq
    simpa [List.sum_append, c.blocks_sum] using h
  ⟨⟨c.blocks.getLast hne - 1, by omega⟩,
    { blocks := c.blocks.dropLast
      blocks_pos := fun hi ↦ c.blocks_pos (List.mem_of_mem_dropLast hi)
      blocks_sum := by dsimp only; omega }⟩

private def lastBlockEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), Composition (n - k.1)) ≃ Composition (n + 1) where
  toFun p := appendLastBlock n p.1 p.2
  invFun c := splitLastBlock n c
  left_inv := by
    rintro ⟨k, c⟩
    have hne : (appendLastBlock n k c).blocks ≠ [] := by
      simp [appendLastBlock]
    have hlast : (appendLastBlock n k c).blocks.getLast hne = k.1 + 1 := by
      simp [appendLastBlock]
    have hdrop : (appendLastBlock n k c).blocks.dropLast = c.blocks := by
      simp [appendLastBlock]
    have hk : (splitLastBlock n (appendLastBlock n k c)).1 = k := by
      ext
      simp [splitLastBlock, hlast]
    rcases hsplit : splitLastBlock n (appendLastBlock n k c) with ⟨k', c'⟩
    rw [hsplit] at hk
    dsimp only at hk
    subst hk
    dsimp only
    rw [hsplit]
    congr 1
    apply Composition.ext
    have hc' : c'.blocks = (splitLastBlock n (appendLastBlock n k' c)).2.blocks := by
      rw [hsplit]
    rw [hc']
    simpa [splitLastBlock] using hdrop
  right_inv c := by
    apply Composition.ext
    have hne : c.blocks ≠ [] := by
      intro h
      have hsum := c.blocks_sum
      simp [h] at hsum
    have hb_pos : 0 < c.blocks.getLast hne := c.blocks_pos (List.getLast_mem hne)
    dsimp only
    change c.blocks.dropLast ++ [c.blocks.getLast hne - 1 + 1] = c.blocks
    have hsub : c.blocks.getLast hne - 1 + 1 = c.blocks.getLast hne := by omega
    rw [hsub]
    exact List.dropLast_append_getLast hne

private lemma prod_blocksFun_eq_list_prod {m : ℕ} (w : ℕ → ℚ) (c : Composition m) :
    (∏ i : Fin c.length, w (c.blocksFun i)) = (c.blocks.map w).prod := by
  have h : (List.ofFn fun i : Fin c.length ↦ w (c.blocksFun i)) = c.blocks.map w := by
    rw [← c.ofFn_blocksFun, List.map_ofFn]
    rfl
  rw [← List.prod_ofFn, h]

private lemma signed_composition_prod_rec (w : ℕ → ℚ) (n : ℕ) :
    (∑ c : Composition (n + 1), (-1 : ℚ) ^ c.length * ∏ i : Fin c.length, w (c.blocksFun i)) =
      -∑ n' ∈ Finset.range (n + 1),
        (∑ c : Composition n', (-1 : ℚ) ^ c.length * ∏ i : Fin c.length, w (c.blocksFun i)) *
          w (n + 1 - n') := by
  rw [← (lastBlockEquiv n).sum_comp, Fintype.sum_sigma]
  have hterm : ∀ (k : Fin (n + 1)) (c : Composition (n - k.1)),
      (-1 : ℚ) ^ (lastBlockEquiv n ⟨k, c⟩).length *
          ∏ i : Fin (lastBlockEquiv n ⟨k, c⟩).length,
            w ((lastBlockEquiv n ⟨k, c⟩).blocksFun i) =
        -((-1 : ℚ) ^ c.length * ∏ i : Fin c.length, w (c.blocksFun i)) * w (k.1 + 1) := by
    intro k c
    rw [prod_blocksFun_eq_list_prod, prod_blocksFun_eq_list_prod]
    have hblocks : (lastBlockEquiv n ⟨k, c⟩).blocks = c.blocks ++ [k.1 + 1] := by
      simp [lastBlockEquiv, appendLastBlock]
    have hlen : (lastBlockEquiv n ⟨k, c⟩).length = c.length + 1 := by
      simp [Composition.length, hblocks]
    rw [hblocks, hlen, pow_succ, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ -((∑ c : Composition (n - k),
      (-1 : ℚ) ^ c.length * ∏ i : Fin c.length, w (c.blocksFun i)) * w (k + 1))),
    Finset.sum_neg_distrib, neg_inj,
    ← Finset.sum_range_reflect
      (fun k ↦ (∑ c : Composition (n - k),
        (-1 : ℚ) ^ c.length * ∏ i : Fin c.length, w (c.blocksFun i)) * w (k + 1)) (n + 1)]
  refine Finset.sum_congr rfl fun n' hn' ↦ ?_
  have hn'_le : n' ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn')
  have hsub1 : n - (n + 1 - 1 - n') = n' := by omega
  have hsub2 : n - n' + 1 = n + 1 - n' := by omega
  simp only [Nat.add_sub_cancel]
  rw [hsub1, hsub2]

/-- Recurrence relation satisfied by the Bernoulli auxiliary sequence `K_b(n)`. -/
theorem bernoulliAuxCoeff_eq_rec (n : ℕ) :
    bernoulliAuxCoeff (n + 1) =
      -∑ n' ∈ Finset.range (n + 1),
        bernoulliAuxCoeff n' / ((2 * (n + 1 - n') + 1).factorial : ℚ) := by
  let w : ℕ → ℚ := fun b ↦ 1 / ((2 * b + 1).factorial : ℚ)
  have hrewrite : ∀ m : ℕ, bernoulliAuxCoeff m =
      ∑ c : Composition m, (-1 : ℚ) ^ c.length * ∏ i : Fin c.length, w (c.blocksFun i) := by
    intro m
    rw [bernoulliAuxCoeff_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [w, div_eq_mul_inv, Finset.prod_inv_distrib]
  rw [hrewrite (n + 1), signed_composition_prod_rec w n]
  congr 1
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [hrewrite n', div_eq_mul_inv]
  simp [w]

/-- Equivalence between the combinatorial and recursive definitions of `K_b(n)`. -/
theorem bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec (n : ℕ) :
    bernoulliAuxCoeff n = bernoulliAuxCoeffRec n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [bernoulliAuxCoeff_eq_rec, bernoulliAuxCoeffRec_succ]
      congr 1
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [ih n' (Finset.mem_range.mp hn')]

/-- Recurrence relation satisfied by the Euler auxiliary sequence `K_e(n)`. -/
theorem eulerAuxCoeff_eq_rec (n : ℕ) :
    eulerAuxCoeff (n + 1) =
      -∑ n' ∈ Finset.range (n + 1),
        eulerAuxCoeff n' / ((2 * (n + 1 - n')).factorial : ℚ) := by
  let w : ℕ → ℚ := fun b ↦ 1 / ((2 * b).factorial : ℚ)
  have hrewrite : ∀ m : ℕ, eulerAuxCoeff m =
      ∑ c : Composition m, (-1 : ℚ) ^ c.length * ∏ i : Fin c.length, w (c.blocksFun i) := by
    intro m
    rw [eulerAuxCoeff_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [w, div_eq_mul_inv, Finset.prod_inv_distrib]
  rw [hrewrite (n + 1), signed_composition_prod_rec w n]
  congr 1
  refine Finset.sum_congr rfl fun n' _ ↦ ?_
  rw [hrewrite n', div_eq_mul_inv]
  simp [w]

/-- Equivalence between the combinatorial and recursive definitions of `K_e(n)`. -/
theorem eulerAuxCoeff_eq_eulerAuxCoeffRec (n : ℕ) :
    eulerAuxCoeff n = eulerAuxCoeffRec n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [eulerAuxCoeff_eq_rec, eulerAuxCoeffRec_succ]
      congr 1
      refine Finset.sum_congr rfl fun n' hn' ↦ ?_
      rw [ih n' (Finset.mem_range.mp hn')]

/-! ### Section 3.2: Triple Rules, Iterated Expansion, and Closed Forms -/

/-- The triple-rule index condition characterizing valid `k`-step transition chains
`j(a_0, b_0) ... j(a_{k-1}, b_{k-1})` contributing to `g(m₀ + n, m₀)`. -/
def SatisfiesTripleRules (m₀ n k : ℕ) (a b : ℕ → ℕ) : Prop :=
  (∀ i < k, 1 ≤ b i) ∧ a 0 = m₀ ∧ (∀ i, i + 1 < k → a (i + 1) = a i + b i) ∧
    (0 < k → a (k - 1) + b (k - 1) = m₀ + n)

/-- Unfolding formula for `SatisfiesTripleRules`. -/
theorem SatisfiesTripleRules_def (m₀ n k : ℕ) (a b : ℕ → ℕ) :
    SatisfiesTripleRules m₀ n k a b ↔
      (∀ i < k, 1 ≤ b i) ∧ a 0 = m₀ ∧ (∀ i, i + 1 < k → a (i + 1) = a i + b i) ∧
        (0 < k → a (k - 1) + b (k - 1) = m₀ + n) :=
  Iff.rfl

/-- Every index sequence satisfying the triple rules has prefix sums `a_i = m₀ + ∑_{j < i} b_j`,
and for `0 < k` its step sizes sum to `n`. -/
theorem triple_rules_prefix_and_sum {m₀ n k : ℕ} {a b : ℕ → ℕ}
    (h : SatisfiesTripleRules m₀ n k a b) :
    (∀ i < k, a i = m₀ + ∑ j ∈ Finset.range i, b j) ∧ (0 < k → ∑ j ∈ Finset.range k, b j = n) := by
  obtain ⟨_, ha0, hstep, hlast⟩ := h
  have hprefix : ∀ i < k, a i = m₀ + ∑ j ∈ Finset.range i, b j := by
    intro i
    induction i with
    | zero =>
      intro _
      simp [ha0]
    | succ i ih =>
      intro hi
      rw [hstep i hi, ih (by omega), Finset.sum_range_succ, add_assoc]
  refine ⟨hprefix, fun hk ↦ ?_⟩
  have hk_sub : k - 1 < k := by omega
  have hlast' := hlast hk
  rw [hprefix (k - 1) hk_sub, add_assoc] at hlast'
  have hsum_k : ∑ j ∈ Finset.range k, b j = (∑ j ∈ Finset.range (k - 1), b j) + b (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
  omega

/-- Every composition of a positive integer `n` induces index and block sequences satisfying the
triple rules from `m₀` to `m₀ + n`. -/
theorem composition_satisfiesTripleRules {m₀ n : ℕ} (hn : 0 < n) (c : Composition n) :
    SatisfiesTripleRules m₀ n c.length
      (fun i ↦ if i < c.length then m₀ + c.sizeUpTo i else 0)
      (fun i ↦ if h : i < c.length then c.blocksFun ⟨i, h⟩ else 0) := by
  have hlen : 0 < c.length := c.length_pos_of_pos hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [hi, ↓reduceDIte]
    exact c.one_le_blocksFun ⟨i, hi⟩
  · simp [hlen, c.sizeUpTo_zero]
  · intro i hi
    have hi' : i < c.length := by omega
    simp only [hi, hi', ↓reduceDIte]
    rw [c.sizeUpTo_succ hi', Composition.blocksFun]
    simp [add_assoc]
  · intro _
    have hi : c.length - 1 < c.length := by omega
    simp only [hi, ↓reduceDIte, ↓reduceIte]
    have hsucc : (c.length - 1) + 1 = c.length := by omega
    have hstep := c.sizeUpTo_succ hi
    rw [hsucc, c.sizeUpTo_length] at hstep
    simp only [Composition.blocksFun, List.get_eq_getElem]
    omega

private def prependFirstBlock (n : ℕ) (k : Fin (n + 1)) (c : Composition (n - k.1)) :
    Composition (n + 1) :=
  ((Composition.single (k.1 + 1) k.1.succ_pos).append c).cast (by omega)

private def splitFirstBlock (n : ℕ) (c : Composition (n + 1)) :
    Σ k : Fin (n + 1), Composition (n - k.1) :=
  have hlen : 0 < c.length := c.length_pos_of_pos (Nat.succ_pos n)
  let b0 := c.blocksFun ⟨0, hlen⟩
  have hb0_pos : 0 < b0 := c.one_le_blocksFun ⟨0, hlen⟩
  have hb0_le : b0 ≤ n + 1 := c.blocksFun_le ⟨0, hlen⟩
  have hblocks_eq : b0 :: c.blocks.tail = c.blocks := by
    cases h : c.blocks with
    | nil =>
      have hsum := c.blocks_sum
      simp [h] at hsum
    | cons x xs =>
      simp [b0, Composition.blocksFun, h]
  ⟨⟨b0 - 1, by omega⟩,
    { blocks := c.blocks.tail
      blocks_pos := fun hi ↦ c.blocks_pos (List.mem_of_mem_tail hi)
      blocks_sum := by
        have hsum := congrArg List.sum hblocks_eq
        simp only [List.sum_cons, c.blocks_sum] at hsum
        dsimp only
        omega }⟩

private def firstBlockEquiv (n : ℕ) :
    (Σ k : Fin (n + 1), Composition (n - k.1)) ≃ Composition (n + 1) where
  toFun p := prependFirstBlock n p.1 p.2
  invFun c := splitFirstBlock n c
  left_inv := by
    rintro ⟨k, c⟩
    have hk : (splitFirstBlock n (prependFirstBlock n k c)).1 = k := by
      ext
      simp [splitFirstBlock, prependFirstBlock, Composition.blocksFun]
    rcases hsplit : splitFirstBlock n (prependFirstBlock n k c) with ⟨k', c'⟩
    rw [hsplit] at hk
    dsimp only at hk
    subst hk
    congr 1
  right_inv c := by
    apply Composition.ext
    cases h : c.blocks with
    | nil =>
      have hsum := c.blocks_sum
      simp [h] at hsum
    | cons x xs =>
      have hx_pos : 0 < x := c.blocks_pos (by simp [h])
      have hb0 : (splitFirstBlock n c).1.1 + 1 = x := by
        simp [splitFirstBlock, Composition.blocksFun, h]
        omega
      have htail : (splitFirstBlock n c).2.blocks = xs := by
        simp only [splitFirstBlock, h, List.tail_cons]
      change [(splitFirstBlock n c).1.1 + 1] ++ (splitFirstBlock n c).2.blocks = x :: xs
      rw [hb0, htail]
      rfl

/-- First-step recursive decomposition of the expansion coefficient `g(m₀ + n, m₀)` for `0 < n`. -/
theorem expansionCoeff_rec_step {m₀ n : ℕ} (hn : 0 < n) :
    expansionCoeff (m₀ + n) m₀ =
      ∑ b ∈ Finset.Icc 1 n, transitionKernel m₀ b * expansionCoeff (m₀ + n) (m₀ + b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [expansionCoeff_of_le (Nat.le_add_right m₀ (m + 1)), Nat.add_sub_cancel_left,
    ← (firstBlockEquiv m).sum_comp, Fintype.sum_sigma]
  have hterm : ∀ (k : Fin (m + 1)) (c : Composition (m - k.1)),
      compositionChainWeight m₀ (firstBlockEquiv m ⟨k, c⟩) =
        transitionKernel m₀ (k.1 + 1) * compositionChainWeight (m₀ + (k.1 + 1)) c := by
    intro k c
    let cFull := firstBlockEquiv m ⟨k, c⟩
    have hblocks : cFull.blocks = (k.1 + 1) :: c.blocks := by
      simp [cFull, firstBlockEquiv, prependFirstBlock]
    have hlen : cFull.length = c.length + 1 := by
      simp [Composition.length, hblocks]
    rw [compositionChainWeight_apply, compositionChainWeight_apply]
    have hprod_cast :
        (∏ i : Fin cFull.length, transitionKernel (m₀ + cFull.sizeUpTo i) (cFull.blocksFun i)) =
          ∏ i : Fin (c.length + 1),
            transitionKernel (m₀ + cFull.sizeUpTo i) (cFull.blocksFun (i.cast hlen.symm)) := by
      refine Finset.prod_bij (fun i _ ↦ i.cast hlen) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h
        exact Fin.ext (Fin.val_eq_of_eq h)
      · intro j _
        exact ⟨j.cast hlen.symm, Finset.mem_univ _, by ext; rfl⟩
      · intro i _
        rfl
    rw [hprod_cast, Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hb0 : cFull.blocksFun ((0 : Fin (c.length + 1)).cast hlen.symm) = k.1 + 1 := by
        simp [Composition.blocksFun, hblocks]
      rw [Fin.val_zero, cFull.sizeUpTo_zero, add_zero, hb0]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hsize : cFull.sizeUpTo (i.succ : ℕ) = (k.1 + 1) + c.sizeUpTo i := by
        simp [Composition.sizeUpTo, hblocks]
      have hbi : cFull.blocksFun (i.succ.cast hlen.symm) = c.blocksFun i := by
        simp [Composition.blocksFun, hblocks]
      rw [hsize, hbi]
      congr 1
      omega
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ transitionKernel m₀ (k + 1) *
      ∑ c : Composition (m - k), compositionChainWeight (m₀ + (k + 1)) c)]
  have hmap : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map (addLeftEmbedding 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
    constructor
    · rintro ⟨hx1, hxm⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, hym, rfl⟩
      omega
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hle_sum : m₀ + (k + 1) ≤ m₀ + (m + 1) := by omega
  have hsub : m₀ + (m + 1) - (m₀ + (k + 1)) = m - k := by omega
  simp only [addLeftEmbedding_apply, Nat.add_comm 1 k]
  rw [expansionCoeff_of_le hle_sum, hsub]

/-- Explicit two-step expansion formula `g(m₀ + 2, m₀) = j(m₀, 1) j(m₀ + 1, 1) + j(m₀, 2)`. -/
theorem expansionCoeff_add_two (m₀ : ℕ) :
    expansionCoeff (m₀ + 2) m₀ =
      transitionKernel m₀ 1 * transitionKernel (m₀ + 1) 1 + transitionKernel m₀ 2 := by
  rw [expansionCoeff_rec_step (by omega : 0 < 2)]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by omega)]
  have hstep1 : expansionCoeff (m₀ + 2) (m₀ + 1) = transitionKernel (m₀ + 1) 1 := by
    have h2 : m₀ + 2 = (m₀ + 1) + 1 := by omega
    rw [h2, expansionCoeff_rec_step (by omega : 0 < 1)]
    have hIcc1 : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc1, Finset.sum_singleton]
    have hself : m₀ + 1 + 1 = m₀ + 2 := by omega
    rw [← h2, expansionCoeff_self, mul_one]
  rw [hstep1, expansionCoeff_self, mul_one]

/-- Closed-form factorial expression for the transition kernel `j(a, b)` for `0 < a` and `0 < b`. -/
theorem transitionKernel_eq_factorial {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    transitionKernel a b =
      -(((2 * a + 2 * b - 1).factorial : ℚ) /
        ((2 : ℚ) ^ (2 * b) * ((2 * b + 1).factorial : ℚ) * ((2 * a - 1).factorial : ℚ))) := by
  rw [transitionKernel_apply, gammaSeriesWeight_of_ne_zero (Nat.ne_of_gt hb),
    natBeta_of_pos hb ha]
  have h2b : 2 * b = (2 * b - 1) + 1 := by omega
  have hfact_2b1 : ((2 * b + 1).factorial : ℚ) =
      (2 * b + 1 : ℚ) * (2 * b : ℚ) * ((2 * b - 1).factorial : ℚ) := by
    have h1 : (2 * b + 1).factorial = (2 * b + 1) * (2 * b).factorial := Nat.factorial_succ _
    have h2 : (2 * b).factorial = (2 * b) * (2 * b - 1).factorial := by
      conv_lhs => rw [h2b, Nat.factorial_succ, ← h2b]
    rw [h1, h2]
    push_cast
    ring
  have hsum_comm : 2 * b + 2 * a - 1 = 2 * a + 2 * b - 1 := by omega
  have hpow_ne : (2 : ℚ) ^ (2 * b) ≠ 0 := by positivity
  have hb_ne : (2 * (b : ℚ)) ≠ 0 := by positivity
  have hb1_ne : (2 * (b : ℚ) + 1) ≠ 0 := by positivity
  have hfa_ne : ((2 * a - 1).factorial : ℚ) ≠ 0 := by positivity
  have hfb_ne : ((2 * b - 1).factorial : ℚ) ≠ 0 := by positivity
  rw [hsum_comm, Nat.cast_mul, hfact_2b1]
  field_simp

private lemma fin_prod_univ_div {k : ℕ} (F : ℕ → ℚ) (hF : ∀ j ≤ k, F j ≠ 0) :
    (∏ i : Fin k, F (i.1 + 1) / F i.1) = F k / F 0 := by
  induction k with
  | zero =>
    simp [div_self (hF 0 le_rfl)]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (fun j hj ↦ hF j (by omega))]
    have hm : F m ≠ 0 := hF m (Nat.le_succ m)
    rw [mul_comm, div_mul_div_cancel₀ hm]

/-- Telescoping closed-form product formula for the chain weight `T_λ(m₀)`. -/
theorem compositionChainWeight_eq {m₀ n : ℕ} (hm₀ : 0 < m₀) (c : Composition n) :
    compositionChainWeight m₀ c =
      (-1 : ℚ) ^ c.length * ((2 * (n + m₀) - 1).factorial : ℚ) /
        (((2 * m₀ - 1).factorial : ℚ) * (2 : ℚ) ^ (2 * n) *
          ∏ i : Fin c.length, ((2 * c.blocksFun i + 1).factorial : ℚ)) := by
  rw [compositionChainWeight_apply]
  let F : ℕ → ℚ := fun j ↦ ((2 * (m₀ + c.sizeUpTo j) - 1).factorial : ℚ)
  have hF_ne : ∀ j ≤ c.length, F j ≠ 0 := fun _ _ ↦ by positivity
  have hterm : ∀ i : Fin c.length,
      transitionKernel (m₀ + c.sizeUpTo i) (c.blocksFun i) =
        (-1 : ℚ) * (F (i.1 + 1) / F i.1) *
          (1 / ((2 : ℚ) ^ (2 * c.blocksFun i) * ((2 * c.blocksFun i + 1).factorial : ℚ))) := by
    intro i
    rw [transitionKernel_eq_factorial (by omega) (c.one_le_blocksFun i)]
    have hsize : 2 * (m₀ + c.sizeUpTo i) + 2 * c.blocksFun i - 1 =
        2 * (m₀ + c.sizeUpTo (i.1 + 1)) - 1 := by
      have hs := c.sizeUpTo_succ' i
      omega
    dsimp only [F]
    rw [hsize]
    have hpow_ne : (2 : ℚ) ^ (2 * c.blocksFun i) ≠ 0 := by positivity
    have hfb_ne : ((2 * c.blocksFun i + 1).factorial : ℚ) ≠ 0 := by positivity
    have hFi_ne : ((2 * (m₀ + c.sizeUpTo i) - 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  have hpow2 : (∏ i : Fin c.length, (2 : ℚ) ^ (2 * c.blocksFun i)) = (2 : ℚ) ^ (2 * n) := by
    rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, c.sum_blocksFun]
  simp_rw [hterm, Finset.prod_mul_distrib, fin_prod_univ_div F hF_ne, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]
  rw [hpow2]
  have hF0 : F 0 = ((2 * m₀ - 1).factorial : ℚ) := by
    dsimp only [F]
    rw [c.sizeUpTo_zero, add_zero]
  have hFl : F c.length = ((2 * (n + m₀) - 1).factorial : ℚ) := by
    dsimp only [F]
    congr 2
    rw [c.sizeUpTo_length]
    omega
  rw [hF0, hFl]
  have hpow_ne : (2 : ℚ) ^ (2 * n) ≠ 0 := by positivity
  have hfm_ne : ((2 * m₀ - 1).factorial : ℚ) ≠ 0 := by positivity
  have hprod_ne : (∏ x : Fin c.length, ((2 * c.blocksFun x + 1).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  field_simp

/-- Closed-form expression for `g(n + m₀, m₀)` in terms of `B(2n, 2m₀)` and `K_b(n)`. -/
theorem expansionCoeff_eq {m₀ n : ℕ} (hm₀ : 0 < m₀) (hn : 0 < n) :
    expansionCoeff (n + m₀) m₀ =
      ((2 * n - 1).factorial : ℚ) / (natBeta n m₀ * (2 : ℚ) ^ (2 * n)) * bernoulliAuxCoeff n := by
  rw [expansionCoeff_of_le (Nat.le_add_left m₀ n), Nat.add_sub_cancel]
  simp_rw [compositionChainWeight_eq hm₀]
  have hfactor : ∀ c : Composition n,
      (-1 : ℚ) ^ c.length * ((2 * (n + m₀) - 1).factorial : ℚ) /
          (((2 * m₀ - 1).factorial : ℚ) * (2 : ℚ) ^ (2 * n) *
            ∏ i : Fin c.length, ((2 * c.blocksFun i + 1).factorial : ℚ)) =
        (((2 * (n + m₀) - 1).factorial : ℚ) /
          (((2 * m₀ - 1).factorial : ℚ) * (2 : ℚ) ^ (2 * n))) *
          ((-1 : ℚ) ^ c.length /
            ∏ i : Fin c.length, ((2 * c.blocksFun i + 1).factorial : ℚ)) := by
    intro c
    ring
  simp_rw [hfactor, ← Finset.mul_sum, ← bernoulliAuxCoeff_def]
  rw [natBeta_of_pos hn hm₀]
  have hsum : 2 * n + 2 * m₀ - 1 = 2 * (n + m₀) - 1 := by omega
  have hfn_ne : ((2 * n - 1).factorial : ℚ) ≠ 0 := by positivity
  have hfm_ne : ((2 * m₀ - 1).factorial : ℚ) ≠ 0 := by positivity
  have hpow_ne : (2 : ℚ) ^ (2 * n) ≠ 0 := by positivity
  rw [hsum, Nat.cast_mul]
  field_simp

/-- Explicit rational value `K_b(3) = -31 / 15120`. -/
theorem bernoulliAuxCoeff_three : bernoulliAuxCoeff 3 = -31 / 15120 := by
  have hk0 : bernoulliAuxCoeff 0 = 1 := bernoulliAuxCoeff_zero
  have hk1 : bernoulliAuxCoeff 1 = -1 / 6 := by
    rw [bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec, bernoulliAuxCoeffRec_succ]
    norm_num [Nat.factorial]
  have hk2 : bernoulliAuxCoeff 2 = 7 / 360 := by
    rw [bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec, bernoulliAuxCoeffRec_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      ← bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec 0,
      ← bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec 1, hk0, hk1]
    norm_num [Nat.factorial]
  rw [bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec, bernoulliAuxCoeffRec_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    ← bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec 0,
    ← bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec 1,
    ← bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec 2, hk0, hk1, hk2]
  norm_num [Nat.factorial]

/-! ### Section 3.2–3.3: Identities and Recurrence for `gammaExpansionCoeff` -/

/-- Closed-form expression `a_n = -((2n - 1)! / 2^(2n)) K_b(n)` for `0 < n`. -/
theorem gammaExpansionCoeff_eq_bernoulliAuxCoeff {n : ℕ} (hn : 0 < n) :
    gammaExpansionCoeff n =
      -(((2 * n - 1).factorial : ℚ) / (2 : ℚ) ^ (2 * n)) * bernoulliAuxCoeff n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [gammaExpansionCoeff_succ]
  have hlead : gammaSeriesWeight (m + 1) =
      (((2 * (m + 1) - 1).factorial : ℚ) / (2 : ℚ) ^ (2 * (m + 1))) *
        (bernoulliAuxCoeff 0 / ((2 * (m + 1) + 1).factorial : ℚ)) := by
    rw [gammaSeriesWeight_of_ne_zero (Nat.add_one_ne_zero m), bernoulliAuxCoeff_zero]
    have h2m : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
    have hfact : ((2 * (m + 1) + 1).factorial : ℚ) =
        (2 * (m + 1) + 1 : ℚ) * (2 * (m + 1) : ℚ) * ((2 * (m + 1) - 1).factorial : ℚ) := by
      have h1 : (2 * (m + 1) + 1).factorial =
          (2 * (m + 1) + 1) * (2 * (m + 1)).factorial := Nat.factorial_succ _
      have h2 : (2 * (m + 1)).factorial =
          (2 * (m + 1)) * (2 * (m + 1) - 1).factorial := by
        conv_lhs => rw [h2m, Nat.factorial_succ, ← h2m]
      rw [h1, h2]
      push_cast
      ring
    have hpow_ne : (2 : ℚ) ^ (2 * (m + 1)) ≠ 0 := by positivity
    have hm_ne : (2 * ((m + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
    have hm1_ne : (2 * ((m + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have hfm_ne : ((2 * (m + 1) - 1).factorial : ℚ) ≠ 0 := by positivity
    rw [hfact]
    field_simp
    push_cast
    ring
  have hsum_term : ∀ m₀ ∈ Finset.Icc 1 m,
      expansionCoeff (m + 1) m₀ * gammaSeriesWeight m₀ =
        (((2 * (m + 1) - 1).factorial : ℚ) / (2 : ℚ) ^ (2 * (m + 1))) *
          (bernoulliAuxCoeff (m + 1 - m₀) / ((2 * m₀ + 1).factorial : ℚ)) := by
    intro m₀ hm₀
    rcases Finset.mem_Icc.mp hm₀ with ⟨hm₀1, hm₀m⟩
    have hm₀_pos : 0 < m₀ := by omega
    have hk_pos : 0 < m + 1 - m₀ := by omega
    have hadd : m + 1 = (m + 1 - m₀) + m₀ := by omega
    rw [hadd, expansionCoeff_eq hm₀_pos hk_pos, natBeta_of_pos hk_pos hm₀_pos,
      gammaSeriesWeight_of_ne_zero (Nat.ne_of_gt hm₀_pos)]
    have h2m₀ : 2 * m₀ = (2 * m₀ - 1) + 1 := by omega
    have hfact_m₀ : ((2 * m₀ + 1).factorial : ℚ) =
        (2 * m₀ + 1 : ℚ) * (2 * m₀ : ℚ) * ((2 * m₀ - 1).factorial : ℚ) := by
      have h1 : (2 * m₀ + 1).factorial = (2 * m₀ + 1) * (2 * m₀).factorial := Nat.factorial_succ _
      have h2 : (2 * m₀).factorial = (2 * m₀) * (2 * m₀ - 1).factorial := by
        conv_lhs => rw [h2m₀, Nat.factorial_succ, ← h2m₀]
      rw [h1, h2]
      push_cast
      ring
    have htot : 2 * (m + 1 - m₀) + 2 * m₀ - 1 = 2 * ((m + 1 - m₀) + m₀) - 1 := by omega
    have hpow : (2 : ℚ) ^ (2 * ((m + 1 - m₀) + m₀)) =
        (2 : ℚ) ^ (2 * (m + 1 - m₀)) * (2 : ℚ) ^ (2 * m₀) := by
      rw [← pow_add]
      congr 1
      omega
    have hfk_ne : ((2 * (m + 1 - m₀) - 1).factorial : ℚ) ≠ 0 := by positivity
    have hfm₀_ne : ((2 * m₀ - 1).factorial : ℚ) ≠ 0 := by positivity
    have hpow1_ne : (2 : ℚ) ^ (2 * (m + 1 - m₀)) ≠ 0 := by positivity
    have hpow2_ne : (2 : ℚ) ^ (2 * m₀) ≠ 0 := by positivity
    have hm₀_ne : (2 * (m₀ : ℚ)) ≠ 0 := by positivity
    have hm₀1_ne : (2 * (m₀ : ℚ) + 1) ≠ 0 := by positivity
    rw [htot, hpow, Nat.cast_mul, hfact_m₀]
    field_simp
    congr 1
    omega
  rw [hlead, Finset.sum_congr rfl hsum_term, ← Finset.mul_sum, ← mul_add]
  have hmerge :
      (bernoulliAuxCoeff 0 / ((2 * (m + 1) + 1).factorial : ℚ) +
        ∑ m₀ ∈ Finset.Icc 1 m, bernoulliAuxCoeff (m + 1 - m₀) / ((2 * m₀ + 1).factorial : ℚ)) =
      ∑ n' ∈ Finset.range (m + 1),
        bernoulliAuxCoeff n' / ((2 * (m + 1 - n') + 1).factorial : ℚ) := by
    have hIcc_sum :
        (∑ m₀ ∈ Finset.Icc 1 m, bernoulliAuxCoeff (m + 1 - m₀) / ((2 * m₀ + 1).factorial : ℚ)) =
          ∑ n' ∈ Finset.Ico 1 (m + 1),
            bernoulliAuxCoeff n' / ((2 * (m + 1 - n') + 1).factorial : ℚ) := by
      refine (Finset.sum_nbij (fun n' ↦ m + 1 - n') ?_ ?_ ?_ ?_).symm
      · intro n' hn'
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hn' ⊢
        omega
      · intro n₁ hn₁ n₂ hn₂ hab
        simp only [Finset.coe_Ico, Set.mem_Ico] at hn₁ hn₂
        dsimp only at hab
        omega
      · intro m₀ hm₀
        simp only [Finset.coe_Icc, Set.mem_Icc] at hm₀
        exact ⟨m + 1 - m₀, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro n' hn'
        simp only [Finset.mem_Ico] at hn'
        have hn'_le : n' ≤ m + 1 := by omega
        rw [Nat.sub_sub_self hn'_le]
    rw [hIcc_sum]
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero]
  have hrec := bernoulliAuxCoeff_eq_rec m
  rw [hmerge]
  calc
    ((2 * (m + 1) - 1).factorial : ℚ) / (2 : ℚ) ^ (2 * (m + 1)) *
        ∑ n' ∈ Finset.range (m + 1),
          bernoulliAuxCoeff n' / ((2 * (m + 1 - n') + 1).factorial : ℚ)
      = ((2 * (m + 1) - 1).factorial : ℚ) / (2 : ℚ) ^ (2 * (m + 1)) *
          (-bernoulliAuxCoeff (m + 1)) := by
        congr 1
        linarith
    _ = -(((2 * (m + 1) - 1).factorial : ℚ) / (2 : ℚ) ^ (2 * (m + 1))) *
          bernoulliAuxCoeff (m + 1) := by ring

/-- Relation `a_n = -B(2n, 2m₀) g(n + m₀, m₀)` independent of `m₀ ≥ 1` for `0 < n`. -/
theorem gammaExpansionCoeff_eq_neg_natBeta_mul {n m₀ : ℕ} (hn : 0 < n) (hm₀ : 0 < m₀) :
    gammaExpansionCoeff n = -natBeta n m₀ * expansionCoeff (n + m₀) m₀ := by
  rw [gammaExpansionCoeff_eq_bernoulliAuxCoeff hn, expansionCoeff_eq hm₀ hn]
  have hbeta_ne : natBeta n m₀ ≠ 0 := by
    rw [natBeta_of_pos hn hm₀]
    positivity
  field_simp

/-- Binomial recurrence relation satisfied by `a_n` for `0 < n`. -/
theorem gammaExpansionCoeff_rec {n : ℕ} (hn : 0 < n) :
    gammaExpansionCoeff n =
      1 / ((2 : ℚ) ^ (2 * n) * (2 * n + 4 * n ^ 2 : ℚ)) -
        ∑ n' ∈ Finset.Icc 1 (n - 1),
          (((2 * n - 1).choose (2 * n') : ℚ) / ((2 : ℚ) ^ (2 * n') * (2 * n' + 1 : ℚ))) *
            gammaExpansionCoeff (n - n') := by
  rw [gammaExpansionCoeff_of_ne_zero (Nat.ne_of_gt hn)]
  have hlead : gammaSeriesWeight n = 1 / ((2 : ℚ) ^ (2 * n) * (2 * n + 4 * n ^ 2 : ℚ)) := by
    rw [gammaSeriesWeight_of_ne_zero (Nat.ne_of_gt hn)]
    congr 1
    ring
  have hterm : ∀ n' ∈ Finset.Icc 1 (n - 1),
      expansionCoeff n n' * gammaSeriesWeight n' =
        -((((2 * n - 1).choose (2 * n') : ℚ) / ((2 : ℚ) ^ (2 * n') * (2 * n' + 1 : ℚ))) *
          gammaExpansionCoeff (n - n')) := by
    intro n' hn'
    rcases Finset.mem_Icc.mp hn' with ⟨hn'1, hn'n⟩
    have hn'_pos : 0 < n' := by omega
    have hsub_pos : 0 < n - n' := by omega
    have hadd : n - n' + n' = n := by omega
    have hrel := gammaExpansionCoeff_eq_neg_natBeta_mul hsub_pos hn'_pos
    rw [hadd] at hrel
    have hbeta_ne : natBeta (n - n') n' ≠ 0 := by
      rw [natBeta_of_pos hsub_pos hn'_pos]
      positivity
    have hexp : expansionCoeff n n' = -gammaExpansionCoeff (n - n') / natBeta (n - n') n' := by
      rw [hrel]
      field_simp
    rw [hexp, natBeta_of_pos hsub_pos hn'_pos,
      gammaSeriesWeight_of_ne_zero (Nat.ne_of_gt hn'_pos)]
    have h2n'_le : 2 * n' ≤ 2 * n - 1 := by omega
    have hsub_2n' : 2 * n - 1 - 2 * n' = 2 * (n - n') - 1 := by omega
    have htot : 2 * (n - n') + 2 * n' - 1 = 2 * n - 1 := by omega
    have h2n'_eq : 2 * n' = (2 * n' - 1) + 1 := by omega
    have hfact_2n' : ((2 * n').factorial : ℚ) = (2 * n' : ℚ) * ((2 * n' - 1).factorial : ℚ) := by
      have h : (2 * n').factorial = (2 * n') * (2 * n' - 1).factorial := by
        conv_lhs => rw [h2n'_eq, Nat.factorial_succ, ← h2n'_eq]
      rw [h]
      push_cast
      ring
    have hchoose : ((2 * n - 1).choose (2 * n') : ℚ) =
        ((2 * n - 1).factorial : ℚ) /
          (((2 * n').factorial : ℚ) * ((2 * (n - n') - 1).factorial : ℚ)) := by
      rw [Nat.choose_eq_factorial_div_factorial h2n'_le,
        Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial h2n'_le) (by positivity),
        Nat.cast_mul, hsub_2n']
    have hpow_ne : (2 : ℚ) ^ (2 * n') ≠ 0 := by positivity
    have hn'_ne : (2 * (n' : ℚ)) ≠ 0 := by positivity
    have hn'1_ne : (2 * (n' : ℚ) + 1) ≠ 0 := by positivity
    have hfa_ne : ((2 * (n - n') - 1).factorial : ℚ) ≠ 0 := by positivity
    have hfb_ne : ((2 * n' - 1).factorial : ℚ) ≠ 0 := by positivity
    rw [htot, hchoose, Nat.cast_mul, hfact_2n']
    field_simp
  rw [hlead, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← sub_eq_add_neg]

end Papers.arxiv_2512_06028
