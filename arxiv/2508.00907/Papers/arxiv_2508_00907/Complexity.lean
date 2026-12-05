module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Jorge Martínez Martín,
   Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Prime Factorization Equation from a Tensor Network Perspective", arXiv:2508.00907,
   https://arxiv.org/abs/2508.00907. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Contraction Schemes and Complexity Analysis for Tensor-Network Factorization

This module formalizes the contraction-complexity analysis of Section 3.3
("Contraction scheme and computational complexity analysis") of Mata Ali, Martínez Martín,
Muñiz Subiñas, Franco Hernando, Sedano, and García-Vico (*Prime Factorization Equation from a
Tensor Network Perspective*, `arXiv:2508.00907`) under standard Lean axioms:

1. **Modular congruence and sparse frontier cardinality**: for any odd integer $q$, its residue
   class modulo $2^r$ is a unit, uniquely determining the compatible prefix $p \equiv N q^{-1}
   \pmod{2^r}$. Consequently, the compatible frontier pairs `(p, q)` with $q < 2^{\min(r, m)}$
   and odd $q$ satisfy `#(compatibleFrontierPairs N m r) = 2 ^ (min r m - 1)` when `1 ≤ r` and
   `1 ≤ m` (and `0` otherwise), hence `≤ 2 ^ min r m` and `≤ 2 ^ m`. Under a fixed $k$-bit
   unit/odd prefix `pPref : ZMod (2 ^ k)`, the compatible $q$-values below $2^m$ satisfy
   `#(compatibleQOfPPrefix N m k pPref) ≤ 2 ^ (m - k)` (in particular `≤ 1` when `m ≤ k`).
2. **Dense and sparse finite-sum bounds and asymptotics**: explicit definitions of the dense
   bottom-up cost $n^3 6^{n/2}$, dense left-to-right cost $n^3 4^{n/2}$, sparse left-to-right sum
   $\sum_{r=1}^n m \cdot 2^{\min(r, m)}$, and iterative projected sparse sum
   $\sum_{k=0}^m n m 2^{m-k} + (n - m) n m$, together with finite-sum upper bounds,
   `Asymptotics.IsBigO` scaling $O(n^2 2^{\lceil n/2 \rceil})$ (and $O(n^3 2^{\lceil n/2 \rceil})$
   for naive recomputation), and `Asymptotics.IsLittleO` strict dominance of the sparse bounds over
   the dense left-to-right cost and of `denseLTRCost` over `denseBottomUpCost`.
3. **Approximate marginal sign preservation**: when an exact singleton marginal $\Omega_k$ lies in
   $\{-1, 1\}$, any approximation $\widetilde{\Omega}_k$ within error strictly less than $1/2$ is
   nonzero and preserves its sign.

## Main declarations

- `Papers.arxiv_2508_00907.isUnit_zmod_two_pow_of_odd`,
  `Papers.arxiv_2508_00907.existsUnique_p_mod_two_pow`,
  `Papers.arxiv_2508_00907.compatibleFrontierPairs`,
  `Papers.arxiv_2508_00907.card_compatibleFrontierPairs_eq_of_pos`,
  `Papers.arxiv_2508_00907.card_compatibleFrontierPairs_le`: modular invertibility of odd $q$
  modulo $2^r$, unique compatible $p$-prefix, and exact/upper sparse frontier counts.
- `Papers.arxiv_2508_00907.compatibleQOfPPrefix`,
  `Papers.arxiv_2508_00907.card_compatibleQOfPPrefix_le_of_isUnit`,
  `Papers.arxiv_2508_00907.card_compatibleQOfPPrefix_le`,
  `Papers.arxiv_2508_00907.card_compatibleQOfPPrefix_le_one`: fixed-$k$-bit prefix restriction
  for compatible $q$-values.
- `Papers.arxiv_2508_00907.denseBottomUpCost`, `Papers.arxiv_2508_00907.denseLTRCost`,
  `Papers.arxiv_2508_00907.sparseLTRSum`, `Papers.arxiv_2508_00907.sparseLTRSum_le`,
  `Papers.arxiv_2508_00907.sparseIterativeProjectedSum`,
  `Papers.arxiv_2508_00907.sparseIterativeProjectedSum_le`: dense baseline costs and exact
  finite-sum complexity bounds.
- `Papers.arxiv_2508_00907.isBigO_sparseLTRSum`,
  `Papers.arxiv_2508_00907.isBigO_naiveIterativeSparseLTR`,
  `Papers.arxiv_2508_00907.isBigO_sparseIterativeProjectedSum`,
  `Papers.arxiv_2508_00907.isLittleO_sparseLTRSum_denseLTRCost`,
  `Papers.arxiv_2508_00907.isLittleO_sparseIterativeProjectedSum_denseLTRCost`,
  `Papers.arxiv_2508_00907.isLittleO_denseLTRCost_denseBottomUpCost`: asymptotic complexity bounds
  and dense-to-sparse comparisons.
- `Papers.arxiv_2508_00907.approx_sign_preserved_of_abs_sub_lt_half`: sign preservation under
  approximation error $< 1/2$.

## Source correspondence

From `templateArxiv.tex` (`arXiv:2508.00907`, Sec. 3.3,
"Contraction scheme and computational complexity analysis", lines 276--362):

- Lines 284--288 (dense bottom-up complexity $O(n^3 6^{n/2})$): `denseBottomUpCost`.
- Line 303 (dense left-to-right complexity $O(n^3 4^{n/2})$): `denseLTRCost`, `denseLTRCost_eq`,
  `denseLTRCost_le_denseBottomUpCost`, `isLittleO_denseLTRCost_denseBottomUpCost`.
- Lines 308--323 and Eqs. (16)--(19) (congruence $pq \equiv N \pmod{2^r}$, invertible odd $q$,
  unique $p \equiv N q^{-1} \pmod{2^r}$, $\mathrm{nnz}(\mathcal{R}_r) = O(2^{\min(r, m)})$, and
  $\max_r \mathrm{nnz}(\mathcal{R}_r) = O(2^m)$): `isUnit_zmod_two_pow_of_odd`,
  `existsUnique_p_mod_two_pow`, `compatibleFrontierPairs`,
  `card_compatibleFrontierPairs_eq_of_pos`, `card_compatibleFrontierPairs_le`,
  `card_compatibleFrontierPairs_le_two_pow_m`.
- Lines 326--342 and Eqs. (20)--(21) (sparse left-to-right contraction sum, bound $O(nm2^m) =
  O(n^2 2^{\lceil n/2 \rceil})$, cached memory bound $O(n 2^m)$, and dominance over the dense
  baseline): `sparseLTRSum`, `sum_card_compatibleFrontierPairs_le_sparseLTRSum`,
  `sum_card_compatibleFrontierPairs_le`, `sparseLTRSum_le`, `isBigO_sparseLTRSum`,
  `isLittleO_sparseLTRSum_denseLTRCost`.
- Lines 344--357 and Eqs. (22)--(23) (naive iterative HPT $O(n^3 2^{\lceil n/2 \rceil})$,
  $k$-bit prefix restriction on $q$, projected sparse sum, bound $O(nm2^m) =
  O(n^2 2^{\lceil n/2 \rceil})$, and dominance over the dense baseline):
  `isBigO_naiveIterativeSparseLTR`, `compatibleQOfPPrefix`, `isUnit_of_odd_val`,
  `card_compatibleQOfPPrefix_le_of_isUnit`, `card_compatibleQOfPPrefix_le`,
  `card_compatibleQOfPPrefix_le_one`, `sparseIterativeProjectedSum`,
  `sparseIterativeProjectedSum_le`, `isBigO_sparseIterativeProjectedSum`,
  `isLittleO_sparseIterativeProjectedSum_denseLTRCost`.
- Line 361 (approximate marginal sign preservation for $|\widetilde{\Omega}_k - \Omega_k| < 1/2$):
  `approx_sign_preserved_of_abs_sub_lt_half`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00907

open Asymptotics Filter

/-! ### Modular Congruence and Sparse Frontier Support -/

/-- Any odd natural number casts to a unit in `ZMod (2 ^ r)`. -/
theorem isUnit_zmod_two_pow_of_odd {r q : ℕ} (hq : Odd q) : IsUnit (q : ZMod (2 ^ r)) := by
  rw [ZMod.isUnit_iff_coprime]
  have hcop : q.Coprime 2 := by
    rw [Nat.coprime_two_right]
    exact hq
  exact hcop.pow_right r

/-- For any odd `q` and modulus `2 ^ r`, there is a unique residue `p` modulo `2 ^ r` satisfying
`p * q ≡ N (mod 2 ^ r)`. -/
theorem existsUnique_p_mod_two_pow {N r q : ℕ} (hq : Odd q) :
    ∃! p : ZMod (2 ^ r), p * (q : ZMod (2 ^ r)) = (N : ZMod (2 ^ r)) := by
  obtain ⟨u, hu⟩ := isUnit_zmod_two_pow_of_odd (r := r) hq
  refine ⟨(N : ZMod (2 ^ r)) * (u⁻¹ : (ZMod (2 ^ r))ˣ), ?_, ?_⟩
  · dsimp only
    rw [← hu, mul_assoc, Units.inv_mul, mul_one]
  · intro p hp
    have hmul := congrArg (· * ((u⁻¹ : (ZMod (2 ^ r))ˣ) : ZMod (2 ^ r))) hp
    simpa [← hu, mul_assoc] using hmul

/-- The finite set of compatible frontier prefix pairs `(p, q)` at step `r` with `q < 2 ^ min r m`,
`Odd q`, and `p * q ≡ N (mod 2 ^ r)`. -/
def compatibleFrontierPairs (N m r : ℕ) : Finset (ZMod (2 ^ r) × ℕ) :=
  ((Finset.univ : Finset (ZMod (2 ^ r))) ×ˢ Finset.range (2 ^ min r m)).filter
    fun pq ↦ Odd pq.2 ∧ pq.1 * (pq.2 : ZMod (2 ^ r)) = (N : ZMod (2 ^ r))

/-- Definitional unfolding of `compatibleFrontierPairs`. -/
lemma compatibleFrontierPairs_def (N m r : ℕ) :
    compatibleFrontierPairs N m r =
      ((Finset.univ : Finset (ZMod (2 ^ r))) ×ˢ Finset.range (2 ^ min r m)).filter
        fun pq ↦ Odd pq.2 ∧ pq.1 * (pq.2 : ZMod (2 ^ r)) = (N : ZMod (2 ^ r)) :=
  rfl

/-- Membership characterization for `compatibleFrontierPairs`. -/
@[simp, grind =]
lemma mem_compatibleFrontierPairs {N m r : ℕ} {pq : ZMod (2 ^ r) × ℕ} :
    pq ∈ compatibleFrontierPairs N m r ↔
      pq.2 < 2 ^ min r m ∧ Odd pq.2 ∧ pq.1 * (pq.2 : ZMod (2 ^ r)) = (N : ZMod (2 ^ r)) := by
  simp [compatibleFrontierPairs]

private def oddPrefixesBelow (k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter Odd

private lemma card_oddPrefixesBelow_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (oddPrefixesBelow k).card = 2 ^ (k - 1) := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  refine (Finset.card_bij (fun t _ ↦ 2 * t + 1) ?_ ?_ ?_).symm.trans (Finset.card_range _)
  · intro t ht
    rw [Finset.mem_range] at ht
    rw [oddPrefixesBelow, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨t, by ring⟩⟩
  · intro t₁ _ t₂ _ h
    omega
  · intro q hq
    rw [oddPrefixesBelow, Finset.mem_filter, Finset.mem_range] at hq
    have hmod : q % 2 = 1 := Nat.odd_iff.mp hq.2
    refine ⟨q / 2, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · omega

private lemma card_compatibleFrontierPairs_eq_card_oddPrefixesBelow (N m r : ℕ) :
    (compatibleFrontierPairs N m r).card = (oddPrefixesBelow (min r m)).card := by
  refine Finset.card_bij (fun pq _ ↦ pq.2) ?_ ?_ ?_
  · intro pq hpq
    rw [mem_compatibleFrontierPairs] at hpq
    rw [oddPrefixesBelow, Finset.mem_filter, Finset.mem_range]
    exact ⟨hpq.1, hpq.2.1⟩
  · intro pq₁ hpq₁ pq₂ hpq₂ hq
    rw [mem_compatibleFrontierPairs] at hpq₁ hpq₂
    obtain ⟨p, -, hpuniq⟩ := existsUnique_p_mod_two_pow (N := N) (r := r) hpq₁.2.1
    have hp₁ : pq₁.1 = p := hpuniq pq₁.1 hpq₁.2.2
    have hp₂ : pq₂.1 = p := hpuniq pq₂.1 (hq ▸ hpq₂.2.2)
    exact Prod.ext (hp₁.trans hp₂.symm) hq
  · intro q hq
    rw [oddPrefixesBelow, Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨p, hp, -⟩ := existsUnique_p_mod_two_pow (N := N) (r := r) hq.2
    refine ⟨(p, q), ?_, rfl⟩
    rw [mem_compatibleFrontierPairs]
    exact ⟨hq.1, hq.2, hp⟩

/-- When `r = 0` or `m = 0`, no odd `q < 2 ^ min r m = 1` exists, so `compatibleFrontierPairs` is
empty. -/
lemma compatibleFrontierPairs_eq_empty {N m r : ℕ} (h : r = 0 ∨ m = 0) :
    compatibleFrontierPairs N m r = ∅ := by
  ext pq
  simp only [mem_compatibleFrontierPairs, Finset.notMem_empty, iff_false, not_and]
  intro hlt hodd _
  have hmin : min r m = 0 := by omega
  rw [hmin, pow_zero] at hlt
  have hq0 : pq.2 = 0 := by omega
  rw [hq0] at hodd
  exact Nat.not_odd_zero hodd

/-- When `1 ≤ r` and `1 ≤ m`, the number of compatible frontier pairs at step `r` is exact and
equals `2 ^ (min r m - 1)`. -/
theorem card_compatibleFrontierPairs_eq_of_pos {N m r : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (compatibleFrontierPairs N m r).card = 2 ^ (min r m - 1) := by
  rw [card_compatibleFrontierPairs_eq_card_oddPrefixesBelow]
  exact card_oddPrefixesBelow_of_pos (le_min hr hm)

/-- Upper bound `#(compatibleFrontierPairs N m r) ≤ 2 ^ (min r m - 1)` when `1 ≤ r` and `1 ≤ m`.
-/
theorem card_compatibleFrontierPairs_le_half {N m r : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (compatibleFrontierPairs N m r).card ≤ 2 ^ (min r m - 1) :=
  (card_compatibleFrontierPairs_eq_of_pos hr hm).le

/-- Unconditional upper bound `#(compatibleFrontierPairs N m r) ≤ 2 ^ min r m`. -/
theorem card_compatibleFrontierPairs_le (N m r : ℕ) :
    (compatibleFrontierPairs N m r).card ≤ 2 ^ min r m := by
  by_cases h : r = 0 ∨ m = 0
  · rw [compatibleFrontierPairs_eq_empty h, Finset.card_empty]
    exact Nat.zero_le _
  · push Not at h
    have hr : 1 ≤ r := Nat.pos_of_ne_zero h.1
    have hm : 1 ≤ m := Nat.pos_of_ne_zero h.2
    rw [card_compatibleFrontierPairs_eq_of_pos hr hm]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

/-- Uniform frontier bound `#(compatibleFrontierPairs N m r) ≤ 2 ^ m` independent of `r`. -/
theorem card_compatibleFrontierPairs_le_two_pow_m (N m r : ℕ) :
    (compatibleFrontierPairs N m r).card ≤ 2 ^ m :=
  (card_compatibleFrontierPairs_le N m r).trans
    (Nat.pow_le_pow_right (by norm_num) (min_le_right r m))

/-- Cached forward-backward frontier entry count across columns `1, …, n` is at most `n * 2 ^ m`.
-/
theorem sum_card_compatibleFrontierPairs_le (N n m : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, (compatibleFrontierPairs N m r).card ≤ n * 2 ^ m := by
  calc ∑ r ∈ Finset.Icc 1 n, (compatibleFrontierPairs N m r).card
      ≤ ∑ _r ∈ Finset.Icc 1 n, 2 ^ m :=
        Finset.sum_le_sum fun r _ ↦ card_compatibleFrontierPairs_le_two_pow_m N m r
    _ = n * 2 ^ m := by simp

/-! ### Fixed-`k`-Bit Prefix Restriction -/

/-- Compatible odd values `q < 2 ^ m` satisfying `pPref * q ≡ N (mod 2 ^ k)` for a fixed `k`-bit
prefix `pPref : ZMod (2 ^ k)`. -/
def compatibleQOfPPrefix (N m k : ℕ) (pPref : ZMod (2 ^ k)) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter
    fun (q : ℕ) ↦ Odd q ∧ pPref * (q : ZMod (2 ^ k)) = (N : ZMod (2 ^ k))

/-- Definitional unfolding of `compatibleQOfPPrefix`. -/
lemma compatibleQOfPPrefix_def (N m k : ℕ) (pPref : ZMod (2 ^ k)) :
    compatibleQOfPPrefix N m k pPref =
      (Finset.range (2 ^ m)).filter
        fun (q : ℕ) ↦ Odd q ∧ pPref * (q : ZMod (2 ^ k)) = (N : ZMod (2 ^ k)) :=
  rfl

/-- Membership characterization for `compatibleQOfPPrefix`. -/
@[simp, grind =]
lemma mem_compatibleQOfPPrefix {N m k : ℕ} {pPref : ZMod (2 ^ k)} {q : ℕ} :
    q ∈ compatibleQOfPPrefix N m k pPref ↔
      q < 2 ^ m ∧ Odd q ∧ pPref * (q : ZMod (2 ^ k)) = (N : ZMod (2 ^ k)) := by
  simp [compatibleQOfPPrefix]

/-- If the canonical representative `pPref.val` is odd, then `pPref` is a unit in `ZMod (2 ^ k)`.
-/
lemma isUnit_of_odd_val {k : ℕ} {pPref : ZMod (2 ^ k)} (hp : Odd pPref.val) : IsUnit pPref := by
  rw [← ZMod.natCast_zmod_val pPref]
  exact isUnit_zmod_two_pow_of_odd hp

/-- For any unit `pPref : ZMod (2 ^ k)`, at most `2 ^ (m - k)` values `q < 2 ^ m` satisfy
`pPref * q ≡ N (mod 2 ^ k)` (and at most `1` when `m ≤ k`). -/
theorem card_compatibleQOfPPrefix_le_of_isUnit {N m k : ℕ} {pPref : ZMod (2 ^ k)}
    (hp : IsUnit pPref) : (compatibleQOfPPrefix N m k pPref).card ≤ 2 ^ (m - k) := by
  obtain ⟨u, hu⟩ := hp
  let q₀ : ℕ := (((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * (N : ZMod (2 ^ k))).val
  have hq₀_lt : q₀ < 2 ^ k := ZMod.val_lt _
  have hq₀_cast : (q₀ : ZMod (2 ^ k)) = ((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * N := by
    simp [q₀]
  have hmod_eq : ∀ q ∈ compatibleQOfPPrefix N m k pPref, q % 2 ^ k = q₀ := by
    intro q hq
    rw [mem_compatibleQOfPPrefix] at hq
    have hmul := congrArg (((u⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * ·) hq.2.2
    have hcast : (q : ZMod (2 ^ k)) = (q₀ : ZMod (2 ^ k)) := by
      simpa [← hu, ← mul_assoc, hq₀_cast] using hmul
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hcast
    exact hcast.trans (Nat.mod_eq_of_lt hq₀_lt)
  rcases le_or_gt m k with hmk | hkm
  · have hsub : compatibleQOfPPrefix N m k pPref ⊆ {q₀} := by
      intro q hq
      have hlt : q < 2 ^ m := (mem_compatibleQOfPPrefix.mp hq).1
      have hpow : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hmk
      have hq_eq : q = q₀ := by
        calc q = q % 2 ^ k := (Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hpow)).symm
          _ = q₀ := hmod_eq q hq
      exact Finset.mem_singleton.mpr hq_eq
    have hsub_card : (compatibleQOfPPrefix N m k pPref).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    simpa [Nat.sub_eq_zero_of_le hmk] using hsub_card
  · have hk_le : k ≤ m := hkm.le
    let f : ℕ → ℕ := fun t ↦ 2 ^ k * t + q₀
    have hsub : compatibleQOfPPrefix N m k pPref ⊆ (Finset.range (2 ^ (m - k))).image f := by
      intro q hq
      have hlt : q < 2 ^ m := (mem_compatibleQOfPPrefix.mp hq).1
      have hmod : q % 2 ^ k = q₀ := hmod_eq q hq
      have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk_le]
      have hdiv_lt : q / 2 ^ k < 2 ^ (m - k) := by
        have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
        have hmul_lt : 2 ^ k * (q / 2 ^ k) < 2 ^ k * 2 ^ (m - k) := by
          calc 2 ^ k * (q / 2 ^ k) ≤ q := Nat.mul_div_le q (2 ^ k)
            _ < 2 ^ m := hlt
            _ = 2 ^ k * 2 ^ (m - k) := hpow
        exact Nat.lt_of_mul_lt_mul_left hmul_lt
      refine Finset.mem_image.mpr ⟨q / 2 ^ k, Finset.mem_range.mpr hdiv_lt, ?_⟩
      dsimp [f]
      rw [← hmod, Nat.div_add_mod]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- When the `k`-bit prefix `pPref` has odd canonical value `pPref.val`, at most `2 ^ (m - k)`
values `q < 2 ^ m` are compatible with `pPref * q ≡ N (mod 2 ^ k)`. -/
theorem card_compatibleQOfPPrefix_le {N m k : ℕ} {pPref : ZMod (2 ^ k)} (hp : Odd pPref.val) :
    (compatibleQOfPPrefix N m k pPref).card ≤ 2 ^ (m - k) :=
  card_compatibleQOfPPrefix_le_of_isUnit (isUnit_of_odd_val hp)

/-- When `m ≤ k` and `Odd pPref.val`, at most one value `q < 2 ^ m` is compatible with
`pPref * q ≡ N (mod 2 ^ k)`. -/
theorem card_compatibleQOfPPrefix_le_one {N m k : ℕ} {pPref : ZMod (2 ^ k)} (hp : Odd pPref.val)
    (hmk : m ≤ k) : (compatibleQOfPPrefix N m k pPref).card ≤ 1 := by
  simpa [Nat.sub_eq_zero_of_le hmk] using card_compatibleQOfPPrefix_le (N := N) (m := m) hp

/-! ### Dense Baselines and Sparse Contraction Complexity Sums -/

/-- Dense bottom-up contraction complexity baseline `n^3 * 6^(n/2)`. -/
noncomputable def denseBottomUpCost (n : ℕ) : ℝ :=
  (n : ℝ) ^ 3 * (6 : ℝ) ^ ((n : ℝ) / 2)

/-- Definitional unfolding of `denseBottomUpCost`. -/
lemma denseBottomUpCost_def (n : ℕ) :
    denseBottomUpCost n = (n : ℝ) ^ 3 * (6 : ℝ) ^ ((n : ℝ) / 2) :=
  rfl

/-- Dense left-to-right contraction complexity baseline `n^3 * 4^(n/2)`. -/
noncomputable def denseLTRCost (n : ℕ) : ℝ :=
  (n : ℝ) ^ 3 * (4 : ℝ) ^ ((n : ℝ) / 2)

/-- Definitional unfolding of `denseLTRCost`. -/
lemma denseLTRCost_def (n : ℕ) :
    denseLTRCost n = (n : ℝ) ^ 3 * (4 : ℝ) ^ ((n : ℝ) / 2) :=
  rfl

/-- Exact exponential simplification `denseLTRCost n = n^3 * 2^n`. -/
lemma denseLTRCost_eq (n : ℕ) : denseLTRCost n = (n : ℝ) ^ 3 * (2 : ℝ) ^ n := by
  rw [denseLTRCost_def]
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  have hexp : (4 : ℝ) ^ ((n : ℝ) / 2) = (2 : ℝ) ^ n := by
    rw [h4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (2 : ℝ) * ((n : ℝ) / 2) = (n : ℝ) := by ring
    rw [hmul, Real.rpow_natCast]
  rw [hexp]

/-- Nonnegativity of `denseLTRCost`. -/
lemma denseLTRCost_nonneg (n : ℕ) : 0 ≤ denseLTRCost n := by
  rw [denseLTRCost_def]
  positivity

/-- Nonnegativity of `denseBottomUpCost`. -/
lemma denseBottomUpCost_nonneg (n : ℕ) : 0 ≤ denseBottomUpCost n := by
  rw [denseBottomUpCost_def]
  positivity

/-- Pointwise comparison `denseLTRCost n ≤ denseBottomUpCost n`. -/
lemma denseLTRCost_le_denseBottomUpCost (n : ℕ) : denseLTRCost n ≤ denseBottomUpCost n := by
  rw [denseLTRCost_def, denseBottomUpCost_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)

/-- Sparse left-to-right contraction operation sum `∑_{r=1}^n m * 2^{min(r, m)}`. -/
def sparseLTRSum (n m : ℕ) : ℕ :=
  ∑ r ∈ Finset.Icc 1 n, m * 2 ^ min r m

/-- Definitional unfolding of `sparseLTRSum`. -/
lemma sparseLTRSum_def (n m : ℕ) :
    sparseLTRSum n m = ∑ r ∈ Finset.Icc 1 n, m * 2 ^ min r m :=
  rfl

/-- Bridge from exact compatible frontier cardinalities to `sparseLTRSum`. -/
theorem sum_card_compatibleFrontierPairs_le_sparseLTRSum (N n m : ℕ) :
    ∑ r ∈ Finset.Icc 1 n, m * (compatibleFrontierPairs N m r).card ≤ sparseLTRSum n m := by
  refine Finset.sum_le_sum fun r _ ↦ ?_
  exact Nat.mul_le_mul_left m (card_compatibleFrontierPairs_le N m r)

/-- Exact finite-sum upper bound `sparseLTRSum n m ≤ n * m * 2 ^ m`. -/
theorem sparseLTRSum_le (n m : ℕ) : sparseLTRSum n m ≤ n * m * 2 ^ m := by
  calc sparseLTRSum n m
      = ∑ r ∈ Finset.Icc 1 n, m * 2 ^ min r m := rfl
    _ ≤ ∑ _r ∈ Finset.Icc 1 n, m * 2 ^ m := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by norm_num) (min_le_right r m))
    _ = n * (m * 2 ^ m) := by simp
    _ = n * m * 2 ^ m := by ring

/-- Iterative projected sparse contraction sum
`∑_{k=0}^m n * m * 2^{m - k} + (n - m) * n * m`. -/
def sparseIterativeProjectedSum (n m : ℕ) : ℕ :=
  (∑ k ∈ Finset.range (m + 1), n * m * 2 ^ (m - k)) + (n - m) * n * m

/-- Definitional unfolding of `sparseIterativeProjectedSum`. -/
lemma sparseIterativeProjectedSum_def (n m : ℕ) :
    sparseIterativeProjectedSum n m =
      (∑ k ∈ Finset.range (m + 1), n * m * 2 ^ (m - k)) + (n - m) * n * m :=
  rfl

/-- Exact geometric identity `∑_{k=0}^m 2^{m - k} = 2^{m + 1} - 1`. -/
lemma sum_two_pow_sub_range (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), 2 ^ (m - k) = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih]
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Exact finite-sum upper bound
`sparseIterativeProjectedSum n m ≤ 2 * n * m * 2 ^ m + (n - m) * n * m`. -/
theorem sparseIterativeProjectedSum_le (n m : ℕ) :
    sparseIterativeProjectedSum n m ≤ 2 * n * m * 2 ^ m + (n - m) * n * m := by
  rw [sparseIterativeProjectedSum_def]
  have hsum : ∑ k ∈ Finset.range (m + 1), n * m * 2 ^ (m - k) ≤ 2 * n * m * 2 ^ m := by
    rw [← Finset.mul_sum, sum_two_pow_sub_range]
    have hpow : 2 ^ (m + 1) - 1 ≤ 2 * 2 ^ m := by
      rw [pow_succ']
      omega
    calc n * m * (2 ^ (m + 1) - 1)
        ≤ n * m * (2 * 2 ^ m) := Nat.mul_le_mul_left (n * m) hpow
      _ = 2 * n * m * 2 ^ m := by ring
  omega

/-- Pointwise bound on `sparseLTRSum` with `m = ⌈n/2⌉ = (n + 1) / 2`. -/
lemma sparseLTRSum_ceil_half_le (n : ℕ) :
    sparseLTRSum n ((n + 1) / 2) ≤ n ^ 2 * 2 ^ ((n + 1) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sparseLTRSum_def]
  · have hm : (n + 1) / 2 ≤ n := by omega
    calc sparseLTRSum n ((n + 1) / 2)
        ≤ n * ((n + 1) / 2) * 2 ^ ((n + 1) / 2) := sparseLTRSum_le n ((n + 1) / 2)
      _ ≤ n * n * 2 ^ ((n + 1) / 2) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hm)
      _ = n ^ 2 * 2 ^ ((n + 1) / 2) := by ring

/-- Pointwise bound on `sparseIterativeProjectedSum` with `m = ⌈n/2⌉ = (n + 1) / 2`. -/
lemma sparseIterativeProjectedSum_ceil_half_le (n : ℕ) :
    sparseIterativeProjectedSum n ((n + 1) / 2) ≤ 3 * (n ^ 2 * 2 ^ ((n + 1) / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sparseIterativeProjectedSum_def]
  · have hm : (n + 1) / 2 ≤ n := by omega
    have hsub : n - (n + 1) / 2 ≤ n := Nat.sub_le _ _
    have hm_pow : (n + 1) / 2 ≤ 2 ^ ((n + 1) / 2) := Nat.lt_two_pow_self.le
    calc sparseIterativeProjectedSum n ((n + 1) / 2)
        ≤ 2 * n * ((n + 1) / 2) * 2 ^ ((n + 1) / 2) +
            (n - (n + 1) / 2) * n * ((n + 1) / 2) :=
          sparseIterativeProjectedSum_le n ((n + 1) / 2)
      _ ≤ 2 * n * n * 2 ^ ((n + 1) / 2) + n * n * 2 ^ ((n + 1) / 2) := by
        refine Nat.add_le_add ?_ ?_
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2 * n) hm)
        · exact Nat.mul_le_mul (Nat.mul_le_mul_right n hsub) hm_pow
      _ = 3 * (n ^ 2 * 2 ^ ((n + 1) / 2)) := by ring

/-! ### Asymptotic Complexity Bounds and Dense-vs-Sparse Comparisons -/

/-- The sparse left-to-right contraction sum satisfies `O(n^2 * 2^⌈n/2⌉)`. -/
theorem isBigO_sparseLTRSum :
    (fun n : ℕ ↦ (sparseLTRSum n ((n + 1) / 2) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  have hle : (sparseLTRSum n ((n + 1) / 2) : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2) := by
    exact_mod_cast sparseLTRSum_ceil_half_le n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  exact hle

/-- Recomputing each bit marginal from scratch in the iterative Half Partial Trace yields total
cost `O(n^3 * 2^⌈n/2⌉)`. -/
theorem isBigO_naiveIterativeSparseLTR :
    (fun n : ℕ ↦ (n : ℝ) * (sparseLTRSum n ((n + 1) / 2) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 3 * (2 : ℝ) ^ ((n + 1) / 2) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  have hle : (sparseLTRSum n ((n + 1) / 2) : ℝ) ≤ (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2) := by
    exact_mod_cast sparseLTRSum_ceil_half_le n
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  calc (n : ℝ) * (sparseLTRSum n ((n + 1) / 2) : ℝ)
      ≤ (n : ℝ) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2)) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)
    _ = (n : ℝ) ^ 3 * (2 : ℝ) ^ ((n + 1) / 2) := by ring

/-- The iterative projected sparse contraction sum satisfies `O(n^2 * 2^⌈n/2⌉)`. -/
theorem isBigO_sparseIterativeProjectedSum :
    (fun n : ℕ ↦ (sparseIterativeProjectedSum n ((n + 1) / 2) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2) := by
  refine IsBigO.of_bound 3 (Eventually.of_forall fun n ↦ ?_)
  have hle : (sparseIterativeProjectedSum n ((n + 1) / 2) : ℝ) ≤
      3 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2)) := by
    exact_mod_cast sparseIterativeProjectedSum_ceil_half_le n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hle

private lemma isLittleO_ceil_half_denseLTRCost :
    (fun n : ℕ ↦ (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2)) =o[Filter.atTop] denseLTRCost := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt c⁻¹
  refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hN₀_le : N₀ ≤ n := (le_max_left N₀ 1).trans hn
  have hcn : (1 : ℝ) ≤ c * (n : ℝ) := by
    have hlt : c⁻¹ < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hN₀_le)
    have hmul := mul_lt_mul_of_pos_left hlt hc
    rw [mul_inv_cancel₀ hc.ne'] at hmul
    exact hmul.le
  have hsplit : (n + 1) / 2 + n / 2 = n := by omega
  have hpow_split : (2 : ℝ) ^ n = (2 : ℝ) ^ ((n + 1) / 2) * (2 : ℝ) ^ (n / 2) := by
    rw [← pow_add, hsplit]
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 2) :=
    one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (denseLTRCost_nonneg n),
    denseLTRCost_eq, hpow_split]
  calc (n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2)
      = 1 * ((n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2)) * 1 := by ring
    _ ≤ (c * (n : ℝ)) * ((n : ℝ) ^ 2 * (2 : ℝ) ^ ((n + 1) / 2)) * (2 : ℝ) ^ (n / 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hcn (by positivity)) hpow_ge
          (by positivity) (by positivity)
    _ = c * ((n : ℝ) ^ 3 * ((2 : ℝ) ^ ((n + 1) / 2) * (2 : ℝ) ^ (n / 2))) := by ring

/-- The sparse left-to-right sum is strictly little-$o$ of the dense left-to-right cost. -/
theorem isLittleO_sparseLTRSum_denseLTRCost :
    (fun n : ℕ ↦ (sparseLTRSum n ((n + 1) / 2) : ℝ)) =o[Filter.atTop] denseLTRCost :=
  isBigO_sparseLTRSum.trans_isLittleO isLittleO_ceil_half_denseLTRCost

/-- The iterative projected sparse sum is strictly little-$o$ of the dense left-to-right cost. -/
theorem isLittleO_sparseIterativeProjectedSum_denseLTRCost :
    (fun n : ℕ ↦ (sparseIterativeProjectedSum n ((n + 1) / 2) : ℝ)) =o[Filter.atTop]
      denseLTRCost :=
  isBigO_sparseIterativeProjectedSum.trans_isLittleO isLittleO_ceil_half_denseLTRCost

/-- The dense left-to-right baseline is strictly little-$o$ of the dense bottom-up baseline. -/
theorem isLittleO_denseLTRCost_denseBottomUpCost :
    denseLTRCost =o[Filter.atTop] denseBottomUpCost := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hc (by norm_num : (2 : ℝ) / 3 < 1)
  refine eventually_atTop.mpr ⟨2 * k, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (denseLTRCost_nonneg n),
    Real.norm_of_nonneg (denseBottomUpCost_nonneg n),
    denseLTRCost_def, denseBottomUpCost_def]
  have h46 : (4 : ℝ) ^ ((n : ℝ) / 2) = (2 / 3 : ℝ) ^ ((n : ℝ) / 2) * (6 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have hk_le : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have h2k : (2 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hrpow_le : (2 / 3 : ℝ) ^ ((n : ℝ) / 2) ≤ (2 / 3 : ℝ) ^ k := by
    calc (2 / 3 : ℝ) ^ ((n : ℝ) / 2)
        ≤ (2 / 3 : ℝ) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk_le
      _ = (2 / 3 : ℝ) ^ k := Real.rpow_natCast _ k
  have h46_le : (4 : ℝ) ^ ((n : ℝ) / 2) ≤ c * (6 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [h46]
    exact mul_le_mul_of_nonneg_right (hrpow_le.trans hk.le) (by positivity)
  calc (n : ℝ) ^ 3 * (4 : ℝ) ^ ((n : ℝ) / 2)
      ≤ (n : ℝ) ^ 3 * (c * (6 : ℝ) ^ ((n : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h46_le (by positivity)
    _ = c * ((n : ℝ) ^ 3 * (6 : ℝ) ^ ((n : ℝ) / 2)) := by ring

/-! ### Approximate Marginal Sign Preservation -/

/-- If an exact singleton marginal `omega` belongs to `{-1, 1}` and its approximation `omegaTilde`
satisfies `|omegaTilde - omega| < 1 / 2`, then `omegaTilde` is nonzero and preserves the sign of
`omega`. -/
theorem approx_sign_preserved_of_abs_sub_lt_half {omega omegaTilde : ℝ}
    (homega : omega = 1 ∨ omega = -1) (happrox : |omegaTilde - omega| < 1 / 2) :
    omegaTilde ≠ 0 ∧ (0 < omegaTilde ↔ 0 < omega) := by
  have habs := abs_lt.mp happrox
  rcases homega with rfl | rfl
  · refine ⟨by linarith, ?_⟩
    constructor <;> intro _ <;> linarith
  · refine ⟨by linarith, ?_⟩
    constructor <;> intro h <;> linarith

end Papers.arxiv_2508_00907
