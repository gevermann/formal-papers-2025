module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis and Shannon M. Tefft,
   "Examining $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$", arXiv:2502.03345 (v1),
   https://arxiv.org/abs/2502.03345. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2502_03345.Coefficients
public import Papers.arxiv_2502_03345.TransitionGraphs

import Mathlib.Data.Nat.Choose.Dvd

/-!
# Even-Length $H$-Closed Ducci Sequences on $\mathbb{Z}_m^n$

This module formalizes Section 4 (`main.tex`, lines 738–797) and
Theorem `\label{Hclosed_even}` (lines 93–96) of Lewis and Tefft: the alternating-sum proof
of `[Paper4]` Theorem 2 ($L_m(n) = 1$ for even $n \ge 2$ with $\gcd(n, m) = 1$), the modular
binomial reduction at a prime $m \equiv -1 \pmod{n}$, the proof of Theorem `\label{Hclosed_even}`
that $\mathbb{Z}_m^n$ is $H$-closed with $D^{m - 1}(\mathbf{u}) = H^{-1}(\mathbf{u})$ for every
$\mathbf{u} \in K(\mathbb{Z}_m^n)$, the conditional implications from the Section 4 speculative
hypotheses (`EvenPrimePowHClosedConj` and `FourTwoPrimeWeakConj`), and the counterexample to the
literal sign $(-1)^{l_2}$ in line 744 at $(n, l_2, p, l) = (4, 2, 3, 1)$ ($m = 12$).

## Main declarations

- `Papers.arxiv_2502_03345.altSum`, `Papers.arxiv_2502_03345.altSumHom`,
  `Papers.arxiv_2502_03345.altSum_map_eq_zero`,
  `Papers.arxiv_2502_03345.altSum_basicTuple`,
  `Papers.arxiv_2502_03345.basicTuple_notMem_range_map`: alternating
  sum on $\mathbb{Z}_m^n$, vanishing on $\mathrm{im}(D)$ for even $n$, and exclusion of
  $(0, \dots, 0, 1)$ from $\mathrm{im}(D)$.
- `Papers.arxiv_2502_03345.eq_zero_of_map_eq_zero_of_mem_range_map`,
  `Papers.arxiv_2502_03345.map_bijectiveOn_range_of_even_of_coprime`,
  `Papers.arxiv_2502_03345.maxLen_eq_one_of_even_of_coprime`: kernel-range trivial intersection,
  bijectivity of $D$ on its range, and `[Paper4]` Theorem 2 ($L_m(n) = 1$).
- `Papers.arxiv_2502_03345.coeff_prime_zmod_eq_of_modEq_neg_one`,
  `Papers.arxiv_2502_03345.map_iterate_prime_basicTuple_eq_shiftZPow_neg_one_map`: modular
  binomial step
  at prime $m \equiv -1 \pmod{n}$.
- `Papers.arxiv_2502_03345.hclosed_even_iterate_eq_shiftZPow_neg_one`,
  `Papers.arxiv_2502_03345.isHClosed_of_even_of_prime_modEq_neg_one`,
  `Papers.arxiv_2502_03345.hclosed_even`:
  Theorem `\label{Hclosed_even}`.
- `Papers.arxiv_2502_03345.EvenPrimePowHClosedConj`,
  `Papers.arxiv_2502_03345.isHClosed_of_evenPrimePowHClosedConj`,
  `Papers.arxiv_2502_03345.FourTwoPrimeWeakConj`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_of_fourTwoPrimeWeakConj`:
  speculative Section 4 conjectures and their $H$-closedness implications.
- `Papers.arxiv_2502_03345.line744_sign_counterexample_4_12`,
  `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_line744_4_12`: counterexample at $n = 4$, $m =
  12$
  to the literal sign $(-1)^{l_2}$ in line 744.

## Source correspondence

- Lines 93–96, 759–797:
  `Papers.arxiv_2502_03345.hclosed_even_iterate_eq_shiftZPow_neg_one`,
  `Papers.arxiv_2502_03345.isHClosed_of_even_of_prime_modEq_neg_one`,
  `Papers.arxiv_2502_03345.hclosed_even`
- Line 760 (`[Paper4]` Theorem 2, $L_m(n) = 1$): `Papers.arxiv_2502_03345.altSum`,
  `Papers.arxiv_2502_03345.altSumHom`,
  `Papers.arxiv_2502_03345.altSum_map_eq_zero`, `Papers.arxiv_2502_03345.altSum_basicTuple`,
  `Papers.arxiv_2502_03345.basicTuple_notMem_range_map`,
  `Papers.arxiv_2502_03345.eq_zero_of_map_eq_zero_of_altSum_eq_zero`,
  `Papers.arxiv_2502_03345.eq_zero_of_map_eq_zero_of_mem_range_map`,
  `Papers.arxiv_2502_03345.map_bijectiveOn_range_of_even_of_coprime`,
  `Papers.arxiv_2502_03345.maxLen_eq_one_of_even_of_coprime`,
  `Papers.arxiv_2502_03345.maxLen_eq_one_of_even_of_prime_modEq_neg_one`
- Lines 771–797 (`\label{2nd_ars_sum}` modular step):
  `Papers.arxiv_2502_03345.coeff_prime_zmod_eq_of_modEq_neg_one`,
  `Papers.arxiv_2502_03345.map_iterate_prime_basicTuple_eq_shiftZPow_neg_one_map`
- Lines 740–742: `Papers.arxiv_2502_03345.EvenPrimePowHClosedConj`,
  `Papers.arxiv_2502_03345.evenPrimePowHClosed_base_one`,
  `Papers.arxiv_2502_03345.isHClosed_of_evenPrimePowHClosedConj`
- Lines 755–756: `Papers.arxiv_2502_03345.FourTwoPrimeWeakConj`,
  `Papers.arxiv_2502_03345.isWeaklyHClosed_of_fourTwoPrimeWeakConj`
- Lines 744–746 (literal exponent note at $m = 2^2 \cdot 3 = 12$, $n = 4$):
  `Papers.arxiv_2502_03345.line744_sign_counterexample_4_12`,
  `Papers.arxiv_2502_03345.not_forall_cycleSubgroup_line744_4_12`

## Formalization Notes

- **Speculative exponent in Section 4 (`main.tex`, lines 744–746).** The speculative formula
  $D^{p - 1}(\mathbf{v}) = H^{(-1)^{l_2}}(\mathbf{v})$ for $n = 2^k$, $m = 2^{l_2} p^l$ with
  prime $p \equiv -1 \pmod{n}$ does not hold literally with exponent $(-1)^{l_2}$ at
  $(n, l_2, p, l) = (4, 2, 3, 1)$ ($m = 12$): Figure 3 (line 428) records
  $D^2(\mathbf{v}) = H^{-1}(\mathbf{v})$, and for $\mathbf{v} = D^6(0, 0, 0, 1) \in
  K(\mathbb{Z}_{12}^4)$ we prove $D^2(\mathbf{v}) = H^{-1}(\mathbf{v}) \ne H^1(\mathbf{v}) =
  H^{(-1)^2}(\mathbf{v})$ (`line744_sign_counterexample_4_12`,
  `not_forall_cycleSubgroup_line744_4_12`).
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section AlternatingSumAndMaxLen

/-- The alternating sum $\sum_{i = 0}^{n - 1} (-1)^i u_i$ of a tuple
$\mathbf{u} \in \mathbb{Z}_m^n$. -/
def altSum {m n : ℕ} (u : Fin n → ZMod m) : ZMod m :=
  ∑ i : Fin n, (-1 : ZMod m) ^ i.val * u i

lemma altSum_def (m n : ℕ) :
    (altSum (m := m) (n := n)) = fun u ↦ ∑ i : Fin n, (-1 : ZMod m) ^ i.val * u i :=
  rfl

@[grind =]
lemma altSum_apply {m n : ℕ} (u : Fin n → ZMod m) :
    altSum u = ∑ i : Fin n, (-1 : ZMod m) ^ i.val * u i :=
  rfl

/-- The alternating sum bundled as an additive monoid homomorphism
`(Fin n → ZMod m) →+ ZMod m`. -/
def altSumHom (m n : ℕ) : (Fin n → ZMod m) →+ ZMod m where
  toFun := altSum
  map_zero' := by simp [altSum_apply]
  map_add' u v := by simp [altSum_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
lemma altSumHom_apply {m n : ℕ} (u : Fin n → ZMod m) :
    altSumHom m n u = altSum u :=
  rfl

@[simp]
lemma altSum_zero {m n : ℕ} : altSum (0 : Fin n → ZMod m) = 0 := (altSumHom m n).map_zero

@[simp]
lemma altSum_add {m n : ℕ} (u v : Fin n → ZMod m) : altSum (u + v) = altSum u + altSum v :=
  (altSumHom m n).map_add u v

@[simp]
lemma altSum_neg {m n : ℕ} (u : Fin n → ZMod m) : altSum (-u) = -altSum u :=
  (altSumHom m n).map_neg u

@[simp]
lemma altSum_sub {m n : ℕ} (u v : Fin n → ZMod m) : altSum (u - v) = altSum u - altSum v :=
  (altSumHom m n).map_sub u v

@[simp]
lemma altSum_smul {m n : ℕ} (c : ZMod m) (u : Fin n → ZMod m) :
    altSum (c • u) = c * altSum u := by
  simp only [altSum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For even $n$, the alternating sum vanishes on the image of `Papers.arxiv_2502_03345.map`:
$\sum_{i = 0}^{n - 1} (-1)^i (D(\mathbf{u}))_i = 0$. -/
lemma altSum_map_eq_zero {m n : ℕ} (hn : Even n) (u : Fin n → ZMod m) :
    altSum (map u) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [altSum_apply]
  · have : NeZero n := ⟨hn_pos.ne'⟩
    rw [altSum_apply]
    simp only [map_apply, mul_add, Finset.sum_add_distrib]
    have hshift :
        (∑ i : Fin n, (-1 : ZMod m) ^ i.val * u (i + 1)) =
          ∑ j : Fin n, (-1 : ZMod m) ^ (j - 1).val * u j :=
      Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun i ↦ by
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpow : (-1 : ZMod m) ^ (j - 1).val = -((-1 : ZMod m) ^ j.val) := by
      by_cases hj : j = 0
      · subst hj
        obtain ⟨k, hk⟩ := hn
        have hn2 : 2 ≤ n := by omega
        have h1 : (1 : Fin n) ≠ 0 := by
          simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < n)]
        have hval : ((0 : Fin n) - 1).val = n - 1 := by
          simp [zero_sub, Fin.val_neg, h1, Nat.mod_eq_of_lt (by omega : 1 < n)]
        have hodd : Odd (n - 1) := ⟨k - 1, by omega⟩
        rw [hval, hodd.neg_one_pow, Fin.val_zero, pow_zero]
      · have hval : (j - 1).val + 1 = j.val := by
          rw [Fin.val_sub_one_of_ne_zero hj]
          have := Fin.val_ne_zero_iff.mpr hj
          omega
        rw [← hval, pow_succ, mul_neg_one, neg_neg]
    rw [hpow, neg_mul, add_neg_cancel]

/-- For even $n \ge 2$, the alternating sum of `Papers.arxiv_2502_03345.basicTuple m n` equals
$-1$. -/
lemma altSum_basicTuple {m n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) :
    altSum (basicTuple m n) = -1 := by
  rw [altSum_apply]
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsum :
      (∑ i : Fin n, (-1 : ZMod m) ^ i.val * basicTuple m n i) =
        (-1 : ZMod m) ^ last.val * basicTuple m n last := by
    refine Fintype.sum_eq_single last fun i hi ↦ ?_
    have hi_ne : i.val + 1 ≠ n := by
      intro heq
      apply hi
      ext
      dsimp [last]
      omega
    simp [basicTuple_apply, hi_ne]
  have hlast : basicTuple m n last = 1 := by
    simp [basicTuple_apply, last, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k - 1, by omega⟩
  rw [hsum, hlast, mul_one]
  exact hodd.neg_one_pow

/-- For even $n \ge 2$ and $m \ge 2$, `Papers.arxiv_2502_03345.basicTuple m n` does not lie in the
image
of `Papers.arxiv_2502_03345.map`. -/
lemma basicTuple_notMem_range_map {m n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) :
    basicTuple m n ∉ Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m)) := by
  rintro ⟨u, hu⟩
  have hval : (-1 : ZMod m) = 0 := by
    calc
      (-1 : ZMod m) = altSum (basicTuple m n) := (altSum_basicTuple hn hn2).symm
      _ = altSum (map u) := by rw [hu]
      _ = 0 := altSum_map_eq_zero hn u
  have h1 : ((1 : ℕ) : ZMod m) = 0 := by
    simpa only [Nat.cast_one] using neg_eq_zero.mp hval
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hm_le := Nat.le_of_dvd Nat.one_pos h1
  omega

private lemma eq_neg_one_pow_mul_zero_of_map_eq_zero {m n : ℕ} [NeZero n]
    {u : Fin n → ZMod m} (hmap : map u = 0) (i : Fin n) :
    u i = (-1 : ZMod m) ^ i.val * u 0 := by
  have hnat : ∀ k (hk : k < n), u ⟨k, hk⟩ = (-1 : ZMod m) ^ k * u 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [show (⟨0, hk⟩ : Fin n) = 0 from rfl, pow_zero, one_mul]
    | succ k ih =>
      intro hk
      have hk' : k < n := by omega
      have hidx : (⟨k, hk'⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        ext
        simp [Fin.add_def, Nat.mod_eq_of_lt hk]
      have h0 : u ⟨k, hk'⟩ + u (⟨k, hk'⟩ + 1) = 0 := by
        have h := congrFun hmap ⟨k, hk'⟩
        simpa only [map_apply, Pi.zero_apply] using h
      rw [hidx, add_eq_zero_iff_neg_eq] at h0
      rw [← h0, ih hk', pow_succ', neg_one_mul, neg_mul]
  exact hnat i.val i.isLt

/-- For even $n$ and $\gcd(n, m) = 1$, any tuple in $\ker(D)$ with vanishing alternating sum is
zero. -/
lemma eq_zero_of_map_eq_zero_of_altSum_eq_zero {m n : ℕ} (hn : Even n) (hcop : Nat.Coprime n m)
    {u : Fin n → ZMod m} (hmap : map u = 0) (halt : altSum u = 0) :
    u = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Subsingleton.elim u 0
  · have : NeZero n := ⟨hn_pos.ne'⟩
    have hn_mul : (n : ZMod m) * u 0 = 0 := by
      calc
        (n : ZMod m) * u 0 = ∑ _i : Fin n, u 0 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ i : Fin n, (-1 : ZMod m) ^ i.val * ((-1 : ZMod m) ^ i.val * u 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        _ = ∑ i : Fin n, (-1 : ZMod m) ^ i.val * u i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [eq_neg_one_pow_mul_zero_of_map_eq_zero hmap i]
        _ = altSum u := (altSum_apply u).symm
        _ = 0 := halt
    have hu0 : u 0 = 0 := by
      have hmul :=
        congrArg (fun x : ZMod m ↦ ((ZMod.unitOfCoprime n hcop)⁻¹ : (ZMod m)ˣ) * x) hn_mul
      rw [← mul_assoc, ← ZMod.coe_unitOfCoprime n hcop, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_mul, mul_zero] at hmul
      exact hmul
    ext i
    rw [eq_neg_one_pow_mul_zero_of_map_eq_zero hmap i, hu0, mul_zero, Pi.zero_apply]

/-- Kernel-range trivial intersection: for even $n$ and $\gcd(n, m) = 1$,
$\ker(D) \cap \mathrm{im}(D) = \{\mathbf{0}\}$ on $\mathbb{Z}_m^n$. -/
lemma eq_zero_of_map_eq_zero_of_mem_range_map {m n : ℕ} (hn : Even n) (hcop : Nat.Coprime n m)
    {u : Fin n → ZMod m} (hmap : map u = 0)
    (hmem : u ∈ Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m))) :
    u = 0 := by
  rcases hmem with ⟨w, rfl⟩
  exact eq_zero_of_map_eq_zero_of_altSum_eq_zero hn hcop hmap (altSum_map_eq_zero hn w)

/-- For even $n$ and $\gcd(n, m) = 1$, `Papers.arxiv_2502_03345.map` restricts to a bijection on
its
range in $\mathbb{Z}_m^n$. -/
lemma map_bijectiveOn_range_of_even_of_coprime {m n : ℕ} (hn : Even n) (hcop : Nat.Coprime n m) :
    Set.BijOn (map : (Fin n → ZMod m) → (Fin n → ZMod m)) (Set.range map) (Set.range map) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact absurd (by simpa using hcop : n = 1) (fun h1 ↦ Nat.not_even_one (h1 ▸ hn))
  · have : NeZero m := ⟨hm_pos.ne'⟩
    have hfin : (Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m))).Finite := Set.toFinite _
    refine (hfin.injOn_iff_bijOn_of_mapsTo fun _ _ ↦ ⟨_, rfl⟩).mp ?_
    rintro u ⟨a, rfl⟩ v ⟨b, rfl⟩ heq
    exact sub_eq_zero.mp (eq_zero_of_map_eq_zero_of_mem_range_map hn hcop
      (by rw [map_sub]; exact sub_eq_zero.mpr heq) ⟨a - b, map_sub a b⟩)

/-- Theorem 2 of `[Paper4]` (cited at `main.tex`, line 760): for even $n \ge 2$ and $m \ge 2$ with
$\gcd(n, m) = 1$, the maximum Ducci length is $L_m(n) = 1$. -/
theorem maxLen_eq_one_of_even_of_coprime {m n : ℕ} (hn : Even n) (hn2 : 2 ≤ n) (hm2 : 2 ≤ m)
    (hcop : Nat.Coprime n m) :
    @maxLen m n ⟨by omega⟩ = 1 := by
  have : NeZero m := ⟨by omega⟩
  have hinj := (map_bijectiveOn_range_of_even_of_coprime (m := m) (n := n) hn hcop).injOn
  have hmem_iter : ∀ (k : ℕ) {w : Fin n → ZMod m},
      w ∈ Set.range map → (map^[k]) w ∈ Set.range map := by
    intro k w hw
    induction k with
    | zero => simpa only [Function.iterate_zero, id_eq] using hw
    | succ k _ => rw [Function.iterate_succ_apply']; exact ⟨(map^[k]) w, rfl⟩
  have hiter_inj : ∀ (α : ℕ) {x y : Fin n → ZMod m},
      x ∈ Set.range map → y ∈ Set.range map → (map^[α]) x = (map^[α]) y → x = y := by
    intro α
    induction α with
    | zero => intro x y _ _ hxy; simpa only [Function.iterate_zero, id_eq] using hxy
    | succ α ih =>
      intro x y hx hy hxy
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hxy
      exact ih hx hy (hinj (hmem_iter α hx) (hmem_iter α hy) hxy)
  let v₁ : Fin n → ZMod m := (map^[1]) (basicTuple m n)
  have hv₁ : v₁ ∈ Set.range map := ⟨basicTuple m n, rfl⟩
  obtain ⟨α, β, hβ, heq⟩ := exists_map_iterate_add_eq v₁
  have hcyc_v₁ : (map^[β]) v₁ = v₁ :=
    hiter_inj α (hmem_iter β hv₁) hv₁ (by rwa [← Function.iterate_add_apply])
  have hcyc_basic : (map^[1 + β]) (basicTuple m n) = (map^[1]) (basicTuple m n) := by
    simpa only [v₁, ← Function.iterate_add_apply, add_comm β 1] using hcyc_v₁
  have hle : maxLen m n ≤ 1 := by rw [maxLen_def]; exact len_le_of_iterate_eq hβ hcyc_basic
  have hne0 : maxLen m n ≠ 0 := by
    intro h0
    rw [maxLen_def, ← mem_cycle_self_iff_len_eq_zero, mem_cycle_def] at h0
    rcases h0 with ⟨α₀, β₀, hβ₀, hleft, _⟩
    have hmem : basicTuple m n ∈ Set.range (map : (Fin n → ZMod m) → (Fin n → ZMod m)) := by
      refine ⟨(map^[α₀ + β₀ - 1]) (basicTuple m n), ?_⟩
      rw [Function.iterate_succ_apply' map (α₀ + β₀ - 1) (basicTuple m n) |>.symm,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ α₀ + β₀), ← hleft]
    exact basicTuple_notMem_range_map hn hn2 hm2 hmem
  omega

end AlternatingSumAndMaxLen

section EvenPrimeModEqNegOne

private lemma even_prime_modEq_neg_one_facts {m n : ℕ} (hn : Even n) (hm : m.Prime)
    (hmod : (m : ℤ) ≡ -1 [ZMOD n]) :
    n ≠ 0 ∧ 2 ≤ n ∧ Odd m ∧ 3 ≤ m ∧ Nat.Coprime n m := by
  have hdvd_z : (n : ℤ) ∣ (m : ℤ) + 1 := by
    simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hmod.symm
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, zero_dvd_iff] at hdvd_z
    omega
  have hn2 : 2 ≤ n := by obtain ⟨k, hk⟩ := hn; omega
  have hdvd_nat : n ∣ m + 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_z)
  have hm_odd : Odd m := by
    rcases dvd_trans (even_iff_two_dvd.mp hn) hdvd_nat with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hm3 : 3 ≤ m := by
    rcases Nat.eq_or_lt_of_le hm.two_le with rfl | hgt
    · exact absurd hm_odd (by decide)
    · omega
  have hcop : Nat.Coprime n m := by
    refine Nat.Coprime.symm (hm.coprime_iff_not_dvd.mpr fun hmn ↦ ?_)
    exact hm.not_dvd_one ((Nat.dvd_add_right (dvd_refl m)).mp (dvd_trans hmn hdvd_nat))
  exact ⟨hn0, hn2, hm_odd, hm3, hcop⟩

/-- When $n$ is even and $m \equiv -1 \pmod{n}$ is prime, the maximum Ducci length is
$L_m(n) = 1$. -/
lemma maxLen_eq_one_of_even_of_prime_modEq_neg_one {m n : ℕ} (hn : Even n) (hm : m.Prime)
    (hmod : (m : ℤ) ≡ -1 [ZMOD n]) :
    @maxLen m n ⟨hm.ne_zero⟩ = 1 := by
  obtain ⟨_, hn2, _, _, hcop⟩ := even_prime_modEq_neg_one_facts hn hm hmod
  exact maxLen_eq_one_of_even_of_coprime hn hn2 hm.two_le hcop

/-- Modular binomial reduction of the Ducci coefficients (using `coeff_eq_sum_choose_coeff`):
when $n > 0$ and $m \equiv -1 \pmod{n}$ is prime,
$a_{m, s + 1} \equiv a_{0, s + 1} + a_{0, (s + 1) + 1} \pmod{m}$. -/
lemma coeff_prime_zmod_eq_of_modEq_neg_one {m n : ℕ} [NeZero n] (hm : m.Prime)
    (hmod : (m : ℤ) ≡ -1 [ZMOD n]) (s : Fin n) :
    (coeff n m s : ZMod m) = (coeff n 0 s : ZMod m) + (coeff n 0 (s + 1) : ZMod m) := by
  rw [coeff_eq_sum_choose_coeff (n := n) (r := m) (t := m) le_rfl s]
  push_cast
  have hrange : Finset.range m = Finset.range ((m - 1) + 1) :=
    congrArg Finset.range (Nat.sub_add_cancel hm.pos).symm
  rw [Nat.sub_self, Finset.sum_range_succ, hrange, Finset.sum_range_succ']
  have hmid :
      (∑ i ∈ Finset.range (m - 1),
          (m.choose (i + 1) : ZMod m) * (coeff n 0 (s - Fin.ofNat n (i + 1)) : ZMod m)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hdvd : m ∣ m.choose (i + 1) := hm.dvd_choose_self (Nat.succ_ne_zero i) (by omega)
    rw [(ZMod.natCast_eq_zero_iff (m.choose (i + 1)) m).mpr hdvd, zero_mul]
  have h0 : Fin.ofNat n 0 = 0 := by ext; simp
  have hof : Fin.ofNat n m = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have hdvd_z : (n : ℤ) ∣ (m : ℤ) + 1 := by
      have h := Int.modEq_iff_dvd.mp hmod.symm
      simpa only [sub_neg_eq_add] using h
    have hdvd_nat : n ∣ m + 1 := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_z)
    ext
    simp [Fin.add_def, Nat.mod_eq_zero_of_dvd hdvd_nat]
  rw [hmid, zero_add, h0, sub_zero, hof, sub_neg_eq_add, Nat.choose_zero_right, Nat.choose_self,
    Nat.cast_one, one_mul, one_mul]

private lemma fin_val_add_one_eq_iff {n : ℕ} [NeZero n] (j : Fin n) :
    j.val + 1 = n ↔ j + 1 = 0 := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hj : j = 0 := Subsingleton.elim j 0; subst hj; simp
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    rw [Fin.ext_iff, Fin.val_zero, Fin.val_add, Fin.val_one',
      Nat.mod_eq_of_lt (by omega : 1 < n)]
    have := j.isLt
    refine ⟨fun h ↦ by rw [h, Nat.mod_self], fun h ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le (by omega : j.val + 1 ≤ n) with heq | hlt
    · exact heq
    · rw [Nat.mod_eq_of_lt hlt] at h; omega

/-- Basic-sequence identity for Theorem `\label{Hclosed_even}`: when $n > 0$ and
$m \equiv -1 \pmod{n}$ is prime, $D^m(0, \dots, 0, 1) = H^{-1}(D(0, \dots, 0, 1))$ in
$\mathbb{Z}_m^n$. -/
lemma map_iterate_prime_basicTuple_eq_shiftZPow_neg_one_map {m n : ℕ} [NeZero n] (hm : m.Prime)
    (hmod : (m : ℤ) ≡ -1 [ZMOD n]) :
    (map^[m]) (basicTuple m n) = shiftZPow (-1) (map (basicTuple m n)) := by
  ext i
  rw [map_iterate_basicTuple_apply_rev, coeff_prime_zmod_eq_of_modEq_neg_one hm hmod i.rev,
    shiftZPow_neg_one, shiftPerm_symm_apply, map_apply, sub_add_cancel]
  have hi_rev : (coeff n 0 i.rev : ZMod m) = basicTuple m n i := by
    rw [coeff_zero, basicTuple_apply]
    have hiff : i.rev = 0 ↔ i.val + 1 = n := by
      rw [Fin.ext_iff, Fin.val_zero, Fin.val_rev]; omega
    by_cases h1 : i.rev = 0
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  have hi_rev_succ : (coeff n 0 (i.rev + 1) : ZMod m) = basicTuple m n (i - 1) := by
    rw [coeff_zero, basicTuple_apply]
    have hiff : i.rev + 1 = 0 ↔ (i - 1).val + 1 = n := by
      rw [fin_val_add_one_eq_iff (i - 1), sub_add_cancel, ← fin_val_add_one_eq_iff i.rev,
        Fin.val_rev, Fin.ext_iff, Fin.val_zero]
      have := i.isLt; omega
    by_cases h1 : i.rev + 1 = 0
    · simp [h1, hiff.mp h1]
    · simp [h1, mt hiff.mpr h1]
  rw [hi_rev, hi_rev_succ, add_comm]

private lemma map_iterate_one_add_pred_basicTuple {m n : ℕ} [NeZero n] (hm : m.Prime)
    (hmod : (m : ℤ) ≡ -1 [ZMOD n]) :
    (map^[1 + (m - 1)]) (basicTuple m n) = shiftZPow (-1) ((map^[1]) (basicTuple m n)) := by
  rw [Nat.add_sub_cancel' hm.one_lt.le, Function.iterate_one]
  exact map_iterate_prime_basicTuple_eq_shiftZPow_neg_one_map hm hmod

/-- Theorem 2 (`\label{Hclosed_even}`, lines 93–96, 759–797), cycle-subgroup identity: if $n$ is
even and $m \equiv -1 \pmod{n}$ is prime, then every $\mathbf{u} \in K(\mathbb{Z}_m^n)$ satisfies
$D^{m - 1}(\mathbf{u}) = H^{-1}(\mathbf{u})$. -/
theorem hclosed_even_iterate_eq_shiftZPow_neg_one {m n : ℕ} (hn : Even n) (hm : m.Prime)
    (hmod : (m : ℤ) ≡ -1 [ZMOD n]) :
    ∀ u ∈ @cycleSubgroup m n ⟨hm.ne_zero⟩, (map^[m - 1]) u = shiftZPow (-1) u := by
  have : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨hn0, _, _, _, _⟩ := even_prime_modEq_neg_one_facts hn hm hmod
  have : NeZero n := ⟨hn0⟩
  exact forall_cycleSubgroup_map_iterate_eq_shiftZPow_of_basicTuple
    (map_iterate_one_add_pred_basicTuple hm hmod)

/-- Theorem 2 (`\label{Hclosed_even}`, lines 93–96, 759–797), $H$-closedness: if $n$ is even and
$m \equiv -1 \pmod{n}$ is prime, then $\mathbb{Z}_m^n$ is $H$-closed. -/
theorem isHClosed_of_even_of_prime_modEq_neg_one {m n : ℕ} (hn : Even n) (hm : m.Prime)
    (hmod : (m : ℤ) ≡ -1 [ZMOD n]) :
    IsHClosed m n := by
  have : NeZero m := ⟨hm.ne_zero⟩
  obtain ⟨hn0, hn2, _, _, _⟩ := even_prime_modEq_neg_one_facts hn hm hmod
  have : NeZero n := ⟨hn0⟩
  exact isHClosed_of_map_iterate_add_basicTuple_eq_shiftZPow_coprime hn2
    (map_iterate_one_add_pred_basicTuple hm hmod) (by simp)

/-- Theorem 2 (`\label{Hclosed_even}`, lines 93–96, 759–797): if $n$ is even and
$m \equiv -1 \pmod{n}$ is prime, then $\mathbb{Z}_m^n$ is $H$-closed and every
$\mathbf{u} \in K(\mathbb{Z}_m^n)$ satisfies $D^{m - 1}(\mathbf{u}) = H^{-1}(\mathbf{u})$. -/
theorem hclosed_even {m n : ℕ} (hn : Even n) (hm : m.Prime) (hmod : (m : ℤ) ≡ -1 [ZMOD n]) :
    IsHClosed m n ∧
      ∀ u ∈ @cycleSubgroup m n ⟨hm.ne_zero⟩, (map^[m - 1]) u = shiftZPow (-1) u :=
  ⟨isHClosed_of_even_of_prime_modEq_neg_one hn hm hmod,
    hclosed_even_iterate_eq_shiftZPow_neg_one hn hm hmod⟩

end EvenPrimeModEqNegOne

section Section4ConjecturesAndSignNote

/-- Speculative generalization in Section 4 (`main.tex`, lines 740–742): for every even $n$,
prime $p \equiv -1 \pmod{n}$, and $l \ge 1$, every $\mathbf{v} \in K(\mathbb{Z}_{p^l}^n)$ satisfies
$D^{\varphi(p^l)}(\mathbf{v}) = H^{(-1)^l}(\mathbf{v})$. -/
def EvenPrimePowHClosedConj : Prop :=
  ∀ (n p l : ℕ), Even n → (hp : p.Prime) → 1 ≤ l → (p : ℤ) ≡ -1 [ZMOD n] →
    ∀ v ∈ @cycleSubgroup (p ^ l) n ⟨pow_ne_zero l hp.ne_zero⟩,
      (map^[Nat.totient (p ^ l)]) v = shiftZPow ((-1 : ℤ) ^ l) v

/-- Unconditional $l = 1$ specialization of `Papers.arxiv_2502_03345.EvenPrimePowHClosedConj`,
deduced from
`Papers.arxiv_2502_03345.hclosed_even_iterate_eq_shiftZPow_neg_one`. -/
lemma evenPrimePowHClosed_base_one {n p : ℕ} (hn : Even n) (hp : p.Prime)
    (hmod : (p : ℤ) ≡ -1 [ZMOD n]) :
    ∀ v ∈ @cycleSubgroup (p ^ 1) n ⟨pow_ne_zero 1 hp.ne_zero⟩,
      (map^[Nat.totient (p ^ 1)]) v = shiftZPow ((-1 : ℤ) ^ 1) v := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := hclosed_even_iterate_eq_shiftZPow_neg_one hn hp hmod
  have h1 : ∀ {m : ℕ} [NeZero m], m = p →
      ∀ v ∈ cycleSubgroup m n, (map^[Nat.totient m]) v = shiftZPow ((-1 : ℤ) ^ 1) v := by
    rintro m _ rfl v hv
    simpa only [Nat.totient_prime hp, pow_one] using h v hv
  exact h1 (pow_one p)

/-- Assuming `Papers.arxiv_2502_03345.EvenPrimePowHClosedConj`, $\mathbb{Z}_{p^l}^n$ is $H$-closed
for
every even $n$, prime $p \equiv -1 \pmod{n}$, and $l \ge 1$ (note that `Even n` and
$p \equiv -1 \pmod{n}$ automatically yield $n \ge 2$). -/
theorem isHClosed_of_evenPrimePowHClosedConj (hconj : EvenPrimePowHClosedConj)
    {n p l : ℕ} (hn : Even n) (hp : p.Prime) (hl : 1 ≤ l)
    (hmod : (p : ℤ) ≡ -1 [ZMOD n]) :
    IsHClosed (p ^ l) n := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l hp.ne_zero⟩
  obtain ⟨_, hn2, _, _, _⟩ := even_prime_modEq_neg_one_facts hn hp hmod
  have hpm : ((-1 : ℤ) ^ l) = 1 ∨ ((-1 : ℤ) ^ l) = -1 := by
    rcases Nat.even_or_odd l with hev | hodd
    · exact Or.inl hev.neg_one_pow
    · exact Or.inr hodd.neg_one_pow
  have hlo : -(n : ℤ) < (-1 : ℤ) ^ l := by rcases hpm with h | h <;> omega
  have hhi : (-1 : ℤ) ^ l < n := by rcases hpm with h | h <;> omega
  have hcop : Nat.Coprime ((-1 : ℤ) ^ l).natAbs n := by
    rcases hpm with h | h <;> simp [h]
  rw [isHClosed_def]
  intro u
  rw [isHClosedSeq_iff_exists_iterate_eq_shiftZPow_coprime hn2]
  exact ⟨Nat.totient (p ^ l), Nat.totient_pos.mpr (pow_pos hp.pos l), (-1 : ℤ) ^ l, hlo, hhi,
    hcop, fun v hv ↦ hconj n p l hn hp hl hmod v ((mem_cycleAddSubgroup_iff v).mpr ⟨u, hv⟩)⟩

/-- Speculative formula in Section 4 (`main.tex`, lines 755–756) for $n = 4$: for distinct
primes $p_1, p_2 \equiv -1 \pmod{4}$ with $p_1, p_2 \neq 3$, exponents $l_1, l_2 \ge 1$, and
$m = p_1^{l_1} p_2^{l_2}$, every $\mathbf{v} \in K(\mathbb{Z}_m^4)$ satisfies
$D^{\varphi(m)}(\mathbf{v}) = H^2(\mathbf{v})$. -/
def FourTwoPrimeWeakConj : Prop :=
  ∀ (p₁ p₂ l₁ l₂ : ℕ), (hp₁ : p₁.Prime) → (hp₂ : p₂.Prime) → p₁ ≠ p₂ →
    p₁ ≠ 3 → p₂ ≠ 3 → 1 ≤ l₁ → 1 ≤ l₂ →
    (p₁ : ℤ) ≡ -1 [ZMOD 4] → (p₂ : ℤ) ≡ -1 [ZMOD 4] →
    ∀ v ∈ @cycleSubgroup (p₁ ^ l₁ * p₂ ^ l₂) 4
      ⟨mul_ne_zero (pow_ne_zero l₁ hp₁.ne_zero) (pow_ne_zero l₂ hp₂.ne_zero)⟩,
      (map^[Nat.totient (p₁ ^ l₁ * p₂ ^ l₂)]) v = shiftZPow 2 v

/-- Assuming `Papers.arxiv_2502_03345.FourTwoPrimeWeakConj`, $\mathbb{Z}_m^4$ is weakly $H$-closed
whenever
$m = p_1^{l_1} p_2^{l_2}$ for distinct primes $p_1, p_2 \equiv -1 \pmod{4}$ with $p_1, p_2 \neq 3$
and $l_1, l_2 \ge 1$. -/
theorem isWeaklyHClosed_of_fourTwoPrimeWeakConj (hconj : FourTwoPrimeWeakConj)
    {p₁ p₂ l₁ l₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (hp₁3 : p₁ ≠ 3) (hp₂3 : p₂ ≠ 3) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂)
    (hmod₁ : (p₁ : ℤ) ≡ -1 [ZMOD 4]) (hmod₂ : (p₂ : ℤ) ≡ -1 [ZMOD 4]) :
    IsWeaklyHClosed (p₁ ^ l₁ * p₂ ^ l₂) 4 := by
  have hm_pos : 0 < p₁ ^ l₁ * p₂ ^ l₂ := mul_pos (pow_pos hp₁.pos l₁) (pow_pos hp₂.pos l₂)
  have : NeZero (p₁ ^ l₁ * p₂ ^ l₂) := ⟨hm_pos.ne'⟩
  rw [isWeaklyHClosed_def]
  intro u
  rw [isWeaklyHClosedSeq_iff_exists_iterate_eq_shiftZPow]
  refine ⟨Nat.totient (p₁ ^ l₁ * p₂ ^ l₂), Nat.totient_pos.mpr hm_pos, 2,
    by decide, by decide, by decide, fun v hv ↦ ?_⟩
  exact hconj p₁ p₂ l₁ l₂ hp₁ hp₂ hne hp₁3 hp₂3 hl₁ hl₂ hmod₁ hmod₂ v
    ((mem_cycleAddSubgroup_iff v).mpr ⟨u, hv⟩)

/-- Counterexample witness on $\mathbb{Z}_{12}^4$ at $(n, l_2, p, l) = (4, 2, 3, 1)$ for the
literal exponent $(-1)^{l_2}$ in the speculative formula of Section 4 (`main.tex`, lines 744–746):
for $\mathbf{v} = D^6(0, 0, 0, 1) \in K(\mathbb{Z}_{12}^4)$, we have
$D^2(\mathbf{v}) = H^{-1}(\mathbf{v})$ while
$D^2(\mathbf{v}) \neq H(\mathbf{v}) = H^{(-1)^2}(\mathbf{v})$. -/
theorem line744_sign_counterexample_4_12 :
    let v : Fin 4 → ZMod 12 := (map^[6]) (basicTuple 12 4)
    v ∈ cycleSubgroup 12 4 ∧
      (map^[3 - 1]) v = shiftZPow (-1) v ∧
      (map^[3 - 1]) v ≠ shiftZPow ((-1 : ℤ) ^ 2) v := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_cycleAddSubgroup_iff]
    refine ⟨basicTuple 12 4, 6, 8, by decide, ?_, ?_⟩ <;> decide
  · have hmod : (-1 : ℤ) ≡ (3 : ℕ) [ZMOD 4] := by decide
    rw [shiftZPow_eq_of_modEq hmod, shiftZPow_ofNat]
    decide
  · rw [show ((-1 : ℤ) ^ 2) = 1 from by decide, shiftZPow_one]
    decide

/-- Refutation of the literal speculative formula
$D^{p - 1}(\mathbf{v}) = H^{(-1)^{l_2}}(\mathbf{v})$ (`main.tex`, line 745) at
$(n, l_2, p, l) = (4, 2, 3, 1)$ ($m = 12$). -/
theorem not_forall_cycleSubgroup_line744_4_12 :
    ¬ (∀ v ∈ cycleSubgroup (2 ^ 2 * 3 ^ 1) (2 ^ 2),
        (map^[3 - 1]) v = shiftZPow ((-1 : ℤ) ^ 2) v) := by
  intro h
  exact line744_sign_counterexample_4_12.2.2
    (h ((map^[6]) (basicTuple 12 4)) line744_sign_counterexample_4_12.1)

end Section4ConjecturesAndSignNote

end Papers.arxiv_2502_03345
