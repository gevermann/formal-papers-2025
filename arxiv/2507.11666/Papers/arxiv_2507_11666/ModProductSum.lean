module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Brown, "On a family of sums of
   powers of the floor function and their links with generalized Dedekind sums",
   arXiv:2507.11666v1, https://arxiv.org/abs/2507.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11666.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analysis of Modular Remainder Sums and Their Relation to Quadratic Floor-Power Sums

This module formalizes Sections 3.1 and 3.2 of Steven Brown, *"On a family of sums of powers of
the floor function and their links with generalized Dedekind sums"* (`arXiv:2507.11666v1`),
proved under standard Lean axioms.

We establish the algebraic invariance and symmetry properties of the modular remainder correlation
sums $\mathbf{W}(n; a, b)$ and $\mathbf{W}(n; a)$, the exact reflection formula for
$\mathbf{W}(n; a) + \mathbf{W}(n; n - a)$ together with its coprime specialization and a
counterexample in the non-coprime case, the greatest-common-divisor reduction formula for
$\mathbf{W}(n; m)$, and the closed identity expressing $\mathbf{W}(b; a)$ in terms of the
quadratic floor-power sum $\mathbf{S}_2(a, b)$ for all positive coprime integers $a$ and $b$.

## Main declarations

- `Papers.arxiv_2507_11666.wSum2_mod`, `Papers.arxiv_2507_11666.wSum_mod`,
  `Papers.arxiv_2507_11666.wSum2_mul_right_of_coprime`:
  remainder reduction and coprime dilation invariance for $\mathbf{W}(n; a, b)$ and
  $\mathbf{W}(n; a)$.
- `Papers.arxiv_2507_11666.wSum_eq_of_int_mul_emod_eq_one`,
  `Papers.arxiv_2507_11666.wSum_eq_of_mul_mod_eq_one`:
  modular inverse symmetry $\mathbf{W}(n; a) = \mathbf{W}(n; b)$ when $a b \bmod n = 1$.
- `Papers.arxiv_2507_11666.wSum_add_wSum_sub_mul`,
  `Papers.arxiv_2507_11666.wSum_add_wSum_sub_eq_gcd`,
  `Papers.arxiv_2507_11666.wSum_add_wSum_sub_of_coprime`,
  `Papers.arxiv_2507_11666.wSum_four_two_counterexample`,
  `Papers.arxiv_2507_11666.wSum_add_wSum_sub_counterexample`:
  exact reflection identity $\mathbf{W}(n; a) + \mathbf{W}(n; n - a) = \frac{1}{2} n^2
  (n - \gcd(a, n))$, coprime specialization, and non-coprime counterexample with $0 < a < n$.
- `Papers.arxiv_2507_11666.wSum_mul_decomp_mul`,
  `Papers.arxiv_2507_11666.wSum_mul_decomp`, `Papers.arxiv_2507_11666.wSum_gcd_decomp`:
  factored and greatest-common-divisor decomposition formulas for $\mathbf{W}(n; m)$.
- `Papers.arxiv_2507_11666.wSum_coprime_eq_floorPowerSum_two_mul`,
  `Papers.arxiv_2507_11666.wSum_coprime_eq_floorPowerSum_two`:
  expression of $\mathbf{W}(b; a)$ in terms of $\mathbf{S}_2(a, b)$ for coprime $a, b > 0$.

## Source correspondence

- `submissionArxiv20250715.tex`:
  - Section 3.1, Proposition 3 (`prop:basic_properties_W`, lines 319–345):
    `wSum2_mod`, `wSum_mod`, `wSum2_mul_right_of_coprime`, `wSum_eq_of_int_mul_emod_eq_one`,
    `wSum_eq_of_mul_mod_eq_one`, `wSum_add_wSum_sub_mul`, `wSum_add_wSum_sub_eq_gcd`,
    `wSum_add_wSum_sub_of_coprime`, `wSum_four_two_counterexample`,
    `wSum_add_wSum_sub_counterexample`.
  - Section 3.1, Proposition 4 (`prop:rel_Wnm_Wba`, `eq:rel_Wnm_Wba`, lines 347–364):
    `wSum_mul_decomp_mul`, `wSum_mul_decomp`, `wSum_gcd_decomp`.
  - Section 3.2 (`eq:rel_Wba_S2ab`, lines 368–435):
    `wSum_coprime_eq_floorPowerSum_two_mul`, `wSum_coprime_eq_floorPowerSum_two`.

## Formalization Notes

In `arXiv:2507.11666v1`, Section 3.1, Proposition 3(iv) (`prop:basic_properties_W`, line 326)
states that for any positive integers $n$ and $a$,
$\mathbf{W}_n(a) + \mathbf{W}_n(n - a) = \frac{1}{2} n^2 (n - 1)$, writing the sum on line 342 as
$\sum_{k=1}^{n-1} k \{(a k \bmod n) + (-a k \bmod n)\}$. Whenever $n \mid a k$ with
$1 \le k \le n - 1$, both remainders vanish so $(a k \bmod n) + (-a k \bmod n) = 0$ rather than
$n$. These indices are $k = j (n / d)$ for $1 \le j \le d - 1$ where $d = \gcd(a, n)$, which
reduces the sum to $\frac{1}{2} n^2 (n - \gcd(a, n))$ (`wSum_add_wSum_sub_mul`,
`wSum_add_wSum_sub_eq_gcd`), matching $\frac{1}{2} n^2 (n - 1)$ when $\gcd(a, n) = 1$
(`wSum_add_wSum_sub_of_coprime`). At $n = 4$ and $a = 2$ (with $0 < a < n$),
$\mathbf{W}_4(2) = 8$ and $\mathbf{W}_4(2) + \mathbf{W}_4(4 - 2) = 16 \ne 24$
(`wSum_four_two_counterexample`, `wSum_add_wSum_sub_counterexample`).
-/

public section

namespace Papers.arxiv_2507_11666

/-! ### Basic properties of $\mathbf{W}(n; a, b)$ and $\mathbf{W}(n; a)$ -/

private lemma natCast_mod_eq (x y : ℕ) : ((x % y : ℕ) : ℤ) = (x : ℤ) % (y : ℤ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hdiv : (y : ℤ) * ((x / y : ℕ) : ℤ) + ((x % y : ℕ) : ℤ) = (x : ℤ) :=
      by exact_mod_cast Nat.div_add_mod x y
    rw [← hdiv, add_comm, Int.add_mul_emod_self_left]
    exact (Int.emod_eq_of_lt (Nat.cast_nonneg _)
      (Nat.cast_lt.mpr (Nat.mod_lt x (Nat.pos_of_ne_zero hy)))).symm

private lemma int_emod_mul_left (a k n : ℤ) : ((a % n) * k) % n = (a * k) % n := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

/-- Reducing both multiplier arguments modulo $n$ leaves $\mathbf{W}(n; a, b)$ unchanged. -/
theorem wSum2_mod (n : ℕ) (a b : ℤ) :
    wSum2 n a b = wSum2 n (a % (n : ℤ)) (b % (n : ℤ)) := by
  rw [wSum2_def, wSum2_def]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [int_emod_mul_left, int_emod_mul_left]

/-- Reducing the multiplier argument modulo $n$ leaves $\mathbf{W}(n; a)$ unchanged. -/
theorem wSum_mod (n : ℕ) (a : ℤ) : wSum n a = wSum n (a % (n : ℤ)) := by
  rw [wSum_eq_sum, wSum_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [int_emod_mul_left]

private lemma coprime_mul_mod_mem_Ico {n c k : ℕ} (hc : Nat.Coprime c n)
    (hk : k ∈ Finset.Ico 1 n) : (c * k) % n ∈ Finset.Ico 1 n := by
  rw [Finset.mem_Ico] at hk ⊢
  refine ⟨?_, Nat.mod_lt (c * k) (by omega)⟩
  by_contra hlt
  have hdvd : n ∣ c * k := Nat.dvd_of_mod_eq_zero (by omega)
  exact absurd (Nat.le_of_dvd hk.1 (hc.symm.dvd_of_dvd_mul_left hdvd)) (by omega)

private lemma coprime_mul_mod_injOn_Ico {n c : ℕ} (hc : Nat.Coprime c n) :
    Set.InjOn (fun k ↦ (c * k) % n) (Finset.Ico 1 n) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂
  have aux : ∀ {u v : ℕ}, u ≤ v → v < n → (c * u) % n = (c * v) % n → u = v := by
    intro u v huv hvn hmod
    have hcu :
        ((c * u : ℕ) : ℤ) = (n : ℤ) * (((c * u) / n : ℕ) : ℤ) + (((c * u) % n : ℕ) : ℤ) :=
      by exact_mod_cast (Nat.div_add_mod (c * u) n).symm
    have hcv :
        ((c * v : ℕ) : ℤ) = (n : ℤ) * (((c * v) / n : ℕ) : ℤ) + (((c * v) % n : ℕ) : ℤ) :=
      by exact_mod_cast (Nat.div_add_mod (c * v) n).symm
    have hsubZ :
        ((c * (v - u) : ℕ) : ℤ) =
          (n : ℤ) * (((c * v) / n : ℕ) : ℤ) - (n : ℤ) * (((c * u) / n : ℕ) : ℤ) := by
      rw [Nat.mul_sub_left_distrib, Nat.cast_sub (Nat.mul_le_mul_left c huv), hcv, hcu, hmod]; ring
    have hdvdN : n ∣ c * (v - u) :=
      Int.ofNat_dvd.mp ⟨(((c * v) / n : ℕ) : ℤ) - (((c * u) / n : ℕ) : ℤ), by linarith⟩
    have hndiff : n ∣ v - u := hc.symm.dvd_of_dvd_mul_left hdvdN
    rcases eq_or_ne (v - u) 0 with h0 | hne
    · omega
    · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hndiff) (by omega)
  rcases le_total k₁ k₂ with hle | hle
  · exact aux hle hk₂.2 heq
  · exact (aux hle hk₁.2 heq.symm).symm

/-- Scaling both multiplier arguments by an integer $c$ coprime to $n$ leaves $\mathbf{W}(n; a, b)$
invariant. -/
theorem wSum2_mul_right_of_coprime {n c : ℕ} (hc : Nat.Coprime c n) (a b : ℤ) :
    wSum2 n (a * (c : ℤ)) (b * (c : ℤ)) = wSum2 n a b := by
  let f : ℕ → ℕ := fun k ↦ (c * k) % n
  have hmaps : ∀ k ∈ Finset.Ico 1 n, f k ∈ Finset.Ico 1 n :=
    fun _ hk ↦ coprime_mul_mod_mem_Ico hc hk
  have hinj : Set.InjOn f (Finset.Ico 1 n) := coprime_mul_mod_injOn_Ico hc
  have himg : (Finset.Ico 1 n).image f = Finset.Ico 1 n :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
      (by rw [Finset.card_image_of_injOn hinj])
  let g : ℕ → ℤ := fun y ↦ ((a * (y : ℤ)) % (n : ℤ)) * ((b * (y : ℤ)) % (n : ℤ))
  have hbij : ∑ k ∈ Finset.Ico 1 n, g (f k) = ∑ y ∈ Finset.Ico 1 n, g y := by
    rw [← Finset.sum_image hinj, himg]
  rw [wSum2_def, wSum2_def, ← hbij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : ((f k : ℕ) : ℤ) = ((c : ℤ) * (k : ℤ)) % (n : ℤ) := by
    dsimp only [f]; rw [natCast_mod_eq, Nat.cast_mul]
  dsimp only [g]
  rw [hcast, mul_assoc a, mul_assoc b, Int.mul_emod a (((c : ℤ) * (k : ℤ)) % (n : ℤ)),
    Int.emod_emod, ← Int.mul_emod, Int.mul_emod b (((c : ℤ) * (k : ℤ)) % (n : ℤ)),
    Int.emod_emod, ← Int.mul_emod]

/-- For any modulus $n \in \mathbb{N}$ and integers $a, b \in \mathbb{Z}$ satisfying
$(a b) \bmod n = 1$, the single-parameter remainder sums satisfy $\mathbf{W}(n; a) =
\mathbf{W}(n; b)$. -/
theorem wSum_eq_of_int_mul_emod_eq_one {n : ℕ} {a b : ℤ} (hab : (a * b) % (n : ℤ) = 1) :
    wSum n a = wSum n b := by
  rcases eq_or_ne n 0 with rfl | hn0; · rw [wSum_zero_left, wSum_zero_left]
  rcases eq_or_ne n 1 with rfl | hn1; · rw [wSum_one_left, wSum_one_left]
  have hnZ_pos : (0 : ℤ) < (n : ℤ) := by omega
  let c : ℕ := (b % (n : ℤ)).toNat
  have hcZ : (c : ℤ) = b % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg b hnZ_pos.ne')
  have hc_cop : Nat.Coprime c n := by
    rw [Nat.Coprime]
    apply Nat.dvd_one.mp
    rw [← Int.ofNat_dvd, Nat.cast_one]
    have hd_c : ((c.gcd n : ℕ) : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left c n)
    have hd_n : ((c.gcd n : ℕ) : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right c n)
    have hb_div := Int.mul_ediv_add_emod b (n : ℤ)
    have hd_b : ((c.gcd n : ℕ) : ℤ) ∣ b := by
      rw [← hb_div, ← hcZ]; exact dvd_add (dvd_mul_of_dvd_left hd_n _) hd_c
    have hab_div := Int.mul_ediv_add_emod (a * b) (n : ℤ)
    rw [hab] at hab_div
    rw [show (1 : ℤ) = a * b - (n : ℤ) * ((a * b) / (n : ℤ)) by linarith]
    exact dvd_sub (dvd_mul_of_dvd_right hd_b a) (dvd_mul_of_dvd_left hd_n _)
  have hac_mod : (a * (c : ℤ)) % (n : ℤ) = 1 % (n : ℤ) := by
    rw [hcZ, Int.mul_emod a (b % (n : ℤ)), Int.emod_emod, ← Int.mul_emod, hab,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have h1c_mod : ((1 : ℤ) * (c : ℤ)) % (n : ℤ) = b % (n : ℤ) := by
    rw [one_mul, hcZ, Int.emod_emod]
  rw [wSum_def, ← wSum2_mul_right_of_coprime hc_cop a 1, wSum2_mod, hac_mod, h1c_mod,
    ← wSum2_mod, wSum2_comm, ← wSum_def]

/-- For positive integers $n, a, b$ satisfying $(a b) \bmod n = 1$, the single-parameter remainder
sums satisfy $\mathbf{W}(n; a) = \mathbf{W}(n; b)$. -/
theorem wSum_eq_of_mul_mod_eq_one {n a b : ℕ} (hn : 0 < n) (ha : 0 < a) (hb : 0 < b)
    (hab : (a * b) % n = 1) : wSum n a = wSum n b := by
  have hab_pos : 0 < a * b := Nat.mul_pos ha hb
  have hn1 : 1 < n := by have hlt := Nat.mod_lt (a * b) hn; omega
  have habZ : ((a : ℤ) * (b : ℤ)) % (n : ℤ) = 1 := by
    have hposZ : (0 : ℤ) < ((a * b : ℕ) : ℤ) := Nat.cast_pos.mpr hab_pos
    rw [← Nat.cast_mul, ← natCast_mod_eq, hab]; exact le_antisymm (by omega) (by omega)
  exact wSum_eq_of_int_mul_emod_eq_one habZ

/-! ### Reflection formula for $\mathbf{W}(n; a) + \mathbf{W}(n; n - a)$ and counterexample -/

private lemma emod_add_sub_mul_emod {n : ℕ} (hn : 0 < n) (a : ℤ) (k : ℕ) :
    (a * (k : ℤ)) % (n : ℤ) + (((n : ℤ) - a) * (k : ℤ)) % (n : ℤ) =
      if (n : ℤ) ∣ a * (k : ℤ) then 0 else (n : ℤ) := by
  have hnZ : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn
  rw [show ((n : ℤ) - a) * (k : ℤ) = -(a * (k : ℤ)) + (n : ℤ) * (k : ℤ) by ring,
    Int.add_mul_emod_self_left]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, hq⟩
    rw [hq, show -((n : ℤ) * q) = (n : ℤ) * (-q) by ring, Int.mul_emod_right,
      Int.mul_emod_right, add_zero]
  · set r := (a * (k : ℤ)) % (n : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hnZ.ne'
    have hr_lt : r < (n : ℤ) := Int.emod_lt_of_pos _ hnZ
    have hr_ne : r ≠ 0 := fun h0 ↦ hdvd (Int.dvd_of_emod_eq_zero h0)
    have hneg_eq :
        -(a * (k : ℤ)) = ((n : ℤ) - r) + (n : ℤ) * (-((a * (k : ℤ)) / (n : ℤ)) - 1) := by
      have hdiv := Int.mul_ediv_add_emod (a * (k : ℤ)) (n : ℤ); linarith
    rw [hneg_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; ring

private lemma sum_Ico_one_mul_two {m : ℕ} (hm : 0 < m) :
    2 * ∑ k ∈ Finset.Ico 1 m, (k : ℤ) = ((m : ℤ) - 1) * (m : ℤ) := by
  have hrange : ∑ k ∈ Finset.Ico 1 m, (k : ℤ) = faulhaberSum 1 (m - 1) := by
    rw [faulhaberSum_eq_sum_range, Nat.sub_add_cancel hm, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hm (fun k : ℕ ↦ (k : ℤ) ^ 1)]; simp
  rw [hrange, faulhaberSum_one_pred_mul hm]

private lemma wSum_add_wSum_sub_aux {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n)
    (a : ℤ) (hdvd : ∀ k : ℕ, (n : ℤ) ∣ a * (k : ℤ) ↔ (n / d) ∣ k) :
    2 * (wSum n a + wSum n ((n : ℤ) - a)) = (n : ℤ) ^ 2 * ((n : ℤ) - (d : ℤ)) := by
  set q := n / d
  have hdq : d * q = n := Nat.mul_div_cancel' hdn
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hn hdn) hd
  have hsum :
      wSum n a + wSum n ((n : ℤ) - a) =
        (n : ℤ) * (∑ k ∈ Finset.Ico 1 n, (k : ℤ)) -
          (n : ℤ) * ∑ k ∈ (Finset.Ico 1 n).filter (fun k ↦ q ∣ k), (k : ℤ) := by
    rw [wSum_eq_sum, wSum_eq_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ k ∈ Finset.Ico 1 n,
        (k : ℤ) * ((a * (k : ℤ)) % (n : ℤ)) +
            (k : ℤ) * ((((n : ℤ) - a) * (k : ℤ)) % (n : ℤ)) =
          (n : ℤ) * (k : ℤ) - (n : ℤ) * (if q ∣ k then (k : ℤ) else 0) := fun k _ ↦ by
      rw [← mul_add, emod_add_sub_mul_emod hn a k]
      by_cases hqk : q ∣ k
      · simp [hqk, (hdvd k).mpr hqk]
      · simp [hqk, mt (hdvd k).mp hqk]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_filter]
  have hfilt : (Finset.Ico 1 n).filter (fun k ↦ q ∣ k) =
      (Finset.Ico 1 d).image (fun j ↦ j * q) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, m, rfl⟩
      refine ⟨m, ⟨?_, ?_⟩, mul_comm m q⟩
      · rcases eq_or_ne m 0 with rfl | hm0; · simp at hk1
        · omega
      · exact (Nat.mul_lt_mul_right hq).mp (by simpa [mul_comm, hdq] using hk2)
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      exact ⟨⟨Nat.mul_le_mul hj1 hq, hdq ▸ Nat.mul_lt_mul_of_pos_right hj2 hq⟩,
        ⟨j, mul_comm j q⟩⟩
  have hinj : Set.InjOn (fun j ↦ j * q) (Finset.Ico 1 d) :=
    fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hq h
  have hmult_sum :
      ∑ k ∈ (Finset.Ico 1 n).filter (fun k ↦ q ∣ k), (k : ℤ) =
        (q : ℤ) * ∑ j ∈ Finset.Ico 1 d, (j : ℤ) := by
    rw [hfilt, Finset.sum_image hinj]; simp_rw [Nat.cast_mul, mul_comm _ (q : ℤ)]
    rw [← Finset.mul_sum]
  have hdqZ : (q : ℤ) * (d : ℤ) = (n : ℤ) := by rw [mul_comm]; exact_mod_cast hdq
  calc
    2 * (wSum n a + wSum n ((n : ℤ) - a))
      = (n : ℤ) * (2 * ∑ k ∈ Finset.Ico 1 n, (k : ℤ)) -
          (n : ℤ) * (q : ℤ) * (2 * ∑ j ∈ Finset.Ico 1 d, (j : ℤ)) := by
        rw [hsum, hmult_sum]; ring
    _ = (n : ℤ) * (((n : ℤ) - 1) * (n : ℤ)) -
          (n : ℤ) * ((q : ℤ) * (d : ℤ)) * ((d : ℤ) - 1) := by
        rw [sum_Ico_one_mul_two hn, sum_Ico_one_mul_two hd]; ring
    _ = (n : ℤ) ^ 2 * ((n : ℤ) - (d : ℤ)) := by rw [hdqZ]; ring

private lemma dvd_mul_iff_div_gcd_dvd {n m : ℕ} (hn : 0 < n) (k : ℕ) :
    n ∣ m * k ↔ (n / m.gcd n) ∣ k := by
  set d := m.gcd n
  have hd : 0 < d := Nat.gcd_pos_of_pos_right m hn
  have hcop : Nat.Coprime (m / d) (n / d) := Nat.coprime_div_gcd_div_gcd hd
  calc
    n ∣ m * k ↔ d * (n / d) ∣ d * ((m / d) * k) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right m n), ← mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)]
    _ ↔ (n / d) ∣ (m / d) * k := Nat.mul_dvd_mul_iff_left hd
    _ ↔ (n / d) ∣ k := ⟨hcop.symm.dvd_of_dvd_mul_left, fun hqk ↦ dvd_mul_of_dvd_right hqk _⟩

/-- Cleared-denominator reflection formula
$2\bigl(\mathbf{W}(n; a) + \mathbf{W}(n; n - a)\bigr) = n^2 (n - \gcd(a, n))$ for any positive
modulus $n$ and integer $a \in \mathbb{Z}$. -/
theorem wSum_add_wSum_sub_mul {n : ℕ} (hn : 0 < n) (a : ℤ) :
    2 * (wSum n a + wSum n ((n : ℤ) - a)) =
      (n : ℤ) ^ 2 * ((n : ℤ) - (Int.gcd a (n : ℤ) : ℤ)) := by
  rw [show Int.gcd a (n : ℤ) = a.natAbs.gcd n by rw [Int.gcd, Int.natAbs_natCast]]
  refine wSum_add_wSum_sub_aux hn (Nat.gcd_pos_of_pos_right a.natAbs hn)
    (Nat.gcd_dvd_right a.natAbs n) a fun k ↦ ?_
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact dvd_mul_iff_div_gcd_dvd hn k

/-- Exact real reflection formula
$\mathbf{W}(n; a) + \mathbf{W}(n; n - a) = \frac{1}{2} n^2 (n - \gcd(a, n))$ for positive
integers $n$ and $a$. -/
theorem wSum_add_wSum_sub_eq_gcd {n a : ℕ} (hn : 0 < n) (ha : 0 < a) :
    (wSum n a : ℝ) + (wSum n ((n : ℤ) - (a : ℤ)) : ℝ) =
      (1 / 2 : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) - (a.gcd n : ℝ)) := by
  have hmul := wSum_add_wSum_sub_aux hn (Nat.gcd_pos_of_pos_left n ha)
    (Nat.gcd_dvd_right a n) (a : ℤ) fun k ↦ by
      rw [← Nat.cast_mul, Int.ofNat_dvd]; exact dvd_mul_iff_div_gcd_dvd hn k
  have hcast := congrArg (Int.cast : ℤ → ℝ) hmul
  push_cast at hcast ⊢; linarith

/-- For positive coprime integers $n$ and $a$, the reflection sum satisfies
$\mathbf{W}(n; a) + \mathbf{W}(n; n - a) = \frac{1}{2} n^2 (n - 1)$. -/
theorem wSum_add_wSum_sub_of_coprime {n a : ℕ} (hn : 0 < n) (ha : 0 < a)
    (han : Nat.Coprime a n) :
    (wSum n a : ℝ) + (wSum n ((n : ℤ) - (a : ℤ)) : ℝ) =
      (1 / 2 : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by
  rw [wSum_add_wSum_sub_eq_gcd hn ha, han.gcd_eq_one, Nat.cast_one]

/-- Concrete evaluation at $n = 4$ and $a = 2$ showing $\mathbf{W}(4; 2) = 8$ and
$\mathbf{W}(4; 2) + \mathbf{W}(4; 4 - 2) = 16 \ne \frac{1}{2} \cdot 4^2 \cdot (4 - 1)$. -/
theorem wSum_four_two_counterexample :
    wSum 4 2 = 8 ∧
      (wSum 4 2 : ℝ) + (wSum 4 ((4 : ℤ) - (2 : ℤ)) : ℝ) ≠
        (1 / 2 : ℝ) * (4 : ℝ) ^ 2 * ((4 : ℝ) - 1) := by
  have hw : wSum 4 2 = 8 := by rw [wSum_eq_sum]; decide
  refine ⟨hw, ?_⟩
  rw [show (4 : ℤ) - (2 : ℤ) = 2 by norm_num, hw]; norm_num

/-- Existence of positive integers $n$ and $a$ with $0 < a < n$ for which
$\mathbf{W}(n; a) + \mathbf{W}(n; n - a) \ne \frac{1}{2} n^2 (n - 1)$ when $\gcd(a, n) > 1$. -/
theorem wSum_add_wSum_sub_counterexample :
    ∃ n a : ℕ, 0 < n ∧ 0 < a ∧ a < n ∧
      (wSum n a : ℝ) + (wSum n ((n : ℤ) - (a : ℤ)) : ℝ) ≠
        (1 / 2 : ℝ) * (n : ℝ) ^ 2 * ((n : ℝ) - 1) :=
  ⟨4, 2, by omega, by omega, by omega, wSum_four_two_counterexample.2⟩

/-! ### Greatest-common-divisor decomposition of $\mathbf{W}(n; m)$ -/

private lemma sum_range_mul_split {M : Type*} [AddCommMonoid M] (d b : ℕ) (f : ℕ → M) :
    ∑ m ∈ Finset.range (d * b), f m =
      ∑ j ∈ Finset.range d, ∑ k ∈ Finset.range b, f (j * b + k) := by
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private lemma wSum_eq_sum_range {b : ℕ} (hb : 0 < b) (a : ℕ) :
    wSum b a = ∑ k ∈ Finset.range b, (k : ℤ) * (((a * k) % b : ℕ) : ℤ) := by
  rw [wSum_eq_sum, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hb (fun k ↦ (k : ℤ) * (((a * k) % b : ℕ) : ℤ))]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [natCast_mod_eq, Nat.cast_mul]

private lemma two_mul_sum_mod_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    2 * ∑ k ∈ Finset.range b, (((a * k) % b : ℕ) : ℤ) = (b : ℤ) * ((b : ℤ) - 1) := by
  rw [Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hb (fun k ↦ (((a * k) % b : ℕ) : ℤ))]
  simp only [mul_zero, Nat.zero_mod, Nat.cast_zero, zero_add]
  have hterm : ∀ k ∈ Finset.Ico 1 b,
      (((a * k) % b : ℕ) : ℤ) = (a : ℤ) * (k : ℤ) - (b : ℤ) * (((k * a) / b : ℕ) : ℤ) :=
    fun k _ ↦ by
      have hdivZ :
          (b : ℤ) * (((a * k) / b : ℕ) : ℤ) + (((a * k) % b : ℕ) : ℤ) = (a : ℤ) * (k : ℤ) :=
        by exact_mod_cast Nat.div_add_mod (a * k) b
      rw [mul_comm k a]; linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS1 : ∑ k ∈ Finset.Ico 1 b, (((k * a) / b : ℕ) : ℤ) = floorPowerSum 1 b a := by
    rw [floorPowerSum_eq_sum_natDiv]; simp
  rw [hS1]
  calc
    2 * ((a : ℤ) * (∑ k ∈ Finset.Ico 1 b, (k : ℤ)) - (b : ℤ) * floorPowerSum 1 b a)
      = (a : ℤ) * (2 * ∑ k ∈ Finset.Ico 1 b, (k : ℤ)) -
          (b : ℤ) * (2 * floorPowerSum 1 b a) := by ring
    _ = (a : ℤ) * (((b : ℤ) - 1) * (b : ℤ)) -
          (b : ℤ) * (((a : ℤ) - 1) * ((b : ℤ) - 1)) := by
        rw [sum_Ico_one_mul_two hb, floorPowerSum_one_coprime_mul ha hb hab]
    _ = (b : ℤ) * ((b : ℤ) - 1) := by ring

/-- Cleared-denominator factored decomposition
$4\,\mathbf{W}(d b; d a) = 4 d^2 \mathbf{W}(b; a) + (d b)^2 (d - 1)(b - 1)$ for positive integers
$d, a, b$ with $\gcd(a, b) = 1$. -/
theorem wSum_mul_decomp_mul {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    4 * wSum (d * b) (d * a) =
      4 * (d : ℤ) ^ 2 * wSum b a +
        ((d * b : ℕ) : ℤ) ^ 2 * ((d : ℤ) - 1) * ((b : ℤ) - 1) := by
  rw [← Nat.cast_mul d a, wSum_eq_sum_range (Nat.mul_pos hd hb) (d * a),
    sum_range_mul_split d b (fun m ↦ (m : ℤ) * ((((d * a) * m) % (d * b) : ℕ) : ℤ))]
  have hmod : ∀ j k : ℕ, ((d * a) * (j * b + k)) % (d * b) = d * ((a * k) % b) := fun j k ↦ by
    rw [show (d * a) * (j * b + k) = d * (a * k + b * (a * j)) by ring,
      Nat.mul_mod_mul_left, Nat.add_mul_mod_self_left]
  have hinner : ∀ j : ℕ,
      (∑ k ∈ Finset.range b, ((j * b + k : ℕ) : ℤ) *
          ((((d * a) * (j * b + k)) % (d * b) : ℕ) : ℤ)) =
        (d : ℤ) * wSum b a +
          (d : ℤ) * (b : ℤ) * (j : ℤ) * ∑ k ∈ Finset.range b, (((a * k) % b : ℕ) : ℤ) :=
    fun j ↦ by
      have hstep : ∀ k ∈ Finset.range b,
          ((j * b + k : ℕ) : ℤ) * ((((d * a) * (j * b + k)) % (d * b) : ℕ) : ℤ) =
            (d : ℤ) * ((k : ℤ) * (((a * k) % b : ℕ) : ℤ)) +
              ((d : ℤ) * (b : ℤ) * (j : ℤ)) * (((a * k) % b : ℕ) : ℤ) := fun k _ ↦ by
        rw [hmod j k]; push_cast; ring
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← wSum_eq_sum_range hb a]
  simp_rw [hinner]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    show (∑ j ∈ Finset.range d,
        (d : ℤ) * (b : ℤ) * (j : ℤ) * ∑ k ∈ Finset.range b, (((a * k) % b : ℕ) : ℤ)) =
      (d : ℤ) * (b : ℤ) * (∑ j ∈ Finset.range d, (j : ℤ)) *
        (∑ k ∈ Finset.range b, (((a * k) % b : ℕ) : ℤ)) by
      rw [← Finset.sum_mul, ← Finset.mul_sum]]
  have hj_faul : 2 * ∑ j ∈ Finset.range d, (j : ℤ) = ((d : ℤ) - 1) * (d : ℤ) := by
    have h := faulhaberSum_one_pred_mul hd
    rw [faulhaberSum_eq_sum_range, Nat.sub_add_cancel hd] at h; simpa using h
  calc
    4 * ((d : ℤ) * ((d : ℤ) * wSum b a) +
        (d : ℤ) * (b : ℤ) * (∑ j ∈ Finset.range d, (j : ℤ)) *
          (∑ k ∈ Finset.range b, (((a * k) % b : ℕ) : ℤ)))
      = 4 * (d : ℤ) ^ 2 * wSum b a +
          (d : ℤ) * (b : ℤ) * (2 * ∑ j ∈ Finset.range d, (j : ℤ)) *
            (2 * ∑ k ∈ Finset.range b, (((a * k) % b : ℕ) : ℤ)) := by ring
    _ = 4 * (d : ℤ) ^ 2 * wSum b a +
          (d : ℤ) * (b : ℤ) * (((d : ℤ) - 1) * (d : ℤ)) * ((b : ℤ) * ((b : ℤ) - 1)) := by
        rw [hj_faul, two_mul_sum_mod_coprime ha hb hab]
    _ = 4 * (d : ℤ) ^ 2 * wSum b a +
          ((d * b : ℕ) : ℤ) ^ 2 * ((d : ℤ) - 1) * ((b : ℤ) - 1) := by push_cast; ring

/-- Real factored decomposition
$\mathbf{W}(d b; d a) = d^2 \mathbf{W}(b; a) + \frac{1}{4}(d b)^2 (d - 1)(b - 1)$ for positive
integers $d, a, b$ with $\gcd(a, b) = 1$. -/
theorem wSum_mul_decomp {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (wSum (d * b) (d * a) : ℝ) =
      (d : ℝ) ^ 2 * (wSum b a : ℝ) +
        (1 / 4 : ℝ) * ((d * b : ℕ) : ℝ) ^ 2 * ((d : ℝ) - 1) * ((b : ℝ) - 1) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (wSum_mul_decomp_mul hd ha hb hab)
  push_cast at h ⊢; linarith

/-- Greatest-common-divisor decomposition of $\mathbf{W}(n; m)$ for positive integers $n$ and $m$:
writing $d = \gcd(m, n)$, $a = m / d$, and $b = n / d$, one has
$\mathbf{W}(n; m) = d^2 \mathbf{W}(b; a) + \frac{1}{4} n^2 (d - 1)(b - 1)$. -/
theorem wSum_gcd_decomp {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let d := m.gcd n
    let a := m / d
    let b := n / d
    (wSum n m : ℝ) =
      (d : ℝ) ^ 2 * (wSum b a : ℝ) +
        (1 / 4 : ℝ) * (n : ℝ) ^ 2 * ((d : ℝ) - 1) * ((b : ℝ) - 1) := by
  dsimp only
  set d := m.gcd n; set a := m / d; set b := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) hd
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)) hd
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have hm_eq : d * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : d * b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have h := wSum_mul_decomp hd ha hb hab
  rw [← Nat.cast_mul d a, hm_eq, hn_eq] at h; exact h

/-! ### Relation between $\mathbf{W}(b; a)$ and $\mathbf{S}_2(a, b)$ for coprime arguments -/

private lemma sum_Icc_of_monotone {M : Type*} [AddCommMonoid M] (c : ℕ → ℕ)
    (hc : ∀ j, c j ≤ c (j + 1)) (F : ℕ → M) :
    ∀ m : ℕ,
      ∑ k ∈ Finset.Icc (c 0 + 1) (c m), F k =
        ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), F k := by
  have hc_mono : ∀ m, c 0 ≤ c m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact le_trans ih (hc m)
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h0m : c 0 ≤ c m := hc_mono m
    have hstep : c m ≤ c (m + 1) := hc m
    have hdisj : Disjoint (Finset.Icc (c 0 + 1) (c m)) (Finset.Icc (c m + 1) (c (m + 1))) := by
      rw [Finset.disjoint_left]; intro x hx₁ hx₂; rw [Finset.mem_Icc] at hx₁ hx₂; omega
    have hunion :
        Finset.Icc (c 0 + 1) (c m) ∪ Finset.Icc (c m + 1) (c (m + 1)) =
          Finset.Icc (c 0 + 1) (c (m + 1)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_union hdisj, hunion]

private lemma two_mul_sum_Icc_succ (u v : ℕ) (huv : u ≤ v) :
    2 * ∑ k ∈ Finset.Icc (u + 1) v, (k : ℤ) =
      (v : ℤ) * ((v : ℤ) + 1) - (u : ℤ) * ((u : ℤ) + 1) := by
  induction v with
  | zero => obtain rfl : u = 0 := by omega
            simp
  | succ v ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · have huv' : u ≤ v := by omega
      have hins : Finset.Icc (u + 1) (v + 1) = insert (v + 1) (Finset.Icc (u + 1) v) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), mul_add, ih huv']; push_cast; ring

private lemma sum_range_mul_sub_succ (T : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℤ) * (T (j + 1) - T j) =
      ((m : ℤ) - 1) * T m + T 0 - ∑ j ∈ Finset.range m, T j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring

/-- Cleared-denominator identity
$12\,\mathbf{W}(b; a) = 6 b\,\mathbf{S}_2(a, b) + b (b - 1)(2 b - 1)(3 - a)$ valid for all
positive coprime integers $a$ and $b$. -/
theorem wSum_coprime_eq_floorPowerSum_two_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    12 * wSum b a =
      6 * (b : ℤ) * floorPowerSum 2 a b +
        (b : ℤ) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) * (3 - (a : ℤ)) := by
  have hw_Icc : wSum b a = ∑ k ∈ Finset.Icc 1 b, (k : ℤ) * (((k * a) % b : ℕ) : ℤ) := by
    rw [wSum_eq_sum, ← Finset.insert_right_Ico hb, Finset.sum_insert Finset.right_notMem_Ico]
    have h0 : (b : ℤ) * (((b * a) % b : ℕ) : ℤ) = 0 := by simp [Nat.mul_mod_right]
    rw [h0, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [natCast_mod_eq, Nat.cast_mul, mul_comm (k : ℤ) (a : ℤ)]
  let c : ℕ → ℕ := fun j ↦ (j * b) / a
  have hc0 : c 0 = 0 := by simp [c]
  have hca : c a = b := by dsimp only [c]; exact Nat.mul_div_right b ha
  have hc_mono : ∀ j, c j ≤ c (j + 1) := fun j ↦
    Nat.div_le_div_right (Nat.mul_le_mul_right b (Nat.le_succ j))
  have hpart :
      wSum b a =
        ∑ j ∈ Finset.range a, ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)),
          (k : ℤ) * (((k * a) % b : ℕ) : ℤ) := by
    have hmono := sum_Icc_of_monotone c hc_mono (fun k ↦ (k : ℤ) * (((k * a) % b : ℕ) : ℤ)) a
    rw [hc0, zero_add, hca] at hmono; rw [hw_Icc, hmono]
  have hterm : ∀ j ∈ Finset.range a, ∀ k ∈ Finset.Icc (c j + 1) (c (j + 1)),
      (k : ℤ) * (((k * a) % b : ℕ) : ℤ) =
        ((a : ℤ) * (k : ℤ) ^ 2 - (b : ℤ) * (j : ℤ) * (k : ℤ)) -
          if j = a - 1 then (if k = b then (b : ℤ) ^ 2 else 0) else 0 := fun j hj k hk ↦ by
    rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hk
    have hlo : j * b < k * a := by
      have hdiv := Nat.div_add_mod (j * b) a
      have hmod := Nat.mod_lt (j * b) ha
      have hmul : (c j + 1) * a ≤ k * a := Nat.mul_le_mul_right a hk.1
      dsimp only [c] at hmul; nlinarith
    have hhi : k * a ≤ (j + 1) * b :=
      (Nat.mul_le_mul_right a hk.2).trans (Nat.div_mul_le_self ((j + 1) * b) a)
    rcases eq_or_lt_of_le hhi with heq | hlt
    · have hdvd_j1 : a ∣ j + 1 := hab.dvd_of_dvd_mul_right ⟨k, by linarith⟩
      have hj_eq : j = a - 1 := by
        have ha_le : a ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hdvd_j1; omega
      have hk_eq : k = b :=
        Nat.eq_of_mul_eq_mul_right ha (by rw [show j + 1 = a by omega] at heq; linarith)
      subst hj_eq hk_eq
      simp only [↓reduceIte, Nat.mul_mod_right, Nat.cast_zero, mul_zero]
      rw [Int.ofNat_sub ha]; ring
    · have hnot_end : ¬ (j = a - 1 ∧ k = b) := by
        rintro ⟨rfl, rfl⟩; rw [Nat.sub_add_cancel ha] at hlt; exact absurd hlt (by nlinarith)
      have hite : (if j = a - 1 then (if k = b then (b : ℤ) ^ 2 else 0) else 0) = 0 := by
        split_ifs with h1 h2; · exact False.elim (hnot_end ⟨h1, h2⟩)
        · rfl
        · rfl
      rw [hite, sub_zero]
      have hmod_eq :
          ((k : ℤ) * (a : ℤ)) % (b : ℤ) =
            ((k : ℤ) * (a : ℤ) - (j : ℤ) * (b : ℤ)) % (b : ℤ) := by
        conv_lhs =>
          rw [show (k : ℤ) * (a : ℤ) =
            ((k : ℤ) * (a : ℤ) - (j : ℤ) * (b : ℤ)) + (b : ℤ) * (j : ℤ) by ring]
        exact Int.add_mul_emod_self_left _ _ _
      have hleZ : (j : ℤ) * (b : ℤ) ≤ (k : ℤ) * (a : ℤ) :=
        by exact_mod_cast (by omega : j * b ≤ k * a)
      have hltZ : (k : ℤ) * (a : ℤ) < ((j : ℤ) + 1) * (b : ℤ) := by exact_mod_cast hlt
      rw [natCast_mod_eq, Nat.cast_mul, hmod_eq, Int.emod_eq_of_lt (by linarith) (by linarith)]
      ring
  have hb_mem_last : b ∈ Finset.Icc (c (a - 1) + 1) (c (a - 1 + 1)) := by
    rw [Finset.mem_Icc]
    have htop : c (a - 1 + 1) = b := by rw [Nat.sub_add_cancel ha, hca]
    refine ⟨?_, by omega⟩
    by_contra hgt
    have hmul : b * a ≤ c (a - 1) * a := Nat.mul_le_mul_right a (by omega : b ≤ c (a - 1))
    have hdiv : c (a - 1) * a ≤ (a - 1) * b := Nat.div_mul_le_self ((a - 1) * b) a
    have hsub : (a - 1) * b + b = a * b := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel ha]
    nlinarith
  have hind_sum :
      (∑ j ∈ Finset.range a, ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)),
          if j = a - 1 then (if k = b then (b : ℤ) ^ 2 else 0) else 0) = (b : ℤ) ^ 2 := by
    have hinner_ite : ∀ j ∈ Finset.range a,
        (∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)),
            if j = a - 1 then (if k = b then (b : ℤ) ^ 2 else 0) else 0) =
          if j = a - 1 then (b : ℤ) ^ 2 else 0 := fun j _ ↦ by
      by_cases hj : j = a - 1
      · subst hj; simp [Finset.sum_ite_eq', hb_mem_last]
      · simp [hj]
    rw [Finset.sum_congr rfl hinner_ite,
      Finset.sum_ite_eq' (Finset.range a) (a - 1) (fun _ ↦ (b : ℤ) ^ 2)]
    simp [Finset.mem_range.mpr (Nat.sub_lt ha Nat.one_pos)]
  have hw_split :
      wSum b a =
        (∑ j ∈ Finset.range a, ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (a : ℤ) * (k : ℤ) ^ 2) -
          (b : ℤ) * (∑ j ∈ Finset.range a, (j : ℤ) *
            ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ)) - (b : ℤ) ^ 2 := by
    rw [hpart]
    have houter : ∀ j ∈ Finset.range a,
        (∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ) * (((k * a) % b : ℕ) : ℤ)) =
          ((∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (a : ℤ) * (k : ℤ) ^ 2) -
            (b : ℤ) * ((j : ℤ) * ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ))) -
          ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)),
            if j = a - 1 then (if k = b then (b : ℤ) ^ 2 else 0) else 0 := fun j hj ↦ by
      rw [Finset.sum_congr rfl (hterm j hj), Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      congr 1; congr 1; simp_rw [mul_assoc (b : ℤ) (j : ℤ), ← Finset.mul_sum]
    rw [Finset.sum_congr rfl houter, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hind_sum]
  have hsq_sum :
      6 * (∑ j ∈ Finset.range a,
          ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (a : ℤ) * (k : ℤ) ^ 2) =
        (a : ℤ) * (b : ℤ) * ((b : ℤ) + 1) * (2 * (b : ℤ) + 1) := by
    have hmono := sum_Icc_of_monotone c hc_mono (fun k ↦ (a : ℤ) * (k : ℤ) ^ 2) a
    rw [hc0, zero_add, hca] at hmono; rw [← hmono, ← Finset.mul_sum]
    have hfaul : ∑ k ∈ Finset.Icc 1 b, (k : ℤ) ^ 2 = faulhaberSum 2 ((b + 1) - 1) := by
      rw [Nat.add_sub_cancel, faulhaberSum_def]
      have hins : Finset.Icc 0 b = insert 0 (Finset.Icc 1 b) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]; simp
    rw [hfaul]
    calc
      6 * ((a : ℤ) * faulhaberSum 2 ((b + 1) - 1))
        = (a : ℤ) * (6 * faulhaberSum 2 ((b + 1) - 1)) := by ring
      _ = (a : ℤ) * ((((b + 1 : ℕ) : ℤ) - 1) * ((b + 1 : ℕ) : ℤ) *
            (2 * ((b + 1 : ℕ) : ℤ) - 1)) := by rw [faulhaberSum_two_pred_mul (Nat.succ_pos b)]
      _ = (a : ℤ) * (b : ℤ) * ((b : ℤ) + 1) * (2 * (b : ℤ) + 1) := by push_cast; ring
  let T : ℕ → ℤ := fun j ↦ (c j : ℤ) * ((c j : ℤ) + 1)
  have hT0 : T 0 = 0 := by simp [T, hc0]
  have hTa : T a = (b : ℤ) * ((b : ℤ) + 1) := by simp [T, hca]
  have hT_sum : ∑ j ∈ Finset.range a, T j = floorPowerSum 2 a b + floorPowerSum 1 a b := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot ha T, hT0, zero_add,
      floorPowerSum_eq_sum_natDiv, floorPowerSum_eq_sum_natDiv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [T, c]; ring
  have hlin_sum :
      2 * (∑ j ∈ Finset.range a, (j : ℤ) *
          ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ)) =
        ((a : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) - floorPowerSum 2 a b - floorPowerSum 1 a b := by
    have hstep : ∀ j : ℕ,
        (j : ℤ) * (2 * ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ)) =
          (j : ℤ) * (T (j + 1) - T j) := fun j ↦ by
      rw [two_mul_sum_Icc_succ (c j) (c (j + 1)) (hc_mono j)]
    calc
      2 * (∑ j ∈ Finset.range a, (j : ℤ) *
          ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ))
        = ∑ j ∈ Finset.range a,
            (j : ℤ) * (2 * ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j ∈ Finset.range a, (j : ℤ) * (T (j + 1) - T j) := by simp_rw [hstep]
      _ = ((a : ℤ) - 1) * T a + T 0 - ∑ j ∈ Finset.range a, T j := sum_range_mul_sub_succ T a
      _ = ((a : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) -
            floorPowerSum 2 a b - floorPowerSum 1 a b := by rw [hTa, hT0, hT_sum]; ring
  calc
    12 * wSum b a
      = 2 * (6 * (∑ j ∈ Finset.range a,
            ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (a : ℤ) * (k : ℤ) ^ 2)) -
          6 * (b : ℤ) * (2 * (∑ j ∈ Finset.range a, (j : ℤ) *
            ∑ k ∈ Finset.Icc (c j + 1) (c (j + 1)), (k : ℤ))) -
          12 * (b : ℤ) ^ 2 := by rw [hw_split]; ring
    _ = 2 * ((a : ℤ) * (b : ℤ) * ((b : ℤ) + 1) * (2 * (b : ℤ) + 1)) -
          6 * (b : ℤ) * (((a : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) - floorPowerSum 2 a b) +
          3 * (b : ℤ) * (2 * floorPowerSum 1 a b) - 12 * (b : ℤ) ^ 2 := by
        rw [hsq_sum, hlin_sum]; ring
    _ = 6 * (b : ℤ) * floorPowerSum 2 a b +
          (b : ℤ) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) * (3 - (a : ℤ)) := by
        rw [floorPowerSum_one_coprime_mul hb ha hab.symm]; ring

/-- Real identity
$\mathbf{W}(b; a) = \frac{b}{2}\,\mathbf{S}_2(a, b) + \frac{b}{12}(b - 1)(2 b - 1)(3 - a)$ valid
for all positive coprime integers $a$ and $b$. -/
theorem wSum_coprime_eq_floorPowerSum_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (wSum b a : ℝ) =
      ((b : ℝ) / 2) * (floorPowerSum 2 a b : ℝ) +
        ((b : ℝ) / 12) * ((b : ℝ) - 1) * (2 * (b : ℝ) - 1) * (3 - (a : ℝ)) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (wSum_coprime_eq_floorPowerSum_two_mul ha hb hab)
  push_cast at h ⊢; linarith

end Papers.arxiv_2507_11666

end
