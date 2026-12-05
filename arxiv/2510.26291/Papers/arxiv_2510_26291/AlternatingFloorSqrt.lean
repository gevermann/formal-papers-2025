module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Chamberland, Karl Dilcher, "An
   alternating sum of the floor function of square roots", arXiv:2510.26291,
   https://arxiv.org/abs/2510.26291. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An Alternating Sum of the Floor Function of Square Roots

This module formalizes under standard Lean axioms the exact arithmetic identities, proof steps,
paired-difference reformulation, and surplus-zero block decomposition from Marc Chamberland and
Karl Dilcher, *"An alternating sum of the floor function of square roots"* (`arXiv:2510.26291`,
`https://arxiv.org/abs/2510.26291`), including an unconditional proof of the paper's surplus-zero
conjecture on consecutive zero runs of $d_n(\ell)$.

## Main declarations

- `Papers.arxiv_2510_26291.floor_sqrt_nat_eq_natSqrt`: for every $m \in \mathbb{N}$,
  $\lfloor\sqrt{m}\rfloor = \mathrm{Nat.sqrt}(m)$.
- `Papers.arxiv_2510_26291.sum_int_floor_sqrt_prime_mod_four_eq`,
  `Papers.arxiv_2510_26291.sum_floor_sqrt_prime_mod_four_eq`: the Bouniakowski / Pólya–Szegő
  identity $\sum_{j=1}^{(p-1)/4} \lfloor\sqrt{jp}\rfloor = (p^2 - 1)/12$ for primes
  $p \equiv 1 \pmod{4}$.
- `Papers.arxiv_2510_26291.alternatingFloorSqrtSum`: the alternating floor-square-root sum
  $\sum_{j=1}^n (-1)^{j+1} \lfloor\sqrt{jn}\rfloor$.
- `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_eq_sum_ones`,
  `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_eq_sum_ceil`,
  `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_eq_card_odd_ceil`,
  `Papers.arxiv_2510_26291.ceil_sub_sq_div`: double-sum exchange, odd-ceiling counting formula,
  and reflection identity $\lceil (n-k)^2 / n \rceil = n - 2k + \lceil k^2 / n \rceil$.
- `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_eq`,
  `Papers.arxiv_2510_26291.sum_alternating_floor_sqrt_eq`,
  `Papers.arxiv_2510_26291.sum_Icc_int_alternating_floor_sqrt_eq`: closed-form evaluation
  $\sum_{j=1}^n (-1)^{j+1} \lfloor\sqrt{jn}\rfloor = (n + 1) / 2$ for every odd integer $n \ge 1$.
- `Papers.arxiv_2510_26291.floorSqrtDiff`,
  `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_top_term`,
  `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_top_term_ne_one`,
  `Papers.arxiv_2510_26291.alternatingFloorSqrtSum_eq_sub_sum_floorSqrtDiff`,
  `Papers.arxiv_2510_26291.sum_alternating_floor_sqrt_eq_iff_sum_floorSqrtDiff`,
  `Papers.arxiv_2510_26291.sum_floorSqrtDiff_eq`,
  `Papers.arxiv_2510_26291.map_floorSqrtDiff_33`: paired differences
  $d_n(\ell) = \lfloor\sqrt{2\ell n}\rfloor - \lfloor\sqrt{(2\ell - 1)n}\rfloor$, top-summand
  evaluation $(-1)^{n+1}\lfloor\sqrt{n^2}\rfloor = n$ for odd $n$ (with $\ne 1$ for odd
  $n \ge 3$), equivalence with $\sum_{\ell=1}^{(n-1)/2} d_n(\ell) = (n - 1) / 2$, and explicit
  evaluation at $n = 33$.
- `Papers.arxiv_2510_26291.zeroRunStart`,
  `Papers.arxiv_2510_26291.exists_disjoint_zero_runs_floorSqrtDiff`,
  `Papers.arxiv_2510_26291.biUnion_zeroRunStart_eq_zero_set`,
  `Papers.arxiv_2510_26291.mem_zero_set_iff_exists_zeroRunStart`: unconditional proof of the
  paper's conjecture assigning to every $\lambda \ge 1$ with $\delta := d_n(\lambda) \ge 2$ a
  contiguous block of $\delta - 1$ zeros of $d_n$, pairwise disjoint across $\lambda$ and
  exhausting all zeros of $d_n$ on $[1, (n - 1) / 2]$.
- `Papers.arxiv_2510_26291.floor_sqrt_eq_sum_liouville_mul_floor_div`: Liouville floor-quotient
  identity $\lfloor\sqrt{k}\rfloor = \sum_{d=1}^k \lambda(d) \lfloor k / d \rfloor$.

## Source correspondence

- `alternating9.tex`:
  - Section 1, Equation `(1.1)`: `sum_int_floor_sqrt_prime_mod_four_eq`,
    `sum_floor_sqrt_prime_mod_four_eq`.
  - Section 1, Theorem 1.1: `alternatingFloorSqrtSum`,
    `alternatingFloorSqrtSum_eq`, `sum_alternating_floor_sqrt_eq`,
    `sum_Icc_int_alternating_floor_sqrt_eq`.
  - Section 2, Equations `(2.1)`, `(2.2)`, and
    ceiling reflection: `alternatingFloorSqrtSum_eq_sum_ones`,
    `alternatingFloorSqrtSum_eq_sum_ceil`, `alternatingFloorSqrtSum_eq_card_odd_ceil`,
    `ceil_sub_sq_div`.
  - Section 2, Equations `(2.3)`, `(2.4)`, Table 1 (`n = 33`), and
    Conjecture 2.1: `floorSqrtDiff`,
    `alternatingFloorSqrtSum_top_term`, `alternatingFloorSqrtSum_top_term_ne_one`,
    `alternatingFloorSqrtSum_eq_sub_sum_floorSqrtDiff`,
    `sum_alternating_floor_sqrt_eq_iff_sum_floorSqrtDiff`, `sum_int_floorSqrtDiff_eq`,
    `sum_floorSqrtDiff_eq`, `map_floorSqrtDiff_33`, `zeroRunStart`, `zeroRunStart_33_1`,
    `zeroRunStart_33_2`, `zeroRunStart_33_3`, `exists_disjoint_zero_runs_floorSqrtDiff`,
    `biUnion_zeroRunStart_eq_zero_set`, `mem_zero_set_iff_exists_zeroRunStart`.
  - Section 4, Remark 2, Equation `(4.1)`:
    `floor_sqrt_eq_sum_liouville_mul_floor_div`.

## Formalization Notes

- Section 2, prose slip (`alternating9.tex`, line 142, `arXiv:2510.26291v1`): the text writes
  "The summand for $j=n$ in \eqref{7.1} is clearly 1", whereas for odd $n$ the $j = n$ summand
  $(-1)^{n+1}\lfloor\sqrt{n \cdot n}\rfloor$ of `(1.2)` equals $n$ (witnessed by
  `alternatingFloorSqrtSum_top_term`, and $\ne 1$ for every odd $n \ge 3$ by
  `alternatingFloorSqrtSum_top_term_ne_one` and `alternatingFloorSqrtSum_top_term_three`), with
  the equivalence `(2.4)` unaffected (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2510_26291

/-! ### Integer square roots and the prime congruence sum -/

private theorem nat_sqrt_lt {m b : ℕ} (h : m < b ^ 2) : Nat.sqrt m < b := by
  by_contra hge
  have hle : b * b ≤ m := Nat.le_sqrt.mp (Nat.not_lt.mp hge)
  nlinarith

/-- For every natural number $m$, the integer floor of the real square root $\sqrt{m}$ equals the
integer cast of `Nat.sqrt m`. -/
theorem floor_sqrt_nat_eq_natSqrt (m : ℕ) : ⌊√(m : ℝ)⌋ = (Nat.sqrt m : ℤ) := by
  rw [Int.floor_eq_iff]
  refine ⟨Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' m), ?_⟩
  have hlt : (m : ℝ) < ((Nat.sqrt m : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  exact (Real.sqrt_lt' (by positivity)).mpr (by simpa using hlt)

private theorem floor_sqrt_mul_nat_eq_natSqrt (a b : ℕ) :
    ⌊√((a : ℝ) * (b : ℝ))⌋ = (Nat.sqrt (a * b) : ℤ) := by
  rw [← Nat.cast_mul, floor_sqrt_nat_eq_natSqrt]

private theorem six_mul_sum_Icc_sq (K : ℕ) :
    6 * ∑ k ∈ Finset.Icc 1 K, k ^ 2 = K * (K + 1) * (2 * K + 1) := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp; omega
    rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), mul_add, ih]
    ring

private theorem two_mul_sum_sq_mod_prime {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    2 * ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), k ^ 2 % p = ((p - 1) / 2) * p := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  set K := (p - 1) / 2
  have hpK : p = 2 * K + 1 := by omega
  obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
  let φ : ℕ → ℕ := fun k ↦
    if (u * (k : ZMod p)).val ≤ K then (u * (k : ZMod p)).val else p - (u * (k : ZMod p)).val
  have hk_ne : ∀ {k : ℕ}, k ∈ Finset.Icc 1 K → (k : ZMod p) ≠ 0 := by
    intro k hk h0
    rw [Finset.mem_Icc] at hk
    exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff k p).mp h0)) (by omega)
  have hφ_mem : ∀ {k : ℕ}, k ∈ Finset.Icc 1 K → φ k ∈ Finset.Icc 1 K := by
    intro k hk
    have hm_ne : (u * (k : ZMod p)).val ≠ 0 :=
      (ZMod.val_ne_zero _).mpr (mul_ne_zero hu0 (hk_ne hk))
    have hm_lt : (u * (k : ZMod p)).val < p := ZMod.val_lt _
    rw [Finset.mem_Icc]; dsimp only [φ]; split_ifs <;> omega
  have hφ_sq : ∀ {k : ℕ}, k ∈ Finset.Icc 1 K → (φ k) ^ 2 % p = p - k ^ 2 % p := by
    intro k hk
    have hφ_zmod : ((φ k : ℕ) : ZMod p) ^ 2 = -((k : ZMod p) ^ 2) := by
      set m := (u * (k : ZMod p)).val
      have hm_lt : m < p := ZMod.val_lt _
      have hm_cast : (m : ZMod p) = u * (k : ZMod p) := ZMod.natCast_zmod_val _
      have hsq_m : ((φ k : ℕ) : ZMod p) ^ 2 = (m : ZMod p) ^ 2 := by
        dsimp only [φ]
        split_ifs with hle
        · rfl
        · rw [Nat.cast_sub (le_of_lt hm_lt), ZMod.natCast_self, zero_sub, neg_sq]
      rw [hsq_m, hm_cast, mul_pow, sq u, ← hu, neg_one_mul]
    have hsum_zmod : (((φ k) ^ 2 + k ^ 2 : ℕ) : ZMod p) = 0 := by
      push_cast; rw [hφ_zmod]; ring
    have hdvd_nat : p ∣ (φ k) ^ 2 + k ^ 2 := (ZMod.natCast_eq_zero_iff _ p).mp hsum_zmod
    have heq : (φ k) ^ 2 + k ^ 2 =
        p * ((φ k) ^ 2 / p + k ^ 2 / p) + ((φ k) ^ 2 % p + k ^ 2 % p) := by
      linarith [Nat.div_add_mod ((φ k) ^ 2) p, Nat.div_add_mod (k ^ 2) p]
    rw [heq] at hdvd_nat
    obtain ⟨c, hc⟩ := (Nat.dvd_add_right (dvd_mul_right p _)).mp hdvd_nat
    have hr1_pos : 0 < k ^ 2 % p := Nat.pos_of_ne_zero fun h0 ↦
      hk_ne hk ((ZMod.natCast_eq_zero_iff k p).mpr (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
    have hr1_lt : k ^ 2 % p < p := Nat.mod_lt _ hp.pos
    have hr2_lt : (φ k) ^ 2 % p < p := Nat.mod_lt _ hp.pos
    have hc0 : c ≠ 0 := by rintro rfl; omega
    have hc2 : c < 2 := by
      by_contra hge; have := Nat.mul_le_mul_left p (Nat.not_lt.mp hge); omega
    have hc1 : c = 1 := by omega
    subst hc1; omega
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 K) := by
    intro a ha b hb hab
    have hsq_eq : p - a ^ 2 % p = p - b ^ 2 % p := by rw [← hφ_sq ha, ← hφ_sq hb, hab]
    have ha_lt : a ^ 2 % p < p := Nat.mod_lt _ hp.pos
    have hb_lt : b ^ 2 % p < p := Nat.mod_lt _ hp.pos
    have hz_eq : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p)) = 0 := by
      have hmod : ((a ^ 2 : ℕ) : ZMod p) = ((b ^ 2 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (by omega)
      push_cast at hmod; linear_combination hmod
    have ha' : 1 ≤ a ∧ a ≤ K := Finset.mem_Icc.mp ha
    have hb' : 1 ≤ b ∧ b ≤ K := Finset.mem_Icc.mp hb
    rcases mul_eq_zero.mp hz_eq with hsub | hadd
    · have ha_eq : (a : ZMod p).val = (b : ZMod p).val := congrArg ZMod.val (sub_eq_zero.mp hsub)
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at ha_eq
    · have h0 : (((a + b : ℕ) : ZMod p)) = 0 := by push_cast; exact hadd
      have hdvd := (ZMod.natCast_eq_zero_iff (a + b) p).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have himg_eq : (Finset.Icc 1 K).image φ = Finset.Icc 1 K :=
    Finset.eq_of_subset_of_card_le
      (fun y hy ↦ by rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩; exact hφ_mem hk)
      (by rw [Finset.card_image_of_injOn hφ_inj])
  have hsum_eq : ∑ k ∈ Finset.Icc 1 K, k ^ 2 % p = ∑ k ∈ Finset.Icc 1 K, (p - k ^ 2 % p) := by
    conv_lhs => rw [← himg_eq, Finset.sum_image hφ_inj]
    exact Finset.sum_congr rfl fun k hk ↦ hφ_sq hk
  have htwo : 2 * ∑ k ∈ Finset.Icc 1 K, k ^ 2 % p =
      ∑ k ∈ Finset.Icc 1 K, (k ^ 2 % p + (p - k ^ 2 % p)) := by
    calc 2 * ∑ k ∈ Finset.Icc 1 K, k ^ 2 % p
        = (∑ k ∈ Finset.Icc 1 K, k ^ 2 % p) + ∑ k ∈ Finset.Icc 1 K, (p - k ^ 2 % p) := by
            rw [two_mul, ← hsum_eq]
      _ = ∑ k ∈ Finset.Icc 1 K, (k ^ 2 % p + (p - k ^ 2 % p)) := (Finset.sum_add_distrib).symm
  have hconst : ∑ k ∈ Finset.Icc 1 K, (k ^ 2 % p + (p - k ^ 2 % p)) = ∑ _k ∈ Finset.Icc 1 K, p :=
    Finset.sum_congr rfl fun k _ ↦ by have := Nat.mod_lt (k ^ 2) hp.pos; omega
  rw [htwo, hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

private theorem twelve_mul_sum_natSqrt_prime_mod_four {p : ℕ} (hp : Nat.Prime p)
    (hp4 : p % 4 = 1) :
    12 * ∑ j ∈ Finset.Icc 1 ((p - 1) / 4), Nat.sqrt (j * p) = p ^ 2 - 1 := by
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  set M := (p - 1) / 4
  set K := (p - 1) / 2
  have hM_pos : 1 ≤ M := by omega
  have hKM : K = 2 * M := by omega
  have hpM : p = 4 * M + 1 := by omega
  have hpK : p = 2 * K + 1 := by omega
  have hsqrt_eq : ∀ j ∈ Finset.Icc 1 M,
      Nat.sqrt (j * p) = ∑ k ∈ Finset.Icc 1 K, if k ^ 2 ≤ j * p then 1 else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hle_K : Nat.sqrt (j * p) ≤ K := Nat.lt_succ_iff.mp (nat_sqrt_lt (by nlinarith))
    have hfilter : ((Finset.Icc 1 K).filter (fun k : ℕ ↦ k ^ 2 ≤ j * p)) =
        Finset.Icc 1 (Nat.sqrt (j * p)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨h1, _⟩, hk2⟩ ↦ ⟨h1, Nat.le_sqrt.mpr (by simpa [sq] using hk2)⟩,
        fun ⟨h1, hks⟩ ↦ ⟨⟨h1, le_trans hks hle_K⟩, by simpa [sq] using Nat.le_sqrt.mp hks⟩⟩
    rw [← Finset.card_filter, hfilter, Nat.card_Icc, Nat.add_sub_cancel]
  have hswap : ∑ j ∈ Finset.Icc 1 M, Nat.sqrt (j * p) =
      ∑ k ∈ Finset.Icc 1 K, ∑ j ∈ Finset.Icc 1 M, (if k ^ 2 ≤ j * p then 1 else 0) := by
    rw [Finset.sum_congr rfl hsqrt_eq, Finset.sum_comm]
  have hq_lt_M : ∀ k ∈ Finset.Icc 1 K, k ^ 2 / p < M := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hmul : p * (k ^ 2 / p) ≤ k ^ 2 := Nat.mul_div_le (k ^ 2) p
    have hk2_lt : k ^ 2 < M * p := by nlinarith
    nlinarith
  have hinner : ∀ k ∈ Finset.Icc 1 K,
      (∑ j ∈ Finset.Icc 1 M, if k ^ 2 ≤ j * p then 1 else 0) = M - k ^ 2 / p := by
    intro k hk
    have hql := hq_lt_M k hk
    rw [Finset.mem_Icc] at hk
    have hmod_pos : 0 < k ^ 2 % p := by
      refine Nat.pos_of_ne_zero fun h0 ↦ ?_
      exact absurd (Nat.le_of_dvd (by omega) (hp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
        (by omega)
    have hmod_lt : k ^ 2 % p < p := Nat.mod_lt _ hp.pos
    have hdiv_mod := Nat.div_add_mod (k ^ 2) p
    have hfilter : ((Finset.Icc 1 M).filter (fun j : ℕ ↦ k ^ 2 ≤ j * p)) =
        Finset.Icc (k ^ 2 / p + 1) M := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨⟨_, hjM⟩, hkj⟩ ↦ ⟨?_, hjM⟩, fun ⟨hqj, hjM⟩ ↦ ⟨⟨?_, hjM⟩, ?_⟩⟩
      · by_contra hlt
        have hj_le : j ≤ k ^ 2 / p := by omega
        nlinarith
      · have := Nat.zero_le (k ^ 2 / p); omega
      · nlinarith
    rw [← Finset.card_filter, hfilter, Nat.card_Icc]
    omega
  rw [hswap, Finset.sum_congr rfl hinner]
  set S := ∑ k ∈ Finset.Icc 1 K, (M - k ^ 2 / p)
  set D := ∑ k ∈ Finset.Icc 1 K, k ^ 2 / p
  set R := ∑ k ∈ Finset.Icc 1 K, k ^ 2 % p
  set Q2 := ∑ k ∈ Finset.Icc 1 K, k ^ 2
  have hSD : S + D = K * M := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ k ∈ Finset.Icc 1 K, (M - k ^ 2 / p + k ^ 2 / p) = ∑ _k ∈ Finset.Icc 1 K, M :=
      Finset.sum_congr rfl fun k hk ↦ by have := hq_lt_M k hk; omega
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hpDR : p * D + R = Q2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Nat.div_add_mod (k ^ 2) p
  have h6Q2 : 6 * Q2 = K * (K + 1) * p := by rw [six_mul_sum_Icc_sq, ← hpK]
  have h2R : 2 * R = K * p := two_mul_sum_sq_mod_prime hp hp4
  have h12S : 12 * S + 2 * K * (K + 1) = 12 * K * M + 6 * K :=
    Nat.mul_left_cancel hp.pos (by nlinarith)
  have h12S_add : 12 * S + 1 = p ^ 2 := by nlinarith
  omega

/-- For every prime $p \equiv 1 \pmod{4}$, the integer sum
$\sum_{j=1}^{(p-1)/4} \lfloor\sqrt{jp}\rfloor$ equals $(p^2 - 1) / 12$. -/
theorem sum_int_floor_sqrt_prime_mod_four_eq {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    (∑ j ∈ Finset.Icc 1 ((p - 1) / 4), ⌊√((j : ℝ) * (p : ℝ))⌋) = ((p : ℤ) ^ 2 - 1) / 12 := by
  set S := ∑ j ∈ Finset.Icc 1 ((p - 1) / 4), Nat.sqrt (j * p)
  have hcast : (∑ j ∈ Finset.Icc 1 ((p - 1) / 4), ⌊√((j : ℝ) * (p : ℝ))⌋) = (S : ℤ) := by
    dsimp only [S]; push_cast
    exact Finset.sum_congr rfl fun j _ ↦ floor_sqrt_mul_nat_eq_natSqrt j p
  rw [hcast]
  have h12 : 12 * S = p ^ 2 - 1 := twelve_mul_sum_natSqrt_prime_mod_four hp hp4
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have h12_add : 12 * S + 1 = p ^ 2 := by omega
  have hZ : (p : ℤ) ^ 2 - 1 = (S : ℤ) * 12 := by
    have hZ' : ((12 * S + 1 : ℕ) : ℤ) = ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast h12_add
    push_cast at hZ'; linarith
  rw [hZ, Int.mul_ediv_cancel _ (by decide)]

/-- For every prime $p \equiv 1 \pmod{4}$, the real sum
$\sum_{j=1}^{(p-1)/4} \lfloor\sqrt{jp}\rfloor$ equals $(p^2 - 1) / 12$. -/
theorem sum_floor_sqrt_prime_mod_four_eq {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) :
    (∑ j ∈ Finset.Icc 1 ((p - 1) / 4), (⌊√((j : ℝ) * (p : ℝ))⌋ : ℝ)) =
      ((p : ℝ) ^ 2 - 1) / 12 := by
  set S := ∑ j ∈ Finset.Icc 1 ((p - 1) / 4), Nat.sqrt (j * p)
  have hcast : (∑ j ∈ Finset.Icc 1 ((p - 1) / 4), (⌊√((j : ℝ) * (p : ℝ))⌋ : ℝ)) = (S : ℝ) := by
    dsimp only [S]; push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact_mod_cast floor_sqrt_mul_nat_eq_natSqrt j p
  rw [hcast]
  have h12 : 12 * S = p ^ 2 - 1 := twelve_mul_sum_natSqrt_prime_mod_four hp hp4
  have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have h12_add : 12 * S + 1 = p ^ 2 := by omega
  have hR : ((12 * S + 1 : ℕ) : ℝ) = ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast h12_add
  push_cast at hR
  linarith

/-! ### The alternating floor-square-root sum and odd-ceiling counting -/

/-- For $n \in \mathbb{N}$, the alternating sum
$\sum_{j=1}^n (-1)^{j+1} \lfloor\sqrt{jn}\rfloor$. -/
noncomputable def alternatingFloorSqrtSum (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (j + 1) * ⌊√((j : ℝ) * (n : ℝ))⌋

/-- Unfolded sum definition of `alternatingFloorSqrtSum`. -/
theorem alternatingFloorSqrtSum_def (n : ℕ) :
    alternatingFloorSqrtSum n =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (j + 1) * ⌊√((j : ℝ) * (n : ℝ))⌋ := by rfl

/-- At $n = 0$, the alternating floor-square-root sum over the empty interval is $0$. -/
@[simp, grind =]
theorem alternatingFloorSqrtSum_zero : alternatingFloorSqrtSum 0 = 0 := by
  simp [alternatingFloorSqrtSum]

/-- At $n = 1$, the alternating floor-square-root sum equals $1$. -/
@[simp, grind =]
theorem alternatingFloorSqrtSum_one : alternatingFloorSqrtSum 1 = 1 := by
  simp [alternatingFloorSqrtSum]

/-- Rewriting each floor term $\lfloor\sqrt{jn}\rfloor$ as the sum of $1$ over
$1 \le k \le \lfloor\sqrt{jn}\rfloor$. -/
theorem alternatingFloorSqrtSum_eq_sum_ones (n : ℕ) :
    alternatingFloorSqrtSum n =
      ∑ j ∈ Finset.Icc 1 n,
        (-1 : ℤ) ^ (j + 1) * ∑ _k ∈ Finset.Icc (1 : ℤ) ⌊√((j : ℝ) * (n : ℝ))⌋, (1 : ℤ) := by
  rw [alternatingFloorSqrtSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnonneg : (0 : ℤ) ≤ ⌊√((j : ℝ) * (n : ℝ))⌋ :=
    Int.floor_nonneg.mpr (Real.sqrt_nonneg _)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  ring

private theorem natCast_ceil_of_nonneg {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℤ) = ⌈x⌉ := by
  refine le_antisymm ?_ (Int.ceil_le.mpr (by exact_mod_cast Nat.le_ceil x))
  have h0 : 0 ≤ ⌈x⌉ := Int.ceil_nonneg hx
  set m := ⌈x⌉.toNat
  have hm : (m : ℤ) = ⌈x⌉ := Int.toNat_of_nonneg h0
  have hle : ⌈x⌉₊ ≤ m := Nat.ceil_le.mpr (by rw [← Int.cast_natCast, hm]; exact Int.le_ceil x)
  rw [← hm]
  exact_mod_cast hle

/-- Interchanging the order of summation in `alternatingFloorSqrtSum n` for $n \ge 1$ expresses the
sum as $\sum_{k=1}^n \sum_{j=\lceil k^2 / n \rceil}^n (-1)^{j+1}$. -/
theorem alternatingFloorSqrtSum_eq_sum_ceil {n : ℕ} (hn : 1 ≤ n) :
    alternatingFloorSqrtSum n =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉₊ n, (-1 : ℤ) ^ (j + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [alternatingFloorSqrtSum_def]
  have h1 : ∀ j ∈ Finset.Icc 1 n,
      (-1 : ℤ) ^ (j + 1) * ⌊√((j : ℝ) * (n : ℝ))⌋ =
        ∑ k ∈ Finset.Icc 1 n, if k ≤ Nat.sqrt (j * n) then (-1 : ℤ) ^ (j + 1) else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [floor_sqrt_mul_nat_eq_natSqrt]
    have hsn_le : Nat.sqrt (j * n) ≤ n := by
      simpa using Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n hj.2)
    have hfilter : ((Finset.Icc 1 n).filter (fun k : ℕ ↦ k ≤ Nat.sqrt (j * n))) =
        Finset.Icc 1 (Nat.sqrt (j * n)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hk_pos : 0 < ((k : ℝ) ^ 2) / (n : ℝ) := by
    have hk1 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hceil_pos : 1 ≤ ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (by rw [ne_eq, Nat.ceil_eq_zero, not_le]; exact hk_pos)
  have hiff : ∀ j : ℕ, k ≤ Nat.sqrt (j * n) ↔ ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉₊ ≤ j := by
    intro j
    rw [Nat.le_sqrt, ← sq, Nat.ceil_le, div_le_iff₀ hn_pos]
    exact_mod_cast Iff.rfl
  have hfilter : ((Finset.Icc 1 n).filter (fun j : ℕ ↦ k ≤ Nat.sqrt (j * n))) =
      Finset.Icc ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉₊ n := by
    ext j; simp only [Finset.mem_filter, Finset.mem_Icc, hiff]; omega
  rw [← Finset.sum_filter, hfilter]

private theorem sum_Icc_neg_one_pow_succ : ∀ (a d : ℕ), Odd (a + d) →
    (∑ j ∈ Finset.Icc a (a + d), (-1 : ℤ) ^ (j + 1)) = if Odd a then 1 else 0
  | a, 0, ha => by
    have ha' : Odd a := by simpa using ha
    rw [add_zero, Finset.Icc_self, Finset.sum_singleton, ite_eq_left ha',
      Even.neg_one_pow (ha'.add_odd odd_one)]
  | a, 1, ha => by
    have hnot : ¬ Odd a := fun ⟨r, hr⟩ ↦ by obtain ⟨s, hs⟩ := ha; omega
    have hpair : Finset.Icc a (a + 1) = {a, a + 1} := by ext x; simp; omega
    rw [hpair, Finset.sum_pair (by omega), ite_eq_right hnot]; ring
  | a, d + 2, ha => by
    have ha' : Odd (a + d) := by obtain ⟨s, hs⟩ := ha; exact ⟨s - 1, by omega⟩
    have hsplit : Finset.Icc a (a + (d + 2)) =
        insert (a + d + 2) (insert (a + d + 1) (Finset.Icc a (a + d))) := by ext x; simp; omega
    have hm1 : a + d + 2 ∉ insert (a + d + 1) (Finset.Icc a (a + d)) := by
      rw [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : a + d + 1 ∉ Finset.Icc a (a + d) := by rw [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hm1, Finset.sum_insert hm2, sum_Icc_neg_one_pow_succ a d ha']
    ring

/-- For any odd natural number $n$, `alternatingFloorSqrtSum n` equals the number of integers
$1 \le k \le n$ for which $\lceil k^2 / n \rceil$ is odd. -/
theorem alternatingFloorSqrtSum_eq_card_odd_ceil {n : ℕ} (hn : Odd n) :
    alternatingFloorSqrtSum n =
      ((Finset.Icc 1 n).filter (fun k : ℕ ↦ Odd ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉)).card := by
  have hn1 : 1 ≤ n := by obtain ⟨m, rfl⟩ := hn; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [alternatingFloorSqrtSum_eq_sum_ceil hn1]
  have hinner : ∀ k ∈ Finset.Icc 1 n,
      (∑ j ∈ Finset.Icc ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉₊ n, (-1 : ℤ) ^ (j + 1)) =
        if Odd ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉ then 1 else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    set c := ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉₊
    have hc_le : c ≤ n := Nat.ceil_le.mpr (by
      rw [div_le_iff₀ hn_pos]
      have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
      nlinarith)
    have hhd : c + (n - c) = n := by omega
    have hsum := sum_Icc_neg_one_pow_succ c (n - c) (hhd.symm ▸ hn)
    rw [hhd] at hsum
    have hodd_iff : Odd c ↔ Odd ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉ := by
      rw [← natCast_ceil_of_nonneg (by positivity), Int.odd_natCast]
    rw [hsum]
    by_cases hc_odd : Odd c
    · rw [ite_eq_left hc_odd, ite_eq_left (hodd_iff.mp hc_odd)]
    · rw [ite_eq_right hc_odd, ite_eq_right (mt hodd_iff.mpr hc_odd)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For every integer $n \ge 1$ and every $k \in \mathbb{Z}$,
$\lceil (n - k)^2 / n \rceil = n - 2k + \lceil k^2 / n \rceil$. -/
theorem ceil_sub_sq_div {n : ℤ} (hn : 1 ≤ n) (k : ℤ) :
    ⌈((n - k : ℝ) ^ 2) / (n : ℝ)⌉ = n - 2 * k + ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉ := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hsplit : ((n - k : ℝ) ^ 2) / (n : ℝ) =
      ((n - 2 * k : ℤ) : ℝ) + ((k : ℝ) ^ 2) / (n : ℝ) := by
    push_cast; field_simp; ring
  rw [hsplit, Int.ceil_intCast_add]

private theorem ceil_nat_sub_sq_div {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ⌈(((n - k : ℕ) : ℝ) ^ 2) / (n : ℝ)⌉ = (n : ℤ) - 2 * (k : ℤ) + ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉ := by
  have hsub : (((n - k : ℕ) : ℝ)) = ((n : ℤ) : ℝ) - ((k : ℤ) : ℝ) := by
    rw [Nat.cast_sub hk]; push_cast; rfl
  have h := ceil_sub_sq_div (n := (n : ℤ)) (by exact_mod_cast hn) (k : ℤ)
  simpa [hsub] using h

/-- Closed-form integer evaluation: for every odd natural number $n$,
$\sum_{j=1}^n (-1)^{j+1} \lfloor\sqrt{jn}\rfloor = (n + 1) / 2$. -/
theorem alternatingFloorSqrtSum_eq {n : ℕ} (hn : Odd n) :
    alternatingFloorSqrtSum n = ((n : ℤ) + 1) / 2 := by
  rw [alternatingFloorSqrtSum_eq_card_odd_ceil hn]
  obtain ⟨m, rfl⟩ := hn
  set n' := 2 * m + 1
  let P : ℕ → Prop := fun k ↦ Odd ⌈((k : ℝ) ^ 2) / (n' : ℝ)⌉
  classical
  have hsplit_top : Finset.Icc 1 n' = insert n' (Finset.Icc 1 (2 * m)) := by
    ext k; simp [n']; omega
  have htop_odd : P n' := by
    dsimp only [P]
    have hn0 : (n' : ℝ) ≠ 0 := by positivity
    have hdiv : ((n' : ℝ) ^ 2) / (n' : ℝ) = ((n' : ℤ) : ℝ) := by push_cast; field_simp
    rw [hdiv, Int.ceil_intCast, Int.odd_natCast]
    exact ⟨m, rfl⟩
  have hsplit_halves : Finset.Icc 1 (2 * m) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext k; simp; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
  have hrefl : ((Finset.Icc (m + 1) (2 * m)).filter P).card =
      ((Finset.Icc 1 m).filter (fun k : ℕ ↦ ¬ P k)).card := by
    refine Finset.card_bij (fun k _ ↦ n' - k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, fun hodd_nk ↦ ?_⟩
      dsimp only [P] at hk hodd_nk
      have hk_eq : k = n' - (n' - k) := by omega
      have hceil := ceil_nat_sub_sq_div (n := n') (k := n' - k) (by omega) (by omega)
      rw [← hk_eq] at hceil
      have hodd_diff : Odd ((n' : ℤ) - 2 * ((n' - k : ℕ) : ℤ)) :=
        ⟨(m : ℤ) - ((n' - k : ℕ) : ℤ), by dsimp only [n']; push_cast; ring⟩
      have hev : Even ⌈((k : ℝ) ^ 2) / (n' : ℝ)⌉ := by
        rw [hceil]; exact hodd_diff.add_odd hodd_nk
      exact (Int.not_odd_iff_even.mpr hev) hk.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk
      refine ⟨n' - k, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      dsimp only [P] at hk ⊢
      rw [ceil_nat_sub_sq_div (by omega) (by omega)]
      have hodd_diff : Odd ((n' : ℤ) - 2 * (k : ℤ)) :=
        ⟨(m : ℤ) - (k : ℤ), by dsimp only [n']; push_cast; ring⟩
      exact hodd_diff.add_even (Int.not_odd_iff_even.mp hk.2)
  change (((Finset.Icc 1 n').filter P).card : ℤ) = ((n' : ℤ) + 1) / 2
  have hnot_mem : n' ∉ (Finset.Icc 1 (2 * m)).filter P := by
    rw [Finset.mem_filter, Finset.mem_Icc]; dsimp only [n']; omega
  rw [hsplit_top, Finset.filter_insert, ite_eq_left htop_odd, Finset.card_insert_of_notMem hnot_mem,
    hsplit_halves, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), hrefl,
    Finset.card_filter_add_card_filter_not, Nat.card_Icc, Nat.add_sub_cancel]
  dsimp only [n']; omega

/-- For any odd natural number $n$, the real alternating sum
$\sum_{j=1}^n (-1)^{j+1} \lfloor\sqrt{jn}\rfloor$ equals $(n + 1) / 2$. -/
theorem sum_alternating_floor_sqrt_eq {n : ℕ} (hn : Odd n) :
    (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * (⌊√((j : ℝ) * (n : ℝ))⌋ : ℝ)) =
      ((n : ℝ) + 1) / 2 := by
  have hcast : (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * (⌊√((j : ℝ) * (n : ℝ))⌋ : ℝ)) =
      (alternatingFloorSqrtSum n : ℝ) := by rw [alternatingFloorSqrtSum_def]; push_cast; rfl
  rw [hcast, alternatingFloorSqrtSum_eq hn]
  obtain ⟨m, rfl⟩ := hn
  have hdiv : (((2 * m + 1 : ℕ) : ℤ) + 1) / 2 = (m : ℤ) + 1 := by omega
  rw [hdiv]; push_cast; ring

/-- Integer-indexed formulation: for any odd integer $n \ge 1$,
$\sum_{j=1}^n (-1)^{j+1} \lfloor\sqrt{jn}\rfloor = (n + 1) / 2$. -/
theorem sum_Icc_int_alternating_floor_sqrt_eq {n : ℤ} (hn_pos : 1 ≤ n) (hn : Odd n) :
    (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * (⌊√((j : ℝ) * (n : ℝ))⌋ : ℝ)) =
      ((n : ℝ) + 1) / 2 := by
  lift n to ℕ using (by omega)
  have hn_nat : Odd n := (Int.odd_natCast n).mp hn
  have himg : Finset.Icc (1 : ℤ) (n : ℤ) = (Finset.Icc 1 n).map Nat.castEmbedding := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_map, Nat.castEmbedding_apply]
    refine ⟨fun ⟨h1, hx⟩ ↦ ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rintro ⟨j, ⟨h1, hj⟩, rfl⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast hj⟩
  rw [himg, Finset.sum_map]
  have hcongr : (∑ j ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ ((Nat.castEmbedding j : ℤ) + 1) *
        (⌊√(((Nat.castEmbedding j : ℤ) : ℝ) * ((n : ℤ) : ℝ))⌋ : ℝ)) =
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * (⌊√((j : ℝ) * (n : ℝ))⌋ : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.castEmbedding_apply, Int.cast_natCast]
    have hpow : (-1 : ℝ) ^ ((j : ℤ) + 1) = (-1 : ℝ) ^ (j + 1) := by
      have hj1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hj1, zpow_natCast]
    rw [hpow]
  rw [hcongr, Int.cast_natCast, sum_alternating_floor_sqrt_eq hn_nat]

/-! ### Paired differences and unconditional surplus-zero block decomposition -/

/-- For $n, \ell \in \mathbb{N}$, the paired floor-square-root difference
$d_n(\ell) := \lfloor\sqrt{2\ell n}\rfloor - \lfloor\sqrt{(2\ell - 1)n}\rfloor$. -/
noncomputable def floorSqrtDiff (n ℓ : ℕ) : ℤ :=
  ⌊√(2 * (ℓ : ℝ) * (n : ℝ))⌋ - ⌊√((2 * (ℓ : ℝ) - 1) * (n : ℝ))⌋

/-- Unfolded difference definition of `floorSqrtDiff`. -/
theorem floorSqrtDiff_def (n ℓ : ℕ) :
    floorSqrtDiff n ℓ =
      ⌊√(2 * (ℓ : ℝ) * (n : ℝ))⌋ - ⌊√((2 * (ℓ : ℝ) - 1) * (n : ℝ))⌋ := by rfl

/-- At $n = 0$, every paired difference vanishes. -/
@[simp, grind =]
theorem floorSqrtDiff_zero_left (ℓ : ℕ) : floorSqrtDiff 0 ℓ = 0 := by
  simp [floorSqrtDiff]

/-- For every $\ell \ge 1$, `floorSqrtDiff n ℓ` equals
$\mathrm{Nat.sqrt}(2\ell n) - \mathrm{Nat.sqrt}((2\ell - 1)n)$. -/
theorem floorSqrtDiff_eq_natSqrt {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    floorSqrtDiff n ℓ = (Nat.sqrt (2 * ℓ * n) : ℤ) - (Nat.sqrt ((2 * ℓ - 1) * n) : ℤ) := by
  rw [floorSqrtDiff_def]
  have h1 : 2 * (ℓ : ℝ) * (n : ℝ) = ((2 * ℓ * n : ℕ) : ℝ) := by push_cast; ring
  have h2 : (2 * (ℓ : ℝ) - 1) * (n : ℝ) = (((2 * ℓ - 1) * n : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)]; push_cast; ring
  rw [h1, h2, floor_sqrt_nat_eq_natSqrt, floor_sqrt_nat_eq_natSqrt]

private theorem sum_Icc_two_mul_pairing (f : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 (2 * m), f j) =
      ∑ ℓ ∈ Finset.Icc 1 m, (f (2 * ℓ - 1) + f (2 * ℓ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by ext x; simp; omega
    have h2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by ext x; simp; omega
    have hm1 : 2 * k + 2 ∉ insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
      rw [Finset.mem_insert, Finset.mem_Icc]; omega
    have hm2 : 2 * k + 1 ∉ Finset.Icc 1 (2 * k) := by rw [Finset.mem_Icc]; omega
    have hm3 : k + 1 ∉ Finset.Icc 1 k := by rw [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert hm1, Finset.sum_insert hm2, ih, h2, Finset.sum_insert hm3]
    have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hsub2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hsub1, hsub2]; ring

/-- For every odd natural number $n$, the top ($j = n$) summand
$(-1)^{n+1}\lfloor\sqrt{n \cdot n}\rfloor$ of `alternatingFloorSqrtSum n` equals $n$. -/
theorem alternatingFloorSqrtSum_top_term {n : ℕ} (hn : Odd n) :
    (-1 : ℤ) ^ (n + 1) * ⌊√((n : ℝ) * (n : ℝ))⌋ = (n : ℤ) := by
  obtain ⟨m, rfl⟩ := hn
  have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
  rw [hev.neg_one_pow, one_mul, floor_sqrt_mul_nat_eq_natSqrt, Nat.sqrt_eq]

/-- For every odd natural number $n \ge 3$, the top ($j = n$) summand
$(-1)^{n+1}\lfloor\sqrt{n \cdot n}\rfloor$ of `alternatingFloorSqrtSum n` is not $1$. -/
theorem alternatingFloorSqrtSum_top_term_ne_one {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (-1 : ℤ) ^ (n + 1) * ⌊√((n : ℝ) * (n : ℝ))⌋ ≠ 1 := by
  rw [alternatingFloorSqrtSum_top_term hn]
  omega

/-- Concrete witness at $n = 3$ showing that the top ($j = n$) summand
$(-1)^{n+1}\lfloor\sqrt{n \cdot n}\rfloor$ of `alternatingFloorSqrtSum n` differs from $1$. -/
theorem alternatingFloorSqrtSum_top_term_three :
    (-1 : ℤ) ^ (3 + 1) * ⌊√((3 : ℝ) * (3 : ℝ))⌋ ≠ 1 :=
  alternatingFloorSqrtSum_top_term_ne_one ⟨1, rfl⟩ le_rfl

/-- Grouping adjacent odd-even pairs and isolating the final term $j = n$ expresses
`alternatingFloorSqrtSum n` as $n - \sum_{\ell=1}^{(n-1)/2} d_n(\ell)$ for odd $n$. -/
theorem alternatingFloorSqrtSum_eq_sub_sum_floorSqrtDiff {n : ℕ} (hn : Odd n) :
    alternatingFloorSqrtSum n =
      (n : ℤ) - ∑ ℓ ∈ Finset.Icc 1 ((n - 1) / 2), floorSqrtDiff n ℓ := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm, alternatingFloorSqrtSum_def]
  have hsplit : Finset.Icc 1 (2 * m + 1) = insert (2 * m + 1) (Finset.Icc 1 (2 * m)) := by
    ext j; simp; omega
  have hnot_mem : 2 * m + 1 ∉ Finset.Icc 1 (2 * m) := by rw [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnot_mem]
  have htop : (-1 : ℤ) ^ (2 * m + 1 + 1) *
      ⌊√(((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ))⌋ = ((2 * m + 1 : ℕ) : ℤ) := by
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    rw [hev.neg_one_pow, one_mul, floor_sqrt_mul_nat_eq_natSqrt, Nat.sqrt_eq]
  rw [htop, sum_Icc_two_mul_pairing]
  have hpair : ∀ ℓ ∈ Finset.Icc 1 m,
      ((-1 : ℤ) ^ (2 * ℓ - 1 + 1) * ⌊√(((2 * ℓ - 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ))⌋ +
        (-1 : ℤ) ^ (2 * ℓ + 1) * ⌊√(((2 * ℓ : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ))⌋) =
      -floorSqrtDiff (2 * m + 1) ℓ := by
    intro ℓ hℓ
    rw [Finset.mem_Icc] at hℓ
    have hev : Even (2 * ℓ - 1 + 1) := ⟨ℓ, by omega⟩
    have hodd : Odd (2 * ℓ + 1) := ⟨ℓ, rfl⟩
    rw [hev.neg_one_pow, hodd.neg_one_pow, one_mul, neg_one_mul,
      floor_sqrt_mul_nat_eq_natSqrt, floor_sqrt_mul_nat_eq_natSqrt, floorSqrtDiff_eq_natSqrt hℓ.1]
    ring
  rw [Finset.sum_congr rfl hpair, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- For odd $n$, the alternating-sum identity
$\sum_{j=1}^n (-1)^{j+1} \lfloor\sqrt{jn}\rfloor = (n + 1) / 2$ is equivalent to the
paired-difference sum identity $\sum_{\ell=1}^{(n-1)/2} d_n(\ell) = (n - 1) / 2$. -/
theorem sum_alternating_floor_sqrt_eq_iff_sum_floorSqrtDiff {n : ℕ} (hn : Odd n) :
    ((∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * (⌊√((j : ℝ) * (n : ℝ))⌋ : ℝ)) =
      ((n : ℝ) + 1) / 2) ↔
    ((∑ ℓ ∈ Finset.Icc 1 ((n - 1) / 2), (floorSqrtDiff n ℓ : ℝ)) = ((n : ℝ) - 1) / 2) := by
  have hbridge : (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * (⌊√((j : ℝ) * (n : ℝ))⌋ : ℝ)) =
      (n : ℝ) - ∑ ℓ ∈ Finset.Icc 1 ((n - 1) / 2), (floorSqrtDiff n ℓ : ℝ) := by
    have hZ := alternatingFloorSqrtSum_eq_sub_sum_floorSqrtDiff hn
    have hcast : (∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (j + 1) * (⌊√((j : ℝ) * (n : ℝ))⌋ : ℝ)) =
        (alternatingFloorSqrtSum n : ℝ) := by rw [alternatingFloorSqrtSum_def]; push_cast; rfl
    rw [hcast, hZ]; push_cast; rfl
  rw [hbridge]
  constructor <;> intro h <;> linarith

/-- For every odd natural number $n$, the integer sum of paired differences satisfies
$\sum_{\ell=1}^{(n-1)/2} d_n(\ell) = (n - 1) / 2$. -/
theorem sum_int_floorSqrtDiff_eq {n : ℕ} (hn : Odd n) :
    (∑ ℓ ∈ Finset.Icc 1 ((n - 1) / 2), floorSqrtDiff n ℓ) = ((n : ℤ) - 1) / 2 := by
  have h1 := alternatingFloorSqrtSum_eq_sub_sum_floorSqrtDiff hn
  have h2 := alternatingFloorSqrtSum_eq hn
  obtain ⟨m, rfl⟩ := hn
  omega

/-- For every odd natural number $n$, the real sum of paired differences satisfies
$\sum_{\ell=1}^{(n-1)/2} d_n(\ell) = (n - 1) / 2$. -/
theorem sum_floorSqrtDiff_eq {n : ℕ} (hn : Odd n) :
    (∑ ℓ ∈ Finset.Icc 1 ((n - 1) / 2), (floorSqrtDiff n ℓ : ℝ)) = ((n : ℝ) - 1) / 2 :=
  (sum_alternating_floor_sqrt_eq_iff_sum_floorSqrtDiff hn).mp (sum_alternating_floor_sqrt_eq hn)

/-- Explicit evaluation of $d_{33}(\ell)$ for $1 \le \ell \le 16$:
$[3, 2, 2, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1]$. -/
theorem map_floorSqrtDiff_33 :
    (List.range' 1 16).map (floorSqrtDiff 33) =
      [3, 2, 2, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1] := by
  have heq : (List.range' 1 16).map (floorSqrtDiff 33) =
      (List.range' 1 16).map
        (fun ℓ ↦ (Nat.sqrt (2 * ℓ * 33) : ℤ) - (Nat.sqrt ((2 * ℓ - 1) * 33) : ℤ)) := by
    refine List.map_congr_left fun ℓ hℓ ↦ ?_
    rcases List.mem_range'.mp hℓ with ⟨i, _, rfl⟩
    exact floorSqrtDiff_eq_natSqrt (by omega)
  rw [heq]
  simp only [List.range', List.map]
  norm_num

/-- If $n$ is odd, $l \ge 1$, and $d_n(l) \ge 2$, then necessarily $l \le (n - 1) / 2$. -/
theorem le_half_of_two_le_floorSqrtDiff {n l : ℕ} (hn : Odd n) (hl : 1 ≤ l)
    (h2 : 2 ≤ floorSqrtDiff n l) : l ≤ (n - 1) / 2 := by
  by_contra hgt
  obtain ⟨m, rfl⟩ := hn
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm] at hgt
  have h2l_ge : 2 * m + 1 ≤ 2 * l - 1 := by omega
  rw [floorSqrtDiff_eq_natSqrt hl] at h2
  set s := Nat.sqrt ((2 * l - 1) * (2 * m + 1))
  have hs_ge : 2 * m + 1 ≤ s := Nat.le_sqrt.mpr (Nat.mul_le_mul_right (2 * m + 1) h2l_ge)
  have hs_succ : (2 * l - 1) * (2 * m + 1) < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hexp : 2 * l * (2 * m + 1) = (2 * l - 1) * (2 * m + 1) + (2 * m + 1) := by
    have hsub : 2 * l - 1 + 1 = 2 * l := by omega
    nlinarith
  have hsqrt_lt : Nat.sqrt (2 * l * (2 * m + 1)) < s + 2 := nat_sqrt_lt (by nlinarith)
  omega

private theorem filter_ceil_eq_two_mul {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_le : ℓ ≤ (n - 1) / 2) :
    ((Finset.Icc 1 (n - 1)).filter (fun k : ℕ ↦ ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉ = 2 * (ℓ : ℤ))) =
      Finset.Icc (Nat.sqrt ((2 * ℓ - 1) * n) + 1) (Nat.sqrt (2 * ℓ * n)) := by
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htop_le : Nat.sqrt (2 * ℓ * n) ≤ n - 1 := by
    have h2l : 2 * ℓ ≤ n - 1 := by omega
    have hmul : 2 * ℓ * n ≤ (n - 1) * n := Nat.mul_le_mul_right n h2l
    have hsub : n - 1 + 1 = n := by omega
    have hlt' : (n - 1) * n < n ^ 2 := by nlinarith
    have hsqrt_lt : Nat.sqrt (2 * ℓ * n) < n := nat_sqrt_lt (lt_of_le_of_lt hmul hlt')
    omega
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Int.ceil_eq_iff]
  constructor
  · rintro ⟨⟨_, _⟩, hlow, hhigh⟩
    rw [lt_div_iff₀ hn_pos] at hlow
    rw [div_le_iff₀ hn_pos] at hhigh
    push_cast at hlow hhigh
    have hlow_nat : (2 * ℓ - 1) * n < k ^ 2 := by
      have hlow' : (((2 * ℓ - 1) * n : ℕ) : ℝ) < (k : ℝ) ^ 2 := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)]
        push_cast; linarith
      exact_mod_cast hlow'
    have hhigh_nat : k ^ 2 ≤ 2 * ℓ * n := by
      have hhigh' : (k : ℝ) ^ 2 ≤ ((2 * ℓ * n : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hhigh'
    refine ⟨?_, Nat.le_sqrt.mpr (by simpa [sq] using hhigh_nat)⟩
    by_contra hnot
    have hk2_le : k ^ 2 ≤ (2 * ℓ - 1) * n :=
      by simpa [sq] using Nat.le_sqrt.mp (by omega : k ≤ Nat.sqrt ((2 * ℓ - 1) * n))
    omega
  · rintro ⟨hlow_k, hhigh_k⟩
    refine ⟨⟨by omega, le_trans hhigh_k htop_le⟩, ?_, ?_⟩
    · rw [lt_div_iff₀ hn_pos]
      push_cast
      have hlt_nat : (2 * ℓ - 1) * n < k ^ 2 :=
        lt_of_lt_of_le (Nat.lt_succ_sqrt' _) (Nat.pow_le_pow_left hlow_k 2)
      have hlt_R : (((2 * ℓ - 1) * n : ℕ) : ℝ) < (k : ℝ) ^ 2 := by exact_mod_cast hlt_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)] at hlt_R
      push_cast at hlt_R
      linarith
    · rw [div_le_iff₀ hn_pos]
      push_cast
      have hle_nat : k ^ 2 ≤ 2 * ℓ * n := by simpa [sq] using Nat.le_sqrt.mp hhigh_k
      have hle_R : (k : ℝ) ^ 2 ≤ ((2 * ℓ * n : ℕ) : ℝ) := by exact_mod_cast hle_nat
      push_cast at hle_R
      linarith

/-- For $1 \le \ell \le (n - 1) / 2$, `floorSqrtDiff n ℓ` counts the integers
$1 \le k \le n - 1$ satisfying $\lceil k^2 / n \rceil = 2\ell$. -/
theorem floorSqrtDiff_eq_card_ceil_eq {n ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_le : ℓ ≤ (n - 1) / 2) :
    floorSqrtDiff n ℓ =
      (((Finset.Icc 1 (n - 1)).filter
        (fun k : ℕ ↦ ⌈((k : ℝ) ^ 2) / (n : ℝ)⌉ = 2 * (ℓ : ℤ))).card : ℤ) := by
  rw [filter_ceil_eq_two_mul hℓ hℓ_le, floorSqrtDiff_eq_natSqrt hℓ, Nat.card_Icc]
  have hmono : Nat.sqrt ((2 * ℓ - 1) * n) ≤ Nat.sqrt (2 * ℓ * n) :=
    Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n (by omega))
  omega

/-- Starting index $\ell_\lambda := (n + 1) / 2 + \lambda - \mathrm{Nat.sqrt}(2\lambda n)$ of the
run of $d_n(\lambda) - 1$ consecutive zeros of $d_n$ associated with $\lambda \ge 1$ when
$d_n(\lambda) \ge 2$. -/
def zeroRunStart (n l : ℕ) : ℕ :=
  (n + 1) / 2 + l - Nat.sqrt (2 * l * n)

/-- Unfolded formula for `zeroRunStart`. -/
theorem zeroRunStart_def (n l : ℕ) :
    zeroRunStart n l = (n + 1) / 2 + l - Nat.sqrt (2 * l * n) := by rfl

/-- At $n = 33$ and $\lambda = 1$ ($d_{33}(1) = 3$), the zero run starts at $10$
(covering $\{10, 11\}$). -/
theorem zeroRunStart_33_1 : zeroRunStart 33 1 = 10 := by rw [zeroRunStart_def]; norm_num

/-- At $n = 33$ and $\lambda = 2$ ($d_{33}(2) = 2$), the zero run starts at $8$. -/
theorem zeroRunStart_33_2 : zeroRunStart 33 2 = 8 := by rw [zeroRunStart_def]; norm_num

/-- At $n = 33$ and $\lambda = 3$ ($d_{33}(3) = 2$), the zero run starts at $6$. -/
theorem zeroRunStart_33_3 : zeroRunStart 33 3 = 6 := by rw [zeroRunStart_def]; norm_num

private theorem ceil_sq_div_mono {n a b : ℕ} (hab : a ≤ b) :
    ⌈((a : ℝ) ^ 2) / (n : ℝ)⌉ ≤ ⌈((b : ℝ) ^ 2) / (n : ℝ)⌉ := by
  refine Int.ceil_mono (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n))
  exact pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hab) 2

private theorem nat_sqrt_two_mul_lt (M l : ℕ) :
    Nat.sqrt (2 * l * (2 * M + 1)) < M + 1 + l := by
  refine nat_sqrt_lt ?_
  have hid : ((M + 1 + l : ℕ) : ℤ) ^ 2 - ((2 * l * (2 * M + 1) : ℕ) : ℤ) =
      ((M : ℤ) - (l : ℤ)) ^ 2 + 2 * (M : ℤ) + 1 := by push_cast; ring
  have hZ : ((2 * l * (2 * M + 1) : ℕ) : ℤ) < ((M + 1 + l : ℕ) : ℤ) ^ 2 := by
    linarith [sq_nonneg ((M : ℤ) - (l : ℤ))]
  exact_mod_cast hZ

/-- Explicit block properties of `zeroRunStart`: for odd $n$ and every $l \ge 1$ with
$d_n(l) \ge 2$, the block starting at `zeroRunStart n l` of length $d_n(l) - 1$ lies inside
$[1, (n - 1) / 2]$ and consists entirely of zeros of `floorSqrtDiff n`. -/
theorem zeroRunStart_spec {n l : ℕ} (hn : Odd n) (hl : 1 ≤ l) (h2 : 2 ≤ floorSqrtDiff n l) :
    1 ≤ zeroRunStart n l ∧
      ((zeroRunStart n l : ℤ) + floorSqrtDiff n l - 2 ≤ (((n - 1) / 2 : ℕ) : ℤ)) ∧
      ∀ j : ℕ, (j : ℤ) ≤ floorSqrtDiff n l - 2 →
        floorSqrtDiff n (zeroRunStart n l + j) = 0 := by
  have hl_le : l ≤ (n - 1) / 2 := le_half_of_two_le_floorSqrtDiff hn hl h2
  obtain ⟨M, rfl⟩ := hn
  have hM : (2 * M + 1 - 1) / 2 = M := by omega
  have hM1 : (2 * M + 1 + 1) / 2 = M + 1 := by omega
  rw [hM] at hl_le ⊢
  set n' := 2 * M + 1
  set a := Nat.sqrt ((2 * l - 1) * n') + 1
  set b := Nat.sqrt (2 * l * n')
  have hdiff : floorSqrtDiff n' l = (b : ℤ) - (a : ℤ) + 1 := by
    rw [floorSqrtDiff_eq_natSqrt hl]; dsimp only [a, b]; push_cast; ring
  have hab : a + 1 ≤ b := by omega
  have hb_lt : b < M + 1 + l := nat_sqrt_two_mul_lt M l
  have hl_lt_a : l < a := by
    have hl_sq : l ^ 2 ≤ (2 * l - 1) * n' := by
      simpa [sq] using Nat.mul_le_mul (by omega : l ≤ 2 * l - 1) (by dsimp only [n']; omega)
    have hl_le_sqrt : l ≤ Nat.sqrt ((2 * l - 1) * n') := Nat.le_sqrt.mpr (by simpa [sq] using hl_sq)
    dsimp only [a]; omega
  have hz_eq : zeroRunStart n' l = M + 1 + l - b := by
    rw [zeroRunStart_def, show (n' + 1) / 2 = M + 1 from hM1]
  refine ⟨by omega, by rw [hz_eq, hdiff]; omega, ?_⟩
  intro j hj
  rw [hdiff] at hj
  set m := zeroRunStart n' l + j
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hmM : m ≤ M := by dsimp only [m]; rw [hz_eq]; omega
  set k := b - j
  have hfilter := filter_ceil_eq_two_mul (n := n') hl (by rw [hM]; exact hl_le)
  have hmem_ceil : ∀ x ∈ Finset.Icc a b,
      x ≤ n' - 1 ∧ ⌈((x : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (l : ℤ) := by
    intro x hx
    have hxin : x ∈ (Finset.Icc 1 (n' - 1)).filter
        (fun y : ℕ ↦ ⌈((y : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (l : ℤ)) := hfilter ▸ hx
    exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hxin).1).2, (Finset.mem_filter.mp hxin).2⟩
  have hfk := (hmem_ceil k (Finset.mem_Icc.mpr ⟨by dsimp only [k]; omega,
    by dsimp only [k]; omega⟩)).2
  have hfk1 := (hmem_ceil (k - 1) (Finset.mem_Icc.mpr ⟨by dsimp only [k]; omega,
    by dsimp only [k]; omega⟩)).2
  have hb_le_n1 := (hmem_ceil b (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).1
  have hfnk : ⌈(((n' - k : ℕ) : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (m : ℤ) - 1 := by
    rw [ceil_nat_sub_sq_div (by dsimp only [n']; omega) (by dsimp only [k]; omega), hfk]
    dsimp only [m, k, n']; rw [hz_eq]; omega
  have hfnk1 : ⌈(((n' - (k - 1) : ℕ) : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (m : ℤ) + 1 := by
    rw [ceil_nat_sub_sq_div (by dsimp only [n']; omega) (by dsimp only [k]; omega), hfk1]
    dsimp only [m, k, n']; rw [hz_eq]; omega
  rw [floorSqrtDiff_eq_card_ceil_eq hm1 (by rw [hM]; exact hmM)]
  suffices hempty : ((Finset.Icc 1 (n' - 1)).filter
      (fun x : ℕ ↦ ⌈((x : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (m : ℤ))) = ∅ by
    rw [hempty, Finset.card_empty, Nat.cast_zero]
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [Finset.mem_filter] at hx
  rcases le_or_gt x (n' - k) with hle | hgt
  · have hmono := ceil_sq_div_mono (n := n') hle
    rw [hx.2, hfnk] at hmono; omega
  · have hge : n' - (k - 1) ≤ x := by dsimp only [k] at hgt ⊢; omega
    have hmono := ceil_sq_div_mono (n := n') hge
    rw [hx.2, hfnk1] at hmono; omega

/-- For $l_1 < l_2$ with $d_n(l_1) \ge 2$ and $d_n(l_2) \ge 2$, the zero run associated with $l_2$
lies strictly to the left of the zero run associated with $l_1$. -/
theorem zeroRunStart_strict_anti_order {n l₁ l₂ : ℕ} (hn : Odd n) (hlt : l₁ < l₂)
    (hl₁ : 1 ≤ l₁) (h2₁ : 2 ≤ floorSqrtDiff n l₁) (h2₂ : 2 ≤ floorSqrtDiff n l₂) :
    (zeroRunStart n l₂ : ℤ) + floorSqrtDiff n l₂ - 2 < (zeroRunStart n l₁ : ℤ) := by
  have hl₂ : 1 ≤ l₂ := by omega
  have hl₁_le : l₁ ≤ (n - 1) / 2 := le_half_of_two_le_floorSqrtDiff hn hl₁ h2₁
  have hl₂_le : l₂ ≤ (n - 1) / 2 := le_half_of_two_le_floorSqrtDiff hn hl₂ h2₂
  obtain ⟨M, rfl⟩ := hn
  have hM1 : (2 * M + 1 + 1) / 2 = M + 1 := by omega
  set n' := 2 * M + 1
  set b₁ := Nat.sqrt (2 * l₁ * n')
  set a₂ := Nat.sqrt ((2 * l₂ - 1) * n') + 1
  set b₂ := Nat.sqrt (2 * l₂ * n')
  have hb₁_mem : b₁ ∈ (Finset.Icc 1 (n' - 1)).filter
      (fun x : ℕ ↦ ⌈((x : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (l₁ : ℤ)) := by
    rw [filter_ceil_eq_two_mul hl₁ hl₁_le, Finset.mem_Icc]
    rw [floorSqrtDiff_eq_natSqrt hl₁] at h2₁; omega
  have ha₂_mem : a₂ ∈ (Finset.Icc 1 (n' - 1)).filter
      (fun x : ℕ ↦ ⌈((x : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (l₂ : ℤ)) := by
    rw [filter_ceil_eq_two_mul hl₂ hl₂_le, Finset.mem_Icc]
    rw [floorSqrtDiff_eq_natSqrt hl₂] at h2₂; omega
  have hfb₁ : ⌈((b₁ : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (l₁ : ℤ) := (Finset.mem_filter.mp hb₁_mem).2
  have hfa₂ : ⌈((a₂ : ℝ) ^ 2) / (n' : ℝ)⌉ = 2 * (l₂ : ℤ) := (Finset.mem_filter.mp ha₂_mem).2
  have hb₁_lt_a₂ : b₁ < a₂ := by
    have hle : Nat.sqrt (2 * l₁ * n') ≤ Nat.sqrt ((2 * l₂ - 1) * n') :=
      Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n' (by omega))
    dsimp only [b₁, a₂]; omega
  have ha₂_le_n : a₂ ≤ n' := by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha₂_mem).1).2; omega
  have hmono := ceil_sq_div_mono (n := n') (a := n' - a₂) (b := n' - b₁) (by omega)
  rw [ceil_nat_sub_sq_div (by dsimp only [n']; omega) ha₂_le_n,
    ceil_nat_sub_sq_div (by dsimp only [n']; omega) (by omega), hfa₂, hfb₁] at hmono
  have hb₁_lt : b₁ < M + 1 + l₁ := nat_sqrt_two_mul_lt M l₁
  have hb₂_lt : b₂ < M + 1 + l₂ := nat_sqrt_two_mul_lt M l₂
  have hz₁ : (zeroRunStart n' l₁ : ℤ) = (M : ℤ) + 1 + l₁ - b₁ := by
    rw [zeroRunStart_def, show (n' + 1) / 2 = M + 1 from hM1]; omega
  have hz₂ : (zeroRunStart n' l₂ : ℤ) + floorSqrtDiff n' l₂ - 2 = (M : ℤ) + l₂ - a₂ := by
    rw [zeroRunStart_def, show (n' + 1) / 2 = M + 1 from hM1, floorSqrtDiff_eq_natSqrt hl₂]
    dsimp only [a₂, b₂]; omega
  rw [hz₁, hz₂]; dsimp only [n'] at hmono; omega

/-- Unconditional surplus-zero theorem: for every odd integer $n \ge 1$, there exists a start-index
assignment $\ell : \mathbb{N} \to \mathbb{N}$ sending every $l \ge 1$ with $\delta := d_n(l) \ge 2$
to $\delta - 1$ consecutive integers $\ell_l, \ldots, \ell_l + \delta - 2$ inside
$[1, (n - 1) / 2]$ on which $d_n$ vanishes, and the resulting zero intervals are pairwise
disjoint. -/
theorem exists_disjoint_zero_runs_floorSqrtDiff {n : ℕ} (hn : Odd n) :
    ∃ ℓ : ℕ → ℕ,
      (∀ l : ℕ, 1 ≤ l → 2 ≤ floorSqrtDiff n l →
        1 ≤ ℓ l ∧
        ((ℓ l : ℤ) + floorSqrtDiff n l - 2 ≤ (((n - 1) / 2 : ℕ) : ℤ)) ∧
        ∀ j : ℕ, (j : ℤ) ≤ floorSqrtDiff n l - 2 →
          floorSqrtDiff n (ℓ l + j) = 0) ∧
      Pairwise fun l₁ l₂ ↦
        1 ≤ l₁ → 2 ≤ floorSqrtDiff n l₁ →
        1 ≤ l₂ → 2 ≤ floorSqrtDiff n l₂ →
        Disjoint
          (Finset.Icc (ℓ l₁ : ℤ) ((ℓ l₁ : ℤ) + floorSqrtDiff n l₁ - 2))
          (Finset.Icc (ℓ l₂ : ℤ) ((ℓ l₂ : ℤ) + floorSqrtDiff n l₂ - 2)) := by
  refine ⟨zeroRunStart n, fun l hl h2 ↦ zeroRunStart_spec hn hl h2, ?_⟩
  intro l₁ l₂ hne hl₁ h2₁ hl₂ h2₂
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_Icc] at hx₁ hx₂
  rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
  · have := zeroRunStart_strict_anti_order hn hlt hl₁ h2₁ h2₂; omega
  · exact hne rfl
  · have := zeroRunStart_strict_anti_order hn hgt hl₂ h2₂ h2₁; omega

/-- The pairwise-disjoint union of the consecutive zero runs
`[zeroRunStart n l, zeroRunStart n l + floorSqrtDiff n l - 2]` over all $1 \le l \le (n - 1) / 2$
with $d_n(l) \ge 2$ equals the entire zero set
$\{m \in [1, (n - 1) / 2] \mid d_n(m) = 0\}$. -/
theorem biUnion_zeroRunStart_eq_zero_set {n : ℕ} (hn : Odd n) :
    (((Finset.Icc 1 ((n - 1) / 2)).filter (fun l : ℕ ↦ 2 ≤ floorSqrtDiff n l)).biUnion
      fun l ↦ Finset.Icc (zeroRunStart n l : ℤ) ((zeroRunStart n l : ℤ) + floorSqrtDiff n l - 2)) =
    (((Finset.Icc 1 ((n - 1) / 2)).filter (fun m : ℕ ↦ floorSqrtDiff n m = 0)).image Nat.cast) := by
  classical
  set M := (n - 1) / 2
  set U := Finset.Icc 1 M
  set Z := U.filter (fun m : ℕ ↦ floorSqrtDiff n m = 0)
  set P := U.filter (fun l : ℕ ↦ 2 ≤ floorSqrtDiff n l)
  let B : ℕ → Finset ℤ := fun l ↦
    Finset.Icc (zeroRunStart n l : ℤ) ((zeroRunStart n l : ℤ) + floorSqrtDiff n l - 2)
  have hsub : P.biUnion B ⊆ Z.image Nat.cast := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨l, hlP, hxB⟩
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hlP).1).1
    obtain ⟨hz1, hzM, hzero⟩ := zeroRunStart_spec hn hl1 (Finset.mem_filter.mp hlP).2
    rw [Finset.mem_Icc] at hxB
    set j := (x - (zeroRunStart n l : ℤ)).toNat
    have hj_eq : (j : ℤ) = x - (zeroRunStart n l : ℤ) := Int.toNat_of_nonneg (by omega)
    have hx_nat : ((zeroRunStart n l + j : ℕ) : ℤ) = x := by push_cast; omega
    refine Finset.mem_image.mpr ⟨zeroRunStart n l + j, ?_, hx_nat⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hzero j (by omega)⟩
    have hle : ((zeroRunStart n l + j : ℕ) : ℤ) ≤ (M : ℤ) := by omega
    exact_mod_cast hle
  have hdisj : (P : Set ℕ).PairwiseDisjoint B := by
    intro l₁ hl₁P l₂ hl₂P hne
    rw [Function.onFun, Finset.disjoint_left]; intro x hx₁ hx₂
    rw [Finset.mem_Icc] at hx₁ hx₂
    rcases lt_trichotomy l₁ l₂ with hlt | rfl | hgt
    · have := zeroRunStart_strict_anti_order hn hlt
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hl₁P).1).1
        (Finset.mem_filter.mp hl₁P).2 (Finset.mem_filter.mp hl₂P).2; omega
    · exact hne rfl
    · have := zeroRunStart_strict_anti_order hn hgt
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hl₂P).1).1
        (Finset.mem_filter.mp hl₂P).2 (Finset.mem_filter.mp hl₁P).2; omega
  have hcard_biUnion : ((P.biUnion B).card : ℤ) =
      ∑ m ∈ U, (if 2 ≤ floorSqrtDiff n m then floorSqrtDiff n m - 1 else 0) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hlP ↦ ?_
    have h2 : 2 ≤ floorSqrtDiff n l := (Finset.mem_filter.mp hlP).2
    dsimp only [B]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; ring
  have hcard_Z : (Z.card : ℤ) = ∑ m ∈ U, (if floorSqrtDiff n m = 0 then (1 : ℤ) else 0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpt : ∀ m ∈ U, (floorSqrtDiff n m - 1) +
      (if floorSqrtDiff n m = 0 then (1 : ℤ) else 0) =
      if 2 ≤ floorSqrtDiff n m then floorSqrtDiff n m - 1 else 0 := by
    intro m hm
    have h0 : 0 ≤ floorSqrtDiff n m := by
      rw [floorSqrtDiff_eq_natSqrt (Finset.mem_Icc.mp hm).1]
      have := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right n (by omega : 2 * m - 1 ≤ 2 * m)); omega
    split_ifs <;> omega
  have hsum_id := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_int_floorSqrtDiff_eq hn,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_id
  have hM_eq : ((n : ℤ) - 1) / 2 = (U.card : ℤ) := by
    dsimp only [U, M]; rw [Nat.card_Icc, Nat.add_sub_cancel]; obtain ⟨k, rfl⟩ := hn; omega
  have hcard_eq_Z : (P.biUnion B).card = (Z.image (Nat.cast : ℕ → ℤ)).card := by
    rw [Finset.card_image_of_injective Z Nat.cast_injective]
    have hZ_eq : ((P.biUnion B).card : ℤ) = (Z.card : ℤ) := by linarith
    exact_mod_cast hZ_eq
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq_Z.symm)

/-- Pointwise characterization of the zeros of `floorSqrtDiff n` in $[1, (n - 1) / 2]$: for odd
$n$, an index $m \in [1, (n - 1) / 2]$ satisfies $d_n(m) = 0$ if and only if $m$ belongs to the
zero run `[zeroRunStart n l, zeroRunStart n l + d_n(l) - 2]` of some $l \in [1, (n - 1) / 2]$ with
$d_n(l) \ge 2$. -/
theorem mem_zero_set_iff_exists_zeroRunStart {n m : ℕ} (hn : Odd n) :
    (m ∈ Finset.Icc 1 ((n - 1) / 2) ∧ floorSqrtDiff n m = 0) ↔
      ∃ l ∈ (Finset.Icc 1 ((n - 1) / 2)).filter (fun l : ℕ ↦ 2 ≤ floorSqrtDiff n l),
        ∃ j : ℕ, (j : ℤ) ≤ floorSqrtDiff n l - 2 ∧ m = zeroRunStart n l + j := by
  have hbi := biUnion_zeroRunStart_eq_zero_set hn
  have hmem_iff : ((m : ℤ) ∈ (((Finset.Icc 1 ((n - 1) / 2)).filter
      (fun k : ℕ ↦ floorSqrtDiff n k = 0)).image Nat.cast)) ↔
      (m ∈ Finset.Icc 1 ((n - 1) / 2) ∧ floorSqrtDiff n m = 0) := by
    rw [Finset.mem_image]
    refine ⟨?_, fun h ↦ ⟨m, Finset.mem_filter.mpr h, rfl⟩⟩
    rintro ⟨k, hk, hkm⟩
    obtain rfl : k = m := Nat.cast_injective hkm
    exact Finset.mem_filter.mp hk
  rw [← hmem_iff, ← hbi, Finset.mem_biUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨l, hl, hmIcc⟩
    rw [Finset.mem_Icc] at hmIcc
    have hle : zeroRunStart n l ≤ m := by exact_mod_cast hmIcc.1
    exact ⟨l, hl, m - zeroRunStart n l, by omega, by omega⟩
  · rintro ⟨l, hl, j, hj, rfl⟩
    exact ⟨l, hl, Finset.mem_Icc.mpr ⟨by push_cast; omega, by push_cast; omega⟩⟩

/-! ### Liouville floor-quotient identity -/

private theorem floor_div_nat_eq_card_multiples {k d : ℕ} (hd : 1 ≤ d) :
    ⌊(k : ℝ) / (d : ℝ)⌋ = (((Finset.Icc 1 k).filter (fun m : ℕ ↦ d ∣ m)).card : ℤ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hfloor : ⌊(k : ℝ) / (d : ℝ)⌋ = ((k / d : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨by rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self k d, ?_⟩
    rw [div_lt_iff₀ hd_pos]
    have hlt : k < (k / d + 1) * d := by
      linarith [Nat.mod_lt k (by omega : 0 < d), Nat.div_add_mod k d]
    have hltR : (k : ℝ) < (((k / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at hltR; exact hltR
  rw [hfloor]; congr 1
  have himg : ((Finset.Icc 1 k).filter (fun m : ℕ ↦ d ∣ m)) =
      (Finset.Icc 1 (k / d)).image (d * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmk⟩, q, rfl⟩
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; omega)
      exact ⟨q, ⟨hq1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hqk⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hq1, le_trans (Nat.mul_le_mul_left d hqk) (Nat.mul_div_le k d)⟩,
        dvd_mul_right d q⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)),
    Nat.card_Icc, Nat.add_sub_cancel]

/-- For every natural number $k$, the integer floor of $\sqrt{k}$ satisfies the Liouville
floor-quotient identity $\lfloor\sqrt{k}\rfloor = \sum_{d=1}^k \lambda(d) \lfloor k / d \rfloor$. -/
theorem floor_sqrt_eq_sum_liouville_mul_floor_div (k : ℕ) :
    ⌊√(k : ℝ)⌋ =
      ∑ d ∈ Finset.Icc 1 k, ArithmeticFunction.liouville d * ⌊(k : ℝ) / (d : ℝ)⌋ := by
  have h1 : ∀ d ∈ Finset.Icc 1 k,
      ArithmeticFunction.liouville d * ⌊(k : ℝ) / (d : ℝ)⌋ =
        ∑ m ∈ Finset.Icc 1 k, if d ∣ m then ArithmeticFunction.liouville d else 0 := fun d hd ↦ by
    rw [floor_div_nat_eq_card_multiples (Finset.mem_Icc.mp hd).1, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ m ∈ Finset.Icc 1 k,
      (∑ d ∈ Finset.Icc 1 k, if d ∣ m then ArithmeticFunction.liouville d else 0) =
        if IsSquare m then 1 else 0 := fun m hm ↦ by
    rw [Finset.mem_Icc] at hm
    have hdiv : ((Finset.Icc 1 k).filter (fun d : ℕ ↦ d ∣ m)) = m.divisors := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨fun ⟨_, hdm⟩ ↦ ⟨hdm, by omega⟩, fun ⟨hdm, _⟩ ↦
        ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), le_trans (Nat.le_of_dvd (by omega) hdm) hm.2⟩,
          hdm⟩⟩
    rw [← Finset.sum_filter, hdiv, ArithmeticFunction.sum_divisors_liouville,
      ArithmeticFunction.isSquareIndicator_apply_of_ne_zero (by omega)]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    floor_sqrt_nat_eq_natSqrt]; congr 1
  have himg : ((Finset.Icc 1 k).filter IsSquare) =
      (Finset.Icc 1 (Nat.sqrt k)).image (fun r : ℕ ↦ r ^ 2) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmk⟩, r, rfl⟩
      have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; omega)
      exact ⟨r, ⟨hr1, Nat.le_sqrt.mpr hmk⟩, sq r⟩
    · rintro ⟨r, ⟨hr1, hrk⟩, rfl⟩
      exact ⟨⟨Nat.one_le_pow 2 r hr1, by simpa [sq] using Nat.le_sqrt.mp hrk⟩, ⟨r, sq r⟩⟩
  rw [himg, Finset.card_image_of_injective _ fun _ _ h ↦ (Nat.pow_left_inj (by decide)).mp h,
    Nat.card_Icc, Nat.add_sub_cancel]

end Papers.arxiv_2510_26291

end
