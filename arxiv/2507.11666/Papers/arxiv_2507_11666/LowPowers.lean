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
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formulas for Quadratic and Cubic Floor-Power Sums

This module formalizes Sections 2.2 and 2.3 of Steven Brown, *"On a family of sums of powers of the
floor function and their links with generalized Dedekind sums"* (`arXiv:2507.11666v1`), proved in
standard Lean axioms.

Starting from the gcd decomposition and coprime binomial symmetry established in
`Papers.arxiv_2507_11666.Basic`, we express the quadratic and cubic floor-power sums
$\mathbf{S}_2(n, m)$ and $\mathbf{S}_3(n, m)$ in terms of the single-parameter modular remainder
sum $\mathbf{W}_b(a) = \sum_{k=1}^{b-1} k (a k \bmod b)$, where $d = \gcd(n, m)$, $b = n / d$, and
$a = m / d$. Both cleared-denominator integer identities in $\mathbb{Z}$ and exact rational-real
closed forms in $\mathbb{R}$ are provided.

## Main declarations

- `Papers.arxiv_2507_11666.floorPowerSum_two_mul_rel_coprime`,
  `Papers.arxiv_2507_11666.floorPowerSum_two_gcd_rel_coprime`: reduction of $\mathbf{S}_2(n, m)$
  to $\mathbf{S}_2(b, a)$.
- `Papers.arxiv_2507_11666.floor_div_eq_sub_fract`,
  `Papers.arxiv_2507_11666.sum_fract_sq_coprime`: decomposition of $\lfloor k a / b \rfloor$ into
  ratio minus fractional part, and evaluation of $\sum_{k=1}^{b-1} \{k a / b\}^2$ via coprime
  residue permutation.
- `Papers.arxiv_2507_11666.floorPowerSum_two_coprime_mul`,
  `Papers.arxiv_2507_11666.floorPowerSum_two_coprime`,
  `Papers.arxiv_2507_11666.floorPowerSum_two_mul_eq_wSum`,
  `Papers.arxiv_2507_11666.floorPowerSum_two_eq_wSum`: expressions for $\mathbf{S}_2(b, a)$ and
  $\mathbf{S}_2(n, m)$ in terms of $\mathbf{W}_b(a)$.
- `Papers.arxiv_2507_11666.floorPowerSum_three_coprime_linear_rel`: cubic coprime binomial
  relation linking $\mathbf{S}_3(b, a)$ to $\mathbf{S}_0(b, a)$, $\mathbf{S}_1(b, a)$, and
  $\mathbf{S}_2(b, a)$.
- `Papers.arxiv_2507_11666.floorPowerSum_three_coprime_mul`,
  `Papers.arxiv_2507_11666.floorPowerSum_three_coprime`,
  `Papers.arxiv_2507_11666.floorPowerSum_three_mul_eq_wSum`,
  `Papers.arxiv_2507_11666.floorPowerSum_three_eq_wSum`: expressions for $\mathbf{S}_3(b, a)$ and
  $\mathbf{S}_3(n, m)$ in terms of $\mathbf{W}_b(a)$.

## Source correspondence

- `submissionArxiv20250715.tex`:
  - Section 2.2 (`eq:rel_S2np_S2ba`, `eq:fond`, `eq:rel_S2ba_Wba`, `eq:rel_S2nm_Wba`,
    lines 222–275): `floorPowerSum_two_mul_decomp_expand`,
    `floorPowerSum_two_mul_rel_coprime_mul`, `floorPowerSum_two_mul_rel_coprime`,
    `floorPowerSum_two_gcd_rel_coprime`, `floor_div_eq_sub_fract`, `sum_fract_sq_coprime`,
    `floorPowerSum_two_coprime_eq_faulhaber_sub_wSum`, `floorPowerSum_two_coprime_mul`,
    `floorPowerSum_two_coprime`, `floorPowerSum_two_mul_eq_wSum_mul`,
    `floorPowerSum_two_mul_eq_wSum`, `floorPowerSum_two_eq_wSum`.
  - Section 2.3 (`eq:rel_S3ba_Wba`, `eq:rel_S3nm_Wba`, lines 276–307):
    `floorPowerSum_three_coprime_linear_rel`, `floorPowerSum_three_coprime_mul`,
    `floorPowerSum_three_coprime`, `floorPowerSum_three_mul_decomp_expand`,
    `floorPowerSum_three_mul_eq_wSum_mul`, `floorPowerSum_three_mul_eq_wSum`,
    `floorPowerSum_three_eq_wSum`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_11666

private lemma of_mul_coprime {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m)
    (h : ∀ {d a b : ℕ}, 0 < d → 0 < a → 0 < b → Nat.Coprime a b →
      P (d * b) (d * a) d b a) :
    P n m (n.gcd m) (n / n.gcd m) (m / n.gcd m) := by
  set d := n.gcd m; set b := n / d; set a := m / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left m hn
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) hd
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) hd
  have hab : Nat.Coprime a b := (Nat.coprime_div_gcd_div_gcd hd).symm
  have hn_eq : d * b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)
  have hm_eq : d * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)
  simpa only [hn_eq, hm_eq] using h hd ha hb hab

/-! ### Quadratic floor-power sums $\mathbf{S}_2(n, m)$ -/

/-- Explicit degree-two expansion of the factored floor-power decomposition for $d, b > 0$ and any
$a \in \mathbb{N}$:
$\mathbf{S}_2(d b, d a) = a^2 \mathbf{F}_2(d - 1) + \mathbf{F}_0(d - 1)\mathbf{S}_2(b, a)
+ 2 a \mathbf{F}_1(d - 1)\mathbf{S}_1(b, a) + a^2 \mathbf{F}_2(d - 1)\mathbf{S}_0(b, a)$. -/
theorem floorPowerSum_two_mul_decomp_expand {d b : ℕ} (hd : 0 < d) (hb : 0 < b) (a : ℕ) :
    floorPowerSum 2 (d * b) (d * a) =
      (a : ℤ) ^ 2 * faulhaberSum 2 (d - 1) +
        faulhaberSum 0 (d - 1) * floorPowerSum 2 b a +
        2 * (a : ℤ) * faulhaberSum 1 (d - 1) * floorPowerSum 1 b a +
        (a : ℤ) ^ 2 * faulhaberSum 2 (d - 1) * floorPowerSum 0 b a := by
  have hdecomp := floorPowerSum_mul_decomp (a := a) hd hb (by decide : 0 < 2)
  rw [← Nat.range_succ_eq_Icc_zero] at hdecomp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hdecomp
  norm_num [Nat.choose] at hdecomp
  linarith

/-- Cleared-denominator integer reduction of $\mathbf{S}_2(d b, d a)$ to $\mathbf{S}_2(b, a)$ for
positive integers $d, a, b$ with $\gcd(a, b) = 1$. -/
theorem floorPowerSum_two_mul_rel_coprime_mul {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    6 * floorPowerSum 2 (d * b) (d * a) =
      ((d : ℤ) - 1) * ((d * a : ℕ) : ℤ) *
        ((2 * (d : ℤ) - 1) * (a : ℤ) * (b : ℤ) + 3 * ((a : ℤ) - 1) * ((b : ℤ) - 1)) +
      6 * (d : ℤ) * floorPowerSum 2 b a := by
  have hexp := floorPowerSum_two_mul_decomp_expand hd hb a
  have hstep : 6 * floorPowerSum 2 (d * b) (d * a) =
      (a : ℤ) ^ 2 * (6 * faulhaberSum 2 (d - 1)) +
      6 * faulhaberSum 0 (d - 1) * floorPowerSum 2 b a +
      3 * (a : ℤ) * (2 * faulhaberSum 1 (d - 1)) * (2 * floorPowerSum 1 b a) +
      (a : ℤ) ^ 2 * (6 * faulhaberSum 2 (d - 1)) * floorPowerSum 0 b a := by
    linarith
  rw [hstep, faulhaberSum_zero_pred hd, faulhaberSum_one_pred_mul hd,
    faulhaberSum_two_pred_mul hd, floorPowerSum_zero_eq hb a,
    floorPowerSum_one_coprime_mul ha hb hab]
  push_cast
  ring

/-- Factored real reduction of $\mathbf{S}_2(d b, d a)$ to $\mathbf{S}_2(b, a)$ for positive
integers $d, a, b$ with $\gcd(a, b) = 1$. -/
theorem floorPowerSum_two_mul_rel_coprime {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 2 (d * b) (d * a) : ℝ) =
      (((d : ℝ) - 1) * ((d * a : ℕ) : ℝ) / 6) *
        ((2 * (d : ℝ) - 1) * (a : ℝ) * (b : ℝ) + 3 * ((a : ℝ) - 1) * ((b : ℝ) - 1)) +
      (d : ℝ) * (floorPowerSum 2 b a : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_two_mul_rel_coprime_mul hd ha hb hab)
  push_cast at h ⊢
  linarith

/-- Greatest-common-divisor reduction of $\mathbf{S}_2(n, m)$ to $\mathbf{S}_2(n / d, m / d)$ for
positive integers $n$ and $m$, where $d = \gcd(n, m)$. -/
theorem floorPowerSum_two_gcd_rel_coprime {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let d := n.gcd m
    let b := n / d
    let a := m / d
    (floorPowerSum 2 n m : ℝ) =
      (((d : ℝ) - 1) * (m : ℝ) / 6) *
        ((2 * (d : ℝ) - 1) * (a : ℝ) * (b : ℝ) + 3 * ((a : ℝ) - 1) * ((b : ℝ) - 1)) +
      (d : ℝ) * (floorPowerSum 2 b a : ℝ) :=
  of_mul_coprime (P := fun n' m' d b a ↦
    (floorPowerSum 2 n' m' : ℝ) =
      (((d : ℝ) - 1) * (m' : ℝ) / 6) *
        ((2 * (d : ℝ) - 1) * (a : ℝ) * (b : ℝ) + 3 * ((a : ℝ) - 1) * ((b : ℝ) - 1)) +
      (d : ℝ) * (floorPowerSum 2 b a : ℝ))
    hn hm fun hd ha hb hab ↦ floorPowerSum_two_mul_rel_coprime hd ha hb hab

/-- Decomposition of the integer part $\lfloor k a / b \rfloor$ into the real quotient $k a / b$
minus its fractional part $\{k a / b\}$ for any $k, a, b \in \mathbb{N}$. -/
theorem floor_div_eq_sub_fract (k a b : ℕ) :
    (⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋ : ℝ) =
      ((k : ℝ) * (a : ℝ)) / (b : ℝ) - Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) := by
  linarith [Int.floor_add_fract (((k : ℝ) * (a : ℝ)) / (b : ℝ))]

/-! ### Coprime fractional-part permutation and formula for $\mathbf{S}_2(b, a)$ -/

private lemma fract_coprime_Ico {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hk : k ∈ Finset.Ico 1 b) :
    Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) = (((k * a) % b : ℕ) : ℝ) / (b : ℝ) := by
  rcases Finset.mem_Ico.mp hk with ⟨hk1, _⟩
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hndvdN : ¬ b ∣ k * a := fun hdvd ↦
    absurd (Nat.le_of_dvd hk1 (hab.symm.dvd_of_dvd_mul_right hdvd)) (by omega)
  have hndvdZ : ¬ (b : ℤ) ∣ ((k * a : ℕ) : ℤ) := by
    rwa [Int.natCast_dvd_natCast]
  have hnotInt : ((k : ℝ) * (a : ℝ)) / (b : ℝ) ∉ Set.range Int.cast := by
    rintro ⟨z, hz⟩
    have hposR : (0 : ℝ) < ((k : ℝ) * (a : ℝ)) / (b : ℝ) :=
      div_pos (mul_pos (Nat.cast_pos.mpr hk1) (Nat.cast_pos.mpr ha)) (Nat.cast_pos.mpr hb)
    have hz_pos : 0 < z := Int.cast_pos.mp (hz.symm ▸ hposR)
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hz_pos.le
    have h := congrArg (· * (b : ℝ)) hz
    rw [div_mul_cancel₀ _ hbR] at h
    have hmulN : m * b = k * a := by exact_mod_cast h
    exact hndvdN ⟨m, by linarith⟩
  have hfr_ne : Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ≠ 0 := fun h0 ↦
    hnotInt ⟨⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋,
      by linarith [Int.floor_add_fract (((k : ℝ) * (a : ℝ)) / (b : ℝ))]⟩
  have hsaw1 := Real.periodicBernoulli_one (((k : ℝ) * (a : ℝ)) / (b : ℝ))
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hfr_ne] at hsaw1
  have hsaw2 := periodicBernoulli_one_div_of_not_dvd hb hndvdZ
  rw [← Int.natCast_emod, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul] at hsaw2
  linarith

private lemma sum_mod_coprime_Ico {M : Type*} [AddCommMonoid M] {a b : ℕ}
    (hab : Nat.Coprime a b) (g : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 b, g ((k * a) % b) = ∑ j ∈ Finset.Ico 1 b, g j := by
  let s := Finset.Ico 1 b
  let f : ℕ → ℕ := fun k ↦ (k * a) % b
  have hmaps : ∀ k ∈ s, f k ∈ s := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
    have hb : 0 < b := by omega
    refine Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hmod0 ↦ ?_, Nat.mod_lt (k * a) hb⟩
    have hbk : b ∣ k := hab.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero hmod0)
    exact absurd (Nat.le_of_dvd hk1 hbk) (by omega)
  have hinj : Set.InjOn f s := by
    intro k₁ hk₁ k₂ hk₂ heq
    rcases Finset.mem_Ico.mp hk₁ with ⟨_, hk₁b⟩
    rcases Finset.mem_Ico.mp hk₂ with ⟨_, hk₂b⟩
    have hmod : (k₁ * a) ≡ (k₂ * a) [MOD b] := heq
    have hk : k₁ ≡ k₂ [MOD b] := hmod.cancel_right_of_coprime hab.symm
    change k₁ % b = k₂ % b at hk
    rwa [Nat.mod_eq_of_lt hk₁b, Nat.mod_eq_of_lt hk₂b] at hk
  have himg : s.image f = s :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps)
      (by rw [Finset.card_image_of_injOn hinj])
  calc
    ∑ k ∈ s, g (f k) = ∑ j ∈ s.image f, g j := (Finset.sum_image hinj).symm
    _ = ∑ j ∈ s, g j := by rw [himg]

private lemma sum_Ico_sq_eq_faulhaberSum {b : ℕ} (hb : 0 < b) :
    ∑ k ∈ Finset.Ico 1 b, (k : ℝ) ^ 2 = (faulhaberSum 2 (b - 1) : ℝ) := by
  have hfaul : faulhaberSum 2 (b - 1) = ∑ k ∈ Finset.Ico 1 b, (k : ℤ) ^ 2 := by
    rw [faulhaberSum_eq_sum_range, Nat.sub_add_cancel hb, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hb]
    simp
  rw [hfaul]
  push_cast
  rfl

private lemma wSum_nat_eq (a b : ℕ) :
    wSum b a = ∑ k ∈ Finset.Ico 1 b, (k : ℤ) * (((k * a) % b : ℕ) : ℤ) := by
  rw [wSum_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.mul_comm, Int.natCast_emod, Int.natCast_mul]

private lemma sum_Ico_mul_mod_eq_wSum (a b : ℕ) :
    ∑ k ∈ Finset.Ico 1 b, (k : ℝ) * (((k * a) % b : ℕ) : ℝ) = (wSum b a : ℝ) := by
  rw [wSum_nat_eq]
  push_cast
  rfl

/-- For positive coprime integers $a$ and $b$, the sum of squared fractional parts
$\sum_{k=1}^{b-1} \{k a / b\}^2$ equals $\mathbf{F}_2(b - 1) / b^2$ because $k a \bmod b$
permutes $\{1, \dots, b - 1\}$. -/
theorem sum_fract_sq_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ∑ k ∈ Finset.Ico 1 b, Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ 2 =
      (faulhaberSum 2 (b - 1) : ℝ) / (b : ℝ) ^ 2 := by
  have hterm : ∀ k ∈ Finset.Ico 1 b,
      Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ 2 =
        (((k * a) % b : ℕ) : ℝ) ^ 2 * ((b : ℝ) ^ 2)⁻¹ := by
    intro k hk
    rw [fract_coprime_Ico ha hb hab hk, div_pow, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    sum_mod_coprime_Ico hab (fun j : ℕ ↦ (j : ℝ) ^ 2), sum_Ico_sq_eq_faulhaberSum hb,
    div_eq_mul_inv]

/-- Expression of $\mathbf{S}_2(b, a)$ in terms of the quadratic Faulhaber sum
$\mathbf{F}_2(b - 1)$ and the modular remainder sum $\mathbf{W}_b(a)$ for positive coprime integers
$a$ and $b$. -/
theorem floorPowerSum_two_coprime_eq_faulhaber_sub_wSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 2 b a : ℝ) =
      ((1 + (a : ℝ) ^ 2) / (b : ℝ) ^ 2) * (faulhaberSum 2 (b - 1) : ℝ) -
        2 * ((a : ℝ) / (b : ℝ) ^ 2) * (wSum b a : ℝ) := by
  rw [floorPowerSum_def]
  push_cast
  have hsq : ∀ k ∈ Finset.Ico 1 b,
      (⌊((k : ℝ) * (a : ℝ)) / (b : ℝ)⌋ : ℝ) ^ 2 =
        (((a : ℝ) ^ 2 / (b : ℝ) ^ 2) * (k : ℝ) ^ 2 +
          Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ 2) -
        (2 * (a : ℝ) / (b : ℝ) ^ 2) * ((k : ℝ) * (((k * a) % b : ℕ) : ℝ)) := by
    intro k hk
    rw [floor_div_eq_sub_fract k a b]
    have hfr := fract_coprime_Ico ha hb hab hk
    calc
      (((k : ℝ) * (a : ℝ)) / (b : ℝ) - Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ))) ^ 2
        = (((a : ℝ) ^ 2 / (b : ℝ) ^ 2) * (k : ℝ) ^ 2 +
            Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ 2) -
          2 * (((k : ℝ) * (a : ℝ)) / (b : ℝ)) *
            Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) := by ring
      _ = (((a : ℝ) ^ 2 / (b : ℝ) ^ 2) * (k : ℝ) ^ 2 +
            Int.fract (((k : ℝ) * (a : ℝ)) / (b : ℝ)) ^ 2) -
          (2 * (a : ℝ) / (b : ℝ) ^ 2) * ((k : ℝ) * (((k * a) % b : ℕ) : ℝ)) := by
        rw [hfr]; ring
  rw [Finset.sum_congr rfl hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_Ico_sq_eq_faulhaberSum hb,
    sum_fract_sq_coprime ha hb hab, sum_Ico_mul_mod_eq_wSum a b]
  ring

/-- Real closed form expressing $\mathbf{S}_2(b, a)$ in terms of $\mathbf{W}_b(a)$ for positive
coprime integers $a$ and $b$. -/
theorem floorPowerSum_two_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 2 b a : ℝ) =
      (1 + (a : ℝ) ^ 2) * ((b : ℝ) - 1) * (2 * (b : ℝ) - 1) / (6 * (b : ℝ)) -
        2 * ((a : ℝ) / (b : ℝ) ^ 2) * (wSum b a : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [floorPowerSum_two_coprime_eq_faulhaber_sub_wSum ha hb hab, faulhaberSum_two_pred hb]
  field_simp [hbR]

/-- Cleared-denominator integer identity expressing $6 b^2 \mathbf{S}_2(b, a)$ in terms of
$\mathbf{W}_b(a)$ for positive coprime integers $a$ and $b$. -/
theorem floorPowerSum_two_coprime_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    6 * (b : ℤ) ^ 2 * floorPowerSum 2 b a =
      (b : ℤ) * (1 + (a : ℤ) ^ 2) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) -
        12 * (a : ℤ) * wSum b a := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hreal := floorPowerSum_two_coprime ha hb hab
  have hmulR : (6 : ℝ) * (b : ℝ) ^ 2 * (floorPowerSum 2 b a : ℝ) =
      (b : ℝ) * (1 + (a : ℝ) ^ 2) * ((b : ℝ) - 1) * (2 * (b : ℝ) - 1) -
        12 * (a : ℝ) * (wSum b a : ℝ) := by
    rw [hreal]
    field_simp [hbR]
    ring
  exact_mod_cast hmulR

/-- Cleared-denominator integer formula for $6 b^2 \mathbf{S}_2(d b, d a)$ in terms of
$\mathbf{W}_b(a)$ for positive integers $d, a, b$ with $\gcd(a, b) = 1$. -/
theorem floorPowerSum_two_mul_eq_wSum_mul {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    6 * (b : ℤ) ^ 2 * floorPowerSum 2 (d * b) (d * a) =
      (d : ℤ) * (b : ℤ) *
        (((b : ℤ) - 1) * (2 * (b : ℤ) - 1) +
          (a : ℤ) ^ 2 * (((d * b : ℕ) : ℤ) - 1) * (2 * ((d * b : ℕ) : ℤ) - 1)) -
      3 * (b : ℤ) ^ 2 * ((d * a : ℕ) : ℤ) * ((d : ℤ) - 1) * ((b : ℤ) - 1) -
      12 * ((d * a : ℕ) : ℤ) * wSum b a := by
  have hrel := floorPowerSum_two_mul_rel_coprime_mul hd ha hb hab
  have hcop := floorPowerSum_two_coprime_mul ha hb hab
  calc
    6 * (b : ℤ) ^ 2 * floorPowerSum 2 (d * b) (d * a)
      = (b : ℤ) ^ 2 * (6 * floorPowerSum 2 (d * b) (d * a)) := by ring
    _ = (b : ℤ) ^ 2 * (((d : ℤ) - 1) * ((d * a : ℕ) : ℤ) *
          ((2 * (d : ℤ) - 1) * (a : ℤ) * (b : ℤ) + 3 * ((a : ℤ) - 1) * ((b : ℤ) - 1)) +
          6 * (d : ℤ) * floorPowerSum 2 b a) := by rw [hrel]
    _ = (b : ℤ) ^ 2 * (((d : ℤ) - 1) * ((d * a : ℕ) : ℤ) *
          ((2 * (d : ℤ) - 1) * (a : ℤ) * (b : ℤ) + 3 * ((a : ℤ) - 1) * ((b : ℤ) - 1))) +
        (d : ℤ) * (6 * (b : ℤ) ^ 2 * floorPowerSum 2 b a) := by ring
    _ = (b : ℤ) ^ 2 * (((d : ℤ) - 1) * ((d * a : ℕ) : ℤ) *
          ((2 * (d : ℤ) - 1) * (a : ℤ) * (b : ℤ) + 3 * ((a : ℤ) - 1) * ((b : ℤ) - 1))) +
        (d : ℤ) * ((b : ℤ) * (1 + (a : ℤ) ^ 2) * ((b : ℤ) - 1) * (2 * (b : ℤ) - 1) -
          12 * (a : ℤ) * wSum b a) := by rw [hcop]
    _ = (d : ℤ) * (b : ℤ) *
          (((b : ℤ) - 1) * (2 * (b : ℤ) - 1) +
            (a : ℤ) ^ 2 * (((d * b : ℕ) : ℤ) - 1) * (2 * ((d * b : ℕ) : ℤ) - 1)) -
        3 * (b : ℤ) ^ 2 * ((d * a : ℕ) : ℤ) * ((d : ℤ) - 1) * ((b : ℤ) - 1) -
        12 * ((d * a : ℕ) : ℤ) * wSum b a := by
      push_cast; ring

/-- Factored real formula for $\mathbf{S}_2(d b, d a)$ in terms of $\mathbf{W}_b(a)$ for positive
integers $d, a, b$ with $\gcd(a, b) = 1$. -/
theorem floorPowerSum_two_mul_eq_wSum {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 2 (d * b) (d * a) : ℝ) =
      ((d : ℝ) / (6 * (b : ℝ))) *
        (((b : ℝ) - 1) * (2 * (b : ℝ) - 1) +
          (a : ℝ) ^ 2 * (((d * b : ℕ) : ℝ) - 1) * (2 * ((d * b : ℕ) : ℝ) - 1)) -
      (((d * a : ℕ) : ℝ) / 2) * ((d : ℝ) - 1) * ((b : ℝ) - 1) -
      2 * (((d * a : ℕ) : ℝ) / (b : ℝ) ^ 2) * (wSum b a : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_two_mul_eq_wSum_mul hd ha hb hab)
  push_cast at h ⊢
  field_simp [hbR]
  linarith

/-- General real formula for $\mathbf{S}_2(n, m)$ for positive integers $n$ and $m$ in terms of
$\mathbf{W}_b(a)$, where $d = \gcd(n, m)$, $b = n / d$, and $a = m / d$. -/
theorem floorPowerSum_two_eq_wSum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let d := n.gcd m
    let b := n / d
    let a := m / d
    (floorPowerSum 2 n m : ℝ) =
      ((d : ℝ) / (6 * (b : ℝ))) *
        (((b : ℝ) - 1) * (2 * (b : ℝ) - 1) +
          (a : ℝ) ^ 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1)) -
      ((m : ℝ) / 2) * ((d : ℝ) - 1) * ((b : ℝ) - 1) -
      2 * ((m : ℝ) / (b : ℝ) ^ 2) * (wSum b a : ℝ) :=
  of_mul_coprime (P := fun n' m' d b a ↦
    (floorPowerSum 2 n' m' : ℝ) =
      ((d : ℝ) / (6 * (b : ℝ))) *
        (((b : ℝ) - 1) * (2 * (b : ℝ) - 1) +
          (a : ℝ) ^ 2 * ((n' : ℝ) - 1) * (2 * (n' : ℝ) - 1)) -
      ((m' : ℝ) / 2) * ((d : ℝ) - 1) * ((b : ℝ) - 1) -
      2 * ((m' : ℝ) / (b : ℝ) ^ 2) * (wSum b a : ℝ))
    hn hm fun hd ha hb hab ↦ floorPowerSum_two_mul_eq_wSum hd ha hb hab

/-! ### Cubic floor-power sums $\mathbf{S}_3(n, m)$ -/

/-- Cubic specialization of the coprime binomial relation for positive coprime integers $a$ and
$b$:
$2 \mathbf{S}_3(b, a) - (a - 1)^3 \mathbf{S}_0(b, a) + 3 (a - 1)^2 \mathbf{S}_1(b, a)
- 3 (a - 1) \mathbf{S}_2(b, a) = 0$. -/
theorem floorPowerSum_three_coprime_linear_rel {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    2 * floorPowerSum 3 b a - ((a : ℤ) - 1) ^ 3 * floorPowerSum 0 b a +
      3 * ((a : ℤ) - 1) ^ 2 * floorPowerSum 1 b a -
      3 * ((a : ℤ) - 1) * floorPowerSum 2 b a = 0 := by
  have hrel := floorPowerSum_coprime_binomial_rel ha hb hab 3
  rw [← Nat.range_succ_eq_Icc_zero] at hrel
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hrel
  norm_num [Nat.choose] at hrel
  linarith

/-- Cleared-denominator integer identity expressing $4 b^2 \mathbf{S}_3(b, a)$ in terms of
$\mathbf{W}_b(a)$ for positive coprime integers $a$ and $b$. -/
theorem floorPowerSum_three_coprime_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    4 * (b : ℤ) ^ 2 * floorPowerSum 3 b a =
      (b : ℤ) * ((b : ℤ) - 1) * ((a : ℤ) - 1) *
        (((b : ℤ) - 1) * (1 + (a : ℤ) ^ 2) + 2 * (a : ℤ) * (b : ℤ)) -
      12 * (a : ℤ) * ((a : ℤ) - 1) * wSum b a := by
  have hlin := floorPowerSum_three_coprime_linear_rel ha hb hab
  have h2 : 2 * floorPowerSum 3 b a =
      ((a : ℤ) - 1) ^ 3 * floorPowerSum 0 b a -
      3 * ((a : ℤ) - 1) ^ 2 * floorPowerSum 1 b a +
      3 * ((a : ℤ) - 1) * floorPowerSum 2 b a := by linarith
  calc
    4 * (b : ℤ) ^ 2 * floorPowerSum 3 b a
      = 2 * (b : ℤ) ^ 2 * (2 * floorPowerSum 3 b a) := by ring
    _ = 2 * (b : ℤ) ^ 2 * (((a : ℤ) - 1) ^ 3 * floorPowerSum 0 b a -
          3 * ((a : ℤ) - 1) ^ 2 * floorPowerSum 1 b a +
          3 * ((a : ℤ) - 1) * floorPowerSum 2 b a) := by rw [h2]
    _ = 2 * (b : ℤ) ^ 2 * ((a : ℤ) - 1) ^ 3 * floorPowerSum 0 b a -
        3 * (b : ℤ) ^ 2 * ((a : ℤ) - 1) ^ 2 * (2 * floorPowerSum 1 b a) +
        ((a : ℤ) - 1) * (6 * (b : ℤ) ^ 2 * floorPowerSum 2 b a) := by ring
    _ = (b : ℤ) * ((b : ℤ) - 1) * ((a : ℤ) - 1) *
          (((b : ℤ) - 1) * (1 + (a : ℤ) ^ 2) + 2 * (a : ℤ) * (b : ℤ)) -
        12 * (a : ℤ) * ((a : ℤ) - 1) * wSum b a := by
      rw [floorPowerSum_zero_eq hb a, floorPowerSum_one_coprime_mul ha hb hab,
        floorPowerSum_two_coprime_mul ha hb hab]
      ring

/-- Real closed form expressing $\mathbf{S}_3(b, a)$ in terms of $\mathbf{W}_b(a)$ for positive
coprime integers $a$ and $b$. -/
theorem floorPowerSum_three_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 3 b a : ℝ) =
      (1 / (4 * (b : ℝ))) * ((b : ℝ) - 1) * ((a : ℝ) - 1) *
        (((b : ℝ) - 1) * (1 + (a : ℝ) ^ 2) + 2 * (a : ℝ) * (b : ℝ)) -
      (3 / (b : ℝ) ^ 2) * (a : ℝ) * ((a : ℝ) - 1) * (wSum b a : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_three_coprime_mul ha hb hab)
  push_cast at h ⊢
  field_simp [hbR]
  linarith

/-- Explicit degree-three expansion of the factored floor-power decomposition for $d, b > 0$ and
any $a \in \mathbb{N}$:
$\mathbf{S}_3(d b, d a) = a^3 \mathbf{F}_3(d - 1) + \mathbf{F}_0(d - 1)\mathbf{S}_3(b, a)
+ 3 a \mathbf{F}_1(d - 1)\mathbf{S}_2(b, a) + 3 a^2 \mathbf{F}_2(d - 1)\mathbf{S}_1(b, a)
+ a^3 \mathbf{F}_3(d - 1)\mathbf{S}_0(b, a)$. -/
theorem floorPowerSum_three_mul_decomp_expand {d b : ℕ} (hd : 0 < d) (hb : 0 < b) (a : ℕ) :
    floorPowerSum 3 (d * b) (d * a) =
      (a : ℤ) ^ 3 * faulhaberSum 3 (d - 1) +
        faulhaberSum 0 (d - 1) * floorPowerSum 3 b a +
        3 * (a : ℤ) * faulhaberSum 1 (d - 1) * floorPowerSum 2 b a +
        3 * (a : ℤ) ^ 2 * faulhaberSum 2 (d - 1) * floorPowerSum 1 b a +
        (a : ℤ) ^ 3 * faulhaberSum 3 (d - 1) * floorPowerSum 0 b a := by
  have hdecomp := floorPowerSum_mul_decomp (a := a) hd hb (by decide : 0 < 3)
  rw [← Nat.range_succ_eq_Icc_zero] at hdecomp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hdecomp
  norm_num [Nat.choose] at hdecomp
  linarith

/-- Cleared-denominator integer formula for $4 b^2 \mathbf{S}_3(d b, d a)$ in terms of
$\mathbf{W}_b(a)$ for positive integers $d, a, b$ with $\gcd(a, b) = 1$. -/
theorem floorPowerSum_three_mul_eq_wSum_mul {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    4 * (b : ℤ) ^ 2 * floorPowerSum 3 (d * b) (d * a) =
      (b : ℤ) ^ 2 * ((d : ℤ) - 1) * (a : ℤ) * ((d * a : ℕ) : ℤ) *
        (((d : ℤ) - 1) * (b : ℤ) * ((d * a : ℕ) : ℤ) +
          (2 * (d : ℤ) - 1) * ((a : ℤ) - 1) * ((b : ℤ) - 1)) +
      (b : ℤ) * (d : ℤ) * (1 + (a : ℤ) ^ 2) * ((b : ℤ) - 1) *
        (((d : ℤ) - 1) * (a : ℤ) * (2 * (b : ℤ) - 1) +
          ((b : ℤ) - 1) * ((a : ℤ) - 1)) +
      2 * (b : ℤ) ^ 2 * ((d * a : ℕ) : ℤ) * ((b : ℤ) - 1) * ((a : ℤ) - 1) -
      12 * ((d * a : ℕ) : ℤ) * (((d * a : ℕ) : ℤ) - 1) * wSum b a := by
  have hexp := floorPowerSum_three_mul_decomp_expand hd hb a
  calc
    4 * (b : ℤ) ^ 2 * floorPowerSum 3 (d * b) (d * a)
      = 4 * (b : ℤ) ^ 2 * ((a : ℤ) ^ 3 * faulhaberSum 3 (d - 1) +
          faulhaberSum 0 (d - 1) * floorPowerSum 3 b a +
          3 * (a : ℤ) * faulhaberSum 1 (d - 1) * floorPowerSum 2 b a +
          3 * (a : ℤ) ^ 2 * faulhaberSum 2 (d - 1) * floorPowerSum 1 b a +
          (a : ℤ) ^ 3 * faulhaberSum 3 (d - 1) * floorPowerSum 0 b a) := by rw [hexp]
    _ = (b : ℤ) ^ 2 * (a : ℤ) ^ 3 * (4 * faulhaberSum 3 (d - 1)) +
        faulhaberSum 0 (d - 1) * (4 * (b : ℤ) ^ 2 * floorPowerSum 3 b a) +
        (a : ℤ) * (2 * faulhaberSum 1 (d - 1)) * (6 * (b : ℤ) ^ 2 * floorPowerSum 2 b a) +
        (b : ℤ) ^ 2 * (a : ℤ) ^ 2 * (6 * faulhaberSum 2 (d - 1)) * (2 * floorPowerSum 1 b a) +
        (b : ℤ) ^ 2 * (a : ℤ) ^ 3 * (4 * faulhaberSum 3 (d - 1)) * floorPowerSum 0 b a := by ring
    _ = (b : ℤ) ^ 2 * ((d : ℤ) - 1) * (a : ℤ) * ((d * a : ℕ) : ℤ) *
          (((d : ℤ) - 1) * (b : ℤ) * ((d * a : ℕ) : ℤ) +
            (2 * (d : ℤ) - 1) * ((a : ℤ) - 1) * ((b : ℤ) - 1)) +
        (b : ℤ) * (d : ℤ) * (1 + (a : ℤ) ^ 2) * ((b : ℤ) - 1) *
          (((d : ℤ) - 1) * (a : ℤ) * (2 * (b : ℤ) - 1) +
            ((b : ℤ) - 1) * ((a : ℤ) - 1)) +
        2 * (b : ℤ) ^ 2 * ((d * a : ℕ) : ℤ) * ((b : ℤ) - 1) * ((a : ℤ) - 1) -
        12 * ((d * a : ℕ) : ℤ) * (((d * a : ℕ) : ℤ) - 1) * wSum b a := by
      rw [faulhaberSum_zero_pred hd, faulhaberSum_one_pred_mul hd,
        faulhaberSum_two_pred_mul hd, faulhaberSum_three_pred_mul hd, floorPowerSum_zero_eq hb a,
        floorPowerSum_one_coprime_mul ha hb hab, floorPowerSum_two_coprime_mul ha hb hab,
        floorPowerSum_three_coprime_mul ha hb hab]
      push_cast
      ring

/-- Factored real formula for $\mathbf{S}_3(d b, d a)$ in terms of $\mathbf{W}_b(a)$ for positive
integers $d, a, b$ with $\gcd(a, b) = 1$. -/
theorem floorPowerSum_three_mul_eq_wSum {d a b : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) :
    (floorPowerSum 3 (d * b) (d * a) : ℝ) =
      (1 / 4 : ℝ) * ((d : ℝ) - 1) * (a : ℝ) * ((d * a : ℕ) : ℝ) *
        (((d : ℝ) - 1) * (b : ℝ) * ((d * a : ℕ) : ℝ) +
          (2 * (d : ℝ) - 1) * ((a : ℝ) - 1) * ((b : ℝ) - 1)) +
      (1 / (4 * (b : ℝ))) * (d : ℝ) * (1 + (a : ℝ) ^ 2) * ((b : ℝ) - 1) *
        (((d : ℝ) - 1) * (a : ℝ) * (2 * (b : ℝ) - 1) +
          ((b : ℝ) - 1) * ((a : ℝ) - 1)) +
      (1 / 2 : ℝ) * ((d * a : ℕ) : ℝ) * ((b : ℝ) - 1) * ((a : ℝ) - 1) -
      (3 / (b : ℝ) ^ 2) * ((d * a : ℕ) : ℝ) * (((d * a : ℕ) : ℝ) - 1) * (wSum b a : ℝ) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have h := congrArg (Int.cast : ℤ → ℝ) (floorPowerSum_three_mul_eq_wSum_mul hd ha hb hab)
  push_cast at h ⊢
  field_simp [hbR]
  linarith

/-- General real formula for $\mathbf{S}_3(n, m)$ for positive integers $n$ and $m$ in terms of
$\mathbf{W}_b(a)$, where $d = \gcd(n, m)$, $b = n / d$, and $a = m / d$. -/
theorem floorPowerSum_three_eq_wSum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    let d := n.gcd m
    let b := n / d
    let a := m / d
    (floorPowerSum 3 n m : ℝ) =
      (1 / 4 : ℝ) * ((d : ℝ) - 1) * (a : ℝ) * (m : ℝ) *
        (((d : ℝ) - 1) * (b : ℝ) * (m : ℝ) +
          (2 * (d : ℝ) - 1) * ((a : ℝ) - 1) * ((b : ℝ) - 1)) +
      (1 / (4 * (b : ℝ))) * (d : ℝ) * (1 + (a : ℝ) ^ 2) * ((b : ℝ) - 1) *
        (((d : ℝ) - 1) * (a : ℝ) * (2 * (b : ℝ) - 1) +
          ((b : ℝ) - 1) * ((a : ℝ) - 1)) +
      (1 / 2 : ℝ) * (m : ℝ) * ((b : ℝ) - 1) * ((a : ℝ) - 1) -
      (3 / (b : ℝ) ^ 2) * (m : ℝ) * ((m : ℝ) - 1) * (wSum b a : ℝ) :=
  of_mul_coprime (P := fun n' m' d b a ↦
    (floorPowerSum 3 n' m' : ℝ) =
      (1 / 4 : ℝ) * ((d : ℝ) - 1) * (a : ℝ) * (m' : ℝ) *
        (((d : ℝ) - 1) * (b : ℝ) * (m' : ℝ) +
          (2 * (d : ℝ) - 1) * ((a : ℝ) - 1) * ((b : ℝ) - 1)) +
      (1 / (4 * (b : ℝ))) * (d : ℝ) * (1 + (a : ℝ) ^ 2) * ((b : ℝ) - 1) *
        (((d : ℝ) - 1) * (a : ℝ) * (2 * (b : ℝ) - 1) +
          ((b : ℝ) - 1) * ((a : ℝ) - 1)) +
      (1 / 2 : ℝ) * (m' : ℝ) * ((b : ℝ) - 1) * ((a : ℝ) - 1) -
      (3 / (b : ℝ) ^ 2) * (m' : ℝ) * ((m' : ℝ) - 1) * (wSum b a : ℝ))
    hn hm fun hd ha hb hab ↦ floorPowerSum_three_mul_eq_wSum hd ha hb hab

end Papers.arxiv_2507_11666

end
