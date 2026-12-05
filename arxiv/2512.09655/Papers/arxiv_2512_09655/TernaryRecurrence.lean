module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuvi Etzion, "Binary and Non-Binary
   Self-Dual Sequences and Maximum Period Single-Track Gray Codes", arXiv:2512.09655 (v3),
   https://arxiv.org/abs/2512.09655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09655.NonBinarySelfDual

/-!
# Recursive Construction of Ternary Self-Dual Sequences of Period $3^{n+1}$

This module formalizes Lemma 2 (numbered Lemma 3 in v1) from Section IV of Tuvi Etzion,
*"Binary and Non-Binary Self-Dual Sequences and Maximum Period Single-Track Gray Codes"*
(`arXiv:2512.09655v3`, `ISIT_SD_Arxiv.tex`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_09655.threeBlockWord`, `Papers.arxiv_2512_09655.z3SdsV`,
  `Papers.arxiv_2512_09655.z3SdsLift`: block concatenation `[w₀, w₁, w₂]`, middle block
  $V = (Z, Z + Y, Z + 2Y + X)$, and lifted ternary sequence $[V, V + \mathbf{1}, V + \mathbf{2}]$.
- `Papers.arxiv_2512_09655.isMCcrWord_threeBlockWord_step_one`,
  `Papers.arxiv_2512_09655.isPrimitiveCanonicalSds_threeBlockWord_pow_three`,
  `Papers.arxiv_2512_09655.isMCcrWord_z3SdsLift`,
  `Papers.arxiv_2512_09655.isPrimitiveCanonicalSds_z3SdsLift_pow_three`: ternary
  $3\text{-CCR}$ membership and full minimal period $3^{n+1}$ of the lifted sequence.
- `Papers.arxiv_2512_09655.diffD_iterate_pow_three`,
  `Papers.arxiv_2512_09655.blockDiff_z3SdsLift`,
  `Papers.arxiv_2512_09655.blockDiff_threeBlockWord_intermediate`,
  `Papers.arxiv_2512_09655.diffD_iterate_twice_z3SdsLift`: Freshman's dream
  $\mathbf{D}^{3^m} = \mathbf{E}^{3^m} - \mathbf{1}$ over $\mathbb{Z}_3$ and two-step
  $\mathbf{D}^{3^{n-1}}$ inversion recovering $[X, X + \mathbf{1}, X + \mathbf{2}]$.
- `Papers.arxiv_2512_09655.z3SdsLift_injective`,
  `Papers.arxiv_2512_09655.necklace_mk_z3SdsLift_injective`,
  `Papers.arxiv_2512_09655.necklace_mk_z3SdsLift_eq_imp_base_eq`,
  `Papers.arxiv_2512_09655.exists_z3SdsLift_of_isMCcrWord`,
  `Papers.arxiv_2512_09655.exists_z3SdsLift_zero_start_necklace_of_isMCcrWord`,
  `Papers.arxiv_2512_09655.lemma3_z3Sds_period_pow_three_succ`: word-level and cyclic
  uniqueness for normalized $Z(0) = 0$, cross-$X$ distinctness of lifts, normalized cyclic
  surjectivity, and the complete Lemma 2 characterization for period $3^{n+1}$ ($n \ge 1$).

## Source correspondence

- Lemma 2 (Section IV of `ISIT_SD_Arxiv.tex`, recursive ternary period-$3^{n+1}$ SDS construction):
  `threeBlockWord`, `z3SdsV`, `z3SdsLift`, `isMCcrWord_z3SdsLift`,
  `isPrimitiveCanonicalSds_z3SdsLift_pow_three`, `diffD_iterate_pow_three`,
  `blockDiff_z3SdsLift`, `blockDiff_threeBlockWord_intermediate`,
  `diffD_iterate_twice_z3SdsLift`, `z3SdsLift_injective`, `necklace_mk_z3SdsLift_injective`,
  `necklace_mk_z3SdsLift_eq_imp_base_eq`, `exists_z3SdsLift_of_isMCcrWord`,
  `exists_z3SdsLift_zero_start_necklace_of_isMCcrWord`, `lemma3_z3Sds_period_pow_three_succ`.
-/

public section

namespace Papers.arxiv_2512_09655

open Finset
open scoped Necklace

/-! ### Recursive construction of ternary self-dual sequences of period $3^{n+1}$ -/

section TernaryRecurrence

/-- Concatenation `[w₀, w₁, w₂]` of three length-`m` blocks into a word of length `3 * m`. -/
@[expose] def threeBlockWord {α : Type*} {m : ℕ} (w₀ w₁ w₂ : Fin m → α) : Fin (3 * m) → α :=
  fun i ↦
    if h₀ : i.1 < m then w₀ ⟨i.1, h₀⟩
    else if h₁ : i.1 < 2 * m then w₁ ⟨i.1 - m, by omega⟩
    else w₂ ⟨i.1 - 2 * m, by omega⟩

@[simp, grind =]
theorem threeBlockWord_apply {α : Type*} {m : ℕ} (w₀ w₁ w₂ : Fin m → α) (i : Fin (3 * m)) :
    threeBlockWord w₀ w₁ w₂ i =
      if h₀ : i.1 < m then w₀ ⟨i.1, h₀⟩
      else if h₁ : i.1 < 2 * m then w₁ ⟨i.1 - m, by omega⟩
      else w₂ ⟨i.1 - 2 * m, by omega⟩ :=
  rfl

/-- Shifting `threeBlockWord w₀ w₁ w₂` by `m` steps cyclically permutes the three blocks to
`threeBlockWord w₁ w₂ w₀`. -/
theorem shiftE_iterate_threeBlockWord {α : Type*} {m : ℕ} (w₀ w₁ w₂ : Fin m → α) :
    (shiftE^[m]) (threeBlockWord w₀ w₁ w₂) = threeBlockWord w₁ w₂ w₀ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  · have : NeZero (3 * m) := ⟨by omega⟩
    ext i
    rw [shiftE_iterate_apply_val]
    simp only [threeBlockWord_apply]
    by_cases h₀ : i.1 < m
    · have hmod : (i.1 + m) % (3 * m) = i.1 + m := Nat.mod_eq_of_lt (by omega)
      have hn₀ : ¬ (i.1 + m) % (3 * m) < m := by omega
      have h₁ : (i.1 + m) % (3 * m) < 2 * m := by omega
      simp only [h₀, hn₀, h₁, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · by_cases h₁ : i.1 < 2 * m
      · have hmod : (i.1 + m) % (3 * m) = i.1 + m := Nat.mod_eq_of_lt (by omega)
        have hn₀ : ¬ (i.1 + m) % (3 * m) < m := by omega
        have hn₁ : ¬ (i.1 + m) % (3 * m) < 2 * m := by omega
        simp only [h₀, h₁, hn₀, hn₁, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hmod : (i.1 + m) % (3 * m) = i.1 - 2 * m := by
          rw [show i.1 + m = (i.1 - 2 * m) + 3 * m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        have hm₀ : (i.1 + m) % (3 * m) < m := by omega
        simp only [h₀, h₁, hm₀, ↓reduceDIte]
        congr 1; ext; exact hmod

/-- Pointwise addition distributes across `threeBlockWord`. -/
theorem threeBlockWord_add {R : Type*} [Add R] {m : ℕ} (a₀ a₁ a₂ b₀ b₁ b₂ : Fin m → R) :
    threeBlockWord a₀ a₁ a₂ + threeBlockWord b₀ b₁ b₂ =
      threeBlockWord (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) := by
  ext i
  simp only [Pi.add_apply, threeBlockWord_apply]
  split_ifs <;> rfl

/-- Pointwise subtraction distributes across `threeBlockWord`. -/
theorem threeBlockWord_sub {R : Type*} [Sub R] {m : ℕ} (a₀ a₁ a₂ b₀ b₁ b₂ : Fin m → R) :
    threeBlockWord a₀ a₁ a₂ - threeBlockWord b₀ b₁ b₂ =
      threeBlockWord (a₀ - b₀) (a₁ - b₁) (a₂ - b₂) := by
  ext i
  simp only [Pi.sub_apply, threeBlockWord_apply]
  split_ifs <;> rfl

/-- Congruence for `threeBlockWord` in its three block arguments. -/
theorem threeBlockWord_congr {α : Type*} {m : ℕ} {a₀ a₁ a₂ b₀ b₁ b₂ : Fin m → α}
    (h₀ : a₀ = b₀) (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    threeBlockWord a₀ a₁ a₂ = threeBlockWord b₀ b₁ b₂ := by
  subst h₀ h₁ h₂; rfl

/-- For every `x : Fin m → ZMod 3`, `[X, X + 1, X + 2]` satisfies the ternary self-dual shift
equation $\mathbf{E}^m S = S + \mathbf{1}$ (`IsMCcrWord 3`). -/
theorem isMCcrWord_threeBlockWord_step_one {m : ℕ} (x : Fin m → ZMod 3) :
    IsMCcrWord 3 (threeBlockWord x (x + constWord m 1) (x + constWord m 2)) := by
  rw [isMCcrWord_iff, shiftE_iterate_threeBlockWord]
  have hconst : ∀ (c : ZMod 3),
      threeBlockWord x (x + constWord m 1) (x + constWord m 2) + constWord (3 * m) c =
        threeBlockWord (x + constWord m c) (x + constWord m 1 + constWord m c)
          (x + constWord m 2 + constWord m c) := by
    intro c
    ext i
    simp only [Pi.add_apply, threeBlockWord_apply, constWord_apply]
    split_ifs <;> rfl
  rw [hconst 1]
  refine threeBlockWord_congr rfl ?_ ?_
  · ext i; simp only [Pi.add_apply, constWord_apply]
    generalize x i = a
    revert a; decide
  · ext i; simp only [Pi.add_apply, constWord_apply]
    generalize x i = a
    revert a; decide

/-- For every `x : Fin (3 ^ (n - 1)) → ZMod 3`, `[X, X + 1, X + 2]` is a canonical primitive
ternary self-dual sequence of full minimal period `3 * 3 ^ (n - 1)`. -/
theorem isPrimitiveCanonicalSds_threeBlockWord_pow_three (n : ℕ)
    (x : Fin (3 ^ (n - 1)) → ZMod 3) :
    IsPrimitiveCanonicalSds 3
      (threeBlockWord x (x + constWord (3 ^ (n - 1)) 1) (x + constWord (3 ^ (n - 1)) 2)) := by
  rw [isPrimitiveCanonicalSds_iff, Nat.mul_div_right _ (by decide), ← isMCcrWord_iff]
  exact ⟨dvd_mul_right 3 _,
    hasFullPeriod_of_isMCcrWord_pow_prime Nat.prime_three (n - 1)
      (isMCcrWord_threeBlockWord_step_one x),
    isMCcrWord_threeBlockWord_step_one x⟩

/-- The ternary middle-level block $V = (Z, Z + Y, Z + 2Y + X)$ of length `3 * m`. -/
@[expose] def z3SdsV {m : ℕ} (x y z : Fin m → ZMod 3) : Fin (3 * m) → ZMod 3 :=
  threeBlockWord z (z + y) (z + 2 • y + x)

theorem z3SdsV_def {m : ℕ} (x y z : Fin m → ZMod 3) :
    z3SdsV x y z = threeBlockWord z (z + y) (z + 2 • y + x) :=
  rfl

/-- The ternary lifted self-dual sequence $[V, V + \mathbf{1}, V + \mathbf{2}]$ of length
`3 * (3 * m)` constructed from length-`m` blocks `x, y, z`. -/
@[expose] def z3SdsLift {m : ℕ} (x y z : Fin m → ZMod 3) : Fin (3 * (3 * m)) → ZMod 3 :=
  threeBlockWord (z3SdsV x y z)
    (z3SdsV x y z + constWord (3 * m) 1)
    (z3SdsV x y z + constWord (3 * m) 2)

theorem z3SdsLift_def {m : ℕ} (x y z : Fin m → ZMod 3) :
    z3SdsLift x y z =
      threeBlockWord (z3SdsV x y z)
        (z3SdsV x y z + constWord (3 * m) 1)
        (z3SdsV x y z + constWord (3 * m) 2) :=
  rfl

/-- `z3SdsLift x y z` satisfies the ternary self-dual shift equation
$\mathbf{E}^{3m} S = S + \mathbf{1}$ (`IsMCcrWord 3`). -/
theorem isMCcrWord_z3SdsLift {m : ℕ} (x y z : Fin m → ZMod 3) :
    IsMCcrWord 3 (z3SdsLift x y z) := by
  rw [z3SdsLift_def]
  exact isMCcrWord_threeBlockWord_step_one (z3SdsV x y z)

/-- For $m = 3^{n-1}$, `z3SdsLift x y z` is a canonical primitive ternary self-dual sequence of
full minimal period $3 \cdot 3^n = 3^{n+1}$. -/
theorem isPrimitiveCanonicalSds_z3SdsLift_pow_three (n : ℕ)
    (x y z : Fin (3 ^ (n - 1)) → ZMod 3) :
    IsPrimitiveCanonicalSds 3 (z3SdsLift x y z) := by
  have hpow : 3 * 3 ^ (n - 1) = 3 ^ ((n - 1) + 1) := by ring
  rw [isPrimitiveCanonicalSds_iff, Nat.mul_div_right _ (by decide), ← isMCcrWord_iff]
  refine ⟨dvd_mul_right 3 _, ?_, isMCcrWord_z3SdsLift x y z⟩
  have haux : ∀ (L' : ℕ), L' = 3 ^ ((n - 1) + 1) →
      ∀ w : Fin (3 * L') → ZMod 3, IsMCcrWord 3 w → HasFullPeriod w := by
    rintro L' rfl w hw
    exact hasFullPeriod_of_isMCcrWord_pow_prime Nat.prime_three ((n - 1) + 1) hw
  exact haux (3 * 3 ^ (n - 1)) hpow (z3SdsLift x y z) (isMCcrWord_z3SdsLift x y z)

/-- Freshman's dream for $\mathbf{D} = \mathbf{E} - \mathbf{1}$ over $\mathbb{Z}_3$:
for every `m : ℕ` and `s : Fin k → ZMod 3`,
$\mathbf{D}^{3^m} S = (\mathbf{E}^{3^m} - \mathbf{1}) S$. -/
theorem diffD_iterate_pow_three (m : ℕ) {k : ℕ} (s : Fin k → ZMod 3) :
    (diffD^[3 ^ m]) s = (shiftE^[3 ^ m]) s - s := by
  induction m generalizing s with
  | zero =>
    rw [pow_zero, Function.iterate_one, Function.iterate_one, diffD_def]
  | succ m ih =>
    have hthree : 3 ^ (m + 1) = 3 ^ m + (3 ^ m + 3 ^ m) := by ring
    rw [hthree, Function.iterate_add_apply, Function.iterate_add_apply, ih, ih, ih]
    have hshift_sub : ∀ u v : Fin k → ZMod 3,
        (shiftE^[3 ^ m]) (u - v) = (shiftE^[3 ^ m]) u - (shiftE^[3 ^ m]) v := by
      intro u v; ext i; simp only [Pi.sub_apply, shiftE_iterate_apply]
    rw [hshift_sub, hshift_sub, hshift_sub, ← Function.iterate_add_apply (f := shiftE),
      ← Function.iterate_add_apply (f := shiftE), Nat.add_assoc]
    ext i
    simp only [Pi.sub_apply]
    have hid : ∀ a b c d : ZMod 3, ((a - b) - (b - c)) - ((b - c) - (c - d)) = a - d := by
      decide
    exact hid _ _ _ _

/-- Coordinate decomposition of `z3SdsLift x y z` into nine length-`m` blocks. -/
private lemma z3SdsLift_apply_block {m : ℕ} (x y z : Fin m → ZMod 3) (b : Fin 9) (u : Fin m) :
    z3SdsLift x y z ⟨b.1 * m + u.1, by
      calc
        b.1 * m + u.1 < b.1 * m + m := Nat.add_lt_add_left u.2 _
        _ = (b.1 + 1) * m := by ring
        _ ≤ 9 * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt b.2)
        _ = 3 * (3 * m) := by ring⟩ =
      match b with
      | 0 => z u
      | 1 => z u + y u
      | 2 => z u + 2 • y u + x u
      | 3 => z u + 1
      | 4 => z u + y u + 1
      | 5 => z u + 2 • y u + x u + 1
      | 6 => z u + 2
      | 7 => z u + y u + 2
      | 8 => z u + 2 • y u + x u + 2 := by
  have hm : 0 < m := Nat.zero_lt_of_lt u.2
  fin_cases b <;>
    simp only [z3SdsLift_def, z3SdsV_def, threeBlockWord_apply, Pi.add_apply, Pi.smul_apply,
      constWord_apply] <;>
    simp only [nsmul_eq_mul, Nat.cast_ofNat] <;>
    split_ifs <;> try omega
  all_goals
    rw [show (⟨_, _⟩ : Fin m) = u by ext; dsimp; omega]

private lemma z3SdsLift_apply_zero {m : ℕ} (hm : 0 < m) (x y z : Fin m → ZMod 3) :
    z3SdsLift x y z ⟨0, by omega⟩ = z ⟨0, hm⟩ := by
  have hfin0 : (⟨0, by omega⟩ : Fin (3 * (3 * m))) =
      ⟨(0 : Fin 9).1 * m + (⟨0, hm⟩ : Fin m).1, by
        calc
          (0 : Fin 9).1 * m + (⟨0, hm⟩ : Fin m).1 < (0 : Fin 9).1 * m + m :=
            Nat.add_lt_add_left hm _
          _ = ((0 : Fin 9).1 + 1) * m := by ring
          _ ≤ 9 * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt (0 : Fin 9).2)
          _ = 3 * (3 * m) := by ring⟩ := by ext; simp
  rw [hfin0, z3SdsLift_apply_block]

/-- One step of $\mathbf{D}^m = \mathbf{E}^m - \mathbf{1}$ applied to `z3SdsLift x y z` yields
three periodic copies of $[Y, Y + X, Y + 2X + \mathbf{1}]$. -/
theorem blockDiff_z3SdsLift {m : ℕ} (hm : 0 < m) (x y z : Fin m → ZMod 3) :
    have : NeZero (3 * m) := ⟨by omega⟩
    (shiftE^[m]) (z3SdsLift x y z) - z3SdsLift x y z =
      periodicRepeat (3 * (3 * m))
        (threeBlockWord y (y + x) (y + 2 • x + constWord m 1)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (3 * m) := ⟨by omega⟩
  have : NeZero (3 * (3 * m)) := ⟨by omega⟩
  ext i
  rw [Pi.sub_apply, shiftE_iterate_apply_val, periodicRepeat_apply]
  set q := i.1 / m
  set u : Fin m := ⟨i.1 % m, Nat.mod_lt _ hm⟩
  have hq : q < 9 := by
    have : i.1 < 9 * m := by linarith [i.2]
    exact (Nat.div_lt_iff_lt_mul hm).mpr this
  have hi_eq : i.1 = q * m + u.1 := by
    have := Nat.div_add_mod i.1 m
    dsimp only [q, u]; nlinarith
  have hi_fin : i = ⟨q * m + u.1, by linarith [i.2]⟩ := Fin.ext hi_eq
  have hshift_fin :
      (⟨(i.1 + m) % (3 * (3 * m)), Nat.mod_lt _ (NeZero.pos _)⟩ : Fin (3 * (3 * m))) =
        ⟨((q + 1) % 9) * m + u.1, by
          have hlt : (q + 1) % 9 < 9 := Nat.mod_lt _ (by decide)
          calc
            ((q + 1) % 9) * m + u.1 < ((q + 1) % 9) * m + m := Nat.add_lt_add_left u.2 _
            _ = ((q + 1) % 9 + 1) * m := by ring
            _ ≤ 9 * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
            _ = 3 * (3 * m) := by ring⟩ := by
    ext; dsimp
    by_cases hq8 : q < 8
    · have hmod1 : (i.1 + m) % (3 * (3 * m)) = (q + 1) * m + u.1 := by
        rw [Nat.mod_eq_of_lt (by nlinarith [u.2]), hi_eq]; ring
      rw [hmod1, Nat.mod_eq_of_lt (by omega)]
    · have hq_eq : q = 8 := by omega
      rw [hq_eq]
      have hmod1 : (i.1 + m) % (3 * (3 * m)) = u.1 := by
        rw [show i.1 + m = u.1 + 3 * (3 * m) by rw [hi_eq, hq_eq]; ring,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by have := u.2; omega)]
      simp [hmod1]
  rw [hshift_fin, hi_fin, z3SdsLift_apply_block x y z ⟨(q + 1) % 9, Nat.mod_lt _ (by decide)⟩ u,
    z3SdsLift_apply_block x y z ⟨q, hq⟩ u]
  have hrem : (q * m + u.1) % (3 * m) = (q % 3) * m + u.1 := by
    have hdecomp : q * m + u.1 = ((q % 3) * m + u.1) + (3 * m) * (q / 3) := by
      have hdiv := (Nat.div_add_mod q 3).symm
      calc
        q * m + u.1 = (3 * (q / 3) + q % 3) * m + u.1 := by rw [← hdiv]
        _ = ((q % 3) * m + u.1) + (3 * m) * (q / 3) := by ring
    have hlt : (q % 3) * m + u.1 < 3 * m := by
      have hq3 : q % 3 + 1 ≤ 3 := Nat.succ_le_of_lt (Nat.mod_lt q (by decide))
      calc
        (q % 3) * m + u.1 < (q % 3) * m + m := Nat.add_lt_add_left u.2 _
        _ = (q % 3 + 1) * m := by ring
        _ ≤ 3 * m := Nat.mul_le_mul_right m hq3
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  simp only [threeBlockWord_apply, Pi.add_apply, constWord_apply, hrem]
  clear_value q u
  cases u with
  | mk uval hu =>
    have hq_cases : q ∈ Finset.range 9 := Finset.mem_range.mpr hq
    fin_cases hq_cases <;>
      simp only [Nat.reduceMod, Nat.zero_mul, Nat.one_mul, Nat.zero_add,
        Nat.add_sub_cancel_left] <;>
      split_ifs <;> try omega
    all_goals
      first
      | exact add_sub_cancel_left _ _
      | (first
          | change _ = y ⟨uval, hu⟩
          | change _ = y ⟨uval, hu⟩ + x ⟨uval, hu⟩
          | change _ = y ⟨uval, hu⟩ + (2 • x) ⟨uval, hu⟩ + 1
         try simp only [Pi.smul_apply]
         generalize x ⟨uval, hu⟩ = a; generalize y ⟨uval, hu⟩ = b; generalize z ⟨uval, hu⟩ = c
         revert a b c; decide)

/-- One step of $\mathbf{D}^m = \mathbf{E}^m - \mathbf{1}$ applied to
$[Y, Y + X, Y + 2X + \mathbf{1}]$ yields $[X, X + \mathbf{1}, X + \mathbf{2}]$. -/
theorem blockDiff_threeBlockWord_intermediate {m : ℕ} (x y : Fin m → ZMod 3) :
    (shiftE^[m]) (threeBlockWord y (y + x) (y + 2 • x + constWord m 1)) -
        threeBlockWord y (y + x) (y + 2 • x + constWord m 1) =
      threeBlockWord x (x + constWord m 1) (x + constWord m 2) := by
  rw [shiftE_iterate_threeBlockWord, threeBlockWord_sub]
  refine threeBlockWord_congr ?_ ?_ ?_
  · ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  · ext i
    change (y i + 2 • x i + 1) - (y i + x i) = x i + 1
    generalize x i = a; generalize y i = b
    revert a b; decide
  · ext i
    change y i - (y i + 2 • x i + 1) = x i + 2
    generalize x i = a; generalize y i = b
    revert a b; decide

/-- Two steps of $\mathbf{D}^{3^{n-1}}$ applied to `z3SdsLift x y z` recover the $3$-fold
periodic repetition of $[X, X + \mathbf{1}, X + \mathbf{2}]$. -/
theorem diffD_iterate_twice_z3SdsLift (n : ℕ) (x y z : Fin (3 ^ (n - 1)) → ZMod 3) :
    (diffD^[3 ^ (n - 1)]) ((diffD^[3 ^ (n - 1)]) (z3SdsLift x y z)) =
      periodicRepeat (3 * (3 * 3 ^ (n - 1)))
        (threeBlockWord x (x + constWord (3 ^ (n - 1)) 1) (x + constWord (3 ^ (n - 1)) 2)) := by
  have hm : 0 < 3 ^ (n - 1) := by positivity
  have : NeZero (3 ^ (n - 1)) := ⟨hm.ne'⟩
  have : NeZero (3 * 3 ^ (n - 1)) := ⟨by omega⟩
  have hN : 0 < 3 * (3 * 3 ^ (n - 1)) := by omega
  have hdvd : 3 * 3 ^ (n - 1) ∣ 3 * (3 * 3 ^ (n - 1)) := dvd_mul_left _ _
  rw [diffD_iterate_pow_three, diffD_iterate_pow_three, blockDiff_z3SdsLift hm,
    shiftE_iterate_periodicRepeat hN hdvd]
  have hsub : ∀ u v : Fin (3 * 3 ^ (n - 1)) → ZMod 3,
      periodicRepeat (3 * (3 * 3 ^ (n - 1))) u - periodicRepeat (3 * (3 * 3 ^ (n - 1))) v =
        periodicRepeat (3 * (3 * 3 ^ (n - 1))) (u - v) := by
    intro u v; ext i; rfl
  rw [hsub, blockDiff_threeBlockWord_intermediate]

/-- Word-level injectivity of `(y, z) ↦ z3SdsLift x y z`. -/
theorem z3SdsLift_injective {m : ℕ} (x : Fin m → ZMod 3) :
    Function.Injective (fun p : (Fin m → ZMod 3) × (Fin m → ZMod 3) ↦ z3SdsLift x p.1 p.2) := by
  rintro ⟨y₁, z₁⟩ ⟨y₂, z₂⟩ h
  have hv : z3SdsV x y₁ z₁ = z3SdsV x y₂ z₂ := by
    ext j
    have hj := congrFun h ⟨j.1, by linarith [j.2]⟩
    simpa only [z3SdsLift_def, threeBlockWord_apply, j.2, ↓reduceDIte] using hj
  have hz : z₁ = z₂ := by
    ext u
    have hu := congrFun hv ⟨u.1, by linarith [u.2]⟩
    simpa only [z3SdsV_def, threeBlockWord_apply, u.2, ↓reduceDIte] using hu
  subst hz
  have hy : y₁ = y₂ := by
    ext u
    have hm : 0 < m := Nat.zero_lt_of_lt u.2
    have hu := congrFun hv ⟨m + u.1, by omega⟩
    have hnot : ¬ m + u.1 < m := by omega
    have hlt : m + u.1 < 2 * m := by omega
    simp only [z3SdsV_def, threeBlockWord_apply, hnot, hlt, ↓reduceDIte, Pi.add_apply] at hu
    have hfin : (⟨m + u.1 - m, by omega⟩ : Fin m) = u := by ext; dsimp; omega
    rw [hfin] at hu
    exact add_left_cancel hu
  subst hy
  rfl

attribute [local irreducible] z3SdsLift z3SdsV threeBlockWord

private lemma diffD_iterate_shiftE_iterate {R : Type*} [AddGroup R] {N : ℕ} (r k : ℕ)
    (w : Fin N → R) :
    (diffD^[r]) ((shiftE^[k]) w) = (shiftE^[k]) ((diffD^[r]) w) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, diffD_shiftE_iterate]

private lemma z3SdsLift_eq_of_shiftE_mul_eq {m : ℕ} (hm : 0 < m)
    {x y₁ y₂ z₁ z₂ : Fin m → ZMod 3} (hz₁ : z₁ ⟨0, hm⟩ = 0) (hz₂ : z₂ ⟨0, hm⟩ = 0)
    (q : ℕ) (hk : (shiftE^[3 * m * q]) (z3SdsLift x y₁ z₁) = z3SdsLift x y₂ z₂) :
    z3SdsLift x y₁ z₁ = z3SdsLift x y₂ z₂ := by
  have hN : 0 < 3 * (3 * m) := by omega
  have hccr := (isMCcrWord_z3SdsLift x y₁ z₁).shiftE_iterate_mul q
  rw [Nat.mul_comm (3 * m) q, hccr] at hk
  have h0 := congrFun hk ⟨0, hN⟩
  rw [Pi.add_apply, constWord_apply, z3SdsLift_apply_zero hm, z3SdsLift_apply_zero hm,
    hz₁, hz₂, zero_add] at h0
  ext i
  have hi := congrFun hk i
  rw [Pi.add_apply, constWord_apply, h0, add_zero] at hi
  exact hi

private lemma shiftE_dvd_of_diffD_iterate_eq {R : Type*} [CommRing R] {d N m k : ℕ}
    [NeZero d] (hN : 0 < N) (hdN : d ∣ N) {s₁ s₂ : Fin N → R} {u : Fin d → R}
    (hfull : HasFullPeriod u)
    (h₁ : (diffD^[m]) ((diffD^[m]) s₁) = periodicRepeat N u)
    (h₂ : (diffD^[m]) ((diffD^[m]) s₂) = periodicRepeat N u)
    (hk : (shiftE^[k]) s₁ = s₂) :
    d ∣ k := by
  have h1 : (shiftE^[k]) (periodicRepeat N u) = periodicRepeat N u :=
    calc
      (shiftE^[k]) (periodicRepeat N u)
        = (shiftE^[k]) ((diffD^[m]) ((diffD^[m]) s₁)) := congrArg (shiftE^[k]) h₁.symm
      _ = (diffD^[m]) ((shiftE^[k]) ((diffD^[m]) s₁)) := (diffD_iterate_shiftE_iterate m k _).symm
      _ = (diffD^[m]) ((diffD^[m]) ((shiftE^[k]) s₁)) :=
            congrArg (diffD^[m]) (diffD_iterate_shiftE_iterate m k _).symm
      _ = (diffD^[m]) ((diffD^[m]) s₂) := congrArg (fun w ↦ (diffD^[m]) ((diffD^[m]) w)) hk
      _ = periodicRepeat N u := h₂
  rw [shiftE_iterate_periodicRepeat hN hdN] at h1
  have htwice := periodicRepeat_injective hN hdN h1
  rw [← hfull]
  exact (seqPeriod_dvd_iff (NeZero.pos d) u).mpr htwice

private lemma necklace_mk_z3SdsLift_injective_aux {m : ℕ} [NeZero (3 * m)] (hm : 0 < m)
    {x : Fin m → ZMod 3}
    (hfull : HasFullPeriod
      (threeBlockWord x (x + constWord m 1) (x + constWord m 2)))
    {y₁ y₂ z₁ z₂ : Fin m → ZMod 3}
    (hz₁ : z₁ ⟨0, hm⟩ = 0) (hz₂ : z₂ ⟨0, hm⟩ = 0)
    (htwice_eq : ∀ y z : Fin m → ZMod 3,
      (diffD^[m]) ((diffD^[m]) (z3SdsLift x y z)) =
        periodicRepeat (3 * (3 * m))
          (threeBlockWord x (x + constWord m 1) (x + constWord m 2)))
    (heq : Necklace.mk (z3SdsLift x y₁ z₁) = Necklace.mk (z3SdsLift x y₂ z₂)) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp heq
  obtain ⟨q, hk_eq⟩ :=
    @shiftE_dvd_of_diffD_iterate_eq (ZMod 3) _ (3 * m) (3 * (3 * m)) m k ‹_›
      (by omega) (dvd_mul_left (3 * m) 3)
      (z3SdsLift x y₁ z₁) (z3SdsLift x y₂ z₂)
      (threeBlockWord x (x + constWord m 1) (x + constWord m 2))
      hfull (htwice_eq y₁ z₁) (htwice_eq y₂ z₂) hk
  have hp : (y₁, z₁) = (y₂, z₂) :=
    z3SdsLift_injective x (z3SdsLift_eq_of_shiftE_mul_eq hm hz₁ hz₂ q (hk_eq ▸ hk))
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Cyclic-equivalence injectivity: for fixed `x` such that `[X, X + 1, X + 2]` has full minimal
period $3^n$, distinct pairs `(y, z)` with `z 0 = 0` produce distinct cyclic sequences
`Necklace.mk (z3SdsLift x y z)`. -/
theorem necklace_mk_z3SdsLift_injective (n : ℕ) {x : Fin (3 ^ (n - 1)) → ZMod 3}
    (hfull : HasFullPeriod
      (threeBlockWord x (x + constWord (3 ^ (n - 1)) 1) (x + constWord (3 ^ (n - 1)) 2)))
    {y₁ y₂ z₁ z₂ : Fin (3 ^ (n - 1)) → ZMod 3}
    (hz₁ : z₁ ⟨0, by positivity⟩ = 0) (hz₂ : z₂ ⟨0, by positivity⟩ = 0)
    (heq : Necklace.mk (z3SdsLift x y₁ z₁) = Necklace.mk (z3SdsLift x y₂ z₂)) :
    y₁ = y₂ ∧ z₁ = z₂ := by
  have : NeZero (3 * 3 ^ (n - 1)) := ⟨by positivity⟩
  have htwice_eq : ∀ y z : Fin (3 ^ (n - 1)) → ZMod 3,
      (diffD^[3 ^ (n - 1)]) ((diffD^[3 ^ (n - 1)]) (z3SdsLift x y z)) =
        periodicRepeat (3 * (3 * 3 ^ (n - 1)))
          (threeBlockWord x (x + constWord (3 ^ (n - 1)) 1) (x + constWord (3 ^ (n - 1)) 2)) := by
    intro y z
    convert diffD_iterate_twice_z3SdsLift n x y z
  exact necklace_mk_z3SdsLift_injective_aux (by positivity) hfull hz₁ hz₂ htwice_eq heq

/-- Cross-base distinctness: if two lifts `z3SdsLift x₁ y₁ z₁` and `z3SdsLift x₂ y₂ z₂` define the
same cyclic sequence, then their base ternary self-dual sequences
`[X₁, X₁ + 1, X₁ + 2]` and `[X₂, X₂ + 1, X₂ + 2]` define the same cyclic sequence. -/
theorem necklace_mk_z3SdsLift_eq_imp_base_eq (n : ℕ)
    {x₁ x₂ y₁ y₂ z₁ z₂ : Fin (3 ^ (n - 1)) → ZMod 3}
    (heq : Necklace.mk (z3SdsLift x₁ y₁ z₁) = Necklace.mk (z3SdsLift x₂ y₂ z₂)) :
    Necklace.mk
        (threeBlockWord x₁ (x₁ + constWord (3 ^ (n - 1)) 1) (x₁ + constWord (3 ^ (n - 1)) 2)) =
      Necklace.mk
        (threeBlockWord x₂ (x₂ + constWord (3 ^ (n - 1)) 1) (x₂ + constWord (3 ^ (n - 1)) 2)) := by
  have hm : 0 < 3 ^ (n - 1) := by positivity
  have : NeZero (3 * 3 ^ (n - 1)) := ⟨by omega⟩
  have hN : 0 < 3 * (3 * 3 ^ (n - 1)) := by omega
  have hdvd : 3 * 3 ^ (n - 1) ∣ 3 * (3 * 3 ^ (n - 1)) := dvd_mul_left _ _
  obtain ⟨k, hk⟩ := necklace_mk_eq_mk_iff_exists_shiftE.mp heq
  have hrep :
      (shiftE^[k]) (periodicRepeat (3 * (3 * 3 ^ (n - 1)))
          (threeBlockWord x₁ (x₁ + constWord (3 ^ (n - 1)) 1)
            (x₁ + constWord (3 ^ (n - 1)) 2))) =
        periodicRepeat (3 * (3 * 3 ^ (n - 1)))
          (threeBlockWord x₂ (x₂ + constWord (3 ^ (n - 1)) 1)
            (x₂ + constWord (3 ^ (n - 1)) 2)) := by
    rw [← diffD_iterate_twice_z3SdsLift n x₁ y₁ z₁,
      ← diffD_iterate_twice_z3SdsLift n x₂ y₂ z₂,
      ← diffD_iterate_shiftE_iterate, ← diffD_iterate_shiftE_iterate, hk]
  exact (necklace_mk_periodicRepeat_eq_iff hN hdvd).mp
    (necklace_mk_eq_mk_iff_exists_shiftE.mpr ⟨k, hrep⟩)

/-- Every ternary word `s : Fin (3 * (3 * m)) → ZMod 3` satisfying `IsMCcrWord 3 s` is of the
form `z3SdsLift x y z` for explicitly constructed blocks `x, y, z`. -/
theorem exists_z3SdsLift_of_isMCcrWord {m : ℕ} {s : Fin (3 * (3 * m)) → ZMod 3}
    (hs : IsMCcrWord 3 s) :
    ∃ x y z : Fin m → ZMod 3, s = z3SdsLift x y z := by
  let v₀ : Fin m → ZMod 3 := fun u ↦ s ⟨u.1, by linarith [u.2]⟩
  let v₁ : Fin m → ZMod 3 := fun u ↦ s ⟨m + u.1, by linarith [u.2]⟩
  let v₂ : Fin m → ZMod 3 := fun u ↦ s ⟨2 * m + u.1, by linarith [u.2]⟩
  refine ⟨v₂ - 2 • v₁ + v₀, v₁ - v₀, v₀, ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  · have : NeZero (3 * (3 * m)) := ⟨by omega⟩
    ext i
    set b := i.1 / m
    set u : Fin m := ⟨i.1 % m, Nat.mod_lt _ hm⟩
    have hb : b < 9 := by
      have : i.1 < 9 * m := by linarith [i.2]
      exact (Nat.div_lt_iff_lt_mul hm).mpr this
    have hi_eq : i.1 = b * m + u.1 := by
      have := Nat.div_add_mod i.1 m
      dsimp only [b, u]; nlinarith
    have hi_fin : i = ⟨b * m + u.1, by linarith [i.2]⟩ := Fin.ext hi_eq
    rw [hi_fin, z3SdsLift_apply_block _ _ _ ⟨b, hb⟩ u]
    have hstep1 := congrFun hs ⟨(b - 3) * m + u.1, by nlinarith [Nat.sub_le b 3, u.2]⟩
    have hstep2 := congrFun (hs.shiftE_iterate_mul 2)
      ⟨(b - 6) * m + u.1, by nlinarith [Nat.sub_le b 6, u.2]⟩
    rw [shiftE_iterate_apply_val, Pi.add_apply, constWord_apply] at hstep1 hstep2
    clear_value b u
    have hb_cases : b ∈ Finset.range 9 := Finset.mem_range.mpr hb
    fin_cases hb_cases
    · dsimp only [v₀]; simp
    · dsimp only [v₀, v₁]; simp only [Pi.sub_apply]
      have hfin : (⟨1 * m + u.1, by have := u.2; omega⟩ : Fin (3 * (3 * m))) =
          ⟨m + u.1, by have := u.2; omega⟩ := by ext; dsimp; omega
      rw [hfin]; ring
    · dsimp only [v₀, v₁, v₂]
      change s ⟨2 * m + u.1, _⟩ =
        s ⟨u.1, _⟩ + 2 • (s ⟨m + u.1, _⟩ - s ⟨u.1, _⟩) +
          (s ⟨2 * m + u.1, _⟩ - 2 • s ⟨m + u.1, _⟩ + s ⟨u.1, _⟩)
      simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    · have hmod : ((3 - 3) * m + u.1 + 3 * m) % (3 * (3 * m)) = 3 * m + u.1 := by
        rw [Nat.mod_eq_of_lt (by have := u.2; omega)]; omega
      have hfin : (⟨((3 - 3) * m + u.1 + 3 * m) % (3 * (3 * m)),
          Nat.mod_lt _ (NeZero.pos (3 * (3 * m)))⟩ : Fin (3 * (3 * m))) =
          ⟨3 * m + u.1, by have := u.2; omega⟩ := Fin.ext hmod
      rw [hfin] at hstep1
      have hfin1 : (⟨(3 - 3) * m + u.1, by have := u.2; omega⟩ : Fin (3 * (3 * m))) =
          ⟨u.1, by have := u.2; omega⟩ := by ext; dsimp; omega
      rw [hfin1] at hstep1
      dsimp only [v₀]; rw [hstep1]
    · have hmod : ((4 - 3) * m + u.1 + 3 * m) % (3 * (3 * m)) = 4 * m + u.1 := by
        rw [Nat.mod_eq_of_lt (by have := u.2; omega)]; omega
      have hfin : (⟨((4 - 3) * m + u.1 + 3 * m) % (3 * (3 * m)),
          Nat.mod_lt _ (NeZero.pos (3 * (3 * m)))⟩ : Fin (3 * (3 * m))) =
          ⟨4 * m + u.1, by have := u.2; omega⟩ := Fin.ext hmod
      rw [hfin] at hstep1
      have hfin1 : (⟨(4 - 3) * m + u.1, by have := u.2; omega⟩ : Fin (3 * (3 * m))) =
          ⟨m + u.1, by have := u.2; omega⟩ := by ext; dsimp; omega
      rw [hfin1] at hstep1
      dsimp only [v₀, v₁]; simp only [Pi.sub_apply]
      rw [hstep1]; ring
    · have hmod : ((5 - 3) * m + u.1 + 3 * m) % (3 * (3 * m)) = 5 * m + u.1 := by
        rw [Nat.mod_eq_of_lt (by have := u.2; omega)]; omega
      have hfin : (⟨((5 - 3) * m + u.1 + 3 * m) % (3 * (3 * m)),
          Nat.mod_lt _ (NeZero.pos (3 * (3 * m)))⟩ : Fin (3 * (3 * m))) =
          ⟨5 * m + u.1, by have := u.2; omega⟩ := Fin.ext hmod
      rw [hfin] at hstep1
      have hfin1 : (⟨(5 - 3) * m + u.1, by have := u.2; omega⟩ : Fin (3 * (3 * m))) =
          ⟨2 * m + u.1, by have := u.2; omega⟩ := by ext; dsimp
      rw [hfin1] at hstep1
      change s ⟨5 * m + u.1, _⟩ =
        s ⟨u.1, _⟩ + 2 • (s ⟨m + u.1, _⟩ - s ⟨u.1, _⟩) +
          (s ⟨2 * m + u.1, _⟩ - 2 • s ⟨m + u.1, _⟩ + s ⟨u.1, _⟩) + 1
      rw [hstep1]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
    · have hmod : ((6 - 6) * m + u.1 + 2 * (3 * m)) % (3 * (3 * m)) = 6 * m + u.1 := by
        rw [Nat.mod_eq_of_lt (by have := u.2; omega)]; omega
      have hfin : (⟨((6 - 6) * m + u.1 + 2 * (3 * m)) % (3 * (3 * m)),
          Nat.mod_lt _ (NeZero.pos (3 * (3 * m)))⟩ : Fin (3 * (3 * m))) =
          ⟨6 * m + u.1, by have := u.2; omega⟩ := Fin.ext hmod
      rw [hfin] at hstep2
      have hfin1 : (⟨(6 - 6) * m + u.1, by have := u.2; omega⟩ : Fin (3 * (3 * m))) =
          ⟨u.1, by have := u.2; omega⟩ := by ext; dsimp; omega
      rw [hfin1] at hstep2
      dsimp only [v₀]; rw [hstep2]; ring
    · have hmod : ((7 - 6) * m + u.1 + 2 * (3 * m)) % (3 * (3 * m)) = 7 * m + u.1 := by
        rw [Nat.mod_eq_of_lt (by have := u.2; omega)]; omega
      have hfin : (⟨((7 - 6) * m + u.1 + 2 * (3 * m)) % (3 * (3 * m)),
          Nat.mod_lt _ (NeZero.pos (3 * (3 * m)))⟩ : Fin (3 * (3 * m))) =
          ⟨7 * m + u.1, by have := u.2; omega⟩ := Fin.ext hmod
      rw [hfin] at hstep2
      have hfin1 : (⟨(7 - 6) * m + u.1, by have := u.2; omega⟩ : Fin (3 * (3 * m))) =
          ⟨m + u.1, by have := u.2; omega⟩ := by ext; dsimp; omega
      rw [hfin1] at hstep2
      dsimp only [v₀, v₁]; simp only [Pi.sub_apply]
      rw [hstep2]; ring
    · have hmod : ((8 - 6) * m + u.1 + 2 * (3 * m)) % (3 * (3 * m)) = 8 * m + u.1 := by
        rw [Nat.mod_eq_of_lt (by have := u.2; omega)]; omega
      have hfin : (⟨((8 - 6) * m + u.1 + 2 * (3 * m)) % (3 * (3 * m)),
          Nat.mod_lt _ (NeZero.pos (3 * (3 * m)))⟩ : Fin (3 * (3 * m))) =
          ⟨8 * m + u.1, by have := u.2; omega⟩ := Fin.ext hmod
      rw [hfin] at hstep2
      have hfin1 : (⟨(8 - 6) * m + u.1, by have := u.2; omega⟩ : Fin (3 * (3 * m))) =
          ⟨2 * m + u.1, by have := u.2; omega⟩ := by ext; dsimp
      rw [hfin1] at hstep2
      change s ⟨8 * m + u.1, _⟩ =
        s ⟨u.1, _⟩ + 2 • (s ⟨m + u.1, _⟩ - s ⟨u.1, _⟩) +
          (s ⟨2 * m + u.1, _⟩ - 2 • s ⟨m + u.1, _⟩ + s ⟨u.1, _⟩) + 2
      rw [hstep2]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring

/-- Normalized cyclic surjectivity: for `0 < m`, every ternary word
`s : Fin (3 * (3 * m)) → ZMod 3` satisfying `IsMCcrWord 3 s` is cyclically equivalent to
`z3SdsLift x y z` for some `x, y, z : Fin m → ZMod 3` with `z 0 = 0`. -/
theorem exists_z3SdsLift_zero_start_necklace_of_isMCcrWord {m : ℕ} (hm : 0 < m)
    {s : Fin (3 * (3 * m)) → ZMod 3} (hs : IsMCcrWord 3 s) :
    ∃ x y z : Fin m → ZMod 3,
      z ⟨0, hm⟩ = 0 ∧ Necklace.mk s = Necklace.mk (z3SdsLift x y z) := by
  have hN : 0 < 3 * (3 * m) := by omega
  let q : ℕ := (-(s ⟨0, hN⟩)).val
  let s' : Fin (3 * (3 * m)) → ZMod 3 := (shiftE^[q * (3 * m)]) s
  have hs' : IsMCcrWord 3 s' := hs.shiftE_iterate (q * (3 * m))
  have hs'_zero : s' ⟨0, hN⟩ = 0 := by
    change ((shiftE^[q * (3 * m)]) s) ⟨0, hN⟩ = 0
    rw [hs.shiftE_iterate_mul q, Pi.add_apply, constWord_apply]
    simp [q]
  obtain ⟨x, y, z, hlift⟩ := exists_z3SdsLift_of_isMCcrWord hs'
  refine ⟨x, y, z, ?_, ?_⟩
  · have h0 := congrFun hlift ⟨0, hN⟩
    rw [z3SdsLift_apply_zero hm] at h0
    exact h0.symm.trans hs'_zero
  · rw [← hlift]
    exact (necklace_mk_shiftE_iterate (q * (3 * m)) s).symm

/-- Complete characterization of ternary self-dual sequences of period $3^{n+1}$ ($n \ge 1$):
1. `3 * 3 ^ (n - 1) = 3 ^ n` and `3 * (3 * 3 ^ (n - 1)) = 3 ^ (n + 1)`;
2. every choice of `x, y, z : Fin (3 ^ (n - 1)) → ZMod 3` produces a canonical primitive ternary
   self-dual sequence `z3SdsLift x y z` of full period `3 * (3 * 3 ^ (n - 1))`;
3. for fixed `x`, distinct pairs `(y, z)` with `z 0 = 0` produce distinct cyclic sequences; and
4. every canonical primitive ternary self-dual cyclic sequence of period `3 * (3 * 3 ^ (n - 1))`
   arises as `Necklace.mk (z3SdsLift x y z)` for some `x, y, z` with `z 0 = 0`, where
   `[X, X + 1, X + 2]` is a canonical primitive ternary self-dual sequence of period
   `3 * 3 ^ (n - 1)`. -/
theorem lemma3_z3Sds_period_pow_three_succ {n : ℕ} (hn : 1 ≤ n) :
    (3 * 3 ^ (n - 1) = 3 ^ n ∧ 3 * (3 * 3 ^ (n - 1)) = 3 ^ (n + 1)) ∧
    (∀ x y z : Fin (3 ^ (n - 1)) → ZMod 3,
      IsPrimitiveCanonicalSds 3 (z3SdsLift x y z)) ∧
    (∀ x y₁ y₂ z₁ z₂ : Fin (3 ^ (n - 1)) → ZMod 3,
      z₁ ⟨0, by positivity⟩ = 0 → z₂ ⟨0, by positivity⟩ = 0 →
      Necklace.mk (z3SdsLift x y₁ z₁) = Necklace.mk (z3SdsLift x y₂ z₂) →
      y₁ = y₂ ∧ z₁ = z₂) ∧
    (∀ q : PrimitiveCanonicalSdsNecklace 3 (3 * (3 * 3 ^ (n - 1))),
      ∃ x y z : Fin (3 ^ (n - 1)) → ZMod 3,
        z ⟨0, by positivity⟩ = 0 ∧
        IsPrimitiveCanonicalSds 3
          (threeBlockWord x (x + constWord (3 ^ (n - 1)) 1) (x + constWord (3 ^ (n - 1)) 2)) ∧
        q.1 = Necklace.mk (z3SdsLift x y z)) := by
  have hpow1 : 3 * 3 ^ (n - 1) = 3 ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hpow2 : 3 * (3 * 3 ^ (n - 1)) = 3 ^ (n + 1) := by
    rw [hpow1, pow_succ]
    ring
  refine ⟨⟨hpow1, hpow2⟩,
    fun x y z ↦ isPrimitiveCanonicalSds_z3SdsLift_pow_three n x y z,
    fun x y₁ y₂ z₁ z₂ hz₁ hz₂ heq ↦
      necklace_mk_z3SdsLift_injective n
        (hasFullPeriod_of_isMCcrWord_pow_prime Nat.prime_three (n - 1)
          (isMCcrWord_threeBlockWord_step_one x))
        hz₁ hz₂ heq,
    ?_⟩
  rintro ⟨q, hq⟩
  obtain ⟨s, rfl⟩ := necklace_mk_surjective q
  have hs_sds : IsPrimitiveCanonicalSds 3 s := (necklaceIsPrimitiveCanonicalSds_mk s).mp hq
  have hs_mccr : IsMCcrWord 3 s := by
    rw [isMCcrWord_iff]
    have hstep := hs_sds.2.2
    rwa [Nat.mul_div_right _ (by decide)] at hstep
  obtain ⟨x, y, z, hz0, hmk⟩ :=
    exists_z3SdsLift_zero_start_necklace_of_isMCcrWord (by positivity) hs_mccr
  exact ⟨x, y, z, hz0, isPrimitiveCanonicalSds_threeBlockWord_pow_three n x, hmk⟩

end TernaryRecurrence

end Papers.arxiv_2512_09655
