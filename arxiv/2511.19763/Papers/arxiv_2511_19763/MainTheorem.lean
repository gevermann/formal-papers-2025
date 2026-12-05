module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bat-Od Battseren, Bayarmagnai Gombodorj, "A quadratic form of $p=3k+1$ primes", arXiv:2511.19763
(dated 2025-11-24), https://arxiv.org/abs/2511.19763. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2511_19763.TripleAction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Fixed-Point Analysis and Representation of Primes by $a^2 + ab + b^2$

This module formalizes the fixed-point classification of the piecewise linear involution $g$ on
`TripleSet p` and the proof of the main characterization theorem from Section 2 of Bat-Od Battseren
and Bayarmagnai Gombodorj, *A quadratic form of $p = 3k + 1$ primes* (`arXiv:2511.19763`,
`prime_numbers_in_a_quadratic_form.tex`, lines 91–93, 101–102,
161–212, strictly before `\end{document}`), under standard Lean axioms:

- Fixed-point elimination on the regions $S_1, S_2, S_3, S_4, S_6, S_7, S_9$
  (`no_fixedPoint_S1` through `no_fixedPoint_S9`).
- Existence and uniqueness of the fixed points `(1, 2, (p - 3) / 2) ∈ S_8` and
  `(1, 1, p - 3) ∈ S_{10}` for primes $p > 3$.
- Oddness of the fixed-point count in $S_5$, yielding a fixed point `(x, y, z) ∈ S_5` satisfying
  `y = 3 * x + z` and `p = x^2 + x * (x + z) + (x + z)^2`.
- Main theorem (`prime_eq_sq_add_mul_add_sq_iff`): a prime $p$ is represented by $a^2 + ab + b^2$
  for $a, b \in \mathbb{Z}$ if and only if $p = 3$ or $p \equiv 1 \pmod 3$.
- Verification of the 16 prime examples in the source table (`table_primes_verified`) and the
  negative witness `p = 5` (`not_exists_sq_add_mul_add_sq_five`).

## Main declarations

- `Papers.arxiv_2511_19763.no_fixedPoint_S1`, `Papers.arxiv_2511_19763.no_fixedPoint_S2`,
  `Papers.arxiv_2511_19763.no_fixedPoint_S3`, `Papers.arxiv_2511_19763.no_fixedPoint_S4`,
  `Papers.arxiv_2511_19763.no_fixedPoint_S6`, `Papers.arxiv_2511_19763.no_fixedPoint_S7`,
  `Papers.arxiv_2511_19763.no_fixedPoint_S9`
- `Papers.arxiv_2511_19763.fixedPoint_S8_mem`,
  `Papers.arxiv_2511_19763.mem_fixedPoints_S8`,
  `Papers.arxiv_2511_19763.eq_of_mem_fixedPoints_S8`
- `Papers.arxiv_2511_19763.fixedPoint_S10_mem`,
  `Papers.arxiv_2511_19763.mem_fixedPoints_S10`,
  `Papers.arxiv_2511_19763.eq_of_mem_fixedPoints_S10`
- `Papers.arxiv_2511_19763.odd_card_fixedPoints_S5`,
  `Papers.arxiv_2511_19763.exists_fixedPoint_S5`,
  `Papers.arxiv_2511_19763.eq_sq_add_mul_add_sq_of_fixedPoint_S5`
- `Papers.arxiv_2511_19763.prime_eq_sq_add_mul_add_sq_iff`
- `Papers.arxiv_2511_19763.table_primes_verified`,
  `Papers.arxiv_2511_19763.not_exists_sq_add_mul_add_sq_five`

## Source correspondence

- `prime_numbers_in_a_quadratic_form.tex`:
  - Main theorem (`lines 91–93`, `101–102`): `prime_eq_sq_add_mul_add_sq_iff`.
  - Fixed-point elimination on $S_1, S_2, S_3, S_4, S_6$ (`lines 165–183`):
    `no_fixedPoint_S1`, `no_fixedPoint_S2`, `no_fixedPoint_S3`, `no_fixedPoint_S4`,
    `no_fixedPoint_S6`.
  - Implicitly excluded regions $S_7, S_9$ via $g(S_7) \subseteq S_3$ and $g(S_9) \subseteq S_1$:
    `no_fixedPoint_S7`, `no_fixedPoint_S9`.
  - Unique fixed points in $S_8$ and $S_{10}$ (`lines 184–192`):
    `fixedPoint_S8_mem`, `mem_fixedPoints_S8`, `eq_of_mem_fixedPoints_S8`,
    `fixedPoint_S10_mem`, `mem_fixedPoints_S10`, `eq_of_mem_fixedPoints_S10`.
  - Odd fixed-point count and extraction in $S_5$ (`lines 193–199`):
    `odd_card_fixedPoints_S5`, `exists_fixedPoint_S5`,
    `eq_sq_add_mul_add_sq_of_fixedPoint_S5`.
  - Table of prime examples (`lines 202–212`): `table_primes_verified`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19763

private lemma tripleSet_int_spec {p : ℕ} {v : TripleSet p} :
    0 < (v.1.1 : ℤ) ∧ 0 < (v.1.2.1 : ℤ) ∧ 0 < (v.1.2.2 : ℤ) ∧
      3 * (v.1.1 : ℤ) ^ 2 + (v.1.2.1 : ℤ) * (v.1.2.2 : ℤ) = (p : ℤ) := by
  have h := mem_tripleSet.mp v.2
  refine ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1, by exact_mod_cast h.2.2.1, ?_⟩
  exact_mod_cast h.2.2.2

private lemma applyMatT_eq_of_mem_fixedPoints {p : ℕ} {hp : p.Prime} {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p))
    {i : Fin 10} (hi : inPart i (toIntTriple v.1)) :
    applyMatT i (toIntTriple v.1) = toIntTriple v.1 := by
  have ⟨_, hy, hz, _⟩ := tripleSet_int_spec (v := v)
  have hidx : partIndex (toIntTriple v.1) = i := (partIndex_eq_iff hy hz).mpr hi
  have hfix := (mem_fixedPoints_gGroup_iff hp).mp hv
  rwa [hidx] at hfix

private lemma pairIndex_eq_of_mem_fixedPoints {p : ℕ} {hp : p.Prime} {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p))
    {i : Fin 10} (hi : inPart i (toIntTriple v.1)) :
    pairIndex i = i := by
  have ⟨hx, hy, hz, _⟩ := tripleSet_int_spec (v := v)
  have hin : inPart (pairIndex i) (toIntTriple v.1) := by
    rw [← applyMatT_eq_of_mem_fixedPoints hv hi]
    exact inPart_pairIndex_applyMatT hx hz hi
  exact (existsUnique_inPart hy hz).unique hin hi

private lemma not_eq_three_mul_add_two_mul_sq_of_mod_three_eq_one {p : ℕ}
    (hp3 : p % 3 = 1) (k w : ℤ) : (p : ℤ) ≠ 3 * k + 2 * w ^ 2 := by
  intro hp_eq
  have hw_mod : (2 * w ^ 2) % 3 = (2 * (w % 3) ^ 2) % 3 := by
    simp [Int.mul_emod, sq]
  have hp_mod : (p : ℤ) % 3 = 1 := by omega
  have hw_range : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
  have hrhs : (3 * k + 2 * w ^ 2) % 3 = (2 * w ^ 2) % 3 := by omega
  rcases hw_range with hw | hw | hw <;>
    simp [hw] at hw_mod <;> omega

private lemma eq_one_of_mul_eq_prime {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (ha : 0 < a) (hb : 2 ≤ b) (hab : (p : ℤ) = a * b) : a = 1 := by
  have hnat : p = a.natAbs * b.natAbs := by
    zify
    rw [abs_of_nonneg ha.le, abs_of_nonneg (by omega), hab]
  rcases hp.eq_one_or_self_of_dvd a.natAbs ⟨b.natAbs, hnat⟩ with h1 | hp_eq
  · omega
  · have hb1 : b.natAbs = 1 := by
      have hmul : p * 1 = p * b.natAbs := by simpa [hp_eq] using hnat
      exact (Nat.mul_left_cancel hp.pos hmul).symm
    omega

private lemma mem_fixedPoints_of_inPart_of_applyMatT {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    {i : Fin 10} (hi : inPart i (toIntTriple v.1))
    (hfix : applyMatT i (toIntTriple v.1) = toIntTriple v.1) :
    v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p) := by
  have ⟨_, hy, hz, _⟩ := tripleSet_int_spec (v := v)
  have hidx : partIndex (toIntTriple v.1) = i := (partIndex_eq_iff hy hz).mpr hi
  exact (mem_fixedPoints_gGroup_iff hp).mpr (hidx ▸ hfix)

private lemma not_inPart_of_ne {p : ℕ} {v : TripleSet p} {i j : Fin 10} (hij : i ≠ j)
    (hi : inPart i (toIntTriple v.1)) : ¬ inPart j (toIntTriple v.1) := by
  intro hj
  have ⟨_, hy, hz, _⟩ := tripleSet_int_spec (v := v)
  exact hij ((existsUnique_inPart hy hz).unique hi hj)

/-- No fixed point of `gGroup hp` on `TripleSet p` lies in region `S₁` (`inPart 0`). -/
theorem no_fixedPoint_S1 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    ¬ inPart 0 (toIntTriple v.1) :=
  fun h ↦ absurd (pairIndex_eq_of_mem_fixedPoints hv h) (by decide)

/-- When `p % 3 = 1`, no fixed point of `gGroup hp` on `TripleSet p` lies in region `S₂`
(`inPart 1`). -/
theorem no_fixedPoint_S2 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    ¬ inPart 1 (toIntTriple v.1) := by
  intro h2
  have hfix := applyMatT_eq_of_mem_fixedPoints hv h2
  rw [toIntTriple_def, applyMatT_one, Prod.mk.injEq, Prod.mk.injEq] at hfix
  have hy : (v.1.2.1 : ℤ) = 6 * v.1.1 + 2 * v.1.2.2 := by omega
  have ⟨_, _, _, hp_eq⟩ := tripleSet_int_spec (v := v)
  have hp_form :
      (p : ℤ) = 3 * ((v.1.1 : ℤ) ^ 2 + 2 * v.1.1 * v.1.2.2) + 2 * (v.1.2.2 : ℤ) ^ 2 := by
    rw [← hp_eq, hy]; ring
  exact not_eq_three_mul_add_two_mul_sq_of_mod_three_eq_one hp3 _ _ hp_form

/-- No fixed point of `gGroup hp` on `TripleSet p` lies in region `S₃` (`inPart 2`). -/
theorem no_fixedPoint_S3 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    ¬ inPart 2 (toIntTriple v.1) :=
  fun h ↦ absurd (pairIndex_eq_of_mem_fixedPoints hv h) (by decide)

/-- No fixed point of `gGroup hp` on `TripleSet p` lies in region `S₄` (`inPart 3`). -/
theorem no_fixedPoint_S4 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    ¬ inPart 3 (toIntTriple v.1) := by
  intro h4
  have hfix := applyMatT_eq_of_mem_fixedPoints hv h4
  rw [toIntTriple_def, applyMatT_three, Prod.mk.injEq, Prod.mk.injEq] at hfix
  have hy : (v.1.2.1 : ℤ) = 4 * v.1.1 + v.1.2.2 := by omega
  have ⟨hx, _, hz, hp_eq⟩ := tripleSet_int_spec (v := v)
  have hfac : (p : ℤ) = ((v.1.1 : ℤ) + v.1.2.2) * (3 * v.1.1 + v.1.2.2) := by
    rw [← hp_eq, hy]; ring
  have h1 := eq_one_of_mul_eq_prime hp (by omega) (by omega) hfac
  omega

/-- When `p % 3 = 1`, no fixed point of `gGroup hp` on `TripleSet p` lies in region `S₆`
(`inPart 5`). -/
theorem no_fixedPoint_S6 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    ¬ inPart 5 (toIntTriple v.1) := by
  intro h6
  have hfix := applyMatT_eq_of_mem_fixedPoints hv h6
  rw [toIntTriple_def, applyMatT_five, Prod.mk.injEq, Prod.mk.injEq] at hfix
  let z0 : ℤ := (v.1.2.1 : ℤ) - 3 * v.1.1
  have hz : (v.1.2.2 : ℤ) = 2 * z0 := by omega
  have hy : (v.1.2.1 : ℤ) = 3 * v.1.1 + z0 := by omega
  have ⟨_, _, _, hp_eq⟩ := tripleSet_int_spec (v := v)
  have hp_form :
      (p : ℤ) = 3 * ((v.1.1 : ℤ) ^ 2 + 2 * v.1.1 * z0) + 2 * z0 ^ 2 := by
    rw [← hp_eq, hy, hz]; ring
  exact not_eq_three_mul_add_two_mul_sq_of_mod_three_eq_one hp3 _ _ hp_form

/-- No fixed point of `gGroup hp` on `TripleSet p` lies in region `S₇` (`inPart 6`). -/
theorem no_fixedPoint_S7 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    ¬ inPart 6 (toIntTriple v.1) :=
  fun h ↦ absurd (pairIndex_eq_of_mem_fixedPoints hv h) (by decide)

/-- No fixed point of `gGroup hp` on `TripleSet p` lies in region `S₉` (`inPart 8`). -/
theorem no_fixedPoint_S9 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    ¬ inPart 8 (toIntTriple v.1) :=
  fun h ↦ absurd (pairIndex_eq_of_mem_fixedPoints hv h) (by decide)

/-- For a prime `p > 3`, `(1, 2, (p - 3) / 2)` belongs to `TripleSet p` and region `S₈`
(`inPart 7`). -/
theorem fixedPoint_S8_mem {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    (1, 2, (p - 3) / 2) ∈ TripleSet p ∧ inPart 7 (toIntTriple (1, 2, (p - 3) / 2)) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hz_pos : 0 < (p - 3) / 2 := by omega
  have hp_eq : 3 * 1 ^ 2 + 2 * ((p - 3) / 2) = p := by omega
  refine ⟨mem_tripleSet.mpr ?_, ?_⟩
  · dsimp only
    exact ⟨by decide, by decide, hz_pos, hp_eq⟩
  · rw [toIntTriple_def, inPart_seven]
    dsimp only
    have hz1 : (1 : ℤ) ≤ (((p - 3) / 2 : ℕ) : ℤ) := by exact_mod_cast hz_pos
    omega

/-- For a prime `p > 3`, `(1, 2, (p - 3) / 2)` is a fixed point of `gGroup hp`. -/
theorem mem_fixedPoints_S8 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ⟨(1, 2, (p - 3) / 2), (fixedPoint_S8_mem hp hp3).1⟩ ∈
      MulAction.fixedPoints (gGroup hp) (TripleSet p) := by
  refine mem_fixedPoints_of_inPart_of_applyMatT hp (fixedPoint_S8_mem hp hp3).2 ?_
  rw [toIntTriple_def, applyMatT_seven]
  exact Prod.ext (by norm_num) (Prod.ext rfl (by dsimp only; ring))

/-- Every fixed point of `gGroup hp` in region `S₈` (`inPart 7`) equals `(1, 2, (p - 3) / 2)`. -/
theorem eq_of_mem_fixedPoints_S8 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p))
    (h8 : inPart 7 (toIntTriple v.1)) :
    v.1 = (1, 2, (p - 3) / 2) := by
  have hfix := applyMatT_eq_of_mem_fixedPoints hv h8
  rw [toIntTriple_def, applyMatT_seven, Prod.mk.injEq, Prod.mk.injEq] at hfix
  have hy : (v.1.2.1 : ℤ) = 2 * v.1.1 := by omega
  have ⟨hx, _, hz, hp_eq⟩ := tripleSet_int_spec (v := v)
  have hfac : (p : ℤ) = (v.1.1 : ℤ) * (3 * v.1.1 + 2 * v.1.2.2) := by
    rw [← hp_eq, hy]; ring
  have hx1 : (v.1.1 : ℤ) = 1 := eq_one_of_mul_eq_prime hp hx (by omega) hfac
  rcases v with ⟨⟨x, y, z⟩, hv_mem⟩
  dsimp at hx1 hy
  have hx_nat : x = 1 := by omega
  have hy_nat : y = 2 := by omega
  have hp_nat : 3 + 2 * z = p := by
    have h3 := (mem_tripleSet.mp hv_mem).2.2.2
    dsimp at h3
    rw [hx_nat, hy_nat] at h3
    linarith
  have hz_nat : z = (p - 3) / 2 := by omega
  simp [hx_nat, hy_nat, hz_nat]

/-- For `3 < p`, `(1, 1, p - 3)` belongs to `TripleSet p` and region `S₁₀` (`inPart 9`). -/
theorem fixedPoint_S10_mem {p : ℕ} (hp3 : 3 < p) :
    (1, 1, p - 3) ∈ TripleSet p ∧ inPart 9 (toIntTriple (1, 1, p - 3)) := by
  refine ⟨mem_tripleSet.mpr ?_, ?_⟩
  · dsimp only
    exact ⟨by decide, by decide, by omega, by simp; omega⟩
  · rw [toIntTriple_def, inPart_nine]

/-- For a prime `p > 3`, `(1, 1, p - 3)` is a fixed point of `gGroup hp`. -/
theorem mem_fixedPoints_S10 {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ⟨(1, 1, p - 3), (fixedPoint_S10_mem hp3).1⟩ ∈
      MulAction.fixedPoints (gGroup hp) (TripleSet p) := by
  refine mem_fixedPoints_of_inPart_of_applyMatT hp (fixedPoint_S10_mem hp3).2 ?_
  rw [toIntTriple_def, applyMatT_nine]

/-- Every fixed point of `gGroup hp` in region `S₁₀` (`inPart 9`) equals `(1, 1, p - 3)`. -/
theorem eq_of_mem_fixedPoints_S10 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p))
    (h10 : inPart 9 (toIntTriple v.1)) :
    v.1 = (1, 1, p - 3) := by
  rw [toIntTriple_def, inPart_nine] at h10
  dsimp only at h10
  have ⟨hx, _, hz, hp_eq⟩ := tripleSet_int_spec (v := v)
  have hfac : (p : ℤ) = (v.1.1 : ℤ) * (3 * v.1.1 + v.1.2.2) := by
    rw [← hp_eq, h10]; ring
  have hx1 : (v.1.1 : ℤ) = 1 := eq_one_of_mul_eq_prime hp hx (by omega) hfac
  rcases v with ⟨⟨x, y, z⟩, hv_mem⟩
  dsimp at hx1 h10
  have hx_nat : x = 1 := by omega
  have hy_nat : y = 1 := by omega
  have hp_nat : 3 + z = p := by
    have h3 := (mem_tripleSet.mp hv_mem).2.2.2
    dsimp at h3
    rw [hx_nat, hy_nat] at h3
    linarith
  have hz_nat : z = p - 3 := by omega
  simp [hx_nat, hy_nat, hz_nat]

private lemma inPart_four_or_seven_or_nine_of_mem_fixedPoints {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p)) :
    inPart 4 (toIntTriple v.1) ∨ inPart 7 (toIntTriple v.1) ∨ inPart 9 (toIntTriple v.1) := by
  set i := partIndex (toIntTriple v.1)
  have hi : inPart i (toIntTriple v.1) := inPart_partIndex (toIntTriple v.1)
  rcases i with ⟨n, hn⟩
  interval_cases n
  · exact absurd hi (no_fixedPoint_S1 hp hv)
  · exact absurd hi (no_fixedPoint_S2 hp hp3 hv)
  · exact absurd hi (no_fixedPoint_S3 hp hv)
  · exact absurd hi (no_fixedPoint_S4 hp hv)
  · exact Or.inl hi
  · exact absurd hi (no_fixedPoint_S6 hp hp3 hv)
  · exact absurd hi (no_fixedPoint_S7 hp hv)
  · exact Or.inr (Or.inl hi)
  · exact absurd hi (no_fixedPoint_S9 hp hv)
  · exact Or.inr (Or.inr hi)

/-- For a prime `p ≡ 1 [MOD 3]`, the fixed points of `gGroup hp` in region `S₅` (`inPart 4`)
have odd cardinality. -/
theorem odd_card_fixedPoints_S5 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    Odd (Nat.card {v : MulAction.fixedPoints (gGroup hp) (TripleSet p) //
      inPart 4 (toIntTriple v.1.1)}) := by
  have hp_gt : 3 < p := by
    have := hp.two_le
    omega
  let F := MulAction.fixedPoints (gGroup hp) (TripleSet p)
  let F5 := {v : F // inPart 4 (toIntTriple v.1.1)}
  let v8 : F := ⟨⟨(1, 2, (p - 3) / 2), (fixedPoint_S8_mem hp hp_gt).1⟩, mem_fixedPoints_S8 hp hp_gt⟩
  let v10 : F := ⟨⟨(1, 1, p - 3), (fixedPoint_S10_mem hp_gt).1⟩, mem_fixedPoints_S10 hp hp_gt⟩
  let e : F ≃ F5 ⊕ Bool :=
    { toFun := fun v ↦
        if h4 : inPart 4 (toIntTriple v.1.1) then Sum.inl ⟨v, h4⟩
        else if inPart 7 (toIntTriple v.1.1) then Sum.inr false
        else Sum.inr true
      invFun := fun x ↦ match x with
        | Sum.inl v => v.1
        | Sum.inr false => v8
        | Sum.inr true => v10
      left_inv := fun v ↦ by
        by_cases h4 : inPart 4 (toIntTriple v.1.1)
        · simp [h4]
        · by_cases h7 : inPart 7 (toIntTriple v.1.1)
          · simp only [h4, ↓reduceDIte, h7, ↓reduceIte]
            exact Subtype.ext (Subtype.ext (eq_of_mem_fixedPoints_S8 hp v.2 h7).symm)
          · simp only [h4, ↓reduceDIte, h7, ↓reduceIte]
            have h9 : inPart 9 (toIntTriple v.1.1) := by
              rcases inPart_four_or_seven_or_nine_of_mem_fixedPoints hp hp3 v.2 with h | h | h
              · exact absurd h h4
              · exact absurd h h7
              · exact h
            exact Subtype.ext (Subtype.ext (eq_of_mem_fixedPoints_S10 hp v.2 h9).symm)
      right_inv := fun x ↦ match x with
        | Sum.inl ⟨v, h4⟩ => by simp [h4]
        | Sum.inr false => by
          have hv8_7 : inPart 7 (toIntTriple v8.1.1) := (fixedPoint_S8_mem hp hp_gt).2
          have hv8_n4 : ¬ inPart 4 (toIntTriple v8.1.1) := not_inPart_of_ne (by decide) hv8_7
          simp [hv8_n4, hv8_7]
        | Sum.inr true => by
          have hv10_9 : inPart 9 (toIntTriple v10.1.1) := (fixedPoint_S10_mem hp_gt).2
          have hv10_n4 : ¬ inPart 4 (toIntTriple v10.1.1) := not_inPart_of_ne (by decide) hv10_9
          have hv10_n7 : ¬ inPart 7 (toIntTriple v10.1.1) := not_inPart_of_ne (by decide) hv10_9
          simp [hv10_n4, hv10_n7] }
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  have hcard :
      Nat.card F =
        Nat.card {v : MulAction.fixedPoints (gGroup hp) (TripleSet p) //
          inPart 4 (toIntTriple v.1.1)} + 2 := by
    rw [Nat.card_congr e, Nat.card_sum, hbool]
  have hodd : Odd (Nat.card F) := odd_card_fixedPoints_gGroup hp hp3
  rw [hcard, Nat.odd_iff] at hodd
  exact Nat.odd_iff.mpr (by omega)

/-- For a prime `p ≡ 1 [MOD 3]`, there exists a fixed point of `gGroup hp` in region `S₅`
(`inPart 4`). -/
theorem exists_fixedPoint_S5 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ v : TripleSet p,
      v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p) ∧ inPart 4 (toIntTriple v.1) := by
  have hodd := odd_card_fixedPoints_S5 hp hp3
  have hpos :
      0 < Nat.card {v : MulAction.fixedPoints (gGroup hp) (TripleSet p) //
        inPart 4 (toIntTriple v.1.1)} :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hodd
      exact absurd hodd (by decide)
  obtain ⟨⟨⟨v, hv⟩, h5⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨v, hv, h5⟩

/-- Any fixed point `(x, y, z)` of `gGroup hp` in region `S₅` (`inPart 4`) satisfies
`y = 3 * x + z` and `p = x ^ 2 + x * (x + z) + (x + z) ^ 2`. -/
theorem eq_sq_add_mul_add_sq_of_fixedPoint_S5 {p : ℕ} (hp : p.Prime) {v : TripleSet p}
    (hv : v ∈ MulAction.fixedPoints (gGroup hp) (TripleSet p))
    (h5 : inPart 4 (toIntTriple v.1)) :
    (v.1.2.1 : ℤ) = 3 * v.1.1 + v.1.2.2 ∧
      (p : ℤ) = (v.1.1 : ℤ) ^ 2 + (v.1.1 : ℤ) * (v.1.1 + v.1.2.2) +
        ((v.1.1 : ℤ) + v.1.2.2) ^ 2 := by
  have hfix := applyMatT_eq_of_mem_fixedPoints hv h5
  rw [toIntTriple_def, applyMatT_four, Prod.mk.injEq, Prod.mk.injEq] at hfix
  have hy : (v.1.2.1 : ℤ) = 3 * v.1.1 + v.1.2.2 := by omega
  have ⟨_, _, _, hp_eq⟩ := tripleSet_int_spec (v := v)
  refine ⟨hy, ?_⟩
  rw [← hp_eq, hy]
  ring

private lemma sq_add_mul_add_sq_mod_three (a b : ℤ) :
    (a ^ 2 + a * b + b ^ 2) % 3 = 0 ∨ (a ^ 2 + a * b + b ^ 2) % 3 = 1 := by
  have hmod :
      (a ^ 2 + a * b + b ^ 2) % 3 =
        ((a % 3) ^ 2 + (a % 3) * (b % 3) + (b % 3) ^ 2) % 3 := by
    simp [Int.add_emod, Int.mul_emod, sq]
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [hmod]
  rcases ha with ha | ha | ha <;>
    rcases hb with hb | hb | hb <;>
    simp [ha, hb]

/-- **Main representation theorem**: a prime `p` can be written as `p = a ^ 2 + a * b + b ^ 2`
for integers `a, b` if and only if `p = 3` or `p % 3 = 1`. -/
theorem prime_eq_sq_add_mul_add_sq_iff {p : ℕ} (hp : p.Prime) :
    (∃ a b : ℤ, (p : ℤ) = a ^ 2 + a * b + b ^ 2) ↔ p = 3 ∨ p % 3 = 1 := by
  constructor
  · rintro ⟨a, b, hab⟩
    rcases sq_add_mul_add_sq_mod_three a b with h0 | h1
    · have hp0 : p % 3 = 0 := by omega
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp0
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd).symm
    · exact Or.inr (by omega)
  · rintro (rfl | hp3)
    · exact ⟨1, 1, by norm_num⟩
    · obtain ⟨v, hv, h5⟩ := exists_fixedPoint_S5 hp hp3
      exact ⟨v.1.1, v.1.1 + v.1.2.2, (eq_sq_add_mul_add_sq_of_fixedPoint_S5 hp hv h5).2⟩

/-- Verification of the 16 prime representations `(p, a, b)` listed in the source table. -/
theorem table_primes_verified :
    ∀ entry ∈ ([(7, 1, 2), (13, 1, 3), (19, 2, 3), (31, 1, 5), (37, 3, 4), (43, 1, 6),
      (61, 4, 5), (67, 2, 7), (73, 1, 8), (79, 3, 7), (97, 3, 8), (103, 2, 9),
      (109, 5, 7), (127, 6, 7), (139, 3, 10), (151, 5, 9)] : List (ℕ × ℤ × ℤ)),
      entry.1.Prime ∧ entry.1 % 3 = 1 ∧
        (entry.1 : ℤ) = entry.2.1 ^ 2 + entry.2.1 * entry.2.2 + entry.2.2 ^ 2 := by
  intro entry h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Negative witness: `5` is not of the form `a ^ 2 + a * b + b ^ 2` for integers `a, b`. -/
theorem not_exists_sq_add_mul_add_sq_five :
    ¬ ∃ a b : ℤ, (5 : ℤ) = a ^ 2 + a * b + b ^ 2 := by
  have h := (prime_eq_sq_add_mul_add_sq_iff (by decide : Nat.Prime 5)).not.mpr (by decide)
  simpa using h

end Papers.arxiv_2511_19763
