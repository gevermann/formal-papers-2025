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

public import Papers.arxiv_2512_09655.Preliminaries

/-!
# Non-Binary Self-Dual Sequences and $m\text{-CCR}_n$ Enumeration

This module formalizes the $m\text{-CCR}_n$ register, unit-increment equivalence, and Burnside
enumeration and period decomposition results of Section IV of Tuvi Etzion, *"Binary and Non-Binary
Self-Dual Sequences and Maximum Period Single-Track Gray Codes"* (`arXiv:2512.09655v3`,
`ISIT_SD_Arxiv.tex`), under standard Lean axioms. The recursive $\mathbb{Z}_3$ and prime-$p$
Pascal constructions (Lemma 2 and Equation (1) of v3) live in
`Papers.arxiv_2512_09655.TernaryRecurrence` and
`Papers.arxiv_2512_09655.PrimePascalRecurrence`, and the Section V seed SDS, difference
sequence, Example 3, and $\mathbb{Z}_3$ component-splicing results live in
`Papers.arxiv_2512_09655.NonBinarySeedsAndStgc`.

## Main declarations

- `Papers.arxiv_2512_09655.mCcrRegister`, `Papers.arxiv_2512_09655.mCcrRegisterGen`,
  `Papers.arxiv_2512_09655.IsMCcrWord`, `Papers.arxiv_2512_09655.IsMCcrWordGen`,
  `Papers.arxiv_2512_09655.isMCcrWordEquivGen`, `Papers.arxiv_2512_09655.mCcrExtend`,
  `Papers.arxiv_2512_09655.mCcrExtendEquiv`, `Papers.arxiv_2512_09655.mCcrExtend_injective`,
  `Papers.arxiv_2512_09655.shiftE_iterate_mCcrExtend`,
  `Papers.arxiv_2512_09655.mCcrRegister_step_iterate_eq_self_iff`,
  `Papers.arxiv_2512_09655.mCcrRegister_feedback_step_iterate`,
  `Papers.arxiv_2512_09655.mCcrRegister_step_orbit_iff_necklace_eq`,
  `Papers.arxiv_2512_09655.MCcrSequence`, `Papers.arxiv_2512_09655.mCcrSeqCount`: the
  $m\text{-CCR}_n$ feedback shift register over $\mathbb{Z}_m$, its unit-increment equivalence,
  initial-state extension and orbit/output wiring to cyclic sequences, and sequence count.
- `Papers.arxiv_2512_09655.IsPrimitiveCanonicalSds`,
  `Papers.arxiv_2512_09655.PrimitiveCanonicalSdsNecklace`,
  `Papers.arxiv_2512_09655.canonicalSdsCount`,
  `Papers.arxiv_2512_09655.IsPrimitiveNonBinarySds`,
  `Papers.arxiv_2512_09655.PrimitiveNonBinarySdsNecklace`,
  `Papers.arxiv_2512_09655.nonBinarySdsCount`: canonical $+1$-step primitive non-binary
  self-dual sequences and general primitive non-binary self-dual sequences of period $d$.
- `Papers.arxiv_2512_09655.mCcrSeqCount_mul_eq_sum_coprime`,
  `Papers.arxiv_2512_09655.mCcrSeqCount_eq_nat_sum_coprime`,
  `Papers.arxiv_2512_09655.mCcrSeqCount_eq_rat_sum_coprime`,
  `Papers.arxiv_2512_09655.mCcrSeqCount_mul_eq_of_coprime_mod_eq_one`,
  `Papers.arxiv_2512_09655.mCcrSeqCount_pow_prime_mul_eq`,
  `Papers.arxiv_2512_09655.card_canonicalMCcrSequence_eq_sum_canonicalSdsCount`,
  `Papers.arxiv_2512_09655.primitiveCanonicalSdsNecklaceEquivMCcrFiberOfCoprime`,
  `Papers.arxiv_2512_09655.mCcrSeqCount_eq_sum_canonicalSdsCount_coprime`,
  `Papers.arxiv_2512_09655.mCcrSeqCount_pow_prime_eq_canonicalSdsCount`: general Burnside
  enumeration of $m\text{-CCR}_n$ sequences over all divisors $d \mid n$ with $\gcd(d, m) = 1$,
  general coprime period decomposition for all $m > 1, n > 0$, specialization to
  $d \equiv 1 \pmod m$ and prime powers $n = p^t$, and canonical $+1$-step period decomposition.
- `Papers.arxiv_2512_09655.mCcrSeqCount_three_two_counterexample`: counterexample at
  $m = 3, n = 2$ showing that `mCcrSeqCount 3 2 = 2` whereas the $d \equiv 1 \pmod 3$ sum evaluates
  to $9 / 6 = 3 / 2 \notin \mathbb{N}$ and the canonical $+1$-step period sum evaluates to $1$.

## Source correspondence

- Section IV of `ISIT_SD_Arxiv.tex` ($m\text{-CCR}_n$ definition): `mCcrRegister`,
  `mCcrRegisterGen`, `IsMCcrWord`, `IsMCcrWordGen`, `isMCcrWordEquivGen`, `mCcrExtendEquiv`,
  `mCcrExtend_injective`, `shiftE_iterate_mCcrExtend`, `mCcrRegister_step_iterate_eq_self_iff`,
  `mCcrRegister_feedback_step_iterate`, `mCcrRegister_step_orbit_iff_necklace_eq`.
- Section IV of `ISIT_SD_Arxiv.tex` ($m\text{-CCR}_n$ enumeration and period decomposition;
  appeared as Theorem 7 and Lemma 2 in v1 `ISIT_SD.tex`, commented out in v3 `ISIT_SD_Arxiv.tex`):
  `mCcrSeqCount_mul_eq_sum_coprime`, `mCcrSeqCount_eq_rat_sum_coprime`,
  `mCcrSeqCount_mul_eq_of_coprime_mod_eq_one`, `mCcrSeqCount_pow_prime_mul_eq`,
  `card_canonicalMCcrSequence_eq_sum_canonicalSdsCount`,
  `primitiveCanonicalSdsNecklaceEquivMCcrFiberOfCoprime`,
  `mCcrSeqCount_eq_sum_canonicalSdsCount_coprime`,
  `mCcrSeqCount_pow_prime_eq_canonicalSdsCount`, `mCcrSeqCount_three_two_counterexample`.

## Formalization notes

In `arXiv:2512.09655v1` (`ISIT_SD.tex`), Section IV stated a Theorem 7 claiming that the number of
sequences generated by $m\text{-CCR}_n$ is
$\frac{1}{mn} \sum_{d \mid n,\; d \equiv 1 \pmod m} \phi(d) \cdot m^{n/d}$, and a Lemma 2 claiming
that this count decomposes as
$\sum_{d \mid mn,\; d \nmid n,\; d \mid n - d / m} \mathrm{SD}_m(d)$.
Both statements are commented out in the v3 source `ISIT_SD_Arxiv.tex` (where Lemma 2 and Theorem 7
instead refer to the ternary period-$3^{n+1}$ recurrence and the non-binary STGC construction).
The index conditions $d \equiv 1 \pmod m$ and $d \mid n - d / m$ describe the cyclic sequences in
$m\text{-CCR}_n$ whose minimal period $d$ satisfies the canonical $+1$-step shift relation
$\mathbf{E}^{d/m} S = S + \mathbf{1}$. When $n$ has a divisor $c \mid n$ with $\gcd(c, m) = 1$
and $c \not\equiv 1 \pmod m$, a sequence of minimal period $d = m(n / c)$ satisfying
$\mathbf{E}^{d/m} S = S + \mathbf{r}$ with $c \cdot r \equiv 1 \pmod m$ ($r \neq 1$) also satisfies
$\mathbf{E}^n S = \mathbf{E}^{c \cdot (d/m)} S = S + \mathbf{1}$ and is therefore generated by
$m\text{-CCR}_n$. For example, when $m = 3$ and $n = 2$, the register $3\text{-CCR}_2$ generates
$3^2 = 9$ words forming `mCcrSeqCount 3 2 = 2` cyclic sequences ($[0, 0, 1, 1, 2, 2]$ of minimal
period $6$ and $[0, 2, 1, 0, 2, 1]$ of minimal period $3$), whereas the sum over
$d \equiv 1 \pmod 3$ gives $\frac{1}{6}(\phi(1) \cdot 3^2) = \frac{9}{6} = \frac{3}{2} \neq 2$ and
only the period-$6$ sequence satisfies $d \mid n - d / m$. Replacing $d \equiv 1 \pmod m$ by
$\gcd(d, m) = 1$ yields the general Burnside formula (`mCcrSeqCount_mul_eq_sum_coprime`), and
replacing $d \nmid n \wedge d \mid n - d / m$ by $m \mid d \wedge \gcd(mn / d, m) = 1$ yields the
general period decomposition for all $m > 1, n > 0$
(`mCcrSeqCount_eq_sum_canonicalSdsCount_coprime`), both of which coincide verbatim with the v1
formulas whenever every divisor of $n$ coprime to $m$ is congruent to $1 \pmod m$, including
$m = 2$ and the prime-power case $n = m^t$ used in Sections IV–V (`mCcrSeqCount_pow_prime_mul_eq`,
`mCcrSeqCount_pow_prime_eq_canonicalSdsCount`).
-/

@[expose] public section

namespace Papers.arxiv_2512_09655

open Finset
open scoped Necklace

/-! ### 1. The $m\text{-CCR}_n$ register and non-binary self-dual words -/

section MCcrRegisterAndWords

/-- The non-binary complemented cycling register $m\text{-CCR}_n$ of order `n` over `ZMod m`, with
feedback function $f(x_1, \ldots, x_n) = x_1 + 1$. -/
def mCcrRegister (m n : ℕ) [NeZero n] : FeedbackShiftRegister (ZMod m) n where
  feedback x := x ⟨0, NeZero.pos n⟩ + 1

theorem mCcrRegister_def (m n : ℕ) [NeZero n] :
    mCcrRegister m n = ⟨fun x ↦ x ⟨0, NeZero.pos n⟩ + 1⟩ :=
  rfl

@[simp, grind =]
theorem mCcrRegister_feedback {m n : ℕ} [NeZero n] (x : Fin n → ZMod m) :
    (mCcrRegister m n).feedback x = x ⟨0, NeZero.pos n⟩ + 1 :=
  rfl

/-- The generalized cycling register over `ZMod m` of order `n` with constant feedback increment
$f(x_1, \ldots, x_n) = x_1 + r$. -/
def mCcrRegisterGen (m n : ℕ) [NeZero n] (r : ZMod m) : FeedbackShiftRegister (ZMod m) n where
  feedback x := x ⟨0, NeZero.pos n⟩ + r

theorem mCcrRegisterGen_def (m n : ℕ) [NeZero n] (r : ZMod m) :
    mCcrRegisterGen m n r = ⟨fun x ↦ x ⟨0, NeZero.pos n⟩ + r⟩ :=
  rfl

@[simp, grind =]
theorem mCcrRegisterGen_feedback {m n : ℕ} [NeZero n] (r : ZMod m) (x : Fin n → ZMod m) :
    (mCcrRegisterGen m n r).feedback x = x ⟨0, NeZero.pos n⟩ + r :=
  rfl

/-- A word `s : Fin (m * n) → ZMod m` is generated by $m\text{-CCR}_n$ (`IsMCcrWord m s`) if
shifting by `n` positions adds `1` modulo `m` to every coordinate:
$\mathbf{E}^n S = S + \mathbf{1}$. -/
def IsMCcrWord (m : ℕ) {n : ℕ} (s : Fin (m * n) → ZMod m) : Prop :=
  (shiftE^[n]) s = s + constWord (m * n) 1

@[simp, grind =]
theorem isMCcrWord_iff {m n : ℕ} {s : Fin (m * n) → ZMod m} :
    IsMCcrWord m s ↔ (shiftE^[n]) s = s + constWord (m * n) 1 :=
  Iff.rfl

instance instDecidablePredIsMCcrWord {m n : ℕ} : DecidablePred (IsMCcrWord m (n := n)) :=
  fun s ↦ inferInstanceAs (Decidable ((shiftE^[n]) s = s + constWord (m * n) 1))

/-- A word `s : Fin (m * n) → ZMod m` is generated by the generalized $+r$ cycling register
(`IsMCcrWordGen m r s`) if $\mathbf{E}^n S = S + \mathbf{r}$. -/
def IsMCcrWordGen (m : ℕ) {n : ℕ} (r : ZMod m) (s : Fin (m * n) → ZMod m) : Prop :=
  (shiftE^[n]) s = s + constWord (m * n) r

@[simp, grind =]
theorem isMCcrWordGen_iff {m n : ℕ} {r : ZMod m} {s : Fin (m * n) → ZMod m} :
    IsMCcrWordGen m r s ↔ (shiftE^[n]) s = s + constWord (m * n) r :=
  Iff.rfl

/-- When `r` is a unit in `(ZMod m)ˣ` ($\gcd(r, m) = 1$), pointwise multiplication by `r` gives an
equivariant bijection between $m\text{-CCR}_n$ words with increment `1` and words with increment
`r`. -/
def isMCcrWordEquivGen (m n : ℕ) (r : (ZMod m)ˣ) :
    {s : Fin (m * n) → ZMod m // IsMCcrWord m s} ≃
      {s : Fin (m * n) → ZMod m // IsMCcrWordGen m (r : ZMod m) s} where
  toFun s :=
    ⟨fun i ↦ (r : ZMod m) * s.1 i, by
      rw [isMCcrWordGen_iff]
      ext i
      have hi := congrFun s.2 i
      rw [shiftE_iterate_apply] at hi ⊢
      simp only [Pi.add_apply, constWord_apply] at hi ⊢
      rw [hi, mul_add, mul_one]⟩
  invFun s :=
    ⟨fun i ↦ ((r⁻¹ : (ZMod m)ˣ) : ZMod m) * s.1 i, by
      rw [isMCcrWord_iff]
      ext i
      have hi := congrFun s.2 i
      rw [shiftE_iterate_apply] at hi ⊢
      simp only [Pi.add_apply, constWord_apply] at hi ⊢
      rw [hi, mul_add, Units.inv_mul]⟩
  left_inv s := Subtype.ext <| funext fun i ↦ by
    dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv s := Subtype.ext <| funext fun i ↦ by
    dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]

/-- `IsMCcrWord` is preserved under `shiftE`. -/
theorem IsMCcrWord.shiftE {m n : ℕ} {s : Fin (m * n) → ZMod m} (hs : IsMCcrWord m s) :
    IsMCcrWord m (Papers.arxiv_2512_09655.shiftE s) := by
  rw [isMCcrWord_iff, shiftE_iterate_shiftE, hs,
    ← Function.iterate_one Papers.arxiv_2512_09655.shiftE, shiftE_iterate_add,
    Function.iterate_one, shiftE_constWord]

/-- `IsMCcrWord` is preserved under `shiftE^[k]`. -/
theorem IsMCcrWord.shiftE_iterate {m n : ℕ} (k : ℕ) {s : Fin (m * n) → ZMod m}
    (hs : IsMCcrWord m s) :
    IsMCcrWord m ((Papers.arxiv_2512_09655.shiftE^[k]) s) := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.shiftE

/-- `IsMCcrWord` is preserved under `wordRotate (m * n) k`. -/
theorem IsMCcrWord.wordRotate {m n : ℕ} (k : ℕ) {s : Fin (m * n) → ZMod m}
    (hs : IsMCcrWord m s) :
    IsMCcrWord m (_root_.wordRotate (m * n) k s) := by
  rw [isMCcrWord_iff]
  apply (shiftE_iterate_bijective k).injective
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    shiftE_iterate_wordRotate, hs, shiftE_iterate_add, shiftE_iterate_wordRotate,
    shiftE_iterate_constWord]

/-- If `IsMCcrWord m s`, then shifting `s` by `q * n` positions adds `(q : ZMod m)` to every
coordinate. -/
theorem IsMCcrWord.shiftE_iterate_mul {m n : ℕ} {s : Fin (m * n) → ZMod m}
    (hs : IsMCcrWord m s) (q : ℕ) :
    (Papers.arxiv_2512_09655.shiftE^[q * n]) s = s + constWord (m * n) (q : ZMod m) := by
  induction q with
  | zero => ext i; simp
  | succ q ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hs, shiftE_iterate_add, ih,
      shiftE_iterate_constWord]
    ext i; simp only [Pi.add_apply, constWord_apply, Nat.cast_succ, add_assoc]

/-- The $m\text{-CCR}_n$ extension map sending an initial state $X \in \mathbb{Z}_m^n$ to the
length-$mn$ word $[X, X+\mathbf{1}, \ldots, X+\mathbf{m-1}] \in \mathbb{Z}_m^{mn}$. -/
def mCcrExtend {m n : ℕ} (x : Fin n → ZMod m) : Fin (m * n) → ZMod m :=
  fun i ↦
    x ⟨i.1 % n, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact False.elim (by simpa using i.2)
      · exact hn)⟩ +
    ((i.1 / n : ℕ) : ZMod m)

@[simp, grind =]
theorem mCcrExtend_apply {m n : ℕ} (x : Fin n → ZMod m) (i : Fin (m * n)) :
    mCcrExtend x i =
      x ⟨i.1 % n, Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact False.elim (by simpa using i.2)
        · exact hn)⟩ +
      ((i.1 / n : ℕ) : ZMod m) :=
  rfl

/-- Helper lifting `w : Fin h → ZMod m` to `ℕ → ZMod m` with step increment `r` every `h`
positions. -/
def mCcrPeriodicLift {m h : ℕ} (hh : 0 < h) (r : ZMod m) (w : Fin h → ZMod m) (a : ℕ) : ZMod m :=
  w ⟨a % h, Nat.mod_lt _ hh⟩ + ((a / h : ℕ) : ZMod m) * r

theorem mCcrPeriodicLift_add_mul {m h : ℕ} (hh : 0 < h) (r : ZMod m) (w : Fin h → ZMod m)
    (a c : ℕ) :
    mCcrPeriodicLift hh r w (a + c * h) = mCcrPeriodicLift hh r w a + (c : ZMod m) * r := by
  dsimp only [mCcrPeriodicLift]
  simp only [Nat.add_mul_mod_self_right, Nat.add_mul_div_right a c hh, Nat.cast_add]
  ring

theorem mCcrPeriodicLift_mod_of_dvd {m h N : ℕ} (hh : 0 < h) (hdvd : m * h ∣ N) (r : ZMod m)
    (w : Fin h → ZMod m) (a : ℕ) :
    mCcrPeriodicLift hh r w (a % N) = mCcrPeriodicLift hh r w a := by
  obtain ⟨k, hk⟩ := hdvd
  conv_rhs => rw [← Nat.mod_add_div a N]
  have hrew : a % N + N * (a / N) = a % N + (m * k * (a / N)) * h := by rw [hk]; ring
  rw [hrew, mCcrPeriodicLift_add_mul]
  simp

/-- For every `x : Fin n → ZMod m`, `mCcrExtend x` satisfies `IsMCcrWord m`. -/
theorem isMCcrWord_mCcrExtend {m n : ℕ} [NeZero m] (x : Fin n → ZMod m) :
    IsMCcrWord m (mCcrExtend x) := by
  have hm : 0 < m := NeZero.pos m
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 ⟨i.1, by simpa using i.2⟩
  · have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
    ext i
    rw [shiftE_iterate_apply_val, Pi.add_apply, constWord_apply]
    have hlift : ∀ j : Fin (m * n), mCcrExtend x j = mCcrPeriodicLift hn 1 x j.1 := fun j ↦ by
      simp [mCcrExtend_apply, mCcrPeriodicLift]
    rw [hlift, hlift]
    dsimp only
    rw [mCcrPeriodicLift_mod_of_dvd hn (dvd_refl (m * n)),
      show i.1 + n = i.1 + 1 * n by omega, mCcrPeriodicLift_add_mul]
    simp

/-- Canonical equivalence between initial states `Fin n → ZMod m` of $m\text{-CCR}_n$ and
$m\text{-CCR}_n$-generated words `{s : Fin (m * n) → ZMod m // IsMCcrWord m s}`. -/
def mCcrExtendEquiv (m n : ℕ) [NeZero m] :
    (Fin n → ZMod m) ≃ {s : Fin (m * n) → ZMod m // IsMCcrWord m s} where
  toFun x := ⟨mCcrExtend x, isMCcrWord_mCcrExtend x⟩
  invFun s i := s.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left n (NeZero.pos m))⟩
  left_inv x := by
    ext i
    simp [mCcrExtend_apply, Nat.mod_eq_of_lt i.2, Nat.div_eq_of_lt i.2]
  right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| funext fun i ↦ by
    have hm : 0 < m := NeZero.pos m
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact False.elim (by simpa using i.2)
      · exact h
    have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
    dsimp only [mCcrExtend_apply]
    have hmul := congrFun (hs.shiftE_iterate_mul (i.1 / n))
      ⟨i.1 % n, Nat.lt_of_lt_of_le (Nat.mod_lt _ hn) (Nat.le_mul_of_pos_left n hm)⟩
    rw [shiftE_iterate_apply_val, Pi.add_apply, constWord_apply] at hmul
    rw [← hmul]
    congr 1; ext; dsimp
    rw [Nat.mod_add_div', Nat.mod_eq_of_lt i.2]

/-- `mCcrExtend` is injective when `m ≠ 0`. -/
theorem mCcrExtend_injective {m n : ℕ} [NeZero m] :
    Function.Injective (mCcrExtend (m := m) (n := n)) := by
  intro x y h
  have heq : mCcrExtendEquiv m n x = mCcrExtendEquiv m n y := Subtype.ext h
  exact (mCcrExtendEquiv m n).injective heq

/-- Two `IsMCcrWord m` sequences are equal iff they agree on their first `n` coordinates. -/
theorem IsMCcrWord.ext_prefix {m n : ℕ} [NeZero m] {s₁ s₂ : Fin (m * n) → ZMod m}
    (hs₁ : IsMCcrWord m s₁) (hs₂ : IsMCcrWord m s₂)
    (h : ∀ i : Fin n,
      s₁ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left n (NeZero.pos m))⟩ =
      s₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left n (NeZero.pos m))⟩) :
    s₁ = s₂ := by
  have heq : (⟨s₁, hs₁⟩ : {s // IsMCcrWord m s}) = ⟨s₂, hs₂⟩ :=
    (mCcrExtendEquiv m n).symm.injective (funext h)
  exact congrArg Subtype.val heq

/-- `mCcrExtend` intertwines the $m\text{-CCR}_n$ register step `(mCcrRegister m n).step` with
`shiftE`. -/
theorem shiftE_mCcrExtend {m n : ℕ} [NeZero m] [NeZero n] (x : Fin n → ZMod m) :
    shiftE (mCcrExtend x) = mCcrExtend ((mCcrRegister m n).step x) := by
  have hm : 0 < m := NeZero.pos m
  have hn : 0 < n := NeZero.pos n
  have : NeZero (m * n) := ⟨(Nat.mul_pos hm hn).ne'⟩
  refine (isMCcrWord_mCcrExtend x).shiftE.ext_prefix (isMCcrWord_mCcrExtend _) fun i ↦ ?_
  rw [shiftE_apply_val, mCcrExtend_apply, mCcrExtend_apply]
  simp only [Nat.mod_eq_of_lt i.2, Nat.div_eq_of_lt i.2, Nat.cast_zero, add_zero,
    FeedbackShiftRegister.step_apply, mCcrRegister_feedback]
  rcases eq_or_lt_of_le (show i.1 + 1 ≤ n by omega) with hi1 | hi1
  · have hnot : ¬ i.1 + 1 < n := by omega
    simp only [hnot, ↓reduceDIte]
    rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm1
    · exact Subsingleton.elim _ _
    · have hmod : (i.1 + 1) % (m * n) = n := by
        rw [hi1]; exact Nat.mod_eq_of_lt (by nlinarith)
      simp [hmod, Nat.div_self hn]
  · have hmod : (i.1 + 1) % (m * n) = i.1 + 1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi1 (Nat.le_mul_of_pos_left n hm))
    simp [hi1, hmod, Nat.mod_eq_of_lt hi1, Nat.div_eq_of_lt hi1]

/-- Iterating `shiftE` on `mCcrExtend x` corresponds to iterating `(mCcrRegister m n).step` on
`x`. -/
theorem shiftE_iterate_mCcrExtend {m n : ℕ} [NeZero m] [NeZero n] (k : ℕ) (x : Fin n → ZMod m) :
    (shiftE^[k]) (mCcrExtend x) = mCcrExtend (((mCcrRegister m n).step^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, shiftE_mCcrExtend]

/-- The $m\text{-CCR}_n$ register returns to its initial state `x` after `k` steps iff
`seqPeriod (mCcrExtend x) ∣ k`. -/
theorem mCcrRegister_step_iterate_eq_self_iff {m n : ℕ} [NeZero m] [NeZero n] (k : ℕ)
    (x : Fin n → ZMod m) :
    ((mCcrRegister m n).step^[k]) x = x ↔ seqPeriod (mCcrExtend x) ∣ k := by
  have hmn : 0 < m * n := Nat.mul_pos (NeZero.pos m) (NeZero.pos n)
  rw [seqPeriod_dvd_iff hmn, shiftE_iterate_mCcrExtend, mCcrExtend_injective.eq_iff]

/-- The consecutive feedback outputs of $m\text{-CCR}_n$ starting from initial state `x` form the
cyclic shift `(shiftE^[n]) (mCcrExtend x)` of the generated word `mCcrExtend x`. -/
theorem mCcrRegister_feedback_step_iterate {m n : ℕ} [NeZero m] [NeZero n] (k : ℕ)
    (x : Fin n → ZMod m) :
    (mCcrRegister m n).feedback (((mCcrRegister m n).step^[k]) x) =
      (shiftE^[n]) (mCcrExtend x)
        ⟨k % (m * n), Nat.mod_lt _ (Nat.mul_pos (NeZero.pos m) (NeZero.pos n))⟩ := by
  have hm : 0 < m := NeZero.pos m
  have hn : 0 < n := NeZero.pos n
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have : NeZero (m * n) := ⟨hmn.ne'⟩
  rw [mCcrRegister_feedback, isMCcrWord_mCcrExtend, Pi.add_apply, constWord_apply]
  have h0 := congrFun (shiftE_iterate_mCcrExtend k x) ⟨0, hmn⟩
  rw [shiftE_iterate_apply_val, zero_add] at h0
  have h0' : mCcrExtend (((mCcrRegister m n).step^[k]) x) ⟨0, hmn⟩ =
      (((mCcrRegister m n).step^[k]) x) ⟨0, hn⟩ := by
    simp [mCcrExtend_apply]
  rw [← h0', ← h0]

/-- Two initial states `x, y : Fin n → ZMod m` lie on the same $m\text{-CCR}_n$ transition cycle
if and only if `mCcrExtend x` and `mCcrExtend y` define the same cyclic sequence in
`MCcrSequence m n`. -/
theorem mCcrRegister_step_orbit_iff_necklace_eq {m n : ℕ} [NeZero m] [NeZero n]
    (x y : Fin n → ZMod m) :
    (∃ k : ℕ, ((mCcrRegister m n).step^[k]) x = y) ↔
      Necklace.mk (mCcrExtend x) = Necklace.mk (mCcrExtend y) := by
  rw [necklace_mk_eq_mk_iff_exists_shiftE]
  refine exists_congr fun k ↦ ?_
  rw [shiftE_iterate_mCcrExtend, mCcrExtend_injective.eq_iff]

/-- Lift of `IsMCcrWord m` to cyclic equivalence classes in `Necklace (ZMod m) (m * n)`. -/
def NecklaceIsMCcr (m : ℕ) {n : ℕ} (q : Necklace (ZMod m) (m * n)) : Prop :=
  Quotient.liftOn q (IsMCcrWord m) fun _ _ ⟨k, hk⟩ ↦
    propext ⟨fun hu ↦ hk ▸ hu.wordRotate k, fun hv ↦ by
      obtain ⟨r, hr⟩ := (necklaceSetoid (ZMod m) (m * n)).iseqv.symm ⟨k, hk⟩
      exact hr ▸ hv.wordRotate r⟩

@[simp, grind =]
theorem necklaceIsMCcr_mk {m n : ℕ} (s : Fin (m * n) → ZMod m) :
    NecklaceIsMCcr m (Necklace.mk s) ↔ IsMCcrWord m s :=
  Iff.rfl

/-- The type of cyclic sequences generated by $m\text{-CCR}_n$, i.e., necklace equivalence classes
in `Necklace (ZMod m) (m * n)` satisfying `IsMCcrWord m`. -/
def MCcrSequence (m n : ℕ) : Type :=
  {q : Necklace (ZMod m) (m * n) // NecklaceIsMCcr m q}

noncomputable instance instFintypeMCcrSequence (m n : ℕ) [NeZero m] :
    Fintype (MCcrSequence m n) := by
  classical
  dsimp [MCcrSequence]
  infer_instance

/-- The number of cyclic sequences generated by $m\text{-CCR}_n$. -/
noncomputable def mCcrSeqCount (m n : ℕ) [NeZero m] : ℕ :=
  Fintype.card (MCcrSequence m n)

theorem mCcrSeqCount_def (m n : ℕ) [NeZero m] :
    mCcrSeqCount m n = Fintype.card (MCcrSequence m n) :=
  rfl

end MCcrRegisterAndWords

/-! ### 2. Canonical and general non-binary SDSs, $m\text{-CCR}_n$ enumeration, and $m=3, n=2$ -/

section EnumerationAndPeriodDecomposition

/-- A length-`d` word `s : Fin d → ZMod m` is a **canonical primitive non-binary self-dual
sequence** of period `d` if `m ∣ d`, `s` has full minimal period `d`, and shifting by `d / m`
adds `1` modulo `m`: $\mathbf{E}^{d/m} S = S + \mathbf{1}$. -/
def IsPrimitiveCanonicalSds (m : ℕ) {d : ℕ} (s : Fin d → ZMod m) : Prop :=
  m ∣ d ∧ HasFullPeriod s ∧ (shiftE^[d / m]) s = s + constWord d 1

@[simp, grind =]
theorem isPrimitiveCanonicalSds_iff {m d : ℕ} {s : Fin d → ZMod m} :
    IsPrimitiveCanonicalSds m s ↔
      m ∣ d ∧ HasFullPeriod s ∧ (shiftE^[d / m]) s = s + constWord d 1 :=
  Iff.rfl

theorem IsPrimitiveCanonicalSds.wordRotate {m d : ℕ} (k : ℕ) {s : Fin d → ZMod m}
    (hs : IsPrimitiveCanonicalSds m s) :
    IsPrimitiveCanonicalSds m (_root_.wordRotate d k s) := by
  refine ⟨hs.1, (hasFullPeriod_wordRotate k s).mpr hs.2.1, ?_⟩
  apply (shiftE_iterate_bijective k).injective
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    shiftE_iterate_wordRotate, hs.2.2, shiftE_iterate_add, shiftE_iterate_wordRotate,
    shiftE_iterate_constWord]

/-- Lift of `IsPrimitiveCanonicalSds m` to `Necklace (ZMod m) d`. -/
def NecklaceIsPrimitiveCanonicalSds (m : ℕ) {d : ℕ} (q : Necklace (ZMod m) d) : Prop :=
  Quotient.liftOn q (IsPrimitiveCanonicalSds m) fun _ _ ⟨k, hk⟩ ↦
    propext ⟨fun hu ↦ hk ▸ hu.wordRotate k, fun hv ↦ by
      obtain ⟨r, hr⟩ := (necklaceSetoid (ZMod m) d).iseqv.symm ⟨k, hk⟩
      exact hr ▸ hv.wordRotate r⟩

@[simp, grind =]
theorem necklaceIsPrimitiveCanonicalSds_mk {m d : ℕ} (s : Fin d → ZMod m) :
    NecklaceIsPrimitiveCanonicalSds m (Necklace.mk s) ↔ IsPrimitiveCanonicalSds m s :=
  Iff.rfl

/-- The type of canonical $+1$-step primitive non-binary self-dual cyclic sequences of period `d`
over `ZMod m`. -/
def PrimitiveCanonicalSdsNecklace (m d : ℕ) : Type :=
  {q : Necklace (ZMod m) d // NecklaceIsPrimitiveCanonicalSds m q}

noncomputable instance instFintypePrimitiveCanonicalSdsNecklace (m d : ℕ) [NeZero m] :
    Fintype (PrimitiveCanonicalSdsNecklace m d) := by
  classical
  dsimp [PrimitiveCanonicalSdsNecklace]
  infer_instance

/-- The number of canonical $+1$-step primitive non-binary self-dual cyclic sequences of minimal
period `d` over `ZMod m`. -/
noncomputable def canonicalSdsCount (m d : ℕ) [NeZero m] : ℕ :=
  Fintype.card (PrimitiveCanonicalSdsNecklace m d)

theorem canonicalSdsCount_def (m d : ℕ) [NeZero m] :
    canonicalSdsCount m d = Fintype.card (PrimitiveCanonicalSdsNecklace m d) :=
  rfl

/-- A length-`d` word `s : Fin d → ZMod m` is a **general primitive non-binary self-dual sequence**
of period `d` if it has full minimal period `d` and is invariant under adding `1` modulo `m` at
some shift `k`: $\exists k,\; \mathbf{E}^k S = S + \mathbf{1}$. -/
def IsPrimitiveNonBinarySds (m : ℕ) {d : ℕ} (s : Fin d → ZMod m) : Prop :=
  HasFullPeriod s ∧ ∃ k : ℕ, (shiftE^[k]) s = s + constWord d 1

@[simp, grind =]
theorem isPrimitiveNonBinarySds_iff {m d : ℕ} {s : Fin d → ZMod m} :
    IsPrimitiveNonBinarySds m s ↔
      HasFullPeriod s ∧ ∃ k : ℕ, (shiftE^[k]) s = s + constWord d 1 :=
  Iff.rfl

theorem IsPrimitiveCanonicalSds.isPrimitiveNonBinarySds {m d : ℕ} {s : Fin d → ZMod m}
    (hs : IsPrimitiveCanonicalSds m s) : IsPrimitiveNonBinarySds m s :=
  ⟨hs.2.1, d / m, hs.2.2⟩

theorem IsPrimitiveNonBinarySds.wordRotate {m d : ℕ} (r : ℕ) {s : Fin d → ZMod m}
    (hs : IsPrimitiveNonBinarySds m s) :
    IsPrimitiveNonBinarySds m (_root_.wordRotate d r s) := by
  obtain ⟨hfull, k, hk⟩ := hs
  refine ⟨(hasFullPeriod_wordRotate r s).mpr hfull, k, ?_⟩
  apply (shiftE_iterate_bijective r).injective
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply,
    shiftE_iterate_wordRotate, hk, shiftE_iterate_add, shiftE_iterate_wordRotate,
    shiftE_iterate_constWord]

/-- Lift of `IsPrimitiveNonBinarySds m` to `Necklace (ZMod m) d`. -/
def NecklaceIsPrimitiveNonBinarySds (m : ℕ) {d : ℕ} (q : Necklace (ZMod m) d) : Prop :=
  Quotient.liftOn q (IsPrimitiveNonBinarySds m) fun _ _ ⟨k, hk⟩ ↦
    propext ⟨fun hu ↦ hk ▸ hu.wordRotate k, fun hv ↦ by
      obtain ⟨r, hr⟩ := (necklaceSetoid (ZMod m) d).iseqv.symm ⟨k, hk⟩
      exact hr ▸ hv.wordRotate r⟩

/-- The type of general primitive non-binary self-dual cyclic sequences of period `d` over
`ZMod m`. -/
def PrimitiveNonBinarySdsNecklace (m d : ℕ) : Type :=
  {q : Necklace (ZMod m) d // NecklaceIsPrimitiveNonBinarySds m q}

noncomputable instance instFintypePrimitiveNonBinarySdsNecklace (m d : ℕ) [NeZero m] :
    Fintype (PrimitiveNonBinarySdsNecklace m d) := by
  classical
  dsimp [PrimitiveNonBinarySdsNecklace]
  infer_instance

/-- The number of general primitive non-binary self-dual cyclic sequences of minimal period `d`
over `ZMod m`. -/
noncomputable def nonBinarySdsCount (m d : ℕ) [NeZero m] : ℕ :=
  Fintype.card (PrimitiveNonBinarySdsNecklace m d)

/-- Group action of `Multiplicative (ZMod (m * n))` on
`{s : Fin (m * n) → ZMod m // IsMCcrWord m s}` by cyclic word rotation. -/
@[instance_reducible]
def mCcrWordMulAction (m n : ℕ) [NeZero m] [NeZero n] :
    MulAction (Multiplicative (ZMod (m * n))) {s : Fin (m * n) → ZMod m // IsMCcrWord m s} where
  smul g s := ⟨wordRotate (m * n) g.toAdd.val s.1, s.2.wordRotate g.toAdd.val⟩
  one_smul s := Subtype.ext (one_smul (Multiplicative (ZMod (m * n))) s.1)
  mul_smul g₁ g₂ s := Subtype.ext (mul_smul g₁ g₂ s.1)

attribute [local instance] mCcrWordMulAction

@[simp]
theorem mCcrWordMulAction_ofAdd_smul_val {m n : ℕ} [NeZero m] [NeZero n] (x : ZMod (m * n))
    (s : {s : Fin (m * n) → ZMod m // IsMCcrWord m s}) :
    (Multiplicative.ofAdd x • s).1 = wordRotate (m * n) x.val s.1 :=
  rfl

/-- Map from the orbit quotient of `{s : Fin (m * n) → ZMod m // IsMCcrWord m s}` under
`Multiplicative (ZMod (m * n))` to `MCcrSequence m n`. -/
def mCcrOrbitToSequence (m n : ℕ) [NeZero m] [NeZero n] :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod (m * n)))
      {s : Fin (m * n) → ZMod m // IsMCcrWord m s} → MCcrSequence m n :=
  Quotient.lift (fun s : {s // IsMCcrWord m s} ↦ (⟨Necklace.mk s.1, s.2⟩ : MCcrSequence m n))
    fun a b hab ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hab
      apply Subtype.ext
      dsimp only
      have hval : wordRotate (m * n) g.toAdd.val b.1 = a.1 := congrArg Subtype.val hg
      rw [← hval, Necklace.mk_wordRotate]

/-- The orbit quotient of `{s : Fin (m * n) → ZMod m // IsMCcrWord m s}` under
`Multiplicative (ZMod (m * n))` is canonically equivalent to `MCcrSequence m n`. -/
noncomputable def mCcrSequenceEquivOrbitQuotient (m n : ℕ) [NeZero m] [NeZero n] :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod (m * n)))
      {s : Fin (m * n) → ZMod m // IsMCcrWord m s} ≃ MCcrSequence m n := by
  refine Equiv.ofBijective (mCcrOrbitToSequence m n) ⟨?_, ?_⟩
  · intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective q₁
    obtain ⟨b, rfl⟩ := Quotient.mk_surjective q₂
    have hmk : Necklace.mk a.1 = Necklace.mk b.1 := congrArg Subtype.val h
    obtain ⟨k, hk⟩ := Necklace.mk_eq_mk_iff.mp hmk
    obtain ⟨r, hr⟩ := (necklaceSetoid (ZMod m) (m * n)).iseqv.symm ⟨k, hk⟩
    apply Quotient.sound
    change MulAction.orbitRel (Multiplicative (ZMod (m * n)))
      {s : Fin (m * n) → ZMod m // IsMCcrWord m s} a b
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨Multiplicative.ofAdd (r : ZMod (m * n)), Subtype.ext ?_⟩
    rw [mCcrWordMulAction_ofAdd_smul_val, ZMod.val_natCast, wordRotate_mod, hr]
  · rintro ⟨q, hq⟩
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    exact ⟨Quotient.mk _ ⟨s, hq⟩, rfl⟩

/-- If `s : Fin (m * n) → ZMod m` satisfies `IsMCcrWord m s` and is periodic with period `g ∣ m * n`
(`0 < m`, `0 < n`), then `d := (m * n) / g` divides `n`, `Nat.Coprime d m`, and `g = m * (n / d)`.
-/
theorem dvd_and_coprime_of_isMCcrWord_and_shiftE_eq_self {m n g : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hg_dvd : g ∣ m * n) {s : Fin (m * n) → ZMod m} (hs : IsMCcrWord m s)
    (hfix : (shiftE^[g]) s = s) :
    (m * n) / g ∣ n ∧ Nat.Coprime ((m * n) / g) m ∧ g = m * (n / ((m * n) / g)) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hmn
  set h := Nat.gcd g n
  have hh_pos : 0 < h := Nat.gcd_pos_of_pos_left n hg_pos
  set q := g / h
  set c := n / h
  have hg_eq : q * h = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g n)
  have hn_eq : c * h = n := Nat.div_mul_cancel (Nat.gcd_dvd_right g n)
  have hcop_qc : Nat.Coprime q c := Nat.coprime_div_gcd_div_gcd hh_pos
  have hqn : q * n = g * c := by
    calc
      q * n = q * (c * h) := by rw [← hn_eq]
      _ = (q * h) * c := by ring
      _ = g * c := by rw [hg_eq]
  have hfix_qn : (shiftE^[q * n]) s = s := hqn ▸ iterate_mul_eq_self hfix c
  have hccr_qn := hs.shiftE_iterate_mul q
  rw [hfix_qn] at hccr_qn
  have h0 := congrFun hccr_qn ⟨0, hmn⟩
  simp only [Pi.add_apply, constWord_apply] at h0
  have hq0 : (q : ZMod m) = 0 := by simpa using h0.symm
  have hm_dvd_q : m ∣ q := (ZMod.natCast_eq_zero_iff q m).mp hq0
  have hq_dvd_mc : q ∣ m * c := by
    obtain ⟨d, hd⟩ := hg_dvd
    have hmul : (q * d) * h = (m * c) * h := by
      calc
        (q * d) * h = (q * h) * d := by ring
        _ = g * d := by rw [hg_eq]
        _ = m * n := hd.symm
        _ = m * (c * h) := by rw [← hn_eq]
        _ = (m * c) * h := by ring
    exact ⟨d, (Nat.mul_left_inj hh_pos.ne').mp hmul.symm⟩
  have hq_eq_m : q = m := Nat.dvd_antisymm (hcop_qc.dvd_of_dvd_mul_right hq_dvd_mc) hm_dvd_q
  have hg_mh : g = m * h := by rw [← hg_eq, hq_eq_m]
  have hmn_gc : m * n = g * c := by
    calc
      m * n = m * (c * h) := by rw [← hn_eq]
      _ = (m * h) * c := by ring
      _ = g * c := by rw [← hg_mh]
  have hd_eq_c : (m * n) / g = c := by rw [hmn_gc, Nat.mul_div_cancel_left c hg_pos]
  rw [hd_eq_c]
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_right g n)) hh_pos
  have hnd_eq_h : n / c = h := by rw [← hn_eq, Nat.mul_div_cancel_left h hc_pos]
  refine ⟨⟨h, by rw [← hn_eq]⟩, hq_eq_m ▸ hcop_qc.symm, by rw [hnd_eq_h, hg_mh]⟩

private lemma card_fixedBy_mCcrWord_eq_zero_of_not {m n : ℕ} [NeZero m] [NeZero n] {k : ℕ}
    (hnot : ¬ ((m * n) / Nat.gcd (m * n) k ∣ n ∧
      Nat.Coprime ((m * n) / Nat.gcd (m * n) k) m))
    [Fintype (MulAction.fixedBy {s : Fin (m * n) → ZMod m // IsMCcrWord m s}
      (Multiplicative.ofAdd (k : ZMod (m * n))))] :
    Fintype.card (MulAction.fixedBy {s : Fin (m * n) → ZMod m // IsMCcrWord m s}
      (Multiplicative.ofAdd (k : ZMod (m * n)))) = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun ⟨⟨s, hs⟩, hfix⟩ ↦ ?_⟩
  have hrot : wordRotate (m * n) (k : ZMod (m * n)).val s = s := congrArg Subtype.val hfix
  rw [ZMod.val_natCast, wordRotate_mod, ← shiftE_iterate_eq_self_iff_wordRotate] at hrot
  have hgcd : (shiftE^[Nat.gcd (m * n) k]) s = s :=
    iterate_gcd_eq_self (shiftE_iterate_self s) hrot
  have hprops := dvd_and_coprime_of_isMCcrWord_and_shiftE_eq_self (NeZero.pos m) (NeZero.pos n)
    (Nat.gcd_dvd_left (m * n) k) hs hgcd
  exact hnot ⟨hprops.1, hprops.2.1⟩

private def fixedByMCcrWordEquivOfDvdCoprime {m n : ℕ} [NeZero m] [NeZero n] {k : ℕ}
    (hd : (m * n) / Nat.gcd (m * n) k ∣ n ∧
      Nat.Coprime ((m * n) / Nat.gcd (m * n) k) m) :
    MulAction.fixedBy {s : Fin (m * n) → ZMod m // IsMCcrWord m s}
      (Multiplicative.ofAdd (k : ZMod (m * n))) ≃
      (Fin (n / ((m * n) / Nat.gcd (m * n) k)) → ZMod m) := by
  have hm : 0 < m := NeZero.pos m
  have hn : 0 < n := NeZero.pos n
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  set g := Nat.gcd (m * n) k
  have hg_dvd : g ∣ m * n := Nat.gcd_dvd_left (m * n) k
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd hmn
  set d := (m * n) / g
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hmn hg_dvd) hg_pos
  set h := n / d
  have hhd : h * d = n := Nat.div_mul_cancel hd.1
  have hh_pos : 0 < h := Nat.div_pos (Nat.le_of_dvd hn hd.1) hd_pos
  have hh_le_mn : h ≤ m * n :=
    le_trans (Nat.div_le_self n d) (Nat.le_mul_of_pos_left n hm)
  have hg_eq : g = m * h := by
    have h1 : g * d = m * n := Nat.mul_div_cancel' hg_dvd
    have h2 : (m * h) * d = m * n := by
      calc
        (m * h) * d = m * (h * d) := by ring
        _ = m * n := by rw [hhd]
    exact (Nat.mul_left_inj hd_pos.ne').mp (h1.trans h2.symm)
  set r : ZMod m := (d : ZMod m)⁻¹
  have hdr : (d : ZMod m) * r = 1 := ZMod.coe_mul_inv_eq_one d hd.2
  refine
    { toFun := fun s j ↦ s.1.1 ⟨j.1, Nat.lt_of_lt_of_le j.2 hh_le_mn⟩
      invFun := fun w ↦
        ⟨⟨fun i ↦ mCcrPeriodicLift hh_pos r w i.1, by
            rw [isMCcrWord_iff]
            ext i
            rw [shiftE_iterate_apply_val, Pi.add_apply, constWord_apply]
            dsimp only
            have hin : (i : ℕ) + n = (i : ℕ) + d * h := by linarith
            rw [mCcrPeriodicLift_mod_of_dvd hh_pos (hg_eq ▸ hg_dvd), hin,
              mCcrPeriodicLift_add_mul, hdr]⟩,
          Subtype.ext ?_⟩
      left_inv := fun ⟨⟨s, hs⟩, hfix⟩ ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ ?_
      right_inv := fun w ↦ funext fun j ↦ ?_ }
  · rw [mCcrWordMulAction_ofAdd_smul_val, ZMod.val_natCast, wordRotate_mod,
      ← shiftE_iterate_eq_self_iff_wordRotate]
    ext i
    rw [shiftE_iterate_apply_val]
    dsimp only
    rw [mCcrPeriodicLift_mod_of_dvd hh_pos (hg_eq ▸ hg_dvd)]
    obtain ⟨c, hc⟩ : g ∣ k := Nat.gcd_dvd_right (m * n) k
    have hik : i.1 + k = i.1 + (m * c) * h := by rw [hc, hg_eq]; ring
    rw [hik, mCcrPeriodicLift_add_mul]
    simp
  · rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm1
    · exact Subsingleton.elim _ _
    · have : Fact (1 < m) := ⟨hm1⟩
      have hrot : wordRotate (m * n) (k : ZMod (m * n)).val s = s := congrArg Subtype.val hfix
      rw [ZMod.val_natCast, wordRotate_mod, ← shiftE_iterate_eq_self_iff_wordRotate] at hrot
      have hgcd : (shiftE^[g]) s = s := iterate_gcd_eq_self (shiftE_iterate_self s) hrot
      have hrd_mod : (r.val * d) % m = 1 := by
        have hval := congrArg ZMod.val hdr
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm, ZMod.val_one] at hval
        exact hval
      have hrd_eq : r.val * n = h + g * ((r.val * d) / m) := by
        calc
          r.val * n = (r.val * d) * h := by rw [← hhd]; ring
          _ = ((r.val * d) % m + m * ((r.val * d) / m)) * h := by rw [Nat.mod_add_div]
          _ = 1 * h + (m * h) * ((r.val * d) / m) := by rw [hrd_mod]; ring
          _ = h + g * ((r.val * d) / m) := by rw [one_mul, hg_eq]
      have hshift_h : (shiftE^[h]) s = s + constWord (m * n) r := by
        have h1 := hs.shiftE_iterate_mul r.val
        rw [ZMod.natCast_zmod_val] at h1
        rw [hrd_eq, Function.iterate_add_apply, iterate_mul_eq_self hgcd] at h1
        exact h1
      have hshift_qh : ∀ q : ℕ,
          (shiftE^[q * h]) s = s + constWord (m * n) ((q : ZMod m) * r) := by
        intro q
        induction q with
        | zero => ext x; simp
        | succ q ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply, hshift_h, shiftE_iterate_add, ih,
            shiftE_iterate_constWord]
          ext x; simp only [Pi.add_apply, constWord_apply, Nat.cast_succ]; ring
      have hi := congrFun (hshift_qh (i.1 / h))
        ⟨i.1 % h, Nat.lt_of_lt_of_le (Nat.mod_lt _ hh_pos) hh_le_mn⟩
      rw [shiftE_iterate_apply_val, Pi.add_apply, constWord_apply] at hi
      dsimp only [mCcrPeriodicLift]
      rw [← hi]
      congr 1; ext; dsimp
      rw [Nat.mod_add_div', Nat.mod_eq_of_lt i.2]
  · dsimp only [mCcrPeriodicLift]
    simp [Nat.mod_eq_of_lt j.2, Nat.div_eq_of_lt j.2]

/-- Bijection between divisors `g ∣ m * n` whose complementary divisor `d = (m * n) / g` satisfies
`d ∣ n ∧ Nat.Coprime d m` and divisors `d ∣ n` with `Nat.Coprime d m`. -/
theorem sum_divisors_mul_coprime {β : Type*} [AddCommMonoid β] {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) (f : ℕ → ℕ → β) :
    (∑ g ∈ (m * n).divisors.filter
        (fun g ↦ (m * n) / g ∣ n ∧ Nat.Coprime ((m * n) / g) m),
        f ((m * n) / g) (n / ((m * n) / g))) =
      ∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d m), f d (n / d) := by
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  refine Finset.sum_bij (fun g _ ↦ (m * n) / g) ?_ ?_ ?_ ?_
  · intro g hg
    rw [Finset.mem_filter, Nat.mem_divisors] at hg ⊢
    exact ⟨⟨hg.2.1, hn.ne'⟩, hg.2.2⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_filter, Nat.mem_divisors] at hg₁ hg₂
    have h1 := Nat.div_mul_cancel hg₁.1.1
    have h2 := Nat.div_mul_cancel hg₂.1.1
    have hpos : 0 < (m * n) / g₁ := Nat.div_pos (Nat.le_of_dvd hmn hg₁.1.1)
      (Nat.pos_of_dvd_of_pos hg₁.1.1 hmn)
    nlinarith
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hn
    have hnd : (n / d) * d = n := Nat.div_mul_cancel hd.1.1
    have hmnd : (m * (n / d)) * d = m * n := by
      calc
        (m * (n / d)) * d = m * ((n / d) * d) := by ring
        _ = m * n := by rw [hnd]
    have hmnd_pos : 0 < m * (n / d) :=
      Nat.mul_pos hm (Nat.div_pos (Nat.le_of_dvd hn hd.1.1) hd_pos)
    have hdiv : (m * n) / (m * (n / d)) = d := by
      rw [← hmnd, Nat.mul_div_cancel_left d hmnd_pos]
    refine ⟨m * (n / d), Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨d, hmnd.symm⟩, hmn.ne'⟩, ?_⟩, hdiv⟩
    rw [hdiv]; exact ⟨hd.1.1, hd.2⟩
  · intro _ _; rfl

/-- General Burnside enumeration formula for $m\text{-CCR}_n$ in multiplicative form: for all
`m, n` with `[NeZero m]` and `0 < n`,
$$\mathrm{mCcrSeqCount}\ m\ n \cdot (mn) =
  \sum_{\substack{d \mid n \\ \gcd(d, m) = 1}} \phi(d) \cdot m^{n / d}.$$ -/
theorem mCcrSeqCount_mul_eq_sum_coprime {m n : ℕ} [NeZero m] (hn : 0 < n) :
    mCcrSeqCount m n * (m * n) =
      ∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d m), Nat.totient d * m ^ (n / d) := by
  classical
  have hm : 0 < m := NeZero.pos m
  have : NeZero n := ⟨hn.ne'⟩
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  let G := Multiplicative (ZMod (m * n))
  let X := {s : Fin (m * n) → ZMod m // IsMCcrWord m s}
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X)
  have horb : Fintype.card (MulAction.orbitRel.Quotient G X) = mCcrSeqCount m n :=
    Fintype.card_congr (mCcrSequenceEquivOrbitQuotient m n)
  have hgrp : Fintype.card G = m * n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card (m * n)]
  rw [horb, hgrp] at hburn
  rw [← hburn]
  have hsum_Icc :
      (∑ g : G, Fintype.card (MulAction.fixedBy X g)) =
        ∑ k ∈ Finset.Icc 1 (m * n),
          Fintype.card (MulAction.fixedBy X (Multiplicative.ofAdd (k : ZMod (m * n)))) := by
    rw [← Multiplicative.ofAdd.sum_comp]
    refine Finset.sum_bij (fun (x : ZMod (m * n)) _ ↦ if x.val = 0 then m * n else x.val)
      ?_ ?_ ?_ ?_
    · intro x _
      rw [Finset.mem_Icc]
      split_ifs with hx0
      · exact ⟨hmn, le_rfl⟩
      · exact ⟨Nat.pos_of_ne_zero hx0, (ZMod.val_lt x).le⟩
    · intro x₁ _ x₂ _ heq
      have hlt₁ := ZMod.val_lt x₁
      have hlt₂ := ZMod.val_lt x₂
      apply ZMod.val_injective (m * n)
      split_ifs at heq <;> omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rcases eq_or_lt_of_le hk.2 with rfl | hlt
      · exact ⟨(0 : ZMod (m * n)), Finset.mem_univ _, by simp⟩
      · refine ⟨(k : ZMod (m * n)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt]
        have hne : k ≠ 0 := by omega
        simp [hne]
    · intro x _
      split_ifs with hx0
      · have hx : x = 0 := ZMod.val_injective (m * n) (by simpa [ZMod.val_zero] using hx0)
        rw [hx, ZMod.natCast_self]
      · rw [ZMod.natCast_zmod_val]
  rw [hsum_Icc]
  have hcard_k : ∀ k ∈ Finset.Icc 1 (m * n),
      Fintype.card (MulAction.fixedBy X (Multiplicative.ofAdd (k : ZMod (m * n)))) =
        if (m * n) / Nat.gcd (m * n) k ∣ n ∧
            Nat.Coprime ((m * n) / Nat.gcd (m * n) k) m then
          m ^ (n / ((m * n) / Nat.gcd (m * n) k))
        else 0 := by
    intro k _
    split_ifs with hd
    · rw [Fintype.card_congr (fixedByMCcrWordEquivOfDvdCoprime hd), Fintype.card_fun,
        ZMod.card m, Fintype.card_fin]
    · exact card_fixedBy_mCcrWord_eq_zero_of_not hd
  rw [Finset.sum_congr rfl hcard_k]
  have hmaps : ∀ k ∈ Finset.Icc 1 (m * n), Nat.gcd (m * n) k ∈ (m * n).divisors :=
    fun k _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left (m * n) k, hmn.ne'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ g ∈ (m * n).divisors,
      (∑ k ∈ (Finset.Icc 1 (m * n)).filter (fun k ↦ Nat.gcd (m * n) k = g),
          (if (m * n) / Nat.gcd (m * n) k ∣ n ∧
              Nat.Coprime ((m * n) / Nat.gcd (m * n) k) m then
            m ^ (n / ((m * n) / Nat.gcd (m * n) k))
          else 0)) =
        if (m * n) / g ∣ n ∧ Nat.Coprime ((m * n) / g) m then
          Nat.totient ((m * n) / g) * m ^ (n / ((m * n) / g))
        else 0 := by
    intro g hg
    by_cases hcond : (m * n) / g ∣ n ∧ Nat.Coprime ((m * n) / g) m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      calc
        (∑ k ∈ (Finset.Icc 1 (m * n)).filter (fun k ↦ Nat.gcd (m * n) k = g),
            (if (m * n) / Nat.gcd (m * n) k ∣ n ∧
                Nat.Coprime ((m * n) / Nat.gcd (m * n) k) m then
              m ^ (n / ((m * n) / Nat.gcd (m * n) k))
            else 0))
            = ∑ _k ∈ (Finset.Icc 1 (m * n)).filter (fun k ↦ Nat.gcd (m * n) k = g),
                m ^ (n / ((m * n) / g)) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [(Finset.mem_filter.mp hk).2, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        _ = ((Finset.Icc 1 (m * n)).filter (fun k ↦ Nat.gcd (m * n) k = g)).card *
              m ^ (n / ((m * n) / g)) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Nat.totient ((m * n) / g) * m ^ (n / ((m * n) / g)) := by
              rw [Nat.card_filter_Icc_gcd_eq_totient hmn (Nat.dvd_of_mem_divisors hg)]
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
      simp only [hcond, ↓reduceIte]
  rw [Finset.sum_congr rfl hfib, ← Finset.sum_filter]
  exact sum_divisors_mul_coprime hm hn (fun d h ↦ Nat.totient d * m ^ h)

/-- Exact natural-number division form of the general $m\text{-CCR}_n$ enumeration formula. -/
theorem mCcrSeqCount_eq_nat_sum_coprime {m n : ℕ} [NeZero m] (hn : 0 < n) :
    mCcrSeqCount m n =
      (∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d m),
        Nat.totient d * m ^ (n / d)) / (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos (NeZero.pos m) hn
  rw [← mCcrSeqCount_mul_eq_sum_coprime hn, Nat.mul_div_cancel _ hmn]

/-- Rational division form of the general $m\text{-CCR}_n$ enumeration formula. -/
theorem mCcrSeqCount_eq_rat_sum_coprime {m n : ℕ} [NeZero m] (hn : 0 < n) :
    (mCcrSeqCount m n : ℚ) =
      (1 / ((m : ℚ) * (n : ℚ))) *
        ∑ d ∈ n.divisors.filter (fun d ↦ Nat.Coprime d m),
          (Nat.totient d : ℚ) * (m : ℚ) ^ (n / d) := by
  have hm : 0 < m := NeZero.pos m
  have h := congrArg (Nat.cast (R := ℚ)) (mCcrSeqCount_mul_eq_sum_coprime (m := m) hn)
  push_cast at h
  have hmn0 : ((m : ℚ) * (n : ℚ)) ≠ 0 := by positivity
  rw [one_div, ← h, mul_comm, mul_assoc, mul_inv_cancel₀ hmn0, mul_one]

/-- Whenever every divisor `d ∣ n` coprime to `m` satisfies `d % m = 1` (`0 < n`), the
general $m\text{-CCR}_n$ enumeration formula coincides with the sum over `d % m = 1`:
$$\mathrm{mCcrSeqCount}\ m\ n \cdot (mn) =
  \sum_{\substack{d \mid n \\ d \equiv 1 \pmod m}} \phi(d) \cdot m^{n / d}.$$ -/
theorem mCcrSeqCount_mul_eq_of_coprime_mod_eq_one {m n : ℕ} [NeZero m] (hn : 0 < n)
    (hmod : ∀ d ∈ n.divisors, Nat.Coprime d m → d % m = 1) :
    mCcrSeqCount m n * (m * n) =
      ∑ d ∈ n.divisors.filter (fun d ↦ d % m = 1), Nat.totient d * m ^ (n / d) := by
  rw [mCcrSeqCount_mul_eq_sum_coprime hn]
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext d
  simp only [Finset.mem_filter]
  refine and_congr_right fun hd ↦ ⟨hmod d hd, fun h1 ↦ ?_⟩
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h1, Nat.gcd_one_left]

/-- For a prime `p` and prime-power order `n = p ^ t`, the only divisor of `p ^ t` coprime to `p`
is `d = 1` (which satisfies `1 % p = 1`), so the $d \equiv 1 \pmod p$ enumeration formula holds
verbatim and gives `mCcrSeqCount p (p ^ t) * (p * p ^ t) = p ^ (p ^ t)`. -/
theorem mCcrSeqCount_pow_prime_mul_eq {p : ℕ} (hp : Nat.Prime p) (t : ℕ) :
    @mCcrSeqCount p (p ^ t) ⟨hp.ne_zero⟩ * (p * p ^ t) = p ^ (p ^ t) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpt : 0 < p ^ t := pow_pos hp.pos t
  have hfilter : (p ^ t).divisors.filter (fun d ↦ Nat.Coprime d p) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hcop⟩
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rfl
      · exfalso
        have hp_dvd : p ∣ p ^ j := dvd_pow_self p hj.ne'
        have hp_dvd_one : p ∣ 1 :=
          Nat.dvd_gcd hp_dvd (dvd_refl p) |>.trans (by rw [hcop.gcd_eq_one])
        exact hp.not_dvd_one hp_dvd_one
    · rintro rfl
      exact ⟨⟨one_dvd _, hpt.ne'⟩, Nat.coprime_one_left p⟩
  rw [mCcrSeqCount_mul_eq_sum_coprime hpt, hfilter, Finset.sum_singleton,
    Nat.totient_one, one_mul, Nat.div_one]

/-- Exact prime-power sequence count: for any prime `p` and `t : ℕ`,
`mCcrSeqCount p (p ^ t) = p ^ (p ^ t - t - 1)`. -/
theorem mCcrSeqCount_pow_prime_eq {p : ℕ} (hp : Nat.Prime p) (t : ℕ) :
    @mCcrSeqCount p (p ^ t) ⟨hp.ne_zero⟩ = p ^ (p ^ t - t - 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hle : t + 1 ≤ p ^ t := by
    have hlt : t < 2 ^ t := Nat.lt_pow_self (by decide)
    have hpow : 2 ^ t ≤ p ^ t := Nat.pow_le_pow_left hp.two_le t
    omega
  have hmul := mCcrSeqCount_pow_prime_mul_eq hp t
  have hrhs : p ^ (p ^ t) = p ^ (p ^ t - t - 1) * (p * p ^ t) := by
    rw [← pow_succ', ← pow_add, show p ^ t - t - 1 + (t + 1) = p ^ t by omega]
  have hpos : 0 < p * p ^ t := Nat.mul_pos hp.pos (pow_pos hp.pos t)
  exact (Nat.mul_left_inj hpos.ne').mp (hmul.trans hrhs)

/-- Arithmetic characterization of the canonical $+1$-step period condition
`d ∣ m * n ∧ ¬ d ∣ n ∧ d ∣ n - d / m` for `1 < m` and `0 < n`. -/
theorem divisor_not_dvd_and_dvd_sub_div_iff {m n d : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hd : d ∣ m * n) :
    (¬ d ∣ n ∧ d ∣ n - d / m) ↔
      (m ∣ d ∧ (d / m) ∣ n ∧ (n / (d / m)) % m = 1 ∧ n % d = d / m) := by
  have hmn : 0 < m * n := Nat.mul_pos (by omega) hn
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hmn
  have hd_le : d ≤ m * n := Nat.le_of_dvd hmn hd
  have hdm_le_n : d / m ≤ n := by
    have := Nat.div_le_div_right (c := m) hd_le
    rwa [Nat.mul_div_cancel_left n (by omega)] at this
  constructor
  · rintro ⟨hndvd, ⟨q, hq⟩⟩
    have hdm_pos : 0 < d / m := by
      by_contra h0
      have hdm0 : d / m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hdm0, Nat.sub_zero] at hq
      exact hndvd ⟨q, hq⟩
    have hn_eq : n = d * q + d / m := (Nat.sub_eq_iff_eq_add hdm_le_n).mp hq
    have hd_dvd_mdm : d ∣ m * (d / m) := by
      have hmn_eq : m * n = d * (m * q) + m * (d / m) := by
        calc
          m * n = m * (d * q + d / m) := by rw [hn_eq]
          _ = d * (m * q) + m * (d / m) := by ring
      have hsub : m * (d / m) = m * n - d * (m * q) :=
        ((Nat.sub_eq_iff_eq_add (by rw [hmn_eq]; exact Nat.le_add_right _ _)).mpr
          (by rw [hmn_eq, add_comm])).symm
      rw [hsub]
      exact Nat.dvd_sub hd (dvd_mul_right d (m * q))
    have hmdm_pos : 0 < m * (d / m) := Nat.mul_pos (by omega) hdm_pos
    have hmdm_eq : m * (d / m) = d :=
      le_antisymm (Nat.mul_div_le d m) (Nat.le_of_dvd hmdm_pos hd_dvd_mdm)
    have hm_dvd_d : m ∣ d := ⟨d / m, hmdm_eq.symm⟩
    have hn_factor : n = (d / m) * (m * q + 1) := by
      calc
        n = d * q + d / m := hn_eq
        _ = (m * (d / m)) * q + d / m := by rw [hmdm_eq]
        _ = (d / m) * (m * q + 1) := by ring
    have hquot : n / (d / m) = m * q + 1 := by
      rw [hn_factor, Nat.mul_div_cancel_left _ hdm_pos]
    have hdm_lt_d : d / m < d := Nat.div_lt_self hd_pos hm
    refine ⟨hm_dvd_d, ⟨m * q + 1, hn_factor⟩, ?_, ?_⟩
    · rw [hquot, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    · rw [hn_eq, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdm_lt_d]
  · rintro ⟨hm_dvd_d, _, _, hn_mod⟩
    have hdm_pos : 0 < d / m := by
      have hmd : m * (d / m) = d := Nat.mul_div_cancel' hm_dvd_d
      by_contra h0
      have : d / m = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, mul_zero] at hmd; omega
    refine ⟨fun hdn ↦ ?_, hn_mod ▸ Nat.dvd_sub_mod n⟩
    have : n % d = 0 := Nat.mod_eq_zero_of_dvd hdn
    omega

/-- When `1 < m`, `0 < n`, `d ∣ m * n`, `¬ d ∣ n`, and `d ∣ n - d / m`, periodic repetition gives
a bijection between `PrimitiveCanonicalSdsNecklace m d` and the period-`d` fiber of
`MCcrSequence m n`. -/
noncomputable def primitiveCanonicalSdsNecklaceEquivMCcrFiber {m n d : ℕ} (hm : 1 < m) (hn : 0 < n)
    (hd_dvd : d ∣ m * n) (hd_ndvd : ¬ d ∣ n) (hd_sub : d ∣ n - d / m) :
    PrimitiveCanonicalSdsNecklace m d ≃ {q : MCcrSequence m n // necklaceSeqPeriod q.1 = d} := by
  have hmn : 0 < m * n := Nat.mul_pos (by omega) hn
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hmn
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (m * n) := ⟨hmn.ne'⟩
  have hprops := (divisor_not_dvd_and_dvd_sub_div_iff hm hn hd_dvd).mp ⟨hd_ndvd, hd_sub⟩
  have hm_dvd_d : m ∣ d := hprops.1
  have hn_mod : n % d = d / m := hprops.2.2.2
  have hconst_rep : ∀ u : Fin d → ZMod m,
      periodicRepeat (m * n) (u + constWord d 1) =
        periodicRepeat (m * n) u + constWord (m * n) 1 := fun u ↦ by
    ext i; simp [periodicRepeat_apply]
  have hmccr_iff : ∀ u : Fin d → ZMod m,
      IsMCcrWord m (periodicRepeat (m * n) u) ↔ (shiftE^[d / m]) u = u + constWord d 1 := fun u ↦ by
    rw [isMCcrWord_iff, shiftE_iterate_periodicRepeat hmn hd_dvd, ← hconst_rep u,
      (periodicRepeat_injective hmn hd_dvd).eq_iff, ← shiftE_iterate_mod n u, hn_mod]
  refine Equiv.ofBijective
    (fun q : PrimitiveCanonicalSdsNecklace m d ↦
      ⟨⟨necklacePeriodicRepeat hmn hd_dvd q.1, by
          rcases q with ⟨q, hq⟩
          obtain ⟨u, rfl⟩ := necklace_mk_surjective q
          exact (hmccr_iff u).mpr hq.2.2⟩,
        by
          rcases q with ⟨q, hq⟩
          obtain ⟨u, rfl⟩ := necklace_mk_surjective q
          dsimp only
          rw [necklacePeriodicRepeat_mk, necklaceSeqPeriod_mk,
            seqPeriod_periodicRepeat hmn hd_dvd, hq.2.1]⟩)
    ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
    have hrep : necklacePeriodicRepeat hmn hd_dvd q₁ = necklacePeriodicRepeat hmn hd_dvd q₂ :=
      congrArg (fun x : {q : MCcrSequence m n // necklaceSeqPeriod q.1 = d} ↦ x.1.1) h
    exact Subtype.ext (necklacePeriodicRepeat_injective hmn hd_dvd hrep)
  · rintro ⟨⟨q, hq⟩, hper⟩
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    dsimp only at hper
    rw [necklaceSeqPeriod_mk] at hper
    let u : Fin d → ZMod m :=
      fun j ↦ s ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_dvd hmn hd_dvd)⟩
    have hrep : periodicRepeat (m * n) u = s := by
      have hfix : (shiftE^[d]) s = s := hper ▸ shiftE_iterate_seqPeriod s
      have hmod_s := (shiftE_iterate_eq_self_iff_mod_gcd d s).mp hfix
      ext i
      rw [periodicRepeat_apply, hmod_s i]
      dsimp only [u]; congr 1; ext; dsimp; rw [Nat.gcd_eq_right hd_dvd]
    have hu_sds : IsPrimitiveCanonicalSds m u :=
      ⟨hm_dvd_d,
        by rw [hasFullPeriod_iff, ← seqPeriod_periodicRepeat hmn hd_dvd, hrep, hper],
        by rw [← hmccr_iff, hrep]; exact hq⟩
    refine ⟨⟨Necklace.mk u, hu_sds⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    dsimp only; rw [necklacePeriodicRepeat_mk, hrep]

/-- The number of canonical $+1$-step sequences in `MCcrSequence m n` (those whose minimal period
`d` satisfies `¬ d ∣ n` and `d ∣ n - d / m`) equals the period decomposition sum
$$\sum_{\substack{d \mid mn,\; d \nmid n \\ d \mid n - d / m}} \mathrm{canonicalSdsCount}\ m\ d.$$
-/
theorem card_canonicalMCcrSequence_eq_sum_canonicalSdsCount {m n : ℕ} [NeZero m] (hm : 1 < m)
    (hn : 0 < n) :
    Fintype.card {q : MCcrSequence m n //
        ¬ necklaceSeqPeriod q.1 ∣ n ∧
          necklaceSeqPeriod q.1 ∣ n - necklaceSeqPeriod q.1 / m} =
      ∑ d ∈ (m * n).divisors.filter (fun d ↦ ¬ d ∣ n ∧ d ∣ n - d / m),
        canonicalSdsCount m d := by
  classical
  have hmn : 0 < m * n := Nat.mul_pos (by omega) hn
  let Sub := {q : MCcrSequence m n //
    ¬ necklaceSeqPeriod q.1 ∣ n ∧ necklaceSeqPeriod q.1 ∣ n - necklaceSeqPeriod q.1 / m}
  have hmaps : ∀ x ∈ (Finset.univ : Finset Sub),
      necklaceSeqPeriod x.1.1 ∈ (m * n).divisors.filter (fun d ↦ ¬ d ∣ n ∧ d ∣ n - d / m) := by
    rintro ⟨⟨q, _⟩, h1, h2⟩ _
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨seqPeriod_dvd hmn s, hmn.ne'⟩, h1, h2⟩
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  rw [canonicalSdsCount_def, ← Fintype.card_subtype]
  have hequiv :
      {x : Sub // necklaceSeqPeriod x.1.1 = d} ≃
        {q : MCcrSequence m n // necklaceSeqPeriod q.1 = d} :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun q ↦ ⟨⟨q.1, by rw [q.2]; exact hd.2⟩, q.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.card_congr
    (hequiv.trans (primitiveCanonicalSdsNecklaceEquivMCcrFiber hm hn hd.1.1 hd.2.1 hd.2.2).symm)

/-- For all `1 < m` and `0 < n`, whenever `d ∣ m * n`, `m ∣ d`, and
`Nat.Coprime ((m * n) / d) m`, unit scaling followed by periodic repetition gives a bijection
between `PrimitiveCanonicalSdsNecklace m d` and the period-`d` fiber of `MCcrSequence m n`. -/
noncomputable def primitiveCanonicalSdsNecklaceEquivMCcrFiberOfCoprime {m n d : ℕ} [NeZero m]
    (hm : 1 < m) (hn : 0 < n) (hd_dvd : d ∣ m * n) (hm_dvd_d : m ∣ d)
    (hcop : Nat.Coprime ((m * n) / d) m) :
    PrimitiveCanonicalSdsNecklace m d ≃ {q : MCcrSequence m n // necklaceSeqPeriod q.1 = d} := by
  have hm0 : 0 < m := by omega
  have : Fact (1 < m) := ⟨hm⟩
  have hmn : 0 < m * n := Nat.mul_pos hm0 hn
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hmn
  have : NeZero d := ⟨hd_pos.ne'⟩
  have : NeZero (m * n) := ⟨hmn.ne'⟩
  let scaleNecklace : ZMod m → Necklace (ZMod m) d → Necklace (ZMod m) d := fun a q ↦
    Quotient.liftOn q (fun s ↦ Necklace.mk (fun i ↦ a * s i)) fun _ _ ⟨k, hk⟩ ↦
      Quotient.sound ⟨k, by rw [← hk]; rfl⟩
  have hseq_unit : ∀ (v : (ZMod m)ˣ) (s : Fin d → ZMod m),
      seqPeriod (fun i ↦ (v : ZMod m) * s i) = seqPeriod s := fun v s ↦ by
    have hshift : ∀ k : ℕ, (shiftE^[k]) (fun i ↦ (v : ZMod m) * s i) =
        fun i ↦ (v : ZMod m) * (shiftE^[k]) s i := fun k ↦ by
      ext i; rw [shiftE_iterate_apply, shiftE_iterate_apply]
    have hfix : ∀ k : ℕ,
        (shiftE^[k]) (fun i ↦ (v : ZMod m) * s i) = (fun i ↦ (v : ZMod m) * s i) ↔
          (shiftE^[k]) s = s := fun k ↦ by
      rw [hshift k]
      constructor
      · intro h; ext i
        have hi := congrArg (fun z ↦ ((v⁻¹ : (ZMod m)ˣ) : ZMod m) * z) (congrFun h i)
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using hi
      · intro h; rw [h]
    refine Nat.dvd_antisymm ?_ ?_
    · rw [seqPeriod_dvd_iff hd_pos, hfix, ← seqPeriod_dvd_iff hd_pos]
    · rw [seqPeriod_dvd_iff hd_pos, ← hfix, ← seqPeriod_dvd_iff hd_pos]
  have hshift_mul : ∀ (t : ℕ) (w : Fin d → ZMod m) (a : ZMod m),
      (shiftE^[t]) w = w + constWord d a →
        ∀ q : ℕ, (shiftE^[q * t]) w = w + constWord d ((q : ZMod m) * a) := by
    intro t w a h q
    induction q with
    | zero => ext i; simp
    | succ q ih =>
      rw [Nat.succ_mul, Function.iterate_add_apply, h, shiftE_iterate_add, ih,
        shiftE_iterate_constWord]
      ext i; simp only [Pi.add_apply, constWord_apply, Nat.cast_succ]; ring
  set c := (m * n) / d
  have hmd : m * (d / m) = d := Nat.mul_div_cancel' hm_dvd_d
  have hdc : d * c = m * n := Nat.mul_div_cancel' hd_dvd
  have hn_eq : c * (d / m) = n := by
    have h1 : m * (c * (d / m)) = m * n := by
      calc
        m * (c * (d / m)) = (m * (d / m)) * c := by ring
        _ = d * c := by rw [hmd]
        _ = m * n := hdc
    exact (Nat.mul_right_inj hm0.ne').mp h1
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime c hcop
  have hu_coe : (u : ZMod m) = (c : ZMod m) := ZMod.coe_unitOfCoprime c hcop
  set r : ZMod m := ((u⁻¹ : (ZMod m)ˣ) : ZMod m)
  have hur : (u : ZMod m) * r = 1 := Units.mul_inv u
  have hru : r * (u : ZMod m) = 1 := Units.inv_mul u
  have hrc : (c : ZMod m) * r = 1 := hu_coe ▸ hur
  have hrc_mod : (r.val * c) % m = 1 := by
    have hval := congrArg ZMod.val (show r * (c : ZMod m) = 1 from hu_coe ▸ hru)
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod, ZMod.val_one] at hval
    exact hval
  have hrn_eq : r.val * n = d / m + d * ((r.val * c) / m) := by
    calc
      r.val * n = r.val * (c * (d / m)) := by rw [hn_eq]
      _ = (r.val * c) * (d / m) := by ring
      _ = ((r.val * c) % m + m * ((r.val * c) / m)) * (d / m) := by rw [Nat.mod_add_div]
      _ = 1 * (d / m) + (m * (d / m)) * ((r.val * c) / m) := by rw [hrc_mod]; ring
      _ = d / m + d * ((r.val * c) / m) := by rw [one_mul, hmd]
  have hconst_rep : ∀ w : Fin d → ZMod m,
      periodicRepeat (m * n) (w + constWord d 1) =
        periodicRepeat (m * n) w + constWord (m * n) 1 := fun w ↦ by
    ext i; simp [periodicRepeat_apply]
  have hmccr_iff : ∀ w : Fin d → ZMod m,
      IsMCcrWord m (periodicRepeat (m * n) w) ↔ (shiftE^[d / m]) w = w + constWord d r := by
    intro w
    rw [isMCcrWord_iff, shiftE_iterate_periodicRepeat hmn hd_dvd, ← hconst_rep w,
      (periodicRepeat_injective hmn hd_dvd).eq_iff]
    constructor
    · intro hw
      have hmul := hshift_mul n w 1 hw r.val
      rw [ZMod.natCast_zmod_val, mul_one, hrn_eq, Function.iterate_add_apply,
        shiftE_iterate_mul_self] at hmul
      exact hmul
    · intro hw
      have hmul := hshift_mul (d / m) w r hw c
      rwa [hn_eq, hrc] at hmul
  have hscale_shift : ∀ (a : ZMod m) (w : Fin d → ZMod m),
      (shiftE^[d / m]) (fun i ↦ a * w i) = fun i ↦ a * (shiftE^[d / m]) w i := fun a w ↦ by
    ext i; rw [shiftE_iterate_apply, shiftE_iterate_apply]
  refine Equiv.ofBijective
    (fun q : PrimitiveCanonicalSdsNecklace m d ↦
      ⟨⟨necklacePeriodicRepeat hmn hd_dvd (scaleNecklace r q.1), by
          rcases q with ⟨q, hq⟩
          obtain ⟨s, rfl⟩ := necklace_mk_surjective q
          change IsMCcrWord m (periodicRepeat (m * n) (fun i ↦ r * s i))
          rw [hmccr_iff, hscale_shift, hq.2.2]
          ext i; simp [mul_add]⟩,
        by
          rcases q with ⟨q, hq⟩
          obtain ⟨s, rfl⟩ := necklace_mk_surjective q
          change necklaceSeqPeriod (necklacePeriodicRepeat hmn hd_dvd
            (Necklace.mk (fun i ↦ r * s i))) = d
          rw [necklacePeriodicRepeat_mk, necklaceSeqPeriod_mk,
            seqPeriod_periodicRepeat hmn hd_dvd, hseq_unit u⁻¹ s, hq.2.1]⟩)
    ⟨?_, ?_⟩
  · rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ h
    have hrep : necklacePeriodicRepeat hmn hd_dvd (scaleNecklace r q₁) =
        necklacePeriodicRepeat hmn hd_dvd (scaleNecklace r q₂) :=
      congrArg (fun x : {q : MCcrSequence m n // necklaceSeqPeriod q.1 = d} ↦ x.1.1) h
    have hsc := necklacePeriodicRepeat_injective hmn hd_dvd hrep
    obtain ⟨s₁, rfl⟩ := necklace_mk_surjective q₁
    obtain ⟨s₂, rfl⟩ := necklace_mk_surjective q₂
    have hu_eq : scaleNecklace (u : ZMod m) (scaleNecklace r (Necklace.mk s₁)) =
        scaleNecklace (u : ZMod m) (scaleNecklace r (Necklace.mk s₂)) := congrArg _ hsc
    have hinv : ∀ s : Fin d → ZMod m,
        scaleNecklace (u : ZMod m) (scaleNecklace r (Necklace.mk s)) = Necklace.mk s := fun s ↦ by
      change Necklace.mk (fun i ↦ (u : ZMod m) * (r * s i)) = Necklace.mk s
      congr 1; ext i; rw [← mul_assoc, hur, one_mul]
    rw [hinv, hinv] at hu_eq
    exact Subtype.ext hu_eq
  · rintro ⟨⟨q, hq⟩, hper⟩
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    dsimp only at hper
    rw [necklaceSeqPeriod_mk] at hper
    let w : Fin d → ZMod m :=
      fun j ↦ s ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_dvd hmn hd_dvd)⟩
    have hrep : periodicRepeat (m * n) w = s := by
      have hfix : (shiftE^[d]) s = s := hper ▸ shiftE_iterate_seqPeriod s
      have hmod_s := (shiftE_iterate_eq_self_iff_mod_gcd d s).mp hfix
      ext i
      rw [periodicRepeat_apply, hmod_s i]
      dsimp only [w]; congr 1; ext; dsimp; rw [Nat.gcd_eq_right hd_dvd]
    have hw_full : HasFullPeriod w := by
      rw [hasFullPeriod_iff, ← seqPeriod_periodicRepeat hmn hd_dvd, hrep, hper]
    have hw_step : (shiftE^[d / m]) w = w + constWord d r := by
      rw [← hmccr_iff, hrep]; exact hq
    let s' : Fin d → ZMod m := fun j ↦ (u : ZMod m) * w j
    have hs'_sds : IsPrimitiveCanonicalSds m s' := by
      refine ⟨hm_dvd_d, ?_, ?_⟩
      · rw [hasFullPeriod_iff, hseq_unit u w, hw_full]
      · rw [hscale_shift, hw_step]
        ext i; simp only [s', Pi.add_apply, constWord_apply, mul_add, hur]
    refine ⟨⟨Necklace.mk s', hs'_sds⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    have hscale_s' : scaleNecklace r (Necklace.mk s') = Necklace.mk w := by
      change Necklace.mk (fun i ↦ r * ((u : ZMod m) * w i)) = Necklace.mk w
      congr 1; ext i; rw [← mul_assoc, hru, one_mul]
    rw [hscale_s', necklacePeriodicRepeat_mk, hrep]

/-- General repaired period decomposition for $m\text{-CCR}_n$ (all `1 < m`, `0 < n`):
$$\mathrm{mCcrSeqCount}\ m\ n =
  \sum_{\substack{d \mid mn,\; m \mid d \\ \gcd(mn / d,\, m) = 1}}
    \mathrm{canonicalSdsCount}\ m\ d.$$ -/
theorem mCcrSeqCount_eq_sum_canonicalSdsCount_coprime {m n : ℕ} [NeZero m]
    (hm : 1 < m) (hn : 0 < n) :
    mCcrSeqCount m n =
      ∑ d ∈ (m * n).divisors.filter (fun d ↦ m ∣ d ∧ Nat.Coprime ((m * n) / d) m),
        canonicalSdsCount m d := by
  classical
  have hmn : 0 < m * n := Nat.mul_pos (by omega) hn
  have hmaps : ∀ q ∈ (Finset.univ : Finset (MCcrSequence m n)),
      necklaceSeqPeriod q.1 ∈
        (m * n).divisors.filter (fun d ↦ m ∣ d ∧ Nat.Coprime ((m * n) / d) m) := by
    rintro ⟨q, hq⟩ _
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    rw [necklaceSeqPeriod_mk]
    have hd_dvd : seqPeriod s ∣ m * n := seqPeriod_dvd hmn s
    have hprops := dvd_and_coprime_of_isMCcrWord_and_shiftE_eq_self (by omega) hn hd_dvd hq
      (shiftE_iterate_seqPeriod s)
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hmn.ne'⟩, ⟨n / ((m * n) / seqPeriod s), hprops.2.2⟩,
        hprops.2.1⟩
  rw [mCcrSeqCount_def, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_filter, Nat.mem_divisors] at hd
  rw [canonicalSdsCount_def, ← Fintype.card_subtype]
  exact Fintype.card_congr
    (primitiveCanonicalSdsNecklaceEquivMCcrFiberOfCoprime hm hn hd.1.1 hd.2.1 hd.2.2).symm

/-- Whenever every divisor `c ∣ n` coprime to `m` satisfies `c % m = 1` (`1 < m`, `0 < n`), every
sequence in `MCcrSequence m n` has minimal period `d` satisfying `¬ d ∣ n ∧ d ∣ n - d / m`, so the
period decomposition formula
$$\mathrm{mCcrSeqCount}\ m\ n =
  \sum_{\substack{d \mid mn,\; d \nmid n \\ d \mid n - d / m}} \mathrm{canonicalSdsCount}\ m\ d$$
holds verbatim. -/
theorem mCcrSeqCount_eq_sum_canonicalSdsCount_of_coprime_mod_eq_one {m n : ℕ} [NeZero m]
    (hm : 1 < m) (hn : 0 < n) (hmod : ∀ c ∈ n.divisors, Nat.Coprime c m → c % m = 1) :
    mCcrSeqCount m n =
      ∑ d ∈ (m * n).divisors.filter (fun d ↦ ¬ d ∣ n ∧ d ∣ n - d / m),
        canonicalSdsCount m d := by
  classical
  have hmn : 0 < m * n := Nat.mul_pos (by omega) hn
  rw [← card_canonicalMCcrSequence_eq_sum_canonicalSdsCount hm hn, mCcrSeqCount_def]
  have hall : ∀ q : MCcrSequence m n,
      ¬ necklaceSeqPeriod q.1 ∣ n ∧
        necklaceSeqPeriod q.1 ∣ n - necklaceSeqPeriod q.1 / m := by
    rintro ⟨q, hq⟩
    obtain ⟨s, rfl⟩ := necklace_mk_surjective q
    rw [necklaceSeqPeriod_mk]
    set d := seqPeriod s
    have hd_dvd : d ∣ m * n := seqPeriod_dvd hmn s
    have hprops := dvd_and_coprime_of_isMCcrWord_and_shiftE_eq_self (by omega) hn hd_dvd hq
      (shiftE_iterate_seqPeriod s)
    set c := (m * n) / d
    have hc_mod : c % m = 1 := hmod c (Nat.mem_divisors.mpr ⟨hprops.1, hn.ne'⟩) hprops.2.1
    have hd_eq : d = m * (n / c) := hprops.2.2
    have hm_dvd_d : m ∣ d := ⟨n / c, hd_eq⟩
    have hdm_eq : d / m = n / c := by rw [hd_eq, Nat.mul_div_cancel_left _ (by omega)]
    have hdm_dvd_n : (d / m) ∣ n := hdm_eq ▸ Nat.div_dvd_of_dvd hprops.1
    have hquot_eq_c : n / (d / m) = c := by rw [hdm_eq, Nat.div_div_self hprops.1 hn.ne']
    have hn_mod_d : n % d = d / m := by
      obtain ⟨q, hq_c⟩ : ∃ q, c = m * q + 1 := ⟨c / m, by
        have := (Nat.mod_add_div c m).symm; rw [hc_mod] at this; linarith⟩
      have hn_eq : n = d * q + d / m := by
        have hnc : (n / c) * c = n := Nat.div_mul_cancel hprops.1
        calc
          n = (n / c) * (m * q + 1) := by rw [← hq_c, hnc]
          _ = (m * (n / c)) * q + n / c := by ring
          _ = d * q + d / m := by rw [← hd_eq, hdm_eq]
      rw [hn_eq, add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.div_lt_self (seqPeriod_pos hmn s) hm)]
    exact (divisor_not_dvd_and_dvd_sub_div_iff hm hn hd_dvd).mpr
      ⟨hm_dvd_d, hdm_dvd_n, by rw [hquot_eq_c, hc_mod], hn_mod_d⟩
  exact (Fintype.card_congr (Equiv.subtypeUnivEquiv hall)).symm

/-- For prime `p` and `n = p ^ t`, every word `s : Fin (p * p ^ t) → ZMod p` generated by
$p\text{-CCR}_{p^t}$ has full minimal period `p * p ^ t = p ^ (t + 1)`. -/
theorem hasFullPeriod_of_isMCcrWord_pow_prime {p : ℕ} (hp : Nat.Prime p) (t : ℕ)
    {s : Fin (p * p ^ t) → ZMod p} (hs : IsMCcrWord p s) : HasFullPeriod s := by
  have hpt : 0 < p ^ t := pow_pos hp.pos t
  have hmn : 0 < p * p ^ t := Nat.mul_pos hp.pos hpt
  rw [hasFullPeriod_iff]
  set d := seqPeriod s
  have hprops := dvd_and_coprime_of_isMCcrWord_and_shiftE_eq_self hp.pos hpt
    (seqPeriod_dvd hmn s) hs (shiftE_iterate_seqPeriod s)
  set c := (p * p ^ t) / d
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hprops.1
  have hc1 : c = 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact hj
    · exfalso
      have hp_dvd_c : p ∣ c := hj ▸ dvd_pow_self p hj_pos.ne'
      exact hp.not_dvd_one
        (Nat.dvd_gcd hp_dvd_c (dvd_refl p) |>.trans (by rw [hprops.2.1.gcd_eq_one]))
  have hd_eq := hprops.2.2
  rw [hc1, Nat.div_one] at hd_eq
  exact hd_eq

/-- For prime `p` and `n = p ^ t`, the period decomposition formula holds verbatim and reduces to
the single full-period term `canonicalSdsCount p (p * p ^ t)`. -/
theorem mCcrSeqCount_pow_prime_eq_canonicalSdsCount {p : ℕ} (hp : Nat.Prime p) (t : ℕ) :
    @mCcrSeqCount p (p ^ t) ⟨hp.ne_zero⟩ =
      (∑ d ∈ (p * p ^ t).divisors.filter (fun d ↦ ¬ d ∣ p ^ t ∧ d ∣ p ^ t - d / p),
        @canonicalSdsCount p d ⟨hp.ne_zero⟩) ∧
    @mCcrSeqCount p (p ^ t) ⟨hp.ne_zero⟩ =
      @canonicalSdsCount p (p * p ^ t) ⟨hp.ne_zero⟩ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpt : 0 < p ^ t := pow_pos hp.pos t
  have hmod : ∀ c ∈ (p ^ t).divisors, Nat.Coprime c p → c % p = 1 := by
    intro c hc hcop
    rw [Nat.mem_divisors] at hc
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hc.1
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Nat.mod_eq_of_lt hp.one_lt
    · exfalso
      have hp_dvd : p ∣ p ^ j := dvd_pow_self p hj.ne'
      exact hp.not_dvd_one (Nat.dvd_gcd hp_dvd (dvd_refl p) |>.trans (by rw [hcop.gcd_eq_one]))
  refine ⟨mCcrSeqCount_eq_sum_canonicalSdsCount_of_coprime_mod_eq_one hp.one_lt hpt hmod, ?_⟩
  rw [mCcrSeqCount_def, canonicalSdsCount_def]
  refine Fintype.card_congr
    { toFun := fun q ↦ ⟨q.1, by
        rcases q with ⟨q, hq⟩
        obtain ⟨s, rfl⟩ := necklace_mk_surjective q
        refine ⟨dvd_mul_right p (p ^ t), hasFullPeriod_of_isMCcrWord_pow_prime hp t hq, ?_⟩
        rw [Nat.mul_div_cancel_left _ hp.pos]; exact hq⟩
      invFun := fun q ↦ ⟨q.1, by
        rcases q with ⟨q, hq⟩
        obtain ⟨s, rfl⟩ := necklace_mk_surjective q
        have h2 := hq.2.2
        rwa [Nat.mul_div_cancel_left _ hp.pos] at h2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Helper characterizing `seqPeriod s = d` from `IsPeriodicWith s d` and non-periodicity for
proper divisors `c < d`. -/
theorem seqPeriod_eq_of_isPeriodicWith {α : Type*} {k d : ℕ} (hk : 0 < k) (s : Fin k → α)
    (hper : IsPeriodicWith s d) (hmin : ∀ c < d, 0 < c → (shiftE^[c]) s ≠ s) :
    seqPeriod s = d := by
  have hle : seqPeriod s ≤ d := seqPeriod_min s hper
  by_contra hne
  exact hmin (seqPeriod s) (lt_of_le_of_ne hle hne) (seqPeriod_pos hk s)
    (shiftE_iterate_seqPeriod s)

/-- Counterexample at $m = 3, n = 2$ showing that:
1. `mCcrSeqCount 3 2 = 2`,
2. the $d \equiv 1 \pmod 3$ sum $\sum_{d \mid 2,\; d \bmod 3 = 1} \phi(d) \cdot 3^{2/d} = 9$ is not
   divisible by $3 \cdot 2 = 6$,
3. the canonical $+1$-step period sum
   $\sum_{d \mid 6,\; d \nmid 2,\; d \mid 2 - d / 3} \mathrm{canonicalSdsCount}\ 3\ d = 1 \neq 2$,
4. the period-$3$ word $![0, 2, 1, 0, 2, 1] : \mathrm{Fin}\ 6 \to \mathrm{ZMod}\ 3$ is generated by
   $3\text{-CCR}_2$ (`IsMCcrWord 3`) and has minimal period $3$, which does not divide
   $2 - 3 / 3 = 1$. -/
theorem mCcrSeqCount_three_two_counterexample :
    mCcrSeqCount 3 2 = 2 ∧
    (∑ d ∈ (2 : ℕ).divisors.filter (fun d ↦ d % 3 = 1), Nat.totient d * 3 ^ (2 / d)) = 9 ∧
    ¬ (3 * 2) ∣
      (∑ d ∈ (2 : ℕ).divisors.filter (fun d ↦ d % 3 = 1), Nat.totient d * 3 ^ (2 / d)) ∧
    (∑ d ∈ (3 * 2).divisors.filter (fun d ↦ ¬ d ∣ 2 ∧ d ∣ 2 - d / 3),
      canonicalSdsCount 3 d) = 1 ∧
    IsMCcrWord 3 (n := 2) (![0, 2, 1, 0, 2, 1] : Fin (3 * 2) → ZMod 3) ∧
    seqPeriod (![0, 2, 1, 0, 2, 1] : Fin (3 * 2) → ZMod 3) = 3 ∧
    ¬ (3 ∣ 2 - 3 / 3) := by
  have hmul := mCcrSeqCount_mul_eq_sum_coprime (m := 3) (n := 2) (by decide)
  have hrhs_coprime :
      (∑ d ∈ (2 : ℕ).divisors.filter (fun d ↦ Nat.Coprime d 3),
        Nat.totient d * 3 ^ (2 / d)) = 12 := by decide
  rw [hrhs_coprime] at hmul
  have hcount : mCcrSeqCount 3 2 = 2 := by omega
  have hsum_mod1 :
      (∑ d ∈ (2 : ℕ).divisors.filter (fun d ↦ d % 3 = 1), Nat.totient d * 3 ^ (2 / d)) = 9 := by
    decide
  let s₃ : Fin (3 * 2) → ZMod 3 := ![0, 2, 1, 0, 2, 1]
  let s₆ : Fin (3 * 2) → ZMod 3 := ![0, 0, 1, 1, 2, 2]
  have hs₃_mccr : IsMCcrWord 3 (n := 2) s₃ := by decide
  have hs₆_mccr : IsMCcrWord 3 (n := 2) s₆ := by decide
  have hs₃_per : seqPeriod s₃ = 3 :=
    seqPeriod_eq_of_isPeriodicWith (by decide) s₃ ⟨by decide, by decide, by decide⟩
      (by intro c hc1 hc2; interval_cases c <;> decide)
  have hs₆_per : seqPeriod s₆ = 6 :=
    seqPeriod_eq_of_isPeriodicWith (by decide) s₆ ⟨by decide, by decide, by decide⟩
      (by intro c hc1 hc2; interval_cases c <;> decide)
  have hcan_sum :
      (∑ d ∈ (3 * 2).divisors.filter (fun d ↦ ¬ d ∣ 2 ∧ d ∣ 2 - d / 3),
        canonicalSdsCount 3 d) = 1 := by
    classical
    rw [← card_canonicalMCcrSequence_eq_sum_canonicalSdsCount (m := 3) (n := 2)
      (by decide) (by decide)]
    let P : MCcrSequence 3 2 → Prop := fun q ↦
      ¬ necklaceSeqPeriod q.1 ∣ 2 ∧ necklaceSeqPeriod q.1 ∣ 2 - necklaceSeqPeriod q.1 / 3
    let q₃ : MCcrSequence 3 2 := ⟨Necklace.mk s₃, hs₃_mccr⟩
    let q₆ : MCcrSequence 3 2 := ⟨Necklace.mk s₆, hs₆_mccr⟩
    have hq₆ : P q₆ := by dsimp only [P, q₆]; rw [necklaceSeqPeriod_mk, hs₆_per]; decide
    have hq₃ : ¬ P q₃ := by dsimp only [P, q₃]; rw [necklaceSeqPeriod_mk, hs₃_per]; decide
    have hpos : 0 < Fintype.card {q : MCcrSequence 3 2 // P q} :=
      Fintype.card_pos_iff.mpr ⟨⟨q₆, hq₆⟩⟩
    have hlt : Fintype.card {q : MCcrSequence 3 2 // P q} < Fintype.card (MCcrSequence 3 2) :=
      Fintype.card_subtype_lt hq₃
    rw [← mCcrSeqCount_def, hcount] at hlt
    exact Nat.le_antisymm (Nat.le_of_lt_succ hlt) hpos
  refine ⟨hcount, hsum_mod1, by rw [hsum_mod1]; decide, hcan_sum, hs₃_mccr, hs₃_per, by decide⟩

end EnumerationAndPeriodDecomposition

end Papers.arxiv_2512_09655
