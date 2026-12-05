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

public import Papers.arxiv_2502_03345.Cycles

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# The Ducci Coefficients $a_{r,s}$ and Their $n = 3$ Specialization

This module defines the modular predecessor on `Fin n` (`Papers.arxiv_2502_03345.finModPred`) and
the Ducci
coefficients $a_{r,s}$ (`Papers.arxiv_2502_03345.coeff`) for general tuple length $n$, proves
their
recurrence, binomial formula for $0 \le r < n$, convolution identity, coordinate expansions of
iterates $D^r(\mathbf{u})$ (including the binomial expansion of $D^r(\mathbf{u})$ and its
corresponding decomposition for $a_{r,s}$), basic Ducci sequence evaluation, and the row sum
$2^r$. It then specializes to $n = 3$ with $a_r = a_{r,1}$, $b_r = a_{r,2}$, $c_r = a_{r,3}$
(`Papers.arxiv_2502_03345.coeffA`, `Papers.arxiv_2502_03345.coeffB`,
`Papers.arxiv_2502_03345.coeffC`), establishing the
$n = 3$ addition formulas, the row sum $a_r + b_r + c_r = 2^r$, and the complete modulo-$6$
difference relations.

## Indexing convention

In the paper, tuple indices $s \in \{1, \dots, n\}$ are $1$-indexed and reduced modulo $n$. In
Lean, tuples have domain `Fin n`, so `s : Fin n` is $0$-indexed (`0 ≤ s.val < n`) and corresponds
to the $(s + 1)$-st index of the paper:
- `Papers.arxiv_2502_03345.coeff n r 0` corresponds to $a_{r,1}$,
- `Papers.arxiv_2502_03345.coeff n r s` corresponds to $a_{r,s+1}$,
- `Papers.arxiv_2502_03345.coeff n r ⟨n - 1, _⟩` corresponds to $a_{r,n}$.

## Main declarations

- `Papers.arxiv_2502_03345.finModPred`, `Papers.arxiv_2502_03345.coeff`: modular predecessor on
  `Fin n` and the Ducci
  coefficients $a_{r, s+1}$.
- `Papers.arxiv_2502_03345.coeff_succ`, `Papers.arxiv_2502_03345.coeff_eq_add_sub_one`,
  `Papers.arxiv_2502_03345.coeff_eq_choose`,
  `Papers.arxiv_2502_03345.coeff_add`, `Papers.arxiv_2502_03345.sum_coeff`: recurrence, binomial
  formula for
  $0 \le r < n$, convolution identity, and coefficient sum $2^r$.
- `Papers.arxiv_2502_03345.map_iterate_apply`,
  `Papers.arxiv_2502_03345.map_iterate_apply_choose`,
  `Papers.arxiv_2502_03345.coeff_eq_sum_choose_coeff`: coordinate expansions of $D^r(\mathbf{u})$
  and the
  binomial-shifted coefficient identity $a_{r,s} = \sum_{i=0}^t \binom{t}{i} a_{r-t, s-i}$.
- `Papers.arxiv_2502_03345.map_iterate_basicTuple_apply`,
  `Papers.arxiv_2502_03345.map_iterate_basicTuple_three`:
  evaluation of the basic Ducci sequence $D^r(0, \dots, 0, 1)$.
- `Papers.arxiv_2502_03345.coeffA`, `Papers.arxiv_2502_03345.coeffB`,
  `Papers.arxiv_2502_03345.coeffC`: the $n = 3$ Ducci
  coefficients $a_r, b_r, c_r$.
- `Papers.arxiv_2502_03345.coeffA_add`, `Papers.arxiv_2502_03345.coeffB_add`,
  `Papers.arxiv_2502_03345.coeffC_add`,
  `Papers.arxiv_2502_03345.coeffA_add_coeffB_add_coeffC`: $n = 3$ addition formulas and
  coefficient sum.
- `Papers.arxiv_2502_03345.coeffThree_rel_mod_six`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_zero`..
  `Papers.arxiv_2502_03345.coeffThree_mod_six_five`:
  modulo-$6$
  relations among $a_r, b_r, c_r$.

## Source correspondence

- Section 2, lines 273–277: `Papers.arxiv_2502_03345.map_iterate_one_apply`,
  `Papers.arxiv_2502_03345.map_iterate_two_apply`,
  `Papers.arxiv_2502_03345.map_iterate_three_apply`
- Section 2, line 279: `Papers.arxiv_2502_03345.finModPred`, `Papers.arxiv_2502_03345.coeff`,
  `Papers.arxiv_2502_03345.map_iterate_apply`, `Papers.arxiv_2502_03345.map_iterate_apply_mul`,
  `Papers.arxiv_2502_03345.map_iterate_apply_sub`,
  `Papers.arxiv_2502_03345.map_iterate_apply_sub_mul`,
  `Papers.arxiv_2502_03345.map_iterate_apply_zero`,
  `Papers.arxiv_2502_03345.map_iterate_apply_zero_mul`,
  `Papers.arxiv_2502_03345.map_iterate_basicTuple_apply`,
  `Papers.arxiv_2502_03345.map_iterate_basicTuple_apply_rev`,
  `Papers.arxiv_2502_03345.map_iterate_basicTuple_last`
- Section 2, lines 281–288 (Theorem 5 of [Paper1]): `Papers.arxiv_2502_03345.coeff_succ`,
  `Papers.arxiv_2502_03345.coeff_eq_add_sub_one`, `Papers.arxiv_2502_03345.coeff_add`,
  `Papers.arxiv_2502_03345.coeff_eq_choose`, `Papers.arxiv_2502_03345.coeff_pred`
- Section 2, line 299 (Proposition 2.1 of [Dular] / [Wong]):
  `Papers.arxiv_2502_03345.map_iterate_apply_choose`
- Section 2, Lemma 2 (`\label{2nd_ars_sum}`, lines 301–304):
  `Papers.arxiv_2502_03345.coeff_eq_sum_choose_coeff`,
  `Papers.arxiv_2502_03345.coeff_eq_sum_choose_coeff_of_pos`
- Section 2, line 323 (Lemma 8 of [Paper3]): `Papers.arxiv_2502_03345.sum_coeff`
- Section 3, line 328: `Papers.arxiv_2502_03345.coeffA`, `Papers.arxiv_2502_03345.coeffB`,
  `Papers.arxiv_2502_03345.coeffC`,
  `Papers.arxiv_2502_03345.coeffA_succ`, `Papers.arxiv_2502_03345.coeffB_succ`,
  `Papers.arxiv_2502_03345.coeffC_succ`,
  `Papers.arxiv_2502_03345.map_iterate_basicTuple_three`
- Section 3, lines 330–335 (Corollary 7 of [Paper5]): `Papers.arxiv_2502_03345.coeffA_add`,
  `Papers.arxiv_2502_03345.coeffB_add`, `Papers.arxiv_2502_03345.coeffC_add`
- Section 3, Corollary (`\label{ars_sumto_n=3}`, lines 338–341):
  `Papers.arxiv_2502_03345.coeffA_add_coeffB_add_coeffC`
- Section 3, lines 343–357 (Lemma 8 of [Paper5]):
  `Papers.arxiv_2502_03345.coeffThree_rel_mod_six`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_zero`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_one`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_one_sub`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_two`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_three`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_three_sub`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_four`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_five`,
  `Papers.arxiv_2502_03345.coeffThree_mod_six_five_sub`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_03345

section GeneralCoefficients

variable {n : ℕ} {R : Type*}

/-- Modular predecessor on `Fin n`, sending `s` to `⟨(s.val + n - 1) % n, _⟩` (which coincides with
`s - 1` whenever `[NeZero n]`). -/
def finModPred (s : Fin n) : Fin n :=
  ⟨(s.val + n - 1) % n, Nat.mod_lt _ s.pos⟩

lemma finModPred_def (s : Fin n) :
    finModPred s = ⟨(s.val + n - 1) % n, Nat.mod_lt _ s.pos⟩ :=
  rfl

/-- Adding `1` to `finModPred s` in `Fin n` with `[NeZero n]` recovers `s`. -/
lemma finModPred_add_one [NeZero n] (s : Fin n) :
    finModPred s + 1 = s := by
  ext
  have hn : 0 < n := s.pos
  have h1 : s.val + n - 1 + 1 = s.val + n := by omega
  simp only [finModPred_def, Fin.add_def, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod, h1,
    Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

/-- In `Fin n` with `[NeZero n]`, `finModPred s` equals `s - 1`. -/
@[simp]
lemma finModPred_eq_sub_one [NeZero n] (s : Fin n) :
    finModPred s = s - 1 :=
  eq_sub_of_add_eq (finModPred_add_one s)

lemma finModPred_add_one_self [NeZero n] (s : Fin n) :
    finModPred (s + 1) = s := by
  rw [finModPred_eq_sub_one, add_sub_cancel_right]

/-- The Ducci coefficient $a_{r, s+1}$ (`Papers.arxiv_2502_03345.coeff n r s`), defined
recursively on
$r \in \mathbb{N}$ for $s \in \mathrm{Fin}\,n$ by $a_{0, 1} = 1$, $a_{0, s+1} = 0$ for
$s \ne 0$, and $a_{r+1, s+1} = a_{r, s+1} + a_{r, s}$ with the second index reduced modulo $n$. -/
def coeff (n : ℕ) : ℕ → Fin n → ℕ
  | 0, s => if s.val = 0 then 1 else 0
  | r + 1, s => coeff n r s + coeff n r (finModPred s)

lemma coeff_zero_mk (s : Fin n) :
    coeff n 0 s = if s.val = 0 then 1 else 0 :=
  rfl

lemma coeff_zero [NeZero n] (s : Fin n) :
    coeff n 0 s = if s = 0 then 1 else 0 := by
  rw [coeff_zero_mk]
  have hiff : s.val = 0 ↔ s = 0 := by
    rw [Fin.ext_iff, Fin.val_zero]
  simp only [hiff]

@[simp]
lemma coeff_zero_zero [NeZero n] : coeff n 0 0 = 1 :=
  rfl

lemma coeff_zero_of_ne_zero [NeZero n] {s : Fin n} (hs : s ≠ 0) :
    coeff n 0 s = 0 := by
  rw [coeff_zero, ite_eq_right_iff]
  exact fun h ↦ absurd h hs

lemma coeff_succ_mk (r : ℕ) (s : Fin n) :
    coeff n (r + 1) s = coeff n r s + coeff n r (finModPred s) :=
  rfl

/-- For `n > 0`, the Ducci coefficients satisfy the recurrence
$a_{r+1, s} = a_{r, s} + a_{r, s-1}$ in $\mathrm{Fin}\,n$. -/
lemma coeff_succ [NeZero n] (r : ℕ) (s : Fin n) :
    coeff n (r + 1) s = coeff n r s + coeff n r (s - 1) := by
  rw [coeff_succ_mk, finModPred_eq_sub_one]

/-- For $r \ge 1$ and `n > 0`, the Ducci coefficients satisfy
$a_{r, s} = a_{r-1, s} + a_{r-1, s-1}$ in $\mathrm{Fin}\,n$. -/
lemma coeff_eq_add_sub_one [NeZero n] {r : ℕ} (hr : 1 ≤ r) (s : Fin n) :
    coeff n r s = coeff n (r - 1) s + coeff n (r - 1) (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact coeff_succ k s

/-- For `n > 0` and any $r \in \mathbb{N}$, the sum of the Ducci coefficients at step $r$ is
$\sum_{s \in \mathrm{Fin}\,n} a_{r, s+1} = 2^r$. -/
lemma sum_coeff [NeZero n] (r : ℕ) :
    ∑ s : Fin n, coeff n r s = 2 ^ r := by
  induction r with
  | zero =>
    simp [coeff_zero]
  | succ r ih =>
    simp only [coeff_succ, Finset.sum_add_distrib]
    have hshift : (∑ s : Fin n, coeff n r (s - 1)) = ∑ s : Fin n, coeff n r s :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin n)) (coeff n r)
    rw [hshift, ih, pow_succ, mul_two]

/-- The $1$-st iterate of `Papers.arxiv_2502_03345.map` at entry $i$ is $u_i + u_{i + 1}$. -/
lemma map_iterate_one_apply [Add R] [NeZero n] (u : Fin n → R) (i : Fin n) :
    (map^[1] u) i = u i + u (i + 1) :=
  map_apply u i

/-- The $2$-nd iterate of `Papers.arxiv_2502_03345.map` at entry $i$ is
$u_i + 2 u_{i + 1} + u_{i + 2}$. -/
lemma map_iterate_two_apply [AddCommMonoid R] [NeZero n] (u : Fin n → R) (i : Fin n) :
    (map^[2] u) i = u i + 2 • u (i + 1) + u (i + 2) := by
  have h1 : (i + 1 + 1 : Fin n) = i + 2 := by
    ext
    simp [Fin.add_def, Nat.add_assoc]
  rw [Function.iterate_succ_apply', Function.iterate_one, map_apply, map_apply, map_apply, h1,
    two_nsmul]
  ac_rfl

/-- The $3$-rd iterate of `Papers.arxiv_2502_03345.map` at entry $i$ is
$u_i + 3 u_{i + 1} + 3 u_{i + 2} + u_{i + 3}$. -/
lemma map_iterate_three_apply [AddCommMonoid R] [NeZero n] (u : Fin n → R) (i : Fin n) :
    (map^[3] u) i = u i + 3 • u (i + 1) + 3 • u (i + 2) + u (i + 3) := by
  have h2 : (i + 1 + 1 : Fin n) = i + 2 := by ext; simp [Fin.add_def, Nat.add_assoc]
  have h3 : (i + 1 + 2 : Fin n) = i + 3 := by ext; simp [Fin.add_def, Nat.add_assoc]
  rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', map_apply,
    map_iterate_two_apply, map_iterate_two_apply, h2, h3]
  have h3l : ∀ x : R, 3 • x = x + 2 • x := fun x ↦ by rw [succ_nsmul', two_nsmul]
  have h3r : ∀ x : R, 3 • x = 2 • x + x := fun x ↦ by rw [succ_nsmul, two_nsmul]
  rw [h3l (u (i + 1)), h3r (u (i + 2))]
  ac_rfl

/-- Coordinate expansion of $D^r(\mathbf{u})$: for `n > 0` and any tuple $\mathbf{u} \in R^n$ over
an additive commutative monoid $R$, the $i$-th entry of $D^r(\mathbf{u})$ is
$\sum_{s \in \mathrm{Fin}\,n} a_{r, s+1} \cdot u_{i + s}$. -/
lemma map_iterate_apply [AddCommMonoid R] [NeZero n] (r : ℕ) (u : Fin n → R) (i : Fin n) :
    (map^[r] u) i = ∑ s : Fin n, coeff n r s • u (i + s) := by
  induction r generalizing i with
  | zero =>
    simp [coeff_zero]
  | succ r ih =>
    rw [Function.iterate_succ_apply', map_apply, ih i, ih (i + 1)]
    have hshift : (∑ s : Fin n, coeff n r s • u (i + 1 + s)) =
        ∑ s : Fin n, coeff n r (s - 1) • u (i + s) := by
      refine Fintype.sum_equiv (Equiv.addRight (1 : Fin n)) _ _ fun s ↦ ?_
      simp [add_assoc, add_comm 1 s]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coeff_succ, add_nsmul]

/-- Coordinate expansion of $D^r(\mathbf{u})$ over a semiring $R$:
$(D^r(\mathbf{u}))_i = \sum_{s \in \mathrm{Fin}\,n} a_{r, s+1} u_{i + s}$. -/
lemma map_iterate_apply_mul [Semiring R] [NeZero n] (r : ℕ) (u : Fin n → R) (i : Fin n) :
    (map^[r] u) i = ∑ s : Fin n, (coeff n r s : R) * u (i + s) := by
  rw [map_iterate_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [nsmul_eq_mul]

/-- Reindexed coordinate expansion of $D^r(\mathbf{u})$: the coefficient on $u_s$ in the $i$-th
entry of $D^r(\mathbf{u})$ is `coeff n r (s - i)`. -/
lemma map_iterate_apply_sub [AddCommMonoid R] [NeZero n] (r : ℕ) (u : Fin n → R) (i : Fin n) :
    (map^[r] u) i = ∑ s : Fin n, coeff n r (s - i) • u s := by
  rw [map_iterate_apply]
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ fun s ↦ ?_
  simp

/-- Reindexed coordinate expansion of $D^r(\mathbf{u})$ over a semiring $R$:
$(D^r(\mathbf{u}))_i = \sum_{s \in \mathrm{Fin}\,n} a_{r, (s - i) + 1} u_s$. -/
lemma map_iterate_apply_sub_mul [Semiring R] [NeZero n] (r : ℕ) (u : Fin n → R) (i : Fin n) :
    (map^[r] u) i = ∑ s : Fin n, (coeff n r (s - i) : R) * u s := by
  rw [map_iterate_apply_sub]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [nsmul_eq_mul]

/-- First-entry coordinate expansion of $D^r(\mathbf{u})$: `coeff n r s` is the coefficient on
$u_s$ in $(D^r(\mathbf{u}))_0$. -/
lemma map_iterate_apply_zero [AddCommMonoid R] [NeZero n] (r : ℕ) (u : Fin n → R) :
    (map^[r] u) 0 = ∑ s : Fin n, coeff n r s • u s := by
  rw [map_iterate_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [zero_add]

/-- First-entry coordinate expansion of $D^r(\mathbf{u})$ over a semiring $R$:
$(D^r(\mathbf{u}))_0 = \sum_{s \in \mathrm{Fin}\,n} a_{r, s+1} u_s$. -/
lemma map_iterate_apply_zero_mul [Semiring R] [NeZero n] (r : ℕ) (u : Fin n → R) :
    (map^[r] u) 0 = ∑ s : Fin n, (coeff n r s : R) * u s := by
  rw [map_iterate_apply_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [nsmul_eq_mul]

/-- For `n > 0`, the $i$-th entry of the $r$-th basic Ducci iterate $D^r(0, \dots, 0, 1)$ in
$\mathbb{Z}_m^n$ is `coeff n r ⟨n - 1 - i.val, _⟩`. -/
lemma map_iterate_basicTuple_apply [NeZero n] (m r : ℕ) (i : Fin n) :
    (map^[r] (basicTuple m n)) i = (coeff n r ⟨n - 1 - i.val, by omega⟩ : ZMod m) := by
  rw [map_iterate_apply_sub]
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hsum : ∑ s : Fin n, coeff n r (s - i) • basicTuple m n s =
      coeff n r (last - i) • basicTuple m n last := by
    refine Fintype.sum_eq_single last fun s hs ↦ ?_
    have hs_ne : s.val + 1 ≠ n := by
      intro heq
      apply hs
      ext
      dsimp [last]
      omega
    simp [basicTuple_apply, hs_ne]
  rw [hsum, basicTuple_last, nsmul_eq_mul, mul_one]
  have hsub : last - i = ⟨n - 1 - i.val, by omega⟩ := by
    rw [sub_eq_iff_eq_add]
    ext
    simp [Fin.add_def, last, Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.isLt),
      Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)]
  rw [hsub]

/-- Basic Ducci sequence formula expressed via `Fin.rev`:
$(D^r(0, \dots, 0, 1))_i = a_{r, \mathrm{rev}(i) + 1}$. -/
lemma map_iterate_basicTuple_apply_rev [NeZero n] (m r : ℕ) (i : Fin n) :
    (map^[r] (basicTuple m n)) i = (coeff n r i.rev : ZMod m) := by
  rw [map_iterate_basicTuple_apply]
  congr 2
  ext
  simp only [Fin.val_rev]
  omega

/-- The last entry of $D^r(0, \dots, 0, 1)$ is $a_{r, 1}$ (`Papers.arxiv_2502_03345.coeff n r 0`).
-/
@[simp]
lemma map_iterate_basicTuple_last [NeZero n] (m r : ℕ) :
    (map^[r] (basicTuple m n)) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ =
      (coeff n r 0 : ZMod m) := by
  rw [map_iterate_basicTuple_apply]
  congr 2
  ext
  simp

end GeneralCoefficients

section BinomialAndConvolution

variable {n : ℕ} {R : Type*}

/-- For $0 \le r < n$ and any $s \in \mathrm{Fin}\,n$, the Ducci coefficient $a_{r, s + 1}$ equals
the binomial coefficient $\binom{r}{s}$. -/
lemma coeff_eq_choose {r : ℕ} (hr : r < n) (s : Fin n) :
    coeff n r s = r.choose s.val := by
  induction r generalizing s with
  | zero =>
    rcases s with ⟨val, isLt⟩
    rcases val with _ | val <;> simp [coeff_zero_mk]
  | succ r ih =>
    have hr' : r < n := Nat.lt_of_succ_lt hr
    rw [coeff_succ_mk, ih hr' s, ih hr' (finModPred s)]
    rcases s with ⟨val, isLt⟩
    rcases val with _ | val
    · have hpred : (finModPred ⟨0, isLt⟩).val = n - 1 := by
        simp [finModPred_def, Nat.mod_eq_of_lt (Nat.sub_lt (by omega) Nat.one_pos)]
      have hgt : r < n - 1 := by omega
      rw [hpred, Nat.choose_eq_zero_of_lt hgt]
      simp
    · have hpred : (finModPred ⟨val + 1, isLt⟩).val = val := by
        have h1 : val + 1 + n - 1 = val + n := by omega
        have hlt : val < n := by omega
        simp [finModPred_def, h1, Nat.mod_eq_of_lt hlt]
      rw [hpred, Nat.choose_succ_succ, add_comm]

/-- For `n > 0` and any $s \in \mathrm{Fin}\,n$, the Ducci coefficient at $r = n - 1$ is
$a_{n - 1, s + 1} = \binom{n - 1}{s}$. -/
lemma coeff_pred [NeZero n] (s : Fin n) :
    coeff n (n - 1) s = (n - 1).choose s.val :=
  coeff_eq_choose (Nat.sub_lt (NeZero.pos n) Nat.one_pos) s

/-- Convolution formula for the Ducci coefficients: for `n > 0`, all $r, t \in \mathbb{N}$, and all
$s \in \mathrm{Fin}\,n$, $a_{r + t, s + 1} = \sum_{i \in \mathrm{Fin}\,n} a_{t, i + 1}
a_{r, (s - i) + 1}$. -/
lemma coeff_add [NeZero n] (r t : ℕ) (s : Fin n) :
    coeff n (r + t) s = ∑ i : Fin n, coeff n t i * coeff n r (s - i) := by
  induction r generalizing s with
  | zero =>
    rw [zero_add]
    have hsum : ∑ i : Fin n, coeff n t i * coeff n 0 (s - i) =
        coeff n t s * coeff n 0 (s - s) := by
      refine Fintype.sum_eq_single s fun i hi ↦ ?_
      have hne : s - i ≠ 0 := sub_ne_zero.mpr hi.symm
      rw [coeff_zero_of_ne_zero hne, mul_zero]
    rw [hsum, sub_self, coeff_zero_zero, mul_one]
  | succ r ih =>
    rw [Nat.succ_add, coeff_succ, ih s, ih (s - 1), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_right_comm s 1 i, ← mul_add, ← coeff_succ]

private lemma sum_range_choose_succ_nsmul [AddCommMonoid R] (t : ℕ) (f : ℕ → R) :
    (∑ i ∈ Finset.range (t + 1), t.choose i • f i) +
        (∑ i ∈ Finset.range (t + 1), t.choose i • f (i + 1)) =
      ∑ i ∈ Finset.range (t + 2), (t + 1).choose i • f i := by
  rw [Finset.sum_range_succ' (fun i ↦ t.choose i • f i) t,
    Finset.sum_range_succ (fun i ↦ t.choose i • f (i + 1)) t,
    Finset.sum_range_succ' (fun i ↦ (t + 1).choose i • f i) (t + 1),
    Finset.sum_range_succ (fun i ↦ (t + 1).choose (i + 1) • f (i + 1)) t]
  have hmid :
      (∑ i ∈ Finset.range t, t.choose (i + 1) • f (i + 1)) +
          (∑ i ∈ Finset.range t, t.choose i • f (i + 1)) =
        ∑ i ∈ Finset.range t, (t + 1).choose (i + 1) • f (i + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_nsmul, Nat.add_comm (t.choose (i + 1)), Nat.choose_succ_succ]
  have h0 : t.choose 0 • f 0 = (t + 1).choose 0 • f 0 := by simp
  have ht : t.choose t • f (t + 1) = (t + 1).choose (t + 1) • f (t + 1) := by simp
  rw [← hmid, h0, ht]
  ac_rfl

/-- Binomial coordinate expansion of $D^r(\mathbf{u})$: for `n > 0` and any tuple
$\mathbf{u} \in R^n$ over an additive commutative monoid $R$, the $i$-th entry of $D^r(\mathbf{u})$
is $\sum_{j = 0}^r \binom{r}{j} \cdot u_{i + j}$ (with indices taken modulo $n$). -/
lemma map_iterate_apply_choose [AddCommMonoid R] [NeZero n] (r : ℕ) (u : Fin n → R)
    (i : Fin n) :
    (map^[r] u) i = ∑ j ∈ Finset.range (r + 1), r.choose j • u (i + Fin.ofNat n j) := by
  induction r generalizing i with
  | zero =>
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', map_apply, ih i, ih (i + 1)]
    have hshift :
        ∑ j ∈ Finset.range (r + 1), r.choose j • u (i + 1 + Fin.ofNat n j) =
          ∑ j ∈ Finset.range (r + 1), r.choose j • u (i + Fin.ofNat n (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      ext
      simp [Fin.add_def, Nat.add_comm 1 j, Nat.add_assoc]
    rw [hshift, sum_range_choose_succ_nsmul r (fun j ↦ u (i + Fin.ofNat n j))]

private lemma coeff_eq_sum_choose_coeff_succ [NeZero n] {r t : ℕ} (ht : t + 1 ≤ r) (s : Fin n)
    (ih : coeff n r s =
      ∑ i ∈ Finset.range (t + 1), t.choose i * coeff n (r - t) (s - Fin.ofNat n i)) :
    coeff n r s =
      ∑ i ∈ Finset.range (t + 2),
        (t + 1).choose i * coeff n (r - (t + 1)) (s - Fin.ofNat n i) := by
  rw [ih]
  have hr_sub : 1 ≤ r - t := by omega
  have hsplit :
      ∑ i ∈ Finset.range (t + 1), t.choose i * coeff n (r - t) (s - Fin.ofNat n i) =
        (∑ i ∈ Finset.range (t + 1),
            t.choose i • coeff n (r - (t + 1)) (s - Fin.ofNat n i)) +
          ∑ i ∈ Finset.range (t + 1),
            t.choose i • coeff n (r - (t + 1)) (s - Fin.ofNat n (i + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_eq_add_sub_one hr_sub, mul_add, smul_eq_mul, smul_eq_mul]
    have hsub : s - Fin.ofNat n i - 1 = s - Fin.ofNat n (i + 1) := by
      rw [sub_sub]
      congr 1
      ext
      simp [Fin.add_def]
    rw [show r - t - 1 = r - (t + 1) by omega, hsub]
  rw [hsplit, sum_range_choose_succ_nsmul t
    (fun i ↦ coeff n (r - (t + 1)) (s - Fin.ofNat n i))]
  simp only [smul_eq_mul]

/-- Binomial-shifted decomposition of the Ducci coefficients: for `n > 0`, $t \le r$, and
$s \in \mathrm{Fin}\,n$,
$a_{r, s + 1} = \sum_{i = 0}^t \binom{t}{i} a_{r - t, (s - i) + 1}$. -/
lemma coeff_eq_sum_choose_coeff [NeZero n] {r t : ℕ} (ht : t ≤ r) (s : Fin n) :
    coeff n r s =
      ∑ i ∈ Finset.range (t + 1), t.choose i * coeff n (r - t) (s - Fin.ofNat n i) := by
  induction t generalizing s with
  | zero =>
    simp
  | succ t ih =>
    exact coeff_eq_sum_choose_coeff_succ ht s (ih (Nat.le_of_succ_le ht) s)

/-- Binomial-shifted decomposition of the Ducci coefficients under the hypothesis $0 < t < r$:
for `n > 0` and $s \in \mathrm{Fin}\,n$,
$a_{r, s + 1} = \sum_{i = 0}^t \binom{t}{i} a_{r - t, (s - i) + 1}$. -/
lemma coeff_eq_sum_choose_coeff_of_pos [NeZero n] {r t : ℕ} (ht0 : 0 < t) (htr : t < r)
    (s : Fin n) :
    coeff n r s =
      ∑ i ∈ Finset.range (t + 1), t.choose i * coeff n (r - t) (s - Fin.ofNat n i) := by
  induction t, ht0 using Nat.le_induction with
  | base =>
    rw [coeff_eq_add_sub_one (by omega : 1 ≤ r) s, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Fin.ofNat n 0 = 0 := by ext; simp
    have h1 : Fin.ofNat n 1 = 1 := by ext; simp
    rw [h0, h1]
    simp only [Nat.choose_zero_right, Nat.choose_self, one_mul, sub_zero]
  | succ t _ ih =>
    exact coeff_eq_sum_choose_coeff_succ htr.le s (ih (Nat.lt_of_succ_lt htr))

end BinomialAndConvolution

section LengthThree

variable {R : Type*}

/-- The first Ducci coefficient $a_r = a_{r, 1}$ for $n = 3$. -/
def coeffA (r : ℕ) : ℕ :=
  coeff 3 r 0

/-- The second Ducci coefficient $b_r = a_{r, 2}$ for $n = 3$. -/
def coeffB (r : ℕ) : ℕ :=
  coeff 3 r 1

/-- The third Ducci coefficient $c_r = a_{r, 3}$ for $n = 3$. -/
def coeffC (r : ℕ) : ℕ :=
  coeff 3 r 2

lemma coeffA_def (r : ℕ) : coeffA r = coeff 3 r 0 := rfl
lemma coeffB_def (r : ℕ) : coeffB r = coeff 3 r 1 := rfl
lemma coeffC_def (r : ℕ) : coeffC r = coeff 3 r 2 := rfl

@[simp] lemma coeffA_zero : coeffA 0 = 1 := rfl
@[simp] lemma coeffB_zero : coeffB 0 = 0 := rfl
@[simp] lemma coeffC_zero : coeffC 0 = 0 := rfl

/-- Recurrence for $a_r$ when $n = 3$: $a_{r + 1} = a_r + c_r$. -/
lemma coeffA_succ (r : ℕ) : coeffA (r + 1) = coeffA r + coeffC r := rfl

/-- Recurrence for $b_r$ when $n = 3$: $b_{r + 1} = b_r + a_r$. -/
lemma coeffB_succ (r : ℕ) : coeffB (r + 1) = coeffB r + coeffA r := rfl

/-- Recurrence for $c_r$ when $n = 3$: $c_{r + 1} = c_r + b_r$. -/
lemma coeffC_succ (r : ℕ) : coeffC (r + 1) = coeffC r + coeffB r := rfl

@[simp] lemma coeffA_one : coeffA 1 = 1 := rfl
@[simp] lemma coeffB_one : coeffB 1 = 1 := rfl
@[simp] lemma coeffC_one : coeffC 1 = 0 := rfl
@[simp] lemma coeffA_two : coeffA 2 = 1 := rfl
@[simp] lemma coeffB_two : coeffB 2 = 2 := rfl
@[simp] lemma coeffC_two : coeffC 2 = 1 := rfl
@[simp] lemma coeffA_three : coeffA 3 = 2 := rfl
@[simp] lemma coeffB_three : coeffB 3 = 3 := rfl
@[simp] lemma coeffC_three : coeffC 3 = 3 := rfl
@[simp] lemma coeffA_four : coeffA 4 = 5 := rfl
@[simp] lemma coeffB_four : coeffB 4 = 5 := rfl
@[simp] lemma coeffC_four : coeffC 4 = 6 := rfl
@[simp] lemma coeffA_five : coeffA 5 = 11 := rfl
@[simp] lemma coeffB_five : coeffB 5 = 10 := rfl
@[simp] lemma coeffC_five : coeffC 5 = 11 := rfl

/-- Table of values of $(a_r, b_r, c_r)$ for $0 \le r \le 5$. -/
lemma coeffThree_table :
    (coeffA 0, coeffB 0, coeffC 0) = (1, 0, 0) ∧
    (coeffA 1, coeffB 1, coeffC 1) = (1, 1, 0) ∧
    (coeffA 2, coeffB 2, coeffC 2) = (1, 2, 1) ∧
    (coeffA 3, coeffB 3, coeffC 3) = (2, 3, 3) ∧
    (coeffA 4, coeffB 4, coeffC 4) = (5, 5, 6) ∧
    (coeffA 5, coeffB 5, coeffC 5) = (11, 10, 11) := by
  decide

/-- The sum of the three $n = 3$ Ducci coefficients is $a_r + b_r + c_r = 2^r$. -/
lemma coeffA_add_coeffB_add_coeffC (r : ℕ) :
    coeffA r + coeffB r + coeffC r = 2 ^ r := by
  have h := sum_coeff (n := 3) r
  rw [Fin.sum_univ_three] at h
  exact h

/-- For $n = 3$, the $r$-th iterate of the basic tuple $(0, 0, 1) \in \mathbb{Z}_m^3$ is
$(c_r, b_r, a_r)$. -/
lemma map_iterate_basicTuple_three (m r : ℕ) :
    (map^[r]) (basicTuple m 3) =
      ![(coeffC r : ZMod m), (coeffB r : ZMod m), (coeffA r : ZMod m)] := by
  ext i
  fin_cases i <;> rw [map_iterate_basicTuple_apply] <;> rfl

/-- Coordinate expansion of the $0$-th entry of $D^r(\mathbf{u})$ for $n = 3$:
$(D^r(\mathbf{u}))_0 = a_r \cdot u_0 + b_r \cdot u_1 + c_r \cdot u_2$. -/
lemma map_iterate_three_apply_zero [AddCommMonoid R] (r : ℕ) (u : Fin 3 → R) :
    (map^[r] u) 0 = coeffA r • u 0 + coeffB r • u 1 + coeffC r • u 2 := by
  rw [map_iterate_apply_zero, Fin.sum_univ_three]
  rfl

/-- Coordinate expansion of the $1$-st entry of $D^r(\mathbf{u})$ for $n = 3$:
$(D^r(\mathbf{u}))_1 = c_r \cdot u_0 + a_r \cdot u_1 + b_r \cdot u_2$. -/
lemma map_iterate_three_apply_one [AddCommMonoid R] (r : ℕ) (u : Fin 3 → R) :
    (map^[r] u) 1 = coeffC r • u 0 + coeffA r • u 1 + coeffB r • u 2 := by
  rw [map_iterate_apply_sub, Fin.sum_univ_three]
  rfl

/-- Coordinate expansion of the $2$-nd entry of $D^r(\mathbf{u})$ for $n = 3$:
$(D^r(\mathbf{u}))_2 = b_r \cdot u_0 + c_r \cdot u_1 + a_r \cdot u_2$. -/
lemma map_iterate_three_apply_two [AddCommMonoid R] (r : ℕ) (u : Fin 3 → R) :
    (map^[r] u) 2 = coeffB r • u 0 + coeffC r • u 1 + coeffA r • u 2 := by
  rw [map_iterate_apply_sub, Fin.sum_univ_three]
  rfl

/-- Addition formula for $a_{r + t}$ when $n = 3$: for all $r, t \in \mathbb{N}$,
$a_{r + t} = a_t a_r + b_t c_r + c_t b_r$. -/
lemma coeffA_add (r t : ℕ) :
    coeffA (r + t) = coeffA t * coeffA r + coeffB t * coeffC r + coeffC t * coeffB r := by
  rw [coeffA_def, coeff_add, Fin.sum_univ_three]
  rfl

/-- Addition formula for $b_{r + t}$ when $n = 3$: for all $r, t \in \mathbb{N}$,
$b_{r + t} = a_t b_r + b_t a_r + c_t c_r$. -/
lemma coeffB_add (r t : ℕ) :
    coeffB (r + t) = coeffA t * coeffB r + coeffB t * coeffA r + coeffC t * coeffC r := by
  rw [coeffB_def, coeff_add, Fin.sum_univ_three]
  rfl

/-- Addition formula for $c_{r + t}$ when $n = 3$: for all $r, t \in \mathbb{N}$,
$c_{r + t} = a_t c_r + b_t b_r + c_t a_r$. -/
lemma coeffC_add (r t : ℕ) :
    coeffC (r + t) = coeffA t * coeffC r + coeffB t * coeffB r + coeffC t * coeffA r := by
  rw [coeffC_def, coeff_add, Fin.sum_univ_three]
  rfl

/-- Complete modulo-$6$ characterization of the relations among the $n = 3$ Ducci coefficients
$a_r, b_r, c_r$ for every $r \in \mathbb{N}$. -/
theorem coeffThree_rel_mod_six (r : ℕ) :
    (r % 6 = 0 → coeffA r = coeffB r + 1 ∧ coeffA r = coeffC r + 1) ∧
    (r % 6 = 1 → coeffC r + 1 = coeffA r ∧ coeffC r + 1 = coeffB r) ∧
    (r % 6 = 2 → coeffB r = coeffA r + 1 ∧ coeffB r = coeffC r + 1) ∧
    (r % 6 = 3 → coeffA r + 1 = coeffB r ∧ coeffA r + 1 = coeffC r) ∧
    (r % 6 = 4 → coeffC r = coeffA r + 1 ∧ coeffC r = coeffB r + 1) ∧
    (r % 6 = 5 → coeffB r + 1 = coeffA r ∧ coeffB r + 1 = coeffC r) := by
  induction r with
  | zero =>
    refine ⟨fun _ ↦ by simp, fun h ↦ by omega, fun h ↦ by omega,
      fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  | succ r ih =>
    rcases ih with ⟨h0, h1, h2, h3, h4, h5⟩
    rw [coeffA_succ, coeffB_succ, coeffC_succ]
    refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩
    · have := h5 (by omega); omega
    · have := h0 (by omega); omega
    · have := h1 (by omega); omega
    · have := h2 (by omega); omega
    · have := h3 (by omega); omega
    · have := h4 (by omega); omega

/-- When $r \equiv 0 \pmod 6$, $a_r = b_r + 1 = c_r + 1$. -/
lemma coeffThree_mod_six_zero {r : ℕ} (hr : r % 6 = 0) :
    coeffA r = coeffB r + 1 ∧ coeffA r = coeffC r + 1 :=
  (coeffThree_rel_mod_six r).1 hr

/-- When $r \equiv 1 \pmod 6$, $c_r + 1 = a_r = b_r$. -/
lemma coeffThree_mod_six_one {r : ℕ} (hr : r % 6 = 1) :
    coeffC r + 1 = coeffA r ∧ coeffC r + 1 = coeffB r :=
  (coeffThree_rel_mod_six r).2.1 hr

/-- Subtraction form for $r \equiv 1 \pmod 6$: $c_r = a_r - 1 = b_r - 1$ (with
$a_r, b_r \ge 1$, so neither natural subtraction underflows). -/
lemma coeffThree_mod_six_one_sub {r : ℕ} (hr : r % 6 = 1) :
    coeffC r = coeffA r - 1 ∧ coeffC r = coeffB r - 1 := by
  have h := coeffThree_mod_six_one hr
  omega

/-- When $r \equiv 2 \pmod 6$, $b_r = a_r + 1 = c_r + 1$. -/
lemma coeffThree_mod_six_two {r : ℕ} (hr : r % 6 = 2) :
    coeffB r = coeffA r + 1 ∧ coeffB r = coeffC r + 1 :=
  (coeffThree_rel_mod_six r).2.2.1 hr

/-- When $r \equiv 3 \pmod 6$, $a_r + 1 = b_r = c_r$. -/
lemma coeffThree_mod_six_three {r : ℕ} (hr : r % 6 = 3) :
    coeffA r + 1 = coeffB r ∧ coeffA r + 1 = coeffC r :=
  (coeffThree_rel_mod_six r).2.2.2.1 hr

/-- Subtraction form for $r \equiv 3 \pmod 6$: $a_r = b_r - 1 = c_r - 1$ (with
$b_r, c_r \ge 1$, so neither natural subtraction underflows). -/
lemma coeffThree_mod_six_three_sub {r : ℕ} (hr : r % 6 = 3) :
    coeffA r = coeffB r - 1 ∧ coeffA r = coeffC r - 1 := by
  have h := coeffThree_mod_six_three hr
  omega

/-- When $r \equiv 4 \pmod 6$, $c_r = a_r + 1 = b_r + 1$. -/
lemma coeffThree_mod_six_four {r : ℕ} (hr : r % 6 = 4) :
    coeffC r = coeffA r + 1 ∧ coeffC r = coeffB r + 1 :=
  (coeffThree_rel_mod_six r).2.2.2.2.1 hr

/-- When $r \equiv 5 \pmod 6$, $b_r + 1 = a_r = c_r$. -/
lemma coeffThree_mod_six_five {r : ℕ} (hr : r % 6 = 5) :
    coeffB r + 1 = coeffA r ∧ coeffB r + 1 = coeffC r :=
  (coeffThree_rel_mod_six r).2.2.2.2.2 hr

/-- Subtraction form for $r \equiv 5 \pmod 6$: $b_r = a_r - 1 = c_r - 1$ (with
$a_r, c_r \ge 1$, so neither natural subtraction underflows). -/
lemma coeffThree_mod_six_five_sub {r : ℕ} (hr : r % 6 = 5) :
    coeffB r = coeffA r - 1 ∧ coeffB r = coeffC r - 1 := by
  have h := coeffThree_mod_six_five hr
  omega

end LengthThree

end Papers.arxiv_2502_03345
