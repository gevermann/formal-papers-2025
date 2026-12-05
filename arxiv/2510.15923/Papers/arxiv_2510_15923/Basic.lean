module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Sided $k$-bonacci Numbers, Scalar $k$-Zeckendorf, and $k$-bonacci Vectors

This module establishes the two-sided $k$-bonacci sequence, the scalar $k$-Zeckendorf theorem and
greedy algorithm, and the $k$-bonacci vectors in $\mathbb{Z}^{k-1}$ together with their projection
map under standard Lean axioms.

## Main declarations

- **Two-sided $k$-bonacci numbers**: `kbonacci`, `kbonacciNat`, initial power-of-two growth,
  strict monotonicity on $\{n \ge 2\}$, and specialization to `Nat.fib` at $k = 2$.
- **Scalar $k$-Zeckendorf theorem and greedy algorithm**: `IsKZeckendorfRep`, `kZeckendorfEval`,
  `kbonacciGreedy`, `existsUnique_kZeckendorfRep`, `kZeckendorfEquiv`, and bounded-support
  characterization `supp_le_iff_kZeckendorfEval_lt`.
- **$k$-bonacci vectors and projection map**: `kbonacciVec`, `vecRepEval`, `IsSatisfyingRep`,
  `IsSatisfyingRepOf`, `IsNearlySatisfyingRep`, `kbonacciDot`, `kbonacciProj`, and projection
  congruences (`kbonacciDot_kbonacciVec_modEq`, `kbonacciDot_sum_kbonacciVec_modEq`,
  `kbonacciProj_vecRepEval`).

## Source correspondence

- Definitions 1.1, 1.3, 1.4, 1.6, 1.7: `kbonacci`, `kbonacciGreedy`, `kbonacciVec`,
  `IsSatisfyingRep`, `IsNearlySatisfyingRep`, `kbonacciProj`.
- Theorem 1.2 and Lemma 1.8: `existsUnique_kZeckendorfRep`, `kbonacciDot_sum_kbonacciVec_modEq`.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

/-! ### Two-Sided Linear Recurrence Engine -/

theorem sum_Icc_shift {M : Type*} [AddCommMonoid M] (a b d : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc (a + d) (b + d), f i = ∑ t ∈ Finset.Icc a b, f (t + d) :=
  Finset.sum_nbij' (· - d) (· + d)
    (fun i hi => by have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun t ht => by have := Finset.mem_Icc.mp ht; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun i hi => by have := Finset.mem_Icc.mp hi; omega)
    (fun _ _ => by omega)
    (fun i hi => by have := Finset.mem_Icc.mp hi; congr 1; omega)

theorem Icc_insert_left {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert a (Finset.Icc (a + 1) (b + 1)) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

theorem Icc_insert_right {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private def recurrenceShift (k' : ℕ) {M : Type*} [AddCommGroup M] :
    Equiv.Perm (Fin (k' + 1) → M) where
  toFun u j := if h : j.1 < k' then u ⟨j.1 + 1, by omega⟩ else ∑ i : Fin (k' + 1), u i
  invFun w j :=
    if j.1 = 0 then w ⟨k', by omega⟩ - ∑ i : Fin k', w i.castSucc else w ⟨j.1 - 1, by omega⟩
  left_inv u := by
    ext j; dsimp only
    by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj
      simp only [hj, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte]
      have hs : (∑ i : Fin k', (if h : (i.castSucc).1 < k' then
          u ⟨(i.castSucc).1 + 1, by omega⟩ else ∑ r : Fin (k' + 1), u r)) =
          ∑ i : Fin k', u i.succ :=
        Finset.sum_congr rfl fun i _ => by simp [Fin.is_lt]; rfl
      rw [hs, Fin.sum_univ_succ, hj0]; abel
    · have hlt : j.1 - 1 < k' := by omega
      simp only [hj, ↓reduceIte, hlt, ↓reduceDIte]; exact congrArg u (Fin.ext (by dsimp; omega))
  right_inv w := by
    ext j; dsimp only
    by_cases hj : j.1 < k'
    · simp [hj]
    · have hjk : j = ⟨k', by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hj, ↓reduceDIte]; rw [Fin.sum_univ_succ]
      have hs : (∑ i : Fin k', (if (i.succ).1 = 0 then
          w ⟨k', by omega⟩ - ∑ r : Fin k', w r.castSucc else w ⟨(i.succ).1 - 1, by omega⟩)) =
          ∑ i : Fin k', w i.castSucc :=
        Finset.sum_congr rfl fun i _ => by
          have hne : (i.succ).1 ≠ 0 := Fin.val_ne_of_ne (Fin.succ_ne_zero i)
          simp only [hne, ↓reduceIte]; rfl
      have h0 : (0 : Fin (k' + 1)).1 = 0 := rfl
      simp only [h0, ↓reduceIte, hs, sub_add_cancel, hjk]

private theorem recurrenceShift_lt {k' : ℕ} {M : Type*} [AddCommGroup M]
    (u : Fin (k' + 1) → M) {r : ℕ} (hr : r < k') :
    recurrenceShift k' u ⟨r, by omega⟩ = u ⟨r + 1, by omega⟩ := by simp [recurrenceShift, hr]

private theorem recurrenceShift_top {k' : ℕ} {M : Type*} [AddCommGroup M]
    (u : Fin (k' + 1) → M) :
    recurrenceShift k' u ⟨k', by omega⟩ = ∑ i : Fin (k' + 1), u i := by simp [recurrenceShift]

private def recurrenceSeq (k' : ℕ) {M : Type*} [AddCommGroup M]
    (init : Fin (k' + 1) → M) (m : ℤ) : M :=
  ((recurrenceShift k' ^ m) init) 0

private theorem recurrenceShift_zpow_apply (k' : ℕ) {M : Type*} [AddCommGroup M]
    (init : Fin (k' + 1) → M) :
    ∀ (r : ℕ) (_ : r ≤ k') (m : ℤ),
      ((recurrenceShift k' ^ m) init) ⟨r, by omega⟩ = recurrenceSeq k' init (m + r)
  | 0, _, m => by simp [recurrenceSeq]
  | r + 1, hr, m => by
      have step := recurrenceShift_zpow_apply k' init r (by omega) (1 + m)
      have hz : ((recurrenceShift k' ^ (1 + m)) init) ⟨r, by omega⟩ =
          recurrenceShift k' ((recurrenceShift k' ^ m) init) ⟨r, by omega⟩ := by
        rw [zpow_add, zpow_one]; rfl
      rw [hz, recurrenceShift_lt _ (by omega)] at step
      rwa [show (1 + m : ℤ) + (r : ℤ) = m + ((r + 1 : ℕ) : ℤ) by push_cast; ring] at step

private theorem recurrenceSeq_init (k' : ℕ) {M : Type*} [AddCommGroup M]
    (init : Fin (k' + 1) → M) (j : Fin (k' + 1)) : recurrenceSeq k' init j.1 = init j := by
  simpa using (recurrenceShift_zpow_apply k' init j.1 (by omega) 0).symm

private theorem recurrenceSeq_recurrence (k' : ℕ) {M : Type*} [AddCommGroup M]
    (init : Fin (k' + 1) → M) (n : ℤ) :
    recurrenceSeq k' init n = ∑ j ∈ Finset.Icc 1 (k' + 1), recurrenceSeq k' init (n - j) := by
  let m : ℤ := n - (k' + 1 : ℕ)
  have htop := recurrenceShift_zpow_apply k' init k' (le_refl k') (1 + m)
  have hz : ((recurrenceShift k' ^ (1 + m)) init) ⟨k', by omega⟩ =
      recurrenceShift k' ((recurrenceShift k' ^ m) init) ⟨k', by omega⟩ := by
    rw [zpow_add, zpow_one]; rfl
  rw [hz, recurrenceShift_top] at htop
  rw [show (1 + m : ℤ) + (k' : ℤ) = n by dsimp [m]; omega] at htop; rw [← htop]
  rw [Finset.sum_congr rfl fun i _ => recurrenceShift_zpow_apply k' init i.1 (by omega) m]
  refine Finset.sum_nbij' (fun i : Fin (k' + 1) => k' + 1 - i.1)
    (fun j => ⟨k' - min (j - 1) k', by omega⟩)
    (fun i _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun i _ => Fin.ext (by dsimp; omega))
    (fun j hj => by dsimp; have := Finset.mem_Icc.mp hj; omega) fun i _ => ?_
  have hi : i.1 ≤ k' := by omega
  dsimp [m]; congr 1; omega

theorem k_step_closed_forall {k : ℕ} (hk : 1 ≤ k) (f : ℤ → ℤ)
    (P : ℤ → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hneg : ∀ a, P a → P (-a)) (hrec : ∀ n : ℤ, f n = ∑ j ∈ Finset.Icc 1 k, f (n - j))
    (a : ℤ) (hinit : ∀ d : ℕ, d < k → P (f (a + d))) (n : ℤ) : P (f n) := by
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → ℤ), (∀ x ∈ s, P (g x)) → P (∑ x ∈ s, g x) := by
    intro s g hg; classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert x s hxs ih =>
      rw [Finset.sum_insert hxs]
      exact hadd _ _ (hg x (Finset.mem_insert_self x s))
        (ih fun y hy => hg y (Finset.mem_insert_of_mem hy))
  have hfwd : ∀ d : ℕ, P (f (a + d)) := fun d => by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hd : d < k
      · exact hinit d hd
      · rw [hrec (a + d)]; refine hsum _ _ fun j hj => ?_
        have := Finset.mem_Icc.mp hj
        rw [show a + (d : ℤ) - j = a + ((d - j : ℕ) : ℤ) by omega]; exact ih (d - j) (by omega)
  have hbwd : ∀ d : ℕ, P (f (a - d)) := fun d => by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hd : d = 0
      · subst hd; simpa using hfwd 0
      · have hstep := hrec (a - d + k)
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk', Icc_insert_right (by omega), ← hk', Finset.sum_insert (by simp; omega)] at hstep
        have hfn : f (a - d) = f (a - d + k) + -∑ j ∈ Finset.Icc 1 (k - 1), f (a - d + k - j) := by
          rw [show a - (d : ℤ) + k - k = a - d by ring] at hstep; linarith
        rw [hfn]; refine hadd _ _ ?_ (hneg _ (hsum _ _ fun j hj => ?_))
        · by_cases hdk : d ≤ k
          · rw [show a - (d : ℤ) + k = a + ((k - d : ℕ) : ℤ) by omega]; exact hfwd _
          · rw [show a - (d : ℤ) + k = a - ((d - k : ℕ) : ℤ) by omega]; exact ih _ (by omega)
        · have := Finset.mem_Icc.mp hj
          by_cases hdj : d ≤ k - j
          · rw [show a - (d : ℤ) + k - j = a + ((k - j - d : ℕ) : ℤ) by omega]; exact hfwd _
          · rw [show a - (d : ℤ) + k - j = a - ((d + j - k : ℕ) : ℤ) by omega]
            exact ih _ (by omega)
  by_cases hn : a ≤ n
  · rw [show n = a + (n - a).toNat by omega]; exact hfwd _
  · rw [show n = a - (a - n).toNat by omega]; exact hbwd _

/-! ### 1. The $k$-bonacci Sequence -/

/-- Two-sided $k$-bonacci integer sequence (`0` on `[-k + 2, 0]`, `1` at `1`, order-`k` sum). -/
def kbonacci (k : ℕ) (n : ℤ) : ℤ :=
  match k with
  | 0 => 0
  | k' + 1 => recurrenceSeq k' (fun j => if j.1 = k' then (1 : ℤ) else 0) (n + (k' : ℤ) - 1)

@[simp] theorem kbonacci_zero_left (n : ℤ) : kbonacci 0 n = 0 := by rfl

theorem kbonacci_eq_zero_of_mem_Icc {k : ℕ} {n : ℤ}
    (h1 : -(k : ℤ) + 2 ≤ n) (h2 : n ≤ 0) : kbonacci k n = 0 := by
  cases k with
  | zero => rfl
  | succ k' =>
    dsimp [kbonacci]
    let idx : Fin (k' + 1) := ⟨(n + (k' : ℤ) - 1).toNat, by omega⟩
    rw [show n + (k' : ℤ) - 1 = idx.1 by dsimp [idx]; omega, recurrenceSeq_init]
    simp [show idx.1 ≠ k' by dsimp [idx]; omega]

@[simp] theorem kbonacci_zero {k : ℕ} (hk : 2 ≤ k) : kbonacci k 0 = 0 :=
  kbonacci_eq_zero_of_mem_Icc (by omega) (le_refl 0)

@[simp] theorem kbonacci_one {k : ℕ} (hk : 1 ≤ k) : kbonacci k 1 = 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    dsimp [kbonacci]; let idx : Fin (k' + 1) := ⟨k', by omega⟩
    rw [show (1 : ℤ) + (k' : ℤ) - 1 = idx.1 by dsimp [idx]; ring, recurrenceSeq_init]; simp [idx]

theorem kbonacci_recurrence {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    kbonacci k n = ∑ i ∈ Finset.Icc 1 k, kbonacci k (n - i) := by
  cases k with
  | zero => omega
  | succ k' =>
    dsimp [kbonacci]; rw [recurrenceSeq_recurrence]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (by ring)

/-- Defining initial-and-recurrence characterization of `kbonacci` for `1 ≤ k`. -/
theorem kbonacci_def {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    (∀ m, -(k : ℤ) + 2 ≤ m → m ≤ 0 → kbonacci k m = 0) ∧
    kbonacci k 1 = 1 ∧ kbonacci k n = ∑ i ∈ Finset.Icc 1 k, kbonacci k (n - i) :=
  ⟨fun _ h1 h2 => kbonacci_eq_zero_of_mem_Icc h1 h2, kbonacci_one hk, kbonacci_recurrence hk n⟩

@[simp] theorem kbonacci_two {k : ℕ} (hk : 2 ≤ k) : kbonacci k 2 = 1 := by
  rw [kbonacci_recurrence (by omega) 2, show k = (k - 1) + 1 by omega, Icc_insert_left (by omega),
    show (k - 1) + 1 = k by omega, Finset.sum_insert (by simp)]
  have hrest : ∑ i ∈ Finset.Icc 2 k, kbonacci k (2 - (i : ℤ)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_Icc.mp hi; exact kbonacci_eq_zero_of_mem_Icc (by omega) (by omega)
  rw [hrest, add_zero, show (2 : ℤ) - (1 : ℕ) = 1 by ring, kbonacci_one (by omega)]

theorem kbonacci_add_one_add_sub {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    kbonacci k (n + 1) + kbonacci k (n - k) = 2 * kbonacci k n := by
  have h1 := kbonacci_recurrence hk (n + 1); have h2 := kbonacci_recurrence hk n
  have hk' : k = (k - 1) + 1 := by omega
  rw [hk', Icc_insert_left (by omega), ← hk', Finset.sum_insert (by simp)] at h1
  rw [hk', Icc_insert_right (by omega), ← hk', Finset.sum_insert (by simp; omega)] at h2
  have hmid : ∑ i ∈ Finset.Icc 2 k, kbonacci k (n + 1 - (i : ℤ)) =
      ∑ j ∈ Finset.Icc 1 (k - 1), kbonacci k (n - (j : ℤ)) := by
    have hIcc : Finset.Icc 2 k = Finset.Icc (1 + 1) ((k - 1) + 1) := by
      rw [show k = (k - 1) + 1 by omega]; rfl
    rw [hIcc, sum_Icc_shift]
    exact Finset.sum_congr rfl fun j _ => congrArg (kbonacci k) (by push_cast; omega)
  rw [show n + 1 - (1 : ℕ) = n by ring, hmid] at h1; linarith

theorem kbonacci_nonneg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : -(k : ℤ) + 2 ≤ n) :
    0 ≤ kbonacci k n := by
  by_cases hle : n ≤ 0
  · rw [kbonacci_eq_zero_of_mem_Icc hn hle]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
    clear hle hn
    induction m using Nat.strongRecOn with
    | ind m ih =>
      cases m with
      | zero => simp [kbonacci_one (by omega : 1 ≤ k)]
      | succ m' =>
        rw [kbonacci_recurrence (by omega)]; refine Finset.sum_nonneg fun i hi => ?_
        have := Finset.mem_Icc.mp hi
        by_cases hpos : ((m' + 1 : ℕ) + 1 : ℤ) - (i : ℤ) ≤ 0
        · rw [kbonacci_eq_zero_of_mem_Icc (by omega) hpos]
        · rw [show ((m' + 1 : ℕ) + 1 : ℤ) - i = ((m' + 1 - i : ℕ) : ℤ) + 1 by omega]
          exact ih (m' + 1 - i) (by omega)

theorem kbonacci_pos {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) : 0 < kbonacci k n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
  clear hn
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [kbonacci_one (by omega : 1 ≤ k)]
    | succ m' =>
      have hk' : k = (k - 1) + 1 := by omega
      rw [kbonacci_recurrence (by omega), hk', Icc_insert_left (by omega), ← hk',
        Finset.sum_insert (by simp)]
      have hfirst : 0 < kbonacci k (((m' + 1 : ℕ) + 1 : ℤ) - (1 : ℕ)) := by
        rw [show ((m' + 1 : ℕ) + 1 : ℤ) - (1 : ℕ) = (m' : ℤ) + 1 by push_cast; ring]
        exact ih m' (by omega)
      have hrest : 0 ≤ ∑ i ∈ Finset.Icc 2 k, kbonacci k (((m' + 1 : ℕ) + 1 : ℤ) - i) :=
        Finset.sum_nonneg fun i hi => by
          have := Finset.mem_Icc.mp hi; exact kbonacci_nonneg hk (by omega)
      linarith

theorem kbonacci_add_one_eq_two_pow {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    kbonacci k (m + 1) = 2 ^ (m - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  induction r with
  | zero => simpa using kbonacci_two hk
  | succ r ih =>
    have hstep := kbonacci_add_one_add_sub (k := k) (by omega) ((r + 1 : ℕ) + 1)
    have hz : kbonacci k ((((r + 1 : ℕ) : ℤ) + 1) - (k : ℤ)) = 0 :=
      kbonacci_eq_zero_of_mem_Icc (by omega) (by omega)
    rw [hz, add_zero] at hstep
    have prev := ih (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at prev ⊢; push_cast at hstep prev ⊢
    rw [hstep, prev, pow_succ]; ring

theorem kbonacci_lt_succ {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n) :
    kbonacci k n < kbonacci k (n + 1) := by
  rw [kbonacci_recurrence (by omega) (n + 1)]
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 k := fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_Icc]; rcases hi with rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i : ℕ => kbonacci k (n + 1 - i)) hsub fun i hi _ => by
      have := Finset.mem_Icc.mp hi; exact kbonacci_nonneg hk (by omega)
  rw [Finset.sum_pair (by decide), show n + 1 - (1 : ℕ) = n by ring] at hle
  have := kbonacci_pos hk (n := n + 1 - (2 : ℕ)) (by omega); linarith

theorem kbonacci_strictMonoOn {k : ℕ} (hk : 2 ≤ k) : StrictMonoOn (kbonacci k) (Set.Ici 2) := by
  intro a ha b hb hab; simp only [Set.mem_Ici] at ha hb
  obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, 1 ≤ d ∧ b = a + d := ⟨(b - a).toNat, by omega, by omega⟩
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd0 : d = 0
    · subst hd0; simpa using kbonacci_lt_succ hk ha
    · refine lt_trans (ih (by omega) (by omega) (by omega)) ?_
      rw [show a + ((d + 1 : ℕ) : ℤ) = (a + d) + 1 by push_cast; ring]
      exact kbonacci_lt_succ hk (by omega)

theorem kbonacci_succ_le_two_mul {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 2 ≤ n) :
    kbonacci k (n + 1) ≤ 2 * kbonacci k n := by
  have := kbonacci_add_one_add_sub (k := k) (by omega) n
  have := kbonacci_nonneg hk (n := n - k) (by omega); linarith

/-- Nonnegative-index natural-number wrapper for the $k$-bonacci sequence. -/
def kbonacciNat (k n : ℕ) : ℕ := (kbonacci k n).toNat

theorem kbonacciNat_def (k n : ℕ) : kbonacciNat k n = (kbonacci k n).toNat := by rfl

@[simp] theorem coe_kbonacciNat {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (kbonacciNat k n : ℤ) = kbonacci k n :=
  Int.toNat_of_nonneg (kbonacci_nonneg hk (by omega))

@[simp] theorem kbonacciNat_zero {k : ℕ} (hk : 2 ≤ k) : kbonacciNat k 0 = 0 := by
  simp [kbonacciNat, hk]
@[simp] theorem kbonacciNat_one {k : ℕ} (hk : 1 ≤ k) : kbonacciNat k 1 = 1 := by
  simp [kbonacciNat, hk]
@[simp] theorem kbonacciNat_two {k : ℕ} (hk : 2 ≤ k) : kbonacciNat k 2 = 1 := by
  simp [kbonacciNat, hk]

theorem kbonacciNat_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) : 0 < kbonacciNat k n := by
  have h := kbonacci_pos hk (n := (n : ℤ)) (by omega)
  rw [← coe_kbonacciNat hk n] at h; exact_mod_cast h

theorem kbonacciNat_strictMonoOn {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (kbonacciNat k) (Set.Ici 2) := by
  intro a ha b hb hab; simp only [Set.mem_Ici] at ha hb
  have h := kbonacci_strictMonoOn hk (a := (a : ℤ)) (by change 2 ≤ (a : ℤ); omega)
    (b := (b : ℤ)) (by change 2 ≤ (b : ℤ); omega) (by exact_mod_cast hab)
  rw [← coe_kbonacciNat hk a, ← coe_kbonacciNat hk b] at h; exact_mod_cast h

@[simp] theorem kbonacci_two_nat (n : ℕ) : kbonacci 2 n = Nat.fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [Nat.fib_add_two, kbonacci_recurrence (by decide : 1 ≤ 2),
        show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide),
        show ((n + 2 : ℕ) : ℤ) - (1 : ℕ) = ((n + 1 : ℕ) : ℤ) by omega,
        show ((n + 2 : ℕ) : ℤ) - (2 : ℕ) = (n : ℤ) by omega,
        ih (n + 1) (by omega), ih n (by omega)]
      push_cast; ring

@[simp] theorem kbonacciNat_two_nat (n : ℕ) : kbonacciNat 2 n = Nat.fib n := by simp [kbonacciNat]

/-! ### 2. Scalar $k$-Zeckendorf Representations and Greedy Algorithm -/

/-- Valid scalar $k$-Zeckendorf representation: support `≥ 2`, `{0, 1}` values, no `1^k`. -/
@[expose] def IsKZeckendorfRep (k : ℕ) (c : ℕ →₀ ℕ) : Prop :=
  (∀ i ∈ c.support, 2 ≤ i) ∧ (∀ i, c i ≤ 1) ∧ ∀ m, 2 ≤ m → ¬ (∀ j < k, c (m + j) = 1)

theorem isKZeckendorfRep_iff {k : ℕ} {c : ℕ →₀ ℕ} :
    IsKZeckendorfRep k c ↔
      (∀ i ∈ c.support, 2 ≤ i) ∧ (∀ i, c i ≤ 1) ∧ ∀ m, 2 ≤ m → ¬ (∀ j < k, c (m + j) = 1) :=
  Iff.rfl

@[simp] theorem isKZeckendorfRep_zero {k : ℕ} (hk : 1 ≤ k) : IsKZeckendorfRep k 0 :=
  ⟨by simp, by simp, fun _ _ hall => by have := hall 0 (by omega); simp at this⟩

/-- Evaluation of a finitely supported scalar coefficient sequence at the $k$-bonacci numbers. -/
def kZeckendorfEval (k : ℕ) (c : ℕ →₀ ℕ) : ℕ := c.sum fun i a => a * kbonacciNat k i

theorem kZeckendorfEval_def (k : ℕ) (c : ℕ →₀ ℕ) :
    kZeckendorfEval k c = ∑ i ∈ c.support, c i * (kbonacci k i).toNat := by rfl

@[simp] theorem kZeckendorfEval_zero (k : ℕ) : kZeckendorfEval k 0 = 0 := by simp [kZeckendorfEval]
@[simp] theorem kZeckendorfEval_single (k i a : ℕ) :
    kZeckendorfEval k (Finsupp.single i a) = a * kbonacciNat k i := by simp [kZeckendorfEval]

theorem kZeckendorfEval_add (k : ℕ) (c₁ c₂ : ℕ →₀ ℕ) :
    kZeckendorfEval k (c₁ + c₂) = kZeckendorfEval k c₁ + kZeckendorfEval k c₂ :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun i b₁ b₂ => add_mul b₁ b₂ (kbonacciNat k i))

theorem coe_kZeckendorfEval {k : ℕ} (hk : 2 ≤ k) (c : ℕ →₀ ℕ) :
    (kZeckendorfEval k c : ℤ) = ∑ i ∈ c.support, (c i : ℤ) * kbonacci k i := by
  rw [kZeckendorfEval_def]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [← kbonacciNat_def, coe_kbonacciNat hk]

private def finsuppRestrict (p : ℕ → Bool) (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset c.support (fun i => if p i then c i else 0) fun i hi => by
    by_cases hp : p i = true
    · simp only [hp, ↓reduceIte] at hi; exact Finsupp.mem_support_iff.mpr hi
    · simp [hp] at hi

@[simp] private theorem finsuppRestrict_apply (p : ℕ → Bool) (c : ℕ →₀ ℕ) (i : ℕ) :
    finsuppRestrict p c i = if p i then c i else 0 := rfl

private theorem mem_support_finsuppRestrict {p : ℕ → Bool} {c : ℕ →₀ ℕ} {i : ℕ}
    (hi : i ∈ (finsuppRestrict p c).support) : i ∈ c.support ∧ p i = true := by
  have hne := Finsupp.mem_support_iff.mp hi; rw [finsuppRestrict_apply] at hne
  by_cases hp : p i = true
  · simp only [hp, ↓reduceIte] at hne; exact ⟨Finsupp.mem_support_iff.mpr hne, hp⟩
  · simp [hp] at hne

private theorem finsuppRestrict_le (p : ℕ → Bool) (c : ℕ →₀ ℕ) (i : ℕ) :
    finsuppRestrict p c i ≤ c i := by
  rw [finsuppRestrict_apply]; by_cases hp : p i = true <;> simp [hp]

private theorem isKZeckendorfRep_restrict {k : ℕ} (p : ℕ → Bool) {c : ℕ →₀ ℕ}
    (hc : IsKZeckendorfRep k c) : IsKZeckendorfRep k (finsuppRestrict p c) :=
  ⟨fun i hi => hc.1 i (mem_support_finsuppRestrict hi).1,
    fun i => le_trans (finsuppRestrict_le p c i) (hc.2.1 i),
    fun r hr hall => hc.2.2 r hr fun j hj => by
      have := hall j hj; have := finsuppRestrict_le p c (r + j); have := hc.2.1 (r + j); omega⟩

private theorem kbonacciNat_succ_eq_sum_Icc {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m + 1) :
    kbonacciNat k (m + 1) = ∑ i ∈ Finset.Icc (m + 1 - k) m, kbonacciNat k i := by
  have hr := kbonacci_recurrence (k := k) (by omega) ((m + 1 : ℕ) : ℤ)
  have hbij : (∑ j ∈ Finset.Icc 1 k, kbonacci k (((m + 1 : ℕ) : ℤ) - j)) =
      ∑ i ∈ Finset.Icc (m + 1 - k) m, (kbonacciNat k i : ℤ) :=
    Finset.sum_nbij' (m + 1 - ·) (m + 1 - ·)
      (fun j hj => by have := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun i hi => by have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun j hj => by have := Finset.mem_Icc.mp hj; omega)
      (fun i hi => by have := Finset.mem_Icc.mp hi; omega)
      (fun j hj => by have := Finset.mem_Icc.mp hj; rw [coe_kbonacciNat hk]; congr 1; omega)
  rw [← coe_kbonacciNat hk (m + 1)] at hr
  exact_mod_cast (by simpa only [Nat.cast_sum] using hr.trans hbij :
    (kbonacciNat k (m + 1) : ℤ) = ↑(∑ i ∈ Finset.Icc (m + 1 - k) m, kbonacciNat k i))

private theorem sum_Icc_kbonacciNat_add_one {k m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    (∑ i ∈ Finset.Icc 2 m, kbonacciNat k i) + 1 = kbonacciNat k (m + 1) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 1 := ⟨m - 1, by omega⟩
  induction r with
  | zero => rw [show Finset.Icc 2 1 = ∅ by decide]; simp [kbonacciNat_two hk]
  | succ r ih =>
    rw [show r + 1 + 1 = (r + 1) + 1 by rfl, Icc_insert_right (by omega),
      Finset.sum_insert (by simp)]
    have prev := ih (by omega) (by omega)
    have hstep := kbonacci_add_one_add_sub (k := k) (by omega) ((r + 2 : ℕ) : ℤ)
    have hz : kbonacci k (((r + 2 : ℕ) : ℤ) - (k : ℤ)) = 0 :=
      kbonacci_eq_zero_of_mem_Icc (by omega) (by omega)
    rw [hz, add_zero, show ((r + 2 : ℕ) : ℤ) + 1 = ((r + 3 : ℕ) : ℤ) by omega] at hstep
    have hc3 := coe_kbonacciNat hk (r + 3); have hc2 := coe_kbonacciNat hk (r + 2)
    have hrhs : kbonacciNat k (r + 1 + 1 + 1) = kbonacciNat k (r + 3) := rfl
    have hlhs : kbonacciNat k (r + 1 + 1) = kbonacciNat k (r + 2) := rfl
    omega

theorem kZeckendorfEval_lt_of_supp_le {k : ℕ} (hk : 2 ≤ k) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {c : ℕ →₀ ℕ}, IsKZeckendorfRep k c →
      (∀ i ∈ c.support, i ≤ m) → kZeckendorfEval k c < kbonacciNat k (m + 1) := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro c hc hsupp
    by_cases hmk : m ≤ k
    · have hsub : c.support ⊆ Finset.Icc 2 m := fun i hi =>
        Finset.mem_Icc.mpr ⟨hc.1 i hi, hsupp i hi⟩
      have hle : kZeckendorfEval k c ≤ ∑ i ∈ Finset.Icc 2 m, kbonacciNat k i := by
        rw [kZeckendorfEval_def]
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum_of_subset hsub)
        simpa [kbonacciNat_def] using Nat.mul_le_mul_right (kbonacciNat k i) (hc.2.1 i)
      have := sum_Icc_kbonacciNat_add_one hk hm hmk; omega
    · let zeros := (Finset.Icc (m + 1 - k) m).filter (fun t => c t = 0)
      have hzne : zeros.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        refine hc.2.2 (m + 1 - k) (by omega) fun j hj => ?_
        have hnc0 : c (m + 1 - k + j) ≠ 0 := fun hc0 => by
          have hmf : m + 1 - k + j ∈ zeros :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc0⟩
          rw [hemp] at hmf; exact Finset.notMem_empty _ hmf
        have := hc.2.1 (m + 1 - k + j); omega
      let t₀ := zeros.max' hzne
      obtain ⟨ht₀_mem, hct₀⟩ := Finset.mem_filter.mp (Finset.max'_mem zeros hzne)
      have ht₀_Icc := Finset.mem_Icc.mp ht₀_mem
      let clow := finsuppRestrict (fun i => decide (i < t₀)) c
      let chigh := finsuppRestrict (fun i => decide (t₀ ≤ i)) c
      have hsplit_c : c = clow + chigh := by
        ext i; simp only [clow, chigh, Finsupp.add_apply, finsuppRestrict_apply]
        by_cases h : i < t₀ <;> simp [h, not_lt.mp]
      have hclow_lt : kZeckendorfEval k clow < kbonacciNat k t₀ := by
        rw [show t₀ = (t₀ - 1) + 1 by omega]
        exact ih (t₀ - 1) (by omega) (by omega) (isKZeckendorfRep_restrict _ hc) fun i hi => by
          have := of_decide_eq_true (mem_support_finsuppRestrict hi).2; omega
      have hchigh_le : kZeckendorfEval k chigh ≤ ∑ i ∈ Finset.Icc (t₀ + 1) m, kbonacciNat k i := by
        rw [kZeckendorfEval_def]
        have hsub : chigh.support ⊆ Finset.Icc (t₀ + 1) m := fun i hi => by
          obtain ⟨his, hp⟩ := mem_support_finsuppRestrict hi
          have := of_decide_eq_true hp
          have hine : i ≠ t₀ := fun heq => (Finsupp.mem_support_iff.mp his) (heq ▸ hct₀)
          exact Finset.mem_Icc.mpr ⟨by omega, hsupp i his⟩
        refine le_trans (Finset.sum_le_sum fun i _ => ?_) (Finset.sum_le_sum_of_subset hsub)
        have hci : chigh i ≤ 1 := le_trans (finsuppRestrict_le _ c i) (hc.2.1 i)
        simpa [kbonacciNat_def] using Nat.mul_le_mul_right (kbonacciNat k i) hci
      have htail_le : kbonacciNat k t₀ + ∑ i ∈ Finset.Icc (t₀ + 1) m, kbonacciNat k i ≤
          kbonacciNat k (m + 1) := by
        rw [show m = (m - 1) + 1 by omega]
        have hu : Finset.Icc t₀ ((m - 1) + 1) =
            insert t₀ (Finset.Icc (t₀ + 1) ((m - 1) + 1)) := Icc_insert_left (by omega)
        rw [show kbonacciNat k t₀ + ∑ i ∈ Finset.Icc (t₀ + 1) ((m - 1) + 1), kbonacciNat k i =
            ∑ i ∈ Finset.Icc t₀ ((m - 1) + 1), kbonacciNat k i by
          rw [hu, Finset.sum_insert (by simp)], show (m - 1) + 1 = m by omega,
          kbonacciNat_succ_eq_sum_Icc hk (by omega)]
        exact Finset.sum_le_sum_of_subset fun i hi => by
          have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [hsplit_c, kZeckendorfEval_add]; omega

/-- Bounded-support characterization for scalar $k$-Zeckendorf representations. -/
theorem supp_le_iff_kZeckendorfEval_lt {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    {c : ℕ →₀ ℕ} (hc : IsKZeckendorfRep k c) :
    (∀ i ∈ c.support, i ≤ m) ↔ kZeckendorfEval k c < kbonacciNat k (m + 1) := by
  refine ⟨kZeckendorfEval_lt_of_supp_le hk hm hc, fun hlt i hi => ?_⟩
  by_contra hgt
  have hle_k : kbonacciNat k (m + 1) ≤ kbonacciNat k i := by
    rcases eq_or_lt_of_le (by omega : m + 1 ≤ i) with rfl | hstrict
    · rfl
    · exact (kbonacciNat_strictMonoOn hk (by change 2 ≤ m + 1; omega)
        (by change 2 ≤ i; omega) hstrict).le
  have hci := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hterm : kbonacciNat k i ≤ kZeckendorfEval k c := by
    rw [kZeckendorfEval_def]
    exact le_trans (by rw [← kbonacciNat_def]; exact Nat.le_mul_of_pos_left _ hci)
      (Finset.single_le_sum (f := fun j => c j * (kbonacci k j).toNat)
        (fun _ _ => Nat.zero_le _) hi)
  omega

/-- Maximal index `ℓ ≥ 2` satisfying `kbonacciNat k ℓ ≤ n` when `2 ≤ k` and `1 ≤ n` (default `0`).
-/
def maxKbonacciLe (k n : ℕ) : ℕ :=
  if hk : 2 ≤ k ∧ 1 ≤ n then
    ((Finset.Icc 2 (n + 1)).filter (fun ℓ => kbonacciNat k ℓ ≤ n)).max'
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
        rw [kbonacciNat_two hk.1]; exact hk.2⟩⟩
  else 0

theorem maxKbonacciLe_spec {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    2 ≤ maxKbonacciLe k n ∧
    kbonacciNat k (maxKbonacciLe k n) ≤ n ∧ n < kbonacciNat k (maxKbonacciLe k n + 1) := by
  have hlarge : ∀ r : ℕ, r + 1 ≤ kbonacciNat k (r + 2) := fun r => by
    induction r with
    | zero => simp [kbonacciNat_two hk]
    | succ r ih =>
      have := kbonacciNat_strictMonoOn hk (a := r + 2) (by change 2 ≤ r + 2; omega)
        (b := r + 1 + 2) (by change 2 ≤ r + 1 + 2; omega) (by omega)
      omega
  have hcond : 2 ≤ k ∧ 1 ≤ n := ⟨hk, hn⟩
  let s := (Finset.Icc 2 (n + 1)).filter (fun ℓ => kbonacciNat k ℓ ≤ n)
  have hsne : s.Nonempty := ⟨2, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by rw [kbonacciNat_two hk]; exact hn⟩⟩
  rw [show maxKbonacciLe k n = s.max' hsne by simp [maxKbonacciLe, hcond, s]]
  obtain ⟨hIcc, hle⟩ := Finset.mem_filter.mp (Finset.max'_mem s hsne)
  have hmemIcc := Finset.mem_Icc.mp hIcc
  refine ⟨hmemIcc.1, hle, ?_⟩
  by_contra hnotlt
  have hle' : kbonacciNat k (s.max' hsne + 1) ≤ n := by omega
  have hbound : s.max' hsne + 1 ≤ n + 1 := by
    by_contra hbig; have heq : s.max' hsne + 1 = n + 2 := by omega
    have := hlarge n; rw [heq] at hle'; omega
  have := Finset.le_max' s (s.max' hsne + 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hbound⟩, hle'⟩)
  omega

/-- The scalar $k$-bonacci greedy algorithm mapping `n : ℕ` to its $k$-Zeckendorf coefficients. -/
def kbonacciGreedy (k n : ℕ) : ℕ →₀ ℕ :=
  if hk : 2 ≤ k then
    if hn : n = 0 then 0
    else Finsupp.single (maxKbonacciLe k n) 1 +
      kbonacciGreedy k (n - kbonacciNat k (maxKbonacciLe k n))
  else 0
termination_by n
decreasing_by
  have h2 := (maxKbonacciLe_spec hk (Nat.pos_of_ne_zero hn)).1
  exact Nat.sub_lt (Nat.pos_of_ne_zero hn) (kbonacciNat_pos hk (by omega))

@[simp] theorem kbonacciGreedy_zero (k : ℕ) : kbonacciGreedy k 0 = 0 := by rw [kbonacciGreedy]; simp

theorem kbonacciGreedy_pos {k n : ℕ} (hk : 2 ≤ k) (hn : 0 < n) :
    kbonacciGreedy k n =
      Finsupp.single (maxKbonacciLe k n) 1 +
        kbonacciGreedy k (n - kbonacciNat k (maxKbonacciLe k n)) := by
  rw [kbonacciGreedy]; simp [hk, Nat.ne_of_gt hn]

theorem kbonacciGreedy_spec {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    IsKZeckendorfRep k (kbonacciGreedy k n) ∧ kZeckendorfEval k (kbonacciGreedy k n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [isKZeckendorfRep_zero (by omega : 1 ≤ k)]
    · have hnpos := Nat.pos_of_ne_zero hn
      rw [kbonacciGreedy_pos hk hnpos]
      obtain ⟨hℓ2, hℓle, hnlt⟩ := maxKbonacciLe_spec hk hnpos
      set ℓ := maxKbonacciLe k n
      have hxpos := kbonacciNat_pos hk (n := ℓ) (by omega)
      set R := n - kbonacciNat k ℓ
      obtain ⟨hRrep, hReval⟩ := ih R (by omega)
      have hR_lt_xℓ : R < kbonacciNat k ℓ := by
        have h := kbonacci_succ_le_two_mul hk (n := (ℓ : ℤ)) (by omega)
        have hc1 := coe_kbonacciNat hk (ℓ + 1); have hc2 := coe_kbonacciNat hk ℓ
        push_cast at hc1; omega
      have hR_supp : ∀ i ∈ (kbonacciGreedy k R).support, i ≤ ℓ - 1 := by
        rw [supp_le_iff_kZeckendorfEval_lt hk (by omega) hRrep,
          show (ℓ - 1) + 1 = ℓ by omega, hReval]; exact hR_lt_xℓ
      have hR_at_ℓ : kbonacciGreedy k R ℓ = 0 := by
        by_contra hne; have := hR_supp ℓ (Finsupp.mem_support_iff.mpr hne); omega
      refine ⟨⟨fun i hi => ?_, fun i => ?_, fun m hm hall => ?_⟩, ?_⟩
      · rcases Finset.mem_union.mp (Finsupp.support_add hi) with hi1 | hi2
        · by_cases h : ℓ = i
          · omega
          · exact absurd (Finsupp.single_eq_of_ne (Ne.symm h)) (Finsupp.mem_support_iff.mp hi1)
        · exact hRrep.1 i hi2
      · rw [Finsupp.add_apply, Finsupp.single_apply]; split_ifs with hi
        · subst hi; rw [hR_at_ℓ]
        · rw [zero_add]; exact hRrep.2.1 i
      · by_cases hhigh : ℓ < m + (k - 1)
        · have hm0 := hall (k - 1) (by omega)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), zero_add] at hm0
          have := hR_supp (m + (k - 1)) (Finsupp.mem_support_iff.mpr (by omega)); omega
        · by_cases hlow : m + (k - 1) < ℓ
          · refine hRrep.2.2 m hm fun j hj => ?_
            have h := hall j hj
            rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega), zero_add] at h
          · have hm_eq : m + (k - 1) = ℓ := by omega
            have hsub : Finset.Icc m (ℓ - 1) ⊆ (kbonacciGreedy k R).support := fun t ht => by
              have ht' := Finset.mem_Icc.mp ht; have h := hall (t - m) (by omega)
              rw [show m + (t - m) = t by omega, Finsupp.add_apply,
                Finsupp.single_eq_of_ne (by omega), zero_add] at h
              exact Finsupp.mem_support_iff.mpr (by omega)
            have hsum_R : ∑ t ∈ Finset.Icc m (ℓ - 1), kbonacciNat k t ≤ R := by
              rw [← hReval, kZeckendorfEval_def]
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_))
                (Finset.sum_le_sum_of_subset hsub)
              have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsub ht))
              have := hRrep.2.1 t; rw [show kbonacciGreedy k R t = 1 by omega, one_mul]; rfl
            have hrec : kbonacciNat k (ℓ + 1) =
                kbonacciNat k ℓ + ∑ t ∈ Finset.Icc m (ℓ - 1), kbonacciNat k t := by
              rw [kbonacciNat_succ_eq_sum_Icc hk (by omega), show ℓ + 1 - k = m by omega,
                show ℓ = (ℓ - 1) + 1 by omega, Icc_insert_right (by omega),
                show (ℓ - 1) + 1 = ℓ by omega, Finset.sum_insert (by simp; omega)]
            omega
      · rw [kZeckendorfEval_add, kZeckendorfEval_single, one_mul, hReval]; omega

theorem eq_kbonacciGreedy_of_isKZeckendorfRep {k : ℕ} (hk : 2 ≤ k) {c : ℕ →₀ ℕ}
    (hc : IsKZeckendorfRep k c) : c = kbonacciGreedy k (kZeckendorfEval k c) := by
  generalize hn : kZeckendorfEval k c = n
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [kbonacciGreedy_zero]; ext i; by_contra hne
      have hi := Finsupp.mem_support_iff.mpr hne
      have hpos : 0 < kZeckendorfEval k c := lt_of_lt_of_le
        (Nat.mul_pos (Nat.pos_of_ne_zero hne) (kbonacciNat_pos hk (by have := hc.1 i hi; omega)))
        (Finset.single_le_sum (f := fun j => c j * (kbonacci k j).toNat)
          (fun _ _ => Nat.zero_le _) hi)
      omega
    · have hnpos := Nat.pos_of_ne_zero hn0
      have hsne : c.support.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
        subst hemp; simp at hn; omega
      let ℓ := c.support.max' hsne
      have hℓ_mem : ℓ ∈ c.support := Finset.max'_mem _ hsne
      have hℓ_ge2 := hc.1 ℓ hℓ_mem
      have hcℓ : c ℓ = 1 := by
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hℓ_mem); have := hc.2.1 ℓ; omega
      have hxℓ_le : kbonacciNat k ℓ ≤ n := by
        rw [← hn, kZeckendorfEval_def]
        exact le_trans (by rw [hcℓ, one_mul, kbonacciNat_def]) (Finset.single_le_sum
          (f := fun j => c j * (kbonacci k j).toNat) (fun _ _ => Nat.zero_le _) hℓ_mem)
      have hn_lt : n < kbonacciNat k (ℓ + 1) :=
        hn ▸ kZeckendorfEval_lt_of_supp_le hk (by omega) hc fun i hi => Finset.le_max' _ i hi
      have hℓ_eq : ℓ = maxKbonacciLe k n := by
        obtain ⟨hm2, hmle, hmlt⟩ := maxKbonacciLe_spec hk hnpos
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · rcases eq_or_lt_of_le (by omega : ℓ + 1 ≤ maxKbonacciLe k n) with heq | hs
          · rw [heq] at hn_lt; omega
          · have := kbonacciNat_strictMonoOn hk (by change 2 ≤ ℓ + 1; omega)
              (by change 2 ≤ maxKbonacciLe k n; omega) hs; omega
        · rcases eq_or_lt_of_le (by omega : maxKbonacciLe k n + 1 ≤ ℓ) with heq | hs
          · rw [heq] at hmlt; omega
          · have := kbonacciNat_strictMonoOn hk (by change 2 ≤ maxKbonacciLe k n + 1; omega)
              (by change 2 ≤ ℓ; omega) hs; omega
      let c' := finsuppRestrict (fun i => decide (i ≠ ℓ)) c
      have hc_decomp : c = Finsupp.single ℓ 1 + c' := by
        ext i; simp only [c', Finsupp.add_apply, Finsupp.single_apply, finsuppRestrict_apply]
        by_cases h : i = ℓ
        · subst h; simp [hcℓ]
        · simp [h, Ne.symm h]
      have hc'_eval : kZeckendorfEval k c' = n - kbonacciNat k ℓ := by
        have hadd := congrArg (kZeckendorfEval k) hc_decomp
        rw [hn, kZeckendorfEval_add, kZeckendorfEval_single, one_mul] at hadd; omega
      have := kbonacciNat_pos hk (n := ℓ) (by omega)
      have hc'_eq := ih (n - kbonacciNat k ℓ) (by omega) (isKZeckendorfRep_restrict _ hc) hc'_eval
      rw [kbonacciGreedy_pos hk hnpos, ← hℓ_eq, ← hc'_eq, ← hc_decomp]

/-- Every nonnegative integer has a unique scalar $k$-Zeckendorf representation (`2 ≤ k`). -/
theorem existsUnique_kZeckendorfRep {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃! c : ℕ →₀ ℕ, IsKZeckendorfRep k c ∧ kZeckendorfEval k c = n :=
  ⟨kbonacciGreedy k n, kbonacciGreedy_spec hk n, fun _ ⟨hc, heval⟩ =>
    heval ▸ eq_kbonacciGreedy_of_isKZeckendorfRep hk hc⟩

/-- Canonical equivalence between `ℕ` and valid scalar $k$-Zeckendorf representations (`2 ≤ k`). -/
def kZeckendorfEquiv {k : ℕ} (hk : 2 ≤ k) : ℕ ≃ {c : ℕ →₀ ℕ // IsKZeckendorfRep k c} where
  toFun n := ⟨kbonacciGreedy k n, (kbonacciGreedy_spec hk n).1⟩
  invFun c := kZeckendorfEval k c.1
  left_inv n := (kbonacciGreedy_spec hk n).2
  right_inv c := Subtype.ext (eq_kbonacciGreedy_of_isKZeckendorfRep hk c.2).symm

/-! ### 3. $k$-bonacci Vectors and Projection Map -/

/-- Two-sided sequence of $k$-bonacci vectors in `ℤ^{k-1}` (`Fin (k - 1) → ℤ`). -/
def kbonacciVec (k : ℕ) (n : ℤ) : Fin (k - 1) → ℤ :=
  match k with
  | 0 | 1 => 0
  | k'' + 2 =>
    recurrenceSeq (k'' + 1)
      (fun j => if _ : j.1 < k'' + 1 then Pi.single ⟨k'' - j.1, by omega⟩ 1 else 0)
      (n + ((k'' + 1 : ℕ) : ℤ))

@[simp] theorem kbonacciVec_zero (k : ℕ) : kbonacciVec k 0 = 0 := by
  match k with
  | 0 | 1 => rfl
  | k'' + 2 =>
    dsimp [kbonacciVec]; let idx : Fin (k'' + 1 + 1) := ⟨k'' + 1, by omega⟩
    have hm : (0 : ℤ) + ((k'' + 1 : ℕ) : ℤ) = idx.1 := by dsimp [idx]; omega
    change recurrenceSeq (k'' + 1) _ ((0 : ℤ) + ((k'' + 1 : ℕ) : ℤ)) = 0
    rw [hm, recurrenceSeq_init]; simp [idx]

theorem kbonacciVec_neg_of_mem_Icc {k i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    kbonacciVec k (-(i : ℤ)) = Pi.single ⟨i - 1, by omega⟩ 1 := by
  match k with
  | 0 | 1 => omega
  | k'' + 2 =>
    dsimp [kbonacciVec]; let idx : Fin (k'' + 1 + 1) := ⟨k'' + 1 - i, by omega⟩
    have hm : -(i : ℤ) + ((k'' + 1 : ℕ) : ℤ) = idx.1 := by dsimp [idx]; omega
    change recurrenceSeq (k'' + 1) _ (-(i : ℤ) + ((k'' + 1 : ℕ) : ℤ)) = _
    rw [hm, recurrenceSeq_init]
    simp only [show idx.1 < k'' + 1 by dsimp [idx]; omega, ↓reduceDIte]
    exact congrArg (Pi.single · 1) (Fin.ext (by dsimp [idx]; omega))

theorem kbonacciVec_recurrence {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kbonacciVec k n = ∑ j ∈ Finset.Icc 1 k, kbonacciVec k (n - j) := by
  match k with
  | 0 | 1 => omega
  | k'' + 2 =>
    dsimp [kbonacciVec]; rw [recurrenceSeq_recurrence]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (by ring)

/-- Defining initial-and-recurrence characterization of `kbonacciVec` for `2 ≤ k`. -/
theorem kbonacciVec_def {k : ℕ} (hk : 2 ≤ k) (n : ℤ) :
    kbonacciVec k 0 = 0 ∧
    (∀ (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k - 1),
      kbonacciVec k (-(i : ℤ)) = Pi.single ⟨i - 1, by omega⟩ 1) ∧
    kbonacciVec k n = ∑ j ∈ Finset.Icc 1 k, kbonacciVec k (n - j) :=
  ⟨kbonacciVec_zero k, fun _ => kbonacciVec_neg_of_mem_Icc, kbonacciVec_recurrence hk n⟩

theorem kbonacciVec_neg_self {k : ℕ} (hk : 2 ≤ k) : kbonacciVec k (-(k : ℤ)) = fun _ => -1 := by
  have hrec := kbonacciVec_recurrence hk 0
  have hk' : k = (k - 1) + 1 := by omega
  rw [kbonacciVec_zero, hk', Icc_insert_right (by omega), ← hk',
    Finset.sum_insert (by simp; omega)] at hrec
  ext r; have hr := congrFun hrec r
  simp only [Pi.zero_apply, Pi.add_apply, Finset.sum_apply, zero_sub] at hr
  have hbasis : ∑ j ∈ Finset.Icc 1 (k - 1), kbonacciVec k (-(j : ℤ)) r = 1 := by
    rw [Finset.sum_eq_single (r.1 + 1)]
    · rw [kbonacciVec_neg_of_mem_Icc (by omega) (by omega),
        show (⟨r.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = r by exact Fin.ext (by simp),
        Pi.single_eq_same]
    · intro j hj hjne; obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      rw [kbonacciVec_neg_of_mem_Icc hj1 hj2, Pi.single_eq_of_ne]
      exact fun hEq => hjne (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · exact fun hnot => absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  linarith

theorem kbonacciVec_neg_sub_one_add {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    kbonacciVec k (-(m - 1)) + kbonacciVec k (-(m + k)) = 2 • kbonacciVec k (-m) := by
  have h1 := kbonacciVec_recurrence hk (-(m - 1)); have h2 := kbonacciVec_recurrence hk (-m)
  have hk' : k = (k - 1) + 1 := by omega
  rw [hk', Icc_insert_left (by omega), ← hk', Finset.sum_insert (by simp)] at h1
  rw [hk', Icc_insert_right (by omega), ← hk', Finset.sum_insert (by simp; omega)] at h2
  have hmid : ∑ j ∈ Finset.Icc 2 k, kbonacciVec k (-(m - 1) - j) =
      ∑ i ∈ Finset.Icc 1 (k - 1), kbonacciVec k (-m - i) := by
    have hIcc : Finset.Icc 2 k = Finset.Icc (1 + 1) ((k - 1) + 1) := by
      rw [show k = (k - 1) + 1 by omega]; rfl
    rw [hIcc, sum_Icc_shift]
    exact Finset.sum_congr rfl fun i _ => congrArg (kbonacciVec k) (by push_cast; omega)
  rw [show -(m - 1) - (1 : ℕ) = -m by push_cast; ring, hmid] at h1
  rw [show -m - (k : ℕ) = -(m + (k : ℤ)) by ring] at h2; rw [two_nsmul]
  ext r; have hr1 := congrFun h1 r; have hr2 := congrFun h2 r
  simp only [Pi.add_apply] at hr1 hr2 ⊢; linarith

/-- Concrete verification of the first seven $3$-bonacci vectors and the decomposition of `(7, 0)`.
-/
theorem kbonacciVec_three_examples :
    kbonacciVec 3 (-1) = ![1, 0] ∧ kbonacciVec 3 (-2) = ![0, 1] ∧
    kbonacciVec 3 (-3) = ![-1, -1] ∧ kbonacciVec 3 (-4) = ![2, 0] ∧
    kbonacciVec 3 (-5) = ![-1, 2] ∧ kbonacciVec 3 (-6) = ![-2, -3] ∧
    kbonacciVec 3 (-7) = ![5, 1] ∧
    (![7, 0] : Fin 2 → ℤ) =
      kbonacciVec 3 (-7) + kbonacciVec 3 (-4) + kbonacciVec 3 (-3) + kbonacciVec 3 (-1) := by
  have h1 : kbonacciVec 3 (-1) = ![1, 0] := by
    have h := kbonacciVec_neg_of_mem_Icc (k := 3) (i := 1) le_rfl (by decide)
    ext r; have hr := congrFun h r; fin_cases r <;> simpa [Pi.single_apply] using hr
  have h2 : kbonacciVec 3 (-2) = ![0, 1] := by
    have h := kbonacciVec_neg_of_mem_Icc (k := 3) (i := 2) (by decide) (by decide)
    ext r; have hr := congrFun h r; fin_cases r <;> simpa [Pi.single_apply] using hr
  have h3 : kbonacciVec 3 (-3) = ![-1, -1] := by
    have h := kbonacciVec_neg_self (k := 3) (by decide)
    ext r; fin_cases r <;> simpa using congrFun h _
  have hstep : ∀ n : ℤ,
      kbonacciVec 3 n = kbonacciVec 3 (n - 1) + kbonacciVec 3 (n - 2) + kbonacciVec 3 (n - 3) := by
    intro n; rw [kbonacciVec_recurrence (by decide : 2 ≤ 3) n,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    simp [Finset.sum_insert, add_assoc]
  have h4 : kbonacciVec 3 (-4) = ![2, 0] := by
    have h := hstep (-1)
    rw [show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) - 2 = -3 by ring,
      show (-1 : ℤ) - 3 = -4 by ring, h1, h2, h3] at h
    ext r; have hr := congrFun h r; fin_cases r <;> (dsimp at hr ⊢; linarith)
  have h5 : kbonacciVec 3 (-5) = ![-1, 2] := by
    have h := hstep (-2)
    rw [show (-2 : ℤ) - 1 = -3 by ring, show (-2 : ℤ) - 2 = -4 by ring,
      show (-2 : ℤ) - 3 = -5 by ring, h2, h3, h4] at h
    ext r; have hr := congrFun h r; fin_cases r <;> (dsimp at hr ⊢; linarith)
  have h6 : kbonacciVec 3 (-6) = ![-2, -3] := by
    have h := hstep (-3)
    rw [show (-3 : ℤ) - 1 = -4 by ring, show (-3 : ℤ) - 2 = -5 by ring,
      show (-3 : ℤ) - 3 = -6 by ring, h3, h4, h5] at h
    ext r; have hr := congrFun h r; fin_cases r <;> (dsimp at hr ⊢; linarith)
  have h7 : kbonacciVec 3 (-7) = ![5, 1] := by
    have h := hstep (-4)
    rw [show (-4 : ℤ) - 1 = -5 by ring, show (-4 : ℤ) - 2 = -6 by ring,
      show (-4 : ℤ) - 3 = -7 by ring, h4, h5, h6] at h
    ext r; have hr := congrFun h r; fin_cases r <;> (dsimp at hr ⊢; linarith)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [h7, h4, h3, h1]; ext r; fin_cases r <;> decide

/-- Vector evaluation `∑_{i ≥ 1} c_i X_{-i}` of a finitely supported coefficient sequence. -/
def vecRepEval (k : ℕ) (c : ℕ →₀ ℕ) : Fin (k - 1) → ℤ :=
  c.sum fun i a => (a : ℤ) • kbonacciVec k (-(i : ℤ))

theorem vecRepEval_def (k : ℕ) (c : ℕ →₀ ℕ) :
    vecRepEval k c = ∑ i ∈ c.support, (c i : ℤ) • kbonacciVec k (-(i : ℤ)) := by rfl

@[simp] theorem vecRepEval_zero (k : ℕ) : vecRepEval k 0 = 0 := by simp [vecRepEval]
@[simp] theorem vecRepEval_single (k i a : ℕ) :
    vecRepEval k (Finsupp.single i a) = (a : ℤ) • kbonacciVec k (-(i : ℤ)) := by
  simp [vecRepEval]

theorem vecRepEval_add (k : ℕ) (c₁ c₂ : ℕ →₀ ℕ) :
    vecRepEval k (c₁ + c₂) = vecRepEval k c₁ + vecRepEval k c₂ :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ b₁ b₂ => by
    rw [Nat.cast_add, add_smul]

/-- Satisfying representation (SR) predicate: support `≥ 1`, `{0, 1}` values, no `1^k`. -/
@[expose] def IsSatisfyingRep (k : ℕ) (c : ℕ →₀ ℕ) : Prop :=
  (∀ i ∈ c.support, 1 ≤ i) ∧ (∀ i, c i ≤ 1) ∧ ∀ m, 1 ≤ m → ¬ (∀ j < k, c (m + j) = 1)

theorem isSatisfyingRep_iff {k : ℕ} {c : ℕ →₀ ℕ} :
    IsSatisfyingRep k c ↔
      (∀ i ∈ c.support, 1 ≤ i) ∧ (∀ i, c i ≤ 1) ∧ ∀ m, 1 ≤ m → ¬ (∀ j < k, c (m + j) = 1) :=
  Iff.rfl

/-- `c` is a satisfying representation of `v ∈ ℤ^{k-1}`. -/
@[expose] def IsSatisfyingRepOf (k : ℕ) (v : Fin (k - 1) → ℤ) (c : ℕ →₀ ℕ) : Prop :=
  IsSatisfyingRep k c ∧ vecRepEval k c = v

theorem isSatisfyingRepOf_iff {k : ℕ} {v : Fin (k - 1) → ℤ} {c : ℕ →₀ ℕ} :
    IsSatisfyingRepOf k v c ↔ IsSatisfyingRep k c ∧ vecRepEval k c = v := Iff.rfl

/-- Nearly satisfying representation (NSR): support `≥ 1`, coefficients in `{0, 1, 2}`, no `k`
consecutive nonzero coefficients, and a single contiguous run of nonzero coefficients contains
all occurrences of `2` (nonempty). -/
@[expose] def IsNearlySatisfyingRep (k : ℕ) (c : ℕ →₀ ℕ) : Prop :=
  (∀ i ∈ c.support, 1 ≤ i) ∧ (∀ i, c i ≤ 2) ∧ (∃ i, c i = 2) ∧
    (∀ i j, c i = 2 → c j = 2 → ∀ r ∈ Finset.Icc i j, 1 ≤ c r) ∧
    ∀ m, 1 ≤ m → ¬ (∀ j < k, 1 ≤ c (m + j))

theorem isNearlySatisfyingRep_iff {k : ℕ} {c : ℕ →₀ ℕ} :
    IsNearlySatisfyingRep k c ↔
      (∀ i ∈ c.support, 1 ≤ i) ∧ (∀ i, c i ≤ 2) ∧ (∃ i, c i = 2) ∧
        (∀ i j, c i = 2 → c j = 2 → ∀ r ∈ Finset.Icc i j, 1 ≤ c r) ∧
        ∀ m, 1 ≤ m → ¬ (∀ j < k, 1 ≤ c (m + j)) := Iff.rfl

/-- `c` is a nearly satisfying representation of `v ∈ ℤ^{k-1}`. -/
@[expose] def IsNearlySatisfyingRepOf (k : ℕ) (v : Fin (k - 1) → ℤ) (c : ℕ →₀ ℕ) : Prop :=
  IsNearlySatisfyingRep k c ∧ vecRepEval k c = v

theorem isNearlySatisfyingRepOf_iff {k : ℕ} {v : Fin (k - 1) → ℤ} {c : ℕ →₀ ℕ} :
    IsNearlySatisfyingRepOf k v c ↔ IsNearlySatisfyingRep k c ∧ vecRepEval k c = v := Iff.rfl

@[simp] theorem isSatisfyingRep_zero {k : ℕ} (hk : 1 ≤ k) : IsSatisfyingRep k 0 :=
  ⟨by simp, by simp, fun _ _ hall => by have := hall 0 (by omega); simp at this⟩

theorem isSatisfyingRep_single {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) :
    IsSatisfyingRep k (Finsupp.single i 1) := by
  refine ⟨fun j hj => ?_, fun j => ?_, fun m _ hall => ?_⟩
  · by_cases h : j = i
    · omega
    · exact absurd (Finsupp.single_eq_of_ne h) (Finsupp.mem_support_iff.mp hj)
  · rw [Finsupp.single_apply]; split_ifs <;> omega
  · have h0 := hall 0 (by omega); have h1 := hall 1 (by omega)
    rw [add_zero, Finsupp.single_apply] at h0; rw [Finsupp.single_apply] at h1
    split_ifs at h0 h1; omega

theorem IsNearlySatisfyingRep.not_isSatisfyingRep {k : ℕ} {c : ℕ →₀ ℕ}
    (hc : IsNearlySatisfyingRep k c) : ¬ IsSatisfyingRep k c := by
  intro hsr
  obtain ⟨i, hi⟩ := hc.2.2.1
  have := hsr.2.1 i
  omega

theorem isNearlySatisfyingRep_three_adjacent_twos :
    IsNearlySatisfyingRep 3 (Finsupp.single 1 2 + Finsupp.single 2 2) := by
  refine ⟨fun i hi => ?_, fun i => ?_, ⟨1, by simp⟩, fun i j hi hj r hr => ?_, fun m hm hall => ?_⟩
  · have hmem := Finset.mem_union.mp (Finsupp.support_add hi)
    rcases hmem with h1 | h2
    · have := Finset.mem_singleton.mp (Finsupp.support_single_subset h1); omega
    · have := Finset.mem_singleton.mp (Finsupp.support_single_subset h2); omega
  · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]; split_ifs <;> omega
  · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hi hj ⊢
    have hi' : i = 1 ∨ i = 2 := by split_ifs at hi <;> omega
    have hj' : j = 1 ∨ j = 2 := by split_ifs at hj <;> omega
    have hr' := Finset.mem_Icc.mp hr
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl <;> simp
  · have h2 := hall 2 (by omega)
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h2
    split_ifs at h2 <;> omega

theorem not_isNearlySatisfyingRep_three_separated_twos :
    ¬ IsNearlySatisfyingRep 3 (Finsupp.single 1 2 + Finsupp.single 3 2) := by
  intro hc
  have h2 := hc.2.2.2.1 1 3 (by simp) (by simp) 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h2
  norm_num at h2

/-- Bilinear pairing `D_n(v) = ∑_{r=1}^{k-1} v_r x_{n-r}`. -/
def kbonacciDot (k : ℕ) (n : ℤ) (v : Fin (k - 1) → ℤ) : ℤ :=
  ∑ r : Fin (k - 1), v r * kbonacci k (n - 1 - r.1)

theorem kbonacciDot_def (k : ℕ) (n : ℤ) (v : Fin (k - 1) → ℤ) :
    kbonacciDot k n v = ∑ r : Fin (k - 1), v r * kbonacci k (n - 1 - r.1) := by rfl

/-- Projection map `S_n(v) = D_n(v) mod x_n`. -/
def kbonacciProj (k : ℕ) (n : ℤ) (v : Fin (k - 1) → ℤ) : ℤ := kbonacciDot k n v % kbonacci k n

theorem kbonacciProj_def (k : ℕ) (n : ℤ) (v : Fin (k - 1) → ℤ) :
    kbonacciProj k n v = kbonacciDot k n v % kbonacci k n := by rfl

@[simp] theorem kbonacciDot_zero (k : ℕ) (n : ℤ) : kbonacciDot k n 0 = 0 := by simp [kbonacciDot]
@[simp] theorem kbonacciProj_zero (k : ℕ) (n : ℤ) : kbonacciProj k n 0 = 0 := by
  simp [kbonacciProj]

theorem kbonacciDot_add (k : ℕ) (n : ℤ) (u v : Fin (k - 1) → ℤ) :
    kbonacciDot k n (u + v) = kbonacciDot k n u + kbonacciDot k n v := by
  simp [kbonacciDot, add_mul, Finset.sum_add_distrib]

theorem kbonacciDot_smul (k : ℕ) (n a : ℤ) (v : Fin (k - 1) → ℤ) :
    kbonacciDot k n (a • v) = a * kbonacciDot k n v := by
  simp [kbonacciDot, mul_assoc, Finset.mul_sum]

theorem kbonacciDot_sum {ι : Type*} (s : Finset ι) (k : ℕ) (n : ℤ) (f : ι → Fin (k - 1) → ℤ) :
    kbonacciDot k n (∑ i ∈ s, f i) = ∑ i ∈ s, kbonacciDot k n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => rw [Finset.sum_insert his, kbonacciDot_add, ih, Finset.sum_insert his]

theorem kbonacciProj_nonneg {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) (v : Fin (k - 1) → ℤ) :
    0 ≤ kbonacciProj k n v := Int.emod_nonneg _ (ne_of_gt (kbonacci_pos hk hn))

theorem kbonacciProj_lt {k : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : 1 ≤ n) (v : Fin (k - 1) → ℤ) :
    kbonacciProj k n v < kbonacci k n := Int.emod_lt_of_pos _ (kbonacci_pos hk hn)

theorem kbonacciDot_kbonacciVec_modEq {k : ℕ} (hk : 2 ≤ k) (n m : ℤ) :
    kbonacciDot k n (kbonacciVec k m) ≡ kbonacci k (n + m) [ZMOD kbonacci k n] := by
  rw [Int.modEq_iff_dvd]
  refine k_step_closed_forall (k := k) (by omega)
    (fun t => kbonacci k (n + t) - kbonacciDot k n (kbonacciVec k t))
    (fun z => kbonacci k n ∣ z) (dvd_zero _) (fun _ _ => dvd_add) (fun _ => dvd_neg.mpr)
    (fun t => ?_) (-(k : ℤ)) (fun d hd => ?_) m
  · rw [kbonacci_recurrence (by omega) (n + t), kbonacciVec_recurrence hk t, kbonacciDot_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [show n + t - (j : ℤ) = n + (t - j) by ring]
  · obtain ⟨i, hi1, hik, hi_eq⟩ :
        ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ -(k : ℤ) + d = -(i : ℤ) :=
      ⟨k - d, by omega, by omega, by omega⟩
    rw [hi_eq]
    by_cases hik' : i = k
    · rw [hik', kbonacciVec_neg_self hk, kbonacciDot_def]
      have hs : ∑ r : Fin (k - 1), (-1 : ℤ) * kbonacci k (n - 1 - r.1) =
          -∑ j ∈ Finset.Icc 1 (k - 1), kbonacci k (n - j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun r : Fin (k - 1) => r.1 + 1)
          (fun j => ⟨min (j - 1) (k - 2), by omega⟩)
          (fun r _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun r _ => Fin.ext (by dsimp; omega))
          (fun j hj => by dsimp; have := Finset.mem_Icc.mp hj; omega)
          fun r _ => by
            change (-1 : ℤ) * kbonacci k (n - 1 - r.1) = -kbonacci k (n - ((r.1 + 1 : ℕ) : ℤ))
            rw [neg_one_mul]; congr 2; push_cast; ring
      have hr := kbonacci_recurrence (by omega : 1 ≤ k) n
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', Icc_insert_right (by omega), ← hk', Finset.sum_insert (by simp; omega)] at hr
      rw [hs, show n + -(k : ℤ) = n - k by ring]; rw [hr]; exact ⟨1, by ring⟩
    · rw [kbonacciVec_neg_of_mem_Icc hi1 (by omega)]
      have hdot : kbonacciDot k n (Pi.single ⟨i - 1, by omega⟩ 1) = kbonacci k (n - i) := by
        rw [kbonacciDot_def, Finset.sum_eq_single ⟨i - 1, by omega⟩]
        · rw [Pi.single_eq_same, one_mul]; congr 1; dsimp; omega
        · intro j _ hjne; rw [Pi.single_eq_of_ne hjne, zero_mul]
        · exact fun hnot => absurd (Finset.mem_univ _) hnot
      rw [hdot, show n + -(i : ℤ) = n - i by ring, sub_self]; exact dvd_zero _

private theorem kbonacciDot_finset_modEq {k : ℕ} (hk : 2 ≤ k) (n : ℤ) (s : Finset ℕ) (c : ℕ → ℤ) :
    kbonacciDot k n (∑ i ∈ s, c i • kbonacciVec k (-(i : ℤ))) ≡
      ∑ i ∈ s, c i * kbonacci k (n - i) [ZMOD kbonacci k n] := by
  rw [kbonacciDot_sum]; classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, kbonacciDot_smul]
    refine Int.ModEq.add ?_ ih
    simpa [sub_eq_add_neg] using (kbonacciDot_kbonacciVec_modEq hk n (-(i : ℤ))).mul_left (c i)

theorem kbonacciDot_sum_kbonacciVec_modEq {k : ℕ} (hk : 2 ≤ k) (n : ℤ) (p : ℕ) (c : ℕ → ℤ) :
    kbonacciDot k n (∑ i ∈ Finset.Icc 1 p, c i • kbonacciVec k (-(i : ℤ))) ≡
      ∑ i ∈ Finset.Icc 1 p, c i * kbonacci k (n - i) [ZMOD kbonacci k n] :=
  kbonacciDot_finset_modEq hk n _ c

theorem kbonacciProj_vecRepEval {k : ℕ} (hk : 2 ≤ k) (n : ℤ) (c : ℕ →₀ ℕ) :
    kbonacciProj k n (vecRepEval k c) =
      (∑ i ∈ c.support, (c i : ℤ) * kbonacci k (n - i)) % kbonacci k n :=
  Int.ModEq.eq (kbonacciDot_finset_modEq hk n c.support fun i => (c i : ℤ))

theorem kbonacciProj_sum_kbonacciVec_modEq {k : ℕ} (hk : 2 ≤ k) (n : ℤ) (p : ℕ) (c : ℕ → ℤ) :
    kbonacciProj k n (∑ i ∈ Finset.Icc 1 p, c i • kbonacciVec k (-(i : ℤ))) ≡
      ∑ i ∈ Finset.Icc 1 p, c i * kbonacci k (n - i) [ZMOD kbonacci k n] := by
  rw [Int.ModEq, kbonacciProj_def, Int.emod_emod]
  exact kbonacciDot_sum_kbonacciVec_modEq hk n p c

end Papers.arxiv_2510_15923

end
