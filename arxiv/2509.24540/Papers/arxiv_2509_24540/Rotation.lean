module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Siebert, "Simple in-place yet
   comparison-optimal Mergesort", arXiv:2509.24540, https://arxiv.org/abs/2509.24540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24540.Defs
public import Mathlib.Data.List.Rotate
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic

/-!
# Optimal In-Place Array Rotation (Section 2.1)

Formalization of Section 2.1 (`sec:array_rotation`, `main.tex`, lines 312–446) of
Christian Siebert, *Simple in-place yet comparison-optimal Mergesort* (`arXiv:2509.24540`):

## Main definitions

* `orbitIdx`: juggling cycle position `(s + k * r) % n` (`main.tex`, Equation (1), line 345).
* `RotateOutput`: array output together with exact element-move count.
* `optimalRotateRange`, `optimalRotate`: faithful implementation of Algorithm 1
  (`alg:code_rotate`, `main.tex`, lines 411–439) using the `work`-counter juggling loop
  without computing `gcd` at runtime.

## Main results

* `orbitIdx_period`, `orbitIdx_injective_on_cycle`, `orbitIdx_disjoint_cycles`,
  `orbitIdx_bijective`: cycle decomposition into `d = Nat.gcd n r` pairwise disjoint cycles
  of length `n / d` (Cases 1 and 2, `main.tex`, lines 348–371).
* `rotation_example_coprime`, `rotation_example_noncoprime`: the concrete `n = 12, r = 5`
  and `n = 12, r = 3` cycle examples (`main.tex`, lines 353–355, 363–367).
* `rotate_right_eq_rotate_left`, `rotate_left_right_cancel`, `rotate_middle_self_dual`:
  left/right rotation duality (`note:rotate_leftright`, `main.tex`, lines 404–409, and footnote
  at lines 754–762).
* `optimalRotate_toList`, `optimalRotate_moves`: exact correctness (`List.rotate`) and
  exact move count `≤ n` (with 0 element comparisons) for Algorithm 1.
* `optimalRotateRange_swap_blocks`: in-place block swap `pre ++ a₂ ++ b₁ ++ suf ↦
  pre ++ b₁ ++ a₂ ++ suf` used in `Merge_inplace`.
-/

public section

namespace Papers.arxiv_2509_24540

universe u

/-! ### Cycle Decomposition (Equation (1), Cases 1 & 2) -/

/-- Position reached after `k` steps of size `r` starting at `s` modulo `n`
(`main.tex`, Equation (1), line 345). -/
@[expose] def orbitIdx (n r s k : ℕ) : ℕ :=
  (s + k * r) % n

/-- Every orbit index lies strictly below `n` when `0 < n`. -/
theorem orbitIdx_lt {n : ℕ} (r s k : ℕ) (hn : 0 < n) : orbitIdx n r s k < n :=
  Nat.mod_lt _ hn

/-- One wrap-around addition step in Algorithm 1 (`main.tex`, lines 425–428) agrees with
advancing `orbitIdx` by one step. -/
theorem orbitIdx_step {n r s k : ℕ} (hr : r < n) :
    (let i := orbitIdx n r s k
     if n ≤ i + r then i + r - n else i + r) = orbitIdx n r s (k + 1) := by
  have hn : 0 < n := by omega
  dsimp only [orbitIdx]
  have hi : (s + k * r) % n < n := Nat.mod_lt _ hn
  have hmod : (s + (k + 1) * r) % n = ((s + k * r) % n + r) % n := by
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
  rw [hmod]
  split_ifs with h
  · conv_rhs => rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · conv_rhs => rw [Nat.mod_eq_of_lt (by omega)]

/-- Every element in the orbit starting at `s` has the same residue modulo `d = Nat.gcd n r`. -/
theorem orbitIdx_mod_gcd (n r s k : ℕ) :
    orbitIdx n r s k % Nat.gcd n r = s % Nat.gcd n r := by
  dsimp only [orbitIdx]
  have hdn : Nat.gcd n r ∣ n := Nat.gcd_dvd_left n r
  have hdr : Nat.gcd n r ∣ r := Nat.gcd_dvd_right n r
  rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod,
    Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdr, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]

/-- After `n / Nat.gcd n r` steps, the orbit returns to its starting index `s < n`
(`main.tex`, lines 357–361, 392). -/
theorem orbitIdx_period {n r s : ℕ} (hs : s < n) :
    orbitIdx n r s (n / Nat.gcd n r) = s := by
  dsimp only [orbitIdx]
  have hdn : Nat.gcd n r ∣ n := Nat.gcd_dvd_left n r
  have hdr : Nat.gcd n r ∣ r := Nat.gcd_dvd_right n r
  have hmul : n / Nat.gcd n r * r = n * (r / Nat.gcd n r) := by
    calc n / Nat.gcd n r * r
        = n / Nat.gcd n r * (Nat.gcd n r * (r / Nat.gcd n r)) := by
          rw [Nat.mul_div_cancel' hdr]
      _ = n / Nat.gcd n r * Nat.gcd n r * (r / Nat.gcd n r) := by rw [Nat.mul_assoc]
      _ = n * (r / Nat.gcd n r) := by rw [Nat.div_mul_cancel hdn]
  rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]

/-- Distinct steps `k₁, k₂ < n / Nat.gcd n r` visit distinct indices in the same cycle. -/
theorem orbitIdx_injective_on_cycle {n r s k₁ k₂ : ℕ} (hn : 0 < n)
    (hk₁ : k₁ < n / Nat.gcd n r) (hk₂ : k₂ < n / Nat.gcd n r)
    (heq : orbitIdx n r s k₁ = orbitIdx n r s k₂) : k₁ = k₂ := by
  set d := Nat.gcd n r
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hn
  have hdn : d ∣ n := Nat.gcd_dvd_left n r
  have hdr : d ∣ r := Nat.gcd_dvd_right n r
  have hcop : Nat.Coprime (n / d) (r / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hstep : ∀ a b, a ≤ b → a < n / d → b < n / d →
      (s + a * r) % n = (s + b * r) % n → a = b := by
    intro a b hab ha hb hmod
    have hdvd_n : n ∣ (b - a) * r := by
      have hdiv1 := Nat.div_add_mod (s + a * r) n
      have hdiv2 := Nat.div_add_mod (s + b * r) n
      have hle_div : (s + a * r) / n ≤ (s + b * r) / n :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right r hab) s)
      refine ⟨(s + b * r) / n - (s + a * r) / n, ?_⟩
      rw [Nat.mul_sub, Nat.sub_mul]
      have hmul_le : a * r ≤ b * r := Nat.mul_le_mul_right r hab
      have hn_le : n * ((s + a * r) / n) ≤ n * ((s + b * r) / n) :=
        Nat.mul_le_mul_left n hle_div
      omega
    have hdvd_nd : n / d ∣ (b - a) * (r / d) := by
      obtain ⟨q, hq⟩ := hdvd_n
      refine ⟨q, ?_⟩
      have hmul : d * ((b - a) * (r / d)) = d * (n / d * q) := by
        calc d * ((b - a) * (r / d))
            = (b - a) * (d * (r / d)) := by ac_rfl
          _ = (b - a) * r := by rw [Nat.mul_div_cancel' hdr]
          _ = n * q := hq
          _ = d * (n / d) * q := by rw [Nat.mul_div_cancel' hdn]
          _ = d * (n / d * q) := by rw [Nat.mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    have hdvd_ba : n / d ∣ b - a := hcop.dvd_of_dvd_mul_right hdvd_nd
    rcases Nat.eq_zero_or_pos (b - a) with hz | hpos
    · omega
    · have hle := Nat.le_of_dvd hpos hdvd_ba
      omega
  rcases le_total k₁ k₂ with hle | hle
  · exact hstep k₁ k₂ hle hk₁ hk₂ heq
  · exact (hstep k₂ k₁ hle hk₂ hk₁ heq.symm).symm

/-- Before completing `n / Nat.gcd n r` steps, an orbit never returns to `s < n`. -/
theorem orbitIdx_ne_start {n r s k : ℕ} (hn : 0 < n) (hs : s < n)
    (hk0 : 0 < k) (hk : k < n / Nat.gcd n r) : orbitIdx n r s k ≠ s := by
  intro heq
  have h0 : orbitIdx n r s 0 = s := by simp [orbitIdx, Nat.mod_eq_of_lt hs]
  have hkl : k = 0 := orbitIdx_injective_on_cycle hn hk (by omega) (heq.trans h0.symm)
  omega

/-- Cycles starting at distinct indices `s₁, s₂ < Nat.gcd n r` are pairwise disjoint
(`main.tex`, lines 360–361). -/
theorem orbitIdx_disjoint_cycles {n r s₁ s₂ k₁ k₂ : ℕ}
    (hs₁ : s₁ < Nat.gcd n r) (hs₂ : s₂ < Nat.gcd n r)
    (heq : orbitIdx n r s₁ k₁ = orbitIdx n r s₂ k₂) : s₁ = s₂ := by
  have h := congrArg (· % Nat.gcd n r) heq
  rw [orbitIdx_mod_gcd, orbitIdx_mod_gcd, Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at h
  exact h

/-- Bijection between `Fin (Nat.gcd n r) × Fin (n / Nat.gcd n r)` and `Fin n` via `orbitIdx`
(Cases 1 and 2, `main.tex`, lines 348–371): `d` cycles of length `n / d` partition `Fin n`. -/
theorem orbitIdx_bijective {n r : ℕ} (hn : 0 < n) :
    Function.Bijective
      (fun p : Fin (Nat.gcd n r) × Fin (n / Nat.gcd n r) ↦
        (⟨orbitIdx n r p.1.val p.2.val, Nat.mod_lt _ hn⟩ : Fin n)) := by
  have hcard : Fintype.card (Fin (Nat.gcd n r) × Fin (n / Nat.gcd n r)) = Fintype.card (Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n r)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, hcard⟩
  intro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ heq
  have hval : orbitIdx n r s₁.val k₁.val = orbitIdx n r s₂.val k₂.val :=
    congrArg Fin.val heq
  have hs : s₁.val = s₂.val := orbitIdx_disjoint_cycles s₁.isLt s₂.isLt hval
  have hk : k₁.val = k₂.val := by
    rw [hs] at hval
    exact orbitIdx_injective_on_cycle hn k₁.isLt k₂.isLt hval
  exact Prod.ext (Fin.ext hs) (Fin.ext hk)

/-- Every index `p < n` with `p % Nat.gcd n r = s` belongs to the cycle starting at `s` at a
unique step `k < n / Nat.gcd n r`. -/
theorem existsUnique_orbitStep_of_mod_eq {n r s p : ℕ} (hn : 0 < n)
    (hp : p < n) (hmod : p % Nat.gcd n r = s) :
    ∃! k : ℕ, k < n / Nat.gcd n r ∧ orbitIdx n r s k = p := by
  obtain ⟨⟨s', k'⟩, hk'⟩ := (orbitIdx_bijective (n := n) (r := r) hn).2 ⟨p, hp⟩
  have hval : orbitIdx n r s'.val k'.val = p := congrArg Fin.val hk'
  have hs_eq : s'.val = s := by
    have hm := orbitIdx_mod_gcd n r s'.val k'.val
    rw [hval, hmod, Nat.mod_eq_of_lt s'.isLt] at hm
    exact hm.symm
  refine ⟨k'.val, ⟨k'.isLt, hs_eq ▸ hval⟩, ?_⟩
  intro k ⟨hk_lt, hk_eq⟩
  exact orbitIdx_injective_on_cycle hn hk_lt k'.isLt (hk_eq.trans (hs_eq ▸ hval).symm)

/-! ### Concrete Cycle Examples (`main.tex`, lines 353–355 & 363–367) -/

/-- Case 1 Example (`main.tex`, lines 353–355): rotating `12` elements by `5` has
`gcd(12, 5) = 1` and forms the single 12-cycle `(0 5 10 3 8 1 6 11 4 9 2 7)`. -/
theorem rotation_example_coprime :
    Nat.gcd 12 5 = 1 ∧
      (List.range 12).map (orbitIdx 12 5 0) = [0, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7] := by
  decide

/-- Case 2 Example (`main.tex`, lines 363–367): rotating `12` elements by `3` has
`gcd(12, 3) = 3` and decomposes into three 4-cycles `(0 3 6 9)`, `(1 4 7 10)`, `(2 5 8 11)`. -/
theorem rotation_example_noncoprime :
    Nat.gcd 12 3 = 3 ∧
      (List.range 4).map (orbitIdx 12 3 0) = [0, 3, 6, 9] ∧
      (List.range 4).map (orbitIdx 12 3 1) = [1, 4, 7, 10] ∧
      (List.range 4).map (orbitIdx 12 3 2) = [2, 5, 8, 11] := by
  decide

/-! ### Left/Right Rotation Duality (Remark `note:rotate_leftright` & Footnote) -/

/-- Remark (`note:rotate_leftright`, `main.tex`, lines 404–409): rotating right by `r`
(moving the last `r` elements to the front) equals rotating left by `l.length - r`. -/
theorem rotate_right_eq_rotate_left {α : Type u} (l : List α) (r : ℕ) :
    l.drop (l.length - r) ++ l.take (l.length - r) = l.rotate (l.length - r) :=
  (List.rotate_eq_drop_append_take (Nat.sub_le l.length r)).symm

/-- Left-rotating `l` by `r ≤ l.length` and then by `l.length - r` restores `l`. -/
theorem rotate_left_right_cancel {α : Type u} (l : List α) {r : ℕ} (hr : r ≤ l.length) :
    (l.rotate r).rotate (l.length - r) = l := by
  rw [List.rotate_rotate, Nat.add_sub_of_le hr, List.rotate_length]

/-- Footnote in Section 3 (`main.tex`, lines 754–762): for a middle array `a₂ ++ b₁` whose two
halves have equal length `k`, rotating left by `k` equals rotating right by `k`, and swaps the
two halves to `b₁ ++ a₂`. -/
theorem rotate_middle_self_dual {α : Type u} (a₂ b₁ : List α) (hlen : a₂.length = b₁.length) :
    (a₂ ++ b₁).rotate b₁.length = b₁ ++ a₂ ∧
      (a₂ ++ b₁).rotate ((a₂ ++ b₁).length - b₁.length) = b₁ ++ a₂ := by
  have h1 : (a₂ ++ b₁).rotate b₁.length = b₁ ++ a₂ := by
    rw [← hlen]
    exact List.rotate_append_length_eq a₂ b₁
  have h2 : (a₂ ++ b₁).length - b₁.length = a₂.length := by
    simp [List.length_append]
  exact ⟨h1, by rw [h2]; exact List.rotate_append_length_eq a₂ b₁⟩

/-! ### Algorithm 1: `optimal_rotate` (`alg:code_rotate`, `main.tex`, lines 411–439) -/

/-- Result of an in-place rotation: the resulting array and the exact number of element writes
(moves) performed. -/
@[ext] structure RotateOutput (α : Type u) where
  /-- The rotated array. -/
  arr : Array α
  /-- Exact number of array element writes performed. -/
  moves : ℕ

/-- Inner `repeat ... until i == s` cycle loop of Algorithm 1 (`main.tex`, lines 424–436),
operating in place on the subarray `A[lo .. lo + len - 1]`. -/
def rotateCycleLoop {α : Type u} (A : Array α) (lo len r s i work moves : ℕ) (first : α) :
    Array α × ℕ × ℕ :=
  if _hw : work = 0 then
    (A, 0, moves)
  else
    let next := if len ≤ i + r then i + r - len else i + r
    let A' :=
      if next = s then
        A.setIfInBounds (lo + i) first
      else
        match A[lo + next]? with
        | some v => A.setIfInBounds (lo + i) v
        | none => A
    let work' := work - 1
    let moves' := moves + 1
    if next = s then
      (A', work', moves')
    else
      rotateCycleLoop A' lo len r s next work' moves' first
termination_by work

private theorem rotateCycleLoop_work_lt {α : Type u} (A : Array α)
    (lo len r s i work moves : ℕ) (first : α) (hw : work ≠ 0) :
    (rotateCycleLoop A lo len r s i work moves first).2.1 < work := by
  unfold rotateCycleLoop
  simp only [hw, ↓reduceDIte]
  by_cases hns : (if len ≤ i + r then i + r - len else i + r) = s
  · simp only [hns, ↓reduceIte]
    omega
  · simp only [hns, ↓reduceIte]
    have hlt : work - 1 < work := by omega
    by_cases hw1 : work - 1 = 0
    · unfold rotateCycleLoop
      simp only [hw1, ↓reduceDIte]
      omega
    · exact Nat.lt_trans (rotateCycleLoop_work_lt _ lo len r s _ (work - 1) _ first hw1) hlt
termination_by work

private theorem rotateCycleLoop_size {α : Type u} (A : Array α)
    (lo len r s i work moves : ℕ) (first : α) :
    (rotateCycleLoop A lo len r s i work moves first).1.size = A.size := by
  unfold rotateCycleLoop
  by_cases hw : work = 0
  · simp only [hw, ↓reduceDIte]
  · simp only [hw, ↓reduceDIte]
    by_cases hns : (if len ≤ i + r then i + r - len else i + r) = s
    · simp only [hns, ↓reduceIte, Array.size_setIfInBounds]
    · simp only [hns, ↓reduceIte]
      rw [rotateCycleLoop_size]
      cases A[lo + if len ≤ i + r then i + r - len else i + r]? <;>
        simp [Array.size_setIfInBounds]
termination_by work

/-- Outer `for s := 0; work > 0; s++` loop of Algorithm 1 (`main.tex`, lines 421–437),
operating in place on the subarray `A[lo .. lo + len - 1]`. -/
def optimalRotateRangeLoop {α : Type u} (A : Array α) (lo len r s work moves : ℕ) :
    Array α × ℕ :=
  if hw : work = 0 then
    (A, moves)
  else
    match A[lo + s]? with
    | none => (A, moves)
    | some first =>
      let res := rotateCycleLoop A lo len r s s work moves first
      have : res.2.1 < work := rotateCycleLoop_work_lt A lo len r s s work moves first hw
      optimalRotateRangeLoop res.1 lo len r (s + 1) res.2.1 res.2.2
termination_by work

private theorem optimalRotateRangeLoop_size {α : Type u} (A : Array α)
    (lo len r s work moves : ℕ) :
    (optimalRotateRangeLoop A lo len r s work moves).1.size = A.size := by
  unfold optimalRotateRangeLoop
  by_cases hw : work = 0
  · simp only [hw, ↓reduceDIte]
  · simp only [hw, ↓reduceDIte]
    cases hget : A[lo + s]? with
    | none => rfl
    | some first =>
      dsimp only
      have : (rotateCycleLoop A lo len r s s work moves first).2.1 < work :=
        rotateCycleLoop_work_lt A lo len r s s work moves first hw
      rw [optimalRotateRangeLoop_size, rotateCycleLoop_size]
termination_by work

/-- Algorithm 1 (`alg:code_rotate`, `main.tex`, lines 411–439) applied in place to the
contiguous subarray `A[lo .. lo + len - 1]` with left offset `r` (`0 ≤ r < len`). -/
def optimalRotateRange {α : Type u} (A : Array α) (lo len r : ℕ) : RotateOutput α :=
  if 0 < len ∧ 0 < r then
    let res := optimalRotateRangeLoop A lo len r 0 len 0
    ⟨res.1, res.2⟩
  else
    ⟨A, 0⟩

/-- `optimalRotateRange` always preserves the array size. -/
theorem optimalRotateRange_size {α : Type u} (A : Array α) (lo len r : ℕ) :
    (optimalRotateRange A lo len r).arr.size = A.size := by
  unfold optimalRotateRange
  split_ifs
  · exact optimalRotateRangeLoop_size A lo len r 0 len 0
  · rfl

/-- Algorithm 1 (`alg:code_rotate`, `main.tex`, lines 411–439): in-place left rotation of
array `A` by offset `r` (`0 ≤ r < A.size`). Performs `0` element comparisons and at most
`A.size` element moves. -/
def optimalRotate {α : Type u} (A : Array α) (r : ℕ) : RotateOutput α :=
  optimalRotateRange A 0 A.size r

/-! ### Correctness and Exact Move Count of Algorithm 1 -/

private theorem rotateCycleLoop_spec {α : Type u} {lo len r s : ℕ}
    (hr0 : 0 < r) (hr : r < len) (hs : s < Nat.gcd len r)
    (A₀ : Array α) (hbound : lo + len ≤ A₀.size) :
    ∀ (m : ℕ), 1 ≤ m → m ≤ len / Nat.gcd len r →
      ∀ (A : Array α) (hsz : A.size = A₀.size) (work moves : ℕ), m ≤ work →
      (∀ t, len / Nat.gcd len r - m ≤ t → t < len / Nat.gcd len r →
        A[lo + orbitIdx len r s t]'(by
          have := orbitIdx_lt r s t (by omega : 0 < len); omega) =
        A₀[lo + orbitIdx len r s t]'(by
          have := orbitIdx_lt r s t (by omega : 0 < len); omega)) →
      let k := len / Nat.gcd len r - m
      let res := rotateCycleLoop A lo len r s (orbitIdx len r s k) work moves
        (A₀[lo + s]'(by have := Nat.gcd_le_left r (by omega : 0 < len); omega))
      res.2.1 = work - m ∧
      res.2.2 = moves + m ∧
      (∀ p (hp : p < A₀.size),
        (∃ t, k ≤ t ∧ t < len / Nat.gcd len r ∧ p = lo + orbitIdx len r s t) →
          res.1[p]'(by rw [rotateCycleLoop_size, hsz]; exact hp) =
            A₀[lo + (p - lo + r) % len]'(by
              have := Nat.mod_lt (p - lo + r) (by omega : 0 < len); omega)) ∧
      (∀ p (hp : p < A₀.size),
        (¬ ∃ t, k ≤ t ∧ t < len / Nat.gcd len r ∧ p = lo + orbitIdx len r s t) →
          res.1[p]'(by rw [rotateCycleLoop_size, hsz]; exact hp) = A[p]'(by omega)) := by
  set d := Nat.gcd len r
  set L := len / d
  have hlen_pos : 0 < len := by omega
  have hd_le : d ≤ len := Nat.gcd_le_left r hlen_pos
  have hs_lt : s < len := lt_of_lt_of_le hs hd_le
  intro m
  induction m with
  | zero => intro hm1; omega
  | succ m' ih =>
    intro _ hmL A hsz work moves hwork hA_rem
    set k := L - (m' + 1)
    have hk_lt : k < L := by omega
    have hw_ne : work ≠ 0 := by omega
    have hstep_eq :
        (if len ≤ orbitIdx len r s k + r then orbitIdx len r s k + r - len
         else orbitIdx len r s k + r) = orbitIdx len r s (k + 1) :=
      orbitIdx_step hr
    have hki_lt : orbitIdx len r s k < len := orbitIdx_lt r s k hlen_pos
    have hki1_lt : orbitIdx len r s (k + 1) < len := orbitIdx_lt r s (k + 1) hlen_pos
    have hnext_val : (orbitIdx len r s k + r) % len = orbitIdx len r s (k + 1) := by
      rw [← hstep_eq]
      split_ifs with h
      · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rcases eq_or_ne m' 0 with rfl | hm'_ne
    · -- Base case: `m = 1`, `k + 1 = L`, so `next = s` and the cycle completes.
      have hk1_eq : k + 1 = L := by omega
      have hnext_s : orbitIdx len r s (k + 1) = s := by
        rw [hk1_eq]
        exact orbitIdx_period hs_lt
      have hres :
          rotateCycleLoop A lo len r s (orbitIdx len r s k) work moves
            (A₀[lo + s]'(by omega)) =
          (A.setIfInBounds (lo + orbitIdx len r s k) (A₀[lo + s]'(by omega)),
            work - 1, moves + 1) := by
        conv_lhs => unfold rotateCycleLoop
        simp only [hw_ne, ↓reduceDIte, hstep_eq, hnext_s, ↓reduceIte]
      refine ⟨by rw [hres], by rw [hres], ?_, ?_⟩
      · intro p hp ⟨t, hkt, htL, hp_eq⟩
        have ht_eq : t = k := by omega
        subst ht_eq
        have hidx : lo + orbitIdx len r s k < A.size := by omega
        have hget : (rotateCycleLoop A lo len r s (orbitIdx len r s k) work moves
            (A₀[lo + s]'(by omega))).1[p]'(by rw [rotateCycleLoop_size, hsz]; exact hp) =
            (A.setIfInBounds (lo + orbitIdx len r s k) (A₀[lo + s]'(by omega)))[p]'(by
              rw [Array.size_setIfInBounds, hsz]; exact hp) := by
          simp only [hres]
        rw [hget]
        simp only [hp_eq, Array.setIfInBounds, hidx, ↓reduceDIte, Array.getElem_set_self]
        congr 1
        have hsub : lo + orbitIdx len r s k - lo = orbitIdx len r s k := Nat.add_sub_cancel_left _ _
        rw [hsub, hnext_val, hnext_s]
      · intro p hp hnot
        have hne : lo + orbitIdx len r s k ≠ p := by
          intro heq
          exact hnot ⟨k, le_rfl, hk_lt, heq.symm⟩
        have hidx : lo + orbitIdx len r s k < A.size := by omega
        have hget : (rotateCycleLoop A lo len r s (orbitIdx len r s k) work moves
            (A₀[lo + s]'(by omega))).1[p]'(by rw [rotateCycleLoop_size, hsz]; exact hp) =
            (A.setIfInBounds (lo + orbitIdx len r s k) (A₀[lo + s]'(by omega)))[p]'(by
              rw [Array.size_setIfInBounds, hsz]; exact hp) := by
          simp only [hres]
        rw [hget]
        simp only [Array.setIfInBounds, hidx, ↓reduceDIte]
        exact Array.getElem_set_ne hidx _ hne
    · -- Inductive step: `m' ≥ 1`, `k + 1 < L`, so `next ≠ s`.
      have hm'_pos : 1 ≤ m' := by omega
      have hk1_lt : k + 1 < L := by omega
      have hnext_ne_s : orbitIdx len r s (k + 1) ≠ s :=
        orbitIdx_ne_start hlen_pos hs_lt (by omega) hk1_lt
      have hnext_bound : lo + orbitIdx len r s (k + 1) < A.size := by omega
      have hget_next :
          A[lo + orbitIdx len r s (k + 1)]? =
            some (A[lo + orbitIdx len r s (k + 1)]'hnext_bound) :=
        getElem?_pos A (lo + orbitIdx len r s (k + 1)) hnext_bound
      set A₁ := A.setIfInBounds (lo + orbitIdx len r s k)
        (A[lo + orbitIdx len r s (k + 1)]'hnext_bound)
      have hres_step :
          rotateCycleLoop A lo len r s (orbitIdx len r s k) work moves
            (A₀[lo + s]'(by omega)) =
          rotateCycleLoop A₁ lo len r s (orbitIdx len r s (k + 1)) (work - 1) (moves + 1)
            (A₀[lo + s]'(by omega)) := by
        conv_lhs => unfold rotateCycleLoop
        simp only [hw_ne, ↓reduceDIte, hstep_eq, hnext_ne_s, ↓reduceIte, hget_next]
        rfl
      have hk1_sub : L - m' = k + 1 := by omega
      have hA₁_sz : A₁.size = A₀.size := by simp [A₁, Array.size_setIfInBounds, hsz]
      have hA₁_rem : ∀ t, L - m' ≤ t → t < L →
          A₁[lo + orbitIdx len r s t]'(by
            have := orbitIdx_lt r s t hlen_pos; omega) =
          A₀[lo + orbitIdx len r s t]'(by
            have := orbitIdx_lt r s t hlen_pos; omega) := by
        intro t ht1 ht2
        have hne_idx : lo + orbitIdx len r s k ≠ lo + orbitIdx len r s t := by
          intro heq
          have horb : orbitIdx len r s k = orbitIdx len r s t := Nat.add_left_cancel heq
          have hkt : k = t := orbitIdx_injective_on_cycle hlen_pos hk_lt ht2 horb
          omega
        have hidx : lo + orbitIdx len r s k < A.size := by omega
        simp only [A₁, Array.setIfInBounds, hidx, ↓reduceDIte]
        rw [Array.getElem_set_ne hidx _ hne_idx]
        exact hA_rem t (by omega) ht2
      have hih := ih hm'_pos (by omega) A₁ hA₁_sz (work - 1) (moves + 1) (by omega) hA₁_rem
      rw [hk1_sub] at hih
      obtain ⟨hwork_res, hmoves_res, hupd_res, hkeep_res⟩ := hih
      have hget_step : ∀ p (hp : p < A₀.size),
          (rotateCycleLoop A lo len r s (orbitIdx len r s k) work moves
            (A₀[lo + s]'(by omega))).1[p]'(by rw [rotateCycleLoop_size, hsz]; exact hp) =
          (rotateCycleLoop A₁ lo len r s (orbitIdx len r s (k + 1)) (work - 1) (moves + 1)
            (A₀[lo + s]'(by omega))).1[p]'(by rw [rotateCycleLoop_size, hA₁_sz]; exact hp) := by
        intro p hp
        simp only [hres_step]
      refine ⟨by rw [hres_step, hwork_res]; omega, by rw [hres_step, hmoves_res]; omega, ?_, ?_⟩
      · intro p hp ⟨t, hkt, htL, hp_eq⟩
        rw [hget_step p hp]
        rcases eq_or_lt_of_le hkt with rfl | hkt_lt
        · have hnot_rec : ¬ ∃ t', k + 1 ≤ t' ∧ t' < L ∧ p = lo + orbitIdx len r s t' := by
            rintro ⟨t', ht'1, ht'2, hp_eq'⟩
            have horb : orbitIdx len r s k = orbitIdx len r s t' :=
              Nat.add_left_cancel (hp_eq.symm.trans hp_eq')
            have hkt' := orbitIdx_injective_on_cycle hlen_pos hk_lt ht'2 horb
            omega
          rw [hkeep_res p hp hnot_rec]
          have hidx : lo + orbitIdx len r s k < A.size := by omega
          simp only [hp_eq, A₁, Array.setIfInBounds, hidx, ↓reduceDIte, Array.getElem_set_self]
          rw [hA_rem (k + 1) (by omega) hk1_lt]
          congr 1
          have hsub : lo + orbitIdx len r s k - lo = orbitIdx len r s k :=
            Nat.add_sub_cancel_left _ _
          rw [hsub, hnext_val]
        · exact hupd_res p hp ⟨t, by omega, htL, hp_eq⟩
      · intro p hp hnot
        rw [hget_step p hp]
        have hnot_rec : ¬ ∃ t', k + 1 ≤ t' ∧ t' < L ∧ p = lo + orbitIdx len r s t' := by
          rintro ⟨t', ht'1, ht'2, hp_eq'⟩
          exact hnot ⟨t', by omega, ht'2, hp_eq'⟩
        rw [hkeep_res p hp hnot_rec]
        have hne : lo + orbitIdx len r s k ≠ p := by
          intro heq
          exact hnot ⟨k, le_rfl, hk_lt, heq.symm⟩
        have hidx : lo + orbitIdx len r s k < A.size := by omega
        simp only [A₁, Array.setIfInBounds, hidx, ↓reduceDIte]
        exact Array.getElem_set_ne hidx _ hne

private theorem optimalRotateRangeLoop_spec {α : Type u} {lo len r : ℕ}
    (hr0 : 0 < r) (hr : r < len)
    (A₀ : Array α) (hbound : lo + len ≤ A₀.size) :
    ∀ (rem : ℕ), rem ≤ Nat.gcd len r →
      ∀ (A : Array α) (hsz : A.size = A₀.size) (moves : ℕ),
      (∀ p (hp : p < len), p % Nat.gcd len r < Nat.gcd len r - rem →
        A[lo + p]'(by omega) = A₀[lo + (p + r) % len]'(by
          have := Nat.mod_lt (p + r) (by omega : 0 < len); omega)) →
      (∀ p (hp : p < len), Nat.gcd len r - rem ≤ p % Nat.gcd len r →
        A[lo + p]'(by omega) = A₀[lo + p]'(by omega)) →
      (∀ p (hp : p < A₀.size), (p < lo ∨ lo + len ≤ p) →
        A[p]'(by omega) = A₀[p]'hp) →
      let s := Nat.gcd len r - rem
      let L := len / Nat.gcd len r
      let res := optimalRotateRangeLoop A lo len r s (rem * L) moves
      res.2 = moves + rem * L ∧
      (∀ p (hp : p < len),
        res.1[lo + p]'(by rw [optimalRotateRangeLoop_size, hsz]; omega) =
          A₀[lo + (p + r) % len]'(by
            have := Nat.mod_lt (p + r) (by omega : 0 < len); omega)) ∧
      (∀ p (hp : p < A₀.size), (p < lo ∨ lo + len ≤ p) →
        res.1[p]'(by rw [optimalRotateRangeLoop_size, hsz]; exact hp) = A₀[p]'hp) := by
  set d := Nat.gcd len r
  set L := len / d
  have hlen_pos : 0 < len := by omega
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left r hlen_pos
  have hd_le : d ≤ len := Nat.gcd_le_left r hlen_pos
  have hL_pos : 0 < L := Nat.div_pos hd_le hd_pos
  intro rem
  induction rem with
  | zero =>
    intro _ A hsz moves hA_done _ hA_out
    have hloop : optimalRotateRangeLoop A lo len r (d - 0) (0 * L) moves = (A, moves) := by
      unfold optimalRotateRangeLoop
      simp only [Nat.zero_mul, ↓reduceDIte]
    refine ⟨by rw [hloop]; simp, ?_, ?_⟩
    · intro p hp
      have hget : (optimalRotateRangeLoop A lo len r (d - 0) (0 * L) moves).1[lo + p]'(by
          rw [optimalRotateRangeLoop_size, hsz]; omega) = A[lo + p]'(by omega) := by
        simp only [hloop]
      rw [hget]
      exact hA_done p hp (by rw [Nat.sub_zero]; exact Nat.mod_lt p hd_pos)
    · intro p hp hout
      have hget : (optimalRotateRangeLoop A lo len r (d - 0) (0 * L) moves).1[p]'(by
          rw [optimalRotateRangeLoop_size, hsz]; exact hp) = A[p]'(by omega) := by
        simp only [hloop]
      rw [hget]
      exact hA_out p hp hout
  | succ rem' ih =>
    intro hrem A hsz moves hA_done hA_todo hA_out
    set s := d - (rem' + 1)
    have hs_lt_d : s < d := by omega
    have hs_lt_len : s < len := lt_of_lt_of_le hs_lt_d hd_le
    have hwork_pos : (rem' + 1) * L ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hAs_bound : lo + s < A.size := by omega
    have hAs_eq : A[lo + s]'hAs_bound = A₀[lo + s]'(by omega) :=
      hA_todo s hs_lt_len (by rw [Nat.mod_eq_of_lt hs_lt_d])
    have hget_s : A[lo + s]? = some (A₀[lo + s]'(by omega)) := by
      rw [getElem?_pos A (lo + s) hAs_bound, hAs_eq]
    set cyc := rotateCycleLoop A lo len r s s ((rem' + 1) * L) moves (A₀[lo + s]'(by omega))
    have hstep_unfold :
        optimalRotateRangeLoop A lo len r s ((rem' + 1) * L) moves =
        optimalRotateRangeLoop cyc.1 lo len r (s + 1) cyc.2.1 cyc.2.2 := by
      conv_lhs => unfold optimalRotateRangeLoop
      simp only [hwork_pos, ↓reduceDIte, hget_s]
      rfl
    have hA_rem : ∀ t, L - L ≤ t → t < L →
        A[lo + orbitIdx len r s t]'(by
          have := orbitIdx_lt r s t hlen_pos; omega) =
        A₀[lo + orbitIdx len r s t]'(by
          have := orbitIdx_lt r s t hlen_pos; omega) := by
      intro t _ _
      have hlt : orbitIdx len r s t < len := orbitIdx_lt r s t hlen_pos
      have hm : orbitIdx len r s t % d = s := by
        rw [orbitIdx_mod_gcd, Nat.mod_eq_of_lt hs_lt_d]
      exact hA_todo (orbitIdx len r s t) hlt (by omega)
    have hcyc := rotateCycleLoop_spec hr0 hr hs_lt_d A₀ hbound L (by omega) le_rfl
      A hsz ((rem' + 1) * L) moves (by nlinarith) hA_rem
    have hsub0 : L - L = 0 := Nat.sub_self L
    have horb0 : orbitIdx len r s 0 = s := by simp [orbitIdx, Nat.mod_eq_of_lt hs_lt_len]
    dsimp only at hcyc
    rw [hsub0, horb0] at hcyc
    obtain ⟨hcyc_work, hcyc_moves, hcyc_upd, hcyc_keep⟩ := hcyc
    have hcyc_sz : cyc.1.size = A₀.size := by rw [rotateCycleLoop_size, hsz]
    have hwork_next : cyc.2.1 = rem' * L := by
      rw [hcyc_work, Nat.add_mul, one_mul, Nat.add_sub_cancel]
    have hs_next : d - rem' = s + 1 := by omega
    have hnext := ih (by omega) cyc.1 hcyc_sz cyc.2.2 ?_ ?_ ?_
    · have hloop_eq :
          optimalRotateRangeLoop A lo len r s ((rem' + 1) * L) moves =
          optimalRotateRangeLoop cyc.1 lo len r (d - rem') (rem' * L) cyc.2.2 := by
        rw [hstep_unfold, hwork_next, hs_next]
      refine ⟨?_, ?_, ?_⟩
      · rw [hloop_eq, hnext.1, hcyc_moves]
        ring
      · intro p hp
        have hget : (optimalRotateRangeLoop A lo len r s ((rem' + 1) * L) moves).1[lo + p]'(by
            rw [optimalRotateRangeLoop_size, hsz]; omega) =
            (optimalRotateRangeLoop cyc.1 lo len r (d - rem') (rem' * L) cyc.2.2).1[lo + p]'(by
              rw [optimalRotateRangeLoop_size, hcyc_sz]; omega) := by
          simp only [hloop_eq]
        rw [hget]
        exact hnext.2.1 p hp
      · intro p hp hout
        have hget : (optimalRotateRangeLoop A lo len r s ((rem' + 1) * L) moves).1[p]'(by
            rw [optimalRotateRangeLoop_size, hsz]; exact hp) =
            (optimalRotateRangeLoop cyc.1 lo len r (d - rem') (rem' * L) cyc.2.2).1[p]'(by
              rw [optimalRotateRangeLoop_size, hcyc_sz]; exact hp) := by
          simp only [hloop_eq]
        rw [hget]
        exact hnext.2.2 p hp hout
    · -- `hA_done` for `d - rem' = s + 1`
      intro p hp hpmod
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (hs_next ▸ hpmod)) with heq | hlt
      · obtain ⟨k, ⟨hk_lt, hk_eq⟩, _⟩ := existsUnique_orbitStep_of_mod_eq hlen_pos hp heq
        have hupd := hcyc_upd (lo + p) (by omega) ⟨k, Nat.zero_le k, hk_lt, by rw [hk_eq]⟩
        simpa [Nat.add_sub_cancel_left] using hupd
      · have hnot : ¬ ∃ t, 0 ≤ t ∧ t < L ∧ lo + p = lo + orbitIdx len r s t := by
          rintro ⟨t, _, _, hpeq⟩
          have hp_eq : p = orbitIdx len r s t := Nat.add_left_cancel hpeq
          have hm : p % d = s := by
            rw [hp_eq, orbitIdx_mod_gcd, Nat.mod_eq_of_lt hs_lt_d]
          omega
        rw [hcyc_keep (lo + p) (by omega) hnot]
        exact hA_done p hp hlt
    · -- `hA_todo` for `d - rem' = s + 1`
      intro p hp hpmod
      have hnot : ¬ ∃ t, 0 ≤ t ∧ t < L ∧ lo + p = lo + orbitIdx len r s t := by
        rintro ⟨t, _, _, hpeq⟩
        have hp_eq : p = orbitIdx len r s t := Nat.add_left_cancel hpeq
        have hm : p % d = s := by
          rw [hp_eq, orbitIdx_mod_gcd, Nat.mod_eq_of_lt hs_lt_d]
        omega
      rw [hcyc_keep (lo + p) (by omega) hnot]
      exact hA_todo p hp (by omega)
    · -- `hA_out`
      intro p hp hout
      have hnot : ¬ ∃ t, 0 ≤ t ∧ t < L ∧ p = lo + orbitIdx len r s t := by
        rintro ⟨t, _, _, hpeq⟩
        have := orbitIdx_lt r s t hlen_pos
        omega
      rw [hcyc_keep p hp hnot]
      exact hA_out p hp hout

/-- Full pointwise and move-count specification of `optimalRotateRange`
(`alg:code_rotate`, `main.tex`, lines 411–446). -/
theorem optimalRotateRange_spec {α : Type u} (A : Array α) {lo len r : ℕ}
    (hbound : lo + len ≤ A.size) (hr : r < len ∨ len = 0) :
    let res := optimalRotateRange A lo len r
    res.moves = (if 0 < len ∧ 0 < r then len else 0) ∧
    (∀ p (hp : p < len),
      res.arr[lo + p]'(by rw [optimalRotateRange_size]; omega) =
        A[lo + (p + r) % len]'(by
          have := Nat.mod_lt (p + r) (by omega : 0 < len); omega)) ∧
    (∀ p (hp : p < A.size), (p < lo ∨ lo + len ≤ p) →
      res.arr[p]'(by rw [optimalRotateRange_size]; exact hp) = A[p]'hp) := by
  by_cases hcond : 0 < len ∧ 0 < r
  · obtain ⟨hlen_pos, hr0⟩ := hcond
    have hr_lt : r < len := by rcases hr with h | h <;> omega
    have hmul : Nat.gcd len r * (len / Nat.gcd len r) = len :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left len r)
    have hloop := optimalRotateRangeLoop_spec hr0 hr_lt A hbound (Nat.gcd len r) le_rfl A rfl 0
      (fun _ _ h ↦ by simp at h)
      (fun _ _ _ ↦ rfl)
      (fun _ _ _ ↦ rfl)
    dsimp only at hloop
    rw [Nat.sub_self, hmul, Nat.zero_add] at hloop
    have hres_eq : optimalRotateRange A lo len r =
        ⟨(optimalRotateRangeLoop A lo len r 0 len 0).1,
         (optimalRotateRangeLoop A lo len r 0 len 0).2⟩ := by
      unfold optimalRotateRange
      simp only [hlen_pos, hr0, and_self, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hres_eq]
      simp only [hlen_pos, hr0, and_self, ↓reduceIte, hloop.1]
    · intro p hp
      have hget : (optimalRotateRange A lo len r).arr[lo + p]'(by
          rw [optimalRotateRange_size]; omega) =
          (optimalRotateRangeLoop A lo len r 0 len 0).1[lo + p]'(by
            rw [optimalRotateRangeLoop_size]; omega) := by
        simp only [hres_eq]
      rw [hget]
      exact hloop.2.1 p hp
    · intro p hp hout
      have hget : (optimalRotateRange A lo len r).arr[p]'(by
          rw [optimalRotateRange_size]; exact hp) =
          (optimalRotateRangeLoop A lo len r 0 len 0).1[p]'(by
            rw [optimalRotateRangeLoop_size]; exact hp) := by
        simp only [hres_eq]
      rw [hget]
      exact hloop.2.2 p hp hout
  · have hres_eq : optimalRotateRange A lo len r = ⟨A, 0⟩ := by
      unfold optimalRotateRange
      simp only [hcond, ↓reduceIte]
    refine ⟨by rw [hres_eq]; simp [hcond], ?_, ?_⟩
    · intro p hp
      have hr0 : r = 0 := by omega
      have hget : (optimalRotateRange A lo len r).arr[lo + p]'(by
          rw [optimalRotateRange_size]; omega) = A[lo + p]'(by omega) := by
        simp only [hres_eq]
      rw [hget]
      subst hr0
      simp [Nat.mod_eq_of_lt hp]
    · intro p hp _
      simp only [hres_eq]

/-- Algorithm 1 (`optimalRotate`) preserves array length. -/
theorem optimalRotate_size {α : Type u} (A : Array α) (r : ℕ) :
    (optimalRotate A r).arr.size = A.size :=
  optimalRotateRange_size A 0 A.size r

/-- Exact move count of Algorithm 1 (`main.tex`, lines 441–442): moves every element once
when `n > 0` and `0 < r < n`, and performs `0` moves otherwise (at most `A.size` moves). -/
theorem optimalRotate_moves {α : Type u} (A : Array α) {r : ℕ} (hr : r < A.size ∨ A.size = 0) :
    (optimalRotate A r).moves = if 0 < A.size ∧ 0 < r then A.size else 0 :=
  (optimalRotateRange_spec A (by omega) hr).1

/-- Algorithm 1 performs at most `A.size` element moves (`O(n)`). -/
theorem optimalRotate_moves_le {α : Type u} (A : Array α) {r : ℕ} (hr : r < A.size ∨ A.size = 0) :
    (optimalRotate A r).moves ≤ A.size := by
  rw [optimalRotate_moves A hr]
  split_ifs <;> omega

/-- Algorithm 1 (`optimalRotate`) faithfully computes left rotation `List.rotate A.toList r`
(`main.tex`, lines 412–414). -/
theorem optimalRotate_toList {α : Type u} (A : Array α) {r : ℕ} (hr : r < A.size ∨ A.size = 0) :
    (optimalRotate A r).arr.toList = A.toList.rotate r := by
  have hspec := optimalRotateRange_spec A (lo := 0) (len := A.size) (r := r) (by omega) hr
  apply List.ext_getElem
  · simp [optimalRotate_size]
  · intro p hp₁ hp₂
    have hp_len : p < A.size := by simpa [optimalRotate_size] using hp₁
    have h1 : (optimalRotate A r).arr.toList[p]'hp₁ =
        (optimalRotateRange A 0 A.size r).arr[0 + p]'(by
          simp [optimalRotateRange_size, hp_len]) := by
      simp [optimalRotate, Array.getElem_toList]
    rw [h1, hspec.2.1 p hp_len]
    simp [List.getElem_rotate]

/-- In-place block swap via `optimalRotateRange`: when `A.toList = pre ++ a₂ ++ b₁ ++ suf`,
calling `optimalRotateRange A pre.length (a₂.length + b₁.length) r` with `r = a₂.length`
(or `r = 0` when `b₁ = []`) swaps `a₂` and `b₁` in place while leaving `pre` and `suf`
untouched (`main.tex`, lines 750–766, 793–796). -/
theorem optimalRotateRange_swap_blocks {α : Type u} (A : Array α) (pre a₂ b₁ suf : List α)
    (hA : A.toList = pre ++ a₂ ++ b₁ ++ suf)
    (r : ℕ) (hr_eq : r = if b₁.length = 0 then 0 else a₂.length) :
    let lo := pre.length
    let len := a₂.length + b₁.length
    let res := optimalRotateRange A lo len r
    res.arr.toList = pre ++ b₁ ++ a₂ ++ suf ∧
    res.moves ≤ len := by
  have hA_sz : A.size = pre.length + a₂.length + b₁.length + suf.length := by
    have := congrArg List.length hA
    simpa [List.length_append, Nat.add_assoc] using this
  have hr_cond : r < a₂.length + b₁.length ∨ a₂.length + b₁.length = 0 := by
    by_cases hb : b₁.length = 0
    · simp only [hb, ↓reduceIte] at hr_eq
      subst hr_eq
      by_cases ha : a₂.length = 0 <;> omega
    · simp only [hb, ↓reduceIte] at hr_eq
      omega
  have hspec := optimalRotateRange_spec A (lo := pre.length) (len := a₂.length + b₁.length)
    (r := r) (by omega) hr_cond
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem
    · simp [optimalRotateRange_size, hA_sz, List.length_append]
      omega
    · intro idx h1 h2
      have hidx_A : idx < A.size := by simpa [optimalRotateRange_size] using h1
      have hget_res :
          (optimalRotateRange A pre.length (a₂.length + b₁.length) r).arr.toList[idx]'h1 =
          (optimalRotateRange A pre.length (a₂.length + b₁.length) r).arr[idx]'(by
            rw [optimalRotateRange_size]; exact hidx_A) := rfl
      rw [hget_res]
      have hget_A : ∀ j (hj : j < A.size),
          A[j]'hj = (pre ++ a₂ ++ b₁ ++ suf)[j]'(by
            have hlen := congrArg List.length hA
            rw [← hlen]
            exact hj) := by
        intro j hj
        have : A.toList[j]'(by simpa using hj) = A[j]'hj := rfl
        rw [← this]
        simp [hA]
      by_cases hlt_pre : idx < pre.length
      · rw [hspec.2.2 idx hidx_A (Or.inl hlt_pre), hget_A idx hidx_A]
        simp only [List.append_assoc]
        rw [List.getElem_append_left hlt_pre, List.getElem_append_left hlt_pre]
      · by_cases hlt_mid : idx < pre.length + (a₂.length + b₁.length)
        · set p := idx - pre.length
          have hp_lt : p < a₂.length + b₁.length := by omega
          have hidx_eq : pre.length + p = idx := by omega
          have hupd := hspec.2.1 p hp_lt
          simp only [hidx_eq] at hupd
          rw [hupd, hget_A _ _]
          simp only [List.append_assoc]
          by_cases hb : b₁.length = 0
          · have hb_nil : b₁ = [] := List.eq_nil_of_length_eq_zero hb
            subst hb_nil
            have hr0 : r = 0 := by simp [hr_eq]
            subst hr0
            have hp_a2 : p < a₂.length := by simpa using hp_lt
            simp only [List.length_nil, Nat.add_zero, List.nil_append, Nat.mod_eq_of_lt hp_a2]
            congr 1
          · have hr_val : r = a₂.length := by simp [hr_eq, hb]
            subst hr_val
            rw [List.getElem_append_right (by omega :
                  pre.length ≤ pre.length + (p + a₂.length) % (a₂.length + b₁.length)),
                List.getElem_append_right (by omega : pre.length ≤ idx)]
            simp only [Nat.add_sub_cancel_left]
            by_cases hp_b : p < b₁.length
            · have hmod : (p + a₂.length) % (a₂.length + b₁.length) = a₂.length + p := by
                rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp only [hmod]
              rw [List.getElem_append_right (by omega : a₂.length ≤ a₂.length + p),
                  List.getElem_append_left (by omega : a₂.length + p - a₂.length < b₁.length),
                  List.getElem_append_left hp_b]
              congr 1
              omega
            · have hmod : (p + a₂.length) % (a₂.length + b₁.length) = p - b₁.length := by
                have h1' : p + a₂.length = (a₂.length + b₁.length) + (p - b₁.length) := by omega
                rw [h1', Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              simp only [hmod]
              rw [List.getElem_append_left (by omega : p - b₁.length < a₂.length),
                  List.getElem_append_right (by omega : b₁.length ≤ idx - pre.length),
                  List.getElem_append_left (by omega : idx - pre.length - b₁.length < a₂.length)]
        · rw [hspec.2.2 idx hidx_A (Or.inr (by omega)), hget_A idx hidx_A]
          have hlen1 : (pre ++ a₂ ++ b₁).length = pre.length + a₂.length + b₁.length := by
            simp only [List.length_append]
          have hlen2 : (pre ++ b₁ ++ a₂).length = pre.length + b₁.length + a₂.length := by
            simp only [List.length_append]
          rw [List.getElem_append_right (by omega : (pre ++ a₂ ++ b₁).length ≤ idx),
              List.getElem_append_right (by omega : (pre ++ b₁ ++ a₂).length ≤ idx)]
          congr 1
          omega
  · rw [hspec.1]
    split_ifs <;> omega

/-- An in-place block swap via `optimalRotateRange` always produces a permutation of the array. -/
theorem optimalRotateRange_swap_perm {α : Type u} (A : Array α)
    (lo aLen bLen : ℕ) (hbound : lo + aLen + bLen ≤ A.size)
    (r : ℕ) (hr : r = if bLen = 0 then 0 else aLen) :
    (optimalRotateRange A lo (aLen + bLen) r).arr.toList.Perm A.toList := by
  set pre := A.toList.take lo
  set a₂ := (A.toList.drop lo).take aLen
  set b₁ := (A.toList.drop (lo + aLen)).take bLen
  set suf := A.toList.drop (lo + aLen + bLen)
  have hpre_len : pre.length = lo := by simp [pre]; omega
  have ha₂_len : a₂.length = aLen := by simp [a₂]; omega
  have hb₁_len : b₁.length = bLen := by simp [b₁]; omega
  have hA_split : A.toList = pre ++ a₂ ++ b₁ ++ suf := by
    have h1 : A.toList = pre ++ A.toList.drop lo := (List.take_append_drop lo A.toList).symm
    have h2 : A.toList.drop lo = a₂ ++ (A.toList.drop lo).drop aLen :=
      (List.take_append_drop aLen (A.toList.drop lo)).symm
    have hdrop1 : (A.toList.drop lo).drop aLen = A.toList.drop (lo + aLen) := by
      rw [List.drop_drop, Nat.add_comm]
    have h3 : A.toList.drop (lo + aLen) = b₁ ++ (A.toList.drop (lo + aLen)).drop bLen :=
      (List.take_append_drop bLen (A.toList.drop (lo + aLen))).symm
    have hdrop2 : (A.toList.drop (lo + aLen)).drop bLen = suf := by
      simp only [suf, List.drop_drop]
    rw [h1, h2, hdrop1, h3, hdrop2]
    simp only [List.append_assoc]
  have hswap := optimalRotateRange_swap_blocks A pre a₂ b₁ suf hA_split r
    (by simpa [hb₁_len, ha₂_len] using hr)
  have hrot_list : (optimalRotateRange A lo (aLen + bLen) r).arr.toList =
      pre ++ b₁ ++ a₂ ++ suf := by
    simpa [hpre_len, ha₂_len, hb₁_len] using hswap.1
  rw [hrot_list, hA_split]
  simp only [List.append_assoc]
  refine List.Perm.append_left pre ?_
  rw [← List.append_assoc b₁ a₂ suf, ← List.append_assoc a₂ b₁ suf]
  exact List.perm_append_comm.append_right suf

end Papers.arxiv_2509_24540
