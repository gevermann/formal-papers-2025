module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.BPEncodings

/-!
# Explicit `2-BP` Construction for `ilangoGamma` and Evaluation Correctness (Corollary 28)

This module supplies the explicit branching program `ilangoPartialBP G` computing `ilangoGamma G`
(`eval_ilangoPartialBP`), together with the Phase 1 and Phase 2 invariants used in Section 6.
The read-`2` bound and polynomial-time computability certificate are proved in `Partial2BPPolyTime`.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.PartialMCSP

public section

/-! ### Explicit `2-BP` Construction for `ilangoGamma G` (Corollary 28) -/

section Ilango2BP

/-- Extract bit `j` (0-indexed from LSB) of natural number `s`. -/
@[expose] def bitGet (s j : ℕ) : Bool := (s / 2 ^ j) % 2 == 1

theorem bitGet_def (s j : ℕ) : bitGet s j = ((s / 2 ^ j) % 2 == 1) := rfl

/-- Pack 13 Booleans into a natural number `< 8192`. -/
@[expose] def pack13 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) : ℕ :=
  b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat + 2 *
  (b4.toNat + 2 * (b5.toNat + 2 * (b6.toNat + 2 * (b7.toNat + 2 *
  (b8.toNat + 2 * (b9.toNat + 2 * (b10.toNat + 2 * (b11.toNat + 2 * b12.toNat)))))))))))

private theorem pack13_lt (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) :
    pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 < 8192 := by
  dsimp only [pack13]
  have := Bool.toNat_le b0; have := Bool.toNat_le b1; have := Bool.toNat_le b2
  have := Bool.toNat_le b3; have := Bool.toNat_le b4; have := Bool.toNat_le b5
  have := Bool.toNat_le b6; have := Bool.toNat_le b7; have := Bool.toNat_le b8
  have := Bool.toNat_le b9; have := Bool.toNat_le b10; have := Bool.toNat_le b11
  have := Bool.toNat_le b12; omega

/-- Initial packed state for Phase 1 of `ilangoPartialBP`. -/
@[expose] def phase1Init : ℕ :=
  pack13 true true false false true false false true true false true true false

theorem phase1Init_def : phase1Init =
    pack13 true true false false true false false true true false true true false := rfl

theorem phase1Init_lt : phase1Init < 8192 := pack13_lt ..

/-- Phase 1 transition for `ilangoPartialBP` at step `t < 6 * n` (`sub = t % 3`, `i = t / 3`),
tracking Clauses (1)–(6). Returns a packed state `< 8192`. -/
@[expose] def phase1Step (n t s : ℕ) (b : Bool) : ℕ :=
  let sub := t % 3
  let inLeft := decide (t / 3 < n)
  let b0 := bitGet s 0
  let b1 := bitGet s 1
  let b2 := bitGet s 2
  let b3 := bitGet s 3
  let b4 := bitGet s 4
  let b5 := bitGet s 5
  let b6 := bitGet s 6
  let b7 := bitGet s 7
  let b8 := bitGet s 8
  let b9 := bitGet s 9
  let b10 := bitGet s 10
  let b11 := bitGet s 11
  let b12 := bitGet s 12
  if sub == 0 then
    pack13 (b0 && !b) (b1 && b) (b2 || (inLeft && b)) (b3 || (!inLeft && b))
      b4 (b5 || b) b6 b7 b8 b9 b10 b11 b12
  else if sub == 1 then
    pack13 b0 b1 b2 b3 (b4 && !b) (b5 || b) b6 b7 b8 b9 b10 b11 b
  else
    pack13 b0 b1 b2 b3 b4 b5 (b6 || (b12 && b))
      (b7 && !b) (b8 && b) (b9 || b) (b10 && (b == inLeft)) (b11 && (b == !inLeft)) b12

theorem phase1Step_def (n t s : ℕ) (b : Bool) : phase1Step n t s b =
    if t % 3 == 0 then
      pack13 (bitGet s 0 && !b) (bitGet s 1 && b) (bitGet s 2 || (decide (t / 3 < n) && b))
        (bitGet s 3 || (!decide (t / 3 < n) && b)) (bitGet s 4) (bitGet s 5 || b) (bitGet s 6)
        (bitGet s 7) (bitGet s 8) (bitGet s 9) (bitGet s 10) (bitGet s 11) (bitGet s 12)
    else if t % 3 == 1 then
      pack13 (bitGet s 0) (bitGet s 1) (bitGet s 2) (bitGet s 3) (bitGet s 4 && !b)
        (bitGet s 5 || b) (bitGet s 6) (bitGet s 7) (bitGet s 8) (bitGet s 9) (bitGet s 10)
        (bitGet s 11) b
    else
      pack13 (bitGet s 0) (bitGet s 1) (bitGet s 2) (bitGet s 3) (bitGet s 4) (bitGet s 5)
        (bitGet s 6 || (bitGet s 12 && b)) (bitGet s 7 && !b) (bitGet s 8 && b) (bitGet s 9 || b)
        (bitGet s 10 && (b == decide (t / 3 < n)))
        (bitGet s 11 && (b == !decide (t / 3 < n))) (bitGet s 12) := rfl

theorem phase1Step_lt (n t s : ℕ) (b : Bool) : phase1Step n t s b < 8192 := by
  dsimp only [phase1Step]
  split_ifs <;> exact pack13_lt ..

/-- Outcome after Phase 1 finishes step `6 * n - 1`: `some out` for Clauses (1)–(6),
`none` if Phase 2 must be entered. -/
@[expose] def phase1Final (s : ℕ) : Option Bool :=
  if bitGet s 0 then some (bitGet s 6)
  else if bitGet s 1 then some (bitGet s 9)
  else if bitGet s 8 then some (bitGet s 5)
  else if bitGet s 7 then some false
  else if bitGet s 10 && bitGet s 4 then some (bitGet s 2)
  else if bitGet s 11 && bitGet s 4 then some (bitGet s 3)
  else none

/-- Width of each Phase 2 layer: `2 * (n + 1)^4`. -/
@[expose] def phase2Width (n : ℕ) : ℕ := 2 * (n + 1) ^ 4

theorem phase2Width_def (n : ℕ) : phase2Width n = 2 * (n + 1) ^ 4 := rfl

theorem phase2Width_pos (n : ℕ) : 0 < phase2Width n := by
  dsimp only [phase2Width]; positivity

/-- Pack `(bad, k, k', j, j')` into `[0, 2 * (n + 1)^4)`. -/
@[expose] def pack5 (n : ℕ) (bad : Bool) (k k' j j' : ℕ) : ℕ :=
  let B := n + 1
  bad.toNat * B ^ 4 + k * B ^ 3 + k' * B ^ 2 + j * B + j'

theorem pack5_def (n : ℕ) (bad : Bool) (k k' j j' : ℕ) :
    pack5 n bad k k' j j' =
      bad.toNat * (n + 1) ^ 4 + k * (n + 1) ^ 3 + k' * (n + 1) ^ 2 + j * (n + 1) + j' := rfl

private theorem pack5_lt {n : ℕ} {bad : Bool} {k k' j j' : ℕ}
    (hk : k ≤ n) (hk' : k' ≤ n) (hj : j ≤ n) (hj' : j' ≤ n) :
    pack5 n bad k k' j j' < phase2Width n := by
  dsimp only [pack5, phase2Width]
  set B := n + 1
  have hB_eq : B = n + 1 := rfl
  have h1 := Bool.toNat_le bad
  have hB : 0 < B := Nat.succ_pos n
  have hB2 : 0 < B ^ 2 := by positivity
  have hB3 : 0 < B ^ 3 := by positivity
  have htail : k * B ^ 3 + k' * B ^ 2 + j * B + j' < B ^ 4 := by
    calc k * B ^ 3 + k' * B ^ 2 + j * B + j'
        ≤ n * B ^ 3 + n * B ^ 2 + n * B + n := by nlinarith
      _ < B * B ^ 3 := by nlinarith [hB_eq]
      _ = B ^ 4 := by ring
  calc bad.toNat * B ^ 4 + k * B ^ 3 + k' * B ^ 2 + j * B + j'
      < bad.toNat * B ^ 4 + B ^ 4 := by omega
    _ ≤ 1 * B ^ 4 + B ^ 4 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _
    _ = 2 * B ^ 4 := by ring

/-- Initial packed state for Phase 2 (`(bad = false, n, n, n, n)`). -/
@[expose] def phase2Init (n : ℕ) : ℕ := pack5 n false n n n n

theorem phase2Init_def (n : ℕ) : phase2Init n = pack5 n false n n n n := rfl

theorem phase2Init_lt (n : ℕ) : phase2Init n < phase2Width n :=
  pack5_lt le_rfl le_rfl le_rfl le_rfl

/-- Phase 2 transition at step `t < 6 * n` on bit `b : Bool`. -/
@[expose] def phase2Step (n t s : ℕ) (b : Bool) : ℕ :=
  let B := n + 1
  let bad := decide (s / B ^ 4 == 1)
  let rem := s % B ^ 4
  let k := rem / B ^ 3
  let k' := (rem / B ^ 2) % B
  let j := (rem / B) % B
  let j' := rem % B
  if bad then s
  else if t < n then
    if b then s else if k == n then pack5 n false t k' j j' else pack5 n true k k' j j'
  else if t < 2 * n then
    if b then s else if k' == n then pack5 n false k (t - n) j j' else pack5 n true k k' j j'
  else if t < 4 * n then
    if b then pack5 n true k k' j j' else s
  else if t < 5 * n then
    if b then (if j == n then pack5 n false k k' (t - 4 * n) j' else pack5 n true k k' j j') else s
  else
    if b then (if j' == n then pack5 n false k k' j (t - 5 * n) else pack5 n true k k' j j') else s

theorem phase2Step_def (n t s : ℕ) (b : Bool) : phase2Step n t s b =
    let B := n + 1; let rem := s % B ^ 4; let k := rem / B ^ 3; let k' := (rem / B ^ 2) % B
    let j := (rem / B) % B; let j' := rem % B
    if decide (s / B ^ 4 == 1) then s
    else if t < n then
      if b then s else if k == n then pack5 n false t k' j j' else pack5 n true k k' j j'
    else if t < 2 * n then
      if b then s else if k' == n then pack5 n false k (t - n) j j' else pack5 n true k k' j j'
    else if t < 4 * n then if b then pack5 n true k k' j j' else s
    else if t < 5 * n then
      if b then (if j == n then pack5 n false k k' (t - 4 * n) j' else pack5 n true k k' j j')
      else s
    else
      if b then (if j' == n then pack5 n false k k' j (t - 5 * n) else pack5 n true k k' j j')
      else s := rfl

theorem phase2Step_lt {n t s : ℕ} (_ht : t < 6 * n) (hs : s < phase2Width n) (b : Bool) :
    phase2Step n t s b < phase2Width n := by
  dsimp only [phase2Step]
  set B := n + 1
  have hB0 : 0 < B := Nat.succ_pos n
  have hrem_lt : s % B ^ 4 < B ^ 4 := Nat.mod_lt s (by positivity)
  have hk_le : (s % B ^ 4) / B ^ 3 ≤ n := by
    have hdiv : (s % B ^ 4) / B ^ 3 < B :=
      Nat.div_lt_of_lt_mul (by simpa only [pow_succ, mul_comm] using hrem_lt)
    omega
  have hk'_le : ((s % B ^ 4) / B ^ 2) % B ≤ n := by
    have := Nat.mod_lt ((s % B ^ 4) / B ^ 2) hB0; omega
  have hj_le : ((s % B ^ 4) / B) % B ≤ n := by
    have := Nat.mod_lt ((s % B ^ 4) / B) hB0; omega
  have hj'_le : (s % B ^ 4) % B ≤ n := by
    have := Nat.mod_lt (s % B ^ 4) hB0; omega
  split_ifs <;> first | exact hs | exact pack5_lt (by omega) (by omega) (by omega) (by omega)

/-- Final Phase 2 check against edge list `G.2`. -/
@[expose] def phase2Accept (G : BipartitePermutationGraph) (s : ℕ) : Bool :=
  let n := G.1
  let B := n + 1
  let bad := decide (s / B ^ 4 == 1)
  let rem := s % B ^ 4
  let k := rem / B ^ 3
  let k' := (rem / B ^ 2) % B
  let j := (rem / B) % B
  let j' := rem % B
  !bad && decide (k < n) && decide (k' < n) && decide (j < n) && decide (j' < n) &&
    G.2.any (fun e => decide (e = ((j, k), (j', k'))))

theorem phase2Accept_def (G : BipartitePermutationGraph) (s : ℕ) : phase2Accept G s =
    (let B := G.1 + 1; let rem := s % B ^ 4; let k := rem / B ^ 3; let k' := (rem / B ^ 2) % B
    let j := (rem / B) % B; let j' := rem % B
    !decide (s / B ^ 4 == 1) && decide (k < G.1) && decide (k' < G.1) && decide (j < G.1) &&
      decide (j' < G.1) && G.2.any (fun e => decide (e = ((j, k), (j', k'))))) := rfl

/-- Variable queried at Phase 1 step `t < 6 * n` (interleaving `x_i, y_i, z_i`). -/
@[expose] def phase1Var (n t : ℕ) : ℕ :=
  let i := t / 3
  let sub := t % 3
  if sub == 0 then i
  else if sub == 1 then 2 * n + i
  else 4 * n + i

theorem phase1Var_lt {n t : ℕ} (ht : t < 6 * n) : phase1Var n t < 6 * n := by
  dsimp only [phase1Var]
  split_ifs <;> omega

theorem phase1Var_injOn {n t₁ t₂ : ℕ} (h1 : t₁ < 6 * n) (h2 : t₂ < 6 * n)
    (heq : phase1Var n t₁ = phase1Var n t₂) : t₁ = t₂ := by
  dsimp only [phase1Var] at heq
  simp only [beq_iff_eq] at heq
  have hd1 := Nat.div_add_mod t₁ 3
  have hm1 := Nat.mod_lt t₁ (by omega : 0 < 3)
  have hd2 := Nat.div_add_mod t₂ 3
  have hm2 := Nat.mod_lt t₂ (by omega : 0 < 3)
  split_ifs at heq <;> omega

/-- Total number of nodes in `ilangoPartialBP G` (for `G.1 ≥ 1`). -/
@[expose] def ilangoBPSize (n : ℕ) : ℕ :=
  3 + 6 * n * phase2Width n + 6 * n * 8192

theorem ilangoBPSize_def (n : ℕ) :
    ilangoBPSize n = 3 + 6 * n * phase2Width n + 6 * n * 8192 := rfl

/-- Step function for `ilangoPartialBP G` over nodes `0 .. ilangoBPSize G.1 - 1`:
* `0`: `sink none` (`*`)
* `1`: `sink (some false)` (`0`)
* `2`: `sink (some true)` (`1`)
* `3 .. 3 + 6n*W₂ - 1`: Phase 2 layer `r₂ = (k - 3) / W₂` (`t₂ = 6n - 1 - r₂`),
  state `s₂ = (k - 3) % W₂`
* `3 + 6n*W₂ .. ilangoBPSize n - 1`: Phase 1 layer `r₁ = (k - base₁) / 8192`,
  state `s₁ = (k - base₁) % 8192`.
-/
@[expose] def ilangoBPNodeStep (G : BipartitePermutationGraph) (k : ℕ) :
    Bool × Option Bool × ℕ × ℕ × ℕ :=
  let n := G.1
  let W₂ := phase2Width n
  let base₁ := 3 + 6 * n * W₂
  if k == 0 then (true, none, 0, 0, 0)
  else if k == 1 then (true, some false, 0, 0, 0)
  else if k == 2 then (true, some true, 0, 0, 0)
  else if k < base₁ then
    let pos := k - 3
    let r₂ := pos / W₂
    let s₂ := pos % W₂
    let t₂ := 6 * n - 1 - r₂
    let nextNode (b : Bool) : ℕ :=
      let s₂' := phase2Step n t₂ s₂ b
      if r₂ == 0 then
        if phase2Accept G s₂' then 2 else 0
      else
        3 + (r₂ - 1) * W₂ + s₂'
    (false, none, t₂, nextNode false, nextNode true)
  else
    let pos := k - base₁
    let r₁ := pos / 8192
    let s₁ := pos % 8192
    let t₁ := 6 * n - 1 - r₁
    let p2start := 3 + (6 * n - 1) * W₂ + phase2Init n
    let nextNode (b : Bool) : ℕ :=
      let s₁' := phase1Step n t₁ s₁ b
      if r₁ == 0 then
        match phase1Final s₁' with
        | some false => 1
        | some true => 2
        | none => p2start
      else
        base₁ + (r₁ - 1) * 8192 + s₁'
    (false, none, phase1Var n t₁, nextNode false, nextNode true)

theorem ilangoBPNodeStep_bounds (G : BipartitePermutationGraph) (hn : 1 ≤ G.1)
    {k : ℕ} (hk : k < ilangoBPSize G.1) (h3 : 3 ≤ k) :
    let st := ilangoBPNodeStep G k
    st.1 = false ∧ st.2.1 = none ∧ st.2.2.1 < 6 * G.1 ∧ st.2.2.2.1 < k ∧ st.2.2.2.2 < k := by
  dsimp only [ilangoBPNodeStep, ilangoBPSize] at hk ⊢
  set n := G.1
  set W₂ := phase2Width n
  set base₁ := 3 + 6 * n * W₂
  have hn1 : 1 ≤ n := hn
  have h6_pos : 1 ≤ 6 * n := by omega
  have hbase : base₁ = 3 + 6 * n * W₂ := rfl
  have h0 : (k == 0) = false := beq_false_of_ne (by omega)
  have h1 : (k == 1) = false := beq_false_of_ne (by omega)
  have h2 : (k == 2) = false := beq_false_of_ne (by omega)
  simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : k < base₁
  · simp only [hlt, ↓reduceIte]
    have hW₂ : 0 < W₂ := phase2Width_pos n
    have hmul : k - 3 < W₂ * (6 * n) := by rw [Nat.mul_comm]; omega
    have hr₂ : (k - 3) / W₂ < 6 * n := Nat.div_lt_of_lt_mul hmul
    have ht₂ : 6 * n - 1 - (k - 3) / W₂ < 6 * n := by
      rw [Nat.sub_sub, Nat.add_comm]; exact Nat.sub_lt h6_pos (Nat.succ_pos _)
    have hs₂ : (k - 3) % W₂ < W₂ := Nat.mod_lt _ hW₂
    have hnext (b : Bool) :
        (if (k - 3) / W₂ == 0 then
          if phase2Accept G (phase2Step n (6 * n - 1 - (k - 3) / W₂) ((k - 3) % W₂) b) then 2
          else 0
        else 3 + ((k - 3) / W₂ - 1) * W₂ +
          phase2Step n (6 * n - 1 - (k - 3) / W₂) ((k - 3) % W₂) b) < k := by
      have hs' := phase2Step_lt ht₂ hs₂ b
      split_ifs with hr0 hacc
      · omega
      · omega
      · have hr_pos : 1 ≤ (k - 3) / W₂ := by
          have : (k - 3) / W₂ ≠ 0 := by simpa [beq_iff_eq] using hr0
          omega
        have hdiv_mod : (k - 3) / W₂ * W₂ + (k - 3) % W₂ = k - 3 :=
          Nat.div_add_mod' (k - 3) W₂
        have hsub : ((k - 3) / W₂ - 1) * W₂ + W₂ = (k - 3) / W₂ * W₂ := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hr_pos)]
        omega
    exact ⟨trivial, trivial, ht₂, hnext false, hnext true⟩
  · simp only [hlt, ↓reduceIte]
    have hmul : k - base₁ < 8192 * (6 * n) := by rw [Nat.mul_comm]; omega
    have hr₁ : (k - base₁) / 8192 < 6 * n := Nat.div_lt_of_lt_mul hmul
    have ht₁ : 6 * n - 1 - (k - base₁) / 8192 < 6 * n := by
      rw [Nat.sub_sub, Nat.add_comm]; exact Nat.sub_lt h6_pos (Nat.succ_pos _)
    have hW₂ : 0 < W₂ := phase2Width_pos n
    have hp2 : 3 + (6 * n - 1) * W₂ + phase2Init n < base₁ := by
      have hini := phase2Init_lt n
      have hsub : (6 * n - 1) * W₂ + W₂ = 6 * n * W₂ := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h6_pos)]
      omega
    have hnext (b : Bool) :
        (if (k - base₁) / 8192 == 0 then
          match phase1Final (phase1Step n (6 * n - 1 - (k - base₁) / 8192) ((k -
            base₁) % 8192) b) with
          | some false => 1
          | some true => 2
          | none => 3 + (6 * n - 1) * W₂ + phase2Init n
        else base₁ + ((k - base₁) / 8192 - 1) * 8192 +
          phase1Step n (6 * n - 1 - (k - base₁) / 8192) ((k - base₁) % 8192) b) < k := by
      have hs' := phase1Step_lt n (6 * n - 1 - (k - base₁) / 8192) ((k - base₁) % 8192) b
      split_ifs with hr0
      · cases phase1Final _ with
        | none => dsimp only; exact hp2.trans_le (Nat.le_of_not_lt hlt)
        | some out => cases out <;> dsimp only <;> omega
      · have hr_pos : 1 ≤ (k - base₁) / 8192 := by
          have : (k - base₁) / 8192 ≠ 0 := by simpa [beq_iff_eq] using hr0
          omega
        have hdiv_mod : (k - base₁) / 8192 * 8192 + (k - base₁) % 8192 = k - base₁ :=
          Nat.div_add_mod' (k - base₁) 8192
        have hsub : ((k - base₁) / 8192 - 1) * 8192 + 8192 = (k - base₁) / 8192 * 8192 := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hr_pos)]
        omega
    exact ⟨trivial, trivial, phase1Var_lt ht₁, hnext false, hnext true⟩

theorem ilangoBPNodeStep_zero (G : BipartitePermutationGraph) :
    ilangoBPNodeStep G 0 = (true, none, 0, 0, 0) := by simp [ilangoBPNodeStep]

theorem ilangoBPNodeStep_one (G : BipartitePermutationGraph) :
    ilangoBPNodeStep G 1 = (true, some false, 0, 0, 0) := by simp [ilangoBPNodeStep]

theorem ilangoBPNodeStep_two (G : BipartitePermutationGraph) :
    ilangoBPNodeStep G 2 = (true, some true, 0, 0, 0) := by simp [ilangoBPNodeStep]

theorem ilangoBPNodeStep_phase2 (G : BipartitePermutationGraph) {k : ℕ}
    (h3 : 3 ≤ k) (hlt : k < 3 + 6 * G.1 * phase2Width G.1) :
    let W₂ := phase2Width G.1; let r₂ := (k - 3) / W₂; let s₂ := (k - 3) % W₂
    let t₂ := 6 * G.1 - 1 - r₂
    let nextNode (b : Bool) :=
      if r₂ == 0 then if phase2Accept G (phase2Step G.1 t₂ s₂ b) then 2 else 0
      else 3 + (r₂ - 1) * W₂ + phase2Step G.1 t₂ s₂ b
    ilangoBPNodeStep G k = (false, none, t₂, nextNode false, nextNode true) := by
  have h0 : (k == 0) = false := beq_false_of_ne (by omega)
  have h1 : (k == 1) = false := beq_false_of_ne (by omega)
  have h2 : (k == 2) = false := beq_false_of_ne (by omega)
  simp [ilangoBPNodeStep, h0, h1, h2, hlt]

theorem ilangoBPNodeStep_phase1 (G : BipartitePermutationGraph) {k : ℕ}
    (hle : 3 + 6 * G.1 * phase2Width G.1 ≤ k) :
    let W₂ := phase2Width G.1; let base₁ := 3 + 6 * G.1 * W₂
    let r₁ := (k - base₁) / 8192; let s₁ := (k - base₁) % 8192; let t₁ := 6 * G.1 - 1 - r₁
    let p2s := 3 + (6 * G.1 - 1) * W₂ + phase2Init G.1
    let nextNode (b : Bool) :=
      if r₁ == 0 then
        match phase1Final (phase1Step G.1 t₁ s₁ b) with
        | some false => 1 | some true => 2 | none => p2s
      else base₁ + (r₁ - 1) * 8192 + phase1Step G.1 t₁ s₁ b
    ilangoBPNodeStep G k = (false, none, phase1Var G.1 t₁, nextNode false, nextNode true) := by
  have h0 : (k == 0) = false := beq_false_of_ne (by omega)
  have h1 : (k == 1) = false := beq_false_of_ne (by omega)
  have h2 : (k == 2) = false := beq_false_of_ne (by omega)
  have hlt : ¬ (k < 3 + 6 * G.1 * phase2Width G.1) := by omega
  simp [ilangoBPNodeStep, h0, h1, h2, hlt]

/-- Typed step function for `ilangoPartialBP G` (`1 ≤ G.1`). -/
@[expose] def ilangoBPStepFn (G : BipartitePermutationGraph) (hn : 1 ≤ G.1)
    (k : ℕ) (hk : k < ilangoBPSize G.1) : PartialBP.Step (Fin (6 * G.1)) (Fin k) :=
  if h3 : k < 3 then
    .sink (if k == 0 then none else if k == 1 then some false else some true)
  else
    let hb := ilangoBPNodeStep_bounds G hn hk (by omega)
    let st := ilangoBPNodeStep G k
    .branch ⟨st.2.2.1, hb.2.2.1⟩ fun b =>
      if b then ⟨st.2.2.2.2, hb.2.2.2.2⟩ else ⟨st.2.2.2.1, hb.2.2.2.1⟩

theorem ilangoBPStepFn_of_lt (G : BipartitePermutationGraph) (hn : 1 ≤ G.1)
    {k : ℕ} (hk : k < ilangoBPSize G.1) (h3 : k < 3) :
    ilangoBPStepFn G hn k hk =
      .sink (if k == 0 then none else if k == 1 then some false else some true) :=
  dite_eq_left h3

theorem ilangoBPStepFn_of_not_lt (G : BipartitePermutationGraph) (hn : 1 ≤ G.1)
    {k : ℕ} (hk : k < ilangoBPSize G.1) (h3 : ¬ k < 3) :
    ilangoBPStepFn G hn k hk =
      .branch ⟨(ilangoBPNodeStep G k).2.2.1, (ilangoBPNodeStep_bounds G hn hk (by omega)).2.2.1⟩
        fun b => if b then
          ⟨(ilangoBPNodeStep G k).2.2.2.2, (ilangoBPNodeStep_bounds G hn hk (by omega)).2.2.2.2⟩
        else
          ⟨(ilangoBPNodeStep G k).2.2.2.1, (ilangoBPNodeStep_bounds G hn hk (by omega)).2.2.2.1⟩ :=
  dite_eq_right h3

theorem partialStepToRaw_ilangoBPStepFn (G : BipartitePermutationGraph) (hn : 1 ≤ G.1)
    (k : ℕ) (hk : k < ilangoBPSize G.1) :
    partialStepToRaw (ilangoBPStepFn G hn k hk) = ilangoBPNodeStep G k := by
  dsimp only [ilangoBPStepFn]
  by_cases h3 : k < 3
  · simp only [h3, ↓reduceDIte]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [ilangoBPNodeStep]
  · simp only [h3, ↓reduceDIte]
    have hb := ilangoBPNodeStep_bounds G hn hk (by omega)
    rw [partialStepToRaw_branch]
    ext <;> simp [hb.1, hb.2.1]

/-- Explicit `PartialBP` for `ilangoGamma G` (`1 ≤ G.1`). -/
@[expose] def ilangoPartialBP (G : BipartitePermutationGraph) (hn : 1 ≤ G.1) :
    PartialBP (Fin (6 * G.1)) where
  nodes := PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)
  start := ⟨3 + 6 * G.1 * phase2Width G.1 + (6 * G.1 - 1) * 8192 + phase1Init, by
    dsimp only [ilangoBPSize]
    have hp := phase1Init_lt
    have h6 : 1 ≤ 6 * G.1 := by omega
    have hsub : (6 * G.1 - 1) * 8192 + 8192 = 6 * G.1 * 8192 := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h6)]
    omega⟩

theorem ilangoPartialBP_nodes (G : BipartitePermutationGraph) (hn : 1 ≤ G.1) :
    (ilangoPartialBP G hn).nodes = PartialBP.Nodes.ofFn (ilangoBPStepFn G hn) := rfl

theorem ilangoPartialBP_start (G : BipartitePermutationGraph) (hn : 1 ≤ G.1) :
    (ilangoPartialBP G hn).start.1 =
      3 + 6 * G.1 * phase2Width G.1 + (6 * G.1 - 1) * 8192 + phase1Init := rfl

/-! #### Fast Unpacking Lemmas (`bitGet_pack13` & `unpack5_pack5`) -/

private theorem bitGet_zero_cons (b : Bool) (r : ℕ) : bitGet (b.toNat + 2 * r) 0 = b := by
  cases b <;> simp [bitGet, Nat.add_mod]

private theorem bitGet_succ_cons (b : Bool) (r j : ℕ) :
    bitGet (b.toNat + 2 * r) (j + 1) = bitGet r j := by
  dsimp only [bitGet]
  rw [pow_succ', ← Nat.div_div_eq_div_mul]
  have hdiv : (b.toNat + 2 * r) / 2 = r := by
    cases b
    · change (0 + 2 * r) / 2 = r; omega
    · change (1 + 2 * r) / 2 = r; omega
  rw [hdiv]

private theorem bitGet_pack13 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) :
    let s := pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    bitGet s 0 = b0 ∧ bitGet s 1 = b1 ∧ bitGet s 2 = b2 ∧ bitGet s 3 = b3 ∧
    bitGet s 4 = b4 ∧ bitGet s 5 = b5 ∧ bitGet s 6 = b6 ∧ bitGet s 7 = b7 ∧
    bitGet s 8 = b8 ∧ bitGet s 9 = b9 ∧ bitGet s 10 = b10 ∧ bitGet s 11 = b11 ∧
    bitGet s 12 = b12 := by
  dsimp only [pack13]
  refine ⟨bitGet_zero_cons .., ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [bitGet_succ_cons]
  all_goals try exact bitGet_zero_cons ..
  cases b12 <;> simp [bitGet]

private theorem unpack5_pack5 (n : ℕ) (bad : Bool) {k k' j j' : ℕ}
    (hk : k ≤ n) (hk' : k' ≤ n) (hj : j ≤ n) (hj' : j' ≤ n) :
    let B := n + 1
    let s := pack5 n bad k k' j j'
    s / B ^ 4 = bad.toNat ∧
    (s % B ^ 4) / B ^ 3 = k ∧
    ((s % B ^ 4) / B ^ 2) % B = k' ∧
    ((s % B ^ 4) / B) % B = j ∧
    (s % B ^ 4) % B = j' := by
  dsimp only [pack5]
  set B := n + 1
  have hB_eq : B = n + 1 := rfl
  have hB : 0 < B := Nat.succ_pos n
  have hB2 : 0 < B ^ 2 := by positivity
  have hB3 : 0 < B ^ 3 := by positivity
  have hB4 : 0 < B ^ 4 := by positivity
  have htail1 : j * B + j' < B ^ 2 := by
    calc j * B + j' ≤ n * B + n := by nlinarith
      _ < B * B := by nlinarith [hB_eq]
      _ = B ^ 2 := by ring
  have htail2 : k' * B ^ 2 + j * B + j' < B ^ 3 := by
    calc k' * B ^ 2 + j * B + j' ≤ n * B ^ 2 + n * B + n := by nlinarith
      _ < B * B ^ 2 := by nlinarith [hB_eq]
      _ = B ^ 3 := by ring
  have htail_lt : k * B ^ 3 + k' * B ^ 2 + j * B + j' < B ^ 4 := by
    calc k * B ^ 3 + k' * B ^ 2 + j * B + j' ≤ n * B ^ 3 + n * B ^ 2 + n * B + n := by nlinarith
      _ < B * B ^ 3 := by nlinarith [hB_eq]
      _ = B ^ 4 := by ring
  have hs_eq : bad.toNat * B ^ 4 + k * B ^ 3 + k' * B ^ 2 + j * B + j' =
      (k * B ^ 3 + k' * B ^ 2 + j * B + j') + B ^ 4 * bad.toNat := by ring
  have hs_div : (bad.toNat * B ^ 4 + k * B ^ 3 + k' * B ^ 2 + j * B + j') / B ^ 4 =
      bad.toNat := by
    rw [hs_eq, Nat.add_mul_div_left _ _ hB4, Nat.div_eq_of_lt htail_lt, Nat.zero_add]
  have hrem : (bad.toNat * B ^ 4 + k * B ^ 3 + k' * B ^ 2 + j * B + j') % B ^ 4 =
      k * B ^ 3 + k' * B ^ 2 + j * B + j' := by
    rw [hs_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htail_lt]
  refine ⟨hs_div, ?_, ?_, ?_, ?_⟩
  · rw [hrem, show k * B ^ 3 + k' * B ^ 2 + j * B + j' =
        (k' * B ^ 2 + j * B + j') + B ^ 3 * k by ring,
      Nat.add_mul_div_left _ _ hB3, Nat.div_eq_of_lt htail2, Nat.zero_add]
  · rw [hrem, show k * B ^ 3 + k' * B ^ 2 + j * B + j' =
        (j * B + j') + B ^ 2 * (k * B + k') by ring,
      Nat.add_mul_div_left _ _ hB2, Nat.div_eq_of_lt htail1, Nat.zero_add,
      show k * B + k' = k' + B * k by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [hrem, show k * B ^ 3 + k' * B ^ 2 + j * B + j' =
        j' + B * (k * B ^ 2 + k' * B + j) by ring,
      Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (by omega), Nat.zero_add,
      show k * B ^ 2 + k' * B + j = j + B * (k * B + k') by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [hrem, show k * B ^ 3 + k' * B ^ 2 + j * B + j' =
        j' + B * (k * B ^ 2 + k' * B + j) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-! #### Execution of Phase 1 and Phase 2 vs `ilangoPartialBP` Nodes -/

private def phase2RunFrom {n : ℕ} (w : BitString (6 * n)) : ℕ → ℕ → ℕ → ℕ
  | _, s, 0 => s
  | t, s, d + 1 =>
    let b := if ht : t < 6 * n then w ⟨t, ht⟩ else false
    phase2RunFrom w (t + 1) (phase2Step n t s b) d

private def phase1RunFrom {n : ℕ} (w : BitString (6 * n)) : ℕ → ℕ → ℕ → ℕ
  | _, s, 0 => s
  | t, s, d + 1 =>
    let b := if ht : t < 6 * n then w ⟨phase1Var n t, phase1Var_lt ht⟩ else false
    phase1RunFrom w (t + 1) (phase1Step n t s b) d

private theorem eval_phase2Node (G : BipartitePermutationGraph) (hn : 1 ≤ G.1)
    (w : BitString (6 * G.1)) :
    ∀ (r s : ℕ), r < 6 * G.1 → s < phase2Width G.1 →
      ∀ (hk : 3 + r * phase2Width G.1 + s < ilangoBPSize G.1),
      (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).eval w
          ⟨3 + r * phase2Width G.1 + s, hk⟩ =
        if phase2Accept G (phase2RunFrom w (6 * G.1 - 1 - r) s (r + 1)) then some true else none
  | 0, s, hr, hs, hk => by
    set k := 3 + 0 * phase2Width G.1 + s
    rw [PartialBP.Nodes.eval_ofFn_branch w _ _ hk (ilangoBPStepFn_of_not_lt G hn hk (by omega))]
    have hdiv : s / phase2Width G.1 = 0 := Nat.div_eq_of_lt hs
    have hmod : s % phase2Width G.1 = s := Nat.mod_eq_of_lt hs
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, 6 * G.1 - 1,
          (if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s false) then 2 else 0),
          (if phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s true) then 2 else 0)) := by
      have hlt : k < 3 + 6 * G.1 * phase2Width G.1 := by
        have hmul : 1 * phase2Width G.1 ≤ 6 * G.1 * phase2Width G.1 := Nat.mul_le_mul_right _ hr
        dsimp only [k]; omega
      have hpos : k - 3 = s := by dsimp only [k]; omega
      simpa only [hpos, hdiv, hmod, beq_self_eq_true, ↓reduceIte, Nat.sub_zero] using
        ilangoBPNodeStep_phase2 G (by omega) hlt
    have hsink0 : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).eval w ⟨0, by omega⟩ = none :=
      PartialBP.Nodes.eval_ofFn_sink w _ 0 (by omega) (by simp [ilangoBPStepFn])
    have hsink2 : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).eval w ⟨2, by omega⟩ = some true :=
      PartialBP.Nodes.eval_ofFn_sink w _ 2 (by omega) (by simp [ilangoBPStepFn])
    dsimp only [phase2RunFrom]
    have hlt0 : 6 * G.1 - 1 < 6 * G.1 := by omega
    simp only [Nat.sub_zero, hlt0, ↓reduceDIte]
    cases hwb : w ⟨6 * G.1 - 1, by omega⟩
    · simp only [hk_eq, hwb, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s false) = true <;>
        simp [hp, Fin.castLE, hsink2, hsink0]
    · simp only [hk_eq, hwb, ↓reduceIte]
      by_cases hp : phase2Accept G (phase2Step G.1 (6 * G.1 - 1) s true) = true <;>
        simp [hp, Fin.castLE, hsink2, hsink0]
  | r + 1, s, hr, hs, hk => by
    set W₂ := phase2Width G.1
    set k := 3 + (r + 1) * W₂ + s
    rw [PartialBP.Nodes.eval_ofFn_branch w _ _ hk (ilangoBPStepFn_of_not_lt G hn hk (by omega))]
    have hpos_eq : k - 3 = s + W₂ * (r + 1) := by
      dsimp [k]; rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
    have hdiv : (k - 3) / W₂ = r + 1 := by
      rw [hpos_eq, Nat.add_mul_div_left _ _ (phase2Width_pos G.1), Nat.div_eq_of_lt hs,
        Nat.zero_add]
    have hmod : (k - 3) % W₂ = s := by
      rw [hpos_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have hlt : k < 3 + 6 * G.1 * W₂ := by
      dsimp [k, W₂]
      have hmul : (r + 1 + 1) * phase2Width G.1 ≤ 6 * G.1 * phase2Width G.1 :=
        Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul] at hmul; omega
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, 6 * G.1 - 1 - (r + 1),
          3 + r * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r + 1)) s false,
          3 + r * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r + 1)) s true) := by
      simpa only [W₂, hdiv, hmod, Nat.succ_sub_one, beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte] using ilangoBPNodeStep_phase2 G (by dsimp [k]; omega) hlt
    have ht_lt : 6 * G.1 - 1 - (r + 1) < 6 * G.1 := by omega
    have hkF : 3 + r * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r + 1)) s false < ilangoBPSize G.1 := by
      have := phase2Step_lt ht_lt hs false
      dsimp only [ilangoBPSize, W₂] at hk ⊢; nlinarith
    have hkT : 3 + r * W₂ + phase2Step G.1 (6 * G.1 - 1 - (r + 1)) s true < ilangoBPSize G.1 := by
      have := phase2Step_lt ht_lt hs true
      dsimp only [ilangoBPSize, W₂] at hk ⊢; nlinarith
    have ihF := eval_phase2Node G hn w r (phase2Step G.1 (6 * G.1 - 1 - (r + 1)) s false)
      (by omega) (phase2Step_lt ht_lt hs false) hkF
    have ihT := eval_phase2Node G hn w r (phase2Step G.1 (6 * G.1 - 1 - (r + 1)) s true)
      (by omega) (phase2Step_lt ht_lt hs true) hkT
    have hsub_eq : 6 * G.1 - 1 - (r + 1) + 1 = 6 * G.1 - 1 - r := by omega
    conv_rhs => rw [phase2RunFrom]
    simp only [ht_lt, ↓reduceDIte, hsub_eq]
    cases hwb : w ⟨6 * G.1 - 1 - (r + 1), ht_lt⟩
    · simp only [hk_eq, hwb, Fin.castLE, Bool.false_eq_true, ↓reduceIte]; exact ihF
    · simp only [hk_eq, hwb, Fin.castLE, ↓reduceIte]; exact ihT

private theorem eval_phase1Node (G : BipartitePermutationGraph) (hn : 1 ≤ G.1)
    (w : BitString (6 * G.1)) :
    ∀ (r s : ℕ), r < 6 * G.1 → s < 8192 →
      ∀ (hk : 3 + 6 * G.1 * phase2Width G.1 + r * 8192 + s < ilangoBPSize G.1),
      (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).eval w
          ⟨3 + 6 * G.1 * phase2Width G.1 + r * 8192 + s, hk⟩ =
        match phase1Final (phase1RunFrom w (6 * G.1 - 1 - r) s (r + 1)) with
        | some out => some out
        | none =>
          if phase2Accept G (phase2RunFrom w 0 (phase2Init G.1) (6 * G.1)) then some true else none
  | 0, s, hr, hs, hk => by
    set base₁ := 3 + 6 * G.1 * phase2Width G.1
    set k := base₁ + 0 * 8192 + s
    rw [PartialBP.Nodes.eval_ofFn_branch w _ _ hk (ilangoBPStepFn_of_not_lt G hn hk (by omega))]
    have hdiv : (k - base₁) / 8192 = 0 := by dsimp [k]; simp [Nat.div_eq_of_lt hs]
    have hmod : (k - base₁) % 8192 = s := by dsimp [k]; simp [Nat.mod_eq_of_lt hs]
    set p2s := 3 + (6 * G.1 - 1) * phase2Width G.1 + phase2Init G.1
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, phase1Var G.1 (6 * G.1 - 1),
          (match phase1Final (phase1Step G.1 (6 * G.1 - 1) s false) with
            | some false => 1 | some true => 2 | none => p2s),
          (match phase1Final (phase1Step G.1 (6 * G.1 - 1) s true) with
            | some false => 1 | some true => 2 | none => p2s)) := by
      simpa only [base₁, hdiv, hmod, Nat.sub_zero, beq_self_eq_true, ↓reduceIte] using
        ilangoBPNodeStep_phase1 G (by omega : 3 + 6 * G.1 * phase2Width G.1 ≤ k)
    have ht_lt : 6 * G.1 - 1 - 0 < 6 * G.1 := by omega
    have hsink1 : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).eval w ⟨1, by omega⟩ = some false :=
      PartialBP.Nodes.eval_ofFn_sink w _ 1 (by omega) (by simp [ilangoBPStepFn])
    have hsink2 : (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).eval w ⟨2, by omega⟩ = some true :=
      PartialBP.Nodes.eval_ofFn_sink w _ 2 (by omega) (by simp [ilangoBPStepFn])
    have hp2k : p2s < ilangoBPSize G.1 := by
      dsimp only [p2s, ilangoBPSize]
      have := phase2Init_lt G.1
      have hmul : (6 * G.1 - 1 + 1) * phase2Width G.1 ≤ 6 * G.1 * phase2Width G.1 := by
        rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.succ_mul] at hmul; omega
    have hp2_eval := eval_phase2Node G hn w (6 * G.1 - 1) (phase2Init G.1) (by omega)
      (phase2Init_lt G.1) hp2k
    rw [Nat.sub_self, Nat.sub_add_cancel (by omega)] at hp2_eval
    have hout : ∀ (x : Option Bool),
        let m := match x with | some false => 1 | some true => 2 | none => p2s
        ∀ (hx : m < ilangoBPSize G.1),
        (PartialBP.Nodes.ofFn (ilangoBPStepFn G hn)).eval w ⟨m, hx⟩ =
        match x with
        | some out => some out
        | none =>
          if phase2Accept G (phase2RunFrom w 0 (phase2Init G.1) (6 * G.1)) then some true
          else none := by
      intro x m hx
      cases x with
      | none => exact hp2_eval
      | some out => cases out <;> simp [m, hsink1, hsink2]
    dsimp only [phase1RunFrom]
    simp only [ht_lt, ↓reduceDIte]
    cases hwb : w ⟨phase1Var G.1 (6 * G.1 - 1), phase1Var_lt (by omega)⟩ <;>
    · simp only [hk_eq, hwb, Nat.sub_zero, Bool.false_eq_true, ↓reduceIte, Fin.castLE]
      exact hout _ _
  | r + 1, s, hr, hs, hk => by
    set base₁ := 3 + 6 * G.1 * phase2Width G.1
    set k := base₁ + (r + 1) * 8192 + s
    rw [PartialBP.Nodes.eval_ofFn_branch w _ _ hk (ilangoBPStepFn_of_not_lt G hn hk (by omega))]
    have hpos_eq : k - base₁ = s + 8192 * (r + 1) := by
      dsimp [k]; rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
    have hdiv : (k - base₁) / 8192 = r + 1 := by
      rw [hpos_eq, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hs, Nat.zero_add]
    have hmod : (k - base₁) % 8192 = s := by
      rw [hpos_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    have hk_eq : ilangoBPNodeStep G k =
        (false, none, phase1Var G.1 (6 * G.1 - 1 - (r + 1)),
          base₁ + r * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r + 1)) s false,
          base₁ + r * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r + 1)) s true) := by
      simpa only [base₁, hdiv, hmod, Nat.succ_sub_one, beq_iff_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte] using
        ilangoBPNodeStep_phase1 G (by omega : 3 + 6 * G.1 * phase2Width G.1 ≤ k)
    have ht_lt : 6 * G.1 - 1 - (r + 1) < 6 * G.1 := by omega
    have hsz : ilangoBPSize G.1 = base₁ + 6 * G.1 * 8192 := rfl
    have hkr_lt : base₁ + (r + 1) * 8192 + s < base₁ + 6 * G.1 * 8192 := by
      simpa only [← hsz] using hk
    have hkF : base₁ + r * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r + 1)) s false <
        ilangoBPSize G.1 := by
      have hsF := phase1Step_lt G.1 (6 * G.1 - 1 - (r + 1)) s false
      rw [hsz]; nlinarith
    have hkT : base₁ + r * 8192 + phase1Step G.1 (6 * G.1 - 1 - (r + 1)) s true <
        ilangoBPSize G.1 := by
      have hsT := phase1Step_lt G.1 (6 * G.1 - 1 - (r + 1)) s true
      rw [hsz]; nlinarith
    have ihF := eval_phase1Node G hn w r (phase1Step G.1 (6 * G.1 - 1 - (r + 1)) s false)
      (by omega) (phase1Step_lt ..) hkF
    have ihT := eval_phase1Node G hn w r (phase1Step G.1 (6 * G.1 - 1 - (r + 1)) s true)
      (by omega) (phase1Step_lt ..) hkT
    have hsub_eq : 6 * G.1 - 1 - (r + 1) + 1 = 6 * G.1 - 1 - r := by omega
    conv_rhs => rw [phase1RunFrom]
    simp only [ht_lt, ↓reduceDIte, hsub_eq]
    cases hwb : w ⟨phase1Var G.1 (6 * G.1 - 1 - (r + 1)), phase1Var_lt ht_lt⟩
    · simp only [hk_eq, hwb, Fin.castLE, Bool.false_eq_true, ↓reduceIte]; exact ihF
    · simp only [hk_eq, hwb, Fin.castLE, ↓reduceIte]; exact ihT

/-! #### Invariants of `phase1RunFrom` and `phase2RunFrom` -/

private theorem phase1RunFrom_add {n : ℕ} (w : BitString (6 * n)) (t s a b : ℕ) :
    phase1RunFrom w t s (a + b) = phase1RunFrom w (t + a) (phase1RunFrom w t s a) b := by
  induction a generalizing t s with
  | zero => simp [phase1RunFrom]
  | succ a ih =>
    rw [Nat.succ_add, phase1RunFrom, phase1RunFrom, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem phase2RunFrom_add {n : ℕ} (w : BitString (6 * n)) (t s a b : ℕ) :
    phase2RunFrom w t s (a + b) = phase2RunFrom w (t + a) (phase2RunFrom w t s a) b := by
  induction a generalizing t s with
  | zero => simp [phase2RunFrom]
  | succ a ih =>
    rw [Nat.succ_add, phase2RunFrom, phase2RunFrom, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem phase2RunFrom_succ {n : ℕ} (w : BitString (6 * n)) {t : ℕ}
    (ht : t < 6 * n) (s : ℕ) :
    phase2RunFrom w t s 1 = phase2Step n t s (w ⟨t, ht⟩) := by
  simp [phase2RunFrom, ht]

private theorem phase1RunFrom_step3 {n : ℕ} (w : BitString (6 * n)) {m : ℕ} (hm : m < 2 * n)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool) :
    let s := pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    let wx := w ⟨m, by omega⟩
    let wy := w ⟨2 * n + m, by omega⟩
    let wz := w ⟨4 * n + m, by omega⟩
    let inLeft := decide (m < n)
    phase1RunFrom w (3 * m) s 3 = pack13
      (b0 && !wx) (b1 && wx) (b2 || (inLeft && wx)) (b3 || (!inLeft && wx))
      (b4 && !wy) ((b5 || wx) || wy) (b6 || (wy && wz))
      (b7 && !wz) (b8 && wz) (b9 || wz) (b10 && (wz == inLeft)) (b11 && (wz == !inLeft)) wy := by
  have ht0 : 3 * m < 6 * n := by omega
  have ht1 : 3 * m + 1 < 6 * n := by omega
  have ht2 : 3 * m + 2 < 6 * n := by omega
  have hv0 : (⟨phase1Var n (3 * m), phase1Var_lt ht0⟩ : Fin (6 * n)) = ⟨m, by omega⟩ :=
    Fin.ext (by simp [phase1Var, Nat.mul_mod_right])
  have hv1 : (⟨phase1Var n (3 * m + 1), phase1Var_lt ht1⟩ : Fin (6 * n)) =
      ⟨2 * n + m, by omega⟩ := Fin.ext (by
    simp [phase1Var, show (3 * m + 1) / 3 = m by omega, show (3 * m + 1) % 3 = 1 by omega])
  have hv2 : (⟨phase1Var n (3 * m + 2), phase1Var_lt ht2⟩ : Fin (6 * n)) =
      ⟨4 * n + m, by omega⟩ := Fin.ext (by
    simp [phase1Var, show (3 * m + 2) / 3 = m by omega, show (3 * m + 2) % 3 = 2 by omega])
  set wx := w ⟨m, by omega⟩; set wy := w ⟨2 * n + m, by omega⟩
  set il := decide (m < n)
  dsimp only [phase1RunFrom]
  simp only [ht0, ht1, ht2, ↓reduceDIte, hv0, hv1, hv2]
  have hbg0 := bitGet_pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
  have hs0 : phase1Step n (3 * m) (pack13 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12) wx =
      pack13 (b0 && !wx) (b1 && wx) (b2 || (il && wx)) (b3 || (!il && wx))
        b4 (b5 || wx) b6 b7 b8 b9 b10 b11 b12 := by
    simp only [phase1Step, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 3),
      beq_self_eq_true, ↓reduceIte, hbg0]; rfl
  have hbg1 := bitGet_pack13 (b0 && !wx) (b1 && wx) (b2 || (il && wx)) (b3 || (!il && wx))
    b4 (b5 || wx) b6 b7 b8 b9 b10 b11 b12
  have hs1 : phase1Step n (3 * m + 1) (pack13 (b0 && !wx) (b1 && wx) (b2 || (il && wx))
      (b3 || (!il && wx)) b4 (b5 || wx) b6 b7 b8 b9 b10 b11 b12) wy =
      pack13 (b0 && !wx) (b1 && wx) (b2 || (il && wx)) (b3 || (!il && wx))
        (b4 && !wy) ((b5 || wx) || wy) b6 b7 b8 b9 b10 b11 wy := by
    simp only [phase1Step, show (3 * m + 1) % 3 = 1 by omega, show ((1 : ℕ) == 0) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hbg1]
  have hbg2 := bitGet_pack13 (b0 && !wx) (b1 && wx) (b2 || (il && wx)) (b3 || (!il && wx))
    (b4 && !wy) ((b5 || wx) || wy) b6 b7 b8 b9 b10 b11 wy
  rw [hs0, hs1]
  simp only [phase1Step, show (3 * m + 2) % 3 = 2 by omega, show (3 * m + 2) / 3 = m by omega,
    show ((2 : ℕ) == 0) = false from rfl, show ((2 : ℕ) == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, hbg2]; rfl

private theorem bool_eq_of_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem forall_fin_lt_succ {k m : ℕ} (hm : m < k) (P : Fin k → Prop) :
    ((∀ j : Fin k, j.1 < m → P j) ∧ P ⟨m, hm⟩) ↔ ∀ j : Fin k, j.1 < m + 1 → P j :=
  ⟨fun ⟨h1, h2⟩ j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact h1 j h
    · have heq : j = ⟨m, hm⟩ := Fin.ext h
      subst heq; exact h2,
   fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h ⟨m, hm⟩ (Nat.lt_succ_self m)⟩⟩

private theorem exists_fin_lt_succ {k m : ℕ} (hm : m < k) (P : Fin k → Prop) :
    ((∃ j : Fin k, j.1 < m ∧ P j) ∨ P ⟨m, hm⟩) ↔ ∃ j : Fin k, j.1 < m + 1 ∧ P j :=
  ⟨by rintro (⟨j, hj, hP⟩ | hP)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hP⟩
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hP⟩,
   by rintro ⟨j, hj, hP⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact .inl ⟨j, h, hP⟩
      · have heq : j = ⟨m, hm⟩ := Fin.ext h
        subst heq; exact .inr hP⟩

private theorem phase1Run_invariant {n : ℕ} (w : BitString (6 * n)) :
    ∀ m ≤ 2 * n, ∃ b12 : Bool,
      phase1RunFrom w 0 phase1Init (3 * m) = pack13
        (decide (∀ j : Fin (2 * n), j.1 < m → unpackX w j = false))
        (decide (∀ j : Fin (2 * n), j.1 < m → unpackX w j = true))
        (decide (∃ j : Fin (2 * n), j.1 < m ∧ j.1 < n ∧ unpackX w j = true))
        (decide (∃ j : Fin (2 * n), j.1 < m ∧ n ≤ j.1 ∧ unpackX w j = true))
        (decide (∀ j : Fin (2 * n), j.1 < m → unpackY w j = false))
        (decide (∃ j : Fin (2 * n), j.1 < m ∧ (unpackX w j = true ∨ unpackY w j = true)))
        (decide (∃ j : Fin (2 * n), j.1 < m ∧ unpackY w j = true ∧ unpackZ w j = true))
        (decide (∀ j : Fin (2 * n), j.1 < m → unpackZ w j = false))
        (decide (∀ j : Fin (2 * n), j.1 < m → unpackZ w j = true))
        (decide (∃ j : Fin (2 * n), j.1 < m ∧ unpackZ w j = true))
        (decide (∀ j : Fin (2 * n), j.1 < m → unpackZ w j = decide (j.1 < n)))
        (decide (∀ j : Fin (2 * n), j.1 < m → unpackZ w j = decide (n ≤ j.1)))
        b12
  | 0, _ => ⟨false, by simp [phase1RunFrom, phase1Init]⟩
  | m + 1, hm => by
    obtain ⟨b12, ih⟩ := phase1Run_invariant w m (by omega)
    rw [Nat.mul_succ, phase1RunFrom_add, Nat.zero_add, ih, phase1RunFrom_step3 w (by omega)]
    refine ⟨w ⟨2 * n + m, by omega⟩, ?_⟩
    have hx : w ⟨m, by omega⟩ = unpackX w ⟨m, by omega⟩ := rfl
    have hy : w ⟨2 * n + m, by omega⟩ = unpackY w ⟨m, by omega⟩ := rfl
    have hz : w ⟨4 * n + m, by omega⟩ = unpackZ w ⟨m, by omega⟩ := rfl
    rw [hx, hy, hz, show (!decide (m < n)) = decide (n ≤ m) by
      by_cases hmn : m < n <;> simp [hmn, Nat.not_le_of_gt, Nat.le_of_not_gt]]
    congr 1 <;> apply bool_eq_of_iff <;>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
        decide_eq_true_eq, or_assoc]
    all_goals first | exact forall_fin_lt_succ hm _ | exact exists_fin_lt_succ hm _

private theorem phase1Final_correct {G : BipartitePermutationGraph} (w : BitString (6 * G.1)) :
    phase1Final (phase1RunFrom w 0 phase1Init (6 * G.1)) =
      let n := G.1
      let x := unpackX w
      let y := unpackY w
      let z := unpackZ w
      if x = zeros2n then some (decide (∃ i : Fin (2 * n), y i = true ∧ z i = true))
      else if x = ones2n then some (decide (∃ i : Fin (2 * n), z i = true))
      else if z = ones2n then some (decide (∃ i : Fin (2 * n), x i = true ∨ y i = true))
      else if z = zeros2n then some false
      else if z = leftHalfOnes ∧ y = zeros2n then
        some (decide (∃ i : Fin (2 * n), i.1 < n ∧ x i = true))
      else if z = rightHalfOnes ∧ y = zeros2n then
        some (decide (∃ i : Fin (2 * n), n ≤ i.1 ∧ x i = true))
      else none := by
  obtain ⟨b12, hrun⟩ := phase1Run_invariant w (2 * G.1) le_rfl
  rw [show 3 * (2 * G.1) = 6 * G.1 by ring] at hrun
  have hbg := bitGet_pack13
    (decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackX w j = false))
    (decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackX w j = true))
    (decide (∃ j : Fin (2 * G.1), j.1 < 2 * G.1 ∧ j.1 < G.1 ∧ unpackX w j = true))
    (decide (∃ j : Fin (2 * G.1), j.1 < 2 * G.1 ∧ G.1 ≤ j.1 ∧ unpackX w j = true))
    (decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackY w j = false))
    (decide (∃ j : Fin (2 * G.1), j.1 < 2 * G.1 ∧ (unpackX w j = true ∨ unpackY w j = true)))
    (decide (∃ j : Fin (2 * G.1), j.1 < 2 * G.1 ∧ unpackY w j = true ∧ unpackZ w j = true))
    (decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackZ w j = false))
    (decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackZ w j = true))
    (decide (∃ j : Fin (2 * G.1), j.1 < 2 * G.1 ∧ unpackZ w j = true))
    (decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackZ w j = decide (j.1 < G.1)))
    (decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackZ w j = decide (G.1 ≤ j.1)))
    b12
  rw [hrun]
  dsimp only [phase1Final]
  simp only [hbg]
  have hZ (f : BitString (2 * G.1)) :
      decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → f j = false) = decide (f = zeros2n) := by
    simp [funext_iff, zeros2n, Fin.is_lt]
  have hO (f : BitString (2 * G.1)) :
      decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → f j = true) = decide (f = ones2n) := by
    simp [funext_iff, ones2n, Fin.is_lt]
  have hEx {p : Fin (2 * G.1) → Prop} [DecidablePred p] :
      decide (∃ j : Fin (2 * G.1), j.1 < 2 * G.1 ∧ p j) = decide (∃ j, p j) := by
    simp [Fin.is_lt]
  have e10 : decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackZ w j = decide (j.1 < G.1)) =
      decide (unpackZ w = leftHalfOnes) := by simp [funext_iff, leftHalfOnes, Fin.is_lt]
  have e11 : decide (∀ j : Fin (2 * G.1), j.1 < 2 * G.1 → unpackZ w j = decide (G.1 ≤ j.1)) =
      decide (unpackZ w = rightHalfOnes) := by simp [funext_iff, rightHalfOnes, Fin.is_lt]
  simp only [hZ, hO, hEx, e10, e11, Bool.and_eq_true, decide_eq_true_eq]

/-! #### Phase 2 Invariant (`Clause (7)`) -/

private theorem phase2Step_pack5 {n t : ℕ} (_ht : t < 6 * n) {bad : Bool} {k k' j j' : ℕ}
    (hk : k ≤ n) (hk' : k' ≤ n) (hj : j ≤ n) (hj' : j' ≤ n) (b : Bool) :
    phase2Step n t (pack5 n bad k k' j j') b =
      if bad then pack5 n bad k k' j j'
      else if t < n then
        if b then pack5 n false k k' j j'
        else if k = n then pack5 n false t k' j j' else pack5 n true k k' j j'
      else if t < 2 * n then
        if b then pack5 n false k k' j j'
        else if k' = n then pack5 n false k (t - n) j j' else pack5 n true k k' j j'
      else if t < 4 * n then
        if b then pack5 n true k k' j j' else pack5 n false k k' j j'
      else if t < 5 * n then
        if b then (if j = n then pack5 n false k k' (t - 4 * n) j' else pack5 n true k k' j j')
        else pack5 n false k k' j j'
      else
        if b then (if j' = n then pack5 n false k k' j (t - 5 * n) else pack5 n true k k' j j')
        else pack5 n false k k' j j' := by
  have hu := unpack5_pack5 n bad hk hk' hj hj'
  dsimp only [phase2Step]
  simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2, beq_iff_eq]
  cases bad <;> simp

private theorem phase2Step_inv {n t : ℕ} (ht : t < 6 * n) {bad : Bool} {k k' j j' : ℕ}
    (hk : k ≤ n) (hk' : k' ≤ n) (hj : j ≤ n) (hj' : j' ≤ n) (b : Bool) :
    ∃ bad₁ k₁ k'₁ j₁ j'₁,
      k₁ ≤ n ∧ k'₁ ≤ n ∧ j₁ ≤ n ∧ j'₁ ≤ n ∧
      phase2Step n t (pack5 n bad k k' j j') b = pack5 n bad₁ k₁ k'₁ j₁ j'₁ ∧
      (bad = true → bad₁ = true) ∧
      (n ≤ t → k₁ = k) ∧
      (2 * n ≤ t → k'₁ = k') ∧
      (5 * n ≤ t → j₁ = j) := by
  rw [phase2Step_pack5 ht hk hk' hj hj']
  split_ifs <;> refine ⟨_, _, _, _, _, by omega, by omega, by omega, by omega, rfl,
    fun h => by simp_all, fun h => by omega, fun h => by omega, fun h => by omega⟩

private theorem phase2RunFrom_inv {n : ℕ} (w : BitString (6 * n)) :
    ∀ d t {bad : Bool} {k k' j j' : ℕ},
      k ≤ n → k' ≤ n → j ≤ n → j' ≤ n → t + d ≤ 6 * n →
      ∃ bad₂ k₂ k'₂ j₂ j'₂,
        k₂ ≤ n ∧ k'₂ ≤ n ∧ j₂ ≤ n ∧ j'₂ ≤ n ∧
        phase2RunFrom w t (pack5 n bad k k' j j') d = pack5 n bad₂ k₂ k'₂ j₂ j'₂ ∧
        (bad = true → bad₂ = true) ∧
        (n ≤ t → k₂ = k) ∧
        (2 * n ≤ t → k'₂ = k') ∧
        (5 * n ≤ t → j₂ = j)
  | 0, t, bad, k, k', j, j', hk, hk', hj, hj', _ =>
    ⟨bad, k, k', j, j', hk, hk', hj, hj', rfl,
      fun h => h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | d + 1, t, bad, k, k', j, j', hk, hk', hj, hj', htd => by
    have ht : t < 6 * n := by omega
    simp only [phase2RunFrom, ht, ↓reduceDIte]
    obtain ⟨b1, k1, k'1, j1, j'1, hk1, hk'1, hj1, hj'1, hst, hb1, h1k, h1k', h1j⟩ :=
      phase2Step_inv ht hk hk' hj hj' (w ⟨t, ht⟩)
    rw [hst]
    obtain ⟨b2, k2, k'2, j2, j'2, hk2, hk'2, hj2, hj'2, hrun, hb2, h2k, h2k', h2j⟩ :=
      phase2RunFrom_inv w d (t + 1) hk1 hk'1 hj1 hj'1 (by omega)
    exact ⟨b2, k2, k'2, j2, j'2, hk2, hk'2, hj2, hj'2, hrun,
      fun hb => hb2 (hb1 hb),
      fun hnt => (h2k (by omega)).trans (h1k hnt),
      fun hnt => (h2k' (by omega)).trans (h1k' hnt),
      fun hnt => (h2j (by omega)).trans (h1j hnt)⟩

private theorem phase2_seg1 {n : ℕ} (w : BitString (6 * n)) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (∃ k < t, phase2RunFrom w 0 (phase2Init n) t = pack5 n false k n n n ∧
        ∀ (i : ℕ) (hi : i < t), w ⟨i, by omega⟩ = decide (i ≠ k)) ∨
      (∃ (bad : Bool) (k : ℕ), k ≤ n ∧ (bad = true ∨ k = n) ∧
        phase2RunFrom w 0 (phase2Init n) t = pack5 n bad k n n n ∧
        (bad = false → ∀ (i : ℕ) (hi : i < t), w ⟨i, by omega⟩ = true))
  | 0, _ => .inr ⟨false, n, le_rfl, .inr rfl, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    have ht0 : t < 6 * n := by omega
    rw [phase2RunFrom_add, Nat.zero_add, phase2RunFrom_succ w ht0]
    rcases phase2_seg1 w t (by omega) with
      ⟨k, hkt, hrun, hall⟩ | ⟨bad, k, hk, hbk, hrun, htrue⟩
    · rw [hrun, phase2Step_pack5 ht0 (by omega) le_rfl le_rfl le_rfl]
      simp only [show t < n by omega, Bool.false_eq_true, ↓reduceIte]
      cases hwt : w ⟨t, ht0⟩
      · right
        refine ⟨true, k, by omega, .inl rfl, ?_, fun h => by cases h⟩
        simp [show k ≠ n by omega]
      · left
        refine ⟨k, Nat.lt_succ_of_lt hkt, rfl, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
        · exact hall i hilt
        · subst hit; simp [hwt, show i ≠ k by omega]
    · rw [hrun, phase2Step_pack5 ht0 hk le_rfl le_rfl le_rfl]
      cases bad with
      | true =>
        exact .inr ⟨true, k, hk, .inl rfl, by simp, fun h => by cases h⟩
      | false =>
        have hkn : k = n := hbk.resolve_left (by decide)
        rw [hkn]
        simp only [show t < n by omega, Bool.false_eq_true, ↓reduceIte]
        cases hwt : w ⟨t, ht0⟩
        · left
          refine ⟨t, Nat.lt_succ_self t, rfl, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · simp [htrue rfl i hilt, show i ≠ t by omega]
          · subst hit; simp [hwt]
        · right
          refine ⟨false, n, le_rfl, .inr rfl, rfl, fun _ i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · exact htrue rfl i hilt
          · subst hit; exact hwt

private theorem phase2_seg2 {n : ℕ} (w : BitString (6 * n)) {k : ℕ} (hk : k < n) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (∃ k' < t, phase2RunFrom w n (pack5 n false k n n n) t = pack5 n false k k' n n ∧
        ∀ (i : ℕ) (hi : i < t), w ⟨n + i, by omega⟩ = decide (i ≠ k')) ∨
      (∃ (bad : Bool) (k' : ℕ), k' ≤ n ∧ (bad = true ∨ k' = n) ∧
        phase2RunFrom w n (pack5 n false k n n n) t = pack5 n bad k k' n n ∧
        (bad = false → ∀ (i : ℕ) (hi : i < t), w ⟨n + i, by omega⟩ = true))
  | 0, _ => .inr ⟨false, n, le_rfl, .inr rfl, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    have ht0 : n + t < 6 * n := by omega
    rw [phase2RunFrom_add, phase2RunFrom_succ w ht0]
    rcases phase2_seg2 w hk t (by omega) with
      ⟨k', hkt, hrun, hall⟩ | ⟨bad, k', hk', hbk', hrun, htrue⟩
    · rw [hrun, phase2Step_pack5 ht0 hk.le (by omega) le_rfl le_rfl]
      simp only [show ¬ (n + t < n) by omega, show n + t < 2 * n by omega,
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
      cases hwt : w ⟨n + t, ht0⟩
      · right
        refine ⟨true, k', by omega, .inl rfl, ?_, fun h => by cases h⟩
        simp [show k' ≠ n by omega]
      · left
        refine ⟨k', Nat.lt_succ_of_lt hkt, rfl, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
        · exact hall i hilt
        · subst hit; simp [hwt, show i ≠ k' by omega]
    · rw [hrun, phase2Step_pack5 ht0 hk.le hk' le_rfl le_rfl]
      cases bad with
      | true =>
        exact .inr ⟨true, k', hk', .inl rfl, by simp, fun h => by cases h⟩
      | false =>
        have hk'n : k' = n := hbk'.resolve_left (by decide)
        rw [hk'n]
        simp only [show ¬ (n + t < n) by omega, show n + t < 2 * n by omega,
          Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
        cases hwt : w ⟨n + t, ht0⟩
        · left
          refine ⟨t, Nat.lt_succ_self t, rfl, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · simp [htrue rfl i hilt, show i ≠ t by omega]
          · subst hit; simp [hwt]
        · right
          refine ⟨false, n, le_rfl, .inr rfl, rfl, fun _ i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · exact htrue rfl i hilt
          · subst hit; exact hwt

private theorem phase2_seg3 {n : ℕ} (w : BitString (6 * n)) {k k' : ℕ}
    (hk : k < n) (hk' : k' < n) :
    ∀ (t : ℕ) (ht : t ≤ 2 * n),
      (phase2RunFrom w (2 * n) (pack5 n false k k' n n) t = pack5 n false k k' n n ∧
        ∀ (i : ℕ) (hi : i < t), w ⟨2 * n + i, by omega⟩ = false) ∨
      phase2RunFrom w (2 * n) (pack5 n false k k' n n) t = pack5 n true k k' n n
  | 0, _ => .inl ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    have ht0 : 2 * n + t < 6 * n := by omega
    rw [phase2RunFrom_add, phase2RunFrom_succ w ht0]
    rcases phase2_seg3 w hk hk' t (by omega) with ⟨hrun, hall⟩ | hrun
    · rw [hrun, phase2Step_pack5 ht0 hk.le hk'.le le_rfl le_rfl]
      simp only [show ¬ (2 * n + t < n) by omega, show ¬ (2 * n + t < 2 * n) by omega,
        show 2 * n + t < 4 * n by omega, Bool.false_eq_true, ↓reduceIte]
      cases hwt : w ⟨2 * n + t, ht0⟩
      · left
        refine ⟨rfl, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
        · exact hall i hilt
        · subst hit; exact hwt
      · right; rfl
    · rw [hrun, phase2Step_pack5 ht0 hk.le hk'.le le_rfl le_rfl]
      exact .inr (by simp)

private theorem phase2_seg4 {n : ℕ} (w : BitString (6 * n)) {k k' : ℕ}
    (hk : k < n) (hk' : k' < n) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (∃ j < t, phase2RunFrom w (4 * n) (pack5 n false k k' n n) t = pack5 n false k k' j n ∧
        ∀ (i : ℕ) (hi : i < t), w ⟨4 * n + i, by omega⟩ = decide (i = j)) ∨
      (∃ (bad : Bool) (j : ℕ), j ≤ n ∧ (bad = true ∨ j = n) ∧
        phase2RunFrom w (4 * n) (pack5 n false k k' n n) t = pack5 n bad k k' j n ∧
        (bad = false → ∀ (i : ℕ) (hi : i < t), w ⟨4 * n + i, by omega⟩ = false))
  | 0, _ => .inr ⟨false, n, le_rfl, .inr rfl, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    have ht0 : 4 * n + t < 6 * n := by omega
    rw [phase2RunFrom_add, phase2RunFrom_succ w ht0]
    rcases phase2_seg4 w hk hk' t (by omega) with
      ⟨j, hjt, hrun, hall⟩ | ⟨bad, j, hj, hbj, hrun, hfalse⟩
    · rw [hrun, phase2Step_pack5 ht0 hk.le hk'.le (by omega) le_rfl]
      simp only [show ¬ (4 * n + t < n) by omega, show ¬ (4 * n + t < 2 * n) by omega,
        show ¬ (4 * n + t < 4 * n) by omega, show 4 * n + t < 5 * n by omega,
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
      cases hwt : w ⟨4 * n + t, ht0⟩
      · left
        refine ⟨j, Nat.lt_succ_of_lt hjt, rfl, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
        · exact hall i hilt
        · subst hit; simp [hwt, show i ≠ j by omega]
      · right
        refine ⟨true, j, by omega, .inl rfl, ?_, fun h => by cases h⟩
        simp [show j ≠ n by omega]
    · rw [hrun, phase2Step_pack5 ht0 hk.le hk'.le hj le_rfl]
      cases bad with
      | true =>
        exact .inr ⟨true, j, hj, .inl rfl, by simp, fun h => by cases h⟩
      | false =>
        have hjn : j = n := hbj.resolve_left (by decide)
        rw [hjn]
        simp only [show ¬ (4 * n + t < n) by omega, show ¬ (4 * n + t < 2 * n) by omega,
          show ¬ (4 * n + t < 4 * n) by omega, show 4 * n + t < 5 * n by omega,
          Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
        cases hwt : w ⟨4 * n + t, ht0⟩
        · right
          refine ⟨false, n, le_rfl, .inr rfl, rfl, fun _ i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · exact hfalse rfl i hilt
          · subst hit; exact hwt
        · left
          refine ⟨t, Nat.lt_succ_self t, rfl, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · simp [hfalse rfl i hilt, show i ≠ t by omega]
          · subst hit; simp [hwt]

private theorem phase2_seg5 {n : ℕ} (w : BitString (6 * n)) {k k' j : ℕ}
    (hk : k < n) (hk' : k' < n) (hj : j < n) :
    ∀ (t : ℕ) (ht : t ≤ n),
      (∃ j' < t, phase2RunFrom w (5 * n) (pack5 n false k k' j n) t = pack5 n false k k' j j' ∧
        ∀ (i : ℕ) (hi : i < t), w ⟨5 * n + i, by omega⟩ = decide (i = j')) ∨
      (∃ (bad : Bool) (j' : ℕ), j' ≤ n ∧ (bad = true ∨ j' = n) ∧
        phase2RunFrom w (5 * n) (pack5 n false k k' j n) t = pack5 n bad k k' j j' ∧
        (bad = false → ∀ (i : ℕ) (hi : i < t), w ⟨5 * n + i, by omega⟩ = false))
  | 0, _ => .inr ⟨false, n, le_rfl, .inr rfl, rfl, fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    have ht0 : 5 * n + t < 6 * n := by omega
    rw [phase2RunFrom_add, phase2RunFrom_succ w ht0]
    rcases phase2_seg5 w hk hk' hj t (by omega) with
      ⟨j', hjt, hrun, hall⟩ | ⟨bad, j', hj', hbj', hrun, hfalse⟩
    · rw [hrun, phase2Step_pack5 ht0 hk.le hk'.le hj.le (by omega)]
      simp only [show ¬ (5 * n + t < n) by omega, show ¬ (5 * n + t < 2 * n) by omega,
        show ¬ (5 * n + t < 4 * n) by omega, show ¬ (5 * n + t < 5 * n) by omega,
        Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
      cases hwt : w ⟨5 * n + t, ht0⟩
      · left
        refine ⟨j', Nat.lt_succ_of_lt hjt, rfl, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
        · exact hall i hilt
        · subst hit; simp [hwt, show i ≠ j' by omega]
      · right
        refine ⟨true, j', by omega, .inl rfl, ?_, fun h => by cases h⟩
        simp [show j' ≠ n by omega]
    · rw [hrun, phase2Step_pack5 ht0 hk.le hk'.le hj.le hj']
      cases bad with
      | true =>
        exact .inr ⟨true, j', hj', .inl rfl, by simp, fun h => by cases h⟩
      | false =>
        have hj'n : j' = n := hbj'.resolve_left (by decide)
        rw [hj'n]
        simp only [show ¬ (5 * n + t < n) by omega, show ¬ (5 * n + t < 2 * n) by omega,
          show ¬ (5 * n + t < 4 * n) by omega, show ¬ (5 * n + t < 5 * n) by omega,
          Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
        cases hwt : w ⟨5 * n + t, ht0⟩
        · right
          refine ⟨false, n, le_rfl, .inr rfl, rfl, fun _ i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · exact hfalse rfl i hilt
          · subst hit; exact hwt
        · left
          refine ⟨t, Nat.lt_succ_self t, rfl, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | hit
          · simp [hfalse rfl i hilt, show i ≠ t by omega]
          · subst hit; simp [hwt]

private theorem phase2RunFrom_split6 {n : ℕ} (w : BitString (6 * n)) :
    phase2RunFrom w 0 (phase2Init n) (6 * n) =
      phase2RunFrom w (5 * n)
        (phase2RunFrom w (4 * n)
          (phase2RunFrom w (2 * n)
            (phase2RunFrom w n
              (phase2RunFrom w 0 (phase2Init n) n) n) (2 * n)) n) n := by
  conv_lhs => rw [show 6 * n = (n + n + 2 * n + n) + n by ring]
  rw [phase2RunFrom_add, phase2RunFrom_add, phase2RunFrom_add, phase2RunFrom_add]
  simp only [Nat.zero_add, show n + n = 2 * n by ring, show 2 * n + 2 * n = 4 * n by ring,
    show 4 * n + n = 5 * n by ring]

private theorem phase2Accept_pack5 (G : BipartitePermutationGraph) {bad : Bool}
    {k k' j j' : ℕ} (hk : k ≤ G.1) (hk' : k' ≤ G.1) (hj : j ≤ G.1) (hj' : j' ≤ G.1) :
    phase2Accept G (pack5 G.1 bad k k' j j') =
      (!bad && decide (k < G.1) && decide (k' < G.1) && decide (j < G.1) && decide (j' < G.1) &&
        G.2.any (fun e => decide (e = ((j, k), (j', k'))))) := by
  have hu := unpack5_pack5 G.1 bad hk hk' hj hj'
  dsimp only [phase2Accept]
  simp only [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2]
  cases bad <;> rfl

private theorem phase2RunFrom_exact {n : ℕ} {w : BitString (6 * n)} {j j' k k' : Fin n}
    (hx : unpackX w = antiUnitPair k k') (hy : unpackY w = zeros2n)
    (hz : unpackZ w = unitPair j j') :
    phase2RunFrom w 0 (phase2Init n) (6 * n) = pack5 n false k.1 k'.1 j.1 j'.1 := by
  have hw_x1 : ∀ i (hi : i < n), w ⟨i, by omega⟩ = decide (i ≠ k.1) := fun i hi => by
    have h := congrFun hx ⟨i, by omega⟩
    simpa [unpackX, xVar, antiUnitPair, hi, show i ≠ n + k'.1 by omega] using h
  have hw_x2 : ∀ i (hi : i < n), w ⟨n + i, by omega⟩ = decide (i ≠ k'.1) := fun i hi => by
    have h := congrFun hx ⟨n + i, by omega⟩
    simpa [unpackX, xVar, antiUnitPair, show ¬ (n + i < n) by omega,
      show n + i - n = i by omega, show n + i ≠ k.1 by omega] using h
  have hw_y : ∀ i (hi : i < 2 * n), w ⟨2 * n + i, by omega⟩ = false := fun i hi => by
    simpa [unpackY, yVar, zeros2n] using congrFun hy ⟨i, hi⟩
  have hw_z1 : ∀ i (hi : i < n), w ⟨4 * n + i, by omega⟩ = decide (i = j.1) := fun i hi => by
    have h := congrFun hz ⟨i, by omega⟩
    simpa [unpackZ, zVar, unitPair, hi, show i ≠ n + j'.1 by omega] using h
  have hw_z2 : ∀ i (hi : i < n), w ⟨5 * n + i, by omega⟩ = decide (i = j'.1) := fun i hi => by
    have h := congrFun hz ⟨n + i, by omega⟩
    have heq : (⟨4 * n + (n + i), by omega⟩ : Fin (6 * n)) = ⟨5 * n + i, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    simpa [unpackZ, zVar, unitPair, show ¬ (n + i < n) by omega,
      show n + i - n = i by omega, show n + i ≠ j.1 by omega, heq] using h
  have h1 : ∀ (t : ℕ) (_ : t ≤ n), phase2RunFrom w 0 (phase2Init n) t =
      if t ≤ k.1 then pack5 n false n n n n else pack5 n false k.1 n n n := by
    intro t ht; induction t with
    | zero => simp [phase2RunFrom, phase2Init]
    | succ t ih =>
      have ht0 : t < 6 * n := by omega
      rw [phase2RunFrom_add, Nat.zero_add, phase2RunFrom_succ w ht0, ih (by omega)]
      rcases lt_trichotomy t k.1 with hlt | hteq | hgt
      · simp [hlt.le, Nat.succ_le_of_lt hlt, phase2Step_pack5 ht0 le_rfl le_rfl le_rfl le_rfl,
          show t < n by omega, hw_x1 t (by omega), show t ≠ k.1 by omega]
      · subst hteq; simp [show ¬ (k.1 + 1 ≤ k.1) by omega,
          phase2Step_pack5 ht0 le_rfl le_rfl le_rfl, k.2, hw_x1 k.1 k.2]
      · simp [show ¬ (t ≤ k.1) by omega, show ¬ (t + 1 ≤ k.1) by omega,
          phase2Step_pack5 ht0 k.2.le le_rfl le_rfl le_rfl,
          show t < n by omega, hw_x1 t (by omega), show t ≠ k.1 by omega]
  have hs1 : phase2RunFrom w 0 (phase2Init n) n = pack5 n false k.1 n n n := by
    simpa [show ¬ (n ≤ k.1) by omega] using h1 n le_rfl
  have h2 : ∀ (t : ℕ) (_ : t ≤ n), phase2RunFrom w n (pack5 n false k.1 n n n) t =
      if t ≤ k'.1 then pack5 n false k.1 n n n else pack5 n false k.1 k'.1 n n := by
    intro t ht; induction t with
    | zero => simp [phase2RunFrom]
    | succ t ih =>
      have ht0 : n + t < 6 * n := by omega
      rw [phase2RunFrom_add, phase2RunFrom_succ w ht0, ih (by omega)]
      rcases lt_trichotomy t k'.1 with hlt | hteq | hgt
      · simp [hlt.le, Nat.succ_le_of_lt hlt, phase2Step_pack5 ht0 k.2.le le_rfl le_rfl le_rfl,
          show ¬ (n + t < n) by omega, show n + t < 2 * n by omega,
          hw_x2 t (by omega), show t ≠ k'.1 by omega]
      · subst hteq; simp [show ¬ (k'.1 + 1 ≤ k'.1) by omega,
          phase2Step_pack5 ht0 k.2.le le_rfl le_rfl,
          show ¬ (n + k'.1 < n) by omega, show n + k'.1 < 2 * n by omega,
          show n + k'.1 - n = k'.1 by omega, hw_x2 k'.1 k'.2]
      · simp [show ¬ (t ≤ k'.1) by omega, show ¬ (t + 1 ≤ k'.1) by omega,
          phase2Step_pack5 ht0 k.2.le k'.2.le le_rfl le_rfl,
          show ¬ (n + t < n) by omega, show n + t < 2 * n by omega,
          hw_x2 t (by omega), show t ≠ k'.1 by omega]
  have hs2 : phase2RunFrom w n (pack5 n false k.1 n n n) n = pack5 n false k.1 k'.1 n n := by
    simpa [show ¬ (n ≤ k'.1) by omega] using h2 n le_rfl
  have h3 : ∀ (t : ℕ) (_ : t ≤ 2 * n), phase2RunFrom w (2 * n) (pack5 n false k.1 k'.1 n n) t =
      pack5 n false k.1 k'.1 n n := by
    intro t ht; induction t with
    | zero => simp [phase2RunFrom]
    | succ t ih =>
      have ht0 : 2 * n + t < 6 * n := by omega
      rw [phase2RunFrom_add, phase2RunFrom_succ w ht0, ih (by omega),
        phase2Step_pack5 ht0 k.2.le k'.2.le le_rfl le_rfl]
      simp [show ¬ (2 * n + t < n) by omega, show ¬ (2 * n + t < 2 * n) by omega,
        show 2 * n + t < 4 * n by omega, hw_y t (by omega)]
  have hs3 : phase2RunFrom w (2 * n) (pack5 n false k.1 k'.1 n n) (2 * n) =
      pack5 n false k.1 k'.1 n n := h3 (2 * n) le_rfl
  have h4 : ∀ (t : ℕ) (_ : t ≤ n), phase2RunFrom w (4 * n) (pack5 n false k.1 k'.1 n n) t =
      if t ≤ j.1 then pack5 n false k.1 k'.1 n n else pack5 n false k.1 k'.1 j.1 n := by
    intro t ht; induction t with
    | zero => simp [phase2RunFrom]
    | succ t ih =>
      have ht0 : 4 * n + t < 6 * n := by omega
      rw [phase2RunFrom_add, phase2RunFrom_succ w ht0, ih (by omega)]
      rcases lt_trichotomy t j.1 with hlt | hteq | hgt
      · simp [hlt.le, Nat.succ_le_of_lt hlt, phase2Step_pack5 ht0 k.2.le k'.2.le le_rfl le_rfl,
          show ¬ (4 * n + t < n) by omega, show ¬ (4 * n + t < 2 * n) by omega,
          show ¬ (4 * n + t < 4 * n) by omega, show 4 * n + t < 5 * n by omega,
          hw_z1 t (by omega), show t ≠ j.1 by omega]
      · subst hteq; simp [show ¬ (j.1 + 1 ≤ j.1) by omega,
          phase2Step_pack5 ht0 k.2.le k'.2.le le_rfl,
          show ¬ (4 * n + j.1 < n) by omega, show ¬ (4 * n + j.1 < 2 * n) by omega,
          show ¬ (4 * n + j.1 < 4 * n) by omega, show 4 * n + j.1 < 5 * n by omega,
          show 4 * n + j.1 - 4 * n = j.1 by omega, hw_z1 j.1 j.2]
      · simp [show ¬ (t ≤ j.1) by omega, show ¬ (t + 1 ≤ j.1) by omega,
          phase2Step_pack5 ht0 k.2.le k'.2.le j.2.le le_rfl,
          show ¬ (4 * n + t < n) by omega, show ¬ (4 * n + t < 2 * n) by omega,
          show ¬ (4 * n + t < 4 * n) by omega, show 4 * n + t < 5 * n by omega,
          hw_z1 t (by omega), show t ≠ j.1 by omega]
  have hs4 : phase2RunFrom w (4 * n) (pack5 n false k.1 k'.1 n n) n =
      pack5 n false k.1 k'.1 j.1 n := by
    simpa [show ¬ (n ≤ j.1) by omega] using h4 n le_rfl
  have h5 : ∀ (t : ℕ) (_ : t ≤ n), phase2RunFrom w (5 * n) (pack5 n false k.1 k'.1 j.1 n) t =
      if t ≤ j'.1 then pack5 n false k.1 k'.1 j.1 n else pack5 n false k.1 k'.1 j.1 j'.1 := by
    intro t ht; induction t with
    | zero => simp [phase2RunFrom]
    | succ t ih =>
      have ht0 : 5 * n + t < 6 * n := by omega
      rw [phase2RunFrom_add, phase2RunFrom_succ w ht0, ih (by omega)]
      rcases lt_trichotomy t j'.1 with hlt | hteq | hgt
      · simp [hlt.le, Nat.succ_le_of_lt hlt, phase2Step_pack5 ht0 k.2.le k'.2.le j.2.le le_rfl,
          show ¬ (5 * n + t < n) by omega, show ¬ (5 * n + t < 2 * n) by omega,
          show ¬ (5 * n + t < 4 * n) by omega, show ¬ (5 * n + t < 5 * n) by omega,
          hw_z2 t (by omega), show t ≠ j'.1 by omega]
      · subst hteq; simp [show ¬ (j'.1 + 1 ≤ j'.1) by omega,
          phase2Step_pack5 ht0 k.2.le k'.2.le j.2.le,
          show ¬ (5 * n + j'.1 < n) by omega, show ¬ (5 * n + j'.1 < 2 * n) by omega,
          show ¬ (5 * n + j'.1 < 4 * n) by omega, show ¬ (5 * n + j'.1 < 5 * n) by omega,
          show 5 * n + j'.1 - 5 * n = j'.1 by omega, hw_z2 j'.1 j'.2]
      · simp [show ¬ (t ≤ j'.1) by omega, show ¬ (t + 1 ≤ j'.1) by omega,
          phase2Step_pack5 ht0 k.2.le k'.2.le j.2.le j'.2.le,
          show ¬ (5 * n + t < n) by omega, show ¬ (5 * n + t < 2 * n) by omega,
          show ¬ (5 * n + t < 4 * n) by omega, show ¬ (5 * n + t < 5 * n) by omega,
          hw_z2 t (by omega), show t ≠ j'.1 by omega]
  have hs5 : phase2RunFrom w (5 * n) (pack5 n false k.1 k'.1 j.1 n) n =
      pack5 n false k.1 k'.1 j.1 j'.1 := by
    simpa [show ¬ (n ≤ j'.1) by omega] using h5 n le_rfl
  rw [phase2RunFrom_split6, hs1, hs2, hs3, hs4, hs5]

private theorem phase2Accept_eq_false_of_inv (G : BipartitePermutationGraph)
    (w : BitString (6 * G.1)) {t d : ℕ} (htd : t + d = 6 * G.1) {bad : Bool}
    {k k' j j' : ℕ} (hk : k ≤ G.1) (hk' : k' ≤ G.1) (hj : j ≤ G.1) (hj' : j' ≤ G.1)
    (hfail : bad = true ∨ (G.1 ≤ t ∧ k = G.1) ∨ (2 * G.1 ≤ t ∧ k' = G.1) ∨
      (5 * G.1 ≤ t ∧ j = G.1)) :
    phase2Accept G (phase2RunFrom w t (pack5 G.1 bad k k' j j') d) = false := by
  obtain ⟨b2, k2, k'2, j2, j'2, hk2, hk'2, hj2, hj'2, hrun, hb, hk_eq, hk'_eq, hj_eq⟩ :=
    phase2RunFrom_inv w d t hk hk' hj hj' htd.le
  rw [hrun, phase2Accept_pack5 G hk2 hk'2 hj2 hj'2]
  rcases hfail with h | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩
  · simp [hb h]
  · simp [hk_eq ht]
  · simp [hk'_eq ht]
  · simp [hj_eq ht]

private theorem phase2Accept_run (G : BipartitePermutationGraph) (w : BitString (6 * G.1)) :
    phase2Accept G (phase2RunFrom w 0 (phase2Init G.1) (6 * G.1)) = true ↔
      ∃ j j' k k' : Fin G.1, ((j.1, k.1), (j'.1, k'.1)) ∈ G.2 ∧
        unpackX w = antiUnitPair k k' ∧ unpackY w = zeros2n ∧ unpackZ w = unitPair j j' := by
  constructor
  · intro hacc
    have hsplit := phase2RunFrom_split6 w
    rcases phase2_seg1 w G.1 le_rfl with
      ⟨k, hkn, hs1, hwx1⟩ | ⟨bad1, k1, hk1, hbk1, hs1, _⟩
    swap
    · exfalso; have := hacc
      rw [show 6 * G.1 = G.1 + (5 * G.1) by ring, phase2RunFrom_add, Nat.zero_add, hs1,
        phase2Accept_eq_false_of_inv G w (by ring) hk1 le_rfl le_rfl le_rfl
          (hbk1.elim .inl fun h => .inr (.inl ⟨le_rfl, h⟩))] at this
      cases this
    rcases phase2_seg2 w hkn G.1 le_rfl with
      ⟨k', hk'n, hs2, hwx2⟩ | ⟨bad2, k'2, hk'2, hbk'2, hs2, _⟩
    swap
    · exfalso; have := hacc
      rw [show 6 * G.1 = G.1 + G.1 + (4 * G.1) by ring, phase2RunFrom_add, phase2RunFrom_add]
        at this
      simp only [Nat.zero_add] at this
      rw [hs1, hs2,
        phase2Accept_eq_false_of_inv G w (by ring) hkn.le hk'2 le_rfl le_rfl
          (hbk'2.elim .inl fun h => .inr (.inr (.inl ⟨by omega, h⟩)))] at this
      cases this
    rcases phase2_seg3 w hkn hk'n (2 * G.1) le_rfl with
      ⟨hs3, hwy⟩ | hs3
    swap
    · exfalso; have := hacc
      rw [show 6 * G.1 = 4 * G.1 + 2 * G.1 by ring, phase2RunFrom_add,
        show 4 * G.1 = G.1 + G.1 + 2 * G.1 by ring, phase2RunFrom_add, phase2RunFrom_add] at this
      simp only [Nat.zero_add] at this
      rw [hs1, hs2, show G.1 + G.1 = 2 * G.1 by ring, hs3,
        phase2Accept_eq_false_of_inv G w (by ring) hkn.le hk'n.le le_rfl le_rfl
          (.inl rfl)] at this
      cases this
    rcases phase2_seg4 w hkn hk'n G.1 le_rfl with
      ⟨j, hjn, hs4, hwz1⟩ | ⟨bad4, j4, hj4, hbj4, hs4, _⟩
    swap
    · exfalso; have := hacc
      rw [show 6 * G.1 = 5 * G.1 + G.1 by ring, phase2RunFrom_add,
        show 5 * G.1 = (G.1 + G.1 + 2 * G.1) + G.1 by ring, phase2RunFrom_add,
        phase2RunFrom_add, phase2RunFrom_add] at this
      simp only [Nat.zero_add] at this
      rw [hs1, hs2, show G.1 + G.1 = 2 * G.1 by ring,
        show 2 * G.1 + 2 * G.1 = 4 * G.1 by ring, hs3, hs4,
        phase2Accept_eq_false_of_inv G w (by ring) hkn.le hk'n.le hj4 le_rfl
          (hbj4.elim .inl fun h => .inr (.inr (.inr ⟨by omega, h⟩)))] at this
      cases this
    rcases phase2_seg5 w hkn hk'n hjn G.1 le_rfl with
      ⟨j', hj'n, hs5, hwz2⟩ | ⟨bad5, j'5, hj'5, hbj'5, hs5, _⟩
    swap
    · exfalso; have := hacc
      rw [hsplit, hs1, hs2, hs3, hs4, hs5,
        phase2Accept_pack5 G hkn.le hk'n.le hjn.le hj'5] at this
      rcases hbj'5 with h | h <;> simp [h] at this
    rw [hsplit, hs1, hs2, hs3, hs4, hs5, phase2Accept_pack5 G hkn.le hk'n.le hjn.le hj'n.le]
      at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_false,
      hkn, hk'n, hjn, hj'n, true_and] at hacc
    obtain ⟨e, he, hmem⟩ := hacc
    subst hmem
    refine ⟨⟨j, hjn⟩, ⟨j', hj'n⟩, ⟨k, hkn⟩, ⟨k', hk'n⟩, he, ?_, ?_, ?_⟩
    · funext i
      by_cases hi : i.1 < G.1
      · simpa [unpackX, xVar, antiUnitPair, hi, show i.1 ≠ G.1 + k' by omega] using hwx1 i.1 hi
      · have hi2 : i.1 - G.1 < G.1 := by omega
        have heq : (⟨i.1, by omega⟩ : Fin (6 * G.1)) = ⟨G.1 + (i.1 - G.1), by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hk'_iff : (i.1 = G.1 + k') ↔ (i.1 - G.1 = k') := by omega
        simpa [unpackX, xVar, antiUnitPair, hi, heq, hk'_iff, show i.1 ≠ k by omega] using
          hwx2 (i.1 - G.1) hi2
    · funext i
      simpa [unpackY, yVar, zeros2n] using hwy i.1 i.2
    · funext i
      by_cases hi : i.1 < G.1
      · simpa [unpackZ, zVar, unitPair, hi, show i.1 ≠ G.1 + j' by omega] using hwz1 i.1 hi
      · have hi2 : i.1 - G.1 < G.1 := by omega
        have heq : (⟨4 * G.1 + i.1, by omega⟩ : Fin (6 * G.1)) =
            ⟨5 * G.1 + (i.1 - G.1), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hj'_iff : (i.1 = G.1 + j') ↔ (i.1 - G.1 = j') := by omega
        simpa [unpackZ, zVar, unitPair, hi, heq, hj'_iff, show i.1 ≠ j by omega] using
          hwz2 (i.1 - G.1) hi2
  · rintro ⟨j, j', k, k', he, hx, hy, hz⟩
    rw [phase2RunFrom_exact hx hy hz, phase2Accept_pack5 G k.2.le k'.2.le j.2.le j'.2.le]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_false,
      k.2, k'.2, j.2, j'.2, true_and]
    exact ⟨((j.1, k.1), (j'.1, k'.1)), he, rfl⟩

/-- `ilangoPartialBP G hn` computes `ilangoGamma G` identically on all inputs
`BitString (6 * G.1)`. -/
theorem eval_ilangoPartialBP (G : BipartitePermutationGraph) (hn : 1 ≤ G.1) :
    (ilangoPartialBP G hn).eval = ilangoGamma G := by
  funext w
  rw [PartialBP.eval_def]; dsimp only [ilangoPartialBP]
  have hr : 6 * G.1 - 1 < 6 * G.1 := by omega
  have hev := eval_phase1Node G hn w (6 * G.1 - 1) phase1Init hr phase1Init_lt
    (ilangoPartialBP G hn).start.2
  simp only [show 6 * G.1 - 1 - (6 * G.1 - 1) = 0 by omega,
    show 6 * G.1 - 1 + 1 = 6 * G.1 by omega] at hev
  have hphase2 : (if phase2Accept G (phase2RunFrom w 0 (phase2Init G.1) (6 * G.1)) then some true
      else none) =
      if ∃ j j' k k' : Fin G.1, ((j.1, k.1), (j'.1, k'.1)) ∈ G.2 ∧
          unpackX w = antiUnitPair k k' ∧ unpackY w = zeros2n ∧ unpackZ w = unitPair j j'
      then some true else none := by
    by_cases hcond : ∃ j j' k k' : Fin G.1, ((j.1, k.1), (j'.1, k'.1)) ∈ G.2 ∧
        unpackX w = antiUnitPair k k' ∧ unpackY w = zeros2n ∧ unpackZ w = unitPair j j'
    · simp [hcond, (phase2Accept_run G w).mpr hcond]
    · have hp : phase2Accept G (phase2RunFrom w 0 (phase2Init G.1) (6 * G.1)) = false := by
        cases h : phase2Accept G (phase2RunFrom w 0 (phase2Init G.1) (6 * G.1))
        · rfl
        · exact absurd ((phase2Accept_run G w).mp h) hcond
      simp [hcond, hp]
  rw [hev, phase1Final_correct w, hphase2]
  dsimp only [ilangoGamma]
  split_ifs <;> first | rfl | (simp only [decide_eq_true_eq] at *; contradiction)

end Ilango2BP

end

end Papers.lipics_itcs_2025_54
