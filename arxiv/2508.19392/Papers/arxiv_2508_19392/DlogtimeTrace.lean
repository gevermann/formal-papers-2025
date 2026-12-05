module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.SmallBcount
public import Papers.arxiv_2508_19392.Dlogtime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bridge B: Simulating `DLOGTIME` Random-Access Turing Machines in `ACDL`

Proves that any `HasACDLCore` function algebra (in particular `ACDL`) decides membership in any
`L ∈ DLOGTIME` on every `ACDL`-oracle-readable word family `w x` of length `O(ℓ(clockX x) + 1)`
(`dlogtime_word_mem_gen`).

An `O(log log x)`-step computation of a random-access Turing machine `M` has total trace width
`O(log log x)` bits, so the entire packed step trace `W` fits in `2 ^ O(log log x) = poly(ℓ(x))`
and can be searched directly via `HasACDLCore.boundedExists`. Transition outputs are fixed finite
lookup tables (`HasACDLCore.finiteTable_gen`), head positions are accumulated via
`SmallBcount.smallBcount_gen`, tape consistency is verified by last-write checks, and the index-tape
address is reconstructed via `HasACDLCore.boundedMin_gen` and `HasACDLCore.bitReconstruct`.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Turing.MultiTapeTM

/-! ### Option-Bool and State Codecs -/

/-- Natural-number code for `Option Bool`: `none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`. -/
@[expose] def optBoolCode : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- Inverse of `optBoolCode` (defaulting to `none` on values `≥ 3`). -/
@[expose] def codeOptBool : ℕ → Option Bool
  | 1 => some false
  | 2 => some true
  | _ => none

theorem codeOptBool_optBoolCode (s : Option Bool) : codeOptBool (optBoolCode s) = s := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem optBoolCode_lt (s : Option Bool) : optBoolCode s < 4 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

/-- Bit width needed to encode `Option (Fin nS)` (`0` for `none`, `q + 1` for `some q`). -/
@[expose] def stateBits (nS : ℕ) : ℕ :=
  ell nS + 1

/-- Code for `Option State` given `e : State ≃ Fin nS`. -/
@[expose] def optStateCode {State : Type*} {nS : ℕ} (e : State ≃ Fin nS) : Option State → ℕ
  | none => 0
  | some q => (e q).val + 1

/-- Decode `Option State` from its natural code. -/
@[expose] def codeOptState {State : Type*} {nS : ℕ} (e : State ≃ Fin nS) : ℕ → Option State
  | 0 => none
  | c + 1 => if h : c < nS then some (e.symm ⟨c, h⟩) else none

theorem codeOptState_optStateCode {State : Type*} {nS : ℕ} (e : State ≃ Fin nS)
    (s : Option State) : codeOptState e (optStateCode e s) = s := by
  cases s with
  | none => rfl
  | some q =>
    simp [optStateCode, codeOptState, (e q).isLt]

theorem optStateCode_lt {State : Type*} {nS : ℕ} (e : State ≃ Fin nS) (s : Option State) :
    optStateCode e s < 2 ^ stateBits nS := by
  unfold stateBits
  have h1 : nS < 2 ^ ell nS := lt_two_pow_ell nS
  have h2 : 2 ^ (ell nS + 1) = 2 * 2 ^ ell nS := pow_succ' 2 (ell nS)
  have hpos : 0 < 2 ^ ell nS := Nat.two_pow_pos _
  cases s with
  | none => simp [optStateCode]
  | some q =>
    simp only [optStateCode]
    have hq := (e q).isLt
    omega

/-! ### Packed Step Snapshots and Trace Extraction -/

/-- Total bit width of one packed `RandomAccessTM k State` step snapshot. -/
@[expose] def stepWidth (k nS : ℕ) : ℕ :=
  stateBits nS + 3 + 2 * (k + 1)

/-- Bit-packed snapshot of `M.run w t`: state, accept flag, queried input symbol, and all `k + 1`
work-tape head symbols. -/
noncomputable def stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) : ℕ :=
  let cfg := M.run w t
  let bS := stateBits nS
  optStateCode e cfg.state +
    cfg.accepted.toNat * 2 ^ bS +
    optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 ^ (bS + 1) +
    ∑ r : Fin (k + 1), optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (bS + 3 + 2 * r.val)

private lemma sum_two_bit_lt (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 4) :
    ∑ i ∈ range m, f i * 2 ^ (2 * i) < 2 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f m ≤ 3 := by have := hf m (by omega); omega
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
    rw [hpow]
    nlinarith [Nat.two_pow_pos (2 * m)]

private lemma sliceBits_of_decomp (A lo hi pos w val : ℕ)
    (hA : A = lo + val * 2 ^ pos + 2 ^ (pos + w) * hi)
    (hlo : lo < 2 ^ pos) (hval : val < 2 ^ w) :
    sliceBits A pos w = val := by
  rw [sliceBits_eq_div_mod]
  have h1 : A = lo + 2 ^ pos * (val + 2 ^ w * hi) := by
    rw [hA, pow_add]; ring
  rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos pos), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hval]

theorem stepCode_lt {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) :
    stepCode M e w t < 2 ^ stepWidth k nS := by
  unfold stepCode stepWidth
  set cfg := M.run w t
  set bS := stateBits nS
  have hst : optStateCode e cfg.state < 2 ^ bS := optStateCode_lt e cfg.state
  have hacc : cfg.accepted.toNat ≤ 1 := by cases cfg.accepted <;> decide
  have hinp : optBoolCode (w[indexAddr (cfg.tapes 0)]?) ≤ 3 := by
    have := optBoolCode_lt (w[indexAddr (cfg.tapes 0)]?); omega
  have hlo : optStateCode e cfg.state + cfg.accepted.toNat * 2 ^ bS +
      optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 ^ (bS + 1) < 2 ^ (bS + 3) := by
    have p1 : 2 ^ (bS + 1) = 2 * 2 ^ bS := pow_succ' 2 bS
    have p3 : 2 ^ (bS + 3) = 8 * 2 ^ bS := by rw [pow_add]; ring
    nlinarith [Nat.two_pow_pos bS]
  have hsum : ∑ r : Fin (k + 1),
      optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (bS + 3 + 2 * r.val) =
      2 ^ (bS + 3) * ∑ i ∈ range (k + 1),
        (if h : i < k + 1 then optBoolCode (cfg.tapes ⟨i, h⟩ (cfg.heads ⟨i, h⟩)) else 0) *
          2 ^ (2 * i) := by
    let g : ℕ → ℕ := fun i =>
      (if h : i < k + 1 then optBoolCode (cfg.tapes ⟨i, h⟩ (cfg.heads ⟨i, h⟩)) else 0) *
        2 ^ (bS + 3 + 2 * i)
    have h1 : ∑ r : Fin (k + 1),
        optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (bS + 3 + 2 * r.val) =
        ∑ r : Fin (k + 1), g r.val :=
      Finset.sum_congr rfl fun r _ => by dsimp only [g]; rw [dite_eq_left r.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hilt : i < k + 1 := Finset.mem_range.mp hi
    dsimp only [g]
    rw [dite_eq_left hilt, pow_add]; ring
  have hsum_lt : ∑ i ∈ range (k + 1),
      (if h : i < k + 1 then optBoolCode (cfg.tapes ⟨i, h⟩ (cfg.heads ⟨i, h⟩)) else 0) *
        2 ^ (2 * i) < 2 ^ (2 * (k + 1)) :=
    sum_two_bit_lt (k + 1) _ fun i hi => by rw [dite_eq_left hi]; exact optBoolCode_lt _
  dsimp only
  rw [hsum, pow_add 2 (bS + 3) (2 * (k + 1))]
  nlinarith [Nat.two_pow_pos (bS + 3)]

/-- Packed execution trace over steps `0 .. T`. -/
noncomputable def packTrace {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (T : ℕ) : ℕ :=
  ∑ t ∈ range (T + 1), stepCode M e w t * 2 ^ (t * stepWidth k nS)

private lemma packSum_lt (m B : ℕ) (f : ℕ → ℕ) (hf : ∀ t < m, f t < 2 ^ B) :
    ∑ t ∈ range m, f t * 2 ^ (t * B) < 2 ^ (m * B) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun t ht => hf t (by omega))
    have h2 : f m + 1 ≤ 2 ^ B := hf m (by omega)
    have hpow : 2 ^ ((m + 1) * B) = 2 ^ B * 2 ^ (m * B) := by
      rw [Nat.succ_mul, pow_add, mul_comm]
    rw [hpow]
    nlinarith [Nat.two_pow_pos (m * B)]

private lemma sliceBits_packSum (m B : ℕ) (f : ℕ → ℕ) (hf : ∀ t < m, f t < 2 ^ B)
    {t : ℕ} (ht : t < m) :
    sliceBits (∑ s ∈ range m, f s * 2 ^ (s * B)) (t * B) B = f t := by
  have hsplit : ∑ s ∈ range m, f s * 2 ^ (s * B) =
      (∑ s ∈ range t, f s * 2 ^ (s * B)) + f t * 2 ^ (t * B) +
      2 ^ (t * B + B) * ∑ j ∈ range (m - t - 1), f (t + 1 + j) * 2 ^ (j * B) := by
    have hm : m = t + 1 + (m - t - 1) := by omega
    conv_lhs => rw [hm, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (t + 1 + j) * B = t * B + B + j * B by ring, pow_add]
    ring
  exact sliceBits_of_decomp _ _ _ (t * B) B (f t) hsplit
    (packSum_lt t B f fun s hs => hf s (by omega)) (hf t ht)

theorem packTrace_lt {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (T : ℕ) :
    packTrace M e w T < 2 ^ ((T + 1) * stepWidth k nS) :=
  packSum_lt (T + 1) (stepWidth k nS) (stepCode M e w) fun t _ => stepCode_lt M e w t

theorem sliceBits_packTrace {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (T : ℕ) {t : ℕ} (ht : t ≤ T) :
    sliceBits (packTrace M e w T) (t * stepWidth k nS) (stepWidth k nS) = stepCode M e w t :=
  sliceBits_packSum (T + 1) (stepWidth k nS) (stepCode M e w)
    (fun s _ => stepCode_lt M e w s) (by omega)

/-! ### Step-Snapshot Decoding and Transition Tables -/

/-- State code extracted from a step snapshot `c`. -/
@[expose] def decState (nS c : ℕ) : ℕ := sliceBits c 0 (stateBits nS)

/-- Accept bit extracted from a step snapshot `c`. -/
@[expose] def decAcc (nS c : ℕ) : ℕ := sliceBits c (stateBits nS) 1

/-- Queried input symbol code extracted from a step snapshot `c`. -/
@[expose] def decInp (nS c : ℕ) : ℕ := sliceBits c (stateBits nS + 1) 2

/-- Work-tape `r` head symbol code extracted from a step snapshot `c`. -/
@[expose] def decWs (nS r c : ℕ) : ℕ := sliceBits c (stateBits nS + 3 + 2 * r) 2

theorem decState_stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) :
    decState nS (stepCode M e w t) = optStateCode e (M.run w t).state := by
  unfold decState stepCode
  set cfg := M.run w t
  set bS := stateBits nS
  let hi := cfg.accepted.toNat + optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 +
    ∑ r : Fin (k + 1), optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (3 + 2 * r.val)
  have hhi : cfg.accepted.toNat * 2 ^ bS +
      optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 ^ (bS + 1) +
      ∑ r : Fin (k + 1), optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (bS + 3 + 2 * r.val) =
      2 ^ bS * hi := by
    dsimp only [hi]
    rw [mul_add, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      · ring
      · rw [pow_succ]; ring
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [show bS + 3 + 2 * r.val = bS + (3 + 2 * r.val) by omega, pow_add]; ring
  refine sliceBits_of_decomp _ 0 hi 0 bS _ ?_ (by decide) (optStateCode_lt e cfg.state)
  rw [zero_add, pow_zero, mul_one, zero_add]
  linarith [hhi]

theorem decAcc_stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) :
    decAcc nS (stepCode M e w t) = (M.run w t).accepted.toNat := by
  unfold decAcc stepCode
  set cfg := M.run w t
  set bS := stateBits nS
  let hi := optBoolCode (w[indexAddr (cfg.tapes 0)]?) +
    ∑ r : Fin (k + 1), optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (2 + 2 * r.val)
  have hhi : optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 ^ (bS + 1) +
      ∑ r : Fin (k + 1), optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (bS + 3 + 2 * r.val) =
      2 ^ (bS + 1) * hi := by
    dsimp only [hi]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [show bS + 3 + 2 * r.val = (bS + 1) + (2 + 2 * r.val) by omega, pow_add]; ring
  refine sliceBits_of_decomp _ (optStateCode e cfg.state) hi bS 1 _ ?_
    (optStateCode_lt e cfg.state) (by cases cfg.accepted <;> decide)
  linarith [hhi]

theorem decInp_stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) :
    decInp nS (stepCode M e w t) = optBoolCode (w[indexAddr ((M.run w t).tapes 0)]?) := by
  unfold decInp stepCode
  set cfg := M.run w t
  set bS := stateBits nS
  let lo := optStateCode e cfg.state + cfg.accepted.toNat * 2 ^ bS
  let hi := ∑ r : Fin (k + 1), optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (2 * r.val)
  have hlo : lo < 2 ^ (bS + 1) := by
    dsimp only [lo]
    have h1 := optStateCode_lt e cfg.state
    have h2 : cfg.accepted.toNat ≤ 1 := by cases cfg.accepted <;> decide
    rw [pow_succ']
    nlinarith [Nat.two_pow_pos bS]
  have hhi : ∑ r : Fin (k + 1),
      optBoolCode (cfg.tapes r (cfg.heads r)) * 2 ^ (bS + 3 + 2 * r.val) =
      2 ^ (bS + 1 + 2) * hi := by
    dsimp only [hi]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show bS + 3 + 2 * r.val = (bS + 1 + 2) + 2 * r.val by omega, pow_add]; ring
  refine sliceBits_of_decomp _ lo hi (bS + 1) 2 _ ?_ hlo (optBoolCode_lt _)
  dsimp only [lo]
  linarith [hhi]

theorem decWs_stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) (r : Fin (k + 1)) :
    decWs nS r.val (stepCode M e w t) =
      optBoolCode ((M.run w t).tapes r ((M.run w t).heads r)) := by
  unfold decWs stepCode
  set cfg := M.run w t
  set bS := stateBits nS
  have hhead : optStateCode e cfg.state + cfg.accepted.toNat * 2 ^ bS +
      optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 ^ (bS + 1) < 2 ^ (bS + 3) := by
    have h1 := optStateCode_lt e cfg.state
    have h2 : cfg.accepted.toNat ≤ 1 := by cases cfg.accepted <;> decide
    have h3 : optBoolCode (w[indexAddr (cfg.tapes 0)]?) ≤ 3 := by
      have := optBoolCode_lt (w[indexAddr (cfg.tapes 0)]?); omega
    have p1 : 2 ^ (bS + 1) = 2 * 2 ^ bS := pow_succ' 2 bS
    have p3 : 2 ^ (bS + 3) = 8 * 2 ^ bS := by rw [pow_add]; ring
    nlinarith [Nat.two_pow_pos bS]
  let f : ℕ → ℕ := fun i =>
    if h : i < k + 1 then optBoolCode (cfg.tapes ⟨i, h⟩ (cfg.heads ⟨i, h⟩)) else 0
  have hf4 : ∀ i < k + 1, f i < 4 := fun i hi => by
    dsimp only [f]; rw [dite_eq_left hi]; exact optBoolCode_lt _
  have hsum_eq : ∑ j : Fin (k + 1),
      optBoolCode (cfg.tapes j (cfg.heads j)) * 2 ^ (bS + 3 + 2 * j.val) =
      ∑ i ∈ range (k + 1), f i * 2 ^ (bS + 3 + 2 * i) := by
    have h1 : ∑ j : Fin (k + 1),
        optBoolCode (cfg.tapes j (cfg.heads j)) * 2 ^ (bS + 3 + 2 * j.val) =
        ∑ j : Fin (k + 1), f j.val * 2 ^ (bS + 3 + 2 * j.val) :=
      Finset.sum_congr rfl fun j _ => by dsimp only [f]; rw [dite_eq_left j.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => f i * 2 ^ (bS + 3 + 2 * i))]
  have hsplit : ∑ i ∈ range (k + 1), f i * 2 ^ (bS + 3 + 2 * i) =
      (∑ i ∈ range r.val, f i * 2 ^ (bS + 3 + 2 * i)) +
      f r.val * 2 ^ (bS + 3 + 2 * r.val) +
      2 ^ (bS + 3 + 2 * r.val + 2) *
        ∑ j ∈ range (k + 1 - r.val - 1), f (r.val + 1 + j) * 2 ^ (2 * j) := by
    have hm : k + 1 = r.val + 1 + (k + 1 - r.val - 1) := by omega
    conv_lhs => rw [hm, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show bS + 3 + 2 * (r.val + 1 + j) = (bS + 3 + 2 * r.val + 2) + 2 * j by omega, pow_add]
    ring
  have hlo : optStateCode e cfg.state + cfg.accepted.toNat * 2 ^ bS +
      optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 ^ (bS + 1) +
      ∑ i ∈ range r.val, f i * 2 ^ (bS + 3 + 2 * i) < 2 ^ (bS + 3 + 2 * r.val) := by
    have hs : ∑ i ∈ range r.val, f i * 2 ^ (bS + 3 + 2 * i) =
        2 ^ (bS + 3) * ∑ i ∈ range r.val, f i * 2 ^ (2 * i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add]; ring
    have hlt := sum_two_bit_lt r.val f fun i hi => hf4 i (by omega)
    rw [hs, pow_add 2 (bS + 3) (2 * r.val)]
    nlinarith [Nat.two_pow_pos (bS + 3)]
  have hfr : f r.val = optBoolCode (cfg.tapes r (cfg.heads r)) := by
    dsimp only [f]; rw [dite_eq_left r.isLt]
  let lo := optStateCode e cfg.state + cfg.accepted.toNat * 2 ^ bS +
    optBoolCode (w[indexAddr (cfg.tapes 0)]?) * 2 ^ (bS + 1) +
    ∑ i ∈ range r.val, f i * 2 ^ (bS + 3 + 2 * i)
  let hi := ∑ j ∈ range (k + 1 - r.val - 1), f (r.val + 1 + j) * 2 ^ (2 * j)
  refine sliceBits_of_decomp _ lo hi (bS + 3 + 2 * r.val) 2 _ ?_ hlo (optBoolCode_lt _)
  dsimp only [lo, hi]
  rw [hsum_eq, hsplit, hfr]
  ring

/-- Decode the action executed at step snapshot `c` (returning `none` if halted). -/
def decAction {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (c : ℕ) : Option (RAAction k State) :=
  match codeOptState e (decState nS c) with
  | none => none
  | some q => some (M.tr q (codeOptBool (decInp nS c)) (fun r => codeOptBool (decWs nS r.val c)))

/-- Next state code determined by snapshot `c`. -/
def decNextState {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (c : ℕ) : ℕ :=
  match decAction M e c with
  | none => 0
  | some act => optStateCode e act.nextState

/-- Next accept bit determined by snapshot `c`. -/
def decNextAcc {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (c : ℕ) : ℕ :=
  match decAction M e c with
  | none => decAcc nS c
  | some act => (if act.nextState.isNone then act.accept else false).toNat

/-- `1` iff tape `r` writes a symbol during snapshot `c`. -/
def decWrites {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ) : ℕ :=
  match decAction M e c with
  | none => 0
  | some act => if (act.tapeOps r).1.isSome then 1 else 0

/-- Symbol code written on tape `r` during snapshot `c` (when `decWrites = 1`). -/
def decWriteSym {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ) : ℕ :=
  match decAction M e c with
  | none => 0
  | some act =>
    match (act.tapeOps r).1 with
    | none => 0
    | some s => optBoolCode s

/-- `1` iff head `r` moves `+1` during snapshot `c`. -/
def decMovePlus {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ) : ℕ :=
  match decAction M e c with
  | none => 0
  | some act => if (act.tapeOps r).2 = SignType.pos then 1 else 0

/-- `1` iff head `r` moves `-1` during snapshot `c`. -/
def decMoveMinus {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ) : ℕ :=
  match decAction M e c with
  | none => 0
  | some act => if (act.tapeOps r).2 = SignType.neg then 1 else 0

theorem decMovePlus_le_one {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ) : decMovePlus M e r c ≤ 1 := by
  unfold decMovePlus; cases decAction M e c <;> simp; split_ifs <;> omega

theorem decMoveMinus_le_one {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ) : decMoveMinus M e r c ≤ 1 := by
  unfold decMoveMinus; cases decAction M e c <;> simp; split_ifs <;> omega

private lemma decAction_stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) :
    decAction M e (stepCode M e w t) =
      match (M.run w t).state with
      | none => none
      | some q => some (M.tr q (w[indexAddr ((M.run w t).tapes 0)]?)
          (fun r => (M.run w t).tapes r ((M.run w t).heads r))) := by
  unfold decAction
  rw [decState_stepCode, codeOptState_optStateCode, decInp_stepCode, codeOptBool_optBoolCode]
  cases (M.run w t).state with
  | none => rfl
  | some q =>
    dsimp only
    congr 1
    congr 1
    funext r
    rw [decWs_stepCode, codeOptBool_optBoolCode]

private lemma run_succ_eq {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (t : ℕ) : M.run w (t + 1) = M.step w (M.run w t) := by
  simp [RandomAccessTM.run_eq_runFrom, RandomAccessTM.runFrom_succ]

theorem decNextState_stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) :
    decNextState M e (stepCode M e w t) = optStateCode e (M.run w (t + 1)).state := by
  rw [decNextState, decAction_stepCode, run_succ_eq, RandomAccessTM.step_eq]
  cases h : (M.run w t).state <;> simp [optStateCode, h]

theorem decNextAcc_stepCode {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) :
    decNextAcc M e (stepCode M e w t) = (M.run w (t + 1)).accepted.toNat := by
  rw [decNextAcc, decAction_stepCode, run_succ_eq, RandomAccessTM.step_eq]
  cases h : (M.run w t).state
  · simp [decAcc_stepCode]
  · rfl

private lemma head_step_diff {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) (r : Fin (k + 1)) :
    (M.run w (t + 1)).heads r = (M.run w t).heads r +
      (decMovePlus M e r (stepCode M e w t) : ℤ) -
      (decMoveMinus M e r (stepCode M e w t) : ℤ) := by
  rw [decMovePlus, decMoveMinus, decAction_stepCode, run_succ_eq, RandomAccessTM.step_eq]
  cases h : (M.run w t).state with
  | none => simp
  | some q =>
    dsimp only
    cases ((M.tr q (w[indexAddr ((M.run w t).tapes 0)]?)
      (fun r => (M.run w t).tapes r ((M.run w t).heads r))).tapeOps r).2 with
    | neg => simp [sub_eq_add_neg]
    | zero => simp
    | pos => simp

theorem head_run_eq {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) (r : Fin (k + 1)) :
    (M.run w t).heads r =
      ((∑ s ∈ range t, decMovePlus M e r (stepCode M e w s) : ℕ) : ℤ) -
      ((∑ s ∈ range t, decMoveMinus M e r (stepCode M e w s) : ℕ) : ℤ) := by
  induction t with
  | zero => simp [RandomAccessTM.run_eq_runFrom]
  | succ t ih =>
    rw [head_step_diff M e w t r, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    omega

private lemma head_abs_le {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (t : ℕ) (r : Fin (k + 1)) :
    |(M.run w t).heads r| ≤ (t : ℤ) := by
  induction t with
  | zero => simp [RandomAccessTM.run_eq_runFrom]
  | succ t ih =>
    rw [run_succ_eq, RandomAccessTM.step_eq]
    cases (M.run w t).state with
    | none => push_cast; omega
    | some q =>
      dsimp only
      cases ((M.tr q (w[indexAddr ((M.run w t).tapes 0)]?)
        (fun r => (M.run w t).tapes r ((M.run w t).heads r))).tapeOps r).2 <;>
        (simp only [SignType.neg_eq_neg_one, SignType.zero_eq_zero, SignType.pos_eq_one,
          SignType.coe_neg, SignType.coe_one, SignType.coe_zero,
          Int.natCast_add, Int.natCast_one]; rw [abs_le] at ih ⊢; omega)

theorem tape_none_of_gt {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (t : ℕ) (r : Fin (k + 1)) {z : ℤ} (hz : (t : ℤ) ≤ |z|) :
    (M.run w t).tapes r z = none := by
  induction t with
  | zero => simp [RandomAccessTM.run_eq_runFrom]
  | succ t ih =>
    rw [run_succ_eq, RandomAccessTM.step_eq]
    cases (M.run w t).state with
    | none => exact ih (by omega)
    | some q =>
      dsimp only
      have hne : z ≠ (M.run w t).heads r := by
        intro heq
        have habs := head_abs_le M w t r
        rw [← heq] at habs
        omega
      cases ((M.tr q (w[indexAddr ((M.run w t).tapes 0)]?)
        (fun r => (M.run w t).tapes r ((M.run w t).heads r))).tapeOps r).1 with
      | none => exact ih (by omega)
      | some s =>
        dsimp only
        rw [Function.update_of_ne hne]
        exact ih (by omega)

theorem firstBlank_run_le {k : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (w : List Bool) (t : ℕ) : firstBlank ((M.run w t).tapes 0) ≤ t := by
  rw [firstBlank_eq_dite]
  have hex : ∃ i : ℕ, (M.run w t).tapes 0 (i : ℤ) = none :=
    ⟨t, tape_none_of_gt M w t 0 (by simp)⟩
  rw [dite_eq_left hex]
  exact Nat.find_min' hex (tape_none_of_gt M w t 0 (by simp))

private lemma optBoolCode_update_match (op : Option (Option Bool)) (tp : ℤ → Option Bool)
    (hd z : ℤ) :
    optBoolCode ((match op with | none => tp | some s => Function.update tp hd s) z) =
      if (if op.isSome = true then 1 else 0) = 1 ∧ hd = z then
        match op with | none => 0 | some s => optBoolCode s
      else optBoolCode (tp z) := by
  cases op with
  | none => simp
  | some s =>
    by_cases hz : hd = z
    · subst hz; simp
    · simp [hz, Function.update_of_ne (Ne.symm hz)]

private lemma tape_step_eq {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (w : List Bool) (t : ℕ) (r : Fin (k + 1)) (z : ℤ) :
    optBoolCode ((M.run w (t + 1)).tapes r z) =
      if decWrites M e r (stepCode M e w t) = 1 ∧ (M.run w t).heads r = z then
        decWriteSym M e r (stepCode M e w t)
      else optBoolCode ((M.run w t).tapes r z) := by
  rw [decWrites, decWriteSym, decAction_stepCode, run_succ_eq, RandomAccessTM.step_eq]
  cases h : (M.run w t).state with
  | none => simp
  | some q =>
    dsimp only
    exact optBoolCode_update_match _ _ _ _

/-- Last-write characterization of a tape cell at step `t` given step sequence `c : ℕ → ℕ` and
head positions `hd : ℕ → ℤ`. -/
@[expose] noncomputable def lastWriteCell {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ → ℕ) (hd : ℕ → ℤ) (t : ℕ) (z : ℤ) : ℕ := by
  classical
  exact
    if ∃ s < t, decWrites M e r (c s) = 1 ∧ hd s = z ∧
        (∀ s', s < s' → s' < t → ¬(decWrites M e r (c s') = 1 ∧ hd s' = z)) ∧
        decWriteSym M e r (c s) = 1 then 1
    else if ∃ s < t, decWrites M e r (c s) = 1 ∧ hd s = z ∧
        (∀ s', s < s' → s' < t → ¬(decWrites M e r (c s') = 1 ∧ hd s' = z)) ∧
        decWriteSym M e r (c s) = 2 then 2
    else 0

theorem lastWriteCell_zero {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ → ℕ) (hd : ℕ → ℤ) (z : ℤ) :
    lastWriteCell M e r c hd 0 z = 0 := by
  unfold lastWriteCell; simp

theorem lastWriteCell_succ {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ → ℕ) (hd : ℕ → ℤ) (t : ℕ) (z : ℤ)
    (hbound : decWriteSym M e r (c t) < 3) :
    lastWriteCell M e r c hd (t + 1) z =
      if decWrites M e r (c t) = 1 ∧ hd t = z then decWriteSym M e r (c t)
      else lastWriteCell M e r c hd t z := by
  classical
  unfold lastWriteCell
  by_cases ht : decWrites M e r (c t) = 1 ∧ hd t = z
  · rw [ite_eq_left ht]
    have huniq : ∀ v, (∃ s < t + 1, decWrites M e r (c s) = 1 ∧ hd s = z ∧
        (∀ s', s < s' → s' < t + 1 → ¬(decWrites M e r (c s') = 1 ∧ hd s' = z)) ∧
        decWriteSym M e r (c s) = v) ↔ decWriteSym M e r (c t) = v := fun v => by
      constructor
      · rintro ⟨s, hs, hws, hds, hlast, hval⟩
        have hst : s = t := by
          by_contra hne
          exact hlast t (by omega) (by omega) ht
        rwa [← hst]
      · intro hv
        exact ⟨t, by omega, ht.1, ht.2, fun s' h1 h2 => by omega, hv⟩
    simp_rw [huniq]
    interval_cases decWriteSym M e r (c t) <;> decide
  · rw [ite_eq_right ht]
    have heq : ∀ v, (∃ s < t + 1, decWrites M e r (c s) = 1 ∧ hd s = z ∧
        (∀ s', s < s' → s' < t + 1 → ¬(decWrites M e r (c s') = 1 ∧ hd s' = z)) ∧
        decWriteSym M e r (c s) = v) ↔
        (∃ s < t, decWrites M e r (c s) = 1 ∧ hd s = z ∧
        (∀ s', s < s' → s' < t → ¬(decWrites M e r (c s') = 1 ∧ hd s' = z)) ∧
        decWriteSym M e r (c s) = v) := fun v => by
      constructor
      · rintro ⟨s, hs, hws, hds, hlast, hval⟩
        have hlt : s < t := by
          by_contra hge
          have : s = t := by omega
          subst this; exact ht ⟨hws, hds⟩
        exact ⟨s, hlt, hws, hds, fun s' h1 h2 => hlast s' h1 (by omega), hval⟩
      · rintro ⟨s, hs, hws, hds, hlast, hval⟩
        refine ⟨s, by omega, hws, hds, fun s' h1 h2 => ?_, hval⟩
        by_cases hst : s' = t
        · subst hst; exact ht
        · exact hlast s' h1 (by omega)
    simp_rw [heq]

private lemma decWriteSym_lt_three {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ) : decWriteSym M e r c < 3 := by
  unfold decWriteSym
  cases decAction M e c with
  | none => simp
  | some act =>
    dsimp only
    cases (act.tapeOps r).1 with
    | none => simp
    | some s => cases s with | none => simp [optBoolCode] | some b => cases b <;> simp [optBoolCode]

theorem optBoolCode_tape_eq_lastWrite {k nS : ℕ} {State : Type*}
    (M : RandomAccessTM k State) (e : State ≃ Fin nS) (w : List Bool)
    (r : Fin (k + 1)) (t : ℕ) (z : ℤ) :
    optBoolCode ((M.run w t).tapes r z) =
      lastWriteCell M e r (stepCode M e w) (fun s => (M.run w s).heads r) t z := by
  induction t with
  | zero =>
    rw [lastWriteCell_zero]
    rfl
  | succ t ih =>
    rw [tape_step_eq M e w t r z, lastWriteCell_succ M e r _ _ t z (decWriteSym_lt_three M e r _),
      ih]

/-! ### Arithmetic Bounds for the `DLOGTIME` Clock -/

theorem two_pow_ell_le_two_mul_add_one (n : ℕ) : 2 ^ ell n ≤ 2 * n + 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : 2 ^ (ell (m + 1) - 1) ≤ m + 1 := two_pow_ell_sub_one_le (Nat.succ_pos m)
    have hpos : 1 ≤ ell (m + 1) := ell_pos_iff.mpr (Nat.succ_pos m)
    have hpow : 2 ^ ell (m + 1) = 2 * 2 ^ (ell (m + 1) - 1) := by
      conv_lhs => rw [show ell (m + 1) = (ell (m + 1) - 1) + 1 by omega, pow_succ']
    omega

theorem ell_mul_le (a b : ℕ) : ell (a * b) ≤ ell a + ell b := by
  apply ell_le_iff.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul'' (lt_two_pow_ell a) (lt_two_pow_ell b)

theorem ell_add_one_le (a : ℕ) : ell (a + 1) ≤ ell a + 1 := by
  apply ell_le_iff.mpr
  have h1 := lt_two_pow_ell a
  rw [pow_succ']
  have := Nat.two_pow_pos (ell a)
  omega

theorem two_pow_lin_ell_le_polyClock (A B u : ℕ) :
    2 ^ (A * ell (ell u) + B) ≤ ell (polyClock (2 * A + B + 2) (2 * u + 1)) := by
  have h1 : 2 ^ (A * ell (ell u) + B) = (2 ^ ell (ell u)) ^ A * 2 ^ B := by
    rw [pow_add, mul_comm A, pow_mul]
  have h2 : 2 ^ ell (ell u) ≤ 2 * ell u + 1 := two_pow_ell_le_two_mul_add_one (ell u)
  have h3 : 2 * ell u + 1 ≤ (ell u + 2) ^ 2 := by nlinarith
  have h4 : (2 ^ ell (ell u)) ^ A ≤ (ell u + 2) ^ (2 * A) := by
    calc (2 ^ ell (ell u)) ^ A ≤ ((ell u + 2) ^ 2) ^ A := Nat.pow_le_pow_left (h2.trans h3) A
      _ = (ell u + 2) ^ (2 * A) := by rw [← pow_mul]
  have h5 : 2 ^ B ≤ (ell u + 2) ^ B := Nat.pow_le_pow_left (by omega) B
  have h6 : (2 ^ ell (ell u)) ^ A * 2 ^ B ≤ (ell u + 2) ^ (2 * A + B) := by
    rw [pow_add]; exact Nat.mul_le_mul h4 h5
  have h7 : (ell u + 2) ^ (2 * A + B) ≤ (ell u + 2) ^ (2 * A + B + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : (ell (2 * u + 1) + 1) ^ (2 * A + B + 2) ≤
      ell (polyClock (2 * A + B + 2) (2 * u + 1)) :=
    ell_polyClock_ge _ _
  rw [ell_two_mul_add_one] at h8
  rw [h1]
  exact (h6.trans h7).trans h8

/-! ### `HasACDLCore` Combinators: Finite Tables and Conjunctions -/

namespace HasACDLCore

variable {base : FuncClass} {S : SchemaFlags} (H : HasACDLCore base S)
include H

/-- Any function of a bounded argument `g x < N` (`N` a fixed constant) is generated by
iterated `ifNat`. -/
theorem finiteTable_gen {p : ℕ} {g : (Fin p → ℕ) → ℕ} (hg : Generated base S g)
    (N : ℕ) (f : ℕ → ℕ) :
    Generated base S (fun x => if g x < N then f (g x) else 0) := by
  induction N with
  | zero =>
    exact (H.zero p).of_eq fun _ => by simp
  | succ N ih =>
    refine (H.ifNat (H.eqInd hg (H.const p N)) ih (H.const p (f N))).of_eq fun x => ?_
    dsimp only [ifNat_eq_ite]
    by_cases heq : g x = N
    · rw [ite_eq_left heq, ite_eq_right Nat.one_ne_zero, ite_eq_left (by omega), heq]
    · rw [ite_eq_right heq, ite_eq_left rfl]
      by_cases hlt : g x < N
      · rw [ite_eq_left hlt, ite_eq_left (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- Conjunction of two `{0, 1}`-valued indicators. -/
theorem andInd {p : ℕ} {f g : (Fin p → ℕ) → ℕ} (hf : Generated base S f)
    (hg : Generated base S g) :
    Generated base S (fun x => if f x = 1 ∧ g x = 1 then 1 else 0) :=
  (H.ifNat (H.eqInd hf (H.one p)) (H.zero p) (H.eqInd hg (H.one p))).of_eq fun x => by
    dsimp only [ifNat_eq_ite]
    by_cases h1 : f x = 1 <;> by_cases h2 : g x = 1 <;> simp [h1, h2]

/-- Finite conjunction over `Fin m`. -/
theorem finForall {p : ℕ} (m : ℕ) (P : Fin m → (Fin p → ℕ) → ℕ)
    (hP : ∀ r : Fin m, Generated base S (P r)) :
    Generated base S (fun x => by classical exact if ∀ r : Fin m, P r x = 1 then 1 else 0) := by
  induction m with
  | zero =>
    exact (H.one p).of_eq fun _ => by classical simp
  | succ m ih =>
    have hhead := hP 0
    have htail := ih (fun r => P r.succ) (fun r => hP r.succ)
    refine (H.andInd hhead htail).of_eq fun x => ?_
    classical
    by_cases h0 : P 0 x = 1
    · by_cases ht : ∀ r : Fin m, P r.succ x = 1
      · have hall : ∀ r : Fin (m + 1), P r x = 1 := Fin.cases h0 ht
        simp [h0, ht, hall]
      · have hnot : ¬∀ r : Fin (m + 1), P r x = 1 := fun h => ht fun r => h r.succ
        simp [h0, ht, hnot]
    · have hnot : ¬∀ r : Fin (m + 1), P r x = 1 := fun h => h0 (h 0)
      simp [h0, hnot]

end HasACDLCore

/-! ### Semantic Decoding and Projection Lemmas -/

@[simp] theorem optBoolCode_none : optBoolCode none = 0 := rfl

@[simp] theorem optBoolCode_some_false : optBoolCode (some false) = 1 := rfl

@[simp] theorem optBoolCode_some_true : optBoolCode (some true) = 2 := rfl

theorem stepWidth_eq (k nS : ℕ) : stepWidth k nS = stateBits nS + 3 + 2 * (k + 1) := rfl

theorem decState_eq_slice (nS c : ℕ) : decState nS c = sliceBits c 0 (stateBits nS) := rfl

theorem decAcc_eq_slice (nS c : ℕ) : decAcc nS c = sliceBits c (stateBits nS) 1 := rfl

theorem decInp_eq_slice (nS c : ℕ) : decInp nS c = sliceBits c (stateBits nS + 1) 2 := rfl

theorem decWs_eq_slice (nS r c : ℕ) : decWs nS r c = sliceBits c (stateBits nS + 3 + 2 * r) 2 := rfl

theorem lastWriteCell_eq_ite {k nS : ℕ} {State : Type*} (M : RandomAccessTM k State)
    (e : State ≃ Fin nS) (r : Fin (k + 1)) (c : ℕ → ℕ) (hd : ℕ → ℤ) (t : ℕ) (z : ℤ) :
    lastWriteCell M e r c hd t z = by
      classical
      exact
        if ∃ s < t, decWrites M e r (c s) = 1 ∧ hd s = z ∧
            (∀ s', s < s' → s' < t → ¬(decWrites M e r (c s') = 1 ∧ hd s' = z)) ∧
            decWriteSym M e r (c s) = 1 then 1
        else if ∃ s < t, decWrites M e r (c s) = 1 ∧ hd s = z ∧
            (∀ s', s < s' → s' < t → ¬(decWrites M e r (c s') = 1 ∧ hd s' = z)) ∧
            decWriteSym M e r (c s) = 2 then 2
        else 0 := rfl

end Papers.arxiv_2508_19392
