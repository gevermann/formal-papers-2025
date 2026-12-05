module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2510_18584.FPTProfile

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith

/-!
# Bitset Encoding and Executable DP Predicates for Vertex-Ranking Profiles

This module encodes `RankingProfile k s` (`s ≤ d`) as a bitmask natural
`< 2 ^ (k * (d * d + 2 * d))` and provides polynomial-time executable checkers (`isValidCode`,
`isBaseCode`, `isForgetCode`, `isJoinCode`, `computeClosure`) together with exact semantic
equivalence proofs against `IsBaseProfile`, `IsForgetProfile`, and `IsJoinProfile`.

## Main definitions

* `Papers.arxiv_2510_18584.isValidCode`, `Papers.arxiv_2510_18584.decodeProfile`,
  `Papers.arxiv_2510_18584.encodeProfile`
* `Papers.arxiv_2510_18584.computeClosure`
* `Papers.arxiv_2510_18584.isBaseCode`, `Papers.arxiv_2510_18584.isForgetCode`,
  `Papers.arxiv_2510_18584.isJoinCode`

## Main results

* `Papers.arxiv_2510_18584.encodeProfile_lt`,
  `Papers.arxiv_2510_18584.isValidCode_encodeProfile`,
  `Papers.arxiv_2510_18584.decodeProfile_encodeProfile`
* `Papers.arxiv_2510_18584.isBaseCode_eq_true_iff`,
  `Papers.arxiv_2510_18584.isForgetCode_eq_true_iff`,
  `Papers.arxiv_2510_18584.isJoinCode_eq_true_iff`
* `Papers.arxiv_2510_18584.computableInPolyTime_isValidCode`,
  `Papers.arxiv_2510_18584.computableInPolyTime_isBaseCode`,
  `Papers.arxiv_2510_18584.computableInPolyTime_isForgetCode`,
  `Papers.arxiv_2510_18584.computableInPolyTime_isJoinCode`

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Bit-level accessors and profile encoding/decoding -/

/-- One-hot color bit `(r, i)` of bitmask `p` with depth stride `d`. -/
def colBit (d p r i : ℕ) : Bool := p.testBit (r * d + i)

/-- Internal-vertex reachability bit `(r, i)` of bitmask `p`. -/
def hasIntBit (k d p r i : ℕ) : Bool := p.testBit (k * d + r * d + i)

/-- Boundary-to-boundary reachability bit `(r, i, j)` of bitmask `p`. -/
def reachBit (k d p r i j : ℕ) : Bool := p.testBit (2 * k * d + r * d * d + i * d + j)

/-- Check that each boundary slot `i < s` has a unique color `r < k` set in `p`. -/
def isValidCode (k d s p : ℕ) : Bool :=
  (List.range s).all fun i => ((List.range k).countP fun r => colBit d p r i) == 1

/-- Decoded color index for slot `i`. -/
def decodeCol (k d p i : ℕ) : ℕ :=
  ((List.range k).find? fun r => colBit d p r i).getD 0

private theorem countP_eq_one_iff_unique {k : ℕ} {f : ℕ → Bool} :
    ((List.range k).countP f = 1) ↔ ∃ r < k, f r = true ∧ ∀ r' < k, f r' = true → r' = r := by
  have hlen : (List.range k).countP f = ((List.range k).filter f).length :=
    List.countP_eq_length_filter
  rw [hlen]
  constructor
  · intro h1
    have hne : (List.range k).filter f ≠ [] := by intro h; simp [h] at h1
    obtain ⟨r, tl, hcons⟩ := List.exists_cons_of_ne_nil hne
    have htl : tl = [] := by
      have : (r :: tl).length = 1 := hcons ▸ h1
      simp only [List.length_cons] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst htl
    have hmem : r ∈ (List.range k).filter f := by rw [hcons]; exact List.mem_cons_self ..
    rw [List.mem_filter, List.mem_range] at hmem
    refine ⟨r, hmem.1, hmem.2, fun r' hr' hf' => ?_⟩
    have hmem' : r' ∈ (List.range k).filter f := List.mem_filter.mpr ⟨List.mem_range.mpr hr', hf'⟩
    rw [hcons, List.mem_singleton] at hmem'
    exact hmem'
  · rintro ⟨r, hr, hfr, huniq⟩
    have hnd : ((List.range k).filter f).Nodup := List.Nodup.filter f List.nodup_range
    have hsub : ((List.range k).filter f).toFinset = {r} := by
      ext x
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hfx⟩ => huniq x hx hfx, fun hx => hx ▸ ⟨hr, hfr⟩⟩
    calc ((List.range k).filter f).length
        = ((List.range k).filter f).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = ({r} : Finset ℕ).card := by rw [hsub]
      _ = 1 := Finset.card_singleton r

theorem decodeCol_spec {k d s p i : ℕ} (hv : isValidCode k d s p = true) (hi : i < s) :
    decodeCol k d p i < k ∧
      ∀ r < k, colBit d p r i = true ↔ r = decodeCol k d p i := by
  simp only [isValidCode, List.all_eq_true, List.mem_range, beq_iff_eq] at hv
  obtain ⟨r0, hr0, hcol0, huniq⟩ := countP_eq_one_iff_unique.mp (hv i hi)
  have hfind : (List.range k).find? (fun r => colBit d p r i) = some r0 := by
    cases hf : (List.range k).find? (fun r => colBit d p r i) with
    | none =>
      have hno := List.find?_eq_none.mp hf r0 (List.mem_range.mpr hr0)
      exact False.elim (hno hcol0)
    | some r1 =>
      have hr1 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hcol1 := List.find?_some hf
      exact congrArg some (huniq r1 hr1 hcol1)
  have hdc : decodeCol k d p i = r0 := by simp [decodeCol, hfind]
  rw [hdc]
  refine ⟨hr0, fun r hr => ⟨huniq r hr, fun h => h ▸ hcol0⟩⟩

/-- Decode a valid bitmask `p` into a `RankingProfile k s`. -/
def decodeProfile (k d s p : ℕ) (hv : isValidCode k d s p = true) : RankingProfile k s where
  col i := ⟨decodeCol k d p i.1, (decodeCol_spec hv i.2).1⟩
  reach r i j := reachBit k d p r.1 i.1 j.1
  hasInt r i := hasIntBit k d p r.1 i.1

theorem decodeProfile_col_val {k d s p : ℕ} (hv : isValidCode k d s p = true) (i : Fin s) :
    ((decodeProfile k d s p hv).col i).1 = decodeCol k d p i.1 := by rfl

theorem decodeProfile_col_eq_iff {k d s p : ℕ} (hv : isValidCode k d s p = true)
    (i : Fin s) (r : Fin k) :
    (decodeProfile k d s p hv).col i = r ↔ colBit d p r.1 i.1 = true := by
  rw [Fin.ext_iff, decodeProfile_col_val, (decodeCol_spec hv i.2).2 r.1 r.2, eq_comm]

theorem decodeProfile_reach {k d s p : ℕ} (hv : isValidCode k d s p = true)
    (r : Fin k) (i j : Fin s) :
    (decodeProfile k d s p hv).reach r i j = reachBit k d p r.1 i.1 j.1 := by rfl

theorem decodeProfile_hasInt {k d s p : ℕ} (hv : isValidCode k d s p = true)
    (r : Fin k) (i : Fin s) :
    (decodeProfile k d s p hv).hasInt r i = hasIntBit k d p r.1 i.1 := by rfl

private def natOfBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | M + 1 => natOfBits f M + if f M then 2 ^ M else 0

private theorem natOfBits_lt (f : ℕ → Bool) (M : ℕ) : natOfBits f M < 2 ^ M := by
  induction M with
  | zero => simp [natOfBits]
  | succ M ih =>
    unfold natOfBits
    rw [Nat.pow_succ]
    split_ifs <;> omega

private theorem testBit_add_two_pow_of_lt {a M i : ℕ} (ha : a < 2 ^ M) :
    (a + 2 ^ M).testBit i = if i = M then true else a.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with h
  · subst h
    have hdiv : (a + 2 ^ i) / 2 ^ i = 1 := by
      rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt ha, Nat.zero_add]
    simp [hdiv]
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have hpow : 2 ^ M = 2 ^ i * 2 ^ (M - i) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
      have hdiv : (a + 2 ^ M) / 2 ^ i = a / 2 ^ i + 2 ^ (M - i) := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have heven : 2 ^ (M - i) % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, M - i = t + 1 := ⟨M - i - 1, by omega⟩
        rw [ht, Nat.pow_succ]; omega
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
    · have hlt2 : a + 2 ^ M < 2 ^ i := by
        have hle : 2 ^ (M + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
        rw [Nat.pow_succ] at hle; omega
      have hlt1 : a < 2 ^ i :=
        lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hgt))
      rw [Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hlt1]

private theorem testBit_natOfBits (f : ℕ → Bool) (M i : ℕ) :
    (natOfBits f M).testBit i = (decide (i < M) && f i) := by
  induction M with
  | zero => simp [natOfBits]
  | succ M ih =>
    unfold natOfBits
    split_ifs with hfM
    · rw [testBit_add_two_pow_of_lt (natOfBits_lt f M)]
      split_ifs with hiM
      · subst hiM; simp [hfM]
      · rw [ih]
        have hiff : (i < M) ↔ (i < M + 1) := by omega
        simp [hiff]
    · rw [Nat.add_zero, ih]
      by_cases hiM : i = M
      · subst hiM; simp [hfM]
      · have hiff : (i < M) ↔ (i < M + 1) := by omega
        simp [hiff]

private def profileBit (k d : ℕ) {s : ℕ} (pr : RankingProfile k s) (idx : ℕ) : Bool :=
  if idx < k * d then
    let r := idx / d
    let i := idx % d
    if hr : r < k then if hi : i < s then decide (pr.col ⟨i, hi⟩ = ⟨r, hr⟩) else false else false
  else if idx < 2 * k * d then
    let t := idx - k * d
    let r := t / d
    let i := t % d
    if hr : r < k then if hi : i < s then pr.hasInt ⟨r, hr⟩ ⟨i, hi⟩ else false else false
  else
    let t := idx - 2 * k * d
    let r := t / (d * d)
    let rem := t % (d * d)
    let i := rem / d
    let j := rem % d
    if hr : r < k then
      if hi : i < s then
        if hj : j < s then pr.reach ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩ else false
      else false
    else false

/-- Canonical bitmask encoding of `pr : RankingProfile k s` (`s ≤ d`). -/
def encodeProfile (k d : ℕ) {s : ℕ} (pr : RankingProfile k s) : ℕ :=
  natOfBits (profileBit k d pr) (k * (d * d + 2 * d))

theorem encodeProfile_lt (k d : ℕ) {s : ℕ} (pr : RankingProfile k s) :
    encodeProfile k d pr < 2 ^ (k * (d * d + 2 * d)) :=
  natOfBits_lt _ _

theorem colBit_encodeProfile {k d s : ℕ} (hsd : s ≤ d) (pr : RankingProfile k s)
    {r i : ℕ} (hr : r < k) (hi : i < s) :
    colBit d (encodeProfile k d pr) r i = decide (pr.col ⟨i, hi⟩ = ⟨r, hr⟩) := by
  have hd : 0 < d := by omega
  have hid : i < d := lt_of_lt_of_le hi hsd
  have hidx_kd : r * d + i < k * d := by nlinarith
  have hidx_M : r * d + i < k * (d * d + 2 * d) := by nlinarith
  unfold colBit encodeProfile
  rw [testBit_natOfBits]
  simp only [hidx_M, decide_true, Bool.true_and, profileBit, hidx_kd, ↓reduceIte]
  have hdiv : (r * d + i) / d = r := by
    rw [Nat.mul_comm r d, Nat.mul_add_div hd, Nat.div_eq_of_lt hid, Nat.add_zero]
  have hmod : (r * d + i) % d = i := by
    rw [Nat.mul_comm r d, Nat.mul_add_mod, Nat.mod_eq_of_lt hid]
  simp [hdiv, hmod, hr, hi]

theorem hasIntBit_encodeProfile {k d s : ℕ} (hsd : s ≤ d) (pr : RankingProfile k s)
    {r i : ℕ} (hr : r < k) (hi : i < s) :
    hasIntBit k d (encodeProfile k d pr) r i = pr.hasInt ⟨r, hr⟩ ⟨i, hi⟩ := by
  have hd : 0 < d := by omega
  have hid : i < d := lt_of_lt_of_le hi hsd
  have hnot_kd : ¬ (k * d + r * d + i < k * d) := by omega
  have hlt_2kd : k * d + r * d + i < 2 * k * d := by nlinarith
  have hidx_M : k * d + r * d + i < k * (d * d + 2 * d) := by nlinarith
  unfold hasIntBit encodeProfile
  rw [testBit_natOfBits]
  simp only [hidx_M, decide_true, Bool.true_and, profileBit, hnot_kd, hlt_2kd, ↓reduceIte]
  have hsub : k * d + r * d + i - k * d = r * d + i := by omega
  have hdiv : (r * d + i) / d = r := by
    rw [Nat.mul_comm r d, Nat.mul_add_div hd, Nat.div_eq_of_lt hid, Nat.add_zero]
  have hmod : (r * d + i) % d = i := by
    rw [Nat.mul_comm r d, Nat.mul_add_mod, Nat.mod_eq_of_lt hid]
  simp [hsub, hdiv, hmod, hr, hi]

theorem reachBit_encodeProfile {k d s : ℕ} (hsd : s ≤ d) (pr : RankingProfile k s)
    {r i j : ℕ} (hr : r < k) (hi : i < s) (hj : j < s) :
    reachBit k d (encodeProfile k d pr) r i j = pr.reach ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hd : 0 < d := by omega
  have hid : i < d := lt_of_lt_of_le hi hsd
  have hjd : j < d := lt_of_lt_of_le hj hsd
  have hdd : 0 < d * d := Nat.mul_pos hd hd
  have hrem_lt : i * d + j < d * d := by nlinarith
  have hnot_kd : ¬ (2 * k * d + r * d * d + i * d + j < k * d) := by nlinarith
  have hnot_2kd : ¬ (2 * k * d + r * d * d + i * d + j < 2 * k * d) := by nlinarith
  have hidx_M : 2 * k * d + r * d * d + i * d + j < k * (d * d + 2 * d) := by nlinarith
  unfold reachBit encodeProfile
  rw [testBit_natOfBits]
  simp only [hidx_M, decide_true, Bool.true_and, profileBit, hnot_kd, hnot_2kd, ↓reduceIte]
  have hsub : 2 * k * d + r * d * d + i * d + j - 2 * k * d = r * (d * d) + (i * d + j) := by
    have : r * d * d = r * (d * d) := Nat.mul_assoc r d d
    omega
  have hdiv1 : (r * (d * d) + (i * d + j)) / (d * d) = r := by
    rw [Nat.mul_comm r (d * d), Nat.mul_add_div hdd, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hmod1 : (r * (d * d) + (i * d + j)) % (d * d) = i * d + j := by
    rw [Nat.mul_comm r (d * d), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdiv2 : (i * d + j) / d = i := by
    rw [Nat.mul_comm i d, Nat.mul_add_div hd, Nat.div_eq_of_lt hjd, Nat.add_zero]
  have hmod2 : (i * d + j) % d = j := by
    rw [Nat.mul_comm i d, Nat.mul_add_mod, Nat.mod_eq_of_lt hjd]
  simp [hsub, hdiv1, hmod1, hdiv2, hmod2, hr, hi, hj]

theorem isValidCode_encodeProfile {k d s : ℕ} (hsd : s ≤ d) (pr : RankingProfile k s) :
    isValidCode k d s (encodeProfile k d pr) = true := by
  simp only [isValidCode, List.all_eq_true, List.mem_range, beq_iff_eq]
  intro i hi
  rw [countP_eq_one_iff_unique]
  refine ⟨(pr.col ⟨i, hi⟩).1, (pr.col ⟨i, hi⟩).2, ?_, ?_⟩
  · rw [colBit_encodeProfile hsd pr (pr.col ⟨i, hi⟩).2 hi]; simp
  · intro r' hr' hcol
    rw [colBit_encodeProfile hsd pr hr' hi, decide_eq_true_eq] at hcol
    exact (congrArg Fin.val hcol).symm

theorem decodeProfile_encodeProfile {k d s : ℕ} (hsd : s ≤ d) (pr : RankingProfile k s) :
    decodeProfile k d s (encodeProfile k d pr) (isValidCode_encodeProfile hsd pr) = pr := by
  refine RankingProfile.ext (funext fun i => ?_)
    (funext fun r => funext fun i => funext fun j => ?_)
    (funext fun r => funext fun i => ?_)
  · exact (decodeProfile_col_eq_iff (isValidCode_encodeProfile hsd pr) i (pr.col i)).mpr (by
      rw [colBit_encodeProfile hsd pr (pr.col i).2 i.2]; simp)
  · rw [decodeProfile_reach, reachBit_encodeProfile hsd pr]
  · rw [decodeProfile_hasInt, hasIntBit_encodeProfile hsd pr]

/-! ### Executable transitive closure on `s × s` Boolean matrices -/

/-- One step of Boolean matrix transitive closure (`cur ∨ (cur ∘ base)`). -/
def closureStep (s : ℕ) (base cur : List Bool) : List Bool :=
  (List.range s).flatMap fun i =>
    (List.range s).map fun j =>
      cur.getD (i * s + j) false ||
        (List.range s).any fun m => cur.getD (i * s + m) false && base.getD (m * s + j) false

/-- Transitive closure of an `s × s` Boolean adjacency matrix stored row-major. -/
def computeClosure (s : ℕ) (base : List Bool) : List Bool :=
  (List.range s).foldl (fun cur _ => closureStep s base cur) base

private theorem flatMap_range_length {α : Type*} (s : ℕ) (f : ℕ → List α)
    (hf : ∀ i < s, (f i).length = s) :
    ((List.range s).flatMap f).length = s * s := by
  have hgen : ∀ (l : List ℕ), (∀ i ∈ l, (f i).length = s) →
      (l.flatMap f).length = l.length * s := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      ring
  simpa using hgen (List.range s) (fun i hi => hf i (List.mem_range.mp hi))

private theorem getD_flatMap_range {α : Type*} (s : ℕ) (f : ℕ → ℕ → α) (defv : α)
    {i j : ℕ} (hi : i < s) (hj : j < s) :
    ((List.range s).flatMap fun a => (List.range s).map fun b => f a b).getD (i * s + j) defv =
      f i j := by
  have hgen : ∀ (n : ℕ) (i : ℕ), i < n →
      ((List.range n).flatMap fun a => (List.range s).map fun b => f a b).getD (i * s + j) defv =
        f i j := by
    intro n
    induction n with
    | zero => intro _ hi'; omega
    | succ n ih =>
      intro i hi'
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range n).flatMap fun a => (List.range s).map fun b => f a b).length =
          n * s := by
        have hlen_all : ∀ (l : List ℕ),
            (l.flatMap fun a => (List.range s).map fun b => f a b).length = l.length * s := by
          intro l; induction l with
          | nil => simp
          | cons a t iht => simp [List.flatMap_cons, iht, Nat.add_mul]; ring
        simp [hlen_all]
      by_cases hin : i < n
      · have hlt : i * s + j < n * s := by nlinarith
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
          ← List.getD_eq_getElem?_getD]
        exact ih i hin
      · have hieq : i = n := by omega
        subst i
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
          show n * s + j - n * s = j by omega]
        simp [hj]
  exact hgen s i hi

theorem length_closureStep (s : ℕ) (base cur : List Bool) :
    (closureStep s base cur).length = s * s :=
  flatMap_range_length s _ fun _ _ => by simp

theorem getD_closureStep {s : ℕ} {base cur : List Bool} {i j : ℕ} (hi : i < s) (hj : j < s) :
    (closureStep s base cur).getD (i * s + j) false =
      (cur.getD (i * s + j) false ||
        (List.range s).any fun m => cur.getD (i * s + m) false && base.getD (m * s + j) false) :=
  getD_flatMap_range s _ false hi hj

/-- Bounded-length path of `1 .. t + 1` steps in a relation on `Fin s`. -/
private def ReachIn {s : ℕ} (R : Fin s → Fin s → Prop) : ℕ → Fin s → Fin s → Prop
  | 0, a, b => R a b
  | t + 1, a, b => ReachIn R t a b ∨ ∃ m : Fin s, ReachIn R t a m ∧ R m b

private theorem reachIn_to_transGen {s : ℕ} {R : Fin s → Fin s → Prop} {t : ℕ} {a b : Fin s}
    (h : ReachIn R t a b) : Relation.TransGen R a b := by
  induction t generalizing b with
  | zero => exact Relation.TransGen.single h
  | succ t ih =>
    rcases h with h1 | ⟨m, hm, hmb⟩
    · exact ih h1
    · exact Relation.TransGen.tail (ih hm) hmb

private theorem reachIn_mono {s : ℕ} {R : Fin s → Fin s → Prop} {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {a b : Fin s} (h : ReachIn R t₁ a b) : ReachIn R t₂ a b := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem transGen_to_reachIn {s : ℕ} {R : Fin s → Fin s → Prop} {a b : Fin s}
    (h : Relation.TransGen R a b) : ReachIn R s a b := by
  -- Extract a list of vertices `v₀, ..., v_k` (`k ≥ 1`) with `v₀ = a`, `v_k = b`, consecutive `R`,
  -- then take shortest such list so its tail `v₁, ..., v_k` is duplicate-free (`k ≤ s`).
  have hex_list : ∀ {x : Fin s}, Relation.TransGen R a x →
      ∃ (l : List (Fin s)) (hne : l ≠ []), l.getLast hne = x ∧ R a (l.head hne) ∧
      ∀ (p : ℕ) (hp : p + 1 < l.length), R (l[p]'(Nat.lt_of_succ_lt hp)) (l[p + 1]'hp) := by
    intro x hx
    induction hx with
    | @single b' hab =>
      exact ⟨[b'], List.cons_ne_nil _ _, rfl, hab, fun p hp => by simp at hp⟩
    | @tail b' c' _ hbc ih =>
      obtain ⟨l, hne, hlast, hhead, hstep⟩ := ih
      refine ⟨l ++ [c'], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), by simp,
        by rwa [List.head_append_of_ne_nil hne], fun p hp => ?_⟩
      simp only [List.length_append, List.length_singleton] at hp
      by_cases hp' : p + 1 < l.length
      · rw [List.getElem_append_left (Nat.lt_of_succ_lt hp'), List.getElem_append_left hp']
        exact hstep p hp'
      · have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
        have hp1 : p < l.length := by omega
        have hpeq : p = l.length - 1 := by omega
        rw [List.getElem_append_left hp1, List.getElem_append_right (by omega)]
        have hgl : l[p]'hp1 = l.getLast hne := by
          rw [List.getLast_eq_getElem]; congr 1
        rw [hgl, hlast]
        have hsub : p + 1 - l.length = 0 := by omega
        simpa [hsub] using hbc
  suffices hmin : ∀ (m : ℕ) (l : List (Fin s)), l.length = m →
      (hne : l ≠ []) → l.getLast hne = b → R a (l.head hne) →
      (∀ (p : ℕ) (hp : p + 1 < l.length), R (l[p]'(Nat.lt_of_succ_lt hp)) (l[p + 1]'hp)) →
      ReachIn R s a b by
    obtain ⟨l, hne, hlast, hhead, hstep⟩ := hex_list h
    exact hmin l.length l rfl hne hlast hhead hstep
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro l hlen hne hlast hhead hstep
    by_cases hnd : l.Nodup
    · have hle_s : l.length ≤ s := by
        have := hnd.length_le_card
        simpa [Fintype.card_fin] using this
      have hreach : ∀ (p : ℕ) (hp : p < l.length), ReachIn R p a (l[p]'hp) := by
        intro p
        induction p with
        | zero =>
          intro hp
          unfold ReachIn
          simpa [List.head_eq_getElem_zero] using hhead
        | succ p ihp =>
          intro hp
          exact Or.inr ⟨l[p]'(Nat.lt_of_succ_lt hp), ihp (Nat.lt_of_succ_lt hp), hstep p hp⟩
      have hpos : 0 < l.length := List.length_pos_of_ne_nil hne
      have hr := hreach (l.length - 1) (by omega)
      rw [← List.getLast_eq_getElem hne, hlast] at hr
      exact reachIn_mono (by omega) hr
    · have hdup : ∃ (p q : ℕ) (hp : p < l.length) (hq : q < l.length),
          p < q ∧ l[p]'hp = l[q]'hq := by
        by_contra hno
        push Not at hno
        apply hnd
        rw [List.nodup_iff_injective_getElem]
        intro ⟨p, hp⟩ ⟨q, hq⟩ heq
        ext
        rcases lt_trichotomy p q with hlt | rfl | hgt
        · exact False.elim (hno p q hp hq hlt heq)
        · rfl
        · exact False.elim (hno q p hq hp hgt heq.symm)
      obtain ⟨p, q, hp, hq, hpq, heq⟩ := hdup
      let l' := l.take (p + 1) ++ l.drop (q + 1)
      have hl'_len : l'.length = p + 1 + (l.length - (q + 1)) := by
        simp [l', Nat.min_eq_left (Nat.succ_le_of_lt hp)]
      have hl'_lt : l'.length < m := by omega
      have hl'_ne : l' ≠ [] := by
        intro h; have h0 : l'.length = 0 := by simp [h]
        omega
      have hlen1 : (l.take (p + 1)).length = p + 1 := by
        simp [Nat.min_eq_left (Nat.succ_le_of_lt hp)]
      have hl'_get_left : ∀ (i : ℕ) (hi : i < p + 1),
          l'[i]'(by omega) = l[i]'(by omega) := by
        intro i hi
        simp only [l']
        rw [List.getElem_append_left (by omega), List.getElem_take]
      have hl'_get_right : ∀ (i : ℕ) (hi : p + 1 ≤ i) (hi' : i < l'.length),
          l'[i]'hi' = l[q + 1 + (i - (p + 1))]'(by omega) := by
        intro i hi hi'
        simp only [l']
        rw [List.getElem_append_right (by omega), List.getElem_drop]
        congr 1; omega
      have hl'_head : l'.head hl'_ne = l.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]
        exact hl'_get_left 0 (Nat.succ_pos p)
      have hl'_last : l'.getLast hl'_ne = b := by
        rw [List.getLast_eq_getElem, ← hlast, List.getLast_eq_getElem]
        by_cases hq_last : q + 1 < l.length
        · rw [hl'_get_right (l'.length - 1) (by omega) (by omega)]
          congr 1; omega
        · have hqeq : q = l.length - 1 := by omega
          have hlen_eq : l'.length - 1 = p := by omega
          rw [show l'[l'.length - 1]'(by omega) = l'[p]'(by omega) by congr 1,
            hl'_get_left p (by omega), heq]
          congr 1
      have hl'_step : ∀ (i : ℕ) (hi : i + 1 < l'.length),
          R (l'[i]'(Nat.lt_of_succ_lt hi)) (l'[i + 1]'hi) := by
        intro i hi
        by_cases hi1 : i + 1 < p + 1
        · rw [hl'_get_left i (by omega), hl'_get_left (i + 1) hi1]
          exact hstep i (by omega)
        · by_cases hi2 : i = p
          · subst i
            rw [hl'_get_left p (by omega), hl'_get_right (p + 1) le_rfl hi, heq]
            have hidx : q + 1 + (p + 1 - (p + 1)) = q + 1 := by omega
            simpa [hidx] using hstep q (by omega)
          · rw [hl'_get_right i (by omega) (Nat.lt_of_succ_lt hi),
              hl'_get_right (i + 1) (by omega) hi]
            convert hstep (q + 1 + (i - (p + 1))) (by omega) using 2
            omega
      exact ih l'.length hl'_lt l' rfl hl'_ne hl'_last (hl'_head ▸ hhead) hl'_step

theorem getD_computeClosure_iff {s : ℕ} {base : List Bool} {i j : ℕ} (hi : i < s) (hj : j < s) :
    (computeClosure s base).getD (i * s + j) false = true ↔
      Relation.TransGen (fun a b : Fin s => base.getD (a.1 * s + b.1) false = true)
        ⟨i, hi⟩ ⟨j, hj⟩ := by
  let R : Fin s → Fin s → Prop := fun a b => base.getD (a.1 * s + b.1) false = true
  have hiter : ∀ (t : ℕ) (a b : Fin s),
      ((List.range t).foldl (fun cur _ => closureStep s base cur) base).getD (a.1 * s + b.1) false =
        true ↔ ReachIn R t a b := by
    intro t
    induction t with
    | zero => intro a b; simp [ReachIn, R]
    | succ t ih =>
      intro a b
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        getD_closureStep a.2 b.2]
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true, ih, ReachIn]
      constructor
      · rintro (h1 | ⟨m, hm, h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨⟨m, hm⟩, (ih a ⟨m, hm⟩).mp h1, h2⟩
      · rintro (h1 | ⟨m, h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨m.1, m.2, (ih a m).mpr h1, h2⟩
  unfold computeClosure
  rw [hiter s ⟨i, hi⟩ ⟨j, hj⟩]
  exact ⟨reachIn_to_transGen, transGen_to_reachIn⟩

/-! ### Executable Base, Forget, and Join profile checkers -/

/-- Check if boundary slot `i` has color `≤ r` in bitmask `p`. -/
def colLeBit (d p r i : ℕ) : Bool :=
  (List.range (r + 1)).any fun c => colBit d p c i

theorem colLeBit_iff {k d s p : ℕ} (hv : isValidCode k d s p = true) {r : Fin k} {i : Fin s} :
    colLeBit d p r.1 i.1 = true ↔ (decodeProfile k d s p hv).col i ≤ r := by
  simp only [colLeBit, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨c, hcr, hcol⟩
    have hc_lt : c < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp hcr) r.2
    have hce : (decodeProfile k d s p hv).col i = ⟨c, hc_lt⟩ :=
      (decodeProfile_col_eq_iff hv i ⟨c, hc_lt⟩).mpr hcol
    rw [hce]; exact Nat.lt_succ_iff.mp hcr
  · intro hle
    refine ⟨((decodeProfile k d s p hv).col i).1, Nat.lt_succ_of_le hle, ?_⟩
    exact (decodeProfile_col_eq_iff hv i _).mp rfl

/-- Executable base-profile check on boundary list `anc` (length `s ≤ d`) of vertex indices. -/
def isBaseCode (G : Graph) (anc : List ℕ) (k d s p : ℕ) : Bool :=
  let V := G.distinctVertices
  isValidCode k d s p &&
  (List.range k).all (fun r => (List.range s).all fun i => !(hasIntBit k d p r i)) &&
  (List.range k).all (fun r =>
    let base : List Bool := (List.range s).flatMap fun a =>
      (List.range s).map fun b =>
        colLeBit d p r a && colLeBit d p r b &&
          (a == b || G.adjBool (V.getD (anc.getD a 0) 0) (V.getD (anc.getD b 0) 0))
    let cl := computeClosure s base
    (List.range s).all fun i => (List.range s).all fun j =>
      reachBit k d p r i j == cl.getD (i * s + j) false) &&
  (List.range k).all (fun r => (List.range s).all fun i => (List.range s).all fun j =>
    (i == j) || !(colBit d p r i && colBit d p r j) || !(reachBit k d p r i j))

theorem isBaseCode_eq_true_iff (G : Graph) (anc : List ℕ) {k d s p : ℕ}
    (S : Fin s ↪ {v // v ∈ G.vertices})
    (hS : ∀ i : Fin s, (S i).1 = G.distinctVertices.getD (anc.getD i.1 0) 0) :
    isBaseCode G anc k d s p = true ↔
      ∃ hv : isValidCode k d s p = true, IsBaseProfile G.induced S (decodeProfile k d s p hv) := by
  constructor
  · intro h
    simp only [isBaseCode, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hv, hhas⟩, hreach⟩, hval⟩
    refine ⟨hv, isBaseProfile_iff.mpr ⟨?_, ?_, ?_⟩⟩
    · intro r i j
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hreach
      have hrij := hreach r.1 r.2 i.1 i.2 j.1 j.2
      rw [decodeProfile_reach, hrij, getD_computeClosure_iff i.2 j.2]
      have hrel_eq : ∀ a b : Fin s,
          (((List.range s).flatMap fun a' => (List.range s).map fun b' =>
            colLeBit d p r.1 a' && colLeBit d p r.1 b' &&
              (a' == b' || G.adjBool (G.distinctVertices.getD (anc.getD a' 0) 0)
                (G.distinctVertices.getD (anc.getD b' 0) 0))).getD (a.1 * s + b.1) false = true) ↔
          ((decodeProfile k d s p hv).col a ≤ r ∧ (decodeProfile k d s p hv).col b ≤ r ∧
            (a = b ∨ G.induced.Adj (S a) (S b))) := by
        intro a b
        rw [getD_flatMap_range s _ false a.2 b.2]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, colLeBit_iff hv,
          Graph.adjBool_eq_true_iff, ← hS a, ← hS b, Fin.ext_iff, and_assoc]
        rfl
      constructor
      · intro htg; exact Relation.TransGen.mono (fun a b hab => (hrel_eq a b).mp hab) _ _ htg
      · intro htg; exact Relation.TransGen.mono (fun a b hab => (hrel_eq a b).mpr hab) _ _ htg
    · intro r i
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hhas
      exact hhas r.1 r.2 i.1 i.2
    · intro r i j hij hi hj
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at hval
      have h1 := hval r.1 r.2 i.1 i.2 j.1 j.2
      have hi' : colBit d p r.1 i.1 = true := (decodeProfile_col_eq_iff hv i r).mp hi
      have hj' : colBit d p r.1 j.1 = true := (decodeProfile_col_eq_iff hv j r).mp hj
      rcases h1 with (heq | hnot) | hfl
      · exact False.elim (hij (Fin.ext heq))
      · rw [hi', hj'] at hnot; simp at hnot
      · exact hfl
  · rintro ⟨hv, hbase⟩
    rcases isBaseProfile_iff.mp hbase with ⟨hreach, hhas, hval⟩
    simp only [isBaseCode, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
      Bool.not_eq_true', Bool.or_eq_true]
    refine ⟨⟨⟨hv, fun r hr i hi => hhas ⟨r, hr⟩ ⟨i, hi⟩⟩, ?_⟩, ?_⟩
    · intro r hr i hi j hj
      apply Bool.eq_iff_iff.mpr
      rw [getD_computeClosure_iff hi hj]
      have h1 := hreach ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩
      rw [decodeProfile_reach] at h1
      rw [h1]
      have hrel_eq : ∀ a b : Fin s,
          (((List.range s).flatMap fun a' => (List.range s).map fun b' =>
            colLeBit d p r a' && colLeBit d p r b' &&
              (a' == b' || G.adjBool (G.distinctVertices.getD (anc.getD a' 0) 0)
                (G.distinctVertices.getD (anc.getD b' 0) 0))).getD (a.1 * s + b.1) false = true) ↔
          ((decodeProfile k d s p hv).col a ≤ ⟨r, hr⟩ ∧ (decodeProfile k d s p hv).col b ≤ ⟨r, hr⟩ ∧
            (a = b ∨ G.induced.Adj (S a) (S b))) := by
        intro a b
        rw [getD_flatMap_range s _ false a.2 b.2]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Graph.adjBool_eq_true_iff,
          ← hS a, ← hS b, Fin.ext_iff, and_assoc]
        rw [colLeBit_iff hv (r := ⟨r, hr⟩) (i := a), colLeBit_iff hv (r := ⟨r, hr⟩) (i := b)]
        rfl
      constructor
      · intro htg; exact Relation.TransGen.mono (fun a b hab => (hrel_eq a b).mpr hab) _ _ htg
      · intro htg; exact Relation.TransGen.mono (fun a b hab => (hrel_eq a b).mp hab) _ _ htg
    · intro r hr i hi j hj
      by_cases hij : i = j
      · exact Or.inl (Or.inl hij)
      · by_cases hci : colBit d p r i = true
        · by_cases hcj : colBit d p r j = true
          · refine Or.inr ?_
            have h1 := hval ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Fin.val h))
              ((decodeProfile_col_eq_iff hv ⟨i, hi⟩ ⟨r, hr⟩).mpr hci)
              ((decodeProfile_col_eq_iff hv ⟨j, hj⟩ ⟨r, hr⟩).mpr hcj)
            exact h1
          · exact Or.inl (Or.inr (by cases h' : colBit d p r j <;> simp_all))
        · exact Or.inl (Or.inr (by cases h' : colBit d p r i <;> simp_all))

/-- Executable forget check from child code `pChild` (boundary `s + 1`) to `pPar` (boundary `s`). -/
def isForgetCode (k d s pChild pPar : ℕ) : Bool :=
  (List.range k).all (fun r => (List.range s).all fun i =>
    colBit d pPar r i == colBit d pChild r i) &&
  (List.range k).all (fun r => (List.range s).all fun i => (List.range s).all fun j =>
    reachBit k d pPar r i j == reachBit k d pChild r i j) &&
  (List.range k).all (fun r => (List.range s).all fun i =>
    hasIntBit k d pPar r i ==
      (hasIntBit k d pChild r i || (colBit d pChild r s && reachBit k d pChild r i s)))

theorem isForgetCode_eq_true_iff {k d s pChild pPar : ℕ}
    (hvChild : isValidCode k d (s + 1) pChild = true)
    (hvPar : isValidCode k d s pPar = true) :
    isForgetCode k d s pChild pPar = true ↔
      IsForgetProfile (decodeProfile k d (s + 1) pChild hvChild)
        (decodeProfile k d s pPar hvPar) := by
  simp only [isForgetCode, isForgetProfile_iff, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨hcol, hreach⟩, hhas⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      exact (decodeProfile_col_eq_iff hvPar i _).mpr (by
        rw [hcol ((decodeProfile k d (s + 1) pChild hvChild).col i.castSucc).1
          ((decodeProfile k d (s + 1) pChild hvChild).col i.castSucc).2 i.1 i.2]
        exact (decodeProfile_col_eq_iff hvChild i.castSucc _).mp rfl)
    · intro r i j; exact hreach r.1 r.2 i.1 i.2 j.1 j.2
    · intro r i
      have h1 := hhas r.1 r.2 i.1 i.2
      have hcol_last : decide ((decodeProfile k d (s + 1) pChild hvChild).col (Fin.last s) = r) =
          colBit d pChild r.1 s := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        exact decodeProfile_col_eq_iff hvChild (Fin.last s) r
      simpa [decodeProfile_hasInt, decodeProfile_reach, hcol_last] using h1
  · rintro ⟨hcol, hreach, hhas⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r hr i hi
      apply Bool.eq_iff_iff.mpr
      rw [← decodeProfile_col_eq_iff hvPar ⟨i, hi⟩ ⟨r, hr⟩,
        ← decodeProfile_col_eq_iff hvChild ⟨i, Nat.lt_succ_of_lt hi⟩ ⟨r, hr⟩, hcol ⟨i, hi⟩]
      rfl
    · intro r hr i hi j hj
      exact hreach ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩
    · intro r hr i hi
      have h1 := hhas ⟨r, hr⟩ ⟨i, hi⟩
      have hcol_last : decide ((decodeProfile k d (s + 1) pChild hvChild).col (Fin.last s) =
          ⟨r, hr⟩) = colBit d pChild r s := by
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq]
        exact decodeProfile_col_eq_iff hvChild (Fin.last s) ⟨r, hr⟩
      simpa [decodeProfile_hasInt, decodeProfile_reach, hcol_last] using h1

/-- Executable join check merging codes `p₁, p₂` into `pOut` on boundary size `s`. -/
def isJoinCode (k d s p₁ p₂ pOut : ℕ) : Bool :=
  (List.range k).all (fun r => (List.range s).all fun i =>
    (colBit d p₁ r i == colBit d p₂ r i) && (colBit d pOut r i == colBit d p₁ r i)) &&
  (List.range k).all (fun r =>
    let base : List Bool := (List.range s).flatMap fun a =>
      (List.range s).map fun b => reachBit k d p₁ r a b || reachBit k d p₂ r a b
    let cl := computeClosure s base
    (List.range s).all fun i => (List.range s).all fun j =>
      reachBit k d pOut r i j == cl.getD (i * s + j) false) &&
  (List.range k).all (fun r => (List.range s).all fun i =>
    hasIntBit k d pOut r i ==
      (List.range s).any fun j =>
        reachBit k d pOut r i j && (hasIntBit k d p₁ r j || hasIntBit k d p₂ r j)) &&
  (List.range k).all (fun r => (List.range s).all fun i => (List.range s).all fun j =>
    !(reachBit k d pOut r i j) ||
      (((i == j) || !(colBit d p₁ r i) || !(colBit d p₁ r j)) &&
       (!(colBit d p₁ r i) || !(hasIntBit k d p₁ r j)) &&
       (!(colBit d p₁ r i) || !(hasIntBit k d p₂ r j)) &&
       (!(hasIntBit k d p₁ r i) || !(hasIntBit k d p₂ r j)) &&
       (!(hasIntBit k d p₁ r i) || !(hasIntBit k d p₁ r j) || reachBit k d p₁ r i j) &&
       (!(hasIntBit k d p₂ r i) || !(hasIntBit k d p₂ r j) || reachBit k d p₂ r i j)))

theorem isJoinCode_eq_true_iff {k d s p₁ p₂ pOut : ℕ}
    (hv₁ : isValidCode k d s p₁ = true) (hv₂ : isValidCode k d s p₂ = true)
    (hvOut : isValidCode k d s pOut = true) :
    isJoinCode k d s p₁ p₂ pOut = true ↔
      IsJoinProfile (decodeProfile k d s p₁ hv₁) (decodeProfile k d s p₂ hv₂)
        (decodeProfile k d s pOut hvOut) := by
  have hcl_iff : ∀ (r : Fin k) (i j : Fin s),
      (computeClosure s ((List.range s).flatMap fun a =>
        (List.range s).map fun b => reachBit k d p₁ r.1 a b || reachBit k d p₂ r.1 a b)).getD
          (i.1 * s + j.1) false = true ↔
      boolClosure (fun a b => (decodeProfile k d s p₁ hv₁).reach r a b ||
        (decodeProfile k d s p₂ hv₂).reach r a b) i j := by
    intro r i j
    rw [getD_computeClosure_iff i.2 j.2, boolClosure_iff]
    have heq : ∀ a b : Fin s,
        (((List.range s).flatMap fun a' =>
          (List.range s).map fun b' => reachBit k d p₁ r.1 a' b' || reachBit k d p₂ r.1 a' b').getD
            (a.1 * s + b.1) false = true) ↔
        (((decodeProfile k d s p₁ hv₁).reach r a b || (decodeProfile k d s p₂ hv₂).reach r a b) =
          true) := fun a b => by
      rw [getD_flatMap_range s _ false a.2 b.2]; rfl
    exact ⟨fun htg => Relation.TransGen.mono (fun a b h => (heq a b).mp h) _ _ htg,
      fun htg => Relation.TransGen.mono (fun a b h => (heq a b).mpr h) _ _ htg⟩
  simp only [isJoinCode, isJoinProfile_iff, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨hcol, hreach⟩, hhas⟩, hconf⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      constructor
      · exact ((decodeProfile_col_eq_iff hv₂ i _).mpr (by
          rw [← (hcol ((decodeProfile k d s p₁ hv₁).col i).1 ((decodeProfile k d s p₁ hv₁).col i).2
            i.1 i.2).1]
          exact (decodeProfile_col_eq_iff hv₁ i _).mp rfl)).symm
      · exact (decodeProfile_col_eq_iff hvOut i _).mpr (by
          rw [(hcol ((decodeProfile k d s p₁ hv₁).col i).1 ((decodeProfile k d s p₁ hv₁).col i).2
            i.1 i.2).2]
          exact (decodeProfile_col_eq_iff hv₁ i _).mp rfl)
    · intro r i j
      rw [decodeProfile_reach, hreach r.1 r.2 i.1 i.2 j.1 j.2, hcl_iff r i j]
    · intro r i
      rw [decodeProfile_hasInt, hhas r.1 r.2 i.1 i.2]
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨fun ⟨j, hj, hr, hh⟩ => ⟨⟨j, hj⟩, hr, hh⟩, fun ⟨j, hr, hh⟩ => ⟨j.1, j.2, hr, hh⟩⟩
    · intro r i j hrij
      have h1 := hconf r.1 r.2 i.1 i.2 j.1 j.2
      rw [decodeProfile_reach] at hrij
      simp only [hrij, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq] at h1
      rcases h1 with ⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hij hci hcj
        have h1' := (decodeProfile_col_eq_iff hv₁ i r).mp hci
        have h2' := (decodeProfile_col_eq_iff hv₁ j r).mp hcj
        rcases hc1 with (heq | hfl) | hfl
        · exact hij (Fin.ext heq)
        · rw [h1'] at hfl; cases hfl
        · rw [h2'] at hfl; cases hfl
      · intro hci
        have h1' := (decodeProfile_col_eq_iff hv₁ i r).mp hci
        rcases hc2 with hfl | hfl
        · rw [h1'] at hfl; cases hfl
        · exact hfl
      · intro hci
        have h1' := (decodeProfile_col_eq_iff hv₁ i r).mp hci
        rcases hc3 with hfl | hfl
        · rw [h1'] at hfl; cases hfl
        · exact hfl
      · intro hhi
        rw [decodeProfile_hasInt] at hhi
        rcases hc4 with hfl | hfl
        · rw [hhi] at hfl; cases hfl
        · exact hfl
      · intro hhi hhj
        rw [decodeProfile_hasInt] at hhi hhj
        rcases hc5 with (hfl | hfl) | htr
        · rw [hhi] at hfl; cases hfl
        · rw [hhj] at hfl; cases hfl
        · exact htr
      · intro hhi hhj
        rw [decodeProfile_hasInt] at hhi hhj
        rcases hc6 with (hfl | hfl) | htr
        · rw [hhi] at hfl; cases hfl
        · rw [hhj] at hfl; cases hfl
        · exact htr
  · rintro ⟨hcol, hreach, hhas, hconf⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro r hr i hi
      constructor <;> apply Bool.eq_iff_iff.mpr
      · rw [← decodeProfile_col_eq_iff hv₁ ⟨i, hi⟩ ⟨r, hr⟩,
          ← decodeProfile_col_eq_iff hv₂ ⟨i, hi⟩ ⟨r, hr⟩, (hcol ⟨i, hi⟩).1]
      · rw [← decodeProfile_col_eq_iff hvOut ⟨i, hi⟩ ⟨r, hr⟩,
          ← decodeProfile_col_eq_iff hv₁ ⟨i, hi⟩ ⟨r, hr⟩, (hcol ⟨i, hi⟩).2]
    · intro r hr i hi j hj
      apply Bool.eq_iff_iff.mpr
      rw [hcl_iff ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩, ← hreach ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩]; rfl
    · intro r hr i hi
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true]
      rw [← decodeProfile_hasInt hvOut ⟨r, hr⟩ ⟨i, hi⟩, hhas ⟨r, hr⟩ ⟨i, hi⟩]
      exact ⟨fun ⟨j, hr', hh'⟩ => ⟨j.1, j.2, hr', hh'⟩,
        fun ⟨j, hj, hr', hh'⟩ => ⟨⟨j, hj⟩, hr', hh'⟩⟩
    · intro r hr i hi j hj
      cases hr_ij : reachBit k d pOut r i j
      · simp
      · have hc := hconf ⟨r, hr⟩ ⟨i, hi⟩ ⟨j, hj⟩ hr_ij
        simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', beq_iff_eq]
        refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · by_cases hij : i = j
          · exact Or.inl (Or.inl hij)
          · cases hci : colBit d p₁ r i
            · exact Or.inl (Or.inr rfl)
            · cases hcj : colBit d p₁ r j
              · exact Or.inr rfl
              · exact False.elim (hc.1 (fun h => hij (congrArg Fin.val h))
                  ((decodeProfile_col_eq_iff hv₁ ⟨i, hi⟩ ⟨r, hr⟩).mpr hci)
                  ((decodeProfile_col_eq_iff hv₁ ⟨j, hj⟩ ⟨r, hr⟩).mpr hcj))
        · cases hci : colBit d p₁ r i
          · exact Or.inl rfl
          · exact Or.inr (hc.2.1 ((decodeProfile_col_eq_iff hv₁ ⟨i, hi⟩ ⟨r, hr⟩).mpr hci))
        · cases hci : colBit d p₁ r i
          · exact Or.inl rfl
          · exact Or.inr (hc.2.2.1 ((decodeProfile_col_eq_iff hv₁ ⟨i, hi⟩ ⟨r, hr⟩).mpr hci))
        · cases hhi : hasIntBit k d p₁ r i
          · exact Or.inl rfl
          · exact Or.inr (hc.2.2.2.1 hhi)
        · cases hhi : hasIntBit k d p₁ r i
          · exact Or.inl (Or.inl rfl)
          · cases hhj : hasIntBit k d p₁ r j
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (hc.2.2.2.2.1 hhi hhj)
        · cases hhi : hasIntBit k d p₂ r i
          · exact Or.inl (Or.inl rfl)
          · cases hhj : hasIntBit k d p₂ r j
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr (hc.2.2.2.2.2 hhi hhj)

/-! ### Polynomial-time certificates for bitset predicates -/

private theorem computableInPolyTime_colBit {γ : Type} {encIn : γ ↪ List Bool}
    {d p r i : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => colBit (d x) (p x) (r x) (i x)) encIn encBool :=
  binary_testBit (unary_to_binary.comp hp) (unary_add' (unary_mul' hr hd) hi)

private theorem computableInPolyTime_hasIntBit {γ : Type} {encIn : γ ↪ List Bool}
    {k d p r i : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => hasIntBit (k x) (d x) (p x) (r x) (i x)) encIn encBool :=
  binary_testBit (unary_to_binary.comp hp)
    (unary_add' (unary_add' (unary_mul' hk hd) (unary_mul' hr hd)) hi)

private theorem computableInPolyTime_reachBit {γ : Type} {encIn : γ ↪ List Bool}
    {k d p r i j : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => reachBit (k x) (d x) (p x) (r x) (i x) (j x)) encIn encBool :=
  binary_testBit (unary_to_binary.comp hp)
    (unary_add'
      (unary_add' (unary_add' (unary_mul' (unary_mul' (const 2) hk) hd)
        (unary_mul' (unary_mul' hr hd) hd)) (unary_mul' hi hd)) hj)

theorem computableInPolyTime_isValidCode {γ : Type} {encIn : γ ↪ List Bool}
    {k d s p : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => isValidCode (k x) (d x) (s x) (p x)) encIn encBool := by
  unfold isValidCode
  refine allWithInput (range.comp hs) ?_
  have hx := fst encIn encUnary
  have hi := snd encIn encUnary
  have hcnt : ComputableInPolyTime
      (fun q : γ × ℕ => (List.range (k q.1)).countP fun r => colBit (d q.1) (p q.1) r q.2)
      (encPair encIn encUnary) encUnary := by
    refine countPWithInput (range.comp (hk.comp hx)) ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hr := snd (encPair encIn encUnary) encUnary
    exact computableInPolyTime_colBit (hd.comp (hx.comp hq)) (hp.comp (hx.comp hq)) hr (hi.comp hq)
  exact unary_beq hcnt (const 1)

private theorem computableInPolyTime_colLeBit {γ : Type} {encIn : γ ↪ List Bool}
    {d p r i : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => colLeBit (d x) (p x) (r x) (i x)) encIn encBool := by
  unfold colLeBit
  refine anyWithInput (range.comp (unary_add' hr (const 1))) ?_
  have hx := fst encIn encUnary
  have hc := snd encIn encUnary
  exact computableInPolyTime_colBit (hd.comp hx) (hp.comp hx) hc (hi.comp hx)

theorem computableInPolyTime_computeClosure {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → ℕ} {base : γ → List Bool}
    (hs : ComputableInPolyTime s encIn encUnary)
    (hbase : ComputableInPolyTime base encIn encBits) :
    ComputableInPolyTime (fun x => computeClosure (s x) (base x)) encIn encBits := by
  unfold computeClosure
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ => closureStep q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encUnary) encBits := by
    unfold closureStep
    set encQ := encPair (encPair (encPair encUnary encBits) encBits) encUnary
    have hq1 := fst (encPair (encPair encUnary encBits) encBits) encUnary
    have hp := (fst (encPair encUnary encBits) encBits).comp hq1
    have hs' := (fst encUnary encBits).comp hp
    have hb' := (snd encUnary encBits).comp hp
    have hc' := (snd (encPair encUnary encBits) encBits).comp hq1
    have hlist : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × ℕ =>
          (List.range q.1.1.1).flatMap fun i =>
            (List.range q.1.1.1).map fun j =>
              q.1.2.getD (i * q.1.1.1 + j) false ||
                (List.range q.1.1.1).any fun m =>
                  q.1.2.getD (i * q.1.1.1 + m) false && q.1.1.2.getD (m * q.1.1.1 + j) false)
        encQ (encList encBool) := by
      refine flatMapWithInput (range.comp hs') ?_
      have hq := fst encQ encUnary
      have hi := snd encQ encUnary
      refine mapWithInput (range.comp (hs'.comp hq)) ?_
      have hqi := fst (encPair encQ encUnary) encUnary
      have hj := snd (encPair encQ encUnary) encUnary
      have hq' := hq.comp hqi
      have hi' := hi.comp hqi
      have hs'' := hs'.comp hq'
      have hc'' := hc'.comp hq'
      have hb'' := hb'.comp hq'
      have h1 := bitsGetDWithInput hc'' (unary_add' (unary_mul' hi' hs'') hj) false
      have h2 : ComputableInPolyTime
          (fun z : (((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × ℕ) =>
            (List.range z.1.1.1.1.1).any fun m =>
              z.1.1.1.2.getD (z.1.2 * z.1.1.1.1.1 + m) false &&
                z.1.1.1.1.2.getD (m * z.1.1.1.1.1 + z.2) false)
          (encPair (encPair encQ encUnary) encUnary) encBool := by
        refine anyWithInput (range.comp hs'') ?_
        have hz := fst (encPair (encPair encQ encUnary) encUnary) encUnary
        have hm := snd (encPair (encPair encQ encUnary) encUnary) encUnary
        have hs3 := hs''.comp hz
        have h_im := bitsGetDWithInput (hc''.comp hz) (unary_add' (unary_mul' (hi'.comp hz) hs3) hm)
          false
        have h_mj := bitsGetDWithInput (hb''.comp hz) (unary_add' (unary_mul' hm hs3) (hj.comp hz))
          false
        exact bool_and.comp (h_im.prod h_mj)
      exact bool_or.comp (h1.prod h2)
    exact (bits_encList_polyTime encBool).2.comp hlist
  have hB : PolyBounded (fun x => (encIn x).length) (fun x => (base x).length + s x * s x) :=
    (length_bits_comp hbase).polyBounded.add
      (unary_mul' hs hs).polyBounded
  exact foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encPair encUnary encBits)
    (encB := encBits) (par := fun x => (s x, base x)) (list := fun x => List.range (s x))
    (step := fun p cur _ => closureStep p.1 p.2 cur)
    (hs.prod hbase) (range.comp hs) hbase hstep
    (B := fun x => (base x).length + s x * s x) hB
    (fun x i _ => by
      change (((List.range (s x)).take i).foldl (fun cur _ => closureStep (s x) (base x) cur)
        (base x)).length ≤ (base x).length + s x * s x
      have hgen : ∀ (l : List ℕ) (cur : List Bool),
          cur.length ≤ (base x).length + s x * s x →
          (l.foldl (fun c _ => closureStep (s x) (base x) c) cur).length ≤
            (base x).length + s x * s x := by
        intro l
        induction l with
        | nil => intro cur hc; exact hc
        | cons _ tl ih =>
          intro cur _
          simp only [List.foldl_cons]
          exact ih _ (by rw [length_closureStep]; omega)
      exact hgen _ _ (by omega))

private theorem allRange2 {γ : Type} {encIn : γ ↪ List Bool} {k s : γ → ℕ}
    {f : γ → ℕ → ℕ → Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hf : ComputableInPolyTime (fun t : (γ × ℕ) × ℕ => f t.1.1 t.1.2 t.2)
      (encPair (encPair encIn encUnary) encUnary) encBool) :
    ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i => f x r i)
      encIn encBool :=
  allWithInput (range.comp hk) (allWithInput (range.comp (hs.comp (fst encIn encUnary))) hf)

private theorem allRange3 {γ : Type} {encIn : γ ↪ List Bool} {k s : γ → ℕ}
    {f : γ → ℕ → ℕ → ℕ → Bool}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hf :
      let enc3 := encPair (encPair (encPair encIn encUnary) encUnary) encUnary
      ComputableInPolyTime (fun t : ((γ × ℕ) × ℕ) × ℕ => t.1.1.1) enc3 encIn →
      ComputableInPolyTime (fun t : ((γ × ℕ) × ℕ) × ℕ => t.1.1.2) enc3 encUnary →
      ComputableInPolyTime (fun t : ((γ × ℕ) × ℕ) × ℕ => t.1.2) enc3 encUnary →
      ComputableInPolyTime (fun t : ((γ × ℕ) × ℕ) × ℕ => t.2) enc3 encUnary →
      ComputableInPolyTime (fun t : ((γ × ℕ) × ℕ) × ℕ => f t.1.1.1 t.1.1.2 t.1.2 t.2)
        enc3 encBool) :
    ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        (List.range (s x)).all fun j => f x r i j)
      encIn encBool := by
  have hqi := fst (encPair (encPair encIn encUnary) encUnary) encUnary
  have hj := snd (encPair (encPair encIn encUnary) encUnary) encUnary
  have hq' := (fst (encPair encIn encUnary) encUnary).comp hqi
  have hi' := (snd (encPair encIn encUnary) encUnary).comp hqi
  have hx' := (fst encIn encUnary).comp hq'
  have hr' := (snd encIn encUnary).comp hq'
  exact allRange2 hk hs (allWithInput (range.comp (hs.comp ((fst encIn encUnary).comp
    (fst (encPair encIn encUnary) encUnary)))) (hf hx' hr' hi' hj))

theorem computableInPolyTime_isBaseCode {γ : Type} {encIn : γ ↪ List Bool}
    {G : γ → Graph} {anc : γ → List ℕ} {k d s p : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encGraph)
    (hanc : ComputableInPolyTime anc encIn (encList encUnary))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => isBaseCode (G x) (anc x) (k x) (d x) (s x) (p x))
      encIn encBool := by
  unfold isBaseCode
  have h1 := computableInPolyTime_isValidCode hk hd hs hp
  have h2 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        !(hasIntBit (k x) (d x) (p x) r i)) encIn encBool := by
    refine allRange2 hk hs ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hi := snd (encPair encIn encUnary) encUnary
    have hx' := (fst encIn encUnary).comp hq
    have hr' := (snd encIn encUnary).comp hq
    exact bool_not.comp (computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hp.comp hx')
      hr' hi)
  have h3 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r =>
        let base : List Bool := (List.range (s x)).flatMap fun a =>
          (List.range (s x)).map fun b =>
            colLeBit (d x) (p x) r a && colLeBit (d x) (p x) r b &&
              (a == b || (G x).adjBool ((G x).distinctVertices.getD ((anc x).getD a 0) 0)
                ((G x).distinctVertices.getD ((anc x).getD b 0) 0))
        let cl := computeClosure (s x) base
        (List.range (s x)).all fun i => (List.range (s x)).all fun j =>
          reachBit (k x) (d x) (p x) r i j == cl.getD (i * s x + j) false) encIn encBool := by
    refine allWithInput (range.comp hk) ?_
    have hx := fst encIn encUnary; have hr := snd encIn encUnary
    have hbase : ComputableInPolyTime
        (fun q : γ × ℕ => (List.range (s q.1)).flatMap fun a =>
          (List.range (s q.1)).map fun b =>
            colLeBit (d q.1) (p q.1) q.2 a && colLeBit (d q.1) (p q.1) q.2 b &&
              (a == b || (G q.1).adjBool ((G q.1).distinctVertices.getD ((anc q.1).getD a 0) 0)
                ((G q.1).distinctVertices.getD ((anc q.1).getD b 0) 0)))
        (encPair encIn encUnary) encBits := by
      refine (bits_encList_polyTime encBool).2.comp (flatMapWithInput (range.comp (hs.comp hx)) ?_)
      have hq := fst (encPair encIn encUnary) encUnary
      have ha := snd (encPair encIn encUnary) encUnary
      refine mapWithInput (range.comp (hs.comp (hx.comp hq))) ?_
      have hqa := fst (encPair (encPair encIn encUnary) encUnary) encUnary
      have hb := snd (encPair (encPair encIn encUnary) encUnary) encUnary
      have hq' := hq.comp hqa; have hx' := hx.comp hq'
      have hr' := hr.comp hq'; have ha' := ha.comp hqa
      have hc1 := computableInPolyTime_colLeBit (hd.comp hx') (hp.comp hx') hr' ha'
      have hc2 := computableInPolyTime_colLeBit (hd.comp hx') (hp.comp hx') hr' hb
      have hV := Graph.computableInPolyTime_distinctVertices.comp (hG.comp hx')
      have hia := (listGetD (encA := encUnary) 0).comp ((hanc.comp hx').prod ha')
      have hib := (listGetD (encA := encUnary) 0).comp ((hanc.comp hx').prod hb)
      have hva := (listGetD (encA := encNat) 0).comp (hV.prod hia)
      have hvb := (listGetD (encA := encNat) 0).comp (hV.prod hib)
      have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hx') hva hvb
      exact bool_and.comp ((bool_and.comp (hc1.prod hc2)).prod
        (bool_or.comp ((unary_beq ha' hb).prod hadj)))
    have hcl := computableInPolyTime_computeClosure (hs.comp hx) hbase
    refine allRange2 (hs.comp hx) (hs.comp hx) ?_
    have hqi := fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have hj := snd (encPair (encPair encIn encUnary) encUnary) encUnary
    have hq' := (fst (encPair encIn encUnary) encUnary).comp hqi
    have hi' := (snd (encPair encIn encUnary) encUnary).comp hqi
    have hx' := hx.comp hq'
    have hlhs := computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hp.comp hx')
      (hr.comp hq') hi' hj
    have hrhs := bitsGetDWithInput (hcl.comp hq')
      (unary_add' (unary_mul' hi' (hs.comp hx')) hj) false
    exact ComputableInPolyTime.beq hlhs hrhs
  have h4 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        (List.range (s x)).all fun j =>
          (i == j) || !(colBit (d x) (p x) r i && colBit (d x) (p x) r j) ||
            !(reachBit (k x) (d x) (p x) r i j)) encIn encBool := by
    refine allRange3 hk hs fun hx' hr' hi' hj => ?_
    have hci := computableInPolyTime_colBit (hd.comp hx') (hp.comp hx') hr' hi'
    have hcj := computableInPolyTime_colBit (hd.comp hx') (hp.comp hx') hr' hj
    have hrij := computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hp.comp hx') hr' hi' hj
    exact bool_or.comp
      ((bool_or.comp ((unary_beq hi' hj).prod (bool_not.comp (bool_and.comp (hci.prod hcj))))).prod
        (bool_not.comp hrij))
  exact bool_and.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)

theorem computableInPolyTime_isForgetCode {γ : Type} {encIn : γ ↪ List Bool}
    {k d s pChild pPar : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hpC : ComputableInPolyTime pChild encIn encUnary)
    (hpP : ComputableInPolyTime pPar encIn encUnary) :
    ComputableInPolyTime (fun x => isForgetCode (k x) (d x) (s x) (pChild x) (pPar x))
      encIn encBool := by
  unfold isForgetCode
  have h1 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        colBit (d x) (pPar x) r i == colBit (d x) (pChild x) r i) encIn encBool := by
    refine allRange2 hk hs ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hi := snd (encPair encIn encUnary) encUnary
    have hx' := (fst encIn encUnary).comp hq; have hr' := (snd encIn encUnary).comp hq
    exact ComputableInPolyTime.beq
      (computableInPolyTime_colBit (hd.comp hx') (hpP.comp hx') hr' hi)
      (computableInPolyTime_colBit (hd.comp hx') (hpC.comp hx') hr' hi)
  have h2 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        (List.range (s x)).all fun j =>
          reachBit (k x) (d x) (pPar x) r i j == reachBit (k x) (d x) (pChild x) r i j)
      encIn encBool := by
    refine allRange3 hk hs fun hx' hr' hi' hj => ?_
    exact ComputableInPolyTime.beq
      (computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hpP.comp hx') hr' hi' hj)
      (computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hpC.comp hx') hr' hi' hj)
  have h3 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        hasIntBit (k x) (d x) (pPar x) r i ==
          (hasIntBit (k x) (d x) (pChild x) r i ||
            (colBit (d x) (pChild x) r (s x) && reachBit (k x) (d x) (pChild x) r i (s x))))
      encIn encBool := by
    refine allRange2 hk hs ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hi := snd (encPair encIn encUnary) encUnary
    have hx' := (fst encIn encUnary).comp hq; have hr' := (snd encIn encUnary).comp hq
    have hlhs := computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hpP.comp hx') hr' hi
    have hhC := computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hpC.comp hx') hr' hi
    have hcC := computableInPolyTime_colBit (hd.comp hx') (hpC.comp hx') hr' (hs.comp hx')
    have hrC := computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hpC.comp hx') hr' hi
      (hs.comp hx')
    exact ComputableInPolyTime.beq hlhs (bool_or.comp (hhC.prod (bool_and.comp (hcC.prod hrC))))
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)

theorem computableInPolyTime_isJoinCode {γ : Type} {encIn : γ ↪ List Bool}
    {k d s p₁ p₂ pOut : γ → ℕ}
    (hk : ComputableInPolyTime k encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary)
    (hs : ComputableInPolyTime s encIn encUnary)
    (hp₁ : ComputableInPolyTime p₁ encIn encUnary)
    (hp₂ : ComputableInPolyTime p₂ encIn encUnary)
    (hpOut : ComputableInPolyTime pOut encIn encUnary) :
    ComputableInPolyTime (fun x => isJoinCode (k x) (d x) (s x) (p₁ x) (p₂ x) (pOut x))
      encIn encBool := by
  unfold isJoinCode
  have h1 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        (colBit (d x) (p₁ x) r i == colBit (d x) (p₂ x) r i) &&
          (colBit (d x) (pOut x) r i == colBit (d x) (p₁ x) r i)) encIn encBool := by
    refine allRange2 hk hs ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hi := snd (encPair encIn encUnary) encUnary
    have hx' := (fst encIn encUnary).comp hq; have hr' := (snd encIn encUnary).comp hq
    have hc1 := computableInPolyTime_colBit (hd.comp hx') (hp₁.comp hx') hr' hi
    have hc2 := computableInPolyTime_colBit (hd.comp hx') (hp₂.comp hx') hr' hi
    have hcO := computableInPolyTime_colBit (hd.comp hx') (hpOut.comp hx') hr' hi
    exact bool_and.comp
      ((ComputableInPolyTime.beq hc1 hc2).prod (ComputableInPolyTime.beq hcO hc1))
  have h2 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r =>
        let base : List Bool := (List.range (s x)).flatMap fun a =>
          (List.range (s x)).map fun b =>
            reachBit (k x) (d x) (p₁ x) r a b || reachBit (k x) (d x) (p₂ x) r a b
        let cl := computeClosure (s x) base
        (List.range (s x)).all fun i => (List.range (s x)).all fun j =>
          reachBit (k x) (d x) (pOut x) r i j == cl.getD (i * s x + j) false) encIn encBool := by
    refine allWithInput (range.comp hk) ?_
    have hx := fst encIn encUnary; have hr := snd encIn encUnary
    have hbase : ComputableInPolyTime
        (fun q : γ × ℕ => (List.range (s q.1)).flatMap fun a =>
          (List.range (s q.1)).map fun b =>
            reachBit (k q.1) (d q.1) (p₁ q.1) q.2 a b || reachBit (k q.1) (d q.1) (p₂ q.1) q.2 a b)
        (encPair encIn encUnary) encBits := by
      refine (bits_encList_polyTime encBool).2.comp (flatMapWithInput (range.comp (hs.comp hx)) ?_)
      have hq := fst (encPair encIn encUnary) encUnary
      have ha := snd (encPair encIn encUnary) encUnary
      refine mapWithInput (range.comp (hs.comp (hx.comp hq))) ?_
      have hqa := fst (encPair (encPair encIn encUnary) encUnary) encUnary
      have hb := snd (encPair (encPair encIn encUnary) encUnary) encUnary
      have hq' := hq.comp hqa; have hx' := hx.comp hq'
      have hr' := hr.comp hq'; have ha' := ha.comp hqa
      exact bool_or.comp
        ((computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hp₁.comp hx') hr' ha' hb).prod
          (computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hp₂.comp hx') hr' ha' hb))
    have hcl := computableInPolyTime_computeClosure (hs.comp hx) hbase
    refine allRange2 (hs.comp hx) (hs.comp hx) ?_
    have hqi := fst (encPair (encPair encIn encUnary) encUnary) encUnary
    have hj := snd (encPair (encPair encIn encUnary) encUnary) encUnary
    have hq' := (fst (encPair encIn encUnary) encUnary).comp hqi
    have hi' := (snd (encPair encIn encUnary) encUnary).comp hqi
    have hx' := hx.comp hq'
    have hlhs := computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hpOut.comp hx')
      (hr.comp hq') hi' hj
    have hrhs := bitsGetDWithInput (hcl.comp hq')
      (unary_add' (unary_mul' hi' (hs.comp hx')) hj) false
    exact ComputableInPolyTime.beq hlhs hrhs
  have h3 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        hasIntBit (k x) (d x) (pOut x) r i ==
          (List.range (s x)).any fun j =>
            reachBit (k x) (d x) (pOut x) r i j &&
              (hasIntBit (k x) (d x) (p₁ x) r j || hasIntBit (k x) (d x) (p₂ x) r j))
      encIn encBool := by
    refine allRange2 hk hs ?_
    have hq := fst (encPair encIn encUnary) encUnary
    have hi := snd (encPair encIn encUnary) encUnary
    have hx' := (fst encIn encUnary).comp hq; have hr' := (snd encIn encUnary).comp hq
    have hlhs := computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hpOut.comp hx') hr' hi
    have hrhs : ComputableInPolyTime
        (fun z : (γ × ℕ) × ℕ => (List.range (s z.1.1)).any fun j =>
          reachBit (k z.1.1) (d z.1.1) (pOut z.1.1) z.1.2 z.2 j &&
            (hasIntBit (k z.1.1) (d z.1.1) (p₁ z.1.1) z.1.2 j ||
              hasIntBit (k z.1.1) (d z.1.1) (p₂ z.1.1) z.1.2 j))
        (encPair (encPair encIn encUnary) encUnary) encBool := by
      refine anyWithInput (range.comp (hs.comp hx')) ?_
      have hqi := fst (encPair (encPair encIn encUnary) encUnary) encUnary
      have hj := snd (encPair (encPair encIn encUnary) encUnary) encUnary
      have hx'' := hx'.comp hqi; have hr'' := hr'.comp hqi
      have hi'' := hi.comp hqi
      have hro := computableInPolyTime_reachBit (hk.comp hx'') (hd.comp hx'') (hpOut.comp hx'')
        hr'' hi'' hj
      have hh1 := computableInPolyTime_hasIntBit (hk.comp hx'') (hd.comp hx'') (hp₁.comp hx'')
        hr'' hj
      have hh2 := computableInPolyTime_hasIntBit (hk.comp hx'') (hd.comp hx'') (hp₂.comp hx'')
        hr'' hj
      exact bool_and.comp (hro.prod (bool_or.comp (hh1.prod hh2)))
    exact ComputableInPolyTime.beq hlhs hrhs
  have h4 : ComputableInPolyTime
      (fun x => (List.range (k x)).all fun r => (List.range (s x)).all fun i =>
        (List.range (s x)).all fun j =>
          !(reachBit (k x) (d x) (pOut x) r i j) ||
            (((i == j) || !(colBit (d x) (p₁ x) r i) || !(colBit (d x) (p₁ x) r j)) &&
             (!(colBit (d x) (p₁ x) r i) || !(hasIntBit (k x) (d x) (p₁ x) r j)) &&
             (!(colBit (d x) (p₁ x) r i) || !(hasIntBit (k x) (d x) (p₂ x) r j)) &&
             (!(hasIntBit (k x) (d x) (p₁ x) r i) || !(hasIntBit (k x) (d x) (p₂ x) r j)) &&
             (!(hasIntBit (k x) (d x) (p₁ x) r i) || !(hasIntBit (k x) (d x) (p₁ x) r j) ||
               reachBit (k x) (d x) (p₁ x) r i j) &&
             (!(hasIntBit (k x) (d x) (p₂ x) r i) || !(hasIntBit (k x) (d x) (p₂ x) r j) ||
               reachBit (k x) (d x) (p₂ x) r i j))) encIn encBool := by
    refine allRange3 hk hs fun hx' hr' hi' hj => ?_
    have hro := computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hpOut.comp hx')
      hr' hi' hj
    have hr1 := computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hp₁.comp hx') hr' hi' hj
    have hr2 := computableInPolyTime_reachBit (hk.comp hx') (hd.comp hx') (hp₂.comp hx') hr' hi' hj
    have hci := computableInPolyTime_colBit (hd.comp hx') (hp₁.comp hx') hr' hi'
    have hcj := computableInPolyTime_colBit (hd.comp hx') (hp₁.comp hx') hr' hj
    have hh1i := computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hp₁.comp hx') hr' hi'
    have hh1j := computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hp₁.comp hx') hr' hj
    have hh2i := computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hp₂.comp hx') hr' hi'
    have hh2j := computableInPolyTime_hasIntBit (hk.comp hx') (hd.comp hx') (hp₂.comp hx') hr' hj
    have nc_i := bool_not.comp hci; have nc_j := bool_not.comp hcj
    have nh1i := bool_not.comp hh1i; have nh1j := bool_not.comp hh1j
    have nh2i := bool_not.comp hh2i; have nh2j := bool_not.comp hh2j
    have c1 := bool_or.comp ((bool_or.comp ((unary_beq hi' hj).prod nc_i)).prod nc_j)
    have c2 := bool_or.comp (nc_i.prod nh1j)
    have c3 := bool_or.comp (nc_i.prod nh2j)
    have c4 := bool_or.comp (nh1i.prod nh2j)
    have c5 := bool_or.comp ((bool_or.comp (nh1i.prod nh1j)).prod hr1)
    have c6 := bool_or.comp ((bool_or.comp (nh2i.prod nh2j)).prod hr2)
    have hall := bool_and.comp ((bool_and.comp ((bool_and.comp ((bool_and.comp
      ((bool_and.comp (c1.prod c2)).prod c3)).prod c4)).prod c5)).prod c6)
    exact bool_or.comp ((bool_not.comp hro).prod hall)
  exact bool_and.comp ((bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)).prod h4)

end Papers.arxiv_2510_18584
