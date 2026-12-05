module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Fischer, Marvin Künnemann, Mirza
   Redžić, Julian Stieß, "The Role of Regularity in (Hyper-)Clique Detection and Implications
   for Optimizing Boolean CSPs", arXiv:2505.17314, https://arxiv.org/abs/2505.17314, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2025.78. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17314.CSPAlgLinearComb

import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Subset Tuple Encoding and Register Selection-Sort Combinators

Provides self-contained base-`B` tuple encoding/decoding (`padBaseCode`, `decodeBaseVec`,
`padHornerCode`, `padDecodeCode`), canonical sentinel-padded `k`-tuples (`canonPadTuple`,
`canonSubsetAddr`), and zero-`Fits` register selection-sort + adjacent deduplication
(`sortRegsCode`, `canonizeRegsCode`) for the `O(m + n^k)` algorithm of Theorem 4.3(3).
-/

public section

namespace Papers.arxiv_2505_17314

open Cslib Cslib.WordRAM Finset PaperLib

/-! ### 1. Self-Contained Base-`B` Tuple Encoding and Canonical Sentinel-Padded Subsets -/

/-- Little-endian base-`B` encoding `∑_{i < m} f i * B^i` of a tuple `f : Fin m → ℕ`. -/
@[expose] def padBaseCode (B : ℕ) : ∀ {m : ℕ}, (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + B * padBaseCode B (fun i ↦ f i.succ)

/-- `padBaseCode B` on an empty tuple is `0`. -/
@[simp] theorem padBaseCode_zero (B : ℕ) (f : Fin 0 → ℕ) : padBaseCode B f = 0 := rfl

/-- Step recurrence for `padBaseCode B` on `Fin (m + 1) → ℕ`. -/
@[simp] theorem padBaseCode_succ (B : ℕ) {m : ℕ} (f : Fin (m + 1) → ℕ) :
    padBaseCode B f = f 0 + B * padBaseCode B (fun i ↦ f i.succ) := rfl

/-- Little-endian base-`B` decoding of `c : ℕ` into `Fin m → ℕ`. -/
@[expose] def decodeBaseVec (B : ℕ) : ∀ (m : ℕ), ℕ → Fin m → ℕ
  | 0, _, i => Fin.elim0 i
  | m + 1, c, i =>
    Fin.cases (c % B) (fun j ↦ decodeBaseVec B m (c / B) j) i

/-- `padBaseCode B f < B ^ m` whenever `∀ i, f i < B`. -/
theorem padBaseCode_lt_pow {B : ℕ} :
    ∀ {m : ℕ} (f : Fin m → ℕ), (∀ i : Fin m, f i < B) → padBaseCode B f < B ^ m
  | 0, _, _ => by simp [padBaseCode]
  | m + 1, f, hf => by
    have h0 := hf 0
    have hih := padBaseCode_lt_pow (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    dsimp only [padBaseCode]
    rw [pow_succ']
    calc f 0 + B * padBaseCode B (fun i ↦ f i.succ)
        < B + B * padBaseCode B (fun i ↦ f i.succ) := Nat.add_lt_add_right h0 _
      _ = B * (padBaseCode B (fun i ↦ f i.succ) + 1) := by ring
      _ ≤ B * B ^ m := Nat.mul_le_mul_left B (Nat.succ_le_of_lt hih)

/-- Every decoded digit satisfies `decodeBaseVec B m c i < B` when `0 < B`. -/
theorem decodeBaseVec_lt {B : ℕ} (hB : 0 < B) :
    ∀ (m c : ℕ) (i : Fin m), decodeBaseVec B m c i < B
  | 0, _, i => Fin.elim0 i
  | m + 1, c, i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp [decodeBaseVec, Nat.mod_lt c hB]
    · simp [decodeBaseVec, decodeBaseVec_lt hB m (c / B) j]

/-- Left inverse `decodeBaseVec B m (padBaseCode B f) = f` when `∀ i, f i < B`. -/
theorem decodeBaseVec_padBaseCode {B : ℕ} :
    ∀ {m : ℕ} (f : Fin m → ℕ), (∀ i : Fin m, f i < B) →
      decodeBaseVec B m (padBaseCode B f) = f
  | 0, f, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, f, hf => by
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    have hih := decodeBaseVec_padBaseCode (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    funext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · dsimp only [decodeBaseVec, padBaseCode, Fin.cases_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · dsimp only [decodeBaseVec, padBaseCode, Fin.cases_succ]
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), Nat.zero_add, hih]

/-- Injectivity of `padBaseCode B` on `[0, B)^m`. -/
theorem padBaseCode_injective {B m : ℕ} {f₁ f₂ : Fin m → ℕ}
    (hf₁ : ∀ i, f₁ i < B) (hf₂ : ∀ i, f₂ i < B)
    (hEq : padBaseCode B f₁ = padBaseCode B f₂) : f₁ = f₂ := by
  rw [← decodeBaseVec_padBaseCode f₁ hf₁, hEq, decodeBaseVec_padBaseCode f₂ hf₂]

/-- Specification of the unique sorted sentinel-padded `k`-tuple representing `U : Finset (Fin n)`
(`U.card ≤ k`). -/
@[expose] def IsCanonPadTuple {n k : ℕ} (U : Finset (Fin n)) (z : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, z i ≤ n) ∧
  (∀ i j : Fin k, i < j → z i ≤ z j) ∧
  (∀ i j : Fin k, i < j → z i < n → z i < z j) ∧
  (∀ u : Fin n, u ∈ U ↔ ∃ i : Fin k, z i = u.val)

/-- Uniqueness of `IsCanonPadTuple U`. -/
theorem IsCanonPadTuple.unique {n k : ℕ} {U : Finset (Fin n)} {z₁ z₂ : Fin k → ℕ}
    (h₁ : IsCanonPadTuple U z₁) (h₂ : IsCanonPadTuple U z₂) : z₁ = z₂ := by
  have hprefix : ∀ (s : ℕ), s ≤ k → ∀ (i : Fin k), i.val < s → z₁ i = z₂ i := by
    intro s
    induction s with
    | zero => intro _ _ hi; omega
    | succ s ih =>
      intro hs i hi
      by_cases hlt : i.val < s
      · exact ih (Nat.le_of_succ_le hs) i hlt
      · have his : i.val = s := by omega
        by_contra hne
        have hwlog : ∀ (a b : Fin k → ℕ),
            IsCanonPadTuple U a → IsCanonPadTuple U b →
            (∀ j : Fin k, j.val < s → a j = b j) →
            a i < b i → False := by
          intro a b ha hb hprev hab
          have hai_lt : a i < n := lt_of_lt_of_le hab (hb.1 i)
          let u : Fin n := ⟨a i, hai_lt⟩
          have huU : u ∈ U := (ha.2.2.2 u).mpr ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := (hb.2.2.2 u).mp huU
          dsimp only [u] at hj
          rcases lt_trichotomy j i with hji | rfl | hij
          · have hjs : j.val < s := by have := Fin.lt_def.mp hji; omega
            have haj : a j = a i := (hprev j hjs).trans hj
            exact absurd (ha.2.2.1 j i hji (haj ▸ hai_lt)) (by rw [haj]; exact lt_irrefl _)
          · omega
          · have hle := hb.2.1 i j hij
            omega
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact hwlog z₁ z₂ h₁ h₂ (ih (Nat.le_of_succ_le hs)) h12
        · exact hwlog z₂ z₁ h₂ h₁ (fun j hj ↦ (ih (Nat.le_of_succ_le hs) j hj).symm) h21
  funext i
  exact hprefix k le_rfl i i.isLt

/-- Explicit canonical sentinel-padded `k`-tuple of `U : Finset (Fin n)` via `U.sort (· ≤ ·)`. -/
@[expose] def canonPadTuple {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : Fin k → ℕ :=
  let L := (U.sort (· ≤ ·)).map Fin.val
  fun i ↦ L.getD i.val n

/-- Coordinate formula for `canonPadTuple k U`. -/
theorem canonPadTuple_eq {n : ℕ} (k : ℕ) (U : Finset (Fin n)) :
    canonPadTuple k U = fun i ↦ ((U.sort (· ≤ ·)).map Fin.val).getD i.val n := rfl

/-- `canonPadTuple k U` satisfies `IsCanonPadTuple U` whenever `U.card ≤ k`. -/
theorem isCanonPadTuple_canonPadTuple {n k : ℕ} {U : Finset (Fin n)} (hU : U.card ≤ k) :
    IsCanonPadTuple U (canonPadTuple k U) := by
  let S := U.sort (· ≤ ·)
  let L := S.map Fin.val
  have hS_len : S.length = U.card := Finset.length_sort (· ≤ ·)
  have hL_len : L.length = U.card := by simp [L, hS_len]
  have hS_pw : S.Pairwise (· < ·) := by
    have hle : S.Pairwise (· ≤ ·) := U.pairwise_sort (· ≤ ·)
    have hnd : S.Pairwise (· ≠ ·) := U.sort_nodup (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro a b ha hb hab
    exact lt_of_le_of_ne (hle a b ha hb hab) (hnd a b ha hb hab)
  have hL_pw : L.Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hS_pw.imp fun {x y} h ↦ Fin.lt_def.mp h
  have hget : ∀ (i : Fin k),
      (∀ _hlt : i.val < U.card, canonPadTuple k U i = (S[i.val]'(by omega)).val ∧
        (S[i.val]'(by omega)).val < n) ∧
      (U.card ≤ i.val → canonPadTuple k U i = n) := fun i ↦ by
    refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
    · have hL_lt : i.val < L.length := by omega
      have hEq : canonPadTuple k U i = L[i.val]'hL_lt := by
        dsimp only [canonPadTuple, L, S]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL_lt, Option.getD_some]
      rw [hEq]
      simp [L]
    · have hL_ge : L.length ≤ i.val := by omega
      dsimp only [canonPadTuple, L, S]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hL_ge, Option.getD_none]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij hlt_n ↦ ?_, fun u ↦ ?_⟩
  · by_cases hi : i.val < U.card
    · exact ((hget i).1 hi).1 ▸ Nat.le_of_lt ((hget i).1 hi).2
    · exact ((hget i).2 (Nat.le_of_not_lt hi)).le
  · by_cases hj : j.val < U.card
    · have hi : i.val < U.card := lt_trans (Fin.lt_def.mp hij) hj
      rw [((hget i).1 hi).1, ((hget j).1 hj).1]
      have hpw := List.pairwise_iff_getElem.mp hL_pw i.val j.val
        (by omega) (by omega) (Fin.lt_def.mp hij)
      simp only [L, List.getElem_map] at hpw
      exact Nat.le_of_lt hpw
    · rw [((hget j).2 (Nat.le_of_not_lt hj))]
      by_cases hi : i.val < U.card
      · exact ((hget i).1 hi).1 ▸ Nat.le_of_lt ((hget i).1 hi).2
      · exact ((hget i).2 (Nat.le_of_not_lt hi)).le
  · have hi : i.val < U.card := by
      by_contra hnot
      rw [((hget i).2 (Nat.le_of_not_lt hnot))] at hlt_n
      exact Nat.lt_irrefl n hlt_n
    by_cases hj : j.val < U.card
    · rw [((hget i).1 hi).1, ((hget j).1 hj).1]
      have hpw := List.pairwise_iff_getElem.mp hL_pw i.val j.val
        (by omega) (by omega) (Fin.lt_def.mp hij)
      simpa only [L, List.getElem_map] using hpw
    · rw [((hget i).1 hi).1, ((hget j).2 (Nat.le_of_not_lt hj))]
      exact ((hget i).1 hi).2
  · constructor
    · intro hu
      have hm : u ∈ S := (Finset.mem_sort (· ≤ ·)).mpr hu
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hm
      have hidx_k : idx < k := by omega
      refine ⟨⟨idx, hidx_k⟩, ?_⟩
      rw [((hget ⟨idx, hidx_k⟩).1 (by dsimp; omega)).1, hEq]
    · rintro ⟨i, hi_eq⟩
      by_cases hi : i.val < U.card
      · rw [((hget i).1 hi).1] at hi_eq
        have hu_eq : S[i.val]'(by omega) = u := Fin.ext hi_eq
        rw [← hu_eq, ← Finset.mem_sort (· ≤ ·)]
        exact List.getElem_mem _
      · exfalso
        rw [((hget i).2 (Nat.le_of_not_lt hi))] at hi_eq
        exact Nat.ne_of_lt u.isLt hi_eq.symm

/-- Canonical base-`(n + 1)` address `∈ [0, (n + 1)^k)` of `U : Finset (Fin n)` (`U.card ≤ k`). -/
@[expose] def canonSubsetAddr {n : ℕ} (k : ℕ) (U : Finset (Fin n)) : ℕ :=
  padBaseCode (n + 1) (canonPadTuple k U)

/-- Expansion of `canonSubsetAddr k U` via `padBaseCode (n + 1)`. -/
theorem canonSubsetAddr_eq {n : ℕ} (k : ℕ) (U : Finset (Fin n)) :
    canonSubsetAddr k U = padBaseCode (n + 1) (canonPadTuple k U) := rfl

/-- `canonSubsetAddr k U < (n + 1) ^ k` for all `U : Finset (Fin n)` with `U.card ≤ k`. -/
theorem canonSubsetAddr_lt_pow {n k : ℕ} {U : Finset (Fin n)} (hU : U.card ≤ k) :
    canonSubsetAddr k U < (n + 1) ^ k :=
  padBaseCode_lt_pow _ fun i ↦ Nat.lt_succ_of_le ((isCanonPadTuple_canonPadTuple hU).1 i)

/-- Injectivity of `canonSubsetAddr k` on `{U : Finset (Fin n) | U.card ≤ k}`. -/
theorem canonSubsetAddr_injective {n k : ℕ} {U₁ U₂ : Finset (Fin n)}
    (h₁ : U₁.card ≤ k) (h₂ : U₂.card ≤ k)
    (hEq : canonSubsetAddr k U₁ = canonSubsetAddr k U₂) : U₁ = U₂ := by
  have hc₁ := isCanonPadTuple_canonPadTuple (k := k) h₁
  have hc₂ := isCanonPadTuple_canonPadTuple (k := k) h₂
  have hfn : canonPadTuple k U₁ = canonPadTuple k U₂ :=
    padBaseCode_injective
      (fun i ↦ Nat.lt_succ_of_le (hc₁.1 i))
      (fun i ↦ Nat.lt_succ_of_le (hc₂.1 i)) hEq
  ext u
  rw [hc₁.2.2.2 u, hfn, ← hc₂.2.2.2 u]

/-! ### 2. Register Selection-Sort, Deduplication, and Base-`B` Horner/Decode Combinators -/

/-- Compare-and-swap on two registers `rA` and `rB` using scratch `tmp` (zero `Fits` needed). -/
def cmpSwapRegsCode {R : ℕ} (rA rB tmp : Fin R) : Code .standard R :=
  .branch (.lt rB rA)
    (.seq (.op (.copy tmp rA)) (.seq (.op (.copy rA rB)) (.op (.copy rB tmp))))
    (.op (.copy tmp tmp))

private lemma exec_cmpSwapRegsCode {R w : ℕ} (rA rB tmp : Fin R)
    (hab : rA ≠ rB) (hat : rA ≠ tmp) (hbt : rB ≠ tmp) (x : Data R) :
    ∃ (y : Data R) (σ : Equiv.Perm (Fin R)),
      ExecWithin w (cmpSwapRegsCode rA rB tmp) x y 5 ∧
      y.mem = x.mem ∧
      (∀ r : Fin R, r ≠ rA → r ≠ rB → σ r = r) ∧
      (∀ r : Fin R, r ≠ tmp → y.regs r = x.regs (σ r)) ∧
      y.regs rA ≤ y.regs rB := by
  by_cases hlt : x.regs rB < x.regs rA
  · have hc : Cond.Holds (.lt rB rA) x := hlt
    let s1 := x.set tmp (x.regs rA)
    let s2 := s1.set rA (s1.regs rB)
    let y := s2.set rB (s2.regs tmp)
    have eBody : ExecWithin (B := .standard) w
        (.seq (.op (.copy tmp rA)) (.seq (.op (.copy rA rB)) (.op (.copy rB tmp)))) x y 3 :=
      (ExecWithin.copy (B := .standard)).seq
        ((ExecWithin.copy (B := .standard)).seq (ExecWithin.copy (B := .standard)))
    refine ⟨y, Equiv.swap rA rB,
      (alg_branch_pos hc eBody).mono (by decide), rfl,
      fun r hra hrb ↦ Equiv.swap_apply_of_ne_of_ne hra hrb,
      fun r hrt ↦ ?_,
      by
        have hyA : y.regs rA = x.regs rB := by
          simp [y, s2, s1, Function.update_of_ne hab, Function.update_of_ne hbt]
        have hyB : y.regs rB = x.regs rA := by
          simp [y, s2, s1, Function.update_of_ne hat.symm]
        rw [hyA, hyB]; exact hlt.le⟩
    by_cases hra : r = rA
    · subst hra
      simp [y, s2, s1, Function.update_of_ne hab, Function.update_of_ne hbt]
    · by_cases hrb : r = rB
      · subst hrb
        simp [y, s2, s1, Function.update_of_ne hat.symm]
      · simp [y, s2, s1, Function.update_of_ne hra, Function.update_of_ne hrb,
          Function.update_of_ne hrt, Equiv.swap_apply_of_ne_of_ne hra hrb]
  · have hc : ¬Cond.Holds (.lt rB rA) x := hlt
    let y := x.set tmp (x.regs tmp)
    refine ⟨y, Equiv.refl _,
      (alg_branch_neg hc (ExecWithin.copy : ExecWithin w _ x y 1)).mono (by decide), rfl,
      fun _ _ _ ↦ rfl,
      fun r hrt ↦ by simp [y, Function.update_of_ne hrt],
      by simp [y, Function.update_of_ne hat, Function.update_of_ne hbt]; omega⟩

/-- Inner pass placing the minimum of `wReg i .. wReg (m - 1)` into `wReg i`. -/
def minToPosCode {R k : ℕ} (wReg : Fin k → Fin R) (tmp : Fin R) (i : ℕ) :
    ℕ → Code .standard R
  | 0 => .op (.copy tmp tmp)
  | j + 1 =>
    if h : i < j ∧ j < k then
      .seq (minToPosCode wReg tmp i j)
        (cmpSwapRegsCode (wReg ⟨i, lt_trans h.1 h.2⟩) (wReg ⟨j, h.2⟩) tmp)
    else
      minToPosCode wReg tmp i j

private lemma exec_minToPosCode {R k w : ℕ} (wReg : Fin k → Fin R) (tmp : Fin R)
    (hw_inj : Function.Injective wReg) (hw_tmp : ∀ a : Fin k, wReg a ≠ tmp)
    (i : ℕ) (hi : i < k) :
    ∀ (m : ℕ), i < m → m ≤ k → ∀ (x : Data R),
      ∃ (y : Data R) (σ : Equiv.Perm (Fin k)),
        ExecWithin w (minToPosCode wReg tmp i m) x y (5 * m + 1) ∧
        y.mem = x.mem ∧
        (∀ a : Fin k, a.val < i ∨ m ≤ a.val → σ a = a) ∧
        (∀ a : Fin k, y.regs (wReg a) = x.regs (wReg (σ a))) ∧
        (∀ a : Fin k, i ≤ a.val → a.val < m → y.regs (wReg ⟨i, hi⟩) ≤ y.regs (wReg a)) ∧
        ∀ r : Fin R, r ≠ tmp → (∀ a : Fin k, r ≠ wReg a) → y.regs r = x.regs r := by
  intro m
  induction m with
  | zero => intro him; omega
  | succ j ih =>
    intro hij hjk x
    by_cases h_eq : i = j
    · subst j
      have hcode_eq : ∀ s ≤ i + 1, minToPosCode wReg tmp i s = .op (.copy tmp tmp) := by
        intro s
        induction s with
        | zero => intro _; rfl
        | succ s' ihs =>
          intro hs'
          have hn : ¬(i < s' ∧ s' < k) := by omega
          simp only [minToPosCode, hn, ↓reduceDIte]
          exact ihs (by omega)
      rw [hcode_eq (i + 1) le_rfl]
      let y := x.set tmp (x.regs tmp)
      refine ⟨y, Equiv.refl _, (ExecWithin.copy (B := .standard)).mono (by omega), rfl,
        fun _ _ ↦ rfl,
        fun a ↦ by simp [y, Function.update_of_ne (hw_tmp a)],
        fun a ha1 ha2 ↦ by
          have ha_eq : a = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
          subst ha_eq; exact le_rfl,
        fun r hrt _ ↦ by simp [y, Function.update_of_ne hrt]⟩
    · have hij' : i < j := by omega
      have hj_lt : j < k := Nat.lt_of_succ_le hjk
      have hcond : i < j ∧ j < k := ⟨hij', hj_lt⟩
      simp only [minToPosCode, hcond]
      obtain ⟨z, σ₁, ez, hz_mem, hσ₁_fix, hz_w, hz_min, hz_other⟩ :=
        ih hij' (Nat.le_of_lt hj_lt) x
      let iF : Fin k := ⟨i, hi⟩
      let jF : Fin k := ⟨j, hj_lt⟩
      have hij_ne : wReg iF ≠ wReg jF := fun h ↦ by
        have := congrArg Fin.val (hw_inj h); dsimp [iF, jF] at this; omega
      obtain ⟨y, τ, ey, hy_mem, hτ_fix, hy_regs, hy_le⟩ :=
        exec_cmpSwapRegsCode (w := w) (wReg iF) (wReg jF) tmp hij_ne (hw_tmp iF) (hw_tmp jF) z
      by_cases hswap : τ (wReg iF) = wReg iF
      · have hτ_j : τ (wReg jF) = wReg jF := by
          by_contra hne_j
          by_cases hA : τ (wReg jF) = wReg iF
          · exact hij_ne (τ.injective (hswap.trans hA.symm))
          · exact hne_j (τ.injective ((hτ_fix (τ (wReg jF)) hA hne_j).trans (by simp)))
        have hyz_w : ∀ a : Fin k, y.regs (wReg a) = z.regs (wReg a) := fun a ↦ by
          rw [hy_regs (wReg a) (hw_tmp a)]
          by_cases hai : a = iF
          · subst hai; rw [hswap]
          · by_cases haj : a = jF
            · subst haj; rw [hτ_j]
            · rw [hτ_fix (wReg a) (fun h ↦ hai (hw_inj h)) (fun h ↦ haj (hw_inj h))]
        refine ⟨y, σ₁, (ez.seq ey).mono (by omega), hy_mem.trans hz_mem,
          fun a ha ↦ hσ₁_fix a (ha.imp id fun h ↦ Nat.le_trans (Nat.le_succ j) h),
          fun a ↦ (hyz_w a).trans (hz_w a),
          fun a ha1 ha2 ↦ ?_,
          fun r hrt hrw ↦ by
            rw [hy_regs r hrt, hτ_fix r (hrw iF) (hrw jF), hz_other r hrt hrw]⟩
        rw [hyz_w iF, hyz_w a]
        by_cases haj : a.val = j
        · have : a = jF := Fin.ext haj
          subst this
          have h1 := hy_le
          rwa [hyz_w iF, hyz_w jF] at h1
        · exact hz_min a ha1 (by omega)
      · have hτ_i : τ (wReg iF) = wReg jF := by
          by_contra hnot_j
          have himg := hτ_fix (τ (wReg iF)) hswap hnot_j
          exact hswap (τ.injective (himg.trans (by simp)))
        have hτ_j : τ (wReg jF) = wReg iF := by
          by_contra hnot_i
          have hnot_j : τ (wReg jF) ≠ wReg jF := fun h ↦ hij_ne (τ.injective (hτ_i.trans h.symm))
          have himg := hτ_fix (τ (wReg jF)) hnot_i hnot_j
          exact hnot_j (τ.injective (himg.trans (by simp)))
        let σ₂ := (Equiv.swap iF jF).trans σ₁
        have hyz_i : y.regs (wReg iF) = z.regs (wReg jF) := by
          rw [hy_regs (wReg iF) (hw_tmp iF), hτ_i]
        have hyz_j : y.regs (wReg jF) = z.regs (wReg iF) := by
          rw [hy_regs (wReg jF) (hw_tmp jF), hτ_j]
        refine ⟨y, σ₂, (ez.seq ey).mono (by omega), hy_mem.trans hz_mem,
          fun a ha ↦ ?_,
          fun a ↦ ?_,
          fun a ha1 ha2 ↦ ?_,
          fun r hrt hrw ↦ by
            rw [hy_regs r hrt, hτ_fix r (hrw iF) (hrw jF), hz_other r hrt hrw]⟩
        · have hne_i : a ≠ iF := fun h ↦ by subst h; dsimp [iF] at ha; omega
          have hne_j : a ≠ jF := fun h ↦ by subst h; dsimp [jF] at ha; omega
          dsimp only [σ₂, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
          exact hσ₁_fix a (ha.imp id fun h ↦ by omega)
        · dsimp only [σ₂, Equiv.trans_apply]
          by_cases hai : a = iF
          · subst hai; rw [Equiv.swap_apply_left, hyz_i, hz_w jF]
          · by_cases haj : a = jF
            · subst haj; rw [Equiv.swap_apply_right, hyz_j, hz_w iF]
            · rw [Equiv.swap_apply_of_ne_of_ne hai haj, hy_regs (wReg a) (hw_tmp a),
                hτ_fix (wReg a) (fun h ↦ hai (hw_inj h)) (fun h ↦ haj (hw_inj h)), hz_w a]
        · by_cases hai : a = iF
          · subst hai; exact le_rfl
          · by_cases haj : a = jF
            · subst haj; exact hy_le
            · have hlt_aj : a.val < j := by
                have h1 : a.val ≠ j := fun h ↦ haj (Fin.ext h)
                omega
              rw [hy_regs (wReg a) (hw_tmp a),
                hτ_fix (wReg a) (fun h ↦ hai (hw_inj h)) (fun h ↦ haj (hw_inj h))]
              have hzi_le_za := hz_min a ha1 hlt_aj
              have hyi_le_zi : y.regs (wReg iF) ≤ z.regs (wReg iF) := by
                rw [← hyz_j]; exact hy_le
              exact hyi_le_zi.trans hzi_le_za

/-- Selection-sort prefix on `wReg 0 .. wReg (k - 1)`. -/
def sortRegsPrefixCode {R k : ℕ} (wReg : Fin k → Fin R) (tmp : Fin R) :
    ℕ → Code .standard R
  | 0 => .op (.copy tmp tmp)
  | s + 1 =>
    if _hs : s < k then
      .seq (sortRegsPrefixCode wReg tmp s) (minToPosCode wReg tmp s k)
    else
      sortRegsPrefixCode wReg tmp s

/-- Full selection-sort on `k` registers `wReg : Fin k → Fin R`. -/
def sortRegsCode {R k : ℕ} (wReg : Fin k → Fin R) (tmp : Fin R) : Code .standard R :=
  sortRegsPrefixCode wReg tmp k

/-- Execution certificate for `sortRegsCode`. -/
theorem exec_sortRegsCode {R k w : ℕ} (wReg : Fin k → Fin R) (tmp : Fin R)
    (hw_inj : Function.Injective wReg) (hw_tmp : ∀ a : Fin k, wReg a ≠ tmp) (x : Data R) :
    ∃ (y : Data R) (σ : Equiv.Perm (Fin k)),
      ExecWithin w (sortRegsCode wReg tmp) x y (k * (5 * k + 1) + 1) ∧
      y.mem = x.mem ∧
      (∀ a : Fin k, y.regs (wReg a) = x.regs (wReg (σ a))) ∧
      (∀ a b : Fin k, a < b → y.regs (wReg a) ≤ y.regs (wReg b)) ∧
      ∀ r : Fin R, r ≠ tmp → (∀ a : Fin k, r ≠ wReg a) → y.regs r = x.regs r := by
  have hrec : ∀ s ≤ k,
      ∃ (y : Data R) (σ : Equiv.Perm (Fin k)),
        ExecWithin w (sortRegsPrefixCode wReg tmp s) x y (s * (5 * k + 1) + 1) ∧
        y.mem = x.mem ∧
        (∀ a : Fin k, y.regs (wReg a) = x.regs (wReg (σ a))) ∧
        (∀ a b : Fin k, a.val < s → a < b → y.regs (wReg a) ≤ y.regs (wReg b)) ∧
        ∀ r : Fin R, r ≠ tmp → (∀ a : Fin k, r ≠ wReg a) → y.regs r = x.regs r := by
    intro s
    induction s with
    | zero =>
      intro _
      let y := x.set tmp (x.regs tmp)
      exact ⟨y, Equiv.refl _, (ExecWithin.copy (B := .standard)).mono (by simp), rfl,
        fun a ↦ by simp [y, Function.update_of_ne (hw_tmp a)],
        fun _ _ ha ↦ absurd ha (Nat.not_lt_zero _),
        fun r hrt _ ↦ by simp [y, Function.update_of_ne hrt]⟩
    | succ s ih =>
      intro hs_le
      have hs_lt : s < k := Nat.lt_of_succ_le hs_le
      simp only [sortRegsPrefixCode, hs_lt, ↓reduceDIte]
      obtain ⟨z, σ₁, ez, hz_mem, hz_w, hz_ord, hz_other⟩ := ih (Nat.le_of_lt hs_lt)
      obtain ⟨y, σ₂, ey, hy_mem, hσ₂_fix, hy_w, hy_min, hy_other⟩ :=
        exec_minToPosCode wReg tmp hw_inj hw_tmp s hs_lt k hs_lt le_rfl z
      refine ⟨y, σ₂.trans σ₁, (ez.seq ey).mono (by nlinarith),
        hy_mem.trans hz_mem,
        fun a ↦ (hy_w a).trans (hz_w (σ₂ a)),
        fun a b ha_lt hab ↦ ?_,
        fun r hrt hrw ↦ (hy_other r hrt hrw).trans (hz_other r hrt hrw)⟩
      by_cases has : a.val < s
      · have hσa : σ₂ a = a := hσ₂_fix a (Or.inl has)
        rw [hy_w a, hσa, hy_w b]
        have hlt_σb : a < σ₂ b := by
          by_contra hnot
          have hle_b : (σ₂ b).val ≤ a.val := Nat.le_of_not_lt (mt Fin.lt_def.mpr hnot)
          have hσ_idem : σ₂ (σ₂ b) = σ₂ b := hσ₂_fix (σ₂ b) (Or.inl (lt_of_le_of_lt hle_b has))
          have hb_eq : σ₂ b = b := σ₂.injective hσ_idem
          rw [hb_eq] at hnot
          exact hnot hab
        exact hz_ord a (σ₂ b) has hlt_σb
      · have ha_eq : a = ⟨s, hs_lt⟩ := Fin.ext (by dsimp; omega)
        subst ha_eq
        exact hy_min b (Nat.le_of_lt (Fin.lt_def.mp hab)) b.isLt
  obtain ⟨y, σ, ey, hy_mem, hy_w, hy_ord, hy_other⟩ := hrec k le_rfl
  exact ⟨y, σ, ey, hy_mem, hy_w, fun a b hab ↦ hy_ord a b a.isLt hab, hy_other⟩

/-- Adjacent deduplication on sorted `wReg 0 .. wReg (k - 1)` replacing duplicates with `rN`. -/
def dedupSortedPrefixCode {R k : ℕ} (wReg : Fin k → Fin R) (rN tmp : Fin R) :
    ℕ → Code .standard R
  | 0 => .op (.copy tmp tmp)
  | s + 1 =>
    if hs : s + 1 < k then
      .seq (dedupSortedPrefixCode wReg rN tmp s) <|
      .branch (.eq (wReg ⟨s, Nat.lt_of_succ_lt hs⟩) (wReg ⟨s + 1, hs⟩))
        (.op (.copy (wReg ⟨s, Nat.lt_of_succ_lt hs⟩) rN))
        (.op (.copy tmp tmp))
    else
      dedupSortedPrefixCode wReg rN tmp s

/-- Full canonicalization `sort → dedup → sort` on `wReg 0 .. wReg (k - 1)` with sentinel `rN`. -/
def canonizeRegsCode {R k : ℕ} (wReg : Fin k → Fin R) (rN tmp : Fin R) : Code .standard R :=
  .seq (sortRegsCode wReg tmp) <|
  .seq (dedupSortedPrefixCode wReg rN tmp k) <|
  sortRegsCode wReg tmp

/-- Execution certificate for `canonizeRegsCode`: transforms any `k`-tuple of values `≤ n` whose
`< n` set is `U` (`U.card ≤ k`) into `canonPadTuple k U`. -/
theorem exec_canonizeRegsCode {R k w n : ℕ} (wReg : Fin k → Fin R) (rN tmp : Fin R)
    (hw_inj : Function.Injective wReg)
    (hw_n : ∀ a : Fin k, wReg a ≠ rN)
    (hw_tmp : ∀ a : Fin k, wReg a ≠ tmp)
    (hnt : rN ≠ tmp)
    (U : Finset (Fin n)) (hU : U.card ≤ k) (x : Data R)
    (hr_n : x.regs rN = n)
    (hx_le : ∀ a : Fin k, x.regs (wReg a) ≤ n)
    (hx_set : ∀ u : Fin n, u ∈ U ↔ ∃ a : Fin k, x.regs (wReg a) = u.val) :
    ∃ y : Data R,
      ExecWithin w (canonizeRegsCode wReg rN tmp) x y (2 * (k * (5 * k + 1) + 1) + 3 * k + 2) ∧
      y.mem = x.mem ∧
      (∀ a : Fin k, y.regs (wReg a) = canonPadTuple k U a) ∧
      ∀ r : Fin R, r ≠ tmp → (∀ a : Fin k, r ≠ wReg a) → y.regs r = x.regs r := by
  obtain ⟨z1, σ₁, ez1, hz1_mem, hz1_w, hz1_ord, hz1_other⟩ :=
    exec_sortRegsCode wReg tmp hw_inj hw_tmp x
  have hz1_n : z1.regs rN = n :=
    (hz1_other rN hnt fun a ↦ (hw_n a).symm).trans hr_n
  have hz1_le : ∀ a : Fin k, z1.regs (wReg a) ≤ n := fun a ↦ by
    rw [hz1_w a]; exact hx_le (σ₁ a)
  have hz1_set : ∀ u : Fin n, u ∈ U ↔ ∃ a : Fin k, z1.regs (wReg a) = u.val := fun u ↦ by
    rw [hx_set u]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ₁.symm a, by rw [hz1_w, Equiv.apply_symm_apply, ha]⟩,
      fun ⟨a, ha⟩ ↦ ⟨σ₁ a, by rwa [← hz1_w a]⟩⟩
  let targetDedup (s : ℕ) (a : Fin k) : ℕ :=
    if ha : a.val < s ∧ a.val + 1 < k then
      if z1.regs (wReg a) = z1.regs (wReg ⟨a.val + 1, ha.2⟩) then n else z1.regs (wReg a)
    else z1.regs (wReg a)
  have hdedup : ∀ s ≤ k,
      ∃ z2 : Data R,
        ExecWithin w (dedupSortedPrefixCode wReg rN tmp s) z1 z2 (3 * s + 1) ∧
        z2.mem = z1.mem ∧
        (∀ a : Fin k, z2.regs (wReg a) = targetDedup s a) ∧
        ∀ r : Fin R, r ≠ tmp → (∀ a : Fin k, r ≠ wReg a) → z2.regs r = z1.regs r := by
    intro s
    induction s with
    | zero =>
      intro _
      let z2 := z1.set tmp (z1.regs tmp)
      exact ⟨z2, (ExecWithin.copy (B := .standard) : ExecWithin w _ z1 z2 1), rfl,
        fun a ↦ by simp [z2, Function.update_of_ne (hw_tmp a), targetDedup],
        fun r hrt _ ↦ by simp [z2, Function.update_of_ne hrt]⟩
    | succ s ih =>
      intro hs_le
      obtain ⟨w0, ew0, hw0_mem, hw0_w, hw0_other⟩ := ih (Nat.le_of_succ_le hs_le)
      by_cases hs1 : s + 1 < k
      · simp only [dedupSortedPrefixCode, hs1, ↓reduceDIte]
        let sF : Fin k := ⟨s, Nat.lt_of_succ_lt hs1⟩
        let s1F : Fin k := ⟨s + 1, hs1⟩
        have hw0_s : w0.regs (wReg sF) = z1.regs (wReg sF) := by
          rw [hw0_w sF]; simp [targetDedup, sF]
        have hw0_s1 : w0.regs (wReg s1F) = z1.regs (wReg s1F) := by
          rw [hw0_w s1F]; simp [targetDedup, s1F]
        have hw0_n : w0.regs rN = n :=
          (hw0_other rN hnt fun a ↦ (hw_n a).symm).trans hz1_n
        by_cases hEq : z1.regs (wReg sF) = z1.regs (wReg s1F)
        · have hc : Cond.Holds (.eq (wReg sF) (wReg s1F)) w0 := by
            simp [Cond.holds_eq, hw0_s, hw0_s1, hEq]
          let z2 := w0.set (wReg sF) (w0.regs rN)
          have eBr := alg_branch_pos (c2 := .op (.copy tmp tmp)) hc
            (ExecWithin.copy (B := .standard) : ExecWithin w _ w0 z2 1)
          refine ⟨z2, (ew0.seq eBr).mono (by omega), hw0_mem, fun a ↦ ?_, fun r hrt hrw ↦ ?_⟩
          · by_cases has : a = sF
            · subst has
              dsimp only [z2, targetDedup]
              simp only [Data.set_regs, Function.update_self, hw0_n]
              rw [dite_eq_left ⟨Nat.lt_succ_self s, hs1⟩]
              exact (ite_eq_left hEq).symm
            · have hne_w : wReg a ≠ wReg sF := fun h ↦ has (hw_inj h)
              have hne_val : a.val ≠ s := fun h ↦ has (Fin.ext h)
              simp only [z2, Data.set_regs, Function.update_of_ne hne_w, hw0_w a, targetDedup]
              by_cases ha1 : a.val + 1 < k
              · by_cases hlt : a.val < s
                · rw [dite_eq_left ⟨hlt, ha1⟩, dite_eq_left ⟨by omega, ha1⟩]
                · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
              · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          · simp [z2, Function.update_of_ne (hrw sF), hw0_other r hrt hrw]
        · have hc : ¬Cond.Holds (.eq (wReg sF) (wReg s1F)) w0 := by
            simp [Cond.holds_eq, hw0_s, hw0_s1, hEq]
          let z2 := w0.set tmp (w0.regs tmp)
          refine ⟨z2,
            (ew0.seq (alg_branch_neg hc
              (ExecWithin.copy (B := .standard) : ExecWithin w _ w0 z2 1))).mono (by omega),
            hw0_mem, fun a ↦ ?_,
            fun r hrt hrw ↦ by simp [z2, Function.update_of_ne hrt, hw0_other r hrt hrw]⟩
          simp only [z2, Data.set_regs, Function.update_of_ne (hw_tmp a), hw0_w a, targetDedup]
          by_cases has : a.val = s
          · have ha_eq : a = sF := Fin.ext has
            subst ha_eq
            rw [dite_eq_right (by dsimp [sF]; omega), dite_eq_left ⟨Nat.lt_succ_self s, hs1⟩,
              ite_eq_right hEq]
          · by_cases ha1 : a.val < s ∧ a.val + 1 < k
            · rw [dite_eq_left ha1, dite_eq_left ⟨by omega, ha1.2⟩]
            · rw [dite_eq_right ha1, dite_eq_right (by omega)]
      · simp only [dedupSortedPrefixCode, hs1, ↓reduceDIte]
        refine ⟨w0, ew0.mono (by omega), hw0_mem, fun a ↦ ?_, hw0_other⟩
        rw [hw0_w a]
        dsimp only [targetDedup]
        by_cases ha1 : a.val + 1 < k
        · have hlt : a.val < s := by omega
          rw [dite_eq_left ⟨hlt, ha1⟩, dite_eq_left ⟨Nat.lt_succ_of_lt hlt, ha1⟩]
        · rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  obtain ⟨z2, ez2, hz2_mem, hz2_w, hz2_other⟩ := hdedup k le_rfl
  obtain ⟨y, σ₂, ey, hy_mem, hy_w, hy_ord, hy_other⟩ :=
    exec_sortRegsCode wReg tmp hw_inj hw_tmp z2
  have hz2_le : ∀ a : Fin k, z2.regs (wReg a) ≤ n := fun a ↦ by
    rw [hz2_w a]; dsimp only [targetDedup]
    split_ifs <;> [exact le_rfl; exact hz1_le a; exact hz1_le a]
  have hz2_dist : ∀ a b : Fin k, a ≠ b → z2.regs (wReg a) < n →
      z2.regs (wReg a) ≠ z2.regs (wReg b) := by
    have hlt_case : ∀ a b : Fin k, a < b →
        (z2.regs (wReg a) < n → z2.regs (wReg a) < z2.regs (wReg b)) := fun a b hab ha_lt ↦ by
      have hab_val : a.val + 1 ≤ b.val := Fin.lt_def.mp hab
      have ha1 : a.val < k ∧ a.val + 1 < k := ⟨a.isLt, lt_of_le_of_lt hab_val b.isLt⟩
      have hza : z2.regs (wReg a) = z1.regs (wReg a) ∧
          z1.regs (wReg a) ≠ z1.regs (wReg ⟨a.val + 1, ha1.2⟩) := by
        rw [hz2_w a] at ha_lt ⊢
        dsimp only [targetDedup] at ha_lt ⊢
        rw [dite_eq_left ha1] at ha_lt ⊢
        by_cases hEq : z1.regs (wReg a) = z1.regs (wReg ⟨a.val + 1, ha1.2⟩)
        · rw [ite_eq_left hEq] at ha_lt; exact absurd ha_lt (Nat.lt_irrefl n)
        · exact ⟨ite_eq_right hEq, hEq⟩
      have hstrict1 : z1.regs (wReg a) < z1.regs (wReg ⟨a.val + 1, ha1.2⟩) :=
        lt_of_le_of_ne (hz1_ord a ⟨a.val + 1, ha1.2⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))) hza.2
      have hle_b : z1.regs (wReg ⟨a.val + 1, ha1.2⟩) ≤ z1.regs (wReg b) := by
        by_cases hEq_b : a.val + 1 = b.val
        · have : (⟨a.val + 1, ha1.2⟩ : Fin k) = b := Fin.ext hEq_b
          rw [this]
        · exact hz1_ord ⟨a.val + 1, ha1.2⟩ b (Fin.lt_def.mpr (by dsimp; omega))
      have hzb_ge : z1.regs (wReg b) ≤ z2.regs (wReg b) := by
        rw [hz2_w b]; dsimp only [targetDedup]
        split_ifs <;> [exact hz1_le b; exact le_rfl; exact le_rfl]
      omega
    intro a b hab ha_lt
    rcases lt_or_gt_of_ne hab with h1 | h2
    · exact Nat.ne_of_lt (hlt_case a b h1 ha_lt)
    · intro hEq
      exact Nat.ne_of_lt (hlt_case b a h2 (hEq ▸ ha_lt)) hEq.symm
  have hz2_set : ∀ u : Fin n, u ∈ U ↔ ∃ a : Fin k, z2.regs (wReg a) = u.val := fun u ↦ by
    rw [hz1_set u]
    constructor
    · rintro ⟨a₀, ha₀⟩
      have hex_last : ∀ (d : ℕ) (a : Fin k), k - 1 - a.val ≤ d → z1.regs (wReg a) = u.val →
          ∃ b : Fin k, z2.regs (wReg b) = u.val := by
        intro d
        induction d with
        | zero =>
          intro a hd ha
          refine ⟨a, ?_⟩
          rw [hz2_w a]; dsimp only [targetDedup]
          rw [dite_eq_right (by have := a.isLt; omega)]
          exact ha
        | succ d ihd =>
          intro a hd ha
          by_cases ha1 : a.val + 1 < k
          · by_cases hEq : z1.regs (wReg a) = z1.regs (wReg ⟨a.val + 1, ha1⟩)
            · exact ihd ⟨a.val + 1, ha1⟩ (by dsimp; omega) (hEq.symm.trans ha)
            · refine ⟨a, ?_⟩
              rw [hz2_w a]; dsimp only [targetDedup]
              rw [dite_eq_left ⟨a.isLt, ha1⟩, ite_eq_right hEq]
              exact ha
          · refine ⟨a, ?_⟩
            rw [hz2_w a]; dsimp only [targetDedup]
            rw [dite_eq_right (by omega)]
            exact ha
      exact hex_last k a₀ (by omega) ha₀
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [hz2_w a] at ha; dsimp only [targetDedup] at ha
      by_cases hc : a.val < k ∧ a.val + 1 < k
      · rw [dite_eq_left hc] at ha
        by_cases hEq : z1.regs (wReg a) = z1.regs (wReg ⟨a.val + 1, hc.2⟩)
        · rw [ite_eq_left hEq] at ha; exact absurd ha (Nat.ne_of_lt u.isLt).symm
        · rwa [ite_eq_right hEq] at ha
      · rwa [dite_eq_right hc] at ha
  have hy_canon : IsCanonPadTuple U (fun a ↦ y.regs (wReg a)) := by
    refine ⟨fun a ↦ by dsimp only; rw [hy_w a]; exact hz2_le (σ₂ a),
      hy_ord,
      fun a b hab ha_lt ↦ lt_of_le_of_ne (hy_ord a b hab) ?_,
      fun u ↦ ?_⟩
    · dsimp only at ha_lt ⊢
      rw [hy_w a, hy_w b]
      rw [hy_w a] at ha_lt
      exact hz2_dist (σ₂ a) (σ₂ b) (fun h ↦ ne_of_lt hab (σ₂.injective h)) ha_lt
    · rw [hz2_set u]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ₂.symm a, by dsimp only; rw [hy_w, Equiv.apply_symm_apply, ha]⟩,
        fun ⟨a, ha⟩ ↦ ⟨σ₂ a, by dsimp only at ha; rwa [← hy_w a]⟩⟩
  have hEq_fn := hy_canon.unique (isCanonPadTuple_canonPadTuple hU)
  refine ⟨y, (ez1.seq (ez2.seq ey)).mono (by omega),
    hy_mem.trans (hz2_mem.trans hz1_mem),
    fun a ↦ congrFun hEq_fn a,
    fun r hrt hrw ↦ (hy_other r hrt hrw).trans ((hz2_other r hrt hrw).trans (hz1_other r hrt hrw))⟩

/-- Structured Horner code computing `padBaseCode (regs base) (fun i ↦ regs (wReg i))` into `acc`.
-/
def padHornerCode {R : ℕ} (acc base : Fin R) : ∀ {m : ℕ}, (Fin m → Fin R) → Code .standard R
  | 0, _ => .op (.const acc 0)
  | _ + 1, wReg =>
    .seq (padHornerCode acc base (fun i ↦ wReg i.succ)) <|
    .seq (.op (.bin .mul acc acc base)) <|
    .op (.bin .add acc acc (wReg 0))

/-- Execution certificate for `padHornerCode`. -/
theorem exec_padHornerCode {R w : ℕ} (acc base : Fin R) (hab : acc ≠ base) :
    ∀ {m : ℕ} (wReg : Fin m → Fin R),
      (∀ i : Fin m, acc ≠ wReg i) →
      ∀ (x : Data R),
        0 < x.regs base →
        (∀ i : Fin m, x.regs (wReg i) < x.regs base) →
        Fits w ((x.regs base) ^ m) →
        ∃ y : Data R,
          ExecWithin w (padHornerCode acc base wReg) x y (2 * m + 1) ∧
          y.mem = x.mem ∧
          y.regs acc = padBaseCode (x.regs base) (fun i ↦ x.regs (wReg i)) ∧
          ∀ r : Fin R, r ≠ acc → y.regs r = x.regs r
  | 0, _, _, x, _, _, _ =>
    ⟨x.set acc 0, ExecWithin.const (fits_zero w), rfl, by simp [padBaseCode],
      fun r hr ↦ by simp [Function.update_of_ne hr]⟩
  | m + 1, wReg, haw, x, hB, hdig, hfit => by
    obtain ⟨z, ez, hz_mem, hz_acc, hz_f⟩ :=
      exec_padHornerCode acc base hab (fun i ↦ wReg i.succ) (fun i ↦ haw i.succ) x hB
        (fun i ↦ hdig i.succ) (hfit.of_le (Nat.pow_le_pow_right hB (Nat.le_succ m)))
    have hz_b : z.regs base = x.regs base := hz_f base hab.symm
    have hz_w0 : z.regs (wReg 0) = x.regs (wReg 0) := hz_f (wReg 0) (haw 0).symm
    have hacc_lt : z.regs acc < (x.regs base) ^ m := by
      rw [hz_acc]; exact padBaseCode_lt_pow _ fun i ↦ hdig i.succ
    have hsum_lt : x.regs (wReg 0) + (x.regs base) * z.regs acc < (x.regs base) ^ (m + 1) := by
      rw [pow_succ']
      calc x.regs (wReg 0) + x.regs base * z.regs acc
          < x.regs base + x.regs base * z.regs acc := Nat.add_lt_add_right (hdig 0) _
        _ = x.regs base * (z.regs acc + 1) := by ring
        _ ≤ x.regs base * (x.regs base) ^ m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hacc_lt)
    let z1 := z.set acc (z.regs acc * x.regs base)
    let y := z1.set acc (z1.regs acc + x.regs (wReg 0))
    have e1 : ExecWithin w (.op (.bin .mul acc acc base)) z z1 1 := by
      have hev : BinOp.mul.eval (z.regs acc) (z.regs base) = z.regs acc * x.regs base := by
        simp [hz_b, BinOp.eval]
      have hf : Fits w (BinOp.mul.eval (z.regs acc) (z.regs base)) := by
        rw [hev]; exact hfit.of_le (by nlinarith)
      simpa only [z1, hev] using (ExecWithin.bin hf : ExecWithin w _ z _ 1)
    have e2 : ExecWithin w (.op (.bin .add acc acc (wReg 0))) z1 y 1 := by
      have hev : BinOp.add.eval (z1.regs acc) (z1.regs (wReg 0)) =
          z1.regs acc + x.regs (wReg 0) := by
        simp [z1, Function.update_of_ne (haw 0).symm, hz_w0, BinOp.eval]
      have hf : Fits w (BinOp.add.eval (z1.regs acc) (z1.regs (wReg 0))) := by
        rw [hev]; dsimp [z1]; simp only [Function.update_self];
        exact hfit.of_le (by nlinarith)
      simpa only [y, hev] using (ExecWithin.bin hf : ExecWithin w _ z1 _ 1)
    refine ⟨y, (ez.seq (e1.seq e2)).mono (by omega), hz_mem, ?_,
      fun r hr ↦ by simp [y, z1, Function.update_of_ne hr, hz_f r hr]⟩
    simp only [y, z1, Data.set_regs, Function.update_self, hz_acc, padBaseCode]
    ring

/-- Structured little-endian base-`B` decoder writing `decodeBaseVec (regs base) m (regs rem)` into
`uReg 0 .. uReg (m - 1)`. -/
def padDecodeCode {R : ℕ} (rem base : Fin R) : ∀ {m : ℕ}, (Fin m → Fin R) → Code .standard R
  | 0, _ => .op (.copy rem rem)
  | _ + 1, uReg =>
    .seq (.op (.bin .mod (uReg 0) rem base)) <|
    .seq (.op (.bin .div rem rem base)) <|
    padDecodeCode rem base (fun i ↦ uReg i.succ)

/-- Execution certificate for `padDecodeCode`. -/
theorem exec_padDecodeCode {R w : ℕ} (rem base : Fin R) (hrb : rem ≠ base) :
    ∀ {m : ℕ} (uReg : Fin m → Fin R),
      Function.Injective uReg →
      (∀ i : Fin m, rem ≠ uReg i) →
      (∀ i : Fin m, base ≠ uReg i) →
      ∀ (x : Data R),
        0 < x.regs base →
        Fits w (x.regs rem) →
        Fits w (x.regs base) →
        ∃ y : Data R,
          ExecWithin w (padDecodeCode rem base uReg) x y (2 * m + 1) ∧
          y.mem = x.mem ∧
          (∀ i : Fin m, y.regs (uReg i) = decodeBaseVec (x.regs base) m (x.regs rem) i) ∧
          ∀ r : Fin R, r ≠ rem → (∀ i : Fin m, r ≠ uReg i) → y.regs r = x.regs r
  | 0, _, _, _, _, x, _, _, _ =>
    ⟨x.set rem (x.regs rem), (ExecWithin.copy (B := .standard) : ExecWithin w _ x _ 1), rfl,
      fun i ↦ Fin.elim0 i,
      fun r _ _ ↦ by by_cases hr : r = rem <;> simp [hr]⟩
  | m + 1, uReg, hu_inj, hru, hbu, x, hB, hfR, hfB => by
    let z1 := x.set (uReg 0) (x.regs rem % x.regs base)
    let z2 := z1.set rem (x.regs rem / x.regs base)
    have e1 : ExecWithin w (.op (.bin .mod (uReg 0) rem base)) x z1 1 := by
      have hf : Fits w (BinOp.mod.eval (x.regs rem) (x.regs base)) :=
        hfB.of_le (Nat.le_of_lt (Nat.mod_lt _ hB))
      simpa only [z1, BinOp.eval] using (ExecWithin.bin hf : ExecWithin w _ x _ 1)
    have e2 : ExecWithin w (.op (.bin .div rem rem base)) z1 z2 1 := by
      have hev : BinOp.div.eval (z1.regs rem) (z1.regs base) = x.regs rem / x.regs base := by
        simp [z1, Function.update_of_ne (hru 0), Function.update_of_ne (hbu 0), BinOp.eval]
      have hf : Fits w (BinOp.div.eval (z1.regs rem) (z1.regs base)) := by
        rw [hev]; exact hfR.of_le (Nat.div_le_self _ _)
      simpa only [z2, hev] using (ExecWithin.bin hf : ExecWithin w _ z1 _ 1)
    have hz2_b : z2.regs base = x.regs base := by
      simp [z2, z1, Function.update_of_ne hrb.symm, Function.update_of_ne (hbu 0)]
    have hz2_r : z2.regs rem = x.regs rem / x.regs base := by simp [z2]
    obtain ⟨y, ey, hy_mem, hy_u, hy_f⟩ :=
      exec_padDecodeCode rem base hrb (fun i ↦ uReg i.succ)
        (fun i j h ↦ Fin.succ_inj.mp (hu_inj h))
        (fun i ↦ hru i.succ) (fun i ↦ hbu i.succ) z2
        (by rw [hz2_b]; exact hB)
        (by rw [hz2_r]; exact hfR.of_le (Nat.div_le_self _ _))
        (by rw [hz2_b]; exact hfB)
    refine ⟨y, (e1.seq (e2.seq ey)).mono (by omega), hy_mem, fun i ↦ ?_,
      fun r hrr hru' ↦ (hy_f r hrr fun j ↦ hru' j.succ).trans ?_⟩
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [hy_f (uReg 0) (hru 0).symm fun j ↦ fun h ↦ Fin.succ_ne_zero j (hu_inj h.symm)]
        simp [z2, z1, Function.update_of_ne (hru 0).symm, decodeBaseVec]
      · rw [hy_u j, hz2_b, hz2_r]
        rfl
    · simp [z2, z1, Function.update_of_ne hrr, Function.update_of_ne (hru' 0)]

end Papers.arxiv_2505_17314

end
