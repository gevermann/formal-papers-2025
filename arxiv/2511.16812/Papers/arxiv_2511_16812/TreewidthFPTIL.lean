module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2511_16812.BarMergeDP
public import Papers.arxiv_2511_16812.TreewidthFPTBase
public import Papers.arxiv_2511_16812.WithTopDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Sub-Rectangle Segment Precomputation and `O(δ)` Independent-Block Cost `IL(S)`

Implements the per-bar precomputation and per-state evaluation engine underlying Lemma 6 in
Section 5 of `arXiv:2511.16812`:

- `subRectCost`, `subRectOpt`: cost and minimum cost `D_{i, j}(p, q)` of merging independent-block
  sub-rectangles `{l_i, ..., l_{p-1}}` and `{r_j, ..., r_{q-1}}` above offset `(i, j)`.
- `precomputeBarSegs`: precomputes all DL-free run-start tables `BarSegTables` via `barMergeDP` in
  `≤ (a + 1)(b + 1)^2 + (b + 1)(a + 1)^2` ticks (`O(Δ^3)`).
- `evalILState`: merges the sorted dependent-block positions of a bar state `S` in
  `≤ 2 * (dL + dR) + 3` ticks (`O(δ)`), returning `⊤` iff `S` is unrealizable by any
  `BarStacking a b` and otherwise returning the exact minimum independent-block cost `IL(S)`
  (`evalILState_ret`).
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2511_16812

/-! ### 1. Sub-Rectangle Independent-Block DP `D_{i, j}(p, q)` -/

/-- Cost of a sub-rectangle stacking `s : BarStacking (p - i) (q - j)` starting at offset `(i, j)`.
-/
def subRectCost {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ)
    {i j p q : ℕ} (hi : i ≤ p) (hp : p ≤ a) (hj : j ≤ q) (hq : q ≤ b)
    (s : BarStacking (p - i) (q - j)) : ℝ :=
  (∑ x : Fin (p - i), cL ⟨i + x.val, by omega⟩ ⟨j + (s.posL x).val, by omega⟩) +
  (∑ y : Fin (q - j), cR ⟨j + y.val, by omega⟩ ⟨i + (s.posR y).val, by omega⟩)

/-- Semantic minimum cost `D_{i, j}(p, q)` of stacking blocks `{l_i, ..., l_{p-1}}` and
`{r_j, ..., r_{q-1}}` above offset `(i, j)`. -/
noncomputable def subRectOpt {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) {i j p q : ℕ} (hi : i ≤ p) (hp : p ≤ a)
    (hj : j ≤ q) (hq : q ≤ b) : ℝ :=
  Finset.inf' Finset.univ Finset.univ_nonempty (subRectCost cL cR hi hp hj hq)

private def shiftCostL {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    {i pMax j qMax : ℕ} (hip : i ≤ pMax) (hp : pMax ≤ a) (hjq : j ≤ qMax) (hq : qMax ≤ b)
    (u : Fin (pMax - i)) (k : Fin (qMax - j + 1)) : ℝ :=
  cL ⟨i + u.val, by omega⟩ ⟨j + k.val, by omega⟩

private def shiftCostR {a b : ℕ} (cR : Fin b → Fin (a + 1) → ℝ)
    {i pMax j qMax : ℕ} (hip : i ≤ pMax) (hp : pMax ≤ a) (hjq : j ≤ qMax) (hq : qMax ≤ b)
    (w : Fin (qMax - j)) (k : Fin (pMax - i + 1)) : ℝ :=
  cR ⟨j + w.val, by omega⟩ ⟨i + k.val, by omega⟩

private lemma barMergeDP_shift_ret {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) {i pMax j qMax : ℕ} (hip : i ≤ pMax) (hp : pMax ≤ a)
    (hjq : j ≤ qMax) (hq : qMax ≤ b) {p q : ℕ} (hi : i ≤ p) (hp' : p ≤ pMax)
    (hj : j ≤ q) (hq' : q ≤ qMax) :
    (barMergeDP (pMax - i) (qMax - j)
        (shiftCostL cL hip hp hjq hq) (shiftCostR cR hip hp hjq hq)).ret
        ⟨p - i, by omega⟩ ⟨q - j, by omega⟩ =
      subRectOpt cL cR hi (hp'.trans hp) hj (hq'.trans hq) := by
  rw [barMergeDP_ret_eq_prefix_inf]
  unfold subRectOpt
  congr 1
  funext s
  rw [barPrefixCost_eq]
  unfold subRectCost shiftCostL shiftCostR
  rfl

private lemma subRectOpt_congr {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) {i₁ i₂ j₁ j₂ p q : ℕ}
    (hi₁ : i₁ ≤ p) (hi₂ : i₂ ≤ p) (hp : p ≤ a)
    (hj₁ : j₁ ≤ q) (hj₂ : j₂ ≤ q) (hq : q ≤ b)
    (hieq : i₁ = i₂) (hjeq : j₁ = j₂) :
    subRectOpt cL cR hi₁ hp hj₁ hq = subRectOpt cL cR hi₂ hp hj₂ hq := by
  subst hieq; subst hjeq; rfl

/-- Precomputed `D_{i, j}` tables for all left-run starts `tblL` and right-run starts `tblR` on a
bar with `a` leftward blocks, `b` rightward blocks, and dependent index lists `depL`, `depR`. -/
structure BarSegTables (a b dL dR : ℕ) where
  /-- Left-run tables: `tblL k j p q = D_{L_start k, j}(p, q)` for `L_start k ≤ p ≤ L_end k`. -/
  tblL : Fin (dL + 1) → Fin (b + 1) → ℕ → ℕ → ℝ
  /-- Right-run tables `tblR l i p q = D_{i, R_start l}(p, q)` for `R_start l ≤ q ≤ R_end l`. -/
  tblR : Fin (dR + 1) → Fin (a + 1) → ℕ → ℕ → ℝ

/-- Start index of the `k`-th DL-free run (`0` if `k = 0`, else `dep[k - 1] + 1`). -/
def runStart {m : ℕ} (dep : List (Fin m)) (k : Fin (dep.length + 1)) : ℕ :=
  if hk : k.val = 0 then 0 else (dep[k.val - 1]'(by have := k.isLt; omega)).val + 1

/-- End index (exclusive) of the `k`-th DL-free run (`dep[k]` if `k < dep.length`, else `m`). -/
def runEnd {m : ℕ} (dep : List (Fin m)) (k : Fin (dep.length + 1)) : ℕ :=
  if hk : k.val < dep.length then (dep[k.val]'hk).val else m

private lemma runStart_le_runEnd {m : ℕ} {dep : List (Fin m)} (hinc : dep.Pairwise (· < ·))
    (k : Fin (dep.length + 1)) :
    runStart dep k ≤ runEnd dep k := by
  unfold runStart runEnd
  by_cases h0 : k.val = 0
  · rw [dite_eq_left h0]; exact Nat.zero_le _
  · rw [dite_eq_right h0]
    by_cases hlt : k.val < dep.length
    · rw [dite_eq_left hlt]
      have hlt' := (List.pairwise_iff_getElem.1 hinc) (k.val - 1) k.val (by omega) hlt (by omega)
      have : (dep[k.val - 1]'(by omega)).val < (dep[k.val]'hlt).val := hlt'
      omega
    · rw [dite_eq_right hlt]
      exact (dep[k.val - 1]'(by have := k.isLt; omega)).isLt

/-- Every run endpoint is bounded above by the bar side length `m`. -/
lemma runEnd_le {m : ℕ} (dep : List (Fin m)) (k : Fin (dep.length + 1)) :
    runEnd dep k ≤ m := by
  unfold runEnd
  split_ifs with hlt
  · exact Nat.le_of_lt (dep[k.val]'hlt).isLt
  · exact le_rfl

private lemma sum_run_len_add_one {m : ℕ} {dep : List (Fin m)} (hinc : dep.Pairwise (· < ·)) :
    ∑ k : Fin (dep.length + 1), (runEnd dep k - runStart dep k + 1) = m + 1 := by
  have haux : ∀ (r : ℕ) (hr : r ≤ dep.length),
      ∑ k : Fin (r + 1),
        (runEnd dep ⟨k.val, by omega⟩ - runStart dep ⟨k.val, by omega⟩ + 1) =
        runEnd dep ⟨r, by omega⟩ + 1 := by
    intro r
    induction r with
    | zero => intro _; simp [runStart]
    | succ r ih =>
      intro hr
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hr)]
      have hstart : runStart dep ⟨r + 1, by omega⟩ = (dep[r]'hr).val + 1 := by
        unfold runStart; simp
      have hend_prev : runEnd dep ⟨r, by omega⟩ = (dep[r]'hr).val := by
        unfold runEnd; dsimp only; rw [dite_eq_left (by omega)]
      have hle := runStart_le_runEnd hinc ⟨r + 1, by omega⟩
      rw [hstart] at hle
      rw [hend_prev, hstart]
      omega
  rw [haux dep.length le_rfl]
  unfold runEnd
  simp

private noncomputable def computeRunTablesL {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) (depL : List (Fin a)) (hinc : depL.Pairwise (· < ·)) :
    (m : ℕ) → m ≤ depL.length + 1 →
      TimeM ℕ (Fin (depL.length + 1) → Fin (b + 1) → ℕ → ℕ → ℝ)
  | 0, _ => pure fun _ _ _ _ => 0
  | m + 1, hm => do
    let prev ← computeRunTablesL cL cR depL hinc m (Nat.le_of_succ_le hm)
    let kFin : Fin (depL.length + 1) := ⟨m, hm⟩
    let i := runStart depL kFin
    let pMax := runEnd depL kFin
    have hip : i ≤ pMax := runStart_le_runEnd hinc kFin
    have hp : pMax ≤ a := runEnd_le depL kFin
    let rec loopJ : (r : ℕ) → r ≤ b + 1 → TimeM ℕ (Fin (b + 1) → ℕ → ℕ → ℝ)
      | 0, _ => pure fun _ _ _ => 0
      | r + 1, hr => do
        let prevJ ← loopJ r (Nat.le_of_succ_le hr)
        let j : ℕ := r
        have hjb : j ≤ b := Nat.le_of_succ_le_succ hr
        let dp ← barMergeDP (pMax - i) (b - j)
          (shiftCostL cL hip hp hjb le_rfl) (shiftCostR cR hip hp hjb le_rfl)
        let cell : ℕ → ℕ → ℝ := fun p q =>
          if hpq : p - i < pMax - i + 1 ∧ q - j < b - j + 1 then
            dp ⟨p - i, hpq.1⟩ ⟨q - j, hpq.2⟩
          else 0
        pure fun jFin => if jFin.val = r then cell else prevJ jFin
    let row ← loopJ (b + 1) le_rfl
    pure fun k => if k.val = m then row else prev k

private noncomputable def computeRunTablesR {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) (depR : List (Fin b)) (hinc : depR.Pairwise (· < ·)) :
    (m : ℕ) → m ≤ depR.length + 1 →
      TimeM ℕ (Fin (depR.length + 1) → Fin (a + 1) → ℕ → ℕ → ℝ)
  | 0, _ => pure fun _ _ _ _ => 0
  | m + 1, hm => do
    let prev ← computeRunTablesR cL cR depR hinc m (Nat.le_of_succ_le hm)
    let lFin : Fin (depR.length + 1) := ⟨m, hm⟩
    let j := runStart depR lFin
    let qMax := runEnd depR lFin
    have hjq : j ≤ qMax := runStart_le_runEnd hinc lFin
    have hq : qMax ≤ b := runEnd_le depR lFin
    let rec loopI : (r : ℕ) → r ≤ a + 1 → TimeM ℕ (Fin (a + 1) → ℕ → ℕ → ℝ)
      | 0, _ => pure fun _ _ _ => 0
      | r + 1, hr => do
        let prevI ← loopI r (Nat.le_of_succ_le hr)
        let i : ℕ := r
        have hia : i ≤ a := Nat.le_of_succ_le_succ hr
        let dp ← barMergeDP (a - i) (qMax - j)
          (shiftCostL cL hia le_rfl hjq hq) (shiftCostR cR hia le_rfl hjq hq)
        let cell : ℕ → ℕ → ℝ := fun p q =>
          if hpq : p - i < a - i + 1 ∧ q - j < qMax - j + 1 then
            dp ⟨p - i, hpq.1⟩ ⟨q - j, hpq.2⟩
          else 0
        pure fun iFin => if iFin.val = r then cell else prevI iFin
    let row ← loopI (a + 1) le_rfl
    pure fun l => if l.val = m then row else prev l

private lemma computeRunTablesL_time_le {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) (depL : List (Fin a)) (hinc : depL.Pairwise (· < ·)) :
    (computeRunTablesL cL cR depL hinc (depL.length + 1) le_rfl).time ≤
      (a + 1) * (b + 1) ^ 2 := by
  have hloop : ∀ (k : Fin (depL.length + 1)) (r : ℕ) (hr : r ≤ b + 1),
      (computeRunTablesL.loopJ cL cR (runStart depL k) (runEnd depL k)
        (runStart_le_runEnd hinc k) (runEnd_le depL k) r hr).time ≤
        r * ((runEnd depL k - runStart depL k + 1) * (b + 1)) := by
    intro k r
    induction r with
    | zero => intro _; simp [computeRunTablesL.loopJ]
    | succ r ih =>
      intro hr
      simp only [computeRunTablesL.loopJ, TimeM.time_bind, TimeM.time_pure, add_zero,
        barMergeDP_time]
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 : (runEnd depL k - runStart depL k + 1) * (b - r + 1) ≤
          (runEnd depL k - runStart depL k + 1) * (b + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
  have haux : ∀ (m : ℕ) (hm : m ≤ depL.length + 1),
      (computeRunTablesL cL cR depL hinc m hm).time ≤
        (∑ k : Fin m,
          (runEnd depL ⟨k.val, by omega⟩ - runStart depL ⟨k.val, by omega⟩ + 1)) *
          (b + 1) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp [computeRunTablesL]
    | succ m ih =>
      intro hm
      simp only [computeRunTablesL, TimeM.time_bind, TimeM.time_pure, add_zero,
        Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hloop ⟨m, hm⟩ (b + 1) le_rfl
      nlinarith
  have htop := haux (depL.length + 1) le_rfl
  have hsum : ∑ k : Fin (depL.length + 1),
      (runEnd depL ⟨k.val, by omega⟩ - runStart depL ⟨k.val, by omega⟩ + 1) = a + 1 := by
    simpa only [Fin.eta] using sum_run_len_add_one hinc
  rw [hsum] at htop
  exact htop

private lemma computeRunTablesR_time_le {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) (depR : List (Fin b)) (hinc : depR.Pairwise (· < ·)) :
    (computeRunTablesR cL cR depR hinc (depR.length + 1) le_rfl).time ≤
      (b + 1) * (a + 1) ^ 2 := by
  have hloop : ∀ (l : Fin (depR.length + 1)) (r : ℕ) (hr : r ≤ a + 1),
      (computeRunTablesR.loopI cL cR (runStart depR l) (runEnd depR l)
        (runStart_le_runEnd hinc l) (runEnd_le depR l) r hr).time ≤
        r * ((a + 1) * (runEnd depR l - runStart depR l + 1)) := by
    intro l r
    induction r with
    | zero => intro _; simp [computeRunTablesR.loopI]
    | succ r ih =>
      intro hr
      simp only [computeRunTablesR.loopI, TimeM.time_bind, TimeM.time_pure, add_zero,
        barMergeDP_time]
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 : (a - r + 1) * (runEnd depR l - runStart depR l + 1) ≤
          (a + 1) * (runEnd depR l - runStart depR l + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
  have haux : ∀ (m : ℕ) (hm : m ≤ depR.length + 1),
      (computeRunTablesR cL cR depR hinc m hm).time ≤
        (∑ l : Fin m,
          (runEnd depR ⟨l.val, by omega⟩ - runStart depR ⟨l.val, by omega⟩ + 1)) *
          (a + 1) ^ 2 := by
    intro m
    induction m with
    | zero => intro _; simp [computeRunTablesR]
    | succ m ih =>
      intro hm
      simp only [computeRunTablesR, TimeM.time_bind, TimeM.time_pure, add_zero,
        Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := hloop ⟨m, hm⟩ (a + 1) le_rfl
      nlinarith
  have htop := haux (depR.length + 1) le_rfl
  have hsum : ∑ l : Fin (depR.length + 1),
      (runEnd depR ⟨l.val, by omega⟩ - runStart depR ⟨l.val, by omega⟩ + 1) = b + 1 := by
    simpa only [Fin.eta] using sum_run_len_add_one hinc
  rw [hsum] at htop
  exact htop

private lemma computeRunTablesL_ret {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) (depL : List (Fin a)) (hinc : depL.Pairwise (· < ·))
    (k : Fin (depL.length + 1)) (j : Fin (b + 1)) (p q : ℕ)
    (hi : runStart depL k ≤ p) (hp : p ≤ runEnd depL k)
    (hj : j.val ≤ q) (hq : q ≤ b) :
    (computeRunTablesL cL cR depL hinc (depL.length + 1) le_rfl).ret k j p q =
      subRectOpt cL cR hi (hp.trans (runEnd_le depL k)) hj hq := by
  have hloop_ret : ∀ (kFin : Fin (depL.length + 1)) (r : ℕ) (hr : r ≤ b + 1)
      (jFin : Fin (b + 1)), jFin.val < r →
      (computeRunTablesL.loopJ cL cR (runStart depL kFin) (runEnd depL kFin)
        (runStart_le_runEnd hinc kFin) (runEnd_le depL kFin) r hr).ret jFin p q =
      if hpq : p - runStart depL kFin < runEnd depL kFin - runStart depL kFin + 1 ∧
          q - jFin.val < b - jFin.val + 1 then
        (barMergeDP (runEnd depL kFin - runStart depL kFin) (b - jFin.val)
          (shiftCostL cL (runStart_le_runEnd hinc kFin) (runEnd_le depL kFin)
            (Nat.le_of_lt_succ jFin.isLt) le_rfl)
          (shiftCostR cR (runStart_le_runEnd hinc kFin) (runEnd_le depL kFin)
            (Nat.le_of_lt_succ jFin.isLt) le_rfl)).ret
          ⟨p - runStart depL kFin, hpq.1⟩ ⟨q - jFin.val, hpq.2⟩
      else 0 := by
    intro kFin r
    induction r with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro hr jFin hjlt
      simp only [computeRunTablesL.loopJ, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hjeq : jFin.val = r
      · rw [ite_eq_left hjeq]
        have heq : jFin = ⟨r, hr⟩ := Fin.ext hjeq
        subst heq; rfl
      · rw [ite_eq_right hjeq]
        exact ih (Nat.le_of_succ_le hr) jFin (by omega)
  have haux : ∀ (m : ℕ) (hm : m ≤ depL.length + 1) (kFin : Fin (depL.length + 1)),
      kFin.val < m →
      (computeRunTablesL cL cR depL hinc m hm).ret kFin j p q =
        (computeRunTablesL.loopJ cL cR (runStart depL kFin) (runEnd depL kFin)
          (runStart_le_runEnd hinc kFin) (runEnd_le depL kFin) (b + 1) le_rfl).ret j p q := by
    intro m
    induction m with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro hm kFin hklt
      simp only [computeRunTablesL, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hkeq : kFin.val = m
      · rw [ite_eq_left hkeq]
        have heq : kFin = ⟨m, hm⟩ := Fin.ext hkeq
        subst heq; rfl
      · rw [ite_eq_right hkeq]
        exact ih (Nat.le_of_succ_le hm) kFin (by omega)
  rw [haux (depL.length + 1) le_rfl k k.isLt, hloop_ret k (b + 1) le_rfl j j.isLt]
  have hpq : p - runStart depL k < runEnd depL k - runStart depL k + 1 ∧
      q - j.val < b - j.val + 1 := by omega
  rw [dite_eq_left hpq]
  exact barMergeDP_shift_ret cL cR (runStart_le_runEnd hinc k) (runEnd_le depL k)
    (Nat.le_of_lt_succ j.isLt) le_rfl hi hp hj hq

private lemma computeRunTablesR_ret {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) (depR : List (Fin b)) (hinc : depR.Pairwise (· < ·))
    (l : Fin (depR.length + 1)) (i : Fin (a + 1)) (p q : ℕ)
    (hi : i.val ≤ p) (hp : p ≤ a)
    (hj : runStart depR l ≤ q) (hq : q ≤ runEnd depR l) :
    (computeRunTablesR cL cR depR hinc (depR.length + 1) le_rfl).ret l i p q =
      subRectOpt cL cR hi hp hj (hq.trans (runEnd_le depR l)) := by
  have hloop_ret : ∀ (lFin : Fin (depR.length + 1)) (r : ℕ) (hr : r ≤ a + 1)
      (iFin : Fin (a + 1)), iFin.val < r →
      (computeRunTablesR.loopI cL cR (runStart depR lFin) (runEnd depR lFin)
        (runStart_le_runEnd hinc lFin) (runEnd_le depR lFin) r hr).ret iFin p q =
      if hpq : p - iFin.val < a - iFin.val + 1 ∧
          q - runStart depR lFin < runEnd depR lFin - runStart depR lFin + 1 then
        (barMergeDP (a - iFin.val) (runEnd depR lFin - runStart depR lFin)
          (shiftCostL cL (Nat.le_of_lt_succ iFin.isLt) le_rfl
            (runStart_le_runEnd hinc lFin) (runEnd_le depR lFin))
          (shiftCostR cR (Nat.le_of_lt_succ iFin.isLt) le_rfl
            (runStart_le_runEnd hinc lFin) (runEnd_le depR lFin))).ret
          ⟨p - iFin.val, hpq.1⟩ ⟨q - runStart depR lFin, hpq.2⟩
      else 0 := by
    intro lFin r
    induction r with
    | zero => intro _ _ h; omega
    | succ r ih =>
      intro hr iFin hilt
      simp only [computeRunTablesR.loopI, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hieq : iFin.val = r
      · rw [ite_eq_left hieq]
        have heq : iFin = ⟨r, hr⟩ := Fin.ext hieq
        subst heq; rfl
      · rw [ite_eq_right hieq]
        exact ih (Nat.le_of_succ_le hr) iFin (by omega)
  have haux : ∀ (m : ℕ) (hm : m ≤ depR.length + 1) (lFin : Fin (depR.length + 1)),
      lFin.val < m →
      (computeRunTablesR cL cR depR hinc m hm).ret lFin i p q =
        (computeRunTablesR.loopI cL cR (runStart depR lFin) (runEnd depR lFin)
          (runStart_le_runEnd hinc lFin) (runEnd_le depR lFin) (a + 1) le_rfl).ret i p q := by
    intro m
    induction m with
    | zero => intro _ _ h; omega
    | succ m ih =>
      intro hm lFin hllt
      simp only [computeRunTablesR, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hleq : lFin.val = m
      · rw [ite_eq_left hleq]
        have heq : lFin = ⟨m, hm⟩ := Fin.ext hleq
        subst heq; rfl
      · rw [ite_eq_right hleq]
        exact ih (Nat.le_of_succ_le hm) lFin (by omega)
  rw [haux (depR.length + 1) le_rfl l l.isLt, hloop_ret l (a + 1) le_rfl i i.isLt]
  have hpq : p - i.val < a - i.val + 1 ∧
      q - runStart depR l < runEnd depR l - runStart depR l + 1 := by omega
  rw [dite_eq_left hpq]
  exact barMergeDP_shift_ret cL cR (Nat.le_of_lt_succ i.isLt) le_rfl
    (runStart_le_runEnd hinc l) (runEnd_le depR l) hi hp hj hq

/-- Precomputes all DL-free sub-rectangle tables `BarSegTables` for a bar in
`≤ (a + 1)(b + 1)^2 + (b + 1)(a + 1)^2` ticks. -/
noncomputable def precomputeBarSegs {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ)
    (depL : List (Fin a)) (hincL : depL.Pairwise (· < ·))
    (depR : List (Fin b)) (hincR : depR.Pairwise (· < ·)) :
    TimeM ℕ (BarSegTables a b depL.length depR.length) := do
  let tL ← computeRunTablesL cL cR depL hincL (depL.length + 1) le_rfl
  let tR ← computeRunTablesR cL cR depR hincR (depR.length + 1) le_rfl
  pure ⟨tL, tR⟩

/-- Time bound for `precomputeBarSegs`: `≤ (a + 1)(b + 1)^2 + (b + 1)(a + 1)^2`. -/
lemma precomputeBarSegs_time_le {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ)
    (depL : List (Fin a)) (hincL : depL.Pairwise (· < ·))
    (depR : List (Fin b)) (hincR : depR.Pairwise (· < ·)) :
    (precomputeBarSegs cL cR depL hincL depR hincR).time ≤
      (a + 1) * (b + 1) ^ 2 + (b + 1) * (a + 1) ^ 2 := by
  simp only [precomputeBarSegs, TimeM.time_bind, TimeM.time_pure, add_zero]
  exact Nat.add_le_add (computeRunTablesL_time_le cL cR depL hincL)
    (computeRunTablesR_time_le cL cR depR hincR)

/-- Correctness of `precomputeBarSegs`: both `tblL` and `tblR` return exact `subRectOpt`. -/
lemma precomputeBarSegs_ret {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ)
    (depL : List (Fin a)) (hincL : depL.Pairwise (· < ·))
    (depR : List (Fin b)) (hincR : depR.Pairwise (· < ·)) :
    let T := (precomputeBarSegs cL cR depL hincL depR hincR).ret
    (∀ (k : Fin (depL.length + 1)) (j : Fin (b + 1)) (p q : ℕ)
      (hi : runStart depL k ≤ p) (hp : p ≤ runEnd depL k) (hj : j.val ≤ q) (hq : q ≤ b),
      T.tblL k j p q = subRectOpt cL cR hi (hp.trans (runEnd_le depL k)) hj hq) ∧
    (∀ (l : Fin (depR.length + 1)) (i : Fin (a + 1)) (p q : ℕ)
      (hi : i.val ≤ p) (hp : p ≤ a) (hj : runStart depR l ≤ q) (hq : q ≤ runEnd depR l),
      T.tblR l i p q = subRectOpt cL cR hi hp hj (hq.trans (runEnd_le depR l))) :=
  ⟨computeRunTablesL_ret cL cR depL hincL, computeRunTablesR_ret cL cR depR hincR⟩

/-! ### 2. `O(δ)` Merge-Based Independent Cost `evalILState` -/

private inductive SegOrigin (dL dR : ℕ) : Type
  | init : SegOrigin dL dR
  | afterL (r : Fin dL) : SegOrigin dL dR
  | afterR (s : Fin dR) : SegOrigin dL dR

private def checkMonoFin {m : ℕ} : (k : ℕ) → (Fin k → Fin m) → TimeM ℕ Bool
  | 0, _ => do TimeM.tick 1; pure true
  | 1, _ => do TimeM.tick 1; pure true
  | k + 2, f => do
    let prev ← checkMonoFin (k + 1) (fun i => f i.castSucc)
    TimeM.tick 1
    pure (prev && decide (f ⟨k, by omega⟩ ≤ f ⟨k + 1, by omega⟩))

private lemma checkMonoFin_time {m : ℕ} (k : ℕ) (f : Fin k → Fin m) :
    (checkMonoFin k f).time ≤ k + 1 := by
  induction k with
  | zero => simp [checkMonoFin]
  | succ k ih =>
    cases k with
    | zero => simp [checkMonoFin]
    | succ k =>
      simp only [checkMonoFin, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have := ih (fun i => f i.castSucc)
      omega

private lemma checkMonoFin_ret_iff {m : ℕ} (k : ℕ) (f : Fin k → Fin m) :
    (checkMonoFin k f).ret = true ↔ ∀ i j : Fin k, i ≤ j → f i ≤ f j := by
  induction k with
  | zero =>
    simp only [checkMonoFin, TimeM.ret_bind, TimeM.ret_pure, true_iff]
    intro i; exact Fin.elim0 i
  | succ k ih =>
    cases k with
    | zero =>
      simp only [checkMonoFin, TimeM.ret_bind, TimeM.ret_pure, true_iff]
      intro i j _; have : i = j := Fin.ext (by omega); subst this; exact le_rfl
    | succ k =>
      simp only [checkMonoFin, TimeM.ret_bind, TimeM.ret_pure, Bool.and_eq_true, decide_eq_true_eq,
        ih]
      constructor
      · rintro ⟨hprev, hlast⟩ i j hij
        by_cases hj : j.val = k + 1
        · have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext hj
          rw [hjeq]
          by_cases hi : i.val = k + 1
          · have hieq : i = ⟨k + 1, by omega⟩ := Fin.ext hi
            rw [hieq]
          · have hi_le : (⟨i.val, by omega⟩ : Fin (k + 1)) ≤ ⟨k, by omega⟩ := by
              change i.val ≤ k; omega
            exact (hprev ⟨i.val, by omega⟩ ⟨k, by omega⟩ hi_le).trans hlast
        · exact hprev ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      · intro hall
        exact ⟨fun i j hij => hall i.castSucc j.castSucc hij,
          hall ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (by change k ≤ k + 1; omega)⟩

private noncomputable def lookupSeg {a b dL dR : ℕ} (T : BarSegTables a b dL dR)
    (orig : SegOrigin dL dR) (curX curY p q : ℕ) : TimeM ℕ ℝ := do
  TimeM.tick 1
  match orig with
  | .init =>
    if h : curY < b + 1 then pure (T.tblL 0 ⟨curY, h⟩ p q) else pure 0
  | .afterL r =>
    if h : curY < b + 1 then pure (T.tblL r.succ ⟨curY, h⟩ p q) else pure 0
  | .afterR s =>
    if h : curX < a + 1 then pure (T.tblR s.succ ⟨curX, h⟩ p q) else pure 0

private lemma lookupSeg_time {a b dL dR : ℕ} (T : BarSegTables a b dL dR)
    (orig : SegOrigin dL dR) (curX curY p q : ℕ) :
    (lookupSeg T orig curX curY p q).time = 1 := by
  unfold lookupSeg
  cases orig <;> simp only [TimeM.time_bind, TimeM.time_tick] <;> split_ifs <;> simp

private noncomputable def mergeILAux {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (T : BarSegTables a b depL.length depR.length)
    (S : BarState a b depL.length depR.length) :
    (rem : ℕ) → (i j : ℕ) → (depL.length - i) + (depR.length - j) = rem →
    SegOrigin depL.length depR.length → ℕ → ℕ → TimeM ℕ (WithTop ℝ)
  | 0, _, _, _, orig, curX, curY =>
    if curX ≤ a ∧ curY ≤ b then do
      let w ← lookupSeg T orig curX curY a b
      pure (w : WithTop ℝ)
    else do
      TimeM.tick 1
      pure ⊤
  | rem + 1, i, j, hrem, orig, curX, curY =>
    if hi : i < depL.length then
      if hj : j < depR.length then
        let pL := (depL[i]'hi).val
        let qL := (S.1 ⟨i, hi⟩).val
        let pR := (S.2 ⟨j, hj⟩).val
        let qR := (depR[j]'hj).val
        if pL + qL ≤ pR + qR then
          if curX ≤ pL ∧ curY ≤ qL ∧ qL ≤ qR then do
            let w ← lookupSeg T orig curX curY pL qL
            let rest ← mergeILAux depL depR T S rem (i + 1) j (by omega)
              (.afterL ⟨i, hi⟩) (pL + 1) qL
            pure ((w : WithTop ℝ) + rest)
          else do TimeM.tick 1; pure ⊤
        else
          if curX ≤ pR ∧ curY ≤ qR ∧ pR ≤ pL then do
            let w ← lookupSeg T orig curX curY pR qR
            let rest ← mergeILAux depL depR T S rem i (j + 1) (by omega)
              (.afterR ⟨j, hj⟩) pR (qR + 1)
            pure ((w : WithTop ℝ) + rest)
          else do TimeM.tick 1; pure ⊤
      else
        let pL := (depL[i]'hi).val
        let qL := (S.1 ⟨i, hi⟩).val
        if curX ≤ pL ∧ curY ≤ qL then do
          let w ← lookupSeg T orig curX curY pL qL
          let rest ← mergeILAux depL depR T S rem (i + 1) j (by omega)
            (.afterL ⟨i, hi⟩) (pL + 1) qL
          pure ((w : WithTop ℝ) + rest)
        else do TimeM.tick 1; pure ⊤
    else if hj : j < depR.length then
      let pR := (S.2 ⟨j, hj⟩).val
      let qR := (depR[j]'hj).val
      if curX ≤ pR ∧ curY ≤ qR then do
        let w ← lookupSeg T orig curX curY pR qR
        let rest ← mergeILAux depL depR T S rem i (j + 1) (by omega)
          (.afterR ⟨j, hj⟩) pR (qR + 1)
        pure ((w : WithTop ℝ) + rest)
      else do TimeM.tick 1; pure ⊤
    else by
      exfalso; omega

private lemma mergeILAux_time_le {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (T : BarSegTables a b depL.length depR.length)
    (S : BarState a b depL.length depR.length)
    (rem i j : ℕ) (hrem : (depL.length - i) + (depR.length - j) = rem)
    (orig : SegOrigin depL.length depR.length) (curX curY : ℕ) :
    (mergeILAux depL depR T S rem i j hrem orig curX curY).time ≤ rem + 1 := by
  induction rem generalizing i j orig curX curY with
  | zero =>
    unfold mergeILAux
    split_ifs <;> simp [lookupSeg_time]
  | succ rem ih =>
    unfold mergeILAux
    by_cases hi : i < depL.length
    · rw [dite_eq_left hi]
      by_cases hj : j < depR.length
      · rw [dite_eq_left hj]
        by_cases hcmp : (depL[i]'hi).val + (S.1 ⟨i, hi⟩).val ≤
            (S.2 ⟨j, hj⟩).val + (depR[j]'hj).val
        · rw [ite_eq_left hcmp]
          split_ifs
          · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, lookupSeg_time]
            have := ih (i + 1) j (by omega) (.afterL ⟨i, hi⟩) ((depL[i]'hi).val + 1)
              (S.1 ⟨i, hi⟩).val
            omega
          · simp
        · rw [ite_eq_right hcmp]
          split_ifs
          · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, lookupSeg_time]
            have := ih i (j + 1) (by omega) (.afterR ⟨j, hj⟩) (S.2 ⟨j, hj⟩).val
              ((depR[j]'hj).val + 1)
            omega
          · simp
      · rw [dite_eq_right hj]; dsimp only
        split_ifs
        · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, lookupSeg_time]
          have := ih (i + 1) j (by omega) (.afterL ⟨i, hi⟩) ((depL[i]'hi).val + 1)
            (S.1 ⟨i, hi⟩).val
          omega
        · simp
    · rw [dite_eq_right hi]
      have hj : j < depR.length := by omega
      rw [dite_eq_left hj]; dsimp only
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero, lookupSeg_time]
        have := ih i (j + 1) (by omega) (.afterR ⟨j, hj⟩) (S.2 ⟨j, hj⟩).val
          ((depR[j]'hj).val + 1)
        omega
      · simp

/-- Evaluates the optimal independent-block cost `IL(S)` for state `S` using precomputed tables `T`
in `≤ 2 * (dL + dR) + 3` ticks (`O(δ)`). Returns `⊤` iff no `BarStacking a b` realizes `S`. -/
noncomputable def evalILState {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (T : BarSegTables a b depL.length depR.length)
    (S : BarState a b depL.length depR.length) : TimeM ℕ (WithTop ℝ) := do
  let mL ← checkMonoFin depL.length S.1
  let mR ← checkMonoFin depR.length S.2
  if mL && mR then
    mergeILAux depL depR T S (depL.length + depR.length) 0 0 (by omega) .init 0 0
  else
    pure ⊤

/-- Time bound for `evalILState`: `≤ 2 * (dL + dR) + 3` ticks. -/
lemma evalILState_time_le {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (T : BarSegTables a b depL.length depR.length)
    (S : BarState a b depL.length depR.length) :
    (evalILState depL depR T S).time ≤ 2 * (depL.length + depR.length) + 3 := by
  unfold evalILState
  simp only [TimeM.time_bind]
  have h1 := checkMonoFin_time depL.length S.1
  have h2 := checkMonoFin_time depR.length S.2
  split_ifs
  · have h3 := mergeILAux_time_le depL depR T S
      (depL.length + depR.length) 0 0 (by omega) .init 0 0
    omega
  · simp only [TimeM.time_pure]; omega

/-! ### 3. Soundness Proof of `evalILState` -/

private lemma posL_val_of_moves_eq {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (s₁ : BarStacking a₁ b₁) (s₂ : BarStacking a₂ b₂) (hm : s₁.moves = s₂.moves)
    (p₁ : Fin a₁) (p₂ : Fin a₂) (hp : p₁.val = p₂.val) :
    (s₁.posL p₁).val = (s₂.posL p₂).val := by
  subst ha; subst hb
  have hs : s₁ = s₂ := BarStacking.ext hm
  have hp' : p₁ = p₂ := Fin.ext hp
  subst hs; subst hp'; rfl

private lemma posR_val_of_moves_eq {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (s₁ : BarStacking a₁ b₁) (s₂ : BarStacking a₂ b₂) (hm : s₁.moves = s₂.moves)
    (q₁ : Fin b₁) (q₂ : Fin b₂) (hq : q₁.val = q₂.val) :
    (s₁.posR q₁).val = (s₂.posR q₂).val := by
  subst ha; subst hb
  have hs : s₁ = s₂ := BarStacking.ext hm
  have hq' : q₁ = q₂ := Fin.ext hq
  subst hs; subst hq'; rfl

private lemma posR_le_of_lt_posL {a b : ℕ} (s : BarStacking a b) (p : Fin a) (q : Fin b)
    (hq : q.val < (s.posL p).val) : (s.posR q).val ≤ p.val := by
  obtain ⟨s₁, s₂, hm⟩ := s.exists_split_at_left p
  have hseq : s = BarStacking.glueAtLeft p (s.posL p) s₁ s₂ :=
    BarStacking.ext (hm.trans (BarStacking.moves_glueAtLeft p (s.posL p) s₁ s₂).symm)
  rw [hseq, BarStacking.posR_glueAtLeft_lt p (s.posL p) s₁ s₂ q hq]
  exact Nat.le_of_lt_succ (s₁.posR ⟨q.val, hq⟩).isLt

private lemma posL_le_of_lt_posR {a b : ℕ} (s : BarStacking a b) (p : Fin a) (q : Fin b)
    (hp : p.val < (s.posR q).val) : (s.posL p).val ≤ q.val := by
  obtain ⟨s₁, s₂, hm⟩ := s.exists_split_at_right q
  have hseq : s = BarStacking.glueAtRight q (s.posR q) s₁ s₂ :=
    BarStacking.ext (hm.trans (BarStacking.moves_glueAtRight q (s.posR q) s₁ s₂).symm)
  rw [hseq, BarStacking.posL_glueAtRight_lt q (s.posR q) s₁ s₂ p hp]
  exact Nat.le_of_lt_succ (s₁.posL ⟨p.val, hp⟩).isLt

private lemma subRectCost_glueAtLeft {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) {curX curY pL qL : ℕ}
    (hx : curX ≤ pL) (hpL : pL < a) (hy : curY ≤ qL) (hqL : qL ≤ b)
    (s₁ : BarStacking (pL - curX) (qL - curY))
    (s₂ : BarStacking (a - curX - (pL - curX) - 1) (b - curY - (qL - curY)))
    (s₂' : BarStacking (a - (pL + 1)) (b - qL)) (hm : s₂'.moves = s₂.moves) :
    subRectCost cL cR (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl
        (BarStacking.glueAtLeft ⟨pL - curX, by omega⟩ ⟨qL - curY, by omega⟩ s₁ s₂) =
      cL ⟨pL, hpL⟩ ⟨qL, Nat.lt_succ_of_le hqL⟩ +
      subRectCost cL cR hx hpL.le hy hqL s₁ +
      subRectCost cL cR (Nat.succ_le_of_lt hpL) le_rfl hqL le_rfl s₂' := by
  have hbm_eq : subRectCost cL cR (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl
      (BarStacking.glueAtLeft ⟨pL - curX, by omega⟩ ⟨qL - curY, by omega⟩ s₁ s₂) =
      barMergeCost
        (shiftCostL cL (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl)
        (shiftCostR cR (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl)
        (BarStacking.glueAtLeft ⟨pL - curX, by omega⟩ ⟨qL - curY, by omega⟩ s₁ s₂) := by
    rw [barMergeCost_eq]; unfold subRectCost shiftCostL shiftCostR; rfl
  rw [hbm_eq, barMergeCost_glueAtLeft]
  have h1 : shiftCostL cL (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl
      ⟨pL - curX, by omega⟩ ⟨qL - curY, by omega⟩ =
      cL ⟨pL, hpL⟩ ⟨qL, Nat.lt_succ_of_le hqL⟩ := by
    unfold shiftCostL; congr 1 <;> ext <;> dsimp only <;> omega
  have h2 : barPrefixCost
      (shiftCostL cL (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl)
      (shiftCostR cR (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl)
      (⟨pL - curX, by omega⟩ : Fin (a - curX)).castSucc ⟨qL - curY, by omega⟩ s₁ =
      subRectCost cL cR hx hpL.le hy hqL s₁ := by
    rw [barPrefixCost_eq]; unfold subRectCost shiftCostL shiftCostR; rfl
  have h3 : barSuffixCost
      (shiftCostL cL (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl)
      (shiftCostR cR (hx.trans hpL.le) le_rfl (hy.trans hqL) le_rfl)
      ⟨a - curX - (pL - curX) - 1, by omega⟩ ⟨b - curY - (qL - curY), by omega⟩ s₂ =
      subRectCost cL cR (Nat.succ_le_of_lt hpL) le_rfl hqL le_rfl s₂' := by
    rw [barSuffixCost_eq]; unfold subRectCost shiftCostL shiftCostR
    dsimp only
    congr 1
    · refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun x _ => ?_
      have hpos := posL_val_of_moves_eq (by omega) (by omega) s₂ s₂' hm.symm
        x ((finCongr (by omega)) x) (by simp)
      congr 1
      · ext; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; omega
      · ext; dsimp only; omega
    · refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun y _ => ?_
      have hpos := posR_val_of_moves_eq (by omega) (by omega) s₂ s₂' hm.symm
        y ((finCongr (by omega)) y) (by simp)
      congr 1
      · ext; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; omega
      · ext; dsimp only; omega
  rw [h1, h2, h3]

private lemma subRectCost_glueAtRight {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ) {curX curY pR qR : ℕ}
    (hx : curX ≤ pR) (hpR : pR ≤ a) (hy : curY ≤ qR) (hqR : qR < b)
    (s₁ : BarStacking (pR - curX) (qR - curY))
    (s₂ : BarStacking (a - curX - (pR - curX)) (b - curY - (qR - curY) - 1))
    (s₂' : BarStacking (a - pR) (b - (qR + 1))) (hm : s₂'.moves = s₂.moves) :
    subRectCost cL cR (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl
        (BarStacking.glueAtRight ⟨qR - curY, by omega⟩ ⟨pR - curX, by omega⟩ s₁ s₂) =
      cR ⟨qR, hqR⟩ ⟨pR, Nat.lt_succ_of_le hpR⟩ +
      subRectCost cL cR hx hpR hy hqR.le s₁ +
      subRectCost cL cR hpR le_rfl (Nat.succ_le_of_lt hqR) le_rfl s₂' := by
  have hbm_eq : subRectCost cL cR (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl
      (BarStacking.glueAtRight ⟨qR - curY, by omega⟩ ⟨pR - curX, by omega⟩ s₁ s₂) =
      barMergeCost
        (shiftCostL cL (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl)
        (shiftCostR cR (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl)
      (BarStacking.glueAtRight ⟨qR - curY, by omega⟩ ⟨pR - curX, by omega⟩ s₁ s₂) := by
    rw [barMergeCost_eq]; unfold subRectCost shiftCostL shiftCostR; rfl
  rw [hbm_eq, barMergeCost_glueAtRight]
  have h1 : shiftCostR cR (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl
      ⟨qR - curY, by omega⟩ ⟨pR - curX, by omega⟩ =
      cR ⟨qR, hqR⟩ ⟨pR, Nat.lt_succ_of_le hpR⟩ := by
    unfold shiftCostR; congr 1 <;> ext <;> dsimp only <;> omega
  have h2 : barPrefixCost
      (shiftCostL cL (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl)
      (shiftCostR cR (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl)
      ⟨pR - curX, by omega⟩ (⟨qR - curY, by omega⟩ : Fin (b - curY)).castSucc s₁ =
      subRectCost cL cR hx hpR hy hqR.le s₁ := by
    rw [barPrefixCost_eq]; unfold subRectCost shiftCostL shiftCostR; rfl
  have h3 : barSuffixCost
      (shiftCostL cL (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl)
      (shiftCostR cR (hx.trans hpR) le_rfl (hy.trans hqR.le) le_rfl)
      ⟨a - curX - (pR - curX), by omega⟩ ⟨b - curY - (qR - curY) - 1, by omega⟩ s₂ =
      subRectCost cL cR hpR le_rfl (Nat.succ_le_of_lt hqR) le_rfl s₂' := by
    rw [barSuffixCost_eq]; unfold subRectCost shiftCostL shiftCostR
    dsimp only
    congr 1
    · refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun x _ => ?_
      have hpos := posL_val_of_moves_eq (by omega) (by omega) s₂ s₂' hm.symm
        x ((finCongr (by omega)) x) (by simp)
      congr 1
      · ext; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; omega
      · ext; dsimp only; omega
    · refine Finset.sum_equiv (finCongr (by omega)) (by simp) fun y _ => ?_
      have hpos := posR_val_of_moves_eq (by omega) (by omega) s₂ s₂' hm.symm
        y ((finCongr (by omega)) y) (by simp)
      congr 1
      · ext; simp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]; omega
      · ext; dsimp only; omega
  rw [h1, h2, h3]

/-- Predicate on suffix stackings `BarStacking (a - curX) (b - curY)` matching remaining state
entries `(i .. depL.length - 1)` and `(j .. depR.length - 1)`. -/
private def suffixMatchesState {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (S : BarState a b depL.length depR.length) (i j curX curY : ℕ)
    (hgtL : ∀ i' : Fin depL.length, i ≤ i'.val → curX ≤ (depL[i'.val]'i'.isLt).val)
    (hgtR : ∀ j' : Fin depR.length, j ≤ j'.val → curY ≤ (depR[j'.val]'j'.isLt).val)
    (s : BarStacking (a - curX) (b - curY)) : Prop :=
  (∀ (i' : Fin depL.length) (hi' : i ≤ i'.val),
    curY + (s.posL ⟨(depL[i'.val]'i'.isLt).val - curX, by
      have := (depL[i'.val]'i'.isLt).isLt; have := hgtL i' hi'; omega⟩).val = (S.1 i').val) ∧
  (∀ (j' : Fin depR.length) (hj' : j ≤ j'.val),
    curX + (s.posR ⟨(depR[j'.val]'j'.isLt).val - curY, by
      have := (depR[j'.val]'j'.isLt).isLt; have := hgtR j' hj'; omega⟩).val = (S.2 j').val)

private noncomputable def suffixFilter {a b : ℕ} (depL : List (Fin a)) (depR : List (Fin b))
    (S : BarState a b depL.length depR.length) (i j curX curY : ℕ)
    (hgtL : ∀ i' : Fin depL.length, i ≤ i'.val → curX ≤ (depL[i'.val]'i'.isLt).val)
    (hgtR : ∀ j' : Fin depR.length, j ≤ j'.val → curY ≤ (depR[j'.val]'j'.isLt).val) :
    Finset (BarStacking (a - curX) (b - curY)) :=
  @Finset.filter _ (suffixMatchesState depL depR S i j curX curY hgtL hgtR)
    (fun _ => Classical.propDecidable _) Finset.univ

private lemma mem_suffixFilter {a b : ℕ} {depL : List (Fin a)} {depR : List (Fin b)}
    {S : BarState a b depL.length depR.length} {i j curX curY : ℕ}
    {hgtL : ∀ i' : Fin depL.length, i ≤ i'.val → curX ≤ (depL[i'.val]'i'.isLt).val}
    {hgtR : ∀ j' : Fin depR.length, j ≤ j'.val → curY ≤ (depR[j'.val]'j'.isLt).val}
    {s : BarStacking (a - curX) (b - curY)} :
    s ∈ suffixFilter depL depR S i j curX curY hgtL hgtR ↔
      suffixMatchesState depL depR S i j curX curY hgtL hgtR s := by
  unfold suffixFilter
  let _ : DecidablePred (suffixMatchesState depL depR S i j curX curY hgtL hgtR) :=
    fun _ => Classical.propDecidable _
  simp

private lemma suffixInf_split_left {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ)
    (depL : List (Fin a)) (depR : List (Fin b))
    (S : BarState a b depL.length depR.length)
    {i j curX curY : ℕ} (hi : i < depL.length)
    (hcx : curX ≤ (depL[i]'hi).val) (hcy : curY ≤ (S.1 ⟨i, hi⟩).val)
    (hcurX : curX ≤ a) (hcurY : curY ≤ b)
    (hc0 : cL (depL[i]'hi) (S.1 ⟨i, hi⟩) = 0)
    (hgtL : ∀ i' : Fin depL.length, i ≤ i'.val → curX ≤ (depL[i'.val]'i'.isLt).val)
    (hgtR : ∀ j' : Fin depR.length, j ≤ j'.val → curY ≤ (depR[j'.val]'j'.isLt).val)
    (hgtL' : ∀ i' : Fin depL.length, i + 1 ≤ i'.val →
      (depL[i]'hi).val + 1 ≤ (depL[i'.val]'i'.isLt).val)
    (hgtR' : ∀ j' : Fin depR.length, j ≤ j'.val →
      (S.1 ⟨i, hi⟩).val ≤ (depR[j'.val]'j'.isLt).val) :
    let pL := (depL[i]'hi).val
    let qL := (S.1 ⟨i, hi⟩).val
    (subRectOpt cL cR hcx (depL[i]'hi).isLt.le hcy (Nat.le_of_lt_succ (S.1 ⟨i, hi⟩).isLt) :
        WithTop ℝ) +
      finsetInfTop (suffixFilter depL depR S (i + 1) j (pL + 1) qL hgtL' hgtR')
        (fun s => (subRectCost cL cR (depL[i]'hi).isLt le_rfl
          (Nat.le_of_lt_succ (S.1 ⟨i, hi⟩).isLt) le_rfl s : WithTop ℝ)) =
      finsetInfTop (suffixFilter depL depR S i j curX curY hgtL hgtR)
        (fun s => (subRectCost cL cR hcurX le_rfl hcurY le_rfl s : WithTop ℝ)) := by
  dsimp only
  set pL := (depL[i]'hi).val
  set qL := (S.1 ⟨i, hi⟩).val
  have hpL_lt : pL < a := (depL[i]'hi).isLt
  have hqL_le : qL ≤ b := Nat.le_of_lt_succ (S.1 ⟨i, hi⟩).isLt
  set F := suffixFilter depL depR S i j curX curY hgtL hgtR
  set F' := suffixFilter depL depR S (i + 1) j (pL + 1) qL hgtL' hgtR'
  apply le_antisymm
  · refine le_finsetInfTop fun s hs => ?_
    have hsF := mem_suffixFilter.1 hs
    have hpos : (s.posL ⟨pL - curX, by omega⟩).val = qL - curY := by
      have h1 : curY + (s.posL ⟨pL - curX, by omega⟩).val = qL := hsF.1 ⟨i, hi⟩ le_rfl
      omega
    obtain ⟨s₁, s₂, hm⟩ := s.exists_split_at_left ⟨pL - curX, by omega⟩
    let s₁' : BarStacking (pL - curX) (qL - curY) :=
      ⟨s₁.moves, s₁.count_false, by rw [s₁.count_true, hpos]⟩
    let s₂a : BarStacking (a - curX - (pL - curX) - 1) (b - curY - (qL - curY)) :=
      ⟨s₂.moves, s₂.count_false, by rw [s₂.count_true, hpos]⟩
    let s₂' : BarStacking (a - (pL + 1)) (b - qL) :=
      ⟨s₂.moves, by rw [s₂.count_false]; dsimp only; omega,
        by rw [s₂.count_true, hpos]; omega⟩
    have hseq : s =
        BarStacking.glueAtLeft ⟨pL - curX, by omega⟩ ⟨qL - curY, by omega⟩ s₁' s₂a :=
      BarStacking.ext (hm.trans (BarStacking.moves_glueAtLeft
        (⟨pL - curX, by omega⟩ : Fin (a - curX)) ⟨qL - curY, by omega⟩ s₁' s₂a).symm)
    have hs₂' : s₂' ∈ F' := by
      refine mem_suffixFilter.2 ⟨?_, ?_⟩
      · intro i' hi'
        have h1 := hsF.1 i' (by omega)
        have hlt_i : pL - curX < (depL[i'.val]'i'.isLt).val - curX := by
          have := hgtL' i' hi'; omega
        rw [hseq, BarStacking.posL_glueAtLeft_gt _ _ _ _ _ hlt_i] at h1
        have hpos_eq := posL_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
          ⟨(depL[i'.val]'i'.isLt).val - curX - (pL - curX) - 1, by
            have := (depL[i'.val]'i'.isLt).isLt; omega⟩
          ⟨(depL[i'.val]'i'.isLt).val - (pL + 1), by
            have := (depL[i'.val]'i'.isLt).isLt; omega⟩ (by dsimp only; omega)
        dsimp only at h1; rw [hpos_eq] at h1; omega
      · intro j' hj'
        have h1 := hsF.2 j' hj'
        have hj'ge : qL ≤ (depR[j'.val]'j'.isLt).val := hgtR' j' hj'
        have hle_j : qL - curY ≤ (depR[j'.val]'j'.isLt).val - curY := by omega
        rw [hseq, BarStacking.posR_glueAtLeft_ge _ _ _ _ _ hle_j] at h1
        dsimp only at h1
        have hpos_eq := posR_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
          ⟨(depR[j'.val]'j'.isLt).val - curY - (qL - curY), by
            have := (depR[j'.val]'j'.isLt).isLt; omega⟩
          ⟨(depR[j'.val]'j'.isLt).val - qL, by
            have := (depR[j'.val]'j'.isLt).isLt; omega⟩ (by dsimp only; omega)
        rw [hpos_eq] at h1; omega
    have hcost := subRectCost_glueAtLeft cL cR hcx hpL_lt hcy hqL_le s₁' s₂a s₂' rfl
    rw [hseq, hcost, hc0, zero_add, WithTop.coe_add]
    exact add_le_add
      (WithTop.coe_le_coe.2 (Finset.inf'_le _ (Finset.mem_univ s₁')))
      (finsetInfTop_le hs₂')
  · rcases F'.eq_empty_or_nonempty with hF'e | hF'ne
    · rw [hF'e, finsetInfTop_empty, WithTop.add_top]; exact le_top
    · obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (subRectCost cL cR hcx hpL_lt.le hcy hqL_le)
      rw [finsetInfTop_coe hF'ne]
      obtain ⟨s₂', hs₂'m, hs₂'⟩ := Finset.exists_mem_eq_inf' hF'ne
        (subRectCost cL cR (Nat.succ_le_of_lt hpL_lt) le_rfl hqL_le le_rfl)
      let s₂a : BarStacking (a - curX - (pL - curX) - 1) (b - curY - (qL - curY)) :=
        ⟨s₂'.moves, by rw [s₂'.count_false]; omega, by rw [s₂'.count_true]; omega⟩
      let s := BarStacking.glueAtLeft ⟨pL - curX, by omega⟩ ⟨qL - curY, by omega⟩ s₁ s₂a
      have hsF : s ∈ F := by
        have hF'm := mem_suffixFilter.1 hs₂'m
        refine mem_suffixFilter.2 ⟨?_, ?_⟩
        · intro i' hi'
          by_cases heq : i'.val = i
          · have hieq : i' = ⟨i, hi⟩ := Fin.ext heq; subst hieq
            have hval : (s.posL ⟨pL - curX, by omega⟩).val = qL - curY :=
              congrArg Fin.val (BarStacking.posL_glueAtLeft_self
                (⟨pL - curX, by omega⟩ : Fin (a - curX)) ⟨qL - curY, by omega⟩ s₁ s₂a)
            change curY + (s.posL ⟨pL - curX, by omega⟩).val = qL; omega
          · have hlt_i : pL - curX < (depL[i'.val]'i'.isLt).val - curX := by
              have := hgtL' i' (by omega); omega
            rw [BarStacking.posL_glueAtLeft_gt _ _ _ _ _ hlt_i]
            have h1 := hF'm.1 i' (by omega)
            have hpos_eq := posL_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
              ⟨(depL[i'.val]'i'.isLt).val - curX - (pL - curX) - 1, by
                have := (depL[i'.val]'i'.isLt).isLt; omega⟩
              ⟨(depL[i'.val]'i'.isLt).val - (pL + 1), by
                have := (depL[i'.val]'i'.isLt).isLt; omega⟩ (by dsimp only; omega)
            dsimp only; rw [hpos_eq]; omega
        · intro j' hj'
          have hj'ge : qL ≤ (depR[j'.val]'j'.isLt).val := hgtR' j' hj'
          have hle_j : qL - curY ≤ (depR[j'.val]'j'.isLt).val - curY := by omega
          rw [BarStacking.posR_glueAtLeft_ge _ _ _ _ _ hle_j]
          dsimp only
          have h1 := hF'm.2 j' hj'
          have hpos_eq := posR_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
            ⟨(depR[j'.val]'j'.isLt).val - curY - (qL - curY), by
              have := (depR[j'.val]'j'.isLt).isLt; omega⟩
            ⟨(depR[j'.val]'j'.isLt).val - qL, by
              have := (depR[j'.val]'j'.isLt).isLt; omega⟩ (by dsimp only; omega)
          rw [hpos_eq]; omega
      have hcost := subRectCost_glueAtLeft cL cR hcx hpL_lt hcy hqL_le s₁ s₂a s₂' rfl
      have hle := finsetInfTop_le (f := fun s =>
        (subRectCost cL cR hcurX le_rfl hcurY le_rfl s : WithTop ℝ)) hsF
      rw [hcost, hc0, zero_add] at hle
      unfold subRectOpt
      rw [← WithTop.coe_add, hs₁, hs₂']
      exact hle

private lemma suffixInf_split_right {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ)
    (depL : List (Fin a)) (depR : List (Fin b))
    (S : BarState a b depL.length depR.length)
    {i j curX curY : ℕ} (hj : j < depR.length)
    (hcx : curX ≤ (S.2 ⟨j, hj⟩).val) (hcy : curY ≤ (depR[j]'hj).val)
    (hcurX : curX ≤ a) (hcurY : curY ≤ b)
    (hc0 : cR (depR[j]'hj) (S.2 ⟨j, hj⟩) = 0)
    (hgtL : ∀ i' : Fin depL.length, i ≤ i'.val → curX ≤ (depL[i'.val]'i'.isLt).val)
    (hgtR : ∀ j' : Fin depR.length, j ≤ j'.val → curY ≤ (depR[j'.val]'j'.isLt).val)
    (hgtL' : ∀ i' : Fin depL.length, i ≤ i'.val →
      (S.2 ⟨j, hj⟩).val ≤ (depL[i'.val]'i'.isLt).val)
    (hgtR' : ∀ j' : Fin depR.length, j + 1 ≤ j'.val →
      (depR[j]'hj).val + 1 ≤ (depR[j'.val]'j'.isLt).val) :
    let pR := (S.2 ⟨j, hj⟩).val
    let qR := (depR[j]'hj).val
    (subRectOpt cL cR hcx (Nat.le_of_lt_succ (S.2 ⟨j, hj⟩).isLt) hcy (depR[j]'hj).isLt.le :
        WithTop ℝ) +
      finsetInfTop (suffixFilter depL depR S i (j + 1) pR (qR + 1) hgtL' hgtR')
        (fun s => (subRectCost cL cR (Nat.le_of_lt_succ (S.2 ⟨j, hj⟩).isLt) le_rfl
          (depR[j]'hj).isLt le_rfl s : WithTop ℝ)) =
      finsetInfTop (suffixFilter depL depR S i j curX curY hgtL hgtR)
        (fun s => (subRectCost cL cR hcurX le_rfl hcurY le_rfl s : WithTop ℝ)) := by
  dsimp only
  set pR := (S.2 ⟨j, hj⟩).val
  set qR := (depR[j]'hj).val
  have hpR_le : pR ≤ a := Nat.le_of_lt_succ (S.2 ⟨j, hj⟩).isLt
  have hqR_lt : qR < b := (depR[j]'hj).isLt
  set F := suffixFilter depL depR S i j curX curY hgtL hgtR
  set F' := suffixFilter depL depR S i (j + 1) pR (qR + 1) hgtL' hgtR'
  apply le_antisymm
  · refine le_finsetInfTop fun s hs => ?_
    have hsF := mem_suffixFilter.1 hs
    have hpos : (s.posR ⟨qR - curY, by omega⟩).val = pR - curX := by
      have h1 : curX + (s.posR ⟨qR - curY, by omega⟩).val = pR := hsF.2 ⟨j, hj⟩ le_rfl
      omega
    obtain ⟨s₁, s₂, hm⟩ := s.exists_split_at_right ⟨qR - curY, by omega⟩
    let s₁' : BarStacking (pR - curX) (qR - curY) :=
      ⟨s₁.moves, by rw [s₁.count_false, hpos], s₁.count_true⟩
    let s₂a : BarStacking (a - curX - (pR - curX)) (b - curY - (qR - curY) - 1) :=
      ⟨s₂.moves, by rw [s₂.count_false, hpos], s₂.count_true⟩
    let s₂' : BarStacking (a - pR) (b - (qR + 1)) :=
      ⟨s₂.moves, by rw [s₂.count_false, hpos]; omega,
        by rw [s₂.count_true]; dsimp only; omega⟩
    have hseq : s =
        BarStacking.glueAtRight ⟨qR - curY, by omega⟩ ⟨pR - curX, by omega⟩ s₁' s₂a :=
      BarStacking.ext (hm.trans (BarStacking.moves_glueAtRight
        (⟨qR - curY, by omega⟩ : Fin (b - curY)) ⟨pR - curX, by omega⟩ s₁' s₂a).symm)
    have hs₂' : s₂' ∈ F' := by
      refine mem_suffixFilter.2 ⟨?_, ?_⟩
      · intro i' hi'
        have h1 := hsF.1 i' hi'
        have hi'ge : pR ≤ (depL[i'.val]'i'.isLt).val := hgtL' i' hi'
        have hle_i : pR - curX ≤ (depL[i'.val]'i'.isLt).val - curX := by omega
        rw [hseq, BarStacking.posL_glueAtRight_ge _ _ _ _ _ hle_i] at h1
        dsimp only at h1
        have hpos_eq := posL_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
          ⟨(depL[i'.val]'i'.isLt).val - curX - (pR - curX), by
            have := (depL[i'.val]'i'.isLt).isLt; omega⟩
          ⟨(depL[i'.val]'i'.isLt).val - pR, by
            have := (depL[i'.val]'i'.isLt).isLt; omega⟩ (by dsimp only; omega)
        rw [hpos_eq] at h1; omega
      · intro j' hj'
        have h1 := hsF.2 j' (by omega)
        have hlt_j : qR - curY < (depR[j'.val]'j'.isLt).val - curY := by
          have := hgtR' j' hj'; omega
        rw [hseq, BarStacking.posR_glueAtRight_gt _ _ _ _ _ hlt_j] at h1
        have hpos_eq := posR_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
          ⟨(depR[j'.val]'j'.isLt).val - curY - (qR - curY) - 1, by
            have := (depR[j'.val]'j'.isLt).isLt; omega⟩
          ⟨(depR[j'.val]'j'.isLt).val - (qR + 1), by
            have := (depR[j'.val]'j'.isLt).isLt; omega⟩ (by dsimp only; omega)
        dsimp only at h1; rw [hpos_eq] at h1; omega
    have hcost := subRectCost_glueAtRight cL cR hcx hpR_le hcy hqR_lt s₁' s₂a s₂' rfl
    rw [hseq, hcost, hc0, zero_add, WithTop.coe_add]
    exact add_le_add
      (WithTop.coe_le_coe.2 (Finset.inf'_le _ (Finset.mem_univ s₁')))
      (finsetInfTop_le hs₂')
  · rcases F'.eq_empty_or_nonempty with hF'e | hF'ne
    · rw [hF'e, finsetInfTop_empty, WithTop.add_top]; exact le_top
    · obtain ⟨s₁, _, hs₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (subRectCost cL cR hcx hpR_le hcy hqR_lt.le)
      rw [finsetInfTop_coe hF'ne]
      obtain ⟨s₂', hs₂'m, hs₂'⟩ := Finset.exists_mem_eq_inf' hF'ne
        (subRectCost cL cR hpR_le le_rfl (Nat.succ_le_of_lt hqR_lt) le_rfl)
      let s₂a : BarStacking (a - curX - (pR - curX)) (b - curY - (qR - curY) - 1) :=
        ⟨s₂'.moves, by rw [s₂'.count_false]; omega, by rw [s₂'.count_true]; omega⟩
      let s :=
        BarStacking.glueAtRight ⟨qR - curY, by omega⟩ ⟨pR - curX, by omega⟩ s₁ s₂a
      have hsF : s ∈ F := by
        have hF'm := mem_suffixFilter.1 hs₂'m
        refine mem_suffixFilter.2 ⟨?_, ?_⟩
        · intro i' hi'
          have hi'ge : pR ≤ (depL[i'.val]'i'.isLt).val := hgtL' i' hi'
          have hle_i : pR - curX ≤ (depL[i'.val]'i'.isLt).val - curX := by omega
          rw [BarStacking.posL_glueAtRight_ge _ _ _ _ _ hle_i]
          dsimp only
          have h1 := hF'm.1 i' hi'
          have hpos_eq := posL_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
            ⟨(depL[i'.val]'i'.isLt).val - curX - (pR - curX), by
              have := (depL[i'.val]'i'.isLt).isLt; omega⟩
            ⟨(depL[i'.val]'i'.isLt).val - pR, by
              have := (depL[i'.val]'i'.isLt).isLt; omega⟩ (by dsimp only; omega)
          rw [hpos_eq]; omega
        · intro j' hj'
          by_cases heq : j'.val = j
          · have hjeq : j' = ⟨j, hj⟩ := Fin.ext heq; subst hjeq
            have hval : (s.posR ⟨qR - curY, by omega⟩).val = pR - curX :=
              congrArg Fin.val (BarStacking.posR_glueAtRight_self
                (⟨qR - curY, by omega⟩ : Fin (b - curY)) ⟨pR - curX, by omega⟩ s₁ s₂a)
            change curX + (s.posR ⟨qR - curY, by omega⟩).val = pR; omega
          · have hlt_j : qR - curY < (depR[j'.val]'j'.isLt).val - curY := by
              have := hgtR' j' (by omega); omega
            rw [BarStacking.posR_glueAtRight_gt _ _ _ _ _ hlt_j]
            have h1 := hF'm.2 j' (by omega)
            have hpos_eq := posR_val_of_moves_eq (by omega) (by omega) s₂a s₂' rfl
              ⟨(depR[j'.val]'j'.isLt).val - curY - (qR - curY) - 1, by
                have := (depR[j'.val]'j'.isLt).isLt; omega⟩
              ⟨(depR[j'.val]'j'.isLt).val - (qR + 1), by
                have := (depR[j'.val]'j'.isLt).isLt; omega⟩ (by dsimp only; omega)
            dsimp only; rw [hpos_eq]; omega
      have hcost := subRectCost_glueAtRight cL cR hcx hpR_le hcy hqR_lt s₁ s₂a s₂' rfl
      have hle := finsetInfTop_le (f := fun s =>
        (subRectCost cL cR hcurX le_rfl hcurY le_rfl s : WithTop ℝ)) hsF
      rw [hcost, hc0, zero_add] at hle
      unfold subRectOpt
      rw [← WithTop.coe_add, hs₁, hs₂']
      exact hle

private lemma sub_succ_add_eq {m n i j r : ℕ} (hi : i < m)
    (h : (m - i) + (n - j) = r + 1) : (m - (i + 1)) + (n - j) = r := by omega

private lemma add_sub_succ_eq {m n i j r : ℕ} (hj : j < n)
    (h : (m - i) + (n - j) = r + 1) : (m - i) + (n - (j + 1)) = r := by omega

/-- Exact correctness of `evalILState`: computes the minimum `barMergeCost cL cR s` over all
stackings `s : BarStacking a b` realizing `S` (or `⊤` if `S` is unrealizable), whenever `cL` and
`cR` vanish on dependent blocks. -/
theorem evalILState_ret {a b : ℕ} (cL : Fin a → Fin (b + 1) → ℝ)
    (cR : Fin b → Fin (a + 1) → ℝ)
    (depL : List (Fin a)) (hincL : depL.Pairwise (· < ·))
    (depR : List (Fin b)) (hincR : depR.Pairwise (· < ·))
    (hcL0 : ∀ p ∈ depL, ∀ k, cL p k = 0)
    (hcR0 : ∀ q ∈ depR, ∀ k, cR q k = 0)
    (S : BarState a b depL.length depR.length) :
    (evalILState depL depR (precomputeBarSegs cL cR depL hincL depR hincR).ret S).ret =
      finsetInfTop
        (Finset.univ.filter fun s : BarStacking a b => extractBarState depL depR s = S)
        (fun s => (barMergeCost cL cR s : WithTop ℝ)) := by
  set T := (precomputeBarSegs cL cR depL hincL depR hincR).ret
  have hT := precomputeBarSegs_ret cL cR depL hincL depR hincR
  unfold evalILState
  simp only [TimeM.ret_bind]
  by_cases hmono : (∀ i₁ i₂ : Fin depL.length, i₁ ≤ i₂ → S.1 i₁ ≤ S.1 i₂) ∧
      (∀ j₁ j₂ : Fin depR.length, j₁ ≤ j₂ → S.2 j₁ ≤ S.2 j₂)
  · have hcond : ((checkMonoFin depL.length S.1).ret && (checkMonoFin depR.length S.2).ret) =
        true := by
      simp [(checkMonoFin_ret_iff _ _).2 hmono.1, (checkMonoFin_ret_iff _ _).2 hmono.2]
    rw [ite_eq_left hcond]
    have haux : ∀ (rem i j : ℕ) (hrem : (depL.length - i) + (depR.length - j) = rem)
        (hi_le : i ≤ depL.length) (hj_le : j ≤ depR.length)
        (orig : SegOrigin depL.length depR.length) (curX curY : ℕ)
        (hcurX : curX ≤ a) (hcurY : curY ≤ b)
        (horig : match orig with
          | .init => i = 0 ∧ curX = 0 ∧ curY = 0
          | .afterL r => i = r.val + 1 ∧ curX = (depL[r.val]'r.isLt).val + 1
          | .afterR s => j = s.val + 1 ∧ curY = (depR[s.val]'s.isLt).val + 1)
        (hgtL : ∀ i' : Fin depL.length, i ≤ i'.val → curX ≤ (depL[i'.val]'i'.isLt).val)
        (hgtR : ∀ j' : Fin depR.length, j ≤ j'.val → curY ≤ (depR[j'.val]'j'.isLt).val),
        (mergeILAux depL depR T S rem i j hrem orig curX curY).ret =
          finsetInfTop (suffixFilter depL depR S i j curX curY hgtL hgtR)
            (fun s => (subRectCost cL cR hcurX le_rfl hcurY le_rfl s : WithTop ℝ)) := by
      intro rem
      induction rem with
      | zero =>
        intro i j hrem hi_le hj_le orig curX curY hcurX hcurY horig hgtL hgtR
        unfold mergeILAux
        rw [ite_eq_left ⟨hcurX, hcurY⟩, TimeM.ret_bind, TimeM.ret_pure]
        have hflt : suffixFilter depL depR S i j curX curY hgtL hgtR = Finset.univ := by
          ext s
          rw [mem_suffixFilter]
          simp only [Finset.mem_univ, iff_true]
          exact ⟨fun i' hi' => by have := i'.isLt; omega,
            fun j' hj' => by have := j'.isLt; omega⟩
        rw [hflt, finsetInfTop_coe Finset.univ_nonempty, WithTop.coe_eq_coe]
        unfold lookupSeg
        cases orig with
        | init =>
          obtain ⟨_, hx0, _⟩ := horig
          simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curY < b + 1)]
          have hend : runEnd depL 0 = a := by unfold runEnd; simp [show depL.length = 0 by omega]
          have hst : runStart depL 0 = curX := by unfold runStart; simp [hx0]
          exact (hT.1 0 ⟨curY, by omega⟩ a b (by omega) (by rw [hend]) (by omega) le_rfl).trans
            (subRectOpt_congr cL cR _ hcurX le_rfl _ hcurY le_rfl hst rfl)
        | afterL r =>
          obtain ⟨hi_r, hx_r⟩ := horig
          simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curY < b + 1)]
          have hend : runEnd depL r.succ = a := by
            unfold runEnd; rw [dite_eq_right (by dsimp only [Fin.val_succ]; omega)]
          have hst : runStart depL r.succ = curX := by unfold runStart; simp [hx_r]
          exact (hT.1 r.succ ⟨curY, by omega⟩ a b (by omega) (by rw [hend])
            (by omega) le_rfl).trans
            (subRectOpt_congr cL cR _ hcurX le_rfl _ hcurY le_rfl hst rfl)
        | afterR s =>
          obtain ⟨hj_s, hy_s⟩ := horig
          simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curX < a + 1)]
          have hend : runEnd depR s.succ = b := by
            unfold runEnd; rw [dite_eq_right (by dsimp only [Fin.val_succ]; omega)]
          have hst : runStart depR s.succ = curY := by unfold runStart; simp [hy_s]
          exact (hT.2 s.succ ⟨curX, by omega⟩ a b (by omega) le_rfl (by omega)
            (by rw [hend])).trans
            (subRectOpt_congr cL cR _ hcurX le_rfl _ hcurY le_rfl rfl hst)
      | succ rem ih =>
        intro i j hrem hi_le hj_le orig curX curY hcurX hcurY horig hgtL hgtR
        have hpickL : ∀ (hi : i < depL.length) (P : Prop) [Decidable P],
            (P ↔ curX ≤ (depL[i]'hi).val ∧ curY ≤ (S.1 ⟨i, hi⟩).val ∧
              ∀ hj : j < depR.length, (S.1 ⟨i, hi⟩).val ≤ (depR[j]'hj).val) →
            (∀ hj : j < depR.length,
              (depL[i]'hi).val + (S.1 ⟨i, hi⟩).val ≤
                (S.2 ⟨j, hj⟩).val + (depR[j]'hj).val) →
            (if P then do
              let w ← lookupSeg T orig curX curY (depL[i]'hi).val (S.1 ⟨i, hi⟩).val
              let rest ← mergeILAux depL depR T S rem (i + 1) j (by omega)
                (.afterL ⟨i, hi⟩) ((depL[i]'hi).val + 1) (S.1 ⟨i, hi⟩).val
              pure ((w : WithTop ℝ) + rest)
            else do TimeM.tick 1; pure ⊤).ret =
            finsetInfTop (suffixFilter depL depR S i j curX curY hgtL hgtR)
              (fun s => (subRectCost cL cR hcurX le_rfl hcurY le_rfl s : WithTop ℝ)) := by
          intro hi P _ hP hle_R
          set pL := (depL[i]'hi).val
          set qL := (S.1 ⟨i, hi⟩).val
          have hpL_lt : pL < a := (depL[i]'hi).isLt
          have hqL_le : qL ≤ b := Nat.le_of_lt_succ (S.1 ⟨i, hi⟩).isLt
          by_cases hcondP : P
          · obtain ⟨hcx, hcy, hqL_le_R⟩ := hP.1 hcondP
            rw [ite_eq_left hcondP, TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure]
            have hseg : (lookupSeg T orig curX curY pL qL).ret =
                subRectOpt cL cR hcx hpL_lt.le hcy hqL_le := by
              unfold lookupSeg
              cases orig with
              | init =>
                obtain ⟨hi0, hx0, _⟩ := horig
                simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curY < b + 1)]
                have hend : runEnd depL 0 = pL := by
                  unfold runEnd; simp [show 0 < depL.length by omega, show i = 0 by omega, pL]
                have hst : runStart depL 0 = curX := by unfold runStart; simp [hx0]
                exact (hT.1 0 ⟨curY, by omega⟩ pL qL (by omega) (by rw [hend])
                  (by omega) hqL_le).trans
                  (subRectOpt_congr cL cR _ hcx hpL_lt.le _ hcy hqL_le hst rfl)
              | afterL r =>
                obtain ⟨hi_r, hx_r⟩ := horig
                simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curY < b + 1)]
                have hend : runEnd depL r.succ = pL := by
                  unfold runEnd
                  have hlt' : r.succ.val < depL.length := by simp [← hi_r, hi]
                  rw [dite_eq_left hlt']; simp only [pL, Fin.val_succ, ← hi_r]
                have hst : runStart depL r.succ = curX := by unfold runStart; simp [hx_r]
                exact (hT.1 r.succ ⟨curY, by omega⟩ pL qL (by omega) (by rw [hend])
                  (by omega) hqL_le).trans
                  (subRectOpt_congr cL cR _ hcx hpL_lt.le _ hcy hqL_le hst rfl)
              | afterR s =>
                obtain ⟨hj_s, hy_s⟩ := horig
                simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curX < a + 1)]
                have hq_end : qL ≤ runEnd depR s.succ := by
                  unfold runEnd
                  split_ifs with hlt_s
                  · have hj_lt : j < depR.length := by rw [hj_s]; exact hlt_s
                    simpa [hj_s] using hqL_le_R hj_lt
                  · exact hqL_le
                have hst : runStart depR s.succ = curY := by unfold runStart; simp [hy_s]
                exact (hT.2 s.succ ⟨curX, by omega⟩ pL qL (by omega) hpL_lt.le
                  (by omega) hq_end).trans
                  (subRectOpt_congr cL cR _ hcx hpL_lt.le _ hcy hqL_le rfl hst)
            have hgtL' : ∀ i' : Fin depL.length, i + 1 ≤ i'.val →
                pL + 1 ≤ (depL[i'.val]'i'.isLt).val := fun i' hi' =>
              (List.pairwise_iff_getElem.1 hincL) i i'.val hi i'.isLt (by omega)
            have hgtR' : ∀ j' : Fin depR.length, j ≤ j'.val →
                qL ≤ (depR[j'.val]'j'.isLt).val := fun j' hj' => by
              have hj_lt : j < depR.length := by have := j'.isLt; omega
              have h1 := hqL_le_R hj_lt
              by_cases heq : j = j'.val
              · have heq' : (⟨j, hj_lt⟩ : Fin depR.length) = j' := Fin.ext heq
                exact h1.trans (le_of_eq (congrArg (fun idx : Fin depR.length =>
                  (depR[idx.val]'idx.isLt).val) heq'))
              · exact h1.trans (Nat.le_of_lt ((List.pairwise_iff_getElem.1 hincR)
                  j j'.val hj_lt j'.isLt (by omega)))
            have hrest := ih (i + 1) j (sub_succ_add_eq hi hrem) hi hj_le (.afterL ⟨i, hi⟩)
              (pL + 1) qL hpL_lt hqL_le ⟨rfl, rfl⟩ hgtL' hgtR'
            rw [hseg, hrest]
            exact suffixInf_split_left cL cR depL depR S hi hcx hcy hcurX hcurY
              (hcL0 _ (List.getElem_mem hi) _) hgtL hgtR hgtL' hgtR'
          · rw [ite_eq_right hcondP, TimeM.ret_bind, TimeM.ret_pure]
            symm; rw [eq_top_iff]
            refine le_finsetInfTop fun s hs => ?_
            exfalso; apply hcondP; rw [hP]
            have hsF := mem_suffixFilter.1 hs
            have hcx : curX ≤ pL := hgtL ⟨i, hi⟩ le_rfl
            have h1 : curY + (s.posL ⟨pL - curX, by omega⟩).val = qL := hsF.1 ⟨i, hi⟩ le_rfl
            refine ⟨hcx, by omega, fun hj_lt => ?_⟩
            by_contra hgt_q
            have hcy_R : curY ≤ (depR[j]'hj_lt).val := hgtR ⟨j, hj_lt⟩ le_rfl
            have hR_lt : (depR[j]'hj_lt).val < b := (depR[j]'hj_lt).isLt
            have h2 : curX + (s.posR ⟨(depR[j]'hj_lt).val - curY, by omega⟩).val =
                (S.2 ⟨j, hj_lt⟩).val := hsF.2 ⟨j, hj_lt⟩ le_rfl
            have hcmp := hle_R hj_lt
            have hcr := posR_le_of_lt_posL s
              ⟨pL - curX, by omega⟩ ⟨(depR[j]'hj_lt).val - curY, by omega⟩
              (by dsimp only; omega)
            dsimp only at hcr; omega
        have hpickR : ∀ (hj : j < depR.length) (P : Prop) [Decidable P],
            (P ↔ curX ≤ (S.2 ⟨j, hj⟩).val ∧ curY ≤ (depR[j]'hj).val ∧
              ∀ hi : i < depL.length, (S.2 ⟨j, hj⟩).val ≤ (depL[i]'hi).val) →
            (∀ hi : i < depL.length,
              (S.2 ⟨j, hj⟩).val + (depR[j]'hj).val <
                (depL[i]'hi).val + (S.1 ⟨i, hi⟩).val) →
            (if P then do
              let w ← lookupSeg T orig curX curY (S.2 ⟨j, hj⟩).val (depR[j]'hj).val
              let rest ← mergeILAux depL depR T S rem i (j + 1) (by omega)
                (.afterR ⟨j, hj⟩) (S.2 ⟨j, hj⟩).val ((depR[j]'hj).val + 1)
              pure ((w : WithTop ℝ) + rest)
            else do TimeM.tick 1; pure ⊤).ret =
            finsetInfTop (suffixFilter depL depR S i j curX curY hgtL hgtR)
              (fun s => (subRectCost cL cR hcurX le_rfl hcurY le_rfl s : WithTop ℝ)) := by
          intro hj P _ hP hlt_L
          set pR := (S.2 ⟨j, hj⟩).val
          set qR := (depR[j]'hj).val
          have hpR_le : pR ≤ a := Nat.le_of_lt_succ (S.2 ⟨j, hj⟩).isLt
          have hqR_lt : qR < b := (depR[j]'hj).isLt
          by_cases hcondP : P
          · obtain ⟨hcx, hcy, hpR_le_L⟩ := hP.1 hcondP
            rw [ite_eq_left hcondP, TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure]
            have hseg : (lookupSeg T orig curX curY pR qR).ret =
                subRectOpt cL cR hcx hpR_le hcy hqR_lt.le := by
              unfold lookupSeg
              cases orig with
              | init =>
                obtain ⟨hi0, hx0, _⟩ := horig
                simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curY < b + 1)]
                have hp_end : pR ≤ runEnd depL 0 := by
                  unfold runEnd
                  split_ifs with hlt0
                  · have hi_lt : i < depL.length := by omega
                    simpa [hi0] using hpR_le_L hi_lt
                  · exact hpR_le
                have hst : runStart depL 0 = curX := by unfold runStart; simp [hx0]
                exact (hT.1 0 ⟨curY, by omega⟩ pR qR (by omega) hp_end
                  (by omega) hqR_lt.le).trans
                  (subRectOpt_congr cL cR _ hcx hpR_le _ hcy hqR_lt.le hst rfl)
              | afterL r =>
                obtain ⟨hi_r, hx_r⟩ := horig
                simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curY < b + 1)]
                have hp_end : pR ≤ runEnd depL r.succ := by
                  unfold runEnd
                  split_ifs with hlt_r
                  · have hi_lt : i < depL.length := by rw [hi_r]; exact hlt_r
                    simpa [hi_r] using hpR_le_L hi_lt
                  · exact hpR_le
                have hst : runStart depL r.succ = curX := by unfold runStart; simp [hx_r]
                exact (hT.1 r.succ ⟨curY, by omega⟩ pR qR (by omega) hp_end
                  (by omega) hqR_lt.le).trans
                  (subRectOpt_congr cL cR _ hcx hpR_le _ hcy hqR_lt.le hst rfl)
              | afterR s =>
                obtain ⟨hj_s, hy_s⟩ := horig
                simp only [TimeM.ret_bind, TimeM.ret_pure, dite_eq_left (by omega : curX < a + 1)]
                have hend : runEnd depR s.succ = qR := by
                  unfold runEnd
                  have hlt' : s.succ.val < depR.length := by simp [← hj_s, hj]
                  rw [dite_eq_left hlt']; simp only [qR, Fin.val_succ, ← hj_s]
                have hst : runStart depR s.succ = curY := by unfold runStart; simp [hy_s]
                exact (hT.2 s.succ ⟨curX, by omega⟩ pR qR (by omega) hpR_le
                  (by omega) (by rw [hend])).trans
                  (subRectOpt_congr cL cR _ hcx hpR_le _ hcy hqR_lt.le rfl hst)
            have hgtL' : ∀ i' : Fin depL.length, i ≤ i'.val →
                pR ≤ (depL[i'.val]'i'.isLt).val := fun i' hi' => by
              have hi_lt : i < depL.length := by have := i'.isLt; omega
              have h1 := hpR_le_L hi_lt
              by_cases heq : i = i'.val
              · have heq' : (⟨i, hi_lt⟩ : Fin depL.length) = i' := Fin.ext heq
                exact h1.trans (le_of_eq (congrArg (fun idx : Fin depL.length =>
                  (depL[idx.val]'idx.isLt).val) heq'))
              · exact h1.trans (Nat.le_of_lt ((List.pairwise_iff_getElem.1 hincL)
                  i i'.val hi_lt i'.isLt (by omega)))
            have hgtR' : ∀ j' : Fin depR.length, j + 1 ≤ j'.val →
                qR + 1 ≤ (depR[j'.val]'j'.isLt).val := fun j' hj' =>
              (List.pairwise_iff_getElem.1 hincR) j j'.val hj j'.isLt (by omega)
            have hrest := ih i (j + 1) (add_sub_succ_eq hj hrem) hi_le hj (.afterR ⟨j, hj⟩)
              pR (qR + 1) hpR_le hqR_lt ⟨rfl, rfl⟩ hgtL' hgtR'
            rw [hseg, hrest]
            exact suffixInf_split_right cL cR depL depR S hj hcx hcy hcurX hcurY
              (hcR0 _ (List.getElem_mem hj) _) hgtL hgtR hgtL' hgtR'
          · rw [ite_eq_right hcondP, TimeM.ret_bind, TimeM.ret_pure]
            symm; rw [eq_top_iff]
            refine le_finsetInfTop fun s hs => ?_
            exfalso; apply hcondP; rw [hP]
            have hsF := mem_suffixFilter.1 hs
            have hcy : curY ≤ qR := hgtR ⟨j, hj⟩ le_rfl
            have h2 : curX + (s.posR ⟨qR - curY, by omega⟩).val = pR := hsF.2 ⟨j, hj⟩ le_rfl
            refine ⟨by omega, hcy, fun hi_lt => ?_⟩
            by_contra hgt_p
            have hcx_L : curX ≤ (depL[i]'hi_lt).val := hgtL ⟨i, hi_lt⟩ le_rfl
            have hL_lt : (depL[i]'hi_lt).val < a := (depL[i]'hi_lt).isLt
            have h1 : curY + (s.posL ⟨(depL[i]'hi_lt).val - curX, by omega⟩).val =
                (S.1 ⟨i, hi_lt⟩).val := hsF.1 ⟨i, hi_lt⟩ le_rfl
            have hcmp := hlt_L hi_lt
            have hcr := posL_le_of_lt_posR s
              ⟨(depL[i]'hi_lt).val - curX, by omega⟩ ⟨qR - curY, by omega⟩
              (by dsimp only; omega)
            dsimp only at hcr; omega
        unfold mergeILAux
        by_cases hi : i < depL.length
        · rw [dite_eq_left hi]
          by_cases hj : j < depR.length
          · rw [dite_eq_left hj]; dsimp only
            by_cases hcmp : (depL[i]'hi).val + (S.1 ⟨i, hi⟩).val ≤
                (S.2 ⟨j, hj⟩).val + (depR[j]'hj).val
            · rw [ite_eq_left hcmp]
              exact hpickL hi _ ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun _ => h3⟩,
                fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 hj⟩⟩ (fun _ => hcmp)
            · rw [ite_eq_right hcmp]
              exact hpickR hj _ ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun _ => h3⟩,
                fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 hi⟩⟩ (fun _ => by omega)
          · rw [dite_eq_right hj]; dsimp only
            exact hpickL hi _ ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun h => absurd h hj⟩,
              fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩ (fun h => absurd h hj)
        · rw [dite_eq_right hi]
          have hj : j < depR.length := by omega
          rw [dite_eq_left hj]; dsimp only
          exact hpickR hj _ ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun h => absurd h hi⟩,
            fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩ (fun h => absurd h hi)
    have htop := haux (depL.length + depR.length) 0 0 (by omega) (Nat.zero_le _) (Nat.zero_le _)
      .init 0 0 (Nat.zero_le _) (Nat.zero_le _) ⟨rfl, rfl, rfl⟩
      (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    rw [htop]
    congr 1
    · ext s
      rw [mem_suffixFilter, Finset.mem_filter]
      simp only [suffixMatchesState, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hL, hR⟩
        refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun j => Fin.ext ?_)
        · rw [extractBarState_fst]; simpa using hL i (Nat.zero_le _)
        · rw [extractBarState_snd]; simpa using hR j (Nat.zero_le _)
      · intro hS
        rw [← hS]
        exact ⟨fun i _ => by rw [extractBarState_fst]; simp,
          fun j _ => by rw [extractBarState_snd]; simp⟩
    · funext s
      rw [barMergeCost_eq]; unfold subRectCost; simp only [zero_add]; rfl
  · have hcond : ((checkMonoFin depL.length S.1).ret && (checkMonoFin depR.length S.2).ret) ≠
        true := by
      intro h
      rw [Bool.and_eq_true, checkMonoFin_ret_iff, checkMonoFin_ret_iff] at h
      exact hmono h
    rw [ite_eq_right hcond, TimeM.ret_pure]
    symm; rw [eq_top_iff]
    refine le_finsetInfTop fun s hs => ?_
    have hS : extractBarState depL depR s = S := (Finset.mem_filter.1 hs).2
    exfalso
    apply hmono
    constructor
    · intro i₁ i₂ hle
      rw [← hS, extractBarState_fst, extractBarState_fst]
      by_cases heq : i₁ = i₂
      · subst heq; exact le_rfl
      · exact s.posL_mono
          ((List.pairwise_iff_getElem.1 hincL) i₁.val i₂.val i₁.isLt i₂.isLt
            (lt_of_le_of_ne hle (fun h => heq (Fin.ext h)))).le
    · intro j₁ j₂ hle
      rw [← hS, extractBarState_snd, extractBarState_snd]
      by_cases heq : j₁ = j₂
      · subst heq; exact le_rfl
      · exact s.posR_mono
          ((List.pairwise_iff_getElem.1 hincR) j₁.val j₂.val j₁.isLt j₂.isLt
            (lt_of_le_of_ne hle (fun h => heq (Fin.ext h)))).le

end Papers.arxiv_2511_16812
