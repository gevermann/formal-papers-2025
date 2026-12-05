module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugh Dennin, "Derivatives of padded
   Schubert polynomials through pipe dreams", arXiv:2508.11879,
   https://arxiv.org/abs/2508.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11879.PermOrder

/-!
# Infinite-Grid Pipe Tracing, Row Invariants, and Unique Crossings

Formalizes Section 2.2 of Dennin (arXiv:2508.11879) on `PipeDream n` extended to the full
nonnegative quadrant `ℕ × ℕ` (with `0`-indexed `(r, c)` matching the paper's `(r + 1, c + 1)`):
edge pipe labels (`northPipe`, `eastPipe`, `westPipe`, `southPipe`), row-wise injectivity and
horizontal/vertical monotonicity, unique crossings of reduced pipe dreams, and `enterCol`/`exitCol`
trajectories. The northwest region `IsNorthwestOfPipe` and `slide`/`swap` operations are
formalized downstream in `PipeDreamSwap.lean`.

## Main declarations

- `isCross`, `pipeExit`, `northPipe`, `eastPipe`, `westPipe`, `southPipe`.
- `northPipe_injective_in_row`, `southPipe_injective_in_row`, `exists_northPipe_iff`,
  `exists_southPipe_iff`, `westPipe_ne_southPipe`.
- `enterCol`, `exitCol`, `eastPipe_eq_of_between_exitCol_enterCol`.
- `crossing_iff_mem_inversionFinset_inv`, `crossingPos`: unique crossing of two pipes in a
  reduced pipe dream.

## Source correspondence

Corresponds to `2_background.tex` (§2.2, pipe tracing and reduced
crossings), plus the crossing invariants used in §3 and §4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

section PipeLabels

/-- Predicate testing whether `p : ℕ × ℕ` is a crossing tile of `D : PipeDream n`. -/
def isCross {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : Prop :=
  ∃ (hr : p.1 < n) (hc : p.2 < n), (⟨p.1, hr⟩, ⟨p.2, hc⟩) ∈ D.crossings

@[simp]
theorem isCross_iff {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) :
    isCross D p ↔ ∃ (hr : p.1 < n) (hc : p.2 < n), (⟨p.1, hr⟩, ⟨p.2, hc⟩) ∈ D.crossings :=
  Iff.rfl

instance instDecidableIsCross {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) :
    Decidable (isCross D p) :=
  if h : p.1 < n ∧ p.2 < n then
    decidable_of_iff ((⟨p.1, h.1⟩, ⟨p.2, h.2⟩) ∈ D.crossings)
      (by simp only [isCross_iff]; exact ⟨fun hm ↦ ⟨h.1, h.2, hm⟩, fun ⟨_, _, hm⟩ ↦ hm⟩)
  else isFalse (by simp only [isCross_iff]; rintro ⟨h1, h2, _⟩; exact h ⟨h1, h2⟩)

theorem isCross_lt_upper {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (h : isCross D p) :
    p.1 + p.2 + 1 < n := by
  rcases h with ⟨hr, hc, hm⟩
  exact D.mem_upper _ hm

/-- Infinite-grid pipe tracing returning `(northPipe, eastPipe)` at position `(r, c) : ℕ × ℕ`,
propagating `(D.wirePerm : Equiv.Perm ℕ) r` from the left boundary and `r + c + 1` beyond the
staircase `r + c + 1 ≥ n`. -/
def pipeExit {n : ℕ} (D : PipeDream n) (r c : ℕ) : ℕ × ℕ :=
  if hrc : r + c < n then
    let wL :=
      if hc : 0 < c then (pipeExit D r (c - 1)).2
      else (D.wirePerm : Equiv.Perm ℕ) r
    if hrc1 : r + c + 1 < n then
      let sL := (pipeExit D (r + 1) c).1
      if (⟨r, by omega⟩, ⟨c, by omega⟩) ∈ D.crossings then (sL, wL) else (wL, sL)
    else (wL, r + c + 1)
  else (r + c, r + c + 1)
termination_by c + (n - r)
decreasing_by all_goals omega

/-- Label of the pipe exiting/entering the north edge of position `(r, c)`. -/
def northPipe {n : ℕ} (D : PipeDream n) (r c : ℕ) : ℕ := (pipeExit D r c).1

/-- Label of the pipe entering/exiting the east edge of position `(r, c)`. -/
def eastPipe {n : ℕ} (D : PipeDream n) (r c : ℕ) : ℕ := (pipeExit D r c).2

/-- Label of the pipe exiting/entering the west edge of position `(r, c)`. -/
def westPipe {n : ℕ} (D : PipeDream n) (r c : ℕ) : ℕ :=
  if 0 < c then eastPipe D r (c - 1) else (D.wirePerm : Equiv.Perm ℕ) r

/-- Label of the pipe entering/exiting the south edge of position `(r, c)`. -/
def southPipe {n : ℕ} (D : PipeDream n) (r c : ℕ) : ℕ :=
  if r + c + 1 < n then northPipe D (r + 1) c else r + c + 1

@[simp]
theorem westPipe_zero {n : ℕ} (D : PipeDream n) (r : ℕ) :
    westPipe D r 0 = (D.wirePerm : Equiv.Perm ℕ) r := by
  simp [westPipe]

@[simp]
theorem westPipe_succ {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    westPipe D r (c + 1) = eastPipe D r c := by
  simp [westPipe]

theorem southPipe_eq_northPipe_succ {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    southPipe D r c = northPipe D (r + 1) c := by
  rw [southPipe, northPipe]
  split_ifs with h
  · rfl
  · conv_rhs => rw [pipeExit]
    rw [dite_eq_right (by omega)]
    exact Nat.add_right_comm r c 1

theorem northPipe_of_ge {n : ℕ} (D : PipeDream n) {r c : ℕ} (h : n ≤ r + c) :
    northPipe D r c = r + c := by
  rw [northPipe, pipeExit, dite_eq_right (not_lt.mpr h)]

theorem eastPipe_of_ge {n : ℕ} (D : PipeDream n) {r c : ℕ} (h : n ≤ r + c) :
    eastPipe D r c = r + c + 1 := by
  rw [eastPipe, pipeExit, dite_eq_right (not_lt.mpr h)]

theorem westPipe_of_ge {n : ℕ} (D : PipeDream n) {r c : ℕ} (h : n ≤ r + c) :
    westPipe D r c = r + c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [westPipe_zero, D.wirePerm_mem_symmSubgroup r (by omega), add_zero]
  · rw [westPipe, ite_eq_left hc, eastPipe]
    rcases Nat.lt_or_ge (r + (c - 1)) n with hlt | hge
    · rw [pipeExit, dite_eq_left hlt, dite_eq_right (by omega)]
      dsimp only
      omega
    · rw [pipeExit, dite_eq_right (not_lt.mpr hge)]
      dsimp only
      omega

theorem southPipe_of_ge {n : ℕ} (D : PipeDream n) {r c : ℕ} (h : n ≤ r + c + 1) :
    southPipe D r c = r + c + 1 := by
  rw [southPipe, ite_eq_right (not_lt.mpr h)]

private theorem pipeExit_eq_cases {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    pipeExit D r c =
      if r + c < n then
        if isCross D (r, c) then (southPipe D r c, westPipe D r c)
        else (westPipe D r c, southPipe D r c)
      else (westPipe D r c, southPipe D r c) := by
  by_cases hrc : r + c < n
  · rw [ite_eq_left hrc]
    conv_lhs => rw [pipeExit]
    rw [dite_eq_left hrc]
    dsimp only
    have hw : (if hc : 0 < c then (pipeExit D r (c - 1)).2 else (D.wirePerm : Equiv.Perm ℕ) r) =
        westPipe D r c := by
      simp [westPipe, eastPipe]
    by_cases hrc1 : r + c + 1 < n
    · rw [dite_eq_left hrc1]
      have hs : (pipeExit D (r + 1) c).1 = southPipe D r c := by
        rw [southPipe, ite_eq_left hrc1, northPipe]
      rw [hw, hs]
      by_cases hmem : isCross D (r, c)
      · rcases hmem with ⟨hr, hc, hm⟩
        rw [ite_eq_left hm, ite_eq_left ⟨hr, hc, hm⟩]
      · have hnot : (⟨r, by omega⟩, ⟨c, by omega⟩) ∉ D.crossings :=
          fun hm ↦ hmem ⟨by omega, by omega, hm⟩
        rw [ite_eq_right hnot, ite_eq_right hmem]
    · rw [dite_eq_right hrc1]
      have hnot : ¬ isCross D (r, c) := fun hc ↦ hrc1 (isCross_lt_upper hc)
      rw [ite_eq_right hnot, hw, southPipe_of_ge D (by omega)]
  · rw [ite_eq_right hrc, pipeExit, dite_eq_right hrc, westPipe_of_ge D (by omega),
      southPipe_of_ge D (by omega)]

theorem northPipe_eq_southPipe_of_isCross {n : ℕ} {D : PipeDream n} {r c : ℕ}
    (h : isCross D (r, c)) : northPipe D r c = southPipe D r c := by
  have hrc : r + c < n := by have := isCross_lt_upper h; omega
  rw [northPipe, pipeExit_eq_cases, ite_eq_left hrc, ite_eq_left h]

theorem eastPipe_eq_westPipe_of_isCross {n : ℕ} {D : PipeDream n} {r c : ℕ}
    (h : isCross D (r, c)) : eastPipe D r c = westPipe D r c := by
  have hrc : r + c < n := by have := isCross_lt_upper h; omega
  rw [eastPipe, pipeExit_eq_cases, ite_eq_left hrc, ite_eq_left h]

theorem northPipe_eq_westPipe_of_not_isCross {n : ℕ} {D : PipeDream n} {r c : ℕ}
    (h : ¬ isCross D (r, c)) : northPipe D r c = westPipe D r c := by
  rw [northPipe, pipeExit_eq_cases]
  by_cases hrc : r + c < n
  · rw [ite_eq_left hrc, ite_eq_right h]
  · rw [ite_eq_right hrc]

theorem eastPipe_eq_southPipe_of_not_isCross {n : ℕ} {D : PipeDream n} {r c : ℕ}
    (h : ¬ isCross D (r, c)) : eastPipe D r c = southPipe D r c := by
  rw [eastPipe, pipeExit_eq_cases]
  by_cases hrc : r + c < n
  · rw [ite_eq_left hrc, ite_eq_right h]
  · rw [ite_eq_right hrc]

private theorem pipeExit_eq_wireExit_aux {n : ℕ} (D : PipeDream n) (k : ℕ) :
    ∀ r c : ℕ, c + (n - r) = k →
      (∀ hrc : r + c < n,
        northPipe D r c = (D.wirePerm : Equiv.Perm ℕ) (D.topWire ⟨r, by omega⟩ ⟨c, by omega⟩).val) ∧
      (∀ hrc1 : r + c + 1 < n,
        eastPipe D r c =
          (D.wirePerm : Equiv.Perm ℕ) (D.rightWire ⟨r, by omega⟩ ⟨c, by omega⟩).val) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r c hk
    constructor
    · intro hrc
      have hleft : westPipe D r c =
          (D.wirePerm : Equiv.Perm ℕ) (D.leftWire ⟨r, by omega⟩ ⟨c, by omega⟩).val := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · rw [westPipe_zero, D.leftWire_zero ⟨r, by omega⟩ (by omega)]
        · rw [westPipe, ite_eq_left hc]
          have hright := (ih (c - 1 + (n - r)) (by omega) r (c - 1) rfl).2 (by omega)
          have hce : (⟨c, by omega⟩ : Fin n) = ⟨(c - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hright, hce, D.leftWire_succ ⟨r, by omega⟩ (by omega)]
      by_cases hmem : isCross D (r, c)
      · have hrc1 : r + c + 1 < n := isCross_lt_upper hmem
        rcases hmem with ⟨hr', hc', hm'⟩
        have htop := D.topWire_of_mem (r := ⟨r, hr'⟩) (c := ⟨c, hc'⟩) hm'
        have hbot := D.botWire_of_lt (r := ⟨r, hr'⟩) (c := ⟨c, hc'⟩) hrc1
        have hs := (ih (c + (n - (r + 1))) (by omega) (r + 1) c rfl).1 (by omega)
        rw [northPipe_eq_southPipe_of_isCross ⟨hr', hc', hm'⟩,
          southPipe_eq_northPipe_succ, hs, htop, hbot]
      · have hnot : (⟨r, by omega⟩, ⟨c, by omega⟩) ∉ D.crossings :=
          fun hm ↦ hmem ⟨by omega, by omega, hm⟩
        rw [northPipe_eq_westPipe_of_not_isCross hmem, hleft, D.topWire_of_notMem hnot]
    · intro hrc1
      have hleft : westPipe D r c =
          (D.wirePerm : Equiv.Perm ℕ) (D.leftWire ⟨r, by omega⟩ ⟨c, by omega⟩).val := by
        rcases Nat.eq_zero_or_pos c with rfl | hc
        · rw [westPipe_zero, D.leftWire_zero ⟨r, by omega⟩ (by omega)]
        · rw [westPipe, ite_eq_left hc]
          have hright := (ih (c - 1 + (n - r)) (by omega) r (c - 1) rfl).2 (by omega)
          have hce : (⟨c, by omega⟩ : Fin n) = ⟨(c - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hright, hce, D.leftWire_succ ⟨r, by omega⟩ (by omega)]
      by_cases hmem : isCross D (r, c)
      · rcases hmem with ⟨hr', hc', hm'⟩
        rw [eastPipe_eq_westPipe_of_isCross ⟨hr', hc', hm'⟩, hleft,
          D.rightWire_of_mem (r := ⟨r, hr'⟩) (c := ⟨c, hc'⟩) hm']
      · have hnot : (⟨r, by omega⟩, ⟨c, by omega⟩) ∉ D.crossings :=
          fun hm ↦ hmem ⟨by omega, by omega, hm⟩
        have hs := (ih (c + (n - (r + 1))) (by omega) (r + 1) c rfl).1 (by omega)
        rw [eastPipe_eq_southPipe_of_not_isCross hmem, southPipe_eq_northPipe_succ, hs,
          D.rightWire_of_notMem hrc1 hnot, D.botWire_of_lt hrc1]

theorem northPipe_eq_wirePerm_topWire {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + c < n) :
    northPipe D r c =
      (D.wirePerm : Equiv.Perm ℕ) (D.topWire ⟨r, by omega⟩ ⟨c, by omega⟩).val :=
  (pipeExit_eq_wireExit_aux D (c + (n - r)) r c rfl).1 hrc

theorem eastPipe_eq_wirePerm_rightWire {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc1 : r + c + 1 < n) :
    eastPipe D r c =
      (D.wirePerm : Equiv.Perm ℕ) (D.rightWire ⟨r, by omega⟩ ⟨c, by omega⟩).val :=
  (pipeExit_eq_wireExit_aux D (c + (n - r)) r c rfl).2 hrc1

theorem westPipe_eq_wirePerm_leftWire {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc : r + c < n) :
    westPipe D r c =
      (D.wirePerm : Equiv.Perm ℕ) (D.leftWire ⟨r, by omega⟩ ⟨c, by omega⟩).val := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [westPipe_zero, D.leftWire_zero ⟨r, by omega⟩ (by omega)]
  · rw [westPipe, ite_eq_left hc, eastPipe_eq_wirePerm_rightWire D (by omega)]
    have hce : (⟨c, by omega⟩ : Fin n) = ⟨(c - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hce, D.leftWire_succ ⟨r, by omega⟩ (by omega)]

theorem southPipe_eq_wirePerm_botWire {n : ℕ} (D : PipeDream n) {r c : ℕ} (hrc1 : r + c + 1 < n) :
    southPipe D r c =
      (D.wirePerm : Equiv.Perm ℕ) (D.botWire ⟨r, by omega⟩ ⟨c, by omega⟩).val := by
  rw [southPipe_eq_northPipe_succ, northPipe_eq_wirePerm_topWire D (by omega), D.botWire_of_lt hrc1]

@[simp]
theorem northPipe_zero {n : ℕ} (D : PipeDream n) (c : ℕ) : northPipe D 0 c = c := by
  by_cases hc : c < n
  · rw [northPipe_eq_wirePerm_topWire D (by omega), D.wirePerm_def, coe_ofPermFin,
      dite_eq_left (D.topWire ⟨0, by omega⟩ ⟨c, hc⟩).isLt]
    have ht := D.wirePermFin_topWire_zero (by omega) ⟨c, hc⟩
    simp
  · rw [northPipe_of_ge D (Nat.le_trans (not_lt.mp hc) (Nat.le_add_left c 0)), zero_add]

theorem northPipe_lt_iff {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    northPipe D r c < n ↔ r + c < n := by
  by_cases h : r + c < n
  · rw [iff_true_intro h, iff_true, northPipe_eq_wirePerm_topWire D h]
    exact apply_lt_of_mem_symmSubgroup D.wirePerm_mem_symmSubgroup
      (D.topWire ⟨r, by omega⟩ ⟨c, by omega⟩).isLt
  · rw [iff_false_intro h, iff_false, northPipe_of_ge D (not_lt.mp h)]
    omega

theorem westPipe_lt_iff {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    westPipe D r c < n ↔ r + c < n := by
  by_cases h : r + c < n
  · rw [iff_true_intro h, iff_true, westPipe_eq_wirePerm_leftWire D h]
    exact apply_lt_of_mem_symmSubgroup D.wirePerm_mem_symmSubgroup
      (D.leftWire ⟨r, by omega⟩ ⟨c, by omega⟩).isLt
  · rw [iff_false_intro h, iff_false, westPipe_of_ge D (not_lt.mp h)]
    omega

theorem southPipe_lt_iff {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    southPipe D r c < n ↔ r + c + 1 < n := by
  rw [southPipe_eq_northPipe_succ, northPipe_lt_iff]
  omega

theorem eastPipe_lt_iff {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    eastPipe D r c < n ↔ r + c + 1 < n := by
  rw [← westPipe_succ, westPipe_lt_iff]
  omega

end PipeLabels

section RowInvariants

private theorem row_step_invariant {n : ℕ} (D : PipeDream n) (r : ℕ)
    (hinj : Function.Injective (northPipe D r)) :
    ∀ d : ℕ, ∀ c : ℕ, n - c = d →
      (∃ c' > c, northPipe D r c' = eastPipe D r c) ∧
      (Set.InjOn (southPipe D r) (Set.Ioi c)) ∧
      (∀ c' > c, southPipe D r c' ≠ eastPipe D r c) ∧
      (∀ k : ℕ, (k = eastPipe D r c ∨ ∃ c' > c, southPipe D r c' = k) ↔
        ∃ c' > c, northPipe D r c' = k) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro c hc
    by_cases hge : n ≤ r + c
    · refine ⟨⟨c + 1, Nat.lt_succ_self c, ?_⟩, ?_, ?_, ?_⟩
      · rw [eastPipe_of_ge D hge, northPipe_of_ge D (by omega)]; omega
      · intro a ha b hb hab
        rw [Set.mem_Ioi] at ha hb
        rw [southPipe_of_ge D (by omega), southPipe_of_ge D (by omega)] at hab
        omega
      · intro c' hc'
        rw [southPipe_of_ge D (by omega), eastPipe_of_ge D hge]
        omega
      · intro k
        rw [eastPipe_of_ge D hge]
        constructor
        · rintro (rfl | ⟨c', hc', rfl⟩)
          · exact ⟨c + 1, Nat.lt_succ_self c, by rw [northPipe_of_ge D (by omega)]; omega⟩
          · rw [southPipe_of_ge D (by omega)]
            exact ⟨c' + 1, by omega, by rw [northPipe_of_ge D (by omega)]; omega⟩
        · rintro ⟨c', hc', rfl⟩
          rw [northPipe_of_ge D (by omega)]
          rcases Nat.eq_or_lt_of_le hc' with rfl | hlt
          · exact Or.inl (by omega)
          · exact Or.inr ⟨c' - 1, by omega, by rw [southPipe_of_ge D (by omega)]; omega⟩
    · have hlt : r + c < n := Nat.lt_of_not_ge hge
      have hsucc := ih (n - (c + 1)) (by omega) (c + 1) rfl
      rcases hsucc with ⟨⟨ce, hce_gt, hce_eq⟩, hinj_s, hne_s, hset_s⟩
      have hne_nc : eastPipe D r (c + 1) ≠ northPipe D r (c + 1) := by
        intro heq
        rw [← hce_eq] at heq
        exact hce_gt.ne (hinj heq.symm)
      by_cases hmem : isCross D (r, c + 1)
      · have hw_eq : eastPipe D r c = eastPipe D r (c + 1) := by
          rw [← westPipe_succ, eastPipe_eq_westPipe_of_isCross hmem]
        have hs_eq : southPipe D r (c + 1) = northPipe D r (c + 1) :=
          (northPipe_eq_southPipe_of_isCross hmem).symm
        refine ⟨⟨ce, by omega, hce_eq.trans hw_eq.symm⟩, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          rw [Set.mem_Ioi] at ha hb
          rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;>
            rcases Nat.eq_or_lt_of_le hb with rfl | hb'
          · rfl
          · rw [hs_eq] at hab
            have hm := (hset_s (northPipe D r (c + 1))).mp (Or.inr ⟨b, hb', hab.symm⟩)
            rcases hm with ⟨c', hc', heq⟩
            exact absurd (hinj heq) (by omega)
          · rw [hs_eq] at hab
            have hm := (hset_s (northPipe D r (c + 1))).mp (Or.inr ⟨a, ha', hab⟩)
            rcases hm with ⟨c', hc', heq⟩
            exact absurd (hinj heq) (by omega)
          · exact hinj_s ha' hb' hab
        · intro c' hc'
          rw [hw_eq]
          rcases Nat.eq_or_lt_of_le hc' with rfl | hgt
          · rw [hs_eq]; exact hne_nc.symm
          · exact hne_s c' hgt
        · intro k
          rw [hw_eq]
          constructor
          · rintro (rfl | ⟨c', hc', rfl⟩)
            · exact ⟨ce, by omega, hce_eq⟩
            · rcases Nat.eq_or_lt_of_le hc' with rfl | hgt
              · exact ⟨c + 1, by omega, hs_eq.symm⟩
              · obtain ⟨c'', hc'', h''⟩ := (hset_s _).mp (Or.inr ⟨c', hgt, rfl⟩)
                exact ⟨c'', by omega, h''⟩
          · rintro ⟨c', hc', rfl⟩
            rcases Nat.eq_or_lt_of_le hc' with rfl | hgt
            · exact Or.inr ⟨c + 1, by omega, hs_eq⟩
            · rcases (hset_s _).mpr ⟨c', hgt, rfl⟩ with heq | ⟨c'', hc'', h''⟩
              · exact Or.inl heq
              · exact Or.inr ⟨c'', by omega, h''⟩
      · have hw_eq : eastPipe D r c = northPipe D r (c + 1) := by
          rw [← westPipe_succ, ← northPipe_eq_westPipe_of_not_isCross hmem]
        have hs_eq : southPipe D r (c + 1) = eastPipe D r (c + 1) :=
          (eastPipe_eq_southPipe_of_not_isCross hmem).symm
        refine ⟨⟨c + 1, Nat.lt_succ_self c, hw_eq.symm⟩, ?_, ?_, ?_⟩
        · intro a ha b hb hab
          rw [Set.mem_Ioi] at ha hb
          rcases Nat.eq_or_lt_of_le ha with rfl | ha' <;>
            rcases Nat.eq_or_lt_of_le hb with rfl | hb'
          · rfl
          · rw [hs_eq] at hab
            exact absurd hab.symm (hne_s b hb')
          · rw [hs_eq] at hab
            exact absurd hab (hne_s a ha')
          · exact hinj_s ha' hb' hab
        · intro c' hc'
          rw [hw_eq]
          rcases Nat.eq_or_lt_of_le hc' with rfl | hgt
          · rw [hs_eq]; exact hne_nc
          · intro heq
            obtain ⟨c'', hc'', h''⟩ := (hset_s _).mp (Or.inr ⟨c', hgt, heq⟩)
            exact (by omega : c + 1 ≠ c'') (hinj h''.symm)
        · intro k
          rw [hw_eq]
          constructor
          · rintro (rfl | ⟨c', hc', rfl⟩)
            · exact ⟨c + 1, by omega, rfl⟩
            · rcases Nat.eq_or_lt_of_le hc' with rfl | hgt
              · rw [hs_eq]; exact ⟨ce, by omega, hce_eq⟩
              · obtain ⟨c'', hc'', h''⟩ := (hset_s _).mp (Or.inr ⟨c', hgt, rfl⟩)
                exact ⟨c'', by omega, h''⟩
          · rintro ⟨c', hc', rfl⟩
            rcases Nat.eq_or_lt_of_le hc' with rfl | hgt
            · exact Or.inl rfl
            · rcases (hset_s _).mpr ⟨c', hgt, rfl⟩ with heq | ⟨c'', hc'', h''⟩
              · exact Or.inr ⟨c + 1, by omega, hs_eq.trans heq.symm⟩
              · exact Or.inr ⟨c'', by omega, h''⟩

private theorem row_full_invariant {n : ℕ} (D : PipeDream n) (r : ℕ)
    (hinj : Function.Injective (northPipe D r)) :
    (∃ c' : ℕ, northPipe D r c' = westPipe D r 0) ∧
    (Function.Injective (southPipe D r)) ∧
    (∀ c' : ℕ, southPipe D r c' ≠ westPipe D r 0) ∧
    (∀ k : ℕ, (k = westPipe D r 0 ∨ ∃ c' : ℕ, southPipe D r c' = k) ↔
      ∃ c' : ℕ, northPipe D r c' = k) := by
  have h0 := row_step_invariant D r hinj (n - 0) 0 rfl
  rcases h0 with ⟨⟨ce, hce_gt, hce_eq⟩, hinj_s, hne_s, hset_s⟩
  have hne_n0 : eastPipe D r 0 ≠ northPipe D r 0 := fun heq ↦
    hce_gt.ne (hinj (hce_eq.trans heq)).symm
  by_cases hmem : isCross D (r, 0)
  · have hw : westPipe D r 0 = eastPipe D r 0 := (eastPipe_eq_westPipe_of_isCross hmem).symm
    have hs : southPipe D r 0 = northPipe D r 0 := (northPipe_eq_southPipe_of_isCross hmem).symm
    refine ⟨⟨ce, hce_eq.trans hw.symm⟩, ?_, ?_, ?_⟩
    · intro a b hab
      rcases Nat.eq_zero_or_pos a with rfl | ha <;>
        rcases Nat.eq_zero_or_pos b with rfl | hb
      · rfl
      · rw [hs] at hab
        obtain ⟨c', hc', heq⟩ := (hset_s (northPipe D r 0)).mp (Or.inr ⟨b, hb, hab.symm⟩)
        exact absurd (hinj heq) (by omega)
      · rw [hs] at hab
        obtain ⟨c', hc', heq⟩ := (hset_s (northPipe D r 0)).mp (Or.inr ⟨a, ha, hab⟩)
        exact absurd (hinj heq) (by omega)
      · exact hinj_s ha hb hab
    · intro c'
      rw [hw]
      rcases Nat.eq_zero_or_pos c' with rfl | hc'
      · rw [hs]; exact hne_n0.symm
      · exact hne_s c' hc'
    · intro k
      rw [hw]
      constructor
      · rintro (rfl | ⟨c', rfl⟩)
        · exact ⟨ce, hce_eq⟩
        · rcases Nat.eq_zero_or_pos c' with rfl | hc'
          · exact ⟨0, hs.symm⟩
          · obtain ⟨c'', _, h''⟩ := (hset_s _).mp (Or.inr ⟨c', hc', rfl⟩)
            exact ⟨c'', h''⟩
      · rintro ⟨c', rfl⟩
        rcases Nat.eq_zero_or_pos c' with rfl | hc'
        · exact Or.inr ⟨0, hs⟩
        · rcases (hset_s _).mpr ⟨c', hc', rfl⟩ with heq | ⟨c'', _, h''⟩
          · exact Or.inl heq
          · exact Or.inr ⟨c'', h''⟩
  · have hw : westPipe D r 0 = northPipe D r 0 := (northPipe_eq_westPipe_of_not_isCross hmem).symm
    have hs : southPipe D r 0 = eastPipe D r 0 := (eastPipe_eq_southPipe_of_not_isCross hmem).symm
    refine ⟨⟨0, hw.symm⟩, ?_, ?_, ?_⟩
    · intro a b hab
      rcases Nat.eq_zero_or_pos a with rfl | ha <;>
        rcases Nat.eq_zero_or_pos b with rfl | hb
      · rfl
      · rw [hs] at hab; exact absurd hab.symm (hne_s b hb)
      · rw [hs] at hab; exact absurd hab (hne_s a ha)
      · exact hinj_s ha hb hab
    · intro c'
      rw [hw]
      rcases Nat.eq_zero_or_pos c' with rfl | hc'
      · rw [hs]; exact hne_n0
      · intro heq
        obtain ⟨c'', hc'', h''⟩ := (hset_s _).mp (Or.inr ⟨c', hc', heq⟩)
        exact (by omega : 0 ≠ c'') (hinj h''.symm)
    · intro k
      rw [hw]
      constructor
      · rintro (rfl | ⟨c', rfl⟩)
        · exact ⟨0, rfl⟩
        · rcases Nat.eq_zero_or_pos c' with rfl | hc'
          · rw [hs]; exact ⟨ce, hce_eq⟩
          · obtain ⟨c'', _, h''⟩ := (hset_s _).mp (Or.inr ⟨c', hc', rfl⟩)
            exact ⟨c'', h''⟩
      · rintro ⟨c', rfl⟩
        rcases Nat.eq_zero_or_pos c' with rfl | hc'
        · exact Or.inl rfl
        · rcases (hset_s _).mpr ⟨c', hc', rfl⟩ with heq | ⟨c'', _, h''⟩
          · exact Or.inr ⟨0, hs.trans heq.symm⟩
          · exact Or.inr ⟨c'', h''⟩

private theorem northPipe_injective_and_range {n : ℕ} (D : PipeDream n) (r : ℕ) :
    Function.Injective (northPipe D r) ∧
    ∀ k : ℕ, (∃ c : ℕ, northPipe D r c = k) ↔ r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by
  induction r with
  | zero =>
    refine ⟨fun c₁ c₂ h ↦ by simpa using h, fun k ↦ ?_⟩
    simp only [northPipe_zero, Nat.zero_le, iff_true]
    exact ⟨k, rfl⟩
  | succ r ih =>
    have hfull := row_full_invariant D r ih.1
    refine ⟨?_, fun k ↦ ?_⟩
    · intro c₁ c₂ heq
      rw [← southPipe_eq_northPipe_succ, ← southPipe_eq_northPipe_succ] at heq
      exact hfull.2.1 heq
    · simp_rw [← southPipe_eq_northPipe_succ]
      constructor
      · rintro ⟨c, hc⟩
        have hmem := (hfull.2.2.2 k).mp (Or.inr ⟨c, hc⟩)
        have hle := (ih.2 k).mp hmem
        have hne : k ≠ westPipe D r 0 := fun heq ↦ hfull.2.2.1 c (hc.trans heq)
        rw [westPipe_zero] at hne
        have hne' : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k ≠ r := fun heq ↦ by
          apply hne
          have := congrArg (D.wirePerm : Equiv.Perm ℕ) heq
          simpa using this
        omega
      · intro hk
        have hle : r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by omega
        rcases (hfull.2.2.2 k).mpr ((ih.2 k).mpr hle) with heq | hmem
        · rw [westPipe_zero] at heq
          subst heq
          have : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ)
              ((D.wirePerm : Equiv.Perm ℕ) r) = r := by simp
          omega
        · exact hmem

theorem northPipe_injective_in_row {n : ℕ} (D : PipeDream n) (r : ℕ) :
    Function.Injective (northPipe D r) :=
  (northPipe_injective_and_range D r).1

theorem southPipe_injective_in_row {n : ℕ} (D : PipeDream n) (r : ℕ) :
    Function.Injective (southPipe D r) := by
  intro c₁ c₂ h
  simp only [southPipe_eq_northPipe_succ] at h
  exact northPipe_injective_in_row D (r + 1) h

theorem exists_northPipe_iff {n : ℕ} (D : PipeDream n) (r k : ℕ) :
    (∃ c : ℕ, northPipe D r c = k) ↔ r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k :=
  (northPipe_injective_and_range D r).2 k

theorem exists_southPipe_iff {n : ℕ} (D : PipeDream n) (r k : ℕ) :
    (∃ c : ℕ, southPipe D r c = k) ↔ r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by
  simp only [southPipe_eq_northPipe_succ, exists_northPipe_iff]
  omega

theorem westPipe_eq_northPipe_right {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    ∃ c' ≥ c, northPipe D r c' = westPipe D r c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · obtain ⟨c', hc'⟩ := (row_full_invariant D r (northPipe_injective_in_row D r)).1
    exact ⟨c', Nat.zero_le _, hc'⟩
  · rw [westPipe, ite_eq_left hc]
    obtain ⟨c', hc', heq⟩ :=
      (row_step_invariant D r (northPipe_injective_in_row D r) (n - (c - 1)) (c - 1) rfl).1
    exact ⟨c', by omega, heq⟩

theorem eastPipe_eq_northPipe_gt {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    ∃ c' > c, northPipe D r c' = eastPipe D r c :=
  (row_step_invariant D r (northPipe_injective_in_row D r) (n - c) c rfl).1

theorem southPipe_eq_northPipe_ge {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    ∃ c' ≥ c, northPipe D r c' = southPipe D r c := by
  by_cases hmem : isCross D (r, c)
  · exact ⟨c, le_rfl, northPipe_eq_southPipe_of_isCross hmem⟩
  · rw [← eastPipe_eq_southPipe_of_not_isCross hmem]
    obtain ⟨c', hc', h⟩ := eastPipe_eq_northPipe_gt D r c
    exact ⟨c', hc'.le, h⟩

theorem westPipe_ne_southPipe {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    westPipe D r c ≠ southPipe D r c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ((row_full_invariant D r (northPipe_injective_in_row D r)).2.2.1 0).symm
  · have h := (row_step_invariant D r (northPipe_injective_in_row D r)
        (n - (c - 1)) (c - 1) rfl)
    intro heq
    rw [westPipe, ite_eq_left hc] at heq
    exact h.2.2.1 c (by omega) heq.symm

theorem northPipe_ne_eastPipe {n : ℕ} (D : PipeDream n) (r c : ℕ) :
    northPipe D r c ≠ eastPipe D r c := by
  obtain ⟨c', hc', h⟩ := eastPipe_eq_northPipe_gt D r c
  intro heq
  exact hc'.ne (northPipe_injective_in_row D r (heq.trans h.symm))

theorem col_le_of_westPipe_eq_of_southPipe_eq {n : ℕ} (D : PipeDream n) {r c c' : ℕ} {k : ℕ}
    (hw : westPipe D r c = k) (hs : southPipe D r c' = k) : c' < c := by
  by_contra! hle
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact westPipe_ne_southPipe D r c (hw.trans hs.symm)
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact (row_full_invariant D r (northPipe_injective_in_row D r)).2.2.1 c' (hs.trans hw.symm)
    · rw [westPipe, ite_eq_left hc] at hw
      exact (row_step_invariant D r (northPipe_injective_in_row D r)
        (n - (c - 1)) (c - 1) rfl).2.2.1 c' (by omega) (hs.trans hw.symm)

theorem col_le_of_eastPipe_eq_of_southPipe_eq {n : ℕ} (D : PipeDream n) {r c c' : ℕ} {k : ℕ}
    (he : eastPipe D r c = k) (hs : southPipe D r c' = k) : c' ≤ c := by
  by_contra! hgt
  exact (row_step_invariant D r (northPipe_injective_in_row D r) (n - c) c rfl).2.2.1 c'
    hgt (hs.trans he.symm)

theorem col_le_of_southPipe_eq_of_northPipe_eq {n : ℕ} (D : PipeDream n) {r c c' : ℕ} {k : ℕ}
    (hs : southPipe D r c = k) (hn : northPipe D r c' = k) : c ≤ c' := by
  obtain ⟨c'', hc'', h''⟩ := southPipe_eq_northPipe_ge D r c
  have heq := northPipe_injective_in_row D r (h''.trans (hs.trans hn.symm))
  omega

theorem col_le_of_westPipe_eq_of_northPipe_eq {n : ℕ} (D : PipeDream n) {r c c' : ℕ} {k : ℕ}
    (hw : westPipe D r c = k) (hn : northPipe D r c' = k) : c ≤ c' := by
  obtain ⟨c'', hc'', h''⟩ := westPipe_eq_northPipe_right D r c
  have heq := northPipe_injective_in_row D r (h''.trans (hw.trans hn.symm))
  omega

theorem col_lt_of_eastPipe_eq_of_northPipe_eq {n : ℕ} (D : PipeDream n) {r c c' : ℕ} {k : ℕ}
    (he : eastPipe D r c = k) (hn : northPipe D r c' = k) : c < c' := by
  obtain ⟨c'', hc'', h''⟩ := eastPipe_eq_northPipe_gt D r c
  have heq := northPipe_injective_in_row D r (h''.trans (he.trans hn.symm))
  omega

theorem exists_westPipe_of_lt_row {n : ℕ} (D : PipeDream n) {r k : ℕ}
    (hr : r = ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) : westPipe D r 0 = k := by
  rw [westPipe_zero, hr]
  simp

/-- Unique column in row `r` where `northPipe D r c = k`, when `r ≤ w⁻¹(k)`. -/
noncomputable def enterCol {n : ℕ} (D : PipeDream n) (k r : ℕ) : ℕ :=
  @dite _ (∃ c : ℕ, northPipe D r c = k) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem northPipe_enterCol {n : ℕ} {D : PipeDream n} {k r : ℕ}
    (hr : r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :
    northPipe D r (enterCol D k r) = k := by
  classical
  have hex := (exists_northPipe_iff D r k).mpr hr
  rw [enterCol, dite_eq_left hex]
  exact Classical.choose_spec hex

theorem eq_enterCol_of_northPipe_eq {n : ℕ} {D : PipeDream n} {k r c : ℕ}
    (hc : northPipe D r c = k) : c = enterCol D k r :=
  northPipe_injective_in_row D r
    (hc.trans (northPipe_enterCol ((exists_northPipe_iff D r k).mp ⟨c, hc⟩)).symm)

/-- Unique column in row `r` where `southPipe D r c = k`, when `r < w⁻¹(k)`. -/
noncomputable def exitCol {n : ℕ} (D : PipeDream n) (k r : ℕ) : ℕ :=
  @dite _ (∃ c : ℕ, southPipe D r c = k) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem southPipe_exitCol {n : ℕ} {D : PipeDream n} {k r : ℕ}
    (hr : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :
    southPipe D r (exitCol D k r) = k := by
  classical
  have hex := (exists_southPipe_iff D r k).mpr hr
  rw [exitCol, dite_eq_left hex]
  exact Classical.choose_spec hex

theorem eq_exitCol_of_southPipe_eq {n : ℕ} {D : PipeDream n} {k r c : ℕ}
    (hc : southPipe D r c = k) : c = exitCol D k r :=
  southPipe_injective_in_row D r
    (hc.trans (southPipe_exitCol ((exists_southPipe_iff D r k).mp ⟨c, hc⟩)).symm)

theorem exitCol_le_enterCol {n : ℕ} {D : PipeDream n} {k r : ℕ}
    (hr : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :
    exitCol D k r ≤ enterCol D k r :=
  col_le_of_southPipe_eq_of_northPipe_eq D (southPipe_exitCol hr) (northPipe_enterCol hr.le)

theorem eastPipe_eq_of_between_exitCol_enterCol {n : ℕ} {D : PipeDream n} {k r c : ℕ}
    (hr : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k)
    (hlo : exitCol D k r ≤ c) (hhi : c < enterCol D k r) :
    eastPipe D r c = k := by
  generalize hd : enterCol D k r - c = d
  induction d using Nat.strong_induction_on generalizing c with
  | ind d ih =>
    by_cases h1 : c + 1 = enterCol D k r
    · have henter : northPipe D r (c + 1) = k := h1 ▸ northPipe_enterCol hr.le
      have hne : southPipe D r (c + 1) ≠ k := fun hs ↦ by
        have := eq_exitCol_of_southPipe_eq hs
        omega
      have hnot : ¬ isCross D (r, c + 1) := fun hmem ↦
        hne ((northPipe_eq_southPipe_of_isCross hmem).symm.trans henter)
      rw [← westPipe_succ, ← northPipe_eq_westPipe_of_not_isCross hnot, henter]
    · have hc1_lt : c + 1 < enterCol D k r := by omega
      have he_c1 : eastPipe D r (c + 1) = k :=
        ih (enterCol D k r - (c + 1)) (by omega) (by omega) hc1_lt rfl
      have hne : southPipe D r (c + 1) ≠ k := fun hs ↦ by
        have := eq_exitCol_of_southPipe_eq hs
        omega
      have hcross : isCross D (r, c + 1) := by
        by_contra hnot
        exact hne ((eastPipe_eq_southPipe_of_not_isCross hnot).symm.trans he_c1)
      rw [← westPipe_succ, ← eastPipe_eq_westPipe_of_isCross hcross, he_c1]

end RowInvariants

section CrossingsAndOrder

theorem crossing_unique_of_isReduced {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {p q : Fin n × Fin n} (hp : p ∈ D.crossings) (hq : q ∈ D.crossings)
    (h : s(westPipe D p.1.val p.2.val, southPipe D p.1.val p.2.val) =
      s(westPipe D q.1.val q.2.val, southPipe D q.1.val q.2.val)) :
    p = q := by
  have hp' := D.mem_upper p hp
  have hq' := D.mem_upper q hq
  rw [westPipe_eq_wirePerm_leftWire D (by omega), southPipe_eq_wirePerm_botWire D hp',
    westPipe_eq_wirePerm_leftWire D (by omega), southPipe_eq_wirePerm_botWire D hq'] at h
  have hinj : Function.Injective (fun x : Fin n ↦ (D.wirePerm : Equiv.Perm ℕ) x.val) := by
    intro a b hab
    exact Fin.ext ((D.wirePerm : Equiv.Perm ℕ).injective hab)
  have hsym : s(D.leftWire p.1 p.2, D.botWire p.1 p.2) =
      s(D.leftWire q.1 q.2, D.botWire q.1 q.2) := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hinj h1, hinj h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hinj h1, hinj h2⟩)
  exact hred p hp q hq hsym

private theorem coe_wirePerm_inv_val {n : ℕ} (D : PipeDream n) (z : Fin n) :
    ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) z.val = (D.wirePermFin⁻¹ z).val := by
  apply (D.wirePerm : Equiv.Perm ℕ).injective
  have h1 : (D.wirePerm : Equiv.Perm ℕ)
      (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) z.val) = z.val := by simp
  have h2 : (D.wirePerm : Equiv.Perm ℕ) (D.wirePermFin⁻¹ z).val = z.val := by
    rw [D.wirePerm_def, coe_ofPermFin, dite_eq_left (D.wirePermFin⁻¹ z).isLt]
    simp
  exact h1.trans h2.symm

theorem crossing_iff_mem_inversionFinset_inv {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {a b : ℕ} (hab : a ≠ b) :
    (∃ q : Fin n × Fin n, q ∈ D.crossings ∧
        s(westPipe D q.1.val q.2.val, southPipe D q.1.val q.2.val) = s(a, b)) ↔
      (min a b, max a b) ∈ inversionFinset D.wirePerm⁻¹ := by
  classical
  set x := min a b
  set y := max a b
  have hxy : x < y := lt_of_le_of_ne (le_total a b |>.elim (fun h ↦ by simp [x, y, h])
    (fun h ↦ by simp [x, y, h])) (by
    rcases lt_or_gt_of_ne hab with h | h <;> simp [x, y, h.le, h.ne])
  have hsab : s(a, b) = s(x, y) := by
    rcases lt_or_gt_of_ne hab with h | h
    · simp [x, y, h.le]
    · simp [x, y, h.le, Sym2.eq_swap]
  rw [hsab, mem_inversionFinset_iff]
  dsimp only
  constructor
  · rintro ⟨q, hq, hsym⟩
    have hq' := D.mem_upper q hq
    have hx_lt : x < n := by
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1]; exact (westPipe_lt_iff D q.1.val q.2.val).mpr (by omega)
      · rw [← h2]; exact (southPipe_lt_iff D q.1.val q.2.val).mpr hq'
    have hy_lt : y < n := by
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h2]; exact (southPipe_lt_iff D q.1.val q.2.val).mpr hq'
      · rw [← h1]; exact (westPipe_lt_iff D q.1.val q.2.val).mpr (by omega)
    let u : Fin n := D.wirePermFin⁻¹ ⟨y, hy_lt⟩
    let v : Fin n := D.wirePermFin⁻¹ ⟨x, hx_lt⟩
    have huv_ne : u ≠ v := by
      intro h
      have := congrArg D.wirePermFin h
      simp [u, v] at this
      exact hxy.ne this.symm
    have heq_left_bot : s(D.leftWire q.1 q.2, D.botWire q.1 q.2) = s(u, v) := by
      have h1 := westPipe_eq_wirePerm_leftWire D (by omega : q.1.val + q.2.val < n)
      have h2 := southPipe_eq_wirePerm_botWire D hq'
      have hwu : (D.wirePerm : Equiv.Perm ℕ) u.val = y := by
        rw [D.wirePerm_def, coe_ofPermFin, dite_eq_left u.isLt]; simp [u]
      have hwv : (D.wirePerm : Equiv.Perm ℕ) v.val = x := by
        rw [D.wirePerm_def, coe_ofPermFin, dite_eq_left v.isLt]; simp [v]
      rw [h1, h2, ← hwv, ← hwu] at hsym
      have hinj : ∀ a' b' : Fin n,
          (D.wirePerm : Equiv.Perm ℕ) a'.val = (D.wirePerm : Equiv.Perm ℕ) b'.val → a' = b' :=
        fun _ _ h' ↦ Fin.ext ((D.wirePerm : Equiv.Perm ℕ).injective h')
      rcases Sym2.eq_iff.mp hsym with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact Sym2.eq_iff.mpr (Or.inr ⟨hinj _ _ ha', hinj _ _ hb'⟩)
      · exact Sym2.eq_iff.mpr (Or.inl ⟨hinj _ _ ha', hinj _ _ hb'⟩)
    by_contra! hle
    have huv_lt : v < u := by
      refine lt_of_le_of_ne ?_ huv_ne.symm
      rw [Fin.le_def, ← coe_wirePerm_inv_val D ⟨x, hx_lt⟩, ← coe_wirePerm_inv_val D ⟨y, hy_lt⟩]
      exact hle hxy
    have hpar := D.mem_inversionFinset_wirePerm_iff_odd huv_lt
    have hcard : (D.crossings.filter fun p ↦
        s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(v, u)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨q, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hq, ?_⟩, ?_⟩⟩
      · rw [heq_left_bot, Sym2.eq_swap]
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact hred p hp.1 q hq (hp.2.trans (by rw [heq_left_bot, Sym2.eq_swap]))
    have hodd : Odd 1 := ⟨0, rfl⟩
    rw [← hcard] at hodd
    have hinv := hpar.mpr hodd
    rw [mem_inversionFinset_iff] at hinv
    have hwu : (D.wirePerm : Equiv.Perm ℕ) u.val = y := by
      rw [D.wirePerm_def, coe_ofPermFin, dite_eq_left u.isLt]; simp [u]
    have hwv : (D.wirePerm : Equiv.Perm ℕ) v.val = x := by
      rw [D.wirePerm_def, coe_ofPermFin, dite_eq_left v.isLt]; simp [v]
    rw [hwu, hwv] at hinv
    omega
  · rintro ⟨_, hinv⟩
    have hy_lt : y < n := by
      by_contra! hyn
      have hy_fix := (inv_mem D.wirePerm_mem_symmSubgroup) y hyn
      have hx_lt_n : x < n := by
        by_contra! hxn
        rw [(inv_mem D.wirePerm_mem_symmSubgroup) x hxn, hy_fix] at hinv
        omega
      have h1 := apply_lt_of_mem_symmSubgroup (inv_mem D.wirePerm_mem_symmSubgroup) hx_lt_n
      omega
    have hx_lt : x < n := lt_trans hxy hy_lt
    let u : Fin n := D.wirePermFin⁻¹ ⟨y, hy_lt⟩
    let v : Fin n := D.wirePermFin⁻¹ ⟨x, hx_lt⟩
    have huv_lt : u < v := by
      rw [Fin.lt_def, ← coe_wirePerm_inv_val D ⟨y, hy_lt⟩, ← coe_wirePerm_inv_val D ⟨x, hx_lt⟩]
      exact hinv
    have hwu : (D.wirePerm : Equiv.Perm ℕ) u.val = y := by
      rw [D.wirePerm_def, coe_ofPermFin, dite_eq_left u.isLt]; simp [u]
    have hwv : (D.wirePerm : Equiv.Perm ℕ) v.val = x := by
      rw [D.wirePerm_def, coe_ofPermFin, dite_eq_left v.isLt]; simp [v]
    have hinv_uv : (u.val, v.val) ∈ inversionFinset D.wirePerm :=
      mem_inversionFinset_iff.mpr ⟨Fin.lt_def.mp huv_lt, by rw [hwu, hwv]; exact hxy⟩
    have hodd := (D.mem_inversionFinset_wirePerm_iff_odd huv_lt).mp hinv_uv
    have hpos : 0 < (D.crossings.filter fun p ↦
        s(D.leftWire p.1 p.2, D.botWire p.1 p.2) = s(u, v)).card :=
      Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at hodd; exact absurd hodd (by decide)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hq
    refine ⟨q, hq.1, ?_⟩
    have hq' := D.mem_upper q hq.1
    rw [westPipe_eq_wirePerm_leftWire D (by omega), southPipe_eq_wirePerm_botWire D hq']
    rcases Sym2.eq_iff.mp hq.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hwu, hwv, Sym2.eq_swap]
    · rw [h1, h2, hwu, hwv]

/-- Unique crossing position `(r, c) : ℕ × ℕ` of pipes `a` and `b` in a reduced pipe dream `D`
(when they cross). -/
noncomputable def crossingPos {n : ℕ} (D : PipeDream n) (a b : ℕ) : ℕ × ℕ :=
  @dite _ (∃ q : Fin n × Fin n, q ∈ D.crossings ∧
      s(westPipe D q.1.val q.2.val, southPipe D q.1.val q.2.val) = s(a, b))
    (Classical.propDecidable _)
    (fun h ↦ ((Classical.choose h).1.val, (Classical.choose h).2.val))
    (fun _ ↦ (0, 0))

theorem crossingPos_spec {n : ℕ} {D : PipeDream n} {a b : ℕ} (hred : D.IsReduced)
    (hab : a ≠ b) (hcross : (min a b, max a b) ∈ inversionFinset D.wirePerm⁻¹) :
    isCross D (crossingPos D a b) ∧
    s(westPipe D (crossingPos D a b).1 (crossingPos D a b).2,
      southPipe D (crossingPos D a b).1 (crossingPos D a b).2) = s(a, b) := by
  classical
  have hex := (crossing_iff_mem_inversionFinset_inv hred hab).mpr hcross
  rw [crossingPos, dite_eq_left hex]
  obtain ⟨hm, hsym⟩ := Classical.choose_spec hex
  exact ⟨⟨(Classical.choose hex).1.isLt, (Classical.choose hex).2.isLt, hm⟩, hsym⟩

theorem eq_crossingPos_of_isReduced {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {a b : ℕ} {q : ℕ × ℕ} (hq : isCross D q)
    (hsym : s(westPipe D q.1 q.2, southPipe D q.1 q.2) = s(a, b)) :
    q = crossingPos D a b := by
  classical
  have hne : a ≠ b := by
    intro h
    subst h
    have := westPipe_ne_southPipe D q.1 q.2
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact this (h1.trans h2.symm)
  have hinv := (crossing_iff_mem_inversionFinset_inv hred hne).mp
    ⟨(⟨q.1, hq.1⟩, ⟨q.2, hq.2.1⟩), hq.2.2, hsym⟩
  have hex := (crossing_iff_mem_inversionFinset_inv hred hne).mpr hinv
  rw [crossingPos, dite_eq_left hex]
  obtain ⟨hm', hsym'⟩ := Classical.choose_spec hex
  have heq := crossing_unique_of_isReduced hred hq.2.2 hm' (hsym.trans hsym'.symm)
  exact Prod.ext (congrArg Fin.val (congrArg Prod.fst heq))
    (congrArg Fin.val (congrArg Prod.snd heq))

theorem crossingPos_symm {n : ℕ} (D : PipeDream n) (a b : ℕ) :
    crossingPos D a b = crossingPos D b a := by
  simp only [crossingPos, Sym2.eq_swap]

end CrossingsAndOrder

end Papers.arxiv_2508_11879
