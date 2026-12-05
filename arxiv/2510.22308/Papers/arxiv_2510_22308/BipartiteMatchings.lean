module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anas A. Rahman, Daniel Munoz George, and James A. Mingo, "Corrections to Classical Matrix
Ensemble Moments, Non-Crossing Annular Pairings, and Ribbon Graphs", arXiv:2510.22308 (2025-10-25),
https://arxiv.org/abs/2510.22308v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2510_22308.Hypermaps

import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Bipartite Half-Edge Indexing and Quarter-Edge Matching Bijection

Formalization of the half-edge indexing (`bipHalfEquiv`, `bipWhiteIdx`, `bipBlackIdx`), the
bipartite quarter-edge involution construction `bipartiteTau1OfMatching` from a half-edge matching
`TauCeti.PerfectMatching (Fin (2 * n))`, the canonical bijection `bipartiteTau1EquivMatching` with
bipartite ribbon-graph involutions preserving `isPosBlack n`, and white/black vertex-labeling
cycle-counting formulas used in the LOE moment genus expansion (`arXiv:2510.22308`, 2025-10-25).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2510_22308`:

- `bipHalfEquiv`, `bipHalfEquiv_apply_zero`, `bipHalfEquiv_apply_one`: identification
  `Fin 2 × Fin n ≃ Fin (2 * n)` sending `(0, u) ↦ 2 * u` and `(1, u) ↦ 2 * u + 1`.
- `bipWhiteIdx`, `bipBlackIdx`, `bipWhiteIdx_bipHalfEquiv`, `bipBlackIdx_bipHalfEquiv`: white-vertex
  and black-vertex indices on `Fin (2 * n)`.
- `bipartiteTau1OfMatching`, `bipartiteTau1OfMatching_apply`, `bipartiteTau1OfMatching_fst`,
  `isPerfectMatching_bipartiteTau1OfMatching`, `tau0_mul_bipartiteTau1OfMatching_comm`,
  `isPerfectMatching_tau0_mul_bipartiteTau1OfMatching`,
  `isPosBlack_bipartiteTau1OfMatching_iff`, `isPosWhite_bipartiteTau1OfMatching_iff`: construction
  and ribbon-graph properties of the bipartite quarter-edge pairing associated to a half-edge
  matching.
- `bipartiteTau1EquivMatching`, `bipartiteTau1EquivMatching_apply_coe`,
  `bipartiteTau1EquivMatching_symm_apply_tau1`: canonical bijection between
  `TauCeti.PerfectMatching (Fin (2 * n))` and bipartite quarter-edge involutions preserving
  `isPosBlack n`.
- `sum_ite_white_eq_pow`, `sum_ite_black_eq_pow`: cycle-power evaluation of sums over white and
  black vertex labelings invariant under a half-edge matching.

## Source correspondence

- `AnnularPairings.tex`:
  - Section 1.1 (lines 244–261), and Section 3:
    `bipHalfEquiv`, `bipWhiteIdx`, `bipBlackIdx`, `bipartiteTau1OfMatching`,
    `bipartiteTau1EquivMatching`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_22308

open Equiv Equiv.Perm Finset TauCeti
open scoped BigOperators

/-! ### Internal Permutation and Rotation Helpers -/

section Helpers

private lemma val_finRotate_eq_ite {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if i.1 + 1 = m then 0 else i.1 + 1 := by
  cases m with
  | zero => exact i.elim0
  | succ k =>
    by_cases h : i.1 + 1 = k + 1
    · have hl : i = Fin.last k := Fin.ext (by simp [Fin.val_last]; omega)
      rw [hl, finRotate_last]
      simp
    · have hlt : i.1 < k := by omega
      have heq : (⟨i.1, hlt.trans_le k.le_succ⟩ : Fin (k + 1)) = i := rfl
      rw [← heq, finRotate_of_lt hlt]
      simp
      omega

private lemma val_finRotate_symm_eq_ite {m : ℕ} (i : Fin m) :
    ((finRotate m).symm i : ℕ) = if i.1 = 0 then m - 1 else i.1 - 1 := by
  have hi := i.isLt
  let j : Fin m := ⟨if i.1 = 0 then m - 1 else i.1 - 1, by split_ifs <;> omega⟩
  have hj : finRotate m j = i := by
    apply Fin.ext
    rw [val_finRotate_eq_ite]
    dsimp only [j]
    split_ifs <;> omega
  have h1 : (finRotate m).symm i = j := by rw [← hj, Equiv.symm_apply_apply]
  rw [h1]

private lemma perm_mapsTo_iff_of_involutive {α : Type*} {π : Equiv.Perm α}
    (hπ : Function.Involutive π) (P : α → Prop) (hP : ∀ x, P x → P (π x)) (x : α) :
    P (π x) ↔ P x :=
  ⟨fun hx ↦ hπ x ▸ hP (π x) hx, hP x⟩

private lemma isPerfectMatching_subtypePerm {α : Type*} {σ : Equiv.Perm α}
    (hσ : TauCeti.IsPerfectMatching σ) {P : α → Prop} (hP : ∀ x, P (σ x) ↔ P x) :
    TauCeti.IsPerfectMatching (σ.subtypePerm hP) :=
  TauCeti.isPerfectMatching_iff.2
    ⟨fun x ↦ Subtype.ext (hσ.apply_apply x.1), fun x h ↦ hσ.apply_ne x.1 (congrArg Subtype.val h)⟩

end Helpers

/-! ### Half-Edge Indexing and Bipartite Quarter-Edge Matchings -/

section BipartiteMatchings

/-- Identification `Fin 2 × Fin n ≃ Fin (2 * n)` sending `(0, u) ↦ 2 * u` and
`(1, u) ↦ 2 * u + 1`. -/
@[expose] def bipHalfEquiv (n : ℕ) : Fin 2 × Fin n ≃ Fin (2 * n) where
  toFun p := if p.1 = 0 then (evenFinEquiv n p.2).1 else (oddFinEquiv n p.2).1
  invFun a :=
    if h : Even a.1 then (0, (evenFinEquiv n).symm ⟨a, h⟩)
    else (1, (oddFinEquiv n).symm ⟨a, Nat.not_even_iff_odd.1 h⟩)
  left_inv p := by
    rcases p with ⟨i, u⟩
    fin_cases i
    · have hev : Even ((evenFinEquiv n u).1 : ℕ) := (evenFinEquiv n u).2
      simp [hev]
    · have hodd : ¬ Even ((oddFinEquiv n u).1 : ℕ) :=
        Nat.not_even_iff_odd.2 (oddFinEquiv n u).2
      simp [hodd]
  right_inv a := by
    dsimp only
    by_cases h : Even a.1
    · rw [dite_eq_left h]
      simp
    · rw [dite_eq_right h]
      simp

/-- Evaluation of `bipHalfEquiv n` on `(0, u)`. -/
@[simp, grind =]
theorem bipHalfEquiv_apply_zero (n : ℕ) (u : Fin n) :
    bipHalfEquiv n (0, u) = (evenFinEquiv n u).1 :=
  rfl

/-- Evaluation of `bipHalfEquiv n` on `(1, u)`. -/
@[simp, grind =]
theorem bipHalfEquiv_apply_one (n : ℕ) (u : Fin n) :
    bipHalfEquiv n (1, u) = (oddFinEquiv n u).1 := by
  simp [bipHalfEquiv]

/-- White-vertex index `u : Fin n` (`j_u`) attached to side `a : Fin (2 * n)` (`a / 2`). -/
@[expose] def bipWhiteIdx (n : ℕ) (a : Fin (2 * n)) : Fin n :=
  ⟨a.1 / 2, by have ha := a.isLt; omega⟩

/-- Black-vertex index `Fin n` (`i_u` on even `2 * u`, `i_{u+1}` on odd `2 * u + 1`) attached to
side `a : Fin (2 * n)`. -/
@[expose] def bipBlackIdx (n : ℕ) (a : Fin (2 * n)) : Fin n :=
  if Even a.1 then ⟨a.1 / 2, by have ha := a.isLt; omega⟩
  else finRotate n ⟨a.1 / 2, by have ha := a.isLt; omega⟩

/-- The white-vertex index of `bipHalfEquiv n p` is the second coordinate `p.2`. -/
theorem bipWhiteIdx_bipHalfEquiv (n : ℕ) (p : Fin 2 × Fin n) :
    bipWhiteIdx n (bipHalfEquiv n p) = p.2 := by
  rcases p with ⟨i, u⟩
  fin_cases i
  · change bipWhiteIdx n (bipHalfEquiv n (0, u)) = u
    rw [bipHalfEquiv_apply_zero]
    apply Fin.ext
    change (2 * u.1) / 2 = u.1
    omega
  · change bipWhiteIdx n (bipHalfEquiv n (1, u)) = u
    rw [bipHalfEquiv_apply_one]
    apply Fin.ext
    change (2 * u.1 + 1) / 2 = u.1
    omega

/-- The black-vertex index of `bipHalfEquiv n p` equals `p.2` when `p.1 = 0` and
`finRotate n p.2` when `p.1 = 1`. -/
theorem bipBlackIdx_bipHalfEquiv (n : ℕ) (p : Fin 2 × Fin n) :
    bipBlackIdx n (bipHalfEquiv n p) = if p.1 = 0 then p.2 else finRotate n p.2 := by
  rcases p with ⟨i, u⟩
  fin_cases i
  · change bipBlackIdx n (bipHalfEquiv n (0, u)) = u
    have hev : Even ((evenFinEquiv n u).1 : ℕ) := (evenFinEquiv n u).2
    simp only [bipHalfEquiv_apply_zero, bipBlackIdx, hev, ↓reduceIte]
    apply Fin.ext
    change (2 * u.1) / 2 = u.1
    omega
  · change bipBlackIdx n (bipHalfEquiv n (1, u)) = finRotate n u
    have hodd : ¬ Even ((oddFinEquiv n u).1 : ℕ) :=
      Nat.not_even_iff_odd.2 (oddFinEquiv n u).2
    simp only [bipHalfEquiv_apply_one, bipBlackIdx, hodd, ite_false]
    congr 1
    apply Fin.ext
    change (2 * u.1 + 1) / 2 = u.1
    omega

private lemma bipWhiteIdx_tau2 {n : ℕ} {x : Fin (2 * n) × Bool} (hx : isPosWhite n x) :
    bipWhiteIdx n (tau2 (2 * n) x).1 = bipWhiteIdx n x.1 := by
  rcases x with ⟨a, b⟩
  rw [isPosWhite_iff, isPosBlack_iff] at hx
  have ha := a.isLt
  apply Fin.ext
  cases b
  · have hev : Even a.1 := by simpa using hx
    simp only [tau2_apply_false, bipWhiteIdx]
    rw [val_finRotate_eq_ite]
    have hne : a.1 + 1 ≠ 2 * n := by rcases hev with ⟨r, hr⟩; omega
    simp only [hne, ↓reduceIte]
    rcases hev with ⟨r, hr⟩
    omega
  · have hodd : Odd a.1 := Nat.not_even_iff_odd.1 (by simpa using hx)
    simp only [tau2_apply_true, bipWhiteIdx]
    rw [val_finRotate_symm_eq_ite]
    rcases hodd with ⟨r, hr⟩
    have ha0 : a.1 ≠ 0 := by omega
    simp only [ha0, ↓reduceIte]
    omega

private lemma bipWhiteIdx_fiber {n : ℕ} {x y : {x : Fin (2 * n) × Bool // isPosWhite n x}}
    (h : bipWhiteIdx n x.1.1 = bipWhiteIdx n y.1.1) :
    y = x ∨ y = (tau2 (2 * n)).subtypePerm (isPosWhite_tau2_iff n) x := by
  have hval : x.1.1.1 / 2 = y.1.1.1 / 2 := by
    have h' := congrArg Fin.val h
    dsimp only [bipWhiteIdx] at h'
    exact h'
  by_cases hpar : Even x.1.1.1 ↔ Even y.1.1.1
  · left
    rcases x with ⟨⟨ax, (_ | _)⟩, hx'⟩ <;> rcases y with ⟨⟨ay, (_ | _)⟩, hy'⟩ <;>
      dsimp only at hval hpar <;>
      simp only [isPosWhite_iff, isPosBlack_iff, Bool.false_eq, Bool.true_eq,
        decide_eq_false_iff_not, decide_eq_true_eq, not_not] at hx' hy'
    · apply Subtype.ext
      change (ay, false) = (ax, false)
      refine Prod.ext (Fin.ext ?_) rfl
      rcases hx' with ⟨r, hr⟩
      rcases hy' with ⟨s, hs⟩
      have hdiv : ay.1 / 2 = ax.1 / 2 := hval.symm
      rw [show ax.1 = 2 * r by omega, show ay.1 = 2 * s by omega] at hdiv ⊢
      omega
    · exact absurd (hpar.1 hx') hy'
    · exact absurd (hpar.2 hy') hx'
    · apply Subtype.ext
      change (ay, true) = (ax, true)
      refine Prod.ext (Fin.ext ?_) rfl
      rcases Nat.not_even_iff_odd.1 hx' with ⟨r, hr⟩
      rcases Nat.not_even_iff_odd.1 hy' with ⟨s, hs⟩
      have hdiv : ay.1 / 2 = ax.1 / 2 := hval.symm
      rw [hr, hs] at hdiv ⊢
      omega
  · right
    apply Subtype.ext
    rcases x with ⟨⟨ax, (_ | _)⟩, hx'⟩ <;> rcases y with ⟨⟨ay, (_ | _)⟩, hy'⟩ <;>
      dsimp only at hval hpar <;>
      simp only [isPosWhite_iff, isPosBlack_iff, Bool.false_eq, Bool.true_eq,
        decide_eq_false_iff_not, decide_eq_true_eq, not_not] at hx' hy'
    · exact absurd ⟨fun _ ↦ hy', fun _ ↦ hx'⟩ hpar
    · change (ay, true) = (tau2 (2 * n)) (ax, false)
      refine Prod.ext (Fin.ext ?_) rfl
      rw [tau2_apply_false, val_finRotate_eq_ite]
      have hne : ax.1 + 1 ≠ 2 * n := by rcases hx' with ⟨r, hr⟩; have := ax.isLt; omega
      simp only [hne, ↓reduceIte]
      rcases hx' with ⟨r, hr⟩
      rcases Nat.not_even_iff_odd.1 hy' with ⟨s, hs⟩
      omega
    · change (ay, false) = (tau2 (2 * n)) (ax, true)
      refine Prod.ext (Fin.ext ?_) rfl
      rw [tau2_apply_true, val_finRotate_symm_eq_ite]
      rcases Nat.not_even_iff_odd.1 hx' with ⟨r, hr⟩
      rcases hy' with ⟨s, hs⟩
      have hax0 : ax.1 ≠ 0 := by omega
      simp only [hax0, ↓reduceIte]
      omega
    · exact absurd ⟨fun h1 ↦ absurd h1 hx', fun h2 ↦ absurd h2 hy'⟩ hpar

private lemma bipBlackIdx_tau2 {n : ℕ} {x : Fin (2 * n) × Bool} (hx : isPosBlack n x) :
    bipBlackIdx n (tau2 (2 * n) x).1 = bipBlackIdx n x.1 := by
  rcases x with ⟨a, b⟩
  rw [isPosBlack_iff] at hx
  have ha := a.isLt
  cases b
  · have hodd : Odd a.1 := Nat.not_even_iff_odd.1 (by simpa using hx)
    have hne_ev : ¬ Even a.1 := Nat.not_even_iff_odd.2 hodd
    have hev_rot : Even (finRotate (2 * n) a).1 := by
      rw [val_finRotate_eq_ite]
      rcases hodd with ⟨r, hr⟩
      split_ifs with h
      · exact ⟨0, rfl⟩
      · exact ⟨r + 1, by omega⟩
    simp only [tau2_apply_false, bipBlackIdx, hev_rot, ↓reduceIte, hne_ev]
    apply Fin.ext
    have h1 := val_finRotate_eq_ite a
    have h2 := val_finRotate_eq_ite (⟨a.1 / 2, by omega⟩ : Fin n)
    change (finRotate (2 * n) a).1 / 2 = (finRotate n ⟨a.1 / 2, by omega⟩).1
    rw [h1, h2]
    dsimp only
    rcases hodd with ⟨r, hr⟩
    split_ifs <;> omega
  · have hev : Even a.1 := by simpa using hx
    have hodd_symm : ¬ Even ((finRotate (2 * n)).symm a).1 := by
      rw [val_finRotate_symm_eq_ite]
      rcases hev with ⟨r, hr⟩
      split_ifs with h
      · exact Nat.not_even_iff_odd.2 ⟨n - 1, by omega⟩
      · exact Nat.not_even_iff_odd.2 ⟨r - 1, by omega⟩
    simp only [tau2_apply_true, bipBlackIdx, hodd_symm, ↓reduceIte, hev]
    apply Fin.ext
    have h1 := val_finRotate_symm_eq_ite a
    have h2 : (finRotate n ⟨((finRotate (2 * n)).symm a).1 / 2, by omega⟩ : ℕ) =
        if ((finRotate (2 * n)).symm a).1 / 2 + 1 = n then 0
        else ((finRotate (2 * n)).symm a).1 / 2 + 1 :=
      val_finRotate_eq_ite _
    change (finRotate n ⟨((finRotate (2 * n)).symm a).1 / 2, by omega⟩).1 = a.1 / 2
    rw [h2, h1]
    rcases hev with ⟨r, hr⟩
    split_ifs <;> omega

private lemma bipBlackIdx_fiber {n : ℕ} {x y : {x : Fin (2 * n) × Bool // isPosBlack n x}}
    (h : bipBlackIdx n x.1.1 = bipBlackIdx n y.1.1) :
    y = x ∨ y = (tau2 (2 * n)).subtypePerm (isPosBlack_tau2_iff n) x := by
  by_cases hpar : Even x.1.1.1 ↔ Even y.1.1.1
  · left
    rcases x with ⟨⟨ax, (_ | _)⟩, hx'⟩ <;> rcases y with ⟨⟨ay, (_ | _)⟩, hy'⟩ <;>
      dsimp only at h hpar
    · have hoddx : ¬ Even ax.1 := by simpa [isPosBlack_iff] using hx'
      have hoddy : ¬ Even ay.1 := by simpa [isPosBlack_iff] using hy'
      simp only [bipBlackIdx, hoddx, ↓reduceIte, hoddy] at h
      have hdiv : ay.1 / 2 = ax.1 / 2 := by
        simpa using (congrArg Fin.val ((finRotate n).injective h)).symm
      apply Subtype.ext
      change (ay, false) = (ax, false)
      refine Prod.ext (Fin.ext ?_) rfl
      rcases Nat.not_even_iff_odd.1 hoddx with ⟨r, hr⟩
      rcases Nat.not_even_iff_odd.1 hoddy with ⟨s, hs⟩
      rw [hr, hs] at hdiv ⊢
      omega
    · simp only [isPosBlack_iff, Bool.false_eq, decide_eq_false_iff_not, Bool.true_eq,
        decide_eq_true_eq] at hx' hy'
      exact absurd (hpar.2 hy') hx'
    · simp only [isPosBlack_iff, Bool.true_eq, decide_eq_true_eq, Bool.false_eq,
        decide_eq_false_iff_not] at hx' hy'
      exact absurd (hpar.1 hx') hy'
    · have hevx : Even ax.1 := by simpa [isPosBlack_iff] using hx'
      have hevy : Even ay.1 := by simpa [isPosBlack_iff] using hy'
      simp only [bipBlackIdx, hevx, ↓reduceIte, hevy] at h
      have hdiv : ay.1 / 2 = ax.1 / 2 := by
        simpa using (congrArg Fin.val h).symm
      apply Subtype.ext
      change (ay, true) = (ax, true)
      refine Prod.ext (Fin.ext ?_) rfl
      rcases hevx with ⟨r, hr⟩
      rcases hevy with ⟨s, hs⟩
      rw [show ax.1 = 2 * r by omega, show ay.1 = 2 * s by omega] at hdiv ⊢
      omega
  · right
    apply Subtype.ext
    rcases x with ⟨⟨ax, (_ | _)⟩, hx'⟩ <;> rcases y with ⟨⟨ay, (_ | _)⟩, hy'⟩ <;>
      dsimp only at h hpar ⊢
    · simp only [isPosBlack_iff, Bool.false_eq, decide_eq_false_iff_not] at hx' hy'
      exact absurd ⟨fun h1 ↦ absurd h1 hx', fun h2 ↦ absurd h2 hy'⟩ hpar
    · have hoddx : ¬ Even ax.1 := by simpa using hx'
      have hevy : Even ay.1 := by simpa using hy'
      change (ay, true) = (tau2 (2 * n)) (ax, false)
      refine Prod.ext (Fin.ext ?_) rfl
      rw [tau2_apply_false, val_finRotate_eq_ite]
      simp only [bipBlackIdx, hoddx, ↓reduceIte, hevy, Fin.ext_iff] at h
      have hrot : (finRotate n ⟨ax.1 / 2, by omega⟩ : ℕ) =
          if ax.1 / 2 + 1 = n then 0 else ax.1 / 2 + 1 := val_finRotate_eq_ite _
      rw [hrot] at h
      have hax := ax.isLt
      have hay := ay.isLt
      rcases Nat.not_even_iff_odd.1 hoddx with ⟨r, hr⟩
      rcases hevy with ⟨s, hs⟩
      change (if ax.1 / 2 + 1 = n then 0 else ax.1 / 2 + 1) = ay.1 / 2 at h
      change ay.1 = if ax.1 + 1 = 2 * n then 0 else ax.1 + 1
      rw [hr] at h ⊢
      rw [show ay.1 = 2 * s by omega] at h hay ⊢
      have hr_lt : r < n := by omega
      have hs_lt : s < n := by omega
      have hdiv1 : (2 * r + 1) / 2 = r := by omega
      have hdiv2 : (2 * s) / 2 = s := by omega
      rw [hdiv1, hdiv2] at h
      split_ifs at h ⊢ <;> omega
    · have hevx : Even ax.1 := by simpa using hx'
      have hoddy : ¬ Even ay.1 := by simpa using hy'
      change (ay, false) = (tau2 (2 * n)) (ax, true)
      refine Prod.ext (Fin.ext ?_) rfl
      rw [tau2_apply_true, val_finRotate_symm_eq_ite]
      simp only [bipBlackIdx, hevx, ↓reduceIte, hoddy, Fin.ext_iff] at h
      have hrot : (finRotate n ⟨ay.1 / 2, by omega⟩ : ℕ) =
          if ay.1 / 2 + 1 = n then 0 else ay.1 / 2 + 1 := val_finRotate_eq_ite _
      rw [hrot] at h
      have hax := ax.isLt
      have hay := ay.isLt
      rcases hevx with ⟨r, hr⟩
      rcases Nat.not_even_iff_odd.1 hoddy with ⟨s, hs⟩
      change ax.1 / 2 = if ay.1 / 2 + 1 = n then 0 else ay.1 / 2 + 1 at h
      change ay.1 = if ax.1 = 0 then 2 * n - 1 else ax.1 - 1
      rw [hs] at h hay ⊢
      rw [show ax.1 = 2 * r by omega] at h ⊢
      have hr_lt : r < n := by omega
      have hs_lt : s < n := by omega
      have hdiv1 : (2 * r) / 2 = r := by omega
      have hdiv2 : (2 * s + 1) / 2 = s := by omega
      rw [hdiv1, hdiv2] at h
      split_ifs at h ⊢ <;> omega
    · simp only [isPosBlack_iff, Bool.true_eq, decide_eq_true_eq] at hx' hy'
      exact absurd ⟨fun _ ↦ hy', fun _ ↦ hx'⟩ hpar

private lemma bipartiteTau1Fn_involutive {n : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * n))) :
    Function.Involutive
      (fun p : Fin (2 * n) × Bool ↦
        (σ.val p.1, if decide (Even p.1.1) = decide (Even (σ.val p.1).1) then p.2 else !p.2)) := by
  rintro ⟨a, b⟩
  dsimp only
  rw [σ.apply_apply]
  refine Prod.ext rfl ?_
  by_cases h1 : decide (Even a.1) = decide (Even (σ.val a).1)
  · have h2 : decide (Even (σ.val a).1) = decide (Even a.1) := h1.symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
  · have h2 : decide (Even (σ.val a).1) ≠ decide (Even a.1) := fun h ↦ h1 h.symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
      Bool.not_not]

/-- Construction of a bipartite quarter-edge pairing `Equiv.Perm (Fin (2 * n) × Bool)` from a
half-edge matching `σ : TauCeti.PerfectMatching (Fin (2 * n))`. -/
@[expose] def bipartiteTau1OfMatching {n : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * n))) :
    Equiv.Perm (Fin (2 * n) × Bool) where
  toFun p := (σ.val p.1, if decide (Even p.1.1) = decide (Even (σ.val p.1).1) then p.2 else !p.2)
  invFun p := (σ.val p.1, if decide (Even p.1.1) = decide (Even (σ.val p.1).1) then p.2 else !p.2)
  left_inv p := by exact bipartiteTau1Fn_involutive σ p
  right_inv p := by exact bipartiteTau1Fn_involutive σ p

/-- Evaluation of `bipartiteTau1OfMatching σ` on `p : Fin (2 * n) × Bool`. -/
@[simp, grind =]
theorem bipartiteTau1OfMatching_apply {n : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * n)))
    (p : Fin (2 * n) × Bool) :
    bipartiteTau1OfMatching σ p =
      (σ.val p.1, if decide (Even p.1.1) = decide (Even (σ.val p.1).1) then p.2 else !p.2) :=
  rfl

/-- First coordinate of `bipartiteTau1OfMatching σ p`. -/
@[simp, grind =]
theorem bipartiteTau1OfMatching_fst {n : ℕ} (σ : TauCeti.PerfectMatching (Fin (2 * n)))
    (p : Fin (2 * n) × Bool) : (bipartiteTau1OfMatching σ p).1 = σ.val p.1 :=
  rfl

/-- `bipartiteTau1OfMatching σ` is a fixed-point-free involution on `Fin (2 * n) × Bool`. -/
theorem isPerfectMatching_bipartiteTau1OfMatching {n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n))) :
    TauCeti.IsPerfectMatching (bipartiteTau1OfMatching σ) :=
  TauCeti.isPerfectMatching_iff.2 ⟨bipartiteTau1Fn_involutive σ,
    fun p hp ↦ σ.apply_ne p.1 (congrArg Prod.fst hp)⟩

/-- `bipartiteTau1OfMatching σ` commutes with the sign-flip involution `tau0 (2 * n)`. -/
theorem tau0_mul_bipartiteTau1OfMatching_comm {n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n))) :
    tau0 (2 * n) * bipartiteTau1OfMatching σ = bipartiteTau1OfMatching σ * tau0 (2 * n) := by
  ext ⟨a, b⟩
  · simp [Equiv.Perm.mul_apply]
  · simp only [Equiv.Perm.mul_apply, tau0_apply, bipartiteTau1OfMatching_apply]
    split_ifs <;> cases b <;> rfl

/-- `tau0 (2 * n) * bipartiteTau1OfMatching σ` is a fixed-point-free involution on
`Fin (2 * n) × Bool`. -/
theorem isPerfectMatching_tau0_mul_bipartiteTau1OfMatching {n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n))) :
    TauCeti.IsPerfectMatching (tau0 (2 * n) * bipartiteTau1OfMatching σ) := by
  refine TauCeti.isPerfectMatching_iff.2 ⟨fun p ↦ ?_, fun p hp ↦ ?_⟩
  · have hsq : (tau0 (2 * n) * bipartiteTau1OfMatching σ) *
        (tau0 (2 * n) * bipartiteTau1OfMatching σ) = 1 := by
      calc
        (tau0 (2 * n) * bipartiteTau1OfMatching σ) *
            (tau0 (2 * n) * bipartiteTau1OfMatching σ)
            = tau0 (2 * n) * (bipartiteTau1OfMatching σ * tau0 (2 * n)) *
                bipartiteTau1OfMatching σ := by group
        _ = (tau0 (2 * n) * tau0 (2 * n)) *
              (bipartiteTau1OfMatching σ * bipartiteTau1OfMatching σ) := by
            rw [← tau0_mul_bipartiteTau1OfMatching_comm]; group
        _ = 1 := by
            rw [tau0_mul_self, one_mul]
            exact Equiv.ext (isPerfectMatching_bipartiteTau1OfMatching σ).apply_apply
    simpa using DFunLike.congr_fun hsq p
  · exact σ.apply_ne p.1 (congrArg Prod.fst hp)

/-- `bipartiteTau1OfMatching σ` preserves the black quarter-edge predicate `isPosBlack n`. -/
theorem isPosBlack_bipartiteTau1OfMatching_iff {n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n) × Bool) :
    isPosBlack n (bipartiteTau1OfMatching σ x) ↔ isPosBlack n x := by
  rcases x with ⟨a, b⟩
  simp only [isPosBlack_iff, bipartiteTau1OfMatching_apply]
  cases b <;> cases h1 : decide (Even a.1) <;> cases h2 : decide (Even (σ.val a).1) <;>
    simp

/-- `bipartiteTau1OfMatching σ` preserves the white quarter-edge predicate `isPosWhite n`. -/
theorem isPosWhite_bipartiteTau1OfMatching_iff {n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n))) (x : Fin (2 * n) × Bool) :
    isPosWhite n (bipartiteTau1OfMatching σ x) ↔ isPosWhite n x :=
  not_congr (isPosBlack_bipartiteTau1OfMatching_iff σ x)

private lemma tau1_fst_involutive {n : ℕ} {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁) (hcomm : tau0 (2 * n) * τ₁ = τ₁ * tau0 (2 * n)) :
    Function.Involutive (fun a : Fin (2 * n) ↦ (τ₁ (a, true)).1) := fun a ↦ by
  have hfst : ∀ x : Fin (2 * n) × Bool, (τ₁ x).1 = (τ₁ (x.1, true)).1 := fun x ↦ by
    rcases x with ⟨i, (_ | _)⟩
    · have hc := congrArg Prod.fst (DFunLike.congr_fun hcomm (i, true))
      simpa [Equiv.Perm.mul_apply] using hc.symm
    · rfl
  have h := congrArg Prod.fst (hpm.apply_apply (a, true))
  change (τ₁ (τ₁ (a, true))).1 = a at h
  rw [hfst (τ₁ (a, true))] at h
  exact h

private lemma tau1_fst_apply_ne {n : ℕ} {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hpm : TauCeti.IsPerfectMatching τ₁)
    (hprod : TauCeti.IsPerfectMatching (tau0 (2 * n) * τ₁)) (a : Fin (2 * n)) :
    (τ₁ (a, true)).1 ≠ a := by
  intro ha
  rcases hval : τ₁ (a, true) with ⟨j, (_ | _)⟩
  · have hj : j = a := by simpa [hval] using ha
    rw [hj] at hval
    exact hprod.apply_ne (a, true) (by simp [Equiv.Perm.mul_apply, hval])
  · have hj : j = a := by simpa [hval] using ha
    rw [hj] at hval
    exact hpm.apply_ne (a, true) hval

/-- Bijection between half-edge matchings `TauCeti.PerfectMatching (Fin (2 * n))` and bipartite
quarter-edge ribbon-graph involutions preserving `isPosBlack n`. -/
def bipartiteTau1EquivMatching (n : ℕ) :
    TauCeti.PerfectMatching (Fin (2 * n)) ≃
      {τ₁ : Equiv.Perm (Fin (2 * n) × Bool) //
        TauCeti.IsPerfectMatching τ₁ ∧ tau0 (2 * n) * τ₁ = τ₁ * tau0 (2 * n) ∧
          TauCeti.IsPerfectMatching (tau0 (2 * n) * τ₁) ∧
          ∀ x, isPosBlack n x → isPosBlack n (τ₁ x)} where
  toFun σ :=
    ⟨bipartiteTau1OfMatching σ,
      isPerfectMatching_bipartiteTau1OfMatching σ,
      tau0_mul_bipartiteTau1OfMatching_comm σ,
      isPerfectMatching_tau0_mul_bipartiteTau1OfMatching σ,
      fun x hx ↦ (isPosBlack_bipartiteTau1OfMatching_iff σ x).2 hx⟩
  invFun τ₁ :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun a ↦ (τ₁.1 (a, true)).1)
      (tau1_fst_involutive τ₁.2.1 τ₁.2.2.1)
      (tau1_fst_apply_ne τ₁.2.1 τ₁.2.2.2.1)
  left_inv σ := by
    apply Subtype.ext
    ext1 a
    dsimp only
    rw [TauCeti.PerfectMatching.ofInvolutive_apply, bipartiteTau1OfMatching_fst]
  right_inv τ₁ := by
    apply Subtype.ext
    ext1 ⟨a, b⟩
    have hfst : ∀ x : Fin (2 * n) × Bool, (τ₁.1 x).1 = (τ₁.1 (x.1, true)).1 := fun x ↦ by
      rcases x with ⟨i, (_ | _)⟩
      · have hc := congrArg Prod.fst (DFunLike.congr_fun τ₁.2.2.1 (i, true))
        simpa [Equiv.Perm.mul_apply] using hc.symm
      · rfl
    have hcomm_snd : ∀ i : Fin (2 * n), (τ₁.1 (i, false)).2 = !(τ₁.1 (i, true)).2 := fun i ↦ by
      have hc := congrArg Prod.snd (DFunLike.congr_fun τ₁.2.2.1 (i, true))
      simp only [Equiv.Perm.mul_apply, tau0_apply] at hc
      exact eq_comm.1 (Bool.not_inj (by simpa using hc))
    let σ := TauCeti.PerfectMatching.ofInvolutive
      (f := fun a ↦ (τ₁.1 (a, true)).1)
      (tau1_fst_involutive τ₁.2.1 τ₁.2.2.1)
      (tau1_fst_apply_ne τ₁.2.1 τ₁.2.2.2.1)
    have hσ_val : ∀ x : Fin (2 * n), σ.val x = (τ₁.1 (x, true)).1 := fun x ↦
      TauCeti.PerfectMatching.ofInvolutive_apply _ _ x
    dsimp only
    rw [bipartiteTau1OfMatching_apply]
    refine Prod.ext ((hσ_val a).trans (hfst (a, b)).symm) ?_
    rw [hσ_val a]
    cases b
    · have hB := perm_mapsTo_iff_of_involutive τ₁.2.1.involutive (isPosBlack n)
        τ₁.2.2.2.2 (a, false)
      rw [isPosBlack_iff, isPosBlack_iff, hfst (a, false)] at hB
      rw [hcomm_snd a]
      cases h1 : decide (Even a.1) <;> cases h2 : decide (Even (τ₁.1 (a, true)).1.1) <;>
        cases h3 : (τ₁.1 (a, true)).2 <;> simp_all
    · have hB := perm_mapsTo_iff_of_involutive τ₁.2.1.involutive (isPosBlack n)
        τ₁.2.2.2.2 (a, true)
      rw [isPosBlack_iff, isPosBlack_iff] at hB
      cases h1 : decide (Even a.1) <;> cases h2 : decide (Even (τ₁.1 (a, true)).1.1) <;>
        cases h3 : (τ₁.1 (a, true)).2 <;> simp_all

/-- Coercion of `bipartiteTau1EquivMatching n σ` to `Equiv.Perm (Fin (2 * n) × Bool)`. -/
@[simp, grind =]
theorem bipartiteTau1EquivMatching_apply_coe (n : ℕ)
    (σ : TauCeti.PerfectMatching (Fin (2 * n))) :
    (bipartiteTau1EquivMatching n σ).1 = bipartiteTau1OfMatching σ := by
  rfl

/-- Applying `bipartiteTau1OfMatching` to `(bipartiteTau1EquivMatching n).symm τ₁` recovers
`τ₁.1`. -/
@[simp, grind =]
theorem bipartiteTau1EquivMatching_symm_apply_tau1 (n : ℕ)
    (τ₁ : {τ₁ : Equiv.Perm (Fin (2 * n) × Bool) //
      TauCeti.IsPerfectMatching τ₁ ∧ tau0 (2 * n) * τ₁ = τ₁ * tau0 (2 * n) ∧
        TauCeti.IsPerfectMatching (tau0 (2 * n) * τ₁) ∧
        ∀ x, isPosBlack n x → isPosBlack n (τ₁ x)}) :
    bipartiteTau1OfMatching ((bipartiteTau1EquivMatching n).symm τ₁) = τ₁.1 :=
  congrArg Subtype.val ((bipartiteTau1EquivMatching n).apply_symm_apply τ₁)

private lemma sum_ite_idx_eq_pow {𝕂 : Type*} [Semiring 𝕂] {n : ℕ} (R : ℕ)
    (P : Fin (2 * n) × Bool → Prop)
    (idx : Fin (2 * n) → Fin n)
    (rep : Fin n → {x : Fin (2 * n) × Bool // P x})
    (hP_tau2 : ∀ x, P (tau2 (2 * n) x) ↔ P x)
    (hidx_tau2 : ∀ x : {x // P x}, idx (tau2 (2 * n) x.1).1 = idx x.1.1)
    (hidx_fiber : ∀ x y : {x // P x}, idx x.1.1 = idx y.1.1 →
      y = x ∨ y = (tau2 (2 * n)).subtypePerm hP_tau2 x)
    (hidx_rep : ∀ u : Fin n, idx (rep u).1.1 = u)
    (hP_cov : ∀ a : Fin (2 * n), ∃ b : Bool, P (a, b))
    (σ : TauCeti.PerfectMatching (Fin (2 * n)))
    {τ₁ : Equiv.Perm (Fin (2 * n) × Bool)}
    (hτ₁ : TauCeti.IsPerfectMatching τ₁)
    (hP_tau1 : ∀ x, P (τ₁ x) ↔ P x)
    (hfst : ∀ x, (τ₁ x).1 = σ.val x.1)
    [DecidablePred fun f : Fin n → Fin R ↦ ∀ a : Fin (2 * n), f (idx a) = f (idx (σ.val a))] :
    (∑ f : Fin n → Fin R,
        if ∀ a : Fin (2 * n), f (idx a) = f (idx (σ.val a)) then (1 : 𝕂) else 0) =
      (R : 𝕂) ^ (TauCeti.orbitCount
        ((tau2 (2 * n) * τ₁).subtypePerm fun x ↦ (hP_tau2 (τ₁ x)).trans (hP_tau1 x)) / 2) := by
  classical
  have hsub :
      (∑ f : Fin n → Fin R,
          if ∀ a : Fin (2 * n), f (idx a) = f (idx (σ.val a)) then (1 : 𝕂) else 0) =
        ((Finset.univ.filter fun f : Fin n → Fin R ↦
          ∀ a : Fin (2 * n), f (idx a) = f (idx (σ.val a))).card : 𝕂) := by
    rw [Finset.sum_boole]
  rw [hsub]
  let τ₁P : Equiv.Perm {x : Fin (2 * n) × Bool // P x} := τ₁.subtypePerm hP_tau1
  let τ₂P : Equiv.Perm {x : Fin (2 * n) × Bool // P x} := (tau2 (2 * n)).subtypePerm hP_tau2
  have hτ₁P : TauCeti.IsPerfectMatching τ₁P := isPerfectMatching_subtypePerm hτ₁ hP_tau1
  have hτ₂P : TauCeti.IsPerfectMatching τ₂P :=
    isPerfectMatching_subtypePerm (isPerfectMatching_tau2 (2 * n)) hP_tau2
  let rSet : Setoid {x : Fin (2 * n) × Bool // P x} :=
    Relation.EqvGen.setoid fun x y ↦ y = τ₁P x ∨ y = τ₂P x
  let e : {f : Fin n → Fin R // ∀ a : Fin (2 * n), f (idx a) = f (idx (σ.val a))} ≃
      (Quotient rSet → Fin R) :=
    { toFun := fun f ↦ Quotient.lift (fun x ↦ f.1 (idx x.1.1)) fun x y hxy ↦ by
        induction hxy with
        | rel a b hab =>
          rcases hab with rfl | rfl
          · change f.1 (idx a.1.1) = f.1 (idx (τ₁ a.1).1)
            rw [hfst a.1]
            exact f.2 a.1.1
          · change f.1 (idx a.1.1) = f.1 (idx (tau2 (2 * n) a.1).1)
            rw [hidx_tau2 a]
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      invFun := fun g ↦
        ⟨fun u ↦ g (Quotient.mk rSet (rep u)), fun a ↦ by
          obtain ⟨b, hb⟩ := hP_cov a
          let x : {x : Fin (2 * n) × Bool // P x} := ⟨(a, b), hb⟩
          have hmk : ∀ z : {x : Fin (2 * n) × Bool // P x},
              Quotient.mk rSet (rep (idx z.1.1)) = Quotient.mk rSet z := fun z ↦ by
            have hid : idx (rep (idx z.1.1)).1.1 = idx z.1.1 := hidx_rep (idx z.1.1)
            rcases hidx_fiber (rep (idx z.1.1)) z hid with h | h
            · exact congrArg (Quotient.mk rSet) h.symm
            · exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr h))
          have hx_eq : Quotient.mk rSet x = Quotient.mk rSet (τ₁P x) :=
            Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl rfl))
          have h1 : g (Quotient.mk rSet (rep (idx a))) = g (Quotient.mk rSet x) :=
            congrArg g (hmk x)
          have h2 : g (Quotient.mk rSet (rep (idx (τ₁P x).1.1))) =
              g (Quotient.mk rSet (τ₁P x)) := congrArg g (hmk (τ₁P x))
          have h3 : (τ₁P x).1.1 = σ.val a := hfst (a, b)
          dsimp only
          rw [h1, ← h3, h2, ← hx_eq]⟩
      left_inv := fun f ↦ Subtype.ext (funext fun u ↦ by dsimp; rw [hidx_rep u])
      right_inv := fun g ↦ funext fun q ↦ Quotient.inductionOn q fun z ↦ by
        dsimp
        have hid : idx (rep (idx z.1.1)).1.1 = idx z.1.1 := hidx_rep (idx z.1.1)
        rcases hidx_fiber (rep (idx z.1.1)) z hid with h | h
        · exact congrArg g (congrArg (Quotient.mk rSet) h.symm)
        · exact congrArg g (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr h))) }
  have hprod_eq : τ₂P * τ₁P =
      (tau2 (2 * n) * τ₁).subtypePerm fun x ↦ (hP_tau2 (τ₁ x)).trans (hP_tau1 x) := by
    ext1 x
    rfl
  have h2card := hτ₂P.two_mul_card_quotient_eqvGen hτ₁P
  change 2 * Nat.card (Quotient rSet) = TauCeti.orbitCount (τ₂P * τ₁P) at h2card
  rw [hprod_eq] at h2card
  have hcard_q : Nat.card (Quotient rSet) = TauCeti.orbitCount
      ((tau2 (2 * n) * τ₁).subtypePerm fun x ↦ (hP_tau2 (τ₁ x)).trans (hP_tau1 x)) / 2 := by
    omega
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, hcard_q, Nat.cast_pow]

/-- Count of white-vertex labelings `j : Fin n → Fin M` invariant under a half-edge matching `σ`,
expressed via half the cycle count of `tau2 (2 * n) * bipartiteTau1OfMatching σ` on `W(n)`. -/
theorem sum_ite_white_eq_pow {𝕂 : Type*} [Semiring 𝕂] {M n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n)))
    (hpres : ∀ x, isPosWhite n ((tau2 (2 * n) * bipartiteTau1OfMatching σ) x) ↔
      isPosWhite n x)
    [DecidablePred fun j : Fin n → Fin M ↦
      ∀ a : Fin (2 * n), j (bipWhiteIdx n a) = j (bipWhiteIdx n (σ.val a))] :
    (∑ j : Fin n → Fin M,
        if ∀ a : Fin (2 * n), j (bipWhiteIdx n a) = j (bipWhiteIdx n (σ.val a))
        then (1 : 𝕂) else 0) =
      (M : 𝕂) ^ (TauCeti.orbitCount
        ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm hpres) / 2) :=
  sum_ite_idx_eq_pow M (isPosWhite n) (bipWhiteIdx n)
    (fun u ↦ ⟨((evenFinEquiv n u).1, false), by
      simp [isPosWhite_iff, isPosBlack_iff, (evenFinEquiv n u).2]⟩)
    (isPosWhite_tau2_iff n)
    (fun x ↦ bipWhiteIdx_tau2 x.2)
    (fun _ _ h ↦ bipWhiteIdx_fiber h)
    (fun u ↦ Fin.ext (by change (2 * u.1) / 2 = u.1; omega))
    (fun a ↦ ⟨!decide (Even a.1), by simp [isPosWhite_iff, isPosBlack_iff]⟩)
    σ (isPerfectMatching_bipartiteTau1OfMatching σ)
    (isPosWhite_bipartiteTau1OfMatching_iff σ) (bipartiteTau1OfMatching_fst σ)

/-- Count of black-vertex labelings `i : Fin n → Fin N` invariant under a half-edge matching `σ`,
expressed via half the cycle count of `tau2 (2 * n) * bipartiteTau1OfMatching σ` on `B(n)`. -/
theorem sum_ite_black_eq_pow {𝕂 : Type*} [Semiring 𝕂] {N n : ℕ}
    (σ : TauCeti.PerfectMatching (Fin (2 * n)))
    (hpres : ∀ x, isPosBlack n ((tau2 (2 * n) * bipartiteTau1OfMatching σ) x) ↔
      isPosBlack n x)
    [DecidablePred fun i : Fin n → Fin N ↦
      ∀ a : Fin (2 * n), i (bipBlackIdx n a) = i (bipBlackIdx n (σ.val a))] :
    (∑ i : Fin n → Fin N,
        if ∀ a : Fin (2 * n), i (bipBlackIdx n a) = i (bipBlackIdx n (σ.val a))
        then (1 : 𝕂) else 0) =
      (N : 𝕂) ^ (TauCeti.orbitCount
        ((tau2 (2 * n) * bipartiteTau1OfMatching σ).subtypePerm hpres) / 2) :=
  sum_ite_idx_eq_pow N (isPosBlack n) (bipBlackIdx n)
    (fun u ↦ ⟨((evenFinEquiv n u).1, true), by simp [isPosBlack_iff, (evenFinEquiv n u).2]⟩)
    (isPosBlack_tau2_iff n)
    (fun x ↦ bipBlackIdx_tau2 x.2)
    (fun _ _ h ↦ bipBlackIdx_fiber h)
    (fun u ↦ by
      have hev : Even ((evenFinEquiv n u).1 : ℕ) := (evenFinEquiv n u).2
      simp only [bipBlackIdx, hev, ↓reduceIte]
      exact Fin.ext (by change (2 * u.1) / 2 = u.1; omega))
    (fun a ↦ ⟨decide (Even a.1), by simp [isPosBlack_iff]⟩)
    σ (isPerfectMatching_bipartiteTau1OfMatching σ)
    (isPosBlack_bipartiteTau1OfMatching_iff σ) (bipartiteTau1OfMatching_fst σ)

end BipartiteMatchings

end Papers.arxiv_2510_22308
