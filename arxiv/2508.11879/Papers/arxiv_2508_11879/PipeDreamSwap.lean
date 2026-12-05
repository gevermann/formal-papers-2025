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

public import Papers.arxiv_2508_11879.PipeDreamMoves

/-!
# Northwest Regions and Definitions of `slide`/`swap` Moves

Formalizes the trajectory and move-definition layer of Section 2.2 of Dennin (`arXiv:2508.11879`):
monotone pipe entry columns `enterCol`/`exitCol`, crossing-row comparison for reduced pipe
dreams, the weakly-northwest relation `IsNorthwestOfPipe D k p`, and the `slide` and `swap` moves
(`def:slide & swap`, including the two-sided inverse `unslidePos` and raw constructions
`toggleCross`, `insertCross`, `swapPD`). Their `wirePerm`/`IsReduced` invariance theorems are
proved in `PipeDreamSwapProps.lean`.

## Main declarations

- `enterCol_zero`, `enterCol_succ`, `enterCol_antitone`, `enterCol_lt_of_not_inv_of_isReduced`,
  `crossingPos_spec_of_lt`, `enterCol_lt_of_bump`: row-wise relative pipe ordering.
- `IsNorthwestOfPipe`, `isNorthwestOfPipe_lt_inv_of_bump`, `not_isCross_enterCol_of_lt`.
- `IsSlidable`, `slidePos`, `unslidePos`, `slidePos_unslidePos`, `unslidePos_slidePos`.
- `IsSwappable`, `isSwappable_iff_order`, `isSwappable_lt_upper`, `swapTarget`, `toggleCross`,
  `insertCross`, `swapPD`.

## Source correspondence

Corresponds to `2_background.tex` (§2.2, `def:slide & swap`,
`fig:slide swap`; see `DeltaWitnesses.lean` for `fig_slideSwap_witness`).

## Formalization Notes

None for the definitions and theorems here (the `\row_q` typo in `2_background.tex:132` for
`\row_p` is resolved directly by using `p.1` in `IsSlidable`; for the third panel of
`fig:slide swap` at `2_background.tex:174-185`, which omits the crossing at `(0, 4)` (`(1, 5)`
1-indexed) and gives `215643` instead of `216543`, see `fig_slideSwap_witness` and
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_inv_apply_self' (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by simp

private lemma perm_apply_inv_self' (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by simp

section RowTrajectoryAndOrder

@[simp]
theorem enterCol_zero {n : ℕ} (D : PipeDream n) (k : ℕ) : enterCol D k 0 = k :=
  (eq_enterCol_of_northPipe_eq (northPipe_zero D k)).symm

theorem enterCol_succ {n : ℕ} (D : PipeDream n) {k r : ℕ}
    (hr : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :
    enterCol D k (r + 1) = exitCol D k r := by
  have h := southPipe_exitCol (D := D) hr
  rw [southPipe_eq_northPipe_succ] at h
  exact (eq_enterCol_of_northPipe_eq h).symm

theorem enterCol_antitone {n : ℕ} (D : PipeDream n) {k r₁ r₂ : ℕ}
    (hr₁ : r₁ ≤ r₂) (hr₂ : r₂ ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :
    enterCol D k r₂ ≤ enterCol D k r₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr₁
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have h1 : r₁ + d < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by omega
    calc enterCol D k (r₁ + (d + 1))
        = enterCol D k ((r₁ + d) + 1) := by ring_nf
      _ = exitCol D k (r₁ + d) := enterCol_succ D h1
      _ ≤ enterCol D k (r₁ + d) := exitCol_le_enterCol h1
      _ ≤ enterCol D k r₁ := ih (by omega) h1.le

theorem eastPipe_eq_of_lt_enterCol_of_eq {n : ℕ} {D : PipeDream n} {k r c : ℕ}
    (hr : r = ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) (hhi : c < enterCol D k r) :
    eastPipe D r c = k := by
  generalize hd : enterCol D k r - c = d
  induction d using Nat.strong_induction_on generalizing c with
  | ind d ih =>
    have hno : ∀ c' : ℕ, southPipe D r c' ≠ k := fun c' hs ↦ by
      have := (exists_southPipe_iff D r k).mp ⟨c', hs⟩
      omega
    by_cases h1 : c + 1 = enterCol D k r
    · have henter : northPipe D r (c + 1) = k := h1 ▸ northPipe_enterCol hr.le
      have hnot : ¬ isCross D (r, c + 1) := fun hmem ↦
        hno (c + 1) ((northPipe_eq_southPipe_of_isCross hmem).symm.trans henter)
      rw [← westPipe_succ, ← northPipe_eq_westPipe_of_not_isCross hnot, henter]
    · have he_c1 : eastPipe D r (c + 1) = k :=
        ih (enterCol D k r - (c + 1)) (by omega) (by omega) rfl
      have hcross : isCross D (r, c + 1) := by
        by_contra hnot
        exact hno (c + 1) ((eastPipe_eq_southPipe_of_not_isCross hnot).symm.trans he_c1)
      rw [← westPipe_succ, ← eastPipe_eq_westPipe_of_isCross hcross, he_c1]

theorem cross_in_row_of_enterCol_lt {n : ℕ} {D : PipeDream n} {a b r : ℕ}
    (hab : a ≠ b) (ha : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a)
    (hb : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b)
    (hent : enterCol D a r < enterCol D b r) :
    (∀ c : ℕ, isCross D (r, c) →
        s(westPipe D r c, southPipe D r c) = s(a, b) →
        c = enterCol D a r ∧
        northPipe D r c = a ∧ southPipe D r c = a ∧
        westPipe D r c = b ∧ eastPipe D r c = b ∧
        exitCol D b r < exitCol D a r) ∧
    (exitCol D b r < exitCol D a r →
      isCross D (r, enterCol D a r) ∧
      s(westPipe D r (enterCol D a r), southPipe D r (enterCol D a r)) = s(a, b)) := by
  constructor
  · intro c hcross hsym
    have hne_ws : westPipe D r c ≠ southPipe D r c := westPipe_ne_southPipe D r c
    rcases Sym2.eq_iff.mp hsym with ⟨hw, hs⟩ | ⟨hw, hs⟩
    · have hc_b : c = exitCol D b r := eq_exitCol_of_southPipe_eq hs
      have hnb : northPipe D r c = b := (northPipe_eq_southPipe_of_isCross hcross).trans hs
      have hc_b2 : c = enterCol D b r := eq_enterCol_of_northPipe_eq hnb
      have hc_le : c ≤ enterCol D a r := by
        obtain ⟨c', hc', h'⟩ := westPipe_eq_northPipe_right D r c
        have := eq_enterCol_of_northPipe_eq (h'.trans hw)
        omega
      omega
    · have hc_a : c = exitCol D a r := eq_exitCol_of_southPipe_eq hs
      have hna : northPipe D r c = a := (northPipe_eq_southPipe_of_isCross hcross).trans hs
      have hc_a2 : c = enterCol D a r := eq_enterCol_of_northPipe_eq hna
      have hea : eastPipe D r c = b := (eastPipe_eq_westPipe_of_isCross hcross).trans hw
      have hcb_le : exitCol D b r ≤ c :=
        col_le_of_eastPipe_eq_of_southPipe_eq D hea (southPipe_exitCol hb)
      have hcb_ne : exitCol D b r ≠ c := fun h ↦ by
        have := southPipe_exitCol hb
        rw [h, hs] at this
        exact hab this
      exact ⟨hc_a2, hna, hs, hw, hea, by omega⟩
  · intro hexit
    have hca : exitCol D a r ≤ enterCol D a r := exitCol_le_enterCol ha
    have hc_pos : 0 < enterCol D a r := by omega
    have hea : eastPipe D r (enterCol D a r - 1) = b :=
      eastPipe_eq_of_between_exitCol_enterCol hb (by omega) (by omega)
    have hwa : westPipe D r (enterCol D a r) = b := by
      have : enterCol D a r = (enterCol D a r - 1) + 1 := by omega
      rw [this, westPipe_succ, hea]
    have hna : northPipe D r (enterCol D a r) = a := northPipe_enterCol ha.le
    have hcross : isCross D (r, enterCol D a r) := by
      by_contra hnot
      exact hab (hna.symm.trans ((northPipe_eq_westPipe_of_not_isCross hnot).trans hwa))
    have hsa : southPipe D r (enterCol D a r) = a :=
      (northPipe_eq_southPipe_of_isCross hcross).symm.trans hna
    exact ⟨hcross, by rw [hwa, hsa, Sym2.eq_swap]⟩

theorem cross_in_row_of_eq_inv_of_enterCol_lt {n : ℕ} {D : PipeDream n} {a b r : ℕ}
    (hab : a ≠ b) (ha : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a)
    (hb : r = ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b)
    (hent : enterCol D a r < enterCol D b r) :
    isCross D (r, enterCol D a r) ∧
    s(westPipe D r (enterCol D a r), southPipe D r (enterCol D a r)) = s(a, b) := by
  have hwa : westPipe D r (enterCol D a r) = b := by
    rcases Nat.eq_zero_or_pos (enterCol D a r) with hc0 | hcpos
    · rw [hc0, westPipe_zero, hb, perm_apply_inv_self']
    · have : enterCol D a r = (enterCol D a r - 1) + 1 := by omega
      rw [this, westPipe_succ]
      exact eastPipe_eq_of_lt_enterCol_of_eq hb (by omega)
  have hna : northPipe D r (enterCol D a r) = a := northPipe_enterCol ha.le
  have hcross : isCross D (r, enterCol D a r) := by
    by_contra hnot
    exact hab (hna.symm.trans ((northPipe_eq_westPipe_of_not_isCross hnot).trans hwa))
  have hsa : southPipe D r (enterCol D a r) = a :=
    (northPipe_eq_southPipe_of_isCross hcross).symm.trans hna
  exact ⟨hcross, by rw [hwa, hsa, Sym2.eq_swap]⟩

theorem no_cross_in_row_of_eq_inv_of_enterCol_lt {n : ℕ} {D : PipeDream n} {a b r : ℕ}
    (ha : r = ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a)
    (hent : enterCol D a r < enterCol D b r) {c : ℕ} (hcross : isCross D (r, c)) :
    s(westPipe D r c, southPipe D r c) ≠ s(a, b) := by
  intro hsym
  have hno : ∀ c', southPipe D r c' ≠ a := fun c' hs ↦ by
    have := (exists_southPipe_iff D r a).mp ⟨c', hs⟩
    omega
  rcases Sym2.eq_iff.mp hsym with ⟨hw, hs⟩ | ⟨hw, hs⟩
  · have hc_b : c = enterCol D b r :=
      eq_enterCol_of_northPipe_eq ((northPipe_eq_southPipe_of_isCross hcross).trans hs)
    have hc_le : c ≤ enterCol D a r := by
      obtain ⟨c', _, h'⟩ := westPipe_eq_northPipe_right D r c
      have := eq_enterCol_of_northPipe_eq (h'.trans hw)
      omega
    omega
  · exact hno c hs

theorem enterCol_lt_of_not_inv_of_isReduced {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {a b : ℕ} (hab : a < b) (hnot : (a, b) ∉ inversionFinset D.wirePerm⁻¹) :
    ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a <
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
    ∀ r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a, enterCol D a r < enterCol D b r := by
  have hnocross : ∀ q, isCross D q →
      s(westPipe D q.1 q.2, southPipe D q.1 q.2) ≠ s(a, b) := fun q hq hsym ↦ by
    rcases (isCross_iff D q).mp hq with ⟨hq1, hq2, hqm⟩
    have hinv := (crossing_iff_mem_inversionFinset_inv hred hab.ne).mp
      ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), hqm, hsym⟩
    rw [min_eq_left hab.le, max_eq_right hab.le] at hinv
    exact hnot hinv
  have hrow : ∀ r : ℕ,
      r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a →
      r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b →
      enterCol D a r < enterCol D b r := by
    intro r
    induction r with
    | zero => intro _ _; simp [hab]
    | succ r ih =>
      intro hra hrb
      have hent := ih (by omega) (by omega)
      rw [enterCol_succ D (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a),
        enterCol_succ D (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b)]
      have hc := (cross_in_row_of_enterCol_lt hab.ne (by omega) (by omega) hent).2
      have hne : exitCol D a r ≠ exitCol D b r := fun h ↦ by
        have h1 := southPipe_exitCol (D := D)
          (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a)
        have h2 := southPipe_exitCol (D := D)
          (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b)
        rw [h] at h1
        exact hab.ne (h1.symm.trans h2)
      by_contra! hle
      have hlt : exitCol D b r < exitCol D a r := lt_of_le_of_ne hle hne.symm
      obtain ⟨hcross, hsym⟩ := hc hlt
      exact hnocross (r, enterCol D a r) hcross hsym
  have hlt_inv : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a <
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by
    by_contra! hle
    have hne : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a ≠
        ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b :=
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ).injective.ne hab.ne
    have hlt : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b <
        ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a := lt_of_le_of_ne hle hne.symm
    have hent := hrow (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b) hlt.le le_rfl
    obtain ⟨hcross, hsym⟩ := cross_in_row_of_eq_inv_of_enterCol_lt hab.ne hlt rfl hent
    exact hnocross _ hcross hsym
  exact ⟨hlt_inv, fun r hr ↦ hrow r hr (hr.trans hlt_inv.le)⟩

theorem crossingPos_spec_of_lt {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {a b : ℕ} (hab : a < b) (hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹) :
    let q := crossingPos D a b
    ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a ∧
    q.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a ∧
    q.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
    q.2 = enterCol D a q.1 ∧
    northPipe D q.1 q.2 = a ∧ southPipe D q.1 q.2 = a ∧
    westPipe D q.1 q.2 = b ∧ eastPipe D q.1 q.2 = b ∧
    (∀ r ≤ q.1, enterCol D a r < enterCol D b r) ∧
    (∀ r, q.1 < r → r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b →
      enterCol D b r < enterCol D a r) := by
  have hinv' : (min a b, max a b) ∈ inversionFinset D.wirePerm⁻¹ := by
    rwa [min_eq_left hab.le, max_eq_right hab.le]
  obtain ⟨hq, hsym⟩ := crossingPos_spec hred hab.ne hinv'
  set q := crossingPos D a b
  have hinv_b_lt_a : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b <
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a :=
    (mem_inversionFinset_iff.mp hinv).2
  have hqa : q.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a := by
    have ha_or_b : (westPipe D q.1 q.2 = a ∧ southPipe D q.1 q.2 = b) ∨
        (westPipe D q.1 q.2 = b ∧ southPipe D q.1 q.2 = a) := Sym2.eq_iff.mp hsym
    rcases ha_or_b with ⟨hw, hs⟩ | ⟨hw, hs⟩
    · have := (exists_southPipe_iff D q.1 b).mp ⟨q.2, hs⟩; omega
    · exact (exists_southPipe_iff D q.1 a).mp ⟨q.2, hs⟩
  have hqb : q.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by
    have ha_or_b : (westPipe D q.1 q.2 = a ∧ southPipe D q.1 q.2 = b) ∨
        (westPipe D q.1 q.2 = b ∧ southPipe D q.1 q.2 = a) := Sym2.eq_iff.mp hsym
    rcases ha_or_b with ⟨hw, hs⟩ | ⟨hw, hs⟩
    · exact ((exists_southPipe_iff D q.1 b).mp ⟨q.2, hs⟩).le
    · obtain ⟨c', _, hc'⟩ := westPipe_eq_northPipe_right D q.1 q.2
      exact (exists_northPipe_iff D q.1 b).mp ⟨c', hc'.trans hw⟩
  have hstep_le : ∀ r ≤ q.1, enterCol D a r < enterCol D b r := by
    intro r hr
    induction r with
    | zero => simp [hab]
    | succ r ih =>
      have hr' : r < q.1 := by omega
      have hent := ih hr'.le
      rw [enterCol_succ D (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a),
        enterCol_succ D (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b)]
      have hne : exitCol D a r ≠ exitCol D b r := fun h ↦ by
        have h1 := southPipe_exitCol (D := D)
          (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a)
        have h2 := southPipe_exitCol (D := D)
          (by omega : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b)
        rw [h] at h1
        exact hab.ne (h1.symm.trans h2)
      by_contra! hle
      have hlt : exitCol D b r < exitCol D a r := lt_of_le_of_ne hle hne.symm
      obtain ⟨hc', hsym'⟩ :=
        (cross_in_row_of_enterCol_lt hab.ne (by omega) (by omega) hent).2 hlt
      have heq := eq_crossingPos_of_isReduced hred hc' hsym'
      have : r = q.1 := congrArg Prod.fst heq
      omega
  have hq_ent := hstep_le q.1 le_rfl
  have hq_cols : q.2 = enterCol D a q.1 ∧ northPipe D q.1 q.2 = a ∧
      southPipe D q.1 q.2 = a ∧ westPipe D q.1 q.2 = b ∧ eastPipe D q.1 q.2 = b := by
    rcases lt_or_eq_of_le hqb with hlt_b | heq_b
    · obtain ⟨h1, h2, h3, h4, h5, _⟩ :=
        (cross_in_row_of_enterCol_lt hab.ne hqa hlt_b hq_ent).1 q.2 hq hsym
      exact ⟨h1, h2, h3, h4, h5⟩
    · have hfalse : ¬ (westPipe D q.1 q.2 = a ∧ southPipe D q.1 q.2 = b) := fun ⟨_, hs⟩ ↦ by
        have := (exists_southPipe_iff D q.1 b).mp ⟨q.2, hs⟩; omega
      have hwb_sa : westPipe D q.1 q.2 = b ∧ southPipe D q.1 q.2 = a :=
        (Sym2.eq_iff.mp hsym).elim (fun h ↦ absurd h hfalse) id
      have hna : northPipe D q.1 q.2 = a :=
        (northPipe_eq_southPipe_of_isCross hq).trans hwb_sa.2
      have hca : q.2 = enterCol D a q.1 := eq_enterCol_of_northPipe_eq hna
      have hea : eastPipe D q.1 q.2 = b := (eastPipe_eq_westPipe_of_isCross hq).trans hwb_sa.1
      exact ⟨hca, hna, hwb_sa.2, hwb_sa.1, hea⟩
  have hstep_gt : ∀ r, q.1 < r → r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b →
      enterCol D b r < enterCol D a r := by
    intro r hqr hrb
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hqr
    have hr_eq : r = (q.1 + 1) + d := by omega
    subst hr_eq
    induction d with
    | zero =>
      rw [add_zero, enterCol_succ D hqa, enterCol_succ D (lt_of_lt_of_le hqr hrb)]
      have hne : exitCol D b q.1 ≠ exitCol D a q.1 := fun h ↦ by
        have h1 := southPipe_exitCol (D := D) (lt_of_lt_of_le hqr hrb)
        have h2 := southPipe_exitCol (D := D) hqa
        rw [h] at h1
        exact hab.ne (h2.symm.trans h1)
      have hle : exitCol D b q.1 ≤ q.2 :=
        col_le_of_eastPipe_eq_of_southPipe_eq D hq_cols.2.2.2.2
          (southPipe_exitCol (lt_of_lt_of_le hqr hrb))
      have hqa_exit : q.2 = exitCol D a q.1 := eq_exitCol_of_southPipe_eq hq_cols.2.2.1
      omega
    | succ d ih =>
      have hrb1 : q.1 + 1 + d < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by omega
      have hra1 : q.1 + 1 + d < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a := by omega
      have hqr1 : q.1 < q.1 + 1 + d := by omega
      have hent := ih hqr1 hrb1.le (by omega)
      rw [show q.1 + 1 + (d + 1) = (q.1 + 1 + d) + 1 by ring, enterCol_succ D hrb1,
        enterCol_succ D hra1]
      have hne : exitCol D b (q.1 + 1 + d) ≠ exitCol D a (q.1 + 1 + d) := fun h ↦ by
        have h1 := southPipe_exitCol (D := D) hrb1
        have h2 := southPipe_exitCol (D := D) hra1
        rw [h] at h1
        exact hab.ne (h2.symm.trans h1)
      by_contra! hle
      have hlt : exitCol D a (q.1 + 1 + d) < exitCol D b (q.1 + 1 + d) :=
        lt_of_le_of_ne hle hne.symm
      obtain ⟨hcross', hsym'⟩ :=
        (cross_in_row_of_enterCol_lt hab.ne.symm hrb1 hra1 hent).2 hlt
      have hsym'' : s(westPipe D (q.1 + 1 + d, enterCol D b (q.1 + 1 + d)).1
          (q.1 + 1 + d, enterCol D b (q.1 + 1 + d)).2,
          southPipe D (q.1 + 1 + d, enterCol D b (q.1 + 1 + d)).1
          (q.1 + 1 + d, enterCol D b (q.1 + 1 + d)).2) = s(a, b) := by
        simpa [Sym2.eq_swap] using hsym'
      have heq := eq_crossingPos_of_isReduced hred hcross' hsym''
      have : q.1 + 1 + d = q.1 := congrArg Prod.fst heq
      omega
  exact ⟨hinv_b_lt_a, hqa, hqb, hq_cols.1, hq_cols.2.1, hq_cols.2.2.1, hq_cols.2.2.2.1,
    hq_cols.2.2.2.2, hstep_le, hstep_gt⟩

theorem enterCol_lt_of_bump {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (hbump : ¬ isCross D p) :
    p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) ∧
    p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2) ∧
    p.2 = enterCol D (westPipe D p.1 p.2) p.1 ∧
    p.2 = exitCol D (southPipe D p.1 p.2) p.1 ∧
    enterCol D (westPipe D p.1 p.2) p.1 < enterCol D (southPipe D p.1 p.2) p.1 := by
  have hn : northPipe D p.1 p.2 = westPipe D p.1 p.2 :=
    northPipe_eq_westPipe_of_not_isCross hbump
  have ha : p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) :=
    (exists_northPipe_iff D p.1 _).mp ⟨p.2, hn⟩
  have hb : p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2) :=
    (exists_southPipe_iff D p.1 _).mp ⟨p.2, rfl⟩
  have hca : p.2 = enterCol D (westPipe D p.1 p.2) p.1 := eq_enterCol_of_northPipe_eq hn
  have hcb : p.2 = exitCol D (southPipe D p.1 p.2) p.1 := eq_exitCol_of_southPipe_eq rfl
  have hne : enterCol D (westPipe D p.1 p.2) p.1 ≠ enterCol D (southPipe D p.1 p.2) p.1 := by
    intro h
    have h1 := northPipe_enterCol ha
    have h2 := northPipe_enterCol hb.le
    rw [← h, h1] at h2
    exact westPipe_ne_southPipe D p.1 p.2 h2
  have hle : p.2 ≤ enterCol D (southPipe D p.1 p.2) p.1 := calc
    p.2 = exitCol D (southPipe D p.1 p.2) p.1 := hcb
    _ ≤ enterCol D (southPipe D p.1 p.2) p.1 := exitCol_le_enterCol hb
  exact ⟨ha, hb, hca, hcb, lt_of_le_of_ne (hca ▸ hle) hne⟩

end RowTrajectoryAndOrder

section NorthwestRegion

/-- Position `p = (r, c)` lies (weakly) northwest of pipe `k` in `D`:
`r ≤ w⁻¹(k)` and `c ≤ enterCol D k r`. -/
def IsNorthwestOfPipe {n : ℕ} (D : PipeDream n) (k : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k ∧ p.2 ≤ enterCol D k p.1

@[simp, grind =]
theorem isNorthwestOfPipe_iff {n : ℕ} (D : PipeDream n) (k : ℕ) (p : ℕ × ℕ) :
    IsNorthwestOfPipe D k p ↔
      p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k ∧ p.2 ≤ enterCol D k p.1 :=
  Iff.rfl

theorem isNorthwestOfPipe_lt_inv_of_bump {n : ℕ} {D : PipeDream n} {k : ℕ} {p : ℕ × ℕ}
    (hbump : ¬ isCross D p) (hnw : IsNorthwestOfPipe D k p)
    (hne : westPipe D p.1 p.2 ≠ k) :
    p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k ∧
    p.2 < enterCol D k p.1 ∧
    p.2 ≤ exitCol D k p.1 := by
  have hna : northPipe D p.1 p.2 = westPipe D p.1 p.2 :=
    northPipe_eq_westPipe_of_not_isCross hbump
  have hne_col : p.2 ≠ enterCol D k p.1 := fun h ↦ by
    have h1 := northPipe_enterCol hnw.1
    rw [← h, hna] at h1
    exact hne h1
  have hlt_col : p.2 < enterCol D k p.1 := lt_of_le_of_ne hnw.2 hne_col
  have hlt_row : p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by
    rcases lt_or_eq_of_le hnw.1 with h | h
    · exact h
    · have he := eastPipe_eq_of_lt_enterCol_of_eq h hlt_col
      have hes : eastPipe D p.1 p.2 = southPipe D p.1 p.2 :=
        eastPipe_eq_southPipe_of_not_isCross hbump
      have hs := (exists_southPipe_iff D p.1 k).mp ⟨p.2, hes.symm.trans he⟩
      omega
  have hex_le : p.2 ≤ exitCol D k p.1 := by
    by_contra! hlt_ex
    have he := eastPipe_eq_of_between_exitCol_enterCol hlt_row hlt_ex.le hlt_col
    have hes := eastPipe_eq_southPipe_of_not_isCross hbump
    have := eq_exitCol_of_southPipe_eq (hes.symm.trans he)
    omega
  exact ⟨hlt_row, hlt_col, hex_le⟩

theorem not_isCross_enterCol_of_lt {n : ℕ} {D : PipeDream n} {m r : ℕ}
    (hr : r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) m)
    (hlt : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) m →
      exitCol D m r < enterCol D m r) :
    ¬ isCross D (r, enterCol D m r) ∧ westPipe D r (enterCol D m r) = m := by
  have hn : northPipe D r (enterCol D m r) = m := northPipe_enterCol hr
  have hnot : ¬ isCross D (r, enterCol D m r) := fun hc ↦ by
    have hs : southPipe D r (enterCol D m r) = m :=
      (northPipe_eq_southPipe_of_isCross hc).symm.trans hn
    have hlt_r := (exists_southPipe_iff D r m).mp ⟨enterCol D m r, hs⟩
    have hex := eq_exitCol_of_southPipe_eq hs
    exact (hlt hlt_r).ne hex.symm
  exact ⟨hnot, (northPipe_eq_westPipe_of_not_isCross hnot).symm.trans hn⟩

end NorthwestRegion

section SlideAndSwap

/-- A bump `(D, p)` is slidable if `row_p < w⁻¹(west_p)`. -/
def IsSlidable {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : Prop :=
  ¬ isCross D p ∧ p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2)

theorem isSlidable_def {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) :
    IsSlidable D p ↔
      ¬ isCross D p ∧ p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) :=
  Iff.rfl

/-- Target position `slide(D, p) = (D, q)` where `row_q = row_p` and `south_q = west_p`. -/
noncomputable def slidePos {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1, exitCol D (westPipe D p.1 p.2) p.1)

/-- Inverse of `slidePos`: sends a bump `q` to `(q.1, enterCol D (south_q) q.1)`. -/
noncomputable def unslidePos {n : ℕ} (D : PipeDream n) (q : ℕ × ℕ) : ℕ × ℕ :=
  (q.1, enterCol D (southPipe D q.1 q.2) q.1)

theorem slidePos_fst {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : (slidePos D p).1 = p.1 := by
  simp only [slidePos]

theorem unslidePos_fst {n : ℕ} (D : PipeDream n) (q : ℕ × ℕ) : (unslidePos D q).1 = q.1 := by
  simp only [unslidePos]

theorem slidePos_snd_lt {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (hs : IsSlidable D p) :
    (slidePos D p).2 < p.2 := by
  have h1 := southPipe_exitCol (D := D) hs.2
  exact col_le_of_westPipe_eq_of_southPipe_eq D rfl h1

theorem not_isCross_slidePos {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (hs : IsSlidable D p) :
    ¬ isCross D (slidePos D p) := fun hc ↦ by
  have h1 := southPipe_exitCol (D := D) hs.2
  have hc' : isCross D (p.1, (slidePos D p).2) := by rwa [← slidePos_fst D p]
  have hn := (northPipe_eq_southPipe_of_isCross hc').trans h1
  have h_ex : (slidePos D p).2 = enterCol D (westPipe D p.1 p.2) p.1 :=
    eq_enterCol_of_northPipe_eq hn
  have hca : p.2 = enterCol D (westPipe D p.1 p.2) p.1 :=
    eq_enterCol_of_northPipe_eq (northPipe_eq_westPipe_of_not_isCross hs.1)
  have hlt := slidePos_snd_lt hs
  omega

theorem southPipe_slidePos {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (hs : IsSlidable D p) :
    southPipe D (slidePos D p).1 (slidePos D p).2 = westPipe D p.1 p.2 :=
  southPipe_exitCol hs.2

theorem eastPipe_slidePos {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (hs : IsSlidable D p) :
    eastPipe D (slidePos D p).1 (slidePos D p).2 = westPipe D p.1 p.2 :=
  (eastPipe_eq_southPipe_of_not_isCross (not_isCross_slidePos hs)).trans (southPipe_slidePos hs)

theorem isSlidable_unslidePos {n : ℕ} {D : PipeDream n} {q : ℕ × ℕ} (hb : ¬ isCross D q) :
    IsSlidable D (unslidePos D q) := by
  have hlt_inv := (exists_southPipe_iff D q.1 (southPipe D q.1 q.2)).mp ⟨q.2, rfl⟩
  have hex_lt : exitCol D (southPipe D q.1 q.2) q.1 < enterCol D (southPipe D q.1 q.2) q.1 := by
    have heq := eq_exitCol_of_southPipe_eq (D := D) (k := southPipe D q.1 q.2) rfl
    have hle := exitCol_le_enterCol hlt_inv
    have hne : q.2 ≠ enterCol D (southPipe D q.1 q.2) q.1 := fun h ↦ by
      have hn := northPipe_enterCol hlt_inv.le
      rw [← h, northPipe_eq_westPipe_of_not_isCross hb] at hn
      exact westPipe_ne_southPipe D q.1 q.2 hn
    omega
  obtain ⟨hnot, hw⟩ := not_isCross_enterCol_of_lt hlt_inv.le (fun _ ↦ hex_lt)
  refine ⟨hnot, ?_⟩
  rw [unslidePos_fst, unslidePos, hw]
  exact hlt_inv

theorem unslidePos_snd {n : ℕ} (D : PipeDream n) (q : ℕ × ℕ) :
    (unslidePos D q).2 = enterCol D (southPipe D q.1 q.2) q.1 := by
  simp only [unslidePos]

theorem slidePos_unslidePos {n : ℕ} {D : PipeDream n} {q : ℕ × ℕ} (hb : ¬ isCross D q) :
    slidePos D (unslidePos D q) = q := by
  have hlt_inv := (exists_southPipe_iff D q.1 (southPipe D q.1 q.2)).mp ⟨q.2, rfl⟩
  have hsu := southPipe_slidePos (isSlidable_unslidePos hb)
  have heq : westPipe D (unslidePos D q).1 (unslidePos D q).2 = southPipe D q.1 q.2 := by
    have hb' : ¬ isCross D (q.1, enterCol D (southPipe D q.1 q.2) q.1) := by
      have h0 := (isSlidable_unslidePos hb).1
      rwa [show unslidePos D q = (q.1, enterCol D (southPipe D q.1 q.2) q.1) from
        Prod.ext (unslidePos_fst D q) (unslidePos_snd D q)] at h0
    rw [unslidePos_fst, unslidePos_snd, ← northPipe_eq_westPipe_of_not_isCross hb',
      northPipe_enterCol hlt_inv.le]
  rw [heq, slidePos_fst, unslidePos_fst] at hsu
  have hc1 := eq_exitCol_of_southPipe_eq hsu
  have hc2 :=
    eq_exitCol_of_southPipe_eq (D := D) (k := southPipe D q.1 q.2) (r := q.1) (c := q.2) rfl
  exact Prod.ext (by rw [slidePos_fst, unslidePos_fst]) (hc1.trans hc2.symm)

theorem unslidePos_slidePos {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (hs : IsSlidable D p) :
    unslidePos D (slidePos D p) = p := by
  have hnp := northPipe_eq_westPipe_of_not_isCross hs.1
  have hss := southPipe_slidePos hs
  rw [slidePos_fst] at hss
  rw [unslidePos, slidePos_fst, hss]
  exact Prod.ext rfl (eq_enterCol_of_northPipe_eq hnp).symm

/-- A bump `(D, p)` is swappable if pipes `west_p` and `south_p` cross in `D`. -/
def IsSwappable {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : Prop :=
  ¬ isCross D p ∧
    (min (westPipe D p.1 p.2) (southPipe D p.1 p.2),
     max (westPipe D p.1 p.2) (southPipe D p.1 p.2)) ∈ inversionFinset D.wirePerm⁻¹

theorem isSwappable_def {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) :
    IsSwappable D p ↔
      ¬ isCross D p ∧
        (min (westPipe D p.1 p.2) (southPipe D p.1 p.2),
         max (westPipe D p.1 p.2) (southPipe D p.1 p.2)) ∈ inversionFinset D.wirePerm⁻¹ :=
  Iff.rfl

theorem isSwappable_iff_order {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) (p : ℕ × ℕ) :
    IsSwappable D p ↔
      ¬ isCross D p ∧
        (southPipe D p.1 p.2 < westPipe D p.1 p.2 ∨
          ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2) <
            ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2)) := by
  constructor
  · rintro ⟨hbump, hinv⟩
    refine ⟨hbump, ?_⟩
    rcases lt_or_gt_of_ne (westPipe_ne_southPipe D p.1 p.2) with h | h
    · rw [min_eq_left h.le, max_eq_right h.le, mem_inversionFinset_iff] at hinv
      exact Or.inr hinv.2
    · exact Or.inl h
  · rintro ⟨hbump, hord⟩
    refine ⟨hbump, ?_⟩
    rcases hord with hba | hinv_ba
    · rw [min_eq_right hba.le, max_eq_left hba.le]
      by_contra hnot
      have ⟨_, hent⟩ := enterCol_lt_of_not_inv_of_isReduced hred hba hnot
      have h1 := hent p.1 (enterCol_lt_of_bump hbump).2.1.le
      have h2 := (enterCol_lt_of_bump hbump).2.2.2.2
      omega
    · rcases lt_or_gt_of_ne (westPipe_ne_southPipe D p.1 p.2) with hab | hba
      · rw [min_eq_left hab.le, max_eq_right hab.le, mem_inversionFinset_iff]
        exact ⟨hab, hinv_ba⟩
      · rw [min_eq_right hba.le, max_eq_left hba.le]
        by_contra hnot
        have ⟨_, hent⟩ := enterCol_lt_of_not_inv_of_isReduced hred hba hnot
        have h1 := hent p.1 (enterCol_lt_of_bump hbump).2.1.le
        have h2 := (enterCol_lt_of_bump hbump).2.2.2.2
        omega

theorem isSwappable_lt_upper {n : ℕ} {D : PipeDream n} {p : ℕ × ℕ} (hsw : IsSwappable D p) :
    p.1 + p.2 + 1 < n := by
  have hb_lt : southPipe D p.1 p.2 < n := by
    by_contra hbn
    have hbn' : n ≤ southPipe D p.1 p.2 := not_lt.mp hbn
    obtain ⟨_, hinv⟩ := mem_inversionFinset_iff.mp hsw.2
    dsimp only at hinv
    rcases le_total (westPipe D p.1 p.2) (southPipe D p.1 p.2) with hab | hba
    · rw [min_eq_left hab, max_eq_right hab,
        (inv_mem D.wirePerm_mem_symmSubgroup) _ hbn'] at hinv
      by_cases han : westPipe D p.1 p.2 < n
      · have := apply_lt_of_mem_symmSubgroup (inv_mem D.wirePerm_mem_symmSubgroup) han
        omega
      · rw [(inv_mem D.wirePerm_mem_symmSubgroup) _ (not_lt.mp han)] at hinv; omega
    · rw [min_eq_right hba, max_eq_left hba] at hinv
      have ha_n : n ≤ westPipe D p.1 p.2 := hbn'.trans hba
      rw [(inv_mem D.wirePerm_mem_symmSubgroup) _ ha_n,
        (inv_mem D.wirePerm_mem_symmSubgroup) _ hbn'] at hinv
      omega
  exact (southPipe_lt_iff D p.1 p.2).mp hb_lt

/-- Position where pipes `west_p` and `south_p` cross in `D`. -/
noncomputable def swapTarget {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : ℕ × ℕ :=
  crossingPos D (westPipe D p.1 p.2) (southPipe D p.1 p.2)

theorem swapTarget_def {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) :
    swapTarget D p = crossingPos D (westPipe D p.1 p.2) (southPipe D p.1 p.2) := by
  rw [swapTarget]

/-- Toggles crossing status of a single box `p` (`p.1 + p.2 + 1 < n`) in `D`. -/
noncomputable def toggleCross {n : ℕ} (D : PipeDream n) (p : Fin n × Fin n)
    (hp : p.1.val + p.2.val + 1 < n) : PipeDream n where
  crossings :=
    @ite _ (p ∈ D.crossings) (Classical.propDecidable _)
      (D.crossings.erase p) (insert p D.crossings)
  mem_upper q hq := by
    by_cases hmem : p ∈ D.crossings
    · rw [ite_eq_left hmem] at hq
      exact D.mem_upper q (Finset.mem_of_mem_erase hq)
    · rw [ite_eq_right hmem] at hq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact hp
      · exact D.mem_upper q hq'

/-- Inserts a crossing at `p` (when `¬ isCross D p` and `p.1 + p.2 + 1 < n`); otherwise returns `D`.
-/
noncomputable def insertCross {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n :=
  @dite _ (¬ isCross D p ∧ p.1 + p.2 + 1 < n) (Classical.propDecidable _)
    (fun h ↦ toggleCross D (⟨p.1, by omega⟩, ⟨p.2, by omega⟩) h.2)
    (fun _ ↦ D)

/-- Swaps the bump at `p` and crossing at `q = swapTarget D p`; returns `D` if preconditions fail.
-/
noncomputable def swapPD {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n :=
  let q := swapTarget D p
  @dite _ (¬ isCross D p ∧ p.1 + p.2 + 1 < n ∧ isCross D q ∧ (p.1, p.2) ≠ q)
    (Classical.propDecidable _)
    (fun h ↦ {
      crossings := insert (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
        (D.crossings.erase
          (⟨q.1, by rcases (isCross_iff D q).mp h.2.2.1 with ⟨hr, _⟩; exact hr⟩,
           ⟨q.2, by rcases (isCross_iff D q).mp h.2.2.1 with ⟨_, hc, _⟩; exact hc⟩))
      mem_upper := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h.2.1
        · exact D.mem_upper x (Finset.mem_of_mem_erase hx')
    })
    (fun _ ↦ D)

theorem crossings_toggleCross {n : ℕ} (D : PipeDream n) (p : Fin n × Fin n)
    (hp : p.1.val + p.2.val + 1 < n) :
    (toggleCross D p hp).crossings =
      @ite _ (p ∈ D.crossings) (Classical.propDecidable _)
        (D.crossings.erase p) (insert p D.crossings) := by
  simp only [toggleCross]

theorem insertCross_eq_toggleCross {n : ℕ} (D : PipeDream n) {p : ℕ × ℕ}
    (hb : ¬ isCross D p) (hp : p.1 + p.2 + 1 < n) :
    insertCross D p = toggleCross D (⟨p.1, by omega⟩, ⟨p.2, by omega⟩) hp := by
  rw [insertCross, dite_eq_left ⟨hb, hp⟩]

theorem swapPD_eq_toggle_q_p {n : ℕ} (D : PipeDream n) {p : ℕ × ℕ}
    (hb : ¬ isCross D p) (hp : p.1 + p.2 + 1 < n)
    (hq : isCross D (swapTarget D p)) (hne : (p.1, p.2) ≠ swapTarget D p) :
    let q := swapTarget D p
    have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hq with ⟨hr, _⟩; exact hr
    have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hq with ⟨_, hc, _⟩; exact hc
    have hqu : q.1 + q.2 + 1 < n := isCross_lt_upper hq
    let p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
    let q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
    swapPD D p = toggleCross (toggleCross D q₀ hqu) p₀ hp := by
  intro q hq1 hq2 hqu p₀ q₀
  have hpre : ¬ isCross D p ∧ p.1 + p.2 + 1 < n ∧ isCross D q ∧ (p.1, p.2) ≠ q :=
    ⟨hb, hp, hq, hne⟩
  have hq_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D q).mp hq with ⟨_, _, hm⟩; exact hm
  have hp_not_q : p₀ ∉ (toggleCross D q₀ hqu).crossings := by
    rw [crossings_toggleCross, ite_eq_left hq_in]
    intro hmem
    exact hb ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, Finset.mem_of_mem_erase hmem⟩)
  ext x
  rw [swapPD, dite_eq_left hpre, crossings_toggleCross, ite_eq_right hp_not_q,
    crossings_toggleCross, ite_eq_left hq_in]

theorem swapPD_eq_toggle_p_q {n : ℕ} (D : PipeDream n) {p : ℕ × ℕ}
    (hb : ¬ isCross D p) (hp : p.1 + p.2 + 1 < n)
    (hq : isCross D (swapTarget D p)) (hne : (p.1, p.2) ≠ swapTarget D p) :
    let q := swapTarget D p
    have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hq with ⟨hr, _⟩; exact hr
    have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hq with ⟨_, hc, _⟩; exact hc
    have hqu : q.1 + q.2 + 1 < n := isCross_lt_upper hq
    let p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
    let q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
    swapPD D p = toggleCross (toggleCross D p₀ hp) q₀ hqu := by
  intro q hq1 hq2 hqu p₀ q₀
  have hpre : ¬ isCross D p ∧ p.1 + p.2 + 1 < n ∧ isCross D q ∧ (p.1, p.2) ≠ q :=
    ⟨hb, hp, hq, hne⟩
  have hp_not : p₀ ∉ D.crossings := fun h ↦ hb ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hq_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D q).mp hq with ⟨_, _, hm⟩; exact hm
  have hq_in_p : q₀ ∈ (toggleCross D p₀ hp).crossings := by
    rw [crossings_toggleCross, ite_eq_right hp_not]
    exact Finset.mem_insert_of_mem hq_in
  have hp_ne_q : p₀ ≠ q₀ := fun h ↦ hne (Prod.ext (congrArg Fin.val (congrArg Prod.fst h))
    (congrArg Fin.val (congrArg Prod.snd h)))
  ext x
  rw [swapPD, dite_eq_left hpre, crossings_toggleCross, ite_eq_left hq_in_p,
    crossings_toggleCross, ite_eq_right hp_not]
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hxq, hxd⟩)
    · exact ⟨hp_ne_q, Or.inl rfl⟩
    · exact ⟨hxq, Or.inr hxd⟩
  · rintro ⟨hxq, rfl | hxd⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hxq, hxd⟩

end SlideAndSwap

end Papers.arxiv_2508_11879

