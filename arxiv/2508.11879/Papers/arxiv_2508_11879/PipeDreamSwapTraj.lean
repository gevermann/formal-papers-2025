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

public import Papers.arxiv_2508_11879.PipeDreamSwapInv

/-!
# Pipe Transport, Contraction, and Involution for `swapPD`

Proves the trajectory-level invariance and involution properties of `swapPD` (`def:slide & swap`
of Dennin, `arXiv:2508.11879`): exact `northPipe`/`southPipe` transport, invariance of
`enterCol`/`exitCol`/`IsNorthwestOfPipe` for all unswapped pipes `k ∉ {west_p, south_p}`,
monotone contraction of `enterCol` on the swapped pipe (`enterCol_swapPD_b_le`, strict at the
swapped row), and the involution identity `swapPD (swapPD D p) (swapTarget D p) = D`.

## Main declarations

- `northPipe_swapPD`, `southPipe_swapPD`, `northPipe_swapPD_of_ne`, `southPipe_swapPD_of_ne`,
  `eastPipe_swapPD_of_ne`, `westPipe_swapPD_of_ne`, `enterCol_swapPD_of_ne`,
  `exitCol_swapPD_of_ne`, `isNorthwestOfPipe_swapPD_iff_of_ne`.
- `enterCol_swapPD_b_le`, `enterCol_swapPD_b_lt_of_lt`, `enterCol_swapPD_b_lt_of_gt`.
- `isSwappable_swapPD`, `swapTarget_swapPD`, `swapPD_swapPD`.

## Source correspondence

Corresponds to `2_background.tex` (§2.2, `def:slide & swap`) and
`4_delta_bijection.tex` (§4.2–§4.3, `prop:phi props` and `lem:Phi_A/B inverse`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

section PipeTransport

theorem northPipe_swapPD {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) (r c : ℕ) :
    let Q := swapPD D p
    let q := swapTarget D p
    let a := westPipe D p.1 p.2
    let b := southPipe D p.1 p.2
    northPipe Q r c =
      if (r ≤ p.1 ∧ p.2 ≤ c) ↔ (r ≤ q.1 ∧ q.2 ≤ c) then northPipe D r c
      else Equiv.swap a b (northPipe D r c) := by
  intro Q q a b
  have hsp := swapPD_spec hred hsw
  have hp_upper := hsp.1
  have hperm := hsp.2.2.2.1
  have ha_n : a < n := (westPipe_lt_iff D p.1 p.2).mpr (by omega)
  have hb_n : b < n := (southPipe_lt_iff D p.1 p.2).mpr hp_upper
  by_cases hrc : r + c < n
  · have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hsp.2.1 with ⟨hr, _⟩; exact hr
    have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hsp.2.1 with ⟨_, hc, _⟩; exact hc
    set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
    set q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
    have hwire := (swapPD_wireExit hred hsw ⟨r, by omega⟩ ⟨c, by omega⟩).1 (by dsimp; omega)
    rw [northPipe_eq_wirePerm_topWire Q hrc, hperm, hwire, northPipe_eq_wirePerm_topWire D hrc]
    have heqv_iff : (upperRight p₀ ⟨r, by omega⟩ ⟨c, by omega⟩ ↔
        upperRight q₀ ⟨r, by omega⟩ ⟨c, by omega⟩) ↔
        ((r ≤ p.1 ∧ p.2 ≤ c) ↔ (r ≤ q.1 ∧ q.2 ≤ c)) := by
      simp [upperRight_iff, p₀, q₀]
    have hwa : (D.wirePerm : Equiv.Perm ℕ) (D.leftWire p₀.1 p₀.2).val = a :=
      (westPipe_eq_wirePerm_leftWire D (by omega)).symm
    have hsb : (D.wirePerm : Equiv.Perm ℕ) (D.botWire p₀.1 p₀.2).val = b :=
      (southPipe_eq_wirePerm_botWire D hp_upper).symm
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (heqv_iff.mp h1) h2
    · exact absurd (heqv_iff.mpr h2) h1
    · set a' := D.leftWire p₀.1 p₀.2
      set b' := D.botWire p₀.1 p₀.2
      set t := D.topWire ⟨r, by omega⟩ ⟨c, by omega⟩
      rcases eq_or_ne t a' with hta | hta
      · rw [hta, Equiv.swap_apply_left, hsb, hwa, Equiv.swap_apply_left]
      · rcases eq_or_ne t b' with htb | htb
        · rw [htb, Equiv.swap_apply_right, hwa, hsb, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hta htb]
          have h1 : (D.wirePerm : Equiv.Perm ℕ) t.val ≠ a := fun h ↦
            hta (Fin.ext ((D.wirePerm : Equiv.Perm ℕ).injective (h.trans hwa.symm)))
          have h2 : (D.wirePerm : Equiv.Perm ℕ) t.val ≠ b := fun h ↦
            htb (Fin.ext ((D.wirePerm : Equiv.Perm ℕ).injective (h.trans hsb.symm)))
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · have hge : n ≤ r + c := not_lt.mp hrc
    rw [northPipe_of_ge Q hge, northPipe_of_ge D hge]
    split_ifs
    · rfl
    · exact (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)).symm

theorem southPipe_swapPD {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) (r c : ℕ) :
    let Q := swapPD D p
    let q := swapTarget D p
    let a := westPipe D p.1 p.2
    let b := southPipe D p.1 p.2
    southPipe Q r c =
      if (r + 1 ≤ p.1 ∧ p.2 ≤ c) ↔ (r + 1 ≤ q.1 ∧ q.2 ≤ c) then southPipe D r c
      else Equiv.swap a b (southPipe D r c) := by
  intro Q q a b
  dsimp only [Q, q, a, b]
  rw [southPipe_eq_northPipe_succ (swapPD D p) r c, southPipe_eq_northPipe_succ D r c]
  exact northPipe_swapPD hred hsw (r + 1) c

theorem northPipe_swapPD_of_ne {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) {k : ℕ} (hka : k ≠ westPipe D p.1 p.2)
    (hkb : k ≠ southPipe D p.1 p.2) (r c : ℕ) :
    northPipe (swapPD D p) r c = k ↔ northPipe D r c = k := by
  rw [northPipe_swapPD hred hsw r c]
  split_ifs with h
  · rfl
  · constructor
    · intro heq
      have := congrArg (Equiv.swap (westPipe D p.1 p.2) (southPipe D p.1 p.2)) heq
      simpa [Equiv.swap_apply_of_ne_of_ne hka hkb] using this
    · intro heq
      rw [heq, Equiv.swap_apply_of_ne_of_ne hka hkb]

theorem southPipe_swapPD_of_ne {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) {k : ℕ} (hka : k ≠ westPipe D p.1 p.2)
    (hkb : k ≠ southPipe D p.1 p.2) (r c : ℕ) :
    southPipe (swapPD D p) r c = k ↔ southPipe D r c = k := by
  simp only [southPipe_eq_northPipe_succ]
  exact northPipe_swapPD_of_ne hred hsw hka hkb (r + 1) c

theorem eastPipe_swapPD_of_ne {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) {k : ℕ} (hka : k ≠ westPipe D p.1 p.2)
    (hkb : k ≠ southPipe D p.1 p.2) (r c : ℕ) :
    eastPipe (swapPD D p) r c = k ↔ eastPipe D r c = k := by
  set Q := swapPD D p
  have hsp := swapPD_spec hred hsw
  have hperm := hsp.2.2.2.1
  by_cases hrc1 : r + c + 1 < n
  · set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
    have hwire := (swapPD_wireExit hred hsw ⟨r, by omega⟩ ⟨c, by omega⟩).2 (by dsimp; omega)
    rw [eastPipe_eq_wirePerm_rightWire Q hrc1, hperm, hwire, eastPipe_eq_wirePerm_rightWire D hrc1]
    have hwa : (D.wirePerm : Equiv.Perm ℕ) (D.leftWire p₀.1 p₀.2).val = westPipe D p.1 p.2 :=
      (westPipe_eq_wirePerm_leftWire D (by omega)).symm
    have hsb : (D.wirePerm : Equiv.Perm ℕ) (D.botWire p₀.1 p₀.2).val = southPipe D p.1 p.2 :=
      (southPipe_eq_wirePerm_botWire D hsp.1).symm
    split_ifs
    · rfl
    · set a' := D.leftWire p₀.1 p₀.2
      set b' := D.botWire p₀.1 p₀.2
      set rw := D.rightWire ⟨r, by omega⟩ ⟨c, by omega⟩
      have hsub : (D.wirePerm : Equiv.Perm ℕ) (Equiv.swap a' b' rw).val =
          Equiv.swap (westPipe D p.1 p.2) (southPipe D p.1 p.2)
            ((D.wirePerm : Equiv.Perm ℕ) rw.val) := by
        rcases eq_or_ne rw a' with h | h
        · rw [h, Equiv.swap_apply_left, hsb, hwa, Equiv.swap_apply_left]
        · rcases eq_or_ne rw b' with h' | h'
          · rw [h', Equiv.swap_apply_right, hwa, hsb, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h h']
            have h1 : (D.wirePerm : Equiv.Perm ℕ) rw.val ≠ westPipe D p.1 p.2 := fun he ↦
              h (Fin.ext ((D.wirePerm : Equiv.Perm ℕ).injective (he.trans hwa.symm)))
            have h2 : (D.wirePerm : Equiv.Perm ℕ) rw.val ≠ southPipe D p.1 p.2 := fun he ↦
              h' (Fin.ext ((D.wirePerm : Equiv.Perm ℕ).injective (he.trans hsb.symm)))
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsub]
      constructor
      · intro heq
        have := congrArg (Equiv.swap (westPipe D p.1 p.2) (southPipe D p.1 p.2)) heq
        simpa [Equiv.swap_apply_of_ne_of_ne hka hkb] using this
      · intro heq; rw [heq, Equiv.swap_apply_of_ne_of_ne hka hkb]
  · have hq_not : ¬ isCross Q (r, c) := fun hc ↦ hrc1 (isCross_lt_upper hc)
    have hd_not : ¬ isCross D (r, c) := fun hc ↦ hrc1 (isCross_lt_upper hc)
    rw [eastPipe_eq_southPipe_of_not_isCross hq_not, eastPipe_eq_southPipe_of_not_isCross hd_not]
    exact southPipe_swapPD_of_ne hred hsw hka hkb r c

theorem westPipe_swapPD_of_ne {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) {k : ℕ} (hka : k ≠ westPipe D p.1 p.2)
    (hkb : k ≠ southPipe D p.1 p.2) (r c : ℕ) :
    westPipe (swapPD D p) r c = k ↔ westPipe D r c = k := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [westPipe_zero, westPipe_zero, (swapPD_spec hred hsw).2.2.2.1]
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [westPipe_succ, westPipe_succ]
    exact eastPipe_swapPD_of_ne hred hsw hka hkb r c'

theorem enterCol_swapPD_of_ne {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) {k : ℕ} (hka : k ≠ westPipe D p.1 p.2)
    (hkb : k ≠ southPipe D p.1 p.2) (r : ℕ)
    (hr : r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :
    enterCol (swapPD D p) k r = enterCol D k r := by
  have hrq : r ≤ (((swapPD D p).wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by
    rwa [(swapPD_spec hred hsw).2.2.2.1]
  have h1 := northPipe_enterCol hrq
  rw [northPipe_swapPD_of_ne hred hsw hka hkb] at h1
  exact eq_enterCol_of_northPipe_eq h1

theorem exitCol_swapPD_of_ne {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) {k : ℕ} (hka : k ≠ westPipe D p.1 p.2)
    (hkb : k ≠ southPipe D p.1 p.2) (r : ℕ)
    (hr : r < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k) :
    exitCol (swapPD D p) k r = exitCol D k r := by
  have hrq : r < (((swapPD D p).wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) k := by
    rwa [(swapPD_spec hred hsw).2.2.2.1]
  have h1 := southPipe_exitCol hrq
  rw [southPipe_swapPD_of_ne hred hsw hka hkb] at h1
  exact eq_exitCol_of_southPipe_eq h1

theorem isNorthwestOfPipe_swapPD_iff_of_ne {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {p : ℕ × ℕ} (hsw : IsSwappable D p) {k : ℕ} (hka : k ≠ westPipe D p.1 p.2)
    (hkb : k ≠ southPipe D p.1 p.2) (x : ℕ × ℕ) :
    IsNorthwestOfPipe (swapPD D p) k x ↔ IsNorthwestOfPipe D k x := by
  have hperm := (swapPD_spec hred hsw).2.2.2.1
  rw [isNorthwestOfPipe_iff, isNorthwestOfPipe_iff, hperm]
  constructor
  · rintro ⟨hr, hc⟩
    rw [enterCol_swapPD_of_ne hred hsw hka hkb x.1 hr] at hc
    exact ⟨hr, hc⟩
  · rintro ⟨hr, hc⟩
    rw [← enterCol_swapPD_of_ne hred hsw hka hkb x.1 hr] at hc
    exact ⟨hr, hc⟩

end PipeTransport

section EnterColContraction

theorem enterCol_swapPD_b_le {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) {r : ℕ}
    (hr : r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2)) :
    enterCol (swapPD D p) (southPipe D p.1 p.2) r ≤ enterCol D (southPipe D p.1 p.2) r := by
  set Q := swapPD D p
  set q := swapTarget D p
  set a := westPipe D p.1 p.2
  set b := southPipe D p.1 p.2
  have hsp := swapPD_spec hred hsw
  have hperm := hsp.2.2.2.1
  have hne : a ≠ b := westPipe_ne_southPipe D p.1 p.2
  have hsw' := (isSwappable_def D p).mp hsw
  have hq_def : q = crossingPos D a b := swapTarget_def D p
  set c₀ := enterCol Q b r
  have hrq : r ≤ ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by rwa [hperm]
  have hnq : northPipe Q r c₀ = b := northPipe_enterCol hrq
  rw [northPipe_swapPD hred hsw r c₀] at hnq
  split_ifs at hnq with heqv
  · rw [eq_enterCol_of_northPipe_eq hnq]
  · have hnd : northPipe D r c₀ = a := by
      have h1 := congrArg (Equiv.swap a b) hnq
      dsimp only [a, b] at h1
      simpa using h1
    have hc₀_a : c₀ = enterCol D a r := eq_enterCol_of_northPipe_eq hnd
    have hra : r ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a :=
      (exists_northPipe_iff D r a).mp ⟨c₀, hnd⟩
    rcases hsp.2.2.2.2.2.2.2 with ⟨hab, hpqr, hqpc⟩ | ⟨hba, hqpr, hpqc⟩
    · have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
      have hspec := crossingPos_spec_of_lt hred hab hinv
      rw [← hq_def] at hspec
      dsimp only at hspec
      have hr_le_q : r ≤ q.1 := by
        by_contra! hgt
        apply heqv
        have h1 : ¬ (r ≤ p.1 ∧ p.2 ≤ c₀) :=
          fun h ↦ absurd h.1 (not_le.mpr (lt_trans hpqr hgt))
        have h2 : ¬ (r ≤ q.1 ∧ q.2 ≤ c₀) := fun h ↦ absurd h.1 (not_le.mpr hgt)
        exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      exact hc₀_a ▸ (hspec.2.2.2.2.2.2.2.2.1 r hr_le_q).le
    · have hinv : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := hsw'.2; rwa [min_eq_right hba.le, max_eq_left hba.le] at this
      have hspec := crossingPos_spec_of_lt hred hba hinv
      have hq_ba : q = crossingPos D b a := hq_def.trans (crossingPos_symm D a b)
      dsimp only [a, b] at hq_ba
      rw [← hq_ba] at hspec
      dsimp only at hspec
      have hr_le_p : r ≤ p.1 := by
        by_contra! hgt
        apply heqv
        have h1 : ¬ (r ≤ p.1 ∧ p.2 ≤ c₀) := fun h ↦ absurd h.1 (not_le.mpr hgt)
        have h2 : ¬ (r ≤ q.1 ∧ q.2 ≤ c₀) := fun h ↦
          absurd h.1 (not_le.mpr (lt_trans hqpr hgt))
        exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
      have hq_lt_r : q.1 < r := by
        by_contra! hrq_le
        have hlt_ent := hspec.2.2.2.2.2.2.2.2.1 r hrq_le
        have hant := enterCol_antitone (D := D) (k := b) hrq_le hspec.2.1.le
        dsimp only [b] at hant
        rw [← hspec.2.2.2.1] at hant
        have hq2_lt : q.2 < c₀ := lt_of_le_of_lt hant (hc₀_a ▸ hlt_ent)
        have hp2_lt : p.2 ≤ c₀ := hpqc.le.trans hq2_lt.le
        apply heqv
        exact ⟨fun _ ↦ ⟨hrq_le, hq2_lt.le⟩, fun _ ↦ ⟨hr_le_p, hp2_lt⟩⟩
      exact hc₀_a ▸ (hspec.2.2.2.2.2.2.2.2.2 r hq_lt_r hra).le

theorem enterCol_swapPD_b_lt_of_lt {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) (hab : westPipe D p.1 p.2 < southPipe D p.1 p.2) :
    let q := swapTarget D p
    let b := southPipe D p.1 p.2
    p.1 + 1 ≤ q.1 ∧
    p.1 + 1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
    enterCol D b (p.1 + 1) = p.2 ∧
    enterCol (swapPD D p) b (p.1 + 1) < enterCol D b (p.1 + 1) := by
  intro q b
  have hsp := swapPD_spec hred hsw
  have hpqr : p.1 < q.1 := by
    rcases hsp.2.2.2.2.2.2.2 with ⟨_, hpqr, _⟩ | ⟨hba, _⟩
    · exact hpqr
    · omega
  have hsw' := (isSwappable_def D p).mp hsw
  have hbp := enterCol_lt_of_bump hsw'.1
  have hb_inv : p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := hbp.2.1
  have hent_d : enterCol D b (p.1 + 1) = p.2 := by
    rw [enterCol_succ D hb_inv, ← hbp.2.2.2.1]
  have hinv : (westPipe D p.1 p.2, b) ∈ inversionFinset D.wirePerm⁻¹ := by
    have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
  have hspec := crossingPos_spec_of_lt hred hab hinv
  rw [← swapTarget_def D p] at hspec
  dsimp only at hspec
  have hp1_a : p.1 + 1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) := by
    have := hspec.2.1
    dsimp only [q] at hpqr
    omega
  set c' := enterCol D (westPipe D p.1 p.2) (p.1 + 1)
  have hc'_ge : q.2 ≤ c' := by
    have hant := enterCol_antitone D (r₁ := p.1 + 1) (r₂ := q.1) hpqr hspec.2.1.le
    rwa [← hspec.2.2.2.1] at hant
  have hnq : northPipe (swapPD D p) (p.1 + 1) c' = b := by
    rw [northPipe_swapPD hred hsw (p.1 + 1) c']
    have h1 : ¬ (p.1 + 1 ≤ p.1 ∧ p.2 ≤ c') := fun h ↦ by omega
    have h2 : p.1 + 1 ≤ q.1 ∧ q.2 ≤ c' := ⟨hpqr, hc'_ge⟩
    rw [ite_eq_right (fun h ↦ absurd (h.mpr h2) h1), northPipe_enterCol hp1_a]
    exact Equiv.swap_apply_left (westPipe D p.1 p.2) b
  have hce : enterCol (swapPD D p) b (p.1 + 1) = c' :=
    (eq_enterCol_of_northPipe_eq hnq).symm
  have hlt_col : c' < enterCol D b (p.1 + 1) :=
    hspec.2.2.2.2.2.2.2.2.1 (p.1 + 1) hpqr
  exact ⟨hpqr, hb_inv, hent_d, hce ▸ hlt_col⟩

theorem enterCol_swapPD_b_lt_of_gt {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) (hba : southPipe D p.1 p.2 < westPipe D p.1 p.2) :
    let b := southPipe D p.1 p.2
    p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
    enterCol (swapPD D p) b p.1 < enterCol D b p.1 := by
  intro b
  have hsp := swapPD_spec hred hsw
  have hord := hsp.2.2.2.2.2.2.2
  have hqpr : (swapTarget D p).1 < p.1 := by
    rcases hord with ⟨_, _⟩ | ⟨_, hqpr, _⟩
    · omega
    · exact hqpr
  have hsw' := (isSwappable_def D p).mp hsw
  have hbp := enterCol_lt_of_bump hsw'.1
  have hb_inv : p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := hbp.2.1
  have hnq : northPipe (swapPD D p) p.1 p.2 = b := by
    rw [northPipe_swapPD hred hsw p.1 p.2]
    have h1 : p.1 ≤ p.1 ∧ p.2 ≤ p.2 := ⟨le_rfl, le_rfl⟩
    have h2 : ¬ (p.1 ≤ (swapTarget D p).1 ∧ (swapTarget D p).2 ≤ p.2) := fun h ↦ by omega
    rw [ite_eq_right (fun h ↦ h2 (h.mp h1)), northPipe_eq_westPipe_of_not_isCross hsw'.1]
    exact Equiv.swap_apply_left (westPipe D p.1 p.2) b
  have hce : enterCol (swapPD D p) b p.1 = p.2 :=
    (eq_enterCol_of_northPipe_eq hnq).symm
  have hlt_col : p.2 < enterCol D b p.1 := by
    have hbp1 : p.2 = enterCol D (westPipe D p.1 p.2) p.1 := hbp.2.2.1
    have hbp2 : enterCol D (westPipe D p.1 p.2) p.1 < enterCol D b p.1 := hbp.2.2.2.2
    omega
  exact ⟨hb_inv.le, hce ▸ hlt_col⟩

end EnterColContraction

section Involution

theorem isSwappable_swapPD {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) :
    IsSwappable (swapPD D p) (swapTarget D p) := by
  have hsp := swapPD_spec hred hsw
  have hsw' := (isSwappable_def D p).mp hsw
  rw [isSwappable_def]
  refine ⟨not_isCross_swapTarget_swapPD hred hsw, ?_⟩
  rw [hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.1, min_comm, max_comm]
  exact hsw'.2

theorem swapTarget_swapPD {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) :
    swapTarget (swapPD D p) (swapTarget D p) = (p.1, p.2) := by
  set Q := swapPD D p
  set q := swapTarget D p
  set a := westPipe D p.1 p.2
  set b := southPipe D p.1 p.2
  have hsp := swapPD_spec hred hsw
  have hp_upper := hsp.1
  have hperm := hsp.2.2.2.1
  have hred_q := hsp.2.2.2.2.1
  have hqw := hsp.2.2.2.2.2.1
  have hqs := hsp.2.2.2.2.2.2.1
  have hcross_p : isCross Q p := isCross_swapPD_self hred hsw
  have hsw' := (isSwappable_def D p).mp hsw
  have hp₀ : p.1 < n ∧ p.2 < n := ⟨by omega, by omega⟩
  set p₀ : Fin n × Fin n := (⟨p.1, hp₀.1⟩, ⟨p.2, hp₀.2⟩)
  set a' := D.leftWire p₀.1 p₀.2
  set b' := D.botWire p₀.1 p₀.2
  have hwa : (D.wirePerm : Equiv.Perm ℕ) a'.val = a :=
    (westPipe_eq_wirePerm_leftWire D (by omega)).symm
  have hsb : (D.wirePerm : Equiv.Perm ℕ) b'.val = b :=
    (southPipe_eq_wirePerm_botWire D hp_upper).symm
  have hp₀_not : p₀ ∉ D.crossings := fun h ↦
    hsw'.1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hq_cross := hsp.2.1
  have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨hr, _⟩; exact hr
  have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨_, hc, _⟩; exact hc
  set q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
  have hwire := swapPD_wireExit hred hsw
  have hp_left_bot : (Q.leftWire p₀.1 p₀.2 = b' ∧ Q.botWire p₀.1 p₀.2 = a') ∨
      (Q.leftWire p₀.1 p₀.2 = a' ∧ Q.botWire p₀.1 p₀.2 = b') := by
    rcases hsp.2.2.2.2.2.2.2 with ⟨hab, hpqr, hqpc⟩ | ⟨hba, hqpr, hpqc⟩
    · have hpqr' : p.1 < q.1 := hpqr
      have hqpc' : q.2 < p.2 := hqpc
      refine Or.inl ⟨?_, ?_⟩
      · have hcpos : 0 < p₀.2.val := by dsimp [p₀]; omega
        have hce : p₀.2 = ⟨(p₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hce, Q.leftWire_succ p₀.1 (by omega),
          (hwire p₀.1 ⟨p₀.2.val - 1, by omega⟩).2 (by dsimp [p₀]; omega)]
        have hnot_p : ¬ upperRight p₀ p₀.1 ⟨p₀.2.val - 1, by omega⟩ := fun h ↦ by
          have := ((upperRight_iff _ _ _).mp h).2; dsimp [p₀] at this hcpos; omega
        have hur_q : upperRight q₀ p₀.1 ⟨p₀.2.val - 1, by omega⟩ :=
          (upperRight_iff _ _ _).mpr ⟨hpqr'.le, by dsimp [p₀, q₀]; omega⟩
        rw [ite_eq_right (fun h ↦ hnot_p (h.mpr hur_q)), ← D.leftWire_succ p₀.1 (by omega),
          ← hce, Equiv.swap_apply_left]
      · have hp1_lt : p₀.1.val + 1 < n := by dsimp [p₀]; omega
        rw [Q.botWire_of_lt hp_upper,
          (hwire ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2).1 (by dsimp [p₀]; omega)]
        have hnot_p : ¬ upperRight p₀ ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2 := fun h ↦ by
          have := ((upperRight_iff _ _ _).mp h).1; dsimp [p₀] at this; omega
        have hur_q : upperRight q₀ ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2 :=
          (upperRight_iff _ _ _).mpr ⟨by dsimp [p₀, q₀]; omega, hqpc'.le⟩
        rw [ite_eq_right (fun h ↦ hnot_p (h.mpr hur_q)), ← D.botWire_of_lt hp_upper,
          Equiv.swap_apply_right]
    · have hqpr' : q.1 < p.1 := hqpr
      have hpqc' : p.2 < q.2 := hpqc
      refine Or.inr ⟨?_, ?_⟩
      · rcases Nat.eq_zero_or_pos p₀.2.val with hc0 | hcpos
        · have hn : 0 < n := p₀.2.pos
          have hc_eq : p₀.2 = ⟨0, hn⟩ := Fin.ext hc0
          rw [hc_eq, Q.leftWire_zero p₀.1 hn]
          dsimp only [a']
          rw [hc_eq, D.leftWire_zero p₀.1 hn]
        · have hce : p₀.2 = ⟨(p₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hce, Q.leftWire_succ p₀.1 (by omega),
            (hwire p₀.1 ⟨p₀.2.val - 1, by omega⟩).2 (by dsimp [p₀]; omega)]
          have hnot_p : ¬ upperRight p₀ p₀.1 ⟨p₀.2.val - 1, by omega⟩ := fun h ↦ by
            have := ((upperRight_iff _ _ _).mp h).2; dsimp [p₀] at this hcpos; omega
          have hnot_q : ¬ upperRight q₀ p₀.1 ⟨p₀.2.val - 1, by omega⟩ := fun h ↦ by
            have := ((upperRight_iff _ _ _).mp h).1; dsimp [p₀, q₀] at this; omega
          rw [ite_eq_left ⟨fun h ↦ absurd h hnot_p, fun h ↦ absurd h hnot_q⟩,
            ← D.leftWire_succ p₀.1 (by omega), ← hce]
      · have hp1_lt : p₀.1.val + 1 < n := by dsimp [p₀]; omega
        rw [Q.botWire_of_lt hp_upper,
          (hwire ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2).1 (by dsimp [p₀]; omega)]
        have hnot_p : ¬ upperRight p₀ ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2 := fun h ↦ by
          have := ((upperRight_iff _ _ _).mp h).1; dsimp [p₀] at this; omega
        have hnot_q : ¬ upperRight q₀ ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2 := fun h ↦ by
          have := ((upperRight_iff _ _ _).mp h).1; dsimp [p₀, q₀] at this; omega
        rw [ite_eq_left ⟨fun h ↦ absurd h hnot_p, fun h ↦ absurd h hnot_q⟩,
          ← D.botWire_of_lt hp_upper]
  have hsym :
      s(westPipe Q p.1 p.2, southPipe Q p.1 p.2) = s(westPipe Q q.1 q.2, southPipe Q q.1 q.2) := by
    rw [hqw, hqs, westPipe_eq_wirePerm_leftWire Q (by omega),
      southPipe_eq_wirePerm_botWire Q hp_upper, hperm]
    rcases hp_left_bot with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hsb, hwa]
    · rw [h1, h2, hwa, hsb, Sym2.eq_swap]
  rw [swapTarget_def Q q]
  exact (eq_crossingPos_of_isReduced hred_q hcross_p hsym).symm

theorem swapPD_swapPD {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) :
    swapPD (swapPD D p) (swapTarget D p) = D := by
  set Q := swapPD D p
  set q := swapTarget D p
  have hsp_d := swapPD_spec hred hsw
  have htarget : swapTarget Q q = (p.1, p.2) := swapTarget_swapPD hred hsw
  have hq_not : ¬ isCross Q q := not_isCross_swapTarget_swapPD hred hsw
  have hp_upper := hsp_d.1
  have hq_cross := hsp_d.2.1
  have hqu := isCross_lt_upper hq_cross
  have hp_ne_q := hsp_d.2.2.1
  have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨hr, _⟩; exact hr
  have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨_, hc, _⟩; exact hc
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  set q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
  have hq₀_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D q).mp hq_cross with ⟨_, _, hm⟩; exact hm
  have hp₀_not : p₀ ∉ D.crossings := fun h ↦
    ((isSwappable_def D p).mp hsw).1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hp₀_in_q : p₀ ∈ Q.crossings := by
    rcases (isCross_iff Q p).mp (isCross_swapPD_self hred hsw) with ⟨_, _, hm⟩; exact hm
  have hq₀_not_q : q₀ ∉ Q.crossings := fun h ↦
    hq_not ((isCross_iff Q q).mpr ⟨q₀.1.isLt, q₀.2.isLt, h⟩)
  have heq_q := swapPD_eq_toggle_q_p D ((isSwappable_def D p).mp hsw).1 hp_upper hq_cross hp_ne_q
  have hp_not_tq : p₀ ∉ (toggleCross D q₀ hqu).crossings := by
    rw [crossings_toggleCross, ite_eq_left hq₀_in]
    exact fun h ↦ hp₀_not (Finset.mem_of_mem_erase h)
  have hcross_Q : Q.crossings = insert p₀ (D.crossings.erase q₀) := by
    dsimp only [Q]
    rw [heq_q, crossings_toggleCross, ite_eq_right hp_not_tq, crossings_toggleCross,
      ite_eq_left hq₀_in]
  have hcross_p : isCross Q (swapTarget Q q) := htarget ▸ isCross_swapPD_self hred hsw
  have hp_ne_q' : (q.1, q.2) ≠ swapTarget Q q := by
    rw [htarget]; exact hp_ne_q.symm
  have heq_p := swapPD_eq_toggle_q_p Q hq_not hqu hcross_p hp_ne_q'
  dsimp only at heq_p
  set p₁ : Fin n × Fin n :=
    (⟨(swapTarget Q q).1, (isCross_iff Q _).mp hcross_p |>.1⟩,
     ⟨(swapTarget Q q).2, (isCross_iff Q _).mp hcross_p |>.2.1⟩)
  have hp₁_eq : p₁ = p₀ :=
    Prod.ext (Fin.ext (congrArg Prod.fst htarget)) (Fin.ext (congrArg Prod.snd htarget))
  have hp₁_in_q : p₁ ∈ Q.crossings := by rw [hp₁_eq]; exact hp₀_in_q
  have hq_not_tp : q₀ ∉ (toggleCross Q p₁ (isCross_lt_upper hcross_p)).crossings := by
    rw [crossings_toggleCross, ite_eq_left hp₁_in_q]
    exact fun h ↦ hq₀_not_q (Finset.mem_of_mem_erase h)
  have hcross_PQ : (swapPD Q q).crossings = insert q₀ (Q.crossings.erase p₁) := by
    rw [heq_p, crossings_toggleCross, ite_eq_right hq_not_tp, crossings_toggleCross,
      ite_eq_left hp₁_in_q]
  rw [hp₁_eq] at hcross_PQ
  ext x
  rw [hcross_PQ, hcross_Q]
  have hp_ne_q₀ : p₀ ≠ q₀ := fun h ↦ hp_ne_q (Prod.ext (congrArg Fin.val (congrArg Prod.fst h))
    (congrArg Fin.val (congrArg Prod.snd h)))
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (rfl | ⟨hxp, rfl | ⟨hxq, hxd⟩⟩)
    · exact hq₀_in
    · exact absurd rfl hxp
    · exact hxd
  · intro hxd
    by_cases hxq : x = q₀
    · exact Or.inl hxq
    · by_cases hxp : x = p₀
      · subst hxp; exact absurd hxd hp₀_not
      · exact Or.inr ⟨hxp, Or.inr ⟨hxq, hxd⟩⟩

end Involution

end Papers.arxiv_2508_11879
