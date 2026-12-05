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

public import Papers.arxiv_2508_11879.PipeDreamSwapProps

/-!
# Permutation, Reducedness, and Crossing-Quadrant Invariance for `swapPD`

Proves the fundamental invariants of `swapPD` (`def:slide & swap` of Dennin, `arXiv:2508.11879`):
strict coordinate separation of the swapped bump and crossing (`swapPD_order_aux`), exact
`wireExit` transport on the symmetric difference of `upperRight p` and `upperRight q`
(`swapPD_wireExit`), permutation and reducedness preservation (`swapPD_spec`), and crossing-status
updates (`not_isCross_swapTarget_swapPD`, `isCross_swapPD_self`). Pipe transport, `enterCol`
contraction, and involution are proved downstream in `PipeDreamSwapTraj.lean`.

## Main declarations

- `swapPD_wireExit`, `swapPD_spec`, `not_isCross_swapTarget_swapPD`, `isCross_swapPD_self`.

## Source correspondence

Corresponds to `2_background.tex` (§2.2, `def:slide & swap`) and
`4_delta_bijection.tex` (§4.2–§4.3, `prop:phi props` and `lem:Phi_A/B inverse`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_inv_apply_self₃ (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by simp

private lemma perm_apply_inv_self₃ (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by simp

section SwapSpec

theorem swapPD_order {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) :
    let q := swapTarget D p
    let a := westPipe D p.1 p.2
    let b := southPipe D p.1 p.2
    p.1 + p.2 + 1 < n ∧ isCross D q ∧ (p.1, p.2) ≠ q ∧
    ((a < b ∧ p.1 < q.1 ∧ q.2 < p.2) ∨ (b < a ∧ q.1 < p.1 ∧ p.2 < q.2)) := by
  intro q a b
  have hsw' := (isSwappable_def D p).mp hsw
  have hne : a ≠ b := westPipe_ne_southPipe D p.1 p.2
  have hp_upper : p.1 + p.2 + 1 < n := isSwappable_lt_upper hsw
  have hq_def : q = crossingPos D a b := swapTarget_def D p
  obtain ⟨hq_cross, _⟩ := crossingPos_spec hred hne hsw'.2
  rw [← hq_def] at hq_cross
  have hp_ne_q : (p.1, p.2) ≠ q := fun h ↦
    hsw'.1 (by rwa [show p = (p.1, p.2) from rfl, h])
  have hbp := enterCol_lt_of_bump hsw'.1
  have hord : (a < b ∧ p.1 < q.1 ∧ q.2 < p.2) ∨ (b < a ∧ q.1 < p.1 ∧ p.2 < q.2) := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
      have hspec := crossingPos_spec_of_lt hred hab hinv
      rw [← hq_def] at hspec
      dsimp only at hspec
      have hpqr : p.1 < q.1 := by
        by_contra! hle
        rcases lt_or_eq_of_le hle with hlt | heq
        · have h_lt := hspec.2.2.2.2.2.2.2.2.2 p.1 hlt hbp.2.1.le
          have h_bp := hbp.2.2.2.2
          dsimp only [a, b] at h_lt
          omega
        · have h1 := hspec.2.2.2.1
          have h2 : p.2 = enterCol D a p.1 := hbp.2.2.1
          rw [← heq] at h2
          exact hp_ne_q (Prod.ext heq.symm (h2.trans h1.symm))
      have hqpc : q.2 < p.2 := by
        have ha_lt : p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a :=
          lt_trans hpqr hspec.2.1
        have hle := exitCol_le_enterCol ha_lt
        have hne_ex : exitCol D a p.1 ≠ p.2 := fun h ↦ by
          have := southPipe_exitCol (D := D) ha_lt
          rw [h] at this
          exact hne this.symm
        have h_ant := enterCol_antitone D (r₁ := p.1 + 1) (r₂ := q.1) hpqr hspec.2.1.le
        rw [enterCol_succ D ha_lt] at h_ant
        have h2 : p.2 = enterCol D a p.1 := hbp.2.2.1
        rw [hspec.2.2.2.1]
        omega
      exact Or.inl ⟨hab, hpqr, hqpc⟩
    · have hinv : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := hsw'.2; rwa [min_eq_right hba.le, max_eq_left hba.le] at this
      have hspec := crossingPos_spec_of_lt hred hba hinv
      have hq_symm : q = crossingPos D b a := hq_def.trans (crossingPos_symm D a b)
      rw [← hq_symm] at hspec
      dsimp only at hspec
      have hqpr : q.1 < p.1 := by
        by_contra! hle
        have h_lt1 := hspec.2.2.2.2.2.2.2.2.1 p.1 hle
        have h_bp := hbp.2.2.2.2
        dsimp only [a, b] at h_lt1
        omega
      have hpqc : p.2 < q.2 := by
        have h_ant : enterCol D b p.1 ≤ exitCol D b q.1 := by
          have h1 := enterCol_antitone (D := D) (k := b) (r₁ := q.1 + 1) (r₂ := p.1)
            hqpr hbp.2.1.le
          have hlt : q.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := lt_trans hqpr hbp.2.1
          rwa [enterCol_succ D hlt] at h1
        have hle_b : p.2 ≤ enterCol D b p.1 := by
          have hpb : p.2 = exitCol D b p.1 := hbp.2.2.2.1
          have := exitCol_le_enterCol (D := D) (r := p.1) (k := b) hbp.2.1
          omega
        have h_ex_q := exitCol_le_enterCol (D := D) (r := q.1) (k := b) hspec.2.1
        have h_w_a : westPipe D q.1 q.2 = a := hspec.2.2.2.2.2.2.1
        have hle_pq : p.2 ≤ q.2 := by rw [hspec.2.2.2.1]; omega
        have hne_col : p.2 ≠ q.2 := fun heq ↦ by
          have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨hr, _⟩; exact hr
          have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨_, hc, _⟩; exact hc
          set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
          have hp₀_not : p₀ ∉ D.crossings := fun h ↦
            hsw'.1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
          have hno_p :=
            (noEntryBoundary_iff D p₀).mp (noEntryBoundary_of_bump D p₀ hp_upper hp₀_not)
          have h1 := hno_p.1 ⟨q.1, hq1⟩ hqpr
          have hwa : (D.wirePerm : Equiv.Perm ℕ) (D.leftWire p₀.1 p₀.2).val = a :=
            (westPipe_eq_wirePerm_leftWire D (by omega)).symm
          have hq_upper : q.1 + q.2 < n := by have := isCross_lt_upper hq_cross; omega
          have hw_q : D.leftWire ⟨q.1, hq1⟩ p₀.2 = D.leftWire p₀.1 p₀.2 := by
            apply Fin.ext
            apply (D.wirePerm : Equiv.Perm ℕ).injective
            have hcol : (⟨q.2, hq2⟩ : Fin n) = p₀.2 := Fin.ext heq.symm
            have hw' := (westPipe_eq_wirePerm_leftWire D hq_upper).symm
            rw [hcol] at hw'
            rw [hw', hwa, h_w_a]
          exact h1.1 hw_q
        omega
      exact Or.inr ⟨hba, hqpr, hpqc⟩
  exact ⟨hp_upper, hq_cross, hp_ne_q, hord⟩

private lemma swap_ite_iff {α : Type*} [DecidableEq α] (a b x : α) {P Q : Prop}
    [Decidable P] [Decidable Q] [Decidable (P ↔ Q)] :
    (if Q then Equiv.swap a b (if P then Equiv.swap a b x else x)
      else if P then Equiv.swap a b x else x) =
      if P ↔ Q then x else Equiv.swap a b x := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left hQ, ite_eq_left hP, ite_eq_left (iff_of_true hP hQ), Equiv.swap_apply_self]
  · rw [ite_eq_right hQ, ite_eq_left hP, ite_eq_right (fun h ↦ hQ (h.mp hP))]
  · rw [ite_eq_left hQ, ite_eq_right hP, ite_eq_right (fun h ↦ hP (h.mpr hQ))]
  · rw [ite_eq_right hQ, ite_eq_right hP, ite_eq_left (iff_of_false hP hQ)]

theorem swapPD_wireExit {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) :
    let Q := swapPD D p
    let q := swapTarget D p
    have hp_upper : p.1 + p.2 + 1 < n := isSwappable_lt_upper hsw
    have hq_cross : isCross D q := (swapPD_order hred hsw).2.1
    have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨hr, _⟩; exact hr
    have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨_, hc, _⟩; exact hc
    let p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
    let q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
    let a' := D.leftWire p₀.1 p₀.2
    let b' := D.botWire p₀.1 p₀.2
    ∀ r c : Fin n,
      (r.val + c.val < n → Q.topWire r c =
        if upperRight p₀ r c ↔ upperRight q₀ r c then D.topWire r c
        else Equiv.swap a' b' (D.topWire r c)) ∧
      (r.val + c.val + 1 < n → Q.rightWire r c =
        if upperRight p₀ r c ↔ upperRight q₀ r c then D.rightWire r c
        else Equiv.swap a' b' (D.rightWire r c)) := by
  classical
  intro Q q hp_upper hq_cross hq1 hq2 p₀ q₀ a' b'
  have hord_all := swapPD_order hred hsw
  have hp_ne_q : (p.1, p.2) ≠ q := hord_all.2.2.1
  have hord := hord_all.2.2.2
  change (westPipe D p.1 p.2 < southPipe D p.1 p.2 ∧ p.1 < q.1 ∧ q.2 < p.2) ∨
    (southPipe D p.1 p.2 < westPipe D p.1 p.2 ∧ q.1 < p.1 ∧ p.2 < q.2) at hord
  have hsw' := (isSwappable_def D p).mp hsw
  have hqu : q.1 + q.2 + 1 < n := isCross_lt_upper hq_cross
  have hp₀_not : p₀ ∉ D.crossings := fun h ↦
    hsw'.1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hq₀_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D q).mp hq_cross with ⟨_, _, hm⟩; exact hm
  have hno_p := noEntryBoundary_of_bump D p₀ hp_upper hp₀_not
  have hno_q := noEntryBoundary_of_cross D q₀ hq₀_in
  set a := westPipe D p.1 p.2
  set b := southPipe D p.1 p.2
  have hwa : (D.wirePerm : Equiv.Perm ℕ) a'.val = a :=
    (westPipe_eq_wirePerm_leftWire D (by omega)).symm
  have hsb : (D.wirePerm : Equiv.Perm ℕ) b'.val = b :=
    (southPipe_eq_wirePerm_botWire D hp_upper).symm
  have hq_def : q = crossingPos D a b := swapTarget_def D p
  rcases hord with ⟨hab, hpqr, hqpc⟩ | ⟨hba, hqpr, hpqc⟩
  · have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
      have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
    have hspec := crossingPos_spec_of_lt hred hab hinv
    rw [← hq_def] at hspec
    dsimp only at hspec
    have hq_lw : D.leftWire q₀.1 q₀.2 = b' := by
      apply Fin.ext
      apply (D.wirePerm : Equiv.Perm ℕ).injective
      rw [← westPipe_eq_wirePerm_leftWire D (by omega), hsb, hspec.2.2.2.2.2.2.1]
    have hq_bw : D.botWire q₀.1 q₀.2 = a' := by
      apply Fin.ext
      apply (D.wirePerm : Equiv.Perm ℕ).injective
      rw [← southPipe_eq_wirePerm_botWire D hqu, hwa, hspec.2.2.2.2.2.1]
    let D₁ := toggleCross D q₀ hqu
    have hd1_wire := toggleCross_wireExit D q₀ hqu hno_q
    have hq_eq' : Q = toggleCross D₁ p₀ hp_upper :=
      swapPD_eq_toggle_q_p D hsw'.1 hp_upper hq_cross hp_ne_q
    have hd1_lw : D₁.leftWire p₀.1 p₀.2 = b' := by
      have hcpos : 0 < p₀.2.val := by dsimp [p₀]; omega
      have hce : p₀.2 = ⟨(p₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hce, D₁.leftWire_succ p₀.1 (by omega),
        (hd1_wire p₀.1 ⟨p₀.2.val - 1, by omega⟩).2 (by dsimp [p₀]; omega)]
      have hur' : upperRight q₀ p₀.1 ⟨p₀.2.val - 1, by omega⟩ :=
        (upperRight_iff _ _ _).mpr ⟨hpqr.le, by dsimp [q₀, p₀]; omega⟩
      rw [ite_eq_left hur', ← D.leftWire_succ p₀.1 (by omega), ← hce, hq_lw, hq_bw]
      exact Equiv.swap_apply_right b' a'
    have hd1_bw : D₁.botWire p₀.1 p₀.2 = a' := by
      have hp1_lt : p₀.1.val + 1 < n := by dsimp [p₀]; omega
      rw [D₁.botWire_of_lt hp_upper,
        (hd1_wire ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2).1 (by dsimp [p₀]; omega)]
      have hur' : upperRight q₀ ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2 :=
        (upperRight_iff _ _ _).mpr ⟨by dsimp [q₀, p₀]; omega, by dsimp [q₀, p₀]; omega⟩
      rw [ite_eq_left hur', ← D.botWire_of_lt hp_upper, hq_lw, hq_bw]
      exact Equiv.swap_apply_left b' a'
    have hd1_no : NoEntryBoundary D₁ p₀ := by
      have hno_p' := (noEntryBoundary_iff D p₀).mp hno_p
      refine (noEntryBoundary_iff D₁ p₀).mpr ⟨fun r hr ↦ ?_, fun c hc hrc ↦ ?_⟩
      · have hcpos : 0 < p₀.2.val := by dsimp [p₀]; omega
        have hce : p₀.2 = ⟨(p₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hce, D₁.leftWire_succ r (by omega),
          (hd1_wire r ⟨p₀.2.val - 1, by omega⟩).2 (by dsimp [p₀] at hr ⊢; omega)]
        have hur' : upperRight q₀ r ⟨p₀.2.val - 1, by omega⟩ :=
          (upperRight_iff _ _ _).mpr ⟨by dsimp [q₀, p₀] at hr ⊢; omega, by dsimp [q₀, p₀]; omega⟩
        rw [ite_eq_left hur', ← D.leftWire_succ r (by omega), ← hce, hq_lw, hq_bw,
          hd1_lw, hd1_bw]
        have hnot := hno_p'.1 r hr
        change D.leftWire r p₀.2 ≠ a' ∧ D.leftWire r p₀.2 ≠ b' at hnot
        exact ⟨fun h ↦ hnot.1 ((Equiv.swap b' a').injective
            (h.trans (Equiv.swap_apply_right b' a').symm)),
          fun h ↦ hnot.2 ((Equiv.swap b' a').injective
            (h.trans (Equiv.swap_apply_left b' a').symm))⟩
      · have hp1_lt : p₀.1.val + 1 < n := by dsimp [p₀]; omega
        rw [D₁.botWire_of_lt hrc,
          (hd1_wire ⟨p₀.1.val + 1, hp1_lt⟩ c).1 (by dsimp [p₀] at hrc ⊢; omega)]
        have hur' : upperRight q₀ ⟨p₀.1.val + 1, hp1_lt⟩ c :=
          (upperRight_iff _ _ _).mpr ⟨by dsimp [q₀, p₀]; omega, by dsimp [q₀, p₀] at hc ⊢; omega⟩
        rw [ite_eq_left hur', ← D.botWire_of_lt hrc, hq_lw, hq_bw, hd1_lw, hd1_bw]
        have hnot := hno_p'.2 c hc hrc
        change D.botWire p₀.1 c ≠ a' ∧ D.botWire p₀.1 c ≠ b' at hnot
        exact ⟨fun h ↦ hnot.1 ((Equiv.swap b' a').injective
            (h.trans (Equiv.swap_apply_right b' a').symm)),
          fun h ↦ hnot.2 ((Equiv.swap b' a').injective
            (h.trans (Equiv.swap_apply_left b' a').symm))⟩
    have hq_wire := toggleCross_wireExit D₁ p₀ hp_upper hd1_no
    intro r c
    refine ⟨fun hrc₀ ↦ ?_, fun hrc₁ ↦ ?_⟩
    · rw [hq_eq', (hq_wire r c).1 hrc₀, (hd1_wire r c).1 hrc₀,
        hd1_lw, hd1_bw, hq_lw, hq_bw, Equiv.swap_comm b' a']
      by_cases hur_p : upperRight p₀ r c <;> by_cases hur_q : upperRight q₀ r c
      · rw [ite_eq_left hur_p, ite_eq_left hur_q, ite_eq_left (iff_of_true hur_p hur_q),
          Equiv.swap_apply_self]
      · rw [ite_eq_left hur_p, ite_eq_right hur_q, ite_eq_right (fun h ↦ hur_q (h.mp hur_p))]
      · rw [ite_eq_right hur_p, ite_eq_left hur_q, ite_eq_right (fun h ↦ hur_p (h.mpr hur_q))]
      · rw [ite_eq_right hur_p, ite_eq_right hur_q, ite_eq_left (iff_of_false hur_p hur_q)]
    · rw [hq_eq', (hq_wire r c).2 hrc₁, (hd1_wire r c).2 hrc₁,
        hd1_lw, hd1_bw, hq_lw, hq_bw, Equiv.swap_comm b' a']
      by_cases hur_p : upperRight p₀ r c <;> by_cases hur_q : upperRight q₀ r c
      · rw [ite_eq_left hur_p, ite_eq_left hur_q, ite_eq_left (iff_of_true hur_p hur_q),
          Equiv.swap_apply_self]
      · rw [ite_eq_left hur_p, ite_eq_right hur_q, ite_eq_right (fun h ↦ hur_q (h.mp hur_p))]
      · rw [ite_eq_right hur_p, ite_eq_left hur_q, ite_eq_right (fun h ↦ hur_p (h.mpr hur_q))]
      · rw [ite_eq_right hur_p, ite_eq_right hur_q, ite_eq_left (iff_of_false hur_p hur_q)]
  · have hinv : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
      have := hsw'.2; rwa [min_eq_right hba.le, max_eq_left hba.le] at this
    have hspec := crossingPos_spec_of_lt hred hba hinv
    have hq_symm : q = crossingPos D b a := hq_def.trans (crossingPos_symm D a b)
    rw [← hq_symm] at hspec
    dsimp only at hspec
    have hq_lw : D.leftWire q₀.1 q₀.2 = a' := by
      apply Fin.ext
      apply (D.wirePerm : Equiv.Perm ℕ).injective
      rw [← westPipe_eq_wirePerm_leftWire D (by omega), hwa, hspec.2.2.2.2.2.2.1]
    have hq_bw : D.botWire q₀.1 q₀.2 = b' := by
      apply Fin.ext
      apply (D.wirePerm : Equiv.Perm ℕ).injective
      rw [← southPipe_eq_wirePerm_botWire D hqu, hsb, hspec.2.2.2.2.2.1]
    let D₁ := toggleCross D p₀ hp_upper
    have hd1_wire := toggleCross_wireExit D p₀ hp_upper hno_p
    have hq_eq' : Q = toggleCross D₁ q₀ hqu :=
      swapPD_eq_toggle_p_q D hsw'.1 hp_upper hq_cross hp_ne_q
    have hd1_lw : D₁.leftWire q₀.1 q₀.2 = b' := by
      have hcpos : 0 < q₀.2.val := by dsimp [q₀]; omega
      have hce : q₀.2 = ⟨(q₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hce, D₁.leftWire_succ q₀.1 (by omega),
        (hd1_wire q₀.1 ⟨q₀.2.val - 1, by omega⟩).2 (by dsimp [q₀]; omega)]
      have hur' : upperRight p₀ q₀.1 ⟨q₀.2.val - 1, by omega⟩ :=
        (upperRight_iff _ _ _).mpr ⟨hqpr.le, by dsimp [q₀, p₀]; omega⟩
      rw [ite_eq_left hur', ← D.leftWire_succ q₀.1 (by omega), ← hce, hq_lw]
      exact Equiv.swap_apply_left a' b'
    have hd1_bw : D₁.botWire q₀.1 q₀.2 = a' := by
      have hq1_lt : q₀.1.val + 1 < n := by dsimp [q₀]; omega
      rw [D₁.botWire_of_lt hqu,
        (hd1_wire ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2).1 (by dsimp [q₀]; omega)]
      have hur' : upperRight p₀ ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2 :=
        (upperRight_iff _ _ _).mpr ⟨by dsimp [q₀, p₀]; omega, by dsimp [q₀, p₀]; omega⟩
      rw [ite_eq_left hur', ← D.botWire_of_lt hqu, hq_bw]
      exact Equiv.swap_apply_right a' b'
    have hd1_no : NoEntryBoundary D₁ q₀ := by
      have hno_q' := (noEntryBoundary_iff D q₀).mp hno_q
      refine (noEntryBoundary_iff D₁ q₀).mpr ⟨fun r hr ↦ ?_, fun c hc hrc ↦ ?_⟩
      · have hcpos : 0 < q₀.2.val := by dsimp [q₀]; omega
        have hce : q₀.2 = ⟨(q₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hce, D₁.leftWire_succ r (by omega),
          (hd1_wire r ⟨q₀.2.val - 1, by omega⟩).2 (by dsimp [q₀] at hr ⊢; omega)]
        have hur' : upperRight p₀ r ⟨q₀.2.val - 1, by omega⟩ :=
          (upperRight_iff _ _ _).mpr ⟨by dsimp [q₀, p₀] at hr ⊢; omega, by dsimp [q₀, p₀]; omega⟩
        rw [ite_eq_left hur', ← D.leftWire_succ r (by omega), ← hce, hd1_lw, hd1_bw]
        have hnot := hno_q'.1 r hr
        rw [hq_lw, hq_bw] at hnot
        exact ⟨fun h ↦ hnot.1 ((Equiv.swap a' b').injective
            (h.trans (Equiv.swap_apply_left a' b').symm)),
          fun h ↦ hnot.2 ((Equiv.swap a' b').injective
            (h.trans (Equiv.swap_apply_right a' b').symm))⟩
      · have hq1_lt : q₀.1.val + 1 < n := by dsimp [q₀]; omega
        rw [D₁.botWire_of_lt hrc,
          (hd1_wire ⟨q₀.1.val + 1, hq1_lt⟩ c).1 (by dsimp [q₀] at hrc ⊢; omega)]
        have hur' : upperRight p₀ ⟨q₀.1.val + 1, hq1_lt⟩ c :=
          (upperRight_iff _ _ _).mpr ⟨by dsimp [q₀, p₀]; omega, by dsimp [q₀, p₀] at hc ⊢; omega⟩
        rw [ite_eq_left hur', ← D.botWire_of_lt hrc, hd1_lw, hd1_bw]
        have hnot := hno_q'.2 c hc hrc
        rw [hq_lw, hq_bw] at hnot
        exact ⟨fun h ↦ hnot.1 ((Equiv.swap a' b').injective
            (h.trans (Equiv.swap_apply_left a' b').symm)),
          fun h ↦ hnot.2 ((Equiv.swap a' b').injective
            (h.trans (Equiv.swap_apply_right a' b').symm))⟩
    have hq_wire := toggleCross_wireExit D₁ q₀ hqu hd1_no
    intro r c
    refine ⟨fun hrc₀ ↦ ?_, fun hrc₁ ↦ ?_⟩
    · rw [hq_eq', (hq_wire r c).1 hrc₀, (hd1_wire r c).1 hrc₀,
        hd1_lw, hd1_bw, Equiv.swap_comm b' a']
      dsimp only [a', b']
      exact swap_ite_iff _ _ _
    · rw [hq_eq', (hq_wire r c).2 hrc₁, (hd1_wire r c).2 hrc₁,
        hd1_lw, hd1_bw, Equiv.swap_comm b' a']
      dsimp only [a', b']
      exact swap_ite_iff _ _ _

theorem swapPD_spec {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hsw : IsSwappable D p) :
    let Q := swapPD D p
    let q := swapTarget D p
    let a := westPipe D p.1 p.2
    let b := southPipe D p.1 p.2
    p.1 + p.2 + 1 < n ∧
    isCross D q ∧
    (p.1, p.2) ≠ q ∧
    Q.wirePerm = D.wirePerm ∧
    Q.IsReduced ∧
    westPipe Q q.1 q.2 = b ∧
    southPipe Q q.1 q.2 = a ∧
    ((a < b ∧ p.1 < q.1 ∧ q.2 < p.2) ∨ (b < a ∧ q.1 < p.1 ∧ p.2 < q.2)) := by
  intro Q q a b
  have hord_all := swapPD_order hred hsw
  have hp_upper : p.1 + p.2 + 1 < n := hord_all.1
  have hq_cross : isCross D q := hord_all.2.1
  have hp_ne_q : (p.1, p.2) ≠ q := hord_all.2.2.1
  have hord := hord_all.2.2.2
  change (a < b ∧ p.1 < q.1 ∧ q.2 < p.2) ∨ (b < a ∧ q.1 < p.1 ∧ p.2 < q.2) at hord
  have hsw' := (isSwappable_def D p).mp hsw
  have hq1 : q.1 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨hr, _⟩; exact hr
  have hq2 : q.2 < n := by rcases (isCross_iff D q).mp hq_cross with ⟨_, hc, _⟩; exact hc
  have hqu : q.1 + q.2 + 1 < n := isCross_lt_upper hq_cross
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  set q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
  have hp₀_not : p₀ ∉ D.crossings := fun h ↦
    hsw'.1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hq₀_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D q).mp hq_cross with ⟨_, _, hm⟩; exact hm
  have hq_wire := swapPD_wireExit hred hsw
  set a' := D.leftWire p₀.1 p₀.2
  set b' := D.botWire p₀.1 p₀.2
  have hwa : (D.wirePerm : Equiv.Perm ℕ) a'.val = a :=
    (westPipe_eq_wirePerm_leftWire D (by omega)).symm
  have hsb : (D.wirePerm : Equiv.Perm ℕ) b'.val = b :=
    (southPipe_eq_wirePerm_botWire D hp_upper).symm
  have hbp := enterCol_lt_of_bump hsw'.1
  change p.1 ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a ∧
    p.1 < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
    p.2 = enterCol D a p.1 ∧ p.2 = exitCol D b p.1 ∧ enterCol D a p.1 < enterCol D b p.1 at hbp
  have hq_ab : q = crossingPos D a b := swapTarget_def D p
  have hq_ba : q = crossingPos D b a := hq_ab.trans (crossingPos_symm D a b)
  have htop0 : ∀ hn : 0 < n, ∀ c : Fin n, Q.topWire ⟨0, hn⟩ c = D.topWire ⟨0, hn⟩ c := by
    intro hn c
    rw [(hq_wire ⟨0, hn⟩ c).1 (by dsimp; omega)]
    by_cases heqv : upperRight p₀ ⟨0, hn⟩ c ↔ upperRight q₀ ⟨0, hn⟩ c
    · rw [ite_eq_left heqv]
    · rw [ite_eq_right heqv]
      have hc_lt : c.val < max p.2 q.2 := by
        by_contra! hle
        apply heqv
        have h1 : upperRight p₀ ⟨0, hn⟩ c := (upperRight_iff _ _ _).mpr
          ⟨Nat.zero_le _, le_trans (le_max_left _ _) hle⟩
        have h2 : upperRight q₀ ⟨0, hn⟩ c := (upperRight_iff _ _ _).mpr
          ⟨Nat.zero_le _, le_trans (le_max_right _ _) hle⟩
        exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
      have ha_col : max p.2 q.2 ≤ a := by
        have h1 : p.2 ≤ a := by
          have := enterCol_antitone D (Nat.zero_le p.1) hbp.1
          rw [enterCol_zero, ← hbp.2.2.1] at this
          exact this
        have h2 : q.2 ≤ a := by
          rcases hord with ⟨hab, _⟩ | ⟨hba, _⟩
          · have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
              have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
            have hsp := crossingPos_spec_of_lt hred hab hinv
            rw [← hq_ab] at hsp
            dsimp only at hsp
            have := enterCol_antitone D (Nat.zero_le q.1) hsp.2.1.le
            rw [enterCol_zero, ← hsp.2.2.2.1] at this
            exact this
          · have hinv : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
              have := hsw'.2; rwa [min_eq_right hba.le, max_eq_left hba.le] at this
            have hsp := crossingPos_spec_of_lt hred hba hinv
            rw [← hq_ba] at hsp
            dsimp only at hsp
            have := enterCol_antitone D (Nat.zero_le q.1) hsp.2.2.1
            rw [enterCol_zero] at this
            obtain ⟨c'', hc'', h''⟩ := westPipe_eq_northPipe_right D q.1 q.2
            have heq_ec := eq_enterCol_of_northPipe_eq (h''.trans hsp.2.2.2.2.2.2.1)
            omega
        exact max_le h1 h2
      have hb_col : max p.2 q.2 ≤ b := by
        have h1 : p.2 ≤ b := by
          have := enterCol_antitone D (Nat.zero_le p.1) hbp.2.1.le
          rw [enterCol_zero] at this
          have := exitCol_le_enterCol hbp.2.1
          omega
        have h2 : q.2 ≤ b := by
          rcases hord with ⟨hab, _⟩ | ⟨hba, _⟩
          · have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
              have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
            have hsp := crossingPos_spec_of_lt hred hab hinv
            rw [← hq_ab] at hsp
            dsimp only at hsp
            have := enterCol_antitone D (Nat.zero_le q.1) hsp.2.2.1
            rw [enterCol_zero] at this
            have hlt_c := hsp.2.2.2.2.2.2.2.2.1 q.1 le_rfl
            omega
          · have hinv : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
              have := hsw'.2; rwa [min_eq_right hba.le, max_eq_left hba.le] at this
            have hsp := crossingPos_spec_of_lt hred hba hinv
            rw [← hq_ba] at hsp
            dsimp only at hsp
            have := enterCol_antitone D (Nat.zero_le q.1) hsp.2.1.le
            rw [enterCol_zero, ← hsp.2.2.2.1] at this
            exact this
        exact max_le h1 h2
      have hne_a' : D.topWire ⟨0, hn⟩ c ≠ a' := fun h ↦ by
        have := congrArg (fun x : Fin n ↦ (D.wirePerm : Equiv.Perm ℕ) x.val) h
        rw [hwa, ← northPipe_eq_wirePerm_topWire D (by omega), northPipe_zero] at this
        omega
      have hne_b' : D.topWire ⟨0, hn⟩ c ≠ b' := fun h ↦ by
        have := congrArg (fun x : Fin n ↦ (D.wirePerm : Equiv.Perm ℕ) x.val) h
        rw [hsb, ← northPipe_eq_wirePerm_topWire D (by omega), northPipe_zero] at this
        omega
      exact Equiv.swap_apply_of_ne_of_ne hne_a' hne_b'
  have hperm : Q.wirePerm = D.wirePerm := wirePerm_of_topWire_eq htop0
  have hq_lw' : Q.leftWire q₀.1 q₀.2 = b' := by
    rcases Nat.eq_zero_or_pos q₀.2.val with hc0 | hcpos
    · have hn : 0 < n := q₀.2.pos
      have hc_eq : q₀.2 = ⟨0, hn⟩ := Fin.ext hc0
      rcases hord with ⟨hab, _⟩ | ⟨_, _, hpqc⟩
      · rw [hc_eq, Q.leftWire_zero q₀.1 hn, ← D.leftWire_zero q₀.1 hn, ← hc_eq]
        have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
          have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
        have hsp := crossingPos_spec_of_lt hred hab hinv
        rw [← hq_ab] at hsp
        apply Fin.ext
        apply (D.wirePerm : Equiv.Perm ℕ).injective
        rw [← westPipe_eq_wirePerm_leftWire D (by omega), hsb]
        exact hsp.2.2.2.2.2.2.1
      · exfalso; dsimp [q₀] at hc0; omega
    · have hcpos' : 0 < q.2 := hcpos
      have hce : q₀.2 = ⟨(q₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hce, Q.leftWire_succ q₀.1 (by omega),
        (hq_wire q₀.1 ⟨q₀.2.val - 1, by omega⟩).2 (by dsimp [q₀]; omega)]
      rcases hord with ⟨hab, hpqr, hqpc⟩ | ⟨hba, hqpr, hpqc⟩
      · have hnot_p : ¬ upperRight p₀ q₀.1 ⟨q₀.2.val - 1, by omega⟩ := fun h ↦ by
          have := ((upperRight_iff _ _ _).mp h).1; dsimp [p₀, q₀] at this; omega
        have hnot_q : ¬ upperRight q₀ q₀.1 ⟨q₀.2.val - 1, by omega⟩ := fun h ↦ by
          have := ((upperRight_iff _ _ _).mp h).2; dsimp [q₀] at this; omega
        rw [ite_eq_left ⟨fun h ↦ absurd h hnot_p, fun h ↦ absurd h hnot_q⟩,
          ← D.leftWire_succ q₀.1 (by omega), ← hce]
        have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
          have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
        have hsp := crossingPos_spec_of_lt hred hab hinv
        rw [← hq_ab] at hsp
        apply Fin.ext
        apply (D.wirePerm : Equiv.Perm ℕ).injective
        rw [← westPipe_eq_wirePerm_leftWire D (by omega), hsb]
        exact hsp.2.2.2.2.2.2.1
      · have hur_p : upperRight p₀ q₀.1 ⟨q₀.2.val - 1, by omega⟩ :=
          (upperRight_iff _ _ _).mpr ⟨hqpr.le, by dsimp [p₀, q₀]; omega⟩
        have hnot_q : ¬ upperRight q₀ q₀.1 ⟨q₀.2.val - 1, by omega⟩ := fun h ↦ by
          have := ((upperRight_iff _ _ _).mp h).2; dsimp [q₀] at this; omega
        rw [ite_eq_right (fun h ↦ hnot_q (h.mp hur_p)), ← D.leftWire_succ q₀.1 (by omega), ← hce]
        have hinv : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
          have := hsw'.2; rwa [min_eq_right hba.le, max_eq_left hba.le] at this
        have hsp := crossingPos_spec_of_lt hred hba hinv
        rw [← hq_ba] at hsp
        have hq_lw_a : D.leftWire q₀.1 q₀.2 = a' := by
          apply Fin.ext
          apply (D.wirePerm : Equiv.Perm ℕ).injective
          rw [← westPipe_eq_wirePerm_leftWire D (by omega), hwa]
          exact hsp.2.2.2.2.2.2.1
        change Equiv.swap a' b' (D.leftWire q₀.1 q₀.2) = b'
        rw [hq_lw_a, Equiv.swap_apply_left]
  have hq_bw' : Q.botWire q₀.1 q₀.2 = a' := by
    have hq1_lt : q₀.1.val + 1 < n := by dsimp [q₀]; omega
    rw [Q.botWire_of_lt hqu,
      (hq_wire ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2).1 (by dsimp [q₀]; omega)]
    rcases hord with ⟨hab, hpqr, hqpc⟩ | ⟨hba, hqpr, hpqc⟩
    · have hnot_p : ¬ upperRight p₀ ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2 := fun h ↦ by
        have := ((upperRight_iff _ _ _).mp h).1; dsimp [p₀, q₀] at this; omega
      have hnot_q : ¬ upperRight q₀ ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2 := fun h ↦ by
        have := ((upperRight_iff _ _ _).mp h).1; dsimp [q₀] at this; omega
      rw [ite_eq_left ⟨fun h ↦ absurd h hnot_p, fun h ↦ absurd h hnot_q⟩, ← D.botWire_of_lt hqu]
      have hinv : (a, b) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := hsw'.2; rwa [min_eq_left hab.le, max_eq_right hab.le] at this
      have hsp := crossingPos_spec_of_lt hred hab hinv
      rw [← hq_ab] at hsp
      apply Fin.ext
      apply (D.wirePerm : Equiv.Perm ℕ).injective
      rw [← southPipe_eq_wirePerm_botWire D hqu, hwa]
      exact hsp.2.2.2.2.2.1
    · have hur_p : upperRight p₀ ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2 :=
        (upperRight_iff _ _ _).mpr ⟨by dsimp [p₀, q₀]; omega, hpqc.le⟩
      have hnot_q : ¬ upperRight q₀ ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2 := fun h ↦ by
        have := ((upperRight_iff _ _ _).mp h).1; dsimp [q₀] at this; omega
      rw [ite_eq_right (fun h ↦ hnot_q (h.mp hur_p)), ← D.botWire_of_lt hqu]
      have hinv : (b, a) ∈ inversionFinset D.wirePerm⁻¹ := by
        have := hsw'.2; rwa [min_eq_right hba.le, max_eq_left hba.le] at this
      have hsp := crossingPos_spec_of_lt hred hba hinv
      rw [← hq_ba] at hsp
      have hq_bw_b : D.botWire q₀.1 q₀.2 = b' := by
        apply Fin.ext
        apply (D.wirePerm : Equiv.Perm ℕ).injective
        rw [← southPipe_eq_wirePerm_botWire D hqu, hsb]
        exact hsp.2.2.2.2.2.1
      change Equiv.swap a' b' (D.botWire q₀.1 q₀.2) = a'
      rw [hq_bw_b, Equiv.swap_apply_right]
  have hqw : westPipe Q q.1 q.2 = b := by
    rw [westPipe_eq_wirePerm_leftWire Q (by omega), hperm, hq_lw', hsb]
  have hqs : southPipe Q q.1 q.2 = a := by
    rw [southPipe_eq_wirePerm_botWire Q hqu, hperm, hq_bw', hwa]
  have hq_cross_eq : Q.crossings = insert p₀ (D.crossings.erase q₀) := by
    have heq := swapPD_eq_toggle_q_p D hsw'.1 hp_upper hq_cross hp_ne_q
    have hp_not_q : p₀ ∉ (toggleCross D q₀ hqu).crossings := by
      rw [crossings_toggleCross, ite_eq_left hq₀_in]
      intro hm; exact hp₀_not (Finset.mem_of_mem_erase hm)
    dsimp only [Q]
    rw [heq, crossings_toggleCross, ite_eq_right hp_not_q, crossings_toggleCross,
      ite_eq_left hq₀_in]
  have hcard_q : Q.crossings.card = D.crossings.card := by
    rw [hq_cross_eq, Finset.card_insert_of_notMem (fun h ↦ hp₀_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one hq₀_in]
  have hred_q : Q.IsReduced := by
    rw [Q.isReduced_iff_card_eq_coxeterLength, hcard_q, hperm]
    exact (D.isReduced_iff_card_eq_coxeterLength).mp hred
  exact ⟨hp_upper, hq_cross, hp_ne_q, hperm, hred_q, hqw, hqs, hord⟩

theorem not_isCross_swapTarget_swapPD {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {p : ℕ × ℕ} (hsw : IsSwappable D p) :
    ¬ isCross (swapPD D p) (swapTarget D p) := by
  have hord := swapPD_order hred hsw
  have hsw' := (isSwappable_def D p).mp hsw
  have hp_upper := hord.1
  have hq_cross := hord.2.1
  have hp_ne_q := hord.2.2.1
  have hq1 : (swapTarget D p).1 < n := by
    rcases (isCross_iff D _).mp hq_cross with ⟨hr, _⟩; exact hr
  have hq2 : (swapTarget D p).2 < n := by
    rcases (isCross_iff D _).mp hq_cross with ⟨_, hc, _⟩; exact hc
  have hqu := isCross_lt_upper hq_cross
  set q₀ : Fin n × Fin n := (⟨(swapTarget D p).1, hq1⟩, ⟨(swapTarget D p).2, hq2⟩)
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  have hq_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D _).mp hq_cross with ⟨_, _, hm⟩; exact hm
  have hp_not : p₀ ∉ D.crossings := fun h ↦
    hsw'.1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hp_not_q : p₀ ∉ (toggleCross D q₀ hqu).crossings := by
    rw [crossings_toggleCross, ite_eq_left hq_in]
    exact fun h ↦ hp_not (Finset.mem_of_mem_erase h)
  have heq := swapPD_eq_toggle_q_p D hsw'.1 hp_upper hq_cross hp_ne_q
  intro hc
  rcases (isCross_iff _ _).mp hc with ⟨_, _, hm⟩
  rw [heq, crossings_toggleCross, ite_eq_right hp_not_q, crossings_toggleCross,
    ite_eq_left hq_in] at hm
  rcases Finset.mem_insert.mp hm with h1 | h2
  · exact hp_ne_q (Prod.ext (congrArg Fin.val (congrArg Prod.fst h1)).symm
      (congrArg Fin.val (congrArg Prod.snd h1)).symm)
  · exact Finset.notMem_erase q₀ D.crossings h2

theorem isCross_swapPD_self {n : ℕ} {D : PipeDream n} (hred : D.IsReduced)
    {p : ℕ × ℕ} (hsw : IsSwappable D p) :
    isCross (swapPD D p) p := by
  have hord := swapPD_order hred hsw
  have hsw' := (isSwappable_def D p).mp hsw
  have hp_upper := hord.1
  have hq_cross := hord.2.1
  have hp_ne_q := hord.2.2.1
  have hq1 : (swapTarget D p).1 < n := by
    rcases (isCross_iff D _).mp hq_cross with ⟨hr, _⟩; exact hr
  have hq2 : (swapTarget D p).2 < n := by
    rcases (isCross_iff D _).mp hq_cross with ⟨_, hc, _⟩; exact hc
  have hqu := isCross_lt_upper hq_cross
  set q₀ : Fin n × Fin n := (⟨(swapTarget D p).1, hq1⟩, ⟨(swapTarget D p).2, hq2⟩)
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  have hq_in : q₀ ∈ D.crossings := by
    rcases (isCross_iff D _).mp hq_cross with ⟨_, _, hm⟩; exact hm
  have hp_not : p₀ ∉ D.crossings := fun h ↦
    hsw'.1 ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hp_not_q : p₀ ∉ (toggleCross D q₀ hqu).crossings := by
    rw [crossings_toggleCross, ite_eq_left hq_in]
    exact fun h ↦ hp_not (Finset.mem_of_mem_erase h)
  have heq := swapPD_eq_toggle_q_p D hsw'.1 hp_upper hq_cross hp_ne_q
  refine (isCross_iff _ _).mpr ⟨p₀.1.isLt, p₀.2.isLt, ?_⟩
  rw [heq, crossings_toggleCross, ite_eq_right hp_not_q]
  exact Finset.mem_insert_self _ _

end SwapSpec

end Papers.arxiv_2508_11879
