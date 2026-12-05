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

public import Papers.arxiv_2508_11879.PipeDreamSwap

/-!
# Invariance Properties of Crossing Toggles, Insertion, and Erasure

Proves the pipe-loop and permutation/reducedness invariance theorems for `toggleCross`,
`insertCross`, and `eraseCross` (`def:Phi_0` of Dennin, `arXiv:2508.11879`): toggling a
crossing or bump box permutes wire labels strictly inside its upper-right quadrant `upperRight`,
yielding `insertCross_spec` and `eraseCross_spec`. Involution and pipe-trajectory invariance for
`swapPD` are proved downstream in `PipeDreamSwapInv.lean`.

## Main declarations

- `upperRight`, `NoEntryBoundary`, `toggleCross_wireExit`, `noEntryBoundary_of_bump`,
  `noEntryBoundary_of_cross`.
- `wirePerm_of_topWire_eq`, `wirePerm_of_topWire_swap`.
- `eraseCross`, `insertCross_spec`, `eraseCross_spec`.

## Source correspondence

Corresponds to `4_delta_bijection.tex` (§4.1, §4.3, properties of
`Φ₀` and its inverse) and §2.2 wire-permutation invariance of `toggleCross`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_11879

open Combinatorics.DoubleSchubert

private lemma perm_inv_apply_self'' (w : SymmInf) (x : ℕ) :
    ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) ((w : Equiv.Perm ℕ) x) = x := by simp

private lemma perm_apply_inv_self'' (w : SymmInf) (x : ℕ) :
    (w : Equiv.Perm ℕ) (((w⁻¹ : SymmInf) : Equiv.Perm ℕ) x) = x := by simp

section ToggleCrossBoundary

/-- The weakly upper-right quadrant `r ≤ p.1 ∧ p.2 ≤ c` of position `p` in `Fin n × Fin n`. -/
def upperRight {n : ℕ} (p : Fin n × Fin n) (r c : Fin n) : Prop :=
  r.val ≤ p.1.val ∧ p.2.val ≤ c.val

@[simp]
theorem upperRight_iff {n : ℕ} (p : Fin n × Fin n) (r c : Fin n) :
    upperRight p r c ↔ r.val ≤ p.1.val ∧ p.2.val ≤ c.val :=
  Iff.rfl

instance instDecidableUpperRight {n : ℕ} (p : Fin n × Fin n) (r c : Fin n) :
    Decidable (upperRight p r c) :=
  decidable_of_iff (r.val ≤ p.1.val ∧ p.2.val ≤ c.val) (upperRight_iff p r c).symm

/-- Condition guaranteeing that neither `leftWire p` nor `botWire p` re-enters `upperRight p`
along its left or bottom boundary. -/
def NoEntryBoundary {n : ℕ} (D : PipeDream n) (p : Fin n × Fin n) : Prop :=
  let a := D.leftWire p.1 p.2
  let b := D.botWire p.1 p.2
  (∀ r : Fin n, r.val < p.1.val → D.leftWire r p.2 ≠ a ∧ D.leftWire r p.2 ≠ b) ∧
  (∀ c : Fin n, p.2.val < c.val → p.1.val + c.val + 1 < n →
    D.botWire p.1 c ≠ a ∧ D.botWire p.1 c ≠ b)

theorem noEntryBoundary_iff {n : ℕ} (D : PipeDream n) (p : Fin n × Fin n) :
    NoEntryBoundary D p ↔
      (∀ r : Fin n, r.val < p.1.val →
        D.leftWire r p.2 ≠ D.leftWire p.1 p.2 ∧ D.leftWire r p.2 ≠ D.botWire p.1 p.2) ∧
      (∀ c : Fin n, p.2.val < c.val → p.1.val + c.val + 1 < n →
        D.botWire p.1 c ≠ D.leftWire p.1 p.2 ∧ D.botWire p.1 c ≠ D.botWire p.1 p.2) :=
  Iff.rfl

theorem toggleCross_wireExit {n : ℕ} (D : PipeDream n) (p : Fin n × Fin n)
    (hp : p.1.val + p.2.val + 1 < n) (hno : NoEntryBoundary D p) :
    let Q := toggleCross D p hp
    let a := D.leftWire p.1 p.2
    let b := D.botWire p.1 p.2
    ∀ r c : Fin n,
      (r.val + c.val < n → Q.topWire r c =
        if upperRight p r c then Equiv.swap a b (D.topWire r c) else D.topWire r c) ∧
      (r.val + c.val + 1 < n → Q.rightWire r c =
        if upperRight p r c then Equiv.swap a b (D.rightWire r c) else D.rightWire r c) := by
  classical
  intro Q a b
  have hno' := (noEntryBoundary_iff D p).mp hno
  have hmain : ∀ m : ℕ, ∀ r c : Fin n, c.val + (n - 1 - r.val) = m →
      (r.val + c.val < n → Q.topWire r c =
        if upperRight p r c then Equiv.swap a b (D.topWire r c) else D.topWire r c) ∧
      (r.val + c.val + 1 < n → Q.rightWire r c =
        if upperRight p r c then Equiv.swap a b (D.rightWire r c) else D.rightWire r c) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r c hm
      have hleft : r.val + c.val < n → Q.leftWire r c =
          if upperRight p r c then
            if c = p.2 then D.leftWire r c else Equiv.swap a b (D.leftWire r c)
          else D.leftWire r c := by
        intro hrc0
        rcases Nat.eq_zero_or_pos c.val with hc0 | hcpos
        · have hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc0
          have hql : Q.leftWire r c = r := by rw [hc_eq, Q.leftWire_zero r (by omega)]
          have hdl : D.leftWire r c = r := by rw [hc_eq, D.leftWire_zero r (by omega)]
          rw [hql, hdl]
          split_ifs with hur hcp
          · rfl
          · exfalso; apply hcp; refine Fin.ext ?_
            have : p.2.val ≤ c.val := (upperRight_iff p r c).mp hur |>.2
            rw [hc0] at this; omega
          · rfl
        · have hce : c = ⟨(c.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hql : Q.leftWire r c = Q.rightWire r ⟨c.val - 1, by omega⟩ := by
            conv_lhs => rw [hce, Q.leftWire_succ r (by omega)]
          have hdl : D.leftWire r c = D.rightWire r ⟨c.val - 1, by omega⟩ := by
            conv_lhs => rw [hce, D.leftWire_succ r (by omega)]
          have ih' :=
            (ih ((c.val - 1) + (n - 1 - r.val)) (by omega) r ⟨c.val - 1, by omega⟩ rfl).2
              (by dsimp; omega)
          rw [hql, hdl, ih']
          by_cases hur : upperRight p r c
          · rw [ite_eq_left hur]
            by_cases hcp : c = p.2
            · rw [ite_eq_left hcp]
              have hnot : ¬ upperRight p r ⟨c.val - 1, by omega⟩ := by
                intro h'; have := (upperRight_iff _ _ _).mp h' |>.2
                subst hcp; dsimp at this; omega
              rw [ite_eq_right hnot]
            · rw [ite_eq_right hcp]
              have hur' : upperRight p r ⟨c.val - 1, by omega⟩ := by
                refine (upperRight_iff _ _ _).mpr ⟨((upperRight_iff _ _ _).mp hur).1, ?_⟩
                have hne : c.val ≠ p.2.val := fun h ↦ hcp (Fin.ext h)
                have := ((upperRight_iff _ _ _).mp hur).2; dsimp; omega
              rw [ite_eq_left hur']
          · rw [ite_eq_right hur]
            have hnot : ¬ upperRight p r ⟨c.val - 1, by omega⟩ := fun h' ↦ by
              have h'' := (upperRight_iff _ _ _).mp h'
              exact hur ((upperRight_iff _ _ _).mpr ⟨h''.1, le_trans h''.2 (by dsimp; omega)⟩)
            rw [ite_eq_right hnot]
      have hbot_lt : ∀ hrc : r.val + c.val + 1 < n,
          Q.botWire r c =
            if upperRight p r c then
              if r = p.1 then D.botWire r c else Equiv.swap a b (D.botWire r c)
            else D.botWire r c := by
        intro hrc
        rw [Q.botWire_of_lt hrc, D.botWire_of_lt hrc]
        have ih' :=
          (ih (c.val + (n - 1 - (r.val + 1))) (by omega) ⟨r.val + 1, by omega⟩ c rfl).1
            (by dsimp; omega)
        rw [ih']
        by_cases hur : upperRight p r c
        · rw [ite_eq_left hur]
          by_cases hrp : r = p.1
          · rw [ite_eq_left hrp]
            have hnot : ¬ upperRight p ⟨r.val + 1, by omega⟩ c := by
              intro h'; have := ((upperRight_iff _ _ _).mp h').1
              subst hrp; dsimp at this; omega
            rw [ite_eq_right hnot]
          · rw [ite_eq_right hrp]
            have hur' : upperRight p ⟨r.val + 1, by omega⟩ c := by
              refine (upperRight_iff _ _ _).mpr ⟨?_, ((upperRight_iff _ _ _).mp hur).2⟩
              have hne : r.val ≠ p.1.val := fun h ↦ hrp (Fin.ext h)
              have := ((upperRight_iff _ _ _).mp hur).1; dsimp; omega
            rw [ite_eq_left hur']
        · rw [ite_eq_right hur]
          have hnot : ¬ upperRight p ⟨r.val + 1, by omega⟩ c := fun h' ↦ by
            have h'' := (upperRight_iff _ _ _).mp h'
            exact hur ((upperRight_iff _ _ _).mpr ⟨le_trans (by dsimp; omega) h''.1, h''.2⟩)
          rw [ite_eq_right hnot]
      have hq_mem : (r, c) ∈ Q.crossings ↔
          ((r, c) = p ∧ p ∉ D.crossings) ∨ ((r, c) ≠ p ∧ (r, c) ∈ D.crossings) := by
        simp only [Q, crossings_toggleCross]
        by_cases hmem : p ∈ D.crossings
        · rw [ite_eq_left hmem, Finset.mem_erase, and_comm]; tauto
        · rw [ite_eq_right hmem, Finset.mem_insert]; tauto
      by_cases hrc : r.val + c.val + 1 < n
      · have hleft0 : Q.leftWire r c =
            if upperRight p r c then
              if c = p.2 then D.leftWire r c else Equiv.swap a b (D.leftWire r c)
            else D.leftWire r c := hleft (by omega)
        have hleft_swap : upperRight p r c → (r, c) ≠ p →
            Q.leftWire r c = Equiv.swap a b (D.leftWire r c) := by
          intro hur hne
          rw [hleft0, ite_eq_left hur]
          split_ifs with hcp
          · have hrlt : r.val < p.1.val := by
              have h1 := ((upperRight_iff _ _ _).mp hur).1
              have hneq : r ≠ p.1 := fun h ↦ hne (Prod.ext h hcp)
              have : r.val ≠ p.1.val := fun h ↦ hneq (Fin.ext h)
              omega
            have hnot := hno'.1 r hrlt
            rw [hcp]
            exact (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2).symm
          · rfl
        have hbot_swap : upperRight p r c → (r, c) ≠ p →
            Q.botWire r c = Equiv.swap a b (D.botWire r c) := by
          intro hur hne
          rw [hbot_lt hrc, ite_eq_left hur]
          split_ifs with hrp
          · have hclt : p.2.val < c.val := by
              have h1 := ((upperRight_iff _ _ _).mp hur).2
              have hneq : c ≠ p.2 := fun h ↦ hne (Prod.ext hrp h)
              have : p.2.val ≠ c.val := fun h ↦ hneq (Fin.ext h.symm)
              omega
            have hnot := hno'.2 c hclt (hrp ▸ hrc)
            rw [hrp]
            exact (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2).symm
          · rfl
        by_cases heq_p : (r, c) = p
        · subst heq_p
          have hur : upperRight (r, c) r c := (upperRight_iff _ _ _).mpr ⟨le_rfl, le_rfl⟩
          have hl : Q.leftWire r c = a := by rw [hleft0, ite_eq_left hur, ite_eq_left rfl]
          have hb : Q.botWire r c = b := by rw [hbot_lt hrc, ite_eq_left hur, ite_eq_left rfl]
          by_cases hmem : (r, c) ∈ D.crossings
          · have hq_not : (r, c) ∉ Q.crossings := by rw [hq_mem]; tauto
            simp_rw [ite_eq_left hur]
            rw [Q.topWire_of_notMem hq_not, Q.rightWire_of_notMem hrc hq_not,
              D.topWire_of_mem hmem, D.rightWire_of_mem hmem, hl, hb]
            exact ⟨fun _ ↦ (Equiv.swap_apply_right a b).symm,
              fun _ ↦ (Equiv.swap_apply_left a b).symm⟩
          · have hq_in : (r, c) ∈ Q.crossings := by rw [hq_mem]; tauto
            simp_rw [ite_eq_left hur]
            rw [Q.topWire_of_mem hq_in, Q.rightWire_of_mem hq_in,
              D.topWire_of_notMem hmem, D.rightWire_of_notMem hrc hmem, hl, hb]
            exact ⟨fun _ ↦ (Equiv.swap_apply_left a b).symm,
              fun _ ↦ (Equiv.swap_apply_right a b).symm⟩
        · have hmem_eq : (r, c) ∈ Q.crossings ↔ (r, c) ∈ D.crossings := by rw [hq_mem]; tauto
          by_cases hur : upperRight p r c
          · simp_rw [ite_eq_left hur]
            by_cases hmem : (r, c) ∈ D.crossings
            · have hq_in := hmem_eq.mpr hmem
              rw [Q.topWire_of_mem hq_in, Q.rightWire_of_mem hq_in, D.topWire_of_mem hmem,
                D.rightWire_of_mem hmem, hbot_swap hur heq_p, hleft_swap hur heq_p]
              exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
            · have hq_not : (r, c) ∉ Q.crossings := fun h ↦ hmem (hmem_eq.mp h)
              rw [Q.topWire_of_notMem hq_not, Q.rightWire_of_notMem hrc hq_not,
                D.topWire_of_notMem hmem, D.rightWire_of_notMem hrc hmem,
                hleft_swap hur heq_p, hbot_swap hur heq_p]
              exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
          · simp_rw [ite_eq_right hur]
            have hql_eq : Q.leftWire r c = D.leftWire r c := by rw [hleft0, ite_eq_right hur]
            have hqb_eq : Q.botWire r c = D.botWire r c := by rw [hbot_lt hrc, ite_eq_right hur]
            by_cases hmem : (r, c) ∈ D.crossings
            · have hq_in := hmem_eq.mpr hmem
              rw [Q.topWire_of_mem hq_in, Q.rightWire_of_mem hq_in, D.topWire_of_mem hmem,
                D.rightWire_of_mem hmem, hql_eq, hqb_eq]
              exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
            · have hq_not : (r, c) ∉ Q.crossings := fun h ↦ hmem (hmem_eq.mp h)
              rw [Q.topWire_of_notMem hq_not, Q.rightWire_of_notMem hrc hq_not,
                D.topWire_of_notMem hmem, D.rightWire_of_notMem hrc hmem, hql_eq, hqb_eq]
              exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · refine ⟨fun hrc0 ↦ ?_, fun hrc1 ↦ absurd hrc1 hrc⟩
        have hne_p : (r, c) ≠ p := fun h ↦ by subst h; exact hrc hp
        have hq_not : (r, c) ∉ Q.crossings := fun h ↦ by
          have hup := Q.mem_upper _ h; dsimp at hup; omega
        have hd_not : (r, c) ∉ D.crossings := fun h ↦ by
          have hup := D.mem_upper _ h; dsimp at hup; omega
        rw [Q.topWire_of_notMem hq_not, D.topWire_of_notMem hd_not]
        by_cases hur : upperRight p r c
        · have hl : Q.leftWire r c = Equiv.swap a b (D.leftWire r c) := by
            rw [hleft hrc0, ite_eq_left hur]
            split_ifs with hcp
            · have hrlt : r.val < p.1.val := by
                have h1 := ((upperRight_iff _ _ _).mp hur).1
                have hneq : r ≠ p.1 := fun h ↦ hne_p (Prod.ext h hcp)
                have : r.val ≠ p.1.val := fun h ↦ hneq (Fin.ext h)
                omega
              have hnot := hno'.1 r hrlt
              rw [hcp]
              exact (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2).symm
            · rfl
          rw [ite_eq_left hur, hl]
        · rw [ite_eq_right hur, hleft hrc0, ite_eq_right hur]
  exact fun r c ↦ hmain (c.val + (n - 1 - r.val)) r c rfl

theorem noEntryBoundary_of_bump {n : ℕ} (D : PipeDream n) (p : Fin n × Fin n)
    (hp : p.1.val + p.2.val + 1 < n) (hbump : p ∉ D.crossings) :
    NoEntryBoundary D p := by
  have hnb : ¬ isCross D (p.1.val, p.2.val) := fun h ↦ by
    rcases (isCross_iff D _).mp h with ⟨_, _, hm⟩; exact hbump hm
  set a_lbl := westPipe D p.1.val p.2.val
  set b_lbl := southPipe D p.1.val p.2.val
  have hp_lt : p.1.val + p.2.val < n := Nat.lt_of_succ_lt hp
  have hwa : (D.wirePerm : Equiv.Perm ℕ) (D.leftWire p.1 p.2).val = a_lbl :=
    (westPipe_eq_wirePerm_leftWire D hp_lt).symm
  have hsb : (D.wirePerm : Equiv.Perm ℕ) (D.botWire p.1 p.2).val = b_lbl :=
    (southPipe_eq_wirePerm_botWire D hp).symm
  have hb_prop := enterCol_lt_of_bump hnb
  dsimp only at hb_prop
  have ha_inv : p.1.val ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a_lbl := hb_prop.1
  have hb_inv : p.1.val < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b_lbl := hb_prop.2.1
  have h_ent_a : enterCol D a_lbl p.1.val = p.2.val := hb_prop.2.2.1.symm
  have h_exit_b : exitCol D b_lbl p.1.val = p.2.val := hb_prop.2.2.2.1.symm
  refine (noEntryBoundary_iff D p).mpr
    ⟨fun r hr ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun c hc hrc ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hw : westPipe D r.val p.2.val = a_lbl := by
      rw [westPipe_eq_wirePerm_leftWire D (by omega), h, hwa]
    have hlt := col_le_of_westPipe_eq_of_southPipe_eq D hw
      (southPipe_exitCol (lt_of_lt_of_le hr ha_inv))
    have hle := enterCol_antitone D (r₁ := r.val + 1) (r₂ := p.1.val) hr ha_inv
    rw [enterCol_succ D (lt_of_lt_of_le hr ha_inv), h_ent_a] at hle
    exact absurd hlt (not_lt.mpr hle)
  · have hw : westPipe D r.val p.2.val = b_lbl := by
      rw [westPipe_eq_wirePerm_leftWire D (by omega), h, hsb]
    have hlt := col_le_of_westPipe_eq_of_southPipe_eq D hw (southPipe_exitCol (hr.trans hb_inv))
    have hle := enterCol_antitone D (r₁ := r.val + 1) (r₂ := p.1.val) hr hb_inv.le
    rw [enterCol_succ D (hr.trans hb_inv)] at hle
    have hlex := exitCol_le_enterCol hb_inv
    rw [h_exit_b] at hlex
    exact absurd hlt (not_lt.mpr (hlex.trans hle))
  · have hs : southPipe D p.1.val c.val = a_lbl := by
      rw [southPipe_eq_wirePerm_botWire D hrc, h, hwa]
    have hinv_a : p.1.val < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a_lbl :=
      (exists_southPipe_iff D p.1.val a_lbl).mp ⟨c.val, hs⟩
    have hc_eq := eq_exitCol_of_southPipe_eq hs
    have hle := exitCol_le_enterCol hinv_a
    rw [h_ent_a, ← hc_eq] at hle
    omega
  · have hs : southPipe D p.1.val c.val = b_lbl := by
      rw [southPipe_eq_wirePerm_botWire D hrc, h, hsb]
    have hc_eq := eq_exitCol_of_southPipe_eq hs
    rw [h_exit_b] at hc_eq
    omega

theorem noEntryBoundary_of_cross {n : ℕ} (D : PipeDream n) (q : Fin n × Fin n)
    (hq : q ∈ D.crossings) :
    NoEntryBoundary D q := by
  have hrc := D.mem_upper q hq
  have hqc : isCross D (q.1.val, q.2.val) := (isCross_iff D _).mpr ⟨q.1.isLt, q.2.isLt, hq⟩
  set a_lbl := westPipe D q.1.val q.2.val
  set b_lbl := southPipe D q.1.val q.2.val
  have hqc_lt : q.1.val + q.2.val < n := Nat.lt_of_succ_lt hrc
  have hwa : (D.wirePerm : Equiv.Perm ℕ) (D.leftWire q.1 q.2).val = a_lbl :=
    (westPipe_eq_wirePerm_leftWire D hqc_lt).symm
  have hsb : (D.wirePerm : Equiv.Perm ℕ) (D.botWire q.1 q.2).val = b_lbl :=
    (southPipe_eq_wirePerm_botWire D hrc).symm
  have hnq_b : northPipe D q.1.val q.2.val = b_lbl := northPipe_eq_southPipe_of_isCross hqc
  have heq_a : eastPipe D q.1.val q.2.val = a_lbl := eastPipe_eq_westPipe_of_isCross hqc
  have h_ent_b : enterCol D b_lbl q.1.val = q.2.val := (eq_enterCol_of_northPipe_eq hnq_b).symm
  have h_exit_b : exitCol D b_lbl q.1.val = q.2.val := (eq_exitCol_of_southPipe_eq rfl).symm
  have hb_inv : q.1.val < ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b_lbl :=
    (exists_southPipe_iff D q.1.val b_lbl).mp ⟨q.2.val, rfl⟩
  have ha_inv : q.1.val ≤ ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a_lbl := by
    obtain ⟨c', _, hc'⟩ := westPipe_eq_northPipe_right D q.1.val q.2.val
    exact (exists_northPipe_iff D q.1.val a_lbl).mp ⟨c', hc'⟩
  refine (noEntryBoundary_iff D q).mpr
    ⟨fun r hr ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun c hc hrc' ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have hw : westPipe D r.val q.2.val = a_lbl := by
      rw [westPipe_eq_wirePerm_leftWire D (by omega), h, hwa]
    have hlt := col_le_of_westPipe_eq_of_southPipe_eq D hw
      (southPipe_exitCol (lt_of_lt_of_le hr ha_inv))
    have hle := enterCol_antitone D (r₁ := r.val + 1) (r₂ := q.1.val) hr ha_inv
    rw [enterCol_succ D (lt_of_lt_of_le hr ha_inv)] at hle
    have hlt_a := col_lt_of_eastPipe_eq_of_northPipe_eq D heq_a (northPipe_enterCol ha_inv)
    have : q.2.val < exitCol D a_lbl r.val := lt_of_lt_of_le hlt_a hle
    exact absurd hlt (not_lt.mpr this.le)
  · have hw : westPipe D r.val q.2.val = b_lbl := by
      rw [westPipe_eq_wirePerm_leftWire D (by omega), h, hsb]
    have hlt := col_le_of_westPipe_eq_of_southPipe_eq D hw (southPipe_exitCol (hr.trans hb_inv))
    have hle := enterCol_antitone D (r₁ := r.val + 1) (r₂ := q.1.val) hr hb_inv.le
    rw [enterCol_succ D (hr.trans hb_inv), h_ent_b] at hle
    exact absurd hlt (not_lt.mpr hle)
  · have hs : southPipe D q.1.val c.val = a_lbl := by
      rw [southPipe_eq_wirePerm_botWire D hrc', h, hwa]
    have hlt_a := (exists_southPipe_iff D q.1.val a_lbl).mp ⟨c.val, hs⟩
    have hex := eq_exitCol_of_southPipe_eq hs
    have hle := col_le_of_eastPipe_eq_of_southPipe_eq D heq_a (southPipe_exitCol hlt_a)
    omega
  · have hs : southPipe D q.1.val c.val = b_lbl := by
      rw [southPipe_eq_wirePerm_botWire D hrc', h, hsb]
    have hc_eq := eq_exitCol_of_southPipe_eq hs
    rw [h_exit_b] at hc_eq
    omega

theorem wirePerm_of_topWire_eq {n : ℕ} {D Q : PipeDream n}
    (htop : ∀ hn : 0 < n, ∀ c : Fin n, Q.topWire ⟨0, hn⟩ c = D.topWire ⟨0, hn⟩ c) :
    Q.wirePerm = D.wirePerm := by
  have hinv_eq : Q.wirePerm⁻¹ = D.wirePerm⁻¹ := by
    ext z
    by_cases hz : z < n
    · have hn : 0 < n := by omega
      have h_top_inv : ∀ D' : PipeDream n, ∀ y : Fin n,
          (((D'.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) y.val) = (D'.topWire ⟨0, hn⟩ y).val := by
        intro D' y
        apply (D'.wirePerm : Equiv.Perm ℕ).injective
        rw [perm_apply_inv_self'', ← northPipe_eq_wirePerm_topWire D' (by omega), northPipe_zero]
      rw [h_top_inv Q ⟨z, hz⟩, h_top_inv D ⟨z, hz⟩, htop hn ⟨z, hz⟩]
    · have hz_not : n ≤ z := not_lt.mp hz
      rw [(inv_mem Q.wirePerm_mem_symmSubgroup) z hz_not,
        (inv_mem D.wirePerm_mem_symmSubgroup) z hz_not]
  rw [← inv_inv Q.wirePerm, ← inv_inv D.wirePerm, hinv_eq]

theorem wirePerm_of_topWire_swap {n : ℕ} {D Q : PipeDream n}
    {p : Fin n × Fin n} (hp : p.1.val + p.2.val + 1 < n)
    (htop : ∀ hn : 0 < n, ∀ c : Fin n,
      Q.topWire ⟨0, hn⟩ c =
        Equiv.swap (D.leftWire p.1 p.2) (D.botWire p.1 p.2) (D.topWire ⟨0, hn⟩ c)) :
    Q.wirePerm =
      swapPerm (westPipe D p.1.val p.2.val) (southPipe D p.1.val p.2.val) * D.wirePerm := by
  set a := westPipe D p.1.val p.2.val
  set b := southPipe D p.1.val p.2.val
  set a' := D.leftWire p.1 p.2
  set b' := D.botWire p.1 p.2
  have hp_lt : p.1.val + p.2.val < n := Nat.lt_of_succ_lt hp
  have hwa : (D.wirePerm : Equiv.Perm ℕ) a'.val = a :=
    (westPipe_eq_wirePerm_leftWire D hp_lt).symm
  have hsb : (D.wirePerm : Equiv.Perm ℕ) b'.val = b :=
    (southPipe_eq_wirePerm_botWire D hp).symm
  have ha_n : a < n := (westPipe_lt_iff D p.1.val p.2.val).mpr (by omega)
  have hb_n : b < n := (southPipe_lt_iff D p.1.val p.2.val).mpr hp
  have hn_or_z : ∀ x : ℕ, x < n → ∃ hn : 0 < n, True := fun x hx ↦ ⟨by omega, trivial⟩
  have h_top_inv : ∀ hn : 0 < n, ∀ D' : PipeDream n, ∀ y : Fin n,
      (((D'.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) y.val) = (D'.topWire ⟨0, hn⟩ y).val := by
    intro hn D' y
    apply (D'.wirePerm : Equiv.Perm ℕ).injective
    rw [perm_apply_inv_self'', ← northPipe_eq_wirePerm_topWire D' (by omega), northPipe_zero]
  have hq_inv : ∀ hn : 0 < n, ∀ y : Fin n,
      ((Q.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) y.val =
        Equiv.swap a'.val b'.val (((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) y.val) := by
    intro hn y
    rw [h_top_inv hn Q y, htop hn y, h_top_inv hn D y]
    rcases eq_or_ne (D.topWire ⟨0, hn⟩ y) a' with h | h
    · rw [h, Equiv.swap_apply_left]; simp
    · rcases eq_or_ne (D.topWire ⟨0, hn⟩ y) b' with h' | h'
      · rw [h', Equiv.swap_apply_right]; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h h', Equiv.swap_apply_of_ne_of_ne
          (fun heq ↦ h (Fin.ext heq)) (fun heq ↦ h' (Fin.ext heq))]
  have ha'_inv : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a = a'.val := by
    rw [← hwa, perm_inv_apply_self'']
  have hb'_inv : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b = b'.val := by
    rw [← hsb, perm_inv_apply_self'']
  have hinv_eq : Q.wirePerm⁻¹ = D.wirePerm⁻¹ * swapPerm a b := by
    ext z
    rw [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, coe_swapPerm]
    by_cases hz : z < n
    · have hn : 0 < n := by omega
      rw [hq_inv hn ⟨z, hz⟩]
      rcases eq_or_ne z a with rfl | hza
      · rw [ha'_inv, Equiv.swap_apply_left, Equiv.swap_apply_left, hb'_inv]
      · rcases eq_or_ne z b with rfl | hzb
        · rw [hb'_inv, Equiv.swap_apply_right, Equiv.swap_apply_right, ha'_inv]
        · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
          have hne_a' : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) z ≠ a'.val := fun h ↦
            hza ((D.wirePerm⁻¹ : SymmInf).1.injective (h.trans ha'_inv.symm))
          have hne_b' : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) z ≠ b'.val := fun h ↦
            hzb ((D.wirePerm⁻¹ : SymmInf).1.injective (h.trans hb'_inv.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hne_a' hne_b']
    · have hz_not : n ≤ z := not_lt.mp hz
      rw [(inv_mem Q.wirePerm_mem_symmSubgroup) z hz_not,
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
        (inv_mem D.wirePerm_mem_symmSubgroup) z hz_not]
  have hmul := congrArg Inv.inv hinv_eq
  rw [inv_inv, mul_inv_rev, inv_inv, swapPerm_inv] at hmul
  exact hmul

private theorem coxeterLength_lt_coxeterLength_swapPerm_mul {a b : ℕ} (hab : a < b)
    (w : SymmInf) (hinv : ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) a <
      ((w⁻¹ : SymmInf) : Equiv.Perm ℕ) b) :
    coxeterLength w < coxeterLength (swapPerm a b * w) := by
  rw [← coxeterLength_inv w, ← coxeterLength_inv (swapPerm a b * w), mul_inv_rev, swapPerm_inv]
  set σ := w⁻¹
  set σ' := σ * swapPerm a b
  rw [coxeterLength_def, coxeterLength_def]
  have hab_mem : (a, b) ∈ inversionFinset σ' := by
    rw [mem_inversionFinset_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Function.comp_apply, coe_swapPerm, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ⟨hab, hinv⟩
  let g : ℕ × ℕ → ℕ × ℕ := fun p ↦
    if p.1 = a ∧ p.2 < b then (a, p.2)
    else if a < p.1 ∧ p.2 = b then (p.1, b)
    else (Equiv.swap a b p.1, Equiv.swap a b p.2)
  have hg_mem : ∀ p ∈ inversionFinset σ, g p ∈ (inversionFinset σ').erase (a, b) := by
    intro p hp
    rcases mem_inversionFinset_iff.mp hp with ⟨hlt, hgt⟩
    simp only [Finset.mem_erase, mem_inversionFinset_iff, Subgroup.coe_mul, Equiv.Perm.coe_mul,
      Function.comp_apply, coe_swapPerm, ne_eq, σ', g]
    split_ifs with h1 h2
    · refine ⟨by simp [Prod.ext_iff]; omega, h1.1 ▸ hlt, ?_⟩
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      rw [h1.1] at hgt
      exact hgt.trans hinv
    · refine ⟨by simp [Prod.ext_iff]; omega, h2.2 ▸ hlt, ?_⟩
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      rw [h2.2] at hgt
      exact hinv.trans hgt
    · have hne1 : ¬ (p.1 = a ∧ p.2 = b) := fun h ↦ by
        rw [h.1, h.2] at hgt; exact absurd hgt (not_lt.mpr hinv.le)
      have hp1_a : p.1 = a → b < p.2 := fun h ↦ by
        have : ¬ p.2 < b := fun h' ↦ h1 ⟨h, h'⟩
        have : p.2 ≠ b := fun h' ↦ hne1 ⟨h, h'⟩
        omega
      have hp2_b : p.2 = b → p.1 < a := fun h ↦ by
        have : ¬ a < p.1 := fun h' ↦ h2 ⟨h', h⟩
        have : p.1 ≠ a := fun h' ↦ hne1 ⟨h', h⟩
        omega
      by_cases ha1 : p.1 = a
      · have hbp2 := hp1_a ha1
        rw [ha1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) hbp2.ne']
        refine ⟨by simp [Prod.ext_iff]; omega, hbp2, ?_⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) hbp2.ne']
        rwa [← ha1]
      · by_cases hb1 : p.1 = b
        · have hbp2 : b < p.2 := hb1 ▸ hlt
          rw [hb1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) hbp2.ne']
          refine ⟨by simp [Prod.ext_iff]; omega, hab.trans hbp2, ?_⟩
          rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by omega) hbp2.ne']
          rwa [← hb1]
        · rw [Equiv.swap_apply_of_ne_of_ne ha1 hb1]
          by_cases ha2 : p.2 = a
          · have hp1a : p.1 < a := ha2 ▸ hlt
            rw [ha2, Equiv.swap_apply_left]
            refine ⟨by simp [Prod.ext_iff]; omega, hp1a.trans hab, ?_⟩
            rw [Equiv.swap_apply_of_ne_of_ne ha1 hb1, Equiv.swap_apply_right]
            rwa [← ha2]
          · by_cases hb2 : p.2 = b
            · have hp1a := hp2_b hb2
              rw [hb2, Equiv.swap_apply_right]
              refine ⟨by simp [Prod.ext_iff]; omega, hp1a, ?_⟩
              rw [Equiv.swap_apply_of_ne_of_ne ha1 hb1, Equiv.swap_apply_left]
              rwa [← hb2]
            · rw [Equiv.swap_apply_of_ne_of_ne ha2 hb2]
              refine ⟨fun h ↦ ha1 (Prod.mk.inj h).1, hlt, ?_⟩
              rw [Equiv.swap_apply_of_ne_of_ne ha1 hb1, Equiv.swap_apply_of_ne_of_ne ha2 hb2]
              exact hgt
  have hg_not_zone1 : ∀ r ∈ inversionFinset σ,
      ¬ (r.1 = a ∧ r.2 < b) → ¬ (a < r.1 ∧ r.2 = b) →
      ¬ ((g r).1 = a ∧ (g r).2 < b) ∧ ¬ (a < (g r).1 ∧ (g r).2 = b) := by
    intro r hr hnr1 hnr2
    rcases mem_inversionFinset_iff.mp hr with ⟨hlt, hgt⟩
    have hne : ¬ (r.1 = a ∧ r.2 = b) := fun h ↦ by
      rw [h.1, h.2] at hgt; exact absurd hgt (not_lt.mpr hinv.le)
    simp only [g, ite_eq_right hnr1, ite_eq_right hnr2]
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    constructor
    · rintro ⟨h1, h2⟩
      split_ifs at h1 h2 <;> omega
    · rintro ⟨h1, h2⟩
      split_ifs at h1 h2 <;> omega
  have hg_inj : Set.InjOn g (inversionFinset σ) := by
    intro p hp q hq heq
    by_cases hp1 : p.1 = a ∧ p.2 < b
    · have hp_g : g p = (a, p.2) := by simp only [g, ite_eq_left hp1]
      by_cases hq1 : q.1 = a ∧ q.2 < b
      · have hq_g : g q = (a, q.2) := by simp only [g, ite_eq_left hq1]
        rw [hp_g, hq_g, Prod.mk.injEq] at heq
        exact Prod.ext (hp1.1.trans hq1.1.symm) heq.2
      · by_cases hq2 : a < q.1 ∧ q.2 = b
        · have hq_g : g q = (q.1, b) := by simp only [g, ite_eq_right hq1, ite_eq_left hq2]
          rw [hp_g, hq_g, Prod.mk.injEq] at heq; omega
        · exfalso
          have := (hg_not_zone1 q hq hq1 hq2).1
          rw [← heq, hp_g] at this
          exact this ⟨rfl, hp1.2⟩
    · by_cases hp2 : a < p.1 ∧ p.2 = b
      · have hp_g : g p = (p.1, b) := by simp only [g, ite_eq_right hp1, ite_eq_left hp2]
        by_cases hq1 : q.1 = a ∧ q.2 < b
        · have hq_g : g q = (a, q.2) := by simp only [g, ite_eq_left hq1]
          rw [hp_g, hq_g, Prod.mk.injEq] at heq; omega
        · by_cases hq2 : a < q.1 ∧ q.2 = b
          · have hq_g : g q = (q.1, b) := by simp only [g, ite_eq_right hq1, ite_eq_left hq2]
            rw [hp_g, hq_g, Prod.mk.injEq] at heq
            exact Prod.ext heq.1 (hp2.2.trans hq2.2.symm)
          · exfalso
            have := (hg_not_zone1 q hq hq1 hq2).2
            rw [← heq, hp_g] at this
            exact this ⟨hp2.1, rfl⟩
      · have hp_g : g p = (Equiv.swap a b p.1, Equiv.swap a b p.2) := by
          simp only [g, ite_eq_right hp1, ite_eq_right hp2]
        by_cases hq1 : q.1 = a ∧ q.2 < b
        · exfalso
          have := (hg_not_zone1 p hp hp1 hp2).1
          have hq_g : g q = (a, q.2) := by simp only [g, ite_eq_left hq1]
          rw [heq, hq_g] at this
          exact this ⟨rfl, hq1.2⟩
        · by_cases hq2 : a < q.1 ∧ q.2 = b
          · exfalso
            have := (hg_not_zone1 p hp hp1 hp2).2
            have hq_g : g q = (q.1, b) := by simp only [g, ite_eq_right hq1, ite_eq_left hq2]
            rw [heq, hq_g] at this
            exact this ⟨hq2.1, rfl⟩
          · have hq_g : g q = (Equiv.swap a b q.1, Equiv.swap a b q.2) := by
              simp only [g, ite_eq_right hq1, ite_eq_right hq2]
            rw [hp_g, hq_g, Prod.mk.injEq] at heq
            exact Prod.ext ((Equiv.swap a b).injective heq.1) ((Equiv.swap a b).injective heq.2)
  have hcard_le : (inversionFinset σ).card ≤ ((inversionFinset σ').erase (a, b)).card :=
    Finset.card_le_card_of_injOn g hg_mem hg_inj
  rw [Finset.card_erase_of_mem hab_mem] at hcard_le
  have hpos : 0 < (inversionFinset σ').card := Finset.card_pos.mpr ⟨(a, b), hab_mem⟩
  omega

end ToggleCrossBoundary

section InsertAndErase

/-- Erases a crossing at `p` (when `isCross D p`); otherwise returns `D`. -/
noncomputable def eraseCross {n : ℕ} (D : PipeDream n) (p : ℕ × ℕ) : PipeDream n :=
  @dite _ (isCross D p) (Classical.propDecidable _)
    (fun h ↦ toggleCross D
      (⟨p.1, by rcases (isCross_iff D p).mp h with ⟨hr, _⟩; exact hr⟩,
       ⟨p.2, by rcases (isCross_iff D p).mp h with ⟨_, hc, _⟩; exact hc⟩)
      (isCross_lt_upper h))
    (fun _ ↦ D)

theorem eraseCross_eq_toggleCross {n : ℕ} (D : PipeDream n) {p : ℕ × ℕ} (hc : isCross D p) :
    eraseCross D p = toggleCross D
      (⟨p.1, by rcases (isCross_iff D p).mp hc with ⟨hr, _⟩; exact hr⟩,
       ⟨p.2, by rcases (isCross_iff D p).mp hc with ⟨_, hc', _⟩; exact hc'⟩)
      (isCross_lt_upper hc) := by
  rw [eraseCross, dite_eq_left hc]

theorem insertCross_spec {n : ℕ} {D : PipeDream n} (hred : D.IsReduced) {p : ℕ × ℕ}
    (hbump : ¬ isCross D p) (hlt_upper : p.1 + p.2 + 1 < n)
    (hlt_lbl : westPipe D p.1 p.2 < southPipe D p.1 p.2)
    (hinv_lt : ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (westPipe D p.1 p.2) <
      ((D.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) (southPipe D p.1 p.2)) :
    let Q := insertCross D p
    let a := westPipe D p.1 p.2
    let b := southPipe D p.1 p.2
    Q.IsReduced ∧
    Q.wirePerm = swapPerm a b * D.wirePerm ∧
    BruhatCover D.wirePerm Q.wirePerm ∧
    Q.crossings = insert (⟨p.1, by omega⟩, ⟨p.2, by omega⟩) D.crossings ∧
    isCross Q p ∧
    westPipe Q p.1 p.2 = b ∧
    southPipe Q p.1 p.2 = a := by
  intro Q a b
  set p₀ : Fin n × Fin n := (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  have hp_not : p₀ ∉ D.crossings := fun h ↦
    hbump ((isCross_iff D p).mpr ⟨p₀.1.isLt, p₀.2.isLt, h⟩)
  have hq_eq : Q = toggleCross D p₀ hlt_upper := insertCross_eq_toggleCross D hbump hlt_upper
  have hq_cross : Q.crossings = insert p₀ D.crossings := by
    rw [hq_eq, crossings_toggleCross, ite_eq_right hp_not]
  have hno := noEntryBoundary_of_bump D p₀ hlt_upper hp_not
  have hwire := toggleCross_wireExit D p₀ hlt_upper hno
  set a' := D.leftWire p₀.1 p₀.2
  set b' := D.botWire p₀.1 p₀.2
  have hwa : (D.wirePerm : Equiv.Perm ℕ) a'.val = a :=
    (westPipe_eq_wirePerm_leftWire D (by omega)).symm
  have hsb : (D.wirePerm : Equiv.Perm ℕ) b'.val = b :=
    (southPipe_eq_wirePerm_botWire D hlt_upper).symm
  have htop0 : ∀ hn : 0 < n, ∀ c : Fin n,
      (toggleCross D p₀ hlt_upper).topWire ⟨0, hn⟩ c =
        Equiv.swap a' b' (D.topWire ⟨0, hn⟩ c) := by
    intro hn c
    rw [(hwire ⟨0, hn⟩ c).1 (by dsimp; omega)]
    split_ifs with hur
    · rfl
    · have hlt_c : c.val < p.2 := by
        by_contra! hle
        exact hur ((upperRight_iff p₀ ⟨0, hn⟩ c).mpr ⟨Nat.zero_le _, hle⟩)
      have hne_a' : D.topWire ⟨0, hn⟩ c ≠ a' := fun h ↦ by
        have := congrArg (fun x : Fin n ↦ (D.wirePerm : Equiv.Perm ℕ) x.val) h
        rw [hwa, ← northPipe_eq_wirePerm_topWire D (by omega), northPipe_zero] at this
        have ha_col : p.2 ≤ a := by
          have hb_prop := enterCol_lt_of_bump hbump
          have := enterCol_antitone D (Nat.zero_le p.1) hb_prop.1
          rw [enterCol_zero, ← hb_prop.2.2.1] at this
          exact this
        omega
      have hne_b' : D.topWire ⟨0, hn⟩ c ≠ b' := fun h ↦ by
        have := congrArg (fun x : Fin n ↦ (D.wirePerm : Equiv.Perm ℕ) x.val) h
        rw [hsb, ← northPipe_eq_wirePerm_topWire D (by omega), northPipe_zero] at this
        have hb_col : p.2 ≤ b := by
          have hb_prop := enterCol_lt_of_bump hbump
          have := enterCol_antitone D (Nat.zero_le p.1) hb_prop.2.1.le
          rw [enterCol_zero] at this
          have := exitCol_le_enterCol hb_prop.2.1
          omega
        omega
      exact (Equiv.swap_apply_of_ne_of_ne hne_a' hne_b').symm
  have hperm : Q.wirePerm = swapPerm a b * D.wirePerm := by
    have h0 := wirePerm_of_topWire_swap hlt_upper htop0
    rwa [← hq_eq] at h0
  have hlen_lt := coxeterLength_lt_coxeterLength_swapPerm_mul hlt_lbl D.wirePerm hinv_lt
  have hcard_q : Q.crossings.card = D.crossings.card + 1 := by
    rw [hq_cross, Finset.card_insert_of_notMem hp_not]
  have hcard_d : D.crossings.card = coxeterLength D.wirePerm :=
    (D.isReduced_iff_card_eq_coxeterLength).mp hred
  have hlen_le : coxeterLength Q.wirePerm ≤ Q.crossings.card := Q.coxeterLength_wirePerm_le_card
  have hlen_eq : coxeterLength Q.wirePerm = Q.crossings.card := by
    have hlen_lt' : coxeterLength D.wirePerm < coxeterLength Q.wirePerm := by
      rw [hperm]; exact hlen_lt
    omega
  have hred_q : Q.IsReduced := (Q.isReduced_iff_card_eq_coxeterLength).mpr hlen_eq.symm
  have hcov : BruhatCover D.wirePerm Q.wirePerm :=
    (bruhatCover_def _ _).mpr ⟨a, b, hlt_lbl, hperm, by rw [hlen_eq, hcard_q, hcard_d]⟩
  have hq_cross_p : isCross Q p := (isCross_iff Q p).mpr
    ⟨p₀.1.isLt, p₀.2.isLt, by rw [hq_cross]; exact Finset.mem_insert_self _ _⟩
  have hqp_left : Q.leftWire p₀.1 p₀.2 = a' := by
    rcases Nat.eq_zero_or_pos p₀.2.val with hc0 | hcpos
    · have hn : 0 < n := p₀.2.pos
      have hc_eq : p₀.2 = ⟨0, hn⟩ := Fin.ext hc0
      have hdl : D.leftWire p₀.1 p₀.2 = p₀.1 := by rw [hc_eq, D.leftWire_zero p₀.1 hn]
      rw [hc_eq, Q.leftWire_zero p₀.1 hn, ← hdl]
    · have hce : p₀.2 = ⟨(p₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hce, Q.leftWire_succ p₀.1 (by omega), hq_eq,
        (hwire p₀.1 ⟨p₀.2.val - 1, by omega⟩).2 (by dsimp [p₀]; omega)]
      have hnot : ¬ upperRight p₀ p₀.1 ⟨p₀.2.val - 1, by omega⟩ := fun h ↦ by
        have := ((upperRight_iff _ _ _).mp h).2; dsimp at this; omega
      rw [ite_eq_right hnot, ← D.leftWire_succ p₀.1 (by omega), ← hce]
  have hqp_bot : Q.botWire p₀.1 p₀.2 = b' := by
    have hp1_lt : p₀.1.val + 1 < n := by dsimp [p₀]; omega
    rw [Q.botWire_of_lt hlt_upper, hq_eq,
      (hwire ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2).1 (by dsimp [p₀]; omega)]
    have hnot : ¬ upperRight p₀ ⟨p₀.1.val + 1, hp1_lt⟩ p₀.2 := fun h ↦ by
      have := ((upperRight_iff _ _ _).mp h).1; dsimp at this; omega
    rw [ite_eq_right hnot, ← D.botWire_of_lt hlt_upper]
  have hq_west : westPipe Q p.1 p.2 = b := by
    rw [westPipe_eq_wirePerm_leftWire Q (by omega), hqp_left, hperm, Subgroup.coe_mul,
      Equiv.Perm.coe_mul, Function.comp_apply, hwa, coe_swapPerm, Equiv.swap_apply_left]
  have hq_south : southPipe Q p.1 p.2 = a := by
    rw [southPipe_eq_wirePerm_botWire Q hlt_upper, hqp_bot, hperm, Subgroup.coe_mul,
      Equiv.Perm.coe_mul, Function.comp_apply, hsb, coe_swapPerm, Equiv.swap_apply_right]
  exact ⟨hred_q, hperm, hcov, hq_cross, hq_cross_p, hq_west, hq_south⟩

theorem eraseCross_spec {n : ℕ} {R : PipeDream n} (hred : R.IsReduced) {q : ℕ × ℕ}
    (hq : isCross R q)
    (hlen :
      coxeterLength (swapPerm (westPipe R q.1 q.2) (southPipe R q.1 q.2) * R.wirePerm) + 1 =
        coxeterLength R.wirePerm) :
    let P := eraseCross R q
    let a := southPipe R q.1 q.2
    let b := westPipe R q.1 q.2
    P.IsReduced ∧
    P.wirePerm = swapPerm a b * R.wirePerm ∧
    BruhatCover P.wirePerm R.wirePerm ∧
    ¬ isCross P q ∧
    P.crossings = R.crossings.erase
      (⟨q.1, by rcases (isCross_iff R q).mp hq with ⟨hr, _⟩; exact hr⟩,
       ⟨q.2, by rcases (isCross_iff R q).mp hq with ⟨_, hc, _⟩; exact hc⟩) ∧
    westPipe P q.1 q.2 = a ∧
    southPipe P q.1 q.2 = b ∧
    a < b ∧
    ((P.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a <
      ((P.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b ∧
    insertCross P q = R := by
  intro P a b
  have hq1 : q.1 < n := by rcases (isCross_iff R q).mp hq with ⟨hr, _⟩; exact hr
  have hq2 : q.2 < n := by rcases (isCross_iff R q).mp hq with ⟨_, hc, _⟩; exact hc
  have hqu : q.1 + q.2 + 1 < n := isCross_lt_upper hq
  set q₀ : Fin n × Fin n := (⟨q.1, hq1⟩, ⟨q.2, hq2⟩)
  have hq_in : q₀ ∈ R.crossings := by rcases (isCross_iff R q).mp hq with ⟨_, _, hm⟩; exact hm
  have hp_eq : P = toggleCross R q₀ hqu := by
    dsimp only [P, eraseCross]; rw [dite_eq_left hq]
  have hp_cross : P.crossings = R.crossings.erase q₀ := by
    rw [hp_eq, crossings_toggleCross, ite_eq_left hq_in]
  have hp_not : ¬ isCross P q := fun h ↦ by
    rcases (isCross_iff P q).mp h with ⟨_, _, hm⟩
    rw [hp_cross] at hm
    exact Finset.notMem_erase q₀ R.crossings hm
  have hno := noEntryBoundary_of_cross R q₀ hq_in
  have hwire := toggleCross_wireExit R q₀ hqu hno
  set b' := R.leftWire q₀.1 q₀.2
  set a' := R.botWire q₀.1 q₀.2
  have hwb : (R.wirePerm : Equiv.Perm ℕ) b'.val = b :=
    (westPipe_eq_wirePerm_leftWire R (by omega)).symm
  have hsa : (R.wirePerm : Equiv.Perm ℕ) a'.val = a :=
    (southPipe_eq_wirePerm_botWire R hqu).symm
  have ha_col : q.2 ≤ a := by
    have ha_inv : q.1 < ((R.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a :=
      (exists_southPipe_iff R q.1 a).mp ⟨q.2, rfl⟩
    have := enterCol_antitone R (Nat.zero_le q.1) ha_inv.le
    rw [enterCol_zero] at this
    exact (exitCol_le_enterCol ha_inv |>.trans'
      (eq_exitCol_of_southPipe_eq rfl |>.le)).trans this
  have hb_col : q.2 ≤ b := by
    obtain ⟨c', _, h'⟩ := westPipe_eq_northPipe_right R q.1 q.2
    have hb_inv := (exists_northPipe_iff R q.1 b).mp ⟨c', h'⟩
    have := enterCol_antitone R (Nat.zero_le q.1) hb_inv
    rw [enterCol_zero, ← eq_enterCol_of_northPipe_eq h'] at this
    omega
  have htop0 : ∀ hn : 0 < n, ∀ c : Fin n,
      (toggleCross R q₀ hqu).topWire ⟨0, hn⟩ c =
        Equiv.swap b' a' (R.topWire ⟨0, hn⟩ c) := by
    intro hn c
    rw [(hwire ⟨0, hn⟩ c).1 (by dsimp; omega)]
    split_ifs with hur
    · rfl
    · have hlt_c : c.val < q.2 := by
        by_contra! hle
        exact hur ((upperRight_iff q₀ ⟨0, hn⟩ c).mpr ⟨Nat.zero_le _, hle⟩)
      have hne_b' : R.topWire ⟨0, hn⟩ c ≠ b' := fun h ↦ by
        have := congrArg (fun x : Fin n ↦ (R.wirePerm : Equiv.Perm ℕ) x.val) h
        rw [hwb, ← northPipe_eq_wirePerm_topWire R (by omega), northPipe_zero] at this
        omega
      have hne_a' : R.topWire ⟨0, hn⟩ c ≠ a' := fun h ↦ by
        have := congrArg (fun x : Fin n ↦ (R.wirePerm : Equiv.Perm ℕ) x.val) h
        rw [hsa, ← northPipe_eq_wirePerm_topWire R (by omega), northPipe_zero] at this
        omega
      exact (Equiv.swap_apply_of_ne_of_ne hne_b' hne_a').symm
  have hperm : P.wirePerm = swapPerm a b * R.wirePerm := by
    have h0 := wirePerm_of_topWire_swap hqu htop0
    rw [← hp_eq, swapPerm_comm] at h0
    exact h0
  have hcard_p : P.crossings.card + 1 = R.crossings.card := by
    rw [hp_cross]; exact Finset.card_erase_add_one hq_in
  have hcard_r : R.crossings.card = coxeterLength R.wirePerm :=
    (R.isReduced_iff_card_eq_coxeterLength).mp hred
  have hlen_p : coxeterLength P.wirePerm = P.crossings.card := by
    have hlen' : coxeterLength (swapPerm b a * R.wirePerm) + 1 = coxeterLength R.wirePerm := hlen
    rw [hperm, swapPerm_comm a b]
    omega
  have hred_p : P.IsReduced := (P.isReduced_iff_card_eq_coxeterLength).mpr hlen_p.symm
  have hpp_left : P.leftWire q₀.1 q₀.2 = b' := by
    rcases Nat.eq_zero_or_pos q₀.2.val with hc0 | hcpos
    · have hn : 0 < n := q₀.2.pos
      have hc_eq : q₀.2 = ⟨0, hn⟩ := Fin.ext hc0
      have hrl : R.leftWire q₀.1 q₀.2 = q₀.1 := by rw [hc_eq, R.leftWire_zero q₀.1 hn]
      rw [hc_eq, P.leftWire_zero q₀.1 hn, ← hrl]
    · have hce : q₀.2 = ⟨(q₀.2.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hce, P.leftWire_succ q₀.1 (by omega), hp_eq,
        (hwire q₀.1 ⟨q₀.2.val - 1, by omega⟩).2 (by dsimp [q₀]; omega)]
      have hnot : ¬ upperRight q₀ q₀.1 ⟨q₀.2.val - 1, by omega⟩ := fun h ↦ by
        have := ((upperRight_iff _ _ _).mp h).2; dsimp at this; omega
      rw [ite_eq_right hnot, ← R.leftWire_succ q₀.1 (by omega), ← hce]
  have hpp_bot : P.botWire q₀.1 q₀.2 = a' := by
    have hq1_lt : q₀.1.val + 1 < n := by dsimp [q₀]; omega
    rw [P.botWire_of_lt hqu, hp_eq,
      (hwire ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2).1 (by dsimp [q₀]; omega)]
    have hnot : ¬ upperRight q₀ ⟨q₀.1.val + 1, hq1_lt⟩ q₀.2 := fun h ↦ by
      have := ((upperRight_iff _ _ _).mp h).1; dsimp at this; omega
    rw [ite_eq_right hnot, ← R.botWire_of_lt hqu]
  have hp_west : westPipe P q.1 q.2 = a := by
    rw [westPipe_eq_wirePerm_leftWire P (by omega), hpp_left, hperm, Subgroup.coe_mul,
      Equiv.Perm.coe_mul, Function.comp_apply, hwb, coe_swapPerm, Equiv.swap_apply_right]
  have hp_south : southPipe P q.1 q.2 = b := by
    rw [southPipe_eq_wirePerm_botWire P hqu, hpp_bot, hperm, Subgroup.coe_mul,
      Equiv.Perm.coe_mul, Function.comp_apply, hsa, coe_swapPerm, Equiv.swap_apply_left]
  have hne_ab : a ≠ b := (westPipe_ne_southPipe R q.1 q.2).symm
  have hinv_r : (min a b, max a b) ∈ inversionFinset R.wirePerm⁻¹ :=
    (crossing_iff_mem_inversionFinset_inv hred hne_ab).mp
      ⟨q₀, hq_in, by simp [a, b, q₀, Sym2.eq_swap]⟩
  have hab_lt : a < b := by
    rcases lt_or_gt_of_ne hne_ab with hab | hba
    · exact hab
    · exfalso
      have hinv_ba : (b, a) ∈ inversionFinset R.wirePerm⁻¹ := by
        simpa [min_eq_right hba.le, max_eq_left hba.le] using hinv_r
      have hspec := crossingPos_spec_of_lt hred hba hinv_ba
      dsimp only at hspec
      have hq_pos : (q.1, q.2) = crossingPos R b a :=
        eq_crossingPos_of_isReduced hred hq (by simp [a, b, Sym2.eq_swap])
      rw [← hq_pos] at hspec
      exact hne_ab hspec.2.2.2.2.2.1
  have hr_eq : R.wirePerm = swapPerm a b * P.wirePerm := by
    rw [hperm, ← mul_assoc, swapPerm_mul_self, one_mul]
  have hinv_p_ab : ((P.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) a <
      ((P.wirePerm⁻¹ : SymmInf) : Equiv.Perm ℕ) b := by
    rw [min_eq_left hab_lt.le, max_eq_right hab_lt.le, mem_inversionFinset_iff] at hinv_r
    have hr_inv : R.wirePerm⁻¹ = P.wirePerm⁻¹ * swapPerm a b := by
      rw [hr_eq, mul_inv_rev, swapPerm_inv]
    rw [hr_inv, Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      Function.comp_apply, coe_swapPerm, Equiv.swap_apply_left, Equiv.swap_apply_right] at hinv_r
    exact hinv_r.2
  have hcov : BruhatCover P.wirePerm R.wirePerm :=
    (bruhatCover_def _ _).mpr ⟨a, b, hab_lt, hr_eq, by omega⟩
  have hins : insertCross P q = R := by
    rw [insertCross_eq_toggleCross P hp_not hqu]
    ext x
    have hp_not_p : q₀ ∉ P.crossings := fun h ↦
      hp_not ((isCross_iff P q).mpr ⟨q₀.1.isLt, q₀.2.isLt, h⟩)
    rw [crossings_toggleCross, ite_eq_right hp_not_p, hp_cross, Finset.insert_erase hq_in]
  exact ⟨hred_p, hperm, hcov, hp_not, hp_cross, hp_west, hp_south, hab_lt, hinv_p_ab, hins⟩

end InsertAndErase

end Papers.arxiv_2508_11879
