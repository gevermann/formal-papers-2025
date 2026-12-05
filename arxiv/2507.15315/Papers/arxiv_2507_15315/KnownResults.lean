module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto, "On
   Repetitive Finite Automata with Translucent Words", arXiv:2507.15315,
   https://arxiv.org/abs/2507.15315, DOI: https://doi.org/10.4204/EPTCS.422.5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15315.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Separating `DFAwtw` from `NFAwtl` via `L₁ = φ(D₁)` (`LemL1`)

Formalizes Lemma `LemL1` (`main.tex:347-349`, citing `[otto271]`) of František Mráz and
Friedrich Otto, *On Repetitive Finite Automata with Translucent Words* (`arXiv:2507.15315`):
the morphic image `L₁ = φ(D₁)` of the semi-Dyck language is accepted by a 3-state `DFAwtw`, but
not by any `NFAwtl`.

## Main results

* `Papers.arxiv_2507_15315.langL1_mem_classDFAwtw`: `L₁ ∈ L(DFAwtw)`.
* `Papers.arxiv_2507_15315.lemL1`: Lemma `LemL1`, `L₁ ∈ L(DFAwtw) ∧ L₁ ∉ L(NFAwtl)`.
-/

public section

namespace Papers.arxiv_2507_15315

open scoped Computability

universe u v

/-! ### `L₁ ∈ L(DFAwtw)` -/

/-- States of the 3-state `DFAwtw` accepting `L₁ = φ(D₁)`. -/
inductive L1State : Type where
  /-- Initial/accepting state: reads `a` (or accepts `[]`). -/
  | q0 : L1State
  /-- After reading `a`: reads `b`. -/
  | q1 : L1State
  /-- After reading `ab`: skips `(ab)*` and reads `c`, returning to `q0`. -/
  | q2 : L1State
deriving DecidableEq

/-- `Fintype` instance for `L1State`. -/
instance instFintypeL1State : Fintype L1State where
  elems := {.q0, .q1, .q2}
  complete x := by cases x <;> simp

/-- A 3-state `DFAwtw` accepting `L₁ = φ(D₁)`. -/
def automatonL1 : RNFAwtw L1State TriChar where
  init := {.q0}
  tau
    | .q0 => 0
    | .q1 => 0
    | .q2 => {[.a, .b]}
  delta
    | .q0, .a => {.q1}
    | .q1, .b => {.q2}
    | .q2, .c => {.q0}
    | _, _ => ∅
  sentinel
    | .q0 => .accept
    | .q1 => .reject
    | .q2 => .reject
  tau_finite
    | .q0 => Set.finite_empty
    | .q1 => Set.finite_empty
    | .q2 => Set.finite_singleton _
  tau_prefixCode
    | .q0 => IsPrefixCode.empty
    | .q1 => IsPrefixCode.empty
    | .q2 => IsPrefixCode.singleton (List.cons_ne_nil _ _)
  tau_disjoint_readable q u hu ch hne := by
    cases q with
    | q0 => exact hu.elim
    | q1 => exact hu.elim
    | q2 =>
      have hu' : u = [.a, .b] := hu
      subst hu'
      cases ch <;> simp at hne ⊢

private theorem automatonL1_isNonRepetitive : automatonL1.IsNonRepetitive := by
  rw [RNFAwtw.isNonRepetitive_iff]
  rintro (q | q | q)
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl

private theorem automatonL1_isDeterministic : automatonL1.IsDeterministic := by
  rw [RNFAwtw.isDeterministic_iff]
  refine ⟨⟨.q0, rfl, fun _ h ↦ h⟩, ?_, ?_⟩
  · intro q ch
    cases q <;> cases ch <;> simp [automatonL1, Set.subsingleton_singleton]
  · intro q S hS
    cases q <;> simp [automatonL1] at hS

private theorem mem_kstar_ab_iff {u : List TriChar} :
    u ∈ ({[.a, .b]} : Language TriChar)∗ ↔ ∃ k : ℕ, u = wordPow [.a, .b] k := by
  constructor
  · intro hu
    rw [Language.mem_kstar] at hu
    rcases hu with ⟨S, rfl, hS⟩
    induction S with
    | nil => exact ⟨0, by rw [wordPow_zero]; rfl⟩
    | cons x S' ih =>
      have hx : x = [.a, .b] := hS x List.mem_cons_self
      obtain ⟨k, hk⟩ := ih fun y hy ↦ hS y (List.mem_cons_of_mem x hy)
      exact ⟨k + 1, by simp [hx, hk, wordPow_succ]⟩
  · rintro ⟨k, rfl⟩
    exact wordPow_mem_kstar rfl k

private theorem phiMorph_replicate_a (k : ℕ) :
    phiMorph (List.replicate k .a) = wordPow [.a, .b] k := by
  induction k with
  | zero => rw [List.replicate_zero, phiMorph_nil, wordPow_zero]
  | succ k ih => rw [List.replicate_succ, phiMorph_cons_a, wordPow_succ, ih]; rfl

private theorem semiDyck_iff_balance (x : List BinChar) :
    SemiDyck x ↔
      x.count .a = x.count .b ∧ ∀ p, p <+: x → p.count .b ≤ p.count .a := by
  have hmapA : ∀ l : List BinChar, (l.map binCharEquivDyckStep).count .U = l.count .a := fun l ↦ by
    rw [← binCharEquivDyckStep_a, List.count_map_of_injective _ _ binCharEquivDyckStep.injective]
  have hmapB : ∀ l : List BinChar, (l.map binCharEquivDyckStep).count .D = l.count .b := fun l ↦ by
    rw [← binCharEquivDyckStep_b, List.count_map_of_injective _ _ binCharEquivDyckStep.injective]
  rw [semiDyck_iff_exists_dyckWord]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨by rw [← hmapA, ← hmapB, ← hp]; exact p.count_U_eq_count_D, ?_⟩
    rintro pref ⟨suf, rfl⟩
    have htake : p.toList.take pref.length = pref.map binCharEquivDyckStep := by
      rw [hp, List.map_append, List.take_left' (by simp)]
    have hle := p.count_D_le_count_U pref.length
    rw [← hmapA, ← hmapB, ← htake]
    exact hle
  · rintro ⟨heq, hpref⟩
    refine ⟨⟨x.map binCharEquivDyckStep, by rw [hmapA, hmapB, heq], ?_⟩, rfl⟩
    intro i
    rw [← List.map_take, hmapA, hmapB]
    exact hpref (x.take i) (List.take_prefix i x)

private theorem exists_first_mem {α : Type*} {x : α} {l : List α} (h : x ∈ l) :
    ∃ u v, l = u ++ x :: v ∧ x ∉ u := by
  classical
  induction l with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : y = x
    · subst hxy; exact ⟨[], ys, rfl, by simp⟩
    · rcases List.mem_cons.mp h with rfl | hys
      · exact absurd rfl hxy
      · rcases ih hys with ⟨u, v, rfl, hno⟩
        exact ⟨y :: u, v, rfl, fun hm ↦ by
          rcases List.mem_cons.mp hm with rfl | hu
          · exact hxy rfl
          · exact hno hu⟩

private theorem semiDyck_reduce_first_b (k : ℕ) (y : List BinChar) :
    SemiDyck (List.replicate (k + 1) .a ++ .b :: y) ↔ SemiDyck (List.replicate k .a ++ y) := by
  rw [semiDyck_iff_balance, semiDyck_iff_balance]
  constructor
  · rintro ⟨heq, hpref⟩
    have heq' : (List.replicate k BinChar.a ++ y).count BinChar.a =
        (List.replicate k BinChar.a ++ y).count BinChar.b := by
      simp only [List.count_append, List.count_replicate, List.count_cons, beq_self_eq_true,
        ↓reduceIte, show (BinChar.a == BinChar.b) = false by rfl,
        show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, zero_add] at heq ⊢
      omega
    refine ⟨heq', ?_⟩
    rintro p ⟨s, hs⟩
    by_cases hp : p.length ≤ k
    · have hpt : p = List.replicate p.length .a := by
        have := congrArg (List.take p.length) hs
        rw [List.take_left, List.take_append_of_le_length (by simpa), List.take_replicate,
          Nat.min_eq_left hp] at this
        exact this
      rw [hpt]
      simp [List.count_replicate]
    · have hlt : k ≤ p.length := by omega
      have hsplit : p = List.replicate k .a ++ p.drop k := by
        have ht : p.take k = List.replicate k .a := by
          have h1 := congrArg (List.take k) hs
          rw [List.take_append_of_le_length hlt, List.take_append_of_le_length (by simp),
            List.take_replicate, min_self] at h1
          exact h1
        conv_lhs => rw [← List.take_append_drop k p]
        rw [ht]
      have hdp : List.replicate (k + 1) .a ++ .b :: p.drop k <+:
          List.replicate (k + 1) .a ++ .b :: y := by
        refine ⟨s, ?_⟩
        have hys : p.drop k ++ s = y := by
          have := congrArg (List.drop k) hs
          rw [List.drop_append_of_le_length hlt, List.drop_left' (by simp)] at this
          exact this
        simp [List.append_assoc, hys]
      have hle := hpref _ hdp
      rw [hsplit]
      simp only [List.count_append, List.count_replicate, List.count_cons, beq_self_eq_true,
        ↓reduceIte, show (BinChar.a == BinChar.b) = false by rfl,
        show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, zero_add] at hle ⊢
      omega
  · rintro ⟨heq, hpref⟩
    have heq' : (List.replicate (k + 1) BinChar.a ++ BinChar.b :: y).count BinChar.a =
        (List.replicate (k + 1) BinChar.a ++ BinChar.b :: y).count BinChar.b := by
      simp only [List.count_append, List.count_replicate, List.count_cons, beq_self_eq_true,
        ↓reduceIte, show (BinChar.a == BinChar.b) = false by rfl,
        show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, zero_add] at heq ⊢
      omega
    refine ⟨heq', ?_⟩
    rintro p ⟨s, hs⟩
    by_cases hp : p.length ≤ k + 1
    · have hpt : p = List.replicate p.length .a := by
        have := congrArg (List.take p.length) hs
        rw [List.take_left, List.take_append_of_le_length (by simpa), List.take_replicate,
          Nat.min_eq_left hp] at this
        exact this
      rw [hpt]
      simp [List.count_replicate]
    · have hlt : k + 2 ≤ p.length := by omega
      have hpre_eq : List.replicate (k + 1) .a ++ [.b] <+: p := by
        have ht := congrArg (List.take (k + 2)) hs
        rw [List.take_append_of_le_length hlt] at ht
        have hrhs : (List.replicate (k + 1) BinChar.a ++ BinChar.b :: y).take (k + 2) =
            List.replicate (k + 1) BinChar.a ++ [BinChar.b] := by
          rw [show (k + 2) = (List.replicate (k + 1) BinChar.a).length + 1 by simp,
            List.take_append, List.take_of_length_le (by simp),
            show (List.replicate (k + 1) BinChar.a).length + 1 -
              (List.replicate (k + 1) BinChar.a).length = 1 by simp]
          simp
        rw [hrhs] at ht
        exact ht ▸ List.take_prefix (k + 2) p
      rcases hpre_eq with ⟨p', rfl⟩
      have hp' : List.replicate k .a ++ p' <+: List.replicate k .a ++ y := by
        refine ⟨s, ?_⟩
        rw [List.append_assoc, List.append_assoc, List.singleton_append,
          List.append_cancel_left_eq, List.cons.injEq] at hs
        rw [List.append_assoc, hs.2]
      have hle := hpref _ hp'
      simp only [List.count_append, List.count_replicate, List.count_cons, List.count_nil,
        beq_self_eq_true, ↓reduceIte, show (BinChar.a == BinChar.b) = false by rfl,
        show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true, zero_add] at hle ⊢
      omega

private theorem semiDyck_exists_first_b {x : List BinChar} (hx : SemiDyck x) (hne : x ≠ []) :
    ∃ k y, x = List.replicate (k + 1) .a ++ .b :: y := by
  have hbal := (semiDyck_iff_balance x).mp hx
  have hpos : 0 < x.count .b := by
    by_contra h0
    have hzb : x.count .b = 0 := by omega
    have hza : x.count .a = 0 := by omega
    cases x with
    | nil => exact hne rfl
    | cons ch cs => cases ch <;> simp at hza hzb
  have hbmem : BinChar.b ∈ x := List.count_pos_iff.mp hpos
  obtain ⟨u, v, rfl, hno⟩ := exists_first_mem hbmem
  have hu : u = List.replicate u.length .a := by
    apply List.eq_replicate_iff.mpr
    refine ⟨rfl, fun ch hc ↦ ?_⟩
    cases ch with
    | a => rfl
    | b => exact absurd hc hno
  have hulen : 0 < u.length := by
    by_contra h0
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu0
    have := hbal.2 [.b] ⟨v, rfl⟩
    simp at this
  refine ⟨u.length - 1, v, ?_⟩
  rw [Nat.sub_add_cancel hulen, ← hu]

private theorem automatonL1_language : automatonL1.language = langL1 := by
  have hiff : ∀ n w, w.length ≤ n →
      (automatonL1.Steps (.state .q0 w) .accept ↔ w ∈ langL1) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw0
      constructor
      · intro _; exact (mem_langL1_iff).mpr ⟨[], SemiDyck.nil, phiMorph_nil⟩
      · intro _
        exact automatonL1.steps_single
          (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)
    | succ n ih =>
      intro w hw
      cases w with
      | nil =>
        constructor
        · intro _; exact (mem_langL1_iff).mpr ⟨[], SemiDyck.nil, phiMorph_nil⟩
        · intro _
          exact automatonL1.steps_single
            (RNFAwtw.Step.acceptSentinel (Language.nil_mem_kstar _) rfl)
      | cons c₁ rest =>
        constructor
        · intro hst
          rw [RNFAwtw.steps_iff_exists_stepsN] at hst
          rcases hst with ⟨m, hm⟩
          cases m with
          | zero => rw [RNFAwtw.stepsN_zero_iff] at hm; cases hm
          | succ m₁ =>
            rw [RNFAwtw.stepsN_succ_iff] at hm
            rcases hm with ⟨cfg1, hstep1, hm₁⟩
            cases hstep1 with
            | @read _ q₁ _ u₁ v₁ a₁ hw₁ hu₁ hq₁ =>
              have hu₁0 : u₁ = [] := by
                have : automatonL1.tau .q0 = 0 := rfl
                rw [this, kstar_zero_eq_one, Language.mem_one] at hu₁
                exact hu₁
              subst hu₁0
              cases a₁ with
              | b => simp [automatonL1] at hq₁
              | c => simp [automatonL1] at hq₁
              | a =>
                have hq₁eq : q₁ = .q1 := hq₁
                subst hq₁eq
                cases m₁ with
                | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₁; cases hm₁
                | succ m₂ =>
                  rw [RNFAwtw.stepsN_succ_iff] at hm₁
                  rcases hm₁ with ⟨cfg2, hstep2, hm₂⟩
                  cases hstep2 with
                  | @read _ q₂ _ u₂ v₂ a₂ hw₂ hu₂ hq₂ =>
                    have hu₂0 : u₂ = [] := by
                      have : automatonL1.tau .q1 = 0 := rfl
                      rw [this, kstar_zero_eq_one, Language.mem_one] at hu₂
                      exact hu₂
                    subst hu₂0
                    cases a₂ with
                    | a => simp [automatonL1] at hq₂
                    | c => simp [automatonL1] at hq₂
                    | b =>
                      have hq₂eq : q₂ = .q2 := hq₂
                      subst hq₂eq
                      cases m₂ with
                      | zero => rw [RNFAwtw.stepsN_zero_iff] at hm₂; cases hm₂
                      | succ m₃ =>
                        rw [RNFAwtw.stepsN_succ_iff] at hm₂
                        rcases hm₂ with ⟨cfg3, hstep3, hm₃⟩
                        cases hstep3 with
                        | @read _ q₃ _ u₃ v₃ a₃ hw₃ hu₃ hq₃ =>
                          cases a₃ with
                          | a => simp [automatonL1] at hq₃
                          | b => simp [automatonL1] at hq₃
                          | c =>
                            have hq₃eq : q₃ = .q0 := hq₃
                            subst hq₃eq
                            obtain ⟨k, rfl⟩ := mem_kstar_ab_iff.mp hu₃
                            simp only [List.nil_append] at hw₁ hw₂ hw₃
                            have hlen : (wordPow [TriChar.a, TriChar.b] k ++ v₃).length ≤ n := by
                              have hle1 :
                                  (wordPow [TriChar.a, TriChar.b] k ++ v₃).length + 3 =
                                    (c₁ :: rest).length := by
                                rw [hw₁, hw₂, hw₃]
                                simp [List.length_append]
                                omega
                              omega
                            have hmem := (ih (wordPow [.a, .b] k ++ v₃) hlen).mp
                              ((automatonL1.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                            rcases (mem_langL1_iff).mp hmem with ⟨x, hx, hphi⟩
                            have hpref_ab : ∀ j (z : List BinChar) (r : List TriChar),
                                phiMorph z = wordPow [.a, .b] j ++ r →
                                ∃ y, z = List.replicate j .a ++ y ∧ phiMorph y = r := by
                              intro j
                              induction j with
                              | zero => intro z r h; exact ⟨z, rfl, by rwa [wordPow_zero] at h⟩
                              | succ j ihj =>
                                intro z r h
                                cases z with
                                | nil =>
                                  simp [phiMorph_nil, wordPow_succ] at h
                                | cons d z' =>
                                  cases d with
                                  | b => simp [phiMorph_cons_b, wordPow_succ] at h
                                  | a =>
                                    simp only [phiMorph_cons_a, wordPow_succ, List.cons_append,
                                      List.nil_append, List.cons.injEq, true_and] at h
                                    obtain ⟨y, rfl, hy⟩ := ihj z' r h
                                    exact ⟨y, by rw [List.replicate_succ]; rfl, hy⟩
                            obtain ⟨y, rfl, hy⟩ := hpref_ab k x v₃ hphi
                            rw [mem_langL1_iff]
                            refine ⟨List.replicate (k + 1) .a ++ .b :: y,
                              (semiDyck_reduce_first_b k y).mpr hx, ?_⟩
                            rw [hw₁, hw₂, hw₃, List.replicate_succ, List.cons_append,
                              phiMorph_cons_a, phiMorph_append, phiMorph_replicate_a,
                              phiMorph_cons_b, hy]
                        | rejectRead _ _ _ _ =>
                          cases (automatonL1.steps_from_reject_iff).mp
                            ((automatonL1.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                        | acceptSentinel _ hacc => simp [automatonL1] at hacc
                        | rejectSentinel _ _ =>
                          cases (automatonL1.steps_from_reject_iff).mp
                            ((automatonL1.steps_iff_exists_stepsN).mpr ⟨m₃, hm₃⟩)
                        | gotoSentinel _ hgoto _ => simp [automatonL1] at hgoto
                  | rejectRead _ _ _ _ =>
                    cases (automatonL1.steps_from_reject_iff).mp
                      ((automatonL1.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | acceptSentinel _ hacc => simp [automatonL1] at hacc
                  | rejectSentinel _ _ =>
                    cases (automatonL1.steps_from_reject_iff).mp
                      ((automatonL1.steps_iff_exists_stepsN).mpr ⟨m₂, hm₂⟩)
                  | gotoSentinel _ hgoto _ => simp [automatonL1] at hgoto
            | rejectRead _ _ _ _ =>
              cases (automatonL1.steps_from_reject_iff).mp
                ((automatonL1.steps_iff_exists_stepsN).mpr ⟨m₁, hm₁⟩)
            | acceptSentinel hw0 _ =>
              have : automatonL1.tau .q0 = 0 := rfl
              rw [this, kstar_zero_eq_one, Language.mem_one] at hw0
              cases hw0
            | rejectSentinel _ hrej => simp [automatonL1] at hrej
            | gotoSentinel _ hgoto _ => simp [automatonL1] at hgoto
        · intro hmem
          rcases (mem_langL1_iff).mp hmem with ⟨x, hx, hphi⟩
          have hxne : x ≠ [] := by
            intro h0; subst h0; rw [phiMorph_nil] at hphi; cases hphi
          obtain ⟨k, y, rfl⟩ := semiDyck_exists_first_b hx hxne
          have hred : SemiDyck (List.replicate k .a ++ y) := (semiDyck_reduce_first_b k y).mp hx
          have hw_eq : c₁ :: rest = .a :: .b :: (wordPow [.a, .b] k ++ .c :: phiMorph y) := by
            rw [← hphi, List.replicate_succ, List.cons_append, phiMorph_cons_a, phiMorph_append,
              phiMorph_replicate_a, phiMorph_cons_b]
          have hlen : (wordPow [TriChar.a, TriChar.b] k ++ phiMorph y).length ≤ n := by
            have h1 : (c₁ :: rest).length =
                (wordPow [TriChar.a, TriChar.b] k ++ phiMorph y).length + 3 := by
              rw [hw_eq]; simp [List.length_append]; omega
            omega
          have hih : automatonL1.Steps (.state .q0 (wordPow [.a, .b] k ++ phiMorph y)) .accept :=
            (ih _ hlen).mpr ((mem_langL1_iff).mpr
              ⟨List.replicate k .a ++ y, hred, by rw [phiMorph_append, phiMorph_replicate_a]⟩)
          rw [hw_eq]
          refine automatonL1.steps_head
            (RNFAwtw.Step.read (u := []) (a := .a) rfl (Language.nil_mem_kstar _) rfl) ?_
          refine automatonL1.steps_head
            (RNFAwtw.Step.read (u := []) (a := .b) rfl (Language.nil_mem_kstar _) rfl) ?_
          refine automatonL1.steps_head
            (RNFAwtw.Step.read (u := wordPow [.a, .b] k) (a := .c) rfl
              (wordPow_mem_kstar rfl k) rfl) hih
  ext w
  rw [RNFAwtw.mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, hst⟩
    have : q₀ = .q0 := hq₀
    subst this
    exact (hiff w.length w le_rfl).mp hst
  · intro hw
    exact ⟨.q0, rfl, (hiff w.length w le_rfl).mpr hw⟩

/-- `L₁ = φ(D₁)` is accepted by a `DFAwtw`. -/
theorem langL1_mem_classDFAwtw : langL1 ∈ ClassDFAwtw TriChar :=
  (mem_classDFAwtw_iff).mpr ⟨L1State, inferInstance, automatonL1, automatonL1_isNonRepetitive,
    automatonL1_isDeterministic, automatonL1_language⟩

/-! ### `L₁ ∉ L(NFAwtl)` -/

private theorem mem_langL1_counts {w : List TriChar} (hw : w ∈ langL1) :
    w.count .a = w.count .b ∧ w.count .b = w.count .c := by
  rcases (mem_langL1_iff).mp hw with ⟨x, hx, rfl⟩
  have hbal := ((semiDyck_iff_balance x).mp hx).1
  have hcount : ∀ z : List BinChar,
      (phiMorph z).count .a = z.count .a ∧
      (phiMorph z).count .b = z.count .a ∧
      (phiMorph z).count .c = z.count .b := by
    intro z
    induction z with
    | nil => simp [phiMorph_nil]
    | cons d z' ih =>
      cases d
      · simp only [phiMorph_cons_a, List.count_cons, beq_self_eq_true, ↓reduceIte,
          show (TriChar.b == TriChar.a) = false by rfl,
          show (TriChar.a == TriChar.b) = false by rfl,
          show (TriChar.a == TriChar.c) = false by rfl,
          show (TriChar.b == TriChar.c) = false by rfl,
          show (BinChar.a == BinChar.b) = false by rfl, Bool.false_eq_true]
        omega
      · simp only [phiMorph_cons_b, List.count_cons, beq_self_eq_true, ↓reduceIte,
          show (TriChar.c == TriChar.a) = false by rfl,
          show (TriChar.c == TriChar.b) = false by rfl,
          show (BinChar.b == BinChar.a) = false by rfl, Bool.false_eq_true]
        omega
  have hc := hcount x
  omega

private theorem isPrefixCode_ab_c : IsPrefixCode ({[.a, .b], [.c]} : Language TriChar) := by
  rw [isPrefixCode_iff]
  refine ⟨by rintro u (rfl | rfl) <;> simp, ?_⟩
  rintro u (rfl | rfl) v (rfl | rfl) hp
  · rfl
  · cases hp with | intro t ht => simp at ht
  · cases hp with | intro t ht => simp at ht
  · rfl

private theorem mem_langL1_mem_ab_c_kstar {w : List TriChar} (hw : w ∈ langL1) :
    w ∈ ({[.a, .b], [.c]} : Language TriChar)∗ := by
  have hphi : ∀ x : List BinChar, phiMorph x ∈ ({[.a, .b], [.c]} : Language TriChar)∗ := by
    intro x
    induction x with
    | nil => rw [phiMorph_nil]; exact Language.nil_mem_kstar _
    | cons d x' ih =>
      cases d
      · rw [phiMorph_cons_a]
        exact append_mem_kstar
          (mem_kstar_of_mem (L := ({[.a, .b], [.c]} : Language TriChar)) (Or.inl rfl)) ih
      · rw [phiMorph_cons_b]
        exact append_mem_kstar
          (mem_kstar_of_mem (L := ({[.a, .b], [.c]} : Language TriChar)) (Or.inr rfl)) ih
  rcases (mem_langL1_iff).mp hw with ⟨x, _, rfl⟩
  exact hphi x

private theorem not_mem_ab_c_kstar_of_bad_head {w : List TriChar}
    (h : (∃ r, w = .a :: .c :: r) ∨ (∃ r, w = .a :: .a :: r) ∨ (∃ r, w = .b :: r)) :
    w ∉ ({[.a, .b], [.c]} : Language TriChar)∗ := by
  intro hw
  rcases mem_kstar_iff_nil_or_cons.mp hw with hnil | ⟨x, hx, w', _, heq⟩
  · rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hnil
  · rcases hx with rfl | rfl <;> (rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp at heq)

private theorem abPow_mem_ab_c_kstar (k : ℕ) :
    wordPow [.a, .b] k ∈ ({[.a, .b], [.c]} : Language TriChar)∗ :=
  wordPow_mem_kstar (Or.inl rfl) k

private theorem abPow_c_mem_langL1 (n : ℕ) :
    wordPow [.a, .b] n ++ List.replicate n .c ∈ langL1 := by
  rw [mem_langL1_iff]
  refine ⟨List.replicate n .a ++ List.replicate n .b, ?_, ?_⟩
  · induction n with
    | zero => exact SemiDyck.nil
    | succ n ih =>
      rw [List.replicate_succ, List.replicate_succ', List.cons_append, ← List.append_assoc]
      exact SemiDyck.wrap ih
  · rw [phiMorph_append, phiMorph_replicate_a]
    congr 1
    induction n with
    | zero => rw [List.replicate_zero, phiMorph_nil]; rfl
    | succ n ih => rw [List.replicate_succ, phiMorph_cons_b, List.replicate_succ, ih]

private theorem mem_kstar_iff_forall_single {Q : Type u} {α : Type v} {A : RNFAwtw Q α}
    (hlen : A.IsLenRestricted 1) (q : Q) (u : List α) :
    u ∈ (A.tau q)∗ ↔ ∀ x ∈ u, [x] ∈ A.tau q := by
  constructor
  · intro hu x hx
    rw [Language.mem_kstar] at hu
    rcases hu with ⟨S, rfl, hS⟩
    rcases List.mem_flatten.mp hx with ⟨y, hyS, hxy⟩
    have hy : y ∈ A.tau q := hS y hyS
    have hne : y ≠ [] := (A.tau_prefixCode q).ne_nil hy
    have hle : y.length ≤ 1 := (RNFAwtw.isLenRestricted_iff A 1).mp hlen q y hy
    cases y with
    | nil => exact absurd rfl hne
    | cons ch r =>
      have hr : r = [] :=
        List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
      subst hr
      have hxc : x = ch := List.mem_singleton.mp hxy
      subst hxc
      exact hy
  · intro h
    induction u with
    | nil => exact Language.nil_mem_kstar _
    | cons x r ih =>
      exact append_mem_kstar (mem_kstar_of_mem (h x List.mem_cons_self))
        (ih fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem steps_append_of_prefix_steps {Q : Type u} {α : Type v} (A : RNFAwtw Q α)
    (hnr : A.IsNonRepetitive) :
    ∀ {n : ℕ} {q₁ q₂ : Q} {w₁ w₂ : List α} (tail : List α),
      A.StepsN n (.state q₁ w₁) (.state q₂ w₂) →
      A.StepsN n (.state q₁ (w₁ ++ tail)) (.state q₂ (w₂ ++ tail)) := by
  intro n
  induction n with
  | zero =>
    intro q₁ q₂ w₁ w₂ tail h
    rw [RNFAwtw.stepsN_zero_iff] at h ⊢
    cases h
    rfl
  | succ n ih =>
    intro q₁ q₂ w₁ w₂ tail h
    rw [RNFAwtw.stepsN_succ_iff] at h ⊢
    rcases h with ⟨cfg, hstep, hn⟩
    cases hstep with
    | @read _ q' _ u v ch hw hu hq' =>
      refine ⟨.state q' ((u ++ v) ++ tail), ?_, ih tail hn⟩
      rw [hw, List.append_assoc, List.cons_append, List.append_assoc]
      exact RNFAwtw.Step.read rfl hu hq'
    | rejectRead _ _ _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn⟩)
    | acceptSentinel _ _ =>
      cases (A.steps_from_accept_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn⟩)
    | rejectSentinel _ _ =>
      cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨n, hn⟩)
    | gotoSentinel _ hgoto _ =>
      rcases (RNFAwtw.isNonRepetitive_iff A).mp hnr q₁ with hs | hs <;> simp [hs] at hgoto

/-- Remaining letters of `(ab)^n` after deleting the leftmost `x` copies of `a` and leftmost `y`
copies of `b` (for `x ≤ n`, `y ≤ n`). -/
private def remAB (n x y : ℕ) : List TriChar :=
  if x ≤ y then
    List.replicate (y - x) .a ++ wordPow [.a, .b] (n - y)
  else
    List.replicate (x - y) .b ++ wordPow [.a, .b] (n - x)

private theorem remAB_of_le {n x y : ℕ} (h : x ≤ y) :
    remAB n x y = List.replicate (y - x) .a ++ wordPow [.a, .b] (n - y) := by
  simp [remAB, h]

private theorem remAB_of_gt {n x y : ℕ} (h : y < x) :
    remAB n x y = List.replicate (x - y) .b ++ wordPow [.a, .b] (n - x) := by
  have h' : ¬ (x ≤ y) := by omega
  simp [remAB, h']

private theorem remAB_zero_zero (n : ℕ) : remAB n 0 0 = wordPow [.a, .b] n := by
  simp [remAB]

private theorem remAB_split (n k x y : ℕ) (hx : x ≤ k) (hy : y ≤ k) (hk : k ≤ n) :
    remAB n x y = remAB k x y ++ wordPow [.a, .b] (n - k) := by
  by_cases hxy : x ≤ y
  · rw [remAB_of_le hxy, remAB_of_le hxy, List.append_assoc, ← wordPow_add,
      show k - y + (n - k) = n - y by omega]
  · have hyx : y < x := by omega
    rw [remAB_of_gt hyx, remAB_of_gt hyx, List.append_assoc, ← wordPow_add,
      show k - x + (n - k) = n - x by omega]

private theorem remAB_not_mem_c (n x y : ℕ) : TriChar.c ∉ remAB n x y := by
  have hpow : ∀ m, TriChar.c ∉ wordPow [.a, .b] m := by
    intro m
    induction m with
    | zero => simp [wordPow_zero]
    | succ m ih => simp [wordPow_succ, ih]
  unfold remAB
  split_ifs <;> simp [hpow]

private theorem remAB_step_read {Q : Type u} {A : RNFAwtw Q TriChar} (hlen : A.IsLenRestricted 1)
    {q q' : Q} {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n)
    {u v tail : List TriChar} {d : TriChar}
    (htail : ∀ z ∈ tail, z = .c)
    (hw : remAB n x y ++ tail = u ++ d :: v)
    (hu : u ∈ (A.tau q)∗) (hq' : q' ∈ A.delta q d) :
    (d = .a ∧ x < n ∧ u ++ v = remAB n (x + 1) y ++ tail ∧
      (x < y → u = []) ∧ (y ≤ x → u = List.replicate (x - y) .b)) ∨
    (d = .b ∧ y < n ∧ u ++ v = remAB n x (y + 1) ++ tail ∧
      (y < x → u = []) ∧ (x ≤ y → u = List.replicate (y - x + 1) .a)) ∨
    (d = .c ∧ u = remAB n x y ∧ ∀ z ∈ remAB n x y, [z] ∈ A.tau q) := by
  have hd_not_u : d ∉ u := by
    intro hdu
    have hd_tau : [d] ∈ A.tau q := (mem_kstar_iff_forall_single hlen q u).mp hu d hdu
    exact A.tau_disjoint_readable q [d] hd_tau d ⟨q', hq'⟩ rfl
  have huniq : ∀ (p r : List TriChar), d ∉ p → p ++ d :: r = u ++ d :: v → u = p ∧ v = r := by
    intro p r hdp heq
    have hle : u.length ≤ p.length := by
      by_contra hgt
      have hget : u[p.length]'(by omega) = d := by
        have h1 := congrArg (fun l ↦ l[p.length]?) heq.symm
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)] at h1
        exact Option.some.inj h1
      exact hd_not_u (hget ▸ List.getElem_mem _)
    have hge : p.length ≤ u.length := by
      by_contra hlt
      have hget : p[u.length]'(by omega) = d := by
        have h1 := congrArg (fun l ↦ l[u.length]?) heq
        rw [List.getElem?_append_left (by omega), List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_cons_zero, List.getElem?_eq_getElem (by omega)] at h1
        exact Option.some.inj h1
      exact hdp (hget ▸ List.getElem_mem _)
    have hueq : u = p := by
      have ht := congrArg (List.take u.length) heq.symm
      rw [List.take_left, List.take_append_of_le_length hle,
        show u.length = p.length by omega, List.take_length] at ht
      exact ht
    subst hueq
    exact ⟨rfl, (List.cons.inj (List.append_cancel_left heq)).2.symm⟩
  cases d with
  | c =>
    have hu_len : (remAB n x y).length ≤ u.length := by
      by_contra hlt
      have hlt' : u.length < (remAB n x y).length := by omega
      have hget : (remAB n x y ++ tail)[u.length]'(by simp; omega) = .c := by simp [hw]
      rw [List.getElem_append_left hlt'] at hget
      exact remAB_not_mem_c n x y (hget ▸ List.getElem_mem hlt')
    have hu_le : u.length ≤ (remAB n x y).length := by
      by_contra hgt
      have hgt' : (remAB n x y).length < u.length := by omega
      have hget : u[(remAB n x y).length]'hgt' ∈ tail := by
        have h1 := congrArg (fun l ↦ l[(remAB n x y).length]?) hw.symm
        rw [List.getElem?_append_left hgt', List.getElem?_append_right le_rfl,
          Nat.sub_self, List.getElem?_eq_getElem hgt'] at h1
        have hlt_t : 0 < tail.length := by
          have := congrArg List.length hw
          simp only [List.length_append, List.length_cons] at this
          omega
        rw [List.getElem?_eq_getElem hlt_t] at h1
        exact Option.some.inj h1 ▸ List.getElem_mem hlt_t
      exact hd_not_u (htail _ hget ▸ List.getElem_mem hgt')
    have hu_eq : u = remAB n x y := by
      have ht := congrArg (List.take u.length) hw.symm
      rw [List.take_left, List.take_append_of_le_length hu_le,
        show u.length = (remAB n x y).length by omega, List.take_length] at ht
      exact ht
    subst hu_eq
    exact Or.inr (Or.inr ⟨rfl, rfl, (mem_kstar_iff_forall_single hlen q _).mp hu⟩)
  | a =>
    left
    have hxn : x < n := by
      by_contra hge
      have hxeq : x = n := by omega
      subst hxeq
      have hnoa : TriChar.a ∉ remAB x x y ++ tail := by
        simp only [List.mem_append, not_or]
        refine ⟨?_, fun h ↦ by cases htail .a h⟩
        by_cases hxy : x ≤ y
        · have : x = y := by omega
          subst this; rw [remAB_of_le le_rfl]; simp [wordPow_zero]
        · rw [remAB_of_gt (by omega)]; simp [wordPow_zero]
      exact hnoa (hw ▸ List.mem_append_right u List.mem_cons_self)
    by_cases hxy : x < y
    · have h1 : remAB n x y ++ tail = [] ++ .a :: (remAB n (x + 1) y ++ tail) := by
        rw [remAB_of_le (by omega), remAB_of_le (by omega),
          show y - x = (y - (x + 1)) + 1 by omega, List.replicate_succ, List.cons_append,
          List.cons_append, List.nil_append]
      obtain ⟨rfl, rfl⟩ := huniq [] (remAB n (x + 1) y ++ tail) (by simp) (h1.symm.trans hw)
      exact ⟨rfl, hxn, rfl, fun _ ↦ rfl, fun h ↦ absurd h (by omega)⟩
    · have h1 : remAB n x y ++ tail = List.replicate (x - y) .b ++
          .a :: (.b :: (wordPow [.a, .b] (n - (x + 1)) ++ tail)) := by
        by_cases heq : x = y
        · subst heq
          rw [remAB_of_le le_rfl, show n - x = (n - (x + 1)) + 1 by omega, wordPow_succ]
          simp only [Nat.sub_self, List.replicate_zero, List.nil_append, List.cons_append]
        · rw [remAB_of_gt (by omega), show n - x = (n - (x + 1)) + 1 by omega, wordPow_succ,
            List.append_assoc]
          rfl
      obtain ⟨rfl, rfl⟩ := huniq _ _ (by simp) (h1.symm.trans hw)
      have h2 : List.replicate (x - y) .b ++ (.b :: (wordPow [.a, .b] (n - (x + 1)) ++ tail)) =
          remAB n (x + 1) y ++ tail := by
        rw [remAB_of_gt (by omega), show x + 1 - y = (x - y) + 1 by omega,
          List.replicate_succ', List.append_assoc, List.append_assoc, List.singleton_append]
      exact ⟨rfl, hxn, h2, fun h ↦ absurd h hxy, fun _ ↦ rfl⟩
  | b =>
    right; left
    have hyn : y < n := by
      by_contra hge
      have hyeq : y = n := by omega
      subst hyeq
      have hnob : TriChar.b ∉ remAB y x y ++ tail := by
        simp only [List.mem_append, not_or]
        refine ⟨?_, fun h ↦ by cases htail .b h⟩
        rw [remAB_of_le hx]; simp [wordPow_zero]
      exact hnob (hw ▸ List.mem_append_right u List.mem_cons_self)
    by_cases hyx : y < x
    · have h1 : remAB n x y ++ tail = [] ++ .b :: (remAB n x (y + 1) ++ tail) := by
        by_cases heq : x = y + 1
        · subst heq
          rw [remAB_of_gt hyx, remAB_of_le le_rfl, Nat.sub_self, List.replicate_zero,
            List.nil_append, show y + 1 - y = 1 by omega]
          rfl
        · rw [remAB_of_gt hyx, remAB_of_gt (by omega),
            show x - y = (x - (y + 1)) + 1 by omega, List.replicate_succ, List.cons_append,
            List.cons_append, List.nil_append]
      obtain ⟨rfl, rfl⟩ := huniq [] (remAB n x (y + 1) ++ tail) (by simp) (h1.symm.trans hw)
      exact ⟨rfl, hyn, rfl, fun _ ↦ rfl, fun h ↦ absurd h (by omega)⟩
    · have h1 : remAB n x y ++ tail = List.replicate (y - x + 1) .a ++
          .b :: (wordPow [.a, .b] (n - (y + 1)) ++ tail) := by
        rw [remAB_of_le (by omega), show n - y = (n - (y + 1)) + 1 by omega, wordPow_succ,
          List.replicate_succ']
        simp [List.append_assoc]
      obtain ⟨rfl, rfl⟩ := huniq _ _ (by simp) (h1.symm.trans hw)
      have h2 : List.replicate (y - x + 1) .a ++ (wordPow [.a, .b] (n - (y + 1)) ++ tail) =
          remAB n x (y + 1) ++ tail := by
        rw [remAB_of_le (by omega), show y + 1 - x = y - x + 1 by omega, List.append_assoc]
      exact ⟨rfl, hyn, h2, fun h ↦ absurd h hyx, fun _ ↦ rfl⟩

/-- **Lemma `LemL1`** (`main.tex:347-349`, citing `[otto271]`): `L₁ = φ(D₁)` is accepted by a
`DFAwtw`, but not by any `NFAwtl`. -/
theorem lemL1 : langL1 ∈ ClassDFAwtw TriChar ∧ langL1 ∉ ClassNFAwtl TriChar := by
  refine ⟨langL1_mem_classDFAwtw, ?_⟩
  intro hmem
  rcases (mem_classNFAwtl_iff).mp hmem with ⟨Q, hQ, A, hwtl, hlang⟩
  obtain ⟨hnr, hlen⟩ := (RNFAwtw.isNFAwtl_iff A).mp hwtl
  have hclassify : ∀ n : ℕ, 2 ≤ n →
      ∃ q : Q, ∃ r : Fin 3,
        let wR : List TriChar := match r with | 0 => [] | 1 => [.a] | 2 => [.b]
        (∃ q₀ ∈ A.init, A.Steps (.state q₀ (wordPow [.a, .b] n)) (.state q wR)) ∧
        A.Steps (.state q (wR ++ List.replicate n .c)) .accept := by
    intro n hn
    have hw_mem : wordPow [.a, .b] n ++ List.replicate n .c ∈ A.language := by
      rw [hlang]; exact abPow_c_mem_langL1 n
    rcases (RNFAwtw.mem_language_iff A).mp hw_mem with ⟨q₀, hq₀, hst⟩
    rw [RNFAwtw.steps_iff_exists_stepsN] at hst
    rcases hst with ⟨N, hN⟩
    suffices hwalk : ∀ (m : ℕ) (q : Q) (x y : ℕ), x ≤ n → y ≤ n →
        (x = n → n - 1 ≤ y) → (y = n → n - 1 ≤ x) →
        A.Steps (.state q₀ (wordPow [.a, .b] n)) (.state q (remAB n x y)) →
        (∀ k, x ≤ k → y ≤ k → k ≤ n →
          A.Steps (.state q₀ (wordPow [.a, .b] k)) (.state q (remAB k x y))) →
        (x = n - 1 → y ≤ n - 2 →
          A.Steps (.state q₀ (wordPow [.a, .b] (n - 2) ++ [.a]))
            (.state q (List.replicate (n - 2 - y) .b))) →
        A.StepsN m (.state q (remAB n x y ++ List.replicate n .c)) .accept →
        ∃ qf : Q, ∃ r : Fin 3,
          let wR : List TriChar := match r with | 0 => [] | 1 => [.a] | 2 => [.b]
          (∃ q₀ ∈ A.init, A.Steps (.state q₀ (wordPow [.a, .b] n)) (.state qf wR)) ∧
          A.Steps (.state qf (wR ++ List.replicate n .c)) .accept by
      exact hwalk N q₀ 0 0 (Nat.zero_le n) (Nat.zero_le n) (fun h ↦ by omega) (fun h ↦ by omega)
        (by rw [remAB_zero_zero]; exact A.steps_refl _)
        (fun k _ _ _ ↦ by rw [remAB_zero_zero]; exact A.steps_refl _)
        (fun h _ ↦ by omega)
        (by rw [remAB_zero_zero]; exact hN)
    intro m
    induction m with
    | zero =>
      intro q x y _ _ _ _ _ _ _ hm
      rw [RNFAwtw.stepsN_zero_iff] at hm; cases hm
    | succ m ih =>
      intro q x y hx hy hinvX hinvY hpre hpre_k hpre_a hm
      rw [RNFAwtw.stepsN_succ_iff] at hm
      rcases hm with ⟨cfg, hstep, hm'⟩
      cases hstep with
      | acceptSentinel hw_ks hacc =>
        exfalso
        have hc_tau : [.c] ∈ A.tau q := by
          have hmem_c : TriChar.c ∈ remAB n x y ++ List.replicate n .c :=
            List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
          exact (mem_kstar_iff_forall_single hlen q _).mp hw_ks .c hmem_c
        have hks' : remAB n x y ++ List.replicate (n + 1) .c ∈ (A.tau q)∗ := by
          rw [List.replicate_succ', ← List.append_assoc]
          exact append_mem_kstar hw_ks (mem_kstar_of_mem hc_tau)
        have hbad : wordPow [.a, .b] n ++ List.replicate (n + 1) .c ∈ A.language := by
          rw [RNFAwtw.mem_language_iff]
          refine ⟨q₀, hq₀, ?_⟩
          rw [RNFAwtw.steps_iff_exists_stepsN] at hpre
          rcases hpre with ⟨s, hs⟩
          exact A.steps_trans
            ((A.steps_iff_exists_stepsN).mpr ⟨s, steps_append_of_prefix_steps A hnr _ hs⟩)
            (A.steps_single (RNFAwtw.Step.acceptSentinel hks' hacc))
        rw [hlang] at hbad
        have hcnt := mem_langL1_counts hbad
        simp only [List.count_append, count_wordPow, List.count_replicate, beq_self_eq_true,
          ↓reduceIte, show (TriChar.c == TriChar.a) = false by rfl,
          show (TriChar.c == TriChar.b) = false by rfl, Bool.false_eq_true] at hcnt
        have hc1 : ([TriChar.a, TriChar.b]).count TriChar.a = 1 := rfl
        have hc2 : ([TriChar.a, TriChar.b]).count TriChar.c = 0 := rfl
        rw [hc1, hc2] at hcnt
        omega
      | rejectRead _ _ _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨m, hm'⟩)
      | rejectSentinel _ _ =>
        cases (A.steps_from_reject_iff).mp ((A.steps_iff_exists_stepsN).mpr ⟨m, hm'⟩)
      | gotoSentinel _ hgoto _ =>
        rcases (RNFAwtw.isNonRepetitive_iff A).mp hnr q with hs | hs <;> simp [hs] at hgoto
      | @read _ q' _ u v d hw hu hq' =>
        have htail : ∀ z ∈ List.replicate n TriChar.c, z = .c := fun z hz ↦
          (List.mem_replicate.mp hz).2
        rcases remAB_step_read hlen hx hy htail hw hu hq' with
          ⟨rfl, hxn, huv, hu_lt, hu_ge⟩ |
          ⟨rfl, hyn, huv, hu_lt, hu_ge⟩ |
          ⟨rfl, rfl, htau_rem⟩
        · by_cases hkill : x = n - 1 ∧ y ≤ n - 2
          · exfalso
            obtain ⟨hx1, hy2⟩ := hkill
            have hu_eq : u = List.replicate (n - 1 - y) .b := by
              rw [hu_ge (by omega), hx1]
            have hb_tau : [.b] ∈ A.tau q := by
              have hbmem : TriChar.b ∈ u := by
                rw [hu_eq]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
              exact (mem_kstar_iff_forall_single hlen q u).mp hu .b hbmem
            have hpre_sub := hpre_a hx1 hy2
            rw [RNFAwtw.steps_iff_exists_stepsN] at hpre_sub
            rcases hpre_sub with ⟨s, hs⟩
            let wBad : List TriChar :=
              (wordPow [.a, .b] (n - 2) ++ [.a]) ++ ([.a, .b, .b] ++ List.replicate n .c)
            have h1 : A.Steps (.state q₀ wBad)
                (.state q (List.replicate (n - 2 - y) .b ++
                  ([.a, .b, .b] ++ List.replicate n .c))) :=
              (A.steps_iff_exists_stepsN).mpr ⟨s, steps_append_of_prefix_steps A hnr _ hs⟩
            have h2 : A.Step (.state q (List.replicate (n - 2 - y) .b ++
                ([.a, .b, .b] ++ List.replicate n .c)))
                (.state q' (List.replicate (n - 2 - y) .b ++ ([.b, .b] ++ List.replicate n .c))) :=
              RNFAwtw.Step.read (u := List.replicate (n - 2 - y) .b) (a := .a) rfl
                ((mem_kstar_iff_forall_single hlen q _).mpr fun z hz ↦
                  (List.mem_replicate.mp hz).2 ▸ hb_tau) hq'
            have hsame : List.replicate (n - 2 - y) .b ++ ([.b, .b] ++ List.replicate n .c) =
                u ++ v := by
              rw [huv, remAB_of_gt (by omega), show n - (x + 1) = 0 by omega, wordPow_zero,
                List.append_nil, show x + 1 - y = (n - 2 - y) + 2 by omega, List.replicate_add]
              simp [List.append_assoc]
            have hacc_bad : wBad ∈ A.language := by
              rw [RNFAwtw.mem_language_iff]
              refine ⟨q₀, hq₀, A.steps_trans h1 (A.steps_head h2 ?_)⟩
              rw [hsame]
              exact (A.steps_iff_exists_stepsN).mpr ⟨m, hm'⟩
            rw [hlang] at hacc_bad
            have hks := mem_langL1_mem_ab_c_kstar hacc_bad
            have hks' : [.a, .a, .b, .b] ++ List.replicate n .c ∈
                ({[.a, .b], [.c]} : Language TriChar)∗ := by
              have hwBad' : wBad = wordPow [.a, .b] (n - 2) ++
                  ([.a, .a, .b, .b] ++ List.replicate n .c) := by
                simp [wBad, List.append_assoc]
              rw [hwBad'] at hks
              exact isPrefixCode_ab_c.kstar_append_cancel_left (abPow_mem_ab_c_kstar _) hks
            exact not_mem_ab_c_kstar_of_bad_head
              (Or.inr (Or.inl ⟨[TriChar.b, TriChar.b] ++ List.replicate n TriChar.c, rfl⟩)) hks'
          · have hstep_k : ∀ k, x + 1 ≤ k → y ≤ k → k ≤ n →
                A.Step (.state q (remAB k x y)) (.state q' (remAB k (x + 1) y)) := by
              intro k hxk hyk hkn
              by_cases hxy : x < y
              · have h1 : remAB k x y = [] ++ .a :: remAB k (x + 1) y := by
                  rw [remAB_of_le (by omega), remAB_of_le (by omega),
                    show y - x = (y - (x + 1)) + 1 by omega, List.replicate_succ, List.cons_append,
                    List.nil_append]
                exact RNFAwtw.Step.read h1 (Language.nil_mem_kstar _) hq'
              · have hu_eq : u = List.replicate (x - y) .b := hu_ge (by omega)
                have h1 : remAB k x y =
                    List.replicate (x - y) .b ++ .a :: (.b :: wordPow [.a, .b] (k - (x + 1))) := by
                  by_cases heq : x = y
                  · subst heq
                    rw [remAB_of_le le_rfl, Nat.sub_self, List.replicate_zero, List.nil_append,
                      show k - x = (k - (x + 1)) + 1 by omega, wordPow_succ]
                    rfl
                  · rw [remAB_of_gt (by omega), show k - x = (k - (x + 1)) + 1 by omega,
                      wordPow_succ]
                    rfl
                have h2 : List.replicate (x - y) .b ++ (.b :: wordPow [.a, .b] (k - (x + 1))) =
                    remAB k (x + 1) y := by
                  rw [remAB_of_gt (by omega), show x + 1 - y = (x - y) + 1 by omega,
                    List.replicate_succ', List.append_assoc, List.singleton_append]
                rw [← h2]
                exact RNFAwtw.Step.read h1 (hu_eq ▸ hu) hq'
            have hpre' : A.Steps (.state q₀ (wordPow [.a, .b] n)) (.state q' (remAB n (x + 1) y)) :=
              A.steps_trans hpre (A.steps_single (hstep_k n (by omega) hy le_rfl))
            have hpre_k' : ∀ k, x + 1 ≤ k → y ≤ k → k ≤ n →
                A.Steps (.state q₀ (wordPow [.a, .b] k)) (.state q' (remAB k (x + 1) y)) :=
              fun k hxk hyk hkn ↦
                A.steps_trans (hpre_k k (by omega) hyk hkn)
                  (A.steps_single (hstep_k k hxk hyk hkn))
            have hpre_a' : x + 1 = n - 1 → y ≤ n - 2 →
                A.Steps (.state q₀ (wordPow [.a, .b] (n - 2) ++ [.a]))
                  (.state q' (List.replicate (n - 2 - y) .b)) := by
              intro hx1 hy2
              have hprev := hpre_k (n - 2) (by omega) hy2 (by omega)
              rw [RNFAwtw.steps_iff_exists_stepsN] at hprev
              rcases hprev with ⟨s, hs⟩
              have h1 : A.Steps (.state q₀ (wordPow [.a, .b] (n - 2) ++ [.a]))
                  (.state q (remAB (n - 2) x y ++ [.a])) :=
                (A.steps_iff_exists_stepsN).mpr ⟨s, steps_append_of_prefix_steps A hnr [.a] hs⟩
              have hrem_eq : remAB (n - 2) x y = List.replicate (n - 2 - y) .b := by
                by_cases hxy : x ≤ y
                · have hyeq : y = n - 2 := by omega
                  have hxeq : x = n - 2 := by omega
                  subst hyeq; subst hxeq; rw [remAB_of_le le_rfl]; simp [wordPow_zero]
                · rw [remAB_of_gt (by omega), show n - 2 - x = 0 by omega, wordPow_zero,
                    List.append_nil, show x = n - 2 by omega]
              have hu_eq : u = List.replicate (n - 2 - y) .b := by
                rw [hu_ge (by omega), show x = n - 2 by omega]
              have hstep_a : A.Step (.state q (List.replicate (n - 2 - y) .b ++ [.a]))
                  (.state q' (List.replicate (n - 2 - y) .b)) := by
                simpa using RNFAwtw.Step.read (A := A) (q := q) (q' := q')
                  (u := List.replicate (n - 2 - y) .b) (a := .a) (v := []) rfl (hu_eq ▸ hu) hq'
              rw [hrem_eq] at h1
              exact A.steps_trans h1 (A.steps_single hstep_a)
            exact ih q' (x + 1) y (by omega) hy (fun h ↦ by omega)
              (fun h ↦ by have := hinvY h; omega) hpre' hpre_k' hpre_a' (huv ▸ hm')
        · by_cases hkill : y = n - 1 ∧ x ≤ n - 2
          · exfalso
            obtain ⟨hy1, hx2⟩ := hkill
            have hu_eq : u = List.replicate (n - 1 - x + 1) .a := by
              rw [hu_ge (by omega), hy1]
            have ha_tau : [.a] ∈ A.tau q := by
              have hamem : TriChar.a ∈ u := by
                rw [hu_eq]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩
              exact (mem_kstar_iff_forall_single hlen q u).mp hu .a hamem
            have hprev := hpre_k (n - 1) (by omega) (by omega) (by omega)
            rw [RNFAwtw.steps_iff_exists_stepsN] at hprev
            rcases hprev with ⟨s, hs⟩
            let wBad : List TriChar := wordPow [.a, .b] (n - 1) ++ ([.b, .a] ++ List.replicate n .c)
            have hrem_eq : remAB (n - 1) x y = List.replicate (n - 1 - x) .a := by
              rw [remAB_of_le (by omega), hy1, Nat.sub_self, wordPow_zero, List.append_nil]
            have h1 : A.Steps (.state q₀ wBad)
                (.state q (List.replicate (n - 1 - x) .a ++
                  ([.b, .a] ++ List.replicate n .c))) := by
              rw [← hrem_eq]
              exact (A.steps_iff_exists_stepsN).mpr ⟨s, steps_append_of_prefix_steps A hnr _ hs⟩
            have h2 : A.Step (.state q (List.replicate (n - 1 - x) .a ++
                ([.b, .a] ++ List.replicate n .c)))
                (.state q' (List.replicate (n - 1 - x) .a ++ (.a :: List.replicate n .c))) :=
              RNFAwtw.Step.read (u := List.replicate (n - 1 - x) .a) (a := .b) rfl
                ((mem_kstar_iff_forall_single hlen q _).mpr fun z hz ↦
                  (List.mem_replicate.mp hz).2 ▸ ha_tau) hq'
            have hsame : List.replicate (n - 1 - x) .a ++ (.a :: List.replicate n .c) = u ++ v := by
              rw [huv, remAB_of_le (by omega), show n - (y + 1) = 0 by omega, wordPow_zero,
                List.append_nil, show y + 1 - x = (n - 1 - x) + 1 by omega, List.replicate_succ',
                List.append_assoc, List.singleton_append]
            have hacc_bad : wBad ∈ A.language := by
              rw [RNFAwtw.mem_language_iff]
              refine ⟨q₀, hq₀, A.steps_trans h1 (A.steps_head h2 ?_)⟩
              rw [hsame]
              exact (A.steps_iff_exists_stepsN).mpr ⟨m, hm'⟩
            rw [hlang] at hacc_bad
            have hks := mem_langL1_mem_ab_c_kstar hacc_bad
            have hks' : [.b, .a] ++ List.replicate n .c ∈
                ({[.a, .b], [.c]} : Language TriChar)∗ :=
              isPrefixCode_ab_c.kstar_append_cancel_left (abPow_mem_ab_c_kstar _) hks
            exact not_mem_ab_c_kstar_of_bad_head
              (Or.inr (Or.inr ⟨[TriChar.a] ++ List.replicate n TriChar.c, rfl⟩)) hks'
          · have hstep_k : ∀ k, x ≤ k → y + 1 ≤ k → k ≤ n →
                A.Step (.state q (remAB k x y)) (.state q' (remAB k x (y + 1))) := by
              intro k hxk hyk hkn
              by_cases hyx : y < x
              · have h1 : remAB k x y = [] ++ .b :: remAB k x (y + 1) := by
                  by_cases heq : x = y + 1
                  · subst heq
                    rw [remAB_of_gt hyx, remAB_of_le le_rfl, Nat.sub_self, List.replicate_zero,
                      List.nil_append, show y + 1 - y = 1 by omega]
                    rfl
                  · rw [remAB_of_gt hyx, remAB_of_gt (by omega),
                      show x - y = (x - (y + 1)) + 1 by omega, List.replicate_succ,
                      List.cons_append, List.nil_append]
                exact RNFAwtw.Step.read h1 (Language.nil_mem_kstar _) hq'
              · have hu_eq : u = List.replicate (y - x + 1) .a := hu_ge (by omega)
                have h1 : remAB k x y =
                    List.replicate (y - x + 1) .a ++ .b :: wordPow [.a, .b] (k - (y + 1)) := by
                  rw [remAB_of_le (by omega), show k - y = (k - (y + 1)) + 1 by omega, wordPow_succ,
                    List.replicate_succ', List.append_assoc]
                  rfl
                have h2 : List.replicate (y - x + 1) .a ++ wordPow [.a, .b] (k - (y + 1)) =
                    remAB k x (y + 1) := by
                  rw [remAB_of_le (by omega), show y + 1 - x = y - x + 1 by omega]
                rw [← h2]
                exact RNFAwtw.Step.read h1 (hu_eq ▸ hu) hq'
            have hpre' : A.Steps (.state q₀ (wordPow [.a, .b] n)) (.state q' (remAB n x (y + 1))) :=
              A.steps_trans hpre (A.steps_single (hstep_k n hx (by omega) le_rfl))
            have hpre_k' : ∀ k, x ≤ k → y + 1 ≤ k → k ≤ n →
                A.Steps (.state q₀ (wordPow [.a, .b] k)) (.state q' (remAB k x (y + 1))) :=
              fun k hxk hyk hkn ↦
                A.steps_trans (hpre_k k hxk (by omega) hkn)
                  (A.steps_single (hstep_k k hxk hyk hkn))
            have hpre_a' : x = n - 1 → y + 1 ≤ n - 2 →
                A.Steps (.state q₀ (wordPow [.a, .b] (n - 2) ++ [.a]))
                  (.state q' (List.replicate (n - 2 - (y + 1)) .b)) := by
              intro hx1 hy2
              have hprev := hpre_a hx1 (by omega)
              have h1 : List.replicate (n - 2 - y) TriChar.b =
                  [] ++ TriChar.b :: List.replicate (n - 2 - (y + 1)) TriChar.b := by
                rw [show n - 2 - y = (n - 2 - (y + 1)) + 1 by omega, List.replicate_succ,
                  List.nil_append]
              exact A.steps_trans hprev
                (A.steps_single (RNFAwtw.Step.read h1 (Language.nil_mem_kstar _) hq'))
            exact ih q' x (y + 1) hx (by omega)
              (fun h ↦ by have := hinvX h; omega) (fun h ↦ by omega)
              hpre' hpre_k' hpre_a' (huv ▸ hm')
        · by_cases hboth : x < n ∧ y < n
          · exfalso
            obtain ⟨hxn, hyn⟩ := hboth
            have hrem_split : remAB n x y = remAB (n - 1) x y ++ [.a, .b] := by
              have h1 := remAB_split n (n - 1) x y (by omega) (by omega) (by omega)
              rw [show n - (n - 1) = 1 by omega, wordPow_succ, wordPow_zero, List.append_nil] at h1
              exact h1
            have ha_tau : [.a] ∈ A.tau q := htau_rem .a (by rw [hrem_split]; simp)
            have hprev := hpre_k (n - 1) (by omega) (by omega) (by omega)
            rw [RNFAwtw.steps_iff_exists_stepsN] at hprev
            rcases hprev with ⟨s, hs⟩
            let wBad : List TriChar :=
              wordPow [.a, .b] (n - 1) ++ ([.a, .c, .b] ++ List.replicate (n - 1) .c)
            have h1 : A.Steps (.state q₀ wBad)
                (.state q (remAB (n - 1) x y ++ ([.a, .c, .b] ++ List.replicate (n - 1) .c))) :=
              (A.steps_iff_exists_stepsN).mpr ⟨s, steps_append_of_prefix_steps A hnr _ hs⟩
            have hks_u : remAB (n - 1) x y ++ [.a] ∈ (A.tau q)∗ := by
              refine (mem_kstar_iff_forall_single hlen q _).mpr fun z hz ↦ ?_
              rcases List.mem_append.mp hz with hz1 | hz2
              · exact htau_rem z (by rw [hrem_split]; exact List.mem_append_left _ hz1)
              · exact (List.mem_singleton.mp hz2) ▸ ha_tau
            have h2 : A.Step
                (.state q (remAB (n - 1) x y ++ ([.a, .c, .b] ++ List.replicate (n - 1) .c)))
                (.state q' ((remAB (n - 1) x y ++ [.a]) ++ (.b :: List.replicate (n - 1) .c))) := by
              refine RNFAwtw.Step.read (u := remAB (n - 1) x y ++ [.a]) (a := .c)
                (v := .b :: List.replicate (n - 1) .c) ?_ hks_u hq'
              simp [List.append_assoc]
            have hv_eq : v = List.replicate (n - 1) .c := by
              have h1' := List.append_cancel_left hw
              have hrep_n : List.replicate n TriChar.c = .c :: List.replicate (n - 1) .c := by
                conv_lhs => rw [show n = (n - 1) + 1 by omega]
                rw [List.replicate_succ]
              rw [hrep_n] at h1'
              exact (List.cons.inj h1').2.symm
            have hsame : (remAB (n - 1) x y ++ [.a]) ++ (.b :: List.replicate (n - 1) .c) =
                remAB n x y ++ v := by
              rw [hrem_split, hv_eq]
              simp [List.append_assoc]
            have hacc_bad : wBad ∈ A.language := by
              rw [RNFAwtw.mem_language_iff]
              refine ⟨q₀, hq₀, A.steps_trans h1 (A.steps_head h2 ?_)⟩
              rw [hsame]
              exact (A.steps_iff_exists_stepsN).mpr ⟨m, hm'⟩
            rw [hlang] at hacc_bad
            have hks := mem_langL1_mem_ab_c_kstar hacc_bad
            have hks' : [.a, .c, .b] ++ List.replicate (n - 1) .c ∈
                ({[.a, .b], [.c]} : Language TriChar)∗ :=
              isPrefixCode_ab_c.kstar_append_cancel_left (abPow_mem_ab_c_kstar _) hks
            exact not_mem_ab_c_kstar_of_bad_head
              (Or.inl ⟨.b :: List.replicate (n - 1) .c, rfl⟩) hks'
          · have hacc_q : A.Steps (.state q (remAB n x y ++ List.replicate n .c)) .accept :=
              A.steps_head (RNFAwtw.Step.read hw hu hq')
                ((A.steps_iff_exists_stepsN).mpr ⟨m, hm'⟩)
            have hcases : (x = n ∧ y = n) ∨ (x = n - 1 ∧ y = n) ∨ (x = n ∧ y = n - 1) := by
              by_cases hxn : x = n
              · have := hinvX hxn; omega
              · have hyn : y = n := by omega
                have := hinvY hyn; omega
            rcases hcases with ⟨hx_eq, hy_eq⟩ | ⟨hx1, hy_eq⟩ | ⟨hx_eq, hy1⟩
            · have hrem0 : remAB n x y = [] := by
                rw [hx_eq, hy_eq, remAB_of_le le_rfl]; simp [wordPow_zero]
              rw [hrem0] at hpre hacc_q
              exact ⟨q, 0, ⟨q₀, hq₀, hpre⟩, hacc_q⟩
            · have hremA : remAB n x y = [.a] := by
                rw [hy_eq, remAB_of_le (by omega), Nat.sub_self, wordPow_zero, List.append_nil,
                  show n - x = 1 by omega]
                rfl
              rw [hremA] at hpre hacc_q
              exact ⟨q, 1, ⟨q₀, hq₀, hpre⟩, hacc_q⟩
            · have hremB : remAB n x y = [.b] := by
                rw [hx_eq, remAB_of_gt (by omega), Nat.sub_self, wordPow_zero, List.append_nil,
                  show n - y = 1 by omega]
                rfl
              rw [hremB] at hpre hacc_q
              exact ⟨q, 2, ⟨q₀, hq₀, hpre⟩, hacc_q⟩
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let qOf : Fin (Fintype.card (Q × Fin 3) + 1) → Q := fun i ↦
    (hclassify (i.1 + 2) (by omega)).choose
  let rOf : Fin (Fintype.card (Q × Fin 3) + 1) → Fin 3 := fun i ↦
    (hclassify (i.1 + 2) (by omega)).choose_spec.choose
  let f : Fin (Fintype.card (Q × Fin 3) + 1) → Q × Fin 3 := fun i ↦ (qOf i, rOf i)
  obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt (f := f) (by simp)
  have h1 :
      (∃ q₀ ∈ A.init, A.Steps (.state q₀ (wordPow [.a, .b] (i₁.1 + 2)))
        (.state (qOf i₁) (match rOf i₁ with | 0 => [] | 1 => [.a] | 2 => [.b]))) ∧
      A.Steps (.state (qOf i₁)
        ((match rOf i₁ with | 0 => [] | 1 => [.a] | 2 => [.b]) ++
          List.replicate (i₁.1 + 2) .c)) .accept :=
    (hclassify (i₁.1 + 2) (by omega)).choose_spec.choose_spec
  have h2 :
      (∃ q₀ ∈ A.init, A.Steps (.state q₀ (wordPow [.a, .b] (i₂.1 + 2)))
        (.state (qOf i₂) (match rOf i₂ with | 0 => [] | 1 => [.a] | 2 => [.b]))) ∧
      A.Steps (.state (qOf i₂)
        ((match rOf i₂ with | 0 => [] | 1 => [.a] | 2 => [.b]) ++
          List.replicate (i₂.1 + 2) .c)) .accept :=
    (hclassify (i₂.1 + 2) (by omega)).choose_spec.choose_spec
  have hqeq : qOf i₁ = qOf i₂ := congrArg Prod.fst hfeq
  have hreq : rOf i₁ = rOf i₂ := congrArg Prod.snd hfeq
  rcases h1.1 with ⟨q₀, hq₀, hpre₁⟩
  rw [RNFAwtw.steps_iff_exists_stepsN] at hpre₁
  rcases hpre₁ with ⟨s, hs⟩
  have hmix : wordPow [.a, .b] (i₁.1 + 2) ++ List.replicate (i₂.1 + 2) .c ∈ A.language := by
    rw [RNFAwtw.mem_language_iff]
    refine ⟨q₀, hq₀, A.steps_trans
      ((A.steps_iff_exists_stepsN).mpr ⟨s, steps_append_of_prefix_steps A hnr _ hs⟩) ?_⟩
    rw [hqeq, hreq]
    exact h2.2
  rw [hlang] at hmix
  have hcnt := mem_langL1_counts hmix
  simp only [List.count_append, count_wordPow, List.count_replicate, beq_self_eq_true, ↓reduceIte,
    show (TriChar.c == TriChar.a) = false by rfl,
    show (TriChar.c == TriChar.b) = false by rfl, Bool.false_eq_true] at hcnt
  have hc1 : ([TriChar.a, TriChar.b]).count TriChar.a = 1 := rfl
  have hc2 : ([TriChar.a, TriChar.b]).count TriChar.c = 0 := rfl
  rw [hc1, hc2] at hcnt
  exact hne (Fin.ext (by omega))

end Papers.arxiv_2507_15315
