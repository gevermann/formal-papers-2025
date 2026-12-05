module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 9: Polynomial-Time Derivation Reconstruction for `MP-NS`

Formalizes Proposition 9 of *Tropical Proof Systems: Between R(CP) and Resolution*
(`lipics-stacs-2025-8`): reconstructing a small algebraic combination of a finite system of
tropical inequalities with explicit step-count, degree, and rational bit-size bounds.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial

private noncomputable def stepDiffs {V : Type*}
    (f g : TropPoly V) (I : TropIneq V) (α : V →₀ ℕ) : List ℚ :=
  let diffsF : List ℚ := I.1.support.toList.map fun m =>
    (f.coeff (α + m)).untrop.untopD 0 - (I.1.coeff m).untrop.untopD 0
  let diffsG : List ℚ := I.2.support.toList.map fun m =>
    (g.coeff (α + m)).untrop.untopD 0 - (I.2.coeff m).untrop.untopD 0
  diffsF ++ diffsG

private noncomputable def listMaxRat : List ℚ → ℚ
  | [] => 0
  | [x] => x
  | x :: xs => max x (listMaxRat xs)

private theorem mem_le_listMaxRat {x : ℚ} {l : List ℚ} (hx : x ∈ l) : x ≤ listMaxRat l := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact le_rfl
    | cons b t' =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih hx).trans (le_max_right _ _)

private theorem listMaxRat_le {c : ℚ} {l : List ℚ} (hl : l ≠ [])
    (hc : ∀ x ∈ l, x ≤ c) : listMaxRat l ≤ c := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact hc a List.mem_cons_self
    | cons b t' =>
      exact max_le (hc a List.mem_cons_self)
        (ih (by simp) fun x hx => hc x (List.mem_cons_of_mem _ hx))

private theorem listMaxRat_mem {l : List ℚ} (hl : l ≠ []) : listMaxRat l ∈ l := by
  induction l with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => exact List.mem_cons_self
    | cons b t' =>
      change max a (listMaxRat (b :: t')) ∈ _
      rcases le_total a (listMaxRat (b :: t')) with h | h
      · rw [max_eq_right h]
        exact List.mem_cons_of_mem _ (ih (by simp))
      · rw [max_eq_left h]
        exact List.mem_cons_self

/-- Candidate `(I, α)` pairs for reconstructing an algebraic combination of `(f, g)` from `F`. -/
noncomputable def reconstructCandPairs {V : Type*} (F : List (TropIneq V))
    (f g : TropPoly V) : List (TropIneq V × (V →₀ ℕ)) :=
  F.flatMap fun I =>
    (f.support.toList.flatMap fun mf =>
      I.1.support.toList.filterMap fun mI =>
        if mI ≤ mf then some (I, mf - mI) else none) ++
    (g.support.toList.flatMap fun mg =>
      I.2.support.toList.filterMap fun mI =>
        if mI ≤ mg then some (I, mg - mI) else none)

/-- Valid reconstructed algebraic steps from `F` for `(f, g)`. -/
noncomputable def reconstructValidSteps {V : Type*} [DecidableEq V] (F : List (TropIneq V))
    (f g : TropPoly V) : List (AlgStep V) :=
  (reconstructCandPairs F f g).filterMap fun ⟨I, α⟩ =>
    if (∀ m ∈ I.1.support, α + m ∈ f.support) ∧
        (∀ m ∈ I.2.support, α + m ∈ g.support) ∧
        (I.1.support.Nonempty ∨ I.2.support.Nonempty) then
      some ⟨TropTerm.ofRatMonom (listMaxRat (stepDiffs f g I α)) α, I⟩
    else none

/-- **Proposition 9 (MP-NS derivation reconstruction)**: reconstruct an algebraic combination of `F`
producing `(f, g)`, provided `(f, g)` is realizable from `F`. -/
noncomputable def reconstructComb {V : Type*} [DecidableEq V] (F : List (TropIneq V))
    (f g : TropPoly V) (hF : F ≠ []) : AlgCombination V :=
  if hne : reconstructValidSteps F f g ≠ [] then
    ⟨reconstructValidSteps F f g, hne⟩
  else
    ⟨[⟨TropTerm.const ⊤, F.head hF⟩], by simp⟩

private theorem reconstructValidSteps_usesFrom {V : Type*} [DecidableEq V]
    (F : List (TropIneq V)) (f g : TropPoly V) {s : AlgStep V}
    (hs : s ∈ reconstructValidSteps F f g) :
    s.ineq ∈ F := by
  rw [reconstructValidSteps, List.mem_filterMap] at hs
  obtain ⟨⟨I, α⟩, hmem, hval⟩ := hs
  dsimp only at hval
  split_ifs at hval
  simp only [Option.some.injEq] at hval
  rw [← hval]
  rw [reconstructCandPairs, List.mem_flatMap] at hmem
  obtain ⟨I', hI', hmem'⟩ := hmem
  rw [List.mem_append] at hmem'
  rcases hmem' with h | h <;> rw [List.mem_flatMap] at h <;> obtain ⟨_, _, hm⟩ := h <;>
    rw [List.mem_filterMap] at hm <;> obtain ⟨_, _, hite⟩ := hm <;>
    split_ifs at hite <;> simp_all

private theorem untrop_untopD_of_mem_support {V : Type*} {p : TropPoly V} {m : V →₀ ℕ}
    (hm : m ∈ p.support) : p.coeff m = ofRat ((p.coeff m).untrop.untopD 0) := by
  obtain ⟨q, hq⟩ := eq_ofRat_of_ne_zero (MvPolynomial.mem_support_iff.1 hm)
  simp [hq]

private theorem list_sum_coeff_le_mem {V : Type*} {l : List (TropPoly V)} {p : TropPoly V}
    (hp : p ∈ l) (m : V →₀ ℕ) : l.sum.coeff m ≤ p.coeff m := by
  induction l with
  | nil => simp at hp
  | cons a t ih =>
    rw [List.sum_cons, trop_coeff_add]
    rcases List.mem_cons.1 hp with rfl | hp
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hp)

private theorem preceq_list_sum_of_forall {V : Type*} {l : List (TropPoly V)} {f : TropPoly V}
    (hl : ∀ p ∈ l, preceq f p) : preceq f l.sum := by
  intro m
  induction l with
  | nil => simp [MinTropical.le_zero]
  | cons a t ih =>
    rw [List.sum_cons, trop_coeff_add]
    exact le_min (hl a List.mem_cons_self m) (ih fun p hp => hl p (List.mem_cons_of_mem _ hp))

private theorem preceq_validStep_lhs {V : Type*} [DecidableEq V]
    {F : List (TropIneq V)} {f g : TropPoly V}
    {s : AlgStep V} (hs : s ∈ reconstructValidSteps F f g) :
    preceq f (s.term.toPoly * s.ineq.1) := by
  rw [reconstructValidSteps, List.mem_filterMap] at hs
  obtain ⟨⟨I, α⟩, _, hval⟩ := hs
  dsimp only at hval
  split_ifs at hval with hcond
  simp only [Option.some.injEq] at hval
  subst hval
  dsimp only [TropTerm.ofRatMonom_def]
  intro m
  rw [TropTerm.coeff_toPoly_mul']
  split_ifs with hα
  · rcases eq_or_ne (I.1.coeff (m - α)) 0 with h0 | h0
    · simp [h0, MinTropical.le_zero]
    · have hmI : m - α ∈ I.1.support := MvPolynomial.mem_support_iff.2 h0
      have hmf : m ∈ f.support := by
        simpa [add_tsub_cancel_of_le hα] using hcond.1 (m - α) hmI
      have hdiff_mem : (f.coeff (α + (m - α))).untrop.untopD 0 -
          (I.1.coeff (m - α)).untrop.untopD 0 ∈ stepDiffs f g I α :=
        List.mem_append_left _ (List.mem_map.2 ⟨m - α, Finset.mem_toList.2 hmI, rfl⟩)
      have hdiff_le := mem_le_listMaxRat hdiff_mem
      have hm_eq : α + (m - α) = m := add_tsub_cancel_of_le hα
      rw [hm_eq] at hdiff_le
      rw [untrop_untopD_of_mem_support hmf, untrop_untopD_of_mem_support hmI]
      change ofRat ((f.coeff m).untrop.untopD 0) ≤
        ofRat (listMaxRat (stepDiffs f g I α)) * ofRat ((I.1.coeff (m - α)).untrop.untopD 0)
      rw [← ofRat_add, ofRat_le_ofRat]
      linarith
  · simp [MinTropical.le_zero]

private theorem preceq_validStep_rhs {V : Type*} [DecidableEq V]
    {F : List (TropIneq V)} {f g : TropPoly V}
    {s : AlgStep V} (hs : s ∈ reconstructValidSteps F f g) :
    preceq g (s.term.toPoly * s.ineq.2) := by
  rw [reconstructValidSteps, List.mem_filterMap] at hs
  obtain ⟨⟨I, α⟩, _, hval⟩ := hs
  dsimp only at hval
  split_ifs at hval with hcond
  simp only [Option.some.injEq] at hval
  subst hval
  dsimp only [TropTerm.ofRatMonom_def]
  intro m
  rw [TropTerm.coeff_toPoly_mul']
  split_ifs with hα
  · rcases eq_or_ne (I.2.coeff (m - α)) 0 with h0 | h0
    · simp [h0, MinTropical.le_zero]
    · have hmI : m - α ∈ I.2.support := MvPolynomial.mem_support_iff.2 h0
      have hmg : m ∈ g.support := by
        simpa [add_tsub_cancel_of_le hα] using hcond.2.1 (m - α) hmI
      have hdiff_mem : (g.coeff (α + (m - α))).untrop.untopD 0 -
          (I.2.coeff (m - α)).untrop.untopD 0 ∈ stepDiffs f g I α :=
        List.mem_append_right _ (List.mem_map.2 ⟨m - α, Finset.mem_toList.2 hmI, rfl⟩)
      have hdiff_le := mem_le_listMaxRat hdiff_mem
      have hm_eq : α + (m - α) = m := add_tsub_cancel_of_le hα
      rw [hm_eq] at hdiff_le
      rw [untrop_untopD_of_mem_support hmg, untrop_untopD_of_mem_support hmI]
      change ofRat ((g.coeff m).untrop.untopD 0) ≤
        ofRat (listMaxRat (stepDiffs f g I α)) * ofRat ((I.2.coeff (m - α)).untrop.untopD 0)
      rw [← ofRat_add, ofRat_le_ofRat]
      linarith
  · simp [MinTropical.le_zero]

private theorem preceq_of_validStep_orig {V : Type*} [DecidableEq V]
    {F : List (TropIneq V)} {f g : TropPoly V}
    (comb₀ : AlgCombination V) (huses : comb₀.UsesFrom {I | I ∈ F})
    (hlhs : comb₀.lhs = f) (hrhs : comb₀.rhs = g)
    {s₀ : AlgStep V} (hs₀ : s₀ ∈ comb₀.steps) (hfin : s₀.term.IsFinite)
    (hne : s₀.ineq.1.support.Nonempty ∨ s₀.ineq.2.support.Nonempty) :
    ∃ s ∈ reconstructValidSteps F f g,
      preceq (s.term.toPoly * s.ineq.1) (s₀.term.toPoly * s₀.ineq.1) ∧
      preceq (s.term.toPoly * s.ineq.2) (s₀.term.toPoly * s₀.ineq.2) := by
  obtain ⟨c₀, hc₀⟩ := WithTop.ne_top_iff_exists.1 hfin
  have hI_mem : s₀.ineq ∈ F := huses s₀ hs₀
  have hf_le : preceq f (s₀.term.toPoly * s₀.ineq.1) := by
    intro m
    rw [← hlhs]
    exact list_sum_coeff_le_mem (List.mem_map.2 ⟨s₀, hs₀, rfl⟩) m
  have hg_le : preceq g (s₀.term.toPoly * s₀.ineq.2) := by
    intro m
    rw [← hrhs]
    exact list_sum_coeff_le_mem (List.mem_map.2 ⟨s₀, hs₀, rfl⟩) m
  have hsub1 : ∀ m ∈ s₀.ineq.1.support, s₀.term.monom + m ∈ f.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff]
    intro hz
    have hle := hf_le (s₀.term.monom + m)
    rw [hz] at hle
    have h0 : (s₀.term.toPoly * s₀.ineq.1).coeff (s₀.term.monom + m) = 0 :=
      le_antisymm (MinTropical.le_zero _) hle
    rw [TropTerm.coeff_toPoly_mul, ← hc₀] at h0
    exact mul_ne_zero (ofRat_ne_zero c₀) (MvPolynomial.mem_support_iff.1 hm) h0
  have hsub2 : ∀ m ∈ s₀.ineq.2.support, s₀.term.monom + m ∈ g.support := by
    intro m hm
    rw [MvPolynomial.mem_support_iff]
    intro hz
    have hle := hg_le (s₀.term.monom + m)
    rw [hz] at hle
    have h0 : (s₀.term.toPoly * s₀.ineq.2).coeff (s₀.term.monom + m) = 0 :=
      le_antisymm (MinTropical.le_zero _) hle
    rw [TropTerm.coeff_toPoly_mul, ← hc₀] at h0
    exact mul_ne_zero (ofRat_ne_zero c₀) (MvPolynomial.mem_support_iff.1 hm) h0
  have hcand : (s₀.ineq, s₀.term.monom) ∈ reconstructCandPairs F f g := by
    rw [reconstructCandPairs, List.mem_flatMap]
    refine ⟨s₀.ineq, hI_mem, List.mem_append.2 ?_⟩
    rcases hne with ⟨mI, hmI⟩ | ⟨mI, hmI⟩
    · left
      rw [List.mem_flatMap]
      refine ⟨s₀.term.monom + mI, Finset.mem_toList.2 (hsub1 mI hmI), List.mem_filterMap.2 ?_⟩
      refine ⟨mI, Finset.mem_toList.2 hmI, ?_⟩
      split_ifs with hle
      · rw [add_tsub_cancel_right]
      · exact absurd le_add_self hle
    · right
      rw [List.mem_flatMap]
      refine ⟨s₀.term.monom + mI, Finset.mem_toList.2 (hsub2 mI hmI), List.mem_filterMap.2 ?_⟩
      refine ⟨mI, Finset.mem_toList.2 hmI, ?_⟩
      split_ifs with hle
      · rw [add_tsub_cancel_right]
      · exact absurd le_add_self hle
  let cStar := listMaxRat (stepDiffs f g s₀.ineq s₀.term.monom)
  let s : AlgStep V := ⟨TropTerm.ofRatMonom cStar s₀.term.monom, s₀.ineq⟩
  have hs_mem : s ∈ reconstructValidSteps F f g := by
    rw [reconstructValidSteps, List.mem_filterMap]
    refine ⟨⟨s₀.ineq, s₀.term.monom⟩, hcand, ?_⟩
    dsimp only
    split_ifs with hc
    · rfl
    · exact absurd ⟨hsub1, hsub2, hne⟩ hc
  have hdiffs_ne : stepDiffs f g s₀.ineq s₀.term.monom ≠ [] := by
    rcases hne with ⟨mI, hmI⟩ | ⟨mI, hmI⟩
    · intro h
      have : (f.coeff (s₀.term.monom + mI)).untrop.untopD 0 -
          (s₀.ineq.1.coeff mI).untrop.untopD 0 ∈ stepDiffs f g s₀.ineq s₀.term.monom :=
        List.mem_append_left _ (List.mem_map.2 ⟨mI, Finset.mem_toList.2 hmI, rfl⟩)
      rw [h] at this
      simp at this
    · intro h
      have : (g.coeff (s₀.term.monom + mI)).untrop.untopD 0 -
          (s₀.ineq.2.coeff mI).untrop.untopD 0 ∈ stepDiffs f g s₀.ineq s₀.term.monom :=
        List.mem_append_right _ (List.mem_map.2 ⟨mI, Finset.mem_toList.2 hmI, rfl⟩)
      rw [h] at this
      simp at this
  have hcStar_le : cStar ≤ c₀ := by
    refine listMaxRat_le hdiffs_ne fun d hd => ?_
    rw [stepDiffs, List.mem_append] at hd
    rcases hd with hd | hd <;> rw [List.mem_map] at hd <;> obtain ⟨m, hm, rfl⟩ := hd
    · have hmI := Finset.mem_toList.1 hm
      have hmf := hsub1 m hmI
      have hle := hf_le (s₀.term.monom + m)
      rw [TropTerm.coeff_toPoly_mul, ← hc₀, untrop_untopD_of_mem_support hmf,
        untrop_untopD_of_mem_support hmI] at hle
      change ofRat ((f.coeff (s₀.term.monom + m)).untrop.untopD 0) ≤
        ofRat c₀ * ofRat ((s₀.ineq.1.coeff m).untrop.untopD 0) at hle
      rw [← ofRat_add, ofRat_le_ofRat] at hle
      linarith
    · have hmI := Finset.mem_toList.1 hm
      have hmg := hsub2 m hmI
      have hle := hg_le (s₀.term.monom + m)
      rw [TropTerm.coeff_toPoly_mul, ← hc₀, untrop_untopD_of_mem_support hmg,
        untrop_untopD_of_mem_support hmI] at hle
      change ofRat ((g.coeff (s₀.term.monom + m)).untrop.untopD 0) ≤
        ofRat c₀ * ofRat ((s₀.ineq.2.coeff m).untrop.untopD 0) at hle
      rw [← ofRat_add, ofRat_le_ofRat] at hle
      linarith
  have hterm_le : preceq s.term.toPoly s₀.term.toPoly := by
    intro m
    rw [TropTerm.toPoly_ofRatMonom, TropTerm.toPoly_def, ← hc₀]
    change (monomial s₀.term.monom (ofRat cStar)).coeff m ≤
      (monomial s₀.term.monom (ofRat c₀)).coeff m
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · exact ofRat_le_ofRat.2 hcStar_le
    · exact le_rfl
  exact ⟨s, hs_mem, preceq_mul_right hterm_le _, preceq_mul_right hterm_le _⟩

/-- **Proposition 9 (correctness)**: `reconstructComb` uses only inequalities from `F` and
produces `(f, g)` whenever `(f, g)` is realizable from `F`. -/
theorem reconstructComb_eq {V : Type*} [DecidableEq V] (F : List (TropIneq V)) (hF : F ≠ [])
    {f g : TropPoly V} (comb₀ : AlgCombination V) (huses : comb₀.UsesFrom {I | I ∈ F})
    (hlhs : comb₀.lhs = f) (hrhs : comb₀.rhs = g) :
    let comb := reconstructComb F f g hF
    comb.UsesFrom {I | I ∈ F} ∧ comb.lhs = f ∧ comb.rhs = g := by
  dsimp only [reconstructComb]
  split_ifs with hne
  · refine ⟨fun s hs => reconstructValidSteps_usesFrom F f g hs, ?_, ?_⟩
    · have hge : preceq f
          ((reconstructValidSteps F f g).map
            fun (s : AlgStep V) => s.term.toPoly * s.ineq.1).sum :=
        preceq_list_sum_of_forall fun p hp => by
          rw [List.mem_map] at hp
          obtain ⟨s, hs, rfl⟩ := hp
          exact preceq_validStep_lhs hs
      have hle : preceq
          ((reconstructValidSteps F f g).map
            fun (s : AlgStep V) => s.term.toPoly * s.ineq.1).sum f := by
        intro m
        have hstep : ∀ s₀ ∈ comb₀.steps,
            ((reconstructValidSteps F f g).map fun (s : AlgStep V) =>
                s.term.toPoly * s.ineq.1).sum.coeff m ≤
              (s₀.term.toPoly * s₀.ineq.1).coeff m := by
          intro s₀ hs₀
          by_cases hfin : s₀.term.IsFinite
          · by_cases hneI : s₀.ineq.1.support.Nonempty ∨ s₀.ineq.2.support.Nonempty
            · obtain ⟨s, hs, hpre, _⟩ := preceq_of_validStep_orig comb₀
                huses hlhs hrhs hs₀ hfin hneI
              exact (list_sum_coeff_le_mem (p := s.term.toPoly * s.ineq.1)
                (List.mem_map.2 ⟨s, hs, rfl⟩) m).trans (hpre m)
            · simp only [not_or, Finset.not_nonempty_iff_eq_empty,
                MvPolynomial.support_eq_empty] at hneI
              simp [hneI.1, MinTropical.le_zero]
          · simp only [TropTerm.isFinite_iff, ne_eq, not_not] at hfin
            simp [TropTerm.toPoly_def, hfin, MinTropical.le_zero]
        conv_rhs => rw [← hlhs, AlgCombination.lhs_def]
        suffices ∀ l : List (AlgStep V), (∀ s₀ ∈ l,
            ((reconstructValidSteps F f g).map fun (s : AlgStep V) =>
                s.term.toPoly * s.ineq.1).sum.coeff m ≤
              (s₀.term.toPoly * s₀.ineq.1).coeff m) →
            ((reconstructValidSteps F f g).map fun (s : AlgStep V) =>
                s.term.toPoly * s.ineq.1).sum.coeff m ≤
              (l.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.1).sum.coeff m from
          this comb₀.steps hstep
        intro l hl
        induction l with
        | nil => simp [MinTropical.le_zero]
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, trop_coeff_add]
          exact le_min (hl a List.mem_cons_self)
            (ih fun s₀ hs₀ => hl s₀ (List.mem_cons_of_mem _ hs₀))
      ext m
      exact le_antisymm (hle m) (hge m)
    · have hge : preceq g
          ((reconstructValidSteps F f g).map
            fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum :=
        preceq_list_sum_of_forall fun p hp => by
          rw [List.mem_map] at hp
          obtain ⟨s, hs, rfl⟩ := hp
          exact preceq_validStep_rhs hs
      have hle : preceq
          ((reconstructValidSteps F f g).map
            fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum g := by
        intro m
        have hstep : ∀ s₀ ∈ comb₀.steps,
            ((reconstructValidSteps F f g).map fun (s : AlgStep V) =>
                s.term.toPoly * s.ineq.2).sum.coeff m ≤
              (s₀.term.toPoly * s₀.ineq.2).coeff m := by
          intro s₀ hs₀
          by_cases hfin : s₀.term.IsFinite
          · by_cases hneI : s₀.ineq.1.support.Nonempty ∨ s₀.ineq.2.support.Nonempty
            · obtain ⟨s, hs, _, hpre⟩ := preceq_of_validStep_orig comb₀
                huses hlhs hrhs hs₀ hfin hneI
              exact (list_sum_coeff_le_mem (p := s.term.toPoly * s.ineq.2)
                (List.mem_map.2 ⟨s, hs, rfl⟩) m).trans (hpre m)
            · simp only [not_or, Finset.not_nonempty_iff_eq_empty,
                MvPolynomial.support_eq_empty] at hneI
              simp [hneI.2, MinTropical.le_zero]
          · simp only [TropTerm.isFinite_iff, ne_eq, not_not] at hfin
            simp [TropTerm.toPoly_def, hfin, MinTropical.le_zero]
        conv_rhs => rw [← hrhs, AlgCombination.rhs_def]
        suffices ∀ l : List (AlgStep V), (∀ s₀ ∈ l,
            ((reconstructValidSteps F f g).map fun (s : AlgStep V) =>
                s.term.toPoly * s.ineq.2).sum.coeff m ≤
              (s₀.term.toPoly * s₀.ineq.2).coeff m) →
            ((reconstructValidSteps F f g).map fun (s : AlgStep V) =>
                s.term.toPoly * s.ineq.2).sum.coeff m ≤
              (l.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum.coeff m from
          this comb₀.steps hstep
        intro l hl
        induction l with
        | nil => simp [MinTropical.le_zero]
        | cons a t ih =>
          rw [List.map_cons, List.sum_cons, trop_coeff_add]
          exact le_min (hl a List.mem_cons_self)
            (ih fun s₀ hs₀ => hl s₀ (List.mem_cons_of_mem _ hs₀))
      ext m
      exact le_antisymm (hle m) (hge m)
  · have hzero_f : f = 0 := by
      have hall : ∀ s₀ ∈ comb₀.steps, s₀.term.toPoly * s₀.ineq.1 = 0 := by
        intro s₀ hs₀
        by_cases hfin : s₀.term.IsFinite
        · by_cases hneI : s₀.ineq.1.support.Nonempty ∨ s₀.ineq.2.support.Nonempty
          · obtain ⟨s, hs, _⟩ := preceq_of_validStep_orig comb₀ huses hlhs hrhs hs₀ hfin hneI
            rw [not_not.1 hne] at hs
            simp at hs
          · simp only [not_or, Finset.not_nonempty_iff_eq_empty,
              MvPolynomial.support_eq_empty] at hneI
            simp [hneI.1]
        · simp only [TropTerm.isFinite_iff, ne_eq, not_not] at hfin
          simp [TropTerm.toPoly_def, hfin]
      rw [← hlhs, AlgCombination.lhs_def]
      suffices ∀ l : List (AlgStep V), (∀ s₀ ∈ l, s₀.term.toPoly * s₀.ineq.1 = 0) →
          (l.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.1).sum = 0 from
        this comb₀.steps hall
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, hl a List.mem_cons_self, zero_add]
        exact ih fun s₀ hs₀ => hl s₀ (List.mem_cons_of_mem _ hs₀)
    have hzero_g : g = 0 := by
      have hall : ∀ s₀ ∈ comb₀.steps, s₀.term.toPoly * s₀.ineq.2 = 0 := by
        intro s₀ hs₀
        by_cases hfin : s₀.term.IsFinite
        · by_cases hneI : s₀.ineq.1.support.Nonempty ∨ s₀.ineq.2.support.Nonempty
          · obtain ⟨s, hs, _⟩ := preceq_of_validStep_orig comb₀ huses hlhs hrhs hs₀ hfin hneI
            rw [not_not.1 hne] at hs
            simp at hs
          · simp only [not_or, Finset.not_nonempty_iff_eq_empty,
              MvPolynomial.support_eq_empty] at hneI
            simp [hneI.2]
        · simp only [TropTerm.isFinite_iff, ne_eq, not_not] at hfin
          simp [TropTerm.toPoly_def, hfin]
      rw [← hrhs, AlgCombination.rhs_def]
      suffices ∀ l : List (AlgStep V), (∀ s₀ ∈ l, s₀.term.toPoly * s₀.ineq.2 = 0) →
          (l.map fun (s : AlgStep V) => s.term.toPoly * s.ineq.2).sum = 0 from
        this comb₀.steps hall
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, hl a List.mem_cons_self, zero_add]
        exact ih fun s₀ hs₀ => hl s₀ (List.mem_cons_of_mem _ hs₀)
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rw [hs]
      exact List.head_mem hF
    · simp [AlgCombination.lhs_def, hzero_f]
    · simp [AlgCombination.rhs_def, hzero_g]

private theorem list_foldr_max_mono_mem {α : Type*} (f : α → ℕ) {l : List α} {a : α}
    (ha : a ∈ l) : f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · simp
    · exact (ih ha).trans (by simp)

private theorem length_flatMap_le_sum {α β : Type*} (l : List α) (g : α → List β) (k : ℕ)
    (hk : ∀ a ∈ l, (g a).length ≤ k) : (l.flatMap g).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm ((g a).length)]
    exact Nat.add_le_add (ih fun b hb => hk b (List.mem_cons_of_mem _ hb))
      (hk a List.mem_cons_self)

private theorem length_filterMap_le {α β : Type*} (l : List α) (g : α → Option β) :
    (l.filterMap g).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filterMap_cons]
    cases g a with
    | none => exact ih.trans (Nat.le_succ _)
    | some b => exact Nat.succ_le_succ ih

/-- **Proposition 9 (polynomial complexity bounds)**: term-count, tropical degree, and
coefficient bit-size bounds for `reconstructComb`. -/
theorem reconstructComb_bounds {V : Type*} [DecidableEq V] (F : List (TropIneq V))
    (hF : F ≠ []) (f g : TropPoly V) :
    let comb := reconstructComb F f g hF
    comb.size ≤ F.length * ((numTerms f + numTerms g) * sysMaxTerms F) + 1 ∧
      ∀ s ∈ comb.steps,
        s.term.degTr ≤ max (degTr f) (degTr g) ∧
        tropValBitSize (MinTropical.trop s.term.coeff) ≤
          2 * (max (polyMaxBitSize f) (polyMaxBitSize g) + sysMaxBitSize F) + 1 := by
  dsimp only [reconstructComb]
  split_ifs with hne
  · refine ⟨?_, ?_⟩
    · have hvalid_le : (reconstructValidSteps F f g).length ≤
          (reconstructCandPairs F f g).length :=
        length_filterMap_le _ _
      have hcand_le : (reconstructCandPairs F f g).length ≤
          F.length * ((numTerms f + numTerms g) * sysMaxTerms F) := by
        rw [reconstructCandPairs]
        refine length_flatMap_le_sum F _ ((numTerms f + numTerms g) * sysMaxTerms F) fun I hI => ?_
        rw [List.length_append]
        have hI1 : numTerms I.1 ≤ sysMaxTerms F := by
          rw [sysMaxTerms_def]
          exact (le_max_left _ _).trans (list_foldr_max_mono_mem
            (fun J : TropIneq V => max (numTerms J.1) (numTerms J.2)) hI)
        have hI2 : numTerms I.2 ≤ sysMaxTerms F := by
          rw [sysMaxTerms_def]
          exact (le_max_right _ _).trans (list_foldr_max_mono_mem
            (fun J : TropIneq V => max (numTerms J.1) (numTerms J.2)) hI)
        have h1 : (f.support.toList.flatMap fun mf =>
            I.1.support.toList.filterMap fun mI =>
              if mI ≤ mf then some (I, mf - mI) else none).length ≤
            numTerms f * sysMaxTerms F := by
          have hlen1 := length_flatMap_le_sum f.support.toList (fun mf =>
            I.1.support.toList.filterMap fun mI =>
              if mI ≤ mf then some (I, mf - mI) else none) (sysMaxTerms F) fun mf _ =>
            (length_filterMap_le _ _).trans (by simpa [numTerms_def,
              Finset.length_toList] using hI1)
          simpa [numTerms_def, Finset.length_toList] using hlen1
        have h2 : (g.support.toList.flatMap fun mg =>
            I.2.support.toList.filterMap fun mI =>
              if mI ≤ mg then some (I, mg - mI) else none).length ≤
            numTerms g * sysMaxTerms F := by
          have hlen2 := length_flatMap_le_sum g.support.toList (fun mg =>
            I.2.support.toList.filterMap fun mI =>
              if mI ≤ mg then some (I, mg - mI) else none) (sysMaxTerms F) fun mg _ =>
            (length_filterMap_le _ _).trans (by simpa [numTerms_def,
              Finset.length_toList] using hI2)
          simpa [numTerms_def, Finset.length_toList] using hlen2
        rw [Nat.add_mul]
        exact Nat.add_le_add h1 h2
      exact (hvalid_le.trans hcand_le).trans (Nat.le_succ _)
    · intro s hs
      change s ∈ reconstructValidSteps F f g at hs
      rw [reconstructValidSteps, List.mem_filterMap] at hs
      obtain ⟨⟨I, α⟩, hcand, hval⟩ := hs
      dsimp only at hval
      split_ifs at hval with hcond
      simp only [Option.some.injEq] at hval
      rw [← hval]
      rw [reconstructCandPairs, List.mem_flatMap] at hcand
      obtain ⟨I', hI', hcand'⟩ := hcand
      have hI : I ∈ F := by
        rcases List.mem_append.1 hcand' with h | h <;> rw [List.mem_flatMap] at h <;>
          obtain ⟨_, _, hm⟩ := h <;> rw [List.mem_filterMap] at hm <;> obtain ⟨_, _, hite⟩ := hm <;>
          split_ifs at hite <;> simp_all
      constructor
      · have hdeg_le : ∀ {p : TropPoly V} {m : V →₀ ℕ}, m ∈ p.support → α ≤ m →
            (TropTerm.ofRatMonom (listMaxRat (stepDiffs f g I α)) α).degTr ≤ degTr p := by
          intro p m hm hα
          change (α.sum fun _ k => k) ≤ p.totalDegree
          have hsum_le : (α.sum fun _ k => k) ≤ (m.sum fun _ k => k) := by
            classical
            simp only [Finsupp.sum]
            have hsub : α.support ⊆ m.support := Finsupp.support_mono hα
            exact (Finset.sum_le_sum fun v _ => hα v).trans (Finset.sum_le_sum_of_subset hsub)
          exact hsum_le.trans (MvPolynomial.le_totalDegree hm)
        rcases hcond.2.2 with ⟨mI, hmI⟩ | ⟨mI, hmI⟩
        · have hmf := hcond.1 mI hmI
          exact (hdeg_le hmf le_self_add).trans (le_max_left _ _)
        · have hmg := hcond.2.1 mI hmI
          exact (hdeg_le hmg le_self_add).trans (le_max_right _ _)
      · have hdiffs_ne : stepDiffs f g I α ≠ [] := by
          rcases hcond.2.2 with ⟨mI, hmI⟩ | ⟨mI, hmI⟩
          · intro h
            have : (f.coeff (α + mI)).untrop.untopD 0 -
                (I.1.coeff mI).untrop.untopD 0 ∈ stepDiffs f g I α :=
              List.mem_append_left _ (List.mem_map.2 ⟨mI, Finset.mem_toList.2 hmI, rfl⟩)
            rw [h] at this
            simp at this
          · intro h
            have : (g.coeff (α + mI)).untrop.untopD 0 -
                (I.2.coeff mI).untrop.untopD 0 ∈ stepDiffs f g I α :=
              List.mem_append_right _ (List.mem_map.2 ⟨mI, Finset.mem_toList.2 hmI, rfl⟩)
            rw [h] at this
            simp at this
        have hmem := listMaxRat_mem hdiffs_ne
        change tropValBitSize (ofRat (listMaxRat (stepDiffs f g I α))) ≤ _
        rw [tropValBitSize_ofRat]
        rw [stepDiffs, List.mem_append] at hmem
        rcases hmem with hmem | hmem <;> rw [List.mem_map] at hmem <;>
          obtain ⟨mI, hmI, heq⟩ := hmem
        · have hmI' := Finset.mem_toList.1 hmI
          have hmf := hcond.1 mI hmI'
          rw [stepDiffs]
          rw [← heq]
          refine (ratBitSize_sub_le _ _).trans ?_
          have hp1 : ratBitSize ((f.coeff (α + mI)).untrop.untopD 0) ≤ polyMaxBitSize f := by
            rw [← tropValBitSize_ofRat, ← untrop_untopD_of_mem_support hmf, polyMaxBitSize_def]
            exact Finset.le_sup (f := fun d => tropValBitSize (f.coeff d)) hmf
          have hp2 : ratBitSize ((I.1.coeff mI).untrop.untopD 0) ≤ sysMaxBitSize F := by
            rw [← tropValBitSize_ofRat, ← untrop_untopD_of_mem_support hmI', sysMaxBitSize_def]
            have hle1 : tropValBitSize (I.1.coeff mI) ≤ polyMaxBitSize I.1 := by
              rw [polyMaxBitSize_def]
              exact Finset.le_sup (f := fun d => tropValBitSize (I.1.coeff d)) hmI'
            exact (hle1.trans (le_max_left _ _)).trans (list_foldr_max_mono_mem
              (fun J : TropIneq V => max (polyMaxBitSize J.1) (polyMaxBitSize J.2)) hI)
          omega
        · have hmI' := Finset.mem_toList.1 hmI
          have hmg := hcond.2.1 mI hmI'
          rw [stepDiffs]
          rw [← heq]
          refine (ratBitSize_sub_le _ _).trans ?_
          have hp1 : ratBitSize ((g.coeff (α + mI)).untrop.untopD 0) ≤ polyMaxBitSize g := by
            rw [← tropValBitSize_ofRat, ← untrop_untopD_of_mem_support hmg, polyMaxBitSize_def]
            exact Finset.le_sup (f := fun d => tropValBitSize (g.coeff d)) hmg
          have hp2 : ratBitSize ((I.2.coeff mI).untrop.untopD 0) ≤ sysMaxBitSize F := by
            rw [← tropValBitSize_ofRat, ← untrop_untopD_of_mem_support hmI', sysMaxBitSize_def]
            have hle2 : tropValBitSize (I.2.coeff mI) ≤ polyMaxBitSize I.2 := by
              rw [polyMaxBitSize_def]
              exact Finset.le_sup (f := fun d => tropValBitSize (I.2.coeff d)) hmI'
            exact (hle2.trans (le_max_right _ _)).trans (list_foldr_max_mono_mem
              (fun J : TropIneq V => max (polyMaxBitSize J.1) (polyMaxBitSize J.2)) hI)
          omega
  · simp [AlgCombination.size_def, TropTerm.degTr_def, TropTerm.const_def]


end Papers.lipics_stacs_2025_8
