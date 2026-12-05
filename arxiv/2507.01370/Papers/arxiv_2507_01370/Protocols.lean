module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Norris, "Dose-Escalation Trial
   Protocols that Extend Naturally to Admit Titration", arXiv:2507.01370,
   https://arxiv.org/abs/2507.01370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Hom.GaloisCascade
public import PaperLib.Order.Hom.RightKan
public import Papers.arxiv_2507_01370.Characterization
public import Papers.arxiv_2507_01370.ThreePlusThree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dose-Escalation Protocols via Right Kan Extensions and Lower Galois Cascades

This module formalizes Section 3.5 (`D = 2` `Q₁` vs `Q₂` rectification), Section 4
(`\label{sec-dep}`: incremental enrollments, monotone rectification, right Kan extensions, and
lower Galois enrollments), and Section 5 (`D = 3` `Q₂` `3+3` fiber maximals `FMColumn`, right
adjoint `Gs`, and strict safety hierarchy) of David C. Norris, *Dose-Escalation Trial Protocols
that Extend Naturally to Admit Titration* (`arXiv:2507.01370v1`,
`escatology.tex`), under standard Lean axioms.

## Main declarations

- Section 4: `DoseLevel`, `IncrementalEnrollment`, `incrementalEnrollmentEquivFunctor`,
  `rectifyProtocol`, `rightKanProtocol`, `rightKanProtocol_le_on`, `rightKanProtocol_rectify`,
  `le_rightKanProtocol_iff`, `rightKanProtocol_isPointwiseRightKanExtension`,
  `rightKanProtocol_eq_pointwiseRightKanExtension_obj`, `rightKanProtocol_le_castSucc_iff`,
  `rightKanProtocol_eq_castSucc_iff_maximals`, `rightKanProtocol_eq_last_iff_maximals`,
  `galoisEnrollment`, `galoisEnrollment_le_castSucc_iff`, `galoisEnrollment_eq_castSucc_iff`,
  `galoisEnrollment_eq_last_iff`, `galoisConnection_withTop_galoisEnrollment`,
  `not_exists_untopped_galoisEnrollment`, `forall_galoisEnrollment_le_iff`,
  `cautious_galoisEnrollment_of_isLUB`, `exact_fiber_join_not_monotone_Q1`.
- Section 3.5: `accessibleSet33Two`, `recFun33Two`, `flawTwoLow1`, `flawTwoLow2`,
  `twoDoseQ1_fiber_maximals_zero`, `twoDoseQ1_fiber_maximals_one`,
  `twoDoseQ2_fiber_maximals_zero`, `twoDoseQ2_fiber_maximals_one`,
  `rectifyProtocol_two_Q1_eq_iff`, `rectifyProtocol_two_Q2_eq_iff`,
  `rectifyProtocol_two_Q1_lt_iff`, `rectifyProtocol_two_Q2_lt_iff`,
  `accessible33Two_Q2_strictly_refines_Q1`.
- Section 5: `accessibleSet33Three`, `recFun33Three`, `fm0_0`, `fm1_0`, `fm1_1`, `fm2_0`, `fm2_1`,
  `threeDose_fiber_maximals_zero`, `threeDose_fiber_maximals_one`, `threeDose_fiber_maximals_two`,
  `rightKan33Three_eq_zero_iff`, `rightKan33Three_eq_one_iff`, `rightKan33Three_eq_two_iff`,
  `rightKan33Three_eq_three_iff`, `threeDoseG`, `threeDoseG_chain`, `threeDoseG_isLUB_fiber`,
  `threeDoseG_isLUB_sublevel`, `galoisEnrollment_threeDoseG_le_rightKan`,
  `galoisEnrollment_threeDoseG_lt_rightKan_witness`, `rightKan_threeDose_lt_raw_witness`.

## Formalization Notes

- In Section 4 (`arXiv:2507.01370v1`), a lower Galois enrollment is stated as an adjunction
  `E ⊣ G` with `G : 𝒟 → 𝒬` satisfying `E(q) ≤ d ↔ q ⪯ G(d)` for all `d ∈ {0, ..., D}`. Because
  `TallySpace D r` (`D > 0, r > 0`) has no greatest element, no untopped `GaloisConnection`
  between `TallySpace D r` and `Fin (D + 1)` exists (`not_exists_untopped_galoisEnrollment`);
  adjoining `⊤` to `TallySpace D r` yields the exact `GaloisConnection` for the `D`-parameter
  cascade (`galoisConnection_withTop_galoisEnrollment`).
- In Section 4 (`\label{g-via-join}`, `arXiv:2507.01370v1`), the threshold join is written as the
  exact fiber join `g_d = ⋁ F⁻¹(d)` rather than the downward-closed level-set join
  `g_d = ⋁ F⁻¹(↓ d)`. Exact fiber joins need not be monotone or cautious even on a two-point
  monotone map in `Q₁` (`exact_fiber_join_not_monotone_Q1`), whereas level-set joins are always
  monotone and cautious (`cautious_galoisEnrollment_of_isLUB`), and coincide with exact fiber
  joins on the 3-dose `3+3` protocol in `Q₂` (`threeDoseG_isLUB_fiber`,
  `threeDoseG_isLUB_sublevel`).
-/

@[expose] public section

namespace Papers.arxiv_2507_01370

/-! ### 0. Private Helpers for Fast Order and Trie Verification -/

section Helpers

private theorem isLUB_of_subset_of_isLUB {P : Type*} [Preorder P] {W S : Set P} {u : P}
    (hWS : W ⊆ S) (hW : IsLUB W u) (hS : ∀ x ∈ S, x ≤ u) : IsLUB S u :=
  ⟨hS, fun _ hy ↦ hW.2 fun _ hx ↦ hy (hWS hx)⟩

private theorem maximals_eq_singleton_of_upper {P : Type*} [PartialOrder P] {S : Set P} {m : P}
    (hm : m ∈ S) (hub : ∀ x ∈ S, x ≤ m) : {q : P | Maximal (· ∈ S) q} = {m} := by
  ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun hq ↦ le_antisymm (hub q hq.1) (hq.2 hm (hub q hq.1)),
    fun h ↦ h ▸ ⟨hm, fun y hy _ ↦ hub y hy⟩⟩

private theorem maximals_eq_pair_of_upper {P : Type*} [PartialOrder P] {S : Set P} {m₁ m₂ : P}
    (h1 : m₁ ∈ S) (h2 : m₂ ∈ S) (h12 : ¬ m₁ ≤ m₂) (h21 : ¬ m₂ ≤ m₁)
    (hub : ∀ x ∈ S, x ≤ m₁ ∨ x ≤ m₂) : {q : P | Maximal (· ∈ S) q} = {m₁, m₂} := by
  ext q; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hq ↦ (hub q hq.1).imp (fun h ↦ le_antisymm h (hq.2 h1 h))
    (fun h ↦ le_antisymm h (hq.2 h2 h)), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨h1, fun y hy hle ↦ (hub y hy).elim id fun h ↦ absurd (hle.trans h) h12⟩
  · exact ⟨h2, fun y hy hle ↦ (hub y hy).elim (fun h ↦ absurd (hle.trans h) h21) id⟩

private theorem maximals_eq_triple_of_upper {P : Type*} [PartialOrder P] {S : Set P}
    {m₁ m₂ m₃ : P} (h1 : m₁ ∈ S) (h2 : m₂ ∈ S) (h3 : m₃ ∈ S)
    (h12 : ¬ m₁ ≤ m₂) (h13 : ¬ m₁ ≤ m₃) (h21 : ¬ m₂ ≤ m₁) (h23 : ¬ m₂ ≤ m₃)
    (h31 : ¬ m₃ ≤ m₁) (h32 : ¬ m₃ ≤ m₂) (hub : ∀ x ∈ S, x ≤ m₁ ∨ x ≤ m₂ ∨ x ≤ m₃) :
    {q : P | Maximal (· ∈ S) q} = {m₁, m₂, m₃} := by
  ext q; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hq
    rcases hub q hq.1 with h | h | h
    · exact Or.inl (le_antisymm h (hq.2 h1 h))
    · exact Or.inr (Or.inl (le_antisymm h (hq.2 h2 h)))
    · exact Or.inr (Or.inr (le_antisymm h (hq.2 h3 h)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨h1, fun y hy hle ↦ (hub y hy).elim id fun h ↦
        h.elim (fun h ↦ absurd (hle.trans h) h12) (fun h ↦ absurd (hle.trans h) h13)⟩
    · exact ⟨h2, fun y hy hle ↦ (hub y hy).elim (fun h ↦ absurd (hle.trans h) h21) fun h ↦
        h.elim id (fun h ↦ absurd (hle.trans h) h23)⟩
    · exact ⟨h3, fun y hy hle ↦ (hub y hy).elim (fun h ↦ absurd (hle.trans h) h31) fun h ↦
        h.elim (fun h ↦ absurd (hle.trans h) h32) id⟩

private theorem toxicityProfile_two_zero (q : Fin 2 → Tally) : toxicityProfile q 0 = (q 0).tox :=
  toxicityProfile_zero_apply q
private theorem toxicityProfile_two_one (q : Fin 2 → Tally) :
    toxicityProfile q 1 = (q 0).tox + (q 1).tox := by
  simpa [toxicityProfile_zero_apply] using
    toxicityProfile_eq_add_pred q (d := (1 : Fin 2)) (by decide)
private theorem netDoseIntensity_two_one (q : Fin 2 → Tally) :
    netDoseIntensity q 1 = (q 1).total := by
  simpa [netDoseIntensity_def] using doseIntensity_last (D := 2) (fun j ↦ (q j).total)
private theorem netDoseIntensity_two_zero (q : Fin 2 → Tally) :
    netDoseIntensity q 0 = (q 0).total + (q 1).total := by
  rw [netDoseIntensity_def, doseIntensity_eq_add_succ (fun j : Fin 2 ↦ (q j).total) (d := 0)
    (by decide)]
  exact congrArg ((q 0).total + ·) (netDoseIntensity_two_one q)

private def leBool2 (r : ℕ) (t0 t1 s0 s1 : Tally) : Bool :=
  decide (s0.tox ≤ t0.tox) && decide (s0.tox + s1.tox ≤ t0.tox + t1.tox) &&
    decide (t0.total + t1.total ≤ s0.total + s1.total +
      (1 + r) * (t0.tox + t1.tox - (s0.tox + s1.tox))) &&
    decide (t1.total ≤ s1.total + (1 + r) * (t0.tox + t1.tox - (s0.tox + s1.tox)))

private theorem leBool2_eq_true_iff (r : ℕ) [NeZero r] (q₁ q₂ : Fin 2 → Tally) :
    leBool2 r (q₁ 0) (q₁ 1) (q₂ 0) (q₂ 1) = true ↔ leR 2 r q₁ q₂ := by
  rw [leR_iff_intensity_profile]
  have hlast : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ : Fin 2) = 1 := rfl
  simp only [hlast, leBool2, Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_two,
    toxicityProfile_two_zero, toxicityProfile_two_one, netDoseIntensity_two_zero,
    netDoseIntensity_two_one]
  tauto

private theorem tallySpace_le_iff_leBool2 {r : ℕ} [NeZero r] (q₁ q₂ : TallySpace 2 r) :
    q₁ ≤ q₂ ↔ leBool2 r (q₁.toFun 0) (q₁.toFun 1) (q₂.toFun 0) (q₂.toFun 1) = true :=
  (leBool2_eq_true_iff r q₁.toFun q₂.toFun).symm

private theorem toxicityProfile_three_zero (q : Fin 3 → Tally) :
    toxicityProfile q 0 = (q 0).tox := toxicityProfile_zero_apply q
private theorem toxicityProfile_three_one (q : Fin 3 → Tally) :
    toxicityProfile q 1 = (q 0).tox + (q 1).tox := by
  simpa [toxicityProfile_zero_apply] using
    toxicityProfile_eq_add_pred q (d := (1 : Fin 3)) (by decide)
private theorem toxicityProfile_three_two (q : Fin 3 → Tally) :
    toxicityProfile q 2 = (q 0).tox + (q 1).tox + (q 2).tox := by
  simpa [toxicityProfile_three_one] using
    toxicityProfile_eq_add_pred q (d := (2 : Fin 3)) (by decide)
private theorem netDoseIntensity_three_two (q : Fin 3 → Tally) :
    netDoseIntensity q 2 = (q 2).total := by
  simpa [netDoseIntensity_def] using doseIntensity_last (D := 3) (fun j ↦ (q j).total)
private theorem netDoseIntensity_three_one (q : Fin 3 → Tally) :
    netDoseIntensity q 1 = (q 1).total + (q 2).total := by
  rw [netDoseIntensity_def, doseIntensity_eq_add_succ (fun j : Fin 3 ↦ (q j).total) (d := 1)
    (by decide)]
  exact congrArg ((q 1).total + ·) (netDoseIntensity_three_two q)
private theorem netDoseIntensity_three_zero (q : Fin 3 → Tally) :
    netDoseIntensity q 0 = (q 0).total + (q 1).total + (q 2).total := by
  rw [netDoseIntensity_def, doseIntensity_eq_add_succ (fun j : Fin 3 ↦ (q j).total) (d := 0)
    (by decide), Nat.add_assoc]
  exact congrArg ((q 0).total + ·) (netDoseIntensity_three_one q)

private def leBool3 (r : ℕ) (t0 t1 t2 s0 s1 s2 : Tally) : Bool :=
  let T1 := t0.tox + t1.tox + t2.tox
  let T2 := s0.tox + s1.tox + s2.tox
  decide (s0.tox ≤ t0.tox) && decide (s0.tox + s1.tox ≤ t0.tox + t1.tox) && decide (T2 ≤ T1) &&
    decide (t0.total + t1.total + t2.total ≤
      s0.total + s1.total + s2.total + (1 + r) * (T1 - T2)) &&
    decide (t1.total + t2.total ≤ s1.total + s2.total + (1 + r) * (T1 - T2)) &&
    decide (t2.total ≤ s2.total + (1 + r) * (T1 - T2))

private theorem leBool3_eq_true_iff (r : ℕ) [NeZero r] (q₁ q₂ : Fin 3 → Tally) :
    leBool3 r (q₁ 0) (q₁ 1) (q₁ 2) (q₂ 0) (q₂ 1) (q₂ 2) = true ↔ leR 3 r q₁ q₂ := by
  rw [leR_iff_intensity_profile]
  have hlast : (⟨3 - 1, Nat.sub_lt (NeZero.pos 3) Nat.one_pos⟩ : Fin 3) = 2 := rfl
  have hfin3 : ∀ P : Fin 3 → Prop, (∀ d : Fin 3, P d) ↔ P 0 ∧ P 1 ∧ P 2 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ d ↦ by fin_cases d <;> assumption⟩
  simp only [hlast, leBool3, Bool.and_eq_true, decide_eq_true_eq, hfin3,
    toxicityProfile_three_zero, toxicityProfile_three_one, toxicityProfile_three_two,
    netDoseIntensity_three_zero, netDoseIntensity_three_one, netDoseIntensity_three_two]
  tauto

private theorem tallySpace_le_iff_leBool3 {r : ℕ} [NeZero r] (q₁ q₂ : TallySpace 3 r) :
    q₁ ≤ q₂ ↔
      leBool3 r (q₁.toFun 0) (q₁.toFun 1) (q₁.toFun 2)
        (q₂.toFun 0) (q₂.toFun 1) (q₂.toFun 2) = true :=
  (leBool3_eq_true_iff r q₁.toFun q₂.toFun).symm

private theorem mem_toList_zero {Val : Type} {ov : TallyTrie Val 0} {q : Fin 0 → Tally} {v : Val}
    (h : (q, v) ∈ TallyTrie.toList ov) : ov = some v := by
  cases ov with
  | none => cases h
  | some w =>
    have h' : (q, v) ∈ [(Fin.elim0, w)] := h
    exact congrArg some (Prod.mk.inj (List.mem_singleton.mp h')).2.symm

private theorem mem_toList_succ_iff {Val : Type} {D : ℕ}
    {cs : List (Tally × TallyTrie Val D)} {q : Fin (D + 1) → Tally} {v : Val} :
    (q, v) ∈ TallyTrie.toList (D := D + 1) cs ↔
      ∃ p ∈ cs, ∃ e ∈ TallyTrie.toList p.2, Fin.cons p.1 e.1 = q ∧ e.2 = v := by
  change (q, v) ∈
      cs.flatMap (fun p ↦ (TallyTrie.toList p.2).map fun e ↦ (Fin.cons p.1 e.1, e.2)) ↔ _
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]

private def checkTrie2 {Val : Type} (p : Tally → Tally → Val → Bool)
    (tr : TallyTrie Val 2) : Bool :=
  tr.all fun e0 ↦ e0.2.all fun e1 ↦ match e1.2 with | none => true | some v => p e0.1 e1.1 v

private theorem checkTrie2_sound {Val : Type} {p : Tally → Tally → Val → Bool}
    {tr : TallyTrie Val 2} (h : checkTrie2 p tr = true) {q : Fin 2 → Tally} {v : Val}
    (hmem : (q, v) ∈ TallyTrie.toList tr) : p (q 0) (q 1) v = true := by
  obtain ⟨p0, hp0, e0, he0, hq0, hv0⟩ := mem_toList_succ_iff.mp hmem
  obtain ⟨p1, hp1, e1, he1, hq1, hv1⟩ := mem_toList_succ_iff.mp he0
  have hov := mem_toList_zero he1
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h p0 hp0) p1 hp1
  rw [hov] at h1
  rw [show q 0 = p0.1 by rw [← hq0]; rfl, show q 1 = p1.1 by rw [← hq0, ← hq1]; rfl,
    ← hv0, ← hv1]
  exact h1

private def checkTrie3 {Val : Type} (p : Tally → Tally → Tally → Val → Bool)
    (tr : TallyTrie Val 3) : Bool :=
  tr.all fun e0 ↦ e0.2.all fun e1 ↦ e1.2.all fun e2 ↦
    match e2.2 with | none => true | some v => p e0.1 e1.1 e2.1 v

private theorem checkTrie3_sound {Val : Type} {p : Tally → Tally → Tally → Val → Bool}
    {tr : TallyTrie Val 3} (h : checkTrie3 p tr = true) {q : Fin 3 → Tally} {v : Val}
    (hmem : (q, v) ∈ TallyTrie.toList tr) : p (q 0) (q 1) (q 2) v = true := by
  obtain ⟨p0, hp0, e0, he0, hq0, hv0⟩ := mem_toList_succ_iff.mp hmem
  obtain ⟨p1, hp1, e1, he1, hq1, hv1⟩ := mem_toList_succ_iff.mp he0
  obtain ⟨p2, hp2, e2, he2, hq2, hv2⟩ := mem_toList_succ_iff.mp he1
  have hov := mem_toList_zero he2
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h p0 hp0) p1 hp1) p2 hp2
  rw [hov] at h2
  rw [show q 0 = p0.1 by rw [← hq0]; rfl, show q 1 = p1.1 by rw [← hq0, ← hq1]; rfl,
    show q 2 = p2.1 by rw [← hq0, ← hq1, ← hq2]; rfl, ← hv0, ← hv1, ← hv2]
  exact h2

private theorem gammaCoord_two_zero_aux (f : Fin 2 → Tally) :
    gammaCoord (toDiff 2 f) 0 = -((f 0).tox : ℤ) := by
  have h : Finset.univ.filter (fun j : Fin 2 ↦ j ≤ (0 : Fin 2)) = {0} := by
    ext j; fin_cases j <;> simp
  rw [gammaCoord_apply, h, Finset.sum_singleton, deltaTox_toDiff]
private theorem gammaCoord_two_one_aux (f : Fin 2 → Tally) :
    gammaCoord (toDiff 2 f) 1 = -(((f 0).tox : ℤ) + ((f 1).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 2 ↦ j ≤ (1 : Fin 2)) = Finset.univ := by
    ext j; fin_cases j <;> simp
  rw [gammaCoord_apply, h, Fin.sum_univ_two, deltaTox_toDiff, deltaTox_toDiff]
private theorem etaCoord_two_zero_aux (r : ℕ) (f : Fin 2 → Tally) :
    etaCoord r (toDiff 2 f) 0 = (((f 0).total : ℤ) + ((f 1).total : ℤ)) -
      (1 + (r : ℤ)) * (((f 0).tox : ℤ) + ((f 1).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) ≤ j) = Finset.univ := by
    ext j; fin_cases j <;> simp
  rw [etaCoord_apply, h, Fin.sum_univ_two, deltaTotal_toDiff, deltaTotal_toDiff]
  change _ + (1 + (r : ℤ)) * gammaCoord (toDiff 2 f) 1 = _; rw [gammaCoord_two_one_aux]; ring
private theorem etaCoord_two_one_aux (r : ℕ) (f : Fin 2 → Tally) :
    etaCoord r (toDiff 2 f) 1 =
      ((f 1).total : ℤ) - (1 + (r : ℤ)) * (((f 0).tox : ℤ) + ((f 1).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 2 ↦ (1 : Fin 2) ≤ j) = {1} := by
    ext j; fin_cases j <;> simp
  rw [etaCoord_apply, h, Finset.sum_singleton, deltaTotal_toDiff]
  change _ + (1 + (r : ℤ)) * gammaCoord (toDiff 2 f) 1 = _; rw [gammaCoord_two_one_aux]; ring

private theorem gammaCoord_three_zero (f : Fin 3 → Tally) :
    gammaCoord (toDiff 3 f) 0 = -((f 0).tox : ℤ) := by
  have h : Finset.univ.filter (fun j : Fin 3 ↦ j ≤ (0 : Fin 3)) = {0} := by
    ext j; fin_cases j <;> simp
  rw [gammaCoord_apply, h, Finset.sum_singleton, deltaTox_toDiff]
private theorem gammaCoord_three_one (f : Fin 3 → Tally) :
    gammaCoord (toDiff 3 f) 1 = -(((f 0).tox : ℤ) + ((f 1).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 3 ↦ j ≤ (1 : Fin 3)) = {0, 1} := by
    ext j; fin_cases j <;> simp
  rw [gammaCoord_apply, h, Finset.sum_pair (by decide), deltaTox_toDiff, deltaTox_toDiff]
private theorem gammaCoord_three_two (f : Fin 3 → Tally) :
    gammaCoord (toDiff 3 f) 2 = -(((f 0).tox : ℤ) + ((f 1).tox : ℤ) + ((f 2).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 3 ↦ j ≤ (2 : Fin 3)) = Finset.univ := by
    ext j; fin_cases j <;> simp
  rw [gammaCoord_apply, h, Fin.sum_univ_three, deltaTox_toDiff, deltaTox_toDiff, deltaTox_toDiff]
private theorem etaCoord_three_zero (r : ℕ) (f : Fin 3 → Tally) :
    etaCoord r (toDiff 3 f) 0 = (((f 0).total : ℤ) + ((f 1).total : ℤ) + ((f 2).total : ℤ)) -
      (1 + (r : ℤ)) * (((f 0).tox : ℤ) + ((f 1).tox : ℤ) + ((f 2).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 3 ↦ (0 : Fin 3) ≤ j) = Finset.univ := by
    ext j; fin_cases j <;> simp
  rw [etaCoord_apply, h, Fin.sum_univ_three, deltaTotal_toDiff, deltaTotal_toDiff,
    deltaTotal_toDiff]
  change _ + (1 + (r : ℤ)) * gammaCoord (toDiff 3 f) 2 = _; rw [gammaCoord_three_two]; ring
private theorem etaCoord_three_one (r : ℕ) (f : Fin 3 → Tally) :
    etaCoord r (toDiff 3 f) 1 = (((f 1).total : ℤ) + ((f 2).total : ℤ)) -
      (1 + (r : ℤ)) * (((f 0).tox : ℤ) + ((f 1).tox : ℤ) + ((f 2).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 3 ↦ (1 : Fin 3) ≤ j) = {1, 2} := by
    ext j; fin_cases j <;> simp
  rw [etaCoord_apply, h, Finset.sum_pair (by decide), deltaTotal_toDiff, deltaTotal_toDiff]
  change _ + (1 + (r : ℤ)) * gammaCoord (toDiff 3 f) 2 = _; rw [gammaCoord_three_two]; ring
private theorem etaCoord_three_two (r : ℕ) (f : Fin 3 → Tally) :
    etaCoord r (toDiff 3 f) 2 = ((f 2).total : ℤ) -
      (1 + (r : ℤ)) * (((f 0).tox : ℤ) + ((f 1).tox : ℤ) + ((f 2).tox : ℤ)) := by
  have h : Finset.univ.filter (fun j : Fin 3 ↦ (2 : Fin 3) ≤ j) = {2} := by
    ext j; fin_cases j <;> simp
  rw [etaCoord_apply, h, Finset.sum_singleton, deltaTotal_toDiff]
  change _ + (1 + (r : ℤ)) * gammaCoord (toDiff 3 f) 2 = _; rw [gammaCoord_three_two]; ring

end Helpers

/-! ### 1. General Dose-Escalation Protocols on `TallySpace D r` -/

section ProtocolTheory

open CategoryTheory
open scoped OrderHom

/-- Ordered dose-level recommendation chain `0 → 1 → ⋯ → D`. -/
abbrev DoseLevel (D : ℕ) : Type := Fin (D + 1)

/-- Incremental enrollment protocol: an order-preserving map `TallySpace D r →o DoseLevel D`. -/
abbrev IncrementalEnrollment (D r : ℕ) [NeZero D] : Type := TallySpace D r →o DoseLevel D

/-- Equivalence identifying incremental enrollments with functors `TallySpace D r ⥤ DoseLevel D`. -/
def incrementalEnrollmentEquivFunctor (D r : ℕ) [NeZero D] :
    IncrementalEnrollment D r ≃ (TallySpace D r ⥤ DoseLevel D) :=
  OrderHom.equivFunctor

/-- Definitional unfolding of `incrementalEnrollmentEquivFunctor`. -/
theorem incrementalEnrollmentEquivFunctor_def (D r : ℕ) [NeZero D] :
    incrementalEnrollmentEquivFunctor D r = OrderHom.equivFunctor := rfl

@[simp] theorem incrementalEnrollmentEquivFunctor_apply {D r : ℕ} [NeZero D]
    (E : IncrementalEnrollment D r) : incrementalEnrollmentEquivFunctor D r E = E.toFunctor := rfl

@[simp] theorem incrementalEnrollmentEquivFunctor_symm_apply {D r : ℕ} [NeZero D]
    (F : TallySpace D r ⥤ DoseLevel D) :
    (incrementalEnrollmentEquivFunctor D r).symm F = F.toOrderHom := rfl

/-- Monotone rectification of a partial dose assignment `F : A → DoseLevel D`. -/
noncomputable def rectifyProtocol {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) : A →o DoseLevel D := OrderHom.rectify A F

theorem rectifyProtocol_def {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) : rectifyProtocol A F = OrderHom.rectify A F := rfl

@[simp, grind =] theorem rectifyProtocol_apply {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (a : A) :
    rectifyProtocol A F a = ⨅ b : {b : A // a.1 ≤ b.1}, F b.1 := rfl

/-- Monotone rectification never recommends a higher dose than `F`. -/
theorem rectifyProtocol_le {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (a : A) : rectifyProtocol A F a ≤ F a :=
  OrderHom.rectify_le A F a

/-- Lower-bound characterization of `rectifyProtocol`. -/
theorem le_rectifyProtocol_iff {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) {d : DoseLevel D} {a : A} :
    d ≤ rectifyProtocol A F a ↔ ∀ b : A, a.1 ≤ b.1 → d ≤ F b :=
  OrderHom.le_rectify_iff A F

@[simp] theorem rectifyProtocol_eq_self {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A →o DoseLevel D) : rectifyProtocol A F = F := OrderHom.rectify_eq_self A F

/-- Right Kan extension protocol `Ran_ι F : IncrementalEnrollment D r`. -/
noncomputable def rightKanProtocol {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) : IncrementalEnrollment D r := OrderHom.preorderRightKan A F

theorem rightKanProtocol_def {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) : rightKanProtocol A F = OrderHom.preorderRightKan A F := rfl

@[simp, grind =] theorem rightKanProtocol_apply {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (q : TallySpace D r) :
    rightKanProtocol A F q = ⨅ a : {a : A // q ≤ a.1}, F a.1 := rfl

/-- On `A`, `rightKanProtocol A F` agrees with `rectifyProtocol A F`. -/
theorem rightKanProtocol_eq_rectify_on {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (a : A) : rightKanProtocol A F a.1 = rectifyProtocol A F a := rfl

/-- Safety bound on `A`: `rightKanProtocol A F a.1 ≤ F a`. -/
theorem rightKanProtocol_le_on {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (a : A) : rightKanProtocol A F a.1 ≤ F a :=
  OrderHom.preorderRightKan_le_on A F a

/-- Preliminary monotone rectification leaves `rightKanProtocol` unchanged. -/
@[simp] theorem rightKanProtocol_rectify {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) : rightKanProtocol A (rectifyProtocol A F) = rightKanProtocol A F :=
  OrderHom.preorderRightKan_rectify A F

/-- Universal property of `rightKanProtocol`: `E ≤ rightKanProtocol A F ↔ ∀ a : A, E a.1 ≤ F a`. -/
theorem le_rightKanProtocol_iff {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (E : IncrementalEnrollment D r) :
    E ≤ rightKanProtocol A F ↔ ∀ a : A, E a.1 ≤ F a :=
  OrderHom.hom_le_preorderRightKan_iff A F E

/-- Pointwise right Kan extension witness for `(rightKanProtocol A F).toFunctor` when `F` is
monotone. -/
noncomputable def rightKanProtocol_isPointwiseRightKanExtension {D r : ℕ} [NeZero D]
    (A : Set (TallySpace D r)) (F : A →o DoseLevel D) :
    (Functor.RightExtension.mk (rightKanProtocol A F).toFunctor
      (OrderHom.preorderRightKanCounit A F)).IsPointwiseRightKanExtension :=
  OrderHom.preorderRightKanIsPointwiseRightKanExtension A F

/-- Identification of `rightKanProtocol A F q` with Mathlib's `pointwiseRightKanExtension`. -/
theorem rightKanProtocol_eq_pointwiseRightKanExtension_obj {D r : ℕ} [NeZero D]
    (A : Set (TallySpace D r)) (F : A →o DoseLevel D) (q : TallySpace D r) :
    rightKanProtocol A F q =
      ((OrderHom.Subtype.val (· ∈ A)).toFunctor.pointwiseRightKanExtension F.toFunctor).obj q :=
  OrderHom.preorderRightKan_eq_pointwiseRightKanExtension_obj A F q

/-- Almost-adjunction equivalence: `rightKanProtocol A F q ≤ d.castSucc` iff some `a : A`
satisfies `q ≤ a.1` and `F a ≤ d.castSucc`. -/
theorem rightKanProtocol_le_castSucc_iff {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (q : TallySpace D r) (d : Fin D) :
    rightKanProtocol A F q ≤ d.castSucc ↔ ∃ a : A, q ≤ a.1 ∧ F a ≤ d.castSucc :=
  OrderHom.preorderRightKan_le_castSucc_iff_exists A F q d

/-- Fiber-maximal cascade characterization of `rightKanProtocol A F q = d.castSucc` for finite
`A`. -/
theorem rightKanProtocol_eq_castSucc_iff_maximals {D r : ℕ} [NeZero D]
    {A : Set (TallySpace D r)} (hA : A.Finite) (F : A → DoseLevel D) (q : TallySpace D r)
    (d : Fin D) :
    rightKanProtocol A F q = d.castSucc ↔
      q ∈ (lowerClosure {x | Maximal (· ∈ Subtype.val '' (F ⁻¹' {d.castSucc})) x} :
          Set (TallySpace D r)) ∧
        ∀ j : Fin D, j < d →
          q ∉ (lowerClosure {x | Maximal (· ∈ Subtype.val '' (F ⁻¹' {j.castSucc})) x} :
            Set (TallySpace D r)) :=
  OrderHom.preorderRightKan_eq_castSucc_iff_maximals hA F q d

/-- Fiber-maximal cascade characterization of `rightKanProtocol A F q = Fin.last D` for finite
`A`. -/
theorem rightKanProtocol_eq_last_iff_maximals {D r : ℕ} [NeZero D]
    {A : Set (TallySpace D r)} (hA : A.Finite) (F : A → DoseLevel D) (q : TallySpace D r) :
    rightKanProtocol A F q = Fin.last D ↔
      ∀ j : Fin D,
        q ∉ (lowerClosure {x | Maximal (· ∈ Subtype.val '' (F ⁻¹' {j.castSucc})) x} :
          Set (TallySpace D r)) :=
  OrderHom.preorderRightKan_eq_last_iff_maximals hA F q

/-- Lower Galois enrollment generated by a monotone chain `g : Fin D →o TallySpace D r`. -/
noncomputable def galoisEnrollment {D r : ℕ} [NeZero D] (g : Fin D →o TallySpace D r) :
    IncrementalEnrollment D r := OrderHom.galoisCascade g

theorem galoisEnrollment_def {D r : ℕ} [NeZero D] (g : Fin D →o TallySpace D r) :
    galoisEnrollment g = OrderHom.galoisCascade g := rfl

@[grind =] theorem galoisEnrollment_apply {D r : ℕ} [NeZero D] (g : Fin D →o TallySpace D r)
    (q : TallySpace D r) :
    galoisEnrollment g q = ⨅ d : {d : Fin D // q ≤ g d}, d.1.castSucc := rfl

/-- Proper-dose threshold rule: `galoisEnrollment g q ≤ d.castSucc ↔ q ≤ g d`. -/
@[simp, grind =] theorem galoisEnrollment_le_castSucc_iff {D r : ℕ} [NeZero D]
    (g : Fin D →o TallySpace D r) (q : TallySpace D r) (d : Fin D) :
    galoisEnrollment g q ≤ d.castSucc ↔ q ≤ g d :=
  OrderHom.galoisCascade_le_castSucc_iff g q d

/-- Cascading partition rule for proper dose recommendations `d.castSucc`. -/
theorem galoisEnrollment_eq_castSucc_iff {D r : ℕ} [NeZero D] (g : Fin D →o TallySpace D r)
    (q : TallySpace D r) (d : Fin D) :
    galoisEnrollment g q = d.castSucc ↔ q ≤ g d ∧ ∀ j : Fin D, j < d → ¬ q ≤ g j :=
  OrderHom.galoisCascade_eq_castSucc_iff g q d

/-- Cascading partition rule for the top dose recommendation `Fin.last D`. -/
@[simp] theorem galoisEnrollment_eq_last_iff {D r : ℕ} [NeZero D] (g : Fin D →o TallySpace D r)
    (q : TallySpace D r) :
    galoisEnrollment g q = Fin.last D ↔ ∀ d : Fin D, ¬ q ≤ g d :=
  OrderHom.galoisCascade_eq_last_iff g q

/-- Adjoining `⊤` to `TallySpace D r` gives a `GaloisConnection` for `galoisEnrollment g`. -/
theorem galoisConnection_withTop_galoisEnrollment {D r : ℕ} [NeZero D]
    (g : Fin D →o TallySpace D r) :
    GaloisConnection (OrderHom.withTopGaloisCascade g) (OrderHom.withTopLiftCascade g) :=
  OrderHom.galoisConnection_galoisCascade g

/-- Untopped Galois-connection obstruction: for every `D > 0` and `r > 0`, no untopped
`GaloisConnection` exists between `TallySpace D r` and `DoseLevel D`. -/
theorem not_exists_untopped_galoisEnrollment (D r : ℕ) [NeZero D] [NeZero r] :
    ¬ ∃ (E : TallySpace D r → DoseLevel D) (G : DoseLevel D → TallySpace D r),
      GaloisConnection E G :=
  OrderHom.not_exists_galoisConnection_finSucc_of_noTop TallySpace.no_greatest_element D

/-- Cautionary constraint: `∀ a, galoisEnrollment g a.1 ≤ F a ↔ ∀ a d, F a ≤ d.castSucc →
a.1 ≤ g d`. -/
theorem forall_galoisEnrollment_le_iff {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (g : Fin D →o TallySpace D r) :
    (∀ a : A, galoisEnrollment g a.1 ≤ F a) ↔
      ∀ (a : A) (d : Fin D), F a ≤ d.castSucc → a.1 ≤ g d :=
  OrderHom.forall_galoisCascade_le_iff A F g

/-- Cautious approximation theorem: downward-closed level-set LUBs `g d` are automatically
monotone, yield `galoisEnrollment g ≤ rightKanProtocol A F`, and are pointwise minimal among
cautious monotone threshold families. -/
theorem cautious_galoisEnrollment_of_isLUB {D r : ℕ} [NeZero D] (A : Set (TallySpace D r))
    (F : A → DoseLevel D) (g : Fin D → TallySpace D r)
    (hg : ∀ d : Fin D,
      IsLUB {q : TallySpace D r | ∃ hq : q ∈ A, F ⟨q, hq⟩ ≤ d.castSucc} (g d)) :
    ∃ hmono : Monotone g,
      (∀ q : TallySpace D r, galoisEnrollment ⟨g, hmono⟩ q ≤ rightKanProtocol A F q) ∧
        (∀ a : A, galoisEnrollment ⟨g, hmono⟩ a.1 ≤ F a) ∧
          (∀ g' : Fin D →o TallySpace D r,
            (∀ a : A, galoisEnrollment g' a.1 ≤ F a) → ∀ d : Fin D, g d ≤ g' d) :=
  OrderHom.cautious_approximation_of_isLUB A F g hg

/-- First point `(0/2, 0/0)` of the two-point `Q₁` exact-fiber-join counterexample. -/
def exactFiberCounterA0 : TallySpace 2 1 := ⟨singleTally 0 (Tally.mk 0 2 (by decide))⟩
/-- Second point `(0/0, 0/1)` of the two-point `Q₁` exact-fiber-join counterexample. -/
def exactFiberCounterA1 : TallySpace 2 1 := ⟨singleTally 1 Tally.tol⟩
/-- Two-point support `{exactFiberCounterA0, exactFiberCounterA1}` in `Q₁`. -/
def exactFiberCounterSet : Set (TallySpace 2 1) := {exactFiberCounterA0, exactFiberCounterA1}

private theorem exactFiberCounter_incomp :
    ¬ exactFiberCounterA0 ≤ exactFiberCounterA1 ∧ ¬ exactFiberCounterA1 ≤ exactFiberCounterA0 := by
  constructor <;> rw [tallySpace_le_iff_leBool2] <;> decide

/-- Monotone map on `exactFiberCounterSet` sending `(0/2, 0/0) ↦ 0` and `(0/0, 0/1) ↦ 1`. -/
def exactFiberCounterMap : exactFiberCounterSet →o DoseLevel 2 where
  toFun a := if a.1 = exactFiberCounterA0 then 0 else 1
  monotone' a b hab := by
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact le_rfl
    · exact absurd hab exactFiberCounter_incomp.1
    · exact absurd hab exactFiberCounter_incomp.2
    · exact le_rfl

@[simp] theorem exactFiberCounterMap_apply (a : exactFiberCounterSet) :
    exactFiberCounterMap a = if a.1 = exactFiberCounterA0 then 0 else 1 := rfl

/-- Exact fiber-wise LUB family `0 ↦ (0/2, 0/0)`, `1 ↦ (0/0, 0/1)` for `exactFiberCounterMap`. -/
def exactFiberJoinQ1 : Fin 2 → TallySpace 2 1
  | 0 => exactFiberCounterA0
  | 1 => exactFiberCounterA1

/-- Repaired downward-closed level-set LUB family `0 ↦ (0/2, 0/0)`, `1 ↦ (0/1, 0/1)` in `Q₁`. -/
def repairedSublevelJoinQ1 : Fin 2 →o TallySpace 2 1 where
  toFun
    | 0 => exactFiberCounterA0
    | 1 => ⟨pairTally 0 1 Tally.tol Tally.tol⟩
  monotone' a b hab := by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · rw [tallySpace_le_iff_leBool2]; decide
    · exact absurd hab (by decide)
    · exact le_rfl

/-- Counterexample in `Q₁` showing that exact fiber joins `⋁ F⁻¹(d)` need not be monotone or
cautious even for a monotone protocol `F : A →o DoseLevel 2`, while the repaired downward-closed
level-set joins `⋁ F⁻¹(↓ d)` are valid tallies in `Q₁`, monotone, and yield a cautious lower
Galois approximation below `rightKanProtocol`. -/
theorem exact_fiber_join_not_monotone_Q1 :
    (¬ exactFiberCounterA0 ≤ exactFiberCounterA1 ∧ ¬ exactFiberCounterA1 ≤ exactFiberCounterA0) ∧
    (∀ d : Fin 2,
      IsLUB {q : TallySpace 2 1 |
        ∃ hq : q ∈ exactFiberCounterSet, exactFiberCounterMap ⟨q, hq⟩ = d.castSucc}
        (exactFiberJoinQ1 d)) ∧
    (¬ Monotone exactFiberJoinQ1) ∧
    (∃ h0 : exactFiberCounterA0 ∈ exactFiberCounterSet,
      exactFiberCounterMap ⟨exactFiberCounterA0, h0⟩ ≤ (1 : Fin 2).castSucc ∧
        ¬ exactFiberCounterA0 ≤ exactFiberJoinQ1 1) ∧
    (∀ d : Fin 2,
      IsLUB {q : TallySpace 2 1 |
        ∃ hq : q ∈ exactFiberCounterSet, exactFiberCounterMap ⟨q, hq⟩ ≤ d.castSucc}
        (repairedSublevelJoinQ1 d)) ∧
    (∀ q : TallySpace 2 1,
      galoisEnrollment repairedSublevelJoinQ1 q ≤
        rightKanProtocol exactFiberCounterSet exactFiberCounterMap q) := by
  have hne01 : exactFiberCounterA0 ≠ exactFiberCounterA1 := fun h ↦
    exactFiberCounter_incomp.1 h.le
  have hfib : ∀ d : Fin 2,
      IsLUB {q : TallySpace 2 1 |
        ∃ hq : q ∈ exactFiberCounterSet, exactFiberCounterMap ⟨q, hq⟩ = d.castSucc}
        (exactFiberJoinQ1 d) := fun d ↦ by
    have hset : {q : TallySpace 2 1 |
        ∃ hq : q ∈ exactFiberCounterSet, exactFiberCounterMap ⟨q, hq⟩ = d.castSucc} =
        {exactFiberJoinQ1 d} := by
      ext q; fin_cases d <;> simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      · refine ⟨fun ⟨hq, hval⟩ ↦ hq.elim id fun h ↦ by
          subst h; simp [hne01.symm] at hval,
          fun h ↦ h ▸ ⟨Or.inl rfl, by simp [exactFiberJoinQ1]⟩⟩
      · refine ⟨fun ⟨hq, hval⟩ ↦ hq.elim (fun h ↦ by subst h; simp at hval) id,
          fun h ↦ h ▸ ⟨Or.inr rfl, by simp [exactFiberJoinQ1, hne01.symm]⟩⟩
    rw [hset]; exact isLUB_singleton
  have hsub : ∀ d : Fin 2,
      IsLUB {q : TallySpace 2 1 |
        ∃ hq : q ∈ exactFiberCounterSet, exactFiberCounterMap ⟨q, hq⟩ ≤ d.castSucc}
        (repairedSublevelJoinQ1 d) := fun d ↦ by
    fin_cases d
    · have hset : {q : TallySpace 2 1 |
          ∃ hq : q ∈ exactFiberCounterSet,
            exactFiberCounterMap ⟨q, hq⟩ ≤ ((0 : Fin 2)).castSucc} = {exactFiberCounterA0} := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun ⟨hq, hval⟩ ↦ hq.elim id fun h ↦ by
          subst h; simp [hne01.symm] at hval,
          fun h ↦ h ▸ ⟨Or.inl rfl, by simp⟩⟩
      change IsLUB {q : TallySpace 2 1 |
        ∃ hq : q ∈ exactFiberCounterSet, exactFiberCounterMap ⟨q, hq⟩ ≤ (0 : Fin 2).castSucc}
        exactFiberCounterA0
      rw [hset]; exact isLUB_singleton
    · have hset : {q : TallySpace 2 1 |
          ∃ hq : q ∈ exactFiberCounterSet,
            exactFiberCounterMap ⟨q, hq⟩ ≤ (1 : Fin 2).castSucc} =
          {exactFiberCounterA0, exactFiberCounterA1} := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hq, _⟩ ↦ hq, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp⟩
        · exact ⟨Or.inr rfl, by simp [hne01.symm]⟩
      change IsLUB {q : TallySpace 2 1 |
        ∃ hq : q ∈ exactFiberCounterSet, exactFiberCounterMap ⟨q, hq⟩ ≤ (1 : Fin 2).castSucc}
        ⟨pairTally 0 1 Tally.tol Tally.tol⟩
      rw [hset]; apply TallySpace.isLUB_of_coord_sup
      ext i <;> fin_cases i <;>
        simp [exactFiberCounterA0, exactFiberCounterA1, TallySpace.coordEmbedding_apply,
          etaCoord_two_zero_aux, etaCoord_two_one_aux, gammaCoord_two_zero_aux,
          gammaCoord_two_one_aux, pairTally_def]
  exact ⟨exactFiberCounter_incomp, hfib,
    fun hm ↦ exactFiberCounter_incomp.1 (hm (by decide : (0 : Fin 2) ≤ 1)),
    ⟨Or.inl rfl, by simp, exactFiberCounter_incomp.1⟩, hsub,
    OrderHom.galoisCascade_le_preorderRightKan_of_isLUB
      exactFiberCounterSet exactFiberCounterMap repairedSublevelJoinQ1 hsub⟩

end ProtocolTheory

/-! ### 2. Concrete `D = 2` `3+3` Rectification and `Q₁` vs `Q₂` Analysis -/

section TwoDoseAnalysis

/-- Set of the 42 tallies accessible to the 2-dose `3+3` protocol inside `TallySpace 2 r`. -/
def accessibleSet33Two (r : ℕ) : Set (TallySpace 2 r) := {q | q.toFun ∈ accessibleTallies33 2}

/-- Characterization of `accessibleSet33Two r` via executable `Exec33 2` reachability. -/
theorem mem_accessibleSet33Two_iff_exec (r : ℕ) (q : TallySpace 2 r) :
    q ∈ accessibleSet33Two r ↔ ∃ st, Exec33 2 q.toFun st := mem_accessibleTallies33_iff

/-- `accessibleSet33Two r` is finite for every `r`. -/
theorem accessibleSet33Two_finite (r : ℕ) : (accessibleSet33Two r).Finite :=
  (accessibleTallies33 2).finite_toSet.preimage fun _ _ _ _ h ↦ TallySpace.ext h

/-- Partial dose-recommendation function of the 2-dose `3+3` protocol on `accessibleSet33Two r`. -/
def recFun33Two (r : ℕ) (a : accessibleSet33Two r) : DoseLevel 2 := (rec33Two a.1.toFun).getD 0

theorem recFun33Two_def (r : ℕ) : recFun33Two r = fun a ↦ (rec33Two a.1.toFun).getD 0 := rfl

/-- `recFun33Two` agrees with any entry in `accessibleEntries33 2`. -/
theorem recFun33Two_eq_of_mem_entries (r : ℕ) {a : accessibleSet33Two r} {rec : DoseLevel 2}
    (h : (a.1.toFun, rec) ∈ accessibleEntries33 2) : recFun33Two r a = rec := by
  have hlook : rec33Two a.1.toFun = some rec := mem_accessibleEntries33_iff.mp h
  rw [recFun33Two, hlook]; rfl

/-- `recFun33Two` agrees with `rec33OfState` for every reachable `Exec33 2` state. -/
theorem recFun33Two_eq_of_exec (r : ℕ) {a : accessibleSet33Two r} {st : Option (Fin 2)}
    (h : Exec33 2 a.1.toFun st) : recFun33Two r a = rec33OfState a.1.toFun st := by
  simp [recFun33Two, rec33Two_eq_of_exec h]

private theorem mem_entries_of_accessibleSet33Two (r : ℕ) (a : accessibleSet33Two r) :
    (a.1.toFun, recFun33Two r a) ∈ accessibleEntries33 2 := by
  rcases List.mem_map.mp a.2 with ⟨⟨_, rec⟩, hmem, hEq⟩
  dsimp only at hEq; subst hEq; rwa [recFun33Two_eq_of_mem_entries r hmem]

/-- First 2-dose `3+3` non-monotonicity tally `(1/6, 1/6)` (terminal, rec `2`, rectified `1`). -/
def flawTwoLow1 : Fin 2 → Tally := ![Tally.mk 1 6 (by decide), Tally.mk 1 6 (by decide)]
/-- Second 2-dose `3+3` non-monotonicity tally `(1/6, 1/3)` (active, rec `2`, rectified `1`). -/
def flawTwoLow2 : Fin 2 → Tally := ![Tally.mk 1 6 (by decide), Tally.mk 1 3 (by decide)]

/-- Maximal element `(2/6, 0/0)` of fiber `0` for 2-dose `3+3` in `Q_r`. -/
def twoDoseMax0_0 (r : ℕ) : TallySpace 2 r := ⟨![Tally.mk 2 6 (by decide), 0]⟩
/-- Second maximal element `(2/6, 2/6)` of fiber `0` for 2-dose `3+3` in `Q₁`. -/
def twoDoseMax0_1 (r : ℕ) : TallySpace 2 r :=
  ⟨![Tally.mk 2 6 (by decide), Tally.mk 2 6 (by decide)]⟩
/-- Maximal element `(0/0, 0/0)` of fiber `1` for 2-dose `3+3` in `Q_r`. -/
def twoDoseMax1_0 (r : ℕ) : TallySpace 2 r := ⟨![0, 0]⟩
/-- Maximal element `(0/6, 2/6)` of fiber `1` for 2-dose `3+3` in `Q_r`. -/
def twoDoseMax1_1 (r : ℕ) : TallySpace 2 r :=
  ⟨![Tally.mk 0 6 (by decide), Tally.mk 2 6 (by decide)]⟩
/-- Third maximal element `(1/3, 0/0)` of fiber `1` for 2-dose `3+3` in `Q₁`. -/
def twoDoseMax1_2 (r : ℕ) : TallySpace 2 r := ⟨![Tally.mk 1 3 (by decide), 0]⟩

private theorem mem_fiber_two_of_lookup {r : ℕ} {q : TallySpace 2 r} {k : DoseLevel 2}
    (hlook : rec33Two q.toFun = some k) : q ∈ Subtype.val '' (recFun33Two r ⁻¹' {k}) := by
  have hent := mem_accessibleEntries33_iff.mpr hlook
  exact ⟨⟨q, List.mem_map.mpr ⟨(q.toFun, k), hent, rfl⟩⟩, recFun33Two_eq_of_mem_entries r hent, rfl⟩

private theorem checkTwoQ1_fibers :
    checkTrie2 (fun t0 t1 v ↦
      if v = 0 then
        leBool2 1 t0 t1 ((twoDoseMax0_0 1).toFun 0) ((twoDoseMax0_0 1).toFun 1) ||
          leBool2 1 t0 t1 ((twoDoseMax0_1 1).toFun 0) ((twoDoseMax0_1 1).toFun 1)
      else if v = 1 then
        leBool2 1 t0 t1 ((twoDoseMax1_0 1).toFun 0) ((twoDoseMax1_0 1).toFun 1) ||
          leBool2 1 t0 t1 ((twoDoseMax1_1 1).toFun 0) ((twoDoseMax1_1 1).toFun 1) ||
          leBool2 1 t0 t1 ((twoDoseMax1_2 1).toFun 0) ((twoDoseMax1_2 1).toFun 1)
      else true) (reachableTrie33 2) = true := by decide

private theorem checkTwoQ2_fibers :
    checkTrie2 (fun t0 t1 v ↦
      if v = 0 then leBool2 2 t0 t1 ((twoDoseMax0_0 2).toFun 0) ((twoDoseMax0_0 2).toFun 1)
      else if v = 1 then
        leBool2 2 t0 t1 ((twoDoseMax1_0 2).toFun 0) ((twoDoseMax1_0 2).toFun 1) ||
          leBool2 2 t0 t1 ((twoDoseMax1_1 2).toFun 0) ((twoDoseMax1_1 2).toFun 1)
      else true) (reachableTrie33 2) = true := by decide

private theorem twoQ1_fiber0_upper {x : TallySpace 2 1}
    (hx : x ∈ Subtype.val '' (recFun33Two 1 ⁻¹' {0})) :
    x ≤ twoDoseMax0_0 1 ∨ x ≤ twoDoseMax0_1 1 := by
  rcases hx with ⟨a, ha0, rfl⟩; have hm := mem_entries_of_accessibleSet33Two 1 a
  rw [show recFun33Two 1 a = 0 from ha0] at hm
  have hchk := checkTrie2_sound checkTwoQ1_fibers hm
  simp only [↓reduceIte, Bool.or_eq_true] at hchk
  exact hchk.imp (tallySpace_le_iff_leBool2 a.1 _).mpr (tallySpace_le_iff_leBool2 a.1 _).mpr

private theorem twoQ1_fiber1_upper {x : TallySpace 2 1}
    (hx : x ∈ Subtype.val '' (recFun33Two 1 ⁻¹' {1})) :
    x ≤ twoDoseMax1_0 1 ∨ x ≤ twoDoseMax1_1 1 ∨ x ≤ twoDoseMax1_2 1 := by
  rcases hx with ⟨a, ha1, rfl⟩; have hm := mem_entries_of_accessibleSet33Two 1 a
  rw [show recFun33Two 1 a = 1 from ha1] at hm
  have hchk := checkTrie2_sound checkTwoQ1_fibers hm
  simp only [show ((1 : DoseLevel 2) ≠ 0) by decide, ↓reduceIte, Bool.or_eq_true] at hchk
  rcases hchk with (h | h) | h
  · exact Or.inl ((tallySpace_le_iff_leBool2 a.1 _).mpr h)
  · exact Or.inr (Or.inl ((tallySpace_le_iff_leBool2 a.1 _).mpr h))
  · exact Or.inr (Or.inr ((tallySpace_le_iff_leBool2 a.1 _).mpr h))

private theorem twoQ2_fiber0_upper {x : TallySpace 2 2}
    (hx : x ∈ Subtype.val '' (recFun33Two 2 ⁻¹' {0})) : x ≤ twoDoseMax0_0 2 := by
  rcases hx with ⟨a, ha0, rfl⟩; have hm := mem_entries_of_accessibleSet33Two 2 a
  rw [show recFun33Two 2 a = 0 from ha0] at hm
  have hchk := checkTrie2_sound checkTwoQ2_fibers hm
  simp only [↓reduceIte] at hchk
  exact (tallySpace_le_iff_leBool2 a.1 _).mpr hchk

private theorem twoQ2_fiber1_upper {x : TallySpace 2 2}
    (hx : x ∈ Subtype.val '' (recFun33Two 2 ⁻¹' {1})) :
    x ≤ twoDoseMax1_0 2 ∨ x ≤ twoDoseMax1_1 2 := by
  rcases hx with ⟨a, ha1, rfl⟩; have hm := mem_entries_of_accessibleSet33Two 2 a
  rw [show recFun33Two 2 a = 1 from ha1] at hm
  have hchk := checkTrie2_sound checkTwoQ2_fibers hm
  simp only [show ((1 : DoseLevel 2) ≠ 0) by decide, ↓reduceIte, Bool.or_eq_true] at hchk
  exact hchk.imp (tallySpace_le_iff_leBool2 a.1 _).mpr (tallySpace_le_iff_leBool2 a.1 _).mpr

/-- Exact fiber-0 maximal elements of 2-dose `3+3` in `Q₁`: `(2/6, 0/0)` and `(2/6, 2/6)`. -/
theorem twoDoseQ1_fiber_maximals_zero :
    {q : TallySpace 2 1 | Maximal (· ∈ Subtype.val '' (recFun33Two 1 ⁻¹' {0})) q} =
      {twoDoseMax0_0 1, twoDoseMax0_1 1} :=
  maximals_eq_pair_of_upper (mem_fiber_two_of_lookup (by decide))
    (mem_fiber_two_of_lookup (by decide))
    (by rw [tallySpace_le_iff_leBool2]; decide) (by rw [tallySpace_le_iff_leBool2]; decide)
    fun _ ↦ twoQ1_fiber0_upper

/-- Exact fiber-1 maximal elements of 2-dose `3+3` in `Q₁`: `(0/0, 0/0)`, `(0/6, 2/6)`, and
`(1/3, 0/0)`. -/
theorem twoDoseQ1_fiber_maximals_one :
    {q : TallySpace 2 1 | Maximal (· ∈ Subtype.val '' (recFun33Two 1 ⁻¹' {1})) q} =
      {twoDoseMax1_0 1, twoDoseMax1_1 1, twoDoseMax1_2 1} :=
  maximals_eq_triple_of_upper (mem_fiber_two_of_lookup (by decide))
    (mem_fiber_two_of_lookup (by decide)) (mem_fiber_two_of_lookup (by decide))
    (by rw [tallySpace_le_iff_leBool2]; decide) (by rw [tallySpace_le_iff_leBool2]; decide)
    (by rw [tallySpace_le_iff_leBool2]; decide) (by rw [tallySpace_le_iff_leBool2]; decide)
    (by rw [tallySpace_le_iff_leBool2]; decide) (by rw [tallySpace_le_iff_leBool2]; decide)
    fun _ ↦ twoQ1_fiber1_upper

/-- Exact fiber-0 maximal element of 2-dose `3+3` in `Q₂`: the unique maximal `(2/6, 0/0)`. -/
theorem twoDoseQ2_fiber_maximals_zero :
    {q : TallySpace 2 2 | Maximal (· ∈ Subtype.val '' (recFun33Two 2 ⁻¹' {0})) q} =
      {twoDoseMax0_0 2} :=
  maximals_eq_singleton_of_upper (mem_fiber_two_of_lookup (by decide)) fun _ ↦ twoQ2_fiber0_upper

/-- Exact fiber-1 maximal elements of 2-dose `3+3` in `Q₂`: `(0/0, 0/0)` and `(0/6, 2/6)`. -/
theorem twoDoseQ2_fiber_maximals_one :
    {q : TallySpace 2 2 | Maximal (· ∈ Subtype.val '' (recFun33Two 2 ⁻¹' {1})) q} =
      {twoDoseMax1_0 2, twoDoseMax1_1 2} :=
  maximals_eq_pair_of_upper (mem_fiber_two_of_lookup (by decide))
    (mem_fiber_two_of_lookup (by decide))
    (by rw [tallySpace_le_iff_leBool2]; decide) (by rw [tallySpace_le_iff_leBool2]; decide)
    fun _ ↦ twoQ2_fiber1_upper

private def isFlawTwoBool (t0 t1 : Tally) : Bool :=
  (t0 == flawTwoLow1 0 && t1 == flawTwoLow1 1) || (t0 == flawTwoLow2 0 && t1 == flawTwoLow2 1)

private theorem isFlawTwoBool_eq_true_iff (f : Fin 2 → Tally) :
    isFlawTwoBool (f 0) (f 1) = true ↔ f = flawTwoLow1 ∨ f = flawTwoLow2 := by
  have heq : ∀ g : Fin 2 → Tally, f = g ↔ f 0 = g 0 ∧ f 1 = g 1 := fun g ↦
    ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
      fun ⟨h0, h1⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
  simp only [isFlawTwoBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, heq]

private theorem checkTwoQ1_rectify :
    checkTrie2 (fun t0 t1 v ↦
      (if v = 0 then true
       else !leBool2 1 t0 t1 ((twoDoseMax0_0 1).toFun 0) ((twoDoseMax0_0 1).toFun 1) &&
            !leBool2 1 t0 t1 ((twoDoseMax0_1 1).toFun 0) ((twoDoseMax0_1 1).toFun 1)) &&
      (if v == 2 && !isFlawTwoBool t0 t1 then
        !leBool2 1 t0 t1 ((twoDoseMax1_0 1).toFun 0) ((twoDoseMax1_0 1).toFun 1) &&
          !leBool2 1 t0 t1 ((twoDoseMax1_1 1).toFun 0) ((twoDoseMax1_1 1).toFun 1) &&
          !leBool2 1 t0 t1 ((twoDoseMax1_2 1).toFun 0) ((twoDoseMax1_2 1).toFun 1)
       else true)) (reachableTrie33 2) = true := by decide

private theorem checkTwoQ2_rectify :
    checkTrie2 (fun t0 t1 v ↦
      (if v = 0 then true
       else !leBool2 2 t0 t1 ((twoDoseMax0_0 2).toFun 0) ((twoDoseMax0_0 2).toFun 1)) &&
      (if v == 2 && !isFlawTwoBool t0 t1 then
        !leBool2 2 t0 t1 ((twoDoseMax1_0 2).toFun 0) ((twoDoseMax1_0 2).toFun 1) &&
          !leBool2 2 t0 t1 ((twoDoseMax1_1 2).toFun 0) ((twoDoseMax1_1 2).toFun 1)
       else true)) (reachableTrie33 2) = true := by decide

private theorem recFun33Two_eq_two_of_flaw (r : ℕ) {a : accessibleSet33Two r}
    (h : a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2) : recFun33Two r a = 2 := by
  rcases h with h1 | h2
  · exact recFun33Two_eq_of_mem_entries r (h1.symm ▸ mem_accessibleEntries33_iff.mpr (by decide))
  · exact recFun33Two_eq_of_mem_entries r (h2.symm ▸ mem_accessibleEntries33_iff.mpr (by decide))

private theorem rectifyProtocol_two_aux (r : ℕ) (a : accessibleSet33Two r)
    (hno0 : recFun33Two r a ≠ 0 → ∀ b : accessibleSet33Two r, a.1 ≤ b.1 → recFun33Two r b ≠ 0)
    (hno1 : recFun33Two r a = 2 → ¬ (a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2) →
      ∀ b : accessibleSet33Two r, a.1 ≤ b.1 → recFun33Two r b ≠ 1)
    (hflawLe : (a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2) → a.1 ≤ twoDoseMax1_1 r) :
    rectifyProtocol (accessibleSet33Two r) (recFun33Two r) a =
      if a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2 then 1 else recFun33Two r a := by
  have hlook : lookup33 2 ![Tally.mk 0 6 (by decide), Tally.mk 2 6 (by decide)] = some 1 := by
    decide
  have hm11_mem : twoDoseMax1_1 r ∈ accessibleSet33Two r :=
    List.mem_map.mpr ⟨((twoDoseMax1_1 r).toFun, 1), mem_accessibleEntries33_iff.mpr hlook, rfl⟩
  have hm11_rec : recFun33Two r ⟨twoDoseMax1_1 r, hm11_mem⟩ = 1 :=
    recFun33Two_eq_of_mem_entries r (mem_accessibleEntries33_iff.mpr hlook)
  by_cases hflaw : a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2
  · simp only [hflaw, ↓reduceIte]
    have hrec2 : recFun33Two r a = 2 := recFun33Two_eq_two_of_flaw r hflaw
    refine le_antisymm ?_ ?_
    · rw [← hm11_rec]
      exact OrderHom.preorderRightKan_le_of_le (accessibleSet33Two r) (recFun33Two r)
        (hflawLe hflaw)
    · rw [le_rectifyProtocol_iff]
      intro b hab; by_contra hlt
      have hb0 : recFun33Two r b = 0 := Fin.ext (by
        have : (recFun33Two r b).1 < 1 := lt_of_not_ge hlt; simp only [Fin.val_zero]; omega)
      exact hno0 (by rw [hrec2]; decide) b hab hb0
  · simp only [hflaw, ↓reduceIte]
    refine le_antisymm (rectifyProtocol_le _ _ a) ?_
    rw [le_rectifyProtocol_iff]
    intro b hab; by_contra hlt
    have hlt' : recFun33Two r b < recFun33Two r a := lt_of_not_ge hlt
    cases haVal : recFun33Two r a using Fin.cases with
    | zero => rw [haVal] at hlt'; exact absurd hlt' (Fin.not_lt_zero _)
    | succ k =>
      fin_cases k
      · have hb0 : recFun33Two r b = 0 := Fin.ext (by
          rw [haVal] at hlt'; have : (recFun33Two r b).1 < 1 := hlt'
          simp only [Fin.val_zero]; omega)
        exact hno0 (by rw [haVal]; decide) b hab hb0
      · have hval : (recFun33Two r b).1 < 2 := by rw [haVal] at hlt'; exact hlt'
        by_cases hb0 : (recFun33Two r b).1 = 0
        · exact hno0 (by rw [haVal]; decide) b hab (Fin.ext hb0)
        · exact hno1 haVal hflaw b hab (Fin.ext (by simp only [Fin.val_one]; omega))

/-- Exact value of `rectifyProtocol` for 2-dose `3+3` in `Q₁`: every accessible tally keeps its
recommendation except `(1/6, 1/6)` and `(1/6, 1/3)`, which are lowered from `2` to `1`. -/
theorem rectifyProtocol_two_Q1_eq_iff (a : accessibleSet33Two 1) :
    rectifyProtocol (accessibleSet33Two 1) (recFun33Two 1) a =
      if a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2 then 1 else recFun33Two 1 a := by
  have hchk := checkTrie2_sound checkTwoQ1_rectify (mem_entries_of_accessibleSet33Two 1 a)
  simp only [Bool.and_eq_true] at hchk
  refine rectifyProtocol_two_aux 1 a ?_ ?_ ?_
  · intro ha0 b hab hb0
    have h1 := hchk.1; simp only [ha0, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h1
    rcases twoQ1_fiber0_upper ⟨b, hb0, rfl⟩ with h | h
    · exact Bool.noConfusion (h1.1.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
    · exact Bool.noConfusion (h1.2.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
  · intro ha2 hnf b hab hb1
    have hbf : isFlawTwoBool (a.1.toFun 0) (a.1.toFun 1) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hnf ((isFlawTwoBool_eq_true_iff _).mp h)
    have h2 := hchk.2
    simp only [ha2, hbf, beq_self_eq_true, Bool.not_false, and_self, ↓reduceIte,
      Bool.and_eq_true, Bool.not_eq_true'] at h2
    rcases twoQ1_fiber1_upper ⟨b, hb1, rfl⟩ with h | h | h
    · exact Bool.noConfusion
        (h2.1.1.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
    · exact Bool.noConfusion
        (h2.1.2.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
    · exact Bool.noConfusion (h2.2.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
  · intro hflaw; rw [tallySpace_le_iff_leBool2]
    rcases hflaw with h | h <;> rw [h] <;> decide

/-- Exact value of `rectifyProtocol` for 2-dose `3+3` in `Q₂`: moving from `Q₁` to `Q₂`
introduces zero new non-monotonicities, rectifying precisely `(1/6, 1/6)` and `(1/6, 1/3)`. -/
theorem rectifyProtocol_two_Q2_eq_iff (a : accessibleSet33Two 2) :
    rectifyProtocol (accessibleSet33Two 2) (recFun33Two 2) a =
      if a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2 then 1 else recFun33Two 2 a := by
  have hchk := checkTrie2_sound checkTwoQ2_rectify (mem_entries_of_accessibleSet33Two 2 a)
  simp only [Bool.and_eq_true] at hchk
  refine rectifyProtocol_two_aux 2 a ?_ ?_ ?_
  · intro ha0 b hab hb0
    have h1 := hchk.1; simp only [ha0, ↓reduceIte, Bool.not_eq_true'] at h1
    have h := twoQ2_fiber0_upper ⟨b, hb0, rfl⟩
    exact Bool.noConfusion (h1.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
  · intro ha2 hnf b hab hb1
    have hbf : isFlawTwoBool (a.1.toFun 0) (a.1.toFun 1) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hnf ((isFlawTwoBool_eq_true_iff _).mp h)
    have h2 := hchk.2
    simp only [ha2, hbf, beq_self_eq_true, Bool.not_false, and_self, ↓reduceIte,
      Bool.and_eq_true, Bool.not_eq_true'] at h2
    rcases twoQ2_fiber1_upper ⟨b, hb1, rfl⟩ with h | h
    · exact Bool.noConfusion (h2.1.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
    · exact Bool.noConfusion (h2.2.symm.trans ((tallySpace_le_iff_leBool2 a.1 _).mp (hab.trans h)))
  · intro hflaw; rw [tallySpace_le_iff_leBool2]
    rcases hflaw with h | h <;> rw [h] <;> decide

/-- Exact strict-rectification criterion in `Q₁` for 2-dose `3+3`:
`rectifyProtocol < recFun33Two` iff the tally is `(1/6, 1/6)` or `(1/6, 1/3)`. -/
theorem rectifyProtocol_two_Q1_lt_iff (a : accessibleSet33Two 1) :
    rectifyProtocol (accessibleSet33Two 1) (recFun33Two 1) a < recFun33Two 1 a ↔
      a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2 := by
  rw [rectifyProtocol_two_Q1_eq_iff a]
  split_ifs with h
  · rw [recFun33Two_eq_two_of_flaw 1 h]; exact ⟨fun _ ↦ h, fun _ ↦ by decide⟩
  · simp [h]

/-- Exact strict-rectification criterion in `Q₂` for 2-dose `3+3`:
`rectifyProtocol < recFun33Two` iff the tally is `(1/6, 1/6)` or `(1/6, 1/3)`. -/
theorem rectifyProtocol_two_Q2_lt_iff (a : accessibleSet33Two 2) :
    rectifyProtocol (accessibleSet33Two 2) (recFun33Two 2) a < recFun33Two 2 a ↔
      a.1.toFun = flawTwoLow1 ∨ a.1.toFun = flawTwoLow2 := by
  rw [rectifyProtocol_two_Q2_eq_iff a]
  split_ifs with h
  · rw [recFun33Two_eq_two_of_flaw 2 h]; exact ⟨fun _ ↦ h, fun _ ↦ by decide⟩
  · simp [h]

/-- On the 42 tallies accessible to 2-dose `3+3`, `Q₂` strictly refines `Q₁`: every `Q₁`-comparison
holds in `Q₂`, while `(1/3, 0/0)` and `(0/0, 0/0)` are accessible with `(1/3, 0/0) ⪯₂ (0/0, 0/0)`
and `¬ ((1/3, 0/0) ⪯₁ (0/0, 0/0))`. -/
theorem accessible33Two_Q2_strictly_refines_Q1 :
    (∀ q₁ q₂ : Fin 2 → Tally, leR 2 1 q₁ q₂ → leR 2 2 q₁ q₂) ∧
      (twoDoseMax1_2 1).toFun ∈ accessibleTallies33 2 ∧
      (twoDoseMax1_0 1).toFun ∈ accessibleTallies33 2 ∧
      leR 2 2 (twoDoseMax1_2 1).toFun (twoDoseMax1_0 1).toFun ∧
      ¬ leR 2 1 (twoDoseMax1_2 1).toFun (twoDoseMax1_0 1).toFun :=
  ⟨fun _ _ h ↦ leR_succ 1 h,
    List.mem_map.mpr ⟨((twoDoseMax1_2 1).toFun, 1),
      mem_accessibleEntries33_iff.mpr (by decide), rfl⟩,
    List.mem_map.mpr ⟨((twoDoseMax1_0 1).toFun, 1),
      mem_accessibleEntries33_iff.mpr (by decide), rfl⟩,
    (leBool2_eq_true_iff 2 _ _).mp (by decide),
    fun h ↦ by have := (leBool2_eq_true_iff 1 _ _).mpr h; revert this; decide⟩

end TwoDoseAnalysis

/-! ### 3. Concrete `D = 3` `3+3` Protocol in `Q₂` (`FMColumn`, `Gs`, Strict Safety) -/

section ThreeDoseQ2

/-- Set of the 136 tallies accessible to the 3-dose `3+3` protocol inside `Q₂ = TallySpace 3 2`. -/
def accessibleSet33Three : Set (TallySpace 3 2) := {q | q.toFun ∈ accessibleTallies33 3}

/-- Characterization of `accessibleSet33Three` via executable `Exec33 3` reachability. -/
theorem mem_accessibleSet33Three_iff_exec (q : TallySpace 3 2) :
    q ∈ accessibleSet33Three ↔ ∃ st, Exec33 3 q.toFun st := mem_accessibleTallies33_iff

/-- `accessibleSet33Three` is finite. -/
theorem accessibleSet33Three_finite : accessibleSet33Three.Finite :=
  (accessibleTallies33 3).finite_toSet.preimage fun _ _ _ _ h ↦ TallySpace.ext h

/-- Partial dose-recommendation function of the 3-dose `3+3` protocol on `accessibleSet33Three`. -/
def recFun33Three (a : accessibleSet33Three) : DoseLevel 3 := (rec33Three a.1.toFun).getD 0

theorem recFun33Three_def : recFun33Three = fun a ↦ (rec33Three a.1.toFun).getD 0 := rfl

/-- `recFun33Three` agrees with any entry in `accessibleEntries33 3`. -/
theorem recFun33Three_eq_of_mem_entries {a : accessibleSet33Three} {rec : DoseLevel 3}
    (h : (a.1.toFun, rec) ∈ accessibleEntries33 3) : recFun33Three a = rec := by
  have hlook : rec33Three a.1.toFun = some rec := mem_accessibleEntries33_iff.mp h
  rw [recFun33Three, hlook]; rfl

/-- `recFun33Three` agrees with `rec33OfState` for every reachable `Exec33 3` state. -/
theorem recFun33Three_eq_of_exec {a : accessibleSet33Three} {st : Option (Fin 3)}
    (h : Exec33 3 a.1.toFun st) : recFun33Three a = rec33OfState a.1.toFun st := by
  simp [recFun33Three, rec33Three_eq_of_exec h]

private theorem mem_entries_of_accessibleSet33Three (a : accessibleSet33Three) :
    (a.1.toFun, recFun33Three a) ∈ accessibleEntries33 3 := by
  rcases List.mem_map.mp a.2 with ⟨⟨_, rec⟩, hmem, hEq⟩
  dsimp only at hEq; subst hEq; rwa [recFun33Three_eq_of_mem_entries hmem]

/-- Unique fiber-0 maximal tally `(2/6, 0/0, 0/0)` of 3-dose `3+3` in `Q₂`. -/
def fm0_0 : TallySpace 3 2 := ⟨![Tally.mk 2 6 (by decide), 0, 0]⟩
/-- First fiber-1 maximal tally `(0/0, 0/0, 0/0)` of 3-dose `3+3` in `Q₂`. -/
def fm1_0 : TallySpace 3 2 := ⟨![0, 0, 0]⟩
/-- Second fiber-1 maximal tally `(0/6, 2/6, 0/0)` of 3-dose `3+3` in `Q₂`. -/
def fm1_1 : TallySpace 3 2 := ⟨![Tally.mk 0 6 (by decide), Tally.mk 2 6 (by decide), 0]⟩
/-- First fiber-2 maximal tally `(0/3, 0/0, 0/0)` of 3-dose `3+3` in `Q₂`. -/
def fm2_0 : TallySpace 3 2 := ⟨![Tally.mk 0 3 (by decide), 0, 0]⟩
/-- Second fiber-2 maximal tally `(0/3, 0/6, 2/6)` of 3-dose `3+3` in `Q₂`. -/
def fm2_1 : TallySpace 3 2 :=
  ⟨![Tally.mk 0 3 (by decide), Tally.mk 0 6 (by decide), Tally.mk 2 6 (by decide)]⟩

private theorem mem_fiber_three_mk {q : TallySpace 3 2} {k : DoseLevel 3}
    (hlook : rec33Three q.toFun = some k) :
    ∃ hq : q ∈ accessibleSet33Three, recFun33Three ⟨q, hq⟩ = k := by
  have hent := mem_accessibleEntries33_iff.mpr hlook
  exact ⟨List.mem_map.mpr ⟨(q.toFun, k), hent, rfl⟩, recFun33Three_eq_of_mem_entries hent⟩

private theorem mem_fiber_three_of_lookup {q : TallySpace 3 2} {k : DoseLevel 3}
    (hlook : rec33Three q.toFun = some k) : q ∈ Subtype.val '' (recFun33Three ⁻¹' {k}) := by
  obtain ⟨hq, hval⟩ := mem_fiber_three_mk hlook
  exact ⟨⟨q, hq⟩, hval, rfl⟩

private theorem checkThreeQ2_fibers :
    checkTrie3 (fun t0 t1 t2 v ↦
      if v = 0 then leBool3 2 t0 t1 t2 (fm0_0.toFun 0) (fm0_0.toFun 1) (fm0_0.toFun 2)
      else if v = 1 then
        leBool3 2 t0 t1 t2 (fm1_0.toFun 0) (fm1_0.toFun 1) (fm1_0.toFun 2) ||
          leBool3 2 t0 t1 t2 (fm1_1.toFun 0) (fm1_1.toFun 1) (fm1_1.toFun 2)
      else if v = 2 then
        leBool3 2 t0 t1 t2 (fm2_0.toFun 0) (fm2_0.toFun 1) (fm2_0.toFun 2) ||
          leBool3 2 t0 t1 t2 (fm2_1.toFun 0) (fm2_1.toFun 1) (fm2_1.toFun 2)
      else true) (reachableTrie33 3) = true := by decide

private theorem threeQ2_fiber0_upper {x : TallySpace 3 2}
    (hx : x ∈ Subtype.val '' (recFun33Three ⁻¹' {0})) : x ≤ fm0_0 := by
  rcases hx with ⟨a, ha0, rfl⟩; have hm := mem_entries_of_accessibleSet33Three a
  rw [show recFun33Three a = 0 from ha0] at hm
  have hchk := checkTrie3_sound checkThreeQ2_fibers hm
  simp only [↓reduceIte] at hchk; exact (tallySpace_le_iff_leBool3 a.1 fm0_0).mpr hchk

private theorem threeQ2_fiber1_upper {x : TallySpace 3 2}
    (hx : x ∈ Subtype.val '' (recFun33Three ⁻¹' {1})) : x ≤ fm1_0 ∨ x ≤ fm1_1 := by
  rcases hx with ⟨a, ha1, rfl⟩; have hm := mem_entries_of_accessibleSet33Three a
  rw [show recFun33Three a = 1 from ha1] at hm
  have hchk := checkTrie3_sound checkThreeQ2_fibers hm
  simp only [show ((1 : DoseLevel 3) ≠ 0) by decide, ↓reduceIte, Bool.or_eq_true] at hchk
  exact hchk.imp (tallySpace_le_iff_leBool3 a.1 fm1_0).mpr (tallySpace_le_iff_leBool3 a.1 fm1_1).mpr

private theorem threeQ2_fiber2_upper {x : TallySpace 3 2}
    (hx : x ∈ Subtype.val '' (recFun33Three ⁻¹' {2})) : x ≤ fm2_0 ∨ x ≤ fm2_1 := by
  rcases hx with ⟨a, ha2, rfl⟩; have hm := mem_entries_of_accessibleSet33Three a
  rw [show recFun33Three a = 2 from ha2] at hm
  have hchk := checkTrie3_sound checkThreeQ2_fibers hm
  simp only [show ((2 : DoseLevel 3) ≠ 0) by decide, show ((2 : DoseLevel 3) ≠ 1) by decide,
    ↓reduceIte, Bool.or_eq_true] at hchk
  exact hchk.imp (tallySpace_le_iff_leBool3 a.1 fm2_0).mpr (tallySpace_le_iff_leBool3 a.1 fm2_1).mpr

/-- Exact fiber-0 maximal set of 3-dose `3+3` in `Q₂`: `{(2/6, 0/0, 0/0)}`. -/
theorem threeDose_fiber_maximals_zero :
    {q : TallySpace 3 2 | Maximal (· ∈ Subtype.val '' (recFun33Three ⁻¹' {0})) q} = {fm0_0} :=
  maximals_eq_singleton_of_upper (mem_fiber_three_of_lookup (by decide))
    fun _ ↦ threeQ2_fiber0_upper

/-- Exact fiber-1 maximal set of 3-dose `3+3` in `Q₂`: `{(0/0, 0/0, 0/0), (0/6, 2/6, 0/0)}`. -/
theorem threeDose_fiber_maximals_one :
    {q : TallySpace 3 2 | Maximal (· ∈ Subtype.val '' (recFun33Three ⁻¹' {1})) q} =
      {fm1_0, fm1_1} :=
  maximals_eq_pair_of_upper (mem_fiber_three_of_lookup (by decide))
    (mem_fiber_three_of_lookup (by decide))
    (by rw [tallySpace_le_iff_leBool3]; decide) (by rw [tallySpace_le_iff_leBool3]; decide)
    fun _ ↦ threeQ2_fiber1_upper

/-- Exact fiber-2 maximal set of 3-dose `3+3` in `Q₂`: `{(0/3, 0/0, 0/0), (0/3, 0/6, 2/6)}`. -/
theorem threeDose_fiber_maximals_two :
    {q : TallySpace 3 2 | Maximal (· ∈ Subtype.val '' (recFun33Three ⁻¹' {2})) q} =
      {fm2_0, fm2_1} :=
  maximals_eq_pair_of_upper (mem_fiber_three_of_lookup (by decide))
    (mem_fiber_three_of_lookup (by decide))
    (by rw [tallySpace_le_iff_leBool3]; decide) (by rw [tallySpace_le_iff_leBool3]; decide)
    fun _ ↦ threeQ2_fiber2_upper

private theorem mem_lowerClosure_singleton_iff {P : Type*} [Preorder P] (q m : P) :
    q ∈ (lowerClosure ({m} : Set P) : Set P) ↔ q ≤ m := by simp
private theorem mem_lowerClosure_pair_iff {P : Type*} [Preorder P] (q m₁ m₂ : P) :
    q ∈ (lowerClosure ({m₁, m₂} : Set P) : Set P) ↔ q ≤ m₁ ∨ q ≤ m₂ := by simp

private theorem mem_lowerClosure_max3_zero (q : TallySpace 3 2) :
    q ∈ (lowerClosure {x | Maximal (· ∈ Subtype.val '' (recFun33Three ⁻¹' {0})) x} :
      Set (TallySpace 3 2)) ↔ q ≤ fm0_0 := by
  rw [threeDose_fiber_maximals_zero, mem_lowerClosure_singleton_iff]

private theorem mem_lowerClosure_max3_one (q : TallySpace 3 2) :
    q ∈ (lowerClosure {x | Maximal (· ∈ Subtype.val '' (recFun33Three ⁻¹' {1})) x} :
      Set (TallySpace 3 2)) ↔ q ≤ fm1_0 ∨ q ≤ fm1_1 := by
  rw [threeDose_fiber_maximals_one, mem_lowerClosure_pair_iff]

private theorem mem_lowerClosure_max3_two (q : TallySpace 3 2) :
    q ∈ (lowerClosure {x | Maximal (· ∈ Subtype.val '' (recFun33Three ⁻¹' {2})) x} :
      Set (TallySpace 3 2)) ↔ q ≤ fm2_0 ∨ q ≤ fm2_1 := by
  rw [threeDose_fiber_maximals_two, mem_lowerClosure_pair_iff]

/-- Explicit 5-tally right Kan cascade formula for dose `0` of 3-dose `3+3` in `Q₂`. -/
theorem rightKan33Three_eq_zero_iff (q : TallySpace 3 2) :
    rightKanProtocol accessibleSet33Three recFun33Three q = 0 ↔ q ≤ fm0_0 := by
  change rightKanProtocol accessibleSet33Three recFun33Three q = (0 : Fin 3).castSucc ↔ _
  rw [rightKanProtocol_eq_castSucc_iff_maximals accessibleSet33Three_finite,
    Fin.castSucc_zero, mem_lowerClosure_max3_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ absurd hj (Fin.not_lt_zero j)⟩⟩

/-- Explicit 5-tally right Kan cascade formula for dose `1` of 3-dose `3+3` in `Q₂`. -/
theorem rightKan33Three_eq_one_iff (q : TallySpace 3 2) :
    rightKanProtocol accessibleSet33Three recFun33Three q = 1 ↔
      (q ≤ fm1_0 ∨ q ≤ fm1_1) ∧ ¬ q ≤ fm0_0 := by
  change rightKanProtocol accessibleSet33Three recFun33Three q = (1 : Fin 3).castSucc ↔ _
  rw [rightKanProtocol_eq_castSucc_iff_maximals accessibleSet33Three_finite,
    show (1 : Fin 3).castSucc = (1 : DoseLevel 3) from rfl, mem_lowerClosure_max3_one]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ (mem_lowerClosure_max3_zero q).not.mp (h 0 (by decide)),
    fun h0 j hj ↦ ?_⟩
  fin_cases j
  · exact (mem_lowerClosure_max3_zero q).not.mpr h0
  · exact absurd hj (by decide)
  · exact absurd hj (by decide)

/-- Explicit 5-tally right Kan cascade formula for dose `2` of 3-dose `3+3` in `Q₂`. -/
theorem rightKan33Three_eq_two_iff (q : TallySpace 3 2) :
    rightKanProtocol accessibleSet33Three recFun33Three q = 2 ↔
      (q ≤ fm2_0 ∨ q ≤ fm2_1) ∧ ¬ q ≤ fm0_0 ∧ ¬ q ≤ fm1_0 ∧ ¬ q ≤ fm1_1 := by
  change rightKanProtocol accessibleSet33Three recFun33Three q = (2 : Fin 3).castSucc ↔ _
  rw [rightKanProtocol_eq_castSucc_iff_maximals accessibleSet33Three_finite,
    show (2 : Fin 3).castSucc = (2 : DoseLevel 3) from rfl, mem_lowerClosure_max3_two]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨h0, h10, h11⟩ j hj ↦ ?_⟩
  · have h0 : ¬ q ≤ fm0_0 := (mem_lowerClosure_max3_zero q).not.mp (h 0 (by decide))
    have h1 : ¬ (q ≤ fm1_0 ∨ q ≤ fm1_1) := (mem_lowerClosure_max3_one q).not.mp (h 1 (by decide))
    push Not at h1; exact ⟨h0, h1.1, h1.2⟩
  · fin_cases j
    · exact (mem_lowerClosure_max3_zero q).not.mpr h0
    · exact (mem_lowerClosure_max3_one q).not.mpr fun hc ↦ hc.elim h10 h11
    · exact absurd hj (by decide)

/-- Explicit 5-tally right Kan cascade formula for dose `3` of 3-dose `3+3` in `Q₂`. -/
theorem rightKan33Three_eq_three_iff (q : TallySpace 3 2) :
    rightKanProtocol accessibleSet33Three recFun33Three q = 3 ↔
      ¬ q ≤ fm0_0 ∧ ¬ q ≤ fm1_0 ∧ ¬ q ≤ fm1_1 ∧ ¬ q ≤ fm2_0 ∧ ¬ q ≤ fm2_1 := by
  change rightKanProtocol accessibleSet33Three recFun33Three q = Fin.last 3 ↔ _
  rw [rightKanProtocol_eq_last_iff_maximals accessibleSet33Three_finite]
  constructor
  · intro h
    have h0 : ¬ q ≤ fm0_0 := (mem_lowerClosure_max3_zero q).not.mp (h 0)
    have h1 : ¬ (q ≤ fm1_0 ∨ q ≤ fm1_1) := (mem_lowerClosure_max3_one q).not.mp (h 1)
    have h2 : ¬ (q ≤ fm2_0 ∨ q ≤ fm2_1) := (mem_lowerClosure_max3_two q).not.mp (h 2)
    push Not at h1 h2; exact ⟨h0, h1.1, h1.2, h2.1, h2.2⟩
  · rintro ⟨h0, h10, h11, h20, h21⟩ j
    fin_cases j
    · exact (mem_lowerClosure_max3_zero q).not.mpr h0
    · exact (mem_lowerClosure_max3_one q).not.mpr fun hc ↦ hc.elim h10 h11
    · exact (mem_lowerClosure_max3_two q).not.mpr fun hc ↦ hc.elim h20 h21

/-- Threshold tally `g₀ = (2/6, 0/0, 0/0)` of the 3-dose `Q₂` right adjoint. -/
def threeDoseG0 : TallySpace 3 2 := fm0_0
/-- Threshold tally `g₁ = (0/6, 0/0, 0/0)` of the 3-dose `Q₂` right adjoint. -/
def threeDoseG1 : TallySpace 3 2 := ⟨![Tally.mk 0 6 (by decide), 0, 0]⟩
/-- Threshold tally `g₂ = (0/3, 0/6, 0/0)` of the 3-dose `Q₂` right adjoint. -/
def threeDoseG2 : TallySpace 3 2 := ⟨![Tally.mk 0 3 (by decide), Tally.mk 0 6 (by decide), 0]⟩

private theorem threeDoseG0_le_G1 : threeDoseG0 ≤ threeDoseG1 := by
  rw [tallySpace_le_iff_leBool3]; decide
private theorem threeDoseG1_le_G2 : threeDoseG1 ≤ threeDoseG2 := by
  rw [tallySpace_le_iff_leBool3]; decide

/-- Monotone 3-tally right-adjoint threshold family `g₀ ≤ g₁ ≤ g₂` in `Q₂` for 3-dose `3+3`:
`g₀ = (2/6, 0/0, 0/0)`, `g₁ = (0/6, 0/0, 0/0)`, `g₂ = (0/3, 0/6, 0/0)`. -/
def threeDoseG : Fin 3 →o TallySpace 3 2 where
  toFun
    | 0 => threeDoseG0
    | 1 => threeDoseG1
    | 2 => threeDoseG2
  monotone' a b hab := by
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact threeDoseG0_le_G1
    · exact threeDoseG0_le_G1.trans threeDoseG1_le_G2
    · exact absurd hab (by decide)
    · exact le_rfl
    · exact threeDoseG1_le_G2
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
    · exact le_rfl

@[simp] theorem threeDoseG_zero : threeDoseG 0 = threeDoseG0 := rfl
@[simp] theorem threeDoseG_one : threeDoseG 1 = threeDoseG1 := rfl
@[simp] theorem threeDoseG_two : threeDoseG 2 = threeDoseG2 := rfl

/-- Explicit ordering chain `g₀ ≤ g₁ ≤ g₂` for `threeDoseG` in `Q₂`. -/
theorem threeDoseG_chain : threeDoseG 0 ≤ threeDoseG 1 ∧ threeDoseG 1 ≤ threeDoseG 2 :=
  ⟨threeDoseG0_le_G1, threeDoseG1_le_G2⟩

private theorem threeDoseG1_isLUB_pair :
    IsLUB ({fm1_0, fm1_1} : Set (TallySpace 3 2)) threeDoseG1 := by
  apply TallySpace.isLUB_of_coord_sup
  ext i <;> fin_cases i <;>
    simp [fm1_0, fm1_1, threeDoseG1, TallySpace.coordEmbedding_apply,
      etaCoord_three_zero, etaCoord_three_one, etaCoord_three_two,
      gammaCoord_three_zero, gammaCoord_three_one, gammaCoord_three_two]

private theorem threeDoseG2_isLUB_pair :
    IsLUB ({fm2_0, fm2_1} : Set (TallySpace 3 2)) threeDoseG2 := by
  apply TallySpace.isLUB_of_coord_sup
  ext i <;> fin_cases i <;>
    simp [fm2_0, fm2_1, threeDoseG2, TallySpace.coordEmbedding_apply,
      etaCoord_three_zero, etaCoord_three_one, etaCoord_three_two,
      gammaCoord_three_zero, gammaCoord_three_one, gammaCoord_three_two]

/-- Each `threeDoseG d` is the exact fiber least upper bound `⋁ F⁻¹(d)` for 3-dose `3+3` in
`Q₂`. -/
theorem threeDoseG_isLUB_fiber (d : Fin 3) :
    IsLUB
      {q : TallySpace 3 2 | ∃ hq : q ∈ accessibleSet33Three, recFun33Three ⟨q, hq⟩ = d.castSucc}
      (threeDoseG d) := by
  fin_cases d
  · refine isLUB_of_subset_of_isLUB (W := {fm0_0}) ?_ isLUB_singleton ?_
    · rintro x rfl; exact mem_fiber_three_mk (k := (0 : DoseLevel 3)) (by decide)
    · rintro x ⟨hx, hval⟩; exact threeQ2_fiber0_upper ⟨⟨x, hx⟩, hval, rfl⟩
  · refine isLUB_of_subset_of_isLUB (W := {fm1_0, fm1_1}) ?_ threeDoseG1_isLUB_pair ?_
    · rintro x (rfl | rfl)
      · exact mem_fiber_three_mk (k := (1 : DoseLevel 3)) (by decide)
      · exact mem_fiber_three_mk (k := (1 : DoseLevel 3)) (by decide)
    · rintro x ⟨hx, hval⟩
      exact (threeQ2_fiber1_upper ⟨⟨x, hx⟩, hval, rfl⟩).elim
        (fun h ↦ h.trans (threeDoseG1_isLUB_pair.1 (Or.inl rfl)))
        (fun h ↦ h.trans (threeDoseG1_isLUB_pair.1 (Or.inr rfl)))
  · refine isLUB_of_subset_of_isLUB (W := {fm2_0, fm2_1}) ?_ threeDoseG2_isLUB_pair ?_
    · rintro x (rfl | rfl)
      · exact mem_fiber_three_mk (k := (2 : DoseLevel 3)) (by decide)
      · exact mem_fiber_three_mk (k := (2 : DoseLevel 3)) (by decide)
    · rintro x ⟨hx, hval⟩
      exact (threeQ2_fiber2_upper ⟨⟨x, hx⟩, hval, rfl⟩).elim
        (fun h ↦ h.trans (threeDoseG2_isLUB_pair.1 (Or.inl rfl)))
        (fun h ↦ h.trans (threeDoseG2_isLUB_pair.1 (Or.inr rfl)))

/-- Each `threeDoseG d` is also the least upper bound of the downward-closed level set
`{q ∈ accessibleSet33Three | recFun33Three q ≤ d.castSucc}`. -/
theorem threeDoseG_isLUB_sublevel (d : Fin 3) :
    IsLUB
      {q : TallySpace 3 2 | ∃ hq : q ∈ accessibleSet33Three, recFun33Three ⟨q, hq⟩ ≤ d.castSucc}
      (threeDoseG d) := by
  refine isLUB_of_subset_of_isLUB
    (W := {q : TallySpace 3 2 |
      ∃ hq : q ∈ accessibleSet33Three, recFun33Three ⟨q, hq⟩ = d.castSucc})
    (fun _ ⟨hx, heq⟩ ↦ ⟨hx, heq.le⟩) (threeDoseG_isLUB_fiber d) ?_
  rintro x ⟨hx, hle⟩
  let j : Fin 3 := ⟨(recFun33Three ⟨x, hx⟩).1, lt_of_le_of_lt hle d.2⟩
  exact ((threeDoseG_isLUB_fiber j).1 ⟨hx, Fin.ext rfl⟩).trans (threeDoseG.monotone hle)

/-- Cautious global safety domination in `Q₂`: for every tally `q`, the lower Galois enrollment
generated by `threeDoseG` never exceeds `rightKanProtocol accessibleSet33Three recFun33Three q`. -/
theorem galoisEnrollment_threeDoseG_le_rightKan (q : TallySpace 3 2) :
    galoisEnrollment threeDoseG q ≤
      rightKanProtocol accessibleSet33Three recFun33Three q :=
  OrderHom.galoisCascade_le_preorderRightKan_of_isLUB
    accessibleSet33Three recFun33Three threeDoseG threeDoseG_isLUB_sublevel q

/-- Minimality of `threeDoseG` among cautious monotone threshold families for 3-dose `3+3` in
`Q₂`. -/
theorem threeDoseG_le_of_cautious {g' : Fin 3 →o TallySpace 3 2}
    (hg' : ∀ a : accessibleSet33Three, galoisEnrollment g' a.1 ≤ recFun33Three a) (d : Fin 3) :
    threeDoseG d ≤ g' d :=
  OrderHom.le_of_isLUB_of_galoisCascade_le
    accessibleSet33Three recFun33Three threeDoseG threeDoseG_isLUB_sublevel hg' d

/-- Strict safety separation between the lower Galois and right Kan extensions of 3-dose `3+3`
in `Q₂`: at `q = (0/5, 0/0, 0/0)`, `galoisEnrollment threeDoseG q = 1 < 3 = rightKanProtocol`. -/
theorem galoisEnrollment_threeDoseG_lt_rightKan_witness :
    let q : TallySpace 3 2 := ⟨singleTally 0 (Tally.mk 0 5 (by decide))⟩
    galoisEnrollment threeDoseG q = 1 ∧
      rightKanProtocol accessibleSet33Three recFun33Three q = 3 ∧
      galoisEnrollment threeDoseG q < rightKanProtocol accessibleSet33Three recFun33Three q := by
  intro q
  have hgal : galoisEnrollment threeDoseG q = 1 := by
    change galoisEnrollment threeDoseG q = (1 : Fin 3).castSucc
    rw [galoisEnrollment_eq_castSucc_iff]
    refine ⟨by rw [threeDoseG_one, tallySpace_le_iff_leBool3]; decide, fun j hj ↦ ?_⟩
    fin_cases j
    · change ¬ q ≤ threeDoseG 0; rw [threeDoseG_zero, tallySpace_le_iff_leBool3]; decide
    · exact absurd hj (by decide)
    · exact absurd hj (by decide)
  have hkan : rightKanProtocol accessibleSet33Three recFun33Three q = 3 := by
    rw [rightKan33Three_eq_three_iff]
    refine ⟨by rw [tallySpace_le_iff_leBool3]; decide, by rw [tallySpace_le_iff_leBool3]; decide,
      by rw [tallySpace_le_iff_leBool3]; decide, by rw [tallySpace_le_iff_leBool3]; decide,
      by rw [tallySpace_le_iff_leBool3]; decide⟩
  exact ⟨hgal, hkan, by rw [hgal, hkan]; decide⟩

/-- Strict safety separation between the right Kan extension and raw `3+3` at the accessible
flaw tally `(0/3, 1/6, 1/6)`: `rightKanProtocol = 2 < 3 = recFun33Three`. -/
theorem rightKan_threeDose_lt_raw_witness :
    ∃ h : (⟨flawTallyLow 3 (by decide)⟩ : TallySpace 3 2) ∈ accessibleSet33Three,
      rightKanProtocol accessibleSet33Three recFun33Three ⟨flawTallyLow 3 (by decide)⟩ = 2 ∧
        recFun33Three ⟨⟨flawTallyLow 3 (by decide)⟩, h⟩ = 3 ∧
        rightKanProtocol accessibleSet33Three recFun33Three ⟨flawTallyLow 3 (by decide)⟩ <
          recFun33Three ⟨⟨flawTallyLow 3 (by decide)⟩, h⟩ := by
  have hmem : (⟨flawTallyLow 3 (by decide)⟩ : TallySpace 3 2) ∈ accessibleSet33Three :=
    (mem_accessibleSet33Three_iff_exec _).mpr ⟨none, exec33_flawTallyLow 3 (by decide)⟩
  have hraw : recFun33Three ⟨⟨flawTallyLow 3 (by decide)⟩, hmem⟩ = 3 := by
    rw [recFun33Three_eq_of_exec (exec33_flawTallyLow 3 (by decide)), rec33OfState_none,
      finRec33_flawTallyLow 3 (by decide)]; rfl
  have hkan :
      rightKanProtocol accessibleSet33Three recFun33Three ⟨flawTallyLow 3 (by decide)⟩ = 2 := by
    rw [rightKan33Three_eq_two_iff]
    refine ⟨Or.inr (by rw [tallySpace_le_iff_leBool3]; decide),
      by rw [tallySpace_le_iff_leBool3]; decide, by rw [tallySpace_le_iff_leBool3]; decide,
      by rw [tallySpace_le_iff_leBool3]; decide⟩
  exact ⟨hmem, hkan, hraw, by rw [hkan, hraw]; decide⟩

end ThreeDoseQ2

end Papers.arxiv_2507_01370
