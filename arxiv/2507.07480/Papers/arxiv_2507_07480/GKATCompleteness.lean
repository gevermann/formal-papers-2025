module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kappé, "On Propositional Program
   Equivalence (extended abstract)", arXiv:2507.07480, https://arxiv.org/abs/2507.07480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07480.GKATAxioms
import Papers.arxiv_2507_07480.KATAutomata
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Completeness of GKAT Axiomatizations (`main.tex:140, 143, 363, 464-465, 567, 575-577`)

This module proves syntactic GKAT derivations (including the Figure 1 tree-traversal equivalence
in `GKATEquivUFP`) and the two multi-variable unique-solutions (`UA`) completeness theorems
discussed in Tobias Kappé's paper:

- **Schmid et al. Bisimilarity Completeness (`main.tex:575-577`)**: `GKATBisimEquivUA` (Figure 4
  without `e · 0 ≡ 0`, plus `UA`) is sound and complete with respect to GKAT bisimilarity
  `GKATBisimilar` over arbitrary primitive test and action alphabets `T` and `A`.
- **Smolka et al. Language Completeness (`main.tex:464-465, 577`)**: `GKATEquivUA` (Figure 4
  including `e · 0 ≡ 0`, plus `UA`) is sound and complete with respect to guarded-string language
  equivalence `gkatGuardLang` (and hence functional relational / partial-function semantics) over
  arbitrary `T` and `A`.

## Main results

- `gkat_loop_post_guard`, `gkat_inf_loop_eq_zero`: `e^(b) ≡ e^(b) · b̄` and `e^(1) ≡ 0` in
  `GKATEquivUFP` (`main.tex:567`).
- `tripleLoop_gkatEquivUFP_singleLoop`: Figure 1 tree-traversal equivalence proved purely inside
  `GKATEquivUFP` (`main.tex:140, 143, 363`).
- `gkatBisimEquivUA_complete`, `gkatBisimilar_iff_gkatBisimEquivUA`: Completeness and exact
  characterization of `GKATBisimEquivUA` (`main.tex:575-577`).
- `gkatEquivUA_complete`, `gkatGuardLang_eq_iff_gkatEquivUA`,
  `forall_functional_relSem_eq_iff_gkatEquivUA`, `forall_pfunSem_eq_iff_gkatEquivUA`:
  Completeness and exact characterization of `GKATEquivUA` (`main.tex:380, 464-465, 577`).
-/

public section

namespace Papers.arxiv_2507_07480

universe u v w

/-! ## Syntactic GKAT derivations (`main.tex:140, 143, 363, 567`) -/

/-- Loop post-condition law (`main.tex:567`): `e^(b) ≡ e^(b) · b̄` in `GKATEquivUFP`. -/
theorem gkat_loop_post_guard {T : Type u} {A : Type v} (b : BExp T) (e : GExp T A) :
    GKATEquivUFP (.loop b e) (.seq (.loop b e) (.test b.not)) := by
  let e' := GExp.seq (.test (skipTest e).not) e
  have hpeel : GKATEquivUFP (.loop b e) (.loop b e') :=
    .of_base (.of_bisim (gkatBase_loop_peel_skipTest b e))
  have hprod : BExpEquiv (skipTest e') .zero := bExpEquiv_iff.mpr fun α ↦ by simp [e']
  have hsol : GKATEquivUFP (.loop b e') (.ite b (.seq e' (.loop b e')) (.test b.not)) :=
    .of_base (.of_bisim (
      .trans (.loop_unroll b e') <|
      .trans (.ite_skew_comm b _ (.test .one)) <|
      .trans (.ite_guard b.not (.test .one) _) <|
      .trans (.ite_congr (bExpEquiv_refl b.not) (.seq_one (.test b.not)) (.refl _)) <|
      .trans (.ite_skew_comm b.not (.test b.not) _) <|
      .ite_congr (bExpEquiv_iff.mpr fun α ↦ by simp) (.refl _) (.refl _)))
  have hufp : GKATEquivUFP (.loop b e') (.seq (.loop b e') (.test b.not)) := .ufp hsol hprod
  exact .trans hpeel (.trans hufp (.seq_congr (.symm hpeel) (.of_base (.of_bisim (.refl _)))))

/-- Infinite loop collapses to `0` (`main.tex:567`): `e^(1) ≡ 0` in `GKATEquivUFP`. -/
theorem gkat_inf_loop_eq_zero {T : Type u} {A : Type v} (e : GExp T A) :
    GKATEquivUFP (.loop .one e) (.test .zero) :=
  .trans (gkat_loop_post_guard .one e) <|
  .trans (.seq_congr (.of_base (.of_bisim (.refl _)))
    (.of_base (.of_bisim (.test_congr (c := .zero) (bExpEquiv_iff.mpr fun α ↦ by simp)))))
    (.of_base (.seq_zero _))

/-- **Figure 1 Tree-Traversal Equivalence inside GKAT (`main.tex:140, 143, 363`)**:
`e · f^(b) · (g · f^(b))^(c) ≡ e · (f +_b g)^(b + c)` proved purely syntactically in
`GKATEquivUFP` (using only Figure 4 and 1-variable UFP). -/
theorem tripleLoop_gkatEquivUFP_singleLoop {T : Type u} {A : Type v}
    (b c : BExp T) (e f g : GExp T A) :
    GKATEquivUFP (tripleLoopGKAT b c e f g) (singleLoopGKAT b c e f g) := by
  rw [tripleLoopGKAT_eq, singleLoopGKAT_eq]
  apply GKATEquivUFP.seq_congr (.of_base (.of_bisim (.refl e)))
  let L : GExp T A := .seq (.loop b f) (.loop c (.seq g (.loop b f)))
  let h : GExp T A := .ite b f g
  let h' : GExp T A := .seq (.test (skipTest h).not) h
  have hprod : BExpEquiv (skipTest h') .zero := bExpEquiv_iff.mpr fun α ↦ by simp [h']
  have hL_base : GKATBisimBase L (.ite (b.or c) (.seq h' L) (.test .one)) := by
    apply gkatBase_of_test_split b
    · have hle_or : ∀ α, b.evalAtom α → (b.or c).evalAtom α :=
        fun _ hb ↦ (BExp.evalAtom_or b c _).mpr (Or.inl hb)
      have hskip_b : BExpEquiv (b.and (skipTest h).not) (b.and (skipTest f).not) :=
        bExpEquiv_iff.mpr fun α ↦ by simp [h]; tauto
      have hL_b : GKATBisimBase (.seq (.test b) L)
          (.seq (.test b) (.seq (.seq (.test (skipTest f).not) f) L)) := by
        refine .trans (.seq_congr (.refl _)
          (.seq_congr (gkatBase_loop_peel_skipTest b f) (.refl _))) ?_
        refine .trans (.seq_congr (.refl _) (.seq_congr (.loop_unroll b _) (.refl _))) ?_
        refine .trans (.seq_congr (.refl _) (.symm (.ite_right_distrib b _ (.test .one) _))) ?_
        refine .trans (gkatBase_test_ite_left (fun _ hb ↦ hb) _ _) ?_
        refine .trans (.seq_congr (.refl _) (.seq_assoc _ _ _)) ?_
        exact .seq_congr (.refl _) (.seq_congr (.refl _)
          (.seq_congr (.symm (gkatBase_loop_peel_skipTest b f)) (.refl _)))
      have hR_b : GKATBisimBase (.seq (.test b) (.ite (b.or c) (.seq h' L) (.test .one)))
          (.seq (.test b) (.seq (.seq (.test (skipTest f).not) f) L)) := by
        refine .trans (gkatBase_test_ite_left hle_or (.seq h' L) (.test .one)) ?_
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (.symm (.seq_assoc _ _ _)) (.refl L)) ?_
        refine .trans (.seq_congr (.seq_congr (.trans (.symm (.test_and _ _))
          (.test_congr hskip_b)) (.refl h)) (.refl L)) ?_
        refine .trans (.seq_congr (gkatBase_test_ite_left (c := b.and (skipTest f).not)
          (fun _ hba ↦ ((BExp.evalAtom_and _ _ _).mp hba).1) f g) (.refl L)) ?_
        refine .trans (.seq_congr (.seq_congr (.test_and _ _) (.refl f)) (.refl L)) ?_
        refine .trans (.seq_congr (.seq_assoc _ _ _) (.refl L)) ?_
        exact .seq_assoc _ _ _
      exact .trans hL_b (.symm hR_b)
    · apply gkatBase_of_test_split c
      · have hle_or : ∀ α, (c.and b.not).evalAtom α → (b.or c).evalAtom α :=
          fun _ hc ↦ (BExp.evalAtom_or b c _).mpr (Or.inr ((BExp.evalAtom_and _ _ _).mp hc).1)
        have hfb : GKATBisimBase (.seq (.test b.not) (.loop b f))
            (.seq (.test b.not) (.test .one)) :=
          .trans (.seq_congr (.refl _) (.loop_unroll b f))
            (gkatBase_test_ite_right (fun _ hnb ↦ (BExp.evalAtom_not _ _).mp hnb) _ (.test .one))
        have hLb : GKATBisimBase (.seq (.test b.not) L)
            (.seq (.test b.not) (.loop c (.seq g (.loop b f)))) :=
          .trans (.symm (.seq_assoc _ _ _)) <|
          .trans (.seq_congr hfb (.refl _)) <|
          .trans (.seq_assoc _ _ _) (.seq_congr (.refl _) (.one_seq _))
        have hskip_c : BExpEquiv ((c.and b.not).and (skipTest h).not)
            ((c.and b.not).and (skipTest (.seq g (.loop b f))).not) :=
          bExpEquiv_iff.mpr fun α ↦ by simp [h]; tauto
        have hL_bc : GKATBisimBase (.seq (.test c) (.seq (.test b.not) L))
            (.seq (.test (c.and b.not)) (.seq (.test (skipTest h).not) (.seq g L))) := by
          refine .trans (.seq_congr (.refl _) hLb) ?_
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.test_and c b.not)) (.refl _)) ?_
          refine .trans (.seq_congr (.refl _)
            (gkatBase_loop_peel_skipTest c (.seq g (.loop b f)))) ?_
          refine .trans (.seq_congr (.refl _) (.loop_unroll c _)) ?_
          refine .trans (gkatBase_test_ite_left (c := c.and b.not)
            (fun _ hcb ↦ ((BExp.evalAtom_and _ _ _).mp hcb).1) _ (.test .one)) ?_
          refine .trans (.seq_congr (.refl _)
            (.seq_congr (.refl _) (.symm (gkatBase_loop_peel_skipTest c (.seq g (.loop b f)))))) ?_
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.seq_assoc _ _ _)) (.refl _)) ?_
          refine .trans (.seq_congr (.seq_congr (.trans (.symm (.test_and _ _))
            (.trans (.symm (.test_congr hskip_c)) (.test_and _ _))) (.refl _)) (.refl _)) ?_
          refine .trans (.seq_congr (.seq_assoc _ _ _) (.refl _)) ?_
          refine .trans (.seq_assoc _ _ _) ?_
          refine .seq_congr (.refl _) ?_
          refine .trans (.seq_assoc _ _ _) ?_
          exact .seq_congr (.refl _) (.seq_assoc _ _ _)
        have hR_bc : GKATBisimBase (.seq (.test c) (.seq (.test b.not)
            (.ite (b.or c) (.seq h' L) (.test .one))))
            (.seq (.test (c.and b.not)) (.seq (.test (skipTest h).not) (.seq g L))) := by
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.test_and c b.not)) (.refl _)) ?_
          refine .trans (gkatBase_test_ite_left hle_or (.seq h' L) (.test .one)) ?_
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.seq_assoc _ _ _)) (.refl L)) ?_
          refine .trans (.seq_congr (.seq_congr (.symm (.test_and _ _)) (.refl h)) (.refl L)) ?_
          refine .trans (.seq_congr (gkatBase_test_ite_right
            (c := (c.and b.not).and (skipTest h).not)
            (fun _ hcb ↦ (BExp.evalAtom_not _ _).mp
              ((BExp.evalAtom_and _ _ _).mp ((BExp.evalAtom_and _ _ _).mp hcb).1).2)
            f g) (.refl L)) ?_
          refine .trans (.seq_congr (.seq_congr (.test_and _ _) (.refl g)) (.refl L)) ?_
          refine .trans (.seq_congr (.seq_assoc _ _ _) (.refl L)) ?_
          exact .trans (.seq_assoc _ _ _) (.seq_congr (.refl _) (.seq_assoc _ _ _))
        exact .trans hL_bc (.symm hR_bc)
      · have hle_nor : ∀ α, (c.not.and b.not).evalAtom α → ¬ (b.or c).evalAtom α := by
          intro α hcb
          simp only [BExp.evalAtom_and, BExp.evalAtom_not, BExp.evalAtom_or, not_or] at hcb ⊢
          exact ⟨hcb.2, hcb.1⟩
        have hfb : GKATBisimBase (.seq (.test b.not) (.loop b f))
            (.seq (.test b.not) (.test .one)) :=
          .trans (.seq_congr (.refl _) (.loop_unroll b f))
            (gkatBase_test_ite_right (fun _ hnb ↦ (BExp.evalAtom_not _ _).mp hnb) _ (.test .one))
        have hL_nbc : GKATBisimBase (.seq (.test c.not) (.seq (.test b.not) L))
            (.seq (.test (c.not.and b.not)) (.test .one)) := by
          refine .trans (.seq_congr (.refl _) (.symm (.seq_assoc _ _ _))) ?_
          refine .trans (.seq_congr (.refl _) (.seq_congr hfb (.refl _))) ?_
          refine .trans (.seq_congr (.refl _) (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.refl _) (.seq_congr (.refl _) (.one_seq _))) ?_
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.test_and c.not b.not)) (.refl _)) ?_
          refine .trans (.seq_congr (.refl _) (.loop_unroll c _)) ?_
          exact gkatBase_test_ite_right (c := c.not.and b.not)
            (fun _ hcb ↦ (BExp.evalAtom_not _ _).mp ((BExp.evalAtom_and _ _ _).mp hcb).1)
            _ (.test .one)
        have hR_nbc : GKATBisimBase (.seq (.test c.not) (.seq (.test b.not)
            (.ite (b.or c) (.seq h' L) (.test .one))))
            (.seq (.test (c.not.and b.not)) (.test .one)) := by
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.test_and c.not b.not)) (.refl _)) ?_
          exact gkatBase_test_ite_right hle_nor (.seq h' L) (.test .one)
        exact .trans hL_nbc (.symm hR_nbc)
  exact .trans (.ufp (.of_base (.of_bisim hL_base)) hprod) <|
    .trans (.of_base (.of_bisim (.seq_one _)))
      (.symm (.of_base (.of_bisim (gkatBase_loop_peel_skipTest (b.or c) h))))

/-! ## Case-tree expansion and the fundamental theorem in `GKATBisimBase` -/

/-- Left-distributivity of a test over guarded choice in `GKATBisimBase`:
`b · (e +_d f) ≡ b · e +_d b · f`. -/
private theorem gkatBase_test_seq_ite {T : Type u} {A : Type v}
    (b d : BExp T) (e f : GExp T A) :
    GKATBisimBase (.seq (.test b) (.ite d e f))
      (.ite d (.seq (.test b) e) (.seq (.test b) f)) := by
  apply gkatBase_of_test_split d
  · refine .trans (.symm (.seq_assoc _ _ _)) ?_
    refine .trans (.seq_congr (.symm (.test_and d b)) (.refl _)) ?_
    refine .trans (gkatBase_test_ite_left (c := d.and b)
      (fun _ h ↦ ((BExp.evalAtom_and _ _ _).mp h).1) e f) ?_
    refine .trans (.seq_congr (.test_and d b) (.refl e)) ?_
    refine .trans (.seq_assoc _ _ _) ?_
    exact .symm (gkatBase_test_ite_left (fun _ h ↦ h) _ _)
  · refine .trans (.symm (.seq_assoc _ _ _)) ?_
    refine .trans (.seq_congr (.symm (.test_and d.not b)) (.refl _)) ?_
    refine .trans (gkatBase_test_ite_right (c := d.not.and b)
      (fun _ h ↦ (BExp.evalAtom_not _ _).mp ((BExp.evalAtom_and _ _ _).mp h).1) e f) ?_
    refine .trans (.seq_congr (.test_and d.not b) (.refl f)) ?_
    refine .trans (.seq_assoc _ _ _) ?_
    exact .symm (gkatBase_test_ite_right (fun _ h ↦ (BExp.evalAtom_not _ _).mp h) _ _)

/-- Nested guarded conditional branching on a list of finite atoms. -/
private noncomputable def guardedCaseList {T : Type u} {A : Type v} [Fintype T]
    (f : FinAtom T → GExp T A) : List (FinAtom T) → GExp T A
  | [] => .test .zero
  | α :: l => .ite (atomBExp α) (f α) (guardedCaseList f l)

/-- Nested guarded RHS branching on a list of finite atoms. -/
private noncomputable def guardedRHSCaseList {T : Type u} {A : Type v} [Fintype T] {n : ℕ}
    (f : FinAtom T → GuardedRHS T A n) : List (FinAtom T) → GuardedRHS T A n
  | [] => .const (.test .zero)
  | α :: l => .ite (atomBExp α) (f α) (guardedRHSCaseList f l)

private theorem guardedRHSCaseList_subst {T : Type u} {A : Type v} [Fintype T] {n : ℕ}
    (f : FinAtom T → GuardedRHS T A n) (x : Fin n → GExp T A) (l : List (FinAtom T)) :
    (guardedRHSCaseList f l).subst x = guardedCaseList (fun α ↦ (f α).subst x) l := by
  induction l with
  | nil => simp [guardedRHSCaseList, guardedCaseList]
  | cons α l ih => simp [guardedRHSCaseList, guardedCaseList, ih]

private theorem guardedRHSCaseList_isProductive {T : Type u} {A : Type v} [Fintype T] {n : ℕ}
    (f : FinAtom T → GuardedRHS T A n) (l : List (FinAtom T))
    (hf : ∀ α ∈ l, (f α).IsProductive) :
    (guardedRHSCaseList f l).IsProductive := by
  induction l with
  | nil => simp [guardedRHSCaseList]
  | cons α l ih =>
    simp only [guardedRHSCaseList, GuardedRHS.isProductive_ite]
    exact ⟨hf α (List.mem_cons_self), ih fun β hβ ↦ hf β (List.mem_cons_of_mem α hβ)⟩

private theorem isProductive_seqVar_act {T : Type u} {A : Type v} {n : ℕ} (p : A) (j : Fin n) :
    (GuardedRHS.seqVar (T := T) (.act p) j).IsProductive := by
  rw [GuardedRHS.isProductive_seqVar, bExpEquiv_iff]
  intro β; simp

/-- Disjunction of the atom tests in a list `l`. -/
private noncomputable def disjAtoms {T : Type u} [Fintype T] : List (FinAtom T) → BExp T
  | [] => .zero
  | α :: l => (atomBExp α).or (disjAtoms l)

private theorem disjAtoms_evalAtom {T : Type u} [Fintype T] (l : List (FinAtom T)) (β : Atom T) :
    (disjAtoms l).evalAtom β ↔ ∃ α ∈ l, β = α.toAtom := by
  induction l with
  | nil => simp [disjAtoms]
  | cons α l ih =>
    simp only [disjAtoms, BExp.evalAtom_or, atomBExp_evalAtom, ih, List.mem_cons,
      exists_eq_or_imp]

/-- A test `c` holding on every atom in `l` acts as a left identity on `guardedCaseList f l`
in `GKATBisimBase`. -/
private theorem gkatBase_test_guardedCaseList {T : Type u} {A : Type v} [Fintype T]
    (c : BExp T) (f : FinAtom T → GExp T A) (l : List (FinAtom T))
    (hc : ∀ α ∈ l, c.evalAtom α.toAtom) :
    GKATBisimBase (.seq (.test c) (guardedCaseList f l)) (guardedCaseList f l) := by
  induction l with
  | nil =>
    exact .trans (.symm (.test_and c .zero))
      (.test_congr (c := .zero) (bExpEquiv_iff.mpr fun α ↦ by simp))
  | cons α l ih =>
    dsimp only [guardedCaseList]
    refine .trans (gkatBase_test_seq_ite c (atomBExp α) (f α) (guardedCaseList f l)) ?_
    have hbranch : GKATBisimBase (.ite (atomBExp α) (.seq (.test c) (f α))
        (.seq (.test c) (guardedCaseList f l)))
        (.ite (atomBExp α) (f α) (.seq (.test c) (guardedCaseList f l))) := by
      refine .trans (.ite_guard (atomBExp α) _ _) ?_
      refine .trans (.ite_congr (bExpEquiv_refl _)
        (.trans (.symm (.seq_assoc _ _ _))
          (.trans (.seq_congr (.trans (.symm (.test_and (atomBExp α) c))
            (.test_congr (b := (atomBExp α).and c) (c := atomBExp α) (bExpEquiv_iff.mpr fun β ↦ by
              rw [BExp.evalAtom_and, atomBExp_evalAtom]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hc α List.mem_cons_self⟩⟩))) (.refl _))
            (.refl _))) (.refl _)) ?_
      exact .symm (.ite_guard (atomBExp α) (f α) _)
    exact .trans hbranch (.ite_congr (bExpEquiv_refl _) (.refl _)
      (ih fun β hβ ↦ hc β (List.mem_cons_of_mem α hβ)))

/-- `GKATBisimBase` case-tree assembly over any duplicate-free list of finite atoms. -/
private theorem gkatBase_disjAtoms_seq {T : Type u} {A : Type v} [Fintype T]
    (e : GExp T A) (f : FinAtom T → GExp T A) (l : List (FinAtom T)) (hl : l.Nodup)
    (hf : ∀ α ∈ l, GKATBisimBase (.seq (.test (atomBExp α)) e) (.seq (.test (atomBExp α)) (f α))) :
    GKATBisimBase (.seq (.test (disjAtoms l)) e) (guardedCaseList f l) := by
  induction l with
  | nil =>
    exact .zero_seq e
  | cons α l ih =>
    rcases List.nodup_cons.mp hl with ⟨hnotmem, hl'⟩
    dsimp only [disjAtoms, guardedCaseList]
    apply gkatBase_of_test_split (atomBExp α)
    · refine .trans (.symm (.seq_assoc _ _ _)) ?_
      refine .trans (.seq_congr (.trans (.symm (.test_and _ _))
        (.test_congr (b := (atomBExp α).and ((atomBExp α).or (disjAtoms l))) (c := atomBExp α)
          (bExpEquiv_iff.mpr fun β ↦ by simp; tauto))) (.refl e)) ?_
      refine .trans (hf α List.mem_cons_self) ?_
      exact .symm (gkatBase_test_ite_left (fun _ h ↦ h) _ _)
    · have hbe : BExpEquiv ((atomBExp α).not.and ((atomBExp α).or (disjAtoms l)))
          (disjAtoms l) := by
        rw [bExpEquiv_iff]
        intro β
        rw [BExp.evalAtom_and, BExp.evalAtom_not, BExp.evalAtom_or, atomBExp_evalAtom,
          disjAtoms_evalAtom]
        constructor
        · rintro ⟨hne, rfl | hmem⟩
          · exact (hne rfl).elim
          · exact hmem
        · rintro ⟨γ, hγ, rfl⟩
          refine ⟨fun hEq ↦ hnotmem (FinAtom.toAtom_injective hEq ▸ hγ), Or.inr ⟨γ, hγ, rfl⟩⟩
      refine .trans (.symm (.seq_assoc _ _ _)) ?_
      refine .trans (.seq_congr (.trans (.symm (.test_and _ _)) (.test_congr hbe)) (.refl e)) ?_
      refine .trans (ih hl' fun γ hγ ↦ hf γ (List.mem_cons_of_mem α hγ)) ?_
      refine .trans (.symm (gkatBase_test_guardedCaseList (atomBExp α).not f l ?_)) ?_
      · intro γ hγ
        rw [BExp.evalAtom_not, atomBExp_evalAtom]
        exact fun hEq ↦ hnotmem (FinAtom.toAtom_injective hEq ▸ hγ)
      · exact .symm (gkatBase_test_ite_right (fun _ h ↦ (BExp.evalAtom_not _ _).mp h) _ _)

/-- **Pointwise operational expansion in `GKATBisimBase`**: at every finite atom `α`, `e` agrees
under `atomBExp α` with its Figure 6 acceptance, derivative step, or rejection (using zero
instances of `e · 0 ≡ 0`). -/
private theorem gkatBase_atom_branch {T : Type u} {A : Type v} [Fintype T]
    (e : GExp T A) (α : FinAtom T) :
    (GKATAccept e α.toAtom →
      GKATBisimBase (.seq (.test (atomBExp α)) e) (.seq (.test (atomBExp α)) (.test .one))) ∧
    (∀ p e', GKATStep e α.toAtom p e' →
      GKATBisimBase (.seq (.test (atomBExp α)) e)
        (.seq (.test (atomBExp α)) (.seq (.act p) e'))) ∧
    (¬ GKATAccept e α.toAtom → (∀ p e', ¬ GKATStep e α.toAtom p e') →
      GKATBisimBase (.seq (.test (atomBExp α)) e) (.seq (.test (atomBExp α)) (.test .zero))) := by
  let a := atomBExp α
  induction e with
  | test b =>
    refine ⟨fun hacc ↦ ?_, fun _ _ hst ↦ (by cases hst), fun hnacc _ ↦ ?_⟩
    · rw [gkatAccept_test] at hacc
      refine .trans (.symm (.test_and a b)) (.trans ?_ (.test_and a .one))
      exact .test_congr (bExpEquiv_iff.mpr fun β ↦ by
        rw [BExp.evalAtom_and, BExp.evalAtom_and, atomBExp_evalAtom, BExp.evalAtom_one]
        exact ⟨fun h ↦ ⟨h.1, trivial⟩, fun h ↦ ⟨h.1, h.1 ▸ hacc⟩⟩)
    · rw [gkatAccept_test] at hnacc
      refine .trans (.symm (.test_and a b)) (.trans ?_ (.test_and a .zero))
      exact .test_congr (bExpEquiv_iff.mpr fun β ↦ by
        rw [BExp.evalAtom_and, BExp.evalAtom_and, atomBExp_evalAtom, BExp.evalAtom_zero]
        exact ⟨fun h ↦ (hnacc (h.1 ▸ h.2)).elim, fun h ↦ h.2.elim⟩)
  | act q =>
    refine ⟨fun hacc ↦ (by simp at hacc), fun p e' hst ↦ ?_, fun _ hnostep ↦ ?_⟩
    · cases hst
      exact .seq_congr (.refl _) (.symm (.seq_one (.act q)))
    · exact (hnostep q (.test .one) (.act q α.toAtom)).elim
  | ite b e₁ e₂ ih₁ ih₂ =>
    by_cases hb : b.evalAtom α.toAtom
    · have hred : GKATBisimBase (.seq (.test a) (.ite b e₁ e₂)) (.seq (.test a) e₁) :=
        gkatBase_test_ite_left (fun β h ↦ ((atomBExp_evalAtom α β).mp h) ▸ hb) e₁ e₂
      refine ⟨fun hacc ↦ ?_, fun p e' hst ↦ ?_, fun hnacc hnostep ↦ ?_⟩
      · rw [gkatAccept_ite] at hacc
        rcases hacc with ⟨_, h₁⟩ | ⟨hnb, _⟩
        · exact .trans hred (ih₁.1 h₁)
        · exact (hnb hb).elim
      · cases hst with
        | ite_left hst₁ _ => exact .trans hred (ih₁.2.1 p e' hst₁)
        | ite_right _ hnb => exact (hnb hb).elim
      · exact .trans hred (ih₁.2.2
          (fun h₁ ↦ hnacc ((gkatAccept_ite b e₁ e₂ _).mpr (Or.inl ⟨hb, h₁⟩)))
          (fun p e' hst₁ ↦ hnostep p e' (.ite_left hst₁ hb)))
    · have hred : GKATBisimBase (.seq (.test a) (.ite b e₁ e₂)) (.seq (.test a) e₂) :=
        gkatBase_test_ite_right (fun β h ↦ ((atomBExp_evalAtom α β).mp h) ▸ hb) e₁ e₂
      refine ⟨fun hacc ↦ ?_, fun p e' hst ↦ ?_, fun hnacc hnostep ↦ ?_⟩
      · rw [gkatAccept_ite] at hacc
        rcases hacc with ⟨hb', _⟩ | ⟨_, h₂⟩
        · exact (hb hb').elim
        · exact .trans hred (ih₂.1 h₂)
      · cases hst with
        | ite_left _ hb' => exact (hb hb').elim
        | ite_right hst₂ _ => exact .trans hred (ih₂.2.1 p e' hst₂)
      · exact .trans hred (ih₂.2.2
          (fun h₂ ↦ hnacc ((gkatAccept_ite b e₁ e₂ _).mpr (Or.inr ⟨hb, h₂⟩)))
          (fun p e' hst₂ ↦ hnostep p e' (.ite_right hst₂ hb)))
  | seq e₁ e₂ ih₁ ih₂ =>
    have hacc_red : GKATAccept e₁ α.toAtom →
        GKATBisimBase (.seq (.test a) (.seq e₁ e₂)) (.seq (.test a) e₂) := fun hacc₁ ↦
      .trans (.symm (.seq_assoc _ _ _)) <|
      .trans (.seq_congr (ih₁.1 hacc₁) (.refl e₂)) <|
      .trans (.seq_assoc _ _ _) (.seq_congr (.refl _) (.one_seq e₂))
    refine ⟨fun hacc ↦ ?_, fun p e' hst ↦ ?_, fun hnacc hnostep ↦ ?_⟩
    · rw [gkatAccept_seq] at hacc
      exact .trans (hacc_red hacc.1) (ih₂.1 hacc.2)
    · cases hst with
      | seq_left hst₁ =>
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (ih₁.2.1 p _ hst₁) (.refl e₂)) ?_
        refine .trans (.seq_assoc _ _ _) ?_
        exact .seq_congr (.refl _) (.seq_assoc _ _ _)
      | seq_right hacc₁ hst₂ =>
        exact .trans (hacc_red hacc₁) (ih₂.2.1 p e' hst₂)
    · by_cases hacc₁ : GKATAccept e₁ α.toAtom
      · exact .trans (hacc_red hacc₁)
          (ih₂.2.2 (fun hacc₂ ↦ hnacc ((gkatAccept_seq e₁ e₂ _).mpr ⟨hacc₁, hacc₂⟩))
            (fun p e' hst₂ ↦ hnostep p e' (.seq_right hacc₁ hst₂)))
      · have hno₁ : ∀ p e₁', ¬ GKATStep e₁ α.toAtom p e₁' :=
          fun p e₁' hst₁ ↦ hnostep p (.seq e₁' e₂) (.seq_left hst₁)
        refine .trans (.symm (.seq_assoc _ _ _)) ?_
        refine .trans (.seq_congr (ih₁.2.2 hacc₁ hno₁) (.refl e₂)) ?_
        refine .trans (.seq_assoc _ _ _) ?_
        exact .seq_congr (.refl _) (.zero_seq e₂)
  | loop b e₁ ih₁ =>
    by_cases hb : b.evalAtom α.toAtom
    · have hunroll : GKATBisimBase (.seq (.test a) (.loop b e₁))
          (.seq (.test a) (.seq (.seq (.test (skipTest e₁).not) e₁) (.loop b e₁))) := by
        refine .trans (.seq_congr (.refl _) (gkatBase_loop_peel_skipTest b e₁)) ?_
        refine .trans (.seq_congr (.refl _) (.loop_unroll b _)) ?_
        refine .trans
          (gkatBase_test_ite_left (fun β h ↦ ((atomBExp_evalAtom α β).mp h) ▸ hb) _ _) ?_
        exact .seq_congr (.refl _) (.seq_congr (.refl _) (.symm (gkatBase_loop_peel_skipTest b e₁)))
      refine ⟨fun hacc ↦ ?_, fun p e' hst ↦ ?_, fun _ hnostep ↦ ?_⟩
      · rw [gkatAccept_loop] at hacc
        exact (hacc hb).elim
      · cases hst with
        | loop hst₁ _ =>
          have hnacc₁ : ¬ GKATAccept e₁ α.toAtom := fun hacc₁ ↦ gkatAccept_not_step hacc₁ hst₁
          have hskip : BExpEquiv (a.and (skipTest e₁).not) a := bExpEquiv_iff.mpr fun β ↦ by
            rw [BExp.evalAtom_and, atomBExp_evalAtom, BExp.evalAtom_not]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ fun hs ↦ hnacc₁ ((gkatAccept_iff e₁ _).mpr hs)⟩⟩
          refine .trans hunroll ?_
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.seq_assoc _ _ _)) (.refl _)) ?_
          refine .trans (.seq_congr (.seq_congr
            (.trans (.symm (.test_and _ _)) (.test_congr hskip)) (.refl e₁)) (.refl _)) ?_
          refine .trans (.seq_congr (ih₁.2.1 p _ hst₁) (.refl _)) ?_
          refine .trans (.seq_assoc _ _ _) ?_
          exact .seq_congr (.refl _) (.seq_assoc _ _ _)
      · by_cases hacc₁ : GKATAccept e₁ α.toAtom
        · have hskip : BExpEquiv (a.and (skipTest e₁).not) (a.and .zero) :=
            bExpEquiv_iff.mpr fun β ↦ by
              rw [BExp.evalAtom_and, BExp.evalAtom_and, atomBExp_evalAtom, BExp.evalAtom_not,
                BExp.evalAtom_zero]
              exact ⟨fun h ↦ (h.2 (h.1 ▸ ((gkatAccept_iff e₁ _).mp hacc₁))).elim,
                fun h ↦ h.2.elim⟩
          refine .trans hunroll ?_
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.seq_assoc _ _ _)) (.refl _)) ?_
          refine .trans (.seq_congr (.seq_congr
            (.trans (.symm (.test_and _ _)) (.trans (.test_congr hskip) (.test_and a .zero)))
            (.refl e₁)) (.refl _)) ?_
          refine .trans (.seq_congr (.seq_assoc _ _ _) (.refl _)) ?_
          refine .trans (.seq_assoc _ _ _) ?_
          refine .trans (.seq_congr (.refl _) (.seq_assoc _ _ _)) ?_
          exact .seq_congr (.refl _) (.zero_seq _)
        · have hskip : BExpEquiv (a.and (skipTest e₁).not) a := bExpEquiv_iff.mpr fun β ↦ by
            rw [BExp.evalAtom_and, atomBExp_evalAtom, BExp.evalAtom_not]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ fun hs ↦ hacc₁ ((gkatAccept_iff e₁ _).mpr hs)⟩⟩
          have hno₁ : ∀ p e₁', ¬ GKATStep e₁ α.toAtom p e₁' :=
            fun p e₁' hst₁ ↦ hnostep p (.seq e₁' (.loop b e₁)) (.loop hst₁ hb)
          refine .trans hunroll ?_
          refine .trans (.symm (.seq_assoc _ _ _)) ?_
          refine .trans (.seq_congr (.symm (.seq_assoc _ _ _)) (.refl _)) ?_
          refine .trans (.seq_congr (.seq_congr
            (.trans (.symm (.test_and _ _)) (.test_congr hskip)) (.refl e₁)) (.refl _)) ?_
          refine .trans (.seq_congr (ih₁.2.2 hacc₁ hno₁) (.refl _)) ?_
          refine .trans (.seq_assoc _ _ _) ?_
          exact .seq_congr (.refl _) (.zero_seq _)
    · have hunroll : GKATBisimBase (.seq (.test a) (.loop b e₁)) (.seq (.test a) (.test .one)) :=
        .trans (.seq_congr (.refl _) (.loop_unroll b e₁))
          (gkatBase_test_ite_right (fun β h ↦ ((atomBExp_evalAtom α β).mp h) ▸ hb) _ (.test .one))
      refine ⟨fun _ ↦ hunroll, fun _ _ hst ↦ ?_, fun hnacc _ ↦ ?_⟩
      · cases hst with
        | loop _ hb' => exact (hb hb').elim
      · exact (hnacc ((gkatAccept_loop b e₁ _).mpr hb)).elim

/-- Canonical list of all finite atoms over a finite test type `T`. -/
private noncomputable def allFinAtoms (T : Type u) [Fintype T] [DecidableEq T] : List (FinAtom T) :=
  (Finset.univ : Finset (FinAtom T)).toList

private noncomputable def guardedSystem {T : Type u} {A : Type v} [Fintype T] [DecidableEq T]
    {n : ℕ} (branch : Fin n → FinAtom T → GuardedRHS T A n) : Fin n → GuardedRHS T A n :=
  fun i ↦ guardedRHSCaseList (branch i) (allFinAtoms T)

private theorem guardedSystem_isProductive {T : Type u} {A : Type v} [Fintype T] [DecidableEq T]
    {n : ℕ} (branch : Fin n → FinAtom T → GuardedRHS T A n)
    (h : ∀ i α, (branch i α).IsProductive) :
    ∀ i, (guardedSystem branch i).IsProductive :=
  fun i ↦ guardedRHSCaseList_isProductive (branch i) (allFinAtoms T) fun α _ ↦ h i α

private theorem allFinAtoms_nodup (T : Type u) [Fintype T] [DecidableEq T] :
    (allFinAtoms T).Nodup :=
  Finset.nodup_toList _

private theorem mem_allFinAtoms {T : Type u} [Fintype T] [DecidableEq T] (α : FinAtom T) :
    α ∈ allFinAtoms T :=
  Finset.mem_toList.mpr (Finset.mem_univ α)

private theorem disjAtoms_allFinAtoms (T : Type u) [Fintype T] [DecidableEq T] :
    BExpEquiv (disjAtoms (allFinAtoms T)) .one := by
  rw [bExpEquiv_iff]
  intro β
  rw [disjAtoms_evalAtom, BExp.evalAtom_one]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨FinAtom.ofAtom β, mem_allFinAtoms _, by simp⟩⟩

/-- **Global Fundamental Expansion in `GKATBisimBase`**: if `f : FinAtom T → GExp T A` agrees
with `e` at every finite atom, then `e ≡ guardedCaseList f (allFinAtoms T)` in `GKATBisimBase`. -/
private theorem gkatBase_eq_guardedCaseList {T : Type u} {A : Type v} [Fintype T] [DecidableEq T]
    (e : GExp T A) (f : FinAtom T → GExp T A)
    (hf : ∀ α : FinAtom T,
      GKATBisimBase (.seq (.test (atomBExp α)) e) (.seq (.test (atomBExp α)) (f α))) :
    GKATBisimBase e (guardedCaseList f (allFinAtoms T)) :=
  .trans (.symm (.one_seq e)) <|
  .trans (.seq_congr (.symm (.test_congr (disjAtoms_allFinAtoms T))) (.refl e))
    (gkatBase_disjAtoms_seq e f (allFinAtoms T) (allFinAtoms_nodup T) (fun α _ ↦ hf α))

/-! ## Finite-support test restriction for GKAT expressions -/

private noncomputable def bExpSupport {T : Type u} : BExp T → Finset T
  | .zero => ∅
  | .one => ∅
  | .prim t => {t}
  | .or b c => by classical exact bExpSupport b ∪ bExpSupport c
  | .and b c => by classical exact bExpSupport b ∪ bExpSupport c
  | .not b => bExpSupport b

private noncomputable def bExpRestrict {T : Type u} (ts : Finset T) :
    ∀ b : BExp T, bExpSupport b ⊆ ts → BExp {t // t ∈ ts}
  | .zero, _ => .zero
  | .one, _ => .one
  | .prim t, h => .prim ⟨t, h (by simp [bExpSupport])⟩
  | .or b c, h =>
    have hb : bExpSupport b ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_left _ ht)
    have hc : bExpSupport c ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_right _ ht)
    .or (bExpRestrict ts b hb) (bExpRestrict ts c hc)
  | .and b c, h =>
    have hb : bExpSupport b ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_left _ ht)
    have hc : bExpSupport c ⊆ ts := fun t ht ↦ h (by classical exact Finset.mem_union_right _ ht)
    .and (bExpRestrict ts b hb) (bExpRestrict ts c hc)
  | .not b, h => .not (bExpRestrict ts b h)

private theorem bExp_map_restrict {T : Type u} (ts : Finset T) :
    ∀ (b : BExp T) (h : bExpSupport b ⊆ ts), (bExpRestrict ts b h).map Subtype.val = b
  | .zero, _ => BExp.map_zero _
  | .one, _ => BExp.map_one _
  | .prim t, h => by simp [bExpRestrict]
  | .or b c, h => by
    simp only [bExpRestrict, BExp.map_or]
    rw [bExp_map_restrict ts b _, bExp_map_restrict ts c _]
  | .and b c, h => by
    simp only [bExpRestrict, BExp.map_and]
    rw [bExp_map_restrict ts b _, bExp_map_restrict ts c _]
  | .not b, h => by
    have h' : bExpSupport b ⊆ ts := h
    change ((bExpRestrict ts b h').not).map Subtype.val = b.not
    rw [BExp.map_not, bExp_map_restrict ts b h']

private noncomputable def gExpTestSupport {T : Type u} {A : Type v} : GExp T A → Finset T
  | .test b => bExpSupport b
  | .act _ => ∅
  | .ite b e f => by classical exact bExpSupport b ∪ gExpTestSupport e ∪ gExpTestSupport f
  | .seq e f => by classical exact gExpTestSupport e ∪ gExpTestSupport f
  | .loop b e => by classical exact bExpSupport b ∪ gExpTestSupport e

private noncomputable def gExpRestrict {T : Type u} {A : Type v} (ts : Finset T) :
    ∀ e : GExp T A, gExpTestSupport e ⊆ ts → GExp {t // t ∈ ts} A
  | .test b, h => .test (bExpRestrict ts b h)
  | .act p, _ => .act p
  | .ite b e f, h =>
    have hb : bExpSupport b ⊆ ts := fun t ht ↦
      h (by classical exact Finset.mem_union_left _ (Finset.mem_union_left _ ht))
    have he : gExpTestSupport e ⊆ ts := fun t ht ↦
      h (by classical exact Finset.mem_union_left _ (Finset.mem_union_right _ ht))
    have hf : gExpTestSupport f ⊆ ts := fun t ht ↦
      h (by classical exact Finset.mem_union_right _ ht)
    .ite (bExpRestrict ts b hb) (gExpRestrict ts e he) (gExpRestrict ts f hf)
  | .seq e f, h =>
    have he : gExpTestSupport e ⊆ ts := fun t ht ↦
      h (by classical exact Finset.mem_union_left _ ht)
    have hf : gExpTestSupport f ⊆ ts := fun t ht ↦
      h (by classical exact Finset.mem_union_right _ ht)
    .seq (gExpRestrict ts e he) (gExpRestrict ts f hf)
  | .loop b e, h =>
    have hb : bExpSupport b ⊆ ts := fun t ht ↦
      h (by classical exact Finset.mem_union_left _ ht)
    have he : gExpTestSupport e ⊆ ts := fun t ht ↦
      h (by classical exact Finset.mem_union_right _ ht)
    .loop (bExpRestrict ts b hb) (gExpRestrict ts e he)

private theorem gExp_map_restrict {T : Type u} {A : Type v} (ts : Finset T) :
    ∀ (e : GExp T A) (h : gExpTestSupport e ⊆ ts), (gExpRestrict ts e h).map Subtype.val id = e
  | .test b, h => by
    have h' : bExpSupport b ⊆ ts := h
    change (GExp.test (bExpRestrict ts b h')).map Subtype.val id = .test b
    rw [GExp.map_test, bExp_map_restrict ts b h']
  | .act p, _ => by simp [gExpRestrict]
  | .ite b e f, h => by
    simp only [gExpRestrict, GExp.map_ite]
    rw [bExp_map_restrict ts b _, gExp_map_restrict ts e _, gExp_map_restrict ts f _]
  | .seq e f, h => by
    simp only [gExpRestrict, GExp.map_seq]
    rw [gExp_map_restrict ts e _, gExp_map_restrict ts f _]
  | .loop b e, h => by
    simp only [gExpRestrict, GExp.map_loop]
    rw [bExp_map_restrict ts b _, gExp_map_restrict ts e _]

private theorem evalAtom_map_image {T' T : Type u} {ιT : T' → T} (hT : Function.Injective ιT)
    (b : BExp T') (α : Atom T') :
    (b.map ιT).evalAtom (ιT '' α) ↔ b.evalAtom α := by
  induction b with
  | zero => simp
  | one => simp
  | prim t =>
    simp only [BExp.map_prim, BExp.evalAtom_prim, Set.mem_image]
    exact ⟨fun ⟨t', ht', heq⟩ ↦ hT heq ▸ ht', fun ht ↦ ⟨t, ht, rfl⟩⟩
  | or b c ihb ihc => simp [ihb, ihc]
  | and b c ihb ihc => simp [ihb, ihc]
  | not b ih => simp [ih]

private theorem gkatAccept_map_image {T' T : Type u} {A : Type v} {ιT : T' → T}
    (hT : Function.Injective ιT) (e : GExp T' A) (α : Atom T') :
    GKATAccept (e.map ιT id) (ιT '' α) ↔ GKATAccept e α := by
  rw [gkatAccept_iff, gkatAccept_iff, skipTest_map, evalAtom_map_image hT]

private theorem gkatStep_map_image {T' T : Type u} {A : Type v} {ιT : T' → T}
    (hT : Function.Injective ιT) (e : GExp T' A) (α : Atom T') (p : A) (v : GExp T A) :
    GKATStep (e.map ιT id) (ιT '' α) p v ↔
      ∃ e' : GExp T' A, GKATStep e α p e' ∧ v = e'.map ιT id := by
  induction e generalizing v with
  | test b =>
    rw [GExp.map_test]
    exact ⟨fun h ↦ (by cases h), fun ⟨_, h, _⟩ ↦ (by cases h)⟩
  | act q =>
    rw [GExp.map_act]
    constructor
    · intro h
      cases h
      exact ⟨.test .one, .act _ α, by simp⟩
    · rintro ⟨e', h, rfl⟩
      cases h
      simpa using GKATStep.act _ (ιT '' α)
  | ite b e₁ e₂ ih₁ ih₂ =>
    rw [GExp.map_ite]
    constructor
    · intro h
      cases h with
      | ite_left h₁ hb =>
        rcases (ih₁ v).mp h₁ with ⟨e', he', rfl⟩
        exact ⟨e', .ite_left he' ((evalAtom_map_image hT b α).mp hb), rfl⟩
      | ite_right h₂ hnb =>
        rcases (ih₂ v).mp h₂ with ⟨e', he', rfl⟩
        exact ⟨e', .ite_right he' (fun hb ↦ hnb ((evalAtom_map_image hT b α).mpr hb)), rfl⟩
    · rintro ⟨e', h, rfl⟩
      cases h with
      | ite_left h₁ hb =>
        exact .ite_left ((ih₁ _).mpr ⟨e', h₁, rfl⟩) ((evalAtom_map_image hT b α).mpr hb)
      | ite_right h₂ hnb =>
        exact .ite_right ((ih₂ _).mpr ⟨e', h₂, rfl⟩)
          (fun hb ↦ hnb ((evalAtom_map_image hT b α).mp hb))
  | seq e₁ e₂ ih₁ ih₂ =>
    rw [GExp.map_seq]
    constructor
    · intro h
      cases h with
      | seq_left h₁ =>
        rcases (ih₁ _).mp h₁ with ⟨e₁', he₁', heq⟩
        exact ⟨.seq e₁' e₂, .seq_left he₁', by rw [GExp.map_seq, heq]⟩
      | seq_right hacc h₂ =>
        rcases (ih₂ v).mp h₂ with ⟨e₂', he₂', rfl⟩
        exact ⟨e₂', .seq_right ((gkatAccept_map_image hT e₁ α).mp hacc) he₂', rfl⟩
    · rintro ⟨e', h, rfl⟩
      cases h with
      | seq_left h₁ =>
        rw [GExp.map_seq]
        exact .seq_left ((ih₁ _).mpr ⟨_, h₁, rfl⟩)
      | seq_right hacc h₂ =>
        exact .seq_right ((gkatAccept_map_image hT e₁ α).mpr hacc) ((ih₂ _).mpr ⟨e', h₂, rfl⟩)
  | loop b e₁ ih₁ =>
    rw [GExp.map_loop]
    constructor
    · intro h
      cases h with
      | loop h₁ hb =>
        rcases (ih₁ _).mp h₁ with ⟨e₁', he₁', heq⟩
        exact ⟨.seq e₁' (.loop b e₁), .loop he₁' ((evalAtom_map_image hT b α).mp hb),
          by rw [GExp.map_seq, GExp.map_loop, heq]⟩
    · rintro ⟨e', h, rfl⟩
      cases h with
      | loop h₁ hb =>
        rw [GExp.map_seq, GExp.map_loop]
        exact .loop ((ih₁ _).mpr ⟨_, h₁, rfl⟩) ((evalAtom_map_image hT b α).mpr hb)

private theorem gkatBisimilar_of_map {T' T : Type u} {A : Type v} {ιT : T' → T}
    (hT : Function.Injective ιT) {e f : GExp T' A}
    (h : GKATBisimilar (e.map ιT id) (f.map ιT id)) : GKATBisimilar e f := by
  rw [gkatBisimilar_iff_exists_isGKATBisim]
  refine ⟨fun u v ↦ GKATBisimilar (u.map ιT id) (v.map ιT id), h,
    isGKATBisim_iff.mpr fun u v huv ↦ ?_⟩
  rcases (gkatBisimilar_iff_exists_isGKATBisim _ _).mp huv with ⟨S, hS, hSb⟩
  have hspec := (isGKATBisim_iff.mp hSb) (u.map ιT id) (v.map ιT id) hS
  refine ⟨fun α ↦ ?_, fun α p u' hu' ↦ ?_, fun α p v' hv' ↦ ?_⟩
  · rw [← gkatAccept_map_image hT u α, ← gkatAccept_map_image hT v α]
    exact hspec.1 (ιT '' α)
  · have hu'_map : GKATStep (u.map ιT id) (ιT '' α) p (u'.map ιT id) :=
      (gkatStep_map_image hT u α p _).mpr ⟨u', hu', rfl⟩
    rcases hspec.2.1 (ιT '' α) p (u'.map ιT id) hu'_map with ⟨w', hw', hS'⟩
    rcases (gkatStep_map_image hT v α p w').mp hw' with ⟨v', hv', rfl⟩
    exact ⟨v', hv', (gkatBisimilar_iff_exists_isGKATBisim _ _).mpr ⟨S, hS', hSb⟩⟩
  · have hv'_map : GKATStep (v.map ιT id) (ιT '' α) p (v'.map ιT id) :=
      (gkatStep_map_image hT v α p _).mpr ⟨v', hv', rfl⟩
    rcases hspec.2.2 (ιT '' α) p (v'.map ιT id) hv'_map with ⟨w', hw', hS'⟩
    rcases (gkatStep_map_image hT u α p w').mp hw' with ⟨u', hu', rfl⟩
    exact ⟨u', hu', (gkatBisimilar_iff_exists_isGKATBisim _ _).mpr ⟨S, hS', hSb⟩⟩

private def mapGuardedStringTest {T' T : Type u} {A : Type v}
    (ιT : T' → T) (w : GuardedString T' A) : GuardedString T A where
  head := ιT '' w.head
  tail := w.tail.map fun p ↦ (p.1, ιT '' p.2)

private theorem mapGuardedStringTest_single {T' T : Type u} {A : Type v}
    (ιT : T' → T) (α : Atom T') :
    mapGuardedStringTest (A := A) ιT (GuardedString.single α) =
      GuardedString.single (ιT '' α) := by
  ext <;> simp [mapGuardedStringTest]

private theorem mapGuardedStringTest_cons {T' T : Type u} {A : Type v}
    (ιT : T' → T) (α : Atom T') (p : A) (w : GuardedString T' A) :
    mapGuardedStringTest ιT (GuardedString.cons α p w) =
      GuardedString.cons (ιT '' α) p (mapGuardedStringTest ιT w) := by
  ext <;> simp [mapGuardedStringTest]

private theorem mem_gkatGuardLang_map_iff {T' T : Type u} {A : Type v} {ιT : T' → T}
    (hT : Function.Injective ιT) (e : GExp T' A) (w : GuardedString T' A) :
    mapGuardedStringTest ιT w ∈ gkatGuardLang (e.map ιT id) ↔ w ∈ gkatGuardLang e := by
  induction w using GuardedString.ind generalizing e with
  | hsingle α =>
    rw [mapGuardedStringTest_single, mem_gkatGuardLang_single, mem_gkatGuardLang_single,
      gkatAccept_map_image hT]
  | hcons α p w ih =>
    rw [mapGuardedStringTest_cons, mem_gkatGuardLang_cons, mem_gkatGuardLang_cons]
    constructor
    · rintro ⟨v', hv', hw⟩
      rcases (gkatStep_map_image hT e α p v').mp hv' with ⟨e', he', rfl⟩
      exact ⟨e', he', (ih e').mp hw⟩
    · rintro ⟨e', he', hw⟩
      exact ⟨e'.map ιT id, (gkatStep_map_image hT e α p _).mpr ⟨e', he', rfl⟩, (ih e').mpr hw⟩

/-! ## Completeness of `GKATBisimEquivUA` (`main.tex:575-577`) -/

private theorem gkatBisimEquivUA_complete_finite {T : Type u} {A : Type v}
    [Finite T] {e f : GExp T A} (hbis : GKATBisimilar e f) :
    GKATBisimEquivUA e f := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let P := { p : { u // u ∈ gkatReach e } × { v // v ∈ gkatReach f } //
    GKATBisimilar p.1.1 p.2.1 }
  let n : ℕ := Fintype.card P
  let eqv : P ≃ Fin n := Fintype.equivFin P
  let x : Fin n → GExp T A := fun i ↦ (eqv.symm i).1.1.1
  let y : Fin n → GExp T A := fun i ↦ (eqv.symm i).1.2.1
  have hbis_step : ∀ {u v : GExp T A}, GKATBisimilar u v →
      (∀ α, GKATAccept u α ↔ GKATAccept v α) ∧
      (∀ α p u', GKATStep u α p u' → ∃ v', GKATStep v α p v' ∧ GKATBisimilar u' v') ∧
      (∀ α p v', GKATStep v α p v' → ∃ u', GKATStep u α p u' ∧ GKATBisimilar u' v') := by
    intro u v h
    rcases (gkatBisimilar_iff_exists_isGKATBisim u v).mp h with ⟨S, hS, hSb⟩
    have hsp := (isGKATBisim_iff.mp hSb) u v hS
    refine ⟨hsp.1, fun α p u' hu' ↦ ?_, fun α p v' hv' ↦ ?_⟩
    · rcases hsp.2.1 α p u' hu' with ⟨v', hv', hS'⟩
      exact ⟨v', hv', (gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S, hS', hSb⟩⟩
    · rcases hsp.2.2 α p v' hv' with ⟨u', hu', hS'⟩
      exact ⟨u', hu', (gkatBisimilar_iff_exists_isGKATBisim u' v').mpr ⟨S, hS', hSb⟩⟩
  let branch : Fin n → FinAtom T → GuardedRHS T A n := fun i α ↦
    if GKATAccept (x i) α.toAtom then
      .const (.test .one)
    else if hst : ∃ p u', GKATStep (x i) α.toAtom p u' then
      let p := hst.choose
      let u' := hst.choose_spec.choose
      have hu'_st : GKATStep (x i) α.toAtom p u' := hst.choose_spec.choose_spec
      have hv_ex : ∃ v', GKATStep (y i) α.toAtom p v' ∧ GKATBisimilar u' v' :=
        (hbis_step (eqv.symm i).2).2.1 α.toAtom p u' hu'_st
      let v' := hv_ex.choose
      have hv'_spec := hv_ex.choose_spec
      have hu'_mem : u' ∈ gkatReach e := gkatReach_step_closed (eqv.symm i).1.1.2 hu'_st
      have hv'_mem : v' ∈ gkatReach f := gkatReach_step_closed (eqv.symm i).1.2.2 hv'_spec.1
      .seqVar (.act p) (eqv ⟨(⟨u', hu'_mem⟩, ⟨v', hv'_mem⟩), hv'_spec.2⟩)
    else
      .const (.test .zero)
  have hprod : ∀ i, (guardedSystem branch i).IsProductive :=
    guardedSystem_isProductive branch fun i α ↦ by
      dsimp only [branch]; split_ifs <;> first | exact isProductive_seqVar_act _ _ | simp
  have hx : ∀ i, GKATBisimEquivUA (x i) ((guardedSystem branch i).subst x) := by
    intro i
    apply GKATBisimEquivUA.of_base
    dsimp only [guardedSystem]
    rw [guardedRHSCaseList_subst]
    apply gkatBase_eq_guardedCaseList
    intro α
    dsimp only [branch]
    split_ifs with hacc hst
    · rw [GuardedRHS.subst_const]
      exact (gkatBase_atom_branch (x i) α).1 hacc
    · simp only [GuardedRHS.subst_seqVar, Equiv.symm_apply_apply, x]
      exact (gkatBase_atom_branch (x i) α).2.1 hst.choose hst.choose_spec.choose
        hst.choose_spec.choose_spec
    · push Not at hst
      rw [GuardedRHS.subst_const]
      exact (gkatBase_atom_branch (x i) α).2.2 hacc hst
  have hy : ∀ i, GKATBisimEquivUA (y i) ((guardedSystem branch i).subst y) := by
    intro i
    apply GKATBisimEquivUA.of_base
    dsimp only [guardedSystem]
    rw [guardedRHSCaseList_subst]
    apply gkatBase_eq_guardedCaseList
    intro α
    have hsp := hbis_step (eqv.symm i).2
    dsimp only [branch]
    split_ifs with hacc hst
    · rw [GuardedRHS.subst_const]
      exact (gkatBase_atom_branch (y i) α).1 ((hsp.1 α.toAtom).mp hacc)
    · simp only [GuardedRHS.subst_seqVar, Equiv.symm_apply_apply, y]
      have hv_ex := hsp.2.1 α.toAtom hst.choose hst.choose_spec.choose hst.choose_spec.choose_spec
      exact (gkatBase_atom_branch (y i) α).2.1 hst.choose hv_ex.choose hv_ex.choose_spec.1
    · push Not at hst
      rw [GuardedRHS.subst_const]
      have hnyacc : ¬ GKATAccept (y i) α.toAtom := fun h ↦ hacc ((hsp.1 α.toAtom).mpr h)
      have hnyst : ∀ p v', ¬ GKATStep (y i) α.toAtom p v' := fun p v' hv' ↦ by
        rcases hsp.2.2 α.toAtom p v' hv' with ⟨u', hu', _⟩
        exact hst p u' hu'
      exact (gkatBase_atom_branch (y i) α).2.2 hnyacc hnyst
  let i₀ : Fin n := eqv ⟨(⟨e, self_mem_gkatReach e⟩, ⟨f, self_mem_gkatReach f⟩), hbis⟩
  have hua := GKATBisimEquivUA.ua (guardedSystem branch) x y hprod hx hy i₀
  simpa [x, y, i₀] using hua

/-- **Schmid et al. Completeness Theorem for GKAT Bisimilarity (`main.tex:575-577`)**:
for arbitrary primitive test and action types `T` and `A`, if two GKAT expressions are bisimilar
under Figure 6, then they are provably equivalent in `GKATBisimEquivUA` (Figure 4 without
`e · 0 ≡ 0`, plus `UA`). -/
theorem gkatBisimEquivUA_complete {T : Type u} {A : Type v} {e f : GExp T A}
    (hbis : GKATBisimilar e f) : GKATBisimEquivUA e f := by
  classical
  let ts : Finset T := gExpTestSupport e ∪ gExpTestSupport f
  let e' : GExp {t // t ∈ ts} A := gExpRestrict ts e Finset.subset_union_left
  let f' : GExp {t // t ∈ ts} A := gExpRestrict ts f Finset.subset_union_right
  have he : e'.map Subtype.val id = e := gExp_map_restrict ts e _
  have hf : f'.map Subtype.val id = f := gExp_map_restrict ts f _
  have hbis' : GKATBisimilar e' f' := gkatBisimilar_of_map Subtype.val_injective (by rwa [he, hf])
  have heq' : GKATBisimEquivUA e' f' := gkatBisimEquivUA_complete_finite hbis'
  have hmap := GKATBisimEquivUA.map Subtype.val id heq'
  rwa [he, hf] at hmap

/-- **Soundness and Completeness of `GKATBisimEquivUA` (`main.tex:575-577`)**: GKAT bisimilarity
coincides with provable equivalence in `GKATBisimEquivUA`. -/
theorem gkatBisimilar_iff_gkatBisimEquivUA {T : Type u} {A : Type v} (e f : GExp T A) :
    GKATBisimilar e f ↔ GKATBisimEquivUA e f :=
  ⟨gkatBisimEquivUA_complete, gkatBisimEquivUA_sound⟩

/-! ## Completeness of `GKATEquivUA` (`main.tex:464-465, 577`) -/

private theorem gkatEquivUA_guardedCaseList_congr {T : Type u} {A : Type v} [Fintype T]
    {f g : FinAtom T → GExp T A} (l : List (FinAtom T))
    (h : ∀ α ∈ l, GKATEquivUA (f α) (g α)) :
    GKATEquivUA (guardedCaseList f l) (guardedCaseList g l) := by
  induction l with
  | nil => exact .of_base (.of_bisim (.refl _))
  | cons α l ih =>
    exact .ite_congr (bExpEquiv_refl _) (h α List.mem_cons_self)
      (ih fun β hβ ↦ h β (List.mem_cons_of_mem α hβ))

/-- Dead-state elimination in `GKATEquivUA`: over a finite test type `T`, every expression `u`
with empty guarded language is provably equivalent to `0` in `GKATEquivUA`. -/
private theorem dead_gkatEquivUA_zero_finite {T : Type u} {A : Type v}
    [Finite T] {e : GExp T A} (hdead : gkatGuardLang e = ∅) :
    GKATEquivUA e (.test .zero) := by
  classical
  have : Fintype T := Fintype.ofFinite T
  let Dead := { u : { u // u ∈ gkatReach e } // gkatGuardLang u.1 = ∅ }
  let n : ℕ := Fintype.card Dead
  let eqv : Dead ≃ Fin n := Fintype.equivFin Dead
  let x : Fin n → GExp T A := fun i ↦ (eqv.symm i).1.1
  let y : Fin n → GExp T A := fun _ ↦ .test .zero
  have hdead_noacc : ∀ (u : GExp T A), gkatGuardLang u = ∅ → ∀ α, ¬ GKATAccept u α := by
    intro u hu α hacc
    have hmem : GuardedString.single (A := A) α ∈ gkatGuardLang u :=
      (mem_gkatGuardLang_single u α).mpr hacc
    rw [hu] at hmem
    exact hmem
  have hdead_step : ∀ {u u' : GExp T A} {α p},
      gkatGuardLang u = ∅ → GKATStep u α p u' → gkatGuardLang u' = ∅ := by
    intro u u' α p hu hst
    ext w
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hw
    have hmem : GuardedString.cons α p w ∈ gkatGuardLang u :=
      (mem_gkatGuardLang_cons u α p w).mpr ⟨u', hst, hw⟩
    rw [hu] at hmem
    exact hmem
  let branch : Fin n → FinAtom T → GuardedRHS T A n := fun i α ↦
    if hst : ∃ p u', GKATStep (x i) α.toAtom p u' then
      let p := hst.choose
      let u' := hst.choose_spec.choose
      have hu'_st : GKATStep (x i) α.toAtom p u' := hst.choose_spec.choose_spec
      have hu'_mem : u' ∈ gkatReach e := gkatReach_step_closed (eqv.symm i).1.2 hu'_st
      have hu'_dead : gkatGuardLang u' = ∅ := hdead_step (eqv.symm i).2 hu'_st
      .seqVar (.act p) (eqv ⟨⟨u', hu'_mem⟩, hu'_dead⟩)
    else
      .const (.test .zero)
  have hprod : ∀ i, (guardedSystem branch i).IsProductive :=
    guardedSystem_isProductive branch fun i α ↦ by
      dsimp only [branch]; split_ifs <;> first | exact isProductive_seqVar_act _ _ | simp
  have hx : ∀ i, GKATEquivUA (x i) ((guardedSystem branch i).subst x) := by
    intro i
    apply GKATEquivUA.of_base
    apply GKATEquivBase.of_bisim
    dsimp only [guardedSystem]
    rw [guardedRHSCaseList_subst]
    apply gkatBase_eq_guardedCaseList
    intro α
    dsimp only [branch]
    split_ifs with hst
    · simp only [GuardedRHS.subst_seqVar, Equiv.symm_apply_apply, x]
      exact (gkatBase_atom_branch (x i) α).2.1 hst.choose hst.choose_spec.choose
        hst.choose_spec.choose_spec
    · push Not at hst
      rw [GuardedRHS.subst_const]
      exact (gkatBase_atom_branch (x i) α).2.2 (hdead_noacc (x i) (eqv.symm i).2 α.toAtom) hst
  have hy : ∀ i, GKATEquivUA (y i) ((guardedSystem branch i).subst y) := by
    intro i
    dsimp only [guardedSystem]
    rw [guardedRHSCaseList_subst]
    have hbase : GKATBisimBase (.test .zero : GExp T A)
        (guardedCaseList (fun _ ↦ .test .zero) (allFinAtoms T)) :=
      gkatBase_eq_guardedCaseList (.test .zero) (fun _ ↦ .test .zero)
        (fun _ ↦ .refl _)
    refine .trans (.of_base (.of_bisim hbase)) ?_
    apply gkatEquivUA_guardedCaseList_congr
    intro α _
    dsimp only [branch, y]
    split_ifs with hst
    · simp only [GuardedRHS.subst_seqVar]
      exact .symm (.of_base (.seq_zero (.act hst.choose)))
    · rw [GuardedRHS.subst_const]
      exact .of_base (.of_bisim (.refl _))
  let i₀ : Fin n := eqv ⟨⟨e, self_mem_gkatReach e⟩, hdead⟩
  have hua := GKATEquivUA.ua (guardedSystem branch) x y hprod hx hy i₀
  simpa [x, y, i₀] using hua

private theorem gkatEquivUA_complete_finite {T : Type u} {A : Type v}
    [Finite T] {e f : GExp T A} (hlang : gkatGuardLang e = gkatGuardLang f) :
    GKATEquivUA e f := by
  classical
  have : Fintype T := Fintype.ofFinite T
  by_cases hne : gkatGuardLang e = ∅
  · exact .trans (dead_gkatEquivUA_zero_finite hne)
      (.symm (dead_gkatEquivUA_zero_finite (hlang ▸ hne)))
  · let LivePair := { p : { u // u ∈ gkatReach e } × { v // v ∈ gkatReach f } //
      gkatGuardLang p.1.1 ≠ ∅ ∧ gkatGuardLang p.1.1 = gkatGuardLang p.2.1 }
    let n : ℕ := Fintype.card LivePair
    let eqv : LivePair ≃ Fin n := Fintype.equivFin LivePair
    let x : Fin n → GExp T A := fun i ↦ (eqv.symm i).1.1.1
    let y : Fin n → GExp T A := fun i ↦ (eqv.symm i).1.2.1
    have hstep_lang : ∀ {u v u' v' : GExp T A} {α p},
        gkatGuardLang u = gkatGuardLang v →
        GKATStep u α p u' → GKATStep v α p v' →
        gkatGuardLang u' = gkatGuardLang v' := by
      intro u v u' v' α p huv hu' hv'
      ext w
      have h1 : w ∈ gkatGuardLang u' ↔ GuardedString.cons α p w ∈ gkatGuardLang u := by
        rw [mem_gkatGuardLang_cons]
        exact ⟨fun hw ↦ ⟨u', hu', hw⟩, fun ⟨u'', hu'', hw⟩ ↦ by
          have := (gkatStep_deterministic hu' hu'').2
          rwa [this]⟩
      have h2 : w ∈ gkatGuardLang v' ↔ GuardedString.cons α p w ∈ gkatGuardLang v := by
        rw [mem_gkatGuardLang_cons]
        exact ⟨fun hw ↦ ⟨v', hv', hw⟩, fun ⟨v'', hv'', hw⟩ ↦ by
          have := (gkatStep_deterministic hv' hv'').2
          rwa [this]⟩
      rw [h1, huv, ← h2]
    have hlive_match : ∀ {u v u' : GExp T A} {α p},
        gkatGuardLang u = gkatGuardLang v →
        GKATStep u α p u' → gkatGuardLang u' ≠ ∅ →
        ∃ v', GKATStep v α p v' ∧ gkatGuardLang u' = gkatGuardLang v' := by
      intro u v u' α p huv hu' hu'_ne
      rcases Set.nonempty_iff_ne_empty.mpr hu'_ne with ⟨w, hw⟩
      have hcons : GuardedString.cons α p w ∈ gkatGuardLang v := by
        rw [← huv, mem_gkatGuardLang_cons]
        exact ⟨u', hu', hw⟩
      rcases (mem_gkatGuardLang_cons v α p w).mp hcons with ⟨v', hv', _⟩
      exact ⟨v', hv', hstep_lang huv hu' hv'⟩
    let branch : Fin n → FinAtom T → GuardedRHS T A n := fun i α ↦
      if GKATAccept (x i) α.toAtom then
        .const (.test .one)
      else if hlive : ∃ p u', GKATStep (x i) α.toAtom p u' ∧ gkatGuardLang u' ≠ ∅ then
        let p := hlive.choose
        let u' := hlive.choose_spec.choose
        have hu'_spec := hlive.choose_spec.choose_spec
        have hv_ex := hlive_match (eqv.symm i).2.2 hu'_spec.1 hu'_spec.2
        let v' := hv_ex.choose
        have hv'_spec := hv_ex.choose_spec
        have hu'_mem : u' ∈ gkatReach e := gkatReach_step_closed (eqv.symm i).1.1.2 hu'_spec.1
        have hv'_mem : v' ∈ gkatReach f := gkatReach_step_closed (eqv.symm i).1.2.2 hv'_spec.1
        .seqVar (.act p) (eqv ⟨(⟨u', hu'_mem⟩, ⟨v', hv'_mem⟩), ⟨hu'_spec.2, hv'_spec.2⟩⟩)
      else
        .const (.test .zero)
    have hprod : ∀ i, (guardedSystem branch i).IsProductive :=
      guardedSystem_isProductive branch fun i α ↦ by
        dsimp only [branch]; split_ifs <;> first | exact isProductive_seqVar_act _ _ | simp
    let operBranch : GExp T A → FinAtom T → GExp T A := fun u α ↦
      if GKATAccept u α.toAtom then .test .one
      else if hst : ∃ p u', GKATStep u α.toAtom p u' then
        .seq (.act hst.choose) hst.choose_spec.choose
      else .test .zero
    have hoper : ∀ u : GExp T A, GKATBisimBase u (guardedCaseList (operBranch u) (allFinAtoms T)) :=
      fun u ↦ gkatBase_eq_guardedCaseList u (operBranch u) fun α ↦ by
        dsimp only [operBranch]
        split_ifs with hacc hst
        · exact (gkatBase_atom_branch u α).1 hacc
        · exact (gkatBase_atom_branch u α).2.1 hst.choose hst.choose_spec.choose
            hst.choose_spec.choose_spec
        · push Not at hst
          exact (gkatBase_atom_branch u α).2.2 hacc hst
    have hx : ∀ i, GKATEquivUA (x i) ((guardedSystem branch i).subst x) := by
      intro i
      dsimp only [guardedSystem]
      rw [guardedRHSCaseList_subst]
      refine .trans (.of_base (.of_bisim (hoper (x i)))) ?_
      apply gkatEquivUA_guardedCaseList_congr
      intro α _
      dsimp only [operBranch, branch]
      split_ifs with hacc hst hlive hlive'
      · rw [GuardedRHS.subst_const]
        exact .of_base (.of_bisim (.refl _))
      · simp only [GuardedRHS.subst_seqVar, Equiv.symm_apply_apply, x]
        have hdet := gkatStep_deterministic hst.choose_spec.choose_spec
          hlive.choose_spec.choose_spec.1
        have heq : GExp.seq (.act hst.choose) hst.choose_spec.choose =
            GExp.seq (.act hlive.choose) hlive.choose_spec.choose :=
          congrArg₂ (fun a b ↦ GExp.seq (.act a) b) hdet.1 hdet.2
        rw [heq]
        exact .of_base (.of_bisim (.refl _))
      · push Not at hlive
        rw [GuardedRHS.subst_const]
        have hdead : gkatGuardLang hst.choose_spec.choose = ∅ :=
          hlive hst.choose hst.choose_spec.choose hst.choose_spec.choose_spec
        exact .trans (.seq_congr (.of_base (.of_bisim (.refl _)))
          (dead_gkatEquivUA_zero_finite hdead)) (.of_base (.seq_zero _))
      · exact (hst ⟨hlive'.choose, hlive'.choose_spec.choose,
          hlive'.choose_spec.choose_spec.1⟩).elim
      · rw [GuardedRHS.subst_const]
        exact .of_base (.of_bisim (.refl _))
    have hy : ∀ i, GKATEquivUA (y i) ((guardedSystem branch i).subst y) := by
      intro i
      dsimp only [guardedSystem]
      rw [guardedRHSCaseList_subst]
      refine .trans (.of_base (.of_bisim (hoper (y i)))) ?_
      apply gkatEquivUA_guardedCaseList_congr
      intro α _
      have huv : gkatGuardLang (x i) = gkatGuardLang (y i) := (eqv.symm i).2.2
      have hacc_iff : GKATAccept (x i) α.toAtom ↔ GKATAccept (y i) α.toAtom := by
        rw [← mem_gkatGuardLang_single, ← mem_gkatGuardLang_single, huv]
      dsimp only [operBranch, branch]
      split_ifs with hacc_y hacc_x hlive hst_y hacc_x' hlive' hacc_x'' hlive''
      · rw [GuardedRHS.subst_const]
        exact .of_base (.of_bisim (.refl _))
      · exact (hacc_x (hacc_iff.mpr hacc_y)).elim
      · exact (hacc_x (hacc_iff.mpr hacc_y)).elim
      · exact (hacc_y (hacc_iff.mp hacc_x')).elim
      · simp only [GuardedRHS.subst_seqVar, Equiv.symm_apply_apply, y]
        have hv_ex := hlive_match huv hlive'.choose_spec.choose_spec.1
          hlive'.choose_spec.choose_spec.2
        have hdet := gkatStep_deterministic hst_y.choose_spec.choose_spec hv_ex.choose_spec.1
        have heq : GExp.seq (.act hst_y.choose) hst_y.choose_spec.choose =
            GExp.seq (.act hlive'.choose) hv_ex.choose :=
          congrArg₂ (fun a b ↦ GExp.seq (.act a) b) hdet.1 hdet.2
        rw [heq]
        exact .of_base (.of_bisim (.refl _))
      · push Not at hlive'
        rw [GuardedRHS.subst_const]
        have hdead : gkatGuardLang hst_y.choose_spec.choose = ∅ := by
          by_contra hne'
          rcases hlive_match huv.symm hst_y.choose_spec.choose_spec hne' with ⟨u', hu', hlang'⟩
          exact (hlang' ▸ hne') (hlive' hst_y.choose u' hu')
        exact .trans (.seq_congr (.of_base (.of_bisim (.refl _)))
          (dead_gkatEquivUA_zero_finite hdead)) (.of_base (.seq_zero _))
      · exact (hacc_y (hacc_iff.mp hacc_x'')).elim
      · have hv_ex := hlive_match huv hlive''.choose_spec.choose_spec.1
          hlive''.choose_spec.choose_spec.2
        exact (hst_y ⟨hlive''.choose, hv_ex.choose, hv_ex.choose_spec.1⟩).elim
      · rw [GuardedRHS.subst_const]
        exact .of_base (.of_bisim (.refl _))
    let i₀ : Fin n := eqv ⟨(⟨e, self_mem_gkatReach e⟩, ⟨f, self_mem_gkatReach f⟩), ⟨hne, hlang⟩⟩
    have hua := GKATEquivUA.ua (guardedSystem branch) x y hprod hx hy i₀
    simpa [x, y, i₀] using hua

/-- **Smolka et al. Completeness Theorem for GKAT (`main.tex:465, 577`)**: for arbitrary
primitive test and action types `T` and `A`, if two GKAT expressions have equal guarded-string
languages, then they are provably equivalent in `GKATEquivUA` (Figure 4 plus `UA`). -/
theorem gkatEquivUA_complete {T : Type u} {A : Type v} {e f : GExp T A}
    (hlang : gkatGuardLang e = gkatGuardLang f) : GKATEquivUA e f := by
  classical
  let ts : Finset T := gExpTestSupport e ∪ gExpTestSupport f
  let e' : GExp {t // t ∈ ts} A := gExpRestrict ts e Finset.subset_union_left
  let f' : GExp {t // t ∈ ts} A := gExpRestrict ts f Finset.subset_union_right
  have he : e'.map Subtype.val id = e := gExp_map_restrict ts e _
  have hf : f'.map Subtype.val id = f := gExp_map_restrict ts f _
  have hlang' : gkatGuardLang e' = gkatGuardLang f' := by
    ext w
    rw [← mem_gkatGuardLang_map_iff Subtype.val_injective e' w,
      ← mem_gkatGuardLang_map_iff Subtype.val_injective f' w, he, hf, hlang]
  have heq' : GKATEquivUA e' f' := gkatEquivUA_complete_finite hlang'
  have hmap := GKATEquivUA.map Subtype.val id heq'
  rwa [he, hf] at hmap

/-- **Soundness and Completeness of `GKATEquivUA` (`main.tex:464-465, 577`)**: guarded-string
language equivalence of GKAT expressions coincides with provable equivalence in `GKATEquivUA`. -/
theorem gkatGuardLang_eq_iff_gkatEquivUA {T : Type u} {A : Type v} (e f : GExp T A) :
    gkatGuardLang e = gkatGuardLang f ↔ GKATEquivUA e f :=
  ⟨gkatEquivUA_complete, gkatEquivUA_sound⟩

/-- **Functional Relational Soundness and Completeness of `GKATEquivUA`
(`main.tex:380, 464-465`)**: two GKAT expressions denote the same relation under every functional
relational interpretation `I` (at any universe `w`) iff they are provably equivalent in
`GKATEquivUA`. -/
theorem forall_functional_relSem_eq_iff_gkatEquivUA {T : Type u} {A : Type v} (e f : GExp T A) :
    (∀ (S : Type w) (I : RelInterp T A S), I.IsFunctional → gkatRelSem I e = gkatRelSem I f) ↔
      GKATEquivUA e f := by
  rw [← gkatGuardLang_eq_iff_forall_functional_relSem_eq.{u, v, w},
    gkatGuardLang_eq_iff_gkatEquivUA]

/-- **Partial-Function Soundness and Completeness of `GKATEquivUA` (`main.tex:380, 464-465`)**:
two GKAT expressions denote the same partial function under every `PFun` interpretation `(σ, τ)`
(at any universe `w`) iff they are provably equivalent in `GKATEquivUA`. -/
theorem forall_pfunSem_eq_iff_gkatEquivUA {T : Type u} {A : Type v} (e f : GExp T A) :
    (∀ (S : Type w) (σ : A → S →. S) (τ : T → Set S), pfunSem σ τ e = pfunSem σ τ f) ↔
      GKATEquivUA e f := by
  rw [← gkatGuardLang_eq_iff_forall_pfunSem_eq.{u, v, w}, gkatGuardLang_eq_iff_gkatEquivUA]

end Papers.arxiv_2507_07480

end
