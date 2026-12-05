module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zalán Molnár, "Notes on ultrafilter
   extensions of almost bounded structures", arXiv:2502.09451, https://arxiv.org/abs/2502.09451.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09451.RegularUltrapowers

import Mathlib.Tactic.FinCases

/-!
# Generalized Finite-Ball Formulas and Neighborhood Counting in Regular Ultrapowers

Formalization of the generalized ball formula characterization and Lemma 2.6 of Section 2.3 of
Zalán Molnár, *"Notes on ultrafilter extensions of almost bounded structures"*
(`arXiv:2502.09451`):
1. `generalBallFormula` and `realize_generalBallFormula_iff`: first-order characterization of
   `Nonempty (PointedPBallIso S₀ P₀ d₀ S_M P_M d_M n w₀ a)` in `decomposedLang IInf`.
2. `nonempty_pointedPOmegaIso_of_forall_ball`: gluing finite-ball `P`-isomorphisms into a full
   `PointedPOmegaIso`.
3. `lemma_26_i`, `lemma_26_ii`, `lemma_26_iii`: realization of `ballType hR u` yields
   $\langle [a]_{\mathcal{D}} \rangle_{S^*}^\omega \cong_P
   \langle u \rangle_{S^{\mathrm{ue}}}^\omega$,
   and every non-diagonal $[a]_{\mathcal{D}} \in A^*$ over a $\kappa$-regular ultrafilter
   $\mathcal{D}$ ($\kappa \ge \aleph_0$) has at least $2^{2^{\aleph_0}}$ pairwise $\omega$-distinct
   $P$-isomorphic nonprincipal ultrafilter neighborhoods and at least $2^\kappa$ pairwise
   $\omega$-distinct $P$-isomorphic ultrapower neighborhoods.
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u v

open Cardinal Filter FirstOrder FirstOrder.Language

/-! ### Generalized Finite-Ball Formulas and $\omega$-Ball Gluing -/

section GeneralizedBallFormula

/-- Generalized finite-ball formula in `decomposedLang IInf` encoding the complete `P`-isomorphism
diagram of `reachBall S₀ n w₀` when `reachBall S₀ n w₀` is finite. -/
noncomputable def generalBallFormula {W : Type*} {IInf : Type u} [Finite IInf]
    (S₀ P₀ : SetRel W W) (d₀ : IInf → W) (w₀ : W) (n : ℕ)
    (hfin : (reachBall S₀ n w₀).Finite) : (decomposedLang IInf).Formula (Fin 1) := by
  classical
  have hk_pos : 0 < (reachBall S₀ n w₀).ncard :=
    (Set.ncard_pos hfin).mpr ⟨w₀, mem_reachBall_self S₀ n w₀⟩
  let k := (reachBall S₀ n w₀).ncard
  let m := k - 1
  have hmk : m + 1 = k := Nat.sub_add_cancel hk_pos
  let e₀ := hfin.equivFin
  let i₀ : Fin k := e₀ ⟨w₀, mem_reachBall_self S₀ n w₀⟩
  let e : Fin (m + 1) ≃ reachBall S₀ n w₀ :=
    (finCongr hmk).trans ((Equiv.swap i₀ ⟨0, hk_pos⟩).trans e₀.symm)
  let termOf : Fin (m + 1) → (decomposedLang IInf).Term (Fin 1 ⊕ Fin m) := fun i ↦
    if h0 : i.1 = 0 then Term.var (Sum.inl 0)
    else Term.var (Sum.inr ⟨i.1 - 1, by omega⟩)
  let sDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : Fin (m + 1) × Fin (m + 1) ↦
      if ((e p.1).1, (e p.2).1) ∈ S₀ then
        BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2]
      else ∼(BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2])
  let pLeftDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : IInf × Fin (m + 1) ↦
      if (d₀ p.1, (e p.2).1) ∈ P₀ then
        BoundedFormula.rel (decomposedPRel IInf)
          ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2]
      else ∼(BoundedFormula.rel (decomposedPRel IInf)
          ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2])
  let pRightDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : Fin (m + 1) × IInf ↦
      if ((e p.1).1, d₀ p.2) ∈ P₀ then
        BoundedFormula.rel (decomposedPRel IInf)
          ![termOf p.1, Term.func (l := 0) (decomposedConst p.2) Fin.elim0]
      else ∼(BoundedFormula.rel (decomposedPRel IInf)
          ![termOf p.1, Term.func (l := 0) (decomposedConst p.2) Fin.elim0])
  let neConst : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : IInf × Fin (m + 1) ↦
      ∼(BoundedFormula.equal (Term.func (l := 0) (decomposedConst p.1) Fin.elim0) (termOf p.2))
  let neVars : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : Fin (m + 1) × Fin (m + 1) ↦
      if p.1 < p.2 then ∼(BoundedFormula.equal (termOf p.1) (termOf p.2)) else ⊤
  let relabelMap : Fin 2 → Fin 1 ⊕ Fin (m + 1) := fun b ↦
    match b with
    | 0 => Sum.inl (0 : Fin 1)
    | 1 => Sum.inr (Fin.last m)
  let ballClose : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.all
      ((BoundedFormula.relabel relabelMap
          (BoundedFormula.iSup fun r : Fin (n + 1) ↦ roadFormula IInf r.1)) ⟹
        (BoundedFormula.iSup fun i : Fin (m + 1) ↦
          BoundedFormula.equal (Term.var (Sum.inr (Fin.last m)))
            (Term.relabel (Sum.map id Fin.castSucc) (termOf i))))
  exact BoundedFormula.exs (sDiag ⊓ pLeftDiag ⊓ pRightDiag ⊓ neConst ⊓ neVars ⊓ ballClose)

/-- Definitional expansion of `generalBallFormula`. -/
theorem generalBallFormula_def {W : Type*} {IInf : Type u} [Finite IInf]
    (S₀ P₀ : SetRel W W) (d₀ : IInf → W) (w₀ : W) (n : ℕ)
    (hfin : (reachBall S₀ n w₀).Finite) :
    generalBallFormula S₀ P₀ d₀ w₀ n hfin = by
      classical
      have hk_pos : 0 < (reachBall S₀ n w₀).ncard :=
        (Set.ncard_pos hfin).mpr ⟨w₀, mem_reachBall_self S₀ n w₀⟩
      let k := (reachBall S₀ n w₀).ncard
      let m := k - 1
      have hmk : m + 1 = k := Nat.sub_add_cancel hk_pos
      let e₀ := hfin.equivFin
      let i₀ : Fin k := e₀ ⟨w₀, mem_reachBall_self S₀ n w₀⟩
      let e : Fin (m + 1) ≃ reachBall S₀ n w₀ :=
        (finCongr hmk).trans ((Equiv.swap i₀ ⟨0, hk_pos⟩).trans e₀.symm)
      let termOf : Fin (m + 1) → (decomposedLang IInf).Term (Fin 1 ⊕ Fin m) := fun i ↦
        if h0 : i.1 = 0 then Term.var (Sum.inl 0)
        else Term.var (Sum.inr ⟨i.1 - 1, by omega⟩)
      let sDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : Fin (m + 1) × Fin (m + 1) ↦
          if ((e p.1).1, (e p.2).1) ∈ S₀ then
            BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2]
          else ∼(BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2])
      let pLeftDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : IInf × Fin (m + 1) ↦
          if (d₀ p.1, (e p.2).1) ∈ P₀ then
            BoundedFormula.rel (decomposedPRel IInf)
              ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2]
          else ∼(BoundedFormula.rel (decomposedPRel IInf)
              ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2])
      let pRightDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : Fin (m + 1) × IInf ↦
          if ((e p.1).1, d₀ p.2) ∈ P₀ then
            BoundedFormula.rel (decomposedPRel IInf)
              ![termOf p.1, Term.func (l := 0) (decomposedConst p.2) Fin.elim0]
          else ∼(BoundedFormula.rel (decomposedPRel IInf)
              ![termOf p.1, Term.func (l := 0) (decomposedConst p.2) Fin.elim0])
      let neConst : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : IInf × Fin (m + 1) ↦
          ∼(BoundedFormula.equal (Term.func (l := 0) (decomposedConst p.1) Fin.elim0) (termOf p.2))
      let neVars : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : Fin (m + 1) × Fin (m + 1) ↦
          if p.1 < p.2 then ∼(BoundedFormula.equal (termOf p.1) (termOf p.2)) else ⊤
      let relabelMap : Fin 2 → Fin 1 ⊕ Fin (m + 1) := fun b ↦
        match b with
        | 0 => Sum.inl (0 : Fin 1)
        | 1 => Sum.inr (Fin.last m)
      let ballClose : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.all
          ((BoundedFormula.relabel relabelMap
              (BoundedFormula.iSup fun r : Fin (n + 1) ↦ roadFormula IInf r.1)) ⟹
            (BoundedFormula.iSup fun i : Fin (m + 1) ↦
              BoundedFormula.equal (Term.var (Sum.inr (Fin.last m)))
                (Term.relabel (Sum.map id Fin.castSucc) (termOf i))))
      exact BoundedFormula.exs (sDiag ⊓ pLeftDiag ⊓ pRightDiag ⊓ neConst ⊓ neVars ⊓ ballClose) := by
  classical
  rfl

/-- Realizing `generalBallFormula` at `a` in `(M, S_M, P_M, d_M)` (when `d_M` is isolated in `S_M`
and `a ≠ d_M t`) characterizes `Nonempty (PointedPBallIso S₀ P₀ d₀ S_M P_M d_M n w₀ a)`. -/
theorem realize_generalBallFormula_iff {W M : Type*} {IInf : Type u} [Finite IInf]
    (S₀ P₀ : SetRel W W) (d₀ : IInf → W) (w₀ : W) (n : ℕ)
    (hfin : (reachBall S₀ n w₀).Finite)
    (S_M P_M : SetRel M M) (d_M : IInf → M)
    (hd_iso : ∀ (t : IInf) (y : M), (d_M t, y) ∉ S_M ∧ (y, d_M t) ∉ S_M)
    (a : M) (ha_ne_d : ∀ t : IInf, a ≠ d_M t) :
    @Formula.Realize (decomposedLang IInf) M
        (mkDecomposedStructure S_M P_M d_M) (Fin 1)
        (generalBallFormula S₀ P₀ d₀ w₀ n hfin) ![a] ↔
      Nonempty (PointedPBallIso S₀ P₀ d₀ S_M P_M d_M n w₀ a) := by
  classical
  let _ : (decomposedLang IInf).Structure M := mkDecomposedStructure S_M P_M d_M
  have hk_pos : 0 < (reachBall S₀ n w₀).ncard :=
    (Set.ncard_pos hfin).mpr ⟨w₀, mem_reachBall_self S₀ n w₀⟩
  let k := (reachBall S₀ n w₀).ncard
  let m := k - 1
  have hmk : m + 1 = k := Nat.sub_add_cancel hk_pos
  let e₀ := hfin.equivFin
  let i₀ : Fin k := e₀ ⟨w₀, mem_reachBall_self S₀ n w₀⟩
  let e : Fin (m + 1) ≃ reachBall S₀ n w₀ :=
    (finCongr hmk).trans ((Equiv.swap i₀ ⟨0, hk_pos⟩).trans e₀.symm)
  have he0 : (e 0 : W) = w₀ := by
    have hcast : finCongr hmk 0 = ⟨0, hk_pos⟩ := rfl
    change (e₀.symm (Equiv.swap i₀ ⟨0, hk_pos⟩ (finCongr hmk 0)) : W) = w₀
    rw [hcast, Equiv.swap_apply_right]
    exact congrArg Subtype.val (Equiv.symm_apply_apply e₀ _)
  let evalTerm : (Fin m → M) → Fin (m + 1) → M := fun xs i ↦
    if h0 : i.1 = 0 then a
    else xs ⟨i.1 - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h0) i.2⟩
  have hrealize_iff : Formula.Realize (generalBallFormula S₀ P₀ d₀ w₀ n hfin) ![a] ↔
      ∃ xs : Fin m → M,
        (∀ i j : Fin (m + 1), (evalTerm xs i, evalTerm xs j) ∈ S_M ↔ ((e i).1, (e j).1) ∈ S₀) ∧
        (∀ (t : IInf) (i : Fin (m + 1)),
          (d_M t, evalTerm xs i) ∈ P_M ↔ (d₀ t, (e i).1) ∈ P₀) ∧
        (∀ (i : Fin (m + 1)) (t : IInf),
          (evalTerm xs i, d_M t) ∈ P_M ↔ ((e i).1, d₀ t) ∈ P₀) ∧
        (∀ (t : IInf) (i : Fin (m + 1)), d_M t ≠ evalTerm xs i) ∧
        Function.Injective (evalTerm xs) ∧
        (∀ y : M, ReachIn S_M n a y → ∃ i : Fin (m + 1), y = evalTerm xs i) := by
    unfold generalBallFormula
    dsimp only
    change Formula.Realize (BoundedFormula.exs _) ![a] ↔ _
    rw [BoundedFormula.realize_exs]
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_iSup]
    let relabelMap : Fin 2 → Fin 1 ⊕ Fin (m + 1) := fun b ↦
      match b with
      | 0 => Sum.inl 0
      | 1 => Sum.inr (Fin.last m)
    have heval : ∀ (xs : Fin m → M) (i : Fin (m + 1)),
        Term.realize (Sum.elim ![a] xs)
          ((if h0 : i.1 = 0 then Term.var (Sum.inl 0)
            else Term.var (Sum.inr ⟨i.1 - 1,
              Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h0) i.2⟩)) :
            (decomposedLang IInf).Term (Fin 1 ⊕ Fin m)) = evalTerm xs i := by
      intro xs i; dsimp [evalTerm]; split_ifs <;> rfl
    refine ⟨?_, ?_⟩
    · rintro ⟨xs, ⟨⟨⟨⟨⟨hS, hPL⟩, hPR⟩, hneC⟩, hneV⟩, hclose⟩⟩
      refine ⟨xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j
        have h := hS (i, j)
        by_cases hmem : ((e i).1, (e j).1) ∈ S₀
        · rw [ite_eq_left hmem] at h
          simp only [BoundedFormula.Realize, mkDecomposedStructure_S,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, heval] at h
          exact iff_of_true h hmem
        · rw [ite_eq_right hmem, BoundedFormula.realize_not] at h
          simp only [BoundedFormula.Realize, mkDecomposedStructure_S,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, heval] at h
          exact iff_of_false h hmem
      · intro t i
        have h := hPL (t, i)
        by_cases hmem : (d₀ t, (e i).1) ∈ P₀
        · rw [ite_eq_left hmem] at h
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval] at h
          exact iff_of_true h hmem
        · rw [ite_eq_right hmem, BoundedFormula.realize_not] at h
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval] at h
          exact iff_of_false h hmem
      · intro i t
        have h := hPR (i, t)
        by_cases hmem : ((e i).1, d₀ t) ∈ P₀
        · rw [ite_eq_left hmem] at h
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval] at h
          exact iff_of_true h hmem
        · rw [ite_eq_right hmem, BoundedFormula.realize_not] at h
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval] at h
          exact iff_of_false h hmem
      · intro t i
        have h := hneC (t, i)
        rw [BoundedFormula.realize_not] at h
        simp only [BoundedFormula.Realize, Term.realize_func, heval] at h
        exact h
      · intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h := hneV (i, j)
          rw [ite_eq_left hlt, BoundedFormula.realize_not] at h
          simp only [BoundedFormula.Realize, heval] at h
          exact h hij
        · have h := hneV (j, i)
          rw [ite_eq_left hlt, BoundedFormula.realize_not] at h
          simp only [BoundedFormula.Realize, heval] at h
          exact h hij.symm
      · intro y hy
        have hrel : Formula.Realize
            (BoundedFormula.iSup fun r : Fin (n + 1) ↦ roadFormula IInf r.1) ![a, y] :=
          (realize_ballFormula_iff S_M P_M d_M n a y).mpr hy
        have hprem : BoundedFormula.Realize
            (BoundedFormula.relabel relabelMap
              (BoundedFormula.iSup fun r : Fin (n + 1) ↦ roadFormula IInf r.1))
            ![a] (Fin.snoc xs y) := by
          rw [BoundedFormula.realize_relabel]
          dsimp only [Formula.Realize] at hrel
          convert hrel using 2
          ext b; fin_cases b <;> simp [relabelMap, Fin.snoc_last]
        obtain ⟨i, hi⟩ := hclose y hprem
        refine ⟨i, ?_⟩
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
          Term.realize_relabel] at hi
        have hcomp : (Sum.elim ![a] (Fin.snoc xs y) ∘ Sum.map id Fin.castSucc) =
            Sum.elim ![a] xs := by
          ext z; cases z <;> simp [Fin.snoc_castSucc]
        rw [hcomp, heval] at hi
        exact hi
    · rintro ⟨xs, hS, hPL, hPR, hneC, hinj, hclose⟩
      refine ⟨xs, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
      · rintro ⟨i, j⟩
        dsimp only
        by_cases hmem : ((e i).1, (e j).1) ∈ S₀
        · rw [ite_eq_left hmem]
          simp only [BoundedFormula.Realize, mkDecomposedStructure_S,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, heval]
          exact (hS i j).mpr hmem
        · rw [ite_eq_right hmem, BoundedFormula.realize_not]
          simp only [BoundedFormula.Realize, mkDecomposedStructure_S,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, heval]
          exact mt (hS i j).mp hmem
      · rintro ⟨t, i⟩
        dsimp only
        by_cases hmem : (d₀ t, (e i).1) ∈ P₀
        · rw [ite_eq_left hmem]
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval]
          exact (hPL t i).mpr hmem
        · rw [ite_eq_right hmem, BoundedFormula.realize_not]
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval]
          exact mt (hPL t i).mp hmem
      · rintro ⟨i, t⟩
        dsimp only
        by_cases hmem : ((e i).1, d₀ t) ∈ P₀
        · rw [ite_eq_left hmem]
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval]
          exact (hPR i t).mpr hmem
        · rw [ite_eq_right hmem, BoundedFormula.realize_not]
          simp only [BoundedFormula.Realize, mkDecomposedStructure_P,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Term.realize_func, heval]
          exact mt (hPR i t).mp hmem
      · rintro ⟨t, i⟩
        dsimp only
        rw [BoundedFormula.realize_not]
        simp only [BoundedFormula.Realize, Term.realize_func, heval]
        exact hneC t i
      · rintro ⟨i, j⟩
        dsimp only
        by_cases hlt : i < j
        · rw [ite_eq_left hlt, BoundedFormula.realize_not]
          simp only [BoundedFormula.Realize, heval]
          intro heq
          exact (ne_of_lt hlt) (hinj heq)
        · rw [ite_eq_right hlt]
          exact id
      · intro y hy
        rw [BoundedFormula.realize_relabel] at hy
        have hy_reach : ReachIn S_M n a y :=
          (realize_ballFormula_iff S_M P_M d_M n a y).mp (by
            dsimp only [Formula.Realize]
            convert hy using 2
            ext b; fin_cases b <;> simp [Fin.snoc_last])
        obtain ⟨i, rfl⟩ := hclose y hy_reach
        refine ⟨i, ?_⟩
        simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Fin.snoc_last,
          Term.realize_relabel]
        have hcomp : (Sum.elim ![a] (Fin.snoc xs (evalTerm xs i)) ∘
            Sum.map id Fin.castSucc) = Sum.elim ![a] xs := by
          ext z; cases z <;> simp [Fin.snoc_castSucc]
        rw [hcomp, heval]
  rw [hrealize_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨xs, hS, hPL, hPR, _, hinj, hclose⟩
    have hmem_ball : ∀ i : Fin (m + 1), evalTerm xs i ∈ reachBall S_M n a := by
      intro i
      have hreach_impl : ∀ {r : ℕ} {z : W}, r ≤ n → ReachIn S₀ r w₀ z →
          ∀ j : Fin (m + 1), (e j).1 = z → ReachIn S_M r a (evalTerm xs j) := by
        intro r
        induction r with
        | zero =>
          intro z _ hz j hj
          obtain rfl : w₀ = z := hz
          have hj0 : j = 0 := e.injective (Subtype.ext (hj.trans he0.symm))
          subst hj0
          simp [evalTerm]
        | succ r ih =>
          intro z hrn hz j hj
          rcases hz with hr | ⟨w, hw, hwz⟩
          · exact reachIn_mono (Nat.le_succ r) (ih (Nat.le_of_succ_le hrn) hr j hj)
          · have hw_ball : w ∈ reachBall S₀ n w₀ :=
              reachIn_mono (Nat.le_of_succ_le hrn) hw
            obtain ⟨jw, hjw⟩ := e.surjective ⟨w, hw_ball⟩
            have hjw_val : (e jw).1 = w := congrArg Subtype.val hjw
            refine Or.inr ⟨evalTerm xs jw, ih (Nat.le_of_succ_le hrn) hw jw hjw_val, ?_⟩
            rcases hwz with hfwd | hbwd
            · left; exact (hS jw j).mpr (by simpa [hjw_val, hj] using hfwd)
            · right; exact (hS j jw).mpr (by simpa [hjw_val, hj] using hbwd)
      exact hreach_impl le_rfl (e i).2 i rfl
    let g : reachBall S₀ n w₀ → reachBall S_M n a := fun v ↦
      ⟨evalTerm xs (e.symm v), hmem_ball (e.symm v)⟩
    have hg_inj : Function.Injective g := fun v₁ v₂ h ↦
      e.symm.injective (hinj (congrArg Subtype.val h))
    have hg_surj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨i, rfl⟩ := hclose y hy
      exact ⟨e i, Subtype.ext (by simp [g])⟩
    refine ⟨{
      toBallIso := {
        toEquiv := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
        map_root := by
          ext
          have h0 : e.symm ⟨w₀, mem_reachBall_self S₀ n w₀⟩ = 0 :=
            e.symm_apply_eq.mpr (Subtype.ext he0.symm)
          simp [g, h0, evalTerm]
        map_rel_iff' := fun v₁ v₂ ↦ by
          change (evalTerm xs (e.symm v₁), evalTerm xs (e.symm v₂)) ∈ S_M ↔ (v₁.1, v₂.1) ∈ S₀
          rw [hS (e.symm v₁) (e.symm v₂), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      }
      map_left_rel_iff' := fun v t ↦ by
        change (evalTerm xs (e.symm v), d_M t) ∈ P_M ↔ (v.1, d₀ t) ∈ P₀
        rw [hPR (e.symm v) t, Equiv.apply_symm_apply]
      map_right_rel_iff' := fun t v ↦ by
        change (d_M t, evalTerm xs (e.symm v)) ∈ P_M ↔ (d₀ t, v.1) ∈ P₀
        rw [hPL t (e.symm v), Equiv.apply_symm_apply]
    }⟩
  · rintro ⟨f⟩
    let xs : Fin m → M := fun j ↦ (f (e ⟨j.1 + 1, by omega⟩) : M)
    have heval : ∀ i : Fin (m + 1), evalTerm xs i = (f (e i) : M) := by
      intro i
      dsimp [evalTerm]
      split_ifs with h0
      · have hi0 : i = 0 := Fin.ext h0
        subst hi0
        have he0' : e 0 = ⟨w₀, mem_reachBall_self S₀ n w₀⟩ := Subtype.ext he0
        rw [he0']
        exact (congrArg Subtype.val f.apply_root).symm
      · dsimp [xs]
        exact congrArg (fun idx : Fin (m + 1) ↦ (f (e idx) : M))
          (Fin.ext (Nat.sub_add_cancel (by omega : 1 ≤ i.1)))
    refine ⟨xs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [heval i, heval j]
      exact f.map_rel_iff (e i) (e j)
    · intro t i
      rw [heval i]
      exact f.map_right_rel_iff t (e i)
    · intro i t
      rw [heval i]
      exact f.map_left_rel_iff (e i) t
    · intro t i heq
      rw [heval i] at heq
      have hreach : ReachIn S_M n a (d_M t) := heq ▸ (f (e i)).2
      have ha_eq : a = d_M t := by
        have : ∀ {r : ℕ} {x : M}, ReachIn S_M r x (d_M t) → x = d_M t := by
          intro r
          induction r with
          | zero => intro x hx; exact hx
          | succ r ih =>
            intro x hx
            rcases hx with hr | ⟨z, hxz, hzd⟩
            · exact ih hr
            · exfalso
              rcases hzd with hfwd | hbwd
              · exact (hd_iso t z).2 hfwd
              · exact (hd_iso t z).1 hbwd
        exact this hreach
      exact ha_ne_d t ha_eq
    · intro i j hij
      rw [heval i, heval j] at hij
      exact e.injective (f.toBallIso.toEquiv.injective (Subtype.ext hij))
    · intro y hy
      obtain ⟨v, hv⟩ := f.toBallIso.toEquiv.surjective ⟨y, hy⟩
      refine ⟨e.symm v, ?_⟩
      rw [heval, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val hv).symm

/-- Gluing a tower of `PointedPBallIso`s into a `PointedPOmegaIso` when `S₀` has finite balls. -/
theorem nonempty_pointedPOmegaIso_of_forall_ball {W M : Type*} {IInf : Type u}
    {S₀ P₀ : SetRel W W} {d₀ : IInf → W} {w₀ : W}
    (hfin₀ : ∀ n : ℕ, (reachBall S₀ n w₀).Finite)
    {S_M P_M : SetRel M M} {d_M : IInf → M} {a : M}
    (hball : ∀ n : ℕ, Nonempty (PointedPBallIso S₀ P₀ d₀ S_M P_M d_M n w₀ a)) :
    Nonempty (PointedPOmegaIso S₀ P₀ d₀ S_M P_M d_M w₀ a) := by
  classical
  have hfin_M : ∀ n : ℕ, (reachBall S_M n a).Finite := fun n ↦ by
    obtain ⟨fn⟩ := hball n
    have _ : Finite (reachBall S₀ n w₀) := (hfin₀ n).to_subtype
    have _ : Finite (reachBall S_M n a) := Finite.of_equiv _ fn.toBallIso.toEquiv
    exact Set.toFinite _
  obtain ⟨fseq, hcompat⟩ := exists_compatible_of_finite_nonempty
    (fun n ↦ by
      have _ : Fintype (reachBall S₀ n w₀) := (hfin₀ n).fintype
      have _ : Fintype (reachBall S_M n a) := (hfin_M n).fintype
      exact Finite.of_injective
        (fun f : PointedPBallIso S₀ P₀ d₀ S_M P_M d_M n w₀ a ↦
          (f.toBallIso.toEquiv : reachBall S₀ n w₀ → reachBall S_M n a))
        (fun _ _ h ↦ PointedPBallIso.ext fun x ↦ Subtype.ext (congrArg Subtype.val (congrFun h x))))
    hball
    (fun n fn ↦ fn.restrict (Nat.le_succ n))
  have hcompat_le : ∀ {p q : ℕ} (hpq : p ≤ q) (z : reachBall S₀ p w₀),
      (fseq q ⟨z.1, reachBall_mono hpq w₀ z.2⟩ : M) = (fseq p z : M) := by
    intro p q hpq
    induction hpq with
    | refl => intro z; rfl
    | @step k hk ih =>
      intro z
      have hstep : ((fseq (k + 1)).restrict (Nat.le_succ k)
          ⟨z.1, reachBall_mono hk w₀ z.2⟩ : M) =
          (fseq k ⟨z.1, reachBall_mono hk w₀ z.2⟩ : M) :=
        congrArg (fun g : PointedPBallIso S₀ P₀ d₀ S_M P_M d_M k w₀ a ↦
          (g.toBallIso ⟨z.1, reachBall_mono hk w₀ z.2⟩ : M)) (hcompat k)
      exact hstep.trans (ih z)
  let toFun : reachOmega S₀ w₀ → reachOmega S_M a := fun x ↦
    let exN := Set.mem_iUnion.mp x.2
    let n := Classical.choose exN
    let hn := Classical.choose_spec exN
    ⟨(fseq n ⟨x.1, hn⟩ : M), reachBall_subset_reachOmega S_M n a (fseq n ⟨x.1, hn⟩).2⟩
  have htoFun_eval : ∀ (n : ℕ) (x : reachBall S₀ n w₀),
      (toFun ⟨x.1, reachBall_subset_reachOmega S₀ n w₀ x.2⟩ : M) = (fseq n x : M) := by
    intro n x
    let x' : reachOmega S₀ w₀ := ⟨x.1, reachBall_subset_reachOmega S₀ n w₀ x.2⟩
    let exN := Set.mem_iUnion.mp x'.2
    let m := Classical.choose exN
    have hxm : x.1 ∈ reachBall S₀ m w₀ := Classical.choose_spec exN
    change (fseq m ⟨x.1, hxm⟩ : M) = (fseq n x : M)
    rcases le_total m n with hmn | hnm
    · exact (hcompat_le hmn ⟨x.1, hxm⟩).symm
    · exact hcompat_le hnm x
  have hinj : Function.Injective toFun := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hx₁
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hx₂
    let n := max n₁ n₂
    have hn₁' : x₁ ∈ reachBall S₀ n w₀ := reachBall_mono (le_max_left n₁ n₂) w₀ hn₁
    have hn₂' : x₂ ∈ reachBall S₀ n w₀ := reachBall_mono (le_max_right n₁ n₂) w₀ hn₂
    have hval : (toFun ⟨x₁, reachBall_subset_reachOmega S₀ n w₀ hn₁'⟩ : M) =
        (toFun ⟨x₂, reachBall_subset_reachOmega S₀ n w₀ hn₂'⟩ : M) := congrArg Subtype.val heq
    rw [htoFun_eval n ⟨x₁, hn₁'⟩, htoFun_eval n ⟨x₂, hn₂'⟩] at hval
    have hsub : (⟨x₁, hn₁'⟩ : reachBall S₀ n w₀) = ⟨x₂, hn₂'⟩ :=
      (fseq n).toBallIso.toEquiv.injective (Subtype.ext hval)
    exact Subtype.ext (congrArg (Subtype.val : reachBall S₀ n w₀ → W) hsub)
  have hsurj : Function.Surjective toFun := by
    rintro ⟨y, hy⟩
    obtain ⟨n, hy_n⟩ := Set.mem_iUnion.mp hy
    obtain ⟨x, hx⟩ := (fseq n).toBallIso.toEquiv.surjective ⟨y, hy_n⟩
    refine ⟨⟨x.1, reachBall_subset_reachOmega S₀ n w₀ x.2⟩, Subtype.ext ?_⟩
    rw [htoFun_eval n x]
    exact congrArg Subtype.val hx
  refine ⟨{
    toOmegaIso := {
      toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
      map_root := by
        ext
        change (toFun ⟨w₀, reachBall_subset_reachOmega S₀ 0 w₀
          (mem_reachBall_self S₀ 0 w₀)⟩ : M) = a
        rw [htoFun_eval 0 ⟨w₀, mem_reachBall_self S₀ 0 w₀⟩]
        exact congrArg Subtype.val (fseq 0).apply_root
      map_rel_iff' := fun x₁ x₂ ↦ by
        obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp x₁.2
        obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp x₂.2
        let n := max n₁ n₂
        have hn₁' : x₁.1 ∈ reachBall S₀ n w₀ := reachBall_mono (le_max_left n₁ n₂) w₀ hn₁
        have hn₂' : x₂.1 ∈ reachBall S₀ n w₀ := reachBall_mono (le_max_right n₁ n₂) w₀ hn₂
        change ((toFun x₁ : M), (toFun x₂ : M)) ∈ S_M ↔ (x₁.1, x₂.1) ∈ S₀
        rw [htoFun_eval n ⟨x₁.1, hn₁'⟩, htoFun_eval n ⟨x₂.1, hn₂'⟩]
        exact (fseq n).map_rel_iff ⟨x₁.1, hn₁'⟩ ⟨x₂.1, hn₂'⟩
    }
    map_left_rel_iff' := fun x t ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.2
      change ((toFun x : M), d_M t) ∈ P_M ↔ (x.1, d₀ t) ∈ P₀
      rw [htoFun_eval n ⟨x.1, hn⟩]
      exact (fseq n).map_left_rel_iff ⟨x.1, hn⟩ t
    map_right_rel_iff' := fun t x ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.2
      change (d_M t, (toFun x : M)) ∈ P_M ↔ (d₀ t, x.1) ∈ P₀
      rw [htoFun_eval n ⟨x.1, hn⟩]
      exact (fseq n).map_right_rel_iff t ⟨x.1, hn⟩
  }⟩

end GeneralizedBallFormula

/-! ### Lemma 2.6: Neighborhoods in Regular Ultrapowers -/

section Lemma26

private lemma card_image_ge_of_countable_fibers {α : Type u} {β : Type v} {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hα : κ ≤ #α) (f : α → β)
    (hfiber : ∀ y : β, #{x : α | f x = y} ≤ ℵ₀) :
    Cardinal.lift.{v} κ ≤ Cardinal.lift.{u} #(Set.range f) := by
  let Q := Quotient (Setoid.ker f)
  let toRange : Q → Set.range f :=
    Quotient.lift (fun x ↦ ⟨f x, ⟨x, rfl⟩⟩) fun _ _ h ↦ Subtype.ext h
  have htoRange_inj : Function.Injective toRange := fun q₁ q₂ h ↦
    Quotient.inductionOn₂' q₁ q₂ (fun _ _ h' ↦ Quotient.sound' (congrArg Subtype.val h')) h
  have hQ_le : Cardinal.lift.{v} #Q ≤ Cardinal.lift.{u} #(Set.range f) :=
    Cardinal.lift_mk_le'.mpr ⟨toRange, htoRange_inj⟩
  by_contra hlt
  push Not at hlt
  have hQ_lt : #Q < κ := Cardinal.lift_lt.mp (lt_of_le_of_lt hQ_le hlt)
  have hsig : #α = Cardinal.sum (fun q : Q ↦ #{x : α | Quotient.mk (Setoid.ker f) x = q}) := by
    rw [← Cardinal.mk_sigma]
    exact Cardinal.mk_congr
      (Equiv.mk
        (fun x ↦ ⟨Quotient.mk (Setoid.ker f) x, ⟨x, rfl⟩⟩)
        (fun p ↦ p.2.1)
        (fun _ ↦ rfl)
        (fun ⟨_, ⟨x, hx⟩⟩ ↦ by subst hx; rfl))
  have hsum : #α ≤ #Q * ℵ₀ := by
    rw [hsig]
    calc Cardinal.sum (fun q : Q ↦ #{x : α | Quotient.mk (Setoid.ker f) x = q})
        ≤ Cardinal.sum (fun _q : Q ↦ (ℵ₀ : Cardinal.{u})) :=
          Cardinal.sum_le_sum _ _ fun q ↦ by
            obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
            have heq : {x : α | Quotient.mk (Setoid.ker f) x = Quotient.mk (Setoid.ker f) x₀} =
                {x : α | f x = f x₀} := by
              ext x; exact Quotient.eq'
            rw [heq]
            exact hfiber (f x₀)
      _ = #Q * ℵ₀ := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id, mul_comm]
  have hmul : #Q * ℵ₀ < κ :=
    Cardinal.mul_lt_of_lt (le_of_lt hκ) hQ_lt hκ
  exact not_lt_of_ge hα (lt_of_le_of_lt hsum hmul)

private lemma structSharp_realize_iff {A I : Type*} (hA : Nonempty A)
    (R : SetRel A A) (D : Ultrafilter I)
    {n : ℕ} (φ : (decomposedLang (infDegreeNodes R)).Formula (Fin n)) (v : Fin n → I → A) :
    @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
      (structSharp R D) (Fin n) φ (fun j ↦ (v j : Language.Ultrapower D A)) ↔
      ∀ᶠ i : I in D,
        @Formula.Realize (decomposedLang (infDegreeNodes R)) A
          (structCirc R) (Fin n) φ (fun j ↦ v j i) := by
  let _ : (decomposedLang (infDegreeNodes R)).Structure A := structCirc R
  have _ : ∀ i : I, Nonempty A := fun _ ↦ hA
  have hstr : structSharp R D =
      (inferInstance :
        (decomposedLang (infDegreeNodes R)).Structure
          ((D : Filter I).Product (fun _ ↦ A))) := structSharp_eq_ultrapower_structCirc R D
  rw [hstr]
  exact Ultraproduct.realize_formula_cast φ v

/-- Lemma 2.6(i) (`lemma:26`): if `x : Language.Ultrapower D A` realizes `ballType hR u` in
`structSharp R D`, then
$\langle x \rangle_{S^*}^\omega \cong_P \langle u \rangle_{S^{\mathrm{ue}}}^\omega$. -/
theorem lemma_26_i {A I : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (D : Ultrafilter I) (u : Ultrafilter A) (x : Language.Ultrapower D A)
    (hx : ∀ φ ∈ ballType hR u,
      @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
        (structSharp R D) (Fin 1) φ ![x]) :
    Nonempty (PointedPOmegaIso
      (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
      (fun t : infDegreeNodes R ↦ pure t.1)
      (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
      (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) u x) := by
  have hx0 : @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
      (structSharp R D) (Fin 1) (ballTypeFormula hR u 0) ![x] := hx _ ⟨0, rfl⟩
  have hx_ne_d : ∀ t : infDegreeNodes R, x ≠ Language.Ultrapower.const D t.1 := by
    intro t heq
    rw [ballTypeFormula_def] at hx0
    dsimp only at hx0
    change @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
      (structSharp R D) (Fin 1) (BoundedFormula.exs _) ![x] at hx0
    let _ : (decomposedLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) :=
      structSharp R D
    rw [BoundedFormula.realize_exs] at hx0
    simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
      BoundedFormula.realize_not] at hx0
    obtain ⟨xs, ⟨⟨⟨_, hneC⟩, _⟩, _⟩⟩ := hx0
    let k := (reachBall (boundedPart R).ultrafilterExtension 0 u).ncard
    let m := k - 1
    have hmk : m + 1 = k := Nat.sub_add_cancel (ball_ncard_pos hR u 0)
    have h := hneC (t, ⟨0, Nat.zero_lt_succ m⟩)
    simp only [BoundedFormula.Realize, Term.realize_func] at h
    exact h heq.symm
  exact (realize_ballType_iff_nonempty_pointedPOmegaIso hR
    (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
    (fun t ↦ Language.Ultrapower.const D t.1) (structSharp_hd_iso R D) u x hx_ne_d).mp hx

private lemma exists_ballIso_sets_of_nondiag {A I : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (D : Ultrafilter I) (a : I → A)
    (hx_nondiag : ∀ c : A, (a : Language.Ultrapower D A) ≠ Language.Ultrapower.const D c) :
    let S_orig := boundedPart R
    let P_orig := infEdges R
    let S_star := ultrapowerRel S_orig D
    let P_star := ultrapowerRel P_orig D
    let d_star : infDegreeNodes R → Language.Ultrapower D A :=
      fun t ↦ Language.Ultrapower.const D t.1
    let x₀ : Language.Ultrapower D A := (a : Language.Ultrapower D A)
    let V : ℕ → Set A := fun n ↦
      {w : A | Nonempty (PointedPBallIso S_star P_star d_star S_orig P_orig Subtype.val n x₀ w) ∧
        ∀ t : infDegreeNodes R, w ≠ t.1}
    (∀ n : ℕ, V (n + 1) ⊆ V n) ∧
      (∀ n : ℕ, {i : I | a i ∈ V n} ∈ D) ∧ (∀ n : ℕ, (V n).Infinite) := by
  classical
  obtain ⟨i₀, _⟩ := Ultrafilter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ D)
  have hA : Nonempty A := ⟨a i₀⟩
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let S_star := ultrapowerRel S_orig D
  let P_star := ultrapowerRel P_orig D
  let d_star : infDegreeNodes R → Language.Ultrapower D A :=
    fun t ↦ Language.Ultrapower.const D t.1
  have hS_star : IsBoundedWith S_star d :=
    (isBoundedWith_boundedPart hR).ultrapowerRel_isBoundedWith D
  let x₀ : Language.Ultrapower D A := (a : Language.Ultrapower D A)
  let V : ℕ → Set A := fun n ↦
    {w : A | Nonempty (PointedPBallIso S_star P_star d_star S_orig P_orig Subtype.val n x₀ w) ∧
      ∀ t : infDegreeNodes R, w ≠ t.1}
  have hV_mem : ∀ n : ℕ, {i : I | a i ∈ V n} ∈ D := by
    intro n
    let ψ := generalBallFormula S_star P_star d_star x₀ n (hS_star.finite_reachBall n x₀)
    have hx_real : @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
        (structSharp R D) (Fin 1) ψ ![x₀] :=
      (realize_generalBallFormula_iff S_star P_star d_star x₀ n
        (hS_star.finite_reachBall n x₀) S_star P_star d_star (structSharp_hd_iso R D)
        x₀ (fun t ↦ hx_nondiag t.1)).mpr ⟨PointedPBallIso.refl _ _ _ _ _⟩
    have hlos : ∀ᶠ i : I in D,
        @Formula.Realize (decomposedLang (infDegreeNodes R)) A
          (structCirc R) (Fin 1) ψ ![a i] := by
      have hvec₁ : (fun _ : Fin 1 ↦ (a : Language.Ultrapower D A)) = ![x₀] := by
        ext j; fin_cases j; rfl
      have hcast := (structSharp_realize_iff hA R D ψ (fun _ : Fin 1 ↦ a)).mp
        (by rwa [hvec₁])
      refine hcast.mono fun i hi ↦ ?_
      have hvec₂ : (fun _ : Fin 1 ↦ a i) = ![a i] := by ext j; fin_cases j; rfl
      rwa [hvec₂] at hi
    refine Filter.mem_of_superset (f := (D : Filter I)) hlos fun i hi ↦ ?_
    have hai_ne : ∀ t : infDegreeNodes R, a i ≠ t.1 := by
      intro t heq
      let _ : (decomposedLang (infDegreeNodes R)).Structure A := structCirc R
      obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp hi
      have h1 := (BoundedFormula.realize_inf.mp hxs).1
      have h2 := (BoundedFormula.realize_inf.mp h1).1
      have h3 := (BoundedFormula.realize_inf.mp h2).2
      have h4 := BoundedFormula.realize_iInf.mp h3 (t, ⟨0, Nat.zero_lt_succ _⟩)
      exact (BoundedFormula.realize_not.mp h4) heq.symm
    exact ⟨(realize_generalBallFormula_iff S_star P_star d_star x₀ n
      (hS_star.finite_reachBall n x₀) S_orig P_orig Subtype.val
      (fun t y ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩)
      (a i) hai_ne).mp hi, hai_ne⟩
  refine ⟨fun n w hw ↦ ⟨⟨(Classical.choice hw.1).restrict (Nat.le_succ n)⟩, hw.2⟩, hV_mem, ?_⟩
  intro n
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have _ : Fintype (V n) := hfin.fintype
  have hmem_iUnion : (⋃ w : V n, {i : I | a i = w.1}) ∈ D := by
    refine Filter.mem_of_superset (f := (D : Filter I)) (hV_mem n) fun i hi ↦ ?_
    exact Set.mem_iUnion.mpr ⟨⟨a i, hi⟩, rfl⟩
  have hex_w : ∃ w : V n, {i : I | a i = w.1} ∈ D := by
    by_contra hall
    push Not at hall
    have hcomp : (⋂ w : V n, {i : I | a i ≠ w.1}) ∈ D :=
      Filter.iInter_mem.2 fun w ↦ by
        simpa [Set.compl_ofPred] using Ultrafilter.compl_mem_iff_notMem.mpr (hall w)
    obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hmem_iUnion hcomp)
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hi1
    exact (Set.mem_iInter.1 hi2 w) hw
  obtain ⟨w, hw⟩ := hex_w
  exact hx_nondiag w.1 (Quotient.sound' hw)

private lemma exists_inj_mem_of_infinite {A : Type*} (V : ℕ → Set A)
    (hV_inf : ∀ n : ℕ, (V n).Infinite) :
    ∃ f : ℕ → A, Function.Injective f ∧ ∀ n : ℕ, f n ∈ V n := by
  classical
  let Pick (n : ℕ) := {g : Fin (n + 1) → A // Function.Injective g ∧ ∀ k : Fin (n + 1), g k ∈ V k.1}
  let hpick0 : Pick 0 :=
    let x₀ := Classical.choose (hV_inf 0).nonempty
    let hx₀ := Classical.choose_spec (hV_inf 0).nonempty
    ⟨![x₀],
     fun i j _ ↦ by fin_cases i; fin_cases j; rfl,
     fun k ↦ by fin_cases k; exact hx₀⟩
  let hstep : ∀ n : ℕ, Pick n → Pick (n + 1) := fun n g ↦
    let hdiff_inf : (V (n + 1) \ Set.range g.1).Infinite :=
      (hV_inf (n + 1)).sdiff (Set.finite_range g.1)
    let y := Classical.choose hdiff_inf.nonempty
    let hy := Classical.choose_spec hdiff_inf.nonempty
    ⟨Fin.snoc g.1 y,
     by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j' =>
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact False.elim (hy.2 ⟨j', hij.symm⟩)
      | cast i' =>
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact False.elim (hy.2 ⟨i', hij⟩)
        | cast j' =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (g.2.1 hij),
     by
      intro k
      induction k using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hy.1
      | cast k' => rw [Fin.snoc_castSucc]; exact g.2.2 k'⟩
  let pickSeq : (n : ℕ) → Pick n := Nat.rec hpick0 hstep
  have hpick_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (k : Fin (m + 1)),
      (pickSeq n).1 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩ = (pickSeq m).1 k := by
    intro m n hmn
    induction hmn with
    | refl => intro k; rfl
    | @step r hr ih =>
      intro k
      let kr : Fin (r + 1) := ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hr)⟩
      have hstep_eq : (pickSeq (r + 1)).1 kr.castSucc = (pickSeq r).1 kr := by
        dsimp [pickSeq, hstep]
        exact Fin.snoc_castSucc _ _ kr
      exact hstep_eq.trans (ih k)
  let fseq : ℕ → A := fun n ↦ (pickSeq n).1 (Fin.last n)
  refine ⟨fseq, ?_, fun n ↦ (pickSeq n).2.2 (Fin.last n)⟩
  intro m n heq
  wlog hmn : m ≤ n generalizing m n
  · exact (this heq.symm (le_of_not_ge hmn)).symm
  have h1 := hpick_agree hmn (Fin.last m)
  have h2 : (pickSeq n).1 ⟨m, Nat.lt_of_lt_of_le (Fin.last m).2 (Nat.succ_le_succ hmn)⟩ =
      (pickSeq n).1 (Fin.last n) := h1.trans heq
  have hfin := (pickSeq n).2.1 h2
  exact congrArg (Fin.val : Fin (n + 1) → ℕ) hfin

/-- Lemma 2.6(ii) (`lemma:26`): for each non-diagonal element `x : Language.Ultrapower D A`,
there are at least $2^{2^{\aleph_0}}$ nonprincipal ultrafilters `u` with
$\langle u \rangle_{S^{\mathrm{ue}}}^\omega \cong_P \langle x \rangle_{S^*}^\omega$
and pairwise distinct $\omega$-balls $\langle u \rangle_{S^{\mathrm{ue}}}^\omega$. -/
theorem lemma_26_ii {A : Type u} {I : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (D : Ultrafilter I) (x : Language.Ultrapower D A)
    (hx_nondiag : ∀ a : A, x ≠ Language.Ultrapower.const D a) :
    (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤
      Cardinal.lift.{u}
        #{S : Set (Ultrafilter A) |
          ∃ u : Ultrafilter A, (∀ a : A, u ≠ pure a) ∧
            Nonempty (PointedPOmegaIso
              (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
              (fun t : infDegreeNodes R ↦ pure t.1)
              (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
              (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) u x) ∧
            reachOmega (boundedPart R).ultrafilterExtension u = S} := by
  classical
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let S_ue := S_orig.ultrafilterExtension
  let P_ue := P_orig.ultrafilterExtension
  let d_ue : infDegreeNodes R → Ultrafilter A := fun t ↦ pure t.1
  let S_star := ultrapowerRel S_orig D
  let P_star := ultrapowerRel P_orig D
  let d_star : infDegreeNodes R → Language.Ultrapower D A :=
    fun t ↦ Language.Ultrapower.const D t.1
  let a := Quotient.out x
  have ha_eq : (a : Language.Ultrapower D A) = x := Quotient.out_eq x
  have ha_nondiag : ∀ c : A, (a : Language.Ultrapower D A) ≠ Language.Ultrapower.const D c := by
    rw [ha_eq]; exact hx_nondiag
  let x₀ : Language.Ultrapower D A := (a : Language.Ultrapower D A)
  let V : ℕ → Set A := fun n ↦
    {w : A | Nonempty (PointedPBallIso S_star P_star d_star S_orig P_orig Subtype.val n x₀ w) ∧
      ∀ t : infDegreeNodes R, w ≠ t.1}
  obtain ⟨hV_anti, _, hV_inf⟩ := exists_ballIso_sets_of_nondiag hR D a ha_nondiag
  have hV_anti_le : ∀ {m n : ℕ}, m ≤ n → V n ⊆ V m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hV_anti k).trans ih
  obtain ⟨fseq, hfseq_inj, hfseq_mem⟩ := exists_inj_mem_of_infinite V hV_inf
  let Y : Set A := Set.range fseq
  have _ : Infinite Y := (Set.infinite_range_of_injective hfseq_inj).to_subtype
  have hY_card : #Y = ℵ₀ := by simpa using Cardinal.mk_range_eq_of_injective hfseq_inj
  let NonpY := {v : Ultrafilter Y // ∀ y : Y, v ≠ pure y}
  have hNonpY_card : (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) ≤ #NonpY := by
    let CompY := {v : Ultrafilter Y | ∀ y : Y, v ≠ pure y}ᶜ
    have hex_pure : ∀ x : CompY, ∃ y : Y, x.1 = pure y := by
      rintro ⟨v, hv⟩
      by_contra hall
      exact hv fun y heq ↦ hall ⟨y, heq⟩
    have hsum : #NonpY + #Y = #(Ultrafilter Y) := by
      rw [← Cardinal.mk_sum_compl {v : Ultrafilter Y | ∀ y : Y, v ≠ pure y}]
      congr 1
      refine Cardinal.mk_congr
        (Equiv.mk
          (fun y : Y ↦ (⟨pure y, fun hnot ↦ hnot y rfl⟩ : CompY))
          (fun x : CompY ↦ Classical.choose (hex_pure x))
          (fun y ↦ Ultrafilter.pure_injective
            (Classical.choose_spec (hex_pure ⟨pure y, fun hnot ↦ hnot y rfl⟩)).symm)
          (fun x ↦ Subtype.ext (Classical.choose_spec (hex_pure x)).symm))
    rw [Cardinal.mk_ultrafilter_of_infinite, hY_card] at hsum
    have hlt_pow : ℵ₀ < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
      lt_trans (Cardinal.cantor ℵ₀) (Cardinal.cantor ((2 : Cardinal.{u}) ^ ℵ₀))
    by_contra hlt
    push Not at hlt
    have hadd_lt : #NonpY + ℵ₀ < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
      Cardinal.add_lt_of_lt (le_of_lt hlt_pow) hlt hlt_pow
    exact not_lt_of_ge hsum.ge hadd_lt
  let pushU : NonpY → Ultrafilter A := fun v ↦ Ultrafilter.map Subtype.val v.1
  have hpushU_inj : Function.Injective pushU := fun v₁ v₂ h ↦
    Subtype.ext (Ultrafilter.coe_inj.mp
      (Filter.map_injective Subtype.val_injective (congrArg Ultrafilter.toFilter h)))
  have hY_mem_pushU : ∀ v : NonpY, Y ∈ pushU v := by
    intro v
    have huniv : (Subtype.val ⁻¹' Y : Set Y) = Set.univ := by
      ext ⟨y, hy⟩; simp
    dsimp only [pushU]
    rw [Ultrafilter.mem_map, huniv]
    exact Filter.univ_mem
  have hpushU_nonp : ∀ (v : NonpY) (c : A), pushU v ≠ pure c := by
    intro v c heq
    have hY_mem := hY_mem_pushU v
    rw [heq, Ultrafilter.mem_pure] at hY_mem
    obtain ⟨n, rfl⟩ := hY_mem
    apply v.2 ⟨fseq n, ⟨n, rfl⟩⟩
    refine Ultrafilter.coe_inj.mp (Ultrafilter.unique (pure _) (Filter.le_pure_iff.mpr ?_))
    have hsing : ({fseq n} : Set A) ∈ pushU v := by rw [heq]; exact Set.mem_singleton _
    have hpre : (Subtype.val ⁻¹' ({fseq n} : Set A) : Set Y) = {⟨fseq n, ⟨n, rfl⟩⟩} := by
      ext ⟨y, hy⟩
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [Ultrafilter.mem_map, hpre] at hsing
    exact hsing
  have hpushU_V : ∀ (v : NonpY) (n : ℕ), V n ∈ pushU v := by
    intro v n
    let finSet : Finset A := (Finset.range n).image fseq
    have hfinSet_not : (↑finSet : Set A) ∉ pushU v := by
      intro hmem
      let preFin : Set Y := {y : Y | y.1 ∈ (↑finSet : Set A)}
      have hfin_pre : preFin.Finite :=
        finSet.finite_toSet.preimage (Subtype.val_injective (p := (· ∈ Y))).injOn
      dsimp only [pushU] at hmem
      rw [Ultrafilter.mem_map] at hmem
      have huniv : (⋃ y ∈ preFin, ({y} : Set Y)) ∈ v.1 :=
        Filter.mem_of_superset (f := (v.1 : Filter Y)) hmem fun y hy ↦ Set.mem_biUnion hy rfl
      have hex_y : ∃ y ∈ preFin, ({y} : Set Y) ∈ v.1 := by
        refine Set.Finite.induction_on
          (motive := fun s _ ↦ (⋃ y ∈ s, ({y} : Set Y)) ∈ v.1 → ∃ y ∈ s, ({y} : Set Y) ∈ v.1)
          _ hfin_pre ?_ ?_ huniv
        · intro hemp; simp at hemp
        · intro y S' _ _ ih hins
          rw [Set.biUnion_insert, Ultrafilter.union_mem_iff] at hins
          rcases hins with hy | hS'
          · exact ⟨y, Set.mem_insert y S', hy⟩
          · obtain ⟨y', hy'S', hy'v⟩ := ih hS'
            exact ⟨y', Set.mem_insert_of_mem y hy'S', hy'v⟩
      obtain ⟨y, _, hy_sing⟩ := hex_y
      exact v.2 y (Ultrafilter.coe_inj.mp
        (Ultrafilter.unique (pure y) (Filter.le_pure_iff.mpr hy_sing)))
    have hcompl : (↑finSet : Set A)ᶜ ∈ pushU v := Ultrafilter.compl_mem_iff_notMem.mpr hfinSet_not
    refine Filter.mem_of_superset (f := (pushU v : Filter A))
      (Filter.inter_mem (hY_mem_pushU v) hcompl) ?_
    rintro w ⟨⟨m, hm⟩, hnot_fin⟩
    subst hm
    have hnm : n ≤ m := by
      by_contra hlt
      push Not at hlt
      apply hnot_fin
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨m, Finset.mem_range.mpr hlt, rfl⟩
    exact hV_anti_le hnm (hfseq_mem m)
  have hpushU_iso : ∀ v : NonpY,
      Nonempty (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star (pushU v) x) := by
    intro v
    rw [← ha_eq]
    refine nonempty_pointedPOmegaIso_of_forall_ball
      ((isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall · (pushU v)) fun n ↦ ?_
    have hB_fin : (reachBall S_ue n (pushU v)).Finite :=
      (isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall n (pushU v)
    obtain ⟨D_n, hD_n⟩ := exists_distinguishing_sets_of_finite hB_fin
    have hlos_ue := lemma_local_los_almost_bounded hR (pushU v) n D_n hD_n
    obtain ⟨w, hwW, hwV⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hlos_ue (hpushU_V v n))
    obtain ⟨f₂, _⟩ := hwW
    obtain ⟨⟨f₁⟩, _⟩ := hwV
    exact ⟨f₂.trans f₁.symm⟩
  let Φ : NonpY →
      {S : Set (Ultrafilter A) |
        ∃ u : Ultrafilter A, (∀ c : A, u ≠ pure c) ∧
          Nonempty (PointedPOmegaIso S_ue P_ue d_ue S_star P_star d_star u x) ∧
          reachOmega S_ue u = S} := fun v ↦
    ⟨reachOmega S_ue (pushU v), ⟨pushU v, hpushU_nonp v, hpushU_iso v, rfl⟩⟩
  have hlt_pow : ℵ₀ < (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ ℵ₀) :=
    lt_trans (Cardinal.cantor ℵ₀) (Cardinal.cantor ((2 : Cardinal.{u}) ^ ℵ₀))
  have hcard_range := card_image_ge_of_countable_fibers hlt_pow hNonpY_card Φ fun S₀ ↦ by
    obtain ⟨v₀, _, _, hv₀⟩ := S₀.2
    have hinj_fib : Function.Injective (fun y : {v : NonpY | Φ v = S₀} ↦
        (⟨pushU y.1, by
          have heq : reachOmega S_ue (pushU y.1) = S₀.1 := congrArg Subtype.val y.2
          rw [hv₀, ← heq]
          exact mem_reachOmega_self S_ue (pushU y.1)⟩ : reachOmega S_ue v₀)) :=
      fun y₁ y₂ h ↦ Subtype.ext (hpushU_inj (congrArg Subtype.val h))
    have hcount := (isBoundedWith_boundedPart hR).ultrafilterExtension.countable_reachOmega v₀
    exact le_trans (Cardinal.mk_le_of_injective hinj_fib) hcount.le_aleph0
  let TargetSetU := {S : Set (Ultrafilter A) |
    ∃ u : Ultrafilter A, (∀ a : A, u ≠ pure a) ∧
      Nonempty (PointedPOmegaIso
        (boundedPart R).ultrafilterExtension (infEdges R).ultrafilterExtension
        (fun t : infDegreeNodes R ↦ pure t.1)
        (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
        (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) u x) ∧
      reachOmega (boundedPart R).ultrafilterExtension u = S}
  have hsub_le : Cardinal.lift.{u} #(Set.range Φ) ≤ Cardinal.lift.{u} #TargetSetU :=
    Cardinal.lift_le.{u}.mpr
      (Cardinal.mk_le_of_injective
        (f := fun S : Set.range Φ ↦
          (⟨S.1.1, by
            obtain ⟨v, hv⟩ := S.2
            rw [← hv]
            exact ⟨pushU v, hpushU_nonp v, hpushU_iso v, rfl⟩⟩ : TargetSetU))
        fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : TargetSetU → Set (Ultrafilter A)) h)))
  simpa using hcard_range.trans hsub_le

/-- Lemma 2.6(iii) (`lemma:26`): for each non-diagonal element `x : Language.Ultrapower D A`
over a `κ`-regular ultrafilter `D` (`ℵ₀ ≤ κ`), there are at least $2^\kappa$ non-diagonal elements
`y` with $\langle y \rangle_{S^*}^\omega \cong_P \langle x \rangle_{S^*}^\omega$ and pairwise
distinct $\omega$-balls $\langle y \rangle_{S^*}^\omega$. -/
theorem lemma_26_iii {A : Type u} {I : Type u} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    {D : Ultrafilter I} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hD : IsRegularUltrafilter D κ)
    (x : Language.Ultrapower D A) (hx_nondiag : ∀ a : A, x ≠ Language.Ultrapower.const D a) :
    (2 : Cardinal.{u}) ^ κ ≤
      Cardinal.lift.{u}
        #{S : Set (Language.Ultrapower D A) |
          ∃ y : Language.Ultrapower D A, (∀ a : A, y ≠ Language.Ultrapower.const D a) ∧
            Nonempty (PointedPOmegaIso
              (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
              (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1)
              (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
              (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) y x) ∧
            reachOmega (ultrapowerRel (boundedPart R) D) y = S} := by
  classical
  obtain ⟨i₀, _⟩ := Ultrafilter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ D)
  let S_orig := boundedPart R
  let P_orig := infEdges R
  let S_star := ultrapowerRel S_orig D
  let P_star := ultrapowerRel P_orig D
  let d_star : infDegreeNodes R → Language.Ultrapower D A :=
    fun t ↦ Language.Ultrapower.const D t.1
  have hS_star : IsBoundedWith S_star d :=
    (isBoundedWith_boundedPart hR).ultrapowerRel_isBoundedWith D
  let a := Quotient.out x
  have hA : Nonempty A := ⟨a i₀⟩
  have ha_eq : (a : Language.Ultrapower D A) = x := Quotient.out_eq x
  have ha_nondiag : ∀ c : A, (a : Language.Ultrapower D A) ≠ Language.Ultrapower.const D c := by
    rw [ha_eq]; exact hx_nondiag
  let x₀ : Language.Ultrapower D A := (a : Language.Ultrapower D A)
  let V : ℕ → Set A := fun n ↦
    {w : A | Nonempty (PointedPBallIso S_star P_star d_star S_orig P_orig Subtype.val n x₀ w) ∧
      ∀ t : infDegreeNodes R, w ≠ t.1}
  obtain ⟨hV_anti, hV_mem, hV_inf⟩ := exists_ballIso_sets_of_nondiag hR D a ha_nondiag
  have hV_anti_le : ∀ {m n : ℕ}, m ≤ n → V n ⊆ V m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hV_anti k).trans ih
  obtain ⟨fseq, hfseq_inj, hfseq_mem⟩ := exists_inj_mem_of_infinite V hV_inf
  let W : ℕ → Set A := fun m ↦ Set.range fun r : ℕ ↦ fseq (Nat.pair m r)
  have hW_sub : ∀ m : ℕ, W m ⊆ V m := by
    rintro m _ ⟨r, rfl⟩
    exact hV_anti_le (Nat.left_le_pair m r) (hfseq_mem (Nat.pair m r))
  have hW_inf : ∀ m : ℕ, (W m).Infinite := fun m ↦
    Set.infinite_range_of_injective fun r₁ r₂ h ↦
      (Nat.pair_eq_pair.mp (hfseq_inj h)).2
  have hW_disj : ∀ {m₁ m₂ : ℕ} {c : A}, c ∈ W m₁ → c ∈ W m₂ → m₁ = m₂ := by
    rintro m₁ m₂ _ ⟨r₁, rfl⟩ ⟨r₂, h⟩
    exact (Nat.pair_eq_pair.mp (hfseq_inj h)).1.symm
  obtain ⟨I', hI'_anti, hI'_mem, hI'_inter⟩ := hD.isAlephOneIncomplete hκ
  let J : ℕ → Set I := Nat.rec (I' 0 ∩ {i : I | a i ∈ V 0}) fun n prev ↦
    prev ∩ I' (n + 1) ∩ {i : I | a i ∈ V (n + 1)}
  have hJ_anti : ∀ n : ℕ, J (n + 1) ⊆ J n := fun n _ h ↦ h.1.1
  have hJ_anti_le : ∀ {m n : ℕ}, m ≤ n → J n ⊆ J m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact (hJ_anti k).trans ih
  have hJ_mem : ∀ n : ℕ, J n ∈ D := by
    intro n
    induction n with
    | zero => exact Filter.inter_mem (hI'_mem 0) (hV_mem 0)
    | succ n ih => exact Filter.inter_mem (Filter.inter_mem ih (hI'_mem (n + 1))) (hV_mem (n + 1))
  have hex_max : ∀ i : I, i ∈ J 0 → ∃ n : ℕ, i ∈ J n ∧ i ∉ J (n + 1) := by
    classical
    intro i hi0
    by_contra hnot
    push Not at hnot
    have hall : ∀ n : ℕ, i ∈ J n := fun n ↦ Nat.rec hi0 hnot n
    have hi_inter : i ∈ ⋂ n : ℕ, I' n := Set.mem_iInter.mpr fun n ↦ by
      cases n with
      | zero => exact (hall 0).1
      | succ n => exact (hall (n + 1)).1.2
    rw [hI'_inter] at hi_inter
    exact hi_inter
  let B : I → Set A := fun i ↦
    @dite _ (i ∈ J 0) (Classical.dec _) (fun h0 ↦ W (Classical.choose (hex_max i h0))) (fun _ ↦ W 0)
  have hB_inf : ∀ i : I, ℵ₀ ≤ #(B i) := fun i ↦ by
    dsimp [B]
    split_ifs with h0
    · exact Cardinal.infinite_iff.mp (hW_inf _).to_subtype
    · exact Cardinal.infinite_iff.mp (hW_inf 0).to_subtype
  have hprod_card := Cardinal.lift_le.mp (hD.card_ultraproduct_ge B hB_inf)
  let Cand := {y : Language.Ultrapower D A |
    ∃ b : I → A, (∀ i : I, b i ∈ B i) ∧ (b : Language.Ultrapower D A) = y}
  have hcand_props : ∀ y : Cand,
      (∀ c : A, y.1 ≠ Language.Ultrapower.const D c) ∧
      Nonempty (PointedPOmegaIso S_star P_star d_star S_star P_star d_star y.1 x) := by
    intro y
    obtain ⟨b, hbB, hyb⟩ := y.2
    have hyb' : (b : Language.Ultrapower D A) = y.1 := hyb
    classical
    have hb_V : ∀ n : ℕ, {i : I | b i ∈ V n} ∈ D := by
      intro n
      refine Filter.mem_of_superset (f := (D : Filter I)) (hJ_mem n) fun i hin ↦ ?_
      have hi0 : i ∈ J 0 := hJ_anti_le (Nat.zero_le n) hin
      have hbi : b i ∈ W (Classical.choose (hex_max i hi0)) := by
        have := hbB i; dsimp [B] at this; rwa [dite_eq_left hi0] at this
      have hle : n ≤ Classical.choose (hex_max i hi0) := by
        by_contra hlt
        push Not at hlt
        exact (Classical.choose_spec (hex_max i hi0)).2 (hJ_anti_le hlt hin)
      exact hV_anti_le hle (hW_sub _ hbi)
    have hball : ∀ n : ℕ,
        Nonempty (PointedPBallIso S_star P_star d_star S_star P_star d_star n x₀
          (b : Language.Ultrapower D A)) := by
      intro n
      let ψ := generalBallFormula S_star P_star d_star x₀ n (hS_star.finite_reachBall n x₀)
      have hlos_b : ∀ᶠ i : I in D,
          @Formula.Realize (decomposedLang (infDegreeNodes R)) A
            (structCirc R) (Fin 1) ψ ![b i] := by
        refine Filter.mem_of_superset (f := (D : Filter I)) (hb_V n) fun i hi ↦ ?_
        exact (realize_generalBallFormula_iff S_star P_star d_star x₀ n
          (hS_star.finite_reachBall n x₀) S_orig P_orig Subtype.val
          (fun t z ↦ ⟨fun h ↦ h.2 ⟨h.1, Or.inl t.2⟩, fun h ↦ h.2 ⟨h.1, Or.inr t.2⟩⟩)
          (b i) hi.2).mpr hi.1
      have hy_real : @Formula.Realize (decomposedLang (infDegreeNodes R)) (Language.Ultrapower D A)
          (structSharp R D) (Fin 1) ψ ![(b : Language.Ultrapower D A)] := by
        have hvec_b : (fun _ : Fin 1 ↦ (b : Language.Ultrapower D A)) =
            ![(b : Language.Ultrapower D A)] := by
          ext j; fin_cases j; rfl
        have hcast := (structSharp_realize_iff hA R D ψ (fun _ : Fin 1 ↦ b)).mpr
          (by
            refine hlos_b.mono fun i hi ↦ ?_
            have hvec_bi : (fun _ : Fin 1 ↦ b i) = ![b i] := by ext j; fin_cases j; rfl
            rwa [hvec_bi])
        rwa [hvec_b] at hcast
      have hy_ne : ∀ t : infDegreeNodes R,
          (b : Language.Ultrapower D A) ≠ Language.Ultrapower.const D t.1 := by
        intro t heq
        let _ : (decomposedLang (infDegreeNodes R)).Structure (Language.Ultrapower D A) :=
          structSharp R D
        obtain ⟨xs, hxs⟩ := BoundedFormula.realize_exs.mp hy_real
        have h1 := (BoundedFormula.realize_inf.mp hxs).1
        have h2 := (BoundedFormula.realize_inf.mp h1).1
        have h3 := (BoundedFormula.realize_inf.mp h2).2
        have h4 := BoundedFormula.realize_iInf.mp h3 (t, ⟨0, Nat.zero_lt_succ _⟩)
        exact (BoundedFormula.realize_not.mp h4) heq.symm
      exact (realize_generalBallFormula_iff S_star P_star d_star x₀ n
        (hS_star.finite_reachBall n x₀) S_star P_star d_star (structSharp_hd_iso R D)
        (b : Language.Ultrapower D A) hy_ne).mp hy_real
    obtain ⟨η⟩ := nonempty_pointedPOmegaIso_of_forall_ball
      (hS_star.finite_reachBall · x₀) hball
    have hη_x : Nonempty (PointedPOmegaIso S_star P_star d_star S_star P_star d_star
        (b : Language.Ultrapower D A) x) := by
      rw [← ha_eq]; exact ⟨η.symm⟩
    refine ⟨fun c ↦ ?_, by rw [← hyb']; exact hη_x⟩
    rw [← hyb']
    intro heq
    have hconst_mem : {i : I | b i = c} ∈ D := Quotient.exact' heq
    obtain ⟨i₀, hi₀_eq, hi₀_J⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst_mem (hJ_mem 0))
    let m₀ := Classical.choose (hex_max i₀ hi₀_J)
    have hc_W₀ : c ∈ W m₀ := by
      rw [← hi₀_eq]; have := hbB i₀; dsimp [B] at this; rwa [dite_eq_left hi₀_J] at this
    obtain ⟨i₁, hi₁_eq, hi₁_J⟩ :=
      Ultrafilter.nonempty_of_mem (Filter.inter_mem hconst_mem (hJ_mem (m₀ + 1)))
    have hi₁_J0 : i₁ ∈ J 0 := hJ_anti_le (Nat.zero_le (m₀ + 1)) hi₁_J
    have hc_W₁ : c ∈ W (Classical.choose (hex_max i₁ hi₁_J0)) := by
      rw [← hi₁_eq]; have := hbB i₁; dsimp [B] at this; rwa [dite_eq_left hi₁_J0] at this
    have hm_eq : Classical.choose (hex_max i₁ hi₁_J0) = m₀ := hW_disj hc_W₁ hc_W₀
    have hnot_mem := (Classical.choose_spec (hex_max i₁ hi₁_J0)).2
    rw [hm_eq] at hnot_mem
    exact hnot_mem hi₁_J
  let Ψ : Cand →
      {S : Set (Language.Ultrapower D A) |
        ∃ y : Language.Ultrapower D A, (∀ c : A, y ≠ Language.Ultrapower.const D c) ∧
          Nonempty (PointedPOmegaIso S_star P_star d_star S_star P_star d_star y x) ∧
          reachOmega S_star y = S} := fun y ↦
    ⟨reachOmega S_star y.1, ⟨y.1, (hcand_props y).1, (hcand_props y).2, rfl⟩⟩
  have hlt_pow : ℵ₀ < (2 : Cardinal.{u}) ^ κ :=
    lt_of_le_of_lt hκ (Cardinal.cantor κ)
  have hcard_range := card_image_ge_of_countable_fibers hlt_pow hprod_card Ψ fun S₀ ↦ by
    obtain ⟨y₀, _, _, hy₀⟩ := S₀.2
    have hinj_fib : Function.Injective (fun y : {y : Cand | Ψ y = S₀} ↦
        (⟨y.1.1, by
          have heq : reachOmega S_star y.1.1 = S₀.1 := congrArg Subtype.val y.2
          rw [hy₀, ← heq]
          exact mem_reachOmega_self S_star y.1.1⟩ : reachOmega S_star y₀)) := by
      intro y₁ y₂ h
      exact Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : reachOmega S_star y₀ → Language.Ultrapower D A) h))
    exact le_trans (Cardinal.mk_le_of_injective hinj_fib)
      (hS_star.countable_reachOmega y₀).le_aleph0
  let TargetSet := {S : Set (Language.Ultrapower D A) |
    ∃ y : Language.Ultrapower D A, (∀ a : A, y ≠ Language.Ultrapower.const D a) ∧
      Nonempty (PointedPOmegaIso
        (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
        (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1)
        (ultrapowerRel (boundedPart R) D) (ultrapowerRel (infEdges R) D)
        (fun t : infDegreeNodes R ↦ Language.Ultrapower.const D t.1) y x) ∧
      reachOmega (ultrapowerRel (boundedPart R) D) y = S}
  have hsub_le : Cardinal.lift.{u} #(Set.range Ψ) ≤ Cardinal.lift.{u} #TargetSet :=
    Cardinal.lift_le.{u}.mpr
      (Cardinal.mk_le_of_injective
        (f := fun S : Set.range Ψ ↦
          (⟨S.1.1, by
            obtain ⟨y, hy⟩ := S.2
            rw [← hy]
            exact ⟨y.1, (hcand_props y).1, (hcand_props y).2, rfl⟩⟩ : TargetSet))
        fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : TargetSet → Set (Language.Ultrapower D A)) h)))
  simpa using hcard_range.trans hsub_le

end Lemma26

end Papers.arxiv_2502_09451
