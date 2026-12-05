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

public import Papers.arxiv_2502_09451.CoherentDecomposition

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Neighborhood Formulas, Types, and Pointed Isomorphisms

Formalization of Section 2.2 (type definitions, realization equivalence, and König's lemma
for finite ball isomorphisms) of Zalán Molnár, *"Notes on ultrafilter extensions of almost
bounded structures"* (`arXiv:2502.09451`):
1. The $S$-road formulas $\psi_n$ (`roadFormula`) and ball-reachability characterization
   (`realize_ballFormula_iff`).
2. The ball-isomorphism formulas $\chi_n$ (`ballTypeFormula`) and complete neighborhood types
   $\mathrm{tp}(u)$ (`ballType`), proving that realizing $\chi_n$ characterizes
   `PointedPBallIso` at radius $n$ (`realize_ballTypeFormula_iff`) and realizing $\mathrm{tp}(u)$
   characterizes `PointedPOmegaIso` (`realize_ballType_iff_nonempty_pointedPOmegaIso`).
3. Sequential inverse-limit choice (`exists_compatible_of_finite_nonempty`) and isolation of
   infinite-degree constants in `structFlat` and `structSharp` (`structFlat_hd_iso`,
   `structSharp_hd_iso`).
-/


@[expose] public section

namespace Papers.arxiv_2502_09451

universe u

open Filter FirstOrder FirstOrder.Language

/-! ### Neighborhood Formulas $\psi_n$, $\chi_n$, and Types $\mathrm{tp}(u)$ -/

section NeighborhoodFormulas

/-- Atomic $S$-edge formula $S(t_1, t_2) \sqcup S(t_2, t_1)$ in `decomposedLang IInf`. -/
def symmSEdgeFormula (IInf : Type u) {α : Type*} {n : ℕ}
    (t₁ t₂ : (decomposedLang IInf).Term (α ⊕ Fin n)) :
    (decomposedLang IInf).BoundedFormula α n :=
  BoundedFormula.rel (decomposedSRel IInf) ![t₁, t₂] ⊔
    BoundedFormula.rel (decomposedSRel IInf) ![t₂, t₁]

/-- The $S$-road formula $\psi_n(y_0, y_n)$ in `decomposedLang IInf` asserting the existence of
an $n$-step $S$-road of pairwise distinct vertices from $y_0$ to $y_n$. -/
noncomputable def roadFormula (IInf : Type u) : ℕ → (decomposedLang IInf).BoundedFormula (Fin 2) 0
  | 0 => BoundedFormula.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))
  | 1 =>
      ∼(BoundedFormula.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))) ⊓
        symmSEdgeFormula IInf (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))
  | m + 2 =>
      let body : (decomposedLang IInf).BoundedFormula (Fin 2) (m + 1) :=
        (BoundedFormula.iInf fun i : Fin (m + 1) ↦
          ∼(BoundedFormula.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inr i))) ⊓
          ∼(BoundedFormula.equal (Term.var (Sum.inl 1)) (Term.var (Sum.inr i)))) ⊓
        ∼(BoundedFormula.equal (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))) ⊓
        (BoundedFormula.iInf fun p : Fin (m + 1) × Fin (m + 1) ↦
          if p.1 < p.2 then
            ∼(BoundedFormula.equal (Term.var (Sum.inr p.1)) (Term.var (Sum.inr p.2)))
          else ⊤) ⊓
        symmSEdgeFormula IInf (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)) ⊓
        (BoundedFormula.iInf fun i : Fin m ↦
          symmSEdgeFormula IInf (Term.var (Sum.inr i.castSucc)) (Term.var (Sum.inr i.succ))) ⊓
        symmSEdgeFormula IInf (Term.var (Sum.inr (Fin.last m))) (Term.var (Sum.inl 1))
      BoundedFormula.exs body

private lemma exists_distinct_chain_of_reachIn {M : Type*} {S : SetRel M M} :
    ∀ {n : ℕ} {a b : M}, ReachIn S n a b →
      ∃ (m : ℕ) (f : Fin (m + 1) → M),
        m ≤ n ∧ f 0 = a ∧ f (Fin.last m) = b ∧ Function.Injective f ∧
          ∀ i : Fin m, (f i.castSucc, f i.succ) ∈ SymmRel S
  | 0, a, b, hab => by
    obtain rfl : a = b := hab
    exact ⟨0, fun _ ↦ a, le_rfl, rfl, rfl,
      fun i j _ ↦ Fin.ext (by omega), fun i ↦ Fin.elim0 i⟩
  | n + 1, a, b, hab => by
    rcases hab with h | ⟨z, haz, hzb⟩
    · obtain ⟨m, f, hm, h0, hlast, hinj, hadj⟩ := exists_distinct_chain_of_reachIn h
      exact ⟨m, f, Nat.le_succ_of_le hm, h0, hlast, hinj, hadj⟩
    · obtain ⟨m, f, hm, h0, hlast, hinj, hadj⟩ := exists_distinct_chain_of_reachIn haz
      by_cases hmem : b ∈ Set.range f
      · obtain ⟨k, rfl⟩ := hmem
        let g : Fin (k.1 + 1) → M := fun i ↦
          f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ (Nat.le_of_lt_succ k.2))⟩
        refine ⟨k.1, g,
          Nat.le_trans (Nat.le_of_lt_succ k.2) (Nat.le_succ_of_le hm), h0, rfl, ?_, ?_⟩
        · intro i j hij
          have hfin : (⟨i.1, Nat.lt_of_lt_of_le i.2
              (Nat.succ_le_succ (Nat.le_of_lt_succ k.2))⟩ : Fin (m + 1)) =
              ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ (Nat.le_of_lt_succ k.2))⟩ :=
            hinj hij
          exact Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hfin)
        · intro i
          exact hadj ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt_succ k.2)⟩
      · let g : Fin (m + 2) → M := Fin.snoc f b
        refine ⟨m + 1, g, Nat.succ_le_succ hm, ?_, by simp [g], ?_, ?_⟩
        · simpa [g] using h0
        · intro i j hij
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => rfl
            | cast j' =>
              exfalso; apply hmem; refine ⟨j', ?_⟩
              have h2 : g j'.castSucc = g (Fin.last (m + 1)) := hij.symm
              simp only [g, Fin.snoc_castSucc, Fin.snoc_last] at h2
              exact h2
          | cast i' =>
            induction j using Fin.lastCases with
            | last =>
              exfalso; apply hmem; refine ⟨i', ?_⟩
              have h2 : g i'.castSucc = g (Fin.last (m + 1)) := hij
              simp only [g, Fin.snoc_castSucc, Fin.snoc_last] at h2
              exact h2
            | cast j' =>
              have h2 : g i'.castSucc = g j'.castSucc := hij
              simp only [g, Fin.snoc_castSucc] at h2
              exact congrArg Fin.castSucc (hinj h2)
        · intro i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · change (g (Fin.last m).castSucc, g (Fin.last (m + 1))) ∈ SymmRel S
            simp only [g, Fin.snoc_castSucc, Fin.snoc_last]
            rw [hlast]; exact hzb
          · change (g i'.castSucc.castSucc, g i'.succ.castSucc) ∈ SymmRel S
            simp only [g, Fin.snoc_castSucc]
            exact hadj i'

private lemma reachIn_of_distinct_chain {M : Type*} {S : SetRel M M} :
    ∀ {m : ℕ} (f : Fin (m + 1) → M),
      (∀ i : Fin m, (f i.castSucc, f i.succ) ∈ SymmRel S) →
        ReachIn S m (f 0) (f (Fin.last m))
  | 0, _, _ => by simp
  | m + 1, f, hadj => by
    let f' : Fin (m + 1) → M := fun i ↦ f i.castSucc
    have ih := reachIn_of_distinct_chain f' (fun i ↦ hadj i.castSucc)
    exact Or.inr ⟨f (Fin.last m).castSucc, ih, hadj (Fin.last m)⟩

/-- Disjunction of $\psi_m(y_0, y_n)$ for $m \le n$ characterizes `ReachIn S n a b`. -/
theorem realize_ballFormula_iff {IInf : Type u} {M : Type*} (S P : SetRel M M) (d : IInf → M)
    (n : ℕ) (a b : M) :
    @Formula.Realize (decomposedLang IInf) M (mkDecomposedStructure S P d) (Fin 2)
        (BoundedFormula.iSup fun m : Fin (n + 1) ↦ roadFormula IInf m.1) ![a, b] ↔
      ReachIn S n a b := by
  let _ : (decomposedLang IInf).Structure M := mkDecomposedStructure S P d
  change Formula.Realize
    (BoundedFormula.iSup fun m : Fin (n + 1) ↦ roadFormula IInf m.1) ![a, b] ↔ _
  simp only [Formula.Realize, BoundedFormula.realize_iSup]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨m, hmn⟩, hm⟩
    refine reachIn_mono (Nat.lt_succ_iff.mp hmn) ?_
    cases m with
    | zero =>
      dsimp only [roadFormula, BoundedFormula.Realize] at hm
      exact hm
    | succ k =>
      cases k with
      | zero =>
        simp only [roadFormula, BoundedFormula.realize_inf, symmSEdgeFormula,
          BoundedFormula.realize_sup] at hm
        dsimp only [BoundedFormula.Realize] at hm
        simp only [mkDecomposedStructure_S, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Term.realize_var] at hm
        exact reachIn_one_iff.mpr (Or.inr hm.2)
      | succ l =>
        change Formula.Realize (roadFormula IInf (l + 2)) ![a, b] at hm
        dsimp only [roadFormula] at hm
        rw [BoundedFormula.realize_exs] at hm
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
          BoundedFormula.realize_not, symmSEdgeFormula, BoundedFormula.realize_sup] at hm
        dsimp only [BoundedFormula.Realize] at hm
        simp only [mkDecomposedStructure_S, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Term.realize_var] at hm
        obtain ⟨xs, ⟨⟨⟨⟨⟨_, _⟩, _⟩, h0x⟩, hxx⟩, hx1⟩⟩ := hm
        let g : Fin (l + 3) → M := Fin.cons a (Fin.snoc xs b)
        have hg : ∀ i : Fin (l + 2), (g i.castSucc, g i.succ) ∈ SymmRel S := by
          intro i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · exact h0x
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
            · dsimp only [g]
              rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
              change (xs (Fin.last l), (Fin.snoc xs b : Fin (l + 2) → M) (Fin.last (l + 1))) ∈
                SymmRel S
              rw [Fin.snoc_last]
              exact hx1
            · dsimp only [g]
              rw [Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
              change (xs j'.castSucc, (Fin.snoc xs b : Fin (l + 2) → M) j'.succ.castSucc) ∈
                SymmRel S
              rw [Fin.snoc_castSucc]
              exact hxx j'
        simpa [g] using reachIn_of_distinct_chain g hg
  · intro hab
    obtain ⟨m, f, hmn, h0, hlast, hinj, hadj⟩ := exists_distinct_chain_of_reachIn hab
    refine ⟨⟨m, Nat.lt_succ_of_le hmn⟩, ?_⟩
    cases m with
    | zero =>
      dsimp only [roadFormula, BoundedFormula.Realize]
      rw [← h0, ← hlast]; rfl
    | succ k =>
      cases k with
      | zero =>
        simp only [roadFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
          symmSEdgeFormula, BoundedFormula.realize_sup]
        dsimp only [BoundedFormula.Realize]
        simp only [mkDecomposedStructure_S, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Term.realize_var]
        refine ⟨fun heq ↦ ?_, ?_⟩
        · rw [← h0, ← hlast] at heq
          have h01 : (0 : Fin 2) = 1 := hinj heq
          omega
        · rw [← h0, ← hlast]
          exact hadj 0
      | succ l =>
        change Formula.Realize (roadFormula IInf (l + 2)) ![a, b]
        dsimp only [roadFormula]
        rw [BoundedFormula.realize_exs]
        simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf,
          BoundedFormula.realize_not, symmSEdgeFormula, BoundedFormula.realize_sup]
        dsimp only [BoundedFormula.Realize]
        simp only [mkDecomposedStructure_S, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Term.realize_var]
        refine ⟨fun i : Fin (l + 1) ↦ f i.succ.castSucc, ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · intro i
          refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
          · rw [← h0] at heq
            have h0i : (0 : Fin (l + 3)) = i.succ.castSucc := hinj heq
            exact Fin.succ_ne_zero i (Fin.castSucc_injective _ h0i.symm)
          · rw [← hlast] at heq
            have hli : Fin.last (l + 2) = i.succ.castSucc := hinj heq
            have hval := congrArg Fin.val hli
            simp at hval; omega
        · intro heq
          rw [← h0, ← hlast] at heq
          have h0l : (0 : Fin (l + 3)) = Fin.last (l + 2) := hinj heq
          have hval := congrArg Fin.val h0l
          simp at hval
        · intro p
          split_ifs with hlt
          · intro heq
            have hp := hinj heq
            have hval := congrArg Fin.val hp
            simp only [Fin.val_castSucc, Fin.val_succ] at hval
            omega
          · intro hfalse; exact hfalse
        · rw [← h0]; exact hadj 0
        · intro i; exact hadj ⟨i.1 + 1, by omega⟩
        · rw [← hlast]; exact hadj (Fin.last (l + 1))

lemma ball_ncard_pos {A : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) (u : Ultrafilter A) (n : ℕ) :
    0 < (reachBall (boundedPart R).ultrafilterExtension n u).ncard :=
  (Set.ncard_pos ((isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall
    n u)).mpr ⟨u, mem_reachBall_self _ n u⟩

/-- Enumerate the finite ball `reachBall S_ue n u` with `0 ↦ u` when `hR` is almost bounded. -/
noncomputable def ballEnum {A : Type*} {R : SetRel A A} {d : ℕ} (hR : IsAlmostBoundedWith R d)
    (u : Ultrafilter A) (n : ℕ) :
    Fin ((reachBall (boundedPart R).ultrafilterExtension n u).ncard) ≃
      reachBall (boundedPart R).ultrafilterExtension n u :=
  let hfin := (isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall n u
  let e := hfin.equivFin
  let i₀ : Fin (reachBall (boundedPart R).ultrafilterExtension n u).ncard :=
    e ⟨u, mem_reachBall_self _ n u⟩
  (Equiv.swap i₀ ⟨0, ball_ncard_pos hR u n⟩).trans e.symm

lemma ballEnum_zero {A : Type*} {R : SetRel A A} {d : ℕ} (hR : IsAlmostBoundedWith R d)
    (u : Ultrafilter A) (n : ℕ) :
    (ballEnum hR u n ⟨0, ball_ncard_pos hR u n⟩ : Ultrafilter A) = u := by
  dsimp [ballEnum]
  simp only [Equiv.swap_apply_right]
  exact congrArg Subtype.val (Equiv.symm_apply_apply _ _)

/-- The neighborhood formula $\chi_n(x_0)$ in `decomposedLang (infDegreeNodes R)` encoding the
complete $P$-isomorphism diagram of $\langle u \rangle_{S^{\mathrm{ue}}}^n$. -/
noncomputable def ballTypeFormula {A : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] (u : Ultrafilter A) (n : ℕ) :
    (decomposedLang (infDegreeNodes R)).Formula (Fin 1) := by
  classical
  let IInf := infDegreeNodes R
  let S_ue := (boundedPart R).ultrafilterExtension
  let P_ue := (infEdges R).ultrafilterExtension
  let k := (reachBall S_ue n u).ncard
  let m := k - 1
  have hmk : m + 1 = k := Nat.sub_add_cancel (ball_ncard_pos hR u n)
  let e : Fin (m + 1) ≃ reachBall S_ue n u :=
    (finCongr hmk).trans (ballEnum hR u n)
  let termOf : Fin (m + 1) → (decomposedLang IInf).Term (Fin 1 ⊕ Fin m) := fun i ↦
    if h0 : i.1 = 0 then Term.var (Sum.inl 0)
    else Term.var (Sum.inr ⟨i.1 - 1, by omega⟩)
  let sDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : Fin (m + 1) × Fin (m + 1) ↦
      if ((e p.1).1, (e p.2).1) ∈ S_ue then
        BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2]
      else ∼(BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2])
  let pLeftDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : IInf × Fin (m + 1) ↦
      if (pure p.1.1, (e p.2).1) ∈ P_ue then
        BoundedFormula.rel (decomposedPRel IInf)
          ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2]
      else ∼(BoundedFormula.rel (decomposedPRel IInf)
          ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2])
  let pRightDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
    BoundedFormula.iInf fun p : Fin (m + 1) × IInf ↦
      if ((e p.1).1, pure p.2.1) ∈ P_ue then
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

/-- Definitional expansion of `ballTypeFormula`. -/
theorem ballTypeFormula_def {A : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] (u : Ultrafilter A) (n : ℕ) :
    ballTypeFormula hR u n = by
      classical
      let IInf := infDegreeNodes R
      let S_ue := (boundedPart R).ultrafilterExtension
      let P_ue := (infEdges R).ultrafilterExtension
      let k := (reachBall S_ue n u).ncard
      let m := k - 1
      have hmk : m + 1 = k := Nat.sub_add_cancel (ball_ncard_pos hR u n)
      let e : Fin (m + 1) ≃ reachBall S_ue n u :=
        (finCongr hmk).trans (ballEnum hR u n)
      let termOf : Fin (m + 1) → (decomposedLang IInf).Term (Fin 1 ⊕ Fin m) := fun i ↦
        if h0 : i.1 = 0 then Term.var (Sum.inl 0)
        else Term.var (Sum.inr ⟨i.1 - 1, by omega⟩)
      let sDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : Fin (m + 1) × Fin (m + 1) ↦
          if ((e p.1).1, (e p.2).1) ∈ S_ue then
            BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2]
          else ∼(BoundedFormula.rel (decomposedSRel IInf) ![termOf p.1, termOf p.2])
      let pLeftDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : IInf × Fin (m + 1) ↦
          if (pure p.1.1, (e p.2).1) ∈ P_ue then
            BoundedFormula.rel (decomposedPRel IInf)
              ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2]
          else ∼(BoundedFormula.rel (decomposedPRel IInf)
              ![Term.func (l := 0) (decomposedConst p.1) Fin.elim0, termOf p.2])
      let pRightDiag : (decomposedLang IInf).BoundedFormula (Fin 1) m :=
        BoundedFormula.iInf fun p : Fin (m + 1) × IInf ↦
          if ((e p.1).1, pure p.2.1) ∈ P_ue then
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

/-- Realizing `ballTypeFormula hR u n` at `a` in any decomposed structure where `d_M` is isolated
from `S_M` and `a ≠ d_M t` characterizes `Nonempty (PointedPBallIso ... n u a)`. -/
theorem realize_ballTypeFormula_iff {A M : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (n : ℕ) (S_M P_M : SetRel M M) (d_M : infDegreeNodes R → M)
    (hd_iso : ∀ (t : infDegreeNodes R) (y : M), (d_M t, y) ∉ S_M ∧ (y, d_M t) ∉ S_M)
    (u : Ultrafilter A) (a : M) (ha_ne_d : ∀ t : infDegreeNodes R, a ≠ d_M t) :
    @Formula.Realize (decomposedLang (infDegreeNodes R)) M
        (mkDecomposedStructure S_M P_M d_M) (Fin 1) (ballTypeFormula hR u n) ![a] ↔
      Nonempty (PointedPBallIso (boundedPart R).ultrafilterExtension
        (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1)
        S_M P_M d_M n u a) := by
  classical
  let _ : (decomposedLang (infDegreeNodes R)).Structure M := mkDecomposedStructure S_M P_M d_M
  let IInf := infDegreeNodes R
  let S_ue := (boundedPart R).ultrafilterExtension
  let P_ue := (infEdges R).ultrafilterExtension
  let k := (reachBall S_ue n u).ncard
  let m := k - 1
  have hk_pos : 0 < k := ball_ncard_pos hR u n
  have hmk : m + 1 = k := Nat.sub_add_cancel hk_pos
  let e : Fin (m + 1) ≃ reachBall S_ue n u :=
    (finCongr hmk).trans (ballEnum hR u n)
  have he0 : (e 0 : Ultrafilter A) = u := ballEnum_zero hR u n
  let evalTerm : (Fin m → M) → Fin (m + 1) → M := fun xs i ↦
    if h0 : i.1 = 0 then a
    else xs ⟨i.1 - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h0) i.2⟩
  have hrealize_iff : Formula.Realize (ballTypeFormula hR u n) ![a] ↔
      ∃ xs : Fin m → M,
        (∀ i j : Fin (m + 1), (evalTerm xs i, evalTerm xs j) ∈ S_M ↔ ((e i).1, (e j).1) ∈ S_ue) ∧
        (∀ (t : IInf) (i : Fin (m + 1)),
          (d_M t, evalTerm xs i) ∈ P_M ↔ (pure t.1, (e i).1) ∈ P_ue) ∧
        (∀ (i : Fin (m + 1)) (t : IInf),
          (evalTerm xs i, d_M t) ∈ P_M ↔ ((e i).1, pure t.1) ∈ P_ue) ∧
        (∀ (t : IInf) (i : Fin (m + 1)), d_M t ≠ evalTerm xs i) ∧
        Function.Injective (evalTerm xs) ∧
        (∀ y : M, ReachIn S_M n a y → ∃ i : Fin (m + 1), y = evalTerm xs i) := by
    unfold ballTypeFormula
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
        by_cases hmem : ((e i).1, (e j).1) ∈ S_ue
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
        by_cases hmem : (pure t.1, (e i).1) ∈ P_ue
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
        by_cases hmem : ((e i).1, pure t.1) ∈ P_ue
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
        by_cases hmem : ((e i).1, (e j).1) ∈ S_ue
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
        by_cases hmem : (pure t.1, (e i).1) ∈ P_ue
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
        by_cases hmem : ((e i).1, pure t.1) ∈ P_ue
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
      have hreach_impl : ∀ {r : ℕ} {z : Ultrafilter A}, r ≤ n → ReachIn S_ue r u z →
          ∀ j : Fin (m + 1), (e j).1 = z → ReachIn S_M r a (evalTerm xs j) := by
        intro r
        induction r with
        | zero =>
          intro z _ hz j hj
          obtain rfl : u = z := hz
          have hj0 : j = 0 := e.injective (Subtype.ext (hj.trans he0.symm))
          subst hj0
          simp [evalTerm]
        | succ r ih =>
          intro z hrn hz j hj
          rcases hz with hr | ⟨w, hw, hwz⟩
          · exact reachIn_mono (Nat.le_succ r) (ih (Nat.le_of_succ_le hrn) hr j hj)
          · have hw_ball : w ∈ reachBall S_ue n u :=
              reachIn_mono (Nat.le_of_succ_le hrn) hw
            obtain ⟨jw, hjw⟩ := e.surjective ⟨w, hw_ball⟩
            have hjw_val : (e jw).1 = w := congrArg Subtype.val hjw
            refine Or.inr ⟨evalTerm xs jw, ih (Nat.le_of_succ_le hrn) hw jw hjw_val, ?_⟩
            rcases hwz with hfwd | hbwd
            · left; exact (hS jw j).mpr (by simpa [hjw_val, hj] using hfwd)
            · right; exact (hS j jw).mpr (by simpa [hjw_val, hj] using hbwd)
      exact hreach_impl le_rfl (e i).2 i rfl
    let g : reachBall S_ue n u → reachBall S_M n a := fun v ↦
      ⟨evalTerm xs (e.symm v), hmem_ball (e.symm v)⟩
    have hg_inj : Function.Injective g := fun v₁ v₂ h ↦
      e.symm.injective (hinj (congrArg Subtype.val h))
    have hg_surj : Function.Surjective g := by
      rintro ⟨y, hy⟩
      obtain ⟨i, rfl⟩ := hclose y hy
      exact ⟨e i, Subtype.ext (by simp [g])⟩
    let equiv : reachBall S_ue n u ≃ reachBall S_M n a := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
    refine ⟨{
      toBallIso := {
        toEquiv := equiv
        map_root := by
          ext
          have h0 : e.symm ⟨u, mem_reachBall_self _ n u⟩ = 0 :=
            e.symm_apply_eq.mpr (Subtype.ext he0.symm)
          simp [equiv, g, h0, evalTerm]
        map_rel_iff' := fun v₁ v₂ ↦ by
          change (evalTerm xs (e.symm v₁), evalTerm xs (e.symm v₂)) ∈ S_M ↔ (v₁.1, v₂.1) ∈ S_ue
          rw [hS (e.symm v₁) (e.symm v₂), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      }
      map_left_rel_iff' := fun v t ↦ by
        change (evalTerm xs (e.symm v), d_M t) ∈ P_M ↔ (v.1, pure t.1) ∈ P_ue
        rw [hPR (e.symm v) t, Equiv.apply_symm_apply]
      map_right_rel_iff' := fun t v ↦ by
        change (d_M t, evalTerm xs (e.symm v)) ∈ P_M ↔ (pure t.1, v.1) ∈ P_ue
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
        have he0' : e 0 = ⟨u, mem_reachBall_self _ n u⟩ := Subtype.ext he0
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

/-- The complete neighborhood 1-type $\mathrm{tp}(u) = \{\chi_n(x) : n \in \omega\}$ of `u`. -/
noncomputable def ballType {A : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)] (u : Ultrafilter A) :
    Set ((decomposedLang (infDegreeNodes R)).Formula (Fin 1)) :=
  Set.range (ballTypeFormula hR u)

private def towerProj {F : ℕ → Type*} (res : ∀ n : ℕ, F (n + 1) → F n) :
    ∀ {m n : ℕ}, m ≤ n → F n → F m
  | _, 0, hmn, x => (Nat.eq_zero_of_le_zero hmn) ▸ x
  | m, n + 1, hmn, x =>
    if h : m = n + 1 then h ▸ x
    else towerProj res (Nat.le_of_lt_succ (lt_of_le_of_ne hmn h)) (res n x)

private lemma towerProj_self {F : ℕ → Type*} (res : ∀ n : ℕ, F (n + 1) → F n)
    (n : ℕ) (x : F n) : towerProj res le_rfl x = x := by
  cases n with
  | zero => rfl
  | succ n => simp [towerProj]

private lemma towerProj_succ {F : ℕ → Type*} (res : ∀ n : ℕ, F (n + 1) → F n)
    {m n : ℕ} (hmn : m ≤ n) (x : F (n + 1)) :
    towerProj res (Nat.le_succ_of_le hmn) x = towerProj res hmn (res n x) := by
  have hne : m ≠ n + 1 := by omega
  simp [towerProj, dite_eq_right hne]

private lemma towerProj_trans {F : ℕ → Type*} (res : ∀ n : ℕ, F (n + 1) → F n)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (z : F c) :
    towerProj res hab (towerProj res hbc z) = towerProj res (le_trans hab hbc) z := by
  induction hbc with
  | refl => rw [towerProj_self]
  | @step k hk ih =>
    rw [towerProj_succ res hk z, towerProj_succ res (le_trans hab hk) z, ih]

/-- Sequential inverse-limit choice (König's lemma) for a tower of finite nonempty types. -/
theorem exists_compatible_of_finite_nonempty {F : ℕ → Type*}
    (hfin : ∀ n : ℕ, Finite (F n)) (hne : ∀ n : ℕ, Nonempty (F n))
    (res : ∀ n : ℕ, F (n + 1) → F n) :
    ∃ f : ∀ n : ℕ, F n, ∀ n : ℕ, res n (f (n + 1)) = f n := by
  classical
  let good : ∀ n : ℕ, F n → Prop := fun n x ↦
    ∀ m : ℕ, ∀ hnm : n ≤ m, ∃ y : F m, towerProj res hnm y = x
  have hgood_zero : ∃ x : F 0, good 0 x := by
    have _ : Fintype (F 0) := Fintype.ofFinite (F 0)
    by_contra hnot
    have hnot' : ∀ x : F 0, ∃ m : ℕ, ∃ h0m : 0 ≤ m, ∀ y : F m, towerProj res h0m y ≠ x := by
      intro x
      by_contra hall
      exact hnot ⟨x, fun m h0m ↦ by
        by_contra hnone
        exact hall ⟨m, h0m, fun y hy ↦ hnone ⟨y, hy⟩⟩⟩
    choose m hm using hnot'
    let M : ℕ := Finset.univ.sup m
    obtain ⟨yM⟩ := hne M
    let x₀ : F 0 := towerProj res (Nat.zero_le M) yM
    have hle : m x₀ ≤ M := Finset.le_sup (Finset.mem_univ x₀)
    obtain ⟨h0m, hm'⟩ := hm x₀
    exact hm' (towerProj res hle yM) (towerProj_trans res h0m hle yM)
  have hgood_step : ∀ (n : ℕ) (x : F n), good n x →
      ∃ x' : F (n + 1), good (n + 1) x' ∧ res n x' = x := by
    intro n x hx
    have _ : Fintype (F (n + 1)) := Fintype.ofFinite (F (n + 1))
    by_contra hnot
    let S : Finset (F (n + 1)) := Finset.univ.filter fun x' ↦ res n x' = x
    have hbad : ∀ x' : F (n + 1), res n x' = x →
        ∃ m : ℕ, ∃ h : n + 1 ≤ m, ∀ y : F m, towerProj res h y ≠ x' := by
      intro x' hres
      by_contra hall
      exact hnot ⟨x', fun m hnm ↦ by
        by_contra hnone
        exact hall ⟨m, hnm, fun y hy ↦ hnone ⟨y, hy⟩⟩, hres⟩
    let mFn : F (n + 1) → ℕ := fun x' ↦
      if h : res n x' = x then Classical.choose (hbad x' h) else 0
    let M : ℕ := max n (S.sup mFn)
    obtain ⟨y, hy⟩ := hx (M + 1) (by omega)
    let x' : F (n + 1) := towerProj res (by omega : n + 1 ≤ M + 1) y
    have hres_x' : res n x' = x := by
      have h1 : res n x' = towerProj res (Nat.le_succ n) x' := by
        rw [towerProj_succ res le_rfl x', towerProj_self]
      rw [h1]
      dsimp [x']
      rw [towerProj_trans res (Nat.le_succ n) (by omega : n + 1 ≤ M + 1) y]
      exact hy
    have hx'S : x' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hres_x'⟩
    have hm_spec := Classical.choose_spec (hbad x' hres_x')
    have hm_eq : mFn x' = Classical.choose (hbad x' hres_x') := dite_eq_left hres_x'
    have hsup_le : Classical.choose (hbad x' hres_x') ≤ S.sup mFn := by
      rw [← hm_eq]
      exact Finset.le_sup hx'S
    have hle : Classical.choose (hbad x' hres_x') ≤ M + 1 := by omega
    exact hm_spec.2 (towerProj res hle y) (towerProj_trans res hm_spec.1 hle y)
  let seq : ∀ n : ℕ, {x : F n // good n x} :=
    Nat.rec ⟨Classical.choose hgood_zero, Classical.choose_spec hgood_zero⟩ fun n prev ↦
      ⟨Classical.choose (hgood_step n prev.1 prev.2),
       (Classical.choose_spec (hgood_step n prev.1 prev.2)).1⟩
  refine ⟨fun n ↦ (seq n).1, fun n ↦ ?_⟩
  exact (Classical.choose_spec (hgood_step n (seq n).1 (seq n).2)).2

private lemma finite_pointedPBallIso {W₁ W₂ IInf : Type*}
    {S₁ P₁ : SetRel W₁ W₁} {d₁ : IInf → W₁}
    {S₂ P₂ : SetRel W₂ W₂} {d₂ : IInf → W₂}
    {n : ℕ} {w₁ : W₁} {w₂ : W₂}
    (hfin₁ : (reachBall S₁ n w₁).Finite) (hfin₂ : (reachBall S₂ n w₂).Finite) :
    Finite (PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂) := by
  have _ : Fintype (reachBall S₁ n w₁) := hfin₁.fintype
  have _ : Fintype (reachBall S₂ n w₂) := hfin₂.fintype
  exact Finite.of_injective
    (fun f : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂ ↦
      (f.toBallIso.toEquiv : reachBall S₁ n w₁ → reachBall S₂ n w₂))
    (fun _ _ h ↦ PointedPBallIso.ext fun x ↦ Subtype.ext (congrArg Subtype.val (congrFun h x)))

private noncomputable def glueOmegaMap {W₁ W₂ IInf : Type*}
    {S₁ P₁ : SetRel W₁ W₁} {d₁ : IInf → W₁}
    {S₂ P₂ : SetRel W₂ W₂} {d₂ : IInf → W₂}
    {w₁ : W₁} {w₂ : W₂}
    (fseq : ∀ n : ℕ, PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂)
    (x : reachOmega S₁ w₁) : reachOmega S₂ w₂ :=
  let exN : ∃ n : ℕ, x.1 ∈ reachBall S₁ n w₁ := Set.mem_iUnion.mp x.2
  let n := Classical.choose exN
  let hn : x.1 ∈ reachBall S₁ n w₁ := Classical.choose_spec exN
  ⟨(fseq n ⟨x.1, hn⟩ : W₂), reachBall_subset_reachOmega S₂ n w₂ (fseq n ⟨x.1, hn⟩).2⟩

private lemma glueOmegaMap_eval {W₁ W₂ IInf : Type*}
    {S₁ P₁ : SetRel W₁ W₁} {d₁ : IInf → W₁}
    {S₂ P₂ : SetRel W₂ W₂} {d₂ : IInf → W₂}
    {w₁ : W₁} {w₂ : W₂}
    (fseq : ∀ n : ℕ, PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ n w₁ w₂)
    (hcompat : ∀ n : ℕ, (fseq (n + 1)).restrict (Nat.le_succ n) = fseq n)
    (n : ℕ) (x : reachBall S₁ n w₁) :
    (glueOmegaMap fseq ⟨x.1, reachBall_subset_reachOmega S₁ n w₁ x.2⟩ : W₂) =
      (fseq n x : W₂) := by
  have hcompat_le : ∀ {a b : ℕ} (hab : a ≤ b) (z : reachBall S₁ a w₁),
      (fseq b ⟨z.1, reachBall_mono hab w₁ z.2⟩ : W₂) = (fseq a z : W₂) := by
    intro a b hab
    induction hab with
    | refl => intro z; rfl
    | @step k hk ih =>
      intro z
      have hstep : ((fseq (k + 1)).restrict (Nat.le_succ k)
          ⟨z.1, reachBall_mono hk w₁ z.2⟩ : W₂) =
          (fseq k ⟨z.1, reachBall_mono hk w₁ z.2⟩ : W₂) :=
        congrArg (fun g : PointedPBallIso S₁ P₁ d₁ S₂ P₂ d₂ k w₁ w₂ ↦
          (g.toBallIso ⟨z.1, reachBall_mono hk w₁ z.2⟩ : W₂)) (hcompat k)
      exact hstep.trans (ih z)
  let x' : reachOmega S₁ w₁ := ⟨x.1, reachBall_subset_reachOmega S₁ n w₁ x.2⟩
  let exN : ∃ m : ℕ, x'.1 ∈ reachBall S₁ m w₁ := Set.mem_iUnion.mp x'.2
  let m := Classical.choose exN
  have hxm : x.1 ∈ reachBall S₁ m w₁ := Classical.choose_spec exN
  change (fseq m ⟨x.1, hxm⟩ : W₂) = (fseq n x : W₂)
  rcases le_total m n with hmn | hnm
  · exact (hcompat_le hmn ⟨x.1, hxm⟩).symm
  · exact hcompat_le hnm x

/-- Realizing all formulas in `ballType hR u` at `a` characterizes
`Nonempty (PointedPOmegaIso ...)`. -/
theorem realize_ballType_iff_nonempty_pointedPOmegaIso {A M : Type*} {R : SetRel A A} {d : ℕ}
    (hR : IsAlmostBoundedWith R d) [Finite (infDegreeNodes R)]
    (S_M P_M : SetRel M M) (d_M : infDegreeNodes R → M)
    (hd_iso : ∀ (t : infDegreeNodes R) (y : M), (d_M t, y) ∉ S_M ∧ (y, d_M t) ∉ S_M)
    (u : Ultrafilter A) (a : M) (ha_ne_d : ∀ t : infDegreeNodes R, a ≠ d_M t) :
    (∀ φ ∈ ballType hR u,
      @Formula.Realize (decomposedLang (infDegreeNodes R)) M
        (mkDecomposedStructure S_M P_M d_M) (Fin 1) φ ![a]) ↔
      Nonempty (PointedPOmegaIso (boundedPart R).ultrafilterExtension
        (infEdges R).ultrafilterExtension (fun t : infDegreeNodes R ↦ pure t.1)
        S_M P_M d_M u a) := by
  let S_ue := (boundedPart R).ultrafilterExtension
  let P_ue := (infEdges R).ultrafilterExtension
  refine ⟨fun hall ↦ ?_, fun ⟨f⟩ φ hφ ↦ ?_⟩
  · have hball : ∀ n : ℕ,
        Nonempty (PointedPBallIso S_ue P_ue (fun t : infDegreeNodes R ↦ pure t.1)
          S_M P_M d_M n u a) := fun n ↦
      (realize_ballTypeFormula_iff hR n S_M P_M d_M hd_iso u a ha_ne_d).mp
        (hall _ ⟨n, rfl⟩)
    have hfin₁ : ∀ n : ℕ, (reachBall S_ue n u).Finite := fun n ↦
      (isBoundedWith_boundedPart hR).ultrafilterExtension.finite_reachBall n u
    have hfin₂ : ∀ n : ℕ, (reachBall S_M n a).Finite := fun n ↦ by
      obtain ⟨fn⟩ := hball n
      have _ : Finite (reachBall S_ue n u) := (hfin₁ n).to_subtype
      have _ : Finite (reachBall S_M n a) := Finite.of_equiv _ fn.toBallIso.toEquiv
      exact Set.toFinite _
    obtain ⟨fseq, hcompat⟩ := exists_compatible_of_finite_nonempty
      (fun n ↦ finite_pointedPBallIso (hfin₁ n) (hfin₂ n))
      hball
      (fun n fn ↦ fn.restrict (Nat.le_succ n))
    let toFun := glueOmegaMap fseq
    have htoFun_eval := glueOmegaMap_eval fseq hcompat
    have hinj : Function.Injective toFun := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hx₁
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hx₂
      let n := max n₁ n₂
      have hn₁' : x₁ ∈ reachBall S_ue n u := reachBall_mono (le_max_left n₁ n₂) u hn₁
      have hn₂' : x₂ ∈ reachBall S_ue n u := reachBall_mono (le_max_right n₁ n₂) u hn₂
      have hval : (toFun ⟨x₁, reachBall_subset_reachOmega S_ue n u hn₁'⟩ : M) =
          (toFun ⟨x₂, reachBall_subset_reachOmega S_ue n u hn₂'⟩ : M) :=
        congrArg Subtype.val heq
      rw [htoFun_eval n ⟨x₁, hn₁'⟩, htoFun_eval n ⟨x₂, hn₂'⟩] at hval
      have hsub : (⟨x₁, hn₁'⟩ : reachBall S_ue n u) = ⟨x₂, hn₂'⟩ :=
        (fseq n).toBallIso.toEquiv.injective (Subtype.ext hval)
      exact Subtype.ext (congrArg (Subtype.val : reachBall S_ue n u → Ultrafilter A) hsub)
    have hsurj : Function.Surjective toFun := by
      rintro ⟨y, hy⟩
      obtain ⟨n, hy_n⟩ := Set.mem_iUnion.mp hy
      obtain ⟨x, hx⟩ := (fseq n).toBallIso.toEquiv.surjective ⟨y, hy_n⟩
      refine ⟨⟨x.1, reachBall_subset_reachOmega S_ue n u x.2⟩, Subtype.ext ?_⟩
      rw [htoFun_eval n x]
      exact congrArg Subtype.val hx
    refine ⟨{
      toOmegaIso := {
        toEquiv := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
        map_root := by
          ext
          change (toFun ⟨u, reachBall_subset_reachOmega S_ue 0 u
            (mem_reachBall_self _ 0 u)⟩ : M) = a
          rw [htoFun_eval 0 ⟨u, mem_reachBall_self _ 0 u⟩]
          exact congrArg Subtype.val (fseq 0).apply_root
        map_rel_iff' := fun x₁ x₂ ↦ by
          obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp x₁.2
          obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp x₂.2
          let n := max n₁ n₂
          have hn₁' : x₁.1 ∈ reachBall S_ue n u := reachBall_mono (le_max_left n₁ n₂) u hn₁
          have hn₂' : x₂.1 ∈ reachBall S_ue n u := reachBall_mono (le_max_right n₁ n₂) u hn₂
          change ((toFun x₁ : M), (toFun x₂ : M)) ∈ S_M ↔ (x₁.1, x₂.1) ∈ S_ue
          rw [htoFun_eval n ⟨x₁.1, hn₁'⟩, htoFun_eval n ⟨x₂.1, hn₂'⟩]
          exact (fseq n).map_rel_iff ⟨x₁.1, hn₁'⟩ ⟨x₂.1, hn₂'⟩
      }
      map_left_rel_iff' := fun x t ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.2
        change ((toFun x : M), d_M t) ∈ P_M ↔ (x.1, pure t.1) ∈ P_ue
        rw [htoFun_eval n ⟨x.1, hn⟩]
        exact (fseq n).map_left_rel_iff ⟨x.1, hn⟩ t
      map_right_rel_iff' := fun t x ↦ by
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp x.2
        change (d_M t, (toFun x : M)) ∈ P_M ↔ (pure t.1, x.1) ∈ P_ue
        rw [htoFun_eval n ⟨x.1, hn⟩]
        exact (fseq n).map_right_rel_iff t ⟨x.1, hn⟩
    }⟩
  · obtain ⟨n, rfl⟩ := hφ
    exact (realize_ballTypeFormula_iff hR n S_M P_M d_M hd_iso u a ha_ne_d).mpr ⟨f.toBallIso n⟩

/-- In `structFlat R`, every constant `pure t.1` (`t : infDegreeNodes R`) is isolated in
`S.ultrafilterExtension`. -/
theorem structFlat_hd_iso {A : Type*} (R : SetRel A A) (t : infDegreeNodes R) (y : Ultrafilter A) :
    (pure t.1, y) ∉ (boundedPart R).ultrafilterExtension ∧
      (y, pure t.1) ∉ (boundedPart R).ultrafilterExtension := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsucc := SetRel.mem_ultrafilterExtension_pure_left.mp h
    obtain ⟨w, hw⟩ := Ultrafilter.nonempty_of_mem hsucc
    change (t.1, w) ∈ boundedPart R at hw
    exact hw.2 ⟨hw.1, Or.inl t.2⟩
  · have hpred := SetRel.mem_ultrafilterExtension_pure_right.mp h
    obtain ⟨w, hw⟩ := Ultrafilter.nonempty_of_mem hpred
    obtain ⟨s, hs, hws⟩ := hw
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact hws.2 ⟨hws.1, Or.inr t.2⟩

/-- In `structSharp R D`, every constant `const D t.1` (`t : infDegreeNodes R`) is isolated in
`ultrapowerRel (boundedPart R) D`. -/
theorem structSharp_hd_iso {A I : Type*} (R : SetRel A A) (D : Ultrafilter I)
    (t : infDegreeNodes R) (y : Language.Ultrapower D A) :
    (Language.Ultrapower.const D t.1, y) ∉ ultrapowerRel (boundedPart R) D ∧
      (y, Language.Ultrapower.const D t.1) ∉ ultrapowerRel (boundedPart R) D := by
  refine Quotient.inductionOn' y fun a ↦ ?_
  change (Language.Ultrapower.const D t.1, (a : Language.Ultrapower D A)) ∉
      ultrapowerRel (boundedPart R) D ∧
    ((a : Language.Ultrapower D A), Language.Ultrapower.const D t.1) ∉
      ultrapowerRel (boundedPart R) D
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [const_left_mem_ultrapowerRel_iff] at h
    obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem h
    change (t.1, a i) ∈ boundedPart R at hi
    exact hi.2 ⟨hi.1, Or.inl t.2⟩
  · rw [const_right_mem_ultrapowerRel_iff] at h
    obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem h
    obtain ⟨s, hs, hais⟩ := hi
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact hais.2 ⟨hais.1, Or.inr t.2⟩

end NeighborhoodFormulas

end Papers.arxiv_2502_09451
