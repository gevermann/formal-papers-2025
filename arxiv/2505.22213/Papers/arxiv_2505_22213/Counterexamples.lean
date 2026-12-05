module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22213.Completeness

import TauCeti.ModelTheory.Term.Substitution

/-!
# Counterexamples Refuting Literal `PaRC` Completeness and Literal `mainLemma`

This module formalizes a 3-constant counterexample (`Σ₃ = {a, b, c}`, `c ≻ b ≻ a`,
`S₀ = {c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}`) refuting both the literal Completeness Theorem
(`thm:parc:compl`, `main.tex:380-382`) and the literal Main Lemma (`mainLemma`,
`main.tex:526-528`) under all standing hypotheses of `arXiv:2505.22213` (finite signature with at
least one constant, simplification order `≻`, extended term algebra `T_R(Σ)`, valid literal
selection function `maximalSelection`, and strong fairness `IsFairUnion`).

The obstruction is Figure 1's `Sup` side conditions (5) `σ ⊭ C₁ ⪰ l` and (6) `σ ⊭ C₂ ⪰ s[l']`
(and the matching condition (3) `l₁θ ≻ Cθ` in the literal model `I_ω`), which strictly block
superposition from/into `c ≈ b ∨ c ≈ a` even though `c ≈ b` is strictly maximal in the multiset
literal ordering. The companion module `CounterexamplesExtra` extends this refutation to
single-underlined `EqFac` (`main.tex:607`) and contrasts it with a 4-step refutation in
`RepairedPaRC`.

## Main definitions

- `Const3`, `lang3`, `ord3`, `struct3`: 3-constant signature `{a, b, c}` with `c ≻ b ≻ a`.
- `cxC1`, `cxC2`, `cxC3`, `cxInitSet`: the unsatisfiable initial clause set
  `{c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}`.
- `cxClauseInv`: clause invariant preserved by all `LiteralPaRCSingleEqFac` inferences and
  redundancy steps (excluding `emptyClause`).
- `literalFairSat`: explicit fair saturation witnessing the refutations of Figure 1 `LiteralPaRC`.

## Main results

- `cxInitSet_unsat`: `{c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}` is unsatisfiable.
- `literal_parc_never_derives_empty`: no saturation of `S₀` under `LiteralPaRCSingleEqFac` (for
  any selection function) ever derives `□ \ ⊥`.
- `literal_completeness_false`, `literal_mainLemma_false`: refutations of literal Theorem 1
  (`main.tex:380-382`) and literal `mainLemma` (`main.tex:526-528`) for Figure 1 `LiteralPaRC`.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

/-! ### Three-constant signature `Σ₃ = {a, b, c}` and simplification order `c ≻ b ≻ a` -/

/-- Three distinct constant symbols `a, b, c`. -/
inductive Const3 : Type
  | a | b | c
  deriving DecidableEq

/-- First-order language with three constants `{a, b, c}` and one binary ordering relation. -/
@[expose] def lang3 : Language.{0, 0} where
  Functions
    | 0 => Const3
    | _ + 1 => PEmpty
  Relations
    | 2 => Unit
    | _ => PEmpty

instance instNonemptyLang3Constants : Nonempty lang3.Constants := ⟨Const3.a⟩

/-- Ground constant term `a` in `GroundTerm lang3`. -/
@[expose] def gA : GroundTerm lang3 := Term.func (l := 0) Const3.a Fin.elim0

/-- Ground constant term `b` in `GroundTerm lang3`. -/
@[expose] def gB : GroundTerm lang3 := Term.func (l := 0) Const3.b Fin.elim0

/-- Ground constant term `c` in `GroundTerm lang3`. -/
@[expose] def gC : GroundTerm lang3 := Term.func (l := 0) Const3.c Fin.elim0

/-- Constant term `a` in `lang3.Term ℕ`. -/
@[expose] def tA : lang3.Term ℕ := ofGroundTerm gA

/-- Constant term `b` in `lang3.Term ℕ`. -/
@[expose] def tB : lang3.Term ℕ := ofGroundTerm gB

/-- Constant term `c` in `lang3.Term ℕ`. -/
@[expose] def tC : lang3.Term ℕ := ofGroundTerm gC

/-- Rank `a ↦ 0, b ↦ 1, c ↦ 2` on `GroundTerm lang3`. -/
@[expose] def rank3 : GroundTerm lang3 → ℕ
  | .var e => Empty.elim e
  | .func (l := 0) Const3.a _ => 0
  | .func (l := 0) Const3.b _ => 1
  | .func (l := 0) Const3.c _ => 2
  | .func (l := _ + 1) f _ => PEmpty.elim f

/-- Every one-hole context over `lang3` is `.hole` (all function symbols have arity `0`). -/
theorem termContext_lang3_eq_hole {α : Type*} : ∀ ctx : TermContext lang3 α, ctx = .hole
  | .hole => rfl
  | .func (n := 0) _ i _ _ => Fin.elim0 i
  | .func (n := _ + 1) f _ _ _ => PEmpty.elim f

private lemma groundTerm_lang3_cases (t : GroundTerm lang3) :
    t = gA ∨ t = gB ∨ t = gC := by
  cases t with
  | var e => exact Empty.elim e
  | func f ts =>
    rename_i n
    cases n with
    | zero =>
      have hts : ts = Fin.elim0 := by funext i; exact Fin.elim0 i
      subst hts
      cases f
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    | succ m => exact PEmpty.elim f

private lemma rank3_injective : Function.Injective rank3 := by
  intro s t h
  rcases groundTerm_lang3_cases s with rfl | rfl | rfl <;>
    rcases groundTerm_lang3_cases t with rfl | rfl | rfl <;>
    simp [rank3, gA, gB, gC] at h ⊢

/-- Simplification order `c ≻ b ≻ a` on `GroundTerm lang3`. -/
@[expose] def ord3 : SimplificationOrder lang3 where
  gt s t := rank3 t < rank3 s
  irrefl s := Nat.lt_irrefl (rank3 s)
  trans h1 h2 := Nat.lt_trans h2 h1
  total s t := by
    rcases Nat.lt_trichotomy (rank3 s) (rank3 t) with hlt | heq | hgt
    · exact Or.inr (Or.inr hlt)
    · exact Or.inl (rank3_injective heq)
    · exact Or.inr (Or.inl hgt)
  wf := InvImage.wf rank3 wellFounded_lt
  subterm ctx _ hne := False.elim (hne (termContext_lang3_eq_hole ctx))
  context_mono ctx _ _ h := by rw [termContext_lang3_eq_hole ctx]; exact h

/-- Extended term algebra `T_R(Σ₃)` interpreting the binary relation as `ord3.gt`. -/
@[expose] def struct3 : RedundancyStructure lang3 where
  struct :=
    { funMap := fun f ts ↦ Term.func f ts
      RelMap := fun {n} R xs ↦
        match n, R with
        | 2, () => ord3.gt (xs 0) (xs 1)
        | 0, r | 1, r | _ + 3, r => PEmpty.elim r }
  isTermAlgebra _ _ := rfl
  ord := ord3
  gtRel := ()
  relMap_gtRel _ _ := Iff.rfl

/-- Canonical key `(polarity, min rank, max rank)` discriminating ground literals over `lang3`. -/
@[expose] def litKey (lit : Literal lang3 ℕ) : Bool × ℕ × ℕ :=
  let g := lit.subst (fun _ : ℕ ↦ gA)
  (g.polarity, Sym2.lift ⟨fun s t ↦ (min (rank3 s) (rank3 t), max (rank3 s) (rank3 t)),
    fun s t ↦ by simp [min_comm, max_comm]⟩ g.terms)

private lemma ord3_gt_iff (s t : GroundTerm lang3) : ord3.gt s t ↔ rank3 t < rank3 s := Iff.rfl

private lemma ord3_ge_iff (s t : GroundTerm lang3) : ord3.ge s t ↔ rank3 t ≤ rank3 s := by
  constructor
  · rintro (h | rfl)
    · exact Nat.le_of_lt h
    · exact Nat.le_refl _
  · intro h
    rcases Nat.eq_or_lt_of_le h with heq | hlt
    · exact Or.inr (rank3_injective heq.symm)
    · exact Or.inl hlt

/-- `c ≻ b` in `ord3`. -/
theorem gt_gC_gB : ord3.gt gC gB := by simp [ord3, rank3, gB, gC]

/-- `c ≻ a` in `ord3`. -/
theorem gt_gC_gA : ord3.gt gC gA := by simp [ord3, rank3, gA, gC]

/-- `b ≻ a` in `ord3`. -/
theorem gt_gB_gA : ord3.gt gB gA := by simp [ord3, rank3, gA, gB]

/-- The three ground constants `gA, gB, gC` are pairwise distinct. -/
theorem groundTerm_lang3_ne : gA ≠ gB ∧ gA ≠ gC ∧ gB ≠ gC := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have := congrArg rank3 h <;> simp [rank3, gA, gB, gC] at this

/-- The three term constants `tA, tB, tC` are pairwise distinct. -/
theorem tTerm_lang3_ne : tA ≠ tB ∧ tA ≠ tC ∧ tB ≠ tC :=
  ⟨fun h ↦ groundTerm_lang3_ne.1 (ofGroundTerm_injective h),
   fun h ↦ groundTerm_lang3_ne.2.1 (ofGroundTerm_injective h),
   fun h ↦ groundTerm_lang3_ne.2.2 (ofGroundTerm_injective h)⟩

private lemma ofGroundTerm_lang3_cases (t : lang3.Term ℕ) (ht : IsGroundTerm t) :
    t = tA ∨ t = tB ∨ t = tC := by
  obtain ⟨g, rfl⟩ := ht
  rcases groundTerm_lang3_cases g with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Substituting into a lifted ground term over `lang3` leaves it unchanged. -/
theorem subst_ofGround_eq {α β : Type*} (g : GroundTerm lang3) (σ : α → lang3.Term β) :
    (ofGroundTerm (α := α) g).subst σ = ofGroundTerm (α := β) g :=
  ofGroundTerm_subst g σ

/-- Grounding a lifted ground term over `lang3` recovers the ground term. -/
theorem subst_ground_lang3 (g : GroundTerm lang3) (ρ : ℕ → GroundTerm lang3) :
    (ofGroundTerm (α := ℕ) g).subst ρ = g :=
  ofGroundTerm_subst_ground g ρ

/-- Relabeling a lifted ground term over `lang3` leaves it unchanged. -/
theorem relabel_ofGround_eq (g : GroundTerm lang3) (π : Equiv.Perm ℕ) :
    (ofGroundTerm (α := ℕ) g).relabel π = ofGroundTerm (α := ℕ) g :=
  ofGroundTerm_relabel g π

/-- Grounding `tA` yields `gA`. -/
@[simp] theorem tA_subst_ground (ρ : ℕ → GroundTerm lang3) : tA.subst ρ = gA :=
  ofGroundTerm_subst_ground gA ρ

/-- Grounding `tB` yields `gB`. -/
@[simp] theorem tB_subst_ground (ρ : ℕ → GroundTerm lang3) : tB.subst ρ = gB :=
  ofGroundTerm_subst_ground gB ρ

/-- Grounding `tC` yields `gC`. -/
@[simp] theorem tC_subst_ground (ρ : ℕ → GroundTerm lang3) : tC.subst ρ = gC :=
  ofGroundTerm_subst_ground gC ρ

/-- Substituting into `tA` leaves `tA` unchanged. -/
@[simp] theorem tA_subst (σ : ℕ → lang3.Term ℕ) : tA.subst σ = tA :=
  ofGroundTerm_subst gA σ

/-- Substituting into `tB` leaves `tB` unchanged. -/
@[simp] theorem tB_subst (σ : ℕ → lang3.Term ℕ) : tB.subst σ = tB :=
  ofGroundTerm_subst gB σ

/-- Substituting into `tC` leaves `tC` unchanged. -/
@[simp] theorem tC_subst (σ : ℕ → lang3.Term ℕ) : tC.subst σ = tC :=
  ofGroundTerm_subst gC σ

/-- Relabeling `tA` leaves `tA` unchanged. -/
@[simp] theorem tA_relabel (π : Equiv.Perm ℕ) : tA.relabel π = tA :=
  ofGroundTerm_relabel gA π

/-- Relabeling `tB` leaves `tB` unchanged. -/
@[simp] theorem tB_relabel (π : Equiv.Perm ℕ) : tB.relabel π = tB :=
  ofGroundTerm_relabel gB π

/-- Relabeling `tC` leaves `tC` unchanged. -/
@[simp] theorem tC_relabel (π : Equiv.Perm ℕ) : tC.relabel π = tC :=
  ofGroundTerm_relabel gC π

/-- The constant term `tC` is not a variable. -/
theorem tC_ne_var (x : ℕ) : tC ≠ Term.var x := by
  intro h; cases h

private lemma lit_ne_of_litKey_ne {l₁ l₂ : Literal lang3 ℕ} (h : litKey l₁ ≠ litKey l₂) :
    l₁ ≠ l₂ :=
  fun heq ↦ h (congrArg litKey heq)

/-- Composing `Subst.id` with a ground assignment `ρ` yields `ρ`. -/
theorem subst_id_ground (ρ : ℕ → GroundTerm lang3) :
    (fun x : ℕ ↦ (Subst.id (L := lang3) (V := ℕ) x).subst ρ) = ρ := by
  funext x; rw [Subst.id_apply]; rfl

/-- The identity substitution is an idempotent MGU of any term with itself. -/
theorem idMGU_refl (t : lang3.Term ℕ) :
    IsIdempotentMGU (Subst.id (L := lang3) (V := ℕ)) t t :=
  ⟨⟨rfl, fun η _ ↦ ⟨η, Subst.id_comp η⟩⟩, Subst.id_comp Subst.id⟩

/-- If a formula fails under the constant-`a` assignment, `Subst.id` does not model it. -/
theorem not_substModels_of_ground_false (R : RedundancyFormula lang3 ℕ)
    (h : ¬ struct3.GroundModels (fun _ ↦ gA) R) :
    ¬ struct3.SubstModels (Subst.id (L := lang3) (V := ℕ)) R := by
  rw [struct3.substModels_iff_groundModels]
  intro hall
  have h1 := hall (fun _ ↦ gA)
  rw [subst_id_ground] at h1
  exact h h1

/-- Applying `Subst.id` to any clause leaves it unchanged. -/
theorem clause_subst_id_eq (C : Clause lang3 ℕ) :
    Clause.subst (Subst.id (L := lang3) (V := ℕ)) C = C := by
  have hfun : (⇑(Subst.id (L := lang3) (V := ℕ)) : ℕ → lang3.Term ℕ) = Term.var :=
    funext Subst.id_apply
  rw [hfun, Clause.subst_var]

/-- Relabeling any clause by `Equiv.refl ℕ` leaves it unchanged. -/
theorem clause_relabel_refl (C : Clause lang3 ℕ) :
    Clause.relabel (Equiv.refl ℕ) C = C := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons lit C ih =>
    rw [Clause.relabel_cons, ih]
    congr 1
    rcases lit with ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    change (Literal.mkPol pol s t).relabel id = Literal.mkPol pol s t
    rw [Literal.relabel_mkPol, Term.relabel_id, Term.relabel_id]

/-! ### Unsatisfiable initial clause set `S₀ = {c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}` -/

/-- Clause `C₁ = c ≈ b ∨ c ≈ a`. -/
@[expose] def cxC1 : Clause lang3 ℕ := Literal.pos tC tB ::ₘ Literal.pos tC tA ::ₘ 0

/-- Clause `C₂ = c ≉ b`. -/
@[expose] def cxC2 : Clause lang3 ℕ := {Literal.neg tC tB}

/-- Clause `C₃ = c ≉ a`. -/
@[expose] def cxC3 : Clause lang3 ℕ := {Literal.neg tC tA}

/-- Membership characterization for `cxC1`. -/
theorem mem_cxC1_iff (lit : Literal lang3 ℕ) :
    lit ∈ cxC1 ↔ lit = Literal.pos tC tB ∨ lit = Literal.pos tC tA := by
  simp [cxC1]

/-- Membership characterization for `cxC2`. -/
theorem mem_cxC2_iff (lit : Literal lang3 ℕ) :
    lit ∈ cxC2 ↔ lit = Literal.neg tC tB := by
  simp [cxC2]

/-- Membership characterization for `cxC3`. -/
theorem mem_cxC3_iff (lit : Literal lang3 ℕ) :
    lit ∈ cxC3 ↔ lit = Literal.neg tC tA := by
  simp [cxC3]

/-- Cardinality of `cxC1`. -/
@[simp] theorem card_cxC1 : Multiset.card cxC1 = 2 := by simp [cxC1]

/-- Cardinality of `cxC2`. -/
@[simp] theorem card_cxC2 : Multiset.card cxC2 = 1 := by simp [cxC2]

/-- Cardinality of `cxC3`. -/
@[simp] theorem card_cxC3 : Multiset.card cxC3 = 1 := by simp [cxC3]

/-- The initial partial clause set `S₀ = {C₁ \ ⊥, C₂ \ ⊥, C₃ \ ⊥}`. -/
@[expose] def cxInitSet : Set (PartialClause lang3 ℕ) :=
  {PartialClause.ofClause cxC1, PartialClause.ofClause cxC2, PartialClause.ofClause cxC3}

/-- `{c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}` is unsatisfiable. -/
theorem cxInitSet_unsat : ¬ Satisfiable ({cxC1, cxC2, cxC3} : Set (Clause lang3 ℕ)) := by
  rintro ⟨M, ⟨m₀⟩, hstr, hM⟩
  let v : ℕ → M := fun _ ↦ m₀
  have h1 := hM cxC1 (by simp) v
  have h2 := hM cxC2 (by simp) v
  have h3 := hM cxC3 (by simp) v
  rw [cxC1, Clause.realize_cons, Clause.realize_cons] at h1
  have h2' : tC.realize v ≠ tB.realize v := by
    obtain ⟨lit, hlit, hr⟩ := h2
    simp only [cxC2, Multiset.mem_singleton] at hlit; subst hlit
    simpa using hr
  have h3' : tC.realize v ≠ tA.realize v := by
    obtain ⟨lit, hlit, hr⟩ := h3
    simp only [cxC3, Multiset.mem_singleton] at hlit; subst hlit
    simpa using hr
  rcases h1 with hcb | hca | hemp
  · exact h2' (by simpa using hcb)
  · exact h3' (by simpa using hca)
  · exact Clause.not_realize_empty v hemp

/-! ### Invariant proving no saturation under `LiteralPaRCSingleEqFac` ever derives `□` -/

/-- A clause over `lang3` is ground if every term occurring in it is ground. -/
@[expose] def IsGroundClause3 (C : Clause lang3 ℕ) : Prop :=
  ∀ lit ∈ C, ∀ u ∈ lit.terms, IsGroundTerm u

/-- The 7 distinguished literals guarding non-emptiness in `cxClauseInv`. -/
@[expose] def cxGuardLits : Set (Literal lang3 ℕ) :=
  {Literal.pos tC tA, Literal.neg tB tA, Literal.neg tC tB, Literal.neg tC tA,
   Literal.pos tA tA, Literal.pos tB tB, Literal.pos tC tC}

/-- Clause invariant preserved by every `LiteralPaRCSingleEqFac` (hence `LiteralPaRC`) inference
and redundancy step starting from `{cxC1, cxC2, cxC3}` under ANY literal selection function. -/
@[expose] def cxClauseInv (C : Clause lang3 ℕ) : Prop :=
  IsGroundClause3 C ∧
  Literal.pos tB tA ∉ C ∧
  Literal.neg tC tC ∉ C ∧
  (Literal.pos tC tA ∈ C → Literal.pos tC tB ∈ C) ∧
  ∃ lit ∈ C, lit ∈ cxGuardLits

/-- Substituting into a ground `lang3`-clause leaves it unchanged. -/
theorem clause_subst_of_isGround3 {C : Clause lang3 ℕ} (hgr : IsGroundClause3 C)
    (σ : ℕ → lang3.Term ℕ) : Clause.subst σ C = C := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons lit C ih =>
    rw [Clause.subst_cons, ih (fun l hl u hu ↦ hgr l (Multiset.mem_cons_of_mem hl) u hu)]
    congr 1
    rcases lit with ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    obtain ⟨gs, rfl⟩ := hgr ⟨s(s, t), pol⟩ (Multiset.mem_cons_self _ _) s (Sym2.mem_mk_left _ _)
    obtain ⟨gt, rfl⟩ :=
      hgr ⟨s(ofGroundTerm gs, t), pol⟩ (Multiset.mem_cons_self _ _) t (Sym2.mem_mk_right _ _)
    change (Literal.mkPol pol (ofGroundTerm gs) (ofGroundTerm gt)).subst σ = _
    rw [Literal.subst_mkPol, ofGroundTerm_subst, ofGroundTerm_subst]; rfl

/-- Relabeling a ground `lang3`-clause leaves it unchanged. -/
theorem clause_relabel_of_isGround3 {C : Clause lang3 ℕ} (hgr : IsGroundClause3 C)
    (π : Equiv.Perm ℕ) : Clause.relabel π C = C := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons lit C ih =>
    rw [Clause.relabel_cons, ih (fun l hl u hu ↦ hgr l (Multiset.mem_cons_of_mem hl) u hu)]
    congr 1
    rcases lit with ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    obtain ⟨gs, rfl⟩ := hgr ⟨s(s, t), pol⟩ (Multiset.mem_cons_self _ _) s (Sym2.mem_mk_left _ _)
    obtain ⟨gt, rfl⟩ :=
      hgr ⟨s(ofGroundTerm gs, t), pol⟩ (Multiset.mem_cons_self _ _) t (Sym2.mem_mk_right _ _)
    change (Literal.mkPol pol (ofGroundTerm gs) (ofGroundTerm gt)).relabel π = _
    rw [Literal.relabel_mkPol, ofGroundTerm_relabel, ofGroundTerm_relabel]; rfl

/-- Splitting `IsGroundClause3` across `Multiset.cons`. -/
theorem isGround3_of_mem_cons {lit : Literal lang3 ℕ} {C : Clause lang3 ℕ}
    (h : IsGroundClause3 (lit ::ₘ C)) :
    (∀ u ∈ lit.terms, IsGroundTerm u) ∧ IsGroundClause3 C :=
  ⟨fun u hu ↦ h lit (Multiset.mem_cons_self _ _) u hu,
   fun l hl u hu ↦ h l (Multiset.mem_cons_of_mem hl) u hu⟩

/-- A ground `lang3`-clause has no free variables. -/
theorem not_clauseHasVar_of_ground {C : Clause lang3 ℕ} (hgr : IsGroundClause3 C) :
    ∀ x : ℕ, ¬ ClauseHasVar x C := by
  rintro x ⟨lit, hlit, u, hu, hxu⟩
  obtain ⟨g, rfl⟩ := hgr lit hlit u hu
  rw [hasFreeVarTerm_iff_mem_varFinset] at hxu
  have hempty : (ofGroundTerm (α := ℕ) g).varFinset = ∅ := varFinset_ofGroundTerm g
  rw [hempty] at hxu
  exact Finset.notMem_empty x hxu

private lemma not_mem_cxGuardLits_of_key {lit : Literal lang3 ℕ}
    (h : litKey lit ∉ ({(true, 0, 2), (false, 0, 1), (false, 1, 2), (false, 0, 2),
        (true, 0, 0), (true, 1, 1), (true, 2, 2)} : Set (Bool × ℕ × ℕ))) :
    lit ∉ cxGuardLits := by
  intro hm
  apply h
  simp only [cxGuardLits, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [litKey, rank3, gA, gB, gC]

/-- Exhaustive case split for decomposing `cxC1 = (l ≈ r) ::ₘ C`. -/
theorem cxC1_pos_cases {l r : lang3.Term ℕ} {C : Clause lang3 ℕ}
    (h : cxC1 = Literal.pos l r ::ₘ C) :
    (l = tC ∧ r = tB ∧ C = {Literal.pos tC tA}) ∨
    (l = tB ∧ r = tC ∧ C = {Literal.pos tC tA}) ∨
    (l = tC ∧ r = tA ∧ C = {Literal.pos tC tB}) ∨
    (l = tA ∧ r = tC ∧ C = {Literal.pos tC tB}) := by
  have hmem : Literal.pos l r ∈ cxC1 := h ▸ Multiset.mem_cons_self _ _
  simp only [cxC1, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
  rcases hmem with heq | heq
  · have hC : C = {Literal.pos tC tA} := by
      have h1 : Literal.pos tC tB ::ₘ Literal.pos tC tA ::ₘ 0 = Literal.pos tC tB ::ₘ C := by
        simpa [cxC1, heq] using h
      exact ((Multiset.cons_inj_right (Literal.pos tC tB)).mp h1).symm
    rcases Sym2.eq_iff.mp (congrArg Literal.terms heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, hC⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, hC⟩)
  · have hC : C = {Literal.pos tC tB} := by
      have h1 : Literal.pos tC tA ::ₘ Literal.pos tC tB ::ₘ 0 = Literal.pos tC tA ::ₘ C := by
        have hswap : cxC1 = Literal.pos tC tA ::ₘ Literal.pos tC tB ::ₘ 0 :=
          Multiset.cons_swap _ _ _
        simpa [heq] using hswap.symm.trans h
      exact ((Multiset.cons_inj_right (Literal.pos tC tA)).mp h1).symm
    rcases Sym2.eq_iff.mp (congrArg Literal.terms heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hC⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hC⟩))

/-- Figure 1's `Sup` conditions (3) and (5) block every superposition from `cxC1`. -/
theorem cxC1_sup_blocked {l r : lang3.Term ℕ} {C₁ : Clause lang3 ℕ} {σ : Subst lang3 ℕ}
    (h : cxC1 = Literal.pos l r ::ₘ C₁)
    (hc3 : ¬ struct3.SubstModels σ (struct3.geFormula r l))
    (hc5 : ¬ struct3.SubstModels σ (struct3.clauseGeFormula C₁ l)) : False := by
  rcases cxC1_pos_cases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · apply hc5; rw [struct3.substModels_iff_groundModels]; intro ρ
    rw [struct3.groundModels_clauseGeFormula]
    exact ⟨Literal.pos tC tA, Multiset.mem_singleton_self _, tC, Sym2.mem_mk_left _ _, Or.inr rfl⟩
  · apply hc3; rw [struct3.substModels_iff_groundModels]; intro ρ
    rw [struct3.groundModels_geFormula]; simp only [tC, tB, subst_ground_lang3]
    exact Or.inl gt_gC_gB
  · apply hc5; rw [struct3.substModels_iff_groundModels]; intro ρ
    rw [struct3.groundModels_clauseGeFormula]
    exact ⟨Literal.pos tC tB, Multiset.mem_singleton_self _, tC, Sym2.mem_mk_left _ _, Or.inr rfl⟩
  · apply hc3; rw [struct3.substModels_iff_groundModels]; intro ρ
    rw [struct3.groundModels_geFormula]; simp only [tC, tA, subst_ground_lang3]
    exact Or.inl gt_gC_gA

/-- The three initial clauses `cxC1, cxC2, cxC3` all satisfy `cxClauseInv`. -/
theorem cxClauseInv_init : cxClauseInv cxC1 ∧ cxClauseInv cxC2 ∧ cxClauseInv cxC3 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, fun _ ↦ Multiset.mem_cons_self _ _,
      Literal.pos tC tA, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), by
        simp [cxGuardLits]⟩
    · intro lit hlit u hu
      simp only [cxC1, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hlit
      rcases hlit with rfl | rfl <;>
        (simp only [Literal.pos_terms, Sym2.mem_iff] at hu
         rcases hu with rfl | rfl <;> exact isGroundTerm_ofGroundTerm _)
    · simp only [cxC1, Multiset.mem_cons, Multiset.notMem_zero, or_false]
      rintro (h | h) <;>
        exact lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC]) h
    · simp only [cxC1, Multiset.mem_cons, Multiset.notMem_zero, or_false]
      rintro (h | h) <;>
        exact lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC]) h
  · refine ⟨?_, ?_, ?_, ?_, Literal.neg tC tB, Multiset.mem_singleton_self _, by simp [cxGuardLits]⟩
    · intro lit hlit u hu
      simp only [cxC2, Multiset.mem_singleton] at hlit; subst hlit
      simp only [Literal.neg_terms, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> exact isGroundTerm_ofGroundTerm _
    · simp only [cxC2, Multiset.mem_singleton]
      exact lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC])
    · simp only [cxC2, Multiset.mem_singleton]
      exact lit_ne_of_litKey_ne (by simp [litKey, rank3, gB, gC])
    · simp only [cxC2, Multiset.mem_singleton]
      intro h; exact absurd h (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC]))
  · refine ⟨?_, ?_, ?_, ?_, Literal.neg tC tA, Multiset.mem_singleton_self _, by simp [cxGuardLits]⟩
    · intro lit hlit u hu
      simp only [cxC3, Multiset.mem_singleton] at hlit; subst hlit
      simp only [Literal.neg_terms, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> exact isGroundTerm_ofGroundTerm _
    · simp only [cxC3, Multiset.mem_singleton]
      exact lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC])
    · simp only [cxC3, Multiset.mem_singleton]
      exact lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gC])
    · simp only [cxC3, Multiset.mem_singleton]
      intro h; exact absurd h (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gC]))

private lemma cxClauseInv_preserved_sup
    {P₁ P₂ : PartialClause lang3 ℕ} {l r : lang3.Term ℕ} {C₁ : Clause lang3 ℕ}
    {pol : Bool} {ctx : TermContext lang3 ℕ} {l' t : lang3.Term ℕ} {C₂ : Clause lang3 ℕ}
    {π : Equiv.Perm ℕ} {σ : Subst lang3 ℕ}
    (hP₁ : P₁.clause = Literal.pos l r ::ₘ C₁)
    (hP₂ : P₂.clause = Literal.mkPol pol (ctx.fill l') t ::ₘ C₂)
    (hmgu : IsIdempotentMGU σ l (l'.relabel π))
    (hc3 : ¬ struct3.SubstModels σ (struct3.geFormula r l))
    (hc4 : ¬ struct3.SubstModels σ
      (struct3.geFormula (t.relabel π) ((ctx.relabel π).fill (l'.relabel π))))
    (hc5 : ¬ struct3.SubstModels σ (struct3.clauseGeFormula C₁ l))
    (hc6 : pol = true →
      ¬ struct3.SubstModels σ
        (struct3.clauseGeFormula (Clause.relabel π C₂) ((ctx.relabel π).fill (l'.relabel π))))
    (hinv₁ : cxClauseInv P₁.clause) (hinv₂ : cxClauseInv P₂.clause) :
    cxClauseInv
      (Clause.subst σ
        (Literal.mkPol pol ((ctx.relabel π).fill r) (t.relabel π) ::ₘ
          (C₁ + Clause.relabel π C₂))) := by
  have hctx : ctx = .hole := termContext_lang3_eq_hole ctx
  subst hctx
  simp only [TermContext.relabel_hole, TermContext.fill_hole] at hP₂ hc4 hc6 ⊢
  obtain ⟨hgr₁, hnoBA₁, hnoCC₁, hCA_CB₁, ⟨g₁, hg₁_mem, hg₁_guard⟩⟩ := hinv₁
  obtain ⟨hgr₂, hnoBA₂, hnoCC₂, hCA_CB₂, _⟩ := hinv₂
  rw [hP₁] at hgr₁ hnoBA₁ hnoCC₁ hCA_CB₁ hg₁_mem
  rw [hP₂] at hgr₂ hnoBA₂ hnoCC₂ hCA_CB₂
  obtain ⟨hgr_lr, hgr_C₁⟩ := isGround3_of_mem_cons hgr₁
  obtain ⟨hgr_l't, hgr_C₂⟩ := isGround3_of_mem_cons hgr₂
  have hgr_l : IsGroundTerm l := hgr_lr l (Sym2.mem_mk_left _ _)
  have hgr_r : IsGroundTerm r := hgr_lr r (Sym2.mem_mk_right _ _)
  have hrel_C₂ : Clause.relabel π C₂ = C₂ := clause_relabel_of_isGround3 hgr_C₂ π
  obtain ⟨gl', rfl⟩ := hgr_l't l' (Sym2.mem_mk_left _ _)
  obtain ⟨gt, rfl⟩ := hgr_l't t (Sym2.mem_mk_right _ _)
  rw [relabel_ofGround_eq gl' π] at hmgu hc4 hc6
  rw [relabel_ofGround_eq gt π] at hc4 ⊢
  rw [hrel_C₂] at hc6 ⊢
  have hgt_lr : ord3.gt (toGroundTerm l hgr_l) (toGroundTerm r hgr_r) := by
    rw [struct3.substModels_iff_groundModels] at hc3
    have ⟨ρ, hρ⟩ : ∃ ρ : ℕ → GroundTerm lang3,
        ¬ struct3.GroundModels (fun x ↦ (σ x).subst ρ) (struct3.geFormula r l) := by
      by_contra hall; push Not at hall; exact hc3 hall
    rw [struct3.groundModels_geFormula] at hρ
    have h1 : l.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm l hgr_l := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm l hgr_l]; exact subst_ground_lang3 _ _
    have h2 : r.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm r hgr_r := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm r hgr_r]; exact subst_ground_lang3 _ _
    rw [h1, h2] at hρ
    exact ord3.not_ge_iff_gt.mp hρ
  have hl_eq_l' : l = ofGroundTerm gl' := by
    have hu := hmgu.1.1
    rw [isUnifier_iff, ← ofGroundTerm_toGroundTerm l hgr_l,
      subst_ofGround_eq, subst_ofGround_eq] at hu
    exact (ofGroundTerm_toGroundTerm l hgr_l).symm.trans hu
  have hD₁_lt : ∀ lit ∈ C₁, ∀ u ∈ lit.terms, ∀ hu : IsGroundTerm u,
      ord3.gt (toGroundTerm l hgr_l) (toGroundTerm u hu) := by
    rw [struct3.substModels_iff_groundModels] at hc5
    have ⟨ρ, hρ⟩ : ∃ ρ : ℕ → GroundTerm lang3,
        ¬ struct3.GroundModels (fun x ↦ (σ x).subst ρ) (struct3.clauseGeFormula C₁ l) := by
      by_contra hall; push Not at hall; exact hc5 hall
    rw [struct3.groundModels_clauseGeFormula] at hρ
    intro lit hlit u hu hgru
    have hnot : ¬ ord3.ge (u.subst (fun x ↦ (σ x).subst ρ))
        (l.subst (fun x ↦ (σ x).subst ρ)) := fun hge ↦ hρ ⟨lit, hlit, u, hu, hge⟩
    have h1 : l.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm l hgr_l := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm l hgr_l]; exact subst_ground_lang3 _ _
    have h2 : u.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm u hgru := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm u hgru]; exact subst_ground_lang3 _ _
    rw [h1, h2] at hnot
    exact ord3.not_ge_iff_gt.mp hnot
  have hlr_CB : l = tC ∧ r = tB := by
    rcases ofGroundTerm_lang3_cases l hgr_l with rfl | rfl | rfl <;>
      rcases ofGroundTerm_lang3_cases r hgr_r with rfl | rfl | rfl
    all_goals
      try (simp only [tA, tB, tC, toGroundTerm_ofGroundTerm, ord3, rank3, gA, gB, gC] at hgt_lr
           omega)
    · exact False.elim (hnoBA₁ (Multiset.mem_cons_self _ _))
    · have hCB_mem := hCA_CB₁ (Multiset.mem_cons_self _ _)
      rcases Multiset.mem_cons.mp hCB_mem with heq | hCB_C₁
      · exact False.elim (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC]) heq)
      · have hlt := hD₁_lt (Literal.pos tC tB) hCB_C₁ tC (Sym2.mem_mk_left _ _)
          (isGroundTerm_ofGroundTerm gC)
        simp only [tC, toGroundTerm_ofGroundTerm, ord3, rank3, gC] at hlt; omega
    · exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hlr_CB
  have hgl' : gl' = gC := ofGroundTerm_injective hl_eq_l'.symm
  subst hgl'
  have hgt_ct : ord3.gt gC gt := by
    rw [struct3.substModels_iff_groundModels] at hc4
    have ⟨ρ, hρ⟩ : ∃ ρ : ℕ → GroundTerm lang3,
        ¬ struct3.GroundModels (fun x ↦ (σ x).subst ρ)
          (struct3.geFormula (ofGroundTerm gt) tC) := by
      by_contra hall; push Not at hall; exact hc4 hall
    rw [struct3.groundModels_geFormula] at hρ
    rw [subst_ground_lang3 gt, show tC.subst (fun x ↦ (σ x).subst ρ) = gC from
      subst_ground_lang3 gC _] at hρ
    exact ord3.not_ge_iff_gt.mp hρ
  have hgt_cases : gt = gA ∨ gt = gB := by
    rcases groundTerm_lang3_cases gt with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · simp only [ord3, rank3, gC] at hgt_ct; omega
  have hD₂_lt : pol = true → ∀ lit ∈ C₂, ∀ u ∈ lit.terms, ∀ hu : IsGroundTerm u,
      ord3.gt gC (toGroundTerm u hu) := by
    intro hpol
    have hc6' := hc6 hpol
    rw [struct3.substModels_iff_groundModels] at hc6'
    have ⟨ρ, hρ⟩ : ∃ ρ : ℕ → GroundTerm lang3,
        ¬ struct3.GroundModels (fun x ↦ (σ x).subst ρ) (struct3.clauseGeFormula C₂ tC) := by
      by_contra hall; push Not at hall; exact hc6' hall
    rw [struct3.groundModels_clauseGeFormula] at hρ
    intro lit hlit u hu hgru
    have hnot : ¬ ord3.ge (u.subst (fun x ↦ (σ x).subst ρ))
        (tC.subst (fun x ↦ (σ x).subst ρ)) := fun hge ↦ hρ ⟨lit, hlit, u, hu, hge⟩
    have h1 : tC.subst (fun x ↦ (σ x).subst ρ) = gC := subst_ground_lang3 gC _
    have h2 : u.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm u hgru := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm u hgru]; exact subst_ground_lang3 _ _
    rw [h1, h2] at hnot
    exact ord3.not_ge_iff_gt.mp hnot
  have hnot_posA : ¬ (pol = true ∧ gt = gA) := by
    rintro ⟨rfl, rfl⟩
    rcases Multiset.mem_cons.mp (hCA_CB₂ (Multiset.mem_cons_self _ _)) with heq | hCB_C₂
    · exact lit_ne_of_litKey_ne (by simp [litKey, subst_ground_lang3, rank3, gA, gB, gC]) heq
    · have hlt := hD₂_lt rfl (Literal.pos tC tB) hCB_C₂ tC (Sym2.mem_mk_left _ _)
        (isGroundTerm_ofGroundTerm gC)
      simp only [tC, toGroundTerm_ofGroundTerm, ord3, rank3, gC] at hlt; omega
  set rawConc : Clause lang3 ℕ := Literal.mkPol pol tB (ofGroundTerm gt) ::ₘ (C₁ + C₂)
  have hgr_raw : IsGroundClause3 rawConc := by
    intro lit hlit u hu
    rcases Multiset.mem_cons.mp hlit with rfl | h12
    · simp only [Literal.mkPol_terms, Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> exact isGroundTerm_ofGroundTerm _
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · exact hgr_C₁ lit h1 u hu
      · exact hgr_C₂ lit h2 u hu
  change cxClauseInv (Clause.subst σ rawConc)
  rw [clause_subst_of_isGround3 hgr_raw]
  refine ⟨hgr_raw, ?_, ?_, ?_, ?_⟩
  · intro hmem
    rcases Multiset.mem_cons.mp hmem with heq | h12
    · cases pol
      · exact absurd (congrArg Literal.polarity heq) (by simp)
      · rcases hgt_cases with rfl | rfl
        · exact hnot_posA ⟨rfl, rfl⟩
        · exact lit_ne_of_litKey_ne (by simp [litKey, subst_ground_lang3, rank3, gA, gB]) heq
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · exact hnoBA₁ (Multiset.mem_cons_of_mem h1)
      · exact hnoBA₂ (Multiset.mem_cons_of_mem h2)
  · intro hmem
    rcases Multiset.mem_cons.mp hmem with heq | h12
    · cases pol
      · rcases hgt_cases with rfl | rfl <;>
          exact lit_ne_of_litKey_ne (by
            simp [litKey, subst_ground_lang3, rank3, gA, gB, gC]) heq
      · exact absurd (congrArg Literal.polarity heq) (by simp)
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · exact hnoCC₁ (Multiset.mem_cons_of_mem h1)
      · exact hnoCC₂ (Multiset.mem_cons_of_mem h2)
  · intro hmem
    rcases Multiset.mem_cons.mp hmem with heq | h12
    · cases pol
      · exact absurd (congrArg Literal.polarity heq) (by simp)
      · rcases hgt_cases with rfl | rfl
        · exact False.elim (hnot_posA ⟨rfl, rfl⟩)
        · exact False.elim (lit_ne_of_litKey_ne (by
            simp [litKey, subst_ground_lang3, rank3, gA, gB, gC]) heq)
    · rcases Multiset.mem_add.mp h12 with h1 | h2
      · have hlt := hD₁_lt (Literal.pos tC tA) h1 tC (Sym2.mem_mk_left _ _)
          (isGroundTerm_ofGroundTerm gC)
        simp only [tC, toGroundTerm_ofGroundTerm, ord3, rank3, gC] at hlt; omega
      · rcases Multiset.mem_cons.mp (hCA_CB₂ (Multiset.mem_cons_of_mem h2)) with heq | hCB_C₂
        · cases pol
          · exact absurd (congrArg Literal.polarity heq) (by simp)
          · have hlt := hD₂_lt rfl (Literal.pos tC tA) h2 tC (Sym2.mem_mk_left _ _)
              (isGroundTerm_ofGroundTerm gC)
            simp only [tC, toGroundTerm_ofGroundTerm, ord3, rank3, gC] at hlt; omega
        · exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hCB_C₂))
  · rcases Multiset.mem_cons.mp hg₁_mem with rfl | hg₁_C₁
    · exact False.elim (not_mem_cxGuardLits_of_key (by
        simp [litKey, rank3, gB, gC]) hg₁_guard)
    · exact ⟨g₁, Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hg₁_C₁)), hg₁_guard⟩

private lemma cxClauseInv_preserved_eqRes {P : PartialClause lang3 ℕ}
    {s t : lang3.Term ℕ} {C : Clause lang3 ℕ} {σ : Subst lang3 ℕ}
    (hP : P.clause = Literal.neg s t ::ₘ C) (hmgu : IsIdempotentMGU σ s t)
    (hinv : cxClauseInv P.clause) :
    cxClauseInv (Clause.subst σ C) := by
  obtain ⟨hgr, hnoBA, hnoCC, hCA_CB, ⟨g, hg_mem, hg_guard⟩⟩ := hinv
  rw [hP] at hgr hnoBA hnoCC hCA_CB hg_mem
  obtain ⟨hgr_st, hgr_C⟩ := isGround3_of_mem_cons hgr
  have hgr_s : IsGroundTerm s := hgr_st s (Sym2.mem_mk_left _ _)
  have hgr_t : IsGroundTerm t := hgr_st t (Sym2.mem_mk_right _ _)
  have hst : s = t := by
    have hu := hmgu.1.1
    rw [isUnifier_iff, ← ofGroundTerm_toGroundTerm s hgr_s, ← ofGroundTerm_toGroundTerm t hgr_t,
      subst_ofGround_eq, subst_ofGround_eq] at hu
    exact (ofGroundTerm_toGroundTerm s hgr_s).symm.trans
      (hu.trans (ofGroundTerm_toGroundTerm t hgr_t))
  subst hst
  rw [clause_subst_of_isGround3 hgr_C]
  refine ⟨hgr_C, fun h ↦ hnoBA (Multiset.mem_cons_of_mem h),
    fun h ↦ hnoCC (Multiset.mem_cons_of_mem h), fun h ↦ ?_, ?_⟩
  · rcases Multiset.mem_cons.mp (hCA_CB (Multiset.mem_cons_of_mem h)) with heq | hmem
    · exact absurd (congrArg Literal.polarity heq) (by simp)
    · exact hmem
  · rcases Multiset.mem_cons.mp hg_mem with rfl | hg_C
    · rcases ofGroundTerm_lang3_cases s hgr_s with rfl | rfl | rfl
      · exact False.elim (not_mem_cxGuardLits_of_key (by
          simp [litKey, rank3, gA]) hg_guard)
      · exact False.elim (not_mem_cxGuardLits_of_key (by
          simp [litKey, rank3, gB]) hg_guard)
      · exact False.elim (hnoCC (Multiset.mem_cons_self _ _))
    · exact ⟨g, hg_C, hg_guard⟩

private lemma cxClauseInv_preserved_eqFac {P : PartialClause lang3 ℕ}
    {s t s' t' : lang3.Term ℕ} {C : Clause lang3 ℕ} {σ : Subst lang3 ℕ}
    (hP : P.clause = Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ C)
    (hmgu : IsIdempotentMGU σ s s')
    (hc2 : ¬ struct3.SubstModels σ (struct3.geFormula t s))
    (hc3 : ¬ struct3.SubstModels σ (struct3.gtFormula t' t))
    (hinv : cxClauseInv P.clause) :
    cxClauseInv (Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C)) := by
  obtain ⟨hgr, hnoBA, hnoCC, hCA_CB, ⟨g, hg_mem, hg_guard⟩⟩ := hinv
  rw [hP] at hgr hnoBA hnoCC hCA_CB hg_mem
  obtain ⟨hgr_st, hgr_rest⟩ := isGround3_of_mem_cons hgr
  obtain ⟨hgr_s't', hgr_C⟩ := isGround3_of_mem_cons hgr_rest
  have hgr_s : IsGroundTerm s := hgr_st s (Sym2.mem_mk_left _ _)
  have hgr_t : IsGroundTerm t := hgr_st t (Sym2.mem_mk_right _ _)
  have hgr_s' : IsGroundTerm s' := hgr_s't' s' (Sym2.mem_mk_left _ _)
  have hgr_t' : IsGroundTerm t' := hgr_s't' t' (Sym2.mem_mk_right _ _)
  have hss' : s = s' := by
    have hu := hmgu.1.1
    rw [isUnifier_iff, ← ofGroundTerm_toGroundTerm s hgr_s, ← ofGroundTerm_toGroundTerm s' hgr_s',
      subst_ofGround_eq, subst_ofGround_eq] at hu
    exact (ofGroundTerm_toGroundTerm s hgr_s).symm.trans
      (hu.trans (ofGroundTerm_toGroundTerm s' hgr_s'))
  subst hss'
  have hgt_st : rank3 (toGroundTerm t hgr_t) < rank3 (toGroundTerm s hgr_s) := by
    rw [← ord3_gt_iff]
    rw [struct3.substModels_iff_groundModels] at hc2
    have ⟨ρ, hρ⟩ : ∃ ρ : ℕ → GroundTerm lang3,
        ¬ struct3.GroundModels (fun x ↦ (σ x).subst ρ) (struct3.geFormula t s) := by
      by_contra hall; push Not at hall; exact hc2 hall
    rw [struct3.groundModels_geFormula] at hρ
    have h1 : s.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm s hgr_s := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm s hgr_s]; exact subst_ground_lang3 _ _
    have h2 : t.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm t hgr_t := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm t hgr_t]; exact subst_ground_lang3 _ _
    rw [h1, h2] at hρ
    exact ord3.not_ge_iff_gt.mp hρ
  have hge_tt' : rank3 (toGroundTerm t' hgr_t') ≤ rank3 (toGroundTerm t hgr_t) := by
    rw [← ord3_ge_iff]
    rw [struct3.substModels_iff_groundModels] at hc3
    have ⟨ρ, hρ⟩ : ∃ ρ : ℕ → GroundTerm lang3,
        ¬ struct3.GroundModels (fun x ↦ (σ x).subst ρ) (struct3.gtFormula t' t) := by
      by_contra hall; push Not at hall; exact hc3 hall
    rw [struct3.groundModels_gtFormula] at hρ
    have h1 : t.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm t hgr_t := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm t hgr_t]; exact subst_ground_lang3 _ _
    have h2 : t'.subst (fun x ↦ (σ x).subst ρ) = toGroundTerm t' hgr_t' := by
      conv_lhs => rw [← ofGroundTerm_toGroundTerm t' hgr_t']; exact subst_ground_lang3 _ _
    rw [h1, h2] at hρ
    exact ord3.not_gt_iff_ge.mp hρ
  have hgr_raw : IsGroundClause3 (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C) := by
    intro lit hlit u hu
    rcases Multiset.mem_cons.mp hlit with rfl | hrest
    · exact hgr_st u hu
    · rcases Multiset.mem_cons.mp hrest with rfl | hC
      · simp only [Literal.neg_terms, Sym2.mem_iff] at hu
        rcases hu with rfl | rfl <;> assumption
      · exact hgr_C lit hC u hu
  rw [clause_subst_of_isGround3 hgr_raw]
  have hnoBA_step : Literal.pos s t ≠ Literal.pos tB tA →
      Literal.pos tB tA ∉ Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C := by
    intro hne h
    rcases Multiset.mem_cons.mp h with heq | hrest
    · exact hne heq.symm
    · rcases Multiset.mem_cons.mp hrest with heq | hC
      · exact absurd (congrArg Literal.polarity heq) (by simp)
      · exact hnoBA (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hC))
  have hnoCC_step : Literal.neg t t' ≠ Literal.neg tC tC →
      Literal.neg tC tC ∉ Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C := by
    intro hne h
    rcases Multiset.mem_cons.mp h with heq | hrest
    · exact absurd (congrArg Literal.polarity heq) (by simp)
    · rcases Multiset.mem_cons.mp hrest with heq | hC
      · exact hne heq.symm
      · exact hnoCC (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hC))
  rcases ofGroundTerm_lang3_cases s hgr_s with rfl | rfl | rfl <;>
    rcases ofGroundTerm_lang3_cases t hgr_t with rfl | rfl | rfl <;>
    rcases ofGroundTerm_lang3_cases t' hgr_t' with rfl | rfl | rfl
  all_goals
    try (simp only [tA, tB, tC, toGroundTerm_ofGroundTerm, rank3, gA, gB, gC] at hgt_st hge_tt'
         omega)
  · exact False.elim (hnoBA (Multiset.mem_cons_self _ _))
  · refine ⟨hgr_raw,
      hnoBA_step (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC])),
      hnoCC_step (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gC])),
      fun _ ↦ ?_, Literal.pos tC tA, Multiset.mem_cons_self _ _, by simp [cxGuardLits]⟩
    rcases Multiset.mem_cons.mp (hCA_CB (Multiset.mem_cons_self _ _)) with heq | hrest
    · exact False.elim (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC]) heq)
    · rcases Multiset.mem_cons.mp hrest with heq | hC
      · exact False.elim (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC]) heq)
      · exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hC)
  · exact ⟨hgr_raw,
      hnoBA_step (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC])),
      hnoCC_step (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC])),
      fun _ ↦ Multiset.mem_cons_self _ _,
      Literal.neg tB tA, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _),
      by simp [cxGuardLits]⟩
  · refine ⟨hgr_raw,
      hnoBA_step (lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC])),
      hnoCC_step (lit_ne_of_litKey_ne (by simp [litKey, rank3, gB, gC])),
      fun _ ↦ Multiset.mem_cons_self _ _, ?_⟩
    rcases Multiset.mem_cons.mp hg_mem with rfl | hrest
    · exact False.elim (not_mem_cxGuardLits_of_key (by simp [litKey, rank3, gB, gC]) hg_guard)
    · rcases Multiset.mem_cons.mp hrest with rfl | hg_C
      · exact False.elim (not_mem_cxGuardLits_of_key (by simp [litKey, rank3, gB, gC]) hg_guard)
      · exact ⟨g, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hg_C), hg_guard⟩

/-- For ANY literal selection function `sel` and ANY saturation `S` of `LiteralPaRCSingleEqFac`
(hence also `LiteralPaRC`) starting from `{c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}`, the empty clause
never occurs in `S_ω`. -/
theorem literal_parc_never_derives_empty (sel : SelectionFn lang3 ℕ)
    (S : Saturation struct3 (LiteralPaRCSingleEqFac struct3 sel))
    (hinit : ∀ P ∈ S.stage 0, P.clause ∈ ({cxC1, cxC2, cxC3} : Set (Clause lang3 ℕ))) :
    ∀ i : ℕ, PartialClause.ofClause (emptyClause : Clause lang3 ℕ) ∉ S.stage i := by
  have hall : ∀ i : ℕ, ∀ P ∈ S.stage i, cxClauseInv P.clause := by
    intro i
    induction i with
    | zero =>
      intro P hP
      rcases hinit P hP with h | h | h
      · rw [h]; exact cxClauseInv_init.1
      · rw [h]; exact cxClauseInv_init.2.1
      · rw [h]; exact cxClauseInv_init.2.2
    | succ i ih =>
      intro P hP
      rcases S.step i with ⟨ps, cs, σ, conc, hps, hinf, hnext⟩ | ⟨Q, R₂, hR₂, hQ, _, hnext⟩
      · rw [hnext] at hP
        rcases Set.mem_insert_iff.mp hP with rfl | hP'
        · cases hinf with
          | ofLiteral hlit =>
            cases hlit with
            | sup P₁ P₂ l r C₁ pol ctx l' t C₂ π σ hP₁ _ hP₂ _ _ hmgu _ hc3 hc4 hc5 hc6 _ _ =>
              exact cxClauseInv_preserved_sup hP₁ hP₂ hmgu hc3 hc4 hc5 hc6
                (ih P₁ (hps P₁ (by simp))) (ih P₂ (hps P₂ (by simp)))
            | eqRes P₀ s t C σ hP₀ _ hmgu _ =>
              exact cxClauseInv_preserved_eqRes hP₀ hmgu (ih P₀ (hps P₀ (by simp)))
            | eqFac P₀ s t s' t' C σ hP₀ _ _ hmgu hc2 hc3 _ _ =>
              exact cxClauseInv_preserved_eqFac hP₀ hmgu hc2 hc3 (ih P₀ (hps P₀ (by simp)))
          | eqFacSingle P₀ s t s' t' C σ hP₀ _ hmgu hc2 hc3 _ _ =>
            exact cxClauseInv_preserved_eqFac hP₀ hmgu hc2 hc3 (ih P₀ (hps P₀ (by simp)))
        · exact ih P hP'
      · rw [hnext] at hP
        rcases Set.mem_insert_iff.mp hP with rfl | ⟨hP', _⟩
        · exact ih Q hQ
        · exact ih P hP'
  intro i hmem
  obtain ⟨_, _, _, _, ⟨lit, hlit, _⟩⟩ := hall i _ hmem
  exact Multiset.notMem_zero lit hlit

/-! ### Explicit fair saturation refuting Figure 1 `LiteralPaRC` (`main.tex:380-382, 526-528`) -/

/-- Trivial redundancy formula chain `R_0 = ⊥`, `R_{i+1} = R_i ∨ ⊥`. -/
@[expose] def botChain : ℕ → RedundancyFormula lang3 ℕ
  | 0 => ⊥
  | n + 1 => botChain n ⊔ ⊥

/-- No variable occurs free in `botChain n`. -/
theorem hasFreeVar_botChain (n : ℕ) (x : ℕ) : ¬ HasFreeVar x (botChain n) := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro h
    change HasFreeVar x (((botChain n).imp ⊥).imp ⊥) at h
    rcases h with (h1 | h2) | h3
    · exact ih h1
    · exact h2
    · exact h3

/-- `⊥` is trivially admissible for every set of partial clauses and every clause. -/
theorem isAdmissible_bot (S : Set (PartialClause lang3 ℕ)) (C : Clause lang3 ℕ) :
    IsAdmissible struct3 S C ⊥ :=
  fun θ _ hmod ↦ False.elim (struct3.not_substModels_bot θ hmod)

/-- Partial clause `cxC2 \ botChain n`. -/
@[expose] def cxC2Bot (n : ℕ) : PartialClause lang3 ℕ where
  clause := cxC2
  formula := botChain n
  freeVars_subset x hx := False.elim (hasFreeVar_botChain n x hx)

/-- The clause component of `cxC2Bot n` is `cxC2`. -/
@[simp] theorem cxC2Bot_clause (n : ℕ) : (cxC2Bot n).clause = cxC2 := rfl

/-- The formula component of `cxC2Bot n` is `botChain n`. -/
@[simp] theorem cxC2Bot_formula (n : ℕ) : (cxC2Bot n).formula = botChain n := rfl

/-- Fair saturation of `{c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}` under Figure 1 `LiteralPaRC` with
`maximalSelection ord3`. -/
noncomputable def literalFairSat :
    Saturation (V := ℕ) struct3 (LiteralPaRC struct3 (maximalSelection (V := ℕ) ord3)) where
  stage n := {PartialClause.ofClause cxC1, cxC2Bot n, PartialClause.ofClause cxC3}
  init_bot P hP := by rcases hP with rfl | rfl | rfl <;> rfl
  step i := by
    right
    refine ⟨cxC2Bot i, ⊥, fun _ h ↦ False.elim h, by simp, isAdmissible_bot _ _, ?_⟩
    ext P
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have hne1 : PartialClause.ofClause cxC1 ≠ cxC2Bot i := by
      intro h; have := congrArg (fun Q ↦ Multiset.card Q.clause) h
      simp at this
    have hne3 : PartialClause.ofClause cxC3 ≠ cxC2Bot i := by
      intro h; have hc := congrArg PartialClause.clause h
      simp only [PartialClause.clause_ofClause, cxC2Bot_clause, cxC3, cxC2] at hc
      exact lit_ne_of_litKey_ne (by simp [litKey, rank3, gA, gB, gC])
        (Multiset.singleton_inj.mp hc)
    have heq_next : (cxC2Bot i).orFormula ⊥ (fun _ h ↦ False.elim h) = cxC2Bot (i + 1) := by
      ext <;> rfl
    rw [heq_next]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨Or.inl rfl, hne1⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inr rfl), hne3⟩
    · rintro (rfl | ⟨rfl | rfl | rfl, hne⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact False.elim (hne rfl)
      · exact Or.inr (Or.inr rfl)

private lemma not_maximalSelection_cxC1_cA :
    ¬ maximalSelection ord3 cxC1 (Literal.pos tC tA) := by
  rintro ⟨_, ρ, _, hmax⟩
  have hmem : (Literal.pos tC tB).subst ρ ∈ Clause.subst ρ cxC1 :=
    Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _)
  apply hmax _ hmem
  have h1 : (Literal.pos tC tB).subst ρ = Literal.pos gC gB := by simp
  have h2 : (Literal.pos tC tA).subst ρ = Literal.pos gC gA := by simp
  rw [h1, h2, Literal.pos_comm gC gB, Literal.pos_comm gC gA]
  exact ord3.litGt_pos_of_gt_left gt_gB_gA

private lemma literalFairSat_no_inference :
    ∀ ps cs σ conc, (∀ P ∈ ps, P ∈ literalFairSat.satUnion) →
      ¬ LiteralPaRC struct3 (maximalSelection ord3) ps cs σ conc := by
  intro ps cs σ conc hps hinf
  have hcl_mem : ∀ P ∈ ps, P.clause = cxC1 ∨ P.clause = cxC2 ∨ P.clause = cxC3 := by
    intro P hP
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hps P hP)
    rcases hi with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  cases hinf with
  | sup P₁ _ l r C₁ _ _ _ _ _ _ σ hP₁ _ _ _ _ _ _ hc3 _ hc5 _ _ _ =>
    rcases hcl_mem P₁ (by simp) with h1 | h2 | h3
    · exact cxC1_sup_blocked (h1.symm.trans hP₁) hc3 hc5
    · have hmem : Literal.pos l r ∈ cxC2 := h2 ▸ hP₁ ▸ Multiset.mem_cons_self _ _
      simp only [cxC2, Multiset.mem_singleton] at hmem
      exact absurd (congrArg Literal.polarity hmem) (by simp)
    · have hmem : Literal.pos l r ∈ cxC3 := h3 ▸ hP₁ ▸ Multiset.mem_cons_self _ _
      simp only [cxC3, Multiset.mem_singleton] at hmem
      exact absurd (congrArg Literal.polarity hmem) (by simp)
  | eqRes P₀ s t _ σ hP₀ _ hmgu _ =>
    rcases hcl_mem P₀ (by simp) with h1 | h2 | h3
    · have hmem : Literal.neg s t ∈ cxC1 := h1 ▸ hP₀ ▸ Multiset.mem_cons_self _ _
      simp only [cxC1, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
      rcases hmem with h | h <;>
        exact absurd (congrArg Literal.polarity h) (by simp)
    · have hmem : Literal.neg s t ∈ cxC2 := h2 ▸ hP₀ ▸ Multiset.mem_cons_self _ _
      simp only [cxC2, Multiset.mem_singleton] at hmem
      have hst : s.subst σ = t.subst σ := hmgu.1.1
      rcases Sym2.eq_iff.mp (congrArg Literal.terms hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [tC_subst, tB_subst] at hst; exact tTerm_lang3_ne.2.2 hst.symm
      · simp only [tC_subst, tB_subst] at hst; exact tTerm_lang3_ne.2.2 hst
    · have hmem : Literal.neg s t ∈ cxC3 := h3 ▸ hP₀ ▸ Multiset.mem_cons_self _ _
      simp only [cxC3, Multiset.mem_singleton] at hmem
      have hst : s.subst σ = t.subst σ := hmgu.1.1
      rcases Sym2.eq_iff.mp (congrArg Literal.terms hmem) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [tC_subst, tA_subst] at hst; exact tTerm_lang3_ne.2.1 hst.symm
      · simp only [tC_subst, tA_subst] at hst; exact tTerm_lang3_ne.2.1 hst
  | eqFac P₀ s t s' t' C _ hP₀ hsel₁ hsel₂ _ _ _ _ _ =>
    rcases hcl_mem P₀ (by simp) with h1 | h2 | h3
    · have hC0 : C = 0 := Multiset.card_eq_zero.mp (by
        have hc := congrArg Multiset.card (h1.symm.trans hP₀)
        simp only [cxC1, Multiset.card_cons, Multiset.card_zero] at hc; omega)
      rw [hC0] at hP₀
      have hmem_cA : Literal.pos tC tA ∈ Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ 0 := by
        rw [← hP₀, h1]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem_cA
      rcases hmem_cA with heq | heq
      · exact not_maximalSelection_cxC1_cA (h1 ▸ heq ▸ hsel₁)
      · exact not_maximalSelection_cxC1_cA (h1 ▸ heq ▸ hsel₂)
    · have := congrArg Multiset.card (h2.symm.trans hP₀); simp [cxC2] at this
    · have := congrArg Multiset.card (h3.symm.trans hP₀); simp [cxC3] at this

/-- `literalFairSat` is strongly fair (`IsFairUnion`), vacuously because no `LiteralPaRC`
inference is enabled from its clauses. -/
theorem literalFairSat_isFairUnion : literalFairSat.IsFairUnion :=
  fun ps cs σ conc _ hps hinf _ ↦ False.elim (literalFairSat_no_inference ps cs σ conc hps hinf)

/-- The initial clause set of `literalFairSat` is `{cxC1, cxC2, cxC3}`. -/
theorem literalFairSat_initialClauses :
    literalFairSat.initialClauses = ({cxC1, cxC2, cxC3} : Set (Clause lang3 ℕ)) := by
  ext C
  simp only [Saturation.mem_initialClauses, occursIn_iff, literalFairSat,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨PartialClause.ofClause cxC1, Or.inl rfl, rfl⟩
    · exact ⟨cxC2Bot 0, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨PartialClause.ofClause cxC3, Or.inr (Or.inr rfl), rfl⟩

/-- Refutation of literal Theorem 1 (`thm:parc:compl`, `main.tex:380-382`) under all standing
hypotheses of `arXiv:2505.22213`: `literalFairSat` is a fair (`IsFairUnion` and `IsFairAtStep`)
`LiteralPaRC` saturation with valid literal selection `maximalSelection ord3`, whose initial clause
set is unsatisfiable, yet `□ \ ⊥ ∉ Sᵢ` for all `i`. -/
theorem literal_completeness_false :
    ∃ (S : Saturation struct3 (LiteralPaRC struct3 (maximalSelection (V := ℕ) ord3))),
      IsValidSelection struct3.ord (maximalSelection (V := ℕ) ord3) ∧
      S.IsFairUnion ∧
      S.IsFairAtStep ∧
      ¬ Satisfiable S.initialClauses ∧
      ∀ i : ℕ, PartialClause.ofClause (emptyClause : Clause lang3 ℕ) ∉ S.stage i := by
  refine ⟨literalFairSat, isValidSelection_maximalSelection ord3, literalFairSat_isFairUnion,
    literalFairSat.isFairAtStep_of_isFairUnion literalFairSat_isFairUnion,
    literalFairSat_initialClauses ▸ cxInitSet_unsat, ?_⟩
  intro i hmem
  rcases hmem with h1 | h2 | h3
  · have := congrArg (fun P ↦ Multiset.card P.clause) h1; simp at this
  · have := congrArg (fun P ↦ Multiset.card P.clause) h2; simp at this
  · have := congrArg (fun P ↦ Multiset.card P.clause) h3; simp at this

/-- Refutation of literal `mainLemma` (`main.tex:526-528`) under all standing hypotheses of
`arXiv:2505.22213`: in `literalFairSat`, the literal term-indexed model `I_ω` is empty (`∅`),
and the persistent ground clause `c ≈ b ∨ c ≈ a ∈ S.Limit` is false in `QuotModel I_ω`. -/
theorem literal_mainLemma_false :
    ∃ (S : Saturation struct3 (LiteralPaRC struct3 (maximalSelection (V := ℕ) ord3)))
      (B : GroundClause lang3),
      IsValidSelection struct3.ord (maximalSelection (V := ℕ) ord3) ∧
      S.IsFairUnion ∧
      (∀ i : ℕ, PartialClause.ofClause (emptyClause : Clause lang3 ℕ) ∉ S.stage i) ∧
      literalRulesOmega (maximalSelection ord3) S = ∅ ∧
      B ∈ S.Limit ∧
      ¬ @Clause.GroundRealize lang3
          (QuotCarrier (literalRulesOmega (maximalSelection ord3) S))
          (QuotModel (literalRulesOmega (maximalSelection ord3) S)) B := by
  have hIempty : literalRulesOmega (maximalSelection ord3) literalFairSat = ∅ := by
    ext ⟨a, b⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hab
    have hm := literalRulesAt_mem_of_omega_ge (maximalSelection ord3) literalFairSat hab
      (ord3.ge_refl a)
    have ⟨_, _, ⟨_, P, l₁, r₁, C₁, ρ, hPω, hPc, _, hl₁, hr₁, hlr, hgtC₁, _, _⟩, _⟩ :=
      literalRulesAt_mem_spec (maximalSelection ord3) literalFairSat a a b hm
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hPω
    rcases hi with rfl | rfl | rfl
    · rcases cxC1_pos_cases hPc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have hlt := hgtC₁ (Literal.pos tC tA) (Multiset.mem_singleton_self _) tC
          (Sym2.mem_mk_left _ _)
        rw [← hl₁, show tC.subst ρ = gC from subst_ground_lang3 gC ρ] at hlt
        exact ord3.irrefl gC hlt
      · rw [show tB.subst ρ = gB from subst_ground_lang3 gB ρ] at hl₁
        rw [show tC.subst ρ = gC from subst_ground_lang3 gC ρ] at hr₁
        rw [← hl₁, ← hr₁] at hlr; exact ord3.asymm gt_gC_gB hlr
      · have hlt := hgtC₁ (Literal.pos tC tB) (Multiset.mem_singleton_self _) tC
          (Sym2.mem_mk_left _ _)
        rw [← hl₁, show tC.subst ρ = gC from subst_ground_lang3 gC ρ] at hlt
        exact ord3.irrefl gC hlt
      · rw [show tA.subst ρ = gA from subst_ground_lang3 gA ρ] at hl₁
        rw [show tC.subst ρ = gC from subst_ground_lang3 gC ρ] at hr₁
        rw [← hl₁, ← hr₁] at hlr; exact ord3.asymm gt_gC_gA hlr
    · change cxC2 = Literal.pos l₁ r₁ ::ₘ C₁ at hPc
      have hmem : Literal.pos l₁ r₁ ∈ cxC2 := hPc ▸ Multiset.mem_cons_self _ _
      simp only [cxC2, Multiset.mem_singleton] at hmem
      exact absurd (congrArg Literal.polarity hmem) (by simp)
    · change cxC3 = Literal.pos l₁ r₁ ::ₘ C₁ at hPc
      have hmem : Literal.pos l₁ r₁ ∈ cxC3 := hPc ▸ Multiset.mem_cons_self _ _
      simp only [cxC3, Multiset.mem_singleton] at hmem
      exact absurd (congrArg Literal.polarity hmem) (by simp)
  set B : GroundClause lang3 := Literal.pos gC gB ::ₘ Literal.pos gC gA ::ₘ 0
  have hBlim : B ∈ literalFairSat.Limit := by
    refine ⟨0, fun j _ ↦ ⟨PartialClause.ofClause cxC1, Or.inl rfl, ?_⟩⟩
    rw [PartialClause.mem_partialGroundInstances_iff]
    refine ⟨fun _ ↦ gA, ?_, ?_⟩
    · simp [cxC1, B]
    · let _ : lang3.Structure (GroundTerm lang3) := struct3.struct
      exact Formula.realize_bot.not.mpr not_false
  have hBfalse : ¬ @Clause.GroundRealize lang3 (QuotCarrier (∅ : GroundTRS lang3))
      (QuotModel (∅ : GroundTRS lang3)) B := by
    let _ : lang3.Structure (QuotCarrier (∅ : GroundTRS lang3)) := QuotModel ∅
    have heqv_eq : ∀ s t : GroundTerm lang3,
        Relation.EqvGen (RewriteStep (∅ : GroundTRS lang3)) s t → s = t := by
      intro s t h
      induction h with
      | rel _ _ hstep => obtain ⟨_, _, _, hm, _, _⟩ := hstep; exact False.elim hm
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    rw [Clause.groundRealize_cons, Clause.groundRealize_cons]
    rintro (h1 | h2 | h3)
    · exact groundTerm_lang3_ne.2.2
        (heqv_eq gC gB ((quotModel_pos_iff_eqvGen (∅ : GroundTRS lang3) gC gB).mp h1)).symm
    · exact groundTerm_lang3_ne.2.1
        (heqv_eq gC gA ((quotModel_pos_iff_eqvGen (∅ : GroundTRS lang3) gC gA).mp h2)).symm
    · exact Clause.not_realize_empty _ h3
  refine ⟨literalFairSat, B, isValidSelection_maximalSelection ord3, literalFairSat_isFairUnion,
    ?_, hIempty, hBlim, hIempty ▸ hBfalse⟩
  intro i hmem
  rcases hmem with h1 | h2 | h3
  · have := congrArg (fun P ↦ Multiset.card P.clause) h1; simp at this
  · have := congrArg (fun P ↦ Multiset.card P.clause) h2; simp at this
  · have := congrArg (fun P ↦ Multiset.card P.clause) h3; simp at this

end Papers.arxiv_2505_22213

end
