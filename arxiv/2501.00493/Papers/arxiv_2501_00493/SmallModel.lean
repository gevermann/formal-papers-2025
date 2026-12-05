module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Płaczek, "Complexity of
   Nonassociative Lambek Calculus with classical logic", arXiv:2501.00493,
   https://arxiv.org/abs/2501.00493, DOI: https://doi.org/10.4204/EPTCS.415.15. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00493.ResiduatedFrame
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Partial Valuations and the Finite Partial Submodel Property for BFNL

Under standard Lean axioms, this module formalizes partial valuations on partial residuated Boolean
algebras, the finite partial submodel property with explicit cardinality bound
`2 * (∑ s(Gᵢ ⇒ Cᵢ) + s(G ⇒ C)) + 4`, and universe invariance of finitary semantic consequence for
BFNL, following Section 4 (Definition `partial-val` and Part (1) of Theorem `EXPTIME`) of Płaczek
(`arXiv:2501.00493`, `example.tex`).

## Main definitions

- `Papers.arxiv_2501_00493.Formula.subformulas`, `Papers.arxiv_2501_00493.sequentListSize`,
  `Papers.arxiv_2501_00493.smallModelBound`: subformula closure and the small partial submodel
  cardinality bound `n = 2 * s + 4` (`example.tex:585-586`).
- `Papers.arxiv_2501_00493.IsPartialValuation`, `Papers.arxiv_2501_00493.PartialValuation`,
  `Papers.arxiv_2501_00493.SatisfiesPartialSequent`: partial valuations and sequent satisfaction
  on partial residuated Boolean algebras (Definition `partial-val`, `example.tex:561-576`).
- `Papers.arxiv_2501_00493.PartialRBA.transport`: transport of a `PartialRBA` structure across a
  carrier equivalence.

## Main results

- `Papers.arxiv_2501_00493.Formula.card_subformulas_le_size`: subformula count bound.
- `Papers.arxiv_2501_00493.partialValuation_eval_of_embedding`,
  `Papers.arxiv_2501_00493.not_entails_of_partial_countermodel`: Part (1.1) of Theorem `EXPTIME`
  (`example.tex:589`).
- `Papers.arxiv_2501_00493.exists_finPartialRBA_countermodel`: Part (1.2) of Theorem `EXPTIME`
  (`example.tex:591-604`).
- `Papers.arxiv_2501_00493.entails_iff_entails_type0`: Grothendieck universe invariance of BFNL
  semantic consequence.
- `Papers.arxiv_2501_00493.entails_iff_partialRBA_bounded`,
  `Papers.arxiv_2501_00493.entails_iff_finPartialRBA_bounded`: Part (1) of Theorem `EXPTIME`
  (`example.tex:585-605`).
-/

public section

namespace Papers.arxiv_2501_00493

open PaperLib

universe u v

/-! ### Subformula sets and small-model cardinality bound -/

/-- The finite set of all syntactic subformulas of a BFNL formula `a`. -/
@[expose]
def Formula.subformulas {V : Type*} [DecidableEq V] : Formula V → Finset (Formula V)
  | .var x => {.var x}
  | .one => {.one}
  | .top => {.top}
  | .bot => {.bot}
  | .neg a => insert (.neg a) a.subformulas
  | .prod a b => insert (.prod a b) (a.subformulas ∪ b.subformulas)
  | .ldiv a b => insert (.ldiv a b) (a.subformulas ∪ b.subformulas)
  | .rdiv a b => insert (.rdiv a b) (a.subformulas ∪ b.subformulas)
  | .inf a b => insert (.inf a b) (a.subformulas ∪ b.subformulas)
  | .sup a b => insert (.sup a b) (a.subformulas ∪ b.subformulas)

/-- Every formula belongs to its own set of subformulas. -/
theorem Formula.mem_subformulas_self {V : Type*} [DecidableEq V] (a : Formula V) :
    a ∈ a.subformulas := by
  cases a <;> simp [Formula.subformulas]

/-- Subformula membership is transitive: if `a ∈ b.subformulas`, then
`a.subformulas ⊆ b.subformulas`. -/
theorem Formula.subformulas_subset_of_mem {V : Type*} [DecidableEq V] {a b : Formula V}
    (h : a ∈ b.subformulas) : a.subformulas ⊆ b.subformulas := by
  induction b with
  | var _ | one | top | bot =>
    simp only [Formula.subformulas, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | neg _ ih =>
    simp only [Formula.subformulas, Finset.mem_insert] at h
    rcases h with rfl | hd
    · exact Finset.Subset.rfl
    · exact (ih hd).trans (Finset.subset_insert _ _)
  | prod _ _ ihd ihe | ldiv _ _ ihd ihe | rdiv _ _ ihd ihe
  | inf _ _ ihd ihe | sup _ _ ihd ihe =>
    simp only [Formula.subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hd | he
    · exact Finset.Subset.rfl
    · exact (ihd hd).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihe he).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- The number of distinct subformulas of `a` is at most its syntactic size `a.size`. -/
theorem Formula.card_subformulas_le_size {V : Type*} [DecidableEq V] (a : Formula V) :
    a.subformulas.card ≤ a.size := by
  induction a with
  | var _ | one | top | bot => simp [Formula.subformulas]
  | neg _ ih =>
    simp only [Formula.subformulas, Formula.size_neg]
    exact (Finset.card_insert_le _ _).trans (by omega)
  | prod d e ihd ihe | ldiv d e ihd ihe | rdiv d e ihd ihe
  | inf d e ihd ihe | sup d e ihd ihe =>
    simp only [Formula.subformulas, Formula.size_prod, Formula.size_ldiv, Formula.size_rdiv,
      Formula.size_inf, Formula.size_sup]
    refine (Finset.card_insert_le _ _).trans ?_
    have hunion := Finset.card_union_le d.subformulas e.subformulas
    omega

/-- Total syntactic size of a list of premise sequents `Φ` together with a goal sequent `g ⇒ c`. -/
@[expose]
def sequentListSize {V : Type*} (Φ : List (Formula V × Formula V)) (g c : Formula V) : ℕ :=
  (Φ.map fun p ↦ sequentSize p.1 p.2).sum + sequentSize g c

@[simp, grind =]
theorem sequentListSize_eq {V : Type*} (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    sequentListSize Φ g c = (Φ.map fun p ↦ sequentSize p.1 p.2).sum + sequentSize g c := rfl

/-- Explicit small partial submodel cardinality bound
`n = 2 * (∑ s(Gᵢ ⇒ Cᵢ) + s(G ⇒ C)) + 4` (`example.tex:586`). -/
@[expose]
def smallModelBound {V : Type*} (Φ : List (Formula V × Formula V)) (g c : Formula V) : ℕ :=
  2 * sequentListSize Φ g c + 4

@[simp, grind =]
theorem smallModelBound_eq {V : Type*} (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    smallModelBound Φ g c = 2 * sequentListSize Φ g c + 4 := rfl

/-! ### Partial valuations (Definition `partial-val`, `example.tex:561-576`) -/

/-- Predicate characterizing partial valuations `μ : Formula V → Option A.carrier` on a partial
residuated Boolean algebra `A` (Definition `partial-val`, `example.tex:561-574`). -/
@[expose]
def IsPartialValuation (A : PartialRBA.{u}) {V : Type v}
    (μ : Formula V → Option A.carrier) : Prop :=
  μ .top = some A.top ∧
  μ .bot = some A.bot ∧
  μ .one = some A.one ∧
  (∀ D E c, μ (.prod D E) = some c → ∃ d e, μ D = some d ∧ μ E = some e ∧ A.mul d e = some c) ∧
  (∀ D E c, μ (.ldiv D E) = some c →
    ∃ d e, μ D = some d ∧ μ E = some e ∧ A.ldiv d e = some c) ∧
  (∀ D E c, μ (.rdiv D E) = some c →
    ∃ d e, μ D = some d ∧ μ E = some e ∧ A.rdiv d e = some c) ∧
  (∀ D E c, μ (.inf D E) = some c → ∃ d e, μ D = some d ∧ μ E = some e ∧ A.inf d e = some c) ∧
  (∀ D E c, μ (.sup D E) = some c → ∃ d e, μ D = some d ∧ μ E = some e ∧ A.sup d e = some c) ∧
  (∀ D c, μ (.neg D) = some c → ∃ d, μ D = some d ∧ A.neg d = some c)

/-- Bundled partial valuation into a partial residuated Boolean algebra `A`. -/
structure PartialValuation (A : PartialRBA.{u}) (V : Type v) where
  /-- Underlying partial map from formulas into `A.carrier`. -/
  toFun : Formula V → Option A.carrier
  /-- Proof that `toFun` satisfies the partial valuation conditions. -/
  isPartialValuation : IsPartialValuation A toFun

/-- Satisfaction of a formula sequent `g ⇒ c` under a partial valuation `μ` in `A`
(`example.tex:575-576`): both `μ g` and `μ c` are defined and `μ g ≤ μ c` in `A`. -/
@[expose]
def SatisfiesPartialSequent (A : PartialRBA.{u}) {V : Type v}
    (μ : Formula V → Option A.carrier) (g c : Formula V) : Prop :=
  ∃ gv cv, μ g = some gv ∧ μ c = some cv ∧ A.le gv cv

/-- Characterization of `SatisfiesPartialSequent`. -/
theorem satisfiesPartialSequent_iff (A : PartialRBA.{u}) {V : Type v}
    (μ : Formula V → Option A.carrier) (g c : Formula V) :
    SatisfiesPartialSequent A μ g c ↔
      ∃ gv cv, μ g = some gv ∧ μ c = some cv ∧ A.le gv cv := by
  rfl

/-! ### Lifting partial countermodels along embeddings (Theorem `EXPTIME`, Part 1.1) -/

/-- Any total variable valuation `v : V → A'` extending `e.toFun ∘ μ` agrees with `e.toFun ∘ μ` on
every formula where `μ` is defined. -/
theorem partialValuation_eval_of_embedding {A : PartialRBA.{u}} {A' : Type v}
    [ResiduatedBooleanAlgebra A'] (e : A.Embedding A') {V : Type*}
    {μ : Formula V → Option A.carrier} (hμ : IsPartialValuation A μ) (v : V → A')
    (hv : ∀ x a, μ (.var x) = some a → v x = e.toFun a) :
    ∀ D : Formula V, ∀ d : A.carrier, μ D = some d → D.eval v = e.toFun d := by
  rcases hμ with ⟨htop, hbot, hone, hprod, hldiv, hrdiv, hinf, hsup, hneg⟩
  intro D
  induction D with
  | var x => intro d hd; exact hv x d hd
  | one =>
    intro d hd; have h1 : d = A.one := Option.some.inj (hd.symm.trans hone)
    subst h1; exact e.map_one.symm
  | top =>
    intro d hd; have ht : d = A.top := Option.some.inj (hd.symm.trans htop)
    subst ht; exact e.map_top.symm
  | bot =>
    intro d hd; have hb : d = A.bot := Option.some.inj (hd.symm.trans hbot)
    subst hb; exact e.map_bot.symm
  | neg D ih =>
    intro c hc; obtain ⟨d, hd, hnd⟩ := hneg D c hc
    simp only [Formula.eval_neg, ih d hd, e.map_neg d c hnd]
  | prod D E ihD ihE =>
    intro c hc; obtain ⟨d, f, hd, hf, hmul⟩ := hprod D E c hc
    simp only [Formula.eval_prod, ihD d hd, ihE f hf, e.map_mul d f c hmul]
  | ldiv D E ihD ihE =>
    intro c hc; obtain ⟨d, f, hd, hf, hld⟩ := hldiv D E c hc
    simp only [Formula.eval_ldiv, ihD d hd, ihE f hf, e.map_ldiv d f c hld]
  | rdiv D E ihD ihE =>
    intro c hc; obtain ⟨d, f, hd, hf, hrd⟩ := hrdiv D E c hc
    simp only [Formula.eval_rdiv, ihD d hd, ihE f hf, e.map_rdiv d f c hrd]
  | inf D E ihD ihE =>
    intro c hc; obtain ⟨d, f, hd, hf, hinf'⟩ := hinf D E c hc
    simp only [Formula.eval_inf, ihD d hd, ihE f hf, e.map_inf d f c hinf']
  | sup D E ihD ihE =>
    intro c hc; obtain ⟨d, f, hd, hf, hsup'⟩ := hsup D E c hc
    simp only [Formula.eval_sup, ihD d hd, ihE f hf, e.map_sup d f c hsup']

/-- Part (1.1) of Theorem `EXPTIME` (`example.tex:589`): if a partial residuated Boolean algebra
`A` embeds into a total residuated Boolean algebra `A'` and a partial valuation `μ` on `A`
satisfies all premises in `Φ` while defining `μ g` and `μ c` with `¬ A.le gv cv`, then `Φ` does not
entail `g ⇒ c`. -/
theorem not_entails_of_partial_countermodel {A : PartialRBA.{u}} {A' : Type v}
    [ResiduatedBooleanAlgebra A'] (e : A.Embedding A') {V : Type*}
    {Φ : List (Formula V × Formula V)} {g c : Formula V}
    {μ : Formula V → Option A.carrier} (hμ : IsPartialValuation A μ)
    (hΦ : ∀ p ∈ Φ, SatisfiesPartialSequent A μ p.1 p.2)
    {gv cv : A.carrier} (hg : μ g = some gv) (hc : μ c = some cv) (hnot : ¬ A.le gv cv) :
    ¬ Entails.{v} Φ g c := by
  intro hent
  let val : V → A' := fun x ↦ match μ (.var x) with | some a => e.toFun a | none => 1
  have hval : ∀ x a, μ (.var x) = some a → val x = e.toFun a := by
    intro x a ha
    simp [val, ha]
  have heval := partialValuation_eval_of_embedding e hμ val hval
  have hprem : ∀ p ∈ Φ, p.1.eval val ≤ p.2.eval val := by
    intro p hp
    obtain ⟨pv₁, pv₂, hp₁, hp₂, hle⟩ := hΦ p hp
    rw [heval p.1 pv₁ hp₁, heval p.2 pv₂ hp₂]
    exact (e.map_le_iff pv₁ pv₂).mpr hle
  have hconc : g.eval val ≤ c.eval val := hent A' val hprem
  rw [heval g gv hg, heval c cv hc] at hconc
  exact hnot ((e.map_le_iff gv cv).mp hconc)

/-! ### Finite partial submodel extraction (Theorem `EXPTIME`, Part 1.2) -/

/-- Subformula closure set of `(Φ, g, c)`. -/
@[expose]
def subformulaSet {V : Type*} [DecidableEq V]
    (Φ : List (Formula V × Formula V)) (g c : Formula V) : Finset (Formula V) :=
  (Φ.foldr (fun p acc ↦ p.1.subformulas ∪ p.2.subformulas ∪ acc) ∅) ∪
    (g.subformulas ∪ c.subformulas)

/-- The cardinality of `subformulaSet Φ g c` is at most `sequentListSize Φ g c`. -/
theorem card_subformulaSet_le {V : Type*} [DecidableEq V]
    (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    (subformulaSet Φ g c).card ≤ sequentListSize Φ g c := by
  have hfold : ∀ (Ψ : List (Formula V × Formula V)),
      (Ψ.foldr (fun (p : Formula V × Formula V) acc ↦
        p.1.subformulas ∪ p.2.subformulas ∪ acc) ∅).card ≤
        (Ψ.map fun p ↦ sequentSize p.1 p.2).sum := by
    intro Ψ
    induction Ψ with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have h1 := Finset.card_union_le (p.1.subformulas ∪ p.2.subformulas)
        (ps.foldr (fun q acc ↦ q.1.subformulas ∪ q.2.subformulas ∪ acc) ∅)
      have h2 := Finset.card_union_le p.1.subformulas p.2.subformulas
      have hp1 := p.1.card_subformulas_le_size
      have hp2 := p.2.card_subformulas_le_size
      have hps : sequentSize p.1 p.2 = p.1.size + p.2.size := rfl
      omega
  unfold subformulaSet
  rw [sequentListSize_eq, sequentSize_eq]
  have h1 := Finset.card_union_le
    (Φ.foldr (fun p acc ↦ p.1.subformulas ∪ p.2.subformulas ∪ acc) ∅)
    (g.subformulas ∪ c.subformulas)
  have h2 := Finset.card_union_le g.subformulas c.subformulas
  have hf := hfold Φ
  have hg := g.card_subformulas_le_size
  have hc := c.card_subformulas_le_size
  omega

/-- Every premise formula in `Φ` belongs to `subformulaSet Φ g c`. -/
theorem mem_subformulaSet_of_mem_list {V : Type*} [DecidableEq V]
    {Φ : List (Formula V × Formula V)} {g c : Formula V} {p : Formula V × Formula V}
    (hp : p ∈ Φ) : p.1 ∈ subformulaSet Φ g c ∧ p.2 ∈ subformulaSet Φ g c := by
  have hfold : ∀ (Ψ : List (Formula V × Formula V)), p ∈ Ψ →
      p.1 ∈ Ψ.foldr (fun q acc ↦ q.1.subformulas ∪ q.2.subformulas ∪ acc) ∅ ∧
      p.2 ∈ Ψ.foldr (fun q acc ↦ q.1.subformulas ∪ q.2.subformulas ∪ acc) ∅ := by
    intro Ψ hΨ
    induction Ψ with
    | nil => cases hΨ
    | cons q qs ih =>
      simp only [List.mem_cons] at hΨ
      simp only [List.foldr_cons, Finset.mem_union]
      rcases hΨ with rfl | hΨ
      · exact ⟨Or.inl (Or.inl p.1.mem_subformulas_self),
          Or.inl (Or.inr p.2.mem_subformulas_self)⟩
      · exact ⟨Or.inr (ih hΨ).1, Or.inr (ih hΨ).2⟩
  obtain ⟨h1, h2⟩ := hfold Φ hp
  exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_left _ h2⟩

/-- `subformulaSet Φ g c` is closed under taking syntactic subformulas. -/
theorem subformulas_subset_subformulaSet {V : Type*} [DecidableEq V]
    {Φ : List (Formula V × Formula V)} {g c D : Formula V} (hD : D ∈ subformulaSet Φ g c) :
    D.subformulas ⊆ subformulaSet Φ g c := by
  have hfold : ∀ (Ψ : List (Formula V × Formula V)),
      D ∈ Ψ.foldr (fun q acc ↦ q.1.subformulas ∪ q.2.subformulas ∪ acc) ∅ →
      D.subformulas ⊆ Ψ.foldr (fun q acc ↦ q.1.subformulas ∪ q.2.subformulas ∪ acc) ∅ := by
    intro Ψ hΨ
    induction Ψ with
    | nil => simp at hΨ
    | cons _ _ ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hΨ ⊢
      rcases hΨ with (h1 | h2) | h3
      · exact (Formula.subformulas_subset_of_mem h1).trans
          (Finset.subset_union_left.trans Finset.subset_union_left)
      · exact (Formula.subformulas_subset_of_mem h2).trans
          (Finset.subset_union_right.trans Finset.subset_union_left)
      · exact (ih h3).trans Finset.subset_union_right
  simp only [subformulaSet, Finset.mem_union] at hD
  rcases hD with h1 | h2 | h3
  · exact (hfold Φ h1).trans Finset.subset_union_left
  · exact (Formula.subformulas_subset_of_mem h2).trans
      (Finset.subset_union_left.trans Finset.subset_union_right)
  · exact (Formula.subformulas_subset_of_mem h3).trans
      (Finset.subset_union_right.trans Finset.subset_union_right)

/-- Subformula closure set `T` (`example.tex:593`), adjoining `1`, `⊤`, and `⊥` to
`subformulaSet Φ g c`. -/
@[expose]
def formulaClosureSet {V : Type*} [DecidableEq V]
    (Φ : List (Formula V × Formula V)) (g c : Formula V) : Finset (Formula V) :=
  subformulaSet Φ g c ∪ {.one, .top, .bot}

/-- `formulaClosureSet Φ g c` is downward closed under all formula constructors. -/
theorem formulaClosureSet_closed {V : Type*} [DecidableEq V]
    {Φ : List (Formula V × Formula V)} {g c : Formula V} :
    (∀ D, Formula.neg D ∈ formulaClosureSet Φ g c → D ∈ formulaClosureSet Φ g c) ∧
    (∀ D E, Formula.prod D E ∈ formulaClosureSet Φ g c →
      D ∈ formulaClosureSet Φ g c ∧ E ∈ formulaClosureSet Φ g c) ∧
    (∀ D E, Formula.ldiv D E ∈ formulaClosureSet Φ g c →
      D ∈ formulaClosureSet Φ g c ∧ E ∈ formulaClosureSet Φ g c) ∧
    (∀ D E, Formula.rdiv D E ∈ formulaClosureSet Φ g c →
      D ∈ formulaClosureSet Φ g c ∧ E ∈ formulaClosureSet Φ g c) ∧
    (∀ D E, Formula.inf D E ∈ formulaClosureSet Φ g c →
      D ∈ formulaClosureSet Φ g c ∧ E ∈ formulaClosureSet Φ g c) ∧
    (∀ D E, Formula.sup D E ∈ formulaClosureSet Φ g c →
      D ∈ formulaClosureSet Φ g c ∧ E ∈ formulaClosureSet Φ g c) := by
  have hsub : ∀ {X : Formula V}, X ∈ formulaClosureSet Φ g c →
      X.subformulas ⊆ formulaClosureSet Φ g c := by
    intro X hX
    simp only [formulaClosureSet, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hX
    rcases hX with hS | rfl | rfl | rfl
    · exact (subformulas_subset_subformulaSet hS).trans Finset.subset_union_left
    · intro y hy
      simp only [Formula.subformulas, Finset.mem_singleton] at hy
      subst hy
      simp [formulaClosureSet]
    · intro y hy
      simp only [Formula.subformulas, Finset.mem_singleton] at hy
      subst hy
      simp [formulaClosureSet]
    · intro y hy
      simp only [Formula.subformulas, Finset.mem_singleton] at hy
      subst hy
      simp [formulaClosureSet]
  refine ⟨fun _ h ↦ hsub h ?_, fun _ _ h ↦ ⟨hsub h ?_, hsub h ?_⟩,
    fun _ _ h ↦ ⟨hsub h ?_, hsub h ?_⟩, fun _ _ h ↦ ⟨hsub h ?_, hsub h ?_⟩,
    fun _ _ h ↦ ⟨hsub h ?_, hsub h ?_⟩, fun _ _ h ↦ ⟨hsub h ?_, hsub h ?_⟩⟩
  all_goals simp [Formula.subformulas, Formula.mem_subformulas_self]

private def carrierFinset {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) : Finset A' :=
  ((subformulaSet Φ g c).image (Formula.eval v) ∪
    (subformulaSet Φ g c).image (fun D ↦ (D.eval v)ᶜ)) ∪
    {1, (1 : A')ᶜ, ⊤, ⊥}

private lemma card_carrierFinset_le {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    (carrierFinset v Φ g c).card ≤ smallModelBound Φ g c := by
  unfold carrierFinset
  rw [smallModelBound_eq]
  have h1 := Finset.card_union_le
    ((subformulaSet Φ g c).image (Formula.eval v) ∪
      (subformulaSet Φ g c).image (fun D ↦ (D.eval v)ᶜ))
    ({1, (1 : A')ᶜ, ⊤, ⊥} : Finset A')
  have h2 := Finset.card_union_le
    ((subformulaSet Φ g c).image (Formula.eval v))
    ((subformulaSet Φ g c).image (fun D ↦ (D.eval v)ᶜ))
  have himg1 := Finset.card_image_le (s := subformulaSet Φ g c) (f := Formula.eval v)
  have himg2 := Finset.card_image_le (s := subformulaSet Φ g c) (f := fun D ↦ (D.eval v)ᶜ)
  have hconst : ({1, (1 : A')ᶜ, ⊤, ⊥} : Finset A').card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  have hsub := card_subformulaSet_le Φ g c
  omega

private lemma eval_mem_carrierFinset {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    {Φ : List (Formula V × Formula V)} {g c D : Formula V}
    (hD : D ∈ formulaClosureSet Φ g c) :
    D.eval v ∈ carrierFinset v Φ g c := by
  simp only [formulaClosureSet, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hD
  unfold carrierFinset
  rcases hD with hS | rfl | rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hS))
  · simp
  · simp
  · simp

private lemma compl_mem_carrierFinset {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    {Φ : List (Formula V × Formula V)} {g c : Formula V} {x : A'}
    (hx : x ∈ carrierFinset v Φ g c) :
    xᶜ ∈ carrierFinset v Φ g c := by
  unfold carrierFinset at hx ⊢
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton] at hx ⊢
  rcases hx with (⟨D, hD, rfl⟩ | ⟨D, hD, rfl⟩) | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inr ⟨D, hD, rfl⟩)
  · rw [compl_compl]
    exact Or.inl (Or.inl ⟨D, hD, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [compl_compl]
    exact Or.inr (Or.inl rfl)
  · rw [compl_top]
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · rw [compl_bot]
    exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

private abbrev inducedSubPartialRBA {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) : PartialRBA.{u} where
  carrier := {x : A' // x ∈ carrierFinset v Φ g c}
  mul x y := if h : x.1 * y.1 ∈ carrierFinset v Φ g c then some ⟨x.1 * y.1, h⟩ else none
  ldiv x y := if h : PaperLib.ResiduatedGroupoid.ldiv x.1 y.1 ∈ carrierFinset v Φ g c then
    some ⟨PaperLib.ResiduatedGroupoid.ldiv x.1 y.1, h⟩ else none
  rdiv x y := if h : PaperLib.ResiduatedGroupoid.rdiv x.1 y.1 ∈ carrierFinset v Φ g c then
    some ⟨PaperLib.ResiduatedGroupoid.rdiv x.1 y.1, h⟩ else none
  sup x y := if h : x.1 ⊔ y.1 ∈ carrierFinset v Φ g c then some ⟨x.1 ⊔ y.1, h⟩ else none
  inf x y := if h : x.1 ⊓ y.1 ∈ carrierFinset v Φ g c then some ⟨x.1 ⊓ y.1, h⟩ else none
  neg x := some ⟨x.1ᶜ, compl_mem_carrierFinset v x.2⟩
  one := ⟨1, by unfold carrierFinset; simp⟩
  top := ⟨⊤, by unfold carrierFinset; simp⟩
  bot := ⟨⊥, by unfold carrierFinset; simp⟩
  leRel := {p | p.1.1 ≤ p.2.1}

private lemma inducedSubEmbedding_map_aux {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] {v : V → A'}
    {Φ : List (Formula V × Formula V)} {g c : Formula V}
    {z : {x : A' // x ∈ carrierFinset v Φ g c}} {w : A'}
    (h : (if h : w ∈ carrierFinset v Φ g c then some ⟨w, h⟩ else none) = some z) :
    z.1 = w := by
  split_ifs at h
  exact (congrArg Subtype.val (Option.some.inj h)).symm

private def inducedSubEmbedding {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    (inducedSubPartialRBA v Φ g c).Embedding A' where
  toFun x := x.1
  injective := Subtype.val_injective
  map_one := rfl
  map_top := rfl
  map_bot := rfl
  map_mul _ _ _ hz := inducedSubEmbedding_map_aux hz
  map_ldiv _ _ _ hz := inducedSubEmbedding_map_aux hz
  map_rdiv _ _ _ hz := inducedSubEmbedding_map_aux hz
  map_sup _ _ _ hz := inducedSubEmbedding_map_aux hz
  map_inf _ _ _ hz := inducedSubEmbedding_map_aux hz
  map_neg _ _ hz := (congrArg Subtype.val (Option.some.inj hz)).symm
  map_le_iff _ _ := Iff.rfl

private lemma inducedSubPartialRBA_hasTotalNeg {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    (inducedSubPartialRBA v Φ g c).HasTotalNeg := by
  intro x
  refine ⟨⟨x.1ᶜ, compl_mem_carrierFinset v x.2⟩, rfl, ?_, ?_⟩
  · change (if h : x.1 ⊔ x.1ᶜ ∈ carrierFinset v Φ g c then some ⟨x.1 ⊔ x.1ᶜ, h⟩ else none) =
      some (inducedSubPartialRBA v Φ g c).top
    have htop : x.1 ⊔ x.1ᶜ ∈ carrierFinset v Φ g c := by
      rw [sup_compl_eq_top]; exact (inducedSubPartialRBA v Φ g c).top.2
    rw [dite_eq_left_of_eq_true (eq_true htop)]
    exact congrArg some (Subtype.ext sup_compl_eq_top)
  · change (if h : x.1 ⊓ x.1ᶜ ∈ carrierFinset v Φ g c then some ⟨x.1 ⊓ x.1ᶜ, h⟩ else none) =
      some (inducedSubPartialRBA v Φ g c).bot
    have hbot : x.1 ⊓ x.1ᶜ ∈ carrierFinset v Φ g c := by
      rw [inf_compl_eq_bot]; exact (inducedSubPartialRBA v Φ g c).bot.2
    rw [dite_eq_left_of_eq_true (eq_true hbot)]
    exact congrArg some (Subtype.ext inf_compl_eq_bot)

private lemma inducedSubPartialRBA_hasUnitMul {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    (inducedSubPartialRBA v Φ g c).HasUnitMul := by
  intro x
  constructor
  · change (if h : (1 : A') * x.1 ∈ carrierFinset v Φ g c then
      some ⟨(1 : A') * x.1, h⟩ else none) = some x
    have h1 : (1 : A') * x.1 ∈ carrierFinset v Φ g c := by
      rw [PaperLib.UnitalResiduatedGroupoid.one_mul_eq]; exact x.2
    rw [dite_eq_left_of_eq_true (eq_true h1)]
    exact congrArg some (Subtype.ext (PaperLib.UnitalResiduatedGroupoid.one_mul_eq x.1))
  · change (if h : x.1 * (1 : A') ∈ carrierFinset v Φ g c then
      some ⟨x.1 * (1 : A'), h⟩ else none) = some x
    have h2 : x.1 * (1 : A') ∈ carrierFinset v Φ g c := by
      rw [PaperLib.UnitalResiduatedGroupoid.mul_one_eq]; exact x.2
    rw [dite_eq_left_of_eq_true (eq_true h2)]
    exact congrArg some (Subtype.ext (PaperLib.UnitalResiduatedGroupoid.mul_one_eq x.1))

private def inducedSubVal {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    Formula V → Option (inducedSubPartialRBA v Φ g c).carrier :=
  fun D ↦ if h : D ∈ formulaClosureSet Φ g c then
    some ⟨D.eval v, eval_mem_carrierFinset v h⟩ else none

private lemma inducedSubVal_bin_aux {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    {Φ : List (Formula V × Formula V)} {g c : Formula V}
    {fF : Formula V → Formula V → Formula V} {opA : A' → A' → A'}
    {opB : (inducedSubPartialRBA v Φ g c).carrier →
      (inducedSubPartialRBA v Φ g c).carrier →
      Option (inducedSubPartialRBA v Φ g c).carrier}
    (hf : ∀ D E, (fF D E).eval v = opA (D.eval v) (E.eval v))
    (hcl : ∀ D E, fF D E ∈ formulaClosureSet Φ g c →
      D ∈ formulaClosureSet Φ g c ∧ E ∈ formulaClosureSet Φ g c)
    (hop : ∀ x y, opB x y = if h : opA x.1 y.1 ∈ carrierFinset v Φ g c then
      some ⟨opA x.1 y.1, h⟩ else none)
    {D E : Formula V} {z : (inducedSubPartialRBA v Φ g c).carrier}
    (hz : inducedSubVal v Φ g c (fF D E) = some z) :
    ∃ d e, inducedSubVal v Φ g c D = some d ∧
      inducedSubVal v Φ g c E = some e ∧ opB d e = some z := by
  unfold inducedSubVal at hz
  split_ifs at hz with hDE
  obtain ⟨hD, hE⟩ := hcl D E hDE
  refine ⟨⟨D.eval v, eval_mem_carrierFinset v hD⟩, ⟨E.eval v, eval_mem_carrierFinset v hE⟩,
    ?_, ?_, ?_⟩
  · unfold inducedSubVal; rw [dite_eq_left_of_eq_true (eq_true hD)]
  · unfold inducedSubVal; rw [dite_eq_left_of_eq_true (eq_true hE)]
  · rw [hop ⟨D.eval v, eval_mem_carrierFinset v hD⟩ ⟨E.eval v, eval_mem_carrierFinset v hE⟩]
    have hmem : opA (D.eval v) (E.eval v) ∈ carrierFinset v Φ g c := by
      rw [← hf D E]; exact eval_mem_carrierFinset v hDE
    rw [dite_eq_left_of_eq_true (eq_true hmem)]
    have hz' := Option.some.inj hz
    subst hz'
    exact congrArg some (Subtype.ext (hf D E).symm)

private lemma inducedSubVal_isPartialValuation {V : Type*} [DecidableEq V] {A' : Type u}
    [ResiduatedBooleanAlgebra A'] [DecidableEq A'] (v : V → A')
    (Φ : List (Formula V × Formula V)) (g c : Formula V) :
    IsPartialValuation (inducedSubPartialRBA v Φ g c) (inducedSubVal v Φ g c) := by
  have hcl := formulaClosureSet_closed (Φ := Φ) (g := g) (c := c)
  have htop_mem : Formula.top ∈ formulaClosureSet Φ g c := by simp [formulaClosureSet]
  have hbot_mem : Formula.bot ∈ formulaClosureSet Φ g c := by simp [formulaClosureSet]
  have hone_mem : Formula.one ∈ formulaClosureSet Φ g c := by simp [formulaClosureSet]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold inducedSubVal; rw [dite_eq_left_of_eq_true (eq_true htop_mem)]; rfl
  · unfold inducedSubVal; rw [dite_eq_left_of_eq_true (eq_true hbot_mem)]; rfl
  · unfold inducedSubVal; rw [dite_eq_left_of_eq_true (eq_true hone_mem)]; rfl
  · exact fun _ _ _ hz ↦ inducedSubVal_bin_aux v (fun _ _ ↦ rfl) hcl.2.1 (fun _ _ ↦ rfl) hz
  · exact fun _ _ _ hz ↦ inducedSubVal_bin_aux v (fun _ _ ↦ rfl) hcl.2.2.1 (fun _ _ ↦ rfl) hz
  · exact fun _ _ _ hz ↦ inducedSubVal_bin_aux v (fun _ _ ↦ rfl) hcl.2.2.2.1 (fun _ _ ↦ rfl) hz
  · exact fun _ _ _ hz ↦ inducedSubVal_bin_aux v (fun _ _ ↦ rfl) hcl.2.2.2.2.1 (fun _ _ ↦ rfl) hz
  · exact fun _ _ _ hz ↦ inducedSubVal_bin_aux v (fun _ _ ↦ rfl) hcl.2.2.2.2.2 (fun _ _ ↦ rfl) hz
  · intro D z hz
    unfold inducedSubVal at hz
    split_ifs at hz with hD
    have hD' := hcl.1 D hD
    refine ⟨⟨D.eval v, eval_mem_carrierFinset v hD'⟩, ?_, ?_⟩
    · unfold inducedSubVal; rw [dite_eq_left_of_eq_true (eq_true hD')]
    · exact hz

/-! ### Transporting partial RBAs across carrier equivalences and universes -/

/-- Transport a `PartialRBA` structure along a carrier equivalence `e : α ≃ B.carrier`. -/
abbrev PartialRBA.transport (B : PartialRBA.{u}) {α : Type v} (e : α ≃ B.carrier) :
    PartialRBA.{v} where
  carrier := α
  mul a b := (B.mul (e a) (e b)).map e.symm
  ldiv a b := (B.ldiv (e a) (e b)).map e.symm
  rdiv a b := (B.rdiv (e a) (e b)).map e.symm
  sup a b := (B.sup (e a) (e b)).map e.symm
  inf a b := (B.inf (e a) (e b)).map e.symm
  neg a := (B.neg (e a)).map e.symm
  one := e.symm B.one
  top := e.symm B.top
  bot := e.symm B.bot
  leRel := {p | B.le (e p.1) (e p.2)}

/-- Composing an embedding `emb : B.Embedding A'` with a carrier equivalence `e : α ≃ B.carrier`
yields an embedding of `B.transport e` into `A'`. -/
def PartialRBA.Embedding.compEquiv {B : PartialRBA.{u}} {A' : Type*}
    [ResiduatedBooleanAlgebra A'] (emb : B.Embedding A') {α : Type v} (e : α ≃ B.carrier) :
    (B.transport e).Embedding A' where
  toFun a := emb.toFun (e a)
  injective := emb.injective.comp e.injective
  map_one := by simp [emb.map_one]
  map_top := by simp [emb.map_top]
  map_bot := by simp [emb.map_bot]
  map_mul _ _ _ hc := by
    rcases Option.map_eq_some_iff.mp hc with ⟨d, hd, hde⟩
    subst hde; simpa using emb.map_mul _ _ d hd
  map_ldiv _ _ _ hc := by
    rcases Option.map_eq_some_iff.mp hc with ⟨d, hd, hde⟩
    subst hde; simpa using emb.map_ldiv _ _ d hd
  map_rdiv _ _ _ hc := by
    rcases Option.map_eq_some_iff.mp hc with ⟨d, hd, hde⟩
    subst hde; simpa using emb.map_rdiv _ _ d hd
  map_sup _ _ _ hc := by
    rcases Option.map_eq_some_iff.mp hc with ⟨d, hd, hde⟩
    subst hde; simpa using emb.map_sup _ _ d hd
  map_inf _ _ _ hc := by
    rcases Option.map_eq_some_iff.mp hc with ⟨d, hd, hde⟩
    subst hde; simpa using emb.map_inf _ _ d hd
  map_neg _ _ hc := by
    rcases Option.map_eq_some_iff.mp hc with ⟨d, hd, hde⟩
    subst hde; simpa using emb.map_neg _ d hd
  map_le_iff a b := emb.map_le_iff (e a) (e b)

/-- Transporting along a carrier equivalence preserves `HasTotalNeg`. -/
theorem PartialRBA.transport_hasTotalNeg {B : PartialRBA.{u}} (hneg : B.HasTotalNeg)
    {α : Type v} (e : α ≃ B.carrier) : (B.transport e).HasTotalNeg := by
  intro a
  rcases hneg (e a) with ⟨na, hna, hsup, hinf⟩
  refine ⟨e.symm na, ?_, ?_, ?_⟩
  · change (B.neg (e a)).map e.symm = some (e.symm na); rw [hna]; rfl
  · change (B.sup (e a) (e (e.symm na))).map e.symm = some (e.symm B.top)
    rw [e.apply_symm_apply, hsup]; rfl
  · change (B.inf (e a) (e (e.symm na))).map e.symm = some (e.symm B.bot)
    rw [e.apply_symm_apply, hinf]; rfl

/-- Transporting along a carrier equivalence preserves `HasUnitMul`. -/
theorem PartialRBA.transport_hasUnitMul {B : PartialRBA.{u}} (hunit : B.HasUnitMul)
    {α : Type v} (e : α ≃ B.carrier) : (B.transport e).HasUnitMul := by
  intro a
  rcases hunit (e a) with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · change (B.mul (e (e.symm B.one)) (e a)).map e.symm = some a
    rw [e.apply_symm_apply, h1]
    exact congrArg some (e.symm_apply_apply a)
  · change (B.mul (e a) (e (e.symm B.one))).map e.symm = some a
    rw [e.apply_symm_apply, h2]
    exact congrArg some (e.symm_apply_apply a)

/-- Transporting along a carrier equivalence preserves `IsPartialRBA` within the same universe. -/
theorem PartialRBA.transport_isPartialRBA {B : PartialRBA.{u}} (hB : B.IsPartialRBA)
    {α : Type u} (e : α ≃ B.carrier) : (B.transport e).IsPartialRBA := by
  rcases hB with ⟨⟨A, _, ⟨emb⟩⟩, hneg⟩
  exact ⟨⟨A, inferInstance, ⟨emb.compEquiv e⟩⟩, B.transport_hasTotalNeg hneg e⟩

/-- Any `PartialRBA.{0}` admitting an embedding into some total `ResiduatedBooleanAlgebra` in an
arbitrary universe `u` and satisfying `HasTotalNeg` and `HasUnitMul` satisfies `IsPartialRBA`. -/
theorem isPartialRBA_type0_of_embedding {B : PartialRBA.{0}} {A' : Type u}
    [ResiduatedBooleanAlgebra A'] (emb : B.Embedding A')
    (hneg : B.HasTotalNeg) (hunit : B.HasUnitMul) : B.IsPartialRBA := by
  rw [partialRBA_iff_exists_primeFilters_type0 B hneg hunit]
  refine ⟨?_, ?_⟩
  · rw [PartialBoundedLattice.isPartialBoundedLattice_iff_isCompatiblePoset]
    exact emb.toPartialBoundedLatticeEmbedding.isCompatiblePoset
  · let ℱ : Set (PartialPrimeFilter B) :=
      {P | ∃ (F : Order.PFilter A') (hF : F.IsPrime), PartialPrimeFilter.comap emb F hF = P}
    let ℐ : Set (PartialPrimeFilter B) := {P ∈ ℱ | B.one ∈ P}
    refine ⟨ℱ, ℐ, fun _ h ↦ h.1, fun _ h ↦ h.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hnot
      have hnot' : ¬ emb.toFun a ≤ emb.toFun b := fun hle ↦ hnot ((emb.map_le_iff a b).mp hle)
      obtain ⟨F, hFp, haF, hbF⟩ := exists_prime_filter_separating hnot'
      exact ⟨PartialPrimeFilter.comap emb F hFp, ⟨F, hFp, rfl⟩, haF, hbF⟩
    · rintro H ⟨H', hH'p, rfl⟩ a b c hc hcH
      have habH' : emb.toFun a * emb.toFun b ∈ H' := by rwa [← emb.map_mul a b c hc]
      obtain ⟨F', G', hF'p, hG'p, haF', hbG', hrel⟩ := relOfTotalRBA_exists_mul hH'p habH'
      exact ⟨PartialPrimeFilter.comap emb F' hF'p, ⟨F', hF'p, rfl⟩,
        PartialPrimeFilter.comap emb G' hG'p, ⟨G', hG'p, rfl⟩,
        haF', hbG', relOfPartialRBA_comap emb hF'p hG'p hH'p hrel⟩
    · rintro G ⟨G', hG'p, rfl⟩ a b c hc hcG
      have hnot' : PaperLib.ResiduatedGroupoid.ldiv (emb.toFun a) (emb.toFun b) ∉ G' := by
        rwa [← emb.map_ldiv a b c hc]
      obtain ⟨F', H', hF'p, hH'p, haF', hbH', hrel⟩ := relOfTotalRBA_exists_ldiv hnot'
      exact ⟨PartialPrimeFilter.comap emb F' hF'p, ⟨F', hF'p, rfl⟩,
        PartialPrimeFilter.comap emb H' hH'p, ⟨H', hH'p, rfl⟩,
        haF', hbH', relOfPartialRBA_comap emb hF'p hG'p hH'p hrel⟩
    · rintro F ⟨F', hF'p, rfl⟩ a b c hc hcF
      have hnot' : PaperLib.ResiduatedGroupoid.rdiv (emb.toFun b) (emb.toFun a) ∉ F' := by
        rwa [← emb.map_rdiv b a c hc]
      obtain ⟨G', H', hG'p, hH'p, haG', hbH', hrel⟩ := relOfTotalRBA_exists_rdiv hnot'
      exact ⟨PartialPrimeFilter.comap emb G' hG'p, ⟨G', hG'p, rfl⟩,
        PartialPrimeFilter.comap emb H' hH'p, ⟨H', hH'p, rfl⟩,
        haG', hbH', relOfPartialRBA_comap emb hF'p hG'p hH'p hrel⟩
    · rintro F ⟨F', hF'p, rfl⟩
      obtain ⟨P', Q', hP'p, hQ'p, h1P', h1Q', hFPF, hQFF⟩ :=
        exists_unital_prime_filters hF'p
      have h1P : B.one ∈ PartialPrimeFilter.comap emb P' hP'p := by
        change emb.toFun B.one ∈ P'; rw [emb.map_one]; exact h1P'
      have h1Q : B.one ∈ PartialPrimeFilter.comap emb Q' hQ'p := by
        change emb.toFun B.one ∈ Q'; rw [emb.map_one]; exact h1Q'
      exact ⟨PartialPrimeFilter.comap emb P' hP'p, ⟨⟨P', hP'p, rfl⟩, h1P⟩,
        PartialPrimeFilter.comap emb Q' hQ'p, ⟨⟨Q', hQ'p, rfl⟩, h1Q⟩,
        relOfPartialRBA_comap emb hF'p hP'p hF'p hFPF,
        relOfPartialRBA_comap emb hQ'p hF'p hF'p hQFF⟩

private def transportVal {B : PartialRBA.{u}} {α : Type v} (e : α ≃ B.carrier)
    {V : Type*} (μ : Formula V → Option B.carrier) : Formula V → Option α :=
  fun D ↦ (μ D).map e.symm

private lemma transportVal_bin_aux {B : PartialRBA.{u}} {α : Type v} (e : α ≃ B.carrier)
    {V : Type*} {μ : Formula V → Option B.carrier}
    {fF : Formula V → Formula V → Formula V}
    {opB : B.carrier → B.carrier → Option B.carrier}
    (h : ∀ D E c', μ (fF D E) = some c' →
      ∃ d' e', μ D = some d' ∧ μ E = some e' ∧ opB d' e' = some c')
    {D E : Formula V} {c : α} (hc : transportVal e μ (fF D E) = some c) :
    ∃ d f, transportVal e μ D = some d ∧ transportVal e μ E = some f ∧
      (opB (e d) (e f)).map e.symm = some c := by
  rcases Option.map_eq_some_iff.mp hc with ⟨c', hc', rfl⟩
  obtain ⟨d', f', hd', hf', hop⟩ := h D E c' hc'
  refine ⟨e.symm d', e.symm f', ?_, ?_, ?_⟩
  · change (μ D).map e.symm = some (e.symm d'); rw [hd']; rfl
  · change (μ E).map e.symm = some (e.symm f'); rw [hf']; rfl
  · rw [e.apply_symm_apply, e.apply_symm_apply, hop]; rfl

private lemma transportVal_isPartialValuation {B : PartialRBA.{u}} {α : Type v} (e : α ≃ B.carrier)
    {V : Type*} {μ : Formula V → Option B.carrier} (hμ : IsPartialValuation B μ) :
    IsPartialValuation (B.transport e) (transportVal e μ) := by
  rcases hμ with ⟨htop, hbot, hone, hprod, hldiv, hrdiv, hinf, hsup, hneg⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (μ .top).map e.symm = some (e.symm B.top); rw [htop]; rfl
  · change (μ .bot).map e.symm = some (e.symm B.bot); rw [hbot]; rfl
  · change (μ .one).map e.symm = some (e.symm B.one); rw [hone]; rfl
  · exact fun _ _ _ hc ↦ transportVal_bin_aux e hprod hc
  · exact fun _ _ _ hc ↦ transportVal_bin_aux e hldiv hc
  · exact fun _ _ _ hc ↦ transportVal_bin_aux e hrdiv hc
  · exact fun _ _ _ hc ↦ transportVal_bin_aux e hinf hc
  · exact fun _ _ _ hc ↦ transportVal_bin_aux e hsup hc
  · intro D c hc
    rcases Option.map_eq_some_iff.mp hc with ⟨c', hc', rfl⟩
    obtain ⟨d', hd', hnd⟩ := hneg D c' hc'
    refine ⟨e.symm d', ?_, ?_⟩
    · change (μ D).map e.symm = some (e.symm d'); rw [hd']; rfl
    · change (B.neg (e (e.symm d'))).map e.symm = some (e.symm c')
      rw [e.apply_symm_apply, hnd]; rfl

/-! ### Universe invariance and the finite partial submodel theorem -/

private lemma ulift_eval_down {V : Type*} {G : Type v} [ResiduatedBooleanAlgebra G]
    (val : V → G) (D : Formula V) :
    (D.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down = D.eval val := by
  induction D with
  | var _ | one | top | bot => rfl
  | neg a ih =>
    change ((a.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down)ᶜ = (a.eval val)ᶜ
    rw [ih]
  | prod a b ih₁ ih₂ =>
    change (a.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down *
      (b.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down = a.eval val * b.eval val
    rw [ih₁, ih₂]
  | inf a b ih₁ ih₂ =>
    change (a.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down ⊓
      (b.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down = a.eval val ⊓ b.eval val
    rw [ih₁, ih₂]
  | sup a b ih₁ ih₂ =>
    change (a.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down ⊔
      (b.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down = a.eval val ⊔ b.eval val
    rw [ih₁, ih₂]
  | ldiv a b ih₁ ih₂ =>
    change PaperLib.ResiduatedGroupoid.ldiv
      (a.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down
      (b.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down =
      PaperLib.ResiduatedGroupoid.ldiv (a.eval val) (b.eval val)
    rw [ih₁, ih₂]
  | rdiv a b ih₁ ih₂ =>
    change PaperLib.ResiduatedGroupoid.rdiv
      (a.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down
      (b.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down =
      PaperLib.ResiduatedGroupoid.rdiv (a.eval val) (b.eval val)
    rw [ih₁, ih₂]

/-- Part (1.2) of Theorem `EXPTIME` (`example.tex:591-604`): any countermodel `A' : Type u` to
`Φ ⇒ (g ⇒ c)` yields a concrete finite `PartialRBA.{0}` on `Fin (k + 1)` with
`k < smallModelBound Φ g c` satisfying `IsPartialRBA` and `HasUnitMul`, together with a partial
valuation defined on `formulaClosureSet Φ g c` falsifying `g ⇒ c`. -/
theorem exists_finPartialRBA_countermodel {V : Type*} {Φ : List (Formula V × Formula V)}
    {g c : Formula V} {A' : Type u} [ResiduatedBooleanAlgebra A'] (val : V → A')
    (hΦ : ∀ p ∈ Φ, p.1.eval val ≤ p.2.eval val) (hnot : ¬ g.eval val ≤ c.eval val) :
    ∃ (k : ℕ) (B : PartialRBA.{0}) (μ : Formula V → Option B.carrier),
      B.carrier = Fin (k + 1) ∧ k < smallModelBound Φ g c ∧
      B.IsPartialRBA ∧ B.HasUnitMul ∧ IsPartialValuation B μ ∧
      (∀ p ∈ Φ, SatisfiesPartialSequent B μ p.1 p.2) ∧
      ∃ gv cv, μ g = some gv ∧ μ c = some cv ∧ ¬ B.le gv cv := by
  classical
  let Bsub := inducedSubPartialRBA val Φ g c
  let emb := inducedSubEmbedding val Φ g c
  have hnegSub := inducedSubPartialRBA_hasTotalNeg val Φ g c
  have hunitSub := inducedSubPartialRBA_hasUnitMul val Φ g c
  let μsub := inducedSubVal val Φ g c
  have hμsub := inducedSubVal_isPartialValuation val Φ g c
  have hcard : Fintype.card {x : A' // x ∈ carrierFinset val Φ g c} ≤ smallModelBound Φ g c := by
    rw [Fintype.card_coe]
    exact card_carrierFinset_le val Φ g c
  have hpos : 0 < Fintype.card {x : A' // x ∈ carrierFinset val Φ g c} :=
    Fintype.card_pos_iff.mpr ⟨Bsub.one⟩
  let k := Fintype.card {x : A' // x ∈ carrierFinset val Φ g c} - 1
  have hk_eq : Fintype.card {x : A' // x ∈ carrierFinset val Φ g c} = k + 1 :=
    (Nat.sub_add_cancel hpos).symm
  have hk_lt : k < smallModelBound Φ g c := by omega
  let e : Fin (k + 1) ≃ Bsub.carrier := (Fintype.equivFinOfCardEq hk_eq).symm
  let B₀ : PartialRBA.{0} := Bsub.transport e
  let emb₀ : B₀.Embedding A' := emb.compEquiv e
  have hneg₀ : B₀.HasTotalNeg := Bsub.transport_hasTotalNeg hnegSub e
  have hunit₀ : B₀.HasUnitMul := Bsub.transport_hasUnitMul hunitSub e
  have hB₀ : B₀.IsPartialRBA := isPartialRBA_type0_of_embedding emb₀ hneg₀ hunit₀
  let μ₀ := transportVal e μsub
  have hμ₀ : IsPartialValuation B₀ μ₀ := transportVal_isPartialValuation e hμsub
  refine ⟨k, B₀, μ₀, rfl, hk_lt, hB₀, hunit₀, hμ₀, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_subformulaSet_of_mem_list (g := g) (c := c) hp
    have hp1' : p.1 ∈ formulaClosureSet Φ g c := Finset.mem_union_left _ hp1
    have hp2' : p.2 ∈ formulaClosureSet Φ g c := Finset.mem_union_left _ hp2
    let x₁ : Bsub.carrier := ⟨p.1.eval val, eval_mem_carrierFinset val hp1'⟩
    let x₂ : Bsub.carrier := ⟨p.2.eval val, eval_mem_carrierFinset val hp2'⟩
    refine ⟨e.symm x₁, e.symm x₂, ?_, ?_, ?_⟩
    · simp only [μ₀, transportVal, μsub, inducedSubVal]
      rw [dite_eq_left_of_eq_true (eq_true hp1')]
      rfl
    · simp only [μ₀, transportVal, μsub, inducedSubVal]
      rw [dite_eq_left_of_eq_true (eq_true hp2')]
      rfl
    · change Bsub.le (e (e.symm x₁)) (e (e.symm x₂))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hΦ p hp
  · have hg' : g ∈ formulaClosureSet Φ g c :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_left _ g.mem_subformulas_self))
    have hc' : c ∈ formulaClosureSet Φ g c :=
      Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ c.mem_subformulas_self))
    let xg : Bsub.carrier := ⟨g.eval val, eval_mem_carrierFinset val hg'⟩
    let xc : Bsub.carrier := ⟨c.eval val, eval_mem_carrierFinset val hc'⟩
    refine ⟨e.symm xg, e.symm xc, ?_, ?_, ?_⟩
    · simp only [μ₀, transportVal, μsub, inducedSubVal]
      rw [dite_eq_left_of_eq_true (eq_true hg')]
      rfl
    · simp only [μ₀, transportVal, μsub, inducedSubVal]
      rw [dite_eq_left_of_eq_true (eq_true hc')]
      rfl
    · change ¬ Bsub.le (e (e.symm xg)) (e (e.symm xc))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hnot

/-- Grothendieck universe invariance of BFNL finitary semantic consequence: `Entails.{u} Φ g c`
holds over `Type u` if and only if `Entails.{0} Φ g c` holds over `Type 0`. -/
theorem entails_iff_entails_type0 {V : Type*} (Φ : List (Formula V × Formula V))
    (g c : Formula V) :
    Entails.{u} Φ g c ↔ Entails.{0} Φ g c := by
  constructor
  · intro hu G _ val hΦ
    have hulift := hu (ULift.{u} G) (fun x ↦ .up (val x)) fun p hp ↦ by
      change (p.1.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down ≤
        (p.2.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down
      rw [ulift_eval_down, ulift_eval_down]
      exact hΦ p hp
    change (g.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down ≤
      (c.eval (fun x ↦ (ULift.up (val x) : ULift.{u} G))).down at hulift
    rwa [ulift_eval_down, ulift_eval_down] at hulift
  · intro h0
    by_contra hnot
    rw [entails_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨A', instA', val, hΦ, hconc⟩
    obtain ⟨_, B₀, μ₀, _, _, hB₀, _, hμ₀, hΦ₀, gv, cv, hg₀, hc₀, hle₀⟩ :=
      exists_finPartialRBA_countermodel val hΦ hconc
    rcases hB₀.1 with ⟨A₀, _, ⟨e₀⟩⟩
    exact not_entails_of_partial_countermodel e₀ hμ₀ hΦ₀ hg₀ hc₀ hle₀ h0

/-- Theorem `EXPTIME`, Part (1) (`example.tex:585-605`, small partial submodel property): `Φ`
entails `g ⇒ c` if and only if every partial residuated Boolean algebra `B` of cardinality at most
`smallModelBound Φ g c` (with or without `HasUnitMul`, since Part 1.1 requires only
`B.IsPartialRBA` and Part 1.2 produces `B.IsPartialRBA ∧ B.HasUnitMul`) and every partial valuation
`μ` on `B` satisfying `Φ` with `μ g` and `μ c` defined also satisfies `g ⇒ c`. -/
theorem entails_iff_partialRBA_bounded {V : Type*} (Φ : List (Formula V × Formula V))
    (g c : Formula V) :
    Entails.{u} Φ g c ↔
      ∀ (B : PartialRBA.{0}) [Fintype B.carrier],
        B.IsPartialRBA → B.HasUnitMul → Fintype.card B.carrier ≤ smallModelBound Φ g c →
        ∀ (μ : Formula V → Option B.carrier), IsPartialValuation B μ →
          (∀ p ∈ Φ, SatisfiesPartialSequent B μ p.1 p.2) →
          (∃ gv, μ g = some gv) → (∃ cv, μ c = some cv) →
          SatisfiesPartialSequent B μ g c := by
  rw [entails_iff_entails_type0.{u} Φ g c]
  constructor
  · intro h0 B _ hB _ _ μ hμ hΦ ⟨gv, hg⟩ ⟨cv, hc⟩
    refine ⟨gv, cv, hg, hc, ?_⟩
    by_contra hnot
    rcases hB.1 with ⟨A₀, _, ⟨e₀⟩⟩
    exact not_entails_of_partial_countermodel e₀ hμ hΦ hg hc hnot h0
  · intro hbound
    by_contra hnot
    rw [entails_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨A₀, instA₀, val, hΦ, hconc⟩
    obtain ⟨k, B₀, μ₀, hcar, hk_lt, hB₀, hunit₀, hμ₀, hΦ₀, gv, cv, hg₀, hc₀, hle₀⟩ :=
      exists_finPartialRBA_countermodel val hΦ hconc
    let eCar : B₀.carrier ≃ Fin (k + 1) := Equiv.cast hcar
    let instF : Fintype B₀.carrier := Fintype.ofEquiv (Fin (k + 1)) eCar.symm
    have hcard : @Fintype.card B₀.carrier instF ≤ smallModelBound Φ g c := by
      have hcard_eq : @Fintype.card B₀.carrier instF = k + 1 := by
        rw [@Fintype.card_congr B₀.carrier (Fin (k + 1)) instF _ eCar]
        exact Fintype.card_fin (k + 1)
      omega
    obtain ⟨gv', cv', hg', hc', hle'⟩ :=
      @hbound B₀ instF hB₀ hunit₀ hcard μ₀ hμ₀ hΦ₀ ⟨gv, hg₀⟩ ⟨cv, hc₀⟩
    have hgv : gv' = gv := Option.some.inj (hg'.symm.trans hg₀)
    have hcv : cv' = cv := Option.some.inj (hc'.symm.trans hc₀)
    subst hgv hcv
    exact hle₀ hle'

/-- Unqualified Definition-3.5 form of Theorem `EXPTIME`, Part (1) (`example.tex:587`), quantifying
over all `B : PartialRBA.{0}` satisfying `B.IsPartialRBA` without assuming `B.HasUnitMul`. -/
theorem entails_iff_partialRBA_bounded_unqualified {V : Type*} (Φ : List (Formula V × Formula V))
    (g c : Formula V) :
    Entails.{u} Φ g c ↔
      ∀ (B : PartialRBA.{0}) [Fintype B.carrier],
        B.IsPartialRBA → Fintype.card B.carrier ≤ smallModelBound Φ g c →
        ∀ (μ : Formula V → Option B.carrier), IsPartialValuation B μ →
          (∀ p ∈ Φ, SatisfiesPartialSequent B μ p.1 p.2) →
          (∃ gv, μ g = some gv) → (∃ cv, μ c = some cv) →
          SatisfiesPartialSequent B μ g c := by
  constructor
  · intro hu B _ hB _ μ hμ hΦ ⟨gv, hg⟩ ⟨cv, hc⟩
    have h0 := (entails_iff_entails_type0.{u} Φ g c).mp hu
    refine ⟨gv, cv, hg, hc, ?_⟩
    by_contra hnot
    rcases hB.1 with ⟨A₀, _, ⟨e₀⟩⟩
    exact not_entails_of_partial_countermodel e₀ hμ hΦ hg hc hnot h0
  · intro h
    rw [entails_iff_partialRBA_bounded.{u} Φ g c]
    exact fun B _ hB _ hcard μ hμ hΦ hg hc ↦ h B hB hcard μ hμ hΦ hg hc

/-- Concrete `Fin (k + 1)` formulation of the small partial submodel property for
`k < smallModelBound Φ g c`. -/
theorem entails_iff_finPartialRBA_bounded {V : Type*} (Φ : List (Formula V × Formula V))
    (g c : Formula V) :
    Entails.{u} Φ g c ↔
      ∀ (k : ℕ) (B : PartialRBA.{0}),
        B.carrier = Fin (k + 1) → k < smallModelBound Φ g c →
        B.IsPartialRBA → B.HasUnitMul →
        ∀ (μ : Formula V → Option B.carrier), IsPartialValuation B μ →
          (∀ p ∈ Φ, SatisfiesPartialSequent B μ p.1 p.2) →
          (∃ gv, μ g = some gv) → (∃ cv, μ c = some cv) →
          SatisfiesPartialSequent B μ g c := by
  rw [entails_iff_partialRBA_bounded.{u} Φ g c]
  constructor
  · intro h k B hcar hk hB hunit μ hμ hΦ hg hc
    let eCar : B.carrier ≃ Fin (k + 1) := Equiv.cast hcar
    let instF : Fintype B.carrier := Fintype.ofEquiv (Fin (k + 1)) eCar.symm
    have hcard : @Fintype.card B.carrier instF ≤ smallModelBound Φ g c := by
      have hcard_eq : @Fintype.card B.carrier instF = k + 1 := by
        rw [@Fintype.card_congr B.carrier (Fin (k + 1)) instF _ eCar]
        exact Fintype.card_fin (k + 1)
      omega
    exact @h B instF hB hunit hcard μ hμ hΦ hg hc
  · intro h B _ hB hunit hcard μ hμ hΦ hg hc
    have hpos : 0 < Fintype.card B.carrier := Fintype.card_pos_iff.mpr ⟨B.one⟩
    let k := Fintype.card B.carrier - 1
    have hk_eq : Fintype.card B.carrier = k + 1 := (Nat.sub_add_cancel hpos).symm
    have hk_lt : k < smallModelBound Φ g c := by omega
    let e : Fin (k + 1) ≃ B.carrier := (Fintype.equivFinOfCardEq hk_eq).symm
    let B' : PartialRBA.{0} := B.transport e
    have hB' : B'.IsPartialRBA := B.transport_isPartialRBA hB e
    let μ' : Formula V → Option B'.carrier := transportVal e μ
    have hμ' : IsPartialValuation B' μ' := transportVal_isPartialValuation e hμ
    have hΦ' : ∀ p ∈ Φ, SatisfiesPartialSequent B' μ' p.1 p.2 := by
      intro p hp
      obtain ⟨v₁, v₂, hv₁, hv₂, hle⟩ := hΦ p hp
      refine ⟨e.symm v₁, e.symm v₂, ?_, ?_, ?_⟩
      · change Option.map (⇑e.symm) (μ p.1) = some (e.symm v₁)
        rw [hv₁]; rfl
      · change Option.map (⇑e.symm) (μ p.2) = some (e.symm v₂)
        rw [hv₂]; rfl
      · change B.le (e (e.symm v₁)) (e (e.symm v₂))
        simpa using hle
    rcases hg with ⟨gv, hgv⟩
    rcases hc with ⟨cv, hcv⟩
    obtain ⟨gv', cv', hgv', hcv', hle'⟩ := h k B' rfl hk_lt hB'
      (B.transport_hasUnitMul hunit e) μ' hμ' hΦ'
      ⟨e.symm gv, by change Option.map (⇑e.symm) (μ g) = _; rw [hgv]; rfl⟩
      ⟨e.symm cv, by change Option.map (⇑e.symm) (μ c) = _; rw [hcv]; rfl⟩
    have hgv_eq : gv' = e.symm gv := by
      change Option.map (⇑e.symm) (μ g) = some gv' at hgv'
      rw [hgv] at hgv'
      exact (Option.some.inj hgv').symm
    have hcv_eq : cv' = e.symm cv := by
      change Option.map (⇑e.symm) (μ c) = some cv' at hcv'
      rw [hcv] at hcv'
      exact (Option.some.inj hcv').symm
    subst hgv_eq hcv_eq
    refine ⟨gv, cv, hgv, hcv, ?_⟩
    change B.le (e (e.symm gv)) (e (e.symm cv)) at hle'
    simpa using hle'

end Papers.arxiv_2501_00493

end
