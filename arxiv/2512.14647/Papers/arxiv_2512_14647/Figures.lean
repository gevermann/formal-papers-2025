module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bjorndahl, Philip Sink, "A Semantics
   for Belief in Simplicial Complexes", arXiv:2512.14647 (v2), https://arxiv.org/abs/2512.14647,
   DOI: https://doi.org/10.4204/EPTCS.447.10. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14647.SkewProperization
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Figures 1–3: Improper Belief Frame, Skew Properization, and Simplicial Translation

Formalization of Figure 1 (`\label{fgr:3ag}`, Section 3 `\label{sec:con}`) and Figures 2–3
(`\label{fgr:3agprop}`, Section 4 `\label{sec:prop}`) from Adam Bjorndahl
and Philip Sink, *"A Semantics for Belief in Simplicial Complexes"* (`arXiv:2512.14647v2`,
`AIML26Submission6.25.26.tex`), stated on `SetRel` and `LowerSet` under standard Lean axioms:

* **Figure 1 (`\label{fgr:3ag}`, Section 3 `\label{sec:con}`)**: `fig1Bel`,
  `eq_top_of_equivalence_of_fig1Bel_sub`, `fig1Frame`, `fig1Model`, `not_isProper_fig1Frame`,
  `not_isProper_fig1Model`, and `worldFacet_fig1Frame_eq`.
* **Figure 2 (`\label{fgr:3agprop}`, Section 4 `\label{sec:prop}`)**: `figWorldToZMod3`,
  `zmod3ToFigWorld`, `figWorldEquivZMod3`, `fig2Model`, `fig2Frame`, `isProper_fig2Frame`,
  `isProper_fig2Model`, `surjective_fst_fig2`, `isBoundedMorphism_fst_fig2Model`,
  `satisfies_fig2Model_iff`, `valid_fig2Model_iff`, and arrow verifications `fig2Frame_bel_*` and
  `fig2Frame_rel_*`.
* **Figure 3 (`\label{fgr:3agsimp}`, Section 4 `\label{sec:prop}`)**: `fig3Model`,
  `isPerspectiveSerial_fig3Model`, `isNodeCovering_fig3Model`, `injective_worldFacet_fig2Frame`,
  `worldFacet_mem_facets_fig3Model`, `worldFacet_mem_beliefFacets_fig3Model_iff`,
  `purple_facet_mem_beliefFacets_fig3Model`, `orange_facet_mem_beliefFacets_fig3Model`,
  `black_facet_not_mem_beliefFacets_fig3Model`, `satisfies_fig3Model_worldFacet_iff`, and
  `valid_fig3Model_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

open scoped Papers.arxiv_2512_14647
open scoped SetRel

/-! ### Section 1: Figure 1 — 3-Agent Improper Relational Belief Frame -/

/-- The belief accessibility relations $Q_a, Q_b, Q_c$ of Figure 1: at every world $w$, agent
$a$ considers $w_1$ and $w_2$ possible, agent $b$ considers only $w_1$ possible, and agent $c$
considers only $w_2$ possible. -/
def fig1Bel : FigAgent → SetRel FigWorld FigWorld
  | .a => {p | p.2 = .w1 ∨ p.2 = .w2}
  | .b => {p | p.2 = .w1}
  | .c => {p | p.2 = .w2}

/-- Definitional expansion of `fig1Bel`. -/
theorem fig1Bel_def (x : FigAgent) :
    fig1Bel x = match x with
      | .a => {p | p.2 = .w1 ∨ p.2 = .w2}
      | .b => {p | p.2 = .w1}
      | .c => {p | p.2 = .w2} := by
  cases x <;> rfl

/-- Characterization of `fig1Bel .a`: $w \sim[Q_a] u \iff u = w_1 \lor u = w_2$. -/
@[simp, grind =]
theorem mem_fig1Bel_a_iff (w u : FigWorld) :
    w ~[fig1Bel .a] u ↔ u = .w1 ∨ u = .w2 := Iff.rfl

/-- Characterization of `fig1Bel .b`: $w \sim[Q_b] u \iff u = w_1$. -/
@[simp, grind =]
theorem mem_fig1Bel_b_iff (w u : FigWorld) :
    w ~[fig1Bel .b] u ↔ u = .w1 := Iff.rfl

/-- Characterization of `fig1Bel .c`: $w \sim[Q_c] u \iff u = w_2$. -/
@[simp, grind =]
theorem mem_fig1Bel_c_iff (w u : FigWorld) :
    w ~[fig1Bel .c] u ↔ u = .w2 := Iff.rfl

/-- Uniqueness of the knowledge relations in Figure 1: any reflexive, symmetric, and transitive
relation `R : SetRel FigWorld FigWorld` containing `fig1Bel x` equals the universal relation
`Set.univ`. -/
theorem eq_top_of_equivalence_of_fig1Bel_sub (x : FigAgent) {R : SetRel FigWorld FigWorld}
    (hRefl : R.IsRefl) (hSymm : R.IsSymm) (hTrans : R.IsTrans) (hSub : fig1Bel x ⊆ R) :
    R = Set.univ := by
  ext ⟨w, u⟩
  simp only [Set.mem_univ, iff_true]
  by_cases hwu : w = u
  · subst hwu; exact hRefl.refl w
  · cases x
    · exact hTrans.trans w .w1 u (hSub (Or.inl rfl)) (hSymm.symm u .w1 (hSub (Or.inl rfl)))
    · exact hTrans.trans w .w1 u (hSub rfl) (hSymm.symm u .w1 (hSub rfl))
    · exact hTrans.trans w .w2 u (hSub rfl) (hSymm.symm u .w2 (hSub rfl))

/-- The 3-agent relational belief frame of Figure 1, with the universal relation `Set.univ` for
each agent's knowledge relation $R_x$ and belief relations $Q_x = \text{fig1Bel } x$. -/
def fig1Frame : RelationalBeliefFrame FigAgent FigWorld where
  nonempty_world := ⟨.w0⟩
  rel _ := Set.univ
  isIntrospective _ := ⟨inferInstance, inferInstance, inferInstance⟩
  bel := fig1Bel
  bel_sub_rel _ := Set.subset_univ _
  bel_serial x _ := by
    cases x
    · exact ⟨.w1, Or.inl rfl⟩
    · exact ⟨.w1, rfl⟩
    · exact ⟨.w2, rfl⟩
  bel_const x _ _ _ := by cases x <;> rfl

/-- Any relational belief frame on `FigAgent` and `FigWorld` with belief accessibility `fig1Bel`
must have `rel x = Set.univ` for every agent `x`. -/
theorem rel_eq_univ_of_bel_eq_fig1Bel (F : RelationalBeliefFrame FigAgent FigWorld)
    (hBel : F.bel = fig1Bel) (x : FigAgent) : F.rel x = Set.univ :=
  eq_top_of_equivalence_of_fig1Bel_sub x (F.isIntrospective x).1 (F.isIntrospective x).2.1
    (F.isIntrospective x).2.2 (hBel ▸ F.bel_sub_rel x)

/-- The knowledge relation of `fig1Frame` is `Set.univ` for every agent `x`. -/
@[simp, grind =]
theorem fig1Frame_rel (x : FigAgent) : fig1Frame.rel x = Set.univ := rfl

/-- The belief relation of `fig1Frame` is `fig1Bel`. -/
@[simp, grind =]
theorem fig1Frame_bel : fig1Frame.bel = fig1Bel := rfl

/-- The relational belief model of Figure 1 equipped with an atomic valuation
`val : P → Set FigWorld`. -/
def fig1Model {P : Type*} (val : P → Set FigWorld) :
    RelationalBeliefModel FigAgent P FigWorld where
  toRelationalBeliefFrame := fig1Frame
  val := val

/-- The underlying `RelationalBeliefFrame` of `fig1Model val` is `fig1Frame`. -/
@[simp, grind =]
theorem fig1Model_toRelationalBeliefFrame {P : Type*} (val : P → Set FigWorld) :
    (fig1Model val).toRelationalBeliefFrame = fig1Frame := rfl

/-- The atomic valuation of `fig1Model val` is `val`. -/
@[simp, grind =]
theorem fig1Model_val {P : Type*} (val : P → Set FigWorld) (p : P) :
    (fig1Model val).val p = val p := rfl

/-- The relational frame `fig1Frame` of Figure 1 is not proper: all three agents relate $w_0$ and
$w_1$, yet $w_0 \neq w_1$. -/
theorem not_isProper_fig1Frame : ¬ fig1Frame.IsProper :=
  fun hProp ↦ absurd (hProp (w := .w0) (w' := .w1) (fun _ ↦ Set.mem_univ _)) (by decide)

/-- For any valuation `val`, `fig1Model val` is not proper. -/
theorem not_isProper_fig1Model {P : Type*} (val : P → Set FigWorld) :
    ¬ (fig1Model val).IsProper :=
  not_isProper_fig1Frame

/-- In `fig1Frame`, the world-to-facet map $f : W \to 2^{N_{\mathcal{N}}}$ collapses all three
worlds to the same facet, so `fig1Frame` has only one facet and $f$ is not injective. -/
theorem worldFacet_fig1Frame_eq (w u : FigWorld) :
    fig1Frame.worldFacet w = fig1Frame.worldFacet u :=
  (fig1Frame.worldFacet_eq_iff_forall_rel fig1Frame.isIntrospective w u).2
    (fun _ ↦ Set.mem_univ _)

/-! ### Section 2: Figure 2 — 9-World Properized Belief Frame -/

/-- Map from `FigWorld` to `ZMod 3` sending $w_0 \mapsto 0$, $w_1 \mapsto 1$, $w_2 \mapsto 2$. -/
def figWorldToZMod3 : FigWorld → ZMod 3
  | .w0 => 0
  | .w1 => 1
  | .w2 => 2

/-- Inverse map from `ZMod 3` to `FigWorld` sending $0 \mapsto w_0$, $1 \mapsto w_1$,
$2 \mapsto w_2$. -/
def zmod3ToFigWorld (z : ZMod 3) : FigWorld :=
  match z.val with
  | 0 => .w0
  | 1 => .w1
  | _ => .w2

/-- The explicit bijection $g : \text{FigWorld} \simeq \mathbb{Z}/3\mathbb{Z}$ sending
$w_0 \mapsto 0$, $w_1 \mapsto 1$, $w_2 \mapsto 2$. -/
def figWorldEquivZMod3 : FigWorld ≃ ZMod 3 where
  toFun := figWorldToZMod3
  invFun := zmod3ToFigWorld
  left_inv w := by cases w <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Value of `figWorldEquivZMod3` at `w0`. -/
@[simp, grind =]
theorem figWorldEquivZMod3_w0 : figWorldEquivZMod3 .w0 = 0 := rfl

/-- Value of `figWorldEquivZMod3` at `w1`. -/
@[simp, grind =]
theorem figWorldEquivZMod3_w1 : figWorldEquivZMod3 .w1 = 1 := rfl

/-- Value of `figWorldEquivZMod3` at `w2`. -/
@[simp, grind =]
theorem figWorldEquivZMod3_w2 : figWorldEquivZMod3 .w2 = 2 := rfl

/-- The 9-world properized relational belief model of Figure 2, obtained by applying
`skewBeliefModelEquiv` to `fig1Model val` with the bijection
`figWorldEquivZMod3 : FigWorld ≃ ZMod 3` and distinguished agent `FigAgent.a`. -/
def fig2Model {P : Type*} (val : P → Set FigWorld) :
    RelationalBeliefModel FigAgent P (FigWorld × FigWorld) :=
  (fig1Model val).skewBeliefModelEquiv figWorldEquivZMod3 .a

/-- Definitional expansion of `fig2Model`. -/
theorem fig2Model_def {P : Type*} (val : P → Set FigWorld) :
    fig2Model val = (fig1Model val).skewBeliefModelEquiv figWorldEquivZMod3 .a := rfl

/-- The 9-world properized relational belief frame of Figure 2. -/
def fig2Frame : RelationalBeliefFrame FigAgent (FigWorld × FigWorld) :=
  (fig2Model (fun _ : Unit ↦ ∅)).toRelationalBeliefFrame

/-- Definitional expansion of `fig2Frame`. -/
theorem fig2Frame_def :
    fig2Frame = (fig2Model (fun _ : Unit ↦ ∅)).toRelationalBeliefFrame := rfl

/-- The underlying `RelationalBeliefFrame` of `fig2Model val` is `fig2Frame`. -/
@[simp, grind =]
theorem fig2Model_toRelationalBeliefFrame {P : Type*} (val : P → Set FigWorld) :
    (fig2Model val).toRelationalBeliefFrame = fig2Frame := rfl

/-- The 9-world relational belief frame `fig2Frame` of Figure 2 is proper. -/
theorem isProper_fig2Frame : fig2Frame.IsProper :=
  (fig1Model (fun _ : Unit ↦ ∅)).isProper_skewBeliefModelEquiv
    figWorldEquivZMod3 ⟨.b, by decide⟩

/-- For any valuation `val`, the 9-world model `fig2Model val` of Figure 2 is proper. -/
theorem isProper_fig2Model {P : Type*} (val : P → Set FigWorld) :
    (fig2Model val).IsProper :=
  isProper_fig2Frame

/-- First-coordinate projection `Prod.fst : FigWorld × FigWorld → FigWorld` is surjective. -/
theorem surjective_fst_fig2 :
    Function.Surjective (Prod.fst : FigWorld × FigWorld → FigWorld) :=
  fun w ↦ ⟨(w, .w0), rfl⟩

/-- First-coordinate projection `Prod.fst` is a bounded morphism from `fig2Model val`
(Figure 2) to `fig1Model val` (Figure 1). -/
theorem isBoundedMorphism_fst_fig2Model {P : Type*} (val : P → Set FigWorld) :
    RelationalBeliefModel.IsBoundedMorphism (fig2Model val) (fig1Model val) Prod.fst :=
  (fig1Model val).isBoundedMorphism_fst_skewBeliefModelEquiv figWorldEquivZMod3 .a

/-- Every world $(w, u)$ in Figure 2 satisfies the exact same $\mathcal{L}_{KB}(Ag)$ formulas as
$w$ in Figure 1. -/
@[simp, grind =]
theorem satisfies_fig2Model_iff {P : Type*} (val : P → Set FigWorld)
    (w u : FigWorld) (φ : Formula FigAgent P) :
    (fig2Model val).Satisfies (w, u) φ ↔ (fig1Model val).Satisfies w φ :=
  (isBoundedMorphism_fst_fig2Model val).satisfies_iff (w, u) φ

/-- Validity of any formula $\varphi \in \mathcal{L}_{KB}(Ag)$ in `fig2Model val` (Figure 2) is
equivalent to validity in `fig1Model val` (Figure 1). -/
theorem valid_fig2Model_iff {P : Type*} (val : P → Set FigWorld)
    (φ : Formula FigAgent P) :
    (fig2Model val).Valid φ ↔ (fig1Model val).Valid φ :=
  (isBoundedMorphism_fst_fig2Model val).valid_iff_of_surjective surjective_fst_fig2 φ

/-- Membership characterization for `fig2Frame.rel x` via `skewBeliefModelEquiv`. -/
theorem mem_fig2Frame_rel_iff (x : FigAgent) {p q : FigWorld × FigWorld} :
    p ~[fig2Frame.rel x] q ↔
      (x = .a → figWorldEquivZMod3 p.2 - figWorldEquivZMod3 p.1 =
        figWorldEquivZMod3 q.2 - figWorldEquivZMod3 q.1) ∧
      (x ≠ .a → p.2 = q.2) := by
  rw [fig2Frame_def, fig2Model_def]
  have h := (fig1Model (fun _ : Unit ↦ ∅)).mem_skewBeliefModelEquiv_rel_iff
    figWorldEquivZMod3 .a x (x := p) (y := q)
  simp [h, fig1Frame_rel]

/-- In Figure 2, agent $a$'s knowledge relation relates $(w, u)$ to $(w', u')$ iff
$g(u) - g(w) = g(u') - g(w')$ in $\mathbb{Z}/3\mathbb{Z}$. -/
theorem fig2Frame_rel_a_iff (w u w' u' : FigWorld) :
    (w, u) ~[fig2Frame.rel .a] (w', u') ↔
      figWorldEquivZMod3 u - figWorldEquivZMod3 w =
        figWorldEquivZMod3 u' - figWorldEquivZMod3 w' := by
  rw [mem_fig2Frame_rel_iff]; simp

/-- In Figure 2, agent $b$'s knowledge relation relates $(w, u)$ to $(w', u')$ iff $u = u'$. -/
theorem fig2Frame_rel_b_iff (w u w' u' : FigWorld) :
    (w, u) ~[fig2Frame.rel .b] (w', u') ↔ u = u' := by
  rw [mem_fig2Frame_rel_iff]; simp

/-- In Figure 2, agent $c$'s knowledge relation relates $(w, u)$ to $(w', u')$ iff $u = u'$. -/
theorem fig2Frame_rel_c_iff (w u w' u' : FigWorld) :
    (w, u) ~[fig2Frame.rel .c] (w', u') ↔ u = u' := by
  rw [mem_fig2Frame_rel_iff]; simp

/-- Membership characterization for `fig2Frame.bel x` via `skewBeliefModelEquiv`. -/
theorem mem_fig2Frame_bel_iff (x : FigAgent) {p q : FigWorld × FigWorld} :
    p ~[fig2Frame.bel x] q ↔
      (x = .a → figWorldEquivZMod3 p.2 - figWorldEquivZMod3 p.1 =
        figWorldEquivZMod3 q.2 - figWorldEquivZMod3 q.1) ∧
      (x ≠ .a → p.2 = q.2) ∧ p.1 ~[fig1Bel x] q.1 := by
  rw [fig2Frame_def, fig2Model_def]
  exact (fig1Model (fun _ : Unit ↦ ∅)).mem_skewBeliefModelEquiv_bel_iff
    figWorldEquivZMod3 .a x (x := p) (y := q)

/-- In Figure 2, agent $b$'s blue arrows keep the second coordinate fixed and go to first
coordinate $w_1$: $(w, u) \sim[\tilde{Q}_b] (w', u') \iff w' = w_1 \land u' = u$. -/
theorem fig2Frame_bel_b_iff (w u w' u' : FigWorld) :
    (w, u) ~[fig2Frame.bel .b] (w', u') ↔ w' = .w1 ∧ u' = u := by
  rw [mem_fig2Frame_bel_iff]; simp [and_comm, eq_comm]

/-- In Figure 2, agent $c$'s green arrows keep the second coordinate fixed and go to first
coordinate $w_2$: $(w, u) \sim[\tilde{Q}_c] (w', u') \iff w' = w_2 \land u' = u$. -/
theorem fig2Frame_bel_c_iff (w u w' u' : FigWorld) :
    (w, u) ~[fig2Frame.bel .c] (w', u') ↔ w' = .w2 ∧ u' = u := by
  rw [mem_fig2Frame_bel_iff]; simp [and_comm, eq_comm]

private theorem fig2Frame_bel_a_eq_iff (w u : FigWorld) (x : FigWorld × FigWorld) :
    (w, u) ~[fig2Frame.bel .a] x ↔
      figWorldEquivZMod3 u - figWorldEquivZMod3 w =
        figWorldEquivZMod3 x.2 - figWorldEquivZMod3 x.1 ∧ (x.1 = .w1 ∨ x.1 = .w2) := by
  rw [mem_fig2Frame_bel_iff]
  simp only [true_implies, ne_eq, not_true_eq_false, false_implies, true_and, mem_fig1Bel_a_iff]

/-- In Figure 2, from $(w_0, w_0)$, agent $a$'s skewed red arrows go to $(w_1, w_1)$ and
$(w_2, w_2)$. -/
theorem fig2Frame_bel_a_w0_w0_iff (x : FigWorld × FigWorld) :
    (.w0, .w0) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w1) ∨ x = (.w2, .w2) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_1, w_0)$, agent $a$'s skewed red arrows go to $(w_1, w_0)$ and
$(w_2, w_1)$. -/
theorem fig2Frame_bel_a_w1_w0_iff (x : FigWorld × FigWorld) :
    (.w1, .w0) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w0) ∨ x = (.w2, .w1) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_2, w_0)$, agent $a$'s skewed red arrows go to $(w_2, w_0)$ and
$(w_1, w_2)$. -/
theorem fig2Frame_bel_a_w2_w0_iff (x : FigWorld × FigWorld) :
    (.w2, .w0) ~[fig2Frame.bel .a] x ↔ x = (.w2, .w0) ∨ x = (.w1, .w2) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_0, w_1)$, agent $a$'s skewed red arrows go to $(w_1, w_2)$ and
$(w_2, w_0)$. -/
theorem fig2Frame_bel_a_w0_w1_iff (x : FigWorld × FigWorld) :
    (.w0, .w1) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w2) ∨ x = (.w2, .w0) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_0, w_2)$, agent $a$'s skewed red arrows go to $(w_1, w_0)$ and
$(w_2, w_1)$. -/
theorem fig2Frame_bel_a_w0_w2_iff (x : FigWorld × FigWorld) :
    (.w0, .w2) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w0) ∨ x = (.w2, .w1) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_1, w_1)$, agent $a$'s skewed red arrows go to $(w_1, w_1)$ and
$(w_2, w_2)$. -/
theorem fig2Frame_bel_a_w1_w1_iff (x : FigWorld × FigWorld) :
    (.w1, .w1) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w1) ∨ x = (.w2, .w2) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_2, w_1)$, agent $a$'s skewed red arrows go to $(w_1, w_0)$ and
$(w_2, w_1)$. -/
theorem fig2Frame_bel_a_w2_w1_iff (x : FigWorld × FigWorld) :
    (.w2, .w1) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w0) ∨ x = (.w2, .w1) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_1, w_2)$, agent $a$'s skewed red arrows go to $(w_1, w_2)$ and
$(w_2, w_0)$. -/
theorem fig2Frame_bel_a_w1_w2_iff (x : FigWorld × FigWorld) :
    (.w1, .w2) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w2) ∨ x = (.w2, .w0) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- In Figure 2, from $(w_2, w_2)$, agent $a$'s skewed red arrows go to $(w_1, w_1)$ and
$(w_2, w_2)$. -/
theorem fig2Frame_bel_a_w2_w2_iff (x : FigWorld × FigWorld) :
    (.w2, .w2) ~[fig2Frame.bel .a] x ↔ x = (.w1, .w1) ∨ x = (.w2, .w2) := by
  rcases x with ⟨w', u'⟩; rw [fig2Frame_bel_a_eq_iff]; cases w' <;> cases u' <;> decide

/-- A world $(w, u)$ in `fig2Frame` is $\tilde{Q}_x$-reflexive if and only if $w$ is
$Q_x$-reflexive in `fig1Frame`. -/
@[simp, grind =]
theorem fig2Frame_bel_self_iff (x : FigAgent) (w u : FigWorld) :
    (w, u) ~[fig2Frame.bel x] (w, u) ↔ w ~[fig1Bel x] w := by
  rw [mem_fig2Frame_bel_iff]; simp

/-! ### Section 3: Figure 3 — Simplicial Belief Model of Figure 2 -/

/-- The simplicial belief model of Figure 3, obtained by translating the proper 9-world relational
belief model `fig2Model val` of Figure 2 via `RelationalBeliefModel.toSimplicialBeliefModel`. -/
def fig3Model {P : Type*} (val : P → Set FigWorld) :
    SimplicialBeliefModel FigAgent P (RelNode fig2Frame.toRelationalFrame) :=
  (fig2Model val).toSimplicialBeliefModel

/-- The simplicial belief model `fig3Model val` of Figure 3 is perspective-serial. -/
theorem isPerspectiveSerial_fig3Model {P : Type*} (val : P → Set FigWorld) :
    (fig3Model val).IsPerspectiveSerial :=
  (fig2Model val).isPerspectiveSerial_toSimplicialBeliefModel

/-- The simplicial belief model `fig3Model val` of Figure 3 satisfies the v2 node-covering
condition `IsNodeCovering`. -/
theorem isNodeCovering_fig3Model {P : Type*} (val : P → Set FigWorld) :
    (fig3Model val).IsNodeCovering :=
  (fig2Model val).isNodeCovering_toSimplicialBeliefModel

/-- Because `fig2Frame` is proper, its world-to-facet map
$f : \text{FigWorld} \times \text{FigWorld} \to 2^{N_{\mathcal{N}}}$ is injective, yielding
9 distinct facets corresponding to the 9 worlds of Figure 2. -/
theorem injective_worldFacet_fig2Frame : Function.Injective fig2Frame.worldFacet :=
  isProper_fig2Frame.injective_worldFacet fig2Frame.isIntrospective

/-- Every world $(w, u)$ of Figure 2 maps to a facet $f(w, u)$ of `fig3Model val`. -/
theorem worldFacet_mem_facets_fig3Model {P : Type*} (val : P → Set FigWorld)
    (w u : FigWorld) :
    fig2Frame.worldFacet (w, u) ∈ (fig3Model val).facets :=
  fig2Frame.worldFacet_mem_facets fig2Frame.isIntrospective (w, u)

/-- Every facet $f(w, u)$ of `fig3Model val` is a 2-simplex consisting of 3 vertices. -/
theorem ncard_worldFacet_fig2Frame (w u : FigWorld) :
    (fig2Frame.worldFacet (w, u)).ncard = 3 := by
  have h := (fig2Frame.toSimplicialFrame fig2Frame.isIntrospective).ncard_facet_eq
    (fig2Frame.worldFacet_mem_facets fig2Frame.isIntrospective (w, u))
  exact h.trans (by decide)

private theorem fig3Model_beliefComplex {P : Type*} (val : P → Set FigWorld) (x : FigAgent) :
    (fig3Model val).beliefComplex x = fig2Frame.relBeliefComplex x := rfl

/-- A facet $f(w, u)$ of `fig3Model val` belongs to agent $x$'s belief facets
$\mathcal{F}(S_x)$ if and only if $w \sim[Q_x] w$ in Figure 1. -/
theorem worldFacet_mem_beliefFacets_fig3Model_iff {P : Type*} (val : P → Set FigWorld)
    (x : FigAgent) (w u : FigWorld) :
    fig2Frame.worldFacet (w, u) ∈ (fig3Model val).beliefFacets x ↔ w ~[fig1Bel x] w := by
  rw [SimplicialBeliefModel.beliefFacets_def, fig3Model_beliefComplex,
    fig2Frame.worldFacet_mem_facets_relBeliefComplex_iff isProper_fig2Frame x (w, u),
    fig2Frame_bel_self_iff]

/-- Purple facets in Figure 3: for every $u \in \{w_0, w_1, w_2\}$, the facet $f(w_1, u)$
belongs to $\mathcal{F}(S_a)$ and $\mathcal{F}(S_b)$, but not to $\mathcal{F}(S_c)$. -/
theorem purple_facet_mem_beliefFacets_fig3Model {P : Type*} (val : P → Set FigWorld)
    (u : FigWorld) :
    fig2Frame.worldFacet (.w1, u) ∈ (fig3Model val).beliefFacets .a ∧
      fig2Frame.worldFacet (.w1, u) ∈ (fig3Model val).beliefFacets .b ∧
      fig2Frame.worldFacet (.w1, u) ∉ (fig3Model val).beliefFacets .c := by
  simp only [worldFacet_mem_beliefFacets_fig3Model_iff, mem_fig1Bel_a_iff, mem_fig1Bel_b_iff,
    mem_fig1Bel_c_iff]
  decide

/-- Orange facets in Figure 3: for every $u \in \{w_0, w_1, w_2\}$, the facet $f(w_2, u)$
belongs to $\mathcal{F}(S_a)$ and $\mathcal{F}(S_c)$, but not to $\mathcal{F}(S_b)$. -/
theorem orange_facet_mem_beliefFacets_fig3Model {P : Type*} (val : P → Set FigWorld)
    (u : FigWorld) :
    fig2Frame.worldFacet (.w2, u) ∈ (fig3Model val).beliefFacets .a ∧
      fig2Frame.worldFacet (.w2, u) ∈ (fig3Model val).beliefFacets .c ∧
      fig2Frame.worldFacet (.w2, u) ∉ (fig3Model val).beliefFacets .b := by
  simp only [worldFacet_mem_beliefFacets_fig3Model_iff, mem_fig1Bel_a_iff, mem_fig1Bel_b_iff,
    mem_fig1Bel_c_iff]
  decide

/-- Black facets in Figure 3: for every $u \in \{w_0, w_1, w_2\}$, the facet $f(w_0, u)$ belongs
to $\mathcal{F}(S)$ but does not belong to $\mathcal{F}(S_x)$ for any agent $x \in \{a, b, c\}$.
-/
theorem black_facet_not_mem_beliefFacets_fig3Model {P : Type*} (val : P → Set FigWorld)
    (u : FigWorld) (x : FigAgent) :
    fig2Frame.worldFacet (.w0, u) ∉ (fig3Model val).beliefFacets x := by
  rw [worldFacet_mem_beliefFacets_fig3Model_iff]
  cases x <;> simp

/-- End-to-end satisfaction equivalence between Figure 3 (`fig3Model val` at $f(w, u)$) and
Figure 1 (`fig1Model val` at $w$) for all formulas $\varphi \in \mathcal{L}_{KB}(Ag)$. -/
theorem satisfies_fig3Model_worldFacet_iff {P : Type*} (val : P → Set FigWorld)
    (w u : FigWorld) (φ : Formula FigAgent P) :
    (fig3Model val).Satisfies (fig2Frame.worldFacet (w, u)) φ ↔
      (fig1Model val).Satisfies w φ := by
  dsimp only [fig3Model]
  have h := (fig2Model val).satisfies_toSimplicialBeliefModel_iff isProper_fig2Frame φ (w, u)
  exact h.symm.trans (satisfies_fig2Model_iff val w u φ)

/-- End-to-end validity equivalence between the simplicial belief model `fig3Model val` (Figure 3)
and the improper relational belief model `fig1Model val` (Figure 1). -/
theorem valid_fig3Model_iff {P : Type*} (val : P → Set FigWorld)
    (φ : Formula FigAgent P) :
    (fig3Model val).Valid φ ↔ (fig1Model val).Valid φ := by
  dsimp only [fig3Model]
  exact ((fig2Model val).valid_toSimplicialBeliefModel_iff isProper_fig2Frame φ).symm.trans
    (valid_fig2Model_iff val φ)

end Papers.arxiv_2512_14647
