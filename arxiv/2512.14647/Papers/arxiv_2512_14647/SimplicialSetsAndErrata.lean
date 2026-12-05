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

public import Papers.arxiv_2512_14647.Completeness
public import Papers.arxiv_2512_14647.Figures
import Mathlib.Tactic

/-!
# Simplicial-Set Belief Semantics, Figure 4, and Properization Boundary Witnesses

Formalization of the simplicial-set (multi-facet) belief representation (Section 6, Figure 4
`\label{fgr:3agsimpset}`, lines 1699–1749) and properization
boundary witnesses from Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in Simplicial
Complexes"* (`arXiv:2512.14647v2`, `AIML26Submission6.25.26.tex`), stated on `SetRel` and
`LowerSet` under standard Lean axioms:

* `SimplicialSetBeliefModel`: projections, $\mathcal{L}_{KB}(Ag)$ satisfaction and validity, and
  Figure 4 (`fig4Model`, `facet_classification_fig4Model`, `satisfies_fig4Model_iff`,
  `valid_fig4Model_iff`), simulating `fig1Model` on three vertices $\{a, b, c\}$ with three facets
  spanning the same triangle.
* Literal unskewed difference condition from Section 5 (proof of Theorem 5.1 / Theorem 3
  `\label{Thm:Comp}`, lines 888–889: `unskewedTypoRel`, `unskewedTypoFrame`,
  `unskewedTypoRel_iff_snd_eq_and_rel`, `not_isProper_unskewedTypoFrame_of_not_isProper`,
  `not_isProper_unskewedTypoFrame_fig1Frame`): canceling $g(w)$ reduces the condition to $u = u'$
  when $g$ is injective, failing properness on improper base frames.
* Single-agent (`[Unique Ag]`) collapse (`rel_iff_eq_of_isProper_of_unique`,
  `eq_of_rel_of_isProper_of_unique`, `subsingleton_of_isProper_of_isEmpty`,
  `proj_eq_self_of_unique`, `SimplicialModel.valid_var_imp_know_of_unique`,
  `SimplicialBeliefModel.valid_var_imp_believe_of_unique`, `twoWorldSingleAgentModel`,
  `not_exists_proper_boundedMorphism_twoWorldSingleAgentModel`,
  `not_exists_proper_refl_boundedMorphism_twoWorldSingleAgentModel`,
  `not_exists_simplicialBeliefModel_same_valid_twoWorldSingleAgentModel`,
  `not_complete_full_single_agent`, `not_complete_full_single_agent_perspectiveSerial`,
  `not_complete_full_single_agent_nodeCovering`): properness and UCF force $P \to K_a P$ and
  $P \to B_a P$ when $|Ag| = 1$, showing $|Ag| \ge 2$ is necessary for Theorem 4.5 / Theorem 2
  and completeness in Theorem 5.1 / Theorem 3.
* Axiom $\mathsf{D}$ soundness boundary (`nonSerialBeliefCounterexampleOf`,
  `not_sound_full_all_simplicialBeliefModels`): refutes Axiom $\mathsf{D}$ on the unguarded
  `SimplicialBeliefModel` carrier of `arXiv:2512.14647v1` (Section 2, line 318); in
  `arXiv:2512.14647v2` (Section 2, lines 326–330), the authors added the perspective-covering
  assumption (`SimplicialBeliefModel.IsNodeCovering`), resolving soundness in v2 Theorem 5.1 /
  Theorem 3.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

open scoped Papers.arxiv_2512_14647
open scoped SetRel

/-! ### Section 1: Simplicial-Set Belief Semantics (Section 6) -/

namespace SimplicialSetBeliefModel

variable {Ag P N F : Type*}

/-- The $a$-projection $\pi_a(x) = V^{-1}(\{a\}) \cap \mathrm{facetVertices}(x)$ of an indexed
facet $x \in F$ in a `SimplicialSetBeliefModel`. -/
def proj (M : SimplicialSetBeliefModel Ag P N F) (a : Ag) (x : F) : Set N :=
  Papers.arxiv_2512_14647.proj M.color a (M.facetVertices x)

/-- Definitional expansion of `SimplicialSetBeliefModel.proj`. -/
theorem proj_def (M : SimplicialSetBeliefModel Ag P N F) (a : Ag) (x : F) :
    M.proj a x = Papers.arxiv_2512_14647.proj M.color a (M.facetVertices x) := rfl

/-- Membership in `M.proj a x`. -/
@[simp, grind =]
theorem mem_proj_iff (M : SimplicialSetBeliefModel Ag P N F) {a : Ag} {x : F} {n : N} :
    n ∈ M.proj a x ↔ M.color n = a ∧ n ∈ M.facetVertices x := Iff.rfl

/-- Satisfaction of a formula $\varphi \in \mathcal{L}_{KB}(Ag)$ at an indexed facet $x \in F$ in
a `SimplicialSetBeliefModel`. -/
def Satisfies (M : SimplicialSetBeliefModel Ag P N F) (x : F) : Formula Ag P → Prop
  | .var p => x ∈ M.val p
  | .bot => False
  | .imp φ ψ => M.Satisfies x φ → M.Satisfies x ψ
  | .know a φ => ∀ y : F, M.proj a y = M.proj a x → M.Satisfies y φ
  | .believe a φ => ∀ y ∈ M.beliefFacets a, M.proj a y = M.proj a x → M.Satisfies y φ

section Clauses

variable (M : SimplicialSetBeliefModel Ag P N F) (x : F)

/-- Satisfaction clause for propositional variables in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_var (p : P) : M.Satisfies x (.var p) ↔ x ∈ M.val p := Iff.rfl

/-- Satisfaction clause for $\bot$ in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_bot : M.Satisfies x .bot ↔ False := Iff.rfl

/-- Satisfaction clause for implication in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_imp (φ ψ : Formula Ag P) :
    M.Satisfies x (.imp φ ψ) ↔ (M.Satisfies x φ → M.Satisfies x ψ) := Iff.rfl

/-- Satisfaction clause for knowledge $K_a \varphi$ in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_know (a : Ag) (φ : Formula Ag P) :
    M.Satisfies x (.know a φ) ↔ ∀ y : F, M.proj a y = M.proj a x → M.Satisfies y φ := Iff.rfl

/-- Satisfaction clause for belief $B_a \varphi$ in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_believe (a : Ag) (φ : Formula Ag P) :
    M.Satisfies x (.believe a φ) ↔
      ∀ y ∈ M.beliefFacets a, M.proj a y = M.proj a x → M.Satisfies y φ := Iff.rfl

/-- Satisfaction clause for negation $\neg \varphi$ in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_neg (φ : Formula Ag P) :
    M.Satisfies x φ.neg ↔ ¬ M.Satisfies x φ := by
  rw [Formula.neg_def, satisfies_imp, satisfies_bot]

/-- Satisfaction clause for truth $\top$ in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_top : M.Satisfies x .top ↔ True := by
  simp only [Formula.top_def, satisfies_neg, satisfies_bot, not_false_eq_true]

/-- Satisfaction clause for disjunction $\varphi \lor \psi$ in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_or (φ ψ : Formula Ag P) :
    M.Satisfies x (φ.or ψ) ↔ (M.Satisfies x φ ∨ M.Satisfies x ψ) := by
  simp only [Formula.or_def, satisfies_imp, satisfies_neg]
  tauto

/-- Satisfaction clause for conjunction $\varphi \land \psi$ in `SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_and (φ ψ : Formula Ag P) :
    M.Satisfies x (φ.and ψ) ↔ (M.Satisfies x φ ∧ M.Satisfies x ψ) := by
  simp only [Formula.and_def, satisfies_neg, satisfies_imp]
  tauto

/-- Satisfaction clause for bi-implication $\varphi \leftrightarrow \psi$ in
`SimplicialSetBeliefModel`. -/
@[simp, grind =]
theorem satisfies_iff (φ ψ : Formula Ag P) :
    M.Satisfies x (φ.iff ψ) ↔ (M.Satisfies x φ ↔ M.Satisfies x ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]
  tauto

end Clauses

/-- A formula $\varphi \in \mathcal{L}_{KB}(Ag)$ is valid in a `SimplicialSetBeliefModel` if it is
satisfied at every indexed facet $x \in F$. -/
def Valid (M : SimplicialSetBeliefModel Ag P N F) (φ : Formula Ag P) : Prop :=
  ∀ x : F, M.Satisfies x φ

/-- Definitional expansion of `SimplicialSetBeliefModel.Valid`. -/
theorem valid_def (M : SimplicialSetBeliefModel Ag P N F) (φ : Formula Ag P) :
    M.Valid φ = (∀ x : F, M.Satisfies x φ) := rfl

/-- Characterization of `SimplicialSetBeliefModel.Valid`. -/
@[simp, grind =]
theorem valid_iff (M : SimplicialSetBeliefModel Ag P N F) (φ : Formula Ag P) :
    M.Valid φ ↔ ∀ x : F, M.Satisfies x φ := Iff.rfl

end SimplicialSetBeliefModel

/-! ### Section 2: Figure 4 (`\label{fgr:3agsimpset}`, Section 6, lines 1699–1749) -/

/-- The simplicial-set belief model of Figure 4 (Section 6, lines 1699–1749),
with three vertices $N = \{a_1, b_1, c_1\} = \mathrm{FigAgent}$ (one unique perspective per agent)
and three facets $F = \{w_0, w_1, w_2\} = \mathrm{FigWorld}$ all spanning the same triangle
$\{a_1, b_1, c_1\}$, where the black facet $w_0$ belongs only to $S$, the purple facet $w_1$
belongs to $S_a$ and $S_b$, and the orange facet $w_2$ belongs to $S_a$ and $S_c$. -/
def fig4Model {P : Type*} (val : P → Set FigWorld) :
    SimplicialSetBeliefModel FigAgent P FigAgent FigWorld where
  color := id
  facetVertices _ := Set.univ
  isUCF_facet _ x := ⟨x, ⟨Set.mem_univ x, rfl⟩, fun _ ⟨_, h⟩ => h⟩
  beliefFacets
    | .a => {.w1, .w2}
    | .b => {.w1}
    | .c => {.w2}
  val := val

/-- In Figure 4, every facet $w \in \{w_0, w_1, w_2\}$ has the same $x$-projection $\{x\}$ for
each agent $x \in \{a, b, c\}$, capturing that each agent has a single unique perspective. -/
@[simp, grind =]
theorem proj_fig4Model {P : Type*} (val : P → Set FigWorld) (x : FigAgent) (w : FigWorld) :
    (fig4Model val).proj x w = {x} := by
  ext y
  simp [SimplicialSetBeliefModel.mem_proj_iff, fig4Model]

/-- In Figure 4, an indexed facet $u$ belongs to `(fig4Model val).beliefFacets x` if and only if
$w \sim[Q_x] u$ in Figure 1. -/
theorem mem_beliefFacets_fig4Model_iff {P : Type*} (val : P → Set FigWorld)
    (x : FigAgent) (w u : FigWorld) :
    u ∈ (fig4Model val).beliefFacets x ↔ w ~[fig1Bel x] u := by
  cases x <;> simp [fig4Model]

/-- In Figure 4, the black facet $w_0$ belongs to none of the belief sets $S_x$, the purple facet
$w_1$ belongs to $S_a$ and $S_b$ but not $S_c$, and the orange facet $w_2$ belongs to $S_a$ and
$S_c$ but not $S_b$. -/
theorem facet_classification_fig4Model {P : Type*} (val : P → Set FigWorld) :
    (∀ x : FigAgent, FigWorld.w0 ∉ (fig4Model val).beliefFacets x) ∧
      (FigWorld.w1 ∈ (fig4Model val).beliefFacets .a ∧
        FigWorld.w1 ∈ (fig4Model val).beliefFacets .b ∧
        FigWorld.w1 ∉ (fig4Model val).beliefFacets .c) ∧
      (FigWorld.w2 ∈ (fig4Model val).beliefFacets .a ∧
        FigWorld.w2 ∈ (fig4Model val).beliefFacets .c ∧
        FigWorld.w2 ∉ (fig4Model val).beliefFacets .b) := by
  refine ⟨fun x => ?_, ?_, ?_⟩
  · cases x <;> simp [fig4Model]
  · simp [fig4Model]
  · simp [fig4Model]

/-- Figure 4 (`fig4Model val`) directly simulates Figure 1 (`fig1Model val`) at every world
$w \in \{w_0, w_1, w_2\}$ for all formulas $\varphi \in \mathcal{L}_{KB}(Ag)$ without
proliferating agent perspectives. -/
@[simp, grind =]
theorem satisfies_fig4Model_iff {P : Type*} (val : P → Set FigWorld)
    (w : FigWorld) (φ : Formula FigAgent P) :
    (fig4Model val).Satisfies w φ ↔ (fig1Model val).Satisfies w φ := by
  induction φ generalizing w with
  | var p => rfl
  | bot => rfl
  | imp φ ψ ihφ ihψ =>
    simp only [SimplicialSetBeliefModel.satisfies_imp, RelationalBeliefModel.satisfies_imp,
      ihφ w, ihψ w]
  | know x φ ih =>
    simp only [SimplicialSetBeliefModel.satisfies_know, RelationalBeliefModel.satisfies_know,
      RelationalFrame.mem_succ_iff, fig1Model_toRelationalBeliefFrame, fig1Frame_rel,
      proj_fig4Model, Set.mem_univ, forall_const, ih]
  | believe x φ ih =>
    simp only [SimplicialSetBeliefModel.satisfies_believe,
      RelationalBeliefModel.satisfies_believe, RelationalBeliefFrame.mem_belSucc_iff,
      fig1Model_toRelationalBeliefFrame, fig1Frame_bel, proj_fig4Model,
      mem_beliefFacets_fig4Model_iff (val := val) x w, forall_const, ih]

/-- Validity in Figure 4 (`fig4Model val`) is equivalent to validity in Figure 1
(`fig1Model val`) for all formulas $\varphi \in \mathcal{L}_{KB}(Ag)$. -/
theorem valid_fig4Model_iff {P : Type*} (val : P → Set FigWorld) (φ : Formula FigAgent P) :
    (fig4Model val).Valid φ ↔ (fig1Model val).Valid φ := by
  simp [SimplicialSetBeliefModel.valid_iff, RelationalBeliefModel.valid_iff]

/-! ### Section 3: Unskewed Difference Condition in Section 5 (Lines 888–889) -/

/-- The literal accessibility relation printed in the completeness construction of Section 5
(proof of Theorem 5.1 / Theorem 3, lines 888–889), where the equation for
the distinguished agent $b$ reads $g(u) - g(w) = g(u') - g(w)$ (with $g(w)$ on both sides rather
than $g(w')$ on the right-hand side). -/
def unskewedTypoRel {Ag W G : Type*} [AddGroup G] (R : Ag → SetRel W W)
    (g : W → G) (b a : Ag) : SetRel (W × W) (W × W) :=
  {p | (a = b → g p.1.2 - g p.1.1 = g p.2.2 - g p.1.1) ∧
    (a ≠ b → p.1.2 = p.2.2) ∧ p.1.1 ~[R a] p.2.1}

/-- Definitional expansion of `unskewedTypoRel`. -/
theorem unskewedTypoRel_def {Ag W G : Type*} [AddGroup G] (R : Ag → SetRel W W)
    (g : W → G) (b a : Ag) :
    unskewedTypoRel R g b a =
      {p : (W × W) × (W × W) |
        (a = b → g p.1.2 - g p.1.1 = g p.2.2 - g p.1.1) ∧
          (a ≠ b → p.1.2 = p.2.2) ∧ p.1.1 ~[R a] p.2.1} := rfl

/-- Membership characterization for `unskewedTypoRel`. -/
@[simp, grind =]
theorem mem_unskewedTypoRel_iff {Ag W G : Type*} [AddGroup G] {R : Ag → SetRel W W}
    {g : W → G} {b a : Ag} {x y : W × W} :
    x ~[unskewedTypoRel R g b a] y ↔
      (a = b → g x.2 - g x.1 = g y.2 - g x.1) ∧
        (a ≠ b → x.2 = y.2) ∧ x.1 ~[R a] y.1 := Iff.rfl

/-- When $g : W \to G$ is injective, subtracting $g(x.1)$ from both sides in `unskewedTypoRel`
cancels and reduces `x ~[unskewedTypoRel R g b a] y` to $x.2 = y.2 \land x.1 \sim[R_a] y.1$ for
all agents $a \in Ag$ (including $a = b$). -/
theorem unskewedTypoRel_iff_snd_eq_and_rel {Ag W G : Type*} [AddGroup G]
    (R : Ag → SetRel W W) {g : W → G} (hg : Function.Injective g)
    (b a : Ag) (x y : W × W) :
    x ~[unskewedTypoRel R g b a] y ↔ x.2 = y.2 ∧ x.1 ~[R a] y.1 := by
  simp only [mem_unskewedTypoRel_iff, sub_left_inj, hg.eq_iff]
  by_cases hab : a = b <;> simp [hab]

/-- The relational frame on $W \times W$ defined using the literal difference equation
$g(u) - g(w) = g(u') - g(w)$ from Section 5 (proof of Theorem 5.1 / Theorem 3, lines 888–889).
-/
def unskewedTypoFrame {Ag W G : Type*} [AddGroup G] (F : RelationalFrame Ag W)
    (g : W → G) (b : Ag) : RelationalFrame Ag (W × W) where
  nonempty_world := let ⟨w⟩ := F.nonempty_world; ⟨(w, w)⟩
  rel := unskewedTypoRel F.rel g b

/-- The accessibility relation of `unskewedTypoFrame F g b` is `unskewedTypoRel F.rel g b`. -/
@[simp, grind =]
theorem unskewedTypoFrame_rel {Ag W G : Type*} [AddGroup G] (F : RelationalFrame Ag W)
    (g : W → G) (b : Ag) :
    (unskewedTypoFrame F g b).rel = unskewedTypoRel F.rel g b := rfl

/-- If the base frame `F` is not proper, then the frame `unskewedTypoFrame F g b` built from the
literal equation $g(u) - g(w) = g(u') - g(w)$ is also not proper: any two distinct worlds
$w \neq w'$ related by all agents in `F` give distinct worlds $(w, w) \neq (w', w)$ related by all
agents in `unskewedTypoFrame F g b`. -/
theorem not_isProper_unskewedTypoFrame_of_not_isProper {Ag W G : Type*} [AddGroup G]
    {F : RelationalFrame Ag W} (hNotProp : ¬ F.IsProper) (g : W → G) (b : Ag) :
    ¬ (unskewedTypoFrame F g b).IsProper := by
  intro hProp
  apply hNotProp
  intro w w' hAll
  have hRel : ∀ a : Ag, (w, w) ~[(unskewedTypoFrame F g b).rel a] (w', w) :=
    fun a => (mem_unskewedTypoRel_iff).2 ⟨fun _ => rfl, fun _ => rfl, hAll a⟩
  exact congrArg Prod.fst (hProp hRel)

/-- Applying the literal unskewed difference equation from Section 5 (proof of Theorem 5.1 /
Theorem 3, lines 888–889) to Figure 1 (`fig1Frame`) fails to produce a proper frame. -/
theorem not_isProper_unskewedTypoFrame_fig1Frame :
    ¬ (unskewedTypoFrame fig1Frame.toRelationalFrame figWorldEquivZMod3 .a).IsProper :=
  not_isProper_unskewedTypoFrame_of_not_isProper not_isProper_fig1Frame figWorldEquivZMod3 .a

/-! ### Section 4: Single-Agent Collapse When $|Ag| = 1$ -/

/-- When there is only a single agent (`[Unique Ag]`), any proper reflexive relational frame
`F : RelationalFrame Ag W` has trivial accessibility relation $w \sim[R_a] w' \iff w = w'$. -/
theorem rel_iff_eq_of_isProper_of_unique {Ag W : Type*} [Unique Ag]
    {F : RelationalFrame Ag W} (hProp : F.IsProper) (hRefl : F.IsRefl)
    (a : Ag) (w w' : W) : w ~[F.rel a] w' ↔ w = w' := by
  refine ⟨fun h => hProp (fun b => ?_), ?_⟩
  · rwa [Subsingleton.elim b a]
  · rintro rfl
    exact (hRefl a).refl w

/-- When there is only a single agent (`[Unique Ag]`), any proper relational frame
`F : RelationalFrame Ag W` (even without reflexivity) forces $w \sim[R_a] w' \implies w = w'$. -/
theorem eq_of_rel_of_isProper_of_unique {Ag W : Type*} [Unique Ag]
    {F : RelationalFrame Ag W} (hProp : F.IsProper) {a : Ag} {w w' : W}
    (h : w ~[F.rel a] w') : w = w' :=
  hProp (fun b => by rwa [Subsingleton.elim b a])

/-- When there are no agents (`[IsEmpty Ag]`), any proper relational frame
`F : RelationalFrame Ag W` has at most one world ($w = w'$ for all $w, w' : W$). -/
theorem subsingleton_of_isProper_of_isEmpty {Ag W : Type*} [IsEmpty Ag]
    {F : RelationalFrame Ag W} (hProp : F.IsProper) : Subsingleton W :=
  ⟨fun _ _ => hProp (fun a => IsEmpty.elim ‹IsEmpty Ag› a)⟩

/-- In any proper reflexive relational model `N : RelationalModel Ag P W` over a single agent
(`[Unique Ag]`), truth of an atom implies knowledge of that atom:
$\mathcal{N} \models P \to K_a P$. -/
theorem valid_var_imp_know_of_isProper_of_unique {Ag P W : Type*} [Unique Ag]
    {N : RelationalModel Ag P W} (hProp : N.IsProper) (hRefl : N.IsRefl)
    (a : Ag) (p : P) :
    N.Valid (.imp (.var p) (.know a (.var p))) := by
  intro w hw w' hw'
  have hEq : w = w' := (rel_iff_eq_of_isProper_of_unique hProp hRefl a w w').1 hw'
  rwa [← hEq]

/-- In any proper (not necessarily reflexive) relational model `N : RelationalModel Ag P W` over
a single agent (`[Unique Ag]`), truth of an atom implies knowledge of that atom:
$\mathcal{N} \models P \to K_a P$. -/
theorem valid_var_imp_know_of_isProper_of_unique' {Ag P W : Type*} [Unique Ag]
    {N : RelationalModel Ag P W} (hProp : N.IsProper) (a : Ag) (p : P) :
    N.Valid (.imp (.var p) (.know a (.var p))) := by
  intro w hw w' hw'
  have hEq : w = w' := eq_of_rel_of_isProper_of_unique hProp hw'
  rwa [← hEq]

/-- When there is only a single agent (`[Unique Ag]`), every vertex has color $a$, so the
$a$-projection $\pi_a(Z)$ of any set of vertices $Z$ is $Z$ itself. -/
@[simp, grind =]
theorem proj_eq_self_of_unique {Ag N : Type*} [Unique Ag] (V : N → Ag) (a : Ag) (Z : Set N) :
    proj V a Z = Z := by
  ext n
  simp [Subsingleton.elim (V n) a]

/-- When there is only a single agent (`[Unique Ag]`), two sets of vertices $Y, X$ in a
`SimplicialFrame` have the same $a$-projection $\pi_a(Y) = \pi_a(X)$ if and only if $Y = X$. -/
theorem proj_eq_proj_iff_eq_of_unique {Ag N : Type*} [Unique Ag]
    (F : SimplicialFrame Ag N) (Y X : Set N) (a : Ag) :
    F.proj a Y = F.proj a X ↔ Y = X := by
  rw [SimplicialFrame.proj_def, SimplicialFrame.proj_def, proj_eq_self_of_unique,
    proj_eq_self_of_unique]

/-- In any `SimplicialModel` over a single agent (`[Unique Ag]`),
$\pi_a(Y) = \pi_a(X) \iff Y = X$, so $P \to K_a P$ is valid. -/
theorem SimplicialModel.valid_var_imp_know_of_unique {Ag P N : Type*} [Unique Ag]
    (M : SimplicialModel Ag P N) (a : Ag) (p : P) :
    M.Valid (.imp (.var p) (.know a (.var p))) := by
  intro X _ hX Y _ hπ
  rw [proj_eq_proj_iff_eq_of_unique M.toSimplicialFrame Y X a] at hπ
  rwa [hπ]

/-- In any `SimplicialBeliefModel` over a single agent (`[Unique Ag]`), $P \to K_a P$ is valid. -/
theorem SimplicialBeliefModel.valid_var_imp_know_of_unique {Ag P N : Type*} [Unique Ag]
    (M : SimplicialBeliefModel Ag P N) (a : Ag) (p : P) :
    M.Valid (.imp (.var p) (.know a (.var p))) := by
  intro X _ hX Y _ hπ
  rw [proj_eq_proj_iff_eq_of_unique M.toSimplicialFrame Y X a] at hπ
  rwa [hπ]

/-- In any `SimplicialBeliefModel` over a single agent (`[Unique Ag]`), $P \to B_a P$ is valid. -/
theorem SimplicialBeliefModel.valid_var_imp_believe_of_unique {Ag P N : Type*} [Unique Ag]
    (M : SimplicialBeliefModel Ag P N) (a : Ag) (p : P) :
    M.Valid (.imp (.var p) (.believe a (.var p))) := by
  intro X _ hX Y _ hπ
  rw [proj_eq_proj_iff_eq_of_unique M.toSimplicialFrame Y X a] at hπ
  rwa [hπ]

/-- Concrete 1-agent, 2-world introspective relational belief model on `W = Bool` with universal
equivalence and belief relations $R_{()} = Q_{()} = \mathrm{Set.univ}$ and atomic valuation
$v(()) = \{\mathrm{true}\}$. -/
def twoWorldSingleAgentModel : RelationalBeliefModel Unit Unit Bool where
  nonempty_world := ⟨true⟩
  rel _ := Set.univ
  isIntrospective _ := ⟨SetRel.isRefl_univ, SetRel.isSymm_univ, SetRel.isTrans_univ⟩
  bel _ := Set.univ
  bel_sub_rel _ := Set.Subset.rfl
  bel_serial _ _ := ⟨true, Set.mem_univ _⟩
  bel_const _ _ _ _ := rfl
  val _ := {true}

/-- The knowledge accessibility relation of `twoWorldSingleAgentModel` is `Set.univ`. -/
@[simp, grind =]
theorem twoWorldSingleAgentModel_rel (a : Unit) :
    twoWorldSingleAgentModel.rel a = Set.univ := rfl

/-- The belief accessibility relation of `twoWorldSingleAgentModel` is `Set.univ`. -/
@[simp, grind =]
theorem twoWorldSingleAgentModel_bel (a : Unit) :
    twoWorldSingleAgentModel.bel a = Set.univ := rfl

/-- The atomic valuation of `twoWorldSingleAgentModel` is `{true}`. -/
@[simp, grind =]
theorem twoWorldSingleAgentModel_val (p : Unit) :
    twoWorldSingleAgentModel.val p = {true} := rfl

/-- The underlying epistemic `RelationalModel` of `twoWorldSingleAgentModel` is introspective
(and therefore reflexive, symmetric, transitive, serial, and Euclidean). -/
theorem isIntrospective_twoWorldSingleAgentModel :
    twoWorldSingleAgentModel.toRelationalModel.IsIntrospective :=
  twoWorldSingleAgentModel.isIntrospective

/-- In `twoWorldSingleAgentModel.toRelationalModel`, the epistemic formula $P \to K_{()} P$ is
refuted at world `true` (since `false` is accessible from `true` and $P$ is false at `false`). -/
theorem not_valid_var_imp_know_epistemic_twoWorldSingleAgentModel :
    ¬ twoWorldSingleAgentModel.toRelationalModel.Valid
      (.imp (.var ()) (.know () (.var ()))) := by
  intro hVal
  have hFalse : false ∈ twoWorldSingleAgentModel.val () :=
    hVal true rfl false (Set.mem_univ _)
  simp [twoWorldSingleAgentModel_val] at hFalse

/-- In `twoWorldSingleAgentModel`, the formula $P \to K_{()} P$ is not valid. -/
theorem not_valid_var_imp_know_twoWorldSingleAgentModel :
    ¬ twoWorldSingleAgentModel.Valid (.imp (.var ()) (.know () (.var ()))) := by
  intro hVal
  have hFalse : false ∈ twoWorldSingleAgentModel.val () :=
    hVal true rfl false (Set.mem_univ _)
  simp [twoWorldSingleAgentModel_val] at hFalse

/-- In `twoWorldSingleAgentModel`, the formula $P \to B_{()} P$ is not valid. -/
theorem not_valid_var_imp_believe_twoWorldSingleAgentModel :
    ¬ twoWorldSingleAgentModel.Valid (.imp (.var ()) (.believe () (.var ()))) := by
  intro hVal
  have hFalse : false ∈ twoWorldSingleAgentModel.val () :=
    hVal true rfl false (Set.mem_univ _)
  simp [twoWorldSingleAgentModel_val] at hFalse

/-- Direct refutation of Theorem 4.5 (Theorem 2, Section 4, line 659) when
$|Ag| = 1$ (without assuming reflexivity): for the 1-agent model
`twoWorldSingleAgentModel.toRelationalModel`, there exists no proper relational model
$\tilde{\mathcal{N}}$ (reflexive or non-reflexive) with a surjective bounded morphism onto
`twoWorldSingleAgentModel.toRelationalModel`. -/
theorem not_exists_proper_boundedMorphism_twoWorldSingleAgentModel
    {W' : Type*} (N' : RelationalModel Unit Unit W') (π : W' → Bool)
    (hProp : N'.IsProper) (hSurj : Function.Surjective π) :
    ¬ RelationalModel.IsBoundedMorphism N' twoWorldSingleAgentModel.toRelationalModel π := by
  intro hBM
  have hValN' : N'.Valid (.imp (.var ()) (.know () (.var ()))) :=
    valid_var_imp_know_of_isProper_of_unique' hProp () ()
  have hVal2 :
      twoWorldSingleAgentModel.toRelationalModel.Valid (.imp (.var ()) (.know () (.var ()))) :=
    (hBM.valid_iff_of_surjective hSurj _).1 hValN'
  exact not_valid_var_imp_know_epistemic_twoWorldSingleAgentModel hVal2

/-- Counterexample showing that relational properization requires $|Ag| \ge 2$: for the 1-agent
introspective relational model `twoWorldSingleAgentModel.toRelationalModel`, there exists no
proper reflexive relational model $\tilde{\mathcal{N}}$ with a surjective bounded morphism onto
`twoWorldSingleAgentModel.toRelationalModel`. -/
theorem not_exists_proper_refl_boundedMorphism_twoWorldSingleAgentModel
    {W' : Type*} (N' : RelationalModel Unit Unit W') (π : W' → Bool)
    (hProp : N'.IsProper) (hRefl : N'.IsRefl) (hSurj : Function.Surjective π) :
    ¬ RelationalModel.IsBoundedMorphism N' twoWorldSingleAgentModel.toRelationalModel π := by
  intro hBM
  have hValN' : N'.Valid (.imp (.var ()) (.know () (.var ()))) :=
    valid_var_imp_know_of_isProper_of_unique hProp hRefl () ()
  have hVal2 :
      twoWorldSingleAgentModel.toRelationalModel.Valid (.imp (.var ()) (.know () (.var ()))) :=
    (hBM.valid_iff_of_surjective hSurj _).1 hValN'
  exact not_valid_var_imp_know_epistemic_twoWorldSingleAgentModel hVal2

/-- Counterexample showing that for $|Ag| = 1$, no `SimplicialBeliefModel` can have the same
validities as the 1-agent relational belief model `twoWorldSingleAgentModel` (since every
1-agent `SimplicialBeliefModel` validates $P \to K_{()} P$ and $P \to B_{()} P$, whereas
`twoWorldSingleAgentModel` refutes both). -/
theorem not_exists_simplicialBeliefModel_same_valid_twoWorldSingleAgentModel
    {N : Type*} (M : SimplicialBeliefModel Unit Unit N) :
    ¬ (∀ φ : Formula Unit Unit, M.Valid φ ↔ twoWorldSingleAgentModel.Valid φ) := by
  intro hEquiv
  exact not_valid_var_imp_believe_twoWorldSingleAgentModel
    ((hEquiv (.imp (.var ()) (.believe () (.var ())))).1
      (M.valid_var_imp_believe_of_unique () ()))

/-! ### Section 5: Direct Theorem 5.1 / Theorem 3 Boundary Witnesses -/

/-- Polymorphic two-world single-agent relational belief model over any atom type `P` (including
countably infinite `P = ℕ`) with universal $R_a = Q_a = \mathrm{Set.univ}$ and
$v(p) = \{\mathrm{true}\}$. -/
def twoWorldModelOf (Ag P : Type*) : RelationalBeliefModel Ag P Bool where
  nonempty_world := ⟨true⟩
  rel _ := Set.univ
  isIntrospective _ := ⟨SetRel.isRefl_univ, SetRel.isSymm_univ, SetRel.isTrans_univ⟩
  bel _ := Set.univ
  bel_sub_rel _ := Set.Subset.rfl
  bel_serial _ _ := ⟨true, Set.mem_univ _⟩
  bel_const _ _ _ _ := rfl
  val _ := {true}

/-- Direct refutation of Theorem 4.5 (Theorem 2, Section 4, line 659) when
$|Ag| = 0$ (`Empty`): for the 0-agent two-world model
`(twoWorldModelOf Empty Unit).toRelationalModel`, there exists no proper relational model with a
surjection (a fortiori no surjective bounded morphism) onto `Bool`. -/
theorem not_exists_proper_boundedMorphism_twoWorldEmptyAgentModel
    {W' : Type*} (N' : RelationalModel Empty Unit W') (π : W' → Bool)
    (hProp : N'.IsProper) (hSurj : Function.Surjective π) :
    ¬ RelationalModel.IsBoundedMorphism N' (twoWorldModelOf Empty Unit).toRelationalModel π := by
  intro _
  have : Subsingleton W' := subsingleton_of_isProper_of_isEmpty hProp
  obtain ⟨w₁, hw₁⟩ := hSurj true
  obtain ⟨w₂, hw₂⟩ := hSurj false
  exact absurd (hw₁.symm.trans ((congrArg π (Subsingleton.elim w₁ w₂)).trans hw₂)) (by decide)

/-- In `twoWorldModelOf Ag P`, the formula $P \to B_a P$ is not valid for any agent `a` and atom
`p`. -/
theorem not_valid_var_imp_believe_twoWorldModelOf (Ag P : Type*) (a : Ag) (p : P) :
    ¬ (twoWorldModelOf Ag P).Valid (.imp (.var p) (.believe a (.var p))) := by
  intro hVal
  have hFalse : false ∈ (twoWorldModelOf Ag P).val p := hVal true rfl false (Set.mem_univ _)
  simp [twoWorldModelOf] at hFalse

/-- By soundness of $\mathsf{FULL}$ on relational belief models, $P \to B_a P$ is not a theorem of
$\mathsf{FULL}$ for any agent `a` and atom `p` (even when $|Ag| = 1$). -/
theorem not_fullTheorem_var_imp_believe (Ag P : Type*) (a : Ag) (p : P) :
    ¬ FullTheorem (.imp (.var p) (.believe a (.var p))) :=
  fun hThm => not_valid_var_imp_believe_twoWorldModelOf Ag P a p
    (hThm.valid_relationalBeliefModel (twoWorldModelOf Ag P))

/-- Direct refutation of completeness in Theorem 5.1 (Theorem 3, Section 5,
line 800) when $|Ag| = 1$ (over the finite agent set `Ag = Unit` and countably infinite atom set
`P = ℕ`): $P_0 \to B_{()} P_0$ is valid in every single-agent simplicial belief model, yet is not a
theorem of $\mathsf{FULL}$. -/
theorem not_complete_full_single_agent :
    ¬ (∀ φ : Formula Unit ℕ,
      (∀ ⦃N : Type⦄ (M : SimplicialBeliefModel Unit ℕ N), M.Valid φ) → FullTheorem φ) := by
  intro hComp
  exact not_fullTheorem_var_imp_believe Unit ℕ () 0
    (hComp (.imp (.var 0) (.believe () (.var 0)))
      fun _ M => M.valid_var_imp_believe_of_unique () 0)

/-- Direct refutation of completeness in Theorem 5.1 (Theorem 3, Section 5,
line 800) for perspective-serial simplicial belief models when $|Ag| = 1$ (over `Ag = Unit` and
countably infinite `P = ℕ`). -/
theorem not_complete_full_single_agent_perspectiveSerial :
    ¬ (∀ φ : Formula Unit ℕ, ValidInAllSimplicialBeliefModels φ → FullTheorem φ) := by
  intro hComp
  exact not_fullTheorem_var_imp_believe Unit ℕ () 0
    (hComp (.imp (.var 0) (.believe () (.var 0)))
      fun _ M _ => M.valid_var_imp_believe_of_unique () 0)

/-- Direct refutation of completeness in Theorem 5.1 (Theorem 3, Section 5,
line 800) for node-covering (`IsNodeCovering`, Section 2, lines 326–330) simplicial belief models
when $|Ag| = 1$ (over `Ag = Unit` and countably infinite `P = ℕ`): completeness still requires
$|Ag| \ge 2$. -/
theorem not_complete_full_single_agent_nodeCovering :
    ¬ (∀ φ : Formula Unit ℕ, ValidInAllNodeCoveringModels φ → FullTheorem φ) := by
  intro hComp
  exact not_fullTheorem_var_imp_believe Unit ℕ () 0
    (hComp (.imp (.var 0) (.believe () (.var 0)))
      fun _ M _ => M.valid_var_imp_believe_of_unique () 0)

/-- Polymorphic version of `nonSerialBeliefCounterexample` over any atom type `P` (including
countably infinite `P = ℕ`), with finite $|Ag| = 2$ (`Ag = Bool`) and finite `N = Fin 4`. -/
def nonSerialBeliefCounterexampleOf (P : Type*) : SimplicialBeliefModel Bool P (Fin 4) :=
  SimplicialBeliefModel.ofFinite
    { color := nonSerialColor, complex := nonSerialComplex,
      isUCF := isUCF_nonSerialComplex, val := fun _ => {nonSerialFacet01} }
    (fun _ => nonSerialBeliefSubcomplex) (fun _ => LowerSet.Iic_ne_bot)
    (fun _ => le_sup_left) (fun _ => isUCF_nonSerialBeliefSubcomplex)

/-- Direct refutation of Axiom $\mathsf{D}$ soundness on the unguarded `SimplicialBeliefModel`
carrier (matching `arXiv:2512.14647v1`, Section 2, line 318, before perspective-covering was
added, over finite `Ag = Bool`, countably infinite `P = ℕ`, and finite `N = Fin 4`): Axiom
$\mathsf{D}$ is a theorem of $\mathsf{FULL}$ yet fails on `nonSerialBeliefCounterexampleOf ℕ`.
In `arXiv:2512.14647v2` (`AIML26Submission6.25.26.tex`, Section 2, lines 326–330), the authors
added the perspective-covering assumption (`SimplicialBeliefModel.IsNodeCovering`, matching
`IsPerspectiveSerial` on active nodes), resolving this issue in v2 Theorem 5.1 / Theorem 3. -/
theorem not_sound_full_all_simplicialBeliefModels :
    ¬ (∀ (M : SimplicialBeliefModel Bool ℕ (Fin 4)) (φ : Formula Bool ℕ),
      FullTheorem φ → M.Valid φ) := by
  intro hSound
  have hVal := hSound (nonSerialBeliefCounterexampleOf ℕ)
    (.imp (.believe false (.var 0)) (.neg (.believe false (.neg (.var 0)))))
    (.believeD false (.var 0))
  have h23 : nonSerialFacet23 ∈ (nonSerialBeliefCounterexampleOf ℕ).facets := by
    change nonSerialFacet23 ∈ nonSerialComplex.facets
    rw [facets_nonSerialComplex]; simp
  have hBot :
      (nonSerialBeliefCounterexampleOf ℕ).Satisfies nonSerialFacet23 (.believe false .bot) :=
    fun Y hY hπ => satisfies_believe_bot_nonSerialBeliefCounterexample Y hY hπ
  exact hVal nonSerialFacet23 h23
    (fun Y hY hπ => False.elim (hBot Y hY hπ)) (fun Y hY hπ _ => hBot Y hY hπ)

end Papers.arxiv_2512_14647
