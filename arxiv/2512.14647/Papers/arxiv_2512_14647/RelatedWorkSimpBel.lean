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

public import Papers.arxiv_2512_14647.SimplicialValidity
import Mathlib.Tactic

/-!
# Multiplicity-Ordered Simplicial Belief (`SimpBelModel`)

Formalization of the comparison with Cachin, Lehnherr, and Studer (*"Simplicial Belief"*) in
Section 6 of Adam Bjorndahl and Philip Sink, *"A Semantics for Belief in
Simplicial Complexes"* (`arXiv:2512.14647v2`, `AIML26Submission6.25.26.tex`), on `LowerSet (Set N)`
and `LowerSet.facets`, under standard Lean axioms:

* `SimpBelModel` facets, agent projections, `ℕ∞`-valued multiplicity `colorMult` via `Set.encard`
  (avoiding `Set.ncard` zero-truncation on infinite node sets), preorder `leMult`, color
  intersection `sharesColor`, plausibility `plausible`, and minimum-multiplicity `minPlausible`.
* Primary semantics (`SimpBelModel.Satisfies`, `SimpBelModel.Valid`) and minimum-multiplicity
  semantics (`SimpBelModel.SatisfiesMin`, `SimpBelModel.ValidMin`), both validating
  $K_a \varphi \to B_a \varphi$ (`valid_know_imp_believe`, `validMin_know_imp_believe`).
* Concrete non-UCF witness `nonUCFSimpBelExample` separating $B_{\mathrm{false}} P$ from
  $K_{\mathrm{false}} P$ and separating `SatisfiesMin` from `Satisfies`.
* UCF collapse results showing that imposing `IsUCF` forces $m_a(X) = 1$ and collapses both
  `Satisfies` and `SatisfiesMin` belief to knowledge.
* Three-desiderata separation `exists_simplicialBeliefModel_three_desiderata` via
  `serialFalseBeliefExample`.
-/

@[expose] public section

namespace Papers.arxiv_2512_14647

/-! ### Section 1: Multiplicity, Plausibility, and Belief Semantics (`SimpBelModel`) -/

namespace SimpBelModel

variable {Ag P N : Type*}

/-- The set of facets $\mathcal{F}(S)$ of a `SimpBelModel`. -/
def facets (M : SimpBelModel Ag P N) : Set (Set N) := M.complex.facets
/-- Definitional expansion of `SimpBelModel.facets`. -/
theorem facets_def (M : SimpBelModel Ag P N) : M.facets = M.complex.facets := rfl
/-- Membership in `M.facets` unfolds to `M.complex.IsFacet`. -/
@[simp, grind =] theorem mem_facets_iff (M : SimpBelModel Ag P N) {X : Set N} :
    X ∈ M.facets ↔ M.complex.IsFacet X := LowerSet.mem_facets_iff

/-- The agent projection $\pi_a(X) = V^{-1}(\{a\}) \cap X$ in a `SimpBelModel`. -/
def proj (M : SimpBelModel Ag P N) (a : Ag) (X : Set N) : Set N :=
  Papers.arxiv_2512_14647.proj M.color a X
/-- Definitional expansion of `SimpBelModel.proj`. -/
theorem proj_def (M : SimpBelModel Ag P N) (a : Ag) (X : Set N) :
    M.proj a X = Papers.arxiv_2512_14647.proj M.color a X := rfl
/-- Membership in `M.proj a X`. -/
@[simp, grind =] theorem mem_proj_iff (M : SimpBelModel Ag P N) {a : Ag} {X : Set N} {n : N} :
    n ∈ M.proj a X ↔ M.color n = a ∧ n ∈ X := Iff.rfl

/-- The extended-natural multiplicity
$m_a(X) := |\{n \in X \mid V(n) = a\}| \in \mathbb{N}_\infty$ of $a$-colored nodes in `X`,
defined via `Set.encard` so infinite projections take value `⊤`. -/
noncomputable def colorMult (M : SimpBelModel Ag P N) (a : Ag) (X : Set N) : ℕ∞ :=
  (M.proj a X).encard
/-- Definitional expansion of `SimpBelModel.colorMult`. -/
theorem colorMult_def (M : SimpBelModel Ag P N) (a : Ag) (X : Set N) :
    M.colorMult a X = (M.proj a X).encard := rfl

/-- `M.colorMult a X = ⊤` if and only if the $a$-projection `M.proj a X` is infinite. -/
theorem colorMult_eq_top_iff_infinite (M : SimpBelModel Ag P N) (a : Ag) (X : Set N) :
    M.colorMult a X = ⊤ ↔ (M.proj a X).Infinite :=
  Set.encard_eq_top_iff

/-- On finite $a$-projections, `M.colorMult a X` equals `((M.proj a X).ncard : ℕ∞)`. -/
theorem colorMult_eq_ncard_of_finite (M : SimpBelModel Ag P N) (a : Ag) {X : Set N}
    (hFin : (M.proj a X).Finite) :
    M.colorMult a X = ((M.proj a X).ncard : ℕ∞) :=
  hFin.cast_ncard_eq.symm

/-- The multiplicity preorder $X \le_a Y \iff m_a(X) \le m_a(Y)$. -/
def leMult (M : SimpBelModel Ag P N) (a : Ag) (X Y : Set N) : Prop :=
  M.colorMult a X ≤ M.colorMult a Y
/-- Definitional expansion of `SimpBelModel.leMult`. -/
theorem leMult_def (M : SimpBelModel Ag P N) (a : Ag) (X Y : Set N) :
    M.leMult a X Y = (M.colorMult a X ≤ M.colorMult a Y) := rfl
/-- Characterization of `SimpBelModel.leMult`. -/
@[simp, grind =] theorem leMult_iff (M : SimpBelModel Ag P N) (a : Ag) (X Y : Set N) :
    M.leMult a X Y ↔ M.colorMult a X ≤ M.colorMult a Y := Iff.rfl

/-- An infinite $a$-projection never precedes a finite $a$-projection under `M.leMult`. -/
theorem not_leMult_of_infinite_of_finite (M : SimpBelModel Ag P N) {a : Ag} {X Y : Set N}
    (hX : (M.proj a X).Infinite) (hY : (M.proj a Y).Finite) :
    ¬ M.leMult a X Y := by
  rw [leMult_iff, colorMult_def, colorMult_def, Set.encard_eq_top_iff.mpr hX]
  exact not_le_of_gt hY.encard_lt_top

/-- The $a$-intersection relation $X \sim_a Y \iff \exists n \in X \cap Y, V(n) = a$. -/
def sharesColor (M : SimpBelModel Ag P N) (a : Ag) (X Y : Set N) : Prop :=
  ∃ n ∈ X ∩ Y, M.color n = a
/-- Definitional expansion of `SimpBelModel.sharesColor`. -/
theorem sharesColor_def (M : SimpBelModel Ag P N) (a : Ag) (X Y : Set N) :
    M.sharesColor a X Y = (∃ n ∈ X ∩ Y, M.color n = a) := rfl
/-- Characterization of `SimpBelModel.sharesColor`. -/
@[simp, grind =] theorem sharesColor_iff (M : SimpBelModel Ag P N) (a : Ag) (X Y : Set N) :
    M.sharesColor a X Y ↔ ∃ n ∈ X ∩ Y, M.color n = a := Iff.rfl
/-- Symmetry of the $a$-intersection relation $\sim_a$. -/
theorem sharesColor_comm (M : SimpBelModel Ag P N) (a : Ag) (X Y : Set N) :
    M.sharesColor a X Y ↔ M.sharesColor a Y X := by
  simp only [sharesColor_iff, Set.inter_comm]

/-- Plausibility relation $Y \trianglelefteq_a X \iff m_a(Y) \le m_a(X) \land Y \sim_a X$. -/
def plausible (M : SimpBelModel Ag P N) (a : Ag) (Y X : Set N) : Prop :=
  M.leMult a Y X ∧ M.sharesColor a Y X
/-- Definitional expansion of `SimpBelModel.plausible`. -/
theorem plausible_def (M : SimpBelModel Ag P N) (a : Ag) (Y X : Set N) :
    M.plausible a Y X = (M.leMult a Y X ∧ M.sharesColor a Y X) := rfl
/-- Characterization of `SimpBelModel.plausible`. -/
@[simp, grind =] theorem plausible_iff (M : SimpBelModel Ag P N) (a : Ag) (Y X : Set N) :
    M.plausible a Y X ↔ M.leMult a Y X ∧ M.sharesColor a Y X := Iff.rfl

/-- Minimum-multiplicity plausibility: $Y \trianglelefteq_a X$ and $m_a(Y) \le m_a(Z)$ for all
facets $Z \in \mathcal{F}(S)$ with $Z \trianglelefteq_a X$. -/
def minPlausible (M : SimpBelModel Ag P N) (a : Ag) (Y X : Set N) : Prop :=
  M.plausible a Y X ∧ ∀ Z ∈ M.facets, M.plausible a Z X → M.colorMult a Y ≤ M.colorMult a Z
/-- Definitional expansion of `SimpBelModel.minPlausible`. -/
theorem minPlausible_def (M : SimpBelModel Ag P N) (a : Ag) (Y X : Set N) :
    M.minPlausible a Y X =
      (M.plausible a Y X ∧
        ∀ Z ∈ M.facets, M.plausible a Z X → M.colorMult a Y ≤ M.colorMult a Z) := rfl
/-- Characterization of `SimpBelModel.minPlausible`. -/
@[simp, grind =] theorem minPlausible_iff (M : SimpBelModel Ag P N) (a : Ag) (Y X : Set N) :
    M.minPlausible a Y X ↔
      M.plausible a Y X ∧
        ∀ Z ∈ M.facets, M.plausible a Z X → M.colorMult a Y ≤ M.colorMult a Z := Iff.rfl

/-- Primary satisfaction in `SimpBelModel` using $\sim_a$ for $K_a$ and $\trianglelefteq_a$ for
$B_a$. -/
def Satisfies (M : SimpBelModel Ag P N) (X : Set N) : Formula Ag P → Prop
  | .var p => X ∈ M.val p
  | .bot => False
  | .imp φ ψ => M.Satisfies X φ → M.Satisfies X ψ
  | .know a φ => ∀ Y ∈ M.facets, M.sharesColor a Y X → M.Satisfies Y φ
  | .believe a φ => ∀ Y ∈ M.facets, M.plausible a Y X → M.Satisfies Y φ

section Clauses
variable (M : SimpBelModel Ag P N) (X : Set N)
/-- Satisfaction clause for propositional variables in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_var (p : P) : M.Satisfies X (.var p) ↔ X ∈ M.val p := Iff.rfl
/-- Satisfaction clause for $\bot$ in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_bot : M.Satisfies X .bot ↔ False := Iff.rfl
/-- Satisfaction clause for implication in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_imp (φ ψ : Formula Ag P) :
    M.Satisfies X (.imp φ ψ) ↔ (M.Satisfies X φ → M.Satisfies X ψ) := Iff.rfl
/-- Satisfaction clause for knowledge $K_a \varphi$ in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_know (a : Ag) (φ : Formula Ag P) :
    M.Satisfies X (.know a φ) ↔ ∀ Y ∈ M.facets, M.sharesColor a Y X → M.Satisfies Y φ :=
  Iff.rfl
/-- Satisfaction clause for belief $B_a \varphi$ in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_believe (a : Ag) (φ : Formula Ag P) :
    M.Satisfies X (.believe a φ) ↔ ∀ Y ∈ M.facets, M.plausible a Y X → M.Satisfies Y φ :=
  Iff.rfl
/-- Satisfaction clause for negation $\neg \varphi$ in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_neg (φ : Formula Ag P) :
    M.Satisfies X φ.neg ↔ ¬ M.Satisfies X φ := by
  rw [Formula.neg_def, satisfies_imp, satisfies_bot]
/-- Satisfaction clause for truth $\top$ in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_top : M.Satisfies X .top ↔ True := by
  simp only [Formula.top_def, satisfies_neg, satisfies_bot, not_false_eq_true]
/-- Satisfaction clause for disjunction $\varphi \lor \psi$ in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_or (φ ψ : Formula Ag P) :
    M.Satisfies X (φ.or ψ) ↔ (M.Satisfies X φ ∨ M.Satisfies X ψ) := by
  simp only [Formula.or_def, satisfies_imp, satisfies_neg]; tauto
/-- Satisfaction clause for conjunction $\varphi \land \psi$ in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_and (φ ψ : Formula Ag P) :
    M.Satisfies X (φ.and ψ) ↔ (M.Satisfies X φ ∧ M.Satisfies X ψ) := by
  simp only [Formula.and_def, satisfies_neg, satisfies_imp]; tauto
/-- Satisfaction clause for bi-implication in `SimpBelModel.Satisfies`. -/
@[simp, grind =] theorem satisfies_iff (φ ψ : Formula Ag P) :
    M.Satisfies X (φ.iff ψ) ↔ (M.Satisfies X φ ↔ M.Satisfies X ψ) := by
  simp only [Formula.iff_def, satisfies_and, satisfies_imp]; tauto
end Clauses

/-- Validity of $\varphi \in \mathcal{L}_{KB}(Ag)$ under `SimpBelModel.Satisfies`. -/
def Valid (M : SimpBelModel Ag P N) (φ : Formula Ag P) : Prop :=
  ∀ X ∈ M.facets, M.Satisfies X φ
/-- Definitional expansion of `SimpBelModel.Valid`. -/
theorem valid_def (M : SimpBelModel Ag P N) (φ : Formula Ag P) :
    M.Valid φ = (∀ X ∈ M.facets, M.Satisfies X φ) := rfl
/-- Characterization of `SimpBelModel.Valid`. -/
@[simp, grind =] theorem valid_iff (M : SimpBelModel Ag P N) (φ : Formula Ag P) :
    M.Valid φ ↔ ∀ X ∈ M.facets, M.Satisfies X φ := Iff.rfl

/-- Stronger minimum-multiplicity satisfaction evaluating $B_a \varphi$ over facets
$Y \in \mathcal{F}(S)$ satisfying `M.minPlausible a Y X`. -/
def SatisfiesMin (M : SimpBelModel Ag P N) (X : Set N) : Formula Ag P → Prop
  | .var p => X ∈ M.val p
  | .bot => False
  | .imp φ ψ => M.SatisfiesMin X φ → M.SatisfiesMin X ψ
  | .know a φ => ∀ Y ∈ M.facets, M.sharesColor a Y X → M.SatisfiesMin Y φ
  | .believe a φ => ∀ Y ∈ M.facets, M.minPlausible a Y X → M.SatisfiesMin Y φ

section MinClauses
variable (M : SimpBelModel Ag P N) (X : Set N)
/-- Satisfaction clause for propositional variables in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_var (p : P) :
    M.SatisfiesMin X (.var p) ↔ X ∈ M.val p := Iff.rfl
/-- Satisfaction clause for $\bot$ in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_bot : M.SatisfiesMin X .bot ↔ False := Iff.rfl
/-- Satisfaction clause for implication in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_imp (φ ψ : Formula Ag P) :
    M.SatisfiesMin X (.imp φ ψ) ↔ (M.SatisfiesMin X φ → M.SatisfiesMin X ψ) := Iff.rfl
/-- Satisfaction clause for knowledge $K_a \varphi$ in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_know (a : Ag) (φ : Formula Ag P) :
    M.SatisfiesMin X (.know a φ) ↔ ∀ Y ∈ M.facets, M.sharesColor a Y X → M.SatisfiesMin Y φ :=
  Iff.rfl
/-- Satisfaction clause for belief $B_a \varphi$ in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_believe (a : Ag) (φ : Formula Ag P) :
    M.SatisfiesMin X (.believe a φ) ↔
      ∀ Y ∈ M.facets, M.minPlausible a Y X → M.SatisfiesMin Y φ := Iff.rfl
/-- Satisfaction clause for negation $\neg \varphi$ in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_neg (φ : Formula Ag P) :
    M.SatisfiesMin X φ.neg ↔ ¬ M.SatisfiesMin X φ := by
  rw [Formula.neg_def, satisfiesMin_imp, satisfiesMin_bot]
/-- Satisfaction clause for truth $\top$ in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_top : M.SatisfiesMin X .top ↔ True := by
  simp only [Formula.top_def, satisfiesMin_neg, satisfiesMin_bot, not_false_eq_true]
/-- Satisfaction clause for disjunction $\varphi \lor \psi$ in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_or (φ ψ : Formula Ag P) :
    M.SatisfiesMin X (φ.or ψ) ↔ (M.SatisfiesMin X φ ∨ M.SatisfiesMin X ψ) := by
  simp only [Formula.or_def, satisfiesMin_imp, satisfiesMin_neg]; tauto
/-- Satisfaction clause for conjunction $\varphi \land \psi$ in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_and (φ ψ : Formula Ag P) :
    M.SatisfiesMin X (φ.and ψ) ↔ (M.SatisfiesMin X φ ∧ M.SatisfiesMin X ψ) := by
  simp only [Formula.and_def, satisfiesMin_neg, satisfiesMin_imp]; tauto
/-- Satisfaction clause for bi-implication in `SimpBelModel.SatisfiesMin`. -/
@[simp, grind =] theorem satisfiesMin_iff (φ ψ : Formula Ag P) :
    M.SatisfiesMin X (φ.iff ψ) ↔ (M.SatisfiesMin X φ ↔ M.SatisfiesMin X ψ) := by
  simp only [Formula.iff_def, satisfiesMin_and, satisfiesMin_imp]; tauto
end MinClauses

/-- Validity of $\varphi \in \mathcal{L}_{KB}(Ag)$ under `SimpBelModel.SatisfiesMin`. -/
def ValidMin (M : SimpBelModel Ag P N) (φ : Formula Ag P) : Prop :=
  ∀ X ∈ M.facets, M.SatisfiesMin X φ
/-- Definitional expansion of `SimpBelModel.ValidMin`. -/
theorem validMin_def (M : SimpBelModel Ag P N) (φ : Formula Ag P) :
    M.ValidMin φ = (∀ X ∈ M.facets, M.SatisfiesMin X φ) := rfl
/-- Characterization of `SimpBelModel.ValidMin`. -/
@[simp, grind =] theorem validMin_iff (M : SimpBelModel Ag P N) (φ : Formula Ag P) :
    M.ValidMin φ ↔ ∀ X ∈ M.facets, M.SatisfiesMin X φ := Iff.rfl

/-- Primary multiplicity semantics `Satisfies` validates $K_a \varphi \to B_a \varphi$. -/
theorem valid_know_imp_believe (M : SimpBelModel Ag P N) (a : Ag) (φ : Formula Ag P) :
    M.Valid (.imp (.know a φ) (.believe a φ)) :=
  fun _ _ hKφ Y hY hPl => hKφ Y hY hPl.2

/-- Minimum-multiplicity semantics `SatisfiesMin` also validates $K_a \varphi \to B_a \varphi$. -/
theorem validMin_know_imp_believe (M : SimpBelModel Ag P N) (a : Ag) (φ : Formula Ag P) :
    M.ValidMin (.imp (.know a φ) (.believe a φ)) :=
  fun _ _ hKφ Y hY hMin => hKφ Y hY hMin.1.2

/-! ### Section 2: Collapse of `SimpBelModel` Under the UCF Condition -/

/-- Under `IsUCF M.color M.complex`, every facet $X \in \mathcal{F}(S)$ has $m_a(X) = 1$. -/
theorem colorMult_eq_one_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {X : Set N} (hX : X ∈ M.facets) (a : Ag) :
    M.colorMult a X = 1 := by
  rw [colorMult_def, proj_def, hUCF.proj_eq_singleton hX a, Set.encard_singleton]

/-- Under `IsUCF M.color M.complex`, $\le_a$ is total on $\mathcal{F}(S)$. -/
theorem leMult_of_isUCF {M : SimpBelModel Ag P N} (hUCF : IsUCF M.color M.complex)
    {X Y : Set N} (hX : X ∈ M.facets) (hY : Y ∈ M.facets) (a : Ag) : M.leMult a Y X := by
  rw [leMult_iff, M.colorMult_eq_one_of_isUCF hUCF hY a, M.colorMult_eq_one_of_isUCF hUCF hX a]

/-- Under `IsUCF M.color M.complex`, $Y \sim_a X \iff \pi_a(Y) = \pi_a(X)$ on facets. -/
theorem sharesColor_iff_proj_eq_proj_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {Y X : Set N}
    (hY : Y ∈ M.facets) (hX : X ∈ M.facets) (a : Ag) :
    M.sharesColor a Y X ↔ M.proj a Y = M.proj a X :=
  (hUCF.proj_eq_proj_iff hUCF hY hX a).symm

/-- Under `IsUCF M.color M.complex`, $\trianglelefteq_a$ collapses to $\sim_a$ on facets. -/
theorem plausible_iff_sharesColor_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {Y X : Set N}
    (hY : Y ∈ M.facets) (hX : X ∈ M.facets) (a : Ag) :
    M.plausible a Y X ↔ M.sharesColor a Y X :=
  ⟨fun h => h.2, fun h => ⟨M.leMult_of_isUCF hUCF hX hY a, h⟩⟩

/-- Under `IsUCF M.color M.complex`, $Y \trianglelefteq_a X \iff \pi_a(Y) = \pi_a(X)$ on
facets. -/
theorem plausible_iff_proj_eq_proj_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {Y X : Set N}
    (hY : Y ∈ M.facets) (hX : X ∈ M.facets) (a : Ag) :
    M.plausible a Y X ↔ M.proj a Y = M.proj a X :=
  (M.plausible_iff_sharesColor_of_isUCF hUCF hY hX a).trans
    (M.sharesColor_iff_proj_eq_proj_of_isUCF hUCF hY hX a)

/-- Under `IsUCF M.color M.complex`, `minPlausible` also collapses to $\sim_a$ on facets. -/
theorem minPlausible_iff_sharesColor_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {Y X : Set N}
    (hY : Y ∈ M.facets) (hX : X ∈ M.facets) (a : Ag) :
    M.minPlausible a Y X ↔ M.sharesColor a Y X := by
  refine ⟨fun h => h.1.2, fun h => ⟨⟨M.leMult_of_isUCF hUCF hX hY a, h⟩, ?_⟩⟩
  intro Z hZ _
  rw [M.colorMult_eq_one_of_isUCF hUCF hY a, M.colorMult_eq_one_of_isUCF hUCF hZ a]

/-- Under `IsUCF M.color M.complex`, `minPlausible a Y X ↔ M.proj a Y = M.proj a X` on facets. -/
theorem minPlausible_iff_proj_eq_proj_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {Y X : Set N}
    (hY : Y ∈ M.facets) (hX : X ∈ M.facets) (a : Ag) :
    M.minPlausible a Y X ↔ M.proj a Y = M.proj a X :=
  (M.minPlausible_iff_sharesColor_of_isUCF hUCF hY hX a).trans
    (M.sharesColor_iff_proj_eq_proj_of_isUCF hUCF hY hX a)

/-- Under `IsUCF M.color M.complex`, belief and knowledge coincide in `Satisfies`. -/
theorem satisfies_believe_iff_know_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {X : Set N} (hX : X ∈ M.facets)
    (a : Ag) (φ : Formula Ag P) :
    M.Satisfies X (.believe a φ) ↔ M.Satisfies X (.know a φ) := by
  simp only [satisfies_believe, satisfies_know]
  exact forall₂_congr (fun Y hY =>
    imp_congr_left (M.plausible_iff_sharesColor_of_isUCF hUCF hY hX a))

/-- Under `IsUCF M.color M.complex`, belief and knowledge coincide in `SatisfiesMin`. -/
theorem satisfiesMin_believe_iff_know_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {X : Set N} (hX : X ∈ M.facets)
    (a : Ag) (φ : Formula Ag P) :
    M.SatisfiesMin X (.believe a φ) ↔ M.SatisfiesMin X (.know a φ) := by
  simp only [satisfiesMin_believe, satisfiesMin_know]
  exact forall₂_congr (fun Y hY =>
    imp_congr_left (M.minPlausible_iff_sharesColor_of_isUCF hUCF hY hX a))

/-- Under `IsUCF M.color M.complex`, `SatisfiesMin` and `Satisfies` agree on all formulas at
every facet $X \in \mathcal{F}(S)$. -/
theorem satisfiesMin_iff_satisfies_of_isUCF {M : SimpBelModel Ag P N}
    (hUCF : IsUCF M.color M.complex) {X : Set N} (hX : X ∈ M.facets) (φ : Formula Ag P) :
    M.SatisfiesMin X φ ↔ M.Satisfies X φ := by
  induction φ generalizing X with
  | var p => rfl
  | bot => rfl
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hX) (ihψ hX)
  | know a φ ih =>
    simp only [satisfiesMin_know, satisfies_know]
    exact forall₂_congr (fun Y hY => imp_congr_right (fun _ => ih hY))
  | believe a φ ih =>
    rw [M.satisfiesMin_believe_iff_know_of_isUCF hUCF hX a φ,
      M.satisfies_believe_iff_know_of_isUCF hUCF hX a φ]
    simp only [satisfiesMin_know, satisfies_know]
    exact forall₂_congr (fun Y hY => imp_congr_right (fun _ => ih hY))

end SimpBelModel

/-! ### Section 3: Concrete Non-UCF Witness for `SimpBelModel` -/

private theorem facets_iic_sup_iic_simpBel {N : Type*} {A B : Set N}
    (hAB : ¬ A ⊆ B) (hBA : ¬ B ⊆ A) :
    (LowerSet.Iic A ⊔ LowerSet.Iic B).facets = {A, B} := by
  ext X; rw [LowerSet.mem_facets_iff, LowerSet.isFacet_iff_eq]
  simp only [LowerSet.mem_sup_iff, LowerSet.mem_Iic_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hX, hMax⟩ => hX.imp (fun h => (hMax (Or.inl Set.Subset.rfl) h).symm)
    (fun h => (hMax (Or.inr Set.Subset.rfl) h).symm), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨Or.inl Set.Subset.rfl, fun _ hT hS => hT.elim (Set.Subset.antisymm · hS)
      (fun hTB => False.elim (hAB (hS.trans hTB)))⟩
  · exact ⟨Or.inr Set.Subset.rfl, fun _ hT hS => hT.elim
      (fun hTA => False.elim (hBA (hS.trans hTA))) (Set.Subset.antisymm · hS)⟩

/-- First facet $\{0, 1, 4\}$ of `nonUCFSimpBelExample`, containing two `false`-colored nodes. -/
def nonUCFFacet₁ : Set (Fin 5) := {0, 1, 4}

/-- Second facet $\{0, 2, 3, 4\}$ of `nonUCFSimpBelExample`, containing three `false`-colored
nodes. -/
def nonUCFFacet₂ : Set (Fin 5) := {0, 2, 3, 4}

/-- Concrete non-UCF `SimpBelModel` on `Fin 5` over `Bool` agents (`color n := n.val == 4`):
facet `{0, 1, 4}` has $m_{\mathrm{false}} = 2$, facet `{0, 2, 3, 4}` has $m_{\mathrm{false}} = 3$,
and atom `()` is true only at `{0, 1, 4}`. -/
def nonUCFSimpBelExample : SimpBelModel Bool Unit (Fin 5) where
  color n := n.val == 4
  complex := LowerSet.Iic nonUCFFacet₁ ⊔ LowerSet.Iic nonUCFFacet₂
  val _ := {nonUCFFacet₁}

/-- The facets of `nonUCFSimpBelExample` are `{nonUCFFacet₁, nonUCFFacet₂}`. -/
theorem facets_nonUCFSimpBelExample :
    nonUCFSimpBelExample.facets = {nonUCFFacet₁, nonUCFFacet₂} :=
  facets_iic_sup_iic_simpBel
    (fun h => by
      have h1 : (1 : Fin 5) ∈ nonUCFFacet₂ := h (by simp [nonUCFFacet₁])
      simp [nonUCFFacet₂] at h1)
    (fun h => by
      have h2 : (2 : Fin 5) ∈ nonUCFFacet₁ := h (by simp [nonUCFFacet₂])
      simp [nonUCFFacet₁] at h2)

/-- `nonUCFSimpBelExample` violates `IsUCF`, since `{0, 1, 4}` contains two `false` nodes. -/
theorem not_isUCF_nonUCFSimpBelExample :
    ¬ IsUCF nonUCFSimpBelExample.color nonUCFSimpBelExample.complex := by
  intro hUCF
  have hFac₁ : nonUCFFacet₁ ∈ nonUCFSimpBelExample.complex.facets := by
    change nonUCFFacet₁ ∈ nonUCFSimpBelExample.facets
    rw [facets_nonUCFSimpBelExample]; simp
  obtain ⟨n, _, hu⟩ := hUCF hFac₁ false
  exact absurd ((hu 0 ⟨by simp [nonUCFFacet₁], rfl⟩).trans
    (hu 1 ⟨by simp [nonUCFFacet₁], rfl⟩).symm) (by decide)

private theorem colorMult_false_nonUCFFacet₁ :
    nonUCFSimpBelExample.colorMult false nonUCFFacet₁ = 2 := by
  rw [SimpBelModel.colorMult_def]
  have hProj : nonUCFSimpBelExample.proj false nonUCFFacet₁ =
      (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by
    ext n; simp only [SimpBelModel.mem_proj_iff, nonUCFSimpBelExample, nonUCFFacet₁,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases n <;> decide
  rw [hProj, Set.encard_coe_eq_coe_finsetCard]; decide

private theorem colorMult_false_nonUCFFacet₂ :
    nonUCFSimpBelExample.colorMult false nonUCFFacet₂ = 3 := by
  rw [SimpBelModel.colorMult_def]
  have hProj : nonUCFSimpBelExample.proj false nonUCFFacet₂ =
      (({0, 2, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
    ext n; simp only [SimpBelModel.mem_proj_iff, nonUCFSimpBelExample, nonUCFFacet₂,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases n <;> decide
  rw [hProj, Set.encard_coe_eq_coe_finsetCard]; decide

private theorem nonUCFFacet₁_ne_nonUCFFacet₂ : nonUCFFacet₁ ≠ nonUCFFacet₂ := by
  intro hEq; have h1 : (1 : Fin 5) ∈ nonUCFFacet₂ := hEq ▸ by simp [nonUCFFacet₁]
  simp [nonUCFFacet₂] at h1

/-- At `{0, 1, 4}` in `nonUCFSimpBelExample`, agent `false` believes atom `()` under primary
semantics (`B_false P`) without knowing it (`¬ K_false P`). -/
theorem satisfies_believe_and_not_know_nonUCFSimpBelExample :
    nonUCFSimpBelExample.Satisfies nonUCFFacet₁ (.believe false (.var ())) ∧
      ¬ nonUCFSimpBelExample.Satisfies nonUCFFacet₁ (.know false (.var ())) := by
  refine ⟨?_, ?_⟩
  · intro Y hY hPl
    rw [facets_nonUCFSimpBelExample, Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl
    · simp [nonUCFSimpBelExample]
    · have hLe : (3 : ℕ∞) ≤ (2 : ℕ∞) := by
        simpa [SimpBelModel.leMult_iff, colorMult_false_nonUCFFacet₁,
          colorMult_false_nonUCFFacet₂] using hPl.1
      exact absurd hLe (by decide)
  · intro hK
    have hFac₂ : nonUCFFacet₂ ∈ nonUCFSimpBelExample.facets := by
      rw [facets_nonUCFSimpBelExample]; simp
    have hSh : nonUCFSimpBelExample.sharesColor false nonUCFFacet₂ nonUCFFacet₁ :=
      ⟨0, ⟨by simp [nonUCFFacet₂], by simp [nonUCFFacet₁]⟩, rfl⟩
    have hEq : nonUCFFacet₂ = nonUCFFacet₁ := by
      simpa [nonUCFSimpBelExample] using hK nonUCFFacet₂ hFac₂ hSh
    exact nonUCFFacet₁_ne_nonUCFFacet₂ hEq.symm

/-- At `{0, 2, 3, 4}` in `nonUCFSimpBelExample`, `SatisfiesMin` satisfies $B_{\mathrm{false}} P$
even though `P` is false there and primary `Satisfies` does not satisfy $B_{\mathrm{false}} P$. -/
theorem satisfiesMin_believe_and_not_satisfies_nonUCFSimpBelExample :
    nonUCFSimpBelExample.SatisfiesMin nonUCFFacet₂ (.believe false (.var ())) ∧
      ¬ nonUCFSimpBelExample.Satisfies nonUCFFacet₂ (.believe false (.var ())) ∧
      ¬ nonUCFSimpBelExample.SatisfiesMin nonUCFFacet₂ (.var ()) := by
  have hFac₁ : nonUCFFacet₁ ∈ nonUCFSimpBelExample.facets := by
    rw [facets_nonUCFSimpBelExample]; simp
  have hFac₂ : nonUCFFacet₂ ∈ nonUCFSimpBelExample.facets := by
    rw [facets_nonUCFSimpBelExample]; simp
  have hPl₁₂ : nonUCFSimpBelExample.plausible false nonUCFFacet₁ nonUCFFacet₂ := by
    refine ⟨?_, ⟨0, ⟨by simp [nonUCFFacet₁], by simp [nonUCFFacet₂]⟩, rfl⟩⟩
    rw [SimpBelModel.leMult_iff, colorMult_false_nonUCFFacet₁, colorMult_false_nonUCFFacet₂]
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro Y hY hMin
    rw [facets_nonUCFSimpBelExample, Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl
    · simp [nonUCFSimpBelExample]
    · have hLe : (3 : ℕ∞) ≤ (2 : ℕ∞) := by
        simpa [colorMult_false_nonUCFFacet₁, colorMult_false_nonUCFFacet₂] using
          hMin.2 nonUCFFacet₁ hFac₁ hPl₁₂
      exact absurd hLe (by decide)
  · intro hBel
    have hPl₂₂ : nonUCFSimpBelExample.plausible false nonUCFFacet₂ nonUCFFacet₂ :=
      ⟨le_rfl, ⟨0, ⟨by simp [nonUCFFacet₂], by simp [nonUCFFacet₂]⟩, rfl⟩⟩
    have hEq : nonUCFFacet₂ = nonUCFFacet₁ := by
      simpa [nonUCFSimpBelExample] using hBel nonUCFFacet₂ hFac₂ hPl₂₂
    exact nonUCFFacet₁_ne_nonUCFFacet₂ hEq.symm
  · simp only [SimpBelModel.satisfiesMin_var, nonUCFSimpBelExample, Set.mem_singleton_iff]
    exact nonUCFFacet₁_ne_nonUCFFacet₂.symm

/-! ### Section 4: Three-Desiderata Separation for `SimplicialBeliefModel` -/

/-- In `serialFalseBeliefExample`, belief does not imply knowledge:
$B_{\mathrm{false}} P \to K_{\mathrm{false}} P$ is not valid. -/
theorem not_valid_believe_imp_know_serialFalseBeliefExample :
    ¬ serialFalseBeliefExample.Valid
      (.imp (.believe false (.var ())) (.know false (.var ()))) := by
  intro hValid
  have h02 : serialFacet02 ∈ serialFalseBeliefExample.facets := by
    change serialFacet02 ∈ serialComplex.facets; rw [facets_serialComplex]; simp
  obtain ⟨hB, _, hnK⟩ := satisfies_believe_and_not_var_serialFalseBeliefExample
  exact hnK (hValid serialFacet02 h02 hB)

/-- The subcomplex belief framework `SimplicialBeliefModel` simultaneously satisfies all three
desiderata: (1) UCF holds on $S$ and every $S_a$, (2) $K_a \varphi \to B_a \varphi$ is valid for
every agent $a$ and formula $\varphi$, and (3) $B_a \varphi \to K_a \varphi$ is not valid in
general (even on perspective-serial models). -/
theorem exists_simplicialBeliefModel_three_desiderata :
    ∃ M : SimplicialBeliefModel Bool Unit (Fin 3),
      M.IsPerspectiveSerial ∧
      IsUCF M.color M.complex ∧
      (∀ a : Bool, IsUCF M.color (M.beliefComplex a)) ∧
      (∀ (a : Bool) (φ : Formula Bool Unit), M.Valid (.imp (.know a φ) (.believe a φ))) ∧
      ¬ M.Valid (.imp (.believe false (.var ())) (.know false (.var ()))) :=
  ⟨serialFalseBeliefExample,
    isPerspectiveSerial_serialFalseBeliefExample,
    serialFalseBeliefExample.isUCF,
    serialFalseBeliefExample.isUCF_belief,
    serialFalseBeliefExample.valid_know_imp_believe,
    not_valid_believe_imp_know_serialFalseBeliefExample⟩

end Papers.arxiv_2512_14647
