module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00489.CanonicalModel
import Mathlib.Data.Fintype.EquivFin

/-!
# Many-Valued Modal Logic: Filtrations and Finite Model Property

Subformula-equivalence filtrations $M^\star_{L,\Phi}$ of many-valued Kripke models for
`mv-K`, `mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, and `mv-S5`, preservation of formula valuations
and model classes, finiteness and cardinality bounds $|\mathbf{V}|^{|\Phi|}$, the finite model
property for finite theories, finite-carrier (`Fin (m + 1)`) countermodels, and three-valued
Łukasiewicz benchmarks on $\mathbb{Z}$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00489.filtrationSetoid`, `Papers.arxiv_2501_00489.FiltrationWorld`,
  `Papers.arxiv_2501_00489.filtrationProj`, `Papers.arxiv_2501_00489.filtrationVal`,
  `Papers.arxiv_2501_00489.filtrationRel`, `Papers.arxiv_2501_00489.filtrationModel`:
  filtration equivalence relation, quotient world carrier, atomic valuation, logic-dependent
  accessibility relation, and bundled filtration Kripke model.
- `Papers.arxiv_2501_00489.filtration_rel_of_rel`,
  `Papers.arxiv_2501_00489.filtration_inClass`, `Papers.arxiv_2501_00489.filtration_eval_eq`,
  `Papers.arxiv_2501_00489.filtration_satisfiesLabelled_iff`,
  `Papers.arxiv_2501_00489.filtration_satisfiesSequent_iff`,
  `Papers.arxiv_2501_00489.filtration_modelsSequent_iff`,
  `Papers.arxiv_2501_00489.filtration_modelsTheory_iff`: filtration fundamental theorem,
  model-class preservation, and sequent/theory equivalence.
- `Papers.arxiv_2501_00489.sequentFormulas`, `Papers.arxiv_2501_00489.theoryFormulas`,
  `Papers.arxiv_2501_00489.filtrationTruthMap`,
  `Papers.arxiv_2501_00489.finite_filtrationWorld`,
  `Papers.arxiv_2501_00489.filtrationModel_isFinite`,
  `Papers.arxiv_2501_00489.card_filtrationWorld_le`,
  `Papers.arxiv_2501_00489.HasFiniteModelProperty`,
  `Papers.arxiv_2501_00489.exists_fin_countermodel_of_not_logicDerivable`,
  `Papers.arxiv_2501_00489.exists_finite_countermodel_type0`,
  `Papers.arxiv_2501_00489.hasFiniteModelProperty`,
  `Papers.arxiv_2501_00489.logicDerivable_iff_semanticallyEntailsIn_finite`: finiteness and
  cardinality bound for filtrations, finite model property for all seven logics, finite
  countermodels on `Fin (m + 1)`, and completeness with respect to finite models.

## Source correspondence

- Section 5: filtration equivalence $\equiv_\Phi$ and filtration Kripke model
  $M^\star_{L,\Phi}$ for `mv-K`, `mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, and `mv-S5`;
  Theorem 22; Definition 23; and Theorem 24.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uW uV uC uP

section FiltrationModel

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Equivalence relation $\equiv_\Phi$ on `M.World` identifying worlds that assign the same
truth value in `M` to every formula in `Φ`. -/
def filtrationSetoid (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    Setoid M.World where
  r u v := ∀ φ ∈ Φ, M.eval φ u = M.eval φ v
  iseqv := ⟨fun _ _ _ ↦ rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)⟩

/-- World equivalence under `filtrationSetoid` holds iff both worlds agree on all formulas in `Φ`.
-/
theorem filtrationSetoid_r_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {u v : M.World} :
    (filtrationSetoid M Φ).r u v ↔ ∀ φ ∈ Φ, M.eval φ u = M.eval φ v :=
  Iff.rfl

/-- The quotient world carrier $W^\star_{L,\Phi} = W / {\equiv_\Phi}$ of the filtration model. -/
def FiltrationWorld (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) : Type uW :=
  Quotient (filtrationSetoid M Φ)

/-- Definitional expansion of `FiltrationWorld`. -/
lemma filtrationWorld_def (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    FiltrationWorld M Φ = Quotient (filtrationSetoid M Φ) :=
  rfl

/-- Canonical quotient projection $u \mapsto [u]$ from `M.World` to `FiltrationWorld M Φ`. -/
def filtrationProj (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) (u : M.World) :
    FiltrationWorld M Φ :=
  Quotient.mk (filtrationSetoid M Φ) u

/-- Definitional expansion of `filtrationProj`. -/
lemma filtrationProj_def (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) (u : M.World) :
    filtrationProj M Φ u = Quotient.mk (filtrationSetoid M Φ) u :=
  rfl

/-- Two worlds project to the same filtration class iff they agree on every formula in `Φ`. -/
@[simp, grind =]
theorem filtrationProj_eq_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {u v : M.World} :
    filtrationProj M Φ u = filtrationProj M Φ v ↔ ∀ φ ∈ Φ, M.eval φ u = M.eval φ v :=
  Quotient.eq

/-- The canonical projection `filtrationProj M Φ` is surjective. -/
theorem filtrationProj_surjective (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    Function.Surjective (filtrationProj M Φ) :=
  Quotient.mk_surjective

/-- Nonemptiness of the filtration world carrier inherited from `M.world_nonempty`. -/
instance instNonemptyFiltrationWorld (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    Nonempty (FiltrationWorld M Φ) :=
  ⟨filtrationProj M Φ M.world_nonempty.some⟩

/-- Filtration atomic valuation $I^\star_{L,\Phi}$: maps `[u]` and `p` to `M.val u p` when
`Formula.var p ∈ Φ`, and to `⊥` otherwise. -/
noncomputable def filtrationVal (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P))
    (q : FiltrationWorld M Φ) (p : P) : V :=
  @dite V (Formula.var p ∈ Φ) (Classical.propDecidable _)
    (fun hp ↦ Quotient.lift (fun u ↦ M.val u p)
      (fun u v h ↦ (M.eval_var p u).symm.trans ((h (.var p) hp).trans (M.eval_var p v))) q)
    (fun _ ↦ ⊥)

/-- Definitional expansion of `filtrationVal`. -/
lemma filtrationVal_def (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P))
    (q : FiltrationWorld M Φ) (p : P) :
    filtrationVal M Φ q p = @dite V (Formula.var p ∈ Φ) (Classical.propDecidable _)
      (fun hp ↦ Quotient.lift (fun u ↦ M.val u p)
        (fun u v h ↦ (M.eval_var p u).symm.trans ((h (.var p) hp).trans (M.eval_var p v))) q)
      (fun _ ↦ ⊥) :=
  rfl

/-- For any propositional variable occurring in `Φ`, `filtrationVal` agrees with `M.val`. -/
theorem filtrationVal_proj_of_mem {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {p : P} (hp : Formula.var p ∈ Φ) (u : M.World) :
    filtrationVal M Φ (filtrationProj M Φ u) p = M.val u p := by
  rw [filtrationVal_def, dite_eq_left_of_eq_true (eq_true hp)]
  rfl

/-- For any propositional variable outside `Φ`, `filtrationVal` evaluates to `⊥`. -/
theorem filtrationVal_of_notMem {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {p : P} (hp : Formula.var p ∉ Φ) (q : FiltrationWorld M Φ) :
    filtrationVal M Φ q p = ⊥ := by
  rw [filtrationVal_def, dite_eq_right_of_eq_false (eq_false hp)]

/-- Logic-dependent filtration accessibility relation $R^\star_{L,\Phi}$ on `FiltrationWorld M Φ`
for `mv-K`, `mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, and `mv-S5`. -/
def filtrationRel (L : LogicKind) (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    SetRel (FiltrationWorld M Φ) (FiltrationWorld M Φ) :=
  match L with
  | .mvk | .mvd | .mvt =>
    {p | ∃ u v : M.World,
      filtrationProj M Φ u = p.1 ∧ filtrationProj M Φ v = p.2 ∧ (u, v) ∈ M.rel}
  | .mvk4 =>
    {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
      (∀ φ' : Formula S P, .box φ' ∈ Φ →
        M.eval (.box φ') u ≤ M.eval (.box φ') v ∧ M.eval (.box φ') u ≤ M.eval φ' v) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ →
        M.eval (.dia φ') v ≤ M.eval (.dia φ') u ∧ M.eval φ' v ≤ M.eval (.dia φ') u)}
  | .mvs4 =>
    {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
      (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u ≤ M.eval (.box φ') v) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') v ≤ M.eval (.dia φ') u)}
  | .mvb =>
    {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
      (∀ φ' : Formula S P, .box φ' ∈ Φ →
        M.eval (.box φ') u ≤ M.eval φ' v ∧ M.eval (.box φ') v ≤ M.eval φ' u) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ →
        M.eval φ' v ≤ M.eval (.dia φ') u ∧ M.eval φ' u ≤ M.eval (.dia φ') v)}
  | .mvs5 =>
    {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
      (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u = M.eval (.box φ') v) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') u = M.eval (.dia φ') v)}

/-- Definitional expansion of `filtrationRel`. -/
lemma filtrationRel_def (L : LogicKind) (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    filtrationRel L M Φ =
      match L with
      | .mvk | .mvd | .mvt =>
        {p | ∃ u v : M.World,
          filtrationProj M Φ u = p.1 ∧ filtrationProj M Φ v = p.2 ∧ (u, v) ∈ M.rel}
      | .mvk4 =>
        {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
          (∀ φ' : Formula S P, .box φ' ∈ Φ →
            M.eval (.box φ') u ≤ M.eval (.box φ') v ∧ M.eval (.box φ') u ≤ M.eval φ' v) ∧
          (∀ φ' : Formula S P, .dia φ' ∈ Φ →
            M.eval (.dia φ') v ≤ M.eval (.dia φ') u ∧ M.eval φ' v ≤ M.eval (.dia φ') u)}
      | .mvs4 =>
        {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
          (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u ≤ M.eval (.box φ') v) ∧
          (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') v ≤ M.eval (.dia φ') u)}
      | .mvb =>
        {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
          (∀ φ' : Formula S P, .box φ' ∈ Φ →
            M.eval (.box φ') u ≤ M.eval φ' v ∧ M.eval (.box φ') v ≤ M.eval φ' u) ∧
          (∀ φ' : Formula S P, .dia φ' ∈ Φ →
            M.eval φ' v ≤ M.eval (.dia φ') u ∧ M.eval φ' u ≤ M.eval (.dia φ') v)}
      | .mvs5 =>
        {p | ∀ u v : M.World, filtrationProj M Φ u = p.1 → filtrationProj M Φ v = p.2 →
          (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u = M.eval (.box φ') v) ∧
          (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') u = M.eval (.dia φ') v)} := by
  cases L <;> rfl

/-- Membership characterization for `filtrationRel .mvk`. -/
@[simp, grind =]
theorem mem_filtrationRel_mvk_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ filtrationRel .mvk M Φ ↔
      ∃ u v : M.World, filtrationProj M Φ u = q₁ ∧ filtrationProj M Φ v = q₂ ∧ (u, v) ∈ M.rel :=
  Iff.rfl

/-- Membership characterization for `filtrationRel .mvd`. -/
@[simp, grind =]
theorem mem_filtrationRel_mvd_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ filtrationRel .mvd M Φ ↔
      ∃ u v : M.World, filtrationProj M Φ u = q₁ ∧ filtrationProj M Φ v = q₂ ∧ (u, v) ∈ M.rel :=
  Iff.rfl

/-- Membership characterization for `filtrationRel .mvt`. -/
@[simp, grind =]
theorem mem_filtrationRel_mvt_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ filtrationRel .mvt M Φ ↔
      ∃ u v : M.World, filtrationProj M Φ u = q₁ ∧ filtrationProj M Φ v = q₂ ∧ (u, v) ∈ M.rel :=
  Iff.rfl

/-- Membership characterization for `filtrationRel .mvk4`. -/
@[simp, grind =]
theorem mem_filtrationRel_mvk4_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ filtrationRel .mvk4 M Φ ↔
      ∀ u v : M.World, filtrationProj M Φ u = q₁ → filtrationProj M Φ v = q₂ →
        (∀ φ' : Formula S P, .box φ' ∈ Φ →
          M.eval (.box φ') u ≤ M.eval (.box φ') v ∧ M.eval (.box φ') u ≤ M.eval φ' v) ∧
        (∀ φ' : Formula S P, .dia φ' ∈ Φ →
          M.eval (.dia φ') v ≤ M.eval (.dia φ') u ∧ M.eval φ' v ≤ M.eval (.dia φ') u) :=
  Iff.rfl

/-- Membership characterization for `filtrationRel .mvs4`. -/
@[simp, grind =]
theorem mem_filtrationRel_mvs4_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ filtrationRel .mvs4 M Φ ↔
      ∀ u v : M.World, filtrationProj M Φ u = q₁ → filtrationProj M Φ v = q₂ →
        (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u ≤ M.eval (.box φ') v) ∧
        (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') v ≤ M.eval (.dia φ') u) :=
  Iff.rfl

/-- Membership characterization for `filtrationRel .mvb`. -/
@[simp, grind =]
theorem mem_filtrationRel_mvb_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ filtrationRel .mvb M Φ ↔
      ∀ u v : M.World, filtrationProj M Φ u = q₁ → filtrationProj M Φ v = q₂ →
        (∀ φ' : Formula S P, .box φ' ∈ Φ →
          M.eval (.box φ') u ≤ M.eval φ' v ∧ M.eval (.box φ') v ≤ M.eval φ' u) ∧
        (∀ φ' : Formula S P, .dia φ' ∈ Φ →
          M.eval φ' v ≤ M.eval (.dia φ') u ∧ M.eval φ' u ≤ M.eval (.dia φ') v) :=
  Iff.rfl

/-- Membership characterization for `filtrationRel .mvs5`. -/
@[simp, grind =]
theorem mem_filtrationRel_mvs5_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ filtrationRel .mvs5 M Φ ↔
      ∀ u v : M.World, filtrationProj M Φ u = q₁ → filtrationProj M Φ v = q₂ →
        (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u = M.eval (.box φ') v) ∧
        (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') u = M.eval (.dia φ') v) :=
  Iff.rfl

/-- Representative-level characterization of `filtrationRel .mvk4` on a subformula-closed set `Φ`.
-/
theorem mem_filtrationRel_mvk4_proj_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    (hΦ : IsSubformulaClosed Φ) {u v : M.World} :
    (filtrationProj M Φ u, filtrationProj M Φ v) ∈ filtrationRel .mvk4 M Φ ↔
      (∀ φ' : Formula S P, .box φ' ∈ Φ →
        M.eval (.box φ') u ≤ M.eval (.box φ') v ∧ M.eval (.box φ') u ≤ M.eval φ' v) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ →
        M.eval (.dia φ') v ≤ M.eval (.dia φ') u ∧ M.eval φ' v ≤ M.eval (.dia φ') u) := by
  rw [mem_filtrationRel_mvk4_iff]
  refine ⟨fun h ↦ h u v rfl rfl, fun ⟨hbox, hdia⟩ u' v' hu' hv' ↦ ?_⟩
  rw [filtrationProj_eq_iff] at hu' hv'
  refine ⟨fun φ' hφ' ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · have hφ'_sub := hΦ.box_mem_imp_mem hφ'
    rw [hu' (.box φ') hφ', hv' (.box φ') hφ', hv' φ' hφ'_sub]
    exact hbox φ' hφ'
  · have hφ'_sub := hΦ.dia_mem_imp_mem hφ'
    rw [hu' (.dia φ') hφ', hv' (.dia φ') hφ', hv' φ' hφ'_sub]
    exact hdia φ' hφ'

/-- Representative-level characterization of `filtrationRel .mvs4`. -/
theorem mem_filtrationRel_mvs4_proj_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {u v : M.World} :
    (filtrationProj M Φ u, filtrationProj M Φ v) ∈ filtrationRel .mvs4 M Φ ↔
      (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u ≤ M.eval (.box φ') v) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') v ≤ M.eval (.dia φ') u) := by
  rw [mem_filtrationRel_mvs4_iff]
  refine ⟨fun h ↦ h u v rfl rfl, fun ⟨hbox, hdia⟩ u' v' hu' hv' ↦ ?_⟩
  rw [filtrationProj_eq_iff] at hu' hv'
  refine ⟨fun φ' hφ' ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · rw [hu' (.box φ') hφ', hv' (.box φ') hφ']
    exact hbox φ' hφ'
  · rw [hu' (.dia φ') hφ', hv' (.dia φ') hφ']
    exact hdia φ' hφ'

/-- Representative-level characterization of `filtrationRel .mvb` on a subformula-closed set `Φ`. -/
theorem mem_filtrationRel_mvb_proj_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    (hΦ : IsSubformulaClosed Φ) {u v : M.World} :
    (filtrationProj M Φ u, filtrationProj M Φ v) ∈ filtrationRel .mvb M Φ ↔
      (∀ φ' : Formula S P, .box φ' ∈ Φ →
        M.eval (.box φ') u ≤ M.eval φ' v ∧ M.eval (.box φ') v ≤ M.eval φ' u) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ →
        M.eval φ' v ≤ M.eval (.dia φ') u ∧ M.eval φ' u ≤ M.eval (.dia φ') v) := by
  rw [mem_filtrationRel_mvb_iff]
  refine ⟨fun h ↦ h u v rfl rfl, fun ⟨hbox, hdia⟩ u' v' hu' hv' ↦ ?_⟩
  rw [filtrationProj_eq_iff] at hu' hv'
  refine ⟨fun φ' hφ' ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · have hφ'_sub := hΦ.box_mem_imp_mem hφ'
    rw [hu' (.box φ') hφ', hv' (.box φ') hφ', hu' φ' hφ'_sub, hv' φ' hφ'_sub]
    exact hbox φ' hφ'
  · have hφ'_sub := hΦ.dia_mem_imp_mem hφ'
    rw [hu' (.dia φ') hφ', hv' (.dia φ') hφ', hu' φ' hφ'_sub, hv' φ' hφ'_sub]
    exact hdia φ' hφ'

/-- Representative-level characterization of `filtrationRel .mvs5`. -/
theorem mem_filtrationRel_mvs5_proj_iff {M : KripkeModel.{uW} S P} {Φ : Set (Formula S P)}
    {u v : M.World} :
    (filtrationProj M Φ u, filtrationProj M Φ v) ∈ filtrationRel .mvs5 M Φ ↔
      (∀ φ' : Formula S P, .box φ' ∈ Φ → M.eval (.box φ') u = M.eval (.box φ') v) ∧
      (∀ φ' : Formula S P, .dia φ' ∈ Φ → M.eval (.dia φ') u = M.eval (.dia φ') v) := by
  rw [mem_filtrationRel_mvs5_iff]
  refine ⟨fun h ↦ h u v rfl rfl, fun ⟨hbox, hdia⟩ u' v' hu' hv' ↦ ?_⟩
  rw [filtrationProj_eq_iff] at hu' hv'
  refine ⟨fun φ' hφ' ↦ ?_, fun φ' hφ' ↦ ?_⟩
  · rw [hu' (.box φ') hφ', hv' (.box φ') hφ']
    exact hbox φ' hφ'
  · rw [hu' (.dia φ') hφ', hv' (.dia φ') hφ']
    exact hdia φ' hφ'

/-- The $L$-filtration $M^\star_{L,\Phi}$ of a many-valued Kripke model `M` through `Φ`. -/
noncomputable def filtrationModel (L : LogicKind) (M : KripkeModel.{uW} S P)
    (Φ : Set (Formula S P)) : KripkeModel.{uW} S P where
  World := FiltrationWorld M Φ
  world_nonempty := instNonemptyFiltrationWorld M Φ
  rel := filtrationRel L M Φ
  val := filtrationVal M Φ

/-- World carrier of `filtrationModel L M Φ`. -/
@[simp]
theorem filtrationModel_world (L : LogicKind) (M : KripkeModel.{uW} S P)
    (Φ : Set (Formula S P)) :
    (filtrationModel L M Φ).World = FiltrationWorld M Φ :=
  rfl

/-- Accessibility relation of `filtrationModel L M Φ`. -/
@[simp]
theorem filtrationModel_rel (L : LogicKind) (M : KripkeModel.{uW} S P)
    (Φ : Set (Formula S P)) :
    (filtrationModel L M Φ).rel = filtrationRel L M Φ :=
  rfl

/-- Atomic valuation of `filtrationModel L M Φ`. -/
@[simp]
theorem filtrationModel_val (L : LogicKind) (M : KripkeModel.{uW} S P)
    (Φ : Set (Formula S P)) :
    (filtrationModel L M Φ).val = filtrationVal M Φ :=
  rfl

/-- Pointwise evaluation of the atomic valuation of `filtrationModel L M Φ`. -/
lemma filtrationModel_val_apply (L : LogicKind) (M : KripkeModel.{uW} S P)
    (Φ : Set (Formula S P)) (q : FiltrationWorld M Φ) (p : P) :
    (filtrationModel L M Φ).val q p = filtrationVal M Φ q p :=
  rfl

/-- Membership characterization for the accessibility relation of `filtrationModel L M Φ`. -/
lemma mem_filtrationModel_rel_iff (L : LogicKind) (M : KripkeModel.{uW} S P)
    (Φ : Set (Formula S P)) {q₁ q₂ : FiltrationWorld M Φ} :
    (q₁, q₂) ∈ (filtrationModel L M Φ).rel ↔ (q₁, q₂) ∈ filtrationRel L M Φ :=
  Iff.rfl

end FiltrationModel

section SequentAndTheoryFormulas

variable {V : Type uV} {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- The set of all modal formulas occurring in the antecedent or succedent of a sequent `s`. -/
def sequentFormulas (s : Sequent S P) : Set (Formula S P) :=
  Prod.fst '' (s.antecedent ∪ s.succedent)

/-- Definitional expansion of `sequentFormulas`. -/
lemma sequentFormulas_def (s : Sequent S P) :
    sequentFormulas s = Prod.fst '' (s.antecedent ∪ s.succedent) :=
  rfl

/-- Membership characterization for `sequentFormulas`. -/
@[simp, grind =]
theorem mem_sequentFormulas_iff {s : Sequent S P} {φ : Formula S P} :
    φ ∈ sequentFormulas s ↔ ∃ k : V, (φ, k) ∈ s.antecedent ∪ s.succedent := by
  simp only [sequentFormulas_def, Set.mem_image]
  exact ⟨fun ⟨⟨ψ, k⟩, hmem, heq⟩ ↦ ⟨k, heq ▸ hmem⟩, fun ⟨k, hmem⟩ ↦ ⟨(φ, k), hmem, rfl⟩⟩

/-- Every sequent contains only finitely many formulas. -/
theorem sequentFormulas_finite (s : Sequent S P) : (sequentFormulas s).Finite :=
  (s.antecedent_finite.union s.succedent_finite).image Prod.fst

/-- Subset characterization for `sequentFormulas s ⊆ Φ`. -/
theorem sequentFormulas_subset_iff {s : Sequent S P} {Φ : Set (Formula S P)} :
    sequentFormulas s ⊆ Φ ↔
      (∀ lf ∈ s.antecedent, lf.1 ∈ Φ) ∧ (∀ lf ∈ s.succedent, lf.1 ∈ Φ) := by
  rw [sequentFormulas_def, Set.image_subset_iff, Set.union_subset_iff]
  rfl

/-- The union of all formulas occurring in any sequent of a theory `Th`. -/
def theoryFormulas (Th : Set (Sequent S P)) : Set (Formula S P) :=
  ⋃ s ∈ Th, sequentFormulas s

/-- Definitional expansion of `theoryFormulas`. -/
lemma theoryFormulas_def (Th : Set (Sequent S P)) :
    theoryFormulas Th = ⋃ s ∈ Th, sequentFormulas s :=
  rfl

/-- Membership characterization for `theoryFormulas`. -/
@[simp, grind =]
theorem mem_theoryFormulas_iff {Th : Set (Sequent S P)} {φ : Formula S P} :
    φ ∈ theoryFormulas Th ↔ ∃ s ∈ Th, φ ∈ sequentFormulas s := by
  simp only [theoryFormulas_def, Set.mem_iUnion, exists_prop]

/-- Any finite theory contains only finitely many formulas. -/
theorem theoryFormulas_finite {Th : Set (Sequent S P)} (hTh : Th.Finite) :
    (theoryFormulas Th).Finite :=
  hTh.biUnion fun s _ ↦ sequentFormulas_finite s

/-- Every sequent in `Th` has its formulas included in `theoryFormulas Th`. -/
theorem sequentFormulas_subset_theoryFormulas {Th : Set (Sequent S P)} {s : Sequent S P}
    (hs : s ∈ Th) : sequentFormulas s ⊆ theoryFormulas Th :=
  Set.subset_biUnion_of_mem hs

/-- Subset characterization for `theoryFormulas Th ⊆ Φ`. -/
theorem theoryFormulas_subset_iff {Th : Set (Sequent S P)} {Φ : Set (Formula S P)} :
    theoryFormulas Th ⊆ Φ ↔ ∀ s ∈ Th, sequentFormulas s ⊆ Φ :=
  Set.iUnion₂_subset_iff

end SequentAndTheoryFormulas

section FiltrationTheorem

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- The quotient projection preserves accessibility from `M` to `filtrationModel L M Φ` whenever
`Φ` is subformula-closed and `M.InClass L`. -/
theorem filtration_rel_of_rel (L : LogicKind) (M : KripkeModel.{uW} S P)
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {u v : M.World} (huv : (u, v) ∈ M.rel) :
    (filtrationProj M Φ u, filtrationProj M Φ v) ∈ (filtrationModel L M Φ).rel := by
  rw [filtrationModel_rel]
  cases L with
  | mvk | mvd | mvt =>
    exact ⟨u, v, rfl, rfl, huv⟩
  | mvk4 =>
    have htrans : M.IsTransitive := (KripkeModel.inClass_mvk4_iff M).mp hL
    rw [KripkeModel.isTransitive_iff] at htrans
    refine (mem_filtrationRel_mvk4_proj_iff hΦ).mpr ⟨fun φ' _ ↦ ⟨?_, ?_⟩, fun φ' _ ↦ ⟨?_, ?_⟩⟩
    · rw [KripkeModel.le_eval_box_iff]
      intro w hw
      exact M.eval_box_le_of_mem_succ (htrans huv hw) φ'
    · exact M.eval_box_le_of_mem_succ huv φ'
    · rw [KripkeModel.eval_dia_le_iff]
      intro w hw
      exact M.le_eval_dia_of_mem_succ (htrans huv hw) φ'
    · exact M.le_eval_dia_of_mem_succ huv φ'
  | mvs4 =>
    have hpre : M.IsPreordered := (KripkeModel.inClass_mvs4_iff M).mp hL
    have htrans := KripkeModel.isTransitive_iff.mp hpre.2
    refine mem_filtrationRel_mvs4_proj_iff.mpr ⟨fun φ' _ ↦ ?_, fun φ' _ ↦ ?_⟩
    · rw [KripkeModel.le_eval_box_iff]
      intro w hw
      exact M.eval_box_le_of_mem_succ (htrans huv hw) φ'
    · rw [KripkeModel.eval_dia_le_iff]
      intro w hw
      exact M.le_eval_dia_of_mem_succ (htrans huv hw) φ'
  | mvb =>
    have hsymm : M.IsSymmetric := (KripkeModel.inClass_mvb_iff M).mp hL
    have hvu : (v, u) ∈ M.rel := KripkeModel.isSymmetric_iff.mp hsymm huv
    refine (mem_filtrationRel_mvb_proj_iff hΦ).mpr ⟨fun φ' _ ↦ ⟨?_, ?_⟩, fun φ' _ ↦ ⟨?_, ?_⟩⟩
    · exact M.eval_box_le_of_mem_succ huv φ'
    · exact M.eval_box_le_of_mem_succ hvu φ'
    · exact M.le_eval_dia_of_mem_succ huv φ'
    · exact M.le_eval_dia_of_mem_succ hvu φ'
  | mvs5 =>
    have heq : M.IsEquivalence := (KripkeModel.inClass_mvs5_iff M).mp hL
    obtain ⟨_, htrans, hsymm⟩ :=
      KripkeModel.isEquivalence_iff_isReflexive_isTransitive_isSymmetric.mp heq
    have htrans' := KripkeModel.isTransitive_iff.mp htrans
    have hsymm' := KripkeModel.isSymmetric_iff.mp hsymm
    have hsucc : M.succ u = M.succ v := by
      ext w
      simp only [KripkeModel.mem_succ_iff]
      exact ⟨fun huw ↦ htrans' (hsymm' huv) huw, fun hvw ↦ htrans' huv hvw⟩
    refine mem_filtrationRel_mvs5_proj_iff.mpr ⟨fun φ' _ ↦ ?_, fun φ' _ ↦ ?_⟩
    · simp only [KripkeModel.eval_box, hsucc]
    · simp only [KripkeModel.eval_dia, hsucc]

/-- For every logic `L`, if `M` belongs to the characteristic model class `M.InClass L`, then its
$L$-filtration `filtrationModel L M Φ` also belongs to `InClass L`. -/
theorem filtration_inClass (L : LogicKind) (M : KripkeModel.{uW} S P)
    (Φ : Set (Formula S P)) (hL : M.InClass L) :
    (filtrationModel L M Φ).InClass L := by
  cases L with
  | mvk =>
    exact KripkeModel.inClass_mvk _
  | mvd =>
    have hser : M.IsSerial := (KripkeModel.inClass_mvd_iff M).mp hL
    rw [KripkeModel.inClass_mvd_iff, KripkeModel.isSerial_iff]
    intro q
    obtain ⟨u, rfl⟩ := filtrationProj_surjective M Φ q
    obtain ⟨v, huv⟩ := KripkeModel.isSerial_iff.mp hser u
    exact ⟨filtrationProj M Φ v, u, v, rfl, rfl, huv⟩
  | mvt =>
    have hrefl : M.IsReflexive := (KripkeModel.inClass_mvt_iff M).mp hL
    rw [KripkeModel.inClass_mvt_iff, KripkeModel.isReflexive_iff]
    intro q
    obtain ⟨u, rfl⟩ := filtrationProj_surjective M Φ q
    exact ⟨u, u, rfl, rfl, KripkeModel.isReflexive_iff.mp hrefl u⟩
  | mvk4 =>
    rw [KripkeModel.inClass_mvk4_iff, KripkeModel.isTransitive_iff]
    intro q₁ q₂ q₃ h₁₂ h₂₃ u w hu hw
    obtain ⟨v, rfl⟩ := filtrationProj_surjective M Φ q₂
    have h₁₂' := ((mem_filtrationRel_mvk4_iff).mp
      ((mem_filtrationModel_rel_iff .mvk4 M Φ).mp h₁₂)) u v hu rfl
    have h₂₃' := ((mem_filtrationRel_mvk4_iff).mp
      ((mem_filtrationModel_rel_iff .mvk4 M Φ).mp h₂₃)) v w rfl hw
    refine ⟨fun φ' hφ' ↦ ?_, fun φ' hφ' ↦ ?_⟩
    · exact ⟨(h₁₂'.1 φ' hφ').1.trans (h₂₃'.1 φ' hφ').1,
        (h₁₂'.1 φ' hφ').1.trans (h₂₃'.1 φ' hφ').2⟩
    · exact ⟨(h₂₃'.2 φ' hφ').1.trans (h₁₂'.2 φ' hφ').1,
        (h₂₃'.2 φ' hφ').2.trans (h₁₂'.2 φ' hφ').1⟩
  | mvs4 =>
    rw [KripkeModel.inClass_mvs4_iff, KripkeModel.isPreordered_iff,
      KripkeModel.isReflexive_iff, KripkeModel.isTransitive_iff]
    refine ⟨?_, ?_⟩
    · intro q u v hu hv
      have huv : filtrationProj M Φ u = filtrationProj M Φ v := hu.trans hv.symm
      rw [filtrationProj_eq_iff] at huv
      exact ⟨fun φ' hφ' ↦ le_of_eq (huv _ hφ'), fun φ' hφ' ↦ le_of_eq (huv _ hφ').symm⟩
    · intro q₁ q₂ q₃ h₁₂ h₂₃ u w hu hw
      obtain ⟨v, rfl⟩ := filtrationProj_surjective M Φ q₂
      have h₁₂' := ((mem_filtrationRel_mvs4_iff).mp
        ((mem_filtrationModel_rel_iff .mvs4 M Φ).mp h₁₂)) u v hu rfl
      have h₂₃' := ((mem_filtrationRel_mvs4_iff).mp
        ((mem_filtrationModel_rel_iff .mvs4 M Φ).mp h₂₃)) v w rfl hw
      exact ⟨fun φ' hφ' ↦ (h₁₂'.1 φ' hφ').trans (h₂₃'.1 φ' hφ'),
        fun φ' hφ' ↦ (h₂₃'.2 φ' hφ').trans (h₁₂'.2 φ' hφ')⟩
  | mvb =>
    rw [KripkeModel.inClass_mvb_iff, KripkeModel.isSymmetric_iff]
    intro q₁ q₂ h₁₂ v u hv hu
    have h₁₂' := ((mem_filtrationRel_mvb_iff).mp
      ((mem_filtrationModel_rel_iff .mvb M Φ).mp h₁₂)) u v hu hv
    exact ⟨fun φ' hφ' ↦ ⟨(h₁₂'.1 φ' hφ').2, (h₁₂'.1 φ' hφ').1⟩,
      fun φ' hφ' ↦ ⟨(h₁₂'.2 φ' hφ').2, (h₁₂'.2 φ' hφ').1⟩⟩
  | mvs5 =>
    rw [KripkeModel.inClass_mvs5_iff, KripkeModel.isEquivalence_iff,
      KripkeModel.isReflexive_iff, KripkeModel.isEuclidean_iff]
    refine ⟨?_, ?_⟩
    · intro q u v hu hv
      have huv : filtrationProj M Φ u = filtrationProj M Φ v := hu.trans hv.symm
      rw [filtrationProj_eq_iff] at huv
      exact ⟨fun φ' hφ' ↦ huv _ hφ', fun φ' hφ' ↦ huv _ hφ'⟩
    · intro q₁ q₂ q₃ h₁₂ h₁₃ v w hv hw
      obtain ⟨u, rfl⟩ := filtrationProj_surjective M Φ q₁
      have h₁₂' := ((mem_filtrationRel_mvs5_iff).mp
        ((mem_filtrationModel_rel_iff .mvs5 M Φ).mp h₁₂)) u v rfl hv
      have h₁₃' := ((mem_filtrationRel_mvs5_iff).mp
        ((mem_filtrationModel_rel_iff .mvs5 M Φ).mp h₁₃)) u w rfl hw
      exact ⟨fun φ' hφ' ↦ (h₁₂'.1 φ' hφ').symm.trans (h₁₃'.1 φ' hφ'),
        fun φ' hφ' ↦ (h₁₂'.2 φ' hφ').symm.trans (h₁₃'.2 φ' hφ')⟩

private theorem eval_box_le_of_filtrationRel {L : LogicKind} {M : KripkeModel.{uW} S P}
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {φ' : Formula S P} (hφ' : .box φ' ∈ Φ) {u v : M.World}
    (hrel : (filtrationProj M Φ u, filtrationProj M Φ v) ∈ (filtrationModel L M Φ).rel) :
    M.eval (.box φ') u ≤ M.eval φ' v := by
  rw [filtrationModel_rel] at hrel
  cases L with
  | mvk | mvd | mvt =>
    obtain ⟨u', v', hu', hv', hu'v'⟩ := hrel
    rw [filtrationProj_eq_iff] at hu' hv'
    calc
      M.eval (.box φ') u = M.eval (.box φ') u' := (hu' (.box φ') hφ').symm
      _ ≤ M.eval φ' v' := M.eval_box_le_of_mem_succ hu'v' φ'
      _ = M.eval φ' v := hv' φ' (hΦ.box_mem_imp_mem hφ')
  | mvk4 =>
    exact ((hrel u v rfl rfl).1 φ' hφ').2
  | mvs4 =>
    have hpre : M.IsPreordered := (KripkeModel.inClass_mvs4_iff M).mp hL
    have hvv : (v, v) ∈ M.rel := KripkeModel.isReflexive_iff.mp hpre.1 v
    exact ((hrel u v rfl rfl).1 φ' hφ').trans (M.eval_box_le_of_mem_succ hvv φ')
  | mvb =>
    exact ((hrel u v rfl rfl).1 φ' hφ').1
  | mvs5 =>
    have heq : M.IsEquivalence := (KripkeModel.inClass_mvs5_iff M).mp hL
    have hvv : (v, v) ∈ M.rel := KripkeModel.isReflexive_iff.mp heq.1 v
    exact ((hrel u v rfl rfl).1 φ' hφ').symm ▸ M.eval_box_le_of_mem_succ hvv φ'

private theorem eval_le_dia_of_filtrationRel {L : LogicKind} {M : KripkeModel.{uW} S P}
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {φ' : Formula S P} (hφ' : .dia φ' ∈ Φ) {u v : M.World}
    (hrel : (filtrationProj M Φ u, filtrationProj M Φ v) ∈ (filtrationModel L M Φ).rel) :
    M.eval φ' v ≤ M.eval (.dia φ') u := by
  rw [filtrationModel_rel] at hrel
  cases L with
  | mvk | mvd | mvt =>
    obtain ⟨u', v', hu', hv', hu'v'⟩ := hrel
    rw [filtrationProj_eq_iff] at hu' hv'
    calc
      M.eval φ' v = M.eval φ' v' := (hv' φ' (hΦ.dia_mem_imp_mem hφ')).symm
      _ ≤ M.eval (.dia φ') u' := M.le_eval_dia_of_mem_succ hu'v' φ'
      _ = M.eval (.dia φ') u := hu' (.dia φ') hφ'
  | mvk4 =>
    exact ((hrel u v rfl rfl).2 φ' hφ').2
  | mvs4 =>
    have hpre : M.IsPreordered := (KripkeModel.inClass_mvs4_iff M).mp hL
    have hvv : (v, v) ∈ M.rel := KripkeModel.isReflexive_iff.mp hpre.1 v
    exact (M.le_eval_dia_of_mem_succ hvv φ').trans ((hrel u v rfl rfl).2 φ' hφ')
  | mvb =>
    exact ((hrel u v rfl rfl).2 φ' hφ').1
  | mvs5 =>
    have heq : M.IsEquivalence := (KripkeModel.inClass_mvs5_iff M).mp hL
    have hvv : (v, v) ∈ M.rel := KripkeModel.isReflexive_iff.mp heq.1 v
    exact ((hrel u v rfl rfl).2 φ' hφ') ▸ M.le_eval_dia_of_mem_succ hvv φ'

/-- Fundamental theorem of filtrations: for any subformula-closed set `Φ`, model `M` in
`InClass L`, formula `φ ∈ Φ`, and world `u`, `(filtrationModel L M Φ).eval φ [u] = M.eval φ u`.
-/
theorem filtration_eval_eq (L : LogicKind) (M : KripkeModel.{uW} S P)
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {φ : Formula S P} (hφ : φ ∈ Φ) (u : M.World) :
    (filtrationModel L M Φ).eval φ (filtrationProj M Φ u) = M.eval φ u := by
  induction φ generalizing u with
  | var p =>
    refine (KripkeModel.eval_var (filtrationModel L M Φ) p (filtrationProj M Φ u)).trans ?_
    refine Eq.trans ?_ (M.eval_var p u).symm
    exact filtrationVal_proj_of_mem hφ u
  | conn c args ih =>
    refine (KripkeModel.eval_conn (filtrationModel L M Φ) c args
      (filtrationProj M Φ u)).trans ?_
    refine Eq.trans ?_ (M.eval_conn c args u).symm
    exact congrArg (S.table c) (funext fun i ↦ ih i (hΦ.conn_mem_imp_arg_mem hφ i) u)
  | box φ' ih =>
    have hsub_φ' : φ' ∈ Φ := hΦ.box_mem_imp_mem hφ
    refine (KripkeModel.eval_box (filtrationModel L M Φ) φ' (filtrationProj M Φ u)).trans ?_
    refine Eq.trans ?_ (M.eval_box φ' u).symm
    refine le_antisymm ?_ ?_
    · refine finInf_anti ?_
      rintro x ⟨v, hv, rfl⟩
      refine ⟨filtrationProj M Φ v, filtration_rel_of_rel L M hΦ hL hv, ?_⟩
      exact ih hsub_φ' v
    · rw [le_finInf_iff]
      rintro x ⟨q', hq', rfl⟩
      obtain ⟨v, rfl⟩ := filtrationProj_surjective M Φ q'
      have h1 : M.eval (.box φ') u ≤ M.eval φ' v := eval_box_le_of_filtrationRel hΦ hL hφ hq'
      have h2 : M.eval (.box φ') u ≤ (filtrationModel L M Φ).eval φ' (filtrationProj M Φ v) :=
        h1.trans_eq (ih hsub_φ' v).symm
      exact (M.eval_box φ' u).symm.le.trans h2
  | dia φ' ih =>
    have hsub_φ' : φ' ∈ Φ := hΦ.dia_mem_imp_mem hφ
    refine (KripkeModel.eval_dia (filtrationModel L M Φ) φ' (filtrationProj M Φ u)).trans ?_
    refine Eq.trans ?_ (M.eval_dia φ' u).symm
    refine le_antisymm ?_ ?_
    · rw [finSup_le_iff]
      rintro x ⟨q', hq', rfl⟩
      obtain ⟨v, rfl⟩ := filtrationProj_surjective M Φ q'
      have h1 : M.eval φ' v ≤ M.eval (.dia φ') u := eval_le_dia_of_filtrationRel hΦ hL hφ hq'
      have h2 : (filtrationModel L M Φ).eval φ' (filtrationProj M Φ v) ≤ M.eval (.dia φ') u :=
        (ih hsub_φ' v).le.trans h1
      exact h2.trans (M.eval_dia φ' u).le
    · refine finSup_mono ?_
      rintro x ⟨v, hv, rfl⟩
      refine ⟨filtrationProj M Φ v, filtration_rel_of_rel L M hΦ hL hv, ?_⟩
      exact ih hsub_φ' v

/-- Preservation of labelled-formula satisfaction under filtration. -/
theorem filtration_satisfiesLabelled_iff (L : LogicKind) (M : KripkeModel.{uW} S P)
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {lf : LabelledFormula S P} (hlf : lf.1 ∈ Φ) (u : M.World) :
    (filtrationModel L M Φ).SatisfiesLabelled (filtrationProj M Φ u) lf ↔
      M.SatisfiesLabelled u lf := by
  refine (KripkeModel.satisfiesLabelled_iff (M := filtrationModel L M Φ)
    (u := filtrationProj M Φ u) (lf := lf)).trans ?_
  refine Iff.trans ?_ (KripkeModel.satisfiesLabelled_iff (M := M) (u := u) (lf := lf)).symm
  rw [filtration_eval_eq L M hΦ hL hlf u]

/-- Preservation of world sequent satisfaction under filtration when all formulas of `s` lie in
`Φ`. -/
theorem filtration_satisfiesSequent_iff (L : LogicKind) (M : KripkeModel.{uW} S P)
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {s : Sequent S P} (hs : sequentFormulas s ⊆ Φ) (u : M.World) :
    (filtrationModel L M Φ).SatisfiesSequent (filtrationProj M Φ u) s ↔
      M.SatisfiesSequent u s := by
  have ⟨hA, hS⟩ := sequentFormulas_subset_iff.mp hs
  simp only [KripkeModel.satisfiesSequent_iff]
  constructor
  · intro h hante
    have hante' : ∀ lf ∈ s.antecedent,
        (filtrationModel L M Φ).SatisfiesLabelled (filtrationProj M Φ u) lf :=
      fun lf hlf ↦ (filtration_satisfiesLabelled_iff L M hΦ hL (hA lf hlf) u).mpr (hante lf hlf)
    obtain ⟨lf, hlf, hsat⟩ := h hante'
    exact ⟨lf, hlf, (filtration_satisfiesLabelled_iff L M hΦ hL (hS lf hlf) u).mp hsat⟩
  · intro h hante
    have hante' : ∀ lf ∈ s.antecedent, M.SatisfiesLabelled u lf :=
      fun lf hlf ↦ (filtration_satisfiesLabelled_iff L M hΦ hL (hA lf hlf) u).mp (hante lf hlf)
    obtain ⟨lf, hlf, hsat⟩ := h hante'
    exact ⟨lf, hlf, (filtration_satisfiesLabelled_iff L M hΦ hL (hS lf hlf) u).mpr hsat⟩

/-- Preservation of model sequent satisfaction under filtration when all formulas of `s` lie in
`Φ`. -/
theorem filtration_modelsSequent_iff (L : LogicKind) (M : KripkeModel.{uW} S P)
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {s : Sequent S P} (hs : sequentFormulas s ⊆ Φ) :
    (filtrationModel L M Φ).ModelsSequent s ↔ M.ModelsSequent s := by
  simp only [KripkeModel.modelsSequent_iff]
  constructor
  · intro h u
    exact (filtration_satisfiesSequent_iff L M hΦ hL hs u).mp (h (filtrationProj M Φ u))
  · intro h q
    obtain ⟨u, rfl⟩ := filtrationProj_surjective M Φ q
    exact (filtration_satisfiesSequent_iff L M hΦ hL hs u).mpr (h u)

/-- Preservation of model theory satisfaction under filtration when all formulas occurring in `Th`
lie in `Φ`. -/
theorem filtration_modelsTheory_iff (L : LogicKind) (M : KripkeModel.{uW} S P)
    {Φ : Set (Formula S P)} (hΦ : IsSubformulaClosed Φ) (hL : M.InClass L)
    {Th : Set (Sequent S P)} (hTh : theoryFormulas Th ⊆ Φ) :
    (filtrationModel L M Φ).ModelsTheory Th ↔ M.ModelsTheory Th := by
  simp only [KripkeModel.modelsTheory_iff]
  exact forall₂_congr fun s hs ↦
    filtration_modelsSequent_iff L M hΦ hL ((sequentFormulas_subset_theoryFormulas hs).trans hTh)

end FiltrationTheorem

section FinitenessAndFiniteModelProperty

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Truth-value assignment map sending a filtration world `[u]` to its restriction `Φ → V`. -/
noncomputable def filtrationTruthMap (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    FiltrationWorld M Φ → (Φ → V) :=
  Quotient.lift (fun u φ ↦ M.eval φ.1 u) fun _ _ h ↦ funext fun φ ↦ h φ.1 φ.2

/-- Evaluating `filtrationTruthMap` on a projected world `filtrationProj M Φ u`. -/
@[simp, grind =]
theorem filtrationTruthMap_proj (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P))
    (u : M.World) (φ : Φ) :
    filtrationTruthMap M Φ (filtrationProj M Φ u) φ = M.eval φ.1 u :=
  rfl

/-- `filtrationTruthMap M Φ` is injective. -/
theorem filtrationTruthMap_injective (M : KripkeModel.{uW} S P) (Φ : Set (Formula S P)) :
    Function.Injective (filtrationTruthMap M Φ) := by
  intro q₁ q₂ heq
  obtain ⟨u₁, rfl⟩ := filtrationProj_surjective M Φ q₁
  obtain ⟨u₂, rfl⟩ := filtrationProj_surjective M Φ q₂
  refine filtrationProj_eq_iff.mpr fun φ hφ ↦ ?_
  exact congrFun heq ⟨φ, hφ⟩

/-- Whenever `Φ` is finite, `FiltrationWorld M Φ` is finite. -/
theorem finite_filtrationWorld (M : KripkeModel.{uW} S P) {Φ : Set (Formula S P)}
    (hΦ : Φ.Finite) : Finite (FiltrationWorld M Φ) := by
  have _ : Finite Φ := hΦ.to_subtype
  exact Finite.of_injective (filtrationTruthMap M Φ) (filtrationTruthMap_injective M Φ)

/-- Whenever `Φ` is finite, `filtrationModel L M Φ` is a finite Kripke model. -/
theorem filtrationModel_isFinite (L : LogicKind) (M : KripkeModel.{uW} S P)
    {Φ : Set (Formula S P)} (hΦ : Φ.Finite) : (filtrationModel L M Φ).IsFinite :=
  finite_filtrationWorld M hΦ

/-- Cardinality bound on the filtration quotient: `Nat.card (FiltrationWorld M Φ) ≤ |V|^|Φ|`. -/
theorem card_filtrationWorld_le (M : KripkeModel.{uW} S P) {Φ : Set (Formula S P)}
    (hΦ : Φ.Finite) :
    Nat.card (FiltrationWorld M Φ) ≤ Fintype.card V ^ Φ.ncard := by
  classical
  let _ : Fintype Φ := hΦ.fintype
  have hle : Nat.card (FiltrationWorld M Φ) ≤ Nat.card (Φ → V) :=
    Nat.card_le_card_of_injective (filtrationTruthMap M Φ) (filtrationTruthMap_injective M Φ)
  have hpow : Nat.card (Φ → V) = Fintype.card V ^ Φ.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Set.fintypeCard_eq_ncard]
  exact hle.trans_eq hpow

/-- Finite model property for logic `L` over `(S, P)` and world universe `Type uW`: every
sequent underivable from a finite theory `Th` is falsified by a finite Kripke model in
`InClass L` satisfying `Th`. -/
def HasFiniteModelProperty (L : LogicKind) (S : PropSignature.{uC, uV} V)
    (P : Type uP) : Prop :=
  ∀ Th : Set (Sequent S P), Th.Finite → ∀ s : Sequent S P,
    ¬ LogicDerivable L Th s →
    ∃ M : KripkeModel.{uW} S P,
      M.IsFinite ∧ M.InClass L ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s

/-- Definitional expansion of `HasFiniteModelProperty`. -/
lemma hasFiniteModelProperty_def (L : LogicKind) (S : PropSignature.{uC, uV} V)
    (P : Type uP) :
    HasFiniteModelProperty.{uW} L S P =
      (∀ Th : Set (Sequent S P), Th.Finite → ∀ s : Sequent S P,
        ¬ LogicDerivable L Th s →
        ∃ M : KripkeModel.{uW} S P,
          M.IsFinite ∧ M.InClass L ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s) :=
  rfl

/-- Unfolding characterization of `HasFiniteModelProperty`. -/
@[simp, grind =]
theorem hasFiniteModelProperty_iff {L : LogicKind} {S : PropSignature.{uC, uV} V}
    {P : Type uP} :
    HasFiniteModelProperty.{uW} L S P ↔
      (∀ Th : Set (Sequent S P), Th.Finite → ∀ s : Sequent S P,
        ¬ LogicDerivable L Th s →
        ∃ M : KripkeModel.{uW} S P,
          M.IsFinite ∧ M.InClass L ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s) :=
  Iff.rfl

/-- Finite filtration countermodel in `KripkeModel.{max uV uC uP} S P` with explicit
cardinality bound for any sequent underivable from a finite theory `Th`. -/
theorem exists_filtration_countermodel_of_not_logicDerivable {L : LogicKind}
    {Th : Set (Sequent S P)} (hTh : Th.Finite) {s : Sequent S P}
    (hnd : ¬ LogicDerivable L Th s) :
    ∃ M : KripkeModel.{max uV uC uP} S P,
      M.IsFinite ∧
        Nat.card M.World ≤ Fintype.card V ^
          (subformulaClosure (theoryFormulas Th ∪ sequentFormulas s)).ncard ∧
        M.InClass L ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s := by
  obtain ⟨hcons, hnot⟩ := canonicalModel_not_modelsSequent_of_not_derivable hnd
  let M : KripkeModel.{max uV uC uP} S P := canonicalModel (extAxioms L) Th hcons
  have hL : M.InClass L := canonicalModel_inClass L hcons
  have hmodTh : M.ModelsTheory Th := canonicalModel_modelsTheory hcons
  let Φ : Set (Formula S P) := subformulaClosure (theoryFormulas Th ∪ sequentFormulas s)
  have hΦ_closed : IsSubformulaClosed Φ := isSubformulaClosed_subformulaClosure _
  have hΦ_fin : Φ.Finite :=
    subformulaClosure_finite ((theoryFormulas_finite hTh).union (sequentFormulas_finite s))
  have hTh_sub : theoryFormulas Th ⊆ Φ :=
    Set.subset_union_left.trans (subset_subformulaClosure _)
  have hs_sub : sequentFormulas s ⊆ Φ :=
    Set.subset_union_right.trans (subset_subformulaClosure _)
  refine ⟨filtrationModel L M Φ, filtrationModel_isFinite L M hΦ_fin,
    card_filtrationWorld_le M hΦ_fin, filtration_inClass L M Φ hL, ?_, ?_⟩
  · exact (filtration_modelsTheory_iff L M hΦ_closed hL hTh_sub).mpr hmodTh
  · exact mt (filtration_modelsSequent_iff L M hΦ_closed hL hs_sub).mp hnot

/-- Finite `Fin (m + 1)` countermodel with explicit world-count bound for any sequent underivable
from a finite theory `Th`. -/
theorem exists_fin_countermodel_le_of_not_logicDerivable {L : LogicKind}
    {Th : Set (Sequent S P)} (hTh : Th.Finite) {s : Sequent S P}
    (hnd : ¬ LogicDerivable L Th s) :
    ∃ (m : ℕ) (rel : SetRel (Fin (m + 1)) (Fin (m + 1))) (val : Fin (m + 1) → P → V),
      m + 1 ≤ Fintype.card V ^
          (subformulaClosure (theoryFormulas Th ∪ sequentFormulas s)).ncard ∧
        let M : KripkeModel.{0} S P := ⟨Fin (m + 1), ⟨0⟩, rel, val⟩
        M.InClass L ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s := by
  classical
  obtain ⟨M₀, hfin₀, hcard₀, hL₀, hTh₀, hnot₀⟩ :=
    exists_filtration_countermodel_of_not_logicDerivable hTh hnd
  have _ : Finite M₀.World := hfin₀
  let _ : Fintype M₀.World := Fintype.ofFinite M₀.World
  have hpos : 0 < Nat.card M₀.World := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr M₀.world_nonempty
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let e : M₀.World ≃ Fin (m + 1) := Fintype.equivFinOfCardEq (Fintype.card_eq_nat_card.trans hm)
  let M₁ : KripkeModel.{0} S P := M₀.ofEquiv e
  refine ⟨m, M₁.rel, M₁.val, (le_of_eq hm.symm).trans hcard₀, ?_, ?_, ?_⟩
  · exact (M₀.inClass_ofEquiv_iff L e).mpr hL₀
  · exact (M₀.modelsTheory_ofEquiv_iff e Th).mpr hTh₀
  · exact mt (M₀.modelsSequent_ofEquiv_iff e s).mp hnot₀

/-- Finite `Fin (m + 1)` countermodel in `InClass L` for any sequent underivable from a finite
theory `Th`. -/
theorem exists_fin_countermodel_of_not_logicDerivable {L : LogicKind}
    {Th : Set (Sequent S P)} (hTh : Th.Finite) {s : Sequent S P}
    (hnd : ¬ LogicDerivable L Th s) :
    ∃ (m : ℕ) (rel : SetRel (Fin (m + 1)) (Fin (m + 1))) (val : Fin (m + 1) → P → V),
      let M : KripkeModel.{0} S P := ⟨Fin (m + 1), ⟨0⟩, rel, val⟩
      M.InClass L ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s := by
  obtain ⟨m, rel, val, _, hL, hTh', hnot⟩ :=
    exists_fin_countermodel_le_of_not_logicDerivable hTh hnd
  exact ⟨m, rel, val, hL, hTh', hnot⟩

/-- Finite `KripkeModel.{0}` countermodel in `InClass L` for any sequent underivable from a finite
theory `Th`. -/
theorem exists_finite_countermodel_type0 {L : LogicKind}
    {Th : Set (Sequent S P)} (hTh : Th.Finite) {s : Sequent S P}
    (hnd : ¬ LogicDerivable L Th s) :
    ∃ M : KripkeModel.{0} S P,
      M.IsFinite ∧ M.InClass L ∧ M.ModelsTheory Th ∧ ¬ M.ModelsSequent s := by
  obtain ⟨m, rel, val, hL, hTh', hnot⟩ :=
    exists_fin_countermodel_of_not_logicDerivable hTh hnd
  exact ⟨⟨Fin (m + 1), ⟨0⟩, rel, val⟩, KripkeModel.isFinite_iff.mpr inferInstance, hL, hTh', hnot⟩

/-- Finite model property for every logic `L : LogicKind` across arbitrary world universes
`Type uW`. -/
theorem hasFiniteModelProperty (L : LogicKind) (S : PropSignature.{uC, uV} V) (P : Type uP) :
    HasFiniteModelProperty.{uW} L S P := by
  intro Th hTh s hnd
  obtain ⟨M₀, hfin₀, hL₀, hTh₀, hnot₀⟩ := exists_finite_countermodel_type0 hTh hnd
  refine ⟨KripkeModel.ulift.{0, uW} M₀, ?_, ?_, ?_, ?_⟩
  · exact (M₀.isFinite_ulift_iff).mpr hfin₀
  · exact (M₀.inClass_ulift_iff L).mpr hL₀
  · exact (M₀.modelsTheory_ulift_iff Th).mpr hTh₀
  · exact mt (M₀.modelsSequent_ulift_iff s).mp hnot₀

/-- Finite completeness for finite theories: for finite `Th`, `LogicDerivable L Th s` holds iff
every finite model in `InClass L` satisfying `Th` also models `s`. -/
theorem logicDerivable_iff_semanticallyEntailsIn_finite {L : LogicKind}
    {Th : Set (Sequent S P)} (hTh : Th.Finite) {s : Sequent S P} :
    LogicDerivable L Th s ↔
      ∀ M : KripkeModel.{uW} S P, M.IsFinite → M.InClass L → M.ModelsTheory Th →
        M.ModelsSequent s := by
  constructor
  · intro hd M _ hL hmod
    exact LogicDerivable.sound M hL hmod hd
  · intro hsem
    by_contra hnd
    obtain ⟨M, hfin, hL, hmod, hnot⟩ := hasFiniteModelProperty.{uW} L S P Th hTh s hnd
    exact hnot (hsem M hfin hL hmod)

end FinitenessAndFiniteModelProperty

section FiltrationBenchmarks

/-- Non-vacuity benchmark: for every `L : LogicKind`, an infinite `ℤ`-world Kripke model over
`lukasiewicz3Signature` collapses via `filtrationModel` to a nontrivial finite model in `InClass L`
preserving the valuation of $\Diamond(\mathrm{false} \supset \mathrm{true})$ across all worlds. -/
theorem filtration_lukasiewicz3_benchmark (L : LogicKind) :
    ∃ (M : KripkeModel.{0} lukasiewicz3Signature Bool)
      (Φ : Set (Formula lukasiewicz3Signature Bool))
      (φ : Formula lukasiewicz3Signature Bool),
      ¬ M.IsFinite ∧ M.InClass L ∧ IsSubformulaClosed Φ ∧ Φ.Finite ∧ φ ∈ Φ ∧
        (filtrationModel L M Φ).IsFinite ∧
        Nontrivial (filtrationModel L M Φ).World ∧
        (filtrationModel L M Φ).InClass L ∧
        ∀ z : M.World, (filtrationModel L M Φ).eval φ (filtrationProj M Φ z) = M.eval φ z := by
  let M : KripkeModel.{0} lukasiewicz3Signature Bool :=
    { World := ℤ
      world_nonempty := ⟨0⟩
      rel := Set.univ
      val := fun z b ↦ if b then (if z % 2 = 0 then 2 else 1) else 2 }
  let imp : Formula lukasiewicz3Signature Bool :=
    .conn () (fun i : Fin 2 ↦ if i = 0 then .var false else .var true)
  let φ : Formula lukasiewicz3Signature Bool := .dia imp
  let Φ : Set (Formula lukasiewicz3Signature Bool) := subformulaClosure {φ}
  have hΦ_closed : IsSubformulaClosed Φ := isSubformulaClosed_subformulaClosure _
  have hΦ_fin : Φ.Finite := subformulaClosure_finite (Set.finite_singleton _)
  have hφ_mem : φ ∈ Φ := subset_subformulaClosure {φ} rfl
  have himp_mem : imp ∈ Φ := hΦ_closed.dia_mem_imp_mem hφ_mem
  have hM_inf : ¬ M.IsFinite := not_finite_iff_infinite.mpr Int.infinite
  have hM_inClass : M.InClass L := by
    cases L
    · exact KripkeModel.inClass_mvk _
    · exact fun _ ↦ ⟨0, trivial⟩
    · exact ⟨fun _ ↦ trivial⟩
    · exact ⟨fun _ _ _ _ _ ↦ trivial⟩
    · exact ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩⟩
    · exact ⟨fun _ _ _ ↦ trivial⟩
    · exact ⟨⟨fun _ ↦ trivial⟩, fun _ _ _ _ _ ↦ trivial⟩
  have hne : filtrationProj M Φ (0 : ℤ) ≠ filtrationProj M Φ (1 : ℤ) := by
    intro heq
    rw [filtrationProj_eq_iff] at heq
    have hval := heq imp himp_mem
    have h0 : M.eval imp (0 : ℤ) = 2 := by
      refine (KripkeModel.eval_conn M () _ (0 : ℤ)).trans ?_
      have harg : (fun i : Fin 2 ↦ M.eval (if i = 0 then .var false else .var true) (0 : ℤ)) =
          fun _ ↦ 2 := by
        funext i
        rcases i with ⟨_ | _ | n, hi⟩
        · simp [M]
        · simp [M]
        · exact absurd hi (by omega)
      exact (congrArg (lukasiewicz3Signature.table ()) harg).trans rfl
    have h1 : M.eval imp (1 : ℤ) = 1 := by
      refine (KripkeModel.eval_conn M () _ (1 : ℤ)).trans ?_
      have harg : (fun i : Fin 2 ↦ M.eval (if i = 0 then .var false else .var true) (1 : ℤ)) =
          fun i : Fin 2 ↦ if i = 0 then 2 else 1 := by
        funext i
        rcases i with ⟨_ | _ | n, hi⟩
        · simp [M]
        · simp [M]
        · exact absurd hi (by omega)
      exact (congrArg (lukasiewicz3Signature.table ()) harg).trans rfl
    rw [h0, h1] at hval
    exact absurd hval (by decide)
  refine ⟨M, Φ, φ, hM_inf, hM_inClass, hΦ_closed, hΦ_fin, hφ_mem,
    filtrationModel_isFinite L M hΦ_fin, ?_, filtration_inClass L M Φ hM_inClass,
    fun z ↦ filtration_eval_eq L M hΦ_closed hM_inClass hφ_mem z⟩
  exact ⟨⟨filtrationProj M Φ (0 : ℤ), filtrationProj M Φ (1 : ℤ), hne⟩⟩

/-- Finite countermodel benchmark: for every `L : LogicKind`, the non-valid sequent
`→ (true, 2)` is underivable in `LogicDerivable L ∅`, yielding a concrete finite countermodel over
`Fin (m + 1)` in `InClass L`. -/
theorem hasFiniteModelProperty_lukasiewicz3_benchmark (L : LogicKind) :
    let s : Sequent lukasiewicz3Signature Bool :=
      Sequent.ofFinset ∅ {(.var true, (2 : Fin 3))}
    ¬ LogicDerivable L ∅ s ∧
      ∃ (m : ℕ) (rel : SetRel (Fin (m + 1)) (Fin (m + 1))) (val : Fin (m + 1) → Bool → Fin 3),
        let M : KripkeModel.{0} lukasiewicz3Signature Bool := ⟨Fin (m + 1), ⟨0⟩, rel, val⟩
        M.InClass L ∧ ¬ M.ModelsSequent s := by
  let s : Sequent lukasiewicz3Signature Bool := Sequent.ofFinset ∅ {(.var true, (2 : Fin 3))}
  have hnd : ¬ LogicDerivable L ∅ s := by
    intro hd
    let M₀ : KripkeModel.{0} lukasiewicz3Signature Bool :=
      { World := Fin 1
        world_nonempty := ⟨0⟩
        rel := Set.univ
        val := fun _ _ ↦ 0 }
    have hL₀ : M₀.InClass L := by
      cases L
      · exact KripkeModel.inClass_mvk _
      · exact fun _ ↦ ⟨0, trivial⟩
      · exact ⟨fun _ ↦ trivial⟩
      · exact ⟨fun _ _ _ _ _ ↦ trivial⟩
      · exact ⟨⟨fun _ ↦ trivial⟩, ⟨fun _ _ _ _ _ ↦ trivial⟩⟩
      · exact ⟨fun _ _ _ ↦ trivial⟩
      · exact ⟨⟨fun _ ↦ trivial⟩, fun _ _ _ _ _ ↦ trivial⟩
    have hmod := LogicDerivable.sound M₀ hL₀ (fun _ h ↦ False.elim (Set.notMem_empty _ h)) hd
    obtain ⟨lf, hlf, hsat⟩ := hmod 0 (fun _ h ↦ by simp [s] at h)
    simp only [s, Sequent.succedent_ofFinset, Finset.coe_singleton, Set.mem_singleton_iff] at hlf
    subst hlf
    simp only [KripkeModel.satisfiesLabelled_iff, KripkeModel.eval_var, M₀] at hsat
    exact absurd hsat (by decide)
  obtain ⟨m, rel, val, hL, _, hnot⟩ :=
    exists_fin_countermodel_of_not_logicDerivable (L := L) Set.finite_empty hnd
  exact ⟨hnd, m, rel, val, hL, hnot⟩

end FiltrationBenchmarks

end Papers.arxiv_2501_00489
