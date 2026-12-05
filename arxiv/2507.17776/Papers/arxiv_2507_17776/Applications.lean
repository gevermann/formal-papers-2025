module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Fan, "Axiomatizing Rumsfeld Ignorance",
   arXiv:2507.17776 (v1), https://arxiv.org/abs/2507.17776v1, DOI:
   https://doi.org/10.1007/s10992-023-09725-4. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_17776/README.md.
-/

public import Papers.arxiv_2507_17776.Definability
public import Papers.arxiv_2507_17776.MinimalLogic

/-!
# Applications to Higher-Order Ignorance and Unboxability over S4 Bi-Frames

Section 5 of Jie Fan, *Axiomatizing Rumsfeld Ignorance* (`arXiv:2507.17776v1`), in
`namespace Papers.arxiv_2507_17776`, analyzing Kit Fine's modal principles for first-order
ignorance $\mathit{I}$, higher-order ignorance $\mathit{I}^n$, Rumsfeld ignorance $\mathit{I}^R$,
and knowledge ("knowing that", $\Box$) over proper bi-frames $(W, R, R^\bullet)$
($R \subseteq R^\bullet$). All results are proved under standard Lean axioms:
- Derivability of $(\mathit{I}\varphi \land \mathit{I}\mathit{I}\varphi) \to \mathit{I}^R\varphi$ in
  $\mathbb{IRIK}$ and $\mathit{I}\mathit{I}\varphi \to \mathit{I}^R\varphi$ in $\mathbb{IRIK} +
  \text{wI-4}$ ($\text{wI-4} : \mathit{I}\mathit{I}\varphi \to \mathit{I}\varphi$), soundness and
  non-triviality over $\mathbf{S4}$ proper bi-frames, and invalidity of $\mathit{I}^R\varphi \to
  \mathit{I}\mathit{I}\varphi$ and $\mathit{I}^R\varphi \leftrightarrow \mathit{I}\mathit{I}\varphi$
  over $\mathbf{S4}$ proper bi-frames.
- Extended language $\mathbf{IRI}^\Box$ (`IRIBoxFormula`, `IRIFormula.toIRIBoxFormula`) with $\Box$
  along $R^\bullet$, validity of $\neg\Box\mathit{I}^R\varphi$ over reflexive proper and
  $\mathbf{S4}$ proper bi-frames, and undefinability of $\Box$ in $\mathbf{IRI}$ over $\mathbf{S4}$
  proper bi-frames.
- Validity of $\neg\Box\mathit{I}\mathit{I}\varphi$, the upward and downward $\mathbf{S4}$
  higher-order laws $\mathit{I}\mathit{I}\varphi \to \mathit{I}\mathit{I}\mathit{I}\varphi$ and
  $\mathit{I}\mathit{I}\varphi \to \mathit{I}\varphi$, higher-order collapse $\mathit{I}^m\varphi
  \leftrightarrow \mathit{I}^n\varphi$ ($m, n > 1$), and all four finite conjunctive/disjunctive
  unboxability schemas ($n > 0$) over $\mathbf{S4}$ proper bi-frames, plus a finite nontrivial
  $\mathbf{S4}$ proper bi-model ($R \subsetneq R^\bullet$) jointly satisfying $\mathit{I} p$,
  $\mathit{I}\mathit{I} p$, and $\mathit{I}^R p$.

## Main declarations

- `IRIFormula.irikDerivable_ign_and_ign_ign_imp_rumsIgn`, `IRIFormula.axiomWI4Set`,
  `IRIFormula.IRIKwI4Derivable`, `IRIFormula.IRIKwI4Proves`,
  `IRIFormula.IRIKwI4Derivable.validOverS4ProperBiFrames`, `IRIFormula.not_irikwI4Derivable_var`,
  `IRIFormula.irikwI4Derivable_ign_ign_imp_rumsIgn`,
  `IRIFormula.not_forall_validOverS4ProperBiFrames_rumsIgn_imp_ign_ign`,
  `IRIFormula.not_forall_validOverS4ProperBiFrames_rumsIgn_iff_ign_ign`.
- `IRIBoxFormula`, `IRIFormula.toIRIBoxFormula`, `IRIFormula.toIRIBoxFormula_injective`,
  `IRIBoxFormula.Satisfies`, `IRIBoxFormula.ValidOnBiFrame`,
  `IRIBoxFormula.ValidOverReflProperBiFrames`, `IRIBoxFormula.ValidOverS4ProperBiFrames`.
- `IRIBoxFormula.validOverReflProperBiFrames_neg_box_rumsIgn`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_rumsIgn`,
  `IRIFormula.IsBoxDefinableOverS4Proper`, `IRIFormula.not_isBoxDefinableOverS4Proper`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_ign`,
  `IRIFormula.validOverS4ProperBiFrames_ign_ign_imp_ign_ign_ign`,
  `IRIFormula.validOverS4ProperBiFrames_ign_ign_imp_ign`,
  `IRIFormula.validOverS4ProperBiFrames_ignIter_iff`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_conjFin_ign`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_disjFin_ign`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_conjFin_ign_ign`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_disjFin_ign_ign`,
  `IRIFormula.exists_s4Proper_strictSubset_satisfies_ign_ign_and_rumsIgn`.

## Source correspondence

- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{sec.applications}`, lines 931–977):
  `IRIFormula.TheoremOf.ign_and_ign_ign_imp_rumsIgn`,
  `IRIFormula.irikDerivable_ign_and_ign_ign_imp_rumsIgn`, `IRIFormula.axiomWI4Set`,
  `IRIFormula.IRIKwI4Derivable`, `IRIFormula.IRIKwI4Proves`, `IRIFormula.IRIKwI4Derivable.wI4`,
  `IRIFormula.IRIKDerivable.irikwI4Derivable`,
  `IRIFormula.validOnBiFrame_ign_ign_imp_ign_of_isTrans`,
  `IRIFormula.IRIKwI4Derivable.validOverS4ProperBiFrames`,
  `IRIFormula.not_irikwI4Derivable_var`,
  `IRIFormula.irikwI4Derivable_ign_ign_imp_rumsIgn`,
  `IRIFormula.not_validOnBiFrame_reflClosure_propSixCounter_rumsIgn_imp_ign_ign`,
  `IRIFormula.not_validOverS4ProperBiFrames_rumsIgn_imp_ign_ign_var`,
  `IRIFormula.not_validOverS4ProperBiFrames_rumsIgn_iff_ign_ign_var`,
  `IRIFormula.not_forall_validOverS4ProperBiFrames_rumsIgn_imp_ign_ign`,
  `IRIFormula.not_forall_validOverS4ProperBiFrames_rumsIgn_iff_ign_ign`,
  `IRIFormula.exists_s4Proper_strictSubset_satisfies_ign_ign_and_rumsIgn`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (Section 5, Footnote 13,
  $\neg\Box\mathit{I}^R\varphi$, reflexive remark, Footnote 14, lines 1003–1013): `IRIBoxFormula`,
  `IRIFormula.toIRIBoxFormula`, `IRIFormula.toIRIBoxFormula_injective`, `IRIBoxFormula.truthSet`,
  `IRIBoxFormula.Satisfies`, `IRIBoxFormula.ValidInBiModel`, `IRIBoxFormula.ValidOnBiFrame`,
  `IRIBoxFormula.ValidOverReflProperBiFrames`, `IRIBoxFormula.ValidOverS4ProperBiFrames`,
  `IRIBoxFormula.validOnBiFrame_neg_box_rumsIgn_of_isRefl`,
  `IRIBoxFormula.validOverReflProperBiFrames_neg_box_rumsIgn`,
  `IRIFormula.validOverReflProperBiFrames_neg_box_rumsIgn`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_rumsIgn`,
  `IRIFormula.validOverS4ProperBiFrames_neg_box_rumsIgn`, `IRIFormula.IsBoxDefinableOverS4Proper`,
  `IRIFormula.exists_s4Proper_iri_equiv_box_var_sep`,
  `IRIFormula.not_exists_validOverS4ProperBiFrames_box_var_iff`,
  `IRIFormula.not_isBoxDefinableOverS4Proper`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (Section 5,
  $\neg\Box\mathit{I}\mathit{I}\varphi$, and finite
  conjunctive/disjunctive unboxability, lines 1069–1114):
  `IRIBoxFormula.validOnBiFrame_neg_box_ign_ign_of_s4Proper`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_ign`,
  `IRIFormula.validOverS4ProperBiFrames_neg_box_ign_ign`,
  `IRIFormula.validOnBiFrame_ign_ign_imp_ign_ign_ign_of_isRefl_of_isTrans`,
  `IRIFormula.validOverS4ProperBiFrames_ign_ign_imp_ign_ign_ign`,
  `IRIFormula.validOverS4ProperBiFrames_ign_ign_imp_ign`,
  `IRIFormula.validOnBiFrame_ignIter_iff_of_isRefl_of_isTrans`,
  `IRIFormula.validOverS4ProperBiFrames_ignIter_iff`,
  `IRIBoxFormula.validOnBiFrame_neg_box_ign_conjFin_ign_of_s4Proper`,
  `IRIBoxFormula.validOnBiFrame_neg_box_ign_disjFin_ign_of_s4Proper`,
  `IRIBoxFormula.validOnBiFrame_neg_box_conjFin_ign_ign_of_s4Proper`,
  `IRIBoxFormula.validOnBiFrame_neg_box_disjFin_ign_ign_of_s4Proper`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_conjFin_ign`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_disjFin_ign`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_conjFin_ign_ign`,
  `IRIBoxFormula.validOverS4ProperBiFrames_neg_box_disjFin_ign_ign`,
  `IRIFormula.validOnBiFrame_neg_box_ign_conjFin_ign_of_s4Proper`,
  `IRIFormula.validOnBiFrame_neg_box_ign_disjFin_ign_of_s4Proper`,
  `IRIFormula.validOnBiFrame_neg_box_conjFin_ign_ign_of_s4Proper`,
  `IRIFormula.validOnBiFrame_neg_box_disjFin_ign_ign_of_s4Proper`,
  `IRIFormula.validOverS4ProperBiFrames_neg_box_ign_conjFin_ign`,
  `IRIFormula.validOverS4ProperBiFrames_neg_box_ign_disjFin_ign`,
  `IRIFormula.validOverS4ProperBiFrames_neg_box_conjFin_ign_ign`,
  `IRIFormula.validOverS4ProperBiFrames_neg_box_disjFin_ign_ign`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_17776

section SyntacticDerivationsAndS4Countermodel
universe u w
namespace IRIFormula

section SyntacticPrinciples
variable {K : Type u}

/-- In any Hilbert extension `TheoremOf Λ` of $\mathbb{IRIK}$,
$\vdash_\Lambda (\mathit{I}\varphi \land \mathit{I}\mathit{I}\varphi) \to \mathit{I}^R\varphi$. -/
theorem TheoremOf.ign_and_ign_ign_imp_rumsIgn (Λ : Set (IRIFormula K)) (φ : IRIFormula K) :
    TheoremOf Λ ((φ.ign.and φ.ign.ign).imp φ.rumsIgn) := by
  have hor : ((φ.ign.or φ.ign).iff φ.ign).IsPropTautology := isPropTautology_iff.mpr fun v ↦ by
    rw [evalProp_iff, evalProp_or]; cases φ.ign.evalProp v <;> rfl
  have hre : TheoremOf Λ ((φ.ign.or φ.ign).ign.iff φ.ign.ign) := .reI (.taut hor)
  have hmix : TheoremOf Λ ((φ.ign.and (φ.ign.or φ.ign).ign).imp φ.rumsIgn) := .mix φ φ.ign
  have htaut : (((φ.ign.or φ.ign).ign.iff φ.ign.ign).imp
      (((φ.ign.and (φ.ign.or φ.ign).ign).imp φ.rumsIgn).imp
        ((φ.ign.and φ.ign.ign).imp φ.rumsIgn))).IsPropTautology :=
    isPropTautology_iff.mpr fun v ↦ by
      simp only [evalProp_imp, evalProp_iff, evalProp_and]
      cases (φ.ign.or φ.ign).ign.evalProp v <;> cases φ.ign.ign.evalProp v <;>
        cases φ.ign.evalProp v <;> cases φ.rumsIgn.evalProp v <;> rfl
  exact ((TheoremOf.taut htaut).mp hre).mp hmix

/-- First-order plus second-order ignorance entails Rumsfeld ignorance in $\mathbb{IRIK}$. -/
theorem irikDerivable_ign_and_ign_ign_imp_rumsIgn (φ : IRIFormula K) :
    IRIKDerivable ((φ.ign.and φ.ign.ign).imp φ.rumsIgn) :=
  irikDerivable_iff.mpr (TheoremOf.ign_and_ign_ign_imp_rumsIgn ∅ φ)

/-- Set of all instances of $\text{wI-4}$ ($\mathit{I}\mathit{I}\varphi \to \mathit{I}\varphi$). -/
@[expose] def axiomWI4Set (K : Type u) : Set (IRIFormula K) :=
  {θ | ∃ φ : IRIFormula K, θ = φ.ign.ign.imp φ.ign}
lemma axiomWI4Set_def (K : Type u) :
    axiomWI4Set K = {θ | ∃ φ : IRIFormula K, θ = φ.ign.ign.imp φ.ign} := rfl
@[simp, grind =] theorem mem_axiomWI4Set_iff {θ : IRIFormula K} :
    θ ∈ axiomWI4Set K ↔ ∃ φ : IRIFormula K, θ = φ.ign.ign.imp φ.ign := Iff.rfl

/-- Theoremhood in $\mathbb{IRIK} + \text{wI-4}$ (`TheoremOf (axiomWI4Set K)`). -/
@[expose] def IRIKwI4Derivable (φ : IRIFormula K) : Prop := TheoremOf (axiomWI4Set K) φ
lemma irikwI4Derivable_def (φ : IRIFormula K) :
    IRIKwI4Derivable φ = TheoremOf (axiomWI4Set K) φ := rfl
@[simp, grind =] theorem irikwI4Derivable_iff {φ : IRIFormula K} :
    IRIKwI4Derivable φ ↔ TheoremOf (axiomWI4Set K) φ := Iff.rfl

/-- Local Hilbert derivability $\Gamma \vdash_{\mathbb{IRIK}+\text{wI-4}} \varphi$. -/
@[expose] def IRIKwI4Proves (Γ : Set (IRIFormula K)) (φ : IRIFormula K) : Prop :=
  Proves (axiomWI4Set K) Γ φ
lemma irikwI4Proves_def (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    IRIKwI4Proves Γ φ = Proves (axiomWI4Set K) Γ φ := rfl
@[simp, grind =] theorem irikwI4Proves_iff {Γ : Set (IRIFormula K)} {φ : IRIFormula K} :
    IRIKwI4Proves Γ φ ↔ Proves (axiomWI4Set K) Γ φ := Iff.rfl

/-- Empty-context derivability in $\mathbb{IRIK} + \text{wI-4}$ coincides with
`IRIKwI4Derivable`. -/
theorem irikwI4Proves_empty_iff_irikwI4Derivable {φ : IRIFormula K} :
    IRIKwI4Proves ∅ φ ↔ IRIKwI4Derivable φ := proves_empty_iff_theoremOf

/-- Every instance $\mathit{I}\mathit{I}\varphi \to \mathit{I}\varphi$ holds in
$\mathbb{IRIK} + \text{wI-4}$. -/
theorem IRIKwI4Derivable.wI4 (φ : IRIFormula K) : IRIKwI4Derivable (φ.ign.ign.imp φ.ign) :=
  irikwI4Derivable_iff.mpr (.extra (mem_axiomWI4Set_iff.mpr ⟨φ, rfl⟩))

/-- Every derivable formula of $\mathbb{IRIK}$ is a theorem of $\mathbb{IRIK} + \text{wI-4}$. -/
theorem IRIKDerivable.irikwI4Derivable {φ : IRIFormula K} (h : IRIKDerivable φ)
    : IRIKwI4Derivable φ :=
  irikwI4Derivable_iff.mpr ((irikDerivable_iff.mp h).mono (Set.empty_subset _))

/-- Second-order ignorance entails Rumsfeld ignorance in $\mathbb{IRIK} + \text{wI-4}$. -/
theorem irikwI4Derivable_ign_ign_imp_rumsIgn (φ : IRIFormula K) :
    IRIKwI4Derivable (φ.ign.ign.imp φ.rumsIgn) := by
  rw [irikwI4Derivable_iff]
  have h₁ := TheoremOf.ign_and_ign_ign_imp_rumsIgn (axiomWI4Set K) φ
  have h₂ := irikwI4Derivable_iff.mp (IRIKwI4Derivable.wI4 φ)
  have htaut : (((φ.ign.and φ.ign.ign).imp φ.rumsIgn).imp
      ((φ.ign.ign.imp φ.ign).imp (φ.ign.ign.imp φ.rumsIgn))).IsPropTautology :=
    isPropTautology_iff.mpr fun v ↦ by
      simp only [evalProp_imp, evalProp_and]
      cases φ.ign.evalProp v <;> cases φ.ign.ign.evalProp v <;> cases φ.rumsIgn.evalProp v <;> rfl
  exact ((TheoremOf.taut htaut).mp h₁).mp h₂

end SyntacticPrinciples

section SoundnessAndS4Invalidity
variable {K : Type u} {W : Type w}

/-- On any bi-frame with $R$ transitive, $\mathit{I}\mathit{I}\varphi \to \mathit{I}\varphi$ holds.
-/
theorem validOnBiFrame_ign_ign_imp_ign_of_isTrans (R Rb : SetRel W W) [R.IsTrans]
    (φ : IRIFormula K) : (φ.ign.ign.imp φ.ign).ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s
  rw [satisfies_imp, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet, truthSet_ign,
    truthSet_ign]
  exact fun hs ↦ SetRel.contingent_contingent_subset_of_isTrans hs

/-- Soundness of $\mathbb{IRIK} + \text{wI-4}$ over $\mathbf{S4}$ proper bi-frames in `Type w`. -/
theorem IRIKwI4Derivable.validOverS4ProperBiFrames {φ : IRIFormula K} (h : IRIKwI4Derivable φ) :
    ValidOverS4ProperBiFrames.{u, w} φ :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ R Rb _ _ _ _ hproper ↦
    (irikwI4Derivable_iff.mp h).validOnBiFrame hproper fun _ hθ ↦ by
      rcases mem_axiomWI4Set_iff.mp hθ with ⟨ψ, rfl⟩
      exact validOnBiFrame_ign_ign_imp_ign_of_isTrans R Rb ψ

/-- Non-triviality of $\mathbb{IRIK} + \text{wI-4}$: no atomic variable $p \in K$ is a theorem. -/
theorem not_irikwI4Derivable_var (p : K) : ¬ IRIKwI4Derivable (var p) := fun h ↦ by
  let _ : (SetRel.id : SetRel PUnit.{1} PUnit.{1}).IsRefl := ⟨fun _ ↦ rfl⟩
  let _ : (SetRel.id : SetRel PUnit.{1} PUnit.{1}).IsTrans := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  exact validOverS4ProperBiFrames_iff.mp (IRIKwI4Derivable.validOverS4ProperBiFrames.{u, 0} h)
    PUnit.{1} SetRel.id SetRel.id Set.Subset.rfl (fun _ ↦ ∅) PUnit.unit

/-- On `(propSixCounterRel.reflClosure, propSixCounterRumsRel.reflClosure)`,
$\mathit{I}^R p \to \mathit{I}\mathit{I} p$ fails at state $0$ for every $p \in K$. -/
theorem not_validOnBiFrame_reflClosure_propSixCounter_rumsIgn_imp_ign_ign (p : K) :
    ¬ ((var p).rumsIgn.imp (var p).ign.ign).ValidOnBiFrame
        propSixCounterRel.reflClosure propSixCounterRumsRel.reflClosure := by
  rw [validOnBiFrame_iff]; intro h
  let R₀ := propSixCounterRel.reflClosure
  let Rb₀ := propSixCounterRumsRel.reflClosure
  let V : K → Set (Fin 4) := fun _ ↦ {0, 1, 2}
  have hign_eq : ((var p).ign).truthSet R₀ Rb₀ V = ({0, 2, 3} : Set (Fin 4)) := by
    rw [truthSet_ign, truthSet_var, contingent_reflClosure_propSixCounterRel]
  have hrums : (var p).rumsIgn.Satisfies R₀ Rb₀ V 0 := by
    rw [satisfies_rumsIgn, satisfies_iff_mem_truthSet, hign_eq]
    refine ⟨by simp, 1, SetRel.subset_reflClosure
      (mem_propSixCounterRumsRel_iff.mpr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
    rw [satisfies_iff_mem_truthSet, hign_eq]; simp
  obtain ⟨_, ⟨u, h0u, hu⟩⟩ := satisfies_ign.mp (satisfies_imp.mp (h V 0) hrums)
  rw [satisfies_iff_mem_truthSet, hign_eq] at hu
  rcases SetRel.mem_reflClosure_iff.mp h0u with h0u_base | rfl
  · rcases (mem_propSixCounterRel_iff.mp h0u_base).2 with rfl | rfl <;> simp at hu
  · simp at hu

/-- For every $p \in K$, $\mathit{I}^R p \to \mathit{I}\mathit{I} p$ is invalid over $\mathbf{S4}$
proper bi-frames in `Type w`. -/
theorem not_validOverS4ProperBiFrames_rumsIgn_imp_ign_ign_var (p : K) :
    ¬ ValidOverS4ProperBiFrames.{u, w} ((var p).rumsIgn.imp (var p).ign.ign) := by
  intro h; let e : ULift.{w} (Fin 4) ≃ Fin 4 := Equiv.ulift
  exact not_validOnBiFrame_reflClosure_propSixCounter_rumsIgn_imp_ign_ign p
    ((validOnBiFrame_equiv_iff e _ _ _).mp (validOverS4ProperBiFrames_iff.mp h (ULift.{w} (Fin 4))
      (relComap e propSixCounterRel.reflClosure)
      (relComap e propSixCounterRumsRel.reflClosure)
      (relComap_mono e
        (SetRel.reflClosure_mono propSixCounterRel_subset_propSixCounterRumsRel))))

/-- For every $p \in K$, $\mathit{I}^R p \leftrightarrow \mathit{I}\mathit{I} p$ is invalid over
$\mathbf{S4}$ proper bi-frames in `Type w`. -/
theorem not_validOverS4ProperBiFrames_rumsIgn_iff_ign_ign_var (p : K) :
    ¬ ValidOverS4ProperBiFrames.{u, w} ((var p).rumsIgn.iff (var p).ign.ign) := fun h ↦
  not_validOverS4ProperBiFrames_rumsIgn_imp_ign_ign_var.{u, w} p
    (validOverS4ProperBiFrames_iff.mpr fun W _ R Rb _ _ _ _ hsub V s ↦
      satisfies_imp.mpr (satisfies_iff.mp (validOverS4ProperBiFrames_iff.mp h W R Rb hsub V s)).mp)

/-- When $K$ is nonempty, $\mathit{I}^R\varphi \to \mathit{I}\mathit{I}\varphi$ is not universally
valid over $\mathbf{S4}$ proper bi-frames in `Type w`. -/
theorem not_forall_validOverS4ProperBiFrames_rumsIgn_imp_ign_ign [Nonempty K] :
    ¬ ∀ φ : IRIFormula K, ValidOverS4ProperBiFrames.{u, w} (φ.rumsIgn.imp φ.ign.ign) :=
  let ⟨p⟩ := ‹Nonempty K›; fun h ↦ not_validOverS4ProperBiFrames_rumsIgn_imp_ign_ign_var p (h _)

/-- When $K$ is nonempty, $\mathit{I}^R\varphi \leftrightarrow \mathit{I}\mathit{I}\varphi$ is not
universally valid over $\mathbf{S4}$ proper bi-frames in `Type w`. -/
theorem not_forall_validOverS4ProperBiFrames_rumsIgn_iff_ign_ign [Nonempty K] :
    ¬ ∀ φ : IRIFormula K, ValidOverS4ProperBiFrames.{u, w} (φ.rumsIgn.iff φ.ign.ign) :=
  let ⟨p⟩ := ‹Nonempty K›; fun h ↦ not_validOverS4ProperBiFrames_rumsIgn_iff_ign_ign_var p (h _)

end SoundnessAndS4Invalidity
end IRIFormula
end SyntacticDerivationsAndS4Countermodel

section ExtendedLanguageAndSemantics
universe u w w₁ w₂

/-- Formulas of the extended modal language $\mathbf{IRI}^\Box$ over $K$, generated by variables
$p_k$, negation $\neg\varphi$, conjunction $\varphi \land \psi$, first-order ignorance
$\mathit{I}\varphi$, Rumsfeld ignorance $\mathit{I}^R\varphi$, and knowledge $\Box\varphi$. -/
inductive IRIBoxFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$ for $k \in K$. -/
  | var (k : K) : IRIBoxFormula K
  /-- Classical negation $\neg\varphi$. -/
  | neg (φ : IRIBoxFormula K) : IRIBoxFormula K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : IRIBoxFormula K) : IRIBoxFormula K
  /-- First-order ignorance $\mathit{I}\varphi$ ("one is ignorant whether $\varphi$"). -/
  | ign (φ : IRIBoxFormula K) : IRIBoxFormula K
  /-- Rumsfeld ignorance $\mathit{I}^R\varphi$ ("one is Rumsfeld ignorant of $\varphi$"). -/
  | rumsIgn (φ : IRIBoxFormula K) : IRIBoxFormula K
  /-- Knowledge $\Box\varphi$ ("knowing that $\varphi$"), interpreted along $R^\bullet$. -/
  | box (φ : IRIBoxFormula K) : IRIBoxFormula K

namespace IRIBoxFormula

/-- Default $\mathbf{IRI}^\Box$ formula $p_{\mathrm{default}}$ when $K$ is inhabited. -/
instance instInhabited {K : Type u} [Inhabited K] : Inhabited (IRIBoxFormula K) := ⟨var default⟩
/-- When $K$ is nonempty, `IRIBoxFormula K` is nontrivial ($p_k \ne \neg p_k$). -/
instance instNontrivial {K : Type u} [Nonempty K] : Nontrivial (IRIBoxFormula K) :=
  let ⟨k⟩ := ‹Nonempty K›; ⟨⟨var k, (var k).neg, by rintro ⟨⟩⟩⟩

section SyntaxAPI
variable {K : Type u}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg\varphi \land \neg\psi)$. -/
@[expose] def or (φ ψ : IRIBoxFormula K) : IRIBoxFormula K := (φ.neg.and ψ.neg).neg
lemma or_def (φ ψ : IRIBoxFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := rfl
/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg\psi)$. -/
@[expose] def imp (φ ψ : IRIBoxFormula K) : IRIBoxFormula K := (φ.and ψ.neg).neg
lemma imp_def (φ ψ : IRIBoxFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := rfl
/-- Derived material biconditional $(\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose] def iff (φ ψ : IRIBoxFormula K) : IRIBoxFormula K := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : IRIBoxFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Nonempty finite indexed conjunction $\varphi_0 \land \cdots \land \varphi_{n-1}$ ($0 < n$). -/
@[expose] def conjFin : {n : ℕ} → (0 < n) → (Fin n → IRIBoxFormula K) → IRIBoxFormula K
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0) | 1, hn, f => f ⟨0, hn⟩
  | m + 2, hn, f => (f ⟨0, hn⟩).and (conjFin (Nat.succ_pos m) fun i ↦ f i.succ)
lemma conjFin_def {n : ℕ} (hn : 0 < n) (f : Fin n → IRIBoxFormula K) :
    conjFin hn f = match n, hn, f with
      | 0, hn, _ => absurd hn (Nat.lt_irrefl 0) | 1, hn, g => g ⟨0, hn⟩
      | m + 2, hn, g => (g ⟨0, hn⟩).and (conjFin (Nat.succ_pos m) fun i ↦ g i.succ) := by
  match n with | 1 => rfl | m + 2 => rfl
@[simp, grind =] theorem conjFin_one (hn : 0 < 1) (f : Fin 1 → IRIBoxFormula K) :
    conjFin hn f = f ⟨0, hn⟩ := rfl
@[simp, grind =] theorem conjFin_succ_succ (m : ℕ) (hn : 0 < m + 2)
    (f : Fin (m + 2) → IRIBoxFormula K) :
    conjFin hn f = (f ⟨0, hn⟩).and (conjFin (Nat.succ_pos m) fun i ↦ f i.succ) := rfl

/-- Nonempty finite indexed disjunction $\varphi_0 \lor \cdots \lor \varphi_{n-1}$ ($0 < n$). -/
@[expose] def disjFin : {n : ℕ} → (0 < n) → (Fin n → IRIBoxFormula K) → IRIBoxFormula K
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0) | 1, hn, f => f ⟨0, hn⟩
  | m + 2, hn, f => (f ⟨0, hn⟩).or (disjFin (Nat.succ_pos m) fun i ↦ f i.succ)
lemma disjFin_def {n : ℕ} (hn : 0 < n) (f : Fin n → IRIBoxFormula K) :
    disjFin hn f = match n, hn, f with
      | 0, hn, _ => absurd hn (Nat.lt_irrefl 0) | 1, hn, g => g ⟨0, hn⟩
      | m + 2, hn, g => (g ⟨0, hn⟩).or (disjFin (Nat.succ_pos m) fun i ↦ g i.succ) := by
  match n with | 1 => rfl | m + 2 => rfl
@[simp, grind =] theorem disjFin_one (hn : 0 < 1) (f : Fin 1 → IRIBoxFormula K) :
    disjFin hn f = f ⟨0, hn⟩ := rfl
@[simp, grind =] theorem disjFin_succ_succ (m : ℕ) (hn : 0 < m + 2)
    (f : Fin (m + 2) → IRIBoxFormula K) :
    disjFin hn f = (f ⟨0, hn⟩).or (disjFin (Nat.succ_pos m) fun i ↦ f i.succ) := rfl

end SyntaxAPI

section TruthSetAPI
variable {K : Type u} {W : Type w} (R Rb : SetRel W W) (V : K → Set W)

/-- Bi-relational truth set $\llbracket \varphi \rrbracket_{R, R^\bullet, V} \subseteq W$ in
$\mathbf{IRI}^\Box$, interpreting $\Box$ along $R^\bullet$. -/
@[expose] def truthSet : IRIBoxFormula K → Set W
  | .var k => V k | .neg φ => (truthSet φ)ᶜ | .and φ ψ => truthSet φ ∩ truthSet ψ
  | .ign φ => R.contingent (truthSet φ) | .rumsIgn φ => rumsfeldIgnorant R Rb (truthSet φ)
  | .box φ => {s : W | ∀ t : W, (s, t) ∈ Rb → t ∈ truthSet φ}
lemma truthSet_def (φ : IRIBoxFormula K) :
    φ.truthSet R Rb V = match φ with
      | .var k => V k | .neg ψ => (ψ.truthSet R Rb V)ᶜ
      | .and ψ χ => ψ.truthSet R Rb V ∩ χ.truthSet R Rb V
      | .ign ψ => R.contingent (ψ.truthSet R Rb V)
      | .rumsIgn ψ => rumsfeldIgnorant R Rb (ψ.truthSet R Rb V)
      | .box ψ => {s : W | ∀ t : W, (s, t) ∈ Rb → t ∈ ψ.truthSet R Rb V} := by cases φ <;> rfl
@[simp, grind =] theorem truthSet_var (k : K) : (var k).truthSet R Rb V = V k := rfl
@[simp, grind =] theorem truthSet_neg (φ : IRIBoxFormula K) :
    φ.neg.truthSet R Rb V = (φ.truthSet R Rb V)ᶜ := rfl
@[simp, grind =] theorem truthSet_and (φ ψ : IRIBoxFormula K) :
    (φ.and ψ).truthSet R Rb V = φ.truthSet R Rb V ∩ ψ.truthSet R Rb V := rfl
@[simp, grind =] theorem truthSet_or (φ ψ : IRIBoxFormula K) :
    (φ.or ψ).truthSet R Rb V = φ.truthSet R Rb V ∪ ψ.truthSet R Rb V := by ext s; simp [or_def]
@[simp, grind =] theorem truthSet_imp (φ ψ : IRIBoxFormula K) :
    (φ.imp ψ).truthSet R Rb V = (φ.truthSet R Rb V)ᶜ ∪ ψ.truthSet R Rb V := by ext s; simp [imp_def]
@[simp, grind =] theorem truthSet_iff (φ ψ : IRIBoxFormula K) :
    (φ.iff ψ).truthSet R Rb V = {s : W | s ∈ φ.truthSet R Rb V ↔ s ∈ ψ.truthSet R Rb V} := by
  ext s; simp only [iff_def, truthSet_and, truthSet_imp, Set.mem_inter_iff, Set.mem_union,
    Set.mem_compl_iff, Set.mem_ofPred_eq]; tauto
@[simp, grind =] theorem truthSet_ign (φ : IRIBoxFormula K) :
    φ.ign.truthSet R Rb V = R.contingent (φ.truthSet R Rb V) := rfl
@[simp, grind =] theorem truthSet_rumsIgn (φ : IRIBoxFormula K) :
    φ.rumsIgn.truthSet R Rb V = rumsfeldIgnorant R Rb (φ.truthSet R Rb V) := rfl
@[simp, grind =] theorem truthSet_box (φ : IRIBoxFormula K) :
    φ.box.truthSet R Rb V = {s : W | ∀ t : W, (s, t) ∈ Rb → t ∈ φ.truthSet R Rb V} := rfl

end TruthSetAPI

section PointedAndFrameSemantics
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

@[simp, grind =] theorem truthSet_conjFin {n : ℕ} (hn : 0 < n) (f : Fin n → IRIBoxFormula K)
    (R Rb : SetRel W W) (V : K → Set W) :
    (conjFin hn f).truthSet R Rb V = ⋂ i : Fin n, (f i).truthSet R Rb V := by
  match n with
  | 1 =>
    ext s; simp only [conjFin_one, Set.mem_iInter]
    exact ⟨fun hs i ↦ (Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = ⟨0, hn⟩).symm ▸ hs, fun h ↦ h _⟩
  | m + 2 =>
    ext s; simp only [conjFin_succ_succ, truthSet_and, truthSet_conjFin (Nat.succ_pos m),
      Set.mem_inter_iff, Set.mem_iInter, Fin.forall_fin_succ]; rfl

@[simp, grind =] theorem truthSet_disjFin {n : ℕ} (hn : 0 < n) (f : Fin n → IRIBoxFormula K)
    (R Rb : SetRel W W) (V : K → Set W) :
    (disjFin hn f).truthSet R Rb V = ⋃ i : Fin n, (f i).truthSet R Rb V := by
  match n with
  | 1 =>
    ext s; simp only [disjFin_one, Set.mem_iUnion]
    exact ⟨fun hs ↦ ⟨⟨0, hn⟩, hs⟩,
      fun ⟨i, hi⟩ ↦ (Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = ⟨0, hn⟩) ▸ hi⟩
  | m + 2 =>
    ext s; simp only [disjFin_succ_succ, truthSet_or, truthSet_disjFin (Nat.succ_pos m),
      Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ]; rfl

/-- Bi-relational satisfaction $(W, R, R^\bullet, V), s \models \varphi$ in $\mathbf{IRI}^\Box$. -/
@[expose] def Satisfies (R Rb : SetRel W W) (V : K → Set W) (s : W) (φ : IRIBoxFormula K) : Prop :=
  s ∈ φ.truthSet R Rb V
lemma satisfies_def (R Rb : SetRel W W) (V : K → Set W) (s : W) (φ : IRIBoxFormula K) :
    φ.Satisfies R Rb V s = (s ∈ φ.truthSet R Rb V) := rfl

section SatisfiesSimp
variable {R Rb : SetRel W W} {V : K → Set W} {s : W}
lemma satisfies_iff_mem_truthSet {φ : IRIBoxFormula K} :
    φ.Satisfies R Rb V s ↔ s ∈ φ.truthSet R Rb V := Iff.rfl
@[simp, grind =] theorem satisfies_var {k : K} : (var k).Satisfies R Rb V s ↔ s ∈ V k := Iff.rfl
@[simp, grind =] theorem satisfies_neg {φ : IRIBoxFormula K} :
    φ.neg.Satisfies R Rb V s ↔ ¬ φ.Satisfies R Rb V s := Iff.rfl
@[simp, grind =] theorem satisfies_and {φ ψ : IRIBoxFormula K} :
    (φ.and ψ).Satisfies R Rb V s ↔ φ.Satisfies R Rb V s ∧ ψ.Satisfies R Rb V s := Iff.rfl
@[simp, grind =] theorem satisfies_or {φ ψ : IRIBoxFormula K} :
    (φ.or ψ).Satisfies R Rb V s ↔ φ.Satisfies R Rb V s ∨ ψ.Satisfies R Rb V s := by
  simp [satisfies_def]
@[simp, grind =] theorem satisfies_imp {φ ψ : IRIBoxFormula K} :
    (φ.imp ψ).Satisfies R Rb V s ↔ (φ.Satisfies R Rb V s → ψ.Satisfies R Rb V s) := by
  simp [satisfies_def, imp_iff_not_or]
@[simp, grind =] theorem satisfies_iff {φ ψ : IRIBoxFormula K} :
    (φ.iff ψ).Satisfies R Rb V s ↔ (φ.Satisfies R Rb V s ↔ ψ.Satisfies R Rb V s) := by
  simp [satisfies_def]
@[simp, grind =] theorem satisfies_ign {φ : IRIBoxFormula K} :
    φ.ign.Satisfies R Rb V s ↔ (∃ t : W, (s, t) ∈ R ∧ φ.Satisfies R Rb V t) ∧
      (∃ u : W, (s, u) ∈ R ∧ ¬ φ.Satisfies R Rb V u) := Iff.rfl
@[simp, grind =] theorem satisfies_rumsIgn {φ : IRIBoxFormula K} :
    φ.rumsIgn.Satisfies R Rb V s ↔
      φ.ign.Satisfies R Rb V s ∧ ∃ t : W, (s, t) ∈ Rb ∧ ¬ φ.ign.Satisfies R Rb V t := Iff.rfl
@[simp, grind =] theorem satisfies_box {φ : IRIBoxFormula K} :
    φ.box.Satisfies R Rb V s ↔ ∀ t : W, (s, t) ∈ Rb → φ.Satisfies R Rb V t := Iff.rfl
@[simp, grind =] theorem satisfies_conjFin {n : ℕ} {hn : 0 < n} {f : Fin n → IRIBoxFormula K} :
    (conjFin hn f).Satisfies R Rb V s ↔ ∀ i : Fin n, (f i).Satisfies R Rb V s := by
  simp [satisfies_def]
@[simp, grind =] theorem satisfies_disjFin {n : ℕ} {hn : 0 < n} {f : Fin n → IRIBoxFormula K} :
    (disjFin hn f).Satisfies R Rb V s ↔ ∃ i : Fin n, (f i).Satisfies R Rb V s := by
  simp [satisfies_def]
end SatisfiesSimp

/-- Pulling back a bi-model along `e : W₁ ≃ W₂` commutes with `IRIBoxFormula.truthSet`. -/
@[simp] theorem truthSet_equiv (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂) (V : K → Set W₂)
    (φ : IRIBoxFormula K) :
    φ.truthSet (relComap e R) (relComap e Rb) (comapVal e V) = e ⁻¹' φ.truthSet R Rb V := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | ign _ ih => simp [ih]
  | rumsIgn _ ih => simp [ih, relComap_rumsfeldIgnorant]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box ψ ih =>
    ext x; simp only [truthSet_box, Set.mem_ofPred_eq, mem_relComap_iff, ih, Set.mem_preimage]
    exact ⟨fun h y hxy ↦ by simpa using h (e.symm y) (by simpa using hxy),
      fun h y hxy ↦ h (e y) hxy⟩

/-- Bi-relational satisfaction in $\mathbf{IRI}^\Box$ transports along `e : W₁ ≃ W₂`. -/
@[simp, grind =] theorem satisfies_equiv_iff (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂)
    (V : K → Set W₂) (s : W₁) (φ : IRIBoxFormula K) :
    φ.Satisfies (relComap e R) (relComap e Rb) (comapVal e V) s ↔ φ.Satisfies R Rb V (e s) := by
  rw [satisfies_def, truthSet_equiv, Set.mem_preimage, ← satisfies_def]

/-- Bi-model validity $(W, R, R^\bullet, V) \models \varphi$ for $\mathbf{IRI}^\Box$ formulas. -/
@[expose] def ValidInBiModel (R Rb : SetRel W W) (V : K → Set W) (φ : IRIBoxFormula K) : Prop :=
  ∀ s : W, φ.Satisfies R Rb V s
lemma validInBiModel_def (R Rb : SetRel W W) (V : K → Set W) (φ : IRIBoxFormula K) :
    φ.ValidInBiModel R Rb V = ∀ s : W, φ.Satisfies R Rb V s := rfl
@[simp, grind =] theorem validInBiModel_iff {R Rb : SetRel W W} {V : K → Set W}
    {φ : IRIBoxFormula K} : φ.ValidInBiModel R Rb V ↔ ∀ s : W, φ.Satisfies R Rb V s := Iff.rfl

/-- Bi-frame validity $(W, R, R^\bullet) \models \varphi$ for $\mathbf{IRI}^\Box$ formulas. -/
@[expose] def ValidOnBiFrame (R Rb : SetRel W W) (φ : IRIBoxFormula K) : Prop :=
  ∀ V : K → Set W, φ.ValidInBiModel R Rb V
lemma validOnBiFrame_def (R Rb : SetRel W W) (φ : IRIBoxFormula K) :
    φ.ValidOnBiFrame R Rb = ∀ V : K → Set W, φ.ValidInBiModel R Rb V := rfl
@[simp, grind =] theorem validOnBiFrame_iff {R Rb : SetRel W W} {φ : IRIBoxFormula K} :
    φ.ValidOnBiFrame R Rb ↔ ∀ (V : K → Set W) (s : W), φ.Satisfies R Rb V s := Iff.rfl

/-- Bi-frame validity in $\mathbf{IRI}^\Box$ transports along any equivalence `e : W₁ ≃ W₂`. -/
theorem validOnBiFrame_equiv_iff (e : W₁ ≃ W₂) (R Rb : SetRel W₂ W₂) (φ : IRIBoxFormula K) :
    φ.ValidOnBiFrame (relComap e R) (relComap e Rb) ↔ φ.ValidOnBiFrame R Rb := by
  refine ⟨fun h V₂ s₂ ↦ ?_, fun h V₁ s₁ ↦ ?_⟩
  · simpa using (satisfies_equiv_iff e R Rb V₂ (e.symm s₂) φ).mp
      (h (comapVal e V₂) (e.symm s₂))
  · have hV₁ : V₁ = comapVal e (comapVal e.symm V₁) := by funext k; ext x; simp
    rw [hV₁, satisfies_equiv_iff]; exact h (comapVal e.symm V₁) (e s₁)

end PointedAndFrameSemantics

section ClassValidities
variable {K : Type u}

/-- Validity of $\varphi \in \mathbf{IRI}^\Box$ over reflexive proper bi-frames in `Type w`. -/
@[expose] def ValidOverReflProperBiFrames (φ : IRIBoxFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [Rb.IsRefl],
    R ⊆ Rb → φ.ValidOnBiFrame R Rb
lemma validOverReflProperBiFrames_def (φ : IRIBoxFormula K) :
    ValidOverReflProperBiFrames.{u, w} φ = ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W)
      [R.IsRefl] [Rb.IsRefl], R ⊆ Rb → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverReflProperBiFrames_iff {φ : IRIBoxFormula K} :
    ValidOverReflProperBiFrames.{u, w} φ ↔ ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W)
      [R.IsRefl] [Rb.IsRefl], R ⊆ Rb → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity of $\varphi \in \mathbf{IRI}^\Box$ over $\mathbf{S4}$ proper bi-frames in `Type w`. -/
@[expose] def ValidOverS4ProperBiFrames (φ : IRIBoxFormula K) : Prop :=
  ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W) [R.IsRefl] [R.IsTrans]
    [Rb.IsRefl] [Rb.IsTrans], R ⊆ Rb → φ.ValidOnBiFrame R Rb
lemma validOverS4ProperBiFrames_def (φ : IRIBoxFormula K) :
    ValidOverS4ProperBiFrames.{u, w} φ = ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W)
      [R.IsRefl] [R.IsTrans] [Rb.IsRefl] [Rb.IsTrans], R ⊆ Rb → φ.ValidOnBiFrame R Rb := rfl
@[simp, grind =] theorem validOverS4ProperBiFrames_iff {φ : IRIBoxFormula K} :
    ValidOverS4ProperBiFrames.{u, w} φ ↔ ∀ (W : Type w) [Nonempty W] (R Rb : SetRel W W)
      [R.IsRefl] [R.IsTrans] [Rb.IsRefl] [Rb.IsTrans], R ⊆ Rb → φ.ValidOnBiFrame R Rb := Iff.rfl

/-- Validity over reflexive proper bi-frames implies validity over $\mathbf{S4}$ proper bi-frames.
-/
theorem ValidOverReflProperBiFrames.validOverS4ProperBiFrames {φ : IRIBoxFormula K}
    (h : ValidOverReflProperBiFrames.{u, w} φ) : ValidOverS4ProperBiFrames.{u, w} φ :=
  fun W _ R Rb _ _ _ _ hsub ↦ h W R Rb hsub

end ClassValidities
end IRIBoxFormula

namespace IRIFormula
variable {K : Type u} {W : Type w}

/-- Canonical syntactic embedding of `IRIFormula K` into `IRIBoxFormula K`. -/
@[expose] def toIRIBoxFormula : IRIFormula K → IRIBoxFormula K
  | .var k => .var k | .neg φ => φ.toIRIBoxFormula.neg
  | .and φ ψ => φ.toIRIBoxFormula.and ψ.toIRIBoxFormula
  | .ign φ => φ.toIRIBoxFormula.ign | .rumsIgn φ => φ.toIRIBoxFormula.rumsIgn
lemma toIRIBoxFormula_def (φ : IRIFormula K) :
    φ.toIRIBoxFormula = match φ with
      | .var k => .var k | .neg ψ => ψ.toIRIBoxFormula.neg
      | .and ψ χ => ψ.toIRIBoxFormula.and χ.toIRIBoxFormula
      | .ign ψ => ψ.toIRIBoxFormula.ign | .rumsIgn ψ => ψ.toIRIBoxFormula.rumsIgn := by
  cases φ <;> rfl
@[simp, grind =] theorem toIRIBoxFormula_var (k : K) :
    (var k : IRIFormula K).toIRIBoxFormula = .var k := rfl
@[simp, grind =] theorem toIRIBoxFormula_neg (φ : IRIFormula K) :
    φ.neg.toIRIBoxFormula = φ.toIRIBoxFormula.neg := rfl
@[simp, grind =] theorem toIRIBoxFormula_and (φ ψ : IRIFormula K) :
    (φ.and ψ).toIRIBoxFormula = φ.toIRIBoxFormula.and ψ.toIRIBoxFormula := rfl
@[simp, grind =] theorem toIRIBoxFormula_ign (φ : IRIFormula K) :
    φ.ign.toIRIBoxFormula = φ.toIRIBoxFormula.ign := rfl
@[simp, grind =] theorem toIRIBoxFormula_rumsIgn (φ : IRIFormula K) :
    φ.rumsIgn.toIRIBoxFormula = φ.toIRIBoxFormula.rumsIgn := rfl
@[simp, grind =] theorem toIRIBoxFormula_or (φ ψ : IRIFormula K) :
    (φ.or ψ).toIRIBoxFormula = φ.toIRIBoxFormula.or ψ.toIRIBoxFormula := by
  rw [or_def, IRIBoxFormula.or_def]; rfl
@[simp, grind =] theorem toIRIBoxFormula_imp (φ ψ : IRIFormula K) :
    (φ.imp ψ).toIRIBoxFormula = φ.toIRIBoxFormula.imp ψ.toIRIBoxFormula := by
  rw [imp_def, IRIBoxFormula.imp_def]; rfl
@[simp, grind =] theorem toIRIBoxFormula_iff (φ ψ : IRIFormula K) :
    (φ.iff ψ).toIRIBoxFormula = φ.toIRIBoxFormula.iff ψ.toIRIBoxFormula := by
  rw [iff_def, IRIBoxFormula.iff_def, toIRIBoxFormula_and, toIRIBoxFormula_imp,
    toIRIBoxFormula_imp]
@[simp, grind =] theorem toIRIBoxFormula_conjFin {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K) :
    (conjFin hn f).toIRIBoxFormula =
      IRIBoxFormula.conjFin hn (fun i ↦ (f i).toIRIBoxFormula) := by
  match n with
  | 1 => rfl
  | m + 2 => rw [conjFin_succ_succ, IRIBoxFormula.conjFin_succ_succ, toIRIBoxFormula_and,
      toIRIBoxFormula_conjFin (Nat.succ_pos m)]
@[simp, grind =] theorem toIRIBoxFormula_disjFin {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K) :
    (disjFin hn f).toIRIBoxFormula =
      IRIBoxFormula.disjFin hn (fun i ↦ (f i).toIRIBoxFormula) := by
  match n with
  | 1 => rfl
  | m + 2 => rw [disjFin_succ_succ, IRIBoxFormula.disjFin_succ_succ, toIRIBoxFormula_or,
      toIRIBoxFormula_disjFin (Nat.succ_pos m)]

private def ofBox (d : IRIFormula K) : IRIBoxFormula K → IRIFormula K
  | .var k => .var k | .neg ψ => (ofBox d ψ).neg | .and ψ χ => (ofBox d ψ).and (ofBox d χ)
  | .ign ψ => (ofBox d ψ).ign | .rumsIgn ψ => (ofBox d ψ).rumsIgn | .box _ => d
private lemma ofBox_toIRIBoxFormula (d φ : IRIFormula K) : ofBox d φ.toIRIBoxFormula = φ := by
  induction φ <;> simp [ofBox, *]

/-- The syntactic embedding `IRIFormula.toIRIBoxFormula` is injective. -/
theorem toIRIBoxFormula_injective : Function.Injective (@toIRIBoxFormula K) :=
  fun φ ψ h ↦ (ofBox_toIRIBoxFormula φ φ).symm.trans
    ((congrArg (ofBox φ) h).trans (ofBox_toIRIBoxFormula φ ψ))

/-- `IRIFormula.toIRIBoxFormula` preserves truth sets on every bi-model $(W, R, R^\bullet, V)$. -/
@[simp] theorem truthSet_toIRIBoxFormula (R Rb : SetRel W W) (V : K → Set W) (φ : IRIFormula K) :
    φ.toIRIBoxFormula.truthSet R Rb V = φ.truthSet R Rb V := by
  induction φ with
  | var _ => rfl
  | neg _ ih | ign _ ih | rumsIgn _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Satisfaction of `φ.toIRIBoxFormula` in $\mathbf{IRI}^\Box$ agrees with `φ` in $\mathbf{IRI}$. -/
@[simp, grind =] theorem satisfies_toIRIBoxFormula_iff {R Rb : SetRel W W} {V : K → Set W}
    {s : W} {φ : IRIFormula K} :
    φ.toIRIBoxFormula.Satisfies R Rb V s ↔ φ.Satisfies R Rb V s := by
  rw [IRIBoxFormula.satisfies_def, truthSet_toIRIBoxFormula, ← satisfies_iff_mem_truthSet]

end IRIFormula
end ExtendedLanguageAndSemantics

section UnboxabilityAndBoxUndefinability
universe u w

namespace IRIBoxFormula
variable {K : Type u} {W : Type w}

/-- On any bi-frame with $R^\bullet$ reflexive, $\neg\Box\mathit{I}^R\varphi$ is valid. -/
theorem validOnBiFrame_neg_box_rumsIgn_of_isRefl (R Rb : SetRel W W) [Rb.IsRefl]
    (φ : IRIBoxFormula K) : φ.rumsIgn.box.neg.ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s; rw [satisfies_neg, satisfies_box]; intro hbox
  obtain ⟨_, t, hst, ht_not⟩ := satisfies_rumsIgn.mp (hbox s (Rb.refl s))
  exact ht_not (satisfies_rumsIgn.mp (hbox t hst)).1

/-- Over reflexive proper bi-frames in `Type w`, $\neg\Box\mathit{I}^R\varphi$ holds in
$\mathbf{IRI}^\Box$. -/
theorem validOverReflProperBiFrames_neg_box_rumsIgn (φ : IRIBoxFormula K) :
    ValidOverReflProperBiFrames.{u, w} φ.rumsIgn.box.neg :=
  validOverReflProperBiFrames_iff.mpr fun _ _ R Rb _ _ _ ↦
    validOnBiFrame_neg_box_rumsIgn_of_isRefl R Rb φ

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}^R\varphi$ holds in
$\mathbf{IRI}^\Box$. -/
theorem validOverS4ProperBiFrames_neg_box_rumsIgn (φ : IRIBoxFormula K) :
    ValidOverS4ProperBiFrames.{u, w} φ.rumsIgn.box.neg :=
  (validOverReflProperBiFrames_neg_box_rumsIgn φ).validOverS4ProperBiFrames

/-- On any proper bi-frame ($R \subseteq R^\bullet$) with $R^\bullet$ reflexive and $R$ transitive,
$\neg\Box\mathit{I}\mathit{I}\varphi$ is valid. -/
theorem validOnBiFrame_neg_box_ign_ign_of_s4Proper {R Rb : SetRel W W} [Rb.IsRefl] [R.IsTrans]
    (h : R ⊆ Rb) (φ : IRIBoxFormula K) : φ.ign.ign.box.neg.ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s; rw [satisfies_neg, satisfies_box]; intro hbox
  obtain ⟨_, u, hsu, hu_not⟩ := satisfies_ign.mp (hbox s (Rb.refl s))
  have hu_ign2 : φ.ign.ign.Satisfies R Rb V u := hbox u (h hsu)
  rw [satisfies_iff_mem_truthSet, truthSet_ign, truthSet_ign] at hu_ign2
  exact hu_not (SetRel.contingent_contingent_subset_of_isTrans hu_ign2)

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}\mathit{I}\varphi$ holds in
$\mathbf{IRI}^\Box$. -/
theorem validOverS4ProperBiFrames_neg_box_ign_ign (φ : IRIBoxFormula K) :
    ValidOverS4ProperBiFrames.{u, w} φ.ign.ign.box.neg :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ _ hsub ↦
    validOnBiFrame_neg_box_ign_ign_of_s4Proper hsub φ

/-- On any proper bi-frame ($R \subseteq R^\bullet$) with $R^\bullet$ reflexive and $R$ transitive,
$\neg\Box\mathit{I}(\mathit{I}\varphi_1 \land \cdots \land \mathit{I}\varphi_n)$ holds ($n > 0$). -/
theorem validOnBiFrame_neg_box_ign_conjFin_ign_of_s4Proper {R Rb : SetRel W W} [Rb.IsRefl]
    [R.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIBoxFormula K) :
    ((conjFin hn fun i ↦ (φ i).ign).ign).box.neg.ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s; rw [satisfies_neg, satisfies_box]; intro hbox
  obtain ⟨_, t, hst, ht_not⟩ := satisfies_ign.mp (hbox s (Rb.refl s))
  rw [satisfies_conjFin] at ht_not; push Not at ht_not; rcases ht_not with ⟨i, hti⟩
  obtain ⟨⟨u, htu, hu⟩, _⟩ := satisfies_ign.mp (hbox t (h hst))
  have hui : (φ i).ign.Satisfies R Rb V u := (satisfies_conjFin.mp hu) i
  rw [satisfies_iff_mem_truthSet, truthSet_ign] at hti hui
  exact SetRel.not_mem_contingent_of_isTrans htu hti hui

/-- On any proper bi-frame ($R \subseteq R^\bullet$) with $R^\bullet$ reflexive and $R$ transitive,
$\neg\Box\mathit{I}(\mathit{I}\varphi_1 \lor \cdots \lor \mathit{I}\varphi_n)$ holds ($n > 0$). -/
theorem validOnBiFrame_neg_box_ign_disjFin_ign_of_s4Proper {R Rb : SetRel W W} [Rb.IsRefl]
    [R.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIBoxFormula K) :
    ((disjFin hn fun i ↦ (φ i).ign).ign).box.neg.ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s; rw [satisfies_neg, satisfies_box]; intro hbox
  obtain ⟨_, t, hst, ht_not⟩ := satisfies_ign.mp (hbox s (Rb.refl s))
  rw [satisfies_disjFin] at ht_not; push Not at ht_not
  obtain ⟨⟨u, htu, hu⟩, _⟩ := satisfies_ign.mp (hbox t (h hst))
  rcases satisfies_disjFin.mp hu with ⟨i, hui⟩
  have hti : ¬ (φ i).ign.Satisfies R Rb V t := ht_not i
  rw [satisfies_iff_mem_truthSet, truthSet_ign] at hti hui
  exact SetRel.not_mem_contingent_of_isTrans htu hti hui

/-- On any proper bi-frame ($R \subseteq R^\bullet$) with $R^\bullet$ reflexive and $R$ transitive,
$\neg\Box(\mathit{I}\mathit{I}\varphi_1 \land \cdots \land \mathit{I}\mathit{I}\varphi_n)$ holds
($n > 0$). -/
theorem validOnBiFrame_neg_box_conjFin_ign_ign_of_s4Proper {R Rb : SetRel W W} [Rb.IsRefl]
    [R.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIBoxFormula K) :
    (conjFin hn fun i ↦ (φ i).ign.ign).box.neg.ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s; rw [satisfies_neg, satisfies_box]; intro hbox
  have h0 := validOnBiFrame_neg_box_ign_ign_of_s4Proper h (φ ⟨0, hn⟩) V s
  rw [satisfies_neg, satisfies_box] at h0
  exact h0 fun t hst ↦ (satisfies_conjFin.mp (hbox t hst)) ⟨0, hn⟩

/-- On any proper bi-frame ($R \subseteq R^\bullet$) with $R$ transitive and $R^\bullet$ reflexive
and transitive, $\neg\Box(\mathit{I}\mathit{I}\varphi_1 \lor \cdots \lor
\mathit{I}\mathit{I}\varphi_n)$ holds ($n > 0$). -/
theorem validOnBiFrame_neg_box_disjFin_ign_ign_of_s4Proper {R Rb : SetRel W W} [R.IsTrans]
    [Rb.IsRefl] [Rb.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIBoxFormula K) :
    (disjFin hn fun i ↦ (φ i).ign.ign).box.neg.ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s; rw [satisfies_neg, satisfies_box]; intro hbox
  have step : ∀ (k : ℕ) (A : Finset (Fin n)), A.card = k → ∀ x : W, (s, x) ∈ Rb →
      (∀ i : Fin n, i ∉ A → ¬ (φ i).ign.Satisfies R Rb V x) → False := by
    intro k; induction k with
    | zero =>
      intro A hk x hsx hx; have hA : A = ∅ := Finset.card_eq_zero.mp hk; subst hA
      rcases satisfies_disjFin.mp (hbox x hsx) with ⟨i, hi2⟩
      rw [satisfies_iff_mem_truthSet, truthSet_ign, truthSet_ign] at hi2
      exact hx i (Finset.notMem_empty i) (SetRel.contingent_contingent_subset_of_isTrans hi2)
    | succ m ih =>
      intro A hk x hsx hx
      rcases satisfies_disjFin.mp (hbox x hsx) with ⟨j, hj2⟩
      have hj1 : (φ j).ign.Satisfies R Rb V x := by
        rw [satisfies_iff_mem_truthSet, truthSet_ign, truthSet_ign] at hj2
        exact SetRel.contingent_contingent_subset_of_isTrans hj2
      have hjA : j ∈ A := Classical.byContradiction fun hjnot ↦ hx j hjnot hj1
      obtain ⟨_, y, hxy, hny_j⟩ := satisfies_ign.mp hj2
      have hcard : (A.erase j).card = m := by rw [Finset.card_erase_of_mem hjA, hk]; rfl
      refine ih (A.erase j) hcard y (Rb.trans hsx (h hxy)) fun i hi_er ↦ ?_
      rw [Finset.mem_erase, not_and_or, Classical.not_not] at hi_er
      rcases hi_er with rfl | hi_notA
      · exact hny_j
      · have hnx_i : ¬ (φ i).ign.Satisfies R Rb V x := hx i hi_notA
        rw [satisfies_iff_mem_truthSet, truthSet_ign] at hnx_i ⊢
        exact SetRel.not_mem_contingent_of_isTrans hxy hnx_i
  exact step (Finset.univ : Finset (Fin n)).card Finset.univ rfl s (Rb.refl s)
    fun i hi ↦ absurd (Finset.mem_univ i) hi

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}(\mathit{I}\varphi_1 \land
\cdots \land \mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}^\Box$. -/
theorem validOverS4ProperBiFrames_neg_box_ign_conjFin_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIBoxFormula K) :
    ValidOverS4ProperBiFrames.{u, w} ((conjFin hn fun i ↦ (φ i).ign).ign).box.neg :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ _ hsub ↦
    validOnBiFrame_neg_box_ign_conjFin_ign_of_s4Proper hsub hn φ

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}(\mathit{I}\varphi_1 \lor
\cdots \lor \mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}^\Box$. -/
theorem validOverS4ProperBiFrames_neg_box_ign_disjFin_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIBoxFormula K) :
    ValidOverS4ProperBiFrames.{u, w} ((disjFin hn fun i ↦ (φ i).ign).ign).box.neg :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ _ hsub ↦
    validOnBiFrame_neg_box_ign_disjFin_ign_of_s4Proper hsub hn φ

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box(\mathit{I}\mathit{I}\varphi_1 \land
\cdots \land \mathit{I}\mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}^\Box$. -/
theorem validOverS4ProperBiFrames_neg_box_conjFin_ign_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIBoxFormula K) :
    ValidOverS4ProperBiFrames.{u, w} (conjFin hn fun i ↦ (φ i).ign.ign).box.neg :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ _ hsub ↦
    validOnBiFrame_neg_box_conjFin_ign_ign_of_s4Proper hsub hn φ

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box(\mathit{I}\mathit{I}\varphi_1 \lor
\cdots \lor \mathit{I}\mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}^\Box$. -/
theorem validOverS4ProperBiFrames_neg_box_disjFin_ign_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIBoxFormula K) :
    ValidOverS4ProperBiFrames.{u, w} (disjFin hn fun i ↦ (φ i).ign.ign).box.neg :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ _ hsub ↦
    validOnBiFrame_neg_box_disjFin_ign_ign_of_s4Proper hsub hn φ

end IRIBoxFormula

namespace IRIFormula
variable {K : Type u} {W : Type w}

/-- Over reflexive proper bi-frames in `Type w`, $\neg\Box\mathit{I}^R\varphi$ holds for
$\varphi \in \mathbf{IRI}$. -/
theorem validOverReflProperBiFrames_neg_box_rumsIgn (φ : IRIFormula K) :
    IRIBoxFormula.ValidOverReflProperBiFrames.{u, w} φ.toIRIBoxFormula.rumsIgn.box.neg :=
  IRIBoxFormula.validOverReflProperBiFrames_neg_box_rumsIgn φ.toIRIBoxFormula

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}^R\varphi$ holds for
$\varphi \in \mathbf{IRI}$. -/
theorem validOverS4ProperBiFrames_neg_box_rumsIgn (φ : IRIFormula K) :
    IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w} φ.toIRIBoxFormula.rumsIgn.box.neg :=
  IRIBoxFormula.validOverS4ProperBiFrames_neg_box_rumsIgn φ.toIRIBoxFormula

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}\mathit{I}\varphi$ holds
for $\varphi \in \mathbf{IRI}$. -/
theorem validOverS4ProperBiFrames_neg_box_ign_ign (φ : IRIFormula K) :
    IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w} φ.toIRIBoxFormula.ign.ign.box.neg :=
  IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_ign φ.toIRIBoxFormula

/-- Definability of $\Box$ within $\mathbf{IRI}$ over $\mathbf{S4}$ proper bi-frames in `Type w`. -/
@[expose] def IsBoxDefinableOverS4Proper (K : Type u) : Prop :=
  ∃ D : IRIFormula K → IRIFormula K, ∀ φ : IRIFormula K,
    IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w} (φ.toIRIBoxFormula.box.iff (D φ).toIRIBoxFormula)
lemma isBoxDefinableOverS4Proper_def (K : Type u) :
    IsBoxDefinableOverS4Proper.{u, w} K = ∃ D : IRIFormula K → IRIFormula K, ∀ φ : IRIFormula K,
      IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w}
        (φ.toIRIBoxFormula.box.iff (D φ).toIRIBoxFormula) := rfl
@[simp, grind =] theorem isBoxDefinableOverS4Proper_iff :
    IsBoxDefinableOverS4Proper.{u, w} K ↔ ∃ D : IRIFormula K → IRIFormula K, ∀ φ : IRIFormula K,
      IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w}
        (φ.toIRIBoxFormula.box.iff (D φ).toIRIBoxFormula) := Iff.rfl

private def boxUndefRumsRel : SetRel Bool Bool := {(false, false), (false, true), (true, true)}
private lemma mem_boxUndefRumsRel_iff {x y : Bool} :
    (x, y) ∈ boxUndefRumsRel ↔ x = false ∨ y = true := by
  cases x <;> cases y <;> simp [boxUndefRumsRel]
private lemma isRefl_boxUndefRumsRel : boxUndefRumsRel.IsRefl :=
  ⟨fun b ↦ by cases b <;> simp [mem_boxUndefRumsRel_iff]⟩
private lemma isTrans_boxUndefRumsRel : boxUndefRumsRel.IsTrans :=
  ⟨fun x y z hxy hyz ↦ by
    cases x <;> cases y <;> cases z <;> simp [mem_boxUndefRumsRel_iff] at hxy hyz ⊢⟩
private lemma id_subset_boxUndefRumsRel : (SetRel.id : SetRel Bool Bool) ⊆ boxUndefRumsRel := by
  rintro ⟨x, y⟩ hxy; have hxeq : x = y := hxy; subst hxeq; exact isRefl_boxUndefRumsRel.refl x
private lemma satisfies_id_boxUndefRumsRel_iff (ψ : IRIFormula K) :
    ψ.Satisfies SetRel.id boxUndefRumsRel (fun _ ↦ Set.univ) false ↔
      ψ.Satisfies SetRel.id boxUndefRumsRel (fun _ ↦ {false}) false := by
  induction ψ with
  | var _ => simp
  | neg _ ih => rw [satisfies_neg, satisfies_neg, ih]
  | and _ _ ih₁ ih₂ => rw [satisfies_and, satisfies_and, ih₁, ih₂]
  | ign _ _ | rumsIgn _ _ => simp [satisfies_iff_mem_truthSet]

/-- For every $p \in K$, there exist a nonempty $\mathbf{S4}$ proper bi-frame in `Type w`, a state
$s$, and valuations $V_1, V_2$ agreeing at $s$ on all $\mathbf{IRI}$ formulas while separating
$\Box p$. -/
theorem exists_s4Proper_iri_equiv_box_var_sep (p : K) :
    ∃ (W : Type w) (_ : Nonempty W) (R Rb : SetRel W W)
        (_ : R.IsRefl) (_ : R.IsTrans) (_ : Rb.IsRefl) (_ : Rb.IsTrans) (V₁ V₂ : K → Set W) (s : W),
      R ⊆ Rb ∧ (∀ ψ : IRIFormula K, ψ.Satisfies R Rb V₁ s ↔ ψ.Satisfies R Rb V₂ s) ∧
        (IRIBoxFormula.var p).box.Satisfies R Rb V₁ s ∧
        ¬ (IRIBoxFormula.var p).box.Satisfies R Rb V₂ s := by
  let e : ULift.{w} Bool ≃ Bool := Equiv.ulift
  let _ : (SetRel.id : SetRel Bool Bool).IsRefl := ⟨fun _ ↦ rfl⟩
  let _ : (SetRel.id : SetRel Bool Bool).IsTrans := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  let _ : boxUndefRumsRel.IsRefl := isRefl_boxUndefRumsRel
  let _ : boxUndefRumsRel.IsTrans := isTrans_boxUndefRumsRel
  let V₁ : K → Set Bool := fun _ ↦ Set.univ
  let V₂ : K → Set Bool := fun _ ↦ {false}
  refine ⟨ULift.{w} Bool, inferInstance, relComap e (SetRel.id : SetRel Bool Bool),
    relComap e boxUndefRumsRel, inferInstance, inferInstance, inferInstance, inferInstance,
    comapVal e V₁, comapVal e V₂, ULift.up false,
    relComap_mono e id_subset_boxUndefRumsRel, fun ψ ↦ ?_, ?_, ?_⟩
  · rw [satisfies_equiv_iff, satisfies_equiv_iff]; exact satisfies_id_boxUndefRumsRel_iff ψ
  · rw [IRIBoxFormula.satisfies_equiv_iff, IRIBoxFormula.satisfies_box]; intro b _; simp [V₁]
  · rw [IRIBoxFormula.satisfies_equiv_iff, IRIBoxFormula.satisfies_box]
    intro h; have htrue := h true (mem_boxUndefRumsRel_iff.mpr (Or.inl rfl)); simp [V₂] at htrue

/-- Pointwise undefinability of $\Box p$ in $\mathbf{IRI}$ over $\mathbf{S4}$ proper bi-frames in
`Type w` for any $p \in K$. -/
theorem not_exists_validOverS4ProperBiFrames_box_var_iff (p : K) :
    ¬ ∃ ψ : IRIFormula K, IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w}
        ((IRIBoxFormula.var p).box.iff ψ.toIRIBoxFormula) := by
  rintro ⟨ψ, hψ⟩
  obtain ⟨W, _, R, Rb, _, _, _, _, V₁, V₂, s, hsub, hiri, hbox₁, hbox₂⟩ :=
    exists_s4Proper_iri_equiv_box_var_sep.{u, w} p
  have hv := IRIBoxFormula.validOverS4ProperBiFrames_iff.mp hψ W R Rb hsub
  have h₁ := satisfies_toIRIBoxFormula_iff.mp ((IRIBoxFormula.satisfies_iff.mp (hv V₁ s)).mp hbox₁)
  exact hbox₂ ((IRIBoxFormula.satisfies_iff.mp (hv V₂ s)).mpr
    (satisfies_toIRIBoxFormula_iff.mpr ((hiri ψ).mp h₁)))

/-- When $K$ is nonempty, $\Box$ is undefinable in $\mathbf{IRI}$ over $\mathbf{S4}$ proper
bi-frames in `Type w`. -/
theorem not_isBoxDefinableOverS4Proper [Nonempty K] : ¬ IsBoxDefinableOverS4Proper.{u, w} K :=
  let ⟨p⟩ := ‹Nonempty K›
  fun ⟨D, hD⟩ ↦ not_exists_validOverS4ProperBiFrames_box_var_iff p ⟨D (.var p), hD (.var p)⟩

/-- On any bi-frame with $R$ reflexive and transitive,
$\mathit{I}\mathit{I}\varphi \to \mathit{I}\mathit{I}\mathit{I}\varphi$ holds. -/
theorem validOnBiFrame_ign_ign_imp_ign_ign_ign_of_isRefl_of_isTrans (R Rb : SetRel W W) [R.IsRefl]
    [R.IsTrans] (φ : IRIFormula K) : (φ.ign.ign.imp φ.ign.ign.ign).ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s
  rw [satisfies_imp, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet]
  simp only [truthSet_ign, SetRel.contingent_contingent_contingent_eq_of_isRefl_of_isTrans]
  exact id

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`,
$\mathit{I}\mathit{I}\varphi \to \mathit{I}\mathit{I}\mathit{I}\varphi$ holds (using only
reflexivity and transitivity of $R$). -/
theorem validOverS4ProperBiFrames_ign_ign_imp_ign_ign_ign (φ : IRIFormula K) :
    ValidOverS4ProperBiFrames.{u, w} (φ.ign.ign.imp φ.ign.ign.ign) :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ R Rb _ _ _ _ _ ↦
    validOnBiFrame_ign_ign_imp_ign_ign_ign_of_isRefl_of_isTrans R Rb φ

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`,
$\mathit{I}\mathit{I}\varphi \to \mathit{I}\varphi$ holds (using only transitivity of $R$). -/
theorem validOverS4ProperBiFrames_ign_ign_imp_ign (φ : IRIFormula K) :
    ValidOverS4ProperBiFrames.{u, w} (φ.ign.ign.imp φ.ign) :=
  validOverS4ProperBiFrames_iff.mpr fun _ _ R Rb _ _ _ _ _ ↦
    validOnBiFrame_ign_ign_imp_ign_of_isTrans R Rb φ

/-- On any bi-frame with $R$ reflexive and transitive, $\mathit{I}^m\varphi \leftrightarrow
\mathit{I}^n\varphi$ holds for all $m, n > 1$. -/
theorem validOnBiFrame_ignIter_iff_of_isRefl_of_isTrans (R Rb : SetRel W W) [R.IsRefl] [R.IsTrans]
    {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (φ : IRIFormula K) :
    ((ignIter m φ).iff (ignIter n φ)).ValidOnBiFrame R Rb := by
  rw [validOnBiFrame_iff]; intro V s
  rw [satisfies_iff, satisfies_ignIter, satisfies_ignIter,
    SetRel.iterate_contingent_eq_of_isRefl_of_isTrans hm hn]

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\mathit{I}^m\varphi \leftrightarrow
\mathit{I}^n\varphi$ holds for all $m, n > 1$, derived via the upward step
$\mathit{I}\mathit{I}\psi \to \mathit{I}\mathit{I}\mathit{I}\psi$ ($m \le n$) and the downward step
$\mathit{I}\mathit{I}\psi \to \mathit{I}\psi$ ($m > n$). -/
theorem validOverS4ProperBiFrames_ignIter_iff {m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (φ : IRIFormula K) : ValidOverS4ProperBiFrames.{u, w} ((ignIter m φ).iff (ignIter n φ)) := by
  have hstep_up : ∀ {k : ℕ}, 1 < k →
      ValidOverS4ProperBiFrames.{u, w} ((ignIter k φ).imp (ignIter (k + 1) φ)) := by
    intro k hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    simpa only [ignIter_succ] using
      validOverS4ProperBiFrames_ign_ign_imp_ign_ign_ign.{u, w} (ignIter r φ)
  have hstep_down : ∀ {k : ℕ}, 1 < k →
      ValidOverS4ProperBiFrames.{u, w} ((ignIter (k + 1) φ).imp (ignIter k φ)) := by
    intro k hk
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    simpa only [ignIter_succ] using
      validOverS4ProperBiFrames_ign_ign_imp_ign.{u, w} (ignIter (r + 1) φ)
  have hmono : ∀ {a b : ℕ}, 1 < a → 1 < b →
      ValidOverS4ProperBiFrames.{u, w} ((ignIter a φ).imp (ignIter b φ)) := by
    intro a b ha hb
    rcases le_total a b with hab | hba
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab hb
      induction d with
      | zero =>
        exact validOverS4ProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ _ _ _ _ ↦ satisfies_imp.mpr id
      | succ d ih =>
        have h2 := hstep_up (k := a + d) (by omega)
        exact validOverS4ProperBiFrames_iff.mpr fun W _ R Rb _ _ _ _ hsub V s ↦
          satisfies_imp.mpr fun hs ↦
            satisfies_imp.mp (validOverS4ProperBiFrames_iff.mp h2 W R Rb hsub V s)
              (satisfies_imp.mp (validOverS4ProperBiFrames_iff.mp ih W R Rb hsub V s) hs)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      clear hba ha
      induction d with
      | zero =>
        exact validOverS4ProperBiFrames_iff.mpr fun _ _ _ _ _ _ _ _ _ _ _ ↦ satisfies_imp.mpr id
      | succ d ih =>
        have h1 := hstep_down (k := b + d) (by omega)
        exact validOverS4ProperBiFrames_iff.mpr fun W _ R Rb _ _ _ _ hsub V s ↦
          satisfies_imp.mpr fun hs ↦
            satisfies_imp.mp (validOverS4ProperBiFrames_iff.mp ih W R Rb hsub V s)
              (satisfies_imp.mp (validOverS4ProperBiFrames_iff.mp h1 W R Rb hsub V s) hs)
  have hmn := hmono hm hn
  have hnm := hmono hn hm
  exact validOverS4ProperBiFrames_iff.mpr fun W _ R Rb _ _ _ _ hsub V s ↦
    satisfies_iff.mpr
      ⟨satisfies_imp.mp (validOverS4ProperBiFrames_iff.mp hmn W R Rb hsub V s),
       satisfies_imp.mp (validOverS4ProperBiFrames_iff.mp hnm W R Rb hsub V s)⟩

/-- Frame validity of $\neg\Box\mathit{I}(\mathit{I}\varphi_1 \land \cdots \land
\mathit{I}\varphi_n)$ in $\mathbf{IRI}$ ($n > 0$, $R \subseteq R^\bullet$, $R^\bullet$ reflexive,
$R$ transitive). -/
theorem validOnBiFrame_neg_box_ign_conjFin_ign_of_s4Proper {R Rb : SetRel W W} [Rb.IsRefl]
    [R.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIFormula K) :
    ((conjFin hn fun i ↦ (φ i).ign).ign).toIRIBoxFormula.box.neg.ValidOnBiFrame R Rb := by
  simpa using IRIBoxFormula.validOnBiFrame_neg_box_ign_conjFin_ign_of_s4Proper h hn
    fun i ↦ (φ i).toIRIBoxFormula

/-- Frame validity of $\neg\Box\mathit{I}(\mathit{I}\varphi_1 \lor \cdots \lor
\mathit{I}\varphi_n)$ in $\mathbf{IRI}$ ($n > 0$, $R \subseteq R^\bullet$, $R^\bullet$ reflexive,
$R$ transitive). -/
theorem validOnBiFrame_neg_box_ign_disjFin_ign_of_s4Proper {R Rb : SetRel W W} [Rb.IsRefl]
    [R.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIFormula K) :
    ((disjFin hn fun i ↦ (φ i).ign).ign).toIRIBoxFormula.box.neg.ValidOnBiFrame R Rb := by
  simpa using IRIBoxFormula.validOnBiFrame_neg_box_ign_disjFin_ign_of_s4Proper h hn
    fun i ↦ (φ i).toIRIBoxFormula

/-- Frame validity of $\neg\Box(\mathit{I}\mathit{I}\varphi_1 \land \cdots \land
\mathit{I}\mathit{I}\varphi_n)$ in $\mathbf{IRI}$ ($n > 0$, $R \subseteq R^\bullet$, $R^\bullet$
reflexive, $R$ transitive). -/
theorem validOnBiFrame_neg_box_conjFin_ign_ign_of_s4Proper {R Rb : SetRel W W} [Rb.IsRefl]
    [R.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIFormula K) :
    (conjFin hn fun i ↦ (φ i).ign.ign).toIRIBoxFormula.box.neg.ValidOnBiFrame R Rb := by
  simpa using IRIBoxFormula.validOnBiFrame_neg_box_conjFin_ign_ign_of_s4Proper h hn
    fun i ↦ (φ i).toIRIBoxFormula

/-- Frame validity of $\neg\Box(\mathit{I}\mathit{I}\varphi_1 \lor \cdots \lor
\mathit{I}\mathit{I}\varphi_n)$ in $\mathbf{IRI}$ ($n > 0$, $R \subseteq R^\bullet$, $R$ transitive,
$R^\bullet$ reflexive and transitive). -/
theorem validOnBiFrame_neg_box_disjFin_ign_ign_of_s4Proper {R Rb : SetRel W W} [R.IsTrans]
    [Rb.IsRefl] [Rb.IsTrans] (h : R ⊆ Rb) {n : ℕ} (hn : 0 < n) (φ : Fin n → IRIFormula K) :
    (disjFin hn fun i ↦ (φ i).ign.ign).toIRIBoxFormula.box.neg.ValidOnBiFrame R Rb := by
  simpa using IRIBoxFormula.validOnBiFrame_neg_box_disjFin_ign_ign_of_s4Proper h hn
    fun i ↦ (φ i).toIRIBoxFormula

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}(\mathit{I}\varphi_1 \land
\cdots \land \mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}$. -/
theorem validOverS4ProperBiFrames_neg_box_ign_conjFin_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIFormula K) : IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w}
      ((conjFin hn fun i ↦ (φ i).ign).ign).toIRIBoxFormula.box.neg := by
  simpa using IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_conjFin_ign hn
    fun i ↦ (φ i).toIRIBoxFormula

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box\mathit{I}(\mathit{I}\varphi_1 \lor
\cdots \lor \mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}$. -/
theorem validOverS4ProperBiFrames_neg_box_ign_disjFin_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIFormula K) : IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w}
      ((disjFin hn fun i ↦ (φ i).ign).ign).toIRIBoxFormula.box.neg := by
  simpa using IRIBoxFormula.validOverS4ProperBiFrames_neg_box_ign_disjFin_ign hn
    fun i ↦ (φ i).toIRIBoxFormula

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box(\mathit{I}\mathit{I}\varphi_1 \land
\cdots \land \mathit{I}\mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}$. -/
theorem validOverS4ProperBiFrames_neg_box_conjFin_ign_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIFormula K) : IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w}
      (conjFin hn fun i ↦ (φ i).ign.ign).toIRIBoxFormula.box.neg := by
  simpa using IRIBoxFormula.validOverS4ProperBiFrames_neg_box_conjFin_ign_ign hn
    fun i ↦ (φ i).toIRIBoxFormula

/-- Over $\mathbf{S4}$ proper bi-frames in `Type w`, $\neg\Box(\mathit{I}\mathit{I}\varphi_1 \lor
\cdots \lor \mathit{I}\mathit{I}\varphi_n)$ holds ($n > 0$) in $\mathbf{IRI}$. -/
theorem validOverS4ProperBiFrames_neg_box_disjFin_ign_ign {n : ℕ} (hn : 0 < n)
    (φ : Fin n → IRIFormula K) : IRIBoxFormula.ValidOverS4ProperBiFrames.{u, w}
      (disjFin hn fun i ↦ (φ i).ign.ign).toIRIBoxFormula.box.neg := by
  simpa using IRIBoxFormula.validOverS4ProperBiFrames_neg_box_disjFin_ign_ign hn
    fun i ↦ (φ i).toIRIBoxFormula

private def jointS4Rel : SetRel (Fin 4) (Fin 4) :=
  {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 3)}
private def jointS4RumsRel : SetRel (Fin 4) (Fin 4) := jointS4Rel ∪ {(0, 3)}
private lemma isRefl_jointS4Rel : jointS4Rel.IsRefl :=
  ⟨fun x ↦ by revert x; simp [jointS4Rel, Fin.forall_fin_succ]⟩
private lemma isTrans_jointS4Rel : jointS4Rel.IsTrans :=
  ⟨fun x y z ↦ by revert x y z; simp [jointS4Rel, Fin.forall_fin_succ]⟩
private lemma isRefl_jointS4RumsRel : jointS4RumsRel.IsRefl :=
  ⟨fun x ↦ Set.mem_union_left _ (isRefl_jointS4Rel.refl x)⟩
private lemma isTrans_jointS4RumsRel : jointS4RumsRel.IsTrans :=
  ⟨fun x y z ↦ by revert x y z; simp [jointS4RumsRel, jointS4Rel, Fin.forall_fin_succ]⟩

/-- For every $p \in K$, there exist a finite nontrivial $\mathbf{S4}$ proper bi-model
$(W, R, R^\bullet, V)$ in `Type w` with strict inclusion $R \subsetneq R^\bullet$ and a state
$s \in W$ jointly satisfying $\mathit{I} p$, $\mathit{I}\mathit{I} p$, and $\mathit{I}^R p$. -/
theorem exists_s4Proper_strictSubset_satisfies_ign_ign_and_rumsIgn (p : K) :
    ∃ (W : Type w) (_ : Finite W) (_ : Nontrivial W) (R Rb : SetRel W W)
        (_ : R.IsRefl) (_ : R.IsTrans) (_ : Rb.IsRefl) (_ : Rb.IsTrans) (V : K → Set W) (s : W),
      R ⊆ Rb ∧ R ≠ Rb ∧ (var p).ign.Satisfies R Rb V s ∧
        (var p).ign.ign.Satisfies R Rb V s ∧ (var p).rumsIgn.Satisfies R Rb V s := by
  let e : ULift.{w} (Fin 4) ≃ Fin 4 := Equiv.ulift
  let _ : jointS4Rel.IsRefl := isRefl_jointS4Rel
  let _ : jointS4Rel.IsTrans := isTrans_jointS4Rel
  let _ : jointS4RumsRel.IsRefl := isRefl_jointS4RumsRel
  let _ : jointS4RumsRel.IsTrans := isTrans_jointS4RumsRel
  let V₀ : K → Set (Fin 4) := fun _ ↦ {1}
  have hign0 : (var p).ign.Satisfies jointS4Rel jointS4RumsRel V₀ 0 :=
    satisfies_ign.mpr ⟨⟨1, by simp [jointS4Rel], by simp [V₀]⟩,
      ⟨2, by simp [jointS4Rel], by simp [V₀]⟩⟩
  have hign1 : (var p).ign.Satisfies jointS4Rel jointS4RumsRel V₀ 1 :=
    satisfies_ign.mpr ⟨⟨1, by simp [jointS4Rel], by simp [V₀]⟩,
      ⟨2, by simp [jointS4Rel], by simp [V₀]⟩⟩
  have hnign2 : ¬ (var p).ign.Satisfies jointS4Rel jointS4RumsRel V₀ 2 := by
    rintro ⟨⟨t, h2t, ht⟩, _⟩; have ht2 : t = 2 := by simpa [jointS4Rel] using h2t
    subst ht2; simp [V₀] at ht
  have hign2_0 : (var p).ign.ign.Satisfies jointS4Rel jointS4RumsRel V₀ 0 :=
    satisfies_ign.mpr ⟨⟨1, by simp [jointS4Rel], hign1⟩, ⟨2, by simp [jointS4Rel], hnign2⟩⟩
  have hrums0 : (var p).rumsIgn.Satisfies jointS4Rel jointS4RumsRel V₀ 0 :=
    satisfies_rumsIgn.mpr ⟨hign0, 2, Set.mem_union_left _ (by simp [jointS4Rel]), hnign2⟩
  refine ⟨ULift.{w} (Fin 4), inferInstance, ⟨⟨ULift.up 0, ULift.up 1, by decide⟩⟩,
    relComap e jointS4Rel, relComap e jointS4RumsRel, inferInstance, inferInstance, inferInstance,
    inferInstance, comapVal e V₀, ULift.up 0, relComap_mono e Set.subset_union_left, ?_,
    (satisfies_equiv_iff e _ _ _ _ _).mpr hign0, (satisfies_equiv_iff e _ _ _ _ _).mpr hign2_0,
    (satisfies_equiv_iff e _ _ _ _ _).mpr hrums0⟩
  intro heq
  have hmem : (ULift.up (0 : Fin 4), ULift.up (3 : Fin 4)) ∈ relComap e jointS4RumsRel :=
    mem_relComap_iff.mpr (Set.mem_union_right _ (by simp [e]))
  rw [← heq, mem_relComap_iff] at hmem; simp [jointS4Rel, e] at hmem

end IRIFormula
end UnboxabilityAndBoxUndefinability

end Papers.arxiv_2507_17776
