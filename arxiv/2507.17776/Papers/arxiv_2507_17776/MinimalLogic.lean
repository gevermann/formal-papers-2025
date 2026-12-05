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

public import Papers.arxiv_2507_17776.Defs
public import PaperLib.Logic.Propositional.Basic

/-!
# Minimal Logic of Rumsfeld Ignorance, Soundness, and Strong Completeness

Section 3 of Jie Fan, *Axiomatizing Rumsfeld Ignorance* (`arXiv:2507.17776v1`): the minimal Hilbert
system $\mathbb{IRIK}$ in `namespace Papers.arxiv_2507_17776`, soundness over proper bi-frames,
the lexicographic $(\mathit{I}^R\text{-depth}, \text{size})$ order $<^S_d$, the canonical
bi-model, Lindenbaum's Lemma, the Truth Lemma, and strong completeness over proper bi-frames,
parameterized over an extra axiom set $\Lambda$ ($\Lambda = \emptyset$ recovers $\mathbb{IRIK}$).
All results are proved under standard Lean axioms.

## Main declarations

- `IRIFormula.evalProp`, `IRIFormula.IsPropTautology`, `IRIFormula.propSubst`,
  `IRIFormula.toPropFormula`, `IRIFormula.evalProp_propSubst`,
  `IRIFormula.isPropTautology_iff_exists_propFormula`, `IRIFormula.IsPropTautology.satisfies`.
- `IRIFormula.TheoremOf`, `IRIFormula.TheoremOf.rMIX_zero`, `IRIFormula.TheoremOf.rMIX_pos`,
  `IRIFormula.Proves`, `IRIFormula.proves_insert_iff_proves_imp`,
  `IRIFormula.proves_iff_exists_finset_subset`,
  `IRIFormula.Proves.exists_fin_theoremOf_conjFinOr_imp`.
- `IRIFormula.IsConsistent`, `IRIFormula.IsMaximalConsistent`,
  `IRIFormula.exists_isMaximalConsistent_superset`, `IRIFormula.IRIKDerivable`,
  `IRIFormula.IRIKProves`, `IRIFormula.IsIRIKConsistent`, `IRIFormula.IsIRIKMaximalConsistent`.
- `IRIFormula.TheoremOf.validInBiModel`, `IRIFormula.Proves.satisfies_of_satisfiesSet`,
  `IRIFormula.IRIKDerivable.validOverProperBiFrames`,
  `IRIFormula.IRIKProves.entailsOverProperBiFrames`, `IRIFormula.isIRIKConsistent_empty`,
  `IRIFormula.not_irikDerivable_var`.
- `IRIFormula.formulaSize`, `IRIFormula.rumsDepth`, `IRIFormula.LtDepthSize`,
  `IRIFormula.instIsStrictOrderLtDepthSize`, `IRIFormula.wellFounded_ltDepthSize`.
- `IRIFormula.CanonicalWorld`, `IRIFormula.canonicalRel`, `IRIFormula.canonicalRumsRel`,
  `IRIFormula.canonicalVal`, `IRIFormula.canonicalRel_subset_canonicalRumsRel`,
  `IRIFormula.instIsReflCanonicalRumsRel`, `IRIFormula.exists_canonicalRel_of_ign_mem`,
  `IRIFormula.ign_mem_of_canonicalRel_witnesses`, `IRIFormula.satisfies_rumsIgn_canonical_iff`,
  `IRIFormula.satisfies_canonical_irik_iff`, `IRIFormula.irikProves_iff_entailsOverProperBiFrames`,
  `IRIFormula.irikProves_iff_entailsOverProperBiFrames_ulift`,
  `IRIFormula.irikDerivable_iff_validOverProperBiFrames`.

## Source correspondence

- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{def.minimallogic}`,
  lines 484–519): `IRIFormula.evalProp`, `IRIFormula.IsPropTautology`, `IRIFormula.propSubst`,
  `IRIFormula.toPropFormula`, `IRIFormula.evalProp_propSubst`,
  `IRIFormula.isPropTautology_iff_exists_propFormula`, `IRIFormula.TheoremOf`,
  `IRIFormula.TheoremOf.rMIX_zero`, `IRIFormula.TheoremOf.rMIX_pos`, `IRIFormula.Proves`,
  `IRIFormula.proves_empty_iff_theoremOf`, `IRIFormula.proves_insert_iff_proves_imp`,
  `IRIFormula.proves_iff_exists_finset_subset`, `IRIFormula.IsConsistent`,
  `IRIFormula.IsMaximalConsistent`, `IRIFormula.IRIKDerivable`, `IRIFormula.IRIKProves`,
  `IRIFormula.IsIRIKConsistent`, `IRIFormula.IsIRIKMaximalConsistent`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{prop.soundness-k}`,
  lines 564–569): `IRIFormula.IsPropTautology.satisfies`, `IRIFormula.TheoremOf.validInBiModel`,
  `IRIFormula.Proves.satisfies_of_satisfiesSet`, `IRIFormula.isConsistent_empty_of_validOnPUnit`,
  `IRIFormula.IRIKDerivable.validOverProperBiFrames`,
  `IRIFormula.IRIKProves.entailsOverProperBiFrames`, `IRIFormula.isIRIKConsistent_empty`,
  `IRIFormula.not_irikDerivable_var`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (size, $\mathit{I}^R$-depth,
  $<^S_d$, lines 601–650): `IRIFormula.formulaSize`,
  `IRIFormula.formulaSize_pos`, `IRIFormula.rumsDepth`, `IRIFormula.LtDepthSize`,
  `IRIFormula.instIsStrictOrderLtDepthSize`, `IRIFormula.wellFounded_ltDepthSize`,
  `IRIFormula.ltDepthSize_neg`, `IRIFormula.ltDepthSize_and_left`,
  `IRIFormula.ltDepthSize_and_right`, `IRIFormula.ltDepthSize_ign`,
  `IRIFormula.ltDepthSize_ign_rumsIgn`.
- `Axiomatizing_Rumsfeld_Ignorance.tex` (`\label{def.cm}`,
  lines 701–725): `IRIFormula.CanonicalWorld`, `IRIFormula.canonicalRel`,
  `IRIFormula.canonicalRumsRel`, `IRIFormula.canonicalVal`,
  `IRIFormula.canonicalRel_subset_canonicalRumsRel`,
  `IRIFormula.canonicalRel_subset_canonicalRumsRel_irik`, `IRIFormula.instIsReflCanonicalRumsRel`,
  `IRIFormula.exists_isMaximalConsistent_superset`,
  `IRIFormula.exists_isIRIKMaximalConsistent_superset`.
- `Axiomatizing_Rumsfeld_Ignorance.tex`
  (`\label{lem.truthlemma-k}`, lines 727–776):
  `IRIFormula.exists_canonicalRel_of_ign_mem`, `IRIFormula.ign_mem_of_canonicalRel_witnesses`,
  `IRIFormula.satisfies_rumsIgn_canonical_iff`, `IRIFormula.satisfies_canonical_iff`,
  `IRIFormula.satisfies_canonical_irik_iff`, `IRIFormula.instNonemptyIRIKCanonicalWorld`,
  `IRIFormula.irikProves_iff_entailsOverProperBiFrames`,
  `IRIFormula.irikProves_iff_entailsOverProperBiFrames_ulift`,
  `IRIFormula.irikDerivable_iff_validOverProperBiFrames`,
  `IRIFormula.irikDerivable_iff_validOverProperBiFrames_ulift`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_17776

namespace IRIFormula

section PropositionalTautologies
/- Explicit universe variables keep `K : Type u` and `W : Type w` independent. -/
universe u w
variable {K : Type u} {W : Type w}

/-- Propositional Boolean valuation of an $\mathbf{IRI}$ formula under `v : IRIFormula K → Bool`,
treating atomic variables and modal subformulas as atoms and interpreting $\neg$, $\land$
truth-functionally. -/
@[expose] def evalProp (v : IRIFormula K → Bool) : IRIFormula K → Bool
  | .var k => v (.var k) | .neg φ => !(φ.evalProp v) | .and φ ψ => φ.evalProp v && ψ.evalProp v
  | .ign φ => v (.ign φ) | .rumsIgn φ => v (.rumsIgn φ)

section EvalPropAPI
variable (v : IRIFormula K → Bool)

lemma evalProp_def (φ : IRIFormula K) :
    φ.evalProp v = match φ with
      | .var k => v (.var k) | .neg ψ => !(ψ.evalProp v) | .and ψ χ => ψ.evalProp v && χ.evalProp v
      | .ign ψ => v (.ign ψ) | .rumsIgn ψ => v (.rumsIgn ψ) := by cases φ <;> rfl
@[simp, grind =] theorem evalProp_var (k : K) : (var k).evalProp v = v (.var k) := rfl
@[simp, grind =] theorem evalProp_neg (φ : IRIFormula K) : φ.neg.evalProp v = !(φ.evalProp v) := rfl
@[simp, grind =] theorem evalProp_and (φ ψ : IRIFormula K) :
    (φ.and ψ).evalProp v = (φ.evalProp v && ψ.evalProp v) := rfl
@[simp, grind =] theorem evalProp_ign (φ : IRIFormula K) : φ.ign.evalProp v = v (.ign φ) := rfl
@[simp, grind =] theorem evalProp_rumsIgn (φ : IRIFormula K) :
    φ.rumsIgn.evalProp v = v (.rumsIgn φ) := rfl
@[simp, grind =] theorem evalProp_or (φ ψ : IRIFormula K) :
    (φ.or ψ).evalProp v = (φ.evalProp v || ψ.evalProp v) := by
  rw [or_def, evalProp_neg, evalProp_and, evalProp_neg, evalProp_neg]
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
@[simp, grind =] theorem evalProp_imp (φ ψ : IRIFormula K) :
    (φ.imp ψ).evalProp v = (!(φ.evalProp v) || ψ.evalProp v) := by
  rw [imp_def, evalProp_neg, evalProp_and, evalProp_neg]
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
@[simp, grind =] theorem evalProp_iff (φ ψ : IRIFormula K) :
    (φ.iff ψ).evalProp v = (φ.evalProp v == ψ.evalProp v) := by
  rw [iff_def, evalProp_and, evalProp_imp, evalProp_imp]
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
@[simp, grind =] theorem evalProp_kw (φ : IRIFormula K) : φ.kw.evalProp v = !(v (.ign φ)) := by
  rw [kw_def, evalProp_neg, evalProp_ign]

/-- Propositional implication evaluates to `true` iff truth of $\varphi$ implies truth of $\psi$. -/
theorem evalProp_imp_eq_true_iff (φ ψ : IRIFormula K) :
    (φ.imp ψ).evalProp v = true ↔ (φ.evalProp v = true → ψ.evalProp v = true) := by
  rw [evalProp_imp]; cases φ.evalProp v <;> cases ψ.evalProp v <;> simp

/-- Propositional biconditional evaluates to `true` iff both sides have equal Boolean values. -/
theorem evalProp_iff_eq_true_iff (φ ψ : IRIFormula K) :
    (φ.iff ψ).evalProp v = true ↔ φ.evalProp v = ψ.evalProp v := by
  rw [evalProp_iff]; cases φ.evalProp v <;> cases ψ.evalProp v <;> simp

end EvalPropAPI

/-- An $\mathbf{IRI}$ formula $\varphi$ is a propositional tautology instance (`TAUT`) if it
evaluates to `true` under every Boolean valuation `v : IRIFormula K → Bool`. -/
@[expose] def IsPropTautology (φ : IRIFormula K) : Prop :=
  ∀ v : IRIFormula K → Bool, φ.evalProp v = true
lemma isPropTautology_def (φ : IRIFormula K) :
    φ.IsPropTautology = ∀ v : IRIFormula K → Bool, φ.evalProp v = true := rfl
@[simp, grind =] theorem isPropTautology_iff {φ : IRIFormula K} :
    φ.IsPropTautology ↔ ∀ v : IRIFormula K → Bool, φ.evalProp v = true := Iff.rfl

/-- Every propositional tautology instance holds at every state of every bi-model. -/
theorem IsPropTautology.satisfies {R Rb : SetRel W W} {V : K → Set W} {s : W}
    {φ : IRIFormula K} (h : φ.IsPropTautology) : φ.Satisfies R Rb V s := by
  classical
  let v : IRIFormula K → Bool := fun ψ ↦ decide (ψ.Satisfies R Rb V s)
  have heval : ∀ ψ : IRIFormula K, ψ.evalProp v = decide (ψ.Satisfies R Rb V s) := fun ψ ↦ by
    induction ψ with
    | var _ | ign _ | rumsIgn _ => rfl
    | neg χ ih =>
      rw [evalProp_neg, ih, satisfies_neg]; by_cases hχ : χ.Satisfies R Rb V s <;> simp [hχ]
    | and χ₁ χ₂ ih₁ ih₂ =>
      rw [evalProp_and, ih₁, ih₂, satisfies_and]
      by_cases h₁ : χ₁.Satisfies R Rb V s <;> by_cases h₂ : χ₂.Satisfies R Rb V s <;> simp [h₁, h₂]
  exact of_decide_eq_true ((heval φ).symm.trans (h v))

/-- Every propositional tautology instance is valid in every bi-model. -/
theorem IsPropTautology.validInBiModel {R Rb : SetRel W W} {V : K → Set W}
    {φ : IRIFormula K} (h : φ.IsPropTautology) : φ.ValidInBiModel R Rb V := fun _ ↦ h.satisfies

/-- Syntactic substitution of $\mathbf{IRI}$ formulas for atoms in a classical propositional
formula `PropositionalLogic.PropFormula α`, using `d` to interpret $\top$ and $\bot$. -/
@[expose] def propSubst {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K) :
    PropositionalLogic.PropFormula α → IRIFormula K
  | .var a => σ a
  | .top => (d.and d.neg).neg
  | .bot => d.and d.neg
  | .neg f => (propSubst d σ f).neg
  | .and f g => (propSubst d σ f).and (propSubst d σ g)
  | .or f g => (propSubst d σ f).or (propSubst d σ g)

lemma propSubst_def {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K)
    (f : PropositionalLogic.PropFormula α) :
    propSubst d σ f = match f with
      | .var a => σ a | .top => (d.and d.neg).neg | .bot => d.and d.neg
      | .neg g => (propSubst d σ g).neg
      | .and g h => (propSubst d σ g).and (propSubst d σ h)
      | .or g h => (propSubst d σ g).or (propSubst d σ h) := by cases f <;> rfl
@[simp, grind =] theorem propSubst_var {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K)
    (a : α) : propSubst d σ (.var a) = σ a := rfl
@[simp, grind =] theorem propSubst_top {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K) :
    propSubst d σ .top = (d.and d.neg).neg := rfl
@[simp, grind =] theorem propSubst_bot {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K) :
    propSubst d σ .bot = d.and d.neg := rfl
@[simp, grind =] theorem propSubst_neg {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K)
    (f : PropositionalLogic.PropFormula α) : propSubst d σ (.neg f) = (propSubst d σ f).neg := rfl
@[simp, grind =] theorem propSubst_and {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K)
    (f g : PropositionalLogic.PropFormula α) :
    propSubst d σ (.and f g) = (propSubst d σ f).and (propSubst d σ g) := rfl
@[simp, grind =] theorem propSubst_or {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K)
    (f g : PropositionalLogic.PropFormula α) :
    propSubst d σ (.or f g) = (propSubst d σ f).or (propSubst d σ g) := rfl

/-- Evaluating `propSubst d σ f` under `evalProp v` agrees with `PropositionalLogic.eval` on
`a ↦ (σ a).evalProp v`. -/
theorem evalProp_propSubst {α : Type*} (d : IRIFormula K) (σ : α → IRIFormula K)
    (v : IRIFormula K → Bool) (f : PropositionalLogic.PropFormula α) :
    (propSubst d σ f).evalProp v = PropositionalLogic.eval (fun a ↦ (σ a).evalProp v) f := by
  induction f with
  | var _ => rfl
  | top =>
    simp only [propSubst_top, evalProp_neg, evalProp_and, PropositionalLogic.eval_top]
    cases d.evalProp v <;> rfl
  | bot =>
    simp only [propSubst_bot, evalProp_and, evalProp_neg, PropositionalLogic.eval_bot]
    cases d.evalProp v <;> rfl
  | neg _ ih => rw [propSubst_neg, evalProp_neg, PropositionalLogic.eval_neg, ih]
  | and _ _ ih₁ ih₂ => rw [propSubst_and, evalProp_and, PropositionalLogic.eval_and, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => rw [propSubst_or, evalProp_or, PropositionalLogic.eval_or, ih₁, ih₂]

/-- Canonical propositional skeleton `toPropFormula` of an $\mathbf{IRI}$ formula, treating atomic
variables and modal subformulas as propositional atoms. -/
@[expose] def toPropFormula : IRIFormula K → PropositionalLogic.PropFormula (IRIFormula K)
  | .var k => .var (.var k) | .neg φ => .neg φ.toPropFormula
  | .and φ ψ => .and φ.toPropFormula ψ.toPropFormula
  | .ign φ => .var (.ign φ) | .rumsIgn φ => .var (.rumsIgn φ)

lemma toPropFormula_def (φ : IRIFormula K) :
    φ.toPropFormula = match φ with
      | .var k => .var (.var k) | .neg ψ => .neg ψ.toPropFormula
      | .and ψ χ => .and ψ.toPropFormula χ.toPropFormula
      | .ign ψ => .var (.ign ψ) | .rumsIgn ψ => .var (.rumsIgn ψ) := by cases φ <;> rfl
@[simp, grind =] theorem toPropFormula_var (k : K) : (var k).toPropFormula = .var (.var k) := rfl
@[simp, grind =] theorem toPropFormula_neg (φ : IRIFormula K) :
    φ.neg.toPropFormula = .neg φ.toPropFormula := rfl
@[simp, grind =] theorem toPropFormula_and (φ ψ : IRIFormula K) :
    (φ.and ψ).toPropFormula = .and φ.toPropFormula ψ.toPropFormula := rfl
@[simp, grind =] theorem toPropFormula_ign (φ : IRIFormula K) :
    φ.ign.toPropFormula = .var (.ign φ) := rfl
@[simp, grind =] theorem toPropFormula_rumsIgn (φ : IRIFormula K) :
    φ.rumsIgn.toPropFormula = .var (.rumsIgn φ) := rfl

private lemma propSubst_id_toPropFormula (d φ : IRIFormula K) :
    propSubst d id φ.toPropFormula = φ := by
  induction φ <;> simp [*]
private lemma eval_toPropFormula (v : IRIFormula K → Bool) (φ : IRIFormula K) :
    PropositionalLogic.eval v φ.toPropFormula = φ.evalProp v := by
  induction φ <;> simp [*]

/-- An $\mathbf{IRI}$ formula satisfies `IsPropTautology` iff it is a substitution instance
`propSubst d σ f` of a classical propositional tautology `f : PropositionalLogic.PropFormula α`. -/
theorem isPropTautology_iff_exists_propFormula {φ : IRIFormula K} :
    φ.IsPropTautology ↔
      ∃ (α : Type u) (f : PropositionalLogic.PropFormula α) (d : IRIFormula K)
        (σ : α → IRIFormula K), PropositionalLogic.IsTautology f ∧ propSubst d σ f = φ := by
  refine ⟨fun h ↦ ⟨IRIFormula K, φ.toPropFormula, φ, id, ?_,
    propSubst_id_toPropFormula φ φ⟩, ?_⟩
  · rw [PropositionalLogic.isTautology_iff]; intro u; rw [eval_toPropFormula]; exact h u
  · rintro ⟨α, f, d, σ, hf, rfl⟩ v
    rw [evalProp_propSubst]; exact PropositionalLogic.isTautology_iff.mp hf _

end PropositionalTautologies

section ProofSystemAndLindenbaum
/- Explicit universe variable `u` keeps `K : Type u` polymorphic. -/
universe u
variable {K : Type u}

/-- Theorems of the Hilbert proof system extending $\mathbb{IRIK}$ by an arbitrary set $\Lambda$ of
additional axiom formulas ($\Lambda = \emptyset$ recovers $\mathbb{IRIK}$). -/
inductive TheoremOf (Λ : Set (IRIFormula K)) : IRIFormula K → Prop
  /-- Propositional tautology instances (`TAUT`). -/
  | taut {φ : IRIFormula K} (h : φ.IsPropTautology) : TheoremOf Λ φ
  /-- Additional axioms from $\Lambda$. -/
  | extra {φ : IRIFormula K} (h : φ ∈ Λ) : TheoremOf Λ φ
  /-- Complement symmetry of first-order ignorance (`I-Equ`). -/
  | ignEqu (φ : IRIFormula K) : TheoremOf Λ (φ.ign.iff φ.neg.ign)
  /-- Complement symmetry of Rumsfeld ignorance (`IR-Equ`). -/
  | rumsIgnEqu (φ : IRIFormula K) : TheoremOf Λ (φ.rumsIgn.iff φ.neg.rumsIgn)
  /-- Conjunction subadditivity of first-order ignorance (`I-Con`). -/
  | ignCon (φ ψ : IRIFormula K) : TheoremOf Λ ((φ.and ψ).ign.imp (φ.ign.or ψ.ign))
  /-- Kuhn's disjunction axiom for first-order ignorance (`I-Dis`). -/
  | ignDis (φ ψ χ : IRIFormula K) : TheoremOf Λ (((φ.or ψ).ign.and (φ.neg.or χ).ign).imp φ.ign)
  /-- Rumsfeld ignorance implies first-order ignorance (`RI-I`). -/
  | rumsIgnImpIgn (φ : IRIFormula K) : TheoremOf Λ (φ.rumsIgn.imp φ.ign)
  /-- Proper bi-frame interaction axiom (`MIX`). -/
  | mix (φ χ : IRIFormula K) : TheoremOf Λ ((φ.ign.and (φ.ign.or χ).ign).imp φ.rumsIgn)
  /-- Modus ponens (`MP`). -/
  | mp {φ ψ : IRIFormula K} : TheoremOf Λ (φ.imp ψ) → TheoremOf Λ φ → TheoremOf Λ ψ
  /-- Non-ignorance of theorems (`R-NI`). -/
  | rNI {φ : IRIFormula K} : TheoremOf Λ φ → TheoremOf Λ φ.ign.neg
  /-- Replacement of provable equivalents under $\mathit{I}$ (`RE-I`). -/
  | reI {φ ψ : IRIFormula K} : TheoremOf Λ (φ.iff ψ) → TheoremOf Λ (φ.ign.iff ψ.ign)
  /-- Replacement of provable equivalents under $\mathit{I}^R$ (`RE-RI`). -/
  | reRI {φ ψ : IRIFormula K} : TheoremOf Λ (φ.iff ψ) → TheoremOf Λ (φ.rumsIgn.iff ψ.rumsIgn)
  /-- Multi-premise Rumsfeld interaction rule (`R-MIX`, $n \in \mathbb{N}$). -/
  | rMIX {n : ℕ} (χ : Fin n → IRIFormula K) (φ : IRIFormula K) :
      TheoremOf Λ ((conjFinOr (φ.and φ.neg).neg (fun i ↦ (χ i).ign)).imp φ.ign) →
      TheoremOf Λ
        ((conjFinOr (φ.and φ.neg).neg (fun i ↦ (χ i).rumsIgn.neg.and (χ i).ign)).imp
          φ.rumsIgn.neg)

private lemma isPropTautology_id (φ : IRIFormula K) : (φ.imp φ).IsPropTautology :=
  fun v ↦ by rw [evalProp_imp]; cases φ.evalProp v <;> rfl
private lemma isPropTautology_k (φ ψ : IRIFormula K) : (φ.imp (ψ.imp φ)).IsPropTautology :=
  fun v ↦ by rw [evalProp_imp, evalProp_imp]; cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
private lemma isPropTautology_s (φ ψ χ : IRIFormula K) :
    ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))).IsPropTautology := fun v ↦ by
  simp only [evalProp_imp]; cases φ.evalProp v <;> cases ψ.evalProp v <;> cases χ.evalProp v <;> rfl
private lemma isPropTautology_efq (φ ψ : IRIFormula K) :
    (φ.imp (φ.neg.imp ψ)).IsPropTautology := fun v ↦ by
  simp only [evalProp_imp, evalProp_neg]; cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
private lemma isPropTautology_neg_imp_self (φ : IRIFormula K) :
    ((φ.neg.imp φ).imp φ).IsPropTautology :=
  fun v ↦ by simp only [evalProp_imp, evalProp_neg]; cases φ.evalProp v <;> rfl
private lemma isPropTautology_self_imp_neg (φ : IRIFormula K) :
    ((φ.imp φ.neg).imp φ.neg).IsPropTautology :=
  fun v ↦ by simp only [evalProp_imp, evalProp_neg]; cases φ.evalProp v <;> rfl
private lemma isPropTautology_not_and_neg (φ : IRIFormula K) :
    (φ.and φ.neg).neg.IsPropTautology :=
  fun v ↦ by simp only [evalProp_neg, evalProp_and]; cases φ.evalProp v <;> rfl

/-- Zero-arity specialization of `TheoremOf.rMIX` ($n = 0$): from $\vdash_\Lambda \mathit{I}\varphi$
derive $\vdash_\Lambda \neg\mathit{I}^R\varphi$. -/
theorem TheoremOf.rMIX_zero {Λ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : TheoremOf Λ φ.ign) : TheoremOf Λ φ.rumsIgn.neg := by
  have hprem : TheoremOf Λ
      ((conjFinOr (φ.and φ.neg).neg (fun i : Fin 0 ↦ (Fin.elim0 i : IRIFormula K).ign)).imp
        φ.ign) := by
    rw [conjFinOr_zero]
    exact (TheoremOf.taut (isPropTautology_k φ.ign (φ.and φ.neg).neg)).mp h
  have hconcl := TheoremOf.rMIX (Fin.elim0 : Fin 0 → IRIFormula K) φ hprem
  rw [conjFinOr_zero] at hconcl
  exact hconcl.mp (.taut (isPropTautology_not_and_neg φ))

/-- Nonempty-arity specialization of `TheoremOf.rMIX` ($0 < n$) using `IRIFormula.conjFin`. -/
theorem TheoremOf.rMIX_pos {Λ : Set (IRIFormula K)} {n : ℕ} (hn : 0 < n)
    (χ : Fin n → IRIFormula K) (φ : IRIFormula K)
    (h : TheoremOf Λ ((conjFin hn (fun i ↦ (χ i).ign)).imp φ.ign)) :
    TheoremOf Λ ((conjFin hn (fun i ↦ (χ i).rumsIgn.neg.and (χ i).ign)).imp φ.rumsIgn.neg) := by
  rw [← conjFinOr_of_pos (φ.and φ.neg).neg hn] at h ⊢; exact TheoremOf.rMIX χ φ h

/-- Monotonicity of `TheoremOf` in the extra axiom set $\Lambda$. -/
theorem TheoremOf.mono {Λ₁ Λ₂ : Set (IRIFormula K)} (hsub : Λ₁ ⊆ Λ₂) {φ : IRIFormula K}
    (h : TheoremOf Λ₁ φ) : TheoremOf Λ₂ φ := by
  induction h <;> solve_by_elim [TheoremOf.taut, TheoremOf.extra, TheoremOf.ignEqu,
    TheoremOf.rumsIgnEqu, TheoremOf.ignCon, TheoremOf.ignDis, TheoremOf.rumsIgnImpIgn,
    TheoremOf.mix, TheoremOf.mp, TheoremOf.rNI, TheoremOf.reI, TheoremOf.reRI, TheoremOf.rMIX,
    fun hm ↦ hsub hm]

/-- Local Hilbert derivability $\Gamma \vdash_\Lambda \varphi$ from hypothesis set $\Gamma$ over
$\mathbb{IRIK} + \Lambda$, generated by hypotheses, theorems of `TheoremOf Λ`, and modus ponens. -/
inductive Proves (Λ Γ : Set (IRIFormula K)) : IRIFormula K → Prop
  /-- Hypothesis lookup: every $\varphi \in \Gamma$ is derivable from $\Gamma$. -/
  | hyp {φ : IRIFormula K} (h : φ ∈ Γ) : Proves Λ Γ φ
  /-- Every theorem of `TheoremOf Λ` is derivable from any context $\Gamma$. -/
  | thm {φ : IRIFormula K} (h : TheoremOf Λ φ) : Proves Λ Γ φ
  /-- Modus ponens under local hypotheses $\Gamma$. -/
  | mp {φ ψ : IRIFormula K} : Proves Λ Γ (φ.imp ψ) → Proves Λ Γ φ → Proves Λ Γ ψ

/-- Provability from the empty hypothesis set coincides with theoremhood `TheoremOf Λ`. -/
theorem proves_empty_iff_theoremOf {Λ : Set (IRIFormula K)} {φ : IRIFormula K} :
    Proves Λ ∅ φ ↔ TheoremOf Λ φ := by
  refine ⟨fun h ↦ ?_, .thm⟩
  induction h with
  | hyp hm => exact False.elim hm
  | thm ht => exact ht
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- Monotonicity of `Proves Λ` in the hypothesis set $\Gamma$. -/
theorem Proves.mono {Λ Γ₁ Γ₂ : Set (IRIFormula K)} (hsub : Γ₁ ⊆ Γ₂) {φ : IRIFormula K}
    (h : Proves Λ Γ₁ φ) : Proves Λ Γ₂ φ := by
  induction h <;> solve_by_elim [Proves.hyp, Proves.thm, Proves.mp, fun hm ↦ hsub hm]

/-- Monotonicity of `Proves` in the extra axiom set $\Lambda$. -/
theorem Proves.mono_axiomSet {Λ₁ Λ₂ : Set (IRIFormula K)} (hsub : Λ₁ ⊆ Λ₂)
    {Γ : Set (IRIFormula K)} {φ : IRIFormula K} (h : Proves Λ₁ Γ φ) : Proves Λ₂ Γ φ := by
  induction h <;> solve_by_elim [Proves.hyp, Proves.thm, Proves.mp, fun ht ↦ TheoremOf.mono hsub ht]

/-- Deduction Theorem for `Proves Λ`: $\Gamma \cup \{\varphi\} \vdash_\Lambda \psi \iff
\Gamma \vdash_\Lambda \varphi \to \psi$. -/
theorem proves_insert_iff_proves_imp {Λ Γ : Set (IRIFormula K)} {φ ψ : IRIFormula K} :
    Proves Λ (insert φ Γ) ψ ↔ Proves Λ Γ (φ.imp ψ) := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.mono (Set.subset_insert φ Γ)).mp (.hyp (Set.mem_insert φ Γ))⟩
  induction h with
  | hyp hm =>
    rcases Set.mem_insert_iff.mp hm with rfl | hΓ
    · exact .thm (.taut (isPropTautology_id _))
    · exact (Proves.thm (.taut (isPropTautology_k _ φ))).mp (.hyp hΓ)
  | thm ht => exact (Proves.thm (.taut (isPropTautology_k _ φ))).mp (.thm ht)
  | mp _ _ ih₁ ih₂ => exact ((Proves.thm (.taut (isPropTautology_s φ _ _))).mp ih₁).mp ih₂

/-- Syntactic Compactness of `Proves Λ`: $\Gamma \vdash_\Lambda \varphi$ iff some finite subset
$\Delta \subseteq \Gamma$ satisfies $\Delta \vdash_\Lambda \varphi$. -/
theorem proves_iff_exists_finset_subset {Λ Γ : Set (IRIFormula K)} {φ : IRIFormula K} :
    Proves Λ Γ φ ↔
      ∃ Δ : Finset (IRIFormula K), (↑Δ : Set (IRIFormula K)) ⊆ Γ ∧ Proves Λ (↑Δ) φ := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨_, hsub, hp⟩ ↦ hp.mono hsub⟩
  induction h with
  | @hyp ψ hm =>
    exact ⟨{ψ}, by simpa using hm, .hyp (Finset.mem_coe.mpr (Finset.mem_singleton_self ψ))⟩
  | thm ht => exact ⟨∅, by simp, .thm ht⟩
  | mp _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨Δ₁, hΔ₁, hp₁⟩; rcases ih₂ with ⟨Δ₂, hΔ₂, hp₂⟩
    exact ⟨Δ₁ ∪ Δ₂, Finset.coe_union Δ₁ Δ₂ ▸ Set.union_subset hΔ₁ hΔ₂,
      (hp₁.mono (Finset.coe_subset.mpr Finset.subset_union_left)).mp
        (hp₂.mono (Finset.coe_subset.mpr Finset.subset_union_right))⟩

private lemma exists_fin_theoremOf_of_finset_proves {Λ : Set (IRIFormula K)}
    (Δ : Finset (IRIFormula K)) {φ : IRIFormula K} (h : Proves Λ (↑Δ) φ) (d : IRIFormula K) :
    ∃ (n : ℕ) (χ : Fin n → IRIFormula K),
      (∀ i, χ i ∈ Δ) ∧ TheoremOf Λ ((conjFinOr d χ).imp φ) := by
  classical
  induction Δ using Finset.induction_on generalizing φ d with
  | empty =>
    rw [Finset.coe_empty, proves_empty_iff_theoremOf] at h
    exact ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, (TheoremOf.taut (isPropTautology_k φ d)).mp h⟩
  | insert a s _ ih =>
    rw [Finset.coe_insert, proves_insert_iff_proves_imp] at h
    rcases ih h (a.and a.neg).neg with ⟨m, χ', hχ', hthm⟩
    refine ⟨m + 1, Fin.cons a χ', fun i ↦ Fin.cases (Finset.mem_insert_self a s)
      (fun j ↦ Finset.mem_insert_of_mem (hχ' j)) i, ?_⟩
    cases m with
    | zero =>
      rw [conjFinOr_zero] at hthm
      simpa [conjFinOr_succ, conjFin_one] using hthm.mp (.taut (isPropTautology_not_and_neg a))
    | succ k =>
      rw [conjFinOr_succ] at hthm
      have htaut : (((conjFin (Nat.succ_pos k) χ').imp (a.imp φ)).imp
          ((a.and (conjFin (Nat.succ_pos k) χ')).imp φ)).IsPropTautology := fun v ↦ by
        simp only [evalProp_imp, evalProp_and]
        cases a.evalProp v <;> cases (conjFin (Nat.succ_pos k) χ').evalProp v <;>
          cases φ.evalProp v <;> rfl
      simpa [conjFinOr_succ, conjFin_succ_succ] using (TheoremOf.taut htaut).mp hthm

/-- Finite-conjunction theorem bridge: if $\Gamma \vdash_\Lambda \varphi$, then for any fallback
formula $d$, there exist $n \in \mathbb{N}$ and $\chi : \mathrm{Fin}\ n \to \mathbf{IRI}$ in
$\Gamma$ with $\vdash_\Lambda (\mathrm{conjFinOr}\ d\ \chi) \to \varphi$. -/
theorem Proves.exists_fin_theoremOf_conjFinOr_imp {Λ Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : Proves Λ Γ φ) (d : IRIFormula K) :
    ∃ (n : ℕ) (χ : Fin n → IRIFormula K),
      (∀ i, χ i ∈ Γ) ∧ TheoremOf Λ ((conjFinOr d χ).imp φ) := by
  rcases proves_iff_exists_finset_subset.mp h with ⟨Δ, hΔ, hp⟩
  rcases exists_fin_theoremOf_of_finset_proves Δ hp d with ⟨n, χ, hχ, hthm⟩
  exact ⟨n, χ, fun i ↦ hΔ (Finset.mem_coe.mpr (hχ i)), hthm⟩

/-- Syntactic consistency of $\Gamma$ over $\mathbb{IRIK} + \Lambda$. -/
def IsConsistent (Λ Γ : Set (IRIFormula K)) : Prop :=
  ¬ ∃ φ : IRIFormula K, Proves Λ Γ φ ∧ Proves Λ Γ φ.neg
lemma isConsistent_def (Λ Γ : Set (IRIFormula K)) :
    IsConsistent Λ Γ = ¬ ∃ φ : IRIFormula K, Proves Λ Γ φ ∧ Proves Λ Γ φ.neg := by rfl
@[simp, grind =] theorem isConsistent_iff {Λ Γ : Set (IRIFormula K)} :
    IsConsistent Λ Γ ↔ ¬ ∃ φ : IRIFormula K, Proves Λ Γ φ ∧ Proves Λ Γ φ.neg := Iff.rfl

/-- Explosion from inconsistency: an inconsistent theory $\Gamma$ derives every formula $\psi$. -/
theorem proves_of_not_isConsistent {Λ Γ : Set (IRIFormula K)} (h : ¬ IsConsistent Λ Γ)
    (ψ : IRIFormula K) : Proves Λ Γ ψ := by
  rw [isConsistent_iff, Classical.not_not] at h; rcases h with ⟨φ, hφ, hneg⟩
  exact ((Proves.thm (.taut (isPropTautology_efq φ ψ))).mp hφ).mp hneg

/-- Monotonicity of consistency downward along theory inclusion. -/
theorem IsConsistent.mono {Λ Γ₁ Γ₂ : Set (IRIFormula K)} (hsub : Γ₁ ⊆ Γ₂)
    (h : IsConsistent Λ Γ₂) : IsConsistent Λ Γ₁ :=
  fun ⟨φ, h₁, h₂⟩ ↦ h ⟨φ, h₁.mono hsub, h₂.mono hsub⟩

/-- If $\Gamma \nvdash_\Lambda \varphi$, then $\Gamma \cup \{\neg\varphi\}$ is consistent. -/
theorem isConsistent_insert_neg_of_not_proves {Λ Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : ¬ Proves Λ Γ φ) : IsConsistent Λ (insert φ.neg Γ) := by
  by_contra hinc
  exact h ((Proves.thm (.taut (isPropTautology_neg_imp_self φ))).mp
    (proves_insert_iff_proves_imp.mp (proves_of_not_isConsistent hinc φ)))

/-- If $\Gamma \nvdash_\Lambda \neg\varphi$, then $\Gamma \cup \{\varphi\}$ is consistent. -/
theorem isConsistent_insert_of_not_proves_neg {Λ Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : ¬ Proves Λ Γ φ.neg) : IsConsistent Λ (insert φ Γ) := by
  by_contra hinc
  exact h ((Proves.thm (.taut (isPropTautology_self_imp_neg φ))).mp
    (proves_insert_iff_proves_imp.mp (proves_of_not_isConsistent hinc φ.neg)))

/-- Maximal syntactic consistency of $M$ over $\mathbb{IRIK} + \Lambda$. -/
def IsMaximalConsistent (Λ M : Set (IRIFormula K)) : Prop :=
  IsConsistent Λ M ∧ ∀ φ : IRIFormula K, IsConsistent Λ (insert φ M) → φ ∈ M
lemma isMaximalConsistent_def (Λ M : Set (IRIFormula K)) :
    IsMaximalConsistent Λ M =
      (IsConsistent Λ M ∧ ∀ φ : IRIFormula K, IsConsistent Λ (insert φ M) → φ ∈ M) := by rfl
@[simp, grind =] theorem isMaximalConsistent_iff {Λ M : Set (IRIFormula K)} :
    IsMaximalConsistent Λ M ↔
      IsConsistent Λ M ∧ ∀ φ : IRIFormula K, IsConsistent Λ (insert φ M) → φ ∈ M := Iff.rfl

private lemma exists_mem_chain_of_finset_subset_sUnion {β : Type*} {c : Set (Set β)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (Δ : Finset β)
    (hΔ : (↑Δ : Set β) ⊆ ⋃₀ c) : ∃ U ∈ c, (↑Δ : Set β) ⊆ U := by
  classical
  induction Δ using Finset.induction_on with
  | empty => rcases hne with ⟨U, hU⟩; exact ⟨U, hU, by simp⟩
  | insert a s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hΔ
    rcases hΔ.1 with ⟨U₁, hU₁, haU₁⟩; rcases ih hΔ.2 with ⟨U₂, hU₂, hsU₂⟩
    rcases hc.directedOn U₁ hU₁ U₂ hU₂ with ⟨W, hW, hU₁W, hU₂W⟩
    exact ⟨W, hW, Finset.coe_insert a s ▸ Set.insert_subset (hU₁W haU₁) (hsU₂.trans hU₂W)⟩

/-- Lindenbaum's Extension Lemma (parametric in $\Lambda$): every $\Lambda$-consistent set $\Gamma$
extends to a $\Lambda$-maximal consistent set $M \supseteq \Gamma$. -/
theorem exists_isMaximalConsistent_superset {Λ Γ : Set (IRIFormula K)}
    (hcons : IsConsistent Λ Γ) : ∃ M : Set (IRIFormula K), Γ ⊆ M ∧ IsMaximalConsistent Λ M := by
  classical
  let S : Set (Set (IRIFormula K)) := {Δ | Γ ⊆ Δ ∧ IsConsistent Λ Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rcases hne with ⟨U, hU⟩; exact (hc hU).1.trans (Set.subset_sUnion_of_mem hU)
    · rintro ⟨φ, hp₁, hp₂⟩
      rcases proves_iff_exists_finset_subset.mp hp₁ with ⟨Δ₁, hΔ₁, hd₁⟩
      rcases proves_iff_exists_finset_subset.mp hp₂ with ⟨Δ₂, hΔ₂, hd₂⟩
      have hsub : (↑(Δ₁ ∪ Δ₂) : Set (IRIFormula K)) ⊆ ⋃₀ c :=
        Finset.coe_union Δ₁ Δ₂ ▸ Set.union_subset hΔ₁ hΔ₂
      rcases exists_mem_chain_of_finset_subset_sUnion hch hne (Δ₁ ∪ Δ₂) hsub with ⟨U, hU, hUsub⟩
      exact (hc hU).2 ⟨φ,
        hd₁.mono ((Finset.coe_subset.mpr Finset.subset_union_left).trans hUsub),
        hd₂.mono ((Finset.coe_subset.mpr Finset.subset_union_right).trans hUsub)⟩
  rcases zorn_subset_nonempty S hchain Γ ⟨Set.Subset.rfl, hcons⟩ with ⟨M, hΓM, hmax⟩
  exact ⟨M, hΓM, hmax.prop.2, fun φ hφ ↦
    hmax.le_of_ge ⟨hmax.prop.1.trans (Set.subset_insert φ M), hφ⟩
      (Set.subset_insert φ M) (Set.mem_insert φ M)⟩

section MaximalConsistentAPI
variable {Λ M : Set (IRIFormula K)} (hM : IsMaximalConsistent Λ M)
include hM

/-- Every $\Lambda$-maximal consistent set is $\Lambda$-consistent. -/
theorem IsMaximalConsistent.isConsistent : IsConsistent Λ M := hM.1

/-- Deductive closure of a $\Lambda$-maximal consistent set under `Proves Λ M`. -/
theorem IsMaximalConsistent.mem_of_proves {φ : IRIFormula K} (h : Proves Λ M φ) : φ ∈ M :=
  hM.2 φ fun ⟨ψ, hp₁, hp₂⟩ ↦
    hM.1 ⟨ψ, (proves_insert_iff_proves_imp.mp hp₁).mp h,
      (proves_insert_iff_proves_imp.mp hp₂).mp h⟩

/-- Every theorem of `TheoremOf Λ` belongs to every $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.mem_of_theoremOf {φ : IRIFormula K} (h : TheoremOf Λ φ) : φ ∈ M :=
  hM.mem_of_proves (.thm h)

/-- If $\neg\varphi \in M$ for a $\Lambda$-maximal consistent set $M$, then $\varphi \notin M$. -/
theorem IsMaximalConsistent.not_mem_of_neg_mem {φ : IRIFormula K} (hneg : φ.neg ∈ M) : φ ∉ M :=
  fun hφ ↦ hM.1 ⟨φ, .hyp hφ, .hyp hneg⟩

/-- Negation completeness of a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.neg_mem_iff_not_mem (φ : IRIFormula K) : φ.neg ∈ M ↔ φ ∉ M :=
  ⟨hM.not_mem_of_neg_mem, fun hnot ↦
    hM.2 φ.neg (isConsistent_insert_neg_of_not_proves fun hp ↦ hnot (hM.mem_of_proves hp))⟩

/-- Conjunction membership characterization in a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.and_mem_iff (φ ψ : IRIFormula K) : φ.and ψ ∈ M ↔ φ ∈ M ∧ ψ ∈ M := by
  have ht₁ : ((φ.and ψ).imp φ).IsPropTautology := fun v ↦ by
    simp only [evalProp_imp, evalProp_and]; cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
  have ht₂ : ((φ.and ψ).imp ψ).IsPropTautology := fun v ↦ by
    simp only [evalProp_imp, evalProp_and]; cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
  have ht₃ : (φ.imp (ψ.imp (φ.and ψ))).IsPropTautology := fun v ↦ by
    simp only [evalProp_imp, evalProp_and]; cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
  exact ⟨fun h ↦ ⟨hM.mem_of_proves ((Proves.thm (.taut ht₁)).mp (.hyp h)),
      hM.mem_of_proves ((Proves.thm (.taut ht₂)).mp (.hyp h))⟩,
    fun ⟨h₁, h₂⟩ ↦ hM.mem_of_proves (((Proves.thm (.taut ht₃)).mp (.hyp h₁)).mp (.hyp h₂))⟩

/-- Disjunction membership characterization in a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.or_mem_iff (φ ψ : IRIFormula K) : φ.or ψ ∈ M ↔ φ ∈ M ∨ ψ ∈ M := by
  rw [or_def, hM.neg_mem_iff_not_mem, hM.and_mem_iff, hM.neg_mem_iff_not_mem,
    hM.neg_mem_iff_not_mem]; tauto

/-- Implication membership characterization in a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.imp_mem_iff (φ ψ : IRIFormula K) : φ.imp ψ ∈ M ↔ (φ ∈ M → ψ ∈ M) := by
  rw [imp_def, hM.neg_mem_iff_not_mem, hM.and_mem_iff, hM.neg_mem_iff_not_mem]; tauto

/-- Biconditional membership characterization in a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.iff_mem_iff (φ ψ : IRIFormula K) : φ.iff ψ ∈ M ↔ (φ ∈ M ↔ ψ ∈ M) := by
  rw [iff_def, hM.and_mem_iff, hM.imp_mem_iff, hM.imp_mem_iff]; tauto

/-- Knowing-whether membership characterization in a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.kw_mem_iff (φ : IRIFormula K) : φ.kw ∈ M ↔ φ.ign ∉ M := by
  rw [kw_def, hM.neg_mem_iff_not_mem]

/-- Nonempty finite conjunction membership in a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.conjFin_mem_iff {n : ℕ} (hn : 0 < n) (f : Fin n → IRIFormula K) :
    conjFin hn f ∈ M ↔ ∀ i : Fin n, f i ∈ M := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      rw [conjFin_one]
      exact ⟨fun h i ↦ (Fin.ext (Nat.lt_one_iff.mp i.isLt) : i = ⟨0, hn⟩).symm ▸ h,
        fun h ↦ h ⟨0, hn⟩⟩
    | succ m =>
      rw [conjFin_succ_succ, hM.and_mem_iff, ih (Nat.succ_pos m)]
      exact (Fin.forall_fin_succ (P := fun i ↦ f i ∈ M)).symm

/-- Finite conjunction-with-fallback membership in a $\Lambda$-maximal consistent set. -/
theorem IsMaximalConsistent.conjFinOr_mem_iff (d : IRIFormula K) {n : ℕ}
    (f : Fin n → IRIFormula K) :
    conjFinOr d f ∈ M ↔ (n = 0 → d ∈ M) ∧ ∀ i : Fin n, f i ∈ M := by
  cases n with
  | zero =>
    simp only [conjFinOr_zero, forall_const]; exact ⟨fun hd ↦ ⟨hd, fun i ↦ Fin.elim0 i⟩, And.left⟩
  | succ m =>
    rw [conjFinOr_succ, hM.conjFin_mem_iff]
    exact ⟨fun h ↦ ⟨fun h0 ↦ absurd h0 (Nat.succ_ne_zero m), h⟩, And.right⟩

end MaximalConsistentAPI

/-- Derivability in the minimal logic $\mathbb{IRIK}$ (`TheoremOf ∅`). -/
@[expose] def IRIKDerivable (φ : IRIFormula K) : Prop := TheoremOf ∅ φ
lemma irikDerivable_def (φ : IRIFormula K) : IRIKDerivable φ = TheoremOf ∅ φ := rfl
@[simp, grind =] theorem irikDerivable_iff {φ : IRIFormula K} :
    IRIKDerivable φ ↔ TheoremOf ∅ φ := Iff.rfl

/-- Local Hilbert provability $\Gamma \vdash_{\mathbb{IRIK}} \varphi$ in $\mathbb{IRIK}$. -/
@[expose] def IRIKProves (Γ : Set (IRIFormula K)) (φ : IRIFormula K) : Prop := Proves ∅ Γ φ
lemma irikProves_def (Γ : Set (IRIFormula K)) (φ : IRIFormula K) :
    IRIKProves Γ φ = Proves ∅ Γ φ := rfl
@[simp, grind =] theorem irikProves_iff {Γ : Set (IRIFormula K)} {φ : IRIFormula K} :
    IRIKProves Γ φ ↔ Proves ∅ Γ φ := Iff.rfl

/-- Empty-context provability in $\mathbb{IRIK}$ coincides with `IRIKDerivable`. -/
theorem irikProves_empty_iff_irikDerivable {φ : IRIFormula K} :
    IRIKProves ∅ φ ↔ IRIKDerivable φ := proves_empty_iff_theoremOf

/-- Syntactic consistency of $\Gamma$ in $\mathbb{IRIK}$ (`IsConsistent ∅ Γ`). -/
@[expose] def IsIRIKConsistent (Γ : Set (IRIFormula K)) : Prop := IsConsistent ∅ Γ
lemma isIRIKConsistent_def (Γ : Set (IRIFormula K)) :
    IsIRIKConsistent Γ = IsConsistent ∅ Γ := rfl
@[simp, grind =] theorem isIRIKConsistent_iff {Γ : Set (IRIFormula K)} :
    IsIRIKConsistent Γ ↔ IsConsistent ∅ Γ := Iff.rfl

/-- Maximal syntactic consistency of $M$ in $\mathbb{IRIK}$ (`IsMaximalConsistent ∅ M`). -/
@[expose] def IsIRIKMaximalConsistent (M : Set (IRIFormula K)) : Prop := IsMaximalConsistent ∅ M
lemma isIRIKMaximalConsistent_def (M : Set (IRIFormula K)) :
    IsIRIKMaximalConsistent M = IsMaximalConsistent ∅ M := rfl
@[simp, grind =] theorem isIRIKMaximalConsistent_iff {M : Set (IRIFormula K)} :
    IsIRIKMaximalConsistent M ↔ IsMaximalConsistent ∅ M := Iff.rfl

end ProofSystemAndLindenbaum

section Soundness
/- Explicit universe order `u w` keeps `K : Type u` first and `W : Type w` second. -/
universe u w
variable {K : Type u} {W : Type w}

/-- Parametric bi-model soundness on proper bi-models validating $\Lambda$. -/
theorem TheoremOf.validInBiModel {Λ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : TheoremOf Λ φ) {R Rb : SetRel W W} {V : K → Set W} (hproper : R ⊆ Rb)
    (hΛ : ∀ θ ∈ Λ, θ.ValidInBiModel R Rb V) : φ.ValidInBiModel R Rb V := by
  induction h with
  | taut ht => exact ht.validInBiModel
  | extra hm => exact hΛ _ hm
  | ignEqu ψ =>
    intro s; rw [satisfies_iff, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet,
      truthSet_ign, truthSet_ign, truthSet_neg, SetRel.contingent_compl]
  | rumsIgnEqu ψ =>
    intro s; rw [satisfies_iff, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet,
      truthSet_rumsIgn, truthSet_rumsIgn, truthSet_neg, rumsfeldIgnorant_compl]
  | ignCon ψ χ =>
    intro s; rw [satisfies_imp, satisfies_iff_mem_truthSet, truthSet_ign, truthSet_and,
      satisfies_iff_mem_truthSet, truthSet_or, truthSet_ign, truthSet_ign]
    exact fun hs ↦ SetRel.contingent_inter_subset hs
  | ignDis ψ χ θ =>
    intro s; rw [satisfies_imp, satisfies_and, satisfies_iff_mem_truthSet, truthSet_ign,
      truthSet_or, satisfies_iff_mem_truthSet, truthSet_ign, truthSet_or, truthSet_neg,
      satisfies_iff_mem_truthSet, truthSet_ign]
    exact fun hs ↦ SetRel.contingent_union_inter_compl_union_subset hs
  | rumsIgnImpIgn ψ => intro s; rw [satisfies_imp, satisfies_rumsIgn]; exact And.left
  | mix ψ χ =>
    intro s; rw [satisfies_imp, satisfies_and, satisfies_rumsIgn]
    rintro ⟨hign, hignOr⟩; rw [satisfies_ign] at hignOr
    rcases hignOr.2 with ⟨t, hst, hnot⟩; rw [satisfies_or] at hnot
    exact ⟨hign, t, hproper hst, fun ht ↦ hnot (Or.inl ht)⟩
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | rNI _ ih => intro s; rw [satisfies_neg, satisfies_ign]; exact fun ⟨_, u, _, hu⟩ ↦ hu (ih u)
  | reI _ ih => exact ih.ign_iff
  | reRI _ ih => exact ih.rumsIgn_iff
  | @rMIX n χ ψ _ ih =>
    intro s; rw [satisfies_imp, satisfies_neg, satisfies_rumsIgn]
    rintro hs ⟨_, t, hst, ht_not⟩; rw [satisfies_conjFinOr] at hs
    refine ht_not (satisfies_imp.mp (ih t) (satisfies_conjFinOr.mpr ⟨?_, fun i ↦ ?_⟩))
    · intro _; rw [satisfies_neg, satisfies_and, satisfies_neg]; exact fun ⟨h₁, h₂⟩ ↦ h₂ h₁
    · have hi := hs.2 i
      rw [satisfies_and, satisfies_neg, satisfies_rumsIgn] at hi
      exact Classical.byContradiction fun hnot_t ↦ hi.1 ⟨hi.2, t, hst, hnot_t⟩

/-- Parametric bi-frame soundness on proper bi-frames validating $\Lambda$. -/
theorem TheoremOf.validOnBiFrame {Λ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : TheoremOf Λ φ) {R Rb : SetRel W W} (hproper : R ⊆ Rb)
    (hΛ : ∀ θ ∈ Λ, θ.ValidOnBiFrame R Rb) : φ.ValidOnBiFrame R Rb :=
  fun V ↦ h.validInBiModel hproper fun θ hθ ↦ hΛ θ hθ V

/-- Local soundness of `Proves Λ` at any state satisfying $\Gamma$ in a proper bi-model. -/
theorem Proves.satisfies_of_satisfiesSet {Λ Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : Proves Λ Γ φ) {R Rb : SetRel W W} {V : K → Set W} {s : W} (hproper : R ⊆ Rb)
    (hΛ : ∀ θ ∈ Λ, θ.ValidInBiModel R Rb V) (hΓ : SatisfiesSet R Rb V s Γ) :
    φ.Satisfies R Rb V s := by
  induction h with
  | hyp hm => exact satisfiesSet_iff.mp hΓ _ hm
  | thm ht => exact ht.validInBiModel hproper hΛ s
  | mp _ _ ih₁ ih₂ => exact satisfies_imp.mp ih₁ ih₂

/-- Consistency criterion via the reflexive one-point proper bi-frame on `PUnit`. -/
theorem isConsistent_empty_of_validOnPUnit {Λ : Set (IRIFormula K)}
    (hΛ : ∀ θ ∈ Λ, θ.ValidOnBiFrame (SetRel.id : SetRel PUnit.{1} PUnit.{1}) SetRel.id) :
    IsConsistent Λ (∅ : Set (IRIFormula K)) := by
  rintro ⟨φ, hp₁, hp₂⟩
  let V : K → Set PUnit.{1} := fun _ ↦ ∅
  exact satisfies_neg.mp
    (hp₂.satisfies_of_satisfiesSet Set.Subset.rfl (fun θ hθ ↦ hΛ θ hθ V)
      (satisfiesSet_empty SetRel.id SetRel.id V PUnit.unit))
    (hp₁.satisfies_of_satisfiesSet Set.Subset.rfl (fun θ hθ ↦ hΛ θ hθ V)
      (satisfiesSet_empty SetRel.id SetRel.id V PUnit.unit))

/-- Soundness of $\mathbb{IRIK}$ derivable formulas over the class of all proper bi-frames. -/
theorem IRIKDerivable.validOverProperBiFrames {φ : IRIFormula K} (h : IRIKDerivable φ) :
    ValidOverProperBiFrames.{u, w} φ :=
  validOverProperBiFrames_iff.mpr fun _ _ _ _ hproper ↦
    (irikDerivable_iff.mp h).validOnBiFrame hproper fun _ hm ↦ False.elim hm

/-- Strong soundness of $\mathbb{IRIK}$ provability over the class of all proper bi-frames. -/
theorem IRIKProves.entailsOverProperBiFrames {Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : IRIKProves Γ φ) : EntailsOverProperBiFrames.{u, w} Γ φ :=
  entailsOverProperBiFrames_iff.mpr fun _ _ _ _ hproper _ _ hΓ ↦
    (irikProves_iff.mp h).satisfies_of_satisfiesSet hproper (fun _ hm ↦ False.elim hm) hΓ

/-- The empty formula set is syntactically consistent in $\mathbb{IRIK}$. -/
theorem isIRIKConsistent_empty : IsIRIKConsistent (∅ : Set (IRIFormula K)) :=
  isIRIKConsistent_iff.mpr (isConsistent_empty_of_validOnPUnit fun _ hm ↦ False.elim hm)

/-- Non-vacuity witness for $\mathbb{IRIK}$: no atomic variable $p$ is derivable in
$\mathbb{IRIK}$. -/
theorem not_irikDerivable_var (p : K) : ¬ IRIKDerivable (var p) := fun h ↦ by
  have hval := (irikDerivable_iff.mp h).validInBiModel (W := PUnit.{1})
    (R := (∅ : SetRel PUnit.{1} PUnit.{1})) (Rb := ∅) (V := fun _ ↦ ∅)
    Set.Subset.rfl (fun _ hm ↦ False.elim hm) PUnit.unit
  exact hval

end Soundness

section DepthSizeOrder
/- Explicit universe variable `u` keeps `K : Type u` polymorphic. -/
universe u
variable {K : Type u}

/-- Syntactic size $S(\varphi) \ge 1$ of an $\mathbf{IRI}$ formula. -/
@[expose] def formulaSize : IRIFormula K → ℕ
  | .var _ => 1 | .neg φ => 1 + φ.formulaSize | .and φ ψ => φ.formulaSize + ψ.formulaSize + 1
  | .ign φ => 1 + φ.formulaSize | .rumsIgn φ => 1 + φ.formulaSize

lemma formulaSize_def (φ : IRIFormula K) :
    φ.formulaSize = match φ with
      | .var _ => 1 | .neg ψ => 1 + ψ.formulaSize | .and ψ χ => ψ.formulaSize + χ.formulaSize + 1
      | .ign ψ => 1 + ψ.formulaSize | .rumsIgn ψ => 1 + ψ.formulaSize := by cases φ <;> rfl
@[simp, grind =] theorem formulaSize_var (k : K) : (var k).formulaSize = 1 := rfl
@[simp, grind =] theorem formulaSize_neg (φ : IRIFormula K) :
    φ.neg.formulaSize = 1 + φ.formulaSize := rfl
@[simp, grind =] theorem formulaSize_and (φ ψ : IRIFormula K) :
    (φ.and ψ).formulaSize = φ.formulaSize + ψ.formulaSize + 1 := rfl
@[simp, grind =] theorem formulaSize_ign (φ : IRIFormula K) :
    φ.ign.formulaSize = 1 + φ.formulaSize := rfl
@[simp, grind =] theorem formulaSize_rumsIgn (φ : IRIFormula K) :
    φ.rumsIgn.formulaSize = 1 + φ.formulaSize := rfl

/-- Every $\mathbf{IRI}$ formula has positive syntactic size $0 < S(\varphi)$. -/
theorem formulaSize_pos (φ : IRIFormula K) : 0 < φ.formulaSize := by cases φ <;> simp

/-- Nesting depth $d(\varphi) \in \mathbb{N}$ of $\mathit{I}^R$ in an $\mathbf{IRI}$ formula. -/
@[expose] def rumsDepth : IRIFormula K → ℕ
  | .var _ => 0 | .neg φ => φ.rumsDepth | .and φ ψ => max φ.rumsDepth ψ.rumsDepth
  | .ign φ => φ.rumsDepth | .rumsIgn φ => 1 + φ.rumsDepth

lemma rumsDepth_def (φ : IRIFormula K) :
    φ.rumsDepth = match φ with
      | .var _ => 0 | .neg ψ => ψ.rumsDepth | .and ψ χ => max ψ.rumsDepth χ.rumsDepth
      | .ign ψ => ψ.rumsDepth | .rumsIgn ψ => 1 + ψ.rumsDepth := by cases φ <;> rfl
@[simp, grind =] theorem rumsDepth_var (k : K) : (var k).rumsDepth = 0 := rfl
@[simp, grind =] theorem rumsDepth_neg (φ : IRIFormula K) : φ.neg.rumsDepth = φ.rumsDepth := rfl
@[simp, grind =] theorem rumsDepth_and (φ ψ : IRIFormula K) :
    (φ.and ψ).rumsDepth = max φ.rumsDepth ψ.rumsDepth := rfl
@[simp, grind =] theorem rumsDepth_ign (φ : IRIFormula K) : φ.ign.rumsDepth = φ.rumsDepth := rfl
@[simp, grind =] theorem rumsDepth_rumsIgn (φ : IRIFormula K) :
    φ.rumsIgn.rumsDepth = 1 + φ.rumsDepth := rfl

/-- Lexicographic $(\mathit{I}^R\text{-depth}, \text{size})$ strict order $\varphi <^S_d \psi$. -/
@[expose] def LtDepthSize (φ ψ : IRIFormula K) : Prop :=
  φ.rumsDepth < ψ.rumsDepth ∨ (φ.rumsDepth = ψ.rumsDepth ∧ φ.formulaSize < ψ.formulaSize)
lemma ltDepthSize_def (φ ψ : IRIFormula K) :
    LtDepthSize φ ψ =
      (φ.rumsDepth < ψ.rumsDepth ∨ (φ.rumsDepth = ψ.rumsDepth ∧ φ.formulaSize < ψ.formulaSize)) :=
  rfl
@[simp, grind =] theorem ltDepthSize_iff {φ ψ : IRIFormula K} :
    LtDepthSize φ ψ ↔
      φ.rumsDepth < ψ.rumsDepth ∨ (φ.rumsDepth = ψ.rumsDepth ∧ φ.formulaSize < ψ.formulaSize) :=
  Iff.rfl

/-- `LtDepthSize` ($<^S_d$) is a strict partial order on `IRIFormula K`. -/
instance instIsStrictOrderLtDepthSize : IsStrictOrder (IRIFormula K) LtDepthSize where
  irrefl φ h := by rw [ltDepthSize_iff] at h; omega
  trans φ ψ χ h₁ h₂ := by rw [ltDepthSize_iff] at h₁ h₂ ⊢; omega

/-- The lexicographic order `LtDepthSize` ($<^S_d$) on `IRIFormula K` is well-founded. -/
theorem wellFounded_ltDepthSize : WellFounded (@LtDepthSize K) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun φ : IRIFormula K ↦ (φ.rumsDepth, φ.formulaSize)) ?_
    (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf))
  intro φ ψ h; rcases ltDepthSize_iff.mp h with hd | ⟨hd, hs⟩
  · exact Prod.Lex.left _ _ hd
  · dsimp only [InvImage]; rw [hd]; exact Prod.Lex.right _ hs

/-- `<^S_d`-predecessor step for negation: $\varphi <^S_d \neg\varphi$. -/
theorem ltDepthSize_neg (φ : IRIFormula K) : LtDepthSize φ φ.neg := Or.inr ⟨rfl, by simp⟩

/-- `<^S_d`-predecessor step for the left conjunct: $\varphi <^S_d \varphi \land \psi$. -/
theorem ltDepthSize_and_left (φ ψ : IRIFormula K) : LtDepthSize φ (φ.and ψ) := by
  rw [ltDepthSize_iff, rumsDepth_and, formulaSize_and]; have := ψ.formulaSize_pos; omega

/-- `<^S_d`-predecessor step for the right conjunct: $\psi <^S_d \varphi \land \psi$. -/
theorem ltDepthSize_and_right (φ ψ : IRIFormula K) : LtDepthSize ψ (φ.and ψ) := by
  rw [ltDepthSize_iff, rumsDepth_and, formulaSize_and]; have := φ.formulaSize_pos; omega

/-- `<^S_d`-predecessor step for first-order ignorance: $\varphi <^S_d \mathit{I}\varphi$. -/
theorem ltDepthSize_ign (φ : IRIFormula K) : LtDepthSize φ φ.ign := Or.inr ⟨rfl, by simp⟩

/-- `<^S_d`-predecessor step reducing $\mathit{I}^R\varphi$ to $\mathit{I}\varphi$. -/
theorem ltDepthSize_ign_rumsIgn (φ : IRIFormula K) : LtDepthSize φ.ign φ.rumsIgn := Or.inl (by simp)

end DepthSizeOrder

section CanonicalModelAndCompleteness
/- Explicit universe variables `u` and `w` keep `K : Type u` and lifted carriers `Type w`
independent. -/
universe u w
variable {K : Type u}

/-- Canonical state carrier $S^c_\Lambda$ of $\mathbb{IRIK} + \Lambda$, consisting of all
$\Lambda$-maximal consistent sets of $\mathbf{IRI}$ formulas. -/
@[expose] def CanonicalWorld (Λ : Set (IRIFormula K)) : Type u :=
  {s : Set (IRIFormula K) // IsMaximalConsistent Λ s}

/-- Kuhn's canonical first-order ignorance accessibility relation $R^c$ on `CanonicalWorld Λ`. -/
def canonicalRel (Λ : Set (IRIFormula K)) : SetRel (CanonicalWorld Λ) (CanonicalWorld Λ) :=
  {p | ∀ φ : IRIFormula K, (∀ ψ : IRIFormula K, (φ.or ψ).ign.neg ∈ p.1.1) → φ ∈ p.2.1}
lemma canonicalRel_def (Λ : Set (IRIFormula K)) :
    canonicalRel Λ =
      {p | ∀ φ : IRIFormula K, (∀ ψ : IRIFormula K, (φ.or ψ).ign.neg ∈ p.1.1) → φ ∈ p.2.1} := by
  rfl
@[simp, grind =] theorem mem_canonicalRel_iff {Λ : Set (IRIFormula K)} {s t : CanonicalWorld Λ} :
    (s, t) ∈ canonicalRel Λ ↔
      ∀ φ : IRIFormula K, (∀ ψ : IRIFormula K, (φ.or ψ).ign.neg ∈ s.1) → φ ∈ t.1 := Iff.rfl

/-- Canonical Rumsfeld accessibility relation $R^{\bullet c}$ on `CanonicalWorld Λ`. -/
def canonicalRumsRel (Λ : Set (IRIFormula K)) : SetRel (CanonicalWorld Λ) (CanonicalWorld Λ) :=
  {p | ∀ φ : IRIFormula K, φ.rumsIgn.neg.and φ.ign ∈ p.1.1 → φ.ign ∈ p.2.1}
lemma canonicalRumsRel_def (Λ : Set (IRIFormula K)) :
    canonicalRumsRel Λ =
      {p | ∀ φ : IRIFormula K, φ.rumsIgn.neg.and φ.ign ∈ p.1.1 → φ.ign ∈ p.2.1} := by rfl
@[simp, grind =] theorem mem_canonicalRumsRel_iff {Λ : Set (IRIFormula K)}
    {s t : CanonicalWorld Λ} :
    (s, t) ∈ canonicalRumsRel Λ ↔
      ∀ φ : IRIFormula K, φ.rumsIgn.neg.and φ.ign ∈ s.1 → φ.ign ∈ t.1 := Iff.rfl

/-- Canonical atomic valuation $V^c(k) = \{s \in S^c_\Lambda \mid p_k \in s\}$. -/
def canonicalVal (Λ : Set (IRIFormula K)) (k : K) : Set (CanonicalWorld Λ) := {s | var k ∈ s.1}
lemma canonicalVal_def (Λ : Set (IRIFormula K)) (k : K) :
    canonicalVal Λ k = {s | var k ∈ s.1} := by rfl
@[simp, grind =] theorem mem_canonicalVal_iff {Λ : Set (IRIFormula K)} {k : K}
    {s : CanonicalWorld Λ} : s ∈ canonicalVal Λ k ↔ var k ∈ s.1 := Iff.rfl

/-- Properness of the canonical bi-model ($R^c \subseteq R^{\bullet c}$), proved via axiom `MIX`. -/
theorem canonicalRel_subset_canonicalRumsRel (Λ : Set (IRIFormula K)) :
    canonicalRel Λ ⊆ canonicalRumsRel Λ := by
  rintro ⟨s, t⟩ hst φ hφ
  obtain ⟨hnotR, hign⟩ := (s.2.and_mem_iff _ _).mp hφ
  refine mem_canonicalRel_iff.mp hst φ.ign fun ψ ↦ (s.2.neg_mem_iff_not_mem _).mpr fun hignOr ↦ ?_
  have hmix := s.2.mem_of_theoremOf (.mix φ ψ)
  exact s.2.not_mem_of_neg_mem hnotR
    ((s.2.imp_mem_iff _ _).mp hmix ((s.2.and_mem_iff _ _).mpr ⟨hign, hignOr⟩))

/-- Properness of the canonical bi-model of $\mathbb{IRIK}$ (`Λ = ∅`). -/
theorem canonicalRel_subset_canonicalRumsRel_irik :
    canonicalRel (∅ : Set (IRIFormula K)) ⊆ canonicalRumsRel (∅ : Set (IRIFormula K)) :=
  canonicalRel_subset_canonicalRumsRel ∅

/-- The canonical Rumsfeld accessibility relation $R^{\bullet c}$ is reflexive. -/
instance instIsReflCanonicalRumsRel (Λ : Set (IRIFormula K)) : (canonicalRumsRel Λ).IsRefl :=
  ⟨fun s _ h ↦ ((s.2.and_mem_iff _ _).mp h).2⟩

private def canonicalBoxSet {Λ : Set (IRIFormula K)} (s : CanonicalWorld Λ) :
    Set (IRIFormula K) := {χ | ∀ ψ : IRIFormula K, (χ.or ψ).ign.neg ∈ s.1}

private lemma theoremOf_mem_canonicalBoxSet {Λ : Set (IRIFormula K)} (s : CanonicalWorld Λ)
    {χ : IRIFormula K} (h : TheoremOf Λ χ) : χ ∈ canonicalBoxSet s := fun ψ ↦ by
  have htaut : (χ.imp (χ.or ψ)).IsPropTautology := fun v ↦ by
    simp only [evalProp_imp, evalProp_or]; cases χ.evalProp v <;> cases ψ.evalProp v <;> rfl
  exact s.2.mem_of_theoremOf (((TheoremOf.taut htaut).mp h).rNI)

private lemma and_mem_canonicalBoxSet {Λ : Set (IRIFormula K)} (s : CanonicalWorld Λ)
    {χ₁ χ₂ : IRIFormula K} (h₁ : χ₁ ∈ canonicalBoxSet s) (h₂ : χ₂ ∈ canonicalBoxSet s) :
    χ₁.and χ₂ ∈ canonicalBoxSet s := fun ψ ↦ by
  have hdist : (((χ₁.and χ₂).or ψ).iff ((χ₁.or ψ).and (χ₂.or ψ))).IsPropTautology := fun v ↦ by
    simp only [evalProp_iff, evalProp_or, evalProp_and]
    cases χ₁.evalProp v <;> cases χ₂.evalProp v <;> cases ψ.evalProp v <;> rfl
  have hre := s.2.mem_of_theoremOf ((TheoremOf.taut hdist).reI)
  have hcon := s.2.mem_of_theoremOf (.ignCon (χ₁.or ψ) (χ₂.or ψ))
  refine (s.2.neg_mem_iff_not_mem _).mpr fun hign ↦ ?_
  have hor := (s.2.imp_mem_iff _ _).mp hcon ((s.2.iff_mem_iff _ _).mp hre |>.mp hign)
  exact ((s.2.or_mem_iff _ _).mp hor).elim
    (s.2.not_mem_of_neg_mem (h₁ ψ)) (s.2.not_mem_of_neg_mem (h₂ ψ))

private lemma conjFin_mem_canonicalBoxSet {Λ : Set (IRIFormula K)} (s : CanonicalWorld Λ)
    {n : ℕ} (hn : 0 < n) {f : Fin n → IRIFormula K}
    (hf : ∀ i : Fin n, f i ∈ canonicalBoxSet s) : conjFin hn f ∈ canonicalBoxSet s := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => exact hf ⟨0, hn⟩
    | succ m =>
      rw [conjFin_succ_succ]
      exact and_mem_canonicalBoxSet s (hf ⟨0, hn⟩) (ih (Nat.succ_pos m) fun i ↦ hf i.succ)

private lemma imp_mem_canonicalBoxSet {Λ : Set (IRIFormula K)} (s : CanonicalWorld Λ)
    {χ₁ χ₂ : IRIFormula K} (himp : TheoremOf Λ (χ₁.imp χ₂)) (h₁ : χ₁ ∈ canonicalBoxSet s) :
    χ₂ ∈ canonicalBoxSet s := fun ψ ↦ by
  have htaut : ((χ₁.imp χ₂).imp ((χ₁.or (χ₂.or ψ)).iff (χ₂.or ψ))).IsPropTautology := fun v ↦ by
    simp only [evalProp_imp, evalProp_iff, evalProp_or]
    cases χ₁.evalProp v <;> cases χ₂.evalProp v <;> cases ψ.evalProp v <;> rfl
  have hre := s.2.mem_of_theoremOf (((TheoremOf.taut htaut).mp himp).reI)
  exact (s.2.neg_mem_iff_not_mem _).mpr fun hign ↦
    s.2.not_mem_of_neg_mem (h₁ (χ₂.or ψ)) ((s.2.iff_mem_iff _ _).mp hre |>.mpr hign)

private lemma exists_canonicalRel_mem_of_ign_mem {Λ : Set (IRIFormula K)} (s : CanonicalWorld Λ)
    {φ : IRIFormula K} (hign : φ.ign ∈ s.1) :
    ∃ t : CanonicalWorld Λ, (s, t) ∈ canonicalRel Λ ∧ φ ∈ t.1 := by
  have hcons : IsConsistent Λ (insert φ (canonicalBoxSet s)) := by
    refine isConsistent_insert_of_not_proves_neg fun hp ↦ ?_
    let d := (φ.neg.and φ.neg.neg).neg
    rcases hp.exists_fin_theoremOf_conjFinOr_imp d with ⟨n, χ, hχ, hthm⟩
    have hconj : conjFinOr d χ ∈ canonicalBoxSet s := by
      cases n with
      | zero => exact theoremOf_mem_canonicalBoxSet s (.taut (isPropTautology_not_and_neg φ.neg))
      | succ m => exact conjFin_mem_canonicalBoxSet s (Nat.succ_pos m) hχ
    have hnegBox : φ.neg ∈ canonicalBoxSet s := imp_mem_canonicalBoxSet s hthm hconj
    have horSelf : ((φ.neg.or φ.neg).iff φ.neg).IsPropTautology := fun v ↦ by
      simp only [evalProp_iff, evalProp_or]; cases φ.neg.evalProp v <;> rfl
    have hre := s.2.mem_of_theoremOf ((TheoremOf.taut horSelf).reI)
    have hnegIgn := (s.2.iff_mem_iff _ _).mp (s.2.mem_of_theoremOf (.ignEqu φ)) |>.mp hign
    exact s.2.not_mem_of_neg_mem (hnegBox φ.neg) ((s.2.iff_mem_iff _ _).mp hre |>.mpr hnegIgn)
  rcases exists_isMaximalConsistent_superset hcons with ⟨M, hsub, hM⟩
  exact ⟨⟨M, hM⟩, mem_canonicalRel_iff.mpr fun ψ hψ ↦ hsub (Set.mem_insert_of_mem φ hψ),
    hsub (Set.mem_insert φ _)⟩

/-- Kuhn's canonical $R^c$-witness lemma: if $\mathit{I}\varphi \in s$, then $s$ admits both an
$R^c$-successor containing $\varphi$ and an $R^c$-successor omitting $\varphi$. -/
theorem exists_canonicalRel_of_ign_mem {Λ : Set (IRIFormula K)} {s : CanonicalWorld Λ}
    {φ : IRIFormula K} (hign : φ.ign ∈ s.1) :
    (∃ t : CanonicalWorld Λ, (s, t) ∈ canonicalRel Λ ∧ φ ∈ t.1) ∧
      (∃ u : CanonicalWorld Λ, (s, u) ∈ canonicalRel Λ ∧ φ ∉ u.1) := by
  have hnegIgn := (s.2.iff_mem_iff _ _).mp (s.2.mem_of_theoremOf (.ignEqu φ)) |>.mp hign
  rcases exists_canonicalRel_mem_of_ign_mem s hnegIgn with ⟨u, hsu, hnegu⟩
  exact ⟨exists_canonicalRel_mem_of_ign_mem s hign, ⟨u, hsu, u.2.not_mem_of_neg_mem hnegu⟩⟩

/-- Kuhn's canonical $R^c$-forward lemma: if $s$ has $R^c$-successors $t$ and $u$ with
$\varphi \in t$ and $\varphi \notin u$, then $\mathit{I}\varphi \in s$. -/
theorem ign_mem_of_canonicalRel_witnesses {Λ : Set (IRIFormula K)} {s t u : CanonicalWorld Λ}
    {φ : IRIFormula K} (hst : (s, t) ∈ canonicalRel Λ) (hsu : (s, u) ∈ canonicalRel Λ)
    (hφt : φ ∈ t.1) (hφu : φ ∉ u.1) : φ.ign ∈ s.1 := by
  have hnot₁ : ¬ ∀ ψ : IRIFormula K, (φ.or ψ).ign.neg ∈ s.1 :=
    fun hall ↦ hφu (mem_canonicalRel_iff.mp hsu φ hall)
  have hnot₂ : ¬ ∀ χ : IRIFormula K, (φ.neg.or χ).ign.neg ∈ s.1 :=
    fun hall ↦ t.2.not_mem_of_neg_mem (mem_canonicalRel_iff.mp hst φ.neg hall) hφt
  push Not at hnot₁ hnot₂; rcases hnot₁ with ⟨ψ, hψ⟩; rcases hnot₂ with ⟨χ, hχ⟩
  have h₁ : (φ.or ψ).ign ∈ s.1 :=
    Classical.byContradiction fun h ↦ hψ ((s.2.neg_mem_iff_not_mem _).mpr h)
  have h₂ : (φ.neg.or χ).ign ∈ s.1 :=
    Classical.byContradiction fun h ↦ hχ ((s.2.neg_mem_iff_not_mem _).mpr h)
  exact (s.2.imp_mem_iff _ _).mp (s.2.mem_of_theoremOf (.ignDis φ ψ χ))
    ((s.2.and_mem_iff _ _).mpr ⟨h₁, h₂⟩)

/-- Parametric canonical inductive step for Rumsfeld ignorance $\mathit{I}^R\varphi$ under an
arbitrary first accessibility relation $R$ on `CanonicalWorld Λ`. -/
theorem satisfies_rumsIgn_canonical_iff {Λ : Set (IRIFormula K)}
    {R : SetRel (CanonicalWorld Λ) (CanonicalWorld Λ)} {φ : IRIFormula K}
    (hih : ∀ w : CanonicalWorld Λ,
      φ.ign.Satisfies R (canonicalRumsRel Λ) (canonicalVal Λ) w ↔ φ.ign ∈ w.1)
    (s : CanonicalWorld Λ) :
    φ.rumsIgn.Satisfies R (canonicalRumsRel Λ) (canonicalVal Λ) s ↔ φ.rumsIgn ∈ s.1 := by
  rw [satisfies_rumsIgn, hih s]
  refine ⟨?_, fun hr ↦ ?_⟩
  · rintro ⟨hign, t, hst, ht_not⟩; rw [hih t] at ht_not
    exact Classical.byContradiction fun hnotR ↦ ht_not (mem_canonicalRumsRel_iff.mp hst φ
      ((s.2.and_mem_iff _ _).mpr ⟨(s.2.neg_mem_iff_not_mem _).mpr hnotR, hign⟩))
  · refine ⟨(s.2.imp_mem_iff _ _).mp (s.2.mem_of_theoremOf (.rumsIgnImpIgn φ)) hr, ?_⟩
    let Γ₀ : Set (IRIFormula K) :=
      {ψ | ∃ χ : IRIFormula K, χ.rumsIgn.neg.and χ.ign ∈ s.1 ∧ ψ = χ.ign}
    have hcons : IsConsistent Λ (insert φ.ign.neg Γ₀) := by
      refine isConsistent_insert_neg_of_not_proves fun hp ↦ ?_
      let d := (φ.and φ.neg).neg
      rcases hp.exists_fin_theoremOf_conjFinOr_imp d with ⟨n, α, hα, hthm⟩
      let χ : Fin n → IRIFormula K := fun i ↦ Classical.choose (hα i)
      have hχ_mem : ∀ i : Fin n, (χ i).rumsIgn.neg.and (χ i).ign ∈ s.1 :=
        fun i ↦ (Classical.choose_spec (hα i)).1
      have hα_eq : α = fun i ↦ (χ i).ign := funext fun i ↦ (Classical.choose_spec (hα i)).2
      rw [hα_eq] at hthm
      have hd : d ∈ s.1 := s.2.mem_of_theoremOf (.taut (isPropTautology_not_and_neg φ))
      have hconj : conjFinOr d (fun i ↦ (χ i).rumsIgn.neg.and (χ i).ign) ∈ s.1 :=
        (s.2.conjFinOr_mem_iff d _).mpr ⟨fun _ ↦ hd, hχ_mem⟩
      exact s.2.not_mem_of_neg_mem
        ((s.2.imp_mem_iff _ _).mp (s.2.mem_of_theoremOf (TheoremOf.rMIX χ φ hthm)) hconj) hr
    rcases exists_isMaximalConsistent_superset hcons with ⟨M, hsub, hM⟩
    refine ⟨⟨M, hM⟩, mem_canonicalRumsRel_iff.mpr fun χ hχ ↦
      hsub (Set.mem_insert_of_mem _ ⟨χ, hχ, rfl⟩), ?_⟩
    rw [hih ⟨M, hM⟩]; exact hM.not_mem_of_neg_mem (hsub (Set.mem_insert _ _))

/-- Parametric Truth Lemma on $(S^c_\Lambda, R^c, R^{\bullet c}, V^c)$ proved by well-founded
induction along $<^S_d$ (`LtDepthSize`). -/
theorem satisfies_canonical_iff {Λ : Set (IRIFormula K)} (s : CanonicalWorld Λ)
    (φ : IRIFormula K) :
    φ.Satisfies (canonicalRel Λ) (canonicalRumsRel Λ) (canonicalVal Λ) s ↔ φ ∈ s.1 := by
  induction φ using wellFounded_ltDepthSize.induction generalizing s with
  | h φ ih =>
    cases φ with
    | var k => exact mem_canonicalVal_iff
    | neg ψ => rw [satisfies_neg, ih ψ (ltDepthSize_neg ψ) s, s.2.neg_mem_iff_not_mem]
    | and ψ₁ ψ₂ =>
      rw [satisfies_and, ih ψ₁ (ltDepthSize_and_left ψ₁ ψ₂) s,
        ih ψ₂ (ltDepthSize_and_right ψ₁ ψ₂) s, s.2.and_mem_iff]
    | ign ψ =>
      rw [satisfies_ign]
      have hψ : ∀ w : CanonicalWorld Λ,
          ψ.Satisfies (canonicalRel Λ) (canonicalRumsRel Λ) (canonicalVal Λ) w ↔ ψ ∈ w.1 :=
        fun w ↦ ih ψ (ltDepthSize_ign ψ) w
      simp only [hψ]
      exact ⟨fun ⟨⟨t, hst, ht⟩, ⟨u, hsu, hu⟩⟩ ↦ ign_mem_of_canonicalRel_witnesses hst hsu ht hu,
        exists_canonicalRel_of_ign_mem⟩
    | rumsIgn ψ =>
      exact satisfies_rumsIgn_canonical_iff (fun w ↦ ih ψ.ign (ltDepthSize_ign_rumsIgn ψ) w) s

/-- The canonical world carrier of $\mathbb{IRIK}$ ($\Lambda = \emptyset$) is nonempty. -/
instance instNonemptyIRIKCanonicalWorld : Nonempty (CanonicalWorld (∅ : Set (IRIFormula K))) :=
  let ⟨M, _, hM⟩ :=
    exists_isMaximalConsistent_superset (isIRIKConsistent_iff.mp isIRIKConsistent_empty)
  ⟨⟨M, hM⟩⟩

/-- Lindenbaum's Lemma for $\mathbb{IRIK}$: every $\mathbb{IRIK}$-consistent set extends to a
maximal $\mathbb{IRIK}$-consistent set. -/
theorem exists_isIRIKMaximalConsistent_superset {Γ : Set (IRIFormula K)}
    (hcons : IsIRIKConsistent Γ) : ∃ M : Set (IRIFormula K), Γ ⊆ M ∧ IsIRIKMaximalConsistent M := by
  rcases exists_isMaximalConsistent_superset (isIRIKConsistent_iff.mp hcons) with ⟨M, hsub, hM⟩
  exact ⟨M, hsub, isIRIKMaximalConsistent_iff.mpr hM⟩

/-- Truth Lemma for the canonical bi-model of $\mathbb{IRIK}$:
$\mathcal{M}^c, s \models \varphi \iff \varphi \in s$. -/
theorem satisfies_canonical_irik_iff (s : CanonicalWorld (∅ : Set (IRIFormula K)))
    (φ : IRIFormula K) :
    φ.Satisfies (canonicalRel ∅) (canonicalRumsRel ∅) (canonicalVal ∅) s ↔ φ ∈ s.1 :=
  satisfies_canonical_iff s φ

/-- Downward universe transport for semantic entailment over proper bi-frames from `max u w` to
`u` via `Equiv.ulift`. -/
theorem EntailsOverProperBiFrames.of_ulift {Γ : Set (IRIFormula K)} {φ : IRIFormula K}
    (h : EntailsOverProperBiFrames.{u, max u w} Γ φ) : EntailsOverProperBiFrames.{u, u} Γ φ := by
  rw [entailsOverProperBiFrames_iff] at h ⊢
  intro W _ R Rb hsub V s hΓ
  let e : ULift.{w, u} W ≃ W := Equiv.ulift
  have hΓ' : SatisfiesSet (relComap e R) (relComap e Rb) (comapVal e V) (ULift.up s) Γ :=
    (satisfiesSet_equiv_iff e R Rb V (ULift.up s) Γ).mpr hΓ
  exact (satisfies_equiv_iff e R Rb V (ULift.up s) φ).mp
    (h (ULift.{w, u} W) (relComap e R) (relComap e Rb) (relComap_mono e hsub)
      (comapVal e V) (ULift.up s) hΓ')

/-- Soundness and Strong Completeness of $\mathbb{IRIK}$ over the class of all proper bi-frames:
$\Gamma \vdash_{\mathbb{IRIK}} \varphi \iff \Gamma \models_{\mathrm{prop}} \varphi$. -/
theorem irikProves_iff_entailsOverProperBiFrames {Γ : Set (IRIFormula K)} {φ : IRIFormula K} :
    IRIKProves Γ φ ↔ EntailsOverProperBiFrames.{u, u} Γ φ := by
  refine ⟨IRIKProves.entailsOverProperBiFrames, fun hent ↦ ?_⟩
  rw [irikProves_iff]; by_contra hnot
  rcases exists_isMaximalConsistent_superset (isConsistent_insert_neg_of_not_proves hnot) with
    ⟨M, hsub, hM⟩
  let s : CanonicalWorld (∅ : Set (IRIFormula K)) := ⟨M, hM⟩
  have hΓ : SatisfiesSet (canonicalRel ∅) (canonicalRumsRel ∅) (canonicalVal ∅) s Γ :=
    satisfiesSet_iff.mpr fun ψ hψ ↦
      (satisfies_canonical_irik_iff s ψ).mpr (hsub (Set.mem_insert_of_mem _ hψ))
  have hφ := entailsOverProperBiFrames_iff.mp hent (CanonicalWorld ∅) (canonicalRel ∅)
    (canonicalRumsRel ∅) canonicalRel_subset_canonicalRumsRel_irik (canonicalVal ∅) s hΓ
  exact hM.not_mem_of_neg_mem (hsub (Set.mem_insert _ _))
    ((satisfies_canonical_irik_iff s φ).mp hφ)

/-- Universe-polymorphic Strong Completeness of $\mathbb{IRIK}$ over proper bi-frames in
`Type (max u w)`. -/
theorem irikProves_iff_entailsOverProperBiFrames_ulift {Γ : Set (IRIFormula K)}
    {φ : IRIFormula K} :
    IRIKProves Γ φ ↔ EntailsOverProperBiFrames.{u, max u w} Γ φ :=
  ⟨IRIKProves.entailsOverProperBiFrames,
    fun h ↦ irikProves_iff_entailsOverProperBiFrames.mpr h.of_ulift⟩

/-- Soundness and Completeness of $\mathbb{IRIK}$ derivability over proper bi-frames. -/
theorem irikDerivable_iff_validOverProperBiFrames {φ : IRIFormula K} :
    IRIKDerivable φ ↔ ValidOverProperBiFrames.{u, u} φ := by
  rw [← irikProves_empty_iff_irikDerivable, irikProves_iff_entailsOverProperBiFrames,
    entailsOverProperBiFrames_empty_iff]

/-- Universe-polymorphic Soundness and Completeness of $\mathbb{IRIK}$ derivability over proper
bi-frames in `Type (max u w)`. -/
theorem irikDerivable_iff_validOverProperBiFrames_ulift {φ : IRIFormula K} :
    IRIKDerivable φ ↔ ValidOverProperBiFrames.{u, max u w} φ := by
  rw [← irikProves_empty_iff_irikDerivable, irikProves_iff_entailsOverProperBiFrames_ulift,
    entailsOverProperBiFrames_empty_iff]

end CanonicalModelAndCompleteness

end IRIFormula

end Papers.arxiv_2507_17776
