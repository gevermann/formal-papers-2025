module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Borja Sierra Miranda,
   "Provability Models", arXiv:2510.06696, https://arxiv.org/abs/2510.06696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06696.Interpretability
public import Papers.arxiv_2510_06696.Construction

/-!
# Construction, Decidability, and Finitary Completeness of ILM Provability Models

Formalization of §5.3 (*Decidability of Provability models for $\mathbf{ILM}$*) of *Provability
Models* by Mojtaba Mojtahedi and Borja Sierra Miranda (`arXiv:2510.06696`):

- **Purely modal uniform pre-interpolation for `L_▷`**: `preInterpolantILM`,
  `isPurelyModalILM_preInterpolantILM`, `derivesCL_preInterpolantILM_imp`, and
  `derivesCL_imp_preInterpolantILM`.
- **Recursive generation on converse well-founded trees (Theorem `bases-ilm`)**:
  `generatedILMModel`, `generatedILMModel_isProvabilityModel`, `generatedILMModel_hasNec`,
  `generatedILMModel_isSubmodel`, `generatedILMModel_local_minimal`, `generatedILMModel_minimal`
  (repaired `⊆`-minimality), and `bases_ilm_no_minimum_counterexample` witnessing that no global
  minimum `ILM` provability model with necessitation exists for `emptyFin3ILMPreModel`.
- **Computable decidability for bi-finite pre-models (Theorem `bases-ilm`, decidability part)**:
  `valid_boxIter_card_bot_ILM`, `decideILMGeneratedProves`, `decideILMGeneratedSatisfies`, and
  their soundness/completeness theorems using a finite $\mathbf{ILM}_n$-representative list `X`.
- **Completeness for finitary `ILM` provability models (Theorem `completeness-ilm-finitary`)**:
  `IsFinitaryILM`, `completeness_ILM_finitary`, and the non-vacuity witness
  `fin3ILMFinitary_nonvacuity`.

All results use standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2510_06696

universe u v

open ModalLogic ModalLogic.InterpretabilityFormula

/-! ### Purely modal uniform pre-interpolation for `L_▷` -/

section PreInterpolationILM

variable {P : Type*}

private lemma propEval_eq_of_isPurelyModalILM {φ : InterpretabilityFormula P}
    (hpm : IsPurelyModalILM φ) (v₁ v₂ : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v₁ r φ = propEval v₂ r φ := by
  induction φ with
  | var _ => exact False.elim hpm
  | bot | rhd _ _ => rfl
  | imp _ _ ih₁ ih₂ => simp only [propEval_imp, ih₁ hpm.1, ih₂ hpm.2]

private lemma propEval_conjList_ILM (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (l : List (InterpretabilityFormula P)) :
    propEval v r (conjList l) = l.all (propEval v r) := by
  induction l with
  | nil => simp [conjList_nil]
  | cons a t ih => simp [conjList_cons, propEval_and, ih]

/-- List of propositional variables occurring outside any `▷` operator in `φ`. -/
def unboxedVarListILM : InterpretabilityFormula P → List P
  | .var p => [p]
  | .bot | .rhd _ _ => []
  | .imp φ ψ => unboxedVarListILM φ ++ unboxedVarListILM ψ

/-- Substitution of `θ` for all unboxed occurrences of `p` in `φ` (leaving `▷`-subformulas
unchanged). -/
def substUnboxedVarILM [DecidableEq P] (p : P) (θ : InterpretabilityFormula P) :
    InterpretabilityFormula P → InterpretabilityFormula P
  | .var q => if q = p then θ else .var q
  | .bot => .bot
  | .imp φ ψ => .imp (substUnboxedVarILM p θ φ) (substUnboxedVarILM p θ ψ)
  | .rhd φ ψ => .rhd φ ψ

/-- Single-atom elimination step `φ[p := ⊤] ∧ φ[p := ⊥]`. -/
def preInterpolantStepILM [DecidableEq P] (p : P) (φ : InterpretabilityFormula P) :
    InterpretabilityFormula P :=
  (substUnboxedVarILM p top φ).and (substUnboxedVarILM p bot φ)

/-- Computable purely modal uniform pre-interpolant `φ*` in `L_▷`. -/
def preInterpolantILM [DecidableEq P] (φ : InterpretabilityFormula P) :
    InterpretabilityFormula P :=
  (unboxedVarListILM φ).foldr preInterpolantStepILM φ

private lemma propEval_substUnboxedVarILM [DecidableEq P] (p : P)
    (θ φ : InterpretabilityFormula P) (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v r (substUnboxedVarILM p θ φ) =
      propEval (Function.update v p (propEval v r θ)) r φ := by
  induction φ with
  | var q => by_cases hq : q = p <;> simp [substUnboxedVarILM, hq]
  | bot | rhd _ _ => simp [substUnboxedVarILM]
  | imp _ _ ih₁ ih₂ => simp [substUnboxedVarILM, ih₁, ih₂]

private lemma propEval_foldr_preInterpolantStepILM [DecidableEq P] (l : List P)
    (φ : InterpretabilityFormula P) (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v r (l.foldr preInterpolantStepILM φ) = true ↔
      ∀ v' : P → Bool, (∀ p, p ∉ l → v' p = v p) → propEval v' r φ = true := by
  induction l generalizing v with
  | nil =>
    exact ⟨fun h v' hv' ↦ (funext fun p ↦ hv' p (by simp)).symm ▸ h, fun h ↦ h v (by simp)⟩
  | cons a l ih =>
    simp only [List.foldr_cons, preInterpolantStepILM, propEval_and, Bool.and_eq_true,
      propEval_substUnboxedVarILM, propEval_top, propEval_bot, ih]
    have hrest : ∀ {b : Bool} {v' : P → Bool},
        (∀ p, p ∉ l → v' p = Function.update v a b p) →
        ∀ p, p ∉ a :: l → v' p = v p := fun hv' p hp ↦ by
      have hpa : p ≠ a := fun h ↦ hp (by simp [h])
      simpa [Function.update_of_ne hpa] using hv' p (fun hm ↦ hp (by simp [hm]))
    refine ⟨fun ⟨ht, hf⟩ v' hv' ↦ ?_,
      fun h ↦ ⟨fun _ hv' ↦ h _ (hrest hv'), fun _ hv' ↦ h _ (hrest hv')⟩⟩
    have hupd : ∀ p, p ∉ l → v' p = Function.update v a (v' a) p := fun p hp ↦ by
      by_cases hpa : p = a
      · simp [hpa]
      · rw [Function.update_of_ne hpa]; exact hv' p (by simp [hpa, hp])
    cases ha : v' a
    · exact hf v' (ha ▸ hupd)
    · exact ht v' (ha ▸ hupd)

private lemma propEval_eq_of_eq_on_unboxedVarListILM (φ : InterpretabilityFormula P)
    {v₁ v₂ : P → Bool} (h : ∀ p ∈ unboxedVarListILM φ, v₁ p = v₂ p)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v₁ r φ = propEval v₂ r φ := by
  induction φ with
  | var p => exact h p (by simp [unboxedVarListILM])
  | bot | rhd _ _ => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [propEval_imp, ih₁ (fun p hp ↦ h p (by simp [unboxedVarListILM, hp])),
      ih₂ (fun p hp ↦ h p (by simp [unboxedVarListILM, hp]))]

private lemma unboxedVarListILM_substUnboxedVarILM [DecidableEq P] (p : P)
    {θ : InterpretabilityFormula P} (hθ : unboxedVarListILM θ = [])
    (φ : InterpretabilityFormula P) :
    ∀ q ∈ unboxedVarListILM (substUnboxedVarILM p θ φ), q ∈ unboxedVarListILM φ ∧ q ≠ p := by
  induction φ with
  | var a =>
    intro q hq
    by_cases ha : a = p
    · simp [substUnboxedVarILM, ha, hθ] at hq
    · simp only [substUnboxedVarILM, ha, ↓reduceIte, unboxedVarListILM, List.mem_singleton] at hq
      subst hq; exact ⟨by simp [unboxedVarListILM], ha⟩
  | bot | rhd _ _ => intro q hq; simp [substUnboxedVarILM, unboxedVarListILM] at hq
  | imp _ _ ih₁ ih₂ =>
    intro q hq
    simp only [substUnboxedVarILM, unboxedVarListILM, List.mem_append] at hq ⊢
    exact hq.elim (fun h ↦ ⟨Or.inl (ih₁ q h).1, (ih₁ q h).2⟩)
      (fun h ↦ ⟨Or.inr (ih₂ q h).1, (ih₂ q h).2⟩)

private lemma isPurelyModalILM_of_unboxedVarListILM_nil {φ : InterpretabilityFormula P}
    (h : unboxedVarListILM φ = []) : IsPurelyModalILM φ := by
  induction φ with
  | var _ => simp [unboxedVarListILM] at h
  | bot | rhd _ _ => trivial
  | imp _ _ ih₁ ih₂ =>
    simp only [unboxedVarListILM, List.append_eq_nil_iff] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `preInterpolantILM φ` is purely modal in `L_▷`. -/
theorem isPurelyModalILM_preInterpolantILM [DecidableEq P] (φ : InterpretabilityFormula P) :
    IsPurelyModalILM (preInterpolantILM φ) := by
  have hsub : ∀ (l : List P) (ψ : InterpretabilityFormula P),
      ∀ q ∈ unboxedVarListILM (l.foldr preInterpolantStepILM ψ),
        q ∈ unboxedVarListILM ψ ∧ q ∉ l := by
    intro l ψ
    induction l with
    | nil => intro q hq; exact ⟨hq, by simp⟩
    | cons a l ih =>
      intro q hq
      simp only [List.foldr_cons, preInterpolantStepILM, and_def, neg_def,
        unboxedVarListILM, List.mem_append, List.not_mem_nil, or_false] at hq
      have htop : unboxedVarListILM (top : InterpretabilityFormula P) = [] := by
        simp [top_def, neg_def, unboxedVarListILM]
      have hbot : unboxedVarListILM (bot : InterpretabilityFormula P) = [] := rfl
      rcases hq with h1 | h2
      · have h' := unboxedVarListILM_substUnboxedVarILM a htop _ q h1
        exact ⟨(ih q h'.1).1, by simp [h'.2, (ih q h'.1).2]⟩
      · have h' := unboxedVarListILM_substUnboxedVarILM a hbot _ q h2
        exact ⟨(ih q h'.1).1, by simp [h'.2, (ih q h'.1).2]⟩
  refine isPurelyModalILM_of_unboxedVarListILM_nil
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ ?_)
  have ⟨h1, h2⟩ := hsub (unboxedVarListILM φ) φ q hq
  exact h2 h1

/-- Classical implication `φ* → φ` in `L_▷`. -/
theorem derivesCL_preInterpolantILM_imp [DecidableEq P] (φ : InterpretabilityFormula P) :
    DerivesCL ∅ ((preInterpolantILM φ).imp φ) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    rw [propEval_imp_eq_true_iff]
    intro h
    exact (propEval_foldr_preInterpolantStepILM (unboxedVarListILM φ) φ v r).mp h v (fun _ _ ↦ rfl)

/-- Universal property of `preInterpolantILM`: any purely modal `B` implying `φ` in `CL` implies
`preInterpolantILM φ`. -/
theorem derivesCL_imp_preInterpolantILM [DecidableEq P] {B φ : InterpretabilityFormula P}
    (hB : IsPurelyModalILM B) (himp : DerivesCL ∅ (B.imp φ)) :
    DerivesCL ∅ (B.imp (preInterpolantILM φ)) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    rw [propEval_imp_eq_true_iff]
    intro hBv
    refine (propEval_foldr_preInterpolantStepILM (unboxedVarListILM φ) φ v r).mpr fun v' _ ↦ ?_
    have himp' := himp.sound v' r (fun _ hm ↦ hm.elim)
    rw [propEval_imp_eq_true_iff] at himp'
    exact himp' ((propEval_eq_of_isPurelyModalILM hB v' v r).trans hBv)

end PreInterpolationILM

/-! ### Recursive generation of `ILM` provability models on cwf trees (§5.3, Theorem `bases-ilm`) -/

section BasesILM

variable {W P : Type*}

/-- One recursive step computing the base axiom set of `generatedILMModel` at `w`. -/
noncomputable def generatedILMBaseStep (M : ILMProvabilityPreModel W P) (w : W)
    (recTh : ∀ z, TrueDep M.rel w z → PropTheory (InterpretabilityFormula P)) :
    Set (InterpretabilityFormula P) :=
  let _ := Classical.propDecidable
  {φ | (M.theory w).Proves φ} ∪
  {φ | IsPurelyModalILM φ ∧
    ∃ p : W, ImmediatePred M.rel p w ∧
      ∀ v : W, relPlus M.rel p v →
        ILMProvabilityPreModel.Satisfies
          { nonempty := M.nonempty, rel := M.rel
            theory := fun z ↦ if h : TrueDep M.rel w z then recTh z h else M.theory z
            val := M.val } v φ} ∪
  {φ | IsTautology φ}

/-- One recursive step computing the theory of `generatedILMModel` at `w`. -/
noncomputable def generatedILMTheoryStep (M : ILMProvabilityPreModel W P) (w : W)
    (recTh : ∀ z, TrueDep M.rel w z → PropTheory (InterpretabilityFormula P)) :
    PropTheory (InterpretabilityFormula P) :=
  let _ := Classical.propDecidable
  if M.Accessible w then
    let Γ := generatedILMBaseStep M w recTh
    { axioms := Γ ∪ (box '' Γ), rules := mpOnlyRulesILM P }
  else M.theory w

/-- Recursive world-theory assignment of `generatedILMModel` via `TrueDep`-recursion. -/
noncomputable def generatedILMTheory (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) : W → PropTheory (InterpretabilityFormula P) :=
  WellFounded.fix (r := fun u v ↦ TrueDep M.rel v u) (cwf_trueDep hTree hCwf)
    (generatedILMTheoryStep M)

/-- The `ILM` provability model `M̄` generated from a cwf tree pre-model `M` (Theorem
`bases-ilm`, `K-seman.tex:1829-1844`). -/
noncomputable def generatedILMModel (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) : ILMProvabilityPreModel W P where
  nonempty := M.nonempty
  rel := M.rel
  theory := generatedILMTheory M hTree hCwf
  val := M.val

@[simp] lemma generatedILMModel_rel (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) : (generatedILMModel M hTree hCwf).rel = M.rel := rfl
@[simp] lemma generatedILMModel_val (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) : (generatedILMModel M hTree hCwf).val = M.val := rfl

/-- Base axiom set `Γ_w` at an accessible world `w` of `generatedILMModel`. -/
def generatedILMBase (M : ILMProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) (w : W) : Set (InterpretabilityFormula P) :=
  {φ | (M.theory w).Proves φ} ∪
  {φ | IsPurelyModalILM φ ∧ (generatedILMModel M hTree hCwf).SatisfiesPlus w φ} ∪
  {φ | IsTautology φ}

/-- Exact unfolding of `(generatedILMModel M hTree hCwf).theory w` at an accessible world `w`. -/
theorem generatedILMModel_theory_of_accessible (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) {w : W} (hw : M.Accessible w) :
    (generatedILMModel M hTree hCwf).theory w =
      { axioms := generatedILMBase M hTree hCwf w ∪ (box '' generatedILMBase M hTree hCwf w)
        rules := mpOnlyRulesILM P } := by
  have hfix : generatedILMTheory M hTree hCwf w =
      generatedILMTheoryStep M w (fun z _ ↦ generatedILMTheory M hTree hCwf z) :=
    WellFounded.fix_eq (r := fun u v ↦ TrueDep M.rel v u) (cwf_trueDep hTree hCwf)
      (generatedILMTheoryStep M) w
  change generatedILMTheory M hTree hCwf w = _
  rw [hfix]
  unfold generatedILMTheoryStep
  simp only [hw, ↓reduceIte]
  have hbase : generatedILMBaseStep M w (fun z _ ↦ generatedILMTheory M hTree hCwf z) =
      generatedILMBase M hTree hCwf w := by
    ext φ
    simp only [generatedILMBaseStep, generatedILMBase, Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr (or_congr Iff.rfl (and_congr_right fun hpm ↦ ?_)) Iff.rfl
    rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred
      (M := generatedILMModel M hTree hCwf) hCwf]
    refine exists_congr fun p ↦ and_congr_right fun hpw ↦ forall_congr' fun v ↦
      imp_congr_right fun hpv ↦ ?_
    apply ILMProvabilityPreModel.satisfies_congr_of_isPurelyModal
    · intro _; exact Iff.rfl
    · intro z hvz
      have hdep : TrueDep M.rel w z := trueDep_of_immediatePred_relPlus_rel hpw hpv hvz
      dsimp only [generatedILMModel]
      simp only [hdep, ↓reduceDIte]
      exact PropTheory.TheoryEquiv.refl _
    · exact hpm
  simp only [hbase]

/-- At an inaccessible (root) world `w`, `generatedILMModel` preserves `M.theory w`. -/
theorem generatedILMModel_theory_of_not_accessible (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) {w : W}
    (hw : ¬ M.Accessible w) :
    (generatedILMModel M hTree hCwf).theory w = M.theory w := by
  have hfix : generatedILMTheory M hTree hCwf w =
      generatedILMTheoryStep M w (fun z _ ↦ generatedILMTheory M hTree hCwf z) :=
    WellFounded.fix_eq (r := fun u v ↦ TrueDep M.rel v u) (cwf_trueDep hTree hCwf)
      (generatedILMTheoryStep M) w
  change generatedILMTheory M hTree hCwf w = M.theory w
  rw [hfix]
  unfold generatedILMTheoryStep
  simp only [hw, ↓reduceIte]

/-- Theorem `bases-ilm` (part 1a): `generatedILMModel M hTree hCwf` is an `ILM` provability
model. -/
theorem generatedILMModel_isProvabilityModel (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedILMModel M hTree hCwf).IsProvabilityModel := by
  refine ⟨fun w hw ↦ ⟨fun φ ψ himp hφ ↦ ?_, fun φ ht ↦ ?_⟩, fun w φ hpm hplus ↦ ?_⟩
  · have hth := generatedILMModel_theory_of_accessible M hTree hCwf hw
    exact PropTheory.Proves.rule (r := mpRuleILM φ ψ) (by rw [hth]; exact ⟨φ, ψ, rfl⟩)
      fun χ hχ ↦ by
        rw [mem_mpRuleILM_premises_iff] at hχ
        rcases hχ with rfl | rfl
        · exact hφ
        · exact himp
  · exact PropTheory.Proves.ax (by
      rw [generatedILMModel_theory_of_accessible M hTree hCwf hw]
      exact Or.inl (Or.inr ht))
  · have hw : M.Accessible w := let ⟨u, huw, _⟩ := hplus; ⟨u, huw⟩
    exact PropTheory.Proves.ax (by
      rw [generatedILMModel_theory_of_accessible M hTree hCwf hw]
      exact Or.inl (Or.inl (Or.inr ⟨hpm, hplus⟩)))

private lemma preserves_neg_bot_iff_proves {T : PropTheory (InterpretabilityFormula P)}
    (hcl : T.IsClassicILM) (hnec : T.HasNecILM) (A : InterpretabilityFormula P) :
    Preserves (PiSet P) T A.neg bot ↔ T.Proves A := by
  rw [preserves_piSet_iff]
  constructor
  · intro hpres
    have hbotImp : T.Proves (bot.imp bot.diamond) := hcl.proves_of_propEval fun _ _ ↦ by simp
    have hnegImp : T.Proves (A.neg.imp bot.diamond) := hpres bot hbotImp
    have hboxTop : T.Proves bot.neg.box := hnec bot.neg (hcl.proves_of_propEval fun _ _ ↦ by simp)
    exact hcl.proves_of_derivesCL (Γ := {A.neg.imp bot.diamond, bot.neg.box})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have h1 := hΓ (A.neg.imp bot.diamond) (by simp)
        have h2 := hΓ bot.neg.box (by simp)
        rw [diamond_def] at h1
        simp only [propEval_imp, propEval_neg] at h1
        cases hA : propEval v r A <;> simp_all)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hnegImp) (fun heq ↦ heq ▸ hboxTop))
  · intro hA E _
    exact hcl.proves_of_derivesCL (Γ := {A})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have h1 := hΓ A (by simp)
        simp only [propEval_imp, propEval_neg, h1, Bool.not_true, Bool.not_false, Bool.true_or])
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hA)

private lemma valid_axK_ilm_of_classic {M : ILMProvabilityPreModel W P} (hCl : M.IsClassic)
    (α β : InterpretabilityFormula P) :
    M.Valid ((box (α.imp β)).imp ((box α).imp (box β))) := fun w h1 h2 ↦ by
  rw [box_def, ILMProvabilityPreModel.satisfies_rhd] at h1 h2 ⊢
  intro u hwu E hE hbotE
  have h1' := h1 u hwu E hE hbotE
  have h2' := h2 u hwu E hE hbotE
  exact (hCl u ⟨w, hwu⟩).proves_of_derivesCL (Γ := {(α.imp β).neg.imp E, α.neg.imp E})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ ((α.imp β).neg.imp E) (by simp)
      have e2 := hΓ (α.neg.imp E) (by simp)
      simp only [propEval_imp, propEval_neg] at e1 e2 ⊢
      cases hα : propEval v r α <;> cases hβ : propEval v r β <;>
        cases hEv : propEval v r E <;> simp_all)
    (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ h1') (fun heq ↦ heq ▸ h2'))

/-- Theorem `bases-ilm` (part 1b): `generatedILMModel M hTree hCwf` has necessitation. -/
theorem generatedILMModel_hasNec (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedILMModel M hTree hCwf).HasNec := by
  let Mbar := generatedILMModel M hTree hCwf
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  intro w
  refine WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ M.Accessible w → (Mbar.theory w).HasNecILM) w ?_
  rintro w ih ⟨u₀, hu₀w⟩
  obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
  have hclW := hPM.1 w ⟨u₀, hu₀w⟩
  have hth := generatedILMModel_theory_of_accessible M hTree hCwf ⟨u₀, hu₀w⟩
  have hK : ∀ α β : InterpretabilityFormula P,
      (Mbar.theory w).Proves ((box (α.imp β)).imp ((box α).imp (box β))) := fun α β ↦
    hPM.2 w _ (by simp) ((valid_axK_ilm_of_classic hPM.1 α β).satisfiesPlus ⟨u₀, hu₀w⟩)
  have h4 : ∀ α : InterpretabilityFormula P,
      (Mbar.theory w).Proves ((box α).imp (box (box α))) := fun α ↦
    hPM.2 w _ (by simp) ⟨p, hpw.1, fun v hpv hbox z hvz ↦ by
      have hdep : TrueDep M.rel w z := trueDep_of_immediatePred_relPlus_rel hpw hpv hvz
      have hnecZ : (Mbar.theory z).HasNecILM := ih z hdep ⟨v, hvz⟩
      have hclZ : (Mbar.theory z).IsClassicILM := hPM.1 z ⟨v, hvz⟩
      have hαZ : (Mbar.theory z).Proves α :=
        (preserves_neg_bot_iff_proves hclZ hnecZ α).mp (hbox z hvz)
      exact (preserves_neg_bot_iff_proves hclZ hnecZ (box α)).mpr (hnecZ α hαZ)⟩
  intro φ hprov
  have hclD : DerivesCL (Mbar.theory w).axioms φ :=
    derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov
  clear hprov
  induction hclD with
  | @hyp ψ hψ =>
    rw [hth] at hψ
    rcases hψ with hb | ⟨χ, hχ, rfl⟩
    · exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨ψ, hb, rfl⟩)
    · exact hclW.1 _ _ (h4 χ) (PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨χ, hχ, rfl⟩))
  | axK α β =>
    exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨_, Or.inr (.axK α β), rfl⟩)
  | axS α β γ =>
    exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨_, Or.inr (.axS α β γ), rfl⟩)
  | axDNE α =>
    exact PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨_, Or.inr (.axDNE α), rfl⟩)
  | mp _ _ ih₁ ih₂ => exact hclW.1 _ _ (hclW.1 _ _ (hK _ _) ih₁) ih₂

/-- Theorem `bases-ilm` (part 2): `M` is a submodel of `generatedILMModel M hTree hCwf`. -/
theorem generatedILMModel_isSubmodel (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    M.IsSubmodel (generatedILMModel M hTree hCwf) := ⟨rfl, rfl, fun w φ hprov ↦ by
  by_cases hw : M.Accessible w
  · exact PropTheory.Proves.ax (by
      rw [generatedILMModel_theory_of_accessible M hTree hCwf hw]
      exact Or.inl (Or.inl (Or.inl hprov)))
  · rw [generatedILMModel_theory_of_not_accessible M hTree hCwf hw]; exact hprov⟩

/-- Local minimality: if `M'` extends `M` and agrees with `generatedILMModel M` on
`TrueDep`-successors of `w`, then `(generatedILMModel M).theory w ⊆ M'.theory w`. -/
theorem generatedILMModel_local_minimal (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {M' : ILMProvabilityPreModel W P} (hM' : M'.IsProvabilityModel) (hNec' : M'.HasNec)
    (hSub : M.IsSubmodel M') {w : W}
    (hAgree : ∀ z, TrueDep M.rel w z →
      ((generatedILMModel M hTree hCwf).theory z).TheoryEquiv (M'.theory z)) :
    ((generatedILMModel M hTree hCwf).theory w).TheorySub (M'.theory w) := by
  by_cases hw : M.Accessible w
  · have hw' : M'.Accessible w := by
      rcases hw with ⟨u, hu⟩
      exact ⟨u, hSub.1 ▸ hu⟩
    have hcl' := hM'.1 w hw'
    have hth := generatedILMModel_theory_of_accessible M hTree hCwf hw
    have hbase : ∀ ψ ∈ generatedILMBase M hTree hCwf w, (M'.theory w).Proves ψ := by
      rintro ψ ((hM | ⟨hpm, hplus⟩) | htaut)
      · exact hSub.2.2 w ψ hM
      · rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred
          (M := generatedILMModel M hTree hCwf) hCwf] at hplus
        rcases hplus with ⟨p, hpw, hall⟩
        refine hM'.2 w ψ hpm ⟨p, hSub.1 ▸ hpw.1, fun v hpv ↦ ?_⟩
        have hpvM : relPlus M.rel p v := hSub.1.symm ▸ hpv
        exact (ILMProvabilityPreModel.satisfies_congr_of_isPurelyModal
          (fun _ ↦ by rw [generatedILMModel_rel, hSub.1])
          (fun z hvz ↦ hAgree z (trueDep_of_immediatePred_relPlus_rel hpw hpvM hvz)) hpm).mp
          (hall v hpvM)
      · exact hcl'.2 ψ htaut
    intro φ hprov
    refine hcl'.proves_of_derivesCL
      (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov) fun ψ hψ ↦ ?_
    rw [hth] at hψ
    exact hψ.elim (hbase ψ) fun ⟨χ, hχ, heq⟩ ↦ heq ▸ hNec' w hw' χ (hbase χ hχ)
  · rw [generatedILMModel_theory_of_not_accessible M hTree hCwf hw]; exact hSub.2.2 w

/-- Theorem `bases-ilm` (part 3, repaired `⊆`-minimality): `generatedILMModel M hTree hCwf` is a
minimal `ILM` provability model with necessitation including `M`. -/
theorem generatedILMModel_minimal (M : ILMProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {M' : ILMProvabilityPreModel W P} (hM' : M'.IsProvabilityModel) (hNec' : M'.HasNec)
    (hSub : M.IsSubmodel M') (hLe : M'.IsSubmodel (generatedILMModel M hTree hCwf)) :
    (generatedILMModel M hTree hCwf).IsLIsomorphic M' :=
  ⟨hSub.1, hSub.2.1, fun w ↦ WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ ((generatedILMModel M hTree hCwf).theory w).TheoryEquiv (M'.theory w)) w
    fun w ih ↦ ⟨generatedILMModel_local_minimal M hTree hCwf hM' hNec' hSub ih, hLe.2.2 w⟩⟩

end BasesILM

/-! ### Decidability for bi-finite pre-models and Theorem `bases-ilm` counterexample (§5.3) -/

section DecidabilityILM

variable {W P : Type*}

private lemma derivesCL_conjList_intro_ILM {Γ : Set (InterpretabilityFormula P)}
    {l : List (InterpretabilityFormula P)} (h : ∀ ψ ∈ l, DerivesCL Γ ψ) :
    DerivesCL Γ (conjList l) :=
  (derivesCL_iff_propEval Γ (conjList l)).mpr fun v r hΓ ↦ by
    rw [propEval_conjList_ILM, List.all_eq_true]
    exact fun ψ hψ ↦ (h ψ hψ).sound v r hΓ

private lemma derivesCL_and_conjList_mem_ILM {l : List (InterpretabilityFormula P)}
    {ψ : InterpretabilityFormula P} (hψ : ψ ∈ l) (χ : InterpretabilityFormula P) :
    DerivesCL ∅ (((conjList l).and χ).imp ψ) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    simp only [propEval_imp, propEval_and, propEval_conjList_ILM, Bool.or_eq_true,
      Bool.not_eq_true']
    by_cases h : (l.all (propEval v r) && propEval v r χ) = true
    · exact Or.inr (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).1 ψ hψ)
    · exact Or.inl (Bool.eq_false_iff.mpr h)

private lemma derivesCL_exists_conjList_ILM {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (h : DerivesCL Γ φ) :
    ∃ l : List (InterpretabilityFormula P),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ DerivesCL ∅ ((conjList l).imp φ) := by
  obtain ⟨Δ, hΔ, hd⟩ := (derivesCL_iff_exists_finset Γ φ).mp h
  refine ⟨Δ.toList, fun ψ hψ ↦ hΔ (Finset.mem_toList.mp hψ),
    (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_⟩
  rw [propEval_imp_eq_true_iff, propEval_conjList_ILM, List.all_eq_true]
  intro hAll
  exact hd.sound v r fun ψ hψ ↦ hAll ψ (Finset.mem_toList.mpr hψ)

/-- Paper's decidability characterization for `ILM` (`K-seman.tex:1846-1848`): at an accessible
world `w` with finite theorem list `ax`, `T̄_w ⊢ A ↔ M̄, w ||⊨⁺ (⊞(⋀ ax) → A)*`. -/
theorem generatedILMModel_proves_iff_satisfiesPlus_preInterpolant_boxdot [DecidableEq P]
    {M : ILMProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {w : W} (hw : M.Accessible w) {ax : List (InterpretabilityFormula P)}
    (hax : ∀ φ, (M.theory w).Proves φ ↔ φ ∈ ax) (A : InterpretabilityFormula P) :
    ((generatedILMModel M hTree hCwf).theory w).Proves A ↔
      (generatedILMModel M hTree hCwf).SatisfiesPlus w
        (preInterpolantILM ((conjList ax).boxdot.imp A)) := by
  let Mbar := generatedILMModel M hTree hCwf
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  have hNec := generatedILMModel_hasNec M hTree hCwf
  have hclW := hPM.1 w hw
  have hconj : (Mbar.theory w).Proves (conjList ax) :=
    hclW.proves_of_derivesCL (Γ := {ψ | ψ ∈ ax})
      (derivesCL_conjList_intro_ILM fun _ h ↦ .hyp h)
      (fun ψ hψ ↦ (generatedILMModel_isSubmodel M hTree hCwf).2.2 w ψ ((hax ψ).mpr hψ))
  have hbd : (Mbar.theory w).Proves (conjList ax).boxdot :=
    hclW.proves_of_derivesCL (Γ := {conjList ax, box (conjList ax)})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        rw [boxdot_def, propEval_and, hΓ (conjList ax) (by simp), hΓ (box (conjList ax)) (by simp)]
        rfl)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hconj) (fun heq ↦ heq ▸ hNec w hw _ hconj))
  have htopP : Mbar.SatisfiesPlus w top := ILMProvabilityPreModel.Valid.satisfiesPlus
    (fun _ ↦ (ILMProvabilityPreModel.satisfies_top _ _).mpr trivial) hw
  have hproj : ∀ χ : InterpretabilityFormula P,
      DerivesCL ∅ ((χ.and (conjList ax).boxdot).imp χ) := fun χ ↦
    (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
      simp only [propEval_imp, propEval_and]
      cases propEval v r χ <;> cases propEval v r (conjList ax).boxdot <;> rfl
  refine ⟨fun hprov ↦ ?_, fun hplus ↦ hclW.1 _ _
    (hclW.1 _ _ (hclW.2 _ (derivesCL_preInterpolantILM_imp ((conjList ax).boxdot.imp A)))
      (hPM.2 w _ (isPurelyModalILM_preInterpolantILM _) hplus)) hbd⟩
  have hth := generatedILMModel_theory_of_accessible M hTree hCwf hw
  obtain ⟨l, hl, hd⟩ := derivesCL_exists_conjList_ILM
    (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov)
  have hstep : ∀ θ ∈ l, ∃ B : InterpretabilityFormula P, IsPurelyModalILM B ∧
      Mbar.SatisfiesPlus w B ∧ DerivesCL ∅ ((B.and (conjList ax).boxdot).imp θ) := fun θ hθl ↦ by
    have hθax := hl θ hθl; rw [hth] at hθax
    rcases hθax with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨χ, ((hM | ⟨hpm, hplus⟩) | ht), rfl⟩
    · refine ⟨top, by simp, htopP, (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_⟩
      have hmem := (derivesCL_and_conjList_mem_ILM ((hax θ).mp hM) (box (conjList ax))).sound v r
        (fun _ hm ↦ hm.elim)
      rw [boxdot_def]; simp only [propEval_imp, propEval_and, propEval_top, Bool.true_and] at hmem ⊢
      exact hmem
    · exact ⟨θ, hpm, hplus, hproj θ⟩
    · exact ⟨top, by simp, htopP, (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
        simp [(isTautology_iff_forall_propEval θ).mp ht v r]⟩
    · refine ⟨(box (conjList ax)).imp (box χ), by simp, ?_,
        (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
          rw [boxdot_def]; simp only [propEval_imp, propEval_and]
          cases propEval v r (box (conjList ax)) <;> cases propEval v r (box χ) <;>
            cases propEval v r (conjList ax) <;> rfl⟩
      rcases hw with ⟨u, huw⟩
      refine ⟨u, huw, fun v _ hbox ↦ ?_⟩
      rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec] at hbox ⊢
      intro z hvz
      exact (hPM.1 z ⟨v, hvz⟩).proves_of_derivesCL (Γ := {conjList ax})
        ((derivesCL_iff_propEval _ _).mpr fun v' r' hΓ ↦ by
          have hc := hΓ (conjList ax) (by simp)
          rw [propEval_conjList_ILM, List.all_eq_true] at hc
          exact hc χ ((hax χ).mp hM))
        (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hbox z hvz)
    · rcases hplus with ⟨u, huw, hall⟩
      refine ⟨box χ, by simp, ⟨u, huw, fun v huv ↦ ?_⟩, hproj (box χ)⟩
      rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      exact fun z hvz ↦ hPM.2 z χ hpm ⟨v, hvz, fun y hvy ↦ hall y (relPlus_trans huv hvy)⟩
    · rcases hw with ⟨u, huw⟩
      refine ⟨box χ, by simp, ⟨u, huw, fun v _ ↦ ?_⟩, hproj (box χ)⟩
      rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      exact fun z hvz ↦ (hPM.1 z ⟨v, hvz⟩).2 χ ht
  obtain ⟨u₀, hu₀w⟩ := hw
  obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
  have hexB : ∃ B : InterpretabilityFormula P, IsPurelyModalILM B ∧
      (∀ v, relPlus M.rel p v → Mbar.Satisfies v B) ∧
      DerivesCL ∅ (B.imp ((conjList ax).boxdot.imp (conjList l))) := by
    clear hd hl
    induction l with
    | nil =>
      exact ⟨top, by simp, fun _ _ ↦ (ILMProvabilityPreModel.satisfies_top _ _).mpr trivial,
        (derivesCL_iff_propEval ∅ _).mpr fun _ _ _ ↦ by simp⟩
    | cons θ l ih =>
      obtain ⟨B₁, hpm₁, hplus₁, hcl₁⟩ := hstep θ (by simp)
      obtain ⟨B₂, hpm₂, hall₂, hcl₂⟩ := ih (fun ψ hψ ↦ hstep ψ (by simp [hψ]))
      rw [ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred (M := Mbar) hCwf] at hplus₁
      rcases hplus₁ with ⟨p', hp'w, hall₁⟩
      obtain rfl : p' = p := immediatePred_unique hTree hp'w hpw
      refine ⟨B₁.and B₂, (isPurelyModalILM_and B₁ B₂).mpr ⟨hpm₁, hpm₂⟩,
        fun v hpv ↦ (ILMProvabilityPreModel.satisfies_and _ _ _ _).mpr ⟨hall₁ v hpv, hall₂ v hpv⟩,
        (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_⟩
      have e₁ := hcl₁.sound v r (fun _ h ↦ h.elim)
      have e₂ := hcl₂.sound v r (fun _ h ↦ h.elim)
      simp only [conjList_cons, propEval_imp, propEval_and] at e₁ e₂ ⊢
      cases h1 : propEval v r B₁ <;> cases h2 : propEval v r B₂ <;>
        cases h3 : propEval v r (conjList ax).boxdot <;> cases h4 : propEval v r θ <;>
        cases h5 : propEval v r (conjList l) <;> simp_all
  obtain ⟨B, hpmB, hallB, hBconj⟩ := hexB
  have hBimp : DerivesCL ∅ (B.imp ((conjList ax).boxdot.imp A)) :=
    (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
      have e₁ := hBconj.sound v r (fun _ h ↦ h.elim)
      have e₂ := hd.sound v r (fun _ h ↦ h.elim)
      simp only [propEval_imp] at e₁ e₂ ⊢
      cases h1 : propEval v r B <;> cases h2 : propEval v r (conjList ax).boxdot <;>
        cases h3 : propEval v r (conjList l) <;> cases h4 : propEval v r A <;> simp_all
  exact ⟨p, hpw.1, fun v hpv ↦ Mbar.satisfies_of_derivesCL v
    (derivesCL_imp_preInterpolantILM hpmB hBimp) (fun _ h ↦ h.elim) (hallB v hpv)⟩

/-- Every finite converse well-founded `ILM` provability model with necessitation satisfies
`□^(Fintype.card W) ⊥`. -/
theorem valid_boxIter_card_bot_ILM [Fintype W] {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel) :
    M.Valid (boxIter (Fintype.card W) bot) := by
  have hstep : ∀ (k : ℕ) (w : W),
      (∀ l : List W, l.IsChain (relPlus M.rel) → l.head? = some w → l.length ≤ k) →
      M.Satisfies w (boxIter k bot) := fun k ↦ by
    induction k with
    | zero => exact fun w hlen ↦ False.elim (Nat.not_succ_le_zero 0
        (hlen [w] (List.isChain_singleton w) rfl))
    | succ k ih =>
      intro w hlen
      rw [boxIter_succ, ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec]
      refine fun u hwu ↦ hM.2 u _ (isPurelyModalILM_boxIter_bot k) ⟨w, hwu, fun v hwv ↦ ih v ?_⟩
      intro l hch hhd
      have hch' : (w :: l).IsChain (relPlus M.rel) := by
        cases l with
        | nil => exact List.isChain_singleton w
        | cons _ _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          exact List.isChain_cons_cons.mpr ⟨hwv, hch⟩
      simpa using hlen (w :: l) hch' rfl
  exact fun w ↦ hstep (Fintype.card W) w fun _ hch _ ↦
    (KripkeFrame.isChain_nodup (R := relPlus M.rel) (fun _ _ _ ↦ relPlus_trans)
      hCwf.relPlus_irrefl hch).length_le_card

/-- Every accessible world's theory in a finite converse well-founded `ILM` provability model with
necessitation contains all theorems of $\mathbf{ILM}_{|W|} = \mathbf{ILM} + \Box^{|W|}\bot$. -/
theorem proves_ILMn_card_of_accessible [Fintype W] {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {u : W} (hu : M.Accessible u) {φ : InterpretabilityFormula P}
    (h : DerivesILM {boxIter (Fintype.card W) bot} φ) : (M.theory u).Proves φ := by
  have himp : DerivesILM ∅ ((boxIter (Fintype.card W) bot).imp φ) :=
    (derivesILM_imp_iff ∅ _ _).mpr (by simpa using h)
  have h1 := proves_of_derivesILM_of_accessible hM hNec hCwf hu himp
  have h2 : (M.theory u).Proves (boxIter (Fintype.card W) bot) :=
    hM.2 u _ (isPurelyModalILM_boxIter_bot _)
      ((valid_boxIter_card_bot_ILM hM hNec hCwf).satisfiesPlus hu)
  exact (hM.1 u hu).1 _ _ h1 h2

/-- Finite reduction of `Π`-conservativity using an $\mathbf{ILM}_{|W|}$-representative list `X`
(`K-seman.tex:1857-1869`). -/
theorem preserves_piSet_iff_mem_list [Fintype W] {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {u : W} (hu : M.Accessible u) (A B : InterpretabilityFormula P) :
    Preserves (PiSet P) (M.theory u) A B ↔
      ∀ E ∈ X, (M.theory u).Proves (B.imp E.diamond) → (M.theory u).Proves (A.imp E.diamond) := by
  rw [preserves_piSet_iff]
  refine ⟨fun h E _ ↦ h E, fun h E hBE ↦ ?_⟩
  obtain ⟨E', hE'X, hiff⟩ := hX E
  have hiff_u : (M.theory u).Proves (E.iff E') :=
    proves_ILMn_card_of_accessible hM hNec hCwf hu hiff
  have hcl := hM.1 u hu
  have himp1 : (M.theory u).Proves (E.imp E') :=
    hcl.proves_of_derivesCL (Γ := {E.iff E'})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have e := hΓ (E.iff E') (by simp)
        simp only [propEval_iff, propEval_imp] at e ⊢
        cases h1 : propEval v r E <;> cases h2 : propEval v r E' <;> simp_all)
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hiff_u)
  have himp2 : (M.theory u).Proves (E'.imp E) :=
    hcl.proves_of_derivesCL (Γ := {E.iff E'})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have e := hΓ (E.iff E') (by simp)
        simp only [propEval_iff, propEval_imp] at e ⊢
        cases h1 : propEval v r E <;> cases h2 : propEval v r E' <;> simp_all)
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hiff_u)
  have hdn : ∀ {α β : InterpretabilityFormula P},
      (M.theory u).Proves (α.imp β) → (M.theory u).Proves (α.diamond.imp β.diamond) :=
    fun {α β} hab ↦ by
    have hcontra : (M.theory u).Proves (β.neg.imp α.neg) :=
      hcl.proves_of_derivesCL (Γ := {α.imp β})
        ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
          have e := hΓ (α.imp β) (by simp)
          simp only [propEval_imp, propEval_neg] at e ⊢
          cases h1 : propEval v r α <;> cases h2 : propEval v r β <;> simp_all)
        (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hab)
    have hK := proves_of_derivesILM_of_accessible hM hNec hCwf hu (DerivesILM.axK 0 β.neg α.neg)
    have hbm := hcl.1 _ _ hK (hNec u hu _ hcontra)
    exact hcl.proves_of_derivesCL (Γ := {(box β.neg).imp (box α.neg)})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have e := hΓ ((box β.neg).imp (box α.neg)) (by simp)
        rw [diamond_def, diamond_def]
        simp only [propEval_imp, propEval_neg] at e ⊢
        cases h1 : propEval v r (box β.neg) <;> cases h2 : propEval v r (box α.neg) <;> simp_all)
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hbm)
  have hd1 := hdn himp1
  have hd2 := hdn himp2
  have hBE' : (M.theory u).Proves (B.imp E'.diamond) :=
    hcl.proves_of_derivesCL (Γ := {B.imp E.diamond, E.diamond.imp E'.diamond})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have e1 := hΓ (B.imp E.diamond) (by simp)
        have e2 := hΓ (E.diamond.imp E'.diamond) (by simp)
        simp only [propEval_imp] at e1 e2 ⊢
        cases h1 : propEval v r B <;> cases h2 : propEval v r E.diamond <;>
          cases h3 : propEval v r E'.diamond <;> simp_all)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hBE) (fun heq ↦ heq ▸ hd1))
  have hAE' := h E' hE'X hBE'
  exact hcl.proves_of_derivesCL (Γ := {A.imp E'.diamond, E'.diamond.imp E.diamond})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (A.imp E'.diamond) (by simp)
      have e2 := hΓ (E'.diamond.imp E.diamond) (by simp)
      simp only [propEval_imp] at e1 e2 ⊢
      cases h1 : propEval v r A <;> cases h2 : propEval v r E'.diamond <;>
        cases h3 : propEval v r E.diamond <;> simp_all)
    (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hAE') (fun heq ↦ heq ▸ hd2))

/-- Computable Boolean evaluator for purely modal `L_▷` formulas from a successor-provability
oracle and an $\mathbf{ILM}_{|W|}$-representative list `X`. -/
def decidePmSatILM [Fintype W] (R : W → W → Prop) [DecidableRel R]
    (X : List (InterpretabilityFormula P)) (v : W)
    (prov : ∀ z, R v z → InterpretabilityFormula P → Bool) : InterpretabilityFormula P → Bool
  | .var _ | .bot => false
  | .imp φ ψ => !decidePmSatILM R X v prov φ || decidePmSatILM R X v prov ψ
  | .rhd A B => decide (∀ u : W, ∀ hu : R v u,
      X.all fun E ↦ !prov u hu (B.imp E.diamond) || prov u hu (A.imp E.diamond))

private lemma decidePmSatILM_eq_true_iff [Fintype W] {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {R : W → W → Prop} [DecidableRel R] (hR : M.rel = R)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {v : W} {prov : ∀ z, R v z → InterpretabilityFormula P → Bool}
    (hprov : ∀ z (hz : R v z) ψ, prov z hz ψ = true ↔ (M.theory z).Proves ψ)
    {φ : InterpretabilityFormula P} (hφ : IsPurelyModalILM φ) :
    decidePmSatILM R X v prov φ = true ↔ M.Satisfies v φ := by
  induction φ with
  | var _ => exact False.elim hφ
  | bot => simp [decidePmSatILM]
  | imp α β ih₁ ih₂ =>
    simp only [decidePmSatILM, Bool.or_eq_true, Bool.not_eq_true',
      ILMProvabilityPreModel.satisfies_imp, ← ih₁ hφ.1, ← ih₂ hφ.2]
    cases decidePmSatILM R X v prov α <;> cases decidePmSatILM R X v prov β <;> simp
  | rhd A B =>
    simp only [decidePmSatILM, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', ILMProvabilityPreModel.satisfies_rhd, hR]
    refine forall₂_congr fun u hu ↦ ?_
    rw [preserves_piSet_iff_mem_list hM hNec hCwf hX ⟨v, hR.symm ▸ hu⟩]
    refine forall₂_congr fun E _ ↦ ?_
    rw [← hprov u hu (B.imp E.diamond), ← hprov u hu (A.imp E.diamond)]
    cases prov u hu (B.imp E.diamond) <;> cases prov u hu (A.imp E.diamond) <;> simp

/-- One recursive step of the computable `ILM` theoremhood decision procedure. -/
def decideILMGeneratedProvesStep [Fintype W] [DecidableEq P] (R : W → W → Prop) [DecidableRel R]
    (hCwf : IsConverseWellFounded R) (X : List (InterpretabilityFormula P))
    (ax : W → List (InterpretabilityFormula P)) (w : W)
    (recDec : ∀ z, TrueDep R w z → InterpretabilityFormula P → Bool)
    (φ : InterpretabilityFormula P) : Bool :=
  let _ : DecidableRel (relPlus R) := fun x y ↦ decidableRelPlus_of_cwf R hCwf x y
  let _ : DecidableRel (ImmediatePred R) := fun x y ↦
    inferInstanceAs (Decidable (R x y ∧ ¬ ∃ v : W, relPlus R x v ∧ relPlus R v y))
  if _ : ∃ u : W, R u w then
    let target := preInterpolantILM ((conjList (ax w)).boxdot.imp φ)
    decide (∃ p : W, ∃ hpw : ImmediatePred R p w, ∀ v : W, ∀ hpv : relPlus R p v,
      decidePmSatILM R X v
        (fun z hvz ψ ↦ recDec z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        target = true)
  else decide (φ ∈ ax w)

/-- Computable recursive decision procedure for theoremhood in `generatedILMModel` (Theorem
`bases-ilm`, decidability part, `K-seman.tex:1846-1872`). -/
def decideILMGeneratedProves [Fintype W] [DecidableEq P] (R : W → W → Prop) [DecidableRel R]
    (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R)
    (X : List (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) (φ : InterpretabilityFormula P) : Bool :=
  WellFounded.fix (C := fun _ ↦ InterpretabilityFormula P → Bool) (r := fun u v ↦ TrueDep R v u)
    (cwf_trueDep hTree hCwf) (decideILMGeneratedProvesStep R hCwf X ax) w φ

/-- Correctness of `decideILMGeneratedProves` (Theorem `bases-ilm`, decidability part). -/
theorem decideILMGeneratedProves_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedProves M.rel hTree hCwf X ax w φ = true ↔
      ((generatedILMModel M hTree hCwf).theory w).Proves φ := by
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  have hNec := generatedILMModel_hasNec M hTree hCwf
  refine WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ ∀ φ, decideILMGeneratedProves M.rel hTree hCwf X ax w φ = true ↔
      ((generatedILMModel M hTree hCwf).theory w).Proves φ) w ?_ φ
  intro w ih φ
  have hfix : decideILMGeneratedProves M.rel hTree hCwf X ax w φ =
      decideILMGeneratedProvesStep M.rel hCwf X ax w
        (fun z _ ψ ↦ decideILMGeneratedProves M.rel hTree hCwf X ax z ψ) φ :=
    congrFun (WellFounded.fix_eq (r := fun u v ↦ TrueDep M.rel v u)
      (cwf_trueDep hTree hCwf) (decideILMGeneratedProvesStep M.rel hCwf X ax) w) φ
  rw [hfix]; unfold decideILMGeneratedProvesStep
  by_cases hw : M.Accessible w
  · have hacc : ∃ u : W, M.rel u w := hw
    simp only [hacc, ↓reduceDIte, decide_eq_true_eq]
    rw [generatedILMModel_proves_iff_satisfiesPlus_preInterpolant_boxdot hTree hCwf hw (hax w) φ,
      ILMProvabilityPreModel.satisfiesPlus_iff_immediatePred
        (M := generatedILMModel M hTree hCwf) hCwf]
    exact exists_congr fun p ↦ ⟨fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦
      (decidePmSatILM_eq_true_iff (M := generatedILMModel M hTree hCwf) (R := M.rel)
        hPM hNec hCwf rfl hX
        (fun z hvz ψ ↦ ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        (isPurelyModalILM_preInterpolantILM _)).mp (hall v hpv)⟩,
      fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦
      (decidePmSatILM_eq_true_iff (M := generatedILMModel M hTree hCwf) (R := M.rel)
        hPM hNec hCwf rfl hX
        (fun z hvz ψ ↦ ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        (isPurelyModalILM_preInterpolantILM _)).mpr (hall v hpv)⟩⟩
  · have hnot : ¬ ∃ u : W, M.rel u w := hw
    simp only [hnot, ↓reduceDIte, decide_eq_true_eq]
    rw [generatedILMModel_theory_of_not_accessible M hTree hCwf hw, hax w φ]

/-- Computable satisfaction decider for `generatedILMModel` (Theorem `bases-ilm`,
`K-seman.tex:1857-1872`). -/
def decideILMGeneratedSatisfies [Fintype W] [DecidableEq P] (M : ILMProvabilityPreModel W P)
    [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (X : List (InterpretabilityFormula P)) (ax : W → List (InterpretabilityFormula P))
    (w : W) : InterpretabilityFormula P → Bool
  | .var p => decide (w ∈ M.val p)
  | .bot => false
  | .imp φ ψ => !decideILMGeneratedSatisfies M hTree hCwf X ax w φ ||
      decideILMGeneratedSatisfies M hTree hCwf X ax w ψ
  | .rhd A B => decide (∀ u : W, M.rel w u →
      X.all fun E ↦ !decideILMGeneratedProves M.rel hTree hCwf X ax u (B.imp E.diamond) ||
        decideILMGeneratedProves M.rel hTree hCwf X ax u (A.imp E.diamond))

/-- Correctness of `decideILMGeneratedSatisfies` (Theorem `bases-ilm`, decidability part). -/
theorem decideILMGeneratedSatisfies_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    decideILMGeneratedSatisfies M hTree hCwf X ax w φ = true ↔
      (generatedILMModel M hTree hCwf).Satisfies w φ := by
  have hPM := generatedILMModel_isProvabilityModel M hTree hCwf
  have hNec := generatedILMModel_hasNec M hTree hCwf
  induction φ with
  | var _ | bot => simp [decideILMGeneratedSatisfies]
  | imp α β ih₁ ih₂ =>
    simp only [decideILMGeneratedSatisfies, Bool.or_eq_true, Bool.not_eq_true',
      ILMProvabilityPreModel.satisfies_imp, ← ih₁, ← ih₂]
    cases decideILMGeneratedSatisfies M hTree hCwf X ax w α <;>
      cases decideILMGeneratedSatisfies M hTree hCwf X ax w β <;> simp
  | rhd A B =>
    simp only [decideILMGeneratedSatisfies, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', ILMProvabilityPreModel.satisfies_rhd, generatedILMModel_rel]
    refine forall₂_congr fun u hwu ↦ ?_
    rw [preserves_piSet_iff_mem_list hPM hNec hCwf hX ⟨w, hwu⟩]
    refine forall₂_congr fun E _ ↦ ?_
    rw [← decideILMGeneratedProves_eq_true_iff M hTree hCwf hX hax u (B.imp E.diamond),
      ← decideILMGeneratedProves_eq_true_iff M hTree hCwf hX hax u (A.imp E.diamond)]
    cases decideILMGeneratedProves M.rel hTree hCwf X ax u (B.imp E.diamond) <;>
      cases decideILMGeneratedProves M.rel hTree hCwf X ax u (A.imp E.diamond) <;> simp

/-- Computable `Decidable` instance for satisfaction in `generatedILMModel`. -/
def decidableILMGeneratedSatisfies [Fintype W] [DecidableEq P] (M : ILMProvabilityPreModel W P)
    [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (X : List (InterpretabilityFormula P))
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    (ax : W → List (InterpretabilityFormula P))
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : InterpretabilityFormula P) :
    Decidable ((generatedILMModel M hTree hCwf).Satisfies w φ) :=
  decidable_of_iff (decideILMGeneratedSatisfies M hTree hCwf X ax w φ = true)
    (decideILMGeneratedSatisfies_eq_true_iff M hTree hCwf hX hax w φ)

/-- Decidability part of Theorem `bases-ilm` (`K-seman.tex:1829-1872`) over a finite atom language
`[Finite P]`: discharges the finite $\mathbf{ILM}_n$-representative list `(X, hX)` via
`ilm_local_tabularity`, showing `decideILMGeneratedProves` and `decideILMGeneratedSatisfies` are
sound and complete Boolean decision procedures for `generatedILMModel`. -/
theorem exists_deciders_generatedILMModel [Fintype W] [Finite P] [DecidableEq P]
    (M : ILMProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {ax : W → List (InterpretabilityFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) :
    ∃ X : List (InterpretabilityFormula P),
      (∀ w φ, decideILMGeneratedProves M.rel hTree hCwf X ax w φ = true ↔
        ((generatedILMModel M hTree hCwf).theory w).Proves φ) ∧
      (∀ w φ, decideILMGeneratedSatisfies M hTree hCwf X ax w φ = true ↔
        (generatedILMModel M hTree hCwf).Satisfies w φ) := by
  obtain ⟨X, hX⟩ := ilm_local_tabularity (P := P) (Fintype.card W)
  have hXlist : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X.toList, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ) := fun φ ↦ by
    obtain ⟨ψ, hψ, hiff⟩ := hX φ
    exact ⟨ψ, Finset.mem_toList.mpr hψ, hiff⟩
  exact ⟨X.toList,
    fun w φ ↦ decideILMGeneratedProves_eq_true_iff M hTree hCwf hXlist hax w φ,
    fun w φ ↦ decideILMGeneratedSatisfies_eq_true_iff M hTree hCwf hXlist hax w φ⟩

/-- Bi-finite cwf tree `ILM` pre-model on `(Fin 3, <)` with empty theories and `V(()) = {2}`,
witnessing the obstruction to global minimum existence in Theorem `bases-ilm`. -/
def emptyFin3ILMPreModel : ILMProvabilityPreModel (Fin 3) Unit where
  nonempty := ⟨0⟩
  rel := (· < ·)
  theory _ := { axioms := ∅, rules := ∅ }
  val _ := {2}

private def fin3VeltmanModel : ValuedVeltmanFrame (Fin 3) Unit where
  rel := (· < ·)
  srel w u v := w < u ∧ w < v ∧ (u = v ∨ u < v)
  wf_inv :=
    IsConverseWellFounded.of_finite_trans_irrefl (fun _ _ _ ↦ lt_trans) (fun _ ↦ lt_irrefl _)
  srel_mem_left h := h.1
  srel_mem_right h := h.2.1
  srel_refl h := ⟨h, h, Or.inl rfl⟩
  srel_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, h₁.2.2.elim (fun heq ↦ heq ▸ h₂.2.2)
    (fun hlt ↦ h₂.2.2.elim (fun heq ↦ Or.inr (heq ▸ hlt)) (fun hlt2 ↦ Or.inr (lt_trans hlt hlt2)))⟩
  rel_trans_srel h₁ h₂ := ⟨h₁, lt_trans h₁ h₂, Or.inr h₂⟩
  srel_rel_trans h₁ h₂ := h₁.2.2.elim (fun heq ↦ heq ▸ h₂) (fun hlt ↦ lt_trans hlt h₂)
  nonempty := ⟨0⟩
  val _ := {2}

private def fin3VeltmanProvModel : ILMProvabilityPreModel (Fin 3) Unit where
  nonempty := ⟨0⟩
  rel := (· < ·)
  theory w := { axioms := {φ | fin3VeltmanModel.Satisfies w φ.boxdot}, rules := ∅ }
  val _ := {2}

private lemma fin3VeltmanProvModel_proves_iff (w : Fin 3) (φ : InterpretabilityFormula Unit) :
    (fin3VeltmanProvModel.theory w).Proves φ ↔ fin3VeltmanModel.Satisfies w φ.boxdot :=
  PropTheory.proves_iff_of_rules_empty rfl

private lemma fin3VeltmanProvModel_satisfies_iff (w : Fin 3) (φ : InterpretabilityFormula Unit) :
    fin3VeltmanProvModel.Satisfies w φ ↔ fin3VeltmanModel.Satisfies w φ := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | rhd A B _ _ =>
    rw [ILMProvabilityPreModel.satisfies_rhd, ValuedVeltmanFrame.satisfies_rhd]
    constructor
    · intro h u hwu hAu
      have hpres := (preserves_piSet_iff.mp (h u hwu)) bot
      by_contra hno
      push Not at hno
      have hB : (fin3VeltmanProvModel.theory u).Proves (B.imp bot.diamond) := by
        rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot]
        refine ⟨fun hBu ↦ False.elim (hno u ⟨hwu, hwu, Or.inl rfl⟩ hBu), fun z huz hBz ↦
          False.elim (hno z ⟨hwu, lt_trans hwu huz, Or.inr huz⟩ hBz)⟩
      have hA := (fin3VeltmanProvModel_proves_iff u _).mp (hpres hB)
      rw [ValuedVeltmanFrame.satisfies_boxdot] at hA
      have hbot := hA.1 hAu
      rw [ValuedVeltmanFrame.satisfies_diamond] at hbot
      rcases hbot with ⟨_, _, hf⟩
      exact hf
    · intro h u hwu _ ⟨E, hEq⟩ hBE
      subst hEq
      rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at hBE ⊢
      have hpoint : ∀ z : Fin 3, (z = u ∨ u < z) →
          fin3VeltmanModel.Satisfies z (A.imp E.diamond) := by
        intro z hz hAz
        by_contra hnotE
        have hboxNegE : fin3VeltmanModel.Satisfies z (box E.neg) := by
          simpa [diamond_def] using hnotE
        have hMont := sound_ILM_veltman fin3VeltmanModel (DerivesILM.axM A B E.neg) w
          ((ValuedVeltmanFrame.satisfies_rhd _ _ _ _).mpr h)
        have hwz : fin3VeltmanModel.rel w z := hz.elim (fun heq ↦ heq ▸ hwu) (lt_trans hwu)
        rcases hMont z hwz ((ValuedVeltmanFrame.satisfies_and _ _ _ _).mpr ⟨hboxNegE, hAz⟩) with
          ⟨y, hzy, hConc⟩
        rw [ValuedVeltmanFrame.satisfies_and] at hConc
        have huy : y = u ∨ u < y := by
          rcases hz with rfl | hlt
          · exact hzy.2.2.elim (fun heq ↦ Or.inl heq.symm) Or.inr
          · rcases hzy.2.2 with rfl | hlt2
            · exact Or.inr hlt
            · exact Or.inr (lt_trans hlt hlt2)
        have hDiam : fin3VeltmanModel.Satisfies y E.diamond :=
          huy.elim (fun heq ↦ heq ▸ hBE.1 (heq ▸ hConc.2)) (fun hlt ↦ hBE.2 y hlt hConc.2)
        rw [ValuedVeltmanFrame.satisfies_diamond] at hDiam
        rcases hDiam with ⟨y', hyy', hEy'⟩
        exact (ValuedVeltmanFrame.satisfies_box _ _ _).mp hConc.1 y' hyy' hEy'
      exact ⟨hpoint u (Or.inl rfl), fun z huz ↦ hpoint z (Or.inr huz)⟩

private lemma fin3VeltmanProvModel_isProvabilityModel :
    fin3VeltmanProvModel.IsProvabilityModel := by
  refine ⟨fun w _ ↦ ⟨fun φ ψ himp hφ ↦ ?_, fun φ ht ↦ ?_⟩, fun w φ _ hplus ↦ ?_⟩
  · rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at himp hφ ⊢
    exact ⟨himp.1 hφ.1, fun z hwz ↦ himp.2 z hwz (hφ.2 z hwz)⟩
  · rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot]
    exact ⟨sound_ILM_veltman fin3VeltmanModel ht.toILM w,
      fun z _ ↦ sound_ILM_veltman fin3VeltmanModel ht.toILM z⟩
  · rcases hplus with ⟨u, huw, hall⟩
    rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot]
    refine ⟨(fin3VeltmanProvModel_satisfies_iff w φ).mp (hall w (relPlus_single huw)),
      fun z hwz ↦ (fin3VeltmanProvModel_satisfies_iff z φ).mp
        (hall z (relPlus_trans (relPlus_single huw) (relPlus_single hwz)))⟩

private lemma fin3VeltmanProvModel_hasNec : fin3VeltmanProvModel.HasNec := fun w _ φ hφ ↦ by
  rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at hφ ⊢
  refine ⟨(ValuedVeltmanFrame.satisfies_box _ _ _).mpr hφ.2, fun z hwz ↦
    (ValuedVeltmanFrame.satisfies_box _ _ _).mpr fun y hzy ↦ hφ.2 y (lt_trans hwz hzy)⟩

private lemma not_proves_var_emptyFin3ILM_top :
    have hTree := fin3ProvabilityModel_isTreeRel emptyFin3ILMPreModel.val
    have hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3ILMPreModel.val
    ¬ ((generatedILMModel emptyFin3ILMPreModel hTree hCwf).theory 2).Proves (var ()) := by
  intro hTree hCwf hprov
  have hth := generatedILMModel_theory_of_accessible emptyFin3ILMPreModel hTree hCwf
    ⟨1, show (1 : Fin 3) < 2 by decide⟩
  have hev := (derivesCL_of_proves_mpOnlyILM (by rw [hth]) hprov).sound
    (fun _ ↦ false) (fun _ _ ↦ true) fun ψ hψ ↦ by
      rw [hth] at hψ
      rcases hψ with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨_, _, rfl⟩
      · exact False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp hM)
      · have heq : ∀ θ : InterpretabilityFormula Unit, IsPurelyModalILM θ →
            ((generatedILMModel emptyFin3ILMPreModel hTree hCwf).Satisfies 2 θ ↔
              propEval (fun _ ↦ false) (fun _ _ ↦ true) θ = true) := fun θ hθ ↦ by
          induction θ with
          | var _ => exact False.elim hθ
          | bot => simp
          | imp α β ih₁ ih₂ =>
            simp only [ILMProvabilityPreModel.satisfies_imp, propEval_imp, Bool.or_eq_true,
              Bool.not_eq_true', ih₁ hθ.1, ih₂ hθ.2]
            cases propEval (fun _ ↦ false) (fun _ _ ↦ true) α <;>
              cases propEval (fun _ ↦ false) (fun _ _ ↦ true) β <;> simp
          | rhd _ _ =>
            simp only [ILMProvabilityPreModel.satisfies_rhd, propEval_rhd, iff_true]
            intro u hu; change (2 : Fin 3) < u at hu; omega
        exact (heq ψ hpm).mp hplus.satisfies
      · exact (isTautology_iff_forall_propEval ψ).mp ht _ _
      · rw [box_def]; rfl
  simp at hev

/-- Stronger obstruction to Theorem `bases-ilm` (`K-seman.tex:1835-1837`): for
`emptyFin3ILMPreModel`, no global minimum `ILM` provability model with necessitation extending
it exists. -/
theorem bases_ilm_no_minimum_counterexample :
    ¬ ∃ Mstar : ILMProvabilityPreModel (Fin 3) Unit,
        Mstar.IsProvabilityModel ∧ Mstar.HasNec ∧ emptyFin3ILMPreModel.IsSubmodel Mstar ∧
        ∀ M' : ILMProvabilityPreModel (Fin 3) Unit,
          M'.IsProvabilityModel → M'.HasNec → emptyFin3ILMPreModel.IsSubmodel M' →
          ∀ w, emptyFin3ILMPreModel.Accessible w → (Mstar.theory w).TheorySub (M'.theory w) := by
  rintro ⟨Mstar, hPM, hNec, hMsub, hMin⟩
  have hTree := fin3ProvabilityModel_isTreeRel emptyFin3ILMPreModel.val
  have hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3ILMPreModel.val
  have hnot2 : ¬ (Mstar.theory 2).Proves (var ()) := fun h ↦ not_proves_var_emptyFin3ILM_top
    (hMin _ (generatedILMModel_isProvabilityModel emptyFin3ILMPreModel hTree hCwf)
      (generatedILMModel_hasNec emptyFin3ILMPreModel hTree hCwf)
      (generatedILMModel_isSubmodel emptyFin3ILMPreModel hTree hCwf)
      2 ⟨1, show (1 : Fin 3) < 2 by decide⟩ (var ()) h)
  have hprov1 : (Mstar.theory 1).Proves ((box (var ())).imp (box bot)) := by
    refine hPM.2 1 _ (by simp) ⟨0, hMsub.1 ▸ show (0 : Fin 3) < 1 by decide, fun v hv ↦ ?_⟩
    have hv0 : relPlus emptyFin3ILMPreModel.rel 0 v := hMsub.1.symm ▸ hv
    have hlt : (0 : Fin 3) < v :=
      (relPlus_iff_of_trans (R := emptyFin3ILMPreModel.rel) (fun _ _ _ ↦ lt_trans)).mp hv0
    rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl
    · rw [ILMProvabilityPreModel.satisfies_imp,
        ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      intro hbox
      exact False.elim (hnot2 (hbox 2 (hMsub.1 ▸ show (1 : Fin 3) < 2 by decide)))
    · rw [ILMProvabilityPreModel.satisfies_imp,
        ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
      intro _ u hu; rw [← hMsub.1] at hu; change (2 : Fin 3) < u at hu; omega
  have hVprov := hMin fin3VeltmanProvModel fin3VeltmanProvModel_isProvabilityModel
    fin3VeltmanProvModel_hasNec
    ⟨rfl, rfl, fun _ _ h ↦ False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp h)⟩
    1 ⟨0, show (0 : Fin 3) < 1 by decide⟩ _ hprov1
  rw [fin3VeltmanProvModel_proves_iff, ValuedVeltmanFrame.satisfies_boxdot] at hVprov
  have hsat1 := hVprov.1
  rw [ValuedVeltmanFrame.satisfies_imp, ValuedVeltmanFrame.satisfies_box,
    ValuedVeltmanFrame.satisfies_box] at hsat1
  exact hsat1 (fun u hu ↦ by
    obtain rfl : u = 2 := by change (1 : Fin 3) < u at hu; omega
    simp [fin3VeltmanModel]) 2 (show (1 : Fin 3) < 2 by decide)

end DecidabilityILM

/-! ### Finitary `ILM` provability models and completeness of $\mathbf{ILM}$ (§5.3) -/

section FinitaryCompletenessILM

variable {W P : Type*}

/-- Definition `finitary` for `L_▷` (`K-seman.tex:1896-1899`): generated by a bi-finite cwf tree
`ILM` pre-model. -/
def IsFinitaryILM (M : ILMProvabilityPreModel W P) : Prop :=
  ∃ (M₀ : ILMProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
    (hCwf : IsConverseWellFounded M₀.rel),
    M₀.IsBiFinite ∧ (generatedILMModel M₀ hTree hCwf).IsLIsomorphic M

lemma isFinitaryILM_def (M : ILMProvabilityPreModel W P) :
    IsFinitaryILM M = (∃ (M₀ : ILMProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
      (hCwf : IsConverseWellFounded M₀.rel),
      M₀.IsBiFinite ∧ (generatedILMModel M₀ hTree hCwf).IsLIsomorphic M) := rfl

lemma isFinitaryILM_iff {M : ILMProvabilityPreModel W P} :
    IsFinitaryILM M ↔ ∃ (M₀ : ILMProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
      (hCwf : IsConverseWellFounded M₀.rel),
      M₀.IsBiFinite ∧ (generatedILMModel M₀ hTree hCwf).IsLIsomorphic M := Iff.rfl

/-- Theorem `completeness-ilm-finitary` (`K-seman.tex:1901-1941`): over a finite set of atoms `P`,
$\mathbf{ILM}$ is complete for finitary `ILM` provability models. -/
theorem completeness_ILM_finitary [Finite P] {φ : InterpretabilityFormula P}
    (h : ∀ (W : Type v) (M : ILMProvabilityPreModel W P),
      M.IsProvabilityModel → M.HasNec → IsFinitaryILM M → M.Valid φ) :
    DerivesILM ∅ φ := by
  classical
  by_contra hnot
  obtain ⟨m, V, w₀, hnsat⟩ := exists_fin_countermodel_of_not_derivesILM hnot
  have : Finite (VeltmanUnravWorld V) := VeltmanUnravWorld.finite_unrav V
  let e : VeltmanUnravWorld V ≃ ULift.{v} (VeltmanUnravWorld V) := Equiv.ulift.symm
  let W := ULift.{v} (VeltmanUnravWorld V)
  let _ : Fintype W := Fintype.ofFinite W
  let n := Fintype.card W
  obtain ⟨X, hX⟩ := ilm_local_tabularity (P := P) n
  let P' := (ofVeltmanUnrav V).mapEquiv e
  let M₀ : ILMProvabilityPreModel W P :=
    { nonempty := P'.nonempty
      rel := P'.rel
      theory := fun σ ↦
        { axioms := {B | B ∈ X ∧ ∀ τ, unravSrel V (e.symm σ) τ → unravSatisfies V τ B}
          rules := ∅ }
      val := P'.val }
  have hlift : ∀ {a b}, relPlus (ofVeltmanUnrav V).rel a b → relPlus P'.rel (e a) (e b) := by
    intro a b hab
    induction hab with
    | single hxy => exact .single (by simpa [P'] using hxy)
    | tail _ hxy ih => exact .tail ih (by simpa [P'] using hxy)
  have hTree : IsTreeRel M₀.rel := fun x y z hxz hyz ↦ by
    rcases unravRel_isTreeRel V (e.symm x) (e.symm y) (e.symm z) hxz hyz with heq | h1 | h2
    · exact Or.inl (e.symm.injective heq)
    · exact Or.inr (Or.inl (by simpa using hlift h1))
    · exact Or.inr (Or.inr (by simpa using hlift h2))
  have hCwf : IsConverseWellFounded M₀.rel :=
    InvImage.wf e.symm (unravRel_isConverseWellFounded V)
  have hP'PM : P'.IsProvabilityModel := by
    refine ⟨fun x ⟨u, hux⟩ ↦ (ofVeltmanUnrav_isProvabilityModel V).1 (e.symm x) ⟨e.symm u, hux⟩,
      fun x ψ hpm ⟨u, hux, hall⟩ ↦ (ofVeltmanUnrav_isProvabilityModel V).2 (e.symm x) ψ hpm
        ⟨e.symm u, hux, fun v huv ↦ ?_⟩⟩
    exact (ILMProvabilityPreModel.mapEquiv_satisfies_iff e (ofVeltmanUnrav V) v ψ).mp
      (hall (e v) (by simpa using hlift huv))
  have hP'Nec : P'.HasNec := fun x ⟨u, hux⟩ ↦ ofVeltmanUnrav_hasNec V (e.symm x) ⟨e.symm u, hux⟩
  let Mbar := generatedILMModel M₀ hTree hCwf
  have hPMbar := generatedILMModel_isProvabilityModel M₀ hTree hCwf
  have hNecBar := generatedILMModel_hasNec M₀ hTree hCwf
  have hM₀sub : M₀.IsSubmodel P' := ⟨rfl, rfl, fun σ B hB ↦ by
    have hmem := (PropTheory.proves_iff_of_rules_empty rfl).mp hB
    exact (ofVeltmanUnrav_proves_iff V (e.symm σ) B).mpr hmem.2⟩
  have hP'_sub_bar : ∀ σ, M₀.Accessible σ → (P'.theory σ).TheorySub (Mbar.theory σ) := by
    intro σ hσ B hB
    have hBsat := (ofVeltmanUnrav_proves_iff V (e.symm σ) B).mp hB
    obtain ⟨B', hB'X, hiff⟩ := hX B
    have hiff_bar : (Mbar.theory σ).Proves (B.iff B') :=
      proves_ILMn_card_of_accessible hPMbar hNecBar hCwf hσ hiff
    have hiff_P' : (P'.theory σ).Proves (B.iff B') :=
      proves_ILMn_card_of_accessible hP'PM hP'Nec hCwf hσ hiff
    have hB'sat : ∀ τ, unravSrel V (e.symm σ) τ → unravSatisfies V τ B' := fun τ hστ ↦ by
      have h1 := (ofVeltmanUnrav_proves_iff V (e.symm σ) (B.iff B')).mp hiff_P' τ hστ
      have h2 := (lem_unrav V τ (B.iff B')).mp h1
      rw [ValuedVeltmanFrame.satisfies_iff] at h2
      exact (lem_unrav V τ B').mpr (h2.mp ((lem_unrav V τ B).mp (hBsat τ hστ)))
    have hprovB' : (Mbar.theory σ).Proves B' :=
      (generatedILMModel_isSubmodel M₀ hTree hCwf).2.2 σ B' (PropTheory.Proves.ax ⟨hB'X, hB'sat⟩)
    exact (hPMbar.1 σ hσ).proves_of_derivesCL (Γ := {B', B.iff B'})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have e1 := hΓ B' (by simp); have e2 := hΓ (B.iff B') (by simp)
        simp only [propEval_iff] at e2
        cases hBv : propEval v r B <;> simp_all)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hprovB') (fun heq ↦ heq ▸ hiff_bar))
  have hbar_sub_P' : ∀ σ, M₀.Accessible σ → (Mbar.theory σ).TheorySub (P'.theory σ) := fun σ ↦
    WellFounded.induction (cwf_trueDep hTree hCwf)
      (C := fun σ ↦ M₀.Accessible σ → (Mbar.theory σ).TheorySub (P'.theory σ)) σ
      fun σ ih _ ↦ generatedILMModel_local_minimal M₀ hTree hCwf hP'PM hP'Nec hM₀sub
        fun z hdep ↦ ⟨ih z hdep (accessible_of_trueDep hdep),
          hP'_sub_bar z (accessible_of_trueDep hdep)⟩
  have hsatEq : ∀ σ ψ, Mbar.Satisfies σ ψ ↔ P'.Satisfies σ ψ := fun σ ψ ↦ by
    induction ψ generalizing σ with
    | var _ | bot => rfl
    | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ σ) (ih₂ σ)
    | rhd A B =>
      simp only [ILMProvabilityPreModel.satisfies_rhd, preserves_piSet_iff]
      exact forall₂_congr fun u hσu ↦ forall_congr' fun E ↦ imp_congr
        ⟨fun hp ↦ hbar_sub_P' u ⟨σ, hσu⟩ _ hp, fun hp ↦ hP'_sub_bar u ⟨σ, hσu⟩ _ hp⟩
        ⟨fun hp ↦ hbar_sub_P' u ⟨σ, hσu⟩ _ hp, fun hp ↦ hP'_sub_bar u ⟨σ, hσu⟩ _ hp⟩
  have hval := h W Mbar hPMbar hNecBar ⟨M₀, hTree, hCwf,
    ⟨inferInstance, fun _ ↦ ⟨X.finite_toSet.subset fun _ h' ↦ h'.1, rfl⟩⟩,
    ILMProvabilityPreModel.IsLIsomorphic.refl Mbar⟩ (e (VeltmanUnravWorld.singleton V w₀))
  have hP'sat := (hsatEq _ φ).mp hval
  exact hnsat ((lem_unrav V (VeltmanUnravWorld.singleton V w₀) φ).mp
    ((ofVeltmanUnrav_satisfies_iff V _ φ).mp
      ((ILMProvabilityPreModel.mapEquiv_satisfies_iff e (ofVeltmanUnrav V) _ φ).mp hP'sat)))

/-- Non-vacuity witness: `generatedILMModel emptyFin3ILMPreModel` is a finitary `ILM` provability
model with necessitation, modal separation between `0` (`⊭ □⊥`) and `2` (`⊨ □⊥`), and a valid
$\mathbf{ILM}_3$-representative list `X` on which `decideILMGeneratedSatisfies` returns `true` at
`2` and `false` at `0`. -/
theorem fin3ILMFinitary_nonvacuity :
    let _ : DecidableRel emptyFin3ILMPreModel.rel :=
      inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
    let _ : ∀ p, DecidablePred (· ∈ emptyFin3ILMPreModel.val p) := fun _ _ ↦
      inferInstanceAs (Decidable (_ = (2 : Fin 3)))
    let hTree := fin3ProvabilityModel_isTreeRel emptyFin3ILMPreModel.val
    let hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3ILMPreModel.val
    let Mbar := generatedILMModel emptyFin3ILMPreModel hTree hCwf
    Mbar.IsProvabilityModel ∧ Mbar.HasNec ∧ IsFinitaryILM Mbar ∧
      Mbar.Satisfies 2 (box bot) ∧ ¬ Mbar.Satisfies 0 (box bot) ∧
      ∃ X : List (InterpretabilityFormula Unit),
        (∀ φ : InterpretabilityFormula Unit,
          ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card (Fin 3)) bot} (φ.iff ψ)) ∧
        decideILMGeneratedSatisfies emptyFin3ILMPreModel hTree hCwf X (fun _ ↦ []) 2 (box bot) =
          true ∧
        decideILMGeneratedSatisfies emptyFin3ILMPreModel hTree hCwf X (fun _ ↦ []) 0 (box bot) =
          false := by
  dsimp only
  let _ : DecidableRel emptyFin3ILMPreModel.rel :=
    inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
  let _ : ∀ p, DecidablePred (· ∈ emptyFin3ILMPreModel.val p) := fun _ _ ↦
    inferInstanceAs (Decidable (_ = (2 : Fin 3)))
  have hTree := fin3ProvabilityModel_isTreeRel emptyFin3ILMPreModel.val
  have hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3ILMPreModel.val
  have hPM := generatedILMModel_isProvabilityModel emptyFin3ILMPreModel hTree hCwf
  have hNec := generatedILMModel_hasNec emptyFin3ILMPreModel hTree hCwf
  have hax : ∀ (w : Fin 3) (φ : InterpretabilityFormula Unit),
      (emptyFin3ILMPreModel.theory w).Proves φ ↔ φ ∈ ([] : List (InterpretabilityFormula Unit)) :=
    fun _ _ ↦ by
      rw [PropTheory.proves_iff_of_rules_empty (T := emptyFin3ILMPreModel.theory _) rfl]
      simp [emptyFin3ILMPreModel]
  have hsat2 : (generatedILMModel emptyFin3ILMPreModel hTree hCwf).Satisfies 2 (box bot) := by
    rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
    intro u hu; change (2 : Fin 3) < u at hu; omega
  have hnsat0 : ¬ (generatedILMModel emptyFin3ILMPreModel hTree hCwf).Satisfies 0 (box bot) := by
    rw [ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hPM.1 hNec]
    intro h0
    exact not_proves_var_emptyFin3ILM_top
      ((hPM.1 2 ⟨1, show (1 : Fin 3) < 2 by decide⟩).1 bot (var ())
        ((hPM.1 2 ⟨1, show (1 : Fin 3) < 2 by decide⟩).2 _
          ((isTautology_iff_forall_propEval _).mpr fun _ _ ↦ by simp))
        (h0 2 (show (0 : Fin 3) < 2 by decide)))
  obtain ⟨X, hX⟩ := ilm_local_tabularity (P := Unit) (Fintype.card (Fin 3))
  have hXlist : ∀ φ : InterpretabilityFormula Unit,
      ∃ ψ ∈ X.toList, DerivesILM {boxIter (Fintype.card (Fin 3)) bot} (φ.iff ψ) := fun φ ↦ by
    obtain ⟨ψ, hψ, hiff⟩ := hX φ
    exact ⟨ψ, Finset.mem_toList.mpr hψ, hiff⟩
  refine ⟨hPM, hNec, ⟨emptyFin3ILMPreModel, hTree, hCwf,
    ⟨inferInstance, fun _ ↦ ⟨Set.finite_empty, rfl⟩⟩,
    ILMProvabilityPreModel.IsLIsomorphic.refl _⟩, hsat2, hnsat0, X.toList, hXlist,
    (decideILMGeneratedSatisfies_eq_true_iff emptyFin3ILMPreModel hTree hCwf hXlist hax 2 _).mpr
      hsat2,
    Bool.eq_false_iff.mpr fun ht ↦ hnsat0
      ((decideILMGeneratedSatisfies_eq_true_iff emptyFin3ILMPreModel hTree hCwf hXlist hax 0 _).mp
        ht)⟩

end FinitaryCompletenessILM

end Papers.arxiv_2510_06696

