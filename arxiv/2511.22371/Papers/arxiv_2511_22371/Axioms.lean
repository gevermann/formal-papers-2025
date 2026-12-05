module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22371.Semantics

/-!
# Hyperintensional Intention: Soundness and Hilbert Derivability in $\mathsf{Log}$

This module formalizes classical propositional tautology evaluation in $\mathcal{L}$, soundness
of the Hilbert axiomatization $\mathsf{Log}$ (Section 4.2 Table 1 and Theorems 2–3 soundness
direction) with respect to problem-sensitive and complete-lattice models, core propositional and
$\mathsf{S5}_\boxplus$ Hilbert derivability lemmas, and the intention derivation principles of
Appendix B Lemma 3 (`\label{lem:derivable}`) from Daniil Khaitovich and Aybüke Özgün,
*"Hyperintensional Intention"* (`arXiv:2511.22371v1`, EPTCS 437, 2025, pp. 48–64).
-/

public section

namespace Papers.arxiv_2511_22371

universe u w v

section PropositionalTautologies

namespace IntFormula

/-- Structural expansion of `IntFormula.evalBool`. -/
lemma evalBool_def {Atom : Type u} (v : IntFormula Atom → Bool) (φ : IntFormula Atom) :
    φ.evalBool v = match φ with
      | .top => true
      | .var p => v (.var p)
      | .neg ψ => !ψ.evalBool v
      | .or ψ χ => ψ.evalBool v || χ.evalBool v
      | .and ψ χ => ψ.evalBool v && χ.evalBool v
      | .nec ψ => v (.nec ψ)
      | .intend α => v (.intend α) := by
  cases φ <;> rfl

/-- Boolean evaluation of $\top$ is `true`. -/
@[simp, grind =] theorem evalBool_top {Atom : Type u} (v : IntFormula Atom → Bool) :
    (.top : IntFormula Atom).evalBool v = true := rfl

/-- Boolean evaluation of an atomic proposition $p$ returns `v (.var p)`. -/
@[simp, grind =] theorem evalBool_var {Atom : Type u} (v : IntFormula Atom → Bool) (p : Atom) :
    (var p).evalBool v = v (.var p) := rfl

/-- Boolean evaluation of $\neg \varphi$ is `!φ.evalBool v`. -/
@[simp, grind =] theorem evalBool_neg {Atom : Type u} (v : IntFormula Atom → Bool)
    (φ : IntFormula Atom) : φ.neg.evalBool v = !φ.evalBool v := rfl

/-- Boolean evaluation of $\varphi \lor \psi$ is `φ.evalBool v || ψ.evalBool v`. -/
@[simp, grind =] theorem evalBool_or {Atom : Type u} (v : IntFormula Atom → Bool)
    (φ ψ : IntFormula Atom) : (φ.or ψ).evalBool v = (φ.evalBool v || ψ.evalBool v) := rfl

/-- Boolean evaluation of $\varphi \land \psi$ is `φ.evalBool v && ψ.evalBool v`. -/
@[simp, grind =] theorem evalBool_and {Atom : Type u} (v : IntFormula Atom → Bool)
    (φ ψ : IntFormula Atom) : (φ.and ψ).evalBool v = (φ.evalBool v && ψ.evalBool v) := rfl

/-- Boolean evaluation of $\boxplus \varphi$ returns `v (.nec φ)`. -/
@[simp, grind =] theorem evalBool_nec {Atom : Type u} (v : IntFormula Atom → Bool)
    (φ : IntFormula Atom) : φ.nec.evalBool v = v (.nec φ) := rfl

/-- Boolean evaluation of $I \alpha$ returns `v (.intend α)`. -/
@[simp, grind =] theorem evalBool_intend {Atom : Type u} (v : IntFormula Atom → Bool)
    (α : CPLFormula Atom) : (intend α).evalBool v = v (.intend α) := rfl

/-- Boolean evaluation of $\bot$ is `false`. -/
@[simp, grind =] theorem evalBool_bot {Atom : Type u} (v : IntFormula Atom → Bool) :
    (bot : IntFormula Atom).evalBool v = false := rfl

/-- Boolean evaluation of $\varphi \to \psi$ is `!φ.evalBool v || ψ.evalBool v`. -/
@[simp, grind =] theorem evalBool_imp {Atom : Type u} (v : IntFormula Atom → Bool)
    (φ ψ : IntFormula Atom) : (φ.imp ψ).evalBool v = (!φ.evalBool v || ψ.evalBool v) := rfl

/-- Boolean evaluation of $\varphi \leftrightarrow \psi$. -/
@[simp, grind =] theorem evalBool_biimp {Atom : Type u} (v : IntFormula Atom → Bool)
    (φ ψ : IntFormula Atom) : (φ.biimp ψ).evalBool v =
      ((!φ.evalBool v || ψ.evalBool v) && (!ψ.evalBool v || φ.evalBool v)) := rfl

/-- Boolean evaluation of `IntFormula.conjList L` is `true` iff every member of `L` evaluates to
`true`. -/
theorem evalBool_conjList_eq_true_iff {Atom : Type u} (v : IntFormula Atom → Bool)
    (L : List (IntFormula Atom)) :
    (conjList L).evalBool v = true ↔ ∀ φ ∈ L, φ.evalBool v = true := by
  match L with
  | [] => simp [conjList_nil]
  | [_] => simp [conjList_singleton]
  | φ :: ψ :: L' =>
    have ih := evalBool_conjList_eq_true_iff v (ψ :: L')
    simp only [conjList_cons_cons, evalBool_and, Bool.and_eq_true, ih, List.mem_cons,
      forall_eq_or_imp]

/-- Definitional expansion of `IntFormula.IsPropTautology`. -/
lemma isPropTautology_def {Atom : Type u} (φ : IntFormula Atom) :
    φ.IsPropTautology = ∀ v : IntFormula Atom → Bool, φ.evalBool v = true := rfl

/-- Unfolding characterization of `IntFormula.IsPropTautology`. -/
@[simp, grind =] theorem isPropTautology_iff {Atom : Type u} {φ : IntFormula Atom} :
    φ.IsPropTautology ↔ ∀ v : IntFormula Atom → Bool, φ.evalBool v = true := Iff.rfl

/-- In any problem-sensitive model at a world `w`, Boolean evaluation with the satisfaction
assignment agrees with `IntFormula.Satisfies`. -/
theorem evalBool_decide_satisfies_iff {Atom : Type u} {W : Type w} {P : Type v} [SemilatticeSup P]
    (R : SetRel W W) (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W) (w : W)
    (φ : IntFormula Atom) :
    φ.evalBool (fun θ ↦ @decide (θ.Satisfies R s f V w)
      (Classical.propDecidable (θ.Satisfies R s f V w))) = true ↔
      φ.Satisfies R s f V w := by
  induction φ with
  | top => simp [satisfies_top]
  | var _ | nec _ | intend _ =>
    simp only [evalBool_var, evalBool_nec, evalBool_intend]
    exact @decide_eq_true_iff _ (Classical.propDecidable _)
  | neg φ ih =>
    simp only [evalBool_neg, Bool.not_eq_true', satisfies_neg, ← ih]
    cases φ.evalBool _ <;> simp
  | or φ ψ ihφ ihψ => simp only [evalBool_or, Bool.or_eq_true, satisfies_or, ihφ, ihψ]
  | and φ ψ ihφ ihψ => simp only [evalBool_and, Bool.and_eq_true, satisfies_and, ihφ, ihψ]

/-- Every classical propositional tautology holds at every world of every problem-sensitive
model. -/
theorem IsPropTautology.satisfies {Atom : Type u} {W : Type w} {P : Type v} [SemilatticeSup P]
    {R : SetRel W W} {s : Atom → UpperSet P} {f : W → P} {V : Atom → Set W} {w : W}
    {φ : IntFormula Atom} (h : φ.IsPropTautology) : φ.Satisfies R s f V w :=
  (evalBool_decide_satisfies_iff R s f V w φ).mp (h _)

end IntFormula

end PropositionalTautologies

section Soundness

variable {Atom : Type u} [LinearOrder Atom]

/-- Every theorem of $\mathsf{Log}$ is valid in every problem-sensitive model `(W, P, R, s, f, V)`
with serial accessibility relation `R`. -/
theorem LogTheorem.sound_model {W : Type w} {P : Type v} [SemilatticeSup P]
    {R : SetRel W W} (hR : R.IsSerial) (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
    {φ : IntFormula Atom} (h : LogTheorem φ) : φ.ValidInModel R s f V := by
  induction h with
  | cpl htaut => exact fun _ ↦ htaut.satisfies
  | mp _ _ ih₁ ih₂ =>
    intro w
    exact (IntFormula.satisfies_imp R s f V w _ _).mp (ih₁ w) (ih₂ w)
  | kNec φ ψ =>
    intro w
    simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec]
    exact fun h1 h2 v ↦ h1 v (h2 v)
  | tNec φ =>
    intro w
    simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec]
    exact fun h ↦ h w
  | fourNec φ =>
    intro w
    simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec]
    exact fun h _ v ↦ h v
  | fiveNec φ =>
    intro w
    simp only [IntFormula.satisfies_imp, IntFormula.satisfies_neg, IntFormula.satisfies_nec]
    exact fun h _ ↦ h
  | nec _ ih => exact fun _ v ↦ ih v
  | ax1 =>
    intro w
    simp only [IntFormula.satisfies_intend, CPLFormula.truthSet_top, CPLFormula.sol_top,
      Set.subset_univ, Set.mem_univ, and_self]
  | ax2 α =>
    intro w
    rw [IntFormula.satisfies_imp, IntFormula.satisfies_intend_bar_iff, IntFormula.satisfies_intend]
    exact fun hα ↦ hα.2
  | ax3 α =>
    intro w
    simp only [IntFormula.satisfies_imp, IntFormula.satisfies_neg, IntFormula.satisfies_intend,
      CPLFormula.truthSet_neg]
    intro hα hneg
    obtain ⟨v, hv⟩ := hR w
    exact hneg.1 hv (hα.1 hv)
  | ax4 α β =>
    intro w
    simp only [IntFormula.satisfies_biimp, IntFormula.satisfies_and, IntFormula.satisfies_intend,
      CPLFormula.truthSet_and, CPLFormula.sol_and_eq_inter, Set.subset_inter_iff,
      Set.mem_inter_iff]
    exact ⟨fun ⟨hα, hβ⟩ ↦ ⟨⟨hα.1, hβ.1⟩, hα.2, hβ.2⟩,
      fun ⟨⟨htα, htβ⟩, hsα, hsβ⟩ ↦ ⟨⟨htα, hsα⟩, ⟨htβ, hsβ⟩⟩⟩
  | ax5 ψ α =>
    intro w
    simp only [IntFormula.satisfies_imp, IntFormula.satisfies_nec, IntFormula.satisfies_and,
      IntFormula.satisfies_toInt, CPLFormula.satisfies_iff]
    rw [IntFormula.satisfies_intend_bar_iff]
    simp only [IntFormula.satisfies_intend]
    exact fun hnec ⟨hψ, hbar⟩ ↦ ⟨fun v hv ↦ hnec v (hψ.1 hv), hbar⟩

/-- Soundness of $\mathsf{Log}$-theorems: $\vdash \varphi \implies \models \varphi$. -/
theorem LogTheorem.valid {φ : IntFormula Atom} (h : LogTheorem φ) : φ.Valid :=
  fun _ _ _ _ _ _ _ hR s f V ↦ h.sound_model hR s f V

/-- Soundness of $\mathsf{Log}$-theorems over complete-lattice problem-sensitive models. -/
theorem LogTheorem.validCompleteLattice {φ : IntFormula Atom} (h : LogTheorem φ) :
    φ.ValidCompleteLattice :=
  fun _ _ _ _ _ hR s f V ↦ h.sound_model hR s f V

private lemma logProves_satisfies_of_forall {W : Type w} {P : Type v} [SemilatticeSup P]
    {R : SetRel W W} (hR : R.IsSerial) (s : Atom → UpperSet P) (f : W → P) (V : Atom → Set W)
    (w : W) {Γ : Set (IntFormula Atom)} (hΓ : ∀ ψ ∈ Γ, ψ.Satisfies R s f V w)
    {φ : IntFormula Atom} (h : LogProves Γ φ) : φ.Satisfies R s f V w := by
  induction h with
  | hyp hmem => exact hΓ _ hmem
  | thm hthm => exact hthm.sound_model hR s f V w
  | mp _ _ ih₁ ih₂ => exact (IntFormula.satisfies_imp R s f V w _ _).mp ih₁ ih₂

/-- Soundness of local derivability in $\mathsf{Log}$:
$\Gamma \vdash \varphi \implies \Gamma \models \varphi$. -/
theorem LogProves.semanticEntails {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom}
    (h : LogProves Γ φ) : IntFormula.SemanticEntails Γ φ :=
  fun _ _ _ _ _ _ _ hR s f V w hΓ ↦ logProves_satisfies_of_forall hR s f V w hΓ h

/-- Soundness of local derivability in $\mathsf{Log}$ over complete-lattice problem-sensitive
models. -/
theorem LogProves.semanticEntailsCompleteLattice {Γ : Set (IntFormula Atom)} {φ : IntFormula Atom}
    (h : LogProves Γ φ) : IntFormula.SemanticEntailsCompleteLattice Γ φ :=
  fun _ _ _ _ _ hR s f V w hΓ ↦ logProves_satisfies_of_forall hR s f V w hΓ h

end Soundness

section DerivablePrinciples

variable {Atom : Type u} [LinearOrder Atom]

namespace LogTheorem

private theorem cpl_mp_of_evalBool {φ : IntFormula Atom} (ψ : IntFormula Atom)
    (h : ∀ v, φ.evalBool v = true → ψ.evalBool v = true) (hφ : LogTheorem φ) :
    LogTheorem ψ :=
  .mp (.cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp]
    cases h1 : φ.evalBool v
    · rfl
    · simp [h v h1]) hφ

/-! ### Classical propositional helpers in `LogTheorem` -/

/-- Propositional identity $\vdash \varphi \to \varphi$. -/
theorem imp_self (φ : IntFormula Atom) : LogTheorem (φ.imp φ) :=
  .cpl fun v ↦ by simp only [IntFormula.evalBool_imp]; cases φ.evalBool v <;> rfl

/-- Propositional weakening $\vdash \varphi \to (\psi \to \varphi)$. -/
theorem imp_k (φ ψ : IntFormula Atom) : LogTheorem (φ.imp (ψ.imp φ)) :=
  .cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp]; cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl

/-- Propositional S combinator
$\vdash (\varphi \to (\psi \to \chi)) \to ((\varphi \to \psi) \to (\varphi \to \chi))$. -/
theorem imp_s (φ ψ χ : IntFormula Atom) :
    LogTheorem ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ))) :=
  .cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp]
    cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> rfl

/-- Conjunction introduction in `LogTheorem`. -/
theorem and_intro {φ ψ : IntFormula Atom} (h₁ : LogTheorem φ) (h₂ : LogTheorem ψ) :
    LogTheorem (φ.and ψ) :=
  .mp (cpl_mp_of_evalBool (ψ.imp (φ.and ψ)) (fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
    cases φ.evalBool v <;> cases ψ.evalBool v <;> simp) h₁) h₂

/-- Transitivity of provable implication. -/
theorem imp_trans {φ ψ χ : IntFormula Atom}
    (h₁ : LogTheorem (φ.imp ψ)) (h₂ : LogTheorem (ψ.imp χ)) : LogTheorem (φ.imp χ) :=
  cpl_mp_of_evalBool (φ.imp χ) (fun v ↦ by
    simp only [IntFormula.evalBool_and, IntFormula.evalBool_imp]
    cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> simp) (and_intro h₁ h₂)

/-- Biconditional introduction in `LogTheorem`. -/
theorem biimp_intro {φ ψ : IntFormula Atom}
    (h₁ : LogTheorem (φ.imp ψ)) (h₂ : LogTheorem (ψ.imp φ)) : LogTheorem (φ.biimp ψ) :=
  and_intro h₁ h₂

/-- Forward direction of a provable biconditional. -/
theorem biimp_mp {φ ψ : IntFormula Atom} (h : LogTheorem (φ.biimp ψ)) : LogTheorem (φ.imp ψ) :=
  cpl_mp_of_evalBool (φ.imp ψ) (fun v ↦ by
    simp only [IntFormula.evalBool_biimp, IntFormula.evalBool_imp]
    cases φ.evalBool v <;> cases ψ.evalBool v <;> simp) h

/-- Backward direction of a provable biconditional. -/
theorem biimp_mpr {φ ψ : IntFormula Atom} (h : LogTheorem (φ.biimp ψ)) : LogTheorem (ψ.imp φ) :=
  cpl_mp_of_evalBool (ψ.imp φ) (fun v ↦ by
    simp only [IntFormula.evalBool_biimp, IntFormula.evalBool_imp]
    cases φ.evalBool v <;> cases ψ.evalBool v <;> simp) h

/-- Symmetry of provable biconditional. -/
theorem biimp_symm {φ ψ : IntFormula Atom} (h : LogTheorem (φ.biimp ψ)) : LogTheorem (ψ.biimp φ) :=
  biimp_intro (biimp_mpr h) (biimp_mp h)

/-- Transitivity of provable biconditional. -/
theorem biimp_trans {φ ψ χ : IntFormula Atom}
    (h₁ : LogTheorem (φ.biimp ψ)) (h₂ : LogTheorem (ψ.biimp χ)) : LogTheorem (φ.biimp χ) :=
  biimp_intro (imp_trans (biimp_mp h₁) (biimp_mp h₂)) (imp_trans (biimp_mpr h₂) (biimp_mpr h₁))

/-- Congruence of conjunction under provable biconditional. -/
theorem and_biimp_congr {φ₁ φ₂ ψ₁ ψ₂ : IntFormula Atom}
    (h₁ : LogTheorem (φ₁.biimp φ₂)) (h₂ : LogTheorem (ψ₁.biimp ψ₂)) :
    LogTheorem ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) :=
  cpl_mp_of_evalBool ((φ₁.and ψ₁).biimp (φ₂.and ψ₂)) (fun v ↦ by
    simp only [IntFormula.evalBool_and, IntFormula.evalBool_biimp]
    cases φ₁.evalBool v <;> cases φ₂.evalBool v <;> cases ψ₁.evalBool v <;>
      cases ψ₂.evalBool v <;> simp) (and_intro h₁ h₂)

/-- Propositional list-conjunction projection: if `φ ∈ L`, then $\vdash \bigwedge L \to \varphi$. -/
theorem conjList_imp_mem {L : List (IntFormula Atom)} {φ : IntFormula Atom} (hmem : φ ∈ L) :
    LogTheorem ((IntFormula.conjList L).imp φ) :=
  .cpl fun v ↦ by
    rw [IntFormula.evalBool_imp]
    cases hL : (IntFormula.conjList L).evalBool v with
    | false => rfl
    | true => simp [(IntFormula.evalBool_conjList_eq_true_iff v L).mp hL φ hmem]

/-- Propositional list-conjunction introduction: if $\vdash \varphi \to \psi$ for every
$\psi \in L$, then $\vdash \varphi \to \bigwedge L$. -/
theorem imp_conjList_of_forall {φ : IntFormula Atom} {L : List (IntFormula Atom)}
    (h : ∀ ψ ∈ L, LogTheorem (φ.imp ψ)) : LogTheorem (φ.imp (IntFormula.conjList L)) := by
  match L with
  | [] => exact .cpl fun _ ↦ by simp [IntFormula.conjList_nil]
  | [ψ] => simpa only [IntFormula.conjList_singleton] using h ψ List.mem_cons_self
  | ψ :: χ :: L' =>
    simpa only [IntFormula.conjList_cons_cons] using
      cpl_mp_of_evalBool (φ.imp (ψ.and (IntFormula.conjList (χ :: L')))) (fun v ↦ by
        simp only [IntFormula.evalBool_and, IntFormula.evalBool_imp]
        cases φ.evalBool v <;> cases ψ.evalBool v <;>
          cases (IntFormula.conjList (χ :: L')).evalBool v <;> simp)
        (and_intro (h ψ List.mem_cons_self)
          (imp_conjList_of_forall fun θ hθ ↦ h θ (List.mem_cons_of_mem ψ hθ)))

/-- Propositional list-conjunction monotonicity: if every element of `L₂` belongs to `L₁`, then
$\vdash \bigwedge L_1 \to \bigwedge L_2$. -/
theorem conjList_imp_conjList_of_subset {L₁ L₂ : List (IntFormula Atom)} (hsub : ∀ φ ∈ L₂, φ ∈ L₁) :
    LogTheorem ((IntFormula.conjList L₁).imp (IntFormula.conjList L₂)) :=
  imp_conjList_of_forall fun φ hφ ↦ conjList_imp_mem (hsub φ hφ)

/-! ### Core $\mathsf{S5}_\boxplus$ theorems -/

/-- $\vdash \boxplus \top$. -/
theorem nec_top : LogTheorem (IntFormula.nec (.top : IntFormula Atom)) := .nec (.cpl fun _ ↦ rfl)

/-- Monotonicity rule for $\boxplus$:
$\vdash \varphi \to \psi \implies \vdash \boxplus \varphi \to \boxplus \psi$. -/
theorem nec_mono {φ ψ : IntFormula Atom} (h : LogTheorem (φ.imp ψ)) :
    LogTheorem (φ.nec.imp ψ.nec) := .mp (.kNec φ ψ) (.nec h)

/-- Congruence of $\boxplus$ under provable biconditional. -/
theorem nec_biimp_congr {φ ψ : IntFormula Atom} (h : LogTheorem (φ.biimp ψ)) :
    LogTheorem (φ.nec.biimp ψ.nec) :=
  biimp_intro (nec_mono (biimp_mp h)) (nec_mono (biimp_mpr h))

/-- $\boxplus$ distributes over conjunction:
$\vdash \boxplus(\varphi \land \psi) \leftrightarrow (\boxplus \varphi \land \boxplus \psi)$. -/
theorem nec_and_iff (φ ψ : IntFormula Atom) :
    LogTheorem (((φ.and ψ).nec).biimp (φ.nec.and ψ.nec)) :=
  biimp_intro
    (cpl_mp_of_evalBool (((φ.and ψ).nec).imp (φ.nec.and ψ.nec)) (fun v ↦ by
      simp only [IntFormula.evalBool_and, IntFormula.evalBool_imp]
      cases ((φ.and ψ).nec).evalBool v <;> cases φ.nec.evalBool v <;>
        cases ψ.nec.evalBool v <;> simp)
      (and_intro
        (nec_mono (.cpl (φ := (φ.and ψ).imp φ) fun v ↦ by
          simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
          cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl))
        (nec_mono (.cpl (φ := (φ.and ψ).imp ψ) fun v ↦ by
          simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
          cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl))))
    (cpl_mp_of_evalBool ((φ.nec.and ψ.nec).imp ((φ.and ψ).nec)) (fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
      cases φ.nec.evalBool v <;> cases ψ.nec.evalBool v <;>
        cases (φ.and ψ).nec.evalBool v <;> simp)
      (imp_trans (nec_mono (.cpl (φ := φ.imp (ψ.imp (φ.and ψ))) fun v ↦ by
        simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
        cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl)) (.kNec ψ (φ.and ψ))))

/-- $\boxplus$ distributes over finite list conjunction:
$\vdash \boxplus(\bigwedge L) \leftrightarrow \bigwedge_{\varphi \in L} \boxplus \varphi$. -/
theorem nec_conjList_iff (L : List (IntFormula Atom)) :
    LogTheorem (((IntFormula.conjList L).nec).biimp (IntFormula.conjList (L.map .nec))) := by
  match L with
  | [] =>
    exact biimp_intro (.cpl fun _ ↦ by simp [IntFormula.conjList_nil])
      (imp_trans (.cpl fun _ ↦ by simp)
        (.mp (imp_k (.nec .top) .top) nec_top))
  | [φ] => exact biimp_intro (imp_self φ.nec) (imp_self φ.nec)
  | φ :: ψ :: L' =>
    simpa only [IntFormula.conjList_cons_cons, List.map_cons] using
      biimp_trans (nec_and_iff φ (IntFormula.conjList (ψ :: L')))
        (and_biimp_congr (biimp_intro (imp_self φ.nec) (imp_self φ.nec))
          (nec_conjList_iff (ψ :: L')))

/-- $\vdash \boxplus \varphi \leftrightarrow \boxplus(\top \to \varphi)$. -/
theorem nec_imp_top_iff (φ : IntFormula Atom) :
    LogTheorem (φ.nec.biimp ((IntFormula.top.imp φ).nec)) :=
  nec_biimp_congr (.cpl fun v ↦ by
    simp only [IntFormula.evalBool_biimp, IntFormula.evalBool_imp, IntFormula.evalBool_top]
    cases φ.evalBool v <;> rfl)

/-- Symmetry axiom $\mathrm{B}_\boxplus$ derived in $\mathsf{S5}_\boxplus$ from
$\mathrm{T}_\boxplus$ and $5_\boxplus$: $\vdash \varphi \to \boxplus \Diamond \varphi$. -/
theorem s5_symm_nec (φ : IntFormula Atom) : LogTheorem (φ.imp φ.dia.nec) := by
  have ht := cpl_mp_of_evalBool (φ.imp φ.neg.nec.neg) (fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg]
    cases φ.evalBool v <;> cases φ.neg.nec.evalBool v <;> simp) (.tNec φ.neg)
  simpa only [IntFormula.dia_def] using imp_trans ht (.fiveNec φ.neg)

/-- Transitivity under $\boxplus$:
$\vdash \boxplus(\varphi \to \psi) \to (\boxplus(\psi \to \chi) \to \boxplus(\varphi \to \chi))$.
-/
theorem nec_imp_trans (φ ψ χ : IntFormula Atom) :
    LogTheorem (((φ.imp ψ).nec).imp (((ψ.imp χ).nec).imp ((φ.imp χ).nec))) :=
  cpl_mp_of_evalBool (((φ.imp ψ).nec).imp (((ψ.imp χ).nec).imp ((φ.imp χ).nec))) (fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
    cases (φ.imp ψ).nec.evalBool v <;> cases (ψ.imp χ).nec.evalBool v <;>
      cases (φ.imp χ).nec.evalBool v <;> simp)
    (imp_trans (biimp_mpr (nec_and_iff (φ.imp ψ) (ψ.imp χ)))
      (nec_mono (.cpl (φ := ((φ.imp ψ).and (ψ.imp χ)).imp (φ.imp χ)) fun v ↦ by
        simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
        cases φ.evalBool v <;> cases ψ.evalBool v <;> cases χ.evalBool v <;> rfl)))

/-- Contraposition under $\boxplus$:
$\vdash \boxplus(\varphi \to \psi) \to \boxplus(\neg \psi \to \neg \varphi)$. -/
theorem nec_contrapose (φ ψ : IntFormula Atom) :
    LogTheorem (((φ.imp ψ).nec).imp ((ψ.neg.imp φ.neg).nec)) :=
  nec_mono (.cpl fun v ↦ by
    simp only [IntFormula.evalBool_imp, IntFormula.evalBool_neg]
    cases φ.evalBool v <;> cases ψ.evalBool v <;> rfl)

/-- Pairwise $\boxplus$-implication agglomeration:
$\vdash (\boxplus(\varphi_1 \to \psi_1) \land \boxplus(\varphi_2 \to \psi_2)) \to
\boxplus((\varphi_1 \land \varphi_2) \to (\psi_1 \land \psi_2))$. -/
theorem nec_imp_and_intro (φ₁ φ₂ ψ₁ ψ₂ : IntFormula Atom) :
    LogTheorem ((((φ₁.imp ψ₁).nec).and ((φ₂.imp ψ₂).nec)).imp
      (((φ₁.and φ₂).imp (ψ₁.and ψ₂)).nec)) :=
  imp_trans (biimp_mpr (nec_and_iff (φ₁.imp ψ₁) (φ₂.imp ψ₂)))
    (nec_mono (.cpl (φ := ((φ₁.imp ψ₁).and (φ₂.imp ψ₂)).imp ((φ₁.and φ₂).imp (ψ₁.and ψ₂)))
      fun v ↦ by
        simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
        cases φ₁.evalBool v <;> cases φ₂.evalBool v <;>
          cases ψ₁.evalBool v <;> cases ψ₂.evalBool v <;> rfl))

/-- List-level $\boxplus$-implication agglomeration:
$\vdash \bigwedge_{(a, b) \in L} \boxplus(a \to b) \to
\boxplus((\bigwedge_{(a, b) \in L} a) \to (\bigwedge_{(a, b) \in L} b))$. -/
theorem conjList_nec_imp_imp_nec_conjList_imp (L : List (IntFormula Atom × IntFormula Atom)) :
    LogTheorem ((IntFormula.conjList (L.map fun p ↦ (p.1.imp p.2).nec)).imp
      (((IntFormula.conjList (L.map Prod.fst)).imp (IntFormula.conjList (L.map Prod.snd))).nec)) :=
  by
  match L with
  | [] => exact .mp (imp_k _ .top) (.nec (imp_self .top))
  | [p] => exact imp_self (p.1.imp p.2).nec
  | p :: q :: L' =>
    have hstep := cpl_mp_of_evalBool ((((p.1.imp p.2).nec).and
        (IntFormula.conjList ((q :: L').map fun r ↦ (r.1.imp r.2).nec))).imp
        (((p.1.imp p.2).nec).and (((IntFormula.conjList ((q :: L').map Prod.fst)).imp
          (IntFormula.conjList ((q :: L').map Prod.snd))).nec))) (fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
      cases (p.1.imp p.2).nec.evalBool v <;>
        cases (IntFormula.conjList ((q :: L').map fun r ↦ (r.1.imp r.2).nec)).evalBool v <;>
        cases (((IntFormula.conjList ((q :: L').map Prod.fst)).imp
          (IntFormula.conjList ((q :: L').map Prod.snd))).nec).evalBool v <;> simp)
      (conjList_nec_imp_imp_nec_conjList_imp (q :: L'))
    simpa only [List.map_cons, IntFormula.conjList_cons_cons] using
      imp_trans hstep (nec_imp_and_intro p.1 (IntFormula.conjList ((q :: L').map Prod.fst))
        p.2 (IntFormula.conjList ((q :: L').map Prod.snd)))

/-! ### Derivable intention principles (Appendix B Lemma 3) -/

/-- General finite-list agglomeration for $I$:
$\vdash I(\bigwedge L) \leftrightarrow \bigwedge_{\alpha \in L} I \alpha$. -/
theorem intend_conjList_biimp (L : List (CPLFormula Atom)) :
    LogTheorem ((IntFormula.intend (CPLFormula.conjList L)).biimp
      (IntFormula.conjList (L.map IntFormula.intend))) := by
  match L with
  | [] =>
    exact biimp_intro (.cpl fun _ ↦ by simp [IntFormula.conjList_nil])
      (.mp (imp_k (.intend .top) .top) .ax1)
  | [α] => exact biimp_intro (imp_self (.intend α)) (imp_self (.intend α))
  | α :: β :: L' =>
    simpa only [CPLFormula.conjList_cons_cons, List.map_cons, IntFormula.conjList_cons_cons] using
      biimp_trans (biimp_symm (.ax4 α (CPLFormula.conjList (β :: L'))))
        (and_biimp_congr (biimp_intro (imp_self (.intend α)) (imp_self (.intend α)))
          (intend_conjList_biimp (β :: L')))

/-- Equivalence of $I\overline{\varphi}$ with intending the conjunction of atomic tautologies
$\overline{p}$ over $p \in \mathrm{Var}(\varphi)$:
$\vdash I\overline{\varphi} \leftrightarrow
I(\bigwedge_{p \in \mathrm{Var}(\varphi)} \overline{p})$. -/
theorem intend_bar_biimp_conjList_bar (φ : CPLFormula Atom) :
    LogTheorem ((IntFormula.intend φ.bar).biimp
      (.intend (CPLFormula.conjList
        ((φ.vars.sort (· ≤ ·)).map fun p ↦ (CPLFormula.var p).bar)))) := by
  rw [List.map_congr_left (g := CPLFormula.atomTaut) fun p _ ↦ CPLFormula.bar_var p,
    ← CPLFormula.bar_def]
  exact biimp_intro (imp_self (.intend φ.bar)) (imp_self (.intend φ.bar))

/-- List-level characterization of $I\overline{\varphi}$ via `ax4`:
$\vdash I\overline{\varphi} \leftrightarrow
\bigwedge_{p \in \mathrm{Var}(\varphi)} I(p \lor \neg p)$. -/
theorem intend_bar_biimp_conjList_intend_atomTaut (φ : CPLFormula Atom) :
    LogTheorem ((IntFormula.intend φ.bar).biimp
      (IntFormula.conjList
        ((φ.vars.sort (· ≤ ·)).map fun p ↦ IntFormula.intend (CPLFormula.atomTaut p)))) := by
  rw [show ((φ.vars.sort (· ≤ ·)).map fun p ↦ IntFormula.intend (CPLFormula.atomTaut p)) =
      ((φ.vars.sort (· ≤ ·)).map CPLFormula.atomTaut).map IntFormula.intend by
    rw [List.map_map]; rfl]
  exact intend_conjList_biimp ((φ.vars.sort (· ≤ ·)).map CPLFormula.atomTaut)

/-- Variable-inclusion monotonicity for $I\overline{\varphi}$: if
$\mathrm{Var}(\psi) \subseteq \mathrm{Var}(\varphi)$, then
$\vdash I\overline{\varphi} \to I\overline{\psi}$. -/
theorem intend_bar_imp_of_vars_subset {φ ψ : CPLFormula Atom} (hsub : ψ.vars ⊆ φ.vars) :
    LogTheorem ((IntFormula.intend φ.bar).imp (.intend ψ.bar)) :=
  imp_trans (biimp_mp (intend_bar_biimp_conjList_intend_atomTaut φ))
    (imp_trans (conjList_imp_conjList_of_subset fun θ hθ ↦ by
      rcases List.mem_map.mp hθ with ⟨p, hp, rfl⟩
      exact List.mem_map.mpr ⟨p, (Finset.mem_sort (r := (· ≤ ·))).mpr
        (hsub ((Finset.mem_sort (r := (· ≤ ·))).mp hp)), rfl⟩)
      (biimp_mpr (intend_bar_biimp_conjList_intend_atomTaut ψ)))

/-- Disjunction weakening from conjunctive intentions:
$\vdash (I\varphi \land I\psi) \to I(\varphi \lor \psi)$. -/
theorem intend_and_imp_intend_or (φ ψ : CPLFormula Atom) :
    LogTheorem (((IntFormula.intend φ).and (.intend ψ)).imp (.intend (φ.or ψ))) :=
  imp_trans
    (cpl_mp_of_evalBool (((IntFormula.intend φ).and (.intend ψ)).imp
        ((IntFormula.intend φ).and (.intend (φ.or ψ).bar))) (fun v ↦ by
      simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
      cases (IntFormula.intend φ).evalBool v <;> cases (IntFormula.intend ψ).evalBool v <;>
        cases (IntFormula.intend (φ.or ψ).bar).evalBool v <;> simp)
      (and_intro
        (.cpl (φ := ((IntFormula.intend φ).and (.intend ψ)).imp (.intend φ)) fun v ↦ by
          simp only [IntFormula.evalBool_imp, IntFormula.evalBool_and]
          cases (IntFormula.intend φ).evalBool v <;> cases (IntFormula.intend ψ).evalBool v <;>
            rfl)
        (imp_trans (biimp_mp (.ax4 φ ψ))
          (imp_trans (.ax2 (φ.and ψ))
            (intend_bar_imp_of_vars_subset (ψ := φ.or ψ)
              (by simp only [CPLFormula.vars_and, CPLFormula.vars_or]; exact Finset.Subset.rfl))))))
    (.mp (.ax5 φ (φ.or ψ)) (.nec (.cpl fun v ↦ by
      simp only [CPLFormula.toInt_or, IntFormula.evalBool_imp, IntFormula.evalBool_or]
      cases φ.toInt.evalBool v <;> cases ψ.toInt.evalBool v <;> rfl)))

end LogTheorem

end DerivablePrinciples

end Papers.arxiv_2511_22371
