module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.StateTransition.Module
public import CslibFrontier.DataStructure.StateTransition.Resource
public import CslibFrontier.DataStructure.StateTransition.Amortized
public import CslibFrontier.DataStructure.StateTransition.StepFunction

/-!
# Product Combinators for Relational State-Transition Specifications

This module defines independent product composition (`specProd`, `execProd`, `implProd`,
`sumWeight`, `sumCharge`, `boundProd`, `amortizedProd`) and amortized potential transport
(`module_amortized_of_lower_amortized`) for `Cslib.DataStructure.StateTransitionSpec`, with
semantic evaluation lemmas so downstream modules need not unfold product combinators directly.

## Main definitions

* `specProd`, `callLeft`, `callRight`: independent product specification and tagged calls.
* `execProd`, `implProd`, `sumWeight`, `sumCharge`: product executions, realizers, weights, and
  charges.

## Main results

* `boundProd`, `amortizedProd`, `module_amortized_of_lower_amortized`: compositional resource
  and amortized potential transport.
* `sumCharge_inl`, `sumCharge_inr`, `specProd_valid_inl`, `specProd_valid_inr`,
  `specProd_step_inl`, `specProd_step_inr`, `callLeft_eq`, `callRight_eq`: semantic API lemmas.
-/

public section

namespace Papers.arxiv_2509_05157

open Cslib.DataStructure

section SpecProduct

/-- Independent product of two `StateTransitionSpec`s: states are pairs `(s₁, s₂)` and operations
are tagged `Sum`s acting on one side while leaving the other unchanged. -/
@[expose] def specProd (D E : StateTransitionSpec.{0, 0, 0}) : StateTransitionSpec.{0, 0, 0} where
  State := D.State × E.State
  Op := D.Op ⊕ E.Op
  Result
    | .inl o => D.Result o
    | .inr o => E.Result o
  valid st
    | .inl o => D.valid st.1 o
    | .inr o => E.valid st.2 o
  step st
    | .inl o => fun st' a => D.step st.1 o st'.1 a ∧ st'.2 = st.2
    | .inr o => fun st' a => st'.1 = st.1 ∧ E.step st.2 o st'.2 a

/-- Validity of a left-tagged operation in `specProd D E`. -/
theorem specProd_valid_inl {D E : StateTransitionSpec.{0, 0, 0}}
    (st : (specProd D E).State) (o : D.Op) :
    (specProd D E).valid st (.inl o) ↔ D.valid st.1 o := Iff.rfl

/-- Validity of a right-tagged operation in `specProd D E`. -/
theorem specProd_valid_inr {D E : StateTransitionSpec.{0, 0, 0}}
    (st : (specProd D E).State) (o : E.Op) :
    (specProd D E).valid st (.inr o) ↔ E.valid st.2 o := Iff.rfl

/-- Step relation of a left-tagged operation in `specProd D E`. -/
theorem specProd_step_inl {D E : StateTransitionSpec.{0, 0, 0}}
    (st st' : (specProd D E).State) (o : D.Op) (a : D.Result o) :
    (specProd D E).step st (.inl o) st' a ↔ D.step st.1 o st'.1 a ∧ st'.2 = st.2 := Iff.rfl

/-- Step relation of a right-tagged operation in `specProd D E`. -/
theorem specProd_step_inr {D E : StateTransitionSpec.{0, 0, 0}}
    (st st' : (specProd D E).State) (o : E.Op) (a : E.Result o) :
    (specProd D E).step st (.inr o) st' a ↔ st'.1 = st.1 ∧ E.step st.2 o st'.2 a := Iff.rfl

/-- Execute a single left-component operation inside `specProd D E`. -/
@[expose] def callLeft {D E : StateTransitionSpec.{0, 0, 0}} (o : D.Op) :
    (specProd D E).Client (D.Result o) :=
  (specProd D E).call (.inl o)

/-- Execute a single right-component operation inside `specProd D E`. -/
@[expose] def callRight {D E : StateTransitionSpec.{0, 0, 0}} (o : E.Op) :
    (specProd D E).Client (E.Result o) :=
  (specProd D E).call (.inr o)

/-- Semantic evaluation of `callLeft`. -/
theorem callLeft_eq {D E : StateTransitionSpec.{0, 0, 0}} (o : D.Op) :
    callLeft (E := E) o = (specProd D E).call (.inl o) := rfl

/-- Semantic evaluation of `callRight`. -/
theorem callRight_eq {D E : StateTransitionSpec.{0, 0, 0}} (o : E.Op) :
    callRight (D := D) o = (specProd D E).call (.inr o) := rfl

/-- Combined native execution on `C₁ × C₂` with tagged trace `τ₁ ⊕ τ₂`. -/
@[expose] def execProd {D E : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ τ₁ τ₂ : Type}
    (exec₁ : Execution D C₁ τ₁) (exec₂ : Execution E C₂ τ₂) :
    Execution (specProd D E) (C₁ × C₂) (τ₁ ⊕ τ₂)
  | (c₁, c₂), .inl o, a, (c₁', c₂'), .inl t₁ => exec₁ c₁ o a c₁' t₁ ∧ c₂' = c₂
  | (c₁, c₂), .inr o, a, (c₁', c₂'), .inr t₂ => c₁' = c₁ ∧ exec₂ c₂ o a c₂' t₂
  | _, .inl _, _, _, .inr _ => False
  | _, .inr _, _, _, .inl _ => False

/-- Product of two `StateTransitionImpl`s realizing `specProd D E`. -/
def implProd {D E : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ τ₁ τ₂ : Type}
    {exec₁ : Execution D C₁ τ₁} {exec₂ : Execution E C₂ τ₂}
    (R₁ : StateTransitionImpl D exec₁) (R₂ : StateTransitionImpl E exec₂) :
    StateTransitionImpl (specProd D E) (execProd exec₁ exec₂) where
  rep s c := R₁.rep s.1 c.1 ∧ R₂.rep s.2 c.2
  total {s c} o hr hv := by
    cases o with
    | inl o₁ =>
      obtain ⟨a, c₁', t₁, he₁⟩ := R₁.total o₁ hr.1 hv
      exact ⟨a, (c₁', c.2), .inl t₁, he₁, rfl⟩
    | inr o₂ =>
      obtain ⟨a, c₂', t₂, he₂⟩ := R₂.total o₂ hr.2 hv
      exact ⟨a, (c.1, c₂'), .inr t₂, rfl, he₂⟩
  correct {s c o a c' t} hr hv he := by
    cases o with
    | inl o₁ =>
      cases t with
      | inl t₁ =>
        obtain ⟨he₁, hc₂⟩ := he
        obtain ⟨s₁', hst₁, hr₁'⟩ := R₁.correct hr.1 hv he₁
        exact ⟨(s₁', s.2), ⟨hst₁, rfl⟩, hr₁', hc₂ ▸ hr.2⟩
      | inr _ => exact False.elim he
    | inr o₂ =>
      cases t with
      | inl _ => exact False.elim he
      | inr t₂ =>
        obtain ⟨hc₁, he₂⟩ := he
        obtain ⟨s₂', hst₂, hr₂'⟩ := R₂.correct hr.2 hv he₂
        exact ⟨(s.1, s₂'), ⟨rfl, hst₂⟩, hc₁ ▸ hr.1, hr₂'⟩

/-- Product representation holds iff both component representations hold. -/
theorem implProd_rep_iff {D E : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ τ₁ τ₂ : Type}
    {exec₁ : Execution D C₁ τ₁} {exec₂ : Execution E C₂ τ₂}
    (R₁ : StateTransitionImpl D exec₁) (R₂ : StateTransitionImpl E exec₂)
    (s : D.State × E.State) (c : C₁ × C₂) :
    (implProd R₁ R₂).rep s c ↔ R₁.rep s.1 c.1 ∧ R₂.rep s.2 c.2 := Iff.rfl

/-- Additive weight on tagged traces `τ₁ ⊕ τ₂`. -/
@[expose] def sumWeight {τ₁ τ₂ : Type} (w₁ : τ₁ → ℕ) (w₂ : τ₂ → ℕ) : τ₁ ⊕ τ₂ → ℕ
  | .inl t₁ => w₁ t₁
  | .inr t₂ => w₂ t₂

/-- Left-tagged trace evaluation of `sumWeight`. -/
theorem sumWeight_inl {τ₁ τ₂ : Type} (w₁ : τ₁ → ℕ) (w₂ : τ₂ → ℕ) (t₁ : τ₁) :
    sumWeight w₁ w₂ (.inl t₁) = w₁ t₁ := rfl

/-- Right-tagged trace evaluation of `sumWeight`. -/
theorem sumWeight_inr {τ₁ τ₂ : Type} (w₁ : τ₁ → ℕ) (w₂ : τ₂ → ℕ) (t₂ : τ₂) :
    sumWeight w₁ w₂ (.inr t₂) = w₂ t₂ := rfl

/-- Additive charge on `specProd D E`. -/
@[expose] def sumCharge {D E : StateTransitionSpec.{0, 0, 0}}
    (ch₁ : D.State → D.Op → ℕ) (ch₂ : E.State → E.Op → ℕ) :
    (specProd D E).State → (specProd D E).Op → ℕ
  | st, .inl o₁ => ch₁ st.1 o₁
  | st, .inr o₂ => ch₂ st.2 o₂

/-- Left-tagged operation evaluation of `sumCharge`. -/
theorem sumCharge_inl {D E : StateTransitionSpec.{0, 0, 0}}
    (ch₁ : D.State → D.Op → ℕ) (ch₂ : E.State → E.Op → ℕ)
    (st : (specProd D E).State) (o₁ : D.Op) :
    sumCharge ch₁ ch₂ st (.inl o₁) = ch₁ st.1 o₁ := rfl

/-- Right-tagged operation evaluation of `sumCharge`. -/
theorem sumCharge_inr {D E : StateTransitionSpec.{0, 0, 0}}
    (ch₁ : D.State → D.Op → ℕ) (ch₂ : E.State → E.Op → ℕ)
    (st : (specProd D E).State) (o₂ : E.Op) :
    sumCharge ch₁ ch₂ st (.inr o₂) = ch₂ st.2 o₂ := rfl

/-- Product of worst-case `Bound` certificates. -/
theorem boundProd {D E : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ τ₁ τ₂ : Type}
    {exec₁ : Execution D C₁ τ₁} {exec₂ : Execution E C₂ τ₂}
    {R₁ : StateTransitionImpl D exec₁} {R₂ : StateTransitionImpl E exec₂}
    {w₁ : τ₁ → ℕ} {w₂ : τ₂ → ℕ} {ch₁ : D.State → D.Op → ℕ} {ch₂ : E.State → E.Op → ℕ}
    (B₁ : Bound R₁ w₁ ch₁) (B₂ : Bound R₂ w₂ ch₂) :
    Bound (implProd R₁ R₂) (sumWeight w₁ w₂) (sumCharge ch₁ ch₂) := by
  intro s c o a c' t hr hv he
  cases o with
  | inl o₁ =>
    cases t with
    | inl t₁ => exact B₁ hr.1 hv he.1
    | inr _ => exact False.elim he
  | inr o₂ =>
    cases t with
    | inl _ => exact False.elim he
    | inr t₂ => exact B₂ hr.2 hv he.2

/-- Product of `Amortized` certificates (summing potentials and charges). -/
theorem amortizedProd {D E : StateTransitionSpec.{0, 0, 0}} {C₁ C₂ τ₁ τ₂ : Type}
    {exec₁ : Execution D C₁ τ₁} {exec₂ : Execution E C₂ τ₂}
    {R₁ : StateTransitionImpl D exec₁} {R₂ : StateTransitionImpl E exec₂}
    {w₁ : τ₁ → ℕ} {w₂ : τ₂ → ℕ}
    {Φ₁ : D.State → C₁ → ℕ} {Φ₂ : E.State → C₂ → ℕ}
    {ch₁ : D.State → D.Op → ℕ} {ch₂ : E.State → E.Op → ℕ}
    (A₁ : Amortized R₁ w₁ Φ₁ ch₁) (A₂ : Amortized R₂ w₂ Φ₂ ch₂) :
    Amortized (implProd R₁ R₂) (sumWeight w₁ w₂)
      (fun st c => Φ₁ st.1 c.1 + Φ₂ st.2 c.2) (sumCharge ch₁ ch₂) where
  step {s c o a c' t} hr hv he := by
    cases o with
    | inl o₁ =>
      cases t with
      | inl t₁ =>
        obtain ⟨he₁, hc₂⟩ := he
        obtain ⟨s₁', hst₁, hr₁', hpot₁⟩ := A₁.step hr.1 hv he₁
        refine ⟨(s₁', s.2), ⟨hst₁, rfl⟩, ⟨hr₁', hc₂ ▸ hr.2⟩, ?_⟩
        dsimp only
        rw [sumWeight_inl, sumCharge_inl, hc₂]
        omega
      | inr _ => exact False.elim he
    | inr o₂ =>
      cases t with
      | inl _ => exact False.elim he
      | inr t₂ =>
        obtain ⟨hc₁, he₂⟩ := he
        obtain ⟨s₂', hst₂, hr₂', hpot₂⟩ := A₂.step hr.2 hv he₂
        refine ⟨(s.1, s₂'), ⟨rfl, hst₂⟩, ⟨hc₁ ▸ hr.1, hr₂'⟩, ?_⟩
        dsimp only
        rw [sumWeight_inr, sumCharge_inr, hc₁]
        omega

/-- Transport an `Amortized` certificate through any semantic `Module M : Module D E` when each
method's transcript charge on the lower interface is bounded by `budget s o`. -/
theorem module_amortized_of_lower_amortized {D E : StateTransitionSpec.{0, 0, 0}}
    {C τ : Type} {exec : Execution E C τ}
    (M : Module D E) (R : StateTransitionImpl E exec)
    {weight : τ → ℕ} {Φ : E.State → C → ℕ} {lowerCharge : E.State → E.Op → ℕ}
    (A : Amortized R weight Φ lowerCharge)
    (budget : D.State → D.Op → ℕ)
    (hbudget : ∀ {s e} o {a e' tr}, M.rep s e → D.valid s o →
      E.ClientRun e (M.methods o) a e' tr →
        E.totalCostTranscript lowerCharge e tr ≤ budget s o)
    {α : Type} {p : D.Client α} {s : D.State} {e : E.State} {c c' : C} {a : α}
    {chunks : List (List τ)}
    (hM : M.rep s e) (hR : R.rep e c) (hv : D.DemonicValid s p)
    (he : Executes (fun x o a y ts => Executes exec (M.methods o) x a y ts)
      p c a c' chunks) :
    ∃ s' tr_D e', D.ClientRun s p a s' tr_D ∧ M.rep s' e' ∧ R.rep e' c' ∧
      total (total weight) chunks + Φ e' c' ≤
        D.totalCostTranscript budget s tr_D + Φ e c := by
  induction he generalizing s e with
  | pure a c =>
    exact ⟨s, [], e, .pure s a, hM, hR, Nat.le_refl _⟩
  | @call o k c res c₁ ts b c₂ chunks hm hk ih =>
    obtain ⟨hv_o, hv_k⟩ := (D.demonicValid_liftBind_iff s o k).mp hv
    obtain ⟨e₁, tr₁, hrun₁, hR₁, _, hpot₁⟩ := A.demonic hR (M.valid o hM hv_o) hm
    obtain ⟨s₁, hstep₁, hM₁⟩ := M.correct o hM hv_o hrun₁
    have hbud := hbudget o hM hv_o hrun₁
    obtain ⟨s₂, tr_D, e₂, hrun_D, hM₂, hR₂, hpot₂⟩ := ih hM₁ hR₁ (hv_k s₁ res hstep₁)
    refine ⟨s₂, ⟨o, res, s₁⟩ :: tr_D, e₂, .liftBind o k res hv_o hstep₁ hrun_D, hM₂, hR₂, ?_⟩
    simp only [total_cons, StateTransitionSpec.totalCostTranscript_cons]
    omega

end SpecProduct

end Papers.arxiv_2509_05157
