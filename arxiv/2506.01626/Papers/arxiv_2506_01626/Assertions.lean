module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Ignacij Jereb, Alex Simpson, "Safety,
   Relative Tightness and the Probabilistic Frame Rule", arXiv:2506.01626,
   https://arxiv.org/abs/2506.01626, DOI: https://doi.org/10.46298/entics.16743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01626.Language
import Mathlib.Data.Set.Finite.Basic

/-!
# Semantic Assertions and Separating Conjunction

Formalization of Section 4 (`section:assertions`) of Jereb & Simpson, *Safety, Relative
Tightness and the Probabilistic Frame Rule* (`arXiv:2506.01626`).

## Main definitions

* `SemanticAssertion`: partial truth-valued function on random states satisfying axioms (SA1),
  (SA2), and (SA3).
* `SemanticAssertion.Defined`, `SemanticAssertion.Satisfies`, `SemanticAssertion.Refutes`:
  definedness, satisfaction (`Σ ⊨ Φ`), and refutation.
* `SemanticAssertion.top`, `ofBool`, `eqExpr`, `distExpr`, `detExpr`, `neg`, `and`, `or`, `imp`,
  `condMod`, `sepConj`: semantic assertion constructors including classical connectives, the
  conditioning modality `C_E Φ`, and the separating conjunction `Φ * Ψ`.

## Main results

* `SemanticAssertion.fv_unique`: (SA2) uniquely determines the footprint `FV(Φ)`.
* `SemanticAssertion.restrict_eval_eq`: Equation (12) (`eqn:SAA-SAB`).
* `SemanticAssertion.eval_eq_of_rvDist_eq`: (SA3) implies dependence solely on `p_Σ`.
* `SemanticAssertion.satisfies_sepConj_iff_restricted`: Equation (13) (`star-B`).
* `SemanticAssertion.satisfies_sepConj_iff_exists_subsets`: Equation (14) (`star-C`).
* `SemanticAssertion.sepConj_overlap_deterministic`: overlapping footprint variables in `Φ * Ψ`
  are necessarily deterministic.
-/

public section

namespace Papers.arxiv_2506_01626

universe u

/-- A semantic assertion `Φ` is a partial function from random states to `{tt, ff}` satisfying
axioms (SA1), (SA2), and (SA3) (Section 4). -/
structure SemanticAssertion (Var : Type u) : Type (u + 1) where
  /-- Partial satisfaction evaluation `Σ ↦ (Σ ⊨ Φ) ∈ {none, some true, some false}`. -/
  eval : (Ω : SampleSpace.{u}) → (Ω → State Var) → Option Bool
  /-- Footprint variables `FV(Φ) ⊆ Var`. -/
  fv : Set Var
  /-- The footprint variable set is finite. -/
  fv_finite : fv.Finite
  /-- (SA1): If `Σ ⊑ Σ'` and `(Σ ⊨ Φ)↓`, then `(Σ ⊨ Φ) = (Σ' ⊨ Φ)`. -/
  sa1 : ∀ {Ω : SampleSpace.{u}} {S S' : Ω → State Var},
    (∀ ω : Ω, S ω ≤ S' ω) → (eval Ω S).isSome → eval Ω S = eval Ω S'
  /-- (SA2): `(Σ ⊨ Φ)↓` iff `Σ` is `FV(Φ)`-total. -/
  sa2 : ∀ {Ω : SampleSpace.{u}} {S : Ω → State Var},
    (eval Ω S).isSome ↔ RandomState.IsTotalOn Ω S fv
  /-- (SA3): Sample space morphisms preserve `(Σ ⊨ Φ)`. -/
  sa3 : ∀ {Ω' Ω : SampleSpace.{u}} (q : SampleSpaceHom Ω' Ω) (S : Ω → State Var),
    eval Ω' (S ∘ q) = eval Ω S

namespace SemanticAssertion

variable {Var : Type u}

/-- Definedness `(Σ ⊨ Φ)↓`. -/
def Defined (Φ : SemanticAssertion Var) (Ω : SampleSpace.{u}) (S : Ω → State Var) : Prop :=
  (Φ.eval Ω S).isSome

/-- Satisfaction `Σ ⊨ Φ` (i.e., `(Σ ⊨ Φ) = tt`). -/
def Satisfies (Φ : SemanticAssertion Var) (Ω : SampleSpace.{u}) (S : Ω → State Var) : Prop :=
  Φ.eval Ω S = some true

/-- Refutation `(Σ ⊨ Φ) = ff`. -/
def Refutes (Φ : SemanticAssertion Var) (Ω : SampleSpace.{u}) (S : Ω → State Var) : Prop :=
  Φ.eval Ω S = some false

/-- Satisfaction implies definedness. -/
theorem Defined.of_satisfies {Φ : SemanticAssertion Var} {Ω : SampleSpace.{u}}
    {S : Ω → State Var} (h : Φ.Satisfies Ω S) : Φ.Defined Ω S := by
  rw [Defined, Satisfies] at *
  simp [h]

/-- Refutation implies definedness. -/
theorem Defined.of_refutes {Φ : SemanticAssertion Var} {Ω : SampleSpace.{u}}
    {S : Ω → State Var} (h : Φ.Refutes Ω S) : Φ.Defined Ω S := by
  rw [Defined, Refutes] at *
  simp [h]

/-- Definedness characterization via `FV(Φ)`-totality (SA2). -/
theorem defined_iff_isTotalOn (Φ : SemanticAssertion Var) (Ω : SampleSpace.{u})
    (S : Ω → State Var) : Φ.Defined Ω S ↔ RandomState.IsTotalOn Ω S Φ.fv :=
  Φ.sa2

/-- Satisfaction of `Φ` implies `FV(Φ)`-totality of the random state. -/
theorem isTotalOn_of_satisfies {Φ : SemanticAssertion Var} {Ω : SampleSpace.{u}}
    {S : Ω → State Var} (h : Φ.Satisfies Ω S) : RandomState.IsTotalOn Ω S Φ.fv :=
  (Φ.defined_iff_isTotalOn Ω S).mp (Defined.of_satisfies h)

/-- Satisfaction is preserved upward under the state order `Σ ⊑ Σ'`. -/
theorem Satisfies.mono {Φ : SemanticAssertion Var} {Ω : SampleSpace.{u}}
    {S S' : Ω → State Var} (h : Φ.Satisfies Ω S) (hle : ∀ ω : Ω, S ω ≤ S' ω) :
    Φ.Satisfies Ω S' := by
  rw [Satisfies, ← Φ.sa1 hle (Defined.of_satisfies h)]
  exact h

/-- Satisfaction is invariant under sample space morphisms (SA3). -/
theorem satisfies_comp_hom (Φ : SemanticAssertion Var) {Ω' Ω : SampleSpace.{u}}
    (q : SampleSpaceHom Ω' Ω) (S : Ω → State Var) :
    Φ.Satisfies Ω' (S ∘ q) ↔ Φ.Satisfies Ω S := by
  simp only [Satisfies, Φ.sa3]

/-- Uniqueness of footprint variables `FV(Φ)` from (SA2) (Section 4). -/
theorem fv_unique {eval : (Ω : SampleSpace.{u}) → (Ω → State Var) → Option Bool}
    {U V : Set Var} (hU : U.Finite) (hV : V.Finite)
    (h1 : ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var),
      (eval Ω S).isSome ↔ RandomState.IsTotalOn Ω S U)
    (h2 : ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var),
      (eval Ω S).isSome ↔ RandomState.IsTotalOn Ω S V) :
    U = V := by
  apply Set.Subset.antisymm
  · intro x hx
    let S : SampleSpace.punit.{u} → State Var := fun _ ↦ State.zeroOn V hV
    have htotV : RandomState.IsTotalOn SampleSpace.punit S V := by
      rw [RandomState.isTotalOn_iff_forall]
      intro _
      rw [State.isTotalOn_iff_subset, State.dom_zeroOn]
    have htotU : RandomState.IsTotalOn SampleSpace.punit S U :=
      (h1 SampleSpace.punit S).mp ((h2 SampleSpace.punit S).mpr htotV)
    have hsub := ((RandomState.isTotalOn_iff_forall _ _ _).mp htotU PUnit.unit)
    rw [State.isTotalOn_iff_subset, State.dom_zeroOn] at hsub
    exact hsub hx
  · intro x hx
    let S : SampleSpace.punit.{u} → State Var := fun _ ↦ State.zeroOn U hU
    have htotU : RandomState.IsTotalOn SampleSpace.punit S U := by
      rw [RandomState.isTotalOn_iff_forall]
      intro _
      rw [State.isTotalOn_iff_subset, State.dom_zeroOn]
    have htotV : RandomState.IsTotalOn SampleSpace.punit S V :=
      (h2 SampleSpace.punit S).mp ((h1 SampleSpace.punit S).mpr htotU)
    have hsub := ((RandomState.isTotalOn_iff_forall _ _ _).mp htotV PUnit.unit)
    rw [State.isTotalOn_iff_subset, State.dom_zeroOn] at hsub
    exact hsub hx

/-- Extensionality for semantic assertions: equality of `eval` implies equality of assertions. -/
@[ext]
theorem ext {Φ Ψ : SemanticAssertion Var}
    (h : ∀ (Ω : SampleSpace.{u}) (S : Ω → State Var), Φ.eval Ω S = Ψ.eval Ω S) :
    Φ = Ψ := by
  have hfv : Φ.fv = Ψ.fv := fv_unique Φ.fv_finite Ψ.fv_finite
    (fun Ω S ↦ Φ.sa2)
    (fun Ω S ↦ by rw [h Ω S]; exact Ψ.sa2)
  have heval : Φ.eval = Ψ.eval := by
    funext Ω S
    exact h Ω S
  cases Φ
  cases Ψ
  cases heval
  cases hfv
  rfl

/-- Equation (12) (`eqn:SAA-SAB`): when `(Σ ⊨ Φ)↓`, restricting `Σ` to `FV(Φ)` preserves
definedness and truth value. -/
theorem restrict_eval_eq (Φ : SemanticAssertion Var) {Ω : SampleSpace.{u}}
    {S : Ω → State Var} (hdef : Φ.Defined Ω S) :
    Φ.Defined Ω (RandomState.restrict S Φ.fv) ∧
      Φ.eval Ω S = Φ.eval Ω (RandomState.restrict S Φ.fv) := by
  have hdefR : Φ.Defined Ω (RandomState.restrict S Φ.fv) := by
    rw [Defined, Φ.sa2, RandomState.isTotalOn_restrict_self]
    exact Φ.sa2.mp hdef
  refine ⟨hdefR, ?_⟩
  exact (Φ.sa1 (fun ω ↦ RandomState.restrict_le S Φ.fv ω) hdefR).symm

/-- Satisfaction on `Σ|_{FV(Φ)}` is equivalent to satisfaction on `Σ`. -/
theorem satisfies_restrict_iff (Φ : SemanticAssertion Var) (Ω : SampleSpace.{u})
    (S : Ω → State Var) :
    Φ.Satisfies Ω (RandomState.restrict S Φ.fv) ↔ Φ.Satisfies Ω S := by
  constructor
  · intro h
    exact h.mono (fun ω ↦ RandomState.restrict_le S Φ.fv ω)
  · intro h
    have heq := (Φ.restrict_eval_eq (Defined.of_satisfies h)).2
    rw [Satisfies, ← heq]
    exact h

/-- Remark following (SA3): `Φ.eval Ω S` depends only on the pushforward distribution `p_S`. -/
theorem eval_eq_of_rvDist_eq (Φ : SemanticAssertion Var)
    {Ω₁ Ω₂ : SampleSpace.{u}} {S₁ : Ω₁ → State Var} {S₂ : Ω₂ → State Var}
    (hdist : rvDist Ω₁ S₁ = rvDist Ω₂ S₂) :
    Φ.eval Ω₁ S₁ = Φ.eval Ω₂ S₂ := by
  rw [eq_val_comp_rvDistHom Ω₁ S₁, Φ.sa3, eq_val_comp_rvDistHom Ω₂ S₂, Φ.sa3, hdist]

/-- Converse of the (SA3) remark: any evaluation factoring through `rvDist` satisfies (SA3). -/
theorem sa3_of_factors_through_rvDist
    (F : PMF (State Var) → Option Bool) {Ω' Ω : SampleSpace.{u}}
    (q : SampleSpaceHom Ω' Ω) (S : Ω → State Var) :
    F (rvDist Ω' (S ∘ q)) = F (rvDist Ω S) := by
  rw [rvDist_comp_hom]

/-! ### Semantic assertion constructors (Section 4) -/

/-- Helper to construct a semantic assertion from a finite footprint `V` and a truth predicate
on `V`-total random states. -/
private noncomputable def mkOfPred (V : Set Var) (hV : V.Finite)
    (P : (Ω : SampleSpace.{u}) → (Ω → State Var) → Prop)
    (hmono : ∀ {Ω : SampleSpace.{u}} {S S' : Ω → State Var},
      (∀ ω : Ω, S ω ≤ S' ω) → RandomState.IsTotalOn Ω S V → (P Ω S ↔ P Ω S'))
    (hhom : ∀ {Ω' Ω : SampleSpace.{u}} (q : SampleSpaceHom Ω' Ω) (S : Ω → State Var),
      RandomState.IsTotalOn Ω S V → (P Ω' (S ∘ q) ↔ P Ω S)) :
    SemanticAssertion Var where
  eval Ω S := by
    classical
    exact if RandomState.IsTotalOn Ω S V then some (decide (P Ω S)) else none
  fv := V
  fv_finite := hV
  sa1 := by
    classical
    intro Ω S S' hle hdef
    have htot : RandomState.IsTotalOn Ω S V := by
      by_contra hnt
      simp [hnt] at hdef
    have htot' : RandomState.IsTotalOn Ω S' V := by
      rw [RandomState.isTotalOn_iff_forall] at htot ⊢
      intro ω
      exact (htot ω).mono_state (hle ω)
    simp only [htot, htot', ite_true, Option.some.injEq, decide_eq_decide]
    exact hmono hle htot
  sa2 := by
    classical
    intro Ω S
    by_cases htot : RandomState.IsTotalOn Ω S V <;> simp [htot]
  sa3 := by
    classical
    intro Ω' Ω q S
    by_cases htot : RandomState.IsTotalOn Ω S V
    · have htot' : RandomState.IsTotalOn Ω' (S ∘ q) V :=
        (RandomState.isTotalOn_comp_hom q S V).mpr htot
      simp only [htot, htot', ite_true, Option.some.injEq, decide_eq_decide]
      exact hhom q S htot
    · have htot' : ¬ RandomState.IsTotalOn Ω' (S ∘ q) V := fun ht ↦
        htot ((RandomState.isTotalOn_comp_hom q S V).mp ht)
      simp only [htot, htot', ite_false]

private theorem satisfies_mkOfPred {V : Set Var} {hV : V.Finite}
    {P : (Ω : SampleSpace.{u}) → (Ω → State Var) → Prop} {hmono} {hhom}
    {Ω : SampleSpace.{u}} {S : Ω → State Var} :
    (mkOfPred V hV P hmono hhom).Satisfies Ω S ↔ RandomState.IsTotalOn Ω S V ∧ P Ω S := by
  classical
  simp only [Satisfies, mkOfPred]
  by_cases htot : RandomState.IsTotalOn Ω S V <;> simp [htot]

/-- The always-true assertion `⊤` with empty footprint `FV(⊤) = ∅`. -/
def top : SemanticAssertion Var where
  eval _ _ := some true
  fv := ∅
  fv_finite := Set.finite_empty
  sa1 _ _ := rfl
  sa2 := by
    intro Ω S
    simp only [Option.isSome_some, true_iff, RandomState.isTotalOn_iff_forall]
    intro ω
    rw [State.isTotalOn_iff_subset]
    exact Set.empty_subset _
  sa3 _ _ := rfl

@[simp]
theorem fv_top : (top (Var := Var)).fv = ∅ := by
  rfl

@[simp]
theorem satisfies_top (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    (top (Var := Var)).Satisfies Ω S := by
  rfl

/-- Boolean expression assertion `[B]` with `FV([B]) = Var(B)` and
`Σ ⊨ [B] ↔ Pr[⟦B⟧_Σ = tt] = 1` (Section 4). -/
noncomputable def ofBool (L : ExprSignature Var) (b : L.BoolExpr) : SemanticAssertion Var :=
  mkOfPred (L.boolVars b) (L.boolVars_finite b)
    (fun Ω S ↦ eventProb Ω (fun ω ↦ L.evalBoolState b (S ω) = some true) = 1)
    (by
      intro Ω S S' hle htot
      rw [eventProb_eq_one_iff, eventProb_eq_one_iff]
      rw [RandomState.isTotalOn_iff_forall] at htot
      have heq : ∀ ω, L.evalBoolState b (S ω) = L.evalBoolState b (S' ω) := fun ω ↦
        L.evalBoolState_congr b (fun x hx ↦ (hle ω x ((htot ω).mem_dom hx)).symm)
      simp_rw [heq])
    (by
      intro Ω' Ω q S _
      change eventProb Ω' (fun ω' ↦ L.evalBoolState b (S (q ω')) = some true) = 1 ↔ _
      rw [eventProb_comp_hom q (fun ω ↦ L.evalBoolState b (S ω) = some true)])

/-- Footprint of `[B]` is `Var(B)`. -/
@[simp]
theorem fv_ofBool (L : ExprSignature Var) (b : L.BoolExpr) :
    (ofBool L b).fv = L.boolVars b := by
  rfl

/-- Satisfaction characterization of `[B]`. -/
theorem satisfies_ofBool_iff (L : ExprSignature Var) (b : L.BoolExpr)
    (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    (ofBool L b).Satisfies Ω S ↔
      RandomState.IsTotalOn Ω S (L.boolVars b) ∧
        eventProb Ω (fun ω ↦ L.evalBoolState b (S ω) = some true) = 1 :=
  satisfies_mkOfPred

/-- Pointwise satisfaction characterization of `[B]`. -/
theorem satisfies_ofBool_iff_forall (L : ExprSignature Var) (b : L.BoolExpr)
    (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    (ofBool L b).Satisfies Ω S ↔ ∀ ω : Ω, L.evalBoolState b (S ω) = some true := by
  rw [satisfies_ofBool_iff, eventProb_eq_one_iff, RandomState.isTotalOn_iff_forall]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro h
    refine ⟨fun ω ↦ (L.evalBoolState_isSome_iff b (S ω)).mp (by simp [h ω]), h⟩

/-- Integer-expression equality assertion `[E₁ = E₂]` (Section 4). -/
noncomputable def eqExpr (L : ExprSignature Var) (e₁ e₂ : L.IntExpr) : SemanticAssertion Var :=
  mkOfPred (L.intVars e₁ ∪ L.intVars e₂) ((L.intVars_finite e₁).union (L.intVars_finite e₂))
    (fun Ω S ↦ eventProb Ω (fun ω ↦ L.evalIntState e₁ (S ω) = L.evalIntState e₂ (S ω)) = 1)
    (by
      intro Ω S S' hle htot
      rw [eventProb_eq_one_iff, eventProb_eq_one_iff]
      rw [RandomState.isTotalOn_iff_forall] at htot
      have h1 : ∀ ω, L.evalIntState e₁ (S ω) = L.evalIntState e₁ (S' ω) := fun ω ↦
        L.evalIntState_congr e₁ (fun x hx ↦ (hle ω x ((htot ω).mem_dom (Or.inl hx))).symm)
      have h2 : ∀ ω, L.evalIntState e₂ (S ω) = L.evalIntState e₂ (S' ω) := fun ω ↦
        L.evalIntState_congr e₂ (fun x hx ↦ (hle ω x ((htot ω).mem_dom (Or.inr hx))).symm)
      simp_rw [h1, h2])
    (by
      intro Ω' Ω q S _
      change eventProb Ω' (fun ω' ↦ L.evalIntState e₁ (S (q ω')) =
          L.evalIntState e₂ (S (q ω'))) = 1 ↔ _
      rw [eventProb_comp_hom q (fun ω ↦ L.evalIntState e₁ (S ω) = L.evalIntState e₂ (S ω))])

/-- Satisfaction characterization of `[E₁ = E₂]`. -/
theorem satisfies_eqExpr_iff (L : ExprSignature Var) (e₁ e₂ : L.IntExpr)
    (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    (eqExpr L e₁ e₂).Satisfies Ω S ↔
      RandomState.IsTotalOn Ω S (L.intVars e₁ ∪ L.intVars e₂) ∧
        eventProb Ω (fun ω ↦ L.evalIntState e₁ (S ω) = L.evalIntState e₂ (S ω)) = 1 :=
  satisfies_mkOfPred

/-- Distribution assertion `E ~ D` with `FV(E ~ D) = Var(E) ∪ Var(D)` (Section 4). -/
noncomputable def distExpr (L : ExprSignature Var) (e : L.IntExpr) (d : L.DistExpr) :
    SemanticAssertion Var :=
  mkOfPred (L.intVars e ∪ L.distVars d) ((L.intVars_finite e).union (L.distVars_finite d))
    (fun Ω S ↦ ∀ (μ : PMF ℤ) (hμ : some μ ∈ rvSupp Ω (fun ω ↦ L.evalDistState d (S ω))),
      rvDist (condSampleSpace Ω (fun ω ↦ L.evalDistState d (S ω)) (some μ) hμ)
        (condRV (ha := hμ) (fun ω ↦ L.evalIntState e (S ω))) = μ.map some)
    (by
      intro Ω S S' hle htot
      rw [RandomState.isTotalOn_iff_forall] at htot
      have he : (fun ω ↦ L.evalIntState e (S ω)) = (fun ω ↦ L.evalIntState e (S' ω)) :=
        funext fun ω ↦ L.evalIntState_congr e
          (fun x hx ↦ (hle ω x ((htot ω).mem_dom (Or.inl hx))).symm)
      have hd : (fun ω ↦ L.evalDistState d (S ω)) = (fun ω ↦ L.evalDistState d (S' ω)) :=
        funext fun ω ↦ L.evalDistState_congr d
          (fun x hx ↦ (hle ω x ((htot ω).mem_dom (Or.inr hx))).symm)
      rw [he, hd])
    (by
      intro Ω' Ω q S _
      constructor
      · intro h μ hμ
        have hμ' : some μ ∈ rvSupp Ω' ((fun ω ↦ L.evalDistState d (S ω)) ∘ q) := by
          rwa [rvSupp_comp_hom]
        have hEq := rvDist_condRV_comp_hom q (fun ω ↦ L.evalDistState d (S ω))
          (fun ω ↦ L.evalIntState e (S ω)) (some μ) hμ
        rw [← hEq]
        exact h μ hμ'
      · intro h μ hμ'
        have hμ : some μ ∈ rvSupp Ω (fun ω ↦ L.evalDistState d (S ω)) := by
          have hcomp : (fun ω' ↦ L.evalDistState d ((S ∘ q) ω')) =
              (fun ω ↦ L.evalDistState d (S ω)) ∘ q := rfl
          rw [hcomp, rvSupp_comp_hom] at hμ'
          exact hμ'
        have hEq := rvDist_condRV_comp_hom q (fun ω ↦ L.evalDistState d (S ω))
          (fun ω ↦ L.evalIntState e (S ω)) (some μ) hμ
        exact hEq.trans (h μ hμ))

/-- Footprint of `E ~ D` is `Var(E) ∪ Var(D)`. -/
@[simp]
theorem fv_distExpr (L : ExprSignature Var) (e : L.IntExpr) (d : L.DistExpr) :
    (distExpr L e d).fv = L.intVars e ∪ L.distVars d := by
  rfl

/-- Satisfaction characterization of `E ~ D`. -/
theorem satisfies_distExpr_iff (L : ExprSignature Var) (e : L.IntExpr) (d : L.DistExpr)
    (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    (distExpr L e d).Satisfies Ω S ↔
      RandomState.IsTotalOn Ω S (L.intVars e ∪ L.distVars d) ∧
        ∀ (μ : PMF ℤ) (hμ : some μ ∈ rvSupp Ω (fun ω ↦ L.evalDistState d (S ω))),
          rvDist (condSampleSpace Ω (fun ω ↦ L.evalDistState d (S ω)) (some μ) hμ)
            (condRV (ha := hμ) (fun ω ↦ L.evalIntState e (S ω))) = μ.map some :=
  satisfies_mkOfPred

/-- Determinism assertion `Det(E)` with `FV(Det(E)) = Var(E)` and
`Σ ⊨ Det(E) ↔ ∃ n ∈ ℤ, Pr[⟦E⟧_Σ = n] = 1` (Section 4). -/
noncomputable def detExpr (L : ExprSignature Var) (e : L.IntExpr) : SemanticAssertion Var :=
  mkOfPred (L.intVars e) (L.intVars_finite e)
    (fun Ω S ↦ ∃ n : ℤ, eventProb Ω (fun ω ↦ L.evalIntState e (S ω) = some n) = 1)
    (by
      intro Ω S S' hle htot
      rw [RandomState.isTotalOn_iff_forall] at htot
      have he : ∀ ω, L.evalIntState e (S ω) = L.evalIntState e (S' ω) := fun ω ↦
        L.evalIntState_congr e (fun x hx ↦ (hle ω x ((htot ω).mem_dom hx)).symm)
      simp_rw [he])
    (by
      intro Ω' Ω q S _
      constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
      · have h := eventProb_comp_hom q (fun ω ↦ L.evalIntState e (S ω) = some n)
        exact h.symm.trans hn
      · have h := eventProb_comp_hom q (fun ω ↦ L.evalIntState e (S ω) = some n)
        exact h.trans hn)

/-- Footprint of `Det(E)` is `Var(E)`. -/
@[simp]
theorem fv_detExpr (L : ExprSignature Var) (e : L.IntExpr) :
    (detExpr L e).fv = L.intVars e := by
  rfl

/-- Satisfaction characterization of `Det(E)`. -/
theorem satisfies_detExpr_iff (L : ExprSignature Var) (e : L.IntExpr)
    (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    (detExpr L e).Satisfies Ω S ↔
      RandomState.IsTotalOn Ω S (L.intVars e) ∧
        ∃ n : ℤ, eventProb Ω (fun ω ↦ L.evalIntState e (S ω) = some n) = 1 :=
  satisfies_mkOfPred

/-- Classical negation `¬ Φ` (Section 4). -/
def neg (Φ : SemanticAssertion Var) : SemanticAssertion Var where
  eval Ω S := (Φ.eval Ω S).map (! ·)
  fv := Φ.fv
  fv_finite := Φ.fv_finite
  sa1 {Ω S S'} hle hdef := by
    have hdef' : (Φ.eval Ω S).isSome := by simpa using hdef
    rw [Φ.sa1 hle hdef']
  sa2 := by
    intro Ω S
    simp only [Option.isSome_map]
    exact Φ.sa2
  sa3 q S := by
    simp only [Φ.sa3]

/-- Classical conjunction `Φ ∧ Ψ` (Section 4). -/
def and (Φ Ψ : SemanticAssertion Var) : SemanticAssertion Var where
  eval Ω S := match Φ.eval Ω S, Ψ.eval Ω S with
    | some a, some b => some (a && b)
    | _, _ => none
  fv := Φ.fv ∪ Ψ.fv
  fv_finite := Φ.fv_finite.union Ψ.fv_finite
  sa1 hle hdef := by
    cases h1 : Φ.eval _ _ with
    | none => simp [h1] at hdef
    | some a =>
      cases h2 : Ψ.eval _ _ with
      | none => simp [h1, h2] at hdef
      | some b =>
        have e1 := Φ.sa1 hle (by simp [h1])
        have e2 := Ψ.sa1 hle (by simp [h2])
        rw [← e1, ← e2, h1, h2]
  sa2 := by
    intro Ω S
    rw [RandomState.isTotalOn_union_iff, ← Φ.sa2, ← Ψ.sa2]
    cases Φ.eval Ω S <;> cases Ψ.eval Ω S <;> simp
  sa3 q S := by
    simp only [Φ.sa3, Ψ.sa3]

/-- Classical disjunction `Φ ∨ Ψ` (Section 4). -/
def or (Φ Ψ : SemanticAssertion Var) : SemanticAssertion Var where
  eval Ω S := match Φ.eval Ω S, Ψ.eval Ω S with
    | some a, some b => some (a || b)
    | _, _ => none
  fv := Φ.fv ∪ Ψ.fv
  fv_finite := Φ.fv_finite.union Ψ.fv_finite
  sa1 hle hdef := by
    cases h1 : Φ.eval _ _ with
    | none => simp [h1] at hdef
    | some a =>
      cases h2 : Ψ.eval _ _ with
      | none => simp [h1, h2] at hdef
      | some b =>
        have e1 := Φ.sa1 hle (by simp [h1])
        have e2 := Ψ.sa1 hle (by simp [h2])
        rw [← e1, ← e2, h1, h2]
  sa2 := by
    intro Ω S
    rw [RandomState.isTotalOn_union_iff, ← Φ.sa2, ← Ψ.sa2]
    cases Φ.eval Ω S <;> cases Ψ.eval Ω S <;> simp
  sa3 q S := by
    simp only [Φ.sa3, Ψ.sa3]

/-- Classical implication `Φ → Ψ` (Section 4). -/
def imp (Φ Ψ : SemanticAssertion Var) : SemanticAssertion Var where
  eval Ω S := match Φ.eval Ω S, Ψ.eval Ω S with
    | some a, some b => some (!a || b)
    | _, _ => none
  fv := Φ.fv ∪ Ψ.fv
  fv_finite := Φ.fv_finite.union Ψ.fv_finite
  sa1 hle hdef := by
    cases h1 : Φ.eval _ _ with
    | none => simp [h1] at hdef
    | some a =>
      cases h2 : Ψ.eval _ _ with
      | none => simp [h1, h2] at hdef
      | some b =>
        have e1 := Φ.sa1 hle (by simp [h1])
        have e2 := Ψ.sa1 hle (by simp [h2])
        rw [← e1, ← e2, h1, h2]
  sa2 := by
    intro Ω S
    rw [RandomState.isTotalOn_union_iff, ← Φ.sa2, ← Ψ.sa2]
    cases Φ.eval Ω S <;> cases Ψ.eval Ω S <;> simp
  sa3 q S := by
    simp only [Φ.sa3, Ψ.sa3]

/-- Satisfaction of `Φ ∧ Ψ` holds iff both `Φ` and `Ψ` are satisfied. -/
theorem satisfies_and_iff (Φ Ψ : SemanticAssertion Var) (Ω : SampleSpace.{u})
    (S : Ω → State Var) :
    (Φ.and Ψ).Satisfies Ω S ↔ Φ.Satisfies Ω S ∧ Ψ.Satisfies Ω S := by
  simp only [Satisfies, and]
  cases Φ.eval Ω S <;> cases Ψ.eval Ω S <;> simp

/-- Conditioning modality `C_E Φ` with `FV(C_E Φ) = Var(E) ∪ FV(Φ)` (Section 4). -/
noncomputable def condMod (L : ExprSignature Var) (e : L.IntExpr)
    (Φ : SemanticAssertion Var) : SemanticAssertion Var :=
  mkOfPred (L.intVars e ∪ Φ.fv) ((L.intVars_finite e).union Φ.fv_finite)
    (fun Ω S ↦ ∀ (n : ℤ) (hn : some n ∈ rvSupp Ω (fun ω ↦ L.evalIntState e (S ω))),
      Φ.Satisfies (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn)
        (condRV (ha := hn) S))
    (by
      intro Ω S S' hle htot
      rw [RandomState.isTotalOn_iff_forall] at htot
      have he : (fun ω ↦ L.evalIntState e (S ω)) = (fun ω ↦ L.evalIntState e (S' ω)) :=
        funext fun ω ↦ L.evalIntState_congr e
          (fun x hx ↦ (hle ω x ((htot ω).mem_dom (Or.inl hx))).symm)
      constructor
      · intro h n hn'
        have hn : some n ∈ rvSupp Ω (fun ω ↦ L.evalIntState e (S ω)) := by rwa [he]
        have hS := h n hn
        have hS' : Φ.Satisfies
            (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn)
            (condRV (ha := hn) S') :=
          hS.mono (fun ω ↦ by rw [condRV_apply, condRV_apply]; exact hle ω.1)
        have hdist : rvDist (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn)
              (condRV (ha := hn) S') =
            rvDist (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S' ω)) (some n) hn')
              (condRV (ha := hn') S') := by
          have hpair : (fun ω ↦ (L.evalIntState e (S ω), S' ω)) =
              fun ω ↦ (L.evalIntState e (S' ω), S' ω) :=
            funext fun ω ↦ congr_arg (·, S' ω) (congr_fun he ω)
          ext τ
          rw [rvDist_condRV, rvDist_condRV, hpair, he]
        rw [Satisfies, ← Φ.eval_eq_of_rvDist_eq hdist]
        exact hS'
      · intro h n hn
        have hn' : some n ∈ rvSupp Ω (fun ω ↦ L.evalIntState e (S' ω)) := by rwa [← he]
        have hS' := h n hn'
        have hdist : rvDist (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn)
              (condRV (ha := hn) S') =
            rvDist (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S' ω)) (some n) hn')
              (condRV (ha := hn') S') := by
          have hpair : (fun ω ↦ (L.evalIntState e (S ω), S' ω)) =
              fun ω ↦ (L.evalIntState e (S' ω), S' ω) :=
            funext fun ω ↦ congr_arg (·, S' ω) (congr_fun he ω)
          ext τ
          rw [rvDist_condRV, rvDist_condRV, hpair, he]
        have hS'_on_S : Φ.Satisfies
            (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn)
            (condRV (ha := hn) S') := by
          rw [Satisfies, Φ.eval_eq_of_rvDist_eq hdist]
          exact hS'
        have hdef : Φ.Defined
            (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn)
            (condRV (ha := hn) S) := by
          rw [Defined, Φ.sa2, RandomState.isTotalOn_iff_forall]
          intro ω
          rw [condRV_apply]
          exact (htot ω.1).mono_set Set.subset_union_right
        have hle_cond : ∀ ω : condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn,
            condRV (ha := hn) S ω ≤ condRV (ha := hn) S' ω := fun ω ↦ by
          rw [condRV_apply, condRV_apply]
          exact hle ω.1
        rw [Satisfies, Φ.sa1 hle_cond hdef]
        exact hS'_on_S)
    (by
      intro Ω' Ω q S _
      constructor
      · intro h n hn
        have hn' : some n ∈ rvSupp Ω' ((fun ω ↦ L.evalIntState e (S ω)) ∘ q) := by
          rwa [rvSupp_comp_hom]
        have hcomp := condRV_comp_hom_eq q (fun ω ↦ L.evalIntState e (S ω)) S (some n) hn
        have hsat := h n hn'
        rw [hcomp, Φ.satisfies_comp_hom] at hsat
        exact hsat
      · intro h n hn'
        have hn : some n ∈ rvSupp Ω (fun ω ↦ L.evalIntState e (S ω)) := by
          have hcomp : (fun ω' ↦ L.evalIntState e ((S ∘ q) ω')) =
              (fun ω ↦ L.evalIntState e (S ω)) ∘ q := rfl
          rw [hcomp, rvSupp_comp_hom] at hn'
          exact hn'
        have hcomp := condRV_comp_hom_eq q (fun ω ↦ L.evalIntState e (S ω)) S (some n) hn
        rw [hcomp, Φ.satisfies_comp_hom]
        exact h n hn)

/-- Footprint of `C_E Φ` is `Var(E) ∪ FV(Φ)`. -/
@[simp]
theorem fv_condMod (L : ExprSignature Var) (e : L.IntExpr) (Φ : SemanticAssertion Var) :
    (condMod L e Φ).fv = L.intVars e ∪ Φ.fv := by
  rfl

/-- Satisfaction characterization of the conditioning modality `C_E Φ`. -/
theorem satisfies_condMod_iff (L : ExprSignature Var) (e : L.IntExpr)
    (Φ : SemanticAssertion Var) (Ω : SampleSpace.{u}) (S : Ω → State Var) :
    (condMod L e Φ).Satisfies Ω S ↔
      RandomState.IsTotalOn Ω S (L.intVars e ∪ Φ.fv) ∧
        ∀ (n : ℤ) (hn : some n ∈ rvSupp Ω (fun ω ↦ L.evalIntState e (S ω))),
          Φ.Satisfies (condSampleSpace Ω (fun ω ↦ L.evalIntState e (S ω)) (some n) hn)
            (condRV (ha := hn) S) :=
  satisfies_mkOfPred

/-- Separating conjunction `Φ * Ψ` with `FV(Φ * Ψ) = FV(Φ) ∪ FV(Ψ)` (Section 4). -/
noncomputable def sepConj (Φ Ψ : SemanticAssertion Var) : SemanticAssertion Var :=
  mkOfPred (Φ.fv ∪ Ψ.fv) (Φ.fv_finite.union Ψ.fv_finite)
    (fun Ω S ↦ Φ.Satisfies Ω S ∧ Ψ.Satisfies Ω S ∧
      Indep Ω (RandomState.restrict S Φ.fv) (RandomState.restrict S Ψ.fv))
    (by
      intro Ω S S' hle htot
      rw [RandomState.isTotalOn_union_iff] at htot
      have hdef1 : Φ.Defined Ω S := (Φ.defined_iff_isTotalOn Ω S).mpr htot.1
      have hdef2 : Ψ.Defined Ω S := (Ψ.defined_iff_isTotalOn Ω S).mpr htot.2
      have heq1 : Φ.eval Ω S = Φ.eval Ω S' := Φ.sa1 hle hdef1
      have heq2 : Ψ.eval Ω S = Ψ.eval Ω S' := Ψ.sa1 hle hdef2
      have hR1 : RandomState.restrict S Φ.fv = RandomState.restrict S' Φ.fv := by
        funext ω
        rw [RandomState.restrict_apply, RandomState.restrict_apply]
        exact State.restrict_eq_of_le_of_isTotalOn (hle ω)
          ((RandomState.isTotalOn_iff_forall _ _ _).mp htot.1 ω)
      have hR2 : RandomState.restrict S Ψ.fv = RandomState.restrict S' Ψ.fv := by
        funext ω
        rw [RandomState.restrict_apply, RandomState.restrict_apply]
        exact State.restrict_eq_of_le_of_isTotalOn (hle ω)
          ((RandomState.isTotalOn_iff_forall _ _ _).mp htot.2 ω)
      have hs1 : Φ.Satisfies Ω S ↔ Φ.Satisfies Ω S' := by simp only [Satisfies, heq1]
      have hs2 : Ψ.Satisfies Ω S ↔ Ψ.Satisfies Ω S' := by simp only [Satisfies, heq2]
      rw [hs1, hs2, hR1, hR2])
    (by
      intro Ω' Ω q S _
      have hR1 := RandomState.restrict_comp_hom q S Φ.fv
      have hR2 := RandomState.restrict_comp_hom q S Ψ.fv
      simp only [Φ.satisfies_comp_hom, Ψ.satisfies_comp_hom, hR1, hR2]
      constructor
      · rintro ⟨h1, h2, hind⟩
        exact ⟨h1, h2, hind.of_comp_hom q⟩
      · rintro ⟨h1, h2, hind⟩
        exact ⟨h1, h2, hind.comp_hom q⟩)

/-- Footprint of `Φ * Ψ` is `FV(Φ) ∪ FV(Ψ)`. -/
@[simp]
theorem fv_sepConj (Φ Ψ : SemanticAssertion Var) :
    (Φ.sepConj Ψ).fv = Φ.fv ∪ Ψ.fv := by
  rfl

/-- Satisfaction characterization of `Φ * Ψ` (Section 4). -/
theorem satisfies_sepConj_iff (Φ Ψ : SemanticAssertion Var) (Ω : SampleSpace.{u})
    (S : Ω → State Var) :
    (Φ.sepConj Ψ).Satisfies Ω S ↔
      Φ.Satisfies Ω S ∧ Ψ.Satisfies Ω S ∧
        Indep Ω (RandomState.restrict S Φ.fv) (RandomState.restrict S Ψ.fv) := by
  rw [sepConj, satisfies_mkOfPred]
  constructor
  · exact fun ⟨_, h⟩ ↦ h
  · intro ⟨h1, h2, hind⟩
    refine ⟨?_, h1, h2, hind⟩
    rw [RandomState.isTotalOn_union_iff]
    exact ⟨isTotalOn_of_satisfies h1, isTotalOn_of_satisfies h2⟩

/-- Equation (13) (`star-B`): equivalent characterization of `Σ ⊨ Φ * Ψ` on restricted states. -/
theorem satisfies_sepConj_iff_restricted (Φ Ψ : SemanticAssertion Var) (Ω : SampleSpace.{u})
    (S : Ω → State Var) :
    (Φ.sepConj Ψ).Satisfies Ω S ↔
      Φ.Satisfies Ω (RandomState.restrict S Φ.fv) ∧
        Ψ.Satisfies Ω (RandomState.restrict S Ψ.fv) ∧
        Indep Ω (RandomState.restrict S Φ.fv) (RandomState.restrict S Ψ.fv) := by
  rw [satisfies_sepConj_iff, Φ.satisfies_restrict_iff, Ψ.satisfies_restrict_iff]

/-- Equation (14) (`star-C`): existential characterization of `Σ ⊨ Φ * Ψ` over arbitrary variable
subsets `U, V ⊆ Var` (not required to be disjoint). -/
theorem satisfies_sepConj_iff_exists_subsets (Φ Ψ : SemanticAssertion Var) (Ω : SampleSpace.{u})
    (S : Ω → State Var) :
    (Φ.sepConj Ψ).Satisfies Ω S ↔
      ∃ U V : Set Var,
        Φ.Satisfies Ω (RandomState.restrict S U) ∧
        Ψ.Satisfies Ω (RandomState.restrict S V) ∧
        Indep Ω (RandomState.restrict S U) (RandomState.restrict S V) := by
  rw [satisfies_sepConj_iff_restricted]
  constructor
  · intro h
    exact ⟨Φ.fv, Ψ.fv, h⟩
  · rintro ⟨U, V, hΦ, hΨ, hind⟩
    obtain ⟨ω₀⟩ := Ω.nonempty
    have hΦsub : Φ.fv ⊆ U := by
      have htot := (RandomState.isTotalOn_iff_forall _ _ _).mp (isTotalOn_of_satisfies hΦ) ω₀
      rw [State.isTotalOn_iff_subset, RandomState.restrict_apply, State.dom_restrict] at htot
      exact htot.trans Set.inter_subset_left
    have hΨsub : Ψ.fv ⊆ V := by
      have htot := (RandomState.isTotalOn_iff_forall _ _ _).mp (isTotalOn_of_satisfies hΨ) ω₀
      rw [State.isTotalOn_iff_subset, RandomState.restrict_apply, State.dom_restrict] at htot
      exact htot.trans Set.inter_subset_left
    have hR1 : RandomState.restrict (RandomState.restrict S U) Φ.fv =
        RandomState.restrict S Φ.fv :=
      RandomState.restrict_restrict_of_subset S hΦsub
    have hR2 : RandomState.restrict (RandomState.restrict S V) Ψ.fv =
        RandomState.restrict S Ψ.fv :=
      RandomState.restrict_restrict_of_subset S hΨsub
    have hΦ' : Φ.Satisfies Ω (RandomState.restrict S Φ.fv) := by
      rw [← hR1, Φ.satisfies_restrict_iff]
      exact hΦ
    have hΨ' : Ψ.Satisfies Ω (RandomState.restrict S Ψ.fv) := by
      rw [← hR2, Ψ.satisfies_restrict_iff]
      exact hΨ
    have hind' : Indep Ω (RandomState.restrict S Φ.fv) (RandomState.restrict S Ψ.fv) := by
      have h1 := hind.comp_left (fun σ : State Var ↦ σ.restrict Φ.fv)
      have h2 := h1.comp_right (fun σ : State Var ↦ σ.restrict Ψ.fv)
      have hc1 : (fun σ : State Var ↦ σ.restrict Φ.fv) ∘ RandomState.restrict S U =
          RandomState.restrict S Φ.fv := by
        rw [← RandomState.restrict_eq_comp]
        exact hR1
      have hc2 : (fun σ : State Var ↦ σ.restrict Ψ.fv) ∘ RandomState.restrict S V =
          RandomState.restrict S Ψ.fv := by
        rw [← RandomState.restrict_eq_comp]
        exact hR2
      rwa [hc1, hc2] at h2
    exact ⟨hΦ', hΨ', hind'⟩

/-- Remark at end of Section 4: any variables shared in `V := FV(Φ) ∩ FV(Ψ)` under `Σ ⊨ Φ * Ψ`
are necessarily deterministic (almost surely equal to a fixed `V`-total state). -/
theorem sepConj_overlap_deterministic {Φ Ψ : SemanticAssertion Var} {Ω : SampleSpace.{u}}
    {S : Ω → State Var} (h : (Φ.sepConj Ψ).Satisfies Ω S) :
    ∃ σ : State Var, σ.IsTotalOn (Φ.fv ∩ Ψ.fv) ∧
      eventProb Ω (fun ω ↦ (S ω).restrict (Φ.fv ∩ Ψ.fv) = σ) = 1 := by
  obtain ⟨hΦ, _, hind⟩ := (satisfies_sepConj_iff Φ Ψ Ω S).mp h
  let V : Set Var := Φ.fv ∩ Ψ.fv
  have h1 := hind.comp_left (fun σ : State Var ↦ σ.restrict V)
  have h2 := h1.comp_right (fun σ : State Var ↦ σ.restrict V)
  have hc1 : (fun σ : State Var ↦ σ.restrict V) ∘ RandomState.restrict S Φ.fv =
      RandomState.restrict S V := by
    rw [← RandomState.restrict_eq_comp]
    exact RandomState.restrict_restrict_of_subset S Set.inter_subset_left
  have hc2 : (fun σ : State Var ↦ σ.restrict V) ∘ RandomState.restrict S Ψ.fv =
      RandomState.restrict S V := by
    rw [← RandomState.restrict_eq_comp]
    exact RandomState.restrict_restrict_of_subset S Set.inter_subset_right
  rw [hc1, hc2] at h2
  obtain ⟨σ, hσ⟩ := (Indep.self_iff_exists_pure Ω (RandomState.restrict S V)).mp h2
  have hall : ∀ ω : Ω, (S ω).restrict V = σ := by
    intro ω
    have hmem : (S ω).restrict V ∈ (rvDist Ω (RandomState.restrict S V)).support :=
      (mem_rvSupp_iff Ω (RandomState.restrict S V) ((S ω).restrict V)).mpr
        ⟨ω, RandomState.restrict_apply S V ω⟩
    rw [hσ, PMF.support_pure] at hmem
    exact hmem
  obtain ⟨ω₀⟩ := Ω.nonempty
  have htot : σ.IsTotalOn V := by
    rw [← hall ω₀, State.isTotalOn_restrict_self]
    exact ((RandomState.isTotalOn_iff_forall _ _ _).mp
      (isTotalOn_of_satisfies hΦ) ω₀).mono_set Set.inter_subset_left
  exact ⟨σ, htot, (eventProb_eq_one_iff Ω _).mpr hall⟩

end SemanticAssertion

end Papers.arxiv_2506_01626
