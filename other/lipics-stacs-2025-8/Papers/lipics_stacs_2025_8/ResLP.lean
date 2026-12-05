module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.StaticSimulations
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial Equivalence of MP-PCR + `(⊙RES)` and Res(LP)

This module formalizes **Theorem 23** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):
`MP-PCR + (⊙RES)` in the `{0, 1}` dual-variable encoding is polynomially equivalent to `Res(LP)`.

* `AffForm`, `LPClause`, `ResLPStep`, `IsResLPSeq`, `IsResLPRefutation`, and soundness
  (`isResLPSeq_sound`).
* **Forward simulation** (`theorem23_resLP_to_mpPCR`): translates any `Res(LP)` refutation into an
  `MP-PCR + (⊙RES)` refutation with polynomial step count (using binary repeated squaring for
  positive multipliers `α₁, α₂` and dual-variable cancellations) and polynomial coefficient
  bit-sizes.
* **Backward simulation** (`theorem23_mpPCR_to_resLP`): translates any `MP-PCR + (⊙RES)`
  refutation into a `Res(LP)` refutation with polynomial step count and polynomial coefficient
  bit-sizes, discharging the terminal `strictSucc p q` inequality via an `O(t^3)`
  Stålmarck-style elimination.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section ResLPDefs

/-- An affine form `const + ∑ v, coeff v * x v` with integer variable coefficients and rational
constant term, representing the linear inequality `f ≥ 0` in `Res(LP)`. -/
structure AffForm (V : Type*) where
  /-- Integer linear coefficients indexed by variables. -/
  coeff : V →₀ ℤ
  /-- Rational additive constant term. -/
  const : ℚ
deriving DecidableEq

namespace AffForm

/-- Evaluate an affine form on `x : V → ℚ`. -/
@[expose] def eval {V : Type*} (x : V → ℚ) (f : AffForm V) : ℚ :=
  f.const + f.coeff.sum fun v a => (a : ℚ) * x v

/-- Addition of two affine forms. -/
@[expose] noncomputable def add {V : Type*} (f g : AffForm V) : AffForm V :=
  ⟨f.coeff + g.coeff, f.const + g.const⟩

/-- Scaling an affine form by a natural number. -/
@[expose] noncomputable def smul {V : Type*} (k : ℕ) (f : AffForm V) : AffForm V :=
  ⟨(k : ℤ) • f.coeff, (k : ℚ) * f.const⟩

theorem eval_add {V : Type*} (x : V → ℚ) (f g : AffForm V) :
    (f.add g).eval x = f.eval x + g.eval x := by
  classical
  simp only [eval, add]
  have hsum : (f.coeff + g.coeff).sum (fun v a => (a : ℚ) * x v) =
      (f.coeff.sum fun v a => (a : ℚ) * x v) + (g.coeff.sum fun v a => (a : ℚ) * x v) := by
    rw [Finsupp.sum_add_index']
    · intro v; simp
    · intro v a b; push_cast; ring
  rw [hsum]
  ring

theorem eval_smul {V : Type*} (x : V → ℚ) (k : ℕ) (f : AffForm V) :
    (f.smul k).eval x = (k : ℚ) * f.eval x := by
  classical
  simp only [eval, smul]
  have hsum : ((k : ℤ) • f.coeff).sum (fun v a => (a : ℚ) * x v) =
      (k : ℚ) * (f.coeff.sum fun v a => (a : ℚ) * x v) := by
    rw [Finsupp.sum, Finsupp.sum]
    have hsub : ((k : ℤ) • f.coeff).support ⊆ f.coeff.support := Finsupp.support_smul
    rw [Finset.sum_subset hsub (fun v _ hv => by
      rw [Finsupp.notMem_support_iff.1 hv]; simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hsum]
  ring

@[simp] theorem eval_zero_coeff {V : Type*} (x : V → ℚ) (c : ℚ) :
    (⟨0, c⟩ : AffForm V).eval x = c := by
  simp [eval]

end AffForm

/-- A `Res(LP)` line (disjunction of affine inequalities `f ≥ 0`). -/
abbrev LPClause (V : Type*) : Type _ := List (AffForm V)

/-- Semantic evaluation of a `Res(LP)` clause on `x : V → ℚ`. -/
@[expose] def lpClauseEval {V : Type*} (x : V → ℚ) (Γ : LPClause V) : Prop :=
  ∃ f ∈ Γ, 0 ≤ f.eval x

/-- Map a Boolean assignment `σ : V → Bool` to `{0, 1} ⊆ ℚ`. -/
@[expose] def boolToRat {V : Type*} (σ : V → Bool) : V → ℚ :=
  fun v => if σ v then 1 else 0

/-- Linear affine form for a Boolean literal: `x_v` for positive, `1 - x_v` for negative. -/
@[expose] noncomputable def litAff {V : Type*} (l : Literal V) : AffForm V :=
  if l.2 then ⟨Finsupp.single l.1 1, 0⟩ else ⟨Finsupp.single l.1 (-1), 1⟩

theorem litAff_eval_bool {V : Type*} (σ : V → Bool) (l : Literal V) :
    (litAff l).eval (boolToRat σ) = if Literal.eval σ l then 1 else 0 := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;>
    simp [litAff, AffForm.eval, boolToRat, Literal.eval, h, Finsupp.sum_neg_index]

/-- Encode a CNF clause `c` as the single linear inequality `(∑_{l ∈ c} litAff l) - 1 ≥ 0`. -/
@[expose] noncomputable def clauseToAff {V : Type*} (c : Clause V) : AffForm V :=
  c.foldr (fun l acc => AffForm.add (litAff l) acc) ⟨0, -1⟩

theorem clauseToAff_eval_bool {V : Type*} (σ : V → Bool) (c : Clause V) :
    0 ≤ (clauseToAff c).eval (boolToRat σ) ↔ c.eval σ = true := by
  rw [Clause.eval_eq_true_iff]
  have hsum : (clauseToAff c).eval (boolToRat σ) =
      ((c.map fun l => if Literal.eval σ l then (1 : ℚ) else 0).sum) - 1 := by
    induction c with
    | nil => simp [clauseToAff]
    | cons l rest ih =>
      simp only [clauseToAff, List.foldr_cons, AffForm.eval_add, litAff_eval_bool, List.map_cons,
        List.sum_cons] at ih ⊢
      linarith
  have hnonneg : ∀ cs : Clause V,
      0 ≤ (cs.map fun l => if Literal.eval σ l then (1 : ℚ) else 0).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> linarith
  rw [hsum]
  clear hsum
  induction c with
  | nil => simp
  | cons l rest ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp]
    cases h : Literal.eval σ l
    · have he : ¬ σ l.1 = l.2 := by simp [← Literal.eval_eq_true_iff, h]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add, he, false_or]
      exact ih
    · have he : σ l.1 = l.2 := (Literal.eval_eq_true_iff σ l).1 h
      have h1 : 0 ≤ 1 + (rest.map fun u => if Literal.eval σ u then (1 : ℚ) else 0).sum - 1 := by
        linarith [hnonneg rest]
      exact ⟨fun _ => Or.inl he, fun _ => h1⟩

/-- Explicit derivation steps for DAG `Res(LP)`. -/
inductive ResLPStep (V : Type*) where
  | init (c : Clause V)
  | constNonneg (c : ℚ) (hc : 0 ≤ c)
  | boolZeroLe (v : V)
  | boolLeOne (v : V)
  | split (v : V)
  | weaken (prem Δ : LPClause V) (hsub : ∀ f ∈ prem, f ∈ Δ)
  | dropNegConst (c : ℚ) (hc : c < 0) (Γ : LPClause V)
  | posRes (f₁ f₂ : AffForm V) (Γ : LPClause V) (α₁ α₂ : ℕ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)

namespace ResLPStep

/-- Conclusion clause of a `Res(LP)` step. -/
@[expose] noncomputable def concl {V : Type*} : ResLPStep V → LPClause V
  | init c => [clauseToAff c]
  | constNonneg c _ => [⟨0, c⟩]
  | boolZeroLe v => [⟨Finsupp.single v 1, 0⟩]
  | boolLeOne v => [⟨Finsupp.single v (-1), 1⟩]
  | split v => [⟨Finsupp.single v 1, -1⟩, ⟨Finsupp.single v (-1), 0⟩]
  | weaken _ Δ _ => Δ
  | dropNegConst _ _ Γ => Γ
  | posRes f₁ f₂ Γ α₁ α₂ _ _ => (AffForm.add (f₁.smul α₁) (f₂.smul α₂)) :: Γ

/-- Premise clauses required by a `Res(LP)` step. -/
@[expose] noncomputable def prems {V : Type*} : ResLPStep V → List (LPClause V)
  | init _ => []
  | constNonneg _ _ => []
  | boolZeroLe _ => []
  | boolLeOne _ => []
  | split _ => []
  | weaken prem _ _ => [prem]
  | dropNegConst c _ Γ => [⟨0, c⟩ :: Γ]
  | posRes f₁ f₂ Γ _ _ _ _ => [f₁ :: Γ, f₂ :: Γ]

/-- Side condition for `init` steps relative to a CNF formula `φ`. -/
@[expose] def sideCond {V : Type*} (φ : CNF V) : ResLPStep V → Prop
  | init c => c ∈ φ
  | _ => True

end ResLPStep

/-- A valid sequence of `Res(LP)` steps from CNF `φ` (first-to-last order). -/
@[expose] noncomputable def IsResLPSeq {V : Type*} (φ : CNF V) : List (ResLPStep V) → Prop
  | [] => True
  | steps => ∀ i : ℕ, ∀ hi : i < steps.length,
      steps[i].sideCond φ ∧
      ∀ p ∈ steps[i].prems, ∃ j : ℕ, ∃ hj : j < i, steps[j].concl = p

/-- A `Res(LP)` refutation of `φ` derives the empty clause `[]`. -/
@[expose] noncomputable def IsResLPRefutation {V : Type*} (φ : CNF V)
    (steps : List (ResLPStep V)) : Prop :=
  IsResLPSeq φ steps ∧ ∃ i : ℕ, ∃ _ : i < steps.length, steps[i].concl = []

theorem isResLPSeq_sound {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (hseq : IsResLPSeq φ steps) {σ : V → Bool} (hφ : φ.eval σ = true) :
    ∀ i : ℕ, ∀ hi : i < steps.length, lpClauseEval (boolToRat σ) steps[i].concl := by
  cases steps with
  | nil => intro i hi; simp at hi
  | cons hd tl =>
    intro i hi
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      obtain ⟨hside, hprems⟩ := hseq i hi
      cases hst : (hd :: tl)[i] with
      | init c =>
        rw [hst] at hside
        simp only [ResLPStep.concl, lpClauseEval, List.mem_singleton, exists_eq_left]
        exact (clauseToAff_eval_bool σ c).2 ((CNF.eval_eq_true_iff σ φ).1 hφ c hside)
      | constNonneg c hc =>
        exact ⟨⟨0, c⟩, List.mem_cons_self, by simp [hc]⟩
      | boolZeroLe v =>
        refine ⟨⟨Finsupp.single v 1, 0⟩, List.mem_cons_self, ?_⟩
        cases h : σ v <;> simp [AffForm.eval, boolToRat, h]
      | boolLeOne v =>
        refine ⟨⟨Finsupp.single v (-1), 1⟩, List.mem_cons_self, ?_⟩
        cases h : σ v <;> simp [AffForm.eval, boolToRat, h, Finsupp.sum_neg_index]
      | split v =>
        cases h : σ v
        · refine ⟨⟨Finsupp.single v (-1), 0⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          simp [AffForm.eval, boolToRat, h, Finsupp.sum_neg_index]
        · refine ⟨⟨Finsupp.single v 1, -1⟩, List.mem_cons_self, ?_⟩
          simp [AffForm.eval, boolToRat, h]
      | weaken prem Δ hsub =>
        rw [hst] at hprems
        obtain ⟨j, hj, hjc⟩ := hprems prem (by simp [ResLPStep.prems])
        obtain ⟨f, hf, hfe⟩ := ih j hj (hj.trans hi)
        rw [hjc] at hf
        exact ⟨f, hsub f hf, hfe⟩
      | dropNegConst c hc Γ =>
        rw [hst] at hprems
        obtain ⟨j, hj, hjc⟩ := hprems (⟨0, c⟩ :: Γ) (by simp [ResLPStep.prems])
        obtain ⟨f, hf, hfe⟩ := ih j hj (hj.trans hi)
        rw [hjc] at hf
        rcases List.mem_cons.1 hf with rfl | hfΓ
        · simp only [AffForm.eval_zero_coeff] at hfe
          exact absurd hfe (not_le_of_gt hc)
        · exact ⟨f, hfΓ, hfe⟩
      | posRes f₁ f₂ Γ α₁ α₂ hα₁ hα₂ =>
        rw [hst] at hprems
        obtain ⟨j₁, hj₁, hj₁c⟩ := hprems (f₁ :: Γ) (by simp [ResLPStep.prems])
        obtain ⟨j₂, hj₂, hj₂c⟩ := hprems (f₂ :: Γ) (by simp [ResLPStep.prems])
        obtain ⟨g₁, hg₁, hge₁⟩ := ih j₁ hj₁ (hj₁.trans hi)
        obtain ⟨g₂, hg₂, hge₂⟩ := ih j₂ hj₂ (hj₂.trans hi)
        rw [hj₁c] at hg₁; rw [hj₂c] at hg₂
        rcases List.mem_cons.1 hg₁ with rfl | hg₁Γ
        · rcases List.mem_cons.1 hg₂ with rfl | hg₂Γ
          · refine ⟨AffForm.add (g₁.smul α₁) (g₂.smul α₂), List.mem_cons_self, ?_⟩
            rw [AffForm.eval_add, AffForm.eval_smul, AffForm.eval_smul]
            have ha₁ : (0 : ℚ) ≤ (α₁ : ℚ) := Nat.cast_nonneg _
            have ha₂ : (0 : ℚ) ≤ (α₂ : ℚ) := Nat.cast_nonneg _
            nlinarith
          · exact ⟨g₂, List.mem_cons_of_mem _ hg₂Γ, hge₂⟩
        · exact ⟨g₁, List.mem_cons_of_mem _ hg₁Γ, hge₁⟩

theorem not_satisfiable_of_isResLPRefutation {V : Type*} {φ : CNF V} {steps : List (ResLPStep V)}
    (href : IsResLPRefutation φ steps) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨i, hi, hic⟩ := href.2
  obtain ⟨f, hf, _⟩ := isResLPSeq_sound href.1 hσ i hi
  rw [hic] at hf
  simp at hf

end ResLPDefs

section ResLPToMPPCR

/-- Positive part of an integer as a natural number. -/
@[expose] def posPart (a : ℤ) : ℕ := if 0 < a then a.natAbs else 0

/-- Negative part of an integer as a natural number. -/
@[expose] def negPart (a : ℤ) : ℕ := if a < 0 then a.natAbs else 0

theorem posPart_zero : posPart 0 = 0 := by simp [posPart]

theorem negPart_zero : negPart 0 = 0 := by simp [negPart]

theorem posPart_sub_negPart (a : ℤ) : (posPart a : ℤ) - (negPart a : ℤ) = a := by
  simp only [posPart, negPart]
  split_ifs <;> omega

theorem posPart_nat_sub_eq {p n : ℕ} :
    posPart ((p : ℤ) - (n : ℤ)) = p - min p n := by
  simp only [posPart]
  split_ifs <;> omega

theorem negPart_nat_sub_eq {p n : ℕ} :
    negPart ((p : ℤ) - (n : ℤ)) = n - min p n := by
  simp only [negPart]
  split_ifs <;> omega

theorem posPart_add_negPart_le (a : ℤ) : posPart a ≤ a.natAbs ∧ negPart a ≤ a.natAbs := by
  simp only [posPart, negPart]
  split_ifs <;> omega

/-- Positive-coefficient sum of an affine form, used to adjust the tropical constant when
flipping positive variable occurrences `x_v = 1 - \bar{x}_v`. -/
@[expose] noncomputable def AffForm.posSum {V : Type*} (f : AffForm V) : ℚ :=
  ∑ v ∈ f.coeff.support, (posPart (f.coeff v) : ℚ)

/-- Constant coefficient of `[-f]` in the `{0, 1}` dual-variable tropical encoding. -/
@[expose] noncomputable def AffForm.tropCoeff {V : Type*} (f : AffForm V) : ℚ :=
  -f.const - f.posSum

/-- Monomial exponents of `[-f]` in the `{0, 1}` dual-variable tropical encoding:
`a_v > 0` maps to `\bar{x}_v^{a_v}` and `a_v < 0` maps to `x_v^{-a_v}`. -/
@[expose] noncomputable def AffForm.tropMonom {V : Type*} (f : AffForm V) : Literal V →₀ ℕ :=
  f.coeff.sum fun v a => Finsupp.single (v, false) (posPart a) +
    Finsupp.single (v, true) (negPart a)

/-- Tropical term `[-f]` semantically equivalent to `-f` on `{0, 1}` dual variables. -/
@[expose] noncomputable def AffForm.negTropTerm {V : Type*} (f : AffForm V) : TropTerm (Literal V)
  :=
  TropTerm.ofRatMonom f.tropCoeff f.tropMonom

theorem AffForm.tropMonom_apply_false {V : Type*} (f : AffForm V) (v : V) :
    f.tropMonom (v, false) = posPart (f.coeff v) := by
  classical
  rw [tropMonom, Finsupp.sum_apply]
  simp only [Finsupp.sum, Finsupp.add_apply, Finsupp.single_apply]
  have hcongr : (∑ x ∈ f.coeff.support,
      ((if (x, false) = (v, false) then posPart (f.coeff x) else (0 : ℕ)) +
       (if (x, true) = (v, false) then negPart (f.coeff x) else (0 : ℕ)))) =
      ∑ x ∈ f.coeff.support, if x = v then posPart (f.coeff x) else (0 : ℕ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x = v <;> simp [h]
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs with hv
  · rfl
  · simp [Finsupp.notMem_support_iff.1 hv, posPart_zero]

theorem AffForm.tropMonom_apply_true {V : Type*} (f : AffForm V) (v : V) :
    f.tropMonom (v, true) = negPart (f.coeff v) := by
  classical
  rw [tropMonom, Finsupp.sum_apply]
  simp only [Finsupp.sum, Finsupp.add_apply, Finsupp.single_apply]
  have hcongr : (∑ x ∈ f.coeff.support,
      ((if (x, false) = (v, true) then posPart (f.coeff x) else (0 : ℕ)) +
       (if (x, true) = (v, true) then negPart (f.coeff x) else (0 : ℕ)))) =
      ∑ x ∈ f.coeff.support, if x = v then negPart (f.coeff x) else (0 : ℕ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x = v <;> simp [h]
  rw [hcongr, Finset.sum_ite_eq']
  split_ifs with hv
  · rfl
  · simp [Finsupp.notMem_support_iff.1 hv, negPart_zero]

theorem AffForm.tropMonom_support_subset {V : Type*} (f : AffForm V) :
    f.tropMonom.support ⊆ f.coeff.support ×ˢ (Finset.univ : Finset Bool) := by
  classical
  intro ⟨v, b⟩ hm
  rw [Finsupp.mem_support_iff] at hm
  rw [Finset.mem_product]
  refine ⟨?_, Finset.mem_univ _⟩
  rw [Finsupp.mem_support_iff]
  intro h0
  cases b
  · rw [f.tropMonom_apply_false, h0, posPart_zero] at hm; exact hm rfl
  · rw [f.tropMonom_apply_true, h0, negPart_zero] at hm; exact hm rfl

private theorem evalTrop_monom_bool01 {V : Type*} (σ : V → Bool)
    (m : Literal V →₀ ℕ) (S : Finset V) (hsub : m.support ⊆ S ×ˢ (Finset.univ : Finset Bool)) :
    (∏ l ∈ m.support, (bool01Eval σ l) ^ (m l)) =
      ofRat (∑ v ∈ S, if σ v then (m (v, true) : ℚ) else (m (v, false) : ℚ)) := by
  classical
  have hpow : ∀ (l : Literal V) (k : ℕ),
      (bool01Eval σ l) ^ k = ofRat (if Literal.eval σ l then (k : ℚ) else 0) := by
    intro l k
    induction k with
    | zero => simp [ofRat_zero]
    | succ k ih =>
      rw [pow_succ, ih, bool01Eval_def, ← ofRat_add]
      congr 1
      cases Literal.eval σ l <;> simp [Nat.cast_add]
  have hprod_eq : (∏ l ∈ m.support, (bool01Eval σ l) ^ (m l)) =
      ∏ l ∈ S ×ˢ (Finset.univ : Finset Bool), (bool01Eval σ l) ^ (m l) := by
    refine Finset.prod_subset hsub fun l _ hl => ?_
    simp [Finsupp.notMem_support_iff.1 hl]
  rw [hprod_eq, Finset.prod_product]
  have hf : ∀ v ∈ S,
      (∏ b ∈ (Finset.univ : Finset Bool), (bool01Eval σ (v, b)) ^ (m (v, b))) =
        ofRat (if σ v then (m (v, true) : ℚ) else (m (v, false) : ℚ)) := by
    intro v _
    rw [Fintype.prod_bool, hpow (v, true), hpow (v, false), ← ofRat_add]
    congr 1
    cases hσ : σ v <;> simp [Literal.eval, hσ]
  clear hsub hprod_eq
  induction S using Finset.induction with
  | empty => simp [ofRat_zero]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      hf a (Finset.mem_insert_self a t),
      ih (fun v hv => hf v (Finset.mem_insert_of_mem hv)), ← ofRat_add]

theorem AffForm.negTropTerm_eval_bool {V : Type*} (σ : V → Bool) (f : AffForm V) :
    evalTrop (bool01Eval σ) f.negTropTerm.toPoly = ofRat (-f.eval (boolToRat σ)) := by
  classical
  simp only [negTropTerm, TropTerm.toPoly_ofRatMonom, evalTrop_def, MvPolynomial.eval_monomial,
    Finsupp.prod]
  rw [evalTrop_monom_bool01 σ f.tropMonom f.coeff.support f.tropMonom_support_subset, ← ofRat_add]
  congr 1
  simp only [tropCoeff, posSum, eval, Finsupp.sum]
  have h1 : (∑ v ∈ f.coeff.support,
      if σ v then (f.tropMonom (v, true) : ℚ) else (f.tropMonom (v, false) : ℚ)) -
      (∑ v ∈ f.coeff.support, (posPart (f.coeff v) : ℚ)) =
      -(∑ v ∈ f.coeff.support, (f.coeff v : ℚ) * boolToRat σ v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [f.tropMonom_apply_true, f.tropMonom_apply_false]
    have hpn : (posPart (f.coeff v) : ℚ) - (negPart (f.coeff v) : ℚ) = (f.coeff v : ℚ) := by
      exact_mod_cast posPart_sub_negPart (f.coeff v)
    cases hσ : σ v
    · simp [boolToRat, hσ]
    · simp [boolToRat, hσ]; linarith
  linarith

/-- Tropical encoding of a `Res(LP)` clause `Γ`: `⊕_{f ∈ Γ} [-f]`. -/
@[expose] noncomputable def lpClauseToPoly {V : Type*} (Γ : LPClause V) : TropPoly (Literal V) :=
  (Γ.map fun f => f.negTropTerm.toPoly).sum

theorem lpClauseToPoly_eval_bool {V : Type*} (σ : V → Bool) (Γ : LPClause V) :
    IsRoot (bool01Eval σ) (lpClauseToPoly Γ, 1) ↔ lpClauseEval (boolToRat σ) Γ := by
  rw [isRoot_iff, lpClauseToPoly, evalTrop_one, evalTrop_list_sum, List.map_map, lpClauseEval]
  induction Γ with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.not_mem_nil, false_and, exists_false, iff_false]
    exact not_le_of_gt (lt_of_le_of_ne (MinTropical.le_zero 1) (ofRat_ne_zero 0))
  | cons f rest ih =>
    simp only [List.map_cons, Function.comp_apply, AffForm.negTropTerm_eval_bool, List.sum_cons,
      List.mem_cons, exists_eq_or_imp]
    change min (ofRat (-f.eval (boolToRat σ))) _ ≤ ofRat 0 ↔ _
    rw [min_le_iff]
    have hf : ofRat (-f.eval (boolToRat σ)) ≤ ofRat 0 ↔ 0 ≤ f.eval (boolToRat σ) := by
      rw [ofRat_le_ofRat]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    exact or_congr hf ih

theorem isMPPCProof_append_right {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {pref ls : List (TropIneq V)} (h : IsMPPCProof useRes S (pref ++ ls)) :
    IsMPPCProof useRes S ls ∨ pref = [] := by
  induction pref with
  | nil => exact Or.inr rfl
  | cons _ tail ih =>
    left
    rw [List.cons_append] at h
    cases h with
    | ax h' _ | zero_le_zero h' | weak h' _ | add h' _ _ | mulTerm h' _ _ | trans h' _ _
    | res _ h' _ _ _ _ _ =>
      rcases ih h' with hls | hnil
      · exact hls
      · simpa [hnil] using h'

theorem lpClauseToPoly_add_sub {V : Type*} {prem Δ : LPClause V}
    (hsub : ∀ f ∈ prem, f ∈ Δ) :
    lpClauseToPoly Δ + lpClauseToPoly prem = lpClauseToPoly Δ := by
  simp only [lpClauseToPoly]
  induction prem with
  | nil => simp
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hf : f ∈ Δ := hsub f List.mem_cons_self
    have hrest := ih fun g hg => hsub g (List.mem_cons_of_mem _ hg)
    have hmem : (Δ.map fun u => u.negTropTerm.toPoly).sum + f.negTropTerm.toPoly =
        (Δ.map fun u => u.negTropTerm.toPoly).sum := by
      clear hsub hrest ih
      induction Δ with
      | nil => simp at hf
      | cons g gs ihg =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hf with rfl | hfgs
        · rw [add_comm _ f.negTropTerm.toPoly, ← add_assoc, trop_add_self]
        · rw [add_assoc, ihg hfgs]
    rw [← add_assoc, hmem, hrest]

/-- Tropical power `t^k` of a `TropTerm V` (`t^0 = 1`, `t^{k+1} = t * t^k`). -/
@[expose] noncomputable def TropTerm.tpow {V : Type*} (t : TropTerm V) : ℕ → TropTerm V
  | 0 => TropTerm.const 0
  | k + 1 => t.mul (t.tpow k)

theorem TropTerm.tpow_toPoly {V : Type*} (t : TropTerm V) (k : ℕ) :
    (t.tpow k).toPoly = t.toPoly ^ k := by
  induction k with
  | zero => simp [tpow]
  | succ k ih => simp [tpow, toPoly_mul, ih, pow_succ']

theorem TropTerm.tpow_add {V : Type*} (t : TropTerm V) (a b : ℕ) :
    t.tpow (a + b) = (t.tpow a).mul (t.tpow b) := by
  induction a with
  | zero =>
    ext <;> simp [tpow, mul, const]
  | succ a ih =>
    rw [Nat.add_right_comm, tpow, ih]
    simp [tpow, mul, add_assoc]

theorem TropTerm.tpow_coeff_rat {V : Type*} (t : TropTerm V) {q : ℚ}
    (hq : t.coeff = (q : WithTop ℚ)) (k : ℕ) :
    (t.tpow k).coeff = (((k : ℚ) * q : ℚ) : WithTop ℚ) := by
  induction k with
  | zero => simp [tpow, const]
  | succ k ih =>
    simp only [tpow, mul, hq, ih, ← WithTop.coe_add, Nat.cast_add, Nat.cast_one]
    congr 1; ring

theorem TropTerm.tpow_monom {V : Type*} (t : TropTerm V) (k : ℕ) :
    (t.tpow k).monom = k • t.monom := by
  induction k with
  | zero => simp [tpow, const]
  | succ k ih =>
    simp only [tpow, mul, ih, add_smul, one_smul, add_comm]

theorem TropTerm.tpow_degTr {V : Type*} (t : TropTerm V) (k : ℕ) :
    (t.tpow k).degTr = k * t.degTr := by
  induction k with
  | zero => simp [tpow, degTr_def, const]
  | succ k ih =>
    rw [tpow, tropTerm_mul_degTr, ih]
    ring

theorem nat_div_two_size_lt {n : ℕ} (hn : 2 ≤ n) : (n / 2).size + 1 ≤ n.size := by
  let m := n / 2
  have hm_pos : 0 < m := by omega
  have hpow_le : 2 ^ (m.size - 1) ≤ m := by
    by_contra hlt
    push Not at hlt
    have : m.size ≤ m.size - 1 := Nat.size_le.2 hlt
    have hm_sz_pos : 1 ≤ m.size := Nat.size_pos.2 hm_pos
    omega
  have hm_sz_pos : 1 ≤ m.size := Nat.size_pos.2 hm_pos
  have hn_gt : 2 ^ m.size ≤ n := by
    have hpow : 2 * 2 ^ (m.size - 1) = 2 ^ m.size := by
      conv_rhs => rw [← Nat.sub_add_cancel hm_sz_pos, pow_succ, mul_comm]
    have h2pow : 2 * 2 ^ (m.size - 1) ≤ 2 * m := Nat.mul_le_mul_left 2 hpow_le
    have h2m : 2 * m ≤ n := by dsimp only [m]; omega
    omega
  by_contra hlt
  push Not at hlt
  have hlt2 : n < 2 ^ m.size := Nat.size_le.1 (by dsimp only [m] at *; omega)
  omega

/-- Binary repeated squaring prefix using `(⊙RES)`: from `(t + Q, 1) ∈ ls` and `0 < k`, produces a
prefix extending `ls` with `((t.tpow k).toPoly + Q, 1) ∈ pref ++ ls` in `≤ 2 * k.size` steps. -/
noncomputable def powResPref {V : Type*} (t : TropTerm V) (Q : TropPoly V) :
    ℕ → List (TropIneq V)
  | 0 => []
  | 1 => []
  | k + 2 =>
    let n := k + 2
    let m := n / 2
    let p1 := powResPref t Q m
    let sq : TropIneq V := (((t.tpow m).mul (t.tpow m)).toPoly + Q, 1)
    if n % 2 = 0 then
      sq :: p1
    else
      let odd : TropIneq V := (((t.tpow (2 * m)).mul t).toPoly + Q, 1)
      odd :: sq :: p1
termination_by k => k
decreasing_by omega

theorem powResPref_spec {V : Type*} {S : Set (TropIneq V)}
    {t : TropTerm V} {Q : TropPoly V} {ls : List (TropIneq V)}
    (hls : IsMPPCProof true S ls) (h0 : (t.toPoly + Q, 1) ∈ ls) :
    ∀ k : ℕ, 0 < k →
      IsMPPCProof true S (powResPref t Q k ++ ls) ∧
      ((t.tpow k).toPoly + Q, 1) ∈ powResPref t Q k ++ ls ∧
      (powResPref t Q k).length ≤ 2 * (k.size - 1) ∧
      (∀ I ∈ powResPref t Q k, ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ I = ((t.tpow j).toPoly + Q, 1))
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ => by
    simp only [powResPref, List.nil_append]
    refine ⟨hls, ?_, by simp, fun I hI => by simp at hI⟩
    have h1 : (t.tpow 1).toPoly = t.toPoly := by
      simp [TropTerm.tpow, TropTerm.toPoly_mul]
    rw [h1]; exact h0
  | k + 2, _ => by
    let n := k + 2
    let m := n / 2
    have hm_pos : 0 < m := by omega
    have hm_lt : m < n := by omega
    have ih := powResPref_spec hls h0 m hm_pos
    have hprf : IsMPPCProof true S (powResPref t Q m ++ ls) := ih.1
    have hmem_m : ((t.tpow m).toPoly + Q, 1) ∈ powResPref t Q m ++ ls := ih.2.1
    have hsq_prf : IsMPPCProof true S
        ((((t.tpow m).mul (t.tpow m)).toPoly + Q, 1) :: (powResPref t Q m ++ ls)) :=
      hprf.res rfl (t.tpow m) (t.tpow m) Q hmem_m hmem_m
    have h_mul_eq : (t.tpow m).mul (t.tpow m) = t.tpow (2 * m) := by
      rw [← TropTerm.tpow_add, two_mul]
    have hsize : (m.size - 1) + 1 ≤ (k + 2).size - 1 := by
      have hm_sz := nat_div_two_size_lt (n := k + 2) (by omega)
      have h1 : 1 ≤ m.size := Nat.size_pos.2 hm_pos
      dsimp only [m, n] at hm_sz h1 ⊢
      omega
    have hsplit : powResPref t Q (k + 2) =
        if n % 2 = 0 then
          ((((t.tpow m).mul (t.tpow m)).toPoly + Q, 1) :: powResPref t Q m)
        else
          ((((t.tpow (2 * m)).mul t).toPoly + Q, 1) ::
            (((t.tpow m).mul (t.tpow m)).toPoly + Q, 1) :: powResPref t Q m) := by
      conv_lhs => unfold powResPref
    rw [hsplit]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, List.cons_append]
      have h2m : 2 * m = n := by omega
      refine ⟨hsq_prf, ?_, ?_, ?_⟩
      · exact List.mem_cons.2 (Or.inl (by rw [h_mul_eq, h2m]))
      · simp only [List.length_cons]
        have hlen := ih.2.2.1
        omega
      · intro I hI
        rcases List.mem_cons.1 hI with rfl | hI
        · exact ⟨2 * m, by omega, by omega, by rw [h_mul_eq]⟩
        · obtain ⟨j, hj1, hj2, rfl⟩ := ih.2.2.2 I hI
          exact ⟨j, hj1, hj2.trans (by omega), rfl⟩
    · simp only [hev, ↓reduceIte, List.cons_append]
      have h2m1 : 2 * m + 1 = n := by omega
      have h_mul_odd : (t.tpow (2 * m)).mul t = t.tpow n := by
        rw [← h2m1, TropTerm.tpow_add]
        congr 1
        ext <;> simp [TropTerm.tpow, TropTerm.mul_def, TropTerm.const_def]
      have h0_ext : (t.toPoly + Q, 1) ∈
          (((t.tpow m).mul (t.tpow m)).toPoly + Q, 1) :: (powResPref t Q m ++ ls) :=
        List.mem_cons_of_mem _ (List.mem_append_right _ h0)
      have hsq_ext : ((t.tpow (2 * m)).toPoly + Q, 1) ∈
          (((t.tpow m).mul (t.tpow m)).toPoly + Q, 1) :: (powResPref t Q m ++ ls) :=
        List.mem_cons.2 (Or.inl (by rw [h_mul_eq]))
      have hodd_prf : IsMPPCProof true S
          ((((t.tpow (2 * m)).mul t).toPoly + Q, 1) ::
            (((t.tpow m).mul (t.tpow m)).toPoly + Q, 1) :: (powResPref t Q m ++ ls)) :=
        hsq_prf.res rfl (t.tpow (2 * m)) t Q hsq_ext h0_ext
      refine ⟨hodd_prf, ?_, ?_, ?_⟩
      · exact List.mem_cons.2 (Or.inl (by rw [h_mul_odd]))
      · simp only [List.length_cons]
        have hlen := ih.2.2.1
        omega
      · intro I hI
        rcases List.mem_cons.1 hI with rfl | hI
        · exact ⟨n, by omega, le_rfl, by rw [h_mul_odd]⟩
        · rcases List.mem_cons.1 hI with rfl | hI
          · exact ⟨2 * m, by omega, by omega, by rw [h_mul_eq]⟩
          · obtain ⟨j, hj1, hj2, rfl⟩ := ih.2.2.2 I hI
            exact ⟨j, hj1, hj2.trans (by omega), rfl⟩
termination_by k _ => k
decreasing_by exact hm_lt

/-- Binary repeated squaring prefix for `(1, u.toPoly)`: from `(1, u.toPoly) ∈ ls` and `0 < k`,
derives `(1, (u.tpow k).toPoly)` in `≤ 4 * (k.size - 1)` steps. -/
noncomputable def oneLeTermPowPref {V : Type*} (u : TropTerm V) :
    ℕ → List (TropIneq V)
  | 0 => []
  | 1 => []
  | k + 2 =>
    let n := k + 2
    let m := n / 2
    let p1 := oneLeTermPowPref u m
    let um := u.tpow m
    let s1 : TropIneq V := (um.toPoly * 1, um.toPoly * um.toPoly)
    let s2 : TropIneq V := (1, um.toPoly * um.toPoly)
    if n % 2 = 0 then
      s2 :: s1 :: p1
    else
      let u2m := u.tpow (2 * m)
      let o1 : TropIneq V := (u2m.toPoly * 1, u2m.toPoly * u.toPoly)
      let o2 : TropIneq V := (1, u2m.toPoly * u.toPoly)
      o2 :: o1 :: s2 :: s1 :: p1
termination_by k => k
decreasing_by omega

theorem oneLeTermPowPref_spec {V : Type*} {useRes : Bool} {S : Set (TropIneq V)}
    {u : TropTerm V} {ls : List (TropIneq V)}
    (hls : IsMPPCProof useRes S ls) (h0 : (1, u.toPoly) ∈ ls) :
    ∀ k : ℕ, 0 < k →
      IsMPPCProof useRes S (oneLeTermPowPref u k ++ ls) ∧
      (1, (u.tpow k).toPoly) ∈ oneLeTermPowPref u k ++ ls ∧
      (oneLeTermPowPref u k).length ≤ 4 * (k.size - 1) ∧
      (∀ I ∈ oneLeTermPowPref u k, ∃ a b : ℕ, 0 ≤ a ∧ a ≤ k ∧ b ≤ k ∧
        I = ((u.tpow a).toPoly, (u.tpow b).toPoly))
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | 1, _ => by
    simp only [oneLeTermPowPref, List.nil_append]
    refine ⟨hls, ?_, by simp, fun I hI => by simp at hI⟩
    have h1 : (u.tpow 1).toPoly = u.toPoly := by
      simp [TropTerm.tpow, TropTerm.toPoly_mul]
    rw [h1]; exact h0
  | k + 2, _ => by
    let n := k + 2
    let m := n / 2
    have hm_pos : 0 < m := by omega
    have hm_lt : m < n := by omega
    have ih := oneLeTermPowPref_spec hls h0 m hm_pos
    let um := u.tpow m
    have hprf1 : IsMPPCProof useRes S
        ((um.toPoly * 1, um.toPoly * um.toPoly) :: (oneLeTermPowPref u m ++ ls)) :=
      ih.1.mulTerm um ih.2.1
    have hmem_m1 : (1, um.toPoly * 1) ∈ (um.toPoly * 1, um.toPoly * um.toPoly) ::
        (oneLeTermPowPref u m ++ ls) := by
      rw [mul_one]; exact List.mem_cons_of_mem _ ih.2.1
    have hprf2 : IsMPPCProof useRes S
        ((1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
          (oneLeTermPowPref u m ++ ls)) :=
      hprf1.trans hmem_m1 List.mem_cons_self
    have hum2 : um.toPoly * um.toPoly = (u.tpow (2 * m)).toPoly := by
      rw [← TropTerm.toPoly_mul, ← TropTerm.tpow_add, two_mul]
    have hsize : (m.size - 1) + 1 ≤ (k + 2).size - 1 := by
      have hm_sz := nat_div_two_size_lt (n := k + 2) (by omega)
      have h1 : 1 ≤ m.size := Nat.size_pos.2 hm_pos
      dsimp only [m, n] at hm_sz h1 ⊢
      omega
    have hsplit : oneLeTermPowPref u (k + 2) =
        if n % 2 = 0 then
          (1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
            oneLeTermPowPref u m
        else
          let u2m := u.tpow (2 * m)
          (1, u2m.toPoly * u.toPoly) :: (u2m.toPoly * 1, u2m.toPoly * u.toPoly) ::
            (1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
            oneLeTermPowPref u m := by
      conv_lhs => unfold oneLeTermPowPref
    rw [hsplit]
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, List.cons_append]
      have h2m : 2 * m = n := by omega
      refine ⟨hprf2, ?_, ?_, ?_⟩
      · exact List.mem_cons.2 (Or.inl (by rw [hum2, h2m]))
      · simp only [List.length_cons]
        have hlen := ih.2.2.1
        omega
      · intro I hI
        rcases List.mem_cons.1 hI with rfl | hI
        · exact ⟨0, 2 * m, Nat.zero_le _, by omega, by omega, by
            simp only [TropTerm.tpow, TropTerm.toPoly_const_zero, hum2]⟩
        · rcases List.mem_cons.1 hI with rfl | hI
          · exact ⟨m, 2 * m, Nat.zero_le _, by omega, by omega, by simp [mul_one, hum2, um]⟩
          · obtain ⟨a, b, ha, ha2, hb2, rfl⟩ := ih.2.2.2 I hI
            exact ⟨a, b, ha, ha2.trans (by omega), hb2.trans (by omega), rfl⟩
    · simp only [hev, ↓reduceIte, List.cons_append]
      have h2m1 : 2 * m + 1 = n := by omega
      let u2m := u.tpow (2 * m)
      have hu2m_mem : (1, u2m.toPoly) ∈
          (1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
            (oneLeTermPowPref u m ++ ls) :=
        List.mem_cons.2 (Or.inl (by rw [hum2]))
      have h0_ext : (1, u.toPoly) ∈
          (1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
            (oneLeTermPowPref u m ++ ls) :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h0))
      have hprf3 : IsMPPCProof useRes S
          ((u2m.toPoly * 1, u2m.toPoly * u.toPoly) ::
            (1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
            (oneLeTermPowPref u m ++ ls)) :=
        hprf2.mulTerm u2m h0_ext
      have hu2m_ext : (1, u2m.toPoly * 1) ∈
          (u2m.toPoly * 1, u2m.toPoly * u.toPoly) ::
            (1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
            (oneLeTermPowPref u m ++ ls) := by
        rw [mul_one]; exact List.mem_cons_of_mem _ hu2m_mem
      have hprf4 : IsMPPCProof useRes S
          ((1, u2m.toPoly * u.toPoly) :: (u2m.toPoly * 1, u2m.toPoly * u.toPoly) ::
            (1, um.toPoly * um.toPoly) :: (um.toPoly * 1, um.toPoly * um.toPoly) ::
            (oneLeTermPowPref u m ++ ls)) :=
        hprf3.trans hu2m_ext List.mem_cons_self
      have hu_n : u2m.toPoly * u.toPoly = (u.tpow n).toPoly := by
        rw [← TropTerm.toPoly_mul, ← h2m1, TropTerm.tpow_add]
        congr 2
        ext <;> simp [TropTerm.tpow, TropTerm.mul_def, TropTerm.const_def]
      refine ⟨hprf4, ?_, ?_, ?_⟩
      · exact List.mem_cons.2 (Or.inl (by rw [hu_n]))
      · simp only [List.length_cons]
        have hlen := ih.2.2.1
        omega
      · intro I hI
        rcases List.mem_cons.1 hI with rfl | hI
        · refine ⟨0, n, Nat.zero_le _, by omega, le_rfl, ?_⟩
          simp only [TropTerm.tpow, TropTerm.toPoly_const_zero]
          exact Prod.ext rfl hu_n
        · rcases List.mem_cons.1 hI with rfl | hI
          · exact ⟨2 * m, n, Nat.zero_le _, by omega, le_rfl, by simp [mul_one, hu_n, u2m]⟩
          · rcases List.mem_cons.1 hI with rfl | hI
            · exact ⟨0, 2 * m, Nat.zero_le _, by omega, by omega, by
                simp only [TropTerm.tpow, TropTerm.toPoly_const_zero, hum2]⟩
            · rcases List.mem_cons.1 hI with rfl | hI
              · exact ⟨m, 2 * m, Nat.zero_le _, by omega, by omega, by simp [mul_one, hum2, um]⟩
              · obtain ⟨a, b, ha, ha2, hb2, rfl⟩ := ih.2.2.2 I hI
                exact ⟨a, b, ha, ha2.trans (by omega), hb2.trans (by omega), rfl⟩
termination_by k _ => k
decreasing_by exact hm_lt

/-- Dual-variable unit cancellation term `(-1) ⊙ x_v ⊙ \bar{x}_v`, equal to `0` (`1` tropically)
on Boolean `{0, 1}` assignments. -/
@[expose] noncomputable def dualUnitTerm {V : Type*} (v : V) : TropTerm (Literal V) :=
  ⟨(-1 : ℚ), Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1⟩

theorem dualUnitTerm_toPoly {V : Type*} (v : V) :
    (dualUnitTerm v).toPoly = C (ofRat (-1)) * (X (v, true) * X (v, false)) := by
  simp only [dualUnitTerm, TropTerm.toPoly_def, MvPolynomial.C_apply, MvPolynomial.X,
    monomial_mul_monomial, ofRat_def, mul_one, zero_add]

theorem dualUnitTerm_coeff {V : Type*} (v : V) :
    (dualUnitTerm v).coeff = ((-1 : ℚ) : WithTop ℚ) := rfl

theorem dualUnitTerm_monom {V : Type*} (v : V) :
    (dualUnitTerm v).monom = Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1 := rfl

/-- Product of `dualUnitTerm v ^ k` over a list of `(v, k)` pairs. -/
@[expose] noncomputable def dualUnitProd {V : Type*} : List (V × ℕ) → TropTerm (Literal V)
  | [] => TropTerm.const 0
  | (v, k) :: rest => ((dualUnitTerm v).tpow k).mul (dualUnitProd rest)

/-- Derive `(1, (dualUnitProd xs).toPoly)` from `bool01Axioms V` in `O(∑_{(v, k) ∈ xs} log k)`
steps via `oneLeTermPowPref`. -/
theorem exists_dualUnitProd_derivation {V : Type*} {useRes : Bool}
    {S : Set (TropIneq (Literal V))} (hbool : bool01Axioms V ⊆ S)
    {ls : List (TropIneq (Literal V))} (hls : IsMPPCProof useRes S ls)
    (xs : List (V × ℕ)) {B K : ℕ}
    (hxs_K : ∀ p ∈ xs, p.2 ≤ K) (hKB : K.size ≤ B) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof useRes S (pref ++ ls) ∧
      (1, (dualUnitProd xs).toPoly) ∈ pref ++ ls ∧
      pref.length ≤ xs.length * (4 * B + 4) + 1 ∧
      (∀ I ∈ pref, ∀ m ∈ I.1.support, ∃ q : ℚ, I.1.coeff m = ofRat q ∧
        q.den = 1 ∧ q.num.natAbs ≤ xs.length * K + K) ∧
      (∀ I ∈ pref, ∀ m ∈ I.2.support, ∃ q : ℚ, I.2.coeff m = ofRat q ∧
        q.den = 1 ∧ q.num.natAbs ≤ xs.length * K + K) ∧
      (∀ I ∈ pref, ∀ m ∈ I.1.support, ∀ l : Literal V, m l ≤ xs.length * K + K) ∧
      (∀ I ∈ pref, ∀ m ∈ I.2.support, ∀ l : Literal V, m l ≤ xs.length * K + K) := by
  induction xs generalizing ls with
  | nil =>
    refine ⟨[(1, 1)], hls.zero_le_zero, List.mem_cons_self, by simp, ?_, ?_, ?_, ?_⟩
    · intro I hI m hm
      rw [List.mem_singleton] at hI; subst hI
      exact ⟨0, coeff_one_eq_ofRat m hm, by simp, Nat.zero_le _⟩
    · intro I hI m hm
      rw [List.mem_singleton] at hI; subst hI
      exact ⟨0, coeff_one_eq_ofRat m hm, by simp, Nat.zero_le _⟩
    · intro I hI m hm l
      rw [List.mem_singleton] at hI; subst hI
      have hm0 : m = 0 := Finset.mem_singleton.1 (by
        rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
        exact MvPolynomial.support_monomial_subset hm)
      subst hm0; simp
    · intro I hI m hm l
      rw [List.mem_singleton] at hI; subst hI
      have hm0 : m = 0 := Finset.mem_singleton.1 (by
        rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
        exact MvPolynomial.support_monomial_subset hm)
      subst hm0; simp
  | cons p rest ih =>
    rcases p with ⟨v, k⟩
    have hkK : k ≤ K := hxs_K (v, k) List.mem_cons_self
    obtain ⟨pref_r, hprf_r, hmem_r, hlen_r, hc1_r, hc2_r, hm1_r, hm2_r⟩ :=
      ih hls (fun q hq => hxs_K q (List.mem_cons_of_mem _ hq))
    have hc_prod : ∀ ys : List (V × ℕ), (∀ p ∈ ys, p.2 ≤ K) →
        ∃ z : ℤ, (dualUnitProd ys).coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ ys.length * K := by
      intro ys hys
      induction ys with
      | nil => exact ⟨0, by simp [dualUnitProd, TropTerm.const_def], by simp⟩
      | cons y ys' ihy =>
        obtain ⟨z', hz', hkz'⟩ := ihy fun q hq => hys q (List.mem_cons_of_mem _ hq)
        have hyK := hys y List.mem_cons_self
        have ht : ((dualUnitTerm y.1).tpow y.2).coeff = (((-(y.2 : ℤ) : ℚ) : WithTop ℚ)) := by
          rw [TropTerm.tpow_coeff_rat _ (dualUnitTerm_coeff y.1)]
          congr 1; push_cast; ring
        refine ⟨-(y.2 : ℤ) + z', ?_, ?_⟩
        · rw [dualUnitProd, TropTerm.mul_def, ht, hz', ← WithTop.coe_add]
          exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by push_cast; ring)
        · simp only [List.length_cons, Nat.add_mul, one_mul]
          refine (Int.natAbs_add_le _ _).trans ?_
          have h1 : (-(y.2 : ℤ)).natAbs = y.2 := by omega
          rw [h1]; omega
    have hm_prod : ∀ ys : List (V × ℕ), (∀ p ∈ ys, p.2 ≤ K) →
        ∀ l : Literal V, (dualUnitProd ys).monom l ≤ ys.length * K := by
      classical
      intro ys hys l
      induction ys with
      | nil => simp [dualUnitProd, TropTerm.const_def]
      | cons y ys' ihy =>
        have hyK := hys y List.mem_cons_self
        have ihr := ihy (fun q hq => hys q (List.mem_cons_of_mem _ hq))
        rw [dualUnitProd, TropTerm.mul_def, Finsupp.add_apply, TropTerm.tpow_monom,
          Finsupp.smul_apply, smul_eq_mul, dualUnitTerm_monom, Finsupp.add_apply,
          Finsupp.single_apply, Finsupp.single_apply, List.length_cons, Nat.add_mul, one_mul]
        have hle1 : ((if (y.1, true) = l then 1 else 0) +
            (if (y.1, false) = l then 1 else 0)) ≤ 1 := by
          rcases l with ⟨w, b⟩
          cases b <;> by_cases hw : y.1 = w <;> simp [hw]
        have hle2 : y.2 * ((if (y.1, true) = l then 1 else 0) +
            (if (y.1, false) = l then 1 else 0)) ≤ K :=
          (Nat.mul_le_mul_left y.2 hle1).trans (by simpa using hyK)
        omega
    have hcoeff_poly : ∀ (t : TropTerm (Literal V)) (z : ℤ) (N : ℕ),
        t.coeff = ((z : ℚ) : WithTop ℚ) → z.natAbs ≤ N →
        ∀ m ∈ t.toPoly.support, ∃ q : ℚ, t.toPoly.coeff m = ofRat q ∧ q.den = 1 ∧
          q.num.natAbs ≤ N := by
      intro t z N hz hN m hm
      rw [TropTerm.toPoly_def] at hm ⊢
      have hmt : m = t.monom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hmt
      classical
      simp only [MvPolynomial.coeff_monomial, ↓reduceIte, hz]
      exact ⟨(z : ℚ), rfl, by simp, by simpa using hN⟩
    have hmonom_poly : ∀ (t : TropTerm (Literal V)) (N : ℕ),
        (∀ l : Literal V, t.monom l ≤ N) →
        ∀ m ∈ t.toPoly.support, ∀ l : Literal V, m l ≤ N := by
      intro t N ht m hm l
      rw [TropTerm.toPoly_def] at hm
      have hmt : m = t.monom := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hmt; exact ht l
    obtain ⟨zr, hzr, hkzr⟩ := hc_prod rest fun q hq => hxs_K q (List.mem_cons_of_mem _ hq)
    have hmr : ∀ l : Literal V, (dualUnitProd rest).monom l ≤ rest.length * K :=
      hm_prod rest fun q hq => hxs_K q (List.mem_cons_of_mem _ hq)
    have hlen_mono : rest.length * (4 * B + 4) ≤ ((v, k) :: rest).length * (4 * B + 4) :=
      Nat.mul_le_mul_right _ (by simp)
    have hK_mono : rest.length * K + K ≤ ((v, k) :: rest).length * K + K :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by simp)) K
    by_cases hk0 : k = 0
    · subst hk0
      have heq : dualUnitProd ((v, 0) :: rest) = dualUnitProd rest := by
        ext <;> simp [dualUnitProd, TropTerm.tpow, TropTerm.mul_def, TropTerm.const_def]
      refine ⟨pref_r, hprf_r, by simpa [heq] using hmem_r, hlen_r.trans (by omega),
        ?_, ?_, ?_, ?_⟩
      · intro I hI m hm
        obtain ⟨q, hq1, hq2, hq3⟩ := hc1_r I hI m hm
        exact ⟨q, hq1, hq2, hq3.trans hK_mono⟩
      · intro I hI m hm
        obtain ⟨q, hq1, hq2, hq3⟩ := hc2_r I hI m hm
        exact ⟨q, hq1, hq2, hq3.trans hK_mono⟩
      · intro I hI m hm l
        exact (hm1_r I hI m hm l).trans hK_mono
      · intro I hI m hm l
        exact (hm2_r I hI m hm l).trans hK_mono
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hKpos : 1 ≤ K := hkpos.trans_le hkK
      let ax_line : TropIneq (Literal V) := (C (ofRat 1), X (v, true) * X (v, false))
      let unit_line : TropIneq (Literal V) :=
        ((TropTerm.const (-1 : ℚ)).toPoly * C (ofRat 1),
         (TropTerm.const (-1 : ℚ)).toPoly * (X (v, true) * X (v, false)))
      have hunit_eq : unit_line = (1, (dualUnitTerm v).toPoly) := by
        dsimp only [unit_line]
        rw [TropTerm.toPoly_const, dualUnitTerm_toPoly]
        refine Prod.ext ?_ rfl
        have h1 : (MinTropical.trop ((-1 : ℚ) : WithTop ℚ)) * ofRat 1 = (1 : TropVal) := by
          change ofRat (-1) * ofRat 1 = ofRat 0
          rw [← ofRat_add, neg_add_cancel]
        rw [← C_mul, h1, MvPolynomial.C_1]
      have hls1 : IsMPPCProof useRes S (unit_line :: ax_line :: (pref_r ++ ls)) :=
        (hprf_r.ax (hbool ⟨v, Or.inr (Or.inl rfl)⟩)).mulTerm (TropTerm.const (-1 : ℚ))
          List.mem_cons_self
      have hunit_mem : (1, (dualUnitTerm v).toPoly) ∈ unit_line :: ax_line :: (pref_r ++ ls) := by
        rw [← hunit_eq]; exact List.mem_cons_self
      let pref_k := oneLeTermPowPref (dualUnitTerm v) k
      obtain ⟨hprf_k, hmem_k, hlen_k, hI_k⟩ :=
        oneLeTermPowPref_spec hls1 hunit_mem k hkpos
      let uk := (dualUnitTerm v).tpow k
      let dr := dualUnitProd rest
      let step_mul : TropIneq (Literal V) := (uk.toPoly * 1, uk.toPoly * dr.toPoly)
      let step_tr : TropIneq (Literal V) := (1, uk.toPoly * dr.toPoly)
      have hdr_ext : (1, dr.toPoly) ∈ pref_k ++ unit_line :: ax_line :: (pref_r ++ ls) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem_r))
      have hprf_final : IsMPPCProof useRes S
          (step_tr :: step_mul :: (pref_k ++ unit_line :: ax_line :: (pref_r ++ ls))) := by
        have hm1 : (step_mul.1, step_mul.2) ∈
            step_mul :: (pref_k ++ unit_line :: ax_line :: (pref_r ++ ls)) := List.mem_cons_self
        have hm2 : (1, uk.toPoly) ∈
            step_mul :: (pref_k ++ unit_line :: ax_line :: (pref_r ++ ls)) :=
          List.mem_cons_of_mem _ hmem_k
        refine (hprf_k.mulTerm uk hdr_ext).trans hm2 ?_
        simp [mul_one]
      have hprod_eq : uk.toPoly * dr.toPoly = (dualUnitProd ((v, k) :: rest)).toPoly := by
        simp [dualUnitProd, TropTerm.toPoly_mul, uk, dr]
      let pref_total := step_tr :: step_mul :: pref_k ++ [unit_line, ax_line] ++ pref_r
      have hpref_assoc : pref_total ++ ls =
          step_tr :: step_mul :: (pref_k ++ unit_line :: ax_line :: (pref_r ++ ls)) := by
        simp [pref_total, List.append_assoc]
      have huk_c : ∀ j : ℕ, j ≤ k →
          ∃ z : ℤ, ((dualUnitTerm v).tpow j).coeff = ((z : ℚ) : WithTop ℚ) ∧ z.natAbs ≤ K := by
        intro j hj
        refine ⟨-(j : ℤ), ?_, by omega⟩
        rw [TropTerm.tpow_coeff_rat _ (dualUnitTerm_coeff v)]
        congr 1; push_cast; ring
      have huk_m : ∀ j : ℕ, j ≤ k →
          ∀ l : Literal V, ((dualUnitTerm v).tpow j).monom l ≤ K := by
        classical
        intro j hj l
        rw [TropTerm.tpow_monom, Finsupp.smul_apply, smul_eq_mul, dualUnitTerm_monom,
          Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
        rcases l with ⟨w, b⟩
        have h1 : ((if (v, true) = (w, b) then 1 else 0) +
            (if (v, false) = (w, b) then 1 else 0)) ≤ 1 := by
          cases b <;> by_cases hw : v = w <;> simp [hw]
        exact (Nat.mul_le_mul_left j h1).trans (by omega)
      have hK_step_le : K ≤ ((v, k) :: rest).length * K + K := by
        exact Nat.le_add_left K (((v, k) :: rest).length * K)
      have h_mul_c : ∀ m ∈ (uk.toPoly * dr.toPoly).support,
          ∃ q : ℚ, (uk.toPoly * dr.toPoly).coeff m = ofRat q ∧ q.den = 1 ∧
            q.num.natAbs ≤ ((v, k) :: rest).length * K + K := by
        rw [← TropTerm.toPoly_mul]
        obtain ⟨zk, hzk, hkzk⟩ := huk_c k le_rfl
        refine hcoeff_poly (uk.mul dr) (zk + zr) (((v, k) :: rest).length * K + K) ?_ ?_
        · rw [TropTerm.mul_def, hzk, hzr, ← WithTop.coe_add]
          exact congrArg (fun q : ℚ => (q : WithTop ℚ)) (by push_cast; ring)
        · have hle1 : (zk + zr).natAbs ≤ K + rest.length * K :=
            (Int.natAbs_add_le zk zr).trans (Nat.add_le_add hkzk hkzr)
          calc (zk + zr).natAbs ≤ K + rest.length * K := hle1
            _ = ((v, k) :: rest).length * K := by simp [List.length_cons, Nat.add_mul, add_comm]
            _ ≤ ((v, k) :: rest).length * K + K := Nat.le_add_right _ _
      have h_mul_m : ∀ m ∈ (uk.toPoly * dr.toPoly).support, ∀ l : Literal V,
          m l ≤ ((v, k) :: rest).length * K + K := by
        rw [← TropTerm.toPoly_mul]
        refine hmonom_poly (uk.mul dr) (((v, k) :: rest).length * K + K) fun l => ?_
        rw [TropTerm.mul_def, Finsupp.add_apply]
        have h1 := huk_m k le_rfl l
        have h2 := hmr l
        dsimp only [uk, dr]
        simp only [List.length_cons, Nat.add_mul, one_mul]
        omega
      refine ⟨pref_total, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpref_assoc]; exact hprf_final
      · rw [hpref_assoc]
        exact List.mem_cons.2 (Or.inl (by simp [step_tr, hprod_eq]))
      · simp only [pref_total, List.length_append, List.length_cons, List.length_nil]
        have hk_sz : k.size - 1 ≤ B := by
          have := nat_size_mono hkK
          omega
        have h4 : 4 * (k.size - 1) ≤ 4 * B := Nat.mul_le_mul_left 4 hk_sz
        have hlen_pk : pref_k.length ≤ 4 * B := hlen_k.trans h4
        rw [Nat.add_mul, one_mul]
        omega
      · intro I hI m hm
        rcases List.mem_append.1 hI with hI1 | hIr
        · rcases List.mem_append.1 hI1 with hI0 | hI2
          · rcases List.mem_cons.1 hI0 with rfl | hI0
            · exact ⟨0, coeff_one_eq_ofRat m hm, by simp, Nat.zero_le _⟩
            · rcases List.mem_cons.1 hI0 with rfl | hIk
              · simp only [step_mul, mul_one] at hm ⊢
                obtain ⟨zk, hzk, hkzk⟩ := huk_c k le_rfl
                exact hcoeff_poly uk zk (((v, k) :: rest).length * K + K) hzk
                  (hkzk.trans hK_step_le) m hm
              · obtain ⟨a, b, _, ha, _, rfl⟩ := hI_k I hIk
                obtain ⟨za, hza, hkza⟩ := huk_c a ha
                exact hcoeff_poly ((dualUnitTerm v).tpow a) za
                  (((v, k) :: rest).length * K + K) hza (hkza.trans hK_step_le) m hm
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI2
            rcases hI2 with rfl | rfl
            · rw [hunit_eq] at hm ⊢
              exact ⟨0, coeff_one_eq_ofRat m hm, by simp, Nat.zero_le _⟩
            · refine ⟨1, ?_, by simp, hKpos.trans hK_step_le⟩
              simp only [ax_line] at hm ⊢
              have hm0 : m = 0 := Finset.mem_singleton.1 (by
                rw [MvPolynomial.C_apply] at hm
                exact MvPolynomial.support_monomial_subset hm)
              subst hm0; simp
        · obtain ⟨q, hq1, hq2, hq3⟩ := hc1_r I hIr m hm
          exact ⟨q, hq1, hq2, hq3.trans hK_mono⟩
      · intro I hI m hm
        rcases List.mem_append.1 hI with hI1 | hIr
        · rcases List.mem_append.1 hI1 with hI0 | hI2
          · rcases List.mem_cons.1 hI0 with rfl | hI0
            · exact h_mul_c m hm
            · rcases List.mem_cons.1 hI0 with rfl | hIk
              · exact h_mul_c m hm
              · obtain ⟨a, b, _, _, hb, rfl⟩ := hI_k I hIk
                obtain ⟨zb, hzb, hkzb⟩ := huk_c b hb
                exact hcoeff_poly ((dualUnitTerm v).tpow b) zb
                  (((v, k) :: rest).length * K + K) hzb (hkzb.trans hK_step_le) m hm
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI2
            rcases hI2 with rfl | rfl
            · rw [hunit_eq] at hm ⊢
              exact hcoeff_poly (dualUnitTerm v) (-1) (((v, k) :: rest).length * K + K) rfl
                (hKpos.trans hK_step_le) m hm
            · simp only [ax_line] at hm ⊢
              have hxm : (X (v, true) * X (v, false) : TropPoly (Literal V)) =
                  (⟨0, Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1⟩ :
                    TropTerm (Literal V)).toPoly := by
                simp only [TropTerm.toPoly_def, MvPolynomial.X, monomial_mul_monomial, mul_one]
                rfl
              rw [hxm] at hm ⊢
              exact hcoeff_poly _ 0 (((v, k) :: rest).length * K + K) rfl (Nat.zero_le _) m hm
        · obtain ⟨q, hq1, hq2, hq3⟩ := hc2_r I hIr m hm
          exact ⟨q, hq1, hq2, hq3.trans hK_mono⟩
      · intro I hI m hm l
        rcases List.mem_append.1 hI with hI1 | hIr
        · rcases List.mem_append.1 hI1 with hI0 | hI2
          · rcases List.mem_cons.1 hI0 with rfl | hI0
            · dsimp only [step_tr] at hm
              have hm0 : m = 0 := Finset.mem_singleton.1 (by
                rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
                exact MvPolynomial.support_monomial_subset hm)
              subst hm0; simp
            · rcases List.mem_cons.1 hI0 with rfl | hIk
              · simp only [step_mul, mul_one] at hm
                exact hmonom_poly uk (((v, k) :: rest).length * K + K)
                  (fun u => (huk_m k le_rfl u).trans hK_step_le) m hm l
              · obtain ⟨a, b, _, ha, _, rfl⟩ := hI_k I hIk
                exact hmonom_poly ((dualUnitTerm v).tpow a) (((v, k) :: rest).length * K + K)
                  (fun u => (huk_m a ha u).trans hK_step_le) m hm l
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI2
            rcases hI2 with rfl | rfl
            · rw [hunit_eq] at hm
              dsimp only at hm
              have hm0 : m = 0 := Finset.mem_singleton.1 (by
                rw [← MvPolynomial.C_1, MvPolynomial.C_apply] at hm
                exact MvPolynomial.support_monomial_subset hm)
              subst hm0; simp
            · dsimp only [ax_line] at hm
              have hm0 : m = 0 := Finset.mem_singleton.1 (by
                rw [MvPolynomial.C_apply] at hm
                exact MvPolynomial.support_monomial_subset hm)
              subst hm0; simp
        · exact (hm1_r I hIr m hm l).trans hK_mono
      · intro I hI m hm l
        rcases List.mem_append.1 hI with hI1 | hIr
        · rcases List.mem_append.1 hI1 with hI0 | hI2
          · rcases List.mem_cons.1 hI0 with rfl | hI0
            · exact h_mul_m m hm l
            · rcases List.mem_cons.1 hI0 with rfl | hIk
              · exact h_mul_m m hm l
              · obtain ⟨a, b, _, _, hb, rfl⟩ := hI_k I hIk
                exact hmonom_poly ((dualUnitTerm v).tpow b) (((v, k) :: rest).length * K + K)
                  (fun u => (huk_m b hb u).trans hK_step_le) m hm l
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hI2
            rcases hI2 with rfl | rfl
            · rw [hunit_eq] at hm
              exact hmonom_poly (dualUnitTerm v) (((v, k) :: rest).length * K + K)
                (fun u => (huk_m 1 hkpos u).trans hK_step_le) m hm l
            · simp only [ax_line] at hm
              have hxm : (X (v, true) * X (v, false) : TropPoly (Literal V)) =
                  (⟨0, Finsupp.single (v, true) 1 + Finsupp.single (v, false) 1⟩ :
                    TropTerm (Literal V)).toPoly := by
                simp only [TropTerm.toPoly_def, MvPolynomial.X, monomial_mul_monomial, mul_one]
                rfl
              rw [hxm] at hm
              refine hmonom_poly _ (((v, k) :: rest).length * K + K) (fun u => ?_) m hm l
              classical
              simpa [Finsupp.single_apply] using (show _ ≤ 1 from by
                rcases u with ⟨w, b⟩; cases b <;> by_cases hw : v = w <;> simp [hw]).trans
                (hKpos.trans hK_step_le)
        · exact (hm2_r I hIr m hm l).trans hK_mono

theorem mem_dualUnitProd_monom {V : Type*} [DecidableEq V] (xs : List (V × ℕ))
    (hnd : (xs.map Prod.fst).Nodup)
    (v : V) (b : Bool) :
    (dualUnitProd xs).monom (v, b) =
      match xs.find? (fun p => decide (p.1 = v)) with
      | some (_, k) => k
      | none => 0 := by
  induction xs with
  | nil => simp [dualUnitProd, TropTerm.const_def]
  | cons p rest ih =>
    rcases p with ⟨w, k⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [dualUnitProd, TropTerm.mul_def, Finsupp.add_apply, TropTerm.tpow_monom,
      Finsupp.smul_apply, smul_eq_mul, dualUnitTerm_monom, Finsupp.single_apply]
    by_cases hwv : w = v
    · subst hwv
      have hnone : rest.find? (fun q => decide (q.1 = w)) = none := by
        rw [List.find?_eq_none]
        intro q hq
        simp only [decide_eq_true_eq]
        intro hqw
        exact hnd.1 (List.mem_map.2 ⟨q, hq, hqw⟩)
      rw [ih hnd.2, hnone]
      cases b <;> simp
    · have hfind : ((w, k) :: rest).find? (fun q => decide (q.1 = v)) =
          rest.find? (fun q => decide (q.1 = v)) := by
        simp [List.find?_cons_of_neg, hwv]
      rw [ih hnd.2, hfind]
      cases b <;> simp [hwv]

theorem mem_dualUnitProd_coeff {V : Type*} (xs : List (V × ℕ)) :
    (dualUnitProd xs).coeff = ((-(xs.map Prod.snd).sum : ℤ) : ℚ) := by
  induction xs with
  | nil => simp [dualUnitProd, TropTerm.const_def]
  | cons p rest ih =>
    rcases p with ⟨w, k⟩
    have ht : ((dualUnitTerm w).tpow k).coeff = (((-(k : ℤ) : ℚ) : WithTop ℚ)) := by
      rw [TropTerm.tpow_coeff_rat _ (dualUnitTerm_coeff w)]
      congr 1; push_cast; ring
    simp only [dualUnitProd, TropTerm.mul_def, ht, ih, ← WithTop.coe_add, List.map_cons,
      List.sum_cons]
    congr 1; push_cast; ring


/-! ### Public API characterization lemmas -/

theorem AffForm.add_def {V : Type*} (f g : AffForm V) :
    AffForm.add f g = ⟨f.coeff + g.coeff, f.const + g.const⟩ := rfl

theorem AffForm.smul_def {V : Type*} (k : ℕ) (f : AffForm V) :
    AffForm.smul k f = ⟨(k : ℤ) • f.coeff, (k : ℚ) * f.const⟩ := rfl

theorem litAff_def {V : Type*} (l : Literal V) :
    litAff l = if l.2 then ⟨Finsupp.single l.1 1, 0⟩ else ⟨Finsupp.single l.1 (-1), 1⟩ := rfl

theorem clauseToAff_def {V : Type*} (c : Clause V) :
    clauseToAff c = c.foldr (fun l acc => AffForm.add (litAff l) acc) ⟨0, -1⟩ := rfl

theorem posPart_def (a : ℤ) : posPart a = if 0 < a then a.natAbs else 0 := rfl

theorem negPart_def (a : ℤ) : negPart a = if a < 0 then a.natAbs else 0 := rfl

theorem AffForm.posSum_def {V : Type*} (f : AffForm V) :
    f.posSum = ∑ v ∈ f.coeff.support, (posPart (f.coeff v) : ℚ) := rfl

theorem AffForm.tropCoeff_def {V : Type*} (f : AffForm V) :
    f.tropCoeff = -f.const - f.posSum := rfl

theorem AffForm.negTropTerm_def {V : Type*} (f : AffForm V) :
    f.negTropTerm = TropTerm.ofRatMonom f.tropCoeff f.tropMonom := rfl

theorem lpClauseToPoly_def {V : Type*} (Γ : LPClause V) :
    lpClauseToPoly Γ = (Γ.map fun f => f.negTropTerm.toPoly).sum := rfl

@[simp] theorem TropTerm.tpow_zero {V : Type*} (t : TropTerm V) :
    t.tpow 0 = TropTerm.const 0 := rfl

@[simp] theorem TropTerm.tpow_succ {V : Type*} (t : TropTerm V) (k : ℕ) :
    t.tpow (k + 1) = t.mul (t.tpow k) := rfl

theorem ResLPStep.concl_def {V : Type*} (s : ResLPStep V) :
    s.concl = match s with
      | .init c => [clauseToAff c]
      | .constNonneg c _ => [⟨0, c⟩]
      | .boolZeroLe v => [⟨Finsupp.single v 1, 0⟩]
      | .boolLeOne v => [⟨Finsupp.single v (-1), 1⟩]
      | .split v => [⟨Finsupp.single v 1, -1⟩, ⟨Finsupp.single v (-1), 0⟩]
      | .weaken _ Δ _ => Δ
      | .dropNegConst _ _ Γ => Γ
      | .posRes f₁ f₂ Γ α₁ α₂ _ _ => (AffForm.add (f₁.smul α₁) (f₂.smul α₂)) :: Γ := by
  cases s <;> rfl

theorem ResLPStep.prems_def {V : Type*} (s : ResLPStep V) :
    s.prems = match s with
      | .init _ | .constNonneg _ _ | .boolZeroLe _ | .boolLeOne _ | .split _ => []
      | .weaken prem _ _ => [prem]
      | .dropNegConst c _ Γ => [⟨0, c⟩ :: Γ]
      | .posRes f₁ f₂ Γ _ _ _ _ => [f₁ :: Γ, f₂ :: Γ] := by
  cases s <;> rfl

theorem ResLPStep.sideCond_def {V : Type*} (φ : CNF V) (s : ResLPStep V) :
    s.sideCond φ = match s with | .init c => c ∈ φ | _ => True := by
  cases s <;> rfl

end ResLPToMPPCR

end Papers.lipics_stacs_2025_8
