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

public import Papers.lipics_stacs_2025_8.MPPC
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 24: Polynomial Equivalence Between `MP-PCR` Over `{0, ∞}` and `Res(∞)`

Formalizes **Theorem 24** from Section 6.2 of
*Tropical Proof Systems: Between R(CP) and Resolution* (`lipics-stacs-2025-8`):
`MP-PCR` using the `{0, ∞}` encoding with dual variables (`bool0InftyAxioms V ∪ cnfToD φ`,
without `(⊙RES)`) is polynomially equivalent to `Res(∞)`, the unbounded-width extension of
Krajíček's `Res(k)` system.

* `DNFTerm`, `InftyClause`, `ResInftyStep`, `IsResInftySeq`, `IsResInftyRefutation`, and soundness
  (`isResInftySeq_sound`, `not_eval_of_isResInftyRefutation`).
* **Forward simulation** (`theorem24_resInfty_to_mpPCR`): translates any `Res(∞)` refutation of
  `φ` into an `MP-PCR` (`useRes = false`) refutation of `bool0InftyAxioms V ∪ cnfToD φ` in
  polynomial steps, `{0, ∞}`-only coefficients, and polynomial tropical degree.
* **Backward simulation** (`theorem24_mpPCR_to_resInfty`): translates any `MP-PCR`
  (`useRes = false`) refutation of `bool0InftyAxioms V ∪ cnfToD φ` into a `Res(∞)` refutation of
  `φ` of polynomial size and polynomial clause/term width.
* **Bidirectional equivalence** (`theorem24_mpPCR_0Infty_equiv_resInfty`).
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section ResInftyDefs

/-- A `Res(∞)` term: a conjunction of literals `⋀_{l ∈ t} l`. -/
abbrev DNFTerm (V : Type*) := List (Literal V)

/-- A `Res(∞)` clause: a disjunction of DNF terms `⋁_{t ∈ Γ} ⋀_{l ∈ t} l`. -/
abbrev InftyClause (V : Type*) := List (DNFTerm V)

/-- Evaluate a DNF term under a Boolean assignment `σ : V → Bool`. -/
@[expose] def DNFTerm.eval {V : Type*} (σ : V → Bool) (t : DNFTerm V) : Bool :=
  t.all (Literal.eval σ)

/-- Evaluate a `Res(∞)` clause under a Boolean assignment `σ : V → Bool`. -/
@[expose] def InftyClause.eval {V : Type*} (σ : V → Bool) (Γ : InftyClause V) : Bool :=
  Γ.any (DNFTerm.eval σ)

theorem DNFTerm.eval_eq_true_iff {V : Type*} {σ : V → Bool} {t : DNFTerm V} :
    t.eval σ = true ↔ ∀ l ∈ t, Literal.eval σ l = true := by
  simp [DNFTerm.eval]

theorem InftyClause.eval_eq_true_iff {V : Type*} {σ : V → Bool} {Γ : InftyClause V} :
    Γ.eval σ = true ↔ ∃ t ∈ Γ, DNFTerm.eval σ t = true := by
  simp [InftyClause.eval]

/-- Single inference step in `Res(∞)` from CNF formula `φ`. -/
inductive ResInftyStep (V : Type*) where
  | init (c : Clause V) : ResInftyStep V
  | taut (l : Literal V) : ResInftyStep V
  | emptyTerm : ResInftyStep V
  | weaken (prem concl : InftyClause V)
      (hsub : ∀ t ∈ prem, ∃ t' ∈ concl, ∀ l ∈ t', l ∈ t) : ResInftyStep V
  | conj (t₁ t₂ : DNFTerm V) (Γ : InftyClause V) : ResInftyStep V
  | cut (t : DNFTerm V) (Γ : InftyClause V) : ResInftyStep V

namespace ResInftyStep

/-- Side condition for a `Res(∞)` step against CNF formula `φ`. -/
@[expose] def sideCond {V : Type*} (φ : CNF V) : ResInftyStep V → Prop
  | init c => c ∈ φ
  | _ => True

/-- Premise clauses of a `Res(∞)` step. -/
@[expose] def prems {V : Type*} : ResInftyStep V → List (InftyClause V)
  | init _ => []
  | taut _ => []
  | emptyTerm => []
  | weaken prem _ _ => [prem]
  | conj t₁ t₂ Γ => [t₁ :: Γ, t₂ :: Γ]
  | cut t Γ => [t :: Γ, (t.map fun l => [l.negate]) ++ Γ]

/-- Conclusion clause of a `Res(∞)` step. -/
@[expose] def concl {V : Type*} : ResInftyStep V → InftyClause V
  | init c => c.map fun l => [l]
  | taut l => [[l], [l.negate]]
  | emptyTerm => [[]]
  | weaken _ concl _ => concl
  | conj t₁ t₂ Γ => (t₁ ++ t₂) :: Γ
  | cut _ Γ => Γ

theorem eval_sound {V : Type*} {φ : CNF V} {σ : V → Bool} (hφ : φ.eval σ = true)
    (s : ResInftyStep V) (hs : s.sideCond φ)
    (hp : ∀ prem ∈ s.prems, prem.eval σ = true) : s.concl.eval σ = true := by
  cases s with
  | init c =>
    have hc : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).1 hφ c hs
    obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff σ c).1 hc
    exact InftyClause.eval_eq_true_iff.2 ⟨[l], List.mem_map.2 ⟨l, hl, rfl⟩,
      DNFTerm.eval_eq_true_iff.2 (fun k hk => by
        rw [List.mem_singleton] at hk; subst k
        exact (Literal.eval_eq_true_iff σ l).2 hle)⟩
  | taut l =>
    rw [InftyClause.eval_eq_true_iff]
    by_cases hl : Literal.eval σ l = true
    · exact ⟨[l], List.mem_cons_self, by simp [DNFTerm.eval, hl]⟩
    · have hln : Literal.eval σ l.negate = true := by
        simp only [Literal.eval_negate]
        cases h : Literal.eval σ l <;> simp_all
      exact ⟨[l.negate], List.mem_cons_of_mem _ List.mem_cons_self, by simp [DNFTerm.eval, hln]⟩
  | emptyTerm =>
    exact InftyClause.eval_eq_true_iff.2 ⟨[], List.mem_cons_self, by simp [DNFTerm.eval]⟩
  | weaken prem concl hsub =>
    have hprem := hp prem (by simp [prems])
    obtain ⟨t, ht, hte⟩ := InftyClause.eval_eq_true_iff.1 hprem
    obtain ⟨t', ht', hsubt⟩ := hsub t ht
    refine InftyClause.eval_eq_true_iff.2 ⟨t', ht', DNFTerm.eval_eq_true_iff.2 fun l hl => ?_⟩
    exact (DNFTerm.eval_eq_true_iff.1 hte) l (hsubt l hl)
  | conj ta tb Γ =>
    have hp1 := hp (ta :: Γ) (by simp [prems])
    have hp2 := hp (tb :: Γ) (by simp [prems])
    rcases InftyClause.eval_eq_true_iff.1 hp1 with ⟨u, hu, hue⟩
    rcases List.mem_cons.1 hu with hu_eq | huΓ
    · subst u
      rcases InftyClause.eval_eq_true_iff.1 hp2 with ⟨v, hv, hve⟩
      rcases List.mem_cons.1 hv with hv_eq | hvΓ
      · subst v
        refine InftyClause.eval_eq_true_iff.2 ⟨ta ++ tb, List.mem_cons_self,
          DNFTerm.eval_eq_true_iff.2 fun l hl => ?_⟩
        rcases List.mem_append.1 hl with h1 | h2
        · exact (DNFTerm.eval_eq_true_iff.1 hue) l h1
        · exact (DNFTerm.eval_eq_true_iff.1 hve) l h2
      · exact InftyClause.eval_eq_true_iff.2 ⟨v, List.mem_cons_of_mem _ hvΓ, hve⟩
    · exact InftyClause.eval_eq_true_iff.2 ⟨u, List.mem_cons_of_mem _ huΓ, hue⟩
  | cut t Γ =>
    have hp1 := hp (t :: Γ) (by simp [prems])
    have hp2 := hp ((t.map fun l => [l.negate]) ++ Γ) (by simp [prems])
    rcases InftyClause.eval_eq_true_iff.1 hp1 with ⟨u, hu, hue⟩
    rcases List.mem_cons.1 hu with rfl | huΓ
    · rcases InftyClause.eval_eq_true_iff.1 hp2 with ⟨v, hv, hve⟩
      rcases List.mem_append.1 hv with hv_t | hvΓ
      · rw [List.mem_map] at hv_t
        obtain ⟨l, hl, rfl⟩ := hv_t
        have h1 : Literal.eval σ l = true := (DNFTerm.eval_eq_true_iff.1 hue) l hl
        have h2 : Literal.eval σ l.negate = true :=
          (DNFTerm.eval_eq_true_iff.1 hve) l.negate List.mem_cons_self
        simp [Literal.eval_negate, h1] at h2
      · exact InftyClause.eval_eq_true_iff.2 ⟨v, hvΓ, hve⟩
    · exact InftyClause.eval_eq_true_iff.2 ⟨u, huΓ, hue⟩

end ResInftyStep

/-- A valid `Res(∞)` derivation sequence from CNF formula `φ`. -/
@[expose] def IsResInftySeq {V : Type*} (φ : CNF V) (steps : List (ResInftyStep V)) : Prop :=
  ∀ i : ℕ, ∀ hi : i < steps.length,
    (steps[i]'hi).sideCond φ ∧
    ∀ p ∈ (steps[i]'hi).prems, ∃ j : ℕ, ∃ hj : j < i, (steps[j]'(hj.trans hi)).concl = p

/-- Membership of an explicit clause `Γ` in the conclusions of `steps`. -/
@[expose] def HasInftyClause {V : Type*} (steps : List (ResInftyStep V)) (Γ : InftyClause V) :
    Prop :=
  ∃ i : ℕ, ∃ hi : i < steps.length, (steps[i]'hi).concl = Γ

/-- A `Res(∞)` refutation of `φ` is a valid derivation containing the empty clause `[]`. -/
@[expose] def IsResInftyRefutation {V : Type*} (φ : CNF V) (steps : List (ResInftyStep V)) :
    Prop :=
  IsResInftySeq φ steps ∧ HasInftyClause steps []

theorem isResInftySeq_sound {V : Type*} {φ : CNF V} {steps : List (ResInftyStep V)}
    (hseq : IsResInftySeq φ steps) {σ : V → Bool} (hφ : φ.eval σ = true) :
    ∀ i : ℕ, ∀ hi : i < steps.length, (steps[i]'hi).concl.eval σ = true := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨hs, hp⟩ := hseq i hi
    refine ResInftyStep.eval_sound hφ (steps[i]'hi) hs fun prem hprem => ?_
    obtain ⟨j, hj, hjc⟩ := hp prem hprem
    rw [← hjc]
    exact ih j hj (hj.trans hi)

theorem not_eval_of_isResInftyRefutation {V : Type*} {φ : CNF V} {steps : List (ResInftyStep V)}
    (href : IsResInftyRefutation φ steps) (σ : V → Bool) :
    φ.eval σ ≠ true := by
  intro hφ
  obtain ⟨i, hi, hic⟩ := href.2
  have hev := isResInftySeq_sound href.1 hφ i hi
  rw [hic] at hev
  simp [InftyClause.eval] at hev

theorem hasInftyClause_mono {V : Type*} {steps : List (ResInftyStep V)} {Γ : InftyClause V}
    {s : ResInftyStep V} (h : HasInftyClause steps Γ) : HasInftyClause (steps ++ [s]) Γ := by
  obtain ⟨i, hi, hic⟩ := h
  refine ⟨i, Nat.lt_trans hi (by simp), ?_⟩
  rw [List.getElem_append_left hi]
  exact hic

theorem hasInftyClause_mono_append {V : Type*} {steps : List (ResInftyStep V)}
    {Γ : InftyClause V} (h : HasInftyClause steps Γ) (ext : List (ResInftyStep V)) :
    HasInftyClause (steps ++ ext) Γ := by
  obtain ⟨i, hi, hic⟩ := h
  refine ⟨i, Nat.lt_of_lt_of_le hi (by simp), ?_⟩
  rw [List.getElem_append_left hi]
  exact hic

theorem hasInftyClause_append_last {V : Type*} (steps : List (ResInftyStep V))
    (s : ResInftyStep V) : HasInftyClause (steps ++ [s]) s.concl := by
  refine ⟨steps.length, by simp, ?_⟩
  rw [List.getElem_append_right (le_refl _)]
  simp

theorem isResInftySeq_append_step {V : Type*} {φ : CNF V} {steps : List (ResInftyStep V)}
    (hseq : IsResInftySeq φ steps) (s : ResInftyStep V) (hs : s.sideCond φ)
    (hp : ∀ p ∈ s.prems, HasInftyClause steps p) :
    IsResInftySeq φ (steps ++ [s]) := by
  cases steps with
  | nil =>
    intro i hi
    simp only [List.nil_append, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    refine ⟨hs, fun p hp_mem => ?_⟩
    obtain ⟨j, hj, _⟩ := hp p hp_mem
    simp at hj
  | cons sh st =>
    intro i hi
    have hi' : i < (sh :: st).length + 1 := by simpa using hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi_lt | rfl
    · have hget : ((sh :: st) ++ [s])[i]'hi = (sh :: st)[i]'hi_lt :=
        List.getElem_append_left hi_lt
      simp only [hget]
      obtain ⟨hs', hp'⟩ := hseq i hi_lt
      refine ⟨hs', fun p hp_mem => ?_⟩
      obtain ⟨j, hj, hjc⟩ := hp' p hp_mem
      have hj_lt : j < ((sh :: st) ++ [s]).length :=
        Nat.lt_of_lt_of_le (hj.trans hi_lt) (by simp)
      have hgj : ((sh :: st) ++ [s])[j]'hj_lt = (sh :: st)[j]'(hj.trans hi_lt) :=
        List.getElem_append_left (hj.trans hi_lt)
      exact ⟨j, hj, by rw [hgj]; exact hjc⟩
    · have hget : ((sh :: st) ++ [s])[(sh :: st).length]'hi = s := by
        rw [List.getElem_append_right (le_refl _)]; simp
      simp only [hget]
      refine ⟨hs, fun p hp_mem => ?_⟩
      obtain ⟨j, hj, hjc⟩ := hp p hp_mem
      have hj_lt : j < ((sh :: st) ++ [s]).length :=
        Nat.lt_of_lt_of_le hj (by simp)
      have hgj : ((sh :: st) ++ [s])[j]'hj_lt = (sh :: st)[j]'hj :=
        List.getElem_append_left hj
      exact ⟨j, hj, by rw [hgj]; exact hjc⟩

/-- Size/width parameters of a `Res(∞)` derivation `steps`. -/
structure ResInftyComplexity {V : Type*} (steps : List (ResInftyStep V)) where
  /-- Max DNF terms per clause. -/
  maxClauseLen : ℕ
  /-- Max literals per DNF term. -/
  maxTermLen : ℕ
  step_clause_len : ∀ s ∈ steps, s.concl.length ≤ maxClauseLen
  step_term_len : ∀ s ∈ steps, ∀ t ∈ s.concl, t.length ≤ maxTermLen

/-- Clause-length and term-width bound on every step of a `Res(∞)` derivation. -/
@[expose] def ResInftyTraceBounded {V : Type*} (bClause bTerm : ℕ)
    (steps : List (ResInftyStep V)) : Prop :=
  ∀ s ∈ steps, s.concl.length ≤ bClause ∧ ∀ t ∈ s.concl, t.length ≤ bTerm

/-- Complexity parameters of an `MP-PCR` `{0, ∞}` proof `ls`. -/
structure MPPC0InftyComplexity {V : Type*} (ls : List (TropIneq (Literal V))) where
  /-- Max terms per polynomial. -/
  maxTerms : ℕ
  /-- Max variable-support size per monomial. -/
  maxTermSupport : ℕ
  terms_bound : ∀ I ∈ ls, I.1.support.card ≤ maxTerms ∧ I.2.support.card ≤ maxTerms
  support_bound : ∀ I ∈ ls,
    (∀ m ∈ I.1.support, m.support.card ≤ maxTermSupport) ∧
    (∀ m ∈ I.2.support, m.support.card ≤ maxTermSupport)

/-- Every inequality in `ls` has coefficients in `{0}` (`1 : TropVal`) and `degTr ≤ bDeg`. -/
@[expose] noncomputable def MPPC0InftyBounded {V : Type*} (bDeg : ℕ)
    (ls : List (TropIneq V)) : Prop :=
  ∀ I ∈ ls,
    (∀ m ∈ I.1.support, I.1.coeff m = 1) ∧
    (∀ m ∈ I.2.support, I.2.coeff m = 1) ∧
    degTr I.1 ≤ bDeg ∧ degTr I.2 ≤ bDeg

end ResInftyDefs

section ForwardResInftyToMPPCR

private theorem degTr_add_le {V : Type*} (p q : TropPoly V) :
    degTr (p + q) ≤ max (degTr p) (degTr q) :=
  MvPolynomial.totalDegree_add p q

private theorem degTr_mul_le {V : Type*} (p q : TropPoly V) :
    degTr (p * q) ≤ degTr p + degTr q :=
  MvPolynomial.totalDegree_mul p q

/-- Tropical monomial encoding a DNF conjunction `⋀_{l ∈ t} l` over `{0, ∞}`:
`∏_{l ∈ t} X l.negate`. -/
@[expose] noncomputable def dnfTermMonom {V : Type*} (t : DNFTerm V) : Literal V →₀ ℕ :=
  (t.map fun l => Finsupp.single l.negate 1).sum

/-- `TropTerm` corresponding to a DNF conjunction `t` (coefficient `0 : ℚ`, i.e., `1 : TropVal`). -/
@[expose] noncomputable def dnfTropTerm {V : Type*} (t : DNFTerm V) : TropTerm (Literal V) :=
  ⟨(0 : ℚ), dnfTermMonom t⟩

/-- Tropical polynomial encoding a `Res(∞)` clause `Γ` over `{0, ∞}`. -/
@[expose] noncomputable def inftyClauseToTrop {V : Type*} (Γ : InftyClause V) :
    TropPoly (Literal V) :=
  (Γ.map fun t => (dnfTropTerm t).toPoly).sum

theorem dnfTermMonom_nil {V : Type*} : dnfTermMonom (V := V) [] = 0 := by
  simp [dnfTermMonom]

theorem dnfTermMonom_cons {V : Type*} (l : Literal V) (t : DNFTerm V) :
    dnfTermMonom (l :: t) = Finsupp.single l.negate 1 + dnfTermMonom t := by
  simp [dnfTermMonom]

theorem dnfTermMonom_append {V : Type*} (t₁ t₂ : DNFTerm V) :
    dnfTermMonom (t₁ ++ t₂) = dnfTermMonom t₁ + dnfTermMonom t₂ := by
  simp [dnfTermMonom, List.map_append, List.sum_append]

theorem dnfTropTerm_toPoly_eq_prod {V : Type*} (t : DNFTerm V) :
    (dnfTropTerm t).toPoly = (t.map fun l => X l.negate).prod := by
  induction t with
  | nil =>
    simp [dnfTropTerm, dnfTermMonom_nil, TropTerm.toPoly_def]
  | cons l rest ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    simp only [dnfTropTerm, dnfTermMonom_cons, TropTerm.toPoly_def, MvPolynomial.X]
    rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem dnfTropTerm_toPoly_append {V : Type*} (t₁ t₂ : DNFTerm V) :
    (dnfTropTerm (t₁ ++ t₂)).toPoly = (dnfTropTerm t₁).toPoly * (dnfTropTerm t₂).toPoly := by
  rw [dnfTropTerm_toPoly_eq_prod, List.map_append, List.prod_append,
    ← dnfTropTerm_toPoly_eq_prod, ← dnfTropTerm_toPoly_eq_prod]

theorem inftyClauseToTrop_cons {V : Type*} (t : DNFTerm V) (Γ : InftyClause V) :
    inftyClauseToTrop (t :: Γ) = (dnfTropTerm t).toPoly + inftyClauseToTrop Γ := rfl

theorem inftyClauseToTrop_append {V : Type*} (Γ₁ Γ₂ : InftyClause V) :
    inftyClauseToTrop (Γ₁ ++ Γ₂) = inftyClauseToTrop Γ₁ + inftyClauseToTrop Γ₂ := by
  simp [inftyClauseToTrop, List.map_append, List.sum_append]

theorem inftyClauseToTrop_init {V : Type*} (c : Clause V) :
    inftyClauseToTrop (c.map fun l => [l]) = (clauseToD c).1 := by
  simp only [inftyClauseToTrop, clauseToD_def, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  dsimp only [Function.comp_apply]
  rw [dnfTropTerm_toPoly_eq_prod]
  simp only [List.map_singleton, List.prod_singleton]

theorem degTr_dnfTropTerm_le {V : Type*} (t : DNFTerm V) :
    degTr (dnfTropTerm t).toPoly ≤ t.length := by
  rw [dnfTropTerm_toPoly_eq_prod]
  induction t with
  | nil => simp [degTr_def]
  | cons l rest ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hX : degTr (X l.negate : TropPoly (Literal V)) ≤ 1 := by
      simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
    have hm := degTr_mul_le (X l.negate : TropPoly (Literal V))
      (rest.map fun l => X l.negate).prod
    omega

theorem degTr_inftyClauseToTrop_le {V : Type*} {Γ : InftyClause V} {k : ℕ}
    (hk : ∀ t ∈ Γ, t.length ≤ k) : degTr (inftyClauseToTrop Γ) ≤ k := by
  induction Γ with
  | nil => simp [inftyClauseToTrop, degTr_def]
  | cons t rest ih =>
    rw [inftyClauseToTrop_cons]
    exact (degTr_add_le _ _).trans
      (max_le ((degTr_dnfTropTerm_le t).trans (hk t List.mem_cons_self))
        (ih (fun u hu => hk u (List.mem_cons_of_mem _ hu))))

private theorem tropPoly_idemp {V : Type*} (p : TropPoly V) : p + p = p := by
  ext m
  rw [trop_coeff_add]
  change min (p.coeff m) (p.coeff m) = p.coeff m
  exact min_self _

private theorem poly_coeffs_one_zero {V : Type*} :
    ∀ m ∈ (0 : TropPoly V).support, (0 : TropPoly V).coeff m = 1 :=
  fun _ h => by simp at h

private theorem poly_coeffs_one_add {V : Type*} {p q : TropPoly V}
    (hp : ∀ m ∈ p.support, p.coeff m = 1) (hq : ∀ m ∈ q.support, q.coeff m = 1) :
    ∀ m ∈ (p + q).support, (p + q).coeff m = 1 := by
  intro m hm
  rw [trop_coeff_add]
  change min (p.coeff m) (q.coeff m) = 1
  rcases le_total (p.coeff m) (q.coeff m) with hle | hle
  · rw [min_eq_left hle]
    have hmp : m ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]; intro h0
      rw [h0] at hle
      have hq0 : q.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
      have hne := MvPolynomial.mem_support_iff.1 hm
      rw [trop_coeff_add, h0, hq0, add_zero] at hne; exact hne rfl
    exact hp m hmp
  · rw [min_eq_right hle]
    have hmq : m ∈ q.support := by
      rw [MvPolynomial.mem_support_iff]; intro h0
      rw [h0] at hle
      have hp0 : p.coeff m = 0 := le_antisymm (MinTropical.le_zero _) hle
      have hne := MvPolynomial.mem_support_iff.1 hm
      rw [trop_coeff_add, hp0, h0, add_zero] at hne; exact hne rfl
    exact hq m hmq

private theorem poly_coeffs_one_mul_monom {V : Type*} {m₀ : V →₀ ℕ} {p : TropPoly V}
    (hp : ∀ m ∈ p.support, p.coeff m = 1) :
    ∀ m ∈ (monomial m₀ (1 : TropVal) * p).support,
      (monomial m₀ (1 : TropVal) * p).coeff m = 1 := by
  intro m hm
  have hne := MvPolynomial.mem_support_iff.1 hm
  rw [MvPolynomial.coeff_monomial_mul'] at hne ⊢
  split_ifs at hne ⊢ with hle
  · rw [one_mul] at hne ⊢
    exact hp (m - m₀) (MvPolynomial.mem_support_iff.2 hne)
  · exact absurd rfl hne

private theorem poly_coeffs_one_monom {V : Type*} (m₀ : V →₀ ℕ) :
    ∀ m ∈ (monomial m₀ (1 : TropVal) : TropPoly V).support,
      (monomial m₀ (1 : TropVal) : TropPoly V).coeff m = 1 := by
  classical
  intro m hm
  have heq : m = m₀ := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
  subst heq
  rw [MvPolynomial.coeff_monomial]; simp

private theorem poly_coeffs_one_one {V : Type*} :
    ∀ m ∈ (1 : TropPoly V).support, (1 : TropPoly V).coeff m = 1 := by
  intro m hm
  have heq : m = 0 := Finset.mem_singleton.1 (by simpa [MvPolynomial.support_one] using hm)
  subst heq
  simp

private theorem poly_coeffs_one_dnfTropTerm {V : Type*} (t : DNFTerm V) :
    ∀ m ∈ (dnfTropTerm t).toPoly.support, (dnfTropTerm t).toPoly.coeff m = 1 := by
  simpa [dnfTropTerm, TropTerm.toPoly_def, ofRat_zero] using poly_coeffs_one_monom (dnfTermMonom t)

private theorem poly_coeffs_one_inftyClause {V : Type*} (Γ : InftyClause V) :
    ∀ m ∈ (inftyClauseToTrop Γ).support, (inftyClauseToTrop Γ).coeff m = 1 := by
  induction Γ with
  | nil => intro m hm; simp [inftyClauseToTrop] at hm
  | cons t rest ih =>
    rw [inftyClauseToTrop_cons]
    exact poly_coeffs_one_add (poly_coeffs_one_dnfTropTerm t) ih

private theorem mem_bool0InftyAxioms_add_le {V : Type*} (l : Literal V) :
    (X l + X l.negate, 1) ∈ bool0InftyAxioms V := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨v, Or.inr (Or.inr (Or.inl (by simp [Std.Sat.Literal.negate, add_comm])))⟩
  · exact ⟨v, Or.inr (Or.inr (Or.inl (by simp [Std.Sat.Literal.negate])))⟩

private theorem mem_bool0InftyAxioms_le_add {V : Type*} (l : Literal V) :
    (1, X l + X l.negate) ∈ bool0InftyAxioms V := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨v, Or.inr (Or.inr (Or.inr (by simp [Std.Sat.Literal.negate, add_comm])))⟩
  · exact ⟨v, Or.inr (Or.inr (Or.inr (by simp [Std.Sat.Literal.negate])))⟩

private theorem mem_bool0InftyAxioms_zero_le_mul {V : Type*} (l : Literal V) :
    (0, X l * X l.negate) ∈ bool0InftyAxioms V := by
  rcases l with ⟨v, b⟩
  cases b
  · exact ⟨v, Or.inr (Or.inl (by simp [Std.Sat.Literal.negate, mul_comm]))⟩
  · exact ⟨v, Or.inr (Or.inl (by simp [Std.Sat.Literal.negate]))⟩

private theorem mppc0_cons {V : Type*} {bDeg : ℕ} {p q : TropPoly V} {ls : List (TropIneq V)}
    (h1 : ∀ m ∈ p.support, p.coeff m = 1) (h2 : ∀ m ∈ q.support, q.coeff m = 1)
    (hd1 : degTr p ≤ bDeg) (hd2 : degTr q ≤ bDeg)
    (hb : MPPC0InftyBounded bDeg ls) : MPPC0InftyBounded bDeg ((p, q) :: ls) := by
  intro J hJ
  rcases List.mem_cons.1 hJ with rfl | hJ'
  · exact ⟨h1, h2, hd1, hd2⟩
  · exact hb J hJ'

private theorem mppc0_zero_le_zero {V : Type*} {S : Set (TropIneq V)} {ls : List (TropIneq V)}
    {bDeg : ℕ} (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls) :
    IsMPPCProof false S ((1, 1) :: ls) ∧ MPPC0InftyBounded bDeg ((1, 1) :: ls) :=
  ⟨hprf.zero_le_zero, mppc0_cons poly_coeffs_one_one poly_coeffs_one_one
    (by simp [degTr_def]) (by simp [degTr_def]) hbd⟩

private theorem mppc0_monom_self {V : Type*} {S : Set (TropIneq V)} {ls : List (TropIneq V)}
    {bDeg : ℕ} (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls)
    (m₀ : V →₀ ℕ) (hd : degTr (monomial m₀ (1 : TropVal) : TropPoly V) ≤ bDeg) :
    ∃ pref : List (TropIneq V),
      IsMPPCProof false S (pref ++ ls) ∧
      (monomial m₀ (1 : TropVal), monomial m₀ (1 : TropVal)) ∈ pref ++ ls ∧
      pref.length ≤ 2 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  let t : TropTerm V := ⟨(0 : ℚ), m₀⟩
  have ht : t.toPoly = monomial m₀ (1 : TropVal) := by simp [t, TropTerm.toPoly_def]
  obtain ⟨hp1, hb1⟩ := mppc0_zero_le_zero hprf hbd
  have hp2 := hp1.mulTerm t List.mem_cons_self
  have heq : (t.toPoly * 1, t.toPoly * 1) = (monomial m₀ 1, monomial m₀ 1) := by simp [ht]
  rw [heq] at hp2
  refine ⟨[(monomial m₀ 1, monomial m₀ 1), (1, 1)], hp2, List.mem_cons_self, by simp, ?_⟩
  exact mppc0_cons (poly_coeffs_one_monom m₀) (poly_coeffs_one_monom m₀) hd hd hb1

private theorem mppc0_lit_lower {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {ls : List (TropIneq (Literal V))} {bDeg : ℕ}
    (hbDeg : 1 ≤ bDeg) (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls)
    (l : Literal V) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      (1, (X l : TropPoly (Literal V))) ∈ pref ++ ls ∧
      pref.length ≤ 6 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  have hX_c : ∀ k : Literal V, ∀ m ∈ (X k : TropPoly (Literal V)).support,
      (X k : TropPoly (Literal V)).coeff m = 1 := fun k => by
    simpa [MvPolynomial.X] using poly_coeffs_one_monom (Finsupp.single k 1)
  have hX_d : ∀ k : Literal V, degTr (X k : TropPoly (Literal V)) ≤ bDeg := fun k => by
    have : degTr (X k : TropPoly (Literal V)) ≤ 1 := by
      simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
    omega
  have hp1 := hprf.ax (hbool (mem_bool0InftyAxioms_le_add l))
  have hb1 : MPPC0InftyBounded bDeg ((1, X l + X l.negate) :: ls) :=
    mppc0_cons poly_coeffs_one_one (poly_coeffs_one_add (hX_c l) (hX_c l.negate))
      (by simp [degTr_def]) ((degTr_add_le _ _).trans (max_le (hX_d l) (hX_d l.negate))) hbd
  obtain ⟨pref2, hp2, hm2, hl2, hb2⟩ := mppc0_monom_self hp1 hb1 (Finsupp.single l 1) (hX_d l)
  have hp3 := hp2.weak (X l.negate)
  have hb3 := mppc0_cons (hX_c l.negate) poly_coeffs_one_zero (hX_d l.negate)
    (by simp [degTr_def]) hb2
  have hp4 := hp3.add (List.mem_cons_of_mem _ hm2) List.mem_cons_self
  have heq4 : (monomial (Finsupp.single l 1) (1 : TropVal) + X l.negate,
      monomial (Finsupp.single l 1) (1 : TropVal) + 0) = (X l + X l.negate, X l) := by
    simp [MvPolynomial.X]
  rw [heq4] at hp4
  have hb4 := mppc0_cons (poly_coeffs_one_add (hX_c l) (hX_c l.negate)) (hX_c l)
    ((degTr_add_le _ _).trans (max_le (hX_d l) (hX_d l.negate))) (hX_d l) hb3
  have hm_ax : (1, X l + X l.negate) ∈ (X l + X l.negate, X l) :: (X l.negate, 0) ::
      (pref2 ++ (1, X l + X l.negate) :: ls) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  have hp5 := hp4.trans hm_ax List.mem_cons_self
  have hb5 := mppc0_cons poly_coeffs_one_one (hX_c l) (by simp [degTr_def]) (hX_d l) hb4
  refine ⟨[(1, X l), (X l + X l.negate, X l), (X l.negate, 0)] ++ pref2 ++ [(1, X l + X l.negate)],
    by simpa [List.append_assoc] using hp5, List.mem_cons_self, ?_,
    by simpa [List.append_assoc] using hb5⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem mppc0_lit_sq {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {ls : List (TropIneq (Literal V))} {bDeg : ℕ}
    (hbDeg : 2 ≤ bDeg) (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls)
    (l : Literal V) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      ((X l : TropPoly (Literal V)) * X l, (X l : TropPoly (Literal V))) ∈ pref ++ ls ∧
      pref.length ≤ 8 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  have hX_c : ∀ k : Literal V, ∀ m ∈ (X k : TropPoly (Literal V)).support,
      (X k : TropPoly (Literal V)).coeff m = 1 := fun k => by
    simpa [MvPolynomial.X] using poly_coeffs_one_monom (Finsupp.single k 1)
  have hX_d : ∀ k : Literal V, degTr (X k : TropPoly (Literal V)) ≤ 1 := fun k => by
    simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
  have hXX_eq : (X l : TropPoly (Literal V)) * X l = monomial (Finsupp.single l 2) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  have hXX_c : ∀ m ∈ ((X l : TropPoly (Literal V)) * X l).support,
      ((X l : TropPoly (Literal V)) * X l).coeff m = 1 := by
    rw [hXX_eq]; exact poly_coeffs_one_monom _
  have hXX_d : degTr ((X l : TropPoly (Literal V)) * X l) ≤ bDeg :=
    (degTr_mul_le _ _).trans (by have := hX_d l; omega)
  have hXn_eq : (X l : TropPoly (Literal V)) * X l.negate =
      monomial (Finsupp.single l 1 + Finsupp.single l.negate 1) 1 := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hXn_c : ∀ m ∈ ((X l : TropPoly (Literal V)) * X l.negate).support,
      ((X l : TropPoly (Literal V)) * X l.negate).coeff m = 1 := by
    rw [hXn_eq]; exact poly_coeffs_one_monom _
  have hXn_d : degTr ((X l : TropPoly (Literal V)) * X l.negate) ≤ bDeg :=
    (degTr_mul_le _ _).trans (by have := hX_d l; have := hX_d l.negate; omega)
  have hp1 := hprf.ax (hbool (mem_bool0InftyAxioms_zero_le_mul l))
  have hb1 := mppc0_cons poly_coeffs_one_zero hXn_c (by simp [degTr_def]) hXn_d hbd
  obtain ⟨pref2, hp2, hm2, hl2, hb2⟩ := mppc0_monom_self hp1 hb1 (Finsupp.single l 2)
    (by rwa [← hXX_eq])
  rw [← hXX_eq] at hm2
  have hp3 := hp2.add hm2 (List.mem_append_right _ List.mem_cons_self)
  have heq3 : ((X l * X l + 0, X l * X l + X l * X l.negate) : TropIneq (Literal V)) =
      (X l * X l, X l * X l + X l * X l.negate) := by simp
  rw [heq3] at hp3
  have hb3 := mppc0_cons hXX_c (poly_coeffs_one_add hXX_c hXn_c) hXX_d
    ((degTr_add_le _ _).trans (max_le hXX_d hXn_d)) hb2
  have hp4 := hp3.ax (hbool (mem_bool0InftyAxioms_add_le l))
  have hb4 := mppc0_cons (poly_coeffs_one_add (hX_c l) (hX_c l.negate)) poly_coeffs_one_one
    ((degTr_add_le _ _).trans
      (max_le ((hX_d l).trans (by omega)) ((hX_d l.negate).trans (by omega))))
    (by simp [degTr_def]) hb3
  let tl : TropTerm (Literal V) := TropTerm.var l
  have hp5 := hp4.mulTerm tl List.mem_cons_self
  have heq5 : (tl.toPoly * (X l + X l.negate), tl.toPoly * 1) =
      (X l * X l + X l * X l.negate, X l) := by
    simp [tl, TropTerm.toPoly_var, mul_add]
  rw [heq5] at hp5
  have hb5 := mppc0_cons (poly_coeffs_one_add hXX_c hXn_c) (hX_c l)
    ((degTr_add_le _ _).trans (max_le hXX_d hXn_d)) ((hX_d l).trans (by omega)) hb4
  have hp6 := hp5.trans (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    List.mem_cons_self
  have hb6 := mppc0_cons hXX_c (hX_c l) hXX_d ((hX_d l).trans (by omega)) hb5
  refine ⟨[(X l * X l, X l), (X l * X l + X l * X l.negate, X l), (X l + X l.negate, 1),
      (X l * X l, X l * X l + X l * X l.negate)] ++ pref2 ++ [(0, X l * X l.negate)],
    by simpa [List.append_assoc] using hp6, List.mem_cons_self, ?_,
    by simpa [List.append_assoc] using hb6⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

private theorem mppc0_term_lower {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {bDeg : ℕ} (hbDeg : 1 ≤ bDeg) (t : DNFTerm V)
    (ht_len : t.length ≤ bDeg) {ls : List (TropIneq (Literal V))}
    (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      (1, (dnfTropTerm t).toPoly) ∈ pref ++ ls ∧
      pref.length ≤ 8 * t.length + 1 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  induction t generalizing ls with
  | nil =>
    obtain ⟨hp1, hb1⟩ := mppc0_zero_le_zero hprf hbd
    have h1 : (dnfTropTerm ([] : DNFTerm V)).toPoly = 1 := by
      rw [dnfTropTerm_toPoly_eq_prod]; simp
    rw [h1]
    exact ⟨[(1, 1)], hp1, List.mem_cons_self, by simp, hb1⟩
  | cons l rest ih =>
    have hrest_len : rest.length ≤ bDeg := by simp at ht_len; omega
    obtain ⟨pref1, hp1, hm1, hl1, hb1⟩ := ih hrest_len hprf hbd
    obtain ⟨pref2, hp2, hm2, hl2, hb2⟩ := mppc0_lit_lower hbool hbDeg hp1 hb1 l.negate
    have hp3 := hp2.mulTerm (dnfTropTerm rest) hm2
    have heq3 : ((dnfTropTerm rest).toPoly * 1, (dnfTropTerm rest).toPoly * X l.negate) =
        ((dnfTropTerm rest).toPoly, (dnfTropTerm (l :: rest)).toPoly) := by
      refine Prod.ext (mul_one _) ?_
      dsimp only
      rw [dnfTropTerm_toPoly_eq_prod (l :: rest), List.map_cons, List.prod_cons,
        ← dnfTropTerm_toPoly_eq_prod, mul_comm]
    rw [heq3] at hp3
    have hb3 := mppc0_cons (poly_coeffs_one_dnfTropTerm rest)
      (poly_coeffs_one_dnfTropTerm (l :: rest))
      ((degTr_dnfTropTerm_le rest).trans hrest_len)
      ((degTr_dnfTropTerm_le (l :: rest)).trans ht_len) hb2
    have hp4 := hp3.trans (List.mem_cons_of_mem _ (List.mem_append_right _ hm1)) List.mem_cons_self
    have hb4 := mppc0_cons poly_coeffs_one_one (poly_coeffs_one_dnfTropTerm (l :: rest))
      (by simp [degTr_def]) ((degTr_dnfTropTerm_le (l :: rest)).trans ht_len) hb3
    refine ⟨[(1, (dnfTropTerm (l :: rest)).toPoly),
        ((dnfTropTerm rest).toPoly, (dnfTropTerm (l :: rest)).toPoly)] ++ pref2 ++ pref1,
      by simpa [List.append_assoc] using hp4, List.mem_cons_self, ?_,
      by simpa [List.append_assoc] using hb4⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem mppc0_term_sq {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {bDeg : ℕ} (hbDeg : 2 ≤ bDeg) (t : DNFTerm V)
    (ht_len : 2 * t.length ≤ bDeg) {ls : List (TropIneq (Literal V))}
    (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      ((dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly, (dnfTropTerm t).toPoly) ∈ pref ++ ls ∧
      pref.length ≤ 11 * t.length + 1 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  induction t generalizing ls with
  | nil =>
    obtain ⟨hp1, hb1⟩ := mppc0_zero_le_zero hprf hbd
    have h1 : (dnfTropTerm ([] : DNFTerm V)).toPoly = 1 := by
      rw [dnfTropTerm_toPoly_eq_prod]; simp
    rw [h1, mul_one]
    exact ⟨[(1, 1)], hp1, List.mem_cons_self, by simp, hb1⟩
  | cons l rest ih =>
    have hrest_len : 2 * rest.length ≤ bDeg := by simp at ht_len; omega
    obtain ⟨pref1, hp1, hm1, hl1, hb1⟩ := ih hrest_len hprf hbd
    obtain ⟨pref2, hp2, hm2, hl2, hb2⟩ := mppc0_lit_sq hbool hbDeg hp1 hb1 l.negate
    let tXX : TropTerm (Literal V) := ⟨(0 : ℚ), Finsupp.single l.negate 2⟩
    have htXX : tXX.toPoly = (X l.negate : TropPoly (Literal V)) * X l.negate := by
      rw [TropTerm.toPoly_def, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        ← Finsupp.single_add]
      rfl
    have hcons_eq :
        (dnfTropTerm (l :: rest)).toPoly = X l.negate * (dnfTropTerm rest).toPoly := by
      rw [dnfTropTerm_toPoly_eq_prod, List.map_cons, List.prod_cons, ← dnfTropTerm_toPoly_eq_prod]
    have hp3 := hp2.mulTerm tXX (List.mem_append_right _ hm1)
    have heq3 : (tXX.toPoly * ((dnfTropTerm rest).toPoly * (dnfTropTerm rest).toPoly),
        tXX.toPoly * (dnfTropTerm rest).toPoly) =
        ((dnfTropTerm (l :: rest)).toPoly * (dnfTropTerm (l :: rest)).toPoly,
         (X l.negate * X l.negate) * (dnfTropTerm rest).toPoly) := by
      rw [htXX, hcons_eq]; exact Prod.ext (by ring) rfl
    rw [heq3] at hp3
    have hmul_c1 :
        ∀ m ∈ ((dnfTropTerm (l :: rest)).toPoly * (dnfTropTerm (l :: rest)).toPoly).support,
        ((dnfTropTerm (l :: rest)).toPoly * (dnfTropTerm (l :: rest)).toPoly).coeff m = 1 := by
      rw [← dnfTropTerm_toPoly_append]; exact poly_coeffs_one_dnfTropTerm _
    have hmul_c2 : ∀ m ∈ (((X l.negate : TropPoly (Literal V)) * X l.negate) *
        (dnfTropTerm rest).toPoly).support,
        (((X l.negate : TropPoly (Literal V)) * X l.negate) *
        (dnfTropTerm rest).toPoly).coeff m = 1 := by
      have he : ((X l.negate : TropPoly (Literal V)) * X l.negate) * (dnfTropTerm rest).toPoly =
          (dnfTropTerm (l :: l :: rest)).toPoly := by
        simp [dnfTropTerm_toPoly_eq_prod, mul_assoc]
      rw [he]; exact poly_coeffs_one_dnfTropTerm _
    have hd_sq : degTr ((dnfTropTerm (l :: rest)).toPoly * (dnfTropTerm (l :: rest)).toPoly) ≤
      bDeg :=
      (degTr_mul_le _ _).trans (by
        have := degTr_dnfTropTerm_le (l :: rest); simp at this ht_len; omega)
    have hd_mid : degTr (((X l.negate : TropPoly (Literal V)) * X l.negate) *
        (dnfTropTerm rest).toPoly) ≤ bDeg :=
      (degTr_mul_le _ _).trans (by
        have hX : degTr (X l.negate : TropPoly (Literal V)) ≤ 1 := by
          simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
        have hXX := (degTr_mul_le (X l.negate : TropPoly (Literal V)) (X l.negate)).trans
          (Nat.add_le_add hX hX)
        have hR := degTr_dnfTropTerm_le rest
        simp at ht_len; omega)
    have hb3 := mppc0_cons hmul_c1 hmul_c2 hd_sq hd_mid hb2
    have hp4 := hp3.mulTerm (dnfTropTerm rest) (List.mem_cons_of_mem _ hm2)
    have heq4 : ((dnfTropTerm rest).toPoly * (X l.negate * X l.negate),
        (dnfTropTerm rest).toPoly * X l.negate) =
        ((X l.negate * X l.negate) * (dnfTropTerm rest).toPoly,
         (dnfTropTerm (l :: rest)).toPoly) := by
      rw [hcons_eq]; exact Prod.ext (mul_comm _ _) (mul_comm _ _)
    rw [heq4] at hp4
    have hb4 := mppc0_cons hmul_c2 (poly_coeffs_one_dnfTropTerm (l :: rest)) hd_mid
      ((degTr_dnfTropTerm_le (l :: rest)).trans (by simp at ht_len ⊢; omega)) hb3
    have hp5 := hp4.trans (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have hb5 := mppc0_cons hmul_c1 (poly_coeffs_one_dnfTropTerm (l :: rest)) hd_sq
      ((degTr_dnfTropTerm_le (l :: rest)).trans (by simp at ht_len ⊢; omega)) hb4
    refine ⟨[((dnfTropTerm (l :: rest)).toPoly * (dnfTropTerm (l :: rest)).toPoly,
          (dnfTropTerm (l :: rest)).toPoly),
        ((X l.negate * X l.negate) * (dnfTropTerm rest).toPoly,
          (dnfTropTerm (l :: rest)).toPoly),
        ((dnfTropTerm (l :: rest)).toPoly * (dnfTropTerm (l :: rest)).toPoly,
          (X l.negate * X l.negate) * (dnfTropTerm rest).toPoly)] ++ pref2 ++ pref1,
      by simpa [List.append_assoc] using hp5, List.mem_cons_self, ?_,
      by simpa [List.append_assoc] using hb5⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem mppc0_lit_le_term {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {bDeg : ℕ} (hbDeg : 1 ≤ bDeg) (l : Literal V)
    (t : DNFTerm V) (hl : l ∈ t) (ht_len : t.length ≤ bDeg)
    {ls : List (TropIneq (Literal V))} (hprf : IsMPPCProof false S ls)
    (hbd : MPPC0InftyBounded bDeg ls) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      ((X l.negate : TropPoly (Literal V)), (dnfTropTerm t).toPoly) ∈ pref ++ ls ∧
      pref.length ≤ 8 * t.length + 2 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hl
  have hlen12 : (t₁ ++ t₂).length ≤ bDeg := by simp at ht_len ⊢; omega
  obtain ⟨pref1, hp1, hm1, hl1, hb1⟩ := mppc0_term_lower hbool hbDeg (t₁ ++ t₂) hlen12 hprf hbd
  have hp2 := hp1.mulTerm (TropTerm.var l.negate) hm1
  have heq2 : ((TropTerm.var l.negate).toPoly * 1,
      (TropTerm.var l.negate).toPoly * (dnfTropTerm (t₁ ++ t₂)).toPoly) =
      (X l.negate, (dnfTropTerm (t₁ ++ l :: t₂)).toPoly) := by
    simp only [TropTerm.toPoly_var, mul_one, dnfTropTerm_toPoly_eq_prod, List.map_append,
      List.map_cons, List.prod_append, List.prod_cons]
    exact Prod.ext rfl (by ring)
  rw [heq2] at hp2
  have hX_c : ∀ m ∈ (X l.negate : TropPoly (Literal V)).support,
      (X l.negate : TropPoly (Literal V)).coeff m = 1 := by
    simpa [MvPolynomial.X] using poly_coeffs_one_monom (Finsupp.single l.negate 1)
  have hX_d : degTr (X l.negate : TropPoly (Literal V)) ≤ bDeg := by
    have : degTr (X l.negate : TropPoly (Literal V)) ≤ 1 := by
      simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
    omega
  have hb2 := mppc0_cons hX_c (poly_coeffs_one_dnfTropTerm _) hX_d
    ((degTr_dnfTropTerm_le _).trans ht_len) hb1
  refine ⟨[(X l.negate, (dnfTropTerm (t₁ ++ l :: t₂)).toPoly)] ++ pref1,
    hp2, List.mem_cons_self, ?_, hb2⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hl1 ⊢
  omega

private theorem mppc0_term_sub {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {bDeg : ℕ} (hbDeg : 2 ≤ bDeg)
    (t' t : DNFTerm V) (hsub : ∀ l ∈ t', l ∈ t)
    (ht'_len : t'.length + t.length ≤ bDeg) (ht2_len : 2 * t.length ≤ bDeg)
    {ls : List (TropIneq (Literal V))} (hprf : IsMPPCProof false S ls)
    (hbd : MPPC0InftyBounded bDeg ls) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      ((dnfTropTerm t').toPoly, (dnfTropTerm t).toPoly) ∈ pref ++ ls ∧
      pref.length ≤ (t'.length + 1) * (19 * t.length + 8) ∧
        MPPC0InftyBounded bDeg (pref ++ ls) := by
  induction t' generalizing ls with
  | nil =>
    obtain ⟨pref1, hp1, hm1, hl1, hb1⟩ := mppc0_term_lower hbool (by omega) t (by omega) hprf hbd
    have h1 : (dnfTropTerm ([] : DNFTerm V)).toPoly = 1 := by
      rw [dnfTropTerm_toPoly_eq_prod]; simp
    rw [h1]
    exact ⟨pref1, hp1, hm1, hl1.trans (by simp; omega), hb1⟩
  | cons l rest' ih =>
    have hrest_sub : ∀ k ∈ rest', k ∈ t := fun k hk => hsub k (List.mem_cons_of_mem _ hk)
    obtain ⟨pref1, hp1, hm1, hl1, hb1⟩ := ih hrest_sub (by simp at ht'_len; omega) hprf hbd
    obtain ⟨pref2, hp2, hm2, hl2, hb2⟩ := mppc0_lit_le_term hbool (by omega) l t
      (hsub l List.mem_cons_self) (by omega) hp1 hb1
    obtain ⟨pref3, hp3, hm3, hl3, hb3⟩ := mppc0_term_sq hbool hbDeg t ht2_len hp2 hb2
    have hp4 := hp3.mulTerm (dnfTropTerm rest') (List.mem_append_right _ hm2)
    have hcons_eq : (dnfTropTerm (l :: rest')).toPoly =
        (dnfTropTerm rest').toPoly * X l.negate := by
      rw [dnfTropTerm_toPoly_eq_prod, List.map_cons, List.prod_cons, ← dnfTropTerm_toPoly_eq_prod,
        mul_comm]
    rw [← hcons_eq] at hp4
    have hrt_c : ∀ m ∈ ((dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly).support,
        ((dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly).coeff m = 1 := by
      rw [← dnfTropTerm_toPoly_append]; exact poly_coeffs_one_dnfTropTerm _
    have hrt_d : degTr ((dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly) ≤ bDeg :=
      (degTr_mul_le _ _).trans (by
        have := degTr_dnfTropTerm_le rest'; have := degTr_dnfTropTerm_le t
        simp at ht'_len; omega)
    have hb4 := mppc0_cons (poly_coeffs_one_dnfTropTerm (l :: rest')) hrt_c
      ((degTr_dnfTropTerm_le (l :: rest')).trans (by omega)) hrt_d hb3
    have hm1' : ((dnfTropTerm rest').toPoly, (dnfTropTerm t).toPoly) ∈
        ((dnfTropTerm (l :: rest')).toPoly, (dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly) ::
        (pref3 ++ (pref2 ++ (pref1 ++ ls))) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hm1))
    have hp5 := hp4.mulTerm (dnfTropTerm t) hm1'
    have heq5 : ((dnfTropTerm t).toPoly * (dnfTropTerm rest').toPoly,
        (dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly) =
        ((dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly,
         (dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly) := Prod.ext (mul_comm _ _) rfl
    rw [heq5] at hp5
    have htt_c : ∀ m ∈ ((dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly).support,
        ((dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly).coeff m = 1 := by
      rw [← dnfTropTerm_toPoly_append]; exact poly_coeffs_one_dnfTropTerm _
    have htt_d : degTr ((dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly) ≤ bDeg :=
      (degTr_mul_le _ _).trans (by have := degTr_dnfTropTerm_le t; omega)
    have hb5 := mppc0_cons hrt_c htt_c hrt_d htt_d hb4
    have hp6 := hp5.trans (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    have hb6 := mppc0_cons (poly_coeffs_one_dnfTropTerm (l :: rest')) htt_c
      ((degTr_dnfTropTerm_le (l :: rest')).trans (by omega)) htt_d hb5
    have hm3' : ((dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly, (dnfTropTerm t).toPoly) ∈
        ((dnfTropTerm (l :: rest')).toPoly, (dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly) ::
        ((dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly,
          (dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly) ::
        ((dnfTropTerm (l :: rest')).toPoly, (dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly) ::
        (pref3 ++ (pref2 ++ (pref1 ++ ls))) :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm3))
    have hp7 := hp6.trans List.mem_cons_self hm3'
    have hb7 := mppc0_cons (poly_coeffs_one_dnfTropTerm (l :: rest'))
      (poly_coeffs_one_dnfTropTerm t)
      ((degTr_dnfTropTerm_le (l :: rest')).trans (by omega))
      ((degTr_dnfTropTerm_le t).trans (by omega)) hb6
    refine ⟨[((dnfTropTerm (l :: rest')).toPoly, (dnfTropTerm t).toPoly),
        ((dnfTropTerm (l :: rest')).toPoly, (dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly),
        ((dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly,
          (dnfTropTerm t).toPoly * (dnfTropTerm t).toPoly),
        ((dnfTropTerm (l :: rest')).toPoly, (dnfTropTerm rest').toPoly * (dnfTropTerm t).toPoly)] ++
        pref3 ++ pref2 ++ pref1,
      by simpa [List.append_assoc] using hp7, List.mem_cons_self, ?_,
      by simpa [List.append_assoc] using hb7⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [Nat.succ_mul]
    omega

private theorem mppc0_clause_self {V : Type*} {S : Set (TropIneq (Literal V))} {bDeg : ℕ}
    (Γ : InftyClause V) (hΓ : ∀ t ∈ Γ, t.length ≤ bDeg) {ls : List (TropIneq (Literal V))}
    (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      (inftyClauseToTrop Γ, inftyClauseToTrop Γ) ∈ pref ++ ls ∧
      pref.length ≤ 3 * Γ.length + 1 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  induction Γ generalizing ls with
  | nil =>
    have hp1 := hprf.weak (0 : TropPoly (Literal V))
    have hb1 := mppc0_cons poly_coeffs_one_zero poly_coeffs_one_zero
      (by simp [degTr_def]) (by simp [degTr_def]) hbd
    exact ⟨[(0, 0)], hp1, by simp [inftyClauseToTrop], by simp, hb1⟩
  | cons t rest ih =>
    obtain ⟨pref1, hp1, hm1, hl1, hb1⟩ :=
      ih (fun u hu => hΓ u (List.mem_cons_of_mem _ hu)) hprf hbd
    have hdt : degTr (monomial (dnfTermMonom t) (1 : TropVal) : TropPoly (Literal V)) ≤ bDeg := by
      have h := (degTr_dnfTropTerm_le t).trans (hΓ t List.mem_cons_self)
      simpa [dnfTropTerm, TropTerm.toPoly_def, ofRat_zero] using h
    obtain ⟨pref2, hp2, hm2, hl2, hb2⟩ := mppc0_monom_self hp1 hb1 (dnfTermMonom t) hdt
    have ht_eq : (monomial (dnfTermMonom t) (1 : TropVal) : TropPoly (Literal V)) =
        (dnfTropTerm t).toPoly := by simp [dnfTropTerm, TropTerm.toPoly_def]
    rw [ht_eq] at hm2
    have hp3 := hp2.add hm2 (List.mem_append_right _ hm1)
    have hb3 := mppc0_cons (poly_coeffs_one_inftyClause (t :: rest))
      (poly_coeffs_one_inftyClause (t :: rest))
      (degTr_inftyClauseToTrop_le hΓ) (degTr_inftyClauseToTrop_le hΓ) hb2
    refine ⟨[(inftyClauseToTrop (t :: rest), inftyClauseToTrop (t :: rest))] ++ pref2 ++ pref1,
      by simpa [List.append_assoc, inftyClauseToTrop_cons] using hp3,
      List.mem_cons_self, ?_, by simpa [List.append_assoc] using hb3⟩
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem mppc0_clause_mul_lower {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {bDeg : ℕ} (hbDeg : 1 ≤ bDeg) (t : DNFTerm V)
    (Γ : InftyClause V) (ht_len : t.length ≤ bDeg)
    (hΓ : ∀ u ∈ Γ, u.length + t.length ≤ bDeg) {ls : List (TropIneq (Literal V))}
    (hprf : IsMPPCProof false S ls) (hbd : MPPC0InftyBounded bDeg ls) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      (inftyClauseToTrop Γ, (dnfTropTerm t).toPoly * inftyClauseToTrop Γ) ∈ pref ++ ls ∧
      pref.length ≤ 8 * t.length + 2 * Γ.length + 2 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  obtain ⟨pref0, hp0, hm0, hl0, hb0⟩ := mppc0_term_lower hbool hbDeg t ht_len hprf hbd
  have hloop : ∀ (Δ : InftyClause V) (hΔ : ∀ u ∈ Δ, u.length + t.length ≤ bDeg)
      (cur : List (TropIneq (Literal V))),
      IsMPPCProof false S cur → MPPC0InftyBounded bDeg cur →
      (1, (dnfTropTerm t).toPoly) ∈ cur →
      ∃ ext : List (TropIneq (Literal V)),
        IsMPPCProof false S (ext ++ cur) ∧
        (inftyClauseToTrop Δ, (dnfTropTerm t).toPoly * inftyClauseToTrop Δ) ∈ ext ++ cur ∧
        ext.length ≤ 2 * Δ.length + 1 ∧ MPPC0InftyBounded bDeg (ext ++ cur) := by
    intro Δ
    induction Δ with
    | nil =>
      intro _ cur hpc hbc _
      have hp1 := hpc.weak (0 : TropPoly (Literal V))
      have hb1 := mppc0_cons poly_coeffs_one_zero poly_coeffs_one_zero
        (by simp [degTr_def]) (by simp [degTr_def]) hbc
      exact ⟨[(0, 0)], hp1, by simp [inftyClauseToTrop], by simp, hb1⟩
    | cons u rest ih =>
      intro hΔ cur hpc hbc hm_t
      obtain ⟨ext1, hp1, hm1, hl1, hb1⟩ :=
        ih (fun v hv => hΔ v (List.mem_cons_of_mem _ hv)) cur hpc hbc hm_t
      have hp2 := hp1.mulTerm (dnfTropTerm u) (List.mem_append_right _ hm_t)
      have heq2 : ((dnfTropTerm u).toPoly * 1, (dnfTropTerm u).toPoly * (dnfTropTerm t).toPoly) =
          ((dnfTropTerm u).toPoly, (dnfTropTerm t).toPoly * (dnfTropTerm u).toPoly) :=
        Prod.ext (mul_one _) (mul_comm _ _)
      rw [heq2] at hp2
      have htu_c : ∀ m ∈ ((dnfTropTerm t).toPoly * (dnfTropTerm u).toPoly).support,
          ((dnfTropTerm t).toPoly * (dnfTropTerm u).toPoly).coeff m = 1 := by
        rw [← dnfTropTerm_toPoly_append]; exact poly_coeffs_one_dnfTropTerm _
      have htu_d : degTr ((dnfTropTerm t).toPoly * (dnfTropTerm u).toPoly) ≤ bDeg :=
        (degTr_mul_le _ _).trans (by
          have := degTr_dnfTropTerm_le t; have := degTr_dnfTropTerm_le u
          have := hΔ u List.mem_cons_self; omega)
      have hb2 := mppc0_cons (poly_coeffs_one_dnfTropTerm u) htu_c
        ((degTr_dnfTropTerm_le u).trans (by have := hΔ u List.mem_cons_self; omega)) htu_d hb1
      have hp3 := hp2.add List.mem_cons_self (List.mem_cons_of_mem _ hm1)
      have heq3 : ((dnfTropTerm u).toPoly + inftyClauseToTrop rest,
          (dnfTropTerm t).toPoly * (dnfTropTerm u).toPoly +
          (dnfTropTerm t).toPoly * inftyClauseToTrop rest) =
          (inftyClauseToTrop (u :: rest),
           (dnfTropTerm t).toPoly * inftyClauseToTrop (u :: rest)) := by
        rw [inftyClauseToTrop_cons, mul_add]
      rw [heq3] at hp3
      have hmul_rest_c : ∀ m ∈ ((dnfTropTerm t).toPoly * inftyClauseToTrop rest).support,
          ((dnfTropTerm t).toPoly * inftyClauseToTrop rest).coeff m = 1 := by
        simpa [dnfTropTerm, TropTerm.toPoly_def, ofRat_zero] using
          poly_coeffs_one_mul_monom (m₀ := dnfTermMonom t) (poly_coeffs_one_inftyClause rest)
      have hmul_all_c : ∀ m ∈ ((dnfTropTerm t).toPoly * inftyClauseToTrop (u :: rest)).support,
          ((dnfTropTerm t).toPoly * inftyClauseToTrop (u :: rest)).coeff m = 1 := by
        rw [inftyClauseToTrop_cons, mul_add]; exact poly_coeffs_one_add htu_c hmul_rest_c
      have hmul_all_d : degTr ((dnfTropTerm t).toPoly * inftyClauseToTrop (u :: rest)) ≤ bDeg := by
        rw [inftyClauseToTrop_cons, mul_add]
        refine (degTr_add_le _ _).trans (max_le htu_d ?_)
        have h_rd := (hb1 _ hm1).2.2.2
        exact h_rd
      have hb3 := mppc0_cons (poly_coeffs_one_inftyClause (u :: rest)) hmul_all_c
        (degTr_inftyClauseToTrop_le (fun v hv => by have := hΔ v hv; omega)) hmul_all_d hb2
      refine ⟨[(inftyClauseToTrop (u :: rest),
        (dnfTropTerm t).toPoly * inftyClauseToTrop (u :: rest)),
          ((dnfTropTerm u).toPoly, (dnfTropTerm t).toPoly * (dnfTropTerm u).toPoly)] ++ ext1,
        by simpa [List.append_assoc] using hp3, List.mem_cons_self, ?_,
        by simpa [List.append_assoc] using hb3⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  obtain ⟨ext, hp1, hm1, hl1, hb1⟩ := hloop Γ hΓ (pref0 ++ ls) hp0 hb0 hm0
  refine ⟨ext ++ pref0, by simpa [List.append_assoc] using hp1,
    by simpa [List.append_assoc] using hm1, ?_, by simpa [List.append_assoc] using hb1⟩
  simp only [List.length_append]; omega

private theorem mppc0_zero_le_term_mul_lit {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {bDeg : ℕ} (hbDeg : 2 ≤ bDeg) (l : Literal V)
    (t : DNFTerm V) (hl : l ∈ t) (ht_len : t.length + 1 ≤ bDeg)
    {ls : List (TropIneq (Literal V))} (hprf : IsMPPCProof false S ls)
    (hbd : MPPC0InftyBounded bDeg ls) :
    ∃ pref : List (TropIneq (Literal V)),
      IsMPPCProof false S (pref ++ ls) ∧
      (0, (dnfTropTerm t).toPoly * X l) ∈ pref ++ ls ∧
      pref.length ≤ 8 * t.length + 4 ∧ MPPC0InftyBounded bDeg (pref ++ ls) := by
  obtain ⟨t₁, t₂, rfl⟩ := List.append_of_mem hl
  obtain ⟨pref1, hp1, hm1, hl1, hb1⟩ :=
    mppc0_term_lower hbool (by omega) (t₁ ++ t₂) (by simp at ht_len ⊢; omega) hprf hbd
  let tln : TropTerm (Literal V) := ⟨(0 : ℚ), Finsupp.single l 1 + Finsupp.single l.negate 1⟩
  have htln : tln.toPoly = (X l : TropPoly (Literal V)) * X l.negate := by
    simp [tln, TropTerm.toPoly_def, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hp2 := hp1.mulTerm tln hm1
  have heq2 : (tln.toPoly * 1, tln.toPoly * (dnfTropTerm (t₁ ++ t₂)).toPoly) =
      (X l * X l.negate, (dnfTropTerm (t₁ ++ l :: t₂)).toPoly * X l) := by
    rw [htln, mul_one, dnfTropTerm_toPoly_eq_prod, dnfTropTerm_toPoly_eq_prod]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    exact Prod.ext rfl (by ring)
  rw [heq2] at hp2
  have hXn_c : ∀ m ∈ ((X l : TropPoly (Literal V)) * X l.negate).support,
      ((X l : TropPoly (Literal V)) * X l.negate).coeff m = 1 := by
    rw [← htln]; simpa [tln, TropTerm.toPoly_def, ofRat_zero] using poly_coeffs_one_monom _
  have hXn_d : degTr ((X l : TropPoly (Literal V)) * X l.negate) ≤ bDeg := by
    have h1 : degTr (X l : TropPoly (Literal V)) ≤ 1 := by
      simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
    have h2 : degTr (X l.negate : TropPoly (Literal V)) ≤ 1 := by
      simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
    exact (degTr_mul_le _ _).trans (by omega)
  have htX_c : ∀ m ∈ ((dnfTropTerm (t₁ ++ l :: t₂)).toPoly * X l).support,
      ((dnfTropTerm (t₁ ++ l :: t₂)).toPoly * X l).coeff m = 1 := by
    have h := poly_coeffs_one_dnfTropTerm ((t₁ ++ l :: t₂) ++ [l.negate])
    have he : (dnfTropTerm ((t₁ ++ l :: t₂) ++ [l.negate])).toPoly =
        (dnfTropTerm (t₁ ++ l :: t₂)).toPoly * X l := by
      rw [dnfTropTerm_toPoly_append, dnfTropTerm_toPoly_eq_prod [l.negate]]
      simp
    rwa [← he]
  have htX_d : degTr ((dnfTropTerm (t₁ ++ l :: t₂)).toPoly * X l) ≤ bDeg :=
    (degTr_mul_le _ _).trans (by
      have h1 := degTr_dnfTropTerm_le (t₁ ++ l :: t₂)
      have h2 : degTr (X l : TropPoly (Literal V)) ≤ 1 := by
        simp [degTr_def, MvPolynomial.X, MvPolynomial.totalDegree_monomial]
      omega)
  have hb2 := mppc0_cons hXn_c htX_c hXn_d htX_d hb1
  have hp3 := hp2.ax (hbool (mem_bool0InftyAxioms_zero_le_mul l))
  have hb3 := mppc0_cons poly_coeffs_one_zero hXn_c (by simp [degTr_def]) hXn_d hb2
  have hp4 := hp3.trans List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb4 := mppc0_cons poly_coeffs_one_zero htX_c (by simp [degTr_def]) htX_d hb3
  refine ⟨[(0, (dnfTropTerm (t₁ ++ l :: t₂)).toPoly * X l), (0, X l * X l.negate),
      (X l * X l.negate, (dnfTropTerm (t₁ ++ l :: t₂)).toPoly * X l)] ++ pref1,
    hp4, List.mem_cons_self, ?_, hb4⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hl1 ⊢
  omega

private theorem weaken_sum_build {V : Type*} {S : Set (TropIneq (Literal V))}
    (hbool : bool0InftyAxioms V ⊆ S) {bDeg bTm : ℕ} (hbDeg2 : 2 ≤ bDeg) (hbTm : 2 * bTm ≤ bDeg)
    (concl : InftyClause V) (hconcl_tm : ∀ t ∈ concl, t.length ≤ bTm)
    (ps : InftyClause V) (hps_len : ∀ t ∈ ps, t.length ≤ bTm)
    (hps_sub : ∀ t ∈ ps, ∃ t' ∈ concl, ∀ l ∈ t', l ∈ t)
    (cur : List (TropIneq (Literal V)))
    (hpc : IsMPPCProof false S cur) (hbc : MPPC0InftyBounded bDeg cur) :
    ∃ (Q : InftyClause V) (ext : List (TropIneq (Literal V))),
      (∀ u ∈ Q, u ∈ concl) ∧
      IsMPPCProof false S (ext ++ cur) ∧
      (inftyClauseToTrop Q, inftyClauseToTrop ps) ∈ ext ++ cur ∧
      ext.length ≤ ps.length * ((bTm + 1) * (19 * bTm + 9)) + 1 ∧
      MPPC0InftyBounded bDeg (ext ++ cur) := by
  induction ps with
  | nil =>
    have hp1 := hpc.weak (0 : TropPoly (Literal V))
    have hb1 : MPPC0InftyBounded bDeg (((0 : TropPoly (Literal V)),
      (0 : TropPoly (Literal V))) :: cur) :=
      mppc0_cons poly_coeffs_one_zero poly_coeffs_one_zero
        (by simp [degTr_def]) (by simp [degTr_def]) hbc
    exact ⟨[], [(0, 0)], fun _ h => by simp at h, hp1,
      by simp [inftyClauseToTrop], by simp, hb1⟩
  | cons t rest ih_ps =>
    obtain ⟨t', ht'_mem, ht'_sub⟩ := hps_sub t List.mem_cons_self
    have ht_l := hps_len t List.mem_cons_self
    have ht'_l := hconcl_tm t' ht'_mem
    obtain ⟨Q, ext1, hQ_sub, hp1, hm1, hl1, hb1⟩ :=
      ih_ps (fun u hu => hps_len u (List.mem_cons_of_mem _ hu))
        (fun u hu => hps_sub u (List.mem_cons_of_mem _ hu))
    obtain ⟨ext2, hp2, hm2, hl2, hb2⟩ := mppc0_term_sub hbool hbDeg2 t' t ht'_sub
      (by omega) (by omega) hp1 hb1
    have hp3 := hp2.add hm2 (List.mem_append_right _ hm1)
    have hb3 := mppc0_cons (poly_coeffs_one_inftyClause (t' :: Q))
      (poly_coeffs_one_inftyClause (t :: rest))
      (degTr_inftyClauseToTrop_le fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hu'
        · exact ht'_l.trans (by omega)
        · exact (hconcl_tm u (hQ_sub u hu')).trans (by omega))
      (degTr_inftyClauseToTrop_le fun u hu => (hps_len u hu).trans (by omega)) hb2
    refine ⟨t' :: Q, [(inftyClauseToTrop (t' :: Q), inftyClauseToTrop (t :: rest))] ++
        ext2 ++ ext1,
      fun u hu => by rcases List.mem_cons.1 hu with rfl | hu'
                     · exact ht'_mem
                     · exact hQ_sub u hu',
      by simpa [List.append_assoc, inftyClauseToTrop_cons] using hp3,
      List.mem_cons_self, ?_, by simpa [List.append_assoc] using hb3⟩
    have hlen2 : ext2.length ≤ (bTm + 1) * (19 * bTm + 8) :=
      hl2.trans (Nat.mul_le_mul (Nat.add_le_add_right ht'_l 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 19 ht_l) 8))
    have hmul : (bTm + 1) * (19 * bTm + 8) + 1 ≤ (bTm + 1) * (19 * bTm + 9) := by nlinarith
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [Nat.succ_mul]
    omega

private theorem inftyClauseToTrop_add_subset {V : Type*} {concl Q : InftyClause V}
    (hQ_sub : ∀ u ∈ Q, u ∈ concl) :
    inftyClauseToTrop concl + inftyClauseToTrop Q = inftyClauseToTrop concl := by
  ext m
  rw [trop_coeff_add]
  change min ((inftyClauseToTrop concl).coeff m) ((inftyClauseToTrop Q).coeff m) = _
  have hQ_le : ∀ Δ : InftyClause V, (∀ u ∈ Δ, u ∈ concl) →
      (inftyClauseToTrop concl).coeff m ≤ (inftyClauseToTrop Δ).coeff m := by
    intro Δ hΔ
    induction Δ with
    | nil => simp [inftyClauseToTrop, MinTropical.le_zero]
    | cons u rs ih_d =>
      rw [inftyClauseToTrop_cons, trop_coeff_add]
      change _ ≤ min ((dnfTropTerm u).toPoly.coeff m) _
      refine le_min ?_ (ih_d fun v hv => hΔ v (List.mem_cons_of_mem _ hv))
      have hu_mem : u ∈ concl := hΔ u List.mem_cons_self
      obtain ⟨c₁, c₂, hc_eq⟩ := List.append_of_mem hu_mem
      rw [hc_eq, inftyClauseToTrop_append, inftyClauseToTrop_cons, trop_coeff_add,
        trop_coeff_add]
      change min _ (min _ _) ≤ _
      exact (min_le_right _ _).trans (min_le_left _ _)
  exact min_eq_left (hQ_le Q hQ_sub)

/-- **Theorem 24 (Forward Direction)**: every `Res(∞)` refutation `steps` of a CNF formula `φ`
with complexity `hC : ResInftyComplexity steps` can be polynomially simulated by an `MP-PCR`
(`useRes = false`) refutation of `bool0InftyAxioms V ∪ cnfToD φ` with `{0, ∞}`-only coefficients
and polynomial tropical degree. -/
theorem theorem24_resInfty_to_mpPCR {V : Type*} {φ : CNF V}
    {steps : List (ResInftyStep V)} (hC : ResInftyComplexity steps)
    (href : IsResInftyRefutation φ steps) :
    ∃ ls : List (TropIneq (Literal V)),
      IsMPPCRefutation false (bool0InftyAxioms V ∪ cnfToD φ) ls ∧
      ls.length ≤ steps.length * (hC.maxClauseLen * ((hC.maxTermLen + 1) *
        (19 * hC.maxTermLen + 12)) + 12 * hC.maxTermLen ^ 2 + 25 * hC.maxTermLen +
        8 * hC.maxClauseLen + 20) + 1 ∧
      MPPC0InftyBounded (2 * max hC.maxTermLen 1 + 2) ls := by
  classical
  let S : Set (TropIneq (Literal V)) := bool0InftyAxioms V ∪ cnfToD φ
  have hbool : bool0InftyAxioms V ⊆ S := Set.subset_union_left
  have hcnf : cnfToD φ ⊆ S := Set.subset_union_right
  let bDeg : ℕ := 2 * max hC.maxTermLen 1 + 2
  have hbDeg2 : 2 ≤ bDeg := by omega
  let perStep : ℕ := hC.maxClauseLen * ((hC.maxTermLen + 1) * (19 * hC.maxTermLen + 12)) +
    12 * hC.maxTermLen ^ 2 + 25 * hC.maxTermLen + 8 * hC.maxClauseLen + 20
  have hpref : ∀ k : ℕ, k ≤ steps.length →
      ∃ ls : List (TropIneq (Literal V)),
        IsMPPCProof false S ls ∧
        ls.length ≤ k * perStep + 1 ∧
        MPPC0InftyBounded bDeg ls ∧
        ∀ j : ℕ, (hj : j < k) → ∀ hj_len : j < steps.length,
          (inftyClauseToTrop (steps[j]'hj_len).concl, 1) ∈ ls := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨[(1, 1)], IsMPPCProof.nil.zero_le_zero, by simp, ?_, fun j hj _ => by omega⟩
      exact mppc0_cons poly_coeffs_one_one poly_coeffs_one_one
        (by simp [degTr_def]) (by simp [degTr_def])
        (fun _ h => by simp at h)
    | succ k ih =>
      have hk_lt : k < steps.length := hk
      obtain ⟨ls, hprf, hlen, hbd, hmem⟩ := ih (Nat.le_of_lt hk_lt)
      obtain ⟨hside, hprems⟩ := href.1 k hk_lt
      have hstep_mem : steps[k]'hk_lt ∈ steps := List.getElem_mem hk_lt
      have hcl_len := hC.step_clause_len (steps[k]'hk_lt) hstep_mem
      have htm_len := hC.step_term_len (steps[k]'hk_lt) hstep_mem
      have hstep_sim : ∃ pref : List (TropIneq (Literal V)),
          IsMPPCProof false S (pref ++ ls) ∧
          (inftyClauseToTrop (steps[k]'hk_lt).concl, 1) ∈ pref ++ ls ∧
          pref.length ≤ perStep ∧
          MPPC0InftyBounded bDeg (pref ++ ls) := by
        cases hst : steps[k]'hk_lt with
        | init c =>
          rw [hst] at hside htm_len
          have hax : (inftyClauseToTrop (ResInftyStep.init c).concl, 1) ∈ S := by
            rw [ResInftyStep.concl, inftyClauseToTrop_init]
            exact hcnf ⟨c, hside, rfl⟩
          refine ⟨[(inftyClauseToTrop (ResInftyStep.init c).concl, 1)], hprf.ax hax,
            List.mem_cons_self, by dsimp [perStep]; omega,
            mppc0_cons (poly_coeffs_one_inftyClause _) poly_coeffs_one_one
              (degTr_inftyClauseToTrop_le fun t ht => (htm_len t ht).trans (by omega))
              (by simp [degTr_def]) hbd⟩
        | taut l =>
          have hax : (inftyClauseToTrop (ResInftyStep.taut l).concl, 1) ∈ S := by
            have he : inftyClauseToTrop (ResInftyStep.taut l).concl = X l.negate + X l := by
              simp [ResInftyStep.concl, inftyClauseToTrop, dnfTropTerm_toPoly_eq_prod]
            rw [he, add_comm]
            exact hbool (mem_bool0InftyAxioms_add_le l)
          refine ⟨[(inftyClauseToTrop (ResInftyStep.taut l).concl, 1)], hprf.ax hax,
            List.mem_cons_self, by dsimp [perStep]; omega,
            mppc0_cons (poly_coeffs_one_inftyClause _) poly_coeffs_one_one
              (degTr_inftyClauseToTrop_le fun t ht => by
                rw [hst] at htm_len; exact (htm_len t ht).trans (by omega))
              (by simp [degTr_def]) hbd⟩
        | emptyTerm =>
          have he : inftyClauseToTrop (ResInftyStep.emptyTerm (V := V)).concl = 1 := by
            simp [ResInftyStep.concl, inftyClauseToTrop, dnfTropTerm_toPoly_eq_prod]
          rw [he]
          obtain ⟨hp1, hb1⟩ := mppc0_zero_le_zero hprf hbd
          exact ⟨[(1, 1)], hp1, List.mem_cons_self, by dsimp [perStep]; omega, hb1⟩
        | weaken prem concl hsub =>
          rw [hst] at hprems hcl_len htm_len
          obtain ⟨j, hj, hjc⟩ := hprems prem (by simp [ResInftyStep.prems])
          have hm_prem : (inftyClauseToTrop prem, 1) ∈ ls := by
            rw [← hjc]; exact hmem j hj (hj.trans hk_lt)
          have hprem_cl : prem.length ≤ hC.maxClauseLen := by
            rw [← hjc]; exact hC.step_clause_len _ (List.getElem_mem (hj.trans hk_lt))
          have hprem_tm : ∀ t ∈ prem, t.length ≤ hC.maxTermLen := fun t ht => by
            rw [← hjc] at ht; exact hC.step_term_len _ (List.getElem_mem (hj.trans hk_lt)) t ht
          have hconcl_tm : ∀ t ∈ concl, t.length ≤ hC.maxTermLen := htm_len
          obtain ⟨Q, ext1, hQ_sub, hp1, hm1, hl1, hb1⟩ := weaken_sum_build hbool hbDeg2
            (by dsimp [bDeg]; omega) concl hconcl_tm prem hprem_tm hsub ls hprf hbd
          have hQ_add : inftyClauseToTrop concl + inftyClauseToTrop Q = inftyClauseToTrop concl :=
            inftyClauseToTrop_add_subset hQ_sub
          have hp2 := hp1.weak (inftyClauseToTrop concl)
          have hb2 := mppc0_cons (poly_coeffs_one_inftyClause concl) poly_coeffs_one_zero
            (degTr_inftyClauseToTrop_le fun t ht => (hconcl_tm t ht).trans (by omega))
            (by simp [degTr_def]) hb1
          have hp3 := hp2.add List.mem_cons_self (List.mem_cons_of_mem _ hm1)
          rw [hQ_add, zero_add] at hp3
          have hb3 := mppc0_cons (poly_coeffs_one_inftyClause concl)
            (poly_coeffs_one_inftyClause prem)
            (degTr_inftyClauseToTrop_le fun t ht => (hconcl_tm t ht).trans (by omega))
            (degTr_inftyClauseToTrop_le fun t ht => (hprem_tm t ht).trans (by omega)) hb2
          have hp4 := hp3.trans List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hm_prem)))
          have hb4 := mppc0_cons (poly_coeffs_one_inftyClause concl) poly_coeffs_one_one
            (degTr_inftyClauseToTrop_le fun t ht => (hconcl_tm t ht).trans (by omega))
            (by simp [degTr_def]) hb3
          refine ⟨[(inftyClauseToTrop concl, 1), (inftyClauseToTrop concl, inftyClauseToTrop prem),
              (inftyClauseToTrop concl, 0)] ++ ext1,
            by simpa [List.append_assoc] using hp4, List.mem_cons_self, ?_,
            by simpa [List.append_assoc] using hb4⟩
          simp only [List.length_append, List.length_cons, List.length_nil]
          have h1 : ext1.length ≤ hC.maxClauseLen *
              ((hC.maxTermLen + 1) * (19 * hC.maxTermLen + 9)) + 1 :=
            hl1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hprem_cl) 1)
          have h2 : (hC.maxTermLen + 1) * (19 * hC.maxTermLen + 9) ≤
              (hC.maxTermLen + 1) * (19 * hC.maxTermLen + 12) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3 : hC.maxClauseLen * ((hC.maxTermLen + 1) * (19 * hC.maxTermLen + 9)) ≤
              hC.maxClauseLen * ((hC.maxTermLen + 1) * (19 * hC.maxTermLen + 12)) :=
            Nat.mul_le_mul_left _ h2
          dsimp only [perStep]; omega
        | conj t₁ t₂ Γ =>
          rw [hst] at hprems hcl_len htm_len
          obtain ⟨j₁, hj₁, hj1c⟩ := hprems (t₁ :: Γ) (by simp [ResInftyStep.prems])
          obtain ⟨j₂, hj₂, hj2c⟩ := hprems (t₂ :: Γ) (by simp [ResInftyStep.prems])
          have hm1 : (inftyClauseToTrop (t₁ :: Γ), 1) ∈ ls := by
            rw [← hj1c]; exact hmem j₁ hj₁ (hj₁.trans hk_lt)
          have hm2 : (inftyClauseToTrop (t₂ :: Γ), 1) ∈ ls := by
            rw [← hj2c]; exact hmem j₂ hj₂ (hj₂.trans hk_lt)
          have ht12_len : (t₁ ++ t₂).length ≤ hC.maxTermLen := htm_len _ List.mem_cons_self
          have ht1_len : t₁.length ≤ hC.maxTermLen := by simp at ht12_len; omega
          have ht2_len : t₂.length ≤ hC.maxTermLen := by simp at ht12_len; omega
          have hΓ_len : Γ.length ≤ hC.maxClauseLen := by
            simp only [ResInftyStep.concl, List.length_cons] at hcl_len; omega
          have hΓ_tm : ∀ u ∈ Γ, u.length ≤ hC.maxTermLen :=
            fun u hu => htm_len u (List.mem_cons_of_mem _ hu)
          let R := inftyClauseToTrop Γ
          have hR_c := poly_coeffs_one_inftyClause Γ
          have hR_d : degTr R ≤ bDeg :=
            degTr_inftyClauseToTrop_le fun u hu => (hΓ_tm u hu).trans (by dsimp [bDeg]; omega)
          -- Step 1: mulTerm t₂ on premise 1
          have hp1 := hprf.mulTerm (dnfTropTerm t₂) hm1
          have heq1 : ((dnfTropTerm t₂).toPoly * inftyClauseToTrop (t₁ :: Γ),
              (dnfTropTerm t₂).toPoly * 1) =
              ((dnfTropTerm (t₁ ++ t₂)).toPoly + (dnfTropTerm t₂).toPoly * R,
               (dnfTropTerm t₂).toPoly) := by
            rw [inftyClauseToTrop_cons, mul_add, mul_one, mul_comm (dnfTropTerm t₂).toPoly,
              ← dnfTropTerm_toPoly_append]
          rw [heq1] at hp1
          have ht2R_c : ∀ m ∈ ((dnfTropTerm t₂).toPoly * R).support,
              ((dnfTropTerm t₂).toPoly * R).coeff m = 1 := by
            simpa [dnfTropTerm, TropTerm.toPoly_def, ofRat_zero] using
              poly_coeffs_one_mul_monom (m₀ := dnfTermMonom t₂) hR_c
          have ht2R_d : degTr ((dnfTropTerm t₂).toPoly * R) ≤ bDeg :=
            (degTr_mul_le _ _).trans (by
              have h1 := degTr_dnfTropTerm_le t₂
              have h2 : degTr R ≤ hC.maxTermLen := degTr_inftyClauseToTrop_le hΓ_tm
              dsimp [bDeg]; omega)
          have hb1 := mppc0_cons (poly_coeffs_one_add (poly_coeffs_one_dnfTropTerm _) ht2R_c)
            (poly_coeffs_one_dnfTropTerm t₂)
            ((degTr_add_le _ _).trans
              (max_le ((degTr_dnfTropTerm_le (t₁ ++ t₂)).trans (by dsimp [bDeg]; omega)) ht2R_d))
            ((degTr_dnfTropTerm_le t₂).trans (by dsimp [bDeg]; omega)) hbd
          -- Step 2: `(R, T(t₂) * R)`
          obtain ⟨ext2, hp2, hm_R, hl2, hb2⟩ :=
            mppc0_clause_mul_lower hbool (by dsimp [bDeg]; omega) t₂ Γ
              (by dsimp [bDeg]; omega)
              (fun u hu => by have := hΓ_tm u hu; dsimp [bDeg]; omega) hp1 hb1
          -- Step 3: `(T(t₁ ++ t₂), T(t₁ ++ t₂))`
          have hdt12 : degTr (monomial (dnfTermMonom (t₁ ++ t₂)) (1 : TropVal) :
              TropPoly (Literal V)) ≤ bDeg := by
            simpa [dnfTropTerm, TropTerm.toPoly_def, ofRat_zero] using
              (degTr_dnfTropTerm_le (t₁ ++ t₂)).trans (by omega)
          obtain ⟨ext3, hp3, hm_t12, hl3, hb3⟩ :=
            mppc0_monom_self hp2 hb2 (dnfTermMonom (t₁ ++ t₂)) hdt12
          have ht12_eq : (monomial (dnfTermMonom (t₁ ++ t₂)) (1 : TropVal) : TropPoly (Literal V)) =
              (dnfTropTerm (t₁ ++ t₂)).toPoly := by simp [dnfTropTerm, TropTerm.toPoly_def]
          rw [ht12_eq] at hm_t12
          -- Step 4: `(T(t₁ ++ t₂) + R, T(t₁ ++ t₂) + T(t₂) * R)` then `trans` to `(T(t₁ ++ t₂) + R,
          -- T(t₂))`
          have hp4 := hp3.add hm_t12 (List.mem_append_right _ hm_R)
          have hb4 := mppc0_cons (poly_coeffs_one_inftyClause ((t₁ ++ t₂) :: Γ))
            (poly_coeffs_one_add (poly_coeffs_one_dnfTropTerm _) ht2R_c)
            (degTr_inftyClauseToTrop_le fun u hu => (htm_len u hu).trans (by omega))
            ((degTr_add_le _ _).trans
              (max_le ((degTr_dnfTropTerm_le (t₁ ++ t₂)).trans (by dsimp [bDeg]; omega)) ht2R_d))
            hb3
          have hp5 := hp4.trans List.mem_cons_self
            (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))
          have hb5 := mppc0_cons (poly_coeffs_one_inftyClause ((t₁ ++ t₂) :: Γ))
            (poly_coeffs_one_dnfTropTerm t₂)
            (degTr_inftyClauseToTrop_le fun u hu => (htm_len u hu).trans (by omega))
            ((degTr_dnfTropTerm_le t₂).trans (by omega)) hb4
          -- Step 5: `(R, R)`, add to get `(T(t₁ ++ t₂) + R, T(t₂) + R)`, trans with premise 2
          obtain ⟨ext6, hp6, hm_RR, hl6, hb6⟩ := mppc0_clause_self Γ
            (fun u hu => (hΓ_tm u hu).trans (by omega)) hp5 hb5
          have hp7 := hp6.add (List.mem_append_right _ List.mem_cons_self) hm_RR
          have heq7 : ((dnfTropTerm (t₁ ++ t₂)).toPoly + R + R, (dnfTropTerm t₂).toPoly + R) =
              (inftyClauseToTrop ((t₁ ++ t₂) :: Γ), inftyClauseToTrop (t₂ :: Γ)) := by
            rw [inftyClauseToTrop_cons, inftyClauseToTrop_cons, add_assoc, tropPoly_idemp]
          rw [heq7] at hp7
          have hb7 := mppc0_cons (poly_coeffs_one_inftyClause ((t₁ ++ t₂) :: Γ))
            (poly_coeffs_one_inftyClause (t₂ :: Γ))
            (degTr_inftyClauseToTrop_le fun u hu => (htm_len u hu).trans (by omega))
            (degTr_inftyClauseToTrop_le fun u hu => by
              rcases List.mem_cons.1 hu with rfl | hu'
              · exact ht2_len.trans (by omega)
              · exact (hΓ_tm u hu').trans (by omega)) hb6
          have hp8 := hp7.trans List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
                (List.mem_cons_of_mem _ hm2)))))))
          have hb8 := mppc0_cons (poly_coeffs_one_inftyClause ((t₁ ++ t₂) :: Γ)) poly_coeffs_one_one
            (degTr_inftyClauseToTrop_le fun u hu => (htm_len u hu).trans (by omega))
            (by simp [degTr_def]) hb7
          refine ⟨[(inftyClauseToTrop ((t₁ ++ t₂) :: Γ), 1),
              (inftyClauseToTrop ((t₁ ++ t₂) :: Γ), inftyClauseToTrop (t₂ :: Γ))] ++ ext6 ++
              [((dnfTropTerm (t₁ ++ t₂)).toPoly + R, (dnfTropTerm t₂).toPoly),
               ((dnfTropTerm (t₁ ++ t₂)).toPoly + R,
                (dnfTropTerm (t₁ ++ t₂)).toPoly + (dnfTropTerm t₂).toPoly * R)] ++ ext3 ++ ext2 ++
              [((dnfTropTerm (t₁ ++ t₂)).toPoly + (dnfTropTerm t₂).toPoly * R,
                (dnfTropTerm t₂).toPoly)],
            by simpa [List.append_assoc] using hp8, List.mem_cons_self, ?_,
            by simpa [List.append_assoc] using hb8⟩
          simp only [List.length_append, List.length_cons, List.length_nil]
          dsimp only [perStep]; omega
        | cut t Γ =>
          rw [hst] at hprems hcl_len htm_len
          obtain ⟨j₁, hj₁, hj1c⟩ := hprems (t :: Γ) (by simp [ResInftyStep.prems])
          obtain ⟨j₂, hj₂, hj2c⟩ := hprems ((t.map fun l => [l.negate]) ++ Γ)
            (by simp [ResInftyStep.prems])
          have hm1 : (inftyClauseToTrop (t :: Γ), 1) ∈ ls := by
            rw [← hj1c]; exact hmem j₁ hj₁ (hj₁.trans hk_lt)
          have hm2 : (inftyClauseToTrop ((t.map fun l => [l.negate]) ++ Γ), 1) ∈ ls := by
            rw [← hj2c]; exact hmem j₂ hj₂ (hj₂.trans hk_lt)
          have ht_len : t.length ≤ hC.maxTermLen := by
            have := hC.step_term_len _ (List.getElem_mem (hj₁.trans hk_lt)) t
              (by rw [hj1c]; exact List.mem_cons_self)
            exact this
          have hΓ_len : Γ.length ≤ hC.maxClauseLen := hcl_len
          have hΓ_tm : ∀ u ∈ Γ, u.length ≤ hC.maxTermLen := htm_len
          let R := inftyClauseToTrop Γ
          let S_t := inftyClauseToTrop (t.map fun l => [l.negate])
          have hS_t_eq : S_t = (t.map fun l => (X l : TropPoly (Literal V))).sum := by
            simp only [S_t, inftyClauseToTrop, List.map_map]
            congr 1
            refine List.map_congr_left fun l _ => ?_
            dsimp only [Function.comp_apply]
            rw [dnfTropTerm_toPoly_eq_prod]; simp
          -- Build `(0, T(t) * S_t)` by summing `(0, T(t) * X l)` over `l ∈ t`
          have hzero_sum : ∀ (ts : List (Literal V)), (∀ l ∈ ts, l ∈ t) →
              ∀ cur, IsMPPCProof false S cur → MPPC0InftyBounded bDeg cur →
              ∃ ext : List (TropIneq (Literal V)),
                IsMPPCProof false S (ext ++ cur) ∧
                (0, (dnfTropTerm t).toPoly * (ts.map fun l => (X l : TropPoly (Literal V))).sum) ∈
                  ext ++ cur ∧
                ext.length ≤ ts.length * (8 * t.length + 5) + 1 ∧
                MPPC0InftyBounded bDeg (ext ++ cur) := by
            intro ts
            induction ts with
            | nil =>
              intro _ cur hpc hbc
              have hp0 := hpc.weak (0 : TropPoly (Literal V))
              have hb0 := mppc0_cons poly_coeffs_one_zero poly_coeffs_one_zero
                (by simp [degTr_def]) (by simp [degTr_def]) hbc
              exact ⟨[(0, 0)], hp0, by simp, by simp, hb0⟩
            | cons l rs ih_ts =>
              intro hts cur hpc hbc
              obtain ⟨ext1, hp1, hm1_s, hl1_s, hb1_s⟩ :=
                ih_ts (fun k hk => hts k (List.mem_cons_of_mem _ hk)) cur hpc hbc
              obtain ⟨ext2, hp2, hm2_s, hl2_s, hb2_s⟩ :=
                mppc0_zero_le_term_mul_lit hbool hbDeg2 l t (hts l List.mem_cons_self)
                  (by omega) hp1 hb1_s
              have hp3 := hp2.add hm2_s (List.mem_append_right _ hm1_s)
              dsimp only at hp3
              have heq3 : ((0 + 0, (dnfTropTerm t).toPoly * X l +
                  (dnfTropTerm t).toPoly * (rs.map fun k => (X k : TropPoly (Literal V))).sum) :
                    TropIneq (Literal V)) =
                  (0, (dnfTropTerm t).toPoly *
                    ((l :: rs).map fun k => (X k : TropPoly (Literal V))).sum) := by
                simp only [zero_add, List.map_cons, List.sum_cons, mul_add]
              rw [heq3] at hp3
              have hrc := (hb2_s _ (List.mem_append_right _ hm1_s)).2.1
              have hlc := (hb2_s _ hm2_s).2.1
              have hrd := (hb2_s _ (List.mem_append_right _ hm1_s)).2.2.2
              have hld := (hb2_s _ hm2_s).2.2.2
              have hb3 := mppc0_cons
                (q := (dnfTropTerm t).toPoly *
                  ((l :: rs).map fun k => (X k : TropPoly (Literal V))).sum)
                poly_coeffs_one_zero
                (by rw [List.map_cons, List.sum_cons, mul_add]; exact poly_coeffs_one_add hlc hrc)
                (by simp [degTr_def])
                (by rw [List.map_cons, List.sum_cons, mul_add]
                    exact (degTr_add_le _ _).trans (max_le hld hrd)) hb2_s
              refine ⟨[(0, (dnfTropTerm t).toPoly *
                  ((l :: rs).map fun k => (X k : TropPoly (Literal V))).sum)] ++ ext2 ++ ext1,
                by simpa [List.append_assoc] using hp3, List.mem_cons_self, ?_,
                by simpa [List.append_assoc] using hb3⟩
              simp only [List.length_append, List.length_cons, List.length_nil]
              nlinarith
          obtain ⟨ext0, hp0, hm0, hl0, hb0⟩ := hzero_sum t (fun _ h => h) ls hprf hbd
          rw [← hS_t_eq] at hm0
          -- `(R, T(t) * R)`
          obtain ⟨ext1, hp1, hm_R, hl1, hb1⟩ := mppc0_clause_mul_lower hbool (by omega) t Γ
            (by omega) (fun u hu => by have := hΓ_tm u hu; omega) hp0 hb0
          -- Add `(0, T(t) * S_t)` and `(R, T(t) * R)` -> `(R, T(t) * (S_t + R))`
          have hp2 := hp1.add (List.mem_append_right _ hm0) hm_R
          have heq2 : (0 + R, (dnfTropTerm t).toPoly * S_t + (dnfTropTerm t).toPoly * R) =
              (R, (dnfTropTerm t).toPoly * (S_t + R)) := by rw [zero_add, mul_add]
          rw [heq2] at hp2
          have hb_tSt := hb1 _ (List.mem_append_right _ hm0)
          have hb_tR := hb1 _ hm_R
          have hb2 := mppc0_cons (q := (dnfTropTerm t).toPoly * (S_t + R))
            (poly_coeffs_one_inftyClause Γ)
            (by rw [mul_add]; exact poly_coeffs_one_add hb_tSt.2.1 hb_tR.2.1)
            (degTr_inftyClauseToTrop_le fun u hu => (hΓ_tm u hu).trans (by omega))
            (by rw [mul_add]; exact (degTr_add_le _ _).trans (max_le hb_tSt.2.2.2 hb_tR.2.2.2)) hb1
          -- `mulTerm t` on premise 2 -> `(T(t) * (S_t + R), T(t))`
          have hp3 := hp2.mulTerm (dnfTropTerm t)
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hm2)))
          dsimp only at hp3
          rw [mul_one, inftyClauseToTrop_append] at hp3
          have hb3 := mppc0_cons (p := (dnfTropTerm t).toPoly * (S_t + R))
            (by rw [mul_add]; exact poly_coeffs_one_add hb_tSt.2.1 hb_tR.2.1)
            (poly_coeffs_one_dnfTropTerm t)
            (by rw [mul_add]; exact (degTr_add_le _ _).trans (max_le hb_tSt.2.2.2 hb_tR.2.2.2))
            ((degTr_dnfTropTerm_le t).trans (by omega)) hb2
          -- `trans` -> `(R, T(t))`
          have hp4 := hp3.trans (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
          have hb4 := mppc0_cons (poly_coeffs_one_inftyClause Γ) (poly_coeffs_one_dnfTropTerm t)
            (degTr_inftyClauseToTrop_le fun u hu => (hΓ_tm u hu).trans (by omega))
            ((degTr_dnfTropTerm_le t).trans (by omega)) hb3
          -- `(R, R)`, add to get `(R, T(t) + R)`, trans with premise 1 -> `(R, 1)`
          obtain ⟨ext5, hp5, hm_RR, hl5, hb5⟩ := mppc0_clause_self Γ
            (fun u hu => (hΓ_tm u hu).trans (by omega)) hp4 hb4
          have hp6 := hp5.add (List.mem_append_right _ List.mem_cons_self) hm_RR
          have heq6 : (R + R, (dnfTropTerm t).toPoly + R) = (R, inftyClauseToTrop (t :: Γ)) := by
            rw [tropPoly_idemp, inftyClauseToTrop_cons]
          rw [heq6] at hp6
          have hb6 := mppc0_cons (poly_coeffs_one_inftyClause Γ)
            (poly_coeffs_one_inftyClause (t :: Γ))
            (degTr_inftyClauseToTrop_le fun u hu => (hΓ_tm u hu).trans (by omega))
            (degTr_inftyClauseToTrop_le fun u hu => by
              rcases List.mem_cons.1 hu with rfl | hu'
              · exact ht_len.trans (by omega)
              · exact (hΓ_tm u hu').trans (by omega)) hb5
          have hp7 := hp6.trans List.mem_cons_self
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_append_right _ hm1)))))))
          have hb7 := mppc0_cons (poly_coeffs_one_inftyClause Γ) poly_coeffs_one_one
            (degTr_inftyClauseToTrop_le fun u hu => (hΓ_tm u hu).trans (by omega))
            (by simp [degTr_def]) hb6
          refine ⟨[(R, 1), (R, inftyClauseToTrop (t :: Γ))] ++ ext5 ++
              [(R, (dnfTropTerm t).toPoly), ((dnfTropTerm t).toPoly * (S_t + R),
                (dnfTropTerm t).toPoly), (R, (dnfTropTerm t).toPoly * (S_t + R))] ++ ext1 ++ ext0,
            by simpa [List.append_assoc] using hp7, List.mem_cons_self, ?_,
            by simpa [List.append_assoc] using hb7⟩
          simp only [List.length_append, List.length_cons, List.length_nil]
          have h0_le : ext0.length ≤ hC.maxTermLen * (8 * hC.maxTermLen + 5) + 1 :=
            hl0.trans (Nat.add_le_add_right
              (Nat.mul_le_mul ht_len (Nat.add_le_add_right (Nat.mul_le_mul_left 8 ht_len) 5)) 1)
          have hsq : hC.maxTermLen * (8 * hC.maxTermLen + 5) ≤
              12 * hC.maxTermLen ^ 2 + 5 * hC.maxTermLen := by nlinarith
          dsimp only [perStep]; omega
      obtain ⟨pref, hp, hm, hl, hbp⟩ := hstep_sim
      refine ⟨pref ++ ls, hp, ?_, hbp, fun j hj hj_len => ?_⟩
      · simp only [List.length_append, Nat.succ_mul]; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj_lt | rfl
        · exact List.mem_append_right _ (hmem j hj_lt (hj_lt.trans hk_lt))
        · exact hm
  obtain ⟨ls, hprf, hlen, hbd, hmem⟩ := hpref steps.length le_rfl
  obtain ⟨i, hi, hic⟩ := href.2
  have hm0 : (0, (1 : TropPoly (Literal V))) ∈ ls := by
    have := hmem i hi hi
    rw [hic] at this
    simpa [inftyClauseToTrop] using this
  have h0_sup : (0 : Literal V →₀ ℕ) ∈ (1 : TropPoly (Literal V)).support := by
    rw [MvPolynomial.support_one]; exact Finset.mem_singleton_self 0
  exact ⟨ls, ⟨hprf, (0, 1), hm0, strictSucc_zero_left 1, h0_sup⟩, hlen, hbd⟩


theorem ResInftyStep.sideCond_def {V : Type*} (φ : CNF V) (s : ResInftyStep V) :
    s.sideCond φ = (match s with | .init c => c ∈ φ | _ => True) := by cases s <;> rfl
theorem ResInftyStep.prems_def {V : Type*} (s : ResInftyStep V) :
    s.prems = (match s with
      | .init _ | .taut _ | .emptyTerm => [] | .weaken p _ _ => [p]
      | .conj t₁ t₂ Γ => [t₁ :: Γ, t₂ :: Γ]
      | .cut t Γ => [t :: Γ, (t.map fun l => [l.negate]) ++ Γ]) := by cases s <;> rfl
theorem ResInftyStep.concl_def {V : Type*} (s : ResInftyStep V) :
    s.concl = (match s with
      | .init c => c.map fun l => [l] | .taut l => [[l], [l.negate]]
      | .emptyTerm => [[]] | .weaken _ c _ => c
      | .conj t₁ t₂ Γ => (t₁ ++ t₂) :: Γ | .cut _ Γ => Γ) := by cases s <;> rfl

end ForwardResInftyToMPPCR

end Papers.lipics_stacs_2025_8
