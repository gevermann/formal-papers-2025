module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besik Dundua, Temur Kutsia, "Higher-Order
   Pattern Unification Modulo Similarity Relations", arXiv:2507.13208 (v1),
   https://arxiv.org/abs/2507.13208. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13208.VarElim
public import PaperLib.Logic.ProofTheory.Rewriting

import Mathlib.Tactic

/-!
# Similarity-Based Higher-Order Pattern Unification Rules and Termination

This module formalizes the transformation rules $\mathsf{Step}$ (`Abs`, `Dec`, `SV`, `Ori`, `LF`,
`Fail`) of similarity-based higher-order pattern unification, rule mutual exclusivity,
exhaustiveness, and determinism (`stepsu_rule_exclusive`, `stepsu_rule_exhaustive`,
`stepsu_det_unique`), and Theorem 2 (`\label{thm:termination}`, termination of
$\textsc{Hops} := \mathsf{nf}(\mathsf{Step})$ via the Dershowitz–Manna lexicographic measure).

## Main declarations

- `CanAbs`, `CanDec`, `CanSV`, `CanOri`, `CanLF`, `CanFail`, `canFail_iff`: applicability
  predicates for the six transformation rules.
- `stepsu_rule_exclusive`, `stepsu_rule_exhaustive`, `StepSU`, `stepsu_det_unique`: inductive
  step relation, mutual exclusivity, exhaustiveness, and determinism.
- `stepSU_measure_lt`, `stepSU_terminating`, `isNormalForm_stepSU_iff`, `hopsu`,
  `hopsu_termination`, `hopsu_terminates_from_eq`: Theorem 2 establishing termination of `hopsu`
  either with `running [] σ deg` or `fail`.

## Source correspondence

Corresponds to `TR-DK-Fuzzy-hopu.tex` (`arXiv:2507.13208v1`):

- Section 3 (`\label{sect:sim:unif}`, lines 387–435, 465–471): `CanAbs`, `CanDec`, `CanSV`,
  `CanOri`, `CanLF`, `CanFail`, `StepSU`, `stepsu_det_unique`, `hopsu`.
- Section 3 (`\label{thm:termination}`, lines 500–530): `stepSU_terminating`,
  `isNormalForm_stepSU_iff`, `hopsu_termination`, `hopsu_terminates_from_eq`.

## Formalization Notes

None in this module.
-/

universe u v w

@[expose] public section

namespace Papers.arxiv_2507_13208

open SimpleType Term

/-! ### Unification Rules (`Abs`, `Dec`, `SV`, `Ori`, `LF`, `Fail`) and `hopsu` -/

section UnificationRules

variable {B : Type u} {F : Type v} {V : Type w}

/-- Bound variables appearing in the same position in `xs` and `ys` (rule `SV`, line 398). -/
def commonPosVars (xs ys : List ℕ) : List ℕ :=
  (List.zip xs ys).filterMap fun p ↦ if p.1 = p.2 then some p.1 else none

lemma commonPosVars_mem_left {xs ys : List ℕ} {z : ℕ} (hz : z ∈ commonPosVars xs ys) :
    z ∈ xs := by
  obtain ⟨⟨a, b⟩, hab, hif⟩ := List.mem_filterMap.mp hz
  split_ifs at hif with h; injection hif with hza; subst hza
  exact (List.of_mem_zip hab).1

lemma commonPosVars_mem_iff :
    ∀ {xs ys : List ℕ} {z : ℕ}, z ∈ commonPosVars xs ys ↔
      ∃ (i : ℕ) (hi₁ : i < xs.length) (hi₂ : i < ys.length), xs[i] = z ∧ ys[i] = z
  | [], _, _ => by simp [commonPosVars]
  | _ :: _, [], _ => by simp [commonPosVars]
  | x :: xs, y :: ys, z => by
    simp only [commonPosVars, List.zip_cons_cons, List.filterMap_cons]
    constructor
    · intro h
      split_ifs at h with hxy
      · rcases List.mem_cons.mp h with rfl | hrest
        · exact ⟨0, by simp, by simp, rfl, hxy.symm⟩
        · obtain ⟨i, hi₁, hi₂, h1, h2⟩ := commonPosVars_mem_iff.mp hrest
          exact ⟨i + 1, by simp [hi₁], by simp [hi₂], h1, h2⟩
      · obtain ⟨i, hi₁, hi₂, h1, h2⟩ := commonPosVars_mem_iff.mp h
        exact ⟨i + 1, by simp [hi₁], by simp [hi₂], h1, h2⟩
    · rintro ⟨i, hi₁, hi₂, h1, h2⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at h1 h2
        rw [h1, h2, ite_eq_left rfl]
        exact List.mem_cons_self
      | succ i =>
        have hr := commonPosVars_mem_iff.mpr ⟨i, by simpa using hi₁, by simpa using hi₂, h1, h2⟩
        split_ifs
        · exact List.mem_cons_of_mem _ hr
        · exact hr

lemma commonPosVars_nodup {xs ys : List ℕ} (hxs : xs.Nodup) : (commonPosVars xs ys).Nodup := by
  induction xs generalizing ys with
  | nil => simp [commonPosVars]
  | cons x xs ih =>
    cases ys with
    | nil => simp [commonPosVars]
    | cons y ys =>
      rw [List.nodup_cons] at hxs
      simp only [commonPosVars, List.zip_cons_cons, List.filterMap_cons]
      split_ifs with hxy
      · rw [List.nodup_cons]; exact ⟨fun hm ↦ hxs.1 (commonPosVars_mem_left hm), ih hxs.2⟩
      · exact ih hxs.2

/-- Argument types for the fresh variable `H` introduced by `SV` (line 399). -/
def svTargetTypes (δ : B) (xs : List ℕ) (τs : List (SimpleType B)) (hlen : xs.length = τs.length) :
    List ℕ → List (SimpleType B)
  | [] => []
  | z :: zs =>
      (if hz : xs.idxOf z < xs.length then τs[xs.idxOf z]'(hlen ▸ hz) else .base δ) ::
        svTargetTypes δ xs τs hlen zs

lemma svTargetTypes_length (δ : B) (xs : List ℕ) (τs : List (SimpleType B))
    (hlen : xs.length = τs.length) (zs : List ℕ) :
    (svTargetTypes δ xs τs hlen zs).length = zs.length := by
  induction zs with
  | nil => rfl
  | cons _ zs ih => simp [svTargetTypes, ih]

lemma svTargetTypes_lookup {Γ : List (SimpleType B)} {δ : B}
    {xs : List ℕ} {τs : List (SimpleType B)} (hlen : xs.length = τs.length)
    (hxs : ∀ (k : ℕ) (hk : k < xs.length), Γ[xs[k]]? = some (τs[k]'(hlen ▸ hk)))
    (zs : List ℕ) (hsub : ∀ z ∈ zs, z ∈ xs) (k : ℕ) (hk : k < zs.length) :
    Γ[zs[k]]? = some ((svTargetTypes δ xs τs hlen zs)[k]'(by
      rw [svTargetTypes_length]; exact hk)) := by
  induction zs generalizing k with
  | nil => simp at hk
  | cons z zs ih =>
    cases k with
    | zero =>
      have hz_mem : z ∈ xs := hsub z List.mem_cons_self
      have hz_lt : xs.idxOf z < xs.length := List.idxOf_lt_length_iff.mpr hz_mem
      simp only [List.getElem_cons_zero, svTargetTypes, hz_lt, ↓reduceDIte]
      have h1 := hxs (xs.idxOf z) hz_lt
      rwa [List.getElem_idxOf hz_lt] at h1
    | succ k =>
      simp only [List.getElem_cons_succ, svTargetTypes]
      exact ih (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw)) k (by simp at hk; omega)

/-- Sub-equations `{ t₁ ≃^? s₁, ..., tₙ ≃^? sₙ }` produced by `Dec` (line 391). -/
def decSubEqs {sig : Signature B F V} (ctx : List (SimpleType B))
    (ts ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
    (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig ctx (σs[k]'(hlen_t ▸ hk)))
    (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig ctx (σs[k]'(hlen_s ▸ hk)))
    (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
    PatternUnifProb sig :=
  List.ofFn fun k : Fin σs.length ↦
    { ctx := ctx
      lhs := ts[k.1]'(by omega)
      rhs := ss[k.1]'(by omega)
      ty := σs[k.1]
      lhs_wt := hts_wt k.1 (by omega)
      rhs_wt := hss_wt k.1 (by omega)
      lhs_pat := hts_pat (ts[k.1]'(by omega)) (List.getElem_mem (by omega))
      rhs_pat := hss_pat (ss[k.1]'(by omega)) (List.getElem_mem (by omega)) }

/-- Applicability condition for rule `Abs` (line 387). -/
def CanAbs {sig : Signature B F V} (eq : PatternUnifEq sig) : Prop :=
  ∃ (τ : SimpleType B) (lhs' rhs' : NipkowTerm B F V),
    eq.lhs = .lam τ lhs' ∧ eq.rhs = .lam τ rhs'

/-- Applicability condition for rule `Dec` (lines 390–392, 425). -/
def CanDec {sig : Signature B F V} (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (μ deg : unitInterval) (eq : PatternUnifEq sig) : Prop :=
  ∃ (h₁ h₂ : HeadAtom F V) (ts ss : List (NipkowTerm B F V))
    (σs : List (SimpleType B)) (δ : B),
    IsRigid h₁ ∧ IsRigid h₂ ∧ eq.lhs = .rigid h₁ ts ∧ eq.rhs = .rigid h₂ ss ∧
    eq.ty = .base δ ∧ ts.length = σs.length ∧ ss.length = σs.length ∧
    h₁.hasType sig eq.ctx (mkArrow σs (.base δ)) ∧
    h₂.hasType sig eq.ctx (mkArrow σs (.base δ)) ∧
    μ ≤ T deg (R_A h₁ h₂)

/-- Applicability condition for rule `SV` (lines 394–400). -/
def CanSV {sig : Signature B F V} (eq : PatternUnifEq sig) : Prop :=
  ∃ (F₀ : V) (xs ys : List ℕ), eq.lhs = .flex F₀ xs ∧ eq.rhs = .flex F₀ ys

/-- Applicability condition for rule `Ori` (lines 402–405). -/
def CanOri {sig : Signature B F V} (eq : PatternUnifEq sig) : Prop :=
  ∃ (a : HeadAtom F V) (ss : List (NipkowTerm B F V)) (F₀ : V) (xs : List ℕ),
    IsRigid a ∧ eq.lhs = .rigid a ss ∧ eq.rhs = .flex F₀ xs

/-- Applicability condition for rule `LF` (lines 407–417). -/
def CanLF [DecidableEq V] (sig : Signature B F V) (avoid : Finset V) (eq : PatternUnifEq sig) :
    Prop :=
  ∃ (F₀ : V) (xs : List ℕ),
    eq.lhs = .flex F₀ xs ∧ F₀ ∉ eq.rhs.toTerm.fv ∧
    (varelimsu sig [eq] idPatternSubst avoid).1 = []

/-- Applicability condition for rule `Fail` (lines 419–423): no other rule applies. -/
def CanFail [DecidableEq V] (sig : Signature B F V) (T : TNorm) (R_A : FuzzyRel (HeadAtom F V))
    (μ deg : unitInterval) (avoid : Finset V) (eq : PatternUnifEq sig) : Prop :=
  ¬ CanAbs eq ∧ ¬ CanDec T R_A μ deg eq ∧ ¬ CanSV eq ∧ ¬ CanOri eq ∧ ¬ CanLF sig avoid eq

@[simp]
lemma canFail_iff [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ deg : unitInterval) (avoid : Finset V)
    (eq : PatternUnifEq sig) :
    CanFail sig T R_A μ deg avoid eq ↔
      ¬ CanAbs eq ∧ ¬ CanDec T R_A μ deg eq ∧ ¬ CanSV eq ∧ ¬ CanOri eq ∧ ¬ CanLF sig avoid eq :=
  Iff.rfl

/-- Mutual exclusivity of the six unification rules on any selected equation (line 471). -/
theorem stepsu_rule_exclusive [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ deg : unitInterval) (avoid : Finset V)
    (eq : PatternUnifEq sig) :
    (CanAbs eq → ¬ CanDec T R_A μ deg eq ∧ ¬ CanSV eq ∧ ¬ CanOri eq ∧ ¬ CanLF sig avoid eq ∧
      ¬ CanFail sig T R_A μ deg avoid eq) ∧
    (CanDec T R_A μ deg eq → ¬ CanSV eq ∧ ¬ CanOri eq ∧ ¬ CanLF sig avoid eq ∧
      ¬ CanFail sig T R_A μ deg avoid eq) ∧
    (CanSV eq → ¬ CanOri eq ∧ ¬ CanLF sig avoid eq ∧ ¬ CanFail sig T R_A μ deg avoid eq) ∧
    (CanOri eq → ¬ CanLF sig avoid eq ∧ ¬ CanFail sig T R_A μ deg avoid eq) ∧
    (CanLF sig avoid eq → ¬ CanFail sig T R_A μ deg avoid eq) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨τ, lhs', rhs', hl, hr⟩
    refine ⟨?_, ?_, ?_, ?_, fun hf ↦ hf.1 ⟨τ, lhs', rhs', hl, hr⟩⟩
    · rintro ⟨_, _, _, _, _, _, _, _, hl', _⟩; rw [hl] at hl'; cases hl'
    · rintro ⟨_, _, _, hl', _⟩; rw [hl] at hl'; cases hl'
    · rintro ⟨_, _, _, _, _, hl', _⟩; rw [hl] at hl'; cases hl'
    · rintro ⟨_, _, hl', _⟩; rw [hl] at hl'; cases hl'
  · rintro hd
    obtain ⟨h₁, h₂, ts, ss, σs, δ, hr₁, hr₂, hl, hr, hty, hlt, hls, hh₁, hh₂, hcut⟩ := hd
    refine ⟨?_, ?_, ?_, fun hf ↦
      hf.2.1 ⟨h₁, h₂, ts, ss, σs, δ, hr₁, hr₂, hl, hr, hty, hlt, hls, hh₁, hh₂, hcut⟩⟩
    · rintro ⟨_, _, _, hl', _⟩; rw [hl] at hl'; cases hl'
    · rintro ⟨_, _, _, _, _, _, hr'⟩; rw [hr] at hr'; cases hr'
    · rintro ⟨_, _, hl', _⟩; rw [hl] at hl'; cases hl'
  · rintro ⟨F₀, xs, ys, hl, hr⟩
    refine ⟨?_, ?_, fun hf ↦ hf.2.2.1 ⟨F₀, xs, ys, hl, hr⟩⟩
    · rintro ⟨_, _, _, _, _, hl', _⟩; rw [hl] at hl'; cases hl'
    · rintro ⟨F₁, xs₁, hl', hnotmem, _⟩
      rw [hl] at hl'; injection hl' with hF; subst hF
      exact hnotmem (by simp only [hr, nipkowTerm_toTerm_fv_flex, Finset.mem_singleton])
  · rintro ⟨a, ss, F₀, xs, ha, hl, hr⟩
    refine ⟨?_, fun hf ↦ hf.2.2.2.1 ⟨a, ss, F₀, xs, ha, hl, hr⟩⟩
    · rintro ⟨_, _, hl', _⟩; rw [hl] at hl'; cases hl'
  · rintro hlf hf; exact hf.2.2.2.2 hlf

/-- Exhaustiveness of the six unification rules on any selected equation (line 423). -/
theorem stepsu_rule_exhaustive [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ deg : unitInterval) (avoid : Finset V)
    (eq : PatternUnifEq sig) :
    CanAbs eq ∨ CanDec T R_A μ deg eq ∨ CanSV eq ∨ CanOri eq ∨ CanLF sig avoid eq ∨
      CanFail sig T R_A μ deg avoid eq := by
  by_cases h1 : CanAbs eq; · exact Or.inl h1
  by_cases h2 : CanDec T R_A μ deg eq; · exact Or.inr (Or.inl h2)
  by_cases h3 : CanSV eq; · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : CanOri eq; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : CanLF sig avoid eq; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩))))

/-- Single-step similarity-based higher-order pattern unification relation `stepsu`
(Section 3, lines 387–435, 468). -/
inductive StepSU [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) (hfresh : HasFreshVars sig) :
    UnifConfig sig → UnifConfig sig → Prop
  | abs {eq : PatternUnifEq sig} {P : PatternUnifProb sig} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {τ τ' : SimpleType B} {lhs' rhs' : NipkowTerm B F V}
      (hlhs : eq.lhs = .lam τ lhs') (hrhs : eq.rhs = .lam τ rhs') (hty : eq.ty = .arrow τ τ')
      (hlhs_wt : lhs'.WellTyped sig (τ :: eq.ctx) τ')
      (hrhs_wt : rhs'.WellTyped sig (τ :: eq.ctx) τ')
      (hlhs_pat : IsNipkowPattern lhs') (hrhs_pat : IsNipkowPattern rhs') :
      StepSU sig T R_A μ hfresh (.running (eq :: P) σ deg used)
        (.running (PatternUnifEq.mk (τ :: eq.ctx) lhs' rhs' τ'
          hlhs_wt hrhs_wt hlhs_pat hrhs_pat :: P) σ deg used)
  | dec {eq : PatternUnifEq sig} {P : PatternUnifProb sig} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {h₁ h₂ : HeadAtom F V} {ts ss : List (NipkowTerm B F V)}
      {σs : List (SimpleType B)} {δ : B}
      (hr₁ : IsRigid h₁) (hr₂ : IsRigid h₂)
      (hlhs : eq.lhs = .rigid h₁ ts) (hrhs : eq.rhs = .rigid h₂ ss) (hty : eq.ty = .base δ)
      (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
      (hh₁ : h₁.hasType sig eq.ctx (mkArrow σs (.base δ)))
      (hh₂ : h₂.hasType sig eq.ctx (mkArrow σs (.base δ)))
      (hcut : μ ≤ T deg (R_A h₁ h₂))
      (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig eq.ctx (σs[k]'(hlen_t ▸ hk)))
      (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig eq.ctx (σs[k]'(hlen_s ▸ hk)))
      (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
      StepSU sig T R_A μ hfresh (.running (eq :: P) σ deg used)
        (.running (decSubEqs eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat ++ P)
          σ (T deg (R_A h₁ h₂)) used)
  | sv {eq : PatternUnifEq sig} {P : PatternUnifProb sig} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {F₀ : V} {xs ys : List ℕ} {τs : List (SimpleType B)} {δ : B}
      (hlhs : eq.lhs = .flex F₀ xs) (hrhs : eq.rhs = .flex F₀ ys) (hty : eq.ty = .base δ)
      (hF : sig.varType F₀ = mkArrow τs (.base δ))
      (hlen_xs : xs.length = τs.length) (hlen_ys : ys.length = τs.length)
      (hxs : ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen_xs ▸ hk)))
      {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
      (hpat : IsPatternPatternSubst ϑ)
      (hϑ : ϑ = singlePatternSubst F₀ (projFlexTerm F xs τs
        (hfresh.freshVar (mkArrow (svTargetTypes δ xs τs hlen_xs (commonPosVars xs ys)) (.base δ))
          (used ∪ PatternUnifProb.fv (eq :: P))).1
        (commonPosVars xs ys))) :
      StepSU sig T R_A μ hfresh (.running (eq :: P) σ deg used)
        (.running (P.subst hwt hpat) (compSubst σ ϑ.toSubst) deg
          (insert
            (hfresh.freshVar
              (mkArrow (svTargetTypes δ xs τs hlen_xs (commonPosVars xs ys)) (.base δ))
              (used ∪ PatternUnifProb.fv (eq :: P))).1
            (used ∪ PatternUnifProb.fv (eq :: P))))
  | ori {eq : PatternUnifEq sig} {P : PatternUnifProb sig} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {a : HeadAtom F V} {ss : List (NipkowTerm B F V)} {F₀ : V} {xs : List ℕ}
      (ha : IsRigid a) (hlhs : eq.lhs = .rigid a ss) (hrhs : eq.rhs = .flex F₀ xs) :
      StepSU sig T R_A μ hfresh (.running (eq :: P) σ deg used)
        (.running (eq.swap :: P) σ deg used)
  | lf {eq : PatternUnifEq sig} {P : PatternUnifProb sig} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      {F₀ : V} {xs : List ℕ}
      (hlhs : eq.lhs = .flex F₀ xs) (hnotmem : F₀ ∉ eq.rhs.toTerm.fv)
      (hve : (varelimsu sig [eq] idPatternSubst (used ∪ PatternUnifProb.fv (eq :: P))).1 = [])
      {ϑ : PatternSubst B F V} (hwt : IsWellTypedPatternSubst sig ϑ)
      (hpat : IsPatternPatternSubst ϑ)
      (hϑ : ϑ = restrictPatternSubst (insert F₀ eq.rhs.toTerm.fv)
        (varelimsu sig [eq] idPatternSubst (used ∪ PatternUnifProb.fv (eq :: P))).2.1) :
      StepSU sig T R_A μ hfresh (.running (eq :: P) σ deg used)
        (.running (P.subst hwt hpat) (compSubst σ ϑ.toSubst) deg
          (varelimsu sig [eq] idPatternSubst (used ∪ PatternUnifProb.fv (eq :: P))).2.2)
  | fail {eq : PatternUnifEq sig} {P : PatternUnifProb sig} {σ : Subst B F V}
      {deg : unitInterval} {used : Finset V}
      (hfail : CanFail sig T R_A μ deg (used ∪ PatternUnifProb.fv (eq :: P)) eq) :
      StepSU sig T R_A μ hfresh (.running (eq :: P) σ deg used) .fail

/-- Determinism of `StepSU` on a given configuration (Section 3, line 471). -/
theorem stepsu_det_unique [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    {C C₁ C₂ : UnifConfig sig}
    (h₁ : StepSU sig T R_A μ hfresh C C₁) (h₂ : StepSU sig T R_A μ hfresh C C₂) :
    C₁ = C₂ := by
  cases h₁ with
  | @abs eq P σ deg used τ τ' lhs' rhs' hl₁ hr₁ hty₁ _ _ _ _ =>
    cases h₂ with
    | abs hl₂ hr₂ hty₂ _ _ _ _ =>
      rw [hl₁] at hl₂; rw [hr₁] at hr₂; rw [hty₁] at hty₂
      cases hl₂; cases hr₂; cases hty₂; rfl
    | dec _ _ hl₂ _ _ _ _ _ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | sv hl₂ _ _ _ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | ori _ hl₂ _ => rw [hl₁] at hl₂; cases hl₂
    | lf hl₂ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | fail hf => exact False.elim (hf.1 ⟨τ, lhs', rhs', hl₁, hr₁⟩)
  | @dec eq P σ deg used f₁ f₂ ts₁ ss₁ σs₁ δ₁ hr₁ hr₂ hl₁ hr₁' _ hlt₁ hls₁ hh₁ hh₂ hcut
      _ _ _ _ =>
    cases h₂ with
    | abs hl₂ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | @dec _ _ _ _ _ g₁ g₂ ts₂ ss₂ σs₂ δ₂ _ _ hl₂ hr₂' _ hlt₂ hls₂ hh₁' _ _ _ _ _ _ =>
      rw [hl₁] at hl₂; rw [hr₁'] at hr₂'; cases hl₂; cases hr₂'
      have hσs := mkArrow_inj_of_length_eq (by omega) (headAtom_hasType_unique hh₁ hh₁')
      subst hσs; rfl
    | sv hl₂ _ _ _ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | ori _ _ hr₂' => rw [hr₁'] at hr₂'; cases hr₂'
    | lf hl₂ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | fail hf =>
      exact False.elim (hf.2.1 ⟨f₁, f₂, ts₁, ss₁, σs₁, δ₁, hr₁, hr₂, hl₁, hr₁',
        by assumption, hlt₁, hls₁, hh₁, hh₂, hcut⟩)
  | @sv eq P σ deg used F₁ xs₁ ys₁ τs₁ δ₁ hl₁ hr₁ hty₁ hF₁ hlen_xs₁ _ _ ϑ₁ _ _ hϑ₁ =>
    cases h₂ with
    | abs hl₂ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | dec _ _ hl₂ _ _ _ _ _ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | @sv _ _ _ _ _ F₂ xs₂ ys₂ τs₂ δ₂ hl₂ hr₂ hty₂ hF₂ hlen_xs₂ _ _ ϑ₂ _ _ hϑ₂ =>
      rw [hl₁] at hl₂; rw [hr₁] at hr₂; rw [hty₁] at hty₂
      cases hl₂; cases hr₂; cases hty₂
      have hτs := mkArrow_inj_of_length_eq (by omega) (hF₁.symm.trans hF₂)
      subst hτs; have hϑ_eq : ϑ₁ = ϑ₂ := hϑ₁.trans hϑ₂.symm; subst hϑ_eq; rfl
    | ori _ hl₂ _ => rw [hl₁] at hl₂; cases hl₂
    | lf hl₂ hnotmem _ _ _ _ =>
      rw [hl₁] at hl₂; cases hl₂
      exact False.elim (hnotmem (by
        simp only [hr₁, nipkowTerm_toTerm_fv_flex, Finset.mem_singleton]))
    | fail hf => exact False.elim (hf.2.2.1 ⟨F₁, xs₁, ys₁, hl₁, hr₁⟩)
  | @ori eq P σ deg used a ss F₁ xs ha hl₁ hr₁' =>
    cases h₂ with
    | abs hl₂ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | dec _ _ _ hr₂' _ _ _ _ _ _ _ _ _ _ => rw [hr₁'] at hr₂'; cases hr₂'
    | sv hl₂ _ _ _ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | ori _ _ _ => rfl
    | lf hl₂ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | fail hf => exact False.elim (hf.2.2.2.1 ⟨a, ss, F₁, xs, ha, hl₁, hr₁'⟩)
  | @lf eq P σ deg used F₁ xs hl₁ hnotmem hve ϑ₁ _ _ hϑ₁ =>
    cases h₂ with
    | abs hl₂ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | dec _ _ hl₂ _ _ _ _ _ _ _ _ _ _ _ => rw [hl₁] at hl₂; cases hl₂
    | sv hl₂ hr₂ _ _ _ _ _ _ _ _ =>
      rw [hl₁] at hl₂; cases hl₂
      exact False.elim (hnotmem (by
        simp only [hr₂, nipkowTerm_toTerm_fv_flex, Finset.mem_singleton]))
    | ori _ hl₂ _ => rw [hl₁] at hl₂; cases hl₂
    | @lf _ _ _ _ _ F₂ xs₂ hl₂ _ _ ϑ₂ _ _ hϑ₂ =>
      rw [hl₁] at hl₂; cases hl₂
      have hϑ_eq : ϑ₁ = ϑ₂ := hϑ₁.trans hϑ₂.symm; subst hϑ_eq; rfl
    | fail hf => exact False.elim (hf.2.2.2.2 ⟨F₁, xs, hl₁, hnotmem, hve⟩)
  | fail hf₁ =>
    cases h₂ with
    | abs hl₂ hr₂ _ _ _ _ _ => exact False.elim (hf₁.1 ⟨_, _, _, hl₂, hr₂⟩)
    | @dec _ _ _ _ _ h₁' h₂' ts ss σs δ hr₁ hr₂ hl₂ hr₂' hty hlt hls hh₁ hh₂ hcut _ _ _ _ =>
      exact False.elim (hf₁.2.1 ⟨h₁', h₂', ts, ss, σs, δ, hr₁, hr₂, hl₂, hr₂',
        hty, hlt, hls, hh₁, hh₂, hcut⟩)
    | sv hl₂ hr₂ _ _ _ _ _ _ _ _ => exact False.elim (hf₁.2.2.1 ⟨_, _, _, hl₂, hr₂⟩)
    | ori ha hl₂ hr₂ => exact False.elim (hf₁.2.2.2.1 ⟨_, _, _, _, ha, hl₂, hr₂⟩)
    | lf hl₂ hnotmem hve _ _ _ => exact False.elim (hf₁.2.2.2.2 ⟨_, _, hl₂, hnotmem, hve⟩)
    | fail _ => rfl

end UnificationRules

/-! ### Theorem 2: Termination of `hopsu` -/

section Termination

variable {B : Type u} {F : Type v} {V : Type w}

private lemma foldr_fv_mem_of_getElem [DecidableEq V] :
    ∀ (ts : List (NipkowTerm B F V)) (k : ℕ) (hk : k < ts.length) (Y : V),
      Y ∈ ts[k].toTerm.fv → Y ∈ ts.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅
  | [], _, hk, _, _ => by simp at hk
  | t :: _, 0, _, _, hY => by
    simp only [List.foldr_cons, Finset.mem_union]; exact Or.inl hY
  | _ :: ts, k + 1, hk, Y, hY => by
    simp only [List.foldr_cons, Finset.mem_union]
    exact Or.inr (foldr_fv_mem_of_getElem ts k (by simp at hk; omega) Y hY)

private lemma commonPosVars_length_le :
    ∀ (xs ys : List ℕ), (commonPosVars xs ys).length ≤ xs.length
  | [], _ => by simp [commonPosVars]
  | _ :: _, [] => by simp [commonPosVars]
  | x :: xs, y :: ys => by
    simp only [commonPosVars, List.zip_cons_cons, List.filterMap_cons, List.length_cons]
    split_ifs
    · exact Nat.succ_le_succ (commonPosVars_length_le xs ys)
    · exact Nat.le_succ_of_le (commonPosVars_length_le xs ys)

private lemma decSubEqs_fv_subset [DecidableEq V] {sig : Signature B F V}
    (ctx : List (SimpleType B)) (ts ss : List (NipkowTerm B F V)) (σs : List (SimpleType B))
    (hlen_t : ts.length = σs.length) (hlen_s : ss.length = σs.length)
    (hts_wt : ∀ (k : ℕ) (hk : k < ts.length), ts[k].WellTyped sig ctx (σs[k]'(hlen_t ▸ hk)))
    (hss_wt : ∀ (k : ℕ) (hk : k < ss.length), ss[k].WellTyped sig ctx (σs[k]'(hlen_s ▸ hk)))
    (hts_pat : ∀ u ∈ ts, IsNipkowPattern u) (hss_pat : ∀ u ∈ ss, IsNipkowPattern u) :
    PatternUnifProb.fv (decSubEqs ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat) ⊆
      ts.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ ∪
        ss.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ := by
  intro Y hY
  have hmem_fn : ∀ (n : ℕ) (f : Fin n → PatternUnifEq sig),
      Y ∈ PatternUnifProb.fv (List.ofFn f) → ∃ k : Fin n, Y ∈ (f k).fv := by
    intro n f hYn
    induction n with
    | zero => simp [PatternUnifProb.fv_nil] at hYn
    | succ n ih =>
      simp only [List.ofFn_succ, PatternUnifProb.fv_cons, Finset.mem_union] at hYn
      rcases hYn with h0 | hrest
      · exact ⟨0, h0⟩
      · obtain ⟨k, hk⟩ := ih (fun i ↦ f i.succ) hrest; exact ⟨k.succ, hk⟩
  obtain ⟨k, hk⟩ := hmem_fn _ _ hY
  simp only [PatternUnifEq.fv_apply, Finset.mem_union] at hk
  rcases hk with hL | hR
  · exact Finset.mem_union_left _ (foldr_fv_mem_of_getElem ts k.1 (by omega) Y hL)
  · exact Finset.mem_union_right _ (foldr_fv_mem_of_getElem ss k.1 (by omega) Y hR)

private lemma nipkowTerm_toTerm_size_lt_rigid_of_mem {args : List (NipkowTerm B F V)}
    {a : NipkowTerm B F V} (ha : a ∈ args) :
    a.toTerm.size < 1 + (args.map (Term.size ∘ NipkowTerm.toTerm)).sum := by
  have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := Term.size ∘ NipkowTerm.toTerm) ha)
  dsimp [Function.comp] at hle
  omega

/-- Every `StepSU` transition strictly decreases `UnifConfig.measure` in `UnifMeasureLT`
(Theorem 2, lines 508–529). -/
theorem stepSU_measure_lt [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    {C₁ C₂ : UnifConfig sig} (h : StepSU sig T R_A μ hfresh C₁ C₂) :
    UnifMeasureLT C₂.measure C₁.measure := by
  cases h with
  | @abs eq P σ deg used τ τ' lhs' rhs' hlhs hrhs _ _ _ _ _ =>
    let eq' : PatternUnifEq sig :=
      PatternUnifEq.mk (τ :: eq.ctx) lhs' rhs' τ' ‹_› ‹_› ‹_› ‹_›
    have hfv : PatternUnifProb.fv (eq' :: P) = PatternUnifProb.fv (eq :: P) := by
      simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, eq', hlhs, hrhs]
    have hms : Multiset.IsDershowitzMannaLT
        (PatternUnifProb.sizeMultiset (eq' :: P)) (PatternUnifProb.sizeMultiset (eq :: P)) := by
      have h1 : ∀ e : PatternUnifEq sig,
          PatternUnifProb.sizeMultiset (e :: P) = P.sizeMultiset + {e.size} := fun e ↦ by
        simp only [PatternUnifProb.sizeMultiset_def, List.map_cons, ← Multiset.cons_coe,
          ← Multiset.singleton_add, add_comm]
      rw [h1, h1]; refine isDershowitzMannaLT_replace_one _ _ _ fun y hy ↦ ?_
      rw [Multiset.mem_singleton] at hy; subst hy
      simp only [PatternUnifEq.size_apply, eq', hlhs, hrhs, nipkowTerm_toTerm_size_lam]; omega
    simp only [UnifMeasureLT_def, UnifConfig.measure_running]; rw [hfv]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ hms)
  | @dec eq P σ deg used h₁ h₂ ts ss σs δ hr₁ hr₂ hlhs hrhs _ hlen_t hlen_s _ _ _
      hts_wt hss_wt hts_pat hss_pat =>
    let subEqs := decSubEqs eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat
    have hfv_sub : PatternUnifProb.fv (subEqs ++ P) ⊆ PatternUnifProb.fv (eq :: P) := by
      intro Y hY
      rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars (subEqs ++ P),
        PatternUnifProb.lhsVars_append, PatternUnifProb.rhsVars_append] at hY
      have hsub_fv : subEqs.lhsVars ∪ subEqs.rhsVars ⊆
          ts.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ ∪
            ss.foldr (fun a acc ↦ a.toTerm.fv ∪ acc) ∅ := by
        rw [← PatternUnifProb.fv_eq_lhsVars_union_rhsVars]
        exact decSubEqs_fv_subset eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat
      have hP_sub : P.lhsVars ∪ P.rhsVars ⊆ PatternUnifProb.fv P := by
        rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars]
      simp only [Finset.mem_union] at hY
      rcases hY with (hL | hPL) | (hR | hPR)
      · have h1 := hsub_fv (Finset.mem_union_left _ hL)
        simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs,
          nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr₁,
          headAtom_fv_eq_empty_of_isRigid hr₂, Finset.empty_union, Finset.mem_union] at h1 ⊢
        tauto
      · have h1 := hP_sub (Finset.mem_union_left _ hPL)
        simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs,
          nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr₁,
          headAtom_fv_eq_empty_of_isRigid hr₂, Finset.empty_union, Finset.mem_union]
        exact Or.inr h1
      · have h1 := hsub_fv (Finset.mem_union_right _ hR)
        simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs,
          nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr₁,
          headAtom_fv_eq_empty_of_isRigid hr₂, Finset.empty_union, Finset.mem_union] at h1 ⊢
        tauto
      · have h1 := hP_sub (Finset.mem_union_right _ hPR)
        simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs,
          nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr₁,
          headAtom_fv_eq_empty_of_isRigid hr₂, Finset.empty_union, Finset.mem_union]
        exact Or.inr h1
    have hms : Multiset.IsDershowitzMannaLT
        (PatternUnifProb.sizeMultiset (subEqs ++ P)) (PatternUnifProb.sizeMultiset (eq :: P)) := by
      have h1 : ∀ P₁ P₂ : PatternUnifProb sig,
          (P₁ ++ P₂).sizeMultiset = P₂.sizeMultiset + P₁.sizeMultiset := fun P₁ P₂ ↦ by
        simp [PatternUnifProb.sizeMultiset_def, add_comm]
      have h2 : PatternUnifProb.sizeMultiset (eq :: P) = P.sizeMultiset + {eq.size} := by
        simp only [PatternUnifProb.sizeMultiset_def, List.map_cons, ← Multiset.cons_coe,
          ← Multiset.singleton_add, add_comm]
      rw [h1, h2]; refine isDershowitzMannaLT_replace_one _ _ _ fun y hy ↦ ?_
      simp only [PatternUnifProb.sizeMultiset_def, Multiset.mem_coe, List.mem_map] at hy
      obtain ⟨eq', heq', rfl⟩ := hy
      simp only [subEqs, decSubEqs, List.mem_ofFn] at heq'; obtain ⟨k, rfl⟩ := heq'
      simp only [PatternUnifEq.size_apply, hlhs, hrhs, nipkowTerm_toTerm_size_rigid]
      have hlt₁ :=
        nipkowTerm_toTerm_size_lt_rigid_of_mem (List.getElem_mem (by omega : k.1 < ts.length))
      have hlt₂ :=
        nipkowTerm_toTerm_size_lt_rigid_of_mem (List.getElem_mem (by omega : k.1 < ss.length))
      omega
    simp only [UnifMeasureLT_def, UnifConfig.measure_running]
    rcases Nat.lt_or_eq_of_le (Finset.card_le_card hfv_sub) with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hms)
  | @sv eq P σ deg used F₀ xs ys τs δ hlhs hrhs _ hF hlen_xs hlen_ys hxs ϑ hwt hpat hϑ =>
    let H :=
      (hfresh.freshVar (mkArrow (svTargetTypes δ xs τs hlen_xs (commonPosVars xs ys)) (.base δ))
        (used ∪ PatternUnifProb.fv (eq :: P))).1
    have hfv_sub : PatternUnifProb.fv (P.subst hwt hpat) ⊆
        insert H (PatternUnifProb.fv P \ {F₀}) := by
      intro Y hY
      have hY1 := P.fv_subst_subset hwt hpat hY; rw [hϑ] at hY1
      have hY2 := PatternSubst.fvOn_singlePatternSubst_subset (PatternUnifProb.fv P) F₀
        (by rw [projFlexTerm_toTerm_fv]) hY1
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton,
        Finset.mem_insert] at hY2 ⊢
      tauto
    have hfv_card : (PatternUnifProb.fv (P.subst hwt hpat)).card ≤
        (PatternUnifProb.fv (eq :: P)).card := by
      have h1 : PatternUnifProb.fv (eq :: P) = insert F₀ (PatternUnifProb.fv P) := by
        ext Z
        simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs,
          nipkowTerm_toTerm_fv_flex, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [h1]
      have h2 := Finset.card_le_card hfv_sub
      have h3 := Finset.card_insert_le H (PatternUnifProb.fv P \ {F₀})
      have h4 :
          (insert F₀ (PatternUnifProb.fv P)).card = (PatternUnifProb.fv P \ {F₀}).card + 1 := by
        by_cases hmem : F₀ ∈ PatternUnifProb.fv P
        · have hsub1 : ({F₀} : Finset V) ⊆ PatternUnifProb.fv P :=
            Finset.singleton_subset_iff.mpr hmem
          have hc := Finset.card_sdiff_add_card_eq_card hsub1
          simp only [Finset.card_singleton] at hc
          rw [Finset.insert_eq_of_mem hmem]; omega
        · rw [Finset.card_insert_of_notMem hmem, Finset.sdiff_singleton_eq_erase,
            Finset.erase_eq_of_notMem hmem]
      omega
    have hms : Multiset.IsDershowitzMannaLT
        (P.subst hwt hpat).sizeMultiset (PatternUnifProb.sizeMultiset (eq :: P)) := by
      have hle : ∀ eq' : PatternUnifEq sig, (eq'.subst hwt hpat).size ≤ eq'.size := by
        intro eq'
        have hsub_u : ∀ X u, ϑ X = some u →
            ∃ xs' τs' H' zs', u = projFlexTerm F xs' τs' H' zs' ∧ zs'.length ≤ τs'.length := by
          intro X u hu; rw [hϑ] at hu; simp only [singlePatternSubst_apply] at hu
          split_ifs at hu with hX; cases hu
          refine ⟨xs, τs, H, commonPosVars xs ys, rfl, ?_⟩
          rw [← hlen_xs]; exact commonPosVars_length_le xs ys
        have hl := subst_projFlexTerm_size_le hwt hsub_u eq'.lhs_wt
        have hr := subst_projFlexTerm_size_le hwt hsub_u eq'.rhs_wt
        simp only [PatternUnifEq.size_apply, PatternUnifEq.subst_lhs, PatternUnifEq.subst_rhs]
        omega
      have hfa : List.Forall₂ (· ≤ ·)
          ((P.subst hwt hpat).map PatternUnifEq.size) (P.map PatternUnifEq.size) := by
        rw [List.forall₂_iff_get]
        refine ⟨by simp [PatternUnifProb.subst_def], fun k hk₁ hk₂ ↦ ?_⟩
        simp only [PatternUnifProb.subst_def, List.get_eq_getElem, List.getElem_map]
        exact hle (P[k]'(by simpa [PatternUnifProb.subst_def] using hk₁))
      simpa [PatternUnifProb.sizeMultiset_def] using
        isDershowitzMannaLT_cons_of_forall₂_le eq.size hfa
    simp only [UnifMeasureLT_def, UnifConfig.measure_running]
    rcases Nat.lt_or_eq_of_le hfv_card with hlt | heq
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hms)
  | @ori eq P σ deg used a ss F₀ xs ha hlhs hrhs =>
    have hfv : PatternUnifProb.fv (eq.swap :: P) = PatternUnifProb.fv (eq :: P) := by
      simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, PatternUnifEq.swap_lhs,
        PatternUnifEq.swap_rhs, Finset.union_comm]
    have hms :
        PatternUnifProb.sizeMultiset (eq.swap :: P) = PatternUnifProb.sizeMultiset (eq :: P) := by
      simp [PatternUnifProb.sizeMultiset_def, PatternUnifEq.size_apply,
        PatternUnifEq.swap_lhs, PatternUnifEq.swap_rhs, add_comm]
    have hrf : PatternUnifProb.rigidFlexCount (eq.swap :: P) <
        PatternUnifProb.rigidFlexCount (eq :: P) := by
      simp only [PatternUnifProb.rigidFlexCount_def, PatternUnifEq.isRigidFlex_apply,
        PatternUnifEq.swap_lhs, PatternUnifEq.swap_rhs, List.countP_cons, NipkowTerm.isRigid_rigid,
        NipkowTerm.isRigid_flex, NipkowTerm.isFlex_flex, NipkowTerm.isFlex_rigid, hlhs, hrhs,
        Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      omega
    simp only [UnifMeasureLT_def, UnifConfig.measure_running]; rw [hfv, hms]
    exact Prod.Lex.right _ (Prod.Lex.right _ hrf)
  | @lf eq P σ deg used F₀ xs hlhs hnotmem hve ϑ hwt hpat hϑ =>
    let V₀ := insert F₀ eq.rhs.toTerm.fv
    let avoid₀ := used ∪ PatternUnifProb.fv (eq :: P)
    have hsub : V₀ ⊆ avoid₀ := by
      intro Z hZ
      refine Finset.mem_union_right _ ?_
      simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs,
        nipkowTerm_toTerm_fv_flex, V₀] at hZ ⊢
      exact Finset.mem_union_left _ hZ
    have hspec := varelimsu_spec sig eq F₀ xs avoid₀ hlhs hnotmem hsub
    dsimp only at hspec
    have hfv_card_V₀ : (PatternSubst.fvOn V₀ ϑ).card ≤ eq.rhs.toTerm.fv.card := by
      rw [hϑ]; exact hspec.2.2.2.2 hve
    have hfv_sub : PatternUnifProb.fv (P.subst hwt hpat) ⊆
        PatternSubst.fvOn V₀ ϑ ∪ (PatternUnifProb.fv P \ V₀) := by
      intro Y hY
      obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (P.fv_subst_subset hwt hpat hY)
      by_cases hXV : X ∈ V₀
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨X, hXV, hYX⟩)
      · have hnone : ϑ X = none := by
          simp only [hϑ, restrictPatternSubst_apply, V₀, hXV, ↓reduceIte]
        rw [hnone, Finset.mem_singleton] at hYX; subst hYX
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hX, hXV⟩)
    have hfv_eq : PatternUnifProb.fv (eq :: P) = V₀ ∪ PatternUnifProb.fv P := by
      ext Z
      simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, V₀, hlhs,
        nipkowTerm_toTerm_fv_flex, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    have hlt : (PatternUnifProb.fv (P.subst hwt hpat)).card <
        (PatternUnifProb.fv (eq :: P)).card := by
      have h1 := Finset.card_le_card hfv_sub
      have h2 := Finset.card_union_le (PatternSubst.fvOn V₀ ϑ) (PatternUnifProb.fv P \ V₀)
      have h3 : (V₀ ∪ PatternUnifProb.fv P).card = V₀.card + (PatternUnifProb.fv P \ V₀).card := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have h4 : V₀.card = eq.rhs.toTerm.fv.card + 1 := Finset.card_insert_of_notMem hnotmem
      rw [hfv_eq, h3, h4]; omega
    simp only [UnifMeasureLT_def, UnifConfig.measure_running]
    exact Prod.Lex.left _ _ hlt
  | @fail eq P σ deg used _ =>
    have hlt : (0 : ℕ) < (PatternUnifProb.fv (eq :: P)).card ∨
        ((0 : ℕ) = (PatternUnifProb.fv (eq :: P)).card ∧
          Multiset.IsDershowitzMannaLT 0 (PatternUnifProb.sizeMultiset (eq :: P))) := by
      rcases Nat.eq_zero_or_pos (PatternUnifProb.fv (eq :: P)).card with h0 | hpos
      · exact Or.inr ⟨h0.symm, ⟨0, 0, PatternUnifProb.sizeMultiset (eq :: P),
          by simp [PatternUnifProb.sizeMultiset_def], by simp, by simp, by simp⟩⟩
      · exact Or.inl hpos
    simp only [UnifMeasureLT_def, UnifConfig.measure_running, UnifConfig.measure_fail]
    rcases hlt with hlt | ⟨heq, hms⟩
    · exact Prod.Lex.left _ _ hlt
    · rw [heq]; exact Prod.Lex.right _ (Prod.Lex.left _ _ hms)

/-- Well-foundedness / termination of `StepSU` (Theorem 2, line 529). -/
theorem stepSU_terminating [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) (hfresh : HasFreshVars sig) :
    Relation.IsTerminating (StepSU sig T R_A μ hfresh) :=
  Subrelation.wf (fun h ↦ stepSU_measure_lt h)
    (InvImage.wf UnifConfig.measure wellFounded_unifMeasureLT)

/-- Characterization of normal forms of `StepSU`: either `fail` or `running [] σ deg used`
(Theorem 2, lines 502, 529). -/
theorem isNormalForm_stepSU_iff [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) (hfresh : HasFreshVars sig)
    (C : UnifConfig sig) :
    Relation.IsNormalForm (StepSU sig T R_A μ hfresh) C ↔
      C = .fail ∨ ∃ σ deg used, C = .running [] σ deg used := by
  constructor
  · intro hnf
    cases C with
    | fail => exact Or.inl rfl
    | running P σ deg used =>
      cases P with
      | nil => exact Or.inr ⟨σ, deg, used, rfl⟩
      | cons eq P =>
        exfalso
        rcases stepsu_rule_exhaustive sig T R_A μ deg (used ∪ PatternUnifProb.fv (eq :: P)) eq with
          h1 | h2 | h3 | h4 | h5 | h6
        · obtain ⟨τ, lhs', rhs', hl, hr⟩ := h1
          have hwt_l := eq.lhs_wt; have hwt_r := eq.rhs_wt
          rw [hl] at hwt_l; rw [hr] at hwt_r
          cases hty_eq : eq.ty with
          | base _ => rw [hty_eq] at hwt_l; cases hwt_l
          | arrow τ₁ τ' =>
            rw [hty_eq] at hwt_l hwt_r
            cases hwt_l with
            | lam hl_wt =>
              cases hwt_r with
              | lam hr_wt =>
                have hp_l := eq.lhs_pat; rw [hl, isNipkowPattern_lam] at hp_l
                have hp_r := eq.rhs_pat; rw [hr, isNipkowPattern_lam] at hp_r
                exact hnf _ (StepSU.abs hl hr hty_eq hl_wt hr_wt hp_l hp_r)
        · obtain ⟨h₁, h₂, ts, ss, σs, δ, hr₁, hr₂, hl, hr, hty, hlt, hls, hh₁, hh₂, hcut⟩ := h2
          have hwt_l := eq.lhs_wt; have hwt_r := eq.rhs_wt
          rw [hl, hty] at hwt_l; rw [hr, hty] at hwt_r
          obtain ⟨τs₁, hh₁', hlen₁, hts_wt⟩ :
              ∃ τs₁, h₁.hasType sig eq.ctx (mkArrow τs₁ (.base δ)) ∧
                ∃ hlen : ts.length = τs₁.length,
                  ∀ (k : ℕ) (hk : k < ts.length),
                    ts[k].WellTyped sig eq.ctx (τs₁[k]'(hlen ▸ hk)) := by
            cases hwt_l with | rigid _ hh hlen hargs => exact ⟨_, hh, hlen, hargs⟩
          obtain ⟨τs₂, hh₂', hlen₂, hss_wt⟩ :
              ∃ τs₂, h₂.hasType sig eq.ctx (mkArrow τs₂ (.base δ)) ∧
                ∃ hlen : ss.length = τs₂.length,
                  ∀ (k : ℕ) (hk : k < ss.length),
                    ss[k].WellTyped sig eq.ctx (τs₂[k]'(hlen ▸ hk)) := by
            cases hwt_r with | rigid _ hh hlen hargs => exact ⟨_, hh, hlen, hargs⟩
          have hτ₁ := (mkArrow_base_inj (headAtom_hasType_unique hh₁' hh₁)).1
          have hτ₂ := (mkArrow_base_inj (headAtom_hasType_unique hh₂' hh₂)).1
          subst hτ₁; subst hτ₂
          have hp_l := eq.lhs_pat; rw [hl, isNipkowPattern_rigid] at hp_l
          have hp_r := eq.rhs_pat; rw [hr, isNipkowPattern_rigid] at hp_r
          exact hnf _ (StepSU.dec hr₁ hr₂ hl hr hty hlt hls hh₁ hh₂ hcut hts_wt hss_wt
            hp_l.2 hp_r.2)
        · obtain ⟨F₀, xs, ys, hl, hr⟩ := h3
          have hwt_l := eq.lhs_wt; have hwt_r := eq.rhs_wt
          rw [hl] at hwt_l; rw [hr] at hwt_r
          cases hty_eq : eq.ty with
          | arrow _ _ => rw [hty_eq] at hwt_l; cases hwt_l
          | base δ =>
            rw [hty_eq] at hwt_l hwt_r
            obtain ⟨τs, hF, hlen_xs, hxs⟩ : ∃ τs,
                sig.varType F₀ = mkArrow τs (.base δ) ∧ ∃ hlen : xs.length = τs.length,
                  ∀ (k : ℕ) (hk : k < xs.length), eq.ctx[xs[k]]? = some (τs[k]'(hlen ▸ hk)) := by
              cases hwt_l with | flex hF hlen hxs => exact ⟨_, hF, hlen, hxs⟩
            obtain ⟨τs', hF', hlen_ys⟩ : ∃ τs',
                sig.varType F₀ = mkArrow τs' (.base δ) ∧ ys.length = τs'.length := by
              cases hwt_r with | flex hF' hlen _ => exact ⟨_, hF', hlen⟩
            have hτs := (mkArrow_base_inj (hF.symm.trans hF')).1
            subst hτs
            let zs := commonPosVars xs ys
            let ζs := svTargetTypes δ xs τs hlen_xs zs
            let H :=
              (hfresh.freshVar (mkArrow ζs (.base δ)) (used ∪ PatternUnifProb.fv (eq :: P))).1
            have hH_ty : sig.varType H = mkArrow ζs (.base δ) :=
              (hfresh.freshVar (mkArrow ζs (.base δ)) (used ∪ PatternUnifProb.fv (eq :: P))).2.2
            have hp_l := eq.lhs_pat; rw [hl, isNipkowPattern_flex] at hp_l
            let ϑ := singlePatternSubst F₀ (projFlexTerm F xs τs H zs)
            have hwt_ϑ : IsWellTypedPatternSubst sig ϑ := by
              intro X t ht; simp only [ϑ, singlePatternSubst_apply] at ht; split_ifs at ht with hX
              subst hX; cases ht; rw [hF]
              exact projFlexTerm_wellTyped hH_ty hlen_xs hxs
                (svTargetTypes_length δ xs τs hlen_xs zs).symm
                (fun z hz ↦ commonPosVars_mem_left hz)
                (svTargetTypes_lookup hlen_xs hxs zs fun z hz ↦ commonPosVars_mem_left hz)
            have hpat_ϑ : IsPatternPatternSubst ϑ := by
              intro X t ht; simp only [ϑ, singlePatternSubst_apply] at ht; split_ifs at ht with hX
              subst hX; cases ht
              exact projFlexTerm_isNipkowPattern xs τs H (commonPosVars_nodup hp_l)
                fun z hz ↦ commonPosVars_mem_left hz
            exact hnf _ (StepSU.sv hl hr hty_eq hF hlen_xs hlen_ys hxs hwt_ϑ hpat_ϑ rfl)
        · obtain ⟨a, ss, F₀, xs, ha, hl, hr⟩ := h4; exact hnf _ (StepSU.ori ha hl hr)
        · obtain ⟨F₀, xs, hl, hnotmem, hve⟩ := h5
          have hsub : insert F₀ eq.rhs.toTerm.fv ⊆ used ∪ PatternUnifProb.fv (eq :: P) := by
            intro Z hZ
            refine Finset.mem_union_right _ ?_
            simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hl,
              nipkowTerm_toTerm_fv_flex] at hZ ⊢
            exact Finset.mem_union_left _ hZ
          have hspec := varelimsu_spec sig eq F₀ xs (used ∪ PatternUnifProb.fv (eq :: P))
            hl hnotmem hsub
          exact hnf _ (StepSU.lf hl hnotmem hve hspec.1 hspec.2.1 rfl)
        · exact hnf _ (StepSU.fail h6)
  · rintro (rfl | ⟨σ, deg, used, rfl⟩) C' hstep <;> cases hstep

/-- The similarity-based higher-order pattern unification algorithm `hopsu := nf(stepsu)`
(Section 3, lines 465–471). -/
noncomputable def hopsu [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) (hfresh : HasFreshVars sig)
    (C : UnifConfig sig) : UnifConfig sig :=
  (stepSU_terminating sig T R_A μ hfresh).normalForm C

/-- **Theorem 2** (`\label{thm:termination}`, lines 500–530): `hopsu` terminates for every input
configuration either with `running [] σ deg used` (`∅; σ; deg`) or with `fail` (`⊥`). -/
theorem hopsu_termination [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) (hfresh : HasFreshVars sig)
    (C : UnifConfig sig) :
    Relation.IsTerminating (StepSU sig T R_A μ hfresh) ∧
    Relation.HasNormalForm (StepSU sig T R_A μ hfresh) C (hopsu sig T R_A μ hfresh C) ∧
    ((∃ σ deg used, hopsu sig T R_A μ hfresh C = .running [] σ deg used) ∨
      hopsu sig T R_A μ hfresh C = .fail) := by
  have hterm := stepSU_terminating sig T R_A μ hfresh
  have hnf := hterm.hasNormalForm_normalForm C
  refine ⟨hterm, hnf, ?_⟩
  rcases (isNormalForm_stepSU_iff sig T R_A μ hfresh _).mp hnf.2 with hfail | ⟨σ, deg, used, hrun⟩
  · exact Or.inr hfail
  · exact Or.inl ⟨σ, deg, used, hrun⟩

/-- Corollary of Theorem 2 for the initial configuration `{s ≃^?_{R,μ} t}; ε; 1` (line 465). -/
theorem hopsu_terminates_from_eq [DecidableEq V] (sig : Signature B F V) (T : TNorm)
    (R_A : FuzzyRel (HeadAtom F V)) (μ : unitInterval) (hfresh : HasFreshVars sig)
    (eq : PatternUnifEq sig) :
    let res := hopsu sig T R_A μ hfresh (UnifConfig.init eq)
    Relation.HasNormalForm (StepSU sig T R_A μ hfresh) (UnifConfig.init eq) res ∧
    ((∃ σ deg used, res = .running [] σ deg used) ∨ res = .fail) :=
  ⟨(hopsu_termination sig T R_A μ hfresh _).2.1, (hopsu_termination sig T R_A μ hfresh _).2.2⟩

/-- Any reachable normal form under `StepSU` equals `hopsu` (by determinism and confluence). -/
theorem stepSU_eq_hopsu_of_hasNormalForm [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    {C C' : UnifConfig sig}
    (hsteps : Relation.ReflTransGen (StepSU sig T R_A μ hfresh) C C')
    (hnf : Relation.IsNormalForm (StepSU sig T R_A μ hfresh) C') :
    C' = hopsu sig T R_A μ hfresh C := by
  have hloc : Relation.IsLocallyConfluent (StepSU sig T R_A μ hfresh) := by
    intro a b c hab hac
    rw [stepsu_det_unique hab hac]
    exact Relation.Joinable.refl _ _
  exact Relation.normalForm_unique_of_isTerminating_of_isLocallyConfluent
    (stepSU_terminating sig T R_A μ hfresh) hloc ⟨hsteps, hnf⟩
    (hopsu_termination sig T R_A μ hfresh C).2.1

/-- Inductive principle along `StepSU` derivations to the `hopsu` normal form. -/
theorem hopsu_induction [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    (Q : UnifConfig sig → Prop)
    (hstep : ∀ C₁ C₂, Q C₁ → StepSU sig T R_A μ hfresh C₁ C₂ → Q C₂)
    {C : UnifConfig sig} (hC : Q C) :
    Q (hopsu sig T R_A μ hfresh C) := by
  have hgen : ∀ C', Relation.ReflTransGen (StepSU sig T R_A μ hfresh) C C' → Q C' := by
    intro C' hrtc
    induction hrtc with
    | refl => exact hC
    | tail _ h ih => exact hstep _ _ ih h
  exact hgen _ (hopsu_termination sig T R_A μ hfresh C).2.1.1

/-- Configuration invariant preserved by `StepSU` relative to initial variable set `V₀`. -/
def StepSUConfigInv [DecidableEq V] (sig : Signature B F V) (V₀ : Finset V) :
    UnifConfig sig → Prop
  | .fail => True
  | .running P σ _ used =>
      IsWellTypedSubst sig σ ∧
      V₀ ⊆ used ∧
      PatternUnifProb.fv P ⊆ used ∧
      (∀ X, X ∉ used → σ X = .fvar X) ∧
      (∀ X ∈ used, (σ X).fv ⊆ used)

/-- Every `StepSU` step between running configurations grows `used` monotonically. -/
lemma stepSU_used_subset [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    {P₁ P₂ : PatternUnifProb sig} {σ₁ σ₂ : Subst B F V} {deg₁ deg₂ : unitInterval}
    {used₁ used₂ : Finset V}
    (hstep : StepSU sig T R_A μ hfresh (.running P₁ σ₁ deg₁ used₁)
      (.running P₂ σ₂ deg₂ used₂)) :
    used₁ ⊆ used₂ := by
  cases hstep with
  | abs | dec | ori => exact Finset.Subset.rfl
  | sv =>
    exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  | @lf eq P _ _ _ F₀ xs hlhs hnotmem _ _ _ _ _ =>
    let V₀ := insert F₀ eq.rhs.toTerm.fv
    let avoid₀ := used₁ ∪ PatternUnifProb.fv (eq :: P)
    have hsub : V₀ ⊆ avoid₀ := by
      intro Z hZ
      refine Finset.mem_union_right _ ?_
      simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs,
        nipkowTerm_toTerm_fv_flex, V₀] at hZ ⊢
      exact Finset.mem_union_left _ hZ
    have hspec := varelimsu_spec sig eq F₀ xs avoid₀ hlhs hnotmem hsub
    exact Finset.subset_union_left.trans hspec.2.2.1

/-- `UnifConfig.init eq` satisfies `StepSUConfigInv sig V₀` whenever `V₀ ⊆ eq.fv`. -/
lemma stepSUConfigInv_init [DecidableEq V] {sig : Signature B F V}
    (eq : PatternUnifEq sig) {V₀ : Finset V} (hV₀ : V₀ ⊆ eq.fv) :
    StepSUConfigInv sig V₀ (UnifConfig.init eq) := by
  refine ⟨isWellTypedSubst_id sig, hV₀, ?_, fun _ _ ↦ rfl, fun X hX ↦ ?_⟩
  · simp [PatternUnifProb.fv_cons, PatternUnifProb.fv_nil]
  · simp only [idSubst_apply, Term.fv_fvar, Finset.singleton_subset_iff]
    exact hX

@[simp]
lemma PatternSubst.toSubst_apply (ϑ : PatternSubst B F V) (X : V) :
    ϑ.toSubst X = match ϑ X with | some t => t.toTerm | none => .fvar X :=
  rfl

private lemma subst_fv_subset_used [DecidableEq V] {σ : Subst B F V} {t : Term B F V}
    {used : Finset V} (ht : t.fv ⊆ used) (hσ : ∀ X ∈ used, (σ X).fv ⊆ used) :
    (t.subst σ).fv ⊆ used := by
  intro Y hY
  obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (fv_subst_subset σ t hY)
  exact hσ X (ht hX) hYX

/-- `StepSU` preserves `StepSUConfigInv`. -/
theorem stepSU_preserves_inv [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    {V₀ : Finset V} {C₁ C₂ : UnifConfig sig}
    (hinv : StepSUConfigInv sig V₀ C₁) (hstep : StepSU sig T R_A μ hfresh C₁ C₂) :
    StepSUConfigInv sig V₀ C₂ := by
  cases hstep with
  | @abs eq P σ deg used τ τ' lhs' rhs' hlhs hrhs _ _ _ _ _ =>
    obtain ⟨hσ, hV₀, hfv, hid, hfv_σ⟩ := hinv
    refine ⟨hσ, hV₀, ?_, hid, hfv_σ⟩
    intro Y hY; apply hfv
    simpa [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs] using hY
  | @dec eq P σ deg used h₁ h₂ ts ss σs δ hr₁ hr₂ hlhs hrhs _ hlen_t hlen_s _ _ _
      hts_wt hss_wt hts_pat hss_pat =>
    obtain ⟨hσ, hV₀, hfv, hid, hfv_σ⟩ := hinv
    refine ⟨hσ, hV₀, ?_, hid, hfv_σ⟩
    intro Y hY; apply hfv
    rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars, PatternUnifProb.lhsVars_append,
      PatternUnifProb.rhsVars_append] at hY
    have hsub := decSubEqs_fv_subset eq.ctx ts ss σs hlen_t hlen_s hts_wt hss_wt hts_pat hss_pat
    rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars] at hsub
    have hP : P.lhsVars ∪ P.rhsVars ⊆ PatternUnifProb.fv P := by
      rw [PatternUnifProb.fv_eq_lhsVars_union_rhsVars]
    simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, hrhs,
      nipkowTerm_toTerm_fv_rigid, headAtom_fv_eq_empty_of_isRigid hr₁,
      headAtom_fv_eq_empty_of_isRigid hr₂, Finset.empty_union, Finset.mem_union] at hsub ⊢
    rcases Finset.mem_union.mp hY with hL | hR
    · rcases Finset.mem_union.mp hL with hsubL | hPL
      · rcases Finset.mem_union.mp (hsub (Finset.mem_union_left _ hsubL)) with h | h <;> simp [h]
      · exact Or.inr (hP (Finset.mem_union_left _ hPL))
    · rcases Finset.mem_union.mp hR with hsubR | hPR
      · rcases Finset.mem_union.mp (hsub (Finset.mem_union_right _ hsubR)) with h | h <;> simp [h]
      · exact Or.inr (hP (Finset.mem_union_right _ hPR))
  | @sv eq P σ deg used F₀ xs ys τs δ hlhs hrhs _ _ hlen_xs _ _ ϑ hwt hpat hϑ =>
    obtain ⟨hσ, hV₀, hfv, hid, hfv_σ⟩ := hinv
    let zs := commonPosVars xs ys
    let avoid₀ := used ∪ PatternUnifProb.fv (eq :: P)
    let H := (hfresh.freshVar (mkArrow (svTargetTypes δ xs τs hlen_xs zs) (.base δ)) avoid₀).1
    let used' := insert H avoid₀
    have hF₀_mem : F₀ ∈ avoid₀ := Finset.mem_union_right _ (by
      simp [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs, Term.fv_apps])
    have hH_ne_F₀ : H ≠ F₀ := fun heq ↦
      (hfresh.freshVar _ avoid₀).2.1 (heq ▸ hF₀_mem)
    have hused_sub : used ⊆ used' := Finset.subset_union_left.trans (Finset.subset_insert _ _)
    have hϑ_fv : ∀ Y ∈ used', (ϑ.toSubst Y).fv ⊆ used' := by
      intro Y hY
      simp only [PatternSubst.toSubst_apply, hϑ, singlePatternSubst_apply]
      split_ifs with hYF
      · dsimp only [used', H, avoid₀, zs]
        simp [projFlexTerm_toTerm_fv]
      · simp [hY]
    refine ⟨hσ.comp hwt.toSubst, hV₀.trans hused_sub, ?_, ?_, ?_⟩
    · intro Y hY
      obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (P.fv_subst_subset hwt hpat hY)
      have hX_av : X ∈ avoid₀ := Finset.mem_union_right _
        (by simp [PatternUnifProb.fv_cons, hX])
      have hX_sub : (match ϑ X with | some t => t.toTerm.fv | none => {X}) ⊆ used' := by
        simp only [hϑ, singlePatternSubst_apply]
        split_ifs
        · dsimp only [used', H, avoid₀, zs]
          simp [projFlexTerm_toTerm_fv]
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hX_av)
      exact hX_sub hYX
    · intro X hX
      have hX_used : X ∉ used := fun h ↦ hX (hused_sub h)
      have hXF₀ : X ≠ F₀ := fun h ↦ hX (Finset.mem_insert_of_mem (h ▸ hF₀_mem))
      simp [compSubst_apply, hid X hX_used, PatternSubst.toSubst_apply, hϑ,
        singlePatternSubst_apply, hXF₀]
    · intro X hX
      by_cases hX_used : X ∈ used
      · rw [compSubst_apply]
        exact subst_fv_subset_used ((hfv_σ X hX_used).trans hused_sub) hϑ_fv
      · have hX_eq_H : X = H := by
          dsimp only [used', H, avoid₀, zs] at hX ⊢
          rcases Finset.mem_insert.mp hX with rfl | hXav
          · rfl
          · rcases Finset.mem_union.mp hXav with h | h
            · exact absurd h hX_used
            · exact absurd (hfv h) hX_used
        have hϑH : ϑ H = none := by simp [hϑ, singlePatternSubst_apply, hH_ne_F₀]
        rw [compSubst_apply, hid X hX_used, subst_fvar, hX_eq_H, PatternSubst.toSubst_apply,
          hϑH, Term.fv_fvar, Finset.singleton_subset_iff]
        exact Finset.mem_insert_self _ _
  | @ori eq P σ deg used a ss F₀ xs _ hlhs hrhs =>
    obtain ⟨hσ, hV₀, hfv, hid, hfv_σ⟩ := hinv
    refine ⟨hσ, hV₀, ?_, hid, hfv_σ⟩
    intro Y hY; apply hfv
    simpa [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply,
      PatternUnifEq.swap_lhs, PatternUnifEq.swap_rhs, Finset.union_comm] using hY
  | @lf eq P σ deg used F₀ xs hlhs hnotmem hve ϑ hwt hpat hϑ =>
    obtain ⟨hσ, hV₀, hfv, hid, hfv_σ⟩ := hinv
    let V_lf := insert F₀ eq.rhs.toTerm.fv
    let avoid₀ := used ∪ PatternUnifProb.fv (eq :: P)
    let res := varelimsu sig [eq] idPatternSubst avoid₀
    have hV_lf_sub : V_lf ⊆ avoid₀ := by
      intro Z hZ
      refine Finset.mem_union_right _ ?_
      simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs,
        nipkowTerm_toTerm_fv_flex, V_lf] at hZ ⊢
      exact Finset.mem_union_left _ hZ
    have hV_lf_used : V_lf ⊆ used := by
      intro Z hZ; apply hfv
      simp only [PatternUnifProb.fv_cons, PatternUnifEq.fv_apply, hlhs,
        nipkowTerm_toTerm_fv_flex, V_lf] at hZ ⊢
      exact Finset.mem_union_left _ hZ
    have hspec := varelimsu_spec sig eq F₀ xs avoid₀ hlhs hnotmem hV_lf_sub
    dsimp only at hspec
    have havoid_sub : avoid₀ ⊆ res.2.2 := hspec.2.2.1
    have hused_sub : used ⊆ res.2.2 := Finset.subset_union_left.trans havoid_sub
    have hϑ_fv_gen : ∀ X, X ∈ avoid₀ → (ϑ.toSubst X).fv ⊆ res.2.2 := by
      intro X hX
      rw [PatternSubst.toSubst_apply]
      cases h1 : ϑ X with
      | none => simp [havoid_sub hX]
      | some u =>
        intro Y hY
        rcases Finset.mem_union.mp (hspec.2.2.2.1 X u (hϑ ▸ h1) hY) with h1' | h2'
        · exact havoid_sub (hV_lf_sub h1')
        · exact (Finset.mem_sdiff.mp h2').1
    have hϑ_fv : ∀ X ∈ res.2.2, (ϑ.toSubst X).fv ⊆ res.2.2 := by
      intro X hX
      by_cases hX_av : X ∈ avoid₀
      · exact hϑ_fv_gen X hX_av
      · have hnone : ϑ X = none := by
          simp only [hϑ, restrictPatternSubst_apply]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hX_av (hV_lf_sub h))
        simp [PatternSubst.toSubst_apply, hnone, hX]
    refine ⟨hσ.comp hwt.toSubst, hV₀.trans hused_sub, ?_, ?_, ?_⟩
    · intro Y hY
      obtain ⟨X, hX, hYX⟩ := Finset.mem_biUnion.mp (P.fv_subst_subset hwt hpat hY)
      have hX_av : X ∈ avoid₀ := Finset.mem_union_right _
        (by simp [PatternUnifProb.fv_cons, hX])
      cases h1 : ϑ X with
      | none =>
        rw [h1, Finset.mem_singleton] at hYX; subst hYX
        exact havoid_sub hX_av
      | some u =>
        rw [h1] at hYX
        rcases Finset.mem_union.mp (hspec.2.2.2.1 X u (hϑ ▸ h1) hYX) with h1' | h2'
        · exact havoid_sub (hV_lf_sub h1')
        · exact (Finset.mem_sdiff.mp h2').1
    · intro X hX
      have hX_used : X ∉ used := fun h ↦ hX (hused_sub h)
      have hX_V : X ∉ V_lf := fun h ↦ hX (hused_sub (hV_lf_used h))
      have hnone : ϑ X = none := by simp [hϑ, restrictPatternSubst_apply, V_lf, hX_V]
      simp [compSubst_apply, hid X hX_used, PatternSubst.toSubst_apply, hnone]
    · intro X hX
      by_cases hX_used : X ∈ used
      · rw [compSubst_apply]
        exact subst_fv_subset_used ((hfv_σ X hX_used).trans hused_sub) hϑ_fv
      · have hX_V : X ∉ V_lf := fun h ↦ hX_used (hV_lf_used h)
        have hnone : ϑ X = none := by simp [hϑ, restrictPatternSubst_apply, V_lf, hX_V]
        simp [compSubst_apply, hid X hX_used, PatternSubst.toSubst_apply, hnone, hX]
  | fail _ => trivial

/-- `hopsu` preserves `StepSUConfigInv`. -/
theorem hopsu_preserves_inv [DecidableEq V] {sig : Signature B F V} {T : TNorm}
    {R_A : FuzzyRel (HeadAtom F V)} {μ : unitInterval} {hfresh : HasFreshVars sig}
    {V₀ : Finset V} {C : UnifConfig sig} (hinv : StepSUConfigInv sig V₀ C) :
    StepSUConfigInv sig V₀ (hopsu sig T R_A μ hfresh C) :=
  hopsu_induction (StepSUConfigInv sig V₀) (fun _ _ ↦ stepSU_preserves_inv) hinv

end Termination

end Papers.arxiv_2507_13208
