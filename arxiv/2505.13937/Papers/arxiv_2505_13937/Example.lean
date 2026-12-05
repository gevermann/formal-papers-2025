module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merina Aruja, Lisa Mathew, Jayakrishna
   Vijayakumar, "On Quantum Context-Free Grammars", arXiv:2505.13937,
   https://arxiv.org/abs/2505.13937. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13937.FiniteSupport

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full Formalization of Example 1 (`arXiv:2505.13937`, `main.tex:244-304`)

This file completely formalizes Example 1 (`main.tex:244-304`),
the 4-dimensional quantum context-free grammar `G = ({I, A, B}, {a, b}, I, P)` with productions
`I → aIB`, `I → aB`, `I → aABB`, `A → a`, `B → b` and the explicit amplitude vectors of
`main.tex:246-247`.

## Main results

* `exampleGrammar_satisfiesRowNorm`, `exampleGrammar_satisfiesPairwiseSeparabilityB`,
  `exampleGrammar_leftmost_collision_orthogonal`: verification of Condition (1), Condition (2b),
  and leftmost-reachable Condition (2a).
* `exampleGrammar_not_satisfiesSeparabilityA`: explicit witness that under unrestricted
  sentential-form reachability, `aAbB → aabB` (`A → a`) and `aaBB → aabB` (`B → b`) collide with
  non-orthogonal inner product `Complex.I ≠ 0`.
* `exampleGrammar_not_isUnitaryEvolution_a`, `exampleGrammar_not_isUnitaryEvolution_b` (and
  leftmost counterparts): verification that Example 1 itself fails Definition 7 unitarity for both
  `U_a` (column `(aIB, I → aIB)` has squared norm `1/3 ≠ 1`) and `U_b` (row `I` is identically
  zero).
* `exampleGrammar_wordAmp_ab`, `exampleGrammar_wordProb_ab`: exact amplitude (`main.tex:297`) and
  probability `f(ab) = 1 / 12` (`main.tex:301`) for `n = 1`.
* `exampleGrammar_derivOne_amp`, `exampleGrammar_derivTwo_amp`, `exampleGrammar_wordAmp_anbn`,
  `exampleGrammar_wordProb_anbn`, `exampleGrammar_wordProb_anbn_lt_one`: exact classification of
  all leftmost derivations of `aⁿbⁿ` (`n ≥ 2`), exact derivation and total amplitudes
  (`main.tex:274, 290, 292`), and exact probability `f(aⁿbⁿ) = 8(2 + √3) / 48ⁿ < 1`
  (`main.tex:293`).
* `exampleGrammar_isWellFormedLanguage`: proof that `0 ≤ f(w) ≤ 1` for every word `w ∈ {a, b}*`
  (`main.tex:302`).
-/

public section

namespace Papers.arxiv_2505_13937

open scoped InnerProductSpace

/-! ### Grammar Definition (`main.tex:245-247`) -/

/-- Nonterminal alphabet `{I, A, B}` of Example 1 (`main.tex:245`). -/
inductive ExNT
  /-- Initial nonterminal `I`. -/
  | I
  /-- Auxiliary nonterminal `A`. -/
  | A
  /-- Auxiliary nonterminal `B`. -/
  | B
deriving DecidableEq, Repr

/-- Terminal alphabet `{a, b}` of Example 1 (`main.tex:245`). -/
inductive ExTerm
  /-- Terminal symbol `a`. -/
  | a
  /-- Terminal symbol `b`. -/
  | b
deriving DecidableEq, Repr

/-- Production `p₁ : I → a I B` (`main.tex:245`). -/
def exRule₁ : ContextFreeRule ExTerm ExNT :=
  ⟨.I, [.terminal .a, .nonterminal .I, .nonterminal .B]⟩

/-- Production `p₂ : I → a B` (`main.tex:245`). -/
def exRule₂ : ContextFreeRule ExTerm ExNT :=
  ⟨.I, [.terminal .a, .nonterminal .B]⟩

/-- Production `p₃ : I → a A B B` (`main.tex:245`). -/
def exRule₃ : ContextFreeRule ExTerm ExNT :=
  ⟨.I, [.terminal .a, .nonterminal .A, .nonterminal .B, .nonterminal .B]⟩

/-- Production `p₄ : A → a` (`main.tex:245`). -/
def exRule₄ : ContextFreeRule ExTerm ExNT :=
  ⟨.A, [.terminal .a]⟩

/-- Production `p₅ : B → b` (`main.tex:245`). -/
def exRule₅ : ContextFreeRule ExTerm ExNT :=
  ⟨.B, [.terminal .b]⟩

/-- Common real amplitude scale `1 / (2√3)` in `ℂ` (`main.tex:246-247`). -/
noncomputable def exScale : ℂ := ((2 * Real.sqrt 3 : ℝ) : ℂ)⁻¹

/-- The 4-dimensional quantum context-free grammar of Example 1 (`main.tex:244-247`). -/
noncomputable def exampleGrammar : QuantumCFG ExTerm ExNT 4 where
  initial := .I
  rules := {exRule₁, exRule₂, exRule₃, exRule₄, exRule₅}
  amp := fun r ↦
    if r = exRule₁ then
      WithLp.toLp 2 ![exScale, exScale, exScale, exScale]
    else if r = exRule₂ then
      WithLp.toLp 2 ![exScale, -exScale, exScale, -exScale]
    else if r = exRule₃ then
      WithLp.toLp 2 ![exScale, exScale, -exScale, -exScale]
    else if r = exRule₄ then
      WithLp.toLp 2 ![(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹, (2 : ℂ)⁻¹]
    else if r = exRule₅ then
      WithLp.toLp 2 ![Complex.I / 2, -(Complex.I / 2), -(Complex.I / 2), Complex.I / 2]
    else 0

/-- The terminal word `aⁿ bⁿ` over `{a, b}` (`main.tex:274, 292-293`). -/
def anbn (n : ℕ) : List ExTerm :=
  List.replicate n ExTerm.a ++ List.replicate n ExTerm.b

/-- Sentential form prefix `aᵐ`. -/
private def aRep (m : ℕ) : List (Symbol ExTerm ExNT) :=
  List.replicate m (Symbol.terminal ExTerm.a)

/-- Sentential form block `bʲ`. -/
private def bRep (j : ℕ) : List (Symbol ExTerm ExNT) :=
  List.replicate j (Symbol.terminal ExTerm.b)

/-- Sentential form suffix `Bᵏ`. -/
private def BRep (k : ℕ) : List (Symbol ExTerm ExNT) :=
  List.replicate k (Symbol.nonterminal ExNT.B)

/-! ### Arithmetic Helpers for Example 1 -/

private lemma norm_sq_vec4 (z₀ z₁ z₂ z₃ : ℂ) :
    ‖(WithLp.toLp 2 ![z₀, z₁, z₂, z₃] : EuclideanSpace ℂ (Fin 4))‖ ^ 2 =
      ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  rfl

private lemma inner_vec4 (z₀ z₁ z₂ z₃ w₀ w₁ w₂ w₃ : ℂ) :
    inner ℂ (WithLp.toLp 2 ![z₀, z₁, z₂, z₃] : EuclideanSpace ℂ (Fin 4))
      (WithLp.toLp 2 ![w₀, w₁, w₂, w₃] : EuclideanSpace ℂ (Fin 4)) =
      starRingEnd ℂ z₀ * w₀ + starRingEnd ℂ z₁ * w₁ +
      starRingEnd ℂ z₂ * w₂ + starRingEnd ℂ z₃ * w₃ := by
  rw [inner_eq_sum_conj_mul, Fin.sum_univ_four]
  rfl

private lemma norm_sq_exScale : ‖exScale‖ ^ 2 = (1 / 12 : ℝ) := by
  rw [exScale, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3), inv_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma conj_exScale : starRingEnd ℂ exScale = exScale := by
  rw [exScale, map_inv₀, Complex.conj_ofReal]

private lemma exScale_mul_exScale : exScale * exScale = (1 / 12 : ℂ) := by
  rw [exScale, ← mul_inv]
  norm_cast
  rw [show (2 * Real.sqrt 3) * (2 * Real.sqrt 3) = 4 * (Real.sqrt 3 * Real.sqrt 3) by ring,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma exAmp_r1 : exampleGrammar.amp exRule₁ =
    WithLp.toLp 2 ![exScale, exScale, exScale, exScale] := by
  simp [exampleGrammar]

private lemma exAmp_r2 : exampleGrammar.amp exRule₂ =
    WithLp.toLp 2 ![exScale, -exScale, exScale, -exScale] := by
  have h : exRule₂ ≠ exRule₁ := by decide
  simp [exampleGrammar, h]

private lemma exAmp_r3 : exampleGrammar.amp exRule₃ =
    WithLp.toLp 2 ![exScale, exScale, -exScale, -exScale] := by
  have h1 : exRule₃ ≠ exRule₁ := by decide
  have h2 : exRule₃ ≠ exRule₂ := by decide
  simp [exampleGrammar, h1, h2]

private lemma exAmp_r4 : exampleGrammar.amp exRule₄ =
    WithLp.toLp 2 ![(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹, -(2 : ℂ)⁻¹, (2 : ℂ)⁻¹] := by
  have h1 : exRule₄ ≠ exRule₁ := by decide
  have h2 : exRule₄ ≠ exRule₂ := by decide
  have h3 : exRule₄ ≠ exRule₃ := by decide
  simp [exampleGrammar, h1, h2, h3]

private lemma exAmp_r5 : exampleGrammar.amp exRule₅ =
    WithLp.toLp 2 ![Complex.I / 2, -(Complex.I / 2), -(Complex.I / 2), Complex.I / 2] := by
  have h1 : exRule₅ ≠ exRule₁ := by decide
  have h2 : exRule₅ ≠ exRule₂ := by decide
  have h3 : exRule₅ ≠ exRule₃ := by decide
  have h4 : exRule₅ ≠ exRule₄ := by decide
  simp [exampleGrammar, h1, h2, h3, h4]

/-! ### Well-Formedness Checks and Non-Unitarity of Example 1 -/

/-- Example 1 satisfies Condition (1) (`\label{C1}`, `main.tex:222-223`):
`∑_{β ∈ R(X)} |c(X, β)|² = 1` for every `X ∈ {I, A, B}`. -/
theorem exampleGrammar_satisfiesRowNorm : exampleGrammar.SatisfiesRowNorm := by
  rw [QuantumCFG.satisfiesRowNorm_iff]
  intro X
  cases X
  · have hfilt : exampleGrammar.rules.filter (fun r ↦ r.input = .I) =
        {exRule₁, exRule₂, exRule₃} := by decide
    have h12 : exRule₁ ∉ ({exRule₂, exRule₃} : Finset _) := by decide
    have h23 : exRule₂ ≠ exRule₃ := by decide
    rw [hfilt, Finset.sum_insert h12, Finset.sum_pair h23, exAmp_r1, exAmp_r2, exAmp_r3]
    simp only [norm_sq_vec4, norm_neg, norm_sq_exScale]
    norm_num
  · have hfilt : exampleGrammar.rules.filter (fun r ↦ r.input = .A) = {exRule₄} := by decide
    rw [hfilt, Finset.sum_singleton, exAmp_r4]
    simp only [norm_sq_vec4, norm_neg, norm_inv, Complex.norm_ofNat]
    norm_num
  · have hfilt : exampleGrammar.rules.filter (fun r ↦ r.input = .B) = {exRule₅} := by decide
    rw [hfilt, Finset.sum_singleton, exAmp_r5]
    simp only [norm_sq_vec4, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
    norm_num

/-- Example 1 satisfies pairwise Condition (2b) (`\label{C3}`, `main.tex:230-232`). -/
theorem exampleGrammar_satisfiesPairwiseSeparabilityB :
    exampleGrammar.SatisfiesPairwiseSeparabilityB := by
  rw [QuantumCFG.satisfiesPairwiseSeparabilityB_iff]
  intro X r₁ r₂ hr₁ hr₂ hi₁ hi₂ hlen
  simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
  rcases hr₁ with rfl | rfl | rfl | rfl | rfl <;>
  rcases hr₂ with rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact (hlen rfl).elim
  | (subst hi₁; simp [exRule₁, exRule₂, exRule₃, exRule₄, exRule₅] at hi₂; done)
  | (rw [areOrthogonal_iff, exAmp_r1, exAmp_r2, inner_vec4]
     simp only [map_neg, conj_exScale]; ring)
  | (rw [areOrthogonal_iff, exAmp_r1, exAmp_r3, inner_vec4]
     simp only [map_neg, conj_exScale]; ring)
  | (rw [areOrthogonal_iff, exAmp_r2, exAmp_r3, inner_vec4]
     simp only [map_neg, conj_exScale]; ring)

/-- The productions `A → a` and `B → b` of Example 1 have inner product `i ≠ 0`. -/
theorem exampleGrammar_inner_r4_r5 :
    inner ℂ (exampleGrammar.amp exRule₄) (exampleGrammar.amp exRule₅) = Complex.I := by
  rw [exAmp_r4, exAmp_r5, inner_vec4]
  simp only [map_neg, map_inv₀, map_ofNat]
  ring

/-- Under unrestricted sentential-form reachability, Example 1 violates Condition (2a) at `aabB`:
both `aAbB` (via `A → a`) and `aaBB` (via `B → b`) derive `aabB` in one (even leftmost) step, yet
`⟨c(A → a), c(B → b)⟩ = i ≠ 0`. -/
theorem exampleGrammar_not_satisfiesSeparabilityA : ¬ exampleGrammar.SatisfiesSeparabilityA := by
  intro h
  have hgen_aABB : exampleGrammar.Generates
      [.terminal .a, .nonterminal .A, .nonterminal .B, .nonterminal .B] :=
    ContextFreeGrammar.Produces.single ⟨exRule₃, by simp [exampleGrammar],
      ContextFreeRule.rewrites_of_exists_parts exRule₃ [] []⟩
  have hgen_aAbB : exampleGrammar.Generates
      [.terminal .a, .nonterminal .A, .terminal .b, .nonterminal .B] :=
    ContextFreeGrammar.Derives.trans_produces hgen_aABB
      ⟨exRule₅, by simp [exampleGrammar],
        ContextFreeRule.rewrites_of_exists_parts exRule₅ [.terminal .a, .nonterminal .A]
          [.nonterminal .B]⟩
  have hgen_aaBB : exampleGrammar.Generates
      [.terminal .a, .terminal .a, .nonterminal .B, .nonterminal .B] :=
    ContextFreeGrammar.Derives.trans_produces hgen_aABB
      ⟨exRule₄, by simp [exampleGrammar],
        ContextFreeRule.rewrites_of_exists_parts exRule₄ [.terminal .a]
          [.nonterminal .B, .nonterminal .B]⟩
  have horth := exampleGrammar.satisfiesSeparabilityA_iff.mp h
    [.terminal .a, .terminal .a, .terminal .b, .nonterminal .B]
    [.terminal .a, .nonterminal .A, .terminal .b, .nonterminal .B]
    [.terminal .a, .terminal .a, .nonterminal .B, .nonterminal .B]
    exRule₄ exRule₅ hgen_aAbB hgen_aaBB
    (by simp [exampleGrammar]) (by simp [exampleGrammar]) (by decide)
    (ContextFreeRule.rewrites_of_exists_parts exRule₄ [.terminal .a]
      [.terminal .b, .nonterminal .B])
    (ContextFreeRule.rewrites_of_exists_parts exRule₅ [.terminal .a, .terminal .a]
      [.nonterminal .B])
  rw [areOrthogonal_iff, exampleGrammar_inner_r4_r5] at horth
  exact Complex.I_ne_zero horth

/-- Example 1 fails Definition 7 unitarity for `U_b`: row `[I]` is identically zero because no
one-step production from `[I]` produces a sentential form containing `b`. -/
theorem exampleGrammar_not_isUnitaryEvolution_b :
    ¬ exampleGrammar.IsUnitaryEvolution ExTerm.b := by
  intro hU
  let rowI : RowIndex exampleGrammar :=
    ⟨[.nonterminal .I], ContextFreeGrammar.Derives.refl _, ⟨.I, by simp⟩⟩
  have hrow := hU.row_norm rowI
  have hzero : (fun j : ColIndex exampleGrammar ExTerm.b ↦
      inner ℂ (exampleGrammar.evolutionMatrix ExTerm.b rowI j)
        (exampleGrammar.evolutionMatrix ExTerm.b rowI j)) = fun _ ↦ 0 := by
    funext j
    have hnot : ¬ j.rule.Rewrites rowI.form j.form := by
      intro hrw
      rw [ContextFreeRule.rewrites_iff] at hrw
      rcases hrw with ⟨p, q, hpq, hform⟩
      cases p with
      | nil =>
        simp only [rowI, List.nil_append, List.singleton_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at hpq
        rcases hpq with ⟨hI, hq⟩
        subst hq
        simp only [List.nil_append, List.append_nil] at hform
        have hrm := j.rule_mem
        simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hrm
        have ht := j.hasTerminal
        rw [hform] at ht
        rcases hrm with hr | hr | hr | hr | hr <;> rw [hr] at hI ht <;>
          simp [exRule₁, exRule₂, exRule₃, exRule₄, exRule₅] at hI ht
      | cons x p' =>
        simp only [rowI, List.cons_append, List.cons.injEq] at hpq
        have hlen := congrArg List.length hpq.2
        simp only [List.length_nil, List.length_append, List.length_singleton] at hlen
        omega
    rw [exampleGrammar.evolutionMatrix_of_not_rewrites ExTerm.b rowI j hnot, inner_zero_left]
  rw [hzero, tsum_zero] at hrow
  exact zero_ne_one hrow

/-- Example 1 also fails leftmost Definition 7 unitarity for `U_b`. -/
theorem exampleGrammar_not_isUnitaryLeftmostEvolution_b :
    ¬ exampleGrammar.IsUnitaryLeftmostEvolution ExTerm.b := by
  intro hU
  let rowI : RowIndex exampleGrammar :=
    ⟨[.nonterminal .I], ContextFreeGrammar.Derives.refl _, ⟨.I, by simp⟩⟩
  have hrow := hU.row_norm rowI
  have hzero : (fun j : LeftmostColIndex exampleGrammar ExTerm.b ↦
      inner ℂ (exampleGrammar.leftmostEvolutionMatrix ExTerm.b rowI j)
        (exampleGrammar.leftmostEvolutionMatrix ExTerm.b rowI j)) = fun _ ↦ 0 := by
    funext j
    have hnot : ¬ LeftmostRewrites j.rule rowI.form j.form := by
      intro hlr
      rcases leftmostRewrites_iff.mp hlr with ⟨x, y, hx, hy⟩
      cases x with
      | nil =>
        simp only [rowI, List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at hx
        rcases hx with ⟨hI, hy'⟩
        subst hy'
        simp only [List.map_nil, List.nil_append, List.append_nil] at hy
        have hrm := j.rule_mem
        simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hrm
        have ht := j.hasTerminal
        rw [hy] at ht
        rcases hrm with hr | hr | hr | hr | hr <;> rw [hr] at hI ht <;>
          simp [exRule₁, exRule₂, exRule₃, exRule₄, exRule₅] at hI ht
      | cons t x' =>
        simp only [rowI, List.map_cons, List.cons_append, List.cons.injEq, reduceCtorEq,
          false_and] at hx
    rw [exampleGrammar.leftmostEvolutionMatrix_of_not_rewrites ExTerm.b rowI j hnot,
      inner_zero_left]
  rw [hzero, tsum_zero] at hrow
  exact zero_ne_one hrow

/-- Example 1 fails Definition 7 unitarity for `U_a`: column `([a, I, B], I → aIB)` has a unique
nonzero entry (row `[I]`) with squared norm `1 / 3 ≠ 1`. -/
theorem exampleGrammar_not_isUnitaryEvolution_a :
    ¬ exampleGrammar.IsUnitaryEvolution ExTerm.a := by
  intro hU
  let rowI : RowIndex exampleGrammar :=
    ⟨[.nonterminal .I], ContextFreeGrammar.Derives.refl _, ⟨.I, by simp⟩⟩
  let col₁ : ColIndex exampleGrammar ExTerm.a :=
    ⟨[.terminal .a, .nonterminal .I, .nonterminal .B], exRule₁,
      by simp [exampleGrammar], by simp,
      ⟨rowI, ContextFreeRule.rewrites_of_exists_parts exRule₁ [] []⟩⟩
  have hcol := hU.col_norm col₁
  have htsum :
      ∑' i : RowIndex exampleGrammar,
        inner ℂ (exampleGrammar.evolutionMatrix ExTerm.a i col₁)
          (exampleGrammar.evolutionMatrix ExTerm.a i col₁) =
      inner ℂ (exampleGrammar.evolutionMatrix ExTerm.a rowI col₁)
        (exampleGrammar.evolutionMatrix ExTerm.a rowI col₁) := by
    refine tsum_eq_single rowI fun i hi ↦ ?_
    have hnot : ¬ col₁.rule.Rewrites i.form col₁.form := by
      intro hrw
      rw [ContextFreeRule.rewrites_iff] at hrw
      rcases hrw with ⟨p, q, hform, htarget⟩
      have hlen := congrArg List.length htarget
      simp only [col₁, exRule₁, List.length_append, List.length_cons, List.length_nil] at hlen
      have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp
      subst hq
      simp only [col₁, exRule₁, List.nil_append, List.append_nil] at hform
      exact hi (RowIndex.ext hform)
    rw [exampleGrammar.evolutionMatrix_of_not_rewrites ExTerm.a i col₁ hnot, inner_zero_left]
  rw [htsum, exampleGrammar.evolutionMatrix_of_rewrites ExTerm.a rowI col₁
    (ContextFreeRule.rewrites_of_exists_parts exRule₁ [] [])] at hcol
  have hval :
      inner ℂ (exampleGrammar.amp exRule₁) (exampleGrammar.amp exRule₁) = (1 / 3 : ℂ) := by
    rw [exAmp_r1, inner_vec4, conj_exScale, exScale_mul_exScale]
    norm_num
  rw [hval] at hcol
  norm_num at hcol

/-- Example 1 also fails leftmost Definition 7 unitarity for `U_a`. -/
theorem exampleGrammar_not_isUnitaryLeftmostEvolution_a :
    ¬ exampleGrammar.IsUnitaryLeftmostEvolution ExTerm.a := by
  intro hU
  let rowI : RowIndex exampleGrammar :=
    ⟨[.nonterminal .I], ContextFreeGrammar.Derives.refl _, ⟨.I, by simp⟩⟩
  let col₁ : LeftmostColIndex exampleGrammar ExTerm.a :=
    ⟨[.terminal .a, .nonterminal .I, .nonterminal .B], exRule₁,
      by simp [exampleGrammar], by simp, ⟨rowI, leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩⟩⟩
  have hcol := hU.col_norm col₁
  have htsum :
      ∑' i : RowIndex exampleGrammar,
        inner ℂ (exampleGrammar.leftmostEvolutionMatrix ExTerm.a i col₁)
          (exampleGrammar.leftmostEvolutionMatrix ExTerm.a i col₁) =
      inner ℂ (exampleGrammar.leftmostEvolutionMatrix ExTerm.a rowI col₁)
        (exampleGrammar.leftmostEvolutionMatrix ExTerm.a rowI col₁) := by
    refine tsum_eq_single rowI fun i hi ↦ ?_
    have hnot : ¬ LeftmostRewrites col₁.rule i.form col₁.form := by
      intro hrw
      rcases leftmostRewrites_iff.mp hrw with ⟨x, y, hform, htarget⟩
      have hlen := congrArg List.length htarget
      simp only [col₁, exRule₁, List.length_append, List.length_map, List.length_cons,
        List.length_nil] at hlen
      have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hx
      subst hy
      simp only [col₁, exRule₁, List.map_nil, List.nil_append, List.append_nil] at hform
      exact hi (RowIndex.ext hform)
    rw [exampleGrammar.leftmostEvolutionMatrix_of_not_rewrites ExTerm.a i col₁ hnot,
      inner_zero_left]
  rw [htsum, exampleGrammar.leftmostEvolutionMatrix_of_rewrites ExTerm.a rowI col₁
    (leftmostRewrites_iff.mpr ⟨[], [], rfl, rfl⟩)] at hcol
  have hval :
      inner ℂ (exampleGrammar.amp exRule₁) (exampleGrammar.amp exRule₁) = (1 / 3 : ℂ) := by
    rw [exAmp_r1, inner_vec4, conj_exScale, exScale_mul_exScale]
    norm_num
  rw [hval] at hcol
  norm_num at hcol

/-! ### Exact Classification of Leftmost Derivations in Example 1 -/

private lemma aRep_eq_map (m : ℕ) :
    aRep m = (List.replicate m ExTerm.a).map Symbol.terminal := by
  simp only [aRep, List.map_replicate]

private lemma bRep_eq_map (j : ℕ) :
    bRep j = (List.replicate j ExTerm.b).map Symbol.terminal := by
  simp only [bRep, List.map_replicate]

private lemma aRep_append_bRep_eq_map (m j : ℕ) :
    aRep m ++ bRep j =
      (List.replicate m ExTerm.a ++ List.replicate j ExTerm.b).map Symbol.terminal := by
  simp only [aRep_eq_map, bRep_eq_map, List.map_append]

private lemma aRep_succ_append (m : ℕ) (s : List (Symbol ExTerm ExNT)) :
    aRep m ++ Symbol.terminal ExTerm.a :: s = aRep (m + 1) ++ s := by
  rw [aRep, aRep, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma bRep_succ_append (j : ℕ) (s : List (Symbol ExTerm ExNT)) :
    bRep j ++ Symbol.terminal ExTerm.b :: s = bRep (j + 1) ++ s := by
  rw [bRep, bRep, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma BRep_succ (k : ℕ) :
    BRep (k + 1) = Symbol.nonterminal ExNT.B :: BRep k := by
  simp only [BRep, List.replicate_succ]

private lemma BRep_append_one (k : ℕ) :
    BRep k ++ [Symbol.nonterminal ExNT.B] = BRep (k + 1) := by
  simp only [BRep, List.replicate_succ']

private noncomputable def castTarget {s u u' : List (Symbol ExTerm ExNT)} (h : u = u')
    (d : LeftmostDeriv exampleGrammar s u) : LeftmostDeriv exampleGrammar s u' :=
  h ▸ d

private lemma rules_castTarget {s u u' : List (Symbol ExTerm ExNT)} (h : u = u')
    (d : LeftmostDeriv exampleGrammar s u) : (castTarget h d).rules = d.rules := by
  cases h
  rfl

/-- Explicit leftmost derivation `aᵐ bʲ Bᵏ ⇒* aᵐ bʲ⁺ᵏ` applying `B → b` `k` times. -/
private noncomputable def exDerivBRep (m : ℕ) : ∀ (j k : ℕ),
    LeftmostDeriv exampleGrammar (aRep m ++ bRep j ++ BRep k) (aRep m ++ bRep (j + k))
  | j, 0 =>
    have h : aRep m ++ bRep j ++ BRep 0 = aRep m ++ bRep (j + 0) := by
      simp only [BRep, List.replicate_zero, List.append_nil, add_zero]
    castTarget h (.nil _)
  | j, k + 1 =>
    have hstep : LeftmostRewrites exRule₅ (aRep m ++ bRep j ++ BRep (k + 1))
        (aRep m ++ bRep (j + 1) ++ BRep k) := by
      rw [leftmostRewrites_iff]
      refine ⟨List.replicate m ExTerm.a ++ List.replicate j ExTerm.b, BRep k, ?_, ?_⟩
      · rw [← aRep_append_bRep_eq_map, BRep_succ, ← List.singleton_append, ← List.append_assoc]
        rfl
      · rw [← aRep_append_bRep_eq_map]
        change aRep m ++ bRep (j + 1) ++ BRep k =
          aRep m ++ bRep j ++ [Symbol.terminal ExTerm.b] ++ BRep k
        rw [List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append,
          bRep_succ_append]
    have hidx : aRep m ++ bRep (j + 1 + k) = aRep m ++ bRep (j + (k + 1)) := by
      congr 2; omega
    .cons (by simp [exampleGrammar]) hstep (castTarget hidx (exDerivBRep m (j + 1) k))

private lemma exDerivBRep_rules (m j k : ℕ) :
    (exDerivBRep m j k).rules = List.replicate k exRule₅ := by
  induction k generalizing j with
  | zero =>
    simp only [exDerivBRep, rules_castTarget, LeftmostDeriv.rules_nil, List.replicate_zero]
  | succ k ih =>
    simp only [exDerivBRep, LeftmostDeriv.rules_cons, rules_castTarget, ih, List.replicate_succ]

/-- Explicit leftmost derivation `I ⇒* aᵐ I Bᵐ` applying `I → aIB` `m` times. -/
private noncomputable def exDerivI : ∀ (m : ℕ),
    LeftmostDeriv exampleGrammar [.nonterminal .I] (aRep m ++ [.nonterminal .I] ++ BRep m)
  | 0 => .nil [Symbol.nonterminal ExNT.I]
  | m + 1 =>
    have hstep : LeftmostRewrites exRule₁ (aRep m ++ [.nonterminal .I] ++ BRep m)
        (aRep (m + 1) ++ [.nonterminal .I] ++ BRep (m + 1)) := by
      rw [leftmostRewrites_iff]
      refine ⟨List.replicate m ExTerm.a, BRep m, ?_, ?_⟩
      · rw [← aRep_eq_map]; rfl
      · rw [← aRep_eq_map, exRule₁, List.append_assoc, List.cons_append, aRep_succ_append]
        simp only [List.cons_append, List.nil_append, List.append_assoc, BRep_succ]
    (exDerivI m).append (.single (by simp [exampleGrammar]) hstep)

private lemma exDerivI_rules (m : ℕ) :
    (exDerivI m).rules = List.replicate m exRule₁ := by
  induction m with
  | zero =>
    rw [exDerivI]
    exact LeftmostDeriv.rules_nil _
  | succ m ih =>
    simp only [exDerivI, LeftmostDeriv.rules_append, LeftmostDeriv.rules_single, ih,
      List.replicate_succ']

/-- First canonical leftmost derivation of `aⁿ bⁿ` for `n ≥ 1` (`main.tex:264-274, 294-298`):
`I ⇒ⁿ⁻¹ aⁿ⁻¹ I Bⁿ⁻¹ ⇒ aⁿ Bⁿ ⇒ⁿ aⁿ bⁿ`. -/
noncomputable def exDerivOne (n : ℕ) (hn : 1 ≤ n) :
    LeftmostDeriv exampleGrammar [.nonterminal .I] ((anbn n).map Symbol.terminal) :=
  have hstep : LeftmostRewrites exRule₂
      (aRep (n - 1) ++ [.nonterminal .I] ++ BRep (n - 1))
      (aRep n ++ bRep 0 ++ BRep n) := by
    rw [leftmostRewrites_iff]
    refine ⟨List.replicate (n - 1) ExTerm.a, BRep (n - 1), ?_, ?_⟩
    · rw [← aRep_eq_map]; rfl
    · have hsucc : n - 1 + 1 = n := by omega
      rw [← aRep_eq_map, exRule₂, bRep, List.replicate_zero, List.append_nil,
        List.append_assoc, List.cons_append, aRep_succ_append, List.singleton_append,
        ← BRep_succ, hsucc]
  have hterm : aRep n ++ bRep (0 + n) = (anbn n).map Symbol.terminal := by
    rw [zero_add, aRep_append_bRep_eq_map, anbn]
  (exDerivI (n - 1)).append
    (.cons (by simp [exampleGrammar]) hstep (castTarget hterm (exDerivBRep n 0 n)))

/-- Exact rule sequence of `exDerivOne n hn`. -/
theorem exDerivOne_rules (n : ℕ) (hn : 1 ≤ n) :
    (exDerivOne n hn).rules =
      List.replicate (n - 1) exRule₁ ++ [exRule₂] ++ List.replicate n exRule₅ := by
  simp only [exDerivOne, LeftmostDeriv.rules_append, exDerivI_rules, LeftmostDeriv.rules_cons,
    rules_castTarget, exDerivBRep_rules, List.append_assoc, List.singleton_append]

/-- Second canonical leftmost derivation of `aⁿ bⁿ` for `n ≥ 2` (`main.tex:276-291`):
`I ⇒ⁿ⁻² aⁿ⁻² I Bⁿ⁻² ⇒ aⁿ⁻¹ A Bⁿ ⇒ aⁿ Bⁿ ⇒ⁿ aⁿ bⁿ`. -/
noncomputable def exDerivTwo (n : ℕ) (hn : 2 ≤ n) :
    LeftmostDeriv exampleGrammar [.nonterminal .I] ((anbn n).map Symbol.terminal) :=
  have hstep1 : LeftmostRewrites exRule₃
      (aRep (n - 2) ++ [.nonterminal .I] ++ BRep (n - 2))
      (aRep (n - 1) ++ [.nonterminal .A] ++ BRep n) := by
    rw [leftmostRewrites_iff]
    refine ⟨List.replicate (n - 2) ExTerm.a, BRep (n - 2), ?_, ?_⟩
    · rw [← aRep_eq_map]; rfl
    · rw [← aRep_eq_map, exRule₃, List.append_assoc, List.cons_append, aRep_succ_append]
      have h1 : n - 2 + 1 = n - 1 := by omega
      have h2 : n - 2 + 1 + 1 = n := by omega
      rw [h1]
      simp only [List.cons_append, List.nil_append, List.append_assoc, ← BRep_succ, h2]
  have hstep2 : LeftmostRewrites exRule₄
      (aRep (n - 1) ++ [.nonterminal .A] ++ BRep n)
      (aRep n ++ bRep 0 ++ BRep n) := by
    rw [leftmostRewrites_iff]
    refine ⟨List.replicate (n - 1) ExTerm.a, BRep n, ?_, ?_⟩
    · rw [← aRep_eq_map]; rfl
    · rw [← aRep_eq_map, exRule₄, bRep, List.replicate_zero, List.append_nil,
        List.append_assoc, List.singleton_append, aRep_succ_append]
      have hsucc : n - 1 + 1 = n := by omega
      rw [hsucc]
  have hterm : aRep n ++ bRep (0 + n) = (anbn n).map Symbol.terminal := by
    rw [zero_add, aRep_append_bRep_eq_map, anbn]
  (exDerivI (n - 2)).append
    (.cons (by simp [exampleGrammar]) hstep1
      (.cons (by simp [exampleGrammar]) hstep2 (castTarget hterm (exDerivBRep n 0 n))))

/-- Exact rule sequence of `exDerivTwo n hn`. -/
theorem exDerivTwo_rules (n : ℕ) (hn : 2 ≤ n) :
    (exDerivTwo n hn).rules =
      List.replicate (n - 2) exRule₁ ++ [exRule₃, exRule₄] ++ List.replicate n exRule₅ := by
  simp only [exDerivTwo, LeftmostDeriv.rules_append, exDerivI_rules, LeftmostDeriv.rules_cons,
    rules_castTarget, exDerivBRep_rules, List.append_assoc, List.cons_append, List.nil_append]

/-- Inversion principle for `LeftmostDeriv` on `exampleGrammar`, avoiding dependent elimination on
indexed source/target expressions. -/
private lemma leftmostDeriv_inv {s u : List (Symbol ExTerm ExNT)}
    (d : LeftmostDeriv exampleGrammar s u) :
    (s = u ∧ d.rules = []) ∨
    ∃ (t : List (Symbol ExTerm ExNT)) (r : ContextFreeRule ExTerm ExNT)
      (_ : r ∈ exampleGrammar.rules) (_ : LeftmostRewrites r s t)
      (rest : LeftmostDeriv exampleGrammar t u),
      d.rules = r :: rest.rules := by
  cases d with
  | nil _ => exact Or.inl ⟨rfl, LeftmostDeriv.rules_nil _⟩
  | cons hr hstep rest =>
    exact Or.inr ⟨_, _, hr, hstep, rest, LeftmostDeriv.rules_cons hr hstep rest⟩

/-- Uniqueness of leftmost derivations from `aᵐ bʲ Bᵏ` to a terminal string. -/
private lemma ex_deriv_from_BRep (m : ℕ) :
    ∀ (k j : ℕ) (w : List ExTerm)
      (d : LeftmostDeriv exampleGrammar (aRep m ++ bRep j ++ BRep k) (w.map Symbol.terminal)),
      w = List.replicate m ExTerm.a ++ List.replicate (j + k) ExTerm.b ∧
      d.rules = List.replicate k exRule₅ := by
  intro k
  induction k with
  | zero =>
    intro j w d
    rcases leftmostDeriv_inv d with ⟨heq, hnil⟩ | ⟨_, _, _, hstep, _, _⟩
    · simp only [BRep, List.replicate_zero, List.append_nil, add_zero,
        aRep_append_bRep_eq_map] at heq ⊢
      exact ⟨(List.map_injective_iff.mpr (fun _ _ h ↦ Symbol.terminal.inj h) heq).symm, hnil⟩
    · simp only [BRep, List.replicate_zero, List.append_nil, aRep_append_bRep_eq_map] at hstep
      exact (LeftmostRewrites.not_map_terminal hstep).elim
  | succ k ih =>
    intro j w d
    rcases leftmostDeriv_inv d with ⟨heq, _⟩ | ⟨t, r, hr, hstep, rest, hrules_eq⟩
    · have hmem : Symbol.nonterminal ExNT.B ∈ w.map Symbol.terminal := by
        rw [← heq]
        simp [BRep_succ]
      simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at hmem
    · rcases leftmostRewrites_iff.mp hstep with ⟨x, y, hx, hy⟩
      have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
          (List.replicate m ExTerm.a ++ List.replicate j ExTerm.b).map Symbol.terminal ++
            [Symbol.nonterminal ExNT.B] ++ BRep k := by
        rw [← hx, ← aRep_append_bRep_eq_map, BRep_succ, ← List.singleton_append,
          ← List.append_assoc]
      rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hB, rfl⟩
      simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
      have hreq : r = exRule₅ := by
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | simp [exRule₁, exRule₂, exRule₃, exRule₄] at hB
      subst hreq
      have hnext : (List.replicate m ExTerm.a ++ List.replicate j ExTerm.b).map Symbol.terminal ++
          exRule₅.output ++ BRep k = aRep m ++ bRep (j + 1) ++ BRep k := by
        rw [← aRep_append_bRep_eq_map]
        change aRep m ++ bRep j ++ [Symbol.terminal ExTerm.b] ++ BRep k =
          aRep m ++ bRep (j + 1) ++ BRep k
        rw [List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append,
          bRep_succ_append]
      rw [hnext] at hy
      subst hy
      rcases ih (j + 1) w rest with ⟨hw, hrules⟩
      refine ⟨?_, ?_⟩
      · rw [hw, show j + 1 + k = j + (k + 1) by omega]
      · rw [hrules_eq, hrules, List.replicate_succ]

/-- Uniqueness of leftmost derivations from `aᵐ A Bᵏ` to a terminal string. -/
private lemma ex_deriv_from_A (m k : ℕ) (w : List ExTerm)
    (d : LeftmostDeriv exampleGrammar (aRep m ++ [.nonterminal .A] ++ BRep k)
      (w.map Symbol.terminal)) :
    w = List.replicate (m + 1) ExTerm.a ++ List.replicate k ExTerm.b ∧
    d.rules = exRule₄ :: List.replicate k exRule₅ := by
  rcases leftmostDeriv_inv d with ⟨heq, _⟩ | ⟨t, r, hr, hstep, rest, hrules_eq⟩
  · have hmem : Symbol.nonterminal ExNT.A ∈ w.map Symbol.terminal := by
      rw [← heq]
      simp
    simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at hmem
  · rcases leftmostRewrites_iff.mp hstep with ⟨x, y, hx, hy⟩
    have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
        (List.replicate m ExTerm.a).map Symbol.terminal ++
          [Symbol.nonterminal ExNT.A] ++ BRep k := by
      rw [← hx, ← aRep_eq_map]
    rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hA, rfl⟩
    simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
    have hreq : r = exRule₄ := by
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | simp [exRule₁, exRule₂, exRule₃, exRule₅] at hA
    subst hreq
    have hnext : (List.replicate m ExTerm.a).map Symbol.terminal ++ exRule₄.output ++ BRep k =
        aRep (m + 1) ++ bRep 0 ++ BRep k := by
      rw [← aRep_eq_map, exRule₄, bRep, List.replicate_zero, List.append_nil,
        List.append_assoc, List.singleton_append, aRep_succ_append]
    rw [hnext] at hy
    subst hy
    rcases ex_deriv_from_BRep (m + 1) k 0 w rest with ⟨hw, hrules⟩
    rw [zero_add] at hw
    exact ⟨hw, by rw [hrules_eq, hrules]⟩

/-- Inductive classification of all leftmost derivations from `aᵐ I Bᵐ` to a terminal string. -/
private lemma ex_deriv_from_I_aux :
    ∀ (len m : ℕ) (w : List ExTerm)
      (d : LeftmostDeriv exampleGrammar (aRep m ++ [.nonterminal .I] ++ BRep m)
        (w.map Symbol.terminal)),
      d.rules.length = len →
      ∃ n : ℕ, m + 1 ≤ n ∧ w = anbn n ∧
        (d.rules = List.replicate (n - m - 1) exRule₁ ++ [exRule₂] ++ List.replicate n exRule₅ ∨
         (m + 2 ≤ n ∧
          d.rules =
            List.replicate (n - m - 2) exRule₁ ++ [exRule₃, exRule₄] ++
              List.replicate n exRule₅)) := by
  intro len
  induction len with
  | zero =>
    intro m w d hlen
    rcases leftmostDeriv_inv d with ⟨heq, _⟩ | ⟨_, _, _, _, _, hrules_eq⟩
    · have hmem : Symbol.nonterminal ExNT.I ∈ w.map Symbol.terminal := by
        rw [← heq]
        simp
      simp only [List.mem_map, reduceCtorEq, and_false, exists_false] at hmem
    · rw [hrules_eq] at hlen
      simp at hlen
  | succ len ih =>
    intro m w d hlen
    rcases leftmostDeriv_inv d with ⟨_, hnil⟩ | ⟨t, r, hr, hstep, rest, hrules_eq⟩
    · rw [hnil] at hlen
      simp at hlen
    · rw [hrules_eq] at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases leftmostRewrites_iff.mp hstep with ⟨x, y, hx, hy⟩
      have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
          (List.replicate m ExTerm.a).map Symbol.terminal ++ [Symbol.nonterminal ExNT.I] ++
            BRep m := by
        rw [← hx, ← aRep_eq_map]
      rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hI, rfl⟩
      simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · -- Case `exRule₁ : I → a I B`
        have hnext : (List.replicate m ExTerm.a).map Symbol.terminal ++ exRule₁.output ++ BRep m =
            aRep (m + 1) ++ [.nonterminal .I] ++ BRep (m + 1) := by
          rw [← aRep_eq_map, exRule₁, List.append_assoc, List.cons_append, aRep_succ_append]
          simp only [List.cons_append, List.nil_append, List.append_assoc, BRep_succ]
        rw [hnext] at hy
        subst hy
        rcases ih (m + 1) w rest hlen with ⟨n, hn, hw, hcase | ⟨hn2, hcase⟩⟩
        · refine ⟨n, by omega, hw, Or.inl ?_⟩
          rw [hrules_eq, hcase]
          have hsub : n - m - 1 = (n - (m + 1) - 1) + 1 := by omega
          rw [hsub, List.replicate_succ, List.cons_append, List.cons_append]
        · refine ⟨n, by omega, hw, Or.inr ⟨by omega, ?_⟩⟩
          rw [hrules_eq, hcase]
          have hsub : n - m - 2 = (n - (m + 1) - 2) + 1 := by omega
          rw [hsub, List.replicate_succ, List.cons_append, List.cons_append]
      · -- Case `exRule₂ : I → a B`
        have hnext : (List.replicate m ExTerm.a).map Symbol.terminal ++ exRule₂.output ++ BRep m =
            aRep (m + 1) ++ bRep 0 ++ BRep (m + 1) := by
          rw [← aRep_eq_map, exRule₂, bRep, List.replicate_zero, List.append_nil,
            List.append_assoc, List.cons_append, aRep_succ_append, List.singleton_append,
            BRep_succ]
        rw [hnext] at hy
        subst hy
        rcases ex_deriv_from_BRep (m + 1) (m + 1) 0 w rest with ⟨hw, hrules⟩
        rw [zero_add] at hw
        refine ⟨m + 1, le_rfl, hw, Or.inl ?_⟩
        rw [hrules_eq, hrules]
        simp only [Nat.add_sub_cancel_left, Nat.sub_self, List.replicate_zero, List.nil_append,
          List.singleton_append]
      · -- Case `exRule₃ : I → a A B B`
        have hnext : (List.replicate m ExTerm.a).map Symbol.terminal ++ exRule₃.output ++ BRep m =
            aRep (m + 1) ++ [.nonterminal .A] ++ BRep (m + 2) := by
          rw [← aRep_eq_map, exRule₃, List.append_assoc, List.cons_append, aRep_succ_append]
          simp only [List.cons_append, List.nil_append, List.append_assoc, ← BRep_succ]
        rw [hnext] at hy
        subst hy
        rcases ex_deriv_from_A (m + 1) (m + 2) w rest with ⟨hw, hrules⟩
        refine ⟨m + 2, by omega, hw, Or.inr ⟨le_rfl, ?_⟩⟩
        rw [hrules_eq, hrules]
        simp only [Nat.add_sub_cancel_left, Nat.sub_self, List.replicate_zero, List.nil_append,
          List.cons_append]
      · simp [exRule₄] at hI
      · simp [exRule₅] at hI

/-- Complete classification of leftmost derivations of terminal words in Example 1: every terminal
word derived from `I` has the form `aⁿbⁿ` (`n ≥ 1`), with a unique derivation for `n = 1` and
exactly two derivations (`exDerivOne n` and `exDerivTwo n`) for `n ≥ 2`. -/
theorem exampleGrammar_leftmostDeriv_cases (w : List ExTerm)
    (d : LeftmostDeriv exampleGrammar [.nonterminal .I] (w.map Symbol.terminal)) :
    ∃ n : ℕ, ∃ hn : 1 ≤ n, w = anbn n ∧
      (d.rules = (exDerivOne n hn).rules ∨
        ∃ hn2 : 2 ≤ n, d.rules = (exDerivTwo n hn2).rules) := by
  let d' : LeftmostDeriv exampleGrammar (aRep 0 ++ [.nonterminal .I] ++ BRep 0)
      (w.map Symbol.terminal) := d
  rcases ex_deriv_from_I_aux d'.rules.length 0 w d' rfl with ⟨n, hn, hw, h1 | ⟨hn2, h2⟩⟩
  · refine ⟨n, hn, hw, Or.inl ?_⟩
    rw [exDerivOne_rules n hn]
    simp only [Nat.sub_zero] at h1
    exact h1
  · refine ⟨n, by omega, hw, Or.inr ⟨hn2, ?_⟩⟩
    rw [exDerivTwo_rules n hn2]
    simp only [Nat.sub_zero] at h2
    exact h2

/-- The two canonical leftmost derivations of `aⁿbⁿ` (`n ≥ 2`) are distinct. -/
theorem exDerivOne_ne_exDerivTwo (n : ℕ) (hn : 2 ≤ n) :
    exDerivOne n (by omega) ≠ exDerivTwo n hn := by
  intro h
  have hrules := congrArg LeftmostDeriv.rules h
  rw [exDerivOne_rules, exDerivTwo_rules] at hrules
  have hmem : exRule₂ ∈
      List.replicate (n - 1) exRule₁ ++ [exRule₂] ++ List.replicate n exRule₅ := by
    simp
  rw [hrules] at hmem
  simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (⟨_, h1⟩ | (h2 | h3)) | ⟨_, h4⟩ <;>
    exact absurd ‹_› (by decide)

/-! ### Leftmost-Reachable Separability Condition (2a) for Example 1 -/

/-- Exact shape of every sentential form reachable from `I` by a leftmost derivation in
Example 1. -/
private lemma ex_leftmost_reachable_shape :
    ∀ {s : List (Symbol ExTerm ExNT)},
      LeftmostDeriv exampleGrammar [.nonterminal .I] s →
      (∃ m : ℕ, s = aRep m ++ [.nonterminal .I] ++ BRep m) ∨
      (∃ m : ℕ, 1 ≤ m ∧ s = aRep m ++ [.nonterminal .A] ++ BRep (m + 1)) ∨
      (∃ m j k : ℕ, 1 ≤ m ∧ j + k = m ∧ s = aRep m ++ bRep j ++ BRep k) := by
  have hstep_closed :
      ∀ {u v : List (Symbol ExTerm ExNT)} {r : ContextFreeRule ExTerm ExNT},
        r ∈ exampleGrammar.rules → LeftmostRewrites r u v →
        ((∃ m : ℕ, u = aRep m ++ [.nonterminal .I] ++ BRep m) ∨
         (∃ m : ℕ, 1 ≤ m ∧ u = aRep m ++ [.nonterminal .A] ++ BRep (m + 1)) ∨
         (∃ m j k : ℕ, 1 ≤ m ∧ j + k = m ∧ u = aRep m ++ bRep j ++ BRep k)) →
        ((∃ m : ℕ, v = aRep m ++ [.nonterminal .I] ++ BRep m) ∨
         (∃ m : ℕ, 1 ≤ m ∧ v = aRep m ++ [.nonterminal .A] ++ BRep (m + 1)) ∨
         (∃ m j k : ℕ, 1 ≤ m ∧ j + k = m ∧ v = aRep m ++ bRep j ++ BRep k)) := by
    intro u v r hr hstep hu
    rcases leftmostRewrites_iff.mp hstep with ⟨x, y, hx, hy⟩
    simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hu with ⟨m, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, j, k, hm, hjk, rfl⟩
    · have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
          (List.replicate m ExTerm.a).map Symbol.terminal ++ [Symbol.nonterminal .I] ++ BRep m := by
        rw [← hx, ← aRep_eq_map]
      rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hI, rfl⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · left
        refine ⟨m + 1, ?_⟩
        rw [hy, ← aRep_eq_map, exRule₁, List.append_assoc, List.cons_append, aRep_succ_append]
        simp only [List.cons_append, List.nil_append, List.append_assoc, BRep_succ]
      · right; right
        refine ⟨m + 1, 0, m + 1, by omega, by omega, ?_⟩
        rw [hy, ← aRep_eq_map, exRule₂, bRep, List.replicate_zero, List.append_nil,
          List.append_assoc, List.cons_append, aRep_succ_append, List.singleton_append, BRep_succ]
      · right; left
        refine ⟨m + 1, by omega, ?_⟩
        rw [hy, ← aRep_eq_map, exRule₃, List.append_assoc, List.cons_append, aRep_succ_append]
        simp only [List.cons_append, List.nil_append, List.append_assoc, ← BRep_succ]
      · simp [exRule₄] at hI
      · simp [exRule₅] at hI
    · have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
          (List.replicate m ExTerm.a).map Symbol.terminal ++ [Symbol.nonterminal .A] ++
            BRep (m + 1) := by
        rw [← hx, ← aRep_eq_map]
      rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hA, rfl⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [exRule₁, exRule₂, exRule₃, exRule₄, exRule₅] at hA
      right; right
      refine ⟨m + 1, 0, m + 1, by omega, by omega, ?_⟩
      rw [hy, ← aRep_eq_map, exRule₄, bRep, List.replicate_zero, List.append_nil,
        List.append_assoc, List.singleton_append, aRep_succ_append]
    · cases k with
      | zero =>
        simp only [BRep, List.replicate_zero, List.append_nil, aRep_append_bRep_eq_map] at hx
        exact (LeftmostRewrites.not_map_terminal (leftmostRewrites_iff.mpr ⟨x, y, hx, hy⟩)).elim
      | succ k =>
        have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
            (List.replicate m ExTerm.a ++ List.replicate j ExTerm.b).map Symbol.terminal ++
              [Symbol.nonterminal .B] ++ BRep k := by
          rw [← hx, ← aRep_append_bRep_eq_map, BRep_succ, ← List.singleton_append,
            ← List.append_assoc]
        rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hB, rfl⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          simp [exRule₁, exRule₂, exRule₃, exRule₄, exRule₅] at hB
        right; right
        refine ⟨m, j + 1, k, hm, by omega, ?_⟩
        rw [hy, ← aRep_append_bRep_eq_map, exRule₅, List.append_assoc, List.singleton_append,
          List.append_assoc, bRep_succ_append, ← List.append_assoc]
  suffices h : ∀ {u v : List (Symbol ExTerm ExNT)},
      LeftmostDeriv exampleGrammar u v →
      ((∃ m : ℕ, u = aRep m ++ [.nonterminal .I] ++ BRep m) ∨
       (∃ m : ℕ, 1 ≤ m ∧ u = aRep m ++ [.nonterminal .A] ++ BRep (m + 1)) ∨
       (∃ m j k : ℕ, 1 ≤ m ∧ j + k = m ∧ u = aRep m ++ bRep j ++ BRep k)) →
      ((∃ m : ℕ, v = aRep m ++ [.nonterminal .I] ++ BRep m) ∨
       (∃ m : ℕ, 1 ≤ m ∧ v = aRep m ++ [.nonterminal .A] ++ BRep (m + 1)) ∨
       (∃ m j k : ℕ, 1 ≤ m ∧ j + k = m ∧ v = aRep m ++ bRep j ++ BRep k)) by
    intro s d
    exact h d (Or.inl ⟨0, rfl⟩)
  intro u v d
  induction d with
  | nil _ => exact id
  | cons hr hstep _ ih => intro hu; exact ih (hstep_closed hr hstep hu)

/-- Among leftmost-reachable sentential forms in Example 1, the only two distinct rules that can
leftmost-derive the same sentential form are `I → aB` and `A → a` (on `aᵐ Bᵐ`), which are
orthogonal (`main.tex:246-247`). -/
theorem exampleGrammar_leftmost_collision_orthogonal
    {w s₁ s₂ : List (Symbol ExTerm ExNT)} {r₁ r₂ : ContextFreeRule ExTerm ExNT}
    (d₁ : LeftmostDeriv exampleGrammar [.nonterminal .I] s₁)
    (d₂ : LeftmostDeriv exampleGrammar [.nonterminal .I] s₂)
    (hr₁ : r₁ ∈ exampleGrammar.rules) (hr₂ : r₂ ∈ exampleGrammar.rules) (hne : r₁ ≠ r₂)
    (hstep₁ : LeftmostRewrites r₁ s₁ w) (hstep₂ : LeftmostRewrites r₂ s₂ w) :
    AreOrthogonal (exampleGrammar.amp r₁) (exampleGrammar.amp r₂) := by
  have hclass : ∀ {s : List (Symbol ExTerm ExNT)} {r : ContextFreeRule ExTerm ExNT},
      LeftmostDeriv exampleGrammar [.nonterminal .I] s → r ∈ exampleGrammar.rules →
      LeftmostRewrites r s w →
      (r = exRule₁ ∧ Symbol.nonterminal ExNT.I ∈ w) ∨
      (r = exRule₃ ∧ Symbol.nonterminal ExNT.A ∈ w) ∨
      (r = exRule₅ ∧ Symbol.terminal ExTerm.b ∈ w) ∨
      ((r = exRule₂ ∨ r = exRule₄) ∧
        Symbol.nonterminal ExNT.I ∉ w ∧ Symbol.nonterminal ExNT.A ∉ w ∧
        Symbol.terminal ExTerm.b ∉ w) := by
    intro s r d hr hstep
    rcases leftmostRewrites_iff.mp hstep with ⟨x, y, hx, hy⟩
    simp only [exampleGrammar, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases ex_leftmost_reachable_shape d with ⟨m, rfl⟩ | ⟨m, hm, rfl⟩ | ⟨m, j, k, hm, hjk, rfl⟩
    · have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
          (List.replicate m ExTerm.a).map Symbol.terminal ++ [Symbol.nonterminal .I] ++ BRep m := by
        rw [← hx, ← aRep_eq_map]
      rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hI, rfl⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · left; refine ⟨rfl, ?_⟩; rw [hy]; simp [exRule₁]
      · right; right; right
        refine ⟨Or.inl rfl, ?_, ?_, ?_⟩ <;>
        · rw [hy]; simp [exRule₂, BRep]
      · right; left; refine ⟨rfl, ?_⟩; rw [hy]; simp [exRule₃]
      · simp [exRule₄] at hI
      · simp [exRule₅] at hI
    · have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
          (List.replicate m ExTerm.a).map Symbol.terminal ++ [Symbol.nonterminal .A] ++
            BRep (m + 1) := by
        rw [← hx, ← aRep_eq_map]
      rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hA, rfl⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl <;>
        simp [exRule₁, exRule₂, exRule₃, exRule₄, exRule₅] at hA
      right; right; right
      refine ⟨Or.inr rfl, ?_, ?_, ?_⟩ <;>
      · rw [hy]; simp [exRule₄, BRep]
    · cases k with
      | zero =>
        simp only [BRep, List.replicate_zero, List.append_nil, aRep_append_bRep_eq_map] at hx
        exact (LeftmostRewrites.not_map_terminal (leftmostRewrites_iff.mpr ⟨x, y, hx, hy⟩)).elim
      | succ k =>
        have hdecomp : x.map Symbol.terminal ++ [Symbol.nonterminal r.input] ++ y =
            (List.replicate m ExTerm.a ++ List.replicate j ExTerm.b).map Symbol.terminal ++
              [Symbol.nonterminal .B] ++ BRep k := by
          rw [← hx, ← aRep_append_bRep_eq_map, BRep_succ, ← List.singleton_append,
            ← List.append_assoc]
        rcases leftmost_decomposition_unique hdecomp with ⟨rfl, hB, rfl⟩
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          simp [exRule₁, exRule₂, exRule₃, exRule₄, exRule₅] at hB
        right; right; left
        refine ⟨rfl, ?_⟩
        rw [hy]; simp [exRule₅]
  have h1 := hclass d₁ hr₁ hstep₁
  have h2 := hclass d₂ hr₂ hstep₂
  have horth_24 : AreOrthogonal (exampleGrammar.amp exRule₂) (exampleGrammar.amp exRule₄) := by
    rw [areOrthogonal_iff, exAmp_r2, exAmp_r4, inner_vec4]
    simp only [map_neg, conj_exScale]
    ring
  have horth_42 : AreOrthogonal (exampleGrammar.amp exRule₄) (exampleGrammar.amp exRule₂) := by
    rw [areOrthogonal_iff, exAmp_r4, exAmp_r2, inner_vec4]
    simp only [map_neg]
    ring
  -- Check that `r₁` and `r₂` can only differ when `{r₁, r₂} = {exRule₂, exRule₄}`:
  -- Note also `exRule₁`, `exRule₃`, `exRule₅` produce disjoint signatures in `w` (`I`, `A`, `b`).
  have hdisj_IA : ¬ (Symbol.nonterminal ExNT.I ∈ w ∧ Symbol.nonterminal ExNT.A ∈ w) := by
    rcases ex_leftmost_reachable_shape (d₁.append (.single hr₁ hstep₁)) with
      ⟨m, hw⟩ | ⟨m, _, hw⟩ | ⟨m, j, k, _, _, hw⟩ <;> rw [hw] <;> simp [aRep, bRep, BRep]
  have hdisj_Ib : ¬ (Symbol.nonterminal ExNT.I ∈ w ∧ Symbol.terminal ExTerm.b ∈ w) := by
    rcases ex_leftmost_reachable_shape (d₁.append (.single hr₁ hstep₁)) with
      ⟨m, hw⟩ | ⟨m, _, hw⟩ | ⟨m, j, k, _, _, hw⟩ <;> rw [hw] <;> simp [aRep, bRep, BRep]
  have hdisj_Ab : ¬ (Symbol.nonterminal ExNT.A ∈ w ∧ Symbol.terminal ExTerm.b ∈ w) := by
    rcases ex_leftmost_reachable_shape (d₁.append (.single hr₁ hstep₁)) with
      ⟨m, hw⟩ | ⟨m, _, hw⟩ | ⟨m, j, k, _, _, hw⟩ <;> rw [hw] <;> simp [aRep, bRep, BRep]
  rcases h1 with ⟨rfl, hI1⟩ | ⟨rfl, hA1⟩ | ⟨rfl, hb1⟩ | ⟨rfl | rfl, hnI1, hnA1, hnb1⟩ <;>
  rcases h2 with ⟨rfl, hI2⟩ | ⟨rfl, hA2⟩ | ⟨rfl, hb2⟩ | ⟨rfl | rfl, hnI2, hnA2, hnb2⟩ <;>
  first
  | exact (hne rfl).elim
  | exact (hdisj_IA ⟨hI1, hA2⟩).elim
  | exact (hdisj_IA ⟨hI2, hA1⟩).elim
  | exact (hdisj_Ib ⟨hI1, hb2⟩).elim
  | exact (hdisj_Ib ⟨hI2, hb1⟩).elim
  | exact (hdisj_Ab ⟨hA1, hb2⟩).elim
  | exact (hdisj_Ab ⟨hA2, hb1⟩).elim
  | exact (hnI2 hI1).elim
  | exact (hnI1 hI2).elim
  | exact (hnA2 hA1).elim
  | exact (hnA1 hA2).elim
  | exact (hnb2 hb1).elim
  | exact (hnb1 hb2).elim
  | exact horth_24
  | exact horth_42

/-! ### Exact Amplitudes, Probabilities, and Well-Formedness (`main.tex:264-304`) -/

private lemma prod_map_replicate {α M : Type*} [Monoid M] (n : ℕ) (x : α) (f : α → M) :
    ((List.replicate n x).map f).prod = (f x) ^ n := by
  rw [List.map_replicate, List.prod_replicate]

/-- Exact coordinate formula for the first derivation of `aⁿbⁿ` (`n ≥ 1`, `main.tex:274`). -/
theorem exampleGrammar_derivOne_amp (n : ℕ) (hn : 1 ≤ n) :
    exampleGrammar.derivAmp (exDerivOne n hn) =
      WithLp.toLp 2
        ![(Complex.I / 2) ^ n * exScale ^ n,
          -((-Complex.I / 2) ^ n * exScale ^ n),
          (-Complex.I / 2) ^ n * exScale ^ n,
          -((Complex.I / 2) ^ n * exScale ^ n)] := by
  have hpow : exScale ^ (n - 1) * exScale = exScale ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hnegI : -(Complex.I / 2) = -Complex.I / 2 := by ring
  ext k
  rw [QuantumCFG.derivAmp_apply, exDerivOne_rules n hn, List.map_append, List.map_append,
    List.prod_append, List.prod_append, prod_map_replicate, prod_map_replicate]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [exAmp_r1, exAmp_r2, exAmp_r5]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hnegI]
  · calc
      exScale ^ (n - 1) * exScale * (Complex.I / 2) ^ n =
          exScale ^ n * (Complex.I / 2) ^ n := by rw [hpow]
      _ = (Complex.I / 2) ^ n * exScale ^ n := mul_comm _ _
  · calc
      exScale ^ (n - 1) * (-exScale) * (-Complex.I / 2) ^ n =
          -(exScale ^ (n - 1) * exScale) * (-Complex.I / 2) ^ n := by ring
      _ = -(exScale ^ n) * (-Complex.I / 2) ^ n := by rw [hpow]
      _ = -((-Complex.I / 2) ^ n * exScale ^ n) := by ring
  · calc
      exScale ^ (n - 1) * exScale * (-Complex.I / 2) ^ n =
          exScale ^ n * (-Complex.I / 2) ^ n := by rw [hpow]
      _ = (-Complex.I / 2) ^ n * exScale ^ n := mul_comm _ _
  · calc
      exScale ^ (n - 1) * (-exScale) * (Complex.I / 2) ^ n =
          -(exScale ^ (n - 1) * exScale) * (Complex.I / 2) ^ n := by ring
      _ = -(exScale ^ n) * (Complex.I / 2) ^ n := by rw [hpow]
      _ = -((Complex.I / 2) ^ n * exScale ^ n) := by ring

/-- Exact coordinate formula for the second derivation of `aⁿbⁿ` (`n ≥ 2`, `main.tex:290`). -/
theorem exampleGrammar_derivTwo_amp (n : ℕ) (hn : 2 ≤ n) :
    exampleGrammar.derivAmp (exDerivTwo n hn) =
      WithLp.toLp 2
        ![(Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1),
          -((-Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1)),
          (-Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1),
          -((Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1))] := by
  have hpow : exScale ^ (n - 2) * exScale = exScale ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hnegI : -(Complex.I / 2) = -Complex.I / 2 := by ring
  ext k
  rw [QuantumCFG.derivAmp_apply, exDerivTwo_rules n hn, List.map_append, List.map_append,
    List.prod_append, List.prod_append, prod_map_replicate, prod_map_replicate]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [exAmp_r1, exAmp_r3, exAmp_r4, exAmp_r5]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hnegI]
  · calc
      exScale ^ (n - 2) * (exScale * (2 : ℂ)⁻¹) * (Complex.I / 2) ^ n =
          (exScale ^ (n - 2) * exScale) * (2 : ℂ)⁻¹ * (Complex.I / 2) ^ n := by ring
      _ = (Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1) := by rw [hpow]; ring
  · calc
      exScale ^ (n - 2) * (exScale * -(2 : ℂ)⁻¹) * (-Complex.I / 2) ^ n =
          -((exScale ^ (n - 2) * exScale) * (2 : ℂ)⁻¹ * (-Complex.I / 2) ^ n) := by ring
      _ = -((-Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1)) := by rw [hpow]; ring
  · calc
      exScale ^ (n - 2) * (-exScale * -(2 : ℂ)⁻¹) * (-Complex.I / 2) ^ n =
          (exScale ^ (n - 2) * exScale) * (2 : ℂ)⁻¹ * (-Complex.I / 2) ^ n := by ring
      _ = (-Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1) := by rw [hpow]; ring
  · calc
      exScale ^ (n - 2) * (-exScale * (2 : ℂ)⁻¹) * (Complex.I / 2) ^ n =
          -((exScale ^ (n - 2) * exScale) * (2 : ℂ)⁻¹ * (Complex.I / 2) ^ n) := by ring
      _ = -((Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1)) := by rw [hpow]; ring

/-- Helper algebraic identity: `exScale ^ n + (1 / 2) * exScale ^ (n - 1) = (1 + √3) * exScale ^ n`
for `n ≥ 1`. -/
private lemma exScale_combine (n : ℕ) (hn : 1 ≤ n) :
    exScale ^ n + (2 : ℂ)⁻¹ * exScale ^ (n - 1) = ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n := by
  have h1 : exScale ^ n = exScale ^ (n - 1) * exScale := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hne : ((2 * Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2 : (2 : ℂ)⁻¹ = ((Real.sqrt 3 : ℝ) : ℂ) * exScale := by
    rw [exScale]
    field_simp [hne]
    push_cast
    ring
  rw [h2]
  calc
    exScale ^ n + ((Real.sqrt 3 : ℝ) : ℂ) * exScale * exScale ^ (n - 1) =
        exScale ^ n + ((Real.sqrt 3 : ℝ) : ℂ) * (exScale ^ (n - 1) * exScale) := by ring
    _ = exScale ^ n + ((Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n := by rw [← h1]
    _ = ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n := by push_cast; ring

/-- Exact total word amplitude of `ab` (`n = 1`, `main.tex:297`):
`⟨i / (4√3), i / (4√3), -i / (4√3), -i / (4√3)⟩`. -/
theorem exampleGrammar_wordAmp_ab :
    exampleGrammar.wordAmp [ExTerm.a, ExTerm.b] =
      WithLp.toLp 2
        ![Complex.I / (4 * (Real.sqrt 3 : ℂ)),
          Complex.I / (4 * (Real.sqrt 3 : ℂ)),
          -(Complex.I / (4 * (Real.sqrt 3 : ℂ))),
          -(Complex.I / (4 * (Real.sqrt 3 : ℂ)))] := by
  have hab : [ExTerm.a, ExTerm.b] = anbn 1 := rfl
  have huniq : ∀ d : LeftmostDeriv exampleGrammar [.nonterminal .I]
      (([ExTerm.a, ExTerm.b]).map Symbol.terminal), d = exDerivOne 1 le_rfl := by
    intro d
    rcases exampleGrammar_leftmostDeriv_cases [ExTerm.a, ExTerm.b] d with
      ⟨n, hn, hw, h1 | ⟨hn2, _⟩⟩
    · have hlen := congrArg List.length hw
      simp only [anbn, List.length_cons, List.length_nil, List.length_append,
        List.length_replicate] at hlen
      have hn1 : n = 1 := by omega
      subst hn1
      exact LeftmostDeriv.ext_rules h1
    · have hlen := congrArg List.length hw
      simp only [anbn, List.length_cons, List.length_nil, List.length_append,
        List.length_replicate] at hlen
      omega
  have hval : (Complex.I / 2) * exScale = Complex.I / (4 * (Real.sqrt 3 : ℂ)) := by
    rw [exScale]
    push_cast
    ring
  have hval' : (-Complex.I / 2) * exScale = -(Complex.I / (4 * (Real.sqrt 3 : ℂ))) := by
    rw [exScale]
    push_cast
    ring
  ext k
  rw [QuantumCFG.wordAmp_apply]
  change ∑' d : LeftmostDeriv exampleGrammar [.nonterminal .I] ((anbn 1).map Symbol.terminal),
    (exampleGrammar.derivAmp d).ofLp k = _
  rw [tsum_eq_single (exDerivOne 1 le_rfl) (fun d hd ↦ (hd (huniq d)).elim),
    exampleGrammar_derivOne_amp 1 le_rfl]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pow_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hval, hval', neg_neg]

/-- Exact probability of `ab` (`n = 1`, `main.tex:301`): `f(ab) = 1 / 12`. -/
theorem exampleGrammar_wordProb_ab :
    exampleGrammar.wordProb [ExTerm.a, ExTerm.b] = (1 / 12 : ℝ) := by
  rw [QuantumCFG.wordProb_eq_norm_sq, exampleGrammar_wordAmp_ab, norm_sq_vec4]
  have hnorm : ‖Complex.I / (4 * (Real.sqrt 3 : ℂ))‖ ^ 2 = (1 / 48 : ℝ) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 3), div_pow, one_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  simp only [norm_neg, hnorm]
  norm_num

/-- Exact total word amplitude of `aⁿbⁿ` for `n ≥ 2` (`main.tex:292`, correcting the stray
superscript typo in the third coordinate):
`⟨(i/2)ⁿ (1+√3)/(2√3)ⁿ, -(-i/2)ⁿ (1+√3)/(2√3)ⁿ, (-i/2)ⁿ (1+√3)/(2√3)ⁿ, -(i/2)ⁿ (1+√3)/(2√3)ⁿ⟩`. -/
theorem exampleGrammar_wordAmp_anbn (n : ℕ) (hn : 2 ≤ n) :
    exampleGrammar.wordAmp (anbn n) =
      WithLp.toLp 2
        ![(Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n,
          -((-Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n),
          (-Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n,
          -((Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n)] := by
  classical
  let d₁ := exDerivOne n (by omega)
  let d₂ := exDerivTwo n hn
  have hcases : ∀ d : LeftmostDeriv exampleGrammar [.nonterminal .I]
      ((anbn n).map Symbol.terminal), d = d₁ ∨ d = d₂ := by
    intro d
    rcases exampleGrammar_leftmostDeriv_cases (anbn n) d with ⟨m, hm, hw, h1 | ⟨hm2, h2⟩⟩
    · have hlen := congrArg List.length hw
      simp only [anbn, List.length_append, List.length_replicate] at hlen
      have hmn : m = n := by omega
      subst hmn
      exact Or.inl (LeftmostDeriv.ext_rules h1)
    · have hlen := congrArg List.length hw
      simp only [anbn, List.length_append, List.length_replicate] at hlen
      have hmn : m = n := by omega
      subst hmn
      exact Or.inr (LeftmostDeriv.ext_rules h2)
  have hfintype : Fintype (LeftmostDeriv exampleGrammar [.nonterminal .I]
      ((anbn n).map Symbol.terminal)) :=
    Fintype.ofList [d₁, d₂] fun d ↦ by
      rcases hcases d with rfl | rfl <;> simp
  have huniv : (Finset.univ : Finset (LeftmostDeriv exampleGrammar [.nonterminal .I]
      ((anbn n).map Symbol.terminal))) = {d₁, d₂} := by
    ext d
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hcases d
  have hne : d₁ ≠ d₂ := exDerivOne_ne_exDerivTwo n hn
  have hcomb := exScale_combine n (by omega)
  ext k
  rw [QuantumCFG.wordAmp_apply]
  change ∑' d : LeftmostDeriv exampleGrammar [.nonterminal .I] ((anbn n).map Symbol.terminal),
    (exampleGrammar.derivAmp d).ofLp k = _
  rw [tsum_fintype, huniv, Finset.sum_pair hne]
  dsimp only [d₁, d₂]
  rw [exampleGrammar_derivOne_amp n (by omega), exampleGrammar_derivTwo_amp n hn]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · calc
      (Complex.I / 2) ^ n * exScale ^ n + (Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1) =
          (Complex.I / 2) ^ n * (exScale ^ n + (2 : ℂ)⁻¹ * exScale ^ (n - 1)) := by ring
      _ = (Complex.I / 2) ^ n * (((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n) := by rw [hcomb]
      _ = (Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n := by ring
  · calc
      -((-Complex.I / 2) ^ n * exScale ^ n) +
          -((-Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1)) =
          -((-Complex.I / 2) ^ n * (exScale ^ n + (2 : ℂ)⁻¹ * exScale ^ (n - 1))) := by ring
      _ = -((-Complex.I / 2) ^ n * (((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n)) := by rw [hcomb]
      _ = -((-Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n) := by ring
  · calc
      (-Complex.I / 2) ^ n * exScale ^ n + (-Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1) =
          (-Complex.I / 2) ^ n * (exScale ^ n + (2 : ℂ)⁻¹ * exScale ^ (n - 1)) := by ring
      _ = (-Complex.I / 2) ^ n * (((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n) := by rw [hcomb]
      _ = (-Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n := by ring
  · calc
      -((Complex.I / 2) ^ n * exScale ^ n) +
          -((Complex.I / 2) ^ n * (2 : ℂ)⁻¹ * exScale ^ (n - 1)) =
          -((Complex.I / 2) ^ n * (exScale ^ n + (2 : ℂ)⁻¹ * exScale ^ (n - 1))) := by ring
      _ = -((Complex.I / 2) ^ n * (((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n)) := by rw [hcomb]
      _ = -((Complex.I / 2) ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n) := by ring

/-- Exact probability formula for `aⁿbⁿ` (`n ≥ 2`, `main.tex:293`):
`f(aⁿbⁿ) = 8(2 + √3) / 48ⁿ`. -/
theorem exampleGrammar_wordProb_anbn (n : ℕ) (hn : 2 ≤ n) :
    exampleGrammar.wordProb (anbn n) = 8 * (2 + Real.sqrt 3) / (48 : ℝ) ^ n := by
  rw [QuantumCFG.wordProb_eq_norm_sq, exampleGrammar_wordAmp_anbn n hn, norm_sq_vec4]
  have hnorm_half : ‖(Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
  have hnorm_neg_half : ‖(-Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]
  have hcoord : ∀ z : ℂ, ‖z‖ = (1 / 2 : ℝ) →
      ‖z ^ n * ((1 + Real.sqrt 3 : ℝ) : ℂ) * exScale ^ n‖ ^ 2 =
        2 * (2 + Real.sqrt 3) / (48 : ℝ) ^ n := by
    intro z hz
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt 3),
      mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, pow_mul, pow_mul, norm_sq_exScale]
    have hsq : (1 + Real.sqrt 3) ^ 2 = 2 * (2 + Real.sqrt 3) := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [h3]
    rw [hsq]
    have h48 : ((1 / 2 : ℝ) ^ 2) ^ n * (1 / 12 : ℝ) ^ n = ((48 : ℝ) ^ n)⁻¹ := by
      rw [← mul_pow]
      have hbase : (1 / 2 : ℝ) ^ 2 * (1 / 12 : ℝ) = (48 : ℝ)⁻¹ := by norm_num
      rw [hbase, inv_pow]
    calc
      ((1 / 2 : ℝ) ^ 2) ^ n * (2 * (2 + Real.sqrt 3)) * (1 / 12 : ℝ) ^ n =
          2 * (2 + Real.sqrt 3) * (((1 / 2 : ℝ) ^ 2) ^ n * (1 / 12 : ℝ) ^ n) := by ring
      _ = 2 * (2 + Real.sqrt 3) * ((48 : ℝ) ^ n)⁻¹ := by rw [h48]
      _ = 2 * (2 + Real.sqrt 3) / (48 : ℝ) ^ n := by rw [div_eq_mul_inv]
  simp only [norm_neg, hcoord (Complex.I / 2) hnorm_half, hcoord (-Complex.I / 2) hnorm_neg_half]
  ring

/-- Probability bound for `aⁿbⁿ` (`n > 1`, `main.tex:293`): `f(aⁿbⁿ) < 1`. -/
theorem exampleGrammar_wordProb_anbn_lt_one (n : ℕ) (hn : 1 < n) :
    exampleGrammar.wordProb (anbn n) < 1 := by
  rw [exampleGrammar_wordProb_anbn n hn]
  have hsqrt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hnum : 8 * (2 + Real.sqrt 3) < 32 := by linarith
  have hpow : (48 : ℝ) ^ 2 ≤ (48 : ℝ) ^ n := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 48) hn
  have hden : (32 : ℝ) < (48 : ℝ) ^ n := by linarith [show (48 : ℝ) ^ 2 = 2304 by norm_num]
  rw [div_lt_one (by positivity : (0 : ℝ) < (48 : ℝ) ^ n)]
  linarith

/-- Any terminal word not of the form `aⁿbⁿ` (`n ≥ 1`) has zero probability in Example 1. -/
theorem exampleGrammar_wordProb_eq_zero_of_ne_anbn (w : List ExTerm)
    (hw : ∀ n : ℕ, 1 ≤ n → w ≠ anbn n) :
    exampleGrammar.wordProb w = 0 := by
  refine exampleGrammar.wordProb_eq_zero_of_isEmpty w ⟨fun d ↦ ?_⟩
  rcases exampleGrammar_leftmostDeriv_cases w d with ⟨n, hn, heq, _⟩
  exact hw n hn heq

/-- **Example 1 conclusion (`main.tex:302`)**: The quantum language generated by `exampleGrammar`
is well-formed (`0 ≤ f(w) ≤ 1` for every `w ∈ {a, b}*`). -/
theorem exampleGrammar_isWellFormedLanguage : exampleGrammar.IsWellFormedLanguage := by
  rw [QuantumCFG.isWellFormedLanguage_iff]
  intro w
  refine ⟨exampleGrammar.wordProb_nonneg w, ?_⟩
  by_cases h : ∃ n : ℕ, 1 ≤ n ∧ w = anbn n
  · rcases h with ⟨n, hn, rfl⟩
    by_cases h1 : n = 1
    · subst h1
      change exampleGrammar.wordProb [ExTerm.a, ExTerm.b] ≤ 1
      rw [exampleGrammar_wordProb_ab]
      norm_num
    · exact le_of_lt (exampleGrammar_wordProb_anbn_lt_one n (by omega))
  · push Not at h
    rw [exampleGrammar_wordProb_eq_zero_of_ne_anbn w h]
    norm_num

end Papers.arxiv_2505_13937
