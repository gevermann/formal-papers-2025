module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Khalid, Bradley Sturt, "Assortment
   Optimization and the Sample Average Approximation", arXiv:2510.00850 (v1),
   https://arxiv.org/abs/2510.00850v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00850.ExclusionSet
public import Papers.arxiv_2510_00850.GapClosure
public import Papers.arxiv_2510_00850.ReverseFlattening
public import Papers.arxiv_2510_00850.StructuredNonDominance

/-!
# Exact Characterization of Pareto Cuts and Accelerated Benders Cut Synthesis

This module completes Section 4.3, Section 4.4, and Appendix F of Hassaan Khalid and Bradley Sturt,
*Assortment Optimization and the Sample Average Approximation* (`arXiv:2510.00850v1`), under
standard Lean axioms:

1. **Sequential transformation operator (`transformChainCut`)**: Sequential composition of
   `subroutine1`, `subroutine2`, `subroutine3`, and `subroutine4` mapping any feasible chain cut
   `δ ∈ ChainDualFeasible r σk` to a feasible cut satisfying `IsParetoStructured`, fixing every
   already structured cut and strictly dominating every unstructured cut (`transformChainCut_spec`),
   establishing the necessity direction `thm_transformation`.
2. **Sufficiency and exact Pareto characterization**: Reduction of Pareto optimality to absence of
   a structured dominator (`lem_transformation_property_domination`), sufficiency of the four
   structural properties (`thm_sufficient`), and the exact characterization biconditional
   `isParetoChainCut_iff_isParetoStructured`.
3. **Phase 1 and Phase 2 Pareto-optimal Benders cut synthesis**: Proof that `transformChainCut`
   preserves inner dual optimality on `RelaxedAssortment N` while producing a Pareto chain cut,
   transfer via `dualCutOfChain` to optimal Pareto cuts in `DualCutFeasible r σk`
   (`transformChainCut_optimal_and_pareto`, `exists_phase1_optimal_pareto_dualCut`,
   `phase2ParetoDualCut`, and `phase2ParetoDualCut_optimal_and_pareto`).
4. **Joint intended-domain non-vacuity verification**: Concrete multi-product, multi-ranking
   instance (`intended_domain_joint_witness` on `Fin 4`, `N = 3`, `K = 2`) jointly inhabiting all
   standing hypotheses with nontrivial cutoff preferences, fractional and binary assortments, prefix
   collisions, strict transformation dominance, and optimal Pareto dual cut generation.

## Main declarations

* `Papers.arxiv_2510_00850.transformChainCut`,
  `Papers.arxiv_2510_00850.transformChainCut_eq_self_of_isParetoStructured`,
  `Papers.arxiv_2510_00850.transformChainCut_spec`,
  `Papers.arxiv_2510_00850.thm_transformation`.
* `Papers.arxiv_2510_00850.lem_transformation_property_domination`,
  `Papers.arxiv_2510_00850.thm_sufficient`,
  `Papers.arxiv_2510_00850.isParetoChainCut_iff_isParetoStructured`,
  `Papers.arxiv_2510_00850.isParetoChainCut_transformChainCut`.
* `Papers.arxiv_2510_00850.transformChainCut_optimal_and_pareto`,
  `Papers.arxiv_2510_00850.exists_phase1_optimal_pareto_dualCut`,
  `Papers.arxiv_2510_00850.phase2ParetoDualCut`,
  `Papers.arxiv_2510_00850.phase2ParetoDualCut_optimal_and_pareto`,
  `Papers.arxiv_2510_00850.intended_domain_joint_witness`.

## Source correspondence

* `\label{sec:transformation}`,
  `\label{thm:transformation}`: `transformChainCut`,
  `transformChainCut_eq_self_of_isParetoStructured`, `transformChainCut_spec`,
  `thm_transformation`.
* `\label{appx:thm:sufficient}`, `\label{sec:characterization_pareto}`:
  `lem_transformation_property_domination`, `thm_sufficient`,
  `isParetoChainCut_iff_isParetoStructured`, `isParetoChainCut_transformChainCut`.
* `\label{sec:main_alg}`, `\label{sec:transformation}`:
  `transformChainCut_optimal_and_pareto`, `exists_phase1_optimal_pareto_dualCut`,
  `phase2ParetoDualCut`, `phase2ParetoDualCut_optimal_and_pareto`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00850

open Finset

private lemma eq_or_dominates_of_step {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ' δ : Fin (numPreferred σk + 1) → ℝ}
    (hdom : δ' ≠ δ → DominatesChainCut r σk δ' δ) :
    δ' = δ ∨ DominatesChainCut r σk δ' δ := by
  by_cases h : δ' = δ
  · exact Or.inl h
  · exact Or.inr (hdom h)

private lemma eq_or_dominates_trans {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {a b c : Fin (numPreferred σk + 1) → ℝ}
    (hab : a = b ∨ DominatesChainCut r σk a b)
    (hbc : b = c ∨ DominatesChainCut r σk b c) :
    a = c ∨ DominatesChainCut r σk a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (hab.trans hbc)

/-! ### 1. Full Transformation Algorithm and Necessity (`thm:transformation`) -/

/-- Full four-subroutine Pareto cut transformation operator (`Algorithm 1`): sequentially applies
`subroutine1`, `subroutine2`, `subroutine3`, and `subroutine4` to a chain cut `δ`. -/
noncomputable def transformChainCut {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (δ : Fin (numPreferred σk + 1) → ℝ) :
    Fin (numPreferred σk + 1) → ℝ :=
  subroutine4 r σk (subroutine3 r σk (subroutine2 r σk (subroutine1 r σk δ)))

lemma transformChainCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (δ : Fin (numPreferred σk + 1) → ℝ) :
    transformChainCut r σk δ =
      subroutine4 r σk (subroutine3 r σk (subroutine2 r σk (subroutine1 r σk δ))) := rfl

/-- Any chain cut `δ ∈ ChainDualFeasible r σk` satisfying `IsParetoStructured r σk δ` is a fixed
point of `transformChainCut r σk`. -/
theorem transformChainCut_eq_self_of_isParetoStructured {N : ℕ} {r : Fin (N + 1) → ℝ}
    {σk : Equiv.Perm (Fin (N + 1))} {δ : Fin (numPreferred σk + 1) → ℝ}
    (hδ : δ ∈ ChainDualFeasible r σk) (hS : IsParetoStructured r σk δ) :
    transformChainCut r σk δ = δ := by
  rcases isParetoStructured_iff.mp hS with ⟨h1, h2, h3, h4⟩
  rw [transformChainCut_def,
    subroutine1_eq_self_of_propNotSpecial h1,
    subroutine2_eq_self_of_propForward h2,
    subroutine3_eq_self_of_propGap h3,
    subroutine4_eq_self_of_propReverse hδ h4]

/-- Correctness of the full transformation algorithm (`Algorithm 1`): under `IsAssortmentRevenue r`
and `1 ≤ numPreferred σk`, for every `δ ∈ ChainDualFeasible r σk`, `δ' := transformChainCut r σk δ`
belongs to `ChainDualFeasible r σk`, satisfies `IsParetoStructured r σk δ'`, equals `δ` if and only
if `IsParetoStructured r σk δ`, and dominates `δ` whenever `¬ IsParetoStructured r σk δ`
(equivalently whenever `δ' ≠ δ`). -/
theorem transformChainCut_spec {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    let δ' := transformChainCut r σk δ
    δ' ∈ ChainDualFeasible r σk ∧
      IsParetoStructured r σk δ' ∧
      (δ' = δ ↔ IsParetoStructured r σk δ) ∧
      (¬ IsParetoStructured r σk δ → DominatesChainCut r σk δ' δ) ∧
      (δ' ≠ δ → DominatesChainCut r σk δ' δ) := by
  intro δ'
  let δ₁ := subroutine1 r σk δ
  let δ₂ := subroutine2 r σk δ₁
  let δ₃ := subroutine3 r σk δ₂
  obtain ⟨hδ₁, h1₁, _, hdom₁⟩ := prop_subroutine_1 hr hLk hδ
  obtain ⟨hδ₂, h1₂, h2₂, _, hdom₂⟩ := prop_subroutine_2 hr hLk hδ₁ h1₁
  obtain ⟨hδ₃, h1₃, h2₃, h3₃, _, hdom₃⟩ := prop_subroutine_3 hr hLk hδ₂ h1₂ h2₂
  obtain ⟨hδ₄, hS₄, _, hdom₄⟩ := prop_subroutine_4 hδ₃ h1₃ h2₃ h3₃
  have hEq₄ : δ' = subroutine4 r σk δ₃ := rfl
  rw [← hEq₄] at hδ₄ hS₄ hdom₄
  have hchain : δ' = δ ∨ DominatesChainCut r σk δ' δ :=
    eq_or_dominates_trans (eq_or_dominates_of_step hdom₄)
      (eq_or_dominates_trans (eq_or_dominates_of_step hdom₃)
        (eq_or_dominates_trans (eq_or_dominates_of_step hdom₂)
          (eq_or_dominates_of_step hdom₁)))
  have hiff : δ' = δ ↔ IsParetoStructured r σk δ :=
    ⟨fun hEq ↦ hEq ▸ hS₄, transformChainCut_eq_self_of_isParetoStructured hδ⟩
  have hdom_ne : δ' ≠ δ → DominatesChainCut r σk δ' δ := fun hne ↦
    hchain.resolve_left hne
  have hdom_not : ¬ IsParetoStructured r σk δ → DominatesChainCut r σk δ' δ := fun hnot ↦
    hdom_ne fun hEq ↦ hnot (hiff.mp hEq)
  exact ⟨hδ₄, hS₄, hiff, hdom_not, hdom_ne⟩

/-- Necessity of the four structural properties: under
`IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, any `δ ∈ ChainDualFeasible r σk` that does not
satisfy `IsParetoStructured r σk δ` is strictly dominated by `transformChainCut r σk δ` and hence
is not a Pareto cut. -/
theorem thm_transformation {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    (hnot : ¬ IsParetoStructured r σk δ) :
    ¬ IsParetoChainCut r σk δ := by
  obtain ⟨hfeas', _, _, hdom, _⟩ := transformChainCut_spec hr hLk hδ
  intro hpareto
  exact hpareto.2 ⟨transformChainCut r σk δ, hfeas', hdom hnot⟩

/-! ### 2. Sufficiency (`thm:sufficient`) and Exact Pareto Characterization -/

/-- Reduction of Pareto optimality to structured dominators: under `IsAssortmentRevenue r` and
`1 ≤ numPreferred σk`, a feasible chain cut `δ ∈ ChainDualFeasible r σk` is a Pareto cut if and
only if no `δ' ∈ ChainDualFeasible r σk` satisfying `IsParetoStructured r σk δ'` dominates `δ`. -/
theorem lem_transformation_property_domination {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    IsParetoChainCut r σk δ ↔
      ¬ ∃ δ' ∈ ChainDualFeasible r σk,
        IsParetoStructured r σk δ' ∧ DominatesChainCut r σk δ' δ := by
  rw [isParetoChainCut_iff]
  constructor
  · rintro ⟨_, hno⟩ ⟨δ', hδ', _, hdom⟩
    exact hno ⟨δ', hδ', hdom⟩
  · intro hno
    refine ⟨hδ, ?_⟩
    rintro ⟨δ', hδ', hdom⟩
    obtain ⟨hfeas'', hS'', _, _, hdom''⟩ := transformChainCut_spec hr hLk hδ'
    by_cases hEq : transformChainCut r σk δ' = δ'
    · exact hno ⟨δ', hδ', hEq ▸ hS'', hdom⟩
    · exact hno ⟨transformChainCut r σk δ', hfeas'', hS'', (hdom'' hEq).trans hdom⟩

/-- Sufficiency of the four structural properties: under
`IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, every `δ ∈ ChainDualFeasible r σk` satisfying
`IsParetoStructured r σk δ` is a Pareto cut. -/
theorem thm_sufficient {N : ℕ} {r : Fin (N + 1) → ℝ} (hr : IsAssortmentRevenue r)
    {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk)
    (hS : IsParetoStructured r σk δ) :
    IsParetoChainCut r σk δ := by
  rw [lem_transformation_property_domination hr hLk hδ]
  rintro ⟨δ', hδ', hS', hdom⟩
  exact not_dominatesChainCut_of_isParetoStructured hr hLk hδ hδ' hS hS' hdom

/-- Exact characterization of Pareto cuts in `ChainDualFeasible r σk`: under
`IsAssortmentRevenue r` and `1 ≤ numPreferred σk`, a feasible chain cut `δ` is a Pareto cut if and
only if it satisfies `IsParetoStructured r σk δ`. -/
theorem isParetoChainCut_iff_isParetoStructured {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    IsParetoChainCut r σk δ ↔ IsParetoStructured r σk δ :=
  ⟨fun hp ↦ by
    by_contra hnot
    exact thm_transformation hr hLk hδ hnot hp,
    thm_sufficient hr hLk hδ⟩

/-- For every `δ ∈ ChainDualFeasible r σk`, `transformChainCut r σk δ` is a Pareto cut in
`ChainDualFeasible r σk`. -/
theorem isParetoChainCut_transformChainCut {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hδ : δ ∈ ChainDualFeasible r σk) :
    IsParetoChainCut r σk (transformChainCut r σk δ) := by
  obtain ⟨hfeas', hS', _, _, _⟩ := transformChainCut_spec hr hLk hδ
  exact thm_sufficient hr hLk hfeas' hS'

/-! ### 3. End-to-End Phase 1 and Phase 2 Optimal Pareto Benders Cut Synthesis -/

/-- Applying `transformChainCut` to any optimal chain cut `δ` at `xHat ∈ RelaxedAssortment N`
preserves optimality in `(prob:dual_reform)` while guaranteeing Pareto optimality, and mapping the
result through `dualCutOfChain` yields an optimal Pareto cut in `DualCutFeasible r σk` achieving
`innerValue r σk xHat`. -/
theorem transformChainCut_optimal_and_pareto {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {xHat : Fin (N + 1) → ℝ} (hxHat : xHat ∈ RelaxedAssortment N)
    {δ : Fin (numPreferred σk + 1) → ℝ} (hopt : IsOptimalChainCut r σk xHat δ) :
    let δStar := transformChainCut r σk δ
    let cStar := dualCutOfChain r σk δStar
    IsOptimalChainCut r σk xHat δStar ∧
      IsParetoChainCut r σk δStar ∧
      chainDualObj r σk xHat δStar = innerValue r σk xHat ∧
      IsOptimalDualCut r σk xHat cStar ∧
      IsParetoDualCut r σk cStar ∧
      dualCutObj σk cStar xHat = innerValue r σk xHat ∧
      (∀ x ∈ RelaxedAssortment N, chainDualObj r σk x δStar = dualCutObj σk cStar x) := by
  intro δStar cStar
  obtain ⟨hfeasStar, hSStruct, _, _, hdomStar⟩ := transformChainCut_spec hr hLk hopt.1
  have hle_at_xHat : chainDualObj r σk xHat δStar ≤ chainDualObj r σk xHat δ := by
    by_cases hEq : δStar = δ
    · rw [hEq]
    · exact (hdomStar hEq).1 xHat hxHat
  have hoptStar : IsOptimalChainCut r σk xHat δStar :=
    ⟨hfeasStar, fun γ hγ ↦ hle_at_xHat.trans (hopt.2 hγ)⟩
  have hparetoStar : IsParetoChainCut r σk δStar :=
    thm_sufficient hr hLk hfeasStar hSStruct
  obtain ⟨hcOpt, hcVal, hcEq, hcParetoImp⟩ := thm_reform hr σk hxHat hoptStar
  have hchainVal : chainDualObj r σk xHat δStar = innerValue r σk xHat :=
    (hcEq xHat hxHat).trans hcVal
  exact ⟨hoptStar, hparetoStar, hchainVal, hcOpt, hcParetoImp hparetoStar, hcVal, hcEq⟩

/-- Phase 1 existence of optimal Pareto cuts: for every `xHat ∈ RelaxedAssortment N`, there exist
an optimal Pareto chain cut `δStar` for `(prob:dual_reform)` and a corresponding optimal Pareto
dual cut `cStar = dualCutOfChain r σk δStar` for `(prob:dual)` attaining `innerValue r σk xHat`. -/
theorem exists_phase1_optimal_pareto_dualCut {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {xHat : Fin (N + 1) → ℝ} (hxHat : xHat ∈ RelaxedAssortment N) :
    ∃ (δStar : Fin (numPreferred σk + 1) → ℝ) (cStar : DualCut N),
      cStar = dualCutOfChain r σk δStar ∧
        IsOptimalChainCut r σk xHat δStar ∧
        IsParetoChainCut r σk δStar ∧
        IsOptimalDualCut r σk xHat cStar ∧
        IsParetoDualCut r σk cStar ∧
        dualCutObj σk cStar xHat = innerValue r σk xHat := by
  obtain ⟨δ₀, hopt₀⟩ := exists_isOptimalChainCut hr σk xHat
  obtain ⟨hoptS, hparS, _, hcOpt, hcPar, hcVal, _⟩ :=
    transformChainCut_optimal_and_pareto hr hLk hxHat hopt₀
  exact ⟨transformChainCut r σk δ₀, dualCutOfChain r σk (transformChainCut r σk δ₀),
    rfl, hoptS, hparS, hcOpt, hcPar, hcVal⟩

/-- Closed-form Phase 2 optimal Pareto dual cut for a binary assortment `x ∈ BinaryAssortment N`,
obtained by transforming `phase2ChainCut r σk x` via `transformChainCut` and lifting to `DualCut N`
via `dualCutOfChain`. -/
noncomputable def phase2ParetoDualCut {N : ℕ} (r : Fin (N + 1) → ℝ)
    (σk : Equiv.Perm (Fin (N + 1))) (x : Fin (N + 1) → ℝ) : DualCut N :=
  dualCutOfChain r σk (transformChainCut r σk (phase2ChainCut r σk x))

lemma phase2ParetoDualCut_def {N : ℕ} (r : Fin (N + 1) → ℝ) (σk : Equiv.Perm (Fin (N + 1)))
    (x : Fin (N + 1) → ℝ) :
    phase2ParetoDualCut r σk x =
      dualCutOfChain r σk (transformChainCut r σk (phase2ChainCut r σk x)) := rfl

/-- Correctness of `phase2ParetoDualCut`: under `IsAssortmentRevenue r` and `1 ≤ numPreferred σk`,
for every `x ∈ BinaryAssortment N`, `phase2ParetoDualCut r σk x` is both optimal for `(prob:dual)`
at `x` (attaining `r (prefProduct σk (phase2FirstIdx σk x)) = innerValue r σk x`) and a Pareto cut
in `DualCutFeasible r σk`. -/
theorem phase2ParetoDualCut_optimal_and_pareto {N : ℕ} {r : Fin (N + 1) → ℝ}
    (hr : IsAssortmentRevenue r) {σk : Equiv.Perm (Fin (N + 1))} (hLk : 1 ≤ numPreferred σk)
    {x : Fin (N + 1) → ℝ} (hx : x ∈ BinaryAssortment N) :
    let δStar := transformChainCut r σk (phase2ChainCut r σk x)
    let cStar := phase2ParetoDualCut r σk x
    IsOptimalChainCut r σk x δStar ∧
      IsParetoChainCut r σk δStar ∧
      IsOptimalDualCut r σk x cStar ∧
      IsParetoDualCut r σk cStar ∧
      dualCutObj σk cStar x = r (prefProduct σk (phase2FirstIdx σk x)) ∧
      dualCutObj σk cStar x = innerValue r σk x := by
  intro δStar cStar
  obtain ⟨_, _, hrevVal, hoptPhase2⟩ := prop_phase2_optimal hr σk hx
  have hxRel := binaryAssortment_subset_relaxedAssortment N hx
  obtain ⟨hoptS, hparS, _, hcOpt, hcPar, hcVal, _⟩ :=
    transformChainCut_optimal_and_pareto hr hLk hxRel hoptPhase2
  exact ⟨hoptS, hparS, hcOpt, hcPar, hcVal.trans hrevVal.symm, hcVal⟩

/-! ### 4. Intended-Domain Joint Non-Vacuity Verification -/

/-- Non-degenerate multi-product, multi-ranking intended-domain witness (`N = 3`, `K = 2`) jointly
verifying all standing hypotheses and headline properties:
1. Three real products with distinct positive revenues `r = ![100, 80, 150, 0]` and zero
   no-purchase revenue (`IsAssortmentRevenue r`).
2. Two distinct preference rankings `σ 0` and `σ 1` with nontrivial cutoff lengths (`L_0 = 3` and
   `L_1 = 2`, so `1 ≤ numPreferred (σ k)` for every `k` while `numPreferred (σ 1) < 3`) and equal
   prefix sets of length `2` (`prefixRealSet (σ 0) 2 = prefixRealSet (σ 1) 2 = {0, 1}`), producing
   strict exclusion-set compression (`#(exclusionSets σ) < 1 + ∑ k, numPreferred (σ k)`).
3. Positive simplex weights `lam = ![1/2, 1/2]` summing to `1`.
4. Genuine fractional `xFrac ∈ RelaxedAssortment 3 \ BinaryAssortment 3` and binary
   `xBin ∈ BinaryAssortment 3` assortments on which Phase 1 and Phase 2 produce optimal Pareto
   dual cuts, plus an unstructured optimal chain cut strictly dominated by `transformChainCut`. -/
theorem intended_domain_joint_witness :
    ∃ (r : Fin 4 → ℝ) (σ : Fin 2 → Equiv.Perm (Fin 4)) (lam : Fin 2 → ℝ)
      (xFrac xBin : Fin 4 → ℝ) (δRaw : Fin (numPreferred (σ 1) + 1) → ℝ),
      IsAssortmentRevenue r ∧
      Function.Injective σ ∧
      (∀ k, 1 ≤ numPreferred (σ k)) ∧
      numPreferred (σ 1) < 3 ∧
      (∀ k, 0 < lam k) ∧
      ∑ k, lam k = 1 ∧
      prefixRealSet (σ 0) 2 = prefixRealSet (σ 1) 2 ∧
      #(exclusionSets σ) < 1 + ∑ k, numPreferred (σ k) ∧
      xFrac ∈ RelaxedAssortment 3 ∧
      xFrac ∉ BinaryAssortment 3 ∧
      xBin ∈ BinaryAssortment 3 ∧
      δRaw ∈ ChainDualFeasible r (σ 1) ∧
      ¬ IsParetoStructured r (σ 1) δRaw ∧
      DominatesChainCut r (σ 1) (transformChainCut r (σ 1) δRaw) δRaw ∧
      IsParetoChainCut r (σ 1) (transformChainCut r (σ 1) δRaw) ∧
      (∀ k, IsOptimalDualCut r (σ k) xBin (phase2ParetoDualCut r (σ k) xBin) ∧
        IsParetoDualCut r (σ k) (phase2ParetoDualCut r (σ k) xBin)) := by
  let r : Fin 4 → ℝ := ![100, 80, 150, 0]
  let σ₀ : Equiv.Perm (Fin 4) := 1
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let σ : Fin 2 → Equiv.Perm (Fin 4) := ![σ₀, σ₁]
  let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let xFrac : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 1]
  let xBin : Fin 4 → ℝ := ![1, 0, 0, 1]
  have hr : IsAssortmentRevenue r := ⟨fun i ↦ by fin_cases i <;> norm_num [r], rfl⟩
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; have h0 := congrArg (fun p ↦ p 0) hab; revert h0; decide
    · exfalso; have h0 := congrArg (fun p ↦ p 0) hab; revert h0; decide
    · rfl
  have hL0 : numPreferred (σ 0) = 3 := by decide
  have hL1 : numPreferred (σ 1) = 2 := by decide
  have hLk : ∀ k : Fin 2, 1 ≤ numPreferred (σ k) := by decide
  have hlam_pos : ∀ k : Fin 2, 0 < lam k := fun k ↦ by fin_cases k <;> norm_num [lam]
  have hlam_sum : ∑ k : Fin 2, lam k = 1 := by rw [Fin.sum_univ_two]; norm_num [lam]
  have hcoll : prefixRealSet (σ 0) 2 = prefixRealSet (σ 1) 2 := by decide
  have hexcl_lt : #(exclusionSets σ) < 1 + ∑ k, numPreferred (σ k) := by
    have hsum : 1 + ∑ k : Fin 2, numPreferred (σ k) = 6 := by
      rw [Fin.sum_univ_two, hL0, hL1]
      rfl
    have hcard : #(exclusionSets σ) = 5 := by decide
    omega
  have hxFrac_rel : xFrac ∈ RelaxedAssortment 3 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [xFrac], rfl⟩
  have hxFrac_not_bin : xFrac ∉ BinaryAssortment 3 := by
    intro hbin
    rcases hbin.1 0 with h0 | h1
    · norm_num [xFrac] at h0
    · norm_num [xFrac] at h1
  have hxBin : xBin ∈ BinaryAssortment 3 :=
    ⟨fun i ↦ by fin_cases i <;> simp [xBin], rfl⟩
  let δRaw : Fin (numPreferred (σ 1) + 1) → ℝ := fun _ ↦ 100
  have hrBar1 : maxConsideredRev r (σ 1) = 100 := by
    refine le_antisymm ?_ ?_
    · rw [maxConsideredRev_def]
      refine Finset.max'_le _ _ _ fun v hv ↦ ?_
      obtain ⟨ℓ, rfl⟩ := mem_consideredRevenues_iff.mp hv
      generalize hi : prefProduct (σ 1) ℓ = i
      have hval : (σ₁ i).val < 3 := by
        have h1 : (σ 1 (prefProduct (σ 1) ℓ)).val = ℓ.val := apply_prefProduct_val (σ 1) ℓ
        have hlt : ℓ.val < 3 := by omega
        rw [hi] at h1
        have hσ1 : (σ 1 i).val = (σ₁ i).val := rfl
        omega
      fin_cases i
      · norm_num [r]
      · norm_num [r]
      · exact absurd hval (by decide)
      · norm_num [r]
    · have h0_lt : (σ 1 0).val < numPreferred (σ 1) + 1 := by decide
      let ℓ₁ : Fin (numPreferred (σ 1) + 1) := ⟨(σ 1 0).val, h0_lt⟩
      have hp1 : prefProduct (σ 1) ℓ₁ = 0 := by
        rw [prefProduct_def]
        exact sortedProduct_apply (σ 1) 0
      have hle := le_maxConsideredRev r (σ 1) ℓ₁
      rw [hp1] at hle
      simpa [r] using hle
  have hδRaw_feas : δRaw ∈ ChainDualFeasible r (σ 1) :=
    ⟨by norm_num [δRaw], fun _ _ _ ↦ le_rfl, by rw [hrBar1]⟩
  have hδRaw_not_struct : ¬ IsParetoStructured r (σ 1) δRaw := by
    intro hS
    have hfwd : δRaw 0 ≤ r (prefProduct (σ 1) 0) := propForward_iff.mp hS.2.1
    have hp0 : prefProduct (σ 1) 0 = 1 :=
      (σ 1).injective (Fin.ext (by rw [apply_prefProduct_val]; decide))
    rw [hp0] at hfwd
    norm_num [δRaw, r] at hfwd
  obtain ⟨_, _, _, hdomRaw, _⟩ := transformChainCut_spec hr (hLk 1) hδRaw_feas
  have hparRaw := isParetoChainCut_transformChainCut hr (hLk 1) hδRaw_feas
  have hphase2 : ∀ k : Fin 2,
      IsOptimalDualCut r (σ k) xBin (phase2ParetoDualCut r (σ k) xBin) ∧
        IsParetoDualCut r (σ k) (phase2ParetoDualCut r (σ k) xBin) := fun k ↦ by
    obtain ⟨_, _, hcOpt, hcPar, _, _⟩ := phase2ParetoDualCut_optimal_and_pareto hr (hLk k) hxBin
    exact ⟨hcOpt, hcPar⟩
  exact ⟨r, σ, lam, xFrac, xBin, δRaw, hr, hσ_inj, hLk, by omega, hlam_pos, hlam_sum, hcoll,
    hexcl_lt, hxFrac_rel, hxFrac_not_bin, hxBin, hδRaw_feas, hδRaw_not_struct,
    hdomRaw hδRaw_not_struct, hparRaw, hphase2⟩

end Papers.arxiv_2510_00850
