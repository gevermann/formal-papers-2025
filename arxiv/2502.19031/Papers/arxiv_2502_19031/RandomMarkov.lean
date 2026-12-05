module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Clarke, Alexander Milner, "Computing
   all minimal Markov bases in Macaulay2", arXiv:2502.19031, https://arxiv.org/abs/2502.19031v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19031.Counting
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn

import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.FinCases

/-!
# Random Sampling of Minimal Markov Bases (`randomMarkov`) and Modified-Prüfer Uniformity

This module formalizes the random minimal Markov basis sampling procedure of Clarke and Milner
(`arXiv:2502.19031v1`, Section 2.3) under standard Lean axioms, characterizes precisely when the
two-stage procedure yields the uniform distribution on `minimalMarkovBasesFinset k hA`, analyzes
the minimal `1 × 4` counterexample configuration matrix `A = (2 3 4 6)`, and constructs a
uniform sampler across all configuration matrices via modified Prüfer sequences:

1. **Two-stage random sampling `PMF` (`twoStageChoicesPMF`, `twoStageRandomMarkovPMF`)**:
   - `uniformPMF α` equips any nonempty finite type `α` with the uniform probability mass function
     assigning mass `(Nat.card α : ℝ≥0∞)⁻¹` to each inhabitant, bridged via `PMF.toMeasure` to
     `MeasureTheory.Measure.uniformOfFinset` and `ProbabilityTheory.uniformOn`;
   - `allMarkovFinsetEquiv k hA` packages the explicit bijection
     `x ↦ allMarkovBasis hA x` between `AllMarkovChoices hA` and `↥(minimalMarkovBasesFinset k hA)`;
   - `twoStageChoicesPMF hA` samples a tuple of spanning trees `T : ComponentTreeFamily hA`
     uniformly and then samples a family of choice functions uniformly on the edges of `T`, with
     point-mass formula `twoStageChoicesPMF_apply` (and `twoStageChoicesPMF_apply_fintype`), and
     `twoStageRandomMarkovPMF k hA` pushes this distribution forward to minimal Markov bases.
2. **Exact uniformity characterization (`twoStageRandomMarkovPMF_eq_uniform_iff`)**:
   - `twoStageRandomMarkovPMF k hA` equals `uniformPMF ↥(minimalMarkovBasesFinset k hA)` if and
     only if for every generating fiber `t ∈ generatingFiberFinset hA`, either the fiber graph
     `fiberGraph A t` has at most two connected components (`Fintype.card (FiberComp hA t) ≤ 2`) or
     all connected components of `fiberGraph A t` have equal vertex cardinality.
3. **Concrete `1 × 4` counterexample `A = (2 3 4 6)` (`counterexample2346Matrix`)**:
   - `isConfigMatrix_counterexample2346Matrix` verifies that `A = (2 3 4 6)` is a configuration
     matrix with `generatingFiberFinset _ = {t₄, t₆}` and `countMarkov _ = 8`;
   - At `t₆ = (6)`, the fiber consists of `(0,0,0,1)`, `(0,2,0,0)`, `(1,0,1,0)`, and `(3,0,0,0)`,
     splitting into `3` connected components of sizes `1, 1, 2`;
   - `twoStageRandomMarkovPMF_counterexample2346_ne_uniform` proves that the two-stage sampler is
     non-uniform on minimal Markov bases of `A = (2 3 4 6)`, and
     `twoStageRandomMarkovPMF_basisStar2` and `twoStageRandomMarkovPMF_basisStar1` evaluate exact
     probabilities `1 / 12` and `1 / 6` on explicit minimal Markov bases versus the uniform mass
     `1 / 8`.
4. **Uniform sampling via modified Prüfer sequences (`modifiedPruferRandomMarkovPMF`)**:
   - `ModifiedPruferCode hA`, `modifiedPruferAllMarkovEquiv k hA`, and
     `modifiedPruferRandomMarkovPMF k hA` push the uniform distribution on modified Prüfer
     parameter tuples through `modifiedPruferEquiv` and `allMarkovFinsetEquiv`, achieving exact
     uniformity (`modifiedPruferRandomMarkovPMF_eq_uniform`) for every configuration matrix.

## Main declarations

- `Papers.arxiv_2502_19031.uniformPMF`, `Papers.arxiv_2502_19031.uniformPMF_apply`,
  `Papers.arxiv_2502_19031.toMeasure_uniformPMF_eq_uniformOfFinset`,
  `Papers.arxiv_2502_19031.toMeasure_uniformPMF_eq_uniformOn`
- `Papers.arxiv_2502_19031.instNonemptyComponentTreeFamily`,
  `Papers.arxiv_2502_19031.instNonemptyTreeEdgeChoicesFiberCompVert`,
  `Papers.arxiv_2502_19031.instNonemptyMinimalMarkovBasesSubtype`,
  `Papers.arxiv_2502_19031.instNonemptyMinimalMarkovBasesFinset`,
  `Papers.arxiv_2502_19031.allMarkovFinsetEquiv`
- `Papers.arxiv_2502_19031.twoStageChoicesPMF`,
  `Papers.arxiv_2502_19031.twoStageChoicesPMF_apply`,
  `Papers.arxiv_2502_19031.twoStageChoicesPMF_apply_fintype`,
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF`
- `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_eq_uniform_iff`,
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_eq_uniform_iff_three_le`,
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_const_iff`
- `Papers.arxiv_2502_19031.counterexample2346Matrix`,
  `Papers.arxiv_2502_19031.isConfigMatrix_counterexample2346Matrix`,
  `Papers.arxiv_2502_19031.generatingFiberFinset_counterexample2346`,
  `Papers.arxiv_2502_19031.countMarkov_counterexample2346`,
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_counterexample2346_ne_uniform`,
  `Papers.arxiv_2502_19031.counterexample2346BasisStar2`,
  `Papers.arxiv_2502_19031.counterexample2346BasisStar1`,
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_basisStar2`,
  `Papers.arxiv_2502_19031.twoStageRandomMarkovPMF_basisStar1`
- `Papers.arxiv_2502_19031.ModifiedPruferCode`,
  `Papers.arxiv_2502_19031.modifiedPruferAllMarkovEquiv`,
  `Papers.arxiv_2502_19031.modifiedPruferRandomMarkovPMF`,
  `Papers.arxiv_2502_19031.modifiedPruferRandomMarkovPMF_eq_uniform`

## Source correspondence

- `main.tex` (`arXiv:2502.19031v1`), Section 2.3 ("Random sampling",
  lines 344–350): `twoStageChoicesPMF`, `twoStageRandomMarkovPMF`,
  `twoStageRandomMarkovPMF_eq_uniform_iff`, `ModifiedPruferCode`,
  `modifiedPruferAllMarkovEquiv`, `modifiedPruferRandomMarkovPMF`,
  `modifiedPruferRandomMarkovPMF_eq_uniform`.

## Formalization Notes

- `main.tex` (`arXiv:2502.19031v1`), Section 2.3, line 344:
  Sampling an element `T ∈ 𝒯` uniformly and then sampling a collection of edge-choice functions
  uniformly conditional on `T` weights each minimal Markov basis associated to `T` inversely by
  `∏_t ∏_{c ∈ C_t} |c|^{deg_{T_t}(c)}`, which depends on the vertex degrees of `T_t` whenever some
  generating fiber `t` has `n_t ≥ 3` connected components of unequal sizes
  (`twoStageChoicesPMF_apply`, `twoStageRandomMarkovPMF_eq_uniform_iff`). On the `1 × 4`
  configuration matrix `A = (2 3 4 6)` (`counterexample2346Matrix`), the generating fiber `t₆ = (6)`
  has `3` connected components of sizes `1, 1, 2` and `countMarkov _ = 8`, so minimal Markov bases
  arising from the star tree centered at the size-`2` component receive probability `1 / 12` whereas
  those centered at a size-`1` component receive probability `1 / 6`
  (`twoStageRandomMarkovPMF_basisStar2`, `twoStageRandomMarkovPMF_basisStar1`,
  `twoStageRandomMarkovPMF_counterexample2346_ne_uniform`). Sampling uniformly from
  `ModifiedPruferCode hA` via the modified Prüfer bijection of Section 2.2 restores exact
  uniformity over all minimal Markov bases for every configuration matrix
  (`modifiedPruferRandomMarkovPMF_eq_uniform`).
-/

public section

namespace Papers.arxiv_2502_19031

open scoped ENNReal

/-! ### 1. Uniform Probability Mass Functions on Nonempty Finite Types -/

section UniformPMF

/-- The uniform probability mass function on a nonempty finite type `α`, assigning equal probability
mass `(Nat.card α : ℝ≥0∞)⁻¹` to every element of `α`. -/
@[expose] noncomputable def uniformPMF (α : Type*) [Finite α] [Nonempty α] : PMF α := by
  let _ : Fintype α := Fintype.ofFinite α
  exact PMF.ofFintype (fun _ ↦ (Nat.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (ENNReal.natCast_ne_top _))

/-- Definitional unfolding of `uniformPMF`. -/
theorem uniformPMF_def (α : Type*) [Finite α] [Nonempty α] :
    uniformPMF α =
      (let _ : Fintype α := Fintype.ofFinite α
      PMF.ofFintype (fun _ ↦ (Nat.card α : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
          (ENNReal.natCast_ne_top _))) :=
  rfl

/-- Point-mass evaluation of `uniformPMF α` in terms of `Nat.card α`. -/
@[simp, grind =]
theorem uniformPMF_apply (α : Type*) [Finite α] [Nonempty α] (a : α) :
    uniformPMF α a = (Nat.card α : ℝ≥0∞)⁻¹ :=
  rfl

/-- Point-mass evaluation of `uniformPMF α` on a `Fintype` in terms of `Fintype.card α`. -/
theorem uniformPMF_apply_fintype (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformPMF_apply, Nat.card_eq_fintype_card]

/-- The support of `uniformPMF α` is `Set.univ`. -/
@[simp]
theorem support_uniformPMF (α : Type*) [Finite α] [Nonempty α] :
    (uniformPMF α).support = Set.univ := by
  ext a
  simp only [PMF.mem_support_iff, uniformPMF_apply, Set.mem_univ, ne_eq,
    ENNReal.inv_eq_zero, ENNReal.natCast_ne_top, not_false_eq_true]

/-- The measure associated to `uniformPMF α` agrees with
`MeasureTheory.Measure.uniformOfFinset Finset.univ`. -/
theorem toMeasure_uniformPMF_eq_uniformOfFinset (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (uniformPMF α).toMeasure = MeasureTheory.Measure.uniformOfFinset Finset.univ := by
  classical
  ext s _
  rw [PMF.toMeasure_apply_fintype, MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ,
    div_eq_mul_inv]
  have hind : ∀ x : α, s.indicator (uniformPMF α) x =
      if x ∈ s then (Fintype.card α : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx, uniformPMF_apply_fintype, hx, ↓reduceIte]
    · simp only [Set.indicator_of_notMem hx, hx, ↓reduceIte]
  simp_rw [hind]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- The measure associated to `uniformPMF α` agrees with
`ProbabilityTheory.uniformOn (Set.univ : Set α)`. -/
theorem toMeasure_uniformPMF_eq_uniformOn (α : Type*) [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    (uniformPMF α).toMeasure = ProbabilityTheory.uniformOn (Set.univ : Set α) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  ext s _
  rw [toMeasure_uniformPMF_eq_uniformOfFinset, MeasureTheory.Measure.uniformOfFinset_apply,
    ProbabilityTheory.uniformOn_univ, Finset.card_univ]
  congr 1
  have hsub : (s : Set α) = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) := by ext x; simp
  conv_rhs => rw [hsub, MeasureTheory.Measure.count_apply_finset]

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (e.symm_apply_eq.mpr h).symm
    simp [hne]

private lemma pmf_map_equiv_apply_self {α β : Type*} (p : PMF α) (e : α ≃ β) (a : α) :
    p.map e (e a) = p a := by
  rw [pmf_map_equiv_apply, e.symm_apply_apply]

/-- Mapping `uniformPMF α` along any equivalence `e : α ≃ β` yields `uniformPMF β`. -/
theorem map_equiv_uniformPMF {α β : Type*} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (e : α ≃ β) : (uniformPMF α).map e = uniformPMF β := by
  ext b
  rw [pmf_map_equiv_apply, uniformPMF_apply, uniformPMF_apply, Nat.card_congr e]

/-- A probability mass function `p` on a nonempty finite type `α` equals `uniformPMF α` if and only
if `p` takes the same value at every pair of elements of `α`. -/
theorem eq_uniformPMF_iff_const {α : Type*} [Finite α] [Nonempty α] (p : PMF α) :
    p = uniformPMF α ↔ ∀ x y : α, p x = p y := by
  constructor
  · rintro rfl x y
    simp
  · intro hconst
    let _ : Fintype α := Fintype.ofFinite α
    obtain ⟨x₀⟩ := ‹Nonempty α›
    have hsum : ∑ x : α, p x = 1 := by
      have hts := p.tsum_coe
      rwa [tsum_eq_sum (s := Finset.univ) fun x hx ↦ (hx (Finset.mem_univ x)).elim] at hts
    have hmul : (Nat.card α : ℝ≥0∞) * p x₀ = 1 := by
      rw [← hsum, Finset.sum_congr rfl fun x _ ↦ hconst x x₀, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    have hx₀ : p x₀ = (Nat.card α : ℝ≥0∞)⁻¹ := by
      have hinv : (Nat.card α : ℝ≥0∞)⁻¹ * ((Nat.card α : ℝ≥0∞) * p x₀) =
          (Nat.card α : ℝ≥0∞)⁻¹ * 1 := congrArg ((Nat.card α : ℝ≥0∞)⁻¹ * ·) hmul
      rwa [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
        (ENNReal.natCast_ne_top _), one_mul, mul_one] at hinv
    ext x
    rw [hconst x x₀, hx₀, uniformPMF_apply]

end UniformPMF

/-! ### 2. Nonemptiness, Explicit Finset Bijection, and Two-Stage Random Sampling `PMF` -/

section TwoStageSampler

variable {κ ι : Type*} [Fintype ι]

/-- For every generating fiber `t : GenFiber hA`, the set of spanning trees on `FiberComp hA t.1`
is nonempty. -/
instance instNonemptySpanningTreeGenFiber {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : GenFiber hA) :
    Nonempty (spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1))) := by
  have h2 : 2 ≤ Fintype.card (FiberComp hA t.1) :=
    two_le_card_fiberComp_of_mem_generatingFiberFinset hA t.2
  obtain ⟨c₀⟩ : Nonempty (FiberComp hA t.1) := Fintype.card_pos_iff.mp (by omega)
  exact ⟨⟨starTree c₀, mem_spanningTreeFinset_top_starTree c₀⟩⟩

/-- The space `ComponentTreeFamily hA` of spanning-tree tuples across all generating fibers is
nonempty. -/
instance instNonemptyComponentTreeFamily {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Nonempty (ComponentTreeFamily hA) :=
  ⟨fun t ↦ (instNonemptySpanningTreeGenFiber hA t).some⟩

/-- Explicit theorem witnessing `Nonempty (ComponentTreeFamily hA)`. -/
theorem nonempty_componentTreeFamily {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Nonempty (ComponentTreeFamily hA) :=
  inferInstance

/-- For every graph `T` on `FiberComp hA t`, the space `TreeEdgeChoices (FiberCompVert hA t) T` of
edge-choice functions is nonempty since every component vertex set is nonempty. -/
instance instNonemptyTreeEdgeChoicesFiberCompVert {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : κ → ℤ) (T : SimpleGraph (FiberComp hA t)) :
    Nonempty (TreeEdgeChoices (FiberCompVert hA t) T) :=
  ⟨fun _ c ↦ (instNonemptyFiberCompVert hA t c.1).some⟩

/-- For every spanning-tree tuple `T : ComponentTreeFamily hA`, the product space of edge-choice
collections across all generating fibers is nonempty. -/
theorem nonempty_pi_treeEdgeChoices {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (T : ComponentTreeFamily hA) :
    Nonempty (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1) :=
  ⟨fun t ↦ (instNonemptyTreeEdgeChoicesFiberCompVert hA t.1 (T t).1).some⟩

/-- The full space `AllMarkovChoices hA` of tree and edge-choice tuples is nonempty. -/
instance instNonemptyAllMarkovChoices {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Nonempty (AllMarkovChoices hA) :=
  ⟨⟨(instNonemptyComponentTreeFamily hA).some, (nonempty_pi_treeEdgeChoices hA _).some⟩⟩

/-- Over any commutative ring `k`, the subtype of minimal Markov bases of `A` is nonempty. -/
instance instNonemptyMinimalMarkovBasesSubtype (k : Type*) [CommRing k]
    (A : Matrix κ ι ℤ) : Nonempty {B : Set (Sym2 (ι →₀ ℕ)) // IsMinimalMarkovBasis k A B} :=
  let ⟨B, hB⟩ := exists_isMinimalMarkovBasis k A
  ⟨⟨B, hB⟩⟩

/-- Over any nontrivial commutative ring `k`, `↥(minimalMarkovBasesFinset k hA)` is nonempty. -/
instance instNonemptyMinimalMarkovBasesFinset (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Nonempty ↥(minimalMarkovBasesFinset k hA) :=
  let ⟨B, hB⟩ := exists_isMinimalMarkovBasis k A
  ⟨⟨B, (mem_minimalMarkovBasesFinset_iff k hA).mpr hB⟩⟩

private lemma edgeChoiceToPair_val {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (t : GenFiber hA) {T : SimpleGraph (FiberComp hA t.1)} (e : T.edgeSet)
    (g : EdgeChoice (FiberCompVert hA t.1) e.1) :
    (edgeChoiceToPair hA t e g).1 =
      s((g ⟨e.1.out.1, Sym2.out_fst_mem e.1⟩).1, (g ⟨e.1.out.2, Sym2.out_snd_mem e.1⟩).1) :=
  rfl

private lemma surjective_allMarkovBasis_finset (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Function.Surjective (fun x : AllMarkovChoices hA ↦
      (⟨allMarkovBasis hA x,
        (mem_minimalMarkovBasesFinset_iff k hA).mpr (isMinimalMarkovBasis_allMarkovBasis hA x)⟩ :
        ↥(minimalMarkovBasesFinset k hA))) := by
  classical
  rintro ⟨B, hBmem⟩
  have hmin : IsMinimalMarkovBasis k A B := (mem_minimalMarkovBasesFinset_iff k hA).mp hBmem
  obtain ⟨_, htree, _⟩ := (isMinimalMarkovBasis_iff_fiber_trees hA).mp hmin
  let T : ComponentTreeFamily hA := fun t ↦
    ⟨pairCompGraph hA B t.1,
      mem_spanningTreeFinset_top_iff.mpr (htree t.1 ((mem_generatingFiberFinset_iff hA).mp t.2).1)⟩
  have hedge_wit : ∀ (t : GenFiber hA) (e : (T t).1.edgeSet),
      e.1.out.1 ≠ e.1.out.2 ∧
        ∃ u ∈ componentVertFinset hA t.1 e.1.out.1.1,
          ∃ v ∈ componentVertFinset hA t.1 e.1.out.2.1, s(u, v) ∈ B := fun t e ↦ by
    have hadj : (pairCompGraph hA B t.1).Adj e.1.out.1 e.1.out.2 := by
      rw [← (pairCompGraph hA B t.1).mem_edgeSet, Sym2.mk_fst_out_snd_out e.1]
      exact e.2
    exact (pairCompGraph_adj hA).mp hadj
  let F : ∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1 := fun t e c ↦
    if hc : c.1 = e.1.out.1 then
      ⟨(hedge_wit t e).2.choose, hc.symm ▸ (hedge_wit t e).2.choose_spec.1⟩
    else
      have hc2 : c.1 = e.1.out.2 :=
        (Sym2.mem_iff.mp ((Sym2.mk_fst_out_snd_out e.1).symm ▸ c.2)).resolve_left hc
      ⟨(hedge_wit t e).2.choose_spec.2.choose,
        hc2.symm ▸ (hedge_wit t e).2.choose_spec.2.choose_spec.1⟩
  have hsub : allMarkovBasis hA ⟨T, F⟩ ⊆ B := by
    rintro b ⟨t, e, rfl⟩
    rw [edgeChoiceToPair_val]
    have hne : e.1.out.1 ≠ e.1.out.2 := (hedge_wit t e).1
    have h1 : (F t e ⟨e.1.out.1, Sym2.out_fst_mem e.1⟩).1 = (hedge_wit t e).2.choose := by
      simp only [F, ↓reduceDIte]
    have h2 : (F t e ⟨e.1.out.2, Sym2.out_snd_mem e.1⟩).1 =
        (hedge_wit t e).2.choose_spec.2.choose := by
      simp only [F, hne.symm, ↓reduceDIte]
    rw [h1, h2]
    exact (hedge_wit t e).2.choose_spec.2.choose_spec.2
  have hMB_cand : IsMarkovBasis k A (allMarkovBasis hA ⟨T, F⟩) :=
    (isMinimalMarkovBasis_iff.mp (isMinimalMarkovBasis_allMarkovBasis (k := k) hA ⟨T, F⟩)).1
  exact ⟨⟨T, F⟩, Subtype.ext ((isMinimalMarkovBasis_iff.mp hmin).2 hMB_cand hsub).symm⟩

private instance instFiniteAllMarkovChoices {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Finite (AllMarkovChoices hA) :=
  Finite.of_equiv _
    { toFun := fun (g : ∀ t : GenFiber hA,
          Σ T : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)),
            TreeEdgeChoices (FiberCompVert hA t.1) T.1) ↦
        (⟨fun t ↦ (g t).1, fun t ↦ (g t).2⟩ : AllMarkovChoices hA)
      invFun := fun ⟨T, F⟩ t ↦ ⟨T t, F t⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Explicit bijection between `AllMarkovChoices hA` and `↥(minimalMarkovBasesFinset k hA)` sending
every choice tuple `x` directly to `allMarkovBasis hA x`. -/
@[expose] noncomputable def allMarkovFinsetEquiv (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    AllMarkovChoices hA ≃ ↥(minimalMarkovBasesFinset k hA) :=
  Equiv.ofBijective
    (fun x ↦ ⟨allMarkovBasis hA x,
      (mem_minimalMarkovBasesFinset_iff k hA).mpr (isMinimalMarkovBasis_allMarkovBasis hA x)⟩)
    (by
      let _ : Fintype (AllMarkovChoices hA) := Fintype.ofFinite (AllMarkovChoices hA)
      have hcard : Fintype.card (AllMarkovChoices hA) =
          Fintype.card ↥(minimalMarkovBasesFinset k hA) := by
        rw [← Nat.card_eq_fintype_card, Fintype.card_coe, card_minimalMarkovBasesFinset k hA,
          ← (natCard_minimalMarkovBases_eq_countMarkov k hA).2]
        exact Nat.card_congr (allMarkovEquiv k hA)
      exact (Fintype.bijective_iff_surjective_and_card _).mpr
        ⟨surjective_allMarkovBasis_finset k hA, hcard⟩)

/-- Forward evaluation of `allMarkovFinsetEquiv` yields `allMarkovBasis hA x`. -/
@[simp, grind =]
theorem allMarkovFinsetEquiv_apply_coe (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (x : AllMarkovChoices hA) :
    (allMarkovFinsetEquiv k hA x : Set (Sym2 (ι →₀ ℕ))) = allMarkovBasis hA x :=
  rfl

/-- Two-stage probability mass function on `AllMarkovChoices hA` modeling random sampling of a
spanning-tree tuple `T : ComponentTreeFamily hA` uniformly followed by a uniform collection of edge
choice functions on `T`. -/
@[expose] noncomputable def twoStageChoicesPMF {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    PMF (AllMarkovChoices hA) :=
  (uniformPMF (ComponentTreeFamily hA)).bind (fun T ↦
    have _ : Nonempty (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1) :=
      nonempty_pi_treeEdgeChoices hA T
    (uniformPMF (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1)).map
      (fun F ↦ ⟨T, F⟩))

/-- Definitional unfolding of `twoStageChoicesPMF`. -/
theorem twoStageChoicesPMF_def {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    twoStageChoicesPMF hA =
      (uniformPMF (ComponentTreeFamily hA)).bind (fun T ↦
        have _ : Nonempty (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1) :=
          nonempty_pi_treeEdgeChoices hA T
        (uniformPMF (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1)).map
          (fun F ↦ ⟨T, F⟩)) :=
  rfl

/-- Exact point-mass formula for `twoStageChoicesPMF hA` at any choice tuple `x`. -/
theorem twoStageChoicesPMF_apply {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    (x : AllMarkovChoices hA) :
    twoStageChoicesPMF hA x =
      ((Nat.card (ComponentTreeFamily hA) : ℝ≥0∞) *
        (Nat.card (∀ t : GenFiber hA,
          TreeEdgeChoices (FiberCompVert hA t.1) (x.1 t).1) : ℝ≥0∞))⁻¹ := by
  classical
  rcases x with ⟨T₀, F₀⟩
  rw [twoStageChoicesPMF_def, PMF.bind_apply, tsum_eq_single T₀]
  · have _ : Nonempty (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T₀ t).1) :=
      nonempty_pi_treeEdgeChoices hA T₀
    rw [uniformPMF_apply, PMF.map_apply, tsum_eq_single F₀]
    · simp only [↓reduceIte, uniformPMF_apply]
      rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
    · intro F hF
      have hne : (⟨T₀, F₀⟩ : AllMarkovChoices hA) ≠ ⟨T₀, F⟩ := fun h ↦
        hF (eq_of_heq (Sigma.mk.inj h).2).symm
      simp [hne]
  · intro T hT
    have _ : Nonempty (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T t).1) :=
      nonempty_pi_treeEdgeChoices hA T
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ ?_
    convert tsum_zero with F
    have hne : (⟨T₀, F₀⟩ : AllMarkovChoices hA) ≠ ⟨T, F⟩ := fun h ↦
      hT (Sigma.mk.inj h).1.symm
    simp [hne]

/-- `Fintype.card` version of `twoStageChoicesPMF_apply` when `DecidableEq (GenFiber hA)` is
available (such as whenever the row index type is finite with decidable equality). -/
theorem twoStageChoicesPMF_apply_fintype {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A)
    [DecidableEq (GenFiber hA)] (x : AllMarkovChoices hA) :
    twoStageChoicesPMF hA x =
      ((Fintype.card (ComponentTreeFamily hA) : ℝ≥0∞) *
        (Fintype.card (∀ t : GenFiber hA,
          TreeEdgeChoices (FiberCompVert hA t.1) (x.1 t).1) : ℝ≥0∞))⁻¹ := by
  rw [twoStageChoicesPMF_apply, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Two-stage random minimal Markov basis probability mass function on
`↥(minimalMarkovBasesFinset k hA)`, obtained by pushing `twoStageChoicesPMF hA` forward along the
bijection `allMarkovFinsetEquiv k hA`. -/
@[expose] noncomputable def twoStageRandomMarkovPMF (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : PMF ↥(minimalMarkovBasesFinset k hA) :=
  (twoStageChoicesPMF hA).map (allMarkovFinsetEquiv k hA)

/-- Definitional unfolding of `twoStageRandomMarkovPMF`. -/
theorem twoStageRandomMarkovPMF_def (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    twoStageRandomMarkovPMF k hA = (twoStageChoicesPMF hA).map (allMarkovFinsetEquiv k hA) :=
  rfl

/-- Evaluating `twoStageRandomMarkovPMF k hA` at `allMarkovFinsetEquiv k hA x` recovers
`twoStageChoicesPMF hA x`. -/
@[simp]
theorem twoStageRandomMarkovPMF_apply_equiv (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (x : AllMarkovChoices hA) :
    twoStageRandomMarkovPMF k hA (allMarkovFinsetEquiv k hA x) = twoStageChoicesPMF hA x :=
  pmf_map_equiv_apply_self (twoStageChoicesPMF hA) (allMarkovFinsetEquiv k hA) x

/-- Point-mass evaluation of `twoStageRandomMarkovPMF k hA` via `(allMarkovFinsetEquiv k hA).symm`.
-/
theorem twoStageRandomMarkovPMF_apply (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (B : ↥(minimalMarkovBasesFinset k hA)) :
    twoStageRandomMarkovPMF k hA B = twoStageChoicesPMF hA ((allMarkovFinsetEquiv k hA).symm B) :=
  pmf_map_equiv_apply (twoStageChoicesPMF hA) (allMarkovFinsetEquiv k hA) B

end TwoStageSampler

/-! ### 3. Sharp Uniformity Characterization for `twoStageRandomMarkovPMF` -/

section UniformityCharacterization

variable {κ ι : Type*} [Fintype ι]

/-- **Sharp uniformity characterization for `twoStageRandomMarkovPMF`**: over any nontrivial
commutative ring `k`, the two-stage sampler `twoStageRandomMarkovPMF k hA` produces the uniform
distribution on `↥(minimalMarkovBasesFinset k hA)` if and only if for every generating fiber
`t ∈ generatingFiberFinset hA`, either `fiberGraph A t` has at most two connected components or all
connected components of `fiberGraph A t` have equal vertex cardinality. -/
theorem twoStageRandomMarkovPMF_eq_uniform_iff (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    twoStageRandomMarkovPMF k hA = uniformPMF ↥(minimalMarkovBasesFinset k hA) ↔
      ∀ t ∈ generatingFiberFinset hA,
        Fintype.card (FiberComp hA t) ≤ 2 ∨
          ∀ c₁ c₂ : FiberComp hA t,
            (componentVertFinset hA t c₁.1).card = (componentVertFinset hA t c₂.1).card := by
  classical
  rw [eq_uniformPMF_iff_const]
  have hequiv_const :
      (∀ B₁ B₂ : ↥(minimalMarkovBasesFinset k hA),
        twoStageRandomMarkovPMF k hA B₁ = twoStageRandomMarkovPMF k hA B₂) ↔
      (∀ x y : AllMarkovChoices hA, twoStageChoicesPMF hA x = twoStageChoicesPMF hA y) :=
    ⟨fun h x y ↦ by
      simpa [twoStageRandomMarkovPMF_apply_equiv] using
        h (allMarkovFinsetEquiv k hA x) (allMarkovFinsetEquiv k hA y),
     fun h B₁ B₂ ↦ by
      rw [twoStageRandomMarkovPMF_apply, twoStageRandomMarkovPMF_apply]
      exact h _ _⟩
  rw [hequiv_const]
  have htree_pos : 0 < Nat.card (ComponentTreeFamily hA) := Nat.card_pos
  have hcard_iff :
      (∀ x y : AllMarkovChoices hA, twoStageChoicesPMF hA x = twoStageChoicesPMF hA y) ↔
      (∀ T₁ T₂ : ComponentTreeFamily hA,
        Nat.card (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T₁ t).1) =
          Nat.card (∀ t : GenFiber hA, TreeEdgeChoices (FiberCompVert hA t.1) (T₂ t).1)) := by
    constructor
    · intro h T₁ T₂
      have heq := h ⟨T₁, (nonempty_pi_treeEdgeChoices hA T₁).some⟩
        ⟨T₂, (nonempty_pi_treeEdgeChoices hA T₂).some⟩
      rw [twoStageChoicesPMF_apply, twoStageChoicesPMF_apply, inv_inj,
        ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at heq
      exact Nat.eq_of_mul_eq_mul_left htree_pos heq
    · intro h x y
      rw [twoStageChoicesPMF_apply, twoStageChoicesPMF_apply, h x.1 y.1]
  rw [hcard_iff]
  constructor
  · intro hprod t₀ ht₀
    let g₀ : GenFiber hA := ⟨t₀, ht₀⟩
    have hconst_t₀ :
        ∀ G₁ ∈ spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀)),
          ∀ G₂ ∈ spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t₀)),
            Nat.card (TreeEdgeChoices (FiberCompVert hA t₀) G₁) =
              Nat.card (TreeEdgeChoices (FiberCompVert hA t₀) G₂) := by
      intro G₁ hG₁ G₂ hG₂
      let T_base : ComponentTreeFamily hA := (instNonemptyComponentTreeFamily hA).some
      let T₁ : ComponentTreeFamily hA := Function.update T_base g₀ ⟨G₁, hG₁⟩
      let T₂ : ComponentTreeFamily hA := Function.update T_base g₀ ⟨G₂, hG₂⟩
      have heq := hprod T₁ T₂
      rw [Nat.card_pi, Nat.card_pi,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ g₀)] at heq
      have hT₁_self : (T₁ g₀).1 = G₁ := by simp [T₁]
      have hT₂_self : (T₂ g₀).1 = G₂ := by simp [T₂]
      have herase :
          ∏ s ∈ Finset.univ.erase g₀,
            Nat.card (TreeEdgeChoices (FiberCompVert hA s.1) (T₁ s).1) =
          ∏ s ∈ Finset.univ.erase g₀,
            Nat.card (TreeEdgeChoices (FiberCompVert hA s.1) (T₂ s).1) :=
        Finset.prod_congr rfl fun s hs ↦ by simp [T₁, T₂, Finset.ne_of_mem_erase hs]
      rw [hT₁_self, hT₂_self, herase] at heq
      exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ ↦ Nat.card_pos) heq
    rcases (natCard_treeEdgeChoices_eq_const_iff (FiberCompVert hA t₀)).mp hconst_t₀ with hle | heq
    · exact Or.inl hle
    · exact Or.inr fun c₁ c₂ ↦ by simpa only [Fintype.card_coe] using heq c₁ c₂
  · intro hcond T₁ T₂
    rw [Nat.card_pi, Nat.card_pi]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have ht_cond : Fintype.card (FiberComp hA t.1) ≤ 2 ∨
        ∀ c₁ c₂ : FiberComp hA t.1,
          Fintype.card (FiberCompVert hA t.1 c₁) = Fintype.card (FiberCompVert hA t.1 c₂) := by
      rcases hcond t.1 t.2 with hle | heq
      · exact Or.inl hle
      · exact Or.inr fun c₁ c₂ ↦ by simpa only [Fintype.card_coe] using heq c₁ c₂
    exact (natCard_treeEdgeChoices_eq_const_iff (FiberCompVert hA t.1)).mpr ht_cond
      (T₁ t).1 (T₁ t).2 (T₂ t).1 (T₂ t).2

/-- Equivalent implication-form formulation of `twoStageRandomMarkovPMF_eq_uniform_iff` for
generating fibers with at least three connected components. -/
theorem twoStageRandomMarkovPMF_eq_uniform_iff_three_le (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    twoStageRandomMarkovPMF k hA = uniformPMF ↥(minimalMarkovBasesFinset k hA) ↔
      ∀ t ∈ generatingFiberFinset hA,
        3 ≤ Fintype.card (FiberComp hA t) →
          ∀ c₁ c₂ : FiberComp hA t,
            (componentVertFinset hA t c₁.1).card = (componentVertFinset hA t c₂.1).card := by
  rw [twoStageRandomMarkovPMF_eq_uniform_iff]
  refine forall₂_congr fun t _ ↦ ⟨fun h h3 ↦ h.resolve_left (by omega), fun himp ↦ ?_⟩
  by_cases hle : Fintype.card (FiberComp hA t) ≤ 2
  · exact Or.inl hle
  · exact Or.inr (himp (by omega))

/-- Pointwise-constancy characterization of `twoStageRandomMarkovPMF k hA`, independent of any
auxiliary uniform-law definition. -/
theorem twoStageRandomMarkovPMF_const_iff (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    (∀ B₁ B₂ : ↥(minimalMarkovBasesFinset k hA),
      twoStageRandomMarkovPMF k hA B₁ = twoStageRandomMarkovPMF k hA B₂) ↔
      ∀ t ∈ generatingFiberFinset hA,
        Fintype.card (FiberComp hA t) ≤ 2 ∨
          ∀ c₁ c₂ : FiberComp hA t,
            (componentVertFinset hA t c₁.1).card = (componentVertFinset hA t c₂.1).card := by
  rw [← eq_uniformPMF_iff_const, twoStageRandomMarkovPMF_eq_uniform_iff]

end UniformityCharacterization

/-! ### 4. Concrete `1 × 4` Counterexample Configuration Matrix `A = (2 3 4 6)` -/

section Counterexample2346

/-- Concrete `1 × 4` configuration matrix `A = (2 3 4 6)` witnessing non-uniformity of the
two-stage `randomMarkov` procedure on unequal connected-component sizes with `n_t = 3`. -/
@[expose] def counterexample2346Matrix : Matrix (Fin 1) (Fin 4) ℤ :=
  Matrix.of fun _ ↦ ![2, 3, 4, 6]

/-- Definitional unfolding of `counterexample2346Matrix`. -/
theorem counterexample2346Matrix_def : counterexample2346Matrix = Matrix.of fun _ ↦ ![2, 3, 4, 6] :=
  rfl

/-- Entry evaluation of `counterexample2346Matrix`. -/
@[simp, grind =]
theorem counterexample2346Matrix_apply (i : Fin 1) (j : Fin 4) :
    counterexample2346Matrix i j = (![2, 3, 4, 6] : Fin 4 → ℤ) j :=
  rfl

/-- `counterexample2346Matrix` is a configuration matrix since all four column entries `2, 3, 4, 6`
are strictly positive. -/
theorem isConfigMatrix_counterexample2346Matrix : IsConfigMatrix counterexample2346Matrix := by
  rw [isConfigMatrix_def]
  intro u hu
  have h0 : counterexample2346Matrix.mulVec (fun j ↦ (u j : ℤ)) 0 = 0 := congr_fun hu 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
  change 2 * (u 0 : ℤ) + 3 * (u 1 : ℤ) + 4 * (u 2 : ℤ) + 6 * (u 3 : ℤ) = 0 at h0
  have hz : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 := by omega
  ext j; fin_cases j <;> simp [hz.1, hz.2.1, hz.2.2.1, hz.2.2.2]

/-- Construct an exponent vector in `Fin 4 →₀ ℕ` from its four coordinate values. -/
@[expose] noncomputable def counterexample2346Exp (a b c d : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d

/-- Definitional unfolding of `counterexample2346Exp`. -/
theorem counterexample2346Exp_def (a b c d : ℕ) :
    counterexample2346Exp a b c d =
      Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c + Finsupp.single 3 d := rfl

@[simp] private lemma counterexample2346Exp_zero (a b c d : ℕ) :
    counterexample2346Exp a b c d 0 = a := by simp [counterexample2346Exp_def]
@[simp] private lemma counterexample2346Exp_one (a b c d : ℕ) :
    counterexample2346Exp a b c d 1 = b := by simp [counterexample2346Exp_def]
@[simp] private lemma counterexample2346Exp_two (a b c d : ℕ) :
    counterexample2346Exp a b c d 2 = c := by simp [counterexample2346Exp_def]
@[simp] private lemma counterexample2346Exp_three (a b c d : ℕ) :
    counterexample2346Exp a b c d 3 = d := by simp [counterexample2346Exp_def]

private lemma ext_fin4_finsupp {u v : Fin 4 →₀ ℕ} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩,
   fun ⟨h0, h1, h2, h3⟩ ↦ Finsupp.ext fun j ↦ by fin_cases j <;> assumption⟩

private lemma eq_counterexample2346Exp (u : Fin 4 →₀ ℕ) :
    u = counterexample2346Exp (u 0) (u 1) (u 2) (u 3) := by rw [ext_fin4_finsupp]; simp

private lemma configMul_counterexample2346_iff (u : Fin 4 →₀ ℕ) (t : Fin 1 → ℤ) :
    configMul counterexample2346Matrix u = t ↔
      2 * (u 0 : ℤ) + 3 * (u 1 : ℤ) + 4 * (u 2 : ℤ) + 6 * (u 3 : ℤ) = t 0 := by
  rw [configMul_def]
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · have h0 := congr_fun h 0; rwa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0
  · ext i; rwa [Fin.eq_zero i, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The `A`-degree vector `t₄ = (4) : Fin 1 → ℤ` of `counterexample2346Matrix`. -/
@[expose] def counterexample2346Deg4 : Fin 1 → ℤ := fun _ ↦ 4

/-- Definitional unfolding of `counterexample2346Deg4`. -/
theorem counterexample2346Deg4_def : counterexample2346Deg4 = fun _ ↦ 4 := rfl

/-- Evaluation of `counterexample2346Deg4`. -/
@[simp] theorem counterexample2346Deg4_apply (i : Fin 1) : counterexample2346Deg4 i = 4 := rfl

/-- The `A`-degree vector `t₆ = (6) : Fin 1 → ℤ` of `counterexample2346Matrix`. -/
@[expose] def counterexample2346Deg6 : Fin 1 → ℤ := fun _ ↦ 6

/-- Definitional unfolding of `counterexample2346Deg6`. -/
theorem counterexample2346Deg6_def : counterexample2346Deg6 = fun _ ↦ 6 := rfl

/-- Evaluation of `counterexample2346Deg6`. -/
@[simp] theorem counterexample2346Deg6_apply (i : Fin 1) : counterexample2346Deg6 i = 6 := rfl

private lemma counterexample2346Deg4_ne_deg6 :
    counterexample2346Deg4 ≠ counterexample2346Deg6 := fun h ↦ by
  have h0 := congr_fun h 0; simp at h0

/-- Exact enumeration of the `t₄ = (4)` fiber of `counterexample2346Matrix`: it consists of
`(2, 0, 0, 0)` and `(0, 0, 1, 0)`. -/
theorem fiberFinset_counterexample2346_deg4 :
    fiberFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg4 =
      {counterexample2346Exp 2 0 0 0, counterexample2346Exp 0 0 1 0} := by
  ext u
  rw [mem_fiberFinset_iff, configMul_counterexample2346_iff, counterexample2346Deg4_apply,
    Finset.mem_insert, Finset.mem_singleton, ext_fin4_finsupp, ext_fin4_finsupp]
  simp only [counterexample2346Exp_zero, counterexample2346Exp_one,
    counterexample2346Exp_two, counterexample2346Exp_three]; omega

/-- Exact enumeration of the `t₆ = (6)` fiber of `counterexample2346Matrix`: it consists of the
four exponent vectors `(0, 0, 0, 1)`, `(0, 2, 0, 0)`, `(1, 0, 1, 0)`, and `(3, 0, 0, 0)`. -/
theorem fiberFinset_counterexample2346_deg6 :
    fiberFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 =
      {counterexample2346Exp 0 0 0 1, counterexample2346Exp 0 2 0 0,
       counterexample2346Exp 1 0 1 0, counterexample2346Exp 3 0 0 0} := by
  ext u
  rw [mem_fiberFinset_iff, configMul_counterexample2346_iff, counterexample2346Deg6_apply,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    ext_fin4_finsupp, ext_fin4_finsupp, ext_fin4_finsupp, ext_fin4_finsupp]
  simp only [counterexample2346Exp_zero, counterexample2346Exp_one,
    counterexample2346Exp_two, counterexample2346Exp_three]; omega

private lemma connectedComponentMk_eq_iff_of_isolated {V : Type*} {G : SimpleGraph V} {u : V}
    (hiso : ∀ w : V, ¬ G.Adj u w) (v : V) :
    G.connectedComponentMk v = G.connectedComponentMk u ↔ v = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨W⟩ := SimpleGraph.ConnectedComponent.exact h.symm
  cases W with
  | nil => rfl
  | @cons _ w _ hadj _ => exact (hiso w hadj).elim

private lemma componentVertFinset_eq_singleton_of_isolated {κ' ι' : Type*} [Fintype ι']
    {A : Matrix κ' ι' ℤ} (hA : IsConfigMatrix A) {t : κ' → ℤ}
    (u : fiberSet A t) (hiso : ∀ w : fiberSet A t, ¬ (fiberGraph A t).Adj u w) :
    componentVertFinset hA t ((fiberGraph A t).connectedComponentMk u) = {u.1} := by
  ext v; rw [mem_componentVertFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hv, hcc⟩ ↦
    congrArg Subtype.val ((connectedComponentMk_eq_iff_of_isolated hiso ⟨v, hv⟩).mp hcc),
    fun h ↦ h ▸ ⟨u.2, rfl⟩⟩

private lemma mem_fiberSet_2346 {a b c d : ℕ} {t : Fin 1 → ℤ}
    (h : 2 * (a : ℤ) + 3 * (b : ℤ) + 4 * (c : ℤ) + 6 * (d : ℤ) = t 0) :
    counterexample2346Exp a b c d ∈ fiberSet counterexample2346Matrix t := by
  rw [mem_fiberSet_iff, configMul_counterexample2346_iff]; simpa using h

private noncomputable def mkComp2346 {t : Fin 1 → ℤ} (u : Fin 4 →₀ ℕ)
    (hu : u ∈ fiberSet counterexample2346Matrix t) :
    FiberComp isConfigMatrix_counterexample2346Matrix t :=
  ⟨(fiberGraph counterexample2346Matrix t).connectedComponentMk ⟨u, hu⟩, mem_componentFinset _ _ _⟩

private noncomputable def comp4_2000 :=
  mkComp2346 (counterexample2346Exp 2 0 0 0) (mem_fiberSet_2346 (t := counterexample2346Deg4) rfl)
private noncomputable def comp4_0010 :=
  mkComp2346 (counterexample2346Exp 0 0 1 0) (mem_fiberSet_2346 (t := counterexample2346Deg4) rfl)
private noncomputable def comp6_0001 :=
  mkComp2346 (counterexample2346Exp 0 0 0 1) (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl)
private noncomputable def comp6_0200 :=
  mkComp2346 (counterexample2346Exp 0 2 0 0) (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl)
private noncomputable def comp6_pair :=
  mkComp2346 (counterexample2346Exp 3 0 0 0) (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl)

private lemma componentVertFinset_isolated_of_finset {t : Fin 1 → ℤ} {u : Fin 4 →₀ ℕ}
    (hu : u ∈ fiberSet counterexample2346Matrix t)
    (hno : ∀ w ∈ fiberFinset isConfigMatrix_counterexample2346Matrix t,
      w ≠ u → ∀ j : Fin 4, ¬ (0 < u j ∧ 0 < w j)) :
    componentVertFinset isConfigMatrix_counterexample2346Matrix t (mkComp2346 u hu).1 = {u} := by
  refine componentVertFinset_eq_singleton_of_isolated _ ⟨u, hu⟩ fun ⟨w, hw⟩ hadj ↦ ?_
  obtain ⟨hne, j, hj1, hj2⟩ := fiberGraph_adj.mp hadj
  exact hno w ((mem_fiberFinset_iff _).mpr (mem_fiberSet_iff.mp hw))
    (fun h ↦ hne (Subtype.ext h.symm)) j ⟨hj1, hj2⟩

private lemma componentVertFinset_comp4_2000 :
    componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg4
      comp4_2000.1 = {counterexample2346Exp 2 0 0 0} := by
  refine componentVertFinset_isolated_of_finset _ fun w hw hne j ↦ ?_
  rw [fiberFinset_counterexample2346_deg4, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> first | exact (hne rfl).elim | (fin_cases j <;> simp)

private lemma componentVertFinset_comp4_0010 :
    componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg4
      comp4_0010.1 = {counterexample2346Exp 0 0 1 0} := by
  refine componentVertFinset_isolated_of_finset _ fun w hw hne j ↦ ?_
  rw [fiberFinset_counterexample2346_deg4, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> first | exact (hne rfl).elim | (fin_cases j <;> simp)

private lemma comp_ne_of_mem_notMem {t : Fin 1 → ℤ}
    {c₁ c₂ : FiberComp isConfigMatrix_counterexample2346Matrix t} (u : Fin 4 →₀ ℕ)
    (h1 : u ∈ componentVertFinset isConfigMatrix_counterexample2346Matrix t c₁.1)
    (h2 : u ∉ componentVertFinset isConfigMatrix_counterexample2346Matrix t c₂.1) :
    c₁ ≠ c₂ := fun h ↦ h2 (congrArg Subtype.val h ▸ h1)

private lemma comp4_2000_ne_comp4_0010 : comp4_2000 ≠ comp4_0010 :=
  comp_ne_of_mem_notMem (counterexample2346Exp 2 0 0 0)
    (by rw [componentVertFinset_comp4_2000]; simp)
    (by rw [componentVertFinset_comp4_0010, Finset.mem_singleton, ext_fin4_finsupp]; simp)

private lemma fiberComp_deg4_exhaustive (c :
    FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg4) :
    c = comp4_2000 ∨ c = comp4_0010 := by
  obtain ⟨u, hu⟩ := nonempty_componentVertFinset isConfigMatrix_counterexample2346Matrix
    counterexample2346Deg4 c.1
  obtain ⟨hu_set, hc_eq⟩ := (mem_componentVertFinset_iff _ _ _ _).mp hu
  have hu_fin := (mem_fiberFinset_iff isConfigMatrix_counterexample2346Matrix).mpr
    (mem_fiberSet_iff.mp hu_set)
  rw [fiberFinset_counterexample2346_deg4, Finset.mem_insert, Finset.mem_singleton] at hu_fin
  rcases hu_fin with rfl | rfl
  · exact Or.inl (Subtype.ext hc_eq.symm)
  · exact Or.inr (Subtype.ext hc_eq.symm)

private noncomputable def equivFiberCompDeg4 :
    FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg4 ≃ Fin 2 where
  toFun c := by classical exact if c = comp4_2000 then 0 else 1
  invFun := ![comp4_2000, comp4_0010]
  left_inv c := by
    classical
    rcases fiberComp_deg4_exhaustive c with rfl | rfl <;> simp [comp4_2000_ne_comp4_0010.symm]
  right_inv i := by classical fin_cases i <;> simp [comp4_2000_ne_comp4_0010.symm]

/-- The `t₄ = (4)` fiber graph of `counterexample2346Matrix` has exactly `2` connected components.
-/
theorem card_fiberComp_counterexample2346_deg4 :
    Fintype.card
      (FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg4) = 2 := by
  rw [Fintype.card_congr equivFiberCompDeg4, Fintype.card_fin]

private lemma componentVertFinset_comp6_0001 :
    componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6
      comp6_0001.1 = {counterexample2346Exp 0 0 0 1} := by
  refine componentVertFinset_isolated_of_finset _ fun w hw hne j ↦ ?_
  rw [fiberFinset_counterexample2346_deg6] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | (fin_cases j <;> simp)

private lemma componentVertFinset_comp6_0200 :
    componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6
      comp6_0200.1 = {counterexample2346Exp 0 2 0 0} := by
  refine componentVertFinset_isolated_of_finset _ fun w hw hne j ↦ ?_
  rw [fiberFinset_counterexample2346_deg6] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | (fin_cases j <;> simp)

private lemma connectedComponentMk_deg6_1010_eq_pair :
    (fiberGraph counterexample2346Matrix counterexample2346Deg6).connectedComponentMk
      ⟨counterexample2346Exp 1 0 1 0, mem_fiberSet_2346 rfl⟩ = comp6_pair.1 := by
  apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
  refine fiberGraph_adj.mpr ⟨fun h ↦ ?_, 0, by simp, by simp⟩
  have h0 := congrArg (fun x : fiberSet _ _ ↦ x.1 0) h; simp at h0

private lemma componentVertFinset_comp6_pair :
    componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6
      comp6_pair.1 = {counterexample2346Exp 1 0 1 0, counterexample2346Exp 3 0 0 0} := by
  have h3000 : counterexample2346Exp 3 0 0 0 ∈
      componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6
        comp6_pair.1 := (mem_componentVertFinset_iff _ _ _ _).mpr ⟨mem_fiberSet_2346 rfl, rfl⟩
  have h1010 : counterexample2346Exp 1 0 1 0 ∈
      componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6
        comp6_pair.1 := (mem_componentVertFinset_iff _ _ _ _).mpr
      ⟨mem_fiberSet_2346 rfl, connectedComponentMk_deg6_1010_eq_pair⟩
  ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hu ↦ ?_, fun h ↦ h.elim (· ▸ h1010) (· ▸ h3000)⟩
  obtain ⟨hu_set, hc_eq⟩ := (mem_componentVertFinset_iff _ _ _ _).mp hu
  have hu_fin := (mem_fiberFinset_iff isConfigMatrix_counterexample2346Matrix).mpr
    (mem_fiberSet_iff.mp hu_set)
  rw [fiberFinset_counterexample2346_deg6] at hu_fin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_fin
  rcases hu_fin with rfl | rfl | rfl | rfl
  · exfalso
    have hm : counterexample2346Exp 3 0 0 0 ∈ componentVertFinset
        isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 comp6_0001.1 := by
      change _ ∈ componentVertFinset _ _ ((fiberGraph _ _).connectedComponentMk _); rwa [hc_eq]
    rw [componentVertFinset_comp6_0001, Finset.mem_singleton, ext_fin4_finsupp] at hm; simp at hm
  · exfalso
    have hm : counterexample2346Exp 3 0 0 0 ∈ componentVertFinset
        isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 comp6_0200.1 := by
      change _ ∈ componentVertFinset _ _ ((fiberGraph _ _).connectedComponentMk _); rwa [hc_eq]
    rw [componentVertFinset_comp6_0200, Finset.mem_singleton, ext_fin4_finsupp] at hm; simp at hm
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma card_componentVertFinset_comp6_pair :
    (componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6
      comp6_pair.1).card = 2 := by
  rw [componentVertFinset_comp6_pair, Finset.card_pair (by rw [ne_eq, ext_fin4_finsupp]; simp)]

private lemma comp6_0001_ne_comp6_0200 : comp6_0001 ≠ comp6_0200 :=
  comp_ne_of_mem_notMem (counterexample2346Exp 0 0 0 1)
    (by rw [componentVertFinset_comp6_0001]; simp)
    (by rw [componentVertFinset_comp6_0200, Finset.mem_singleton, ext_fin4_finsupp]; simp)

private lemma comp6_0001_ne_comp6_pair : comp6_0001 ≠ comp6_pair :=
  comp_ne_of_mem_notMem (counterexample2346Exp 0 0 0 1)
    (by rw [componentVertFinset_comp6_0001]; simp)
    (by rw [componentVertFinset_comp6_pair, Finset.mem_insert, Finset.mem_singleton,
      ext_fin4_finsupp, ext_fin4_finsupp]; simp)

private lemma comp6_0200_ne_comp6_pair : comp6_0200 ≠ comp6_pair :=
  comp_ne_of_mem_notMem (counterexample2346Exp 0 2 0 0)
    (by rw [componentVertFinset_comp6_0200]; simp)
    (by rw [componentVertFinset_comp6_pair, Finset.mem_insert, Finset.mem_singleton,
      ext_fin4_finsupp, ext_fin4_finsupp]; simp)

private lemma fiberComp_deg6_exhaustive (c :
    FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg6) :
    c = comp6_0001 ∨ c = comp6_0200 ∨ c = comp6_pair := by
  obtain ⟨u, hu⟩ := nonempty_componentVertFinset isConfigMatrix_counterexample2346Matrix
    counterexample2346Deg6 c.1
  obtain ⟨hu_set, hc_eq⟩ := (mem_componentVertFinset_iff _ _ _ _).mp hu
  have hu_fin := (mem_fiberFinset_iff isConfigMatrix_counterexample2346Matrix).mpr
    (mem_fiberSet_iff.mp hu_set)
  rw [fiberFinset_counterexample2346_deg6] at hu_fin
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_fin
  rcases hu_fin with rfl | rfl | rfl | rfl
  · exact Or.inl (Subtype.ext hc_eq.symm)
  · exact Or.inr (Or.inl (Subtype.ext hc_eq.symm))
  · exact Or.inr (Or.inr (Subtype.ext (hc_eq.symm.trans connectedComponentMk_deg6_1010_eq_pair)))
  · exact Or.inr (Or.inr (Subtype.ext hc_eq.symm))

private noncomputable def equivFiberCompDeg6 :
    FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 ≃ Fin 3 where
  toFun c := by classical exact if c = comp6_0001 then 0 else if c = comp6_0200 then 1 else 2
  invFun := ![comp6_0001, comp6_0200, comp6_pair]
  left_inv c := by
    classical
    rcases fiberComp_deg6_exhaustive c with rfl | rfl | rfl <;>
      simp [comp6_0001_ne_comp6_0200.symm, comp6_0001_ne_comp6_pair.symm,
        comp6_0200_ne_comp6_pair.symm]
  right_inv i := by
    classical
    fin_cases i <;>
      simp [comp6_0001_ne_comp6_0200.symm, comp6_0001_ne_comp6_pair.symm,
        comp6_0200_ne_comp6_pair.symm]

/-- The `t₆ = (6)` fiber graph of `counterexample2346Matrix` has `3` connected components (of sizes
`1`, `1`, and `2`). -/
theorem card_fiberComp_counterexample2346_deg6 :
    Fintype.card
      (FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg6) = 3 := by
  rw [Fintype.card_congr equivFiberCompDeg6, Fintype.card_fin]

private lemma card_componentVertFinset_deg4_eq (c :
    FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg4) :
    (componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg4 c.1).card =
      (![1, 1] : Fin 2 → ℕ) (equivFiberCompDeg4 c) := by
  rcases fiberComp_deg4_exhaustive c with rfl | rfl
  · rw [componentVertFinset_comp4_2000, Finset.card_singleton]; simp [equivFiberCompDeg4]
  · rw [componentVertFinset_comp4_0010, Finset.card_singleton]
    simp [equivFiberCompDeg4, comp4_2000_ne_comp4_0010.symm]

private lemma card_componentVertFinset_deg6_eq (c :
    FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg6) :
    (componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 c.1).card =
      (![1, 1, 2] : Fin 3 → ℕ) (equivFiberCompDeg6 c) := by
  rcases fiberComp_deg6_exhaustive c with rfl | rfl | rfl
  · rw [componentVertFinset_comp6_0001, Finset.card_singleton]; simp [equivFiberCompDeg6]
  · rw [componentVertFinset_comp6_0200, Finset.card_singleton]
    simp [equivFiberCompDeg6, comp6_0001_ne_comp6_0200.symm]
  · rw [card_componentVertFinset_comp6_pair]
    simp [equivFiberCompDeg6, comp6_0001_ne_comp6_pair.symm, comp6_0200_ne_comp6_pair.symm]

private lemma deg4_mem_generatingFiberFinset :
    counterexample2346Deg4 ∈ generatingFiberFinset isConfigMatrix_counterexample2346Matrix := by
  rw [← Finset.mem_coe, coe_generatingFiberFinset_eq_generatingFibers (k := ℤ),
    mem_generatingFibers_iff_two_le_card_fiberComp isConfigMatrix_counterexample2346Matrix]
  exact ⟨mem_affineSemigroup_iff.mpr
    ⟨_, mem_fiberSet_iff.mp (mem_fiberSet_2346 (a := 2) (b := 0) (c := 0) (d := 0) rfl)⟩,
    by rw [card_fiberComp_counterexample2346_deg4]⟩

private lemma deg6_mem_generatingFiberFinset :
    counterexample2346Deg6 ∈ generatingFiberFinset isConfigMatrix_counterexample2346Matrix := by
  rw [← Finset.mem_coe, coe_generatingFiberFinset_eq_generatingFibers (k := ℤ),
    mem_generatingFibers_iff_two_le_card_fiberComp isConfigMatrix_counterexample2346Matrix]
  exact ⟨mem_affineSemigroup_iff.mpr
    ⟨_, mem_fiberSet_iff.mp (mem_fiberSet_2346 (a := 0) (b := 0) (c := 0) (d := 1) rfl)⟩,
    by rw [card_fiberComp_counterexample2346_deg6]; omega⟩

/-- **Non-uniformity of the two-stage `randomMarkov` sampler on `A = (2 3 4 6)`**: over every
nontrivial commutative ring `k`, `twoStageRandomMarkovPMF k isConfigMatrix_counterexample2346Matrix`
is strictly non-uniform on `↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix)`.
-/
theorem twoStageRandomMarkovPMF_counterexample2346_ne_uniform
    (k : Type*) [CommRing k] [Nontrivial k] :
    twoStageRandomMarkovPMF k isConfigMatrix_counterexample2346Matrix ≠
      uniformPMF ↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix) := by
  rw [ne_eq, twoStageRandomMarkovPMF_eq_uniform_iff_three_le]
  intro hall
  have h := hall counterexample2346Deg6 deg6_mem_generatingFiberFinset
    (by rw [card_fiberComp_counterexample2346_deg6]) comp6_0001 comp6_pair
  rw [componentVertFinset_comp6_0001, Finset.card_singleton,
    card_componentVertFinset_comp6_pair] at h; omega

/-- Explicit 3-binomial set `{x₀² - x₂, x₀³ - x₃, x₁² - x₃}` corresponding to the star tree on
`t₆` centered at the singleton component `{(0, 0, 0, 1)}`. -/
@[expose] noncomputable def counterexample2346BasisStar1Set : Set (Sym2 (Fin 4 →₀ ℕ)) :=
  {s(counterexample2346Exp 2 0 0 0, counterexample2346Exp 0 0 1 0),
   s(counterexample2346Exp 3 0 0 0, counterexample2346Exp 0 0 0 1),
   s(counterexample2346Exp 0 2 0 0, counterexample2346Exp 0 0 0 1)}

/-- Definitional unfolding of `counterexample2346BasisStar1Set`. -/
theorem counterexample2346BasisStar1Set_def :
    counterexample2346BasisStar1Set =
      {s(counterexample2346Exp 2 0 0 0, counterexample2346Exp 0 0 1 0),
       s(counterexample2346Exp 3 0 0 0, counterexample2346Exp 0 0 0 1),
       s(counterexample2346Exp 0 2 0 0, counterexample2346Exp 0 0 0 1)} := rfl

/-- Explicit 3-binomial set `{x₀² - x₂, x₀³ - x₃, x₀³ - x₁²}` corresponding to the star tree on
`t₆` centered at the 2-element component `{(1, 0, 1, 0), (3, 0, 0, 0)}`. -/
@[expose] noncomputable def counterexample2346BasisStar2Set : Set (Sym2 (Fin 4 →₀ ℕ)) :=
  {s(counterexample2346Exp 2 0 0 0, counterexample2346Exp 0 0 1 0),
   s(counterexample2346Exp 3 0 0 0, counterexample2346Exp 0 0 0 1),
   s(counterexample2346Exp 3 0 0 0, counterexample2346Exp 0 2 0 0)}

/-- Definitional unfolding of `counterexample2346BasisStar2Set`. -/
theorem counterexample2346BasisStar2Set_def :
    counterexample2346BasisStar2Set =
      {s(counterexample2346Exp 2 0 0 0, counterexample2346Exp 0 0 1 0),
       s(counterexample2346Exp 3 0 0 0, counterexample2346Exp 0 0 0 1),
       s(counterexample2346Exp 3 0 0 0, counterexample2346Exp 0 2 0 0)} := rfl

private lemma monomial_eq_prod_X_fin4 (u : Fin 4 →₀ ℕ) :
    MvPolynomial.monomial u (1 : ℤ) =
      MvPolynomial.X 0 ^ u 0 * MvPolynomial.X 1 ^ u 1 *
        MvPolynomial.X 2 ^ u 2 * MvPolynomial.X 3 ^ u 3 := by
  conv_lhs => rw [eq_counterexample2346Exp u]
  change MvPolynomial.monomial
      (Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1) +
        Finsupp.single 2 (u 2) + Finsupp.single 3 (u 3)) (1 : ℤ) = _
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma mk_mem_toricPairs_of_same_fiber {t : Fin 1 → ℤ} {u v : Fin 4 →₀ ℕ} (hne : u ≠ v)
    (hu : u ∈ fiberSet counterexample2346Matrix t)
    (hv : v ∈ fiberSet counterexample2346Matrix t) :
    s(u, v) ∈ toricPairs counterexample2346Matrix :=
  mem_toricPairs_mk_iff.mpr ⟨hne, (mem_fiberSet_iff.mp hu).trans (mem_fiberSet_iff.mp hv).symm⟩

private lemma isMarkovBasis_counterexample2346BasisStar1Set :
    IsMarkovBasis ℤ counterexample2346Matrix counterexample2346BasisStar1Set := by
  have hsub : counterexample2346BasisStar1Set ⊆ toricPairs counterexample2346Matrix := by
    rintro b (rfl | rfl | rfl)
    · exact mk_mem_toricPairs_of_same_fiber (by rw [ne_eq, ext_fin4_finsupp]; simp)
        (mem_fiberSet_2346 (t := counterexample2346Deg4) rfl) (mem_fiberSet_2346 rfl)
    · exact mk_mem_toricPairs_of_same_fiber (by rw [ne_eq, ext_fin4_finsupp]; simp)
        (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl) (mem_fiberSet_2346 rfl)
    · exact mk_mem_toricPairs_of_same_fiber (by rw [ne_eq, ext_fin4_finsupp]; simp)
        (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl) (mem_fiberSet_2346 rfl)
  rw [isMarkovBasis_def]
  refine ⟨hsub, le_antisymm ?_ ?_⟩
  · rw [binomialSpan_def, Ideal.span_le]; rintro _ ⟨u, v, huv, rfl⟩
    exact monomial_sub_monomial_mem_matrixToricIdeal (mem_toricPairs_mk_iff.mp (hsub huv)).2
  · rw [matrixToricIdeal_eq_span_intKer, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    let π := Ideal.Quotient.mk (binomialSpan ℤ counterexample2346BasisStar1Set)
    suffices hπ : π (MvPolynomial.monomial u 1) = π (MvPolynomial.monomial v 1) from
      Ideal.Quotient.eq.mp hπ
    have hbin : ∀ a b : Fin 4 →₀ ℕ, s(a, b) ∈ counterexample2346BasisStar1Set →
        π (MvPolynomial.monomial a 1) = π (MvPolynomial.monomial b 1) := fun a b hm ↦
      Ideal.Quotient.eq.mpr (monomial_sub_monomial_mem_binomialSpan hm)
    have hx2 : π (MvPolynomial.X 2) = π (MvPolynomial.X 0) ^ 2 := by
      have hq := hbin _ _ (Or.inl rfl)
      rw [monomial_eq_prod_X_fin4, monomial_eq_prod_X_fin4] at hq; simpa using hq.symm
    have hx3 : π (MvPolynomial.X 3) = π (MvPolynomial.X 0) ^ 3 := by
      have hq := hbin _ _ (Or.inr (Or.inl rfl))
      rw [monomial_eq_prod_X_fin4, monomial_eq_prod_X_fin4] at hq; simpa using hq.symm
    have hx1_sq : π (MvPolynomial.X 1) ^ 2 = π (MvPolynomial.X 0) ^ 3 := by
      have hq := hbin _ _ (Or.inr (Or.inr rfl))
      rw [monomial_eq_prod_X_fin4, monomial_eq_prod_X_fin4] at hq
      exact (by simpa using hq : π (MvPolynomial.X 1) ^ 2 = π (MvPolynomial.X 3)).trans hx3
    have hred : ∀ w : Fin 4 →₀ ℕ, π (MvPolynomial.monomial w 1) =
        π (MvPolynomial.X 0) ^ (w 0 + 3 * (w 1 / 2) + 2 * w 2 + 3 * w 3) *
          π (MvPolynomial.X 1) ^ (w 1 % 2) := fun w ↦ by
      rw [monomial_eq_prod_X_fin4, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
        hx2, hx3]
      conv_lhs => rw [(Nat.div_add_mod (w 1) 2).symm]
      rw [pow_add, pow_mul, hx1_sq, ← pow_mul, ← pow_mul, ← pow_mul]; ring
    have hlin : 2 * (u 0 : ℤ) + 3 * (u 1 : ℤ) + 4 * (u 2 : ℤ) + 6 * (u 3 : ℤ) =
        2 * (v 0 : ℤ) + 3 * (v 1 : ℤ) + 4 * (v 2 : ℤ) + 6 * (v 3 : ℤ) :=
      ((configMul_counterexample2346_iff u _).mp rfl).trans
        ((configMul_counterexample2346_iff v _).mp (vecDiff_mem_intKer_iff.mp huv).symm).symm
    have hmr : u 0 + 3 * (u 1 / 2) + 2 * u 2 + 3 * u 3 =
        v 0 + 3 * (v 1 / 2) + 2 * v 2 + 3 * v 3 ∧ u 1 % 2 = v 1 % 2 := by omega
    rw [hred u, hred v, hmr.1, hmr.2]

private lemma isMarkovBasis_counterexample2346BasisStar2Set :
    IsMarkovBasis ℤ counterexample2346Matrix counterexample2346BasisStar2Set := by
  have hsub : counterexample2346BasisStar2Set ⊆ toricPairs counterexample2346Matrix := by
    rintro b (rfl | rfl | rfl)
    · exact mk_mem_toricPairs_of_same_fiber (by rw [ne_eq, ext_fin4_finsupp]; simp)
        (mem_fiberSet_2346 (t := counterexample2346Deg4) rfl) (mem_fiberSet_2346 rfl)
    · exact mk_mem_toricPairs_of_same_fiber (by rw [ne_eq, ext_fin4_finsupp]; simp)
        (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl) (mem_fiberSet_2346 rfl)
    · exact mk_mem_toricPairs_of_same_fiber (by rw [ne_eq, ext_fin4_finsupp]; simp)
        (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl) (mem_fiberSet_2346 rfl)
  rw [isMarkovBasis_def]
  refine ⟨hsub, le_antisymm ?_ ?_⟩
  · rw [binomialSpan_def, Ideal.span_le]; rintro _ ⟨u, v, huv, rfl⟩
    exact monomial_sub_monomial_mem_matrixToricIdeal (mem_toricPairs_mk_iff.mp (hsub huv)).2
  · rw [← (isMarkovBasis_def ℤ counterexample2346Matrix counterexample2346BasisStar1Set).mp
      isMarkovBasis_counterexample2346BasisStar1Set |>.2, binomialSpan_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rcases huv with h1 | h2 | h3
    · exact monomial_sub_monomial_mem_binomialSpan (Or.inl h1)
    · exact monomial_sub_monomial_mem_binomialSpan (Or.inr (Or.inl h2))
    · have hm2 : MvPolynomial.monomial (counterexample2346Exp 3 0 0 0) (1 : ℤ) -
          MvPolynomial.monomial (counterexample2346Exp 0 0 0 1) 1 ∈
          binomialSpan ℤ counterexample2346BasisStar2Set :=
        monomial_sub_monomial_mem_binomialSpan (Or.inr (Or.inl rfl))
      have hm3 : MvPolynomial.monomial (counterexample2346Exp 3 0 0 0) (1 : ℤ) -
          MvPolynomial.monomial (counterexample2346Exp 0 2 0 0) 1 ∈
          binomialSpan ℤ counterexample2346BasisStar2Set :=
        monomial_sub_monomial_mem_binomialSpan (Or.inr (Or.inr rfl))
      change _ ∈ binomialSpan ℤ counterexample2346BasisStar2Set
      rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← sub_sub_sub_cancel_left _ _ (MvPolynomial.monomial (counterexample2346Exp 3 0 0 0)
            (1 : ℤ))]
        exact Submodule.sub_mem _ hm2 hm3
      · rw [← sub_sub_sub_cancel_left _ _ (MvPolynomial.monomial (counterexample2346Exp 3 0 0 0)
            (1 : ℤ))]
        exact Submodule.sub_mem _ hm3 hm2

/-- The generating fibers of `counterexample2346Matrix` are precisely `t₄ = (4)` and `t₆ = (6)`. -/
theorem generatingFiberFinset_counterexample2346 :
    generatingFiberFinset isConfigMatrix_counterexample2346Matrix =
      {counterexample2346Deg4, counterexample2346Deg6} := by
  ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ht ↦ ?_, fun h ↦ h.elim (· ▸ deg4_mem_generatingFiberFinset)
    (· ▸ deg6_mem_generatingFiberFinset)⟩
  obtain ⟨b, hbB, hdeg⟩ := generatingFiberFinset_subset_of_isMarkovBasis
    isConfigMatrix_counterexample2346Matrix isMarkovBasis_counterexample2346BasisStar1Set ht
  rcases hbB with rfl | rfl | rfl
  · exact Or.inl (hdeg.unique (hasPairDeg_mk_iff.mpr
      ⟨mem_fiberSet_iff.mp (mem_fiberSet_2346 (t := counterexample2346Deg4) rfl),
       mem_fiberSet_iff.mp (mem_fiberSet_2346 rfl)⟩))
  · exact Or.inr (hdeg.unique (hasPairDeg_mk_iff.mpr
      ⟨mem_fiberSet_iff.mp (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl),
       mem_fiberSet_iff.mp (mem_fiberSet_2346 rfl)⟩))
  · exact Or.inr (hdeg.unique (hasPairDeg_mk_iff.mpr
      ⟨mem_fiberSet_iff.mp (mem_fiberSet_2346 (t := counterexample2346Deg6) rfl),
       mem_fiberSet_iff.mp (mem_fiberSet_2346 rfl)⟩))

/-- `counterexample2346Matrix` has exactly `8` minimal Markov bases (`countMarkov _ = 8`). -/
theorem countMarkov_counterexample2346 :
    countMarkov isConfigMatrix_counterexample2346Matrix = 8 := by
  rw [countMarkov_def, generatingFiberFinset_counterexample2346,
    Finset.prod_pair counterexample2346Deg4_ne_deg6,
    fiberMarkovFactor_eq_of_partition isConfigMatrix_counterexample2346Matrix equivFiberCompDeg4
      ![1, 1] card_componentVertFinset_deg4_eq,
    fiberMarkovFactor_eq_of_partition isConfigMatrix_counterexample2346Matrix equivFiberCompDeg6
      ![1, 1, 2] card_componentVertFinset_deg6_eq]; decide

/-- Over every nontrivial commutative ring `k`, the uniform distribution on minimal Markov bases of
`counterexample2346Matrix` assigns probability `1 / 8` to every minimal Markov basis. -/
theorem uniformPMF_counterexample2346_apply (k : Type*) [CommRing k] [Nontrivial k]
    (B : ↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix)) :
    uniformPMF ↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix) B = 1 / 8 := by
  rw [uniformPMF_apply_fintype, Fintype.card_coe, card_minimalMarkovBasesFinset,
    countMarkov_counterexample2346, one_div]; norm_num

private lemma natCard_allMarkovTreeTuple_counterexample2346 :
    Nat.card (ComponentTreeFamily isConfigMatrix_counterexample2346Matrix) = 3 := by
  rw [Nat.card_pi]; simp_rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Finset.prod_coe_sort (generatingFiberFinset isConfigMatrix_counterexample2346Matrix)
    (fun t ↦ (spanningTreeFinset
      (⊤ : SimpleGraph (FiberComp isConfigMatrix_counterexample2346Matrix t))).card),
    generatingFiberFinset_counterexample2346, Finset.prod_pair counterexample2346Deg4_ne_deg6,
    card_spanningTreeFinset_top (by rw [card_fiberComp_counterexample2346_deg4]),
    card_spanningTreeFinset_top (by rw [card_fiberComp_counterexample2346_deg6]; omega),
    card_fiberComp_counterexample2346_deg4, card_fiberComp_counterexample2346_deg6]; decide

private noncomputable def genFiber_deg4 : GenFiber isConfigMatrix_counterexample2346Matrix :=
  ⟨counterexample2346Deg4, deg4_mem_generatingFiberFinset⟩
private noncomputable def genFiber_deg6 : GenFiber isConfigMatrix_counterexample2346Matrix :=
  ⟨counterexample2346Deg6, deg6_mem_generatingFiberFinset⟩

private lemma genFiber_counterexample2346_exhaustive
    (t : GenFiber isConfigMatrix_counterexample2346Matrix) :
    t = genFiber_deg4 ∨ t = genFiber_deg6 := by
  rcases t with ⟨s, hs⟩
  rw [generatingFiberFinset_counterexample2346, Finset.mem_insert, Finset.mem_singleton] at hs
  exact hs.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h))

private lemma genFiber_deg4_ne_deg6 : genFiber_deg4 ≠ genFiber_deg6 :=
  fun h ↦ counterexample2346Deg4_ne_deg6 (congrArg Subtype.val h)

private lemma three_le_ncard_minimalMarkovBasis_counterexample2346 {B : Set (Sym2 (Fin 4 →₀ ℕ))}
    (hmin : IsMinimalMarkovBasis ℤ counterexample2346Matrix B) : 3 ≤ B.ncard := by
  classical
  let S₄ := {b ∈ B | HasPairDeg counterexample2346Matrix b counterexample2346Deg4}
  let S₆ := {b ∈ B | HasPairDeg counterexample2346Matrix b counterexample2346Deg6}
  have ht₄ := ((mem_generatingFiberFinset_iff _).mp deg4_mem_generatingFiberFinset).1
  have ht₆ := ((mem_generatingFiberFinset_iff _).mp deg6_mem_generatingFiberFinset).1
  have hc₄ : S₄.ncard = 1 := by
    simpa only [S₄, ht₄, ↓reduceIte, card_fiberComp_counterexample2346_deg4] using
      ncard_minimalMarkovBasis_degSlice isConfigMatrix_counterexample2346Matrix hmin
        counterexample2346Deg4
  have hc₆ : S₆.ncard = 2 := by
    simpa only [S₆, ht₆, ↓reduceIte, card_fiberComp_counterexample2346_deg6] using
      ncard_minimalMarkovBasis_degSlice isConfigMatrix_counterexample2346Matrix hmin
        counterexample2346Deg6
  have hdisj : Disjoint S₄ S₆ :=
    Set.disjoint_left.mpr fun _ hb4 hb6 ↦ counterexample2346Deg4_ne_deg6 (hb4.2.unique hb6.2)
  have hfinB : B.Finite := hmin.finite
  have hunion : (S₄ ∪ S₆).ncard = 3 := by
    rw [Set.ncard_union_eq hdisj (hfinB.subset fun _ h ↦ h.1) (hfinB.subset fun _ h ↦ h.1),
      hc₄, hc₆]
  exact hunion ▸ Set.ncard_le_ncard (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)) hfinB

private lemma isMinimalMarkovBasis_of_three_elem_markov {b₁ b₂ b₃ : Sym2 (Fin 4 →₀ ℕ)}
    (hMB : IsMarkovBasis ℤ counterexample2346Matrix {b₁, b₂, b₃}) :
    IsMinimalMarkovBasis ℤ counterexample2346Matrix {b₁, b₂, b₃} := by
  refine isMinimalMarkovBasis_iff.mpr ⟨hMB, fun B' hMB' hB'sub ↦ ?_⟩
  obtain ⟨B'', hB''sub, hmin''⟩ := hMB'.exists_isMinimalMarkovBasis_subset
  have hfin : ({b₁, b₂, b₃} : Set (Sym2 (Fin 4 →₀ ℕ))).Finite :=
    ((Set.finite_singleton b₃).insert b₂).insert b₁
  have hle3 : ({b₁, b₂, b₃} : Set (Sym2 (Fin 4 →₀ ℕ))).ncard ≤ 3 :=
    (Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])) 1)
  have heq : B'' = {b₁, b₂, b₃} :=
    Set.eq_of_subset_of_ncard_le (hB''sub.trans hB'sub)
      (hle3.trans (three_le_ncard_minimalMarkovBasis_counterexample2346 hmin'')) hfin
  exact Set.Subset.antisymm (heq ▸ hB''sub) hB'sub

/-- `counterexample2346BasisStar1Set` is a minimal Markov basis of `counterexample2346Matrix` over
every nontrivial commutative ring `k`. -/
theorem isMinimalMarkovBasis_counterexample2346BasisStar1Set
    (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k counterexample2346Matrix counterexample2346BasisStar1Set :=
  (isMinimalMarkovBasis_ring_independent (k₁ := ℤ) (k₂ := k)
    isConfigMatrix_counterexample2346Matrix _).mp
    (isMinimalMarkovBasis_of_three_elem_markov isMarkovBasis_counterexample2346BasisStar1Set)

/-- `counterexample2346BasisStar2Set` is a minimal Markov basis of `counterexample2346Matrix` over
every nontrivial commutative ring `k`. -/
theorem isMinimalMarkovBasis_counterexample2346BasisStar2Set
    (k : Type*) [CommRing k] [Nontrivial k] :
    IsMinimalMarkovBasis k counterexample2346Matrix counterexample2346BasisStar2Set :=
  (isMinimalMarkovBasis_ring_independent (k₁ := ℤ) (k₂ := k)
    isConfigMatrix_counterexample2346Matrix _).mp
    (isMinimalMarkovBasis_of_three_elem_markov isMarkovBasis_counterexample2346BasisStar2Set)

/-- Explicit minimal Markov basis `B_star1` (`{x₀² - x₂, x₀³ - x₃, x₁² - x₃}`) in
`↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix)`. -/
@[expose] noncomputable def counterexample2346BasisStar1 (k : Type*) [CommRing k] [Nontrivial k] :
    ↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix) :=
  ⟨counterexample2346BasisStar1Set,
    (mem_minimalMarkovBasesFinset_iff k isConfigMatrix_counterexample2346Matrix).mpr
      (isMinimalMarkovBasis_counterexample2346BasisStar1Set k)⟩

/-- Coercion of `counterexample2346BasisStar1 k` recovers `counterexample2346BasisStar1Set`. -/
@[simp] theorem counterexample2346BasisStar1_coe (k : Type*) [CommRing k] [Nontrivial k] :
    (counterexample2346BasisStar1 k : Set (Sym2 (Fin 4 →₀ ℕ))) = counterexample2346BasisStar1Set :=
  rfl

/-- Explicit minimal Markov basis `B_star2` (`{x₀² - x₂, x₀³ - x₃, x₀³ - x₁²}`) in
`↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix)`. -/
@[expose] noncomputable def counterexample2346BasisStar2 (k : Type*) [CommRing k] [Nontrivial k] :
    ↥(minimalMarkovBasesFinset k isConfigMatrix_counterexample2346Matrix) :=
  ⟨counterexample2346BasisStar2Set,
    (mem_minimalMarkovBasesFinset_iff k isConfigMatrix_counterexample2346Matrix).mpr
      (isMinimalMarkovBasis_counterexample2346BasisStar2Set k)⟩

/-- Coercion of `counterexample2346BasisStar2 k` recovers `counterexample2346BasisStar2Set`. -/
@[simp] theorem counterexample2346BasisStar2_coe (k : Type*) [CommRing k] [Nontrivial k] :
    (counterexample2346BasisStar2 k : Set (Sym2 (Fin 4 →₀ ℕ))) = counterexample2346BasisStar2Set :=
  rfl

private lemma isTree_eq_starTree_of_three_not_adj {V : Type*} {a b c : V}
    (hexh : ∀ v : V, v = a ∨ v = b ∨ v = c) {T : SimpleGraph V} (hT : T.IsTree)
    (hnadj : ¬ T.Adj b c) : T = starTree a := by
  have hle : T ≤ starTree a := fun x y hadj ↦ by
    refine ⟨T.ne_of_adj hadj, ?_⟩
    rcases hexh x with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hexh y with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact (T.ne_of_adj hadj rfl).elim
      · exact (hnadj hadj).elim
    · rcases hexh y with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact (hnadj hadj.symm).elim
      · exact (T.ne_of_adj hadj rfl).elim
  exact ((minimal_connected_iff_isTree.mpr (isTree_starTree a)).eq_of_ge hT.connected hle).symm

private lemma natCard_treeEdgeChoices_deg4_eq_one
    (T : spanningTreeFinset (⊤ : SimpleGraph
      (FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg4))) :
    Nat.card (TreeEdgeChoices
      (FiberCompVert isConfigMatrix_counterexample2346Matrix counterexample2346Deg4) T.1) = 1 := by
  have hp : (∏ c : FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg4,
      Fintype.card
        (FiberCompVert isConfigMatrix_counterexample2346Matrix counterexample2346Deg4 c)) = 1 := by
    simp_rw [Fintype.card_coe, card_componentVertFinset_deg4_eq]
    rw [Fintype.prod_equiv equivFiberCompDeg4 _ (![1, 1] : Fin 2 → ℕ) fun _ ↦ rfl]; decide
  have hconst := (natCard_treeEdgeChoices_eq_const_iff
    (FiberCompVert isConfigMatrix_counterexample2346Matrix counterexample2346Deg4)).mpr
      (Or.inl (by rw [card_fiberComp_counterexample2346_deg4]))
      T.1 T.2 (starTree comp4_2000) (mem_spanningTreeFinset_top_starTree comp4_2000)
  rw [hconst, natCard_treeEdgeChoices_starTree _
    (by rw [card_fiberComp_counterexample2346_deg4]) comp4_2000, hp,
    card_fiberComp_counterexample2346_deg4]; simp

private lemma exists_mem_allMarkovBasis_of_adj_deg6
    {x : AllMarkovChoices isConfigMatrix_counterexample2346Matrix}
    {b c : FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg6}
    (hadj : ((x.1 genFiber_deg6).1).Adj b c) :
    ∃ u ∈ componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 b.1,
      ∃ v ∈ componentVertFinset isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 c.1,
        s(u, v) ∈ allMarkovBasis isConfigMatrix_counterexample2346Matrix x := by
  let e : ((x.1 genFiber_deg6).1).edgeSet :=
    ⟨s(b, c), ((x.1 genFiber_deg6).1).mem_edgeSet.mpr hadj⟩
  obtain ⟨c₁, c₂, he_eq, _, u, hu, v, hv, hbq⟩ :=
    (edgeChoiceToPair isConfigMatrix_counterexample2346Matrix genFiber_deg6 e
      (x.2 genFiber_deg6 e)).2
  have hmem : (edgeChoiceToPair isConfigMatrix_counterexample2346Matrix genFiber_deg6 e
      (x.2 genFiber_deg6 e)).1 ∈ allMarkovBasis isConfigMatrix_counterexample2346Matrix x :=
    (mem_allMarkovBasis_iff _ _ _).mpr ⟨genFiber_deg6, e, rfl⟩
  rw [hbq] at hmem
  rcases Sym2.eq_iff.mp he_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨u, hu, v, hv, hmem⟩
  · exact ⟨v, hv, u, hu, Sym2.eq_swap ▸ hmem⟩

private lemma natCard_pi_choices_of_starTree_deg6
    {x : AllMarkovChoices isConfigMatrix_counterexample2346Matrix}
    {center6 : FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg6}
    (htree : (x.1 genFiber_deg6).1 = starTree center6) :
    Nat.card (∀ t : GenFiber isConfigMatrix_counterexample2346Matrix,
      TreeEdgeChoices (FiberCompVert isConfigMatrix_counterexample2346Matrix t.1) (x.1 t).1) =
      2 * (componentVertFinset isConfigMatrix_counterexample2346Matrix
        counterexample2346Deg6 center6.1).card := by
  classical
  have hp : (∏ c : FiberComp isConfigMatrix_counterexample2346Matrix counterexample2346Deg6,
      Fintype.card
        (FiberCompVert isConfigMatrix_counterexample2346Matrix counterexample2346Deg6 c)) = 2 := by
    simp_rw [Fintype.card_coe, card_componentVertFinset_deg6_eq]
    rw [Fintype.prod_equiv equivFiberCompDeg6 _ (![1, 1, 2] : Fin 3 → ℕ) fun _ ↦ rfl]; decide
  rw [Nat.card_pi]
  have huniv : (Finset.univ : Finset (GenFiber isConfigMatrix_counterexample2346Matrix)) =
      {genFiber_deg4, genFiber_deg6} := by ext t; simp [genFiber_counterexample2346_exhaustive t]
  have h4 : Nat.card (TreeEdgeChoices
      (FiberCompVert isConfigMatrix_counterexample2346Matrix genFiber_deg4.1)
      (x.1 genFiber_deg4).1) = 1 :=
    natCard_treeEdgeChoices_deg4_eq_one (x.1 genFiber_deg4)
  rw [huniv, Finset.prod_pair genFiber_deg4_ne_deg6, h4, one_mul, htree]
  change Nat.card (TreeEdgeChoices
    (FiberCompVert isConfigMatrix_counterexample2346Matrix counterexample2346Deg6)
    (starTree center6)) = _
  rw [natCard_treeEdgeChoices_starTree _
    (by rw [card_fiberComp_counterexample2346_deg6]; omega) center6,
    hp, card_fiberComp_counterexample2346_deg6, Fintype.card_coe]; simp

/-- The two-stage `randomMarkov` sampler assigns probability `1 / 12` to the minimal Markov basis
`counterexample2346BasisStar2 k` (whose `t₆` component tree is centered at the size-`2` component).
-/
theorem twoStageRandomMarkovPMF_basisStar2 (k : Type*) [CommRing k] [Nontrivial k] :
    twoStageRandomMarkovPMF k isConfigMatrix_counterexample2346Matrix
      (counterexample2346BasisStar2 k) = 1 / 12 := by
  let x := (allMarkovFinsetEquiv k isConfigMatrix_counterexample2346Matrix).symm
    (counterexample2346BasisStar2 k)
  have hx_basis : allMarkovBasis isConfigMatrix_counterexample2346Matrix x =
      counterexample2346BasisStar2Set :=
    congrArg Subtype.val
      ((allMarkovFinsetEquiv k isConfigMatrix_counterexample2346Matrix).apply_symm_apply _)
  have htree : (x.1 genFiber_deg6).1 = starTree comp6_pair := by
    refine isTree_eq_starTree_of_three_not_adj
      (fun v ↦ by
        rcases fiberComp_deg6_exhaustive v with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl)
      (mem_spanningTreeFinset_top_iff.mp (x.1 genFiber_deg6).2) fun hadj ↦ ?_
    obtain ⟨u, hu, v, hv, hmem⟩ := exists_mem_allMarkovBasis_of_adj_deg6 hadj
    rw [componentVertFinset_comp6_0001, Finset.mem_singleton] at hu
    rw [componentVertFinset_comp6_0200, Finset.mem_singleton] at hv
    subst hu hv; rw [hx_basis, counterexample2346BasisStar2Set_def] at hmem
    rcases hmem with h | h | h <;>
      · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          · rw [ext_fin4_finsupp] at h1 h2; simp at h1 h2
  rw [twoStageRandomMarkovPMF_apply, twoStageChoicesPMF_apply,
    natCard_allMarkovTreeTuple_counterexample2346,
    natCard_pi_choices_of_starTree_deg6 htree,
    card_componentVertFinset_comp6_pair, one_div]; norm_num

/-- The two-stage `randomMarkov` sampler assigns probability `1 / 6` to the minimal Markov basis
`counterexample2346BasisStar1 k` (whose `t₆` component tree is centered at a size-`1` component),
twice the probability assigned to `counterexample2346BasisStar2 k`. -/
theorem twoStageRandomMarkovPMF_basisStar1 (k : Type*) [CommRing k] [Nontrivial k] :
    twoStageRandomMarkovPMF k isConfigMatrix_counterexample2346Matrix
      (counterexample2346BasisStar1 k) = 1 / 6 := by
  let x := (allMarkovFinsetEquiv k isConfigMatrix_counterexample2346Matrix).symm
    (counterexample2346BasisStar1 k)
  have hx_basis : allMarkovBasis isConfigMatrix_counterexample2346Matrix x =
      counterexample2346BasisStar1Set :=
    congrArg Subtype.val
      ((allMarkovFinsetEquiv k isConfigMatrix_counterexample2346Matrix).apply_symm_apply _)
  have htree : (x.1 genFiber_deg6).1 = starTree comp6_0001 := by
    refine isTree_eq_starTree_of_three_not_adj fiberComp_deg6_exhaustive
      (mem_spanningTreeFinset_top_iff.mp (x.1 genFiber_deg6).2) fun hadj ↦ ?_
    obtain ⟨u, hu, v, hv, hmem⟩ := exists_mem_allMarkovBasis_of_adj_deg6 hadj
    rw [componentVertFinset_comp6_0200, Finset.mem_singleton] at hu
    rw [componentVertFinset_comp6_pair, Finset.mem_insert, Finset.mem_singleton] at hv
    subst hu; rw [hx_basis, counterexample2346BasisStar1Set_def] at hmem
    rcases hv with rfl | rfl <;> rcases hmem with h | h | h <;>
      · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          · rw [ext_fin4_finsupp] at h1 h2; simp at h1 h2
  rw [twoStageRandomMarkovPMF_apply, twoStageChoicesPMF_apply,
    natCard_allMarkovTreeTuple_counterexample2346,
    natCard_pi_choices_of_starTree_deg6 htree,
    componentVertFinset_comp6_0001, Finset.card_singleton, one_div]; norm_num

end Counterexample2346

/-! ### 5. Uniform Sampler via Modified Prüfer Sequences -/

section ModifiedPruferSampler

variable {κ ι : Type*} [Fintype ι]

/-- Parameter space of modified Prüfer tuples across all generating fibers `t : GenFiber hA`:
for each generating fiber `t`, a selection of one representative in every connected component
`c : FiberComp hA t.1` together with a length-`(n_t - 2)` sequence in the disjoint union
`Σ c : FiberComp hA t.1, FiberCompVert hA t.1 c`. -/
abbrev ModifiedPruferCode {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : Type _ :=
  ∀ t : GenFiber hA,
    ((∀ c : FiberComp hA t.1, FiberCompVert hA t.1 c) ×
      (Fin (Fintype.card (FiberComp hA t.1) - 2) →
        Σ c : FiberComp hA t.1, FiberCompVert hA t.1 c))

/-- `ModifiedPruferCode hA` is nonempty for every configuration matrix `A`. -/
instance instNonemptyModifiedPruferCode {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    Nonempty (ModifiedPruferCode hA) := by
  refine Classical.nonempty_pi.mpr fun t ↦ ?_
  have h2 := two_le_card_fiberComp_of_mem_generatingFiberFinset hA t.2
  obtain ⟨c₀⟩ : Nonempty (FiberComp hA t.1) := Fintype.card_pos_iff.mp (by omega)
  exact ⟨(fun c ↦ (instNonemptyFiberCompVert hA t.1 c).some,
    fun _ ↦ ⟨c₀, (instNonemptyFiberCompVert hA t.1 c₀).some⟩)⟩

/-- Explicit bijection between `ModifiedPruferCode hA` and `↥(minimalMarkovBasesFinset k hA)`,
combining `modifiedPruferEquiv` on each generating fiber with `allMarkovFinsetEquiv k hA`. -/
noncomputable def modifiedPruferAllMarkovEquiv (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    ModifiedPruferCode hA ≃ ↥(minimalMarkovBasesFinset k hA) :=
  have step1 : ModifiedPruferCode hA ≃
      ∀ t : GenFiber hA, Σ T : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)),
        TreeEdgeChoices (FiberCompVert hA t.1) T.1 :=
    Equiv.piCongrRight fun t ↦
      modifiedPruferEquiv (FiberCompVert hA t.1)
        (two_le_card_fiberComp_of_mem_generatingFiberFinset hA t.2)
  have step2 :
      (∀ t : GenFiber hA, Σ T : spanningTreeFinset (⊤ : SimpleGraph (FiberComp hA t.1)),
        TreeEdgeChoices (FiberCompVert hA t.1) T.1) ≃ AllMarkovChoices hA :=
    { toFun := fun g ↦ ⟨fun t ↦ (g t).1, fun t ↦ (g t).2⟩
      invFun := fun ⟨T, F⟩ t ↦ ⟨T t, F t⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  (step1.trans step2).trans (allMarkovFinsetEquiv k hA)

/-- Repaired random minimal Markov basis sampler pushing the uniform distribution on
`ModifiedPruferCode hA` forward along `modifiedPruferAllMarkovEquiv k hA`. -/
@[expose] noncomputable def modifiedPruferRandomMarkovPMF (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) : PMF ↥(minimalMarkovBasesFinset k hA) :=
  (uniformPMF (ModifiedPruferCode hA)).map (modifiedPruferAllMarkovEquiv k hA)

/-- Definitional unfolding of `modifiedPruferRandomMarkovPMF`. -/
theorem modifiedPruferRandomMarkovPMF_def (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    modifiedPruferRandomMarkovPMF k hA =
      (uniformPMF (ModifiedPruferCode hA)).map (modifiedPruferAllMarkovEquiv k hA) :=
  rfl

/-- **Exact uniformity of `modifiedPruferRandomMarkovPMF`**: over every nontrivial commutative ring
`k` and for every configuration matrix `A`, `modifiedPruferRandomMarkovPMF k hA` equals the uniform
distribution on `↥(minimalMarkovBasesFinset k hA)`. -/
theorem modifiedPruferRandomMarkovPMF_eq_uniform (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) :
    modifiedPruferRandomMarkovPMF k hA = uniformPMF ↥(minimalMarkovBasesFinset k hA) :=
  map_equiv_uniformPMF (modifiedPruferAllMarkovEquiv k hA)

/-- Every minimal Markov basis `B` of `A` receives exact probability `(countMarkov hA : ℝ≥0∞)⁻¹`
under `modifiedPruferRandomMarkovPMF k hA`. -/
@[simp]
theorem modifiedPruferRandomMarkovPMF_apply (k : Type*) [CommRing k] [Nontrivial k]
    {A : Matrix κ ι ℤ} (hA : IsConfigMatrix A) (B : ↥(minimalMarkovBasesFinset k hA)) :
    modifiedPruferRandomMarkovPMF k hA B = (countMarkov hA : ℝ≥0∞)⁻¹ := by
  rw [modifiedPruferRandomMarkovPMF_eq_uniform, uniformPMF_apply_fintype, Fintype.card_coe,
    card_minimalMarkovBasesFinset]

end ModifiedPruferSampler

end Papers.arxiv_2502_19031

end
