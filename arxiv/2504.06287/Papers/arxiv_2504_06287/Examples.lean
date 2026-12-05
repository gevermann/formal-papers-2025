module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v1), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2504_06287.Moments
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Examples, Graphon Representation, and Non-Vacuity Witness

Formalizes Remark 3 (`\label{graphon}`), Example 4 (`\label{exa1}` a–e), Example 5
(`\label{exa2}` a–c), Example 6 (Section `\label{number}`, a–c), and an unconditional atomless
homogeneous-Poisson joint-hypothesis non-vacuity witness
(`exists_collective_risk_model_nonvacuous_witness`) for `arXiv:2504.06287v1`.

## Axioms

All definitions and theorems in this module use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Shared Helpers -/
section Helpers

private lemma indepFun_restrict_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {Y : ∀ i, Ω → β i} (hY : iIndepFun Y P)
    (hYm : ∀ i, Measurable (Y i)) {S T : Set ι} (hST : Disjoint S T) :
    IndepFun (fun ω (i : S) ↦ Y i ω) (fun ω (i : T) ↦ Y i ω) P := by
  rw [IndepFun_iff_Indep, ← TauCeti.Probability.blockSigma_eq_comap_restrict,
    ← TauCeti.Probability.blockSigma_eq_comap_restrict]
  exact TauCeti.Probability.indep_blockSigma_of_disjoint hY hYm hST

private lemma iIndepFun_comp_mp {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {Y : ∀ i, Ω → β i} (hY : iIndepFun Y P) (hYm : ∀ i, Measurable (Y i))
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    iIndepFun (fun i ω' ↦ Y i (f ω')) P' := by
  classical
  rw [iIndepFun_iff] at hY ⊢; intro S s hs
  choose t₀ ht₀ hteq₀ using fun i (hi : i ∈ S) ↦ MeasurableSpace.measurableSet_comap.mp (hs i hi)
  let t : ∀ i, Set (β i) := fun i ↦ if hi : i ∈ S then t₀ i hi else Set.univ
  have ht : ∀ i, MeasurableSet (t i) := fun i ↦ by
    dsimp only [t]; split_ifs with hi; exacts [ht₀ i hi, MeasurableSet.univ]
  have hteq : ∀ i ∈ S, (fun ω' ↦ Y i (f ω')) ⁻¹' t i = s i := fun i hi ↦ by
    dsimp only [t]; split_ifs; exact hteq₀ i hi
  have hmset : ∀ i, MeasurableSet (Y i ⁻¹' t i) := fun i ↦ (ht i).preimage (hYm i)
  have hpre : (⋂ i ∈ S, s i) = f ⁻¹' (⋂ i ∈ S, Y i ⁻¹' t i) := by
    ext ω'; simp only [Set.mem_iInter, Set.mem_preimage]
    exact forall₂_congr fun i hi ↦ by rw [← hteq i hi]; rfl
  have hinter : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' t i) :=
    MeasurableSet.biInter S.countable_toSet fun i _ ↦ hmset i
  rw [hpre, hf.measure_preimage hinter.nullMeasurableSet, hY S (fun i _ ↦ ⟨t i, ht i, rfl⟩)]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [← hteq i hi]; exact (hf.measure_preimage (hmset i).nullMeasurableSet).symm

private lemma jointlyExchangeable_of_iIndepFun_post {Ω ι β α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace α] {P : Measure Ω} {Y : ι → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ q, Measurable (Y q)) {X : ℕ × ℕ → Ω → α}
    (Φ : (ι → β) → ℕ × ℕ → α) (hΦ : Measurable Φ) (hX : ∀ p ω, X p ω = Φ (fun q ↦ Y q ω) p)
    (hperm : ∀ σ : Equiv.Perm ℕ, ∃ (τ : ι ≃ ι) (g : ι → β → β), (∀ q, Measurable (g q)) ∧
      (∀ q, IdentDistrib (fun ω ↦ g q (Y (τ q) ω)) (Y q) P P) ∧
      (∀ p ω, X (σ p.1, σ p.2) ω = Φ (fun q ↦ g q (Y (τ q) ω)) p)) :
    TauCeti.Probability.JointlyExchangeable P X := by
  rw [TauCeti.Probability.jointlyExchangeable_iff]; intro σ
  obtain ⟨τ, g, hg, hid, hσ⟩ := hperm σ
  have hY' : iIndepFun (fun q ω ↦ g q (Y (τ q) ω)) P := (hY.precomp τ.injective).comp g hg
  have hmap : P.map (fun ω q ↦ g q (Y (τ q) ω)) = P.map (fun ω q ↦ Y q ω) := by
    refine (hY'.map_fun_eq_infinitePi_map (fun q ↦ (hg q).comp (hYm (τ q)))).trans ?_
    rw [hY.map_fun_eq_infinitePi_map hYm]; congr 1; funext q; exact (hid q).map_eq
  have hm1 : Measurable (fun ω q ↦ g q (Y (τ q) ω)) :=
    Measurable.of_eval fun q ↦ (hg q).comp (hYm (τ q))
  have hm2 : Measurable (fun ω q ↦ Y q ω) := Measurable.of_eval hYm
  rw [show (fun ω p ↦ X (σ p.1, σ p.2) ω) = Φ ∘ fun ω q ↦ g q (Y (τ q) ω) from
      funext fun ω ↦ funext fun p ↦ hσ p ω,
    show (fun ω p ↦ X p ω) = Φ ∘ fun ω q ↦ Y q ω from funext fun ω ↦ funext fun p ↦ hX p ω,
    ← Measure.map_map hΦ hm1, ← Measure.map_map hΦ hm2, hmap]

private lemma jointlyDissociated_of_iIndepFun_factor {Ω ι β α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace α] {P : Measure Ω} {Y : ι → Ω → β}
    (hY : iIndepFun Y P) (hYm : ∀ q, Measurable (Y q)) {X : ℕ × ℕ → Ω → α}
    (S : Set ℕ → Set ι) (hS_disj : ∀ A B : Set ℕ, Disjoint A B → Disjoint (S A) (S B))
    (ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → β) → ℕ × ℕ → α) (hψ : ∀ f, Measurable (ψ f))
    (hfac : ∀ f p ω, X (f p.1, f p.2) ω = ψ f (fun q : S (Set.range f) ↦ Y q ω) p) :
    TauCeti.Probability.JointlyDissociated P X := by
  rw [TauCeti.Probability.jointlyDissociated_iff]; intro e e' hdisj
  have hind := (indepFun_restrict_of_iIndepFun hY hYm (hS_disj _ _ hdisj)).comp (hψ e) (hψ e')
  rwa [show ψ e ∘ (fun ω (q : S (Set.range e)) ↦ Y q ω) =
        fun ω (p : ℕ × ℕ) ↦ X (e p.1, e p.2) ω from funext fun ω ↦ funext fun p ↦ (hfac e p ω).symm,
      show ψ e' ∘ (fun ω (q : S (Set.range e')) ↦ Y q ω) =
        fun ω (p : ℕ × ℕ) ↦ X (e' p.1, e' p.2) ω from
        funext fun ω ↦ funext fun p ↦ (hfac e' p ω).symm] at hind

private lemma identDistrib_zero_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hXm : Measurable X) (hYm : Measurable Y)
    (hX01 : ∀ ω, X ω = 0 ∨ X ω = 1) (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1)
    (h1 : P.real {ω | X ω = 1} = P.real {ω | Y ω = 1}) : IdentDistrib X Y P P := by
  refine ⟨hXm.aemeasurable, hYm.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rw [Measure.map_apply hXm (measurableSet_singleton k),
    Measure.map_apply hYm (measurableSet_singleton k)]
  have heq1 : P {ω | X ω = 1} = P {ω | Y ω = 1} := by
    simpa [measureReal_def, measure_ne_top] using congrArg ENNReal.ofReal h1
  rcases eq_or_ne k 1 with rfl | hk1; · exact heq1
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [show X ⁻¹' {0} = (X ⁻¹' {1})ᶜ by ext ω; rcases hX01 ω with h | h <;> simp [h],
      show Y ⁻¹' {0} = (Y ⁻¹' {1})ᶜ by ext ω; rcases hY01 ω with h | h <;> simp [h],
      measure_compl (hXm (measurableSet_singleton 1)) (measure_ne_top P _),
      measure_compl (hYm (measurableSet_singleton 1)) (measure_ne_top P _)]
    exact congrArg (P Set.univ - ·) heq1
  · rw [show X ⁻¹' {k} = ∅ by ext ω; rcases hX01 ω with h | h <;> simp [h, hk0.symm, hk1.symm],
      show Y ⁻¹' {k} = ∅ by ext ω; rcases hY01 ω with h | h <;> simp [h, hk0.symm, hk1.symm]]

private lemma sym2_subset_disjoint {A B : Set ℕ} (hdisj : Disjoint A B) :
    Disjoint {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A} {q : Sym2 ℕ | ∀ z ∈ q, z ∈ B} :=
  Set.disjoint_left.mpr fun q hq1 hq2 ↦ by
    induction q using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisj (hq1 a (Sym2.mem_mk_left a b)) (hq2 a (Sym2.mem_mk_left a b))

private lemma disjoint_sum_image {α β : Type*} {A₁ A₂ : Set α} {B₁ B₂ : Set β}
    (hA : Disjoint A₁ A₂) (hB : Disjoint B₁ B₂) :
    Disjoint (Sum.inl '' A₁ ∪ Sum.inr '' B₁ : Set (α ⊕ β)) (Sum.inl '' A₂ ∪ Sum.inr '' B₂) :=
  Disjoint.union_left (Disjoint.union_right (Set.disjoint_image_of_injective Sum.inl_injective hA)
    (Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)))
    (Disjoint.union_right
      (Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ ↦ Sum.inr_ne_inl (h1.trans h2.symm))
      (Set.disjoint_image_of_injective Sum.inr_injective hB))

private lemma measurable_le_ite {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ if f ω ≤ g ω then (1 : ℕ) else 0) :=
  Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

private noncomputable def bernoulliNat (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Measure ℕ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp0, hp1⟩

private lemma bernoulliNat_singleton_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliNat p hp0 hp1 {1} = ENNReal.ofReal p := by
  rw [bernoulliNat, bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl
    (by simp)]
  have hnn : unitInterval.toNNReal ⟨p, hp0, hp1⟩ = Real.toNNReal p := by ext; simp [hp0]
  rw [hnn, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal p hp0]

end Helpers

/-! ## Remark 3 (`\label{graphon}`): Graphon Functional Representations -/
section Graphon

variable {Ω : Type*}

/-- Undirected random graph indicator array `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ, ξ_i, ξ_j)}`. -/
noncomputable def graphonArray (W : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if ξₑ s(p.1, p.2) ω ≤ W (ξ ω) (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0

/-- Evaluation identity for `graphonArray`. -/
@[simp] theorem graphonArray_apply (W : ℝ → ℝ → ℝ → ℝ) (ξ : Ω → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) :
    graphonArray W ξ ξᵥ ξₑ p ω =
      if ξₑ s(p.1, p.2) ω ≤ W (ξ ω) (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0 := by rfl

/-- Symmetry of `graphonArray` when `W` is symmetric in its last two arguments. -/
theorem graphonArray_symm {W : ℝ → ℝ → ℝ → ℝ} (hW : ∀ a b c : ℝ, W a b c = W a c b)
    (ξ : Ω → ℝ) (ξᵥ : ℕ → Ω → ℝ) (ξₑ : Sym2 ℕ → Ω → ℝ) (i j : ℕ) (ω : Ω) :
    graphonArray W ξ ξᵥ ξₑ (i, j) ω = graphonArray W ξ ξᵥ ξₑ (j, i) ω := by
  simp only [graphonArray_apply, Sym2.eq_swap, hW (ξ ω) (ξᵥ i ω) (ξᵥ j ω)]

/-- Dissociated undirected graphon array `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ_i, ξ_j)}`. -/
noncomputable def dissociatedGraphonArray (W : ℝ → ℝ → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if ξₑ s(p.1, p.2) ω ≤ W (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0

/-- Evaluation identity for `dissociatedGraphonArray`. -/
@[simp] theorem dissociatedGraphonArray_apply (W : ℝ → ℝ → ℝ) (ξᵥ : ℕ → Ω → ℝ)
    (ξₑ : Sym2 ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) :
    dissociatedGraphonArray W ξᵥ ξₑ p ω =
      if ξₑ s(p.1, p.2) ω ≤ W (ξᵥ p.1 ω) (ξᵥ p.2 ω) then 1 else 0 := by rfl

/-- Symmetry of `dissociatedGraphonArray` when `W` is symmetric. -/
theorem dissociatedGraphonArray_symm {W : ℝ → ℝ → ℝ} (hW : ∀ a b : ℝ, W a b = W b a)
    (ξᵥ : ℕ → Ω → ℝ) (ξₑ : Sym2 ℕ → Ω → ℝ) (i j : ℕ) (ω : Ω) :
    dissociatedGraphonArray W ξᵥ ξₑ (i, j) ω = dissociatedGraphonArray W ξᵥ ξₑ (j, i) ω := by
  simp only [dissociatedGraphonArray_apply, Sym2.eq_swap, hW (ξᵥ i ω) (ξᵥ j ω)]

/-- **Remark 3 (`\label{graphon}`, general undirected case)**: `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ, ξ_i,
ξ_j)}`
is `{0, 1}`-valued, symmetric, and jointly exchangeable. -/
theorem rmk_graphon [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → ℝ → ℝ → ℝ} (hWm : Measurable (fun x : ℝ × ℝ × ℝ ↦ W x.1 x.2.1 x.2.2))
    (hW_symm : ∀ a b c : ℝ, W a b c = W a c b)
    {ξ : Ω → ℝ} {ξᵥ : ℕ → Ω → ℝ} {ξₑ : Sym2 ℕ → Ω → ℝ}
    (hξm : Measurable ξ) (hξᵥm : ∀ i, Measurable (ξᵥ i)) (hξₑm : ∀ q, Measurable (ξₑ q))
    (hξ_law : HasLaw ξ (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξᵥ_law : ∀ i, HasLaw (ξᵥ i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξₑ_law : ∀ q, HasLaw (ξₑ q) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hindep : iIndepFun (Sum.elim (fun _ : Unit ↦ ξ) (Sum.elim ξᵥ ξₑ)) P) :
    IsLossIndicators (graphonArray W ξ ξᵥ ξₑ) ∧
      (∀ i j ω, graphonArray W ξ ξᵥ ξₑ (i, j) ω = graphonArray W ξ ξᵥ ξₑ (j, i) ω) ∧
      TauCeti.Probability.JointlyExchangeable P (graphonArray W ξ ξᵥ ξₑ) := by
  have := (inferInstance : IsProbabilityMeasure P)
  let ι := Unit ⊕ ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℝ := Sum.elim (fun _ : Unit ↦ ξ) (Sum.elim ξᵥ ξₑ)
  have hYm : ∀ q : ι, Measurable (Y q) := by rintro (⟨⟩ | i | q); exacts [hξm, hξᵥm i, hξₑm q]
  have hY_law : ∀ q : ι, HasLaw (Y q) (TauCeti.Probability.uniformMeasure 0 1) P := by
    rintro (⟨⟩ | i | q); exacts [hξ_law, hξᵥ_law i, hξₑ_law q]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ measurable_le_ite (hξₑm s(p.1, p.2))
    (hWm.comp (hξm.prodMk ((hξᵥm p.1).prodMk (hξᵥm p.2)))),
    fun p ω ↦ by simp only [graphonArray_apply]; split_ifs <;> simp⟩,
    graphonArray_symm hW_symm ξ ξᵥ ξₑ, ?_⟩
  let Φ : (ι → ℝ) → ℕ × ℕ → ℕ := fun y p ↦
    if y (Sum.inr (Sum.inr s(p.1, p.2))) ≤
        W (y (Sum.inl ())) (y (Sum.inr (Sum.inl p.1))) (y (Sum.inr (Sum.inl p.2)))
      then 1 else 0
  have coord : ∀ q : ι, Measurable fun y : ι → ℝ ↦ y q := measurable_pi_apply
  have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ measurable_le_ite (coord _)
    (hWm.comp ((coord _).prodMk ((coord _).prodMk (coord _))))
  refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
  let τ : ι ≃ ι := Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr σ (Sym2.equivCongr σ))
  exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, fun q ↦ (hY_law (τ q)).identDistrib (hY_law q),
    fun p ω ↦ by simp [Φ, τ]⟩

/-- **Remark 3 (`\label{graphon}`, dissociated case)**: `X_{i,j} = 1_{ξ_{i,j} ≤ W(ξ_i, ξ_j)}` is
`{0, 1}`-valued, symmetric, jointly exchangeable, and jointly dissociated. -/
theorem rmk_graphon_dissociated [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → ℝ → ℝ} (hWm : Measurable (Function.uncurry W)) (hW_symm : ∀ a b : ℝ, W a b = W b a)
    {ξᵥ : ℕ → Ω → ℝ} {ξₑ : Sym2 ℕ → Ω → ℝ}
    (hξᵥm : ∀ i, Measurable (ξᵥ i)) (hξₑm : ∀ q, Measurable (ξₑ q))
    (hξᵥ_law : ∀ i, HasLaw (ξᵥ i) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hξₑ_law : ∀ q, HasLaw (ξₑ q) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hindep : iIndepFun (Sum.elim ξᵥ ξₑ) P) :
    IsLossIndicators (dissociatedGraphonArray W ξᵥ ξₑ) ∧
      (∀ i j ω, dissociatedGraphonArray W ξᵥ ξₑ (i, j) ω =
        dissociatedGraphonArray W ξᵥ ξₑ (j, i) ω) ∧
      TauCeti.Probability.JointlyExchangeable P (dissociatedGraphonArray W ξᵥ ξₑ) ∧
      TauCeti.Probability.JointlyDissociated P (dissociatedGraphonArray W ξᵥ ξₑ) := by
  have := (inferInstance : IsProbabilityMeasure P)
  let ι := ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℝ := Sum.elim ξᵥ ξₑ
  have hYm : ∀ q : ι, Measurable (Y q) := by rintro (i | q); exacts [hξᵥm i, hξₑm q]
  have hY_law : ∀ q : ι, HasLaw (Y q) (TauCeti.Probability.uniformMeasure 0 1) P := by
    rintro (i | q); exacts [hξᵥ_law i, hξₑ_law q]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ measurable_le_ite (hξₑm s(p.1, p.2))
    (hWm.comp ((hξᵥm p.1).prodMk (hξᵥm p.2))),
    fun p ω ↦ by simp only [dissociatedGraphonArray_apply]; split_ifs <;> simp⟩,
    dissociatedGraphonArray_symm hW_symm ξᵥ ξₑ, ?_, ?_⟩
  · let Φ : (ι → ℝ) → ℕ × ℕ → ℕ := fun y p ↦
      if y (Sum.inr s(p.1, p.2)) ≤ W (y (Sum.inl p.1)) (y (Sum.inl p.2)) then 1 else 0
    have coord : ∀ q : ι, Measurable fun y : ι → ℝ ↦ y q := measurable_pi_apply
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ measurable_le_ite (coord _)
      (hWm.comp ((coord _).prodMk (coord _)))
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr σ (Sym2.equivCongr σ)
    exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, fun q ↦ (hY_law (τ q)).identDistrib (hY_law q),
      fun p ω ↦ by simp [Φ, τ]⟩
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℝ) → ℕ × ℕ → ℕ := fun f v p ↦
      if v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨s(f p.1, f p.2), fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩, rfl⟩⟩ ≤
        W (v ⟨Sum.inl (f p.1), Or.inl ⟨f p.1, ⟨p.1, rfl⟩, rfl⟩⟩)
          (v ⟨Sum.inl (f p.2), Or.inl ⟨f p.2, ⟨p.2, rfl⟩, rfl⟩⟩)
      then 1 else 0
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦
      have coordS : ∀ q : S (Set.range f), Measurable fun v : S (Set.range f) → ℝ ↦ v q :=
        measurable_pi_apply
      Measurable.of_eval fun p ↦ measurable_le_ite (coordS _)
        (hWm.comp ((coordS _).prodMk (coordS _)))
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image h (sym2_subset_disjoint h)) ψ hψ fun _ _ _ ↦ rfl

end Graphon

/-! ## Example 4 (`\label{exa1}`): Contagious Infection and Transmission Specifications -/
section Example1

variable {Ω : Type*}

/-- **Example 4(a)** (`\label{exa1}`, Standard case): diagonal infections `J_i`, zero
transmissions. -/
def standardLossIndicators (J : ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then J p.1 ω else 0

/-- Evaluation identity for `standardLossIndicators`. -/
@[simp] theorem standardLossIndicators_apply (J : ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    standardLossIndicators J p ω = if p.1 = p.2 then J p.1 ω else 0 := by rfl

/-- **Example 4(b)** (`\label{exa1}`, Erdős–Rényi model): zero diagonal, symmetric off-diagonal
`K_{i,j}`. -/
def erdosRenyiLossIndicators (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then 0 else K s(p.1, p.2) ω

/-- Evaluation identity for `erdosRenyiLossIndicators`. -/
@[simp] theorem erdosRenyiLossIndicators_apply (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    erdosRenyiLossIndicators K p ω = if p.1 = p.2 then 0 else K s(p.1, p.2) ω := by rfl

/-- **Example 4(c)** (`\label{exa1}`, Countermonotonic Erdős–Rényi model): directed edges
oriented by fair coins
`J_{i,j}` (`J_{i,j} K_{i,j}` for `i < j` and `(1 - J_{i,j}) K_{i,j}` for `i > j`). -/
def countermonotonicErdosRenyiLossIndicators (J K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 < p.2 then J s(p.1, p.2) ω * K s(p.1, p.2) ω
  else if p.2 < p.1 then (1 - J s(p.1, p.2) ω) * K s(p.1, p.2) ω else 0

/-- Evaluation identity for `countermonotonicErdosRenyiLossIndicators`. -/
@[simp] theorem countermonotonicErdosRenyiLossIndicators_apply
    (J K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    countermonotonicErdosRenyiLossIndicators J K p ω =
      if p.1 < p.2 then J s(p.1, p.2) ω * K s(p.1, p.2) ω
      else if p.2 < p.1 then (1 - J s(p.1, p.2) ω) * K s(p.1, p.2) ω else 0 := by rfl

/-- **Example 4(d)** (`\label{exa1}`, Erdős–Rényi model with infections): `J_i` on diagonal,
`K_{i,j}` off. -/
def erdosRenyiWithInfectionsLossIndicators
    (J : ℕ → Ω → ℕ) (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then J p.1 ω else K s(p.1, p.2) ω

/-- Evaluation identity for `erdosRenyiWithInfectionsLossIndicators`. -/
@[simp] theorem erdosRenyiWithInfectionsLossIndicators_apply
    (J : ℕ → Ω → ℕ) (K : Sym2 ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) :
    erdosRenyiWithInfectionsLossIndicators J K p ω =
      if p.1 = p.2 then J p.1 ω else K s(p.1, p.2) ω := by rfl

/-- **Example 4(e)** (`\label{exa1}`, Contagion model): `I_{i,i} = J_i`, `I_{i,j} = J_j K_{i,j}`
(`i ≠ j`). -/
def contagionLossIndicators (J : ℕ → Ω → ℕ) (K : ℕ × ℕ → Ω → ℕ) (p : ℕ × ℕ) (ω : Ω) : ℕ :=
  if p.1 = p.2 then J p.1 ω else J p.2 ω * K p ω

/-- Evaluation identity for `contagionLossIndicators`. -/
@[simp] theorem contagionLossIndicators_apply (J : ℕ → Ω → ℕ) (K : ℕ × ℕ → Ω → ℕ)
    (p : ℕ × ℕ) (ω : Ω) :
    contagionLossIndicators J K p ω = if p.1 = p.2 then J p.1 ω else J p.2 ω * K p ω := by rfl

private lemma mul_zero_or_one {a b : ℕ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a * b = 0 ∨ a * b = 1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private lemma one_sub_zero_or_one {a : ℕ} (ha : a = 0 ∨ a = 1) : 1 - a = 0 ∨ 1 - a = 1 := by
  rcases ha with rfl | rfl <;> simp

private lemma one_sub_measureReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X) (hX01 : ∀ ω, X ω = 0 ∨ X ω = 1) :
    P.real {ω | 1 - X ω = 1} = 1 - P.real {ω | X ω = 1} := by
  have hpre : {ω | 1 - X ω = 1} = (X ⁻¹' {1})ᶜ := by ext ω; rcases hX01 ω with h | h <;> simp [h]
  rw [hpre, measureReal_compl (hXm (measurableSet_singleton 1)), probReal_univ]; rfl

private def flipsOrder (σ : Equiv.Perm ℕ) : Sym2 ℕ → Bool :=
  Sym2.lift ⟨fun a b ↦ decide ((a < b ∧ σ b < σ a) ∨ (b < a ∧ σ a < σ b)),
    fun a b ↦ by simp [or_comm]⟩

private lemma countermonotonic_perm_eq (σ : Equiv.Perm ℕ) (j k : ℕ) (hj : j = 0 ∨ j = 1)
    (p : ℕ × ℕ) :
    (if σ p.1 < σ p.2 then j * k else if σ p.2 < σ p.1 then (1 - j) * k else 0) =
      let j' := if flipsOrder σ s(p.1, p.2) then 1 - j else j
      if p.1 < p.2 then j' * k else if p.2 < p.1 then (1 - j') * k else 0 := by
  rcases p with ⟨a, b⟩
  rcases hj with rfl | rfl <;> rcases lt_trichotomy a b with h | hab | h
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
  · subst hab; simp
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne'
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
  · subst hab; simp
  · rcases lt_trichotomy (σ a) (σ b) with hσ | hσ | hσ
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]
    · exact absurd (σ.injective hσ) h.ne'
    · simp [flipsOrder, h, hσ, not_lt.mpr h.le, not_lt.mpr hσ.le]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **Example 4(a)** (`\label{exa1}`): standard diagonal-only infection array. -/
theorem exa1_a [IsProbabilityMeasure P] {J : ℕ → Ω → ℕ}
    (hJm : ∀ i, Measurable (J i)) (hJ01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1)
    (hJ_indep : iIndepFun J P) {pJ : ℝ} (hJp : ∀ i, P.real {ω | J i ω = 1} = pJ) :
    IsLossIndicators (standardLossIndicators J) ∧
      TauCeti.Probability.JointlyExchangeable P (standardLossIndicators J) ∧
      TauCeti.Probability.JointlyDissociated P (standardLossIndicators J) := by
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ standardLossIndicators J p ω
      simp_rw [standardLossIndicators_apply]; split_ifs; exacts [hJm p.1, measurable_const],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simpa [hp] using hJ01 p.1 ω
      · simp [hp]⟩, ?_, ?_⟩
  · let Φ : (ℕ → ℕ) → ℕ × ℕ → ℕ := fun y p ↦ if p.1 = p.2 then y p.1 else 0
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      by_cases hp : p.1 = p.2 <;> simp [Φ, hp, measurable_pi_apply]
    refine jointlyExchangeable_of_iIndepFun_post hJ_indep hJm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦
      ⟨σ, fun _ ↦ id, fun _ ↦ measurable_id, fun i ↦ identDistrib_zero_one (hJm (σ i)) (hJm i)
        (hJ01 (σ i)) (hJ01 i) ((hJp (σ i)).trans (hJp i).symm),
        fun p ω ↦ by simp [Φ, σ.injective.eq_iff]⟩
  · let ψ : ∀ f : ℕ → ℕ, (Set.range f → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 = f p.2 then v ⟨f p.1, p.1, rfl⟩ else 0
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp, measurable_pi_apply]
    exact jointlyDissociated_of_iIndepFun_factor hJ_indep hJm (fun A ↦ A)
      (fun _ _ h ↦ h) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(b)** (`\label{exa1}`): Erdős–Rényi transmission array. -/
theorem exa1_b [IsProbabilityMeasure P] {K : Sym2 ℕ → Ω → ℕ}
    (hKm : ∀ q, Measurable (K q)) (hK01 : ∀ q ω, K q ω = 0 ∨ K q ω = 1)
    (hK_indep : iIndepFun K P) {pK : ℝ} (hKp : ∀ q, P.real {ω | K q ω = 1} = pK) :
    IsLossIndicators (erdosRenyiLossIndicators K) ∧
      TauCeti.Probability.JointlyExchangeable P (erdosRenyiLossIndicators K) ∧
      TauCeti.Probability.JointlyDissociated P (erdosRenyiLossIndicators K) := by
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ erdosRenyiLossIndicators K p ω
      simp_rw [erdosRenyiLossIndicators_apply]; split_ifs
      exacts [measurable_const, hKm s(p.1, p.2)],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simp [hp]
      · simpa [hp] using hK01 s(p.1, p.2) ω⟩,
    ?_, ?_⟩
  · let Φ : (Sym2 ℕ → ℕ) → ℕ × ℕ → ℕ := fun y p ↦ if p.1 = p.2 then 0 else y s(p.1, p.2)
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      by_cases hp : p.1 = p.2 <;> simp [Φ, hp, measurable_pi_apply]
    refine jointlyExchangeable_of_iIndepFun_post hK_indep hKm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦
      ⟨Sym2.equivCongr σ, fun _ ↦ id, fun _ ↦ measurable_id,
        fun q ↦ identDistrib_zero_one (hKm _) (hKm q) (hK01 _) (hK01 q)
          ((hKp _).trans (hKp q).symm),
        fun p ω ↦ by simp [Φ, σ.injective.eq_iff]⟩
  · let S : Set ℕ → Set (Sym2 ℕ) := fun A ↦ {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 = f p.2 then 0 else v ⟨s(f p.1, f p.2), fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩⟩
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp, measurable_pi_apply]
    exact jointlyDissociated_of_iIndepFun_factor hK_indep hKm S
      (fun _ _ h ↦ sym2_subset_disjoint h) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(c)** (`\label{exa1}`): countermonotonic Erdős–Rényi model with fair orientation
coins. -/
theorem exa1_c [IsProbabilityMeasure P] {J K : Sym2 ℕ → Ω → ℕ}
    (hJm : ∀ q, Measurable (J q)) (hKm : ∀ q, Measurable (K q))
    (hJ01 : ∀ q ω, J q ω = 0 ∨ J q ω = 1) (hK01 : ∀ q ω, K q ω = 0 ∨ K q ω = 1)
    (hindep : iIndepFun (Sum.elim J K) P) (hJp : ∀ q, P.real {ω | J q ω = 1} = 1 / 2)
    {pK : ℝ} (hKp : ∀ q, P.real {ω | K q ω = 1} = pK) :
    IsLossIndicators (countermonotonicErdosRenyiLossIndicators J K) ∧
      TauCeti.Probability.JointlyExchangeable P (countermonotonicErdosRenyiLossIndicators J K) ∧
      TauCeti.Probability.JointlyDissociated P (countermonotonicErdosRenyiLossIndicators J K) := by
  let ι := Sym2 ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℕ := Sum.elim J K
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (q | q); exacts [hJm q, hKm q]
  have hI : IsLossIndicators (countermonotonicErdosRenyiLossIndicators J K) :=
    (isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ countermonotonicErdosRenyiLossIndicators J K p ω
      simp_rw [countermonotonicErdosRenyiLossIndicators_apply]; split_ifs
      · exact (hJm _).mul (hKm _)
      · exact (measurable_const.sub (hJm _)).mul (hKm _)
      · exact measurable_const,
      fun p ω ↦ by
        by_cases h1 : p.1 < p.2
        · simpa [h1] using mul_zero_or_one (hJ01 _ ω) (hK01 _ ω)
        · by_cases h2 : p.2 < p.1
          · simpa [h1, h2] using mul_zero_or_one (one_sub_zero_or_one (hJ01 _ ω)) (hK01 _ ω)
          · simp [h1, h2]⟩
  refine ⟨hI, ?_, ?_⟩
  · let Φ : (ι → ℕ) → ℕ × ℕ → ℕ := fun y p ↦
      if p.1 < p.2 then y (Sum.inl s(p.1, p.2)) * y (Sum.inr s(p.1, p.2))
      else if p.2 < p.1 then (1 - y (Sum.inl s(p.1, p.2))) * y (Sum.inr s(p.1, p.2)) else 0
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      dsimp only [Φ]; split_ifs
      · exact (measurable_pi_apply _).mul (measurable_pi_apply _)
      · exact (measurable_const.sub (measurable_pi_apply _)).mul (measurable_pi_apply _)
      · exact measurable_const
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr (Sym2.equivCongr σ) (Sym2.equivCongr σ)
    let g : ι → ℕ → ℕ
      | Sum.inl q => fun x ↦ if flipsOrder σ q then 1 - x else x
      | Sum.inr _ => fun x ↦ x
    have hg : ∀ x : ι, Measurable (g x) := fun _ ↦ measurable_of_countable _
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ g x (Y (τ x) ω)) (Y x) P P := by
      rintro (q | q)
      · refine identDistrib_zero_one ((hg (Sum.inl q)).comp (hYm (τ (Sum.inl q)))) (hYm (Sum.inl q))
          (fun ω ↦ ?_) (hJ01 q) ?_
        · dsimp [g, τ, Y]; split_ifs
          · exact one_sub_zero_or_one (hJ01 _ ω)
          · exact hJ01 _ ω
        · dsimp only [g, τ, Y]
          rw [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inl]
          split_ifs
          · rw [one_sub_measureReal_eq (hJm _) (hJ01 _), hJp _, hJp q]; norm_num
          · exact (hJp _).trans (hJp q).symm
      · exact identDistrib_zero_one (hKm _) (hKm q) (hK01 _) (hK01 q) ((hKp _).trans (hKp q).symm)
    refine ⟨τ, g, hg, hid, fun p ω ↦ ?_⟩
    simpa [Φ, g, τ, Y] using countermonotonic_perm_eq σ
      (J (Sym2.equivCongr σ s(p.1, p.2)) ω) (K (Sym2.equivCongr σ s(p.1, p.2)) ω) (hJ01 _ ω) p
  · let S : Set ℕ → Set ι := fun A ↦
      Sum.inl '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A} ∪ Sum.inr '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let memS (f : ℕ → ℕ) (p : ℕ × ℕ) : ∀ z ∈ s(f p.1, f p.2), z ∈ Set.range f :=
      fun z hz ↦ by rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 < f p.2 then
        v ⟨Sum.inl s(f p.1, f p.2), Or.inl ⟨_, memS f p, rfl⟩⟩ *
          v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨_, memS f p, rfl⟩⟩
      else if f p.2 < f p.1 then
        (1 - v ⟨Sum.inl s(f p.1, f p.2), Or.inl ⟨_, memS f p, rfl⟩⟩) *
          v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨_, memS f p, rfl⟩⟩
      else 0
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      dsimp only [ψ]; split_ifs
      · exact (measurable_pi_apply _).mul (measurable_pi_apply _)
      · exact (measurable_const.sub (measurable_pi_apply _)).mul (measurable_pi_apply _)
      · exact measurable_const
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image (sym2_subset_disjoint h) (sym2_subset_disjoint h))
      ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(d)** (`\label{exa1}`): Erdős–Rényi model with diagonal infections. -/
theorem exa1_d [IsProbabilityMeasure P] {J : ℕ → Ω → ℕ} {K : Sym2 ℕ → Ω → ℕ}
    (hJm : ∀ i, Measurable (J i)) (hKm : ∀ q, Measurable (K q))
    (hJ01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1) (hK01 : ∀ q ω, K q ω = 0 ∨ K q ω = 1)
    (hindep : iIndepFun (Sum.elim J K) P) {pJ pK : ℝ}
    (hJp : ∀ i, P.real {ω | J i ω = 1} = pJ) (hKp : ∀ q, P.real {ω | K q ω = 1} = pK) :
    IsLossIndicators (erdosRenyiWithInfectionsLossIndicators J K) ∧
      TauCeti.Probability.JointlyExchangeable P (erdosRenyiWithInfectionsLossIndicators J K) ∧
      TauCeti.Probability.JointlyDissociated P (erdosRenyiWithInfectionsLossIndicators J K) := by
  let ι := ℕ ⊕ Sym2 ℕ
  let Y : ι → Ω → ℕ := Sum.elim J K
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (i | q); exacts [hJm i, hKm q]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ erdosRenyiWithInfectionsLossIndicators J K p ω
      simp_rw [erdosRenyiWithInfectionsLossIndicators_apply]
      split_ifs; exacts [hJm p.1, hKm s(p.1, p.2)],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simpa [hp] using hJ01 p.1 ω
      · simpa [hp] using hK01 s(p.1, p.2) ω⟩, ?_, ?_⟩
  · let Φ : (ι → ℕ) → ℕ × ℕ → ℕ := fun y p ↦
      if p.1 = p.2 then y (Sum.inl p.1) else y (Sum.inr s(p.1, p.2))
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      by_cases hp : p.1 = p.2 <;> simp [Φ, hp, measurable_pi_apply]
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr σ (Sym2.equivCongr σ)
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ Y (τ x) ω) (Y x) P P := by
      rintro (i | q)
      · exact identDistrib_zero_one (hJm _) (hJm i) (hJ01 _) (hJ01 i) ((hJp _).trans (hJp i).symm)
      · exact identDistrib_zero_one (hKm _) (hKm q) (hK01 _) (hK01 q) ((hKp _).trans (hKp q).symm)
    exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, hid,
      fun p ω ↦ by simp [Φ, τ, σ.injective.eq_iff]⟩
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' {q : Sym2 ℕ | ∀ z ∈ q, z ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if f p.1 = f p.2 then v ⟨Sum.inl (f p.1), Or.inl ⟨_, ⟨p.1, rfl⟩, rfl⟩⟩
      else v ⟨Sum.inr s(f p.1, f p.2), Or.inr ⟨s(f p.1, f p.2), fun z hz ↦ by
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> exact ⟨_, rfl⟩, rfl⟩⟩
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp, measurable_pi_apply]
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image h (sym2_subset_disjoint h)) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 4(e)** (`\label{exa1}`): contagion model `I_{i,i} = J_i`, `I_{i,j} = J_j K_{i,j}`
(`i ≠ j`). -/
theorem exa1_e [IsProbabilityMeasure P] {J : ℕ → Ω → ℕ} {K : ℕ × ℕ → Ω → ℕ}
    (hJm : ∀ i, Measurable (J i)) (hKm : ∀ p : ℕ × ℕ, p.1 ≠ p.2 → Measurable (K p))
    (hJ01 : ∀ i ω, J i ω = 0 ∨ J i ω = 1)
    (hK01 : ∀ (p : ℕ × ℕ) (ω : Ω), p.1 ≠ p.2 → K p ω = 0 ∨ K p ω = 1)
    (hindep : iIndepFun (Sum.elim J (fun q : {p : ℕ × ℕ // p.1 ≠ p.2} ↦ K q.1)) P)
    {pJ pK : ℝ} (hJp : ∀ i, P.real {ω | J i ω = 1} = pJ)
    (hKp : ∀ (p : ℕ × ℕ), p.1 ≠ p.2 → P.real {ω | K p ω = 1} = pK) :
    IsLossIndicators (contagionLossIndicators J K) ∧
      TauCeti.Probability.JointlyExchangeable P (contagionLossIndicators J K) ∧
      TauCeti.Probability.JointlyDissociated P (contagionLossIndicators J K) := by
  let Off := {p : ℕ × ℕ // p.1 ≠ p.2}
  let ι := ℕ ⊕ Off
  let Y : ι → Ω → ℕ := Sum.elim J (fun q : Off ↦ K q.1)
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (i | ⟨p, hp⟩); exacts [hJm i, hKm p hp]
  refine ⟨(isLossIndicators_def _).mpr ⟨fun p ↦ by
      change Measurable fun ω ↦ contagionLossIndicators J K p ω
      simp_rw [contagionLossIndicators_apply]; split_ifs with hp
      exacts [hJm p.1, (hJm p.2).mul (hKm p hp)],
    fun p ω ↦ by
      by_cases hp : p.1 = p.2
      · simpa [hp] using hJ01 p.1 ω
      · simpa [hp] using mul_zero_or_one (hJ01 p.2 ω) (hK01 p ω hp)⟩, ?_, ?_⟩
  · let Φ : (ι → ℕ) → ℕ × ℕ → ℕ := fun y p ↦
      if hp : p.1 = p.2 then y (Sum.inl p.1) else y (Sum.inl p.2) * y (Sum.inr ⟨p, hp⟩)
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ by
      dsimp only [Φ]; split_ifs
      exacts [measurable_pi_apply _, (measurable_pi_apply _).mul (measurable_pi_apply _)]
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ
      (fun p ω ↦ by by_cases hp : p.1 = p.2 <;> simp [Φ, hp]) fun σ ↦ ?_
    let eOff : Off ≃ Off :=
      { toFun := fun q ↦ ⟨(σ q.1.1, σ q.1.2), σ.injective.ne q.2⟩
        invFun := fun q ↦ ⟨(σ.symm q.1.1, σ.symm q.1.2), σ.symm.injective.ne q.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
    let τ : ι ≃ ι := Equiv.sumCongr σ eOff
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ Y (τ x) ω) (Y x) P P := by
      rintro (i | ⟨p, hp⟩)
      · exact identDistrib_zero_one (hJm _) (hJm i) (hJ01 _) (hJ01 i) ((hJp _).trans (hJp i).symm)
      · exact identDistrib_zero_one (hKm _ (eOff ⟨p, hp⟩).2) (hKm p hp)
          (fun ω ↦ hK01 _ ω (eOff ⟨p, hp⟩).2) (fun ω ↦ hK01 p ω hp)
          ((hKp _ (eOff ⟨p, hp⟩).2).trans (hKp p hp).symm)
    refine ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, hid, fun p ω ↦ ?_⟩
    by_cases hp : p.1 = p.2
    · simp [Φ, τ, hp]
    · simp [Φ, τ, eOff, hp, σ.injective.ne hp]
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' {q : Off | q.1.1 ∈ A ∧ q.1.2 ∈ A}
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℕ) → ℕ × ℕ → ℕ := fun f v p ↦
      if hp : f p.1 = f p.2 then v ⟨Sum.inl (f p.1), Or.inl ⟨_, ⟨p.1, rfl⟩, rfl⟩⟩
      else v ⟨Sum.inl (f p.2), Or.inl ⟨_, ⟨p.2, rfl⟩, rfl⟩⟩ *
        v ⟨Sum.inr ⟨(f p.1, f p.2), hp⟩, Or.inr ⟨_, ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, rfl⟩⟩
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦ by
      dsimp only [ψ]; split_ifs
      exacts [measurable_pi_apply _, (measurable_pi_apply _).mul (measurable_pi_apply _)]
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S (fun A B hAB ↦
      disjoint_sum_image hAB
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ Set.disjoint_left.mp hAB h1.1 h2.1))
      ψ hψ fun f p ω ↦ by by_cases hp : f p.1 = f p.2 <;> simp [ψ, hp]

/-- Concrete inhabited realizations of all five specifications in Example 4 (`\label{exa1}` a–e). -/
theorem exists_exa1_realizations {pJ pK : ℝ} (hpJ0 : 0 ≤ pJ) (hpJ1 : pJ ≤ 1)
    (hpK0 : 0 ≤ pK) (hpK1 : pK ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ia Ib Ic Id Ie : ℕ × ℕ → Ω → ℕ),
      (IsLossIndicators Ia ∧ TauCeti.Probability.JointlyExchangeable P Ia ∧
        TauCeti.Probability.JointlyDissociated P Ia) ∧
      (IsLossIndicators Ib ∧ TauCeti.Probability.JointlyExchangeable P Ib ∧
        TauCeti.Probability.JointlyDissociated P Ib) ∧
      (IsLossIndicators Ic ∧ TauCeti.Probability.JointlyExchangeable P Ic ∧
        TauCeti.Probability.JointlyDissociated P Ic) ∧
      (IsLossIndicators Id ∧ TauCeti.Probability.JointlyExchangeable P Id ∧
        TauCeti.Probability.JointlyDissociated P Id) ∧
      (IsLossIndicators Ie ∧ TauCeti.Probability.JointlyExchangeable P Ie ∧
        TauCeti.Probability.JointlyDissociated P Ie) := by
  let ι := ℕ ⊕ Sym2 ℕ ⊕ Sym2 ℕ ⊕ ℕ × ℕ
  let μ : ι → Measure ℕ
    | Sum.inl _ => bernoulliNat pJ hpJ0 hpJ1
    | Sum.inr (Sum.inl _) => bernoulliNat pK hpK0 hpK1
    | Sum.inr (Sum.inr (Sum.inl _)) => bernoulliNat (1 / 2) (by norm_num) (by norm_num)
    | Sum.inr (Sum.inr (Sum.inr _)) => bernoulliNat pK hpK0 hpK1
  have hμ : ∀ q, IsProbabilityMeasure (μ q) := fun q ↦ by
    rcases q with _ | _ | _ | _ <;> dsimp [μ, bernoulliNat] <;> infer_instance
  let Ω := ι → ℕ
  let P : Measure Ω := Measure.infinitePi μ
  let bit (q : ι) (ω : Ω) : ℕ := if ω q = 1 then 1 else 0
  have hbm : ∀ q, Measurable (bit q) := fun q ↦
    (measurable_of_countable (fun m : ℕ ↦ if m = 1 then 1 else 0)).comp (measurable_pi_apply q)
  have hb01 : ∀ q ω, bit q ω = 0 ∨ bit q ω = 1 := fun q ω ↦ by
    by_cases h : ω q = 1 <;> simp [bit, h]
  have hbind : iIndepFun bit P := (TauCeti.Probability.iIndepFun_eval_infinitePi μ).comp
    (fun _ (m : ℕ) ↦ if m = 1 then 1 else 0) (fun _ ↦ measurable_of_countable _)
  have hbprob : ∀ q : ι, P.real {ω | bit q ω = 1} = match q with
      | Sum.inl _ => pJ | Sum.inr (Sum.inl _) => pK
      | Sum.inr (Sum.inr (Sum.inl _)) => 1 / 2 | Sum.inr (Sum.inr (Sum.inr _)) => pK := fun q ↦ by
    rw [show {ω : Ω | bit q ω = 1} = Function.eval q ⁻¹' {1} by ext ω; simp [bit],
      measureReal_def, ← Measure.map_apply (measurable_pi_apply q) (measurableSet_singleton 1),
      Measure.infinitePi_map_eval μ q]
    rcases q with _ | _ | _ | _ <;> simp [μ, bernoulliNat_singleton_one, hpJ0, hpK0]
  let J : ℕ → Ω → ℕ := fun i ↦ bit (Sum.inl i)
  let Ksym : Sym2 ℕ → Ω → ℕ := fun q ↦ bit (Sum.inr (Sum.inl q))
  let Jcoin : Sym2 ℕ → Ω → ℕ := fun q ↦ bit (Sum.inr (Sum.inr (Sum.inl q)))
  let Kpair : ℕ × ℕ → Ω → ℕ := fun p ↦ bit (Sum.inr (Sum.inr (Sum.inr p)))
  have hind_c : iIndepFun (Sum.elim Jcoin Ksym) P := by
    let f : Sym2 ℕ ⊕ Sym2 ℕ → ι
      | Sum.inl q => Sum.inr (Sum.inr (Sum.inl q)) | Sum.inr q => Sum.inr (Sum.inl q)
    convert hbind.precomp (fun a b h ↦ by
      rcases a with a | a <;> rcases b with b | b <;> cases h <;> rfl :
      Function.Injective f) using 1
    ext (q | q) ω <;> rfl
  have hind_d : iIndepFun (Sum.elim J Ksym) P := by
    let f : ℕ ⊕ Sym2 ℕ → ι | Sum.inl i => Sum.inl i | Sum.inr q => Sum.inr (Sum.inl q)
    convert hbind.precomp (fun a b h ↦ by
      rcases a with a | a <;> rcases b with b | b <;> cases h <;> rfl :
      Function.Injective f) using 1
    ext (i | q) ω <;> rfl
  have hind_e : iIndepFun (Sum.elim J (fun q : {p : ℕ × ℕ // p.1 ≠ p.2} ↦ Kpair q.1)) P := by
    let f : ℕ ⊕ {p : ℕ × ℕ // p.1 ≠ p.2} → ι
      | Sum.inl i => Sum.inl i | Sum.inr q => Sum.inr (Sum.inr (Sum.inr q.1))
    have hfinj : Function.Injective f := by
      rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inr_ne_inl
      · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))
    convert hbind.precomp hfinj using 1
    ext (i | q) ω <;> rfl
  exact ⟨Ω, inferInstance, P, inferInstance, standardLossIndicators J,
    erdosRenyiLossIndicators Ksym, countermonotonicErdosRenyiLossIndicators Jcoin Ksym,
    erdosRenyiWithInfectionsLossIndicators J Ksym, contagionLossIndicators J Kpair,
    exa1_a (fun i ↦ hbm _) (fun i ↦ hb01 _) (hbind.precomp Sum.inl_injective) (fun i ↦ hbprob _),
    exa1_b (fun q ↦ hbm _) (fun q ↦ hb01 _)
      (hbind.precomp (Sum.inr_injective.comp Sum.inl_injective)) (fun q ↦ hbprob _),
    exa1_c (fun q ↦ hbm _) (fun q ↦ hbm _) (fun q ↦ hb01 _) (fun q ↦ hb01 _) hind_c
      (fun q ↦ hbprob _) (fun q ↦ hbprob _),
    exa1_d (fun i ↦ hbm _) (fun q ↦ hbm _) (fun i ↦ hb01 _) (fun q ↦ hb01 _) hind_d
      (fun i ↦ hbprob _) (fun q ↦ hbprob _),
    exa1_e (fun i ↦ hbm _) (fun p _ ↦ hbm _) (fun i ↦ hb01 _) (fun p ω _ ↦ hb01 _ ω) hind_e
      (fun i ↦ hbprob _) (fun p _ ↦ hbprob _)⟩

end Example1

/-! ## Example 5 (`\label{exa2}`): Conditional Loss Expenditure Specifications -/
section Example2

variable {Ω : Type*}

/-- **Example 5(b)** (`\label{exa2}`): comonotonic conditional loss expenditures `Z_{i,j} =
h(Ztilde_j)`. -/
def comonotonicLossExpenditures (h : ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℝ :=
  h (Ztilde p.2 ω)

/-- Evaluation identity for `comonotonicLossExpenditures`. -/
@[simp] theorem comonotonicLossExpenditures_apply (h : ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ)
    (p : ℕ × ℕ) (ω : Ω) : comonotonicLossExpenditures h Ztilde p ω = h (Ztilde p.2 ω) := by rfl

/-- **Example 5(c)** (`\label{exa2}`): bivariate conditional loss expenditures `Z_{i,j} =
h(Ztilde_j, ε_{i,j})`. -/
def bivariateLossExpenditures (h : ℝ → ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ)
    (ε : ℕ × ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℝ :=
  h (Ztilde p.2 ω) (ε p ω)

/-- Evaluation identity for `bivariateLossExpenditures`. -/
@[simp] theorem bivariateLossExpenditures_apply (h : ℝ → ℝ → ℝ) (Ztilde : ℕ → Ω → ℝ)
    (ε : ℕ × ℕ → Ω → ℝ) (p : ℕ × ℕ) (ω : Ω) :
    bivariateLossExpenditures h Ztilde ε p ω = h (Ztilde p.2 ω) (ε p ω) := by rfl

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **Example 5(a)** (`\label{exa2}`): i.i.d. nonnegative measurable conditional loss
expenditures. -/
theorem exa2_a [IsProbabilityMeasure P] {Z : ℕ × ℕ → Ω → ℝ}
    (hZm : ∀ p, Measurable (Z p)) (hZ0 : ∀ p ω, 0 ≤ Z p ω)
    (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P) :
    IsLossExpenditures Z ∧ TauCeti.Probability.JointlyExchangeable P Z ∧
      TauCeti.Probability.JointlyDissociated P Z :=
  have := (inferInstance : IsProbabilityMeasure P)
  ⟨(isLossExpenditures_def Z).mpr ⟨hZm, hZ0⟩,
    TauCeti.Probability.jointlyExchangeable_of_iIndepFun_identDistrib hZ_indep hZ_ident,
    (TauCeti.Probability.separatelyDissociated_of_iIndepFun hZ_indep hZm).jointlyDissociated⟩

/-- **Example 5(b)** (`\label{exa2}`): comonotonic conditional loss expenditures `Z_{i,j} =
h(Ztilde_j)`. -/
theorem exa2_b [IsProbabilityMeasure P] {h : ℝ → ℝ} (hm : Measurable h)
    (h0 : ∀ x, 0 ≤ x → 0 ≤ h x) {Ztilde : ℕ → Ω → ℝ}
    (hZm : ∀ j, Measurable (Ztilde j)) (hZ0 : ∀ j ω, 0 ≤ Ztilde j ω)
    (hZ_indep : iIndepFun Ztilde P) (hZ_ident : ∀ j, IdentDistrib (Ztilde j) (Ztilde 0) P P) :
    IsLossExpenditures (comonotonicLossExpenditures h Ztilde) ∧
      TauCeti.Probability.JointlyExchangeable P (comonotonicLossExpenditures h Ztilde) ∧
      TauCeti.Probability.JointlyDissociated P (comonotonicLossExpenditures h Ztilde) := by
  have := (inferInstance : IsProbabilityMeasure P)
  refine ⟨(isLossExpenditures_def (comonotonicLossExpenditures h Ztilde)).mpr
      ⟨fun p ↦ hm.comp (hZm p.2), fun p ω ↦ h0 _ (hZ0 p.2 ω)⟩, ?_, ?_⟩
  · let Φ : (ℕ → ℝ) → ℕ × ℕ → ℝ := fun y p ↦ h (y p.2)
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦ hm.comp (measurable_pi_apply p.2)
    refine jointlyExchangeable_of_iIndepFun_post hZ_indep hZm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦
      ⟨σ, fun _ ↦ id, fun _ ↦ measurable_id,
        fun j ↦ (hZ_ident (σ j)).trans (hZ_ident j).symm, fun _ _ ↦ rfl⟩
  · let ψ : ∀ f : ℕ → ℕ, (Set.range f → ℝ) → ℕ × ℕ → ℝ := fun f v p ↦ h (v ⟨f p.2, p.2, rfl⟩)
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦
      Measurable.of_eval fun p ↦ hm.comp (measurable_pi_apply (⟨f p.2, p.2, rfl⟩ : Set.range f))
    exact jointlyDissociated_of_iIndepFun_factor hZ_indep hZm (fun A ↦ A)
      (fun _ _ hdisj ↦ hdisj) ψ hψ fun _ _ _ ↦ rfl

/-- **Example 5(c)** (`\label{exa2}`): bivariate conditional loss expenditures `Z_{i,j} =
h(Ztilde_j, ε_{i,j})`. -/
theorem exa2_c [IsProbabilityMeasure P] {h : ℝ → ℝ → ℝ} (hm : Measurable (Function.uncurry h))
    (h0 : ∀ x, 0 ≤ x → ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x y)
    {Ztilde : ℕ → Ω → ℝ} (hZm : ∀ j, Measurable (Ztilde j)) (hZ0 : ∀ j ω, 0 ≤ Ztilde j ω)
    {ε : ℕ × ℕ → Ω → ℝ} (hεm : ∀ p, Measurable (ε p))
    (hε01 : ∀ p ω, ε p ω ∈ Set.Icc (0 : ℝ) 1) (hindep : iIndepFun (Sum.elim Ztilde ε) P)
    (hZ_ident : ∀ j, IdentDistrib (Ztilde j) (Ztilde 0) P P)
    (hε_ident : ∀ p, IdentDistrib (ε p) (ε (0, 0)) P P) :
    IsLossExpenditures (bivariateLossExpenditures h Ztilde ε) ∧
      TauCeti.Probability.JointlyExchangeable P (bivariateLossExpenditures h Ztilde ε) ∧
      TauCeti.Probability.JointlyDissociated P (bivariateLossExpenditures h Ztilde ε) := by
  have := (inferInstance : IsProbabilityMeasure P)
  let ι := ℕ ⊕ ℕ × ℕ
  let Y : ι → Ω → ℝ := Sum.elim Ztilde ε
  have hYm : ∀ x : ι, Measurable (Y x) := by rintro (j | p); exacts [hZm j, hεm p]
  refine ⟨(isLossExpenditures_def (bivariateLossExpenditures h Ztilde ε)).mpr
      ⟨fun p ↦ hm.comp ((hZm p.2).prodMk (hεm p)),
        fun p ω ↦ h0 _ (hZ0 p.2 ω) _ (hε01 p ω)⟩, ?_, ?_⟩
  · let Φ : (ι → ℝ) → ℕ × ℕ → ℝ := fun y p ↦ Function.uncurry h (y (Sum.inl p.2), y (Sum.inr p))
    have hΦ : Measurable Φ := Measurable.of_eval fun p ↦
      hm.comp ((measurable_pi_apply (Sum.inl p.2)).prodMk (measurable_pi_apply (Sum.inr p)))
    refine jointlyExchangeable_of_iIndepFun_post hindep hYm Φ hΦ (fun _ _ ↦ rfl) fun σ ↦ ?_
    let τ : ι ≃ ι := Equiv.sumCongr σ (Equiv.prodCongr σ σ)
    have hid : ∀ x : ι, IdentDistrib (fun ω ↦ Y (τ x) ω) (Y x) P P := by
      rintro (j | p)
      · exact (hZ_ident (σ j)).trans (hZ_ident j).symm
      · exact (hε_ident (σ p.1, σ p.2)).trans (hε_ident p).symm
    exact ⟨τ, fun _ ↦ id, fun _ ↦ measurable_id, hid, fun _ _ ↦ rfl⟩
  · let S : Set ℕ → Set ι := fun A ↦ Sum.inl '' A ∪ Sum.inr '' (A ×ˢ A)
    let ψ : ∀ f : ℕ → ℕ, (S (Set.range f) → ℝ) → ℕ × ℕ → ℝ := fun f v p ↦
      Function.uncurry h (v ⟨Sum.inl (f p.2), Or.inl ⟨_, ⟨p.2, rfl⟩, rfl⟩⟩,
        v ⟨Sum.inr (f p.1, f p.2), Or.inr ⟨_, ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩, rfl⟩⟩)
    have hψ : ∀ f : ℕ → ℕ, Measurable (ψ f) := fun f ↦ Measurable.of_eval fun p ↦
      hm.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
    exact jointlyDissociated_of_iIndepFun_factor hindep hYm S
      (fun _ _ h ↦ disjoint_sum_image h (Set.disjoint_prod.mpr (Or.inl h))) ψ hψ fun _ _ _ ↦ rfl

end Example2

/-! ## Example 6 (Section `\label{number}`): Counting Process Specifications -/
section Example3

variable {Ω : Type*}

/-- **Example 6(a)** (Section `\label{number}`, Constant post-zero counting process): `N t ω =
if t = 0 then 0 else m`
satisfies `IsCountingProcess` and `Assumption3`. -/
theorem exa3_a [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (m : ℕ) :
    let N : ℝ≥0 → Ω → ℕ := fun t _ ↦ if t = 0 then 0 else m
    IsCountingProcess N ∧ Assumption3 P N := by
  intro N
  refine ⟨(isCountingProcess_def N).mpr ⟨fun _ ↦ measurable_const, fun _ ↦ by simp [N],
    fun _ s t hst ↦ ?_⟩, (assumption3_def P N).mpr fun t ↦ ?_⟩
  · by_cases hs : s = 0
    · simp [N, hs]
    · have ht : t ≠ 0 := fun ht0 ↦ hs (le_antisymm (ht0 ▸ hst) zero_le)
      simp [N, hs, ht]
  · simpa [N] using (memLp_const (if t = 0 then (0 : ℝ) else m) :
      MemLp (fun _ : Ω ↦ if t = 0 then (0 : ℝ) else m) 2 P)

/-- **Example 6(a)** (Section `\label{number}`, Zero counting process): `N ≡ 0` satisfies
`IsCountingProcess` and
`Assumption3`. -/
theorem exa3_a_zero [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] :
    let N : ℝ≥0 → Ω → ℕ := fun _ _ ↦ 0
    IsCountingProcess N ∧ Assumption3 P N := by
  simpa using exa3_a P 0

/-- Renewal counting process normalized at `t = 0` (`N 0 ω = 0` everywhere, right-constant paths).
-/
@[expose] noncomputable def poissonRenewalCount (E : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℕ :=
  TauCeti.Probability.renewalCountNat E t ω - TauCeti.Probability.renewalCountNat E 0 ω

/-- Evaluation identity for `poissonRenewalCount`. -/
@[simp] theorem poissonRenewalCount_apply (E : ℕ → Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    poissonRenewalCount E t ω =
      TauCeti.Probability.renewalCountNat E t ω - TauCeti.Probability.renewalCountNat E 0 ω := rfl

private lemma iIndepFun_snoc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {D : Fin (n + 1) → Ω → ℕ} (hinit : iIndepFun (fun i : Fin n ↦ D i.castSucc) P)
    (hlast : IndepFun (D (Fin.last n)) (fun ω (i : Fin n) ↦ D i.castSucc ω) P) :
    iIndepFun D P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  let S' : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.castSucc ∈ S
  by_cases hmem : Fin.last n ∈ S
  · have hS_eq : (⋂ i ∈ S, D i ⁻¹' sets i) = (D (Fin.last n) ⁻¹' sets (Fin.last n)) ∩
        ((fun ω (j : Fin n) ↦ D j.castSucc ω) ⁻¹' {x | ∀ j ∈ S', x j ∈ sets j.castSucc}) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, S',
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h (Fin.last n) hmem, fun j hj ↦ h j.castSucc hj⟩,
        fun ⟨hl, hi⟩ i hiS ↦ Fin.lastCases (fun _ ↦ hl) (fun j hj ↦ hi j hj) i hiS⟩
    rw [hS_eq, hlast.measure_inter_preimage_eq_mul (sets (Fin.last n)) _
      MeasurableSet.of_discrete MeasurableSet.of_discrete,
      show (fun ω (j : Fin n) ↦ D j.castSucc ω) ⁻¹' {x | ∀ j ∈ S', x j ∈ sets j.castSucc} =
        ⋂ j ∈ S', D j.castSucc ⁻¹' sets j.castSucc by ext ω; simp,
      hinit.measure_inter_preimage_eq_mul S' fun _ _ ↦ MeasurableSet.of_discrete,
      ← Finset.mul_prod_erase S (fun i ↦ P (D i ⁻¹' sets i)) hmem]
    congr 1; refine Finset.prod_bij (fun j _ ↦ j.castSucc)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, by simpa [S'] using hj⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (Finset.mem_erase.mp hi).1
    exact ⟨j, by simpa [S'] using (Finset.mem_erase.mp hi).2, rfl⟩
  · rw [show (⋂ i ∈ S, D i ⁻¹' sets i) = ⋂ j ∈ S', D j.castSucc ⁻¹' sets j.castSucc by
        ext ω; simp only [Set.mem_iInter, Set.mem_preimage, S', Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h j hj ↦ h j.castSucc hj, fun h i hi ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun heq ↦ hmem (heq ▸ hi)); exact h j hi⟩,
      hinit.measure_inter_preimage_eq_mul S' fun _ _ ↦ MeasurableSet.of_discrete]
    refine Finset.prod_bij (fun j _ ↦ j.castSucc) (fun j hj ↦ by simpa [S'] using hj)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective n h) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun heq ↦ hmem (heq ▸ hi))
    exact ⟨j, by simpa [S'] using hi, rfl⟩

private lemma hasIndepIncrements_renewalCountNat [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hEm : ∀ n, Measurable (E n)) (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    HasIndepIncrements (TauCeti.Probability.renewalCountNat E) P := by
  have := hE_indep.isProbabilityMeasure
  intro n; induction n with
  | zero => intro _ _; exact iIndepFun.of_subsingleton
  | succ n ih =>
    intro t ht; let s : ℝ≥0 := t (Fin.last n).castSucc
    have hfuture := TauCeti.Probability.indepFun_renewalCountNat_future_history_of_expMeasure
      hEm hE_indep hE_law s
    let f : (ℝ≥0 → ℕ) → ℕ := fun u ↦ u (t (Fin.last (n + 1)) - s)
    let g : (Set.Iic s → ℕ) → Fin n → ℕ := fun v i ↦
      v ⟨t i.castSucc.succ, ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))⟩ -
      v ⟨t i.castSucc.castSucc, ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))⟩
    have hg : Measurable g := measurable_pi_iff.mpr fun i : Fin n ↦
      (measurable_pi_apply (⟨t i.castSucc.succ,
        ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))⟩ : Set.Iic s)).sub
        (measurable_pi_apply (⟨t i.castSucc.castSucc,
          ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.castSucc))⟩ : Set.Iic s))
    have hcomp := hfuture.comp (measurable_pi_apply (t (Fin.last (n + 1)) - s) : Measurable f) hg
    rw [show f ∘ (fun ω u ↦ TauCeti.Probability.renewalCountNat E (s + u) ω -
          TauCeti.Probability.renewalCountNat E s ω) =
        fun ω ↦ TauCeti.Probability.renewalCountNat E (t (Fin.last (n + 1))) ω -
          TauCeti.Probability.renewalCountNat E s ω by
      ext ω; dsimp only [Function.comp_apply, f,
        s]; rw [add_tsub_cancel_of_le (ht (Fin.le_last _))]]
      at hcomp
    exact iIndepFun_snoc (ih (fun i ↦ t i.castSucc) fun _ _ hij ↦
      ht (Fin.castSucc_le_castSucc_iff.mpr hij)) hcomp

private lemma ae_renewalCountNat_zero_of_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (hE_indep : iIndepFun E P)
    (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    ∀ᵐ ω ∂P, TauCeti.Probability.renewalCountNat E 0 ω = 0 := by
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hE_indep hE_law,
    TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hE_law 0)] with ω htop hpos
  exact (TauCeti.Probability.renewalCountNat_eq_iff htop).mpr
    ⟨by simp [TauCeti.Probability.arrival_zero],
      by simpa [TauCeti.Probability.arrival_succ, TauCeti.Probability.arrival_zero] using hpos⟩

/-- **Example 6(b)** (Section `\label{number}`, Poisson process from exponential interarrivals):
`poissonRenewalCount E`
is a counting process and a rate-`r` homogeneous Poisson process, satisfies `Assumption3`, and
obeys `N(t) / t → r` a.s. and `N(t) → ∞` a.s. -/
theorem exa3_b_of_expMeasure [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → Ω → ℝ≥0} {r : ℝ≥0} (_hr : 0 < r) (hEm : ∀ n, Measurable (E n))
    (hE_indep : iIndepFun E P) (hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure r) P) :
    let N := poissonRenewalCount E
    IsCountingProcess N ∧ IsHomogeneousPoissonProcess P N r ∧ Assumption3 P N ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (N t ω : ℝ) / (t : ℝ)) atTop (𝓝 (r : ℝ))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop) := by
  intro N; have := hE_indep.isProbabilityMeasure
  have hae0 := ae_renewalCountNat_zero_of_expMeasure hE_indep hE_law
  have hae_eq : ∀ t : ℝ≥0, N t =ᵐ[P] TauCeti.Probability.renewalCountNat E t := fun t ↦
    hae0.mono fun ω hω ↦ by simp [N, hω]
  have hcount : IsCountingProcess N := (isCountingProcess_def N).mpr
    ⟨fun t ↦ (TauCeti.Probability.measurable_renewalCountNat hEm t).sub
      (TauCeti.Probability.measurable_renewalCountNat hEm 0), fun ω ↦ tsub_self _,
      fun ω _ _ hst ↦ Nat.sub_le_sub_right (TauCeti.Probability.monotone_renewalCountNat E ω hst) _⟩
  have hindep_N : HasIndepIncrements N P := fun n t ht ↦
    (hasIndepIncrements_renewalCountNat hEm hE_indep hE_law n t ht).congr fun i ↦ by
      filter_upwards [hae_eq (t i.succ), hae_eq (t i.castSucc)] with ω h1 h2; simp [h1, h2]
  have hsub_law : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (r * (t - s))) P := fun s t hst ↦ by
    have hlaw0 := TauCeti.Probability.hasLaw_renewalCountNat_sub_poissonMeasure
      hEm hE_indep hE_law s (t - s)
    rw [add_tsub_cancel_of_le hst] at hlaw0
    exact hlaw0.congr (by filter_upwards [hae_eq t, hae_eq s] with ω h1 h2; simp [h1, h2])
  have hpois : IsHomogeneousPoissonProcess P N r :=
    (isHomogeneousPoissonProcess_def P N r).mpr ⟨hcount, hindep_N, hsub_law⟩
  refine ⟨hcount, hpois, hpois.assumption3, ?_, ?_⟩
  · filter_upwards [TauCeti.Probability.ae_tendsto_renewalCountNat_div_of_expMeasure
      (fun _ _ hij ↦ hE_indep.indepFun hij) hE_law, hae0] with ω hdiv h0
    exact hdiv.congr' (Eventually.of_forall fun t ↦ by simp [N, h0])
  · filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure hE_indep hE_law,
      hae0] with ω htop h0
    exact (TauCeti.Probability.tendsto_renewalCountNat_atTop htop).congr'
      (Eventually.of_forall fun t ↦ by simp [N, h0])

/-- **Example 6(b)** (Section `\label{number}`, General homogeneous Poisson process): any
homogeneous Poisson process `N`
with rate `r > 0` satisfies `Assumption3`, has `Poisson(r * t)` marginals, and diverges to `∞`
almost surely. -/
theorem exa3_b [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r) (hN : IsHomogeneousPoissonProcess P N r) :
    Assumption3 P N ∧ (∀ t : ℝ≥0, HasLaw (N t) (poissonMeasure (r * t)) P) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop) := by
  have := (inferInstance : IsProbabilityMeasure P)
  refine ⟨hN.assumption3, hN.hasLaw_eval, ?_⟩
  have hchar : ∀ ω : Ω, Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop ↔
      ∀ m : ℕ, ∃ k : ℕ, m ≤ N (k : ℝ≥0) ω := fun ω ↦
    ⟨fun h m ↦ by
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (tendsto_atTop.mp h m)
      exact ⟨Nat.ceil (t₀ : ℝ), ht₀ _ (by exact_mod_cast Nat.le_ceil (t₀ : ℝ))⟩,
    fun h ↦ tendsto_atTop.mpr fun m ↦ by
      obtain ⟨k, hk⟩ := h m
      exact eventually_atTop.mpr ⟨(k : ℝ≥0),
        fun t ht ↦ hk.trans (hN.isCountingProcess.monotone ω ht)⟩⟩
  have hset : {ω : Ω | ¬ Tendsto (fun t : ℝ≥0 ↦ N t ω) atTop atTop} =
      ⋃ m : ℕ, ⋂ k : ℕ, {ω : Ω | N (k : ℝ≥0) ω < m} := by
    ext ω; simp only [Set.mem_ofPred_eq, hchar ω, Set.mem_iUnion, Set.mem_iInter]
    push Not; rfl
  rw [ae_iff, hset]
  refine measure_iUnion_null fun m ↦ le_antisymm ?_ bot_le
  have hterm : ∀ j : ℕ, Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      (Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j / (Nat.factorial j : ℝ)))
      atTop (𝓝 0) := fun j ↦ by
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (Tendsto.const_mul_atTop (NNReal.coe_pos.mpr hr) tendsto_natCast_atTop_atTop)
    have hdiv : Tendsto (fun k : ℕ ↦ Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j /
        (Nat.factorial j : ℝ)) atTop (𝓝 0) := by
      simpa [mul_comm, zero_div] using hpow.div_const (Nat.factorial j : ℝ)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  have hsum_lim : ∀ n : ℕ, Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range n, ENNReal.ofReal
      (Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j / (Nat.factorial j : ℝ))) atTop (𝓝 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => simp_rw [Finset.sum_range_succ]; simpa using ih.add (hterm n)
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (hsum_lim m) fun k ↦ ?_
  calc P (⋂ n : ℕ, {ω | N (n : ℝ≥0) ω < m})
      ≤ P (N (k : ℝ≥0) ⁻¹' (Finset.range m : Set ℕ)) :=
        measure_mono fun ω hω ↦ by simpa using Set.mem_iInter.mp hω k
    _ = poissonMeasure (r * k) (Finset.range m : Set ℕ) := by
        rw [← Measure.map_apply (hN.isCountingProcess.measurable k) (Finset.measurableSet _),
          (hN.hasLaw_eval k).map_eq]
    _ = ∑ j ∈ Finset.range m, ENNReal.ofReal
          (Real.exp (-((r : ℝ) * k)) * ((r : ℝ) * k) ^ j / (Nat.factorial j : ℝ)) := by
        rw [show (Finset.range m : Set ℕ) = ⋃ j ∈ Finset.range m, ({j} : Set ℕ) by ext x; simp,
          measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun j _ ↦ measurableSet_singleton j)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simpa using ProbabilityTheory.poissonMeasure_singleton (r * k) j

/-- **Example 6(c)** (Section `\label{number}`, Cox process): time-changing a right-constant
homogeneous Poisson process
`Ntilde` (`r > 0`) by an increasing time change `T` (`T 0 = 0`, `T t → ∞` a.s.). -/
noncomputable def coxProcess (Ntilde : ℝ≥0 → Ω → ℕ) (T : ℝ≥0 → Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : ℕ :=
  Ntilde (T t ω) ω

/-- Evaluation identity for `coxProcess`. -/
@[simp] theorem coxProcess_apply (Ntilde : ℝ≥0 → Ω → ℕ) (T : ℝ≥0 → Ω → ℝ≥0)
    (t : ℝ≥0) (ω : Ω) : coxProcess Ntilde T t ω = Ntilde (T t ω) ω := by rfl

private lemma measurable_uncurry_of_rightConstant [MeasurableSpace Ω] {X : ℝ≥0 → Ω → ℕ}
    (hXm : ∀ s, Measurable (X s))
    (hXrc : ∀ ω s, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u ∈ Set.Ico s (s + δ), X u ω = X s ω) :
    Measurable (Function.uncurry X) := by
  let q : ℕ → ℕ → ℝ≥0 := fun k m ↦ ((m + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ k
  let approx : ℕ → ℝ≥0 → ℕ := fun k s ↦ ⌊(s : ℝ) * (2 : ℝ) ^ k⌋₊
  have happrox_m : ∀ k, Measurable (approx k) := fun k ↦
    Nat.floor_mono.measurable.comp (NNReal.continuous_coe.measurable.mul_const _)
  let F : ℕ → ℝ≥0 × Ω → ℕ := fun k p ↦ X (q k (approx k p.1)) p.2
  have hFm : ∀ k, Measurable (F k) := fun k B hB ↦ by
    rw [show F k ⁻¹' B = ⋃ m : ℕ, ((approx k ⁻¹' {m}) ×ˢ (X (q k m) ⁻¹' B)) by
      ext ⟨s, ω⟩; simp [F]]
    exact MeasurableSet.iUnion fun m ↦
      ((happrox_m k) (measurableSet_singleton m)).prod ((hXm (q k m)) hB)
  refine measurable_of_tendsto_metrizable hFm (tendsto_pi_nhds.mpr fun ⟨s, ω⟩ ↦ ?_)
  obtain ⟨δ, hδ, hconst⟩ := hXrc ω s
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : ((1 / 2 : ℝ≥0) < 1))
  refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ hconst _ ⟨?_, ?_⟩
  · rw [← NNReal.coe_le_coe]; push_cast [q, approx]
    rw [le_div_iff₀ (by positivity)]; exact (Nat.lt_floor_add_one _).le
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdiv_lt : (1 : ℝ≥0) / (2 : ℝ≥0) ^ k < δ := by
      simpa [one_div, inv_pow] using (pow_le_pow_of_le_one bot_le (by norm_num) hk).trans_lt hk₀
    have hq_le : q k (approx k s) ≤ s + (1 : ℝ≥0) / (2 : ℝ≥0) ^ k := by
      rw [← NNReal.coe_le_coe]; push_cast [q, approx]; rw [div_le_iff₀ h2pos]
      have h1 : (1 : ℝ) / (2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := div_mul_cancel₀ 1 h2pos.ne'
      nlinarith [Nat.floor_le (show 0 ≤ (s : ℝ) * (2 : ℝ) ^ k by positivity)]
    exact hq_le.trans_lt (add_lt_add_right hdiv_lt s)

/-- **Example 6(c)** (Section `\label{number}`): a Cox process `N(t) = Ntilde(T(t))` is a
counting process and satisfies
`N(t) → ∞` a.s. -/
theorem exa3_c [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Ntilde : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hr : 0 < r)
    (hNtilde : IsHomogeneousPoissonProcess P Ntilde r)
    (hNtilde_rc : ∀ ω s, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ u ∈ Set.Ico s (s + δ), Ntilde u ω = Ntilde s ω)
    {T : ℝ≥0 → Ω → ℝ≥0} (hTm : ∀ t, Measurable (T t))
    (hT0 : ∀ ω, T 0 ω = 0) (hT_mono : ∀ ω, StrictMono (fun t ↦ T t ω))
    (hT_top : ∀ᵐ ω ∂P, Tendsto (fun t ↦ T t ω) atTop atTop) :
    IsCountingProcess (coxProcess Ntilde T) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ coxProcess Ntilde T t ω) atTop atTop) := by
  have hjoint : Measurable (Function.uncurry Ntilde) :=
    measurable_uncurry_of_rightConstant hNtilde.isCountingProcess.measurable hNtilde_rc
  refine ⟨(isCountingProcess_def (coxProcess Ntilde T)).mpr
    ⟨fun t ↦ hjoint.comp ((hTm t).prodMk measurable_id),
      fun ω ↦ by simp [coxProcess, hT0 ω, hNtilde.isCountingProcess.zero ω],
      fun ω s t hst ↦ hNtilde.isCountingProcess.monotone ω ((hT_mono ω).monotone hst)⟩, ?_⟩
  filter_upwards [(exa3_b hr hNtilde).2.2, hT_top] with ω hNtop hTtop
  exact hNtop.comp hTtop

end Example3

/-! ## Unconditional Non-Degenerate Joint-Hypothesis Witness -/
section NonVacuousWitness

private abbrev WitnessOmega : Type := (ℕ → ℝ≥0) × (Option ℕ → ℕ → ℕ)

private noncomputable def witnessExpProb : Measure (ℕ → ℝ≥0) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1
private lemma witnessExpProb_def :
    witnessExpProb = Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1 := rfl

private noncomputable def witnessCoin : Measure ℕ :=
  bernoulliNat (1 / 2) (by norm_num) (by norm_num)
private lemma witnessCoin_def :
    witnessCoin = bernoulliNat (1 / 2) (by norm_num) (by norm_num) := rfl

private noncomputable def witnessArrayProb : Measure (Option ℕ → ℕ → ℕ) :=
  Measure.infinitePi fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin
private lemma witnessArrayProb_def :
    witnessArrayProb =
      Measure.infinitePi fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin := rfl

private instance : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure zero_lt_one
private instance : IsProbabilityMeasure witnessExpProb := by
  rw [witnessExpProb_def]; infer_instance
private instance : IsProbabilityMeasure witnessCoin := by
  rw [witnessCoin_def, bernoulliNat]; infer_instance
private instance : IsProbabilityMeasure witnessArrayProb := by
  rw [witnessArrayProb_def]; infer_instance

private noncomputable def witnessProb : Measure WitnessOmega := witnessExpProb.prod witnessArrayProb
private lemma witnessProb_def : witnessProb = witnessExpProb.prod witnessArrayProb := rfl
private instance : IsProbabilityMeasure witnessProb := by rw [witnessProb_def]; infer_instance

attribute [irreducible] witnessExpProb witnessCoin witnessArrayProb witnessProb

private lemma witnessProb_nullSingletonClass : NullSingletonClass witnessProb := by
  have hExp1 : NullSingletonClass (TauCeti.Probability.nnrealExpMeasure 1) := ⟨fun x ↦ by
    rw [TauCeti.Probability.nnrealExpMeasure_def 1,
      Measure.map_apply measurable_real_toNNReal (measurableSet_singleton x)]
    rcases eq_or_ne x 0 with rfl | hx
    · rw [show Real.toNNReal ⁻¹' {0} = Set.Iic (0 : ℝ) by ext y; simp [Real.toNNReal_eq_zero]]
      have hae := TauCeti.Probability.ae_pos_expMeasure 1
      rw [ae_iff] at hae; convert hae using 2; ext y; simp
    · have hpre : Real.toNNReal ⁻¹' {x} = {(x : ℝ)} := by
        ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Real.toNNReal_coe⟩
        rw [← h, Real.coe_toNNReal y (le_of_not_ge fun hy ↦ hx (by
          have := Real.toNNReal_of_nonpos hy; rw [this] at h; exact h.symm))]
      rw [hpre, measure_singleton]⟩
  have hExp : NullSingletonClass witnessExpProb := ⟨fun x ↦ le_antisymm (by
    calc witnessExpProb {x}
        ≤ witnessExpProb.map (Function.eval 0) {x 0} := by
          rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton (x 0))]
          exact measure_mono fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; rfl
      _ = TauCeti.Probability.nnrealExpMeasure 1 {x 0} :=
          by rw [witnessExpProb_def, Measure.infinitePi_map_eval]
      _ = 0 := hExp1.measure_singleton (x 0)) bot_le⟩
  refine ⟨fun x ↦ le_antisymm ?_ bot_le⟩
  calc witnessProb {x}
      ≤ witnessProb ({x.1} ×ˢ Set.univ) :=
        measure_mono fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact ⟨rfl, trivial⟩
    _ = witnessExpProb {x.1} * witnessArrayProb Set.univ := by
        rw [witnessProb_def, Measure.prod_prod]
    _ = 0 := by simp [hExp.measure_singleton x.1]

private noncomputable def witnessN (t : ℝ≥0) (ω : WitnessOmega) : ℕ :=
  poissonRenewalCount (fun n (ω' : WitnessOmega) ↦ ω'.1 n) t ω

private def witnessBit (x : Option ℕ) (j : ℕ) (ω : WitnessOmega) : ℕ :=
  if ω.2 x j = 1 then 1 else 0

private def witnessI (p : ℕ × ℕ) (ω : WitnessOmega) : ℕ := witnessBit none p.2 ω
private def witnessZ (_p : ℕ × ℕ) (_ω : WitnessOmega) : ℝ := 1
private noncomputable def witnessG (p : ℕ × ℕ) (ω : WitnessOmega) : ℝ :=
  actualLoss witnessI witnessZ p ω
private def witnessIk (k : ℕ) (p : ℕ × ℕ) (ω : WitnessOmega) : ℕ := witnessBit (some k) p.2 ω
private def witnessZk (_k : ℕ) (_p : ℕ × ℕ) (_ω : WitnessOmega) : ℝ := 1
private noncomputable def witnessGk (k : ℕ) : ℕ × ℕ → WitnessOmega → ℝ :=
  actualLoss (witnessIk k) (witnessZk k)

private lemma witness_mp_snd :
    MeasurePreserving (Prod.snd : WitnessOmega → Option ℕ → ℕ → ℕ)
      witnessProb witnessArrayProb :=
  ⟨measurable_snd, by rw [witnessProb_def, Measure.map_snd_prod]; simp⟩

private lemma witness_mp_bit (x : Option ℕ) (j : ℕ) :
    MeasurePreserving (fun ω : WitnessOmega ↦ ω.2 x j) witnessProb witnessCoin := by
  have h1 : MeasurePreserving (fun v : Option ℕ → ℕ → ℕ ↦ v x j) witnessArrayProb witnessCoin := by
    rw [witnessArrayProb_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ witnessCoin) j).comp
      (measurePreserving_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin) x)
  exact h1.comp witness_mp_snd

private lemma witness_mp_exp (n : ℕ) :
    MeasurePreserving (fun ω : WitnessOmega ↦ ω.1 n)
      witnessProb (TauCeti.Probability.nnrealExpMeasure 1) := by
  have h1 : MeasurePreserving (fun u : ℕ → ℝ≥0 ↦ u n)
      witnessExpProb (TauCeti.Probability.nnrealExpMeasure 1) := by
    rw [witnessExpProb_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) n
  exact h1.comp ⟨measurable_fst, by rw [witnessProb_def, Measure.map_fst_prod]; simp⟩

private lemma witness_bit_measurable (x : Option ℕ) (j : ℕ) :
    Measurable (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) :=
  measurable_from_nat.comp ((measurable_of_countable (fun m : ℕ ↦ if m =
    1 then (1 : ℕ) else 0)).comp
    (witness_mp_bit x j).measurable)

private lemma witness_bit_map (x : Option ℕ) (j : ℕ) :
    witnessProb.map (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) =
      witnessCoin.map (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0) := by
  have hfun : (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) =
      (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0) ∘ fun ω : WitnessOmega ↦ ω.2 x j := by
    ext ω; by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h]
  rw [hfun, ← Measure.map_map (measurable_of_countable _) (witness_mp_bit x j).measurable,
    (witness_mp_bit x j).map_eq]

private lemma witness_bit_indep (x : Option ℕ) :
    iIndepFun (fun j (ω : WitnessOmega) ↦ (witnessBit x j ω : ℝ)) witnessProb := by
  have hmp : MeasurePreserving (fun ω : WitnessOmega ↦ ω.2 x)
      witnessProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := by
    have h1 : MeasurePreserving (fun v : Option ℕ → ℕ → ℕ ↦ v x)
        witnessArrayProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := by
      rw [witnessArrayProb_def]
      exact measurePreserving_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin) x
    exact h1.comp witness_mp_snd
  have h1 := (iIndepFun_comp_mp
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ witnessCoin))
    (fun _ ↦ measurable_pi_apply _) hmp).comp (fun _ (m : ℕ) ↦ if m = 1 then (1 : ℝ) else 0)
    (fun _ ↦ measurable_of_countable _)
  convert h1 using 1
  ext j ω; by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h]

private lemma witness_bit_memLp (x : Option ℕ) (j : ℕ) :
    MemLp (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ)) 2 witnessProb :=
  MemLp.of_bound (witness_bit_measurable x j).aestronglyMeasurable
    1 (ae_of_all _ fun ω ↦ by by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h])

private lemma witness_bit_variance (x : Option ℕ) (j : ℕ) :
    Var[fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ); witnessProb] = 1 / 4 := by
  have hint : ∫ ω : WitnessOmega, (witnessBit x j ω : ℝ) ∂witnessProb = 1 / 2 := by
    change ∫ ω : WitnessOmega, id (witnessBit x j ω : ℝ) ∂witnessProb = 1 / 2
    rw [← integral_map (witness_bit_measurable x j).aemeasurable aestronglyMeasurable_id,
      witness_bit_map x j,
      integral_map (measurable_of_countable _).aemeasurable aestronglyMeasurable_id]
    have hind : (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0) =
        ({1} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) := by ext m; simp [Set.indicator]
    simp only [id_eq, hind]
    rw [integral_indicator_const (1 : ℝ) (measurableSet_singleton 1), smul_eq_mul, mul_one,
      measureReal_def, witnessCoin_def, bernoulliNat_singleton_one]
    norm_num
  rw [variance_eq_sub (witness_bit_memLp x j)]
  have hsq : (fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ) ^ 2) =
      fun ω : WitnessOmega ↦ (witnessBit x j ω : ℝ) := by
    ext ω; by_cases h : ω.2 x j = 1 <;> simp [witnessBit, h]
  simp only [Pi.pow_apply, hsq, hint]; norm_num

private lemma witness_interarrival_indep :
    iIndepFun (fun n (ω : WitnessOmega) ↦ ω.1 n) witnessProb := by
  have h1 : iIndepFun (fun n (u : ℕ → ℝ≥0) ↦ u n) witnessExpProb := by
    rw [witnessExpProb_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1)
  exact iIndepFun_comp_mp h1 (fun _ ↦ measurable_pi_apply _)
    ⟨measurable_fst, by rw [witnessProb_def, Measure.map_fst_prod]; simp⟩

private lemma witness_interarrival_law (n : ℕ) :
    HasLaw (fun ω : WitnessOmega ↦ (ω.1 n : ℝ)) (expMeasure 1) witnessProb := by
  refine ⟨(NNReal.continuous_coe.measurable.comp (witness_mp_exp n).measurable).aemeasurable, ?_⟩
  have hfun : (fun ω : WitnessOmega ↦ (ω.1 n : ℝ)) =
      NNReal.toReal ∘ fun ω : WitnessOmega ↦ ω.1 n := rfl
  have hcongr : Measure.map (NNReal.toReal ∘ Real.toNNReal) (expMeasure 1) =
      Measure.map id (expMeasure 1) :=
    Measure.map_congr ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun x hx ↦
      Real.coe_toNNReal x hx.le)
  rw [hfun, ← Measure.map_map NNReal.continuous_coe.measurable (witness_mp_exp n).measurable,
    (witness_mp_exp n).map_eq, TauCeti.Probability.nnrealExpMeasure_def 1,
    Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal,
    hcongr, Measure.map_id]

private lemma witness_assumption1_2 :
    Assumption1 witnessProb witnessG ∧ Assumption2 witnessProb witnessG := by
  have hG_eq : ∀ p ω, witnessG p ω = (witnessBit none p.2 ω : ℝ) := fun p ω ↦ by
    simp [witnessG, actualLoss_def, witnessI, witnessZ]
  have hex := exa2_b measurable_id (fun _ hx ↦ hx) (witness_bit_measurable none)
    (fun j ω ↦ Nat.cast_nonneg _) (witness_bit_indep none) fun j ↦
    ⟨(witness_bit_measurable none j).aemeasurable, (witness_bit_measurable none 0).aemeasurable,
      (witness_bit_map none j).trans (witness_bit_map none 0).symm⟩
  have hG_com : witnessG = comonotonicLossExpenditures id
      (fun j (ω : WitnessOmega) ↦ (witnessBit none j ω : ℝ)) := funext fun p ↦ funext (hG_eq p)
  rw [hG_com]
  exact ⟨(assumption1_def _ _).mpr ⟨hex.2.1, hex.1.measurable, fun p ↦
    (witness_bit_memLp none p.2).ae_eq
      (ae_of_all _ fun ω ↦ (comonotonicLossExpenditures_apply _ _ _ _).symm)⟩,
    (assumption2_def _ _).mpr hex.2.2⟩

private lemma witness_triple_slice_eq (u : ℕ → ℕ) (I : ℕ × ℕ → ℕ) (Z G : ℕ × ℕ → ℝ)
    (hI : ∀ p, I p = if u p.2 = 1 then 1 else 0) (hZ : ∀ p, Z p = 1)
    (hG : ∀ p, G p = (I p : ℝ) * Z p) :
    (fun p ↦ if u p.2 = 1 then (1 : ℝ) else 0, fun p ↦ if u p.2 = 1 then (1 : ℕ) else 0,
      fun _ ↦ (1 : ℝ)) = (G, I, Z) := by
  refine Prod.ext (funext fun p ↦ ?_)
    (Prod.ext (funext fun p ↦ (hI p).symm) (funext fun p ↦ (hZ p).symm))
  simp only [hG p, hI p, hZ p, mul_one]; rw [apply_ite Nat.cast]; norm_num

private lemma witness_assumption4 :
    Assumption4 witnessProb witnessN witnessI witnessZ witnessG
      witnessIk witnessZk witnessGk := by
  have hI_m : ∀ x (p : ℕ × ℕ), Measurable (fun ω : WitnessOmega ↦ witnessBit x p.2 ω) :=
    fun x p ↦ (measurable_of_countable (fun m : ℕ ↦ if m = 1 then (1 : ℕ) else 0)).comp
      (witness_mp_bit x p.2).measurable
  have hI_01 : ∀ x (p : ℕ × ℕ) ω, witnessBit x p.2 ω = 0 ∨ witnessBit x p.2 ω = 1 :=
    fun x p ω ↦ by by_cases h : ω.2 x p.2 = 1 <;> simp [witnessBit, h]
  have hZ : IsLossExpenditures witnessZ :=
    (isLossExpenditures_def _).mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ zero_le_one⟩
  let tripleOfSlice (u : ℕ → ℕ) : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) :=
    (fun p ↦ if u p.2 = 1 then 1 else 0, fun p ↦ if u p.2 = 1 then 1 else 0, fun _ ↦ 1)
  have htriple_m : Measurable tripleOfSlice :=
    (Measurable.of_eval fun p : ℕ × ℕ ↦
      (measurable_of_countable (fun m : ℕ ↦ if m = 1 then (1 : ℝ) else 0)).comp
        (measurable_pi_apply p.2)).prodMk
    ((Measurable.of_eval fun p : ℕ × ℕ ↦
      (measurable_of_countable (fun m : ℕ ↦ if m = 1 then (1 : ℕ) else 0)).comp
        (measurable_pi_apply p.2)).prodMk
      (Measurable.of_eval fun _ : ℕ × ℕ ↦ measurable_const))
  have hslice_mp : ∀ x : Option ℕ, MeasurePreserving (fun ω : WitnessOmega ↦ ω.2 x)
      witnessProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := fun x ↦ by
    have h1 : MeasurePreserving (fun v : Option ℕ → ℕ → ℕ ↦ v x)
        witnessArrayProb (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) := by
      rw [witnessArrayProb_def]
      exact measurePreserving_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin) x
    exact h1.comp witness_mp_snd
  have hslice_law : ∀ x : Option ℕ, HasLaw (fun ω : WitnessOmega ↦ ω.2 x)
      (Measure.infinitePi fun _ : ℕ ↦ witnessCoin) witnessProb := fun x ↦
    ⟨(hslice_mp x).measurable.aemeasurable, (hslice_mp x).map_eq⟩
  have hident : ∀ k : ℕ, IdentDistrib
      (fun ω : WitnessOmega ↦
        (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω))
      (fun ω : WitnessOmega ↦
        (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω))
      witnessProb witnessProb := fun k ↦ by
    have hcomp := ((hslice_law (some k)).identDistrib (hslice_law none)).comp htriple_m
    have hL : (tripleOfSlice ∘ fun ω : WitnessOmega ↦ ω.2 (some k)) =
        fun ω ↦ (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω) :=
      funext fun ω ↦ witness_triple_slice_eq (ω.2 (some k)) _ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def (witnessIk k) (witnessZk k) p ω)
    have hR : (tripleOfSlice ∘ fun ω : WitnessOmega ↦ ω.2 none) =
        fun ω ↦ (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω) :=
      funext fun ω ↦ witness_triple_slice_eq (ω.2 none) _ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def witnessI witnessZ p ω)
    rwa [hL, hR] at hcomp
  have hN_ind : IndepFun (fun ω t ↦ witnessN t ω)
      (fun ω (x : Option ℕ) ↦ match x with
        | none => (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω)
        | some k => (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω))
      witnessProb := by
    let φ₁ : (ℕ → ℝ≥0) → ℝ≥0 → ℕ := fun u t ↦
      poissonRenewalCount (fun n (w : ℕ → ℝ≥0) ↦ w n) t u
    have hφ₁ : Measurable φ₁ := Measurable.of_eval fun t ↦
      (TauCeti.Probability.measurable_renewalCountNat measurable_pi_apply t).sub
        (TauCeti.Probability.measurable_renewalCountNat measurable_pi_apply 0)
    let φ₂ : (Option ℕ → ℕ → ℕ) → Option ℕ →
        (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) := fun v x ↦ tripleOfSlice (v x)
    have hφ₂ : Measurable φ₂ := Measurable.of_eval fun x ↦ htriple_m.comp (measurable_pi_apply x)
    have hprod : IndepFun (fun ω : WitnessOmega ↦ φ₁ ω.1)
        (fun ω : WitnessOmega ↦ φ₂ ω.2) witnessProb := by
      rw [witnessProb_def]; exact ProbabilityTheory.indepFun_prod hφ₁ hφ₂
    refine hprod.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · ext t; dsimp only [φ₁, witnessN, poissonRenewalCount]
      rw [TauCeti.Probability.renewalCountNat_comp (fun n (w : ℕ → ℝ≥0) ↦ w n) Prod.fst t ω,
        TauCeti.Probability.renewalCountNat_comp (fun n (w : ℕ → ℝ≥0) ↦ w n) Prod.fst 0 ω]
    · refine funext fun x ↦ ?_
      rcases x with _ | k
      · exact witness_triple_slice_eq (ω.2 none) _ _ _
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def witnessI witnessZ p ω)
      · exact witness_triple_slice_eq (ω.2 (some k)) _ _ _
          (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def (witnessIk k) (witnessZk k) p ω)
  have harr_ind : iIndepFun
      (fun (x : Option ℕ) (ω : WitnessOmega) ↦ match x with
        | none => (fun p ↦ witnessG p ω, fun p ↦ witnessI p ω, fun p ↦ witnessZ p ω)
        | some k => (fun p ↦ witnessGk k p ω, fun p ↦ witnessIk k p ω, fun p ↦ witnessZk k p ω))
      witnessProb := by
    have hev0 : iIndepFun (fun (x : Option ℕ) (v : Option ℕ → ℕ → ℕ) ↦ v x) witnessArrayProb := by
      rw [witnessArrayProb_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : Option ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ witnessCoin)
    have hev := (iIndepFun_comp_mp hev0 (fun _ ↦ measurable_pi_apply _) witness_mp_snd).comp
      (fun _ ↦ tripleOfSlice) (fun _ ↦ htriple_m)
    convert hev using 1
    refine funext fun x ↦ funext fun ω ↦ ?_
    rcases x with _ | k
    · exact (witness_triple_slice_eq (ω.2 none) _ _ _
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun p ↦ actualLoss_def witnessI witnessZ p ω)).symm
    · exact (witness_triple_slice_eq (ω.2 (some k)) _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun p ↦ actualLoss_def (witnessIk k) (witnessZk k) p ω)).symm
  exact Assumption4.mk' ((isLossIndicators_def _).mpr ⟨hI_m none, hI_01 none⟩) hZ (fun _ _ ↦ rfl)
    (fun k ↦ (isLossIndicators_def _).mpr ⟨hI_m (some k), hI_01 (some k)⟩) (fun _ ↦ hZ)
    (fun _ _ _ ↦ rfl) hident hN_ind harr_ind

private lemma witness_tauSq_pos : 0 < tauSq witnessProb witnessG := by
  have hG_eq : ∀ i j : ℕ, witnessG (i, j) = fun ω ↦ (witnessBit none j ω : ℝ) := fun i j ↦ by
    ext ω; simp [witnessG, actualLoss_def, witnessI, witnessZ]
  have hmem := witness_bit_memLp none
  have hind : ∀ i j : ℕ, i ≠ j →
      cov[fun ω : WitnessOmega ↦ (witnessBit none i ω : ℝ),
        fun ω : WitnessOmega ↦ (witnessBit none j ω : ℝ); witnessProb] = 0 :=
    fun i j hij ↦ ((witness_bit_indep none).indepFun hij).covariance_eq_zero (hmem i) (hmem j)
  rw [tauSq_def, hG_eq 0 1, hG_eq 0 2, hG_eq 1 0, hG_eq 2 0, hind 1 2 (by decide),
    hind 1 0 (by decide), hind 0 2 (by decide),
    covariance_self (hmem 0).aestronglyMeasurable.aemeasurable, witness_bit_variance none 0]
  norm_num

private lemma witness_sigmaLSq_pos {n : ℕ} (hn : n ≥ 1) :
    0 < sigmaLSq witnessProb witnessG n := by
  have hG_eq : ∀ p ω, witnessG p ω = (witnessBit none p.2 ω : ℝ) := fun p ω ↦ by
    simp [witnessG, actualLoss_def, witnessI, witnessZ]
  have hval : sigmaLSq witnessProb witnessG n = (n : ℝ) ^ 3 / 4 := by
    rw [sigmaLSq_def, show (fun ω : WitnessOmega ↦ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        witnessG (i, j) ω) = fun ω : WitnessOmega ↦ (n : ℝ) *
        (∑ j ∈ Finset.range n, fun ω' : WitnessOmega ↦ (witnessBit none j ω' : ℝ)) ω by
      ext ω; simp [hG_eq, Finset.sum_const, nsmul_eq_mul], variance_const_mul,
      IndepFun.variance_sum (fun j _ ↦ witness_bit_memLp none j)
        (fun i _ j _ hij ↦ (witness_bit_indep none).indepFun hij)]
    simp_rw [witness_bit_variance none, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hval]; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn; positivity

/-- **Unconditional non-vacuity witness**: constructs an explicit atomless (`NullSingletonClass`)
probability space `(Ω, P)` with a rate-`1` homogeneous Poisson process `N`, `Bernoulli(1/2)`
column-driven indicator arrays `I`, unit expenditures `Z ≡ 1`, and losses `G = I * Z`
simultaneously satisfying `IsProbabilityMeasure P`, `NullSingletonClass P`,
`IsCountingProcess N`, `IsHomogeneousPoissonProcess P N 1`, `Assumption1 P G`,
`Assumption2 P G`, `Assumption3 P N`, `Assumption4 P N I Z G Iₖ Zₖ Gₖ`, `0 < tauSq P G`,
`∀ n ≥ 1, 0 < sigmaLSq P G n`, `∀ n ≥ 1, ∀ t > 0, 0 < sigmaSSq P Gₖ N n t`, and
`∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop`. -/
theorem exists_collective_risk_model_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : ℝ≥0 → Ω → ℕ)
      (I : ℕ × ℕ → Ω → ℕ) (Z : ℕ × ℕ → Ω → ℝ) (G : ℕ × ℕ → Ω → ℝ)
      (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (Zₖ : ℕ → ℕ × ℕ → Ω → ℝ) (Gₖ : ℕ → ℕ × ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ NullSingletonClass P ∧ IsCountingProcess N ∧
      IsHomogeneousPoissonProcess P N 1 ∧ Assumption1 P G ∧ Assumption2 P G ∧
      Assumption3 P N ∧ Assumption4 P N I Z G Iₖ Zₖ Gₖ ∧ 0 < tauSq P G ∧
      (∀ n ≥ 1, 0 < sigmaLSq P G n) ∧ (∀ n ≥ 1, ∀ t > 0, 0 < sigmaSSq P Gₖ N n t) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ N t ω) atTop atTop) := by
  have hE_meas : ∀ n, Measurable (fun ω : WitnessOmega ↦ ω.1 n) :=
    fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hN := exa3_b_of_expMeasure zero_lt_one hE_meas
    witness_interarrival_indep witness_interarrival_law
  change IsCountingProcess witnessN ∧ IsHomogeneousPoissonProcess witnessProb witnessN 1 ∧
    Assumption3 witnessProb witnessN ∧
    (∀ᵐ ω ∂witnessProb, Tendsto (fun t : ℝ≥0 ↦ (witnessN t ω : ℝ) / (t : ℝ)) atTop (𝓝 (1 : ℝ))) ∧
    (∀ᵐ ω ∂witnessProb, Tendsto (fun t : ℝ≥0 ↦ witnessN t ω) atTop atTop) at hN
  have h12 := witness_assumption1_2
  have h4 := witness_assumption4
  have hsigS : ∀ n ≥ 1, ∀ t > 0, 0 < sigmaSSq witnessProb witnessGk witnessN n t := by
    intro n hn t ht
    rw [sigmaSSq_eq h12.1 hN.2.2.1 h4 n t]
    have hterm1 : 0 ≤ sigmaNSq witnessProb witnessN t * (muL witnessProb witnessG n) ^ 2 :=
      mul_nonneg (sigmaNSq_nonneg _ _ _) (sq_nonneg _)
    have hmuN : muN witnessProb witnessN t = (t : ℝ) := by
      rw [muN_def]
      have hae : (fun ω : WitnessOmega ↦ (witnessN t ω : ℝ)) =ᵐ[witnessProb]
          fun ω ↦ (TauCeti.Probability.renewalCountNat (fun n ω' ↦ ω'.1 n) t ω : ℝ) :=
        (ae_renewalCountNat_zero_of_expMeasure (r := 1)
          witness_interarrival_indep witness_interarrival_law).mono
          fun ω hω ↦ by simp [witnessN, poissonRenewalCount, hω]
      rw [integral_congr_ae hae,
        TauCeti.Probability.integral_renewalCountNat_of_expMeasure (r := 1)
          witness_interarrival_indep witness_interarrival_law t]
      simp
    have hterm2 : 0 < muN witnessProb witnessN t * sigmaLSq witnessProb witnessG n := by
      rw [hmuN]; exact mul_pos (NNReal.coe_pos.mpr ht) (witness_sigmaLSq_pos hn)
    linarith
  exact ⟨WitnessOmega, inferInstance, witnessProb, witnessN, witnessI, witnessZ, witnessG,
    witnessIk, witnessZk, witnessGk, inferInstance, witnessProb_nullSingletonClass,
    hN.1, hN.2.1, h12.1, h12.2, hN.2.2.1, h4, witness_tauSq_pos,
    fun _ hn ↦ witness_sigmaLSq_pos hn, hsigS, hN.2.2.2.2⟩

end NonVacuousWitness

end Papers.arxiv_2504_06287
