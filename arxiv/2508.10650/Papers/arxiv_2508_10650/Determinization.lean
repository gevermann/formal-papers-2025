module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bugra Kilictas, Faruk Alpay, "The
   phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a
   Quantitative Application to Sensory Depletion", arXiv:2508.10650,
   https://arxiv.org/abs/2508.10650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.InflationaryFixedPoint
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.CompNotation
public import Papers.arxiv_2508_10650.Basic

/-!
# Determinization, Compositionality, and Probabilistic Kernels

Formalization of Section 2 and Definition 1.3 of Alpay and Kilictas
(*The $\Phi$-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and
a Quantitative Application to Sensory Depletion*, `arXiv:2508.10650`).

## Main declarations

- `Papers.arxiv_2508_10650.setLift`, `Papers.arxiv_2508_10650.anchoredSetLift`: powerset
  all-possibility lift $\widehat{\Phi}(S) = \bigcup_{x \in S} \Phi(x)$ and its anchored form
  $S \mapsto \{x_0\} \cup \widehat{\Phi}(S)$, with monotonicity, $\omega$-Scott continuity, and
  inflationary-operator characterizations.
- `Papers.arxiv_2508_10650.IsValidPath`: valid nondeterministic trajectories
  $x_0 \to x_1 \to \cdots$ with $x_{n+1} \in \Phi(x_n)$.
- `Papers.arxiv_2508_10650.iUnion_iterate_anchoredSetLift_eq_closureFixedPoint`,
  `Papers.arxiv_2508_10650.iUnion_iterate_setLift_eq_closureFixedPoint`,
  `Papers.arxiv_2508_10650.mem_iUnion_iterate_anchoredSetLift_of_isValidPath`,
  `Papers.arxiv_2508_10650.exists_distinct_isValidPath_same_reachable`: unconditional anchored
  and reflexive determinization theorems, stage-$\omega$ stabilization, path containment, and a
  concrete branching witness.
- `Papers.arxiv_2508_10650.setComp`, `Papers.arxiv_2508_10650.setLift_setComp`:
  compositionality of powerset lifts.
- `Papers.arxiv_2508_10650.measure_map_comp`,
  `Papers.arxiv_2508_10650.probabilityMeasure_map_comp`,
  `Papers.arxiv_2508_10650.kernelPush`, `Papers.arxiv_2508_10650.kernelPush_comp`,
  `Papers.arxiv_2508_10650.kernelPushProb_comp`: measurable push-forward and Markov kernel
  compositionality over arbitrary measurable spaces (strictly generalizing standard Borel spaces).
- `Papers.arxiv_2508_10650.toyMarkovKernel`,
  `Papers.arxiv_2508_10650.toyMarkovKernel_comp_toReal_zero`,
  `Papers.arxiv_2508_10650.toyMarkovKernel_comp_toReal_one`: two-state Markov kernel on `Fin 2`
  and its deterministic affine evolution on probability measures.

## Source correspondence

- `\label{def:embedding}`: `setLift`, `anchoredSetLift`, `measure_map_comp`, `kernelPush`.
- `\label{lem:determinize}`: `monotone_setLift`, `omegaScottContinuous_anchoredSetLift`,
  `iUnion_iterate_anchoredSetLift_eq_closureFixedPoint`,
  `iUnion_iterate_setLift_eq_closureFixedPoint`, `IsValidPath`,
  `mem_iUnion_iterate_anchoredSetLift_of_isValidPath`, `exists_distinct_isValidPath_same_reachable`.
- `\label{thm:compositionality}`: `setComp`, `setLift_setComp`, `monotone_setLift_setComp`,
  `measure_map_comp`, `probabilityMeasure_map_comp`.
- `\label{prop:measurable-composition}`: `measure_map_comp`, `probabilityMeasure_map_comp`,
  `kernelPush`, `kernelPush_comp`, `kernelComp_apply'`, `kernelComp_isMarkovKernel`,
  `kernelPushProb_comp`.
- Two-state toy kernel example and transition graph (Section 2): `toyMarkovKernel`,
  `isMarkovKernel_toyMarkovKernel`, `toyMarkovKernel_apply_zero_one`,
  `toyMarkovKernel_apply_one_zero`, `toyMarkovKernel_apply_one_one`,
  `toyMarkovKernel_comp_toReal_zero`, `toyMarkovKernel_comp_toReal_one`.

## Formalization Notes

In `\label{lem:determinize}`(ii), the chain inclusion $\{x_0\} \subseteq \widehat{\Phi}(\{x_0\})$
and fixed-point property $\widehat{\Phi}(\bigcup_{n \ge 0} \widehat{\Phi}^n(\{x_0\})) =
\bigcup_{n \ge 0} \widehat{\Phi}^n(\{x_0\})$ require either anchoring
($S \mapsto \{x_0\} \cup \widehat{\Phi}(S)$, formalized as `anchoredSetLift`) or reflexivity
($\forall x, x \in \Phi(x)$); without either, both can fail (`setLift_nonreflexive_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2508_10650

section SetLift

open Order OmegaCompletePartialOrder

variable {X : Type*}

/-- All-possibility powerset lift $\widehat{\Phi}(S) = \bigcup_{x \in S} \Phi(x)$ of a
set-valued transition map $\Phi : X \to \mathcal{P}(X)$. -/
def setLift (Φ : X → Set X) (S : Set X) : Set X :=
  ⋃ x ∈ S, Φ x

/-- Definitional unfolding of `setLift`. -/
theorem setLift_def (Φ : X → Set X) (S : Set X) :
    setLift Φ S = ⋃ x ∈ S, Φ x :=
  rfl

/-- Membership characterization for `setLift`. -/
@[simp, grind =]
theorem mem_setLift_iff {Φ : X → Set X} {S : Set X} {y : X} :
    y ∈ setLift Φ S ↔ ∃ x ∈ S, y ∈ Φ x := by
  simp [setLift_def]

/-- Lifting the empty set yields the empty set. -/
@[simp]
theorem setLift_empty (Φ : X → Set X) : setLift Φ ∅ = ∅ := by
  ext y
  simp

/-- Lifting a singleton `{x}` yields `Φ x`. -/
@[simp]
theorem setLift_singleton (Φ : X → Set X) (x : X) : setLift Φ {x} = Φ x := by
  ext y
  simp

/-- `setLift Φ` distributes over binary unions. -/
theorem setLift_union (Φ : X → Set X) (S T : Set X) :
    setLift Φ (S ∪ T) = setLift Φ S ∪ setLift Φ T := by
  ext y
  simp only [mem_setLift_iff, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, hy⟩
    · exact Or.inl ⟨x, hx, hy⟩
    · exact Or.inr ⟨x, hx, hy⟩
  · rintro (⟨x, hx, hy⟩ | ⟨x, hx, hy⟩)
    · exact ⟨x, Or.inl hx, hy⟩
    · exact ⟨x, Or.inr hx, hy⟩

/-- `setLift Φ` distributes over arbitrary indexed unions. -/
theorem setLift_iUnion {ι : Sort*} (Φ : X → Set X) (f : ι → Set X) :
    setLift Φ (⋃ i, f i) = ⋃ i, setLift Φ (f i) := by
  ext y
  simp only [mem_setLift_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨x, ⟨i, hx⟩, hy⟩
    exact ⟨i, x, hx, hy⟩
  · rintro ⟨i, x, hx, hy⟩
    exact ⟨x, ⟨i, hx⟩, hy⟩

/-- The powerset lift `setLift Φ` is monotone on `(Set X, ⊆)`. -/
theorem monotone_setLift (Φ : X → Set X) : Monotone (setLift Φ) := by
  intro S T hST y hy
  obtain ⟨x, hx, hyx⟩ := mem_setLift_iff.mp hy
  exact mem_setLift_iff.mpr ⟨x, hST hx, hyx⟩

/-- Anchored powerset lift $S \mapsto \{x_0\} \cup \widehat{\Phi}(S)$ starting from a distinguished
base state $x_0 \in X$. -/
def anchoredSetLift (Φ : X → Set X) (x₀ : X) (S : Set X) : Set X :=
  {x₀} ∪ setLift Φ S

/-- Definitional unfolding of `anchoredSetLift`. -/
theorem anchoredSetLift_def (Φ : X → Set X) (x₀ : X) (S : Set X) :
    anchoredSetLift Φ x₀ S = {x₀} ∪ setLift Φ S :=
  rfl

/-- Membership characterization for `anchoredSetLift`. -/
@[simp, grind =]
theorem mem_anchoredSetLift_iff {Φ : X → Set X} {x₀ : X} {S : Set X} {y : X} :
    y ∈ anchoredSetLift Φ x₀ S ↔ y = x₀ ∨ ∃ x ∈ S, y ∈ Φ x := by
  simp [anchoredSetLift_def]

/-- The anchored powerset lift `anchoredSetLift Φ x₀` is monotone on `(Set X, ⊆)`. -/
theorem monotone_anchoredSetLift (Φ : X → Set X) (x₀ : X) :
    Monotone (anchoredSetLift Φ x₀) :=
  fun _ _ hST ↦ Set.union_subset_union_right {x₀} (monotone_setLift Φ hST)

/-- Unconditionally, `{x₀} ⊆ anchoredSetLift Φ x₀ S` for every subset `S`. -/
theorem singleton_subset_anchoredSetLift (Φ : X → Set X) (x₀ : X) (S : Set X) :
    {x₀} ⊆ anchoredSetLift Φ x₀ S :=
  Set.subset_union_left

/-- A subset `T` is a prefixed point of `anchoredSetLift Φ x₀` if and only if `x₀ ∈ T` and `T` is
closed under `setLift Φ`. -/
theorem anchoredSetLift_subset_iff (Φ : X → Set X) (x₀ : X) (T : Set X) :
    anchoredSetLift Φ x₀ T ⊆ T ↔ x₀ ∈ T ∧ setLift Φ T ⊆ T := by
  rw [anchoredSetLift_def, Set.union_subset_iff, Set.singleton_subset_iff]

/-- If every state can transition to itself ($x \in \Phi(x)$), then `setLift Φ` is an
inflationary operator on `Set X`. -/
theorem isInflationaryOperator_setLift {Φ : X → Set X} (hΦ : ∀ x, x ∈ Φ x) :
    IsInflationaryOperator (setLift Φ) :=
  ⟨monotone_setLift Φ, fun _ x hx ↦ mem_setLift_iff.mpr ⟨x, hx, hΦ x⟩⟩

/-- Exact characterization of when `anchoredSetLift Φ x₀` is inflationary on all of `Set X`. -/
theorem isInflationaryOperator_anchoredSetLift_iff (Φ : X → Set X) (x₀ : X) :
    IsInflationaryOperator (anchoredSetLift Φ x₀) ↔ ∀ x, x = x₀ ∨ x ∈ Φ x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨monotone_anchoredSetLift Φ x₀, fun S x hx ↦ ?_⟩⟩
  · exact mem_anchoredSetLift_iff.mp (h.le_apply {x} (Set.mem_singleton x)) |>.imp id
      fun ⟨y, hy, hxy⟩ ↦ (Set.mem_singleton_iff.mp hy) ▸ hxy
  · rcases h x with rfl | hxx
    · exact mem_anchoredSetLift_iff.mpr (Or.inl rfl)
    · exact mem_anchoredSetLift_iff.mpr (Or.inr ⟨x, hx, hxx⟩)

/-- Under reflexivity ($\forall x, x \in \Phi(x)$), `anchoredSetLift Φ x₀` is an inflationary
operator on `Set X`. -/
theorem isInflationaryOperator_anchoredSetLift {Φ : X → Set X} (hΦ : ∀ x, x ∈ Φ x) (x₀ : X) :
    IsInflationaryOperator (anchoredSetLift Φ x₀) :=
  (isInflationaryOperator_anchoredSetLift_iff Φ x₀).mpr fun x ↦ Or.inr (hΦ x)

/-- Without reflexivity at states other than `x₀`, `anchoredSetLift Φ x₀` fails to be globally
inflationary. -/
theorem not_isInflationaryOperator_anchoredSetLift_of_exists {Φ : X → Set X} {x₀ : X}
    (h : ∃ x, x ≠ x₀ ∧ x ∉ Φ x) :
    ¬ IsInflationaryOperator (anchoredSetLift Φ x₀) := by
  rw [isInflationaryOperator_anchoredSetLift_iff]
  push Not
  exact h

/-- `setLift Φ` is $\omega$-Scott continuous on `Set X`. -/
theorem omegaScottContinuous_setLift (Φ : X → Set X) :
    ωScottContinuous (setLift Φ) := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨monotone_setLift Φ, fun c ↦ ?_⟩
  have h1 : ωSup c = ⋃ n : ℕ, c n := by
    simpa only [Set.iSup_eq_iUnion] using (ωSup_eq_of_isLUB (c := c) isLUB_iSup).symm
  have h2 : ωSup (c.map ⟨setLift Φ, monotone_setLift Φ⟩) = ⋃ n : ℕ, setLift Φ (c n) := by
    simpa only [Set.iSup_eq_iUnion, Chain.coe_map, Function.comp_apply, OrderHom.coe_mk] using
      (ωSup_eq_of_isLUB (c := c.map ⟨setLift Φ, monotone_setLift Φ⟩) isLUB_iSup).symm
  rw [h1, h2, setLift_iUnion]

/-- `anchoredSetLift Φ x₀` is $\omega$-Scott continuous on `Set X`. -/
theorem omegaScottContinuous_anchoredSetLift (Φ : X → Set X) (x₀ : X) :
    ωScottContinuous (anchoredSetLift Φ x₀) := by
  refine ωScottContinuous.of_monotone_map_ωSup ⟨monotone_anchoredSetLift Φ x₀, fun c ↦ ?_⟩
  have h1 : ωSup c = ⋃ n : ℕ, c n := by
    simpa only [Set.iSup_eq_iUnion] using (ωSup_eq_of_isLUB (c := c) isLUB_iSup).symm
  have h2 : ωSup (c.map ⟨anchoredSetLift Φ x₀, monotone_anchoredSetLift Φ x₀⟩) =
      ⋃ n : ℕ, anchoredSetLift Φ x₀ (c n) := by
    simpa only [Set.iSup_eq_iUnion, Chain.coe_map, Function.comp_apply, OrderHom.coe_mk] using
      (ωSup_eq_of_isLUB (c := c.map ⟨anchoredSetLift Φ x₀, monotone_anchoredSetLift Φ x₀⟩)
        isLUB_iSup).symm
  rw [h1, h2, anchoredSetLift_def, setLift_iUnion]
  ext y
  simp only [anchoredSetLift_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion]
  exact ⟨fun h ↦ h.elim (fun hy ↦ ⟨0, Or.inl hy⟩) (fun ⟨n, hn⟩ ↦ ⟨n, Or.inr hn⟩),
    fun ⟨n, hn⟩ ↦ hn.elim Or.inl (fun h ↦ Or.inr ⟨n, h⟩)⟩

end SetLift

section Determinization

open Order OmegaCompletePartialOrder

variable {X : Type*}

/-- A sequence $p : \mathbb{N} \to X$ is a valid trajectory of $\Phi$ from $x_0$ if $p(0) = x_0$
and $p(n + 1) \in \Phi(p(n))$ for every $n \in \mathbb{N}$. -/
def IsValidPath (Φ : X → Set X) (x₀ : X) (p : ℕ → X) : Prop :=
  p 0 = x₀ ∧ ∀ n, p (n + 1) ∈ Φ (p n)

/-- Definitional characterization of `IsValidPath`. -/
theorem isValidPath_def (Φ : X → Set X) (x₀ : X) (p : ℕ → X) :
    IsValidPath Φ x₀ p ↔ p 0 = x₀ ∧ ∀ n, p (n + 1) ∈ Φ (p n) :=
  Iff.rfl

/-- Unfolding characterization of `IsValidPath`. -/
@[simp, grind =]
theorem isValidPath_iff (Φ : X → Set X) (x₀ : X) (p : ℕ → X) :
    IsValidPath Φ x₀ p ↔ p 0 = x₀ ∧ ∀ n, p (n + 1) ∈ Φ (p n) :=
  Iff.rfl

/-- Unconditionally, the iterates `(anchoredSetLift Φ x₀)^[n] {x₀}` form an increasing chain
in `(Set X, ⊆)`. -/
theorem monotone_iterate_anchoredSetLift (Φ : X → Set X) (x₀ : X) :
    Monotone (fun n : ℕ ↦ (anchoredSetLift Φ x₀)^[n] {x₀}) := by
  intro m n hmn
  simpa only [ordinalOrderIter_natCast] using
    ordinalOrderIter_mono_of_le_apply (monotone_anchoredSetLift Φ x₀)
      (singleton_subset_anchoredSetLift Φ x₀ {x₀}) (Nat.cast_le.mpr hmn)

/-- Any finite prefix of iterates `(anchoredSetLift Φ x₀)^[n.1] {x₀}` indexed by `Fin k` is
monotone. -/
theorem monotone_fin_iterate_anchoredSetLift (Φ : X → Set X) (x₀ : X) (k : ℕ) :
    Monotone (fun n : Fin k ↦ (anchoredSetLift Φ x₀)^[n.1] {x₀}) :=
  fun _ _ hmn ↦ monotone_iterate_anchoredSetLift Φ x₀ hmn

/-- Finite iterates of `anchoredSetLift Φ x₀` from `{x₀}` equal the cumulative union of
iterates of `setLift Φ` from `{x₀}` up to step `n`. -/
theorem iterate_anchoredSetLift_eq_biUnion (Φ : X → Set X) (x₀ : X) (n : ℕ) :
    (anchoredSetLift Φ x₀)^[n] {x₀} = ⋃ k ≤ n, (setLift Φ)^[k] {x₀} := by
  induction n with
  | zero =>
    ext y
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, anchoredSetLift_def]
    ext y
    simp only [Set.mem_union, Set.mem_singleton_iff, mem_setLift_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (rfl | ⟨x, ⟨k, hkn, hx⟩, hyx⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · refine ⟨k + 1, Nat.succ_le_succ hkn, ?_⟩
        rw [Function.iterate_succ_apply']
        exact mem_setLift_iff.mpr ⟨x, hx, hyx⟩
    · rintro ⟨k, hk, hy⟩
      cases k with
      | zero =>
        exact Or.inl (by simpa using hy)
      | succ k =>
        rw [Function.iterate_succ_apply', mem_setLift_iff] at hy
        obtain ⟨x, hx, hyx⟩ := hy
        exact Or.inr ⟨x, ⟨k, Nat.succ_le_succ_iff.mp hk, hx⟩, hyx⟩

private lemma subset_iUnion_iterate_setLift_of_iterate_anchoredSetLift (Φ : X → Set X) (x₀ : X)
    (n : ℕ) :
    (anchoredSetLift Φ x₀)^[n] {x₀} ⊆ ⋃ m : ℕ, (setLift Φ)^[m] {x₀} := by
  rw [iterate_anchoredSetLift_eq_biUnion]
  exact Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion (fun m : ℕ ↦ (setLift Φ)^[m] {x₀}) k

/-- The countable reachable union under `anchoredSetLift Φ x₀` agrees unconditionally with the
countable reachable union under `setLift Φ`. -/
theorem iUnion_iterate_anchoredSetLift_eq_iUnion_iterate_setLift (Φ : X → Set X) (x₀ : X) :
    (⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀}) = ⋃ n : ℕ, (setLift Φ)^[n] {x₀} := by
  refine le_antisymm ?_ ?_
  · exact Set.iUnion_subset fun n ↦
      subset_iUnion_iterate_setLift_of_iterate_anchoredSetLift Φ x₀ n
  · refine Set.iUnion_subset fun n ↦ ?_
    refine Set.Subset.trans ?_ (Set.subset_iUnion (fun m : ℕ ↦ (anchoredSetLift Φ x₀)^[m] {x₀}) n)
    rw [iterate_anchoredSetLift_eq_biUnion]
    exact fun y hy ↦ Set.mem_iUnion₂.mpr ⟨n, le_rfl, hy⟩

/-- Unconditionally, the anchored powerset iteration stabilizes by ordinal stage $\omega$. -/
theorem phiOrderStage_anchoredSetLift_le_omega0 (Φ : X → Set X) (x₀ : X) :
    phiOrderStage (anchoredSetLift Φ x₀) {x₀} ≤ Ordinal.omega0 :=
  phiOrderStage_le_omega0 (omegaScottContinuous_anchoredSetLift Φ x₀)
    (singleton_subset_anchoredSetLift Φ x₀ {x₀})

/-- Unconditionally, the union of finite iterates of `anchoredSetLift Φ x₀` equals the
transfinite order stabilization limit `phiOrderLimit (anchoredSetLift Φ x₀) {x₀}`. -/
theorem iUnion_iterate_anchoredSetLift_eq_phiOrderLimit (Φ : X → Set X) (x₀ : X) :
    (⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀}) =
      phiOrderLimit (anchoredSetLift Φ x₀) {x₀} := by
  simpa only [Set.iSup_eq_iUnion] using
    (phiOrderLimit_eq_iSup_iterate (omegaScottContinuous_anchoredSetLift Φ x₀)
      (singleton_subset_anchoredSetLift Φ x₀ {x₀})).symm

/-- Unconditionally, the union of finite iterates of `anchoredSetLift Φ x₀` equals the
Knaster–Tarski closure fixed point `Order.closureFixedPoint (anchoredSetLift Φ x₀) {x₀}`. -/
theorem iUnion_iterate_anchoredSetLift_eq_closureFixedPoint (Φ : X → Set X) (x₀ : X) :
    (⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀}) =
      closureFixedPoint (anchoredSetLift Φ x₀) {x₀} := by
  rw [iUnion_iterate_anchoredSetLift_eq_phiOrderLimit]
  exact phiOrderLimit_eq_closureFixedPoint (monotone_anchoredSetLift Φ x₀)
    (singleton_subset_anchoredSetLift Φ x₀ {x₀})

/-- Fixed-point equation for the countable anchored reachable set. -/
theorem anchoredSetLift_iUnion_iterate (Φ : X → Set X) (x₀ : X) :
    anchoredSetLift Φ x₀ (⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀}) =
      ⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀} := by
  rw [iUnion_iterate_anchoredSetLift_eq_phiOrderLimit]
  exact map_phiOrderLimit (monotone_anchoredSetLift Φ x₀)
    (singleton_subset_anchoredSetLift Φ x₀ {x₀})

/-- Fixed-point equation for `Order.closureFixedPoint (anchoredSetLift Φ x₀) {x₀}`. -/
theorem anchoredSetLift_closureFixedPoint (Φ : X → Set X) (x₀ : X) :
    anchoredSetLift Φ x₀ (closureFixedPoint (anchoredSetLift Φ x₀) {x₀}) =
      closureFixedPoint (anchoredSetLift Φ x₀) {x₀} := by
  rw [← iUnion_iterate_anchoredSetLift_eq_closureFixedPoint]
  exact anchoredSetLift_iUnion_iterate Φ x₀

/-- The anchored reachable set contains `{x₀}`. -/
theorem singleton_subset_iUnion_iterate_anchoredSetLift (Φ : X → Set X) (x₀ : X) :
    {x₀} ⊆ ⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀} :=
  Set.subset_iUnion (fun n : ℕ ↦ (anchoredSetLift Φ x₀)^[n] {x₀}) 0

/-- The anchored reachable set is closed under `setLift Φ`. -/
theorem setLift_iUnion_iterate_anchoredSetLift_subset (Φ : X → Set X) (x₀ : X) :
    setLift Φ (⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀}) ⊆
      ⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀} := by
  have hfix := anchoredSetLift_iUnion_iterate Φ x₀
  rw [anchoredSetLift_def] at hfix
  exact Set.subset_union_right.trans hfix.le

/-- Minimality: the anchored reachable set is contained in every subset containing `x₀` and closed
under `setLift Φ`. -/
theorem iUnion_iterate_anchoredSetLift_subset_of_closed {Φ : X → Set X} {x₀ : X} {T : Set X}
    (hx₀ : x₀ ∈ T) (hT : setLift Φ T ⊆ T) :
    (⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀}) ⊆ T := by
  rw [iUnion_iterate_anchoredSetLift_eq_closureFixedPoint]
  exact closureFixedPoint_le (Set.singleton_subset_iff.mpr hx₀)
    ((anchoredSetLift_subset_iff Φ x₀ T).mpr ⟨hx₀, hT⟩)

/-- Characterization of the anchored reachable set as the least subset containing `x₀` and closed
under `setLift Φ`. -/
theorem iUnion_iterate_anchoredSetLift_eq_sInf_closed (Φ : X → Set X) (x₀ : X) :
    (⋃ n : ℕ, (anchoredSetLift Φ x₀)^[n] {x₀}) =
      sInf {T : Set X | x₀ ∈ T ∧ setLift Φ T ⊆ T} := by
  refine le_antisymm ?_ ?_
  · exact le_sInf fun T ⟨hx₀, hT⟩ ↦ iUnion_iterate_anchoredSetLift_subset_of_closed hx₀ hT
  · exact sInf_le ⟨singleton_subset_iUnion_iterate_anchoredSetLift Φ x₀ rfl,
      setLift_iUnion_iterate_anchoredSetLift_subset Φ x₀⟩

/-- Under reflexivity ($\forall x, x \in \Phi(x)$), the iterates `(setLift Φ)^[n] {x₀}` form an
increasing chain in `(Set X, ⊆)`. -/
theorem monotone_iterate_setLift_of_mem {Φ : X → Set X} (hΦ : ∀ x, x ∈ Φ x) (x₀ : X) :
    Monotone (fun n : ℕ ↦ (setLift Φ)^[n] {x₀}) := by
  intro m n hmn
  have hinf := isInflationaryOperator_setLift hΦ
  simpa only [ordinalOrderIter_natCast] using
    ordinalOrderIter_mono_of_le_apply hinf.monotone (hinf.le_apply {x₀}) (Nat.cast_le.mpr hmn)

/-- Under reflexivity, `setLift Φ` stabilizes by ordinal stage $\omega$. -/
theorem phiOrderStage_setLift_le_omega0 {Φ : X → Set X} (hΦ : ∀ x, x ∈ Φ x) (x₀ : X) :
    phiOrderStage (setLift Φ) {x₀} ≤ Ordinal.omega0 :=
  phiOrderStage_le_omega0 (omegaScottContinuous_setLift Φ)
    ((isInflationaryOperator_setLift hΦ).le_apply {x₀})

/-- Under reflexivity, the union of finite iterates of `setLift Φ` equals
`phiOrderLimit (setLift Φ) {x₀}`. -/
theorem iUnion_iterate_setLift_eq_phiOrderLimit {Φ : X → Set X} (hΦ : ∀ x, x ∈ Φ x) (x₀ : X) :
    (⋃ n : ℕ, (setLift Φ)^[n] {x₀}) = phiOrderLimit (setLift Φ) {x₀} := by
  simpa only [Set.iSup_eq_iUnion] using
    (phiOrderLimit_eq_iSup_iterate (omegaScottContinuous_setLift Φ)
      ((isInflationaryOperator_setLift hΦ).le_apply {x₀})).symm

/-- Under reflexivity, the union of finite iterates of `setLift Φ` equals
`Order.closureFixedPoint (setLift Φ) {x₀}`. -/
theorem iUnion_iterate_setLift_eq_closureFixedPoint {Φ : X → Set X} (hΦ : ∀ x, x ∈ Φ x) (x₀ : X) :
    (⋃ n : ℕ, (setLift Φ)^[n] {x₀}) = closureFixedPoint (setLift Φ) {x₀} := by
  rw [iUnion_iterate_setLift_eq_phiOrderLimit hΦ]
  exact phiOrderLimit_eq_closureFixedPoint (monotone_setLift Φ)
    ((isInflationaryOperator_setLift hΦ).le_apply {x₀})

/-- Under reflexivity, the countable union of iterates of `setLift Φ` is a fixed point of
`setLift Φ`. -/
theorem setLift_iUnion_iterate_of_mem {Φ : X → Set X} (hΦ : ∀ x, x ∈ Φ x) (x₀ : X) :
    setLift Φ (⋃ n : ℕ, (setLift Φ)^[n] {x₀}) = ⋃ n : ℕ, (setLift Φ)^[n] {x₀} := by
  rw [iUnion_iterate_setLift_eq_closureFixedPoint hΦ]
  exact (isInflationaryOperator_setLift hΦ).closureFixedPoint_fixed {x₀}

/-- Path containment (level-wise): every step `p n` of a valid path from `x₀` lies in the `n`-th
powerset iterate `(setLift Φ)^[n] {x₀}`. -/
theorem mem_iterate_setLift_of_isValidPath {Φ : X → Set X} {x₀ : X} {p : ℕ → X}
    (hp : IsValidPath Φ x₀ p) (n : ℕ) :
    p n ∈ (setLift Φ)^[n] {x₀} := by
  induction n with
  | zero =>
    simpa [Function.iterate_zero_apply] using hp.1
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mem_setLift_iff.mpr ⟨p n, ih, hp.2 n⟩

/-- Path containment (anchored level-wise): every step `p n` of a valid path lies in
`(anchoredSetLift Φ x₀)^[n] {x₀}`. -/
theorem mem_iterate_anchoredSetLift_of_isValidPath {Φ : X → Set X} {x₀ : X} {p : ℕ → X}
    (hp : IsValidPath Φ x₀ p) (n : ℕ) :
    p n ∈ (anchoredSetLift Φ x₀)^[n] {x₀} := by
  rw [iterate_anchoredSetLift_eq_biUnion]
  exact Set.mem_iUnion₂.mpr ⟨n, le_rfl, mem_iterate_setLift_of_isValidPath hp n⟩

/-- Path containment (reachable limit): every step of any valid path lies in the deterministic
reachable fixed-point set `⋃ m : ℕ, (anchoredSetLift Φ x₀)^[m] {x₀}`. -/
theorem mem_iUnion_iterate_anchoredSetLift_of_isValidPath {Φ : X → Set X} {x₀ : X} {p : ℕ → X}
    (hp : IsValidPath Φ x₀ p) (n : ℕ) :
    p n ∈ ⋃ m : ℕ, (anchoredSetLift Φ x₀)^[m] {x₀} :=
  Set.mem_iUnion.mpr ⟨n, mem_iterate_anchoredSetLift_of_isValidPath hp n⟩

/-- Concrete branching witness: there exist a reflexive set-valued transition map `Φ` on `Fin 2`
and two distinct valid trajectories from `0` whose states all remain in the same deterministic
reachable fixed point. -/
theorem exists_distinct_isValidPath_same_reachable :
    ∃ (Φ : Fin 2 → Set (Fin 2)) (x₀ : Fin 2) (p q : ℕ → Fin 2),
      (∀ x, x ∈ Φ x) ∧
      IsValidPath Φ x₀ p ∧ IsValidPath Φ x₀ q ∧ p ≠ q ∧
      (∀ n, p n ∈ ⋃ m : ℕ, (anchoredSetLift Φ x₀)^[m] {x₀}) ∧
      (∀ n, q n ∈ ⋃ m : ℕ, (anchoredSetLift Φ x₀)^[m] {x₀}) := by
  let Φ : Fin 2 → Set (Fin 2) := fun _ ↦ Set.univ
  let p : ℕ → Fin 2 := fun _ ↦ 0
  let q : ℕ → Fin 2 := fun n ↦ if n = 0 then 0 else 1
  have hp : IsValidPath Φ 0 p := ⟨rfl, fun _ ↦ Set.mem_univ _⟩
  have hq : IsValidPath Φ 0 q := ⟨rfl, fun _ ↦ Set.mem_univ _⟩
  have hpq : p ≠ q := by
    intro h
    have h1 : p 1 = q 1 := congrFun h 1
    simp [p, q] at h1
  refine ⟨Φ, 0, p, q, fun _ ↦ Set.mem_univ _, hp, hq, hpq, ?_, ?_⟩
  · exact fun n ↦ mem_iUnion_iterate_anchoredSetLift_of_isValidPath hp n
  · exact fun n ↦ mem_iUnion_iterate_anchoredSetLift_of_isValidPath hq n

/-- Counterexample showing why reflexivity or anchoring is essential: without self-loops,
`setLift Φ` need not satisfy `{x₀} ⊆ setLift Φ {x₀}`, need not be inflationary, and the countable
union `⋃ n, (setLift Φ)^[n] {x₀}` need not be a fixed point of `setLift Φ`. -/
theorem setLift_nonreflexive_counterexample :
    ∃ (Φ : Fin 2 → Set (Fin 2)) (x₀ : Fin 2),
      ¬ ({x₀} ⊆ setLift Φ {x₀}) ∧
      ¬ IsInflationaryOperator (setLift Φ) ∧
      setLift Φ (⋃ n : ℕ, (setLift Φ)^[n] {x₀}) ≠ ⋃ n : ℕ, (setLift Φ)^[n] {x₀} := by
  let Φ : Fin 2 → Set (Fin 2) := fun x ↦ if x = 0 then {1} else ∅
  refine ⟨Φ, 0, ?_, ?_, ?_⟩
  · intro h
    have h0 : (0 : Fin 2) ∈ setLift Φ {0} := h (Set.mem_singleton 0)
    simp [Φ] at h0
  · intro h
    have h0 : (0 : Fin 2) ∈ setLift Φ {0} := h.le_apply {0} (Set.mem_singleton 0)
    simp [Φ] at h0
  · intro hfix
    have h0mem : (0 : Fin 2) ∈ ⋃ n : ℕ, (setLift Φ)^[n] {0} :=
      Set.mem_iUnion.mpr ⟨0, Set.mem_singleton 0⟩
    rw [← hfix, mem_setLift_iff] at h0mem
    rcases h0mem with ⟨x, _, hx0⟩
    by_cases hx : x = 0
    · simp [Φ, hx] at hx0
    · simp [Φ, hx] at hx0

end Determinization

section Compositionality

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

variable {X : Type*}

/-- Kleisli-style composition of two set-valued maps $\Phi, \Psi : X \to \mathcal{P}(X)$, defined
by $(\Psi \diamond \Phi)(x) := \widehat{\Psi}(\Phi(x)) = \bigcup_{y \in \Phi(x)} \Psi(y)$. -/
def setComp (Ψ Φ : X → Set X) (x : X) : Set X :=
  setLift Ψ (Φ x)

/-- Definitional unfolding of `setComp`. -/
theorem setComp_def (Ψ Φ : X → Set X) (x : X) :
    setComp Ψ Φ x = setLift Ψ (Φ x) :=
  rfl

/-- Membership characterization for `setComp`. -/
@[simp, grind =]
theorem mem_setComp_iff {Ψ Φ : X → Set X} {x z : X} :
    z ∈ setComp Ψ Φ x ↔ ∃ y ∈ Φ x, z ∈ Ψ y := by
  simp [setComp_def]

/-- Powerset-lift compositionality: the lift of the Kleisli composition `setComp Ψ Φ` equals the
function composition of the lifts `setLift Ψ ∘ setLift Φ`. -/
theorem setLift_setComp (Ψ Φ : X → Set X) :
    setLift (setComp Ψ Φ) = setLift Ψ ∘ setLift Φ := by
  funext S
  ext z
  simp only [Function.comp_apply, mem_setLift_iff, mem_setComp_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    exact ⟨y, ⟨x, hx, hy⟩, hz⟩
  · rintro ⟨y, ⟨x, hx, hy⟩, hz⟩
    exact ⟨x, hx, y, hy, hz⟩

/-- Pointwise evaluation of `setLift_setComp` on any subset `S : Set X`. -/
theorem setLift_setComp_apply (Ψ Φ : X → Set X) (S : Set X) :
    setLift (setComp Ψ Φ) S = setLift Ψ (setLift Φ S) :=
  congrFun (setLift_setComp Ψ Φ) S

/-- Monotonicity of the composite powerset lift `setLift (setComp Ψ Φ)`. -/
theorem monotone_setLift_setComp (Ψ Φ : X → Set X) :
    Monotone (setLift (setComp Ψ Φ)) :=
  monotone_setLift (setComp Ψ Φ)

/-- Measurable push-forward compositionality over arbitrary measurable spaces: for measurable
maps $\Phi : X \to Y$ and $\Psi : Y \to Z$ and any measure $\mu$ on $X$,
$(\Psi \circ \Phi)_\# \mu = \Psi_\#(\Phi_\# \mu)$. This strictly generalizes the standard Borel
formulation to arbitrary measurable spaces. -/
theorem measure_map_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {Φ : X → Y} {Ψ : Y → Z} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (μ : Measure X) :
    Measure.map (Ψ ∘ Φ) μ = Measure.map Ψ (Measure.map Φ μ) :=
  (Measure.map_map hΨ hΦ).symm

/-- Probability-measure push-forward compositionality over arbitrary measurable spaces. -/
theorem probabilityMeasure_map_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] {Φ : X → Y} {Ψ : Y → Z} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (μ : ProbabilityMeasure X) :
    μ.map (Ψ ∘ Φ) = (μ.map Φ).map Ψ := by
  apply ProbabilityMeasure.toMeasure_injective
  simpa [ProbabilityMeasure.toMeasure_map] using measure_map_comp hΦ hΨ (μ : Measure X)

/-- Markov-kernel push-forward of a measure $\mu$ along a kernel $K : X \rightsquigarrow Y$,
defined by $(\mu K)(C) = \int_X K(x, C)\, d\mu(x)$ (`K ∘ₘ μ`). -/
noncomputable def kernelPush {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (μ : Measure X) : Measure Y :=
  K ∘ₘ μ

/-- Definitional unfolding of `kernelPush`. -/
theorem kernelPush_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (μ : Measure X) :
    kernelPush K μ = K ∘ₘ μ :=
  rfl

/-- Evaluation of `kernelPush K μ` on a measurable set `C`. -/
theorem kernelPush_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (μ : Measure X) {C : Set Y} (hC : MeasurableSet C) :
    kernelPush K μ C = ∫⁻ x, K x C ∂μ :=
  Measure.bind_apply hC K.aemeasurable

/-- Additivity of the kernel push-forward in the input measure. -/
theorem kernelPush_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (μ ν : Measure X) :
    kernelPush K (μ + ν) = kernelPush K μ + kernelPush K ν := by
  ext C hC
  simp only [kernelPush_def, add_apply, Measure.bind_apply hC K.aemeasurable,
    lintegral_add_measure]

/-- Scalar homogeneity of the kernel push-forward in the input measure. -/
theorem kernelPush_smul {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) (c : ℝ≥0∞) (μ : Measure X) :
    kernelPush K (c • μ) = c • kernelPush K μ :=
  Measure.bind_smul c μ K.aemeasurable

/-- Pushing a probability measure forward along a Markov kernel preserves probability measures. -/
theorem isProbabilityMeasure_comp_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (K ∘ₘ μ) :=
  ⟨by rw [Measure.comp_apply_univ, measure_univ]⟩

/-- `kernelPush` along a Markov kernel preserves probability measures. -/
theorem isProbabilityMeasure_kernelPush {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (kernelPush K μ) :=
  isProbabilityMeasure_comp_measure K μ

/-- Kernel composition `KΨ ∘ₖ KΦ` of two Markov kernels is a Markov kernel. -/
theorem kernelComp_isMarkovKernel {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (KΨ : Kernel Y Z) (KΦ : Kernel X Y)
    [IsMarkovKernel KΨ] [IsMarkovKernel KΦ] :
    IsMarkovKernel (KΨ ∘ₖ KΦ) :=
  inferInstance

/-- Integral formula for the composition of two kernels on a measurable set `C`. -/
theorem kernelComp_apply' {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (KΨ : Kernel Y Z) (KΦ : Kernel X Y) (x : X) {C : Set Z}
    (hC : MeasurableSet C) :
    (KΨ ∘ₖ KΦ) x C = ∫⁻ y, KΨ y C ∂(KΦ x) :=
  Kernel.comp_apply' KΨ KΦ x hC

/-- Markov kernel push-forward compositionality: pushing a measure through the composed kernel
`KΨ ∘ₖ KΦ` equals applying `kernelPush KΨ` after `kernelPush KΦ`. -/
theorem kernelPush_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (KΨ : Kernel Y Z) (KΦ : Kernel X Y) (μ : Measure X) :
    kernelPush (KΨ ∘ₖ KΦ) μ = kernelPush KΨ (kernelPush KΦ μ) := by
  rw [kernelPush_def, kernelPush_def, kernelPush_def]
  exact (Measure.bind_bind KΦ.aemeasurable KΨ.aemeasurable).symm

/-- Direct `∘ₘ` / `∘ₖ` compositionality identity for arbitrary measurable spaces. -/
theorem comp_measure_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (KΨ : Kernel Y Z) (KΦ : Kernel X Y) (μ : Measure X) :
    (KΨ ∘ₖ KΦ) ∘ₘ μ = KΨ ∘ₘ (KΦ ∘ₘ μ) :=
  kernelPush_comp KΨ KΦ μ

/-- Markov-kernel push-forward restricted to `ProbabilityMeasure`. -/
noncomputable def kernelPushProb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : ProbabilityMeasure X) :
    ProbabilityMeasure Y :=
  ⟨kernelPush K μ, isProbabilityMeasure_kernelPush K (μ : Measure X)⟩

/-- Coercing `kernelPushProb K μ` to a measure recovers `kernelPush K μ`. -/
@[simp]
theorem toMeasure_kernelPushProb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : ProbabilityMeasure X) :
    (kernelPushProb K μ).toMeasure = kernelPush K (μ : Measure X) :=
  rfl

/-- Compositionality of Markov kernel push-forwards on `ProbabilityMeasure` over arbitrary
measurable spaces. -/
theorem kernelPushProb_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (KΨ : Kernel Y Z) (KΦ : Kernel X Y)
    [IsMarkovKernel KΨ] [IsMarkovKernel KΦ] (μ : ProbabilityMeasure X) :
    kernelPushProb (KΨ ∘ₖ KΦ) μ = kernelPushProb KΨ (kernelPushProb KΦ μ) := by
  apply ProbabilityMeasure.toMeasure_injective
  simpa [toMeasure_kernelPushProb] using kernelPush_comp KΨ KΦ (μ : Measure X)

end Compositionality

section ToyMarkovKernel

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

/-- Two-state Markov kernel on `Fin 2` (with `0` representing $a$ and `1` representing $b$):
transitions deterministically from `0` to `1`, and from `1` transitions to `0` with probability
`p` and stays at `1` with probability `1 - p`, for any parameter `p ∈ [0, 1]`. -/
noncomputable def toyMarkovKernel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Kernel (Fin 2) (Fin 2) :=
  Kernel.ofFunOfCountable fun x : Fin 2 ↦
    if x = 0 then Measure.dirac 1
    else ENNReal.ofNNReal ⟨p, hp0⟩ • Measure.dirac 0 +
      ENNReal.ofNNReal ⟨1 - p, sub_nonneg.mpr hp1⟩ • Measure.dirac 1

/-- Transition measure of `toyMarkovKernel` at state `0` ($a$). -/
@[simp]
theorem toyMarkovKernel_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toyMarkovKernel p hp0 hp1 0 = Measure.dirac 1 := by
  simp [toyMarkovKernel, Kernel.ofFunOfCountable]

/-- Transition measure of `toyMarkovKernel` at state `1` ($b$). -/
@[simp]
theorem toyMarkovKernel_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toyMarkovKernel p hp0 hp1 1 =
      ENNReal.ofReal p • Measure.dirac 0 + ENNReal.ofReal (1 - p) • Measure.dirac 1 := by
  simp only [toyMarkovKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
  split_ifs with h
  · exact absurd h one_ne_zero
  · rw [ENNReal.ofReal_eq_coe_nnreal hp0, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
    rfl

/-- `toyMarkovKernel p hp0 hp1` is a Markov kernel on `Fin 2` whenever `0 ≤ p ≤ 1` (and in
particular for `p ∈ (0, 1)`). -/
instance isMarkovKernel_toyMarkovKernel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovKernel (toyMarkovKernel p hp0 hp1) where
  isProbabilityMeasure x := by
    refine ⟨?_⟩
    rcases fin2_eq_zero_or_one x with rfl | rfl
    · simp
    · simp only [toyMarkovKernel_one, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
      simp

/-- Transition probability `0 → 0` vanishes. -/
theorem toyMarkovKernel_apply_zero_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toyMarkovKernel p hp0 hp1 0 {0} = 0 := by
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Transition probability `0 → 1` equals `1`. -/
theorem toyMarkovKernel_apply_zero_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toyMarkovKernel p hp0 hp1 0 {1} = 1 := by
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Transition probability `1 → 0` equals `ENNReal.ofReal p`. -/
theorem toyMarkovKernel_apply_one_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toyMarkovKernel p hp0 hp1 1 {0} = ENNReal.ofReal p := by
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Transition probability `1 → 1` equals `ENNReal.ofReal (1 - p)`. -/
theorem toyMarkovKernel_apply_one_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    toyMarkovKernel p hp0 hp1 1 {1} = ENNReal.ofReal (1 - p) := by
  simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

/-- Mass at state `0` after one lifted step of `toyMarkovKernel` in `ℝ≥0∞`. -/
theorem toyMarkovKernel_comp_apply_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : Measure (Fin 2)) :
    (toyMarkovKernel p hp0 hp1 ∘ₘ μ) {0} = ENNReal.ofReal p * μ {1} := by
  rw [Measure.bind_apply (measurableSet_singleton 0) (Kernel.aemeasurable _), lintegral_fintype,
    Fin.sum_univ_two, toyMarkovKernel_apply_zero_zero, toyMarkovKernel_apply_one_zero]
  simp

/-- Mass at state `1` after one lifted step of `toyMarkovKernel` in `ℝ≥0∞`. -/
theorem toyMarkovKernel_comp_apply_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : Measure (Fin 2)) :
    (toyMarkovKernel p hp0 hp1 ∘ₘ μ) {1} = μ {0} + ENNReal.ofReal (1 - p) * μ {1} := by
  rw [Measure.bind_apply (measurableSet_singleton 1) (Kernel.aemeasurable _), lintegral_fintype,
    Fin.sum_univ_two, toyMarkovKernel_apply_zero_one, toyMarkovKernel_apply_one_one]
  simp

private lemma fin2_prob_toReal_add (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    (μ {0}).toReal + (μ {1}).toReal = 1 := by
  have hcompl : ({0} : Set (Fin 2))ᶜ = {1} := by
    ext x
    rcases fin2_eq_zero_or_one x with rfl | rfl <;> simp
  have hsum := prob_add_prob_compl (μ := μ) (measurableSet_singleton 0)
  rw [hcompl] at hsum
  have htoReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top μ {0}) (measure_ne_top μ {1}), ENNReal.toReal_one]
    at htoReal
  exact htoReal

/-- Deterministic affine update formula at state `0`: for any measure `μ` on `Fin 2`,
the updated mass at `0` is `p * (μ {1}).toReal`. -/
theorem toyMarkovKernel_comp_toReal_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : Measure (Fin 2)) :
    ((toyMarkovKernel p hp0 hp1 ∘ₘ μ) {0}).toReal = p * (μ {1}).toReal := by
  rw [toyMarkovKernel_comp_apply_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0]

/-- Deterministic affine update formula at state `1`: for any probability measure `μ` on `Fin 2`,
the updated mass at `1` is `1 - p * (μ {1}).toReal`. -/
theorem toyMarkovKernel_comp_toReal_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : Measure (Fin 2)) [IsProbabilityMeasure μ] :
    ((toyMarkovKernel p hp0 hp1 ∘ₘ μ) {1}).toReal = 1 - p * (μ {1}).toReal := by
  rw [toyMarkovKernel_comp_apply_one,
    ENNReal.toReal_add (measure_ne_top μ {0})
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ {1})),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  have hsum : (μ {0}).toReal + (μ {1}).toReal = 1 := fin2_prob_toReal_add μ
  linarith

/-- `ProbabilityMeasure` version of the deterministic affine update at state `0`. -/
theorem toyMarkovKernel_kernelPushProb_apply_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (Fin 2)) :
    ((kernelPushProb (toyMarkovKernel p hp0 hp1) μ : ProbabilityMeasure (Fin 2)) {0} : ℝ) =
      p * (μ {1} : ℝ) := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  simpa only [Measure.real, toMeasure_kernelPushProb, kernelPush_def] using
    toyMarkovKernel_comp_toReal_zero p hp0 hp1 (μ : Measure (Fin 2))

/-- `ProbabilityMeasure` version of the deterministic affine update at state `1`. -/
theorem toyMarkovKernel_kernelPushProb_apply_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : ProbabilityMeasure (Fin 2)) :
    ((kernelPushProb (toyMarkovKernel p hp0 hp1) μ : ProbabilityMeasure (Fin 2)) {1} : ℝ) =
      1 - p * (μ {1} : ℝ) := by
  rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  simpa only [Measure.real, toMeasure_kernelPushProb, kernelPush_def] using
    toyMarkovKernel_comp_toReal_one p hp0 hp1 (μ : Measure (Fin 2))

/-- Concrete witness with $p = 1/2 \in (0, 1)$ showing `toyMarkovKernel` is a genuine Markov
kernel and computing one step from `Measure.dirac 1`. -/
theorem toyMarkovKernel_strict_unitInterval_witness :
    let p : ℝ := 1 / 2
    let hp0 : 0 ≤ p := by norm_num
    let hp1 : p ≤ 1 := by norm_num
    (0 < p ∧ p < 1) ∧
    IsMarkovKernel (toyMarkovKernel p hp0 hp1) ∧
    ((toyMarkovKernel p hp0 hp1 ∘ₘ Measure.dirac 1) {0}).toReal = 1 / 2 ∧
    ((toyMarkovKernel p hp0 hp1 ∘ₘ Measure.dirac 1) {1}).toReal = 1 / 2 := by
  refine ⟨by norm_num, inferInstance, ?_, ?_⟩
  · rw [toyMarkovKernel_comp_toReal_zero]
    simp
  · rw [toyMarkovKernel_comp_toReal_one]
    simp
    norm_num

end ToyMarkovKernel

end Papers.arxiv_2508_10650
