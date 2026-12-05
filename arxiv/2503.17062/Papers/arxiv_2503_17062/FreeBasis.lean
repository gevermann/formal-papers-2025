module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Spěvák, "Topologically independent
   sets in topological groups and vector spaces", arXiv:2503.17062,
   https://arxiv.org/abs/2503.17062. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17062.ComplexPower
public import Papers.arxiv_2503_17062.NormedMinimal
public import PaperLib.Analysis.LipschitzFree.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.NormedSpace.WeakTopology
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Topologically Linearly Independent Sets in Weak Topologies and Free Bases

This module formalizes the weak-topology finiteness results and the Lipschitz-free basis
characterization of $\ell^1(N)$ from Section 4 of Jan Spěvák's preprint *"Topologically
independent sets in topological groups and vector spaces"* (`arXiv:2503.17062v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with boundary counterexamples
recording formalization notes for neutral-element exclusion.

## Main declarations

* `finite_of_topologicallyLinearlyIndependent_weakSpace`: every topologically linearly independent
  subset of `WeakSpace ℝ X` is finite.
* `exists_infiniteDimensional_t2_forall_topologicallyLinearlyIndependent_finite`:
  `WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)` is an infinite-dimensional Hausdorff real topological
  vector space in which every topologically linearly independent set is finite.
* `exists_infinite_topologicallyLinearlyIndependent_not_image_toWeakSpaceCLM` and
  `exists_continuousLinearMap_injective_not_topologicallyLinearlyIndependent`: continuous linear
  injections need not preserve topological linear independence.
* `IsFreeBasis` and `isFreeBasis_lp_one_single_union_zero`: free bases in real Banach spaces and
  the canonical unit-vector witness in `lp (fun _ : I ↦ ℝ) 1`.
* `isFreeBasis_unit_normalize`, `freeBasisLipschitzFreeEquiv`,
  `lipschitzFreeUnitSeparatedEquivLpOne`, `freeBasisIsoLpOne`, and
  `freeBasisUnconditionalSchauderBasis`: unit normalization of free bases, the canonical
  continuous linear isomorphism $X \simeq_L \ell^1(N)$ via $\mathcal{F}(N \cup \{0\})$, and the
  resulting unconditional Schauder basis of $X$.
* `counterexample_zero_singleton_topologicallyLinearlyIndependent` and
  `counterexample_one_singleton_isKaltonDirectSum`: boundary counterexamples for singleton
  neutral-element subsets `{0}` and `{1}`.

## Source correspondence

* Proposition 4.7 and Remark 4.6(iv):
  `finite_of_topologicallyLinearlyIndependent_weakSpace` and
  `exists_infiniteDimensional_t2_forall_topologicallyLinearlyIndependent_finite`.
* Example 4.8 (lines 562–568 of `arXiv:2503.17062v1`):
  `exists_infinite_topologicallyLinearlyIndependent_not_image_toWeakSpaceCLM` and
  `exists_continuousLinearMap_injective_not_topologicallyLinearlyIndependent`.
* Free basis definition (line 572 of `arXiv:2503.17062v1`): `IsFreeBasis` and
  `isFreeBasis_lp_one_single_union_zero`.
* Theorem 4.9: `isFreeBasis_unit_normalize`,
  `freeBasisIsoLpOne`, and `freeBasisUnconditionalSchauderBasis`.

## Formalization Notes

* In Definition 1.2 and Proposition 4.4 of `arXiv:2503.17062v1`, the condition $0 \notin A$ is
  invoked in the proof of Proposition 4.7 (`\label{PUB}`, `main.tex` line 559) rather than inside
  the displayed neighborhood/norm clauses; on $X = \mathbb{R}$,
  `counterexample_zero_singleton_topologicallyLinearlyIndependent` shows that $A = \{0\}$
  vacuously satisfies both displayed clauses while failing topological independence, linear
  independence, minimality, and uniform minimality.
* In Theorems 1.3, 2.1, and 2.7 and
  Corollary 2.8 of `arXiv:2503.17062v1`, the Kalton direct-sum
  embedding holds trivially for $A = \{1_G\}$ whereas topological independence requires
  $1_G \notin A$; `counterexample_one_singleton_isKaltonDirectSum` verifies this boundary case on
  both `Circle` and `Unit → ℂˣ`.
-/

public section

open Filter Function Metric Set Topology PaperLib
open scoped BigOperators ENNReal NNReal Pointwise

universe u

namespace Papers.arxiv_2503_17062

/-! ### 1. Topologically Linearly Independent Sets in the Weak Topology -/

section WeakTopology

private theorem t2Space_weakSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    T2Space (WeakSpace ℝ X) :=
  (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ X).t2Space

private theorem isWeak_topDualPairing_span_weakSpace (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] (A : Set (WeakSpace ℝ X)) :
    LinearMap.IsWeak (topDualPairing ℝ (Submodule.span ℝ A)).flip := by
  let S := Submodule.span ℝ A
  let g : S → StrongDual ℝ S → ℝ := fun x φ ↦ (topDualPairing ℝ S).flip x φ
  have hle₁ : (inferInstance : TopologicalSpace S) ≤ Pi.topologicalSpace.induced g :=
    (continuous_pi_iff.mpr fun φ ↦ φ.continuous).le_induced
  let r : (StrongDual ℝ S → ℝ) → StrongDual ℝ X → ℝ :=
    fun h f ↦ h ((WeakBilin.eval (topDualPairing ℝ X).flip f).comp S.subtypeL)
  have hr : Continuous r := continuous_pi_iff.mpr fun _ ↦ continuous_apply _
  have hrg :
      r ∘ g =
        (fun (y : WeakSpace ℝ X) (f : StrongDual ℝ X) ↦ (topDualPairing ℝ X).flip y f) ∘
          (Subtype.val : S → WeakSpace ℝ X) := by
    ext x f
    rfl
  have hle₂ : Pi.topologicalSpace.induced g ≤ (inferInstance : TopologicalSpace S) := by
    calc
      Pi.topologicalSpace.induced g
        ≤ (Pi.topologicalSpace.induced r).induced g := induced_mono hr.le_induced
      _ = Pi.topologicalSpace.induced (r ∘ g) := induced_compose
      _ = (inferInstance : TopologicalSpace S) := by rw [hrg, ← induced_compose]; rfl
  exact ⟨le_antisymm hle₁ hle₂⟩

/-- Every topologically linearly independent subset of a real normed space equipped with its weak
topology `WeakSpace ℝ X` is finite. -/
theorem finite_of_topologicallyLinearlyIndependent_weakSpace
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set (WeakSpace ℝ X)} (hA : TopologicallyLinearlyIndependent (WeakSpace ℝ X) A) :
    A.Finite := by
  have : T2Space (WeakSpace ℝ X) := t2Space_weakSpace X
  by_contra hnot
  have hAinf : A.Infinite := hnot
  let emb : ℕ ↪ A := hAinf.natEmbedding
  let a : ℕ → WeakSpace ℝ X := fun n ↦ (emb n).1
  have ha_inj : Function.Injective a := Subtype.val_injective.comp emb.injective
  have ha_mem : ∀ n : ℕ, a n ∈ A := fun n ↦ (emb n).2
  let x : ℕ → X := fun n ↦ (toWeakSpace ℝ X).symm (a n)
  have hx_ne : ∀ n : ℕ, x n ≠ 0 := fun n h0 ↦ by
    have ha0 : a n = 0 := by
      have := congrArg (toWeakSpace ℝ X) h0
      simpa [x] using this
    exact hA.not_zero_mem (ha0 ▸ ha_mem n)
  let u : ℕ → ℤ := fun n ↦ ⌈‖x n‖⁻¹ * ((n : ℝ) + 1)⌉
  have hnorm_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ ‖u n • x n‖ := fun n ↦ by
    have hxn_pos : 0 < ‖x n‖ := norm_pos_iff.mpr (hx_ne n)
    have hceil : ‖x n‖⁻¹ * ((n : ℝ) + 1) ≤ (u n : ℝ) := Int.le_ceil _
    have hmul : (n : ℝ) + 1 ≤ ‖x n‖ * (u n : ℝ) := by
      calc
        (n : ℝ) + 1 = ‖x n‖ * (‖x n‖⁻¹ * ((n : ℝ) + 1)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hxn_pos.ne', one_mul]
        _ ≤ ‖x n‖ * (u n : ℝ) := mul_le_mul_of_nonneg_left hceil hxn_pos.le
    have hu_pos : 0 < (u n : ℝ) := by
      have hpos1 : 0 < (n : ℝ) + 1 := by positivity
      exact pos_of_mul_pos_right (hpos1.trans_le hmul) hxn_pos.le
    rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, abs_of_pos hu_pos, mul_comm]
    exact hmul
  have hweak : LinearMap.IsWeak (topDualPairing ℝ (Submodule.span ℝ A)).flip :=
    isWeak_topDualPairing_span_weakSpace X A
  have hK : IsAddKaltonDirectSum (WeakSpace ℝ X) A :=
    (isAddKaltonDirectSum_iff_isWeak_span hA.topologicallyAddIndependent).mpr hweak
  have hacs : AbsolutelyCauchyAddSummable (WeakSpace ℝ X) A :=
    (topologicallyAddIndependent_and_absolutelyCauchyAddSummable_of_isAddKaltonDirectSum
      hA.not_zero_mem hK).2
  have htendsto :
      Tendsto (fun n ↦ toWeakSpace ℝ X (u n • x n)) atTop (𝓝 (toWeakSpace ℝ X (0 : X))) := by
    rw [map_zero, Filter.tendsto_def]
    intro V hV
    obtain ⟨F, _, hFV⟩ := hacs V hV
    let S : Finset ℕ := F.preimage a ha_inj.injOn
    let N : ℕ := S.sup (fun k ↦ k + 1)
    rw [Filter.mem_atTop_sets]
    refine ⟨N, fun n hn ↦ hFV ?_⟩
    have hnS : n ∉ S := fun hmem ↦ by
      have hle : n + 1 ≤ N := Finset.le_sup (f := fun k ↦ k + 1) hmem
      omega
    have haF : a n ∉ (F : Set (WeakSpace ℝ X)) := fun hmem ↦
      hnS (Finset.mem_preimage.mpr hmem)
    have hmem_diff : a n ∈ A \ (F : Set (WeakSpace ℝ X)) := ⟨ha_mem n, haF⟩
    have heq : toWeakSpace ℝ X (u n • x n) = u n • a n := by
      simp [x, map_zsmul]
    change toWeakSpace ℝ X (u n • x n) ∈ AddSubgroup.closure (A \ (F : Set (WeakSpace ℝ X)))
    rw [heq]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hmem_diff) (u n)
  have hbdd : Bornology.IsBounded (Set.range (fun n ↦ u n • x n)) :=
    htendsto.isBounded_range_of_toWeakSpace
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : ‖u n • x n‖ ≤ C := hC (u n • x n) ⟨n, rfl⟩
  have hge := hnorm_ge n
  linarith

/-- There exists an infinite-dimensional Hausdorff real topological vector space in which every
topologically linearly independent subset is finite. -/
theorem exists_infiniteDimensional_t2_forall_topologicallyLinearlyIndependent_finite :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E)
      (_ : IsTopologicalAddGroup E) (_ : ContinuousSMul ℝ E) (_ : T2Space E),
      ¬ FiniteDimensional ℝ E ∧
        ∀ A : Set E, TopologicallyLinearlyIndependent E A → A.Finite := by
  let B := lp (fun _ : ℕ ↦ ℝ) 2
  refine ⟨WeakSpace ℝ B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, t2Space_weakSpace B, ?_, fun _ hA ↦
      finite_of_topologicallyLinearlyIndependent_weakSpace hA⟩
  intro hfin
  have : FiniteDimensional ℝ (WeakSpace ℝ B) := hfin
  have hfinB : FiniteDimensional ℝ B := Module.Finite.equiv (toWeakSpace ℝ B).symm
  exact NormedSpace.not_finiteDimensional_lp_two_nat hfinB

/-- For every infinite-dimensional real normed space `X`, the continuous linear injection
`toWeakSpaceCLM ℝ X : X →L[ℝ] WeakSpace ℝ X` maps some infinite topologically linearly
independent subset of `X` onto a set that is not topologically linearly independent in
`WeakSpace ℝ X`. -/
theorem exists_infinite_topologicallyLinearlyIndependent_not_image_toWeakSpaceCLM
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (hinf : ¬ FiniteDimensional ℝ X) :
    ∃ A : Set X, A.Infinite ∧ TopologicallyLinearlyIndependent X A ∧
      ¬ TopologicallyLinearlyIndependent (WeakSpace ℝ X) (toWeakSpaceCLM ℝ X '' A) := by
  obtain ⟨A, _, hAinf, hAtli⟩ :=
    exists_countablyInfinite_set_topologicallyLinearlyIndependent_of_not_finiteDimensional hinf
  refine ⟨A, hAinf, hAtli, fun himg ↦ ?_⟩
  have hfin : (toWeakSpaceCLM ℝ X '' A).Finite :=
    finite_of_topologicallyLinearlyIndependent_weakSpace himg
  exact (hAinf.image (toWeakSpace ℝ X).injective.injOn) hfin

/-- Continuous linear injections between Hausdorff real topological vector spaces do not
necessarily preserve topological linear independence. -/
theorem exists_continuousLinearMap_injective_not_topologicallyLinearlyIndependent :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (F : Type) (_ : AddCommGroup F) (_ : Module ℝ F) (_ : TopologicalSpace F)
      (_ : IsTopologicalAddGroup F) (_ : ContinuousSMul ℝ F) (_ : T2Space F)
      (ι : E →L[ℝ] F) (A : Set E),
      Function.Injective ι ∧ A.Infinite ∧
        TopologicallyLinearlyIndependent E A ∧
        ¬ TopologicallyLinearlyIndependent F (ι '' A) := by
  let B := lp (fun _ : ℕ ↦ ℝ) 2
  obtain ⟨A, hAinf, hAtli, hnot⟩ :=
    exists_infinite_topologicallyLinearlyIndependent_not_image_toWeakSpaceCLM
      NormedSpace.not_finiteDimensional_lp_two_nat
  exact ⟨B, inferInstance, inferInstance, WeakSpace ℝ B, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, t2Space_weakSpace B, toWeakSpaceCLM ℝ B, A,
    (toWeakSpace ℝ B).injective, hAinf, hAtli, hnot⟩

end WeakTopology

/-! ### 2. Free Bases of Banach Spaces -/

section FreeBasis

/-- A subset `N` of a real normed space `X` is a **free basis** of `X` if `N` is closed, contains
`0`, and every Lipschitz map `f : N → Y` into a real Banach space `Y` with `f 0 = 0` admits a
unique bounded linear extension `fhat : X →L[ℝ] Y`. -/
def IsFreeBasis {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : Set X) : Prop :=
  IsClosed N ∧ ∃ h0 : (0 : X) ∈ N,
    ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (f : ↥N → Y), Metric.IsLipschitz f → f ⟨0, h0⟩ = 0 →
        ∃! fhat : X →L[ℝ] Y, ∀ x : ↥N, fhat x.1 = f x

/-- Definitional unfolding of `IsFreeBasis`. -/
theorem isFreeBasis_def {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : Set X) :
    IsFreeBasis N =
      (IsClosed N ∧ ∃ h0 : (0 : X) ∈ N,
        ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
          (f : ↥N → Y), Metric.IsLipschitz f → f ⟨0, h0⟩ = 0 →
            ∃! fhat : X →L[ℝ] Y, ∀ x : ↥N, fhat x.1 = f x) := by
  rfl

/-- Characterization of `IsFreeBasis`. -/
@[simp]
theorem isFreeBasis_iff {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : Set X) :
    IsFreeBasis N ↔
      IsClosed N ∧ ∃ h0 : (0 : X) ∈ N,
        ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
          (f : ↥N → Y), Metric.IsLipschitz f → f ⟨0, h0⟩ = 0 →
            ∃! fhat : X →L[ℝ] Y, ∀ x : ↥N, fhat x.1 = f x := by
  rfl

/-- Every free basis of a real normed space is closed. -/
theorem IsFreeBasis.isClosed {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : Set X} (hN : IsFreeBasis N) : IsClosed N := by
  exact hN.1

/-- Every free basis of a real normed space contains `0`. -/
theorem IsFreeBasis.zero_mem {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : Set X} (hN : IsFreeBasis N) : (0 : X) ∈ N := by
  exact hN.2.1

/-- Unique bounded linear extension of a basepoint-preserving Lipschitz map from a free basis. -/
theorem IsFreeBasis.existsUnique_extend {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {N : Set X} (hN : IsFreeBasis N)
    {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : ↥N → Y) (hf : Metric.IsLipschitz f) (hf0 : f ⟨0, hN.zero_mem⟩ = 0) :
    ∃! fhat : X →L[ℝ] Y, ∀ x : ↥N, fhat x.1 = f x := by
  exact hN.2.2 f hf hf0

private theorem isClosed_of_uniformly_separated {X : Type*} [MetricSpace X] {S : Set X}
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) :
    IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  obtain ⟨x, hxS, hxz⟩ := Metric.mem_closure_iff.mp hz (δ / 2) (half_pos hδ)
  have hsub : S ∩ Metric.ball z (δ / 2) ⊆ {x} := by
    rintro y ⟨hyS, hyz⟩
    rw [mem_singleton_iff]
    by_contra hyx
    have h1 : δ ≤ dist x y := hsep x hxS y hyS (Ne.symm hyx)
    have h2 : dist x y < δ := by
      calc
        dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ = dist z x + dist y z := by rw [dist_comm x z, dist_comm z y]
        _ < δ / 2 + δ / 2 := add_lt_add hxz (Metric.mem_ball.mp hyz)
        _ = δ := add_halves δ
    linarith
  have hz_cl : z ∈ closure (S ∩ Metric.ball z (δ / 2)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hyS, hyz⟩ := Metric.mem_closure_iff.mp hz (min ε (δ / 2)) (lt_min hε (half_pos hδ))
    refine ⟨y, ⟨hyS, Metric.mem_ball.mpr ?_⟩, lt_of_lt_of_le hyz (min_le_left _ _)⟩
    rw [dist_comm]
    exact lt_of_lt_of_le hyz (min_le_right _ _)
  have hxz_eq : z = x := by
    have hz_sing : z ∈ closure ({x} : Set X) := closure_mono hsub hz_cl
    rwa [closure_singleton, mem_singleton_iff] at hz_sing
  rwa [hxz_eq]

/-- For any index type `I : Type u` with decidable equality, the standard unit coordinate vectors
together with `0` form a free basis of `lp (fun _ : I ↦ ℝ) 1`. -/
theorem isFreeBasis_lp_one_single_union_zero (I : Type u) [DecidableEq I] :
    IsFreeBasis
      (Set.range (fun i : I ↦ lp.single (1 : ℝ≥0∞) i (1 : ℝ)) ∪
        {(0 : lp (fun _ : I ↦ ℝ) 1)}) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let E := lp (fun _ : I ↦ ℝ) 1
  let e : I → E := fun i ↦ lp.single 1 i (1 : ℝ)
  let S : Set E := Set.range e ∪ {0}
  have he_norm : ∀ i : I, ‖e i‖ = 1 := fun i ↦ by
    dsimp only [e]
    rw [lp.norm_single zero_lt_one, norm_one]
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ dist x y := by
    intro x hx y hy hxy
    rcases hx with ⟨i, rfl⟩ | rfl
    · rcases hy with ⟨j, rfl⟩ | rfl
      · have hij : i ≠ j := fun h ↦ hxy (congrArg e h)
        rw [dist_eq_norm]
        have hcomp : |(e i - e j) i| ≤ ‖e i - e j‖ := by
          simpa [Real.norm_eq_abs] using
            lp.norm_apply_le_norm (E := fun _ : I ↦ ℝ) (p := 1) one_ne_zero (e i - e j) i
        have hval : (e i - e j) i = 1 := by
          rw [congrFun (lp.coeFn_sub (e i) (e j)) i, Pi.sub_apply,
            lp.single_apply_self (E := fun _ : I ↦ ℝ) 1 i (1 : ℝ),
            lp.single_apply_ne (E := fun _ : I ↦ ℝ) 1 j (1 : ℝ) hij, sub_zero]
        rw [hval, abs_one] at hcomp
        exact hcomp
      · rw [dist_zero_right, he_norm]
    · rcases hy with ⟨j, rfl⟩ | rfl
      · rw [dist_zero_left, he_norm]
      · exact (hxy rfl).elim
  refine ⟨isClosed_of_uniformly_separated zero_lt_one hsep, Or.inr rfl, ?_⟩
  intro Y _ _ _ f hf hf0
  let L : ℝ := Metric.lipschitzSeminorm f
  let u : I → ↥S := fun i ↦ ⟨e i, Or.inl ⟨i, rfl⟩⟩
  have hfu_bound : ∀ i : I, ‖f (u i)‖ ≤ L := fun i ↦ by
    calc
      ‖f (u i)‖ = dist (f (u i)) (f ⟨0, Or.inr rfl⟩) := by rw [hf0, dist_zero_right]
      _ ≤ L * dist (u i) ⟨0, Or.inr rfl⟩ := Metric.dist_le_lipschitzSeminorm_mul_dist hf _ _
      _ = L * ‖e i‖ := by rw [Subtype.dist_eq, dist_zero_right]
      _ = L := by rw [he_norm, mul_one]
  have hnorm_sum : ∀ x : E, Summable (fun i : I ↦ ‖x i‖) ∧ ∑' i : I, ‖x i‖ = ‖x‖ := fun x ↦ by
    have hp : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
    have hsum : Summable (fun i : I ↦ ‖x i‖ ^ (1 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
    have hnorm := lp.norm_eq_tsum_rpow (f := x) (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [hp, Real.rpow_one, div_self one_ne_zero] at hsum hnorm
    exact ⟨hsum, hnorm.symm⟩
  have hterm_le : ∀ (x : E) (i : I), ‖x i • f (u i)‖ ≤ L * ‖x i‖ := fun x i ↦ by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hfu_bound i) (norm_nonneg _)
  have hsummable_norm : ∀ x : E, Summable (fun i : I ↦ ‖x i • f (u i)‖) := fun x ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le x) ((hnorm_sum x).1.mul_left L)
  have hsummable : ∀ x : E, Summable (fun i : I ↦ x i • f (u i)) := fun x ↦
    (hsummable_norm x).of_norm
  let fhatLin : E →ₗ[ℝ] Y :=
    { toFun := fun x ↦ ∑' i : I, x i • f (u i)
      map_add' := fun x y ↦ by
        have hadd : ∀ i : I, (x + y) i = x i + y i := congrFun (lp.coeFn_add x y)
        simp only [hadd, add_smul]
        exact (hsummable x).tsum_add (hsummable y)
      map_smul' := fun c x ↦ by
        have hsmul : ∀ i : I, (c • x) i = c * x i := congrFun (lp.coeFn_smul c x)
        simp only [hsmul, mul_smul, RingHom.id_apply]
        exact (hsummable x).tsum_const_smul c }
  let fhat : E →L[ℝ] Y :=
    fhatLin.mkContinuous L fun x ↦ by
      calc
        ‖fhatLin x‖ ≤ ∑' i : I, ‖x i • f (u i)‖ :=
          norm_tsum_le_tsum_norm (hsummable_norm x)
        _ ≤ ∑' i : I, L * ‖x i‖ :=
          Summable.tsum_le_tsum (hterm_le x) (hsummable_norm x) ((hnorm_sum x).1.mul_left L)
        _ = L * ∑' i : I, ‖x i‖ := tsum_mul_left
        _ = L * ‖x‖ := by rw [(hnorm_sum x).2]
  have hext : ∀ x : ↥S, fhat x.1 = f x := by
    rintro ⟨x, ⟨i, rfl⟩ | rfl⟩
    · change ∑' j : I, (e i j) • f (u j) = f (u i)
      rw [tsum_eq_single i]
      · dsimp only [e]
        rw [lp.single_apply_self (E := fun _ : I ↦ ℝ) 1 i (1 : ℝ), one_smul]
      · intro j hj
        dsimp only [e]
        rw [lp.single_apply_ne (E := fun _ : I ↦ ℝ) 1 i (1 : ℝ) hj, zero_smul]
    · simp [hf0]
  refine ⟨fhat, hext, fun g hg ↦ ?_⟩
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hsingle : ∀ i : I, g (e i) = fhat (e i) := fun i ↦
    (hg (u i)).trans (hext (u i)).symm
  have hsum_x : HasSum (fun i : I ↦ x i • e i) x :=
    (lp.hasSum_single ENNReal.one_ne_top x).congr_fun fun i ↦ by
      dsimp only [e]
      rw [← lp.single_smul, smul_eq_mul, mul_one]
  have hg_sum : HasSum (fun i : I ↦ x i • g (e i)) (g x) :=
    (hsum_x.map g g.continuous).congr_fun fun i ↦ (map_smul g (x i) (e i)).symm
  have hfhat_sum : HasSum (fun i : I ↦ x i • fhat (e i)) (fhat x) :=
    (hsum_x.map fhat fhat.continuous).congr_fun fun i ↦ (map_smul fhat (x i) (e i)).symm
  simp only [hsingle] at hg_sum
  exact hg_sum.unique hfhat_sum

end FreeBasis

/-! ### 3. Canonical Isomorphism $X \simeq_L \ell^1(N)$ and Unconditional Schauder Basis -/

section FreeBasisLpOne

private theorem mkOfLipschitzWith_apply {α : Type*} [PseudoMetricSpace α] {o : α}
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : α → Y) {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f o = 0) (x : α) :
    LipZeroMap.mkOfLipschitzWith f hf h0 x = f x :=
  congrFun (LipZeroMap.coe_mkOfLipschitzWith f hf h0) x

private theorem norm_smul_inv_norm_eq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private theorem uniformlyMinimal_separation {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Set X} (hM : TopologicallyLinearlyIndependent X M) :
    ∃ K : ℝ, 0 < K ∧
      (∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ → K ≤ dist (‖m₁‖⁻¹ • m₁) (‖m₂‖⁻¹ • m₂)) ∧
      (∀ m₁ ∈ M, ∀ m₂ ∈ M, m₁ ≠ m₂ → (K / 2) * (‖m₁‖ + ‖m₂‖) ≤ dist m₁ m₂) := by
  obtain ⟨K, hKpos, hK⟩ :=
    uniformlyMinimal_iff.mp (topologicallyLinearlyIndependent_iff_uniformlyMinimal.mp hM)
  refine ⟨K, hKpos, fun m₁ hm₁ m₂ hm₂ hne ↦ ?_, fun m₁ hm₁ m₂ hm₂ hne ↦ ?_⟩
  · have hm₂_mem : ‖m₂‖⁻¹ • m₂ ∈ closure (Submodule.span ℝ (M \ {m₁}) : Set X) :=
      subset_closure (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hm₂, hne.symm⟩))
    exact (hK m₁ hm₁).trans (Metric.infDist_le_dist_of_mem hm₂_mem)
  · have hm₁_ne : m₁ ≠ 0 := fun h ↦ hM.not_zero_mem (h ▸ hm₁)
    have hm₂_ne : m₂ ≠ 0 := fun h ↦ hM.not_zero_mem (h ▸ hm₂)
    have h1 : K * ‖m₁‖ ≤ dist m₁ m₂ := by
      have hm₂_mem : ‖m₁‖⁻¹ • m₂ ∈ closure (Submodule.span ℝ (M \ {m₁}) : Set X) :=
        subset_closure (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hm₂, hne.symm⟩))
      have hdist := (hK m₁ hm₁).trans (Metric.infDist_le_dist_of_mem hm₂_mem)
      rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, norm_norm, ← dist_eq_norm] at hdist
      calc
        K * ‖m₁‖ ≤ (‖m₁‖⁻¹ * dist m₁ m₂) * ‖m₁‖ :=
          mul_le_mul_of_nonneg_right hdist (norm_nonneg m₁)
        _ = dist m₁ m₂ := by
          rw [mul_comm ‖m₁‖⁻¹, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm₁_ne), mul_one]
    have h2 : K * ‖m₂‖ ≤ dist m₁ m₂ := by
      have hm₁_mem : ‖m₂‖⁻¹ • m₁ ∈ closure (Submodule.span ℝ (M \ {m₂}) : Set X) :=
        subset_closure (Submodule.smul_mem _ _ (Submodule.subset_span ⟨hm₁, hne⟩))
      have hdist := (hK m₂ hm₂).trans (Metric.infDist_le_dist_of_mem hm₁_mem)
      rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, norm_norm, ← dist_eq_norm,
        dist_comm m₂ m₁] at hdist
      calc
        K * ‖m₂‖ ≤ (‖m₂‖⁻¹ * dist m₁ m₂) * ‖m₂‖ :=
          mul_le_mul_of_nonneg_right hdist (norm_nonneg m₂)
        _ = dist m₁ m₂ := by
          rw [mul_comm ‖m₂‖⁻¹, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm₂_ne), mul_one]
    linarith

/-- If `M` is topologically linearly independent in a real normed space `X` and `M ∪ {0}` is a
free basis of `X`, then `N ∪ {0}` is also a free basis of `X`, where
`N = {‖m‖⁻¹ • m | m ∈ M}` is the unit normalization of `M`. -/
theorem isFreeBasis_unit_normalize {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {M : Set X} (hM : TopologicallyLinearlyIndependent X M)
    (hfree : IsFreeBasis (M ∪ {0})) :
    IsFreeBasis (((fun m : X ↦ ‖m‖⁻¹ • m) '' M) ∪ {0}) := by
  classical
  let N : Set X := (fun m : X ↦ ‖m‖⁻¹ • m) '' M
  obtain ⟨K, hKpos, hKunit, hKpair⟩ := uniformlyMinimal_separation hM
  have hN_unit : ∀ n ∈ N, ‖n‖ = 1 := by
    rintro _ ⟨m, hm, rfl⟩
    exact norm_smul_inv_norm_eq_one (fun h ↦ hM.not_zero_mem (h ▸ hm))
  let δ : ℝ := min K 1
  have hδpos : 0 < δ := lt_min hKpos zero_lt_one
  have hsep : ∀ x ∈ N ∪ {0}, ∀ y ∈ N ∪ {0}, x ≠ y → δ ≤ dist x y := by
    intro x hx y hy hxy
    rcases hx with hxN | rfl
    · rcases hy with hyN | rfl
      · obtain ⟨m₁, hm₁, rfl⟩ := hxN
        obtain ⟨m₂, hm₂, rfl⟩ := hyN
        have hmne : m₁ ≠ m₂ := fun h ↦ hxy (congrArg (fun m : X ↦ ‖m‖⁻¹ • m) h)
        exact (min_le_left K 1).trans (hKunit m₁ hm₁ m₂ hm₂ hmne)
      · rw [dist_zero_right, hN_unit x hxN]
        exact min_le_right K 1
    · rcases hy with hyN | rfl
      · rw [dist_zero_left, hN_unit y hyN]
        exact min_le_right K 1
      · exact (hxy rfl).elim
  have hNclosed : IsClosed (N ∪ {0}) := isClosed_of_uniformly_separated hδpos hsep
  refine ⟨hNclosed, Or.inr rfl, ?_⟩
  intro Y _ _ _ f hf hf0
  let L : ℝ := Metric.lipschitzSeminorm f
  have hL_nn : 0 ≤ L := Metric.lipschitzSeminorm_nonneg f
  let u : M → ↥(N ∪ {0}) := fun m ↦ ⟨‖m.1‖⁻¹ • m.1, Or.inl ⟨m.1, m.2, rfl⟩⟩
  have hfu_bound : ∀ m : M, ‖f (u m)‖ ≤ L := fun m ↦ by
    calc
      ‖f (u m)‖ = dist (f (u m)) (f ⟨0, Or.inr rfl⟩) := by rw [hf0, dist_zero_right]
      _ ≤ L * dist (u m) ⟨0, Or.inr rfl⟩ := Metric.dist_le_lipschitzSeminorm_mul_dist hf _ _
      _ = L * ‖(u m).1‖ := by rw [Subtype.dist_eq, dist_zero_right]
      _ = L := by rw [hN_unit (u m).1 ⟨m.1, m.2, rfl⟩, mul_one]
  let g : ↥(M ∪ {0}) → Y := fun x ↦
    if hx : x.1 ∈ M then ‖x.1‖ • f (u ⟨x.1, hx⟩) else 0
  have hg0 : g ⟨0, hfree.zero_mem⟩ = 0 := by simp [g, hM.not_zero_mem]
  have hgm : ∀ (m : X) (hm : m ∈ M), g ⟨m, Or.inl hm⟩ = ‖m‖ • f (u ⟨m, hm⟩) := fun m hm ↦ by
    simp [g, hm]
  let C : ℝ := max L (2 * L / K)
  have hC_nn : 0 ≤ C := le_max_of_le_left hL_nn
  have hglip : Metric.IsLipschitz g := by
    refine ⟨Real.toNNReal C, LipschitzWith.of_dist_le' fun x y ↦ ?_⟩
    by_cases hx : x.1 ∈ M <;> by_cases hy : y.1 ∈ M
    · by_cases hxy : x = y
      · subst hxy
        simp
      · have hxy1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        have hpair := hKpair x.1 hx y.1 hy hxy1
        have hdist_xy : (‖x.1‖ + ‖y.1‖) ≤ (2 / K) * dist x y := by
          have hmul : (K / 2) * (‖x.1‖ + ‖y.1‖) ≤ dist x y := hpair
          calc
            ‖x.1‖ + ‖y.1‖ = (2 / K) * ((K / 2) * (‖x.1‖ + ‖y.1‖)) := by
              field_simp [hKpos.ne']
            _ ≤ (2 / K) * dist x y := mul_le_mul_of_nonneg_left hmul (by positivity)
        calc
          dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := by
            rw [dist_eq_norm]
            exact norm_sub_le _ _
          _ = ‖x.1‖ * ‖f (u ⟨x.1, hx⟩)‖ + ‖y.1‖ * ‖f (u ⟨y.1, hy⟩)‖ := by
            simp [g, hx, hy, norm_smul]
          _ ≤ ‖x.1‖ * L + ‖y.1‖ * L :=
            add_le_add (mul_le_mul_of_nonneg_left (hfu_bound ⟨x.1, hx⟩) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hfu_bound ⟨y.1, hy⟩) (norm_nonneg _))
          _ = L * (‖x.1‖ + ‖y.1‖) := by ring
          _ ≤ L * ((2 / K) * dist x y) := mul_le_mul_of_nonneg_left hdist_xy hL_nn
          _ = (2 * L / K) * dist x y := by ring
          _ ≤ C * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · have hy0 : y.1 = 0 := by
        rcases y.2 with hyM | hy0
        · exact (hy hyM).elim
        · exact hy0
      calc
        dist (g x) (g y) = ‖x.1‖ * ‖f (u ⟨x.1, hx⟩)‖ := by
          simp [g, hx, hy, dist_zero_right, norm_smul]
        _ ≤ ‖x.1‖ * L := mul_le_mul_of_nonneg_left (hfu_bound ⟨x.1, hx⟩) (norm_nonneg _)
        _ = L * dist x y := by
          rw [mul_comm, Subtype.dist_eq, hy0, dist_zero_right]
        _ ≤ C * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · have hx0 : x.1 = 0 := by
        rcases x.2 with hxM | hx0
        · exact (hx hxM).elim
        · exact hx0
      calc
        dist (g x) (g y) = ‖y.1‖ * ‖f (u ⟨y.1, hy⟩)‖ := by
          simp [g, hx, hy, dist_zero_left, norm_smul]
        _ ≤ ‖y.1‖ * L := mul_le_mul_of_nonneg_left (hfu_bound ⟨y.1, hy⟩) (norm_nonneg _)
        _ = L * dist x y := by
          rw [mul_comm, Subtype.dist_eq, hx0, dist_zero_left]
        _ ≤ C * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · simp only [g, hx, hy, ↓reduceDIte, dist_self]
      exact mul_nonneg hC_nn dist_nonneg
  obtain ⟨fhat, hfhat_ext, hfhat_uniq⟩ := hfree.existsUnique_extend g hglip hg0
  have hextN : ∀ z : ↥(N ∪ {0}), fhat z.1 = f z := by
    rintro ⟨z, ⟨m, hm, rfl⟩ | rfl⟩
    · have hm_ne : m ≠ 0 := fun h ↦ hM.not_zero_mem (h ▸ hm)
      have hm_norm_ne : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm_ne
      have h1 : fhat m = ‖m‖ • f (u ⟨m, hm⟩) := by
        simpa [hgm m hm] using hfhat_ext ⟨m, Or.inl hm⟩
      calc
        fhat (‖m‖⁻¹ • m) = ‖m‖⁻¹ • fhat m := map_smul fhat _ _
        _ = ‖m‖⁻¹ • (‖m‖ • f (u ⟨m, hm⟩)) := by rw [h1]
        _ = (‖m‖⁻¹ * ‖m‖) • f (u ⟨m, hm⟩) := smul_smul _ _ _
        _ = f (u ⟨m, hm⟩) := by rw [inv_mul_cancel₀ hm_norm_ne, one_smul]
    · simp [hf0]
  refine ⟨fhat, hextN, fun fhat' hfhat' ↦ hfhat_uniq fhat' ?_⟩
  rintro ⟨x, hxM | rfl⟩
  · have hm_ne : x ≠ 0 := fun h ↦ hM.not_zero_mem (h ▸ hxM)
    have h1 : fhat' (‖x‖⁻¹ • x) = f (u ⟨x, hxM⟩) := hfhat' (u ⟨x, hxM⟩)
    calc
      fhat' x = fhat' (‖x‖ • (‖x‖⁻¹ • x)) := by
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm_ne), one_smul]
      _ = ‖x‖ • fhat' (‖x‖⁻¹ • x) := map_smul fhat' _ _
      _ = ‖x‖ • f (u ⟨x, hxM⟩) := by rw [h1]
      _ = g ⟨x, Or.inl hxM⟩ := (hgm x hxM).symm
  · simp [hg0]

private noncomputable def freeBasisToLipschitzFreeCLM {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : IsFreeBasis S) :
    X →L[ℝ] LipschitzFree ↥S ⟨0, hS.zero_mem⟩ :=
  let o : ↥S := ⟨0, hS.zero_mem⟩
  Classical.choose (hS.existsUnique_extend (LipschitzFree.dirac o)
    (LipschitzFree.lipschitzWith_dirac o).isLipschitz
    (LipschitzFree.dirac_basepoint o)).exists

private theorem freeBasisToLipschitzFreeCLM_apply_mem {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} (hS : IsFreeBasis S) (x : ↥S) :
    freeBasisToLipschitzFreeCLM hS x.1 = LipschitzFree.dirac ⟨0, hS.zero_mem⟩ x := by
  let o : ↥S := ⟨0, hS.zero_mem⟩
  exact (Classical.choose_spec (hS.existsUnique_extend (LipschitzFree.dirac o)
    (LipschitzFree.lipschitzWith_dirac o).isLipschitz
    (LipschitzFree.dirac_basepoint o)).exists) x

/-- Any real Banach space `X` with a free basis `S` is canonically linearly homeomorphic to the
Lipschitz-free space `LipschitzFree ↥S ⟨0, hS.zero_mem⟩`. -/
noncomputable def freeBasisLipschitzFreeEquiv {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : Set X} (hS : IsFreeBasis S) :
    X ≃L[ℝ] LipschitzFree ↥S ⟨0, hS.zero_mem⟩ :=
  let o : ↥S := ⟨0, hS.zero_mem⟩
  let Φ : LipschitzFree ↥S o →L[ℝ] X :=
    LipschitzFree.lift
      (LipZeroMap.mkOfLipschitzWith Subtype.val (LipschitzWith.subtype_val S) rfl)
  let Ψ : X →L[ℝ] LipschitzFree ↥S o := freeBasisToLipschitzFreeCLM hS
  have hΨ_ext : ∀ x : ↥S, Ψ x.1 = LipschitzFree.dirac o x :=
    freeBasisToLipschitzFreeCLM_apply_mem hS
  have hΦΨ : Φ.comp Ψ = ContinuousLinearMap.id ℝ X :=
    (hS.existsUnique_extend Subtype.val (LipschitzWith.subtype_val S).isLipschitz rfl).unique
      (fun x ↦ by
        rw [ContinuousLinearMap.comp_apply, hΨ_ext x]
        exact (LipschitzFree.lift_dirac _ x).trans (mkOfLipschitzWith_apply _ _ _ x))
      (fun _ ↦ rfl)
  have hΨΦ : Ψ.comp Φ = ContinuousLinearMap.id ℝ (LipschitzFree ↥S o) :=
    LipschitzFree.ext_dirac fun x ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        (LipschitzFree.lift_dirac _ x).trans (mkOfLipschitzWith_apply _ _ _ x), hΨ_ext x]
  ContinuousLinearEquiv.equivOfInverse Ψ Φ
    (fun x ↦ DFunLike.congr_fun hΦΨ x)
    (fun μ ↦ DFunLike.congr_fun hΨΦ μ)

/-- `freeBasisLipschitzFreeEquiv` maps each element of the free basis `S` to its Dirac mass. -/
@[simp]
theorem freeBasisLipschitzFreeEquiv_apply_mem {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : Set X} (hS : IsFreeBasis S) (x : ↥S) :
    freeBasisLipschitzFreeEquiv hS x.1 = LipschitzFree.dirac ⟨0, hS.zero_mem⟩ x := by
  change freeBasisToLipschitzFreeCLM hS x.1 = _
  exact freeBasisToLipschitzFreeCLM_apply_mem hS x

/-- The inverse of `freeBasisLipschitzFreeEquiv` evaluates a Dirac mass at `x : S` to `x.1`. -/
@[simp]
theorem freeBasisLipschitzFreeEquiv_symm_dirac {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {S : Set X} (hS : IsFreeBasis S) (x : ↥S) :
    (freeBasisLipschitzFreeEquiv hS).symm (LipschitzFree.dirac ⟨0, hS.zero_mem⟩ x) = x.1 := by
  have h := congrArg (freeBasisLipschitzFreeEquiv hS).symm
    (freeBasisLipschitzFreeEquiv_apply_mem hS x)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h.symm

private theorem exists_lipschitzFreeUnitSeparatedEquivLpOne {X : Type u} [NormedAddCommGroup X]
    {N : Set X} (hN_unit : ∀ n ∈ N, ‖n‖ = 1)
    {K : ℝ} (hKpos : 0 < K) (hKsep : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → K ≤ dist n₁ n₂) :
    ∃ e : LipschitzFree ↥(N ∪ {0}) ⟨0, Or.inr (mem_singleton 0)⟩ ≃L[ℝ] lp (fun _ : N ↦ ℝ) 1,
      ∀ (n : ↥N) [DecidableEq ↥N],
        e (LipschitzFree.dirac (M := ↥(N ∪ {0}))
            ⟨0, Or.inr (mem_singleton 0)⟩ ⟨n.1, Or.inl n.2⟩) =
          lp.single (1 : ℝ≥0∞) n (1 : ℝ) := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let S := N ∪ {0}
  let o : ↥S := ⟨0, Or.inr (mem_singleton 0)⟩
  let E₁ := lp (fun _ : N ↦ ℝ) 1
  have hN0 : (0 : X) ∉ N := fun h0 ↦ by
    have := hN_unit 0 h0
    norm_num at this
  let incN : N → ↥S := fun n ↦ ⟨n.1, Or.inl n.2⟩
  let f₀ : ↥S → E₁ := fun x ↦
    if hx : x.1 ∈ N then lp.single 1 (⟨x.1, hx⟩ : N) (1 : ℝ) else 0
  have hf₀_zero : f₀ o = 0 := by simp [f₀, o, hN0]
  have hf₀_mem : ∀ n : N, f₀ (incN n) = lp.single 1 n (1 : ℝ) := fun n ↦ by
    simp [f₀, incN, n.2]
  let δ : ℝ := min K 1
  have hδpos : 0 < δ := lt_min hKpos zero_lt_one
  have hsepS : ∀ x y : ↥S, x ≠ y → δ ≤ dist x y := fun x y hxy ↦ by
    rcases x.2 with hxN | hx0
    · rcases y.2 with hyN | hy0
      · exact (min_le_left K 1).trans (hKsep x.1 hxN y.1 hyN (fun h ↦ hxy (Subtype.ext h)))
      · rw [Subtype.dist_eq, hy0, dist_zero_right, hN_unit x.1 hxN]
        exact min_le_right K 1
    · rcases y.2 with hyN | hy0
      · rw [Subtype.dist_eq, hx0, dist_zero_left, hN_unit y.1 hyN]
        exact min_le_right K 1
      · exact (hxy (Subtype.ext (hx0.trans hy0.symm))).elim
  have hf₀_norm : ∀ x : ↥S, ‖f₀ x‖ ≤ 1 := fun x ↦ by
    by_cases hx : x.1 ∈ N
    · simp only [f₀, hx, ↓reduceDIte]
      rw [lp.norm_single zero_lt_one, norm_one]
    · simp [f₀, hx]
  have hf₀_lip : LipschitzWith (Real.toNNReal (2 / δ)) f₀ :=
    LipschitzWith.of_dist_le' fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy
        simp
      · calc
          dist (f₀ x) (f₀ y) ≤ ‖f₀ x‖ + ‖f₀ y‖ := by
            rw [dist_eq_norm]
            exact norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hf₀_norm x) (hf₀_norm y)
          _ = (2 / δ) * δ := by field_simp [hδpos.ne']; ring
          _ ≤ (2 / δ) * dist x y := mul_le_mul_of_nonneg_left (hsepS x y hxy) (by positivity)
  let T₁ : LipschitzFree ↥S o →L[ℝ] E₁ :=
    LipschitzFree.lift (LipZeroMap.mkOfLipschitzWith f₀ hf₀_lip hf₀_zero)
  have hT₁_dirac : ∀ n : N, T₁ (LipschitzFree.dirac o (incN n)) = lp.single 1 n (1 : ℝ) :=
    fun n ↦
      (LipschitzFree.lift_dirac _ (incN n)).trans
        ((mkOfLipschitzWith_apply _ _ _ (incN n)).trans (hf₀_mem n))
  have hdirac_norm : ∀ n : N, ‖LipschitzFree.dirac o (incN n)‖ = 1 := fun n ↦ by
    rw [LipschitzFree.norm_dirac, Subtype.dist_eq]
    change dist n.1 (0 : X) = 1
    rw [dist_zero_right, hN_unit n.1 n.2]
  have hnorm_sum : ∀ v : E₁, Summable (fun n : N ↦ ‖v n‖) ∧ ∑' n : N, ‖v n‖ = ‖v‖ := fun v ↦ by
    have hp : (1 : ℝ≥0∞).toReal = 1 := ENNReal.toReal_one
    have hsum : Summable (fun n : N ↦ ‖v n‖ ^ (1 : ℝ≥0∞).toReal) :=
      (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp (lp.memℓp v)
    have hnorm := lp.norm_eq_tsum_rpow (f := v) (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    simp only [hp, Real.rpow_one, div_self one_ne_zero] at hsum hnorm
    exact ⟨hsum, hnorm.symm⟩
  have hterm_eq : ∀ (v : E₁) (n : N), ‖v n • LipschitzFree.dirac o (incN n)‖ = ‖v n‖ :=
    fun v n ↦ by rw [norm_smul, hdirac_norm, mul_one]
  have hsummable_norm :
      ∀ v : E₁, Summable (fun n : N ↦ ‖v n • LipschitzFree.dirac o (incN n)‖) :=
    fun v ↦ (hnorm_sum v).1.congr fun n ↦ (hterm_eq v n).symm
  have hsummable : ∀ v : E₁, Summable (fun n : N ↦ v n • LipschitzFree.dirac o (incN n)) :=
    fun v ↦ (hsummable_norm v).of_norm
  let T₂Lin : E₁ →ₗ[ℝ] LipschitzFree ↥S o :=
    { toFun := fun v ↦ ∑' n : N, v n • LipschitzFree.dirac o (incN n)
      map_add' := fun v w ↦ by
        have hadd : ∀ n : N, (v + w) n = v n + w n := congrFun (lp.coeFn_add v w)
        simp only [hadd, add_smul]
        exact (hsummable v).tsum_add (hsummable w)
      map_smul' := fun c v ↦ by
        have hsmul : ∀ n : N, (c • v) n = c * v n := congrFun (lp.coeFn_smul c v)
        simp only [hsmul, mul_smul, RingHom.id_apply]
        exact (hsummable v).tsum_const_smul c }
  let T₂ : E₁ →L[ℝ] LipschitzFree ↥S o :=
    T₂Lin.mkContinuous 1 fun v ↦ by
      rw [one_mul]
      calc
        ‖T₂Lin v‖ ≤ ∑' n : N, ‖v n • LipschitzFree.dirac o (incN n)‖ :=
          norm_tsum_le_tsum_norm (hsummable_norm v)
        _ = ∑' n : N, ‖v n‖ := tsum_congr (hterm_eq v)
        _ = ‖v‖ := (hnorm_sum v).2
  have hT₂_single : ∀ n : N, T₂ (lp.single 1 n (1 : ℝ)) = LipschitzFree.dirac o (incN n) :=
    fun n ↦ by
      change ∑' k : N,
        (lp.single (E := fun _ : N ↦ ℝ) (1 : ℝ≥0∞) n (1 : ℝ) k) •
          LipschitzFree.dirac o (incN k) = _
      rw [tsum_eq_single n]
      · rw [lp.single_apply_self (E := fun _ : N ↦ ℝ) 1 n (1 : ℝ), one_smul]
      · intro k hk
        rw [lp.single_apply_ne (E := fun _ : N ↦ ℝ) 1 n (1 : ℝ) hk, zero_smul]
  have hT₁T₂ : T₁.comp T₂ = ContinuousLinearMap.id ℝ E₁ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hsum_v : HasSum (fun n : N ↦ v n • lp.single 1 n (1 : ℝ)) v :=
      (lp.hasSum_single ENNReal.one_ne_top v).congr_fun fun n ↦ by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
    have h1 : HasSum (fun n : N ↦ v n • T₁ (T₂ (lp.single 1 n (1 : ℝ)))) (T₁ (T₂ v)) :=
      (hsum_v.map (T₁.comp T₂) (T₁.comp T₂).continuous).congr_fun fun n ↦ by
        simp only [Function.comp_apply, map_smul, ContinuousLinearMap.comp_apply]
    have h2 : HasSum (fun n : N ↦ v n • T₁ (T₂ (lp.single 1 n (1 : ℝ)))) v := by
      simpa only [hT₂_single, hT₁_dirac] using hsum_v
    exact h1.unique h2
  have hT₂T₁ : T₂.comp T₁ = ContinuousLinearMap.id ℝ (LipschitzFree ↥S o) :=
    LipschitzFree.ext_dirac fun x ↦ by
      rcases x with ⟨x, hxN | rfl⟩
      · have hx : (⟨x, Or.inl hxN⟩ : ↥S) = incN ⟨x, hxN⟩ := rfl
        rw [hx]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hT₁_dirac,
          hT₂_single]
      · change T₂ (T₁ (LipschitzFree.dirac o o)) = LipschitzFree.dirac o o
        simp
  refine ⟨ContinuousLinearEquiv.equivOfInverse T₁ T₂
    (fun μ ↦ DFunLike.congr_fun hT₂T₁ μ)
    (fun v ↦ DFunLike.congr_fun hT₁T₂ v), fun n _ ↦ ?_⟩
  change T₁ (LipschitzFree.dirac o (incN n)) = _
  rw [hT₁_dirac n]
  ext k
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs <;> rfl

/-- If `N ⊆ X` is uniformly separated and lies on the unit sphere, then the Lipschitz-free space
`LipschitzFree ↥(N ∪ {0}) ⟨0, Or.inr (mem_singleton 0)⟩` is canonically linearly homeomorphic to
`lp (fun _ : N ↦ ℝ) 1`. -/
noncomputable def lipschitzFreeUnitSeparatedEquivLpOne {X : Type u} [NormedAddCommGroup X]
    {N : Set X} (hN_unit : ∀ n ∈ N, ‖n‖ = 1)
    {K : ℝ} (hKpos : 0 < K) (hKsep : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → K ≤ dist n₁ n₂) :
    LipschitzFree ↥(N ∪ {0}) ⟨0, Or.inr (mem_singleton 0)⟩ ≃L[ℝ] lp (fun _ : N ↦ ℝ) 1 :=
  Classical.choose (exists_lipschitzFreeUnitSeparatedEquivLpOne hN_unit hKpos hKsep)

private theorem lipschitzFreeUnitSeparatedEquivLpOne_dirac {X : Type u} [NormedAddCommGroup X]
    {N : Set X} [DecidableEq ↥N] (hN_unit : ∀ n ∈ N, ‖n‖ = 1)
    {K : ℝ} (hKpos : 0 < K) (hKsep : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → K ≤ dist n₁ n₂)
    (n : ↥N) :
    lipschitzFreeUnitSeparatedEquivLpOne hN_unit hKpos hKsep
      (LipschitzFree.dirac (M := ↥(N ∪ {0}))
        ⟨0, Or.inr (mem_singleton 0)⟩ ⟨n.1, Or.inl n.2⟩) =
        lp.single (1 : ℝ≥0∞) n (1 : ℝ) := by
  exact (Classical.choose_spec
    (exists_lipschitzFreeUnitSeparatedEquivLpOne hN_unit hKpos hKsep)) n

/-- If `M` is topologically linearly independent in a real Banach space `X` and `M ∪ {0}` is a
free basis of `X`, then `X` is canonically linearly homeomorphic to `lp (fun _ : N ↦ ℝ) 1`, where
`N = (fun m : X ↦ ‖m‖⁻¹ • m) '' M` is the unit normalization of `M`. -/
noncomputable def freeBasisIsoLpOne {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {M : Set X} (hM : TopologicallyLinearlyIndependent X M)
    (hfree : IsFreeBasis (M ∪ {0})) :
    X ≃L[ℝ] lp (fun _ : ↥((fun m : X ↦ ‖m‖⁻¹ • m) '' M) ↦ ℝ) 1 :=
  let N := (fun m : X ↦ ‖m‖⁻¹ • m) '' M
  let hNfree := isFreeBasis_unit_normalize hM hfree
  let hN_unit : ∀ n ∈ N, ‖n‖ = 1 := by
    rintro _ ⟨m, hm, rfl⟩
    exact norm_smul_inv_norm_eq_one (fun h ↦ hM.not_zero_mem (h ▸ hm))
  let hsep := uniformlyMinimal_separation hM
  let hN_sep : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≠ n₂ → Classical.choose hsep ≤ dist n₁ n₂ := by
    rintro _ ⟨m₁, hm₁, rfl⟩ _ ⟨m₂, hm₂, rfl⟩ hne
    exact (Classical.choose_spec hsep).2.1 m₁ hm₁ m₂ hm₂
      (fun h ↦ hne (congrArg (fun m : X ↦ ‖m‖⁻¹ • m) h))
  (freeBasisLipschitzFreeEquiv hNfree).trans
    (lipschitzFreeUnitSeparatedEquivLpOne hN_unit (Classical.choose_spec hsep).1 hN_sep)

/-- `freeBasisIsoLpOne` maps each unit-normalized vector `n ∈ N` to the corresponding standard
unit vector `lp.single 1 n 1`. -/
@[simp]
theorem freeBasisIsoLpOne_apply_mem {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {M : Set X} (hM : TopologicallyLinearlyIndependent X M)
    (hfree : IsFreeBasis (M ∪ {0}))
    [DecidableEq ↥((fun m : X ↦ ‖m‖⁻¹ • m) '' M)]
    (n : ↥((fun m : X ↦ ‖m‖⁻¹ • m) '' M)) :
    freeBasisIsoLpOne hM hfree n.1 = lp.single (1 : ℝ≥0∞) n (1 : ℝ) := by
  let N := (fun m : X ↦ ‖m‖⁻¹ • m) '' M
  let hNfree := isFreeBasis_unit_normalize hM hfree
  change lipschitzFreeUnitSeparatedEquivLpOne _ _ _
    (freeBasisLipschitzFreeEquiv hNfree (⟨n.1, Or.inl n.2⟩ : ↥(N ∪ {0})).1) = _
  rw [freeBasisLipschitzFreeEquiv_apply_mem]
  exact lipschitzFreeUnitSeparatedEquivLpOne_dirac _ _ _ n

/-- The inverse of `freeBasisIsoLpOne` maps each standard unit vector `lp.single 1 n 1` back to
`n.1`. -/
@[simp]
theorem freeBasisIsoLpOne_symm_single {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {M : Set X} (hM : TopologicallyLinearlyIndependent X M)
    (hfree : IsFreeBasis (M ∪ {0}))
    [DecidableEq ↥((fun m : X ↦ ‖m‖⁻¹ • m) '' M)]
    (n : ↥((fun m : X ↦ ‖m‖⁻¹ • m) '' M)) :
    (freeBasisIsoLpOne hM hfree).symm (lp.single (1 : ℝ≥0∞) n (1 : ℝ)) = n.1 := by
  have h := congrArg (freeBasisIsoLpOne hM hfree).symm (freeBasisIsoLpOne_apply_mem hM hfree n)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h.symm

private noncomputable def unitNormalizeEquiv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {M : Set X} (hM : TopologicallyLinearlyIndependent X M) :
    M ≃ ↥((fun m : X ↦ ‖m‖⁻¹ • m) '' M) :=
  let N := (fun m : X ↦ ‖m‖⁻¹ • m) '' M
  let toFun : M → ↥N := fun m ↦ ⟨‖m.1‖⁻¹ • m.1, ⟨m.1, m.2, rfl⟩⟩
  have hinj : Function.Injective toFun := fun m₁ m₂ h ↦ by
    obtain ⟨K, hKpos, hKunit, _⟩ := uniformlyMinimal_separation hM
    by_contra hne
    have hmne : m₁.1 ≠ m₂.1 := fun h1 ↦ hne (Subtype.ext h1)
    have hdist := hKunit m₁.1 m₁.2 m₂.1 m₂.2 hmne
    have heq : ‖m₁.1‖⁻¹ • m₁.1 = ‖m₂.1‖⁻¹ • m₂.1 := congrArg Subtype.val h
    rw [heq, dist_self] at hdist
    linarith
  have hsurj : Function.Surjective toFun := by
    rintro ⟨_, m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, rfl⟩
  Equiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- If `M` is topologically linearly independent in a real Banach space `X` and `M ∪ {0}` is a
free basis of `X`, then `M` indexes an unconditional Schauder basis of `X`. -/
noncomputable def freeBasisUnconditionalSchauderBasis {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {M : Set X} (hM : TopologicallyLinearlyIndependent X M)
    (hfree : IsFreeBasis (M ∪ {0})) :
    UnconditionalSchauderBasis M ℝ X := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let N := (fun m : X ↦ ‖m‖⁻¹ • m) '' M
  let φ : X ≃L[ℝ] lp (fun _ : N ↦ ℝ) 1 := freeBasisIsoLpOne hM hfree
  let e : M ≃ N := unitNormalizeEquiv hM
  let bN : UnconditionalSchauderBasis N ℝ (lp (fun _ : N ↦ ℝ) 1) :=
    lp.unconditionalBasis (ι := N) (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top
  have he_val : ∀ m : M, (e m).1 = ‖m.1‖⁻¹ • m.1 := fun _ ↦ rfl
  have hm_eq : ∀ m : M, m.1 = ‖m.1‖ • (e m).1 := fun m ↦ by
    have hm_ne : m.1 ≠ 0 := fun h ↦ hM.not_zero_mem (h ▸ m.2)
    rw [he_val, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm_ne), one_smul]
  have hbN_apply : ∀ n : N, bN n = lp.single (1 : ℝ≥0∞) n (1 : ℝ) :=
    lp.unconditionalBasis_apply (ι := N) (𝕜 := ℝ) (p := 1) ENNReal.one_ne_top
  refine
    { basis := fun m ↦ m.1
      coord := fun m ↦ (‖m.1‖⁻¹ : ℝ) • ((bN.coord (e m)).comp (φ : X →L[ℝ] lp (fun _ : N ↦ ℝ) 1))
      ortho := fun m₁ m₂ ↦ ?_
      expansion := fun x ↦ ?_ }
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_eq_mul]
    rw [hm_eq m₂, map_smul, freeBasisIsoLpOne_apply_mem, ← hbN_apply (e m₂), map_smul,
      smul_eq_mul, bN.ortho (e m₁) (e m₂)]
    simp only [Pi.single_apply, e.injective.eq_iff]
    by_cases h : m₁ = m₂
    · subst h
      have hm_ne : m₁.1 ≠ 0 := fun h0 ↦ hM.not_zero_mem (h0 ▸ m₁.2)
      simp [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hm_ne)]
    · simp [h]
  · have hsumN : HasSum (fun n : N ↦ bN.coord n (φ x) • bN n) (φ x) := bN.expansion (φ x)
    have hsumM : HasSum (fun m : M ↦ bN.coord (e m) (φ x) • bN (e m)) (φ x) :=
      (e.hasSum_iff (f := fun n : N ↦ bN.coord n (φ x) • bN n)).mpr hsumN
    have hsumX : HasSum (fun m : M ↦ φ.symm (bN.coord (e m) (φ x) • bN (e m))) x := by
      have hmap := hsumM.map φ.symm φ.symm.continuous
      rw [ContinuousLinearEquiv.symm_apply_apply] at hmap
      exact hmap.congr_fun fun _ ↦ rfl
    refine hsumX.congr_fun fun m ↦ ?_
    rw [map_smul]
    have hbN_symm : φ.symm (bN (e m)) = (e m).1 := by
      rw [hbN_apply (e m)]
      exact freeBasisIsoLpOne_symm_single hM hfree (e m)
    rw [hbN_symm, he_val]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_eq_mul, smul_smul, mul_comm]

/-- The basis vectors of `freeBasisUnconditionalSchauderBasis` are the inclusion `m ↦ m.1`. -/
@[simp]
theorem freeBasisUnconditionalSchauderBasis_apply {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {M : Set X} (hM : TopologicallyLinearlyIndependent X M)
    (hfree : IsFreeBasis (M ∪ {0})) (m : M) :
    (freeBasisUnconditionalSchauderBasis hM hfree).basis m = m.1 := by
  rfl

end FreeBasisLpOne

/-! ### 4. Boundary Counterexamples for Neutral-Element Exclusion -/

section ErrataCounterexamples

/-- On `ℝ`, the singleton subset `A = {0}` satisfies the unguarded neighborhood witness condition
and unit-ball norm bound (`K = 1`), yet fails additive topological independence, linear
independence, minimality, and uniform minimality because `0 ∈ A`. -/
theorem counterexample_zero_singleton_topologicallyLinearlyIndependent :
    let A : Set ℝ := {(0 : ℝ)}
    (∀ W ∈ 𝓝 (0 : ℝ), ∃ U ∈ 𝓝 (0 : ℝ),
      ∀ (F : Finset A) (r : F → ℝ),
        (∑ a : F, r a • (a.1 : ℝ)) ∈ U → ∀ a : F, r a • (a.1 : ℝ) ∈ W) ∧
    (∃ K : ℝ, 0 < K ∧
      ∀ (F : Finset A) (r : F → ℝ),
        ‖∑ a : F, r a • (a.1 : ℝ)‖ < K → ∀ a : F, ‖r a • (a.1 : ℝ)‖ < 1) ∧
    ¬ TopologicallyAddIndependent ℝ A ∧
    ¬ LinearIndependent ℝ (Subtype.val : A → ℝ) ∧
    ¬ MinimalSet ℝ A ∧
    ¬ UniformlyMinimal ℝ A := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hW
    refine ⟨Set.univ, Filter.univ_mem, fun F r _ a ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp a.1.2, smul_zero]
    exact mem_of_mem_nhds hW
  · refine ⟨1, zero_lt_one, fun F r _ a ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp a.1.2, smul_zero, norm_zero]
    exact zero_lt_one
  · exact fun h ↦ h.not_zero_mem (Set.mem_singleton 0)
  · exact fun h ↦ h.ne_zero ⟨0, Set.mem_singleton 0⟩ rfl
  · intro h
    exact h 0 (Set.mem_singleton 0)
      (subset_closure (Submodule.span ℝ (({(0 : ℝ)} : Set ℝ) \ {0})).zero_mem)
  · exact fun h ↦ h.not_zero_mem (Set.mem_singleton 0)

private theorem isEmbedding_of_subsingleton {α β : Type*} [tα : TopologicalSpace α]
    [tβ : TopologicalSpace β] [Subsingleton α] (f : α → β) : IsEmbedding f := by
  have heq : tα = TopologicalSpace.induced f tβ := by
    refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
    by_cases hU : U.Nonempty
    · obtain ⟨x, hx⟩ := hU
      have huniv : U = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ Subsingleton.elim x y ▸ hx
      rw [huniv]
      exact ⟨fun _ ↦ @isOpen_univ α (TopologicalSpace.induced f tβ), fun _ ↦ isOpen_univ⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hU]
      exact ⟨fun _ ↦ @isOpen_empty α (TopologicalSpace.induced f tβ), fun _ ↦ isOpen_empty⟩
  exact ⟨⟨heq⟩, fun x y _ ↦ Subsingleton.elim x y⟩

private theorem isKaltonDirectSum_and_absolutelyCauchySummable_singleton_one
    (G : Type*) [CommGroup G] [TopologicalSpace G] :
    IsKaltonDirectSum G {(1 : G)} ∧
      AbsolutelyCauchySummable G {(1 : G)} ∧
      ¬ TopologicallyIndependent G {(1 : G)} := by
  let A : Set G := {(1 : G)}
  let D := TychonoffMulDirectSum A (fun a : A ↦ Subgroup.closure ({(a : G)} : Set G))
  have hsub : Subsingleton D :=
    ⟨fun x y ↦ TychonoffMulDirectSum.ext fun a ↦ Subtype.ext <| by
      have ha1 : (a : G) = 1 := Set.mem_singleton_iff.mp a.2
      have hcl : Subgroup.closure ({(a : G)} : Set G) = ⊥ := by
        rw [ha1, Subgroup.closure_singleton_one]
      have hx1 : ((x a : Subgroup.closure ({(a : G)} : Set G)) : G) = 1 :=
        Subgroup.mem_bot.mp (hcl ▸ (x a).2)
      have hy1 : ((y a : Subgroup.closure ({(a : G)} : Set G)) : G) = 1 :=
        Subgroup.mem_bot.mp (hcl ▸ (y a).2)
      exact hx1.trans hy1.symm⟩
  refine ⟨isEmbedding_of_subsingleton (TychonoffMulDirectSum.kaltonHom G A), ?_,
    fun h ↦ h.not_one_mem (Set.mem_singleton 1)⟩
  intro V hV
  refine ⟨{(1 : G)}, by simp, ?_⟩
  intro g hg
  have hdiff : A \ (({(1 : G)} : Finset G) : Set G) = ∅ := by
    dsimp only [A]
    rw [Finset.coe_singleton, sdiff_self]
  have hg1 : g = 1 := by
    change g ∈ Subgroup.closure (A \ (({(1 : G)} : Finset G) : Set G)) at hg
    rw [hdiff, Subgroup.closure_empty, Subgroup.mem_bot] at hg
    exact hg
  exact hg1 ▸ mem_of_mem_nhds hV

/-- Both on the compact, precompact, locally compact, compactly generated circle group `Circle`
and on the product group `Unit → ℂˣ`, the singleton identity subset `{1}` satisfies
`IsKaltonDirectSum` and `AbsolutelyCauchySummable` while failing `TopologicallyIndependent`. -/
theorem counterexample_one_singleton_isKaltonDirectSum :
    (CompactSpace Circle ∧
      TopologicalGroup.IsPrecompact Circle ∧
      LocallyCompactSpace Circle ∧
      TopologicalGroup.IsCompactlyGenerated Circle ∧
      IsKaltonDirectSum Circle {(1 : Circle)} ∧
      AbsolutelyCauchySummable Circle {(1 : Circle)} ∧
      ¬ TopologicallyIndependent Circle {(1 : Circle)}) ∧
    (IsKaltonDirectSum (Unit → ℂˣ) {(1 : Unit → ℂˣ)} ∧
      AbsolutelyCauchySummable (Unit → ℂˣ) {(1 : Unit → ℂˣ)} ∧
      ¬ TopologicallyIndependent (Unit → ℂˣ) {(1 : Unit → ℂˣ)}) := by
  obtain ⟨hKC, hAC, hNC⟩ := isKaltonDirectSum_and_absolutelyCauchySummable_singleton_one Circle
  exact ⟨⟨inferInstance, TopologicalGroup.isPrecompact_circle, inferInstance,
      TopologicalGroup.isCompactlyGenerated_of_compactSpace Circle, hKC, hAC, hNC⟩,
    isKaltonDirectSum_and_absolutelyCauchySummable_singleton_one (Unit → ℂˣ)⟩

end ErrataCounterexamples

end Papers.arxiv_2503_17062
