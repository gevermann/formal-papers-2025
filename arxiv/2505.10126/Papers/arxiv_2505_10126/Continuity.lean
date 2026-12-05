module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Guo, Xin Wen, "Nonstationary
   nonzero-sum Markov games under a probability criterion", arXiv:2505.10126,
   https://arxiv.org/abs/2505.10126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10126.Comparison
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Nonstationary Nonzero-Sum Markov Games: Policy Topology and Continuity (Lemma 1)

This module formalizes the pointwise-convergence topology and compactness of the space of
randomized Markov multipolicies $\bm{\Pi}_m$, the continuous convex embedding into a locally convex
Hausdorff space, and Lemma 1 (continuity and uniform continuity of Markov continuation values)
from Section 3 of
*Nonstationary nonzero-sum Markov games under a probability criterion* (arXiv:2505.10126) under
standard Lean axioms.

## Main declarations

- `instUniformSpacePMF`, `t2Space_pmf`, `firstCountableTopology_pmf`, `compactSpace_pmf`,
  `tendsto_pmf_iff`: uniform space, Hausdorff, first-countability, compactness, and pointwise
  convergence characterization on `PMF`.
- `NonstationaryMarkovGame.t2Space_markovMultipolicy`,
  `NonstationaryMarkovGame.compactSpace_markovMultipolicy`,
  `NonstationaryMarkovGame.firstCountableTopology_markovMultipolicy`,
  `NonstationaryMarkovGame.tendsto_markovMultipolicy_iff`,
  `NonstationaryMarkovGame.markovToReal`: topology on $\bm{\Pi}_m$ and continuous injective
  convex embedding into a locally convex Hausdorff space.
- `NonstationaryMarkovGame.continuous_markovValue_of_isReachableState`,
  `NonstationaryMarkovGame.uniformContinuous_markovValue_of_isReachableState`,
  `NonstationaryMarkovGame.continuous_markovValue`,
  `NonstationaryMarkovGame.uniformContinuous_markovValue`: continuity and uniform continuity of
  Markov continuation values $F_n^k(i, \bm{\lambda}, \cdot)$.

## Source correspondence

- `\label{sec3}`, `\label{lem1}` (policy topology, `(\ref{lem1(1)})`, `(\ref{lem1(2)})`):
  `instUniformSpacePMF`, `t2Space_pmf`, `firstCountableTopology_pmf`, `compactSpace_pmf`,
  `tendsto_pmf_iff`, `tendsto_markovMultipolicy_iff`, `continuous_markovValue_of_isReachableState`,
  `uniformContinuous_markovValue_of_isReachableState`, `continuous_markovValue`,
  `uniformContinuous_markovValue`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126

namespace NonstationaryMarkovGame

section PolicyTopology

/-- Uniform space structure on `PMF α` induced by pointwise evaluation in `[0, 1]^α`. -/
noncomputable scoped instance instUniformSpacePMF (α : Type*) : UniformSpace (PMF α) :=
  UniformSpace.comap PMF.toProbDist inferInstance

private lemma pmf_toProbDist_injective (α : Type*) :
    Function.Injective (PMF.toProbDist (X := α)) := fun P Q h ↦ by
  ext x; exact (ENNReal.toReal_eq_toReal_iff' (P.apply_ne_top x) (Q.apply_ne_top x)).1
    (congrFun h x)

private lemma pmf_isUniformInducing_toProbDist (α : Type*) :
    IsUniformInducing (PMF.toProbDist (X := α)) := ⟨rfl⟩

/-- `PMF α` is Hausdorff under pointwise convergence. -/
scoped instance t2Space_pmf (α : Type*) : T2Space (PMF α) :=
  T2Space.of_injective_continuous (pmf_toProbDist_injective α)
    (pmf_isUniformInducing_toProbDist α).isInducing.continuous

/-- `PMF α` is first-countable when `α` is countable. -/
scoped instance firstCountableTopology_pmf (α : Type*) [Countable α] :
    FirstCountableTopology (PMF α) :=
  (pmf_isUniformInducing_toProbDist α).isInducing.firstCountableTopology

/-- `PMF α` is compact when `α` is finite. -/
scoped instance compactSpace_pmf (α : Type*) [Finite α] : CompactSpace (PMF α) := by
  let _ := Fintype.ofFinite α
  have hind := (pmf_isUniformInducing_toProbDist α).isInducing
  rw [← isCompact_univ_iff, hind.isCompact_iff, Set.image_univ]
  have hrange : Set.range (PMF.toProbDist (X := α)) = {p : α → ℝ | IsProbDist p} := by
    ext p; refine ⟨fun ⟨P, hP⟩ ↦ hP ▸ P.isProbDist_toProbDist,
      fun hp ↦ ⟨hp.toPMF, hp.toProbDist_toPMF⟩⟩
  rw [hrange]
  refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))) ?_ ?_
  · have hEq : {p : α → ℝ | IsProbDist p} =
        (⋂ x : α, {p : α → ℝ | 0 ≤ p x}) ∩ {p : α → ℝ | ∑ x, p x = 1} := by
      ext p; simp [isProbDist_iff]
    rw [hEq]
    have hcont_sum : Continuous fun p : α → ℝ ↦ ∑ x, p x := by
      classical
      induction (Finset.univ : Finset α) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]; exact (continuous_apply a).add ih
    refine (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq hcont_sum continuous_const)
  · intro p hp x _; exact hp.mem_Icc x

/-- Convergence in `PMF α` is equivalent to pointwise convergence of point masses. -/
lemma tendsto_pmf_iff {α β : Type*} {l : Filter β} {f : β → PMF α} {P : PMF α} :
    Tendsto f l (𝓝 P) ↔ ∀ x : α, Tendsto (fun t ↦ (f t x).toReal) l (𝓝 (P x).toReal) := by
  rw [(pmf_isUniformInducing_toProbDist α).isInducing.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

/-- The space $\bm{\Pi}_m$ of randomized Markov multipolicies is Hausdorff. -/
instance t2Space_markovMultipolicy : T2Space G.MarkovMultipolicy := inferInstance

/-- The space $\bm{\Pi}_m$ of randomized Markov multipolicies is compact. -/
instance compactSpace_markovMultipolicy : CompactSpace G.MarkovMultipolicy := inferInstance

/-- The space $\bm{\Pi}_m$ of randomized Markov multipolicies is first-countable when the state
type is countable. -/
instance firstCountableTopology_markovMultipolicy [Countable State] :
    FirstCountableTopology G.MarkovMultipolicy := inferInstance

/-- Convergence in $\bm{\Pi}_m$ is equivalent to pointwise convergence of every action
probability. -/
lemma tendsto_markovMultipolicy_iff {β : Type*} {l : Filter β}
    {φs : β → G.MarkovMultipolicy} {φ : G.MarkovMultipolicy} :
    Tendsto φs l (𝓝 φ) ↔
      ∀ k n i lam a, Tendsto (fun t ↦ (φs t k n i lam a).toReal) l (𝓝 (φ k n i lam a).toReal) := by
  simp only [tendsto_pi_nhds, tendsto_pmf_iff]

/-- Continuous injective embedding of $\bm{\Pi}_m$ into the locally convex Hausdorff real vector
space of real-valued stage-state-goal-action functions. -/
noncomputable def markovToReal (φ : G.MarkovMultipolicy) :
    (k : Fin N) → (n : ℕ) → (i : G.S n) → (Fin N → ℚ) → G.avail n k i → ℝ :=
  fun k n i lam a ↦ (φ k n i lam a).toReal

/-- Evaluation of the embedding `markovToReal` at a coordinate equals `(φ k n i lam a).toReal`. -/
lemma markovToReal_apply (φ : G.MarkovMultipolicy) (k : Fin N) (n : ℕ) (i : G.S n)
    (lam : Fin N → ℚ) (a : G.avail n k i) :
    G.markovToReal φ k n i lam a = (φ k n i lam a).toReal := rfl

/-- The embedding `markovToReal` is injective. -/
lemma markovToReal_injective : Function.Injective G.markovToReal := by
  intro φ₁ φ₂ h; funext k n i lam
  exact pmf_toProbDist_injective _ (funext fun a ↦ congrFun (congrFun (congrFun (congrFun
    (congrFun h k) n) i) lam) a)

/-- The embedding `markovToReal` is continuous. -/
lemma continuous_markovToReal : Continuous G.markovToReal :=
  continuous_pi fun k ↦ continuous_pi fun n ↦ continuous_pi fun i ↦ continuous_pi fun lam ↦
    continuous_pi fun a ↦ (continuous_apply a).comp
      ((pmf_isUniformInducing_toProbDist _).isInducing.continuous.comp
        ((continuous_apply lam).comp ((continuous_apply i).comp ((continuous_apply n).comp
          (continuous_apply k)))))

/-- The image of $\bm{\Pi}_m$ under `markovToReal` is closed (in fact compact). -/
lemma isClosed_range_markovToReal : IsClosed (Set.range G.markovToReal) :=
  (isCompact_range G.continuous_markovToReal).isClosed

/-- The image of $\bm{\Pi}_m$ under `markovToReal` is convex. -/
lemma convex_range_markovToReal : Convex ℝ (Set.range G.markovToReal) := by
  rintro _ ⟨φ₁, rfl⟩ _ ⟨φ₂, rfl⟩ a b ha hb hab
  have hdist : ∀ k n i lam,
      IsProbDist (fun c ↦ a * (φ₁ k n i lam c).toReal + b * (φ₂ k n i lam c).toReal) := by
    intro k n i lam; refine isProbDist_iff.2 ⟨fun c ↦ ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha ENNReal.toReal_nonneg) (mul_nonneg hb ENNReal.toReal_nonneg)
    · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        show ∀ P : PMF (G.avail n k i), ∑ c, (P c).toReal = 1 from fun P ↦ by
          simpa [PMF.toProbDist_apply] using P.isProbDist_toProbDist.sum_eq_one,
        mul_one, hab]
  refine ⟨fun k n i lam ↦ (hdist k n i lam).toPMF, ?_⟩
  funext k n i lam c; rw [markovToReal_apply, IsProbDist.toReal_toPMF_apply]; rfl

end PolicyTopology

section ContinuityLemma1

variable {N : ℕ} {State : Type*} {Act : ℕ → Fin N → Type*}
  (G : NonstationaryMarkovGame N State Act)

private lemma limsup_tsum_mul_le {ι : Type*} (v : ι → ℕ → ℝ) (hv : ∀ j t, 0 ≤ v j t ∧ v j t ≤ 1)
    (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hpsum : Summable p) :
    limsup (fun t ↦ ∑' j, v j t * p j) atTop ≤ ∑' j, limsup (v j) atTop * p j := by
  classical
  have hbd : ∀ f : ℕ → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ 1) →
      IsBoundedUnder (· ≤ ·) atTop f ∧ IsCoboundedUnder (· ≤ ·) atTop f := fun f hf ↦
    ⟨isBoundedUnder_of ⟨1, fun t ↦ (hf t).2⟩, isCoboundedUnder_le_of_le atTop fun t ↦ (hf t).1⟩
  have hv_sup : ∀ j, 0 ≤ limsup (v j) atTop ∧ limsup (v j) atTop ≤ 1 := fun j ↦
    ⟨le_limsup_of_frequently_le (Frequently.of_forall fun t ↦ (hv j t).1) (hbd _ (hv j)).1,
      limsup_le_of_le (hbd _ (hv j)).2 (Eventually.of_forall fun t ↦ (hv j t).2)⟩
  have hsum_sup : Summable fun j ↦ limsup (v j) atTop * p j :=
    hpsum.of_nonneg_of_le (fun j ↦ mul_nonneg (hv_sup j).1 (hp j))
      (fun j ↦ mul_le_of_le_one_left (hp j) (hv_sup j).2)
  have hfin_le : ∀ s : Finset ι,
      limsup (fun t ↦ ∑ j ∈ s, v j t * p j) atTop ≤ ∑ j ∈ s, limsup (v j) atTop * p j := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_bd1 : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ v a t * p a) :=
        isBoundedUnder_of ⟨0, fun t ↦ mul_nonneg (hv a t).1 (hp a)⟩
      have ha_bd2 : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ v a t * p a) :=
        isBoundedUnder_of ⟨p a, fun t ↦ mul_le_of_le_one_left (hp a) (hv a t).2⟩
      have hs_cbd : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ ∑ j ∈ s', v j t * p j) :=
        isCoboundedUnder_le_of_le atTop fun t ↦
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j t).1 (hp j)
      have hs_bd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ∑ j ∈ s', v j t * p j) :=
        isBoundedUnder_of ⟨∑ j ∈ s', p j, fun t ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_of_le_one_left (hp j) (hv j t).2⟩
      have hmul_le : limsup (fun t ↦ v a t * p a) atTop ≤ limsup (v a) atTop * p a := by
        simpa [Pi.mul_def, limsup_const] using limsup_mul_le
          (Frequently.of_forall fun t ↦ (hv a t).1) (hbd _ (hv a)).1
          (Eventually.of_forall fun _ ↦ hp a) isBoundedUnder_const
      calc limsup (fun t ↦ v a t * p a + ∑ j ∈ s', v j t * p j) atTop
        _ ≤ limsup (fun t ↦ v a t * p a) atTop + limsup (fun t ↦ ∑ j ∈ s', v j t * p j) atTop :=
            limsup_add_le ha_bd1 ha_bd2 hs_cbd hs_bd
        _ ≤ limsup (v a) atTop * p a + ∑ j ∈ s', limsup (v j) atTop * p j :=
            add_le_add hmul_le ih
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 hpsum.hasSum ε hε).exists
  have htail : (∑' j, p j) - ∑ j ∈ s, p j < ε := by
    rw [Real.dist_eq, abs_sub_lt_iff] at hs; linarith [hs.2]
  have hle_t : ∀ t, ∑' j, v j t * p j ≤ (∑ j ∈ s, v j t * p j) + ε := fun t ↦ by
    have hsum_v : Summable fun j ↦ v j t * p j :=
      hpsum.of_nonneg_of_le (fun j ↦ mul_nonneg (hv j t).1 (hp j))
        (fun j ↦ mul_le_of_le_one_left (hp j) (hv j t).2)
    have hsplit_v := hsum_v.sum_add_tsum_compl (s := s)
    have hsplit_p := hpsum.sum_add_tsum_compl (s := s)
    have htail_le : (∑' j : ↑(s : Set ι)ᶜ, v j.1 t * p j.1) ≤ ∑' j : ↑(s : Set ι)ᶜ, p j.1 :=
      (hsum_v.subtype _).tsum_le_tsum (fun j ↦ mul_le_of_le_one_left (hp j.1) (hv j.1 t).2)
        (hpsum.subtype _)
    linarith
  have hbd_sum : IsBoundedUnder (· ≤ ·) atTop fun t ↦ ∑ j ∈ s, v j t * p j :=
    isBoundedUnder_of ⟨∑ j ∈ s, p j, fun t ↦ Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_left (hp j) (hv j t).2⟩
  have hbd_sum_add : IsBoundedUnder (· ≤ ·) atTop fun t ↦ (∑ j ∈ s, v j t * p j) + ε :=
    isBoundedUnder_of ⟨(∑ j ∈ s, p j) + ε, fun t ↦ add_le_add
      (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hp j) (hv j t).2) le_rfl⟩
  have hcbd_sum : IsCoboundedUnder (· ≤ ·) atTop fun t ↦ ∑ j ∈ s, v j t * p j :=
    isCoboundedUnder_le_of_le atTop fun t ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j t).1 (hp j)
  have hcbd_full : IsCoboundedUnder (· ≤ ·) atTop fun t ↦ ∑' j, v j t * p j :=
    isCoboundedUnder_le_of_le atTop fun t ↦ tsum_nonneg fun j ↦ mul_nonneg (hv j t).1 (hp j)
  have hlim_le : limsup (fun t ↦ ∑' j, v j t * p j) atTop ≤
      limsup (fun t ↦ ∑ j ∈ s, v j t * p j) atTop + ε := by
    calc limsup (fun t ↦ ∑' j, v j t * p j) atTop
      _ ≤ limsup (fun t ↦ (∑ j ∈ s, v j t * p j) + ε) atTop :=
          limsup_le_limsup (Eventually.of_forall hle_t) hcbd_full hbd_sum_add
      _ = limsup (fun t ↦ ∑ j ∈ s, v j t * p j) atTop + ε :=
          limsup_add_const atTop _ ε hbd_sum hcbd_sum
  exact hlim_le.trans (add_le_add ((hfin_le s).trans
    (hsum_sup.sum_le_tsum s fun j _ ↦ mul_nonneg (hv_sup j).1 (hp j))) le_rfl)

private lemma tsum_liminf_mul_le {ι : Type*} (v : ι → ℕ → ℝ) (hv : ∀ j t, 0 ≤ v j t ∧ v j t ≤ 1)
    (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hpsum : Summable p) :
    ∑' j, liminf (v j) atTop * p j ≤ liminf (fun t ↦ ∑' j, v j t * p j) atTop := by
  classical
  have hbd : ∀ f : ℕ → ℝ, (∀ t, 0 ≤ f t ∧ f t ≤ 1) →
      IsBoundedUnder (· ≥ ·) atTop f ∧ IsCoboundedUnder (· ≥ ·) atTop f := fun f hf ↦
    ⟨isBoundedUnder_of ⟨0, fun t ↦ (hf t).1⟩, isCoboundedUnder_ge_of_le atTop fun t ↦ (hf t).2⟩
  have hv_inf : ∀ j, 0 ≤ liminf (v j) atTop ∧ liminf (v j) atTop ≤ 1 := fun j ↦
    ⟨le_liminf_of_le (hbd _ (hv j)).2 (Eventually.of_forall fun t ↦ (hv j t).1),
      liminf_le_of_frequently_le (Frequently.of_forall fun t ↦ (hv j t).2) (hbd _ (hv j)).1⟩
  have hsum_inf : Summable fun j ↦ liminf (v j) atTop * p j :=
    hpsum.of_nonneg_of_le (fun j ↦ mul_nonneg (hv_inf j).1 (hp j))
      (fun j ↦ mul_le_of_le_one_left (hp j) (hv_inf j).2)
  have hfin : ∀ s : Finset ι,
      ∑ j ∈ s, liminf (v j) atTop * p j ≤ liminf (fun t ↦ ∑' j, v j t * p j) atTop := fun s ↦ by
    have hfin_le : ∑ j ∈ s, liminf (v j) atTop * p j ≤
        liminf (fun t ↦ ∑ j ∈ s, v j t * p j) atTop := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        have ha_bd1 : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ v a t * p a) :=
          isBoundedUnder_of ⟨0, fun t ↦ mul_nonneg (hv a t).1 (hp a)⟩
        have ha_bd2 : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ v a t * p a) :=
          isBoundedUnder_of ⟨p a, fun t ↦ mul_le_of_le_one_left (hp a) (hv a t).2⟩
        have hs_bd : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ∑ j ∈ s', v j t * p j) :=
          isBoundedUnder_of ⟨0, fun t ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j t).1 (hp j)⟩
        have hs_cbd : IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ∑ j ∈ s', v j t * p j) :=
          isCoboundedUnder_ge_of_le atTop fun t ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_of_le_one_left (hp j) (hv j t).2
        have hmul_le : liminf (v a) atTop * p a ≤ liminf (fun t ↦ v a t * p a) atTop := by
          simpa [Pi.mul_def, liminf_const] using le_liminf_mul
            (Eventually.of_forall fun t ↦ (hv a t).1)
            (isBoundedUnder_of ⟨1, fun t ↦ (hv a t).2⟩)
            (Eventually.of_forall fun _ ↦ hp a) (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_rfl)
        calc liminf (v a) atTop * p a + ∑ j ∈ s', liminf (v j) atTop * p j
          _ ≤ liminf (fun t ↦ v a t * p a) atTop +
                liminf (fun t ↦ ∑ j ∈ s', v j t * p j) atTop := add_le_add hmul_le ih
          _ ≤ liminf (fun t ↦ v a t * p a + ∑ j ∈ s', v j t * p j) atTop :=
              le_liminf_add ha_bd1 ha_bd2 hs_bd hs_cbd
    refine hfin_le.trans (liminf_le_liminf (Eventually.of_forall fun t ↦ ?_)
      (isBoundedUnder_of ⟨0, fun t ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j t).1 (hp j)⟩)
      (isCoboundedUnder_ge_of_le atTop (x := ∑' j, p j) fun t ↦ ?_))
    · exact (hpsum.of_nonneg_of_le (fun j ↦ mul_nonneg (hv j t).1 (hp j))
        (fun j ↦ mul_le_of_le_one_left (hp j) (hv j t).2)).sum_le_tsum s fun j _ ↦
          mul_nonneg (hv j t).1 (hp j)
    · exact (hpsum.of_nonneg_of_le (fun j ↦ mul_nonneg (hv j t).1 (hp j))
        (fun j ↦ mul_le_of_le_one_left (hp j) (hv j t).2)).tsum_le_tsum
          (fun j ↦ mul_le_of_le_one_left (hp j) (hv j t).2) hpsum
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.1 hsum_inf.hasSum ε hε).exists
  rw [Real.dist_eq, abs_sub_lt_iff] at hs; linarith [hfin s, hs.1]

private lemma limsup_stageActionOp_le [Countable State] (k : Fin N) (m : ℕ)
    (j : G.OutsideD m) (a : G.JointAction m j.1) (g : Fin N → ℚ)
    (φs : ℕ → G.MarkovMultipolicy) :
    let uSup (r : G.OutsideD (m + 1)) (q : Fin N → ℚ) :=
      limsup (fun t ↦ G.markovValue k (m + 1) r.1 q (φs t)) atTop
    limsup (fun t ↦ G.stageActionOp m k
        (fun r q ↦ G.markovValue k (m + 1) r.1 q (φs t)) j a g) atTop ≤
      G.stageActionOp m k uSup j a g := by
  intro uSup
  let v : G.OutsideD (m + 1) → ℕ → ℝ :=
    fun r t ↦ G.markovValue k (m + 1) r.1 (g - G.rewardVec m j.1 a) (φs t)
  let p : G.OutsideD (m + 1) → ℝ := fun r ↦ (G.trans m j.1 a r.1).toReal
  have hv : ∀ r t, 0 ≤ v r t ∧ v r t ≤ 1 := fun r t ↦
    ⟨G.markovValue_nonneg k (m + 1) r.1 _ _, G.markovValue_le_one k (m + 1) r.1 _ _⟩
  have hp : ∀ r, 0 ≤ p r := fun _ ↦ ENNReal.toReal_nonneg
  have hpsum : Summable p := (G.summable_toReal_trans m j.1 a).subtype _
  have hsum_bd : ∀ t, ∑' r, v r t * p r ≤ 1 := fun t ↦ by
    have hs_le := (G.stageActionOp_summable m k (G.markovValue_mem_criterionSet k (m + 1) _)
      j a g).tsum_le_tsum (fun r ↦ mul_le_of_le_one_left (hp r) (hv r t).2) hpsum
    exact hs_le.trans (by
      rw [← G.complTransProb_eq_tsum_outsideD, G.complTransProb_eq_one_sub]
      exact sub_le_self 1 (G.targetTransProb_nonneg m j.1 a))
  have htsum_le : limsup (fun t ↦ ∑' r, v r t * p r) atTop ≤ ∑' r, limsup (v r) atTop * p r :=
    limsup_tsum_mul_le v hv p hp hpsum
  simp_rw [G.stageActionOp_def]; dsimp only [uSup]
  by_cases hc : g k ≤ G.reward m k j.1 a
  · simp_rw [ite_eq_left hc]
    have hbd : IsBoundedUnder (· ≤ ·) atTop fun t ↦ ∑' r, v r t * p r :=
      isBoundedUnder_of ⟨1, hsum_bd⟩
    have hcbd : IsCoboundedUnder (· ≤ ·) atTop fun t ↦ ∑' r, v r t * p r :=
      isCoboundedUnder_le_of_le atTop fun t ↦ tsum_nonneg fun r ↦ mul_nonneg (hv r t).1 (hp r)
    change limsup (fun t ↦ G.targetTransProb m j.1 a + ∑' r, v r t * p r) atTop ≤
      G.targetTransProb m j.1 a + ∑' r, limsup (v r) atTop * p r
    rw [limsup_const_add atTop _ _ hbd hcbd]
    exact add_le_add le_rfl htsum_le
  · simp_rw [ite_eq_right hc, zero_add]
    exact htsum_le

private lemma le_liminf_stageActionOp [Countable State] (k : Fin N) (m : ℕ)
    (j : G.OutsideD m) (a : G.JointAction m j.1) (g : Fin N → ℚ)
    (φs : ℕ → G.MarkovMultipolicy) :
    let uInf (r : G.OutsideD (m + 1)) (q : Fin N → ℚ) :=
      liminf (fun t ↦ G.markovValue k (m + 1) r.1 q (φs t)) atTop
    G.stageActionOp m k uInf j a g ≤
      liminf (fun t ↦ G.stageActionOp m k
        (fun r q ↦ G.markovValue k (m + 1) r.1 q (φs t)) j a g) atTop := by
  intro uInf
  let v : G.OutsideD (m + 1) → ℕ → ℝ :=
    fun r t ↦ G.markovValue k (m + 1) r.1 (g - G.rewardVec m j.1 a) (φs t)
  let p : G.OutsideD (m + 1) → ℝ := fun r ↦ (G.trans m j.1 a r.1).toReal
  have hv : ∀ r t, 0 ≤ v r t ∧ v r t ≤ 1 := fun r t ↦
    ⟨G.markovValue_nonneg k (m + 1) r.1 _ _, G.markovValue_le_one k (m + 1) r.1 _ _⟩
  have hp : ∀ r, 0 ≤ p r := fun _ ↦ ENNReal.toReal_nonneg
  have hpsum : Summable p := (G.summable_toReal_trans m j.1 a).subtype _
  have hsum_bd : ∀ t, ∑' r, v r t * p r ≤ 1 := fun t ↦ by
    have hs_le := (G.stageActionOp_summable m k (G.markovValue_mem_criterionSet k (m + 1) _)
      j a g).tsum_le_tsum (fun r ↦ mul_le_of_le_one_left (hp r) (hv r t).2) hpsum
    exact hs_le.trans (by
      rw [← G.complTransProb_eq_tsum_outsideD, G.complTransProb_eq_one_sub]
      exact sub_le_self 1 (G.targetTransProb_nonneg m j.1 a))
  have htsum_ge : ∑' r, liminf (v r) atTop * p r ≤ liminf (fun t ↦ ∑' r, v r t * p r) atTop :=
    tsum_liminf_mul_le v hv p hp hpsum
  simp_rw [G.stageActionOp_def]; dsimp only [uInf]
  by_cases hc : g k ≤ G.reward m k j.1 a
  · simp_rw [ite_eq_left hc]
    have hbd : IsBoundedUnder (· ≥ ·) atTop fun t ↦ ∑' r, v r t * p r :=
      isBoundedUnder_of ⟨0, fun t ↦ tsum_nonneg fun r ↦ mul_nonneg (hv r t).1 (hp r)⟩
    have hcbd : IsCoboundedUnder (· ≥ ·) atTop fun t ↦ ∑' r, v r t * p r :=
      isCoboundedUnder_ge_of_le atTop hsum_bd
    change G.targetTransProb m j.1 a + ∑' r, liminf (v r) atTop * p r ≤
      liminf (fun t ↦ G.targetTransProb m j.1 a + ∑' r, v r t * p r) atTop
    rw [liminf_const_add atTop _ _ hcbd hbd]
    exact add_le_add le_rfl htsum_ge
  · simp_rw [ite_eq_right hc, zero_add]
    exact htsum_ge

private lemma continuous_markovValue_seq [Countable State] (k : Fin N)
    (φs : ℕ → G.MarkovMultipolicy) (φ : G.MarkovMultipolicy) (hφ : Tendsto φs atTop (𝓝 φ)) :
    let uSup (m : ℕ) (j : G.OutsideD m) (g : Fin N → ℚ) :=
      limsup (fun t ↦ G.markovValue k m j.1 g (φs t)) atTop
    let uInf (m : ℕ) (j : G.OutsideD m) (g : Fin N → ℚ) :=
      liminf (fun t ↦ G.markovValue k m j.1 g (φs t)) atTop
    (∀ m, uSup m ∈ G.criterionSet k m) ∧ (∀ m, uInf m ∈ G.criterionSet k m) ∧
      (∀ m (j : G.OutsideD m) g,
        uSup m j g ≤ G.stageMixedOp m k (uSup (m + 1)) j (fun l ↦ φ l m j.1 g) g) ∧
      (∀ m (j : G.OutsideD m) g,
        G.stageMixedOp m k (uInf (m + 1)) j (fun l ↦ φ l m j.1 g) g ≤ uInf m j g) := by
  classical
  intro uSup uInf
  have hb : ∀ (m : ℕ) (j : G.OutsideD m) (g : Fin N → ℚ) t,
      0 ≤ G.markovValue k m j.1 g (φs t) ∧ G.markovValue k m j.1 g (φs t) ≤ 1 :=
    fun m j g t ↦ ⟨G.markovValue_nonneg k m j.1 g _, G.markovValue_le_one k m j.1 g _⟩
  have huSup_mem : ∀ m, uSup m ∈ G.criterionSet k m := fun m ↦ ⟨fun j g ↦
    ⟨le_limsup_of_frequently_le (Frequently.of_forall fun t ↦ (hb m j g t).1)
        (isBoundedUnder_of ⟨1, fun t ↦ (hb m j g t).2⟩),
      limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun t ↦ (hb m j g t).1)
        (Eventually.of_forall fun t ↦ (hb m j g t).2)⟩,
    fun j g hg ↦ by simp_rw [uSup, G.markovValue_of_goal_le_zero k m j.1 hg.le, limsup_const]⟩
  have huInf_mem : ∀ m, uInf m ∈ G.criterionSet k m := fun m ↦ ⟨fun j g ↦
    ⟨le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun t ↦ (hb m j g t).2)
        (Eventually.of_forall fun t ↦ (hb m j g t).1),
      liminf_le_of_frequently_le (Frequently.of_forall fun t ↦ (hb m j g t).2)
        (isBoundedUnder_of ⟨0, fun t ↦ (hb m j g t).1⟩)⟩,
    fun j g hg ↦ by simp_rw [uInf, G.markovValue_of_goal_le_zero k m j.1 hg.le, liminf_const]⟩
  have hφ_pw := (G.tendsto_markovMultipolicy_iff).1 hφ
  have hw_tend : ∀ m (j : G.OutsideD m) g (a : G.JointAction m j.1),
      Tendsto (fun t ↦ ∏ l : Fin N, (φs t l m j.1 g (a l)).toReal) atTop
        (𝓝 (∏ l : Fin N, (φ l m j.1 g (a l)).toReal)) := fun m j g a ↦ by
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | @insert l s hl ih =>
      simp_rw [Finset.prod_insert hl]; exact (hφ_pw l m j.1 g (a l)).mul ih
  have hw_bd : ∀ m (j : G.OutsideD m) g (a : G.JointAction m j.1) t,
      0 ≤ (∏ l : Fin N, (φs t l m j.1 g (a l)).toReal) ∧
        (∏ l : Fin N, (φs t l m j.1 g (a l)).toReal) ≤ 1 := fun m j g a t ↦
    ⟨Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg,
      Finset.prod_le_one₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun l _ ↦
        ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)⟩
  have hact_bd : ∀ m (j : G.OutsideD m) g (a : G.JointAction m j.1) t,
      0 ≤ G.stageActionOp m k (fun r q ↦ G.markovValue k (m + 1) r.1 q (φs t)) j a g ∧
        G.stageActionOp m k (fun r q ↦ G.markovValue k (m + 1) r.1 q (φs t)) j a g ≤ 1 :=
    fun m j g a t ↦ ⟨G.stageActionOp_nonneg m k (G.markovValue_mem_criterionSet k (m + 1) _) _ _ _,
      G.stageActionOp_le_one m k (G.markovValue_mem_criterionSet k (m + 1) _) _ _ _⟩
  refine ⟨huSup_mem, huInf_mem, fun m j g ↦ ?_, fun m j g ↦ ?_⟩
  · let A : G.JointAction m j.1 → ℕ → ℝ := fun a t ↦
      G.stageActionOp m k (fun r q ↦ G.markovValue k (m + 1) r.1 q (φs t)) j a g
    let W : G.JointAction m j.1 → ℕ → ℝ := fun a t ↦ ∏ l : Fin N, (φs t l m j.1 g (a l)).toReal
    let w0 : G.JointAction m j.1 → ℝ := fun a ↦ ∏ l : Fin N, (φ l m j.1 g (a l)).toReal
    have hbell : ∀ t, G.markovValue k m j.1 g (φs t) = ∑ a, A a t * W a t := fun t ↦ by
      rw [G.markovValue_bellman_eq k m j g (φs t), G.stageMixedOp_def]
    have hfin_sup : ∀ s : Finset (G.JointAction m j.1),
        limsup (fun t ↦ ∑ a ∈ s, A a t * W a t) atTop ≤
          ∑ a ∈ s, G.stageActionOp m k (uSup (m + 1)) j a g * w0 a := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        have hbd1 : IsBoundedUnder (· ≥ ·) atTop fun t ↦ A a t * W a t :=
          isBoundedUnder_of ⟨0, fun t ↦ mul_nonneg (hact_bd m j g a t).1 (hw_bd m j g a t).1⟩
        have hbd2 : IsBoundedUnder (· ≤ ·) atTop fun t ↦ A a t * W a t :=
          isBoundedUnder_of ⟨1, fun t ↦ (mul_le_of_le_one_left (hw_bd m j g a t).1
            (hact_bd m j g a t).2).trans (hw_bd m j g a t).2⟩
        have hcbd3 : IsCoboundedUnder (· ≤ ·) atTop fun t ↦ ∑ b ∈ s', A b t * W b t :=
          isCoboundedUnder_le_of_le atTop fun t ↦ Finset.sum_nonneg fun b _ ↦
            mul_nonneg (hact_bd m j g b t).1 (hw_bd m j g b t).1
        have hbd4 : IsBoundedUnder (· ≤ ·) atTop fun t ↦ ∑ b ∈ s', A b t * W b t :=
          isBoundedUnder_of ⟨(s'.card : ℝ), fun t ↦ (Finset.sum_le_sum fun b _ ↦
            (mul_le_of_le_one_left (hw_bd m j g b t).1 (hact_bd m j g b t).2).trans
              (hw_bd m j g b t).2).trans (by simp)⟩
        refine (limsup_add_le hbd1 hbd2 hcbd3 hbd4).trans (add_le_add ?_ ih)
        have hmul := limsup_mul_le (Frequently.of_forall (f := atTop) fun t ↦ (hact_bd m j g a t).1)
          (isBoundedUnder_of ⟨1, fun t ↦ (hact_bd m j g a t).2⟩)
          (Eventually.of_forall fun t ↦ (hw_bd m j g a t).1)
          (isBoundedUnder_of ⟨1, fun t ↦ (hw_bd m j g a t).2⟩)
        change limsup (fun t ↦ A a t * W a t) atTop ≤
          limsup (A a) atTop * limsup (W a) atTop at hmul
        rw [(hw_tend m j g a).limsup_eq] at hmul
        exact hmul.trans (mul_le_mul_of_nonneg_right
          (G.limsup_stageActionOp_le k m j a g φs)
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
    simp_rw [uSup, hbell]; rw [G.stageMixedOp_def]; exact hfin_sup Finset.univ
  · let A : G.JointAction m j.1 → ℕ → ℝ := fun a t ↦
      G.stageActionOp m k (fun r q ↦ G.markovValue k (m + 1) r.1 q (φs t)) j a g
    let W : G.JointAction m j.1 → ℕ → ℝ := fun a t ↦ ∏ l : Fin N, (φs t l m j.1 g (a l)).toReal
    let w0 : G.JointAction m j.1 → ℝ := fun a ↦ ∏ l : Fin N, (φ l m j.1 g (a l)).toReal
    have hbell : ∀ t, G.markovValue k m j.1 g (φs t) = ∑ a, A a t * W a t := fun t ↦ by
      rw [G.markovValue_bellman_eq k m j g (φs t), G.stageMixedOp_def]
    have hfin_inf : ∀ s : Finset (G.JointAction m j.1),
        ∑ a ∈ s, G.stageActionOp m k (uInf (m + 1)) j a g * w0 a ≤
          liminf (fun t ↦ ∑ a ∈ s, A a t * W a t) atTop := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s' ha ih =>
        simp only [Finset.sum_insert ha]
        have hbd1 : IsBoundedUnder (· ≥ ·) atTop fun t ↦ A a t * W a t :=
          isBoundedUnder_of ⟨0, fun t ↦ mul_nonneg (hact_bd m j g a t).1 (hw_bd m j g a t).1⟩
        have hbd2 : IsBoundedUnder (· ≤ ·) atTop fun t ↦ A a t * W a t :=
          isBoundedUnder_of ⟨1, fun t ↦ (mul_le_of_le_one_left (hw_bd m j g a t).1
            (hact_bd m j g a t).2).trans (hw_bd m j g a t).2⟩
        have hbd3 : IsBoundedUnder (· ≥ ·) atTop fun t ↦ ∑ b ∈ s', A b t * W b t :=
          isBoundedUnder_of ⟨0, fun t ↦ Finset.sum_nonneg fun b _ ↦
            mul_nonneg (hact_bd m j g b t).1 (hw_bd m j g b t).1⟩
        have hcbd4 : IsCoboundedUnder (· ≥ ·) atTop fun t ↦ ∑ b ∈ s', A b t * W b t :=
          isCoboundedUnder_ge_of_le atTop fun t ↦ (Finset.sum_le_sum fun b _ ↦
            (mul_le_of_le_one_left (hw_bd m j g b t).1 (hact_bd m j g b t).2).trans
              (hw_bd m j g b t).2)
        refine (add_le_add ?_ ih).trans (le_liminf_add hbd1 hbd2 hbd3 hcbd4)
        have hmul := le_liminf_mul (Eventually.of_forall fun t ↦ (hact_bd m j g a t).1)
          (isBoundedUnder_of ⟨1, fun t ↦ (hact_bd m j g a t).2⟩)
          (Eventually.of_forall fun t ↦ (hw_bd m j g a t).1)
          (isCoboundedUnder_ge_of_le atTop fun t ↦ (hw_bd m j g a t).2)
        change liminf (A a) atTop * liminf (W a) atTop ≤
          liminf (fun t ↦ A a t * W a t) atTop at hmul
        rw [(hw_tend m j g a).liminf_eq] at hmul
        exact le_trans (mul_le_mul_of_nonneg_right
          (G.le_liminf_stageActionOp k m j a g φs)
          (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) hmul
    simp_rw [uInf, hbell]; rw [G.stageMixedOp_def]; exact hfin_inf Finset.univ

/-- **Lemma 1 (continuity on reachable states)**: under Assumption A, for every reachable state
$i \in S_n$ and goal $\bm{\lambda}$, $\bm{\phi} \mapsto F_n^k(i, \bm{\lambda}, \bm{\phi})$ is
continuous on $\bm{\Pi}_m$. -/
theorem continuous_markovValue_of_isReachableState [Countable State] (hA : G.AssumptionA)
    (k : Fin N) (n : ℕ) (i : G.S n) (hreach : G.IsReachableState n i) (lam : Fin N → ℚ) :
    Continuous (fun φ ↦ G.markovValue k n i lam φ) := by
  by_cases hiD : i.1 ∈ G.D
  · simp_rw [G.markovValue_of_mem_D k n hiD lam]; exact continuous_const
  · rw [continuous_iff_seqContinuous]; intro φs φ hφ
    let uSup := fun m (j : G.OutsideD m) g ↦ limsup (fun t ↦ G.markovValue k m j.1 g (φs t)) atTop
    let uInf := fun m (j : G.OutsideD m) g ↦ liminf (fun t ↦ G.markovValue k m j.1 g (φs t)) atTop
    obtain ⟨hSupM, hInfM, hSupLE, hInfGE⟩ := G.continuous_markovValue_seq k φs φ hφ
    have h1 := G.comparison_markov_le_of_isReachableState hA k φ uSup hSupM hSupLE n ⟨i, hiD⟩
      hreach lam
    have h2 := G.comparison_markov_ge_of_isReachableState hA k φ uInf hInfM hInfGE n ⟨i, hiD⟩
      hreach lam
    exact tendsto_of_le_liminf_of_limsup_le h2 h1
      (isBoundedUnder_of ⟨1, fun _ ↦ G.markovValue_le_one k n i lam _⟩)
      (isBoundedUnder_of ⟨0, fun _ ↦ G.markovValue_nonneg k n i lam _⟩)

/-- **Lemma 1 (uniform continuity on reachable states)**: under Assumption A, for every reachable
state $i \in S_n$ and goal $\bm{\lambda}$, $\bm{\phi} \mapsto F_n^k(i, \bm{\lambda}, \bm{\phi})$
is uniformly continuous on the compact space $\bm{\Pi}_m$. -/
theorem uniformContinuous_markovValue_of_isReachableState [Countable State] (hA : G.AssumptionA)
    (k : Fin N) (n : ℕ) (i : G.S n) (hreach : G.IsReachableState n i) (lam : Fin N → ℚ) :
    UniformContinuous (fun φ ↦ G.markovValue k n i lam φ) :=
  CompactSpace.uniformContinuous_of_continuous
    (G.continuous_markovValue_of_isReachableState hA k n i hreach lam)

/-- **Lemma 1 (continuity on all states)**: under `AssumptionATraj`, $\bm{\phi} \mapsto
F_n^k(i, \bm{\lambda}, \bm{\phi})$ is continuous on $\bm{\Pi}_m$ for every $i \in S_n$. -/
theorem continuous_markovValue [Countable State] (hAT : G.AssumptionATraj) (k : Fin N) (n : ℕ)
    (i : G.S n) (lam : Fin N → ℚ) :
    Continuous (fun φ ↦ G.markovValue k n i lam φ) := by
  by_cases hiD : i.1 ∈ G.D
  · simp_rw [G.markovValue_of_mem_D k n hiD lam]; exact continuous_const
  · rw [continuous_iff_seqContinuous]; intro φs φ hφ
    let uSup := fun m (j : G.OutsideD m) g ↦ limsup (fun t ↦ G.markovValue k m j.1 g (φs t)) atTop
    let uInf := fun m (j : G.OutsideD m) g ↦ liminf (fun t ↦ G.markovValue k m j.1 g (φs t)) atTop
    obtain ⟨hSupM, hInfM, hSupLE, hInfGE⟩ := G.continuous_markovValue_seq k φs φ hφ
    have h1 := G.comparison_markov_le hAT k φ uSup hSupM hSupLE n ⟨i, hiD⟩ lam
    have h2 := G.comparison_markov_ge hAT k φ uInf hInfM hInfGE n ⟨i, hiD⟩ lam
    exact tendsto_of_le_liminf_of_limsup_le h2 h1
      (isBoundedUnder_of ⟨1, fun _ ↦ G.markovValue_le_one k n i lam _⟩)
      (isBoundedUnder_of ⟨0, fun _ ↦ G.markovValue_nonneg k n i lam _⟩)

/-- **Lemma 1 (uniform continuity on all states)**: under `AssumptionATraj`, $\bm{\phi} \mapsto
F_n^k(i, \bm{\lambda}, \bm{\phi})$ is uniformly continuous on the compact space $\bm{\Pi}_m$ for
every $i \in S_n$. -/
theorem uniformContinuous_markovValue [Countable State] (hAT : G.AssumptionATraj) (k : Fin N)
    (n : ℕ) (i : G.S n) (lam : Fin N → ℚ) :
    UniformContinuous (fun φ ↦ G.markovValue k n i lam φ) :=
  CompactSpace.uniformContinuous_of_continuous (G.continuous_markovValue hAT k n i lam)

end ContinuityLemma1

end NonstationaryMarkovGame

end Papers.arxiv_2505_10126
