module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Mohammad
   Pirani, "On the Design of Resilient Distributed Single Time-Scale Estimators: A
   Graph-Theoretic Approach", arXiv:2505.01757 (v1), https://arxiv.org/abs/2505.01757. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.TensorProduct
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2505_01757.LinObservability
public import Papers.arxiv_2505_01757.StructuralObservability
public import Papers.arxiv_2505_01757.EstimatorDesign

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Kronecker-Product Structural and Generic Observability for Distributed Estimation

This module formalizes the Kronecker-product graph theory, generic observability lifting, and
global observability necessity underlying Lemma 2 (`\label{lem_sc}`, `link-rev3.tex:273-278`) and
Footnote 3 (`link-rev3.tex:382`) of `arXiv:2505.01757v1` under standard Lean axioms:

* **Graph-level Kronecker identities**: `influenceDigraph_kronecker`, `supportDigraph_kronecker`,
  `isStructurallyFullRank_tensorProd`, `isSupportedOnDigraph_kronecker`,
  `distributedMeasuredStates`, `isOutputConnected_tensorProd`, and
  `not_isOutputConnected_tensorProd_of_unreachable_sensor`.
* **Algebraic Kronecker observability lifting**: self-contained proofs of
  `isObservable_kronecker_of_forall_isObservable_single` and
  `exists_kronecker_isObservable_of_isStronglyConnected` via `LinObservability` PBH eigenvectors,
  spanning reachability in-forests, and multivariate polynomial nonvanishing.
* **Lemma 2 generic and structural observability**: `lemma_two_kronecker_generic_observable`
  collapses multi-row sensor outputs `C_loc : m → Matrix p n ℝ` into generic rank-one combinations
  preserving sensed state sets via univariate polynomial avoidance, obtaining nonsingular supported
  realizations `(W, A)` making `(W ⊗ₖ A, sharedMeasurementMatrix C_loc)` genuinely Kalman
  observable; `lemma_two_kronecker_structurallyObservable` deduces structural observability.
* **Necessity criteria and concrete witness**: `not_isObservable_kronecker_of_sink_scc_unreach`,
  `not_isObservable_kronecker_of_unreach_sink_scc`, their `sharedMeasurementMatrix` analogues,
  Footnote 3 global observability necessity
  (`isObservable_concatOutputMatrix_of_isObservable_kronecker` and
  `isStructurallyObservable_concatOutputMatrix_of_isStructurallyObservable_tensorProd`), and
  `exists_kronecker_observable_fin_two`.
-/

public section

namespace Papers.arxiv_2505_01757

open Filter Matrix Relation
open scoped Kronecker Topology

variable {m n p : Type*}

section KroneckerDigraphAndSupport

/-- The influence digraph of a real Kronecker product `W ⊗ₖ A` equals the tensor product of the
influence digraphs of `W` and `A`. -/
theorem influenceDigraph_kronecker (W : Matrix m m ℝ) (A : Matrix n n ℝ) :
    influenceDigraph (W ⊗ₖ A) = (influenceDigraph W).tensorProd (influenceDigraph A) := by
  ext ⟨i₂, v⟩ ⟨i₁, u⟩
  simp [influenceDigraph_adj, Digraph.tensorProd_adj, Matrix.kroneckerMap_apply]

/-- When `W` has nonnegative entries, the positive-weight support digraph of `W ⊗ₖ A` equals the
tensor product of `W.supportDigraph` and `A.supportDigraph`. -/
theorem supportDigraph_kronecker {W : Matrix m m ℝ} (A : Matrix n n ℝ)
    (hW : ∀ i₁ i₂, 0 ≤ W i₁ i₂) :
    (W ⊗ₖ A).supportDigraph = W.supportDigraph.tensorProd A.supportDigraph := by
  ext ⟨i₁, u⟩ ⟨i₂, v⟩
  simp only [Matrix.supportDigraph_adj, Digraph.tensorProd_adj, Matrix.kroneckerMap_apply]
  refine ⟨fun h ↦ ?_, fun ⟨hw, ha⟩ ↦ mul_pos hw ha⟩
  have hw0 : W i₁ i₂ ≠ 0 := left_ne_zero_of_mul (ne_of_gt h)
  exact ⟨lt_of_le_of_ne (hW i₁ i₂) hw0.symm, pos_of_mul_pos_right h (hW i₁ i₂)⟩

/-- The tensor product of two structurally full-rank digraphs is structurally full-rank. -/
theorem isStructurallyFullRank_tensorProd {𝒢 : Digraph m} {𝒜 : Digraph n}
    (h𝒢 : IsStructurallyFullRank 𝒢) (h𝒜 : IsStructurallyFullRank 𝒜) :
    IsStructurallyFullRank (𝒢.tensorProd 𝒜) :=
  let ⟨σG, hσG⟩ := isStructurallyFullRank_iff.mp h𝒢
  let ⟨σA, hσA⟩ := isStructurallyFullRank_iff.mp h𝒜
  isStructurallyFullRank_iff.mpr ⟨Equiv.prodCongr σG σA, fun ⟨i, v⟩ ↦ ⟨hσG i, hσA v⟩⟩

/-- The Kronecker product of matrices supported on `G_N` and `G` is supported on
`G_N.tensorProd G`. -/
theorem isSupportedOnDigraph_kronecker {R : Type*} [MulZeroClass R]
    {G_N : Digraph m} {G : Digraph n} {W : Matrix m m R} {A : Matrix n n R}
    (hW : IsSupportedOnDigraph G_N W) (hA : IsSupportedOnDigraph G A) :
    IsSupportedOnDigraph (G_N.tensorProd G) (W ⊗ₖ A) :=
  isSupportedOnDigraph_iff.mpr fun ⟨i₁, u⟩ ⟨i₂, v⟩ hne ↦ by
    simp only [Matrix.kroneckerMap_apply] at hne
    exact ⟨isSupportedOnDigraph_iff.mp hW i₁ i₂ (left_ne_zero_of_mul hne),
      isSupportedOnDigraph_iff.mp hA u v (right_ne_zero_of_mul hne)⟩

/-- Set of composite state nodes `(i, v) : m × n` where state `v` is directly measured by sensor
`i` according to `O_loc : m → Set n`. -/
def distributedMeasuredStates (O_loc : m → Set n) : Set (m × n) :=
  {idx | idx.2 ∈ O_loc idx.1}

lemma distributedMeasuredStates_def (O_loc : m → Set n) :
    distributedMeasuredStates O_loc = {idx | idx.2 ∈ O_loc idx.1} := by
  rw [distributedMeasuredStates]

@[simp]
theorem mem_distributedMeasuredStates_iff (O_loc : m → Set n) (idx : m × n) :
    idx ∈ distributedMeasuredStates O_loc ↔ idx.2 ∈ O_loc idx.1 := .rfl

/-- Characterization of `sensedVertices (sharedMeasurementMatrix C_loc)` via
`distributedMeasuredStates`. -/
theorem sensedVertices_sharedMeasurementMatrix_eq_distributed [DecidableEq m] [Fintype p]
    (C_loc : m → Matrix p n ℝ) :
    sensedVertices (sharedMeasurementMatrix C_loc) =
      distributedMeasuredStates (fun i ↦ sensedVertices (C_loc i)) :=
  sensedVertices_sharedMeasurementMatrix C_loc

private lemma reflTransGen_tensorProd_of_left_of_adj_self {𝒢 : Digraph m} {𝒜 : Digraph n}
    {w : n} (hw : 𝒜.Adj w w) {i₁ i₂ : m} (h : ReflTransGen 𝒢.Adj i₁ i₂) :
    ReflTransGen (𝒢.tensorProd 𝒜).Adj (i₁, w) (i₂, w) := by
  induction h with
  | refl => exact .refl
  | tail _ hij ih => exact ih.tail ⟨hij, hw⟩

private lemma exists_reflTransGen_tensorProd_of_right {𝒢 : Digraph m} {𝒜 : Digraph n}
    (hout : ∀ i : m, ∃ j : m, 𝒢.Adj i j) (i : m) {v w : n} (h : ReflTransGen 𝒜.Adj v w) :
    ∃ i' : m, ReflTransGen (𝒢.tensorProd 𝒜).Adj (i, v) (i', w) := by
  induction h with
  | refl => exact ⟨i, .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨i', hi'⟩ := ih
    obtain ⟨i'', hi''⟩ := hout i'
    exact ⟨i'', hi'.tail ⟨hi'', hbc⟩⟩

private lemma reflTransGen_tensorProd_elim {𝒢 : Digraph m} {𝒜 : Digraph n} {p q : m × n}
    (h : ReflTransGen (𝒢.tensorProd 𝒜).Adj p q) :
    ReflTransGen 𝒢.Adj p.1 q.1 ∧ ReflTransGen 𝒜.Adj p.2 q.2 := by
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ hab ih => exact ⟨ih.1.tail hab.1, ih.2.tail hab.2⟩

/-- If `𝒢` is strongly connected with an outgoing arc at every sensor, `𝒜` is reflexive, and
`𝒜` is output-connected to the union of local measurement sets, then `𝒢.tensorProd 𝒜` is
output-connected to `distributedMeasuredStates O_loc`. -/
theorem isOutputConnected_tensorProd {𝒢 : Digraph m} {𝒜 : Digraph n} {O_loc : m → Set n}
    (hG_sc : 𝒢.IsStronglyConnected) (hG_out : ∀ i : m, ∃ j : m, 𝒢.Adj i j)
    (hA_refl : 𝒜.IsReflexive)
    (hA_obs : IsOutputConnected 𝒜 (activeMeasuredStates O_loc Set.univ)) :
    IsOutputConnected (𝒢.tensorProd 𝒜) (distributedMeasuredStates O_loc) := by
  rw [isOutputConnected_iff] at hA_obs ⊢
  rintro ⟨i, v⟩
  obtain ⟨w, hw_act, hvw⟩ := hA_obs v
  rw [mem_activeMeasuredStates_iff] at hw_act
  obtain ⟨j, -, hwj⟩ := hw_act
  obtain ⟨i', hii'⟩ := exists_reflTransGen_tensorProd_of_right hG_out i hvw
  have hi'j : ReflTransGen (𝒢.tensorProd 𝒜).Adj (i', w) (j, w) :=
    reflTransGen_tensorProd_of_left_of_adj_self (hA_refl.adj_self w) (hG_sc.reflTransGen i' j)
  exact ⟨(j, w), hwj, hii'.trans hi'j⟩

/-- If `C` is a parent SCC of `𝒜` and sensor `j₀` cannot reach in `𝒢` any sensor measuring a
state in `C`, then `𝒢.tensorProd 𝒜` is not output-connected to `distributedMeasuredStates O_loc`. -/
theorem not_isOutputConnected_tensorProd_of_unreachable_sensor
    {𝒢 : Digraph m} {𝒜 : Digraph n} {O_loc : m → Set n}
    {C : 𝒜.SCC} (hC : IsParentSCC 𝒜 C) (j₀ : m)
    (hunreach : ∀ i u, u ∈ C.carrier → u ∈ O_loc i → ¬ ReflTransGen 𝒢.Adj j₀ i) :
    ¬ IsOutputConnected (𝒢.tensorProd 𝒜) (distributedMeasuredStates O_loc) := by
  intro hconn
  rw [isOutputConnected_iff] at hconn
  obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
  obtain ⟨⟨i, u⟩, hiu_mem, hpath⟩ := hconn (j₀, v₀)
  obtain ⟨hG_path, hA_path⟩ := reflTransGen_tensorProd_elim hpath
  have huC : u ∈ C.carrier :=
    (isParentSCC_iff_isSink.mp hC).mem_carrier_of_reflTransGen hv₀ hA_path
  exact hunreach i u huC hiu_mem hG_path

end KroneckerDigraphAndSupport

/-! ### Private Reachability-Forest and Observability-Matrix Helpers -/

section PrivateHelpers

private lemma exists_max_dist_support {V β : Type*} [Finite V] [Zero β] {G : Digraph V}
    {U : Set V} (F : ReachabilityForest G U) {f : V → β} (hf : f ≠ 0) :
    ∃ u₀ : V, f u₀ ≠ 0 ∧ ∀ v : V, f v ≠ 0 → F.dist v ≤ F.dist u₀ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let nz : Finset V := Finset.univ.filter fun v ↦ f v ≠ 0
  have hnz : nz.Nonempty := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by by_contra hall; push Not at hall; exact hf (funext hall)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image nz F.dist hnz
  exact ⟨u₀, (Finset.mem_filter.mp hu₀).2,
    fun v hv ↦ hmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩

private noncomputable def reflexiveForestEdgeWeight {V : Type*} {G : Digraph V} {U : Set V}
    (F : ReachabilityForest G U) (u v : V) : ℝ := by
  classical
  exact if v ∉ U ∧ F.parent v = u then 1 else 0

private lemma reflexiveForestEdgeWeight_eq_one_iff {V : Type*} {G : Digraph V} {U : Set V}
    (F : ReachabilityForest G U) (u v : V) :
    reflexiveForestEdgeWeight F u v = 1 ↔ v ∉ U ∧ F.parent v = u := by
  classical
  unfold reflexiveForestEdgeWeight
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h1 ↦ absurd h1 zero_ne_one, fun h' ↦ absurd h' h⟩

private lemma reflexiveForestEdgeWeight_eq_zero_iff {V : Type*} {G : Digraph V} {U : Set V}
    (F : ReachabilityForest G U) (u v : V) :
    reflexiveForestEdgeWeight F u v = 0 ↔ ¬ (v ∉ U ∧ F.parent v = u) := by
  classical
  unfold reflexiveForestEdgeWeight
  split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h' ↦ absurd h h'⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma reflexiveForestEdgeWeight_sum_eq_zero {V M : Type*} [Fintype V] [AddCommGroup M]
    [Module ℂ M] {G : Digraph V} {U : Set V} (F : ReachabilityForest G U) (u : V) (X : V → M)
    (hzero : ∀ v : V, v ∉ U → F.parent v = u → X v = 0) :
    ∑ v : V, (reflexiveForestEdgeWeight F u v : ℂ) • X v = 0 := by
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hc : v ∉ U ∧ F.parent v = u
  · rw [hzero v hc.1 hc.2, smul_zero]
  · rw [(reflexiveForestEdgeWeight_eq_zero_iff F u v).mpr hc, Complex.ofReal_zero, zero_smul]

private lemma reflexiveForestEdgeWeight_sum_eq_single_on_path {V M : Type*} [Fintype V]
    [AddCommGroup M] [Module ℂ M] {G : Digraph V} {U : Set V} (F : ReachabilityForest G U)
    {u₀ : V} {j : ℕ} (hj : j < F.dist u₀) (X : V → M)
    (hoff : ∀ v : V, v ∉ F.path u₀ → X v = 0) :
    ∑ v : V, (reflexiveForestEdgeWeight F (F.parent^[j + 1] u₀) v : ℂ) • X v =
      X (F.parent^[j] u₀) := by
  classical
  rw [Finset.sum_eq_single (F.parent^[j] u₀)]
  · rw [(reflexiveForestEdgeWeight_eq_one_iff F _ _).mpr
      ⟨F.iterate_parent_not_mem hj, (Function.iterate_succ_apply' F.parent j u₀).symm⟩,
      Complex.ofReal_one, one_smul]
  · intro v _ hvne
    by_cases hc : v ∉ U ∧ F.parent v = F.parent^[j + 1] u₀
    · rw [hoff v fun hm ↦ hvne (F.unique_child_on_path hj hc.1 hc.2 hm), smul_zero]
    · rw [(reflexiveForestEdgeWeight_eq_zero_iff F _ v).mpr hc, Complex.ofReal_zero, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private noncomputable def reflexiveForestMatrix {V : Type*} [DecidableEq V] {G : Digraph V}
    {U : Set V} (F : ReachabilityForest G U) (d : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ (if u = v then d v else 0) + reflexiveForestEdgeWeight F u v

private lemma reflexiveForestMatrix_apply {V : Type*} [DecidableEq V] {G : Digraph V}
    {U : Set V} (F : ReachabilityForest G U) (d : V → ℝ) (u v : V) :
    reflexiveForestMatrix F d u v =
      (if u = v then d v else 0) + reflexiveForestEdgeWeight F u v := rfl

private lemma reflexiveForestMatrix_isSupportedOnDigraph {V : Type*} [DecidableEq V]
    {G : Digraph V} {U : Set V} (F : ReachabilityForest G U) (hrefl : G.IsReflexive)
    (d : V → ℝ) : IsSupportedOnDigraph G (reflexiveForestMatrix F d) :=
  isSupportedOnDigraph_iff.mpr fun u v huv ↦ by
    rw [reflexiveForestMatrix_apply] at huv
    by_cases heq : u = v
    · subst heq; exact hrefl.adj_self u
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, zero_add] at huv
      have hc : v ∉ U ∧ F.parent v = u := by
        by_contra hnot; exact huv ((reflexiveForestEdgeWeight_eq_zero_iff F u v).mpr hnot)
      rw [← hc.2]; exact F.parent_adj hc.1

private lemma det_ne_zero_of_mulVec_injective {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {A : Matrix V V K} (hinj : Function.Injective A.mulVec) : A.det ≠ 0 := fun hdet ↦ by
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (hinj (by rw [hAv, Matrix.mulVec_zero]))

private lemma reflexiveForestMatrix_det_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {U : Set V} (F : ReachabilityForest G U) {d : V → ℝ} (hd0 : ∀ v, d v ≠ 0) :
    (reflexiveForestMatrix F d).det ≠ 0 := by
  refine det_ne_zero_of_mulVec_injective fun x y hxy ↦ by
    by_contra hne
    have hsub : reflexiveForestMatrix F d *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    let z : V → ℂ := fun v ↦ ((x - y) v : ℂ)
    have hz : z ≠ 0 := fun h0 ↦
      hne (sub_eq_zero.mp (funext fun v ↦ Complex.ofReal_injective (congr_fun h0 v)))
    obtain ⟨u₀, hzu₀, hmax⟩ := exists_max_dist_support F hz
    have heq0 : ((reflexiveForestMatrix F d).map (algebraMap ℝ ℂ) *ᵥ z) u₀ = 0 := by
      simpa [Matrix.mulVec, dotProduct, z] using congrArg (algebraMap ℝ ℂ) (congr_fun hsub u₀)
    have hmul :
        ((reflexiveForestMatrix F d).map (algebraMap ℝ ℂ) *ᵥ z) u₀ =
          (d u₀ : ℂ) * z u₀ + ∑ v : V, (reflexiveForestEdgeWeight F u₀ v : ℂ) • z v := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, reflexiveForestMatrix_apply,
        Complex.coe_algebraMap, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, smul_eq_mul]
      congr 1; rw [Finset.sum_eq_single u₀]
      · simp
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro hu; exact absurd (Finset.mem_univ u₀) hu
    rw [hmul, reflexiveForestEdgeWeight_sum_eq_zero F u₀ z fun v hv hp ↦ by
      by_contra hvne; have hs := F.dist_parent hv
      rw [hp] at hs; have := hmax v hvne; omega, add_zero] at heq0
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hd0 u₀)) hzu₀ heq0

private lemma norm_mulVec_le_entrySum {S : Type*} [Fintype S] (B : Matrix S S ℂ) (v : S → ℂ) :
    ‖B *ᵥ v‖ ≤ (∑ i : S, ∑ j : S, ‖B i j‖) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (norm_nonneg v))).mpr fun i ↦ ?_
  calc ‖(B *ᵥ v) i‖ ≤ ∑ j : S, ‖B i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j : S, ‖B i j‖ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j : S, ‖B i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun i' ↦ ∑ j : S, ‖B i' j‖)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
          (norm_nonneg v)

private def singleRowObsMatrix {S R : Type*} [CommRing R] [Fintype S] [DecidableEq S]
    (W : Matrix S S R) (C : Matrix Unit S R) : Matrix (Fin (Fintype.card S)) S R :=
  Matrix.of fun k j ↦ (C * W ^ (k : ℕ)) () j

private lemma singleRowObsMatrix_map {S R T : Type*} [CommRing R] [CommRing T] [Fintype S]
    [DecidableEq S] (f : R →+* T) (W : Matrix S S R) (C : Matrix Unit S R) :
    singleRowObsMatrix (W.map f) (C.map f) = (singleRowObsMatrix W C).map f := by
  ext k j
  have hmul : C.map f * (W.map f) ^ (k : ℕ) = (C * W ^ (k : ℕ)).map f := by
    have h1 : (W.map f) ^ (k : ℕ) = (W ^ (k : ℕ)).map f := by
      simpa only [RingHom.mapMatrix_apply] using (map_pow f.mapMatrix W (k : ℕ)).symm
    rw [h1]
    ext a b
    simp [Matrix.mul_apply]
  simp [singleRowObsMatrix, hmul]

private lemma isObservable_real_iff_det_gram_ne_zero {S : Type*} [Fintype S] [DecidableEq S]
    {W : Matrix S S ℝ} {C : Matrix Unit S ℝ} :
    W.IsObservable C ↔
      ((singleRowObsMatrix W C)ᵀ * singleRowObsMatrix W C).det ≠ 0 := by
  let O := singleRowObsMatrix W C
  have hinj_iff : W.IsObservable C ↔ Function.Injective O.mulVec := by
    rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card]
    constructor
    · intro hbot x y hxy
      have hsub : O *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
      have hmem : x - y ∈ unobservableSubmoduleUpTo W C (Fintype.card S) := by
        rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
        intro k hk
        ext ⟨⟩
        have hk0 := congr_fun hsub ⟨k, hk⟩
        simpa [O, singleRowObsMatrix, Matrix.mulVec, dotProduct] using hk0
      rw [hbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    · intro hinj
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
      apply hinj
      rw [Matrix.mulVec_zero]
      ext k
      have hxk := congr_fun (hx k.1 k.2) ()
      simpa [O, singleRowObsMatrix, Matrix.mulVec, dotProduct] using hxk
  rw [hinj_iff]
  constructor
  · intro hinj
    refine det_ne_zero_of_mulVec_injective fun x y hxy ↦ ?_
    have hsub : (Oᵀ * O) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hdot : dotProduct (O *ᵥ (x - y)) (O *ᵥ (x - y)) = 0 :=
      calc dotProduct (O *ᵥ (x - y)) (O *ᵥ (x - y))
          = dotProduct ((x - y) ᵥ* Oᵀ) (O *ᵥ (x - y)) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct (x - y) (Oᵀ *ᵥ (O *ᵥ (x - y))) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = dotProduct (x - y) ((Oᵀ * O) *ᵥ (x - y)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsub, dotProduct_zero]
    have hOx : O *ᵥ (x - y) = 0 := funext fun k ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
        hdot k (Finset.mem_univ k))
    exact sub_eq_zero.mp (hinj (by rw [hOx, Matrix.mulVec_zero]))
  · intro hdet x y hxy
    have hsub : (Oᵀ * O) *ᵥ (x - y) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero]
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, sub_ne_zero.mpr hne, hsub⟩)

end PrivateHelpers

/-! ### Genuine Algebraic Kronecker Observability Lifting -/

section KroneckerObservabilityLifting

/-- Fixed-network composite observability lifting: given any nonsingular matrix `W` that is
observable from every single coordinate sensor, and any reflexive digraph `𝒜` in which every state
reaches a sensed state of `H`, there exists a nonsingular matrix `A` supported on `𝒜` such that
`(W ⊗ₖ A, D_H)` is observable. -/
theorem isObservable_kronecker_of_forall_isObservable_single
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {𝒜 : Digraph n} {H : Matrix m n ℝ} (hrefl : 𝒜.IsReflexive)
    (hreach : ∀ v : n, ∃ u ∈ sensedVertices H, Relation.ReflTransGen 𝒜.Adj v u)
    {W : Matrix m m ℝ} (hWdet : W.det ≠ 0)
    (hWobs : ∀ i : m,
      W.IsObservable (Matrix.of fun (_ : Unit) j ↦ if j = i then (1 : ℝ) else 0)) :
    ∃ A : Matrix n n ℝ, IsSupportedOnDigraph 𝒜 A ∧ A.det ≠ 0 ∧
      Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := by
  classical
  obtain ⟨F⟩ := exists_reachabilityForest 𝒜 (sensedVertices H) hreach
  let Wℂ : Matrix m m ℂ := W.map (algebraMap ℝ ℂ)
  have hWℂdet : Wℂ.det ≠ 0 := by
    change ((algebraMap ℝ ℂ).mapMatrix W).det ≠ 0
    rw [← RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr hWdet
  have hWℂinv : Wℂ⁻¹ * Wℂ = 1 := Matrix.nonsing_inv_mul Wℂ (isUnit_iff_ne_zero.mpr hWℂdet)
  let KW : ℝ := ∑ i : m, ∑ j : m, ‖Wℂ i j‖
  let KW' : ℝ := ∑ i : m, ∑ j : m, ‖Wℂ⁻¹ i j‖
  have hKW_nn : 0 ≤ KW :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hKW'_nn : 0 ≤ KW' :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let M : ℝ := KW * KW' + 2; have hM_gt : KW * KW' < M := by linarith
  have hM_gt1 : 1 < M := by nlinarith
  let eV : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let d : n → ℝ := fun v ↦ M ^ (eV v : ℕ)
  have hd_pos : ∀ v : n, 0 < d v := fun v ↦ pow_pos (by linarith) _
  have hd0 : ∀ v : n, d v ≠ 0 := fun v ↦ (hd_pos v).ne'
  let A := reflexiveForestMatrix F d
  refine ⟨A, reflexiveForestMatrix_isSupportedOnDigraph F hrefl d,
    reflexiveForestMatrix_det_ne_zero F hd0, isObservable_real_iff_pbh.mpr ?_⟩
  intro lam z hz heig
  let U := sensedVertices H; let Z : n → (m → ℂ) := fun v i ↦ z (i, v)
  have hZne : Z ≠ 0 := fun h0 ↦ hz (funext fun ⟨i, v⟩ ↦ congr_fun (congr_fun h0 v) i)
  have hslice : ∀ u : n, (d u : ℂ) • (Wℂ *ᵥ Z u) +
      ∑ v : n, (reflexiveForestEdgeWeight F u v : ℂ) • (Wℂ *ᵥ Z v) = lam • Z u := fun u ↦ by
    ext i; have he := congr_fun heig (i, u)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.add_apply] at he ⊢
    rw [Fintype.sum_prod_type_right] at he
    rw [show ∑ v : n, ∑ j : m, (((W ⊗ₖ A) (i, u) (j, v) : ℝ) : ℂ) * z (j, v) =
        ∑ v : n, (A u v : ℂ) * (Wℂ *ᵥ Z v) i from Finset.sum_congr rfl fun v _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Wℂ, Z, Matrix.map_apply, Complex.coe_algebraMap,
        Matrix.kroneckerMap_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul]; ring] at he
    rw [show ∑ v : n, (A u v : ℂ) * (Wℂ *ᵥ Z v) i = (d u : ℂ) * (Wℂ *ᵥ Z u) i +
        ∑ v : n, (reflexiveForestEdgeWeight F u v : ℂ) * (Wℂ *ᵥ Z v) i by
      simp only [A, reflexiveForestMatrix_apply, Complex.ofReal_add, add_mul,
        Finset.sum_add_distrib]
      congr 1; rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro hu; exact absurd (Finset.mem_univ u) hu] at he
    exact he
  have heig_bounds : ∀ (nu : ℂ) (y : m → ℂ), y ≠ 0 → Wℂ *ᵥ y = nu • y →
      ‖nu‖ ≤ KW ∧ 1 ≤ ‖nu‖ * KW' := fun nu y hy hWy ↦ by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have h1 : ‖nu‖ * ‖y‖ ≤ KW * ‖y‖ :=
      (by rw [hWy, norm_smul] : ‖nu‖ * ‖y‖ = ‖Wℂ *ᵥ y‖).trans_le (norm_mulVec_le_entrySum Wℂ y)
    have hinv_y : y = nu • (Wℂ⁻¹ *ᵥ y) := by
      rw [← Matrix.mulVec_smul, ← hWy, Matrix.mulVec_mulVec, hWℂinv, Matrix.one_mulVec]
    have h2 : ‖y‖ ≤ ‖nu‖ * KW' * ‖y‖ :=
      calc ‖y‖ = ‖nu • (Wℂ⁻¹ *ᵥ y)‖ := congrArg norm hinv_y
        _ = ‖nu‖ * ‖Wℂ⁻¹ *ᵥ y‖ := norm_smul _ _
        _ ≤ ‖nu‖ * (KW' * ‖y‖) := mul_le_mul_of_nonneg_left
              (norm_mulVec_le_entrySum Wℂ⁻¹ y) (norm_nonneg nu)
        _ = ‖nu‖ * KW' * ‖y‖ := by ring
    exact ⟨le_of_mul_le_mul_right h1 hny, by nlinarith⟩
  obtain ⟨u₀, hZu₀, hmax⟩ := exists_max_dist_support F hZne
  let mu : ℂ := lam / (d u₀ : ℂ)
  have hWZu₀ : Wℂ *ᵥ Z u₀ = mu • Z u₀ := by
    have hs := hslice u₀
    rw [reflexiveForestEdgeWeight_sum_eq_zero F u₀ (fun v ↦ Wℂ *ᵥ Z v) fun v hv hp ↦ by
      have hZv : Z v = 0 := by
        by_contra hvne; have hd := F.dist_parent hv
        rw [hp] at hd; have := hmax v hvne; omega
      rw [hZv, Matrix.mulVec_zero], add_zero] at hs
    have h1 := congrArg ((d u₀ : ℂ)⁻¹ • ·) hs
    simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd0 u₀)), one_smul] at h1
    simpa [mu, div_eq_inv_mul] using h1
  have hmu_bounds := heig_bounds mu (Z u₀) hZu₀ hWZu₀
  have hlam_eq : lam = (d u₀ : ℂ) * mu := by
    simp only [mu]; exact (mul_div_cancel₀ lam (Complex.ofReal_ne_zero.mpr (hd0 u₀))).symm
  have hsep : ∀ {w : n} (y : m → ℂ), w ≠ u₀ → (d w : ℂ) • (Wℂ *ᵥ y) = lam • y → y = 0 := by
    intro w y hw hy; by_contra hyne
    have hWy : Wℂ *ᵥ y = (lam / (d w : ℂ)) • y := by
      have h1 := congrArg ((d w : ℂ)⁻¹ • ·) hy
      simp only [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd0 w)), one_smul] at h1
      simpa [div_eq_inv_mul] using h1
    have hnu := heig_bounds (lam / (d w : ℂ)) y hyne hWy
    have hnorm_nu : ‖lam / (d w : ℂ)‖ = (d u₀ / d w) * ‖mu‖ := by
      rw [hlam_eq, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hd_pos u₀).le, Real.norm_of_nonneg (hd_pos w).le]; ring
    rw [hnorm_nu] at hnu
    rcases lt_or_gt_of_ne
        (fun h : (eV w : ℕ) = (eV u₀ : ℕ) ↦ hw (eV.injective (Fin.ext h))) with hlt | hgt
    · have hratio : M ≤ d u₀ / d w := by
        rw [le_div_iff₀ (hd_pos w),
          show M * d w = M ^ ((eV w : ℕ) + 1) by simp only [d, pow_succ']]
        exact pow_le_pow_right₀ hM_gt1.le (Nat.succ_le_of_lt hlt)
      have h1 : M * ‖mu‖ ≤ KW :=
        le_trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg mu)) hnu.1
      have h2 : M * (‖mu‖ * KW') ≤ KW * KW' := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hKW'_nn
      nlinarith
    · have hratio : M * d u₀ ≤ d w := by
        rw [show M * d u₀ = M ^ ((eV u₀ : ℕ) + 1) by simp only [d, pow_succ']]
        exact pow_le_pow_right₀ hM_gt1.le (Nat.succ_le_of_lt hgt)
      have h1 : d u₀ / d w * ‖mu‖ * KW' ≤ d u₀ / d w * (KW * KW') := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu_bounds.1
          (div_nonneg (hd_pos u₀).le (hd_pos w).le)) hKW'_nn
        linarith
      have h2 : d u₀ / d w * (KW * KW') < d u₀ / d w * M :=
        mul_lt_mul_of_pos_left hM_gt (div_pos (hd_pos u₀) (hd_pos w))
      have h3 : d u₀ / d w * M ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (hd_pos w)]; linarith
      linarith [hnu.2]
  have hoff : ∀ w : n, w ∉ F.path u₀ → Z w = 0 :=
    F.downward_induction u₀ (fun w ↦ Z w = 0) fun w hw hchildren ↦ by
      have hs := hslice w
      rw [reflexiveForestEdgeWeight_sum_eq_zero F w (fun v ↦ Wℂ *ᵥ Z v) fun v hv hp ↦ by
        rw [hchildren v hv hp, Matrix.mulVec_zero], add_zero] at hs
      exact hsep (Z w) (fun h ↦ by subst h; exact hw (F.self_mem_path w)) hs
  have hon : ∀ j ≤ F.dist u₀, ∃ α : ℂ, α ≠ 0 ∧ Z (F.parent^[j] u₀) = α • Z u₀ := by
    intro j; induction j with
    | zero => intro _; exact ⟨1, one_ne_zero, by simp⟩
    | succ j ih =>
      intro hj; obtain ⟨α, hα, hZprev⟩ := ih (Nat.le_of_succ_le hj)
      let w := F.parent^[j + 1] u₀
      have hw_ne : w ≠ u₀ := fun h ↦ by
        have hdj := F.dist_iterate_parent u₀ (j + 1) hj
        change F.dist w + (j + 1) = F.dist u₀ at hdj
        rw [h] at hdj; omega
      have hs := hslice w
      rw [reflexiveForestEdgeWeight_sum_eq_single_on_path F hj (fun v ↦ Wℂ *ᵥ Z v)
        (fun v hv ↦ by rw [hoff v hv, Matrix.mulVec_zero]), hZprev, Matrix.mulVec_smul,
        hWZu₀] at hs
      have hdiff_ne : (d u₀ : ℂ) - (d w : ℂ) ≠ 0 := fun h0 ↦
        hw_ne (eV.injective (Fin.ext ((StrictMono.injective (pow_right_strictMono₀ hM_gt1))
          (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm)))
      let β : ℂ := ((d u₀ : ℂ) - (d w : ℂ))⁻¹ * α
      have hsub : (d w : ℂ) • (Wℂ *ᵥ (Z w - β • Z u₀)) = lam • (Z w - β • Z u₀) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hWZu₀, smul_sub, smul_sub]
        have haux : (d w : ℂ) • (β • (mu • Z u₀)) + α • (mu • Z u₀) = lam • (β • Z u₀) := by
          rw [hlam_eq, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
          congr 1; simp only [β]; field_simp [hdiff_ne]; ring
        rw [eq_sub_of_add_eq hs, ← haux]; abel
      exact ⟨β, mul_ne_zero (inv_ne_zero hdiff_ne) hα,
        sub_eq_zero.mp (hsep (Z w - β • Z u₀) hw_ne hsub)⟩
  let r := F.parent^[F.dist u₀] u₀
  obtain ⟨α, hα, hZr⟩ := hon _ le_rfl
  obtain ⟨i₀, hi₀⟩ := mem_sensedVertices_iff.mp (F.iterate_parent_mem u₀)
  have hZu₀_i₀ : Z u₀ i₀ ≠ 0 := fun h0 ↦ by
    apply (isObservable_real_iff_pbh.mp (hWobs i₀)) mu (Z u₀) hZu₀ hWZu₀
    ext ⟨⟩; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Complex.coe_algebraMap, Pi.zero_apply]
    rw [Finset.sum_eq_single i₀]
    · simp [h0]
    · intro j _ hji; simp [hji]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  intro hDz; have h0 := congr_fun hDz (i₀, r)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
    Complex.coe_algebraMap, Pi.zero_apply] at h0
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀] at h0
  · rw [Finset.sum_eq_single r] at h0
    · simp only [↓reduceIte, Complex.ofReal_mul] at h0
      rw [show z (i₀, r) = α * Z u₀ i₀ from congr_fun hZr i₀] at h0
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hi₀)
        (Complex.ofReal_ne_zero.mpr hi₀)) (mul_ne_zero hα hZu₀_i₀) h0
    · intro v _ hvr; simp only [↓reduceIte]
      by_cases hvU : v ∈ U
      · rw [show z (i₀, v) = 0 from congr_fun (hoff v fun hm ↦
          hvr (F.eq_root_of_mem_target_of_mem_path hvU hm)) i₀, mul_zero]
      · have hHv : H i₀ v = 0 := by
          by_contra hne; exact hvU (mem_sensedVertices_iff.mpr ⟨i₀, hne⟩)
        simp [hHv]
    · intro hm; exact absurd (Finset.mem_univ r) hm
  · intro i₂ _ hi₂; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi₂]
  · intro hm; exact absurd (Finset.mem_univ i₀) hm

/-- **Composite Kronecker-product structural observability**: if `𝒢` is strongly connected and
structurally full-rank, and `𝒜` is reflexive with every vertex reaching a sensed vertex of `H`,
then there exist nonsingular real matrices `W` supported on `𝒢` and `A` supported on `𝒜` such
that `(W ⊗ₖ A, D_H)` is observable. -/
theorem exists_kronecker_isObservable_of_isStronglyConnected
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {𝒢 : Digraph m} {𝒜 : Digraph n} {H : Matrix m n ℝ} (hrefl : 𝒜.IsReflexive)
    (hreach : ∀ v : n, ∃ u ∈ sensedVertices H, Relation.ReflTransGen 𝒜.Adj v u)
    (hrankG : IsStructurallyFullRank 𝒢) (hscG : 𝒢.IsStronglyConnected) :
    ∃ (W : Matrix m m ℝ) (A : Matrix n n ℝ), IsSupportedOnDigraph 𝒢 W ∧ W.det ≠ 0 ∧
      IsSupportedOnDigraph 𝒜 A ∧ A.det ≠ 0 ∧ Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := by
  classical
  let E := {e : m × m // 𝒢.Adj e.2 e.1}
  let W_sym : Matrix m m (MvPolynomial E ℝ) := Matrix.of fun i j ↦
    if h : 𝒢.Adj j i then MvPolynomial.X ⟨(i, j), h⟩ else 0
  let W_eval : (E → ℝ) → Matrix m m ℝ := fun x ↦ W_sym.map (MvPolynomial.eval x)
  have hWeval_supp : ∀ x : E → ℝ, IsSupportedOnDigraph 𝒢 (W_eval x) := fun x ↦
    isSupportedOnDigraph_iff.mpr fun i j hij ↦ by
      by_contra hnot; apply hij
      simp only [W_eval, W_sym, Matrix.map_apply, Matrix.of_apply, hnot, ↓reduceDIte, map_zero]
  have hWeval_surj : ∀ W : Matrix m m ℝ, IsSupportedOnDigraph 𝒢 W →
      ∃ x : E → ℝ, W_eval x = W := fun W hW ↦ ⟨fun e ↦ W e.1.1 e.1.2, by
    ext i j; simp only [W_eval, W_sym, Matrix.map_apply, Matrix.of_apply]
    split_ifs with h
    · simp
    · rw [map_zero]; symm; by_contra hne; exact h (isSupportedOnDigraph_iff.mp hW i j hne)⟩
  let P_det : MvPolynomial E ℝ := W_sym.det
  have hPdet_ne : P_det ≠ 0 := fun h0 ↦ by
    obtain ⟨W₀, hW₀supp, hW₀det⟩ := (isStructurallyFullRank_iff_exists_det_ne_zero 𝒢).mp hrankG
    obtain ⟨x₀, hx₀⟩ := hWeval_surj W₀ hW₀supp
    apply hW₀det; have hev := congrArg (MvPolynomial.eval x₀) h0
    rw [map_zero] at hev; rw [← hx₀]; simpa [P_det, W_eval, RingHom.map_det] using hev
  let eRow_sym : m → Matrix Unit m (MvPolynomial E ℝ) :=
    fun i ↦ Matrix.of fun _ j ↦ if j = i then 1 else 0
  let eRow : m → Matrix Unit m ℝ := fun i ↦ Matrix.of fun _ j ↦ if j = i then 1 else 0
  have heRow_map : ∀ (x : E → ℝ) (i : m), (eRow_sym i).map (MvPolynomial.eval x) = eRow i :=
    fun x i ↦ by
      ext ⟨⟩ j; simp only [eRow_sym, eRow, Matrix.map_apply, Matrix.of_apply]
      split_ifs <;> simp
  let P_obs : m → MvPolynomial E ℝ := fun i ↦
    ((singleRowObsMatrix W_sym (eRow_sym i))ᵀ * singleRowObsMatrix W_sym (eRow_sym i)).det
  have hPobs_eval : ∀ (x : E → ℝ) (i : m), MvPolynomial.eval x (P_obs i) =
      ((singleRowObsMatrix (W_eval x) (eRow i))ᵀ *
        singleRowObsMatrix (W_eval x) (eRow i)).det := fun x i ↦ by
    dsimp only [P_obs, W_eval]; rw [RingHom.map_det]; congr 1
    have hmul : ((singleRowObsMatrix W_sym (eRow_sym i))ᵀ *
        singleRowObsMatrix W_sym (eRow_sym i)).map (MvPolynomial.eval x) =
        (singleRowObsMatrix W_sym (eRow_sym i))ᵀ.map (MvPolynomial.eval x) *
          (singleRowObsMatrix W_sym (eRow_sym i)).map (MvPolynomial.eval x) := by
      ext a b; simp [Matrix.mul_apply]
    exact hmul.trans (by rw [Matrix.transpose_map, ← singleRowObsMatrix_map, heRow_map])
  have hPobs_ne : ∀ i : m, P_obs i ≠ 0 := fun i h0 ↦ by
    obtain ⟨W_i, hWi_supp, _, hWi_obs⟩ :=
      exists_det_ne_zero_isObservable_of_isStructurallyFullRank_of_reachable (H := eRow i) hrankG
        fun j ↦ ⟨i, mem_sensedVertices_iff.mpr ⟨(), by simp [eRow]⟩, hscG.reflTransGen j i⟩
    obtain ⟨x_i, hx_i⟩ := hWeval_surj W_i hWi_supp
    have hev := congrArg (MvPolynomial.eval x_i) h0
    rw [hPobs_eval, hx_i, map_zero] at hev
    exact isObservable_real_iff_det_gram_ne_zero.mp hWi_obs hev
  let P : MvPolynomial E ℝ := P_det * ∏ i : m, P_obs i
  have hP_ne : P ≠ 0 := mul_ne_zero hPdet_ne (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hPobs_ne i)
  obtain ⟨x, hx⟩ : ∃ x : E → ℝ, MvPolynomial.eval x P ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP_ne (MvPolynomial.funext_iff.mpr fun x ↦ by simp [hall x])
  have hWdet : (W_eval x).det ≠ 0 := fun h0 ↦ hx (by
    have : MvPolynomial.eval x P_det = 0 := by simpa [P_det, W_eval, RingHom.map_det] using h0
    simp [P, this])
  have hWobs : ∀ i : m, (W_eval x).IsObservable (eRow i) := fun i ↦ by
    rw [isObservable_real_iff_det_gram_ne_zero, ← hPobs_eval]
    intro h0; apply hx
    have hprod0 : MvPolynomial.eval x (∏ j : m, P_obs j) = 0 := by
      rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    simp [P, hprod0]
  obtain ⟨A, hAsupp, hAdet, hobs⟩ :=
    isObservable_kronecker_of_forall_isObservable_single hrefl hreach hWdet hWobs
  exact ⟨W_eval x, A, hWeval_supp x, hWdet, hAsupp, hAdet, hobs⟩

end KroneckerObservabilityLifting

/-! ### Lemma 2 Generic and Structural Kronecker Observability -/

section LemmaTwoGenericObservability

private lemma exists_rowWeights_nonzero_sensed {n p : Type*} [Finite n] [Fintype p]
    (C : Matrix p n ℝ) :
    ∃ w : p → ℝ, ∀ v : n, (∑ r : p, w r * C r v ≠ 0) ↔ v ∈ sensedVertices C := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let e : p ≃ Fin (Fintype.card p) := Fintype.equivFin p
  let poly : n → Polynomial ℝ := fun v ↦
    ∑ r : p, Polynomial.C (C r v) * Polynomial.X ^ (e r : ℕ)
  have hpoly_ne : ∀ v : n, v ∈ sensedVertices C → poly v ≠ 0 := by
    intro v hv h0
    obtain ⟨r₀, hr₀⟩ := mem_sensedVertices_iff.mp hv
    have hcoeff : Polynomial.lcoeff ℝ (e r₀ : ℕ) (poly v) = 0 := by
      simp [h0]
    dsimp only [poly] at hcoeff
    rw [map_sum, Finset.sum_eq_single r₀] at hcoeff
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hcoeff
      exact hr₀ hcoeff
    · intro r _ hr
      have hne : (e r₀ : ℕ) ≠ (e r : ℕ) := fun heq ↦ hr (e.injective (Fin.ext heq.symm))
      simp [Polynomial.lcoeff_apply, hne]
    · intro hr; exact absurd (Finset.mem_univ r₀) hr
  let S : Finset n := Finset.univ.filter fun v ↦ v ∈ sensedVertices C
  let Q : Polynomial ℝ := ∏ v ∈ S, poly v
  have hQ_ne : Q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv ↦ hpoly_ne v (Finset.mem_filter.mp hv).2
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Q.roots.toFinset
  have hQ_eval : Q.eval t ≠ 0 := by
    intro hev
    apply ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    exact hev
  have hprod_eval : (∏ v ∈ S, (poly v).eval t) ≠ 0 := by
    simpa [Q, Polynomial.eval_prod] using hQ_eval
  refine ⟨fun r ↦ t ^ (e r : ℕ), fun v ↦ ?_⟩
  constructor
  · intro hne
    by_contra hnot
    rw [mem_sensedVertices_iff] at hnot
    push Not at hnot
    exact hne (Finset.sum_eq_zero fun r _ ↦ by simp [hnot r])
  · intro hv
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have hev : Polynomial.evalRingHom t (poly v) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod_eval) v hvS
    dsimp only [poly] at hev
    rw [map_sum] at hev
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hev
    exact fun h0 ↦ hev (Eq.trans (Finset.sum_congr rfl fun r _ ↦ mul_comm _ _) h0)

private lemma isObservable_sharedMeasurementMatrix_of_singleRow
    {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
    {M : Matrix (m × n) (m × n) ℝ} {C_loc : m → Matrix p n ℝ}
    {w : m → p → ℝ} {H : Matrix m n ℝ}
    (hH : ∀ i v, H i v = ∑ r : p, w i r * C_loc i r v)
    (hobs : Matrix.IsObservable M
      (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0)) :
    Matrix.IsObservable M (sharedMeasurementMatrix C_loc) := by
  let D_H : Matrix (m × n) (m × n) ℝ :=
    Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs ⊢
  intro z hz
  refine hobs z fun k ↦ ?_
  let y : m × n → ℝ := (M ^ k) *ᵥ z
  have hshared : sharedMeasurementMatrix C_loc *ᵥ y = 0 := by
    simpa [y, Matrix.mulVec_mulVec] using hz k
  have hCi : ∀ i : m, C_loc i *ᵥ (fun v ↦ y (i, v)) = 0 := by
    intro i
    let y_i : n → ℝ := fun v ↦ y (i, v)
    have hblock : ((C_loc i)ᵀ * C_loc i) *ᵥ y_i = 0 := by
      ext v
      have h0 := congr_fun hshared (i, v)
      simp only [sharedMeasurementMatrix_def, Matrix.mulVec, dotProduct,
        blockDiag_apply, Fintype.sum_prod_type, Pi.zero_apply] at h0 ⊢
      rw [Finset.sum_eq_single i] at h0
      · simpa [y_i] using h0
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hCi_dot : (C_loc i *ᵥ y_i) ⬝ᵥ (C_loc i *ᵥ y_i) = 0 :=
      calc (C_loc i *ᵥ y_i) ⬝ᵥ (C_loc i *ᵥ y_i)
          = (y_i ᵥ* (C_loc i)ᵀ) ⬝ᵥ (C_loc i *ᵥ y_i) := by rw [Matrix.vecMul_transpose]
        _ = y_i ⬝ᵥ ((C_loc i)ᵀ *ᵥ (C_loc i *ᵥ y_i)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = y_i ⬝ᵥ (((C_loc i)ᵀ * C_loc i) *ᵥ y_i) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hblock, dotProduct_zero]
    exact funext fun r ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp
        hCi_dot r (Finset.mem_univ r))
  rw [← Matrix.mulVec_mulVec]
  change D_H *ᵥ y = 0
  ext ⟨i, u⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply]
  rw [Finset.sum_eq_single i]
  · simp only [D_H, Matrix.of_apply, ↓reduceIte]
    have hsum_v : ∑ v : n, H i v * y (i, v) = 0 :=
      calc ∑ v : n, H i v * y (i, v)
          = ∑ v : n, (∑ r : p, w i r * C_loc i r v) * y (i, v) :=
              Finset.sum_congr rfl fun v _ ↦ by rw [hH i v]
        _ = ∑ r : p, w i r * (C_loc i *ᵥ (fun v ↦ y (i, v))) r := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]; rfl
        _ = 0 := by simp [hCi i]
    calc ∑ v : n, H i u * H i v * y (i, v)
        = H i u * ∑ v : n, H i v * y (i, v) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
      _ = 0 := by rw [hsum_v, mul_zero]
  · intro j _ hji
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [D_H, Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Lemma 2 Generic Kronecker Observability (`\label{lem_sc}`, `link-rev3.tex:273-278`)**:
if the sensor network `𝒢` is strongly connected and structurally full-rank, the plant digraph `𝒜`
is reflexive, and every parent SCC of `𝒜` contains at least one state sensed by some `C_loc i`,
then there exist nonsingular real realizations `W` supported on `𝒢` and `A` supported on `𝒜` such
that `(W ⊗ₖ A, sharedMeasurementMatrix C_loc)` is genuinely Kalman observable. -/
theorem lemma_two_kronecker_generic_observable
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
    {𝒢 : Digraph m} {𝒜 : Digraph n} {C_loc : m → Matrix p n ℝ}
    (hG_sc : 𝒢.IsStronglyConnected) (hG_full : IsStructurallyFullRank 𝒢)
    (hA_refl : 𝒜.IsReflexive)
    (hparent : ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S →
      (S.carrier ∩ activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) Set.univ).Nonempty) :
    ∃ (W : Matrix m m ℝ) (A : Matrix n n ℝ),
      IsSupportedOnDigraph 𝒢 W ∧ W.det ≠ 0 ∧
        IsSupportedOnDigraph 𝒜 A ∧ A.det ≠ 0 ∧
        Matrix.IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
  classical
  choose w hw using fun i : m ↦ exists_rowWeights_nonzero_sensed (C_loc i)
  let H : Matrix m n ℝ := Matrix.of fun i v ↦ ∑ r : p, w i r * C_loc i r v
  have hH_sensed : sensedVertices H = activeMeasuredStates (fun i ↦ sensedVertices (C_loc i))
      Set.univ := by
    ext v
    simp only [mem_sensedVertices_iff, mem_activeMeasuredStates_iff, Set.mem_univ, true_and]
    exact exists_congr fun i ↦ (hw i v).trans mem_sensedVertices_iff
  have hreach : ∀ v : n, ∃ u ∈ sensedVertices H, Relation.ReflTransGen 𝒜.Adj v u := by
    intro v
    obtain ⟨S, hS, u₀, hu₀, hvu₀⟩ := exists_path_to_parentSCC 𝒜 v
    obtain ⟨u, huS, hu_act⟩ := hparent S hS
    rw [← hH_sensed] at hu_act
    exact ⟨u, hu_act, hvu₀.trans (Digraph.SCC.reflTransGen_of_mem_carrier hu₀ huS)⟩
  obtain ⟨W, A, hWsupp, hWdet, hAsupp, hAdet, hobs_H⟩ :=
    exists_kronecker_isObservable_of_isStronglyConnected hA_refl hreach hG_full hG_sc
  exact ⟨W, A, hWsupp, hWdet, hAsupp, hAdet,
    isObservable_sharedMeasurementMatrix_of_singleRow (fun _ _ ↦ rfl) hobs_H⟩

/-- **Lemma 2 Kronecker Structural Observability (`\label{lem_sc}`, `link-rev3.tex:273-278`)**:
under the hypotheses of `lemma_two_kronecker_generic_observable`, the Kronecker-product digraph
`𝒢.tensorProd 𝒜` paired with `sharedMeasurementMatrix C_loc` is structurally observable. -/
theorem lemma_two_kronecker_structurallyObservable
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
    {𝒢 : Digraph m} {𝒜 : Digraph n} {C_loc : m → Matrix p n ℝ}
    (hG_sc : 𝒢.IsStronglyConnected) (hG_full : IsStructurallyFullRank 𝒢)
    (hA_refl : 𝒜.IsReflexive)
    (hparent : ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S →
      (S.carrier ∩ activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) Set.univ).Nonempty) :
    IsStructurallyObservable (𝒢.tensorProd 𝒜) (sharedMeasurementMatrix C_loc) :=
  let ⟨W, A, hWsupp, _, hAsupp, _, hobs⟩ :=
    lemma_two_kronecker_generic_observable hG_sc hG_full hA_refl hparent
  isStructurallyObservable_iff.mpr ⟨W ⊗ₖ A, isSupportedOnDigraph_kronecker hWsupp hAsupp, hobs⟩

end LemmaTwoGenericObservability

/-! ### Necessity Criteria and Concrete Witness -/

section KroneckerNecessityAndWitness

private lemma not_isObservable_kronecker_blockDiag_of_sink_scc
    {m n R : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n]
    [CommRing R] [Nontrivial R] {G : Digraph n} {W : Matrix m m R} {A : Matrix n n R}
    {B : m → Matrix n n R} (hA : IsSupportedOnDigraph G A) {C : G.SCC} (hC : C.IsSink)
    (hB_zero : ∀ i u v, v ∈ C.carrier → B i u v = 0) :
    ¬ Matrix.IsObservable (W ⊗ₖ A) (blockDiag B) := fun hobs ↦ by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  obtain ⟨i₀⟩ := ‹Nonempty m›; obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
  let z : m × n → R := Pi.single (i₀, v₀) 1
  have hinv : ∀ k : ℕ, ∀ q : m × n, q.2 ∉ C.carrier → (((W ⊗ₖ A) ^ k) *ᵥ z) q = 0 := by
    intro k; induction k with
    | zero =>
      intro q hq; simp only [pow_zero, Matrix.one_mulVec, z]
      exact Pi.single_eq_of_ne (fun h ↦ hq (by rw [h]; exact hv₀)) 1
    | succ k ih =>
      intro ⟨i₁, u⟩ hu; rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ q : m × n, (W ⊗ₖ A) (i₁, u) q * (((W ⊗ₖ A) ^ k) *ᵥ z) q = 0
      refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
      by_cases hv : v ∈ C.carrier
      · have hA0 : A u v = 0 := by
          by_contra hne
          exact hu (hC.mem_carrier_of_adj hv (isSupportedOnDigraph_iff.mp hA u v hne))
        simp [Matrix.kroneckerMap_apply, hA0]
      · rw [ih (i₂, v) hv, mul_zero]
  have hzero : ∀ k : ℕ, (blockDiag B * (W ⊗ₖ A) ^ k) *ᵥ z = 0 := fun k ↦ by
    ext ⟨i₁, u⟩; rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    change ∑ q : m × n, blockDiag B (i₁, u) q * (((W ⊗ₖ A) ^ k) *ᵥ z) q = 0
    refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
    by_cases hv : v ∈ C.carrier
    · rw [blockDiag_apply]; simp [hB_zero i₁ u v hv]
    · rw [hinv k (i₂, v) hv, mul_zero]
  have h10 := congr_fun (hobs z hzero) (i₀, v₀)
  simp only [z, Pi.single_eq_same, Pi.zero_apply] at h10; exact one_ne_zero h10

private lemma not_isObservable_kronecker_blockDiag_of_unreach_sink_scc
    {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] [Nontrivial R] {G_N : Digraph m} {G : Digraph n}
    {W : Matrix m m R} {A : Matrix n n R} {B : m → Matrix n n R}
    (hW : IsSupportedOnDigraph G_N W) (hA : IsSupportedOnDigraph G A)
    {C : G.SCC} (hC : C.IsSink) (j₀ : m)
    (hunreach : ∀ i u v, v ∈ C.carrier → ReflTransGen G_N.Adj j₀ i → B i u v = 0) :
    ¬ Matrix.IsObservable (W ⊗ₖ A) (blockDiag B) := fun hobs ↦ by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs
  obtain ⟨v₀, hv₀⟩ := C.carrier_nonempty
  let z : m × n → R := Pi.single (j₀, v₀) 1
  have hinv : ∀ k : ℕ, ∀ q : m × n,
      (¬ Relation.ReflTransGen G_N.Adj j₀ q.1 ∨ q.2 ∉ C.carrier) →
        (((W ⊗ₖ A) ^ k) *ᵥ z) q = 0 := by
    intro k; induction k with
    | zero =>
      intro q hq; simp only [pow_zero, Matrix.one_mulVec, z]
      refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
      rw [h] at hq; exact hq.elim (fun h1 ↦ h1 .refl) (fun h2 ↦ h2 hv₀)
    | succ k ih =>
      intro ⟨i₁, u⟩ hu; rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ q : m × n, (W ⊗ₖ A) (i₁, u) q * (((W ⊗ₖ A) ^ k) *ᵥ z) q = 0
      refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
      by_cases hreach : Relation.ReflTransGen G_N.Adj j₀ i₂ ∧ v ∈ C.carrier
      · rcases hu with hi₁ | huC
        · have hW0 : W i₁ i₂ = 0 := by
            by_contra hne
            exact hi₁ (hreach.1.tail (isSupportedOnDigraph_iff.mp hW i₁ i₂ hne))
          simp [Matrix.kroneckerMap_apply, hW0]
        · have hA0 : A u v = 0 := by
            by_contra hne
            exact huC (hC.mem_carrier_of_adj hreach.2 (isSupportedOnDigraph_iff.mp hA u v hne))
          simp [Matrix.kroneckerMap_apply, hA0]
      · rw [ih (i₂, v) (not_and_or.mp hreach), mul_zero]
  have hzero : ∀ k : ℕ, (blockDiag B * (W ⊗ₖ A) ^ k) *ᵥ z = 0 := fun k ↦ by
    ext ⟨i₁, u⟩; rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    change ∑ q : m × n, blockDiag B (i₁, u) q * (((W ⊗ₖ A) ^ k) *ᵥ z) q = 0
    refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
    by_cases hreach : Relation.ReflTransGen G_N.Adj j₀ i₂ ∧ v ∈ C.carrier
    · by_cases heq : i₁ = i₂
      · subst heq; rw [blockDiag_apply]; simp [hunreach i₁ u v hreach.2 hreach.1]
      · rw [blockDiag_apply]; simp [heq]
    · rw [hinv k (i₂, v) (not_and_or.mp hreach), mul_zero]
  have h10 := congr_fun (hobs z hzero) (j₀, v₀)
  simp only [z, Pi.single_eq_same, Pi.zero_apply] at h10; exact one_ne_zero h10

/-- Necessity for Kronecker-product observability: if a sink strongly connected component `C` of
`G` contains no sensed vertex of `H` and `m` is nonempty, then `(W ⊗ₖ A, D_H)` is not observable
for any `W` and any `A` supported on `G`. -/
theorem not_isObservable_kronecker_of_sink_scc_unreach
    {m n R : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n]
    [CommRing R] [Nontrivial R] {G : Digraph n} {H : Matrix m n R} {W : Matrix m m R}
    {A : Matrix n n R} (hA : IsSupportedOnDigraph G A) {C : G.SCC} (hC : C.IsSink)
    (hunsensed : Disjoint C.carrier (sensedVertices H)) :
    ¬ Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := by
  let B : m → Matrix n n R := fun i ↦ Matrix.of fun u v ↦ H i u * H i v
  have heq :
      (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) =
        blockDiag B := by
    ext ⟨i₁, u⟩ ⟨i₂, v⟩
    rw [blockDiag_apply]; simp [B]
  rw [heq]
  refine not_isObservable_kronecker_blockDiag_of_sink_scc hA hC fun i u v hv ↦ ?_
  have hHv : H i v = 0 := by
    by_contra hne; exact Set.disjoint_left.mp hunsensed hv (mem_sensedVertices_iff.mpr ⟨i, hne⟩)
  simp [B, hHv]

/-- Joint network-plant necessity for Kronecker-product observability: if `C` is a sink strongly
connected component of `G` and `j₀ : m` cannot reach in `G_N` any sensor `i` observing a vertex
of `C`, then `(W ⊗ₖ A, D_H)` is not observable for any `W` supported on `G_N` and `A` supported on
`G`. -/
theorem not_isObservable_kronecker_of_unreach_sink_scc
    {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [CommRing R] [Nontrivial R] {G_N : Digraph m} {G : Digraph n} {H : Matrix m n R}
    {W : Matrix m m R} {A : Matrix n n R}
    (hW : IsSupportedOnDigraph G_N W) (hA : IsSupportedOnDigraph G A)
    {C : G.SCC} (hC : C.IsSink) (j₀ : m)
    (hunreach : ∀ i u, u ∈ C.carrier → H i u ≠ 0 → ¬ Relation.ReflTransGen G_N.Adj j₀ i) :
    ¬ Matrix.IsObservable (W ⊗ₖ A)
        (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) := by
  let B : m → Matrix n n R := fun i ↦ Matrix.of fun u v ↦ H i u * H i v
  have heq :
      (Matrix.of fun (i₁, u) (i₂, v) ↦ if i₁ = i₂ then H i₁ u * H i₁ v else 0) =
        blockDiag B := by
    ext ⟨i₁, u⟩ ⟨i₂, v⟩
    rw [blockDiag_apply]; simp [B]
  rw [heq]
  refine not_isObservable_kronecker_blockDiag_of_unreach_sink_scc hW hA hC j₀
    fun i u v hv hpath ↦ ?_
  have hHv : H i v = 0 := by
    by_contra hne; exact hunreach i v hv hne hpath
  simp [B, hHv]

/-- Sink-SCC necessity for `sharedMeasurementMatrix C_loc`: if a sink SCC `C` of `G` contains no
vertex sensed by any `C_loc i` and `m` is nonempty, then `(W ⊗ₖ A, sharedMeasurementMatrix C_loc)`
is not observable for any `W` and any `A` supported on `G`. -/
theorem not_isObservable_kronecker_shared_of_sink_scc_unreach
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Fintype p]
    {G : Digraph n} {C_loc : m → Matrix p n ℝ} {W : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hA : IsSupportedOnDigraph G A) {C : G.SCC} (hC : C.IsSink)
    (hunsensed : Disjoint C.carrier (activeMeasuredStates (fun i ↦ sensedVertices (C_loc i))
      Set.univ)) :
    ¬ Matrix.IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
  rw [sharedMeasurementMatrix_def]
  refine not_isObservable_kronecker_blockDiag_of_sink_scc hA hC fun i u v hv ↦ ?_
  have hCv : ∀ r : p, C_loc i r v = 0 := by
    intro r
    by_contra hne
    exact Set.disjoint_left.mp hunsensed hv
      ((mem_activeMeasuredStates_iff _ _ _).mpr
        ⟨i, Set.mem_univ i, mem_sensedVertices_iff.mpr ⟨r, hne⟩⟩)
  simp [Matrix.mul_apply, hCv]

/-- Joint network-plant necessity for `sharedMeasurementMatrix C_loc`: if `C` is a sink SCC of `G`
and sensor `j₀` cannot reach in `G_N` any sensor `i` observing a vertex of `C`, then
`(W ⊗ₖ A, sharedMeasurementMatrix C_loc)` is not observable for any `W` supported on `G_N` and `A`
supported on `G`. -/
theorem not_isObservable_kronecker_shared_of_unreach_sink_scc
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p]
    {G_N : Digraph m} {G : Digraph n} {C_loc : m → Matrix p n ℝ}
    {W : Matrix m m ℝ} {A : Matrix n n ℝ}
    (hW : IsSupportedOnDigraph G_N W) (hA : IsSupportedOnDigraph G A)
    {C : G.SCC} (hC : C.IsSink) (j₀ : m)
    (hunreach : ∀ i u, u ∈ C.carrier → u ∈ sensedVertices (C_loc i) →
      ¬ Relation.ReflTransGen G_N.Adj j₀ i) :
    ¬ Matrix.IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
  rw [sharedMeasurementMatrix_def]
  refine not_isObservable_kronecker_blockDiag_of_unreach_sink_scc hW hA hC j₀
    fun i u v hv hpath ↦ ?_
  have hCv : ∀ r : p, C_loc i r v = 0 := by
    intro r
    by_contra hne
    exact hunreach i v hv (mem_sensedVertices_iff.mpr ⟨r, hne⟩) hpath
  simp [Matrix.mul_apply, hCv]

/-- Algebraic necessity of global observability: if a row-stochastic consensus matrix `W` on a
nonempty sensor set `m` makes `(W ⊗ₖ A, sharedMeasurementMatrix C_loc)` Kalman observable, then the
centralized system `(A, concatOutputMatrix C_loc)` is Kalman observable. -/
theorem isObservable_concatOutputMatrix_of_isObservable_kronecker
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Fintype p]
    {W : Matrix m m ℝ} (hW : W ∈ rowStochastic ℝ m) (A : Matrix n n ℝ)
    (C_loc : m → Matrix p n ℝ)
    (hobs : Matrix.IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc)) :
    Matrix.IsObservable A (concatOutputMatrix C_loc) := by
  rw [Matrix.isObservable_iff_forall_eq_zero] at hobs ⊢
  intro x hx
  let z : m × n → ℝ := Function.uncurry fun _ ↦ x
  have hpow : ∀ k : ℕ, ((W ⊗ₖ A) ^ k) *ᵥ z = Function.uncurry fun _ ↦ (A ^ k) *ᵥ x := by
    intro k
    induction k with
    | zero => simp [z]
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, kronecker_mulVec_stackVec]
      congr 1
      funext i
      rw [sum_smul_of_mem_rowStochastic hW i, Matrix.mulVec_mulVec, ← pow_succ']
  have hCi : ∀ (k : ℕ) (i : m), C_loc i *ᵥ ((A ^ k) *ᵥ x) = 0 := by
    intro k i
    ext r
    have hkr := congr_fun (hx k) (i, r)
    rw [← Matrix.mulVec_mulVec] at hkr
    simpa [Matrix.mulVec, dotProduct] using hkr
  have hz : z = 0 := hobs z fun k ↦ by
    rw [← Matrix.mulVec_mulVec, hpow k, sharedMeasurementMatrix_def, blockDiag_mulVec_uncurry]
    ext ⟨i, v⟩
    rw [Function.uncurry_apply_pair, Pi.zero_apply, ← Matrix.mulVec_mulVec, hCi k i,
      Matrix.mulVec_zero, Pi.zero_apply]
  obtain ⟨i₀⟩ := ‹Nonempty m›
  ext v
  exact congr_fun hz (i₀, v)

/-- Structural necessity of global observability: if the plant digraph `𝒜` is structurally
full-rank and `(𝒢.tensorProd 𝒜, sharedMeasurementMatrix C_loc)` is structurally observable on a
nonempty sensor set `m`, then `(𝒜, concatOutputMatrix C_loc)` is structurally observable. -/
theorem isStructurallyObservable_concatOutputMatrix_of_isStructurallyObservable_tensorProd
    [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Fintype p]
    {𝒢 : Digraph m} {𝒜 : Digraph n} (hA_full : IsStructurallyFullRank 𝒜)
    (C_loc : m → Matrix p n ℝ)
    (hobs : IsStructurallyObservable (𝒢.tensorProd 𝒜) (sharedMeasurementMatrix C_loc)) :
    IsStructurallyObservable 𝒜 (concatOutputMatrix C_loc) := by
  rw [← lemma_one_part_i hA_full (concatOutputMatrix C_loc)]
  intro S hS
  by_contra hnot
  obtain ⟨M, hMsupp, hMobs⟩ := isStructurallyObservable_iff.mp hobs
  rw [Matrix.isObservable_iff_forall_eq_zero] at hMobs
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨v₀, hv₀⟩ := S.carrier_nonempty
  let z : m × n → ℝ := Pi.single (i₀, v₀) 1
  have hS_sink : S.IsSink := isParentSCC_iff_isSink.mp hS
  have hinv : ∀ k : ℕ, ∀ q : m × n, q.2 ∉ S.carrier → ((M ^ k) *ᵥ z) q = 0 := by
    intro k
    induction k with
    | zero =>
      intro q hq
      simp only [pow_zero, Matrix.one_mulVec, z]
      exact Pi.single_eq_of_ne (fun h ↦ hq (by rw [h]; exact hv₀)) 1
    | succ k ih =>
      intro ⟨i₁, u⟩ hu
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      change ∑ q : m × n, M (i₁, u) q * ((M ^ k) *ᵥ z) q = 0
      refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
      by_cases hv : v ∈ S.carrier
      · have hM0 : M (i₁, u) (i₂, v) = 0 := by
          by_contra hne
          have hadj : 𝒜.Adj v u :=
            ((Digraph.tensorProd_adj 𝒢 𝒜 (i₂, v) (i₁, u)).mp
              (isSupportedOnDigraph_iff.mp hMsupp (i₁, u) (i₂, v) hne)).2
          exact hu (hS_sink.mem_carrier_of_adj hv hadj)
        rw [hM0, zero_mul]
      · rw [ih (i₂, v) hv, mul_zero]
  have hzero : ∀ k : ℕ, (sharedMeasurementMatrix C_loc * M ^ k) *ᵥ z = 0 := fun k ↦ by
    ext ⟨i₁, u⟩
    rw [← Matrix.mulVec_mulVec, Pi.zero_apply]
    change ∑ q : m × n, sharedMeasurementMatrix C_loc (i₁, u) q * ((M ^ k) *ᵥ z) q = 0
    refine Finset.sum_eq_zero fun ⟨i₂, v⟩ _ ↦ ?_
    by_cases hv : v ∈ S.carrier
    · have hCv : ∀ r : p, C_loc i₁ r v = 0 := by
        intro r
        by_contra hne
        exact hnot ⟨v, hv, mem_sensedVertices_iff.mpr ⟨(i₁, r), by simpa using hne⟩⟩
      rw [sharedMeasurementMatrix_def, blockDiag_apply]
      split_ifs with hi
      · simp [Matrix.mul_apply, hCv]
      · rw [zero_mul]
    · rw [hinv k (i₂, v) hv, mul_zero]
  have h10 := congr_fun (hMobs z hzero) (i₀, v₀)
  simp only [z, Pi.single_eq_same, Pi.zero_apply] at h10
  exact one_ne_zero h10

/-- Concrete witness for Lemma 2: on the non-reflexive directed `2`-cycle `𝒢`
and reflexive `2`-vertex plant `𝒜` (`0 → 1` with self-loops) observed only at state `1` by sensor
`0` (`C_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ`), all hypotheses of
`lemma_two_kronecker_generic_observable` hold and yield nonsingular supported realizations `(W, A)`
making `(W ⊗ₖ A, sharedMeasurementMatrix C_loc)` genuinely Kalman observable. -/
theorem exists_kronecker_observable_fin_two :
    ∃ (𝒢 𝒜 : Digraph (Fin 2)) (C_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (W A : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ 𝒢.IsReflexive ∧ 𝒢.IsStronglyConnected ∧ IsStructurallyFullRank 𝒢 ∧
      𝒜.IsReflexive ∧ IsSupportedOnDigraph 𝒢 W ∧ W.det ≠ 0 ∧
      IsSupportedOnDigraph 𝒜 A ∧ A.det ≠ 0 ∧
      Matrix.IsObservable (W ⊗ₖ A) (sharedMeasurementMatrix C_loc) := by
  let 𝒢 : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let 𝒜 : Digraph (Fin 2) := ⟨fun u v ↦ u ≤ v⟩
  let C_loc : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦
    Matrix.of fun r v ↦ if i = 0 ∧ r = 0 ∧ v = 1 then 1 else 0
  have hnotreflG : ¬ 𝒢.IsReflexive := fun h ↦ h.adj_self 0 rfl
  have hscG : 𝒢.IsStronglyConnected := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (by decide : 𝒢.Adj 0 1)
    · exact .single (by decide : 𝒢.Adj 1 0)
    · exact .refl
  have hrankG : IsStructurallyFullRank 𝒢 :=
    isStructurallyFullRank_iff.mpr ⟨Equiv.swap 0 1, fun i ↦ by fin_cases i <;> decide⟩
  have hreflA : 𝒜.IsReflexive := fun _ ↦ le_rfl
  have hparent : ∀ S : 𝒜.SCC, IsParentSCC 𝒜 S →
      (S.carrier ∩ activeMeasuredStates (fun i ↦ sensedVertices (C_loc i)) Set.univ).Nonempty := by
    intro S hS
    obtain ⟨u, hu⟩ := S.carrier_nonempty
    have h1 : (1 : Fin 2) ∈ S.carrier :=
      (isParentSCC_iff_isSink.mp hS).mem_carrier_of_reflTransGen hu
        (by fin_cases u; exacts [.single (by decide : 𝒜.Adj 0 1), .refl])
    refine ⟨1, h1, (mem_activeMeasuredStates_iff _ _ _).mpr
      ⟨0, Set.mem_univ 0, mem_sensedVertices_iff.mpr ⟨0, by simp [C_loc]⟩⟩⟩
  obtain ⟨W, A, hWsupp, hWdet, hAsupp, hAdet, hobs⟩ :=
    lemma_two_kronecker_generic_observable hscG hrankG hreflA hparent
  exact ⟨𝒢, 𝒜, C_loc, W, A, hnotreflG, hscG, hrankG, hreflA, hWsupp, hWdet, hAsupp, hAdet, hobs⟩

end KroneckerNecessityAndWitness

end Papers.arxiv_2505_01757
