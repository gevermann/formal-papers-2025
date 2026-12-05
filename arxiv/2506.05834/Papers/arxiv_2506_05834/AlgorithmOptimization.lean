module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Preto, Marcelo Finger, "Regional,
   Lattice and Logical Representations of Neural Networks", arXiv:2506.05834,
   https://arxiv.org/abs/2506.05834, DOI: https://doi.org/10.4204/EPTCS.421.4. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2506_05834.NeuralNetwork

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Execution-Time Optimizations for Regional Neural Network Translation (`nn2pwlOpt`)

This module formalizes concrete regional geometry on the benchmark network `E`, the two execution-
time pruning methods for the regional translation algorithm `\textsc{nn2pwl}` (polyhedron
nonemptiness conditioning and unit-cube linear-programming sign-interval pruning), correctness of
the combined optimized translation `nn2pwlOpt`, boundary-hyperplane pruning witnesses, and end-to-
end regional, lattice, and logical synthesis from Preto and Finger, *Regional, Lattice and Logical
Representations of Neural Networks* (`arXiv:2506.05834v1`), under standard Lean axioms.

## Main declarations

- `exampleConfigEx2`, `exampleInputE_mem_configPolyhedron_ex2`, `configPair_ex2_le_eq_empty`,
  `configPair_ex2_ge_eq_singleton_zero`, `cubeInterior_configPair_ex2_between_nonempty`,
  `exampleConfigEx3`, `configPolyhedron_ex3_eq_empty`: concrete hidden and output region geometry of
  `exampleNetworkE`.
- `nn2pwlNonemptyRec`, `nn2pwlNonempty`, `nn2pwlNonempty_eq_filter`,
  `nn2pwlNonempty_isPreClosedRegionalSetFor`: nonemptiness-conditioned regional translation and its
  exact characterization as filtering `nn2pwl` to nonempty polyhedra.
- `cubeAffineMin`, `cubeAffineMax`, `isLeast_image_unitCube_cubeAffineMin`,
  `isGreatest_image_unitCube_cubeAffineMax`, `exists_mem_unitCube_eq_zero_iff`,
  `exists_mem_interior_unitCube_eq_zero_iff`, `activeSignSet`, `layerActiveSigns`,
  `singleSignIndices`, `card_layerActiveSigns`: closed-form optima $m, M$ on $[0, 1]^n$, hyperplane
  sign criteria on $[0, 1]^n$ and $(0, 1)^n$, active sign sets $\mathbf{I}_j, \mathbf{I}$, and the
  $2^{|L_i| - |J|}$ loop-iteration count.
- `nn2pwlOptRec`, `nn2pwlOpt`, `nn2pwlOpt_subset_nn2pwl`, `mem_nn2pwlOpt_of_cubeInterior_nonempty`,
  `nn2pwlOpt_iUnion_eq_unitCube`, `nn2pwlOpt_isPreClosedRegionalSetFor`, `nn2pwlOpt_correct`:
  combined optimized regional translation, retention of nonempty-interior regions, and regional /
  McNaughton correctness.
- `boundaryHyperplaneExample`, `boundaryPrunedNetwork`,
  `nn2pwlOpt_ssubset_nn2pwlNonempty_boundaryPrunedNetwork`,
  `exists_isClosedRegionalFor_reluTIdNetwork`, `exampleNetworkE_full_pipeline`: boundary hyperplane
  $x_0 + x_1 - 2$ on $[0, 1]^2$, boundary-singleton pruning witness, and end-to-end verification of
  `exampleNetworkE` across regional, lattice, and `\text{\L}_\infty\text{-MODSAT}` formats.

## Source correspondence

All anchors refer to `latlognn.tex` (`arXiv:2506.05834v1`):
- Section 3, Figure 4 (`\label{fig:comp-inner-node}`, lines 340–396)
  and Example 2 (`\label{ex:example-region}`, lines 400–402): `exampleConfigEx2`,
  `exampleInputE_mem_configPolyhedron_ex2`, `exampleNetworkE_compAffine_ex2_apply`,
  `configPair_ex2_le_eq_empty`, `configPair_ex2_ge_eq_singleton_zero`,
  `cubeInterior_configPair_ex2_ge_eq_empty`, `exampleInputE_mem_configPair_ex2_between`,
  `configPair_ex2_between_piece_apply`, and `cubeInterior_configPair_ex2_between_nonempty`.
- Section 3.1, Example 3 (lines 514–516): `exampleConfigEx3`, `configPolyhedron_ex3_eq_empty`, and
  `configPair_ex3_eq_empty`.
- Section 3.1, Method 1 (lines 518–526): `nn2pwlNonemptyRec`, `nn2pwlNonempty`,
  `mem_nn2pwlNonempty_iff`, `nn2pwlNonempty_eq_filter`, and
  `nn2pwlNonempty_isPreClosedRegionalSetFor`.
- Section 3.1, Method 2 (lines 528–547): `cubeAffineMin`, `cubeAffineMax`,
  `isLeast_image_unitCube_cubeAffineMin`, `isGreatest_image_unitCube_cubeAffineMax`,
  `exists_mem_unitCube_eq_zero_iff`, `forall_mem_unitCube_nonpos_iff`,
  `forall_mem_unitCube_nonneg_iff`, `exists_mem_interior_unitCube_eq_zero_iff`, `activeSignSet`,
  `exists_mem_activeSignSet_nonneg_signConstraint`, `layerActiveSigns`, `singleSignIndices`,
  `card_layerActiveSigns`, and `boundaryHyperplaneExample`.
- Section 3.1, Theorem 5 (lines 548–553) and synthesis with Sections 2–3: `nn2pwlOptRec`,
  `nn2pwlOpt`, `nn2pwlOpt_subset_nn2pwl`, `nonempty_of_mem_nn2pwlOpt`,
  `mem_nn2pwlOpt_of_cubeInterior_nonempty`, `nn2pwlOpt_iUnion_eq_unitCube`,
  `nn2pwlOpt_isPreClosedRegionalSetFor`, `nn2pwlOpt_correct`, `boundaryPrunedNetwork`,
  `exists_isClosedRegionalFor_reluTIdNetwork`, and `exampleNetworkE_full_pipeline`.

## Formalization Notes

Four minor boundary/prose discrepancies in Section 3 and Section 3.1 of `arXiv:2506.05834v1` are
handled explicitly:
1. In Example 2 (`\label{ex:example-region}`, line 402), the concluding sentence remarks that
   associating `≶` to $n_1^\Lambda$ is the only case where region $\Omega$ is nonempty. Under the
   closed inequalities $\frac{4}{3}x_1 - x_2 \le 0$, $x_1 - x_2 + \frac{1}{2} \ge 0$, and
   $x_1 - x_2 + 1 \ge 1$ on $[0, 1]^2$, associating `≥` yields the boundary singleton
   $\Omega_{\ge} = \{(0, 0)\}$ (`configPair_ex2_ge_eq_singleton_zero`), which has empty interior
   (`cubeInterior_configPair_ex2_ge_eq_empty`); thus `≶` is the unique output symbol producing a
   region with nonempty interior (`cubeInterior_configPair_ex2_between_nonempty`).
2. In Example 3 (line 515), $\frac{4}{3}x_1 - x - 2 \ge 0$ is a typographical slip for the first
   hidden node inequality $\frac{4}{3}x_1 - x_2 \ge 0$ ($f_1^1(\mathbf{x}) \ge 0$), which together
   with $x_1 - x_2 + \frac{1}{2} \le 0$ on $[0, 1]^2$ defines the empty set
   (`configPolyhedron_ex3_eq_empty`). Similarly, line 530 writes $i \in \{1, \ldots, \Lambda\}$ for
   the ReLU hidden-layer loop of Algorithm 2 (line 2), where $i \in \{1, \ldots, \Lambda - 1\}$ as
   stated in line 528; and at hidden layer $i \ge 2$ the hyperplane added in Algorithm 2 (line 3) is
   $(f_j^i \circ f)(\mathbf{x}) = 0$ on $[0, 1]^{|L_0|}$.
3. In line 528, the hyperplane $x_1 + x_2 - 2 = 0$ does not intersect the *interior* $(0, 1)^2$ of
   $[0, 1]^2$, though its half-space $x_1 + x_2 - 2 \ge 0$ intersects $[0, 1]^2$ at the boundary
   vertex $\{(1, 1)\}$ (`unitCube_inter_boundaryHyperplaneExample_nonneg_eq`) with empty interior.
   Correspondingly, in line 546, $m \le 0 \le M$ characterizes intersecting the closed cube
   $[0, 1]^{|L_0|}$ (`exists_mem_unitCube_eq_zero_iff`), whereas for nonzero affine maps
   intersecting the open interior $(0, 1)^{|L_0|}$ corresponds to strict inequalities $m < 0 < M$
   (`exists_mem_interior_unitCube_eq_zero_iff`).
4. In line 548, combining Method 1 and Method 2 (`nn2pwlOpt`) retains every region of `nn2pwl` with
   nonempty interior (`mem_nn2pwlOpt_of_cubeInterior_nonempty`), but can omit measure-zero boundary
   regions such as $\{(1, 1)\}$ when $x_1 + x_2 - 2 \le 0$ already covers $[0, 1]^2$, as witnessed
   by `boundaryPrunedNetwork` (`nn2pwlOpt_ssubset_nn2pwlNonempty_boundaryPrunedNetwork`). Theorem 5
   (lines 550–552) nevertheless holds in full (`nn2pwlOpt_isPreClosedRegionalSetFor` and
   `nn2pwlOpt_correct`, with `IsRationalNetwork` for rational McNaughton conclusions as in
   Theorem 3).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2506_05834

/-! ### Part 1: Interior Helpers and Concrete Region Geometry on `exampleNetworkE` -/

/-- Composing any $n$-ary affine piece `g` with coordinate projections `projAffine n` recovers `g`.
-/
@[simp, grind =] theorem compAffineTuple_projAffine {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    compAffineTuple g (projAffine n) = g := by ext x; rfl

private lemma cubeInterior_eq_empty_iff_interior_eq_empty {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : Ω ⊆ McNaughton.unitCube n) : cubeInterior Ω = ∅ ↔ interior Ω = ∅ := by
  simp only [← Set.bot_eq_empty, ← disjoint_self]
  exact disjoint_cubeInterior_iff_disjoint_interior hΩ hΩ
private lemma cubeInterior_nonempty_iff_interior_nonempty {n : ℕ} {Ω : Set (Fin n → ℝ)}
    (hΩ : Ω ⊆ McNaughton.unitCube n) : (cubeInterior Ω).Nonempty ↔ (interior Ω).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  exact cubeInterior_eq_empty_iff_interior_eq_empty hΩ
private lemma interior_singleton_eq_empty {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    interior ({a} : Set (Fin n → ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  obtain rfl : x = a := Set.mem_singleton_iff.mp (interior_subset hx)
  rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx) with ⟨ε, hε, hball⟩
  let y : Fin n → ℝ := fun r ↦ x r + ε / 2
  have hy : y ∈ Metric.ball x ε := (Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr fun r ↦ by
    simp only [y, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]; linarith
  have hi₀ := congrFun (Set.mem_singleton_iff.mp (interior_subset (hball hy))) ⟨0, hn⟩
  simp only [y] at hi₀; linarith
private lemma cubeInterior_singleton_eq_empty {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : a ∈ McNaughton.unitCube n) : cubeInterior ({a} : Set (Fin n → ℝ)) = ∅ :=
  (cubeInterior_eq_empty_iff_interior_eq_empty (Set.singleton_subset_iff.mpr ha)).mpr
    (interior_singleton_eq_empty hn a)

/-- Hidden sign configuration for `exampleNetworkE` associating `.le` ($\le$) to the first hidden
neuron $n_1^1$ and `.ge` ($\ge$) to the second hidden neuron $n_2^1$. -/
def exampleConfigEx2 : HiddenConfig 1 ![2, 2, 1] := fun _ j ↦ if j.val = 0 then .le else .ge
/-- Definitional unfolding of `exampleConfigEx2`. -/
theorem exampleConfigEx2_def :
    exampleConfigEx2 = fun (_ : Fin 1) j ↦ if j.val = 0 then SignRel.le else .ge := rfl
/-- Evaluation of `exampleConfigEx2` at neuron `0` yields `.le`. -/
theorem exampleConfigEx2_zero : exampleConfigEx2 0 0 = .le := rfl
/-- Evaluation of `exampleConfigEx2` at neuron `1` yields `.ge`. -/
theorem exampleConfigEx2_one : exampleConfigEx2 0 1 = .ge := rfl

/-- Explicit inequality characterization of the hidden-layer polyhedron
`configPolyhedron exampleNetworkE exampleConfigEx2 (Fin.last 1)` on `[0, 1]^2`. -/
theorem mem_configPolyhedron_ex2_iff (x : Fin 2 → ℝ) :
    x ∈ configPolyhedron exampleNetworkE exampleConfigEx2 (Fin.last 1) ↔
      x ∈ McNaughton.unitCube 2 ∧
        (4 / 3 : ℝ) * x 0 - x 1 ≤ 0 ∧ 0 ≤ x 0 - x 1 + 1 / 2 := by
  let x' : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ := x
  change x' ∈ (CubePolyhedron.unitCube ((![2, 2, 1] : Fin 3 → ℕ) 0)).extend
    (hiddenStepConstraints exampleNetworkE 0 (exampleConfigEx2 0)
      (projAffine ((![2, 2, 1] : Fin 3 → ℕ) 0))) ↔ _
  rw [CubePolyhedron.mem_extend_iff, CubePolyhedron.mem_unitCube_iff]
  change (x ∈ McNaughton.unitCube 2 ∧ _) ↔ _
  refine and_congr_right' ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ c hc ↦ ?_⟩
  · have h0 := h _ (mem_hiddenStepConstraints_iff.mpr ⟨0, rfl⟩)
    have h1 := h _ (mem_hiddenStepConstraints_iff.mpr ⟨1, rfl⟩)
    change 0 ≤ -(exampleNetworkE.nodeAffine 0 0 x) at h0
    change 0 ≤ exampleNetworkE.nodeAffine 0 1 x at h1
    rw [exampleNetworkE_nodeAffine_zero_zero] at h0
    rw [exampleNetworkE_nodeAffine_zero_one] at h1
    exact ⟨by linarith, h1⟩
  · rcases mem_hiddenStepConstraints_iff.mp hc with ⟨j, rfl⟩
    fin_cases j
    · change 0 ≤ -(exampleNetworkE.nodeAffine 0 0 x)
      rw [exampleNetworkE_nodeAffine_zero_zero]; linarith
    · change 0 ≤ exampleNetworkE.nodeAffine 0 1 x
      rw [exampleNetworkE_nodeAffine_zero_one]; exact h1
/-- Benchmark input `exampleInputE = (1 / 8, 1 / 2)` belongs to the hidden-layer polyhedron of
`exampleNetworkE` under `exampleConfigEx2`. -/
theorem exampleInputE_mem_configPolyhedron_ex2 :
    exampleInputE ∈ configPolyhedron exampleNetworkE exampleConfigEx2 (Fin.last 1) := by
  rw [mem_configPolyhedron_ex2_iff, exampleInputE_def]
  refine ⟨fun i ↦ ?_, by norm_num, by norm_num⟩
  fin_cases i <;> simp <;> norm_num
/-- Under `exampleConfigEx2`, composing the output node affine map $f_1^2$ of `exampleNetworkE` with
the hidden-layer affine tuple `configAffine` evaluates at `x : Fin 2 → ℝ` to `x 0 - x 1 + 1`. -/
theorem exampleNetworkE_compAffine_ex2_apply (x : Fin 2 → ℝ) :
    compAffineTuple (exampleNetworkE.nodeAffine (Fin.last 1) 0)
      (configAffine exampleNetworkE exampleConfigEx2 (Fin.last 1)) x =
      x 0 - x 1 + 1 := by
  refine (exampleNetworkE_nodeAffine_one_zero _).trans ?_
  change 0 + exampleNetworkE.nodeAffine 0 1 x + 1 / 2 = _
  rw [exampleNetworkE_nodeAffine_zero_one]; ring
/-- Completing `exampleConfigEx2` with output symbol `.le` ($x_0 - x_1 + 1 \le 0$) yields the empty
region in `exampleNetworkE`. -/
theorem configPair_ex2_le_eq_empty :
    (SetLike.coe (configPair exampleNetworkE 0 (exampleConfigEx2, .le)).2 :
      Set (Fin 2 → ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  let x' : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ := x
  change x' ∈ (configPolyhedron exampleNetworkE exampleConfigEx2 (Fin.last 1)).extend
    (outputConstraints .le (compAffineTuple (exampleNetworkE.nodeAffine (Fin.last 1) 0)
      (configAffine exampleNetworkE exampleConfigEx2 (Fin.last 1)))) at hx
  rw [CubePolyhedron.mem_extend_iff, forall_mem_outputConstraints_le] at hx
  have hhid := (mem_configPolyhedron_ex2_iff x).mp hx.1
  have hout : x 0 - x 1 + 1 ≤ 0 := (exampleNetworkE_compAffine_ex2_apply x) ▸ hx.2
  linarith [hhid.2.2, hout]
/-- Completing `exampleConfigEx2` with output symbol `.ge` ($x_0 - x_1 + 1 \ge 1$) yields the
boundary singleton `{0}` in `[0, 1]^2`. -/
theorem configPair_ex2_ge_eq_singleton_zero :
    (SetLike.coe (configPair exampleNetworkE 0 (exampleConfigEx2, .ge)).2 :
      Set (Fin 2 → ℝ)) = {0} := by
  ext x
  let x' : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ := x
  change x' ∈ (configPolyhedron exampleNetworkE exampleConfigEx2 (Fin.last 1)).extend
    (outputConstraints .ge (compAffineTuple (exampleNetworkE.nodeAffine (Fin.last 1) 0)
      (configAffine exampleNetworkE exampleConfigEx2 (Fin.last 1)))) ↔ x ∈ ({0} : Set (Fin 2 → ℝ))
  rw [CubePolyhedron.mem_extend_iff, forall_mem_outputConstraints_ge, Set.mem_singleton_iff]
  refine ⟨fun ⟨hhid, hge⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases (mem_configPolyhedron_ex2_iff x).mp hhid with ⟨hcube, hle, _⟩
    have hge' : 1 ≤ x 0 - x 1 + 1 := (exampleNetworkE_compAffine_ex2_apply x) ▸ hge
    have hx0_eq : x 0 = 0 := by linarith [(hcube 0).1]
    have hx1_eq : x 1 = 0 := by linarith [(hcube 1).1]
    ext i; fin_cases i <;> [exact hx0_eq; exact hx1_eq]
  · subst hx
    refine ⟨(mem_configPolyhedron_ex2_iff 0).mpr
      ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩, ?_⟩
    exact (exampleNetworkE_compAffine_ex2_apply 0).symm ▸ by norm_num
/-- The `.ge` output region `{0}` of `exampleNetworkE` under `exampleConfigEx2` has empty subspace
interior `cubeInterior`. -/
theorem cubeInterior_configPair_ex2_ge_eq_empty :
    cubeInterior (SetLike.coe (configPair exampleNetworkE 0 (exampleConfigEx2, .ge)).2 :
      Set (Fin 2 → ℝ)) = ∅ := by
  rw [configPair_ex2_ge_eq_singleton_zero]
  exact cubeInterior_singleton_eq_empty (by decide) (fun _ ↦ ⟨le_rfl, zero_le_one⟩)
/-- Completing `exampleConfigEx2` with output symbol `.between` ($0 \le x_0 - x_1 + 1 \le 1$) gives
a region containing `exampleInputE = (1 / 8, 1 / 2)`. -/
theorem exampleInputE_mem_configPair_ex2_between :
    exampleInputE ∈ (configPair exampleNetworkE 0 (exampleConfigEx2, .between)).2 := by
  let e' : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ := exampleInputE
  change e' ∈ (configPolyhedron exampleNetworkE exampleConfigEx2 (Fin.last 1)).extend
    (outputConstraints .between (compAffineTuple (exampleNetworkE.nodeAffine (Fin.last 1) 0)
      (configAffine exampleNetworkE exampleConfigEx2 (Fin.last 1))))
  rw [CubePolyhedron.mem_extend_iff, forall_mem_outputConstraints_between]
  exact ⟨exampleInputE_mem_configPolyhedron_ex2,
    (exampleNetworkE_compAffine_ex2_apply exampleInputE).symm ▸ by
      rw [exampleInputE_def]; norm_num,
    (exampleNetworkE_compAffine_ex2_apply exampleInputE).symm ▸ by
      rw [exampleInputE_def]; norm_num⟩
/-- Under `(exampleConfigEx2, .between)`, the associated linear piece of `exampleNetworkE` evaluates
at `x : Fin 2 → ℝ` to `x 0 - x 1 + 1`. -/
theorem configPair_ex2_between_piece_apply (x : Fin 2 → ℝ) :
    (configPair exampleNetworkE 0 (exampleConfigEx2, .between)).1 x = x 0 - x 1 + 1 :=
  exampleNetworkE_compAffine_ex2_apply x
/-- The `.between` output region of `exampleNetworkE` under `exampleConfigEx2` has nonempty subspace
interior `cubeInterior` (witnessed by `exampleInputE`). -/
theorem cubeInterior_configPair_ex2_between_nonempty :
    (cubeInterior (SetLike.coe (configPair exampleNetworkE 0 (exampleConfigEx2, .between)).2 :
      Set (Fin 2 → ℝ))).Nonempty := by
  let Ω := (configPair exampleNetworkE 0 (exampleConfigEx2, .between)).2
  have hsub : (SetLike.coe Ω : Set (Fin 2 → ℝ)) ⊆ McNaughton.unitCube 2 := Ω.subset_unitCube
  refine ⟨exampleInputE, interior_subset_cubeInterior hsub ?_⟩
  refine mem_interior.mpr ⟨Metric.ball exampleInputE (1 / 16), fun x hx ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  have hdist := (Metric.mem_ball.trans (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 16))).mp hx
  have hx0 := abs_lt.mp (by simpa [Real.dist_eq, exampleInputE_def] using hdist 0)
  have hx1 := abs_lt.mp (by simpa [Real.dist_eq, exampleInputE_def] using hdist 1)
  let x' : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ := x
  change x' ∈ (configPolyhedron exampleNetworkE exampleConfigEx2 (Fin.last 1)).extend
    (outputConstraints .between (compAffineTuple (exampleNetworkE.nodeAffine (Fin.last 1) 0)
      (configAffine exampleNetworkE exampleConfigEx2 (Fin.last 1))))
  rw [CubePolyhedron.mem_extend_iff, forall_mem_outputConstraints_between]
  refine ⟨(mem_configPolyhedron_ex2_iff x).mpr ⟨fun i ↦ ?_, by linarith, by linarith⟩,
    (exampleNetworkE_compAffine_ex2_apply x).symm ▸ by linarith,
    (exampleNetworkE_compAffine_ex2_apply x).symm ▸ by linarith⟩
  fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩

/-- Hidden sign configuration for `exampleNetworkE` associating `.ge` ($\ge$) to $n_1^1$ and `.le`
($\le$) to $n_2^1$. -/
def exampleConfigEx3 : HiddenConfig 1 ![2, 2, 1] := fun _ j ↦ if j.val = 0 then .ge else .le
/-- Definitional unfolding of `exampleConfigEx3`. -/
theorem exampleConfigEx3_def :
    exampleConfigEx3 = fun (_ : Fin 1) j ↦ if j.val = 0 then SignRel.ge else .le := rfl
/-- Associating `.ge` to $n_1^1$ ($\frac{4}{3}x_0 - x_1 \ge 0$) and `.le` to $n_2^1$
($x_0 - x_1 + \frac{1}{2} \le 0$) in `exampleNetworkE` cuts out the empty set at the first hidden
layer. -/
theorem configPolyhedron_ex3_eq_empty :
    (SetLike.coe (configPolyhedron exampleNetworkE exampleConfigEx3 (Fin.last 1)) :
      Set (Fin 2 → ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  let x' : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ := x
  change x' ∈ (CubePolyhedron.unitCube ((![2, 2, 1] : Fin 3 → ℕ) 0)).extend
    (hiddenStepConstraints exampleNetworkE 0 (exampleConfigEx3 0)
      (projAffine ((![2, 2, 1] : Fin 3 → ℕ) 0))) at hx
  rw [CubePolyhedron.mem_extend_iff, CubePolyhedron.mem_unitCube_iff] at hx
  have h0 := hx.2 _ (mem_hiddenStepConstraints_iff.mpr ⟨0, rfl⟩)
  have h1 := hx.2 _ (mem_hiddenStepConstraints_iff.mpr ⟨1, rfl⟩)
  change 0 ≤ exampleNetworkE.nodeAffine 0 0 x at h0
  change 0 ≤ -(exampleNetworkE.nodeAffine 0 1 x) at h1
  rw [exampleNetworkE_nodeAffine_zero_zero] at h0
  rw [exampleNetworkE_nodeAffine_zero_one] at h1
  have hx0_le : x 0 ≤ 1 := (hx.1 0).2
  linarith

/-- Every output-branch region produced by `exampleConfigEx3` on `exampleNetworkE` is empty. -/
theorem configPair_ex3_eq_empty (s : OutputSign) :
    (SetLike.coe (configPair exampleNetworkE 0 (exampleConfigEx3, s)).2 :
      Set (Fin 2 → ℝ)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  let x' : Fin ((![2, 2, 1] : Fin 3 → ℕ) 0) → ℝ := x
  change x' ∈ (configPolyhedron exampleNetworkE exampleConfigEx3 (Fin.last 1)).extend _ at hx
  have hx_hid : x ∈ (SetLike.coe (configPolyhedron exampleNetworkE exampleConfigEx3 (Fin.last 1)) :
      Set (Fin 2 → ℝ)) := (CubePolyhedron.mem_extend_iff.mp hx).1
  rw [configPolyhedron_ex3_eq_empty] at hx_hid; exact hx_hid

/-! ### Part 2: Method 1 — Nonemptiness-Conditioned Translation (`nn2pwlNonempty`) -/

private lemma subset_of_mem_nn2pwlRec {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) :
    ∀ (d : ℕ) (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
      (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
      (k : Fin (width (Fin.last (L + 1))))
      {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)},
      L - i.val = d → pr ∈ nn2pwlRec N i Ω f k →
      (pr.2 : Set (Fin (width 0) → ℝ)) ⊆ (Ω : Set (Fin (width 0) → ℝ)) := by
  intro d; induction d with
  | zero =>
    intro i Ω f k pr _ hpr
    rcases (mem_nn2pwlRec_of_not_lt N (by omega) Ω f k).mp hpr with ⟨_, rfl⟩
    exact fun _ hx ↦ (CubePolyhedron.mem_extend_iff.mp hx).1
  | succ d ih =>
    intro i Ω f k pr _ hpr
    have hi : i.val < L := by omega
    rcases (mem_nn2pwlRec_of_lt N hi Ω f k).mp hpr with ⟨bowtie, hmem⟩
    exact Set.Subset.trans (ih ⟨i.val + 1, by omega⟩ _ _ k (by simp; omega) hmem)
      fun _ hx ↦ (CubePolyhedron.mem_extend_iff.mp hx).1

/-- Recursive regional translation routine conditioning both intermediate hidden-layer calls and
final output-pair insertions on polyhedron nonemptiness. -/
noncomputable def nn2pwlNonemptyRec {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ)) :
    Fin (width (Fin.last (L + 1))) → RegionalSet (width 0) :=
  let _ : DecidableEq ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) := Classical.typeDecidableEq _
  let _ : DecidableEq (CubePolyhedron (width 0)) := Classical.typeDecidableEq _
  if h : i.val < L then
    fun k ↦
      (Finset.univ : Finset (Fin (width i.succ) → SignRel)).biUnion fun bowtie ↦
        let Ω' := Ω.extend (hiddenStepConstraints N i bowtie f)
        let _ : Decidable (Ω' : Set (Fin (width 0) → ℝ)).Nonempty := Classical.propDecidable _
        if (Ω' : Set (Fin (width 0) → ℝ)).Nonempty then
          nn2pwlNonemptyRec N ⟨i.val + 1, by omega⟩ Ω'
            (fun j ↦ scaleByChi (bowtie j) (compAffineTuple (N.nodeAffine i j) f)) k
        else ∅
  else
    fun k ↦
      let hk := compAffineTuple (N.nodeAffine i (k.cast (by congr 2; ext; simp; omega))) f
      (Finset.univ : Finset OutputSign).biUnion fun s ↦
        let Ω' := Ω.extend (outputConstraints s hk)
        let _ : Decidable (Ω' : Set (Fin (width 0) → ℝ)).Nonempty := Classical.propDecidable _
        if (Ω' : Set (Fin (width 0) → ℝ)).Nonempty then {(outputPiece s hk, Ω')} else ∅
termination_by L - i.val
decreasing_by omega

/-- Top-level regional translation conditioning recursive calls and output pairs on polyhedron
nonemptiness. -/
noncomputable def nn2pwlNonempty {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) : Fin (width (Fin.last (L + 1))) → RegionalSet (width 0) :=
  nn2pwlNonemptyRec N 0 (CubePolyhedron.unitCube (width 0)) (projAffine (width 0))

/-- Definitional unfolding of `nn2pwlNonempty`. -/
theorem nn2pwlNonempty_def {L : ℕ} {width : Fin (L + 2) → ℕ} (N : ReluTIdNetwork L width) :
    nn2pwlNonempty N =
      nn2pwlNonemptyRec N 0 (CubePolyhedron.unitCube (width 0)) (projAffine (width 0)) := rfl

private lemma mem_nn2pwlNonemptyRec_iff {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) :
    ∀ (d : ℕ) (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
      (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
      (k : Fin (width (Fin.last (L + 1))))
      {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)},
      L - i.val = d →
      (pr ∈ nn2pwlNonemptyRec N i Ω f k ↔
        pr ∈ nn2pwlRec N i Ω f k ∧ (pr.2 : Set (Fin (width 0) → ℝ)).Nonempty) := by
  intro d; induction d with
  | zero =>
    intro i Ω f k pr _; have hi : ¬ i.val < L := by omega
    classical
    rw [nn2pwlNonemptyRec, mem_nn2pwlRec_of_not_lt N hi]
    simp only [hi, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨⟨s, hs⟩, hne⟩ ↦ ⟨s, ?_⟩⟩
    · split_ifs at hs with hne
      · rw [Finset.mem_singleton] at hs; subst hs; exact ⟨⟨s, rfl⟩, hne⟩
      · exact absurd hs (Finset.notMem_empty _)
    · subst hs; split_ifs with hc
      · exact Finset.mem_singleton_self _
      · exact absurd hne hc
  | succ d ih =>
    intro i Ω f k pr _; have hi : i.val < L := by omega
    classical
    rw [nn2pwlNonemptyRec, mem_nn2pwlRec_of_lt N hi]
    simp only [hi, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨fun ⟨bowtie, hmem⟩ ↦ ?_, fun ⟨⟨bowtie, hmem⟩, hne⟩ ↦ ⟨bowtie, ?_⟩⟩
    · split_ifs at hmem with hΩne
      · rcases (ih ⟨i.val + 1, by omega⟩ _ _ k (by simp; omega)).mp hmem with ⟨hrec, hne⟩
        exact ⟨⟨bowtie, hrec⟩, hne⟩
      · exact absurd hmem (Finset.notMem_empty _)
    · have hΩne : (Ω.extend (hiddenStepConstraints N i bowtie f) :
          Set (Fin (width 0) → ℝ)).Nonempty :=
        hne.mono (subset_of_mem_nn2pwlRec N d ⟨i.val + 1, by omega⟩ _ _ k (by simp; omega) hmem)
      split_ifs with hc
      · exact (ih ⟨i.val + 1, by omega⟩ _ _ k (by simp; omega)).mpr ⟨hmem, hne⟩
      · exact absurd hΩne hc

/-- Membership in `nn2pwlNonempty N k` holds if and only if `pr ∈ nn2pwl N k` and `pr.2` is
nonempty. -/
@[simp] theorem mem_nn2pwlNonempty_iff {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} :
    pr ∈ nn2pwlNonempty N k ↔
      pr ∈ nn2pwl N k ∧ (pr.2 : Set (Fin (width 0) → ℝ)).Nonempty :=
  mem_nn2pwlNonemptyRec_iff N (L - 0) 0 (CubePolyhedron.unitCube (width 0))
    (projAffine (width 0)) k rfl
/-- `nn2pwlNonempty N k` equals `nn2pwl N k` filtered to pairs with nonempty polyhedral region. -/
theorem nn2pwlNonempty_eq_filter {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    nn2pwlNonempty N k =
      @Finset.filter _ (fun pr ↦ (pr.2 : Set (Fin (width 0) → ℝ)).Nonempty)
        (Classical.decPred _) (nn2pwl N k) := by
  ext pr; simp [mem_nn2pwlNonempty_iff]
/-- Unconditional pre-closed regional correctness of `nn2pwlNonempty N k`. -/
theorem nn2pwlNonempty_isPreClosedRegionalSetFor {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    RegionalSet.IsPreClosedRegionalSetFor (nn2pwlNonempty N k) (fun x ↦ N.eval x k) := by
  have hbase := nn2pwl_isPreClosedRegionalSetFor N k
  refine ⟨fun pr hpr ↦ hbase.1 pr ((mem_nn2pwlNonempty_iff N k).mp hpr).1,
    Set.Subset.antisymm (Set.iUnion₂_subset fun pr _ ↦ pr.2.subset_unitCube) fun x hx ↦ ?_,
    hbase.2.2.mono fun pr hpr ↦ (mem_nn2pwlNonempty_iff N k).mp hpr |>.1⟩
  rcases Set.mem_iUnion₂.mp (hbase.2.1.symm ▸ hx) with ⟨pr, hpr, hxpr⟩
  exact Set.mem_iUnion₂.mpr ⟨pr, (mem_nn2pwlNonempty_iff N k).mpr ⟨hpr, ⟨x, hxpr⟩⟩, hxpr⟩

/-! ### Part 3: Method 2 — Unit-Cube Box LP Optima and Hyperplane Interval Pruning $\mathbf{I}_j$ -/

/-- Exact minimum value $m = g(0) + \sum_{r} \min(0, g_{\mathrm{lin}}(e_r))$ of an affine map
`g : (Fin n → ℝ) →ᵃ[ℝ] ℝ` over the unit cube `[0, 1]^n`. -/
noncomputable def cubeAffineMin {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : ℝ :=
  g 0 + ∑ r : Fin n, min 0 (g.linear (Pi.single r 1))
/-- Definitional unfolding of `cubeAffineMin`. -/
theorem cubeAffineMin_def {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    cubeAffineMin g = g 0 + ∑ r : Fin n, min 0 (g.linear (Pi.single r 1)) := rfl
/-- Exact maximum value $M = g(0) + \sum_{r} \max(0, g_{\mathrm{lin}}(e_r))$ of an affine map
`g : (Fin n → ℝ) →ᵃ[ℝ] ℝ` over the unit cube `[0, 1]^n`. -/
noncomputable def cubeAffineMax {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : ℝ :=
  g 0 + ∑ r : Fin n, max 0 (g.linear (Pi.single r 1))
/-- Definitional unfolding of `cubeAffineMax`. -/
theorem cubeAffineMax_def {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    cubeAffineMax g = g 0 + ∑ r : Fin n, max 0 (g.linear (Pi.single r 1)) := rfl
/-- `cubeAffineMin g` never exceeds `cubeAffineMax g`. -/
theorem cubeAffineMin_le_cubeAffineMax {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    cubeAffineMin g ≤ cubeAffineMax g := by
  rw [cubeAffineMin_def, cubeAffineMax_def]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (r : Fin n) _ ↦
    (min_le_max : min 0 (g.linear (Pi.single r 1)) ≤ max 0 (g.linear (Pi.single r 1)))
  linarith

@[simp] private lemma cubeAffineMin_constAffine0 (n : ℕ) :
    cubeAffineMin (constAffine0 n) = 0 := by simp [cubeAffineMin, constAffine0]
@[simp] private lemma cubeAffineMax_constAffine0 (n : ℕ) :
    cubeAffineMax (constAffine0 n) = 0 := by simp [cubeAffineMax, constAffine0]

private noncomputable def cubeAffineMinimizer {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : Fin n → ℝ :=
  fun r ↦ @ite ℝ (g.linear (Pi.single r 1) < 0) (Classical.propDecidable _) 1 0
private lemma cubeAffineMinimizer_mem_unitCube {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    cubeAffineMinimizer g ∈ McNaughton.unitCube n := fun r ↦ by
  classical simp only [cubeAffineMinimizer]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
private lemma apply_cubeAffineMinimizer {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    g (cubeAffineMinimizer g) = cubeAffineMin g := by
  classical
  rw [affinePiece_eq_sum_single g, cubeAffineMin_def]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [cubeAffineMinimizer]; split_ifs with hr
  · rw [mul_one]; exact (min_eq_right hr.le).symm
  · rw [mul_zero]; exact (min_eq_left (not_lt.mp hr)).symm

private noncomputable def cubeAffineMaximizer {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : Fin n → ℝ :=
  fun r ↦ @ite ℝ (0 < g.linear (Pi.single r 1)) (Classical.propDecidable _) 1 0
private lemma cubeAffineMaximizer_mem_unitCube {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    cubeAffineMaximizer g ∈ McNaughton.unitCube n := fun r ↦ by
  classical simp only [cubeAffineMaximizer]; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
private lemma apply_cubeAffineMaximizer {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    g (cubeAffineMaximizer g) = cubeAffineMax g := by
  classical
  rw [affinePiece_eq_sum_single g, cubeAffineMax_def]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [cubeAffineMaximizer]; split_ifs with hr
  · rw [mul_one]; exact (max_eq_right hr.le).symm
  · rw [mul_zero]; exact (max_eq_left (not_lt.mp hr)).symm

private lemma coord_term_bounds_of_mem_Icc (c t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min 0 c ≤ c * t ∧ c * t ≤ max 0 c := by
  rcases le_total 0 c with hc | hc
  · rw [min_eq_left hc, max_eq_right hc]; exact ⟨mul_nonneg hc ht0, by nlinarith⟩
  · rw [min_eq_right hc, max_eq_left hc]
    exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg hc ht0⟩

/-- Pointwise box bounds `cubeAffineMin g ≤ g x ≤ cubeAffineMax g` for all `x ∈ [0, 1]^n`. -/
theorem cubeAffineMin_le_and_le_cubeAffineMax {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    {x : Fin n → ℝ} (hx : x ∈ McNaughton.unitCube n) :
    cubeAffineMin g ≤ g x ∧ g x ≤ cubeAffineMax g := by
  rw [affinePiece_eq_sum_single g x, cubeAffineMin_def, cubeAffineMax_def]
  have h1 := Finset.sum_le_sum (s := Finset.univ) fun (r : Fin n) _ ↦
    (coord_term_bounds_of_mem_Icc (g.linear (Pi.single r 1)) (x r) (hx r).1 (hx r).2).1
  have h2 := Finset.sum_le_sum (s := Finset.univ) fun (r : Fin n) _ ↦
    (coord_term_bounds_of_mem_Icc (g.linear (Pi.single r 1)) (x r) (hx r).1 (hx r).2).2
  exact ⟨by linarith, by linarith⟩
/-- `cubeAffineMin g` is the exact minimum of `g` on `McNaughton.unitCube n`. -/
theorem isLeast_image_unitCube_cubeAffineMin {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    IsLeast (g '' McNaughton.unitCube n) (cubeAffineMin g) :=
  ⟨⟨cubeAffineMinimizer g, cubeAffineMinimizer_mem_unitCube g, apply_cubeAffineMinimizer g⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact (cubeAffineMin_le_and_le_cubeAffineMax g hx).1⟩
/-- `cubeAffineMax g` is the exact maximum of `g` on `McNaughton.unitCube n`. -/
theorem isGreatest_image_unitCube_cubeAffineMax {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    IsGreatest (g '' McNaughton.unitCube n) (cubeAffineMax g) :=
  ⟨⟨cubeAffineMaximizer g, cubeAffineMaximizer_mem_unitCube g, apply_cubeAffineMaximizer g⟩,
    by rintro _ ⟨x, hx, rfl⟩; exact (cubeAffineMin_le_and_le_cubeAffineMax g hx).2⟩

/-- Hyperplane `g x = 0` intersects `McNaughton.unitCube n` if and only if
`cubeAffineMin g ≤ 0 ∧ 0 ≤ cubeAffineMax g`. -/
theorem exists_mem_unitCube_eq_zero_iff {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    (∃ x ∈ McNaughton.unitCube n, g x = 0) ↔ cubeAffineMin g ≤ 0 ∧ 0 ≤ cubeAffineMax g := by
  refine ⟨fun ⟨x, hx, hgx⟩ ↦ ?_, fun ⟨hmin, hmax⟩ ↦ ?_⟩
  · have hb := cubeAffineMin_le_and_le_cubeAffineMax g hx; exact ⟨by linarith, by linarith⟩
  · by_cases heq : cubeAffineMax g = cubeAffineMin g
    · exact ⟨cubeAffineMinimizer g, cubeAffineMinimizer_mem_unitCube g,
        by rw [apply_cubeAffineMinimizer]; linarith⟩
    · have hdiff : 0 < cubeAffineMax g - cubeAffineMin g :=
        sub_pos.mpr (lt_of_le_of_ne (cubeAffineMin_le_cubeAffineMax g) (Ne.symm heq))
      let t : ℝ := -cubeAffineMin g / (cubeAffineMax g - cubeAffineMin g)
      have ht0 : 0 ≤ t := div_nonneg (neg_nonneg.mpr hmin) hdiff.le
      have h1t : 0 ≤ 1 - t := by
        rw [show 1 - t = cubeAffineMax g / (cubeAffineMax g - cubeAffineMin g) by
          dsimp only [t]; field_simp [hdiff.ne']; ring]
        exact div_nonneg hmax hdiff.le
      refine ⟨(1 - t) • cubeAffineMinimizer g + t • cubeAffineMaximizer g,
        McNaughton.convex_unitCube n (cubeAffineMinimizer_mem_unitCube g)
          (cubeAffineMaximizer_mem_unitCube g) h1t ht0 (sub_add_cancel 1 t), ?_⟩
      rw [Convex.combo_affine_apply (sub_add_cancel 1 t), apply_cubeAffineMinimizer,
        apply_cubeAffineMaximizer]
      dsimp only [t]; field_simp [hdiff.ne']; ring

/-- Half-space `g x ≤ 0` contains the entire `McNaughton.unitCube n` if and only if
`cubeAffineMax g ≤ 0`. -/
theorem forall_mem_unitCube_nonpos_iff {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    (∀ x ∈ McNaughton.unitCube n, g x ≤ 0) ↔ cubeAffineMax g ≤ 0 :=
  ⟨fun h ↦ apply_cubeAffineMaximizer g ▸ h _ (cubeAffineMaximizer_mem_unitCube g),
    fun hmax _ hx ↦ (cubeAffineMin_le_and_le_cubeAffineMax g hx).2.trans hmax⟩

/-- Half-space `0 ≤ g x` contains the entire `McNaughton.unitCube n` if and only if
`0 ≤ cubeAffineMin g`. -/
theorem forall_mem_unitCube_nonneg_iff {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    (∀ x ∈ McNaughton.unitCube n, 0 ≤ g x) ↔ 0 ≤ cubeAffineMin g :=
  ⟨fun h ↦ apply_cubeAffineMinimizer g ▸ h _ (cubeAffineMinimizer_mem_unitCube g),
    fun hmin _ hx ↦ hmin.trans (cubeAffineMin_le_and_le_cubeAffineMax g hx).1⟩

private lemma mem_interior_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ interior (McNaughton.unitCube n) ↔ ∀ r : Fin n, 0 < x r ∧ x r < 1 := by
  refine ⟨fun hx r ↦ ?_, fun hx ↦ ?_⟩
  · rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx) with ⟨ε, hε, hball⟩
    have hlo : x - (ε / 2) • Pi.single r (1 : ℝ) ∈ McNaughton.unitCube n :=
      interior_subset <| hball <| (Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr fun i ↦ by
        rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq, sub_sub_cancel_left, abs_neg]
        by_cases hir : i = r
        · subst hir; rw [Pi.single_eq_same, mul_one, abs_of_pos (half_pos hε)]; linarith
        · rw [Pi.single_eq_of_ne hir, mul_zero, abs_zero]; exact hε
    have hhi : x + (ε / 2) • Pi.single r (1 : ℝ) ∈ McNaughton.unitCube n :=
      interior_subset <| hball <| (Metric.mem_ball.trans (dist_pi_lt_iff hε)).mpr fun i ↦ by
        rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.dist_eq, add_sub_cancel_left]
        by_cases hir : i = r
        · subst hir; rw [Pi.single_eq_same, mul_one, abs_of_pos (half_pos hε)]; linarith
        · rw [Pi.single_eq_of_ne hir, mul_zero, abs_zero]; exact hε
    have h1 := (hlo r).1; have h2 := (hhi r).2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · refine mem_interior.mpr ⟨⋂ r : Fin n, {y : Fin n → ℝ | 0 < y r ∧ y r < 1},
      fun y hy r ↦ ⟨(Set.mem_iInter.mp hy r).1.le, (Set.mem_iInter.mp hy r).2.le⟩,
      isOpen_iInter_of_finite fun r ↦
        (isOpen_lt continuous_const (continuous_apply r)).inter
          (isOpen_lt (continuous_apply r) continuous_const),
      Set.mem_iInter.mpr hx⟩

/-- Hyperplane `g x = 0` intersects `interior (McNaughton.unitCube n)` if and only if
`cubeAffineMin g < 0 ∧ 0 < cubeAffineMax g` or `g = constAffine0 n`. -/
theorem exists_mem_interior_unitCube_eq_zero_iff {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    (∃ x ∈ interior (McNaughton.unitCube n), g x = 0) ↔
      (cubeAffineMin g < 0 ∧ 0 < cubeAffineMax g) ∨ g = constAffine0 n := by
  refine ⟨fun ⟨x, hx, hgx⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hx_int := mem_interior_unitCube_iff.mp hx
    by_cases hall0 : ∀ r : Fin n, g.linear (Pi.single r 1) = 0
    · right
      have hg0 : g 0 = 0 := by
        have hexp := affinePiece_eq_sum_single g x
        simp only [hall0, zero_mul, Finset.sum_const_zero, add_zero] at hexp
        exact hexp.symm.trans hgx
      ext y; rw [affinePiece_eq_sum_single g y, constAffine0_apply]; simp [hg0, hall0]
    · push Not at hall0; rcases hall0 with ⟨r₀, hr₀⟩; left
      have hterm_le : ∀ r : Fin n,
          min 0 (g.linear (Pi.single r 1)) ≤ g.linear (Pi.single r 1) * x r ∧
            g.linear (Pi.single r 1) * x r ≤ max 0 (g.linear (Pi.single r 1)) :=
        fun r ↦ coord_term_bounds_of_mem_Icc _ _ (hx_int r).1.le (hx_int r).2.le
      have hstrict :
          min 0 (g.linear (Pi.single r₀ 1)) < g.linear (Pi.single r₀ 1) * x r₀ ∧
            g.linear (Pi.single r₀ 1) * x r₀ < max 0 (g.linear (Pi.single r₀ 1)) := by
        rcases lt_or_gt_of_ne hr₀ with hneg | hpos
        · rw [min_eq_right hneg.le, max_eq_left hneg.le]
          exact ⟨by nlinarith [(hx_int r₀).2], mul_neg_of_neg_of_pos hneg (hx_int r₀).1⟩
        · rw [min_eq_left hpos.le, max_eq_right hpos.le]
          exact ⟨mul_pos hpos (hx_int r₀).1, by nlinarith [(hx_int r₀).2]⟩
      have hsum_min := Finset.sum_lt_sum (fun r _ ↦ (hterm_le r).1)
        ⟨r₀, Finset.mem_univ r₀, hstrict.1⟩
      have hsum_max := Finset.sum_lt_sum (fun r _ ↦ (hterm_le r).2)
        ⟨r₀, Finset.mem_univ r₀, hstrict.2⟩
      have hexp := affinePiece_eq_sum_single g x
      rw [cubeAffineMin_def, cubeAffineMax_def]; exact ⟨by linarith, by linarith⟩
  · rcases h with ⟨hmin, hmax⟩ | rfl
    · let z : Fin n → ℝ := fun _ ↦ 1 / 2
      have hz_int : z ∈ interior (McNaughton.unitCube n) :=
        mem_interior_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
      rcases lt_trichotomy (g z) 0 with hgz_neg | hgz_zero | hgz_pos
      · have hden : 0 < cubeAffineMax g - g z := by linarith
        let t : ℝ := cubeAffineMax g / (cubeAffineMax g - g z)
        have ht_pos : 0 < t := div_pos hmax hden
        have h1t_pos : 0 < 1 - t := by
          rw [show 1 - t = -g z / (cubeAffineMax g - g z) by
            dsimp only [t]; field_simp [hden.ne']; ring]
          exact div_pos (neg_pos.mpr hgz_neg) hden
        refine ⟨(1 - t) • cubeAffineMaximizer g + t • z, mem_interior_unitCube_iff.mpr fun r ↦ ?_,
          ?_⟩
        · have hxr := cubeAffineMaximizer_mem_unitCube g r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z]
          exact ⟨by nlinarith [hxr.1], by nlinarith [hxr.2]⟩
        · rw [Convex.combo_affine_apply (sub_add_cancel 1 t), apply_cubeAffineMaximizer]
          dsimp only [t]; field_simp [hden.ne']; ring
      · exact ⟨z, hz_int, hgz_zero⟩
      · have hden : 0 < g z - cubeAffineMin g := by linarith
        let t : ℝ := -cubeAffineMin g / (g z - cubeAffineMin g)
        have ht_pos : 0 < t := div_pos (neg_pos.mpr hmin) hden
        have h1t_pos : 0 < 1 - t := by
          rw [show 1 - t = g z / (g z - cubeAffineMin g) by
            dsimp only [t]; field_simp [hden.ne']; ring]
          exact div_pos hgz_pos hden
        refine ⟨(1 - t) • cubeAffineMinimizer g + t • z, mem_interior_unitCube_iff.mpr fun r ↦ ?_,
          ?_⟩
        · have hxr := cubeAffineMinimizer_mem_unitCube g r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z]
          exact ⟨by nlinarith [hxr.1], by nlinarith [hxr.2]⟩
        · rw [Convex.combo_affine_apply (sub_add_cancel 1 t), apply_cubeAffineMinimizer]
          dsimp only [t]; field_simp [hden.ne']; ring
    · exact ⟨fun _ ↦ 1 / 2, mem_interior_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩

/-- Active sign set $\mathbf{I}_j \subseteq \{\le, \ge\}$ for affine map `g` on `[0, 1]^n`:
`{.ge, .le}` when `cubeAffineMin g < 0 ∧ 0 < cubeAffineMax g`, `{.le}` when `cubeAffineMax g ≤ 0`,
and `{.ge}` otherwise. -/
noncomputable def activeSignSet {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : Finset SignRel :=
  let _ : Decidable (cubeAffineMin g < 0 ∧ 0 < cubeAffineMax g) := Classical.propDecidable _
  let _ : Decidable (cubeAffineMax g ≤ 0) := Classical.propDecidable _
  if cubeAffineMin g < 0 ∧ 0 < cubeAffineMax g then {.ge, .le}
  else if cubeAffineMax g ≤ 0 then {.le}
  else {.ge}
/-- Definitional unfolding of `activeSignSet`. -/
theorem activeSignSet_def {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    activeSignSet g =
      let _ : Decidable (cubeAffineMin g < 0 ∧ 0 < cubeAffineMax g) := Classical.propDecidable _
      let _ : Decidable (cubeAffineMax g ≤ 0) := Classical.propDecidable _
      if cubeAffineMin g < 0 ∧ 0 < cubeAffineMax g then {.ge, .le}
      else if cubeAffineMax g ≤ 0 then {.le}
      else {.ge} := rfl
/-- When `cubeAffineMin g < 0` and `0 < cubeAffineMax g`, `activeSignSet g = {.ge, .le}`. -/
theorem activeSignSet_of_min_neg_max_pos {n : ℕ} {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hmin : cubeAffineMin g < 0) (hmax : 0 < cubeAffineMax g) :
    activeSignSet g = {.ge, .le} := by simp [activeSignSet, hmin, hmax]
/-- When `cubeAffineMax g ≤ 0`, `activeSignSet g = {.le}`. -/
theorem activeSignSet_of_max_nonpos {n : ℕ} {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hmax : cubeAffineMax g ≤ 0) : activeSignSet g = {.le} := by
  have hnot : ¬ (0 < cubeAffineMax g) := not_lt.mpr hmax
  simp [activeSignSet, hmax, hnot]
/-- When `0 ≤ cubeAffineMin g` and `0 < cubeAffineMax g`, `activeSignSet g = {.ge}`. -/
theorem activeSignSet_of_min_nonneg_max_pos {n : ℕ} {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (hmin : 0 ≤ cubeAffineMin g) (hmax : 0 < cubeAffineMax g) : activeSignSet g = {.ge} := by
  have hnot_min : ¬ (cubeAffineMin g < 0) := not_lt.mpr hmin
  have hnot_max : ¬ (cubeAffineMax g ≤ 0) := not_le.mpr hmax
  simp [activeSignSet, hnot_min, hnot_max]

/-- For every affine map `g` and every input `x ∈ McNaughton.unitCube n`, at least one symbol
`s ∈ activeSignSet g` satisfies `0 ≤ signConstraint s g x`. -/
theorem exists_mem_activeSignSet_nonneg_signConstraint {n : ℕ}
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) {x : Fin n → ℝ} (hx : x ∈ McNaughton.unitCube n) :
    ∃ s ∈ activeSignSet g, 0 ≤ signConstraint s g x := by
  classical
  unfold activeSignSet; split_ifs with hboth hmax
  · rcases le_total (g x) 0 with hle | hge
    · exact ⟨.le, by simp, by simp [hle]⟩
    · exact ⟨.ge, by simp, by simpa using hge⟩
  · exact ⟨.le, Finset.mem_singleton_self _,
      by simp [(forall_mem_unitCube_nonpos_iff g).mpr hmax x hx]⟩
  · have hmin_nonneg : 0 ≤ cubeAffineMin g := not_lt.mp fun hm ↦ hboth ⟨hm, not_le.mp hmax⟩
    exact ⟨.ge, Finset.mem_singleton_self _,
      by simpa using (forall_mem_unitCube_nonneg_iff g).mpr hmin_nonneg x hx⟩

/-- Cartesian product $\mathbf{I} = \mathbf{I}_1 \times \cdots \times \mathbf{I}_m$ of active sign
sets for an $m$-tuple of $n$-ary affine maps. -/
noncomputable def layerActiveSigns {m n : ℕ}
    (g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : Finset (Fin m → SignRel) :=
  Fintype.piFinset fun j ↦ activeSignSet (g j)
/-- Definitional unfolding of `layerActiveSigns`. -/
theorem layerActiveSigns_def {m n : ℕ} (g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    layerActiveSigns g = Fintype.piFinset fun j ↦ activeSignSet (g j) := rfl
/-- Membership characterization for `layerActiveSigns g`. -/
@[simp] theorem mem_layerActiveSigns_iff {m n : ℕ}
    {g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)} {bowtie : Fin m → SignRel} :
    bowtie ∈ layerActiveSigns g ↔ ∀ j : Fin m, bowtie j ∈ activeSignSet (g j) :=
  Fintype.mem_piFinset

/-- Subset $J \subseteq \{0, \dots, m - 1\}$ of neuron indices whose active sign set is a singleton
($\mathbf{I}_j \neq \{\le, \ge\}$). -/
noncomputable def singleSignIndices {m n : ℕ}
    (g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ activeSignSet (g j) ≠ {.le, .ge}
/-- Definitional unfolding of `singleSignIndices`. -/
theorem singleSignIndices_def {m n : ℕ} (g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    singleSignIndices g =
      Finset.univ.filter fun j : Fin m ↦ activeSignSet (g j) ≠ {.le, .ge} := rfl
/-- `(singleSignIndices g).card` never exceeds the layer width `m`. -/
theorem card_singleSignIndices_le {m n : ℕ} (g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    (singleSignIndices g).card ≤ m := by
  simpa using Finset.card_le_univ (singleSignIndices g)

/-- Exact loop-iteration count `(layerActiveSigns g).card = 2 ^ (m - (singleSignIndices g).card)`.
-/
theorem card_layerActiveSigns {m n : ℕ} (g : Fin m → ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    (layerActiveSigns g).card = 2 ^ (m - (singleSignIndices g).card) := by
  rw [layerActiveSigns_def, Fintype.card_piFinset]
  have hcard : ∀ j : Fin m,
      (activeSignSet (g j)).card = if j ∈ singleSignIndices g then 1 else 2 := fun j ↦ by
    have hmem : j ∈ singleSignIndices g ↔ activeSignSet (g j) ≠ {.le, .ge} := by
      simp [singleSignIndices]
    have hpair : ({SignRel.ge, SignRel.le} : Finset SignRel) = {.le, .ge} :=
      Finset.pair_comm SignRel.ge SignRel.le
    by_cases hboth : cubeAffineMin (g j) < 0 ∧ 0 < cubeAffineMax (g j)
    · have hact : activeSignSet (g j) = {.ge, .le} :=
        activeSignSet_of_min_neg_max_pos hboth.1 hboth.2
      split_ifs with hj
      · exfalso; exact (hmem.mp hj) (hact.trans hpair)
      · rw [hact]; decide
    · by_cases hmax : cubeAffineMax (g j) ≤ 0
      · have hact : activeSignSet (g j) = {.le} := activeSignSet_of_max_nonpos hmax
        split_ifs with hj
        · rw [hact]; rfl
        · exfalso; exact hj (hmem.mpr (by rw [hact]; decide))
      · have hmax_pos : 0 < cubeAffineMax (g j) := not_le.mp hmax
        have hmin_nonneg : 0 ≤ cubeAffineMin (g j) := not_lt.mp fun hm ↦ hboth ⟨hm, hmax_pos⟩
        have hact : activeSignSet (g j) = {.ge} :=
          activeSignSet_of_min_nonneg_max_pos hmin_nonneg hmax_pos
        split_ifs with hj
        · rw [hact]; rfl
        · exfalso; exact hj (hmem.mpr (by rw [hact]; decide))
  calc ∏ j : Fin m, (activeSignSet (g j)).card
      = ∏ j : Fin m, (if j ∈ singleSignIndices g then 1 else 2) :=
          Finset.prod_congr rfl fun j _ ↦ hcard j
    _ = (∏ _ ∈ singleSignIndices g, 1) * ∏ _ ∈ Finset.univ \ singleSignIndices g, 2 := by
          rw [Finset.prod_ite]
          congr 1 <;> [simp; exact Finset.prod_congr (by ext x; simp) fun _ _ ↦ rfl]
    _ = 2 ^ (m - (singleSignIndices g).card) := by
          rw [Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_sdiff,
            Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-! ### Part 4: Combined Optimized Algorithm `nn2pwlOpt` and Correctness -/

/-- Combined optimized recursive routine iterating over `layerActiveSigns` at hidden layers and
conditioning recursive calls and output pairs on polyhedron nonemptiness. -/
noncomputable def nn2pwlOptRec {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ)) :
    Fin (width (Fin.last (L + 1))) → RegionalSet (width 0) :=
  let _ : DecidableEq ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) := Classical.typeDecidableEq _
  let _ : DecidableEq (CubePolyhedron (width 0)) := Classical.typeDecidableEq _
  if h : i.val < L then
    fun k ↦
      let g : Fin (width i.succ) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) :=
        fun j ↦ compAffineTuple (N.nodeAffine i j) f
      (layerActiveSigns g).biUnion fun bowtie ↦
        let Ω' := Ω.extend (hiddenStepConstraints N i bowtie f)
        let _ : Decidable (Ω' : Set (Fin (width 0) → ℝ)).Nonempty := Classical.propDecidable _
        if (Ω' : Set (Fin (width 0) → ℝ)).Nonempty then
          nn2pwlOptRec N ⟨i.val + 1, by omega⟩ Ω'
            (fun j ↦ scaleByChi (bowtie j) (g j)) k
        else ∅
  else
    fun k ↦
      let hk := compAffineTuple (N.nodeAffine i (k.cast (by congr 2; ext; simp; omega))) f
      (Finset.univ : Finset OutputSign).biUnion fun s ↦
        let Ω' := Ω.extend (outputConstraints s hk)
        let _ : Decidable (Ω' : Set (Fin (width 0) → ℝ)).Nonempty := Classical.propDecidable _
        if (Ω' : Set (Fin (width 0) → ℝ)).Nonempty then {(outputPiece s hk, Ω')} else ∅
termination_by L - i.val
decreasing_by omega

/-- Recursive-step membership characterization for `nn2pwlOptRec` when `i.val < L`. -/
theorem mem_nn2pwlOptRec_of_lt {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) {i : Fin (L + 1)} (h : i.val < L) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
    (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} :
    pr ∈ nn2pwlOptRec N i Ω f k ↔
      let g := fun j ↦ compAffineTuple (N.nodeAffine i j) f
      ∃ bowtie ∈ layerActiveSigns g,
        (Ω.extend (hiddenStepConstraints N i bowtie f) : Set (Fin (width 0) → ℝ)).Nonempty ∧
          pr ∈ nn2pwlOptRec N ⟨i.val + 1, by omega⟩ (Ω.extend (hiddenStepConstraints N i bowtie f))
            (fun j ↦ scaleByChi (bowtie j) (g j)) k := by
  classical
  rw [nn2pwlOptRec]; simp only [h, ↓reduceDIte, Finset.mem_biUnion]
  refine exists_congr fun bowtie ↦ and_congr_right fun _ ↦ ?_
  split_ifs with hne
  · exact ⟨fun hm ↦ ⟨hne, hm⟩, fun ⟨_, hm⟩ ↦ hm⟩
  · exact ⟨fun hm ↦ absurd hm (Finset.notMem_empty _), fun ⟨hne', _⟩ ↦ absurd hne' hne⟩
/-- Base-case membership characterization for `nn2pwlOptRec` when `¬ i.val < L`. -/
theorem mem_nn2pwlOptRec_of_not_lt {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) {i : Fin (L + 1)} (h : ¬ i.val < L) (Ω : CubePolyhedron (width 0))
    (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
    (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} :
    pr ∈ nn2pwlOptRec N i Ω f k ↔
      let hk := compAffineTuple (N.nodeAffine i (k.cast (by congr 2; ext; simp; omega))) f
      ∃ s : OutputSign,
        (Ω.extend (outputConstraints s hk) : Set (Fin (width 0) → ℝ)).Nonempty ∧
          (outputPiece s hk, Ω.extend (outputConstraints s hk)) = pr := by
  classical
  rw [nn2pwlOptRec]; simp only [h, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine exists_congr fun s ↦ ?_; split_ifs with hne
  · exact ⟨fun hm ↦ ⟨hne, (Finset.mem_singleton.mp hm).symm⟩,
      fun ⟨_, heq⟩ ↦ heq ▸ Finset.mem_singleton_self _⟩
  · exact ⟨fun hm ↦ absurd hm (Finset.notMem_empty _), fun ⟨hne', _⟩ ↦ absurd hne' hne⟩
/-- Top-level combined optimized regional translation `nn2pwlOpt`. -/
noncomputable def nn2pwlOpt {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) : Fin (width (Fin.last (L + 1))) → RegionalSet (width 0) :=
  nn2pwlOptRec N 0 (CubePolyhedron.unitCube (width 0)) (projAffine (width 0))
/-- Definitional unfolding of `nn2pwlOpt`. -/
theorem nn2pwlOpt_def {L : ℕ} {width : Fin (L + 2) → ℕ} (N : ReluTIdNetwork L width) :
    nn2pwlOpt N =
      nn2pwlOptRec N 0 (CubePolyhedron.unitCube (width 0)) (projAffine (width 0)) := rfl

private lemma nn2pwlOptRec_subset_nn2pwlNonemptyRec {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) :
    ∀ (d : ℕ) (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
      (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
      (k : Fin (width (Fin.last (L + 1)))),
      L - i.val = d → nn2pwlOptRec N i Ω f k ⊆ nn2pwlNonemptyRec N i Ω f k := by
  intro d; induction d with
  | zero =>
    intro i Ω f k _ pr hpr; have hi : ¬ i.val < L := by omega
    rw [nn2pwlOptRec] at hpr; rw [nn2pwlNonemptyRec]; simpa [hi] using hpr
  | succ d ih =>
    classical intro i Ω f k _ pr hpr; have hi : i.val < L := by omega
    rw [nn2pwlOptRec] at hpr; rw [nn2pwlNonemptyRec]
    simp only [hi, ↓reduceDIte, Finset.mem_biUnion, Finset.mem_univ, true_and] at hpr ⊢
    rcases hpr with ⟨bowtie, _, hmem⟩; refine ⟨bowtie, ?_⟩
    split_ifs at hmem ⊢ with hΩne
    · exact ih ⟨i.val + 1, by omega⟩ _ _ k (by simp; omega) hmem
    · exact hmem
/-- `nn2pwlOpt N k` is contained in `nn2pwlNonempty N k`. -/
theorem nn2pwlOpt_subset_nn2pwlNonempty {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    nn2pwlOpt N k ⊆ nn2pwlNonempty N k :=
  nn2pwlOptRec_subset_nn2pwlNonemptyRec N (L - 0) 0 (CubePolyhedron.unitCube (width 0))
    (projAffine (width 0)) k rfl
/-- `nn2pwlOpt N k` is contained in `nn2pwl N k`. -/
theorem nn2pwlOpt_subset_nn2pwl {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    nn2pwlOpt N k ⊆ nn2pwl N k := fun _ hpr ↦
  ((mem_nn2pwlNonempty_iff N k).mp (nn2pwlOpt_subset_nn2pwlNonempty N k hpr)).1
/-- Every pair produced by `nn2pwlOpt N k` has a nonempty polyhedral region. -/
theorem nonempty_of_mem_nn2pwlOpt {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} (hpr : pr ∈ nn2pwlOpt N k) :
    (pr.2 : Set (Fin (width 0) → ℝ)).Nonempty :=
  ((mem_nn2pwlNonempty_iff N k).mp (nn2pwlOpt_subset_nn2pwlNonempty N k hpr)).2

private lemma eq_constAffine0_of_notMem_activeSignSet {n : ℕ} {s : SignRel}
    {g : (Fin n → ℝ) →ᵃ[ℝ] ℝ} {U : Set (Fin n → ℝ)}
    (hUopen : IsOpen U) (hUne : U.Nonempty) (hUcube : U ⊆ McNaughton.unitCube n)
    (hs : s ∉ activeSignSet g) (hsign : ∀ x ∈ U, 0 ≤ signConstraint s g x) :
    g = constAffine0 n ∧ activeSignSet g = {.le} := by
  classical
  unfold activeSignSet at hs; split_ifs at hs with hboth hmax
  · exfalso; cases s <;> simp at hs
  · have hs_ge : s = .ge := by cases s <;> [exfalso; rfl]; exact hs (Finset.mem_singleton_self _)
    subst hs_ge
    have hg0 : g = constAffine0 n := eq_of_eqOn_nonempty_open hUopen hUne fun x hx ↦ by
      have hge : 0 ≤ g x := hsign x hx
      have hle : g x ≤ 0 := (forall_mem_unitCube_nonpos_iff g).mpr hmax x (hUcube hx)
      simp only [constAffine0_apply]; linarith
    exact ⟨hg0, activeSignSet_of_max_nonpos (by simp [hg0])⟩
  · exfalso
    have hs_le : s = .le := by cases s <;> [rfl; exfalso]; exact hs (Finset.mem_singleton_self _)
    subst hs_le
    have hmax_pos : 0 < cubeAffineMax g := not_le.mp hmax
    have hmin_nonneg : 0 ≤ cubeAffineMin g := not_lt.mp fun hm ↦ hboth ⟨hm, hmax_pos⟩
    have hg0 : g = constAffine0 n := eq_of_eqOn_nonempty_open hUopen hUne fun x hx ↦ by
      have hle : 0 ≤ -g x := hsign x hx
      have hge : 0 ≤ g x := (forall_mem_unitCube_nonneg_iff g).mpr hmin_nonneg x (hUcube hx)
      simp only [constAffine0_apply]; linarith
    rw [hg0, cubeAffineMax_constAffine0] at hmax_pos; exact lt_irrefl 0 hmax_pos

private lemma mem_nn2pwlOptRec_of_interior_nonempty {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) :
    ∀ (d : ℕ) (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
      (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
      (k : Fin (width (Fin.last (L + 1))))
      {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)},
      L - i.val = d → pr ∈ nn2pwlRec N i Ω f k →
      (interior (pr.2 : Set (Fin (width 0) → ℝ))).Nonempty → pr ∈ nn2pwlOptRec N i Ω f k := by
  intro d; induction d with
  | zero =>
    intro i Ω f k pr _ hpr hint; have hi : ¬ i.val < L := by omega
    rcases (mem_nn2pwlRec_of_not_lt N hi Ω f k).mp hpr with ⟨s, rfl⟩
    exact (mem_nn2pwlOptRec_of_not_lt N hi Ω f k).mpr ⟨s, hint.mono interior_subset, rfl⟩
  | succ d ih =>
    classical intro i Ω f k pr _ hpr hint; have hi : i.val < L := by omega
    rcases (mem_nn2pwlRec_of_lt N hi Ω f k).mp hpr with ⟨bowtie, hmem⟩
    let g : Fin (width i.succ) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) :=
      fun j ↦ compAffineTuple (N.nodeAffine i j) f
    let U : Set (Fin (width 0) → ℝ) := interior (pr.2 : Set (Fin (width 0) → ℝ))
    have hU_sub : U ⊆ (Ω.extend (hiddenStepConstraints N i bowtie f) : Set (Fin (width 0) → ℝ)) :=
      Set.Subset.trans interior_subset
        (subset_of_mem_nn2pwlRec N d ⟨i.val + 1, by omega⟩ _ _ k (by simp; omega) hmem)
    let bowtie' : Fin (width i.succ) → SignRel :=
      fun j ↦ if bowtie j ∈ activeSignSet (g j) then bowtie j else .le
    have hkey : ∀ j : Fin (width i.succ), bowtie' j ∈ activeSignSet (g j) ∧
        scaleByChi (bowtie' j) (g j) = scaleByChi (bowtie j) (g j) ∧
        signConstraint (bowtie' j) (g j) = signConstraint (bowtie j) (g j) := fun j ↦ by
      by_cases hj : bowtie j ∈ activeSignSet (g j)
      · simp [bowtie', hj]
      · have hsign_j : ∀ x ∈ U, 0 ≤ signConstraint (bowtie j) (g j) x := fun x hx ↦
          (CubePolyhedron.mem_extend_iff.mp (hU_sub hx)).2 _
            (mem_hiddenStepConstraints_iff.mpr ⟨j, rfl⟩)
        rcases eq_constAffine0_of_notMem_activeSignSet isOpen_interior hint
            (Set.Subset.trans hU_sub (CubePolyhedron.subset_unitCube _)) hj hsign_j with ⟨hg0, hact⟩
        have hb' : bowtie' j = .le := by simp [bowtie', hj]
        rw [hb', hact, hg0]
        exact ⟨Finset.mem_singleton_self _, by cases bowtie j <;> ext x <;> simp,
          by cases bowtie j <;> ext x <;> simp⟩
    have hcons_eq : hiddenStepConstraints N i bowtie' f = hiddenStepConstraints N i bowtie f := by
      ext c; simp only [mem_hiddenStepConstraints_iff]
      exact exists_congr fun j ↦ by rw [(hkey j).2.2]
    refine (mem_nn2pwlOptRec_of_lt N hi Ω f k).mpr ⟨bowtie',
      mem_layerActiveSigns_iff.mpr (fun j ↦ (hkey j).1), hcons_eq ▸ hint.mono hU_sub, ?_⟩
    have heq_rec : nn2pwlOptRec N ⟨i.val + 1, by omega⟩
        (Ω.extend (hiddenStepConstraints N i bowtie' f)) (fun j ↦ scaleByChi (bowtie' j) (g j)) k =
        nn2pwlOptRec N ⟨i.val + 1, by omega⟩ (Ω.extend (hiddenStepConstraints N i bowtie f))
        (fun j ↦ scaleByChi (bowtie j) (compAffineTuple (N.nodeAffine i j) f)) k := by
      congr 1; · exact congrArg Ω.extend hcons_eq
      · funext j; exact (hkey j).2.1
    rw [heq_rec]; exact ih ⟨i.val + 1, by omega⟩ _ _ k (by simp; omega) hmem hint
/-- Every pair `pr ∈ nn2pwl N k` whose region has nonempty `cubeInterior` is retained by
`nn2pwlOpt N k`. -/
theorem mem_nn2pwlOpt_of_cubeInterior_nonempty {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1))))
    {pr : ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) × CubePolyhedron (width 0)} (hpr : pr ∈ nn2pwl N k)
    (hint : (cubeInterior (pr.2 : Set (Fin (width 0) → ℝ))).Nonempty) : pr ∈ nn2pwlOpt N k :=
  mem_nn2pwlOptRec_of_interior_nonempty N (L - 0) 0 (CubePolyhedron.unitCube (width 0))
    (projAffine (width 0)) k rfl hpr
    ((cubeInterior_nonempty_iff_interior_nonempty pr.2.subset_unitCube).mp hint)

private lemma exists_mem_nn2pwlOptRec_of_mem {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) :
    ∀ (d : ℕ) (i : Fin (L + 1)) (Ω : CubePolyhedron (width 0))
      (f : Fin (width i.castSucc) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ))
      (k : Fin (width (Fin.last (L + 1)))) {x : Fin (width 0) → ℝ},
      L - i.val = d → x ∈ Ω → ∃ pr ∈ nn2pwlOptRec N i Ω f k, x ∈ pr.2 := by
  intro d; induction d with
  | zero =>
    intro i Ω f k x _ hx; have hi : ¬ i.val < L := by omega
    let hk := compAffineTuple (N.nodeAffine i (k.cast (by congr 2; ext; simp; omega))) f
    rcases exists_outputSign_outputConstraints hk x with ⟨s, hs⟩
    have hx' : x ∈ Ω.extend (outputConstraints s hk) := CubePolyhedron.mem_extend_iff.mpr ⟨hx, hs⟩
    exact ⟨(outputPiece s hk, Ω.extend (outputConstraints s hk)),
      (mem_nn2pwlOptRec_of_not_lt N hi Ω f k).mpr ⟨s, ⟨x, hx'⟩, rfl⟩, hx'⟩
  | succ d ih =>
    intro i Ω f k x _ hx; have hi : i.val < L := by omega
    let g : Fin (width i.succ) → ((Fin (width 0) → ℝ) →ᵃ[ℝ] ℝ) :=
      fun j ↦ compAffineTuple (N.nodeAffine i j) f
    choose bowtie hbowtie_mem hbowtie_nonneg using fun j : Fin (width i.succ) ↦
      exists_mem_activeSignSet_nonneg_signConstraint (g j) (Ω.subset_unitCube hx)
    have hx' : x ∈ Ω.extend (hiddenStepConstraints N i bowtie f) :=
      CubePolyhedron.mem_extend_iff.mpr ⟨hx, fun c hc ↦ by
        rcases mem_hiddenStepConstraints_iff.mp hc with ⟨j, rfl⟩; exact hbowtie_nonneg j⟩
    rcases ih ⟨i.val + 1, by omega⟩ (Ω.extend (hiddenStepConstraints N i bowtie f))
        (fun j ↦ scaleByChi (bowtie j) (g j)) k (by simp; omega) hx' with ⟨pr, hpr, hxpr⟩
    exact ⟨pr, (mem_nn2pwlOptRec_of_lt N hi Ω f k).mpr
      ⟨bowtie, mem_layerActiveSigns_iff.mpr hbowtie_mem, ⟨x, hx'⟩, hpr⟩, hxpr⟩
/-- Union of all polyhedral regions in `nn2pwlOpt N k` equals `McNaughton.unitCube (width 0)`. -/
theorem nn2pwlOpt_iUnion_eq_unitCube {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    (⋃ pr ∈ nn2pwlOpt N k, (pr.2 : Set (Fin (width 0) → ℝ))) = McNaughton.unitCube (width 0) := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun pr _ ↦ pr.2.subset_unitCube) fun x hx ↦ ?_
  rcases exists_mem_nn2pwlOptRec_of_mem N (L - 0) 0 (CubePolyhedron.unitCube (width 0))
      (projAffine (width 0)) k rfl hx with ⟨pr, hpr, hxpr⟩
  exact Set.mem_iUnion₂.mpr ⟨pr, hpr, hxpr⟩
/-- Unconditional real regional correctness of `nn2pwlOpt`: for every `ReluTIdNetwork`,
`nn2pwlOpt N k` encodes `x ↦ N.eval x k` in the pre-closed regional format on
`McNaughton.unitCube (width 0)`. -/
theorem nn2pwlOpt_isPreClosedRegionalSetFor {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (k : Fin (width (Fin.last (L + 1)))) :
    RegionalSet.IsPreClosedRegionalSetFor (nn2pwlOpt N k) (fun x ↦ N.eval x k) :=
  ⟨fun _ hpr _ hx ↦ nn2pwl_eval_eq_piece N k (nn2pwlOpt_subset_nn2pwl N k hpr) hx,
    nn2pwlOpt_iUnion_eq_unitCube N k,
    (nn2pwl_pairwise_disjoint_cubeInterior N k).mono
      (Finset.coe_subset.mpr (nn2pwlOpt_subset_nn2pwl N k))⟩
/-- When `N` has rational weights and biases (`N.IsRationalNetwork`), every pair in `nn2pwlOpt N k`
has a rational affine piece and a rational cube polyhedron. -/
theorem nn2pwlOpt_isRationalRegionalSet {L : ℕ} {width : Fin (L + 2) → ℕ}
    {N : ReluTIdNetwork L width} (hRat : N.IsRationalNetwork)
    (k : Fin (width (Fin.last (L + 1)))) :
    RegionalSet.IsRationalRegionalSet (nn2pwlOpt N k) :=
  fun pr hpr ↦ nn2pwl_isRationalRegionalSet hRat k pr (nn2pwlOpt_subset_nn2pwl N k hpr)
/-- Complete correctness of `nn2pwlOpt` for rational-weight ReLU–TId neural networks: for each
output node `k`, `nn2pwlOpt N k` is a rational pre-closed regional set encoding `x ↦ N.eval x k`,
which is a rational McNaughton function on `[0, 1]^{width 0}`. -/
theorem nn2pwlOpt_correct {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (hRat : N.IsRationalNetwork)
    (k : Fin (width (Fin.last (L + 1)))) :
    RegionalSet.IsPreClosedRegionalSetFor (nn2pwlOpt N k) (fun x ↦ N.eval x k) ∧
      RegionalSet.IsRationalRegionalSet (nn2pwlOpt N k) ∧
      IsRationalMcNaughton (width 0) (fun x ↦ N.eval x k) :=
  ⟨nn2pwlOpt_isPreClosedRegionalSetFor N k, nn2pwlOpt_isRationalRegionalSet hRat k,
    (nn2pwl_correct N hRat k).2.2⟩

/-! ### Part 5: Boundary Hyperplane Example and End-to-End Synthesis -/

/-- Boundary hyperplane affine map $x \mapsto x_0 + x_1 - 2$ on `Fin 2 → ℝ`, which touches
`[0, 1]^2` only at the corner `![1, 1]` and never meets `interior ([0, 1]^2)`. -/
noncomputable def boundaryHyperplaneExample : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  affinePieceOfCoeffs (-2 : ℝ) ![(1 : ℝ), 1]
/-- Definitional unfolding of `boundaryHyperplaneExample`. -/
theorem boundaryHyperplaneExample_def :
    boundaryHyperplaneExample = affinePieceOfCoeffs (-2 : ℝ) ![(1 : ℝ), 1] := rfl
/-- Pointwise evaluation `boundaryHyperplaneExample x = x 0 + x 1 - 2`. -/
@[simp, grind =] theorem boundaryHyperplaneExample_apply (x : Fin 2 → ℝ) :
    boundaryHyperplaneExample x = x 0 + x 1 - 2 := by
  rw [boundaryHyperplaneExample_def, affinePieceOfCoeffs_apply, Fin.sum_univ_two]; simp; ring
/-- Exact minimum `cubeAffineMin boundaryHyperplaneExample = -2` on `[0, 1]^2`. -/
theorem cubeAffineMin_boundaryHyperplaneExample :
    cubeAffineMin boundaryHyperplaneExample = -2 := by
  rw [cubeAffineMin_def, boundaryHyperplaneExample_apply 0, boundaryHyperplaneExample_def,
    Fin.sum_univ_two, affinePieceOfCoeffs_linear_apply, affinePieceOfCoeffs_linear_apply]
  simp [Pi.single_apply]
/-- Exact maximum `cubeAffineMax boundaryHyperplaneExample = 0` on `[0, 1]^2`. -/
theorem cubeAffineMax_boundaryHyperplaneExample :
    cubeAffineMax boundaryHyperplaneExample = 0 := by
  rw [cubeAffineMax_def, boundaryHyperplaneExample_apply 0, boundaryHyperplaneExample_def,
    Fin.sum_univ_two, affinePieceOfCoeffs_linear_apply, affinePieceOfCoeffs_linear_apply]
  simp [Pi.single_apply]; norm_num
/-- Active sign set of `boundaryHyperplaneExample` is `{.le}` (pruning `.ge`). -/
theorem activeSignSet_boundaryHyperplaneExample :
    activeSignSet boundaryHyperplaneExample = {.le} :=
  activeSignSet_of_max_nonpos cubeAffineMax_boundaryHyperplaneExample.le

/-- Half-space `boundaryHyperplaneExample x ≤ 0` contains the entire `[0, 1]^2`. -/
theorem unitCube_inter_boundaryHyperplaneExample_nonpos_eq :
    {x ∈ McNaughton.unitCube 2 | boundaryHyperplaneExample x ≤ 0} = McNaughton.unitCube 2 := by
  ext x
  simp only [Set.mem_sep_iff, boundaryHyperplaneExample_apply, and_iff_left_iff_imp]
  intro hx; linarith [(hx 0).2, (hx 1).2]
/-- Half-space `0 ≤ boundaryHyperplaneExample x` intersects `[0, 1]^2` in the nonempty boundary
singleton `{![1, 1]}`. -/
theorem unitCube_inter_boundaryHyperplaneExample_nonneg_eq :
    {x ∈ McNaughton.unitCube 2 | 0 ≤ boundaryHyperplaneExample x} = {![1, 1]} := by
  ext x
  simp only [Set.mem_sep_iff, boundaryHyperplaneExample_apply, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hge⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have hx0 : x 0 = 1 := by linarith [(hx 0).2, (hx 1).2]
    have hx1 : x 1 = 1 := by linarith [(hx 0).2, (hx 1).2]
    ext i; fin_cases i <;> [exact hx0; exact hx1]
  · subst hx; refine ⟨fun i ↦ ?_, by norm_num⟩; fin_cases i <;> simp
/-- The boundary intersection `{x ∈ [0, 1]^2 | 0 ≤ boundaryHyperplaneExample x}` has empty
`cubeInterior`. -/
theorem cubeInterior_boundaryHyperplaneExample_nonneg_eq_empty :
    cubeInterior {x ∈ McNaughton.unitCube 2 | 0 ≤ boundaryHyperplaneExample x} = ∅ := by
  rw [unitCube_inter_boundaryHyperplaneExample_nonneg_eq]
  refine cubeInterior_singleton_eq_empty (by decide) fun i ↦ ?_
  fin_cases i <;> simp

/-- Concrete 2-1-1 rational ReLU–TId network with hidden node map $x_0 + x_1 - 2$ and output node
map $y_0$. -/
noncomputable def boundaryPrunedNetwork : ReluTIdNetwork 1 ![2, 1, 1] where
  params :=
    Fin.cases
      (Matrix.of ![![(1 : ℝ), 1]], ![(-2 : ℝ)])
      (Fin.cases (Matrix.of ![![(1 : ℝ)]], ![(0 : ℝ)]) (fun i ↦ Fin.elim0 i))
/-- Pointwise evaluation of the hidden node affine map of `boundaryPrunedNetwork`. -/
theorem boundaryPrunedNetwork_nodeAffine_zero_zero_apply (x : Fin 2 → ℝ) :
    boundaryPrunedNetwork.nodeAffine 0 0 x = boundaryHyperplaneExample x :=
  (boundaryPrunedNetwork.nodeAffine_apply 0 0 x).trans <| by
    change (Matrix.of ![![(1 : ℝ), 1]] *ᵥ x) 0 + (![(-2 : ℝ)] : Fin 1 → ℝ) 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
/-- Hidden node affine map of `boundaryPrunedNetwork` equals `boundaryHyperplaneExample`. -/
theorem boundaryPrunedNetwork_nodeAffine_zero_zero :
    (boundaryPrunedNetwork.nodeAffine 0 0 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) = boundaryHyperplaneExample :=
  DFunLike.ext _ _ boundaryPrunedNetwork_nodeAffine_zero_zero_apply
/-- Output node affine map of `boundaryPrunedNetwork` is coordinate projection `y ↦ y 0`. -/
theorem boundaryPrunedNetwork_nodeAffine_one_zero (y : Fin 1 → ℝ) :
    boundaryPrunedNetwork.nodeAffine 1 0 y = y 0 :=
  (boundaryPrunedNetwork.nodeAffine_apply 1 0 y).trans <| by
    change (Matrix.of ![![(1 : ℝ)]] *ᵥ y) 0 + (![(0 : ℝ)] : Fin 1 → ℝ) 0 = _
    simp [Matrix.mulVec, dotProduct]
/-- `boundaryPrunedNetwork` has rational weights and rational biases. -/
theorem boundaryPrunedNetwork_isRationalNetwork : boundaryPrunedNetwork.IsRationalNetwork := by
  intro i j; fin_cases i
  · fin_cases j
    refine ⟨-2, ![1, 1], fun (x : Fin 2 → ℝ) ↦
      (boundaryPrunedNetwork_nodeAffine_zero_zero_apply x).trans ?_⟩
    rw [boundaryHyperplaneExample_apply]
    change x 0 + x 1 - 2 = ((-2 : ℚ) : ℝ) + ∑ r : Fin 2, ((![1, 1] r : ℚ) : ℝ) * x r
    simp [Fin.sum_univ_two]; ring
  · fin_cases j
    refine ⟨0, ![1], fun (y : Fin 1 → ℝ) ↦ (boundaryPrunedNetwork_nodeAffine_one_zero y).trans ?_⟩
    change y 0 = ((0 : ℚ) : ℝ) + ∑ r : Fin 1, ((![1] r : ℚ) : ℝ) * y r
    simp

/-- On `boundaryPrunedNetwork`, `nn2pwlOpt` strictly prunes nonempty boundary-singleton pairs on
`{![1, 1]}` that remain in `nn2pwlNonempty`, while preserving `IsPreClosedRegionalSetFor`
correctness. -/
theorem nn2pwlOpt_ssubset_nn2pwlNonempty_boundaryPrunedNetwork :
    nn2pwlOpt boundaryPrunedNetwork 0 ⊂ nn2pwlNonempty boundaryPrunedNetwork 0 ∧
      (∃ pr ∈ nn2pwlNonempty boundaryPrunedNetwork 0,
        (SetLike.coe pr.2 : Set (Fin 2 → ℝ)) = {![1, 1]} ∧
          pr ∉ nn2pwlOpt boundaryPrunedNetwork 0) ∧
      RegionalSet.IsPreClosedRegionalSetFor (nn2pwlOpt boundaryPrunedNetwork 0)
        (fun x ↦ boundaryPrunedNetwork.eval x 0) := by
  let σ_ge : HiddenConfig 1 ![2, 1, 1] := fun _ _ ↦ .ge
  let pr_bd := configPair boundaryPrunedNetwork 0 (σ_ge, .between)
  have hcomp_ge_apply (x : Fin 2 → ℝ) :
      compAffineTuple (boundaryPrunedNetwork.nodeAffine (Fin.last 1) 0)
        (configAffine boundaryPrunedNetwork σ_ge (Fin.last 1)) x =
        boundaryHyperplaneExample x :=
    (boundaryPrunedNetwork_nodeAffine_one_zero _).trans
      (boundaryPrunedNetwork_nodeAffine_zero_zero_apply x)
  have hpr_carrier : (SetLike.coe pr_bd.2 : Set (Fin 2 → ℝ)) = {![1, 1]} := by
    ext x
    let x' : Fin ((![2, 1, 1] : Fin 3 → ℕ) 0) → ℝ := x
    change x' ∈ ((CubePolyhedron.unitCube ((![2, 1, 1] : Fin 3 → ℕ) 0)).extend
        (hiddenStepConstraints boundaryPrunedNetwork 0 (σ_ge 0)
          (projAffine ((![2, 1, 1] : Fin 3 → ℕ) 0)))).extend
      (outputConstraints .between
        (compAffineTuple (boundaryPrunedNetwork.nodeAffine (Fin.last 1) 0)
          (configAffine boundaryPrunedNetwork σ_ge (Fin.last 1)))) ↔
      x ∈ ({![1, 1]} : Set (Fin 2 → ℝ))
    rw [CubePolyhedron.mem_extend_iff, CubePolyhedron.mem_extend_iff,
      CubePolyhedron.mem_unitCube_iff, forall_mem_outputConstraints_between]
    rw [← unitCube_inter_boundaryHyperplaneExample_nonneg_eq, Set.mem_sep_iff]
    refine ⟨fun ⟨⟨hcube, _⟩, h0, _⟩ ↦ ⟨hcube, (hcomp_ge_apply x) ▸ h0⟩,
      fun ⟨hcube, hge⟩ ↦ ⟨⟨hcube, ?_⟩, (hcomp_ge_apply x).symm ▸ hge, ?_⟩⟩
    · intro c hc
      rcases mem_hiddenStepConstraints_iff.mp hc with ⟨j, rfl⟩; fin_cases j
      change 0 ≤ boundaryPrunedNetwork.nodeAffine 0 0 x
      rwa [boundaryPrunedNetwork_nodeAffine_zero_zero_apply]
    · exact (hcomp_ge_apply x).symm ▸ by
        rw [boundaryHyperplaneExample_apply]; linarith [(hcube 0).2, (hcube 1).2]
  have hpr_nonempty : pr_bd ∈ nn2pwlNonempty boundaryPrunedNetwork 0 := by
    rw [mem_nn2pwlNonempty_iff]
    refine ⟨(mem_nn2pwl_iff boundaryPrunedNetwork 0).mpr ⟨(σ_ge, .between), rfl⟩, ?_⟩
    change (SetLike.coe pr_bd.2 : Set (Fin 2 → ℝ)).Nonempty
    rw [hpr_carrier]; exact Set.singleton_nonempty ![1, 1]
  have hpr_not_opt : pr_bd ∉ nn2pwlOpt boundaryPrunedNetwork 0 := by
    intro hmem
    let z0 : Fin ((![2, 1, 1] : Fin 3 → ℕ) 0) → ℝ := 0
    have hpiece : pr_bd.1 z0 = -2 :=
      (hcomp_ge_apply 0).trans (by rw [boundaryHyperplaneExample_apply]; norm_num)
    rcases (mem_nn2pwlOptRec_of_lt boundaryPrunedNetwork (by decide : (0 : Fin 2).val < 1)
        (CubePolyhedron.unitCube _) (projAffine _) 0).mp hmem with ⟨bowtie, hbowtie, _, hrec1⟩
    have hb0 : bowtie 0 = .le := by
      have hm := mem_layerActiveSigns_iff.mp hbowtie 0
      change bowtie 0 ∈ activeSignSet (n := 2)
        (boundaryPrunedNetwork.nodeAffine 0 0 : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ) at hm
      rwa [boundaryPrunedNetwork_nodeAffine_zero_zero,
        activeSignSet_boundaryHyperplaneExample, Finset.mem_singleton] at hm
    rcases (mem_nn2pwlOptRec_of_not_lt boundaryPrunedNetwork
        (by decide : ¬ (⟨(0 : Fin 2).val + 1, Nat.succ_lt_succ (by decide)⟩ : Fin 2).val < 1)
        _ _ 0).mp hrec1 with ⟨s, _, hs⟩
    have hfst := congrArg (fun p ↦ p.1 z0) hs
    dsimp only at hfst
    have hhk0 : compAffineTuple
        (boundaryPrunedNetwork.nodeAffine ⟨(0 : Fin 2).val + 1, Nat.succ_lt_succ (by decide)⟩ 0)
        (fun j ↦ scaleByChi (bowtie j)
          (compAffineTuple (boundaryPrunedNetwork.nodeAffine 0 j)
            (projAffine ((![2, 1, 1] : Fin 3 → ℕ) (0 : Fin 2).castSucc)))) z0 = 0 := by
      refine (boundaryPrunedNetwork_nodeAffine_one_zero _).trans ?_
      change scaleByChi (bowtie 0) _ z0 = 0
      rw [hb0, scaleByChi_le, constAffine0_apply]
    cases s <;> simp only [outputPiece_le, outputPiece_between, outputPiece_ge,
      constAffine0_apply, constAffine1_apply] at hfst
    · linarith [hfst, hpiece]
    · have h0eq : (0 : ℝ) = pr_bd.1 z0 := hhk0.symm.trans hfst
      linarith [h0eq, hpiece]
    · linarith [hfst, hpiece]
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨nn2pwlOpt_subset_nn2pwlNonempty _ _,
    fun heq ↦ hpr_not_opt (heq ▸ hpr_nonempty)⟩,
    ⟨pr_bd, hpr_nonempty, hpr_carrier, hpr_not_opt⟩,
    nn2pwlOpt_isPreClosedRegionalSetFor boundaryPrunedNetwork 0⟩

/-- Canonical conversion of a finite `RegionalSet n` into an indexed `RegionalEncoding n Ξ.card`. -/
noncomputable def RegionalSet.toEncoding {n : ℕ} (Ξ : RegionalSet n) :
    RegionalEncoding n Ξ.card where
  piece i := (Ξ.equivFin.symm i).1.1
  region i := (Ξ.equivFin.symm i).1.2
/-- Converting a pre-closed `RegionalSet` via `RegionalSet.toEncoding` yields a pre-closed
`RegionalEncoding`, preserving rationality. -/
theorem RegionalSet.isPreClosedRegionalFor_toEncoding {n : ℕ} {Ξ : RegionalSet n}
    {f : (Fin n → ℝ) → ℝ} (hΞ : RegionalSet.IsPreClosedRegionalSetFor Ξ f) :
    (RegionalSet.toEncoding Ξ).IsPreClosedRegionalFor f ∧
      (RegionalSet.IsRationalRegionalSet Ξ → (RegionalSet.toEncoding Ξ).IsRationalRegional) := by
  let e := Ξ.equivFin.symm
  refine ⟨⟨fun i x hx ↦ hΞ.1 (e i).1 (e i).2 x hx, ?_, fun i j hij ↦ ?_⟩,
    fun hRat ↦ ⟨fun i ↦ (hRat (e i).1 (e i).2).1, fun i ↦ (hRat (e i).1 (e i).2).2⟩⟩
  · ext x; simp only [Set.mem_iUnion, RegionalSet.toEncoding, ← hΞ.2.1]
    exact ⟨fun ⟨i, hxi⟩ ↦ ⟨(e i).1, (e i).2, hxi⟩,
      fun ⟨pr, hpr, hxpr⟩ ↦ ⟨e.symm ⟨pr, hpr⟩, by simpa [e] using hxpr⟩⟩
  · exact hΞ.2.2 (e i).2 (e j).2 fun h ↦ hij (e.injective (Subtype.ext h))

/-- Every output node of a rational ReLU–TId neural network admits a rational closed regional
encoding together with its exact min-max lattice representation on `McNaughton.unitCube`. -/
theorem exists_isClosedRegionalFor_reluTIdNetwork {L : ℕ} {width : Fin (L + 2) → ℕ}
    (N : ReluTIdNetwork L width) (hRat : N.IsRationalNetwork)
    (k : Fin (width (Fin.last (L + 1)))) :
    ∃ (m : ℕ) (E_closed : RegionalEncoding (width 0) m)
      (hne : (Finset.univ : Finset (Fin m)).Nonempty),
      E_closed.IsClosedRegionalFor (fun x ↦ N.eval x k) ∧
        E_closed.IsRationalRegional ∧
        ∀ x ∈ McNaughton.unitCube (width 0),
          N.eval x k = Finset.univ.sup' hne (fun j ↦ E_closed.regionMinFun j x) := by
  rcases RegionalSet.isPreClosedRegionalFor_toEncoding
      (nn2pwlOpt_isPreClosedRegionalSetFor N k) with ⟨hPre, hRatImp⟩
  rcases exists_isClosedRegionalFor_of_isPreClosedRegionalFor hPre with ⟨m, E', hClosed, hRat'⟩
  exact ⟨m, E', hClosed.1.univ_nonempty, hClosed,
    hRat' (hRatImp (nn2pwlOpt_isRationalRegionalSet hRat k)),
    fun x hx ↦ E'.eq_sup'_regionMinFun_of_isClosedRegionalFor hClosed hx⟩

/-- End-to-end synthesis on `exampleNetworkE`: simultaneous verification of rational network and
rational McNaughton properties, `nn2pwl` and `nn2pwlOpt` pre-closed regional correctness, rational
closed regional encoding with min-max lattice formula, and finite-axiom representation modulo
satisfiability in `\text{\L}_\infty\text{-MODSAT}`. -/
theorem exampleNetworkE_full_pipeline :
    (exampleNetworkE.IsRationalNetwork ∧ exampleNetworkE.IsRationalMcNaughtonNetwork) ∧
      ((RegionalSet.IsPreClosedRegionalSetFor (nn2pwl exampleNetworkE 0)
          (fun x ↦ exampleNetworkE.eval x 0) ∧
        RegionalSet.IsRationalRegionalSet (nn2pwl exampleNetworkE 0) ∧
        IsRationalMcNaughton 2 (fun x ↦ exampleNetworkE.eval x 0)) ∧
       (RegionalSet.IsPreClosedRegionalSetFor (nn2pwlOpt exampleNetworkE 0)
          (fun x ↦ exampleNetworkE.eval x 0) ∧
        RegionalSet.IsRationalRegionalSet (nn2pwlOpt exampleNetworkE 0) ∧
        IsRationalMcNaughton 2 (fun x ↦ exampleNetworkE.eval x 0))) ∧
      (∃ (m : ℕ) (E_closed : RegionalEncoding 2 m)
        (hne : (Finset.univ : Finset (Fin m)).Nonempty),
        E_closed.IsClosedRegionalFor (fun x ↦ exampleNetworkE.eval x 0) ∧
          E_closed.IsRationalRegional ∧
          ∀ x ∈ McNaughton.unitCube 2,
            exampleNetworkE.eval x 0 =
              Finset.univ.sup' hne (fun j ↦ E_closed.regionMinFun j x)) ∧
      (∃ (φ : LukFormula ℕ) (Φ : Finset (LukFormula ℕ)),
        RepresentsModSat (fun i : Fin 2 ↦ i.val) φ (Φ : Set (LukFormula ℕ))
          (fun x ↦ exampleNetworkE.eval x 0)) :=
  ⟨⟨exampleNetworkE_isRationalNetwork,
      isRationalMcNaughtonNetwork_of_isRationalNetwork exampleNetworkE_isRationalNetwork⟩,
    ⟨nn2pwl_correct exampleNetworkE exampleNetworkE_isRationalNetwork 0,
      nn2pwlOpt_correct exampleNetworkE exampleNetworkE_isRationalNetwork 0⟩,
    exists_isClosedRegionalFor_reluTIdNetwork exampleNetworkE exampleNetworkE_isRationalNetwork 0,
    exists_representsModSat_reluTIdNetwork exampleNetworkE_isRationalNetwork Fin.val_injective 0⟩

end Papers.arxiv_2506_05834
