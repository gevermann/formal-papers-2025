module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Zhi Fu, Vadim Kaloshin,
   Zhiqiang Li, Carlangelo Liverani, "Normal distribution of Lyapunov exponents of periodic
   orbits for expanding circle maps", arXiv:2511.15662, https://arxiv.org/abs/2511.15662.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15662.Defs
public import PaperLib.Dynamics.Circle.ExpandingConjugacyMME
public import PaperLib.Dynamics.Circle.SmoothExpandingMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Markov Partition, Periodic-Point Count, and Inverse-Branch Contraction

Construction of the canonical $n$-step Markov partition
$\mathbb{P}_n^* = \{I_0, \dots, I_{K^n - 1}\}$ anchored at a fixed point of $f$ for any $C^2$
expanding circle map $f : \mathbb{T} \to \mathbb{T}$ of degree $K = \mathrm{expandingDeg}(f)$,
exact fixed-point classification $\sharp \mathrm{Fix}(f^n) = K^n - 1$ ($\mathbb{P}_n =
\mathbb{P}_n^* \setminus \{\mathfrak{p}^*\}$), partition-sum formula for
`periodicExpectation`, and inverse-branch orbit contraction estimates.

## Main declarations

- `Papers.arxiv_2511_15662.partitionAnchor`, `Papers.arxiv_2511_15662.partitionEndpoint`,
  `Papers.arxiv_2511_15662.partitionInterval`, `Papers.arxiv_2511_15662.partitionPiece`:
  anchored fixed-point base $x_0 \in [0, 1)$, endpoints $a_0 < \dots < a_{K^n} = x_0 + 1$,
  half-open intervals $I_j = [a_j, a_{j+1})$, and pairwise-disjoint circle pieces covering
  $\mathbb{T}$.
- `Papers.arxiv_2511_15662.partitionFixPtLift`, `Papers.arxiv_2511_15662.partitionFixPt`,
  `Papers.arxiv_2511_15662.periodicFixPts_eq_image_fin`,
  `Papers.arxiv_2511_15662.ncard_periodicFixPts`,
  `Papers.arxiv_2511_15662.periodicExpectation_eq_partition_sum`: unique fixed point
  $x_{\mathfrak{p}} \in I_j$ for $j < K^n - 1$, empty fixed-point intersection on the exceptional
  interval $I_{K^n - 1}$ ($\mathfrak{p}^*$), exact cardinality $\sharp\mathrm{Fix}(f^n) = K^n - 1$,
  and partition-sum formula (`eq:object`).
- `Papers.arxiv_2511_15662.partitionInvBranch`,
  `Papers.arxiv_2511_15662.sum_preimage_iterate_eq_partition`,
  `Papers.arxiv_2511_15662.dist_iterate_partitionFixPt_partitionInvBranch_le`:
  $n$-step inverse branches $\varphi_{\mathfrak{p}}$, preimage decomposition into $\mathfrak{p}^*$
  and $\mathbb{P}_n$, and exponential orbit contraction on $\mathbb{R}$, $\mathbb{T}$, and
  $C^1(\mathbb{S}^1)$ observables.

## Source correspondence

- `Normal_distribution_final.tex` (`arXiv:2511.15662`):
  - Section 1: `#Fix(f^n) = K^n - 1` (`ncard_periodicFixPts`,
    `card_periodicFixPts`).
  - Section 2 (`Normal_distribution_final.tex`, lines 958–972): $\mathbb{P}_n^*$,
    $\mathfrak{p}^*$, $\mathbb{P}_n$, $x_{\mathfrak{p}}$, inverse branches
    $\varphi_{\mathfrak{p}}$, and `\label{eq:object}` (`periodicExpectation_eq_partition_sum`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15662

open Dynamics Filter Function Set

section MarkovPartition

private lemma iterate_circleMapLift_eq_add_int_of_fixed {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {x₀ : ℝ} {m : ℤ} (hm : circleMapLift f x₀ = x₀ + m)
    (n : ℕ) : ∃ M : ℤ, (circleMapLift f)^[n] x₀ = x₀ + M := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨m + M * circleMapDegree f, ?_⟩
    rw [iterate_succ_apply', hM, hF.map_add_int_eq_add_mul_degree, ← hF.circleMapDegree_eq, hm]
    push_cast
    ring

private lemma strictMono_iterate_circleMapLift {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) : StrictMono ((circleMapLift f)^[n]) :=
  (strictMono_of_one_lt_deriv hf.one_lt_deriv_circleMapLift).iterate n

private lemma bijective_iterate_circleMapLift {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) : Bijective ((circleMapLift f)^[n]) :=
  (bijective_of_one_lt_deriv hf.one_lt_deriv_circleMapLift).iterate n

private lemma strictMono_inv_iterate_circleMapLift {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    StrictMono (expandingCircleLiftInv ((circleMapLift f)^[n])) := fun y₁ y₂ hy ↦ by
  by_contra! hle
  have hmono := (strictMono_iterate_circleMapLift hf n).monotone hle
  have hr : ∀ y : ℝ,
      (circleMapLift f)^[n] (expandingCircleLiftInv ((circleMapLift f)^[n]) y) = y := fun y ↦ by
    rw [expandingCircleLiftInv_def]
    exact rightInverse_invFun (bijective_iterate_circleMapLift hf n).2 y
  rw [hr y₂, hr y₁] at hmono
  linarith

private lemma strictMono_iterate_circleMapLift_sub_id {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    StrictMono (fun x : ℝ ↦ (circleMapLift f)^[n] x - x) := by
  have hFn := (isCircleMapLift_circleMapLift hf.continuous).iterate n
  have hderiv : ∀ x : ℝ, 1 < deriv ((circleMapLift f)^[n]) x :=
    (hf.iterate hn).one_lt_deriv_of_isCircleMapLift hFn
  have hdiff : Differentiable ℝ ((circleMapLift f)^[n]) := fun t ↦ by
    by_contra hnd
    linarith [deriv_zero_of_not_differentiableAt hnd, hderiv t]
  intro x y hxy
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope ((circleMapLift f)^[n])
    (deriv ((circleMapLift f)^[n])) hxy
    (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdiff t).hasDerivAt)
  have hmul : deriv ((circleMapLift f)^[n]) c * (y - x) =
      (circleMapLift f)^[n] y - (circleMapLift f)^[n] x := by
    rw [hc]
    exact div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'
  nlinarith [hderiv c, sub_pos.mpr hxy]

/-- Existence of a real fixed-lift point $x_0 \in [0, 1)$ satisfying
`circleMapLift f x₀ = x₀ + m` for some integer $m$. -/
theorem exists_fixedLift_mem_Ico {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ x₀ ∈ Ico (0 : ℝ) 1, ∃ m : ℤ, circleMapLift f x₀ = x₀ + m := by
  let F := circleMapLift f
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hdeg1 : F 1 = F 0 + (expandingDeg f : ℝ) := by
    dsimp only [F]
    rw [show (1 : ℝ) = 0 + 1 by ring, hF.map_add_one_eq_add_degree, ← hF.circleMapDegree_eq,
      ← hf.coe_expandingDeg]
    norm_cast
  let g : ℝ → ℝ := fun x ↦ F x - x
  have hg_cont : Continuous g := hF.continuous_lift.sub continuous_id
  have hK : (2 : ℝ) ≤ expandingDeg f := by exact_mod_cast hf.two_le_expandingDeg
  let m : ℤ := ⌈g 0⌉
  have hm_ge : g 0 ≤ (m : ℝ) := Int.le_ceil _
  have hm_lt : (m : ℝ) < g 0 + 1 := Int.ceil_lt_add_one _
  have hg1 : g 0 + 1 ≤ g 1 := by dsimp [g]; linarith
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn
    ⟨hm_ge, hm_lt.le.trans hg1⟩
  have hx₀_lt : x₀ < 1 := lt_of_le_of_ne hx₀.2 fun h1 ↦ by
    rw [h1] at hx₀_eq
    linarith
  exact ⟨x₀, ⟨hx₀.1, hx₀_lt⟩, m, by dsimp [g] at hx₀_eq; linarith⟩

/-- Base real fixed-lift point $x_0 \in [0, 1)$ of a $C^2$ expanding circle map $f$ satisfying
$\tilde{f}(x_0) = x_0 + m$ for some $m \in \mathbb{Z}$, and $0$ otherwise. -/
noncomputable def partitionAnchor (f : UnitAddCircle → UnitAddCircle) : ℝ :=
  @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
    (fun hf ↦ Classical.choose (exists_fixedLift_mem_Ico hf)) (fun _ ↦ 0)

/-- Definitional equality for `partitionAnchor`. -/
lemma partitionAnchor_def (f : UnitAddCircle → UnitAddCircle) :
    partitionAnchor f =
      @dite _ (IsExpandingCircleMap 2 f) (Classical.propDecidable _)
        (fun hf ↦ Classical.choose (exists_fixedLift_mem_Ico hf)) (fun _ ↦ 0) := by rfl

/-- On any map that is not $C^2$ expanding, `partitionAnchor f = 0`. -/
theorem partitionAnchor_of_not {f : UnitAddCircle → UnitAddCircle}
    (hf : ¬ IsExpandingCircleMap 2 f) : partitionAnchor f = 0 := by
  rw [partitionAnchor_def, dite_eq_right_of_eq_false (eq_false hf)]

/-- For a $C^2$ expanding circle map $f$, `partitionAnchor f` lies in $[0, 1)$. -/
theorem partitionAnchor_mem_Ico {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) : partitionAnchor f ∈ Ico (0 : ℝ) 1 := by
  rw [partitionAnchor_def, dite_eq_left_of_eq_true (eq_true hf)]
  exact (Classical.choose_spec (exists_fixedLift_mem_Ico hf)).1

/-- For a $C^2$ expanding circle map $f$, `circleMapLift f (partitionAnchor f) = partitionAnchor f +
m` for some $m \in \mathbb{Z}$. -/
theorem exists_int_circleMapLift_partitionAnchor {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    ∃ m : ℤ, circleMapLift f (partitionAnchor f) = partitionAnchor f + m := by
  rw [partitionAnchor_def, dite_eq_left_of_eq_true (eq_true hf)]
  exact (Classical.choose_spec (exists_fixedLift_mem_Ico hf)).2

/-- For every $n \in \mathbb{N}$, `(circleMapLift f)^[n] (partitionAnchor f) = partitionAnchor f +
M` for some $M \in \mathbb{Z}$. -/
theorem exists_int_iterate_circleMapLift_partitionAnchor {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    ∃ M : ℤ, (circleMapLift f)^[n] (partitionAnchor f) = partitionAnchor f + M := by
  obtain ⟨m, hm⟩ := exists_int_circleMapLift_partitionAnchor hf
  exact iterate_circleMapLift_eq_add_int_of_fixed hf hm n

/-- The circle projection of `partitionAnchor f` is fixed by $f$. -/
theorem map_coe_partitionAnchor {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) :
    f (partitionAnchor f : UnitAddCircle) = (partitionAnchor f : UnitAddCircle) := by
  obtain ⟨m, hm⟩ := exists_int_circleMapLift_partitionAnchor hf
  rw [← (isCircleMapLift_circleMapLift hf.continuous).semiconj, hm]
  exact UnitAddCircle.coe_add_int _ m

/-- The circle projection of `partitionAnchor f` is fixed by every iterate $f^n$. -/
theorem iterate_coe_partitionAnchor {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    f^[n] (partitionAnchor f : UnitAddCircle) = (partitionAnchor f : UnitAddCircle) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, map_coe_partitionAnchor hf]

/-- Partition endpoints $a_j = (\tilde{f}^n)^{-1}(\tilde{f}^n(x_0) + j)$ defining the $n$-step
Markov partition $\mathbb{P}_n^*$. -/
noncomputable def partitionEndpoint (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) : ℝ :=
  expandingCircleLiftInv ((circleMapLift f)^[n])
    ((circleMapLift f)^[n] (partitionAnchor f) + j)

/-- Definitional equality for `partitionEndpoint`. -/
lemma partitionEndpoint_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    partitionEndpoint f n = fun j : ℕ ↦
      expandingCircleLiftInv ((circleMapLift f)^[n])
        ((circleMapLift f)^[n] (partitionAnchor f) + j) := by rfl

/-- Pointwise evaluation of `partitionEndpoint`. -/
@[simp, grind =] lemma partitionEndpoint_apply (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    partitionEndpoint f n j =
      expandingCircleLiftInv ((circleMapLift f)^[n])
        ((circleMapLift f)^[n] (partitionAnchor f) + j) := by rfl

/-- Forward-lift evaluation at a partition endpoint:
`(circleMapLift f)^[n] (partitionEndpoint f n j) = (circleMapLift f)^[n] (partitionAnchor f) + j`.
-/
theorem iterate_circleMapLift_partitionEndpoint {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) :
    (circleMapLift f)^[n] (partitionEndpoint f n j) =
      (circleMapLift f)^[n] (partitionAnchor f) + j := by
  rw [partitionEndpoint_apply, expandingCircleLiftInv_def]
  exact rightInverse_invFun (bijective_iterate_circleMapLift hf n).2 _

/-- Initial endpoint $a_0 = x_0$. -/
theorem partitionEndpoint_zero {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    partitionEndpoint f n 0 = partitionAnchor f := by
  rw [partitionEndpoint_apply, Nat.cast_zero, add_zero, expandingCircleLiftInv_def]
  exact leftInverse_invFun (bijective_iterate_circleMapLift hf n).1 _

/-- Terminal endpoint $a_{K^n} = x_0 + 1$. -/
theorem partitionEndpoint_deg_pow {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    partitionEndpoint f n (expandingDeg f ^ n) = partitionAnchor f + 1 := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have h0 := partitionEndpoint_zero hf n
  rw [partitionEndpoint_apply, Nat.cast_zero, add_zero] at h0
  rw [partitionEndpoint_apply, Nat.cast_pow,
    expandingCircleLiftInv_iterate_add_degree_pow hf hF n, h0]

/-- Strict monotonicity of the partition endpoints $j \mapsto a_j$. -/
theorem strictMono_partitionEndpoint {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) : StrictMono (partitionEndpoint f n) :=
  fun j₁ j₂ hj ↦ (strictMono_inv_iterate_circleMapLift hf n)
    (by linarith [(by exact_mod_cast hj : (j₁ : ℝ) < j₂)])

/-- Every partition endpoint projects to `(partitionAnchor f : UnitAddCircle)` under $f^n$. -/
theorem coe_iterate_partitionEndpoint {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) :
    f^[n] ((partitionEndpoint f n j : ℝ) : UnitAddCircle) =
      (partitionAnchor f : UnitAddCircle) := by
  have hFn := (isCircleMapLift_circleMapLift hf.continuous).iterate n
  rw [← hFn.semiconj, iterate_circleMapLift_partitionEndpoint hf n j,
    show (partitionAnchor f : UnitAddCircle) =
      ((circleMapLift f)^[n] (partitionAnchor f) : UnitAddCircle) by
      rw [hFn.semiconj, iterate_coe_partitionAnchor hf n]]
  simpa using UnitAddCircle.coe_add_int ((circleMapLift f)^[n] (partitionAnchor f)) j

/-- Partition endpoints for $j < K^n$ lie in $[x_0, x_0 + 1)$. -/
theorem partitionEndpoint_mem_Ico {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) {j : ℕ} (hj : j < expandingDeg f ^ n) :
    partitionEndpoint f n j ∈ Ico (partitionAnchor f) (partitionAnchor f + 1) := by
  refine ⟨?_, ?_⟩
  · rw [← partitionEndpoint_zero hf n]
    exact (strictMono_partitionEndpoint hf n).monotone (Nat.zero_le j)
  · rw [← partitionEndpoint_deg_pow hf n]
    exact strictMono_partitionEndpoint hf n hj

/-- Partition endpoints for $j \le K^n$ lie in $[x_0, x_0 + 1]$. -/
theorem partitionEndpoint_mem_Icc {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) {j : ℕ} (hj : j ≤ expandingDeg f ^ n) :
    partitionEndpoint f n j ∈ Icc (partitionAnchor f) (partitionAnchor f + 1) := by
  refine ⟨?_, ?_⟩
  · rw [← partitionEndpoint_zero hf n]
    exact (strictMono_partitionEndpoint hf n).monotone (Nat.zero_le j)
  · rw [← partitionEndpoint_deg_pow hf n]
    exact (strictMono_partitionEndpoint hf n).monotone hj

/-- Real half-open Markov partition interval $I_j = [a_j, a_{j+1})$. -/
noncomputable def partitionInterval (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) : Set ℝ :=
  Ico (partitionEndpoint f n j) (partitionEndpoint f n (j + 1))

/-- Definitional equality for `partitionInterval`. -/
lemma partitionInterval_def (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    partitionInterval f n j =
      Ico (partitionEndpoint f n j) (partitionEndpoint f n (j + 1)) := by rfl

/-- Membership characterization for `partitionInterval`. -/
@[simp, grind =] lemma mem_partitionInterval_iff (f : UnitAddCircle → UnitAddCircle)
    (n j : ℕ) (x : ℝ) :
    x ∈ partitionInterval f n j ↔
      partitionEndpoint f n j ≤ x ∧ x < partitionEndpoint f n (j + 1) := by rfl

/-- For $j < K^n$, `partitionInterval f n j` lies inside $[x_0, x_0 + 1)$. -/
theorem partitionInterval_subset_Ico {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) {j : ℕ} (hj : j < expandingDeg f ^ n) :
    partitionInterval f n j ⊆ Ico (partitionAnchor f) (partitionAnchor f + 1) := fun _ hx ↦
  ⟨(partitionEndpoint_mem_Ico hf n hj).1.trans hx.1,
    hx.2.trans_le (partitionEndpoint_mem_Icc hf n hj).2⟩

/-- Real partition intervals `partitionInterval f n j` are pairwise disjoint for $j \in \mathbb{N}$.
-/
theorem pairwise_disjoint_partitionInterval {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    Pairwise (fun j₁ j₂ : ℕ ↦ Disjoint (partitionInterval f n j₁) (partitionInterval f n j₂)) := by
  have hlt : ∀ {j₁ j₂ : ℕ}, j₁ < j₂ →
      Disjoint (partitionInterval f n j₁) (partitionInterval f n j₂) := fun {j₁ j₂} h ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      not_le_of_gt hx₁.2 (((strictMono_partitionEndpoint hf n).monotone h).trans hx₂.1)
  intro j₁ j₂ hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- The $K^n$ real partition intervals cover $[x_0, x_0 + 1)$. -/
theorem iUnion_partitionInterval {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    (⋃ j : Fin (expandingDeg f ^ n), partitionInterval f n j.1) =
      Ico (partitionAnchor f) (partitionAnchor f + 1) := by
  have hstep : ∀ (I : ℕ → Set ℝ) (m : ℕ),
      (⋃ j : Fin (m + 1), I j.1) = (⋃ j : Fin m, I j.1) ∪ I m := fun I m ↦ by
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_iff]
    constructor
    · rintro ⟨j, hj, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact Or.inl ⟨j, h, hx⟩
      · exact Or.inr hx
    · rintro (⟨j, hj, hx⟩ | hx)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
      · exact ⟨m, Nat.lt_succ_self m, hx⟩
  have hsub : ∀ m : ℕ, (⋃ j : Fin m, partitionInterval f n j.1) =
      Ico (partitionEndpoint f n 0) (partitionEndpoint f n m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hstep (fun j ↦ partitionInterval f n j) m, ih, partitionInterval_def]
      exact Ico_union_Ico_eq_Ico
        ((strictMono_partitionEndpoint hf n).monotone (Nat.zero_le m))
        ((strictMono_partitionEndpoint hf n).monotone (Nat.le_succ m))
  rw [hsub (expandingDeg f ^ n), partitionEndpoint_zero hf n, partitionEndpoint_deg_pow hf n]

/-- Total-length identity $\sum_{j=0}^{K^n - 1} (a_{j+1} - a_j) = 1$. -/
theorem sum_partitionEndpoint_sub {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    ∑ j : Fin (expandingDeg f ^ n),
        (partitionEndpoint f n (j.1 + 1) - partitionEndpoint f n j.1) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ partitionEndpoint f n (j + 1) - partitionEndpoint f n j),
    Finset.sum_range_sub (partitionEndpoint f n), partitionEndpoint_deg_pow hf n,
    partitionEndpoint_zero hf n, add_sub_cancel_left]

/-- Circle projection $\mathfrak{p}_j = e(I_j) \subseteq \mathbb{T}$ of the $j$-th Markov
partition interval. -/
noncomputable def partitionPiece (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' partitionInterval f n j

/-- Definitional equality for `partitionPiece`. -/
lemma partitionPiece_def (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    partitionPiece f n j = ((↑) : ℝ → UnitAddCircle) '' partitionInterval f n j := by rfl

/-- Membership characterization for `partitionPiece`. -/
@[simp, grind =] lemma mem_partitionPiece_iff (f : UnitAddCircle → UnitAddCircle)
    (n j : ℕ) (p : UnitAddCircle) :
    p ∈ partitionPiece f n j ↔ ∃ x ∈ partitionInterval f n j, (x : UnitAddCircle) = p := by rfl

/-- The $K^n$ circle partition pieces are pairwise disjoint. -/
theorem pairwise_disjoint_partitionPiece {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    Pairwise (fun j₁ j₂ : Fin (expandingDeg f ^ n) ↦
      Disjoint (partitionPiece f n j₁.1) (partitionPiece f n j₂.1)) := by
  intro j₁ j₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
  have hinj := UnitAddCircle.injOn_coe_Ico (partitionAnchor f)
    (partitionInterval_subset_Ico hf n j₁.isLt hx₁)
    (partitionInterval_subset_Ico hf n j₂.isLt hx₂) heq.symm
  exact Set.disjoint_left.mp
    (pairwise_disjoint_partitionInterval hf n (Fin.val_ne_of_ne hne)) hx₁ (hinj ▸ hx₂)

/-- The $K^n$ circle partition pieces cover `UnitAddCircle`. -/
theorem iUnion_partitionPiece {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) :
    (⋃ j : Fin (expandingDeg f ^ n), partitionPiece f n j.1) = univ := by
  simp_rw [partitionPiece_def]
  rw [← image_iUnion, iUnion_partitionInterval hf n, AddCircle.coe_image_Ico_eq 1]

end MarkovPartition

section PeriodicPointsClassification

/-- Existence and uniqueness of a period-$n$ fixed-point lift inside each non-exceptional
Markov partition interval `partitionInterval f n j` ($j < K^n - 1$). -/
theorem exists_unique_fixPt_in_partitionInterval {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j < expandingDeg f ^ n - 1) :
    ∃! x : ℝ, x ∈ partitionInterval f n j ∧ (x : UnitAddCircle) ∈ periodicFixPts f n := by
  have hjK : j < expandingDeg f ^ n := lt_of_lt_of_le hj (Nat.sub_le _ _)
  have hj1K : j + 1 < expandingDeg f ^ n := by omega
  obtain ⟨M, hM⟩ := exists_int_iterate_circleMapLift_partitionAnchor hf n
  have hFn := (isCircleMapLift_circleMapLift hf.continuous).iterate n
  let g : ℝ → ℝ := fun x ↦ (circleMapLift f)^[n] x - x
  have hg_mono : StrictMono g := strictMono_iterate_circleMapLift_sub_id hf hn
  have hg_cont : Continuous g := hFn.continuous_lift.sub continuous_id
  let a := partitionEndpoint f n j
  let b := partitionEndpoint f n (j + 1)
  have hb_mem : b ∈ Ico (partitionAnchor f) (partitionAnchor f + 1) :=
    partitionEndpoint_mem_Ico hf n hj1K
  have hb_eq : g b = (M : ℝ) + j + 1 - (b - partitionAnchor f) := by
    dsimp [g, b]
    rw [iterate_circleMapLift_partitionEndpoint hf n (j + 1), hM, Nat.cast_add, Nat.cast_one]
    ring
  have hgb_gt : (M : ℝ) + j < g b := by linarith [hb_eq, hb_mem.2]
  have hgb_lt : g b < (M : ℝ) + j + 1 := by
    have hb_gt : partitionAnchor f < b := by
      rw [← partitionEndpoint_zero hf n]
      exact strictMono_partitionEndpoint hf n (Nat.succ_pos j)
    linarith [hb_eq]
  have hga_le : g a ≤ (M : ℝ) + j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · dsimp [g, a]
      rw [partitionEndpoint_zero hf n, hM]
      simp
    · have ha_gt : partitionAnchor f < a := by
        rw [← partitionEndpoint_zero hf n]
        exact strictMono_partitionEndpoint hf n hj0
      dsimp [g, a]
      rw [iterate_circleMapLift_partitionEndpoint hf n j, hM]
      linarith
  have hga_gt : (M : ℝ) + j - 1 < g a := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · dsimp [g, a]
      rw [partitionEndpoint_zero hf n, hM]
      simp
    · have ha_mem := partitionEndpoint_mem_Ico hf n hjK
      dsimp [g, a]
      rw [iterate_circleMapLift_partitionEndpoint hf n j, hM]
      linarith [ha_mem.2]
  have hab : a ≤ b := (strictMono_partitionEndpoint hf n).monotone (Nat.le_succ j)
  obtain ⟨x, hx_Icc, hgx⟩ := intermediate_value_Icc hab hg_cont.continuousOn
    ⟨hga_le, hgb_gt.le⟩
  have hx_lt : x < b := lt_of_le_of_ne hx_Icc.2 fun hxb ↦ by rw [hxb] at hgx; linarith
  have hx_fix : (x : UnitAddCircle) ∈ periodicFixPts f n := by
    rw [mem_periodicFixPts_iff, ← hFn.semiconj x]
    exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨M + j, by push_cast; exact hgx⟩
  refine ⟨x, ⟨⟨hx_Icc.1, hx_lt⟩, hx_fix⟩, ?_⟩
  rintro y ⟨hy_int, hy_fix⟩
  rw [mem_periodicFixPts_iff, ← hFn.semiconj y] at hy_fix
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp hy_fix
  have hgy_ge : g a ≤ g y := hg_mono.monotone hy_int.1
  have hgy_lt : g y < g b := hg_mono hy_int.2
  have hk_gt_r : (M : ℝ) + (j : ℝ) - 1 < (k : ℝ) := by linarith [hk, hga_gt, hgy_ge]
  have hk_lt_r : (k : ℝ) < (M : ℝ) + (j : ℝ) + 1 := by linarith [hk, hgb_lt, hgy_lt]
  have hk_gt : M + (j : ℤ) - 1 < k := by
    exact_mod_cast (by push_cast; exact hk_gt_r : ((M + (j : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ))
  have hk_lt : k < M + (j : ℤ) + 1 := by
    exact_mod_cast (by push_cast; exact hk_lt_r : (k : ℝ) < ((M + (j : ℤ) + 1 : ℤ) : ℝ))
  have hk_eq : k = M + (j : ℤ) := by omega
  exact hg_mono.injective (by dsimp [g]; rw [hk, hk_eq]; push_cast; linarith [hgx])

/-- On the exceptional interval $I_{K^n - 1}$, the lift displacement $\tilde{f}^n(x) - x$ lies
strictly between consecutive integers $M_n + K^n - 2$ and $M_n + K^n - 1$. -/
theorem iterate_circleMapLift_sub_mem_Ioo_exceptional {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {M : ℤ}
    (hM : (circleMapLift f)^[n] (partitionAnchor f) = partitionAnchor f + M)
    {x : ℝ} (hx : x ∈ partitionInterval f n (expandingDeg f ^ n - 1)) :
    (circleMapLift f)^[n] x - x ∈
      Ioo ((M : ℝ) + ((expandingDeg f ^ n : ℕ) : ℝ) - 2)
        ((M : ℝ) + ((expandingDeg f ^ n : ℕ) : ℝ) - 1) := by
  have h2n : 2 ≤ 2 ^ n := by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hn
  have hK : 2 ≤ expandingDeg f ^ n := h2n.trans (Nat.pow_le_pow_left hf.two_le_expandingDeg n)
  have hm1_lt : expandingDeg f ^ n - 1 < expandingDeg f ^ n := by omega
  have ha_mem : partitionEndpoint f n (expandingDeg f ^ n - 1) ∈
      Ico (partitionAnchor f) (partitionAnchor f + 1) :=
    partitionEndpoint_mem_Ico hf n hm1_lt
  have hF := isCircleMapLift_circleMapLift hf.continuous
  have hFn := hF.iterate n
  let g : ℝ → ℝ := fun t ↦ (circleMapLift f)^[n] t - t
  have hg_mono := strictMono_iterate_circleMapLift_sub_id hf hn
  have hga : (M : ℝ) + ((expandingDeg f ^ n : ℕ) : ℝ) - 2 <
      g (partitionEndpoint f n (expandingDeg f ^ n - 1)) := by
    dsimp [g]
    rw [iterate_circleMapLift_partitionEndpoint hf n (expandingDeg f ^ n - 1), hM,
      Nat.cast_sub (by omega : 1 ≤ expandingDeg f ^ n), Nat.cast_one]
    linarith [ha_mem.2]
  have hgb : g (partitionEndpoint f n ((expandingDeg f ^ n - 1) + 1)) =
      (M : ℝ) + ((expandingDeg f ^ n : ℕ) : ℝ) - 1 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ expandingDeg f ^ n),
      partitionEndpoint_deg_pow hf n]
    dsimp [g]
    rw [hFn.map_add_one_eq_add_degree, hF.circleLiftDegree_iterate n,
      ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg, hM]
    push_cast
    ring
  rw [mem_partitionInterval_iff] at hx
  exact ⟨hga.trans_le (hg_mono.monotone hx.1), (hg_mono hx.2).trans_eq hgb⟩

/-- No point in the exceptional Markov interval $I_{K^n - 1}$ ($\mathfrak{p}^*$) projects to
`periodicFixPts f n`. -/
theorem not_coe_mem_periodicFixPts_of_mem_exceptional {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ partitionInterval f n (expandingDeg f ^ n - 1)) :
    (x : UnitAddCircle) ∉ periodicFixPts f n := by
  intro hfix
  obtain ⟨M, hM⟩ := exists_int_iterate_circleMapLift_partitionAnchor hf n
  have hIoo := iterate_circleMapLift_sub_mem_Ioo_exceptional hf hn hM hx
  have hFn := (isCircleMapLift_circleMapLift hf.continuous).iterate n
  rw [mem_periodicFixPts_iff, ← hFn.semiconj x] at hfix
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp hfix
  have hk_gt_r : (M : ℝ) + ((expandingDeg f ^ n : ℕ) : ℝ) - 2 < (k : ℝ) := by
    linarith [hk, hIoo.1]
  have hk_lt_r : (k : ℝ) < (M : ℝ) + ((expandingDeg f ^ n : ℕ) : ℝ) - 1 := by
    linarith [hk, hIoo.2]
  push_cast at hk_gt_r hk_lt_r
  have hk_gt : M + ((expandingDeg f ^ n : ℕ) : ℤ) - 2 < k := by
    exact_mod_cast (by push_cast; exact hk_gt_r :
      ((M + ((expandingDeg f ^ n : ℕ) : ℤ) - 2 : ℤ) : ℝ) < (k : ℝ))
  have hk_lt : k < M + ((expandingDeg f ^ n : ℕ) : ℤ) - 1 := by
    exact_mod_cast (by push_cast; exact hk_lt_r :
      (k : ℝ) < ((M + ((expandingDeg f ^ n : ℕ) : ℤ) - 1 : ℤ) : ℝ))
  omega

/-- Unique lift $x_{\mathfrak{p}} \in I_j$ of the period-$n$ fixed point in the non-exceptional
Markov interval $I_j$ ($j < K^n - 1$), and $0$ otherwise. -/
noncomputable def partitionFixPtLift (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) : ℝ :=
  @dite _ (IsExpandingCircleMap 2 f ∧ 1 ≤ n ∧ j < expandingDeg f ^ n - 1)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_unique_fixPt_in_partitionInterval h.1 h.2.1 h.2.2).exists)
    (fun _ ↦ 0)

/-- Definitional equality for `partitionFixPtLift`. -/
lemma partitionFixPtLift_def (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    partitionFixPtLift f n j =
      @dite _ (IsExpandingCircleMap 2 f ∧ 1 ≤ n ∧ j < expandingDeg f ^ n - 1)
        (Classical.propDecidable _)
        (fun h ↦
          Classical.choose (exists_unique_fixPt_in_partitionInterval h.1 h.2.1 h.2.2).exists)
        (fun _ ↦ 0) := by rfl

/-- When `IsExpandingCircleMap 2 f`, $1 \le n$, and $j < K^n - 1$, `partitionFixPtLift f n j`
belongs to `partitionInterval f n j`. -/
theorem partitionFixPtLift_mem_interval {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j < expandingDeg f ^ n - 1) :
    partitionFixPtLift f n j ∈ partitionInterval f n j := by
  have hcond : IsExpandingCircleMap 2 f ∧ 1 ≤ n ∧ j < expandingDeg f ^ n - 1 := ⟨hf, hn, hj⟩
  rw [partitionFixPtLift_def, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (Classical.choose_spec
    (exists_unique_fixPt_in_partitionInterval hcond.1 hcond.2.1 hcond.2.2).exists).1

/-- When `IsExpandingCircleMap 2 f`, $1 \le n$, and $j < K^n - 1$, `partitionFixPtLift f n j` lies
in $[x_0, x_0 + 1)$. -/
theorem partitionFixPtLift_mem_Ico {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j < expandingDeg f ^ n - 1) :
    partitionFixPtLift f n j ∈ Ico (partitionAnchor f) (partitionAnchor f + 1) :=
  partitionInterval_subset_Ico hf n (lt_of_lt_of_le hj (Nat.sub_le _ _))
    (partitionFixPtLift_mem_interval hf hn hj)

/-- Circle projection $x_{\mathfrak{p}} \in \mathbb{T}$ of `partitionFixPtLift f n j`. -/
noncomputable def partitionFixPt (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    UnitAddCircle :=
  (partitionFixPtLift f n j : UnitAddCircle)

/-- Definitional equality for `partitionFixPt`. -/
lemma partitionFixPt_def (f : UnitAddCircle → UnitAddCircle) (n : ℕ) :
    partitionFixPt f n = fun j ↦ (partitionFixPtLift f n j : UnitAddCircle) := by rfl

/-- Pointwise evaluation of `partitionFixPt`. -/
@[simp, grind =] lemma partitionFixPt_apply (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    partitionFixPt f n j = (partitionFixPtLift f n j : UnitAddCircle) := by rfl

/-- `partitionFixPt f n j` belongs to `partitionPiece f n j`. -/
theorem partitionFixPt_mem_piece {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j < expandingDeg f ^ n - 1) :
    partitionFixPt f n j ∈ partitionPiece f n j :=
  ⟨partitionFixPtLift f n j, partitionFixPtLift_mem_interval hf hn hj, rfl⟩

/-- `partitionFixPt f n j` belongs to `periodicFixPts f n`. -/
theorem partitionFixPt_mem_periodicFixPts {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j < expandingDeg f ^ n - 1) :
    partitionFixPt f n j ∈ periodicFixPts f n := by
  have hcond : IsExpandingCircleMap 2 f ∧ 1 ≤ n ∧ j < expandingDeg f ^ n - 1 := ⟨hf, hn, hj⟩
  rw [partitionFixPt_apply, partitionFixPtLift_def, dite_eq_left_of_eq_true (eq_true hcond)]
  exact (Classical.choose_spec
    (exists_unique_fixPt_in_partitionInterval hcond.1 hcond.2.1 hcond.2.2).exists).2

/-- Uniqueness of the period-$n$ fixed-point lift inside `partitionInterval f n j`. -/
theorem eq_partitionFixPtLift_of_mem_interval {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j < expandingDeg f ^ n - 1) {x : ℝ}
    (hx : x ∈ partitionInterval f n j) (hfix : (x : UnitAddCircle) ∈ periodicFixPts f n) :
    x = partitionFixPtLift f n j :=
  (exists_unique_fixPt_in_partitionInterval hf hn hj).unique ⟨hx, hfix⟩
    ⟨partitionFixPtLift_mem_interval hf hn hj, partitionFixPt_mem_periodicFixPts hf hn hj⟩

/-- Exact lift displacement `(circleMapLift f)^[n] (partitionFixPtLift f n j) -
partitionFixPtLift f n j = M_n + j`. -/
theorem iterate_circleMapLift_partitionFixPtLift_sub {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j < expandingDeg f ^ n - 1) {M : ℤ}
    (hM : (circleMapLift f)^[n] (partitionAnchor f) = partitionAnchor f + M) :
    (circleMapLift f)^[n] (partitionFixPtLift f n j) - partitionFixPtLift f n j =
      (M : ℝ) + j := by
  have hFn := (isCircleMapLift_circleMapLift hf.continuous).iterate n
  have hfix := partitionFixPt_mem_periodicFixPts hf hn hj
  rw [partitionFixPt_apply, mem_periodicFixPts_iff, ← hFn.semiconj] at hfix
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mp hfix
  have hmem := partitionFixPtLift_mem_interval hf hn hj
  rw [mem_partitionInterval_iff] at hmem
  have hmono := strictMono_iterate_circleMapLift hf n
  have hlo : (circleMapLift f)^[n] (partitionAnchor f) + j ≤
      (circleMapLift f)^[n] (partitionFixPtLift f n j) := by
    rw [← iterate_circleMapLift_partitionEndpoint hf n j]
    exact hmono.monotone hmem.1
  have hhi : (circleMapLift f)^[n] (partitionFixPtLift f n j) <
      (circleMapLift f)^[n] (partitionAnchor f) + (j + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← iterate_circleMapLift_partitionEndpoint hf n (j + 1)]
    exact hmono hmem.2
  have hx_mem := partitionFixPtLift_mem_Ico hf hn hj
  have hk_gt_r : (M : ℝ) + (j : ℝ) - 1 < (k : ℝ) := by linarith [hk, hlo, hM, hx_mem.2]
  have hk_lt_r : (k : ℝ) < (M : ℝ) + (j : ℝ) + 1 := by linarith [hk, hhi, hM, hx_mem.1]
  have hk_gt : M + (j : ℤ) - 1 < k := by
    exact_mod_cast (by push_cast; exact hk_gt_r : ((M + (j : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ))
  have hk_lt : k < M + (j : ℤ) + 1 := by
    exact_mod_cast (by push_cast; exact hk_lt_r : (k : ℝ) < ((M + (j : ℤ) + 1 : ℤ) : ℝ))
  have hk_eq : k = M + (j : ℤ) := by omega
  rw [hk, hk_eq]
  push_cast
  ring

/-- Injectivity of $j \mapsto x_{\mathfrak{p}_j}$ on `Fin (K^n - 1)`. -/
theorem injective_partitionFixPt {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    Injective (fun j : Fin (expandingDeg f ^ n - 1) ↦ partitionFixPt f n j.1) := by
  intro j₁ j₂ heq
  change partitionFixPt f n j₁.1 = partitionFixPt f n j₂.1 at heq
  by_contra hne
  have hne_fin : Fin.castLE (Nat.sub_le _ _) j₁ ≠ Fin.castLE (Nat.sub_le _ _) j₂ :=
    (Fin.castLE_injective (Nat.sub_le _ _)).ne hne
  have hdisj := pairwise_disjoint_partitionPiece hf n hne_fin
  simp only [Fin.val_castLE] at hdisj
  exact Set.disjoint_left.mp hdisj
    (partitionFixPt_mem_piece hf hn j₁.isLt)
    (heq ▸ partitionFixPt_mem_piece hf hn j₂.isLt)

/-- Exact finite-set classification of $\mathrm{Fix}(f^n)$ as the image of `partitionFixPt` over
`Fin (K^n - 1)`. -/
theorem periodicFixPts_eq_image_fin {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    periodicFixPts f n =
      ↑(Finset.image (fun j : Fin (expandingDeg f ^ n - 1) ↦ partitionFixPt f n j.1)
        Finset.univ) := by
  ext p
  simp only [Finset.coe_image, Finset.mem_coe, Finset.mem_univ, true_and, mem_image]
  refine ⟨fun hp ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ partitionFixPt_mem_periodicFixPts hf hn j.isLt⟩
  have hp_mem : p ∈ ⋃ j : Fin (expandingDeg f ^ n), partitionPiece f n j.1 := by
    rw [iUnion_partitionPiece hf n]
    exact mem_univ p
  rw [mem_iUnion] at hp_mem
  obtain ⟨j, x, hx, rfl⟩ := hp_mem
  have hj_lt : j.1 < expandingDeg f ^ n - 1 := by
    by_contra! hge
    have hj_eq : j.1 = expandingDeg f ^ n - 1 := by omega
    rw [hj_eq] at hx
    exact not_coe_mem_periodicFixPts_of_mem_exceptional hf hn hx hp
  refine ⟨⟨j.1, hj_lt⟩, ?_⟩
  rw [partitionFixPt_apply, ← eq_partitionFixPtLift_of_mem_interval hf hn hj_lt hx hp]

/-- Finiteness of `periodicFixPts f n` for $1 \le n$. -/
theorem periodicFixPts_finite {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) : (periodicFixPts f n).Finite := by
  rw [periodicFixPts_eq_image_fin hf hn]
  exact Finset.finite_toSet _

/-- Nonemptiness of `periodicFixPts f n` for every $n \in \mathbb{N}$. -/
theorem periodicFixPts_nonempty {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} : (periodicFixPts f n).Nonempty :=
  ⟨(partitionAnchor f : UnitAddCircle), (mem_periodicFixPts_iff _ _ _).mpr
    (iterate_coe_partitionAnchor hf n)⟩

/-- Exact cardinality $\sharp \mathrm{Fix}(f^n) = K^n - 1$ for $1 \le n$. -/
theorem ncard_periodicFixPts {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) :
    (periodicFixPts f n).ncard = expandingDeg f ^ n - 1 := by
  rw [periodicFixPts_eq_image_fin hf hn, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (injective_partitionFixPt hf hn), Finset.card_fin]

/-- Finset cardinality $\sharp \mathrm{Fix}(f^n) = K^n - 1$ for $1 \le n$. -/
theorem card_periodicFixPts {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (hfin : (periodicFixPts f n).Finite := periodicFixPts_finite hf hn) :
    hfin.toFinset.card = expandingDeg f ^ n - 1 := by
  rw [← Set.ncard_eq_toFinset_card _ hfin, ncard_periodicFixPts hf hn]

/-- Partition-sum identity (`eq:object`) for `periodicExpectation` in terms of Birkhoff averages
`birkhoffLogDerivAvg`. -/
theorem periodicExpectation_eq_partition_sum {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) :
    periodicExpectation f n ψ =
      (((expandingDeg f : ℝ) ^ n - 1)⁻¹) *
        ∑ j : Fin (expandingDeg f ^ n - 1),
          ψ (birkhoffLogDerivAvg f n (partitionFixPt f n j.1)) := by
  classical
  have hfin := periodicFixPts_finite hf hn
  have hne : (periodicFixPts f n).Nonempty := periodicFixPts_nonempty hf
  have hset : hfin.toFinset =
      Finset.image (fun j : Fin (expandingDeg f ^ n - 1) ↦ partitionFixPt f n j.1)
        Finset.univ := by
    rw [← Finset.coe_inj, Set.Finite.coe_toFinset]
    exact periodicFixPts_eq_image_fin hf hn
  have hcard : (hfin.toFinset.card : ℝ) = (expandingDeg f : ℝ) ^ n - 1 := by
    rw [card_periodicFixPts hf hn hfin,
      Nat.cast_sub (Nat.one_le_pow n (expandingDeg f) (by linarith [hf.two_le_expandingDeg]))]
    push_cast
    rfl
  rw [periodicExpectation_eq_sum hfin hne ψ, hcard, hset,
    Finset.sum_image (fun _ _ _ _ heq ↦ injective_partitionFixPt hf hn heq)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [periodicLyapunov_eq_birkhoffLogDerivAvg hf n]

/-- Partition-sum identity (`eq:object`) for `periodicExpectation` in terms of
`periodicLyapunov`. -/
theorem periodicExpectation_eq_partition_sum_periodicLyapunov {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n) (ψ : ℝ → ℝ) :
    periodicExpectation f n ψ =
      (((expandingDeg f : ℝ) ^ n - 1)⁻¹) *
        ∑ j : Fin (expandingDeg f ^ n - 1),
          ψ (periodicLyapunov f n (partitionFixPt f n j.1)) := by
  rw [periodicExpectation_eq_partition_sum hf hn ψ]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [periodicLyapunov_eq_birkhoffLogDerivAvg hf n]

end PeriodicPointsClassification

section InverseBranchesAndContraction

private lemma sum_fin_eq_add_last {E : Type*} [AddCommMonoid E] {m : ℕ} (hm : 1 ≤ m)
    (g : ℕ → E) :
    ∑ j : Fin m, g j.1 = g (m - 1) + ∑ j : Fin (m - 1), g j.1 := by
  have h : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [← Equiv.sum_comp (finCongr h) (fun j : Fin m ↦ g j.1)]
  simp only [finCongr_apply, Fin.val_cast]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, add_comm]

/-- Inverse branch $\varphi_{\mathfrak{p}}(p) \in I_j$ lifted to $\mathbb{R}$, defined via the
unique lift $z_p \in [\tilde{f}^n(x_0), \tilde{f}^n(x_0) + 1)$ of $p \in \mathbb{T}$. -/
noncomputable def partitionInvBranch (f : UnitAddCircle → UnitAddCircle) (n j : ℕ)
    (p : UnitAddCircle) : ℝ :=
  expandingCircleLiftInv ((circleMapLift f)^[n])
    ((AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p : ℝ) + j)

/-- Definitional equality for `partitionInvBranch`. -/
lemma partitionInvBranch_def (f : UnitAddCircle → UnitAddCircle) (n j : ℕ) :
    partitionInvBranch f n j = fun p : UnitAddCircle ↦
      expandingCircleLiftInv ((circleMapLift f)^[n])
        ((AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p : ℝ) + j) := by
  rfl

/-- Pointwise evaluation of `partitionInvBranch`. -/
@[simp, grind =] lemma partitionInvBranch_apply (f : UnitAddCircle → UnitAddCircle) (n j : ℕ)
    (p : UnitAddCircle) :
    partitionInvBranch f n j p =
      expandingCircleLiftInv ((circleMapLift f)^[n])
        ((AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p : ℝ) + j) := by
  rfl

/-- Equivalence of `partitionInvBranch f n j p` with `expandingBranch` at the canonical
representative $z_p \in [\tilde{f}^n(x_0), \tilde{f}^n(x_0) + 1)$. -/
theorem partitionInvBranch_eq_expandingBranch (f : UnitAddCircle → UnitAddCircle) (n j : ℕ)
    (p : UnitAddCircle) :
    partitionInvBranch f n j p =
      expandingBranch (circleMapLift f) n j
        (AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p : ℝ) := by
  rw [partitionInvBranch_apply, expandingBranch_apply]

/-- `partitionInvBranch f n j p` belongs to `partitionInterval f n j`. -/
theorem partitionInvBranch_mem_interval {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) (p : UnitAddCircle) :
    partitionInvBranch f n j p ∈ partitionInterval f n j := by
  have hz := (AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p).2
  have hmono := strictMono_inv_iterate_circleMapLift hf n
  rw [mem_partitionInterval_iff]
  constructor
  · rw [partitionEndpoint_apply, partitionInvBranch_apply]
    exact hmono.monotone (by linarith [hz.1])
  · rw [partitionEndpoint_apply, partitionInvBranch_apply, Nat.cast_add, Nat.cast_one]
    exact hmono (by linarith [hz.2])

/-- For $j < K^n$, `partitionInvBranch f n j p` lies in $[x_0, x_0 + 1)$. -/
theorem partitionInvBranch_mem_Ico {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) {j : ℕ} (hj : j < expandingDeg f ^ n)
    (p : UnitAddCircle) :
    partitionInvBranch f n j p ∈ Ico (partitionAnchor f) (partitionAnchor f + 1) :=
  partitionInterval_subset_Ico hf n hj (partitionInvBranch_mem_interval hf n j p)

/-- Forward-lift evaluation at `partitionInvBranch f n j p`. -/
theorem iterate_circleMapLift_partitionInvBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) (p : UnitAddCircle) :
    (circleMapLift f)^[n] (partitionInvBranch f n j p) =
      (AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p : ℝ) + j := by
  rw [partitionInvBranch_apply, expandingCircleLiftInv_def]
  exact rightInverse_invFun (bijective_iterate_circleMapLift hf n).2 _

/-- Circle right-inverse property $f^n(\varphi_{\mathfrak{p}}(p)) = p$. -/
theorem coe_iterate_partitionInvBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n j : ℕ) (p : UnitAddCircle) :
    f^[n] ((partitionInvBranch f n j p : ℝ) : UnitAddCircle) = p := by
  have hFn := (isCircleMapLift_circleMapLift hf.continuous).iterate n
  let z_p : ℝ := (AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p : ℝ)
  have hadd : ((z_p + (j : ℝ) : ℝ) : UnitAddCircle) = (z_p : UnitAddCircle) := by
    simpa using UnitAddCircle.coe_add_int z_p j
  rw [← hFn.semiconj, iterate_circleMapLift_partitionInvBranch hf n j p]
  exact hadd.trans AddCircle.coe_equivIco

/-- Injectivity of $j \mapsto e(\varphi_{\mathfrak{p}_j}(p))$ on `Fin (K^n)`. -/
theorem injective_coe_partitionInvBranch {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (p : UnitAddCircle) :
    Injective (fun j : Fin (expandingDeg f ^ n) ↦
      ((partitionInvBranch f n j.1 p : ℝ) : UnitAddCircle)) := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  simp_rw [partitionInvBranch_eq_expandingBranch]
  exact injective_coe_expandingBranch_iterate hf hF n _

/-- Decomposition of the iterated preimage sum over $f^{-n}(p)$ into the exceptional branch
$\mathfrak{p}^*$ and the $K^n - 1$ non-exceptional branches $\mathbb{P}_n$. -/
theorem sum_preimage_iterate_eq_partition {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) (n : ℕ) (p : UnitAddCircle)
    {E : Type*} [AddCommMonoid E] (φ : UnitAddCircle → E) :
    ∑ y ∈ (finite_preimage_iterate_singleton hf n p).toFinset, φ y =
      φ ((partitionInvBranch f n (expandingDeg f ^ n - 1) p : ℝ) : UnitAddCircle) +
        ∑ j : Fin (expandingDeg f ^ n - 1),
          φ ((partitionInvBranch f n j.1 p : ℝ) : UnitAddCircle) := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  let z_p : ℝ := (AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p : ℝ)
  have hz_p : (z_p : UnitAddCircle) = p := AddCircle.coe_equivIco
  have hfin_eq : (finite_preimage_iterate_singleton hf n p).toFinset =
      (finite_preimage_iterate_singleton hf n (z_p : UnitAddCircle)).toFinset := by
    simp only [hz_p]
  have hbr : ∀ j : ℕ, expandingBranch (circleMapLift f) n j z_p = partitionInvBranch f n j p :=
    fun j ↦ (partitionInvBranch_eq_expandingBranch f n j p).symm
  rw [hfin_eq, sum_preimage_iterate_singleton_eq hf hF n z_p φ]
  simp_rw [hbr]
  have hKn : 1 ≤ expandingDeg f ^ n :=
    Nat.one_le_pow n (expandingDeg f) (by linarith [hf.two_le_expandingDeg])
  exact sum_fin_eq_add_last hKn
    (fun j ↦ φ ((partitionInvBranch f n j p : ℝ) : UnitAddCircle))

private lemma iterate_circleMapLift_eq_inv_sub_iterate {f : UnitAddCircle → UnitAddCircle}
    (hf : IsExpandingCircleMap 2 f) {n k : ℕ} (hk : k ≤ n) (x : ℝ) :
    (circleMapLift f)^[k] x =
      expandingCircleLiftInv ((circleMapLift f)^[n - k]) ((circleMapLift f)^[n] x) := by
  have hleft := leftInverse_invFun (bijective_iterate_circleMapLift hf (n - k)).1
    ((circleMapLift f)^[k] x)
  rw [← expandingCircleLiftInv_def] at hleft
  rw [← hleft, ← iterate_add_apply, Nat.sub_add_cancel hk]

private lemma abs_iterate_circleMapLift_partitionFixPtLift_sub_invBranch_lt_one
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    {j : ℕ} (hj : j < expandingDeg f ^ n - 1) (p : UnitAddCircle) :
    |(circleMapLift f)^[n] (partitionFixPtLift f n j) -
        (circleMapLift f)^[n] (partitionInvBranch f n j p)| < 1 := by
  have hx := partitionFixPtLift_mem_interval hf hn hj
  have hy := partitionInvBranch_mem_interval hf n j p
  rw [mem_partitionInterval_iff] at hx hy
  have hmono := strictMono_iterate_circleMapLift hf n
  have hlo_x : (circleMapLift f)^[n] (partitionAnchor f) + j ≤
      (circleMapLift f)^[n] (partitionFixPtLift f n j) := by
    rw [← iterate_circleMapLift_partitionEndpoint hf n j]
    exact hmono.monotone hx.1
  have hhi_x : (circleMapLift f)^[n] (partitionFixPtLift f n j) <
      (circleMapLift f)^[n] (partitionAnchor f) + j + 1 := by
    rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add,
      ← iterate_circleMapLift_partitionEndpoint hf n (j + 1)]
    exact hmono hx.2
  have hz := (AddCircle.equivIco (1 : ℝ) ((circleMapLift f)^[n] (partitionAnchor f)) p).2
  have hy_eq := iterate_circleMapLift_partitionInvBranch hf n j p
  rw [abs_lt]
  constructor <;> linarith [hz.1, hz.2, hy_eq, hlo_x, hhi_x]

/-- Real orbit contraction between $x_{\mathfrak{p}}$ and $\varphi_{\mathfrak{p}}(p)$ for all
$k \le n$: $|\tilde{f}^k(x_{\mathfrak{p}}) - \tilde{f}^k(\varphi_{\mathfrak{p}}(p))| \le
\lambda_*^{-(n - k)}$. -/
theorem abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (expandingDeg f ^ n - 1)) (p : UnitAddCircle) {k : ℕ} (hk : k ≤ n) :
    |(circleMapLift f)^[k] (partitionFixPtLift f n j.1) -
        (circleMapLift f)^[k] (partitionInvBranch f n j.1 p)| ≤
      (circleMinExpansion f)⁻¹ ^ (n - k) := by
  have hF := isCircleMapLift_circleMapLift hf.continuous
  rw [iterate_circleMapLift_eq_inv_sub_iterate hf hk,
    iterate_circleMapLift_eq_inv_sub_iterate hf hk]
  have hcontract := abs_expandingCircleLiftInv_iterate_sub_le_circleMinExpansion hf hF (n - k)
    ((circleMapLift f)^[n] (partitionFixPtLift f n j.1))
    ((circleMapLift f)^[n] (partitionInvBranch f n j.1 p))
  have hlt := abs_iterate_circleMapLift_partitionFixPtLift_sub_invBranch_lt_one hf hn j.isLt p
  have hpow_nonneg : 0 ≤ (circleMinExpansion f)⁻¹ ^ (n - k) :=
    pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans (one_lt_circleMinExpansion hf)).le) _
  exact hcontract.trans (by nlinarith [hlt, hpow_nonneg])

/-- Integer-exponent form of the real orbit contraction bound for all $k \le n$:
$|\tilde{f}^k(x_{\mathfrak{p}}) - \tilde{f}^k(\varphi_{\mathfrak{p}}(p))| \le
\lambda_*^{k - n}$. -/
theorem abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le_zpow
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (expandingDeg f ^ n - 1)) (p : UnitAddCircle) {k : ℕ} (hk : k ≤ n) :
    |(circleMapLift f)^[k] (partitionFixPtLift f n j.1) -
        (circleMapLift f)^[k] (partitionInvBranch f n j.1 p)| ≤
      (circleMinExpansion f) ^ ((k : ℤ) - (n : ℤ)) := by
  have hzpow : (circleMinExpansion f) ^ ((k : ℤ) - (n : ℤ)) =
      (circleMinExpansion f)⁻¹ ^ (n - k) := by
    rw [show (k : ℤ) - (n : ℤ) = -((n - k : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, inv_pow]
  rw [hzpow]
  exact abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le hf hn j p hk

/-- Circle distance orbit contraction $d(f^k(x_{\mathfrak{p}}), f^k(\varphi_{\mathfrak{p}}(p)))
\le \lambda_*^{-(n - k)}$ for all $k \le n$. -/
theorem dist_iterate_partitionFixPt_partitionInvBranch_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (expandingDeg f ^ n - 1)) (p : UnitAddCircle) {k : ℕ} (hk : k ≤ n) :
    dist (f^[k] (partitionFixPt f n j.1))
        (f^[k] ((partitionInvBranch f n j.1 p : ℝ) : UnitAddCircle)) ≤
      (circleMinExpansion f)⁻¹ ^ (n - k) := by
  have hFk := (isCircleMapLift_circleMapLift hf.continuous).iterate k
  rw [partitionFixPt_apply, ← hFk.semiconj, ← hFk.semiconj]
  have hdist := UnitAddCircle.dist_coe_le_abs_add_int_sub
    ((circleMapLift f)^[k] (partitionFixPtLift f n j.1))
    ((circleMapLift f)^[k] (partitionInvBranch f n j.1 p)) 0
  rw [Int.cast_zero, add_zero] at hdist
  exact hdist.trans
    (abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le hf hn j p hk)

/-- Orbit-wise $C^1$ observable contraction using any uniform derivative bound
$\forall x, |u'(x)| \le B$, proved via the Mean Value Theorem on real lifts. -/
theorem abs_toCircle_iterate_partitionFixPt_sub_partitionInvBranch_le_of_deriv_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (expandingDeg f ^ n - 1)) (p : UnitAddCircle) {k : ℕ} (hk : k ≤ n)
    (u : CircleC1VectorField) {B : ℝ} (hB : ∀ x : ℝ, |deriv u x| ≤ B) :
    |u.toCircle (f^[k] (partitionFixPt f n j.1)) -
        u.toCircle (f^[k] ((partitionInvBranch f n j.1 p : ℝ) : UnitAddCircle))| ≤
      B * (circleMinExpansion f)⁻¹ ^ (n - k) := by
  have hFk := (isCircleMapLift_circleMapLift hf.continuous).iterate k
  rw [partitionFixPt_apply, ← hFk.semiconj, ← hFk.semiconj,
    CircleC1VectorField.toCircle_coe, CircleC1VectorField.toCircle_coe]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := ⇑u)
    (fun t _ ↦ u.differentiable_coe t)
    (fun t _ ↦ by simpa only [Real.norm_eq_abs] using hB t)
    (mem_univ ((circleMapLift f)^[k] (partitionInvBranch f n j.1 p)))
    (mem_univ ((circleMapLift f)^[k] (partitionFixPtLift f n j.1)))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  exact hmvt.trans (mul_le_mul_of_nonneg_left
    (abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le hf hn j p hk) hB0)

/-- Orbit-wise $C^1$ observable contraction bounded by $\|u\|_1 \cdot \lambda_*^{-(n - k)}$. -/
theorem abs_toCircle_iterate_partitionFixPt_sub_partitionInvBranch_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (expandingDeg f ^ n - 1)) (p : UnitAddCircle) {k : ℕ} (hk : k ≤ n)
    (u : CircleC1VectorField) :
    |u.toCircle (f^[k] (partitionFixPt f n j.1)) -
        u.toCircle (f^[k] ((partitionInvBranch f n j.1 p : ℝ) : UnitAddCircle))| ≤
      ‖u‖ * (circleMinExpansion f)⁻¹ ^ (n - k) :=
  abs_toCircle_iterate_partitionFixPt_sub_partitionInvBranch_le_of_deriv_le hf hn j p hk u
    u.abs_deriv_le_norm

/-- Domination of the $k$-th iterate lift gap on each branch by the $k$-th iterate interval
length $\tilde{f}^k(a_{j+1}) - \tilde{f}^k(a_j)$. -/
theorem abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le_endpoint
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (j : Fin (expandingDeg f ^ n - 1)) (p : UnitAddCircle) (k : ℕ) :
    |(circleMapLift f)^[k] (partitionFixPtLift f n j.1) -
        (circleMapLift f)^[k] (partitionInvBranch f n j.1 p)| ≤
      (circleMapLift f)^[k] (partitionEndpoint f n (j.1 + 1)) -
        (circleMapLift f)^[k] (partitionEndpoint f n j.1) := by
  have hx := partitionFixPtLift_mem_interval hf hn j.isLt
  have hy := partitionInvBranch_mem_interval hf n j.1 p
  rw [mem_partitionInterval_iff] at hx hy
  have hmono := (strictMono_iterate_circleMapLift hf k).monotone
  have hx_lo := hmono hx.1
  have hx_hi := hmono hx.2.le
  have hy_lo := hmono hy.1
  have hy_hi := hmono hy.2.le
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Sum of branch displacements across $\mathbb{P}_n$ is at most $K^k$ after $k$ iterates. -/
theorem sum_abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (p : UnitAddCircle) (k : ℕ) :
    ∑ j : Fin (expandingDeg f ^ n - 1),
        |(circleMapLift f)^[k] (partitionFixPtLift f n j.1) -
          (circleMapLift f)^[k] (partitionInvBranch f n j.1 p)| ≤
      (expandingDeg f : ℝ) ^ k := by
  have hterm : ∀ j : Fin (expandingDeg f ^ n - 1),
      |(circleMapLift f)^[k] (partitionFixPtLift f n j.1) -
        (circleMapLift f)^[k] (partitionInvBranch f n j.1 p)| ≤
      (circleMapLift f)^[k] (partitionEndpoint f n (j.1 + 1)) -
        (circleMapLift f)^[k] (partitionEndpoint f n j.1) :=
    fun j ↦ abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le_endpoint
      hf hn j p k
  have hle_all :
      ∑ j : Fin (expandingDeg f ^ n - 1),
          ((circleMapLift f)^[k] (partitionEndpoint f n (j.1 + 1)) -
            (circleMapLift f)^[k] (partitionEndpoint f n j.1)) ≤
        ∑ j : Fin (expandingDeg f ^ n),
          ((circleMapLift f)^[k] (partitionEndpoint f n (j.1 + 1)) -
            (circleMapLift f)^[k] (partitionEndpoint f n j.1)) := by
    have hKn : 1 ≤ expandingDeg f ^ n :=
      Nat.one_le_pow n (expandingDeg f) (by linarith [hf.two_le_expandingDeg])
    let g : ℕ → ℝ := fun j ↦
      (circleMapLift f)^[k] (partitionEndpoint f n (j + 1)) -
        (circleMapLift f)^[k] (partitionEndpoint f n j)
    have hsplit := sum_fin_eq_add_last hKn g
    have hg_nonneg : 0 ≤ g (expandingDeg f ^ n - 1) := by
      dsimp [g]
      have hmono := (strictMono_iterate_circleMapLift hf k).monotone
      have hle := (strictMono_partitionEndpoint hf n).monotone
        (Nat.le_succ (expandingDeg f ^ n - 1))
      linarith [hmono hle]
    change ∑ j : Fin (expandingDeg f ^ n - 1), g j.1 ≤ ∑ j : Fin (expandingDeg f ^ n), g j.1
    rw [hsplit]
    linarith
  have htel :
      ∑ j : Fin (expandingDeg f ^ n),
          ((circleMapLift f)^[k] (partitionEndpoint f n (j.1 + 1)) -
            (circleMapLift f)^[k] (partitionEndpoint f n j.1)) =
        (expandingDeg f : ℝ) ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      (circleMapLift f)^[k] (partitionEndpoint f n (j + 1)) -
        (circleMapLift f)^[k] (partitionEndpoint f n j)),
      Finset.sum_range_sub (fun j ↦ (circleMapLift f)^[k] (partitionEndpoint f n j)),
      partitionEndpoint_deg_pow hf n, partitionEndpoint_zero hf n]
    have hF := isCircleMapLift_circleMapLift hf.continuous
    have hFk := hF.iterate k
    rw [hFk.map_add_one_eq_add_degree, hF.circleLiftDegree_iterate k,
      ← hF.circleMapDegree_eq, ← hf.coe_expandingDeg]
    push_cast
    ring
  exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans (hle_all.trans_eq htel)

/-- Sum of initial branch displacements $\sum_{\mathfrak{p} \in \mathbb{P}_n}
|x_{\mathfrak{p}} - \varphi_{\mathfrak{p}}(p)| \le 1$. -/
theorem sum_abs_partitionFixPtLift_sub_partitionInvBranch_le_one
    {f : UnitAddCircle → UnitAddCircle} (hf : IsExpandingCircleMap 2 f) {n : ℕ} (hn : 1 ≤ n)
    (p : UnitAddCircle) :
    ∑ j : Fin (expandingDeg f ^ n - 1),
        |partitionFixPtLift f n j.1 - partitionInvBranch f n j.1 p| ≤ 1 := by
  simpa using sum_abs_iterate_circleMapLift_partitionFixPtLift_sub_partitionInvBranch_le
    hf hn p 0

end InverseBranchesAndContraction

end Papers.arxiv_2511_15662

end
