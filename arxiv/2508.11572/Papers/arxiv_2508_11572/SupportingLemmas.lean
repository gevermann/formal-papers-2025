/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Vijay, Kartik A. Pant, Minhyun Cho,
   Inseok Hwang, "A Dynamically Weighted ADMM Framework for Byzantine Resilience",
   arXiv:2508.11572 (v1), https://arxiv.org/abs/2508.11572, DOI:
   https://doi.org/10.1109/LCSYS.2025.3635522. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11572.Defs
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral Properties and Supporting Lemmas for Dynamically Weighted ADMM

This module establishes the spectral properties of the unweighted signed Laplacian square root
`N = (L_-^0)^{1/2}` and unweighted signless Laplacian `L_+^0` on connected non-bipartite graphs,
and proves Supporting Lemmas 1–4 from Section V-A of Vijay, Pant, Cho, and Hwang,
"A Dynamically Weighted ADMM Framework for Byzantine Resilience" (`arXiv:2508.11572v1`).

## Main declarations

- **Laplacian square root & signless Laplacian definiteness**: `signedLapSqrt`,
  `isSymm_signedLapSqrt`, `signedLapSqrt_mul_self`, `signedLapSqrt_mulVec_one`,
  `signedLapSqrt_mul_eq_zero_of_isConsensual`, `posDef_signlessLapMatrix_of_connected_nonBipartite`,
  `exists_lapMatrix_mulVec_eq_of_connected`.
- **Supporting Lemma 1 (`\label{lem:new_dual_var_update}`)**: `dualFactorSeq`,
  `dualFactorSeq_succ`, `dualFactorSeq_eq_sum`, `dual_eq_signedLapSqrt_mul_dualFactorSeq`.
- **Supporting Lemma 2 (`\label{lem:Zk_sequence}`)**: `signlessLaplacian_sub_received_eq`.
- **Supporting Lemma 3 (`\label{lem:first_order_opt}`)**: `exists_dualFactorStar_first_order_opt`,
  `lapMatrix_mul_eq_zero_of_isConsensual`, `signedLaplacian_mul_eq_zero_of_isConsensual`.
- **Supporting Lemma 4 (`\label{eq:l4}`)**: `dwadmm_shifted_grad_eq`,
  `dualFactorSeq_succ_sub_star`.

## Source correspondence

Corresponds to `sections/5_boundedness_result.tex`,
Lemma 1 (`\label{lem:new_dual_var_update}`, `\eqref{eq:l1_2}`, `\eqref{eq:l1_1}`),
Lemma 2 (`\label{lem:Zk_sequence}`, `\eqref{eq:l2}`),
Lemma 3 (`\label{lem:first_order_opt}`, `\eqref{eq:l3_1}`, `\eqref{eq:l3_2}`), and
Lemma 4 (`\eqref{eq:l4}`).
-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2508_11572

/-! ### 1. Spectral Properties of `N = (L_-^0)^{1/2}` and `L_+^0` -/

section SpectralFoundations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric positive-semidefinite square root `N = (L_-^0)^{1/2}` of the unweighted graph
Laplacian `L_-^0 = G.lapMatrix ℝ`. -/
noncomputable def signedLapSqrt (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  CFC.sqrt (G.lapMatrix ℝ)

/-- Definitional expansion of `signedLapSqrt`. -/
theorem signedLapSqrt_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    signedLapSqrt G = CFC.sqrt (G.lapMatrix ℝ) := by
  unfold signedLapSqrt
  rfl

/-- `signedLapSqrt G` is positive semidefinite. -/
theorem posSemidef_signedLapSqrt (G : SimpleGraph V) [DecidableRel G.Adj] :
    (signedLapSqrt G).PosSemidef := by
  classical
  rw [signedLapSqrt_def]
  exact Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (G.lapMatrix ℝ))

/-- `signedLapSqrt G` is symmetric. -/
theorem isSymm_signedLapSqrt (G : SimpleGraph V) [DecidableRel G.Adj] :
    (signedLapSqrt G).IsSymm := by
  have hh := (posSemidef_signedLapSqrt G).isHermitian
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh

/-- Fundamental square-root identity `N * N = L_-^0`. -/
theorem signedLapSqrt_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] :
    signedLapSqrt G * signedLapSqrt G = G.lapMatrix ℝ := by
  classical
  have h := (SimpleGraph.posSemidef_lapMatrix ℝ G).sqrt_mul_transpose_sqrt
  rw [← signedLapSqrt_def, (isSymm_signedLapSqrt G).eq] at h
  exact h

/-- `N *ᵥ x = 0` iff `L_-^0 *ᵥ x = 0`. -/
theorem signedLapSqrt_mulVec_eq_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    signedLapSqrt G *ᵥ x = 0 ↔ G.lapMatrix ℝ *ᵥ x = 0 := by
  constructor
  · intro hx
    rw [← signedLapSqrt_mul_self G, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · intro hx
    have hdot : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [← signedLapSqrt_mul_self G, ← Matrix.mulVec_mulVec] at hdot
    have hsym : (signedLapSqrt G *ᵥ x) ⬝ᵥ (signedLapSqrt G *ᵥ x) = 0 := by
      have hadj : (signedLapSqrt G *ᵥ x) ⬝ᵥ (signedLapSqrt G *ᵥ x) =
          x ⬝ᵥ (signedLapSqrt G *ᵥ (signedLapSqrt G *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun k _ ↦ ?_
        have hs : signedLapSqrt G j i = signedLapSqrt G i j :=
          congrFun (congrFun (isSymm_signedLapSqrt G) i) j
        rw [hs]
        ring
      rw [hadj, hdot]
    ext i
    have hsq : ∀ j ∈ (Finset.univ : Finset V),
        (signedLapSqrt G *ᵥ x) j * (signedLapSqrt G *ᵥ x) j = 0 := by
      rw [dotProduct] at hsym
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp hsym
    exact mul_self_eq_zero.mp (hsq i (Finset.mem_univ i))

/-- The all-ones vector lies in `null(N)`. -/
theorem signedLapSqrt_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    signedLapSqrt G *ᵥ (1 : V → ℝ) = 0 :=
  (signedLapSqrt_mulVec_eq_zero_iff G 1).mpr (G.lapMatrix_mulVec_one_eq_zero ℝ)

/-- Every consensual matrix `X^*` satisfies `L_-^0 * X^* = 0`. -/
theorem lapMatrix_mul_eq_zero_of_isConsensual {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {XStar : Matrix V (Fin n) ℝ} (hcons : IsConsensual XStar) :
    G.lapMatrix ℝ * XStar = 0 := by
  ext i r
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hV : Nonempty V
  · obtain ⟨i₀⟩ := hV
    have hcol : ∀ j : V, XStar j r = XStar i₀ r := fun j ↦ by
      have h := congrFun (congrArg WithLp.ofLp ((isConsensual_def XStar).mp hcons j i₀)) r
      simpa only [rowVec_ofLp_apply] using h
    have hone := congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hone
    calc
      ∑ j : V, G.lapMatrix ℝ i j * XStar j r
        = ∑ j : V, G.lapMatrix ℝ i j * XStar i₀ r :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
      _ = (∑ j : V, G.lapMatrix ℝ i j) * XStar i₀ r := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hone, zero_mul]
  · simp [not_nonempty_iff.mp hV]

/-- Every consensual matrix `X^*` satisfies `N * X^* = 0`. -/
theorem signedLapSqrt_mul_eq_zero_of_isConsensual {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    {XStar : Matrix V (Fin n) ℝ} (hcons : IsConsensual XStar) :
    signedLapSqrt G * XStar = 0 := by
  ext i r
  have hcol : G.lapMatrix ℝ *ᵥ (fun j ↦ XStar j r) = 0 := by
    ext j
    have h := congrFun (congrFun (lapMatrix_mul_eq_zero_of_isConsensual G hcons) j) r
    simp only [Matrix.mul_apply, Matrix.zero_apply] at h
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply] using h
  have hN := congrFun ((signedLapSqrt_mulVec_eq_zero_iff G (fun j ↦ XStar j r)).mpr hcol) i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hN
  simpa only [Matrix.mul_apply, Matrix.zero_apply] using hN

/-- Every consensual matrix `X^*` satisfies `L_-^k * X^* = 0` at every iteration `k`. -/
theorem signedLaplacian_mul_eq_zero_of_isConsensual {n : ℕ} {G : SimpleGraph V}
    (w : DynamicEdgeWeights G) (k : ℕ) {XStar : Matrix V (Fin n) ℝ} (hcons : IsConsensual XStar) :
    signedLaplacian w k * XStar = 0 := by
  ext i r
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hV : Nonempty V
  · obtain ⟨i₀⟩ := hV
    have hcol : ∀ j : V, XStar j r = XStar i₀ r := fun j ↦ by
      have h := congrFun (congrArg WithLp.ofLp ((isConsensual_def XStar).mp hcons j i₀)) r
      simpa only [rowVec_ofLp_apply] using h
    have hone := congrFun (signedLaplacian_mulVec_one w k) i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hone
    calc
      ∑ j : V, signedLaplacian w k i j * XStar j r
        = ∑ j : V, signedLaplacian w k i j * XStar i₀ r :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hcol j]
      _ = (∑ j : V, signedLaplacian w k i j) * XStar i₀ r := (Finset.sum_mul _ _ _).symm
      _ = 0 := by rw [hone, zero_mul]
  · simp [not_nonempty_iff.mp hV]

/-- For a finite connected non-bipartite graph `G` (Assumption 1), the unweighted signless
Laplacian `L_+^0 = G.signlessLapMatrix ℝ` is positive definite. -/
theorem posDef_signlessLapMatrix_of_connected_nonBipartite {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnb : IsNonBipartiteGraph G) :
    (G.signlessLapMatrix ℝ).PosDef := by
  rw [Matrix.PosDef]
  refine ⟨(G.isHermitian_signlessLapMatrix ℝ), fun x hx ↦ ?_⟩
  let v : V → ℝ := fun i ↦ x i
  have hv_ne : v ≠ 0 := fun hv0 ↦ hx (Finsupp.ext fun i ↦ congrFun hv0 i)
  have hsum_eq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * G.signlessLapMatrix ℝ i j * xj) =
      v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  have hpsd := G.posSemidef_signlessLapMatrix
  have hnonneg : 0 ≤ v ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hv_ne ?_
  have hq := G.dotProduct_signlessLapMatrix_mulVec v
  rw [← hzero] at hq
  have hsum0 : ∑ i : V, ∑ j : V, (if G.Adj i j then (v i + v j) ^ 2 else 0) = 0 := by
    linarith
  have hadj_neg : ∀ i j : V, G.Adj i j → v i + v j = 0 := by
    intro i j hadj
    have hnonneg_ij : ∀ a b : V, 0 ≤ if G.Adj a b then (v a + v b) ^ 2 else 0 := fun a b ↦ by
      split_ifs <;> positivity
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hnonneg_ij a b).mp hsum0 i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnonneg_ij i b).mp
      hi0 j (Finset.mem_univ j)
    simp only [hadj, ↓reduceIte] at hij0
    exact sq_eq_zero_iff.mp hij0
  obtain ⟨v₀⟩ := hconn.nonempty
  have hwalk_nz : ∀ {u w : V} (p : G.Walk u w), v u ≠ 0 → v w ≠ 0 := by
    intro u w p
    induction p with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      have hb : v b ≠ 0 := by
        have hsum := hadj_neg a b hab
        intro hb0
        apply ha
        linarith
      exact ih hb
  have hv₀ : v v₀ ≠ 0 := by
    intro hv0
    apply hv_ne
    ext u
    by_contra hu
    obtain ⟨p⟩ := hconn u v₀
    exact hwalk_nz p hu hv0
  have hall_nz : ∀ u : V, v u ≠ 0 := by
    intro u
    obtain ⟨p⟩ := hconn v₀ u
    exact hwalk_nz p hv₀
  exfalso
  apply (isNonBipartiteGraph_iff G).mp hnb
  refine SimpleGraph.IsBipartiteWith.isBipartite (s := {u : V | 0 < v u}) (t := {u : V | v u < 0})
    ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [Set.mem_ofPred_eq] at hu1 hu2
    linarith
  · intro u w huw
    have hsum := hadj_neg u w huw
    have hu := hall_nz u
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · right
      refine ⟨hlt, ?_⟩
      simp only [Set.mem_ofPred_eq]
      linarith
    · left
      refine ⟨hgt, ?_⟩
      simp only [Set.mem_ofPred_eq]
      linarith

/-- On a connected finite graph `G`, any zero-sum vector `b : V → ℝ` (`∑ i, b i = 0`) lies in
the column space of `L_-^0 = G.lapMatrix ℝ`. -/
theorem exists_lapMatrix_mulVec_eq_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {b : V → ℝ} (hb : ∑ i : V, b i = 0) :
    ∃ p : V → ℝ, G.lapMatrix ℝ *ᵥ p = b := by
  let L : (V → ℝ) →ₗ[ℝ] (V → ℝ) := (G.lapMatrix ℝ).toLin'
  let sumLin : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ i : V, v i
      map_add' := fun u v ↦ Finset.sum_add_distrib
      map_smul' := fun c v ↦ by simp [Finset.mul_sum] }
  have hle : LinearMap.range L ≤ LinearMap.ker sumLin := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i : V, (G.lapMatrix ℝ *ᵥ p) i = 0
    have hone := G.lapMatrix_mulVec_one_eq_zero ℝ
    have hsym : (1 : V → ℝ) ⬝ᵥ (G.lapMatrix ℝ *ᵥ p) = (G.lapMatrix ℝ *ᵥ (1 : V → ℝ)) ⬝ᵥ p := by
      simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hs : G.lapMatrix ℝ j i = G.lapMatrix ℝ i j :=
        congrFun (congrFun (G.isSymm_lapMatrix ℝ) i) j
      rw [hs]
      ring
    rw [hone, zero_dotProduct, dotProduct] at hsym
    simpa only [Pi.one_apply, one_mul] using hsym
  have hkerL : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    have hcc := G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
    obtain ⟨v₀⟩ := hconn.nonempty
    have hcard : Fintype.card G.ConnectedComponent = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk v₀, fun c ↦
        Quot.inductionOn c fun w ↦ SimpleGraph.ConnectedComponent.eq.mpr (hconn w v₀)⟩
    rw [hcard] at hcc
    exact hcc.symm
  have hrkL : Module.finrank ℝ (LinearMap.range L) + 1 = Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [hkerL, Module.finrank_pi] at h
    exact h
  have hsurj : Function.Surjective sumLin := by
    intro r
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨fun i ↦ if i = v₀ then r else 0, ?_⟩
    simp [sumLin]
  have hrkSum : Module.finrank ℝ (LinearMap.ker sumLin) + 1 = Fintype.card V := by
    have h := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
      add_comm] at h
    exact h
  have heq : LinearMap.range L = LinearMap.ker sumLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    omega
  have hbmem : b ∈ LinearMap.range L := by
    rw [heq, LinearMap.mem_ker]
    exact hb
  obtain ⟨p, hp⟩ := hbmem
  exact ⟨p, hp⟩

end SpectralFoundations

/-! ### 2. Supporting Lemmas 1–4 (`sections/5_boundedness_result.tex`) -/

section SupportingLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-- Auxiliary dual sequence `Y^k ∈ ℝ^{V × n}` defined recursively by `Y^0 = 0` and
`Y^{k+1} = Y^k + N M_0^{k-1} Z^{k+1}` (`\eqref{eq:l1_2}`), where `N = (L_-^0)^{1/2}`. -/
noncomputable def dualFactorSeq (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℕ → Matrix V V ℝ) (Z : ℕ → Matrix V (Fin n) ℝ) : ℕ → Matrix V (Fin n) ℝ
  | 0 => 0
  | k + 1 => dualFactorSeq G M Z k + signedLapSqrt G * prevCumUpdate M k * Z (k + 1)

/-- Base case `Y^0 = 0` for `dualFactorSeq`. -/
@[simp]
theorem dualFactorSeq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℕ → Matrix V V ℝ) (Z : ℕ → Matrix V (Fin n) ℝ) :
    dualFactorSeq G M Z 0 = 0 := by
  simp only [dualFactorSeq]

/-- Supporting Lemma 1 (`\label{lem:new_dual_var_update}`, `\eqref{eq:l1_2}`):
`Y^{k+1} = Y^k + N M_0^{k-1} Z^{k+1}`. -/
@[simp]
theorem dualFactorSeq_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℕ → Matrix V V ℝ) (Z : ℕ → Matrix V (Fin n) ℝ) (k : ℕ) :
    dualFactorSeq G M Z (k + 1) =
      dualFactorSeq G M Z k + signedLapSqrt G * prevCumUpdate M k * Z (k + 1) := by
  simp only [dualFactorSeq]

/-- Supporting Lemma 1 (`\label{lem:new_dual_var_update}`, `\eqref{eq:l1_1}`):
explicit summation formula `Y^k = \sum_{i=1}^k N M_0^{i-2} Z^i`. -/
theorem dualFactorSeq_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : ℕ → Matrix V V ℝ) (Z : ℕ → Matrix V (Fin n) ℝ) (k : ℕ) :
    dualFactorSeq G M Z k =
      ∑ i ∈ Finset.range k, signedLapSqrt G * prevCumUpdate M i * Z (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dualFactorSeq_succ, ih, Finset.sum_range_succ]

/-- Supporting Lemma 1 (`\label{lem:new_dual_var_update}`): under the matrix-level DW-ADMM
update `\eqref{eq:prop_lam_update}` and Laplacian update rule `\eqref{eq:laplacian_update}`,
`Λ^k = N Y^k` for every `k ≥ 0`. -/
theorem dual_eq_signedLapSqrt_mul_dualFactorSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    {f : V → EuclideanSpace ℝ (Fin n) → ℝ} {w : DynamicEdgeWeights G}
    {M : ℕ → Matrix V V ℝ} {traj : DWADMMTraj V n}
    (halg : IsMatrixLevelDWADMM f w traj) (hL : IsLaplacianUpdateRule G w M) (k : ℕ) :
    traj.dual k = signedLapSqrt G * dualFactorSeq G M traj.received k := by
  have halg' := (isMatrixLevelDWADMM_iff f w traj).mp halg
  have hL' := (isLaplacianUpdateRule_iff G w M).mp hL
  induction k with
  | zero =>
    rw [halg'.1, dualFactorSeq_zero, Matrix.mul_zero]
  | succ k ih =>
    rw [halg'.2.2 k, ih, dualFactorSeq_succ, Matrix.mul_add, hL'.1 k, ← signedLapSqrt_mul_self G]
    simp only [Matrix.mul_assoc]

/-- Supporting Lemma 2 (`\label{lem:Zk_sequence}`, `\eqref{eq:l2}`):
`L_+^k (Z^{k+1} - Z^k) - 2 D^k E^{k+1} = -Λ^{k+1} - ∇f(X^{k+1})`. -/
theorem signlessLaplacian_sub_received_eq {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj) (k : ℕ) :
    signlessLaplacian w k * (traj.received (k + 1) - traj.received k) -
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) =
      -traj.dual (k + 1) - collectiveGrad f (traj.primal (k + 1)) := by
  have hbyz' := (isValidByzantineTrajectory_iff m traj).mp hbyz
  have halg' := (isMatrixLevelDWADMM_iff f w traj).mp halg
  have hx := halg'.2.1 k
  have hlam := halg'.2.2 k
  have h2D : (2 : ℝ) • weightedDegMatrix w k = signedLaplacian w k + signlessLaplacian w k :=
    (signedLaplacian_add_signlessLaplacian w k).symm
  calc
    signlessLaplacian w k * (traj.received (k + 1) - traj.received k) -
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1))
      = signlessLaplacian w k * traj.received (k + 1) - signlessLaplacian w k * traj.received k -
          ((2 : ℝ) • weightedDegMatrix w k) * traj.error (k + 1) := by
          rw [Matrix.mul_sub, Matrix.smul_mul]
    _ = signlessLaplacian w k * traj.received (k + 1) -
          (collectiveGrad f (traj.primal (k + 1)) + traj.dual k +
            ((2 : ℝ) • weightedDegMatrix w k) * traj.primal (k + 1)) -
          ((2 : ℝ) • weightedDegMatrix w k) * traj.error (k + 1) := by
          rw [← Matrix.smul_mul] at hx
          rw [hx]
    _ = signlessLaplacian w k * traj.received (k + 1) -
          collectiveGrad f (traj.primal (k + 1)) - traj.dual k -
          ((2 : ℝ) • weightedDegMatrix w k) * (traj.primal (k + 1) + traj.error (k + 1)) := by
          rw [Matrix.mul_add]
          abel
    _ = signlessLaplacian w k * traj.received (k + 1) -
          collectiveGrad f (traj.primal (k + 1)) - traj.dual k -
          (signedLaplacian w k + signlessLaplacian w k) * traj.received (k + 1) := by
          rw [← hbyz'.1 (k + 1), h2D]
    _ = -(traj.dual k + signedLaplacian w k * traj.received (k + 1)) -
          collectiveGrad f (traj.primal (k + 1)) := by
          rw [Matrix.add_mul]
          abel
    _ = -traj.dual (k + 1) - collectiveGrad f (traj.primal (k + 1)) := by
          rw [hlam]

/-- Supporting Lemma 3 (`\label{lem:first_order_opt}`, `\eqref{eq:l3_1}` and `\eqref{eq:l3_2}`):
for a connected graph `G`, convex smooth local objectives `f`, and a consensual optimal
solution `X^*`, there exists `Y^* ∈ ℝ^{V × n}` in the column space of `N = (L_-^0)^{1/2}`
such that `0 = ∇f(X^*) + N Y^*` and `0 = L_-^0 X^* = L_-^k X^*`. -/
theorem exists_dualFactorStar_first_order_opt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsConvexSmoothLocalObj f) {XStar : Matrix V (Fin n) ℝ}
    (hopt : IsOptimalConsensual f XStar) :
    ∃ YStar : Matrix V (Fin n) ℝ,
      (∃ P : Matrix V (Fin n) ℝ, YStar = signedLapSqrt G * P) ∧
        0 = collectiveGrad f XStar + signedLapSqrt G * YStar ∧
        0 = G.lapMatrix ℝ * XStar ∧
        ∀ (w : DynamicEdgeWeights G) (k : ℕ), 0 = signedLaplacian w k * XStar := by
  have hopt' := (isOptimalConsensual_iff f XStar).mp hopt
  obtain ⟨v₀⟩ := hconn.nonempty
  have hsum_grad := sum_gradient_eq_zero_of_isOptimalConsensual hf hopt v₀
  have hcol_exist : ∀ r : Fin n, ∃ p : V → ℝ,
      G.lapMatrix ℝ *ᵥ p = fun i ↦ -collectiveGrad f XStar i r := by
    intro r
    refine exists_lapMatrix_mulVec_eq_of_connected hconn ?_
    have hr := congrFun (congrArg WithLp.ofLp hsum_grad) r
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] at hr
    simp only [Finset.sum_neg_distrib, collectiveGrad_apply, neg_eq_zero]
    exact hr
  choose P_col hP_col using hcol_exist
  let P : Matrix V (Fin n) ℝ := Matrix.of fun i r ↦ P_col r i
  let YStar : Matrix V (Fin n) ℝ := signedLapSqrt G * P
  refine ⟨YStar, ⟨P, rfl⟩, ?_, (lapMatrix_mul_eq_zero_of_isConsensual G hopt'.1).symm,
    fun w k ↦ (signedLaplacian_mul_eq_zero_of_isConsensual w k hopt'.1).symm⟩
  have hLP : G.lapMatrix ℝ * P = -collectiveGrad f XStar := by
    ext i r
    have h := congrFun (hP_col r) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, Matrix.of_apply,
      Matrix.neg_apply] using h
  have hNY : signedLapSqrt G * YStar = -collectiveGrad f XStar := by
    calc
      signedLapSqrt G * YStar
        = (signedLapSqrt G * signedLapSqrt G) * P := by
            simp only [YStar, Matrix.mul_assoc]
      _ = G.lapMatrix ℝ * P := by rw [signedLapSqrt_mul_self G]
      _ = -collectiveGrad f XStar := hLP
  rw [hNY, add_neg_cancel]

/-- Supporting Lemma 4 (`\label{eq:l4}`, primal gradient recursion):
`∇f(X^{k+1}) = ∇f(X^*) - (Λ^{k+1} - Λ^*) + L_+^k (Z^k - Z^{k+1}) + 2 D^k E^{k+1}`. -/
theorem dwadmm_shifted_grad_eq {G : SimpleGraph V}
    {m : ByzantineModel V} {f : V → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : DynamicEdgeWeights G} {traj : DWADMMTraj V n}
    (hbyz : IsValidByzantineTrajectory m traj) (halg : IsMatrixLevelDWADMM f w traj)
    {XStar LambdaStar : Matrix V (Fin n) ℝ}
    (hopt_eq : 0 = collectiveGrad f XStar + LambdaStar) (k : ℕ) :
    collectiveGrad f (traj.primal (k + 1)) =
      collectiveGrad f XStar - (traj.dual (k + 1) - LambdaStar) +
        signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by
  have hl2 := signlessLaplacian_sub_received_eq hbyz halg k
  have hneg : -(signlessLaplacian w k * (traj.received (k + 1) - traj.received k)) =
      signlessLaplacian w k * (traj.received k - traj.received (k + 1)) := by
    rw [← Matrix.mul_neg]
    congr 1
    abel
  have hl2' : collectiveGrad f (traj.primal (k + 1)) =
      -traj.dual (k + 1) + signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by
    calc
      collectiveGrad f (traj.primal (k + 1))
        = -(-traj.dual (k + 1) - collectiveGrad f (traj.primal (k + 1))) -
            traj.dual (k + 1) := by abel
      _ = -(signlessLaplacian w k * (traj.received (k + 1) - traj.received k) -
            (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1))) - traj.dual (k + 1) := by
            rw [hl2]
      _ = -traj.dual (k + 1) +
            -(signlessLaplacian w k * (traj.received (k + 1) - traj.received k)) +
            (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by
            abel
      _ = -traj.dual (k + 1) + signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
            (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by
            rw [hneg]
  rw [hl2']
  calc
    -traj.dual (k + 1) + signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
        (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1))
      = (collectiveGrad f XStar + LambdaStar) - traj.dual (k + 1) +
          signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
          (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by
          rw [← hopt_eq, zero_sub]
    _ = collectiveGrad f XStar - (traj.dual (k + 1) - LambdaStar) +
          signlessLaplacian w k * (traj.received k - traj.received (k + 1)) +
          (2 : ℝ) • (weightedDegMatrix w k * traj.error (k + 1)) := by
          abel

/-- Supporting Lemma 4 (`\label{eq:l4}`, dual factor recursion):
`Y^{k+1} = Y^k + N M_0^{k-1} (Z^{k+1} - Z^*)` whenever `M^j` preserves the consensus subspace
`span(1)` (`M^j *ᵥ 1 = c_j • 1`). -/
theorem dualFactorSeq_succ_sub_star {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : ℕ → Matrix V V ℝ} {c : ℕ → ℝ} (hM_one : ∀ j : ℕ, M j *ᵥ (1 : V → ℝ) = c j • (1 : V → ℝ))
    (Z : ℕ → Matrix V (Fin n) ℝ) {ZStar : Matrix V (Fin n) ℝ} (hcons : IsConsensual ZStar)
    (k : ℕ) :
    dualFactorSeq G M Z (k + 1) =
      dualFactorSeq G M Z k + signedLapSqrt G * prevCumUpdate M k * (Z (k + 1) - ZStar) := by
  have hcons_step : ∀ {j : ℕ} {W : Matrix V (Fin n) ℝ},
      IsConsensual W → IsConsensual (M j * W) := by
    intro j W hW
    rw [isConsensual_def] at hW ⊢
    intro a b
    ext r
    simp only [rowVec_ofLp_apply, Matrix.mul_apply]
    by_cases hV : Nonempty V
    · obtain ⟨i₀⟩ := hV
      have hrow : ∀ l : V, W l r = W i₀ r := fun l ↦ by
        have h := congrFun (congrArg WithLp.ofLp (hW l i₀)) r
        simpa only [rowVec_ofLp_apply] using h
      have ha := congrFun (hM_one j) a
      have hb := congrFun (hM_one j) b
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply,
        smul_eq_mul] at ha hb
      calc
        ∑ l : V, M j a l * W l r
          = ∑ l : V, M j a l * W i₀ r := Finset.sum_congr rfl fun l _ ↦ by rw [hrow l]
        _ = (∑ l : V, M j a l) * W i₀ r := (Finset.sum_mul _ _ _).symm
        _ = c j * W i₀ r := by rw [ha]
        _ = (∑ l : V, M j b l) * W i₀ r := by rw [hb]
        _ = ∑ l : V, M j b l * W i₀ r := Finset.sum_mul _ _ _
        _ = ∑ l : V, M j b l * W l r := Finset.sum_congr rfl fun l _ ↦ by rw [hrow l]
    · exact False.elim (hV ⟨a⟩)
  have hcons_cum : ∀ (j : ℕ) {W : Matrix V (Fin n) ℝ},
      IsConsensual W → IsConsensual (prevCumUpdate M j * W) := by
    intro j
    induction j with
    | zero =>
      intro W hW
      simpa only [prevCumUpdate_zero, Matrix.one_mul] using hW
    | succ j ih =>
      intro W hW
      rw [prevCumUpdate_succ, Matrix.mul_assoc]
      exact ih (hcons_step hW)
  have hzero : signedLapSqrt G * prevCumUpdate M k * ZStar = 0 := by
    rw [Matrix.mul_assoc]
    exact signedLapSqrt_mul_eq_zero_of_isConsensual G (hcons_cum k hcons)
  rw [dualFactorSeq_succ, Matrix.mul_sub, hzero, sub_zero]

end SupportingLemmas

end Papers.arxiv_2508_11572
