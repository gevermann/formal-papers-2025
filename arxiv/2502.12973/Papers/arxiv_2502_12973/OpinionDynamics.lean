module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marino Kühne, Panagiotis D. Grontas, Giulia
   De Pasquale, Giuseppe Belgioioso, Florian Dörfler, John Lygeros, "Optimizing Social Network
   Interventions via Hypergradient-Based Recommender System Design", arXiv:2502.12973 (v1),
   https://arxiv.org/abs/2502.12973. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.UniformSpace.Matrix

/-!
# Lower-Level Friedkin–Johnsen Opinion Dynamics

This module formalizes Section 2.1 ("Lower Level -- Opinion Dynamics") and the reduced off-diagonal
weight parameterization (Section 2.2) of Kühne et al., *Optimizing Social Network Interventions via
Hypergradient-Based Recommender System Design* (`arXiv:2502.12973v1`).

## Main definitions and results

* `Papers.«arxiv-2502.12973».weightDomain`: the feasible domain $\mathcal{B}$ of nonnegative
  adjacency matrices with zero diagonal (no self-loops).
* `Papers.«arxiv-2502.12973».OffDiag`, `Papers.«arxiv-2502.12973».embedWeights`,
  `Papers.«arxiv-2502.12973».reducedWeightDomain`: the $m = n(n-1)$ off-diagonal edge variables
  and their linear embedding into $\mathbb{R}^{n \times n}$.
* `Papers.«arxiv-2502.12973».fjMatrix`: the system matrix $A(W) \in \mathbb{R}^{n \times n}$ with
  $A(W)_{ii} = 1 + \sum_{j} W_{ij}$ and $A(W)_{ij} = -W_{ij}$ for $i \neq j$.
* `Papers.«arxiv-2502.12973».isUnit_fjMatrix_of_mem_weightDomain`: Proposition 2.1 (invertibility of
  $A(W)$ for $W \in \mathcal{B}$ via strict row diagonal dominance).
* `Papers.«arxiv-2502.12973».fjStep`, `Papers.«arxiv-2502.12973».eqOpinion`,
  `Papers.«arxiv-2502.12973».fjStep_fixedPoint_iff_fjMatrix_mulVec`,
  `Papers.«arxiv-2502.12973».fjOrbit_tendsto_eqOpinion`: the discrete-time Friedkin–Johnsen update
  rule, characterization of equilibria via $A(W) y = s$, $[-1, 1]$ opinion invariance, and global
  geometric convergence of the dynamics to the unique equilibrium $y^\star(W) = A(W)^{-1} s$.
-/

namespace Papers.arxiv_2502_12973

public section

open Matrix Finset Filter
open scoped BigOperators Topology

section WeightDomain

/-- The set $\mathcal{B}$ of $n \times n$ real adjacency matrices with no self-loops ($W_{ii} = 0$)
and nonnegative edge weights ($W_{ij} \ge 0$), as defined in Section 2.1. -/
def weightDomain (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {W | (∀ i, W i i = 0) ∧ ∀ i j, 0 ≤ W i j}

@[simp]
theorem mem_weightDomain_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} :
    W ∈ weightDomain n ↔ (∀ i, W i i = 0) ∧ ∀ i j, 0 ≤ W i j :=
  Iff.rfl

theorem zero_mem_weightDomain (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ weightDomain n :=
  ⟨fun _ => rfl, fun _ _ => le_refl 0⟩

theorem convex_weightDomain (n : ℕ) : Convex ℝ (weightDomain n) := by
  intro W₁ hW₁ W₂ hW₂ a b ha hb _
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp [hW₁.1 i, hW₂.1 i]
  · exact add_nonneg (mul_nonneg ha (hW₁.2 i j)) (mul_nonneg hb (hW₂.2 i j))

theorem isClosed_weightDomain (n : ℕ) : IsClosed (weightDomain n) := by
  have hdiag : IsClosed {W : Matrix (Fin n) (Fin n) ℝ | ∀ i, W i i = 0} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    exact isClosed_eq
      ((continuous_apply i).comp (continuous_pi_iff.mp continuous_id i)) continuous_const
  have hnonneg : IsClosed {W : Matrix (Fin n) (Fin n) ℝ | ∀ i j, 0 ≤ W i j} := by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun j => ?_
    exact isClosed_le continuous_const
      ((continuous_apply j).comp (continuous_pi_iff.mp continuous_id i))
  exact hdiag.inter hnonneg

/-- The index set of directed off-diagonal node pairs $(i, j)$ with $i \neq j$, corresponding to
the $m = n(n-1)$ decision variables obtained after dropping self-loops (Section 2.2). -/
abbrev OffDiag (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 ≠ p.2}

theorem card_offDiag (n : ℕ) : Fintype.card (OffDiag n) = n * (n - 1) := by
  have hcard : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card :=
    Fintype.card_subtype _
  rw [hcard]
  have hcompl : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2) =
      Finset.univ \ (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
    ext p
    simp
  rw [hcompl, Finset.card_sdiff]
  have hsub : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) ⊆ Finset.univ :=
    Finset.filter_subset _ _
  rw [Finset.inter_eq_left.mpr hsub]
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨i, j⟩
      simp [eq_comm]
    rw [this, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    rw [hmul, Nat.add_sub_cancel]

/-- Linear embedding of an off-diagonal weight vector $w \in \mathbb{R}^m$ into an $n \times n$
adjacency matrix $W \in \mathbb{R}^{n \times n}$ with zero diagonal. -/
def embedWeights {n : ℕ} : (OffDiag n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun w := Matrix.of fun i j => if h : i = j then 0 else w ⟨(i, j), h⟩
  map_add' w₁ w₂ := by
    ext i j
    by_cases h : i = j <;> simp [h]
  map_smul' c w := by
    ext i j
    by_cases h : i = j <;> simp [h]

@[simp]
theorem embedWeights_apply_diag {n : ℕ} (w : OffDiag n → ℝ) (i : Fin n) :
    embedWeights w i i = 0 := by
  simp [embedWeights]

@[simp]
theorem embedWeights_apply_ne {n : ℕ} (w : OffDiag n → ℝ) {i j : Fin n} (h : i ≠ j) :
    embedWeights w i j = w ⟨(i, j), h⟩ := by
  simp [embedWeights, h]

/-- Linear extraction of off-diagonal edge weights from an $n \times n$ matrix. -/
@[expose] def extractWeights {n : ℕ} : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (OffDiag n → ℝ) where
  toFun W e := W e.1.1 e.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem extractWeights_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (e : OffDiag n) :
    extractWeights W e = W e.1.1 e.1.2 :=
  rfl

@[simp]
theorem extractWeights_embedWeights {n : ℕ} (w : OffDiag n → ℝ) :
    extractWeights (embedWeights w) = w := by
  ext ⟨⟨i, j⟩, h⟩
  simp [h]

theorem embedWeights_extractWeights_of_diag_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, W i i = 0) :
    embedWeights (extractWeights W) = W := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [hdiag i]
  · simp [h]

/-- The reduced weight domain $\mathcal{B}_{\mathrm{red}} = \{w \in \mathbb{R}^m \mid w \ge 0\}$
corresponding to $\mathcal{B}$ in off-diagonal coordinates. -/
def reducedWeightDomain (n : ℕ) : Set (OffDiag n → ℝ) :=
  {w | ∀ e, 0 ≤ w e}

@[simp]
theorem mem_reducedWeightDomain_iff {n : ℕ} {w : OffDiag n → ℝ} :
    w ∈ reducedWeightDomain n ↔ ∀ e, 0 ≤ w e :=
  Iff.rfl

theorem embedWeights_mem_weightDomain_iff {n : ℕ} {w : OffDiag n → ℝ} :
    embedWeights w ∈ weightDomain n ↔ w ∈ reducedWeightDomain n := by
  refine ⟨fun h ⟨⟨i, j⟩, hij⟩ => ?_, fun h => ⟨fun i => embedWeights_apply_diag w i, fun i j => ?_⟩⟩
  · simpa [hij] using h.2 i j
  · by_cases hij : i = j
    · subst hij
      simp
    · simpa [hij] using h ⟨(i, j), hij⟩

theorem convex_reducedWeightDomain (n : ℕ) : Convex ℝ (reducedWeightDomain n) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb _ e
  exact add_nonneg (mul_nonneg ha (hw₁ e)) (mul_nonneg hb (hw₂ e))

theorem isClosed_reducedWeightDomain (n : ℕ) : IsClosed (reducedWeightDomain n) := by
  rw [reducedWeightDomain, Set.ofPred_forall]
  exact isClosed_iInter fun e => isClosed_le continuous_const (continuous_apply e)

end WeightDomain

section FJMatrix

/-- The Friedkin–Johnsen equilibrium system matrix $A(W) \in \mathbb{R}^{n \times n}$ from
Equation (2), defined by $A(W)_{ii} = 1 + \sum_{j \in V} W_{ij}$ and $A(W)_{ij} = -W_{ij}$ for
$i \neq j$. -/
@[expose] def fjMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 + ∑ k, W i k else -W i j

theorem fjMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    fjMatrix W = Matrix.of fun i j => if i = j then 1 + ∑ k, W i k else -W i j :=
  rfl

/-- The Friedkin–Johnsen equilibrium system matrix parameterized by reduced off-diagonal weights
$w \in \mathbb{R}^m$. -/
@[expose] def fjMatrixReduced {n : ℕ} (w : OffDiag n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fjMatrix (embedWeights w)

theorem fjMatrixReduced_def {n : ℕ} (w : OffDiag n → ℝ) :
    fjMatrixReduced w = fjMatrix (embedWeights w) :=
  rfl

@[simp]
theorem fjMatrix_apply_diag {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    fjMatrix W i i = 1 + ∑ k, W i k := by
  simp [fjMatrix]

@[simp]
theorem fjMatrix_apply_ne {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (h : i ≠ j) :
    fjMatrix W i j = -W i j := by
  simp [fjMatrix, h]

@[simp]
theorem fjMatrixReduced_apply_diag {n : ℕ} (w : OffDiag n → ℝ) (i : Fin n) :
    fjMatrixReduced w i i = 1 + ∑ k, embedWeights w i k := by
  rw [fjMatrixReduced_def, fjMatrix_apply_diag]

@[simp]
theorem fjMatrixReduced_apply_ne {n : ℕ} (w : OffDiag n → ℝ) {i j : Fin n} (h : i ≠ j) :
    fjMatrixReduced w i j = -w ⟨(i, j), h⟩ := by
  rw [fjMatrixReduced_def, fjMatrix_apply_ne _ h, embedWeights_apply_ne]

theorem fjMatrix_mulVec_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (fjMatrix W *ᵥ y) i =
      (1 + ∑ j, W i j) * y i - ∑ j ∈ Finset.univ.erase i, W i j * y j := by
  simp only [mulVec, dotProduct]
  have hsplit : ∑ j : Fin n, fjMatrix W i j * y j =
      fjMatrix W i i * y i + ∑ j ∈ Finset.univ.erase i, fjMatrix W i j * y j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hsplit, fjMatrix_apply_diag]
  have herase : ∑ j ∈ Finset.univ.erase i, fjMatrix W i j * y j =
      -∑ j ∈ Finset.univ.erase i, W i j * y j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [fjMatrix_apply_ne W hne]
    ring
  rw [herase]
  ring

theorem fjMatrix_mulVec_apply_of_diag_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ i, W i i = 0) (y : Fin n → ℝ) (i : Fin n) :
    (fjMatrix W *ᵥ y) i = (1 + ∑ j, W i j) * y i - ∑ j, W i j * y j := by
  rw [fjMatrix_mulVec_apply]
  have hfull : ∑ j : Fin n, W i j * y j =
      W i i * y i + ∑ j ∈ Finset.univ.erase i, W i j * y j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hfull, hdiag i]
  ring

theorem fjMatrixReduced_mulVec_apply {n : ℕ} (w : OffDiag n → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (fjMatrixReduced w *ᵥ y) i =
      y i + ∑ j ∈ (Finset.univ.erase i).attach,
        w ⟨(i, j.1), (Finset.ne_of_mem_erase j.2).symm⟩ * (y i - y j.1) := by
  rw [fjMatrixReduced, fjMatrix_mulVec_apply_of_diag_zero (embedWeights_apply_diag w)]
  have hs1 : ∑ j : Fin n, embedWeights w i j =
      embedWeights w i i + ∑ j ∈ Finset.univ.erase i, embedWeights w i j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hs2 : ∑ j : Fin n, embedWeights w i j * y j =
      embedWeights w i i * y i + ∑ j ∈ Finset.univ.erase i, embedWeights w i j * y j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hs1, hs2, embedWeights_apply_diag]
  have hcomb : (1 + (0 + ∑ j ∈ Finset.univ.erase i, embedWeights w i j)) * y i -
      (0 * y i + ∑ j ∈ Finset.univ.erase i, embedWeights w i j * y j) =
      y i + ∑ j ∈ Finset.univ.erase i, embedWeights w i j * (y i - y j) := by
    rw [zero_add, zero_mul, zero_add, add_mul, one_mul, Finset.sum_mul, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hcomb, ← Finset.sum_attach]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : i ≠ j.1 := (Finset.ne_of_mem_erase j.2).symm
  rw [embedWeights_apply_ne w hne]

/-- Strict row diagonal dominance of $A(W)$ when $W \in \mathcal{B}$ (Proposition 2.1). -/
theorem strictlyRowDiagDominant_fjMatrix {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ weightDomain n) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, |fjMatrix W i j| < |fjMatrix W i i| := by
  have hrow_nonneg : 0 ≤ ∑ j : Fin n, W i j :=
    Finset.sum_nonneg fun j _ => hW.2 i j
  have hdiag : |fjMatrix W i i| = 1 + ∑ j : Fin n, W i j := by
    rw [fjMatrix_apply_diag, abs_of_pos (by linarith)]
  have hoff : ∑ j ∈ Finset.univ.erase i, |fjMatrix W i j| = ∑ j : Fin n, W i j := by
    have h1 : ∑ j ∈ Finset.univ.erase i, |fjMatrix W i j| =
        ∑ j ∈ Finset.univ.erase i, W i j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [fjMatrix_apply_ne W hne, abs_neg, abs_of_nonneg (hW.2 i j)]
    rw [h1]
    have hsplit : ∑ j : Fin n, W i j = W i i + ∑ j ∈ Finset.univ.erase i, W i j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hsplit, hW.1 i, zero_add]
  linarith

/-- If $W \in \mathcal{B}$ and $A(W) y = 0$, then $y = 0$ (Levy–Desplanques / Taussky diagonal
dominance argument). -/
theorem eq_zero_of_fjMatrix_mulVec_eq_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ weightDomain n) {y : Fin n → ℝ} (hy : fjMatrix W *ᵥ y = 0) : y = 0 := by
  by_contra hne
  have hex : ∃ i, y i ≠ 0 := Function.ne_iff.mp hne
  obtain ⟨i₀, hi₀⟩ := hex
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ (fun i => |y i|) hnonempty
  have hm_pos : 0 < |y m| := lt_of_lt_of_le (abs_pos.mpr hi₀) (hm i₀ (Finset.mem_univ i₀))
  have hrow0 : (fjMatrix W *ᵥ y) m = 0 := congr_fun hy m
  have hsplit : fjMatrix W m m * y m = -∑ j ∈ Finset.univ.erase m, fjMatrix W m j * y j := by
    have hsum : ∑ j : Fin n, fjMatrix W m j * y j =
        fjMatrix W m m * y m + ∑ j ∈ Finset.univ.erase m, fjMatrix W m j * y j :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)).symm
    change ∑ j : Fin n, fjMatrix W m j * y j = 0 at hrow0
    linarith
  have hbound :
      |fjMatrix W m m| * |y m| ≤ (∑ j ∈ Finset.univ.erase m, |fjMatrix W m j|) * |y m| := by
    calc
      |fjMatrix W m m| * |y m| = |fjMatrix W m m * y m| := (abs_mul _ _).symm
      _ = |∑ j ∈ Finset.univ.erase m, fjMatrix W m j * y j| := by rw [hsplit, abs_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase m, |fjMatrix W m j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase m, |fjMatrix W m j| * |y j| := by
          simp_rw [abs_mul]
      _ ≤ ∑ j ∈ Finset.univ.erase m, |fjMatrix W m j| * |y m| := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase m, |fjMatrix W m j|) * |y m| := (Finset.sum_mul _ _ _).symm
  have hstrict := strictlyRowDiagDominant_fjMatrix hW m
  nlinarith

/-- **Proposition 2.1 (Invertibility)**: For every $W \in \mathcal{B}$, $A(W)$ is invertible. -/
theorem isUnit_fjMatrix_of_mem_weightDomain {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ weightDomain n) : IsUnit (fjMatrix W) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨y, hy_ne, hy_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hy_ne (eq_zero_of_fjMatrix_mulVec_eq_zero hW hy_ker)

/-- For every reduced weight vector $w \in \mathcal{B}_{\mathrm{red}}$, $A(w)$ is invertible. -/
theorem isUnit_fjMatrixReduced_of_mem {n : ℕ} {w : OffDiag n → ℝ}
    (hw : w ∈ reducedWeightDomain n) : IsUnit (fjMatrixReduced w) :=
  isUnit_fjMatrix_of_mem_weightDomain (embedWeights_mem_weightDomain_iff.mpr hw)

/-- For every $W \in \mathcal{B}$, $A(W)^\top$ is invertible (used in the adjoint linear
system (9)). -/
theorem isUnit_fjMatrix_transpose_of_mem_weightDomain {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ weightDomain n) : IsUnit (fjMatrix W)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
  exact isUnit_fjMatrix_of_mem_weightDomain hW

/-- For every reduced weight vector $w \in \mathcal{B}_{\mathrm{red}}$, $A(w)^\top$ is
invertible. -/
theorem isUnit_fjMatrixReduced_transpose_of_mem {n : ℕ} {w : OffDiag n → ℝ}
    (hw : w ∈ reducedWeightDomain n) : IsUnit (fjMatrixReduced w)ᵀ :=
  isUnit_fjMatrix_transpose_of_mem_weightDomain (embedWeights_mem_weightDomain_iff.mpr hw)

end FJMatrix

section FJDynamics

/-- Single discrete-time Friedkin–Johnsen update step (Equation (1)):
$$y_i^{(t+1)} = \frac{s_i + \sum_{j \in V} W_{ij} y_j^{(t)}}{1 + \sum_{j \in V} W_{ij}}.$$ -/
@[expose] noncomputable def fjStep {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => (s i + ∑ j, W i j * y j) / (1 + ∑ j, W i j)

theorem fjStep_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s y : Fin n → ℝ) :
    fjStep W s y = fun i => (s i + ∑ j, W i j * y j) / (1 + ∑ j, W i j) :=
  rfl

/-- Trajectory $y^{(t)}$ of the discrete-time Friedkin–Johnsen dynamics starting at $y^{(0)}$. -/
@[expose] noncomputable def fjOrbit {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s y₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => y₀
  | t + 1 => fjStep W s (fjOrbit W s y₀ t)

@[simp]
theorem fjOrbit_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s y₀ : Fin n → ℝ) :
    fjOrbit W s y₀ 0 = y₀ := rfl

@[simp]
theorem fjOrbit_succ {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s y₀ : Fin n → ℝ) (t : ℕ) :
    fjOrbit W s y₀ (t + 1) = fjStep W s (fjOrbit W s y₀ t) := rfl

theorem fjRowDenom_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ weightDomain n)
    (i : Fin n) :
    0 < 1 + ∑ j, W i j := by
  have hnonneg : 0 ≤ ∑ j, W i j := Finset.sum_nonneg fun j _ => hW.2 i j
  linarith

/-- Equivalence between equilibria of the FJ update rule (1) and solutions of $A(W) y = s$ (2). -/
theorem fjStep_fixedPoint_iff_fjMatrix_mulVec {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ weightDomain n) (s y : Fin n → ℝ) :
    fjStep W s y = y ↔ fjMatrix W *ᵥ y = s := by
  constructor
  · intro hfix
    ext i
    have hi : (s i + ∑ j, W i j * y j) / (1 + ∑ j, W i j) = y i := congr_fun hfix i
    have hden : 1 + ∑ j, W i j ≠ 0 := ne_of_gt (fjRowDenom_pos hW i)
    rw [div_eq_iff hden] at hi
    rw [fjMatrix_mulVec_apply_of_diag_zero hW.1]
    linarith
  · intro hsys
    ext i
    have hi : (fjMatrix W *ᵥ y) i = s i := congr_fun hsys i
    rw [fjMatrix_mulVec_apply_of_diag_zero hW.1] at hi
    have hden : 1 + ∑ j, W i j ≠ 0 := ne_of_gt (fjRowDenom_pos hW i)
    simp only [fjStep]
    rw [div_eq_iff hden]
    linarith

/-- The equilibrium opinion vector $y^\star(W) = A(W)^{-1} s$ solving $A(W) y = s$. -/
@[expose] noncomputable def eqOpinion {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    Fin n → ℝ :=
  (fjMatrix W)⁻¹ *ᵥ s

theorem eqOpinion_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    eqOpinion W s = (fjMatrix W)⁻¹ *ᵥ s :=
  rfl

/-- The equilibrium opinion vector $y^\star(w)$ in reduced off-diagonal coordinates. -/
@[expose] noncomputable def eqOpinionReduced {n : ℕ} (w : OffDiag n → ℝ) (s : Fin n → ℝ) :
    Fin n → ℝ :=
  eqOpinion (embedWeights w) s

theorem eqOpinionReduced_def {n : ℕ} (w : OffDiag n → ℝ) (s : Fin n → ℝ) :
    eqOpinionReduced w s = eqOpinion (embedWeights w) s :=
  rfl

theorem fjMatrix_mulVec_eqOpinion {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ weightDomain n) (s : Fin n → ℝ) :
    fjMatrix W *ᵥ eqOpinion W s = s := by
  have hdet : IsUnit (fjMatrix W).det :=
    (Matrix.isUnit_iff_isUnit_det (fjMatrix W)).mp (isUnit_fjMatrix_of_mem_weightDomain hW)
  rw [eqOpinion, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

theorem fjMatrixReduced_mulVec_eqOpinionReduced {n : ℕ} {w : OffDiag n → ℝ}
    (hw : w ∈ reducedWeightDomain n) (s : Fin n → ℝ) :
    fjMatrixReduced w *ᵥ eqOpinionReduced w s = s :=
  fjMatrix_mulVec_eqOpinion (embedWeights_mem_weightDomain_iff.mpr hw) s

/-- **Proposition 2.1 (Uniqueness of equilibrium)**: For $W \in \mathcal{B}$, $y^\star(W)$ is the
unique solution of $A(W) y = s$ and the unique fixed point of the FJ update rule (1). -/
theorem eqOpinion_unique {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ weightDomain n)
    {s y : Fin n → ℝ} (hy : fjMatrix W *ᵥ y = s) :
    y = eqOpinion W s := by
  have hdiff : fjMatrix W *ᵥ (y - eqOpinion W s) = 0 := by
    rw [mulVec_sub, hy, fjMatrix_mulVec_eqOpinion hW, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_fjMatrix_mulVec_eq_zero hW hdiff)

/-- For $w \in \mathcal{B}_{\mathrm{red}}$, $y^\star(w)$ is the unique solution of $A(w) y = s$. -/
theorem eqOpinionReduced_unique {n : ℕ} {w : OffDiag n → ℝ} (hw : w ∈ reducedWeightDomain n)
    {s y : Fin n → ℝ} (hy : fjMatrixReduced w *ᵥ y = s) :
    y = eqOpinionReduced w s :=
  eqOpinion_unique (embedWeights_mem_weightDomain_iff.mpr hw) hy

theorem fjStep_eqOpinion {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ weightDomain n)
    (s : Fin n → ℝ) :
    fjStep W s (eqOpinion W s) = eqOpinion W s :=
  (fjStep_fixedPoint_iff_fjMatrix_mulVec hW s _).mpr (fjMatrix_mulVec_eqOpinion hW s)

theorem eqOpinion_eq_of_fjStep_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ weightDomain n)
    {s y : Fin n → ℝ} (hy : fjStep W s y = y) :
    y = eqOpinion W s :=
  eqOpinion_unique hW ((fjStep_fixedPoint_iff_fjMatrix_mulVec hW s y).mp hy)

/-- Invariance of the opinion interval $[-1, 1]$ under a single Friedkin–Johnsen step
(Section 2.1). -/
theorem fjStep_mem_Icc {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ weightDomain n)
    {s y : Fin n → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) (i : Fin n) :
    fjStep W s y i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hden : 0 < 1 + ∑ j, W i j := fjRowDenom_pos hW i
  have hsum_lo : ∑ j, W i j * (-1) ≤ ∑ j, W i j * y j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j).1 (hW.2 i j)
  have hsum_hi : ∑ j, W i j * y j ≤ ∑ j, W i j * 1 :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy j).2 (hW.2 i j)
  simp only [mul_neg_one, mul_one, Finset.sum_neg_distrib] at hsum_lo hsum_hi
  refine ⟨?_, ?_⟩
  · rw [fjStep, le_div_iff₀ hden]
    linarith [(hs i).1]
  · rw [fjStep, div_le_iff₀ hden]
    linarith [(hs i).2]

/-- Equilibrium opinions remain in $[-1, 1]$ whenever internal prejudices $s_i \in [-1, 1]$ and
$W \in \mathcal{B}$. -/
theorem eqOpinion_mem_Icc {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ weightDomain n)
    {s : Fin n → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) (i : Fin n) :
    eqOpinion W s i ∈ Set.Icc (-1 : ℝ) 1 := by
  set y := eqOpinion W s
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ y hnonempty
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ y hnonempty
  have hfix_max : fjStep W s y imax = y imax := congr_fun (fjStep_eqOpinion hW s) imax
  have hfix_min : fjStep W s y imin = y imin := congr_fun (fjStep_eqOpinion hW s) imin
  have hden_max : 0 < 1 + ∑ j, W imax j := fjRowDenom_pos hW imax
  have hden_min : 0 < 1 + ∑ j, W imin j := fjRowDenom_pos hW imin
  have hmax_le : y imax ≤ 1 := by
    rw [fjStep, div_eq_iff (ne_of_gt hden_max)] at hfix_max
    have hsum : ∑ j, W imax j * y j ≤ ∑ j, W imax j * y imax :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (hW.2 imax j)
    rw [← Finset.sum_mul] at hsum
    linarith [(hs imax).2]
  have hmin_ge : -1 ≤ y imin := by
    rw [fjStep, div_eq_iff (ne_of_gt hden_min)] at hfix_min
    have hsum : ∑ j, W imin j * y imin ≤ ∑ j, W imin j * y j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (himin j (Finset.mem_univ j)) (hW.2 imin j)
    rw [← Finset.sum_mul] at hsum
    linarith [(hs imin).1]
  exact ⟨le_trans hmin_ge (himin i (Finset.mem_univ i)),
    le_trans (himax i (Finset.mem_univ i)) hmax_le⟩

/-- **Global Convergence of FJ Dynamics**: For any $W \in \mathcal{B}$, initial opinion $y^{(0)}$,
and prejudice vector $s$, the discrete-time FJ iterates $y^{(t)}$ converge to the unique
equilibrium $y^\star(W)$ as $t \to \infty$. -/
theorem fjOrbit_tendsto_eqOpinion {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ weightDomain n) (s y₀ : Fin n → ℝ) :
    Tendsto (fun t => fjOrbit W s y₀ t) atTop (𝓝 (eqOpinion W s)) := by
  by_cases hn : n = 0
  · subst hn
    have heq : ∀ t, fjOrbit W s y₀ t = eqOpinion W s := fun _ => funext fun i => Fin.elim0 i
    simp_rw [heq]
    exact tendsto_const_nhds
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    let q : ℝ := Finset.sup' Finset.univ hne fun i =>
      (∑ j, W i j) / (1 + ∑ j, W i j)
    have hq_nonneg : 0 ≤ q := by
      rcases hne with ⟨i₀, hi₀⟩
      refine le_trans ?_ (Finset.le_sup' (fun i => (∑ j, W i j) / (1 + ∑ j, W i j)) hi₀)
      exact div_nonneg (Finset.sum_nonneg fun j _ => hW.2 i₀ j) (le_of_lt (fjRowDenom_pos hW i₀))
    have hq_lt_one : q < 1 := by
      rw [Finset.sup'_lt_iff]
      intro i _
      have hden : 0 < 1 + ∑ j, W i j := fjRowDenom_pos hW i
      rw [div_lt_one hden]
      linarith
    have hstep_contr : ∀ y : Fin n → ℝ,
        ‖fjStep W s y - eqOpinion W s‖ ≤ q * ‖y - eqOpinion W s‖ := by
      intro y
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hq_nonneg (norm_nonneg _))]
      intro i
      have hfix : eqOpinion W s i = fjStep W s (eqOpinion W s) i :=
        (congr_fun (fjStep_eqOpinion hW s) i).symm
      rw [Pi.sub_apply, Real.norm_eq_abs, hfix, fjStep, fjStep, ← sub_div,
        abs_div, abs_of_pos (fjRowDenom_pos hW i)]
      have hnum : |(s i + ∑ j, W i j * y j) - (s i + ∑ j, W i j * eqOpinion W s j)| ≤
          (∑ j, W i j) * ‖y - eqOpinion W s‖ := by
        have heq : (s i + ∑ j, W i j * y j) - (s i + ∑ j, W i j * eqOpinion W s j) =
            ∑ j, W i j * (y j - eqOpinion W s j) := by
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        calc
          |∑ j, W i j * (y j - eqOpinion W s j)|
              ≤ ∑ j, |W i j * (y j - eqOpinion W s j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, W i j * |y j - eqOpinion W s j| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hW.2 i j)]
          _ ≤ ∑ j, W i j * ‖y - eqOpinion W s‖ := by
              refine Finset.sum_le_sum fun j _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (hW.2 i j)
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - eqOpinion W s) j
          _ = (∑ j, W i j) * ‖y - eqOpinion W s‖ := (Finset.sum_mul _ _ _).symm
      calc
        |(s i + ∑ j, W i j * y j) - (s i + ∑ j, W i j * eqOpinion W s j)| / (1 + ∑ j, W i j)
            ≤ ((∑ j, W i j) * ‖y - eqOpinion W s‖) / (1 + ∑ j, W i j) :=
              div_le_div_of_nonneg_right hnum (le_of_lt (fjRowDenom_pos hW i))
        _ = ((∑ j, W i j) / (1 + ∑ j, W i j)) * ‖y - eqOpinion W s‖ :=
              (div_mul_eq_mul_div _ _ _).symm
        _ ≤ q * ‖y - eqOpinion W s‖ :=
              mul_le_mul_of_nonneg_right
                (Finset.le_sup' (fun k => (∑ j, W k j) / (1 + ∑ j, W k j)) (Finset.mem_univ i))
                (norm_nonneg _)
    have hgeom : ∀ t : ℕ, ‖fjOrbit W s y₀ t - eqOpinion W s‖ ≤ q ^ t * ‖y₀ - eqOpinion W s‖ := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
        calc
          ‖fjOrbit W s y₀ (k + 1) - eqOpinion W s‖
              ≤ q * ‖fjOrbit W s y₀ k - eqOpinion W s‖ := hstep_contr _
          _ ≤ q * (q ^ k * ‖y₀ - eqOpinion W s‖) := mul_le_mul_of_nonneg_left ih hq_nonneg
          _ = q ^ (k + 1) * ‖y₀ - eqOpinion W s‖ := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hgeom ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const
      ‖y₀ - eqOpinion W s‖

end FJDynamics

end

end Papers.arxiv_2502_12973
