module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuojun Tian, Mehdi Bennis, "Compositional
   Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective",
   arXiv:2511.08707 (v1), https://arxiv.org/abs/2511.08707v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.PartitionedPinv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Section II: System Model and Maximal Coding Rate Reduction

Formalizes Section II of Zhuojun Tian and Mehdi Bennis, *"Compositional Distributed Learning for
Multi-View Perception: A Maximal Coding Rate Reduction Perspective"* (`arXiv:2511.08707v1`):
the decentralized multi-agent system model (`Full.tex:90-99`), the whole-space coding rate
$R(\bm{Z}, \epsilon)$ (Equation (1), `Full.tex:102-105`), the class-conditional
coding rate $R^c(\bm{Z}, \epsilon \mid \bm{\Pi})$ (Equation (2),
`Full.tex:108-111`) together with its class-block representation, and the Maximal Coding Rate
Reduction ($\text{MCR}^2$) objective $\mathcal{M}(\bm{Z})$ (Equation (3),
`Full.tex:113-116`).

## Main declarations

* `Papers.arxiv_2511_08707.MultiViewNetwork`: decentralized multi-agent communication network on
  an undirected graph $\mathcal{G}$ with $N$ distributed agents and per-agent encoders
  $\bm{Z}_i = f_i(\bm{X}_i, \bm{\theta}_i) \in \mathbb{R}^{d \times m_i}$ (`Full.tex:91-98`).
* `Papers.arxiv_2511_08707.codingScale`, `Papers.arxiv_2511_08707.codingMatrix`,
  `Papers.arxiv_2511_08707.codingRate`: the scalar $\frac{d}{m \epsilon^2}$, matrix
  $\bm{I}_d + \frac{d}{m \epsilon^2} \bm{Z}\bm{Z}^\top$, and coding rate
  $R(\bm{Z}, \epsilon) = \frac{1}{2} \log\det(\bm{I}_d + \frac{d}{m \epsilon^2}\bm{Z}\bm{Z}^\top)$
  (Equation (1)).
* `Papers.arxiv_2511_08707.classCodingRate`: multi-class coding rate
  $R^c(\bm{Z}, \epsilon \mid \bm{\Pi}) = \sum_{k=1}^K \frac{\mathrm{tr}(\bm{\Pi}_k)}{2m}
  \log\det(\bm{I}_d + \frac{d}{\mathrm{tr}(\bm{\Pi}_k)\epsilon^2}\bm{Z}\bm{\Pi}_k\bm{Z}^\top)$
  (Equation (2)).
* `Papers.arxiv_2511_08707.blockClassCodingRate`: multi-class coding rate expressed in terms of
  per-class feature blocks $\bm{Z}_{i,k} \in \mathbb{R}^{d \times m_{i,k}}$, proved equal to
  `classCodingRate` when $\bm{\Pi}_k$ are the class-block indicator diagonal matrices
  (`classCodingRate_eq_blockClassCodingRate`).
* `Papers.arxiv_2511_08707.mcr2Objective`, `Papers.arxiv_2511_08707.blockMcr2Objective`:
  the $\text{MCR}^2$ discrimination objective $\mathcal{M}(\bm{Z}) = R(\bm{Z}, \epsilon) -
  R^c(\bm{Z}, \epsilon \mid \bm{\Pi})$ (Equation (3)).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2511_08707

/-! ### 1. Section II-A: Decentralized Multi-Agent System Model -/

/-- Decentralized multi-agent communication network (`Full.tex:91-98`): an undirected graph
$\mathcal{G}$ on $N$ agents with feature dimension $d$, per-agent sample counts $m_i$, and local
feature encoders $f_i(\bm{X}_i, \bm{\theta}_i) \in \mathbb{R}^{d \times m_i}$. -/
@[ext]
structure MultiViewNetwork (N d : ℕ) (m : Fin N → ℕ) (Input Param : Fin N → Type*) where
  /-- Undirected communication graph $\mathcal{G}$ over the $N$ agents. -/
  graph : SimpleGraph (Fin N)
  /-- Local representation learning encoder $f_i(\bm{X}_i, \bm{\theta}_i)$ at agent $i$. -/
  encoder : (i : Fin N) → Input i → Param i → Matrix (Fin d) (Fin (m i)) ℝ

/-- Output feature matrix $\bm{Z}_i = f_i(\bm{X}_i, \bm{\theta}_i) \in \mathbb{R}^{d \times m_i}$
of agent $i$ (`Full.tex:96-98`). -/
def MultiViewNetwork.outputFeatures {N d : ℕ} {m : Fin N → ℕ} {Input Param : Fin N → Type*}
    (net : MultiViewNetwork N d m Input Param) (i : Fin N) (X : Input i) (θ : Param i) :
    Matrix (Fin d) (Fin (m i)) ℝ :=
  net.encoder i X θ

/-- Definitional expansion of `MultiViewNetwork.outputFeatures`. -/
theorem MultiViewNetwork.outputFeatures_def {N d : ℕ} {m : Fin N → ℕ}
    {Input Param : Fin N → Type*} (net : MultiViewNetwork N d m Input Param)
    (i : Fin N) (X : Input i) (θ : Param i) :
    net.outputFeatures i X θ = net.encoder i X θ := by rfl

@[simp]
theorem MultiViewNetwork.outputFeatures_apply {N d : ℕ} {m : Fin N → ℕ}
    {Input Param : Fin N → Type*} (net : MultiViewNetwork N d m Input Param)
    (i : Fin N) (X : Input i) (θ : Param i) (r : Fin d) (c : Fin (m i)) :
    net.outputFeatures i X θ r c = net.encoder i X θ r c := by rfl

/-! ### 2. Section II-B: Whole-Space Coding Rate (Equation (1)) -/

/-- The coding-rate scaling factor $\alpha = \frac{d}{m \epsilon^2}$ appearing in Equation (1)
(`\label{eqR}`, `Full.tex:104`). -/
noncomputable def codingScale (d : ℕ) (m : ℝ) (ε : ℝ) : ℝ :=
  (d : ℝ) / (m * ε ^ 2)

/-- Definitional expansion of `codingScale`. -/
theorem codingScale_def (d : ℕ) (m : ℝ) (ε : ℝ) :
    codingScale d m ε = (d : ℝ) / (m * ε ^ 2) := by rfl

/-- `codingScale d m ε` is nonnegative whenever $m \ge 0$. -/
theorem codingScale_nonneg (d : ℕ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) :
    0 ≤ codingScale d m ε := by
  rw [codingScale_def]
  exact div_nonneg (Nat.cast_nonneg d) (mul_nonneg hm (sq_nonneg ε))

/-- `codingScale d m ε` is strictly positive whenever $0 < d$, $0 < m$, and $\epsilon \neq 0$. -/
theorem codingScale_pos {d : ℕ} (hd : 0 < d) {m : ℝ} (hm : 0 < m) {ε : ℝ} (hε : ε ≠ 0) :
    0 < codingScale d m ε := by
  rw [codingScale_def]
  exact div_pos (Nat.cast_pos.mpr hd) (mul_pos hm (sq_pos_of_ne_zero hε))

/-- The regularized Gram matrix $\bm{I}_d + \frac{d}{m \epsilon^2} \bm{Z}\bm{Z}^\top \in
\mathbb{R}^{d \times d}$ inside the log-determinant of Equation (1). -/
noncomputable def codingMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (m : ℝ) (ε : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + codingScale d m ε • (Z * Zᵀ)

/-- Definitional expansion of `codingMatrix`. -/
theorem codingMatrix_def {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (m : ℝ) (ε : ℝ) :
    codingMatrix Z m ε = 1 + codingScale d m ε • (Z * Zᵀ) := by rfl

@[simp]
theorem codingMatrix_zero {d : ℕ} {ι : Type*} [Fintype ι] (m : ℝ) (ε : ℝ) :
    codingMatrix (0 : Matrix (Fin d) ι ℝ) m ε = 1 := by
  simp [codingMatrix_def]

/-- For any feature matrix $\bm{Z}$ and $m \ge 0$, the scaled outer product
$\frac{d}{m\epsilon^2}\bm{Z}\bm{Z}^\top$ is positive semidefinite. -/
theorem posSemidef_codingScale_smul_mul_transpose {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) :
    (codingScale d m ε • (Z * Zᵀ)).PosSemidef := by
  have hconj : Zᴴ = Zᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
  have hZZ : (Z * Zᵀ).PosSemidef := hconj ▸ Z.posSemidef_self_mul_conjTranspose
  exact hZZ.smul (codingScale_nonneg d hm ε)

/-- For any feature matrix $\bm{Z}$ and $m \ge 0$, `codingMatrix Z m ε` is strictly positive
definite. -/
theorem posDef_codingMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) :
    (codingMatrix Z m ε).PosDef := by
  rw [codingMatrix_def]
  exact Matrix.PosDef.one.add_posSemidef (posSemidef_codingScale_smul_mul_transpose Z hm ε)

/-- For any feature matrix $\bm{Z}$ and $m \ge 0$,
$1 \le \det(\bm{I}_d + \frac{d}{m\epsilon^2}\bm{Z}\bm{Z}^\top)$. -/
theorem one_le_det_codingMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) :
    1 ≤ (codingMatrix Z m ε).det := by
  rw [codingMatrix_def]
  exact (posSemidef_codingScale_smul_mul_transpose Z hm ε).one_le_det_one_add

/-- For any feature matrix $\bm{Z}$ and $m \ge 0$, `0 < (codingMatrix Z m ε).det`, ensuring that
`Real.log (codingMatrix Z m ε).det` is always evaluated in the positive domain of `Real.log`. -/
theorem det_codingMatrix_pos {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) {m : ℝ} (hm : 0 ≤ m) (ε : ℝ) :
    0 < (codingMatrix Z m ε).det :=
  lt_of_lt_of_le zero_lt_one (one_le_det_codingMatrix Z hm ε)

/-- **Whole-space coding rate** (Equation (1), `Full.tex:102-105`):
$$R(\bm{Z}, \epsilon) = \frac{1}{2}\log\det\left(\bm{I}_d +
\frac{d}{m\epsilon^2}\bm{Z}\bm{Z}^\top\right)$$
for a feature matrix $\bm{Z} \in \mathbb{R}^{d \times m}$ with sample count $m = |\iota|$. -/
noncomputable def codingRate {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (codingMatrix Z (Fintype.card ι : ℝ) ε).det

/-- Definitional expansion of `codingRate`. -/
theorem codingRate_def {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) :
    codingRate Z ε =
      (1 / 2 : ℝ) * Real.log (1 + ((d : ℝ) / ((Fintype.card ι : ℝ) * ε ^ 2)) • (Z * Zᵀ)).det := by
  rfl

/-- The coding rate $R(\bm{Z}, \epsilon)$ is always nonnegative. -/
theorem codingRate_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) :
    0 ≤ codingRate Z ε := by
  rw [codingRate]
  exact mul_nonneg (by positivity)
    (Real.log_nonneg (one_le_det_codingMatrix Z (Nat.cast_nonneg _) ε))

/-- The coding rate of the zero feature matrix vanishes. -/
@[simp]
theorem codingRate_zero {d : ℕ} {ι : Type*} [Fintype ι] (ε : ℝ) :
    codingRate (0 : Matrix (Fin d) ι ℝ) ε = 0 := by
  simp [codingRate]

/-- Dual sample-space representation of the coding matrix determinant via Sylvester's determinant
identity: $\det(\bm{I}_d + \alpha \bm{Z}\bm{Z}^\top) =
\det(\bm{I}_m + \alpha \bm{Z}^\top\bm{Z})$. -/
theorem det_codingMatrix_eq_det_one_add_transpose_mul {d : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Z : Matrix (Fin d) ι ℝ) (m : ℝ) (ε : ℝ) :
    (codingMatrix Z m ε).det = (1 + codingScale d m ε • (Zᵀ * Z)).det := by
  rw [codingMatrix_def, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

/-- Relationship between `codingRate` and `codingMatrix`. -/
theorem codingRate_eq_half_log_det_codingMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) :
    codingRate Z ε = (1 / 2 : ℝ) * Real.log (codingMatrix Z (Fintype.card ι : ℝ) ε).det := by
  rw [codingRate_def, ← codingScale_def, ← codingMatrix_def]

/-- Reindexing columns of $\bm{Z}$ along an equivalence preserves $\bm{Z}\bm{Z}^\top$. -/
theorem mul_transpose_submatrix_equiv {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Z : Matrix (Fin d) ι ℝ) (e : κ ≃ ι) :
    (Z.submatrix id e) * (Z.submatrix id e)ᵀ = Z * Zᵀ := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
  exact Equiv.sum_comp e fun i ↦ Z r i * Z s i

/-- Reindexing columns of $\bm{Z}$ along an equivalence leaves `codingRate` invariant. -/
theorem codingRate_submatrix_equiv {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Z : Matrix (Fin d) ι ℝ) (e : κ ≃ ι) (ε : ℝ) :
    codingRate (Z.submatrix id e) ε = codingRate Z ε := by
  rw [codingRate_eq_half_log_det_codingMatrix, codingRate_eq_half_log_det_codingMatrix,
    codingMatrix_def, codingMatrix_def, mul_transpose_submatrix_equiv, Fintype.card_congr e]

/-- Strict positivity of the coding rate: when $0 < d$, $\epsilon \neq 0$, and $\bm{Z} \neq 0$,
we have $0 < R(\bm{Z}, \epsilon)$. -/
theorem codingRate_pos {d : ℕ} {ι : Type*} [Fintype ι]
    {Z : Matrix (Fin d) ι ℝ} (hd : 0 < d) {ε : ℝ} (hε : ε ≠ 0) (hZ : Z ≠ 0) :
    0 < codingRate Z ε := by
  classical
  have hne : ∃ r₀ : Fin d, ∃ c₀ : ι, Z r₀ c₀ ≠ 0 := by
    by_contra h
    apply hZ
    ext r c
    by_contra hrc
    exact h ⟨r, c, hrc⟩
  rcases hne with ⟨r₀, c₀, hrc₀⟩
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨c₀⟩)
  have hα : 0 < codingScale d (Fintype.card ι : ℝ) ε := codingScale_pos hd hm_pos hε
  let col0 : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun r _ ↦ Z r c₀
  let Z' : Matrix (Fin d) {c : ι // c ≠ c₀} ℝ := Matrix.of fun r c ↦ Z r c.1
  have hZZt : Z * Zᵀ = col0 * col0ᵀ + Z' * Z'ᵀ := by
    ext r s
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, col0, Z',
      Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [← Finset.add_sum_erase Finset.univ (fun c : ι ↦ Z r c * Z s c) (Finset.mem_univ c₀)]
    congr 1
    exact Finset.sum_subtype (Finset.univ.erase c₀)
      (fun c ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ c)))
      (fun c ↦ Z r c * Z s c)
  let B : Matrix (Fin d) (Fin d) ℝ := 1 + codingScale d (Fintype.card ι : ℝ) ε • (col0 * col0ᵀ)
  let R : Matrix (Fin d) (Fin d) ℝ := codingScale d (Fintype.card ι : ℝ) ε • (Z' * Z'ᵀ)
  have hB : B.PosSemidef :=
    (Matrix.PosDef.one.add_posSemidef
      (posSemidef_codingScale_smul_mul_transpose col0 hm_pos.le ε)).posSemidef
  have hR : R.PosSemidef := posSemidef_codingScale_smul_mul_transpose Z' hm_pos.le ε
  have hdecomp : codingMatrix Z (Fintype.card ι : ℝ) ε = B + R := by
    rw [codingMatrix_def, hZZt, smul_add, add_assoc]
  have hB_det : B.det = 1 + codingScale d (Fintype.card ι : ℝ) ε * ∑ r : Fin d, Z r c₀ ^ 2 := by
    dsimp only [B]
    rw [← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul,
      Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul]
    congr 2
    simp [Matrix.mul_apply, col0, sq]
  have hsum_pos : 0 < ∑ r : Fin d, Z r c₀ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hrc₀)
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg (Z r c₀)) (Finset.mem_univ r₀))
  have hone_lt : 1 < (codingMatrix Z (Fintype.card ι : ℝ) ε).det := by
    have h1 : 1 < B.det := by
      rw [hB_det]
      linarith [mul_pos hα hsum_pos]
    exact h1.trans_le (hdecomp ▸ hB.det_le_det_add hR)
  rw [codingRate_eq_half_log_det_codingMatrix]
  exact mul_pos (by positivity) (Real.log_pos hone_lt)

/-! ### 3. Section II-B: Multi-Class Coding Rate (Equation (2)) and MCR² Objective (Equation (3)) -/

/-- **Class-conditional coding rate** (Equation (2), `Full.tex:108-111`):
$$R^c(\bm{Z}, \epsilon \mid \bm{\Pi}) = \sum_{k=1}^K \frac{\mathrm{tr}(\bm{\Pi}_k)}{2m}
\log\det\left(\bm{I}_d + \frac{d}{\mathrm{tr}(\bm{\Pi}_k)\epsilon^2}
\bm{Z}\bm{\Pi}_k\bm{Z}^\top\right),$$
where $\bm{\Pi}_k$ is the diagonal class-membership matrix for class $k$. -/
noncomputable def classCodingRate {d K : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) : ℝ :=
  ∑ k : Fin K,
    ((Pi_k k).trace / (2 * (Fintype.card ι : ℝ))) *
      Real.log (1 + ((d : ℝ) / ((Pi_k k).trace * ε ^ 2)) • (Z * Pi_k k * Zᵀ)).det

/-- Definitional expansion of `classCodingRate`. -/
theorem classCodingRate_def {d K : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) :
    classCodingRate Z ε Pi_k =
      ∑ k : Fin K,
        ((Pi_k k).trace / (2 * (Fintype.card ι : ℝ))) *
          Real.log (1 + ((d : ℝ) / ((Pi_k k).trace * ε ^ 2)) • (Z * Pi_k k * Zᵀ)).det := by
  rfl

/-- The class-conditional coding rate of the zero feature matrix vanishes. -/
@[simp]
theorem classCodingRate_zero {d K : ℕ} {ι : Type*} [Fintype ι]
    (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) :
    classCodingRate (0 : Matrix (Fin d) ι ℝ) ε Pi_k = 0 := by
  simp [classCodingRate_def]

/-- When every class-membership matrix $\bm{\Pi}_k$ is positive semidefinite (in particular, any
diagonal matrix with nonnegative entries), `classCodingRate Z ε Pi_k` is nonnegative. -/
theorem classCodingRate_nonneg_of_posSemidef {d K : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) {Pi_k : Fin K → Matrix ι ι ℝ}
    (hPi : ∀ k : Fin K, (Pi_k k).PosSemidef) :
    0 ≤ classCodingRate Z ε Pi_k := by
  rw [classCodingRate_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  have htr : 0 ≤ (Pi_k k).trace := (hPi k).trace_nonneg
  have hpsd : (Z * Pi_k k * Zᵀ).PosSemidef := by
    have hconj : Zᵀ = Zᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj]
    exact (hPi k).mul_mul_conjTranspose_same Z
  have hscaled : (((d : ℝ) / ((Pi_k k).trace * ε ^ 2)) • (Z * Pi_k k * Zᵀ)).PosSemidef :=
    hpsd.smul (div_nonneg (Nat.cast_nonneg d) (mul_nonneg htr (sq_nonneg ε)))
  exact mul_nonneg (div_nonneg htr (by positivity))
    (Real.log_nonneg hscaled.one_le_det_one_add)

/-- **Maximal Coding Rate Reduction ($\text{MCR}^2$) objective** (Equation (3),
`Full.tex:113-116`):
$$\mathcal{M}(\bm{Z}) = R(\bm{Z}, \epsilon) - R^c(\bm{Z}, \epsilon \mid \bm{\Pi}).$$ -/
noncomputable def mcr2Objective {d K : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) : ℝ :=
  codingRate Z ε - classCodingRate Z ε Pi_k

/-- Definitional expansion of `mcr2Objective`. -/
theorem mcr2Objective_def {d K : ℕ} {ι : Type*} [Fintype ι]
    (Z : Matrix (Fin d) ι ℝ) (ε : ℝ) (Pi_k : Fin K → Matrix ι ι ℝ) :
    mcr2Objective Z ε Pi_k = codingRate Z ε - classCodingRate Z ε Pi_k := by rfl

/-! ### 4. Class-Block Partitioned Representation of $\bm{Z}_i$, $\bm{\Pi}_k$, and $R^c$ -/

/-- Extraction of the $k$-th class block $\bm{Z}_{i,k} \in \mathbb{R}^{d \times m_{i,k}}$ from
a contiguous output feature matrix $\bm{Z}_i \in \mathbb{R}^{d \times \sum_k m_{i,k}}$
(`Full.tex:96-98, 137`). -/
def extractClassBlock {d K : ℕ} {m_k : Fin K → ℕ}
    (Z : Matrix (Fin d) (Fin (∑ k : Fin K, m_k k)) ℝ) (k : Fin K) :
    Matrix (Fin d) (Fin (m_k k)) ℝ :=
  Matrix.of fun r j ↦ Z r (finSigmaFinEquiv ⟨k, j⟩)

/-- Definitional expansion of `extractClassBlock`. -/
theorem extractClassBlock_def {d K : ℕ} {m_k : Fin K → ℕ}
    (Z : Matrix (Fin d) (Fin (∑ k : Fin K, m_k k)) ℝ) (k : Fin K) :
    extractClassBlock Z k = Matrix.of fun r j ↦ Z r (finSigmaFinEquiv ⟨k, j⟩) := by rfl

@[simp]
theorem extractClassBlock_apply {d K : ℕ} {m_k : Fin K → ℕ}
    (Z : Matrix (Fin d) (Fin (∑ k : Fin K, m_k k)) ℝ)
    (k : Fin K) (r : Fin d) (j : Fin (m_k k)) :
    extractClassBlock Z k r j = Z r (finSigmaFinEquiv ⟨k, j⟩) := by rfl

/-- Reassembling the extracted class blocks of a contiguous matrix $\bm{Z}$ recovers $\bm{Z}$
under `finSigmaFinEquiv.symm`. -/
theorem sigmaFromCols_extractClassBlock {d K : ℕ} {m_k : Fin K → ℕ}
    (Z : Matrix (Fin d) (Fin (∑ k : Fin K, m_k k)) ℝ) :
    (Matrix.sigmaFromCols (extractClassBlock Z)).submatrix id finSigmaFinEquiv.symm = Z := by
  ext r j
  simp [extractClassBlock_apply, Matrix.sigmaFromCols_apply]

/-- Extracting the $k$-th class block from reindexed `Matrix.sigmaFromCols Z_k` recovers
`Z_k k`. -/
@[simp]
theorem extractClassBlock_sigmaFromCols {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (k : Fin K) :
    extractClassBlock ((Matrix.sigmaFromCols Z_k).submatrix id finSigmaFinEquiv.symm) k =
      Z_k k := by
  ext r j
  simp [extractClassBlock_apply, Matrix.sigmaFromCols_apply]

/-- Total sample count across class blocks equals the cardinality of the partitioned sample
index $\Sigma_{k=1}^K \mathrm{Fin}(m_{i,k})$. -/
theorem card_sigma_fin_eq_sum {K : ℕ} (m_k : Fin K → ℕ) :
    (Fintype.card (Σ k : Fin K, Fin (m_k k)) : ℝ) = ∑ j : Fin K, (m_k j : ℝ) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.cast_sum]

/-- The diagonal class-membership indicator matrix $\bm{\Pi}_k$ on the partitioned sample index
$\Sigma_{k=1}^K \mathrm{Fin}(m_{i,k})$ (`Full.tex:107-111`), with $1$ on samples belonging
to class $k$ and $0$ elsewhere. -/
def classMembershipMatrix {K : ℕ} (m_k : Fin K → ℕ) (k : Fin K) :
    Matrix (Σ l : Fin K, Fin (m_k l)) (Σ l : Fin K, Fin (m_k l)) ℝ :=
  Matrix.diagonal fun c ↦ if c.1 = k then 1 else 0

/-- Definitional expansion of `classMembershipMatrix`. -/
theorem classMembershipMatrix_def {K : ℕ} (m_k : Fin K → ℕ) (k : Fin K) :
    classMembershipMatrix m_k k = Matrix.diagonal fun c ↦ if c.1 = k then 1 else 0 := by rfl

/-- Each class-membership indicator matrix $\bm{\Pi}_k$ is positive semidefinite. -/
theorem posSemidef_classMembershipMatrix {K : ℕ} (m_k : Fin K → ℕ) (k : Fin K) :
    (classMembershipMatrix m_k k).PosSemidef := by
  rw [classMembershipMatrix_def, Matrix.posSemidef_diagonal_iff]
  intro c
  split_ifs <;> norm_num

/-- For `classMembershipMatrix m_k`, `classCodingRate` is nonnegative. -/
theorem classCodingRate_classMembershipMatrix_nonneg {d K : ℕ} {m_k : Fin K → ℕ}
    (Z : Matrix (Fin d) (Σ l : Fin K, Fin (m_k l)) ℝ) (ε : ℝ) :
    0 ≤ classCodingRate Z ε (classMembershipMatrix m_k) :=
  classCodingRate_nonneg_of_posSemidef Z ε (posSemidef_classMembershipMatrix m_k)

/-- The trace of the $k$-th class membership matrix $\bm{\Pi}_k$ equals the number of samples
$m_{i,k}$ in class $k$. -/
@[simp]
theorem trace_classMembershipMatrix {K : ℕ} (m_k : Fin K → ℕ) (k : Fin K) :
    (classMembershipMatrix m_k k).trace = (m_k k : ℝ) := by
  simp only [classMembershipMatrix_def, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_apply_eq]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hlk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- For the concatenated feature matrix $\bm{Z} = [\bm{Z}_1, \dots, \bm{Z}_K]$ and the diagonal
class-membership indicator $\bm{\Pi}_k$, we have $\bm{Z} \bm{\Pi}_k \bm{Z}^\top =
\bm{Z}_k \bm{Z}_k^\top$. -/
theorem sigmaFromCols_mul_classMembershipMatrix_mul_transpose
    {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (k : Fin K) :
    Matrix.sigmaFromCols Z_k * classMembershipMatrix m_k k * (Matrix.sigmaFromCols Z_k)ᵀ =
      Z_k k * (Z_k k)ᵀ := by
  have hmul :
      Matrix.sigmaFromCols Z_k * classMembershipMatrix m_k k =
        Matrix.of fun r c ↦ if c.1 = k then Z_k c.1 r c.2 else 0 := by
    rw [classMembershipMatrix_def]
    ext r c
    simp [Matrix.mul_diagonal]
  rw [hmul]
  ext r s
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.sigmaFromCols_apply]
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [hlk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- **Block-partitioned multi-class coding rate**: when agent $i$'s $m_i = \sum_{j=1}^K m_{i,j}$
samples are partitioned into $K$ class blocks $\bm{Z}_{i,k} \in \mathbb{R}^{d \times m_{i,k}}$,
$$R^c(\bm{Z}_i, \epsilon \mid \bm{\Pi}_i) = \sum_{k=1}^K \frac{m_{i,k}}{2 m_i}
\log\det\left(\bm{I}_d + \frac{d}{m_{i,k}\epsilon^2}\bm{Z}_{i,k}\bm{Z}_{i,k}^\top\right)
= \sum_{k=1}^K \frac{m_{i,k}}{m_i} R(\bm{Z}_{i,k}, \epsilon).$$ -/
noncomputable def blockClassCodingRate {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) : ℝ :=
  ∑ k : Fin K, ((m_k k : ℝ) / (∑ j : Fin K, (m_k j : ℝ))) * codingRate (Z_k k) ε

/-- Definitional expansion of `blockClassCodingRate`. -/
theorem blockClassCodingRate_def {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    blockClassCodingRate Z_k ε =
      ∑ k : Fin K, ((m_k k : ℝ) / (∑ j : Fin K, (m_k j : ℝ))) * codingRate (Z_k k) ε := by rfl

/-- The block-partitioned multi-class coding rate is always nonnegative. -/
theorem blockClassCodingRate_nonneg {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    0 ≤ blockClassCodingRate Z_k ε := by
  rw [blockClassCodingRate_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    (codingRate_nonneg (Z_k k) ε)

/-- The block-partitioned multi-class coding rate of zero class feature blocks vanishes. -/
@[simp]
theorem blockClassCodingRate_zero {d K : ℕ} (m_k : Fin K → ℕ) (ε : ℝ) :
    blockClassCodingRate (fun k : Fin K ↦ (0 : Matrix (Fin d) (Fin (m_k k)) ℝ)) ε = 0 := by
  simp [blockClassCodingRate_def]

/-- `classCodingRate` on `Matrix.sigmaFromCols Z_k` with `classMembershipMatrix m_k` coincides
identically with `blockClassCodingRate Z_k`. -/
theorem classCodingRate_eq_blockClassCodingRate {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    classCodingRate (Matrix.sigmaFromCols Z_k) ε (classMembershipMatrix m_k) =
      blockClassCodingRate Z_k ε := by
  rw [classCodingRate_def, blockClassCodingRate_def, card_sigma_fin_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace_classMembershipMatrix, sigmaFromCols_mul_classMembershipMatrix_mul_transpose,
    codingRate_def, Fintype.card_fin]
  ring

/-- **Block-partitioned $\text{MCR}^2$ objective**:
$$\mathcal{M}(\bm{Z}_i) = R(\bm{Z}_i, \epsilon) -
\sum_{k=1}^K \frac{m_{i,k}}{m_i} R(\bm{Z}_{i,k}, \epsilon)$$
evaluated directly on $\bm{Z}_i = [\bm{Z}_{i,1}, \dots, \bm{Z}_{i,K}]$. -/
noncomputable def blockMcr2Objective {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) : ℝ :=
  codingRate (Matrix.sigmaFromCols Z_k) ε - blockClassCodingRate Z_k ε

/-- Definitional expansion of `blockMcr2Objective`. -/
theorem blockMcr2Objective_def {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    blockMcr2Objective Z_k ε =
      codingRate (Matrix.sigmaFromCols Z_k) ε - blockClassCodingRate Z_k ε := by rfl

/-- On a class-partitioned feature matrix $\bm{Z}_i = [\bm{Z}_{i,1}, \dots, \bm{Z}_{i,K}]$,
`mcr2Objective` coincides identically with `blockMcr2Objective`. -/
theorem mcr2Objective_eq_blockMcr2Objective {d K : ℕ} {m_k : Fin K → ℕ}
    (Z_k : (k : Fin K) → Matrix (Fin d) (Fin (m_k k)) ℝ) (ε : ℝ) :
    mcr2Objective (Matrix.sigmaFromCols Z_k) ε (classMembershipMatrix m_k) =
      blockMcr2Objective Z_k ε := by
  rw [mcr2Objective_def, blockMcr2Objective_def, classCodingRate_eq_blockClassCodingRate]

/-- The block $\text{MCR}^2$ objective of zero feature matrices vanishes. -/
@[simp]
theorem blockMcr2Objective_zero {d K : ℕ} (m_k : Fin K → ℕ) (ε : ℝ) :
    blockMcr2Objective (fun k : Fin K ↦ (0 : Matrix (Fin d) (Fin (m_k k)) ℝ)) ε = 0 := by
  have h0 : Matrix.sigmaFromCols (fun k : Fin K ↦ (0 : Matrix (Fin d) (Fin (m_k k)) ℝ)) = 0 := by
    ext r c
    simp
  rw [blockMcr2Objective_def, h0, codingRate_zero, blockClassCodingRate_zero, sub_self]

/-! ### 5. Non-Degenerate $d = 3, K = 2, N = 2$ Multi-View Network and $\text{MCR}^2$ Witness -/

/-- Concrete non-degenerate $d = 3, K = 2, N = 2$ witness instantiating `MultiViewNetwork` with
an active communication edge $0 \sim 1$ and strictly positive coding rate and class coding rate. -/
theorem multiViewNetwork_and_mcr2_nonvacuous :
    ∃ (net : MultiViewNetwork 2 3 (fun _ ↦ ∑ _k : Fin 2, 1) (fun _ ↦ Unit) (fun _ ↦ Unit))
      (Z_k : (k : Fin 2) → Matrix (Fin 3) (Fin 1) ℝ),
      net.graph.Adj 0 1 ∧
      (∀ k : Fin 2, extractClassBlock (net.outputFeatures 0 () ()) k = Z_k k) ∧
      0 < codingRate (Matrix.sigmaFromCols Z_k) 1 ∧
      0 ≤ blockClassCodingRate Z_k 1 ∧
      mcr2Objective (Matrix.sigmaFromCols Z_k) 1 (classMembershipMatrix (fun _ ↦ 1)) =
        blockMcr2Objective Z_k 1 := by
  let Z_k : (k : Fin 2) → Matrix (Fin 3) (Fin 1) ℝ :=
    fun k ↦ if k = 0 then !![1; 0; 0] else !![0; 1; 0]
  let Z0 : Matrix (Fin 3) (Fin (∑ _k : Fin 2, (1 : ℕ))) ℝ :=
    (Matrix.sigmaFromCols Z_k).submatrix id (finSigmaFinEquiv (n := fun _ : Fin 2 ↦ 1)).symm
  let net : MultiViewNetwork 2 3 (fun _ ↦ ∑ _k : Fin 2, 1) (fun _ ↦ Unit) (fun _ ↦ Unit) :=
    { graph := ⊤, encoder := fun _ _ _ ↦ Z0 }
  have hne : Matrix.sigmaFromCols Z_k ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 0) ⟨0, 0⟩
    simp [Z_k] at h1
  refine ⟨net, Z_k, by simp [net], fun k ↦ ?_,
    codingRate_pos (by decide) one_ne_zero hne,
    blockClassCodingRate_nonneg Z_k 1, mcr2Objective_eq_blockMcr2Objective Z_k 1⟩
  dsimp only [net, MultiViewNetwork.outputFeatures, Z0]
  exact extractClassBlock_sigmaFromCols Z_k k

end Papers.arxiv_2511_08707
