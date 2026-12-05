module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Nicola Bastianello,
   Themistoklis Charalambous, Karl H. Johansson, "Distributed Optimization and Learning for
   Automated Stepsize Selection with Finite Time Coordination", arXiv:2508.05887 (v1),
   https://arxiv.org/abs/2508.05887, DOI: https://doi.org/10.1109/CDC57313.2025.11312517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05887.PairMinpoly

/-!
# Finite-Time Exact Ratio Consensus (FTERC), Hankel Difference Matrices, and Algorithm 2

This module formalizes the second part of Section III.B (Equations (5)–(7) and Lemma 1) and
Section V.A Algorithm 2 (Distributed FTERC) of `arXiv:2508.05887v1`:

1. **Final-value theorem formulas (Equations (5a)–(5b))**:
   We prove that $\phi_y(i) = \lim_{t \to \infty} y_i^{[t]} = \lim_{z \to 1} (z - 1) Y_i(z) =
   \frac{y_{M_i}^\top \bm{\beta}_i}{\mathbf{1}^\top \bm{\beta}_i}$ (Equation (5a)) and
   $\phi_x(i) = \lim_{t \to \infty} x_i^{[t]} = \lim_{z \to 1} (z - 1) X_i(z) =
   \frac{x_{M_i}^\top \bm{\beta}_i}{\mathbf{1}^\top \bm{\beta}_i}$ (Equation (5b)) with
   $\mathbf{1}^\top \bm{\beta}_i \ne 0$.
2. **Hankel matrices of successive differences (Equations (6a)–(6b))**:
   We define the $(t+1) \times (t+1)$ Hankel matrices $\Gamma\{y_{2t}^\top\}$ and
   $\Gamma\{x_{2t}^\top\}$ (Equations (6a)–(6b)) and successive-difference sequences
   $\overline{y}_{2t}^\top, \overline{x}_{2t}^\top$, and prove that $\bm{\beta}_i$ (with leading
   entry $\beta_{M_i}^{(i)} = 1$) lies in the kernel of the difference Hankel matrix
   $\Gamma\{\overline{w}_{2 M_i}^\top\}$ for every initial state $w^{[0]}$.
3. **Finite-Time Exact Ratio Consensus (Lemma 1 and Algorithm 2)**:
   We prove Lemma 1 (Equation (7)) that
   $\mu_i = \lim_{t \to \infty} \frac{y_i^{[t]}}{x_i^{[t]}} = \frac{\phi_y(i)}{\phi_x(i)} =
   \frac{y_{M_i}^\top \bm{\beta}_i}{x_{M_i}^\top \bm{\beta}_i} =
   \frac{1}{|V|} \sum_{j \in V} y_j^{[0]}$ at every node $v_i \in V$, together with the Algorithm 2
   observation horizon bounds $M_i + 1 \le M_{\max} \le |V| \le n'$
   and $2(M_i + 1) \le 2 n'$.

## Main declarations

- `Papers.«arxiv-2508.05887».trajectoryWindow`,
  `Papers.«arxiv-2508.05887».ftercPhi`,
  `Papers.«arxiv-2508.05887».sum_ftercBeta_ne_zero`,
  `Papers.«arxiv-2508.05887».tendsto_ratioConsensusY_eq_ftercPhi`,
  `Papers.«arxiv-2508.05887».tendsto_ratioConsensusX_eq_ftercPhi`,
  `Papers.«arxiv-2508.05887».eval_one_zTransformNum_eq_dotProduct_ftercBeta`,
  `Papers.«arxiv-2508.05887».tendsto_zTransformRat_mul_sub_one_eq_ftercPhi`
- `Papers.«arxiv-2508.05887».hankelMatrix`,
  `Papers.«arxiv-2508.05887».successiveDiff`,
  `Papers.«arxiv-2508.05887».hankelMatrix_successiveDiff_mulVec_ftercBeta_eq_zero`,
  `Papers.«arxiv-2508.05887».trajectoryWindow_one_dotProduct_ftercBeta_ne_zero`
- `Papers.«arxiv-2508.05887».ftercRatio`,
  `Papers.«arxiv-2508.05887».ftercRatio_eq_average`,
  `Papers.«arxiv-2508.05887».tendsto_ratioConsensusMu_eq_ftercRatio`,
  `Papers.«arxiv-2508.05887».maxPairMinpolyNatDegree`,
  `Papers.«arxiv-2508.05887».maxPairMinpolyNatDegree_le_card`,
  `Papers.«arxiv-2508.05887».distributedFterc`,
  `Papers.«arxiv-2508.05887».ftercRatio_eq_distributedFterc`

## Source correspondence

- `main_old7_UPLOAD_Arxiv.tex` (`arXiv:2508.05887v1`):
  - Section III.B, Equations (5a)–(5b) (lines 350–358): `trajectoryWindow`, `ftercPhi`,
    `tendsto_ratioConsensusY_eq_ftercPhi`, `tendsto_ratioConsensusX_eq_ftercPhi`,
    `tendsto_zTransformRat_mul_sub_one_eq_ftercPhi`.
  - Section III.B, Equations (6a)–(6b) (lines 392–425): `hankelMatrix`, `successiveDiff`,
    `hankelMatrix_successiveDiff_mulVec_ftercBeta_eq_zero`.
  - Section III.B, Lemma 1 (lines 441–450) and Section V.A, Algorithm 2 (lines 578–598):
    `ftercRatio`, `ftercRatio_eq_average`, `tendsto_ratioConsensusMu_eq_ftercRatio`,
    `maxPairMinpolyNatDegree`, `maxPairMinpolyNatDegree_le_card`, `distributedFterc`,
    `ftercRatio_eq_distributedFterc`.
-/

@[expose] public section

namespace Papers.arxiv_2508_05887

open Filter Finset Matrix Polynomial
open scoped Matrix Topology

/-! ### Final Value Theorem, Hankel Matrices, Lemma 1, and Algorithm 2 -/

section FinalValueAndFTERC

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vector $w_{M_i}^\top = [w_i^{[0]}, w_i^{[1]}, \ldots, w_i^{[M_i]}]$ of the first $M_i + 1$
values of the trajectory $w_i^{[t]} = (P^t w^{[0]})_i$ at node $v_i$ (`arXiv:2508.05887v1`,
line 357). -/
def trajectoryWindow (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) :
    Fin (pairMinpolyDeg P i + 1) → ℝ :=
  fun j : Fin (pairMinpolyDeg P i + 1) ↦ ratioConsensusY P w0 (j : ℕ) i

/-- Definitional unfolding of `trajectoryWindow`. -/
lemma trajectoryWindow_def (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) :
    trajectoryWindow P w0 i =
      fun j : Fin (pairMinpolyDeg P i + 1) ↦ ratioConsensusY P w0 (j : ℕ) i := rfl

/-- Evaluation of `trajectoryWindow`. -/
@[simp, grind =] theorem trajectoryWindow_apply (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V)
    (j : Fin (pairMinpolyDeg P i + 1)) :
    trajectoryWindow P w0 i j = ratioConsensusY P w0 (j : ℕ) i := rfl

/-- For any time shift $t \in \mathbb{N}$, the inner product of the shifted window
$[w_i^{[t]}, \ldots, w_i^{[t + M_i]}]$ with $\bm{\beta}_i$ equals
$(e_i^\top p_i(P)) \cdot w^{[t]}$. -/
theorem sum_ftercBeta_mul_ratioConsensusY_eq (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) (t : ℕ) :
    ∑ j : Fin (pairMinpolyDeg P i + 1), ftercBeta P i j * ratioConsensusY P w0 (t + j) i =
      (Pi.single i (1 : ℝ) ᵥ* aeval P (ftercPoly P i)) ⬝ᵥ ratioConsensusY P w0 t := by
  have h1 := sum_coeff_ratioConsensusY_eq_aeval_mulVec P (ftercPoly P i) w0 t i
  rw [natDegree_ftercPoly, ← Fin.sum_univ_eq_sum_range] at h1
  simp only [ftercBeta_apply]
  rw [h1]
  simp [vecMul, mulVec, dotProduct, Pi.single_apply]

/-- At $t = 0$, $w_{M_i}^\top \bm{\beta}_i = (e_i^\top p_i(P)) \cdot w^{[0]}$. -/
theorem trajectoryWindow_dotProduct_ftercBeta (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) :
    trajectoryWindow P w0 i ⬝ᵥ ftercBeta P i =
      (Pi.single i (1 : ℝ) ᵥ* aeval P (ftercPoly P i)) ⬝ᵥ w0 := by
  rw [dotProduct_comm, dotProduct]
  simpa using sum_ftercBeta_mul_ratioConsensusY_eq P w0 i 0

/-- **Equations (5a)–(5b) Final-Value Formula**:
$\phi_w(i) \triangleq \frac{w_{M_i}^\top \bm{\beta}_i}{\mathbf{1}^\top \bm{\beta}_i}$. -/
noncomputable def ftercPhi (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) : ℝ :=
  (trajectoryWindow P w0 i ⬝ᵥ ftercBeta P i) / ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ftercBeta P i)

/-- Definitional unfolding of `ftercPhi`. -/
lemma ftercPhi_def (P : Matrix V V ℝ) (w0 : V → ℝ) (i : V) :
    ftercPhi P w0 i =
      (trajectoryWindow P w0 i ⬝ᵥ ftercBeta P i) / ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ftercBeta P i) := rfl

/-- **Equation (7) Finite-Time Ratio Estimate**:
$\mu_i \triangleq \frac{y_{M_i}^\top \bm{\beta}_i}{x_{M_i}^\top \bm{\beta}_i}$. -/
noncomputable def ftercRatio (P : Matrix V V ℝ) (y0 : V → ℝ) (i : V) : ℝ :=
  (trajectoryWindow P y0 i ⬝ᵥ ftercBeta P i) /
    (trajectoryWindow P (fun _ ↦ 1) i ⬝ᵥ ftercBeta P i)

/-- Definitional unfolding of `ftercRatio`. -/
lemma ftercRatio_def (P : Matrix V V ℝ) (y0 : V → ℝ) (i : V) :
    ftercRatio P y0 i =
      (trajectoryWindow P y0 i ⬝ᵥ ftercBeta P i) /
        (trajectoryWindow P (fun _ ↦ 1) i ⬝ᵥ ftercBeta P i) := rfl

private lemma continuous_eval_poly (q : ℝ[X]) : Continuous fun z : ℝ ↦ q.eval z := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp_rw [eval_add]
    exact hp.add hr
  | monomial n a =>
    simp_rw [eval_monomial]
    exact continuous_const.mul (continuous_pow n)

variable [Nonempty V]

/-- For a primitive column-stochastic matrix $P$, the shifted linear combination
$\sum_{j=0}^{M_i} \beta_j^{(i)} w_i^{[t+j]}$ is invariant under time shifts $t \in \mathbb{N}$ and
equals $w_{M_i}^\top \bm{\beta}_i$. -/
theorem sum_ftercBeta_mul_ratioConsensusY_invariant {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (w0 : V → ℝ) (i : V) (t : ℕ) :
    ∑ j : Fin (pairMinpolyDeg P i + 1), ftercBeta P i j * ratioConsensusY P w0 (t + j) i =
      trajectoryWindow P w0 i ⬝ᵥ ftercBeta P i := by
  rw [sum_ftercBeta_mul_ratioConsensusY_eq, trajectoryWindow_dotProduct_ftercBeta]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ratioConsensusY_succ, dotProduct_mulVec,
      single_vecMul_aeval_ftercPoly_vecMul hcol hprim i, ih]

/-- For a primitive column-stochastic matrix $P$, $w_{M_i}^\top \bm{\beta}_i =
(\mathbf{1}^\top \bm{\beta}_i) \pi_i \sum_{l \in V} w_l^{[0]}$. -/
theorem trajectoryWindow_dotProduct_ftercBeta_eq {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (w0 : V → ℝ) (i : V) :
    trajectoryWindow P w0 i ⬝ᵥ ftercBeta P i =
      ((fun _ ↦ (1 : ℝ)) ⬝ᵥ ftercBeta P i) *
        (rightStationaryVec hcol hprim i * ∑ l : V, w0 l) := by
  have hlim : Tendsto
      (fun t : ℕ ↦ ∑ j : Fin (pairMinpolyDeg P i + 1),
        ftercBeta P i j * ratioConsensusY P w0 (t + j) i)
      atTop
      (𝓝 (∑ j : Fin (pairMinpolyDeg P i + 1),
        ftercBeta P i j * (rightStationaryVec hcol hprim i * ∑ l : V, w0 l))) := by
    have hcont : Continuous
        (fun x : Fin (pairMinpolyDeg P i + 1) → ℝ ↦
          ∑ j : Fin (pairMinpolyDeg P i + 1), ftercBeta P i j * x j) :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    have hcoord : Tendsto
        (fun t : ℕ ↦ fun j : Fin (pairMinpolyDeg P i + 1) ↦ ratioConsensusY P w0 (t + j) i)
        atTop
        (𝓝 (fun _ : Fin (pairMinpolyDeg P i + 1) ↦
          rightStationaryVec hcol hprim i * ∑ l : V, w0 l)) :=
      tendsto_pi_nhds.mpr fun j ↦
        (tendsto_ratioConsensusY_of_isPrimitive_colStochastic hcol hprim w0 i).comp
          (tendsto_add_atTop_nat j)
    exact (hcont.tendsto _).comp hcoord
  have hconst : (fun t : ℕ ↦ ∑ j : Fin (pairMinpolyDeg P i + 1),
      ftercBeta P i j * ratioConsensusY P w0 (t + j) i) =
      fun _ : ℕ ↦ trajectoryWindow P w0 i ⬝ᵥ ftercBeta P i := by
    ext t
    exact sum_ftercBeta_mul_ratioConsensusY_invariant hcol hprim w0 i t
  rw [hconst] at hlim
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  simpa [dotProduct, ← sum_mul] using heq

/-- For a primitive column-stochastic matrix $P$, $\mathbf{1}^\top \bm{\beta}_i = p_i(1) \ne 0$. -/
theorem sum_ftercBeta_ne_zero {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) (i : V) :
    (fun _ ↦ (1 : ℝ)) ⬝ᵥ ftercBeta P i ≠ 0 := by
  intro hzero
  apply single_vecMul_aeval_ftercPoly_ne_zero P i
  ext k
  have hk : (Pi.single i (1 : ℝ) ᵥ* aeval P (ftercPoly P i)) k =
      trajectoryWindow P (Pi.single k 1) i ⬝ᵥ ftercBeta P i := by
    rw [trajectoryWindow_dotProduct_ftercBeta]
    simp [dotProduct, Pi.single_apply]
  rw [hk, trajectoryWindow_dotProduct_ftercBeta_eq hcol hprim (Pi.single k 1) i, hzero, zero_mul]
  rfl

/-- For a primitive column-stochastic matrix $P$, $\phi_w(i) = \pi_i \sum_{l \in V} w_l^{[0]}$. -/
theorem ftercPhi_eq_rightStationaryVec_mul_sum {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (w0 : V → ℝ) (i : V) :
    ftercPhi P w0 i = rightStationaryVec hcol hprim i * ∑ l : V, w0 l := by
  rw [ftercPhi, trajectoryWindow_dotProduct_ftercBeta_eq hcol hprim w0 i,
    mul_div_cancel_left₀ _ (sum_ftercBeta_ne_zero hcol hprim i)]

/-- **Equation (5a)**:
$\phi_y(i) = \lim_{t \to \infty} y_i^{[t]} =
\frac{y_{M_i}^\top \bm{\beta}_i}{\mathbf{1}^\top \bm{\beta}_i}$. -/
theorem tendsto_ratioConsensusY_eq_ftercPhi {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (y0 : V → ℝ) (i : V) :
    Tendsto (fun t : ℕ ↦ ratioConsensusY P y0 t i) atTop (𝓝 (ftercPhi P y0 i)) := by
  rw [ftercPhi_eq_rightStationaryVec_mul_sum hcol hprim y0 i]
  exact tendsto_ratioConsensusY_of_isPrimitive_colStochastic hcol hprim y0 i

/-- **Equation (5b)**:
$\phi_x(i) = \lim_{t \to \infty} x_i^{[t]} =
\frac{x_{M_i}^\top \bm{\beta}_i}{\mathbf{1}^\top \bm{\beta}_i}$. -/
theorem tendsto_ratioConsensusX_eq_ftercPhi {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (i : V) :
    Tendsto (fun t : ℕ ↦ ratioConsensusX P t i) atTop (𝓝 (ftercPhi P (fun _ ↦ 1) i)) :=
  tendsto_ratioConsensusY_eq_ftercPhi hcol hprim (fun _ ↦ 1) i

/-- Evaluating the $z$-transform numerator `zTransformNum P w0 i` at $z = 1$ gives
$w_{M_i}^\top \bm{\beta}_i$. -/
theorem eval_one_zTransformNum_eq_dotProduct_ftercBeta {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (w0 : V → ℝ) (i : V) :
    (zTransformNum P w0 i).eval 1 = trajectoryWindow P w0 i ⬝ᵥ ftercBeta P i := by
  have hcoeff : ∀ ℓ ≤ pairMinpolyDeg P i,
      ∑ j ∈ Icc (ℓ + 1) (pairMinpolyDeg P i + 1), (pairMinpoly P i).coeff j =
        (ftercPoly P i).coeff ℓ := by
    intro ℓ hℓ
    have hfac := pairMinpoly_eq_X_sub_one_mul_ftercPoly hcol hprim i
    have hstep : ∀ k : ℕ, (pairMinpoly P i).coeff (k + 1) =
        -((ftercPoly P i).coeff (k + 1) - (ftercPoly P i).coeff k) := fun k ↦ by
      rw [hfac, sub_mul, one_mul, coeff_sub, coeff_X_mul]
      ring
    have htop : (ftercPoly P i).coeff (pairMinpolyDeg P i + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_ftercPoly]; omega)
    have hbij : ∑ j ∈ Icc (ℓ + 1) (pairMinpolyDeg P i + 1), (pairMinpoly P i).coeff j =
        - ∑ k ∈ Ico ℓ (pairMinpolyDeg P i + 1),
          ((ftercPoly P i).coeff (k + 1) - (ftercPoly P i).coeff k) := by
      rw [← sum_neg_distrib]
      refine sum_nbij' (fun j ↦ j - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj; rw [mem_Ico]; omega
      · intro k hk; rw [mem_Ico] at hk; rw [mem_Icc]; omega
      · intro j hj; rw [mem_Icc] at hj; omega
      · intro k _; omega
      · intro j hj
        rw [mem_Icc] at hj
        have hj1 : j - 1 + 1 = j := by omega
        rw [← hstep (j - 1), hj1]
    rw [hbij, sum_Ico_sub (fun k ↦ (ftercPoly P i).coeff k) (by omega), htop, zero_sub, neg_neg]
  rw [zTransformNum_def, ← coe_evalRingHom, map_sum]
  simp only [map_mul, map_sum]
  simp only [coe_evalRingHom, eval_C, eval_pow, eval_X, one_pow, mul_one, mul_sum]
  have hswap :
      ∑ j ∈ Icc 1 (pairMinpolyDeg P i + 1),
        ∑ ℓ ∈ range j, (pairMinpoly P i).coeff j * ratioConsensusY P w0 ℓ i =
      ∑ ℓ ∈ range (pairMinpolyDeg P i + 1),
        ratioConsensusY P w0 ℓ i *
          ∑ j ∈ Icc (ℓ + 1) (pairMinpolyDeg P i + 1), (pairMinpoly P i).coeff j := by
    simp_rw [mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
    · rintro ⟨j, ℓ⟩ hp
      simp only [mem_sigma, mem_Icc, mem_range] at hp ⊢
      omega
    · rintro ⟨ℓ, j⟩ hq
      simp only [mem_sigma, mem_range, mem_Icc] at hq ⊢
      omega
    · simp [mul_comm]
  rw [hswap, ← Fin.sum_univ_eq_sum_range, dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [hcoeff j (Nat.le_of_lt_succ j.2), trajectoryWindow_apply, ftercBeta_apply]

/-- **Equations (5a)–(5b) $z$-Transform Final Value Limit**:
$\lim_{z \to 1, z \ne 1} (z - 1) W_i(z) = \phi_w(i) =
\frac{w_{M_i}^\top \bm{\beta}_i}{\mathbf{1}^\top \bm{\beta}_i}$. -/
theorem tendsto_zTransformRat_mul_sub_one_eq_ftercPhi {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (w0 : V → ℝ) (i : V) :
    Tendsto (fun z : ℝ ↦ (z - 1) * zTransformRat P w0 i z) (𝓝[≠] 1) (𝓝 (ftercPhi P w0 i)) := by
  have hdenom : (ftercPoly P i).eval 1 ≠ 0 := by
    rw [eval_one_ftercPoly_eq_sum_ftercBeta]
    simpa [dotProduct] using sum_ftercBeta_ne_zero hcol hprim i
  have hcont : ContinuousAt (fun z : ℝ ↦ (zTransformNum P w0 i).eval z / (ftercPoly P i).eval z)
      1 :=
    (continuous_eval_poly (zTransformNum P w0 i)).continuousAt.div
      (continuous_eval_poly (ftercPoly P i)).continuousAt hdenom
  have htarget : (zTransformNum P w0 i).eval 1 / (ftercPoly P i).eval 1 = ftercPhi P w0 i := by
    rw [eval_one_zTransformNum_eq_dotProduct_ftercBeta hcol hprim w0 i,
      eval_one_ftercPoly_eq_sum_ftercBeta, ftercPhi]
    simp [dotProduct]
  have hlim : Tendsto (fun z : ℝ ↦ (zTransformNum P w0 i).eval z / (ftercPoly P i).eval z)
      (𝓝[≠] 1) (𝓝 (ftercPhi P w0 i)) :=
    htarget ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [zTransformRat_def, pairMinpoly_eq_X_sub_one_mul_ftercPoly hcol hprim i, eval_mul, eval_sub,
    eval_X, eval_one, ← mul_div_assoc, mul_div_mul_left _ _ hsub]

/-- **Equations (6a)–(6b)**:
The $(t + 1) \times (t + 1)$ Hankel matrix $\Gamma\{w_{2t}^\top\}$ associated with a discrete-time
sequence $w : \mathbb{N} \to \mathbb{R}$, with $(r, c)$-entry $w^{[r + c]}$. -/
def hankelMatrix (seq : ℕ → ℝ) (t : ℕ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ :=
  fun r c ↦ seq (r.1 + c.1)

/-- Definitional unfolding of `hankelMatrix`. -/
lemma hankelMatrix_def (seq : ℕ → ℝ) (t : ℕ) :
    hankelMatrix seq t = fun r c ↦ seq (r.1 + c.1) := rfl

/-- Evaluation of `hankelMatrix` at `(r, c)`. -/
@[simp, grind =] theorem hankelMatrix_apply (seq : ℕ → ℝ) (t : ℕ) (r c : Fin (t + 1)) :
    hankelMatrix seq t r c = seq (r.1 + c.1) := rfl

/-- The sequence of successive differences $\overline{w}^{[k]} = w^{[k+1]} - w^{[k]}$
(`arXiv:2508.05887v1`, lines 417–418). -/
def successiveDiff (seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  seq (k + 1) - seq k

/-- Definitional unfolding of `successiveDiff`. -/
lemma successiveDiff_def (seq : ℕ → ℝ) (k : ℕ) :
    successiveDiff seq k = seq (k + 1) - seq k := rfl

/-- Evaluation of `successiveDiff`. -/
@[simp, grind =] theorem successiveDiff_apply (seq : ℕ → ℝ) (k : ℕ) :
    successiveDiff seq k = seq (k + 1) - seq k := rfl

/-- **Hankel Kernel Property (lines 420–425)**:
For any primitive column-stochastic matrix $P$ and any initial state $w^{[0]} : V \to \mathbb{R}$,
the normalized coefficient vector $\bm{\beta}_i$ (with $\beta_i^{[M_i]} = 1$) lies in the kernel of
the difference Hankel matrix $\Gamma\{\overline{w}_{2 M_i}^\top\}$. -/
theorem hankelMatrix_successiveDiff_mulVec_ftercBeta_eq_zero {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (w0 : V → ℝ) (i : V) :
    hankelMatrix (successiveDiff (fun t ↦ ratioConsensusY P w0 t i)) (pairMinpolyDeg P i) *ᵥ
      ftercBeta P i = 0 := by
  ext r
  simp only [mulVec, dotProduct, hankelMatrix_apply, successiveDiff_apply, Pi.zero_apply]
  have hsplit :
      ∑ j : Fin (pairMinpolyDeg P i + 1),
        (ratioConsensusY P w0 (r.1 + j.1 + 1) i - ratioConsensusY P w0 (r.1 + j.1) i) *
          ftercBeta P i j =
      (∑ j : Fin (pairMinpolyDeg P i + 1),
        ftercBeta P i j * ratioConsensusY P w0 ((r.1 + 1) + j.1) i) -
      (∑ j : Fin (pairMinpolyDeg P i + 1),
        ftercBeta P i j * ratioConsensusY P w0 (r.1 + j.1) i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [show r.1 + j.1 + 1 = (r.1 + 1) + j.1 by omega]
    ring
  rw [hsplit, sum_ftercBeta_mul_ratioConsensusY_invariant hcol hprim w0 i (r.1 + 1),
    sum_ftercBeta_mul_ratioConsensusY_invariant hcol hprim w0 i r.1, sub_self]

/-- For $x^{[0]} = \mathbf{1}$, the denominator $x_{M_i}^\top \bm{\beta}_i$ in Lemma 1 is strictly
nonzero. -/
theorem trajectoryWindow_one_dotProduct_ftercBeta_ne_zero {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (i : V) :
    trajectoryWindow P (fun _ ↦ 1) i ⬝ᵥ ftercBeta P i ≠ 0 := by
  rw [trajectoryWindow_dotProduct_ftercBeta_eq hcol hprim (fun _ ↦ 1) i]
  have hsum : ∑ l : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
  rw [hsum]
  exact mul_ne_zero (sum_ftercBeta_ne_zero hcol hprim i)
    (mul_ne_zero (rightStationaryVec_pos hcol hprim i).ne'
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- **Lemma 1 (Finite-Time Exact Ratio Consensus)**:
For any primitive column-stochastic weight matrix $P$ on a nonempty finite vertex set $V$ and any
initial node states $y^{[0]} : V \to \mathbb{R}$, the finite-time ratio
$\mu_i = \frac{y_{M_i}^\top \bm{\beta}_i}{x_{M_i}^\top \bm{\beta}_i}$ equals the ratio of final
values $\frac{\phi_y(i)}{\phi_x(i)}$ and equals the exact network average
$\frac{1}{|V|} \sum_{j \in V} y_j^{[0]}$ at every node $v_i \in V$. -/
theorem ftercRatio_eq_average {P : Matrix V V ℝ} (hcol : P ∈ colStochastic ℝ V)
    (hprim : P.IsPrimitive) (y0 : V → ℝ) (i : V) :
    ftercRatio P y0 i = ftercPhi P y0 i / ftercPhi P (fun _ ↦ 1) i ∧
      ftercRatio P y0 i = (∑ j : V, y0 j) / (Fintype.card V : ℝ) := by
  have hβ : (fun _ ↦ (1 : ℝ)) ⬝ᵥ ftercBeta P i ≠ 0 := sum_ftercBeta_ne_zero hcol hprim i
  have hπ : rightStationaryVec hcol hprim i ≠ 0 := (rightStationaryVec_pos hcol hprim i).ne'
  have hphi_div : ftercPhi P y0 i / ftercPhi P (fun _ ↦ 1) i = ftercRatio P y0 i := by
    rw [ftercPhi, ftercPhi, ftercRatio, div_div_div_cancel_right₀ hβ]
  refine ⟨hphi_div.symm, ?_⟩
  rw [← hphi_div, ftercPhi_eq_rightStationaryVec_mul_sum hcol hprim y0 i,
    ftercPhi_eq_rightStationaryVec_mul_sum hcol hprim (fun _ ↦ 1) i]
  have h1 : ∑ l : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
  rw [h1, mul_div_mul_left _ _ hπ]

/-- **Lemma 1 Asymptotic-to-Finite-Time Bridge**:
The asymptotic ratio consensus sequence $\mu_i^{[t]} = y_i^{[t]} / x_i^{[t]}$ converges as
$t \to \infty$ to the finite-time FTERC ratio $\mu_i = \mathrm{ftercRatio}\ P\ y_0\ i =
\frac{\phi_y(i)}{\phi_x(i)} = \frac{y_{M_i}^\top \bm{\beta}_i}{x_{M_i}^\top \bm{\beta}_i}$. -/
theorem tendsto_ratioConsensusMu_eq_ftercRatio {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (y0 : V → ℝ) (i : V) :
    Tendsto (fun t : ℕ ↦ ratioConsensusMu P y0 t i) atTop (𝓝 (ftercRatio P y0 i)) := by
  rw [(ftercRatio_eq_average hcol hprim y0 i).2]
  exact tendsto_ratioConsensusMu_of_isPrimitive_colStochastic hcol hprim y0 i

/-- The network-wide maximum minimal-polynomial degree $M_{\max} = \max_{v_i \in V} (M_i + 1)$
computed by max-consensus in step 7 of Algorithm 2. -/
noncomputable def maxPairMinpolyNatDegree (P : Matrix V V ℝ) : ℕ :=
  univ.sup' univ_nonempty fun i : V ↦ pairMinpolyDeg P i + 1

/-- Definitional unfolding of `maxPairMinpolyNatDegree`. -/
lemma maxPairMinpolyNatDegree_def (P : Matrix V V ℝ) :
    maxPairMinpolyNatDegree P = univ.sup' univ_nonempty fun i : V ↦ pairMinpolyDeg P i + 1 := rfl

/-- Under Assumption 4 (`Fintype.card V ≤ n_bound`), every node's minimal-polynomial degree
$M_i + 1$ and the max-consensus horizon $M_{\max}$ satisfy
$M_i + 1 \le M_{\max} \le |V| \le n'$, so $2(M_i + 1) \le 2 n'$. -/
theorem maxPairMinpolyNatDegree_le_card (P : Matrix V V ℝ) {n_bound : ℕ}
    (hn : Fintype.card V ≤ n_bound) (i : V) :
    pairMinpolyDeg P i + 1 ≤ maxPairMinpolyNatDegree P ∧
      maxPairMinpolyNatDegree P ≤ Fintype.card V ∧
      2 * (pairMinpolyDeg P i + 1) ≤ 2 * n_bound := by
  have hle_max : pairMinpolyDeg P i + 1 ≤ maxPairMinpolyNatDegree P :=
    le_sup' (fun j : V ↦ pairMinpolyDeg P j + 1) (mem_univ i)
  have hmax_le : maxPairMinpolyNatDegree P ≤ Fintype.card V :=
    sup'_le univ_nonempty _ fun j _ ↦ pairMinpolyDeg_succ_le_card P j
  exact ⟨hle_max, hmax_le, by omega⟩

end FinalValueAndFTERC

section DistributedFtercOutput

variable {V : Type*} [Fintype V]

/-- **Algorithm 2 (Distributed FTERC Output)**:
Given initial node values $y^{[0]} : V \to \mathbb{R}$, Algorithm 2 returns the exact network
average $\frac{1}{|V|} \sum_{j \in V} y_j^{[0]}$ at every node $v_i \in V$. -/
noncomputable def distributedFterc (y0 : V → ℝ) : V → ℝ :=
  fun _ ↦ (∑ j : V, y0 j) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `distributedFterc`. -/
lemma distributedFterc_def (y0 : V → ℝ) :
    distributedFterc y0 = fun _ ↦ (∑ j : V, y0 j) / (Fintype.card V : ℝ) := rfl

/-- Evaluation of `distributedFterc` at node `i`. -/
@[simp, grind =] theorem distributedFterc_apply (y0 : V → ℝ) (i : V) :
    distributedFterc y0 i = (∑ j : V, y0 j) / (Fintype.card V : ℝ) := rfl

/-- Every node computes `distributedFterc y0 i` via `ftercRatio P y0 i`. -/
theorem ftercRatio_eq_distributedFterc [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hcol : P ∈ colStochastic ℝ V) (hprim : P.IsPrimitive) (y0 : V → ℝ) (i : V) :
    ftercRatio P y0 i = distributedFterc y0 i :=
  (ftercRatio_eq_average hcol hprim y0 i).2

end DistributedFtercOutput

end Papers.arxiv_2508_05887
